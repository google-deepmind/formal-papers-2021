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

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Papers.arxiv_2111_01891.FermatSteiner
public import Papers.arxiv_2111_01891.TripodDefs
public import TauCeti.Algebra.Module.ZLattice.Covolume
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Spanning Lattices, Tripod Volume, Lattice Index, and Finiteness

This module develops the lattice invariants attached to a geometric tripod `⅄ : TorusTripod Λ`
on a flat torus `ℂ ⧸ Λ`:

* **Spanning lattice and planar lift invariance**: `spanningLattice Λ ⅄` is the `ℤ`-submodule
  spanned by the canonical lift endpoints `(z, w)`, proved to be a full discrete `ℤ`-lattice in
  `ℂ` contained in `Λ` and independent of the choice of immersed representative and planar lift.
* **Tripod volume, `L₂` length, and lattice index**: `tripodVolume Λ ⅄`, `l2Length ⅄`, and
  `latticeIndex Λ ⅄ = [Λ : spanningLattice Λ ⅄]`, together with the covolume formula
  `tripodVolume Λ ⅄ = (√3 / 4) * (⅄.length ^ 2 - l2Length ⅄ ^ 2)` and the index-covolume
  identity `(latticeIndex Λ ⅄ : ℝ) * ZLattice.covolume Λ = tripodVolume Λ ⅄` (specializing to
  `(latticeIndex Λ ⅄ : ℝ) = tripodVolume Λ ⅄` when `ZLattice.covolume Λ = 1`).
* **Finiteness by spanning lattice**: for any discrete submodule `Λ` (and any target sublattice
  `Λ₀`), `{⅄ : TorusTripod Λ | spanningLattice Λ ⅄ = Λ}` is finite, proved via the largest-angle
  sine lower bound `√3 / 2 ≤ sin θ` and systole norm bound on `Δ(0, z, w)`.
* **Gaussian-integer witness**: explicit non-vacuity instantiation on `ℤ[i] = ℤ + ℤ i` for the
  inscribed tripod of `Δ(0, 1, i)` with `spanningLattice = ℤ[i]`, `tripodVolume = 1`, and
  `latticeIndex = 1`.

## Source correspondence

Formalizes the definitions and results of `\label{sec:triprop}` ("Lattice index and tripod
lengths", lines 386–446, and "Counting tripods by spanning lattice", lines 543–601) of
`Tripods_on_the_Torus_v7.tex` (`arXiv:2111.01891v1`).

## Source notes

None (note that the displayed equation `n(⅄, Λ) = covol(Λ(⅄))` in Part 2 of the first
proposition of `\label{sec:triprop}` uses the paper's standing unit-covolume convention on `Λ`,
while we prove both the general identity `(latticeIndex Λ ⅄ : ℝ) * covolume Λ = tripodVolume Λ ⅄`
and the unit-covolume specialization).
-/

public section

open scoped EuclideanGeometry RealInnerProductSpace Real ComplexConjugate Topology
open MeasureTheory EuclideanGeometry

namespace Papers.arxiv_2111_01891

namespace TorusTripod

section PairBasisAndCovolume

private lemma det_re_im_eq_im_conj_mul (z w : ℂ) :
    z.re * w.im - z.im * w.re = (starRingEnd ℂ z * w).im := by
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Linear coordinate equivalence `ℂ ≃L[ℝ] (ℝ × ℝ)` associated to an oriented pair `(z, w)` with
`0 < Im(\bar{z} w)`, mapping `z ↦ (1, 0)` and `w ↦ (0, 1)`. -/
noncomputable def pairCoordEquiv (z w : ℂ) (hzw : 0 < (starRingEnd ℂ z * w).im) :
    ℂ ≃L[ℝ] (ℝ × ℝ) :=
  let D : ℝ := (starRingEnd ℂ z * w).im
  have hD : D ≠ 0 := hzw.ne'
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ ((x.re * w.im - x.im * w.re) / D, (z.re * x.im - z.im * x.re) / D)
      map_add' := fun x y ↦ Prod.ext
        (by simp only [Complex.add_re, Complex.add_im, Prod.fst_add]; ring)
        (by simp only [Complex.add_re, Complex.add_im, Prod.snd_add]; ring)
      map_smul' := fun c x ↦ Prod.ext
        (by simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero, RingHom.id_apply, Prod.smul_fst,
          smul_eq_mul]; ring)
        (by simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero, RingHom.id_apply, Prod.smul_snd,
          smul_eq_mul]; ring)
      invFun := fun p ↦ p.1 • z + p.2 • w
      left_inv := fun x ↦ by
        have hD' : z.re * w.im - z.im * w.re = D := det_re_im_eq_im_conj_mul z w
        have hD1 : z.re * w.im - z.im * w.re ≠ 0 := by rw [hD']; exact hD
        have hD2 : w.im * z.re - w.re * z.im ≠ 0 := fun h ↦ hD1 (by linear_combination h)
        apply Complex.ext
        · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
          rw [← hD']; field_simp [hD1, hD2]; ring
        · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero]
          rw [← hD']; field_simp [hD1, hD2]; ring
      right_inv := fun p ↦ by
        have hD' : z.re * w.im - z.im * w.re = D := det_re_im_eq_im_conj_mul z w
        ext
        · simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
          rw [show (p.1 * z.re + p.2 * w.re) * w.im - (p.1 * z.im + p.2 * w.im) * w.re =
            p.1 * D by rw [← hD']; ring, mul_div_cancel_right₀ _ hD]
        · simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
          rw [show z.re * (p.1 * z.im + p.2 * w.im) - z.im * (p.1 * z.re + p.2 * w.re) =
            p.2 * D by rw [← hD']; ring, mul_div_cancel_right₀ _ hD] }

/-- Inverse evaluation of `pairCoordEquiv z w hzw` at `(a, b) ∈ ℝ × ℝ`. -/
@[simp] theorem pairCoordEquiv_symm_apply {z w : ℂ} (hzw : 0 < (starRingEnd ℂ z * w).im)
    (p : ℝ × ℝ) : (pairCoordEquiv z w hzw).symm p = p.1 • z + p.2 • w := by rfl

/-- `pairCoordEquiv z w hzw` maps `z` to `(1, 0)`. -/
@[simp] theorem pairCoordEquiv_fst {z w : ℂ} (hzw : 0 < (starRingEnd ℂ z * w).im) :
    pairCoordEquiv z w hzw z = (1, 0) :=
  (pairCoordEquiv z w hzw).symm.injective (by simp)

/-- `pairCoordEquiv z w hzw` maps `w` to `(0, 1)`. -/
@[simp] theorem pairCoordEquiv_snd {z w : ℂ} (hzw : 0 < (starRingEnd ℂ z * w).im) :
    pairCoordEquiv z w hzw w = (0, 1) :=
  (pairCoordEquiv z w hzw).symm.injective (by simp)

/-- Membership in `Submodule.span ℤ {z, w}` corresponds under `pairCoordEquiv` to integer pairs. -/
theorem mem_span_pair_iff_pairCoordEquiv {z w : ℂ} (hzw : 0 < (starRingEnd ℂ z * w).im) (x : ℂ) :
    x ∈ Submodule.span ℤ ({z, w} : Set ℂ) ↔
      ∃ m : ℤ × ℤ, pairCoordEquiv z w hzw x = ((m.1 : ℝ), (m.2 : ℝ)) := by
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    refine ⟨(a, b), ?_⟩
    rw [← Int.cast_smul_eq_zsmul ℝ a z, ← Int.cast_smul_eq_zsmul ℝ b w, map_add, map_smul,
      map_smul, pairCoordEquiv_fst hzw, pairCoordEquiv_snd hzw]
    ext <;> simp
  · rintro ⟨⟨a, b⟩, hx⟩
    refine ⟨a, b, ?_⟩
    have hsymm := congrArg (pairCoordEquiv z w hzw).symm hx
    rw [ContinuousLinearEquiv.symm_apply_apply, pairCoordEquiv_symm_apply,
      Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul] at hsymm
    exact hsymm.symm

/-- Strictly positive barycentric coordinates of `torricelliFermatPoint 0 z w` in `(z, w)`. -/
theorem pairCoordEquiv_torricelliFermatPoint_pos {z w : ℂ} (hzw : 0 < (starRingEnd ℂ z * w).im)
    (hAng : AllAnglesLtTwoPiDivThree 0 z w) :
    let q := pairCoordEquiv z w hzw (torricelliFermatPoint 0 z w)
    0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < 1 := by
  obtain ⟨hs, ht1, ht2⟩ := (allAnglesLtTwoPiDivThree_zero_iff_torricelliCoords hzw).mp hAng
  let u := torricelliPoint z w; let s := torricelliCoordS z w
  let t₁ := torricelliCoordT1 z w; let t₂ := torricelliCoordT2 z w
  let D := s * t₁ + s * t₂ + t₁ * t₂; have hD : 0 < D := by dsimp [D, s, t₁, t₂]; positivity
  let s₁ := s * t₂ / D; let s₂ := s * t₁ / D
  have hz : z = ((s : ℂ) + (t₁ : ℂ) * starRingEnd ℂ torricelliRoot) * u :=
    eq_torricelliCoord_mul_torricelliPoint_fst hzw
  have hw : w = ((s : ℂ) + (t₂ : ℂ) * torricelliRoot) * u :=
    eq_torricelliCoord_mul_torricelliPoint_snd hzw
  have hcomb : s₁ • z + s₂ • w = torricelliFermatPoint 0 z w := by
    rw [show torricelliFermatPoint 0 z w = (s : ℂ) * u by simp [torricelliFermatPoint_def, u, s],
      Complex.real_smul, Complex.real_smul]
    nth_rw 1 [hz]; nth_rw 1 [hw]
    have hD_ne : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
    refine mul_left_cancel₀ hD_ne ?_
    have hs1D : (D : ℂ) * (s₁ : ℂ) = ((s * t₂ : ℝ) : ℂ) := by
      dsimp [s₁]; push_cast; exact mul_div_cancel₀ _ hD_ne
    have hs2D : (D : ℂ) * (s₂ : ℂ) = ((s * t₁ : ℝ) : ℂ) := by
      dsimp [s₂]; push_cast; exact mul_div_cancel₀ _ hD_ne
    calc (D : ℂ) * ((s₁ : ℂ) * (((s : ℂ) + (t₁ : ℂ) * starRingEnd ℂ torricelliRoot) * u) +
            (s₂ : ℂ) * (((s : ℂ) + (t₂ : ℂ) * torricelliRoot) * u))
      _ = ((D : ℂ) * (s₁ : ℂ)) * (((s : ℂ) + (t₁ : ℂ) * starRingEnd ℂ torricelliRoot) * u) +
            ((D : ℂ) * (s₂ : ℂ)) * (((s : ℂ) + (t₂ : ℂ) * torricelliRoot) * u) := by ring
      _ = ((s : ℂ) * (((s * t₂ + s * t₁ : ℝ) : ℂ) +
            ((t₁ * t₂ : ℝ) : ℂ) * (torricelliRoot + starRingEnd ℂ torricelliRoot))) * u := by
          rw [hs1D, hs2D]; push_cast; ring
      _ = (D : ℂ) * ((s : ℂ) * u) := by
          rw [torricelliRoot_add_conj, mul_one]; dsimp [D]; push_cast; ring
  have hq : pairCoordEquiv z w hzw (torricelliFermatPoint 0 z w) = (s₁, s₂) :=
    (pairCoordEquiv z w hzw).symm.injective
      (by rw [ContinuousLinearEquiv.symm_apply_apply, pairCoordEquiv_symm_apply]; exact hcomb.symm)
  dsimp only; rw [hq]
  have hdiff : 1 - (s₁ + s₂) = t₁ * t₂ / D := by
    dsimp [s₁, s₂, D]; rw [← add_div, one_sub_div hD.ne']; congr 1; ring
  exact ⟨div_pos (mul_pos hs ht2) hD, div_pos (mul_pos hs ht1) hD,
    by linarith [div_pos (mul_pos ht1 ht2) hD]⟩

/-- Affine leg parametrization under `canonPhi`: scaling leg `i` by `r : ℝ` interpolates
linearly from `torricelliFermatPoint 0 z w` toward endpoint `0`, `z`, or `w`. -/
theorem canonPhi_smul_leg {z w : ℂ} (hzw : 0 < (starRingEnd ℂ z * w).im) (i : Fin 3) (r : ℝ) :
    canonPhi z w hzw (((r * canonLengths z w i : ℝ) : ℂ) * tripodLegVec i) =
      torricelliFermatPoint 0 z w +
        r • ((match i with | 0 => 0 | 1 => z | 2 => w) - torricelliFermatPoint 0 z w) := by
  have h1 : canonPhi z w hzw (((r * canonLengths z w i : ℝ) : ℂ) * tripodLegVec i) =
      torricelliFermatPoint 0 z w +
        r • (canonPhi z w hzw (metricTripodEndpoint (canonLengths z w) i) -
          torricelliFermatPoint 0 z w) := by
    rw [canonPhi_apply, canonPhi_apply, metricTripodEndpoint_def, Complex.real_smul]
    push_cast; ring
  rw [h1, canonPhi_endpoint hzw i]; rfl

private noncomputable def pairRealBasis {z w : ℂ} (hzw : 0 < (starRingEnd ℂ z * w).im) :
    Module.Basis (Fin 2) ℝ ℂ :=
  Module.Basis.ofEquivFun
    ((pairCoordEquiv z w hzw).toLinearEquiv.trans (LinearEquiv.finTwoArrow ℝ ℝ).symm)

private lemma pairRealBasis_zero {z w : ℂ} (hzw : 0 < (starRingEnd ℂ z * w).im) :
    pairRealBasis hzw 0 = z := by
  apply (pairCoordEquiv z w hzw).injective
  rw [pairCoordEquiv_fst hzw]
  dsimp [pairRealBasis]
  simp [LinearEquiv.finTwoArrow]

private lemma pairRealBasis_one {z w : ℂ} (hzw : 0 < (starRingEnd ℂ z * w).im) :
    pairRealBasis hzw 1 = w := by
  apply (pairCoordEquiv z w hzw).injective
  rw [pairCoordEquiv_snd hzw]
  dsimp [pairRealBasis]
  simp [LinearEquiv.finTwoArrow]

private lemma range_pairRealBasis {z w : ℂ} (hzw : 0 < (starRingEnd ℂ z * w).im) :
    Set.range (pairRealBasis hzw) = ({z, w} : Set ℂ) := by
  ext x
  simp only [Set.mem_range, Fin.exists_fin_two, pairRealBasis_zero hzw, pairRealBasis_one hzw,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- Discrete topology on `Submodule.span ℤ {z, w}` when `0 < Im(\bar{z} w)`. -/
theorem discreteTopology_span_pair {z w : ℂ} (hzw : 0 < (starRingEnd ℂ z * w).im) :
    DiscreteTopology (Submodule.span ℤ ({z, w} : Set ℂ)) := by
  rw [← range_pairRealBasis hzw]
  infer_instance

/-- Full `ℤ`-lattice property for `Submodule.span ℤ {z, w}` when `0 < Im(\bar{z} w)`. -/
theorem isZLattice_span_pair {z w : ℂ} (hzw : 0 < (starRingEnd ℂ z * w).im) :
    let _ := discreteTopology_span_pair hzw
    IsZLattice ℝ (Submodule.span ℤ ({z, w} : Set ℂ)) :=
  let _ := discreteTopology_span_pair hzw
  { span_top := by rw [← range_pairRealBasis hzw]; exact ZSpan.span_top (pairRealBasis hzw) }

/-- The covolume of `Submodule.span ℤ {z, w}` equals `Im(\bar{z} w)` when `0 < Im(\bar{z} w)`. -/
theorem covolume_span_pair_eq_im {z w : ℂ} (hzw : 0 < (starRingEnd ℂ z * w).im) :
    ZLattice.covolume (Submodule.span ℤ ({z, w} : Set ℂ)) = (starRingEnd ℂ z * w).im := by
  let _ := discreteTopology_span_pair hzw
  have _ := isZLattice_span_pair hzw
  have hpos : 0 < ZLattice.covolume (Submodule.span ℤ ({z, w} : Set ℂ)) :=
    ZLattice.covolume_pos (Submodule.span ℤ ({z, w} : Set ℂ)) volume
  have hsq : ZLattice.covolume (Submodule.span ℤ ({z, w} : Set ℂ)) ^ 2 =
      (starRingEnd ℂ z * w).im ^ 2 := by
    rw [← range_pairRealBasis hzw, ZLattice.covolume_span_sq_eq_det_gram (pairRealBasis hzw),
      Matrix.det_fin_two]
    simp only [Matrix.gram_apply, pairRealBasis_zero hzw, pairRealBasis_one hzw,
      real_inner_self_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre1 : ⟪z, w⟫ = z.re * w.re + z.im * w.im := by
      rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    have hre2 : ⟪w, z⟫ = z.re * w.re + z.im * w.im := by rw [real_inner_comm, hre1]
    rw [hre1, hre2, ← det_re_im_eq_im_conj_mul]
    ring
  exact (sq_eq_sq₀ hpos.le hzw.le).mp hsq

end PairBasisAndCovolume

section SpanningLatticeAndLengths

/-- The spanning lattice `Λ(⅄)` of a geometric tripod `⅄ : TorusTripod Λ`, defined as the
`ℤ`-submodule generated by its canonical lift endpoint pair `(z, w)`. -/
noncomputable def spanningLattice (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (⅄ : TorusTripod Λ) : Submodule ℤ ℂ :=
  Submodule.span ℤ {(canonicalLiftEquiv Λ ⅄).1.1, (canonicalLiftEquiv Λ ⅄).1.2}

/-- Definitional formula for `TorusTripod.spanningLattice`. -/
theorem spanningLattice_def (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (⅄ : TorusTripod Λ) :
    spanningLattice Λ ⅄ =
      Submodule.span ℤ {(canonicalLiftEquiv Λ ⅄).1.1, (canonicalLiftEquiv Λ ⅄).1.2} := by rfl

/-- `spanningLattice Λ ⅄` is a sublattice of `Λ`. -/
theorem spanningLattice_le (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (⅄ : TorusTripod Λ) :
    spanningLattice Λ ⅄ ≤ Λ := by
  rw [spanningLattice_def, Submodule.span_le]
  rintro x (rfl | rfl)
  · exact (canonicalLiftEquiv Λ ⅄).2.1
  · exact (canonicalLiftEquiv Λ ⅄).2.2.1

/-- Discrete topology on `spanningLattice Λ ⅄`. -/
instance instDiscreteTopologySpanningLattice (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (⅄ : TorusTripod Λ) : DiscreteTopology (spanningLattice Λ ⅄) := by
  exact discreteTopology_span_pair (canonicalLiftEquiv Λ ⅄).2.2.2.1

/-- `spanningLattice Λ ⅄` is a full `ℤ`-lattice in `ℂ`. -/
instance instIsZLatticeSpanningLattice (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (⅄ : TorusTripod Λ) : IsZLattice ℝ (spanningLattice Λ ⅄) := by
  exact isZLattice_span_pair (canonicalLiftEquiv Λ ⅄).2.2.2.1

/-- Existence of a geometric tripod on `FlatTorus Λ` implies `IsZLattice ℝ Λ`. -/
theorem isZLattice_of_torusTripod (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (⅄ : TorusTripod Λ) : IsZLattice ℝ Λ :=
  IsZLattice.of_le (spanningLattice_le Λ ⅄)

private lemma span_sub_zero_eq_span_all_diffs (a : Fin 3 → ℂ) :
    Submodule.span ℤ ({a 1 - a 0, a 2 - a 0} : Set ℂ) =
      Submodule.span ℤ {d : ℂ | ∃ i j : Fin 3, d = a i - a j} := by
  apply le_antisymm
  · refine Submodule.span_mono fun x hx ↦ ?_
    rcases hx with rfl | rfl
    · exact ⟨1, 0, rfl⟩
    · exact ⟨2, 0, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, j, rfl⟩
    have hmem : ∀ k : Fin 3, a k - a 0 ∈ Submodule.span ℤ ({a 1 - a 0, a 2 - a 0} : Set ℂ) := by
      intro k
      fin_cases k
      · rw [Fin.zero_eta, sub_self]; exact Submodule.zero_mem _
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [show a i - a j = (a i - a 0) - (a j - a 0) by ring]
    exact Submodule.sub_mem _ (hmem i) (hmem j)

/-- **Planar lift invariance of `spanningLattice`**: for any immersed representative `t` of `⅄`
and any planar isometric lift `Φ : ℂ ≃ᵢ ℂ` of `t.immersion`, `spanningLattice Λ ⅄` coincides with
the `ℤ`-span of the lifted endpoint differences `Φ(e₁) - Φ(e₀)` and `Φ(e₂) - Φ(e₀)`. -/
theorem spanningLattice_eq_span_lift_endpoints {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ]
    {⅄ : TorusTripod Λ} {t : ImmersedTripod Λ} (ht : Quotient.mk (tripodEquivSetoid Λ) t = ⅄)
    {Φ : ℂ ≃ᵢ ℂ}
    (hΦ : ∀ x : metricTripodGraph t.lengths, torusMk Λ (Φ x.1) = t.immersion x) :
    spanningLattice Λ ⅄ = Submodule.span ℤ
      {Φ (metricTripodEndpoint t.lengths 1) - Φ (metricTripodEndpoint t.lengths 0),
       Φ (metricTripodEndpoint t.lengths 2) - Φ (metricTripodEndpoint t.lengths 0)} := by
  let p := canonicalLiftEquiv Λ ⅄
  let tc := tripodOfCanonLiftPair Λ p
  have htc : TripodEquiv t tc := Quotient.exact (ht.trans
    (((canonicalLiftEquiv Λ).symm_apply_apply ⅄).symm.trans (canonicalLiftEquiv_symm_apply p)))
  obtain ⟨ψ, h0, himm⟩ := htc
  obtain ⟨σ, hlen, hψ_map⟩ :=
    perm_of_isometryEquiv_metricTripodGraph t.lengths_pos tc.lengths_pos ψ h0
  obtain ⟨Ψ, _, hΨ_leg⟩ := exists_linearIsometry_tripodLegVec (fun i ↦ norm_tripodLegVec (σ i))
    (fun i j hij ↦ inner_tripodLegVec_eq_neg_half (σ.injective.ne hij))
  have hΨ_eq : ∀ x : metricTripodGraph t.lengths, Ψ x.1 = (ψ x).1 := fun x ↦ by
    obtain ⟨i, s, hs, hx⟩ := mem_metricTripodGraph_iff.mp x.2
    rw [show x = ⟨(s : ℂ) * tripodLegVec i, mem_metricTripodGraph_iff.mpr ⟨i, s, hs, rfl⟩⟩ from
      Subtype.ext hx, hψ_map i s hs]
    dsimp only; rw [← Complex.real_smul, map_smul, hΨ_leg i, Complex.real_smul]
  let Φc := canonPhi p.1.1 p.1.2 p.2.2.2.1
  obtain ⟨v, _, hv_eq⟩ := lift_immersedTripod_unique (t := t) (Φ₁ := Φ)
    (Φ₂ := Ψ.toIsometryEquiv.trans Φc) (fun x ↦ (hΦ x).symm) (fun x ↦ by
      rw [← himm x]; change torusMk Λ (Φc (ψ x).1) = torusMk Λ (Φc (Ψ x.1)); rw [hΨ_eq x])
  let a : Fin 3 → ℂ := fun i ↦ Φ (metricTripodEndpoint t.lengths i)
  let b : Fin 3 → ℂ := fun j ↦ Φc (metricTripodEndpoint tc.lengths j)
  have hba : ∀ i : Fin 3, b (σ i) = a i + v := fun i ↦ by
    have hΨ_end : Ψ (metricTripodEndpoint t.lengths i) =
        metricTripodEndpoint tc.lengths (σ i) := by
      rw [metricTripodEndpoint_def, ← Complex.real_smul, map_smul, hΨ_leg i, Complex.real_smul,
        hlen i, ← metricTripodEndpoint_def]
    simpa [b, a, hΨ_end] using hv_eq (metricTripodEndpoint t.lengths i)
  have hb0 : b 0 = 0 := canonPhi_endpoint p.2.2.2.1 0
  have hb1 : b 1 = p.1.1 := canonPhi_endpoint p.2.2.2.1 1
  have hb2 : b 2 = p.1.2 := canonPhi_endpoint p.2.2.2.1 2
  have hspan_b : spanningLattice Λ ⅄ = Submodule.span ℤ ({b 1 - b 0, b 2 - b 0} : Set ℂ) := by
    rw [spanningLattice_def, hb0, hb1, hb2, sub_zero, sub_zero]
  rw [hspan_b, span_sub_zero_eq_span_all_diffs b, span_sub_zero_eq_span_all_diffs a]
  congr 1
  ext d
  constructor
  · rintro ⟨i, j, rfl⟩
    refine ⟨σ.symm i, σ.symm j, ?_⟩
    have hi := hba (σ.symm i); rw [σ.apply_symm_apply] at hi
    have hj := hba (σ.symm j); rw [σ.apply_symm_apply] at hj
    rw [hi, hj]; ring
  · rintro ⟨i, j, rfl⟩
    refine ⟨σ i, σ j, ?_⟩
    rw [hba i, hba j]; ring

/-- Minimality characterization: a `ℤ`-submodule `Λ'` contains `spanningLattice Λ ⅄` if and only
if it contains all lifted endpoints when endpoint `0` is at the origin. -/
theorem spanningLattice_le_iff_lift_endpoints {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ]
    {⅄ : TorusTripod Λ} {t : ImmersedTripod Λ} (ht : Quotient.mk (tripodEquivSetoid Λ) t = ⅄)
    {Φ : ℂ ≃ᵢ ℂ}
    (hΦ : ∀ x : metricTripodGraph t.lengths, torusMk Λ (Φ x.1) = t.immersion x)
    (hΦ0 : Φ (metricTripodEndpoint t.lengths 0) = 0) (Λ' : Submodule ℤ ℂ) :
    spanningLattice Λ ⅄ ≤ Λ' ↔ ∀ i : Fin 3, Φ (metricTripodEndpoint t.lengths i) ∈ Λ' := by
  rw [spanningLattice_eq_span_lift_endpoints ht hΦ, hΦ0, sub_zero, sub_zero, Submodule.span_le]
  constructor
  · intro h i
    fin_cases i
    · rw [Fin.zero_eta, hΦ0]; exact Λ'.zero_mem
    · exact h (Set.mem_insert _ _)
    · exact h (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  · rintro h x (rfl | rfl)
    · exact h 1
    · exact h 2

/-- The volume of a tripod `vol(⅄) = covolume(Λ(⅄))`. -/
noncomputable def tripodVolume (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (⅄ : TorusTripod Λ) : ℝ :=
  ZLattice.covolume (spanningLattice Λ ⅄) volume

/-- Definitional formula for `TorusTripod.tripodVolume`. -/
theorem tripodVolume_def (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (⅄ : TorusTripod Λ) :
    tripodVolume Λ ⅄ = ZLattice.covolume (spanningLattice Λ ⅄) volume := by rfl

/-- Strict positivity of `tripodVolume Λ ⅄`. -/
theorem tripodVolume_pos (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (⅄ : TorusTripod Λ) :
    0 < tripodVolume Λ ⅄ := by
  rw [tripodVolume_def]
  exact ZLattice.covolume_pos (spanningLattice Λ ⅄) volume

/-- Evaluation of `tripodVolume Λ ⅄` as `Im(\bar{z} w)` on its canonical lift pair `(z, w)`. -/
theorem tripodVolume_eq_im_canonLiftPair (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (⅄ : TorusTripod Λ) :
    tripodVolume Λ ⅄ =
      (starRingEnd ℂ (canonicalLiftEquiv Λ ⅄).1.1 * (canonicalLiftEquiv Λ ⅄).1.2).im := by
  rw [tripodVolume_def, spanningLattice_def]
  exact covolume_span_pair_eq_im (canonicalLiftEquiv Λ ⅄).2.2.2.1

/-- The lattice index `n(⅄, Λ) = [Λ : Λ(⅄)]` of a geometric tripod in `Λ`. -/
noncomputable def latticeIndex (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (⅄ : TorusTripod Λ) : ℕ :=
  (spanningLattice Λ ⅄).toAddSubgroup.relIndex Λ.toAddSubgroup

/-- Definitional formula for `TorusTripod.latticeIndex`. -/
theorem latticeIndex_def (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (⅄ : TorusTripod Λ) :
    latticeIndex Λ ⅄ = (spanningLattice Λ ⅄).toAddSubgroup.relIndex Λ.toAddSubgroup := by rfl

private lemma perm_lengths_sq_of_tripodEquiv {Λ : Submodule ℤ ℂ} {t₁ t₂ : ImmersedTripod Λ}
    (h : TripodEquiv t₁ t₂) :
    ∑ i : Fin 3, t₁.lengths i ^ 2 = ∑ i : Fin 3, t₂.lengths i ^ 2 := by
  obtain ⟨ψ, h0, _⟩ := h
  obtain ⟨σ, hlen, _⟩ :=
    perm_of_isometryEquiv_metricTripodGraph t₁.lengths_pos t₂.lengths_pos ψ h0
  simp_rw [hlen]
  exact Equiv.sum_comp σ fun j ↦ t₂.lengths j ^ 2

/-- The `L₂` length `L₂(⅄) = (ℓ₀² + ℓ₁² + ℓ₂²)^{1/2}` of a geometric tripod on `FlatTorus Λ`. -/
noncomputable def l2Length {Λ : Submodule ℤ ℂ} (⅄ : TorusTripod Λ) : ℝ :=
  Quotient.lift (fun t : ImmersedTripod Λ ↦ √(∑ i : Fin 3, t.lengths i ^ 2))
    (fun _ _ h ↦ congrArg Real.sqrt (perm_lengths_sq_of_tripodEquiv h)) ⅄

/-- Representative evaluation of `TorusTripod.l2Length`. -/
@[simp] theorem l2Length_mk {Λ : Submodule ℤ ℂ} (t : ImmersedTripod Λ) :
    l2Length (Quotient.mk (tripodEquivSetoid Λ) t) = √(∑ i : Fin 3, t.lengths i ^ 2) := by rfl

/-- Strict positivity of `l2Length ⅄`. -/
theorem l2Length_pos {Λ : Submodule ℤ ℂ} (⅄ : TorusTripod Λ) : 0 < l2Length ⅄ := by
  induction ⅄ using Quotient.inductionOn with | h t =>
  rw [l2Length_mk]
  exact Real.sqrt_pos.mpr
    (Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (t.lengths_pos i)) Finset.univ_nonempty)

/-- Squared `L₂` length on an immersed representative equals the sum of squared leg lengths. -/
theorem l2Length_sq_mk {Λ : Submodule ℤ ℂ} (t : ImmersedTripod Λ) :
    l2Length (Quotient.mk (tripodEquivSetoid Λ) t) ^ 2 = ∑ i : Fin 3, t.lengths i ^ 2 := by
  rw [l2Length_mk, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]

/-- Squared `L₂` length in terms of `canonLengths` of the canonical lift pair. -/
theorem l2Length_sq_eq_sum_canonLengths {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ]
    (⅄ : TorusTripod Λ) :
    l2Length ⅄ ^ 2 = ∑ i : Fin 3,
      canonLengths (canonicalLiftEquiv Λ ⅄).1.1 (canonicalLiftEquiv Λ ⅄).1.2 i ^ 2 := by
  conv_lhs => rw [← (canonicalLiftEquiv Λ).symm_apply_apply ⅄, canonicalLiftEquiv_symm_apply,
    l2Length_sq_mk, tripodOfCanonLiftPair_lengths]

end SpanningLatticeAndLengths

section VolumeAndIndexRelations

/-- Twice the signed area `Im(\bar{z} w)` of `Δ(0, z, w)` expressed via its three leg lengths
`ℓ₀, ℓ₁, ℓ₂ = canonLengths z w`. -/
theorem im_conj_mul_eq_canonLengths {z w : ℂ} (hzw : 0 < (starRingEnd ℂ z * w).im) :
    (starRingEnd ℂ z * w).im =
      (√3 / 2) * (canonLengths z w 0 * canonLengths z w 1 +
        canonLengths z w 0 * canonLengths z w 2 +
        canonLengths z w 1 * canonLengths z w 2) := by
  let u := torricelliPoint z w
  let s := torricelliCoordS z w
  let t₁ := torricelliCoordT1 z w
  let t₂ := torricelliCoordT2 z w
  have hz : z = ((s : ℂ) + (t₁ : ℂ) * starRingEnd ℂ torricelliRoot) * u :=
    eq_torricelliCoord_mul_torricelliPoint_fst hzw
  have hw : w = ((s : ℂ) + (t₂ : ℂ) * torricelliRoot) * u :=
    eq_torricelliCoord_mul_torricelliPoint_snd hzw
  have hprod : starRingEnd ℂ z * w =
      ((s : ℂ) + (t₁ : ℂ) * torricelliRoot) * ((s : ℂ) + (t₂ : ℂ) * torricelliRoot) *
        ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    nth_rw 1 [hz]
    nth_rw 1 [hw]
    rw [map_mul, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_conj]
    have huu : starRingEnd ℂ u * u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc ((s : ℂ) + (t₁ : ℂ) * torricelliRoot) * starRingEnd ℂ u *
          (((s : ℂ) + (t₂ : ℂ) * torricelliRoot) * u)
      _ = ((s : ℂ) + (t₁ : ℂ) * torricelliRoot) * ((s : ℂ) + (t₂ : ℂ) * torricelliRoot) *
          (starRingEnd ℂ u * u) := by ring
      _ = _ := by rw [huu]
  have him_inner : (((s : ℂ) + (t₁ : ℂ) * torricelliRoot) *
      ((s : ℂ) + (t₂ : ℂ) * torricelliRoot)).im =
      (√3 / 2) * (s * t₁ + s * t₂ + t₁ * t₂) := by
    have hsq : torricelliRoot * torricelliRoot = -starRingEnd ℂ torricelliRoot := by
      simpa [sq] using torricelliRoot_sq
    rw [show ((s : ℂ) + (t₁ : ℂ) * torricelliRoot) * ((s : ℂ) + (t₂ : ℂ) * torricelliRoot) =
        ((s ^ 2 : ℝ) : ℂ) + ((s * t₁ + s * t₂ : ℝ) : ℂ) * torricelliRoot +
          ((t₁ * t₂ : ℝ) : ℂ) * (torricelliRoot * torricelliRoot) by push_cast; ring, hsq]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      torricelliRoot_im, Complex.neg_im, conj_torricelliRoot_im, zero_mul, add_zero, zero_add]
    ring
  simp only [hprod, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, him_inner,
    canonLengths_zero, canonLengths_one, canonLengths_two]
  dsimp [u, s, t₁, t₂]
  ring

/-- **Tripod volume in terms of `ℓ(⅄)` and `L₂(⅄)`**:
`tripodVolume Λ ⅄ = (√3 / 4) * (⅄.length ^ 2 - l2Length ⅄ ^ 2)`. -/
theorem tripodVolume_eq_lengths (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (⅄ : TorusTripod Λ) :
    tripodVolume Λ ⅄ = (√3 / 4) * (⅄.length ^ 2 - l2Length ⅄ ^ 2) := by
  let p := canonicalLiftEquiv Λ ⅄
  have hlen : ⅄.length =
      canonLengths p.1.1 p.1.2 0 + canonLengths p.1.1 p.1.2 1 + canonLengths p.1.1 p.1.2 2 := by
    conv_lhs => rw [← (canonicalLiftEquiv Λ).symm_apply_apply ⅄, canonicalLiftEquiv_symm_apply,
      length_mk, tripodOfCanonLiftPair_lengths, Fin.sum_univ_three]
  have hl2 : l2Length ⅄ ^ 2 =
      canonLengths p.1.1 p.1.2 0 ^ 2 + canonLengths p.1.1 p.1.2 1 ^ 2 +
        canonLengths p.1.1 p.1.2 2 ^ 2 := by
    rw [l2Length_sq_eq_sum_canonLengths, Fin.sum_univ_three]
  rw [tripodVolume_eq_im_canonLiftPair, im_conj_mul_eq_canonLengths p.2.2.2.1, hlen, hl2]
  change (√3 / 2) * (canonLengths p.1.1 p.1.2 0 * canonLengths p.1.1 p.1.2 1 +
      canonLengths p.1.1 p.1.2 0 * canonLengths p.1.1 p.1.2 2 +
      canonLengths p.1.1 p.1.2 1 * canonLengths p.1.1 p.1.2 2) = _
  ring

/-- **Index-covolume quotient formula**: `tripodVolume Λ ⅄ / covolume Λ = latticeIndex Λ ⅄`. -/
theorem tripodVolume_div_covolume_eq_latticeIndex (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (⅄ : TorusTripod Λ) :
    tripodVolume Λ ⅄ / ZLattice.covolume Λ volume = (latticeIndex Λ ⅄ : ℝ) := by
  have _ : IsZLattice ℝ Λ := isZLattice_of_torusTripod Λ ⅄
  rw [tripodVolume_def, latticeIndex_def]
  exact ZLattice.covolume_div_covolume_eq_relIndex' (spanningLattice Λ ⅄) Λ
    (spanningLattice_le Λ ⅄)

/-- **Index-covolume product formula**:
`(latticeIndex Λ ⅄ : ℝ) * covolume Λ = tripodVolume Λ ⅄`. -/
theorem latticeIndex_mul_covolume (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (⅄ : TorusTripod Λ) :
    (latticeIndex Λ ⅄ : ℝ) * ZLattice.covolume Λ volume = tripodVolume Λ ⅄ := by
  have _ : IsZLattice ℝ Λ := isZLattice_of_torusTripod Λ ⅄
  have hne : ZLattice.covolume Λ volume ≠ 0 := ZLattice.covolume_ne_zero Λ volume
  rw [← tripodVolume_div_covolume_eq_latticeIndex, div_mul_cancel₀ _ hne]

/-- Strict positivity of `latticeIndex Λ ⅄`. -/
theorem latticeIndex_pos (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (⅄ : TorusTripod Λ) :
    0 < latticeIndex Λ ⅄ := by
  have _ : IsZLattice ℝ Λ := isZLattice_of_torusTripod Λ ⅄
  have hcast : (0 : ℝ) < (latticeIndex Λ ⅄ : ℝ) := by
    rw [← tripodVolume_div_covolume_eq_latticeIndex]
    exact div_pos (tripodVolume_pos Λ ⅄) (ZLattice.covolume_pos Λ volume)
  exact_mod_cast hcast

/-- Every tripod has lattice index at least `1`. -/
theorem one_le_latticeIndex (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (⅄ : TorusTripod Λ) :
    1 ≤ latticeIndex Λ ⅄ :=
  Nat.succ_le_of_lt (latticeIndex_pos Λ ⅄)

/-- Finite relative index instance `[Λ : spanningLattice Λ ⅄] < ∞`. -/
instance instIsFiniteRelIndexSpanningLattice (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (⅄ : TorusTripod Λ) :
    (spanningLattice Λ ⅄).toAddSubgroup.IsFiniteRelIndex Λ.toAddSubgroup := by
  rw [AddSubgroup.isFiniteRelIndex_iff_relIndex_ne_zero, ← latticeIndex_def]
  exact (latticeIndex_pos Λ ⅄).ne'

/-- `latticeIndex Λ ⅄ = 1` if and only if `spanningLattice Λ ⅄ = Λ`. -/
theorem latticeIndex_eq_one_iff (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (⅄ : TorusTripod Λ) :
    latticeIndex Λ ⅄ = 1 ↔ spanningLattice Λ ⅄ = Λ := by
  rw [latticeIndex_def, AddSubgroup.relIndex_eq_one]
  exact ⟨fun h ↦ le_antisymm (spanningLattice_le Λ ⅄) h, fun h ↦ h.ge⟩

/-- **Unit-covolume index-volume equality**: when `covolume Λ = 1`, `latticeIndex Λ ⅄` equals
`tripodVolume Λ ⅄`. -/
theorem latticeIndex_eq_tripodVolume_of_covolume_one (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (hcov : ZLattice.covolume Λ volume = 1) (⅄ : TorusTripod Λ) :
    (latticeIndex Λ ⅄ : ℝ) = tripodVolume Λ ⅄ := by
  have h := latticeIndex_mul_covolume Λ ⅄
  rwa [hcov, mul_one] at h

/-- **Unit-covolume index-length formula**: when `covolume Λ = 1`,
`(latticeIndex Λ ⅄ : ℝ) = (√3 / 4) * (⅄.length ^ 2 - l2Length ⅄ ^ 2)`. -/
theorem latticeIndex_eq_lengths_of_covolume_one (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (hcov : ZLattice.covolume Λ volume = 1) (⅄ : TorusTripod Λ) :
    (latticeIndex Λ ⅄ : ℝ) = (√3 / 4) * (⅄.length ^ 2 - l2Length ⅄ ^ 2) := by
  rw [latticeIndex_eq_tripodVolume_of_covolume_one Λ hcov ⅄, tripodVolume_eq_lengths]

end VolumeAndIndexRelations

section SpanningLatticeFiniteness

private lemma sqrt_three_div_two_mul_norm_le_im {u v : ℂ}
    (huv : 0 < (starRingEnd ℂ u * v).im)
    (hge : π / 3 ≤ InnerProductGeometry.angle u v)
    (hle : InnerProductGeometry.angle u v ≤ 2 * π / 3) :
    (√3 / 2) * (‖u‖ * ‖v‖) ≤ (starRingEnd ℂ u * v).im := by
  let θ := InnerProductGeometry.angle u v
  have hcos_hi : Real.cos θ ≤ 1 / 2 := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨InnerProductGeometry.angle_nonneg u v, InnerProductGeometry.angle_le_pi u v⟩ hge
  have hcos_lo : -(1 / 2) ≤ Real.cos θ := by
    have hc : Real.cos (2 * π / 3) = -(1 / 2) := by
      rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    rw [← hc]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨InnerProductGeometry.angle_nonneg u v, InnerProductGeometry.angle_le_pi u v⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hle
  have hcos_sq : Real.cos θ ^ 2 ≤ 1 / 4 := by nlinarith
  have hinner : ⟪u, v⟫ = Real.cos θ * (‖u‖ * ‖v‖) :=
    (InnerProductGeometry.cos_angle_mul_norm_mul_norm u v).symm
  have hpyth : (starRingEnd ℂ u * v).im ^ 2 + ⟪u, v⟫ ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
    have hre : ⟪u, v⟫ = u.re * v.re + u.im * v.im := by
      rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    rw [hre, ← det_re_im_eq_im_conj_mul, mul_pow, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    ring
  have hsq_ge : ((√3 / 2) * (‖u‖ * ‖v‖)) ^ 2 ≤ (starRingEnd ℂ u * v).im ^ 2 := by
    have h3 : (√3 / 2 : ℝ) ^ 2 = 3 / 4 := by
      rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num
    rw [mul_pow, h3]
    have h1 : (starRingEnd ℂ u * v).im ^ 2 = (1 - Real.cos θ ^ 2) * (‖u‖ * ‖v‖) ^ 2 := by
      rw [hinner, mul_pow] at hpyth; linarith
    rw [h1]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  exact (sq_le_sq₀ (by positivity) huv.le).mp hsq_ge

private lemma side_le_of_mul_le_and_systole {r₀ C a b : ℝ} (hr₀ : 0 < r₀)
    (ha : r₀ ≤ a) (hb : r₀ ≤ b) (hab : (√3 / 2) * (a * b) ≤ C) :
    a ≤ 2 * C / (√3 * r₀) ∧ b ≤ 2 * C / (√3 * r₀) := by
  have ha0 : 0 ≤ √3 * a := mul_nonneg (Real.sqrt_nonneg 3) (hr₀.le.trans ha)
  have hb0 : 0 ≤ √3 * b := mul_nonneg (Real.sqrt_nonneg 3) (hr₀.le.trans hb)
  have hden : 0 < √3 * r₀ := by positivity
  exact ⟨(le_div_iff₀ hden).mpr (by nlinarith [mul_le_mul_of_nonneg_left hb ha0]),
    (le_div_iff₀ hden).mpr (by nlinarith [mul_le_mul_of_nonneg_left ha hb0])⟩

/-- **Finiteness of tripods with prescribed spanning sublattice**: for any discrete submodule `Λ`
and any `ℤ`-submodule `Λ₀`, only finitely many tripods `⅄ : TorusTripod Λ` satisfy
`spanningLattice Λ ⅄ = Λ₀`. -/
theorem finite_tripods_spanningLattice_eq_sublattice (Λ Λ₀ : Submodule ℤ ℂ)
    [DiscreteTopology Λ] :
    {⅄ : TorusTripod Λ | spanningLattice Λ ⅄ = Λ₀}.Finite := by
  by_cases hne : ({⅄ : TorusTripod Λ | spanningLattice Λ ⅄ = Λ₀}).Nonempty
  · obtain ⟨⅄₀, h⅄₀⟩ := hne
    let C := tripodVolume Λ ⅄₀
    obtain ⟨r₀, hr₀, hsyst⟩ := ZLattice.exists_pos_forall_mem_ne_zero_le_norm Λ
    let B := 2 * C / (√3 * r₀)
    refine (totalTripodSet_finite Λ (4 * B)).subset fun ⅄ h⅄ ↦ ?_
    let p := canonicalLiftEquiv Λ ⅄; let z := p.1.1; let w := p.1.2
    have hvol : (starRingEnd ℂ z * w).im = C := by
      change (starRingEnd ℂ (canonicalLiftEquiv Λ ⅄).1.1 *
        (canonicalLiftEquiv Λ ⅄).1.2).im = C
      rw [← tripodVolume_eq_im_canonLiftPair, tripodVolume_def, h⅄, ← h⅄₀, ← tripodVolume_def]
    have hzw : 0 < (starRingEnd ℂ z * w).im := p.2.2.2.1
    obtain ⟨h0z, hzw_ne, h0w, hA0, hAz, hAw⟩ := (allAnglesLtTwoPiDivThree_def 0 z w).mp p.2.2.2.2.1
    have hz_mem : z ∈ Λ := p.2.1; have hw_mem : w ∈ Λ := p.2.2.1
    have hsum_pi : ∠ z 0 w + ∠ 0 w z + ∠ w z 0 = π :=
      EuclideanGeometry.angle_add_angle_add_angle_eq_pi w h0z
    have hAz' : ∠ w z 0 < 2 * π / 3 := by rwa [EuclideanGeometry.angle_comm]
    have hmax : π / 3 ≤ ∠ z 0 w ∨ π / 3 ≤ ∠ w z 0 ∨ π / 3 ≤ ∠ 0 w z := by by_contra! hlt; linarith
    have hB_nonneg : 0 ≤ B :=
      div_nonneg (mul_nonneg zero_le_two (tripodVolume_pos Λ ⅄₀).le) (by positivity)
    have hnorm_bounds : ‖z‖ ≤ 2 * B ∧ ‖w‖ ≤ 2 * B := by
      rcases hmax with h0_ge | hz_ge | hw_ge
      · have h0_eq : ∠ z 0 w = InnerProductGeometry.angle z w := by
          change InnerProductGeometry.angle (z - 0) (w - 0) = _; rw [sub_zero, sub_zero]
        rw [h0_eq] at h0_ge hA0
        obtain ⟨hzB, hwB⟩ := side_le_of_mul_le_and_systole hr₀ (hsyst z hz_mem h0z.symm)
          (hsyst w hw_mem h0w.symm) (hvol ▸ sqrt_three_div_two_mul_norm_le_im hzw h0_ge hA0.le)
        exact ⟨by linarith, by linarith⟩
      · have hz_eq : ∠ w z 0 = InnerProductGeometry.angle (w - z) (-z) := by
          change InnerProductGeometry.angle (w - z) (0 - z) = _; rw [zero_sub]
        rw [hz_eq] at hz_ge hAz'
        have him_z : (starRingEnd ℂ (w - z) * (-z)).im = (starRingEnd ℂ z * w).im := by
          simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
        obtain ⟨hwzB, hzB⟩ := side_le_of_mul_le_and_systole (C := C) hr₀
          (hsyst (w - z) (Λ.sub_mem hw_mem hz_mem) (sub_ne_zero.mpr hzw_ne.symm))
          (hsyst (-z) (Λ.neg_mem hz_mem) (neg_ne_zero.mpr h0z.symm))
          (by rw [← hvol, ← him_z]
              exact sqrt_three_div_two_mul_norm_le_im (him_z.symm ▸ hzw) hz_ge hAz'.le)
        rw [norm_neg] at hzB
        have hw_le : ‖w‖ ≤ ‖z‖ + ‖w - z‖ := by simpa [add_comm] using norm_add_le z (w - z)
        exact ⟨by linarith, by linarith⟩
      · have hw_eq : ∠ 0 w z = InnerProductGeometry.angle (-w) (z - w) := by
          change InnerProductGeometry.angle (0 - w) (z - w) = _; rw [zero_sub]
        rw [hw_eq] at hw_ge hAw
        have him_w : (starRingEnd ℂ (-w) * (z - w)).im = (starRingEnd ℂ z * w).im := by
          simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
        obtain ⟨hwB, hzwB⟩ := side_le_of_mul_le_and_systole (C := C) hr₀
          (hsyst (-w) (Λ.neg_mem hw_mem) (neg_ne_zero.mpr h0w.symm))
          (hsyst (z - w) (Λ.sub_mem hz_mem hw_mem) (sub_ne_zero.mpr hzw_ne))
          (by rw [← hvol, ← him_w]
              exact sqrt_three_div_two_mul_norm_le_im (him_w.symm ▸ hzw) hw_ge hAw.le)
        rw [norm_neg] at hwB
        have hz_le : ‖z‖ ≤ ‖w‖ + ‖z - w‖ := by simpa [add_comm] using norm_add_le w (z - w)
        exact ⟨by linarith, by linarith⟩
    change ⅄.length ≤ 4 * B; rw [length_eq_norm_torricelliPoint]
    have htp_le : ‖torricelliPoint z w‖ ≤ ‖z‖ + ‖w‖ := by
      rw [torricelliPoint_def]; exact (norm_add_le _ _).trans (by simp [norm_torricelliRoot])
    linarith [hnorm_bounds.1, hnorm_bounds.2]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Set.finite_empty

/-- **Finiteness of spanning tripods**: for any discrete lattice `Λ` in `ℂ`, there are finitely
many geometric tripods `⅄ : TorusTripod Λ` with `spanningLattice Λ ⅄ = Λ`. -/
theorem finite_tripods_spanningLattice_eq (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] :
    {⅄ : TorusTripod Λ | spanningLattice Λ ⅄ = Λ}.Finite :=
  finite_tripods_spanningLattice_eq_sublattice Λ Λ

end SpanningLatticeFiniteness

section GaussianWitness

/-- The Gaussian integer lattice `ℤ[i] = Submodule.span ℤ {1, i} ⊂ ℂ`. -/
def gaussianIntLattice : Submodule ℤ ℂ :=
  Submodule.span ℤ ({(1 : ℂ), Complex.I} : Set ℂ)

/-- Definitional formula for `gaussianIntLattice`. -/
theorem gaussianIntLattice_def :
    gaussianIntLattice = Submodule.span ℤ ({(1 : ℂ), Complex.I} : Set ℂ) := by rfl

/-- Discrete topology on `gaussianIntLattice`. -/
instance instDiscreteTopologyGaussianIntLattice : DiscreteTopology gaussianIntLattice := by
  exact discreteTopology_span_pair (z := 1) (w := Complex.I) (by simp)

/-- Full `ℤ`-lattice instance on `gaussianIntLattice`. -/
instance instIsZLatticeGaussianIntLattice : IsZLattice ℝ gaussianIntLattice := by
  exact isZLattice_span_pair (z := 1) (w := Complex.I) (by simp)

/-- `gaussianIntLattice` has unit covolume. -/
theorem covolume_gaussianIntLattice : ZLattice.covolume gaussianIntLattice volume = 1 := by
  rw [gaussianIntLattice_def, covolume_span_pair_eq_im (by simp)]
  simp

/-- `(1, i)` lies in the canonical sector `CanonLiftPair L` for any lattice `L` containing
`1` and `i`. -/
theorem one_I_mem_canonLiftPair {L : Submodule ℤ ℂ} (h1 : (1 : ℂ) ∈ L) (hI : Complex.I ∈ L) :
    ((1 : ℂ), Complex.I) ∈ CanonLiftPair L := by
  have him : 0 < (starRingEnd ℂ (1 : ℂ) * Complex.I).im := by simp
  have hAng : AllAnglesLtTwoPiDivThree 0 1 Complex.I :=
    (exists_isStrictFermatPoint_iff_allAnglesLt_of_im_ne_zero
      (by simp : (starRingEnd ℂ ((1 : ℂ) - 0) * (Complex.I - 0)).im ≠ 0)).mp
      ⟨_, isStrictFermatPoint_unitI⟩
  have hu_re : 0 < (torricelliPoint 1 Complex.I).re := by
    rw [torricelliPoint_def]
    simp only [mul_one, Complex.add_re, Complex.mul_re, torricelliRoot_re, conj_torricelliRoot_re,
      conj_torricelliRoot_im, Complex.I_re, Complex.I_im, mul_zero, sub_neg_eq_add, zero_add]
    positivity
  have hu_im : 0 < (torricelliPoint 1 Complex.I).im := by
    rw [torricelliPoint_def]
    simp only [mul_one, Complex.add_im, Complex.mul_im, torricelliRoot_im, conj_torricelliRoot_re,
      conj_torricelliRoot_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero]
    positivity
  have harg0 : 0 ≤ Complex.arg (torricelliPoint 1 Complex.I) :=
    Complex.arg_nonneg_iff.mpr hu_im.le
  have harg1 : Complex.arg (torricelliPoint 1 Complex.I) < 2 * π / 3 := by
    have hlt2 : Complex.arg (torricelliPoint 1 Complex.I) < π / 2 :=
      (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu_re))).2
    linarith [Real.pi_pos]
  exact ⟨h1, hI, him, hAng, harg0, harg1⟩

/-- The canonical inscribed tripod of `Δ(0, 1, i)` on `FlatTorus gaussianIntLattice`. -/
noncomputable def gaussianUnitTripod : TorusTripod gaussianIntLattice :=
  (canonicalLiftEquiv gaussianIntLattice).symm
    ⟨((1 : ℂ), Complex.I), one_I_mem_canonLiftPair
      (Submodule.subset_span (Set.mem_insert _ _))
      (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩

/-- Canonical lift pair of `gaussianUnitTripod` is `(1, i)`. -/
@[simp] theorem canonicalLiftEquiv_gaussianUnitTripod :
    ((canonicalLiftEquiv gaussianIntLattice gaussianUnitTripod).1 : ℂ × ℂ) = (1, Complex.I) := by
  exact congrArg Subtype.val ((canonicalLiftEquiv gaussianIntLattice).apply_symm_apply _)

/-- Concrete witness on `ℤ[i]`: `gaussianUnitTripod` has spanning lattice `ℤ[i]`, unit tripod
volume, and lattice index `1`. -/
theorem gaussianUnitTripod_properties :
    spanningLattice gaussianIntLattice gaussianUnitTripod = gaussianIntLattice ∧
      tripodVolume gaussianIntLattice gaussianUnitTripod = 1 ∧
      latticeIndex gaussianIntLattice gaussianUnitTripod = 1 := by
  have hpair := canonicalLiftEquiv_gaussianUnitTripod
  have hspan : spanningLattice gaussianIntLattice gaussianUnitTripod = gaussianIntLattice := by
    rw [spanningLattice_def, hpair, gaussianIntLattice_def]
  have hvol : tripodVolume gaussianIntLattice gaussianUnitTripod = 1 := by
    rw [tripodVolume_def, hspan, covolume_gaussianIntLattice]
  have hind : latticeIndex gaussianIntLattice gaussianUnitTripod = 1 :=
    (latticeIndex_eq_one_iff gaussianIntLattice gaussianUnitTripod).mpr hspan
  exact ⟨hspan, hvol, hind⟩

end GaussianWitness

end TorusTripod

end Papers.arxiv_2111_01891
