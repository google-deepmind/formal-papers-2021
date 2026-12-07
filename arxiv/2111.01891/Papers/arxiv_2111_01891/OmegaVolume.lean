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

public import PaperLib.Geometry.Euclidean.FermatTorricelli.Basic
public import PaperLib.Geometry.Euclidean.FermatTorricelli.Complex
public import PaperLib.NumberTheory.GeometryOfNumbers.PrimitiveCounting.GaussDirichlet
public import Papers.arxiv_2111_01891.TripodDefs
public import Papers.arxiv_2111_01891.FermatSteiner
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Volume of the Tripod Counting Region

Volume computation for the four-dimensional tripod counting region in `ℂ × ℂ` under standard Lean
axioms: volume-preserving Torricelli coordinate change, equilateral triangle fiber at `u = 1`,
complex multiplication scaling, boundedness, null frontier, and volume `√3 * π / 24`.

## Main declarations
* `TorusTripod.omegaTripod`, `TorusTripod.omegaTripodStrict`, `TorusTripod.torricelliCoordEquiv`,
  `TorusTripod.measurePreserving_torricelliCoordEquiv`, `TorusTripod.phiOmega`,
  `TorusTripod.phiOmegaStrict`, `TorusTripod.phiOmegaSlice`, `TorusTripod.phiOmegaStrictSlice`,
  `TorusTripod.unitEquilateralTriangle`, `TorusTripod.phiOmegaStrictSlice_one_eq_interior`,
  `TorusTripod.phiOmegaSlice_one_ae_eq`, `TorusTripod.one_notMem_phiOmegaSlice_one`,
  `TorusTripod.volume_real_phiOmegaSlice`, `TorusTripod.isBounded_omegaTripod`,
  `TorusTripod.volume_frontier_omegaTripod`, `TorusTripod.volume_real_omegaTripod`.

## Source correspondence
Formalizes `\label{sec:volumes}`, `\label{lemma:volume}` (`\eqref{eq:volomega}`),
`\label{lem:u-1-region}`, and `\label{lem:u-region}` (with `\Omega^{\downY}` of
`\label{cor:latticepoint}`) of `Tripods_on_the_Torus_v7.tex`
(`arXiv:2111.01891v1`).

## Source notes
- In `\label{lem:u-1-region}` (`Tripods_on_the_Torus_v7.tex`, lines 861–866), the fiber
  `\phi(\Omega^\downY)_1` is stated to equal `\Delta(0, 1, e^{-i\pi/3})`. Since `\Omega^\downY`
  imposes `\arg(z) < \arg(w)`, at `z = 1` one has `w = 1`, so `1 \notin \phi(\Omega^\downY)_1`
  (`TorusTripod.one_notMem_phiOmegaSlice_one`); `\overline{\phi(\Omega^\downY)_1} = \Delta` and
  Lebesgue a.e. equality hold (`TorusTripod.phiOmegaSlice_one_ae_eq`).
-/

public section
open MeasureTheory Set Filter Bornology EuclideanGeometry
open scoped Real ComplexConjugate ENNReal Topology Pointwise

namespace Papers.arxiv_2111_01891
namespace TorusTripod

/-- The weak-angle tripod counting region `Ω^⅄ ⊆ ℂ × ℂ`. -/
noncomputable def omegaTripod : Set (ℂ × ℂ) :=
  {p : ℂ × ℂ | Complex.arg p.1 < Complex.arg p.2 ∧ Complex.arg p.2 < π + Complex.arg p.1 ∧
    AllAnglesLeTwoPiDivThree 0 p.1 p.2 ∧ ‖torricelliPoint p.1 p.2‖ ≤ 1 ∧
    0 ≤ Complex.arg (torricelliPoint p.1 p.2) ∧ Complex.arg (torricelliPoint p.1 p.2) < 2 * π / 3}
/-- Definitional formula for `TorusTripod.omegaTripod`. -/
theorem omegaTripod_def : omegaTripod =
    {p : ℂ × ℂ | Complex.arg p.1 < Complex.arg p.2 ∧ Complex.arg p.2 < π + Complex.arg p.1 ∧
      AllAnglesLeTwoPiDivThree 0 p.1 p.2 ∧ ‖torricelliPoint p.1 p.2‖ ≤ 1 ∧
      0 ≤ Complex.arg (torricelliPoint p.1 p.2) ∧
      Complex.arg (torricelliPoint p.1 p.2) < 2 * π / 3} := by rfl
/-- Membership characterization for `TorusTripod.omegaTripod`. -/
@[simp, grind =] theorem mem_omegaTripod_iff {p : ℂ × ℂ} :
    p ∈ omegaTripod ↔ Complex.arg p.1 < Complex.arg p.2 ∧ Complex.arg p.2 < π + Complex.arg p.1 ∧
      AllAnglesLeTwoPiDivThree 0 p.1 p.2 ∧ ‖torricelliPoint p.1 p.2‖ ≤ 1 ∧
      0 ≤ Complex.arg (torricelliPoint p.1 p.2) ∧
      Complex.arg (torricelliPoint p.1 p.2) < 2 * π / 3 := by rfl
/-- The strict canonical-lift tripod counting region in `ℂ × ℂ` matching `CanonLiftPair Λ`. -/
noncomputable def omegaTripodStrict : Set (ℂ × ℂ) :=
  {p : ℂ × ℂ | 0 < (starRingEnd ℂ p.1 * p.2).im ∧ AllAnglesLtTwoPiDivThree 0 p.1 p.2 ∧
    ‖torricelliPoint p.1 p.2‖ ≤ 1 ∧ 0 ≤ Complex.arg (torricelliPoint p.1 p.2) ∧
    Complex.arg (torricelliPoint p.1 p.2) < 2 * π / 3}
/-- Definitional formula for `TorusTripod.omegaTripodStrict`. -/
theorem omegaTripodStrict_def : omegaTripodStrict =
    {p : ℂ × ℂ | 0 < (starRingEnd ℂ p.1 * p.2).im ∧ AllAnglesLtTwoPiDivThree 0 p.1 p.2 ∧
      ‖torricelliPoint p.1 p.2‖ ≤ 1 ∧ 0 ≤ Complex.arg (torricelliPoint p.1 p.2) ∧
      Complex.arg (torricelliPoint p.1 p.2) < 2 * π / 3} := by rfl
/-- Membership characterization for `TorusTripod.omegaTripodStrict`. -/
@[simp, grind =] theorem mem_omegaTripodStrict_iff {p : ℂ × ℂ} :
    p ∈ omegaTripodStrict ↔
      0 < (starRingEnd ℂ p.1 * p.2).im ∧ AllAnglesLtTwoPiDivThree 0 p.1 p.2 ∧
      ‖torricelliPoint p.1 p.2‖ ≤ 1 ∧ 0 ≤ Complex.arg (torricelliPoint p.1 p.2) ∧
      Complex.arg (torricelliPoint p.1 p.2) < 2 * π / 3 := by rfl
/-- Every strict canonical-lift pair in `omegaTripodStrict` lies in `omegaTripod`. -/
theorem omegaTripodStrict_subset_omegaTripod : omegaTripodStrict ⊆ omegaTripod :=
  fun _ ⟨him, hAng, hnorm, harg0, harg1⟩ ↦
    let ⟨_, _, h1, h2⟩ := canonLiftPair_arg_lt him hAng harg0 harg1
    ⟨h1, h2, hAng.le, hnorm, harg0, harg1⟩
/-- Positivity `0 < Im(\bar{z} w)` from `z ≠ 0`, `w ≠ 0`, and `arg z < arg w < π + arg z`. -/
theorem im_conj_mul_pos_of_arg_lt {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (h1 : Complex.arg z < Complex.arg w) (h2 : Complex.arg w < π + Complex.arg z) :
    0 < (starRingEnd ℂ z * w).im := by
  have hz_eq : starRingEnd ℂ z = (‖z‖ : ℂ) * Complex.exp (((-z.arg : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I]; congr 1; push_cast; ring
  have hprod : starRingEnd ℂ z * w =
      ((‖z‖ * ‖w‖ : ℝ) : ℂ) * Complex.exp (((w.arg - z.arg : ℝ) : ℂ) * Complex.I) := by
    rw [hz_eq]; conv_lhs => rhs; rw [(Complex.norm_mul_exp_arg_mul_I w).symm]
    rw [show (‖z‖ : ℂ) * Complex.exp (((-z.arg : ℝ) : ℂ) * Complex.I) *
        ((‖w‖ : ℂ) * Complex.exp ((w.arg : ℂ) * Complex.I)) = ((‖z‖ * ‖w‖ : ℝ) : ℂ) *
        (Complex.exp (((-z.arg : ℝ) : ℂ) * Complex.I) * Complex.exp ((w.arg : ℂ) * Complex.I)) by
        push_cast; ring, ← Complex.exp_add]; congr 2; rw [← add_mul, ← Complex.ofReal_add]
    congr 1; ring
  rw [hprod, Complex.exp_mul_I, Complex.im_ofReal_mul, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
  exact mul_pos (mul_pos (norm_pos_iff.mpr hz) (norm_pos_iff.mpr hw))
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
/-- The Torricelli linear change of coordinates `(z, w) ↦ (z, torricelliPoint z w)` on `ℂ × ℂ`. -/
noncomputable def torricelliCoordEquiv : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) where
  toFun p := (p.1, torricelliPoint p.1 p.2)
  invFun q := (q.1, starRingEnd ℂ torricelliRoot * q.1 + torricelliRoot * q.2)
  map_add' _ _ := Prod.ext rfl (by
    simp only [Prod.fst_add, Prod.snd_add, torricelliPoint_def]; ring)
  map_smul' _ _ := Prod.ext rfl (by
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, torricelliPoint_def,
      Complex.real_smul]; ring)
  left_inv _ := Prod.ext rfl (eq_of_torricelliPoint_eq rfl).symm
  right_inv q := Prod.ext rfl (torricelliPoint_inv q.1 q.2)
  continuous_toFun := Continuous.prodMk continuous_fst <| by
    rw [show (fun p : ℂ × ℂ ↦ torricelliPoint p.1 p.2) = fun p ↦
        torricelliRoot * p.1 + starRingEnd ℂ torricelliRoot * p.2 from
        funext fun p ↦ torricelliPoint_def p.1 p.2]; fun_prop
  continuous_invFun := by fun_prop
/-- Forward evaluation of `TorusTripod.torricelliCoordEquiv`. -/
@[simp] theorem torricelliCoordEquiv_apply (p : ℂ × ℂ) :
    torricelliCoordEquiv p = (p.1, torricelliPoint p.1 p.2) := by rfl
/-- Inverse evaluation of `TorusTripod.torricelliCoordEquiv`. -/
@[simp] theorem torricelliCoordEquiv_symm_apply (q : ℂ × ℂ) : torricelliCoordEquiv.symm q =
    (q.1, starRingEnd ℂ torricelliRoot * q.1 + torricelliRoot * q.2) := by rfl
private lemma det_complex_equiv (f : ℂ ≃L[ℝ] ℂ) :
    f.toLinearMap.det = (f 1).re * (f Complex.I).im - (f Complex.I).re * (f 1).im := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  have hM := fun i j ↦
    LinearMap.toMatrix_apply Complex.basisOneI Complex.basisOneI f.toLinearMap i j
  rw [hM 0 0, hM 1 1, hM 0 1, hM 1 0]; simp [Complex.basisOneI]
private lemma volume_image_complex_mul (u : ℂ) (S : Set ℂ) :
    volume ((u * ·) '' S) = ENNReal.ofReal (‖u‖ ^ 2) * volume S := by
  rcases eq_or_ne u 0 with rfl | hu
  · rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · rw [show ((0 : ℂ) * ·) '' S = {0} by
        ext z; simp only [mem_image, zero_mul, mem_singleton_iff]
        exact ⟨fun ⟨_, _, hz⟩ ↦ hz.symm, fun hz ↦ ⟨hne.some, hne.some_mem, hz.symm⟩⟩,
        measure_singleton]; simp
  · let e : ℂ ≃L[ℝ] ℂ :=
      { toFun := (u * ·), invFun := (u⁻¹ * ·), map_add' := mul_add u
        map_smul' := fun _ _ ↦ by simp only [RingHom.id_apply, Complex.real_smul]; ring
        left_inv := inv_mul_cancel_left₀ hu, right_inv := mul_inv_cancel_left₀ hu
        continuous_toFun := continuous_const.mul continuous_id
        continuous_invFun := continuous_const.mul continuous_id }
    change volume (e '' S) = _
    rw [Measure.addHaar_image_continuousLinearEquiv volume e S, det_complex_equiv,
      show (e 1).re * (e Complex.I).im - (e Complex.I).re * (e 1).im = ‖u‖ ^ 2 by
        change (u * 1).re * (u * Complex.I).im - (u * Complex.I).re * (u * 1).im = ‖u‖ ^ 2
        simp only [mul_one, Complex.mul_I_re, Complex.mul_I_im, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply]; ring, abs_of_nonneg (sq_nonneg _)]

/-- `torricelliCoordEquiv` preserves four-dimensional Lebesgue `volume` on `ℂ × ℂ`. -/
theorem measurePreserving_torricelliCoordEquiv :
    MeasurePreserving torricelliCoordEquiv volume volume := by
  refine ⟨torricelliCoordEquiv.continuous.measurable, ?_⟩; rw [Measure.volume_eq_prod]; symm
  refine Measure.prod_eq (μ := (volume : Measure ℂ)) (ν := (volume : Measure ℂ)) fun A B hA hB ↦ ?_
  rw [Measure.map_apply torricelliCoordEquiv.continuous.measurable (hA.prod hB),
    Measure.prod_apply (torricelliCoordEquiv.continuous.measurable (hA.prod hB))]
  have hslice : ∀ z : ℂ, volume (Prod.mk z ⁻¹' (torricelliCoordEquiv ⁻¹' (A ×ˢ B))) =
      A.indicator (fun _ ↦ volume B) z := fun z ↦ by
    by_cases hz : z ∈ A
    · rw [indicator_of_mem hz, show Prod.mk z ⁻¹' (torricelliCoordEquiv ⁻¹' (A ×ˢ B)) =
          (fun x ↦ -(starRingEnd ℂ torricelliRoot * z) + x) ⁻¹' ((torricelliRoot * ·) '' B) by
        ext w; simp only [mem_preimage, torricelliCoordEquiv_apply, mem_prod, mem_image,
          neg_add_eq_sub]
        refine ⟨fun ⟨_, hwB⟩ ↦ ⟨torricelliPoint z w, hwB, ?_⟩, fun ⟨u, huB, hw⟩ ↦ ?_⟩
        · linear_combination (eq_of_torricelliPoint_eq (z := z) (w := w) rfl).symm
        · exact ⟨hz, (by linear_combination -hw :
            w = starRingEnd ℂ torricelliRoot * z + torricelliRoot * u) ▸
              (torricelliPoint_inv z u).symm ▸ huB⟩,
        measure_preimage_add, volume_image_complex_mul, norm_torricelliRoot]; simp
    · rw [indicator_of_notMem hz, show Prod.mk z ⁻¹' (torricelliCoordEquiv ⁻¹' (A ×ˢ B)) = ∅ by
        ext w; simp [hz]]; simp
  simp_rw [hslice]; rw [lintegral_indicator hA, setLIntegral_const, mul_comm]

/-- Image `φ(Ω^⅄)` of `omegaTripod` under `torricelliCoordEquiv`. -/
noncomputable def phiOmega : Set (ℂ × ℂ) := torricelliCoordEquiv '' omegaTripod
/-- Definitional formula for `TorusTripod.phiOmega`. -/
theorem phiOmega_def : phiOmega = torricelliCoordEquiv '' omegaTripod := by rfl
/-- Membership characterization for `TorusTripod.phiOmega`. -/
@[simp, grind =] theorem mem_phiOmega_iff {q : ℂ × ℂ} :
    q ∈ phiOmega ↔
      Complex.arg q.1 < Complex.arg (starRingEnd ℂ torricelliRoot * q.1 + torricelliRoot * q.2) ∧
      Complex.arg (starRingEnd ℂ torricelliRoot * q.1 + torricelliRoot * q.2) <
        π + Complex.arg q.1 ∧
      AllAnglesLeTwoPiDivThree 0 q.1 (starRingEnd ℂ torricelliRoot * q.1 + torricelliRoot * q.2) ∧
      ‖q.2‖ ≤ 1 ∧ 0 ≤ Complex.arg q.2 ∧ Complex.arg q.2 < 2 * π / 3 := by
  rw [phiOmega_def, torricelliCoordEquiv.image_eq_preimage_symm]; simp [torricelliPoint_inv]
/-- Image of `omegaTripodStrict` under `torricelliCoordEquiv`. -/
noncomputable def phiOmegaStrict : Set (ℂ × ℂ) := torricelliCoordEquiv '' omegaTripodStrict
/-- Definitional formula for `TorusTripod.phiOmegaStrict`. -/
theorem phiOmegaStrict_def : phiOmegaStrict = torricelliCoordEquiv '' omegaTripodStrict := by rfl
/-- Membership characterization for `TorusTripod.phiOmegaStrict`. -/
@[simp, grind =] theorem mem_phiOmegaStrict_iff {q : ℂ × ℂ} :
    q ∈ phiOmegaStrict ↔
      0 < (starRingEnd ℂ q.1 * (starRingEnd ℂ torricelliRoot * q.1 + torricelliRoot * q.2)).im ∧
      AllAnglesLtTwoPiDivThree 0 q.1 (starRingEnd ℂ torricelliRoot * q.1 + torricelliRoot * q.2) ∧
      ‖q.2‖ ≤ 1 ∧ 0 ≤ Complex.arg q.2 ∧ Complex.arg q.2 < 2 * π / 3 := by
  rw [phiOmegaStrict_def, torricelliCoordEquiv.image_eq_preimage_symm]; simp [torricelliPoint_inv]
/-- Inclusion `phiOmegaStrict ⊆ phiOmega`. -/
theorem phiOmegaStrict_subset_phiOmega : phiOmegaStrict ⊆ phiOmega :=
  image_mono omegaTripodStrict_subset_omegaTripod

/-- Horizontal fiber `φ(Ω^⅄)_u = {z ∈ ℂ | (z, u) ∈ phiOmega}` over `u : ℂ`. -/
noncomputable def phiOmegaSlice (u : ℂ) : Set ℂ := {z : ℂ | (z, u) ∈ phiOmega}
/-- Definitional formula for `TorusTripod.phiOmegaSlice`. -/
theorem phiOmegaSlice_def (u : ℂ) : phiOmegaSlice u = {z : ℂ | (z, u) ∈ phiOmega} := by rfl
/-- Membership characterization for `TorusTripod.phiOmegaSlice`. -/
@[simp, grind =] theorem mem_phiOmegaSlice_iff {u z : ℂ} :
    z ∈ phiOmegaSlice u ↔ (z, u) ∈ phiOmega := by rfl
/-- Horizontal fiber `{z ∈ ℂ | (z, u) ∈ phiOmegaStrict}` over `u : ℂ`. -/
noncomputable def phiOmegaStrictSlice (u : ℂ) : Set ℂ := {z : ℂ | (z, u) ∈ phiOmegaStrict}
/-- Definitional formula for `TorusTripod.phiOmegaStrictSlice`. -/
theorem phiOmegaStrictSlice_def (u : ℂ) :
    phiOmegaStrictSlice u = {z : ℂ | (z, u) ∈ phiOmegaStrict} := by rfl
/-- Membership characterization for `TorusTripod.phiOmegaStrictSlice`. -/
@[simp, grind =] theorem mem_phiOmegaStrictSlice_iff {u z : ℂ} :
    z ∈ phiOmegaStrictSlice u ↔ (z, u) ∈ phiOmegaStrict := by rfl
/-- Inclusion `phiOmegaStrictSlice u ⊆ phiOmegaSlice u` for every `u : ℂ`. -/
theorem phiOmegaStrictSlice_subset_phiOmegaSlice (u : ℂ) :
    phiOmegaStrictSlice u ⊆ phiOmegaSlice u := fun _ hz ↦ phiOmegaStrict_subset_phiOmega hz

/-- The closed unit equilateral triangle `Δ(0, 1, e^{-iπ/3}) ⊆ ℂ`. -/
noncomputable def unitEquilateralTriangle : Set ℂ :=
  convexHull ℝ ({0, 1, starRingEnd ℂ torricelliRoot} : Set ℂ)
/-- Definitional formula for `TorusTripod.unitEquilateralTriangle`. -/
theorem unitEquilateralTriangle_def :
    unitEquilateralTriangle = convexHull ℝ ({0, 1, starRingEnd ℂ torricelliRoot} : Set ℂ) := by rfl
private noncomputable def triCoordEquiv : (ℝ × ℝ) ≃L[ℝ] ℂ where
  toFun p := (p.1 : ℂ) + (p.2 : ℂ) * starRingEnd ℂ torricelliRoot
  invFun z := (z.re + z.im / √3, -2 * z.im / √3)
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring
  map_smul' _ _ := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, Complex.real_smul]
    push_cast; ring
  left_inv _ := by
    have hs3 : (√3 : ℝ) ≠ 0 := by positivity
    refine Prod.ext ?_ ?_ <;>
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, conj_torricelliRoot_re, conj_torricelliRoot_im] <;>
      field_simp [hs3] <;> ring
  right_inv _ := by
    have hs3 : (√3 : ℝ) ≠ 0 := by positivity
    refine Complex.ext ?_ ?_ <;>
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, conj_torricelliRoot_re, conj_torricelliRoot_im] <;>
      field_simp [hs3] <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def stdSimplex2 : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
private def openSimplex2 : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}
private lemma convexHull_stdSimplex2 :
    convexHull ℝ ({(0, 0), (1, 0), (0, 1)} : Set (ℝ × ℝ)) = stdSimplex2 := by
  have hconv : Convex ℝ stdSimplex2 := fun ⟨_, _⟩ ⟨_, _, _⟩ ⟨_, _⟩ ⟨_, _, _⟩ _ _ _ _ _ ↦
    ⟨by dsimp; positivity, by dsimp; positivity, by dsimp; nlinarith⟩
  refine Subset.antisymm (convexHull_min (by rintro p (rfl | rfl | rfl) <;> simp [stdSimplex2])
    hconv) fun ⟨a, b⟩ ⟨ha, hb, hab⟩ ↦ ?_
  let S : Set (ℝ × ℝ) := {(0, 0), (1, 0), (0, 1)}
  have h0 : (0, 0) ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
  have h1 : (1, 0) ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
  have h2 : (0, 1) ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
  by_cases hsum : a + b = 0
  · simpa [show a = 0 by linarith, show b = 0 by linarith] using h0
  · have hpos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hsum)
    have hedge := (convex_convexHull ℝ S) h1 h2 (div_nonneg ha hpos.le) (div_nonneg hb hpos.le)
      (by field_simp [hpos.ne'])
    convert (convex_convexHull ℝ S) h0 hedge (sub_nonneg.mpr hab) hpos.le (by ring) using 1
    refine Prod.ext ?_ ?_ <;> dsimp <;> field_simp [hpos.ne'] <;> ring
private lemma isOpen_openSimplex2 : IsOpen openSimplex2 :=
  (isOpen_lt continuous_const continuous_fst).inter <|
    (isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const)
private lemma isCompact_stdSimplex2 : IsCompact stdSimplex2 :=
  ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
    |>.of_isClosed_subset ((isClosed_le continuous_const continuous_fst).inter <|
      (isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
    (fun ⟨_, _⟩ ⟨ha, hb, hab⟩ ↦ ⟨⟨ha, by linarith⟩, ⟨hb, by linarith⟩⟩)
private lemma interior_stdSimplex2 : interior stdSimplex2 = openSimplex2 := by
  refine Subset.antisymm ?_
    (interior_maximal (fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1.le, h2.le, h3.le⟩) isOpen_openSimplex2)
  intro p hp; obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  have hb : ∀ δ₁ δ₂ : ℝ, |δ₁| < r → |δ₂| < r → (p.1 + δ₁, p.2 + δ₂) ∈ stdSimplex2 :=
    fun δ₁ δ₂ h₁ h₂ ↦ hball <| by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; simpa [Real.dist_eq] using ⟨h₁, h₂⟩
  have hh : |-(r / 2)| < r ∧ |r / 2| < r ∧ |(0 : ℝ)| < r := by
    rw [abs_neg, abs_zero, abs_of_pos (half_pos hr)]; exact ⟨half_lt_self hr, half_lt_self hr, hr⟩
  exact ⟨by linarith [(hb (-(r / 2)) 0 hh.1 hh.2.2).1],
    by linarith [(hb 0 (-(r / 2)) hh.2.2 hh.1).2.1],
    by linarith [(hb (r / 2) 0 hh.2.1 hh.2.2).2.2]⟩
private lemma unitEquilateralTriangle_eq_image_stdSimplex2 :
    unitEquilateralTriangle = triCoordEquiv '' stdSimplex2 := by
  change unitEquilateralTriangle = (triCoordEquiv : (ℝ × ℝ) →ₗ[ℝ] ℂ) '' stdSimplex2
  rw [unitEquilateralTriangle_def, ← convexHull_stdSimplex2, LinearMap.image_convexHull]
  simp [image_insert_eq, triCoordEquiv]
private lemma interior_unitEquilateralTriangle_eq_image_openSimplex2 :
    interior unitEquilateralTriangle = triCoordEquiv '' openSimplex2 := by
  rw [unitEquilateralTriangle_eq_image_stdSimplex2]
  change interior (triCoordEquiv.toHomeomorph '' stdSimplex2) = _
  rw [← triCoordEquiv.toHomeomorph.image_interior, interior_stdSimplex2]; rfl

/-- Barycentric parametrization of the closed unit equilateral triangle `Δ(0, 1, e^{-iπ/3})`. -/
theorem mem_unitEquilateralTriangle_iff {z : ℂ} :
    z ∈ unitEquilateralTriangle ↔ ∃ a ≥ (0 : ℝ), ∃ b ≥ (0 : ℝ), a + b ≤ 1 ∧
      z = (a : ℂ) + (b : ℂ) * starRingEnd ℂ torricelliRoot := by
  rw [unitEquilateralTriangle_eq_image_stdSimplex2]
  simp only [mem_image, Prod.exists, stdSimplex2, mem_ofPred_eq, triCoordEquiv,
    ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  exact ⟨fun ⟨a, b, ⟨ha, hb, hab⟩, hz⟩ ↦ ⟨a, ha, b, hb, hab, hz.symm⟩,
    fun ⟨a, ha, b, hb, hab, hz⟩ ↦ ⟨a, b, ⟨ha, hb, hab⟩, hz.symm⟩⟩
/-- Barycentric parametrization of `interior unitEquilateralTriangle`. -/
theorem mem_interior_unitEquilateralTriangle_iff {z : ℂ} :
    z ∈ interior unitEquilateralTriangle ↔ ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), a + b < 1 ∧
      z = (a : ℂ) + (b : ℂ) * starRingEnd ℂ torricelliRoot := by
  rw [interior_unitEquilateralTriangle_eq_image_openSimplex2]
  simp only [mem_image, Prod.exists, openSimplex2, mem_ofPred_eq, triCoordEquiv,
    ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  exact ⟨fun ⟨a, b, ⟨ha, hb, hab⟩, hz⟩ ↦ ⟨a, ha, b, hb, hab, hz.symm⟩,
    fun ⟨a, ha, b, hb, hab, hz⟩ ↦ ⟨a, b, ⟨ha, hb, hab⟩, hz.symm⟩⟩
/-- Compactness of `unitEquilateralTriangle`. -/
theorem isCompact_unitEquilateralTriangle : IsCompact unitEquilateralTriangle :=
  unitEquilateralTriangle_eq_image_stdSimplex2 ▸
    isCompact_stdSimplex2.image triCoordEquiv.continuous
private lemma phiOmegaStrictSlice_eq_image_interior {u : ℂ} (hu0 : u ≠ 0) (hu_norm : ‖u‖ ≤ 1)
    (hu_arg0 : 0 ≤ Complex.arg u) (hu_arg1 : Complex.arg u < 2 * π / 3) :
    phiOmegaStrictSlice u = (u * ·) '' interior unitEquilateralTriangle := by
  ext z; rw [mem_phiOmegaStrictSlice_iff, mem_phiOmegaStrict_iff]; constructor
  · rintro ⟨him, hAng, _, _, _⟩
    let w := starRingEnd ℂ torricelliRoot * z + torricelliRoot * u
    have hpt : torricelliPoint z w = u := torricelliPoint_inv z u
    obtain ⟨hs, ht1, ht2⟩ := (allAnglesLtTwoPiDivThree_zero_iff_torricelliCoords him).mp hAng
    have hsum := torricelliCoordS_add_t1_add_t2 (z := z) (w := w) (by rw [hpt]; exact hu0)
    have hz_eq := eq_torricelliCoord_mul_torricelliPoint_fst him; rw [hpt, mul_comm] at hz_eq
    exact ⟨(torricelliCoordS z w : ℂ) + (torricelliCoordT1 z w : ℂ) * starRingEnd ℂ torricelliRoot,
      mem_interior_unitEquilateralTriangle_iff.mpr
        ⟨torricelliCoordS z w, hs, torricelliCoordT1 z w, ht1, by linarith, rfl⟩, hz_eq.symm⟩
  · rintro ⟨z₁, hz₁, rfl⟩
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_interior_unitEquilateralTriangle_iff.mp hz₁
    let z₁ := (a : ℂ) + (b : ℂ) * starRingEnd ℂ torricelliRoot
    let w₁ := starRingEnd ℂ torricelliRoot * z₁ + torricelliRoot * 1
    let w := starRingEnd ℂ torricelliRoot * (u * z₁) + torricelliRoot * u
    have hw_mul : w = u * w₁ := by dsimp [w, w₁]; ring
    have hc : 0 < 1 - a - b := by linarith
    have hw₁_eq : w₁ = (a : ℂ) + ((1 - a - b : ℝ) : ℂ) * torricelliRoot := by
      calc w₁ = (a : ℂ) * starRingEnd ℂ torricelliRoot +
              (b : ℂ) * (starRingEnd ℂ torricelliRoot) ^ 2 + torricelliRoot := by
                dsimp [w₁, z₁]; ring
        _ = (a : ℂ) * (1 - torricelliRoot) + (b : ℂ) * (-torricelliRoot) + torricelliRoot := by
              rw [conj_torricelliRoot_sq, eq_sub_of_add_eq' torricelliRoot_add_conj]
        _ = (a : ℂ) + ((1 - a - b : ℝ) : ℂ) * torricelliRoot := by push_cast; ring
    have him₁ : 0 < (starRingEnd ℂ z₁ * w₁).im := by
      rw [hw₁_eq, show (starRingEnd ℂ z₁ * ((a : ℂ) + ((1 - a - b : ℝ) : ℂ) * torricelliRoot)).im =
          (√3 / 2) * (a * b + a * (1 - a - b) + b * (1 - a - b)) by
        dsimp [z₁]; simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_re,
          Complex.add_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, torricelliRoot_re,
          torricelliRoot_im]; ring]; positivity
    have him : 0 < (starRingEnd ℂ (u * z₁) * w).im := by
      rw [hw_mul, show starRingEnd ℂ (u * z₁) * (u * w₁) =
          ((‖u‖ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ z₁ * w₁) by
        rw [map_mul, show starRingEnd ℂ u * starRingEnd ℂ z₁ * (u * w₁) =
            (u * starRingEnd ℂ u) * (starRingEnd ℂ z₁ * w₁) by ring,
          Complex.mul_conj, Complex.normSq_eq_norm_sq], Complex.im_ofReal_mul]
      exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hu0)) him₁
    have hpt : torricelliPoint (u * z₁) w = u := torricelliPoint_inv (u * z₁) u
    have hz_coord := eq_torricelliCoord_mul_torricelliPoint_fst him
    rw [hpt, mul_comm _ u] at hz_coord
    have hp_eq : (a, b) = (torricelliCoordS (u * z₁) w, torricelliCoordT1 (u * z₁) w) :=
      triCoordEquiv.injective (mul_left_cancel₀ hu0 hz_coord)
    have hsum := torricelliCoordS_add_t1_add_t2 (z := u * z₁) (w := w) (by rw [hpt]; exact hu0)
    have hs : torricelliCoordS (u * z₁) w = a := (Prod.mk.inj hp_eq).1.symm
    have ht1 : torricelliCoordT1 (u * z₁) w = b := (Prod.mk.inj hp_eq).2.symm
    have ht2 : torricelliCoordT2 (u * z₁) w = 1 - a - b := by linarith
    exact ⟨him, (allAnglesLtTwoPiDivThree_zero_iff_torricelliCoords him).mpr
      ⟨hs ▸ ha, ht1 ▸ hb, ht2 ▸ hc⟩, hu_norm, hu_arg0, hu_arg1⟩
/-- The strict slice `phiOmegaStrictSlice 1` equals `interior unitEquilateralTriangle`. -/
theorem phiOmegaStrictSlice_one_eq_interior :
    phiOmegaStrictSlice 1 = interior unitEquilateralTriangle := by
  simpa using phiOmegaStrictSlice_eq_image_interior one_ne_zero (by simp) (by simp)
    (by rw [Complex.arg_one]; positivity)
/-- Exact multiplication equivariance `phiOmegaStrictSlice u = (u * ·) '' phiOmegaStrictSlice 1`. -/
theorem phiOmegaStrictSlice_eq_image_mul {u : ℂ} (hu0 : u ≠ 0) (hu_norm : ‖u‖ ≤ 1)
    (hu_arg0 : 0 ≤ Complex.arg u) (hu_arg1 : Complex.arg u < 2 * π / 3) :
    phiOmegaStrictSlice u = (u * ·) '' phiOmegaStrictSlice 1 :=
  phiOmegaStrictSlice_one_eq_interior.symm ▸
    phiOmegaStrictSlice_eq_image_interior hu0 hu_norm hu_arg0 hu_arg1
/-- At `u = 0`, `phiOmegaSlice 0` is empty. -/
theorem phiOmegaSlice_zero : phiOmegaSlice 0 = ∅ := by
  ext z; simp only [mem_phiOmegaSlice_iff, mem_phiOmega_iff, mul_zero, add_zero,
    mem_empty_iff_false, iff_false, not_and]; intro harg1 harg2 _ _ _ _
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [mul_zero] at harg1; exact lt_irrefl _ harg1
  · have hw0 : starRingEnd ℂ torricelliRoot * z ≠ 0 :=
      mul_ne_zero (by rw [← norm_ne_zero_iff, norm_conj_torricelliRoot]; exact one_ne_zero) hz0
    have him_pos := im_conj_mul_pos_of_arg_lt hz0 hw0 harg1 harg2
    rw [show starRingEnd ℂ z * (starRingEnd ℂ torricelliRoot * z) =
        starRingEnd ℂ torricelliRoot * ((‖z‖ ^ 2 : ℝ) : ℂ) by
      rw [show starRingEnd ℂ z * (starRingEnd ℂ torricelliRoot * z) =
          starRingEnd ℂ torricelliRoot * (z * starRingEnd ℂ z) by ring,
        Complex.mul_conj, Complex.normSq_eq_norm_sq],
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
      conj_torricelliRoot_im] at him_pos
    nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hz0), Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
/-- At `u = 0`, `phiOmegaStrictSlice 0` is empty. -/
theorem phiOmegaStrictSlice_zero : phiOmegaStrictSlice 0 = ∅ :=
  Set.eq_empty_of_subset (phiOmegaStrictSlice_subset_phiOmegaSlice 0) phiOmegaSlice_zero
/-- Every weak slice `phiOmegaSlice u` is contained in `(u * ·) '' unitEquilateralTriangle`. -/
theorem phiOmegaSlice_subset_image_unitEquilateralTriangle (u : ℂ) :
    phiOmegaSlice u ⊆ (u * ·) '' unitEquilateralTriangle := by
  rcases eq_or_ne u 0 with rfl | hu0
  · rw [phiOmegaSlice_zero]; exact empty_subset _
  · intro z hz; obtain ⟨harg1, harg2, hAng, _, _, _⟩ := mem_phiOmega_iff.mp hz
    let w := starRingEnd ℂ torricelliRoot * z + torricelliRoot * u
    rcases eq_or_ne z 0 with rfl | hz0
    · exact ⟨0, subset_convexHull ℝ _ (by simp), by simp⟩
    · rcases eq_or_ne w 0 with hw0 | hw0
      · have hpt : torricelliPoint z w = u := torricelliPoint_inv z u
        rw [torricelliPoint_def, hw0, mul_zero, add_zero] at hpt
        have hz_eq : z = u * starRingEnd ℂ torricelliRoot := by
          calc z = (starRingEnd ℂ torricelliRoot * torricelliRoot) * z := by
                rw [conj_mul_torricelliRoot, one_mul]
            _ = (torricelliRoot * z) * starRingEnd ℂ torricelliRoot := by ring
            _ = u * starRingEnd ℂ torricelliRoot := by rw [hpt]
        exact ⟨starRingEnd ℂ torricelliRoot, subset_convexHull ℝ _ (by simp), hz_eq.symm⟩
      · have him := im_conj_mul_pos_of_arg_lt hz0 hw0 harg1 harg2
        have hpt : torricelliPoint z w = u := torricelliPoint_inv z u
        obtain ⟨hs, ht1, ht2⟩ := (allAnglesLeTwoPiDivThree_zero_iff_torricelliCoords him).mp hAng
        have hsum := torricelliCoordS_add_t1_add_t2 (z := z) (w := w) (by rw [hpt]; exact hu0)
        have hz_eq := eq_torricelliCoord_mul_torricelliPoint_fst him; rw [hpt, mul_comm] at hz_eq
        exact ⟨(torricelliCoordS z w : ℂ) +
            (torricelliCoordT1 z w : ℂ) * starRingEnd ℂ torricelliRoot,
          mem_unitEquilateralTriangle_iff.mpr
            ⟨torricelliCoordS z w, hs, torricelliCoordT1 z w, ht1, by linarith, rfl⟩, hz_eq.symm⟩
/-- Inclusion `interior unitEquilateralTriangle ⊆ phiOmegaSlice 1`. -/
theorem interior_unitEquilateralTriangle_subset_phiOmegaSlice_one :
    interior unitEquilateralTriangle ⊆ phiOmegaSlice 1 :=
  phiOmegaStrictSlice_one_eq_interior ▸ phiOmegaStrictSlice_subset_phiOmegaSlice 1
/-- Inclusion `phiOmegaSlice 1 ⊆ unitEquilateralTriangle`. -/
theorem phiOmegaSlice_one_subset_unitEquilateralTriangle :
    phiOmegaSlice 1 ⊆ unitEquilateralTriangle := by
  simpa using phiOmegaSlice_subset_image_unitEquilateralTriangle 1
/-- Boundary-vertex counterexample at `u = 1`: `1 ∈ unitEquilateralTriangle` yet
`1 ∉ phiOmegaSlice 1` because `w = 1` violates `arg z < arg w`. -/
theorem one_notMem_phiOmegaSlice_one :
    (1 : ℂ) ∈ unitEquilateralTriangle ∧ (1 : ℂ) ∉ phiOmegaSlice 1 := by
  refine ⟨subset_convexHull ℝ _ (by simp), fun h ↦ ?_⟩
  have hlt := (mem_phiOmega_iff.mp h).1; dsimp only at hlt
  rw [mul_one, mul_one, add_comm, torricelliRoot_add_conj] at hlt; exact lt_irrefl _ hlt
/-- The closure of `phiOmegaSlice 1` is `unitEquilateralTriangle`. -/
theorem closure_phiOmegaSlice_one : closure (phiOmegaSlice 1) = unitEquilateralTriangle := by
  have hne : (interior unitEquilateralTriangle).Nonempty := ⟨triCoordEquiv (1 / 3, 1 / 3), by
    rw [interior_unitEquilateralTriangle_eq_image_openSimplex2]
    exact ⟨(1 / 3, 1 / 3), ⟨by norm_num, by norm_num, by norm_num⟩, rfl⟩⟩
  have hcl := (convex_convexHull ℝ ({0, 1, starRingEnd ℂ torricelliRoot} : Set ℂ)
    ).closure_interior_eq_closure_of_nonempty_interior hne
  have hinc := closure_mono interior_unitEquilateralTriangle_subset_phiOmegaSlice_one
  exact Subset.antisymm (closure_minimal phiOmegaSlice_one_subset_unitEquilateralTriangle
    isCompact_unitEquilateralTriangle.isClosed) (subset_closure.trans (hcl.symm.subset.trans hinc))

/-- `phiOmegaStrictSlice 1` agrees `volume`-almost everywhere with `unitEquilateralTriangle`. -/
theorem phiOmegaStrictSlice_one_ae_eq :
    phiOmegaStrictSlice 1 =ᵐ[volume] unitEquilateralTriangle := by
  have hfr : volume (frontier unitEquilateralTriangle) = 0 :=
    Convex.addHaar_frontier volume (convex_convexHull ℝ _)
  have hsub : unitEquilateralTriangle \ interior unitEquilateralTriangle ⊆
      frontier unitEquilateralTriangle := fun _ ⟨hz1, hz2⟩ ↦ ⟨subset_closure hz1, hz2⟩
  rw [phiOmegaStrictSlice_one_eq_interior, ae_eq_set]
  exact ⟨by simp [sdiff_eq_empty.mpr interior_subset], measure_mono_null hsub hfr⟩

/-- Exact planar Lebesgue measure of `unitEquilateralTriangle`: `ENNReal.ofReal (√3 / 4)`. -/
theorem volume_unitEquilateralTriangle :
    volume unitEquilateralTriangle = ENNReal.ofReal (√3 / 4) := by
  let L : ℂ ≃L[ℝ] ℂ := Complex.equivRealProdCLM.trans triCoordEquiv
  let Tℂ : Set ℂ := Complex.measurableEquivRealProd.symm '' stdSimplex2
  rw [show unitEquilateralTriangle = L '' Tℂ by
    rw [unitEquilateralTriangle_eq_image_stdSimplex2, ← image_comp]; congr 1,
    Measure.addHaar_image_continuousLinearEquiv volume L Tℂ]
  have hdet : |L.toLinearMap.det| = √3 / 2 := by
    rw [det_complex_equiv, show L 1 = 1 by simp [L, triCoordEquiv],
      show L Complex.I = starRingEnd ℂ torricelliRoot by simp [L, triCoordEquiv],
      Complex.one_re, Complex.one_im, conj_torricelliRoot_re, conj_torricelliRoot_im,
      show (1 : ℝ) * -(√3 / 2) - 1 / 2 * 0 = -(√3 / 2) by ring, abs_neg,
      abs_of_pos (by positivity)]
  have hvol_Tℂ : volume Tℂ = volume stdSimplex2 := by
    dsimp only [Tℂ]; rw [Complex.measurableEquivRealProd.symm.image_eq_preimage_symm,
      MeasurableEquiv.symm_symm, ← Measure.map_apply Complex.measurableEquivRealProd.measurable
        isCompact_stdSimplex2.isClosed.measurableSet,
      Complex.volume_preserving_equiv_real_prod.map_eq]
  have hvol_simplex : volume stdSimplex2 = ENNReal.ofReal (1 / 2) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply isCompact_stdSimplex2.isClosed.measurableSet]
    have hslice : ∀ a : ℝ, volume (Prod.mk a ⁻¹' stdSimplex2) =
        (Icc (0 : ℝ) 1).indicator (fun x ↦ ENNReal.ofReal (1 - x)) a := fun a ↦ by
      by_cases ha : a ∈ Icc (0 : ℝ) 1
      · rw [indicator_of_mem ha, show Prod.mk a ⁻¹' stdSimplex2 = Icc 0 (1 - a) by
          ext b; simp only [mem_preimage, stdSimplex2, mem_ofPred_eq, mem_Icc]
          exact ⟨fun ⟨_, hb, hab⟩ ↦ ⟨hb, by linarith⟩,
            fun ⟨hb, hab⟩ ↦ ⟨ha.1, hb, by linarith⟩⟩, Real.volume_Icc, sub_zero]
      · rw [indicator_of_notMem ha, show Prod.mk a ⁻¹' stdSimplex2 = ∅ by
          ext b; simp only [mem_preimage, stdSimplex2, mem_ofPred_eq, mem_empty_iff_false,
            iff_false, not_and]; intro ha0 _ hab; exact ha ⟨ha0, by linarith⟩]; simp
    simp_rw [hslice]
    have hint : IntegrableOn (fun x : ℝ ↦ 1 - x) (Ioc 0 1) volume :=
      ((continuous_const.sub continuous_id).intervalIntegrable 0 1).1
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun x : ℝ ↦ 1 - x :=
      (ae_restrict_mem measurableSet_Ioc).mono fun _ hx ↦ sub_nonneg.mpr hx.2
    rw [lintegral_indicator measurableSet_Icc, ← setLIntegral_congr Ioc_ae_eq_Icc,
      ← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub intervalIntegrable_const
        (continuous_id'.intervalIntegrable 0 1), intervalIntegral.integral_const, integral_id]
    norm_num
  rw [hdet, hvol_Tℂ, hvol_simplex, ← ENNReal.ofReal_mul (by positivity)]; ring_nf

/-- Almost-everywhere characterization of `phiOmegaSlice u` for nonzero `u` in the unit sector. -/
theorem phiOmegaSlice_ae_eq_image_unitEquilateralTriangle {u : ℂ} (hu0 : u ≠ 0)
    (hu_norm : ‖u‖ ≤ 1) (hu_arg0 : 0 ≤ Complex.arg u) (hu_arg1 : Complex.arg u < 2 * π / 3) :
    phiOmegaSlice u =ᵐ[volume] (u * ·) '' unitEquilateralTriangle := by
  have hsub1 : (u * ·) '' interior unitEquilateralTriangle ⊆ phiOmegaSlice u :=
    phiOmegaStrictSlice_eq_image_interior hu0 hu_norm hu_arg0 hu_arg1 ▸
      phiOmegaStrictSlice_subset_phiOmegaSlice u
  have h0 : volume (unitEquilateralTriangle \ interior unitEquilateralTriangle) = 0 := by
    simpa [phiOmegaStrictSlice_one_eq_interior] using (ae_eq_set.mp phiOmegaStrictSlice_one_ae_eq).2
  have heq_diff : volume (((u * ·) '' unitEquilateralTriangle) \
      ((u * ·) '' interior unitEquilateralTriangle)) = 0 := by
    rw [← image_sdiff (mul_right_injective₀ hu0), volume_image_complex_mul, h0, mul_zero]
  rw [ae_eq_set]
  exact ⟨by simp [sdiff_eq_empty.mpr (phiOmegaSlice_subset_image_unitEquilateralTriangle u)],
    measure_mono_null (sdiff_subset_sdiff_right hsub1) heq_diff⟩
/-- `phiOmegaSlice 1` agrees `volume`-almost everywhere with `unitEquilateralTriangle`. -/
theorem phiOmegaSlice_one_ae_eq : phiOmegaSlice 1 =ᵐ[volume] unitEquilateralTriangle := by
  simpa using phiOmegaSlice_ae_eq_image_unitEquilateralTriangle one_ne_zero (by simp) (by simp)
    (by rw [Complex.arg_one]; positivity)
/-- Real planar area of `unitEquilateralTriangle`: `√3 / 4`. -/
theorem volume_real_unitEquilateralTriangle : volume.real unitEquilateralTriangle = √3 / 4 := by
  rw [Measure.real, volume_unitEquilateralTriangle, ENNReal.toReal_ofReal (by positivity)]
/-- Exact planar area of `phiOmegaStrictSlice u` over the unit `120°` sector. -/
theorem volume_real_phiOmegaStrictSlice {u : ℂ} (hu_norm : ‖u‖ ≤ 1)
    (hu_arg0 : 0 ≤ Complex.arg u) (hu_arg1 : Complex.arg u < 2 * π / 3) :
    volume.real (phiOmegaStrictSlice u) = (√3 / 4) * ‖u‖ ^ 2 := by
  rcases eq_or_ne u 0 with rfl | hu0
  · rw [phiOmegaStrictSlice_zero]; simp
  · rw [phiOmegaStrictSlice_eq_image_mul hu0 hu_norm hu_arg0 hu_arg1, Measure.real,
      volume_image_complex_mul, measure_congr phiOmegaStrictSlice_one_ae_eq,
      volume_unitEquilateralTriangle, ← ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.toReal_ofReal (by positivity), mul_comm]
/-- Exact planar area of `phiOmegaSlice u` over the unit `120°` sector. -/
theorem volume_real_phiOmegaSlice {u : ℂ} (hu_norm : ‖u‖ ≤ 1)
    (hu_arg0 : 0 ≤ Complex.arg u) (hu_arg1 : Complex.arg u < 2 * π / 3) :
    volume.real (phiOmegaSlice u) = (√3 / 4) * ‖u‖ ^ 2 := by
  rcases eq_or_ne u 0 with rfl | hu0
  · rw [phiOmegaSlice_zero]; simp
  · rw [Measure.real,
      measure_congr (phiOmegaSlice_ae_eq_image_unitEquilateralTriangle hu0 hu_norm hu_arg0 hu_arg1),
      volume_image_complex_mul, volume_unitEquilateralTriangle, ← ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.toReal_ofReal (by positivity), mul_comm]
/-- Real planar area of `phiOmegaSlice 1`: `√3 / 4`. -/
theorem volume_real_phiOmegaSlice_one : volume.real (phiOmegaSlice 1) = √3 / 4 := by
  simpa using volume_real_phiOmegaSlice (u := 1) (by simp) (by simp)
    (by rw [Complex.arg_one]; positivity)
/-- Real planar area of `phiOmegaStrictSlice 1`: `√3 / 4`. -/
theorem volume_real_phiOmegaStrictSlice_one : volume.real (phiOmegaStrictSlice 1) = √3 / 4 := by
  simpa using volume_real_phiOmegaStrictSlice (u := 1) (by simp) (by simp)
    (by rw [Complex.arg_one]; positivity)

private local instance instIsAddHaarMeasureVolumeComplexProd :
    Measure.IsAddHaarMeasure (volume : Measure (ℂ × ℂ)) :=
  Measure.prod.instIsAddHaarMeasure volume volume
private noncomputable def openUnitSector : Set ℂ :=
  {u : ℂ | 0 < ‖u‖ ∧ ‖u‖ < 1 ∧ 0 < Complex.arg u ∧ Complex.arg u < 2 * π / 3}
private noncomputable def closedUnitSector : Set ℂ :=
  Complex.polarCoord.symm '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * π / 3))
private def fiberMulSet (U T : Set ℂ) : Set (ℂ × ℂ) :=
  (fun p : ℂ × ℂ ↦ (p.1 * p.2, p.1)) '' (U ×ˢ T)
private noncomputable def phiOpenModel : Set (ℂ × ℂ) :=
  fiberMulSet openUnitSector (interior unitEquilateralTriangle)
private noncomputable def phiClosedModel : Set (ℂ × ℂ) :=
  fiberMulSet closedUnitSector unitEquilateralTriangle
private lemma isOpen_openUnitSector : IsOpen openUnitSector := by
  have hsub : openUnitSector = Complex.polarCoord.source ∩
      Complex.polarCoord ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) (2 * π / 3)) := by
    ext u; simp only [openUnitSector, mem_ofPred_eq, mem_inter_iff, mem_preimage,
      Complex.polarCoord_source, Complex.polarCoord_apply, mem_prod, mem_Ioo]
    refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨?_, ⟨h1, h2⟩, ⟨h3, h4⟩⟩,
      fun ⟨_, ⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨h1, h2, h3, h4⟩⟩
    rw [Complex.mem_slitPlane_iff_not_le_zero]; rintro ⟨hre, him⟩
    simp only [Complex.zero_re, Complex.zero_im] at hre him
    rcases eq_or_lt_of_le hre with hre0 | hneg
    · have hu0 : u = 0 := Complex.ext hre0 him; simp [hu0] at h1
    · linarith [Complex.arg_eq_pi_iff.mpr ⟨hneg, him⟩, Real.pi_pos]
  exact hsub ▸ Complex.polarCoord.continuousOn.isOpen_inter_preimage
    Complex.polarCoord.open_source (isOpen_Ioo.prod isOpen_Ioo)
private lemma isCompact_closedUnitSector : IsCompact closedUnitSector :=
  (isCompact_Icc.prod isCompact_Icc).image <| by
    rw [show (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
        fun p : ℝ × ℝ ↦ (p.1 : ℂ) * ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I) from
        funext Complex.polarCoord_symm_apply]; fun_prop
private lemma isOpen_phiOpenModel : IsOpen phiOpenModel := by
  have heq : phiOpenModel =
      {q : ℂ × ℂ | q.2 ∈ openUnitSector ∧ q.2⁻¹ * q.1 ∈ interior unitEquilateralTriangle} := by
    ext ⟨z, u⟩; simp only [phiOpenModel, fiberMulSet, mem_image, Prod.exists, mem_prod,
      Prod.mk.injEq, mem_ofPred_eq]; constructor
    · rintro ⟨w, z₁, ⟨hw, hz₁⟩, rfl, rfl⟩
      exact ⟨hw, (inv_mul_cancel_left₀ (norm_pos_iff.mp hw.1) z₁).symm ▸ hz₁⟩
    · rintro ⟨hu, hz⟩
      exact ⟨u, u⁻¹ * z, ⟨hu, hz⟩, mul_inv_cancel_left₀ (norm_pos_iff.mp hu.1) z, rfl⟩
  exact heq ▸ ((continuousOn_snd.inv₀ fun q hq h0 ↦ by
      have hpos : 0 < ‖q.2‖ := hq.1; simp [h0] at hpos).mul continuousOn_fst
    ).isOpen_inter_preimage (isOpen_openUnitSector.preimage continuous_snd) isOpen_interior
private lemma isCompact_phiClosedModel : IsCompact phiClosedModel :=
  (isCompact_closedUnitSector.prod isCompact_unitEquilateralTriangle).image (by fun_prop)
private lemma phiOpenModel_subset_phiOmegaStrict : phiOpenModel ⊆ phiOmegaStrict := by
  rintro _ ⟨⟨u, z₁⟩, ⟨⟨hu_pos, hu_lt1, hu_arg0, hu_arg1⟩, hz₁⟩, rfl⟩
  dsimp only at hu_pos hu_lt1 hu_arg0 hu_arg1 hz₁; change u * z₁ ∈ phiOmegaStrictSlice u
  rw [phiOmegaStrictSlice_eq_image_interior (norm_pos_iff.mp hu_pos) hu_lt1.le hu_arg0.le hu_arg1]
  exact ⟨z₁, hz₁, rfl⟩
private lemma phiOmega_subset_phiClosedModel : phiOmega ⊆ phiClosedModel := by
  rintro ⟨z, u⟩ hq; rcases eq_or_ne u 0 with rfl | hu0
  · rw [← mem_phiOmegaSlice_iff, phiOmegaSlice_zero] at hq; exact absurd hq (notMem_empty z)
  · obtain ⟨z₁, hz₁, rfl⟩ := phiOmegaSlice_subset_image_unitEquilateralTriangle u hq
    obtain ⟨_, _, _, hu_norm, hu_arg0, hu_arg1⟩ := mem_phiOmega_iff.mp hq
    dsimp only at hu_norm hu_arg0 hu_arg1
    refine ⟨(u, z₁), ⟨⟨(‖u‖, u.arg), ⟨⟨norm_nonneg u, hu_norm⟩, ⟨hu_arg0, hu_arg1.le⟩⟩, ?_⟩,
      hz₁⟩, rfl⟩
    rw [Complex.polarCoord_symm_apply]; dsimp only
    rw [Complex.ofReal_cos, Complex.ofReal_sin]; exact Complex.norm_mul_cos_add_sin_mul_I u
private lemma volume_fiberMulSet {U T : Set ℂ} (hm : MeasurableSet (fiberMulSet U T))
    (hU : MeasurableSet U) (hT : volume T = ENNReal.ofReal (√3 / 4)) :
    volume (fiberMulSet U T) = ∫⁻ u in U, ENNReal.ofReal ((√3 / 4) * ‖u‖ ^ 2) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hm]
  have hslice : ∀ u : ℂ, volume ((fun z ↦ (z, u)) ⁻¹' fiberMulSet U T) =
      U.indicator (fun w ↦ ENNReal.ofReal ((√3 / 4) * ‖w‖ ^ 2)) u := fun u ↦ by
    by_cases hu : u ∈ U
    · rw [indicator_of_mem hu, show (fun z ↦ (z, u)) ⁻¹' fiberMulSet U T = (u * ·) '' T by
        ext z; simp only [mem_preimage, fiberMulSet, mem_image, Prod.exists, mem_prod]
        exact ⟨fun ⟨w, z₁, ⟨_, hz₁⟩, hp⟩ ↦ ⟨z₁, hz₁, (Prod.mk.inj hp).2 ▸ (Prod.mk.inj hp).1⟩,
          fun ⟨z₁, hz₁, hz⟩ ↦ ⟨u, z₁, ⟨hu, hz₁⟩, Prod.ext hz rfl⟩⟩,
        volume_image_complex_mul, hT, ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
    · rw [indicator_of_notMem hu, show (fun z ↦ (z, u)) ⁻¹' fiberMulSet U T = ∅ by
        ext z; simp only [mem_preimage, fiberMulSet, mem_image, Prod.exists, mem_prod,
          mem_empty_iff_false, iff_false, not_exists, not_and]
        exact fun _ _ hm hp ↦ hu ((Prod.mk.inj hp).2 ▸ hm.1)]; simp
  simp_rw [hslice]; exact lintegral_indicator hU _
private lemma lintegral_sector_norm_sq {S : Set ℂ} {I_r I_θ : Set ℝ}
    (hS : MeasurableSet S) (hIr_m : MeasurableSet I_r) (hIθ_m : MeasurableSet I_θ)
    (hsub : I_r ×ˢ I_θ ⊆ polarCoord.target)
    (hIr : I_r =ᵐ[volume] Ioc (0 : ℝ) 1) (hIθ : I_θ =ᵐ[volume] Icc (0 : ℝ) (2 * π / 3))
    (hp : ∀ p ∈ polarCoord.target, Complex.polarCoord.symm p ∈ S ↔ p ∈ I_r ×ˢ I_θ) :
    (∫⁻ u in S, ENNReal.ofReal ((√3 / 4) * ‖u‖ ^ 2)) = ENNReal.ofReal (√3 * π / 24) := by
  rw [← lintegral_indicator hS, ← Complex.lintegral_comp_polarCoord_symm]
  have hcongr : EqOn
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 •
        S.indicator (fun u ↦ ENNReal.ofReal ((√3 / 4) * ‖u‖ ^ 2)) (Complex.polarCoord.symm p))
      ((I_r ×ˢ I_θ).indicator fun p : ℝ × ℝ ↦ ENNReal.ofReal ((√3 / 4) * p.1 ^ 3))
      polarCoord.target := fun p hp_mem ↦ by
    dsimp only; have hp1_pos : 0 < p.1 := hp_mem.1
    by_cases hmem : Complex.polarCoord.symm p ∈ S
    · rw [indicator_of_mem hmem, indicator_of_mem ((hp p hp_mem).mp hmem),
        Complex.norm_polarCoord_symm, abs_of_pos hp1_pos, smul_eq_mul,
        ← ENNReal.ofReal_mul hp1_pos.le]; congr 1; ring
    · rw [indicator_of_notMem hmem,
        indicator_of_notMem (fun h ↦ hmem ((hp p hp_mem).mpr h)), smul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hcongr,
    ← lintegral_indicator polarCoord.open_target.measurableSet, indicator_indicator,
    inter_eq_right.mpr hsub, lintegral_indicator (hIr_m.prod hIθ_m), Measure.volume_eq_prod,
    setLIntegral_prod _ (by fun_prop)]
  simp_rw [setLIntegral_const]
  rw [lintegral_mul_const _ (by fun_prop), setLIntegral_congr hIr, measure_congr hIθ,
    Real.volume_Icc, sub_zero]
  have hint : IntegrableOn (fun r : ℝ ↦ (√3 / 4) * r ^ 3) (Ioc 0 1) volume :=
    ((continuous_const.mul (continuous_pow 3)).intervalIntegrable 0 1).1
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun r : ℝ ↦ (√3 / 4) * r ^ 3 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ by
      have hr0 : 0 ≤ r := hr.1.le; positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul, integral_pow, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring
private lemma volume_phiOpenModel : volume phiOpenModel = ENNReal.ofReal (√3 * π / 24) := by
  rw [phiOpenModel, volume_fiberMulSet isOpen_phiOpenModel.measurableSet
    isOpen_openUnitSector.measurableSet (by
      rw [← phiOmegaStrictSlice_one_eq_interior, measure_congr phiOmegaStrictSlice_one_ae_eq,
        volume_unitEquilateralTriangle])]
  refine lintegral_sector_norm_sq isOpen_openUnitSector.measurableSet measurableSet_Ioo
    measurableSet_Ioo (fun ⟨r, _⟩ ⟨⟨hr0, _⟩, ⟨_, _⟩⟩ ↦ ⟨hr0, by linarith [Real.pi_pos],
      by linarith [Real.pi_pos]⟩) Ioo_ae_eq_Ioc (Ioo_ae_eq_Ioc.trans Ioc_ae_eq_Icc) fun p hp_mem ↦
    ?_
  have hright := Complex.polarCoord.right_inv hp_mem; rw [Complex.polarCoord_apply] at hright
  simp only [openUnitSector, mem_ofPred_eq, (Prod.mk.inj hright).1, (Prod.mk.inj hright).2,
    mem_prod, mem_Ioo]; tauto
private lemma volume_phiClosedModel : volume phiClosedModel = ENNReal.ofReal (√3 * π / 24) := by
  have hmeas_cs := isCompact_closedUnitSector.isClosed.measurableSet
  have hae_cs : (closedUnitSector \ {0} : Set ℂ) =ᵐ[volume] closedUnitSector :=
    sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (measure_singleton 0))
  rw [phiClosedModel, volume_fiberMulSet isCompact_phiClosedModel.isClosed.measurableSet
    hmeas_cs volume_unitEquilateralTriangle, ← setLIntegral_congr hae_cs]
  refine lintegral_sector_norm_sq (I_r := Ioc (0 : ℝ) 1) (I_θ := Icc (0 : ℝ) (2 * π / 3))
    (hmeas_cs.diff (measurableSet_singleton 0)) measurableSet_Ioc
    measurableSet_Icc (fun ⟨r, _⟩ ⟨⟨hr0, _⟩, ⟨_, _⟩⟩ ↦ ⟨hr0, by linarith [Real.pi_pos],
      by linarith [Real.pi_pos]⟩) (Filter.Eventually.of_forall fun _ ↦ Iff.rfl)
    (Filter.Eventually.of_forall fun _ ↦ Iff.rfl) fun p hp_mem ↦ ⟨?_, ?_⟩
  · rintro ⟨⟨q, ⟨⟨hq0, hq1⟩, hqθ⟩, heq⟩, hne0⟩
    have hq_pos : 0 < q.1 := (eq_or_lt_of_le hq0).resolve_left fun h0 ↦ hne0 <| by
      rw [mem_singleton_iff, ← heq, ← norm_eq_zero, Complex.norm_polarCoord_symm, ← h0, abs_zero]
    have hpq : q = p := Complex.polarCoord.symm.injOn
      ⟨hq_pos, by linarith [hqθ.1, Real.pi_pos], by linarith [hqθ.2, Real.pi_pos]⟩ hp_mem heq
    subst hpq; exact ⟨⟨hq_pos, hq1⟩, hqθ⟩
  · rintro ⟨⟨hr0, hr1⟩, hθ⟩
    refine ⟨⟨p, ⟨⟨hr0.le, hr1⟩, hθ⟩, rfl⟩, fun h0 ↦ ?_⟩
    have hnorm := congrArg norm (mem_singleton_iff.mp h0)
    rw [Complex.norm_polarCoord_symm, abs_of_pos hr0, norm_zero] at hnorm; linarith
private lemma sandwich_omega_properties {S : Set (ℂ × ℂ)}
    (h1 : phiOpenModel ⊆ torricelliCoordEquiv '' S)
    (h2 : torricelliCoordEquiv '' S ⊆ phiClosedModel) :
    Bornology.IsBounded S ∧ volume (frontier S) = 0 ∧
      volume S = ENNReal.ofReal (√3 * π / 24) := by
  let T := torricelliCoordEquiv '' S
  have hfr_sub : frontier T ⊆ phiClosedModel \ phiOpenModel := fun x ⟨hx_cl, hx_int⟩ ↦
    ⟨closure_minimal h2 isCompact_phiClosedModel.isClosed hx_cl,
      fun hx_open ↦ hx_int (interior_maximal h1 isOpen_phiOpenModel hx_open)⟩
  have hdiff_null : volume (phiClosedModel \ phiOpenModel) = 0 := by
    rw [measure_sdiff (h1.trans h2) isOpen_phiOpenModel.nullMeasurableSet
      (by rw [volume_phiOpenModel]; exact ENNReal.ofReal_ne_top),
      volume_phiClosedModel, volume_phiOpenModel, tsub_self]
  have hs_eq : S = torricelliCoordEquiv.symm '' T := (torricelliCoordEquiv.symm_image_image S).symm
  have hs1 : torricelliCoordEquiv ⁻¹' phiOpenModel ⊆ S := fun p hp ↦
    torricelliCoordEquiv.injective.mem_set_image.mp (h1 hp)
  have hs2 : S ⊆ torricelliCoordEquiv ⁻¹' phiClosedModel := fun p hp ↦ h2 ⟨p, hp, rfl⟩
  have hv1 : volume (torricelliCoordEquiv ⁻¹' phiOpenModel) = ENNReal.ofReal (√3 * π / 24) := by
    rw [measurePreserving_torricelliCoordEquiv.measure_preimage
      isOpen_phiOpenModel.measurableSet.nullMeasurableSet, volume_phiOpenModel]
  have hv2 : volume (torricelliCoordEquiv ⁻¹' phiClosedModel) = ENNReal.ofReal (√3 * π / 24) := by
    rw [measurePreserving_torricelliCoordEquiv.measure_preimage
      isCompact_phiClosedModel.isClosed.measurableSet.nullMeasurableSet, volume_phiClosedModel]
  exact ⟨hs_eq ▸ torricelliCoordEquiv.symm.toContinuousLinearMap.lipschitzWith.isBounded_image
      (isCompact_phiClosedModel.isBounded.subset h2),
    hs_eq ▸ MeasureTheory.volume_frontier_continuousLinearEquiv_eq_zero volume
      torricelliCoordEquiv.symm (measure_mono_null hfr_sub hdiff_null),
    le_antisymm ((measure_mono hs2).trans_eq hv2) (hv1.symm.trans_le (measure_mono hs1))⟩
private lemma omegaTripod_sandwich :
    Bornology.IsBounded omegaTripod ∧ volume (frontier omegaTripod) = 0 ∧
      volume omegaTripod = ENNReal.ofReal (√3 * π / 24) :=
  sandwich_omega_properties
    (phiOpenModel_subset_phiOmegaStrict.trans phiOmegaStrict_subset_phiOmega)
    phiOmega_subset_phiClosedModel
private lemma omegaTripodStrict_sandwich :
    Bornology.IsBounded omegaTripodStrict ∧ volume (frontier omegaTripodStrict) = 0 ∧
      volume omegaTripodStrict = ENNReal.ofReal (√3 * π / 24) :=
  sandwich_omega_properties phiOpenModel_subset_phiOmegaStrict
    (phiOmegaStrict_subset_phiOmega.trans phiOmega_subset_phiClosedModel)
/-- Boundedness of `omegaTripod` in `ℂ × ℂ`. -/
theorem isBounded_omegaTripod : Bornology.IsBounded omegaTripod := omegaTripod_sandwich.1
/-- Boundedness of `omegaTripodStrict` in `ℂ × ℂ`. -/
theorem isBounded_omegaTripodStrict : Bornology.IsBounded omegaTripodStrict :=
  omegaTripodStrict_sandwich.1
/-- Null frontier measure of `omegaTripod`: `volume (frontier omegaTripod) = 0`. -/
theorem volume_frontier_omegaTripod : volume (frontier omegaTripod) = 0 :=
  omegaTripod_sandwich.2.1
/-- Null frontier measure of `omegaTripodStrict`: `volume (frontier omegaTripodStrict) = 0`. -/
theorem volume_frontier_omegaTripodStrict : volume (frontier omegaTripodStrict) = 0 :=
  omegaTripodStrict_sandwich.2.1
/-- Exact four-dimensional Lebesgue measure of `omegaTripod`: `ENNReal.ofReal (√3 * π / 24)`. -/
theorem volume_omegaTripod : volume omegaTripod = ENNReal.ofReal (√3 * π / 24) :=
  omegaTripod_sandwich.2.2
/-- Exact four-dimensional Lebesgue measure of `omegaTripodStrict`. -/
theorem volume_omegaTripodStrict : volume omegaTripodStrict = ENNReal.ofReal (√3 * π / 24) :=
  omegaTripodStrict_sandwich.2.2
/-- Real four-dimensional Lebesgue volume of `omegaTripod`: `√3 * π / 24`. -/
theorem volume_real_omegaTripod : volume.real omegaTripod = √3 * π / 24 := by
  rw [Measure.real, volume_omegaTripod, ENNReal.toReal_ofReal (by positivity)]
/-- Factored form of the volume of `omegaTripod`: `(1 / 4) * (2 * π / 3) * (√3 / 4)`. -/
theorem volume_real_omegaTripod_factored :
    volume.real omegaTripod = (1 / 4) * (2 * π / 3) * (√3 / 4) := by
  rw [volume_real_omegaTripod]; ring
/-- Real four-dimensional Lebesgue volume of `omegaTripodStrict`: `√3 * π / 24`. -/
theorem volume_real_omegaTripodStrict : volume.real omegaTripodStrict = √3 * π / 24 := by
  rw [Measure.real, volume_omegaTripodStrict, ENNReal.toReal_ofReal (by positivity)]
/-- Equality of real volumes `volume.real omegaTripodStrict = volume.real omegaTripod`. -/
theorem volume_real_omegaTripodStrict_eq_omegaTripod :
    volume.real omegaTripodStrict = volume.real omegaTripod := by
  rw [volume_real_omegaTripodStrict, volume_real_omegaTripod]
end TorusTripod
end Papers.arxiv_2111_01891
end
