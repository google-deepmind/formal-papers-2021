module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhituo Wang, "On the sector counting
   lemma", arXiv:2109.02135 (v3), https://arxiv.org/abs/2109.02135, DOI:
   https://doi.org/https://doi.org/10.1007/s11005-021-01463-5. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02135.OscillatorySupportCurves
public import Papers.arxiv_2109_02135.ParallelogramLemma
public import Papers.arxiv_2109_02135.SubmanifoldArea

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.MeasureTheory.Function.AreaFormula.Multiplicity

/-!
# Parallelogram Lemma Definitions, Sound Jacobian Bounds, and Continuous Disproofs

Formalization of Section 3 (`\label{main1}`) and Section 4.1 (`\label{sec2b}`) of Zhituo Wang,
*"On the sector counting lemma"* (`arXiv:2109.02135v3`), under standard Lean axioms:

1. `separatedProdSet`, `paramSumMap`, `orientedRect`: faithful definitions of `\tilde{\mathcal{M}}`
   (`LMPrevised1.tex`, lines 441–444), the arc-length-parametrized sum map, and oriented rectangles
   in `ℝ²` (`LMPrevised1.tex`, lines 490–495).
2. `normDet_fderiv_paramSumMap` and `exists_jacobian_lower_bound_separatedProdSet`: the **sound**
   2D parameter-Jacobian formula `J(k₁, k₂) = |sin θ(k₁, k₂)|` and uniform lower bound
   `|J(k₁, k₂)| ≥ c * ω₁` on `separatedProdSet F ω₁ ω₂ p` (`LMPrevised1.tex`, lines 453–459).
3. `oscillatorySymmetric_standing_hypotheses` and `oscillatoryAsymmetric_standing_hypotheses`:
   non-vacuity of all standing hypotheses in Section 3 and Section 4.1.
4. `not_main1_quasiSymmetric`, `not_main1_quasiAsymmetric`, and `not_main1`: standard-Lean-axioms
   disproofs of Lemma `\label{main1}` (`LMPrevised1.tex`, lines 372–377) on both `C^∞` `D₃`
   quasi-symmetric and `C²` quasi-asymmetric strictly convex Fermi curves.
5. `not_sec2b_quasiSymmetric`, `not_sec2b_quasiAsymmetric`, and `not_sec2b`: standard-Lean-axioms
   disproofs of Lemma `\label{sec2b}` (`LMPrevised1.tex`, lines 439–451).

Discrete preimage disproofs of Lemma `\label{main3}` (`LMPrevised1.tex`, lines 490–495) are proved
in `Papers.«arxiv-2109.02135».DiscreteParallelogramDisproofs`.

## Main declarations

* `Papers.«arxiv-2109.02135».separatedProdSet`, `Papers.«arxiv-2109.02135».paramSumMap`,
  `Papers.«arxiv-2109.02135».orientedRect`.
* `Papers.«arxiv-2109.02135».normDet_fderiv_paramSumMap`,
  `Papers.«arxiv-2109.02135».exists_jacobian_lower_bound_separatedProdSet`.
* `Papers.«arxiv-2109.02135».oscillatorySymmetric_standing_hypotheses`,
  `Papers.«arxiv-2109.02135».oscillatoryAsymmetric_standing_hypotheses`.
* `Papers.«arxiv-2109.02135».not_main1_quasiSymmetric`,
  `Papers.«arxiv-2109.02135».not_main1_quasiAsymmetric`,
  `Papers.«arxiv-2109.02135».not_main1`.
* `Papers.«arxiv-2109.02135».not_sec2b_quasiSymmetric`,
  `Papers.«arxiv-2109.02135».not_sec2b_quasiAsymmetric`,
  `Papers.«arxiv-2109.02135».not_sec2b`.

## Source correspondence

* `LMPrevised1.tex`:
  - Lemma `\label{main1}` (lines 372–377): refuted in `not_main1_quasiSymmetric`,
    `not_main1_quasiAsymmetric`, and `not_main1`.
  - Lemma `\label{sec2b}` (lines 439–459): `\tilde{\mathcal{M}}` in `separatedProdSet`; sound
    Jacobian formula & lower bound (lines 453–459) in `normDet_fderiv_paramSumMap` and
    `exists_jacobian_lower_bound_separatedProdSet`; measure bound (lines 446–451) refuted in
    `not_sec2b`.
-/

public section

namespace Papers.arxiv_2109_02135

open Filter Function Geometry MeasureTheory Measure Metric Module Set Topology EuclideanGeometry
open scoped ContDiff ENNReal InnerProductSpace NNReal Real Topology

/-! ### Section 1: `\tilde{\mathcal{M}}`, Oriented Rectangles, and Sound Jacobian Bounds -/

/-- Separated product subset `\tilde{\mathcal{M}} ⊆ \mathcal{F} × \mathcal{F}` from Lemma
`\label{sec2b}` (`LMPrevised1.tex`, lines 441–444). -/
def separatedProdSet (F : FermiCurve) (ω₁ ω₂ : ℝ) (p : Plane) : Set ProdPlane :=
  {z ∈ prodCurve F F |
    ω₁ ≤ min (dist z.fst z.snd) (dist (F.antipodal z.fst) z.snd) ∧
    min (dist z.fst p) (dist (F.antipodal z.fst) p) ≤ ω₂ ∧
    min (dist z.snd p) (dist (F.antipodal z.snd) p) ≤ ω₂}

/-- Definitional equality for `separatedProdSet`. -/
theorem separatedProdSet_def (F : FermiCurve) (ω₁ ω₂ : ℝ) (p : Plane) :
    separatedProdSet F ω₁ ω₂ p =
      {z ∈ prodCurve F F |
        ω₁ ≤ min (dist z.fst z.snd) (dist (F.antipodal z.fst) z.snd) ∧
        min (dist z.fst p) (dist (F.antipodal z.fst) p) ≤ ω₂ ∧
        min (dist z.snd p) (dist (F.antipodal z.snd) p) ≤ ω₂} := by rfl

/-- Membership characterization for `separatedProdSet`. -/
@[simp, grind =]
theorem mem_separatedProdSet {F : FermiCurve} {ω₁ ω₂ : ℝ} {p : Plane} {z : ProdPlane} :
    z ∈ separatedProdSet F ω₁ ω₂ p ↔
      z ∈ prodCurve F F ∧
        ω₁ ≤ min (dist z.fst z.snd) (dist (F.antipodal z.fst) z.snd) ∧
        min (dist z.fst p) (dist (F.antipodal z.fst) p) ≤ ω₂ ∧
        min (dist z.snd p) (dist (F.antipodal z.snd) p) ≤ ω₂ := Iff.rfl

/-- On any strictly convex Fermi curve `F`, `separatedProdSet F ω₁ ω₂ p` is compact. -/
theorem isCompact_separatedProdSet {F : FermiCurve} (hconv : F.IsStrictlyConvex)
    (ω₁ ω₂ : ℝ) (p : Plane) : IsCompact (separatedProdSet F ω₁ ω₂ p) := by
  obtain ⟨Ka, hKa⟩ := exists_lipschitzOn_antipodal hconv
  have hanti_cont : ContinuousOn F.antipodal (F : Set Plane) := hKa.continuousOn
  have _ : CompactSpace ↥(prodCurve F F) := isCompact_iff_compactSpace.mp (isCompact_prodCurve F F)
  let fstM : ↥(prodCurve F F) → Plane := fun z ↦ z.1.fst
  let sndM : ↥(prodCurve F F) → Plane := fun z ↦ z.1.snd
  have hfst : Continuous fstM :=
    (WithLp.fstL 2 ℝ Plane Plane).continuous.comp continuous_subtype_val
  have hsnd : Continuous sndM :=
    (WithLp.sndL 2 ℝ Plane Plane).continuous.comp continuous_subtype_val
  have ha1 : Continuous (fun z : ↥(prodCurve F F) ↦ F.antipodal (fstM z)) :=
    hanti_cont.comp_continuous hfst fun z ↦ (mem_prodCurve.mp z.2).1
  have ha2 : Continuous (fun z : ↥(prodCurve F F) ↦ F.antipodal (sndM z)) :=
    hanti_cont.comp_continuous hsnd fun z ↦ (mem_prodCurve.mp z.2).2
  let Ksub : Set ↥(prodCurve F F) :=
    {z | ω₁ ≤ min (dist (fstM z) (sndM z)) (dist (F.antipodal (fstM z)) (sndM z)) ∧
      min (dist (fstM z) p) (dist (F.antipodal (fstM z)) p) ≤ ω₂ ∧
      min (dist (sndM z) p) (dist (F.antipodal (sndM z)) p) ≤ ω₂}
  have hKclosed : IsClosed Ksub :=
    (isClosed_le continuous_const ((hfst.dist hsnd).inf (ha1.dist hsnd))).inter
      ((isClosed_le ((hfst.dist continuous_const).inf (ha1.dist continuous_const))
          continuous_const).inter
        (isClosed_le ((hsnd.dist continuous_const).inf (ha2.dist continuous_const))
          continuous_const))
  have heq : Subtype.val '' Ksub = separatedProdSet F ω₁ ω₂ p := by
    ext z; constructor
    · rintro ⟨⟨w, hw⟩, hK, rfl⟩; exact ⟨hw, hK⟩
    · intro ⟨hz, hK⟩; exact ⟨⟨z, hz⟩, hK, rfl⟩
  rw [← heq]
  exact hKclosed.isCompact.image continuous_subtype_val

/-- On any strictly convex Fermi curve `F`, `separatedProdSet F ω₁ ω₂ p` is Borel measurable. -/
theorem measurableSet_separatedProdSet {F : FermiCurve} (hconv : F.IsStrictlyConvex)
    (ω₁ ω₂ : ℝ) (p : Plane) : MeasurableSet (separatedProdSet F ω₁ ω₂ p) :=
  (isCompact_separatedProdSet hconv ω₁ ω₂ p).isClosed.measurableSet

/-- Closed rectangle in `Plane` centered at `c` with side length `L₁` parallel to `n` and side
length `L₂` perpendicular to `n` (`rot90 n`), as in Lemma `\label{main3}` (`LMPrevised1.tex`, lines
490–495). -/
def orientedRect (c n : Plane) (L₁ L₂ : ℝ) : Set Plane :=
  {y : Plane | |⟪y - c, n⟫_ℝ| ≤ L₁ / 2 ∧ |⟪y - c, rot90 n⟫_ℝ| ≤ L₂ / 2}

/-- Definitional equality for `orientedRect`. -/
theorem orientedRect_def (c n : Plane) (L₁ L₂ : ℝ) :
    orientedRect c n L₁ L₂ =
      {y : Plane | |⟪y - c, n⟫_ℝ| ≤ L₁ / 2 ∧ |⟪y - c, rot90 n⟫_ℝ| ≤ L₂ / 2} := by rfl

/-- Membership characterization for `orientedRect`. -/
@[simp, grind =]
theorem mem_orientedRect {c n : Plane} {L₁ L₂ : ℝ} {y : Plane} :
    y ∈ orientedRect c n L₁ L₂ ↔
      |⟪y - c, n⟫_ℝ| ≤ L₁ / 2 ∧ |⟪y - c, rot90 n⟫_ℝ| ≤ L₂ / 2 := Iff.rfl

/-- Arc-length-parametrized momentum sum map `Ψ(u₀, u₁) = F.param u₀ + F.param u₁`. -/
noncomputable def paramSumMap (F : FermiCurve) (u : Plane) : Plane :=
  sumMap (prodCurveParam F F u)

/-- Definitional equality for `paramSumMap`. -/
theorem paramSumMap_def (F : FermiCurve) :
    paramSumMap F = fun u : Plane ↦ sumMap (prodCurveParam F F u) := by rfl

/-- Pointwise evaluation of `paramSumMap`. -/
@[simp, grind =]
theorem paramSumMap_apply (F : FermiCurve) (u : Plane) :
    paramSumMap F u = F.param (u 0) + F.param (u 1) := by
  simp [paramSumMap_def]

/-- `paramSumMap F` is globally `2`-Lipschitz on `Plane`. -/
theorem lipschitzWith_paramSumMap (F : FermiCurve) : LipschitzWith 2 (paramSumMap F) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [NNReal.coe_ofNat, paramSumMap_apply, paramSumMap_apply, dist_eq_norm, dist_eq_norm,
    show (F.param (u 0) + F.param (u 1)) - (F.param (v 0) + F.param (v 1)) =
      (F.param (u 0) - F.param (v 0)) + (F.param (u 1) - F.param (v 1)) by abel]
  have h0 : ‖F.param (u 0) - F.param (v 0)‖ ≤ ‖u - v‖ := by
    have h := F.lipschitzWith_param.dist_le_mul (u 0) (v 0)
    rw [dist_eq_norm, Real.dist_eq, NNReal.coe_one, one_mul] at h
    exact h.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) 0)
  have h1 : ‖F.param (u 1) - F.param (v 1)‖ ≤ ‖u - v‖ := by
    have h := F.lipschitzWith_param.dist_le_mul (u 1) (v 1)
    rw [dist_eq_norm, Real.dist_eq, NNReal.coe_one, one_mul] at h
    exact h.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) 1)
  linarith [norm_add_le (F.param (u 0) - F.param (v 0)) (F.param (u 1) - F.param (v 1))]

private lemma abs_inner_rot90_unit_eq (t₁ t₂ : Plane) (h1 : ‖t₁‖ = 1) (h2 : ‖t₂‖ = 1) :
    |⟪rot90 t₁, t₂⟫_ℝ| = (1 / 2 : ℝ) * ‖t₁ - t₂‖ * ‖t₁ + t₂‖ := by
  have hpyth : ⟪rot90 t₁, t₂⟫_ℝ ^ 2 + ⟪t₁, t₂⟫_ℝ ^ 2 = ‖t₁‖ ^ 2 * ‖t₂‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two, Fin.isValue, rot90_apply_zero, rot90_apply_one]
    ring
  have hsub := norm_sub_sq_real t₁ t₂
  have hadd := norm_add_sq_real t₁ t₂
  rw [h1, h2] at hpyth hsub hadd
  have hsq : |⟪rot90 t₁, t₂⟫_ℝ| ^ 2 = ((1 / 2 : ℝ) * ‖t₁ - t₂‖ * ‖t₁ + t₂‖) ^ 2 := by
    rw [sq_abs, mul_pow, mul_pow, hsub, hadd]
    linarith
  exact (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp hsq

/-- **Sound 2D Jacobian formula (`LMPrevised1.tex`, eq. `\label{jcb}`, line 454):** the geometric
Jacobian `(fderiv ℝ (paramSumMap F) u).normDet` equals
`|⟪F.inwardNormal (F.param (u 0)), F.unitTangent (F.param (u 1))⟫_ℝ| = |sin θ(k₁, k₂)|`. -/
theorem normDet_fderiv_paramSumMap (F : FermiCurve) (u : Plane) :
    (fderiv ℝ (paramSumMap F) u).normDet =
      |⟪F.inwardNormal (F.param (u 0)), F.unitTangent (F.param (u 1))⟫_ℝ| := by
  let t₁ := F.unitTangent (F.param (u 0))
  let t₂ := F.unitTangent (F.param (u 1))
  let L : Plane →L[ℝ] Plane :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight t₁ +
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight t₂
  have hd0 : HasFDerivAt (fun v : Plane ↦ F.param (v 0))
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight t₁) u := by
    have h1 := (F.differentiable_param (u 0)).hasDerivAt.hasFDerivAt.comp u
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [t₁, F.unitTangent_param]
  have hd1 : HasFDerivAt (fun v : Plane ↦ F.param (v 1))
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight t₂) u := by
    have h1 := (F.differentiable_param (u 1)).hasDerivAt.hasFDerivAt.comp u
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [t₂, F.unitTangent_param]
  have hfderiv : fderiv ℝ (paramSumMap F) u = L := by
    rw [show paramSumMap F = fun v : Plane ↦ F.param (v 0) + F.param (v 1) from
      funext (paramSumMap_apply F)]
    exact (hd0.add hd1).fderiv
  rw [hfderiv]
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hLb0 : L (b 0) = t₁ := by
    ext i; fin_cases i <;> simp [L, b]
  have hLb1 : L (b 1) = t₂ := by
    ext i; fin_cases i <;> simp [L, b]
  have hsq : L.toLinearMap.normDet ^ 2 =
      |⟪F.inwardNormal (F.param (u 0)), F.unitTangent (F.param (u 1))⟫_ℝ| ^ 2 := by
    have hgram := L.toLinearMap.normDet_sq_eq_det_gram b
    rw [Matrix.det_fin_two] at hgram
    simp only [Matrix.gram_apply, RCLike.ofReal_real_eq_id, ContinuousLinearMap.coe_coe] at hgram
    change L.toLinearMap.normDet ^ 2 = _ at hgram
    rw [hLb0, hLb1] at hgram
    rw [hgram, sq_abs, FermiCurve.inwardNormal_apply]
    change ⟪t₁, t₁⟫_ℝ * ⟪t₂, t₂⟫_ℝ - ⟪t₁, t₂⟫_ℝ * ⟪t₂, t₁⟫_ℝ = ⟪rot90 t₁, t₂⟫_ℝ ^ 2
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      Fin.isValue, rot90_apply_zero, rot90_apply_one]
    ring
  exact (sq_eq_sq₀ L.toLinearMap.normDet_nonneg (abs_nonneg _)).mp hsq

/-- **Sound Jacobian lower bound on `\tilde{\mathcal{M}}` (`LMPrevised1.tex`, lines 457–459):** on
any strictly convex Fermi curve `F`, there exists `c > 0` depending only on `F` such that
`c * ω₁ ≤ |⟪F.inwardNormal z.fst, F.unitTangent z.snd⟫_ℝ|` for all
`z ∈ separatedProdSet F ω₁ ω₂ p`. -/
theorem exists_jacobian_lower_bound_separatedProdSet {F : FermiCurve}
    (hconv : F.IsStrictlyConvex) :
    ∃ c > 0, ∀ {ω₁ ω₂ : ℝ} {p : Plane} {z : ProdPlane},
      z ∈ separatedProdSet F ω₁ ω₂ p →
      c * ω₁ ≤ |⟪F.inwardNormal z.fst, F.unitTangent z.snd⟫_ℝ| := by
  obtain ⟨ca, hca_pos, hca⟩ := exists_antilipschitz_unitTangent hconv
  refine ⟨ca / 2, half_pos hca_pos, fun {ω₁ ω₂ p z} hz ↦ ?_⟩
  obtain ⟨hzF, hmin, _, _⟩ := mem_separatedProdSet.mp hz
  obtain ⟨hz₁, hz₂⟩ := mem_prodCurve.mp hzF
  let t₁ := F.unitTangent z.fst
  let t₂ := F.unitTangent z.snd
  have ht₁ : ‖t₁‖ = 1 := F.norm_unitTangent z.fst
  have ht₂ : ‖t₂‖ = 1 := F.norm_unitTangent z.snd
  rw [FermiCurve.inwardNormal_apply, abs_inner_rot90_unit_eq t₁ t₂ ht₁ ht₂]
  have hsum_sq : ‖t₁ - t₂‖ ^ 2 + ‖t₁ + t₂‖ ^ 2 = 4 := by
    have hadd := norm_add_sq_real t₁ t₂
    have hsub := norm_sub_sq_real t₁ t₂
    rw [ht₁, ht₂] at hadd hsub; linarith
  have hd_diff : ca * dist z.fst z.snd ≤ ‖t₁ - t₂‖ := by
    rw [dist_eq_norm]; exact hca z.fst hz₁ z.snd hz₂
  have hd_sum : ca * dist (F.antipodal z.fst) z.snd ≤ ‖t₁ + t₂‖ := by
    have h1 := hca (F.antipodal z.fst) (F.antipodal_mem hconv hz₁) z.snd hz₂
    rw [F.unitTangent_antipodal hconv hz₁,
      show -t₁ - t₂ = -(t₁ + t₂) by abel, norm_neg, ← dist_eq_norm] at h1
    exact h1
  by_cases hcmp : ‖t₁ - t₂‖ ≤ ‖t₁ + t₂‖
  · have hge1 : 1 ≤ ‖t₁ + t₂‖ := by
      have hle_sq := pow_le_pow_left₀ (norm_nonneg _) hcmp 2
      nlinarith [norm_nonneg (t₁ + t₂)]
    have hω : ω₁ ≤ dist z.fst z.snd := hmin.trans (min_le_left _ _)
    have h1 : ca * ω₁ ≤ ‖t₁ - t₂‖ := (mul_le_mul_of_nonneg_left hω hca_pos.le).trans hd_diff
    nlinarith [norm_nonneg (t₁ - t₂)]
  · push Not at hcmp
    have hge1 : 1 ≤ ‖t₁ - t₂‖ := by
      have hle_sq := pow_le_pow_left₀ (norm_nonneg _) hcmp.le 2
      nlinarith [norm_nonneg (t₁ - t₂)]
    have hω : ω₁ ≤ dist (F.antipodal z.fst) z.snd := hmin.trans (min_le_right _ _)
    have h1 : ca * ω₁ ≤ ‖t₁ + t₂‖ := (mul_le_mul_of_nonneg_left hω hca_pos.le).trans hd_sum
    nlinarith [norm_nonneg (t₁ + t₂)]

/-! ### Section 2: Standing-Hypothesis Non-Vacuity & Shared Wave-Packet Multiplicity Engine -/

/-- **Standing-hypothesis non-vacuity (`oscillatorySymmetricCurve`):** `oscillatorySymmetricCurve`
is `C^∞`, strictly convex, `D₃` quasi-symmetric (`IsQuasiSymmetric 2`), and for every `n : ℕ` admits
`ω₁ > 0`, `ω₂ > 2 ω₁`, and `p ∈ F`. -/
theorem oscillatorySymmetric_standing_hypotheses (n : ℕ) :
    let F := oscillatorySymmetricCurve
    F.IsCr 2 ∧ F.IsStrictlyConvex ∧ F.IsQuasiSymmetric 2 ∧
      ∃ (ω₁ ω₂ : ℝ) (p : Plane), 0 < ω₁ ∧ ω₁ < ω₂ / 2 ∧ p ∈ F := by
  let F := oscillatorySymmetricCurve
  refine ⟨oscillatorySymmetricCurve_isCr 2 (by norm_num),
    oscillatorySymmetricCurve_isStrictlyConvex,
    oscillatorySymmetricCurve_isQuasiSymmetric 2 (by norm_num),
    pktAmp n * pktFreq n / 2, max 10 (Metric.diam (F : Set Plane) + 1) + 2 * (pktAmp n * pktFreq n),
    oscSymSupportCurve.point 0, ?_, ?_, mem_oscillatorySymmetricCurve.mpr (mem_range_self 0)⟩
  · exact div_pos (mul_pos (pktAmp_pos n) (pktFreq_pos n)) two_pos
  · have hpos : 0 < pktAmp n * pktFreq n := mul_pos (pktAmp_pos n) (pktFreq_pos n)
    have hm10 : (10 : ℝ) ≤ max 10 (Metric.diam (F : Set Plane) + 1) := le_max_left _ _
    linarith

/-- **Standing-hypothesis non-vacuity (`oscillatoryAsymmetricCurve`):** `oscillatoryAsymmetricCurve`
is `C²`, strictly convex, `C²` quasi-asymmetric (`IsQuasiAsymmetric 2`), and for every `n : ℕ`
admits `ω₁ > 0`, `ω₂ > 2 ω₁`, and `p ∈ F`. -/
theorem oscillatoryAsymmetric_standing_hypotheses (n : ℕ) :
    let F := oscillatoryAsymmetricCurve
    F.IsCr 2 ∧ F.IsStrictlyConvex ∧ F.IsQuasiAsymmetric 2 ∧
      ∃ (ω₁ ω₂ : ℝ) (p : Plane), 0 < ω₁ ∧ ω₁ < ω₂ / 2 ∧ p ∈ F := by
  let F := oscillatoryAsymmetricCurve
  refine ⟨oscillatoryAsymmetricCurve_isCr_two,
    oscillatoryAsymmetricCurve_isStrictlyConvex,
    oscillatoryAsymmetricCurve_isQuasiAsymmetric,
    pktAmp n * pktFreq n / 2, max 10 (Metric.diam (F : Set Plane) + 1) + 2 * (pktAmp n * pktFreq n),
    oscAsymSupportCurve.point 0, ?_, ?_, mem_oscillatoryAsymmetricCurve.mpr (mem_range_self 0)⟩
  · exact div_pos (mul_pos (pktAmp_pos n) (pktFreq_pos n)) two_pos
  · have hpos : 0 < pktAmp n * pktFreq n := mul_pos (pktAmp_pos n) (pktFreq_pos n)
    have hm10 : (10 : ℝ) ≤ max 10 (Metric.diam (F : Set Plane) + 1) := le_max_left _ _
    linarith

private lemma one_sub_cos_le_sq_div_two' (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → 1 - Real.cos y ≤ y ^ 2 / 2 := fun y hy ↦ by
    let g : ℝ → ℝ := fun t ↦ t ^ 2 / 2 + Real.cos t - 1
    have hmono : MonotoneOn g (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (by fun_prop : Continuous g).continuousOn
        (by fun_prop : Differentiable ℝ g).differentiableOn fun t ht ↦ by
          have hd : HasDerivAt g (t - Real.sin t) t := by
            have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t :=
              ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
            exact ((h1.add (Real.hasDerivAt_cos t)).sub_const 1).congr_deriv (by ring)
          rw [hd.deriv]; linarith [Real.sin_le (interior_subset ht : 0 ≤ t)]
    have h0 := hmono (mem_Ici.mpr le_rfl) hy hy
    simp [g] at h0; linarith
  rcases le_total 0 x with hx | hx
  · exact hnonneg x hx
  · simpa [Real.cos_neg] using hnonneg (-x) (neg_nonneg.mpr hx)

private lemma sin_ge_of_nonneg_le_half' {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    (3 / 4 : ℝ) * x ≤ Real.sin x := by
  let f : ℝ → ℝ := fun t ↦ t ^ 3 / 6 + Real.sin t - t
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by fun_prop : Continuous f).continuousOn
      (by fun_prop : Differentiable ℝ f).differentiableOn fun t _ ↦ by
        have hd : HasDerivAt f (t ^ 2 / 2 + Real.cos t - 1) t := by
          have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 6) (t ^ 2 / 2) t :=
            ((hasDerivAt_pow 3 t).div_const 6).congr_deriv (by ring)
          exact ((h1.add (Real.hasDerivAt_sin t)).sub (hasDerivAt_id t)).congr_deriv (by ring)
        rw [hd.deriv]; linarith [one_sub_cos_le_sq_div_two' t]
  have h0 := hmono (mem_Ici.mpr le_rfl) hx0 hx0
  simp [f] at h0
  nlinarith [sq_nonneg x]

/-- Uniform amplitude bound `pktAmp n ≤ 1 / 1000000`. -/
theorem pktAmp_le_small (n : ℕ) : pktAmp n ≤ 1 / 1000000 := by
  rw [pktAmp_apply]
  have h1 : (1 / 2 : ℝ) ^ (n ^ 2 + 45) / bumpDerivBound ≤ (1 / 2 : ℝ) ^ (n ^ 2 + 45) :=
    div_le_self (by positivity) (by linarith [bumpDerivBound_ge])
  have h2 : (1 / 2 : ℝ) ^ (n ^ 2 + 45) ≤ (1 / 2 : ℝ) ^ 45 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  exact h1.trans (h2.trans (by norm_num))

/-- Uniform second-derivative wave-packet bound `pktAmp n * pktFreq n ^ 2 ≤ 1 / 1024`. -/
theorem pktAmp_mul_pktFreq_sq_le_small (n : ℕ) :
    pktAmp n * pktFreq n ^ 2 ≤ 1 / 1024 := by
  have h1 := pktAmp_mul_pktFreq_sq_le n
  have h2 : (2 : ℝ) ^ (-(n + 10 : ℤ)) ≤ (2 : ℝ) ^ (-10 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  exact h1.trans (h2.trans (by norm_num))

/-- Uniform first-derivative wave-packet bound `pktAmp n * pktFreq n ≤ 1 / 30000`. -/
theorem pktAmp_mul_pktFreq_le_small (n : ℕ) :
    pktAmp n * pktFreq n ≤ 1 / 30000 := by
  have hpos : 0 < pktAmp n * pktFreq n := mul_pos (pktAmp_pos n) (pktFreq_pos n)
  have hsq : (pktAmp n * pktFreq n) ^ 2 ≤ (1 / 30000 : ℝ) ^ 2 := by
    calc (pktAmp n * pktFreq n) ^ 2 = pktAmp n * (pktAmp n * pktFreq n ^ 2) := by ring
      _ ≤ (1 / 1000000) * (1 / 1024) :=
        mul_le_mul (pktAmp_le_small n) (pktAmp_mul_pktFreq_sq_le_small n)
          (mul_nonneg (pktAmp_pos n).le (sq_nonneg _)) (by norm_num)
      _ ≤ (1 / 30000 : ℝ) ^ 2 := by norm_num
  nlinarith

private lemma abs_arcsin_le_four_thirds' {y : ℝ} (hy : |y| ≤ 1 / 4) :
    |Real.arcsin y| ≤ (4 / 3 : ℝ) * |y| := by
  let α := Real.arcsin y
  have hy_mem := abs_le.mp hy
  have hsin : Real.sin α = y := Real.sin_arcsin (by linarith) (by linarith)
  have hα_mem : α ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := Real.arcsin_mem_Icc y
  have hsin_abs : Real.sin |α| = |y| := by
    rcases le_total 0 α with h0 | h0
    · rw [abs_of_nonneg h0, hsin, abs_of_nonneg (hsin ▸ Real.sin_nonneg_of_nonneg_of_le_pi h0
        (by linarith [hα_mem.2, Real.pi_pos]))]
    · have hn0 : 0 ≤ -α := neg_nonneg.mpr h0
      have hsin_neg : 0 ≤ Real.sin (-α) :=
        Real.sin_nonneg_of_nonneg_of_le_pi hn0 (by linarith [hα_mem.1, Real.pi_pos])
      rw [abs_of_nonpos h0, ← hsin, show |Real.sin α| = |-Real.sin α| from (abs_neg _).symm,
        ← Real.sin_neg, abs_of_nonneg hsin_neg]
  have hα_le_half : |α| ≤ 1 / 2 := by
    by_contra hgt; push Not at hgt
    have h1 := sin_ge_of_nonneg_le_half' (x := (1 / 2 : ℝ)) (by norm_num) le_rfl
    have h2 := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ 1 / 2)
      (abs_le.mpr hα_mem) hgt.le
    linarith [hy_mem.2]
  have hlow := sin_ge_of_nonneg_le_half' (abs_nonneg α) hα_le_half
  rw [hsin_abs] at hlow; linarith

/-- Every unit vector `w ∈ Plane` with `w 0 ≥ 4/5` and `1/32 ≤ w 1 ≤ 7/40` has `-w` realized as
`Geometry.unitOuterNormal ψ₂` for some `ψ₂ ∈ (π + 1/40, π + 1/4)`. -/
theorem exists_unitOuterNormal_opposite {w : Plane} (hw_norm : ‖w‖ = 1)
    (hw0 : 4 / 5 ≤ w 0) (hw1_lo : 1 / 32 ≤ w 1) (hw1_hi : w 1 ≤ 7 / 40) :
    ∃ ψ₂ ∈ Ioo (Real.pi + 1 / 40) (Real.pi + 1 / 4),
      Geometry.unitOuterNormal ψ₂ = -w := by
  have hw_sq : (w 0) ^ 2 + (w 1) ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hw_norm
    rw [one_pow, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct] at h
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, Fin.isValue] at h
    change w 0 * w 0 + w 1 * w 1 = 1 at h
    linarith [sq (w 0), sq (w 1)]
  let φ := Real.arcsin (w 1)
  have hw1_ge : -1 ≤ w 1 := by linarith [hw1_lo]
  have hw1_le : w 1 ≤ 1 := by linarith [hw1_hi]
  have hsin : Real.sin φ = w 1 := Real.sin_arcsin hw1_ge hw1_le
  have hφ_mem : φ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := Real.arcsin_mem_Icc (w 1)
  have hc_nonneg : 0 ≤ Real.cos φ := Real.cos_arcsin_nonneg (w 1)
  have hc_sq : Real.cos φ ^ 2 = (w 0) ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq φ
    rw [hsin] at h1
    linarith
  have hcos : Real.cos φ = w 0 := (sq_eq_sq₀ hc_nonneg (by linarith)).mp hc_sq
  have hφ_pos : 0 < φ := by
    by_contra hle; push Not at hle
    have := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hle)
      (by linarith [hφ_mem.1, Real.pi_pos])
    rw [Real.sin_neg] at this; linarith
  have hφ_ge : 1 / 32 ≤ φ := by
    have h1 := Real.sin_le hφ_pos.le
    linarith
  have hφ_le : φ ≤ 7 / 30 := by
    have h1 := abs_arcsin_le_four_thirds' (y := w 1) (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [abs_of_pos hφ_pos, abs_of_nonneg (by linarith)] at h1
    linarith
  refine ⟨φ + Real.pi, ⟨by linarith, by linarith⟩, ?_⟩
  ext i; fin_cases i <;>
    simp [Geometry.unitOuterNormal_def, Real.cos_add_pi, Real.sin_add_pi, hcos, hsin]

/-- Norm-squared formula in the orthonormal frame `(unitOuterNormal ψ, unitTangent ψ)`. -/
theorem norm_sq_linComb_unitOuterNormal_unitTangent (a b ψ : ℝ) :
    ‖a • Geometry.unitOuterNormal ψ + b • Geometry.unitTangent ψ‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, Geometry.norm_unitOuterNormal,
    real_inner_self_eq_norm_sq, Geometry.norm_unitTangent,
    Geometry.inner_unitOuterNormal_unitTangent,
    real_inner_comm (Geometry.unitOuterNormal ψ) (Geometry.unitTangent ψ),
    Geometry.inner_unitOuterNormal_unitTangent]
  ring

/-- `γ.point` is `C²` whenever the support function `γ.h` is `C³`. -/
theorem contDiff_two_point_of_contDiff_three {γ : Geometry.SupportConvexCurve}
    (hcd : ContDiff ℝ 3 γ.h) : ContDiff ℝ 2 γ.point := by
  have hdh : ContDiff ℝ 2 (deriv γ.h) :=
    (show ContDiff ℝ ((2 : WithTop ℕ∞) + 1) γ.h from hcd).deriv'
  have hu_cd : ContDiff ℝ 2 Geometry.unitOuterNormal := by
    rw [show Geometry.unitOuterNormal = fun ψ ↦ WithLp.toLp 2 ![Real.cos ψ, Real.sin ψ] from
      funext Geometry.unitOuterNormal_def, contDiff_piLp]
    intro i; fin_cases i <;>
      simpa using (by first | exact Real.contDiff_cos | exact Real.contDiff_sin)
  have ht_cd : ContDiff ℝ 2 Geometry.unitTangent := by
    rw [show Geometry.unitTangent = fun ψ ↦ WithLp.toLp 2 ![-Real.sin ψ, Real.cos ψ] from
      funext Geometry.unitTangent_def, contDiff_piLp]
    intro i; fin_cases i <;>
      simpa using (by first | exact Real.contDiff_sin.neg | exact Real.contDiff_cos)
  rw [γ.point_def]
  exact ((hcd.of_le (by norm_num)).smul hu_cd).add (hdh.smul ht_cd)

private lemma unitTangent_eq_rot90_unitOuterNormal (ψ : ℝ) :
    Geometry.unitTangent ψ = rot90 (Geometry.unitOuterNormal ψ) := by
  ext i; fin_cases i <;>
    simp [Geometry.unitTangent_def, Geometry.unitOuterNormal_def, rot90_apply_zero, rot90_apply_one]

/-- Support-function value, derivative, and boundary-point expansion on the flat cosine core of
wave packet `n`. -/
theorem point_core_formula {γ : Geometry.SupportConvexCurve} {η : ℝ → ℝ}
    (hh_top : ∀ u ∈ Ioo (1 / 20 : ℝ) (3 / 20), γ.h u = 1 + η u)
    (hcos_core : ∀ n u, u ∈ Icc (pktStart n + pktLen n / 4) (pktStart n + 3 * pktLen n / 4) →
      η u = pktAmp n * Real.cos (pktFreq n * (u - pktStart n)))
    (n : ℕ) {u : ℝ}
    (hu : u ∈ Icc (pktStart n + 5 * pktLen n / 16) (pktStart n + 11 * pktLen n / 16)) :
    γ.h u = 1 + pktAmp n * Real.cos (pktFreq n * (u - pktStart n)) ∧
      deriv γ.h u = -(pktAmp n * pktFreq n) * Real.sin (pktFreq n * (u - pktStart n)) ∧
      γ.point u =
        (1 + pktAmp n * Real.cos (pktFreq n * (u - pktStart n))) • Geometry.unitOuterNormal u +
          (-(pktAmp n * pktFreq n) * Real.sin (pktFreq n * (u - pktStart n))) •
            Geometry.unitTangent u := by
  have hL := pktLen_pos n
  have hlo : pktStart n + pktLen n / 4 < u := by linarith [hu.1]
  have hhi : u < pktStart n + 3 * pktLen n / 4 := by linarith [hu.2]
  have hev : γ.h =ᶠ[𝓝 u]
      fun x ↦ 1 + pktAmp n * Real.cos (pktFreq n * (x - pktStart n)) := by
    filter_upwards [Ioo_mem_nhds hlo hhi] with x hx
    have hx_top : x ∈ Ioo (1 / 20 : ℝ) (3 / 20) := by
      have h1 := (pktStart_mem_Ico n).1
      have h2 := (pktStart_mem_Ico (n + 1)).2
      rw [pktStart_succ] at h2
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [hh_top x hx_top, hcos_core n x ⟨hx.1.le, hx.2.le⟩]
  have hd : HasDerivAt (fun x ↦ 1 + pktAmp n * Real.cos (pktFreq n * (x - pktStart n)))
      (-(pktAmp n * pktFreq n) * Real.sin (pktFreq n * (u - pktStart n))) u := by
    have hin : HasDerivAt (fun x ↦ pktFreq n * (x - pktStart n)) (pktFreq n) u :=
      (((hasDerivAt_id u).sub_const (pktStart n)).const_mul (pktFreq n)).congr_deriv (by ring)
    exact ((((Real.hasDerivAt_cos _).comp u hin).const_mul (pktAmp n)).const_add 1).congr_deriv
      (by ring)
  have hhu : γ.h u = 1 + pktAmp n * Real.cos (pktFreq n * (u - pktStart n)) := hev.self_of_nhds
  have hdhu : deriv γ.h u = -(pktAmp n * pktFreq n) * Real.sin (pktFreq n * (u - pktStart n)) := by
    rw [hev.deriv.self_of_nhds, hd.deriv]
  exact ⟨hhu, hdhu, by rw [γ.point_apply, hhu, hdhu]⟩

private lemma osc_amp_cos_sin_bounds {A freq c s z_norm : ℝ}
    (hA : 0 < A) (hA_small : A ≤ 1 / 1000000) (hfreq : 0 < freq)
    (hAf2 : A * freq ^ 2 ≤ 1 / 1024) (hcs : s ^ 2 + c ^ 2 = 1)
    (hc_abs : |c| ≤ 1) (hs_abs : |s| ≤ 1)
    (hznorm : z_norm ^ 2 = (1 + A * c) ^ 2 + (-(A * freq) * s) ^ 2)
    (hz_lo : 1 - A / 4 < z_norm) (hz_hi : z_norm < 1 + A / 4) :
    |A * c| < A / 3 ∧ (4 / 5 : ℝ) * (A * freq) < |-(A * freq) * s| := by
  have hz_nn : 0 ≤ z_norm := by linarith
  have hsq_hi : (1 + A * c) ^ 2 < (1 + A / 4) ^ 2 := by
    have h1 := pow_lt_pow_left₀ hz_hi hz_nn two_ne_zero
    linarith [sq_nonneg (-(A * freq) * s)]
  have hac_hi : A * c < A / 4 := by
    have hlt := lt_of_pow_lt_pow_left₀ 2 (by linarith : 0 ≤ 1 + A / 4) hsq_hi
    linarith
  have hsq_lo : (1 - A / 4) ^ 2 < z_norm ^ 2 :=
    pow_lt_pow_left₀ hz_lo (by linarith) two_ne_zero
  have hs2_le : s ^ 2 ≤ 1 := by
    have h := pow_le_pow_left₀ (abs_nonneg s) hs_abs 2
    simpa [sq_abs] using h
  have hc2_le : c ^ 2 ≤ 1 := by
    have h := pow_le_pow_left₀ (abs_nonneg c) hc_abs 2
    simpa [sq_abs] using h
  have hderiv2 : (-(A * freq) * s) ^ 2 ≤ A / 1024 := by
    calc (-(A * freq) * s) ^ 2 = A * (A * freq ^ 2) * s ^ 2 := by ring
      _ ≤ A * (A * freq ^ 2) * 1 := mul_le_mul_of_nonneg_left hs2_le (by positivity)
      _ = A * (A * freq ^ 2) := mul_one _
      _ ≤ A * (1 / 1024) := mul_le_mul_of_nonneg_left hAf2 hA.le
      _ = A / 1024 := by ring
  have hac2_le : (A * c) ^ 2 ≤ A / 1000000 := by
    calc (A * c) ^ 2 = A * A * c ^ 2 := by ring
      _ ≤ A * A * 1 := mul_le_mul_of_nonneg_left hc2_le (by positivity)
      _ = A * A := mul_one _
      _ ≤ A * (1 / 1000000) := mul_le_mul_of_nonneg_left hA_small hA.le
      _ = A / 1000000 := by ring
  have hexp_lo : 1 - A / 2 ≤ (1 - A / 4) ^ 2 := by
    have : (1 - A / 4) ^ 2 = 1 - A / 2 + A ^ 2 / 16 := by ring
    linarith [sq_nonneg A]
  have hexp_zn : z_norm ^ 2 = 1 + 2 * (A * c) + (A * c) ^ 2 + (-(A * freq) * s) ^ 2 := by
    rw [hznorm]; ring
  have hac_lo : -(A / 3) < A * c := by linarith
  have hac_lt : |A * c| < A / 3 := abs_lt.mpr ⟨hac_lo, by linarith⟩
  have hc_lt : |c| < 1 / 3 := by
    have h := hac_lt
    rw [abs_mul, abs_of_pos hA] at h
    exact (mul_lt_mul_iff_right₀ hA).mp (by rwa [show A * (1 / 3 : ℝ) = A / 3 by ring])
  have hc2_lt : c ^ 2 < 1 / 9 := by
    have h := pow_lt_pow_left₀ hc_lt (abs_nonneg c) two_ne_zero
    rw [sq_abs] at h; linarith
  have hs2_gt : (4 / 5 : ℝ) ^ 2 < |s| ^ 2 := by rw [sq_abs]; linarith
  have hs_gt : 4 / 5 < |s| := lt_of_pow_lt_pow_left₀ 2 (abs_nonneg s) hs2_gt
  refine ⟨hac_lt, ?_⟩
  rw [abs_mul, abs_neg, abs_of_pos (mul_pos hA hfreq)]
  have hmul := mul_lt_mul_of_pos_left hs_gt (mul_pos hA hfreq)
  linarith

private lemma exists_packet_subinterval_root {F : FermiCurve} {γ : Geometry.SupportConvexCurve}
    (hcd : ContDiff ℝ 3 γ.h) (hF : F = supportCurveToFermiCurve γ hcd) {η : ℝ → ℝ}
    (hh_top : ∀ u ∈ Ioo (1 / 20 : ℝ) (3 / 20), γ.h u = 1 + η u)
    (hpt_opp : ∀ v ∈ Ioo Real.pi (Real.pi + 1 / 2), γ.point v = Geometry.unitOuterNormal v)
    (hcos_core : ∀ n u, u ∈ Icc (pktStart n + pktLen n / 4) (pktStart n + 3 * pktLen n / 4) →
      η u = pktAmp n * Real.cos (pktFreq n * (u - pktStart n)))
    (n m : ℕ) (hm1 : 3 * (n + 1) ≤ m) (hm2 : m + 1 ≤ 5 * (n + 1))
    {p : Plane} (hp : p ∈ F) {q : Plane} (hq : ‖q‖ < pktAmp n / 4) :
    let freq := pktFreq n
    let ω₁ := pktAmp n * freq / 2
    let ω₂ := max 10 (Metric.diam (F : Set Plane) + 1)
    let θ₀ := pktStart n + (m : ℝ) * (Real.pi / freq)
    let θ₁ := pktStart n + ((m + 1 : ℕ) : ℝ) * (Real.pi / freq)
    ∃ ψ₁ ψ₂ : ℝ,
      ψ₁ ∈ Ioo θ₀ θ₁ ∧
      γ.point ψ₁ + γ.point ψ₂ = q ∧
      WithLp.toLp 2 (γ.point ψ₁, γ.point ψ₂) ∈ separatedProdSet F ω₁ ω₂ p ∧
      |⟪F.inwardNormal (γ.point ψ₁), F.unitTangent (γ.point ψ₂)⟫_ℝ| ≤ 4 * ω₁ := by
  let a := pktStart n
  let L := pktLen n
  let freq := pktFreq n
  let A := pktAmp n
  let ω₁ := A * freq / 2
  let ω₂ := max 10 (Metric.diam (F : Set Plane) + 1)
  have hfreq : 0 < freq := pktFreq_pos n
  have hA : 0 < A := pktAmp_pos n
  have hA_small : A ≤ 1 / 1000000 := pktAmp_le_small n
  have hAf_small : A * freq ≤ 1 / 30000 := pktAmp_mul_pktFreq_le_small n
  have hAf2_small : A * freq ^ 2 ≤ 1 / 1024 := pktAmp_mul_pktFreq_sq_le_small n
  have hpi_div_freq : Real.pi / freq = L / (8 * ((n + 1 : ℕ) : ℝ)) := by
    have hmul := pktFreq_mul_pktLen n
    have hn_pos : (0 : ℝ) < 8 * ((n + 1 : ℕ) : ℝ) := by positivity
    rw [div_eq_div_iff hfreq.ne' hn_pos.ne']
    dsimp [freq, L]; linarith
  let θ_node : ℕ → ℝ := fun j ↦ a + (j : ℝ) * (Real.pi / freq)
  have hθ_mem_core : ∀ j : ℕ, 3 * (n + 1) ≤ j → j ≤ 5 * (n + 1) →
      θ_node j ∈ Icc (a + 3 * L / 8) (a + 5 * L / 8) := fun j hj1 hj2 ↦ by
    dsimp [θ_node]; rw [hpi_div_freq]
    have hj1' : 3 * ((n + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hj2' : (j : ℝ) ≤ 5 * ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hj2
    have hlo : 3 * L / 8 ≤ (j : ℝ) * (L / (8 * ((n + 1 : ℕ) : ℝ))) := by
      rw [show (j : ℝ) * (L / (8 * ((n + 1 : ℕ) : ℝ))) =
          ((j : ℝ) * L) / (8 * ((n + 1 : ℕ) : ℝ)) by ring, le_div_iff₀ (by positivity)]
      nlinarith [pktLen_pos n]
    have hhi : (j : ℝ) * (L / (8 * ((n + 1 : ℕ) : ℝ))) ≤ 5 * L / 8 := by
      rw [show (j : ℝ) * (L / (8 * ((n + 1 : ℕ) : ℝ))) =
          ((j : ℝ) * L) / (8 * ((n + 1 : ℕ) : ℝ)) by ring, div_le_iff₀ (by positivity)]
      nlinarith [pktLen_pos n]
    exact ⟨by linarith, by linarith⟩
  have hθ_norm_point : ∀ j : ℕ, 3 * (n + 1) ≤ j → j ≤ 5 * (n + 1) →
      ‖γ.point (θ_node j)‖ = 1 + A * (-1 : ℝ) ^ j := fun j hj1 hj2 ↦ by
    have hmem := hθ_mem_core j hj1 hj2
    have hmem' : θ_node j ∈ Icc (pktStart n + 5 * pktLen n / 16)
        (pktStart n + 11 * pktLen n / 16) :=
      ⟨by dsimp [a, L] at hmem; linarith [hmem.1, pktLen_pos n],
        by dsimp [a, L] at hmem; linarith [hmem.2, pktLen_pos n]⟩
    have hform := (point_core_formula hh_top hcos_core n hmem').2.2
    have harg : freq * (θ_node j - a) = (j : ℝ) * Real.pi := by
      dsimp [θ_node]; field_simp [hfreq.ne']; ring
    have hsin0 : Real.sin (freq * (θ_node j - a)) = 0 := by
      rw [harg, ← Int.cast_natCast, Real.sin_int_mul_pi]
    have hcos_j : Real.cos (freq * (θ_node j - a)) = (-1 : ℝ) ^ j := by
      rw [harg, Real.cos_nat_mul_pi]
    rw [hform, hsin0, hcos_j, mul_zero, zero_smul, add_zero, norm_smul,
      Geometry.norm_unitOuterNormal, mul_one]
    change |1 + A * (-1 : ℝ) ^ j| = 1 + A * (-1 : ℝ) ^ j
    rw [abs_of_nonneg]
    rcases Nat.even_or_odd j with hj_ev | hj_odd
    · rw [hj_ev.neg_one_pow]; linarith [hA]
    · rw [hj_odd.neg_one_pow]; linarith [hA_small]
  have hθ_lt : θ_node m < θ_node (m + 1) := by
    dsimp [θ_node]; push_cast
    linarith [div_pos Real.pi_pos hfreq]
  have hnorm_m := hθ_norm_point m hm1 (by omega)
  have hnorm_m1 := hθ_norm_point (m + 1) (by omega) hm2
  have hcont_dist : Continuous (fun u : ℝ ↦ ‖q - γ.point u‖) :=
    (continuous_const.sub (contDiff_two_point_of_contDiff_three hcd).continuous).norm
  obtain ⟨ψ₁, hψ₁_oo, hdist1⟩ : ∃ ψ₁ ∈ Ioo (θ_node m) (θ_node (m + 1)), ‖q - γ.point ψ₁‖ = 1 := by
    rcases Nat.even_or_odd m with hm_ev | hm_odd
    · have hgt : 1 < ‖q - γ.point (θ_node m)‖ := by
        have htri' : ‖γ.point (θ_node m)‖ ≤ ‖γ.point (θ_node m) - q‖ + ‖q‖ := by
          simpa using norm_add_le (γ.point (θ_node m) - q) q
        rw [norm_sub_rev, hnorm_m, hm_ev.neg_one_pow] at htri'
        linarith [hq, hA]
      have hlt : ‖q - γ.point (θ_node (m + 1))‖ < 1 := by
        have htri' := norm_sub_le q (γ.point (θ_node (m + 1)))
        rw [hnorm_m1, hm_ev.add_one.neg_one_pow] at htri'
        linarith [hq, hA]
      obtain ⟨ψ₁, hψ₁_cc, h1⟩ := intermediate_value_Icc' hθ_lt.le
        hcont_dist.continuousOn ⟨hlt.le, hgt.le⟩
      dsimp only at h1
      refine ⟨ψ₁, ⟨lt_of_le_of_ne hψ₁_cc.1 fun heq ↦ ?_,
        lt_of_le_of_ne hψ₁_cc.2 fun heq ↦ ?_⟩, h1⟩
      · rw [← heq] at h1; linarith
      · rw [heq] at h1; linarith
    · have hlt : ‖q - γ.point (θ_node m)‖ < 1 := by
        have htri' := norm_sub_le q (γ.point (θ_node m))
        rw [hnorm_m, hm_odd.neg_one_pow] at htri'
        linarith [hq, hA]
      have hgt : 1 < ‖q - γ.point (θ_node (m + 1))‖ := by
        have htri' : ‖γ.point (θ_node (m + 1))‖ ≤ ‖γ.point (θ_node (m + 1)) - q‖ + ‖q‖ := by
          simpa using norm_add_le (γ.point (θ_node (m + 1)) - q) q
        rw [norm_sub_rev, hnorm_m1, hm_odd.add_one.neg_one_pow] at htri'
        linarith [hq, hA]
      obtain ⟨ψ₁, hψ₁_cc, h1⟩ := intermediate_value_Icc hθ_lt.le
        hcont_dist.continuousOn ⟨hlt.le, hgt.le⟩
      dsimp only at h1
      refine ⟨ψ₁, ⟨lt_of_le_of_ne hψ₁_cc.1 fun heq ↦ ?_,
        lt_of_le_of_ne hψ₁_cc.2 fun heq ↦ ?_⟩, h1⟩
      · rw [← heq] at h1; linarith
      · rw [heq] at h1; linarith
  have hθm_core := hθ_mem_core m hm1 (by omega)
  have hθm1_core := hθ_mem_core (m + 1) (by omega) hm2
  have hψ₁_core : ψ₁ ∈ Icc (a + 3 * L / 8) (a + 5 * L / 8) :=
    ⟨by linarith [hθm_core.1, hψ₁_oo.1], by linarith [hθm1_core.2, hψ₁_oo.2]⟩
  have hψ₁_top : ψ₁ ∈ Ioo (1 / 20 : ℝ) (3 / 20) := by
    have h1 := (pktStart_mem_Ico n).1
    have h2 := (pktStart_mem_Ico (n + 1)).2
    rw [pktStart_succ] at h2
    exact ⟨by dsimp [a, L] at hψ₁_core; linarith [hψ₁_core.1, pktLen_pos n],
      by dsimp [a, L] at hψ₁_core; linarith [hψ₁_core.2, pktLen_pos n]⟩
  have hψ₁_in : ψ₁ ∈ Icc (pktStart n + 5 * pktLen n / 16)
      (pktStart n + 11 * pktLen n / 16) :=
    ⟨by dsimp [a, L] at hψ₁_core; linarith [hψ₁_core.1, pktLen_pos n],
      by dsimp [a, L] at hψ₁_core; linarith [hψ₁_core.2, pktLen_pos n]⟩
  obtain ⟨_, _, hpt_ψ₁⟩ := point_core_formula hh_top hcos_core n hψ₁_in
  let c_osc := Real.cos (freq * (ψ₁ - a))
  let s_osc := Real.sin (freq * (ψ₁ - a))
  let η₁ := A * c_osc
  let η₁' := -(A * freq) * s_osc
  have hη₁_abs : |η₁| ≤ A := by
    dsimp [η₁]; rw [abs_mul, abs_of_pos hA]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hA.le
  have hη₁'_abs : |η₁'| ≤ A * freq := by
    dsimp [η₁']; rw [abs_mul, abs_neg, abs_of_pos (mul_pos hA hfreq)]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (mul_pos hA hfreq).le
  let w : Plane := γ.point ψ₁ - q
  have hw_norm : ‖w‖ = 1 := by change ‖γ.point ψ₁ - q‖ = 1; rw [norm_sub_rev]; exact hdist1
  have hw_close : ‖w - Geometry.unitOuterNormal ψ₁‖ ≤ 1 / 500 := by
    have hdecomp : w - Geometry.unitOuterNormal ψ₁ =
        (η₁ • Geometry.unitOuterNormal ψ₁ + η₁' • Geometry.unitTangent ψ₁) - q := by
      change γ.point ψ₁ - q - Geometry.unitOuterNormal ψ₁ =
        (A * Real.cos (freq * (ψ₁ - a))) • Geometry.unitOuterNormal ψ₁ +
          (-(A * freq) * Real.sin (freq * (ψ₁ - a))) • Geometry.unitTangent ψ₁ - q
      rw [hpt_ψ₁]; module
    rw [hdecomp]
    have h1 := norm_sub_le (η₁ • Geometry.unitOuterNormal ψ₁ + η₁' • Geometry.unitTangent ψ₁) q
    have h2 := norm_add_le (η₁ • Geometry.unitOuterNormal ψ₁) (η₁' • Geometry.unitTangent ψ₁)
    rw [norm_smul, Geometry.norm_unitOuterNormal, mul_one, norm_smul, Geometry.norm_unitTangent,
      mul_one, Real.norm_eq_abs, Real.norm_eq_abs] at h2
    linarith [hq, hA_small, hAf_small]
  have hw0 : 4 / 5 ≤ w 0 := by
    have hd0 : |w 0 - Real.cos ψ₁| ≤ 1 / 500 := by
      have h := PiLp.norm_apply_le (w - Geometry.unitOuterNormal ψ₁) 0
      rw [Real.norm_eq_abs] at h
      simpa [Geometry.unitOuterNormal_def] using h.trans hw_close
    have hc_lo : 9 / 10 ≤ Real.cos ψ₁ := by
      have := one_sub_cos_le_sq_div_two' ψ₁
      have hsq : ψ₁ ^ 2 ≤ (3 / 20 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by linarith [hψ₁_top.1]) hψ₁_top.2.le 2
      linarith
    linarith [(abs_le.mp hd0).1]
  have hw1_bounds : 1 / 32 ≤ w 1 ∧ w 1 ≤ 7 / 40 := by
    have hd1 : |w 1 - Real.sin ψ₁| ≤ 1 / 500 := by
      have h := PiLp.norm_apply_le (w - Geometry.unitOuterNormal ψ₁) 1
      rw [Real.norm_eq_abs] at h
      simpa [Geometry.unitOuterNormal_def] using h.trans hw_close
    have hψ₁_nn : 0 ≤ ψ₁ := by linarith [hψ₁_top.1]
    have hs_lo : 3 / 80 ≤ Real.sin ψ₁ := by
      have := sin_ge_of_nonneg_le_half' hψ₁_nn (by linarith [hψ₁_top.2])
      linarith [hψ₁_top.1]
    have hs_hi : Real.sin ψ₁ ≤ 3 / 20 := (Real.sin_le hψ₁_nn).trans hψ₁_top.2.le
    exact ⟨by linarith [(abs_le.mp hd1).1], by linarith [(abs_le.mp hd1).2]⟩
  obtain ⟨ψ₂, hψ₂_mem, hu₂_eq⟩ :=
    exists_unitOuterNormal_opposite hw_norm hw0 hw1_bounds.1 hw1_bounds.2
  have hpt_ψ₂ : γ.point ψ₂ = q - γ.point ψ₁ := by
    rw [hpt_opp ψ₂ ⟨by linarith [hψ₂_mem.1], by linarith [hψ₂_mem.2]⟩, hu₂_eq]
    change -(γ.point ψ₁ - q) = q - γ.point ψ₁; abel
  have hsum_eq : γ.point ψ₁ + γ.point ψ₂ = q := by rw [hpt_ψ₂]; abel
  have hpt_norm_sq : ‖γ.point ψ₁‖ ^ 2 = (1 + η₁) ^ 2 + (η₁') ^ 2 := by
    rw [hpt_ψ₁]; exact norm_sq_linComb_unitOuterNormal_unitTangent (1 + η₁) η₁' ψ₁
  have hnorm_z1_lo : 1 - A / 4 < ‖γ.point ψ₁‖ := by
    have htri : ‖q - γ.point ψ₁‖ ≤ ‖q‖ + ‖γ.point ψ₁‖ := by
      simpa using norm_sub_le q (γ.point ψ₁)
    linarith [hq, hdist1]
  have hnorm_z1_hi : ‖γ.point ψ₁‖ < 1 + A / 4 := by
    have htri : ‖γ.point ψ₁‖ ≤ ‖γ.point ψ₁ - q‖ + ‖q‖ := by
      simpa using norm_add_le (γ.point ψ₁ - q) q
    rw [norm_sub_rev] at htri; linarith [hq, hdist1]
  obtain ⟨hη₁_lt_third, hη₁'_gt⟩ := osc_amp_cos_sin_bounds hA hA_small hfreq hAf2_small
    (Real.sin_sq_add_cos_sq (freq * (ψ₁ - a))) (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
    hpt_norm_sq hnorm_z1_lo hnorm_z1_hi
  have hanti_z1 : F.antipodal (γ.point ψ₁) = -Geometry.unitOuterNormal ψ₁ := by
    rw [hF, supportCurveToFermiCurve_antipodal_point γ hcd ψ₁,
      hpt_opp (ψ₁ + Real.pi) ⟨by linarith [hψ₁_top.1], by linarith [hψ₁_top.2]⟩]
    ext i; fin_cases i <;> simp [Geometry.unitOuterNormal_def, Real.cos_add_pi, Real.sin_add_pi]
  have hdiff_anti : γ.point ψ₂ - F.antipodal (γ.point ψ₁) =
      q - (η₁ • Geometry.unitOuterNormal ψ₁ + η₁' • Geometry.unitTangent ψ₁) := by
    rw [hpt_ψ₂, hanti_z1, hpt_ψ₁]; module
  have hpert_norm_ge : |η₁'| ≤
      ‖η₁ • Geometry.unitOuterNormal ψ₁ + η₁' • Geometry.unitTangent ψ₁‖ := by
    have hsq := norm_sq_linComb_unitOuterNormal_unitTangent η₁ η₁' ψ₁
    nlinarith [norm_nonneg (η₁ • Geometry.unitOuterNormal ψ₁ + η₁' • Geometry.unitTangent ψ₁),
      abs_nonneg η₁', sq_abs η₁', sq_nonneg η₁]
  have hpert_norm_le :
      ‖η₁ • Geometry.unitOuterNormal ψ₁ + η₁' • Geometry.unitTangent ψ₁‖ ≤ |η₁| + |η₁'| := by
    have h1 := norm_add_le (η₁ • Geometry.unitOuterNormal ψ₁) (η₁' • Geometry.unitTangent ψ₁)
    rwa [norm_smul, Geometry.norm_unitOuterNormal, mul_one, norm_smul, Geometry.norm_unitTangent,
      mul_one, Real.norm_eq_abs, Real.norm_eq_abs] at h1
  have hA_lt_Af : A ≤ A * freq / 480 := by
    have hf480 : (480 : ℝ) ≤ freq := by
      rw [show freq = pktFreq n from rfl, pktFreq_apply, le_div_iff₀ (pktLen_pos n)]
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have h1 : (24 : ℝ) ≤ 8 * Real.pi * ((n + 1 : ℕ) : ℝ) := by
        have hpi3 : (24 : ℝ) ≤ 8 * Real.pi := by linarith [Real.pi_gt_three]
        calc (24 : ℝ) = 24 * 1 := by ring
          _ ≤ (8 * Real.pi) * ((n + 1 : ℕ) : ℝ) :=
            mul_le_mul hpi3 hn1 zero_le_one (by positivity)
      linarith [pktLen_le n]
    have hmul := mul_le_mul_of_nonneg_left hf480 hA.le
    linarith
  have hdist_anti_lo : ω₁ ≤ dist (F.antipodal (γ.point ψ₁)) (γ.point ψ₂) := by
    rw [dist_comm, dist_eq_norm, hdiff_anti]
    have htri : ‖η₁ • Geometry.unitOuterNormal ψ₁ + η₁' • Geometry.unitTangent ψ₁‖ ≤
        ‖q - (η₁ • Geometry.unitOuterNormal ψ₁ + η₁' • Geometry.unitTangent ψ₁)‖ + ‖q‖ := by
      have h := norm_add_le
        ((η₁ • Geometry.unitOuterNormal ψ₁ + η₁' • Geometry.unitTangent ψ₁) - q) q
      rwa [sub_add_cancel, norm_sub_rev] at h
    have hω_eq : ω₁ = A * freq / 2 := rfl
    linarith [hq, hpert_norm_ge, hη₁'_gt]
  have hdist_anti_hi : dist (F.antipodal (γ.point ψ₁)) (γ.point ψ₂) ≤ 4 * ω₁ := by
    rw [dist_comm, dist_eq_norm, hdiff_anti]
    have htri := norm_sub_le q (η₁ • Geometry.unitOuterNormal ψ₁ + η₁' • Geometry.unitTangent ψ₁)
    have hω_eq : ω₁ = A * freq / 2 := rfl
    linarith [hq, hpert_norm_le, hη₁_lt_third.le, hη₁'_abs]
  have hdist_direct_lo : ω₁ ≤ dist (γ.point ψ₁) (γ.point ψ₂) := by
    rw [dist_eq_norm]
    have hu_two : ‖Geometry.unitOuterNormal ψ₁ - (-Geometry.unitOuterNormal ψ₁)‖ = 2 := by
      rw [sub_neg_eq_add, ← two_smul ℝ, norm_smul, Geometry.norm_unitOuterNormal, mul_one]
      norm_num
    have hz1_u : ‖γ.point ψ₁ - Geometry.unitOuterNormal ψ₁‖ ≤ 1 / 500 := by
      rw [hpt_ψ₁, show (1 + η₁) • Geometry.unitOuterNormal ψ₁ + η₁' • Geometry.unitTangent ψ₁ -
          Geometry.unitOuterNormal ψ₁ =
        η₁ • Geometry.unitOuterNormal ψ₁ + η₁' • Geometry.unitTangent ψ₁ by module]
      linarith [hpert_norm_le, hη₁_abs, hη₁'_abs, hA_small, hAf_small]
    have hz2_u : ‖γ.point ψ₂ - (-Geometry.unitOuterNormal ψ₁)‖ ≤ 4 * ω₁ := by
      rwa [← hanti_z1, ← dist_eq_norm, dist_comm]
    have htri2 := norm_add_le (Geometry.unitOuterNormal ψ₁ - γ.point ψ₁)
      (γ.point ψ₁ - γ.point ψ₂)
    have htri3 : 2 ≤ ‖Geometry.unitOuterNormal ψ₁ - γ.point ψ₁‖ +
        ‖γ.point ψ₁ - γ.point ψ₂‖ + ‖γ.point ψ₂ - (-Geometry.unitOuterNormal ψ₁)‖ := by
      have h := norm_add_le (Geometry.unitOuterNormal ψ₁ - γ.point ψ₂)
        (γ.point ψ₂ - (-Geometry.unitOuterNormal ψ₁))
      rw [sub_add_sub_cancel, hu_two] at h
      have h' : ‖Geometry.unitOuterNormal ψ₁ - γ.point ψ₂‖ ≤
          ‖Geometry.unitOuterNormal ψ₁ - γ.point ψ₁‖ + ‖γ.point ψ₁ - γ.point ψ₂‖ := by
        simpa [sub_add_sub_cancel] using htri2
      linarith
    rw [norm_sub_rev (Geometry.unitOuterNormal ψ₁)] at htri3
    have hω_small : ω₁ ≤ 1 / 60000 := by change A * freq / 2 ≤ 1 / 60000; linarith [hAf_small]
    linarith
  have hz1_mem : γ.point ψ₁ ∈ F := by
    rw [hF]; exact (mem_supportCurveToFermiCurve γ hcd).mpr (mem_range_self ψ₁)
  have hz2_mem : γ.point ψ₂ ∈ F := by
    rw [hF]; exact (mem_supportCurveToFermiCurve γ hcd).mpr (mem_range_self ψ₂)
  have hdiam1 : dist (γ.point ψ₁) p ≤ ω₂ :=
    (Metric.dist_le_diam_of_mem F.isCompact_carrier.isBounded hz1_mem hp).trans
      ((le_add_of_nonneg_right zero_le_one).trans (le_max_right 10 _))
  have hdiam2 : dist (γ.point ψ₂) p ≤ ω₂ :=
    (Metric.dist_le_diam_of_mem F.isCompact_carrier.isBounded hz2_mem hp).trans
      ((le_add_of_nonneg_right zero_le_one).trans (le_max_right 10 _))
  have hjac_hi : |⟪F.inwardNormal (γ.point ψ₁), F.unitTangent (γ.point ψ₂)⟫_ℝ| ≤ 4 * ω₁ := by
    rw [FermiCurve.inwardNormal_apply,
      abs_inner_rot90_unit_eq _ _ (F.norm_unitTangent _) (F.norm_unitTangent _)]
    have hdiff_le2 : ‖F.unitTangent (γ.point ψ₁) - F.unitTangent (γ.point ψ₂)‖ ≤ 2 := by
      have := norm_sub_le (F.unitTangent (γ.point ψ₁)) (F.unitTangent (γ.point ψ₂))
      rw [F.norm_unitTangent, F.norm_unitTangent] at this; linarith
    have hut₁ : F.unitTangent (γ.point ψ₁) = Geometry.unitTangent ψ₁ := by
      rw [hF]; exact supportCurveToFermiCurve_unitTangent_point γ hcd ψ₁
    have hut₂ : F.unitTangent (γ.point ψ₂) = Geometry.unitTangent ψ₂ := by
      rw [hF]; exact supportCurveToFermiCurve_unitTangent_point γ hcd ψ₂
    have hpt₂_u : γ.point ψ₂ = Geometry.unitOuterNormal ψ₂ :=
      hpt_opp ψ₂ ⟨by linarith [hψ₂_mem.1], by linarith [hψ₂_mem.2]⟩
    have hsum_eq_anti : ‖F.unitTangent (γ.point ψ₁) + F.unitTangent (γ.point ψ₂)‖ =
        dist (F.antipodal (γ.point ψ₁)) (γ.point ψ₂) := by
      rw [hut₁, hut₂, hanti_z1, hpt₂_u, dist_eq_norm]
      have hu_pi : -Geometry.unitOuterNormal ψ₁ = Geometry.unitOuterNormal (ψ₁ + Real.pi) := by
        ext i; fin_cases i <;>
          simp [Geometry.unitOuterNormal_def, Real.cos_add_pi, Real.sin_add_pi]
      have htan_pi : Geometry.unitTangent ψ₁ = -Geometry.unitTangent (ψ₁ + Real.pi) := by
        ext i; fin_cases i <;>
          simp [Geometry.unitTangent_def, Real.sin_add_pi, Real.cos_add_pi]
      rw [hu_pi, htan_pi, show -Geometry.unitTangent (ψ₁ + Real.pi) + Geometry.unitTangent ψ₂ =
          Geometry.unitTangent ψ₂ - Geometry.unitTangent (ψ₁ + Real.pi) by abel,
        unitTangent_eq_rot90_unitOuterNormal, unitTangent_eq_rot90_unitOuterNormal,
        ← rot90LI_apply, ← rot90LI_apply, ← rot90LI.map_sub, rot90LI.norm_map, norm_sub_rev]
    rw [hsum_eq_anti]
    have hprod := mul_le_mul hdiff_le2 hdist_anti_hi dist_nonneg zero_le_two
    linarith
  exact ⟨ψ₁, ψ₂, hψ₁_oo, hsum_eq,
    mem_separatedProdSet.mpr ⟨mem_prodCurve.mpr ⟨hz1_mem, hz2_mem⟩,
      le_min hdist_direct_lo hdist_anti_lo,
      (min_le_left _ _).trans hdiam1, (min_le_left _ _).trans hdiam2⟩,
    hjac_hi⟩

private lemma exists_packet_sum_roots {F : FermiCurve} {γ : Geometry.SupportConvexCurve}
    (hcd : ContDiff ℝ 3 γ.h) (hF : F = supportCurveToFermiCurve γ hcd) {η : ℝ → ℝ}
    (hh_top : ∀ u ∈ Ioo (1 / 20 : ℝ) (3 / 20), γ.h u = 1 + η u)
    (hpt_opp : ∀ v ∈ Ioo Real.pi (Real.pi + 1 / 2), γ.point v = Geometry.unitOuterNormal v)
    (hcos_core : ∀ n u, u ∈ Icc (pktStart n + pktLen n / 4) (pktStart n + 3 * pktLen n / 4) →
      η u = pktAmp n * Real.cos (pktFreq n * (u - pktStart n)))
    (n : ℕ) {p : Plane} (hp : p ∈ F) {q : Plane} (hq : ‖q‖ < pktAmp n / 4) :
    let ω₁ := pktAmp n * pktFreq n / 2
    let ω₂ := max 10 (Metric.diam (F : Set Plane) + 1)
    ∃ root : Fin (2 * (n + 1)) → ProdPlane,
      Function.Injective root ∧
      (∀ k, root k ∈ separatedProdSet F ω₁ ω₂ p) ∧
      (∀ k, sumMap (root k) = q) ∧
      (∀ k, |⟪F.inwardNormal (root k).fst, F.unitTangent (root k).snd⟫_ℝ| ≤ 4 * ω₁) := by
  classical
  let a := pktStart n
  let L := pktLen n
  let freq := pktFreq n
  let ω₁ := pktAmp n * freq / 2
  let ω₂ := max 10 (Metric.diam (F : Set Plane) + 1)
  have hfreq : 0 < freq := pktFreq_pos n
  have hpi_div_freq : Real.pi / freq = L / (8 * ((n + 1 : ℕ) : ℝ)) := by
    have hmul := pktFreq_mul_pktLen n
    have hn_pos : (0 : ℝ) < 8 * ((n + 1 : ℕ) : ℝ) := by positivity
    rw [div_eq_div_iff hfreq.ne' hn_pos.ne']
    dsimp [freq, L]; linarith
  let θ_node : ℕ → ℝ := fun j ↦ a + (j : ℝ) * (Real.pi / freq)
  have hθ_mem_core : ∀ j : ℕ, 3 * (n + 1) ≤ j → j ≤ 5 * (n + 1) →
      θ_node j ∈ Icc (a + 3 * L / 8) (a + 5 * L / 8) := fun j hj1 hj2 ↦ by
    dsimp [θ_node]; rw [hpi_div_freq]
    have hj1' : 3 * ((n + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hj2' : (j : ℝ) ≤ 5 * ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hj2
    have hlo : 3 * L / 8 ≤ (j : ℝ) * (L / (8 * ((n + 1 : ℕ) : ℝ))) := by
      rw [show (j : ℝ) * (L / (8 * ((n + 1 : ℕ) : ℝ))) =
          ((j : ℝ) * L) / (8 * ((n + 1 : ℕ) : ℝ)) by ring, le_div_iff₀ (by positivity)]
      nlinarith [pktLen_pos n]
    have hhi : (j : ℝ) * (L / (8 * ((n + 1 : ℕ) : ℝ))) ≤ 5 * L / 8 := by
      rw [show (j : ℝ) * (L / (8 * ((n + 1 : ℕ) : ℝ))) =
          ((j : ℝ) * L) / (8 * ((n + 1 : ℕ) : ℝ)) by ring, div_le_iff₀ (by positivity)]
      nlinarith [pktLen_pos n]
    exact ⟨by linarith, by linarith⟩
  have hsub_sol : ∀ k : Fin (2 * (n + 1)),
      ∃ ψ₁ ψ₂ : ℝ,
        ψ₁ ∈ Ioo (θ_node (3 * (n + 1) + k.1)) (θ_node (3 * (n + 1) + k.1 + 1)) ∧
        γ.point ψ₁ + γ.point ψ₂ = q ∧
        WithLp.toLp 2 (γ.point ψ₁, γ.point ψ₂) ∈ separatedProdSet F ω₁ ω₂ p ∧
        |⟪F.inwardNormal (γ.point ψ₁), F.unitTangent (γ.point ψ₂)⟫_ℝ| ≤ 4 * ω₁ :=
    fun k ↦ exists_packet_subinterval_root hcd hF hh_top hpt_opp hcos_core n
      (3 * (n + 1) + k.1) (by omega) (by omega) hp hq
  choose f₁ f₂ hf₁_oo hf_sum hf_sep hf_jac using hsub_sol
  refine ⟨fun k ↦ WithLp.toLp 2 (γ.point (f₁ k), γ.point (f₂ k)), ?_, hf_sep, ?_, hf_jac⟩
  · intro k₁ k₂ heq
    by_contra hne
    have hpt_eq : γ.point (f₁ k₁) = γ.point (f₁ k₂) := congrArg WithLp.fst heq
    have hanti_eq : F.antipodal (γ.point (f₁ k₁)) = F.antipodal (γ.point (f₁ k₂)) :=
      congrArg F.antipodal hpt_eq
    have htop : ∀ k, f₁ k ∈ Ioo (1 / 20 : ℝ) (3 / 20) := fun k ↦ by
      have hm1 := hθ_mem_core (3 * (n + 1) + k.1) (by omega) (by omega)
      have hm2 := hθ_mem_core (3 * (n + 1) + k.1 + 1) (by omega) (by omega)
      have h1 := (pktStart_mem_Ico n).1
      have h2 := (pktStart_mem_Ico (n + 1)).2
      rw [pktStart_succ] at h2
      exact ⟨by dsimp [a, L] at hm1; linarith [(hf₁_oo k).1, hm1.1, pktLen_pos n],
        by dsimp [a, L] at hm2; linarith [(hf₁_oo k).2, hm2.2, pktLen_pos n]⟩
    rw [hF, supportCurveToFermiCurve_antipodal_point γ hcd,
      supportCurveToFermiCurve_antipodal_point γ hcd,
      hpt_opp _ ⟨by linarith [(htop k₁).1], by linarith [(htop k₁).2]⟩,
      hpt_opp _ ⟨by linarith [(htop k₂).1], by linarith [(htop k₂).2]⟩] at hanti_eq
    have hc : Real.cos (f₁ k₁) = Real.cos (f₁ k₂) := by
      have h := congrArg (fun v : Plane ↦ v 0) hanti_eq
      simp only [Geometry.unitOuterNormal_def, WithLp.ofLp_toLp, Fin.isValue,
        Matrix.cons_val_zero, Real.cos_add_pi] at h
      linarith
    have hs : Real.sin (f₁ k₁) = Real.sin (f₁ k₂) := by
      have h := congrArg (fun v : Plane ↦ v 1) hanti_eq
      simp only [Geometry.unitOuterNormal_def, WithLp.ofLp_toLp, Fin.isValue,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.sin_add_pi] at h
      linarith
    obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp
      (Real.Angle.cos_sin_inj hc hs).symm
    have hlt : (m : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by
      linarith [(htop k₁).1, (htop k₁).2, (htop k₂).1, (htop k₂).2, Real.pi_gt_three]
    have hgt : (-1 : ℝ) * (2 * Real.pi) < (m : ℝ) * (2 * Real.pi) := by
      linarith [(htop k₁).1, (htop k₁).2, (htop k₂).1, (htop k₂).2, Real.pi_gt_three]
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hm_lo : (-1 : ℤ) < m := by exact_mod_cast lt_of_mul_lt_mul_right hgt h2pi.le
    have hm_hi : m < (1 : ℤ) := by exact_mod_cast lt_of_mul_lt_mul_right hlt h2pi.le
    have hm0 : m = 0 := by omega
    have hf_eq : f₁ k₁ = f₁ k₂ := by
      rw [hm0, Int.cast_zero, mul_zero, sub_eq_zero] at hm; exact hm.symm
    have hk_ne : k₁.1 ≠ k₂.1 := fun h ↦ hne (Fin.ext h)
    have hstep_pos : 0 < Real.pi / freq := div_pos Real.pi_pos hfreq
    rcases lt_or_gt_of_ne hk_ne with hlt_k | hgt_k
    · have hle_θ : θ_node (3 * (n + 1) + k₁.1 + 1) ≤ θ_node (3 * (n + 1) + k₂.1) := by
        dsimp [θ_node]
        have : ((3 * (n + 1) + k₁.1 + 1 : ℕ) : ℝ) ≤ ((3 * (n + 1) + k₂.1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 3 * (n + 1) + k₁.1 + 1 ≤ 3 * (n + 1) + k₂.1)
        nlinarith
      linarith [(hf₁_oo k₁).2, (hf₁_oo k₂).1]
    · have hle_θ : θ_node (3 * (n + 1) + k₂.1 + 1) ≤ θ_node (3 * (n + 1) + k₁.1) := by
        dsimp [θ_node]
        have : ((3 * (n + 1) + k₂.1 + 1 : ℕ) : ℝ) ≤ ((3 * (n + 1) + k₁.1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 3 * (n + 1) + k₂.1 + 1 ≤ 3 * (n + 1) + k₁.1)
        nlinarith
      linarith [(hf₁_oo k₂).2, (hf₁_oo k₁).1]
  · intro k; simpa [sumMap_apply] using hf_sum k

/-! ### Section 3: Case-2 Disproofs of Lemma `\label{main1}` (`LMPrevised1.tex`, lines 372–377) -/

private lemma not_main1_of_oscillatory {F : FermiCurve} {γ : Geometry.SupportConvexCurve}
    (hcd : ContDiff ℝ 3 γ.h) (hF : F = supportCurveToFermiCurve γ hcd) {η : ℝ → ℝ}
    (hh_top : ∀ u ∈ Ioo (1 / 20 : ℝ) (3 / 20), γ.h u = 1 + η u)
    (hpt_opp : ∀ v ∈ Ioo Real.pi (Real.pi + 1 / 2), γ.point v = Geometry.unitOuterNormal v)
    (hcos_core : ∀ n u, u ∈ Icc (pktStart n + pktLen n / 4) (pktStart n + 3 * pktLen n / 4) →
      η u = pktAmp n * Real.cos (pktFreq n * (u - pktStart n))) :
    ¬ ∃ (X₁ : Set ProdPlane) (C : ℝ), X₁ ⊆ prodCurve F F ∧
        μHE[2] (prodCurve F F \ X₁) = 0 ∧
        ∀ E : Set ProdPlane, MeasurableSet E → E ⊆ X₁ →
          ∀ᵐ q : Plane ∂volume, fiberMultiplicity sumMap E q ≤ ENNReal.ofReal C := by
  rintro ⟨X₁, C, _, hnull, hbound⟩
  have hcr : F.IsCr 2 := hF ▸ supportCurveToFermiCurve_isCr_two γ hcd
  obtain ⟨Z₀, hZ₀_sub, hZ₀_meas, hZ₀_null⟩ := exists_measurable_superset_of_null hnull
  let Z : Set ProdPlane := prodCurve F F ∩ Z₀
  let E : Set ProdPlane := prodCurve F F \ Z
  have hZ_meas : MeasurableSet Z := (measurableSet_prodCurve F F).inter hZ₀_meas
  have hZ_sub : Z ⊆ prodCurve F F := inter_subset_left
  have hZ_null : μHE[2] Z = 0 := measure_mono_null inter_subset_right hZ₀_null
  have hE_meas : MeasurableSet E := (measurableSet_prodCurve F F).diff hZ_meas
  have hE_sub : E ⊆ X₁ := fun z ⟨hzM, hzZ⟩ ↦ by
    by_contra hzX
    exact hzZ ⟨hzM, hZ₀_sub ⟨hzM, hzX⟩⟩
  have hsubm := isEmbeddedSubmanifold_prodCurve hcr hcr
  have hZ_area := lintegral_approxTangentialJacobian_submanifold_eq_lintegral_fiberMultiplicity
    (by norm_num : (1 : ℕ∞ω) ≤ (2 : WithTop ℕ∞)) hsubm isOpen_univ (subset_univ _)
    (contDiff_sumMap.contDiffOn.of_le le_top) hZ_sub hZ_meas
  have hZ_lhs0 : ∫⁻ x in Z, ENNReal.ofReal (approxTangentialJacobian 2 sumMap (prodCurve F F) x)
      ∂μHE[2] = 0 := by
    rw [Measure.restrict_eq_zero.mpr hZ_null, lintegral_zero_measure]
  have hZ_haem := aemeasurable_fiberMultiplicity_submanifold
    (by norm_num : (1 : ℕ∞ω) ≤ (2 : WithTop ℕ∞)) hsubm isOpen_univ (subset_univ _)
    (contDiff_sumMap.contDiffOn.of_le le_top) hZ_sub hZ_meas
  have hZ_ae0 : ∀ᵐ q : Plane ∂volume, fiberMultiplicity sumMap Z q = 0 :=
    (lintegral_eq_zero_iff' hZ_haem).mp (hZ_area.symm.trans hZ_lhs0)
  have hE_ae := hbound E hE_meas hE_sub
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 C)
  let B : Set Plane := Metric.ball 0 (pktAmp n / 4)
  have hB_pos : 0 < volume B :=
    measure_ball_pos volume (0 : Plane) (div_pos (pktAmp_pos n) (by norm_num))
  have hex_q : ∃ q ∈ B, fiberMultiplicity sumMap Z q = 0 ∧
      fiberMultiplicity sumMap E q ≤ ENNReal.ofReal C := by
    by_contra hall
    push Not at hall
    have hbad_null : volume {q : Plane | ¬(fiberMultiplicity sumMap Z q = 0 ∧
        fiberMultiplicity sumMap E q ≤ ENNReal.ofReal C)} = 0 :=
      ae_iff.mp (hZ_ae0.and hE_ae)
    have hsub_bad : B ⊆ {q : Plane | ¬(fiberMultiplicity sumMap Z q = 0 ∧
        fiberMultiplicity sumMap E q ≤ ENNReal.ofReal C)} :=
      fun q hq ⟨h1, h2⟩ ↦ not_le.mpr (hall q hq h1) h2
    have hB0 : volume B = 0 := measure_mono_null hsub_bad hbad_null
    exact hB_pos.ne' hB0
  obtain ⟨q₀, hq₀B, hZq₀, hEq₀⟩ := hex_q
  have hp0 : γ.point 0 ∈ F := by
    rw [hF]; exact (mem_supportCurveToFermiCurve γ hcd).mpr (mem_range_self 0)
  obtain ⟨root, hroot_inj, hroot_sep, hroot_sum, _⟩ := exists_packet_sum_roots hcd hF hh_top
    hpt_opp hcos_core n hp0 (by simpa [B, dist_zero_right] using Metric.mem_ball.mp hq₀B)
  have hZ_empty : Z ∩ sumMap ⁻¹' {q₀} = ∅ := by
    rw [fiberMultiplicity_def] at hZq₀
    exact Set.encard_eq_zero.mp (ENat.toENNReal_eq_zero.mp hZq₀)
  let ι : Fin (2 * (n + 1)) → ↥(E ∩ sumMap ⁻¹' {q₀}) := fun k ↦
    ⟨root k, ⟨(mem_separatedProdSet.mp (hroot_sep k)).1, fun hzZ ↦ by
      have : root k ∈ Z ∩ sumMap ⁻¹' {q₀} := ⟨hzZ, hroot_sum k⟩
      rw [hZ_empty] at this; exact this⟩, hroot_sum k⟩
  have hι_inj : Function.Injective ι := fun k₁ k₂ h ↦ hroot_inj (congrArg Subtype.val h)
  have hcard_ge : ((2 * (n + 1) : ℕ) : ℝ≥0∞) ≤ fiberMultiplicity sumMap E q₀ := by
    rw [fiberMultiplicity_def]
    have henc : ((2 * (n + 1) : ℕ) : ENat) ≤ (E ∩ sumMap ⁻¹' {q₀}).encard := by
      simpa using ENat.card_le_card_of_injective hι_inj
    exact_mod_cast henc
  have hle_enn : ENNReal.ofReal ((2 * (n + 1) : ℕ) : ℝ) ≤ ENNReal.ofReal (max 0 C) := by
    rw [ENNReal.ofReal_natCast]
    exact hcard_ge.trans (hEq₀.trans (ENNReal.ofReal_le_ofReal (le_max_right 0 C)))
  have hreal := (ENNReal.ofReal_le_ofReal_iff (le_max_left 0 C)).mp hle_enn
  push_cast at hreal
  linarith

/-- **Case-2 disproof of Lemma `\label{main1}` on `C^∞` `D₃` quasi-symmetric Fermi curves
(`LMPrevised1.tex`, lines 372–377):** on `oscillatorySymmetricCurve` (`C^∞`, strictly convex,
`IsQuasiSymmetric 2`), no full-`μHE[2]`-measure subset `X₁ ⊆ F × F` and constant `C` bound
`fiberMultiplicity sumMap E` almost everywhere for all measurable `E ⊆ X₁`. -/
theorem not_main1_quasiSymmetric :
    ¬ ∀ (F : FermiCurve), F.IsCr 2 → F.IsStrictlyConvex → F.IsQuasiSymmetric 2 →
      ∃ (X₁ : Set ProdPlane) (C : ℝ), X₁ ⊆ prodCurve F F ∧
        μHE[2] (prodCurve F F \ X₁) = 0 ∧
        ∀ E : Set ProdPlane, MeasurableSet E → E ⊆ X₁ →
          ∀ᵐ q : Plane ∂volume, fiberMultiplicity sumMap E q ≤ ENNReal.ofReal C := by
  intro H
  exact not_main1_of_oscillatory
    (by rw [funext oscSymSupportCurve_h]; exact contDiff_oscSymSupportFun (N := 3))
    oscillatorySymmetricCurve_def
    (fun _ hu ↦ oscSymSupportCurve_h_eq_one_add_symEta
      ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    (fun _ hv ↦ oscSymSupportCurve_point_eq_unitOuterNormal
      ⟨by linarith [hv.1], by linarith [hv.2]⟩)
    (fun _ _ ↦ symEta_eq_cos_on_core)
    (H oscillatorySymmetricCurve (oscillatorySymmetricCurve_isCr 2 (by norm_num))
      oscillatorySymmetricCurve_isStrictlyConvex
      (oscillatorySymmetricCurve_isQuasiSymmetric 2 (by norm_num)))

/-- **Case-2 disproof of Lemma `\label{main1}` on `C²` quasi-asymmetric Fermi curves
(`LMPrevised1.tex`, lines 372–377):** Lemma `\label{main1}` also fails on
`oscillatoryAsymmetricCurve` (`C²`, strictly convex, `IsQuasiAsymmetric 2`). -/
theorem not_main1_quasiAsymmetric :
    ¬ ∀ (F : FermiCurve), F.IsCr 2 → F.IsStrictlyConvex → F.IsQuasiAsymmetric 2 →
      ∃ (X₁ : Set ProdPlane) (C : ℝ), X₁ ⊆ prodCurve F F ∧
        μHE[2] (prodCurve F F \ X₁) = 0 ∧
        ∀ E : Set ProdPlane, MeasurableSet E → E ⊆ X₁ →
          ∀ᵐ q : Plane ∂volume, fiberMultiplicity sumMap E q ≤ ENNReal.ofReal C := by
  intro H
  exact not_main1_of_oscillatory
    (by rw [funext oscAsymSupportCurve_h]; exact contDiff_oscAsymSupportFun)
    oscillatoryAsymmetricCurve_def
    (fun _ ↦ oscAsymSupportCurve_h_eq_one_add_asymEta)
    (fun _ hv ↦ oscAsymSupportCurve_point_eq_unitOuterNormal
      ⟨hv.1, by linarith [hv.2, Real.pi_gt_three]⟩)
    (fun _ _ ↦ asymEta_eq_cos_on_core)
    (H oscillatoryAsymmetricCurve oscillatoryAsymmetricCurve_isCr_two
      oscillatoryAsymmetricCurve_isStrictlyConvex oscillatoryAsymmetricCurve_isQuasiAsymmetric)

/-- **Case-2 disproof of Lemma `\label{main1}` (`LMPrevised1.tex`, lines 372–377):** the verbatim
disjunctive (`IsQuasiAsymmetric 2 ∨ IsQuasiSymmetric 2`) parallelogram multiplicity bound is
false. -/
theorem not_main1 :
    ¬ ∀ (F : FermiCurve), F.IsCr 2 → F.IsStrictlyConvex →
      (F.IsQuasiAsymmetric 2 ∨ F.IsQuasiSymmetric 2) →
      ∃ (X₁ : Set ProdPlane) (C : ℝ), X₁ ⊆ prodCurve F F ∧
        μHE[2] (prodCurve F F \ X₁) = 0 ∧
        ∀ E : Set ProdPlane, MeasurableSet E → E ⊆ X₁ →
          ∀ᵐ q : Plane ∂volume, fiberMultiplicity sumMap E q ≤ ENNReal.ofReal C := by
  intro H
  exact not_main1_quasiSymmetric fun F hcr hconv hqs ↦ H F hcr hconv (Or.inr hqs)

/-! ### Section 4: Case-2 Disproofs of Lemma `\label{sec2b}` (`LMPrevised1.tex`, lines 439–451) -/

private lemma prodCurveParam_arcParam_pair {F : FermiCurve} {z : ProdPlane}
    (hz : z ∈ prodCurve F F) :
    let u : Plane := WithLp.toLp 2 ![F.arcParam z.fst, F.arcParam z.snd]
    u 0 ∈ Ico 0 F.length ∧ u 1 ∈ Ico 0 F.length ∧
      prodCurveParam F F u = z ∧
      paramSumMap F u = sumMap z ∧
      (fderiv ℝ (paramSumMap F) u).normDet =
        |⟪F.inwardNormal z.fst, F.unitTangent z.snd⟫_ℝ| := by
  obtain ⟨hz₁, hz₂⟩ := mem_prodCurve.mp hz
  let u : Plane := WithLp.toLp 2 ![F.arcParam z.fst, F.arcParam z.snd]
  have hu0 : u 0 = F.arcParam z.fst := rfl
  have hu1 : u 1 = F.arcParam z.snd := rfl
  have hpz : prodCurveParam F F u = z := by
    rw [prodCurveParam_apply, hu0, hu1, F.param_arcParam hz₁, F.param_arcParam hz₂]
    exact (WithLp.equiv 2 _).injective (Prod.ext rfl rfl)
  refine ⟨hu0 ▸ F.arcParam_mem_Ico z.fst, hu1 ▸ F.arcParam_mem_Ico z.snd, hpz, ?_, ?_⟩
  · change sumMap (prodCurveParam F F u) = sumMap z; rw [hpz]
  · rw [normDet_fderiv_paramSumMap, hu0, hu1, F.param_arcParam hz₁, F.param_arcParam hz₂]

private lemma not_sec2b_of_oscillatory {F : FermiCurve} {γ : Geometry.SupportConvexCurve}
    (hcd : ContDiff ℝ 3 γ.h) (hF : F = supportCurveToFermiCurve γ hcd) {η : ℝ → ℝ}
    (hh_top : ∀ u ∈ Ioo (1 / 20 : ℝ) (3 / 20), γ.h u = 1 + η u)
    (hpt_opp : ∀ v ∈ Ioo Real.pi (Real.pi + 1 / 2), γ.point v = Geometry.unitOuterNormal v)
    (hcos_core : ∀ n u, u ∈ Icc (pktStart n + pktLen n / 4) (pktStart n + 3 * pktLen n / 4) →
      η u = pktAmp n * Real.cos (pktFreq n * (u - pktStart n))) :
    ¬ ∃ K > 0, ∀ (ω₁ ω₂ : ℝ) (p : Plane) (A : Set Plane),
        0 < ω₁ → ω₁ < ω₂ / 2 → p ∈ F → MeasurableSet A →
        μHE[2] (sumMap ⁻¹' A ∩ separatedProdSet F ω₁ ω₂ p) ≤
          ENNReal.ofReal (K / ω₁) * volume A := by
  classical
  rintro ⟨K, hK_pos, hK⟩
  have hconv : F.IsStrictlyConvex := hF ▸ supportCurveToFermiCurve_isStrictlyConvex γ hcd
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * K)
  let ω₁ : ℝ := pktAmp n * pktFreq n / 2
  let ω₂ : ℝ := max 10 (Metric.diam (F : Set Plane) + 1)
  let p : Plane := γ.point 0
  let A : Set Plane := Metric.ball 0 (pktAmp n / 4)
  have hω₁_pos : 0 < ω₁ := div_pos (mul_pos (pktAmp_pos n) (pktFreq_pos n)) two_pos
  have hω₁_lt : ω₁ < ω₂ / 2 := by
    have h1 := pktAmp_mul_pktFreq_le_small n
    have h2 : (10 : ℝ) ≤ ω₂ := le_max_left _ _
    dsimp [ω₁]; linarith
  have hp_mem : p ∈ F := by
    rw [hF]; exact (mem_supportCurveToFermiCurve γ hcd).mpr (mem_range_self 0)
  have hbound := hK ω₁ ω₂ p A hω₁_pos hω₁_lt hp_mem isOpen_ball.measurableSet
  clear hK
  let M_A : Set ProdPlane := sumMap ⁻¹' A ∩ separatedProdSet F ω₁ ω₂ p
  have hMA_meas : MeasurableSet M_A :=
    (isOpen_ball.measurableSet.preimage contDiff_sumMap.continuous.measurable).inter
      (measurableSet_separatedProdSet hconv ω₁ ω₂ p)
  let box : Set Plane := {u : Plane | u 0 ∈ Ico 0 F.length ∧ u 1 ∈ Ico 0 F.length}
  have hbox_meas : MeasurableSet box :=
    (measurableSet_Ico.preimage
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable).inter
      (measurableSet_Ico.preimage
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable)
  let S : Set Plane := box ∩ prodCurveParam F F ⁻¹' M_A
  have hS_meas : MeasurableSet S :=
    hbox_meas.inter (hMA_meas.preimage (lipschitzWith_prodCurveParam F F).continuous.measurable)
  have hS_img : prodCurveParam F F '' S = M_A := by
    ext z; constructor
    · rintro ⟨u, ⟨_, huM⟩, rfl⟩; exact huM
    · intro hzM
      obtain ⟨hu0, hu1, hpz, _, _⟩ :=
        prodCurveParam_arcParam_pair (mem_separatedProdSet.mp hzM.2).1
      refine ⟨WithLp.toLp 2 ![F.arcParam z.fst, F.arcParam z.snd], ⟨⟨hu0, hu1⟩, ?_⟩, hpz⟩
      change prodCurveParam F F (WithLp.toLp 2 ![F.arcParam z.fst, F.arcParam z.snd]) ∈ M_A
      rwa [hpz]
  have hMA_vol : μHE[2] M_A = volume S := by
    rw [← hS_img]
    exact euclideanHausdorffMeasure_prodCurveParam_image hS_meas
      ((injOn_prodCurveParam F F).mono inter_subset_left)
  let S_n : Set Plane := {u ∈ S | (fderiv ℝ (paramSumMap F) u).normDet ≤ 4 * ω₁}
  have hnormDet_cont : Continuous (fun u : Plane ↦ (fderiv ℝ (paramSumMap F) u).normDet) := by
    have heq : (fun u : Plane ↦ (fderiv ℝ (paramSumMap F) u).normDet) =
        fun u ↦ |⟪rot90 (deriv F.param (u 0)), deriv F.param (u 1)⟫_ℝ| := funext fun u ↦ by
      rw [normDet_fderiv_paramSumMap, FermiCurve.inwardNormal_apply,
        F.unitTangent_param, F.unitTangent_param]
    rw [heq]
    have hd_cont : Continuous (deriv F.param) := F.contDiff_param.continuous_deriv le_rfl
    have hc0 : Continuous (fun u : Plane ↦ rot90 (deriv F.param (u 0))) := by
      have hc0' : Continuous (fun u : Plane ↦ rot90LI (deriv F.param (u 0))) :=
        rot90LI.continuous.comp (hd_cont.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)
      simpa only [rot90LI_apply] using hc0'
    have hc1 : Continuous (fun u : Plane ↦ deriv F.param (u 1)) :=
      hd_cont.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    exact (hc0.inner hc1).abs
  have hSn_meas : MeasurableSet S_n :=
    hS_meas.inter (isClosed_le hnormDet_cont continuous_const).measurableSet
  have harea := (lipschitzWith_paramSumMap F).lintegral_normDet_fderiv_eq_lintegral_encard
    hSn_meas.nullMeasurableSet
  rw [finrank_euclideanSpace_fin, EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at harea
  have hlhs_le : ∫⁻ u in S_n, ENNReal.ofReal (fderiv ℝ (paramSumMap F) u).normDet ≤
      ENNReal.ofReal (4 * ω₁) * μHE[2] M_A := by
    calc ∫⁻ u in S_n, ENNReal.ofReal (fderiv ℝ (paramSumMap F) u).normDet
        ≤ ∫⁻ _u in S_n, ENNReal.ofReal (4 * ω₁) :=
          setLIntegral_mono' hSn_meas fun u hu ↦ ENNReal.ofReal_le_ofReal hu.2
      _ = ENNReal.ofReal (4 * ω₁) * volume S_n := by rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (4 * ω₁) * volume S := by gcongr; exact fun _ hu ↦ hu.1
      _ = ENNReal.ofReal (4 * ω₁) * μHE[2] M_A := by rw [hMA_vol]
  have hrhs_ge : ((2 * (n + 1) : ℕ) : ℝ≥0∞) * volume A ≤
      ∫⁻ q, ((S_n ∩ paramSumMap F ⁻¹' {q}).encard : ℝ≥0∞) ∂volume := by
    have hpt_ge : ∀ q ∈ A,
        ((2 * (n + 1) : ℕ) : ℝ≥0∞) ≤ ((S_n ∩ paramSumMap F ⁻¹' {q}).encard : ℝ≥0∞) := by
      intro q hqA
      obtain ⟨root, hroot_inj, hroot_sep, hroot_sum, hroot_jac⟩ :=
        exists_packet_sum_roots hcd hF hh_top hpt_opp hcos_core n hp_mem
          (by simpa [A, dist_zero_right] using Metric.mem_ball.mp hqA)
      have hg_mem : ∀ k : Fin (2 * (n + 1)),
          WithLp.toLp 2 ![F.arcParam (root k).fst, F.arcParam (root k).snd] ∈
            S_n ∩ paramSumMap F ⁻¹' {q} := fun k ↦ by
        obtain ⟨hu0, hu1, hpz, hsum_u, hjac_u⟩ :=
          prodCurveParam_arcParam_pair (mem_separatedProdSet.mp (hroot_sep k)).1
        refine ⟨⟨⟨⟨hu0, hu1⟩, ?_⟩, ?_⟩, ?_⟩
        · change prodCurveParam F F _ ∈ M_A
          rw [hpz]
          refine ⟨?_, hroot_sep k⟩
          change sumMap (root k) ∈ A
          rwa [hroot_sum k]
        · rw [hjac_u]; exact hroot_jac k
        · change paramSumMap F _ = q
          rw [hsum_u, hroot_sum k]
      let g : Fin (2 * (n + 1)) → ↥(S_n ∩ paramSumMap F ⁻¹' {q}) := fun k ↦
        ⟨WithLp.toLp 2 ![F.arcParam (root k).fst, F.arcParam (root k).snd], hg_mem k⟩
      have hg_inj : Function.Injective g := fun k₁ k₂ h ↦ by
        have hu_eq : (g k₁).1 = (g k₂).1 := congrArg Subtype.val h
        have hp_eq := congrArg (prodCurveParam F F) hu_eq
        obtain ⟨_, _, hp1, _, _⟩ :=
          prodCurveParam_arcParam_pair (mem_separatedProdSet.mp (hroot_sep k₁)).1
        obtain ⟨_, _, hp2, _, _⟩ :=
          prodCurveParam_arcParam_pair (mem_separatedProdSet.mp (hroot_sep k₂)).1
        dsimp only [g] at hp_eq
        rw [hp1, hp2] at hp_eq
        exact hroot_inj hp_eq
      have henc : ((2 * (n + 1) : ℕ) : ENat) ≤ (S_n ∩ paramSumMap F ⁻¹' {q}).encard := by
        simpa using ENat.card_le_card_of_injective hg_inj
      exact_mod_cast henc
    calc ((2 * (n + 1) : ℕ) : ℝ≥0∞) * volume A
        = ∫⁻ _q in A, ((2 * (n + 1) : ℕ) : ℝ≥0∞) ∂volume := by rw [setLIntegral_const]
      _ ≤ ∫⁻ q in A, ((S_n ∩ paramSumMap F ⁻¹' {q}).encard : ℝ≥0∞) ∂volume :=
            setLIntegral_mono' isOpen_ball.measurableSet hpt_ge
      _ ≤ ∫⁻ q, ((S_n ∩ paramSumMap F ⁻¹' {q}).encard : ℝ≥0∞) ∂volume :=
            lintegral_mono' Measure.restrict_le_self le_rfl
  have hcomb : ((2 * (n + 1) : ℕ) : ℝ≥0∞) * volume A ≤
      ENNReal.ofReal (4 * K) * volume A := by
    calc ((2 * (n + 1) : ℕ) : ℝ≥0∞) * volume A
        ≤ ENNReal.ofReal (4 * ω₁) * μHE[2] M_A := (hrhs_ge.trans harea.symm.le).trans hlhs_le
      _ ≤ ENNReal.ofReal (4 * ω₁) * (ENNReal.ofReal (K / ω₁) * volume A) := by gcongr
      _ = (ENNReal.ofReal (4 * ω₁) * ENNReal.ofReal (K / ω₁)) * volume A := (mul_assoc _ _ _).symm
      _ = ENNReal.ofReal (4 * K) * volume A := by
          rw [← ENNReal.ofReal_mul (by positivity),
            show 4 * ω₁ * (K / ω₁) = 4 * K by field_simp [hω₁_pos.ne']]
  have hA_pos : volume A ≠ 0 :=
    (measure_ball_pos volume (0 : Plane) (div_pos (pktAmp_pos n) (by norm_num))).ne'
  have hA_lt_top : volume A ≠ ⊤ := measure_ball_lt_top.ne
  have hcancel : ENNReal.ofReal ((2 * (n + 1) : ℕ) : ℝ) ≤ ENNReal.ofReal (4 * K) := by
    rw [ENNReal.ofReal_natCast]
    exact (ENNReal.mul_le_mul_iff_left hA_pos hA_lt_top).mp hcomb
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcancel
  push_cast at hreal
  linarith

/-- **Case-2 disproof of Lemma `\label{sec2b}` on `C^∞` `D₃` quasi-symmetric Fermi curves
(`LMPrevised1.tex`, lines 439–451):** Lemma `\label{sec2b}` fails even when `F` is assumed `C^∞`,
strictly convex, and `IsQuasiSymmetric 2`. -/
theorem not_sec2b_quasiSymmetric :
    ¬ ∀ (F : FermiCurve), F.IsCr 2 → F.IsStrictlyConvex → F.IsQuasiSymmetric 2 →
      ∃ K > 0, ∀ (ω₁ ω₂ : ℝ) (p : Plane) (A : Set Plane),
        0 < ω₁ → ω₁ < ω₂ / 2 → p ∈ F → MeasurableSet A →
        μHE[2] (sumMap ⁻¹' A ∩ separatedProdSet F ω₁ ω₂ p) ≤
          ENNReal.ofReal (K / ω₁) * volume A := by
  intro H
  exact not_sec2b_of_oscillatory
    (by rw [funext oscSymSupportCurve_h]; exact contDiff_oscSymSupportFun (N := 3))
    oscillatorySymmetricCurve_def
    (fun _ hu ↦ oscSymSupportCurve_h_eq_one_add_symEta
      ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    (fun _ hv ↦ oscSymSupportCurve_point_eq_unitOuterNormal
      ⟨by linarith [hv.1], by linarith [hv.2]⟩)
    (fun _ _ ↦ symEta_eq_cos_on_core)
    (H oscillatorySymmetricCurve (oscillatorySymmetricCurve_isCr 2 (by norm_num))
      oscillatorySymmetricCurve_isStrictlyConvex
      (oscillatorySymmetricCurve_isQuasiSymmetric 2 (by norm_num)))

/-- **Case-2 disproof of Lemma `\label{sec2b}` on `C²` quasi-asymmetric Fermi curves
(`LMPrevised1.tex`, lines 439–451):** Lemma `\label{sec2b}` also fails when `F` is assumed `C²`,
strictly convex, and `IsQuasiAsymmetric 2`. -/
theorem not_sec2b_quasiAsymmetric :
    ¬ ∀ (F : FermiCurve), F.IsCr 2 → F.IsStrictlyConvex → F.IsQuasiAsymmetric 2 →
      ∃ K > 0, ∀ (ω₁ ω₂ : ℝ) (p : Plane) (A : Set Plane),
        0 < ω₁ → ω₁ < ω₂ / 2 → p ∈ F → MeasurableSet A →
        μHE[2] (sumMap ⁻¹' A ∩ separatedProdSet F ω₁ ω₂ p) ≤
          ENNReal.ofReal (K / ω₁) * volume A := by
  intro H
  exact not_sec2b_of_oscillatory
    (by rw [funext oscAsymSupportCurve_h]; exact contDiff_oscAsymSupportFun)
    oscillatoryAsymmetricCurve_def
    (fun _ ↦ oscAsymSupportCurve_h_eq_one_add_asymEta)
    (fun _ hv ↦ oscAsymSupportCurve_point_eq_unitOuterNormal
      ⟨hv.1, by linarith [hv.2, Real.pi_gt_three]⟩)
    (fun _ _ ↦ asymEta_eq_cos_on_core)
    (H oscillatoryAsymmetricCurve oscillatoryAsymmetricCurve_isCr_two
      oscillatoryAsymmetricCurve_isStrictlyConvex oscillatoryAsymmetricCurve_isQuasiAsymmetric)

/-- **Case-2 disproof of Lemma `\label{sec2b}` (`LMPrevised1.tex`, lines 439–451):** the claimed
uniform upper bound `μ(Φ⁻¹(A) ∩ \tilde{\mathcal{M}}) ≤ (K / ω₁) m(A)` is false. -/
theorem not_sec2b :
    ¬ ∀ (F : FermiCurve), F.IsCr 2 → F.IsStrictlyConvex →
      ∃ K > 0, ∀ (ω₁ ω₂ : ℝ) (p : Plane) (A : Set Plane),
        0 < ω₁ → ω₁ < ω₂ / 2 → p ∈ F → MeasurableSet A →
        μHE[2] (sumMap ⁻¹' A ∩ separatedProdSet F ω₁ ω₂ p) ≤
          ENNReal.ofReal (K / ω₁) * volume A := by
  intro H
  exact not_sec2b_quasiSymmetric fun F hcr hconv _ ↦ H F hcr hconv

end Papers.arxiv_2109_02135
