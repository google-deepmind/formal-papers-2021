module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhituo Wang, "On the sector counting
   lemma", arXiv:2109.02135 (v3), https://arxiv.org/abs/2109.02135, DOI:
   https://doi.org/10.1007/s11005-021-01463-5. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.MedialAxis
public import PaperLib.Geometry.Euclidean.PlanarCurve
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.MeasureTheory.Function.AreaFormula.Lipschitz

/-!
# Oriented Planar Fermi Curves, Antipodal Involution, Asymmetry, and Sectorizations

Formalization of Section 2.1 of Zhituo Wang, *"On the sector counting lemma"*
(`arXiv:2109.02135v3`), on canonical Euclidean, manifold, and geometric-measure-theory carriers
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_02135.FermiCurve`: oriented closed regular planar Fermi curves in
  `EuclideanSpace ℝ (Fin 2)` cut out locally by a regular dispersion relation and equipped with
  an injective periodic unit-speed parametrization.
* `Papers.arxiv_2109_02135.FermiCurve.unitTangent`,
  `Papers.arxiv_2109_02135.FermiCurve.inwardNormal`,
  `Papers.arxiv_2109_02135.FermiCurve.IsCr`,
  `Papers.arxiv_2109_02135.FermiCurve.IsStrictlyConvex`.
* `Papers.arxiv_2109_02135.FermiCurve.isEmbeddedSubmanifold`,
  `Papers.arxiv_2109_02135.FermiCurve.euclideanHausdorffMeasure_carrier`,
  `Papers.arxiv_2109_02135.FermiCurve.localGraph`,
  `Papers.arxiv_2109_02135.FermiCurve.exists_localGraph_spec`,
  `Papers.arxiv_2109_02135.FermiCurve.iteratedDeriv_two_localGraph_zero`.
* `Papers.arxiv_2109_02135.FermiCurve.IsAntipodal`,
  `Papers.arxiv_2109_02135.FermiCurve.existsUnique_antipodal`,
  `Papers.arxiv_2109_02135.FermiCurve.antipodal`,
  `Papers.arxiv_2109_02135.FermiCurve.IsStronglyAsymmetric`,
  `Papers.arxiv_2109_02135.FermiCurve.IsQuasiAsymmetric`,
  `Papers.arxiv_2109_02135.FermiCurve.isometryStabilizer`,
  `Papers.arxiv_2109_02135.FermiCurve.IsQuasiSymmetric`,
  `Papers.arxiv_2109_02135.FermiCurve.IsCentrallySymmetric`.
* `Papers.arxiv_2109_02135.momentumShell`, `Papers.arxiv_2109_02135.collarShell`,
  `Papers.arxiv_2109_02135.FermiCurve.IsCurveArc`,
  `Papers.arxiv_2109_02135.FermiCurve.shellSector`,
  `Papers.arxiv_2109_02135.FermiCurve.collarSector`,
  `Papers.arxiv_2109_02135.AreSectorNeighbors`,
  `Papers.arxiv_2109_02135.FermiCurve.IsSectorization`,
  `Papers.arxiv_2109_02135.FermiCurve.sectorization_ncard_le`.
* `Papers.arxiv_2109_02135.circleFermiCurve`: circular Fermi curve witness satisfying
  `IsCr r`, `IsStrictlyConvex`, and `IsCentrallySymmetric`.

## Source correspondence

* `LMPrevised1.tex`, Section 2.1 (lines 278–338):
  - Definition `\label{fs1}` & orientation/local graph (lines 281–285): `FermiCurve`, `IsCr`,
    `IsStrictlyConvex`, `unitTangent`, `inwardNormal`, `localGraph`, `exists_localGraph_spec`,
    `localGraph_zero`, `deriv_localGraph_zero`, `iteratedDeriv_two_localGraph_zero`.
  - Definition `\label{fs2}` & uniqueness remark (lines 286–290): `IsAntipodal`,
    `existsUnique_antipodal`, `antipodal`, `antipodal_involutive`.
  - Definition `\label{fs3}` (lines 291–302): `IsStronglyAsymmetric`, `IsQuasiAsymmetric`.
  - Definition `\label{fs4}` (lines 304–306): `isometryStabilizer`, `IsQuasiSymmetric`,
    `IsCentrallySymmetric`.
  - Shells, sectors, sectorizations & sector count bound (lines 319–337): `momentumShell`,
    `collarShell`, `disjoint_momentumShell_zeroSet`, `IsCurveArc`, `shellSector`, `collarSector`,
    `AreSectorNeighbors`, `IsSectorization`, `sectorization_ncard_le`.

-/

public section

namespace Papers.arxiv_2109_02135

open Filter Function MeasureTheory Measure Metric Module Set Topology Manifold EuclideanGeometry
open scoped Real InnerProductSpace EuclideanSpace ENNReal NNReal

/-- Two-dimensional Euclidean momentum plane `ℝ²`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-! ### Section 1: Oriented Planar Fermi Curves -/

/-- An oriented closed connected regular planar Fermi curve in `EuclideanSpace ℝ (Fin 2)`, cut out
as the zero set of a `C^1` dispersion relation on an open neighborhood with nonvanishing Fréchet
derivative along the curve and equipped with a periodic injective unit-speed parametrization. -/
structure FermiCurve where
  /-- Underlying point set of the Fermi curve in `ℝ²`. -/
  carrier : Set Plane
  /-- Dispersion relation cutting out the Fermi curve on `nbhd`. -/
  dispersion : Plane → ℝ
  /-- Open isolating neighborhood of `carrier` on which `dispersion` is regular. -/
  nbhd : Set Plane
  /-- Openness of `nbhd`. -/
  isOpen_nbhd : IsOpen nbhd
  /-- Inclusion of `carrier` in `nbhd`. -/
  carrier_subset_nbhd : carrier ⊆ nbhd
  /-- Zero-locus characterization of `carrier` inside `nbhd`. -/
  carrier_eq_zeroSet : carrier = nbhd ∩ {k | dispersion k = 0}
  /-- Baseline `C^1` regularity of `dispersion` on `nbhd`. -/
  contDiffOn_dispersion : ContDiffOn ℝ 1 dispersion nbhd
  /-- Nonvanishing Fréchet derivative of `dispersion` along `carrier`. -/
  regular_dispersion : ∀ k ∈ carrier, fderiv ℝ dispersion k ≠ 0
  /-- Total arc length of the Fermi curve. -/
  length : ℝ
  /-- Strict positivity of total arc length. -/
  length_pos : 0 < length
  /-- Oriented periodic unit-speed parametrization `ℝ → ℝ²` of `carrier`. -/
  param : ℝ → Plane
  /-- Baseline `C^1` regularity of `param`. -/
  contDiff_param : ContDiff ℝ 1 param
  /-- Periodicity of `param` with period `length`. -/
  periodic_param : Function.Periodic param length
  /-- Unit-speed normalization `‖param'(s)‖ = 1` for all `s : ℝ`. -/
  unit_speed : ∀ s : ℝ, ‖deriv param s‖ = 1
  /-- Injectivity of `param` on one fundamental half-open period `[0, length)`. -/
  injOn_Ico : Set.InjOn param (Set.Ico 0 length)
  /-- Surjectivity of `param` onto `carrier`. -/
  range_param : Set.range param = carrier

instance instCoeOutSetFermiCurve : CoeOut FermiCurve (Set Plane) := ⟨FermiCurve.carrier⟩

instance instMembershipFermiCurve : Membership Plane FermiCurve := ⟨fun F k ↦ k ∈ F.carrier⟩

namespace FermiCurve

@[grind =]
theorem mem_carrier {F : FermiCurve} {k : Plane} : k ∈ F.carrier ↔ k ∈ F := by rfl

@[simp, grind =]
theorem mem_coe {F : FermiCurve} {k : Plane} : k ∈ (F : Set Plane) ↔ k ∈ F := by rfl

theorem mem_nbhd_of_mem {F : FermiCurve} {k : Plane} (hk : k ∈ F) : k ∈ F.nbhd :=
  F.carrier_subset_nbhd hk

theorem dispersion_eq_zero_of_mem {F : FermiCurve} {k : Plane} (hk : k ∈ F) :
    F.dispersion k = 0 := by
  have hk' : k ∈ F.carrier := hk
  rw [F.carrier_eq_zeroSet] at hk'
  exact hk'.2

theorem mem_iff_mem_nbhd_and_dispersion_eq_zero {F : FermiCurve} {k : Plane} :
    k ∈ F ↔ k ∈ F.nbhd ∧ F.dispersion k = 0 := by
  change k ∈ F.carrier ↔ _
  rw [F.carrier_eq_zeroSet]; rfl

@[simp]
theorem param_mem (F : FermiCurve) (s : ℝ) : F.param s ∈ F := by
  change F.param s ∈ F.carrier
  rw [← F.range_param]; exact mem_range_self s

theorem differentiable_param (F : FermiCurve) : Differentiable ℝ F.param :=
  F.contDiff_param.differentiable one_ne_zero

theorem continuous_param (F : FermiCurve) : Continuous F.param :=
  F.contDiff_param.continuous

theorem deriv_param_ne_zero (F : FermiCurve) (s : ℝ) : deriv F.param s ≠ 0 := fun h ↦ by
  have h1 := F.unit_speed s; rw [h, norm_zero] at h1; norm_num at h1

theorem periodic_deriv_param (F : FermiCurve) : Function.Periodic (deriv F.param) F.length := by
  intro s
  have hfun : (fun t ↦ F.param (t + F.length)) = F.param := funext F.periodic_param
  calc
    deriv F.param (s + F.length) = deriv (fun t ↦ F.param (t + F.length)) s := by
      simpa using (deriv_comp_add_const F.param F.length s).symm
    _ = deriv F.param s := by rw [hfun]

private theorem fract_period_decomp (F : FermiCurve) (t : ℝ) :
    let u := Int.fract (t / F.length) * F.length
    u ∈ Ico 0 F.length ∧ t = u + ⌊t / F.length⌋ * F.length ∧ F.param t = F.param u := by
  dsimp only
  have hL : F.length ≠ 0 := F.length_pos.ne'
  have hu : Int.fract (t / F.length) * F.length ∈ Ico 0 F.length :=
    ⟨mul_nonneg (Int.fract_nonneg _) F.length_pos.le,
      by simpa using mul_lt_mul_of_pos_right (Int.fract_lt_one (t / F.length)) F.length_pos⟩
  have ht : t = Int.fract (t / F.length) * F.length + ⌊t / F.length⌋ * F.length := by
    have hdiv : (Int.fract (t / F.length) + ⌊t / F.length⌋) * F.length = t := by
      rw [Int.fract_add_floor, div_mul_cancel₀ _ hL]
    linarith
  refine ⟨hu, ht, ?_⟩
  conv_lhs => rw [ht]
  exact F.periodic_param.int_mul ⌊t / F.length⌋ _

theorem param_image_Ico (F : FermiCurve) : F.param '' Ico 0 F.length = (F : Set Plane) := by
  rw [← F.range_param]
  refine Subset.antisymm (image_subset_range _ _) ?_
  rintro _ ⟨t, rfl⟩
  obtain ⟨hu, _, hpt⟩ := F.fract_period_decomp t
  exact ⟨_, hu, hpt.symm⟩

theorem param_image_Icc (F : FermiCurve) : F.param '' Icc 0 F.length = (F : Set Plane) :=
  Subset.antisymm (by rw [← F.range_param]; exact image_subset_range _ _)
    (F.param_image_Ico ▸ image_mono Ico_subset_Icc_self)

theorem isCompact_carrier (F : FermiCurve) : IsCompact (F : Set Plane) :=
  F.param_image_Icc ▸ isCompact_Icc.image F.continuous_param

theorem isClosed_carrier (F : FermiCurve) : IsClosed (F : Set Plane) :=
  F.isCompact_carrier.isClosed

theorem measurableSet_carrier (F : FermiCurve) : MeasurableSet (F : Set Plane) :=
  F.isClosed_carrier.measurableSet

theorem isConnected_carrier (F : FermiCurve) : IsConnected (F : Set Plane) := by
  rw [← F.range_param, ← image_univ]
  exact isConnected_univ.image F.param F.continuous_param.continuousOn

theorem carrier_nonempty (F : FermiCurve) : (F : Set Plane).Nonempty :=
  ⟨F.param 0, F.param_mem 0⟩

/-- Two parameters map to the same point on `F` iff they differ by an integer multiple of
`F.length`. -/
theorem param_eq_iff (F : FermiCurve) {t₁ t₂ : ℝ} :
    F.param t₁ = F.param t₂ ↔ ∃ n : ℤ, t₁ - t₂ = n * F.length := by
  constructor
  · intro h
    obtain ⟨hu₁, ht₁, hp₁⟩ := F.fract_period_decomp t₁
    obtain ⟨hu₂, ht₂, hp₂⟩ := F.fract_period_decomp t₂
    have heq := F.injOn_Ico hu₁ hu₂ (hp₁.symm.trans (h.trans hp₂))
    refine ⟨⌊t₁ / F.length⌋ - ⌊t₂ / F.length⌋, ?_⟩
    push_cast; linarith
  · rintro ⟨n, hn⟩
    rw [show t₁ = t₂ + n * F.length by linarith]
    exact F.periodic_param.int_mul n t₂

theorem injOn_param_Ico_add (F : FermiCurve) (s₀ : ℝ) :
    Set.InjOn F.param (Ico s₀ (s₀ + F.length)) := by
  intro t₁ ht₁ t₂ ht₂ h
  obtain ⟨n, hn⟩ := F.param_eq_iff.mp h
  have h1 : (n : ℝ) * F.length < 1 * F.length := by linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
  have h2 : (-1 : ℝ) * F.length < (n : ℝ) * F.length := by linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
  have hn1 : n < (1 : ℤ) := by exact_mod_cast lt_of_mul_lt_mul_right h1 F.length_pos.le
  have hn2 : (-1 : ℤ) < n := by exact_mod_cast lt_of_mul_lt_mul_right h2 F.length_pos.le
  have hn0 : n = 0 := by omega
  rw [hn0, Int.cast_zero, zero_mul] at hn
  linarith

theorem injOn_param_Icc_of_lt (F : FermiCurve) (s₀ : ℝ) {l : ℝ} (hl : l < F.length) :
    Set.InjOn F.param (Icc s₀ (s₀ + l)) :=
  (F.injOn_param_Ico_add s₀).mono (Icc_subset_Ico_right (by linarith))

/-- Unique parameter in `Ico 0 F.length` representing `k ∈ F` (and `0` outside `F`). -/
noncomputable def arcParam (F : FermiCurve) (k : Plane) : ℝ := by
  classical
  exact if hk : k ∈ (F : Set Plane) then (F.param_image_Ico.symm ▸ hk).choose else 0

/-- Definitional equality for `FermiCurve.arcParam`. -/
theorem arcParam_def (F : FermiCurve) (k : Plane) :
    F.arcParam k = by
      classical
      exact if hk : k ∈ (F : Set Plane) then (F.param_image_Ico.symm ▸ hk).choose else 0 := by rfl

theorem arcParam_mem_Ico (F : FermiCurve) (k : Plane) : F.arcParam k ∈ Ico 0 F.length := by
  rw [arcParam_def]
  split_ifs with hk
  · exact (F.param_image_Ico.symm ▸ hk).choose_spec.1
  · exact ⟨le_rfl, F.length_pos⟩

@[simp]
theorem param_arcParam {F : FermiCurve} {k : Plane} (hk : k ∈ F) :
    F.param (F.arcParam k) = k := by
  have hk' : k ∈ (F : Set Plane) := hk
  rw [arcParam_def, dite_eq_left_of_eq_true (eq_true hk')]
  exact (F.param_image_Ico.symm ▸ hk').choose_spec.2

@[simp]
theorem arcParam_param_of_mem_Ico {F : FermiCurve} {s : ℝ} (hs : s ∈ Ico 0 F.length) :
    F.arcParam (F.param s) = s :=
  F.injOn_Ico (F.arcParam_mem_Ico _) hs (F.param_arcParam (F.param_mem s))

theorem injOn_arcParam (F : FermiCurve) : Set.InjOn F.arcParam (F : Set Plane) :=
  fun _ hk₁ _ hk₂ h ↦ by rw [← F.param_arcParam hk₁, ← F.param_arcParam hk₂, h]

/-- Unit tangent vector `\bt_{\bk}` to `F` at `k`. -/
noncomputable def unitTangent (F : FermiCurve) (k : Plane) : Plane :=
  deriv F.param (F.arcParam k)

/-- Unapplied definitional equality for `FermiCurve.unitTangent`. -/
theorem unitTangent_def (F : FermiCurve) :
    F.unitTangent = fun k ↦ deriv F.param (F.arcParam k) := by rfl

@[grind =]
theorem unitTangent_apply (F : FermiCurve) (k : Plane) :
    F.unitTangent k = deriv F.param (F.arcParam k) := by rfl

@[simp]
theorem norm_unitTangent (F : FermiCurve) (k : Plane) : ‖F.unitTangent k‖ = 1 :=
  F.unit_speed (F.arcParam k)

theorem unitTangent_ne_zero (F : FermiCurve) (k : Plane) : F.unitTangent k ≠ 0 :=
  F.deriv_param_ne_zero (F.arcParam k)

@[simp]
theorem unitTangent_param (F : FermiCurve) (s : ℝ) :
    F.unitTangent (F.param s) = deriv F.param s := by
  rw [unitTangent_apply]
  obtain ⟨n, hn⟩ := F.param_eq_iff.mp (F.param_arcParam (F.param_mem s))
  rw [show F.arcParam (F.param s) = s + n * F.length by linarith]
  exact F.periodic_deriv_param.int_mul n s

/-- Inward-pointing unit normal vector `\bn_{\bk} = rot90 (\bt_{\bk})` to `F` at `k`. -/
noncomputable def inwardNormal (F : FermiCurve) (k : Plane) : Plane :=
  rot90 (F.unitTangent k)

/-- Unapplied definitional equality for `FermiCurve.inwardNormal`. -/
theorem inwardNormal_def (F : FermiCurve) :
    F.inwardNormal = fun k ↦ rot90 (F.unitTangent k) := by rfl

@[grind =]
theorem inwardNormal_apply (F : FermiCurve) (k : Plane) :
    F.inwardNormal k = rot90 (F.unitTangent k) := by rfl

@[simp]
theorem norm_inwardNormal (F : FermiCurve) (k : Plane) : ‖F.inwardNormal k‖ = 1 := by
  rw [inwardNormal_apply, norm_rot90, F.norm_unitTangent]

@[simp]
theorem inwardNormal_param (F : FermiCurve) (s : ℝ) :
    F.inwardNormal (F.param s) = rot90 (deriv F.param s) := by
  rw [inwardNormal_apply, F.unitTangent_param]

@[simp]
theorem inner_unitTangent_inwardNormal (F : FermiCurve) (k : Plane) :
    ⟪F.unitTangent k, F.inwardNormal k⟫_ℝ = 0 :=
  inner_self_rot90 (F.unitTangent k)

@[simp]
theorem inner_inwardNormal_unitTangent (F : FermiCurve) (k : Plane) :
    ⟪F.inwardNormal k, F.unitTangent k⟫_ℝ = 0 := by
  rw [real_inner_comm, F.inner_unitTangent_inwardNormal]

@[simp]
theorem planarCross_unitTangent_inwardNormal (F : FermiCurve) (k : Plane) :
    planarCross (F.unitTangent k) (F.inwardNormal k) = 1 := by
  rw [inwardNormal_apply, planarCross_eq_inner_rot90, real_inner_self_eq_norm_sq, norm_rot90,
    F.norm_unitTangent, one_pow]

/-- Expansion of any vector in `ℝ²` along `(unitTangent k, inwardNormal k)`. -/
theorem orthonormal_expansion (F : FermiCurve) (k v : Plane) :
    v = ⟪v, F.unitTangent k⟫_ℝ • F.unitTangent k + ⟪v, F.inwardNormal k⟫_ℝ • F.inwardNormal k := by
  have ht : ‖F.unitTangent k‖ ^ 2 = 1 := by rw [F.norm_unitTangent, one_pow]
  have hsq : (F.unitTangent k 0) ^ 2 + (F.unitTangent k 1) ^ 2 = 1 := by
    simpa [EuclideanSpace.norm_eq, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))] using ht
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, inwardNormal_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Fin.sum_univ_two, Fin.isValue,
      dotProduct, rot90_apply_zero, rot90_apply_one]
    linear_combination -v 0 * hsq
  · simp only [Fin.mk_one, inwardNormal_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Fin.sum_univ_two, Fin.isValue,
      dotProduct, rot90_apply_zero, rot90_apply_one]
    linear_combination -v 1 * hsq

/-- `C^r` differentiability (`r ≥ 1`) of a Fermi curve in both dispersion and parametrization. -/
def IsCr (F : FermiCurve) (r : ℕ) : Prop :=
  1 ≤ r ∧ ContDiffOn ℝ r F.dispersion F.nbhd ∧ ContDiff ℝ r F.param

/-- Unapplied definitional equality for `FermiCurve.IsCr`. -/
theorem isCr_def (F : FermiCurve) :
    F.IsCr = fun r : ℕ ↦ 1 ≤ r ∧ ContDiffOn ℝ r F.dispersion F.nbhd ∧ ContDiff ℝ r F.param := by
  rfl

@[simp, grind =]
theorem isCr_iff {F : FermiCurve} {r : ℕ} :
    F.IsCr r ↔ 1 ≤ r ∧ ContDiffOn ℝ r F.dispersion F.nbhd ∧ ContDiff ℝ r F.param := by rfl

theorem isCr_one (F : FermiCurve) : F.IsCr 1 :=
  ⟨le_rfl, F.contDiffOn_dispersion, F.contDiff_param⟩

theorem IsCr.mono {F : FermiCurve} {r s : ℕ} (hr : F.IsCr r) (hs1 : 1 ≤ s) (hsr : s ≤ r) :
    F.IsCr s :=
  ⟨hs1, hr.2.1.of_le (by exact_mod_cast hsr), hr.2.2.of_le (by exact_mod_cast hsr)⟩

/-- Strict convexity of an inward-oriented `C^2` Fermi curve: `C^2` regularity, inward signed
curvature bounded away from zero, and strict inward supporting-halfplane positivity. -/
def IsStrictlyConvex (F : FermiCurve) : Prop :=
  F.IsCr 2 ∧
    (∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ s : ℝ, κ₀ ≤ planarSignedCurvature F.param s) ∧
    ∀ k₁ ∈ F, ∀ k₂ ∈ F, k₁ ≠ k₂ → 0 < ⟪k₂ - k₁, F.inwardNormal k₁⟫_ℝ

/-- Definitional equality for `FermiCurve.IsStrictlyConvex`. -/
theorem isStrictlyConvex_def (F : FermiCurve) :
    F.IsStrictlyConvex =
      (F.IsCr 2 ∧ (∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ s : ℝ, κ₀ ≤ planarSignedCurvature F.param s) ∧
        ∀ k₁ ∈ F, ∀ k₂ ∈ F, k₁ ≠ k₂ → 0 < ⟪k₂ - k₁, F.inwardNormal k₁⟫_ℝ) := by rfl

@[grind =]
theorem isStrictlyConvex_iff {F : FermiCurve} :
    F.IsStrictlyConvex ↔
      F.IsCr 2 ∧ (∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ s : ℝ, κ₀ ≤ planarSignedCurvature F.param s) ∧
        ∀ k₁ ∈ F, ∀ k₂ ∈ F, k₁ ≠ k₂ → 0 < ⟪k₂ - k₁, F.inwardNormal k₁⟫_ℝ := by rfl

theorem IsStrictlyConvex.isCr_two {F : FermiCurve} (h : F.IsStrictlyConvex) : F.IsCr 2 := h.1

/-- On a strictly convex Fermi curve, `unitTangent` is injective on `F`. -/
theorem IsStrictlyConvex.injOn_unitTangent {F : FermiCurve} (h : F.IsStrictlyConvex) :
    Set.InjOn F.unitTangent (F : Set Plane) := by
  intro k₁ hk₁ k₂ hk₂ ht
  by_contra hne
  have hne' : k₁ ≠ k₂ := hne
  have hn : F.inwardNormal k₁ = F.inwardNormal k₂ := by
    rw [inwardNormal_apply, inwardNormal_apply, ht]
  have h1 : 0 < ⟪k₂ - k₁, F.inwardNormal k₁⟫_ℝ := h.2.2 k₁ hk₁ k₂ hk₂ hne'
  have h2 : 0 < ⟪k₁ - k₂, F.inwardNormal k₂⟫_ℝ := h.2.2 k₂ hk₂ k₁ hk₁ hne'.symm
  rw [← hn, show k₁ - k₂ = -(k₂ - k₁) by abel, inner_neg_left] at h2
  linarith

/-! ### Section 2: Embedded Submanifold, Hausdorff Length, and Local Tangent-Normal Graph -/

/-- Every `C^r` Fermi curve (`r ≥ 1`) is a `1`-dimensional `C^r` embedded submanifold of `ℝ²`. -/
theorem isEmbeddedSubmanifold {F : FermiCurve} {r : ℕ} (hr : F.IsCr r) :
    IsEmbeddedSubmanifold 𝓘(ℝ, Plane) (r : WithTop ℕ∞) 1 (F : Set Plane) := by
  have hr1 : (1 : WithTop ℕ∞) ≤ (r : WithTop ℕ∞) := by exact_mod_cast hr.1
  have hr_ge : 1 ≤ r := hr.1
  have hr0 : (r : WithTop ℕ∞) ≠ 0 := by
    have : r ≠ 0 := by omega
    exact_mod_cast this
  have hdim : 1 ≤ Module.finrank ℝ Plane := by simp
  refine isEmbeddedSubmanifold_of_local_submersion hr1 hdim fun y hy ↦ ?_
  let g : Plane → (Fin (Module.finrank ℝ Plane - 1) → ℝ) := fun z _ ↦ F.dispersion z
  have hg_cd : ContDiffOn ℝ r g F.nbhd := contDiffOn_pi.mpr fun _ ↦ hr.2.1
  refine ⟨F.nbhd, g, F.isOpen_nbhd, F.mem_nbhd_of_mem hy, contMDiffOn_iff_contDiffOn.mpr hg_cd,
    ?_, ?_⟩
  · ext z
    simp only [mem_inter_iff, mem_coe, mem_iff_mem_nbhd_and_dispersion_eq_zero, mem_ofPred_eq, g]
    exact ⟨fun ⟨⟨hzU, hz0⟩, _⟩ ↦ ⟨hzU, funext fun _ ↦ hz0⟩,
      fun ⟨hzU, hgz⟩ ↦ ⟨⟨hzU, congr_fun hgz ⟨0, by simp⟩⟩, hzU⟩⟩
  · have hdisp_diff : DifferentiableAt ℝ F.dispersion y :=
      (hr.2.1.contDiffAt (F.isOpen_nbhd.mem_nhds (F.mem_nbhd_of_mem hy))).differentiableAt hr0
    let L : (Fin (Module.finrank ℝ Plane - 1) → ℝ) := fun _ ↦ 1
    have hg_fderiv : HasFDerivAt g ((fderiv ℝ F.dispersion y).smulRight L) y := by
      have hid : g = (fun t : ℝ ↦ t • L) ∘ F.dispersion := by ext z i; simp [g, L]
      rw [hid]
      exact (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) L).hasFDerivAt.comp y
        hdisp_diff.hasFDerivAt
    have hg_mfderiv : mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Fin (Module.finrank ℝ Plane - 1) → ℝ) g y =
        (fderiv ℝ F.dispersion y).smulRight L :=
      (hasMFDerivAt_iff_hasFDerivAt.mpr hg_fderiv).mfderiv
    rw [hg_mfderiv]
    intro w
    obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ F.dispersion y v ≠ 0 := by
      by_contra! hall
      exact F.regular_dispersion y hy (ContinuousLinearMap.ext hall)
    refine ⟨(w ⟨0, by simp⟩ / fderiv ℝ F.dispersion y v) • v, ?_⟩
    change ((fderiv ℝ F.dispersion y).smulRight L
      ((w ⟨0, by simp⟩ / fderiv ℝ F.dispersion y v) • v) :
        Fin (Module.finrank ℝ Plane - 1) → ℝ) = w
    ext i
    have hi : i.1 = 0 := by
      have hi_lt : i.1 < Module.finrank ℝ Plane - 1 := i.2
      have hrank : Module.finrank ℝ Plane = 2 := by simp
      omega
    obtain rfl : i = ⟨0, by simp⟩ := Fin.ext hi
    simp [L, div_mul_cancel₀ _ hv]

theorem isEmbeddedSubmanifold_one (F : FermiCurve) :
    IsEmbeddedSubmanifold 𝓘(ℝ, Plane) 1 1 (F : Set Plane) :=
  isEmbeddedSubmanifold F.isCr_one

/-- `F.param` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_param (F : FermiCurve) : LipschitzWith 1 F.param :=
  lipschitzWith_of_nnNorm_deriv_le F.differentiable_param fun s ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, F.unit_speed, NNReal.coe_one]

/-- On any measurable subset `s ⊆ ℝ` where `F.param` is injective, `μHE[1] (F.param '' s)` equals
`volume s`. -/
theorem euclideanHausdorffMeasure_param_image {F : FermiCurve} {s : Set ℝ}
    (hs : MeasurableSet s) (hinj : Set.InjOn F.param s) :
    μHE[1] (F.param '' s) = volume s := by
  have h1 : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  rw [← h1,
    ← F.lipschitzWith_param.lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image hs hinj]
  have hdet : ∀ x : ℝ, ENNReal.ofReal (fderiv ℝ F.param x).normDet = 1 := fun x ↦ by
    have hf : (fderiv ℝ F.param x) 1 = deriv F.param x := by
      simp
    rw [LinearMap.normDet_eq_norm_apply_one, ContinuousLinearMap.coe_coe, hf, F.unit_speed,
      ENNReal.ofReal_one]
  simp [hdet]

/-- The `1`-dimensional Euclidean Hausdorff measure of `F` equals `ENNReal.ofReal F.length`. -/
theorem euclideanHausdorffMeasure_carrier (F : FermiCurve) :
    μHE[1] (F : Set Plane) = ENNReal.ofReal F.length := by
  rw [← F.param_image_Ico,
    F.euclideanHausdorffMeasure_param_image measurableSet_Ico F.injOn_Ico, Real.volume_Ico,
    sub_zero]

/-- Signed tangential coordinate `u_k(τ) = ⟪param(arcParam k + τ) - param(arcParam k), t_k⟫`. -/
noncomputable def tangentCoord (F : FermiCurve) (k : Plane) (τ : ℝ) : ℝ :=
  ⟪F.param (F.arcParam k + τ) - F.param (F.arcParam k), F.unitTangent k⟫_ℝ

/-- Unapplied definitional equality for `FermiCurve.tangentCoord`. -/
theorem tangentCoord_def (F : FermiCurve) (k : Plane) :
    F.tangentCoord k =
      fun τ ↦ ⟪F.param (F.arcParam k + τ) - F.param (F.arcParam k), F.unitTangent k⟫_ℝ := by rfl

@[grind =]
theorem tangentCoord_apply (F : FermiCurve) (k : Plane) (τ : ℝ) :
    F.tangentCoord k τ =
      ⟪F.param (F.arcParam k + τ) - F.param (F.arcParam k), F.unitTangent k⟫_ℝ := by rfl

@[simp]
theorem tangentCoord_zero (F : FermiCurve) (k : Plane) : F.tangentCoord k 0 = 0 := by
  simp [tangentCoord_apply]

private theorem contDiff_tangentCoord_of_contDiff {F : FermiCurve} {n : WithTop ℕ∞}
    (hp : ContDiff ℝ n F.param) (k : Plane) : ContDiff ℝ n (F.tangentCoord k) := by
  rw [tangentCoord_def]
  exact (((hp.comp (contDiff_const.add contDiff_id)).sub contDiff_const).inner ℝ contDiff_const)

private theorem hasDerivAt_param_shift (F : FermiCurve) (s₀ τ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ F.param (s₀ + x)) (deriv F.param (s₀ + τ)) τ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ s₀ + x) 1 τ := by simpa using (hasDerivAt_id τ).const_add s₀
  simpa [Function.comp_def] using (F.differentiable_param (s₀ + τ)).hasDerivAt.scomp τ h1

private theorem hasDerivAt_tangentCoord (F : FermiCurve) (k : Plane) (τ : ℝ) :
    HasDerivAt (F.tangentCoord k) ⟪deriv F.param (F.arcParam k + τ), F.unitTangent k⟫_ℝ τ := by
  rw [tangentCoord_def]
  have h := ((F.hasDerivAt_param_shift (F.arcParam k) τ).sub_const
    (F.param (F.arcParam k))).inner ℝ (hasDerivAt_const τ (F.unitTangent k))
  simpa using h

theorem hasDerivAt_tangentCoord_zero (F : FermiCurve) (k : Plane) :
    HasDerivAt (F.tangentCoord k) 1 0 := by
  have h := F.hasDerivAt_tangentCoord k 0
  rwa [add_zero, ← unitTangent_apply, real_inner_self_eq_norm_sq, F.norm_unitTangent, one_pow] at h

private theorem hasFDerivAt_tangentCoord_zero (F : FermiCurve) (k : Plane) :
    HasFDerivAt (F.tangentCoord k) (ContinuousLinearEquiv.refl ℝ ℝ : ℝ →L[ℝ] ℝ) 0 := by
  convert (F.hasDerivAt_tangentCoord_zero k).hasFDerivAt using 1
  exact ContinuousLinearMap.ext fun x ↦ by simp

theorem hasStrictDerivAt_tangentCoord_zero (F : FermiCurve) (k : Plane) :
    HasStrictDerivAt (F.tangentCoord k) 1 0 := by
  have hcd : ContDiffAt ℝ 1 (F.tangentCoord k) 0 :=
    (contDiff_tangentCoord_of_contDiff F.contDiff_param k).contDiffAt
  simpa using (hcd.hasStrictFDerivAt (F.hasFDerivAt_tangentCoord_zero k)
    one_ne_zero).hasStrictDerivAt

/-- Local inverse `x ↦ τ(x)` of `F.tangentCoord k` near `0`. -/
noncomputable def localParamInv (F : FermiCurve) (k : Plane) : ℝ → ℝ :=
  HasStrictDerivAt.localInverse (F.tangentCoord k) 1 0
    (F.hasStrictDerivAt_tangentCoord_zero k) one_ne_zero

/-- Definitional equality for `FermiCurve.localParamInv`. -/
theorem localParamInv_def (F : FermiCurve) (k : Plane) :
    F.localParamInv k =
      HasStrictDerivAt.localInverse (F.tangentCoord k) 1 0
        (F.hasStrictDerivAt_tangentCoord_zero k) one_ne_zero := by rfl

@[simp]
theorem localParamInv_zero (F : FermiCurve) (k : Plane) : F.localParamInv k 0 = 0 := by
  have h0 : F.tangentCoord k 0 = 0 := F.tangentCoord_zero k
  rw [localParamInv_def, HasStrictDerivAt.localInverse]
  have h := HasStrictFDerivAt.localInverse_apply_image
    (HasStrictDerivAt.hasStrictFDerivAt_equiv (F.hasStrictDerivAt_tangentCoord_zero k)
      one_ne_zero)
  rwa [h0] at h

theorem eventually_localParamInv_tangentCoord (F : FermiCurve) (k : Plane) :
    ∀ᶠ τ in 𝓝 0, F.localParamInv k (F.tangentCoord k τ) = τ := by
  rw [localParamInv_def]
  exact HasStrictDerivAt.eventually_left_inverse
    (F.hasStrictDerivAt_tangentCoord_zero k) one_ne_zero

theorem eventually_tangentCoord_localParamInv (F : FermiCurve) (k : Plane) :
    ∀ᶠ x in 𝓝 0, F.tangentCoord k (F.localParamInv k x) = x := by
  have h := HasStrictDerivAt.eventually_right_inverse
    (F.hasStrictDerivAt_tangentCoord_zero k) one_ne_zero
  rwa [F.tangentCoord_zero k, ← localParamInv_def] at h

theorem hasStrictDerivAt_localParamInv_zero (F : FermiCurve) (k : Plane) :
    HasStrictDerivAt (F.localParamInv k) 1 0 := by
  have h := HasStrictDerivAt.to_localInverse (F.hasStrictDerivAt_tangentCoord_zero k) one_ne_zero
  rwa [F.tangentCoord_zero k, inv_one, ← localParamInv_def] at h

theorem contDiffAt_localParamInv_zero {F : FermiCurve} {r : ℕ} (hr : F.IsCr r) (k : Plane) :
    ContDiffAt ℝ r (F.localParamInv k) 0 := by
  have hr_ge : 1 ≤ r := hr.1
  have hr_ne : r ≠ 0 := by omega
  have hr0 : (r : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hr_ne
  have hcd : ContDiffAt ℝ r (F.tangentCoord k) 0 :=
    (contDiff_tangentCoord_of_contDiff hr.2.2 k).contDiffAt
  have hinv_cd : ContDiffAt ℝ r (hcd.localInverse (F.hasFDerivAt_tangentCoord_zero k) hr0)
      (F.tangentCoord k 0) :=
    hcd.to_localInverse (F.hasFDerivAt_tangentCoord_zero k) hr0
  rw [F.tangentCoord_zero k] at hinv_cd
  have heq : F.localParamInv k =ᶠ[𝓝 0]
      hcd.localInverse (F.hasFDerivAt_tangentCoord_zero k) hr0 := by
    have huniq :=
      (hcd.hasStrictFDerivAt (F.hasFDerivAt_tangentCoord_zero k) hr0).localInverse_unique
        (F.eventually_localParamInv_tangentCoord k)
    rw [F.tangentCoord_zero k] at huniq
    exact huniq
  exact hinv_cd.congr_of_eventuallyEq heq

/-- Local tangent-normal graph `\phi_{\bk}(x)` expressing `F` near `k` in `(t_k, n_k)`. -/
noncomputable def localGraph (F : FermiCurve) (k : Plane) (x : ℝ) : ℝ :=
  ⟪F.param (F.arcParam k + F.localParamInv k x) - F.param (F.arcParam k), F.inwardNormal k⟫_ℝ

/-- Unapplied definitional equality for `FermiCurve.localGraph`. -/
theorem localGraph_def (F : FermiCurve) (k : Plane) :
    F.localGraph k = fun x ↦
      ⟪F.param (F.arcParam k + F.localParamInv k x) - F.param (F.arcParam k),
        F.inwardNormal k⟫_ℝ := by rfl

@[grind =]
theorem localGraph_apply (F : FermiCurve) (k : Plane) (x : ℝ) :
    F.localGraph k x =
      ⟪F.param (F.arcParam k + F.localParamInv k x) - F.param (F.arcParam k),
        F.inwardNormal k⟫_ℝ := by rfl

@[simp]
theorem localGraph_zero (F : FermiCurve) (k : Plane) : F.localGraph k 0 = 0 := by
  simp [localGraph_apply]

theorem contDiffAt_localGraph_zero {F : FermiCurve} {r : ℕ} (hr : F.IsCr r) (k : Plane) :
    ContDiffAt ℝ r (F.localGraph k) 0 := by
  rw [localGraph_def]
  have hτ : ContDiffAt ℝ r (fun x : ℝ ↦ F.arcParam k + F.localParamInv k x) 0 :=
    contDiffAt_const.add (contDiffAt_localParamInv_zero hr k)
  exact (((hr.2.2.contDiffAt.comp 0 hτ).sub contDiffAt_const).inner ℝ contDiffAt_const)

/-- Local graph parametrization property: for `C^r` (`r ≥ 1`) and `k ∈ F`, on some symmetric
interval `(-a, a)` around `0`, `localGraph k` and `localParamInv k` are `C^r` and
`x ↦ k + x • unitTangent k + localGraph k x • inwardNormal k` traces `F` via `F.param`. -/
theorem exists_localGraph_spec {F : FermiCurve} {r : ℕ} (hr : F.IsCr r) {k : Plane} (hk : k ∈ F) :
    ∃ a : ℝ, 0 < a ∧
      ContDiffOn ℝ r (F.localGraph k) (Ioo (-a) a) ∧
      ContDiffOn ℝ r (F.localParamInv k) (Ioo (-a) a) ∧
      ∀ x ∈ Ioo (-a) a,
        k + x • F.unitTangent k + F.localGraph k x • F.inwardNormal k =
          F.param (F.arcParam k + F.localParamInv k x) ∧
        k + x • F.unitTangent k + F.localGraph k x • F.inwardNormal k ∈ F := by
  have h1 := (contDiffAt_localGraph_zero hr k).eventually (by simp)
  have h2 := (contDiffAt_localParamInv_zero hr k).eventually (by simp)
  have h3 := F.eventually_tangentCoord_localParamInv k
  obtain ⟨a, ha_pos, ha⟩ := Metric.eventually_nhds_iff.mp (h1.and (h2.and h3))
  have hmem : ∀ x ∈ Ioo (-a) a, dist x 0 < a := fun x hx ↦ by
    rw [Real.dist_eq, sub_zero, abs_lt]; exact hx
  refine ⟨a, ha_pos, fun x hx ↦ (ha (hmem x hx)).1.contDiffWithinAt,
    fun x hx ↦ (ha (hmem x hx)).2.1.contDiffWithinAt, fun x hx ↦ ?_⟩
  have hux : F.tangentCoord k (F.localParamInv k x) = x := (ha (hmem x hx)).2.2
  let w := F.param (F.arcParam k + F.localParamInv k x) - F.param (F.arcParam k)
  have hw : w = x • F.unitTangent k + F.localGraph k x • F.inwardNormal k := by
    have hexp := F.orthonormal_expansion k w
    rwa [show ⟪w, F.unitTangent k⟫_ℝ = x from hux,
      show ⟪w, F.inwardNormal k⟫_ℝ = F.localGraph k x from rfl] at hexp
  have heq : k + x • F.unitTangent k + F.localGraph k x • F.inwardNormal k =
      F.param (F.arcParam k + F.localParamInv k x) :=
    calc
      k + x • F.unitTangent k + F.localGraph k x • F.inwardNormal k
          = F.param (F.arcParam k) + (x • F.unitTangent k +
              F.localGraph k x • F.inwardNormal k) := by
            rw [F.param_arcParam hk, add_assoc]
      _ = F.param (F.arcParam k) + w := by rw [hw]
      _ = F.param (F.arcParam k + F.localParamInv k x) := add_sub_cancel _ _
  exact ⟨heq, heq ▸ F.param_mem _⟩

private theorem eventuallyEq_localGraph_comp_tangentCoord (F : FermiCurve) (k : Plane) :
    (F.localGraph k ∘ F.tangentCoord k) =ᶠ[𝓝 0]
      fun τ ↦ ⟪F.param (F.arcParam k + τ) - F.param (F.arcParam k), F.inwardNormal k⟫_ℝ := by
  filter_upwards [F.eventually_localParamInv_tangentCoord k] with τ hτ
  change F.localGraph k (F.tangentCoord k τ) = _
  rw [localGraph_apply, hτ]

@[simp]
theorem deriv_localGraph_zero (F : FermiCurve) (k : Plane) :
    deriv (F.localGraph k) 0 = 0 := by
  have hφ_diff : DifferentiableAt ℝ (F.localGraph k) 0 :=
    (contDiffAt_localGraph_zero F.isCr_one k).differentiableAt one_ne_zero
  have hφ_at : HasDerivAt (F.localGraph k) (deriv (F.localGraph k) 0) (F.tangentCoord k 0) := by
    rw [F.tangentCoord_zero k]; exact hφ_diff.hasDerivAt
  have hcomp : HasDerivAt (F.localGraph k ∘ F.tangentCoord k)
      (deriv (F.localGraph k) 0 * 1) 0 := hφ_at.comp 0 (F.hasDerivAt_tangentCoord_zero k)
  have hrhs : HasDerivAt
      (fun τ ↦ ⟪F.param (F.arcParam k + τ) - F.param (F.arcParam k), F.inwardNormal k⟫_ℝ) 0 0 := by
    have h := ((F.hasDerivAt_param_shift (F.arcParam k) 0).sub_const
      (F.param (F.arcParam k))).inner ℝ (hasDerivAt_const (0 : ℝ) (F.inwardNormal k))
    simpa [add_zero, ← unitTangent_apply, F.inner_unitTangent_inwardNormal k] using h
  have heq := (hcomp.congr_of_eventuallyEq
    (F.eventuallyEq_localGraph_comp_tangentCoord k).symm).unique hrhs
  linarith

/-- For a `C^2` Fermi curve, `φ_k''(0)` equals the inward planar signed curvature of `F` at `k`. -/
theorem iteratedDeriv_two_localGraph_zero {F : FermiCurve} (hr : F.IsCr 2) (k : Plane) :
    iteratedDeriv 2 (F.localGraph k) 0 = planarSignedCurvature F.param (F.arcParam k) := by
  let φ := F.localGraph k
  let u := F.tangentCoord k
  let v := fun τ : ℝ ↦ ⟪F.param (F.arcParam k + τ) - F.param (F.arcParam k), F.inwardNormal k⟫_ℝ
  have hφ2 : ContDiffAt ℝ 2 φ 0 := contDiffAt_localGraph_zero hr k
  have hu2 : ContDiff ℝ 2 u := contDiff_tangentCoord_of_contDiff hr.2.2 k
  have hφ_ev : ∀ᶠ x in 𝓝 0, DifferentiableAt ℝ φ x := by
    filter_upwards [hφ2.eventually (by simp)] with x hx
    exact hx.differentiableAt (by positivity)
  have hφu_ev : ∀ᶠ τ in 𝓝 0, DifferentiableAt ℝ φ (u τ) :=
    hu2.continuous.continuousAt.eventually (by rwa [show u 0 = 0 from F.tangentCoord_zero k])
  have hd_eq : (fun τ ↦ deriv φ (u τ) * deriv u τ) =ᶠ[𝓝 0]
      (fun τ ↦ ⟪deriv F.param (F.arcParam k + τ), F.inwardNormal k⟫_ℝ) := by
    filter_upwards [(F.eventuallyEq_localGraph_comp_tangentCoord k).deriv, hφu_ev] with τ hτ hφu
    have h1 : deriv (φ ∘ u) τ = deriv φ (u τ) * deriv u τ :=
      deriv_comp τ hφu (hu2.differentiable (by positivity) τ)
    have hv' : HasDerivAt v ⟪deriv F.param (F.arcParam k + τ), F.inwardNormal k⟫_ℝ τ := by
      have h := ((F.hasDerivAt_param_shift (F.arcParam k) τ).sub_const
        (F.param (F.arcParam k))).inner ℝ (hasDerivAt_const τ (F.inwardNormal k))
      simpa [v] using h
    rw [← h1, hτ, hv'.deriv]
  have hd_lhs : HasDerivAt (fun τ ↦ deriv φ (u τ) * deriv u τ) (deriv (deriv φ) 0) 0 := by
    have hdφ_at : HasDerivAt (deriv φ) (deriv (deriv φ) 0) (u 0) := by
      rw [show u 0 = 0 from F.tangentCoord_zero k]
      exact hφ2.differentiableAt_deriv_two.hasDerivAt
    have h_inner : HasDerivAt (fun τ ↦ deriv φ (u τ)) (deriv (deriv φ) 0 * 1) 0 :=
      hdφ_at.comp 0 (F.hasDerivAt_tangentCoord_zero k)
    have hdu_at : HasDerivAt (deriv u) (deriv (deriv u) 0) 0 :=
      hu2.contDiffAt.differentiableAt_deriv_two.hasDerivAt
    convert h_inner.mul hdu_at using 1
    have hu'0 : deriv u 0 = 1 := (F.hasDerivAt_tangentCoord_zero k).deriv
    have hφ'0 : deriv φ (u 0) = 0 := by
      rw [show u 0 = 0 from F.tangentCoord_zero k]; exact F.deriv_localGraph_zero k
    rw [hu'0, hφ'0]; ring
  have hd_rhs : HasDerivAt (fun τ ↦ ⟪deriv F.param (F.arcParam k + τ), F.inwardNormal k⟫_ℝ)
      ⟪deriv (deriv F.param) (F.arcParam k), F.inwardNormal k⟫_ℝ 0 := by
    have hp'_at : HasDerivAt (deriv F.param) (deriv (deriv F.param) (F.arcParam k + 0))
        (F.arcParam k + 0) :=
      hr.2.2.contDiffAt.differentiableAt_deriv_two.hasDerivAt
    have ha : HasDerivAt (fun x : ℝ ↦ F.arcParam k + x) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (F.arcParam k)
    have hb : HasDerivAt (fun τ ↦ deriv F.param (F.arcParam k + τ))
        (deriv (deriv F.param) (F.arcParam k)) 0 := by
      simpa [Function.comp_def] using hp'_at.scomp 0 ha
    simpa using hb.inner ℝ (hasDerivAt_const (0 : ℝ) (F.inwardNormal k))
  have h2_eq : deriv (deriv φ) 0 = ⟪deriv (deriv F.param) (F.arcParam k), F.inwardNormal k⟫_ℝ :=
    (hd_lhs.congr_of_eventuallyEq hd_eq.symm).unique hd_rhs
  have hcurv : planarSignedCurvature F.param (F.arcParam k) =
      ⟪deriv (deriv F.param) (F.arcParam k), F.inwardNormal k⟫_ℝ := by
    rw [planarSignedCurvature_eq_inner_planarUnitNormal (F.deriv_param_ne_zero _), F.unit_speed,
      one_pow, div_one, planarUnitNormal_def,
      planarUnitTangent_of_norm_deriv_eq_one (F.unit_speed _), ← unitTangent_apply,
      ← inwardNormal_apply, real_inner_comm]
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact h2_eq.trans hcurv.symm

/-! ### Section 3: Antipodal Points, Asymmetry, and Dihedral Quasi-Symmetry -/

/-- `k' ∈ F` (`k' ≠ k`) is antipodal to `k ∈ F` if `unitTangent k'` is parallel or anti-parallel
to `unitTangent k`. -/
def IsAntipodal (F : FermiCurve) (k k' : Plane) : Prop :=
  k ∈ F ∧ k' ∈ F ∧ k' ≠ k ∧ ∃ c : ℝ, c ≠ 0 ∧ F.unitTangent k' = c • F.unitTangent k

/-- Definitional equality for `FermiCurve.IsAntipodal`. -/
theorem isAntipodal_def (F : FermiCurve) (k k' : Plane) :
    F.IsAntipodal k k' =
      (k ∈ F ∧ k' ∈ F ∧ k' ≠ k ∧ ∃ c : ℝ, c ≠ 0 ∧ F.unitTangent k' = c • F.unitTangent k) := by
  rfl

@[simp, grind =]
theorem isAntipodal_iff {F : FermiCurve} {k k' : Plane} :
    F.IsAntipodal k k' ↔
      k ∈ F ∧ k' ∈ F ∧ k' ≠ k ∧ ∃ c : ℝ, c ≠ 0 ∧ F.unitTangent k' = c • F.unitTangent k := by
  rfl

theorem IsAntipodal.symm {F : FermiCurve} {k k' : Plane} (h : F.IsAntipodal k k') :
    F.IsAntipodal k' k := by
  obtain ⟨hk, hk', hne, c, hc, ht⟩ := h
  exact ⟨hk', hk, hne.symm, c⁻¹, inv_ne_zero hc, by rw [ht, inv_smul_smul₀ hc]⟩

/-- On a strictly convex Fermi curve, any antipodal point has anti-parallel unit tangent. -/
theorem IsAntipodal.unitTangent_eq_neg {F : FermiCurve} (hconv : F.IsStrictlyConvex)
    {k k' : Plane} (ha : F.IsAntipodal k k') : F.unitTangent k' = -F.unitTangent k := by
  obtain ⟨hk, hk', hne, c, _, ht⟩ := ha
  have hnorm : |c| = 1 := by
    have h1 := congr_arg norm ht
    rw [F.norm_unitTangent, norm_smul, Real.norm_eq_abs, F.norm_unitTangent, mul_one] at h1
    exact h1.symm
  rcases abs_eq (zero_le_one' ℝ) |>.mp hnorm with rfl | rfl
  · rw [one_smul] at ht
    exact absurd (hconv.injOn_unitTangent hk' hk ht) hne
  · simpa using ht

theorem IsAntipodal.inwardNormal_eq_neg {F : FermiCurve} (hconv : F.IsStrictlyConvex)
    {k k' : Plane} (ha : F.IsAntipodal k k') : F.inwardNormal k' = -F.inwardNormal k := by
  rw [inwardNormal_apply, ha.unitTangent_eq_neg hconv, rot90_neg, ← inwardNormal_apply]

/-- Every point on a strictly convex Fermi curve has a unique antipodal point. -/
theorem existsUnique_antipodal {F : FermiCurve} (hconv : F.IsStrictlyConvex)
    {k : Plane} (hk : k ∈ F) : ∃! k', F.IsAntipodal k k' := by
  let h : ℝ → ℝ := fun s ↦ ⟪F.param s - k, F.inwardNormal k⟫_ℝ
  have hh_cont : Continuous h := (F.continuous_param.sub continuous_const).inner continuous_const
  obtain ⟨s₁, _, hs₁_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr F.length_pos.le) hh_cont.continuousOn
  have hs₁_all : ∀ s : ℝ, h s ≤ h s₁ := fun s ↦ by
    obtain ⟨hu, _, hpu⟩ := F.fract_period_decomp s
    calc h s = h _ := by simp [h, hpu]
      _ ≤ h s₁ := hs₁_max (Ico_subset_Icc_self hu)
  have hex_other : ∃ q ∈ F, q ≠ k := by
    have hneq_p : F.param 0 ≠ F.param (F.length / 2) := fun heq ↦ by
      have := F.injOn_Ico ⟨le_rfl, F.length_pos⟩
        ⟨by linarith [F.length_pos], by linarith [F.length_pos]⟩ heq
      linarith [F.length_pos]
    by_cases hp0 : F.param 0 = k
    · exact ⟨F.param (F.length / 2), F.param_mem _, fun hc ↦ hneq_p (hp0.trans hc.symm)⟩
    · exact ⟨F.param 0, F.param_mem 0, hp0⟩
  obtain ⟨q, hqF, hqk⟩ := hex_other
  have hpos_s₁ : 0 < h s₁ := calc
    0 < ⟪q - k, F.inwardNormal k⟫_ℝ := hconv.2.2 k hk q hqF hqk.symm
    _ = h (F.arcParam q) := by simp [h, F.param_arcParam hqF]
    _ ≤ h s₁ := hs₁_all (F.arcParam q)
  let k' := F.param s₁
  have hk'F : k' ∈ F := F.param_mem s₁
  have hk'ne : k' ≠ k := fun heq ↦ by
    have h0 : h s₁ = 0 := by simp [h, k', heq]
    linarith
  have hderiv0 : deriv h s₁ = 0 := IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall hs₁_all)
  have hh_deriv : HasDerivAt h ⟪deriv F.param s₁, F.inwardNormal k⟫_ℝ s₁ := by
    simpa [h] using ((F.differentiable_param s₁).hasDerivAt.sub_const k).inner ℝ
      (hasDerivAt_const s₁ (F.inwardNormal k))
  have horth : ⟪F.unitTangent k', F.inwardNormal k⟫_ℝ = 0 := by
    dsimp [k']; rw [F.unitTangent_param]; exact hh_deriv.deriv.symm.trans hderiv0
  have hspan : F.unitTangent k' = ⟪F.unitTangent k', F.unitTangent k⟫_ℝ • F.unitTangent k := by
    have hexp := F.orthonormal_expansion k (F.unitTangent k')
    rwa [horth, zero_smul, add_zero] at hexp
  have hc_ne : ⟪F.unitTangent k', F.unitTangent k⟫_ℝ ≠ 0 := fun hc0 ↦ by
    rw [hc0, zero_smul] at hspan; exact F.unitTangent_ne_zero k' hspan
  have hanti : F.IsAntipodal k k' := ⟨hk, hk'F, hk'ne, _, hc_ne, hspan⟩
  refine ⟨k', hanti, fun k'' hk'' ↦ ?_⟩
  exact hconv.injOn_unitTangent hk''.2.1 hk'F
    ((hk''.unitTangent_eq_neg hconv).trans (hanti.unitTangent_eq_neg hconv).symm)

/-- Total antipodal map `a : ℝ² → ℝ²`, sending `k` to its unique antipodal point on `F` when one
exists uniquely and to `k` otherwise. -/
noncomputable def antipodal (F : FermiCurve) (k : Plane) : Plane := by
  classical
  exact if h : ∃! k', F.IsAntipodal k k' then h.choose else k

/-- Definitional equality for `FermiCurve.antipodal`. -/
theorem antipodal_def (F : FermiCurve) (k : Plane) :
    F.antipodal k = by
      classical
      exact if h : ∃! k', F.IsAntipodal k k' then h.choose else k := by rfl

theorem isAntipodal_antipodal {F : FermiCurve} (hconv : F.IsStrictlyConvex)
    {k : Plane} (hk : k ∈ F) : F.IsAntipodal k (F.antipodal k) := by
  have hex := existsUnique_antipodal hconv hk
  rw [antipodal_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec.1

theorem eq_antipodal_of_isAntipodal {F : FermiCurve} (hconv : F.IsStrictlyConvex)
    {k k' : Plane} (ha : F.IsAntipodal k k') : k' = F.antipodal k := by
  have hex := existsUnique_antipodal hconv ha.1
  rw [antipodal_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec.2 k' ha

@[simp]
theorem antipodal_mem {F : FermiCurve} (hconv : F.IsStrictlyConvex) {k : Plane} (hk : k ∈ F) :
    F.antipodal k ∈ F :=
  (isAntipodal_antipodal hconv hk).2.1

theorem antipodal_ne_self {F : FermiCurve} (hconv : F.IsStrictlyConvex) {k : Plane} (hk : k ∈ F) :
    F.antipodal k ≠ k :=
  (isAntipodal_antipodal hconv hk).2.2.1

@[simp]
theorem unitTangent_antipodal {F : FermiCurve} (hconv : F.IsStrictlyConvex)
    {k : Plane} (hk : k ∈ F) : F.unitTangent (F.antipodal k) = -F.unitTangent k :=
  (isAntipodal_antipodal hconv hk).unitTangent_eq_neg hconv

@[simp]
theorem inwardNormal_antipodal {F : FermiCurve} (hconv : F.IsStrictlyConvex)
    {k : Plane} (hk : k ∈ F) : F.inwardNormal (F.antipodal k) = -F.inwardNormal k :=
  (isAntipodal_antipodal hconv hk).inwardNormal_eq_neg hconv

/-- The antipodal map of a strictly convex Fermi curve is a global involution. -/
theorem antipodal_involutive {F : FermiCurve} (hconv : F.IsStrictlyConvex) :
    Function.Involutive F.antipodal := by
  intro k
  by_cases hk : k ∈ F
  · exact (eq_antipodal_of_isAntipodal hconv (isAntipodal_antipodal hconv hk).symm).symm
  · have hno : ¬∃! k', F.IsAntipodal k k' := fun ⟨_, hk', _⟩ ↦ hk hk'.1
    have h1 : F.antipodal k = k := by rw [antipodal_def, dite_eq_right_of_eq_false (eq_false hno)]
    rw [h1, h1]

@[simp]
theorem antipodal_antipodal {F : FermiCurve} (hconv : F.IsStrictlyConvex) (k : Plane) :
    F.antipodal (F.antipodal k) = k :=
  antipodal_involutive hconv k

/-- `C^r` strong asymmetry: there exists `n₀ ≤ r` such that every `k ∈ F` admits an antipodal point
`k'` whose local graph differs in some derivative of order `p ≤ n₀` at `0`. -/
def IsStronglyAsymmetric (F : FermiCurve) (r : ℕ) : Prop :=
  F.IsCr r ∧ ∃ n₀ ≤ r, ∀ k ∈ F, ∃ k', F.IsAntipodal k k' ∧
    ∃ p ≤ n₀, iteratedDeriv p (F.localGraph k) 0 ≠ iteratedDeriv p (F.localGraph k') 0

/-- Definitional equality for `FermiCurve.IsStronglyAsymmetric`. -/
theorem isStronglyAsymmetric_def (F : FermiCurve) (r : ℕ) :
    F.IsStronglyAsymmetric r =
      (F.IsCr r ∧ ∃ n₀ ≤ r, ∀ k ∈ F, ∃ k', F.IsAntipodal k k' ∧
        ∃ p ≤ n₀, iteratedDeriv p (F.localGraph k) 0 ≠ iteratedDeriv p (F.localGraph k') 0) := by
  rfl

@[simp, grind =]
theorem isStronglyAsymmetric_iff {F : FermiCurve} {r : ℕ} :
    F.IsStronglyAsymmetric r ↔
      F.IsCr r ∧ ∃ n₀ ≤ r, ∀ k ∈ F, ∃ k', F.IsAntipodal k k' ∧
        ∃ p ≤ n₀, iteratedDeriv p (F.localGraph k) 0 ≠ iteratedDeriv p (F.localGraph k') 0 := by
  rfl

/-- `C^r` quasi-asymmetry: `C^r` strong asymmetry holds at `μHE[1]`-almost every point of `F`. -/
def IsQuasiAsymmetric (F : FermiCurve) (r : ℕ) : Prop :=
  F.IsCr r ∧ ∃ n₀ ≤ r, μHE[1] {k ∈ (F : Set Plane) |
    ¬∃ k', F.IsAntipodal k k' ∧
      ∃ p ≤ n₀, iteratedDeriv p (F.localGraph k) 0 ≠ iteratedDeriv p (F.localGraph k') 0} = 0

/-- Definitional equality for `FermiCurve.IsQuasiAsymmetric`. -/
theorem isQuasiAsymmetric_def (F : FermiCurve) (r : ℕ) :
    F.IsQuasiAsymmetric r =
      (F.IsCr r ∧ ∃ n₀ ≤ r, μHE[1] {k ∈ (F : Set Plane) |
        ¬∃ k', F.IsAntipodal k k' ∧
          ∃ p ≤ n₀, iteratedDeriv p (F.localGraph k) 0 ≠ iteratedDeriv p (F.localGraph k') 0} =
        0) := by rfl

@[simp, grind =]
theorem isQuasiAsymmetric_iff {F : FermiCurve} {r : ℕ} :
    F.IsQuasiAsymmetric r ↔
      F.IsCr r ∧ ∃ n₀ ≤ r, μHE[1] {k ∈ (F : Set Plane) |
        ¬∃ k', F.IsAntipodal k k' ∧
          ∃ p ≤ n₀, iteratedDeriv p (F.localGraph k) 0 ≠ iteratedDeriv p (F.localGraph k') 0} =
        0 := by rfl

theorem IsStronglyAsymmetric.isQuasiAsymmetric {F : FermiCurve} {r : ℕ}
    (h : F.IsStronglyAsymmetric r) : F.IsQuasiAsymmetric r := by
  obtain ⟨hcr, n₀, hn₀, hall⟩ := h
  refine ⟨hcr, n₀, hn₀, ?_⟩
  have hempty : {k ∈ (F : Set Plane) |
      ¬∃ k', F.IsAntipodal k k' ∧
        ∃ p ≤ n₀, iteratedDeriv p (F.localGraph k) 0 ≠ iteratedDeriv p (F.localGraph k') 0} =
      ∅ := by
    ext k
    simp only [mem_ofPred_eq, mem_coe, mem_empty_iff_false, iff_false, not_and, not_not]
    exact hall k
  rw [hempty, measure_empty]

/-- Subgroup of ambient Euclidean isometries mapping `F` onto itself. -/
def isometryStabilizer (F : FermiCurve) : Subgroup (Plane ≃ᵢ Plane) where
  carrier := {g | g '' (F : Set Plane) = (F : Set Plane)}
  mul_mem' {g₁ g₂} hg₁ hg₂ := by
    change ⇑(g₁ * g₂) '' _ = _
    rw [IsometryEquiv.coe_mul, image_comp, hg₂, hg₁]
  one_mem' := by simp [IsometryEquiv.coe_one]
  inv_mem' {g} hg := by
    change ⇑g⁻¹ '' (F : Set Plane) = (F : Set Plane)
    ext x
    refine ⟨?_, fun hx ↦ ⟨g x, hg ▸ mem_image_of_mem g hx, g.inv_apply_self x⟩⟩
    rintro ⟨y, hy, rfl⟩
    rw [← hg] at hy
    rcases hy with ⟨z, hz, rfl⟩
    rwa [g.inv_apply_self]

@[simp, grind =]
theorem mem_isometryStabilizer_iff {F : FermiCurve} {g : Plane ≃ᵢ Plane} :
    g ∈ F.isometryStabilizer ↔ g '' (F : Set Plane) = (F : Set Plane) := by rfl

/-- `C^r` quasi-symmetry: `C^r` regularity, strict convexity, and isometry stabilizer isomorphic to
`DihedralGroup (2 * n + 1)` with `n ≥ 1`. -/
def IsQuasiSymmetric (F : FermiCurve) (r : ℕ) : Prop :=
  F.IsCr r ∧ F.IsStrictlyConvex ∧
    ∃ n : ℕ, 1 ≤ n ∧ Nonempty (F.isometryStabilizer ≃* DihedralGroup (2 * n + 1))

/-- Definitional equality for `FermiCurve.IsQuasiSymmetric`. -/
theorem isQuasiSymmetric_def (F : FermiCurve) (r : ℕ) :
    F.IsQuasiSymmetric r =
      (F.IsCr r ∧ F.IsStrictlyConvex ∧
        ∃ n : ℕ, 1 ≤ n ∧ Nonempty (F.isometryStabilizer ≃* DihedralGroup (2 * n + 1))) := by rfl

@[simp, grind =]
theorem isQuasiSymmetric_iff {F : FermiCurve} {r : ℕ} :
    F.IsQuasiSymmetric r ↔
      F.IsCr r ∧ F.IsStrictlyConvex ∧
        ∃ n : ℕ, 1 ≤ n ∧ Nonempty (F.isometryStabilizer ≃* DihedralGroup (2 * n + 1)) := by rfl

/-- Central inversion symmetry `k ↦ c - k` leaving `F` invariant. -/
def IsCentrallySymmetric (F : FermiCurve) : Prop :=
  ∃ c : Plane, ∀ k ∈ F, c - k ∈ F

/-- Definitional equality for `FermiCurve.IsCentrallySymmetric`. -/
theorem isCentrallySymmetric_def (F : FermiCurve) :
    F.IsCentrallySymmetric = (∃ c : Plane, ∀ k ∈ F, c - k ∈ F) := by rfl

@[simp, grind =]
theorem isCentrallySymmetric_iff {F : FermiCurve} :
    F.IsCentrallySymmetric ↔ ∃ c : Plane, ∀ k ∈ F, c - k ∈ F := by rfl

end FermiCurve

/-! ### Section 4: Shells, Sectors, Sectorizations, and Sector Count Bound -/

/-- Dyadic-type `j`-th momentum shell `S^j = {k | M^{-j} ≤ |Ω k - μ| ≤ M^{-j+1}}`. -/
def momentumShell (Ω : Plane → ℝ) (μ M : ℝ) (j : ℕ) : Set Plane :=
  {k | M ^ (-(j : ℤ)) ≤ |Ω k - μ| ∧ |Ω k - μ| ≤ M ^ (-(j : ℤ) + 1)}

/-- Definitional equality for `momentumShell`. -/
theorem momentumShell_def (Ω : Plane → ℝ) (μ M : ℝ) (j : ℕ) :
    momentumShell Ω μ M j =
      {k | M ^ (-(j : ℤ)) ≤ |Ω k - μ| ∧ |Ω k - μ| ≤ M ^ (-(j : ℤ) + 1)} := by rfl

@[simp, grind =]
theorem mem_momentumShell {Ω : Plane → ℝ} {μ M : ℝ} {j : ℕ} {k : Plane} :
    k ∈ momentumShell Ω μ M j ↔
      M ^ (-(j : ℤ)) ≤ |Ω k - μ| ∧ |Ω k - μ| ≤ M ^ (-(j : ℤ) + 1) := by rfl

/-- Closed collar shell `{k | |Ω k - μ| ≤ M^{-j+1}}` containing the zero locus `Ω k = μ`. -/
def collarShell (Ω : Plane → ℝ) (μ M : ℝ) (j : ℕ) : Set Plane :=
  {k | |Ω k - μ| ≤ M ^ (-(j : ℤ) + 1)}

/-- Definitional equality for `collarShell`. -/
theorem collarShell_def (Ω : Plane → ℝ) (μ M : ℝ) (j : ℕ) :
    collarShell Ω μ M j = {k | |Ω k - μ| ≤ M ^ (-(j : ℤ) + 1)} := by rfl

@[simp, grind =]
theorem mem_collarShell {Ω : Plane → ℝ} {μ M : ℝ} {j : ℕ} {k : Plane} :
    k ∈ collarShell Ω μ M j ↔ |Ω k - μ| ≤ M ^ (-(j : ℤ) + 1) := by rfl

theorem momentumShell_subset_collarShell (Ω : Plane → ℝ) (μ M : ℝ) (j : ℕ) :
    momentumShell Ω μ M j ⊆ collarShell Ω μ M j := fun _ hk ↦ hk.2

/-- For `0 < M`, `momentumShell Ω μ M j` is disjoint from `{k | Ω k - μ = 0}`. -/
theorem disjoint_momentumShell_zeroSet (Ω : Plane → ℝ) (μ : ℝ) {M : ℝ} (hM : 0 < M) (j : ℕ) :
    momentumShell Ω μ M j ∩ {k | Ω k - μ = 0} = ∅ := by
  ext k
  simp only [mem_inter_iff, mem_momentumShell, mem_ofPred_eq, mem_empty_iff_false, iff_false,
    not_and]
  intro hk h0
  have hpos : 0 < M ^ (-(j : ℤ)) := zpow_pos hM _
  rw [h0, abs_zero] at hk
  linarith [hk.1]

/-- Two distinct sectors are neighbors if their intersection is nonempty. -/
def AreSectorNeighbors (s s' : Set Plane) : Prop :=
  s ≠ s' ∧ (s ∩ s').Nonempty

/-- Definitional equality for `AreSectorNeighbors`. -/
theorem areSectorNeighbors_def (s s' : Set Plane) :
    AreSectorNeighbors s s' = (s ≠ s' ∧ (s ∩ s').Nonempty) := by rfl

@[simp, grind =]
theorem areSectorNeighbors_iff {s s' : Set Plane} :
    AreSectorNeighbors s s' ↔ s ≠ s' ∧ (s ∩ s').Nonempty := by rfl

theorem AreSectorNeighbors.symm {s s' : Set Plane} (h : AreSectorNeighbors s s') :
    AreSectorNeighbors s' s :=
  ⟨h.1.symm, inter_comm s s' ▸ h.2⟩

namespace FermiCurve

/-- A subset `I ⊆ ℝ²` is a curve arc of length `l` (`0 < l < F.length`) on `F` if
`I = F.param '' Icc s₀ (s₀ + l)` for some `s₀ : ℝ`. -/
def IsCurveArc (F : FermiCurve) (I : Set Plane) (l : ℝ) : Prop :=
  0 < l ∧ l < F.length ∧ ∃ s₀ : ℝ, I = F.param '' Icc s₀ (s₀ + l)

/-- Definitional equality for `FermiCurve.IsCurveArc`. -/
theorem isCurveArc_def (F : FermiCurve) (I : Set Plane) (l : ℝ) :
    F.IsCurveArc I l = (0 < l ∧ l < F.length ∧ ∃ s₀ : ℝ, I = F.param '' Icc s₀ (s₀ + l)) := by rfl

@[simp, grind =]
theorem isCurveArc_iff {F : FermiCurve} {I : Set Plane} {l : ℝ} :
    F.IsCurveArc I l ↔ 0 < l ∧ l < F.length ∧ ∃ s₀ : ℝ, I = F.param '' Icc s₀ (s₀ + l) := by rfl

theorem IsCurveArc.subset_carrier {F : FermiCurve} {I : Set Plane} {l : ℝ}
    (hI : F.IsCurveArc I l) : I ⊆ (F : Set Plane) := by
  obtain ⟨_, _, s₀, rfl⟩ := hI
  rintro _ ⟨s, _, rfl⟩; exact F.param_mem s

theorem IsCurveArc.isCompact {F : FermiCurve} {I : Set Plane} {l : ℝ} (hI : F.IsCurveArc I l) :
    IsCompact I := by
  obtain ⟨_, _, s₀, rfl⟩ := hI; exact isCompact_Icc.image F.continuous_param

theorem IsCurveArc.measurableSet {F : FermiCurve} {I : Set Plane} {l : ℝ} (hI : F.IsCurveArc I l) :
    MeasurableSet I := hI.isCompact.isClosed.measurableSet

/-- Every curve arc of length `l` on `F` has `1`-dimensional Euclidean Hausdorff measure `l`. -/
theorem IsCurveArc.euclideanHausdorffMeasure_eq {F : FermiCurve} {I : Set Plane} {l : ℝ}
    (hI : F.IsCurveArc I l) : μHE[1] I = ENNReal.ofReal l := by
  obtain ⟨_, hl_lt, s₀, rfl⟩ := hI
  rw [F.euclideanHausdorffMeasure_param_image measurableSet_Icc (F.injOn_param_Icc_of_lt s₀ hl_lt),
    Real.volume_Icc, add_sub_cancel_left]

/-- Momentum-shell sector `{k ∈ momentumShell Ω μ M j | nearestPointProj F k ∈ I}`. -/
def shellSector (F : FermiCurve) (Ω : Plane → ℝ) (μ M : ℝ) (j : ℕ) (I : Set Plane) : Set Plane :=
  {k ∈ momentumShell Ω μ M j | nearestPointProj (F : Set Plane) k ∈ I}

/-- Definitional equality for `FermiCurve.shellSector`. -/
theorem shellSector_def (F : FermiCurve) (Ω : Plane → ℝ) (μ M : ℝ) (j : ℕ) (I : Set Plane) :
    F.shellSector Ω μ M j I =
      {k ∈ momentumShell Ω μ M j | nearestPointProj (F : Set Plane) k ∈ I} := by rfl

@[simp, grind =]
theorem mem_shellSector {F : FermiCurve} {Ω : Plane → ℝ} {μ M : ℝ} {j : ℕ}
    {I : Set Plane} {k : Plane} :
    k ∈ F.shellSector Ω μ M j I ↔
      k ∈ momentumShell Ω μ M j ∧ nearestPointProj (F : Set Plane) k ∈ I := by rfl

/-- Collar-shell sector `{k ∈ collarShell Ω μ M j | nearestPointProj F k ∈ I}`. -/
def collarSector (F : FermiCurve) (Ω : Plane → ℝ) (μ M : ℝ) (j : ℕ) (I : Set Plane) : Set Plane :=
  {k ∈ collarShell Ω μ M j | nearestPointProj (F : Set Plane) k ∈ I}

/-- Definitional equality for `FermiCurve.collarSector`. -/
theorem collarSector_def (F : FermiCurve) (Ω : Plane → ℝ) (μ M : ℝ) (j : ℕ) (I : Set Plane) :
    F.collarSector Ω μ M j I =
      {k ∈ collarShell Ω μ M j | nearestPointProj (F : Set Plane) k ∈ I} := by rfl

@[simp, grind =]
theorem mem_collarSector {F : FermiCurve} {Ω : Plane → ℝ} {μ M : ℝ} {j : ℕ}
    {I : Set Plane} {k : Plane} :
    k ∈ F.collarSector Ω μ M j I ↔
      k ∈ collarShell Ω μ M j ∧ nearestPointProj (F : Set Plane) k ∈ I := by rfl

theorem collarSector_inter_carrier {F : FermiCurve} {M : ℝ} (hM : 0 < M) (j : ℕ)
    {I : Set Plane} (hI : I ⊆ (F : Set Plane)) :
    F.collarSector F.dispersion 0 M j I ∩ (F : Set Plane) = I := by
  ext k
  simp only [mem_inter_iff, mem_collarSector, mem_collarShell, sub_zero, mem_coe]
  refine ⟨fun ⟨⟨_, hproj⟩, hkF⟩ ↦ nearestPointProj_of_mem hkF ▸ hproj, fun hkI ↦ ?_⟩
  have hkF : k ∈ F := hI hkI
  exact ⟨⟨by rw [F.dispersion_eq_zero_of_mem hkF, abs_zero]; exact (zpow_pos hM _).le,
    by rwa [nearestPointProj_of_mem hkF]⟩, hkF⟩

/-- A sectorization of length `l` around `F` is a family `S` of sectors covering `F` such that
each sector meets `F` in a curve arc of length `l`, each sector has exactly two neighbors in `S`,
and each neighboring pair overlaps on `F` in `1`-dimensional Hausdorff length `[l / 16, l / 8]`. -/
def IsSectorization (F : FermiCurve) (l : ℝ) (S : Set (Set Plane)) : Prop :=
  0 < l ∧ (F : Set Plane) ⊆ ⋃₀ S ∧
    (∀ s ∈ S, F.IsCurveArc (s ∩ (F : Set Plane)) l) ∧
    (∀ s ∈ S, {s' ∈ S | AreSectorNeighbors s s'}.Finite ∧
      {s' ∈ S | AreSectorNeighbors s s'}.ncard = 2) ∧
    ∀ s ∈ S, ∀ s' ∈ S, AreSectorNeighbors s s' →
      ENNReal.ofReal (l / 16) ≤ μHE[1] (s ∩ s' ∩ (F : Set Plane)) ∧
        μHE[1] (s ∩ s' ∩ (F : Set Plane)) ≤ ENNReal.ofReal (l / 8)

/-- Definitional equality for `FermiCurve.IsSectorization`. -/
theorem isSectorization_def (F : FermiCurve) (l : ℝ) (S : Set (Set Plane)) :
    F.IsSectorization l S =
      (0 < l ∧ (F : Set Plane) ⊆ ⋃₀ S ∧
        (∀ s ∈ S, F.IsCurveArc (s ∩ (F : Set Plane)) l) ∧
        (∀ s ∈ S, {s' ∈ S | AreSectorNeighbors s s'}.Finite ∧
          {s' ∈ S | AreSectorNeighbors s s'}.ncard = 2) ∧
        ∀ s ∈ S, ∀ s' ∈ S, AreSectorNeighbors s s' →
          ENNReal.ofReal (l / 16) ≤ μHE[1] (s ∩ s' ∩ (F : Set Plane)) ∧
            μHE[1] (s ∩ s' ∩ (F : Set Plane)) ≤ ENNReal.ofReal (l / 8)) := by rfl

@[simp, grind =]
theorem isSectorization_iff {F : FermiCurve} {l : ℝ} {S : Set (Set Plane)} :
    F.IsSectorization l S ↔
      0 < l ∧ (F : Set Plane) ⊆ ⋃₀ S ∧
        (∀ s ∈ S, F.IsCurveArc (s ∩ (F : Set Plane)) l) ∧
        (∀ s ∈ S, {s' ∈ S | AreSectorNeighbors s s'}.Finite ∧
          {s' ∈ S | AreSectorNeighbors s s'}.ncard = 2) ∧
        ∀ s ∈ S, ∀ s' ∈ S, AreSectorNeighbors s s' →
          ENNReal.ofReal (l / 16) ≤ μHE[1] (s ∩ s' ∩ (F : Set Plane)) ∧
            μHE[1] (s ∩ s' ∩ (F : Set Plane)) ≤ ENNReal.ofReal (l / 8) := by rfl

private theorem sectorization_finset_card_le {F : FermiCurve} {l : ℝ} {S : Set (Set Plane)}
    (hS : F.IsSectorization l S) {B : Finset (Set Plane)} (hB : (B : Set (Set Plane)) ⊆ S) :
    (B.card : ℝ) ≤ 2 * F.length / l := by
  classical
  obtain ⟨hl, _, harc, hnb, hov⟩ := hS
  let Fset := (F : Set Plane)
  let nbrs : Set Plane → Set (Set Plane) := fun s ↦ {s' ∈ S | AreSectorNeighbors s s'}
  let core : Set Plane → Set Plane := fun s ↦ (s ∩ Fset) \ ⋃ s' ∈ nbrs s, (s ∩ s' ∩ Fset)
  have hcore_meas : ∀ s ∈ S, MeasurableSet (core s) := fun s hs ↦
    (harc s hs).measurableSet.diff <| (hnb s hs).1.measurableSet_biUnion fun s' hs' ↦ by
      rw [show s ∩ s' ∩ Fset = (s ∩ Fset) ∩ (s' ∩ Fset) by ext x; simp [and_assoc, and_left_comm]]
      exact (harc s hs).measurableSet.inter (harc s' hs'.1).measurableSet
  have hcore_disj : Set.PairwiseDisjoint (B : Set (Set Plane)) core := by
    intro s₁ hs₁ s₂ hs₂ hne
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    exact hx₁.2 (mem_biUnion ⟨hB hs₂, hne, ⟨x, hx₁.1.1, hx₂.1.1⟩⟩ ⟨⟨hx₁.1.1, hx₂.1.1⟩, hx₁.1.2⟩)
  have hcore_lb : ∀ s ∈ S, ENNReal.ofReal (l / 2) ≤ μHE[1] (core s) := by
    intro s hs
    let Nfin := (hnb s hs).1.toFinset
    have hNcard : Nfin.card = 2 := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]; exact (hnb s hs).2
    have hU_le : μHE[1] (⋃ s' ∈ nbrs s, (s ∩ s' ∩ Fset)) ≤ ENNReal.ofReal (l / 4) := by
      have heqU : (⋃ s' ∈ nbrs s, (s ∩ s' ∩ Fset)) = ⋃ s' ∈ Nfin, (s ∩ s' ∩ Fset) := by
        ext x; simp [Nfin, nbrs]
      rw [heqU]
      calc
        μHE[1] (⋃ s' ∈ Nfin, (s ∩ s' ∩ Fset))
          ≤ ∑ s' ∈ Nfin, μHE[1] (s ∩ s' ∩ Fset) := measure_biUnion_finset_le Nfin _
        _ ≤ ∑ _s' ∈ Nfin, ENNReal.ofReal (l / 8) := Finset.sum_le_sum fun s' hs' ↦ by
            have hs'N : s' ∈ nbrs s := (Set.Finite.mem_toFinset _).mp hs'
            exact (hov s hs s' hs'N.1 hs'N.2).2
        _ = ENNReal.ofReal (l / 4) := by
            rw [Finset.sum_const, hNcard, nsmul_eq_mul, Nat.cast_ofNat, ← ENNReal.ofReal_ofNat,
              ← ENNReal.ofReal_mul (by positivity)]
            ring_nf
    have hsplit : ENNReal.ofReal (l / 2) + ENNReal.ofReal (l / 4) ≤
        μHE[1] (core s) + ENNReal.ofReal (l / 4) := calc
      ENNReal.ofReal (l / 2) + ENNReal.ofReal (l / 4) = ENNReal.ofReal (3 * l / 4) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
      _ ≤ ENNReal.ofReal l := ENNReal.ofReal_le_ofReal (by linarith)
      _ = μHE[1] (s ∩ Fset) := (harc s hs).euclideanHausdorffMeasure_eq.symm
      _ ≤ μHE[1] (core s ∪ ⋃ s' ∈ nbrs s, (s ∩ s' ∩ Fset)) :=
        measure_mono (Set.subset_sdiff_union _ _)
      _ ≤ μHE[1] (core s) + μHE[1] (⋃ s' ∈ nbrs s, (s ∩ s' ∩ Fset)) := measure_union_le _ _
      _ ≤ μHE[1] (core s) + ENNReal.ofReal (l / 4) := by gcongr
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hsplit
  have hsum_le : ENNReal.ofReal ((B.card : ℝ) * (l / 2)) ≤ ENNReal.ofReal F.length := calc
    ENNReal.ofReal ((B.card : ℝ) * (l / 2)) = ∑ _s ∈ B, ENNReal.ofReal (l / 2) := by
      rw [Finset.sum_const, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        nsmul_eq_mul]
    _ ≤ ∑ s ∈ B, μHE[1] (core s) := Finset.sum_le_sum fun s hs ↦ hcore_lb s (hB hs)
    _ = μHE[1] (⋃ s ∈ B, core s) :=
      (measure_biUnion_finset hcore_disj fun s hs ↦ hcore_meas s (hB hs)).symm
    _ ≤ μHE[1] Fset := measure_mono fun x hx ↦ by
      rcases mem_iUnion₂.mp hx with ⟨s, _, hxs⟩; exact hxs.1.2
    _ = ENNReal.ofReal F.length := F.euclideanHausdorffMeasure_carrier
  have hreal := (ENNReal.ofReal_le_ofReal_iff F.length_pos.le).mp hsum_le
  rw [le_div_iff₀ hl]; linarith

/-- Every sectorization around a Fermi curve is finite. -/
theorem IsSectorization.finite {F : FermiCurve} {l : ℝ} {S : Set (Set Plane)}
    (hS : F.IsSectorization l S) : S.Finite := by
  by_contra hinf
  have hinf' : S.Infinite := hinf
  obtain ⟨B, hB_sub, hB_card⟩ := hinf'.exists_subset_card_eq (⌊2 * F.length / l⌋₊ + 1)
  have hle := sectorization_finset_card_le hS hB_sub
  rw [hB_card] at hle
  have hgt : 2 * F.length / l < ((⌊2 * F.length / l⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast; exact Nat.lt_floor_add_one _
  linarith

/-- Any sectorization of length `l` around `F` has at most `2 * F.length / l` sectors. -/
theorem sectorization_ncard_le {F : FermiCurve} {l : ℝ} {S : Set (Set Plane)}
    (hS : F.IsSectorization l S) : (S.ncard : ℝ) ≤ 2 * F.length / l := by
  have hfin := hS.finite
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact sectorization_finset_card_le hS (by simp)

end FermiCurve

/-! ### Section 5: Circular Fermi Curve Instantiation -/

private theorem circleVec_eq_planarRot (R θ : ℝ) :
    WithLp.toLp 2 ![R * Real.cos θ, R * Real.sin θ] = planarRot θ (WithLp.toLp 2 ![R, 0]) := by
  ext i; fin_cases i <;> simp [Fin.zero_eta, Fin.mk_one, mul_comm]

private theorem contDiff_circleParam (c : Plane) (R : ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun s : ℝ ↦ c + WithLp.toLp 2 ![R * Real.cos (s / R), R * Real.sin (s / R)]) := by
  have heq : (fun s : ℝ ↦ c + WithLp.toLp 2 ![R * Real.cos (s / R), R * Real.sin (s / R)]) =
      fun s ↦ c + (Real.cos (s / R) • WithLp.toLp 2 ![R, 0] +
        Real.sin (s / R) • rot90 (WithLp.toLp 2 ![R, 0])) := by
    ext s i; fin_cases i <;> simp [circleVec_eq_planarRot, planarRot_apply]
  rw [heq]
  exact contDiff_const.add (((Real.contDiff_cos.comp (contDiff_id.div_const R)).smul
    contDiff_const).add ((Real.contDiff_sin.comp (contDiff_id.div_const R)).smul contDiff_const))

private theorem hasDerivAt_circleParam (c : Plane) {R : ℝ} (hR : 0 < R) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c + WithLp.toLp 2 ![R * Real.cos (t / R), R * Real.sin (t / R)])
      (rot90 (planarRot (s / R) (WithLp.toLp 2 ![1, 0]))) s := by
  have heq : (fun t : ℝ ↦ c + WithLp.toLp 2 ![R * Real.cos (t / R), R * Real.sin (t / R)]) =
      fun t ↦ c + planarRot (t / R) (WithLp.toLp 2 ![R, 0]) := by
    ext t; rw [circleVec_eq_planarRot]
  rw [heq]
  have h1 : HasDerivAt (fun t : ℝ ↦ t / R) R⁻¹ s := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id s).div_const R
  have h2 := ((hasDerivAt_planarRot_apply (s / R) (WithLp.toLp 2 ![R, 0])).scomp s h1).const_add c
  have hvec : R⁻¹ • rot90 (planarRot (s / R) (WithLp.toLp 2 ![R, 0])) =
      rot90 (planarRot (s / R) (WithLp.toLp 2 ![1, 0])) := by
    rw [← rot90_smul, ← map_smul]
    congr 2
    ext i; fin_cases i <;> simp [Fin.zero_eta, Fin.mk_one, inv_mul_cancel₀ hR.ne']
  simpa only [Function.comp_def, hvec] using h2

private theorem contDiff_circleDispersion (c : Plane) (R : ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun k : Plane ↦ ‖k - c‖ ^ 2 - R ^ 2) := by
  rw [show (fun k : Plane ↦ ‖k - c‖ ^ 2 - R ^ 2) = fun k ↦ ⟪k - c, k - c⟫_ℝ - R ^ 2 by
    ext k; rw [real_inner_self_eq_norm_sq]]
  exact ((contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)).sub
    contDiff_const

/-- Counterclockwise circular Fermi curve of center `c` and radius `R > 0`. -/
noncomputable def circleFermiCurve (c : Plane) (R : ℝ) (hR : 0 < R) : FermiCurve where
  carrier := Metric.sphere c R
  dispersion k := ‖k - c‖ ^ 2 - R ^ 2
  nbhd := {c}ᶜ
  isOpen_nbhd := isOpen_compl_singleton
  carrier_subset_nbhd := fun k hk hkc ↦ by
    rw [mem_singleton_iff] at hkc; subst hkc
    rw [Metric.mem_sphere, dist_self] at hk; linarith
  carrier_eq_zeroSet := by
    ext k
    simp only [mem_sphere_iff_norm, mem_inter_iff, mem_compl_singleton_iff, mem_ofPred_eq,
      sub_eq_zero]
    refine ⟨fun hk ↦ ⟨fun hkc ↦ ?_, by rw [hk]⟩, fun ⟨_, hsq⟩ ↦ by nlinarith [norm_nonneg (k - c)]⟩
    subst hkc; rw [sub_self, norm_zero] at hk; linarith
  contDiffOn_dispersion := (contDiff_circleDispersion c R).contDiffOn.of_le le_top
  regular_dispersion := by
    intro k hk h0
    have hkR : ‖k - c‖ = R := mem_sphere_iff_norm.mp hk
    have hsub : HasFDerivAt (fun x : Plane ↦ x - c) (ContinuousLinearMap.id ℝ Plane) k :=
      (hasFDerivAt_id k).sub_const c
    have hf := (hsub.inner ℝ hsub).sub_const (R ^ 2)
    have heq : (fun x : Plane ↦ ‖x - c‖ ^ 2 - R ^ 2) = fun x ↦ ⟪x - c, x - c⟫_ℝ - R ^ 2 := by
      ext x; rw [real_inner_self_eq_norm_sq]
    have hv : fderiv ℝ (fun x : Plane ↦ ‖x - c‖ ^ 2 - R ^ 2) k (k - c) = 0 :=
      DFunLike.congr_fun h0 (k - c)
    rw [heq, hf.fderiv] at hv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply] at hv
    rw [real_inner_self_eq_norm_sq, hkR] at hv
    nlinarith
  length := 2 * Real.pi * R
  length_pos := by positivity
  param s := c + WithLp.toLp 2 ![R * Real.cos (s / R), R * Real.sin (s / R)]
  contDiff_param := (contDiff_circleParam c R).of_le le_top
  periodic_param s := by
    dsimp only
    rw [show (s + 2 * Real.pi * R) / R = s / R + 2 * Real.pi by field_simp [hR.ne'],
      Real.cos_add_two_pi, Real.sin_add_two_pi]
  unit_speed s := by
    rw [(hasDerivAt_circleParam c hR s).deriv, norm_rot90, LinearIsometryEquiv.norm_map]
    have h1 : ‖WithLp.toLp 2 ![1, (0 : ℝ)]‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_two]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![1, (0 : ℝ)])]
  injOn_Ico := by
    intro s₁ hs₁ s₂ hs₂ heq
    have hR0 : R ≠ 0 := hR.ne'
    have hsub := add_left_cancel heq
    have hc : Real.cos (s₁ / R) = Real.cos (s₂ / R) :=
      mul_left_cancel₀ hR0 (by simpa using congr_arg (fun v : Plane ↦ v 0) hsub)
    have hs : Real.sin (s₁ / R) = Real.sin (s₂ / R) :=
      mul_left_cancel₀ hR0 (by simpa using congr_arg (fun v : Plane ↦ v 1) hsub)
    have hang : ((s₁ / R : ℝ) : Real.Angle) = (s₂ / R : ℝ) := Real.Angle.cos_sin_inj hc hs
    obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hang.symm
    have hθ₁ : s₁ / R ∈ Ico 0 (2 * Real.pi) :=
      ⟨div_nonneg (mem_Ico.mp hs₁).1 hR.le, (div_lt_iff₀ hR).mpr (mem_Ico.mp hs₁).2⟩
    have hθ₂ : s₂ / R ∈ Ico 0 (2 * Real.pi) :=
      ⟨div_nonneg (mem_Ico.mp hs₂).1 hR.le, (div_lt_iff₀ hR).mpr (mem_Ico.mp hs₂).2⟩
    have hlt : (n : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by
      linarith [(mem_Ico.mp hθ₁).1, (mem_Ico.mp hθ₁).2, (mem_Ico.mp hθ₂).1, (mem_Ico.mp hθ₂).2]
    have hgt : (-1 : ℝ) * (2 * Real.pi) < (n : ℝ) * (2 * Real.pi) := by
      linarith [(mem_Ico.mp hθ₁).1, (mem_Ico.mp hθ₁).2, (mem_Ico.mp hθ₂).1, (mem_Ico.mp hθ₂).2]
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hn1 : n < (1 : ℤ) := by exact_mod_cast lt_of_mul_lt_mul_right hlt h2pi.le
    have hn2 : (-1 : ℤ) < n := by exact_mod_cast lt_of_mul_lt_mul_right hgt h2pi.le
    have hn0 : n = 0 := by omega
    have hdiv_eq : s₁ / R = s₂ / R := by
      rw [hn0, Int.cast_zero, mul_zero, sub_eq_zero] at hn; exact hn.symm
    exact (div_left_inj₀ hR0).mp hdiv_eq
  range_param := by
    let eR : Plane := WithLp.toLp 2 ![R, 0]
    have heR : ‖eR‖ = R := by
      have hsq : ‖eR‖ ^ 2 = R ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
        simp [eR, dotProduct, Fin.sum_univ_two, sq]
      nlinarith [norm_nonneg eR]
    ext k
    simp only [mem_range, mem_sphere_iff_norm]
    constructor
    · rintro ⟨s, rfl⟩
      rw [add_sub_cancel_left, circleVec_eq_planarRot, LinearIsometryEquiv.norm_map, heR]
    · intro hk
      let α : Real.Angle := stdPlanarOrientation.oangle eR (k - c)
      have hrot : stdPlanarOrientation.rotation α eR = k - c :=
        (stdPlanarOrientation.rotation_oangle_eq_iff_norm_eq eR (k - c)).mpr (heR.trans hk.symm)
      refine ⟨α.toReal * R, ?_⟩
      rw [mul_div_cancel_right₀ _ hR.ne', circleVec_eq_planarRot, planarRot_def, α.coe_toReal,
        hrot, add_sub_cancel]

@[simp]
theorem circleFermiCurve_carrier (c : Plane) (R : ℝ) (hR : 0 < R) :
    ((circleFermiCurve c R hR : FermiCurve) : Set Plane) = Metric.sphere c R := by rfl

@[simp]
theorem circleFermiCurve_length (c : Plane) (R : ℝ) (hR : 0 < R) :
    (circleFermiCurve c R hR).length = 2 * Real.pi * R := by rfl

@[simp]
theorem circleFermiCurve_param (c : Plane) (R : ℝ) (hR : 0 < R) (s : ℝ) :
    (circleFermiCurve c R hR).param s =
      c + WithLp.toLp 2 ![R * Real.cos (s / R), R * Real.sin (s / R)] := by rfl

@[simp]
theorem mem_circleFermiCurve {c : Plane} {R : ℝ} (hR : 0 < R) {k : Plane} :
    k ∈ circleFermiCurve c R hR ↔ k ∈ Metric.sphere c R := by rfl

/-- The circular Fermi curve is `C^r` for every `r ≥ 1`. -/
theorem circleFermiCurve_isCr (c : Plane) (R : ℝ) (hR : 0 < R) {r : ℕ} (hr : 1 ≤ r) :
    (circleFermiCurve c R hR).IsCr r :=
  ⟨hr, (contDiff_circleDispersion c R).contDiffOn.of_le le_top,
    (contDiff_circleParam c R).of_le le_top⟩

/-- The circular Fermi curve is strictly convex. -/
theorem circleFermiCurve_isStrictlyConvex (c : Plane) (R : ℝ) (hR : 0 < R) :
    (circleFermiCurve c R hR).IsStrictlyConvex := by
  refine ⟨circleFermiCurve_isCr c R hR (by norm_num), ⟨R⁻¹, inv_pos.mpr hR, fun s ↦ ?_⟩, ?_⟩
  · let γ₀ : ℝ → Plane := fun t ↦ WithLp.toLp 2 ![R * Real.cos t, R * Real.sin t]
    let φ : ℝ → ℝ := fun t ↦ t / R
    have hcomp : (circleFermiCurve c R hR).param = fun t ↦ c + planarRot 0 (γ₀ (φ t)) := by
      ext t i; fin_cases i <;> simp [circleFermiCurve, γ₀, φ]
    rw [hcomp, planarSignedCurvature_const_add_planarRot]
    have hφ' : HasDerivAt φ R⁻¹ s := by
      simpa [φ, div_eq_mul_inv] using (hasDerivAt_id s).div_const R
    have hγ₀_eq : γ₀ = fun t ↦ (circleFermiCurve 0 R hR).param (t * R) := by
      ext t i; fin_cases i <;> simp [γ₀, circleFermiCurve, mul_div_cancel_right₀ _ hR.ne']
    have hγ₀_at : ContDiffAt ℝ 2 γ₀ (φ s) := by
      rw [hγ₀_eq]
      exact (((contDiff_circleParam 0 R).of_le le_top).comp
        (contDiff_id.mul contDiff_const)).contDiffAt
    rw [show (fun t ↦ γ₀ (φ t)) = γ₀ ∘ φ from rfl,
      planarSignedCurvature_comp_of_pos hφ' (inv_pos.mpr hR)
        (contDiff_id.div_const R).contDiffAt hγ₀_at,
      planarSignedCurvature_circle hR]
  · intro k₁ hk₁ k₂ hk₂ hne
    let F := circleFermiCurve c R hR
    let s₁ := F.arcParam k₁
    have hinw : F.inwardNormal k₁ = -R⁻¹ • (k₁ - c) := by
      have hk₁_eq : F.param s₁ = k₁ := F.param_arcParam hk₁
      have hp : (circleFermiCurve c R hR).param s₁ - c =
          R • planarRot (s₁ / R) (WithLp.toLp 2 ![1, 0]) := by
        change c + WithLp.toLp 2 ![R * Real.cos (s₁ / R), R * Real.sin (s₁ / R)] - c = _
        rw [add_sub_cancel_left, circleVec_eq_planarRot, ← map_smul]
        congr 1; ext i; fin_cases i <;> simp [Fin.zero_eta, Fin.mk_one]
      rw [← hk₁_eq, FermiCurve.inwardNormal_param,
        show F.param = (fun t : ℝ ↦ c + WithLp.toLp 2 ![R * Real.cos (t / R), R * Real.sin (t / R)])
          by rfl,
        (hasDerivAt_circleParam c hR s₁).deriv, rot90_rot90]
      change -(planarRot (s₁ / R) (WithLp.toLp 2 ![1, 0])) =
        -R⁻¹ • ((circleFermiCurve c R hR).param s₁ - c)
      rw [hp, smul_smul, neg_mul, inv_mul_cancel₀ hR.ne', neg_one_smul]
    have hk₁s : ‖k₁ - c‖ = R := mem_sphere_iff_norm.mp hk₁
    have hk₂s : ‖k₂ - c‖ = R := mem_sphere_iff_norm.mp hk₂
    have hsub : k₂ - k₁ = (k₂ - c) - (k₁ - c) := by abel
    have hnorm_pos : 0 < ‖k₂ - k₁‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne.symm)
    have hid : ‖k₂ - k₁‖ ^ 2 = 2 * R ^ 2 - 2 * ⟪k₂ - c, k₁ - c⟫_ℝ := by
      have hns := norm_sub_sq_real (k₂ - c) (k₁ - c)
      rw [← hsub, hk₁s, hk₂s] at hns
      linarith
    rw [hinw, hsub, inner_smul_right, inner_sub_left, real_inner_self_eq_norm_sq, hk₁s]
    have hneg : ⟪k₂ - c, k₁ - c⟫_ℝ - R ^ 2 < 0 := by linarith
    exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (inv_pos.mpr hR)) hneg

/-- The circular Fermi curve is centrally symmetric with respect to `2 • c`. -/
theorem circleFermiCurve_isCentrallySymmetric (c : Plane) (R : ℝ) (hR : 0 < R) :
    (circleFermiCurve c R hR).IsCentrallySymmetric := by
  refine ⟨(2 : ℝ) • c, fun k hk ↦ ?_⟩
  rw [mem_circleFermiCurve hR, mem_sphere_iff_norm] at hk ⊢
  rw [show (2 : ℝ) • c - k - c = -(k - c) by module, norm_neg, hk]

end Papers.arxiv_2109_02135
