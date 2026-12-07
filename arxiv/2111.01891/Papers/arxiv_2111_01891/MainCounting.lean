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
public import PaperLib.NumberTheory.GeometryOfNumbers.PrimitiveCounting.HardyWright
public import Papers.arxiv_2111_01891.TripodDefs
public import Papers.arxiv_2111_01891.FermatSteiner
public import Papers.arxiv_2111_01891.OmegaVolume
public import Papers.arxiv_2111_01891.SpanningLattice
import PaperLib.NumberTheory.SiegelShidlovsky.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.Algebra.Module.ZLattice.Prod.Basic

/-!
# Lattice-Point Counting and Main Asymptotics for Torus Tripods

This module reduces total and primitive tripod counts on `FlatTorus Λ` to lattice-point and
primitive-lattice-point counts in dilates `R • omegaTripodStrict ⊆ ℂ × ℂ` under standard Lean
axioms, proves the explicit `(a, b, c, d)` coordinate characterization for lattices `ℤ + ℤ τ` with
`0 < τ.im`, computes `covolume (Λ.prod Λ) = (covolume Λ) ^ 2`, and combines the four-dimensional
primitive lattice-point theorem with `volume.real omegaTripod = √3 * π / 24` to establish the main
`R ^ 4` asymptotic formula with limit `(riemannZeta 4).re⁻¹ * (√3 * π / 24) = 15 * √3 / (4 * π ^ 3)`
and a concrete unit-covolume Gaussian-integer lattice witness `ℤ[i]`.

## Main declarations
* **Lattice-counting bridge**: `TorusTripod.totalTripodCount_eq_ncard_inter_smul`,
  `TorusTripod.primitiveTripodCount_eq_ncard_primitiveSet_inter_smul`.
* **Upper-half-plane lattices & coordinate counting**: `TorusTripod.upperHalfPlaneLattice`,
  `TorusTripod.discreteTopology_upperHalfPlaneLattice`,
  `TorusTripod.isZLattice_upperHalfPlaneLattice`, `TorusTripod.upperHalfPlaneIntBasis`,
  `TorusTripod.upperHalfPlaneProdIntBasis`, `TorusTripod.covolume_upperHalfPlaneLattice`,
  `TorusTripod.primitiveTripodCount_upperHalfPlaneLattice_eq`,
  `TorusTripod.boundary_eisenstein_mem_weak_latticepoint`.
* **Product covolume & main asymptotics**: `TorusTripod.covolume_prod_self`,
  `TorusTripod.tendsto_totalTripodCount_div_pow_four`,
  `TorusTripod.tendsto_primitiveTripodCount_div_pow_four_omega`,
  `TorusTripod.inv_riemannZeta_four_mul_volume_omegaTripod`,
  `TorusTripod.tendsto_primitiveTripodCount_unit_covolume`,
  `TorusTripod.gaussianIntLattice`, `TorusTripod.covolume_gaussianIntLattice`,
  `TorusTripod.tendsto_primitiveTripodCount_gaussianIntLattice`.

## Source correspondence
Formalizes `\label{theorem:main}`, `\label{sec:lattice}`, `\label{lemma:latticepoint}`
(`\eqref{eq:counting}`), and `\label{cor:latticepoint}` of
`Tripods_on_the_Torus_v7.tex` (`arXiv:2111.01891v1`).

## Source notes
- In `\label{lemma:latticepoint}` (`\eqref{eq:counting}`, lines 678–695), `\Delta(0, z, w)` is
  written with weak angles `\le 2\pi/3`, whereas positive leg lengths `\ell_1, \ell_2, \ell_3 > 0`
  require strict interior angles `< 2\pi/3` (`AllAnglesLtTwoPiDivThree 0 z w`). At the Eisenstein
  lattice `\tau = e^{i\pi/3}`, `(a, b, c, d) = (1, 0, -1, 1)` satisfies all weak conditions of
  `\eqref{eq:counting}` at `R \ge 2` yet has zero first leg length and is not a tripod
  (`TorusTripod.boundary_eisenstein_mem_weak_latticepoint`).
-/

public section
open MeasureTheory Set Filter Bornology EuclideanGeometry
open scoped Real ComplexConjugate ENNReal Topology Pointwise

namespace Papers.arxiv_2111_01891
namespace TorusTripod

private local instance instIsAddHaarMeasureVolumeComplexProd :
    Measure.IsAddHaarMeasure (volume : Measure (ℂ × ℂ)) :=
  Measure.prod.instIsAddHaarMeasure volume volume

private lemma allAnglesLt_smul_iff {c : ℝ} (hc : 0 < c) {z w : ℂ} :
    AllAnglesLtTwoPiDivThree 0 (c • z) (c • w) ↔ AllAnglesLtTwoPiDivThree 0 z w := by
  have hang : ∀ a b d : ℂ, ∠ (c • a) (c • b) (c • d) = ∠ a b d := fun a b d ↦ by
    rw [EuclideanGeometry.angle, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, vsub_eq_sub,
      vsub_eq_sub, ← smul_sub, ← smul_sub, InnerProductGeometry.angle_smul_left_of_pos _ _ hc,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hc]
  have hne : ∀ a b : ℂ, c • a ≠ c • b ↔ a ≠ b :=
    fun a b ↦ (smul_right_injective ℂ hc.ne').ne_iff
  have h0 : (0 : ℂ) = c • (0 : ℂ) := (smul_zero c).symm
  rw [allAnglesLtTwoPiDivThree_def, allAnglesLtTwoPiDivThree_def]
  nth_rw 1 [h0]; nth_rw 2 [h0]; nth_rw 3 [h0]; nth_rw 4 [h0]; nth_rw 5 [h0]
  simp only [hang, hne]

private lemma mem_smul_omegaTripodStrict_iff {R : ℝ} (hR : 0 < R) {p : ℂ × ℂ} :
    p ∈ R • omegaTripodStrict ↔
      0 < (starRingEnd ℂ p.1 * p.2).im ∧ AllAnglesLtTwoPiDivThree 0 p.1 p.2 ∧
      ‖torricelliPoint p.1 p.2‖ ≤ R ∧ 0 ≤ Complex.arg (torricelliPoint p.1 p.2) ∧
      Complex.arg (torricelliPoint p.1 p.2) < 2 * π / 3 := by
  have hc : 0 < R⁻¹ := inv_pos.mpr hR
  rw [mem_smul_set_iff_inv_smul_mem₀ hR.ne', mem_omegaTripodStrict_iff, Prod.smul_fst,
    Prod.smul_snd, allAnglesLt_smul_iff hc]
  have hpt : torricelliPoint (R⁻¹ • p.1) (R⁻¹ • p.2) =
      ((R⁻¹ : ℝ) : ℂ) * torricelliPoint p.1 p.2 := by
    simp only [torricelliPoint_def, Complex.real_smul]; ring
  have him : (starRingEnd ℂ (R⁻¹ • p.1) * (R⁻¹ • p.2)).im =
      (R⁻¹) ^ 2 * (starRingEnd ℂ p.1 * p.2).im := by
    simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
    rw [show ((R⁻¹ : ℝ) : ℂ) * starRingEnd ℂ p.1 * (((R⁻¹ : ℝ) : ℂ) * p.2) =
        (((R⁻¹) ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ p.1 * p.2) by push_cast; ring,
      Complex.im_ofReal_mul]
  rw [him, hpt, Complex.arg_real_mul _ hc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le,
    mul_pos_iff_of_pos_left (sq_pos_of_pos hc), inv_mul_le_iff₀' hR, one_mul]

/-- For `0 < R`, `totalTripodCount Λ R` equals the number of lattice pairs in
`(Λ × Λ) ∩ R • omegaTripodStrict`. -/
theorem totalTripodCount_eq_ncard_inter_smul (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    {R : ℝ} (hR : 0 < R) :
    totalTripodCount Λ R = ((Λ.prod Λ : Set (ℂ × ℂ)) ∩ R • omegaTripodStrict).ncard := by
  refine Set.ncard_congr (fun ⅄ _ ↦ (canonicalLiftEquiv Λ ⅄).1) (fun ⅄ h⅄ ↦ ?_)
    (fun _ _ _ _ h ↦ (canonicalLiftEquiv Λ).injective (Subtype.ext h)) fun p ⟨hpL, hpS⟩ ↦ ?_
  · let q := canonicalLiftEquiv Λ ⅄
    have hlen : ‖torricelliPoint q.1.1 q.1.2‖ ≤ R := length_eq_norm_torricelliPoint ⅄ ▸ h⅄
    exact ⟨⟨q.2.1, q.2.2.1⟩, (mem_smul_omegaTripodStrict_iff hR).mpr
      ⟨q.2.2.2.1, q.2.2.2.2.1, hlen, q.2.2.2.2.2.1, q.2.2.2.2.2.2⟩⟩
  · obtain ⟨him, hAng, hlen, harg0, harg1⟩ := (mem_smul_omegaTripodStrict_iff hR).mp hpS
    let q : CanonLiftPair Λ := ⟨p, ⟨hpL.1, hpL.2, him, hAng, harg0, harg1⟩⟩
    refine ⟨(canonicalLiftEquiv Λ).symm q, ?_,
      congrArg Subtype.val ((canonicalLiftEquiv Λ).apply_symm_apply q)⟩
    change ((canonicalLiftEquiv Λ).symm q).length ≤ R
    rw [length_eq_norm_torricelliPoint, (canonicalLiftEquiv Λ).apply_symm_apply]; exact hlen

/-- For `0 < R`, `primitiveTripodCount Λ R` equals the number of primitive lattice pairs in
`ZLattice.primitiveSet (Λ.prod Λ) ∩ R • omegaTripodStrict`. -/
theorem primitiveTripodCount_eq_ncard_primitiveSet_inter_smul (Λ : Submodule ℤ ℂ)
    [DiscreteTopology Λ] {R : ℝ} (hR : 0 < R) :
    primitiveTripodCount Λ R =
      (ZLattice.primitiveSet (Λ.prod Λ) ∩ R • omegaTripodStrict).ncard := by
  refine Set.ncard_congr (fun ⅄ _ ↦ (canonicalLiftEquiv Λ ⅄).1) (fun ⅄ ⟨hprim, h⅄⟩ ↦ ?_)
    (fun _ _ _ _ h ↦ (canonicalLiftEquiv Λ).injective (Subtype.ext h)) fun p ⟨hpP, hpS⟩ ↦ ?_
  · let q := canonicalLiftEquiv Λ ⅄
    have hlen : ‖torricelliPoint q.1.1 q.1.2‖ ≤ R := length_eq_norm_torricelliPoint ⅄ ▸ h⅄
    exact ⟨(isPrimitive_iff_mem_primitiveSet ⅄).mp hprim, (mem_smul_omegaTripodStrict_iff hR).mpr
      ⟨q.2.2.2.1, q.2.2.2.2.1, hlen, q.2.2.2.2.2.1, q.2.2.2.2.2.2⟩⟩
  · have hpL := ZLattice.primitiveSet_subset (Λ.prod Λ) hpP
    obtain ⟨him, hAng, hlen, harg0, harg1⟩ := (mem_smul_omegaTripodStrict_iff hR).mp hpS
    let q : CanonLiftPair Λ := ⟨p, ⟨hpL.1, hpL.2, him, hAng, harg0, harg1⟩⟩
    refine ⟨(canonicalLiftEquiv Λ).symm q, ⟨?_, ?_⟩,
      congrArg Subtype.val ((canonicalLiftEquiv Λ).apply_symm_apply q)⟩
    · rw [isPrimitive_iff_mem_primitiveSet, (canonicalLiftEquiv Λ).apply_symm_apply]; exact hpP
    · rw [length_eq_norm_torricelliPoint, (canonicalLiftEquiv Λ).apply_symm_apply]; exact hlen

/-- The planar `ℤ`-lattice `ℤ + ℤ τ ⊆ ℂ` generated by `1` and `τ`. -/
def upperHalfPlaneLattice (τ : ℂ) : Submodule ℤ ℂ :=
  Submodule.span ℤ ({(1 : ℂ), τ} : Set ℂ)
/-- Definitional formula for `TorusTripod.upperHalfPlaneLattice`. -/
theorem upperHalfPlaneLattice_def (τ : ℂ) :
    upperHalfPlaneLattice τ = Submodule.span ℤ ({(1 : ℂ), τ} : Set ℂ) := by rfl
/-- Membership characterization for `upperHalfPlaneLattice τ`: `z = a + b * τ` with `a, b : ℤ`. -/
@[simp] theorem mem_upperHalfPlaneLattice_iff {τ z : ℂ} :
    z ∈ upperHalfPlaneLattice τ ↔ ∃ a b : ℤ, z = (a : ℂ) + (b : ℂ) * τ := by
  rw [upperHalfPlaneLattice_def, Submodule.mem_span_pair]
  exact ⟨fun ⟨a, b, h⟩ ↦ ⟨a, b, by simpa [zsmul_eq_mul] using h.symm⟩,
    fun ⟨a, b, h⟩ ↦ ⟨a, b, by simpa [zsmul_eq_mul] using h.symm⟩⟩

private noncomputable def upperHalfPlaneRealEquiv {τ : ℂ} (hτ : 0 < τ.im) :
    (Fin 2 → ℝ) ≃ₗ[ℝ] ℂ where
  toFun v := (v 0 : ℂ) + (v 1 : ℂ) * τ
  invFun z := ![z.re - z.im * τ.re / τ.im, z.im / τ.im]
  map_add' _ _ := by simp only [Pi.add_apply]; push_cast; ring
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Complex.real_smul]; push_cast; ring
  left_inv v := by
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
        Complex.mul_im] <;> field_simp [hτ.ne'] <;> ring
  right_inv z := by
    refine Complex.ext ?_ ?_ <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im] <;>
      field_simp [hτ.ne'] <;> ring

private noncomputable def upperHalfPlaneRealBasis {τ : ℂ} (hτ : 0 < τ.im) :
    Module.Basis (Fin 2) ℝ ℂ :=
  (Pi.basisFun ℝ (Fin 2)).map (upperHalfPlaneRealEquiv hτ)

private lemma range_upperHalfPlaneRealBasis {τ : ℂ} (hτ : 0 < τ.im) :
    Set.range (upperHalfPlaneRealBasis hτ) = ({(1 : ℂ), τ} : Set ℂ) := by
  ext z; simp only [Set.mem_range, Fin.exists_fin_two, upperHalfPlaneRealBasis,
    Module.Basis.map_apply, Pi.basisFun_apply, upperHalfPlaneRealEquiv, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, Set.mem_insert_iff, Set.mem_singleton_iff, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero, one_mul, zero_add, eq_comm]

private lemma upperHalfPlaneLattice_eq_span_range {τ : ℂ} (hτ : 0 < τ.im) :
    upperHalfPlaneLattice τ = Submodule.span ℤ (Set.range (upperHalfPlaneRealBasis hτ)) := by
  rw [range_upperHalfPlaneRealBasis hτ, upperHalfPlaneLattice_def]

/-- Discrete topology on `upperHalfPlaneLattice τ` for `0 < τ.im`. -/
theorem discreteTopology_upperHalfPlaneLattice {τ : ℂ} (hτ : 0 < τ.im) :
    DiscreteTopology (upperHalfPlaneLattice τ) := by
  rw [upperHalfPlaneLattice_eq_span_range hτ]; infer_instance

/-- Full-rank `ℤ`-lattice property `IsZLattice ℝ (upperHalfPlaneLattice τ)` for `0 < τ.im`. -/
theorem isZLattice_upperHalfPlaneLattice {τ : ℂ} (hτ : 0 < τ.im)
    [DiscreteTopology (upperHalfPlaneLattice τ)] :
    IsZLattice ℝ (upperHalfPlaneLattice τ) :=
  ⟨by rw [upperHalfPlaneLattice_eq_span_range hτ]
      exact ZSpan.span_top (upperHalfPlaneRealBasis hτ)⟩

private lemma int_pair_eq_of_complex_eq {τ : ℂ} (hτ : 0 < τ.im) {a₁ b₁ a₂ b₂ : ℤ}
    (h : (a₁ : ℂ) + (b₁ : ℂ) * τ = (a₂ : ℂ) + (b₂ : ℂ) * τ) : a₁ = a₂ ∧ b₁ = b₂ := by
  have heq : upperHalfPlaneRealEquiv hτ ![(a₁ : ℝ), (b₁ : ℝ)] =
      upperHalfPlaneRealEquiv hτ ![(a₂ : ℝ), (b₂ : ℝ)] := by
    simpa [upperHalfPlaneRealEquiv] using h
  have hv := (upperHalfPlaneRealEquiv hτ).injective heq
  have h0 := congrFun hv 0; have h1 := congrFun hv 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩

private def upperHalfPlaneIntHom (τ : ℂ) : (Fin 2 → ℤ) →ₗ[ℤ] upperHalfPlaneLattice τ where
  toFun v := ⟨(v 0 : ℂ) + (v 1 : ℂ) * τ, mem_upperHalfPlaneLattice_iff.mpr ⟨v 0, v 1, rfl⟩⟩
  map_add' _ _ := Subtype.ext (by
    change _ = ((_ : ℂ) + _) + ((_ : ℂ) + _); simp only [Pi.add_apply]; push_cast; ring)
  map_smul' m x := Subtype.ext (by
    change _ = m • ((x 0 : ℂ) + (x 1 : ℂ) * τ)
    simp only [Pi.smul_apply, smul_eq_mul, zsmul_eq_mul]; push_cast; ring)

private noncomputable def upperHalfPlaneIntEquiv {τ : ℂ} (hτ : 0 < τ.im) :
    (Fin 2 → ℤ) ≃ₗ[ℤ] upperHalfPlaneLattice τ :=
  LinearEquiv.ofBijective (upperHalfPlaneIntHom τ)
    ⟨fun _ _ h ↦ by
      obtain ⟨h0, h1⟩ := int_pair_eq_of_complex_eq hτ (congrArg Subtype.val h)
      ext i; fin_cases i <;> assumption,
     fun ⟨_, hz⟩ ↦ by
      obtain ⟨a, b, rfl⟩ := mem_upperHalfPlaneLattice_iff.mp hz; exact ⟨![a, b], rfl⟩⟩

/-- Explicit `ℤ`-basis `![1, τ]` of `upperHalfPlaneLattice τ` for `0 < τ.im`. -/
noncomputable def upperHalfPlaneIntBasis {τ : ℂ} (hτ : 0 < τ.im) :
    Module.Basis (Fin 2) ℤ (upperHalfPlaneLattice τ) :=
  (Pi.basisFun ℤ (Fin 2)).map (upperHalfPlaneIntEquiv hτ)
/-- First generator `(upperHalfPlaneIntBasis hτ 0 : ℂ) = 1`. -/
@[simp] theorem upperHalfPlaneIntBasis_zero {τ : ℂ} (hτ : 0 < τ.im) :
    ((upperHalfPlaneIntBasis hτ 0 : upperHalfPlaneLattice τ) : ℂ) = 1 := by
  simp [upperHalfPlaneIntBasis, upperHalfPlaneIntEquiv, LinearEquiv.ofBijective_apply,
    upperHalfPlaneIntHom]
/-- Second generator `(upperHalfPlaneIntBasis hτ 1 : ℂ) = τ`. -/
@[simp] theorem upperHalfPlaneIntBasis_one {τ : ℂ} (hτ : 0 < τ.im) :
    ((upperHalfPlaneIntBasis hτ 1 : upperHalfPlaneLattice τ) : ℂ) = τ := by
  simp [upperHalfPlaneIntBasis, upperHalfPlaneIntEquiv, LinearEquiv.ofBijective_apply,
    upperHalfPlaneIntHom]

private def upperHalfPlaneProdIntHom (τ : ℂ) :
    (Fin 4 → ℤ) →ₗ[ℤ] (upperHalfPlaneLattice τ).prod (upperHalfPlaneLattice τ) where
  toFun v := ⟨((v 0 : ℂ) + (v 1 : ℂ) * τ, (v 2 : ℂ) + (v 3 : ℂ) * τ),
    ⟨mem_upperHalfPlaneLattice_iff.mpr ⟨v 0, v 1, rfl⟩,
      mem_upperHalfPlaneLattice_iff.mpr ⟨v 2, v 3, rfl⟩⟩⟩
  map_add' x y := Subtype.ext <| Prod.ext
    (by change _ = (x 0 : ℂ) + (x 1 : ℂ) * τ + ((y 0 : ℂ) + (y 1 : ℂ) * τ)
        simp only [Pi.add_apply]; push_cast; ring)
    (by change _ = (x 2 : ℂ) + (x 3 : ℂ) * τ + ((y 2 : ℂ) + (y 3 : ℂ) * τ)
        simp only [Pi.add_apply]; push_cast; ring)
  map_smul' m x := Subtype.ext <| Prod.ext
    (by change _ = m • ((x 0 : ℂ) + (x 1 : ℂ) * τ)
        simp only [Pi.smul_apply, smul_eq_mul, zsmul_eq_mul]; push_cast; ring)
    (by change _ = m • ((x 2 : ℂ) + (x 3 : ℂ) * τ)
        simp only [Pi.smul_apply, smul_eq_mul, zsmul_eq_mul]; push_cast; ring)

private noncomputable def upperHalfPlaneProdIntEquiv {τ : ℂ} (hτ : 0 < τ.im) :
    (Fin 4 → ℤ) ≃ₗ[ℤ] (upperHalfPlaneLattice τ).prod (upperHalfPlaneLattice τ) :=
  LinearEquiv.ofBijective (upperHalfPlaneProdIntHom τ)
    ⟨fun _ _ h ↦ by
      have hp := congrArg Subtype.val h
      obtain ⟨h0, h1⟩ := int_pair_eq_of_complex_eq hτ (Prod.mk.inj hp).1
      obtain ⟨h2, h3⟩ := int_pair_eq_of_complex_eq hτ (Prod.mk.inj hp).2
      ext i; fin_cases i <;> assumption,
     fun ⟨⟨_, _⟩, hz, hw⟩ ↦ by
      obtain ⟨a, b, rfl⟩ := mem_upperHalfPlaneLattice_iff.mp hz
      obtain ⟨c, d, rfl⟩ := mem_upperHalfPlaneLattice_iff.mp hw
      exact ⟨![a, b, c, d], rfl⟩⟩

/-- Explicit `Fin 4` `ℤ`-basis of `(upperHalfPlaneLattice τ).prod (upperHalfPlaneLattice τ)`
corresponding to `(a + b * τ, c + d * τ)`. -/
noncomputable def upperHalfPlaneProdIntBasis {τ : ℂ} (hτ : 0 < τ.im) :
    Module.Basis (Fin 4) ℤ ((upperHalfPlaneLattice τ).prod (upperHalfPlaneLattice τ)) :=
  (Pi.basisFun ℤ (Fin 4)).map (upperHalfPlaneProdIntEquiv hτ)

private lemma upperHalfPlaneProdIntBasis_repr_quad {τ : ℂ} (hτ : 0 < τ.im) (a b c d : ℤ)
    (hp : ((a : ℂ) + (b : ℂ) * τ, (c : ℂ) + (d : ℂ) * τ) ∈
      (upperHalfPlaneLattice τ).prod (upperHalfPlaneLattice τ)) :
    (fun i : Fin 4 ↦ (upperHalfPlaneProdIntBasis hτ).repr
      ⟨((a : ℂ) + (b : ℂ) * τ, (c : ℂ) + (d : ℂ) * τ), hp⟩ i) = ![a, b, c, d] := by
  have heq : (⟨((a : ℂ) + (b : ℂ) * τ, (c : ℂ) + (d : ℂ) * τ), hp⟩ :
      (upperHalfPlaneLattice τ).prod (upperHalfPlaneLattice τ)) =
      upperHalfPlaneProdIntEquiv hτ ![a, b, c, d] := rfl
  rw [heq]; ext i; simp [upperHalfPlaneProdIntBasis]

/-- Covolume of `upperHalfPlaneLattice τ` (`0 < τ.im`): `ZLattice.covolume = τ.im`. -/
theorem covolume_upperHalfPlaneLattice {τ : ℂ} (hτ : 0 < τ.im)
    [DiscreteTopology (upperHalfPlaneLattice τ)] [IsZLattice ℝ (upperHalfPlaneLattice τ)] :
    ZLattice.covolume (upperHalfPlaneLattice τ) volume = τ.im := by
  have hfund : IsAddFundamentalDomain (upperHalfPlaneLattice τ)
      (ZSpan.fundamentalDomain (upperHalfPlaneRealBasis hτ)) volume := by
    rw [upperHalfPlaneLattice_eq_span_range hτ]
    exact ZSpan.isAddFundamentalDomain (upperHalfPlaneRealBasis hτ) volume
  rw [ZLattice.covolume_eq_measure_fundamentalDomain (upperHalfPlaneLattice τ) volume hfund,
    ZSpan.measureReal_fundamentalDomain (upperHalfPlaneRealBasis hτ) volume Complex.basisOneI,
    ← Complex.toBasis_orthonormalBasisOneI, OrthonormalBasis.volume_real_fundamentalDomain, mul_one,
    Complex.toBasis_orthonormalBasisOneI, Module.Basis.det_apply, Matrix.det_fin_two]
  have hb0 : upperHalfPlaneRealBasis hτ 0 = 1 := by
    simp [upperHalfPlaneRealBasis, upperHalfPlaneRealEquiv]
  have hb1 : upperHalfPlaneRealBasis hτ 1 = τ := by
    simp [upperHalfPlaneRealBasis, upperHalfPlaneRealEquiv]
  simp [Module.Basis.toMatrix_apply, hb0, hb1, Complex.basisOneI, abs_of_pos hτ]

/-- Coordinate lattice-point formula for `primitiveTripodCount (upperHalfPlaneLattice τ) R`
when `0 < τ.im`. -/
theorem primitiveTripodCount_upperHalfPlaneLattice_eq {τ : ℂ} (hτ : 0 < τ.im)
    [DiscreteTopology (upperHalfPlaneLattice τ)] (R : ℝ) :
    primitiveTripodCount (upperHalfPlaneLattice τ) R =
      {q : ℤ × ℤ × ℤ × ℤ |
        let z : ℂ := (q.1 : ℂ) + (q.2.1 : ℂ) * τ
        let w : ℂ := (q.2.2.1 : ℂ) + (q.2.2.2 : ℂ) * τ
        Finset.univ.gcd ![q.1, q.2.1, q.2.2.1, q.2.2.2] = 1 ∧
        Complex.arg z < Complex.arg w ∧ Complex.arg w < π + Complex.arg z ∧
        AllAnglesLtTwoPiDivThree 0 z w ∧ ‖torricelliPoint z w‖ ≤ R ∧
        0 ≤ Complex.arg (torricelliPoint z w) ∧
        Complex.arg (torricelliPoint z w) < 2 * π / 3}.ncard := by
  let Q : Set (ℤ × ℤ × ℤ × ℤ) :=
    {q | let z : ℂ := (q.1 : ℂ) + (q.2.1 : ℂ) * τ; let w : ℂ := (q.2.2.1 : ℂ) + (q.2.2.2 : ℂ) * τ
      Finset.univ.gcd ![q.1, q.2.1, q.2.2.1, q.2.2.2] = 1 ∧
      Complex.arg z < Complex.arg w ∧ Complex.arg w < π + Complex.arg z ∧
      AllAnglesLtTwoPiDivThree 0 z w ∧ ‖torricelliPoint z w‖ ≤ R ∧
      0 ≤ Complex.arg (torricelliPoint z w) ∧ Complex.arg (torricelliPoint z w) < 2 * π / 3}
  rcases le_or_gt R 0 with hR | hR
  · have hL : primitiveTripodSet (upperHalfPlaneLattice τ) R = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun ⅄ ⟨_, hlen⟩ ↦ not_le_of_gt (hR.trans_lt
        (norm_pos_iff.mpr (torricelliPoint_ne_zero_of_im_pos (canonicalLiftEquiv _ ⅄).2.2.2.1)))
        (length_eq_norm_torricelliPoint ⅄ ▸ hlen)
    have hQ : Q = ∅ := eq_empty_iff_forall_notMem.mpr fun _ ⟨_, h1, h2, hAng, hlen, _, _⟩ ↦ by
      obtain ⟨hz0, _, hw0, _⟩ := (allAnglesLtTwoPiDivThree_def _ _ _).mp hAng
      exact not_le_of_gt (hR.trans_lt (norm_pos_iff.mpr (torricelliPoint_ne_zero_of_im_pos
        (im_conj_mul_pos_of_arg_lt hz0.symm hw0.symm h1 h2)))) hlen
    change (primitiveTripodSet (upperHalfPlaneLattice τ) R).ncard = Q.ncard; simp [hL, hQ]
  · rw [primitiveTripodCount_eq_ncard_primitiveSet_inter_smul (upperHalfPlaneLattice τ) hR]; symm
    refine Set.ncard_congr
      (fun q _ ↦ (((q.1 : ℂ) + (q.2.1 : ℂ) * τ, (q.2.2.1 : ℂ) + (q.2.2.2 : ℂ) * τ) : ℂ × ℂ))
      (fun ⟨a, b, c, d⟩ ⟨hgcd, h1, h2, hAng, hlen, ha0, ha1⟩ ↦ ?_)
      (fun ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩ _ _ hp ↦ ?_)
      fun ⟨z, w⟩ ⟨hprim, hsmul⟩ ↦ ?_
    · dsimp only at hgcd h1 h2 hAng hlen ha0 ha1 ⊢
      have hpL : ((a : ℂ) + (b : ℂ) * τ, (c : ℂ) + (d : ℂ) * τ) ∈
          (upperHalfPlaneLattice τ).prod (upperHalfPlaneLattice τ) :=
        ⟨mem_upperHalfPlaneLattice_iff.mpr ⟨a, b, rfl⟩,
          mem_upperHalfPlaneLattice_iff.mpr ⟨c, d, rfl⟩⟩
      obtain ⟨hz0, _, hw0, _⟩ := (allAnglesLtTwoPiDivThree_def _ _ _).mp hAng
      have him := im_conj_mul_pos_of_arg_lt hz0.symm hw0.symm h1 h2
      refine ⟨(ZLattice.mem_primitiveSet_iff_gcd_eq_one (upperHalfPlaneProdIntBasis hτ)).mpr
        ⟨hpL, (upperHalfPlaneProdIntBasis_repr_quad hτ a b c d hpL).symm ▸ hgcd⟩,
        (mem_smul_omegaTripodStrict_iff hR).mpr ⟨him, hAng, hlen, ha0, ha1⟩⟩
    · dsimp only at hp
      obtain ⟨ha, hb⟩ := int_pair_eq_of_complex_eq hτ (Prod.mk.inj hp).1
      obtain ⟨hc, hd⟩ := int_pair_eq_of_complex_eq hτ (Prod.mk.inj hp).2
      subst ha hb hc hd; rfl
    · obtain ⟨hpL, hgcd⟩ :=
        (ZLattice.mem_primitiveSet_iff_gcd_eq_one (upperHalfPlaneProdIntBasis hτ)).mp hprim
      obtain ⟨a, b, rfl⟩ := mem_upperHalfPlaneLattice_iff.mp hpL.1
      obtain ⟨c, d, rfl⟩ := mem_upperHalfPlaneLattice_iff.mp hpL.2
      rw [upperHalfPlaneProdIntBasis_repr_quad hτ a b c d hpL] at hgcd
      obtain ⟨him, hAng, hlen, ha0, ha1⟩ := (mem_smul_omegaTripodStrict_iff hR).mp hsmul
      obtain ⟨_, _, h1, h2⟩ := canonLiftPair_arg_lt him hAng ha0 ha1
      exact ⟨(a, b, c, d), ⟨hgcd, h1, h2, hAng, hlen, ha0, ha1⟩, rfl⟩

/-- Boundary counterexample on the Eisenstein lattice `τ = torricelliRoot`: `(a, b, c, d) =
(1, 0, -1, 1)` satisfies all weak conditions (`AllAnglesLeTwoPiDivThree 0 z w`, `gcd = 1`,
`arg z < arg w < π + arg z`, `‖torricelliPoint z w‖ = 2`, `0 ≤ arg (torricelliPoint z w) < 2π / 3`),
yet violates `AllAnglesLtTwoPiDivThree 0 z w` and has vanishing first leg length. -/
theorem boundary_eisenstein_mem_weak_latticepoint :
    let τ : ℂ := torricelliRoot
    let z : ℂ := (1 : ℂ) + (0 : ℂ) * τ
    let w : ℂ := (-1 : ℂ) + (1 : ℂ) * τ
    0 < τ.im ∧ Finset.univ.gcd ![(1 : ℤ), 0, -1, 1] = 1 ∧
    Complex.arg z < Complex.arg w ∧ Complex.arg w < π + Complex.arg z ∧
    AllAnglesLeTwoPiDivThree 0 z w ∧ ‖torricelliPoint z w‖ = 2 ∧
    0 ≤ Complex.arg (torricelliPoint z w) ∧ Complex.arg (torricelliPoint z w) < 2 * π / 3 ∧
    ¬ AllAnglesLtTwoPiDivThree 0 z w ∧ canonLengths z w 0 = 0 := by
  dsimp only
  have hz : (1 : ℂ) + (0 : ℂ) * torricelliRoot = 1 := by ring
  have hw : (-1 : ℂ) + (1 : ℂ) * torricelliRoot = torricelliRoot ^ 2 := by
    rw [torricelliRoot_sq, eq_sub_of_add_eq' torricelliRoot_add_conj]; ring
  rw [hz, hw]
  obtain ⟨him, hAngLe, hF0, hnoStrict, _⟩ := boundary_two_pi_div_three_arg_ne
  have harg_tr : Complex.arg torricelliRoot = π / 3 := by
    rw [torricelliRoot_def, Complex.exp_mul_I]
    exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have harg_w : Complex.arg (torricelliRoot ^ 2) = 2 * π / 3 := by
    rw [torricelliRoot_def, ← Complex.exp_nat_mul,
      show (2 : ℕ) * (((π / 3 : ℝ) : ℂ) * Complex.I) = ((2 * π / 3 : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I]
    exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hpt : torricelliPoint 1 (torricelliRoot ^ 2) = ((2 : ℝ) : ℂ) * torricelliRoot := by
    calc torricelliPoint 1 (torricelliRoot ^ 2)
        = torricelliRoot * 1 + starRingEnd ℂ torricelliRoot * (-starRingEnd ℂ torricelliRoot) := by
            rw [torricelliPoint_def, torricelliRoot_sq]
      _ = torricelliRoot - (starRingEnd ℂ torricelliRoot) ^ 2 := by ring
      _ = ((2 : ℝ) : ℂ) * torricelliRoot := by rw [conj_torricelliRoot_sq]; push_cast; ring
  have hnotLt : ¬ AllAnglesLtTwoPiDivThree 0 1 (torricelliRoot ^ 2) := fun hlt ↦
    hnoStrict ⟨torricelliFermatPoint 0 1 (torricelliRoot ^ 2),
      isStrictFermatPoint_torricelliFermatPoint (by rwa [sub_zero, sub_zero]) hlt⟩
  have hlen0 : canonLengths 1 (torricelliRoot ^ 2) 0 = 0 := by
    rw [torricelliFermatPoint_def, zero_add, sub_zero, sub_zero] at hF0
    have hs0 : torricelliCoordS 1 (torricelliRoot ^ 2) = 0 := by
      exact_mod_cast (mul_eq_zero.mp hF0).resolve_right (torricelliPoint_ne_zero_of_im_pos him)
    rw [canonLengths_zero, hs0, zero_mul]
  refine ⟨by rw [torricelliRoot_im]; positivity,
    Int.eq_one_of_dvd_one Finset.Int.finsetGcd_nonneg
      (Finset.gcd_dvd (Finset.mem_univ (0 : Fin 4))),
    by rw [Complex.arg_one, harg_w]; positivity,
    by rw [Complex.arg_one, harg_w]; linarith [Real.pi_pos], hAngLe,
    by rw [hpt, norm_mul, norm_torricelliRoot]; simp,
    by rw [hpt, Complex.arg_real_mul _ two_pos, harg_tr]; positivity,
    by rw [hpt, Complex.arg_real_mul _ two_pos, harg_tr]; linarith [Real.pi_pos],
    hnotLt, hlen0⟩
/-- Product covolume identity `covolume (Λ.prod Λ) = (covolume Λ) ^ 2` for any full discrete
`ℤ`-lattice `Λ ⊆ ℂ`. -/
theorem covolume_prod_self (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ZLattice.covolume (Λ.prod Λ) volume = (ZLattice.covolume Λ volume) ^ 2 := by
  let bℤ := Module.Free.chooseBasis ℤ Λ
  let bℝ := bℤ.ofZLatticeBasis ℝ Λ
  let F : Set ℂ := ZSpan.fundamentalDomain bℝ
  have hspan : Submodule.span ℤ (Set.range bℝ) = Λ := bℤ.ofZLatticeBasis_span ℝ
  have hF_meas : MeasurableSet F := ZSpan.fundamentalDomain_measurableSet bℝ
  have hcov_Λ : ZLattice.covolume Λ volume = volume.real F :=
    ZLattice.covolume_eq_measure_fundamentalDomain Λ volume
      (ZLattice.isAddFundamentalDomain bℤ volume)
  have hprod_fund : IsAddFundamentalDomain (Λ.prod Λ) (F ×ˢ F) volume := by
    refine ⟨(hF_meas.prod hF_meas).nullMeasurableSet, Filter.Eventually.of_forall fun ⟨x, y⟩ ↦ ?_,
      fun g₁ g₂ hne ↦ (Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_).aedisjoint⟩
    · obtain ⟨v₁, hv₁, _⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain bℝ x
      obtain ⟨v₂, hv₂, _⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain bℝ y
      exact ⟨⟨(v₁.1, v₂.1), ⟨hspan.le v₁.2, hspan.le v₂.2⟩⟩, hv₁, hv₂⟩
    · obtain ⟨⟨a₁, a₂⟩, ha, rfl⟩ := hp₁; obtain ⟨⟨c₁, c₂⟩, hc, heq⟩ := hp₂
      change (g₂.1.1 + c₁, g₂.1.2 + c₂) = (g₁.1.1 + a₁, g₁.1.2 + a₂) at heq
      obtain ⟨_, _, huniq₁⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain bℝ a₁
      obtain ⟨_, _, huniq₂⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain bℝ a₂
      have hg₁ : g₁.1.1 - g₂.1.1 = 0 := congrArg Subtype.val <|
        (huniq₁ ⟨g₁.1.1 - g₂.1.1, hspan.ge (Λ.sub_mem g₁.2.1 g₂.2.1)⟩ (by
          change (g₁.1.1 - g₂.1.1) + a₁ ∈ F
          rw [show (g₁.1.1 - g₂.1.1) + a₁ = c₁ by linear_combination -(Prod.mk.inj heq).1]
          exact hc.1)).trans (huniq₁ 0 (by dsimp only; rw [zero_vadd]; exact ha.1)).symm
      have hg₂ : g₁.1.2 - g₂.1.2 = 0 := congrArg Subtype.val <|
        (huniq₂ ⟨g₁.1.2 - g₂.1.2, hspan.ge (Λ.sub_mem g₁.2.2 g₂.2.2)⟩ (by
          change (g₁.1.2 - g₂.1.2) + a₂ ∈ F
          rw [show (g₁.1.2 - g₂.1.2) + a₂ = c₂ by linear_combination -(Prod.mk.inj heq).2]
          exact hc.2)).trans (huniq₂ 0 (by dsimp only; rw [zero_vadd]; exact ha.2)).symm
      exact Subtype.ext (Prod.ext (sub_eq_zero.mp hg₁) (sub_eq_zero.mp hg₂))
  rw [ZLattice.covolume_eq_measure_fundamentalDomain (Λ.prod Λ) volume hprod_fund, hcov_Λ,
    Measure.real, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real, sq]
private lemma finrank_complex_prod : Module.finrank ℝ (ℂ × ℂ) = 4 := by
  rw [Module.finrank_prod, Complex.finrank_real_complex]

/-- Asymptotic density of `totalTripodCount Λ R / R ^ 4` in terms of `volume.real omegaTripod`. -/
theorem tendsto_totalTripodCount_div_pow_four_omega (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] :
    Tendsto (fun R : ℝ ↦ (totalTripodCount Λ R : ℝ) / R ^ 4) atTop
      (𝓝 (volume.real omegaTripod / (ZLattice.covolume Λ volume) ^ 2)) := by
  have hlim := ZLattice.tendsto_ncard_inter_smul_div_pow (Λ.prod Λ) volume
    isBounded_omegaTripodStrict volume_frontier_omegaTripodStrict
  rw [finrank_complex_prod, covolume_prod_self, volume_real_omegaTripodStrict_eq_omegaTripod]
    at hlim
  refine hlim.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [totalTripodCount_eq_ncard_inter_smul Λ hR]
/-- Closed-form asymptotic density of `totalTripodCount Λ R / R ^ 4`. -/
theorem tendsto_totalTripodCount_div_pow_four (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] :
    Tendsto (fun R : ℝ ↦ (totalTripodCount Λ R : ℝ) / R ^ 4) atTop
      (𝓝 ((√3 * π / 24) / (ZLattice.covolume Λ volume) ^ 2)) := by
  simpa [volume_real_omegaTripod] using tendsto_totalTripodCount_div_pow_four_omega Λ

/-- General-covolume asymptotic density of `primitiveTripodCount Λ R / R ^ 4` in terms of
`(riemannZeta 4).re⁻¹` and `volume.real omegaTripod`. -/
theorem tendsto_primitiveTripodCount_div_pow_four_general (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] :
    Tendsto (fun R : ℝ ↦ (primitiveTripodCount Λ R : ℝ) / R ^ 4) atTop
      (𝓝 ((riemannZeta 4).re⁻¹ *
        (volume.real omegaTripod / (ZLattice.covolume Λ volume) ^ 2))) := by
  have hlim := ZLattice.tendsto_ncard_primitiveSet_inter_smul_div_pow (Λ.prod Λ)
    (by rw [finrank_complex_prod]; decide) volume
    isBounded_omegaTripodStrict volume_frontier_omegaTripodStrict
  rw [finrank_complex_prod, Nat.cast_ofNat, covolume_prod_self,
    volume_real_omegaTripodStrict_eq_omegaTripod] at hlim
  refine hlim.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [primitiveTripodCount_eq_ncard_primitiveSet_inter_smul Λ hR]
/-- Unit-covolume asymptotic density of `primitiveTripodCount Λ R / R ^ 4` in terms of
`(riemannZeta 4).re⁻¹ * volume.real omegaTripod`. -/
theorem tendsto_primitiveTripodCount_div_pow_four_omega (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (hcov : ZLattice.covolume Λ volume = 1) :
    Tendsto (fun R : ℝ ↦ (primitiveTripodCount Λ R : ℝ) / R ^ 4) atTop
      (𝓝 ((riemannZeta 4).re⁻¹ * volume.real omegaTripod)) := by
  simpa [hcov] using tendsto_primitiveTripodCount_div_pow_four_general Λ

/-- Exact constant evaluation `(riemannZeta 4).re⁻¹ * (√3 * π / 24) = 15 * √3 / (4 * π ^ 3)`. -/
theorem inv_riemannZeta_four_mul_volume_omegaTripod :
    (riemannZeta 4).re⁻¹ * (√3 * π / 24) = 15 * √3 / (4 * π ^ 3) := by
  have hzeta4 : (riemannZeta 4).re⁻¹ = 90 / π ^ 4 := by
    rw [riemannZeta_four, show ((π : ℂ) ^ 4 / 90) = (((π ^ 4 / 90 : ℝ) : ℂ)) from by
      push_cast; rfl, Complex.ofReal_re, inv_div]
  rw [hzeta4]; field_simp [Real.pi_pos.ne']; ring
/-- Closed-form general-covolume asymptotic density of `primitiveTripodCount Λ R / R ^ 4`. -/
theorem tendsto_primitiveTripodCount_div_pow_four (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] :
    Tendsto (fun R : ℝ ↦ (primitiveTripodCount Λ R : ℝ) / R ^ 4) atTop
      (𝓝 ((15 * √3 / (4 * π ^ 3)) / (ZLattice.covolume Λ volume) ^ 2)) := by
  have hlim := tendsto_primitiveTripodCount_div_pow_four_general Λ
  rwa [volume_real_omegaTripod, ← mul_div_assoc, inv_riemannZeta_four_mul_volume_omegaTripod]
    at hlim

/-- For every full discrete `ℤ`-lattice `Λ ⊆ ℂ` of unit covolume,
`primitiveTripodCount Λ R / R ^ 4` converges as `R → ∞` to `(riemannZeta 4).re⁻¹ * (√3 * π / 24)`
and equivalently to `15 * √3 / (4 * π ^ 3)`. -/
theorem tendsto_primitiveTripodCount_unit_covolume (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (hcov : ZLattice.covolume Λ volume = 1) :
    Tendsto (fun R : ℝ ↦ (primitiveTripodCount Λ R : ℝ) / R ^ 4) atTop
      (𝓝 ((riemannZeta 4).re⁻¹ * (√3 * π / 24))) ∧
    Tendsto (fun R : ℝ ↦ (primitiveTripodCount Λ R : ℝ) / R ^ 4) atTop
      (𝓝 (15 * √3 / (4 * π ^ 3))) := by
  have h1 : Tendsto (fun R : ℝ ↦ (primitiveTripodCount Λ R : ℝ) / R ^ 4) atTop
      (𝓝 ((riemannZeta 4).re⁻¹ * (√3 * π / 24))) := by
    simpa [volume_real_omegaTripod] using tendsto_primitiveTripodCount_div_pow_four_omega Λ hcov
  exact ⟨h1, inv_riemannZeta_four_mul_volume_omegaTripod ▸ h1⟩

/-- Concrete specialization of the unit-covolume primitive tripod counting asymptotics to the
Gaussian integer lattice `ℤ[i]`. -/
theorem tendsto_primitiveTripodCount_gaussianIntLattice :
    Tendsto (fun R : ℝ ↦ (primitiveTripodCount gaussianIntLattice R : ℝ) / R ^ 4) atTop
      (𝓝 ((riemannZeta 4).re⁻¹ * (√3 * π / 24))) ∧
    Tendsto (fun R : ℝ ↦ (primitiveTripodCount gaussianIntLattice R : ℝ) / R ^ 4) atTop
      (𝓝 (15 * √3 / (4 * π ^ 3))) :=
  tendsto_primitiveTripodCount_unit_covolume gaussianIntLattice covolume_gaussianIntLattice

/-- The non-primitive growth constant `√3 * π / 24` is not a rational multiple of `(√3 * π) ^ 4`. -/
theorem sqrt_three_mul_pi_div_24_notMem_rat_mul_pow_four :
    ∀ q : ℚ, √3 * π / 24 ≠ (q : ℝ) * (√3 * π) ^ 4 := by
  intro q hq
  have hpi_ne : π ≠ 0 := Real.pi_ne_zero
  have hsqrt3_sq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpow4 : (√3 * π) ^ 4 = 9 * π ^ 4 := by
    calc (√3 * π) ^ 4 = ((√3 : ℝ) ^ 2) ^ 2 * π ^ 4 := by ring
      _ = 9 * π ^ 4 := by rw [hsqrt3_sq]; norm_num
  have hq0 : q ≠ 0 := by
    intro h0; rw [h0, Rat.cast_zero, zero_mul] at hq
    have hpos : 0 < √3 * π / 24 := by positivity
    linarith
  have hlin : √3 = 216 * (q : ℝ) * π ^ 3 := by
    rw [hpow4] at hq
    have hmul : √3 * π = 216 * (q : ℝ) * π ^ 3 * π := by linarith
    exact mul_right_cancel₀ hpi_ne hmul
  have hsq : (216 * (q : ℝ)) ^ 2 * π ^ 6 - 3 = 0 := by
    have := congrArg (fun x : ℝ ↦ x ^ 2) hlin
    rw [hsqrt3_sq] at this; linarith
  let P : Polynomial ℚ := Polynomial.C ((216 * q) ^ 2) * Polynomial.X ^ 6 - Polynomial.C 3
  have hP_ne : P ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : Polynomial ℚ ↦ f.coeff 6) h0
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_C, mul_one, show (6 : ℕ) ≠ 0 by decide, ↓reduceIte, sub_zero,
      Polynomial.coeff_zero] at hc
    exact hq0 ((mul_eq_zero.mp (sq_eq_zero_iff.mp hc)).resolve_left (by norm_num))
  have hP_root : Polynomial.aeval π P = 0 := by
    simp only [P, map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      eq_ratCast]
    push_cast; exact hsq
  exact Real.transcendental_rat_pi ⟨P, hP_ne, hP_root⟩

/-- Consequently, `volume.real omegaTripod` does not lie in `ℚ · (√3 * π) ^ 4`. -/
theorem volume_real_omegaTripod_notMem_rat_mul_pow_four :
    ∀ q : ℚ, volume.real omegaTripod ≠ (q : ℝ) * (√3 * π) ^ 4 := by
  simpa [volume_real_omegaTripod] using sqrt_three_mul_pi_div_24_notMem_rat_mul_pow_four

end TorusTripod
end Papers.arxiv_2111_01891
end
