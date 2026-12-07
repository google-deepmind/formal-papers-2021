module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Mera, Tomoki Ozawa, "Engineering
   geometrically flat Chern bands with Fubini-Study K\"ahler structure", arXiv:2107.09039 (v2),
   https://arxiv.org/abs/2107.09039, DOI: https://doi.org/10.1103/PhysRevB.104.115160. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Complex.ProjectiveSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2107_09039.ThetaMaps
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Bergman Kernel Prescription for Flat Kähler Bands

Formalization of the foundational structures and identities of Section 5 ("The Bergman kernel
prescription") of Mera and Ozawa (`arXiv:2107.09039v2`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`); see `BergmanAsymptotics` for the Bergman
curvature identity, unitary invariance, and large-`p` flat Kähler limit:

1. **Uniqueness of the flat Kähler triple** `(ω, j_τ, g)`: determination of the modular parameter
   `τ ∈ ℍ`, almost complex structure `j_τ`, symplectic form `ω`, and metric `g` by `(τ, C)`.
2. **Pre-quantum fiber metric `h_*`, Kähler potential `K`, and Chern curvature**: explicit formula
   `h_* = exp(-C Im(τ) k₂² / (2π))`, `K = -(1/2) log h_*`, Wirtinger operators `∂`, `∂̄`, `∂∂̄`,
   Chern connection `A = ∂ log h_*`, curvature `F = -∂∂̄ log h_* = -2i ω`, and Chern number `C`.
3. **Holomorphic multipliers and bundle sections**: 1-cocycle law `{e_G(z)}`, tensor powers
   `L^{⊗ p}`, projective double periodicity, fiber-norm periodicity, and instantiation on
   `thetaBasisSection` and `hStar`.
4. **Bergman kernel & pullback Fubini–Study definitions**: `sumSqNorm`, `bergmanDiag`,
   `l2SectionInner`, `pullbackFSSymp12`, `pullbackFSMetric`, `holoBandProjector`, and
   `holoProjMap` with `Projectivization.hermitianProjector` compatibility.
-/

namespace Papers.arxiv_2107_09039

public section
noncomputable section

open ComplexConjugate ContinuousLinearMap Finset Matrix Projectivization
open scoped ContDiff LinearAlgebra.Projectivization Manifold Topology UpperHalfPlane

/-! ### 1. Coordinates, Flat Kähler Triple `(ω, j_τ, g)`, and Uniqueness in `(τ, C)` -/

/-- Complex momentum coordinate `z = k₀ + τ k₁` associated with `τ : ℍ`. -/
def toComplexCoord (τ : ℍ) (k : Fin 2 → ℝ) : ℂ := (k 0 : ℂ) + (τ : ℂ) * (k 1 : ℂ)

theorem toComplexCoord_apply (τ : ℍ) (k : Fin 2 → ℝ) :
    toComplexCoord τ k = (k 0 : ℂ) + (τ : ℂ) * (k 1 : ℂ) := by unfold toComplexCoord; rfl

/-- Real coordinates `(k₀, k₁)` recovered from `z = k₀ + τ k₁`. -/
def fromComplexCoord (τ : ℍ) (z : ℂ) : Fin 2 → ℝ :=
  ![z.re - (τ.re / τ.im) * z.im, z.im / τ.im]

theorem fromComplexCoord_apply (τ : ℍ) (z : ℂ) :
    fromComplexCoord τ z = ![z.re - (τ.re / τ.im) * z.im, z.im / τ.im] := by
  unfold fromComplexCoord; rfl

theorem toComplexCoord_fromComplexCoord (τ : ℍ) (z : ℂ) :
    toComplexCoord τ (fromComplexCoord τ z) = z := by
  have him : τ.im ≠ 0 := τ.im_pos.ne'
  apply Complex.ext
  · simp only [toComplexCoord_apply, fromComplexCoord_apply, Complex.add_re, Complex.ofReal_re,
      Matrix.cons_val_zero, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero,
      Matrix.cons_val_one, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    field_simp [him]; ring
  · simp only [toComplexCoord_apply, fromComplexCoord_apply, Complex.add_im, Complex.ofReal_im,
      Matrix.cons_val_zero, Complex.mul_im, Complex.ofReal_re, mul_zero, zero_add,
      Matrix.cons_val_one, UpperHalfPlane.coe_im]
    exact mul_div_cancel₀ _ him

theorem fromComplexCoord_toComplexCoord (τ : ℍ) (k : Fin 2 → ℝ) :
    fromComplexCoord τ (toComplexCoord τ k) = k := by
  have him : τ.im ≠ 0 := τ.im_pos.ne'
  ext i; fin_cases i
  · simp [toComplexCoord_apply, fromComplexCoord_apply, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im]
    field_simp [him]; ring
  · simp only [toComplexCoord_apply, fromComplexCoord_apply, Fin.isValue, Fin.mk_one,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.ofReal_re, mul_zero, zero_add, UpperHalfPlane.coe_im]
    exact mul_div_cancel_left₀ _ him

/-- Continuous `ℝ`-linear equivalence `(Fin 2 → ℝ) ≃L[ℝ] ℂ` defined by `k ↦ k₀ + τ k₁`. -/
def complexCoordEquiv (τ : ℍ) : (Fin 2 → ℝ) ≃L[ℝ] ℂ where
  toFun := toComplexCoord τ
  map_add' x y := by simp [toComplexCoord_apply]; ring
  map_smul' r x := by simp [toComplexCoord_apply, Complex.real_smul]; ring
  invFun := fromComplexCoord τ
  left_inv := fromComplexCoord_toComplexCoord τ
  right_inv := toComplexCoord_fromComplexCoord τ
  continuous_toFun := by
    change Continuous (fun k : Fin 2 → ℝ ↦ (k 0 : ℂ) + (τ : ℂ) * (k 1 : ℂ)); fun_prop
  continuous_invFun := by
    have hc : Continuous (fun z : ℂ ↦ ![z.re - (τ.re / τ.im) * z.im, z.im / τ.im]) :=
      continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop
    unfold fromComplexCoord; exact hc

@[simp] theorem complexCoordEquiv_apply (τ : ℍ) (k : Fin 2 → ℝ) :
    complexCoordEquiv τ k = toComplexCoord τ k := by unfold complexCoordEquiv; rfl

@[simp] theorem complexCoordEquiv_symm_apply (τ : ℍ) (z : ℂ) :
    (complexCoordEquiv τ).symm z = fromComplexCoord τ z := by unfold complexCoordEquiv; rfl

/-- Modular parameter `τ = (g₁₂ + i √(det g)) / g₁₁ ∈ ℍ` of a constant positive metric `g`. -/
def flatModularParam (g : Matrix (Fin 2) (Fin 2) ℝ) (hg0 : 0 < g 0 0)
    (hgdet : 0 < g.det) : ℍ :=
  ⟨((g 0 1 : ℂ) + Complex.I * (Real.sqrt g.det : ℂ)) / (g 0 0 : ℂ), by
    have him : (((g 0 1 : ℂ) + Complex.I * (Real.sqrt g.det : ℂ)) / (g 0 0 : ℂ)).im =
        Real.sqrt g.det / g 0 0 := by simp [Complex.div_ofReal_im]
    rw [him]; exact div_pos (Real.sqrt_pos.mpr hgdet) hg0⟩

theorem flatModularParam_coe (g : Matrix (Fin 2) (Fin 2) ℝ) (hg0 : 0 < g 0 0)
    (hgdet : 0 < g.det) :
    ((flatModularParam g hg0 hgdet : ℍ) : ℂ) =
      ((g 0 1 : ℂ) + Complex.I * (Real.sqrt g.det : ℂ)) / (g 0 0 : ℂ) := by
  unfold flatModularParam; rfl

@[simp] theorem flatModularParam_re (g : Matrix (Fin 2) (Fin 2) ℝ) (hg0 : 0 < g 0 0)
    (hgdet : 0 < g.det) : (flatModularParam g hg0 hgdet).re = g 0 1 / g 0 0 := by
  rw [← UpperHalfPlane.coe_re, flatModularParam_coe]; simp [Complex.div_ofReal_re]

@[simp] theorem flatModularParam_im (g : Matrix (Fin 2) (Fin 2) ℝ) (hg0 : 0 < g 0 0)
    (hgdet : 0 < g.det) : (flatModularParam g hg0 hgdet).im = Real.sqrt g.det / g 0 0 := by
  rw [← UpperHalfPlane.coe_im, flatModularParam_coe]; simp [Complex.div_ofReal_im]

/-- Almost complex structure matrix `j_τ = (1 / Im(τ)) [[-Re(τ), -|τ|²], [1, Re(τ)]]`. -/
def flatComplexStruct (τ : ℍ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / τ.im) • !![-τ.re, -(Complex.normSq τ); 1, τ.re]

theorem flatComplexStruct_apply (τ : ℍ) (i j : Fin 2) :
    flatComplexStruct τ i j = (1 / τ.im) * !![-τ.re, -(Complex.normSq τ); 1, τ.re] i j := by
  unfold flatComplexStruct; rfl

/-- Flat Kähler metric `g = (C / (4π Im(τ))) |dz|²` in `(k₁, k₂)` coordinates. -/
def flatKahlerMetric (C : ℝ) (τ : ℍ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (C / (4 * Real.pi * τ.im)) • !![1, τ.re; τ.re, Complex.normSq τ]

theorem flatKahlerMetric_apply (C : ℝ) (τ : ℍ) (i j : Fin 2) :
    flatKahlerMetric C τ i j =
      (C / (4 * Real.pi * τ.im)) * !![1, τ.re; τ.re, Complex.normSq τ] i j := by
  unfold flatKahlerMetric; rfl

/-- Flat symplectic coefficient `ω₁₂ = C / (4π)`. -/
def flatSymplectic12 (C : ℝ) : ℝ := C / (4 * Real.pi)

theorem flatSymplectic12_apply (C : ℝ) : flatSymplectic12 C = C / (4 * Real.pi) := by
  unfold flatSymplectic12; rfl

private lemma symm_10 {g : Matrix (Fin 2) (Fin 2) ℝ} (hsym : g.IsSymm) : g 1 0 = g 0 1 :=
  (congr_fun (congr_fun hsym 1) 0).symm

private lemma normSq_flatModularParam {g : Matrix (Fin 2) (Fin 2) ℝ} (hsym : g.IsSymm)
    (hg0 : 0 < g 0 0) (hgdet : 0 < g.det) :
    Complex.normSq ((flatModularParam g hg0 hgdet : ℂ)) = g 1 1 / g 0 0 := by
  have hdet_eq : g.det = g 0 0 * g 1 1 - g 0 1 ^ 2 := by
    rw [Matrix.det_fin_two, symm_10 hsym, sq]
  rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, ← sq, ← sq,
    flatModularParam_re, flatModularParam_im, div_pow, div_pow, Real.sq_sqrt hgdet.le, hdet_eq]
  field_simp [hg0.ne']; ring

/-- Uniqueness of `τ : ℍ` solving `∑_{i,j} g_{ij} v_i v_j = g₁₁ |v₁ + τ v₂|²`. -/
theorem flatModularParam_unique {g : Matrix (Fin 2) (Fin 2) ℝ} (hsym : g.IsSymm)
    (hg0 : 0 < g 0 0) (hgdet : 0 < g.det) (τ : ℍ) :
    (∀ v : Fin 2 → ℝ,
      (∑ i : Fin 2, ∑ j : Fin 2, g i j * v i * v j) =
        g 0 0 * Complex.normSq ((v 0 : ℂ) + (τ : ℂ) * (v 1 : ℂ))) ↔
      τ = flatModularParam g hg0 hgdet := by
  have hg10 := symm_10 hsym
  have hdet_eq : g.det = g 0 0 * g 1 1 - g 0 1 ^ 2 := by rw [Matrix.det_fin_two, hg10, sq]
  have hne : g 0 0 ≠ 0 := hg0.ne'
  have hnorm_flat := normSq_flatModularParam hsym hg0 hgdet
  constructor
  · intro hv
    have hv01 := hv ![0, 1]; have hv11 := hv ![1, 1]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add,
      mul_one, Complex.ofReal_zero, Complex.ofReal_one] at hv01 hv11
    have hnorm : Complex.normSq (τ : ℂ) = g 1 1 / g 0 0 := by field_simp [hne]; linarith
    have hre : τ.re = g 0 1 / g 0 0 := by
      have hexp : Complex.normSq (1 + (τ : ℂ)) = 1 + 2 * τ.re + Complex.normSq (τ : ℂ) := by
        simp [Complex.normSq_apply, UpperHalfPlane.coe_re]; ring
      rw [hexp, hnorm, hg10] at hv11
      have hlin : g 0 0 + 2 * g 0 1 + g 1 1 = g 0 0 * (1 + 2 * τ.re + g 1 1 / g 0 0) := by
        linarith
      field_simp [hne] at hlin ⊢; linarith
    have him2 : τ.im ^ 2 = g.det / (g 0 0) ^ 2 := by
      have hns : Complex.normSq (τ : ℂ) = τ.re ^ 2 + τ.im ^ 2 := by
        simp [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, sq]
      rw [hnorm, hre] at hns; rw [hdet_eq]; field_simp [hne] at hns ⊢; linarith
    have him : τ.im = Real.sqrt g.det / g 0 0 := by
      rw [← Real.sqrt_sq τ.im_pos.le, him2, Real.sqrt_div hgdet.le, Real.sqrt_sq hg0.le]
    apply UpperHalfPlane.ext; apply Complex.ext <;> simp [hre, him]
  · rintro rfl v
    have hre := flatModularParam_re g hg0 hgdet
    have hns : Complex.normSq ((flatModularParam g hg0 hgdet : ℂ)) =
        (flatModularParam g hg0 hgdet).re ^ 2 + (flatModularParam g hg0 hgdet).im ^ 2 := by
      simp [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.add_im, Complex.mul_im, zero_add,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, Fin.sum_univ_two, hg10]
    set r0 := (flatModularParam g hg0 hgdet).re; set i0 := (flatModularParam g hg0 hgdet).im
    have hq : (v 0 + r0 * v 1) * (v 0 + r0 * v 1) + i0 * v 1 * (i0 * v 1) =
        v 0 ^ 2 + 2 * r0 * v 0 * v 1 + (r0 ^ 2 + i0 ^ 2) * v 1 ^ 2 := by ring
    rw [hq, ← hns, hnorm_flat, hre]; field_simp [hne]; ring

/-- Characterization of `flatComplexStruct τ`: `toComplexCoord τ (J *ᵥ v) = i * toComplexCoord τ v`
for all `v` if and only if `J = flatComplexStruct τ`. -/
theorem flatComplexStruct_char (τ : ℍ) (J : Matrix (Fin 2) (Fin 2) ℝ) :
    (∀ v : Fin 2 → ℝ, toComplexCoord τ (J *ᵥ v) = Complex.I * toComplexCoord τ v) ↔
      J = flatComplexStruct τ := by
  have him : τ.im ≠ 0 := τ.im_pos.ne'
  constructor
  · intro hJ
    have h0 := hJ (Pi.single 0 1); have h1 := hJ (Pi.single 1 1)
    have hmv0 (i : Fin 2) : (J *ᵥ Pi.single 0 1) i = J i 0 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hmv1 (i : Fin 2) : (J *ᵥ Pi.single 1 1) i = J i 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [toComplexCoord_apply, hmv0, hmv1, Pi.single_apply, Fin.isValue] at h0 h1
    norm_num at h0 h1
    have h0re := congr_arg Complex.re h0; have h0im := congr_arg Complex.im h0
    have h1re := congr_arg Complex.re h1; have h1im := congr_arg Complex.im h1
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im, zero_add, one_mul,
      zero_mul, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at h0re h0im h1re h1im
    have hj10 : J 1 0 = 1 / τ.im := by field_simp [him]; linarith
    have hj00 : J 0 0 = -τ.re / τ.im := by
      have h : J 0 0 + τ.re * (1 / τ.im) = 0 := by simpa [hj10] using h0re
      field_simp [him] at h ⊢; linarith
    have hj11 : J 1 1 = τ.re / τ.im := by field_simp [him]; linarith
    have hj01 : J 0 1 = -Complex.normSq (τ : ℂ) / τ.im := by
      have hns : Complex.normSq (τ : ℂ) = τ.re ^ 2 + τ.im ^ 2 := by
        simp [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, sq]
      have h : J 0 1 + τ.re * (τ.re / τ.im) = -τ.im := by simpa [hj11] using h1re
      rw [hns]; field_simp [him] at h ⊢; linarith
    ext i j; fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, hj00, flatComplexStruct_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, div_eq_inv_mul]; ring
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, hj01, flatComplexStruct_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, div_eq_inv_mul]; ring
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, hj10, flatComplexStruct_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, div_eq_inv_mul]; ring
    · simp only [Fin.mk_one, Fin.isValue, hj11, flatComplexStruct_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_fin_one, div_eq_inv_mul]; ring
  · rintro rfl v
    apply Complex.ext <;> simp [toComplexCoord_apply, flatComplexStruct_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Complex.normSq_apply, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im] <;> field_simp [him]; ring

theorem flatComplexStruct_sq_and_det (τ : ℍ) :
    flatComplexStruct τ * flatComplexStruct τ = -1 ∧ (flatComplexStruct τ).det = 1 := by
  have him : τ.im ≠ 0 := τ.im_pos.ne'
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [flatComplexStruct_apply, Matrix.mul_apply, Fin.sum_univ_two, Complex.normSq_apply,
        UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] <;> field_simp [him] <;> ring
  · simp [flatComplexStruct, Matrix.det_fin_two, Complex.normSq_apply,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; field_simp [him]; ring

theorem flatComplexStruct_eq_of_metric {g : Matrix (Fin 2) (Fin 2) ℝ} (hsym : g.IsSymm)
    (hg0 : 0 < g 0 0) (hgdet : 0 < g.det) :
    flatComplexStruct (flatModularParam g hg0 hgdet) =
      (1 / Real.sqrt g.det) • !![-(g 0 1), -(g 1 1); g 0 0, g 0 1] := by
  have hsdet : Real.sqrt g.det ≠ 0 := (Real.sqrt_pos.mpr hgdet).ne'
  have hnorm := normSq_flatModularParam hsym hg0 hgdet
  ext i j; fin_cases i <;> fin_cases j <;> simp [flatComplexStruct_apply, hnorm] <;>
    field_simp [hsdet, hg0.ne']

theorem flatKahler_compatibility_omega12 {g : Matrix (Fin 2) (Fin 2) ℝ} (hsym : g.IsSymm)
    (hg0 : 0 < g 0 0) (hgdet : 0 < g.det) (ω12 : ℝ) :
    g = !![0, ω12; -ω12, 0] * flatComplexStruct (flatModularParam g hg0 hgdet) ↔
      ω12 = Real.sqrt g.det := by
  rw [flatComplexStruct_eq_of_metric hsym hg0 hgdet]
  have hsdet : Real.sqrt g.det ≠ 0 := (Real.sqrt_pos.mpr hgdet).ne'
  have hg10 := symm_10 hsym
  constructor
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.smul_apply, smul_eq_mul, zero_mul,
      zero_add] at h00
    field_simp [hsdet] at h00; exact h00.symm
  · rintro rfl
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hg10] <;> field_simp [hsdet]

/-- Uniqueness of the flat Kähler triple `(ω, j_τ, g)` in `(τ, C)`
(Eq. `eq: flat Kahler triple`). -/
theorem flatKahlerTriple_unique {g : Matrix (Fin 2) (Fin 2) ℝ} (hsym : g.IsSymm)
    (hg0 : 0 < g 0 0) (hgdet : 0 < g.det) (τ : ℍ) (ω12 C : ℝ)
    (hcoord : ∀ v : Fin 2 → ℝ,
      (∑ i : Fin 2, ∑ j : Fin 2, g i j * v i * v j) =
        g 0 0 * Complex.normSq ((v 0 : ℂ) + (τ : ℂ) * (v 1 : ℂ)))
    (hcompat : g = !![0, ω12; -ω12, 0] * flatComplexStruct τ)
    (hchern :
      C = (∫ _ in (0 : ℝ)..(2 * Real.pi), ∫ _ in (0 : ℝ)..(2 * Real.pi), ω12) / Real.pi) :
    τ = flatModularParam g hg0 hgdet ∧ C = 4 * Real.pi * Real.sqrt g.det ∧
      ω12 = flatSymplectic12 C ∧ g = flatKahlerMetric C τ := by
  have hτ := (flatModularParam_unique hsym hg0 hgdet τ).mp hcoord
  have hω := (flatKahler_compatibility_omega12 hsym hg0 hgdet ω12).mp (hτ ▸ hcompat)
  have hint :
      ∫ _ in (0 : ℝ)..(2 * Real.pi), ∫ _ in (0 : ℝ)..(2 * Real.pi), ω12 =
        4 * Real.pi ^ 2 * ω12 := by
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  have hC : C = 4 * Real.pi * Real.sqrt g.det := by
    rw [hchern, hint, hω]; field_simp [Real.pi_ne_zero]
  have hωC : ω12 = flatSymplectic12 C := by
    rw [flatSymplectic12_apply, hC, hω]; field_simp [Real.pi_ne_zero]
  have hsdet : Real.sqrt g.det ≠ 0 := (Real.sqrt_pos.mpr hgdet).ne'
  have hg00 : g 0 0 = C / (4 * Real.pi * τ.im) := by
    rw [hC, hτ, flatModularParam_im]; field_simp [Real.pi_ne_zero, hsdet, hg0.ne']
  have hnorm : Complex.normSq (τ : ℂ) = g 1 1 / g 0 0 := hτ ▸ normSq_flatModularParam hsym hg0 hgdet
  have hre : τ.re = g 0 1 / g 0 0 := by rw [hτ, flatModularParam_re]
  have hg : g = flatKahlerMetric C τ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [flatKahlerMetric_apply, ← hg00, hre, hnorm, symm_10 hsym, mul_div_cancel₀ _ hg0.ne']
  exact ⟨hτ, hC, hωC, hg⟩

/-- Coordinate wedge identity `(C/(4π)) (1/(τ̄ - τ)) dz ∧ d\bar z = (C/(4π)) dk₁ ∧ dk₂`. -/
theorem flatSymplectic_dz_wedge_dzBar (C : ℝ) (τ : ℍ) :
    ((C / (4 * Real.pi) : ℝ) : ℂ) * (star (τ : ℂ) - (τ : ℂ))⁻¹ *
        ((1 : ℂ) * star (τ : ℂ) - (τ : ℂ) * 1) = ((flatSymplectic12 C : ℝ) : ℂ) := by
  have hne : star (τ : ℂ) - (τ : ℂ) ≠ 0 := by
    intro h; have him := congr_arg Complex.im h
    simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im,
      UpperHalfPlane.coe_im] at him
    linarith [τ.im_pos]
  rw [flatSymplectic12_apply, show (1 : ℂ) * star (τ : ℂ) - (τ : ℂ) * 1 = star (τ : ℂ) - (τ : ℂ) by
    ring, mul_assoc, inv_mul_cancel₀ hne, mul_one]

/-! ### 2. Pre-Quantum Fiber Metric `h_*`, Kähler Potential `K`, and Chern Curvature -/

/-- Flat pre-quantum Hermitian fiber metric `h_*(k) = exp(-(C/(2π)) Im(τ) k₂²)`
(Eq. `eq:hstar`). -/
def hStar (C : ℝ) (τ : ℍ) (k : Fin 2 → ℝ) : ℝ :=
  Real.exp (-(C / (2 * Real.pi)) * τ.im * (k 1) ^ 2)

theorem hStar_apply (C : ℝ) (τ : ℍ) (k : Fin 2 → ℝ) :
    hStar C τ k = Real.exp (-(C / (2 * Real.pi)) * τ.im * (k 1) ^ 2) := by unfold hStar; rfl

theorem hStar_pos (C : ℝ) (τ : ℍ) (k : Fin 2 → ℝ) : 0 < hStar C τ k := Real.exp_pos _

theorem hStar_pow_eq (C : ℝ) (τ : ℍ) (p : ℕ) (k : Fin 2 → ℝ) :
    (hStar C τ k) ^ p = Real.exp (-((p : ℝ) * C / (2 * Real.pi)) * τ.im * (k 1) ^ 2) := by
  rw [hStar_apply, ← Real.exp_nat_mul]; congr 1; ring

/-- Complex-coordinate form of `h_*` in Eq. `eq:hstar`. -/
theorem hStar_eq_complex_exp (C : ℝ) (τ : ℍ) (k : Fin 2 → ℝ) :
    ((hStar C τ k : ℝ) : ℂ) = Complex.exp
      (((C / (4 * Real.pi) : ℝ) : ℂ) * (Complex.I / ((τ : ℂ) - star (τ : ℂ))) *
        (toComplexCoord τ k - star (toComplexCoord τ k)) ^ 2) := by
  have him : τ.im ≠ 0 := τ.im_pos.ne'
  have htau : (τ : ℂ) - star (τ : ℂ) = 2 * Complex.I * (τ.im : ℂ) := by
    apply Complex.ext <;> simp [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; ring
  have hz : toComplexCoord τ k - star (toComplexCoord τ k) =
      2 * Complex.I * (τ.im : ℂ) * (k 1 : ℂ) := by
    apply Complex.ext <;> simp [toComplexCoord_apply, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im]; ring
  rw [hStar_apply, Complex.ofReal_exp, htau, hz]
  congr 1; have hI : (2 * Complex.I * (τ.im : ℂ)) ≠ 0 := by simp [Complex.I_ne_zero, him]
  field_simp [hI, Real.pi_ne_zero]; push_cast; ring_nf; simp only [Complex.I_sq]; ring

/-- Kähler potential `K = -(1/2) log h_*` for the flat Kähler metric. -/
def kahlerPotential (C : ℝ) (τ : ℍ) (k : Fin 2 → ℝ) : ℝ := -(1 / 2 : ℝ) * Real.log (hStar C τ k)

theorem kahlerPotential_apply (C : ℝ) (τ : ℍ) (k : Fin 2 → ℝ) :
    kahlerPotential C τ k = -(1 / 2 : ℝ) * Real.log (hStar C τ k) := by unfold kahlerPotential; rfl

theorem kahlerPotential_eq (C : ℝ) (τ : ℍ) (k : Fin 2 → ℝ) :
    kahlerPotential C τ k = (C / (4 * Real.pi)) * τ.im * (k 1) ^ 2 := by
  rw [kahlerPotential_apply, hStar_apply, Real.log_exp]; ring

theorem hStar_eq_exp_neg_two_kahlerPotential (C : ℝ) (τ : ℍ) (k : Fin 2 → ℝ) :
    hStar C τ k = Real.exp (-2 * kahlerPotential C τ k) := by
  rw [kahlerPotential_eq, hStar_apply]; congr 1; ring

/-- Wirtinger derivative `∂_z f` in complex coordinate `z = k₀ + τ k₁`. -/
def dDz (τ : ℍ) (f : (Fin 2 → ℝ) → ℂ) (k : Fin 2 → ℝ) : ℂ :=
  TauCeti.wirtingerDeriv (f ∘ (complexCoordEquiv τ).symm) (toComplexCoord τ k) 1

theorem dDz_apply (τ : ℍ) (f : (Fin 2 → ℝ) → ℂ) (k : Fin 2 → ℝ) :
    dDz τ f k = TauCeti.wirtingerDeriv (f ∘ (complexCoordEquiv τ).symm) (toComplexCoord τ k) 1 := by
  unfold dDz; rfl

/-- Conjugate Wirtinger derivative `∂_{\bar z} f` in complex coordinate `z = k₀ + τ k₁`. -/
def dDzBar (τ : ℍ) (f : (Fin 2 → ℝ) → ℂ) (k : Fin 2 → ℝ) : ℂ :=
  TauCeti.conjWirtingerDeriv (f ∘ (complexCoordEquiv τ).symm) (toComplexCoord τ k) 1

theorem dDzBar_apply (τ : ℍ) (f : (Fin 2 → ℝ) → ℂ) (k : Fin 2 → ℝ) :
    dDzBar τ f k =
      TauCeti.conjWirtingerDeriv (f ∘ (complexCoordEquiv τ).symm) (toComplexCoord τ k) 1 := by
  unfold dDzBar; rfl

/-- Mixed second-order Wirtinger derivative `∂_z ∂_{\bar z} φ` of a real-valued function `φ`. -/
def ddbarCoeff (τ : ℍ) (φ : (Fin 2 → ℝ) → ℝ) (k : Fin 2 → ℝ) : ℂ :=
  dDz τ (dDzBar τ (fun x ↦ (φ x : ℂ))) k

theorem ddbarCoeff_apply (τ : ℍ) (φ : (Fin 2 → ℝ) → ℝ) (k : Fin 2 → ℝ) :
    ddbarCoeff τ φ k = dDz τ (dDzBar τ (fun x ↦ (φ x : ℂ))) k := by unfold ddbarCoeff; rfl

private lemma fromComplexCoord_one (τ : ℍ) : fromComplexCoord τ (1 : ℂ) = Pi.single 0 1 := by
  ext i; fin_cases i <;> simp [fromComplexCoord_apply]

private lemma fromComplexCoord_I (τ : ℍ) :
    fromComplexCoord τ Complex.I =
      (-(τ.re / τ.im)) • Pi.single 0 1 + (1 / τ.im) • Pi.single 1 1 := by
  ext i; fin_cases i <;> simp [fromComplexCoord_apply]

private lemma contDiffAt_two_fderiv_diff {f : (Fin 2 → ℝ) → ℝ} {k : Fin 2 → ℝ}
    (hf : ContDiffAt ℝ 2 f k) : DifferentiableAt ℝ (fderiv ℝ f) k :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero

private lemma fderiv_comp_equiv_symm (τ : ℍ) (f : (Fin 2 → ℝ) → ℂ) (k : Fin 2 → ℝ) (v : ℂ) :
    fderiv ℝ (f ∘ (complexCoordEquiv τ).symm) (toComplexCoord τ k) v =
      fderiv ℝ f k (fromComplexCoord τ v) := by
  let e := complexCoordEquiv τ
  change fderiv ℝ (f ∘ e.symm) (e k) v = fderiv ℝ f k (e.symm v)
  by_cases hf : DifferentiableAt ℝ f k
  · have hcomp : fderiv ℝ (f ∘ e.symm) (e k) =
        (fderiv ℝ f k).comp (e.symm : ℂ →L[ℝ] Fin 2 → ℝ) :=
      (fderiv_comp (e k) (by simpa using hf) e.symm.differentiableAt).trans
        (by simp [ContinuousLinearEquiv.fderiv])
    simpa using DFunLike.congr_fun hcomp v
  · have hnf : ¬ DifferentiableAt ℝ (f ∘ e.symm) (e k) := fun hc ↦ hf <| by
      rw [show f = (f ∘ e.symm) ∘ e by ext x; simp]; exact hc.comp k e.differentiableAt
    rw [fderiv_zero_of_not_differentiableAt hnf, fderiv_zero_of_not_differentiableAt hf]; simp

/-- Explicit real-coordinate formula `∂_z f = (-i / (2 Im τ)) (∂_{k₂} f - τ̄ ∂_{k₁} f)`. -/
theorem dDz_eq_fderiv (τ : ℍ) (f : (Fin 2 → ℝ) → ℂ) (k : Fin 2 → ℝ) :
    dDz τ f k = (-Complex.I / (2 * (τ.im : ℂ))) *
      (fderiv ℝ f k (Pi.single 1 1) - star (τ : ℂ) * fderiv ℝ f k (Pi.single 0 1)) := by
  have him : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ.im_pos.ne'
  rw [dDz_apply, TauCeti.wirtingerDeriv_apply]
  simp only [smul_eq_mul, mul_one, fderiv_comp_equiv_symm, fromComplexCoord_one,
    fromComplexCoord_I, map_add, map_smul, Complex.real_smul]
  have hstar : star (τ : ℂ) = (τ.re : ℂ) - Complex.I * (τ.im : ℂ) := by
    apply Complex.ext <;> simp [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  rw [hstar]; push_cast; field_simp [him]; ring_nf; simp only [Complex.I_sq]; ring

/-- Explicit real-coordinate formula `∂_{\bar z} f = (i / (2 Im τ)) (∂_{k₂} f - τ ∂_{k₁} f)`. -/
theorem dDzBar_eq_fderiv (τ : ℍ) (f : (Fin 2 → ℝ) → ℂ) (k : Fin 2 → ℝ) :
    dDzBar τ f k = (Complex.I / (2 * (τ.im : ℂ))) *
      (fderiv ℝ f k (Pi.single 1 1) - (τ : ℂ) * fderiv ℝ f k (Pi.single 0 1)) := by
  have him : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ.im_pos.ne'
  rw [dDzBar_apply, TauCeti.conjWirtingerDeriv_apply]
  simp only [smul_eq_mul, mul_one, fderiv_comp_equiv_symm, fromComplexCoord_one,
    fromComplexCoord_I, map_add, map_smul, Complex.real_smul]
  have htau : (τ : ℂ) = (τ.re : ℂ) + Complex.I * (τ.im : ℂ) := by
    apply Complex.ext <;> simp [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  conv_rhs => rw [htau]
  push_cast; field_simp [him]; ring_nf; simp only [Complex.I_sq]; ring

/-- Real-coordinate second-derivative formula for `∂_z ∂_{\bar z} φ`:
`ddbarCoeff τ φ k = (1 / (4 Im(τ)²)) (|τ|² ∂₀₀² φ - 2 Re(τ) ∂₀₁² φ + ∂₁₁² φ)`. -/
theorem ddbarCoeff_eq_secondDeriv (τ : ℍ) {φ : (Fin 2 → ℝ) → ℝ} {k : Fin 2 → ℝ}
    (hφ : ContDiffAt ℝ 2 φ k) :
    ddbarCoeff τ φ k = ((1 / (4 * τ.im ^ 2) : ℝ) : ℂ) *
      ((Complex.normSq (τ : ℂ) : ℂ) *
          ((fderiv ℝ (fderiv ℝ φ) k (Pi.single 0 1) (Pi.single 0 1) : ℝ) : ℂ) -
        2 * (τ.re : ℂ) *
          ((fderiv ℝ (fderiv ℝ φ) k (Pi.single 0 1) (Pi.single 1 1) : ℝ) : ℂ) +
        ((fderiv ℝ (fderiv ℝ φ) k (Pi.single 1 1) (Pi.single 1 1) : ℝ) : ℂ)) := by
  have hφ' := contDiffAt_two_fderiv_diff hφ
  have hsym := (hφ.isSymmSndFDerivAt (by simp)).eq (Pi.single 1 1) (Pi.single 0 1)
  have hD (v w : Fin 2 → ℝ) : fderiv ℝ (fun x ↦ (fderiv ℝ φ x v : ℂ)) k w =
      ((fderiv ℝ (fderiv ℝ φ) k w v : ℝ) : ℂ) :=
    DFunLike.congr_fun
      ((Complex.ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ v)).hasFDerivAt.comp k
        hφ'.hasFDerivAt).fderiv w
  have hdiff_v (v : Fin 2 → ℝ) : DifferentiableAt ℝ (fun x ↦ (fderiv ℝ φ x v : ℂ)) k :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ v)).differentiableAt.comp k hφ'
  have hofReal (x v : Fin 2 → ℝ) :
      fderiv ℝ (fun y ↦ (φ y : ℂ)) x v = ((fderiv ℝ φ x v : ℝ) : ℂ) := by
    by_cases hdx : DifferentiableAt ℝ φ x
    · exact DFunLike.congr_fun (Complex.ofRealCLM.hasFDerivAt.comp x hdx.hasFDerivAt).fderiv v
    · have hnd : ¬ DifferentiableAt ℝ (fun y ↦ (φ y : ℂ)) x := fun hc ↦ hdx <| by
        rw [show φ = fun y ↦ ((φ y : ℂ)).re by ext y; simp]
        exact Complex.reCLM.differentiableAt.comp x hc
      rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hdx]; simp
  have hbar_eq : dDzBar τ (fun x ↦ (φ x : ℂ)) =
      fun x ↦ (Complex.I / (2 * (τ.im : ℂ))) *
        (((fderiv ℝ φ x (Pi.single 1 1) : ℝ) : ℂ) -
          (τ : ℂ) * ((fderiv ℝ φ x (Pi.single 0 1) : ℝ) : ℂ)) := by
    ext x; rw [dDzBar_eq_fderiv, hofReal, hofReal]
  have hbar_fderiv (w : Fin 2 → ℝ) : fderiv ℝ (dDzBar τ (fun x ↦ (φ x : ℂ))) k w =
      (Complex.I / (2 * (τ.im : ℂ))) *
        (((fderiv ℝ (fderiv ℝ φ) k w (Pi.single 1 1) : ℝ) : ℂ) -
          (τ : ℂ) * ((fderiv ℝ (fderiv ℝ φ) k w (Pi.single 0 1) : ℝ) : ℂ)) := by
    have hd := ((hdiff_v (Pi.single 1 1)).hasFDerivAt.fun_sub
      ((hdiff_v (Pi.single 0 1)).hasFDerivAt.const_mul (τ : ℂ))).const_mul
      (Complex.I / (2 * (τ.im : ℂ)))
    rw [hbar_eq, hd.fderiv]; simp only [smul_apply, sub_apply, hD, smul_eq_mul]
  rw [ddbarCoeff_apply, dDz_eq_fderiv, hbar_fderiv (Pi.single 1 1),
    hbar_fderiv (Pi.single 0 1), hsym]
  have him : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ.im_pos.ne'
  have hstar : star (τ : ℂ) = (τ.re : ℂ) - Complex.I * (τ.im : ℂ) := by
    apply Complex.ext <;> simp [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  have htau : (τ : ℂ) = (τ.re : ℂ) + Complex.I * (τ.im : ℂ) := by
    apply Complex.ext <;> simp [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  have hns : (Complex.normSq (τ : ℂ) : ℂ) = (τ.re : ℂ) ^ 2 + (τ.im : ℂ) ^ 2 := by
    simp [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, sq]
  have hI4 : Complex.I ^ 4 = (1 : ℂ) := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by ring
  rw [hns, hstar, htau]; push_cast; field_simp [him]; ring_nf; simp only [Complex.I_sq, hI4]; ring

theorem ddbarCoeff_eq_of_eventuallyEq (τ : ℍ) {φ₁ φ₂ : (Fin 2 → ℝ) → ℝ} {k : Fin 2 → ℝ}
    (h : φ₁ =ᶠ[𝓝 k] φ₂) : ddbarCoeff τ φ₁ k = ddbarCoeff τ φ₂ k := by
  have hmap : Filter.Tendsto (complexCoordEquiv τ).symm (𝓝 (toComplexCoord τ k)) (𝓝 k) := by
    convert (complexCoordEquiv τ).symm.continuous.tendsto (toComplexCoord τ k)
    exact (fromComplexCoord_toComplexCoord τ k).symm
  have heq_z : ((fun x ↦ (φ₁ x : ℂ)) ∘ (complexCoordEquiv τ).symm) =ᶠ[𝓝 (toComplexCoord τ k)]
      ((fun x ↦ (φ₂ x : ℂ)) ∘ (complexCoordEquiv τ).symm) :=
    hmap.eventually (h.fun_comp Complex.ofReal)
  have hbar_z :
      ((dDzBar τ fun x ↦ (φ₁ x : ℂ)) ∘ (complexCoordEquiv τ).symm) =ᶠ[𝓝 (toComplexCoord τ k)]
        ((dDzBar τ fun x ↦ (φ₂ x : ℂ)) ∘ (complexCoordEquiv τ).symm) := by
    filter_upwards [eventually_eventually_nhds.mpr heq_z] with z hz
    have hcw := DFunLike.congr_fun (Filter.EventuallyEq.conjWirtingerDeriv_eq hz) 1
    rw [Function.comp_apply, Function.comp_apply, dDzBar_apply, dDzBar_apply,
      complexCoordEquiv_symm_apply, toComplexCoord_fromComplexCoord]
    exact hcw
  simp only [ddbarCoeff_apply, dDz_apply]
  exact DFunLike.congr_fun (Filter.EventuallyEq.wirtingerDeriv_eq hbar_z) 1

theorem ddbarCoeff_const (τ : ℍ) (c : ℝ) (k : Fin 2 → ℝ) : ddbarCoeff τ (fun _ ↦ c) k = 0 := by
  rw [ddbarCoeff_eq_secondDeriv τ contDiffAt_const]; simp

theorem ddbarCoeff_add (τ : ℍ) {φ₁ φ₂ : (Fin 2 → ℝ) → ℝ} {k : Fin 2 → ℝ}
    (h₁ : ContDiffAt ℝ 2 φ₁ k) (h₂ : ContDiffAt ℝ 2 φ₂ k) :
    ddbarCoeff τ (fun x ↦ φ₁ x + φ₂ x) k = ddbarCoeff τ φ₁ k + ddbarCoeff τ φ₂ k := by
  have h₁' := contDiffAt_two_fderiv_diff h₁; have h₂' := contDiffAt_two_fderiv_diff h₂
  have hd (f : (Fin 2 → ℝ) → ℝ) (hf : ContDiffAt ℝ 2 f k) :
      ∀ᶠ x in 𝓝 k, DifferentiableAt ℝ f x :=
    (hf.eventually (by simp)).mono fun x hx ↦ hx.differentiableAt (by simp)
  have hadd_f : fderiv ℝ (fun x ↦ φ₁ x + φ₂ x) =ᶠ[𝓝 k] fderiv ℝ φ₁ + fderiv ℝ φ₂ := by
    filter_upwards [hd φ₁ h₁, hd φ₂ h₂] with x hx₁ hx₂; exact fderiv_add hx₁ hx₂
  rw [ddbarCoeff_eq_secondDeriv τ (h₁.add h₂), ddbarCoeff_eq_secondDeriv τ h₁,
    ddbarCoeff_eq_secondDeriv τ h₂, hadd_f.fderiv_eq, (h₁'.hasFDerivAt.add h₂'.hasFDerivAt).fderiv]
  simp only [add_apply]; push_cast; ring

theorem ddbarCoeff_smul (τ : ℍ) (c : ℝ) {φ : (Fin 2 → ℝ) → ℝ} {k : Fin 2 → ℝ}
    (hφ : ContDiffAt ℝ 2 φ k) :
    ddbarCoeff τ (fun x ↦ c * φ x) k = (c : ℂ) * ddbarCoeff τ φ k := by
  have hφ' := contDiffAt_two_fderiv_diff hφ
  have hsmul_f : fderiv ℝ (fun x ↦ c * φ x) =ᶠ[𝓝 k] fun x ↦ c • fderiv ℝ φ x := by
    filter_upwards with x
    by_cases hdx : DifferentiableAt ℝ φ x
    · exact fderiv_const_mul hdx c
    · by_cases hc : c = 0
      · subst hc; simp
      · have hnd : ¬ DifferentiableAt ℝ (fun y ↦ c * φ y) x := fun h ↦
          hdx (by simpa [hc] using h.const_mul c⁻¹)
        rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hdx,
          smul_zero]
  have h2 : fderiv ℝ (fun x ↦ c • fderiv ℝ φ x) k = c • fderiv ℝ (fderiv ℝ φ) k :=
    (hφ'.hasFDerivAt.const_smul c).fderiv
  rw [ddbarCoeff_eq_secondDeriv τ (contDiffAt_const.mul hφ), ddbarCoeff_eq_secondDeriv τ hφ,
    hsmul_f.fderiv_eq, h2]
  simp only [smul_apply, smul_eq_mul]; push_cast; ring

theorem ddbarCoeff_log_mul (τ : ℍ) {u v : (Fin 2 → ℝ) → ℝ} {k : Fin 2 → ℝ}
    (hu : ContDiffAt ℝ 2 u k) (hv : ContDiffAt ℝ 2 v k) (hu0 : 0 < u k) (hv0 : 0 < v k) :
    ddbarCoeff τ (fun x ↦ Real.log (u x * v x)) k =
      ddbarCoeff τ (fun x ↦ Real.log (u x)) k + ddbarCoeff τ (fun x ↦ Real.log (v x)) k := by
  have hev : (fun x ↦ Real.log (u x * v x)) =ᶠ[𝓝 k] fun x ↦ Real.log (u x) + Real.log (v x) := by
    filter_upwards [hu.continuousAt.eventually (Ioi_mem_nhds hu0),
      hv.continuousAt.eventually (Ioi_mem_nhds hv0)] with x hxu hxv
    exact Real.log_mul hxu.ne' hxv.ne'
  rw [ddbarCoeff_eq_of_eventuallyEq τ hev]; exact ddbarCoeff_add τ (hu.log hu0.ne') (hv.log hv0.ne')

theorem ddbarCoeff_log_pow (τ : ℍ) (p : ℕ) {u : (Fin 2 → ℝ) → ℝ} {k : Fin 2 → ℝ}
    (hu : ContDiffAt ℝ 2 u k) (hu0 : 0 < u k) :
    ddbarCoeff τ (fun x ↦ Real.log ((u x) ^ p)) k =
      (p : ℂ) * ddbarCoeff τ (fun x ↦ Real.log (u x)) k := by
  have hev : (fun x ↦ Real.log ((u x) ^ p)) =ᶠ[𝓝 k] fun x ↦ (p : ℝ) * Real.log (u x) := by
    filter_upwards with x; exact Real.log_pow (u x) p
  rw [ddbarCoeff_eq_of_eventuallyEq τ hev]
  simpa using ddbarCoeff_smul τ (p : ℝ) (hu.log hu0.ne')

/-- Chern connection `(1, 0)`-coefficient `A_z = ∂_z (log h)`. -/
def chernGaugeFormCoeff (τ : ℍ) (h : (Fin 2 → ℝ) → ℝ) (k : Fin 2 → ℝ) : ℂ :=
  dDz τ (fun x ↦ (Real.log (h x) : ℂ)) k

theorem chernGaugeFormCoeff_apply (τ : ℍ) (h : (Fin 2 → ℝ) → ℝ) (k : Fin 2 → ℝ) :
    chernGaugeFormCoeff τ h k = dDz τ (fun x ↦ (Real.log (h x) : ℂ)) k := by
  unfold chernGaugeFormCoeff; rfl

/-- Curvature `(1, 2)`-component `F₁₂ = (-∂ ∂̄ log h)₁₂ = 2 i Im(τ) ∂_z ∂_{\bar z} log h`. -/
def chernCurvature12 (τ : ℍ) (h : (Fin 2 → ℝ) → ℝ) (k : Fin 2 → ℝ) : ℂ :=
  2 * Complex.I * (τ.im : ℂ) * ddbarCoeff τ (fun x ↦ Real.log (h x)) k

theorem chernCurvature12_apply (τ : ℍ) (h : (Fin 2 → ℝ) → ℝ) (k : Fin 2 → ℝ) :
    chernCurvature12 τ h k =
      2 * Complex.I * (τ.im : ℂ) * ddbarCoeff τ (fun x ↦ Real.log (h x)) k := by
  unfold chernCurvature12; rfl

theorem chernGaugeFormCoeff_hStar (C : ℝ) (τ : ℍ) (k : Fin 2 → ℝ) :
    chernGaugeFormCoeff τ (hStar C τ) k = (Complex.I * (C : ℂ) / (2 * Real.pi)) * (k 1 : ℂ) := by
  have him : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ.im_pos.ne'
  have hlog : (fun x : Fin 2 → ℝ ↦ (Real.log (hStar C τ x) : ℂ)) =
      fun x ↦ -((C / (2 * Real.pi) * τ.im : ℝ) : ℂ) * (x 1 : ℂ) ^ 2 := by
    ext x; simp [hStar_apply, Real.log_exp]
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
  have hf : HasFDerivAt (fun x : Fin 2 → ℝ ↦ -((C / (2 * Real.pi) * τ.im : ℝ) : ℂ) * (x 1 : ℂ) ^ 2)
      (-((C / (2 * Real.pi) * τ.im : ℝ) : ℂ) • ((2 : ℂ) * p1 k ^ (2 - 1)) • p1) k :=
    ((hasDerivAt_pow 2 (p1 k)).comp_hasFDerivAt k (p1.hasFDerivAt (x := k))).const_mul
      (-((C / (2 * Real.pi) * τ.im : ℝ) : ℂ))
  rw [chernGaugeFormCoeff_apply, dDz_eq_fderiv, hlog, hf.fderiv]
  simp only [p1, smul_apply, ContinuousLinearMap.comp_apply, proj_apply, Complex.ofRealCLM_apply,
    smul_eq_mul, Pi.single_apply, Fin.isValue, one_ne_zero, ↓reduceIte, Complex.ofReal_zero,
    mul_zero, sub_zero, Complex.ofReal_one, mul_one]
  push_cast; field_simp [him, Real.pi_ne_zero]

/-- Curvature and symplectic form of `h_*`: `-(i/2) ∂∂̄ log h_* = ω` and
`F₁₂ = -i C / (2π) = -2 i ω₁₂` (Eq. `eq:curvature`). -/
theorem ddbarCoeff_log_hStar_and_curvature (C : ℝ) (τ : ℍ) (k : Fin 2 → ℝ) :
    ddbarCoeff τ (fun x ↦ Real.log (hStar C τ x)) k = -((C / (4 * Real.pi * τ.im) : ℝ) : ℂ) ∧
      (-τ.im * (ddbarCoeff τ (fun x ↦ Real.log (hStar C τ x)) k).re) = flatSymplectic12 C ∧
      chernCurvature12 τ (hStar C τ) k = -2 * Complex.I * (flatSymplectic12 C : ℂ) ∧
      chernCurvature12 τ (hStar C τ) k = -Complex.I * ((C / (2 * Real.pi) : ℝ) : ℂ) := by
  have him : τ.im ≠ 0 := τ.im_pos.ne'
  have hlog : (fun x : Fin 2 → ℝ ↦ Real.log (hStar C τ x)) =
      fun x ↦ -(C / (2 * Real.pi)) * τ.im * (x 1) ^ 2 := by ext x; rw [hStar_apply, Real.log_exp]
  have hcont : ContDiff ℝ 2 (fun x : Fin 2 → ℝ ↦ -(C / (2 * Real.pi)) * τ.im * (x 1) ^ 2) :=
    contDiff_const.mul ((contDiff_apply ℝ (fun _ ↦ ℝ) 1).pow 2)
  have hf1 : fderiv ℝ (fun x : Fin 2 → ℝ ↦ -(C / (2 * Real.pi)) * τ.im * (x 1) ^ 2) =
      fun x ↦ (-(C / Real.pi) * τ.im * x 1) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) := by
    ext x v
    have hp := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
      (x := x)).pow 2 |>.const_mul (-(C / (2 * Real.pi)) * τ.im)
    change fderiv ℝ (fun y : Fin 2 → ℝ ↦ -(C / (2 * Real.pi)) * τ.im *
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 y) ^ 2) x v = _
    rw [hp.fderiv]; simp only [smul_apply, proj_apply, smul_eq_mul]; ring
  have hf2 (u v : Fin 2 → ℝ) :
      fderiv ℝ (fun x ↦ (-(C / Real.pi) * τ.im * x 1) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)) k u v =
        -(C / Real.pi) * τ.im * u 1 * v 1 := by
    let l : (Fin 2 → ℝ) →L[ℝ] ((Fin 2 → ℝ) →L[ℝ] ℝ) := ContinuousLinearMap.smulRight
      ((-(C / Real.pi) * τ.im) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1))
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
    have hlin : (fun x : Fin 2 → ℝ ↦ (-(C / Real.pi) * τ.im * x 1) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)) = l := by
      ext x w; simp [l]
    rw [hlin, l.fderiv]; simp [l]
  have hdd : ddbarCoeff τ (fun x ↦ Real.log (hStar C τ x)) k =
      -((C / (4 * Real.pi * τ.im) : ℝ) : ℂ) := by
    rw [hlog, ddbarCoeff_eq_secondDeriv τ hcont.contDiffAt, hf1]
    simp only [hf2, Pi.single_apply, Fin.isValue, one_ne_zero, ↓reduceIte, mul_zero,
      mul_one, sub_self, Complex.ofReal_zero, zero_add]
    push_cast; field_simp [him, Real.pi_ne_zero]
  refine ⟨hdd, ?_, ?_, ?_⟩
  · rw [hdd, flatSymplectic12_apply]; norm_cast; field_simp [him]
  · rw [chernCurvature12_apply, hdd, flatSymplectic12_apply]
    push_cast; field_simp [him, Real.pi_ne_zero]
  · rw [chernCurvature12_apply, hdd]; push_cast; field_simp [him, Real.pi_ne_zero]; ring

theorem hStar_chernNumber (C : ℝ) (τ : ℍ) :
    (∫ k₁ in (0 : ℝ)..(2 * Real.pi), ∫ k₂ in (0 : ℝ)..(2 * Real.pi),
      (Complex.I * chernCurvature12 τ (hStar C τ) ![k₁, k₂]) / (2 * Real.pi)) = (C : ℂ) := by
  simp_rw [(ddbarCoeff_log_hStar_and_curvature C τ _).2.2.2]
  simp only [intervalIntegral.integral_const, sub_zero, Complex.real_smul]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [hpi]; ring_nf; simp only [Complex.I_sq]; ring

/-! ### 3. Holomorphic Multipliers, Bundle Sections, and Projective Maps -/

/-- Reciprocal lattice shift `2π m + 2π n τ` in `ℂ` for `G = (m, n) ∈ ℤ × ℤ`. -/
def latticeShift (τ : ℍ) (G : ℤ × ℤ) : ℂ :=
  2 * Real.pi * (G.1 : ℂ) + 2 * Real.pi * (G.2 : ℂ) * (τ : ℂ)

theorem latticeShift_apply (τ : ℍ) (G : ℤ × ℤ) :
    latticeShift τ G = 2 * Real.pi * (G.1 : ℂ) + 2 * Real.pi * (G.2 : ℂ) * (τ : ℂ) := by
  unfold latticeShift; rfl

/-- System of holomorphic multipliers `{e_G(z)}` satisfying the 1-cocycle law (Eq. `376`). -/
def IsHolomorphicMultiplier (τ : ℍ) (e : ℤ × ℤ → ℂ → ℂ) : Prop :=
  (∀ G : ℤ × ℤ, Differentiable ℂ (e G)) ∧
  (∀ (G : ℤ × ℤ) (z : ℂ), e G z ≠ 0) ∧
  (∀ (G G' : ℤ × ℤ) (z : ℂ), e (G + G') z = e G' (z + latticeShift τ G) * e G z)

theorem isHolomorphicMultiplier_iff (τ : ℍ) (e : ℤ × ℤ → ℂ → ℂ) :
    IsHolomorphicMultiplier τ e ↔
      (∀ G : ℤ × ℤ, Differentiable ℂ (e G)) ∧
      (∀ (G : ℤ × ℤ) (z : ℂ), e G z ≠ 0) ∧
      (∀ (G G' : ℤ × ℤ) (z : ℂ), e (G + G') z = e G' (z + latticeShift τ G) * e G z) := by
  rw [IsHolomorphicMultiplier]

/-- Global holomorphic section `a : ℂ → ℂ` for `{e_G(z)}` (Eq. `eq: transformation rules`). -/
def IsBundleSection (τ : ℍ) (e : ℤ × ℤ → ℂ → ℂ) (a : ℂ → ℂ) : Prop :=
  Differentiable ℂ a ∧ ∀ (G : ℤ × ℤ) (z : ℂ), a (z + latticeShift τ G) = e G z * a z

theorem isBundleSection_iff (τ : ℍ) (e : ℤ × ℤ → ℂ → ℂ) (a : ℂ → ℂ) :
    IsBundleSection τ e a ↔
      Differentiable ℂ a ∧ ∀ (G : ℤ × ℤ) (z : ℂ), a (z + latticeShift τ G) = e G z * a z := by
  rw [IsBundleSection]

theorem IsHolomorphicMultiplier.mul {τ : ℍ} {e₁ e₂ : ℤ × ℤ → ℂ → ℂ}
    (h₁ : IsHolomorphicMultiplier τ e₁) (h₂ : IsHolomorphicMultiplier τ e₂) :
    IsHolomorphicMultiplier τ (fun G z ↦ e₁ G z * e₂ G z) := by
  rw [isHolomorphicMultiplier_iff] at h₁ h₂ ⊢
  exact ⟨fun G ↦ (h₁.1 G).mul (h₂.1 G), fun G z ↦ mul_ne_zero (h₁.2.1 G z) (h₂.2.1 G z),
    fun G G' z ↦ by rw [h₁.2.2 G G' z, h₂.2.2 G G' z]; ring⟩

theorem IsHolomorphicMultiplier.pow {τ : ℍ} {e : ℤ × ℤ → ℂ → ℂ}
    (he : IsHolomorphicMultiplier τ e) (p : ℕ) :
    IsHolomorphicMultiplier τ (fun G z ↦ (e G z) ^ p) := by
  rw [isHolomorphicMultiplier_iff] at he ⊢
  exact ⟨fun G ↦ (he.1 G).pow p, fun G z ↦ pow_ne_zero p (he.2.1 G z),
    fun G G' z ↦ by rw [he.2.2 G G' z, mul_pow]⟩

theorem IsBundleSection.add {τ : ℍ} {e : ℤ × ℤ → ℂ → ℂ} {a b : ℂ → ℂ}
    (ha : IsBundleSection τ e a) (hb : IsBundleSection τ e b) :
    IsBundleSection τ e (fun z ↦ a z + b z) := by
  rw [isBundleSection_iff] at ha hb ⊢
  exact ⟨ha.1.add hb.1, fun G z ↦ by rw [ha.2 G z, hb.2 G z, mul_add]⟩

theorem IsBundleSection.smul {τ : ℍ} {e : ℤ × ℤ → ℂ → ℂ} {a : ℂ → ℂ}
    (c : ℂ) (ha : IsBundleSection τ e a) : IsBundleSection τ e (fun z ↦ c * a z) := by
  rw [isBundleSection_iff] at ha ⊢
  exact ⟨ha.1.const_mul c, fun G z ↦ by rw [ha.2 G z]; ring⟩

theorem IsBundleSection.mul {τ : ℍ} {e₁ e₂ : ℤ × ℤ → ℂ → ℂ} {a₁ a₂ : ℂ → ℂ}
    (h₁ : IsBundleSection τ e₁ a₁) (h₂ : IsBundleSection τ e₂ a₂) :
    IsBundleSection τ (fun G z ↦ e₁ G z * e₂ G z) (fun z ↦ a₁ z * a₂ z) := by
  rw [isBundleSection_iff] at h₁ h₂ ⊢
  exact ⟨h₁.1.mul h₂.1, fun G z ↦ by rw [h₁.2 G z, h₂.2 G z]; ring⟩

/-- Projective well-definedness (Eq. `381`):
`[a₁(z + G) : ... : aₙ(z + G)] = [a₁(z) : ... : aₙ(z)]`. -/
theorem IsBundleSection.projectiveMap_periodic {n : ℕ} {τ : ℍ} {e : ℤ × ℤ → ℂ → ℂ}
    (he : ∀ (G : ℤ × ℤ) (z : ℂ), e G z ≠ 0) {a : Fin n → ℂ → ℂ}
    (ha : ∀ j : Fin n, IsBundleSection τ e (a j)) (G : ℤ × ℤ) (z : ℂ)
    (hz : (fun j ↦ a j z) ≠ 0) :
    (fun j ↦ a j (z + latticeShift τ G)) ≠ 0 ∧
      ∀ hz' : (fun j ↦ a j (z + latticeShift τ G)) ≠ 0,
        Projectivization.mk ℂ (fun j ↦ a j (z + latticeShift τ G)) hz' =
          Projectivization.mk ℂ (fun j ↦ a j z) hz := by
  have hshift : (fun j ↦ a j (z + latticeShift τ G)) = e G z • (fun j ↦ a j z) := by
    ext j; simp only [Pi.smul_apply, smul_eq_mul]
    exact ((isBundleSection_iff _ _ _).mp (ha j)).2 G z
  have hne : (fun j ↦ a j (z + latticeShift τ G)) ≠ 0 := by
    rw [hshift]; exact smul_ne_zero (he G z) hz
  refine ⟨hne, fun hz' ↦ ?_⟩
  rw [Projectivization.mk_eq_mk_iff]
  exact ⟨Units.mk0 _ (he G z), by simpa [Units.smul_def] using hshift.symm⟩

/-- Pointwise Hermitian pairing `h(k) \bar a₁(z) a₂(z)` is strictly `2π`-biperiodic. -/
theorem IsBundleSection.hermitianPair_periodic {τ : ℍ} {e : ℤ × ℤ → ℂ → ℂ}
    {h : (Fin 2 → ℝ) → ℝ}
    (hh : ∀ (G : ℤ × ℤ) (k : Fin 2 → ℝ),
      h (fun i ↦ k i + 2 * Real.pi * if i = 0 then (G.1 : ℝ) else (G.2 : ℝ)) =
        (Complex.normSq (e G (toComplexCoord τ k)))⁻¹ * h k)
    {a₁ a₂ : ℂ → ℂ} (h₁ : IsBundleSection τ e a₁) (h₂ : IsBundleSection τ e a₂)
    (he : ∀ (G : ℤ × ℤ) (z : ℂ), e G z ≠ 0) (G : ℤ × ℤ) (k : Fin 2 → ℝ) :
    let k' : Fin 2 → ℝ := fun i ↦ k i + 2 * Real.pi * if i = 0 then (G.1 : ℝ) else (G.2 : ℝ)
    ((h k' : ℝ) : ℂ) * star (a₁ (toComplexCoord τ k')) * a₂ (toComplexCoord τ k') =
      ((h k : ℝ) : ℂ) * star (a₁ (toComplexCoord τ k)) * a₂ (toComplexCoord τ k) := by
  intro k'
  have hk' : toComplexCoord τ k' = toComplexCoord τ k + latticeShift τ G := by
    simp [k', toComplexCoord_apply, latticeShift_apply]; ring
  rw [hh G k, hk', ((isBundleSection_iff _ _ _).mp h₁).2 G _,
    ((isBundleSection_iff _ _ _).mp h₂).2 G _]
  set z := toComplexCoord τ k
  have hez : e G z ≠ 0 := he G z
  have hns : (Complex.normSq (e G z) : ℂ) = e G z * star (e G z) := by
    rw [Complex.star_def, Complex.mul_conj]
  rw [Complex.ofReal_mul, Complex.ofReal_inv, hns, star_mul]
  field_simp [hez, star_ne_zero.mpr hez]

/-- Canonical holomorphic multiplier `e_G(z) = exp(-π i τ p G₂² - i G₂ p z)` for `L^{⊗ p}`. -/
def canonicalBundleMultiplier (p : ℕ+) (τ : ℍ) (G : ℤ × ℤ) (z : ℂ) : ℂ :=
  Complex.exp (-Real.pi * Complex.I * (τ : ℂ) * (p : ℂ) * (G.2 : ℂ) ^ 2 -
    Complex.I * (G.2 : ℂ) * (p : ℂ) * z)

theorem canonicalBundleMultiplier_apply (p : ℕ+) (τ : ℍ) (G : ℤ × ℤ) (z : ℂ) :
    canonicalBundleMultiplier p τ G z =
      Complex.exp (-Real.pi * Complex.I * (τ : ℂ) * (p : ℂ) * (G.2 : ℂ) ^ 2 -
        Complex.I * (G.2 : ℂ) * (p : ℂ) * z) := by unfold canonicalBundleMultiplier; rfl

theorem isHolomorphicMultiplier_canonicalBundleMultiplier (p : ℕ+) (τ : ℍ) :
    IsHolomorphicMultiplier τ (canonicalBundleMultiplier p τ) := by
  rw [isHolomorphicMultiplier_iff]
  refine ⟨fun G ↦ ?_,
    fun G z ↦ by rw [canonicalBundleMultiplier_apply]; exact Complex.exp_ne_zero _, ?_⟩
  · have hlin : Differentiable ℂ (fun z : ℂ ↦
        -Real.pi * Complex.I * (τ : ℂ) * (p : ℂ) * (G.2 : ℂ) ^ 2 -
          Complex.I * (G.2 : ℂ) * (p : ℂ) * z) :=
      differentiable_const _ |>.sub (differentiable_id.const_mul _)
    unfold canonicalBundleMultiplier; exact hlin.cexp
  · intro G G' z
    simp only [canonicalBundleMultiplier_apply, latticeShift_apply, Prod.snd_add, Int.cast_add,
      ← Complex.exp_add]
    have hexp :
        (-Real.pi * Complex.I * (τ : ℂ) * (p : ℂ) * ((G.2 : ℂ) + (G'.2 : ℂ)) ^ 2 -
            Complex.I * ((G.2 : ℂ) + (G'.2 : ℂ)) * (p : ℂ) * z) =
          ((-Real.pi * Complex.I * (τ : ℂ) * (p : ℂ) * (G'.2 : ℂ) ^ 2 -
              Complex.I * (G'.2 : ℂ) * (p : ℂ) *
                (z + (2 * Real.pi * (G.1 : ℂ) + 2 * Real.pi * (G.2 : ℂ) * (τ : ℂ)))) +
            (-Real.pi * Complex.I * (τ : ℂ) * (p : ℂ) * (G.2 : ℂ) ^ 2 -
              Complex.I * (G.2 : ℂ) * (p : ℂ) * z)) +
            ((G'.2 * (p : ℤ) * G.1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Every `thetaBasisSection p j τ` is a global holomorphic section for
`canonicalBundleMultiplier`. -/
theorem isBundleSection_thetaBasisSection (p : ℕ+) (j : ℕ) (τ : ℍ) :
    IsBundleSection τ (canonicalBundleMultiplier p τ) (fun z ↦ thetaBasisSection p j τ z) := by
  rw [isBundleSection_iff]
  refine ⟨?_, fun G z ↦ ?_⟩
  · let pτ : ℍ := ⟨(p : ℂ) * (τ : ℂ), by
      simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr p.pos) τ.im_pos⟩
    have hcomp : (fun z ↦ thetaBasisSection p j τ z) =
        fun z ↦ thetaChar ((j : ℝ) / (p : ℝ)) 0 ((p : ℂ) * z / (2 * Real.pi)) pτ := by
      ext z; rw [thetaBasisSection_apply]
    rw [hcomp]
    exact (differentiable_thetaChar ((j : ℝ) / (p : ℝ)) 0 pτ).comp
      ((differentiable_id.const_mul _).div_const _)
  · simpa [latticeShift_apply, canonicalBundleMultiplier_apply, add_assoc] using
      thetaBasisSection_quasiPeriodic p j τ z G.1 G.2

theorem hStar_pow_multiplier_law (p : ℕ+) (τ : ℍ) (G : ℤ × ℤ) (k : Fin 2 → ℝ) :
    (hStar 1 τ (fun i ↦ k i + 2 * Real.pi * if i = 0 then (G.1 : ℝ) else (G.2 : ℝ))) ^ (p : ℕ) =
      (Complex.normSq (canonicalBundleMultiplier p τ G (toComplexCoord τ k)))⁻¹ *
        (hStar 1 τ k) ^ (p : ℕ) := by
  rw [hStar_pow_eq, hStar_pow_eq, canonicalBundleMultiplier_apply, Complex.normSq_eq_norm_sq,
    Complex.norm_exp, ← Real.exp_nat_mul]
  have hre : (-Real.pi * Complex.I * (τ : ℂ) * (p : ℂ) * (G.2 : ℂ) ^ 2 -
        Complex.I * (G.2 : ℂ) * (p : ℂ) * toComplexCoord τ k).re =
      Real.pi * (p : ℝ) * τ.im * (G.2 : ℝ) ^ 2 + (p : ℝ) * τ.im * (G.2 : ℝ) * k 1 := by
    simp only [toComplexCoord_apply, sq, Complex.sub_re, Complex.mul_re, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
      mul_one, zero_sub, zero_mul, sub_zero, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
      Complex.add_re, Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      Complex.natCast_re, Complex.natCast_im]
    ring
  rw [hre, ← Real.exp_neg, ← Real.exp_add]
  congr 1; simp only [Nat.cast_ofNat, Fin.isValue, one_ne_zero, ↓reduceIte, mul_one]
  field_simp [Real.pi_ne_zero]; ring

/-! ### 4. Pullback Fubini–Study Form and Bergman Kernel Definitions -/

/-- Squared Euclidean norm `∑_j |a_j(z)|²`. -/
def sumSqNorm {n : ℕ} (a : Fin n → ℂ → ℂ) (z : ℂ) : ℝ := ∑ j : Fin n, Complex.normSq (a j z)

theorem sumSqNorm_apply {n : ℕ} (a : Fin n → ℂ → ℂ) (z : ℂ) :
    sumSqNorm a z = ∑ j : Fin n, Complex.normSq (a j z) := by unfold sumSqNorm; rfl

theorem sumSqNorm_pos {n : ℕ} {a : Fin n → ℂ → ℂ} {z : ℂ} (hz : ∃ j, a j z ≠ 0) :
    0 < sumSqNorm a z := by
  obtain ⟨j, hj⟩ := hz
  rw [sumSqNorm_apply]
  exact Finset.sum_pos' (fun _ _ ↦ Complex.normSq_nonneg _)
    ⟨j, Finset.mem_univ j, Complex.normSq_pos.mpr hj⟩

/-- Diagonal of the Bergman kernel `B(k) = h(k)^p ∑_j |a_j(z)|²` (Eq. `eq: Bergman kernel`). -/
def bergmanDiag {n : ℕ} (h : (Fin 2 → ℝ) → ℝ) (p : ℕ) (a : Fin n → ℂ → ℂ) (τ : ℍ)
    (k : Fin 2 → ℝ) : ℝ := (h k) ^ p * sumSqNorm a (toComplexCoord τ k)

theorem bergmanDiag_apply {n : ℕ} (h : (Fin 2 → ℝ) → ℝ) (p : ℕ) (a : Fin n → ℂ → ℂ) (τ : ℍ)
    (k : Fin 2 → ℝ) : bergmanDiag h p a τ k = (h k) ^ p * sumSqNorm a (toComplexCoord τ k) := by
  unfold bergmanDiag; rfl

/-- `L²`-inner product `⟨s₁, s₂⟩_{L²} = ∫_{[0,2π]²} h^p \bar a₁ a₂ ω`
(Eq. `eq: L^2 inner product`). -/
def l2SectionInner (h : (Fin 2 → ℝ) → ℝ) (C : ℝ) (p : ℕ) (τ : ℍ) (a₁ a₂ : ℂ → ℂ) : ℂ :=
  ((C / (4 * Real.pi) : ℝ) : ℂ) *
    ∫ k₁ in (0 : ℝ)..(2 * Real.pi), ∫ k₂ in (0 : ℝ)..(2 * Real.pi),
      ((h ![k₁, k₂]) ^ p : ℂ) * star (a₁ (toComplexCoord τ ![k₁, k₂])) *
        a₂ (toComplexCoord τ ![k₁, k₂])

theorem l2SectionInner_apply (h : (Fin 2 → ℝ) → ℝ) (C : ℝ) (p : ℕ) (τ : ℍ) (a₁ a₂ : ℂ → ℂ) :
    l2SectionInner h C p τ a₁ a₂ =
      ((C / (4 * Real.pi) : ℝ) : ℂ) *
        ∫ k₁ in (0 : ℝ)..(2 * Real.pi), ∫ k₂ in (0 : ℝ)..(2 * Real.pi),
          ((h ![k₁, k₂]) ^ p : ℂ) * star (a₁ (toComplexCoord τ ![k₁, k₂])) *
            a₂ (toComplexCoord τ ![k₁, k₂]) := by unfold l2SectionInner; rfl

/-- Pullback Fubini–Study symplectic coefficient `(f^* ω_FS)₁₂ = ((i/2) ∂∂̄ log ∑ |a_j|²)₁₂`. -/
def pullbackFSSymp12 {n : ℕ} (a : Fin n → ℂ → ℂ) (τ : ℍ) (k : Fin 2 → ℝ) : ℝ :=
  τ.im * (ddbarCoeff τ (fun x ↦ Real.log (sumSqNorm a (toComplexCoord τ x))) k).re

theorem pullbackFSSymp12_apply {n : ℕ} (a : Fin n → ℂ → ℂ) (τ : ℍ) (k : Fin 2 → ℝ) :
    pullbackFSSymp12 a τ k =
      τ.im * (ddbarCoeff τ (fun x ↦ Real.log (sumSqNorm a (toComplexCoord τ x))) k).re := by
  unfold pullbackFSSymp12; rfl

/-- Pullback Fubini–Study quantum metric
`g(k) = (∂_z ∂_{\bar z} log ∑ |a_j|²) !![1, τ₁; τ₁, |τ|²]`. -/
def pullbackFSMetric {n : ℕ} (a : Fin n → ℂ → ℂ) (τ : ℍ) (k : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (ddbarCoeff τ (fun x ↦ Real.log (sumSqNorm a (toComplexCoord τ x))) k).re •
    !![1, τ.re; τ.re, Complex.normSq τ]

theorem pullbackFSMetric_apply {n : ℕ} (a : Fin n → ℂ → ℂ) (τ : ℍ) (k : Fin 2 → ℝ)
    (i j : Fin 2) :
    pullbackFSMetric a τ k i j =
      (ddbarCoeff τ (fun x ↦ Real.log (sumSqNorm a (toComplexCoord τ x))) k).re *
        !![1, τ.re; τ.re, Complex.normSq τ] i j := by unfold pullbackFSMetric; rfl

/-- Rank-1 Hermitian projector `P(k) = rankOneHermitianProjector (a(k₁ + τ k₂))`. -/
def holoBandProjector {n : ℕ} (a : Fin n → ℂ → ℂ) (τ : ℍ) (k : Fin 2 → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  TauCeti.rankOneHermitianProjector (fun j ↦ a j (toComplexCoord τ k))

theorem holoBandProjector_apply {n : ℕ} (a : Fin n → ℂ → ℂ) (τ : ℍ) (k : Fin 2 → ℝ) :
    holoBandProjector a τ k =
      TauCeti.rankOneHermitianProjector (fun j ↦ a j (toComplexCoord τ k)) := by
  unfold holoBandProjector; rfl

/-- Holomorphic projective map `k ↦ [a₀(z) : ... : a_d(z)] ∈ ℙ ℂ (Fin (d + 1) → ℂ)`. -/
def holoProjMap {d : ℕ} (a : Fin (d + 1) → ℂ → ℂ)
    (ha_nz : ∀ z : ℂ, (fun j ↦ a j z) ≠ 0) (τ : ℍ) (k : Fin 2 → ℝ) :
    ℙ ℂ (Fin (d + 1) → ℂ) :=
  Projectivization.mk ℂ (fun j ↦ a j (toComplexCoord τ k)) (ha_nz (toComplexCoord τ k))

theorem holoProjMap_apply {d : ℕ} (a : Fin (d + 1) → ℂ → ℂ)
    (ha_nz : ∀ z : ℂ, (fun j ↦ a j z) ≠ 0) (τ : ℍ) (k : Fin 2 → ℝ) :
    holoProjMap a ha_nz τ k =
      Projectivization.mk ℂ (fun j ↦ a j (toComplexCoord τ k)) (ha_nz (toComplexCoord τ k)) := by
  unfold holoProjMap; rfl

theorem holoBandProjector_eq_hermitianProjector {d : ℕ} (a : Fin (d + 1) → ℂ → ℂ)
    (ha_nz : ∀ z : ℂ, (fun j ↦ a j z) ≠ 0) (τ : ℍ) (k : Fin 2 → ℝ) :
    holoBandProjector a τ k = Projectivization.hermitianProjector (holoProjMap a ha_nz τ k) := by
  rw [holoBandProjector_apply, holoProjMap_apply, Projectivization.hermitianProjector_mk]

end
end
end Papers.arxiv_2107_09039
