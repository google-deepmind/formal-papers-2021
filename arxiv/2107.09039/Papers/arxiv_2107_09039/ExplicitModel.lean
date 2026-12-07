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

public import Papers.arxiv_2107_09039.BergmanPrescription
public import Papers.arxiv_2107_09039.ThetaSections
public import TauCeti.Analysis.Contour.Argument.Rectangle.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2107_09039.NoGoTheorem

/-!
# Explicit Theta-Function Model and Properties of Theta Sections

Formalization of Section 6 ("Explicit construction") and Appendix A ("Additional properties of
theta functions") of Mera and Ozawa (`arXiv:2107.09039v2`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Line bundles `L`, `L^{⊗ p}`, Chern connection, and Erratum 2**: explicit holomorphic
   multipliers `explicitBundleLMultiplier`, `explicitBundleLPowMultiplier`, gauge field
   `explicitGaugeFormCoeff p τ k = i p k₂ / (2π)`, gauge cocycle shift `i p n`, curvature
   `-i p / (2π)`, Chern number `p`, and counterexample to the printed `2π i k₂ dz` gauge field.
2. **Explicit theta basis**: `explicitThetaBasis p τ j`, Fourier series expansion,
   quasi-periodicity under `2π m + 2π n τ`, linear independence, and spanning (`dim = p`).
3. **Exact `L²`-orthogonality**: `⟨s_i, s_j⟩_{L²} = (2 p Im τ)^{-1/2} δ_{ij}` and the algebraic
   identity `(1 / √(2 p Im τ))² = i / (p (τ - τ̄))`.
4. **Zero locus and simultaneous non-vanishing**: uniqueness of the zero `(1 + τ')/2` of `θ(·, τ')`
   modulo `ℤ + τ'ℤ` via the rectangle argument principle, exact zero set of
   `thetaBasisSection p j τ`, and simultaneous non-vanishing for every `p ≥ 2`.
5. **Projective map, rank-1 projector, and tight-binding Hamiltonian**: `explicitProjMap`,
   `explicitBandProjector`, double periodicity, and flat-band Hamiltonian `H(k) = I_p - 2 P_p(k)`.
-/

namespace Papers.arxiv_2107_09039

public section
noncomputable section

open ComplexConjugate Finset Matrix Projectivization
open scoped ContDiff LinearAlgebra.Projectivization UpperHalfPlane

/-! ### 1. Line Bundles `L` and `L^{⊗ p}`, Gauge Field, Curvature, and Erratum 2 -/

/-- Holomorphic multiplier `e^L_{2π(m, n)}(z) = exp(-i π τ n² - i n z)` for `L → BZ²`. -/
def explicitBundleLMultiplier (τ : ℍ) (G : ℤ × ℤ) (z : ℂ) : ℂ :=
  Complex.exp (-Real.pi * Complex.I * (τ : ℂ) * (G.2 : ℂ) ^ 2 - Complex.I * (G.2 : ℂ) * z)

theorem explicitBundleLMultiplier_def :
    explicitBundleLMultiplier = fun (τ : ℍ) (G : ℤ × ℤ) (z : ℂ) ↦
      Complex.exp (-Real.pi * Complex.I * (τ : ℂ) * (G.2 : ℂ) ^ 2 -
        Complex.I * (G.2 : ℂ) * z) := by unfold explicitBundleLMultiplier; rfl

@[simp] theorem explicitBundleLMultiplier_apply (τ : ℍ) (G : ℤ × ℤ) (z : ℂ) :
    explicitBundleLMultiplier τ G z =
      Complex.exp (-Real.pi * Complex.I * (τ : ℂ) * (G.2 : ℂ) ^ 2 -
        Complex.I * (G.2 : ℂ) * z) := by unfold explicitBundleLMultiplier; rfl

theorem explicitBundleLMultiplier_eq_paper_form (τ : ℍ) (m n : ℤ) (z : ℂ) :
    explicitBundleLMultiplier τ (m, n) z =
      Complex.exp (-Complex.I * Real.pi * (τ : ℂ) * (n : ℂ) ^ 2 -
        2 * Real.pi * Complex.I * (n : ℂ) * (z / (2 * Real.pi))) := by
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by norm_num [Real.pi_ne_zero]
  rw [explicitBundleLMultiplier_apply]; congr 1; field_simp [hpi]

theorem explicitBundleLMultiplier_eq_canonical (τ : ℍ) (G : ℤ × ℤ) (z : ℂ) :
    explicitBundleLMultiplier τ G z = canonicalBundleMultiplier 1 τ G z := by
  simp [explicitBundleLMultiplier_apply, canonicalBundleMultiplier_apply]

theorem isHolomorphicMultiplier_explicitBundleLMultiplier (τ : ℍ) :
    IsHolomorphicMultiplier τ (explicitBundleLMultiplier τ) := by
  rw [show explicitBundleLMultiplier τ = canonicalBundleMultiplier 1 τ from
    funext fun G ↦ funext (explicitBundleLMultiplier_eq_canonical τ G)]
  exact isHolomorphicMultiplier_canonicalBundleMultiplier 1 τ

/-- Holomorphic multiplier `e^{L^{⊗ p}}_{2π(m, n)}(z) = (e^L_{2π(m, n)}(z))^p` for `L^{⊗ p}`. -/
def explicitBundleLPowMultiplier (p : ℕ+) (τ : ℍ) (G : ℤ × ℤ) (z : ℂ) : ℂ :=
  (explicitBundleLMultiplier τ G z) ^ (p : ℕ)

theorem explicitBundleLPowMultiplier_def :
    explicitBundleLPowMultiplier = fun (p : ℕ+) (τ : ℍ) (G : ℤ × ℤ) (z : ℂ) ↦
      (explicitBundleLMultiplier τ G z) ^ (p : ℕ) := by unfold explicitBundleLPowMultiplier; rfl

@[simp] theorem explicitBundleLPowMultiplier_apply (p : ℕ+) (τ : ℍ) (G : ℤ × ℤ) (z : ℂ) :
    explicitBundleLPowMultiplier p τ G z = (explicitBundleLMultiplier τ G z) ^ (p : ℕ) := by
  unfold explicitBundleLPowMultiplier; rfl

theorem explicitBundleLPowMultiplier_eq_exp (p : ℕ+) (τ : ℍ) (G : ℤ × ℤ) (z : ℂ) :
    explicitBundleLPowMultiplier p τ G z =
      Complex.exp (-Real.pi * Complex.I * (τ : ℂ) * (p : ℂ) * (G.2 : ℂ) ^ 2 -
        Complex.I * (G.2 : ℂ) * (p : ℂ) * z) := by
  rw [explicitBundleLPowMultiplier_apply, explicitBundleLMultiplier_apply, ← Complex.exp_nat_mul]
  congr 1; ring

theorem explicitBundleLPowMultiplier_eq_canonical (p : ℕ+) (τ : ℍ) (G : ℤ × ℤ) (z : ℂ) :
    explicitBundleLPowMultiplier p τ G z = canonicalBundleMultiplier p τ G z := by
  rw [explicitBundleLPowMultiplier_eq_exp, canonicalBundleMultiplier_apply]

theorem isHolomorphicMultiplier_explicitBundleLPowMultiplier (p : ℕ+) (τ : ℍ) :
    IsHolomorphicMultiplier τ (explicitBundleLPowMultiplier p τ) := by
  rw [show explicitBundleLPowMultiplier p τ = canonicalBundleMultiplier p τ from
    funext fun G ↦ funext (explicitBundleLPowMultiplier_eq_canonical p τ G)]
  exact isHolomorphicMultiplier_canonicalBundleMultiplier p τ

/-- Chern connection `(1, 0)`-coefficient `A_{p, z} = ∂_z log(h_*^p)` on `L^{⊗ p}`. -/
def explicitGaugeFormCoeff (p : ℕ+) (τ : ℍ) (k : Fin 2 → ℝ) : ℂ :=
  chernGaugeFormCoeff τ (fun x ↦ (hStar 1 τ x) ^ (p : ℕ)) k

theorem explicitGaugeFormCoeff_def :
    explicitGaugeFormCoeff = fun (p : ℕ+) (τ : ℍ) (k : Fin 2 → ℝ) ↦
      chernGaugeFormCoeff τ (fun x ↦ (hStar 1 τ x) ^ (p : ℕ)) k := by
  unfold explicitGaugeFormCoeff; rfl

@[simp] theorem explicitGaugeFormCoeff_apply (p : ℕ+) (τ : ℍ) (k : Fin 2 → ℝ) :
    explicitGaugeFormCoeff p τ k = chernGaugeFormCoeff τ (fun x ↦ (hStar 1 τ x) ^ (p : ℕ)) k := by
  unfold explicitGaugeFormCoeff; rfl

private lemma hStar_one_pow_eq (p : ℕ+) (τ : ℍ) :
    (fun x : Fin 2 → ℝ ↦ (hStar 1 τ x) ^ (p : ℕ)) = hStar (p : ℝ) τ := by
  ext x; rw [hStar_pow_eq]; simp [hStar_apply]

/-- Explicit formula `A_{p, z}(k) = i p k₂ / (2π)`. -/
theorem explicitGaugeFormCoeff_eq (p : ℕ+) (τ : ℍ) (k : Fin 2 → ℝ) :
    explicitGaugeFormCoeff p τ k = Complex.I * (p : ℂ) * (k 1 : ℂ) / (2 * Real.pi) := by
  rw [explicitGaugeFormCoeff_apply, hStar_one_pow_eq, chernGaugeFormCoeff_hStar]; push_cast; ring

theorem explicitGaugeFormCoeff_eq_mul_one (p : ℕ+) (τ : ℍ) (k : Fin 2 → ℝ) :
    explicitGaugeFormCoeff p τ k = (p : ℂ) * explicitGaugeFormCoeff 1 τ k := by
  rw [explicitGaugeFormCoeff_eq, explicitGaugeFormCoeff_eq]; push_cast; ring

/-- Derivative forms `A_{p, z} = ∂_z log exp(-p τ₂ k₂² / (2π))` and
`A_{p, z} = (-i / (2 τ₂)) ∂_{k₂} [log exp(-p τ₂ k₂² / (2π))]`. -/
theorem explicitGaugeFormCoeff_eq_dDz_and_partial (p : ℕ+) (τ : ℍ) (k : Fin 2 → ℝ) :
    let φ : (Fin 2 → ℝ) → ℝ :=
      fun x ↦ Real.log (Real.exp (-((p : ℝ) * τ.im * (x 1) ^ 2 / (2 * Real.pi))))
    explicitGaugeFormCoeff p τ k = dDz τ (fun x ↦ (φ x : ℂ)) k ∧
      explicitGaugeFormCoeff p τ k =
        (-Complex.I / (2 * (τ.im : ℂ))) * ((fderiv ℝ φ k (Pi.single 1 1) : ℝ) : ℂ) := by
  intro φ
  have hφ : φ = fun x : Fin 2 → ℝ ↦ -((p : ℝ) * τ.im / (2 * Real.pi)) * (x 1) ^ 2 := by
    ext x; dsimp only [φ]; rw [Real.log_exp]; ring
  refine ⟨?_, ?_⟩
  · have hlog : (fun x : Fin 2 → ℝ ↦ (Real.log (hStar (p : ℝ) τ x) : ℂ)) =
        fun x ↦ (φ x : ℂ) := by ext x; rw [hφ, hStar_apply, Real.log_exp]; congr 1; ring
    rw [explicitGaugeFormCoeff_apply, hStar_one_pow_eq, chernGaugeFormCoeff_apply, hlog]
  · let pr1 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
    have hfd : HasFDerivAt φ
        ((-((p : ℝ) * τ.im / (2 * Real.pi))) • ((2 • (pr1 k ^ (2 - 1))) • pr1)) k := by
      rw [hφ]; exact ((pr1.hasFDerivAt (x := k)).pow 2).const_mul _
    rw [explicitGaugeFormCoeff_eq, hfd.fderiv]
    simp only [pr1, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.single_apply, Fin.isValue, ↓reduceIte,
      mul_one]
    push_cast; field_simp [Real.pi_ne_zero, τ.im_pos.ne']

/-- Gauge-cocycle consistency
`A_p(k + 2π(m, n)) - A_p(k) = -(e^{L^{⊗ p}}_G)⁻¹ ∂_z e^{L^{⊗ p}}_G`. -/
theorem explicitGaugeFormCoeff_cocycle (p : ℕ+) (τ : ℍ) (G : ℤ × ℤ) (k : Fin 2 → ℝ) :
    let k' : Fin 2 → ℝ := fun i ↦ k i + 2 * Real.pi * if i = 0 then (G.1 : ℝ) else (G.2 : ℝ)
    explicitGaugeFormCoeff p τ k' - explicitGaugeFormCoeff p τ k =
      Complex.I * (p : ℂ) * (G.2 : ℂ) ∧
    -(explicitBundleLPowMultiplier p τ G (toComplexCoord τ k))⁻¹ *
        deriv (explicitBundleLPowMultiplier p τ G) (toComplexCoord τ k) =
      Complex.I * (p : ℂ) * (G.2 : ℂ) := by
  intro k'; refine ⟨?_, ?_⟩
  · rw [explicitGaugeFormCoeff_eq, explicitGaugeFormCoeff_eq]
    simp only [k', Fin.isValue, one_ne_zero, ↓reduceIte]
    push_cast; field_simp [Real.pi_ne_zero]; ring
  · set z := toComplexCoord τ k
    have hfun : explicitBundleLPowMultiplier p τ G = fun w : ℂ ↦
        Complex.exp (-Real.pi * Complex.I * (τ : ℂ) * (p : ℂ) * (G.2 : ℂ) ^ 2 -
          Complex.I * (G.2 : ℂ) * (p : ℂ) * w) :=
      funext (explicitBundleLPowMultiplier_eq_exp p τ G)
    have hlin : HasDerivAt (fun w : ℂ ↦
        -Real.pi * Complex.I * (τ : ℂ) * (p : ℂ) * (G.2 : ℂ) ^ 2 -
          Complex.I * (G.2 : ℂ) * (p : ℂ) * w) (-Complex.I * (G.2 : ℂ) * (p : ℂ)) z := by
      have h1 : HasDerivAt (fun w : ℂ ↦
          -Real.pi * Complex.I * (τ : ℂ) * (p : ℂ) * (G.2 : ℂ) ^ 2 -
            (Complex.I * (G.2 : ℂ) * (p : ℂ)) * w)
          (-(Complex.I * (G.2 : ℂ) * (p : ℂ) * 1)) z :=
        ((hasDerivAt_id z).const_mul (Complex.I * (G.2 : ℂ) * (p : ℂ))).const_sub _
      convert h1 using 1; ring
    rw [hfun, hlin.cexp.deriv, mul_comm (Complex.exp _) _]; field_simp [Complex.exp_ne_zero _]

/-- Curvature `F_{p, 12} = -i p / (2π)` and first Chern number `deg(L^{⊗ p}) = p`. -/
theorem explicitCurvature_and_chernNumber (p : ℕ+) (τ : ℍ) (k : Fin 2 → ℝ) :
    chernCurvature12 τ (fun x ↦ (hStar 1 τ x) ^ (p : ℕ)) k =
      -Complex.I * ((p : ℝ) / (2 * Real.pi) : ℝ) ∧
    (∫ k₁ in (0 : ℝ)..(2 * Real.pi), ∫ k₂ in (0 : ℝ)..(2 * Real.pi),
      (Complex.I * chernCurvature12 τ (fun x ↦ (hStar 1 τ x) ^ (p : ℕ)) ![k₁, k₂]) /
        (2 * Real.pi)) = (p : ℂ) := by
  rw [hStar_one_pow_eq]
  exact ⟨(ddbarCoeff_log_hStar_and_curvature (p : ℝ) τ k).2.2.2, hStar_chernNumber (p : ℝ) τ⟩

/-- **Erratum 2 counterexample**: the printed gauge field `A_printed = 2π i k₂ dz` shifts by
`4π² i` under `G = (0, 1)`, violating the required cocycle shift
`-(e^L_{(0,1)})⁻¹ ∂_z e^L_{(0,1)} = i`. -/
theorem erratum_gauge_field_two_pi_counterexample (τ : ℍ) (k : Fin 2 → ℝ) :
    let printedGaugeCoeff : (Fin 2 → ℝ) → ℂ := fun x ↦ 2 * Real.pi * Complex.I * (x 1 : ℂ)
    let k' : Fin 2 → ℝ := fun i ↦ k i + 2 * Real.pi * if i = 0 then (0 : ℝ) else (1 : ℝ)
    printedGaugeCoeff k' - printedGaugeCoeff k = 4 * (Real.pi : ℂ) ^ 2 * Complex.I ∧
      -(explicitBundleLMultiplier τ (0, 1) (toComplexCoord τ k))⁻¹ *
          deriv (explicitBundleLMultiplier τ (0, 1)) (toComplexCoord τ k) = Complex.I ∧
      printedGaugeCoeff k' - printedGaugeCoeff k ≠
        -(explicitBundleLMultiplier τ (0, 1) (toComplexCoord τ k))⁻¹ *
          deriv (explicitBundleLMultiplier τ (0, 1)) (toComplexCoord τ k) := by
  intro printedGaugeCoeff k'
  have hshift : printedGaugeCoeff k' - printedGaugeCoeff k = 4 * (Real.pi : ℂ) ^ 2 * Complex.I := by
    simp only [printedGaugeCoeff, k', Fin.isValue, one_ne_zero, ↓reduceIte, mul_one,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
  have hcoc : -(explicitBundleLMultiplier τ (0, 1) (toComplexCoord τ k))⁻¹ *
      deriv (explicitBundleLMultiplier τ (0, 1)) (toComplexCoord τ k) = Complex.I := by
    rw [show explicitBundleLMultiplier τ (0, 1) = explicitBundleLPowMultiplier 1 τ (0, 1) from
      funext fun w ↦ by simp [explicitBundleLPowMultiplier_apply]]
    simpa using (explicitGaugeFormCoeff_cocycle 1 τ (0, 1) k).2
  refine ⟨hshift, hcoc, fun heq ↦ ?_⟩
  rw [hshift, hcoc] at heq
  have him := congr_arg Complex.im heq
  simp only [Complex.mul_im, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
    add_zero, sub_zero, sq] at him
  have hpi_ge : (2 : ℝ) ≤ Real.pi := Real.two_le_pi; nlinarith

/-! ### 2. Explicit Theta Basis Sections, Series Expansion, and Dimension `p` -/

/-- Scaled modular parameter `p τ ∈ ℍ` for `p : ℕ+` and `τ : ℍ`. -/
def scaledUpperHalfPlane (p : ℕ+) (τ : ℍ) : ℍ :=
  ⟨(p : ℂ) * (τ : ℂ), by
    simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr p.pos) τ.im_pos⟩

theorem scaledUpperHalfPlane_def :
    scaledUpperHalfPlane = fun (p : ℕ+) (τ : ℍ) ↦
      (⟨(p : ℂ) * (τ : ℂ), by
        simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr p.pos) τ.im_pos⟩ : ℍ) := by
  unfold scaledUpperHalfPlane; rfl

@[simp] theorem scaledUpperHalfPlane_coe (p : ℕ+) (τ : ℍ) :
    ((scaledUpperHalfPlane p τ : ℍ) : ℂ) = (p : ℂ) * (τ : ℂ) := by
  unfold scaledUpperHalfPlane; rfl

/-- Explicit holomorphic theta basis section `a_j(z) = ϑ[j/p; 0](p z / (2π), p τ)` for
`j ∈ Fin p`. -/
def explicitThetaBasis (p : ℕ+) (τ : ℍ) (j : Fin p) (z : ℂ) : ℂ :=
  thetaBasisSection p j τ z

theorem explicitThetaBasis_def :
    explicitThetaBasis = fun (p : ℕ+) (τ : ℍ) (j : Fin p) (z : ℂ) ↦
      thetaBasisSection p j τ z := by unfold explicitThetaBasis; rfl

@[simp] theorem explicitThetaBasis_apply (p : ℕ+) (τ : ℍ) (j : Fin p) (z : ℂ) :
    explicitThetaBasis p τ j z = thetaBasisSection p j τ z := by unfold explicitThetaBasis; rfl

/-- Expression of `a_j(z)` in terms of `theta`. -/
theorem explicitThetaBasis_eq_theta (p : ℕ+) (τ : ℍ) (j : Fin p) (z : ℂ) :
    explicitThetaBasis p τ j z =
      Complex.exp (Real.pi * Complex.I * (τ : ℂ) * (j : ℂ) ^ 2 / (p : ℂ) +
        Complex.I * (j : ℂ) * z) *
        theta ((p : ℂ) * z / (2 * Real.pi) + (j : ℂ) * (τ : ℂ)) (scaledUpperHalfPlane p τ) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.ne_zero
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by norm_num [Real.pi_ne_zero]
  rw [explicitThetaBasis_apply, thetaBasisSection_apply, thetaChar_apply]
  refine congr_arg₂ _ ?_ ?_
  · congr 1; simp only [Complex.ofReal_zero, add_zero, Complex.ofReal_div, Complex.ofReal_natCast]
    field_simp [hp, hpi]
  · congr 1; simp only [Complex.ofReal_zero, add_zero, Complex.ofReal_div, Complex.ofReal_natCast]
    field_simp [hp]

/-- Fourier series expansion of `a_j(z)`. -/
theorem hasSum_explicitThetaBasis (p : ℕ+) (τ : ℍ) (j : Fin p) (z : ℂ) :
    HasSum
      (fun n : ℤ ↦
        Complex.exp (Real.pi * Complex.I * (τ : ℂ) * (j : ℂ) ^ 2 / (p : ℂ) +
          Complex.I * (j : ℂ) * z) *
        Complex.exp (Real.pi * Complex.I * (τ : ℂ) * (p : ℂ) * (n : ℂ) ^ 2 +
          2 * Real.pi * Complex.I * (n : ℂ) *
            ((p : ℂ) * z / (2 * Real.pi) + (j : ℂ) * (τ : ℂ))))
      (explicitThetaBasis p τ j z) := by
  rw [explicitThetaBasis_eq_theta]
  refine ((hasSum_theta ((p : ℂ) * z / (2 * Real.pi) + (j : ℂ) * (τ : ℂ))
    (scaledUpperHalfPlane p τ)).mul_left _).congr_fun fun n ↦ ?_
  congr 1; congr 1; simp only [scaledUpperHalfPlane_coe]; ring

/-- Quasi-periodicity `a_j(z + 2π m + 2π n τ) = e^{L^{⊗ p}}_{2π(m, n)}(z) a_j(z)`. -/
theorem explicitThetaBasis_quasiPeriodic (p : ℕ+) (τ : ℍ) (j : Fin p) (z : ℂ) (m n : ℤ) :
    explicitThetaBasis p τ j (z + 2 * Real.pi * (m : ℂ) + 2 * Real.pi * (n : ℂ) * (τ : ℂ)) =
      explicitBundleLPowMultiplier p τ (m, n) z * explicitThetaBasis p τ j z := by
  rw [explicitThetaBasis_apply, explicitThetaBasis_apply, explicitBundleLPowMultiplier_eq_exp,
    thetaBasisSection_quasiPeriodic]

theorem explicitThetaBasis_isBundleSection (p : ℕ+) (τ : ℍ) (j : Fin p) :
    IsBundleSection τ (explicitBundleLPowMultiplier p τ) (explicitThetaBasis p τ j) := by
  rw [show explicitBundleLPowMultiplier p τ = canonicalBundleMultiplier p τ from
      funext fun G ↦ funext (explicitBundleLPowMultiplier_eq_canonical p τ G),
    show explicitThetaBasis p τ j = fun z ↦ thetaBasisSection p j τ z from
      funext (explicitThetaBasis_apply p τ j)]
  exact isBundleSection_thetaBasisSection p j τ

theorem explicitThetaBasis_isThetaBundleSection (p : ℕ+) (τ : ℍ) (j : Fin p) :
    IsThetaBundleSection p τ (explicitThetaBasis p τ j) := by
  rw [show explicitThetaBasis p τ j = fun z ↦ thetaBasisSection p j τ z from
    funext (explicitThetaBasis_apply p τ j)]
  exact thetaBasisSection_isThetaBundleSection p j τ

/-- Linear independence and spanning (`dim_ℂ H⁰(BZ², L^{⊗ p}) = p`) of `{a_0, ..., a_{p-1}}`. -/
theorem explicitThetaBasis_linearIndependent_and_span (p : ℕ+) (τ : ℍ) :
    LinearIndependent ℂ (explicitThetaBasis p τ) ∧
      Submodule.span ℂ (Set.range (explicitThetaBasis p τ)) = thetaSectionSubspace p τ ∧
      Module.finrank ℂ (thetaSectionSubspace p τ) = p := by
  have heq : explicitThetaBasis p τ = fun j : Fin p ↦ thetaBasisSection p j τ :=
    funext fun j ↦ funext (explicitThetaBasis_apply p τ j)
  refine ⟨?_, ?_, finrank_thetaSectionSubspace p τ⟩
  · rw [heq]; exact thetaBasisSection_linearIndependent p τ
  · rw [heq]
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨j, rfl⟩
      exact mem_thetaSectionSubspace_iff.mpr (thetaBasisSection_isThetaBundleSection p j τ)
    · intro ψ hψ
      obtain ⟨c, hc⟩ :=
        isThetaBundleSection_eq_sum_thetaBasisSection (mem_thetaSectionSubspace_iff.mp hψ)
      rw [Submodule.mem_span_range_iff_exists_fun]
      exact ⟨c, funext fun z ↦ by simp [Finset.sum_apply, smul_eq_mul, hc z]⟩

/-! ### 3. Exact `L²`-Orthogonality of the Theta Basis -/

private lemma intervalIntegral_swap_two_pi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} (hf : Continuous f) :
    (∫ k₁ in (0 : ℝ)..(2 * Real.pi), ∫ k₂ in (0 : ℝ)..(2 * Real.pi), f (k₁, k₂)) =
      ∫ k₂ in (0 : ℝ)..(2 * Real.pi), ∫ k₁ in (0 : ℝ)..(2 * Real.pi), f (k₁, k₂) := by
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have hint : MeasureTheory.Integrable (Function.uncurry fun k₁ k₂ ↦ f (k₁, k₂))
      ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := by
    rw [MeasureTheory.Measure.prod_restrict]
    exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint

/-- Algebraic equivalence `(1 / √(2 p Im τ))² = i / (p (τ - τ̄))`. -/
theorem explicitThetaBasis_l2_norm_sq_eq (p : ℕ+) (τ : ℍ) :
    (1 / Real.sqrt (2 * (p : ℝ) * τ.im) : ℂ) ^ 2 =
      Complex.I / ((p : ℂ) * ((τ : ℂ) - star (τ : ℂ))) := by
  have htau : (τ : ℂ) - star (τ : ℂ) = 2 * Complex.I * (τ.im : ℂ) := by
    apply Complex.ext <;> simp [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; ring
  rw [htau, one_div, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast
  have hI : (2 * Complex.I * (τ.im : ℂ)) ≠ 0 := by simp [Complex.I_ne_zero, τ.im_pos.ne']
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.ne_zero
  field_simp [hI, hpC]

/-- Exact `L²`-orthogonality `⟨s_i, s_j⟩_{L²} = (2 p Im τ)^{-1/2} δ_{ij}`. -/
theorem explicitThetaBasis_l2_orthogonality (p : ℕ+) (τ : ℍ) (i j : Fin p) :
    (1 / (2 * Real.pi) ^ 2 : ℂ) *
        ∫ k₁ in (0 : ℝ)..(2 * Real.pi), ∫ k₂ in (0 : ℝ)..(2 * Real.pi),
          ((hStar 1 τ ![k₁, k₂]) ^ (p : ℕ) : ℂ) *
            star (thetaBasisSection p i τ (toComplexCoord τ ![k₁, k₂])) *
            thetaBasisSection p j τ (toComplexCoord τ ![k₁, k₂]) =
      if i = j then (1 / Real.sqrt (2 * (p : ℝ) * τ.im) : ℂ) else 0 := by
  have hgw (k₁ k₂ : ℝ) :
      (hStar 1 τ ![k₁, k₂]) ^ (p : ℕ) = gaussianWeight p τ ((k₁ : ℂ) + (τ : ℂ) * (k₂ : ℂ)) := by
    rw [hStar_pow_eq, gaussianWeight_apply]
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, Complex.add_im,
      Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, mul_zero, zero_add,
      UpperHalfPlane.coe_im]
    congr 1; field_simp [Real.pi_ne_zero, τ.im_pos.ne']
  have hz (k₁ k₂ : ℝ) : toComplexCoord τ ![k₁, k₂] = (k₁ : ℂ) + (τ : ℂ) * (k₂ : ℂ) := by
    simp [toComplexCoord_apply]
  have hgw_c : Continuous (gaussianWeight p τ) := by
    rw [show gaussianWeight p τ = fun z ↦ Real.exp (-((p : ℝ) / (2 * Real.pi * τ.im)) * z.im ^ 2)
      from funext (gaussianWeight_apply p τ)]; fun_prop
  have hd (l : ℕ) : Continuous (thetaBasisSection p l τ) :=
    ((isThetaBundleSection_iff _ _ _).mp
      (thetaBasisSection_isThetaBundleSection p l τ)).1.continuous
  have hzc : Continuous fun q : ℝ × ℝ ↦ (q.1 : ℂ) + (τ : ℂ) * (q.2 : ℂ) := by fun_prop
  by_cases hij : i = j
  · subst hij; simp only [ite_true]
    let f : ℝ × ℝ → ℝ := fun q ↦
      gaussianWeight p τ ((q.1 : ℂ) + (τ : ℂ) * (q.2 : ℂ)) *
        Complex.normSq (thetaBasisSection p i τ ((q.1 : ℂ) + (τ : ℂ) * (q.2 : ℂ)))
    have hf_cont : Continuous f :=
      (hgw_c.comp hzc).mul ((Complex.continuous_normSq.comp (hd i)).comp hzc)
    have hint_eq (k₁ k₂ : ℝ) :
        ((hStar 1 τ ![k₁, k₂]) ^ (p : ℕ) : ℂ) *
            star (thetaBasisSection p i τ (toComplexCoord τ ![k₁, k₂])) *
            thetaBasisSection p i τ (toComplexCoord τ ![k₁, k₂]) = ((f (k₁, k₂) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, hgw, hz, mul_assoc, mul_comm (star _), Complex.star_def,
        Complex.mul_conj, ← Complex.ofReal_mul]
    simp_rw [hint_eq, intervalIntegral.integral_ofReal]
    rw [intervalIntegral_swap_two_pi hf_cont]
    have hberg := intervalIntegral_sq_bergman_eq (n := 1) p τ (fun _ l ↦ if l = i then 1 else 0)
    simp only [Fin.sum_univ_one, ite_mul, one_mul, zero_mul, apply_ite Complex.normSq,
      Complex.normSq_one, Complex.normSq_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at hberg
    have hbergC : (((1 / (2 * Real.pi) ^ 2) *
        ∫ k₂ in (0 : ℝ)..(2 * Real.pi), ∫ k₁ in (0 : ℝ)..(2 * Real.pi), f (k₁, k₂) : ℝ) : ℂ) =
        (((1 / Real.sqrt (2 * (p : ℝ) * τ.im) : ℝ)) : ℂ) := by dsimp only [f]; rw [hberg]
    simpa [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_one] using hbergC
  · simp only [hij, ite_false]
    let g : ℝ × ℝ → ℂ := fun q ↦
      ((gaussianWeight p τ ((q.1 : ℂ) + (τ : ℂ) * (q.2 : ℂ)) : ℝ) : ℂ) *
        (thetaBasisSection p j τ ((q.1 : ℂ) + (τ : ℂ) * (q.2 : ℂ)) *
          star (thetaBasisSection p i τ ((q.1 : ℂ) + (τ : ℂ) * (q.2 : ℂ))))
    have hg_cont : Continuous g :=
      (Complex.continuous_ofReal.comp (hgw_c.comp hzc)).mul
        (((hd j).comp hzc).mul (((hd i).comp hzc).star))
    have hint_eq (k₁ k₂ : ℝ) :
        ((hStar 1 τ ![k₁, k₂]) ^ (p : ℕ) : ℂ) *
            star (thetaBasisSection p i τ (toComplexCoord τ ![k₁, k₂])) *
            thetaBasisSection p j τ (toComplexCoord τ ![k₁, k₂]) = g (k₁, k₂) := by
      dsimp only [g]; rw [← Complex.ofReal_pow, hgw, hz]; ring
    simp_rw [hint_eq]
    rw [intervalIntegral_swap_two_pi hg_cont,
      show (1 / (2 * Real.pi) ^ 2 : ℂ) = (1 / (2 * Real.pi : ℂ)) * (1 / (2 * Real.pi : ℂ)) by ring,
      mul_assoc, ← intervalIntegral.integral_const_mul]
    dsimp only [g]
    simp_rw [fun k₂ ↦ intervalIntegral_thetaBasisSection_mul_conj p τ j i k₂, Ne.symm hij,
      ite_false, intervalIntegral.integral_zero, mul_zero]

/-! ### 4. Zero Locus of `theta` and `thetaBasisSection`, and Simultaneous Non-Vanishing -/

private lemma analyticOnNhd_theta (τ' : ℍ) : AnalyticOnNhd ℂ (fun z ↦ theta z τ') Set.univ :=
  (Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr
    (differentiable_theta τ').differentiableOn

private lemma logDeriv_theta_add_one (τ' : ℍ) (u : ℂ) :
    logDeriv (fun z ↦ theta z τ') (u + 1) = logDeriv (fun z ↦ theta z τ') u := by
  have h1 := logDeriv_comp (f := fun z ↦ theta z τ') (g := fun z : ℂ ↦ z + 1) (x := u)
    (differentiable_theta τ' _) (differentiableAt_id.add_const 1)
  have hder : deriv (fun z : ℂ ↦ z + 1) u = 1 := by simp
  rw [show ((fun z ↦ theta z τ') ∘ fun z : ℂ ↦ z + 1) = fun z ↦ theta z τ' from
    funext fun z ↦ theta_add_one z τ', hder, mul_one] at h1; exact h1.symm

private lemma logDeriv_theta_add_tau (τ' : ℍ) {u : ℂ} (hu : theta u τ' ≠ 0) :
    logDeriv (fun z ↦ theta z τ') (u + (τ' : ℂ)) =
      -2 * Real.pi * Complex.I + logDeriv (fun z ↦ theta z τ') u := by
  let f : ℂ → ℂ := fun z ↦ theta z τ'
  let g : ℂ → ℂ := fun z ↦ Complex.exp (-Real.pi * Complex.I * ((τ' : ℂ) + 2 * z))
  have h1 := logDeriv_comp (f := f) (g := fun z : ℂ ↦ z + (τ' : ℂ)) (x := u)
    (differentiable_theta τ' _) (differentiableAt_id.add_const _)
  have hder : deriv (fun z : ℂ ↦ z + (τ' : ℂ)) u = 1 := by simp
  rw [show (f ∘ fun z : ℂ ↦ z + (τ' : ℂ)) = g * f from funext fun z ↦ theta_add_tau z τ',
    hder, mul_one] at h1
  have hg_der : HasDerivAt g (g u * (-2 * Real.pi * Complex.I)) u := by
    have h0 : HasDerivAt (fun z : ℂ ↦
        Complex.exp ((-Real.pi * Complex.I) * ((τ' : ℂ) + (2 : ℂ) * z)))
        (Complex.exp ((-Real.pi * Complex.I) * ((τ' : ℂ) + (2 : ℂ) * u)) *
          ((-Real.pi * Complex.I) * ((2 : ℂ) * 1))) u :=
      ((((hasDerivAt_id u).const_mul (2 : ℂ)).const_add (τ' : ℂ)).const_mul
        (-Real.pi * Complex.I)).cexp
    convert h0 using 1; ring
  have hg_ld : logDeriv g u = -2 * Real.pi * Complex.I := by
    rw [logDeriv_apply, hg_der.deriv, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  rw [← h1, logDeriv_mul (f := g) (g := f) u (Complex.exp_ne_zero _) hu hg_der.differentiableAt
    (differentiable_theta τ' u), hg_ld]

private lemma finite_zeros_theta_on_compact (τ' : ℍ) {K : Set ℂ} (hK : IsCompact K) :
    {z ∈ K | theta z τ' = 0}.Finite := by
  by_contra hinf
  obtain ⟨z₀, -, hz₀⟩ :=
    (Set.not_finite.mp hinf).exists_accPt_of_subset_isCompact hK (fun _ h ↦ h.1)
  have hall := (analyticOnNhd_theta τ').eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (Set.mem_univ z₀)
    (frequently_nhdsWithin_iff.mpr ((accPt_iff_frequently.mp hz₀).mono fun _ ⟨hne, _, hz⟩ ↦
      ⟨hz, hne⟩))
  obtain ⟨w, hw⟩ := theta_not_identically_zero τ'; exact hw (hall (Set.mem_univ w))

private lemma rect_mem_iff (a₀ b₀ h : ℝ) (hh : 0 ≤ h) (x : ℂ) :
    x ∈ Complex.Rectangle ((a₀ : ℂ) + (b₀ : ℂ) * Complex.I)
        (((a₀ + 1 : ℝ) : ℂ) + ((b₀ + h : ℝ) : ℂ) * Complex.I) ↔
      (a₀ ≤ x.re ∧ x.re ≤ a₀ + 1) ∧ (b₀ ≤ x.im ∧ x.im ≤ b₀ + h) := by
  simp [Complex.Rectangle, Complex.mem_reProdIm, Set.uIcc_of_le (by linarith : b₀ ≤ b₀ + h)]

private lemma theta_rectBoundary_logDeriv_integral (τ' : ℍ) (a₀ b₀ : ℝ)
    (hfr : ∀ x ∈ frontier (Complex.Rectangle ((a₀ : ℂ) + (b₀ : ℂ) * Complex.I)
      (((a₀ + 1 : ℝ) : ℂ) + ((b₀ + τ'.im : ℝ) : ℂ) * Complex.I)), theta x τ' ≠ 0) :
    let z₀ : ℂ := (a₀ : ℂ) + (b₀ : ℂ) * Complex.I
    let w_rect : ℂ := ((a₀ + 1 : ℝ) : ℂ) + ((b₀ + τ'.im : ℝ) : ℂ) * Complex.I
    ∫ t in (0 : ℝ)..4, deriv (Complex.rectBoundary z₀ w_rect) t •
        logDeriv (fun z ↦ theta z τ') (Complex.rectBoundary z₀ w_rect t) =
      2 * Real.pi * Complex.I := by
  intro z₀ w_rect; let f : ℂ → ℂ := fun z ↦ theta z τ'; have hf_an := analyticOnNhd_theta τ'
  have hcont : ContinuousOn (logDeriv f) (frontier (Complex.Rectangle z₀ w_rect)) := by
    have hcf : ContinuousOn (fun z ↦ deriv f z / f z)
        (frontier (Complex.Rectangle z₀ w_rect)) := fun x hx ↦
      ((hf_an.deriv x (Set.mem_univ x)).continuousAt.div
        (hf_an x (Set.mem_univ x)).continuousAt (hfr x hx)).continuousWithinAt
    convert hcf using 1; exact funext (logDeriv_apply f)
  rw [Complex.integral_rectBoundary hcont]
  have hz_re : z₀.re = a₀ := by dsimp only [z₀]; simp
  have hz_im : z₀.im = b₀ := by dsimp only [z₀]; simp
  have hw_re : w_rect.re = a₀ + 1 := by dsimp only [w_rect]; simp
  have hw_im : w_rect.im = b₀ + τ'.im := by dsimp only [w_rect]; simp
  rw [hz_re, hz_im, hw_re, hw_im]
  have hvert : (∫ y : ℝ in b₀..(b₀ + τ'.im), logDeriv f ((a₀ + 1 : ℝ) + y * Complex.I)) =
      ∫ y : ℝ in b₀..(b₀ + τ'.im), logDeriv f ((a₀ : ℂ) + y * Complex.I) :=
    intervalIntegral.integral_congr fun y _ ↦ by
      rw [show ((a₀ + 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I = ((a₀ : ℂ) + (y : ℂ) * Complex.I) + 1 by
        push_cast; ring, logDeriv_theta_add_one]
  have htop : (∫ x : ℝ in a₀..(a₀ + 1), logDeriv f ((x : ℂ) + ((b₀ + τ'.im : ℝ) : ℂ) * Complex.I)) =
      -2 * Real.pi * Complex.I +
        ∫ x : ℝ in a₀..(a₀ + 1), logDeriv f ((x : ℂ) + (b₀ : ℂ) * Complex.I) := by
    have htop_pt : ∀ x ∈ Set.uIcc a₀ (a₀ + 1),
        logDeriv f ((x : ℂ) + ((b₀ + τ'.im : ℝ) : ℂ) * Complex.I) =
          -2 * Real.pi * Complex.I + logDeriv f (((x - τ'.re : ℝ) : ℂ) + (b₀ : ℂ) * Complex.I) := by
      intro x hx
      have hmem : (x : ℂ) + ((b₀ + τ'.im : ℝ) : ℂ) * Complex.I ∈
          frontier (Complex.Rectangle z₀ w_rect) := by
        rw [Complex.frontier_rectangle]; left; rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im,
          hw_im]; exact ⟨by simpa using hx, Or.inr (by simp)⟩
      have hshift : (x : ℂ) + ((b₀ + τ'.im : ℝ) : ℂ) * Complex.I =
          (((x - τ'.re : ℝ) : ℂ) + (b₀ : ℂ) * Complex.I) + (τ' : ℂ) := by
        apply Complex.ext <;> simp [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
      have hne_u : f (((x - τ'.re : ℝ) : ℂ) + (b₀ : ℂ) * Complex.I) ≠ 0 := fun hz0 ↦ by
        have hzero := hfr _ hmem; dsimp only [f] at hz0
        rw [hshift, theta_add_tau, hz0, mul_zero] at hzero; exact hzero rfl
      rw [hshift, logDeriv_theta_add_tau τ' hne_u]
    rw [intervalIntegral.integral_congr htop_pt]
    let g : ℝ → ℂ := fun x ↦ logDeriv f ((x : ℂ) + (b₀ : ℂ) * Complex.I)
    have hg_cont : Continuous g := by
      rw [continuous_iff_continuousAt]; intro x
      by_cases hx0 : f ((x : ℂ) + (b₀ : ℂ) * Complex.I) = 0
      · exfalso
        have hper : Function.Periodic (fun t : ℝ ↦ f ((t : ℂ) + (b₀ : ℂ) * Complex.I)) 1 :=
          fun t ↦ by
            dsimp only [f]; rw [show ((t + 1 : ℝ) : ℂ) + (b₀ : ℂ) * Complex.I =
              ((t : ℂ) + (b₀ : ℂ) * Complex.I) + 1 by push_cast; ring, theta_add_one]
        obtain ⟨y, hy, hmod⟩ := hper.exists_mem_Ico (a := a₀) zero_lt_one x
        have hy_mem : (y : ℂ) + (b₀ : ℂ) * Complex.I ∈ frontier (Complex.Rectangle z₀ w_rect) := by
          rw [Complex.frontier_rectangle]; left; rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im,
            hw_im, Set.uIcc_of_le (by linarith : a₀ ≤ a₀ + 1)]
          exact ⟨⟨by simp [hy.1], by simp [hy.2.le]⟩, Or.inl (by simp)⟩
        exact hfr _ hy_mem (hmod.symm.trans hx0)
      · change ContinuousAt (fun t : ℝ ↦ logDeriv f ((t : ℂ) + (b₀ : ℂ) * Complex.I)) x
        simp_rw [logDeriv_apply]
        exact ((hf_an.deriv _ (Set.mem_univ _)).continuousAt.comp
          (Complex.continuous_ofReal.add continuous_const).continuousAt).div
          ((hf_an _ (Set.mem_univ _)).continuousAt.comp
            (Complex.continuous_ofReal.add continuous_const).continuousAt) hx0
    have hg_per : Function.Periodic g 1 := fun x ↦ by
      dsimp only [g]; rw [show ((x + 1 : ℝ) : ℂ) + (b₀ : ℂ) * Complex.I =
        ((x : ℂ) + (b₀ : ℂ) * Complex.I) + 1 by push_cast; ring, logDeriv_theta_add_one]
    have hshift_int : (∫ x : ℝ in a₀..(a₀ + 1), g (x - τ'.re)) = ∫ x : ℝ in a₀..(a₀ + 1), g x := by
      rw [intervalIntegral.integral_comp_sub_right g τ'.re,
        show a₀ + 1 - τ'.re = a₀ - τ'.re + 1 by ring]
      exact hg_per.intervalIntegral_add_eq (a₀ - τ'.re) a₀
    have hint_g : IntervalIntegrable (fun t : ℝ ↦ g (t - τ'.re)) MeasureTheory.volume a₀ (a₀ + 1) :=
      (hg_cont.comp (continuous_id.sub continuous_const)).intervalIntegrable a₀ (a₀ + 1)
    rw [intervalIntegral.integral_add intervalIntegrable_const hint_g,
      intervalIntegral.integral_const, Complex.real_smul, add_sub_cancel_left,
      Complex.ofReal_one, one_mul, hshift_int]
  rw [hvert, htop]; ring

private lemma one_le_analyticOrderNatAt_of_zero (τ' : ℍ) {s : ℂ} (hs : theta s τ' = 0) :
    1 ≤ analyticOrderNatAt (fun z ↦ theta z τ') s := by
  let f : ℂ → ℂ := fun z ↦ theta z τ'; have han := analyticOnNhd_theta τ'
  have hord_top : analyticOrderAt f s ≠ ⊤ := by
    rw [ne_eq, analyticOrderAt_eq_top]; intro hev
    have hall := han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ s) (hev.filter_mono nhdsWithin_le_nhds).frequently
    obtain ⟨w, hw⟩ := theta_not_identically_zero τ'; exact hw (hall (Set.mem_univ w))
  by_contra hlt
  obtain ⟨g, _, hg0, hev⟩ :=
    ((han s (Set.mem_univ s)).analyticOrderNatAt_eq_iff (n := 0) hord_top).mp (by omega)
  have heval := hev.self_of_nhds; simp only [pow_zero, one_smul] at heval
  exact hg0 (heval.symm.trans hs)

/-- Complete characterization of the zeros of `theta w τ'`:
`θ(w, τ') = 0 ↔ w ∈ (1 + τ')/2 + ℤ + τ'ℤ`. -/
theorem theta_eq_zero_iff (w : ℂ) (τ' : ℍ) :
    theta w τ' = 0 ↔ ∃ m n : ℤ, w = (1 + (τ' : ℂ)) / 2 + (m : ℂ) + (n : ℂ) * (τ' : ℂ) := by
  classical
  refine ⟨fun hw0 ↦ ?_, fun ⟨m, n, h⟩ ↦ h ▸ theta_lattice_zero τ' m n⟩
  have him_pos : 0 < τ'.im := τ'.im_pos
  let t₂ : ℝ := w.im / τ'.im; let n₀ : ℤ := ⌊t₂⌋; let w₁ : ℂ := w - (n₀ : ℂ) * (τ' : ℂ)
  have hw₁_zero : theta w₁ τ' = 0 := by
    have hq := theta_quasiPeriodic w τ' 0 (-n₀)
    have harg : w + ((0 : ℤ) : ℂ) + ((-n₀ : ℤ) : ℂ) * (τ' : ℂ) = w₁ := by
      dsimp only [w₁]; push_cast; ring
    rw [harg, hw0, mul_zero] at hq; exact hq
  have hw₁_im_eq : w₁.im = (t₂ - (n₀ : ℝ)) * τ'.im := by
    dsimp only [w₁, t₂]; simp [UpperHalfPlane.coe_im]; field_simp [him_pos.ne']
  have hw₁_im_nonneg : 0 ≤ w₁.im :=
    hw₁_im_eq ▸ mul_nonneg (sub_nonneg.mpr (Int.floor_le t₂)) him_pos.le
  have hw₁_im_lt : w₁.im < τ'.im := by rw [hw₁_im_eq]; nlinarith [Int.lt_floor_add_one t₂]
  let k₁ : ℤ := ⌊w₁.re - (1 + τ'.re) / 2 + 1 / 2⌋; let w₂ : ℂ := w₁ - (k₁ : ℂ)
  have hw₂_zero : theta w₂ τ' = 0 := by
    have hq := theta_add_int w₁ τ' (-k₁)
    have harg : w₁ + ((-k₁ : ℤ) : ℂ) = w₂ := by dsimp only [w₂]; push_cast; ring
    rw [← harg, hq, hw₁_zero]
  have hw₂_im : w₂.im = w₁.im := by simp [w₂]
  let sStar : ℂ := (1 + (τ' : ℂ)) / 2
  have hsStar_re : sStar.re = (1 + τ'.re) / 2 := by simp [sStar, UpperHalfPlane.coe_re]
  have hsStar_im : sStar.im = τ'.im / 2 := by simp [sStar, UpperHalfPlane.coe_im]
  have hw₂_re_lo : sStar.re - 1 / 2 ≤ w₂.re := by
    have h : w₂.re = w₁.re - (k₁ : ℝ) := by simp [w₂]
    rw [h, hsStar_re]; linarith [Int.floor_le (w₁.re - (1 + τ'.re) / 2 + 1 / 2)]
  have hw₂_re_lt : w₂.re < sStar.re + 1 / 2 := by
    have h : w₂.re = w₁.re - (k₁ : ℝ) := by simp [w₂]
    rw [h, hsStar_re]; linarith [Int.lt_floor_add_one (w₁.re - (1 + τ'.re) / 2 + 1 / 2)]
  let K_box : Set ℂ :=
    Set.Icc (sStar.re - 3 - |τ'.re|) (sStar.re + 3 + |τ'.re|) ×ℂ
      Set.Icc (-τ'.im - 1) (2 * τ'.im + 1)
  have hK_fin : {z ∈ K_box | theta z τ' = 0}.Finite :=
    finite_zeros_theta_on_compact τ' (isCompact_Icc.reProdIm isCompact_Icc)
  have hb_int : max (w₂.im - τ'.im) (-τ'.im / 2) < 0 := by
    rw [max_lt_iff, hw₂_im]; exact ⟨by linarith, by linarith⟩
  obtain ⟨b₀, hb₀_mem, hb₀_av⟩ :=
    ((Set.Ioo_infinite hb_int).sdiff (hK_fin.image Complex.im)).nonempty
  have ha_int : max w₂.re sStar.re - 1 < min w₂.re sStar.re := by
    rw [sub_lt_iff_lt_add]; cases le_total w₂.re sStar.re with
    | inl h => rw [max_eq_right h, min_eq_left h]; linarith
    | inr h => rw [max_eq_left h, min_eq_right h]; linarith
  obtain ⟨a₀, ha₀_mem, ha₀_av⟩ :=
    ((Set.Ioo_infinite ha_int).sdiff (hK_fin.image Complex.re)).nonempty
  have ha_bounds : sStar.re - 1 < a₀ ∧ a₀ < sStar.re :=
    ⟨lt_of_le_of_lt (by linarith [le_max_right w₂.re sStar.re]) ha₀_mem.1,
      lt_of_lt_of_le ha₀_mem.2 (min_le_right _ _)⟩
  have hb_bounds : -τ'.im / 2 < b₀ ∧ b₀ < 0 :=
    ⟨lt_of_le_of_lt (le_max_right _ _) hb₀_mem.1, hb₀_mem.2⟩
  let z₀ : ℂ := (a₀ : ℂ) + (b₀ : ℂ) * Complex.I
  let w_rect : ℂ := ((a₀ + 1 : ℝ) : ℂ) + ((b₀ + τ'.im : ℝ) : ℂ) * Complex.I
  have hz_re : z₀.re = a₀ := by dsimp only [z₀]; simp
  have hz_im : z₀.im = b₀ := by dsimp only [z₀]; simp
  have hw_re : w_rect.re = a₀ + 1 := by dsimp only [w_rect]; simp
  have hw_im : w_rect.im = b₀ + τ'.im := by dsimp only [w_rect]; simp
  have hfr : ∀ x ∈ frontier (Complex.Rectangle z₀ w_rect), theta x τ' ≠ 0 := by
    intro x hx hx0
    have hx_rect := (rect_mem_iff a₀ b₀ τ'.im him_pos.le x).mp
      ((Complex.isClosed_rectangle z₀ w_rect).frontier_subset hx)
    have hxK : x ∈ K_box := by
      rw [Complex.mem_reProdIm]; exact ⟨⟨by linarith [hx_rect.1.1, abs_nonneg τ'.re],
        by linarith [hx_rect.1.2, abs_nonneg τ'.re]⟩, ⟨by linarith [hx_rect.2.1],
        by linarith [hx_rect.2.2]⟩⟩
    rw [Complex.frontier_rectangle] at hx
    rcases hx with hx | hx
    · rw [Complex.mem_reProdIm, hz_im, hw_im] at hx
      rcases hx.2 with h | h
      · exact hb₀_av ⟨x, ⟨hxK, hx0⟩, h⟩
      · have him_top : x.im = b₀ + τ'.im := Set.mem_singleton_iff.mp h
        let x' : ℂ := x - (τ' : ℂ)
        have hx'0 : theta x' τ' = 0 := by
          have hq := theta_add_tau x' τ'; rw [sub_add_cancel, hx0] at hq
          exact (mul_eq_zero.mp hq.symm).resolve_left (Complex.exp_ne_zero _)
        have hx'K : x' ∈ K_box := by
          rw [Complex.mem_reProdIm]
          have hre_eq : x'.re = x.re - τ'.re := by simp [x', UpperHalfPlane.coe_re]
          have him_eq : x'.im = b₀ := by simp [x', him_top, UpperHalfPlane.coe_im]
          exact ⟨⟨by linarith [hx_rect.1.1, le_abs_self τ'.re],
              by linarith [hx_rect.1.2, neg_abs_le τ'.re]⟩, ⟨by linarith, by linarith⟩⟩
        exact hb₀_av ⟨x', ⟨hx'K, hx'0⟩, by simp [x', him_top, UpperHalfPlane.coe_im]⟩
    · rw [Complex.mem_reProdIm, hz_re, hw_re] at hx
      rcases hx.1 with h | h
      · exact ha₀_av ⟨x, ⟨hxK, hx0⟩, h⟩
      · have hre_right : x.re = a₀ + 1 := Set.mem_singleton_iff.mp h
        let x' : ℂ := x - 1
        have hx'0 : theta x' τ' = 0 := by
          have hq := theta_add_one x' τ'; rw [sub_add_cancel] at hq; exact hq.symm.trans hx0
        have hx'K : x' ∈ K_box := by
          rw [Complex.mem_reProdIm]
          have hre_eq : x'.re = a₀ := by simp [x', hre_right]
          have him_eq : x'.im = x.im := by simp [x']
          exact ⟨⟨by linarith [abs_nonneg τ'.re], by linarith [abs_nonneg τ'.re]⟩,
            ⟨by linarith [hx_rect.2.1], by linarith [hx_rect.2.2]⟩⟩
        exact ha₀_av ⟨x', ⟨hx'K, hx'0⟩, by simp [x', hre_right]⟩
  let U : Set ℂ := Set.Ioo (z₀.re - 1) (w_rect.re + 1) ×ℂ Set.Ioo (z₀.im - 1) (w_rect.im + 1)
  have hU_sub : U ⊆ K_box := fun x hx ↦ by
    rw [Complex.mem_reProdIm, hz_re, hz_im, hw_re, hw_im] at hx; rw [Complex.mem_reProdIm]
    exact ⟨⟨by linarith [hx.1.1, abs_nonneg τ'.re], by linarith [hx.1.2, abs_nonneg τ'.re]⟩,
      ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩
  let S : Finset ℂ := hK_fin.toFinset
  have hRU : Complex.Rectangle z₀ w_rect ⊆ U := fun x hx ↦ by
    have hx' := (rect_mem_iff a₀ b₀ τ'.im him_pos.le x).mp hx
    rw [Complex.mem_reProdIm, hz_re, hz_im, hw_re, hw_im]
    exact ⟨⟨by linarith [hx'.1.1], by linarith [hx'.1.2]⟩,
      ⟨by linarith [hx'.2.1], by linarith [hx'.2.2]⟩⟩
  have harg := TauCeti.Contour.argumentPrinciple_rectBoundary_of_analyticOnNhd
    (f := fun z ↦ theta z τ') (S := S) (U := U) (z := z₀) (w := w_rect)
    (by linarith : z₀.re ≤ w_rect.re) (by linarith : z₀.im ≤ w_rect.im)
    (isOpen_Ioo.reProdIm isOpen_Ioo) hRU ((analyticOnNhd_theta τ').mono (Set.subset_univ U))
    (fun x hxU hx0 ↦ hK_fin.mem_toFinset.mpr ⟨hU_sub hxU, hx0⟩) hfr
  have hint := theta_rectBoundary_logDeriv_integral τ' a₀ b₀ hfr
  dsimp only at hint; rw [hint] at harg
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hsumN : (∑ s ∈ S with s ∈ Complex.Rectangle z₀ w_rect,
      analyticOrderNatAt (fun z ↦ theta z τ') s) = 1 := by
    exact_mod_cast (mul_left_cancel₀ h2piI (by rw [mul_one]; exact harg.symm) :
      (∑ s ∈ S with s ∈ Complex.Rectangle z₀ w_rect,
        (analyticOrderNatAt (fun z ↦ theta z τ') s : ℂ)) = 1)
  have hsStar_rect : sStar ∈ Complex.Rectangle z₀ w_rect :=
    (rect_mem_iff a₀ b₀ τ'.im him_pos.le sStar).mpr
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hw₂_rect : w₂ ∈ Complex.Rectangle z₀ w_rect :=
    (rect_mem_iff a₀ b₀ τ'.im him_pos.le w₂).mpr
      ⟨⟨(lt_of_lt_of_le ha₀_mem.2 (min_le_left _ _)).le,
          by linarith [le_max_left w₂.re sStar.re, ha₀_mem.1]⟩,
        ⟨by linarith [hb₀_mem.2, hw₁_im_nonneg],
          by linarith [lt_of_le_of_lt (le_max_left _ _) hb₀_mem.1]⟩⟩
  have hsStar_zero : theta sStar τ' = 0 := theta_half_one_add_tau_eq_zero τ'
  have hw₂_eq : w₂ = sStar := by
    by_contra hne
    have hsub : ({sStar, w₂} : Finset ℂ) ⊆ S.filter (· ∈ Complex.Rectangle z₀ w_rect) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr
          ⟨hK_fin.mem_toFinset.mpr ⟨hU_sub (hRU hsStar_rect), hsStar_zero⟩, hsStar_rect⟩
      · exact Finset.mem_filter.mpr
          ⟨hK_fin.mem_toFinset.mpr ⟨hU_sub (hRU hw₂_rect), hw₂_zero⟩, hw₂_rect⟩
    have hle : ∑ s ∈ ({sStar, w₂} : Finset ℂ), analyticOrderNatAt (fun z ↦ theta z τ') s ≤
        ∑ s ∈ S.filter (· ∈ Complex.Rectangle z₀ w_rect),
          analyticOrderNatAt (fun z ↦ theta z τ') s := Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_pair (Ne.symm hne), hsumN] at hle
    have := one_le_analyticOrderNatAt_of_zero τ' hsStar_zero
    have := one_le_analyticOrderNatAt_of_zero τ' hw₂_zero; omega
  refine ⟨k₁, n₀, ?_⟩
  rw [show w = w₂ + (k₁ : ℂ) + (n₀ : ℂ) * (τ' : ℂ) by dsimp only [w₂, w₁]; ring, hw₂_eq]

/-- Candidate zero positions `(2π/p)(1/2 + r) + 2π(1/2 - j/p) τ + 2π m + 2π n τ` of
`thetaBasisSection p j τ`. -/
def thetaBasisZero (p : ℕ+) (j : ℕ) (τ : ℍ) (r m n : ℤ) : ℂ :=
  (2 * Real.pi / (p : ℂ)) * (((1 / 2 : ℝ) : ℂ) + (r : ℂ)) +
    2 * Real.pi * (((1 / 2 : ℝ) : ℂ) - (j : ℂ) / (p : ℂ)) * (τ : ℂ) +
    2 * Real.pi * (m : ℂ) + 2 * Real.pi * (n : ℂ) * (τ : ℂ)

theorem thetaBasisZero_def :
    thetaBasisZero = fun (p : ℕ+) (j : ℕ) (τ : ℍ) (r m n : ℤ) ↦
      (2 * Real.pi / (p : ℂ)) * (((1 / 2 : ℝ) : ℂ) + (r : ℂ)) +
        2 * Real.pi * (((1 / 2 : ℝ) : ℂ) - (j : ℂ) / (p : ℂ)) * (τ : ℂ) +
        2 * Real.pi * (m : ℂ) + 2 * Real.pi * (n : ℂ) * (τ : ℂ) := by
  unfold thetaBasisZero; rfl

@[simp] theorem thetaBasisZero_apply (p : ℕ+) (j : ℕ) (τ : ℍ) (r m n : ℤ) :
    thetaBasisZero p j τ r m n =
      (2 * Real.pi / (p : ℂ)) * (((1 / 2 : ℝ) : ℂ) + (r : ℂ)) +
        2 * Real.pi * (((1 / 2 : ℝ) : ℂ) - (j : ℂ) / (p : ℂ)) * (τ : ℂ) +
        2 * Real.pi * (m : ℂ) + 2 * Real.pi * (n : ℂ) * (τ : ℂ) := by
  unfold thetaBasisZero; rfl

/-- Exact zero locus of `thetaBasisSection p j τ`. -/
theorem thetaBasisSection_eq_zero_iff (p : ℕ+) (j : ℕ) (τ : ℍ) (z : ℂ) :
    thetaBasisSection p j τ z = 0 ↔
      ∃ (r : Fin p) (m n : ℤ), z = thetaBasisZero p j τ (r : ℤ) m n := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.ne_zero
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by norm_num [Real.pi_ne_zero]
  rw [thetaBasisSection_apply, thetaChar_apply]
  simp only [mul_eq_zero, Complex.exp_ne_zero, false_or, Complex.ofReal_zero, add_zero,
    Complex.ofReal_div, Complex.ofReal_natCast]
  rw [show (p : ℂ) * z / (2 * Real.pi) + ((j : ℂ) / (p : ℂ)) * ((p : ℂ) * (τ : ℂ)) =
    (p : ℂ) * z / (2 * Real.pi) + (j : ℂ) * (τ : ℂ) by field_simp [hp], theta_eq_zero_iff]
  constructor
  · rintro ⟨M, n, hM⟩
    have hp_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr p.pos
    let m : ℤ := M / (p : ℤ)
    let r : Fin p := ⟨(M % (p : ℤ)).toNat, by
      have := Int.emod_nonneg M hp_pos.ne'; have := Int.emod_lt_of_pos M hp_pos; omega⟩
    have hM_split : (M : ℂ) = (p : ℂ) * (m : ℂ) + ((r : ℤ) : ℂ) := by
      exact_mod_cast (by dsimp only [m, r]; rw [Int.toNat_of_nonneg (Int.emod_nonneg M hp_pos.ne'),
        Int.mul_ediv_add_emod] : M = (p : ℤ) * m + (r : ℤ))
    refine ⟨r, m, n, ?_⟩; rw [thetaBasisZero_apply]
    have hsolve : (p : ℂ) * z = (2 * Real.pi) *
        ((1 + (p : ℂ) * (τ : ℂ)) / 2 + (M : ℂ) + (n : ℂ) * ((p : ℂ) * (τ : ℂ)) -
          (j : ℂ) * (τ : ℂ)) := by rw [← eq_sub_of_add_eq hM]; field_simp [hpi]
    apply mul_left_cancel₀ hp; rw [hsolve, hM_split]; push_cast; field_simp [hp]; ring
  · rintro ⟨r, m, n, rfl⟩
    refine ⟨(p : ℤ) * m + (r : ℤ), n, ?_⟩
    rw [thetaBasisZero_apply]; push_cast; field_simp [hp, hpi]; ring

theorem thetaBasisSection_zero_at (p : ℕ+) (j : ℕ) (τ : ℍ) (r : Fin p) (m n : ℤ) :
    thetaBasisSection p j τ (thetaBasisZero p j τ (r : ℤ) m n) = 0 :=
  (thetaBasisSection_eq_zero_iff p j τ _).mpr ⟨r, m, n, rfl⟩

/-- Simultaneous non-vanishing: for every `p ≥ 2` and every `z : ℂ`, at least one basis section
`a_j(z)` (`j ∈ Fin p`) is nonzero. -/
theorem thetaBasisSection_not_simultaneously_zero (τ : ℍ) (p : ℕ+) (hp : 2 ≤ (p : ℕ)) (z : ℂ) :
    ∃ j : Fin p, thetaBasisSection p j τ z ≠ 0 := by
  by_contra! hall
  obtain ⟨r₀, m₀, n₀, hz₀⟩ := (thetaBasisSection_eq_zero_iff p 0 τ z).mp (hall ⟨0, p.pos⟩)
  obtain ⟨r₁, m₁, n₁, hz₁⟩ := (thetaBasisSection_eq_zero_iff p 1 τ z).mp (hall ⟨1, hp⟩)
  have him_eq : (thetaBasisZero p 0 τ (r₀ : ℤ) m₀ n₀).im =
      (thetaBasisZero p 1 τ (r₁ : ℤ) m₁ n₁).im := by rw [← hz₀, ← hz₁]
  have him_form (j : ℕ) (r m n : ℤ) :
      (thetaBasisZero p j τ r m n).im =
        2 * Real.pi * ((1 / 2 : ℝ) - (j : ℝ) / (p : ℝ) + (n : ℝ)) * τ.im := by
    rw [thetaBasisZero_apply]
    have h1 : (2 * (Real.pi : ℂ) / (p : ℂ)) * (((1 / 2 : ℝ) : ℂ) + (r : ℂ)) =
        (((2 * Real.pi / (p : ℝ)) * ((1 / 2 : ℝ) + (r : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
    have h2 : 2 * (Real.pi : ℂ) * (((1 / 2 : ℝ) : ℂ) - (j : ℂ) / (p : ℂ)) * (τ : ℂ) =
        (((2 * Real.pi * ((1 / 2 : ℝ) - (j : ℝ) / (p : ℝ))) : ℝ) : ℂ) * (τ : ℂ) := by
      push_cast; ring
    have h3 : 2 * (Real.pi : ℂ) * (m : ℂ) = (((2 * Real.pi * (m : ℝ)) : ℝ) : ℂ) := by
      push_cast; rfl
    have h4 : 2 * (Real.pi : ℂ) * (n : ℂ) * (τ : ℂ) =
        (((2 * Real.pi * (n : ℝ)) : ℝ) : ℂ) * (τ : ℂ) := by push_cast; ring
    rw [h1, h2, h3, h4]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      zero_add, UpperHalfPlane.coe_im]; ring
  rw [him_form, him_form] at him_eq
  have h2pi_tau : 2 * Real.pi * τ.im ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) τ.im_pos.ne'
  have hlin : (1 / 2 : ℝ) - (0 : ℝ) / (p : ℝ) + (n₀ : ℝ) =
      (1 / 2 : ℝ) - (1 : ℝ) / (p : ℝ) + (n₁ : ℝ) := mul_left_cancel₀ h2pi_tau (by linarith)
  have hpR_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.ne_zero
  have hZ : (p : ℤ) * (n₁ - n₀) = 1 := by
    exact_mod_cast (by push_cast; field_simp [hpR_ne] at hlin ⊢; linarith :
      ((p : ℝ)) * ((n₁ - n₀ : ℤ) : ℝ) = 1)
  have hle := Int.le_of_dvd zero_lt_one ⟨n₁ - n₀, hZ.symm⟩
  omega

theorem explicitThetaBasis_vec_ne_zero (p : ℕ+) (hp : 2 ≤ (p : ℕ)) (τ : ℍ) (z : ℂ) :
    (fun j : Fin p ↦ explicitThetaBasis p τ j z) ≠ 0 := by
  intro hzero
  obtain ⟨j, hj⟩ := thetaBasisSection_not_simultaneously_zero τ p hp z
  exact hj (by simpa [explicitThetaBasis_apply] using congr_fun hzero j)

/-! ### 5. Explicit Projective Map, Rank-1 Projector, and Tight-Binding Hamiltonian -/

/-- Explicit projective map `f_p : BZ² → ℙ ℂ (Fin p → ℂ)` given by
`k ↦ [a_0(z) : ... : a_{p-1}(z)]`. -/
def explicitProjMap (p : ℕ+) (hp : 2 ≤ (p : ℕ)) (τ : ℍ) (k : Fin 2 → ℝ) :
    ℙ ℂ (Fin p → ℂ) :=
  Projectivization.mk ℂ (fun j : Fin p ↦ explicitThetaBasis p τ j (toComplexCoord τ k))
    (explicitThetaBasis_vec_ne_zero p hp τ (toComplexCoord τ k))

theorem explicitProjMap_def (p : ℕ+) (hp : 2 ≤ (p : ℕ)) :
    explicitProjMap p hp = fun (τ : ℍ) (k : Fin 2 → ℝ) ↦
      Projectivization.mk ℂ (fun j : Fin p ↦ explicitThetaBasis p τ j (toComplexCoord τ k))
        (explicitThetaBasis_vec_ne_zero p hp τ (toComplexCoord τ k)) := by
  unfold explicitProjMap; rfl

@[simp] theorem explicitProjMap_apply (p : ℕ+) (hp : 2 ≤ (p : ℕ)) (τ : ℍ) (k : Fin 2 → ℝ) :
    explicitProjMap p hp τ k =
      Projectivization.mk ℂ (fun j : Fin p ↦ explicitThetaBasis p τ j (toComplexCoord τ k))
        (explicitThetaBasis_vec_ne_zero p hp τ (toComplexCoord τ k)) := by
  unfold explicitProjMap; rfl

/-- Reciprocal-lattice double periodicity of `explicitProjMap p hp τ` in `ℙ ℂ (Fin p → ℂ)`. -/
theorem explicitProjMap_periodic (p : ℕ+) (hp : 2 ≤ (p : ℕ)) (τ : ℍ) (G : ℤ × ℤ)
    (k : Fin 2 → ℝ) :
    explicitProjMap p hp τ
        (fun i ↦ k i + 2 * Real.pi * if i = 0 then (G.1 : ℝ) else (G.2 : ℝ)) =
      explicitProjMap p hp τ k := by
  let k' : Fin 2 → ℝ := fun i ↦ k i + 2 * Real.pi * if i = 0 then (G.1 : ℝ) else (G.2 : ℝ)
  have hk' : toComplexCoord τ k' = toComplexCoord τ k + latticeShift τ G := by
    simp [k', toComplexCoord_apply, latticeShift_apply]; ring
  have hmult := ((isHolomorphicMultiplier_iff _ _).mp
    (isHolomorphicMultiplier_explicitBundleLPowMultiplier p τ)).2.1
  have hper := IsBundleSection.projectiveMap_periodic hmult
    (fun j : Fin p ↦ explicitThetaBasis_isBundleSection p τ j) G (toComplexCoord τ k)
    (explicitThetaBasis_vec_ne_zero p hp τ (toComplexCoord τ k))
  simp only [explicitProjMap_apply]; rw [hk']; exact hper.2 _

/-- Rank-1 Hermitian band projector `P_p(k)`. -/
def explicitBandProjector (p : ℕ+) (τ : ℍ) (k : Fin 2 → ℝ) :
    Matrix (Fin p) (Fin p) ℂ :=
  holoBandProjector (fun j : Fin p ↦ thetaBasisSection p j τ) τ k

theorem explicitBandProjector_def :
    explicitBandProjector = fun (p : ℕ+) (τ : ℍ) (k : Fin 2 → ℝ) ↦
      holoBandProjector (fun j : Fin p ↦ thetaBasisSection p j τ) τ k := by
  unfold explicitBandProjector; rfl

@[simp] theorem explicitBandProjector_apply (p : ℕ+) (τ : ℍ) (k : Fin 2 → ℝ) :
    explicitBandProjector p τ k =
      holoBandProjector (fun j : Fin p ↦ thetaBasisSection p j τ) τ k := by
  unfold explicitBandProjector; rfl

/-- Matrix entry formula `⟨i | P_p(z) | j⟩ = a_i(z) \overline{a_j(z)} / ∑_l |a_l(z)|²`. -/
theorem explicitBandProjector_entry (p : ℕ+) (τ : ℍ) (k : Fin 2 → ℝ) (i j : Fin p) :
    explicitBandProjector p τ k i j =
      thetaBasisSection p i τ (toComplexCoord τ k) *
          star (thetaBasisSection p j τ (toComplexCoord τ k)) /
        ((sumSqNorm (explicitThetaBasis p τ) (toComplexCoord τ k) : ℝ) : ℂ) := by
  rw [explicitBandProjector_apply, holoBandProjector_apply,
    TauCeti.rankOneHermitianProjector_apply]
  congr 1
  simp only [dotProduct, Pi.star_apply, sumSqNorm_apply, explicitThetaBasis_apply,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.normSq_eq_norm_sq]

theorem explicitBandProjector_eq_hermitianProjector (p : ℕ+) (hp : 2 ≤ (p : ℕ)) (τ : ℍ)
    (k : Fin 2 → ℝ) :
    explicitBandProjector p τ k =
      Projectivization.hermitianProjector (explicitProjMap p hp τ k) := by
  rw [explicitBandProjector_apply, holoBandProjector_apply, explicitProjMap_apply,
    Projectivization.hermitianProjector_mk]
  rfl

theorem explicitBandProjector_mem_hermitianProjectorLocus (p : ℕ+) (hp : 2 ≤ (p : ℕ)) (τ : ℍ)
    (k : Fin 2 → ℝ) :
    explicitBandProjector p τ k ∈ TauCeti.hermitianProjectorLocus (Fin p) ℂ := by
  rw [explicitBandProjector_eq_hermitianProjector p hp τ k]
  exact Projectivization.hermitianProjector_mem_hermitianProjectorLocus _

theorem explicitBandProjector_periodic (p : ℕ+) (hp : 2 ≤ (p : ℕ)) (τ : ℍ) (G : ℤ × ℤ)
    (k : Fin 2 → ℝ) :
    explicitBandProjector p τ
        (fun i ↦ k i + 2 * Real.pi * if i = 0 then (G.1 : ℝ) else (G.2 : ℝ)) =
      explicitBandProjector p τ k := by
  rw [explicitBandProjector_eq_hermitianProjector p hp,
    explicitBandProjector_eq_hermitianProjector p hp, explicitProjMap_periodic]

/-- Flat-dispersion momentum-space tight-binding Hamiltonian `H(k) = I_p - 2 P_p(k)`. -/
def explicitTightBindingHamiltonian (p : ℕ+) (τ : ℍ) (k : Fin 2 → ℝ) :
    Matrix (Fin p) (Fin p) ℂ :=
  (1 : Matrix (Fin p) (Fin p) ℂ) - (2 : ℂ) • explicitBandProjector p τ k

theorem explicitTightBindingHamiltonian_def :
    explicitTightBindingHamiltonian = fun (p : ℕ+) (τ : ℍ) (k : Fin 2 → ℝ) ↦
      (1 : Matrix (Fin p) (Fin p) ℂ) - (2 : ℂ) • explicitBandProjector p τ k := by
  unfold explicitTightBindingHamiltonian; rfl

@[simp] theorem explicitTightBindingHamiltonian_apply (p : ℕ+) (τ : ℍ) (k : Fin 2 → ℝ) :
    explicitTightBindingHamiltonian p τ k =
      (1 : Matrix (Fin p) (Fin p) ℂ) - (2 : ℂ) • explicitBandProjector p τ k := by
  unfold explicitTightBindingHamiltonian; rfl

theorem explicitTightBindingHamiltonian_periodic (p : ℕ+) (hp : 2 ≤ (p : ℕ)) (τ : ℍ)
    (G : ℤ × ℤ) (k : Fin 2 → ℝ) :
    explicitTightBindingHamiltonian p τ
        (fun i ↦ k i + 2 * Real.pi * if i = 0 then (G.1 : ℝ) else (G.2 : ℝ)) =
      explicitTightBindingHamiltonian p τ k := by
  simp only [explicitTightBindingHamiltonian_apply, explicitBandProjector_periodic p hp]

theorem explicitTightBindingHamiltonian_hermitian_and_sq (p : ℕ+) (hp : 2 ≤ (p : ℕ)) (τ : ℍ)
    (k : Fin 2 → ℝ) :
    (explicitTightBindingHamiltonian p τ k).IsHermitian ∧
      (explicitTightBindingHamiltonian p τ k) ^ 2 = (1 : Matrix (Fin p) (Fin p) ℂ) := by
  have hmem := explicitBandProjector_mem_hermitianProjectorLocus p hp τ k
  obtain ⟨⟨hidem, hsa⟩, _⟩ := (TauCeti.mem_hermitianProjectorLocus).mp hmem
  have hH_adj : (explicitBandProjector p τ k).IsHermitian := by
    rw [Matrix.IsHermitian, ← star_eq_conjTranspose]; exact hsa
  refine ⟨?_, ?_⟩
  · rw [explicitTightBindingHamiltonian_apply, Matrix.IsHermitian, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hH_adj.eq]
    norm_num
  · rw [explicitTightBindingHamiltonian_apply, sq, sub_mul, mul_sub, one_mul,
      Matrix.smul_mul, Matrix.mul_smul, mul_sub, mul_one, one_mul, smul_sub,
      mul_smul_comm, smul_smul, ← sq, hidem.eq]
    norm_num; module

end
end
end Papers.arxiv_2107_09039
