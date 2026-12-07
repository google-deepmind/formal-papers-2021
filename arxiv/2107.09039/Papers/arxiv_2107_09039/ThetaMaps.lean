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

public import PaperLib.Analysis.Complex.JacobiTheta.ThetaZeros
public import PaperLib.Analysis.Complex.JacobiTheta.ThetaQuotients
public import Mathlib.Analysis.Meromorphic.Order
public import Papers.arxiv_2107_09039.BandGeometry
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import TauCeti.LinearAlgebra.Projectivization.HermitianProjector
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Jacobi Theta Maps and Two-Band Quasi-Kähler Models

This module formalizes the theta-function constructions and projective holomorphic maps of
Mera and Ozawa (`arXiv:2107.09039v2`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Jacobi theta functions & characteristics**: `theta` (wrapping `jacobiTheta₂`),
  `thetaChar`, quasi-periodicity under lattice translations `m + n * τ`, and basis sections
  `thetaBasisSection` on `L^{⊗ p}` with their multiplier transformations.
- **Zeros, non-vanishing & translated theta functions**: the simple half-period zero
  `(1 + τ) / 2`, lattice zeros, non-vanishing via the unit-interval Fourier integral
  `∫ x in 0..1, θ(x, τ) = 1`, and `translatedTheta` (delegated to `PaperLib.Complex` in
  `ThetaZeros`).
- **Meromorphic quotients, uniqueness & existence**: `thetaRatio` (delegated to
  `PaperLib.Complex.thetaQuotient` in `ThetaQuotients`), double periodicity under `(2π, 2πτ)`
  if and only if `∑ x_i - ∑ y_j ∈ ℤ`, Liouville constancy (`doublyPeriodic_entire_const`),
  uniqueness up to a multiplicative constant (`thetaRatio_unique_up_to_const`), and existence of
  a theta-ratio representation for every meromorphic doubly-periodic function
  (`exists_thetaRatio_of_meromorphic_doublyPeriodic`).
- **Two-band Bloch Hamiltonian & quasi-Kähler saturation**: the Bloch sphere vector
  `blochSphereVec`, `twoBandHamiltonian` built from `TauCeti.pauli`, flat eigenvalues `∓ ε`,
  the lower-band rank-1 projector via `TauCeti.rankOneHermitianProjector`, exact metric and
  Berry curvature saturation `√(det g) = ω_{12} ≥ 0`, and degeneracy of entire doubly-periodic
  models.
- **General `n`-band projective theta maps**: `nBandThetaLift`, common multiplier
  transformation under `∑_r (x_{i,r} - x_{k,r}) ∈ ℤ`, projective double periodicity in
  `Projectivization ℂ (Fin n → ℂ)`, universal representation of holomorphic line-bundle
  sections (`exists_nBandThetaProjectiveMap_of_holomorphicSections`), and biholomorphism
  covariance of complex-structure intertwining.
-/

public section

namespace Papers.arxiv_2107_09039

open PaperLib.Complex
open scoped ComplexConjugate Matrix Topology

noncomputable section

/-! ### 1. Jacobi Theta Function and Theta Functions with Characteristics -/

/-- Jacobi theta function `θ(z, τ) = ∑_{n ∈ ℤ} exp(π i n² τ + 2 π i n z)` for `τ` in the upper
half-plane. -/
def theta (z : ℂ) (τ : UpperHalfPlane) : ℂ := jacobiTheta₂ z (τ : ℂ)

theorem theta_apply (z : ℂ) (τ : UpperHalfPlane) : theta z τ = jacobiTheta₂ z (τ : ℂ) := by
  unfold theta; rfl

/-- Fourier series representation of `theta z τ`. -/
theorem hasSum_theta (z : ℂ) (τ : UpperHalfPlane) :
    HasSum
      (fun n : ℤ ↦ Complex.exp
        (2 * Real.pi * Complex.I * (n : ℂ) * z + Real.pi * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ)))
      (theta z τ) :=
  hasSum_jacobiTheta₂_term z τ.im_pos

/-- For every `τ` in the upper half-plane, `z ↦ theta z τ` is entire. -/
@[fun_prop]
theorem differentiable_theta (τ : UpperHalfPlane) : Differentiable ℂ (fun z ↦ theta z τ) :=
  fun z ↦ differentiableAt_jacobiTheta₂_fst z τ.im_pos

/-- Unit real translation invariance `θ(z + 1, τ) = θ(z, τ)`. -/
theorem theta_add_one (z : ℂ) (τ : UpperHalfPlane) : theta (z + 1) τ = theta z τ :=
  jacobiTheta₂_add_left z τ

/-- Negative unit real translation invariance `θ(z - 1, τ) = θ(z, τ)`. -/
theorem theta_sub_one (z : ℂ) (τ : UpperHalfPlane) : theta (z - 1) τ = theta z τ := by
  have h := theta_add_one (z - 1) τ
  simpa [sub_add_cancel] using h.symm

/-- Quasi-periodicity under `z ↦ z + τ`. -/
theorem theta_add_tau (z : ℂ) (τ : UpperHalfPlane) :
    theta (z + (τ : ℂ)) τ = Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) + 2 * z)) * theta z τ :=
  jacobiTheta₂_add_left' z τ

/-- Quasi-periodicity under `z ↦ z - τ`. -/
theorem theta_sub_tau (z : ℂ) (τ : UpperHalfPlane) :
    theta (z - (τ : ℂ)) τ = Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) - 2 * z)) * theta z τ := by
  have h := theta_add_tau (z - (τ : ℂ)) τ
  rw [sub_add_cancel] at h
  rw [h, ← mul_assoc, ← Complex.exp_add]
  have hexp :
      -Real.pi * Complex.I * ((τ : ℂ) - 2 * z) +
        -Real.pi * Complex.I * ((τ : ℂ) + 2 * (z - (τ : ℂ))) = 0 := by ring
  rw [hexp, Complex.exp_zero, one_mul]

/-- Evenness `θ(-z, τ) = θ(z, τ)`. -/
theorem theta_neg (z : ℂ) (τ : UpperHalfPlane) : theta (-z) τ = theta z τ :=
  jacobiTheta₂_neg_left z τ

/-- Integer translation invariance `θ(z + m, τ) = θ(z, τ)` for `m : ℤ`. -/
theorem theta_add_int (z : ℂ) (τ : UpperHalfPlane) (m : ℤ) :
    theta (z + (m : ℂ)) τ = theta z τ := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih => push_cast at ih ⊢; rw [← add_assoc, theta_add_one, ih]
  | pred k ih => push_cast at ih ⊢; rw [← add_sub_assoc, theta_sub_one, ih]

/-- Quasi-periodicity under `z ↦ z + n * τ` for `n : ℤ`. -/
theorem theta_add_int_mul_tau (z : ℂ) (τ : UpperHalfPlane) (n : ℤ) :
    theta (z + (n : ℂ) * (τ : ℂ)) τ =
      Complex.exp (-Real.pi * Complex.I * (τ : ℂ) * (n : ℂ) ^ 2 -
        2 * Real.pi * Complex.I * (n : ℂ) * z) * theta z τ := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    have hstep : z + ((k : ℂ) + 1) * (τ : ℂ) = (z + (k : ℂ) * (τ : ℂ)) + (τ : ℂ) := by ring
    rw [hstep, theta_add_tau, ih, ← mul_assoc, ← Complex.exp_add]; congr 2; ring
  | pred k ih =>
    push_cast at ih ⊢
    have hstep : z + (-(k : ℂ) - 1) * (τ : ℂ) = (z + -(k : ℂ) * (τ : ℂ)) - (τ : ℂ) := by ring
    rw [hstep, theta_sub_tau, ih, ← mul_assoc, ← Complex.exp_add]; congr 2; ring

/-- Full lattice quasi-periodicity `θ(z + m + n τ, τ)` for `m, n : ℤ`. -/
theorem theta_quasiPeriodic (z : ℂ) (τ : UpperHalfPlane) (m n : ℤ) :
    theta (z + (m : ℂ) + (n : ℂ) * (τ : ℂ)) τ =
      Complex.exp (-Real.pi * Complex.I * (τ : ℂ) * (n : ℂ) ^ 2 -
        2 * Real.pi * Complex.I * (n : ℂ) * z) * theta z τ := by
  have hshift : z + (m : ℂ) + (n : ℂ) * (τ : ℂ) = (z + (m : ℂ)) + (n : ℂ) * (τ : ℂ) := by ring
  rw [hshift, theta_add_int_mul_tau, theta_add_int]
  congr 1
  have h2pi :
      -Real.pi * Complex.I * (τ : ℂ) * (n : ℂ) ^ 2 -
        2 * Real.pi * Complex.I * (n : ℂ) * (z + (m : ℂ)) =
      (-Real.pi * Complex.I * (τ : ℂ) * (n : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (n : ℂ) * z) +
        ((-n * m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [h2pi, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Theta function with real characteristics `(a, b)`:
`ϑ[a; b](z, τ) = exp(π i a² τ + 2 π i a (z + b)) θ(z + a τ + b, τ)`. -/
def thetaChar (a b : ℝ) (z : ℂ) (τ : UpperHalfPlane) : ℂ :=
  Complex.exp
      (Real.pi * Complex.I * (a : ℂ) ^ 2 * (τ : ℂ) +
        2 * Real.pi * Complex.I * (a : ℂ) * (z + (b : ℂ))) *
    theta (z + (a : ℂ) * (τ : ℂ) + (b : ℂ)) τ

theorem thetaChar_apply (a b : ℝ) (z : ℂ) (τ : UpperHalfPlane) :
    thetaChar a b z τ =
      Complex.exp
          (Real.pi * Complex.I * (a : ℂ) ^ 2 * (τ : ℂ) +
            2 * Real.pi * Complex.I * (a : ℂ) * (z + (b : ℂ))) *
        theta (z + (a : ℂ) * (τ : ℂ) + (b : ℂ)) τ := by
  unfold thetaChar; rfl

/-- Fourier series expansion of `thetaChar a b z τ`. -/
theorem hasSum_thetaChar (a b : ℝ) (z : ℂ) (τ : UpperHalfPlane) :
    HasSum
      (fun n : ℤ ↦ Complex.exp
        (Complex.I * Real.pi * (τ : ℂ) * ((n : ℂ) + (a : ℂ)) ^ 2 +
          2 * Real.pi * Complex.I * ((n : ℂ) + (a : ℂ)) * (z + (b : ℂ))))
      (thetaChar a b z τ) := by
  have hs := (hasSum_theta (z + (a : ℂ) * (τ : ℂ) + (b : ℂ)) τ).mul_left
    (Complex.exp
      (Real.pi * Complex.I * (a : ℂ) ^ 2 * (τ : ℂ) +
        2 * Real.pi * Complex.I * (a : ℂ) * (z + (b : ℂ))))
  refine hs.congr_fun fun n ↦ ?_
  rw [← Complex.exp_add]; congr 1; ring

/-- For fixed characteristics `(a, b)` and modular parameter `τ`, `z ↦ thetaChar a b z τ` is
entire. -/
@[fun_prop]
theorem differentiable_thetaChar (a b : ℝ) (τ : UpperHalfPlane) :
    Differentiable ℂ (fun z ↦ thetaChar a b z τ) := by
  intro z
  have h1 : DifferentiableAt ℂ
      (fun w : ℂ ↦ Real.pi * Complex.I * (a : ℂ) ^ 2 * (τ : ℂ) +
        2 * Real.pi * Complex.I * (a : ℂ) * (w + (b : ℂ))) z :=
    ((differentiableAt_id.add (differentiableAt_const _)).const_mul _).const_add _
  have h2 : DifferentiableAt ℂ
      (fun w : ℂ ↦ theta (w + (a : ℂ) * (τ : ℂ) + (b : ℂ)) τ) z :=
    (differentiable_theta τ _).comp z
      ((differentiableAt_id.add (differentiableAt_const _)).add (differentiableAt_const _))
  exact h1.cexp.mul h2

/-- Lattice quasi-periodicity of `thetaChar a b` under `z ↦ z + m + n τ` for `m, n : ℤ`. -/
theorem thetaChar_quasiPeriodic (a b : ℝ) (z : ℂ) (τ : UpperHalfPlane) (m n : ℤ) :
    thetaChar a b (z + (m : ℂ) + (n : ℂ) * (τ : ℂ)) τ =
      Complex.exp
          (-Complex.I * Real.pi * (τ : ℂ) * (n : ℂ) ^ 2 -
            2 * Real.pi * Complex.I * (n : ℂ) * z +
            2 * Real.pi * Complex.I * ((a : ℂ) * (m : ℂ) - (b : ℂ) * (n : ℂ))) *
        thetaChar a b z τ := by
  simp only [thetaChar_apply]
  have harg :
      z + (m : ℂ) + (n : ℂ) * (τ : ℂ) + (a : ℂ) * (τ : ℂ) + (b : ℂ) =
        (z + (a : ℂ) * (τ : ℂ) + (b : ℂ)) + (m : ℂ) + (n : ℂ) * (τ : ℂ) := by ring
  rw [harg, theta_quasiPeriodic, ← mul_assoc, ← Complex.exp_add, ← mul_assoc, ← Complex.exp_add]
  congr 2; ring

/-- Holomorphic theta basis section `a_j(z) = ϑ[j/p; 0](p z / (2π), p τ)` for the `p`-th tensor
power line bundle over the complex torus. -/
def thetaBasisSection (p : ℕ+) (j : ℕ) (τ : UpperHalfPlane) (z : ℂ) : ℂ :=
  thetaChar ((j : ℝ) / (p : ℝ)) 0 ((p : ℂ) * z / (2 * Real.pi))
    ⟨(p : ℂ) * (τ : ℂ), by
      simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr p.pos) τ.im_pos⟩

theorem thetaBasisSection_apply (p : ℕ+) (j : ℕ) (τ : UpperHalfPlane) (z : ℂ) :
    thetaBasisSection p j τ z =
      thetaChar ((j : ℝ) / (p : ℝ)) 0 ((p : ℂ) * z / (2 * Real.pi))
        ⟨(p : ℂ) * (τ : ℂ), by
          simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr p.pos) τ.im_pos⟩ := by
  unfold thetaBasisSection; rfl

/-- Holomorphic multiplier transformation of `thetaBasisSection p j τ` under reciprocal lattice
translations `z ↦ z + 2π m + 2π n τ`, independent of the basis index `j`. -/
theorem thetaBasisSection_quasiPeriodic (p : ℕ+) (j : ℕ) (τ : UpperHalfPlane) (z : ℂ) (m n : ℤ) :
    thetaBasisSection p j τ (z + 2 * Real.pi * (m : ℂ) + 2 * Real.pi * (n : ℂ) * (τ : ℂ)) =
      Complex.exp
          (-Real.pi * Complex.I * (τ : ℂ) * (p : ℂ) * (n : ℂ) ^ 2 -
            Complex.I * (n : ℂ) * (p : ℂ) * z) *
        thetaBasisSection p j τ z := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.ne_zero
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by norm_num [Real.pi_ne_zero]
  simp only [thetaBasisSection_apply]
  have harg :
      (p : ℂ) * (z + 2 * Real.pi * (m : ℂ) + 2 * Real.pi * (n : ℂ) * (τ : ℂ)) / (2 * Real.pi) =
        (p : ℂ) * z / (2 * Real.pi) + (((p : ℤ) * m : ℤ) : ℂ) +
          (n : ℂ) * ((⟨(p : ℂ) * (τ : ℂ), by
            simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr p.pos) τ.im_pos⟩ :
              UpperHalfPlane) : ℂ) := by
    push_cast; field_simp [hpi]
  rw [harg, thetaChar_quasiPeriodic]
  congr 1
  have hexp :
      -Complex.I * Real.pi * ((p : ℂ) * (τ : ℂ)) * (n : ℂ) ^ 2 -
          2 * Real.pi * Complex.I * (n : ℂ) * ((p : ℂ) * z / (2 * Real.pi)) +
          2 * Real.pi * Complex.I *
            ((((j : ℝ) / (p : ℝ) : ℝ) : ℂ) * (((p : ℤ) * m : ℤ) : ℂ) - (0 : ℝ) * (n : ℂ)) =
        (-Real.pi * Complex.I * (τ : ℂ) * (p : ℂ) * (n : ℂ) ^ 2 -
          Complex.I * (n : ℂ) * (p : ℂ) * z) +
          ((j : ℤ) * m : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp [hp, hpi]; ring
  simpa only [UpperHalfPlane.coe_mk] using
    (by rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one] :
      Complex.exp
          (-Complex.I * Real.pi * ((p : ℂ) * (τ : ℂ)) * (n : ℂ) ^ 2 -
            2 * Real.pi * Complex.I * (n : ℂ) * ((p : ℂ) * z / (2 * Real.pi)) +
            2 * Real.pi * Complex.I *
              ((((j : ℝ) / (p : ℝ) : ℝ) : ℂ) * (((p : ℤ) * m : ℤ) : ℂ) - (0 : ℝ) * (n : ℂ))) =
        Complex.exp
          (-Real.pi * Complex.I * (τ : ℂ) * (p : ℂ) * (n : ℂ) ^ 2 -
            Complex.I * (n : ℂ) * (p : ℂ) * z))

/-! ### 2. Zeros of `theta`, Non-Vanishing, and Translated Theta Functions -/

/-- Half-period vanishing `θ((1 + τ)/2, τ) = 0`. -/
theorem theta_half_one_add_tau_eq_zero (τ : UpperHalfPlane) :
    theta ((1 + (τ : ℂ)) / 2) τ = 0 :=
  jacobiTheta₂_half_one_add_tau_eq_zero τ

/-- Lattice zeros `θ((1 + τ)/2 + m + n τ, τ) = 0` for all `m, n : ℤ`. -/
theorem theta_lattice_zero (τ : UpperHalfPlane) (m n : ℤ) :
    theta ((1 + (τ : ℂ)) / 2 + (m : ℂ) + (n : ℂ) * (τ : ℂ)) τ = 0 :=
  jacobiTheta₂_lattice_zero τ m n

/-- Simplicity of the half-period zero `(1 + τ)/2` of `theta`: its analytic vanishing order
equals `1`. -/
theorem theta_half_one_add_tau_simple (τ : UpperHalfPlane) :
    analyticOrderNatAt (fun z ↦ theta z τ) ((1 + (τ : ℂ)) / 2) = 1 :=
  analyticOrderNatAt_jacobiTheta₂_half_one_add_tau τ

/-- The unit-interval Fourier average `∫ x in 0..1, θ(x, τ) = 1` for every `τ` in the upper
half-plane. -/
theorem integral_theta_unit_interval (τ : UpperHalfPlane) :
    ∫ x in (0 : ℝ)..1, theta (x : ℂ) τ = 1 :=
  integral_jacobiTheta₂_unit_interval τ

/-- For every `τ` in the upper half-plane, `z ↦ theta z τ` is not identically zero. -/
theorem theta_not_identically_zero (τ : UpperHalfPlane) : ∃ z : ℂ, theta z τ ≠ 0 :=
  jacobiTheta₂_not_identically_zero τ

/-- Translated Jacobi theta function `θ^{(x)}(z) = θ(z - (1 + τ)/2 - x, τ)` whose zeros lie at
the translated lattice `x + ℤ + τ ℤ`. -/
def translatedTheta (x z : ℂ) (τ : UpperHalfPlane) : ℂ :=
  translatedJacobiTheta x z τ

theorem translatedTheta_apply (x z : ℂ) (τ : UpperHalfPlane) :
    translatedTheta x z τ = theta (z - (1 + (τ : ℂ)) / 2 - x) τ :=
  translatedJacobiTheta_apply x z τ

/-- For fixed `x : ℂ` and `τ : UpperHalfPlane`, `z ↦ translatedTheta x z τ` is entire. -/
@[fun_prop]
theorem differentiable_translatedTheta (x : ℂ) (τ : UpperHalfPlane) :
    Differentiable ℂ (fun z ↦ translatedTheta x z τ) :=
  differentiable_translatedJacobiTheta x τ

/-- `translatedTheta x` vanishes at every point `x + m + n τ` of the translated lattice. -/
theorem translatedTheta_zero_at_lattice (x : ℂ) (τ : UpperHalfPlane) (m n : ℤ) :
    translatedTheta x (x + (m : ℂ) + (n : ℂ) * (τ : ℂ)) τ = 0 :=
  translatedJacobiTheta_zero_at_lattice x τ m n

/-- Unit real periodicity `θ^{(x)}(z + 1) = θ^{(x)}(z)`. -/
theorem translatedTheta_add_one (x z : ℂ) (τ : UpperHalfPlane) :
    translatedTheta x (z + 1) τ = translatedTheta x z τ :=
  translatedJacobiTheta_add_one x z τ

/-- Quasi-periodicity of `translatedTheta x` under `z ↦ z + τ`. -/
theorem translatedTheta_add_tau (x z : ℂ) (τ : UpperHalfPlane) :
    translatedTheta x (z + (τ : ℂ)) τ =
      Complex.exp
          (-Real.pi * Complex.I * (τ : ℂ) -
            2 * Real.pi * Complex.I * (z - (1 + (τ : ℂ)) / 2 - x)) *
        translatedTheta x z τ :=
  translatedJacobiTheta_add_tau x z τ

/-- Lattice quasi-periodicity of `translatedTheta x` under `z ↦ z + m + n τ` for `m, n : ℤ`. -/
theorem translatedTheta_quasiPeriodic (x z : ℂ) (τ : UpperHalfPlane) (m n : ℤ) :
    translatedTheta x (z + (m : ℂ) + (n : ℂ) * (τ : ℂ)) τ =
      Complex.exp
          (-Real.pi * Complex.I * (τ : ℂ) * (n : ℂ) ^ 2 -
            2 * Real.pi * Complex.I * (n : ℂ) * (z - (1 + (τ : ℂ)) / 2 - x)) *
        translatedTheta x z τ :=
  translatedJacobiTheta_quasiPeriodic x z τ m n

/-- For every `x : ℂ` and `τ : UpperHalfPlane`, `translatedTheta x · τ` is not identically
zero. -/
theorem translatedTheta_not_identically_zero (x : ℂ) (τ : UpperHalfPlane) :
    ∃ z : ℂ, translatedTheta x z τ ≠ 0 :=
  translatedJacobiTheta_not_identically_zero x τ

/-- Exact zero locus of `translatedTheta x · τ`: `x + ℤ + τ ℤ`. -/
theorem translatedTheta_eq_zero_iff (x z : ℂ) (τ : UpperHalfPlane) :
    translatedTheta x z τ = 0 ↔ ∃ m n : ℤ, z = x + (m : ℂ) + (n : ℂ) * (τ : ℂ) := by
  rw [translatedTheta_apply, theta_apply, jacobiTheta₂_eq_zero_iff]
  refine ⟨fun ⟨m, n, h⟩ ↦ ⟨m + 1, n + 1, ?_⟩, fun ⟨m, n, h⟩ ↦ ⟨m - 1, n - 1, ?_⟩⟩
  · rw [show z = (z - (1 + (τ : ℂ)) / 2 - x) + (1 + (τ : ℂ)) / 2 + x by ring, h]; push_cast; ring
  · rw [h]; push_cast; ring

/-- Exact pointwise meromorphic order of `translatedTheta x · τ`: `1` on `x + ℤ + τ ℤ` and `0`
elsewhere. -/
theorem meromorphicOrderAt_translatedTheta (x z : ℂ) (τ : UpperHalfPlane) :
    meromorphicOrderAt (fun w ↦ translatedTheta x w τ) z =
      @ite _ (∃ m n : ℤ, z = x + (m : ℂ) + (n : ℂ) * (τ : ℂ))
        (Classical.propDecidable _) (1 : WithTop ℤ) (0 : WithTop ℤ) :=
  meromorphicOrderAt_translatedJacobiTheta x z τ

/-! ### 3. Meromorphic Theta Ratios `R(z)` and Double-Periodicity Characterization -/

/-- Quotient of products of translated theta functions
`R(z) = (∏_i θ^{(x_i)}(z / (2π))) / (∏_j θ^{(y_j)}(z / (2π)))` with equal numbers `N` of zeros
and poles. -/
def thetaRatio (N : ℕ) (x y : Fin N → ℂ) (τ : UpperHalfPlane) (z : ℂ) : ℂ :=
  thetaQuotient N x y τ (z / (2 * Real.pi))

theorem thetaRatio_apply (N : ℕ) (x y : Fin N → ℂ) (τ : UpperHalfPlane) (z : ℂ) :
    thetaRatio N x y τ z =
      (∏ i : Fin N, translatedTheta (x i) (z / (2 * Real.pi)) τ) /
        (∏ j : Fin N, translatedTheta (y j) (z / (2 * Real.pi)) τ) :=
  thetaQuotient_apply N x y τ (z / (2 * Real.pi))

private lemma two_pi_ne_zero_complex : (2 * Real.pi : ℂ) ≠ 0 := by norm_num [Real.pi_ne_zero]

/-- Periodicity `R(z + 2π) = R(z)` under the first reciprocal lattice generator. -/
theorem thetaRatio_add_two_pi (N : ℕ) (x y : Fin N → ℂ) (τ : UpperHalfPlane) (z : ℂ) :
    thetaRatio N x y τ (z + 2 * Real.pi) = thetaRatio N x y τ z :=
  (congrArg (thetaQuotient N x y τ)
    (by field_simp [two_pi_ne_zero_complex] :
      (z + 2 * Real.pi) / (2 * Real.pi) = z / (2 * Real.pi) + 1)).trans
    (thetaQuotient_add_one N x y τ _)

/-- Multiplier transformation `R(z + 2π τ) = exp(2π i (∑ x_i - ∑ y_j)) R(z)` under the second
reciprocal lattice generator. -/
theorem thetaRatio_add_two_pi_tau (N : ℕ) (x y : Fin N → ℂ) (τ : UpperHalfPlane) (z : ℂ) :
    thetaRatio N x y τ (z + 2 * Real.pi * (τ : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (∑ i : Fin N, x i - ∑ j : Fin N, y j)) *
        thetaRatio N x y τ z :=
  (congrArg (thetaQuotient N x y τ)
    (by field_simp [two_pi_ne_zero_complex] :
      (z + 2 * Real.pi * (τ : ℂ)) / (2 * Real.pi) = z / (2 * Real.pi) + (τ : ℂ))).trans
    (thetaQuotient_add_tau N x y τ _)

/-- Double periodicity criterion: away from zeros and poles (`thetaRatio N x y τ z ≠ 0`),
`R(z + 2π τ) = R(z)` holds if and only if `∑_i x_i - ∑_j y_j ∈ ℤ`. -/
theorem thetaRatio_doublyPeriodic_iff (N : ℕ) (x y : Fin N → ℂ) (τ : UpperHalfPlane) {z : ℂ}
    (hz : thetaRatio N x y τ z ≠ 0) :
    thetaRatio N x y τ (z + 2 * Real.pi * (τ : ℂ)) = thetaRatio N x y τ z ↔
      ∃ k : ℤ, ∑ i : Fin N, x i - ∑ j : Fin N, y j = (k : ℂ) := by
  change thetaQuotient N x y τ ((z + 2 * Real.pi * (τ : ℂ)) / (2 * Real.pi)) =
      thetaQuotient N x y τ (z / (2 * Real.pi)) ↔ _
  rw [show (z + 2 * Real.pi * (τ : ℂ)) / (2 * Real.pi) = z / (2 * Real.pi) + (τ : ℂ) by
    field_simp [two_pi_ne_zero_complex]]
  exact thetaQuotient_doublyPeriodic_iff N x y τ hz

/-- Any entire function on `ℂ` that is doubly periodic with periods `2π` and `2π τ` (`Im τ > 0`)
is constant, by compactness of the fundamental parallelogram and Liouville's theorem. -/
theorem doublyPeriodic_entire_const {c : ℂ → ℂ} (τ : UpperHalfPlane) (hc : Differentiable ℂ c)
    (h1 : ∀ z : ℂ, c (z + 2 * Real.pi) = c z)
    (h2 : ∀ z : ℂ, c (z + 2 * Real.pi * (τ : ℂ)) = c z) (z w : ℂ) :
    c z = c w := by
  let cScaled : ℂ → ℂ := fun u ↦ c ((2 * Real.pi : ℂ) * u)
  have hcS : Differentiable ℂ cScaled := hc.comp (differentiable_id.const_mul _)
  have hcS1 : ∀ u : ℂ, cScaled (u + 1) = cScaled u := fun u ↦ by
    dsimp only [cScaled]; rw [mul_add, mul_one, h1]
  have hcS2 : ∀ u : ℂ, cScaled (u + (τ : ℂ)) = cScaled u := fun u ↦ by
    dsimp only [cScaled]
    rw [show (2 * Real.pi : ℂ) * (u + (τ : ℂ)) = (2 * Real.pi : ℂ) * u + 2 * Real.pi * (τ : ℂ) by
      ring, h2]
  simpa only [cScaled, mul_div_cancel₀ _ two_pi_ne_zero_complex] using
    eq_const_of_differentiable_doublyPeriodic τ hcS hcS1 hcS2
      (z / (2 * Real.pi)) (w / (2 * Real.pi))

private lemma tendsto_nhdsNE_mul_left {c : ℂ} (hc : c ≠ 0) (w₀ : ℂ) :
    Filter.Tendsto (fun w : ℂ ↦ c * w) (𝓝[≠] w₀) (𝓝[≠] (c * w₀)) := by
  refine tendsto_nhdsWithin_iff.mpr
    ⟨(continuousAt_const.mul continuousAt_id).continuousWithinAt, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with w hw
  simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using fun h ↦ hw (mul_left_cancel₀ hc h)

private lemma tendsto_nhdsNE_div_const {c : ℂ} (hc : c ≠ 0) (z₀ : ℂ) :
    Filter.Tendsto (fun z : ℂ ↦ z / c) (𝓝[≠] z₀) (𝓝[≠] (z₀ / c)) := by
  refine tendsto_nhdsWithin_iff.mpr
    ⟨(continuousAt_id.div_const c).continuousWithinAt, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz hmem
  exact hz <| by calc
    z = z / c * c := (div_mul_cancel₀ z hc).symm
    _ = z₀ / c * c := by rw [Set.mem_singleton_iff.mp hmem]
    _ = z₀ := div_mul_cancel₀ z₀ hc

private lemma meromorphicOrderAt_comp_mul_left {f : ℂ → ℂ} {c : ℂ} (hc : c ≠ 0) (w : ℂ) :
    meromorphicOrderAt (fun u ↦ f (c * u)) w = meromorphicOrderAt f (c * w) := by
  have hd : HasDerivAt (fun u : ℂ ↦ c * u) c w := by simpa using (hasDerivAt_id w).const_mul c
  exact meromorphicOrderAt_comp_of_deriv_ne_zero (by fun_prop) (by rw [hd.deriv]; exact hc)

private lemma meromorphicOrderAt_comp_div_const {f : ℂ → ℂ} {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    meromorphicOrderAt (fun w ↦ f (w / c)) z = meromorphicOrderAt f (z / c) := by
  have hd : HasDerivAt (fun w : ℂ ↦ w / c) (1 / c) z := by
    simpa using (hasDerivAt_id z).div_const c
  exact meromorphicOrderAt_comp_of_deriv_ne_zero (by fun_prop)
    (by rw [hd.deriv]; exact one_div_ne_zero hc)

private lemma rescale_codiscrete_period {g : ℂ → ℂ} {a : ℂ}
    (hg : (fun z ↦ g (z + (2 * Real.pi : ℂ) * a)) =ᶠ[Filter.codiscreteWithin Set.univ] g) :
    (fun w ↦ g ((2 * Real.pi : ℂ) * (w + a))) =ᶠ[Filter.codiscreteWithin Set.univ]
      fun w ↦ g ((2 * Real.pi : ℂ) * w) := by
  rw [eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE] at hg ⊢
  intro w₀ _
  filter_upwards [(tendsto_nhdsNE_mul_left two_pi_ne_zero_complex w₀).eventually
    (hg ((2 * Real.pi : ℂ) * w₀) (Set.mem_univ _))] with w hw _
  rw [mul_add]; exact hw (Set.mem_univ _)

private lemma unscale_nhdsNE_eq {g : ℂ → ℂ} {N : ℕ} {x y : Fin N → ℂ} {τ : UpperHalfPlane}
    {c₀ : ℂ} (h : ∀ w₀ : ℂ, ∀ᶠ w in 𝓝[≠] w₀,
      g ((2 * Real.pi : ℂ) * w) = c₀ * thetaQuotient N x y τ w) (z₀ : ℂ) :
    ∀ᶠ z in 𝓝[≠] z₀, g z = c₀ * thetaRatio N x y τ z := by
  filter_upwards [(tendsto_nhdsNE_div_const two_pi_ne_zero_complex z₀).eventually
    (h (z₀ / (2 * Real.pi)))] with z hz
  change g ((2 * Real.pi : ℂ) * (z / (2 * Real.pi))) =
    c₀ * thetaQuotient N x y τ (z / (2 * Real.pi)) at hz
  rwa [mul_div_cancel₀ _ two_pi_ne_zero_complex] at hz

/-- Uniqueness up to a multiplicative constant: if `g` is meromorphic on `ℂ`, codiscretely
`(2π, 2π τ)`-periodic, and has order at least `meromorphicOrderAt (thetaRatio N x y τ) z`
everywhere for a doubly periodic `thetaRatio N x y τ`, then `g = c₀ * thetaRatio N x y τ`
locally off the discrete singular locus and at every point of mutual analyticity. -/
theorem thetaRatio_unique_up_to_const {g : ℂ → ℂ} (N : ℕ) (x y : Fin N → ℂ)
    (τ : UpperHalfPlane) (hg_mero : MeromorphicOn g Set.univ)
    (hg1 : (fun z ↦ g (z + 2 * Real.pi)) =ᶠ[Filter.codiscreteWithin Set.univ] g)
    (hg2 : (fun z ↦ g (z + 2 * Real.pi * (τ : ℂ))) =ᶠ[Filter.codiscreteWithin Set.univ] g)
    (hcond : ∃ k : ℤ, ∑ i : Fin N, x i - ∑ j : Fin N, y j = (k : ℂ))
    (hord : ∀ z : ℂ, meromorphicOrderAt (thetaRatio N x y τ) z ≤ meromorphicOrderAt g z) :
    ∃ c₀ : ℂ,
      (∀ z₀ : ℂ, ∀ᶠ z in 𝓝[≠] z₀, g z = c₀ * thetaRatio N x y τ z) ∧
      (∀ z : ℂ, AnalyticAt ℂ g z → AnalyticAt ℂ (thetaRatio N x y τ) z →
        g z = c₀ * thetaRatio N x y τ z) ∧
      (∀ z : ℂ, AnalyticAt ℂ g z →
        (∏ j : Fin N, translatedTheta (y j) (z / (2 * Real.pi)) τ) ≠ 0 →
        g z = c₀ * thetaRatio N x y τ z) := by
  have hpi := two_pi_ne_zero_complex
  let gScaled : ℂ → ℂ := fun w ↦ g ((2 * Real.pi : ℂ) * w)
  have hordS : ∀ w : ℂ,
      meromorphicOrderAt (thetaQuotient N x y τ) w ≤ meromorphicOrderAt gScaled w := fun w ↦ by
    have hL : meromorphicOrderAt (thetaQuotient N x y τ) w =
        meromorphicOrderAt (thetaRatio N x y τ) ((2 * Real.pi : ℂ) * w) := by
      change meromorphicOrderAt (thetaQuotient N x y τ) w =
        meromorphicOrderAt (fun z ↦ thetaQuotient N x y τ (z / (2 * Real.pi)))
          ((2 * Real.pi : ℂ) * w)
      rw [meromorphicOrderAt_comp_div_const hpi, mul_div_cancel_left₀ _ hpi]
    rw [hL, meromorphicOrderAt_comp_mul_left hpi w]; exact hord ((2 * Real.pi : ℂ) * w)
  obtain ⟨c₀, hc_nhds, _, hc_den⟩ := thetaQuotient_unique_up_to_const N x y τ
    (hg_mero.comp_analyticOnNhd (fun _ _ ↦ by fun_prop) (fun _ _ ↦ Set.mem_univ _))
    (rescale_codiscrete_period (a := 1) (by simpa [mul_one] using hg1))
    (rescale_codiscrete_period (a := (τ : ℂ)) (by simpa [mul_assoc] using hg2))
    hcond hordS
  refine ⟨c₀, unscale_nhdsNE_eq hc_nhds, ?_, ?_⟩
  · intro z hgz hRz
    exact ((hgz.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      (continuousAt_const.mul hRz.continuousAt)).mp
      (unscale_nhdsNE_eq hc_nhds z)).eq_of_nhds
  · intro z hgz hden
    have h := hc_den (z / (2 * Real.pi)) (hgz.comp_of_eq (by fun_prop) (mul_div_cancel₀ z hpi)) hden
    change g ((2 * Real.pi : ℂ) * (z / (2 * Real.pi))) =
      c₀ * thetaQuotient N x y τ (z / (2 * Real.pi)) at h
    rwa [mul_div_cancel₀ z hpi] at h

/-- Pointwise-periodicity variant of `thetaRatio_unique_up_to_const`. -/
theorem thetaRatio_unique_up_to_const_of_periodic {g : ℂ → ℂ} (N : ℕ) (x y : Fin N → ℂ)
    (τ : UpperHalfPlane) (hg_mero : MeromorphicOn g Set.univ)
    (h1 : ∀ z : ℂ, g (z + 2 * Real.pi) = g z)
    (h2 : ∀ z : ℂ, g (z + 2 * Real.pi * (τ : ℂ)) = g z)
    (hcond : ∃ k : ℤ, ∑ i : Fin N, x i - ∑ j : Fin N, y j = (k : ℂ))
    (hord : ∀ z : ℂ, meromorphicOrderAt (thetaRatio N x y τ) z ≤ meromorphicOrderAt g z) :
    ∃ c₀ : ℂ,
      (∀ z₀ : ℂ, ∀ᶠ z in 𝓝[≠] z₀, g z = c₀ * thetaRatio N x y τ z) ∧
      (∀ z : ℂ, AnalyticAt ℂ g z → AnalyticAt ℂ (thetaRatio N x y τ) z →
        g z = c₀ * thetaRatio N x y τ z) ∧
      (∀ z : ℂ, AnalyticAt ℂ g z →
        (∏ j : Fin N, translatedTheta (y j) (z / (2 * Real.pi)) τ) ≠ 0 →
        g z = c₀ * thetaRatio N x y τ z) :=
  thetaRatio_unique_up_to_const N x y τ hg_mero
    (Filter.Eventually.of_forall h1) (Filter.Eventually.of_forall h2) hcond hord

/-- Representation of arbitrary meromorphic doubly-periodic functions (`main.tex:243`): every
meromorphic `(2π, 2π τ)`-periodic function `g : ℂ → ℂ` equals `c₀ * thetaRatio N x y τ` for
some `N`, parameters `x, y : Fin N → ℂ` satisfying `∑ x_i - ∑ y_j ∈ ℤ` with disjoint
modulo-lattice supports, and scalar `c₀ : ℂ`. -/
theorem exists_thetaRatio_of_meromorphic_doublyPeriodic {g : ℂ → ℂ} (τ : UpperHalfPlane)
    (hg_mero : MeromorphicOn g Set.univ)
    (hg1 : (fun z ↦ g (z + 2 * Real.pi)) =ᶠ[Filter.codiscreteWithin Set.univ] g)
    (hg2 : (fun z ↦ g (z + 2 * Real.pi * (τ : ℂ))) =ᶠ[Filter.codiscreteWithin Set.univ] g) :
    ∃ (N : ℕ) (x y : Fin N → ℂ) (c₀ : ℂ),
      (∃ k : ℤ, ∑ i : Fin N, x i - ∑ j : Fin N, y j = (k : ℂ)) ∧
      (∀ i j : Fin N, ∀ m n : ℤ, x i - y j ≠ (m : ℂ) + (n : ℂ) * (τ : ℂ)) ∧
      (∀ z₀ : ℂ, ∀ᶠ z in 𝓝[≠] z₀, g z = c₀ * thetaRatio N x y τ z) ∧
      (∀ z : ℂ, AnalyticAt ℂ g z → g z = c₀ * thetaRatio N x y τ z) ∧
      (c₀ ≠ 0 → ∀ z : ℂ, AnalyticAt ℂ g z →
        (∏ j : Fin N, translatedTheta (y j) (z / (2 * Real.pi)) τ) ≠ 0) ∧
      (∀ z : ℂ, meromorphicOrderAt g z =
        meromorphicOrderAt (fun w ↦ c₀ * thetaRatio N x y τ w) z) := by
  have hpi := two_pi_ne_zero_complex
  let gScaled : ℂ → ℂ := fun w ↦ g ((2 * Real.pi : ℂ) * w)
  obtain ⟨N, x, y, c₀, hsum, hdisj, h_nhds, h_an, h_den, h_ord⟩ :=
    exists_thetaQuotient_of_meromorphic_doublyPeriodic τ
      (hg_mero.comp_analyticOnNhd (fun _ _ ↦ by fun_prop) (fun _ _ ↦ Set.mem_univ _))
      (rescale_codiscrete_period (a := 1) (by simpa [mul_one] using hg1))
      (rescale_codiscrete_period (a := (τ : ℂ)) (by simpa [mul_assoc] using hg2))
  refine ⟨N, x, y, c₀, hsum, hdisj, unscale_nhdsNE_eq h_nhds, ?_, ?_, ?_⟩
  · intro z hgz
    have h := h_an (z / (2 * Real.pi)) (hgz.comp_of_eq (by fun_prop) (mul_div_cancel₀ z hpi))
    change g ((2 * Real.pi : ℂ) * (z / (2 * Real.pi))) =
      c₀ * thetaQuotient N x y τ (z / (2 * Real.pi)) at h
    rwa [mul_div_cancel₀ z hpi] at h
  · intro hc₀ z hgz
    exact h_den hc₀ (z / (2 * Real.pi)) (hgz.comp_of_eq (by fun_prop) (mul_div_cancel₀ z hpi))
  · intro z
    have hL : meromorphicOrderAt g z = meromorphicOrderAt gScaled (z / (2 * Real.pi)) := by
      have hg_eq : g = (fun w ↦ gScaled (w / (2 * Real.pi))) := by
        ext w; dsimp only [gScaled]; rw [mul_div_cancel₀ _ hpi]
      rw [hg_eq, meromorphicOrderAt_comp_div_const hpi z]
    have hR : meromorphicOrderAt (fun w ↦ c₀ * thetaRatio N x y τ w) z =
        meromorphicOrderAt (fun u ↦ c₀ * thetaQuotient N x y τ u) (z / (2 * Real.pi)) :=
      meromorphicOrderAt_comp_div_const (f := fun u ↦ c₀ * thetaQuotient N x y τ u) hpi z
    rw [hL, hR]
    exact h_ord (z / (2 * Real.pi))

/-- Pointwise-periodicity variant of `exists_thetaRatio_of_meromorphic_doublyPeriodic`. -/
theorem exists_thetaRatio_of_meromorphic_periodic {g : ℂ → ℂ} (τ : UpperHalfPlane)
    (hg_mero : MeromorphicOn g Set.univ)
    (h1 : ∀ z : ℂ, g (z + 2 * Real.pi) = g z)
    (h2 : ∀ z : ℂ, g (z + 2 * Real.pi * (τ : ℂ)) = g z) :
    ∃ (N : ℕ) (x y : Fin N → ℂ) (c₀ : ℂ),
      (∃ k : ℤ, ∑ i : Fin N, x i - ∑ j : Fin N, y j = (k : ℂ)) ∧
      (∀ i j : Fin N, ∀ m n : ℤ, x i - y j ≠ (m : ℂ) + (n : ℂ) * (τ : ℂ)) ∧
      (∀ z₀ : ℂ, ∀ᶠ z in 𝓝[≠] z₀, g z = c₀ * thetaRatio N x y τ z) ∧
      (∀ z : ℂ, AnalyticAt ℂ g z → g z = c₀ * thetaRatio N x y τ z) ∧
      (c₀ ≠ 0 → ∀ z : ℂ, AnalyticAt ℂ g z →
        (∏ j : Fin N, translatedTheta (y j) (z / (2 * Real.pi)) τ) ≠ 0) ∧
      (∀ z : ℂ, meromorphicOrderAt g z =
        meromorphicOrderAt (fun w ↦ c₀ * thetaRatio N x y τ w) z) :=
  exists_thetaRatio_of_meromorphic_doublyPeriodic τ hg_mero
    (Filter.Eventually.of_forall h1) (Filter.Eventually.of_forall h2)

/-! ### 4. Two-Band Bloch Hamiltonian and Quasi-Kähler Models -/

/-- Stereographic Bloch sphere unit vector `n(R) ∈ S² ⊂ ℝ³` associated to `R ∈ ℂ`. -/
def blochSphereVec (R : ℂ) : Fin 3 → ℝ :=
  (1 / (1 + Complex.normSq R)) • ![2 * R.re, 2 * R.im, 1 - Complex.normSq R]

theorem blochSphereVec_apply (R : ℂ) (i : Fin 3) :
    blochSphereVec R i =
      (1 / (1 + Complex.normSq R)) * (![2 * R.re, 2 * R.im, 1 - Complex.normSq R] i) := by
  unfold blochSphereVec; rfl

private theorem one_add_normSq_pos (R : ℂ) : 0 < 1 + Complex.normSq R := by
  linarith [Complex.normSq_nonneg R]

/-- `blochSphereVec R` lies on the unit sphere `S² ⊂ ℝ³`. -/
theorem blochSphereVec_normSq (R : ℂ) : ∑ i : Fin 3, (blochSphereVec R i) ^ 2 = 1 := by
  have hden : 1 + Complex.normSq R ≠ 0 := (one_add_normSq_pos R).ne'
  simp [Fin.sum_univ_three, blochSphereVec_apply]
  have hreim : R.re ^ 2 + R.im ^ 2 = Complex.normSq R := by rw [Complex.normSq_apply]; ring
  field_simp [hden]; linear_combination 4 * hreim

/-- Two-band Bloch Hamiltonian `H = -ε (n(R) · σ)` constructed via `TauCeti.pauli`. -/
def twoBandHamiltonian (eps : ℝ) (R : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-eps : ℝ) • TauCeti.pauli (blochSphereVec R)

theorem twoBandHamiltonian_apply (eps : ℝ) (R : ℂ) :
    twoBandHamiltonian eps R = (-eps : ℝ) • TauCeti.pauli (blochSphereVec R) := by
  unfold twoBandHamiltonian; rfl

/-- `twoBandHamiltonian eps R` is Hermitian for every `eps : ℝ` and `R : ℂ`. -/
theorem isHermitian_twoBandHamiltonian (eps : ℝ) (R : ℂ) :
    (twoBandHamiltonian eps R).IsHermitian := by
  rw [twoBandHamiltonian_apply, Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial]
  exact congr_arg ((-eps : ℝ) • ·) (TauCeti.isHermitian_pauli (blochSphereVec R))

/-- Flat band spectrum `H² = ε² I₂` of `twoBandHamiltonian eps R`. -/
theorem twoBandHamiltonian_sq (eps : ℝ) (R : ℂ) :
    (twoBandHamiltonian eps R) ^ 2 = ((eps ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [sq, twoBandHamiltonian_apply, ← Complex.coe_smul, smul_mul_smul_comm,
    TauCeti.pauli_mul_self, smul_smul]
  have hdot : blochSphereVec R ⬝ᵥ blochSphereVec R = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using blochSphereVec_normSq R
  rw [hdot]; push_cast; ring_nf

/-- Unnormalized lower-band Bloch eigenvector `(1, R)` of `twoBandHamiltonian eps R`. -/
def twoBandLowerState (R : ℂ) : Fin 2 → ℂ := ![1, R]

theorem twoBandLowerState_apply (R : ℂ) : twoBandLowerState R = ![1, R] := by
  unfold twoBandLowerState; rfl

/-- `twoBandLowerState R` is everywhere nonzero. -/
theorem twoBandLowerState_ne_zero (R : ℂ) : twoBandLowerState R ≠ 0 := by
  intro h; have h0 := congr_fun h 0; simp [twoBandLowerState_apply] at h0

/-- Unnormalized upper-band Bloch eigenvector `(-R̄, 1)` of `twoBandHamiltonian eps R`. -/
def twoBandUpperState (R : ℂ) : Fin 2 → ℂ := ![-star R, 1]

theorem twoBandUpperState_apply (R : ℂ) : twoBandUpperState R = ![-star R, 1] := by
  unfold twoBandUpperState; rfl

/-- `twoBandUpperState R` is everywhere nonzero. -/
theorem twoBandUpperState_ne_zero (R : ℂ) : twoBandUpperState R ≠ 0 := by
  intro h; have h1 := congr_fun h 1; simp [twoBandUpperState_apply] at h1

/-- `twoBandLowerState R = (1, R)` is an eigenvector of `twoBandHamiltonian eps R` with
eigenvalue `-ε`. -/
theorem twoBandHamiltonian_mulVec_lower (eps : ℝ) (R : ℂ) :
    twoBandHamiltonian eps R *ᵥ twoBandLowerState R = (-eps : ℝ) • twoBandLowerState R := by
  have hden : 1 + Complex.normSq R ≠ 0 := (one_add_normSq_pos R).ne'
  rw [twoBandHamiltonian_apply, ← Complex.coe_smul, Matrix.smul_mulVec, TauCeti.pauli_apply,
    twoBandLowerState_apply, ← Complex.coe_smul]
  congr 1; ext i
  fin_cases i <;>
    (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, blochSphereVec_apply,
       Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
     apply Complex.ext <;> simp [Complex.normSq_apply] <;> field_simp [hden] <;> ring)

/-- `twoBandUpperState R = (-R̄, 1)` is an eigenvector of `twoBandHamiltonian eps R` with
eigenvalue `+ε`. -/
theorem twoBandHamiltonian_mulVec_upper (eps : ℝ) (R : ℂ) :
    twoBandHamiltonian eps R *ᵥ twoBandUpperState R = eps • twoBandUpperState R := by
  have hden : 1 + Complex.normSq R ≠ 0 := (one_add_normSq_pos R).ne'
  rw [twoBandHamiltonian_apply, ← Complex.coe_smul, Matrix.smul_mulVec, TauCeti.pauli_apply,
    twoBandUpperState_apply, ← Complex.coe_smul]
  have hneg : ((-eps : ℝ) : ℂ) = -((eps : ℝ) : ℂ) := by push_cast; ring
  rw [hneg, neg_smul, ← smul_neg]
  congr 1
  ext i
  fin_cases i <;>
    (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, blochSphereVec_apply,
       Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.neg_apply]
     apply Complex.ext <;> simp [Complex.normSq_apply] <;> field_simp [hden] <;> ring)

/-- Explicit matrix formula for the lower-band rank-1 Hermitian projector
`P_R = TauCeti.rankOneHermitianProjector (1, R)`. -/
theorem twoBandLowerProjector_eq_matrix (R : ℂ) :
    TauCeti.rankOneHermitianProjector (twoBandLowerState R) =
      ((1 / (1 + Complex.normSq R) : ℝ) : ℂ) • !![1, star R; R, (Complex.normSq R : ℂ)] := by
  have hdot :
      star (twoBandLowerState R) ⬝ᵥ twoBandLowerState R = ((1 + Complex.normSq R : ℝ) : ℂ) := by
    simp [dotProduct, Fin.sum_univ_two, twoBandLowerState_apply, ← Complex.normSq_eq_conj_mul_self]
  ext i j
  rw [TauCeti.rankOneHermitianProjector_apply, hdot]
  fin_cases i <;> fin_cases j <;>
    simp [twoBandLowerState_apply, Complex.normSq_eq_conj_mul_self, mul_comm, div_eq_inv_mul]

/-- Lower-band rank-1 Hermitian projector `P_R(k)` induced by a holomorphic function `R : ℂ → ℂ`
and modular parameter `τ : UpperHalfPlane` via `z(k) = k₁ + τ k₂`. -/
def twoBandProjectorFromHolo (R : ℂ → ℂ) (τ : UpperHalfPlane) (k : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.rankOneHermitianProjector (twoBandLowerState (R ((k 0 : ℂ) + (τ : ℂ) * (k 1 : ℂ))))

theorem twoBandProjectorFromHolo_apply (R : ℂ → ℂ) (τ : UpperHalfPlane) (k : Fin 2 → ℝ) :
    twoBandProjectorFromHolo R τ k =
      TauCeti.rankOneHermitianProjector
        (twoBandLowerState (R ((k 0 : ℂ) + (τ : ℂ) * (k 1 : ℂ)))) := by
  unfold twoBandProjectorFromHolo; rfl

/-- Fubini–Study conformal factor `|R'(z)|² / (1 + |R(z)|²)²` of a holomorphic two-band map
`R : ℂ → ℂ`. -/
def holoTwoBandMetricDensity (R : ℂ → ℂ) (z : ℂ) : ℝ :=
  Complex.normSq (deriv R z) / (1 + Complex.normSq (R z)) ^ 2

theorem holoTwoBandMetricDensity_apply (R : ℂ → ℂ) (z : ℂ) :
    holoTwoBandMetricDensity R z =
      Complex.normSq (deriv R z) / (1 + Complex.normSq (R z)) ^ 2 := by
  unfold holoTwoBandMetricDensity; rfl

/-- Nonnegativity of `holoTwoBandMetricDensity R z`. -/
theorem holoTwoBandMetricDensity_nonneg (R : ℂ → ℂ) (z : ℂ) :
    0 ≤ holoTwoBandMetricDensity R z :=
  div_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)

private lemma twoBandProjectorFromHolo_mem_locus (R : ℂ → ℂ) (τ : UpperHalfPlane)
    (k : Fin 2 → ℝ) :
    twoBandProjectorFromHolo R τ k ∈ TauCeti.hermitianProjectorLocus (Fin 2) ℂ := by
  rw [twoBandProjectorFromHolo_apply]
  refine TauCeti.rankOneHermitianProjector_mem_hermitianProjectorLocus ?_
  have hdot : star (twoBandLowerState (R ((k 0 : ℂ) + (τ : ℂ) * (k 1 : ℂ)))) ⬝ᵥ
      twoBandLowerState (R ((k 0 : ℂ) + (τ : ℂ) * (k 1 : ℂ))) =
      ((1 + Complex.normSq (R ((k 0 : ℂ) + (τ : ℂ) * (k 1 : ℂ))) : ℝ) : ℂ) := by
    simp [dotProduct, Fin.sum_univ_two, twoBandLowerState_apply, ← Complex.normSq_eq_conj_mul_self]
  rw [hdot, Complex.ofReal_ne_zero]
  exact (one_add_normSq_pos _).ne'

private lemma hasFDerivAt_comp_complexCoord (R : ℂ → ℂ) (τ : UpperHalfPlane) (k : Fin 2 → ℝ)
    (hR : DifferentiableAt ℂ R (complexCoord τ k)) :
    let L : (Fin 2 → ℝ) →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0) +
        (τ : ℂ) • Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 1)
    HasFDerivAt (fun k' ↦ R (complexCoord τ k'))
      (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        (deriv R (complexCoord τ k))).restrictScalars ℝ).comp L) k := by
  intro L
  have hL_eq : (fun k' ↦ complexCoord τ k') = L := by
    funext k'; simp [L, complexCoord_apply]
  have hR' : HasFDerivAt R
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        (deriv R (complexCoord τ k))).restrictScalars ℝ) (L k) := by
    rw [← hL_eq]; exact hR.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  simpa only [Function.comp_def, hL_eq] using hR'.comp k L.hasFDerivAt

private lemma differentiableAt_twoBandProjectorFromHolo (R : ℂ → ℂ) (τ : UpperHalfPlane)
    (k : Fin 2 → ℝ) (hR : DifferentiableAt ℂ R (complexCoord τ k)) :
    DifferentiableAt ℝ (twoBandProjectorFromHolo R τ) k := by
  have hRL : DifferentiableAt ℝ (fun k' ↦ R (complexCoord τ k')) k :=
    (hasFDerivAt_comp_complexCoord R τ k hR).differentiableAt
  have hRLc : DifferentiableAt ℝ (fun k' ↦ star (R (complexCoord τ k'))) k :=
    Complex.conjCLE.differentiableAt.comp k hRL
  have hns : DifferentiableAt ℝ (fun k' ↦ (Complex.normSq (R (complexCoord τ k')) : ℂ)) k := by
    have heq : (fun k' ↦ (Complex.normSq (R (complexCoord τ k')) : ℂ)) =
        fun k' ↦ R (complexCoord τ k') * star (R (complexCoord τ k')) := by
      funext k'; rw [Complex.star_def, Complex.mul_conj]
    rw [heq]; exact hRL.mul hRLc
  have hden : DifferentiableAt ℝ
      (fun k' ↦ (1 : ℂ) + (Complex.normSq (R (complexCoord τ k')) : ℂ)) k :=
    (differentiableAt_const (1 : ℂ)).add hns
  have hden_ne : (1 : ℂ) + (Complex.normSq (R (complexCoord τ k)) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
    exact (one_add_normSq_pos _).ne'
  have hinv : DifferentiableAt ℝ
      (fun k' ↦ ((1 / (1 + Complex.normSq (R (complexCoord τ k')) : ℝ) : ℂ))) k := by
    have heq : (fun k' ↦ ((1 / (1 + Complex.normSq (R (complexCoord τ k')) : ℝ) : ℂ))) =
        fun k' ↦ ((1 : ℂ) + (Complex.normSq (R (complexCoord τ k')) : ℂ))⁻¹ := by
      funext k'; simp [one_div]
    rw [heq]; exact hden.inv hden_ne
  refine differentiableAt_pi.2 fun a ↦ differentiableAt_pi.2 fun b ↦ ?_
  have hent : (fun k' ↦ twoBandProjectorFromHolo R τ k' a b) =
      fun k' ↦ ((1 / (1 + Complex.normSq (R (complexCoord τ k')) : ℝ) : ℂ)) *
        !![1, star (R (complexCoord τ k'));
          R (complexCoord τ k'), (Complex.normSq (R (complexCoord τ k')) : ℂ)] a b := by
    funext k'
    rw [twoBandProjectorFromHolo_apply, ← complexCoord_apply, twoBandLowerProjector_eq_matrix]
    simp [Matrix.smul_apply]
  rw [hent]
  fin_cases a <;> fin_cases b
  · exact hinv.fun_mul (differentiableAt_const (1 : ℂ))
  · exact hinv.fun_mul hRLc
  · exact hinv.fun_mul hRL
  · exact hinv.fun_mul hns

/-- Quantum geometric tensor of `twoBandProjectorFromHolo R τ` at `k`:
`Q_{ij}(k) = ρ(z) * c_j * star (c_i)` where `z = complexCoord τ k`,
`ρ = holoTwoBandMetricDensity R z`, and `c = ![1, τ]`. -/
theorem quantumGeomTensor_twoBandProjectorFromHolo (R : ℂ → ℂ) (τ : UpperHalfPlane)
    (k : Fin 2 → ℝ) (hR : DifferentiableAt ℂ R (complexCoord τ k)) (i j : Fin 2) :
    quantumGeomTensor (twoBandProjectorFromHolo R τ) i j k =
      (holoTwoBandMetricDensity R (complexCoord τ k) : ℂ) *
        (![(1 : ℂ), (τ : ℂ)] j * star (![(1 : ℂ), (τ : ℂ)] i)) := by
  let z := complexCoord τ k
  let c : Fin 2 → ℂ := ![(1 : ℂ), (τ : ℂ)]
  let v : (Fin 2 → ℝ) → Fin 2 → ℂ := fun k' ↦ twoBandLowerState (R (complexCoord τ k'))
  have hP_eq : twoBandProjectorFromHolo R τ =
      fun k' ↦ TauCeti.rankOneHermitianProjector (v k') := by
    funext k'; simp [twoBandProjectorFromHolo_apply, complexCoord_apply, v]
  have hRL := hasFDerivAt_comp_complexCoord R τ k hR
  let L : (Fin 2 → ℝ) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0) +
      (τ : ℂ) • Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 1)
  have hpi : HasFDerivAt v (ContinuousLinearMap.pi fun a : Fin 2 ↦
      if a = 0 then 0 else
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
          (deriv R z)).restrictScalars ℝ).comp L) k := by
    rw [hasFDerivAt_pi]; intro a; fin_cases a
    · simpa [v, twoBandLowerState_apply] using hasFDerivAt_const (1 : ℂ) k
    · simpa [v, twoBandLowerState_apply, z, L] using hRL
  have hvec (m : Fin 2) : vecDeriv v m k = ![0, deriv R z * c m] := by
    rw [vecDeriv_apply, hpi.fderiv]
    ext a; fin_cases a <;> fin_cases m <;> simp [L, c, mul_comm]
  have hvv : TauCeti.fsHinner (v k) (v k) = ((1 + Complex.normSq (R z) : ℝ) : ℂ) := by
    rw [TauCeti.fsHinner_def, Fin.sum_univ_two]
    simp [v, z, twoBandLowerState_apply, Complex.mul_conj]
  have hdvdv : TauCeti.fsHinner (vecDeriv v j k) (vecDeriv v i k) =
      (Complex.normSq (deriv R z) : ℂ) * (c j * star (c i)) := by
    rw [TauCeti.fsHinner_def, Fin.sum_univ_two, hvec j, hvec i]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add, map_mul,
      ← Complex.star_def]
    have hns : deriv R z * star (deriv R z) = (Complex.normSq (deriv R z) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj]
    calc deriv R z * c j * (star (deriv R z) * star (c i))
        = (deriv R z * star (deriv R z)) * (c j * star (c i)) := by ring
      _ = (Complex.normSq (deriv R z) : ℂ) * (c j * star (c i)) := by rw [hns]
  have hdvv : TauCeti.fsHinner (vecDeriv v j k) (v k) =
      deriv R z * c j * star (R z) := by
    rw [TauCeti.fsHinner_def, Fin.sum_univ_two, hvec j]
    simp [v, z, twoBandLowerState_apply]
  have hvdv : TauCeti.fsHinner (v k) (vecDeriv v i k) =
      R z * star (deriv R z * c i) := by
    rw [TauCeti.fsHinner_def, Fin.sum_univ_two, hvec i]
    simp [v, z, twoBandLowerState_apply]
  have hden : ((1 + Complex.normSq (R z) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (one_add_normSq_pos (R z)).ne'
  rw [hP_eq, quantumGeomTensor_rankOne hpi.differentiableAt (twoBandLowerState_ne_zero _) i j,
    hvv, hdvdv, hdvv, hvdv, holoTwoBandMetricDensity_apply]
  have hprod : deriv R z * c j * star (R z) * (R z * star (deriv R z * c i)) =
      (Complex.normSq (deriv R z) : ℂ) * (Complex.normSq (R z) : ℂ) * (c j * star (c i)) := by
    have hns1 : deriv R z * star (deriv R z) = (Complex.normSq (deriv R z) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj]
    have hns2 : R z * star (R z) = (Complex.normSq (R z) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj]
    rw [star_mul']
    calc deriv R z * c j * star (R z) * (R z * (star (deriv R z) * star (c i)))
        = (deriv R z * star (deriv R z)) * (R z * star (R z)) * (c j * star (c i)) := by ring
      _ = (Complex.normSq (deriv R z) : ℂ) * (Complex.normSq (R z) : ℂ) *
            (c j * star (c i)) := by rw [hns1, hns2]
  rw [hprod]
  push_cast
  field_simp [hden]
  ring

/-- Quantum metric of `twoBandProjectorFromHolo R τ` at `k`:
`g(k) = (τ.im * holoTwoBandMetricDensity R (complexCoord τ k)) • η⁻¹(τ)`. -/
theorem quantumMetric_twoBandProjectorFromHolo (R : ℂ → ℂ) (τ : UpperHalfPlane)
    (k : Fin 2 → ℝ) (hR : DifferentiableAt ℂ R (complexCoord τ k)) :
    quantumMetric (twoBandProjectorFromHolo R τ) k =
      (τ.im * holoTwoBandMetricDensity R (complexCoord τ k)) • invUnimodularMetric τ := by
  have hdiff := differentiableAt_twoBandProjectorFromHolo R τ k hR
  have hloc := twoBandProjectorFromHolo_mem_locus R τ
  have him : τ.im ≠ 0 := τ.im_pos.ne'
  set ρ := holoTwoBandMetricDensity R (complexCoord τ k)
  ext i j
  rw [← quantumGeomTensor_re_eq_quantumMetric hdiff hloc i j,
    quantumGeomTensor_twoBandProjectorFromHolo R τ k hR i j]
  change ((ρ : ℂ) * (![(1 : ℂ), (τ : ℂ)] j * star (![(1 : ℂ), (τ : ℂ)] i))).re = _
  rw [Complex.re_ofReal_mul]
  fin_cases i <;> fin_cases j <;>
    simp [invUnimodularMetric_apply, Complex.normSq_apply] <;>
    field_simp [him]

/-- Berry symplectic component of `twoBandProjectorFromHolo R τ` at `k`:
`ω_{12}(k) = τ.im * holoTwoBandMetricDensity R (complexCoord τ k)`. -/
theorem berrySymplectic12_twoBandProjectorFromHolo (R : ℂ → ℂ) (τ : UpperHalfPlane)
    (k : Fin 2 → ℝ) (hR : DifferentiableAt ℂ R (complexCoord τ k)) :
    berrySymplectic12 (twoBandProjectorFromHolo R τ) k =
      τ.im * holoTwoBandMetricDensity R (complexCoord τ k) := by
  have hdiff := differentiableAt_twoBandProjectorFromHolo R τ k hR
  have hloc := twoBandProjectorFromHolo_mem_locus R τ
  set ρ := holoTwoBandMetricDensity R (complexCoord τ k)
  rw [berrySymplectic12_eq_quantumGeomTensor_im hdiff hloc,
    quantumGeomTensor_twoBandProjectorFromHolo R τ k hR 0 1]
  change ((ρ : ℂ) * (![(1 : ℂ), (τ : ℂ)] 1 * star (![(1 : ℂ), (τ : ℂ)] 0))).im = τ.im * ρ
  rw [Complex.im_ofReal_mul]
  simp [mul_comm]

/-- Quasi-Kähler saturation for `twoBandProjectorFromHolo R τ` (`main.tex:249-255`):
wherever `R` is complex-differentiable at `z = complexCoord τ k`, the actual quantum metric
`g = quantumMetric (twoBandProjectorFromHolo R τ) k` and Berry symplectic form
`ω_{12} = berrySymplectic12 (twoBandProjectorFromHolo R τ) k` satisfy `ω_{12} ≥ 0`,
`det g = ω_{12}²`, `√(det g) = ω_{12}`, `√(det g) = |ω_{12}|`, and
`det g = 0 ↔ R'(z) = 0`. -/
theorem holoTwoBand_quasiKahler_saturation (R : ℂ → ℂ) (τ : UpperHalfPlane)
    (k : Fin 2 → ℝ) (hR : DifferentiableAt ℂ R (complexCoord τ k)) :
    let P := twoBandProjectorFromHolo R τ
    0 ≤ berrySymplectic12 P k ∧
      (quantumMetric P k).det = berrySymplectic12 P k ^ 2 ∧
      Real.sqrt (quantumMetric P k).det = berrySymplectic12 P k ∧
      Real.sqrt (quantumMetric P k).det = |berrySymplectic12 P k| ∧
      ((quantumMetric P k).det = 0 ↔ deriv R (complexCoord τ k) = 0) := by
  dsimp only
  set z := complexCoord τ k
  set ρ := holoTwoBandMetricDensity R z
  have hg : quantumMetric (twoBandProjectorFromHolo R τ) k =
      (τ.im * ρ) • invUnimodularMetric τ :=
    quantumMetric_twoBandProjectorFromHolo R τ k hR
  have hω_eq : berrySymplectic12 (twoBandProjectorFromHolo R τ) k = τ.im * ρ :=
    berrySymplectic12_twoBandProjectorFromHolo R τ k hR
  have hω : 0 ≤ berrySymplectic12 (twoBandProjectorFromHolo R τ) k := by
    rw [hω_eq]; exact mul_nonneg τ.im_pos.le (holoTwoBandMetricDensity_nonneg R z)
  have hdet : (quantumMetric (twoBandProjectorFromHolo R τ) k).det =
      berrySymplectic12 (twoBandProjectorFromHolo R τ) k ^ 2 := by
    rw [hg, hω_eq, Matrix.det_smul, Fintype.card_fin, det_invUnimodularMetric, mul_one]
  refine ⟨hω, hdet, ?_, ?_, ?_⟩
  · rw [hdet, Real.sqrt_sq hω]
  · rw [hdet, Real.sqrt_sq_eq_abs]
  · rw [hdet, hω_eq, sq_eq_zero_iff, mul_eq_zero, or_iff_right τ.im_pos.ne']
    have hden : (1 + Complex.normSq (R z)) ^ 2 ≠ 0 := pow_ne_zero 2 (one_add_normSq_pos (R z)).ne'
    simp [ρ, holoTwoBandMetricDensity_apply, div_eq_zero_iff, hden]

/-- If `R : ℂ → ℂ` is entire and doubly periodic with periods `2π` and `2π τ`, then `R` is
constant, its two-band metric density vanishes identically, and both the quantum metric and Berry
symplectic form of `twoBandProjectorFromHolo R τ` vanish everywhere (no non-constant entire
two-band Kähler model exists). -/
theorem twoBand_entire_doublyPeriodic_degenerate {R : ℂ → ℂ} (τ : UpperHalfPlane)
    (hR : Differentiable ℂ R)
    (h1 : ∀ z : ℂ, R (z + 2 * Real.pi) = R z)
    (h2 : ∀ z : ℂ, R (z + 2 * Real.pi * (τ : ℂ)) = R z) (k : Fin 2 → ℝ) :
    holoTwoBandMetricDensity R (complexCoord τ k) = 0 ∧
      quantumMetric (twoBandProjectorFromHolo R τ) k = 0 ∧
      berrySymplectic12 (twoBandProjectorFromHolo R τ) k = 0 := by
  have hconst : R = fun _ ↦ R 0 := funext fun w ↦ doublyPeriodic_entire_const τ hR h1 h2 w 0
  have hρ : holoTwoBandMetricDensity R (complexCoord τ k) = 0 := by
    rw [holoTwoBandMetricDensity_apply, hconst, deriv_const]; simp
  refine ⟨hρ, ?_, ?_⟩
  · rw [quantumMetric_twoBandProjectorFromHolo R τ k (hR _), hρ, mul_zero, zero_smul]
  · rw [berrySymplectic12_twoBandProjectorFromHolo R τ k (hR _), hρ, mul_zero]

/-! ### 5. General `n`-Band Projective Theta Maps and Biholomorphism Covariance -/

/-- Homogeneous `ℂⁿ`-valued lift `z ↦ (c_j ∏_{r=1}^N θ^{(x_{j,r})}(z/(2π)))_{j=1}^n` of an
`n`-band theta model. -/
def nBandThetaLift (n N : ℕ) (c : Fin n → ℂ) (x : Fin n → Fin N → ℂ) (τ : UpperHalfPlane)
    (z : ℂ) : Fin n → ℂ :=
  fun j ↦ c j * ∏ r : Fin N, translatedTheta (x j r) (z / (2 * Real.pi)) τ

theorem nBandThetaLift_apply (n N : ℕ) (c : Fin n → ℂ) (x : Fin n → Fin N → ℂ)
    (τ : UpperHalfPlane) (z : ℂ) (j : Fin n) :
    nBandThetaLift n N c x τ z j =
      c j * ∏ r : Fin N, translatedTheta (x j r) (z / (2 * Real.pi)) τ := by
  unfold nBandThetaLift; rfl

/-- Every component of `nBandThetaLift` is an entire function of `z : ℂ`. -/
@[fun_prop]
theorem differentiable_nBandThetaLift (n N : ℕ) (c : Fin n → ℂ) (x : Fin n → Fin N → ℂ)
    (τ : UpperHalfPlane) (j : Fin n) :
    Differentiable ℂ (fun z ↦ nBandThetaLift n N c x τ z j) := by
  have hprod : Differentiable ℂ
      (fun w : ℂ ↦ ∏ r : Fin N, translatedTheta (x j r) (w / (2 * Real.pi)) τ) :=
    Differentiable.fun_finsetProd fun r _ ↦
      (differentiable_translatedTheta (x j r) τ).comp (differentiable_id.div_const _)
  exact hprod.const_mul (c j)

/-- Periodicity of `nBandThetaLift` under `z ↦ z + 2π`. -/
theorem nBandThetaLift_add_two_pi (n N : ℕ) (c : Fin n → ℂ) (x : Fin n → Fin N → ℂ)
    (τ : UpperHalfPlane) (z : ℂ) :
    nBandThetaLift n N c x τ (z + 2 * Real.pi) = nBandThetaLift n N c x τ z := by
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by norm_num [Real.pi_ne_zero]
  have hdiv : (z + 2 * Real.pi) / (2 * Real.pi) = z / (2 * Real.pi) + 1 := by field_simp [hpi]
  ext j; simp only [nBandThetaLift_apply, hdiv, translatedTheta_add_one]

/-- Shared holomorphic line-bundle multiplier `e_G(z)` for the `n`-band theta lift under
lattice translations `z ↦ z + 2π m + 2π n_lat τ`. -/
def nBandMultiplier (N : ℕ) (x₀ : Fin N → ℂ) (τ : UpperHalfPlane) (n_lat : ℤ) (z : ℂ) : ℂ :=
  Complex.exp
    (-(N : ℂ) * Real.pi * Complex.I * (τ : ℂ) * (n_lat : ℂ) ^ 2 -
      2 * Real.pi * Complex.I * (n_lat : ℂ) *
        ((N : ℂ) * (z / (2 * Real.pi) - (1 + (τ : ℂ)) / 2) - ∑ r : Fin N, x₀ r))

theorem nBandMultiplier_apply (N : ℕ) (x₀ : Fin N → ℂ) (τ : UpperHalfPlane) (n_lat : ℤ) (z : ℂ) :
    nBandMultiplier N x₀ τ n_lat z =
      Complex.exp
        (-(N : ℂ) * Real.pi * Complex.I * (τ : ℂ) * (n_lat : ℂ) ^ 2 -
          2 * Real.pi * Complex.I * (n_lat : ℂ) *
            ((N : ℂ) * (z / (2 * Real.pi) - (1 + (τ : ℂ)) / 2) - ∑ r : Fin N, x₀ r)) := by
  unfold nBandMultiplier; rfl

/-- `nBandMultiplier` is everywhere non-zero. -/
theorem nBandMultiplier_ne_zero (N : ℕ) (x₀ : Fin N → ℂ) (τ : UpperHalfPlane) (n_lat : ℤ) (z : ℂ) :
    nBandMultiplier N x₀ τ n_lat z ≠ 0 :=
  Complex.exp_ne_zero _

/-- Common multiplier transformation: when `∑_r (x_{i,r} - x_{k,r}) ∈ ℤ` for all `i, k`, all
components of `nBandThetaLift` transform by the same holomorphic multiplier `e_G(z)` under
reciprocal lattice shifts `z ↦ z + 2π m_lat + 2π n_lat τ`. -/
theorem nBandThetaLift_quasiPeriodic {n : ℕ} (h0 : 0 < n) (N : ℕ) (c : Fin n → ℂ)
    (x : Fin n → Fin N → ℂ) (τ : UpperHalfPlane)
    (hcond : ∀ i k : Fin n, ∃ m : ℤ, ∑ r : Fin N, (x i r - x k r) = (m : ℂ))
    (m_lat n_lat : ℤ) (z : ℂ) :
    nBandThetaLift n N c x τ
        (z + 2 * Real.pi * (m_lat : ℂ) + 2 * Real.pi * (n_lat : ℂ) * (τ : ℂ)) =
      nBandMultiplier N (x ⟨0, h0⟩) τ n_lat z • nBandThetaLift n N c x τ z := by
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by norm_num [Real.pi_ne_zero]
  have hdiv :
      (z + 2 * Real.pi * (m_lat : ℂ) + 2 * Real.pi * (n_lat : ℂ) * (τ : ℂ)) / (2 * Real.pi) =
        z / (2 * Real.pi) + (m_lat : ℂ) + (n_lat : ℂ) * (τ : ℂ) := by field_simp [hpi]
  ext j
  simp only [nBandThetaLift_apply, hdiv, translatedTheta_quasiPeriodic, Finset.prod_mul_distrib,
    ← Complex.exp_sum, Pi.smul_apply, smul_eq_mul]
  set base : ℂ :=
    -Real.pi * Complex.I * (τ : ℂ) * (n_lat : ℂ) ^ 2 -
      2 * Real.pi * Complex.I * (n_lat : ℂ) * (z / (2 * Real.pi) - (1 + (τ : ℂ)) / 2)
  have hsum_j :
      (∑ r : Fin N,
          (-Real.pi * Complex.I * (τ : ℂ) * (n_lat : ℂ) ^ 2 -
            2 * Real.pi * Complex.I * (n_lat : ℂ) *
              (z / (2 * Real.pi) - (1 + (τ : ℂ)) / 2 - x j r))) =
        (N : ℂ) * base + 2 * Real.pi * Complex.I * (n_lat : ℂ) * ∑ r : Fin N, x j r := by
    have hterm : ∀ r : Fin N,
        -Real.pi * Complex.I * (τ : ℂ) * (n_lat : ℂ) ^ 2 -
          2 * Real.pi * Complex.I * (n_lat : ℂ) *
            (z / (2 * Real.pi) - (1 + (τ : ℂ)) / 2 - x j r) =
        base + 2 * Real.pi * Complex.I * (n_lat : ℂ) * x j r := fun r ↦ by dsimp only [base]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
  obtain ⟨m, hm⟩ := hcond j ⟨0, h0⟩
  have hsum_diff : ∑ r : Fin N, x j r - ∑ r : Fin N, x ⟨0, h0⟩ r = (m : ℂ) := by
    simpa [Finset.sum_sub_distrib] using hm
  have hexp_eq :
      Complex.exp
          (∑ r : Fin N,
            (-Real.pi * Complex.I * (τ : ℂ) * (n_lat : ℂ) ^ 2 -
              2 * Real.pi * Complex.I * (n_lat : ℂ) *
                (z / (2 * Real.pi) - (1 + (τ : ℂ)) / 2 - x j r))) =
        nBandMultiplier N (x ⟨0, h0⟩) τ n_lat z := by
    rw [hsum_j, nBandMultiplier_apply]
    have hdiff :
        ((N : ℂ) * base + 2 * Real.pi * Complex.I * (n_lat : ℂ) * ∑ r : Fin N, x j r) =
          (-(N : ℂ) * Real.pi * Complex.I * (τ : ℂ) * (n_lat : ℂ) ^ 2 -
            2 * Real.pi * Complex.I * (n_lat : ℂ) *
              ((N : ℂ) * (z / (2 * Real.pi) - (1 + (τ : ℂ)) / 2) -
                ∑ r : Fin N, x ⟨0, h0⟩ r)) +
            (n_lat * m : ℤ) * (2 * Real.pi * Complex.I) := by
      have hxj : ∑ r : Fin N, x j r = (m : ℂ) + ∑ r : Fin N, x ⟨0, h0⟩ r :=
        sub_eq_iff_eq_add.mp hsum_diff
      rw [hxj]; dsimp only [base]; push_cast; ring
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp_eq]; ring

/-- Projective `n`-band theta map `f : z ↦ [f_1(z) : ... : f_n(z)] ∈ Projectivization ℂ (Fin n → ℂ)`
away from common basepoints where all components vanish simultaneously. -/
def nBandThetaProjectiveMap (n N : ℕ) (c : Fin n → ℂ) (x : Fin n → Fin N → ℂ)
    (τ : UpperHalfPlane) (z : ℂ) (hz : nBandThetaLift n N c x τ z ≠ 0) :
    Projectivization ℂ (Fin n → ℂ) :=
  Projectivization.mk ℂ (nBandThetaLift n N c x τ z) hz

theorem nBandThetaProjectiveMap_apply (n N : ℕ) (c : Fin n → ℂ) (x : Fin n → Fin N → ℂ)
    (τ : UpperHalfPlane) (z : ℂ) (hz : nBandThetaLift n N c x τ z ≠ 0) :
    nBandThetaProjectiveMap n N c x τ z hz =
      Projectivization.mk ℂ (nBandThetaLift n N c x τ z) hz := by
  unfold nBandThetaProjectiveMap; rfl

/-- Reciprocal-lattice double periodicity of the projective map `nBandThetaProjectiveMap` in
`Projectivization ℂ (Fin n → ℂ)` under the zero-sum integrality condition. -/
theorem nBandThetaProjectiveMap_periodic {n : ℕ} (h0 : 0 < n) (N : ℕ) (c : Fin n → ℂ)
    (x : Fin n → Fin N → ℂ) (τ : UpperHalfPlane)
    (hcond : ∀ i k : Fin n, ∃ m : ℤ, ∑ r : Fin N, (x i r - x k r) = (m : ℂ))
    (m_lat n_lat : ℤ) (z : ℂ) (hz : nBandThetaLift n N c x τ z ≠ 0) :
    let z' := z + 2 * Real.pi * (m_lat : ℂ) + 2 * Real.pi * (n_lat : ℂ) * (τ : ℂ)
    ∃ hz' : nBandThetaLift n N c x τ z' ≠ 0,
      nBandThetaProjectiveMap n N c x τ z' hz' = nBandThetaProjectiveMap n N c x τ z hz := by
  intro z'
  have hshift := nBandThetaLift_quasiPeriodic h0 N c x τ hcond m_lat n_lat z
  have hmult : nBandMultiplier N (x ⟨0, h0⟩) τ n_lat z ≠ 0 :=
    nBandMultiplier_ne_zero N (x ⟨0, h0⟩) τ n_lat z
  have hz' : nBandThetaLift n N c x τ z' ≠ 0 := by
    dsimp only [z']; rw [hshift]; exact smul_ne_zero hmult hz
  refine ⟨hz', ?_⟩
  simp only [nBandThetaProjectiveMap_apply]
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 _ hmult, ?_⟩
  simpa [Units.smul_def, z'] using hshift.symm

private lemma eventually_ne_zero_nhdsNE_of_differentiable {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) {w₀ : ℂ} (hw₀ : F w₀ ≠ 0) (z₀ : ℂ) :
    ∀ᶠ z in 𝓝[≠] z₀, F z ≠ 0 := by
  by_contra hnot
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, F z = 0 := by simpa [Filter.not_eventually] using hnot
  have han : AnalyticOnNhd ℂ F Set.univ := Complex.analyticOnNhd_univ_iff_differentiable.mpr hF
  exact hw₀ (han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ z₀) hfreq (Set.mem_univ w₀))

/-- Universality of `nBandThetaProjectiveMap` (`main.tex:268-278`): any `n` entire functions
`f_0, ..., f_{n-1}` with no common zeros and common holomorphic multipliers `e₁, e₂` under
translations by `2π` and `2π τ` projectively coincide away from isolated zeros with an
`nBandThetaProjectiveMap` whose shift parameters satisfy `∑_r (x_{i,r} - x_{k,r}) ∈ ℤ`. -/
theorem exists_nBandThetaProjectiveMap_of_holomorphicSections {n : ℕ}
    (τ : UpperHalfPlane) (f : Fin n → ℂ → ℂ) (hf_diff : ∀ j : Fin n, Differentiable ℂ (f j))
    (hf_nz : ∀ z : ℂ, (fun j : Fin n ↦ f j z) ≠ 0) (e₁ e₂ : ℂ → ℂ)
    (hf1 : ∀ (j : Fin n) (z : ℂ), f j (z + 2 * Real.pi) = e₁ z * f j z)
    (hf2 : ∀ (j : Fin n) (z : ℂ), f j (z + 2 * Real.pi * (τ : ℂ)) = e₂ z * f j z) :
    ∃ (N : ℕ) (c : Fin n → ℂ) (x : Fin n → Fin N → ℂ),
      (∃ j : Fin n, c j ≠ 0) ∧
      (∀ i k : Fin n, ∃ m : ℤ, ∑ r : Fin N, (x i r - x k r) = (m : ℂ)) ∧
      (∀ z₀ : ℂ, ∀ᶠ z in 𝓝[≠] z₀,
        ∃ hz : nBandThetaLift n N c x τ z ≠ 0,
          Projectivization.mk ℂ (fun j ↦ f j z) (hf_nz z) =
            nBandThetaProjectiveMap n N c x τ z hz) := by
  have hi₀_ex : ∃ i : Fin n, f i 0 ≠ 0 := by
    by_contra! hall; exact hf_nz 0 (funext hall)
  obtain ⟨i₀, hi₀_ne⟩ := hi₀_ex
  have he₁ : ∀ z : ℂ, e₁ z ≠ 0 := fun z h0 ↦
    hf_nz (z + 2 * Real.pi) <| funext fun j ↦ by rw [hf1, h0, zero_mul]; rfl
  have he₂ : ∀ z : ℂ, e₂ z ≠ 0 := fun z h0 ↦
    hf_nz (z + 2 * Real.pi * (τ : ℂ)) <| funext fun j ↦ by rw [hf2, h0, zero_mul]; rfl
  let R : Fin n → ℂ → ℂ := fun j z ↦ f j z / f i₀ z
  have hf_mero : ∀ j : Fin n, MeromorphicOn (f j) Set.univ := fun j ↦
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr (hf_diff j)).meromorphicOn
  have hR_mero : ∀ j : Fin n, MeromorphicOn (R j) Set.univ := fun j ↦
    (hf_mero j).div (hf_mero i₀)
  have hR1 : ∀ (j : Fin n) (z : ℂ), R j (z + 2 * Real.pi) = R j z := fun j z ↦ by
    dsimp only [R]; rw [hf1 j z, hf1 i₀ z, mul_div_mul_left _ _ (he₁ z)]
  have hR2 : ∀ (j : Fin n) (z : ℂ), R j (z + 2 * Real.pi * (τ : ℂ)) = R j z := fun j z ↦ by
    dsimp only [R]; rw [hf2 j z, hf2 i₀ z, mul_div_mul_left _ _ (he₂ z)]
  choose N_ x_ y_ c hsum _ hnhds _ _ _ using
    fun j ↦ exists_thetaRatio_of_meromorphic_periodic τ (hR_mero j) (hR1 j) (hR2 j)
  have hc_i₀ : c i₀ ≠ 0 := by
    have hfi₀_0 := eventually_ne_zero_nhdsNE_of_differentiable (hf_diff i₀) hi₀_ne 0
    obtain ⟨z, hfz, hRz⟩ := (hfi₀_0.and (hnhds i₀ 0)).exists
    have h1 : (1 : ℂ) = c i₀ * thetaRatio (N_ i₀) (x_ i₀) (y_ i₀) τ z := by
      rw [← div_self hfz]; exact hRz
    intro h0; rw [h0, zero_mul] at h1; exact one_ne_zero h1
  let N : ℕ := ∑ m : Fin n, N_ m
  let e : (Σ m : Fin n, Fin (N_ m)) ≃ Fin N := finSigmaFinEquiv
  let x : Fin n → Fin N → ℂ := fun j r ↦
    let p := e.symm r
    if h : p.1 = j then x_ j (p.2.cast (congrArg N_ h)) else y_ p.1 p.2
  have hsum_x : ∀ j : Fin n,
      ∑ r : Fin N, x j r =
        (∑ s : Fin (N_ j), x_ j s - ∑ s : Fin (N_ j), y_ j s) +
          ∑ m : Fin n, ∑ s : Fin (N_ m), y_ m s := by
    intro j
    rw [Fintype.sum_equiv e.symm (x j)
      (fun p : (Σ m : Fin n, Fin (N_ m)) ↦
        if h : p.1 = j then x_ j (p.2.cast (congrArg N_ h)) else y_ p.1 p.2)
      (fun _ ↦ rfl), Fintype.sum_sigma]
    have hinner : ∀ m : Fin n,
        (∑ s : Fin (N_ m), if h : m = j then x_ j (s.cast (congrArg N_ h)) else y_ m s) =
          if m = j then ∑ s : Fin (N_ j), x_ j s else ∑ s : Fin (N_ m), y_ m s := fun m ↦ by
      by_cases h : m = j
      · subst h; simp
      · simp [h]
    simp_rw [hinner]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), ite_eq_left_iff.mpr (by tauto)]
    have her : (∑ m ∈ Finset.univ.erase j,
        if m = j then ∑ s : Fin (N_ j), x_ j s else ∑ s : Fin (N_ m), y_ m s) =
        ∑ m ∈ Finset.univ.erase j, ∑ s : Fin (N_ m), y_ m s :=
      Finset.sum_congr rfl fun m hm ↦ by simp [Finset.ne_of_mem_erase hm]
    rw [her, ← Finset.add_sum_erase Finset.univ (fun m ↦ ∑ s : Fin (N_ m), y_ m s)
      (Finset.mem_univ j)]
    ring
  refine ⟨N, c, x, ⟨i₀, hc_i₀⟩, ?_, ?_⟩
  · intro i k
    obtain ⟨mi, hmi⟩ := hsum i; obtain ⟨mk, hmk⟩ := hsum k
    refine ⟨mi - mk, ?_⟩
    simp_rw [Finset.sum_sub_distrib, hsum_x i, hsum_x k, hmi, hmk]; push_cast; ring
  · let P : Fin n → ℂ → ℂ := fun m z ↦
      ∏ s : Fin (N_ m), translatedTheta (x_ m s) (z / (2 * Real.pi)) τ
    let Q : Fin n → ℂ → ℂ := fun m z ↦
      ∏ s : Fin (N_ m), translatedTheta (y_ m s) (z / (2 * Real.pi)) τ
    have hprod_x : ∀ (j : Fin n) (z : ℂ),
        (∏ r : Fin N, translatedTheta (x j r) (z / (2 * Real.pi)) τ) =
          P j z * ∏ m ∈ Finset.univ.erase j, Q m z := by
      intro j z
      rw [Fintype.prod_equiv e.symm
        (fun r : Fin N ↦ translatedTheta (x j r) (z / (2 * Real.pi)) τ)
        (fun p : (Σ m : Fin n, Fin (N_ m)) ↦ translatedTheta
          (if h : p.1 = j then x_ j (p.2.cast (congrArg N_ h)) else y_ p.1 p.2)
          (z / (2 * Real.pi)) τ)
        (fun _ ↦ rfl), Fintype.prod_sigma]
      have hinner : ∀ m : Fin n,
          (∏ s : Fin (N_ m), translatedTheta
            (if h : m = j then x_ j (s.cast (congrArg N_ h)) else y_ m s)
            (z / (2 * Real.pi)) τ) = if m = j then P j z else Q m z := fun m ↦ by
        by_cases h : m = j
        · subst h; simp [P]
        · simp [h, Q]
      simp_rw [hinner]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), ite_eq_left_iff.mpr (by tauto)]
      exact congrArg (P j z * ·) <| Finset.prod_congr rfl fun m hm ↦ by
        simp [Finset.ne_of_mem_erase hm]
    have hQ_ne : ∀ (m : Fin n) (z₀ : ℂ), ∀ᶠ z in 𝓝[≠] z₀, Q m z ≠ 0 := fun m z₀ ↦ by
      have hfac : ∀ s : Fin (N_ m),
          ∀ᶠ z in 𝓝[≠] z₀, translatedTheta (y_ m s) (z / (2 * Real.pi)) τ ≠ 0 := fun s ↦ by
        obtain ⟨w, hw⟩ := translatedTheta_not_identically_zero (y_ m s) τ
        have hw0 : translatedTheta (y_ m s) ((2 * Real.pi * w) / (2 * Real.pi)) τ ≠ 0 := by
          rwa [mul_div_cancel_left₀ _ two_pi_ne_zero_complex]
        exact eventually_ne_zero_nhdsNE_of_differentiable (w₀ := (2 * Real.pi : ℂ) * w)
          ((differentiable_translatedTheta (y_ m s) τ).comp
            (differentiable_id.div_const (2 * Real.pi : ℂ))) hw0 z₀
      filter_upwards [Filter.eventually_all.mpr hfac] with z hz
      exact Finset.prod_ne_zero_iff.mpr fun s _ ↦ hz s
    intro z₀
    filter_upwards [eventually_ne_zero_nhdsNE_of_differentiable (hf_diff i₀) hi₀_ne z₀,
      Filter.eventually_all.mpr fun m ↦ hQ_ne m z₀,
      Filter.eventually_all.mpr fun j ↦ hnhds j z₀] with z hfz hQz hRz
    let prodQ : ℂ := ∏ m : Fin n, Q m z
    have hPQ_ne : prodQ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ ↦ hQz m
    let u : ℂ := (f i₀ z)⁻¹ * prodQ
    have hu : u ≠ 0 := mul_ne_zero (inv_ne_zero hfz) hPQ_ne
    have hlift_eq : nBandThetaLift n N c x τ z = u • (fun j ↦ f j z) := by
      ext j
      rw [nBandThetaLift_apply, hprod_x j z, Pi.smul_apply, smul_eq_mul]
      have hfj : f j z = f i₀ z * (c j * (P j z / Q j z)) := by
        have := hRz j; dsimp only [R, P, Q] at this ⊢; rw [thetaRatio_apply] at this
        rw [mul_comm]
        exact (div_eq_iff hfz).mp this
      have hPQ_split : prodQ = Q j z * ∏ m ∈ Finset.univ.erase j, Q m z :=
        (Finset.mul_prod_erase Finset.univ (fun m ↦ Q m z) (Finset.mem_univ j)).symm
      calc
        c j * (P j z * ∏ m ∈ Finset.univ.erase j, Q m z)
            = c j * (P j z / Q j z) * (Q j z * ∏ m ∈ Finset.univ.erase j, Q m z) := by
              field_simp [hQz j]
        _ = c j * (P j z / Q j z) * prodQ := by rw [← hPQ_split]
        _ = ((f i₀ z)⁻¹ * prodQ) * (f i₀ z * (c j * (P j z / Q j z))) := by field_simp [hfz]
        _ = u * f j z := by rw [← hfj]
    have hz : nBandThetaLift n N c x τ z ≠ 0 := by
      rw [hlift_eq]; exact smul_ne_zero hu (hf_nz z)
    refine ⟨hz, ?_⟩
    rw [nBandThetaProjectiveMap_apply, Projectivization.mk_eq_mk_iff]
    exact ⟨Units.mk0 u⁻¹ (inv_ne_zero hu), by simp [Units.smul_def, hlift_eq, smul_smul, hu]⟩

/-- Biholomorphism covariance of inverse differentials: if `dφ ∘ j = j_τ ∘ dφ` for mutually
inverse `ℝ`-linear maps `dφ, dφ_inv`, then `j ∘ dφ_inv = dφ_inv ∘ j_τ`. -/
theorem inv_intertwines_complexStruct {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] {j : V₁ →ₗ[ℝ] V₁} {j_τ : V₂ →ₗ[ℝ] V₂}
    {dφ : V₁ →ₗ[ℝ] V₂} {dφ_inv : V₂ →ₗ[ℝ] V₁}
    (hleft : dφ_inv ∘ₗ dφ = LinearMap.id) (hright : dφ ∘ₗ dφ_inv = LinearMap.id)
    (hφ : dφ ∘ₗ j = j_τ ∘ₗ dφ) :
    j ∘ₗ dφ_inv = dφ_inv ∘ₗ j_τ := by
  ext v
  have h1 : dφ (j (dφ_inv v)) = j_τ (dφ (dφ_inv v)) := LinearMap.congr_fun hφ (dφ_inv v)
  have h2 : dφ (dφ_inv v) = v := LinearMap.congr_fun hright v
  rw [h2] at h1
  have h3 := congr_arg dφ_inv h1
  have h4 : dφ_inv (dφ (j (dφ_inv v))) = j (dφ_inv v) := LinearMap.congr_fun hleft (j (dφ_inv v))
  rwa [h4] at h3

/-- Biholomorphism covariance of holomorphic maps: if `P` intertwines `(j, J_FS)` and `φ` is a
biholomorphism intertwining `(j, j_τ)`, then `P ∘ φ⁻¹` intertwines `(j_τ, J_FS)`. -/
theorem comp_inv_intertwines_complexStruct {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup V₃] [Module ℝ V₃]
    {j : V₁ →ₗ[ℝ] V₁} {j_τ : V₂ →ₗ[ℝ] V₂} {J_FS : V₃ →ₗ[ℝ] V₃}
    {dφ : V₁ →ₗ[ℝ] V₂} {dφ_inv : V₂ →ₗ[ℝ] V₁} {dP : V₁ →ₗ[ℝ] V₃}
    (hleft : dφ_inv ∘ₗ dφ = LinearMap.id) (hright : dφ ∘ₗ dφ_inv = LinearMap.id)
    (hφ : dφ ∘ₗ j = j_τ ∘ₗ dφ) (hP : dP ∘ₗ j = J_FS ∘ₗ dP) :
    (dP ∘ₗ dφ_inv) ∘ₗ j_τ = J_FS ∘ₗ (dP ∘ₗ dφ_inv) := by
  have hinv := inv_intertwines_complexStruct hleft hright hφ
  calc
    (dP ∘ₗ dφ_inv) ∘ₗ j_τ = dP ∘ₗ (dφ_inv ∘ₗ j_τ) := LinearMap.comp_assoc _ _ _
    _ = dP ∘ₗ (j ∘ₗ dφ_inv) := by rw [← hinv]
    _ = (dP ∘ₗ j) ∘ₗ dφ_inv := (LinearMap.comp_assoc _ _ _).symm
    _ = (J_FS ∘ₗ dP) ∘ₗ dφ_inv := by rw [hP]
    _ = J_FS ∘ₗ (dP ∘ₗ dφ_inv) := LinearMap.comp_assoc _ _ _

/-- Differential calculus chain-rule form of biholomorphism covariance for `P ∘ φ_inv` on normed
spaces. -/
theorem fderiv_comp_inv_intertwines_complexStruct {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    {j : E₁ →L[ℝ] E₁} {j_τ : E₂ →L[ℝ] E₂} {J_FS : E₃ →L[ℝ] E₃}
    {φ : E₁ → E₂} {φ_inv : E₂ → E₁} {P : E₁ → E₃} {w : E₂}
    (hφ_inv : DifferentiableAt ℝ φ_inv w) (hP_diff : DifferentiableAt ℝ P (φ_inv w))
    (hleft : (fderiv ℝ φ_inv w).toLinearMap ∘ₗ (fderiv ℝ φ (φ_inv w)).toLinearMap = LinearMap.id)
    (hright : (fderiv ℝ φ (φ_inv w)).toLinearMap ∘ₗ (fderiv ℝ φ_inv w).toLinearMap = LinearMap.id)
    (hφ : (fderiv ℝ φ (φ_inv w)).toLinearMap ∘ₗ j.toLinearMap =
      j_τ.toLinearMap ∘ₗ (fderiv ℝ φ (φ_inv w)).toLinearMap)
    (hP : (fderiv ℝ P (φ_inv w)).toLinearMap ∘ₗ j.toLinearMap =
      J_FS.toLinearMap ∘ₗ (fderiv ℝ P (φ_inv w)).toLinearMap) :
    (fderiv ℝ (P ∘ φ_inv) w).toLinearMap ∘ₗ j_τ.toLinearMap =
      J_FS.toLinearMap ∘ₗ (fderiv ℝ (P ∘ φ_inv) w).toLinearMap := by
  rw [fderiv_comp w hP_diff hφ_inv]
  exact comp_inv_intertwines_complexStruct hleft hright hφ hP

/-! ### 6. Non-Vacuity Witness -/

private lemma translatedTheta_I_one_eighth_ne_zero {a : ℝ}
    (ha : a = 0 ∨ a = 1 / 2 ∨ a = 1 / 4) :
    translatedTheta (a : ℂ) (1 / 8) ⟨Complex.I, by simp⟩ ≠ 0 := by
  intro hz; rw [translatedTheta_eq_zero_iff] at hz
  obtain ⟨m, n, hmn⟩ := hz
  have him := congrArg Complex.im hmn
  simp only [Complex.div_ofNat_im, Complex.one_im, zero_div, Complex.add_im, Complex.ofReal_im,
    Complex.intCast_im, Complex.mul_im, Complex.intCast_re, Complex.I_re, Complex.I_im,
    mul_one, mul_zero, add_zero, zero_add] at him
  have hn0 : n = 0 := Int.cast_eq_zero.mp (by linarith : (n : ℝ) = 0)
  have hre := congrArg Complex.re hmn
  simp only [hn0, Int.cast_zero, zero_mul, add_zero, Complex.div_ofNat_re, Complex.one_re,
    Complex.add_re, Complex.ofReal_re, Complex.intCast_re] at hre
  rcases ha with rfl | rfl | rfl
  · have : (8 : ℤ) * m = 1 := by exact_mod_cast (by linarith : (8 : ℝ) * m = 1)
    omega
  · have : (8 : ℤ) * m = -3 := by exact_mod_cast (by linarith : (8 : ℝ) * m = -3)
    omega
  · have : (8 : ℤ) * m = -1 := by exact_mod_cast (by linarith : (8 : ℝ) * m = -1)
    omega

example :
    let τ : UpperHalfPlane := ⟨Complex.I, by simp⟩
    let x : Fin 2 → ℂ := ![0, 1 / 2]
    let y : Fin 2 → ℂ := ![1 / 4, 1 / 4]
    let g : ℂ → ℂ := fun z ↦ (3 : ℂ) * thetaRatio 2 x y τ z
    let z₀ : ℂ := 2 * Real.pi * (1 / 8)
    g z₀ ≠ 0 ∧
      (∃ c₀ : ℂ, c₀ = 3 ∧
        (∀ w₀ : ℂ, ∀ᶠ z in 𝓝[≠] w₀, g z = c₀ * thetaRatio 2 x y τ z) ∧
        (∀ z : ℂ, AnalyticAt ℂ g z → AnalyticAt ℂ (thetaRatio 2 x y τ) z →
          g z = c₀ * thetaRatio 2 x y τ z) ∧
        (∀ z : ℂ, AnalyticAt ℂ g z →
          (∏ j : Fin 2, translatedTheta (y j) (z / (2 * Real.pi)) τ) ≠ 0 →
          g z = c₀ * thetaRatio 2 x y τ z)) ∧
      (∃ (N' : ℕ) (x' y' : Fin N' → ℂ) (c₀' : ℂ),
        c₀' ≠ 0 ∧
        (∃ k : ℤ, ∑ i : Fin N', x' i - ∑ j : Fin N', y' j = (k : ℂ)) ∧
        (∀ i j : Fin N', ∀ m n : ℤ, x' i - y' j ≠ (m : ℂ) + (n : ℂ) * (τ : ℂ)) ∧
        (∀ w₀ : ℂ, ∀ᶠ z in 𝓝[≠] w₀, g z = c₀' * thetaRatio N' x' y' τ z) ∧
        (∀ z : ℂ, AnalyticAt ℂ g z → g z = c₀' * thetaRatio N' x' y' τ z)) := by
  let τ : UpperHalfPlane := ⟨Complex.I, by simp⟩
  let x : Fin 2 → ℂ := ![0, 1 / 2]
  let y : Fin 2 → ℂ := ![1 / 4, 1 / 4]
  let g : ℂ → ℂ := fun z ↦ (3 : ℂ) * thetaRatio 2 x y τ z
  let z₀ : ℂ := 2 * Real.pi * (1 / 8)
  have hz₀_div : z₀ / (2 * Real.pi) = 1 / 8 := mul_div_cancel_left₀ _ two_pi_ne_zero_complex
  have hden_ne : (∏ j : Fin 2, translatedTheta (y j) (z₀ / (2 * Real.pi)) τ) ≠ 0 := by
    rw [hz₀_div, Fin.prod_univ_two]
    have hq := translatedTheta_I_one_eighth_ne_zero (a := 1 / 4) (Or.inr (Or.inr rfl))
    exact mul_ne_zero (by simpa [y, τ] using hq) (by simpa [y, τ] using hq)
  have hR_ne : thetaRatio 2 x y τ z₀ ≠ 0 := by
    rw [thetaRatio_apply]
    refine div_ne_zero ?_ hden_ne
    rw [hz₀_div, Fin.prod_univ_two]
    exact mul_ne_zero
      (by simpa [x, τ] using translatedTheta_I_one_eighth_ne_zero (a := 0) (Or.inl rfl))
      (by simpa [x, τ] using
        translatedTheta_I_one_eighth_ne_zero (a := 1 / 2) (Or.inr (Or.inl rfl)))
  have hg_ne : g z₀ ≠ 0 := mul_ne_zero (by norm_num) hR_ne
  have hg_mero : MeromorphicOn g Set.univ := (MeromorphicOn.const (3 : ℂ)).mul
    ((meromorphicOn_thetaQuotient 2 x y τ).comp_analyticOnNhd
      (fun _ _ ↦ by fun_prop) (fun _ _ ↦ Set.mem_univ _))
  have hcond : ∃ k : ℤ, ∑ i : Fin 2, x i - ∑ j : Fin 2, y j = (k : ℂ) :=
    ⟨0, by simp [x, y, Fin.sum_univ_two]; ring⟩
  have hg1 : (fun z ↦ g (z + 2 * Real.pi)) =ᶠ[Filter.codiscreteWithin Set.univ] g :=
    Filter.Eventually.of_forall fun z ↦ by dsimp only [g]; rw [thetaRatio_add_two_pi]
  have hg2 : (fun z ↦ g (z + 2 * Real.pi * (τ : ℂ))) =ᶠ[Filter.codiscreteWithin Set.univ] g :=
    Filter.Eventually.of_forall fun z ↦ by
      obtain ⟨k, hk⟩ := hcond
      dsimp only [g]; rw [thetaRatio_add_two_pi_tau, hk,
        show 2 * Real.pi * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by ring,
        Complex.exp_int_mul_two_pi_mul_I, one_mul]
  have hord : ∀ z : ℂ, meromorphicOrderAt (thetaRatio 2 x y τ) z ≤ meromorphicOrderAt g z := by
    intro z
    rw [show g = (3 : ℂ) • thetaRatio 2 x y τ from rfl,
      meromorphicOrderAt_const_smul_eq_meromorphicOrderAt (by norm_num : (3 : ℂ) ≠ 0)]
  have hR_an : AnalyticAt ℂ (thetaRatio 2 x y τ) z₀ := by
    have hfac : ∀ a : ℂ, AnalyticAt ℂ (fun z ↦ translatedTheta a (z / (2 * Real.pi)) τ) z₀ :=
      fun a ↦ (Complex.analyticOnNhd_univ_iff_differentiable.mpr
        ((differentiable_translatedTheta a τ).comp
          (differentiable_id.div_const (2 * Real.pi : ℂ)))) z₀ (Set.mem_univ z₀)
    exact ((Finset.analyticAt_fun_prod Finset.univ fun i _ ↦ hfac (x i)).div
      (Finset.analyticAt_fun_prod Finset.univ fun j _ ↦ hfac (y j)) hden_ne).congr
      (Filter.Eventually.of_forall fun z ↦ (thetaRatio_apply 2 x y τ z).symm)
  have hg_an : AnalyticAt ℂ g z₀ := analyticAt_const.mul hR_an
  obtain ⟨c₀, hc_nhds, hc_an, hc_den⟩ :=
    thetaRatio_unique_up_to_const 2 x y τ hg_mero hg1 hg2 hcond hord
  obtain ⟨N', x', y', c₀', hsum', hdisj', h_nhds', h_an', _, _⟩ :=
    exists_thetaRatio_of_meromorphic_doublyPeriodic τ hg_mero hg1 hg2
  exact ⟨hg_ne, ⟨c₀, (mul_right_cancel₀ hR_ne (hc_an z₀ hg_an hR_an)).symm,
      hc_nhds, hc_an, hc_den⟩,
    ⟨N', x', y', c₀', fun h0 ↦ hg_ne (by simpa [h0] using h_an' z₀ hg_an),
      hsum', hdisj', h_nhds', h_an'⟩⟩

end

end Papers.arxiv_2107_09039
