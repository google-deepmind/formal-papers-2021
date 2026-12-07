module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmitry Bryukhov, "Static Potential Vector Fields in R^4 and New Generalizations of the
Cauchy-Riemann System", arXiv:2111.01580 (v1), https://arxiv.org/abs/2111.01580. Original paper
copyright (c) 2021 Dmitry Bryukhov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Papers.arxiv_2111_01580.Foundations
public import Papers.arxiv_2111_01580.QuaternionicSpecial

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The Radially Holomorphic Potential in $\mathbb{R}^4$ and $\alpha = 2$ Meridional Fields

Formalization of the radially holomorphic potential theory in Section 4 of `arXiv:2111.01580v2`:
the radial operators $\partial_{\mathrm{rad}}$ and $\overline{\partial}_{\mathrm{rad}}$, radially
holomorphic and anti-holomorphic functions, radially holomorphic primitives, elementary radially
holomorphic derivatives, the axially symmetric Fueter lift, equivalence with the Stokes–Beltrami
and $\alpha = 2$ meridional systems, and the Jacobian invariants and eigenvalues
($\lambda_{0,1} = V_\rho / \rho$, $\lambda_{2,3} = \pm |F'|$).

## Main declarations

* Radial differential operators and holomorphicity:
  `quatPartialX0`, `quatPartialRho`, `radialDeriv`, `radialCauchyRiemann`,
  `quatPartialX0_eq_deriv_sliceEmbed`, `radialDeriv_add_radialCauchyRiemann`,
  `radialDeriv_eq_quatPartialX0`, `IsRadiallyHolomorphicOn`, `IsRadiallyAntiHolomorphicOn`,
  `isRadiallyAntiHolomorphicOn_star_iff`, `IsRadiallyHolomorphicPrimitiveOn`,
  `radialCauchyRiemann_eq_zero_of_sliceEmbed`, `radialDeriv_eq_of_sliceEmbed`,
  `isRadiallyHolomorphicOn_of_sliceEmbed`.
* Elementary radially holomorphic functions and derivatives:
  `radialCauchyRiemann_pow`, `radialDeriv_pow`, `isRadiallyHolomorphicOn_pow`,
  `radialCauchyRiemann_exp`, `radialDeriv_exp`, `isRadiallyHolomorphicOn_exp`,
  `radialCauchyRiemann_quatCos`, `radialDeriv_quatCos`, `isRadiallyHolomorphicOn_quatCos`,
  `radialCauchyRiemann_quatSin`, `radialDeriv_quatSin`, `isRadiallyHolomorphicOn_quatSin`,
  `radialCauchyRiemann_quatLog`, `radialDeriv_quatLog`, `isRadiallyHolomorphicOn_quatLog`.
* Fueter lift, Stokes–Beltrami system, radially holomorphic potential, and Jacobian eigenvalues:
  `meridPartialX0`, `meridPartialRho`, `fueterLift`, `star_fueterLift`, `IsStokesBeltramiAt`,
  `IsMeridHarmonicAt`, `IsMeridVecSystemAt`, `radialCauchyRiemann_fueterLift_eq_zero_iff`,
  `radialDeriv_fueterLift_of_isStokesBeltramiAt`, `isMeridHarmonicAt_of_isStokesBeltramiAt`,
  `fueterMeridField`, `gradient_merid_eq_fueterMeridField`,
  `isAlphaAxialFieldAt_two_fueterMeridField_iff`, `IsRadiallyHolomorphicPotentialOn`,
  `isRadiallyHolomorphicPotentialOn_properties`, `fueterMeridJacobian`,
  `jacobianMatrix_fueterMeridField_eq`, `principalInvariants_fueterMeridField`,
  `charpoly_fueterMeridField`, `eigenvalues_fueterMeridField_iff`.

## Source correspondence

Formalizes Section 4 (`\label{Bryukhov-merid-vec}`, `\label{Stokes-Beltrami-1}`,
`\label{CRDO-con}`, `\label{primitive}`, `\label{Jacobian-merid-4-Fueter}`,
`\label{lambda-merid-1}`, Definitions 4.1–4.3, elementary radially holomorphic derivatives on
lines 1431–1440, principal invariants on lines 1484–1497, and Corollary 4.4) of Dmitry Bryukhov,
*Static Potential Vector Fields in $\mathbb{R}^4$ and New Generalizations of the Cauchy-Riemann
System*, `arXiv:2111.01580v2`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_01580

open Filter Set Topology
open scoped InnerProductSpace RealInnerProductSpace Polynomial Quaternion

/-! ### 1. Radial Differential Operators and Holomorphicity -/

/-- Longitudinal slice partial derivative $\partial G / \partial x_0 (x)$ along the real axis. -/
noncomputable def quatPartialX0 (G : ℍ → ℍ) (x : ℍ) : ℍ :=
  deriv (fun t : ℝ ↦ G ((t : ℍ) + x.im)) x.re

/-- Definitional unfolding of `quatPartialX0`. -/
theorem quatPartialX0_def (G : ℍ → ℍ) (x : ℍ) :
    quatPartialX0 G x = deriv (fun t : ℝ ↦ G ((t : ℍ) + x.im)) x.re := rfl

/-- Radial slice partial derivative $\partial G / \partial \rho (x)$ along $I(x)$. -/
noncomputable def quatPartialRho (G : ℍ → ℍ) (x : ℍ) : ℍ :=
  deriv (fun r : ℝ ↦ G (Quaternion.sliceEmbed (quatUnitIm x) ⟨x.re, r⟩)) (quatRho x)

/-- Definitional unfolding of `quatPartialRho`. -/
theorem quatPartialRho_def (G : ℍ → ℍ) (x : ℍ) :
    quatPartialRho G x =
      deriv (fun r : ℝ ↦ G (Quaternion.sliceEmbed (quatUnitIm x) ⟨x.re, r⟩)) (quatRho x) := rfl

/-- Radial differential operator
$\partial_{\mathrm{rad}} G(x) = \frac{1}{2}(\partial_{x_0} G(x) - I(x) \partial_\rho G(x))$. -/
noncomputable def radialDeriv (G : ℍ → ℍ) (x : ℍ) : ℍ :=
  (2⁻¹ : ℝ) • (quatPartialX0 G x - quatUnitIm x * quatPartialRho G x)

/-- Definitional unfolding of `radialDeriv`. -/
theorem radialDeriv_def (G : ℍ → ℍ) (x : ℍ) :
    radialDeriv G x = (2⁻¹ : ℝ) • (quatPartialX0 G x - quatUnitIm x * quatPartialRho G x) := rfl

/-- Radial Cauchy–Riemann operator
$\overline{\partial}_{\mathrm{rad}} G(x) =
\frac{1}{2}(\partial_{x_0} G(x) + I(x) \partial_\rho G(x))$. -/
noncomputable def radialCauchyRiemann (G : ℍ → ℍ) (x : ℍ) : ℍ :=
  (2⁻¹ : ℝ) • (quatPartialX0 G x + quatUnitIm x * quatPartialRho G x)

/-- Definitional unfolding of `radialCauchyRiemann`. -/
theorem radialCauchyRiemann_def (G : ℍ → ℍ) (x : ℍ) :
    radialCauchyRiemann G x =
      (2⁻¹ : ℝ) • (quatPartialX0 G x + quatUnitIm x * quatPartialRho G x) := rfl

/-- Along any slice with $\rho(x) > 0$, `quatPartialX0` differentiates along `sliceEmbed`. -/
theorem quatPartialX0_eq_deriv_sliceEmbed {G : ℍ → ℍ} {x : ℍ} (hx : 0 < quatRho x) :
    quatPartialX0 G x =
      deriv (fun t : ℝ ↦ G (Quaternion.sliceEmbed (quatUnitIm x) ⟨t, quatRho x⟩)) x.re := by
  rw [quatPartialX0_def]; congr 1; funext t; congr 1
  rw [Quaternion.sliceEmbed_def, quatUnitIm_def, smul_smul, mul_inv_cancel₀ hx.ne', one_smul]

/-- Sum $\partial_{\mathrm{rad}} G + \overline{\partial}_{\mathrm{rad}} G = \partial_{x_0} G$. -/
theorem radialDeriv_add_radialCauchyRiemann (G : ℍ → ℍ) (x : ℍ) :
    radialDeriv G x + radialCauchyRiemann G x = quatPartialX0 G x := by
  rw [radialDeriv_def, radialCauchyRiemann_def, ← smul_add]
  have hsum : quatPartialX0 G x - quatUnitIm x * quatPartialRho G x +
      (quatPartialX0 G x + quatUnitIm x * quatPartialRho G x) =
      (2 : ℝ) • quatPartialX0 G x := by rw [two_smul]; abel
  rw [hsum, smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_smul]

/-- If $\overline{\partial}_{\mathrm{rad}} G(x) = 0$, then
$\partial_{\mathrm{rad}} G(x) = \partial_{x_0} G(x)$ (`\label{primitive}`). -/
theorem radialDeriv_eq_quatPartialX0 {G : ℍ → ℍ} {x : ℍ} (hcr : radialCauchyRiemann G x = 0) :
    radialDeriv G x = quatPartialX0 G x := by
  have h := radialDeriv_add_radialCauchyRiemann G x; rwa [hcr, add_zero] at h

/-- A quaternion-valued function $G$ is radially holomorphic on $\Lambda$ if on $\Lambda$ we have
$\rho > 0$, slice coordinate differentiability along $x_0$ and $\rho$, and
$\overline{\partial}_{\mathrm{rad}} G = 0$ (`\label{CRDO-con}`). -/
def IsRadiallyHolomorphicOn (G : ℍ → ℍ) (Λ : Set ℍ) : Prop :=
  ∀ x ∈ Λ, 0 < quatRho x ∧
    DifferentiableAt ℝ (fun t : ℝ ↦ G ((t : ℍ) + x.im)) x.re ∧
    DifferentiableAt ℝ (fun r : ℝ ↦ G (Quaternion.sliceEmbed (quatUnitIm x) ⟨x.re, r⟩))
      (quatRho x) ∧
    radialCauchyRiemann G x = 0

/-- A quaternion-valued function $H$ is radially anti-holomorphic on $\Lambda$ if its quaternion
conjugate $x \mapsto \overline{H(x)}$ is radially holomorphic on $\Lambda$. -/
def IsRadiallyAntiHolomorphicOn (H : ℍ → ℍ) (Λ : Set ℍ) : Prop :=
  IsRadiallyHolomorphicOn (fun x ↦ star (H x)) Λ

/-- Conjugation equivalence: $x \mapsto \overline{G(x)}$ is radially anti-holomorphic on $\Lambda$
if and only if $G$ is radially holomorphic on $\Lambda$. -/
theorem isRadiallyAntiHolomorphicOn_star_iff (G : ℍ → ℍ) (Λ : Set ℍ) :
    IsRadiallyAntiHolomorphicOn (fun x ↦ star (G x)) Λ ↔ IsRadiallyHolomorphicOn G Λ := by
  simp [IsRadiallyAntiHolomorphicOn]

/-- A function $G$ is a radially holomorphic primitive of $F$ on $\Lambda$ if $G$ and $F$ are
radially holomorphic on $\Lambda$ and $\partial_{\mathrm{rad}} G = F$ on $\Lambda$. -/
def IsRadiallyHolomorphicPrimitiveOn (G F : ℍ → ℍ) (Λ : Set ℍ) : Prop :=
  IsRadiallyHolomorphicOn G Λ ∧ IsRadiallyHolomorphicOn F Λ ∧ ∀ x ∈ Λ, radialDeriv G x = F x

private lemma hasSliceComplexDerivAt {G : ℍ → ℍ} {x : ℍ} (hx : 0 < quatRho x)
    {f : ℂ → ℂ} {f' : ℂ} (hf : HasDerivAt f f' ⟨x.re, quatRho x⟩)
    (hEq : ∀ᶠ z in 𝓝 (⟨x.re, quatRho x⟩ : ℂ),
      G (Quaternion.sliceEmbed (quatUnitIm x) z) = Quaternion.sliceEmbed (quatUnitIm x) (f z)) :
    HasDerivAt (fun t : ℝ ↦ G ((t : ℍ) + x.im))
      (Quaternion.sliceEmbed (quatUnitIm x) f') x.re ∧
    HasDerivAt (fun r : ℝ ↦ G (Quaternion.sliceEmbed (quatUnitIm x) ⟨x.re, r⟩))
      (quatUnitIm x * Quaternion.sliceEmbed (quatUnitIm x) f') (quatRho x) := by
  set I : ℍ := quatUnitIm x
  have hI : I ∈ Quaternion.imaginaryUnitSphere := quatUnitIm_mem_imaginaryUnitSphere hx
  set z₀ : ℂ := ⟨x.re, quatRho x⟩
  have hfR : HasFDerivAt f (f' • (1 : ℂ →L[ℝ] ℂ)) z₀ := hf.complexToReal_fderiv
  let γ₁ : ℝ → ℂ := fun t ↦ (t : ℂ) + (quatRho x : ℂ) * Complex.I
  have hγ₁_eq : ∀ t : ℝ, γ₁ t = ⟨t, quatRho x⟩ := fun t ↦ by apply Complex.ext <;> simp [γ₁]
  have hγ₁ : HasDerivAt γ₁ (1 : ℂ) x.re := by
    simpa [γ₁] using (Complex.ofRealCLM.hasDerivAt (x := x.re)).add_const
      ((quatRho x : ℂ) * Complex.I)
  have hγ₁_at : γ₁ x.re = z₀ := hγ₁_eq x.re
  have hc₁ : HasDerivAt (fun t : ℝ ↦ Quaternion.sliceEmbed I (f (γ₁ t)))
      (Quaternion.sliceEmbed I f') x.re := by
    have hcomp := (hγ₁_at ▸ hfR).comp_hasDerivAt x.re hγ₁
    have hclm := (Quaternion.sliceEmbedCLM I).hasFDerivAt.comp_hasDerivAt x.re hcomp
    refine (hclm.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · simp [Function.comp_apply]
    · simp
  have hev₁ : (fun t : ℝ ↦ G ((t : ℍ) + x.im)) =ᶠ[𝓝 x.re]
      fun t : ℝ ↦ Quaternion.sliceEmbed I (f (γ₁ t)) := by
    have hlim : Tendsto γ₁ (𝓝 x.re) (𝓝 z₀) := hγ₁_at ▸ hγ₁.continuousAt.tendsto
    filter_upwards [hlim.eventually hEq] with t ht
    have harg : (t : ℍ) + x.im = Quaternion.sliceEmbed I (γ₁ t) := by
      change (t : ℍ) + x.im = Quaternion.sliceEmbed (quatUnitIm x) (γ₁ t)
      rw [hγ₁_eq t, Quaternion.sliceEmbed_def, quatUnitIm_def, smul_smul,
        mul_inv_cancel₀ hx.ne', one_smul]
    rw [harg, ht]
  let γ₂ : ℝ → ℂ := fun r ↦ (x.re : ℂ) + r • Complex.I
  have hγ₂_eq : ∀ r : ℝ, γ₂ r = ⟨x.re, r⟩ := fun r ↦ by
    apply Complex.ext <;> simp [γ₂, Complex.real_smul]
  have hγ₂ : HasDerivAt γ₂ Complex.I (quatRho x) := by
    simpa [γ₂] using ((hasDerivAt_id' (quatRho x)).smul_const Complex.I).const_add (x.re : ℂ)
  have hγ₂_at : γ₂ (quatRho x) = z₀ := hγ₂_eq (quatRho x)
  have hc₂ : HasDerivAt (fun r : ℝ ↦ Quaternion.sliceEmbed I (f (γ₂ r)))
      (I * Quaternion.sliceEmbed I f') (quatRho x) := by
    have hcomp := (hγ₂_at ▸ hfR).comp_hasDerivAt (quatRho x) hγ₂
    have hclm := (Quaternion.sliceEmbedCLM I).hasFDerivAt.comp_hasDerivAt (quatRho x) hcomp
    refine (hclm.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
    · simp [Function.comp_apply]
    · simp only [Quaternion.sliceEmbedCLM_apply, smul_apply, one_apply_eq_self, smul_eq_mul,
        mul_comm f' Complex.I]
      rw [Quaternion.sliceEmbed_mul hI, Quaternion.sliceEmbed_I]
  have hev₂ : (fun r : ℝ ↦ G (Quaternion.sliceEmbed I ⟨x.re, r⟩)) =ᶠ[𝓝 (quatRho x)]
      fun r : ℝ ↦ Quaternion.sliceEmbed I (f (γ₂ r)) := by
    have hlim : Tendsto γ₂ (𝓝 (quatRho x)) (𝓝 z₀) := hγ₂_at ▸ hγ₂.continuousAt.tendsto
    filter_upwards [hlim.eventually hEq] with r hr
    rw [← hγ₂_eq r, hr]
  exact ⟨hc₁.congr_of_eventuallyEq hev₁, hc₂.congr_of_eventuallyEq hev₂⟩

/-- **Slice bridge (Cauchy–Riemann)**: if $G$ agrees near $\iota_{I(x)}(x_0 + i\rho)$ with
$\iota_{I(x)} \circ f$ for a holomorphic slice map $f$, then
$\overline{\partial}_{\mathrm{rad}} G(x) = 0$. -/
theorem radialCauchyRiemann_eq_zero_of_sliceEmbed {G : ℍ → ℍ} {x : ℍ} (hx : 0 < quatRho x)
    {f : ℂ → ℂ} {f' : ℂ} (hf : HasDerivAt f f' ⟨x.re, quatRho x⟩)
    (hEq : ∀ᶠ z in 𝓝 (⟨x.re, quatRho x⟩ : ℂ),
      G (Quaternion.sliceEmbed (quatUnitIm x) z) = Quaternion.sliceEmbed (quatUnitIm x) (f z)) :
    radialCauchyRiemann G x = 0 := by
  obtain ⟨hd₀, hdρ⟩ := hasSliceComplexDerivAt hx hf hEq
  rw [radialCauchyRiemann_def, quatPartialX0_def, quatPartialRho_def, hd₀.deriv, hdρ.deriv,
    ← mul_assoc, ← sq, quatUnitIm_sq hx, neg_one_mul, add_neg_cancel, smul_zero]

/-- **Slice bridge (radial derivative)**: if $G$ agrees near $\iota_{I(x)}(x_0 + i\rho)$ with
$\iota_{I(x)} \circ f$ for `HasDerivAt f f'`, then
$\partial_{\mathrm{rad}} G(x) = \iota_{I(x)}(f')$. -/
theorem radialDeriv_eq_of_sliceEmbed {G : ℍ → ℍ} {x : ℍ} (hx : 0 < quatRho x)
    {f : ℂ → ℂ} {f' : ℂ} (hf : HasDerivAt f f' ⟨x.re, quatRho x⟩)
    (hEq : ∀ᶠ z in 𝓝 (⟨x.re, quatRho x⟩ : ℂ),
      G (Quaternion.sliceEmbed (quatUnitIm x) z) = Quaternion.sliceEmbed (quatUnitIm x) (f z)) :
    radialDeriv G x = Quaternion.sliceEmbed (quatUnitIm x) f' := by
  obtain ⟨hd₀, hdρ⟩ := hasSliceComplexDerivAt hx hf hEq
  rw [radialDeriv_def, quatPartialX0_def, quatPartialRho_def, hd₀.deriv, hdρ.deriv,
    ← mul_assoc, ← sq, quatUnitIm_sq hx, neg_one_mul, sub_neg_eq_add, ← two_smul ℝ, smul_smul,
    inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_smul]

/-- **Slice bridge (holomorphicity)**: if on $\Lambda$ we have $\rho > 0$ and $G$ agrees locally on
each slice $I(x)$ with a holomorphic function, then $G$ is radially holomorphic on $\Lambda$. -/
theorem isRadiallyHolomorphicOn_of_sliceEmbed {G : ℍ → ℍ} {Λ : Set ℍ}
    (hSlice : ∀ x ∈ Λ, 0 < quatRho x ∧ ∃ (f : ℂ → ℂ) (f' : ℂ),
      HasDerivAt f f' ⟨x.re, quatRho x⟩ ∧
      ∀ᶠ z in 𝓝 (⟨x.re, quatRho x⟩ : ℂ),
        G (Quaternion.sliceEmbed (quatUnitIm x) z) = Quaternion.sliceEmbed (quatUnitIm x) (f z)) :
    IsRadiallyHolomorphicOn G Λ := by
  intro x hxΛ
  obtain ⟨hx, f, f', hf, hEq⟩ := hSlice x hxΛ
  obtain ⟨hd₀, hdρ⟩ := hasSliceComplexDerivAt hx hf hEq
  exact ⟨hx, hd₀.differentiableAt, hdρ.differentiableAt,
    radialCauchyRiemann_eq_zero_of_sliceEmbed hx hf hEq⟩

/-! ### 2. Elementary Radially Holomorphic Functions and Derivatives -/

private lemma sliceEmbed_pow_eq (x : ℍ) (hx : 0 < quatRho x) (n : ℕ) :
    ∀ᶠ z in 𝓝 (⟨x.re, quatRho x⟩ : ℂ),
      (Quaternion.sliceEmbed (quatUnitIm x) z) ^ n =
        Quaternion.sliceEmbed (quatUnitIm x) (z ^ n) :=
  Eventually.of_forall fun z ↦
    (Quaternion.sliceEmbed_pow (quatUnitIm_mem_imaginaryUnitSphere hx) z n).symm

/-- Power maps satisfy $\overline{\partial}_{\mathrm{rad}}(x^n) = 0$ for $\rho(x) > 0$. -/
theorem radialCauchyRiemann_pow (n : ℕ) {x : ℍ} (hx : 0 < quatRho x) :
    radialCauchyRiemann (fun y : ℍ ↦ y ^ n) x = 0 :=
  radialCauchyRiemann_eq_zero_of_sliceEmbed (G := fun y : ℍ ↦ y ^ n) hx
    (hasDerivAt_pow n (⟨x.re, quatRho x⟩ : ℂ)) (sliceEmbed_pow_eq x hx n)

/-- Radial derivative $\partial_{\mathrm{rad}}(x^n) = n x^{n-1}$ for $\rho(x) > 0$. -/
theorem radialDeriv_pow (n : ℕ) {x : ℍ} (hx : 0 < quatRho x) :
    radialDeriv (fun y : ℍ ↦ y ^ n) x = (n : ℝ) • x ^ (n - 1) := by
  have hI := quatUnitIm_mem_imaginaryUnitSphere hx
  rw [radialDeriv_eq_of_sliceEmbed (G := fun y : ℍ ↦ y ^ n) hx
    (hasDerivAt_pow n (⟨x.re, quatRho x⟩ : ℂ)) (sliceEmbed_pow_eq x hx n)]
  have hcast : ((n : ℂ) * (⟨x.re, quatRho x⟩ : ℂ) ^ (n - 1)) =
      (n : ℝ) • (⟨x.re, quatRho x⟩ : ℂ) ^ (n - 1) := by rw [Complex.real_smul]; push_cast; rfl
  rw [hcast, Quaternion.sliceEmbed_smul, Quaternion.sliceEmbed_pow hI,
    ← eq_sliceEmbed_quatUnitIm hx]

/-- Every power map $x \mapsto x^n$ is radially holomorphic on $\{\rho > 0\}$. -/
theorem isRadiallyHolomorphicOn_pow (n : ℕ) :
    IsRadiallyHolomorphicOn (fun y : ℍ ↦ y ^ n) {x : ℍ | 0 < quatRho x} :=
  isRadiallyHolomorphicOn_of_sliceEmbed fun x hx ↦
    ⟨hx, fun z ↦ z ^ n, _, hasDerivAt_pow n (⟨x.re, quatRho x⟩ : ℂ), sliceEmbed_pow_eq x hx n⟩

/-- $\overline{\partial}_{\mathrm{rad}}(e^x) = 0$ for $\rho(x) > 0$. -/
theorem radialCauchyRiemann_exp {x : ℍ} (hx : 0 < quatRho x) :
    radialCauchyRiemann NormedSpace.exp x = 0 :=
  radialCauchyRiemann_eq_zero_of_sliceEmbed hx (Complex.hasDerivAt_exp ⟨x.re, quatRho x⟩)
    (Eventually.of_forall fun z ↦ quatExp_sliceEmbed (quatUnitIm_mem_imaginaryUnitSphere hx) z)

/-- Radial derivative $\partial_{\mathrm{rad}}(e^x) = e^x$ for $\rho(x) > 0$. -/
theorem radialDeriv_exp {x : ℍ} (hx : 0 < quatRho x) :
    radialDeriv NormedSpace.exp x = NormedSpace.exp x := by
  have hI := quatUnitIm_mem_imaginaryUnitSphere hx
  rw [radialDeriv_eq_of_sliceEmbed hx (Complex.hasDerivAt_exp ⟨x.re, quatRho x⟩)
    (Eventually.of_forall fun z ↦ quatExp_sliceEmbed hI z),
    ← quatExp_sliceEmbed hI, ← eq_sliceEmbed_quatUnitIm hx]

/-- The quaternionic exponential is radially holomorphic on $\{\rho > 0\}$. -/
theorem isRadiallyHolomorphicOn_exp :
    IsRadiallyHolomorphicOn NormedSpace.exp {x : ℍ | 0 < quatRho x} :=
  isRadiallyHolomorphicOn_of_sliceEmbed fun x hx ↦
    ⟨hx, Complex.exp, _, Complex.hasDerivAt_exp ⟨x.re, quatRho x⟩,
      Eventually.of_forall fun z ↦ quatExp_sliceEmbed (quatUnitIm_mem_imaginaryUnitSphere hx) z⟩

/-- $\overline{\partial}_{\mathrm{rad}}(\cos x) = 0$ for $\rho(x) > 0$. -/
theorem radialCauchyRiemann_quatCos {x : ℍ} (hx : 0 < quatRho x) :
    radialCauchyRiemann quatCos x = 0 :=
  radialCauchyRiemann_eq_zero_of_sliceEmbed hx (Complex.hasDerivAt_cos ⟨x.re, quatRho x⟩)
    (Eventually.of_forall fun z ↦ quatCos_sliceEmbed (quatUnitIm_mem_imaginaryUnitSphere hx) z)

/-- Radial derivative $\partial_{\mathrm{rad}}(\cos x) = -\sin x$ for $\rho(x) > 0$. -/
theorem radialDeriv_quatCos {x : ℍ} (hx : 0 < quatRho x) :
    radialDeriv quatCos x = -quatSin x := by
  have hI := quatUnitIm_mem_imaginaryUnitSphere hx
  rw [radialDeriv_eq_of_sliceEmbed hx (Complex.hasDerivAt_cos ⟨x.re, quatRho x⟩)
    (Eventually.of_forall fun z ↦ quatCos_sliceEmbed hI z),
    Quaternion.sliceEmbed_neg, ← quatSin_sliceEmbed hI, ← eq_sliceEmbed_quatUnitIm hx]

/-- The quaternionic cosine is radially holomorphic on $\{\rho > 0\}$. -/
theorem isRadiallyHolomorphicOn_quatCos :
    IsRadiallyHolomorphicOn quatCos {x : ℍ | 0 < quatRho x} :=
  isRadiallyHolomorphicOn_of_sliceEmbed fun x hx ↦
    ⟨hx, Complex.cos, _, Complex.hasDerivAt_cos ⟨x.re, quatRho x⟩,
      Eventually.of_forall fun z ↦ quatCos_sliceEmbed (quatUnitIm_mem_imaginaryUnitSphere hx) z⟩

/-- $\overline{\partial}_{\mathrm{rad}}(\sin x) = 0$ for $\rho(x) > 0$. -/
theorem radialCauchyRiemann_quatSin {x : ℍ} (hx : 0 < quatRho x) :
    radialCauchyRiemann quatSin x = 0 :=
  radialCauchyRiemann_eq_zero_of_sliceEmbed hx (Complex.hasDerivAt_sin ⟨x.re, quatRho x⟩)
    (Eventually.of_forall fun z ↦ quatSin_sliceEmbed (quatUnitIm_mem_imaginaryUnitSphere hx) z)

/-- Radial derivative $\partial_{\mathrm{rad}}(\sin x) = \cos x$ for $\rho(x) > 0$. -/
theorem radialDeriv_quatSin {x : ℍ} (hx : 0 < quatRho x) :
    radialDeriv quatSin x = quatCos x := by
  have hI := quatUnitIm_mem_imaginaryUnitSphere hx
  rw [radialDeriv_eq_of_sliceEmbed hx (Complex.hasDerivAt_sin ⟨x.re, quatRho x⟩)
    (Eventually.of_forall fun z ↦ quatSin_sliceEmbed hI z),
    ← quatCos_sliceEmbed hI, ← eq_sliceEmbed_quatUnitIm hx]

/-- The quaternionic sine is radially holomorphic on $\{\rho > 0\}$. -/
theorem isRadiallyHolomorphicOn_quatSin :
    IsRadiallyHolomorphicOn quatSin {x : ℍ | 0 < quatRho x} :=
  isRadiallyHolomorphicOn_of_sliceEmbed fun x hx ↦
    ⟨hx, Complex.sin, _, Complex.hasDerivAt_sin ⟨x.re, quatRho x⟩,
      Eventually.of_forall fun z ↦ quatSin_sliceEmbed (quatUnitIm_mem_imaginaryUnitSphere hx) z⟩

private lemma mem_slitPlane_of_im_pos {z : ℂ} (hz : 0 < z.im) : z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inr hz.ne')

private lemma sliceEmbed_quatLog_eventually {x : ℍ} (hx : 0 < quatRho x) :
    ∀ᶠ z in 𝓝 (⟨x.re, quatRho x⟩ : ℂ),
      quatLog (Quaternion.sliceEmbed (quatUnitIm x) z) =
        Quaternion.sliceEmbed (quatUnitIm x) (Complex.log z) := by
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  filter_upwards [hopen.mem_nhds (by simpa using hx)] with z hz
  exact quatLog_sliceEmbed (quatUnitIm_mem_imaginaryUnitSphere hx) hz

/-- $\overline{\partial}_{\mathrm{rad}}(\ln x) = 0$ for $\rho(x) > 0$. -/
theorem radialCauchyRiemann_quatLog {x : ℍ} (hx : 0 < quatRho x) :
    radialCauchyRiemann quatLog x = 0 :=
  radialCauchyRiemann_eq_zero_of_sliceEmbed hx
    (Complex.hasDerivAt_log (mem_slitPlane_of_im_pos (by simpa using hx)))
    (sliceEmbed_quatLog_eventually hx)

/-- Radial derivative $\partial_{\mathrm{rad}}(\ln x) = x^{-1}$ for $\rho(x) > 0$. -/
theorem radialDeriv_quatLog {x : ℍ} (hx : 0 < quatRho x) :
    radialDeriv quatLog x = x⁻¹ := by
  have hI := quatUnitIm_mem_imaginaryUnitSphere hx
  rw [radialDeriv_eq_of_sliceEmbed hx
    (Complex.hasDerivAt_log (mem_slitPlane_of_im_pos (by simpa using hx)))
    (sliceEmbed_quatLog_eventually hx), Quaternion.sliceEmbed_inv hI,
    ← eq_sliceEmbed_quatUnitIm hx]

/-- The principal quaternionic logarithm is radially holomorphic on $\{\rho > 0\}$. -/
theorem isRadiallyHolomorphicOn_quatLog :
    IsRadiallyHolomorphicOn quatLog {x : ℍ | 0 < quatRho x} :=
  isRadiallyHolomorphicOn_of_sliceEmbed fun x hx ↦
    ⟨hx, Complex.log, _, Complex.hasDerivAt_log (mem_slitPlane_of_im_pos (by simpa using hx)),
      sliceEmbed_quatLog_eventually hx⟩

/-! ### 3. Fueter Lift, Stokes–Beltrami System, Potential Theory, and Jacobian Invariants -/

/-- Partial derivative $\partial f / \partial x_0 (x_0, \rho)$ in the meridian plane. -/
noncomputable def meridPartialX0 (f : ℝ → ℝ → ℝ) (x₀ ρ : ℝ) : ℝ :=
  deriv (fun t : ℝ ↦ f t ρ) x₀

/-- Definitional unfolding of `meridPartialX0`. -/
theorem meridPartialX0_def (f : ℝ → ℝ → ℝ) (x₀ ρ : ℝ) :
    meridPartialX0 f x₀ ρ = deriv (fun t : ℝ ↦ f t ρ) x₀ := rfl

/-- Partial derivative $\partial f / \partial \rho (x_0, \rho)$ in the meridian plane. -/
noncomputable def meridPartialRho (f : ℝ → ℝ → ℝ) (x₀ ρ : ℝ) : ℝ :=
  deriv (fun r : ℝ ↦ f x₀ r) ρ

/-- Definitional unfolding of `meridPartialRho`. -/
theorem meridPartialRho_def (f : ℝ → ℝ → ℝ) (x₀ ρ : ℝ) :
    meridPartialRho f x₀ ρ = deriv (fun r : ℝ ↦ f x₀ r) ρ := rfl

/-- Axially symmetric Fueter lift $G(x) = g(x_0, \rho(x)) + \hat{g}(x_0, \rho(x)) I(x)$. -/
noncomputable def fueterLift (g gHat : ℝ → ℝ → ℝ) (x : ℍ) : ℍ :=
  (g x.re (quatRho x) : ℍ) + (gHat x.re (quatRho x)) • quatUnitIm x

/-- Definitional unfolding of `fueterLift`. -/
theorem fueterLift_def (g gHat : ℝ → ℝ → ℝ) (x : ℍ) :
    fueterLift g gHat x = (g x.re (quatRho x) : ℍ) + (gHat x.re (quatRho x)) • quatUnitIm x := rfl

/-- Quaternionic conjugation on a Fueter lift negates the stream component:
$\overline{g + I \hat{g}} = g - I \hat{g}$. -/
theorem star_fueterLift (g gHat : ℝ → ℝ → ℝ) (x : ℍ) :
    star (fueterLift g gHat x) = fueterLift g (fun x₀ ρ ↦ -gHat x₀ ρ) x := by
  rw [fueterLift_def, fueterLift_def, star_add, Quaternion.star_coe, Quaternion.star_smul,
    star_quatUnitIm, smul_neg, neg_smul]

/-- Cauchy–Riemann / $\alpha = 2$ Stokes–Beltrami system in the meridian half-plane
(`\label{Stokes-Beltrami-1}`):
$\partial_{x_0} g = \partial_\rho \hat{g}$ and $\partial_\rho g = -\partial_{x_0} \hat{g}$. -/
def IsStokesBeltramiAt (g gHat : ℝ → ℝ → ℝ) (x₀ ρ : ℝ) : Prop :=
  meridPartialX0 g x₀ ρ = meridPartialRho gHat x₀ ρ ∧
    meridPartialRho g x₀ ρ = -meridPartialX0 gHat x₀ ρ

/-- Two-dimensional meridian Laplace equation
$\partial_{x_0}^2 f(x_0, \rho) + \partial_\rho^2 f(x_0, \rho) = 0$. -/
def IsMeridHarmonicAt (f : ℝ → ℝ → ℝ) (x₀ ρ : ℝ) : Prop :=
  meridPartialX0 (meridPartialX0 f) x₀ ρ + meridPartialRho (meridPartialRho f) x₀ ρ = 0

/-- Meridian vector field system (`\label{Bryukhov-merid-vec}`):
$\partial_{x_0} V_0 + \partial_\rho V_\rho = 0$ and $\partial_\rho V_0 = \partial_{x_0} V_\rho$. -/
def IsMeridVecSystemAt (V₀ Vρ : ℝ → ℝ → ℝ) (x₀ ρ : ℝ) : Prop :=
  meridPartialX0 V₀ x₀ ρ + meridPartialRho Vρ x₀ ρ = 0 ∧
    meridPartialRho V₀ x₀ ρ = meridPartialX0 Vρ x₀ ρ

private lemma hasDerivAt_fueterLift_slices {g gHat : ℝ → ℝ → ℝ} {x : ℍ} (hx : 0 < quatRho x)
    (hgx : DifferentiableAt ℝ (fun t ↦ g t (quatRho x)) x.re)
    (hgHatx : DifferentiableAt ℝ (fun t ↦ gHat t (quatRho x)) x.re)
    (hgr : DifferentiableAt ℝ (fun r ↦ g x.re r) (quatRho x))
    (hgHatr : DifferentiableAt ℝ (fun r ↦ gHat x.re r) (quatRho x)) :
    HasDerivAt (fun t : ℝ ↦ fueterLift g gHat ((t : ℍ) + x.im))
      ((meridPartialX0 g x.re (quatRho x) : ℍ) +
        meridPartialX0 gHat x.re (quatRho x) • quatUnitIm x) x.re ∧
    HasDerivAt (fun r : ℝ ↦ fueterLift g gHat (Quaternion.sliceEmbed (quatUnitIm x) ⟨x.re, r⟩))
      ((meridPartialRho g x.re (quatRho x) : ℍ) +
        meridPartialRho gHat x.re (quatRho x) • quatUnitIm x) (quatRho x) := by
  set I : ℍ := quatUnitIm x
  have hI : I ∈ Quaternion.imaginaryUnitSphere := quatUnitIm_mem_imaginaryUnitSphere hx
  have hfn_t : (fun t : ℝ ↦ fueterLift g gHat ((t : ℍ) + x.im)) =
      fun t : ℝ ↦ g t (quatRho x) • (1 : ℍ) + gHat t (quatRho x) • I := by
    funext t
    have hre : ((t : ℍ) + x.im).re = t := by simp
    have him : ((t : ℍ) + x.im).im = x.im := by simp
    have hρ : quatRho ((t : ℍ) + x.im) = quatRho x := by rw [quatRho_def, him, ← quatRho_def]
    have hu : quatUnitIm ((t : ℍ) + x.im) = I := by rw [quatUnitIm_def, him, hρ, ← quatUnitIm_def]
    rw [fueterLift_def, hre, hρ, hu, ← Quaternion.coe_mul_eq_smul _ (1 : ℍ), mul_one]
  have hder_t : HasDerivAt (fun t : ℝ ↦ g t (quatRho x) • (1 : ℍ) + gHat t (quatRho x) • I)
      ((meridPartialX0 g x.re (quatRho x) : ℍ) +
        meridPartialX0 gHat x.re (quatRho x) • I) x.re := by
    have h1 := hgx.hasDerivAt.smul_const (1 : ℍ)
    rw [← meridPartialX0_def, ← Quaternion.coe_mul_eq_smul _ (1 : ℍ), mul_one] at h1
    exact h1.add (hgHatx.hasDerivAt.smul_const I)
  have hfn_r : (fun r : ℝ ↦ fueterLift g gHat (Quaternion.sliceEmbed I ⟨x.re, r⟩)) =ᶠ[𝓝 (quatRho x)]
      fun r : ℝ ↦ g x.re r • (1 : ℍ) + gHat x.re r • I := by
    filter_upwards [Ioi_mem_nhds hx] with r (hr : 0 < r)
    have hre : (Quaternion.sliceEmbed I ⟨x.re, r⟩).re = x.re := Quaternion.re_sliceEmbed hI _
    have him : (Quaternion.sliceEmbed I ⟨x.re, r⟩).im = r • I := Quaternion.im_sliceEmbed hI _
    have hρ : quatRho (Quaternion.sliceEmbed I ⟨x.re, r⟩) = r := by
      rw [quatRho_def, him, norm_smul, Real.norm_of_nonneg hr.le, hI.2, mul_one]
    have hu : quatUnitIm (Quaternion.sliceEmbed I ⟨x.re, r⟩) = I := by
      rw [quatUnitIm_def, him, hρ, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    rw [fueterLift_def, hre, hρ, hu, ← Quaternion.coe_mul_eq_smul _ (1 : ℍ), mul_one]
  have hder_r : HasDerivAt (fun r : ℝ ↦ g x.re r • (1 : ℍ) + gHat x.re r • I)
      ((meridPartialRho g x.re (quatRho x) : ℍ) +
        meridPartialRho gHat x.re (quatRho x) • I) (quatRho x) := by
    have h1 := hgr.hasDerivAt.smul_const (1 : ℍ)
    rw [← meridPartialRho_def, ← Quaternion.coe_mul_eq_smul _ (1 : ℍ), mul_one] at h1
    exact h1.add (hgHatr.hasDerivAt.smul_const I)
  exact ⟨hfn_t ▸ hder_t, hder_r.congr_of_eventuallyEq hfn_r⟩

/-- Equivalence between the radial Cauchy–Riemann equation $\overline{\partial}_{\mathrm{rad}}
(g + I \hat{g}) = 0$ and the Stokes–Beltrami system `\label{Stokes-Beltrami-1}` at points with
$\rho(x) > 0$. -/
theorem radialCauchyRiemann_fueterLift_eq_zero_iff {g gHat : ℝ → ℝ → ℝ} {x : ℍ}
    (hx : 0 < quatRho x) (hgx : DifferentiableAt ℝ (fun t ↦ g t (quatRho x)) x.re)
    (hgHatx : DifferentiableAt ℝ (fun t ↦ gHat t (quatRho x)) x.re)
    (hgr : DifferentiableAt ℝ (fun r ↦ g x.re r) (quatRho x))
    (hgHatr : DifferentiableAt ℝ (fun r ↦ gHat x.re r) (quatRho x)) :
    radialCauchyRiemann (fueterLift g gHat) x = 0 ↔
      IsStokesBeltramiAt g gHat x.re (quatRho x) := by
  set I : ℍ := quatUnitIm x
  have hI : I ∈ Quaternion.imaginaryUnitSphere := quatUnitIm_mem_imaginaryUnitSphere hx
  obtain ⟨hd₀, hdρ⟩ := hasDerivAt_fueterLift_slices hx hgx hgHatx hgr hgHatr
  have hmul : quatUnitIm x * quatPartialRho (fueterLift g gHat) x =
      -(meridPartialRho gHat x.re (quatRho x) : ℍ) +
        meridPartialRho g x.re (quatRho x) • I := by
    change I * quatPartialRho (fueterLift g gHat) x = _
    rw [quatPartialRho_def, hdρ.deriv, mul_add, Quaternion.mul_coe_eq_smul, mul_smul_comm,
      ← sq, quatUnitIm_sq hx, smul_neg, ← Quaternion.coe_mul_eq_smul _ (1 : ℍ), mul_one, add_comm]
  have hcr : radialCauchyRiemann (fueterLift g gHat) x =
      (2⁻¹ : ℝ) • Quaternion.sliceEmbed I
        ⟨meridPartialX0 g x.re (quatRho x) - meridPartialRho gHat x.re (quatRho x),
          meridPartialX0 gHat x.re (quatRho x) + meridPartialRho g x.re (quatRho x)⟩ := by
    rw [radialCauchyRiemann_def, quatPartialX0_def, hd₀.deriv, hmul, Quaternion.sliceEmbed_def]
    congr 1
    change (meridPartialX0 g x.re (quatRho x) : ℍ) + meridPartialX0 gHat x.re (quatRho x) • I +
      (-(meridPartialRho gHat x.re (quatRho x) : ℍ) +
        meridPartialRho g x.re (quatRho x) • I) =
      ((meridPartialX0 g x.re (quatRho x) - meridPartialRho gHat x.re (quatRho x) : ℝ) : ℍ) +
        (meridPartialX0 gHat x.re (quatRho x) + meridPartialRho g x.re (quatRho x)) • I
    rw [Quaternion.coe_sub, sub_eq_add_neg, add_smul]
    abel
  rw [hcr, smul_eq_zero, or_iff_right (inv_ne_zero two_ne_zero),
    ← Quaternion.sliceEmbed_zero I, (Quaternion.sliceEmbed_injective hI).eq_iff, Complex.ext_iff]
  simp only [Complex.zero_re, Complex.zero_im, sub_eq_zero, IsStokesBeltramiAt]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩

/-- Radial derivative of a Fueter lift $G = g + I \hat{g}$ when $\overline{\partial}_{\mathrm{rad}}
G(x) = 0$: $\partial_{\mathrm{rad}} G(x) = \partial_{x_0} g - (\partial_\rho g) I$. -/
theorem radialDeriv_fueterLift_of_isStokesBeltramiAt {g gHat : ℝ → ℝ → ℝ} {x : ℍ}
    (hx : 0 < quatRho x) (hgx : DifferentiableAt ℝ (fun t ↦ g t (quatRho x)) x.re)
    (hgHatx : DifferentiableAt ℝ (fun t ↦ gHat t (quatRho x)) x.re)
    (hgr : DifferentiableAt ℝ (fun r ↦ g x.re r) (quatRho x))
    (hgHatr : DifferentiableAt ℝ (fun r ↦ gHat x.re r) (quatRho x))
    (hsb : IsStokesBeltramiAt g gHat x.re (quatRho x)) :
    radialDeriv (fueterLift g gHat) x =
      fueterLift (meridPartialX0 g) (fun x₀ ρ ↦ -meridPartialRho g x₀ ρ) x := by
  have hcr : radialCauchyRiemann (fueterLift g gHat) x = 0 :=
    (radialCauchyRiemann_fueterLift_eq_zero_iff hx hgx hgHatx hgr hgHatr).mpr hsb
  obtain ⟨hd₀, _⟩ := hasDerivAt_fueterLift_slices hx hgx hgHatx hgr hgHatr
  rw [radialDeriv_eq_quatPartialX0 hcr, quatPartialX0_def, hd₀.deriv, fueterLift_def]
  congr 2
  linarith [hsb.2]

private lemma meridPartial_c2_data {f : ℝ → ℝ → ℝ} {p₀ : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) p₀) :
    ∃ f' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ, DifferentiableAt ℝ f' p₀ ∧
      fderiv ℝ f' p₀ (1, 0) (0, 1) = fderiv ℝ f' p₀ (0, 1) (1, 0) ∧
      (Function.uncurry (meridPartialX0 f) =ᶠ[𝓝 p₀] fun p ↦ f' p (1, 0)) ∧
      (Function.uncurry (meridPartialRho f) =ᶠ[𝓝 p₀] fun p ↦ f' p (0, 1)) := by
  obtain ⟨f', ⟨u, hu, hf'⟩, hf'_cd⟩ := contDiffAt_succ_iff_hasFDerivAt.mp hf
  have hsymm : fderiv ℝ f' p₀ (1, 0) (0, 1) = fderiv ℝ f' p₀ (0, 1) (1, 0) := by
    have hev : f' =ᶠ[𝓝 p₀] fderiv ℝ (Function.uncurry f) := by
      filter_upwards [hu] with p hp using (hf' p hp).fderiv.symm
    rw [hev.fderiv_eq]
    exact hf.isSymmSndFDerivAt (by simp) (1, 0) (0, 1)
  refine ⟨f', hf'_cd.differentiableAt one_ne_zero, hsymm, ?_, ?_⟩
  · filter_upwards [hu] with p hp
    have hd := (hf' p hp).comp_hasDerivAt p.1
      ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
    exact hd.deriv
  · filter_upwards [hu] with p hp
    have hd := (hf' p hp).comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
    exact hd.deriv

private lemma meridPartial2_comm {f : ℝ → ℝ → ℝ} {x₀ ρ : ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x₀, ρ)) :
    meridPartialX0 (meridPartialRho f) x₀ ρ = meridPartialRho (meridPartialX0 f) x₀ ρ ∧
    DifferentiableAt ℝ (Function.uncurry (meridPartialX0 f)) (x₀, ρ) ∧
    DifferentiableAt ℝ (Function.uncurry (meridPartialRho f)) (x₀, ρ) := by
  obtain ⟨f', hdf', hsymm, hex, her⟩ := meridPartial_c2_data hf
  have ht : Tendsto (fun t : ℝ ↦ (t, ρ)) (𝓝 x₀) (𝓝 (x₀, ρ)) :=
    continuousAt_id.prodMk continuousAt_const
  have hr : Tendsto (fun r : ℝ ↦ (x₀, r)) (𝓝 ρ) (𝓝 (x₀, ρ)) :=
    continuousAt_const.prodMk continuousAt_id
  have hdx : DifferentiableAt ℝ (Function.uncurry (meridPartialX0 f)) (x₀, ρ) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).differentiableAt.comp (x₀, ρ)
      hdf').congr_of_eventuallyEq hex
  have hdr : DifferentiableAt ℝ (Function.uncurry (meridPartialRho f)) (x₀, ρ) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).differentiableAt.comp (x₀, ρ)
      hdf').congr_of_eventuallyEq her
  have h1 : HasDerivAt (fun t ↦ f' (t, ρ) (0, 1)) (fderiv ℝ f' (x₀, ρ) (1, 0) (0, 1)) x₀ :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt x₀
      (hdf'.hasFDerivAt.comp_hasDerivAt x₀
        ((hasDerivAt_id' x₀).prodMk (hasDerivAt_const x₀ ρ)))
  have h2 : HasDerivAt (fun r ↦ f' (x₀, r) (1, 0)) (fderiv ℝ f' (x₀, ρ) (0, 1) (1, 0)) ρ :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt ρ
      (hdf'.hasFDerivAt.comp_hasDerivAt ρ
        ((hasDerivAt_const ρ x₀).prodMk (hasDerivAt_id' ρ)))
  have hev_t : (fun t ↦ meridPartialRho f t ρ) =ᶠ[𝓝 x₀] fun t ↦ f' (t, ρ) (0, 1) :=
    ht.eventually her
  have hev_r : (fun r ↦ meridPartialX0 f x₀ r) =ᶠ[𝓝 ρ] fun r ↦ f' (x₀, r) (1, 0) :=
    hr.eventually hex
  refine ⟨?_, hdx, hdr⟩
  rw [meridPartialX0_def, meridPartialRho_def, hev_t.deriv_eq, hev_r.deriv_eq,
    h1.deriv, h2.deriv, hsymm]

/-- Any $C^2$ solution $(g, \hat{g})$ of `\label{Stokes-Beltrami-1}` near $(x_0, \rho)$ is 2D
harmonic: both `IsMeridHarmonicAt g x₀ ρ` and `IsMeridHarmonicAt gHat x₀ ρ` hold. -/
theorem isMeridHarmonicAt_of_isStokesBeltramiAt {g gHat : ℝ → ℝ → ℝ} {x₀ ρ : ℝ}
    (hg : ContDiffAt ℝ 2 (Function.uncurry g) (x₀, ρ))
    (hgHat : ContDiffAt ℝ 2 (Function.uncurry gHat) (x₀, ρ))
    (hsb : ∀ᶠ p : ℝ × ℝ in 𝓝 (x₀, ρ), IsStokesBeltramiAt g gHat p.1 p.2) :
    IsMeridHarmonicAt g x₀ ρ ∧ IsMeridHarmonicAt gHat x₀ ρ := by
  have ht : Tendsto (fun t : ℝ ↦ (t, ρ)) (𝓝 x₀) (𝓝 (x₀, ρ)) :=
    continuousAt_id.prodMk continuousAt_const
  have hr : Tendsto (fun r : ℝ ↦ (x₀, r)) (𝓝 ρ) (𝓝 (x₀, ρ)) :=
    continuousAt_const.prodMk continuousAt_id
  have h1 : (fun t ↦ meridPartialX0 g t ρ) =ᶠ[𝓝 x₀] fun t ↦ meridPartialRho gHat t ρ := by
    filter_upwards [ht.eventually hsb] with t h using h.1
  have h2 : (fun r ↦ meridPartialRho g x₀ r) =ᶠ[𝓝 ρ] fun r ↦ -meridPartialX0 gHat x₀ r := by
    filter_upwards [hr.eventually hsb] with r h using h.2
  have h3 : (fun t ↦ meridPartialX0 gHat t ρ) =ᶠ[𝓝 x₀] fun t ↦ -meridPartialRho g t ρ := by
    filter_upwards [ht.eventually hsb] with t h using by linarith [h.2]
  have h4 : (fun r ↦ meridPartialRho gHat x₀ r) =ᶠ[𝓝 ρ] fun r ↦ meridPartialX0 g x₀ r := by
    filter_upwards [hr.eventually hsb] with r h using h.1.symm
  obtain ⟨hc1, _, _⟩ := meridPartial2_comm hg
  obtain ⟨hc2, _, _⟩ := meridPartial2_comm hgHat
  refine ⟨?_, ?_⟩
  · rw [IsMeridHarmonicAt, meridPartialX0_def, meridPartialRho_def, h1.deriv_eq, h2.deriv_eq,
      show (fun r ↦ -meridPartialX0 gHat x₀ r) = -(fun r ↦ meridPartialX0 gHat x₀ r) from rfl,
      deriv.neg, ← meridPartialX0_def, ← meridPartialRho_def, hc2]; ring
  · rw [IsMeridHarmonicAt, meridPartialX0_def, meridPartialRho_def, h3.deriv_eq, h4.deriv_eq,
      show (fun t ↦ -meridPartialRho g t ρ) = -(fun t ↦ meridPartialRho g t ρ) from rfl,
      deriv.neg, ← meridPartialX0_def, ← meridPartialRho_def, hc1]; ring

/-- Potential meridional vector field $\vec V(x) = (V_0(x_0, \rho), \frac{x_1}{\rho} V_\rho,
\frac{x_2}{\rho} V_\rho, \frac{x_3}{\rho} V_\rho)$ in $\mathbb{R}^4$. -/
noncomputable def fueterMeridField (V₀ Vρ : ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![V₀ (x 0) (cylRho x), (x 1 / cylRho x) * Vρ (x 0) (cylRho x),
    (x 2 / cylRho x) * Vρ (x 0) (cylRho x), (x 3 / cylRho x) * Vρ (x 0) (cylRho x)]

/-- Definitional unfolding of `fueterMeridField`. -/
theorem fueterMeridField_def (V₀ Vρ : ℝ → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    fueterMeridField V₀ Vρ x =
      WithLp.toLp 2 ![V₀ (x 0) (cylRho x), (x 1 / cylRho x) * Vρ (x 0) (cylRho x),
        (x 2 / cylRho x) * Vρ (x 0) (cylRho x), (x 3 / cylRho x) * Vρ (x 0) (cylRho x)] := rfl

@[simp] theorem fueterMeridField_zero (V₀ Vρ : ℝ → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    fueterMeridField V₀ Vρ x 0 = V₀ (x 0) (cylRho x) := rfl

@[simp] theorem fueterMeridField_one (V₀ Vρ : ℝ → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    fueterMeridField V₀ Vρ x 1 = (x 1 / cylRho x) * Vρ (x 0) (cylRho x) := rfl

@[simp] theorem fueterMeridField_two (V₀ Vρ : ℝ → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    fueterMeridField V₀ Vρ x 2 = (x 2 / cylRho x) * Vρ (x 0) (cylRho x) := rfl

@[simp] theorem fueterMeridField_three (V₀ Vρ : ℝ → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    fueterMeridField V₀ Vρ x 3 = (x 3 / cylRho x) * Vρ (x 0) (cylRho x) := rfl

private lemma hasFDerivAt_merid_comp {f : ℝ → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hx : 0 < cylRho x) (hf : DifferentiableAt ℝ (Function.uncurry f) (x 0, cylRho x)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ f (y 0) (cylRho y))
      (meridPartialX0 f (x 0) (cylRho x) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        meridPartialRho f (x 0) (cylRho x) •
          ((x 1 / cylRho x) • EuclideanSpace.proj (𝕜 := ℝ) 1 +
            (x 2 / cylRho x) • EuclideanSpace.proj (𝕜 := ℝ) 2 +
            (x 3 / cylRho x) • EuclideanSpace.proj (𝕜 := ℝ) 3)) x := by
  let P (i : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
  let Lρ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    (x 1 / cylRho x) • P 1 + (x 2 / cylRho x) • P 2 + (x 3 / cylRho x) • P 3
  have hu : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ (y 0, cylRho y))
      ((P 0).prod Lρ) x := (hasFDerivAt_coord 0 x).prodMk (hasFDerivAt_cylRho hx)
  have hcomp := hf.hasFDerivAt.comp x hu
  set Df := fderiv ℝ (Function.uncurry f) (x 0, cylRho x)
  have hmx : Df (1, 0) = meridPartialX0 f (x 0) (cylRho x) := by
    have hd := hf.hasFDerivAt.comp_hasDerivAt (x 0)
      ((hasDerivAt_id' (x 0)).prodMk (hasDerivAt_const (x 0) (cylRho x)))
    exact hd.deriv.symm
  have hmr : Df (0, 1) = meridPartialRho f (x 0) (cylRho x) := by
    have hd := hf.hasFDerivAt.comp_hasDerivAt (cylRho x)
      ((hasDerivAt_const (cylRho x) (x 0)).prodMk (hasDerivAt_id' (cylRho x)))
    exact hd.deriv.symm
  have hclm : Df.comp ((P 0).prod Lρ) =
      meridPartialX0 f (x 0) (cylRho x) • P 0 + meridPartialRho f (x 0) (cylRho x) • Lρ := by
    ext v
    have hv : ((P 0 v, Lρ v) : ℝ × ℝ) = P 0 v • (1, 0) + Lρ v • (0, 1) := by ext <;> simp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, add_apply,
      smul_apply, smul_eq_mul]
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, hmx, hmr, smul_eq_mul, smul_eq_mul, mul_comm (P 0 v),
      mul_comm (Lρ v)]
  exact hclm ▸ hcomp

/-- Gradient of a cylindrical scalar potential $h(x) = g(x_0, \rho(x))$ equals the meridional
field with components $(\partial_{x_0} g, \partial_\rho g)$ wherever $\rho(x) > 0$. -/
theorem gradient_merid_eq_fueterMeridField {g : ℝ → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hx : 0 < cylRho x) (hg : DifferentiableAt ℝ (Function.uncurry g) (x 0, cylRho x)) :
    gradient (fun y ↦ g (y 0) (cylRho y)) x =
      fueterMeridField (meridPartialX0 g) (meridPartialRho g) x := by
  have hd := hasFDerivAt_merid_comp hx hg
  ext i
  rw [← partialDeriv_eq_gradient _ x i, partialDeriv_of_hasFDerivAt hd i]
  fin_cases i <;>
    (simp only [add_apply, smul_apply, smul_eq_mul, EuclideanSpace.coe_proj,
      PiLp.single_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, fueterMeridField_zero, fueterMeridField_one, fueterMeridField_two,
      fueterMeridField_three]; ring)

private lemma partialDeriv_fueterMeridField_zero {V₀ Vρ : ℝ → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x)
    (hV₀ : DifferentiableAt ℝ (Function.uncurry V₀) (x 0, cylRho x)) (m : Fin 4) :
    partialDeriv (fun y ↦ fueterMeridField V₀ Vρ y 0) m x =
      if m = 0 then meridPartialX0 V₀ (x 0) (cylRho x)
      else (x m / cylRho x) * meridPartialRho V₀ (x 0) (cylRho x) := by
  have hfun : (fun y ↦ fueterMeridField V₀ Vρ y 0) = fun y ↦ V₀ (y 0) (cylRho y) := rfl
  rw [hfun, partialDeriv_of_hasFDerivAt (hasFDerivAt_merid_comp hx hV₀) m]
  fin_cases m <;>
    (simp only [add_apply, smul_apply, smul_eq_mul, EuclideanSpace.coe_proj,
      PiLp.single_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
      ↓reduceIte]; ring)

private lemma partialDeriv_fueterMeridField_pos {V₀ Vρ : ℝ → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x)
    (hVρ : DifferentiableAt ℝ (Function.uncurry Vρ) (x 0, cylRho x))
    {l : Fin 4} (hl : l ≠ 0) (m : Fin 4) :
    partialDeriv (fun y ↦ fueterMeridField V₀ Vρ y l) m x =
      if m = 0 then (x l / cylRho x) * meridPartialX0 Vρ (x 0) (cylRho x)
      else if l = m then
        meridPartialRho Vρ (x 0) (cylRho x) * (x l ^ 2 / cylRho x ^ 2) +
          (Vρ (x 0) (cylRho x) / cylRho x) * ((cylRho x ^ 2 - x l ^ 2) / cylRho x ^ 2)
      else
        (meridPartialRho Vρ (x 0) (cylRho x) - Vρ (x 0) (cylRho x) / cylRho x) *
          (x l * x m / cylRho x ^ 2) := by
  have hfun : ∀ y, fueterMeridField V₀ Vρ y l =
      (y l * (cylRho y)⁻¹) * Vρ (y 0) (cylRho y) := fun y ↦ by
    fin_cases l <;> [exact absurd rfl hl; simp [div_eq_mul_inv]; simp [div_eq_mul_inv];
      simp [div_eq_mul_inv]]
  have hinv := (hasDerivAt_inv hx.ne').comp_hasFDerivAt x (hasFDerivAt_cylRho hx)
  have hprod := (((hasFDerivAt_coord l x).mul hinv).mul
    (hasFDerivAt_merid_comp hx hVρ)).congr_of_eventuallyEq (Eventually.of_forall hfun)
  rw [partialDeriv_of_hasFDerivAt hprod m]
  fin_cases l <;> fin_cases m
  · exact absurd rfl hl
  · exact absurd rfl hl
  · exact absurd rfl hl
  · exact absurd rfl hl
  all_goals
    simp only [add_apply, smul_apply, smul_eq_mul, EuclideanSpace.coe_proj,
      PiLp.single_apply, Function.comp_apply, Pi.mul_apply, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    field_simp [hx.ne']; ring

/-- Equivalence between the $\alpha = 2$ axial static potential field system
`\label{2-axial-isotropic-system-4}` (`IsAlphaAxialFieldAt 2`) for a $C^1$ meridional field and the
2D meridian system `\label{Bryukhov-merid-vec}`. -/
theorem isAlphaAxialFieldAt_two_fueterMeridField_iff {V₀ Vρ : ℝ → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x)
    (hV₀ : DifferentiableAt ℝ (Function.uncurry V₀) (x 0, cylRho x))
    (hVρ : DifferentiableAt ℝ (Function.uncurry Vρ) (x 0, cylRho x)) :
    IsAlphaAxialFieldAt 2 (fueterMeridField V₀ Vρ) x ↔
      IsMeridVecSystemAt V₀ Vρ (x 0) (cylRho x) := by
  have hsq : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = cylRho x ^ 2 := (cylRho_sq x).symm
  have hdiv : divergence (fueterMeridField V₀ Vρ) x =
      meridPartialX0 V₀ (x 0) (cylRho x) + meridPartialRho Vρ (x 0) (cylRho x) +
        2 * Vρ (x 0) (cylRho x) / cylRho x := by
    rw [divergence_def, Fin.sum_univ_four,
      partialDeriv_fueterMeridField_zero hx hV₀ 0,
      partialDeriv_fueterMeridField_pos hx hVρ (by decide) 1,
      partialDeriv_fueterMeridField_pos hx hVρ (by decide) 2,
      partialDeriv_fueterMeridField_pos hx hVρ (by decide) 3]
    simp only [↓reduceIte, Fin.reduceEq]
    field_simp [hx.ne']
    rw [show cylRho x ^ 3 = cylRho x * cylRho x ^ 2 by ring, cylRho_sq x]
    ring
  have hdot : x 1 * fueterMeridField V₀ Vρ x 1 + x 2 * fueterMeridField V₀ Vρ x 2 +
      x 3 * fueterMeridField V₀ Vρ x 3 = cylRho x * Vρ (x 0) (cylRho x) := by
    rw [fueterMeridField_one, fueterMeridField_two, fueterMeridField_three]
    field_simp [hx.ne']
    rw [← hsq]; ring
  have hax : (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * divergence (fueterMeridField V₀ Vρ) x -
      2 * (x 1 * fueterMeridField V₀ Vρ x 1 + x 2 * fueterMeridField V₀ Vρ x 2 +
        x 3 * fueterMeridField V₀ Vρ x 3) =
      cylRho x ^ 2 * (meridPartialX0 V₀ (x 0) (cylRho x) +
        meridPartialRho Vρ (x 0) (cylRho x)) := by
    rw [hsq, hdiv, hdot]; field_simp [hx.ne']; ring
  constructor
  · rintro ⟨heq, hcurl⟩
    rw [hax, mul_eq_zero, or_iff_right (pow_ne_zero 2 hx.ne')] at heq
    have hne0 : x 1 ≠ 0 ∨ x 2 ≠ 0 ∨ x 3 ≠ 0 := by
      by_contra h0
      push Not at h0
      have hsq0 : cylRho x ^ 2 = 0 := by rw [cylRho_sq, h0.1, h0.2.1, h0.2.2]; ring
      exact hx.ne' (sq_eq_zero_iff.mp hsq0)
    have h0m : ∀ m : Fin 4, m ≠ 0 →
        (x m / cylRho x) * meridPartialRho V₀ (x 0) (cylRho x) =
          (x m / cylRho x) * meridPartialX0 Vρ (x 0) (cylRho x) := fun m hm ↦ by
      have hc := hcurl 0 m
      rw [partialDeriv_fueterMeridField_zero hx hV₀ m,
        partialDeriv_fueterMeridField_pos hx hVρ hm 0] at hc
      simpa [hm] using hc
    refine ⟨heq, ?_⟩
    rcases hne0 with hx1 | hx2 | hx3
    · exact mul_left_cancel₀ (div_ne_zero hx1 hx.ne') (h0m 1 (by decide))
    · exact mul_left_cancel₀ (div_ne_zero hx2 hx.ne') (h0m 2 (by decide))
    · exact mul_left_cancel₀ (div_ne_zero hx3 hx.ne') (h0m 3 (by decide))
  · rintro ⟨heq, hmixed⟩
    refine ⟨?_, fun l m ↦ ?_⟩
    · change (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * divergence (fueterMeridField V₀ Vρ) x -
          2 * (x 1 * fueterMeridField V₀ Vρ x 1 + x 2 * fueterMeridField V₀ Vρ x 2 +
            x 3 * fueterMeridField V₀ Vρ x 3) = 0
      rw [hax, heq, mul_zero]
    · by_cases hl : l = 0 <;> by_cases hm : m = 0
      · subst hl; subst hm; rfl
      · subst hl
        rw [partialDeriv_fueterMeridField_zero hx hV₀ m,
          partialDeriv_fueterMeridField_pos hx hVρ hm 0]; simp [hm, hmixed]
      · subst hm
        rw [partialDeriv_fueterMeridField_pos hx hVρ hl 0,
          partialDeriv_fueterMeridField_zero hx hV₀ l]; simp [hl, hmixed]
      · rw [partialDeriv_fueterMeridField_pos hx hVρ hl m,
          partialDeriv_fueterMeridField_pos hx hVρ hm l]
        by_cases hlm : l = m
        · subst hlm; simp [hl]
        · simp [hl, hm, hlm, Ne.symm hlm, mul_comm (x l) (x m)]

/-- $(g, \hat{g})$ defines a radially holomorphic potential in $\mathbb{R}^4$ on a simply connected
open domain $\Lambda \subseteq \{\rho > 0\}$ if $g, \hat{g}$ are $C^2$ on $\Lambda$ and
$G = g + I \hat{g}$ is a radially holomorphic primitive of a radially holomorphic function $F$ on
$\Lambda$. -/
def IsRadiallyHolomorphicPotentialOn (g gHat : ℝ → ℝ → ℝ) (Λ : Set ℍ) : Prop :=
  IsOpen Λ ∧ IsSimplyConnected Λ ∧
    (∀ x ∈ Λ, 0 < quatRho x ∧
      ContDiffAt ℝ 2 (Function.uncurry g) (x.re, quatRho x) ∧
      ContDiffAt ℝ 2 (Function.uncurry gHat) (x.re, quatRho x)) ∧
    ∃ F : ℍ → ℍ, IsRadiallyHolomorphicPrimitiveOn (fueterLift g gHat) F Λ

/-- Every radially holomorphic potential $(g, \hat{g})$ on $\Lambda$ satisfies the Stokes–Beltrami
system `\label{Stokes-Beltrami-1}`, 2D harmonicity of $g$ and $\hat{g}$, the meridian vector
system `\label{Bryukhov-merid-vec}` for $V_0 = \partial_{x_0} g, V_\rho = \partial_\rho g$, and the
$\alpha = 2$ axial static potential field system `\label{2-axial-isotropic-system-4}`. -/
theorem isRadiallyHolomorphicPotentialOn_properties {g gHat : ℝ → ℝ → ℝ} {Λ : Set ℍ}
    (hpot : IsRadiallyHolomorphicPotentialOn g gHat Λ) {x : ℍ} (hxΛ : x ∈ Λ) :
    IsStokesBeltramiAt g gHat x.re (quatRho x) ∧
    IsMeridHarmonicAt g x.re (quatRho x) ∧
    IsMeridHarmonicAt gHat x.re (quatRho x) ∧
    IsMeridVecSystemAt (meridPartialX0 g) (meridPartialRho g) x.re (quatRho x) ∧
    IsAlphaAxialFieldAt 2 (fueterMeridField (meridPartialX0 g) (meridPartialRho g))
      (Quaternion.linearIsometryEquivTuple x) := by
  obtain ⟨hopen, _, hreg, F, hG_hol, _, _⟩ := hpot
  obtain ⟨hx, hg2, hgHat2⟩ := hreg x hxΛ
  set I : ℍ := quatUnitIm x
  have hI : I ∈ Quaternion.imaginaryUnitSphere := quatUnitIm_mem_imaginaryUnitSphere hx
  let φ : ℝ × ℝ → ℍ := fun p ↦ Quaternion.sliceEmbed I ⟨p.1, p.2⟩
  have hφ_cont : Continuous φ := by
    have hcmplx : Continuous (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) := by
      have heq : (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) =
          fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
        funext p; apply Complex.ext <;> simp
      rw [heq]
      exact (Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
    exact (Quaternion.continuous_sliceEmbed I).comp hcmplx
  have hφ_at : φ (x.re, quatRho x) = x := (eq_sliceEmbed_quatUnitIm hx).symm
  have h_nhds₁ : ∀ᶠ p : ℝ × ℝ in 𝓝 (x.re, quatRho x), φ p ∈ Λ :=
    hφ_cont.continuousAt.eventually (by rw [hφ_at]; exact hopen.mem_nhds hxΛ)
  have h_nhds₂ : ∀ᶠ p : ℝ × ℝ in 𝓝 (x.re, quatRho x), 0 < p.2 :=
    continuousAt_snd.eventually ((isOpen_lt continuous_const continuous_id).mem_nhds hx)
  have hsb_nhds : ∀ᶠ p : ℝ × ℝ in 𝓝 (x.re, quatRho x), IsStokesBeltramiAt g gHat p.1 p.2 := by
    filter_upwards [h_nhds₁.and h_nhds₂] with p ⟨hpΛ, hpρ⟩
    obtain ⟨_, hpg2, hpgHat2⟩ := hreg (φ p) hpΛ
    have hpre : (φ p).re = p.1 := Quaternion.re_sliceEmbed hI _
    have hpρ' : quatRho (φ p) = p.2 := by
      rw [quatRho_def, Quaternion.im_sliceEmbed hI, norm_smul, Real.norm_of_nonneg hpρ.le,
        hI.2, mul_one]
    rw [hpre, hpρ'] at hpg2 hpgHat2
    have hpg1 := (hpg2.differentiableAt (by norm_num)).hasFDerivAt
    have hpgHat1 := (hpgHat2.differentiableAt (by norm_num)).hasFDerivAt
    have hdx_p := (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
    have hdr_p := (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
    have hgx : DifferentiableAt ℝ (fun t ↦ g t p.2) p.1 :=
      show DifferentiableAt ℝ (Function.uncurry g ∘ fun t ↦ (t, p.2)) p.1 from
        (hpg1.comp_hasDerivAt p.1 hdx_p).differentiableAt
    have hgHatx : DifferentiableAt ℝ (fun t ↦ gHat t p.2) p.1 :=
      show DifferentiableAt ℝ (Function.uncurry gHat ∘ fun t ↦ (t, p.2)) p.1 from
        (hpgHat1.comp_hasDerivAt p.1 hdx_p).differentiableAt
    have hgr : DifferentiableAt ℝ (fun r ↦ g p.1 r) p.2 :=
      show DifferentiableAt ℝ (Function.uncurry g ∘ fun r ↦ (p.1, r)) p.2 from
        (hpg1.comp_hasDerivAt p.2 hdr_p).differentiableAt
    have hgHatr : DifferentiableAt ℝ (fun r ↦ gHat p.1 r) p.2 :=
      show DifferentiableAt ℝ (Function.uncurry gHat ∘ fun r ↦ (p.1, r)) p.2 from
        (hpgHat1.comp_hasDerivAt p.2 hdr_p).differentiableAt
    rw [← hpre, ← hpρ'] at hgx hgHatx hgr hgHatr
    have hiff := radialCauchyRiemann_fueterLift_eq_zero_iff (by rw [hpρ']; exact hpρ)
      hgx hgHatx hgr hgHatr
    rw [hpre, hpρ'] at hiff
    exact hiff.mp (hG_hol (φ p) hpΛ).2.2.2
  have hsb := hsb_nhds.self_of_nhds
  obtain ⟨hhg, hhgHat⟩ := isMeridHarmonicAt_of_isStokesBeltramiAt hg2 hgHat2 hsb_nhds
  obtain ⟨hcomm, hdiff_mx, hdiff_mr⟩ := meridPartial2_comm hg2
  have hmerid : IsMeridVecSystemAt (meridPartialX0 g) (meridPartialRho g) x.re (quatRho x) :=
    ⟨hhg, hcomm.symm⟩
  have h_cyl : cylRho (Quaternion.linearIsometryEquivTuple x) = quatRho x := by
    rw [cylRho_def, quatRho_eq_sqrt]; rfl
  have hx_cyl : 0 < cylRho (Quaternion.linearIsometryEquivTuple x) := by rw [h_cyl]; exact hx
  have hx0_eq : (Quaternion.linearIsometryEquivTuple x) 0 = x.re := rfl
  have hmerid_tup : IsMeridVecSystemAt (meridPartialX0 g) (meridPartialRho g)
      (Quaternion.linearIsometryEquivTuple x 0)
      (cylRho (Quaternion.linearIsometryEquivTuple x)) := by
    rw [hx0_eq, h_cyl]; exact hmerid
  rw [← hx0_eq, ← h_cyl] at hdiff_mx hdiff_mr
  exact ⟨hsb, hhg, hhgHat, hmerid,
    (isAlphaAxialFieldAt_two_fueterMeridField_iff hx_cyl hdiff_mx hdiff_mr).mpr hmerid_tup⟩

/-- Explicit $\alpha = 2$ meridional Jacobian matrix `\label{Jacobian-merid-4-Fueter}`. -/
noncomputable def fueterMeridJacobian (Vρ : ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 4) (Fin 4) ℝ :=
  let ρ := cylRho x
  let dV₀ := meridPartialX0 Vρ (x 0) ρ
  let dVρ := meridPartialRho Vρ (x 0) ρ
  let q := Vρ (x 0) ρ / ρ
  Matrix.of fun l m ↦
    if l = 0 then (if m = 0 then -dVρ else dV₀ * (x m / ρ))
    else if m = 0 then dV₀ * (x l / ρ)
    else if l = m then dVρ * (x l ^ 2 / ρ ^ 2) + q * ((ρ ^ 2 - x l ^ 2) / ρ ^ 2)
    else (dVρ - q) * (x l * x m / ρ ^ 2)

/-- For a $C^1$ meridional vector field satisfying `\label{Bryukhov-merid-vec}`, its Jacobian
matrix equals `\label{Jacobian-merid-4-Fueter}`. -/
theorem jacobianMatrix_fueterMeridField_eq {V₀ Vρ : ℝ → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x)
    (hV₀ : DifferentiableAt ℝ (Function.uncurry V₀) (x 0, cylRho x))
    (hVρ : DifferentiableAt ℝ (Function.uncurry Vρ) (x 0, cylRho x))
    (hsys : IsMeridVecSystemAt V₀ Vρ (x 0) (cylRho x)) :
    jacobianMatrix (fueterMeridField V₀ Vρ) x = fueterMeridJacobian Vρ x := by
  ext l m
  rw [jacobianMatrix_def, Matrix.of_apply, fueterMeridJacobian, Matrix.of_apply]
  by_cases hl : l = 0
  · subst hl
    rw [partialDeriv_fueterMeridField_zero hx hV₀ m]
    by_cases hm : m = 0
    · subst hm; simp only [↓reduceIte]; linarith [hsys.1]
    · simp [hm, hsys.2, mul_comm]
  · rw [partialDeriv_fueterMeridField_pos hx hVρ hl m]
    by_cases hm : m = 0
    · subst hm; simp [hl, mul_comm]
    · by_cases hlm : l = m <;> simp [hl, hm, hlm]

private lemma fueterMeridJacobian_charpoly_aux (x : EuclideanSpace ℝ (Fin 4))
    (hx : 0 < cylRho x) (q b c : ℝ) :
    let M : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of fun l m ↦
        if l = 0 then (if m = 0 then -c else b * (x m / cylRho x))
        else if m = 0 then b * (x l / cylRho x)
        else if l = m then
          c * (x l ^ 2 / cylRho x ^ 2) + q * ((cylRho x ^ 2 - x l ^ 2) / cylRho x ^ 2)
        else (c - q) * (x l * x m / cylRho x ^ 2)
    M.IsSymm ∧
      principalInvariant1 M = 2 * q ∧
      principalInvariant2 M = -(b ^ 2 + c ^ 2) + q ^ 2 ∧
      principalInvariant3 M = -2 * q * (b ^ 2 + c ^ 2) ∧
      principalInvariant4 M = -q ^ 2 * (b ^ 2 + c ^ 2) ∧
      M.charpoly = (Polynomial.X - Polynomial.C q) ^ 2 *
        (Polynomial.X - Polynomial.C (Real.sqrt (c ^ 2 + b ^ 2))) *
        (Polynomial.X - Polynomial.C (-Real.sqrt (c ^ 2 + b ^ 2))) := by
  intro M
  have hsymm : M.IsSymm := by
    ext l m
    simp only [Matrix.transpose_apply, M, Matrix.of_apply]
    by_cases hl : l = 0 <;> by_cases hm : m = 0 <;> by_cases hlm : l = m <;>
      simp [hl, hm, hlm, eq_comm, mul_comm]
  have hr : cylRho x ≠ 0 := hx.ne'
  have h2 : cylRho x ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := cylRho_sq x
  have h4 : cylRho x ^ 4 = (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ^ 2 := by
    rw [show cylRho x ^ 4 = (cylRho x ^ 2) ^ 2 by ring, h2]
  have h6 : cylRho x ^ 6 = (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ^ 3 := by
    rw [show cylRho x ^ 6 = (cylRho x ^ 2) ^ 3 by ring, h2]
  have hI1 : principalInvariant1 M = 2 * q := by
    rw [principalInvariant1_def]
    simp only [M, Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    field_simp [hr]; simp only [h2]; ring
  have hI2 : principalInvariant2 M = -(b ^ 2 + c ^ 2) + q ^ 2 := by
    rw [principalInvariant2_def]
    simp only [M, Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    field_simp [hr]; simp only [h4, h2]; ring
  have hI3 : principalInvariant3 M = -2 * q * (b ^ 2 + c ^ 2) := by
    rw [principalInvariant3_def]
    simp only [M, Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    field_simp [hr]; simp only [h6, h2]; ring
  have hI4 : principalInvariant4 M = -q ^ 2 * (b ^ 2 + c ^ 2) := by
    rw [principalInvariant4_def]
    simp only [M, Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    field_simp [hr]; simp only [h6, h2]; ring
  refine ⟨hsymm, hI1, hI2, hI3, hI4, ?_⟩
  rw [charpoly_eq_principalInvariants hsymm, hI1, hI2, hI3, hI4]
  apply Polynomial.funext; intro t
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  linear_combination ((t - q) ^ 2) * (Real.sq_sqrt (by positivity : 0 ≤ c ^ 2 + b ^ 2))

/-- Principal invariants of `\label{Jacobian-merid-4-Fueter}`:
$I = 2 V_\rho / \rho$, $II = -((\partial_{x_0} V_\rho)^2 + (\partial_\rho V_\rho)^2) +
(V_\rho / \rho)^2$, $III = -2 (V_\rho / \rho)((\partial_{x_0} V_\rho)^2 +
(\partial_\rho V_\rho)^2)$, and $IV = -(V_\rho / \rho)^2((\partial_{x_0} V_\rho)^2 +
(\partial_\rho V_\rho)^2)$. -/
theorem principalInvariants_fueterMeridField {V₀ Vρ : ℝ → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x)
    (hV₀ : DifferentiableAt ℝ (Function.uncurry V₀) (x 0, cylRho x))
    (hVρ : DifferentiableAt ℝ (Function.uncurry Vρ) (x 0, cylRho x))
    (hsys : IsMeridVecSystemAt V₀ Vρ (x 0) (cylRho x)) :
    let J := jacobianMatrix (fueterMeridField V₀ Vρ) x
    principalInvariant1 J = 2 * (Vρ (x 0) (cylRho x) / cylRho x) ∧
    principalInvariant2 J =
      -(meridPartialX0 Vρ (x 0) (cylRho x) ^ 2 + meridPartialRho Vρ (x 0) (cylRho x) ^ 2) +
        (Vρ (x 0) (cylRho x) / cylRho x) ^ 2 ∧
    principalInvariant3 J =
      -2 * (Vρ (x 0) (cylRho x) / cylRho x) *
        (meridPartialX0 Vρ (x 0) (cylRho x) ^ 2 + meridPartialRho Vρ (x 0) (cylRho x) ^ 2) ∧
    principalInvariant4 J =
      -(Vρ (x 0) (cylRho x) / cylRho x) ^ 2 *
        (meridPartialX0 Vρ (x 0) (cylRho x) ^ 2 + meridPartialRho Vρ (x 0) (cylRho x) ^ 2) := by
  intro J
  obtain ⟨_, h1, h2, h3, h4, _⟩ :=
    fueterMeridJacobian_charpoly_aux x hx (Vρ (x 0) (cylRho x) / cylRho x)
      (meridPartialX0 Vρ (x 0) (cylRho x)) (meridPartialRho Vρ (x 0) (cylRho x))
  rw [show J = fueterMeridJacobian Vρ x from jacobianMatrix_fueterMeridField_eq hx hV₀ hVρ hsys]
  exact ⟨h1, h2, h3, h4⟩

/-- Characteristic polynomial and norm of the radial derivative for the $\alpha = 2$ meridional
Jacobian matrix `\label{Jacobian-merid-4-Fueter}` (`\label{lambda-merid-1}`):
$|F'| = \sqrt{(\partial_\rho V_\rho)^2 + (\partial_{x_0} V_\rho)^2}$ and
$P(\lambda) = (\lambda - V_\rho / \rho)^2 (\lambda - |F'|)(\lambda + |F'|)$. -/
theorem charpoly_fueterMeridField {V₀ Vρ : ℝ → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x)
    (hV₀ : DifferentiableAt ℝ (Function.uncurry V₀) (x 0, cylRho x))
    (hVρ : DifferentiableAt ℝ (Function.uncurry Vρ) (x 0, cylRho x))
    (hsys : IsMeridVecSystemAt V₀ Vρ (x 0) (cylRho x)) :
    let F : ℍ → ℍ := fueterLift V₀ (fun x₀ ρ ↦ -Vρ x₀ ρ)
    let q : ℍ := Quaternion.linearIsometryEquivTuple.symm x
    ‖radialDeriv F q‖ =
      Real.sqrt (meridPartialRho Vρ (x 0) (cylRho x) ^ 2 +
        meridPartialX0 Vρ (x 0) (cylRho x) ^ 2) ∧
    (jacobianMatrix (fueterMeridField V₀ Vρ) x).charpoly =
      (Polynomial.X - Polynomial.C (Vρ (x 0) (cylRho x) / cylRho x)) ^ 2 *
        (Polynomial.X - Polynomial.C ‖radialDeriv F q‖) *
        (Polynomial.X - Polynomial.C (-‖radialDeriv F q‖)) := by
  intro F q
  let gHat : ℝ → ℝ → ℝ := fun x₀ ρ ↦ -Vρ x₀ ρ
  have hq_re : q.re = x 0 := rfl
  have hq_ρ : quatRho q = cylRho x := by rw [quatRho_eq_sqrt, cylRho_def]; rfl
  have hq_pos : 0 < quatRho q := by rw [hq_ρ]; exact hx
  have hI : quatUnitIm q ∈ Quaternion.imaginaryUnitSphere :=
    quatUnitIm_mem_imaginaryUnitSphere hq_pos
  have hdx_x :=
    ((hasDerivAt_id' (x 0)).prodMk (hasDerivAt_const (x 0) (cylRho x))).differentiableAt
  have hdr_x :=
    ((hasDerivAt_const (cylRho x) (x 0)).prodMk (hasDerivAt_id' (cylRho x))).differentiableAt
  have hgx : DifferentiableAt ℝ (fun t ↦ V₀ t (quatRho q)) q.re := by
    rw [hq_re, hq_ρ]; exact hV₀.comp (x 0) hdx_x
  have hgHatx : DifferentiableAt ℝ (fun t ↦ gHat t (quatRho q)) q.re := by
    dsimp only [gHat]; rw [hq_re, hq_ρ]; exact (hVρ.comp (x 0) hdx_x).neg
  have hgr : DifferentiableAt ℝ (fun r ↦ V₀ q.re r) (quatRho q) := by
    rw [hq_re, hq_ρ]; exact hV₀.comp (cylRho x) hdr_x
  have hgHatr : DifferentiableAt ℝ (fun r ↦ gHat q.re r) (quatRho q) := by
    dsimp only [gHat]; rw [hq_re, hq_ρ]; exact (hVρ.comp (cylRho x) hdr_x).neg
  have hsb : IsStokesBeltramiAt V₀ gHat q.re (quatRho q) := by
    rw [hq_re, hq_ρ]; refine ⟨?_, ?_⟩
    · rw [meridPartialRho_def, show (fun r ↦ gHat (x 0) r) = -(fun r ↦ Vρ (x 0) r) from rfl,
        deriv.neg, ← meridPartialRho_def]; linarith [hsys.1]
    · rw [meridPartialX0_def,
        show (fun t ↦ gHat t (cylRho x)) = -(fun t ↦ Vρ t (cylRho x)) from rfl,
        deriv.neg, neg_neg, ← meridPartialX0_def]; exact hsys.2
  have hF' : radialDeriv F q =
      Quaternion.sliceEmbed (quatUnitIm q)
        ⟨-meridPartialRho Vρ (x 0) (cylRho x), -meridPartialX0 Vρ (x 0) (cylRho x)⟩ := by
    obtain ⟨hd₀, _⟩ := hasDerivAt_fueterLift_slices hq_pos hgx hgHatx hgr hgHatr
    have hcr := (radialCauchyRiemann_fueterLift_eq_zero_iff hq_pos hgx hgHatx hgr hgHatr).mpr hsb
    change radialDeriv (fueterLift V₀ gHat) q = _
    rw [radialDeriv_eq_quatPartialX0 hcr, quatPartialX0_def, hd₀.deriv, Quaternion.sliceEmbed_def,
      hq_re, hq_ρ]
    have hx0 : meridPartialX0 V₀ (x 0) (cylRho x) = -meridPartialRho Vρ (x 0) (cylRho x) := by
      linarith [hsys.1]
    have hx1 : meridPartialX0 gHat (x 0) (cylRho x) = -meridPartialX0 Vρ (x 0) (cylRho x) := by
      rw [meridPartialX0_def,
        show (fun t ↦ gHat t (cylRho x)) = -(fun t ↦ Vρ t (cylRho x)) from rfl,
        deriv.neg, ← meridPartialX0_def]
    rw [hx0, hx1]
  have hnorm : ‖radialDeriv F q‖ =
      Real.sqrt (meridPartialRho Vρ (x 0) (cylRho x) ^ 2 +
        meridPartialX0 Vρ (x 0) (cylRho x) ^ 2) := by
    rw [hF', Quaternion.norm_sliceEmbed hI, Complex.norm_eq_sqrt_sq_add_sq]; congr 1; ring
  refine ⟨hnorm, ?_⟩
  rw [hnorm, jacobianMatrix_fueterMeridField_eq hx hV₀ hVρ hsys]
  exact (fueterMeridJacobian_charpoly_aux x hx (Vρ (x 0) (cylRho x) / cylRho x)
    (meridPartialX0 Vρ (x 0) (cylRho x)) (meridPartialRho Vρ (x 0) (cylRho x))).2.2.2.2.2

/-- Explicit root characterization of `\label{Jacobian-merid-4-Fueter}` (`\label{lambda-merid-1}`):
the eigenvalues are $\lambda_{0,1} = V_\rho / \rho$ and $\lambda_{2,3} = \pm |F'|$. -/
theorem eigenvalues_fueterMeridField_iff {V₀ Vρ : ℝ → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x)
    (hV₀ : DifferentiableAt ℝ (Function.uncurry V₀) (x 0, cylRho x))
    (hVρ : DifferentiableAt ℝ (Function.uncurry Vρ) (x 0, cylRho x))
    (hsys : IsMeridVecSystemAt V₀ Vρ (x 0) (cylRho x)) (t : ℝ) :
    let F : ℍ → ℍ := fueterLift V₀ (fun x₀ ρ ↦ -Vρ x₀ ρ)
    let q : ℍ := Quaternion.linearIsometryEquivTuple.symm x
    (jacobianMatrix (fueterMeridField V₀ Vρ) x).charpoly.IsRoot t ↔
      t = Vρ (x 0) (cylRho x) / cylRho x ∨ t = ‖radialDeriv F q‖ ∨ t = -‖radialDeriv F q‖ := by
  intro F q; rw [Polynomial.IsRoot, (charpoly_fueterMeridField hx hV₀ hVρ hsys).2]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero, or_assoc]; rfl

end Papers.arxiv_2111_01580
