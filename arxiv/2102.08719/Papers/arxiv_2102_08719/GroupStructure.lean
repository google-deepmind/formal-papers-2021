module

/- Source paper provenance: Formalization adapted from Fatemeh Esmaeelzadeh,
"The square integrable representations on generalized Weyl-Heisenberg groups", arXiv:2102.08719
(arXiv:2102.08719v1, https://arxiv.org/abs/2102.08719), dedicated to the public domain under
CC0 1.0 Universal (https://creativecommons.org/publicdomain/zero/1.0/). -/

public import PaperLib.MeasureTheory.Group.SemidirectProduct
public import PaperLib.Topology.Algebra.Group.PontryaginDuality
public import Mathlib.MeasureTheory.Group.Circle
public import TauCeti.RepresentationTheory.Compact.Haar

import PaperLib.Analysis.Fourier.PontryaginPlancherel

/-!
# Generalized Weyl–Heisenberg Group Structure and Haar Measure

This module formalizes Section 2 (*Preliminaries and notation*) of Fatemeh Esmaeelzadeh,
*The square integrable representations on generalized Weyl-Heisenberg groups*
(`arXiv:2102.08719v1`).

Given locally compact Hausdorff topological groups $H$ and $K$ and a jointly continuous twisting
homomorphism $\tau : H \to* \mathrm{MulAut}\ K$ (with $K$ abelian from Section 2.2 onward for
Pontryagin duality), we construct:
1. The semidirect product group $G_\tau = H \times_\tau K$ (`GTau H K τ`), its multiplication and
   inversion laws, the Haar modulus homomorphism $\delta_H(h) = \delta(\tau_h)^{-1}$ (`deltaH`),
   the change-of-variables identities for $\mu_K$, the product left Haar measure `gTauHaarMeasure`,
   and its modular character formulas `modularCharacter_gTau_eq` and
   `modularCharacter_inv_gTau_eq`.
2. The dual action $\hat{\tau} : H \to* \mathrm{MulAut}(\widehat{K})$ (`dualAction`) defined by
   $\hat{\tau}_h(\omega) = \omega \circ \tau_{h^{-1}}$, proof of joint continuity on
   $H \times \widehat{K}$ (`instContinuousActionDualAction`), the dual Haar scaling identity
   `mulEquivHaarChar_dualAction`, and the dual semidirect product
   $G_{\hat{\tau}} = H \times_{\hat{\tau}} \widehat{K}$ (`dualGTau`) with its Haar measure
   `dualGTauHaarMeasure`.
3. The twisting homomorphism $\theta : G_\tau \to* \mathrm{MulAut}(\widehat{K} \times \mathbb{T})$
   (`gwhTwist`) given by $\theta_{(h,k)}(\omega, z) = (\omega_h, \omega_h(k) z)$, proof of joint
   continuity (`instContinuousActionGwhTwist`), the generalized Weyl–Heisenberg group
   $\mathbb{H}(G_\tau) = G_\tau \times_\theta (\widehat{K} \times \mathbb{T})$ (`GWHGroup H K τ`),
   explicit multiplication and inversion formulas (`mkGWH_mul`, `mkGWH_inv`), the Haar scaling
   invariance of $\theta$ (`mulEquivHaarChar_gwhTwist`), and the unweighted product Haar measure
   decomposition on $\mathbb{H}(G_\tau)$ (`gwhHaarMeasure_eq_map_prod`).

## Main declarations

- `Papers.«arxiv-2102.08719».GTau`, `Papers.«arxiv-2102.08719».gTau_mul_left`,
  `Papers.«arxiv-2102.08719».gTau_mul_right`, `Papers.«arxiv-2102.08719».gTau_inv_left`,
  `Papers.«arxiv-2102.08719».gTau_inv_right`: semidirect product $G_\tau = H \times_\tau K$.
- `Papers.«arxiv-2102.08719».deltaH`, `Papers.«arxiv-2102.08719».measure_preimage_tau_eq`,
  `Papers.«arxiv-2102.08719».integral_comp_tau_eq`, `Papers.«arxiv-2102.08719».gTauHaarMeasure`,
  `Papers.«arxiv-2102.08719».modularCharacter_gTau_eq`,
  `Papers.«arxiv-2102.08719».modularCharacter_inv_gTau_eq`,
  `Papers.«arxiv-2102.08719».counterexample_modularCharacter_gTau_sec2`: Haar modulus $\delta_H$,
  Haar measure, modular character of $G_\tau$, and dyadic affine convention-comparison witness.
- `Papers.«arxiv-2102.08719».dualChar`, `Papers.«arxiv-2102.08719».dualAction`,
  `Papers.«arxiv-2102.08719».mulEquivHaarChar_dualAction`,
  `Papers.«arxiv-2102.08719».instContinuousActionDualAction`, `Papers.«arxiv-2102.08719».dualGTau`,
  `Papers.«arxiv-2102.08719».dualGTauHaarMeasure`: dual action $\hat{\tau}$ and semidirect product
  $G_{\hat{\tau}}$.
- `Papers.«arxiv-2102.08719».gwhTwistAut`, `Papers.«arxiv-2102.08719».gwhTwist`,
  `Papers.«arxiv-2102.08719».instContinuousActionGwhTwist`, `Papers.«arxiv-2102.08719».GWHGroup`,
  `Papers.«arxiv-2102.08719».mkGWH`, `Papers.«arxiv-2102.08719».mkGWH_mul`,
  `Papers.«arxiv-2102.08719».mkGWH_inv`, `Papers.«arxiv-2102.08719».mulEquivHaarChar_gwhTwist`,
  `Papers.«arxiv-2102.08719».gwhHaarMeasure`,
  `Papers.«arxiv-2102.08719».gwhHaarMeasure_eq_map_prod`: generalized Weyl–Heisenberg group
  $\mathbb{H}(G_\tau)$ and its left Haar measure.

## Source correspondence

- `ssquar.int._GWH.tex` (`\section{Preliminaries and notation}`,
  lines 59–75):
  - Lines 60–63: `GTau`, `gTau_mul_left`, `gTau_mul_right`, `gTau_inv_left`, `gTau_inv_right`,
    `gTau_inl_range_normal`, `isClosed_gTau_inl_range`, `isClosed_gTau_inr_range`,
    `gTau_eq_inl_mul_inr`, `gTau_eq_inr_mul_inl`, `deltaH`, `measure_preimage_tau_eq`,
    `integral_comp_tau_eq`, `gTauHaarMeasure`, `modularCharacter_gTau_eq`,
    `modularCharacter_inv_gTau_eq`, `counterexample_modularCharacter_gTau_sec2`.
  - Lines 64–69: `dualChar`, `dualChar_mul`, `dualAction`, `mulEquivHaarChar_dualAction`,
    `instContinuousActionDualAction`, `measure_preimage_dualAction_eq`, `dualGTau`,
    `dualGTauHaarMeasure`, `lintegral_dualGTauHaarMeasure`.
  - Lines 70–75: `gwhTwistAut`, `gwhTwist`, `instContinuousActionGwhTwist`, `GWHGroup`, `mkGWH`,
    `mkGWH_mul`, `mkGWH_inv`, `mulEquivHaarChar_gwhTwist`, `gwhHaarMeasure`,
    `gwhHaarMeasure_eq_map_prod`.

## Formalization notes

- Section 2 (`ssquar.int._GWH.tex`, line 63) writes
  $\Delta_{G_\tau}(h, k) = \delta_H(h)\,\Delta_H(h)\,\Delta_K(k)$ under the standard
  harmonic-analysis convention $\mu_L(E \cdot x) = \Delta_G(x)\,\mu_L(E)$, whereas Mathlib's
  `Measure.modularCharacter` uses the reciprocal convention
  $\mu_L(E \cdot x^{-1}) = \mathrm{modularCharacter}(x)\,\mu_L(E)$ (so
  $\Delta^{\mathrm{paper}} = (\mathrm{Measure.modularCharacter})^{-1}$). This is proved in
  both conventions via `modularCharacter_gTau_eq` and `modularCharacter_inv_gTau_eq`, and
  illustrated on the dyadic affine group in `counterexample_modularCharacter_gTau_sec2`
  (where `Measure.modularCharacter x = 2` while the paper-convention product equals `2⁻¹`).
-/

public section

namespace Papers.arxiv_2102_08719

open Filter Function MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal NNReal Pointwise

/-! ### 1. Semidirect Product $G_\tau = H \times_\tau K$ and Its Haar Measure -/

section GTauGroup

/-- The semidirect product group $G_\tau = H \times_\tau K$, realized on `SemidirectProduct K H τ`
so that `x.left : K` corresponds to $k \in K$ and `x.right : H` corresponds to $h \in H$. -/
abbrev GTau (H K : Type*) [Group H] [Group K] (τ : H →* MulAut K) : Type _ :=
  SemidirectProduct K H τ

variable {H K : Type*} [Group H] [Group K] {τ : H →* MulAut K}

/-- Left coordinate of multiplication in $G_\tau$: `(x * y).left = x.left * τ x.right y.left`. -/
@[simp, grind =]
theorem gTau_mul_left (x y : GTau H K τ) : (x * y).left = x.left * τ x.right y.left :=
  SemidirectProduct.mul_left x y

/-- Right coordinate of multiplication in $G_\tau$: `(x * y).right = x.right * y.right`. -/
@[simp, grind =]
theorem gTau_mul_right (x y : GTau H K τ) : (x * y).right = x.right * y.right :=
  SemidirectProduct.mul_right x y

/-- Left coordinate of inversion in $G_\tau$: `x⁻¹.left = τ x.right⁻¹ x.left⁻¹`. -/
@[grind =]
theorem gTau_inv_left (x : GTau H K τ) : x⁻¹.left = τ x.right⁻¹ x.left⁻¹ := by
  simp [SemidirectProduct.inv_left]

/-- Right coordinate of inversion in $G_\tau$: `x⁻¹.right = x.right⁻¹`. -/
@[simp, grind =]
theorem gTau_inv_right (x : GTau H K τ) : x⁻¹.right = x.right⁻¹ :=
  SemidirectProduct.inv_right x

/-- The canonical subgroup $K_1 = \{(e_H, k) : k \in K\}$ is normal in $G_\tau$. -/
theorem gTau_inl_range_normal : (SemidirectProduct.inl : K →* GTau H K τ).range.Normal := by
  rw [SemidirectProduct.range_inl_eq_ker_rightHom]; infer_instance

/-- The canonical subgroup $K_1 = \{(e_H, k) : k \in K\}$ is closed in $G_\tau$ when $H$ is
$T_1$. -/
theorem isClosed_gTau_inl_range [TopologicalSpace H] [T1Space H] [TopologicalSpace K] :
    IsClosed (((SemidirectProduct.inl : K →* GTau H K τ).range : Subgroup _) : Set (GTau H K τ)) :=
  SemidirectProduct.isClosedEmbedding_inl.isClosed_range

/-- The canonical subgroup $H_1 = \{(h, e_K) : h \in H\}$ is closed in $G_\tau$ when $K$ is
$T_1$. -/
theorem isClosed_gTau_inr_range [TopologicalSpace H] [TopologicalSpace K] [T1Space K] :
    IsClosed (((SemidirectProduct.inr : H →* GTau H K τ).range : Subgroup _) : Set (GTau H K τ)) :=
  SemidirectProduct.isClosedEmbedding_inr.isClosed_range

/-- Every element of $G_\tau$ factors as $k \cdot h$ with $k \in K_1$ and $h \in H_1$. -/
theorem gTau_eq_inl_mul_inr (x : GTau H K τ) :
    x = SemidirectProduct.inl x.left * SemidirectProduct.inr x.right := by
  ext <;> simp

/-- Every element of $G_\tau$ factors as $h \cdot k$ with $h \in H_1$ and $k \in K_1$, matching
$G_\tau = H K$ (`ssquar.int._GWH.tex`, line 61). -/
theorem gTau_eq_inr_mul_inl (x : GTau H K τ) :
    x = SemidirectProduct.inr x.right * SemidirectProduct.inl (τ x.right⁻¹ x.left) := by
  ext <;> simp

end GTauGroup

section DeltaH

variable {H K : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
  (τ : H →* MulAut K) [SemidirectProduct.ContinuousAction τ]

/-- The positive continuous modulus homomorphism $\delta_H : H \to \mathbb{R}_{>0}$ defined by
$\delta_H(h) = \delta(\tau_h)^{-1}$, characterized by $d\mu_K(k) = \delta_H(h)\,d\mu_K(\tau_h(k))$.
-/
noncomputable def deltaH : H →ₜ* ℝ≥0ˣ where
  toFun h := (SemidirectProduct.haarCharContinuousMonoidHom τ h)⁻¹
  map_one' := by simp
  map_mul' h₁ h₂ := by
    rw [map_mul, mul_inv, mul_comm]
  continuous_toFun :=
    continuous_inv.comp (SemidirectProduct.haarCharContinuousMonoidHom τ).continuous

/-- Definitional unfolding of `deltaH`. -/
theorem deltaH_def (h : H) :
    deltaH τ h = (SemidirectProduct.haarCharContinuousMonoidHom τ h)⁻¹ := by rfl

/-- Value of `deltaH τ h` in `ℝ≥0` as the inverse Haar scaling factor of `τ h`. -/
@[simp]
theorem val_deltaH_apply (h : H) :
    (deltaH τ h : ℝ≥0) =
      (mulEquivHaarChar (SemidirectProduct.continuousMulEquivOfContinuousAction τ h))⁻¹ := by
  rw [deltaH_def, Units.val_inv_eq_inv_val,
    SemidirectProduct.val_haarCharContinuousMonoidHom_apply]

/-- Preimage scaling formula $d\mu_K(k) = \delta_H(h)\,d\mu_K(\tau_h(k))$ on subsets of $K$. -/
theorem measure_preimage_tau_eq
    (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular] (h : H) (E : Set K) :
    μK ((fun k ↦ τ h k) ⁻¹' E) = (deltaH τ h : ℝ≥0) • μK E := by
  have hfun : (⇑(SemidirectProduct.continuousMulEquivOfContinuousAction τ h) : K → K) =
      fun k ↦ τ h k :=
    funext fun k ↦ SemidirectProduct.continuousMulEquivOfContinuousAction_apply τ h k
  rw [← hfun,
    measure_preimage_mulEquiv μK (SemidirectProduct.continuousMulEquivOfContinuousAction τ h) E,
    ← val_deltaH_apply, ENNReal.smul_def, smul_eq_mul]

/-- Image scaling formula $\mu_K(\tau_h(E)) = \delta_H(h)^{-1}\mu_K(E)$ on subsets of $K$. -/
theorem measure_image_tau_eq
    (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular] (h : H) (E : Set K) :
    μK ((fun k ↦ τ h k) '' E) = ((deltaH τ h : ℝ≥0))⁻¹ • μK E := by
  have hfun : (⇑(SemidirectProduct.continuousMulEquivOfContinuousAction τ h) : K → K) =
      fun k ↦ τ h k :=
    funext fun k ↦ SemidirectProduct.continuousMulEquivOfContinuousAction_apply τ h k
  rw [← hfun,
    measure_image_mulEquiv μK (SemidirectProduct.continuousMulEquivOfContinuousAction τ h) E]
  simp [val_deltaH_apply]

/-- Bochner integral change-of-variables formula for $\tau_h$ on $K$. -/
theorem integral_comp_tau_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular] (h : H) (f : K → E) :
    ∫ k, f (τ h k) ∂μK = ((deltaH τ h : ℝ≥0) : ℝ) • ∫ k, f k ∂μK := by
  simpa [SemidirectProduct.continuousMulEquivOfContinuousAction_apply, val_deltaH_apply,
    NNReal.smul_def] using
    integral_comp_mulEquiv μK (SemidirectProduct.continuousMulEquivOfContinuousAction τ h) f

/-- Bochner integral change-of-variables formula for $\tau_{h^{-1}}$ on $K$:
$\int_K f(\tau_{h^{-1}}(k))\,d\mu_K(k) = \delta_H(h)^{-1} \int_K f(k)\,d\mu_K(k)$. -/
theorem integral_comp_tau_inv_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular] (h : H) (f : K → E) :
    ∫ k, f (τ h⁻¹ k) ∂μK = ((deltaH τ h : ℝ≥0) : ℝ)⁻¹ • ∫ k, f k ∂μK := by
  rw [integral_comp_tau_eq τ μK h⁻¹ f, map_inv, Units.val_inv_eq_inv_val, NNReal.coe_inv]

/-- Left Haar measure $d\mu_{G_\tau}(h, k) = \delta_H(h)\,d\mu_H(h)\,d\mu_K(k)$ on $G_\tau$. -/
noncomputable def gTauHaarMeasure
    [MeasurableSpace H] [MeasurableSpace (GTau H K τ)]
    (μK : Measure K) (μH : Measure H) : Measure (GTau H K τ) :=
  SemidirectProduct.prodHaarMeasure τ μK μH

omit [IsTopologicalGroup H] in
/-- Definitional unfolding of `gTauHaarMeasure`. -/
theorem gTauHaarMeasure_def
    [MeasurableSpace H] [MeasurableSpace (GTau H K τ)]
    (μK : Measure K) (μH : Measure H) :
    gTauHaarMeasure τ μK μH = SemidirectProduct.prodHaarMeasure τ μK μH := by rfl

/-- `gTauHaarMeasure τ μK μH` is a $\sigma$-finite measure on $G_\tau$. -/
instance sigmaFinite_gTauHaarMeasure
    [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace (GTau H K τ)] [BorelSpace (GTau H K τ)]
    [SecondCountableTopologyEither K H]
    (μK : Measure K) [SigmaFinite μK]
    (μH : Measure H) [SigmaFinite μH] :
    SigmaFinite (gTauHaarMeasure τ μK μH) :=
  SemidirectProduct.sigmaFinite_prodHaarMeasure τ μK μH

/-- `gTauHaarMeasure τ μK μH` is a left Haar measure on $G_\tau$. -/
instance isHaarMeasure_gTauHaarMeasure [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace (GTau H K τ)] [BorelSpace (GTau H K τ)]
    [SecondCountableTopologyEither K H]
    (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular] [SigmaFinite μK]
    (μH : Measure H) [μH.IsHaarMeasure] [SigmaFinite μH] :
    (gTauHaarMeasure τ μK μH).IsHaarMeasure :=
  SemidirectProduct.isHaarMeasure_prodHaarMeasure τ μK μH

/-- Mathlib modular character of $G_\tau$ (`Measure.modularCharacter`, defined by
$\mu_L(E \cdot x^{-1}) = \mathrm{modularCharacter}(x)\,\mu_L(E)$, the reciprocal of the paper's
$\Delta_{G_\tau}$):
$\mathrm{modularCharacter}(k, h) = \mathrm{modularCharacter}_K(k)\,\delta_H(h)^{-1}\,
\mathrm{modularCharacter}_H(h)$. -/
theorem modularCharacter_gTau_eq [LocallyCompactSpace H]
    (x : GTau H K τ) :
    Measure.modularCharacter x =
      Measure.modularCharacter x.left * ((deltaH τ x.right : ℝ≥0))⁻¹ *
        Measure.modularCharacter x.right := by
  rw [SemidirectProduct.modularCharacter_eq τ x, val_deltaH_apply, inv_inv]

/-- Paper-convention modular function of $G_\tau$ ($\Delta^{\mathrm{paper}}_{G_\tau}(x) :=
(\mathrm{Measure.modularCharacter}\ x)^{-1}$, characterized by
$\mu_L(E \cdot x) = \Delta^{\mathrm{paper}}_{G_\tau}(x)\,\mu_L(E)$):
$\Delta_{G_\tau}(h, k) = \delta_H(h)\,\Delta_H(h)\,\Delta_K(k)$, matching Section 2
(`ssquar.int._GWH.tex`, line 63). -/
theorem modularCharacter_inv_gTau_eq [LocallyCompactSpace H]
    (x : GTau H K τ) :
    (Measure.modularCharacter x)⁻¹ =
      (deltaH τ x.right : ℝ≥0) * (Measure.modularCharacter x.right)⁻¹ *
        (Measure.modularCharacter x.left)⁻¹ := by
  rw [modularCharacter_gTau_eq, mul_inv, mul_inv, inv_inv]
  ac_rfl

/-- **Modular-character convention comparison witness**: on the dyadic affine group
$G_\tau = \mathbb{Z} \times_\tau \mathbb{R}$ (`SemidirectProduct.DyadicAffineGroup`), at
$x = (1, 0)$ Mathlib's reciprocal `Measure.modularCharacter` evaluates to $2$, whereas
$\delta_H(1)\,\mathrm{modularCharacter}(1)\,\mathrm{modularCharacter}(0) = 2^{-1}$ (which
equals $(\mathrm{Measure.modularCharacter}\ x)^{-1}$, matching the paper's Folland/Bourbaki
convention $\Delta_{G_\tau}(x)$ in `modularCharacter_inv_gTau_eq` rather than
`Measure.modularCharacter x` itself). -/
theorem counterexample_modularCharacter_gTau_sec2 :
    let τ := SemidirectProduct.dyadicAffineAction
    let x : GTau (Multiplicative ℤ) (Multiplicative ℝ) τ :=
      ⟨1, Multiplicative.ofAdd (1 : ℤ)⟩
    Measure.modularCharacter x = 2 ∧
      (deltaH τ x.right : ℝ≥0) * Measure.modularCharacter x.right *
        Measure.modularCharacter x.left = 2⁻¹ ∧
      Measure.modularCharacter x ≠
        (deltaH τ x.right : ℝ≥0) * Measure.modularCharacter x.right *
          Measure.modularCharacter x.left := by
  intro τ x
  have hmod : Measure.modularCharacter x = 2 := by
    change Measure.modularCharacter
      (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) :
        SemidirectProduct.DyadicAffineGroup) = 2
    exact SemidirectProduct.nonabelian_and_not_unimodular_dyadicAffineGroup.2.1
  have hdelta : (deltaH τ x.right : ℝ≥0) = 2⁻¹ := by
    rw [val_deltaH_apply, show x.right = Multiplicative.ofAdd (1 : ℤ) from rfl,
      SemidirectProduct.mulEquivHaarChar_dyadicAffineAction, toAdd_ofAdd, zpow_one]
  have hright : Measure.modularCharacter x.right = 1 :=
    MeasureTheory.modularCharacter_eq_one_of_commGroup x.right
  have hleft : Measure.modularCharacter x.left = 1 :=
    MeasureTheory.modularCharacter_eq_one_of_commGroup x.left
  refine ⟨hmod, by rw [hdelta, hright, hleft, mul_one, mul_one], ?_⟩
  rw [hmod, hdelta, hright, hleft, mul_one, mul_one]
  norm_num

end DeltaH

/-! ### 2. Dual Action $\hat{\tau} : H \to* \mathrm{MulAut}(\widehat{K})$ and $G_{\hat{\tau}}$ -/

section DualAction

variable {H K : Type*} [Group H] [TopologicalSpace H]
  [CommGroup K] [TopologicalSpace K]
  (τ : H →* MulAut K) [SemidirectProduct.ContinuousAction τ]

/-- Dual action $\hat{\tau}_h(\omega) = \omega \circ \tau_{h^{-1}}$ of $h \in H$ on a character
$\omega \in \widehat{K}$. -/
@[expose] noncomputable def dualChar (h : H) (ω : PontryaginDual K) : PontryaginDual K :=
  PontryaginDual.map
    (SemidirectProduct.continuousMulEquivOfContinuousAction τ h⁻¹ : K ≃ₜ* K) ω

/-- Pointwise evaluation of `dualChar τ h ω`: `(dualChar τ h ω) k = ω (τ h⁻¹ k)`. -/
@[simp, grind =]
theorem dualChar_apply (h : H) (ω : PontryaginDual K) (k : K) :
    dualChar τ h ω k = ω (τ h⁻¹ k) := by
  rw [dualChar, PontryaginDual.map_apply]
  exact congrArg ω (SemidirectProduct.continuousMulEquivOfContinuousAction_apply τ h⁻¹ k)

/-- The identity element $1 \in H$ acts trivially on $\widehat{K}$. -/
@[simp, grind =]
theorem dualChar_one (ω : PontryaginDual K) : dualChar τ 1 ω = ω := by
  ext k; simp

/-- Composition law for the dual action: $\omega_{h_1 h_2} = (\omega_{h_2})_{h_1}$. -/
@[grind =]
theorem dualChar_mul (h₁ h₂ : H) (ω : PontryaginDual K) :
    dualChar τ (h₁ * h₂) ω = dualChar τ h₁ (dualChar τ h₂ ω) := by
  ext k; simp [mul_inv_rev, map_mul]

/-- Inverse law for the dual action: `dualChar τ h⁻¹ (dualChar τ h ω) = ω`. -/
@[simp, grind =]
theorem dualChar_inv_apply (h : H) (ω : PontryaginDual K) :
    dualChar τ h⁻¹ (dualChar τ h ω) = ω := by
  rw [← dualChar_mul, inv_mul_cancel, dualChar_one]

/-- Right inverse law for the dual action: `dualChar τ h (dualChar τ h⁻¹ ω) = ω`. -/
@[simp, grind =]
theorem dualChar_apply_inv (h : H) (ω : PontryaginDual K) :
    dualChar τ h (dualChar τ h⁻¹ ω) = ω := by
  rw [← dualChar_mul, mul_inv_cancel, dualChar_one]

/-- The dual twisting homomorphism $\hat{\tau} : H \to* \mathrm{MulAut}(\widehat{K})$ sending
$h \mapsto (\omega \mapsto \omega \circ \tau_{h^{-1}})$. -/
@[expose] noncomputable def dualAction : H →* MulAut (PontryaginDual K) where
  toFun h :=
    { toFun := dualChar τ h
      invFun := dualChar τ h⁻¹
      left_inv := dualChar_inv_apply τ h
      right_inv := dualChar_apply_inv τ h
      map_mul' := fun _ _ ↦ PontryaginDual.ext fun _ ↦ rfl }
  map_one' := MulEquiv.ext fun ω ↦ dualChar_one τ ω
  map_mul' h₁ h₂ := MulEquiv.ext fun ω ↦ dualChar_mul τ h₁ h₂ ω

/-- Definitional unfolding of `dualAction`. -/
theorem dualAction_def (h : H) :
    (dualAction τ h : PontryaginDual K → PontryaginDual K) = dualChar τ h := by rfl

/-- Evaluation of `dualAction τ h` on a character $\omega \in \widehat{K}$. -/
@[simp, grind =]
theorem dualAction_apply (h : H) (ω : PontryaginDual K) :
    dualAction τ h ω = dualChar τ h ω := by rfl

/-- Pointwise evaluation `(dualAction τ h ω) k = ω (τ h⁻¹ k)`. -/
theorem dualAction_apply_apply (h : H) (ω : PontryaginDual K) (k : K) :
    dualAction τ h ω k = ω (τ h⁻¹ k) :=
  dualChar_apply τ h ω k

/-- Joint continuity of the dual action $(h, \omega) \mapsto \hat{\tau}_h(\omega)$ on
$H \times \widehat{K}$ equipped with the compact-open topology on $\widehat{K}$. -/
instance instContinuousActionDualAction [ContinuousInv H]
    [IsTopologicalGroup K] [LocallyCompactSpace K] :
    SemidirectProduct.ContinuousAction (dualAction τ) where
  continuous_apply := by
    let α : H → K →ₜ* K := fun h ↦
      (SemidirectProduct.continuousMulEquivOfContinuousAction τ h⁻¹ : K ≃ₜ* K)
    have hα : Continuous α :=
      ContinuousMonoidHom.continuous_of_continuous_uncurry α
        ((continuous_fst.inv.semidirectAction continuous_snd).congr fun p ↦
          (SemidirectProduct.continuousMulEquivOfContinuousAction_apply τ p.1⁻¹ p.2).symm)
    have hβ : Continuous (fun h : H ↦ PontryaginDual.mapHom K K (α h)) :=
      (PontryaginDual.mapHom K K).continuous.comp hα
    exact ((continuous_eval (F := PontryaginDual K →ₜ* PontryaginDual K)).comp
      ((hβ.comp continuous_fst).prodMk continuous_snd)).congr fun p ↦ by
      rw [Function.comp_apply, dualAction_apply]
      rfl

/-- **Dual action Haar scaling formula**: the Haar scaling factor of $\hat{\tau}_h$ on
$\widehat{K}$ equals the reciprocal of $\tau_h$'s Haar scaling factor on $K$,
$\delta(\hat{\tau}_h) = \delta(\tau_h)^{-1}$. -/
theorem mulEquivHaarChar_dualAction [ContinuousInv H]
    [IsTopologicalGroup K] [LocallyCompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K]
    [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)] (h : H) :
    mulEquivHaarChar
        (SemidirectProduct.continuousMulEquivOfContinuousAction (dualAction τ) h) =
      (mulEquivHaarChar
        (SemidirectProduct.continuousMulEquivOfContinuousAction τ h))⁻¹ := by
  have heq : SemidirectProduct.continuousMulEquivOfContinuousAction (dualAction τ) h =
      PontryaginDual.congr (SemidirectProduct.continuousMulEquivOfContinuousAction τ h) := by
    refine ContinuousMulEquiv.ext fun ω ↦ PontryaginDual.ext fun k ↦ ?_
    rw [SemidirectProduct.continuousMulEquivOfContinuousAction_apply, dualAction_apply_apply,
      PontryaginDual.congr_apply,
      SemidirectProduct.continuousMulEquivOfContinuousAction_symm_apply]
  rw [heq, PontryaginDual.mulEquivHaarChar_congr]

/-- In terms of `deltaH`, the Haar scaling factor of $\hat{\tau}_h$ on $\widehat{K}$ is
$\delta(\hat{\tau}_h) = \delta_H(h)$, corresponding to
$d\mu_{\widehat{K}}(\omega_h) = \delta_H(h)\,d\mu_{\widehat{K}}(\omega)$. -/
@[simp]
theorem mulEquivHaarChar_dualAction_eq_deltaH [IsTopologicalGroup H]
    [IsTopologicalGroup K] [LocallyCompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K]
    [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)] (h : H) :
    mulEquivHaarChar
        (SemidirectProduct.continuousMulEquivOfContinuousAction (dualAction τ) h) =
      (deltaH τ h : ℝ≥0) := by
  rw [mulEquivHaarChar_dualAction τ h, val_deltaH_apply]

end DualAction

/-- The dual semidirect product group $G_{\hat{\tau}} = H \times_{\hat{\tau}} \widehat{K}$. -/
noncomputable abbrev dualGTau (H K : Type*) [Group H] [TopologicalSpace H]
    [CommGroup K] [TopologicalSpace K]
    (τ : H →* MulAut K) [SemidirectProduct.ContinuousAction τ] : Type _ :=
  SemidirectProduct (PontryaginDual K) H (dualAction τ)

section DualGTauHaar

variable {H K : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
  (τ : H →* MulAut K) [SemidirectProduct.ContinuousAction τ]

/-- Preimage scaling formula under $\hat{\tau}_h$ on $\widehat{K}$:
$\mu_{\widehat{K}}(\hat{\tau}_h^{-1}(E)) = \delta_H(h)^{-1}\mu_{\widehat{K}}(E)$. -/
theorem measure_preimage_dualAction_eq
    [T2Space K] [MeasurableSpace K] [BorelSpace K]
    [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)]
    (μKhat : Measure (PontryaginDual K)) [μKhat.IsHaarMeasure] [μKhat.Regular]
    (h : H) (E : Set (PontryaginDual K)) :
    μKhat ((fun ω ↦ dualAction τ h ω) ⁻¹' E) = ((deltaH τ h : ℝ≥0))⁻¹ • μKhat E := by
  let φ := SemidirectProduct.continuousMulEquivOfContinuousAction (dualAction τ) h
  have hfun : (⇑φ : PontryaginDual K → PontryaginDual K) = fun ω ↦ dualAction τ h ω :=
    funext fun ω ↦ SemidirectProduct.continuousMulEquivOfContinuousAction_apply (dualAction τ) h ω
  rw [← hfun, measure_preimage_mulEquiv μKhat φ E,
    mulEquivHaarChar_dualAction_eq_deltaH τ h, ENNReal.smul_def, smul_eq_mul]

/-- Image scaling formula $d\mu_{\widehat{K}}(\omega_h) = \delta_H(h)\,d\mu_{\widehat{K}}(\omega)$
on subsets of $\widehat{K}$ (`ssquar.int._GWH.tex`, line 69). -/
theorem measure_image_dualAction_eq
    [T2Space K] [MeasurableSpace K] [BorelSpace K]
    [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)]
    (μKhat : Measure (PontryaginDual K)) [μKhat.IsHaarMeasure] [μKhat.Regular]
    (h : H) (E : Set (PontryaginDual K)) :
    μKhat ((fun ω ↦ dualAction τ h ω) '' E) = (deltaH τ h : ℝ≥0) • μKhat E := by
  let φ := SemidirectProduct.continuousMulEquivOfContinuousAction (dualAction τ) h
  have hfun : (⇑φ : PontryaginDual K → PontryaginDual K) = fun ω ↦ dualAction τ h ω :=
    funext fun ω ↦ SemidirectProduct.continuousMulEquivOfContinuousAction_apply (dualAction τ) h ω
  rw [← hfun, measure_image_mulEquiv μKhat φ E,
    mulEquivHaarChar_dualAction_eq_deltaH τ h, ENNReal.smul_def, smul_eq_mul]

/-- Bochner integral change-of-variables formula for $\hat{\tau}_h$ on $\widehat{K}$:
$\int_{\widehat{K}} f(\omega_h)\,d\mu_{\widehat{K}}(\omega) =
\delta_H(h)^{-1} \int_{\widehat{K}} f(\omega)\,d\mu_{\widehat{K}}(\omega)$. -/
theorem integral_comp_dualAction_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [T2Space K] [MeasurableSpace K] [BorelSpace K]
    [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)]
    (μKhat : Measure (PontryaginDual K)) [μKhat.IsHaarMeasure] [μKhat.Regular]
    (h : H) (f : PontryaginDual K → E) :
    ∫ ω, f (dualAction τ h ω) ∂μKhat = ((deltaH τ h : ℝ≥0) : ℝ)⁻¹ • ∫ ω, f ω ∂μKhat := by
  let φ := SemidirectProduct.continuousMulEquivOfContinuousAction (dualAction τ) h
  simpa [φ, SemidirectProduct.continuousMulEquivOfContinuousAction_apply,
    mulEquivHaarChar_dualAction_eq_deltaH τ h, NNReal.smul_def] using
    integral_comp_mulEquiv μKhat φ f

/-- Left Haar measure $d\mu_{G_{\hat{\tau}}}(h, \omega)$ on $G_{\hat{\tau}}$. -/
noncomputable def dualGTauHaarMeasure
    [MeasurableSpace (PontryaginDual K)]
    [BorelSpace (PontryaginDual K)] [MeasurableSpace H] [MeasurableSpace (dualGTau H K τ)]
    (μKhat : Measure (PontryaginDual K)) (μH : Measure H) : Measure (dualGTau H K τ) :=
  SemidirectProduct.prodHaarMeasure (dualAction τ) μKhat μH

/-- Definitional unfolding of `dualGTauHaarMeasure`. -/
theorem dualGTauHaarMeasure_def
    [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)]
    [MeasurableSpace H] [MeasurableSpace (dualGTau H K τ)]
    (μKhat : Measure (PontryaginDual K)) (μH : Measure H) :
    dualGTauHaarMeasure τ μKhat μH =
      SemidirectProduct.prodHaarMeasure (dualAction τ) μKhat μH := by rfl

/-- `dualGTauHaarMeasure` is $\sigma$-finite on $G_{\hat{\tau}}$. -/
instance sigmaFinite_dualGTauHaarMeasure
    [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)]
    [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace (dualGTau H K τ)] [BorelSpace (dualGTau H K τ)]
    [SecondCountableTopologyEither (PontryaginDual K) H]
    (μKhat : Measure (PontryaginDual K)) [SigmaFinite μKhat]
    (μH : Measure H) [SigmaFinite μH] :
    SigmaFinite (dualGTauHaarMeasure τ μKhat μH) :=
  SemidirectProduct.sigmaFinite_prodHaarMeasure (dualAction τ) μKhat μH

/-- `dualGTauHaarMeasure` is a left Haar measure on $G_{\hat{\tau}}$. -/
instance isHaarMeasure_dualGTauHaarMeasure [LocallyCompactSpace H]
    [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)]
    [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace (dualGTau H K τ)] [BorelSpace (dualGTau H K τ)]
    [SecondCountableTopologyEither (PontryaginDual K) H]
    (μKhat : Measure (PontryaginDual K)) [μKhat.IsHaarMeasure] [μKhat.Regular]
    [SigmaFinite μKhat]
    (μH : Measure H) [μH.IsHaarMeasure] [SigmaFinite μH] :
    (dualGTauHaarMeasure τ μKhat μH).IsHaarMeasure := by
  rw [dualGTauHaarMeasure]
  exact SemidirectProduct.isHaarMeasure_prodHaarMeasure (dualAction τ) μKhat μH

/-- Lower Lebesgue integral formula for `dualGTauHaarMeasure`, realizing
$d\mu_{G_{\hat{\tau}}}(h, \omega) = \delta_H(h)^{-1}\,d\mu_H(h)\,d\mu_{\widehat{K}}(\omega)$
(`ssquar.int._GWH.tex`, line 68). -/
theorem lintegral_dualGTauHaarMeasure
    [T2Space K] [MeasurableSpace K] [BorelSpace K]
    [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)]
    [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace (dualGTau H K τ)] [BorelSpace (dualGTau H K τ)]
    [SecondCountableTopologyEither (PontryaginDual K) H]
    (μKhat : Measure (PontryaginDual K)) [SigmaFinite μKhat]
    (μH : Measure H) [SigmaFinite μH]
    {F : dualGTau H K τ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x : dualGTau H K τ, F x ∂(dualGTauHaarMeasure τ μKhat μH) =
      ∫⁻ h : H, (∫⁻ ω : PontryaginDual K, F ⟨ω, h⟩ ∂μKhat) *
        ((deltaH τ h : ℝ≥0) : ℝ≥0∞)⁻¹ ∂μH := by
  rw [dualGTauHaarMeasure_def,
    SemidirectProduct.lintegral_prodHaarMeasure (dualAction τ) μKhat μH hF]
  refine lintegral_congr fun h ↦ ?_
  rw [mulEquivHaarChar_dualAction_eq_deltaH τ h, ENNReal.coe_inv (Units.ne_zero _)]

end DualGTauHaar

/-! ### 3. Twisting Homomorphism $\theta$ and Generalized Weyl–Heisenberg Group $\mathbb{H}(G_\tau)$
-/

section GWHGroupDef

variable {H K : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
  (τ : H →* MulAut K) [SemidirectProduct.ContinuousAction τ]

/-- Continuous automorphism $\theta_{(h, k)} : \widehat{K} \times \mathbb{T} \simeqₜ^*
\widehat{K} \times \mathbb{T}$ sending $(\omega, z) \mapsto (\omega_h, \omega_h(k) z)$. -/
@[expose] noncomputable def gwhTwistAut (x : GTau H K τ) :
    (PontryaginDual K × Circle) ≃ₜ* (PontryaginDual K × Circle) where
  toFun p := (dualAction τ x.right p.1, dualAction τ x.right p.1 x.left * p.2)
  invFun p := (dualAction τ x.right⁻¹ p.1, (p.1 x.left)⁻¹ * p.2)
  left_inv p := by
    rcases p with ⟨ω, z⟩
    refine Prod.ext (dualChar_inv_apply τ x.right ω) ?_
    exact inv_mul_cancel_left _ _
  right_inv p := by
    rcases p with ⟨u, w⟩
    refine Prod.ext (dualChar_apply_inv τ x.right u) ?_
    dsimp only
    rw [dualAction_apply, dualAction_apply, dualChar_apply_inv, mul_inv_cancel_left]
  map_mul' p₁ p₂ := by
    rcases p₁ with ⟨ω₁, z₁⟩
    rcases p₂ with ⟨ω₂, z₂⟩
    refine Prod.ext (map_mul (dualAction τ x.right) ω₁ ω₂) ?_
    dsimp only [Prod.fst_mul, Prod.snd_mul]
    rw [map_mul]
    change dualAction τ x.right ω₁ x.left * dualAction τ x.right ω₂ x.left * (z₁ * z₂) =
      (dualAction τ x.right ω₁ x.left * z₁) * (dualAction τ x.right ω₂ x.left * z₂)
    ac_rfl
  continuous_toFun :=
    ((SemidirectProduct.ContinuousAction.continuous_mulAut (φ := dualAction τ) x.right).comp
      continuous_fst).prodMk
      (((continuous_eval_const (F := K →ₜ* Circle) x.left).comp
        ((SemidirectProduct.ContinuousAction.continuous_mulAut (φ := dualAction τ) x.right).comp
          continuous_fst)).mul continuous_snd)
  continuous_invFun :=
    ((SemidirectProduct.ContinuousAction.continuous_mulAut (φ := dualAction τ) x.right⁻¹).comp
      continuous_fst).prodMk
      ((((continuous_eval_const (F := K →ₜ* Circle) x.left).comp continuous_fst).inv).mul
        continuous_snd)

/-- Pointwise evaluation of `gwhTwistAut`. -/
@[simp, grind =]
theorem gwhTwistAut_apply (x : GTau H K τ) (ω : PontryaginDual K) (z : Circle) :
    gwhTwistAut τ x (ω, z) = (dualAction τ x.right ω, dualAction τ x.right ω x.left * z) := by rfl

/-- Pointwise evaluation of `(gwhTwistAut τ x).symm`. -/
@[simp, grind =]
theorem gwhTwistAut_symm_apply (x : GTau H K τ) (ω : PontryaginDual K) (z : Circle) :
    (gwhTwistAut τ x).symm (ω, z) = (dualAction τ x.right⁻¹ ω, (ω x.left)⁻¹ * z) := by rfl

/-- At the identity $1 \in G_\tau$, `gwhTwistAut τ 1` is the identity automorphism. -/
@[simp]
theorem gwhTwistAut_one :
    gwhTwistAut τ (1 : GTau H K τ) = ContinuousMulEquiv.refl (PontryaginDual K × Circle) := by
  refine ContinuousMulEquiv.ext fun p ↦ Prod.ext ?_ ?_
  · rw [gwhTwistAut_apply]; simp
  · rw [gwhTwistAut_apply]; simp

/-- Composition law $\theta_{(h_1, k_1)} \circ \theta_{(h_2, k_2)} = \theta_{(h_1 h_2,
k_1 \tau_{h_1}(k_2))}$. -/
theorem gwhTwistAut_mul (x₁ x₂ : GTau H K τ) :
    gwhTwistAut τ (x₁ * x₂) = (gwhTwistAut τ x₂).trans (gwhTwistAut τ x₁) := by
  refine ContinuousMulEquiv.ext fun p ↦ Prod.ext ?_ ?_
  · rw [gwhTwistAut_apply, ContinuousMulEquiv.trans_apply, gwhTwistAut_apply, gwhTwistAut_apply,
      gTau_mul_right, dualAction_apply, dualAction_apply, dualAction_apply, dualChar_mul]
  · rw [gwhTwistAut_apply, ContinuousMulEquiv.trans_apply, gwhTwistAut_apply, gwhTwistAut_apply,
      gTau_mul_right, gTau_mul_left, dualAction_apply, dualAction_apply, dualAction_apply,
      dualChar_mul, map_mul]
    have hact : dualChar τ x₁.right (dualChar τ x₂.right p.1) (τ x₁.right x₂.left) =
        dualChar τ x₂.right p.1 x₂.left := by
      simp [dualChar_apply]
    rw [hact, mul_assoc]

/-- The twisting homomorphism $\theta : G_\tau \to* \mathrm{MulAut}(\widehat{K} \times \mathbb{T})$
defining the generalized Weyl–Heisenberg group $\mathbb{H}(G_\tau)$. -/
@[expose] noncomputable def gwhTwist : GTau H K τ →* MulAut (PontryaginDual K × Circle) where
  toFun x := (gwhTwistAut τ x).toMulEquiv
  map_one' := MulEquiv.ext fun p ↦ DFunLike.congr_fun (gwhTwistAut_one τ) p
  map_mul' x₁ x₂ := MulEquiv.ext fun p ↦ DFunLike.congr_fun (gwhTwistAut_mul τ x₁ x₂) p

/-- Evaluation of `gwhTwist τ x` on `(ω, z)`. -/
@[simp, grind =]
theorem gwhTwist_apply (x : GTau H K τ) (ω : PontryaginDual K) (z : Circle) :
    gwhTwist τ x (ω, z) = (dualAction τ x.right ω, dualAction τ x.right ω x.left * z) := by rfl

/-- Joint continuity of the twisting action $\theta$ on
$G_\tau \times (\widehat{K} \times \mathbb{T})$. -/
instance instContinuousActionGwhTwist : SemidirectProduct.ContinuousAction (gwhTwist τ) where
  continuous_apply := by
    have hdual : Continuous (fun q : GTau H K τ × (PontryaginDual K × Circle) ↦
        dualAction τ q.1.right q.2.1) :=
      (SemidirectProduct.continuous_right.comp continuous_fst).semidirectAction
        (continuous_fst.comp continuous_snd)
    have hev : Continuous (fun q : GTau H K τ × (PontryaginDual K × Circle) ↦
        (dualAction τ q.1.right q.2.1) q.1.left) :=
      (continuous_eval (F := K →ₜ* Circle)).comp
        (hdual.prodMk (SemidirectProduct.continuous_left.comp continuous_fst))
    exact (hdual.prodMk (hev.mul (continuous_snd.comp continuous_snd))).congr fun p ↦
      (gwhTwist_apply τ p.1 p.2.1 p.2.2).symm

end GWHGroupDef

/-- The **generalized Weyl–Heisenberg group**
$\mathbb{H}(G_\tau) = G_\tau \times_\theta (\widehat{K} \times \mathbb{T})$ associated with
$G_\tau = H \times_\tau K$. -/
abbrev GWHGroup (H K : Type*) [Group H] [CommGroup K]
    [TopologicalSpace H] [TopologicalSpace K]
    [IsTopologicalGroup H] [IsTopologicalGroup K]
    [LocallyCompactSpace K]
    (τ : H →* MulAut K) [SemidirectProduct.ContinuousAction τ] : Type _ :=
  SemidirectProduct (PontryaginDual K × Circle) (GTau H K τ) (gwhTwist τ)

section GWHCoordinates

variable {H K : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
  {τ : H →* MulAut K} [SemidirectProduct.ContinuousAction τ]

/-- Construct an element $(h, k, \omega, z) \in \mathbb{H}(G_\tau)$ from coordinates
$h \in H$, $k \in K$, $\omega \in \widehat{K}$, and $z \in \mathbb{T}$. -/
@[expose] def mkGWH (h : H) (k : K) (ω : PontryaginDual K) (z : Circle) : GWHGroup H K τ :=
  ⟨(ω, z), ⟨k, h⟩⟩

/-- The $H$-coordinate of an element of $\mathbb{H}(G_\tau)$. -/
@[expose] def gwhH (x : GWHGroup H K τ) : H := x.right.right

/-- The $K$-coordinate of an element of $\mathbb{H}(G_\tau)$. -/
@[expose] def gwhK (x : GWHGroup H K τ) : K := x.right.left

/-- The $\widehat{K}$-coordinate of an element of $\mathbb{H}(G_\tau)$. -/
@[expose] def gwhOmega (x : GWHGroup H K τ) : PontryaginDual K := x.left.1

/-- The $\mathbb{T}$-coordinate of an element of $\mathbb{H}(G_\tau)$. -/
@[expose] def gwhZ (x : GWHGroup H K τ) : Circle := x.left.2

@[simp, grind =]
theorem gwhH_mkGWH (h : H) (k : K) (ω : PontryaginDual K) (z : Circle) :
    gwhH (mkGWH (τ := τ) h k ω z) = h := by rfl

@[simp, grind =]
theorem gwhK_mkGWH (h : H) (k : K) (ω : PontryaginDual K) (z : Circle) :
    gwhK (mkGWH (τ := τ) h k ω z) = k := by rfl

@[simp, grind =]
theorem gwhOmega_mkGWH (h : H) (k : K) (ω : PontryaginDual K) (z : Circle) :
    gwhOmega (mkGWH (τ := τ) h k ω z) = ω := by rfl

@[simp, grind =]
theorem gwhZ_mkGWH (h : H) (k : K) (ω : PontryaginDual K) (z : Circle) :
    gwhZ (mkGWH (τ := τ) h k ω z) = z := by rfl

/-- Reconstruction of any element of $\mathbb{H}(G_\tau)$ from its four coordinates. -/
@[simp]
theorem mkGWH_eta (x : GWHGroup H K τ) :
    mkGWH (gwhH x) (gwhK x) (gwhOmega x) (gwhZ x) = x := by rfl

/-- Identity element of $\mathbb{H}(G_\tau)$ in coordinates: `(1 : GWHGroup H K τ) = mkGWH 1 1 1 1`.
-/
theorem mkGWH_one : (1 : GWHGroup H K τ) = mkGWH 1 1 1 1 := by rfl

/-- Explicit group multiplication law in $\mathbb{H}(G_\tau)$:
$(h_1, k_1, \omega_1, z_1) \cdot (h_2, k_2, \omega_2, z_2) =
(h_1 h_2, k_1 \tau_{h_1}(k_2), \omega_1 (\omega_2)_{h_1}, (\omega_2)_{h_1}(k_1) z_1 z_2)$. -/
theorem mkGWH_mul (h₁ h₂ : H) (k₁ k₂ : K) (ω₁ ω₂ : PontryaginDual K) (z₁ z₂ : Circle) :
    mkGWH (τ := τ) h₁ k₁ ω₁ z₁ * mkGWH h₂ k₂ ω₂ z₂ =
      mkGWH (h₁ * h₂) (k₁ * τ h₁ k₂) (ω₁ * dualAction τ h₁ ω₂)
        (dualAction τ h₁ ω₂ k₁ * z₁ * z₂) := by
  refine SemidirectProduct.ext ?_ (SemidirectProduct.ext rfl rfl)
  dsimp only [mkGWH]
  rw [SemidirectProduct.mul_left, gwhTwist_apply]
  refine Prod.ext rfl ?_
  dsimp only [Prod.snd_mul]
  ac_rfl

/-- Explicit group inversion law in $\mathbb{H}(G_\tau)$:
$(h, k, \omega, z)^{-1} =
(h^{-1}, \tau_{h^{-1}}(k^{-1}), \omega^{-1}_{h^{-1}},
\omega^{-1}_{h^{-1}}(\tau_{h^{-1}}(k^{-1})) z^{-1})$. -/
theorem mkGWH_inv (h : H) (k : K) (ω : PontryaginDual K) (z : Circle) :
    (mkGWH (τ := τ) h k ω z)⁻¹ =
      mkGWH h⁻¹ (τ h⁻¹ k⁻¹) (dualAction τ h⁻¹ ω⁻¹)
        (dualAction τ h⁻¹ ω⁻¹ (τ h⁻¹ k⁻¹) * z⁻¹) := by
  have hinv : (⟨k, h⟩ : GTau H K τ)⁻¹ = ⟨τ h⁻¹ k⁻¹, h⁻¹⟩ :=
    SemidirectProduct.ext (gTau_inv_left _) rfl
  refine SemidirectProduct.ext ?_ hinv
  rw [SemidirectProduct.inv_left]
  have hright : (mkGWH (τ := τ) h k ω z).right = ⟨k, h⟩ := by rfl
  have hleft : (mkGWH (τ := τ) h k ω z).left = (ω, z) := by rfl
  rw [hright, hleft, hinv]
  dsimp only [mkGWH]
  exact Prod.ext rfl rfl

/-- Canonical homeomorphism
$\mathbb{H}(G_\tau) \simeqₜ (\widehat{K} \times \mathbb{T}) \times (K \times H)$
identifying $\mathbb{H}(G_\tau)$ with the Cartesian product of its four factors. -/
noncomputable def gwhHomeomorphProd :
    GWHGroup H K τ ≃ₜ (PontryaginDual K × Circle) × (K × H) :=
  SemidirectProduct.homeomorphProd.trans
    ((Homeomorph.refl (PontryaginDual K × Circle)).prodCongr SemidirectProduct.homeomorphProd)

@[simp, grind =]
theorem gwhHomeomorphProd_apply (x : GWHGroup H K τ) :
    gwhHomeomorphProd x = ((gwhOmega x, gwhZ x), (gwhK x, gwhH x)) := by
  simp [gwhHomeomorphProd, gwhOmega, gwhZ, gwhK, gwhH]

@[simp, grind =]
theorem gwhHomeomorphProd_symm_apply (p : (PontryaginDual K × Circle) × (K × H)) :
    (gwhHomeomorphProd (τ := τ)).symm p = mkGWH p.2.2 p.2.1 p.1.1 p.1.2 := by
  simp [gwhHomeomorphProd, mkGWH]

end GWHCoordinates

section GWHHaarMeasure

variable {H K : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
  (τ : H →* MulAut K) [SemidirectProduct.ContinuousAction τ]

/-- The Haar scaling factor of $\theta_{(h, k)}$ on $\widehat{K} \times \mathbb{T}$ equals the
Haar scaling factor of $\hat{\tau}_h$ on $\widehat{K}$, because fiberwise translation on
$\mathbb{T}$ preserves normalized Haar measure `TauCeti.haarProb Circle`. -/
theorem mulEquivHaarChar_gwhTwist
    [SecondCountableTopology (PontryaginDual K)]
    [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)]
    (x : GTau H K τ) :
    mulEquivHaarChar (SemidirectProduct.continuousMulEquivOfContinuousAction (gwhTwist τ) x) =
      mulEquivHaarChar
        (SemidirectProduct.continuousMulEquivOfContinuousAction (dualAction τ) x.right) := by
  let μKhat : Measure (PontryaginDual K) := Measure.haar
  let μT : Measure Circle := TauCeti.haarProb Circle
  let ν : Measure (PontryaginDual K × Circle) := μKhat.prod μT
  let φ := SemidirectProduct.continuousMulEquivOfContinuousAction (gwhTwist τ) x
  let φ₁ := SemidirectProduct.continuousMulEquivOfContinuousAction (dualAction τ) x.right
  let c : ℝ≥0 := mulEquivHaarChar φ₁
  have hν_map : ν.map φ = c⁻¹ • ν := by
    ext E hE
    rw [Measure.map_apply (map_continuous φ).measurable hE,
      smul_apply, ENNReal.smul_def, smul_eq_mul,
      ← lintegral_indicator_one ((map_continuous φ).measurable hE),
      ← lintegral_indicator_one hE]
    have hcomp : ((φ ⁻¹' E).indicator (1 : PontryaginDual K × Circle → ℝ≥0∞)) =
        fun p ↦ E.indicator (1 : PontryaginDual K × Circle → ℝ≥0∞) (φ p) := by
      ext p; by_cases hp : φ p ∈ E <;> simp [hp]
    rw [hcomp]
    dsimp only [ν]
    rw [lintegral_prod (fun p ↦ E.indicator (1 : PontryaginDual K × Circle → ℝ≥0∞) (φ p))
        ((measurable_const.indicator hE).comp (map_continuous φ).measurable).aemeasurable,
      lintegral_prod (E.indicator (1 : PontryaginDual K × Circle → ℝ≥0∞))
        (measurable_const.indicator hE).aemeasurable]
    have hinner : ∀ ω : PontryaginDual K,
        (∫⁻ z : Circle, E.indicator (1 : PontryaginDual K × Circle → ℝ≥0∞) (φ (ω, z)) ∂μT) =
          ∫⁻ z : Circle, E.indicator (1 : PontryaginDual K × Circle → ℝ≥0∞) (φ₁ ω, z) ∂μT := by
      intro ω
      have hφ_apply : ∀ z : Circle, φ (ω, z) = (φ₁ ω, φ₁ ω x.left * z) := fun z ↦ by
        dsimp only [φ, φ₁]
        rw [SemidirectProduct.continuousMulEquivOfContinuousAction_apply,
          SemidirectProduct.continuousMulEquivOfContinuousAction_apply, gwhTwist_apply]
      simp_rw [hφ_apply]
      exact lintegral_mul_left_eq_self
        (fun z : Circle ↦ E.indicator (1 : PontryaginDual K × Circle → ℝ≥0∞) (φ₁ ω, z))
        (φ₁ ω x.left)
    simp_rw [hinner]
    exact lintegral_comp_mulEquiv μKhat φ₁
      (fun ω : PontryaginDual K ↦
        ∫⁻ z : Circle, E.indicator (1 : PontryaginDual K × Circle → ℝ≥0∞) (ω, z) ∂μT)
  let μ₀ : Measure (PontryaginDual K × Circle) := Measure.haar
  have hμ₀_eq : μ₀ = haarScalarFactor μ₀ ν • ν :=
    Measure.isMulLeftInvariant_eq_smul_of_regular μ₀ ν
  have hsf_ne : haarScalarFactor μ₀ ν ≠ 0 :=
    (haarScalarFactor_pos_of_isHaarMeasure μ₀ ν).ne'
  have hμ₀_map : μ₀.map φ = c⁻¹ • μ₀ := by
    calc
      μ₀.map φ = (haarScalarFactor μ₀ ν • ν).map φ := by conv_lhs => rw [hμ₀_eq]
      _ = haarScalarFactor μ₀ ν • ν.map φ :=
        Measure.map_smul _ (map_continuous φ).measurable.aemeasurable
      _ = haarScalarFactor μ₀ ν • (c⁻¹ • ν) := by rw [hν_map]
      _ = c⁻¹ • (haarScalarFactor μ₀ ν • ν) := smul_comm _ _ _
      _ = c⁻¹ • μ₀ := by conv_rhs => rw [hμ₀_eq]
  have hsmul : (mulEquivHaarChar φ * c⁻¹) • μ₀ = μ₀ := by
    rw [mul_smul, ← hμ₀_map, mulEquivHaarChar_smul_map μ₀ φ]
  let K₀ : TopologicalSpace.PositiveCompacts (PontryaginDual K × Circle) :=
    Classical.arbitrary _
  have hK₀_pos : μ₀ (K₀ : Set (PontryaginDual K × Circle)) ≠ 0 :=
    (measure_pos_of_nonempty_interior μ₀ K₀.interior_nonempty).ne'
  have heval := congrArg
    (fun m : Measure (PontryaginDual K × Circle) ↦ m (K₀ : Set (PontryaginDual K × Circle)))
    hsmul
  simp only [smul_apply, ENNReal.smul_def, smul_eq_mul] at heval
  have hone := (ENNReal.mul_left_inj hK₀_pos K₀.isCompact.measure_lt_top.ne).mp
    (heval.trans (one_mul _).symm)
  exact (mul_inv_eq_one₀ (mulEquivHaarChar_pos φ₁).ne').mp (ENNReal.coe_injective hone)

/-- In terms of `deltaH`, the Haar scaling factor of $\theta_{(h, k)}$ on
$\widehat{K} \times \mathbb{T}$ equals $\delta_H(h)$. -/
@[simp]
theorem mulEquivHaarChar_gwhTwist_eq_deltaH
    [SecondCountableTopology (PontryaginDual K)] [T2Space K]
    [MeasurableSpace K] [BorelSpace K]
    [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)]
    (x : GTau H K τ) :
    mulEquivHaarChar (SemidirectProduct.continuousMulEquivOfContinuousAction (gwhTwist τ) x) =
      (deltaH τ x.right : ℝ≥0) := by
  rw [mulEquivHaarChar_gwhTwist τ x, mulEquivHaarChar_dualAction_eq_deltaH τ x.right]

/-- Left Haar measure on the generalized Weyl–Heisenberg group $\mathbb{H}(G_\tau)$,
constructed via $\mathbb{H}(G_\tau) = G_\tau \times_\theta (\widehat{K} \times \mathbb{T})$. -/
noncomputable def gwhHaarMeasure
    [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)]
    [MeasurableSpace K] [BorelSpace K] [MeasurableSpace H]
    [MeasurableSpace (GTau H K τ)] [MeasurableSpace (GWHGroup H K τ)]
    (μKhat : Measure (PontryaginDual K)) (μK : Measure K) (μH : Measure H) :
    Measure (GWHGroup H K τ) :=
  SemidirectProduct.prodHaarMeasure (gwhTwist τ)
    (μKhat.prod (TauCeti.haarProb Circle)) (gTauHaarMeasure τ μK μH)

/-- Definitional unfolding of `gwhHaarMeasure`. -/
theorem gwhHaarMeasure_def
    [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)]
    [MeasurableSpace K] [BorelSpace K] [MeasurableSpace H]
    [MeasurableSpace (GTau H K τ)] [MeasurableSpace (GWHGroup H K τ)]
    (μKhat : Measure (PontryaginDual K)) (μK : Measure K) (μH : Measure H) :
    gwhHaarMeasure τ μKhat μK μH =
      SemidirectProduct.prodHaarMeasure (gwhTwist τ)
        (μKhat.prod (TauCeti.haarProb Circle)) (gTauHaarMeasure τ μK μH) := by rfl

/-- `gwhHaarMeasure` is a left Haar measure on $\mathbb{H}(G_\tau)$. -/
instance isHaarMeasure_gwhHaarMeasure [LocallyCompactSpace H]
    [SecondCountableTopology (PontryaginDual K)] [SecondCountableTopologyEither K H]
    [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)]
    [MeasurableSpace K] [BorelSpace K] [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace (GTau H K τ)] [BorelSpace (GTau H K τ)]
    [MeasurableSpace (GWHGroup H K τ)] [BorelSpace (GWHGroup H K τ)]
    (μKhat : Measure (PontryaginDual K)) [μKhat.IsHaarMeasure] [SigmaFinite μKhat]
    (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular] [SigmaFinite μK]
    (μH : Measure H) [μH.IsHaarMeasure] [SigmaFinite μH] :
    (gwhHaarMeasure τ μKhat μK μH).IsHaarMeasure :=
  SemidirectProduct.isHaarMeasure_prodHaarMeasure (gwhTwist τ)
    (μKhat.prod (TauCeti.haarProb Circle)) (gTauHaarMeasure τ μK μH)

/-- **Unweighted product Haar measure formula for $\mathbb{H}(G_\tau)$**: since
$\delta(\hat{\tau}_h) = \delta(\tau_h)^{-1}$ (`mulEquivHaarChar_dualAction`), the semidirect
product Haar measure `gwhHaarMeasure τ μKhat μK μH` equals the pushforward of the unweighted
product measure `(μKhat.prod (TauCeti.haarProb Circle)).prod (μK.prod μH)` along
`gwhHomeomorphProd.symm`, corresponding to
$d\mu_{\mathbb{H}(G_\tau)}(h, k, \omega, z) =
d\mu_H(h)\,d\mu_K(k)\,d\mu_{\widehat{K}}(\omega)\,d\mu_{\mathbb{T}}(z)$. -/
theorem gwhHaarMeasure_eq_map_prod
    [SecondCountableTopology (PontryaginDual K)] [SecondCountableTopologyEither K H]
    [T2Space K]
    [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)]
    [MeasurableSpace K] [BorelSpace K] [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace (GTau H K τ)] [BorelSpace (GTau H K τ)]
    [MeasurableSpace (GWHGroup H K τ)] [BorelSpace (GWHGroup H K τ)]
    (μKhat : Measure (PontryaginDual K))
    (μK : Measure K) [SigmaFinite μK]
    (μH : Measure H) [SigmaFinite μH] :
    gwhHaarMeasure τ μKhat μK μH =
      ((μKhat.prod (TauCeti.haarProb Circle)).prod (μK.prod μH)).map
        (gwhHomeomorphProd (τ := τ)).symm := by
  let ν₁ : Measure (PontryaginDual K × Circle) := μKhat.prod (TauCeti.haarProb Circle)
  let w : H → ℝ≥0 := fun h ↦
    mulEquivHaarChar (SemidirectProduct.continuousMulEquivOfContinuousAction τ h)
  let e₂ : K × H ≃ₜ GTau H K τ := (SemidirectProduct.homeomorphProd (φ := τ)).symm
  let e₁ : (PontryaginDual K × Circle) × GTau H K τ ≃ₜ GWHGroup H K τ :=
    (SemidirectProduct.homeomorphProd (φ := gwhTwist τ)).symm
  have hw_cont : Continuous w :=
    SemidirectProduct.continuous_mulEquivHaarChar_continuousMulEquivOfContinuousAction τ
  have hwinv_cont : Continuous (fun h : H ↦ (w h)⁻¹) :=
    hw_cont.inv₀ fun h ↦ (mulEquivHaarChar_pos _).ne'
  have hdens_eq :
      (gTauHaarMeasure τ μK μH).withDensity
          (fun x : GTau H K τ ↦
            (((mulEquivHaarChar
              (SemidirectProduct.continuousMulEquivOfContinuousAction (gwhTwist τ) x))⁻¹ :
              ℝ≥0) : ℝ≥0∞)) =
        (μK.prod μH).map e₂ := by
    have hweight : ∀ x : GTau H K τ,
        (((mulEquivHaarChar
          (SemidirectProduct.continuousMulEquivOfContinuousAction (gwhTwist τ) x))⁻¹ :
          ℝ≥0) : ℝ≥0∞) = (w x.right : ℝ≥0∞) := by
      intro x
      rw [mulEquivHaarChar_gwhTwist τ x, mulEquivHaarChar_dualAction τ x.right, inv_inv]
    simp_rw [hweight]
    rw [gTauHaarMeasure_def, SemidirectProduct.prodHaarMeasure_def]
    have hwd_map :
        ((μK.prod (μH.withDensity fun h : H ↦ (((w h)⁻¹ : ℝ≥0) : ℝ≥0∞))).map e₂).withDensity
            (fun x : GTau H K τ ↦ (w x.right : ℝ≥0∞)) =
          ((μK.prod (μH.withDensity fun h : H ↦ (((w h)⁻¹ : ℝ≥0) : ℝ≥0∞))).withDensity
            (fun p : K × H ↦ (w (e₂ p).right : ℝ≥0∞))).map e₂ := by
      ext S hS
      rw [withDensity_apply _ hS, Measure.map_apply e₂.continuous.measurable hS,
        withDensity_apply _ (e₂.continuous.measurable hS)]
      change ∫⁻ y in S, (ENNReal.ofNNReal ∘ w ∘ SemidirectProduct.right) y ∂_ = _
      rw [setLIntegral_map hS
        (measurable_coe_nnreal_ennreal.comp
          (hw_cont.comp SemidirectProduct.continuous_right).measurable)
        e₂.continuous.measurable]
      rfl
    rw [hwd_map]
    congr 1
    have hprod_wd :
        (μK.prod (μH.withDensity fun h : H ↦ (((w h)⁻¹ : ℝ≥0) : ℝ≥0∞))).withDensity
            (fun p : K × H ↦ (w (e₂ p).right : ℝ≥0∞)) =
          μK.prod ((μH.withDensity fun h : H ↦ (((w h)⁻¹ : ℝ≥0) : ℝ≥0∞)).withDensity
            (fun h : H ↦ (w h : ℝ≥0∞))) := by
      ext S hS
      have hw_meas : Measurable (fun p : K × H ↦ (w (e₂ p).right : ℝ≥0∞)) :=
        measurable_coe_nnreal_ennreal.comp
          (hw_cont.comp (SemidirectProduct.continuous_right.comp e₂.continuous)).measurable
      rw [withDensity_apply _ hS,
        ← lintegral_indicator hS (fun p : K × H ↦ (w (e₂ p).right : ℝ≥0∞)),
        lintegral_prod (S.indicator fun p : K × H ↦ (w (e₂ p).right : ℝ≥0∞))
          (hw_meas.indicator hS).aemeasurable,
        Measure.prod_apply hS]
      refine lintegral_congr fun k ↦ ?_
      have hsec : MeasurableSet (Prod.mk k ⁻¹' S) := measurable_prodMk_left hS
      have hrhs :
          (∫⁻ a : H, (Prod.mk k ⁻¹' S).indicator 1 a ∂
            (μH.withDensity fun h : H ↦ (((w h)⁻¹ : ℝ≥0) : ℝ≥0∞)).withDensity
              (fun h : H ↦ (w h : ℝ≥0∞))) =
            ∫⁻ h : H, (w h : ℝ≥0∞) * (Prod.mk k ⁻¹' S).indicator 1 h ∂
              (μH.withDensity fun h : H ↦ (((w h)⁻¹ : ℝ≥0) : ℝ≥0∞)) :=
        lintegral_withDensity_eq_lintegral_mul _
          (measurable_coe_nnreal_ennreal.comp hw_cont.measurable)
          (measurable_const.indicator hsec)
      rw [← lintegral_indicator_one hsec, hrhs]
      refine lintegral_congr fun h ↦ ?_
      have her : (e₂ (k, h)).right = h := SemidirectProduct.right_homeomorphProd_symm (k, h)
      by_cases hkh : (k, h) ∈ S
      · have hkh' : h ∈ Prod.mk k ⁻¹' S := hkh
        simp [hkh, hkh', her]
      · have hkh' : h ∉ Prod.mk k ⁻¹' S := hkh
        simp [hkh, hkh']
    rw [hprod_wd]
    congr 1
    change ((μH.withDensity (ENNReal.ofNNReal ∘ fun h ↦ (w h)⁻¹)).withDensity
      (ENNReal.ofNNReal ∘ w)) = μH
    rw [← withDensity_mul _
      (measurable_coe_nnreal_ennreal.comp hwinv_cont.measurable)
      (measurable_coe_nnreal_ennreal.comp hw_cont.measurable)]
    have hone :
        ((ENNReal.ofNNReal ∘ fun h : H ↦ (w h)⁻¹) * (ENNReal.ofNNReal ∘ w)) = 1 := by
      ext h
      change (((w h)⁻¹ : ℝ≥0) : ℝ≥0∞) * (w h : ℝ≥0∞) = 1
      rw [← ENNReal.coe_mul, inv_mul_cancel₀ (mulEquivHaarChar_pos _).ne', ENNReal.coe_one]
    rw [hone, withDensity_one]
  rw [gwhHaarMeasure_def, SemidirectProduct.prodHaarMeasure_def]
  change (ν₁.prod ((gTauHaarMeasure τ μK μH).withDensity _)).map e₁ = _
  rw [hdens_eq]
  have hprod_map : ν₁.prod ((μK.prod μH).map e₂) =
      (ν₁.prod (μK.prod μH)).map (Prod.map id e₂) := by
    conv_lhs => rw [← Measure.map_id (μ := ν₁)]
    exact Measure.map_prod_map ν₁ (μK.prod μH) measurable_id e₂.continuous.measurable
  rw [hprod_map, Measure.map_map e₁.continuous.measurable
    (measurable_id.prodMap e₂.continuous.measurable)]
  congr 1

/-- Pushforward form of `gwhHaarMeasure_eq_map_prod`: pushing `gwhHaarMeasure τ μKhat μK μH`
forward along `gwhHomeomorphProd` yields the unweighted product measure
`(μKhat.prod (TauCeti.haarProb Circle)).prod (μK.prod μH)`. -/
theorem map_gwhHomeomorphProd_gwhHaarMeasure
    [SecondCountableTopology (PontryaginDual K)] [SecondCountableTopologyEither K H]
    [T2Space K]
    [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)]
    [MeasurableSpace K] [BorelSpace K] [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace (GTau H K τ)] [BorelSpace (GTau H K τ)]
    [MeasurableSpace (GWHGroup H K τ)] [BorelSpace (GWHGroup H K τ)]
    (μKhat : Measure (PontryaginDual K))
    (μK : Measure K) [SigmaFinite μK]
    (μH : Measure H) [SigmaFinite μH] :
    (gwhHaarMeasure τ μKhat μK μH).map (gwhHomeomorphProd (τ := τ)) =
      (μKhat.prod (TauCeti.haarProb Circle)).prod (μK.prod μH) := by
  rw [gwhHaarMeasure_eq_map_prod τ μKhat μK μH,
    Measure.map_map (gwhHomeomorphProd (τ := τ)).continuous.measurable
      (gwhHomeomorphProd (τ := τ)).symm.continuous.measurable]
  have hid : (⇑(gwhHomeomorphProd (τ := τ)) ∘ ⇑(gwhHomeomorphProd (τ := τ)).symm) = id := by
    funext p; exact (gwhHomeomorphProd (τ := τ)).apply_symm_apply p
  rw [hid, Measure.map_id]

end GWHHaarMeasure

end Papers.arxiv_2102_08719
