module

/- Source paper provenance: Formalization adapted from Fatemeh Esmaeelzadeh,
"The square integrable representations on generalized Weyl-Heisenberg groups", arXiv:2102.08719
(arXiv:2102.08719v1, https://arxiv.org/abs/2102.08719), dedicated to the public domain under
CC0 1.0 Universal (https://creativecommons.org/publicdomain/zero/1.0/). -/

public import PaperLib.Analysis.Fourier.CompactCirclePlancherel
public import PaperLib.Analysis.Fourier.PontryaginPlancherel
public import PaperLib.MeasureTheory.Group.SemidirectProduct
public import Mathlib.MeasureTheory.Function.EssSup
public import Papers.arxiv_2102_08719.GroupStructure
public import Papers.arxiv_2102_08719.QuasiRegularRep
public import Papers.arxiv_2102_08719.SchrodingerRep

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact

/-!
# Wavelet Weight Function and Sharp Admissibility for the Quasi-Regular Representation

This module formalizes the Plancherel–Tonelli norm identity (Eq. (3.6)) and Theorem 3.6(ii)
for the quasi-regular representation `quasiRegularRep` of Section 3.2 of Fatemeh Esmaeelzadeh,
*The square integrable representations on generalized Weyl-Heisenberg groups*
(`arXiv:2102.08719v1`, `ssquar.int._GWH.tex`, lines 225–250),
together with the sharp essential-supremum admissibility criterion and an explicit counterexample
to the pointwise criterion stated in the source paper.

## Main declarations

- `Papers.«arxiv-2102.08719».quasiRegularWeight`: wavelet weight function on $K \times \mathbb{Z}$.
- `Papers.«arxiv-2102.08719».measurable_quasiRegularWeight`,
  `Papers.«arxiv-2102.08719».quasiRegularWeight_ae_eq_of_ae_eq`,
  `Papers.«arxiv-2102.08719».quasiRegularWeight_independent_of_rep`: measurability and
  representative independence of `quasiRegularWeight`.
- `Papers.«arxiv-2102.08719».lintegral_cwtQuasiRegular_sq_eq`: exact Plancherel–Tonelli
  norm identity for `cwtQuasiRegular` (Eq. (3.6)).
- `Papers.«arxiv-2102.08719».memLp_cwtQuasiRegular_iff_essSup_lt_top`,
  `Papers.«arxiv-2102.08719».isWaveletVector_quasiRegularRep_iff`,
  `Papers.«arxiv-2102.08719».memLp_cwtQuasiRegular_of_ae_le`,
  `Papers.«arxiv-2102.08719».isWaveletVector_quasiRegularRep_of_ae_le`: sharp
  essential-supremum repair of Theorem 3.6(ii).
- `Papers.«arxiv-2102.08719».counterexample_theorem_3_6_ii`,
  `Papers.«arxiv-2102.08719».exists_waveletVector_quasiRegularRep`: counterexample to the literal
  pointwise criterion of Theorem 3.6(ii) and non-vacuity witness for the sharp criterion.

## Source correspondence & formalization notes

- `ssquar.int._GWH.tex` lines 225–226 and 233–250:
  1. Line 238 writes $\delta_H^{-1}(h)$ instead of $\delta_H(h)$ for $\widehat{\psi \circ \theta}$
     and mixes domains; line 242 inherits this, and line 246 step 2 drops $\delta_H^{-1}(h)$ while
     step 1 correctly uses $d\mu_{\mathbb{H}(G_\tau)} = \delta_H^{-1}(h)\,d\mu_{\widehat{K}\times
     \mathbb{T}}\,d\mu_{G_\tau}$. The exact identity is `lintegral_cwtQuasiRegular_sq_eq`.
  2. Theorem 3.6(ii) (lines 225–226) leaves $(k', n') \in K \times \mathbb{Z}$ unquantified and
     pulls the weight outside the $(k', n')$-integral in line 247; `counterexample_theorem_3_6_ii`
     refutes the pointwise condition and `isWaveletVector_quasiRegularRep_iff` establishes the
     sharp essential-supremum characterization.
-/

public section

namespace Papers.arxiv_2102_08719

open Filter Function MeasureTheory MeasureTheory.Measure Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Pointwise PontryaginDual

private noncomputable abbrev qrBaseMeasure {K : Type*} [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [LocallyCompactSpace K] [T2Space K] [MeasurableSpace K]
    [BorelSpace K] [SecondCountableTopology K]
    [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)]
    (μK : Measure K) [μK.IsHaarMeasure] : Measure (PontryaginDual K × Circle) :=
  (PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle)

private noncomputable abbrev qrDualMeasure {K : Type*} [MeasurableSpace K] (μK : Measure K) :
    Measure (K × ℤ) :=
  μK.prod (Measure.count : Measure ℤ)

private noncomputable abbrev qrPlancherel {K : Type*} [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [LocallyCompactSpace K] [T2Space K] [MeasurableSpace K]
    [BorelSpace K] [SecondCountableTopology K] [MeasurableSpace (PontryaginDual K)]
    [BorelSpace (PontryaginDual K)] (μK : Measure K) [μK.IsHaarMeasure] :=
  PontryaginDual.prodCirclePlancherelEquiv μK

private lemma integrable_qr_char {K : Type*} [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [LocallyCompactSpace K] [T2Space K] [MeasurableSpace K]
    [BorelSpace K] [SecondCountableTopology K]
    [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)]
    (μK : Measure K) [μK.IsHaarMeasure] {g : PontryaginDual K × Circle → ℂ}
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) (k' : K) (n' : ℤ) :
    Integrable (fun q : PontryaginDual K × Circle ↦
      g q * star (q.1 k' : ℂ) * star ((q.2 ^ n' : Circle) : ℂ)) (qrBaseMeasure μK) :=
  (hg_cont.mul (continuous_star.comp (continuous_subtype_val.comp
    ((continuous_eval_const (F := K →ₜ* Circle) k').comp continuous_fst)))).mul
    (continuous_star.comp ((continuous_induced_dom : Continuous fun z : Circle ↦ (z : ℂ)).comp
      ((continuous_zpow (G := Circle) n').comp continuous_snd)))
    |>.integrable_of_hasCompactSupport hg_supp.mul_right.mul_right

private lemma measurable_enorm_sq_dualShear
    {H K : Type*} [Group H] [TopologicalSpace H] [ContinuousInv H]
    [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K]
    (τ : H →* MulAut K) [SemidirectProduct.ContinuousAction τ]
    [MeasurableSpace (GTau H K τ)] [BorelSpace (GTau H K τ)]
    {g : K × ℤ → ℂ} (hg : Measurable g) :
    Measurable fun q : GTau H K τ × (K × ℤ) ↦ ‖g (dualShear τ q.1 q.2)‖ₑ ^ (2 : ℝ) :=
  (hg.comp (measurable_dualShear_prod τ)).eNorm.pow_const (2 : ℝ)

private lemma measurable_enorm_sq_dualShear_left
    {H K : Type*} [Group H] [TopologicalSpace H] [ContinuousInv H]
    [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
    [MeasurableSpace K] [BorelSpace K]
    (τ : H →* MulAut K) [SemidirectProduct.ContinuousAction τ]
    [MeasurableSpace (GTau H K τ)] [BorelSpace (GTau H K τ)]
    {g : K × ℤ → ℂ} (hg : Measurable g) (p : K × ℤ) :
    Measurable fun x : GTau H K τ ↦ ‖g (dualShear τ x p)‖ₑ ^ (2 : ℝ) :=
  (hg.comp ((continuous_dualShear_prod τ).comp
    (continuous_id.prodMk continuous_const)).measurable).eNorm.pow_const (2 : ℝ)

/-! ### 1. Wavelet Weight Function and Exact Plancherel–Tonelli Identity (Eq. (3.6)) -/

section WaveletNormIdentity

variable {H K : Type*} [Group H] [TopologicalSpace H]
  [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
  [T2Space K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)]
  (τ : H →* MulAut K) [SemidirectProduct.ContinuousAction τ]
  [MeasurableSpace H] [MeasurableSpace (GTau H K τ)]
  (μK : Measure K) [μK.IsHaarMeasure] (μH : Measure H)

private noncomputable def qrDualRep (ψ : Lp ℂ 2 (qrBaseMeasure μK)) : K × ℤ → ℂ :=
  (Lp.aestronglyMeasurable (qrPlancherel μK ψ)).mk (qrPlancherel μK ψ)

private lemma measurable_qrDualRep (ψ : Lp ℂ 2 (qrBaseMeasure μK)) :
    Measurable (qrDualRep μK ψ) :=
  (Lp.aestronglyMeasurable (qrPlancherel μK ψ)).stronglyMeasurable_mk.measurable

private lemma coeFn_ae_eq_qrDualRep (ψ : Lp ℂ 2 (qrBaseMeasure μK)) :
    (⇑(qrPlancherel μK ψ) : K × ℤ → ℂ) =ᵐ[qrDualMeasure μK] qrDualRep μK ψ :=
  (Lp.aestronglyMeasurable (qrPlancherel μK ψ)).ae_eq_mk

/-- Exact wavelet admissibility weight on $K \times \mathbb{Z}$ for $\psi \in L^2(\widehat{K}
\times \mathbb{T})$:
`quasiRegularWeight τ μK μH ψ (k', n') = ∫⁻ x : G_τ, ‖\hat{ψ}(τ_{h⁻¹}(k' k^{n'}), n')‖ₑ^2 ∂μ_{G_τ}`,
evaluated via a canonical measurable representative of $\hat{\psi}$. -/
noncomputable def quasiRegularWeight
    (ψ : Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle)))
    (p : K × ℤ) : ℝ≥0∞ :=
  ∫⁻ x : GTau H K τ, ‖qrDualRep μK ψ (τ x.right⁻¹ (p.1 * x.left ^ p.2), p.2)‖ₑ ^ (2 : ℝ)
    ∂(gTauHaarMeasure τ μK μH)

/-- Definitional unfolding of `quasiRegularWeight`. -/
theorem quasiRegularWeight_def
    (ψ : Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle))) :
    quasiRegularWeight τ μK μH ψ = fun p ↦ ∫⁻ x : GTau H K τ,
      ‖((Lp.aestronglyMeasurable (PontryaginDual.prodCirclePlancherelEquiv μK ψ)).mk
        (PontryaginDual.prodCirclePlancherelEquiv μK ψ))
        (τ x.right⁻¹ (p.1 * x.left ^ p.2), p.2)‖ₑ ^ (2 : ℝ) ∂(gTauHaarMeasure τ μK μH) := by rfl

/-- Evaluation of `quasiRegularWeight` at `(k', n') ∈ K × ℤ`. -/
@[simp]
theorem quasiRegularWeight_apply
    (ψ : Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle))) (p : K × ℤ) :
    quasiRegularWeight τ μK μH ψ p = ∫⁻ x : GTau H K τ,
      ‖((Lp.aestronglyMeasurable (PontryaginDual.prodCirclePlancherelEquiv μK ψ)).mk
        (PontryaginDual.prodCirclePlancherelEquiv μK ψ))
        (τ x.right⁻¹ (p.1 * x.left ^ p.2), p.2)‖ₑ ^ (2 : ℝ) ∂(gTauHaarMeasure τ μK μH) := by rfl

private lemma quasiRegularWeight_eq_dualShear (ψ : Lp ℂ 2 (qrBaseMeasure μK)) (p : K × ℤ) :
    quasiRegularWeight τ μK μH ψ p =
      ∫⁻ x : GTau H K τ, ‖qrDualRep μK ψ (dualShear τ x p)‖ₑ ^ (2 : ℝ)
        ∂(gTauHaarMeasure τ μK μH) := by
  simp only [quasiRegularWeight, dualShear_apply]

/-- Measurability of `quasiRegularWeight τ μK μH ψ` on `K × ℤ`. -/
theorem measurable_quasiRegularWeight
    [IsTopologicalGroup H] [BorelSpace H] [BorelSpace (GTau H K τ)] [SigmaFinite μH]
    (ψ : Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle))) :
    Measurable (quasiRegularWeight τ μK μH ψ) := by
  rw [show quasiRegularWeight τ μK μH ψ = fun y ↦ ∫⁻ x : GTau H K τ,
    ‖qrDualRep μK ψ (dualShear τ x y)‖ₑ ^ (2 : ℝ) ∂(gTauHaarMeasure τ μK μH) from
    funext fun y ↦ quasiRegularWeight_eq_dualShear τ μK μH ψ y]
  exact (measurable_enorm_sq_dualShear τ (measurable_qrDualRep μK ψ)).lintegral_prod_left'

/-- Any measurable representative `g` of `prodCirclePlancherelEquiv μK ψ` produces
`μK × Measure.count`-a.e. the same `GTau`-integral as `quasiRegularWeight τ μK μH ψ`. -/
theorem quasiRegularWeight_ae_eq_of_ae_eq
    [IsTopologicalGroup H] [BorelSpace H] [BorelSpace (GTau H K τ)] [SigmaFinite μH]
    (ψ : Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle)))
    {g : K × ℤ → ℂ} (hg : Measurable g)
    (hge : g =ᵐ[μK.prod (Measure.count : Measure ℤ)]
      (⇑(PontryaginDual.prodCirclePlancherelEquiv μK ψ) : K × ℤ → ℂ)) :
    (fun p : K × ℤ ↦ ∫⁻ x : GTau H K τ,
        ‖g (τ x.right⁻¹ (p.1 * x.left ^ p.2), p.2)‖ₑ ^ (2 : ℝ) ∂(gTauHaarMeasure τ μK μH)) =ᵐ[
      μK.prod (Measure.count : Measure ℤ)] quasiRegularWeight τ μK μH ψ := by
  let N : Set (K × ℤ) := {q | g q ≠ qrDualRep μK ψ q}
  have hNm : MeasurableSet N := (measurableSet_eq_fun hg (measurable_qrDualRep μK ψ)).compl
  have h1m : Measurable (N.indicator (1 : K × ℤ → ℝ≥0∞)) := measurable_const.indicator hNm
  have hm_swap : Measurable (Function.uncurry fun (p : K × ℤ) (x : GTau H K τ) ↦
      N.indicator (1 : K × ℤ → ℝ≥0∞) (dualShear τ x p)) :=
    h1m.comp ((measurable_dualShear_prod τ).comp measurable_swap)
  have hswap : ∫⁻ p : K × ℤ, (∫⁻ x : GTau H K τ, N.indicator (1 : K × ℤ → ℝ≥0∞)
      (dualShear τ x p) ∂(gTauHaarMeasure τ μK μH)) ∂(qrDualMeasure μK) = 0 := by
    rw [lintegral_lintegral_swap hm_swap.aemeasurable]
    refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun x ↦ ?_)
    change ∫⁻ p : K × ℤ, N.indicator (1 : K × ℤ → ℝ≥0∞) (dualShear τ x p) ∂(qrDualMeasure μK) = 0
    rw [lintegral_comp_dualShear τ μK x h1m, lintegral_indicator_one hNm,
      ae_iff.mp (hge.trans (coeFn_ae_eq_qrDualRep μK ψ)), mul_zero]
  filter_upwards [(lintegral_eq_zero_iff
    (hm_swap.lintegral_prod_right' (ν := gTauHaarMeasure τ μK μH))).mp hswap] with p hp
  rw [quasiRegularWeight_eq_dualShear]
  refine lintegral_congr_ae (((lintegral_eq_zero_iff (h1m.comp
    ((continuous_dualShear_prod τ).comp (continuous_id.prodMk continuous_const)).measurable)).mp
    hp).mono fun x hx ↦ ?_)
  have heq : g (dualShear τ x p) = qrDualRep μK ψ (dualShear τ x p) := by
    by_contra hne
    dsimp only [Function.comp_apply, Pi.zero_apply, id_eq] at hx
    rw [Set.indicator_of_mem (show dualShear τ x p ∈ N from hne)] at hx
    exact one_ne_zero hx
  dsimp only; rw [← dualShear_apply τ x p, heq]

/-- Independence of `quasiRegularWeight` and its essential supremum from the choice of
measurable representative of `prodCirclePlancherelEquiv μK ψ`. -/
theorem quasiRegularWeight_independent_of_rep
    [IsTopologicalGroup H] [BorelSpace H] [BorelSpace (GTau H K τ)] [SigmaFinite μH]
    (ψ : Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle)))
    {g₁ g₂ : K × ℤ → ℂ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (h₁ : g₁ =ᵐ[μK.prod (Measure.count : Measure ℤ)]
      (⇑(PontryaginDual.prodCirclePlancherelEquiv μK ψ) : K × ℤ → ℂ))
    (h₂ : g₂ =ᵐ[μK.prod (Measure.count : Measure ℤ)]
      (⇑(PontryaginDual.prodCirclePlancherelEquiv μK ψ) : K × ℤ → ℂ)) :
    let w₁ : K × ℤ → ℝ≥0∞ := fun p ↦ ∫⁻ x : GTau H K τ,
      ‖g₁ (τ x.right⁻¹ (p.1 * x.left ^ p.2), p.2)‖ₑ ^ (2 : ℝ) ∂(gTauHaarMeasure τ μK μH)
    let w₂ : K × ℤ → ℝ≥0∞ := fun p ↦ ∫⁻ x : GTau H K τ,
      ‖g₂ (τ x.right⁻¹ (p.1 * x.left ^ p.2), p.2)‖ₑ ^ (2 : ℝ) ∂(gTauHaarMeasure τ μK μH)
    w₁ =ᵐ[μK.prod (Measure.count : Measure ℤ)] w₂ ∧
      essSup w₁ (μK.prod (Measure.count : Measure ℤ)) =
        essSup w₂ (μK.prod (Measure.count : Measure ℤ)) := by
  intro w₁ w₂
  have hae : w₁ =ᵐ[qrDualMeasure μK] w₂ :=
    (quasiRegularWeight_ae_eq_of_ae_eq τ μK μH ψ hg₁ h₁).trans
      (quasiRegularWeight_ae_eq_of_ae_eq τ μK μH ψ hg₂ h₂).symm
  exact ⟨hae, essSup_congr_ae hae⟩

/-- **Exact Plancherel–Tonelli wavelet-norm identity** on $\mathbb{H}(G_\tau)$ (correcting
lines 245–247 of `ssquar.int._GWH.tex`):
`∫⁻ x, ‖W_ψ f(x)‖ₑ^2 ∂μ_{H(G_τ)} = ∫⁻ p, ‖\hat{f}(p)‖ₑ^2 * quasiRegularWeight τ μK μH ψ p`. -/
theorem lintegral_cwtQuasiRegular_sq_eq
    [IsTopologicalGroup H] [BorelSpace H] [BorelSpace (GTau H K τ)]
    [MeasurableSpace (GWHGroup H K τ)] [BorelSpace (GWHGroup H K τ)] [SigmaFinite μH]
    (ψ f : Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle))) :
    ∫⁻ x : GWHGroup H K τ, ‖cwtQuasiRegular τ μK ψ f x‖ₑ ^ (2 : ℝ)
        ∂(gwhHaarMeasure τ (PontryaginDual.dualMeasure μK) μK μH) =
      ∫⁻ p : K × ℤ, ‖(⇑(PontryaginDual.prodCirclePlancherelEquiv μK f) : K × ℤ → ℂ) p‖ₑ
        ^ (2 : ℝ) * quasiRegularWeight τ μK μH ψ p ∂(μK.prod (Measure.count : Measure ℤ)) := by
  have hcwt_meas : Measurable fun x : GWHGroup H K τ ↦ ‖cwtQuasiRegular τ μK ψ f x‖ₑ ^ (2 : ℝ) :=
    (continuous_cwtQuasiRegular τ μK ψ f).eNorm.measurable.pow_const (2 : ℝ)
  have hprod_meas : Measurable fun r : (PontryaginDual K × Circle) × (K × H) ↦
      ‖cwtQuasiRegular τ μK ψ f ((gwhHomeomorphProd (τ := τ)).symm r)‖ₑ ^ (2 : ℝ) :=
    hcwt_meas.comp (gwhHomeomorphProd (τ := τ)).symm.continuous.measurable
  rw [gwhHaarMeasure_eq_map_prod,
    lintegral_map hcwt_meas (gwhHomeomorphProd (τ := τ)).symm.continuous.measurable,
    lintegral_prod_symm _ hprod_meas.aemeasurable,
    lintegral_prod_symm _ hprod_meas.lintegral_prod_left'.aemeasurable]
  simp_rw [gwhHomeomorphProd_symm_apply]
  have hjoint_meas : Measurable fun q : GTau H K τ × (K × ℤ) ↦
      ‖qrDualRep μK f q.2‖ₑ ^ (2 : ℝ) * ‖qrDualRep μK ψ (dualShear τ q.1 q.2)‖ₑ ^ (2 : ℝ) :=
    (((measurable_qrDualRep μK f).comp measurable_snd).eNorm.pow_const (2 : ℝ)).mul
      (measurable_enorm_sq_dualShear τ (measurable_qrDualRep μK ψ))
  have hfib (h : H) (k : K) :
      (∫⁻ q : PontryaginDual K × Circle,
          ‖cwtQuasiRegular τ μK ψ f (mkGWH h k q.1 q.2)‖ₑ ^ (2 : ℝ) ∂(qrBaseMeasure μK)) =
        (∫⁻ p : K × ℤ, ‖qrDualRep μK f p‖ₑ ^ (2 : ℝ) *
          ‖qrDualRep μK ψ (dualShear τ ⟨k, h⟩ p)‖ₑ ^ (2 : ℝ) ∂(qrDualMeasure μK)) *
          ((deltaH τ h : ℝ≥0) : ℝ≥0∞) := by
    rw [lintegral_cwtQuasiRegular_fiber τ μK h k ψ f]
    have htw_ae : (fun p : K × ℤ ↦
        ‖(⇑(qrPlancherel μK (twistPullback τ μK ⟨k, h⟩ ψ)) : K × ℤ → ℂ) p‖ₑ ^ (2 : ℝ)) =ᵐ[
          qrDualMeasure μK] fun p ↦ ((deltaH τ h : ℝ≥0) : ℝ≥0∞) ^ (2 : ℝ) *
          ‖qrDualRep μK ψ (dualShear τ ⟨k, h⟩ p)‖ₑ ^ (2 : ℝ) := by
      filter_upwards [coeFn_plancherel_twistPullback τ μK ⟨k, h⟩ ψ,
        (quasiMeasurePreserving_dualShear τ μK ⟨k, h⟩).ae_eq_comp
          (coeFn_ae_eq_qrDualRep μK ψ)] with p hp1 hp2
      dsimp only [Function.comp_apply] at hp2
      rw [hp1, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
        ← dualShear_apply τ ⟨k, h⟩ p, hp2, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
    have hinner_eq : (∫⁻ p : K × ℤ, ‖(⇑(qrPlancherel μK f) : K × ℤ → ℂ) p‖ₑ ^ (2 : ℝ) *
        ‖(⇑(qrPlancherel μK (twistPullback τ μK ⟨k, h⟩ ψ)) : K × ℤ → ℂ) p‖ₑ ^ (2 : ℝ)
        ∂(qrDualMeasure μK)) = ((deltaH τ h : ℝ≥0) : ℝ≥0∞) ^ (2 : ℝ) *
        ∫⁻ p : K × ℤ, ‖qrDualRep μK f p‖ₑ ^ (2 : ℝ) *
          ‖qrDualRep μK ψ (dualShear τ ⟨k, h⟩ p)‖ₑ ^ (2 : ℝ) ∂(qrDualMeasure μK) := by
      rw [← lintegral_const_mul' (((deltaH τ h : ℝ≥0) : ℝ≥0∞) ^ (2 : ℝ))
        (fun p : K × ℤ ↦ ‖qrDualRep μK f p‖ₑ ^ (2 : ℝ) *
          ‖qrDualRep μK ψ (dualShear τ ⟨k, h⟩ p)‖ₑ ^ (2 : ℝ))
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.coe_ne_top).ne]
      exact lintegral_congr_ae (by
        filter_upwards [coeFn_ae_eq_qrDualRep μK f, htw_ae] with p hfp htp; rw [hfp, htp]; ring)
    rw [hinner_eq, ← mul_assoc, ENNReal.rpow_two, sq, ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr (Units.ne_zero _)) ENNReal.coe_ne_top,
      one_mul, mul_comm]
  simp_rw [hfib]
  have hFm : Measurable fun x : GTau H K τ ↦ ∫⁻ p : K × ℤ, ‖qrDualRep μK f p‖ₑ ^ (2 : ℝ) *
      ‖qrDualRep μK ψ (dualShear τ x p)‖ₑ ^ (2 : ℝ) ∂(qrDualMeasure μK) :=
    hjoint_meas.lintegral_prod_right' (ν := qrDualMeasure μK)
  have hgtau : (∫⁻ h : H, ∫⁻ k : K, (∫⁻ p : K × ℤ, ‖qrDualRep μK f p‖ₑ ^ (2 : ℝ) *
        ‖qrDualRep μK ψ (dualShear τ ⟨k, h⟩ p)‖ₑ ^ (2 : ℝ) ∂(qrDualMeasure μK)) *
        ((deltaH τ h : ℝ≥0) : ℝ≥0∞) ∂μK ∂μH) =
      ∫⁻ x : GTau H K τ, ∫⁻ p : K × ℤ, ‖qrDualRep μK f p‖ₑ ^ (2 : ℝ) *
        ‖qrDualRep μK ψ (dualShear τ x p)‖ₑ ^ (2 : ℝ) ∂(qrDualMeasure μK)
        ∂(gTauHaarMeasure τ μK μH) := by
    rw [gTauHaarMeasure_def, SemidirectProduct.lintegral_prodHaarMeasure τ μK μH hFm]
    refine lintegral_congr fun h ↦ ?_; rw [← val_deltaH_apply τ h]
    exact lintegral_mul_const _ (hFm.comp
      (SemidirectProduct.continuous_mk continuous_id (continuous_const (y := h))).measurable)
  rw [hgtau, lintegral_lintegral_swap hjoint_meas.aemeasurable]
  refine lintegral_congr_ae ((coeFn_ae_eq_qrDualRep μK f).mono fun p hp ↦ ?_)
  dsimp only; rw [hp, quasiRegularWeight_eq_dualShear]
  exact lintegral_const_mul _ (measurable_enorm_sq_dualShear_left τ (measurable_qrDualRep μK ψ) p)

end WaveletNormIdentity

/-! ### 2. Sharp `essSup` Theorem 3.6(ii), Counterexample, and Non-Vacuity -/

section WaveletCharacterization

private lemma lintegral_enorm_sq_lt_top_iff {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℂ} (hf : AEStronglyMeasurable f ν) :
    (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂ν) < ⊤ ↔ MemLp f 2 ν := by
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num)
    ENNReal.ofNat_ne_top hf, ENNReal.toReal_ofNat]

private lemma exists_memLp_lintegral_mul_eq_top {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [SigmaFinite ν] {w : α → ℝ≥0∞} (hw : Measurable w)
    (hw_top : essSup w ν = ⊤) :
    ∃ g : α → ℂ, MemLp g 2 ν ∧ ∫⁻ p, ‖g p‖ₑ ^ (2 : ℝ) * w p ∂ν = ⊤ := by
  have hstep (m : ℕ) : ∃ E : Set α, MeasurableSet E ∧
      E ⊆ {p | (2 : ℝ≥0∞) ^ m < w p} ∧ 0 < ν E ∧ ν E < ⊤ := by
    have hgt : 0 < ν {p | (2 : ℝ≥0∞) ^ m < w p} := pos_iff_ne_zero.mpr fun h0 ↦
      (ENNReal.pow_lt_top (by norm_num : (2 : ℝ≥0∞) < ⊤)).ne_top <| top_unique <|
        hw_top ▸ essSup_le_of_ae_le _ (ae_iff.mpr (by simpa [not_le] using h0))
    obtain ⟨n, hne⟩ : ∃ n : ℕ, ν ({p | (2 : ℝ≥0∞) ^ m < w p} ∩ spanningSets ν n) ≠ 0 := by
      by_contra hall; push Not at hall
      refine hgt.ne' (measure_mono_null (fun p hp ↦ ?_) (measure_iUnion_null hall))
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (iUnion_spanningSets ν ▸ Set.mem_univ p)
      exact Set.mem_iUnion.mpr ⟨n, hp, hn⟩
    exact ⟨_, (hw measurableSet_Ioi).inter (measurableSet_spanningSets ν n), Set.inter_subset_left,
      pos_iff_ne_zero.mpr hne,
      (measure_mono Set.inter_subset_right).trans_lt (measure_spanningSets_lt_top ν n)⟩
  choose E hEm hEs hEp hEt using hstep
  let c (m : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ m * (ν (E m))⁻¹
  let h : α → ℝ≥0∞ := fun p ↦ ∑' m : ℕ, (E m).indicator (fun _ ↦ c m) p
  have hhm : Measurable h := Measurable.tsum fun m ↦ measurable_const.indicator (hEm m)
  have hh_int : ∫⁻ p, h p ∂ν = 2 := by
    rw [lintegral_tsum fun m ↦ (measurable_const.indicator (hEm m)).aemeasurable]
    simp_rw [lintegral_indicator (hEm _), setLIntegral_const, c, mul_assoc,
      ENNReal.inv_mul_cancel (hEp _).ne' (hEt _).ne, mul_one, ENNReal.tsum_geometric_two]
  let g : α → ℂ := fun p ↦ (Real.sqrt (h p).toReal : ℂ)
  have hgm : Measurable g := Complex.continuous_ofReal.measurable.comp
    (Real.continuous_sqrt.measurable.comp hhm.ennreal_toReal)
  have hg_ae : (fun p ↦ ‖g p‖ₑ ^ (2 : ℝ)) =ᵐ[ν] h := by
    filter_upwards [ae_lt_top hhm (by rw [hh_int]; exact ENNReal.ofNat_ne_top)] with p hp
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num), Real.rpow_two,
      Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hp.ne]
  refine ⟨g, (lintegral_enorm_sq_lt_top_iff hgm.aestronglyMeasurable).mp <| by
    rw [lintegral_congr_ae hg_ae, hh_int]; exact ENNReal.ofNat_lt_top, top_unique ?_⟩
  calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, (1 : ℝ≥0∞) := (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
    _ = ∑' m : ℕ, ∫⁻ p, (E m).indicator (fun _ ↦ (ν (E m))⁻¹) p ∂ν := tsum_congr fun m ↦ by
      rw [lintegral_indicator (hEm m), setLIntegral_const,
        ENNReal.inv_mul_cancel (hEp m).ne' (hEt m).ne]
    _ = ∫⁻ p, ∑' m : ℕ, (E m).indicator (fun _ ↦ (ν (E m))⁻¹) p ∂ν :=
      (lintegral_tsum fun m ↦ (measurable_const.indicator (hEm m)).aemeasurable).symm
    _ ≤ ∫⁻ p, h p * w p ∂ν := lintegral_mono fun p ↦ by
      dsimp only [h]; rw [← ENNReal.tsum_mul_right]; refine tsum_le_tsum fun m ↦ ?_
      by_cases hp : p ∈ E m
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
        calc (ν (E m))⁻¹ = c m * (2 : ℝ≥0∞) ^ m := by
              dsimp only [c]; rw [mul_right_comm, ← mul_pow,
                ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, one_mul]
          _ ≤ c m * w p := mul_le_mul_of_nonneg_left (hEs m hp).le bot_le
      · simp [hp]
    _ = ∫⁻ p, ‖g p‖ₑ ^ (2 : ℝ) * w p ∂ν :=
      lintegral_congr_ae (hg_ae.symm.mono fun p hp ↦ by dsimp only; rw [hp])

section SharpTheorem36

variable {H K : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
  [T2Space K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)]
  (τ : H →* MulAut K) [SemidirectProduct.ContinuousAction τ]
  [MeasurableSpace H] [BorelSpace H] [MeasurableSpace (GTau H K τ)] [BorelSpace (GTau H K τ)]
  [MeasurableSpace (GWHGroup H K τ)] [BorelSpace (GWHGroup H K τ)]
  (μK : Measure K) [μK.IsHaarMeasure] (μH : Measure H) [SigmaFinite μH]

/-- **Sharp essential-supremum repair of Theorem 3.6(ii)** (`ssquar.int._GWH.tex`, lines 225–226):
$\psi \in L^2(\widehat{K} \times \mathbb{T})$ satisfies $W_\psi f \in L^2(\mathbb{H}(G_\tau))$
for all $f \in L^2(\widehat{K} \times \mathbb{T})$ if and only if `quasiRegularWeight τ μK μH ψ`
is essentially bounded on $(K \times \mathbb{Z}, \mu_K \times \mathrm{count})$. -/
theorem memLp_cwtQuasiRegular_iff_essSup_lt_top
    (ψ : Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle))) :
    (∀ f : Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle)),
      MemLp (cwtQuasiRegular τ μK ψ f) 2
        (gwhHaarMeasure τ (PontryaginDual.dualMeasure μK) μK μH)) ↔
      essSup (quasiRegularWeight τ μK μH ψ) (μK.prod (Measure.count : Measure ℤ)) < ⊤ := by
  constructor
  · intro hmem; by_contra hnot
    obtain ⟨g, hg_mem, hg_top⟩ := exists_memLp_lintegral_mul_eq_top (qrDualMeasure μK)
      (measurable_quasiRegularWeight τ μK μH ψ) (top_le_iff.mp (le_of_not_gt hnot))
    let f : Lp ℂ 2 (qrBaseMeasure μK) := (qrPlancherel μK).symm (hg_mem.toLp g)
    have hf_ae : (⇑(qrPlancherel μK f) : K × ℤ → ℂ) =ᵐ[qrDualMeasure μK] g := by
      dsimp only [f]; rw [LinearIsometryEquiv.apply_symm_apply]; exact hg_mem.coeFn_toLp
    have hcwt_top : ∫⁻ x : GWHGroup H K τ, ‖cwtQuasiRegular τ μK ψ f x‖ₑ ^ (2 : ℝ)
        ∂(gwhHaarMeasure τ (PontryaginDual.dualMeasure μK) μK μH) = ⊤ := by
      rw [lintegral_cwtQuasiRegular_sq_eq τ μK μH ψ f, ← hg_top]
      exact lintegral_congr_ae (hf_ae.mono fun p hp ↦ by
        dsimp only; rw [show (⇑(PontryaginDual.prodCirclePlancherelEquiv μK f) : K × ℤ → ℂ) p =
          g p from hp])
    exact lt_irrefl (⊤ : ℝ≥0∞) <| hcwt_top ▸
      (lintegral_enorm_sq_lt_top_iff (continuous_cwtQuasiRegular τ μK ψ f).aestronglyMeasurable).mpr
        (hmem f)
  · intro hess f
    rw [← lintegral_enorm_sq_lt_top_iff (continuous_cwtQuasiRegular τ μK ψ f).aestronglyMeasurable,
      lintegral_cwtQuasiRegular_sq_eq τ μK μH ψ f]
    have hf_fin : (∫⁻ p : K × ℤ, ‖(⇑(qrPlancherel μK f) : K × ℤ → ℂ) p‖ₑ ^ (2 : ℝ)
        ∂(qrDualMeasure μK)) < ⊤ :=
      (lintegral_enorm_sq_lt_top_iff (Lp.aestronglyMeasurable _)).mpr (Lp.memLp _)
    calc ∫⁻ p : K × ℤ, ‖(⇑(qrPlancherel μK f) : K × ℤ → ℂ) p‖ₑ ^ (2 : ℝ) *
          quasiRegularWeight τ μK μH ψ p ∂(qrDualMeasure μK)
        ≤ ∫⁻ p : K × ℤ, ‖(⇑(qrPlancherel μK f) : K × ℤ → ℂ) p‖ₑ ^ (2 : ℝ) *
            essSup (quasiRegularWeight τ μK μH ψ) (qrDualMeasure μK) ∂(qrDualMeasure μK) :=
          lintegral_mono_ae ((ENNReal.ae_le_essSup _).mono fun _ hp ↦
            mul_le_mul_of_nonneg_left hp bot_le)
      _ = (∫⁻ p : K × ℤ, ‖(⇑(qrPlancherel μK f) : K × ℤ → ℂ) p‖ₑ ^ (2 : ℝ) ∂(qrDualMeasure μK)) *
            essSup (quasiRegularWeight τ μK μH ψ) (qrDualMeasure μK) :=
          lintegral_mul_const' _ _ hess.ne
      _ < ⊤ := ENNReal.mul_lt_top hf_fin hess

/-- **Wavelet-vector characterization for `quasiRegularRep`**: $\psi \in L^2(\widehat{K}
\times \mathbb{T})$ satisfies `IsWaveletVector (quasiRegularRep τ μK) μ_{H(G_τ)} ψ` if and only
if $\psi \ne 0$ and `essSup (quasiRegularWeight τ μK μH ψ) (μK.prod Measure.count) < ⊤`. -/
theorem isWaveletVector_quasiRegularRep_iff
    (ψ : Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle))) :
    IsWaveletVector (quasiRegularRep τ μK)
        (gwhHaarMeasure τ (PontryaginDual.dualMeasure μK) μK μH) ψ ↔
      ψ ≠ 0 ∧
        essSup (quasiRegularWeight τ μK μH ψ) (μK.prod (Measure.count : Measure ℤ)) < ⊤ := by
  rw [isWaveletVector_def]
  simp_rw [← cwtQuasiRegular_def]
  exact and_congr_right fun _ ↦ memLp_cwtQuasiRegular_iff_essSup_lt_top τ μK μH ψ

/-- Sufficient boundedness corollary of `memLp_cwtQuasiRegular_iff_essSup_lt_top`: if
`quasiRegularWeight τ μK μH ψ` is `μK × Measure.count`-a.e. bounded by some finite constant `C`,
then all wavelet matrix coefficients $W_\psi f$ lie in $L^2(\mathbb{H}(G_\tau))$. -/
theorem memLp_cwtQuasiRegular_of_ae_le
    (ψ : Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle)))
    {C : ℝ≥0∞} (hC_top : C < ⊤)
    (hC_ae : ∀ᵐ p ∂(μK.prod (Measure.count : Measure ℤ)),
      quasiRegularWeight τ μK μH ψ p ≤ C) :
    ∀ f : Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle)),
      MemLp (cwtQuasiRegular τ μK ψ f) 2
        (gwhHaarMeasure τ (PontryaginDual.dualMeasure μK) μK μH) :=
  (memLp_cwtQuasiRegular_iff_essSup_lt_top τ μK μH ψ).mpr
    ((essSup_le_of_ae_le C hC_ae).trans_lt hC_top)

/-- Sufficient `IsWaveletVector` corollary when $\psi \ne 0$ and `quasiRegularWeight τ μK μH ψ`
is `μK × Measure.count`-a.e. bounded by a finite constant `C`. -/
theorem isWaveletVector_quasiRegularRep_of_ae_le
    {ψ : Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle))}
    (hψ : ψ ≠ 0) {C : ℝ≥0∞} (hC_top : C < ⊤)
    (hC_ae : ∀ᵐ p ∂(μK.prod (Measure.count : Measure ℤ)),
      quasiRegularWeight τ μK μH ψ p ≤ C) :
    IsWaveletVector (quasiRegularRep τ μK)
      (gwhHaarMeasure τ (PontryaginDual.dualMeasure μK) μK μH) ψ :=
  (isWaveletVector_quasiRegularRep_iff τ μK μH ψ).mpr
    ⟨hψ, (essSup_le_of_ae_le C hC_ae).trans_lt hC_top⟩

end SharpTheorem36

private lemma integral_circle_zpow (k : ℤ) :
    ∫ t : Circle, ((t ^ k : Circle) : ℂ) ∂TauCeti.haarProb Circle = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp
  · let w : Circle := Circle.exp (Real.pi / (k : ℝ))
    have hwk : w ^ k ≠ 1 := by
      dsimp only [w]; rw [← Circle.exp_intCast_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hk)]
      exact Circle.exp_pi_ne_one
    have hsub : (((w ^ k : Circle) : ℂ) - 1) *
        ∫ t : Circle, ((t ^ k : Circle) : ℂ) ∂TauCeti.haarProb Circle = 0 := by
      have hs := integral_mul_left_eq_self (μ := TauCeti.haarProb Circle)
        (fun t : Circle ↦ ((t ^ k : Circle) : ℂ)) w
      have hm : (∫ t : Circle, (((w * t) ^ k : Circle) : ℂ) ∂TauCeti.haarProb Circle) =
          ((w ^ k : Circle) : ℂ) *
            ∫ t : Circle, ((t ^ k : Circle) : ℂ) ∂TauCeti.haarProb Circle := by
        simp_rw [mul_zpow, Circle.coe_mul, integral_const_mul]
      linear_combination hm.symm.trans hs
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr fun hc ↦ hwk (Circle.ext hc))

private lemma ae_fst_of_ae_prod_count {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SigmaFinite μ] {P : α × ℤ → Prop} (h : ∀ᵐ p ∂(μ.prod (Measure.count : Measure ℤ)), P p)
    (n : ℤ) : ∀ᵐ a ∂μ, P (a, n) := by
  have hae := Measure.ae_ae_of_ae_prod <| h.filter_mono
    (Measure.measurePreserving_swap (μ := (Measure.count : Measure ℤ))
      (ν := μ)).quasiMeasurePreserving.tendsto_ae
  by_contra hnot
  simpa using measure_mono_null (fun _ (hm : _ ∈ ({n} : Set ℤ)) ↦ hm ▸ hnot) (ae_iff.mp hae)

private lemma exists_modeVec
    {K : Type*} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
    [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)]
    (μK : Measure K) [μK.IsHaarMeasure] (m : ℤ) :
    ∃ ψ : Lp ℂ 2 (qrBaseMeasure μK), ψ ≠ 0 ∧
      ∀ᵐ p ∂(qrDualMeasure μK), p.2 ≠ m → (⇑(qrPlancherel μK ψ) : K × ℤ → ℂ) p = 0 := by
  obtain ⟨g₀, hg₀_supp, _, hg₀_one⟩ := exists_continuous_nonneg_pos (1 : PontryaginDual K)
  let φ : PontryaginDual K × Circle → ℂ := fun q ↦ (g₀ q.1 : ℂ) * ((q.2 ^ m : Circle) : ℂ)
  have hφ_cont : Continuous φ := (Complex.continuous_ofReal.comp
    (g₀.continuous.comp continuous_fst)).mul ((continuous_induced_dom :
      Continuous fun z : Circle ↦ (z : ℂ)).comp ((continuous_zpow (G := Circle) m).comp
        continuous_snd))
  have hφ_supp : HasCompactSupport φ := HasCompactSupport.of_support_subset_isCompact
    (hg₀_supp.isCompact.prod isCompact_univ) fun q hq ↦
      ⟨subset_tsupport g₀ fun h0 ↦ hq (by simp [φ, h0]), Set.mem_univ _⟩
  have hφ_mem : MemLp φ 2 (qrBaseMeasure μK) := hφ_cont.memLp_of_hasCompactSupport hφ_supp
  refine ⟨hφ_mem.toLp φ, fun h0 ↦ ?_, ?_⟩
  · have hφ0 : φ =ᵐ[qrBaseMeasure μK] 0 := hφ_mem.coeFn_toLp.symm.trans (h0 ▸ Lp.coeFn_zero _ _ _)
    obtain ⟨O₁, O₂, hO₁, hO₂, h1₁, h1₂, hsub⟩ := isOpen_prod_iff.mp
      (isOpen_ne_fun hφ_cont (continuous_const (y := (0 : ℂ)))) 1 1
      (by simp only [φ, Set.mem_ofPred_eq, Circle.coe_one, one_zpow, mul_one, ne_eq,
        Complex.ofReal_eq_zero]; exact hg₀_one)
    have hpos : 0 < (PontryaginDual.dualMeasure μK) O₁ * (TauCeti.haarProb Circle) O₂ :=
      ENNReal.mul_pos (hO₁.measure_pos _ ⟨1, h1₁⟩).ne' (hO₂.measure_pos _ ⟨1, h1₂⟩).ne'
    rw [← Measure.prod_prod] at hpos; exact hpos.ne' (measure_mono_null hsub (ae_iff.mp hφ0))
  · filter_upwards [PontryaginDual.coeFn_prodCirclePlancherelEquiv_toLp μK
      (hφ_cont.integrable_of_hasCompactSupport hφ_supp) hφ_mem] with ⟨k', n'⟩ hp hnm
    rw [hp, integral_prod _ (integrable_qr_char μK hφ_cont hφ_supp k' n')]
    have hinner (ξ : PontryaginDual K) : (∫ t : Circle, φ (ξ, t) * star (ξ k' : ℂ) *
        star ((t ^ n' : Circle) : ℂ) ∂TauCeti.haarProb Circle) = 0 := by
      have hpt : (fun t : Circle ↦ φ (ξ, t) * star (ξ k' : ℂ) * star ((t ^ n' : Circle) : ℂ)) =
          fun t ↦ ((g₀ ξ : ℂ) * star (ξ k' : ℂ)) * ((t ^ (m - n') : Circle) : ℂ) :=
        funext fun t ↦ by
          simp only [φ, RCLike.star_def, ← Circle.coe_inv_eq_conj, ← zpow_neg, sub_eq_add_neg,
            zpow_add, Circle.coe_mul]; ring
      rw [hpt, integral_const_mul, integral_circle_zpow (m - n'),
        ite_eq_right_iff.mpr fun h ↦ (sub_ne_zero.mpr hnm.symm h).elim, mul_zero]
    simp_rw [hinner, integral_zero]

private lemma ae_mode_zero_of_ne
    {K : Type*} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
    [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)]
    (μK : Measure K) [μK.IsHaarMeasure] {ψ : Lp ℂ 2 (qrBaseMeasure μK)} {m n' : ℤ} (hnm : n' ≠ m)
    (hψ : ∀ᵐ p ∂(qrDualMeasure μK), p.2 ≠ m → (⇑(qrPlancherel μK ψ) : K × ℤ → ℂ) p = 0) :
    ∀ᵐ u ∂μK, qrDualRep μK ψ (u, n') = 0 :=
  (ae_fst_of_ae_prod_count (coeFn_ae_eq_qrDualRep μK ψ).symm n').mp <|
    (ae_fst_of_ae_prod_count hψ n').mono fun _ h1 h2 ↦ h2.trans (h1 hnm)

private noncomputable def zpowScaleMulEquiv (n : ℤ) (hn : n ≠ 0) :
    Multiplicative (Fin 1 → ℝ) ≃ₜ* Multiplicative (Fin 1 → ℝ) where
  toFun k := k ^ n; invFun k := Multiplicative.ofAdd fun i ↦ (n : ℝ)⁻¹ * Multiplicative.toAdd k i
  left_inv k := Multiplicative.toAdd.injective <| funext fun i ↦ by
    simp [toAdd_zpow, zsmul_eq_mul, inv_mul_cancel_left₀ ((Int.cast_ne_zero (α := ℝ)).mpr hn)]
  right_inv k := Multiplicative.toAdd.injective <| funext fun i ↦ by
    simp [toAdd_zpow, zsmul_eq_mul, mul_inv_cancel_left₀ ((Int.cast_ne_zero (α := ℝ)).mpr hn)]
  map_mul' _ _ := mul_zpow _ _ n; continuous_toFun := continuous_zpow n
  continuous_invFun := continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)

private lemma lintegral_gTau_unit_trivial
    {K : Type*} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
    [MeasurableSpace K] [BorelSpace K]
    (τ : Unit →* MulAut K) [SemidirectProduct.ContinuousAction τ]
    [MeasurableSpace (GTau Unit K τ)] [BorelSpace (GTau Unit K τ)]
    (μK : Measure K) [SigmaFinite μK] {F : GTau Unit K τ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x : GTau Unit K τ, F x ∂(gTauHaarMeasure τ μK (Measure.count : Measure Unit)) =
      ∫⁻ k : K, F ⟨k, ()⟩ ∂μK := by
  rw [gTauHaarMeasure_def, SemidirectProduct.lintegral_prodHaarMeasure τ μK Measure.count hF,
    lintegral_count]
  have h1 (h : Unit) : (∫⁻ k : K, F ⟨k, h⟩ ∂μK) *
      (((mulEquivHaarChar (SemidirectProduct.continuousMulEquivOfContinuousAction τ h))⁻¹ : ℝ≥0) :
        ℝ≥0∞) = ∫⁻ k : K, F ⟨k, ()⟩ ∂μK := by
    cases h; rw [SemidirectProduct.mulEquivHaarChar_eq_one_of_compactSpace_right τ (), inv_one,
      ENNReal.coe_one, mul_one]
  simp_rw [h1]; exact tsum_eq_single () fun h hh ↦ (hh (Subsingleton.elim h ())).elim

private lemma counterexample_unit
    {K : Type*} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
    [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)]
    (τ : Unit →* MulAut K) [SemidirectProduct.ContinuousAction τ]
    [MeasurableSpace (GTau Unit K τ)] [BorelSpace (GTau Unit K τ)]
    [MeasurableSpace (GWHGroup Unit K τ)] [BorelSpace (GWHGroup Unit K τ)]
    (μK : Measure K) [μK.IsHaarMeasure] (hμK_univ : μK Set.univ = ⊤)
    (hqmp_pow : ∀ n' : ℤ, n' ≠ 0 → QuasiMeasurePreserving (fun k : K ↦ k ^ n') μK μK) :
    let μH : Measure Unit := (Measure.count : Measure Unit)
    ∃ ψ : Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle)),
      ψ ≠ 0 ∧
      (∀ p : K × ℤ, p.2 ≠ 0 → quasiRegularWeight τ μK μH ψ p = 0) ∧
      quasiRegularWeight τ μK μH ψ (1, 1) = 0 ∧
      ∫⁻ x : GWHGroup Unit K τ, ‖cwtQuasiRegular τ μK ψ ψ x‖ₑ ^ (2 : ℝ)
        ∂(gwhHaarMeasure τ (PontryaginDual.dualMeasure μK) μK μH) = ⊤ ∧
      ¬ MemLp (cwtQuasiRegular τ μK ψ ψ) 2
        (gwhHaarMeasure τ (PontryaginDual.dualMeasure μK) μK μH) ∧
      ¬ IsWaveletVector (quasiRegularRep τ μK)
        (gwhHaarMeasure τ (PontryaginDual.dualMeasure μK) μK μH) ψ := by
  let μH : Measure Unit := (Measure.count : Measure Unit)
  obtain ⟨ψ, hψ_ne, hψ_zero⟩ := exists_modeVec μK 0
  have hτ_unit : τ ()⁻¹ = 1 := by rw [show (() : Unit)⁻¹ = 1 from rfl, map_one]
  have hqrw_zero (p : K × ℤ) (hp : p.2 ≠ 0) : quasiRegularWeight τ μK μH ψ p = 0 := by
    rw [quasiRegularWeight_eq_dualShear, lintegral_gTau_unit_trivial τ μK
      (measurable_enorm_sq_dualShear_left τ (measurable_qrDualRep μK ψ) _)]
    have hqmp : QuasiMeasurePreserving (fun k : K ↦ p.1 * k ^ p.2) μK μK :=
      (measurePreserving_mul_left μK p.1).quasiMeasurePreserving.comp (hqmp_pow p.2 hp)
    refine lintegral_eq_zero_of_ae_eq_zero
      ((hqmp.ae_eq_comp (ae_mode_zero_of_ne μK hp hψ_zero)).mono fun k hk ↦ ?_)
    dsimp only [Function.comp_apply] at hk; dsimp only
    rw [dualShear_apply, hτ_unit, MulAut.one_apply, hk, eNorm_zero,
      ENNReal.zero_rpow_of_pos (by norm_num)]; rfl
  let A : Set K := {k' : K | qrDualRep μK ψ (k', 0) ≠ 0}
  have hAm : MeasurableSet A := ((measurable_qrDualRep μK ψ).comp
    (measurable_id.prodMk measurable_const) (measurableSet_singleton 0)).compl
  have hAne : μK A ≠ 0 := fun hA0 ↦ hψ_ne <| (qrPlancherel μK).injective <| (Lp.ext <| by
    have hSm : MeasurableSet {p : K × ℤ | qrDualRep μK ψ p ≠ 0} :=
      (measurableSet_eq_fun (measurable_qrDualRep μK ψ) (measurable_const (a := (0 : ℂ)))).compl
    have hS0 : qrDualMeasure μK {p : K × ℤ | qrDualRep μK ψ p ≠ 0} = 0 := by
      dsimp only [qrDualMeasure]
      rw [Measure.prod_apply_symm hSm]
      refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun n' ↦ ?_)
      by_cases hn : n' = 0
      · subst hn; exact hA0
      · exact ae_iff.mp (ae_mode_zero_of_ne μK hn hψ_zero)
    filter_upwards [coeFn_ae_eq_qrDualRep μK ψ, ae_iff.mpr hS0,
      Lp.coeFn_zero ℂ 2 (qrDualMeasure μK)] with p h1 h2 h3
    exact h1.trans (h2.trans h3.symm)).trans (map_zero _).symm
  have hcwt_top : ∫⁻ x : GWHGroup Unit K τ, ‖cwtQuasiRegular τ μK ψ ψ x‖ₑ ^ (2 : ℝ)
      ∂(gwhHaarMeasure τ (PontryaginDual.dualMeasure μK) μK μH) = ⊤ := by
    rw [lintegral_cwtQuasiRegular_sq_eq τ μK μH ψ ψ]; refine top_unique ?_
    calc (⊤ : ℝ≥0∞) = ⊤ * μK A := (ENNReal.top_mul hAne).symm
      _ = ∫⁻ k' : K, A.indicator (fun _ ↦ (⊤ : ℝ≥0∞)) k' ∂μK := by
        rw [lintegral_indicator hAm, setLIntegral_const]
      _ ≤ ∫⁻ k' : K, ‖qrDualRep μK ψ (k', 0)‖ₑ ^ (2 : ℝ) *
            quasiRegularWeight τ μK μH ψ (k', 0) ∂μK := lintegral_mono fun k' ↦ by
          by_cases hk' : k' ∈ A
          · rw [Set.indicator_of_mem hk']
            have hnz : ‖qrDualRep μK ψ (k', 0)‖ₑ ^ (2 : ℝ) ≠ 0 := by
              rw [ne_eq, ENNReal.rpow_eq_zero_iff]; rintro (⟨h0, _⟩ | ⟨_, hneg⟩)
              · exact hk' (eNorm_eq_zero.mp h0)
              · norm_num at hneg
            have hw0 : quasiRegularWeight τ μK μH ψ (k', 0) = ⊤ := by
              rw [quasiRegularWeight_eq_dualShear, lintegral_gTau_unit_trivial τ μK
                (measurable_enorm_sq_dualShear_left τ (measurable_qrDualRep μK ψ) _)]
              simp_rw [dualShear_apply, hτ_unit, MulAut.one_apply, zpow_zero, mul_one,
                lintegral_const, hμK_univ, ENNReal.mul_top hnz]
            rw [hw0, ENNReal.mul_top hnz]
          · simp [hk']
      _ ≤ ∫⁻ n' : ℤ, ∫⁻ k' : K, ‖qrDualRep μK ψ (k', n')‖ₑ ^ (2 : ℝ) *
            quasiRegularWeight τ μK μH ψ (k', n') ∂μK ∂Measure.count := by
          rw [lintegral_count]
          exact le_tsum (fun n' : ℤ ↦ ∫⁻ k' : K, ‖qrDualRep μK ψ (k', n')‖ₑ ^ (2 : ℝ) *
            quasiRegularWeight τ μK μH ψ (k', n') ∂μK) 0
      _ = ∫⁻ p : K × ℤ, ‖(⇑(qrPlancherel μK ψ) : K × ℤ → ℂ) p‖ₑ ^ (2 : ℝ) *
            quasiRegularWeight τ μK μH ψ p ∂(qrDualMeasure μK) := by
          dsimp only [qrDualMeasure]
          rw [← lintegral_prod_symm' (fun p : K × ℤ ↦ ‖qrDualRep μK ψ p‖ₑ ^ (2 : ℝ) *
              quasiRegularWeight τ μK μH ψ p)
            (((measurable_qrDualRep μK ψ).eNorm.pow_const _).mul
              (measurable_quasiRegularWeight τ μK μH ψ))]
          exact lintegral_congr_ae ((coeFn_ae_eq_qrDualRep μK ψ).mono fun p hp ↦ by
            dsimp only; rw [hp])
  have hnot_mem : ¬ MemLp (cwtQuasiRegular τ μK ψ ψ) 2
      (gwhHaarMeasure τ (PontryaginDual.dualMeasure μK) μK μH) := fun hmem ↦
    lt_irrefl ⊤ <| hcwt_top ▸
      (lintegral_enorm_sq_lt_top_iff
        (continuous_cwtQuasiRegular τ μK ψ ψ).aestronglyMeasurable).mpr hmem
  refine ⟨ψ, hψ_ne, hqrw_zero, hqrw_zero (1, 1) one_ne_zero, hcwt_top, hnot_mem, fun hwv ↦ ?_⟩
  rw [isWaveletVector_def] at hwv
  have hmem := hwv.2 ψ
  simp_rw [← cwtQuasiRegular_def] at hmem
  exact hnot_mem hmem

private lemma exists_waveletVector_unit
    {K : Type*} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
    [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)]
    (τ : Unit →* MulAut K) [SemidirectProduct.ContinuousAction τ]
    [MeasurableSpace (GTau Unit K τ)] [BorelSpace (GTau Unit K τ)]
    [MeasurableSpace (GWHGroup Unit K τ)] [BorelSpace (GWHGroup Unit K τ)]
    (μK : Measure K) [μK.IsHaarMeasure] :
    let μH : Measure Unit := (Measure.count : Measure Unit)
    ∃ ψ₀ : Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle)),
      ψ₀ ≠ 0 ∧
      essSup (quasiRegularWeight τ μK μH ψ₀) (μK.prod (Measure.count : Measure ℤ)) < ⊤ ∧
      (∀ f : Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle)),
        MemLp (cwtQuasiRegular τ μK ψ₀ f) 2
          (gwhHaarMeasure τ (PontryaginDual.dualMeasure μK) μK μH)) ∧
      IsWaveletVector (quasiRegularRep τ μK)
        (gwhHaarMeasure τ (PontryaginDual.dualMeasure μK) μK μH) ψ₀ := by
  let μH : Measure Unit := (Measure.count : Measure Unit)
  obtain ⟨ψ₀, hψ₀_ne, hψ₀_zero⟩ := exists_modeVec μK 1
  have hτ_unit : τ ()⁻¹ = 1 := by rw [show (() : Unit)⁻¹ = 1 from rfl, map_one]
  let gRep : K × ℤ → ℂ := fun p ↦ if p.2 = 1 then qrDualRep μK ψ₀ p else 0
  have hgRep_meas : Measurable gRep := Measurable.ite
    (measurable_snd (measurableSet_singleton (1 : ℤ))) (measurable_qrDualRep μK ψ₀) measurable_const
  have hgRep_ae : gRep =ᵐ[qrDualMeasure μK] (⇑(qrPlancherel μK ψ₀) : K × ℤ → ℂ) := by
    filter_upwards [coeFn_ae_eq_qrDualRep μK ψ₀, hψ₀_zero] with p hp1 hp2
    by_cases h : p.2 = 1
    · simp [gRep, h, hp1]
    · simp [gRep, h, hp2 h]
  let C : ℝ≥0∞ :=
    ∫⁻ q : K × ℤ, ‖(⇑(qrPlancherel μK ψ₀) : K × ℤ → ℂ) q‖ₑ ^ (2 : ℝ) ∂(qrDualMeasure μK)
  have hw_ae : quasiRegularWeight τ μK μH ψ₀ ≤ᵐ[qrDualMeasure μK] fun _ ↦ C := by
    filter_upwards [(quasiRegularWeight_ae_eq_of_ae_eq τ μK μH ψ₀ hgRep_meas hgRep_ae).symm]
      with ⟨k', n'⟩ hkp
    rw [hkp]
    simp_rw [← dualShear_apply τ _ (k', n')]
    rw [lintegral_gTau_unit_trivial τ μK (measurable_enorm_sq_dualShear_left τ hgRep_meas _)]
    by_cases hn : n' = 1
    · subst hn
      rw [show (fun k : K ↦ ‖gRep (dualShear τ ⟨k, ()⟩ (k', 1))‖ₑ ^ (2 : ℝ)) =
          fun k ↦ ‖qrDualRep μK ψ₀ (k' * k, 1)‖ₑ ^ (2 : ℝ) from funext fun k ↦ by
            rw [dualShear_apply, hτ_unit, MulAut.one_apply, zpow_one]; simp [gRep],
        lintegral_mul_left_eq_self (fun u : K ↦ ‖qrDualRep μK ψ₀ (u, 1)‖ₑ ^ (2 : ℝ)) k']
      calc (∫⁻ u : K, ‖qrDualRep μK ψ₀ (u, 1)‖ₑ ^ (2 : ℝ) ∂μK)
          ≤ ∫⁻ n : ℤ, ∫⁻ u : K, ‖qrDualRep μK ψ₀ (u, n)‖ₑ ^ (2 : ℝ) ∂μK ∂Measure.count := by
            rw [lintegral_count]
            exact le_tsum (fun n : ℤ ↦ ∫⁻ u : K, ‖qrDualRep μK ψ₀ (u, n)‖ₑ ^ (2 : ℝ) ∂μK) 1
        _ = C := by
            dsimp only [C, qrDualMeasure]
            rw [← lintegral_prod_symm' (fun q : K × ℤ ↦ ‖qrDualRep μK ψ₀ q‖ₑ ^ (2 : ℝ))
              ((measurable_qrDualRep μK ψ₀).eNorm.pow_const (2 : ℝ))]
            exact lintegral_congr_ae ((coeFn_ae_eq_qrDualRep μK ψ₀).symm.mono fun q hq ↦ by
              dsimp only; rw [hq])
    · have h0 (k : K) : gRep (dualShear τ ⟨k, ()⟩ (k', n')) = 0 := by
        rw [dualShear_apply]; dsimp only [gRep]; simp [hn]
      simp_rw [h0, eNorm_zero, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2),
        lintegral_zero, zero_le]
  have hess : essSup (quasiRegularWeight τ μK μH ψ₀) (qrDualMeasure μK) < ⊤ :=
    (essSup_le_of_ae_le C hw_ae).trans_lt
      ((lintegral_enorm_sq_lt_top_iff (Lp.aestronglyMeasurable _)).mpr (Lp.memLp _))
  exact ⟨ψ₀, hψ₀_ne, hess, (memLp_cwtQuasiRegular_iff_essSup_lt_top τ μK μH ψ₀).mpr hess,
    (isWaveletVector_quasiRegularRep_iff τ μK μH ψ₀).mpr ⟨hψ₀_ne, hess⟩⟩

/-- **Counterexample to the pointwise statement of Theorem 3.6(ii)** (`ssquar.int._GWH.tex`,
lines 225–226 and 245–247): on $H = \mathrm{Unit}$ and $K = \mathbb{R}$ with trivial action, the
nonzero product function $\psi(\xi, t) = g(\xi) \cdot 1$ satisfies
`quasiRegularWeight ... ψ p = 0 < ⊤` for every $p = (k', n') \in K \times \mathbb{Z}$ with
$n' \ne 0$ (in particular at $(1, 1)$), yet `W_ψ ψ` has infinite $L^2$-norm and $\psi$ is not
a wavelet vector for `quasiRegularRep`. -/
theorem counterexample_theorem_3_6_ii :
    let _ : MeasurableSpace (Multiplicative (Fin 1 → ℝ)) := borel _
    have _ : BorelSpace (Multiplicative (Fin 1 → ℝ)) := ⟨rfl⟩
    let _ : MeasurableSpace (PontryaginDual (Multiplicative (Fin 1 → ℝ))) := borel _
    have _ : BorelSpace (PontryaginDual (Multiplicative (Fin 1 → ℝ))) := ⟨rfl⟩
    let τ : Unit →* MulAut (Multiplicative (Fin 1 → ℝ)) := 1
    let _ : MeasurableSpace (GTau Unit (Multiplicative (Fin 1 → ℝ)) τ) := borel _
    have _ : BorelSpace (GTau Unit (Multiplicative (Fin 1 → ℝ)) τ) := ⟨rfl⟩
    let _ : MeasurableSpace (GWHGroup Unit (Multiplicative (Fin 1 → ℝ)) τ) := borel _
    have _ : BorelSpace (GWHGroup Unit (Multiplicative (Fin 1 → ℝ)) τ) := ⟨rfl⟩
    let μK : Measure (Multiplicative (Fin 1 → ℝ)) :=
      (volume : Measure (Fin 1 → ℝ)).map (PontryaginDual.toMultiplicativeHomeomorph (Fin 1 → ℝ))
    have _ : μK.IsHaarMeasure :=
      PontryaginDual.isHaarMeasure_map_ofAdd (volume : Measure (Fin 1 → ℝ))
    let μH : Measure Unit := (Measure.count : Measure Unit)
    ∃ ψ : Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle)),
      ψ ≠ 0 ∧
      (∀ p : Multiplicative (Fin 1 → ℝ) × ℤ, p.2 ≠ 0 →
        quasiRegularWeight τ μK μH ψ p = 0) ∧
      quasiRegularWeight τ μK μH ψ (1, 1) = 0 ∧
      ∫⁻ x : GWHGroup Unit (Multiplicative (Fin 1 → ℝ)) τ,
        ‖cwtQuasiRegular τ μK ψ ψ x‖ₑ ^ (2 : ℝ)
        ∂(gwhHaarMeasure τ (PontryaginDual.dualMeasure μK) μK μH) = ⊤ ∧
      ¬ MemLp (cwtQuasiRegular τ μK ψ ψ) 2
        (gwhHaarMeasure τ (PontryaginDual.dualMeasure μK) μK μH) ∧
      ¬ IsWaveletVector (quasiRegularRep τ μK)
        (gwhHaarMeasure τ (PontryaginDual.dualMeasure μK) μK μH) ψ := by
  intro _ _ _ _ τ _ _ _ _ μK _ μH
  have _ : μK.Regular :=
    Measure.Regular.map (PontryaginDual.toMultiplicativeHomeomorph (Fin 1 → ℝ))
  have hμK_univ : μK Set.univ = ⊤ := by
    rw [Measure.map_apply
      (PontryaginDual.toMultiplicativeHomeomorph (Fin 1 → ℝ)).continuous.measurable
      MeasurableSet.univ, Set.preimage_univ]
    change (Measure.pi fun _ : Fin 1 ↦ (volume : Measure ℝ)) Set.univ = ⊤
    rw [Measure.pi_univ]; simp
  refine counterexample_unit τ μK hμK_univ fun n' hn' ↦
    ⟨(continuous_zpow n').measurable.aemeasurable, ?_⟩
  have hmap := MeasureTheory.map_mulEquiv_eq_smul μK (zpowScaleMulEquiv n' hn')
  change μK.map (fun k : Multiplicative (Fin 1 → ℝ) ↦ k ^ n') = _ at hmap
  rw [hmap]; exact Measure.smul_absolutelyContinuous

/-- **Non-vacuity of the repaired Theorem 3.6(ii)**: on the same carrier $H = \mathrm{Unit}$ and
$K = \mathbb{R}$, the vector $\psi_0(\xi, t) = g(\xi) t$ supported at frequency mode $n' = 1$ is
nonzero, has `essSup (quasiRegularWeight ... ψ₀) ... < ⊤`, and is an admissible wavelet vector for
`quasiRegularRep`. -/
theorem exists_waveletVector_quasiRegularRep :
    let _ : MeasurableSpace (Multiplicative (Fin 1 → ℝ)) := borel _
    have _ : BorelSpace (Multiplicative (Fin 1 → ℝ)) := ⟨rfl⟩
    let _ : MeasurableSpace (PontryaginDual (Multiplicative (Fin 1 → ℝ))) := borel _
    have _ : BorelSpace (PontryaginDual (Multiplicative (Fin 1 → ℝ))) := ⟨rfl⟩
    let τ : Unit →* MulAut (Multiplicative (Fin 1 → ℝ)) := 1
    let _ : MeasurableSpace (GTau Unit (Multiplicative (Fin 1 → ℝ)) τ) := borel _
    have _ : BorelSpace (GTau Unit (Multiplicative (Fin 1 → ℝ)) τ) := ⟨rfl⟩
    let _ : MeasurableSpace (GWHGroup Unit (Multiplicative (Fin 1 → ℝ)) τ) := borel _
    have _ : BorelSpace (GWHGroup Unit (Multiplicative (Fin 1 → ℝ)) τ) := ⟨rfl⟩
    let μK : Measure (Multiplicative (Fin 1 → ℝ)) :=
      (volume : Measure (Fin 1 → ℝ)).map (PontryaginDual.toMultiplicativeHomeomorph (Fin 1 → ℝ))
    have _ : μK.IsHaarMeasure :=
      PontryaginDual.isHaarMeasure_map_ofAdd (volume : Measure (Fin 1 → ℝ))
    let μH : Measure Unit := (Measure.count : Measure Unit)
    ∃ ψ₀ : Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle)),
      ψ₀ ≠ 0 ∧
      essSup (quasiRegularWeight τ μK μH ψ₀) (μK.prod (Measure.count : Measure ℤ)) < ⊤ ∧
      (∀ f : Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle)),
        MemLp (cwtQuasiRegular τ μK ψ₀ f) 2
          (gwhHaarMeasure τ (PontryaginDual.dualMeasure μK) μK μH)) ∧
      IsWaveletVector (quasiRegularRep τ μK)
        (gwhHaarMeasure τ (PontryaginDual.dualMeasure μK) μK μH) ψ₀ := by
  intro _ _ _ _ τ _ _ _ _ μK _ μH
  exact exists_waveletVector_unit τ μK

end WaveletCharacterization

end Papers.arxiv_2102_08719
