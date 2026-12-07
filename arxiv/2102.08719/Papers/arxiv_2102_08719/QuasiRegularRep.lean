module

/- Source paper provenance: Formalization adapted from Fatemeh Esmaeelzadeh,
"The square integrable representations on generalized Weyl-Heisenberg groups", arXiv:2102.08719
(arXiv:2102.08719v1, https://arxiv.org/abs/2102.08719), dedicated to the public domain under
CC0 1.0 Universal (https://creativecommons.org/publicdomain/zero/1.0/). -/

public import PaperLib.Analysis.Fourier.CompactCirclePlancherel
public import PaperLib.Analysis.Fourier.PontryaginPlancherel
public import PaperLib.MeasureTheory.Group.SemidirectProduct
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2102_08719.GroupStructure

import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact

/-!
# Quasi-Regular Representation on Generalized Weyl–Heisenberg Groups

This module formalizes the quasi-regular representation $\rho$, its Plancherel intertwining
formula (Eq. (3.5)), the continuous wavelet transform $W_\psi$, Theorem 3.6(i), and the
fiberwise Plancherel norm identity (Eq. (3.6)) in Section 3.2 of Fatemeh Esmaeelzadeh,
*The square integrable representations on generalized Weyl-Heisenberg groups*
(`arXiv:2102.08719v1`, `ssquar.int._GWH.tex`, lines 200–243).
The wavelet weight function and sharp admissibility characterization of Theorem 3.6(ii) appear in
`Papers.«arxiv-2102.08719».QuasiRegularWeight`.

## Main declarations

- `Papers.«arxiv-2102.08719».twistPullback`,
  `Papers.«arxiv-2102.08719».quasiRegularLIE`,
  `Papers.«arxiv-2102.08719».quasiRegularRep`,
  `Papers.«arxiv-2102.08719».continuous_quasiRegularRep_apply`:
  the strongly continuous unitary quasi-regular representation $\rho$ of $\mathbb{H}(G_\tau)$ on
  $L^2(\widehat{K} \times \mathbb{T})$.
- `Papers.«arxiv-2102.08719».dualShear`,
  `Papers.«arxiv-2102.08719».coeFn_plancherel_twistPullback`,
  `Papers.«arxiv-2102.08719».coeFn_plancherel_quasiRegularRep`:
  dual shear automorphism and Plancherel intertwining formulas (Eq. (3.5)).
- `Papers.«arxiv-2102.08719».cwtQuasiRegular`,
  `Papers.«arxiv-2102.08719».cwtQuasiRegular_eq_integral`,
  `Papers.«arxiv-2102.08719».lintegral_cwtQuasiRegular_fiber`:
  continuous wavelet transform for $\rho$, Theorem 3.6(i), and fiberwise Plancherel identity
  (Eq. (3.6)).

## Source correspondence & formalization notes

- `ssquar.int._GWH.tex` lines 200–243:
  - Lines 201–211 (Eq. (3.4)): `quasiRegularRep`, `coeFn_quasiRegularRep_apply`,
    `continuous_quasiRegularRep_apply`.
  - Lines 212–219 (Eq. (3.5)): `twistPullback`, `coeFn_plancherel_twistPullback`,
    `coeFn_plancherel_quasiRegularRep`.
  - Lines 221–232 (Theorem 3.6(i)): `cwtQuasiRegular`, `cwtQuasiRegular_eq_integral`.
  - Lines 233–243 (Eq. (3.6)): `lintegral_cwtQuasiRegular_fiber`.
- Line 238 writes $\widehat{(\psi \circ \theta)}(k', n') = \delta_H^{-1}(h)\,\hat{\psi}(k', n')
  \circ \theta_{(h,k)^{-1}}$, mixing domains and inverting $\delta_H(h)$; the exact identity is
  `coeFn_plancherel_twistPullback`.
-/

public section

namespace Papers.arxiv_2102_08719

open Filter Function MeasureTheory MeasureTheory.Measure Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Pointwise PontryaginDual

private lemma eLpNorm_comp_eq_smul {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {φ : X → X} (hφ : Measurable φ) {c : ℝ≥0} (hc : c ≠ 0) (hmap : ν.map φ = (c : ℝ≥0∞) • ν)
    {g : X → ℂ} (hg : AEStronglyMeasurable g ν) :
    eLpNorm (fun x ↦ g (φ x)) 2 ν = (c : ℝ≥0∞) ^ (1 / 2 : ℝ) * eLpNorm g 2 ν := by
  have hg' : AEStronglyMeasurable g (ν.map φ) := by rw [hmap]; exact hg.smul_measure _
  change eLpNorm (g ∘ φ) 2 ν = _
  rw [eLpNorm_comp_measurePreserving hg' (hφ.measurePreserving ν), hmap,
    eLpNorm_smul_measure_of_ne_zero (ENNReal.coe_ne_zero.mpr hc)]; simp [smul_eq_mul]

private lemma memLp_comp_eq_smul {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {φ : X → X} (hφ : Measurable φ) {c : ℝ≥0} (hc : c ≠ 0) (hmap : ν.map φ = (c : ℝ≥0∞) • ν)
    (f : Lp ℂ 2 ν) : MemLp (fun x ↦ (f : X → ℂ) (φ x)) 2 ν := by
  rw [memLp_iff, eLpNorm_comp_eq_smul hφ hc hmap (Lp.aestronglyMeasurable f)]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.coe_ne_top)
    (Lp.memLp f).eLpNorm_lt_top

private noncomputable def compScaleCLM {X : Type*} [MeasurableSpace X] (ν : Measure X)
    {φ : X → X} (hφ : Measurable φ) {c : ℝ≥0} (hc : c ≠ 0) (hmap : ν.map φ = (c : ℝ≥0∞) • ν) :
    Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  let m := memLp_comp_eq_smul hφ hc hmap
  let qmp : QuasiMeasurePreserving φ ν ν :=
    ⟨hφ.aemeasurable, by rw [hmap]; exact Measure.smul_absolutelyContinuous⟩
  LinearMap.mkContinuous
    { toFun := fun f ↦ (m f).toLp _
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [(m (f + g)).coeFn_toLp, Lp.coeFn_add ((m f).toLp _) ((m g).toLp _),
          (m f).coeFn_toLp, (m g).coeFn_toLp, qmp.ae_eq_comp (Lp.coeFn_add f g).symm]
          with x h1 h2 h3 h4 h5; rw [h1, h2, Pi.add_apply, h3, h4]; exact h5.symm
      map_smul' := fun r f ↦ Lp.ext <| by
        filter_upwards [(m (r • f)).coeFn_toLp, Lp.coeFn_smul r ((m f).toLp _),
          (m f).coeFn_toLp, qmp.ae_eq_comp (Lp.coeFn_smul r f).symm] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]; exact h4.symm }
    ((c : ℝ) ^ (1 / 2 : ℝ)) fun f ↦ le_of_eq <| by
      change ‖(m f).toLp _‖ = _
      rw [Lp.norm_toLp, eLpNorm_comp_eq_smul hφ hc hmap (Lp.aestronglyMeasurable f),
        ENNReal.toReal_mul, ← Lp.norm_def, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_rpow_of_nonneg c.coe_nonneg (by norm_num),
        ENNReal.toReal_ofReal (by positivity)]

private lemma coeFn_compScaleCLM {X : Type*} [MeasurableSpace X] (ν : Measure X)
    {φ : X → X} (hφ : Measurable φ) {c : ℝ≥0} (hc : c ≠ 0) (hmap : ν.map φ = (c : ℝ≥0∞) • ν)
    (f : Lp ℂ 2 ν) :
    (⇑(compScaleCLM ν hφ hc hmap f) : X → ℂ) =ᵐ[ν] fun x ↦ (f : X → ℂ) (φ x) :=
  (memLp_comp_eq_smul hφ hc hmap f).coeFn_toLp

/-! ### 1. Twist Pullback and the Quasi-Regular Representation $\rho$ -/

section QuasiRegularRepDef

variable {H K : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
  [T2Space K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)]
  (τ : H →* MulAut K) [SemidirectProduct.ContinuousAction τ]
  (μK : Measure K) [μK.IsHaarMeasure]

private noncomputable abbrev qrBaseMeasure : Measure (PontryaginDual K × Circle) :=
  (PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle)

private noncomputable abbrev qrDualMeasure : Measure (K × ℤ) :=
  μK.prod (Measure.count : Measure ℤ)

private lemma integrable_qr_char {g : PontryaginDual K × Circle → ℂ} (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) (k' : K) (n' : ℤ) :
    Integrable (fun q : PontryaginDual K × Circle ↦
      g q * star (q.1 k' : ℂ) * star ((q.2 ^ n' : Circle) : ℂ)) (qrBaseMeasure μK) :=
  (hg_cont.mul (continuous_star.comp (continuous_subtype_val.comp
    ((continuous_eval_const (F := K →ₜ* Circle) k').comp continuous_fst)))).mul
    (continuous_star.comp ((continuous_induced_dom : Continuous fun z : Circle ↦ (z : ℂ)).comp
      ((continuous_zpow (G := Circle) n').comp continuous_snd)))
    |>.integrable_of_hasCompactSupport hg_supp.mul_right.mul_right

private lemma mulEquivHaarChar_gwhTwistAut (y : GTau H K τ) :
    mulEquivHaarChar (gwhTwistAut τ y) = (deltaH τ y.right : ℝ≥0) := by
  rw [show gwhTwistAut τ y =
    SemidirectProduct.continuousMulEquivOfContinuousAction (gwhTwist τ) y from
    ContinuousMulEquiv.ext fun ⟨ω, z⟩ ↦ by
      rw [SemidirectProduct.continuousMulEquivOfContinuousAction_apply, gwhTwist_apply,
        gwhTwistAut_apply], mulEquivHaarChar_gwhTwist_eq_deltaH]

private lemma measure_map_gwhTwistAut_inv (y : GTau H K τ) :
    (qrBaseMeasure μK).map (⇑(gwhTwistAut τ y⁻¹)) =
      ((deltaH τ y.right : ℝ≥0) : ℝ≥0∞) • qrBaseMeasure μK := by
  have hsmul := MeasureTheory.mulEquivHaarChar_smul_map (qrBaseMeasure μK) (gwhTwistAut τ y⁻¹)
  rw [mulEquivHaarChar_gwhTwistAut, gTau_inv_right, map_inv, Units.val_inv_eq_inv_val] at hsmul
  rw [← one_smul ℝ≥0 ((qrBaseMeasure μK).map _),
    ← mul_inv_cancel₀ (Units.ne_zero (deltaH τ y.right)), mul_smul, hsmul]; rfl

private lemma measurePreserving_mul_right_base (u : PontryaginDual K × Circle) :
    MeasurePreserving (fun q : PontryaginDual K × Circle ↦ q * u)
      (qrBaseMeasure μK) (qrBaseMeasure μK) := by
  rw [show (fun q : PontryaginDual K × Circle ↦ q * u) = fun q ↦ u * q from funext (mul_comm · u)]
  exact measurePreserving_mul_left (qrBaseMeasure μK) u

/-- Pullback along $\theta_{y^{-1}}$ on $L^2(\widehat{K} \times \mathbb{T})$ for
$y \in G_\tau$, sending $f \mapsto f \circ \theta_{y^{-1}}$ with operator norm
$\delta_H(y.\mathrm{right})^{1/2}$. -/
noncomputable def twistPullback (y : GTau H K τ) :
    Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle)) →L[ℂ]
      Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle)) :=
  compScaleCLM (qrBaseMeasure μK) (gwhTwistAut τ y⁻¹).continuous.measurable
    (Units.ne_zero _) (measure_map_gwhTwistAut_inv τ μK y)

/-- Almost-everywhere pointwise formula for `twistPullback`:
`(twistPullback τ μK y f) q = f (gwhTwistAut τ y⁻¹ q)`. -/
theorem coeFn_twistPullback_apply (y : GTau H K τ)
    (f : Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle))) :
    (⇑(twistPullback τ μK y f) : PontryaginDual K × Circle → ℂ) =ᵐ[
        (PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle)]
      fun q ↦ (f : PontryaginDual K × Circle → ℂ) (gwhTwistAut τ y⁻¹ q) :=
  coeFn_compScaleCLM _ _ _ _ f

/-- Norm scaling formula for `twistPullback`:
`‖twistPullback τ μK y f‖ = (deltaH τ y.right : ℝ) ^ (1 / 2 : ℝ) * ‖f‖`. -/
theorem norm_twistPullback_apply (y : GTau H K τ)
    (f : Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle))) :
    ‖twistPullback τ μK y f‖ = ((deltaH τ y.right : ℝ≥0) : ℝ) ^ (1 / 2 : ℝ) * ‖f‖ := by
  change ‖(memLp_comp_eq_smul (gwhTwistAut τ y⁻¹).continuous.measurable (Units.ne_zero _)
    (measure_map_gwhTwistAut_inv τ μK y) f).toLp _‖ = _
  rw [Lp.norm_toLp, eLpNorm_comp_eq_smul (gwhTwistAut τ y⁻¹).continuous.measurable (Units.ne_zero _)
      (measure_map_gwhTwistAut_inv τ μK y) (Lp.aestronglyMeasurable f),
    ENNReal.toReal_mul, ← Lp.norm_def, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) (by norm_num),
    ENNReal.toReal_ofReal (by positivity)]

private noncomputable abbrev baseShiftLI (u : PontryaginDual K × Circle) :
    Lp ℂ 2 (qrBaseMeasure μK) →ₗᵢ[ℂ] Lp ℂ 2 (qrBaseMeasure μK) :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_mul_right_base μK u⁻¹)

private lemma coeFn_baseShiftLI (u : PontryaginDual K × Circle) (f : Lp ℂ 2 (qrBaseMeasure μK)) :
    (⇑(baseShiftLI μK u f) : PontryaginDual K × Circle → ℂ) =ᵐ[qrBaseMeasure μK]
      fun q ↦ (f : PontryaginDual K × Circle → ℂ) (q * u⁻¹) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_right_base μK u⁻¹)

private noncomputable def quasiRegularLinMap (x : GWHGroup H K τ) :
    Lp ℂ 2 (qrBaseMeasure μK) →ₗ[ℂ] Lp ℂ 2 (qrBaseMeasure μK) :=
  Complex.ofReal (((deltaH τ x.right.right : ℝ≥0) : ℝ) ^ (-1 / 2 : ℝ)) •
    ((baseShiftLI μK x.left).toContinuousLinearMap.comp (twistPullback τ μK x.right)).toLinearMap

private lemma norm_quasiRegularLinMap (x : GWHGroup H K τ) (f : Lp ℂ 2 (qrBaseMeasure μK)) :
    ‖quasiRegularLinMap τ μK x f‖ = ‖f‖ := by
  have hc_pos : (0 : ℝ) < ((deltaH τ x.right.right : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))
  change ‖Complex.ofReal (((deltaH τ x.right.right : ℝ≥0) : ℝ) ^ (-1 / 2 : ℝ)) •
    (baseShiftLI μK x.left (twistPullback τ μK x.right f))‖ = ‖f‖
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    LinearIsometry.norm_map, norm_twistPullback_apply, ← mul_assoc, ← Real.rpow_add hc_pos]
  norm_num

private lemma coeFn_quasiRegularLinMap (x : GWHGroup H K τ) (f : Lp ℂ 2 (qrBaseMeasure μK)) :
    (⇑(quasiRegularLinMap τ μK x f) : PontryaginDual K × Circle → ℂ) =ᵐ[qrBaseMeasure μK]
      fun q ↦ Complex.ofReal (((deltaH τ x.right.right : ℝ≥0) : ℝ) ^ (-1 / 2 : ℝ)) *
        (f : PontryaginDual K × Circle → ℂ) (gwhTwistAut τ x.right⁻¹ (q * x.left⁻¹)) := by
  let c : ℂ := Complex.ofReal (((deltaH τ x.right.right : ℝ≥0) : ℝ) ^ (-1 / 2 : ℝ))
  let w : Lp ℂ 2 (qrBaseMeasure μK) := baseShiftLI μK x.left (twistPullback τ μK x.right f)
  change (⇑(c • w) : PontryaginDual K × Circle → ℂ) =ᵐ[qrBaseMeasure μK] _
  filter_upwards [Lp.coeFn_smul c w, coeFn_baseShiftLI μK x.left _,
    (measurePreserving_mul_right_base μK x.left⁻¹).quasiMeasurePreserving.ae_eq_comp
      (coeFn_twistPullback_apply τ μK x.right f)] with q h1 h2 h3
  dsimp only [Function.comp_apply] at h3; rw [h1, Pi.smul_apply, h2, smul_eq_mul, h3]

omit [T2Space K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)] in
private lemma gwhAct_inv_mul (x₁ x₂ : GWHGroup H K τ) (q : PontryaginDual K × Circle) :
    gwhTwistAut τ x₂.right⁻¹ (gwhTwistAut τ x₁.right⁻¹ (q * x₁.left⁻¹) * x₂.left⁻¹) =
      gwhTwistAut τ (x₁ * x₂).right⁻¹ (q * (x₁ * x₂).left⁻¹) := by
  have hmul_l : (x₁ * x₂).left⁻¹ = x₁.left⁻¹ * (gwhTwistAut τ x₁.right x₂.left)⁻¹ := by
    change (x₁.left * gwhTwist τ x₁.right x₂.left)⁻¹ = _; rw [mul_inv_rev, mul_comm]; rfl
  rw [show (x₁ * x₂).right⁻¹ = x₂.right⁻¹ * x₁.right⁻¹ from mul_inv_rev x₁.right x₂.right,
    hmul_l, gwhTwistAut_mul]
  change gwhTwistAut τ x₂.right⁻¹ (gwhTwistAut τ x₁.right⁻¹ (q * x₁.left⁻¹) * x₂.left⁻¹) =
    gwhTwistAut τ x₂.right⁻¹ (gwhTwistAut τ x₁.right⁻¹
      (q * (x₁.left⁻¹ * (gwhTwistAut τ x₁.right x₂.left)⁻¹)))
  congr 1; rw [map_mul, map_mul, mul_assoc]; congr 2; rw [map_inv]
  simpa using DFunLike.congr_fun (gwhTwistAut_mul τ x₁.right⁻¹ x₁.right) x₂.left

private lemma quasiRegularLinMap_one (f : Lp ℂ 2 (qrBaseMeasure μK)) :
    quasiRegularLinMap τ μK (1 : GWHGroup H K τ) f = f := Lp.ext <| by
  filter_upwards [coeFn_quasiRegularLinMap τ μK 1 f] with q hq; rw [hq]
  change Complex.ofReal (((deltaH τ (1 : H) : ℝ≥0) : ℝ) ^ (-1 / 2 : ℝ)) *
    (f : _ → ℂ) (gwhTwistAut τ (1 : GTau H K τ)⁻¹ (q * (1 : PontryaginDual K × Circle)⁻¹)) = _
  simp

private lemma quasiRegularLinMap_mul (x₁ x₂ : GWHGroup H K τ) (f : Lp ℂ 2 (qrBaseMeasure μK)) :
    quasiRegularLinMap τ μK (x₁ * x₂) f =
      quasiRegularLinMap τ μK x₁ (quasiRegularLinMap τ μK x₂ f) := Lp.ext <| by
  have hqmp : QuasiMeasurePreserving
      (fun q : PontryaginDual K × Circle ↦ gwhTwistAut τ x₁.right⁻¹ (q * x₁.left⁻¹))
      (qrBaseMeasure μK) (qrBaseMeasure μK) :=
    (⟨(gwhTwistAut τ x₁.right⁻¹).continuous.measurable.aemeasurable, by
      rw [measure_map_gwhTwistAut_inv]; exact Measure.smul_absolutelyContinuous⟩ :
      QuasiMeasurePreserving ⇑(gwhTwistAut τ x₁.right⁻¹) _ _).comp
      (measurePreserving_mul_right_base μK x₁.left⁻¹).quasiMeasurePreserving
  filter_upwards [coeFn_quasiRegularLinMap τ μK (x₁ * x₂) f,
    coeFn_quasiRegularLinMap τ μK x₁ _,
    hqmp.ae_eq_comp (coeFn_quasiRegularLinMap τ μK x₂ f)] with q h1 h2 h3
  dsimp only [Function.comp_apply] at h3
  have hsc : ((deltaH τ (x₁ * x₂).right.right : ℝ≥0) : ℝ) ^ (-1 / 2 : ℝ) =
      ((deltaH τ x₁.right.right : ℝ≥0) : ℝ) ^ (-1 / 2 : ℝ) *
        ((deltaH τ x₂.right.right : ℝ≥0) : ℝ) ^ (-1 / 2 : ℝ) := by
    rw [show (x₁ * x₂).right.right = x₁.right.right * x₂.right.right from rfl, map_mul,
      Units.val_mul, NNReal.coe_mul, Real.mul_rpow (NNReal.coe_nonneg _) (by positivity)]
  rw [h1, h2, h3, hsc, Complex.ofReal_mul, mul_assoc, gwhAct_inv_mul]

/-- The linear isometric equivalence on $L^2(\widehat{K} \times \mathbb{T})$ implementing the
quasi-regular action $\rho(x)$ for $x \in \mathbb{H}(G_\tau)$. -/
noncomputable def quasiRegularLIE (x : GWHGroup H K τ) :
    Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle)) where
  toLinearMap := quasiRegularLinMap τ μK x; invFun := quasiRegularLinMap τ μK x⁻¹
  norm_map' := norm_quasiRegularLinMap τ μK x
  left_inv f := by
    change quasiRegularLinMap τ μK x⁻¹ (quasiRegularLinMap τ μK x f) = f
    rw [← quasiRegularLinMap_mul, inv_mul_cancel, quasiRegularLinMap_one]
  right_inv f := by
    change quasiRegularLinMap τ μK x (quasiRegularLinMap τ μK x⁻¹ f) = f
    rw [← quasiRegularLinMap_mul, mul_inv_cancel, quasiRegularLinMap_one]

/-- Almost-everywhere formula for `quasiRegularLIE`:
`(quasiRegularLIE τ μK x f) q = δ_H(x.right.right)^{-1/2} * f (θ_{x.right⁻¹}(q * x.left⁻¹))`. -/
theorem coeFn_quasiRegularLIE_apply (x : GWHGroup H K τ)
    (f : Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle))) :
    (⇑(quasiRegularLIE τ μK x f) : PontryaginDual K × Circle → ℂ) =ᵐ[
        (PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle)]
      fun q ↦ Complex.ofReal (((deltaH τ x.right.right : ℝ≥0) : ℝ) ^ (-1 / 2 : ℝ)) *
        (f : PontryaginDual K × Circle → ℂ) (gwhTwistAut τ x.right⁻¹ (q * x.left⁻¹)) :=
  coeFn_quasiRegularLinMap τ μK x f

/-- Multiplicativity of `quasiRegularLIE`. -/
theorem quasiRegularLIE_mul (x₁ x₂ : GWHGroup H K τ) :
    quasiRegularLIE τ μK (x₁ * x₂) =
      (quasiRegularLIE τ μK x₂).trans (quasiRegularLIE τ μK x₁) :=
  LinearIsometryEquiv.ext fun f ↦ quasiRegularLinMap_mul τ μK x₁ x₂ f

/-- Identity law for `quasiRegularLIE`. -/
theorem quasiRegularLIE_one :
    quasiRegularLIE τ μK (1 : GWHGroup H K τ) = LinearIsometryEquiv.refl ℂ _ :=
  LinearIsometryEquiv.ext fun f ↦ quasiRegularLinMap_one τ μK f

/-- **Quasi-regular unitary representation** $\rho : \mathbb{H}(G_\tau) \to U(L^2(\widehat{K}
\times \mathbb{T}))$ (Eq. (3.4) of `ssquar.int._GWH.tex`). -/
noncomputable def quasiRegularRep :
    GWHGroup H K τ →*
      unitary (Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle)) →L[ℂ]
        Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle))) where
  toFun x := Unitary.linearIsometryEquiv.symm (quasiRegularLIE τ μK x)
  map_one' := by rw [quasiRegularLIE_one]; exact map_one Unitary.linearIsometryEquiv.symm
  map_mul' x₁ x₂ := by rw [quasiRegularLIE_mul, ← map_mul Unitary.linearIsometryEquiv.symm]; rfl

/-- Definitional unfolding of `quasiRegularRep`. -/
theorem quasiRegularRep_def (x : GWHGroup H K τ) :
    quasiRegularRep τ μK x = Unitary.linearIsometryEquiv.symm (quasiRegularLIE τ μK x) := by rfl

/-- Evaluation of `quasiRegularRep τ μK x` as `quasiRegularLIE τ μK x`. -/
@[simp]
theorem quasiRegularRep_apply (x : GWHGroup H K τ)
    (f : Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle))) :
    (quasiRegularRep τ μK x : _ →L[ℂ] _) f = quasiRegularLIE τ μK x f := by rfl

/-- Norm invariance of the unitary representation `quasiRegularRep`. -/
theorem norm_quasiRegularRep_apply (x : GWHGroup H K τ)
    (f : Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle))) :
    ‖((quasiRegularRep τ μK x :
      Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle)) →L[ℂ]
      Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle))) f)‖ = ‖f‖ :=
  (quasiRegularLIE τ μK x).norm_map f

/-- Almost-everywhere pointwise formula for `quasiRegularRep` (`ssquar.int._GWH.tex`, L209). -/
theorem coeFn_quasiRegularRep_apply (x : GWHGroup H K τ)
    (f : Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle))) :
    (⇑((quasiRegularRep τ μK x :
      Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle)) →L[ℂ]
      Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle))) f) :
        PontryaginDual K × Circle → ℂ) =ᵐ[
        (PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle)]
      fun q ↦ Complex.ofReal (((deltaH τ x.right.right : ℝ≥0) : ℝ) ^ (-1 / 2 : ℝ)) *
        (f : PontryaginDual K × Circle → ℂ) (gwhTwistAut τ x.right⁻¹ (q * x.left⁻¹)) :=
  coeFn_quasiRegularLIE_apply τ μK x f

/-- Coordinate form of `coeFn_quasiRegularRep_apply` at $x = (h, k, \omega, z)$
(`ssquar.int._GWH.tex`, line 209). -/
theorem coeFn_quasiRegularRep_mkGWH (h : H) (k : K) (ω : PontryaginDual K) (z : Circle)
    (f : Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle))) :
    (⇑((quasiRegularRep τ μK (mkGWH h k ω z) :
      Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle)) →L[ℂ]
      Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle))) f) :
        PontryaginDual K × Circle → ℂ) =ᵐ[
        (PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle)]
      fun q ↦ Complex.ofReal (((deltaH τ h : ℝ≥0) : ℝ) ^ (-1 / 2 : ℝ)) *
        (f : PontryaginDual K × Circle → ℂ)
          (dualAction τ h⁻¹ (q.1 * ω⁻¹),
            dualAction τ h⁻¹ (q.1 * ω⁻¹) (τ h⁻¹ k⁻¹) * (q.2 * z⁻¹)) := by
  filter_upwards [coeFn_quasiRegularRep_apply τ μK (mkGWH h k ω z) f] with q hq; rw [hq]; congr 2

private lemma tendsto_quasiRegularLIE_at_one_cc {g : PontryaginDual K × Circle → ℂ}
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) (hg2 : MemLp g 2 (qrBaseMeasure μK)) :
    Tendsto (fun x : GWHGroup H K τ ↦ quasiRegularLIE τ μK x (hg2.toLp g))
      (𝓝 1) (𝓝 (hg2.toLp g)) := by
  let ν := qrBaseMeasure μK; obtain ⟨K₁, hK₁_comp, hK₀_int⟩ := exists_compact_superset hg_supp
  let act (p : GWHGroup H K τ × (PontryaginDual K × Circle)) := p.1.left * gwhTwist τ p.1.right p.2
  have hact_cont : Continuous act := (SemidirectProduct.continuous_left.comp continuous_fst).mul
    ((SemidirectProduct.continuous_right.comp continuous_fst).semidirectAction continuous_snd)
  obtain ⟨U₁, _, hU₁_open, _, h1_U₁, hK₀_V₁, hU₁_sub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (1 : GWHGroup H K τ))) hg_supp (isOpen_interior.preimage hact_cont)
    fun ⟨x, r⟩ ⟨hx, hr⟩ ↦ by
      rw [Set.mem_singleton_iff] at hx; subst hx; simpa [act] using hK₀_int hr
  let actInv (p : GWHGroup H K τ × (PontryaginDual K × Circle)) :=
    gwhTwist τ p.1.right⁻¹ (p.2 * p.1.left⁻¹)
  have hactInv_cont : Continuous actInv :=
    (SemidirectProduct.continuous_right.comp continuous_fst).inv.semidirectAction
      (continuous_snd.mul (SemidirectProduct.continuous_left.comp continuous_fst).inv)
  have hsupp_out x (hx : x ∈ U₁) q (hq : q ∉ K₁) : g (actInv (x, q)) = 0 ∧ g q = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport fun hm ↦ hq <| by
        have hback : act (x, actInv (x, q)) = q := by
          change x.left * gwhTwistAut τ x.right (gwhTwistAut τ x.right⁻¹ (q * x.left⁻¹)) = q
          rw [show gwhTwistAut τ x.right (gwhTwistAut τ x.right⁻¹ (q * x.left⁻¹)) = q * x.left⁻¹
            by simpa using (DFunLike.congr_fun
              (gwhTwistAut_mul τ x.right x.right⁻¹) (q * x.left⁻¹)).symm,
            mul_comm, inv_mul_cancel_right]
        exact hback ▸ interior_subset (hU₁_sub (Set.mk_mem_prod hx (hK₀_V₁ hm))),
      image_eq_zero_of_notMem_tsupport fun hm ↦ hq (interior_subset (hK₀_int hm))⟩
  rw [Metric.tendsto_nhds]; intro ε hε
  let M : ℝ := (ν.real K₁) ^ (1 / 2 : ℝ) + 1; let η : ℝ := ε / M
  have hη_pos : 0 < η := div_pos hε (by positivity)
  let diffFun (p : GWHGroup H K τ × (PontryaginDual K × Circle)) : ℝ :=
    ‖Complex.ofReal (((deltaH τ p.1.right.right : ℝ≥0) : ℝ) ^ (-1 / 2 : ℝ)) *
      g (actInv p) - g p.2‖
  have hsc_cont : Continuous fun x : GWHGroup H K τ ↦
      Complex.ofReal (((deltaH τ x.right.right : ℝ≥0) : ℝ) ^ (-1 / 2 : ℝ)) :=
    Complex.continuous_ofReal.comp ((NNReal.continuous_coe.comp (Units.continuous_val.comp
      ((deltaH τ).continuous.comp (SemidirectProduct.continuous_right.comp
        SemidirectProduct.continuous_right)))).rpow continuous_const fun _ ↦
      Or.inl (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))).ne')
  have hdiff_cont : Continuous diffFun :=
    (((hsc_cont.comp continuous_fst).mul (hg_cont.comp hactInv_cont)).sub
      (hg_cont.comp continuous_snd)).norm
  have hU₂ := hK₁_comp.eventually_forall_of_forall_eventually (P := fun x q ↦ diffFun (x, q) < η)
    fun q _ ↦ (hdiff_cont.tendsto (1, q)).eventually <| gt_mem_nhds <| by
      have ha1 : actInv (1, q) = q := by
        change gwhTwistAut τ (1 : GTau H K τ)⁻¹ (q * (1 : PontryaginDual K × Circle)⁻¹) = q; simp
      simpa [diffFun, ha1] using hη_pos
  filter_upwards [hU₁_open.mem_nhds (h1_U₁ (Set.mem_singleton 1)), hU₂] with x hx₁ hx₂
  rw [dist_eq_norm]
  let lhsFun (q : PontryaginDual K × Circle) : ℂ :=
    Complex.ofReal (((deltaH τ x.right.right : ℝ≥0) : ℝ) ^ (-1 / 2 : ℝ)) * g (actInv (x, q))
  have hlhs_eq : (quasiRegularLIE τ μK x (hg2.toLp g) - hg2.toLp g : Lp ℂ 2 ν) =ᵐ[ν] lhsFun - g :=
    have hqmp : QuasiMeasurePreserving (fun q ↦ actInv (x, q)) ν ν :=
      (⟨(gwhTwistAut τ x.right⁻¹).continuous.measurable.aemeasurable, by
        rw [measure_map_gwhTwistAut_inv]; exact Measure.smul_absolutelyContinuous⟩ :
        QuasiMeasurePreserving ⇑(gwhTwistAut τ x.right⁻¹) ν ν).comp
        (measurePreserving_mul_right_base μK x.left⁻¹).quasiMeasurePreserving
    (Lp.coeFn_sub _ _).trans <| by
      filter_upwards [coeFn_quasiRegularLIE_apply τ μK x (hg2.toLp g),
        hqmp.ae_eq_comp hg2.coeFn_toLp, hg2.coeFn_toLp] with q h2 h3 h4
      dsimp only [Function.comp_apply] at h3; rw [Pi.sub_apply, h2, h4]; exact congrArg (· - g q)
        (congrArg _ h3)
  have hmem_sub : MemLp (lhsFun - g) 2 ν := (Lp.memLp _).ae_eq hlhs_eq
  have hel : eLpNorm (lhsFun - g) 2 ν ≤ ENNReal.ofReal η * ν K₁ ^ (1 / 2 : ℝ) := by
    refine (eLpNorm_mono_real (g := K₁.indicator fun _ ↦ η) hmem_sub.aestronglyMeasurable
      fun q ↦ ?_).trans_eq <| by
      rw [eLpNorm_indicator_const hK₁_comp.measurableSet.nullMeasurableSet (by norm_num)
        (by norm_num), Real.eNorm_of_nonneg hη_pos.le, ENNReal.toReal_ofNat]
    by_cases hq : q ∈ K₁
    · rw [Set.indicator_of_mem hq]; exact (hx₂ q hq).le
    · obtain ⟨hga, hgq⟩ := hsupp_out x hx₁ q hq; simp [Set.indicator_of_notMem hq, lhsFun, hga, hgq]
  calc ‖quasiRegularLIE τ μK x (hg2.toLp g) - hg2.toLp g‖
      ≤ η * (ν.real K₁) ^ (1 / 2 : ℝ) := by
        rw [← Lp.ext (hmem_sub.coeFn_toLp.trans hlhs_eq.symm), Lp.norm_toLp]
        refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) hK₁_comp.measure_lt_top.ne).ne)
          hel).trans_eq ?_
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hη_pos.le, Measure.real_def,
          ENNReal.toReal_rpow]
    _ < η * M := mul_lt_mul_of_pos_left (lt_add_one _) hη_pos
    _ = ε := div_mul_cancel₀ ε (by positivity)

/-- **Strong continuity** of the quasi-regular representation: for each $f \in L^2(\widehat{K}
\times \mathbb{T})$, $x \mapsto \rho(x) f$ is continuous on $\mathbb{H}(G_\tau)$. -/
theorem continuous_quasiRegularRep_apply
    (f : Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle))) :
    Continuous fun x : GWHGroup H K τ ↦
      ((quasiRegularRep τ μK x :
        Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle)) →L[ℂ]
        Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle))) f) := by
  simp_rw [quasiRegularRep_apply]; rw [continuous_iff_continuousAt]; intro x₀
  have h1 : Tendsto (fun x : GWHGroup H K τ ↦ quasiRegularLIE τ μK (x₀⁻¹ * x) f) (𝓝 x₀) (𝓝 f) := by
    refine (?_ : Tendsto (fun y : GWHGroup H K τ ↦ quasiRegularLIE τ μK y f) (𝓝 1) (𝓝 f)).comp
      (by simpa [inv_mul_cancel] using (continuous_const_mul x₀⁻¹).tendsto x₀)
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨g, hg_supp, hfg, hg_cont, hg2⟩ :=
      (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le_of_locallyCompactSpace
        (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε / 3)).ne'
    have hnorm_fg : ‖f - hg2.toLp g‖ ≤ ε / 3 := by
      have heq : f - hg2.toLp g = ((Lp.memLp f).sub hg2).toLp (⇑f - g) := Lp.ext <| by
        filter_upwards [Lp.coeFn_sub f _, hg2.coeFn_toLp,
          ((Lp.memLp f).sub hg2).coeFn_toLp] with q h1 h2 h3; rw [h1, h3]; simp [h2]
      rw [heq, Lp.norm_toLp]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) hfg
    filter_upwards [Metric.tendsto_nhds.mp
      (tendsto_quasiRegularLIE_at_one_cc τ μK hg_cont hg_supp hg2) (ε / 3) (by positivity)]
      with y hy
    rw [dist_eq_norm] at hy ⊢
    calc ‖quasiRegularLIE τ μK y f - f‖
        ≤ ‖quasiRegularLIE τ μK y (f - hg2.toLp g)‖ +
            ‖quasiRegularLIE τ μK y (hg2.toLp g) - hg2.toLp g‖ + ‖hg2.toLp g - f‖ := by
          rw [show quasiRegularLIE τ μK y f - f = quasiRegularLIE τ μK y (f - hg2.toLp g) +
              (quasiRegularLIE τ μK y (hg2.toLp g) - hg2.toLp g) + (hg2.toLp g - f) by
            rw [map_sub]; abel]; grw [norm_add_le, norm_add_le]
      _ = ‖f - hg2.toLp g‖ + ‖quasiRegularLIE τ μK y (hg2.toLp g) - hg2.toLp g‖ +
            ‖f - hg2.toLp g‖ := by rw [LinearIsometryEquiv.norm_map, norm_sub_rev (hg2.toLp g) f]
      _ < ε := by linarith
  change ContinuousAt (fun x : GWHGroup H K τ ↦ quasiRegularLIE τ μK x f) x₀
  rw [show (fun x : GWHGroup H K τ ↦ quasiRegularLIE τ μK x f) =
      fun x ↦ quasiRegularLIE τ μK x₀ (quasiRegularLIE τ μK (x₀⁻¹ * x) f) from funext fun x ↦ by
      rw [← LinearIsometryEquiv.trans_apply, ← quasiRegularLIE_mul, mul_inv_cancel_left]]
  rw [ContinuousAt, inv_mul_cancel, quasiRegularLIE_one, LinearIsometryEquiv.coe_refl, id_eq]
  exact ((quasiRegularLIE τ μK x₀).continuous.tendsto f).comp h1

end QuasiRegularRepDef

/-! ### 2. Plancherel Intertwining Formulas (Eq. (3.5)) -/

section DualShear

variable {H K : Type*} [Group H] [TopologicalSpace H]
  [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
  (τ : H →* MulAut K) [SemidirectProduct.ContinuousAction τ]

/-- Dual shear homeomorphism on $K \times \mathbb{Z}$ sending
$(k', n') \mapsto (\tau_{y.\mathrm{right}^{-1}}(k' \, y.\mathrm{left}^{n'}), n')$. -/
def dualShear (y : GTau H K τ) : (K × ℤ) ≃ₜ (K × ℤ) where
  toFun p := (τ y.right⁻¹ (p.1 * y.left ^ p.2), p.2)
  invFun p := (τ y.right p.1 * (y.left ^ p.2)⁻¹, p.2)
  left_inv p := Prod.ext (by dsimp only; rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel,
    map_one, MulAut.one_apply, mul_inv_cancel_right]) rfl
  right_inv p := Prod.ext (by dsimp only; rw [inv_mul_cancel_right, ← MulAut.mul_apply, ← map_mul,
    inv_mul_cancel, map_one, MulAut.one_apply]) rfl
  continuous_toFun := (((map_continuous
    (SemidirectProduct.continuousMulEquivOfContinuousAction τ y.right⁻¹)).comp
    (continuous_fst.mul ((continuous_of_discreteTopology :
      Continuous fun n : ℤ ↦ y.left ^ n).comp continuous_snd))).prodMk continuous_snd).congr
    fun _ ↦ Prod.ext (SemidirectProduct.continuousMulEquivOfContinuousAction_apply _ _ _) rfl
  continuous_invFun := ((((map_continuous
    (SemidirectProduct.continuousMulEquivOfContinuousAction τ y.right)).comp continuous_fst).mul
    ((continuous_of_discreteTopology : Continuous fun n : ℤ ↦ (y.left ^ n)⁻¹).comp
      continuous_snd)).prodMk continuous_snd).congr fun p ↦ Prod.ext
    (congrArg (· * (y.left ^ p.2)⁻¹)
      (SemidirectProduct.continuousMulEquivOfContinuousAction_apply _ _ _)) rfl

/-- Definitional unfolding of `dualShear`. -/
theorem dualShear_def (y : GTau H K τ) :
    ⇑(dualShear τ y) = fun p : K × ℤ ↦ (τ y.right⁻¹ (p.1 * y.left ^ p.2), p.2) := by rfl

/-- Evaluation of `dualShear` at `(k', n') ∈ K × ℤ`. -/
@[simp]
theorem dualShear_apply (y : GTau H K τ) (p : K × ℤ) :
    dualShear τ y p = (τ y.right⁻¹ (p.1 * y.left ^ p.2), p.2) := by rfl

/-- Joint continuity of `(y, p) ↦ dualShear τ y p` on `GTau H K τ × (K × ℤ)`. -/
theorem continuous_dualShear_prod [ContinuousInv H] :
    Continuous fun q : GTau H K τ × (K × ℤ) ↦ dualShear τ q.1 q.2 :=
  have hz : Continuous fun p : GTau H K τ × ℤ ↦ p.1.left ^ p.2 :=
    continuous_prod_of_discrete_right.mpr fun n ↦
      (continuous_zpow n).comp SemidirectProduct.continuous_left
  ((SemidirectProduct.continuous_right.inv.comp continuous_fst).semidirectAction (φ := τ)
    ((continuous_fst.comp continuous_snd).mul
      (hz.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))).prodMk
    (continuous_snd.comp continuous_snd)

/-- Joint measurability of `(y, p) ↦ dualShear τ y p` on `GTau H K τ × (K × ℤ)`. -/
theorem measurable_dualShear_prod [ContinuousInv H] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K]
    [MeasurableSpace (GTau H K τ)] [BorelSpace (GTau H K τ)] :
    Measurable fun q : GTau H K τ × (K × ℤ) ↦ dualShear τ q.1 q.2 :=
  (continuous_dualShear_prod τ).measurable

end DualShear

section PlancherelIntertwining

variable {H K : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
  [T2Space K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  (τ : H →* MulAut K) [SemidirectProduct.ContinuousAction τ]
  (μK : Measure K) [μK.IsHaarMeasure]

private noncomputable abbrev qrPlancherel
    [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)] :=
  PontryaginDual.prodCirclePlancherelEquiv μK

/-- Lebesgue integral change of variables for `dualShear τ y` on `K × ℤ`. -/
theorem lintegral_comp_dualShear (y : GTau H K τ) {F : K × ℤ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p : K × ℤ, F (dualShear τ y p) ∂(μK.prod (Measure.count : Measure ℤ)) =
      ((deltaH τ y.right : ℝ≥0) : ℝ≥0∞)⁻¹ *
        ∫⁻ p : K × ℤ, F p ∂(μK.prod (Measure.count : Measure ℤ)) := by
  rw [lintegral_prod_symm' (fun p : K × ℤ ↦ F (dualShear τ y p))
      (hF.comp (dualShear τ y).continuous.measurable), lintegral_prod_symm' F hF]
  have hslice (n : ℤ) : (∫⁻ k' : K, F (dualShear τ y (k', n)) ∂μK) =
      ((deltaH τ y.right : ℝ≥0) : ℝ≥0∞)⁻¹ * ∫⁻ k' : K, F (k', n) ∂μK := by
    rw [show (fun k' : K ↦ F (dualShear τ y (k', n))) = fun k' ↦
        F (τ y.right⁻¹ (y.left ^ n * k'), n) from funext fun k' ↦ by rw [dualShear_apply, mul_comm],
      lintegral_mul_left_eq_self (fun u : K ↦ F (τ y.right⁻¹ u, n)) (y.left ^ n)]
    let φ := SemidirectProduct.continuousMulEquivOfContinuousAction τ y.right⁻¹
    have hcov := MeasureTheory.lintegral_comp_mulEquiv μK φ (fun u : K ↦ F (u, n))
    simp_rw [show (⇑φ : K → K) = fun u ↦ τ y.right⁻¹ u from funext fun _ ↦
      SemidirectProduct.continuousMulEquivOfContinuousAction_apply _ _ _] at hcov
    rw [hcov]; congr 1; have hd := val_deltaH_apply τ y.right⁻¹
    rw [map_inv, Units.val_inv_eq_inv_val] at hd; rw [← hd, ENNReal.coe_inv (Units.ne_zero _)]
  simp_rw [hslice, lintegral_const_mul _ hF.lintegral_prod_left']

/-- Pushforward of `μK × Measure.count` under `dualShear τ y` scales by `δ_H(y.right)⁻¹`. -/
theorem measure_map_dualShear (y : GTau H K τ) :
    (μK.prod (Measure.count : Measure ℤ)).map ⇑(dualShear τ y) =
      ((deltaH τ y.right : ℝ≥0) : ℝ≥0∞)⁻¹ • (μK.prod (Measure.count : Measure ℤ)) := by
  ext s hs
  rw [Measure.map_apply (dualShear τ y).continuous.measurable hs, smul_apply, smul_eq_mul,
    ← lintegral_indicator_one ((dualShear τ y).continuous.measurable hs),
    ← lintegral_indicator_one hs]
  exact lintegral_comp_dualShear τ μK y (measurable_const.indicator hs)

/-- `dualShear τ y` is quasi-measure-preserving on `μK × Measure.count`. -/
theorem quasiMeasurePreserving_dualShear (y : GTau H K τ) :
    QuasiMeasurePreserving ⇑(dualShear τ y)
      (μK.prod (Measure.count : Measure ℤ)) (μK.prod (Measure.count : Measure ℤ)) :=
  ⟨(dualShear τ y).continuous.measurable.aemeasurable,
    by rw [measure_map_dualShear]; exact Measure.smul_absolutelyContinuous⟩

private noncomputable def twistDualCLM (y : GTau H K τ) :
    Lp ℂ 2 (qrDualMeasure μK) →L[ℂ] Lp ℂ 2 (qrDualMeasure μK) :=
  (((deltaH τ y.right : ℝ≥0) : ℝ) : ℂ) •
    compScaleCLM (qrDualMeasure μK) (dualShear τ y).continuous.measurable
      (inv_ne_zero (Units.ne_zero _))
      (by rw [measure_map_dualShear, ENNReal.coe_inv (Units.ne_zero _)])

private lemma coeFn_twistDualCLM (y : GTau H K τ) (F : Lp ℂ 2 (qrDualMeasure μK)) :
    (⇑(twistDualCLM τ μK y F) : K × ℤ → ℂ) =ᵐ[qrDualMeasure μK]
      fun p ↦ ((deltaH τ y.right : ℝ≥0) : ℝ) *
        (F : K × ℤ → ℂ) (τ y.right⁻¹ (p.1 * y.left ^ p.2), p.2) := by
  let S := compScaleCLM (qrDualMeasure μK) (dualShear τ y).continuous.measurable
    (inv_ne_zero (Units.ne_zero _))
    (by rw [measure_map_dualShear, ENNReal.coe_inv (Units.ne_zero _)])
  change (⇑((((deltaH τ y.right : ℝ≥0) : ℝ) : ℂ) • S F) : K × ℤ → ℂ) =ᵐ[qrDualMeasure μK] _
  filter_upwards [Lp.coeFn_smul (((deltaH τ y.right : ℝ≥0) : ℝ) : ℂ) (S F),
    coeFn_compScaleCLM _ _ _ _ F] with p h1 h2
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, dualShear_apply]

private lemma plancherel_comp_eq_of_cc
    [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)]
    (T : Lp ℂ 2 (qrBaseMeasure μK) →L[ℂ] Lp ℂ 2 (qrBaseMeasure μK))
    (S : Lp ℂ 2 (qrDualMeasure μK) →L[ℂ] Lp ℂ 2 (qrDualMeasure μK))
    (hcc : ∀ g : PontryaginDual K × Circle → ℂ, Continuous g → HasCompactSupport g →
      ∀ hg_mem : MemLp g 2 (qrBaseMeasure μK),
        qrPlancherel μK (T (hg_mem.toLp g)) = S (qrPlancherel μK (hg_mem.toLp g)))
    (f : Lp ℂ 2 (qrBaseMeasure μK)) : qrPlancherel μK (T f) = S (qrPlancherel μK f) :=
  congrArg (fun M : _ →L[ℂ] _ ↦ M f) <| ContinuousLinearMap.ext <| congrFun <|
    Continuous.ext_on (Lp.dense_setOf_continuous_hasCompactSupport (μ := qrBaseMeasure μK)
      (X := PontryaginDual K × Circle) (E := ℂ) (by norm_num : (2 : ℝ≥0∞) ≠ ∞))
      ((qrPlancherel μK).toLinearIsometry.toContinuousLinearMap.comp T).continuous
      (S.comp (qrPlancherel μK).toLinearIsometry.toContinuousLinearMap).continuous
      fun u ⟨g, hg_c, hg_s, hug⟩ ↦ by
        have hg_m : MemLp g 2 (qrBaseMeasure μK) := hg_c.memLp_of_hasCompactSupport hg_s
        rw [show u = hg_m.toLp g from Lp.ext (hug.trans hg_m.coeFn_toLp.symm)]
        exact hcc g hg_c hg_s hg_m

/-- **Dual Plancherel intertwining formula for `twistPullback`**:
on $L^2(\widehat{K} \times \mathbb{T})$, taking the Plancherel transform of
$f \circ \theta_{y^{-1}}$ scales by $\delta_H(y.\mathrm{right})$ and applies the dual shear
$(k', n') \mapsto (\tau_{y.\mathrm{right}^{-1}}(k' \, y.\mathrm{left}^{n'}), n')$
(correcting lines 224 and 238 of `ssquar.int._GWH.tex`). -/
theorem coeFn_plancherel_twistPullback
    [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)]
    (y : GTau H K τ)
    (f : Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle))) :
    (⇑(PontryaginDual.prodCirclePlancherelEquiv μK (twistPullback τ μK y f)) : K × ℤ → ℂ)
      =ᵐ[μK.prod (Measure.count : Measure ℤ)]
      fun p ↦ (((deltaH τ y.right : ℝ≥0) : ℝ) : ℂ) *
        (⇑(PontryaginDual.prodCirclePlancherelEquiv μK f) : K × ℤ → ℂ)
          (τ y.right⁻¹ (p.1 * y.left ^ p.2), p.2) := by
  have hfl :
      qrPlancherel μK (twistPullback τ μK y f) = twistDualCLM τ μK y (qrPlancherel μK f) := by
    refine plancherel_comp_eq_of_cc μK (twistPullback τ μK y) (twistDualCLM τ μK y)
      (fun g hg_cont hg_supp hg_mem ↦ Lp.ext ?_) f
    let gtw : PontryaginDual K × Circle → ℂ := fun q ↦ g (gwhTwistAut τ y⁻¹ q)
    have hgtw_cont : Continuous gtw := hg_cont.comp (gwhTwistAut τ y⁻¹).continuous
    have hgtw_supp : HasCompactSupport gtw :=
      hg_supp.comp_homeomorph (gwhTwistAut τ y⁻¹).toHomeomorph
    have hgtw_mem : MemLp gtw 2 (qrBaseMeasure μK) := hgtw_cont.memLp_of_hasCompactSupport hgtw_supp
    have htw_eq : twistPullback τ μK y (hg_mem.toLp g) = hgtw_mem.toLp gtw := Lp.ext <| by
      have hqmp :
          QuasiMeasurePreserving ⇑(gwhTwistAut τ y⁻¹) (qrBaseMeasure μK) (qrBaseMeasure μK) :=
        ⟨(gwhTwistAut τ y⁻¹).continuous.measurable.aemeasurable,
          by rw [measure_map_gwhTwistAut_inv]; exact Measure.smul_absolutelyContinuous⟩
      filter_upwards [coeFn_twistPullback_apply τ μK y (hg_mem.toLp g), hgtw_mem.coeFn_toLp,
        hqmp.ae_eq_comp hg_mem.coeFn_toLp] with q h1 h2 h3; exact h1.trans (h3.trans h2.symm)
    filter_upwards [PontryaginDual.coeFn_prodCirclePlancherelEquiv_toLp μK
        (hgtw_cont.integrable_of_hasCompactSupport hgtw_supp) hgtw_mem,
      coeFn_twistDualCLM τ μK y (qrPlancherel μK (hg_mem.toLp g)),
      (quasiMeasurePreserving_dualShear τ μK y).ae_eq_comp
        (PontryaginDual.coeFn_prodCirclePlancherelEquiv_toLp μK
          (hg_cont.integrable_of_hasCompactSupport hg_supp) hg_mem)] with ⟨k', n'⟩ hp1 hp2 hp3
    dsimp only [Function.comp_apply] at hp3; rw [dualShear_apply] at hp3
    rw [htw_eq, hp1, hp2, hp3, integral_prod _ (integrable_qr_char μK hgtw_cont hgtw_supp k' n'),
      integral_prod _ (integrable_qr_char μK hg_cont hg_supp _ n')]
    have hinner (ξ : PontryaginDual K) : (∫ t : Circle, gtw (ξ, t) * star (ξ k' : ℂ) *
        star ((t ^ n' : Circle) : ℂ) ∂TauCeti.haarProb Circle) = ∫ t : Circle,
          g (dualAction τ y.right⁻¹ ξ, t) * star (ξ (k' * y.left ^ n') : ℂ) *
            star ((t ^ n' : Circle) : ℂ) ∂TauCeti.haarProb Circle := by
      have hlhs : (∫ t : Circle, gtw (ξ, t) * star (ξ k' : ℂ) * star ((t ^ n' : Circle) : ℂ)
          ∂TauCeti.haarProb Circle) = ∫ t : Circle,
            g (dualAction τ y.right⁻¹ ξ, (ξ y.left)⁻¹ * t) * star (ξ k' : ℂ) *
              star ((t ^ n' : Circle) : ℂ) ∂TauCeti.haarProb Circle :=
        integral_congr_ae (.of_forall fun t ↦ by
          dsimp only [gtw]
          rw [gwhTwistAut_apply, gTau_inv_right, gTau_inv_left, dualAction_apply_apply, inv_inv,
            ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply, map_inv ξ])
      rw [hlhs, ← integral_mul_left_eq_self (μ := TauCeti.haarProb Circle)
        (fun t : Circle ↦ g (dualAction τ y.right⁻¹ ξ, (ξ y.left)⁻¹ * t) *
          star (ξ k' : ℂ) * star ((t ^ n' : Circle) : ℂ)) (ξ y.left)]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      have hz : ξ (k' * y.left ^ n') = ξ k' * (ξ y.left) ^ n' := by rw [map_mul, map_zpow]
      dsimp only; rw [inv_mul_cancel_left, mul_zpow, hz, Circle.coe_mul, Circle.coe_mul,
        star_mul', star_mul']; ring
    simp_rw [hinner]
    let φ := SemidirectProduct.continuousMulEquivOfContinuousAction (dualAction τ) y.right⁻¹
    let F_ξ : PontryaginDual K → ℂ := fun η ↦ ∫ t : Circle, g (η, t) *
      star (η (τ y.right⁻¹ (k' * y.left ^ n')) : ℂ) *
      star ((t ^ n' : Circle) : ℂ) ∂TauCeti.haarProb Circle
    have hpt (ξ : PontryaginDual K) : (∫ t : Circle, g (dualAction τ y.right⁻¹ ξ, t) *
        star (ξ (k' * y.left ^ n') : ℂ) *
        star ((t ^ n' : Circle) : ℂ) ∂TauCeti.haarProb Circle) = F_ξ (φ ξ) :=
      integral_congr_ae (.of_forall fun t ↦ by
        have hξ : ξ (k' * y.left ^ n') = (φ ξ) (τ y.right⁻¹ (k' * y.left ^ n')) := by
          rw [SemidirectProduct.continuousMulEquivOfContinuousAction_apply,
            dualAction_apply_apply, inv_inv, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel,
            map_one, MulAut.one_apply]
        dsimp only [F_ξ]; rw [hξ, ← SemidirectProduct.continuousMulEquivOfContinuousAction_apply
          (dualAction τ) y.right⁻¹ ξ])
    simp_rw [hpt]
    rw [MeasureTheory.integral_comp_mulEquiv (PontryaginDual.dualMeasure μK) φ F_ξ,
      Complex.real_smul, mulEquivHaarChar_dualAction_eq_deltaH, map_inv,
      Units.val_inv_eq_inv_val, NNReal.coe_inv, inv_inv]
  filter_upwards [coeFn_twistDualCLM τ μK y (qrPlancherel μK f)] with p hp
  change (⇑(qrPlancherel μK (twistPullback τ μK y f)) : K × ℤ → ℂ) p = _; rw [hfl]; exact hp

omit [IsTopologicalGroup K] [LocallyCompactSpace K] [T2Space K] [SecondCountableTopology K]
  [μK.IsHaarMeasure] in
private lemma memLp_mul_dualChar (u : PontryaginDual K × Circle) (F : Lp ℂ 2 (qrDualMeasure μK)) :
    MemLp (fun p : K × ℤ ↦
      star ((u.2 ^ p.2 : Circle) : ℂ) * star (u.1 p.1 : ℂ) * (F : K × ℤ → ℂ) p)
      2 (qrDualMeasure μK) :=
  (Lp.memLp F).mono ((((continuous_star.comp (continuous_subtype_val.comp
    ((continuous_of_discreteTopology : Continuous fun n : ℤ ↦ u.2 ^ n).comp continuous_snd))).mul
    (continuous_star.comp (continuous_subtype_val.comp
      ((map_continuous u.1).comp continuous_fst)))).aestronglyMeasurable).mul
    (Lp.aestronglyMeasurable F)) (.of_forall fun p ↦ by
    rw [norm_mul, norm_mul, norm_star, norm_star, Circle.norm_coe, Circle.norm_coe,
      one_mul, one_mul])

private noncomputable def shiftDualCLM (u : PontryaginDual K × Circle) :
    Lp ℂ 2 (qrDualMeasure μK) →L[ℂ] Lp ℂ 2 (qrDualMeasure μK) :=
  let m := memLp_mul_dualChar μK u
  LinearMap.mkContinuous
    { toFun := fun F ↦ (m F).toLp _
      map_add' := fun F G ↦ Lp.ext <| by
        filter_upwards [(m (F + G)).coeFn_toLp, Lp.coeFn_add ((m F).toLp _) ((m G).toLp _),
          (m F).coeFn_toLp, (m G).coeFn_toLp, Lp.coeFn_add F G] with p h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
      map_smul' := fun r F ↦ Lp.ext <| by
        filter_upwards [(m (r • F)).coeFn_toLp, Lp.coeFn_smul r ((m F).toLp _),
          (m F).coeFn_toLp, Lp.coeFn_smul r F] with p h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]; ring }
    1 fun F ↦ by
      change ‖(m F).toLp _‖ ≤ 1 * ‖F‖; rw [one_mul, Lp.norm_toLp]
      refine (ENNReal.toReal_mono (Lp.memLp F).eLpNorm_lt_top.ne
        (eLpNorm_mono (m F).aestronglyMeasurable fun p ↦ ?_)).trans_eq (Lp.norm_def F).symm
      rw [norm_mul, norm_mul, norm_star, norm_star, Circle.norm_coe, Circle.norm_coe,
        one_mul, one_mul]

private lemma coeFn_plancherel_baseShift
    [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)]
    (u : PontryaginDual K × Circle) (f : Lp ℂ 2 (qrBaseMeasure μK)) :
    (⇑(qrPlancherel μK (baseShiftLI μK u f)) : K × ℤ → ℂ) =ᵐ[qrDualMeasure μK]
      fun p ↦ star ((u.2 ^ p.2 : Circle) : ℂ) * star (u.1 p.1 : ℂ) *
        (⇑(qrPlancherel μK f) : K × ℤ → ℂ) p := by
  have hfl : qrPlancherel μK (baseShiftLI μK u f) = shiftDualCLM μK u (qrPlancherel μK f) := by
    refine plancherel_comp_eq_of_cc μK (baseShiftLI μK u).toContinuousLinearMap
      (shiftDualCLM μK u) (fun g hg_cont hg_supp hg_mem ↦ Lp.ext ?_) f
    let gsh : PontryaginDual K × Circle → ℂ := fun q ↦ g (q * u⁻¹)
    have hgsh_cont : Continuous gsh := hg_cont.comp (continuous_id.mul continuous_const)
    have hgsh_supp : HasCompactSupport gsh := hg_supp.comp_homeomorph (Homeomorph.mulRight u⁻¹)
    have hgsh_mem : MemLp gsh 2 (qrBaseMeasure μK) := hgsh_cont.memLp_of_hasCompactSupport hgsh_supp
    have hsh_eq : (baseShiftLI μK u).toContinuousLinearMap (hg_mem.toLp g) =
        hgsh_mem.toLp gsh := Lp.ext <| by
      filter_upwards [coeFn_baseShiftLI μK u (hg_mem.toLp g), hgsh_mem.coeFn_toLp,
        (measurePreserving_mul_right_base μK u⁻¹).quasiMeasurePreserving.ae_eq_comp
          hg_mem.coeFn_toLp] with q h1 h2 h3; exact h1.trans (h3.trans h2.symm)
    filter_upwards [PontryaginDual.coeFn_prodCirclePlancherelEquiv_toLp μK
        (hgsh_cont.integrable_of_hasCompactSupport hgsh_supp) hgsh_mem,
      (memLp_mul_dualChar μK u (qrPlancherel μK (hg_mem.toLp g))).coeFn_toLp,
      PontryaginDual.coeFn_prodCirclePlancherelEquiv_toLp μK
        (hg_cont.integrable_of_hasCompactSupport hg_supp) hg_mem] with p hp1 hp2 hp3
    rw [hsh_eq, hp1]
    change _ = (⇑(shiftDualCLM μK u (qrPlancherel μK (hg_mem.toLp g))) : K × ℤ → ℂ) p
    rw [show (⇑(shiftDualCLM μK u (qrPlancherel μK (hg_mem.toLp g))) : K × ℤ → ℂ) p = _ from hp2,
      hp3, ← integral_mul_left_eq_self (μ := qrBaseMeasure μK)
        (fun q : PontryaginDual K × Circle ↦
          gsh q * star (q.1 p.1 : ℂ) * star ((q.2 ^ p.2 : Circle) : ℂ)) u, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun q ↦ ?_)
    have hgsh_q : gsh (u * q) = g q := by
      change g ((u * q) * u⁻¹) = g q; rw [mul_comm u q, mul_inv_cancel_right]
    dsimp only; rw [hgsh_q]
    change g q * star (((u * q).1) p.1 : ℂ) * star ((((u * q).2) ^ p.2 : Circle) : ℂ) = _
    rw [Prod.fst_mul, Prod.snd_mul, PontryaginDual.mul_apply, Circle.coe_mul, star_mul',
      mul_zpow, Circle.coe_mul, star_mul']; ring
  filter_upwards [(memLp_mul_dualChar μK u (qrPlancherel μK f)).coeFn_toLp] with p hp
  rw [hfl]; exact hp

/-- **Equation (3.5) (`ssquar.int._GWH.tex`, line 218)**:
Plancherel intertwining formula for the quasi-regular representation `quasiRegularRep`. -/
theorem coeFn_plancherel_quasiRegularRep
    [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)]
    (x : GWHGroup H K τ)
    (f : Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle))) :
    (⇑(PontryaginDual.prodCirclePlancherelEquiv μK
      ((quasiRegularRep τ μK x : _ →L[ℂ] _) f)) : K × ℤ → ℂ) =ᵐ[
        μK.prod (Measure.count : Measure ℤ)]
      fun p ↦ Complex.ofReal (((deltaH τ (gwhH x) : ℝ≥0) : ℝ) ^ (-1 / 2 : ℝ)) *
        star ((gwhZ x ^ p.2 : Circle) : ℂ) * star (gwhOmega x p.1 : ℂ) *
        (⇑(PontryaginDual.prodCirclePlancherelEquiv μK
          (twistPullback τ μK x.right f)) : K × ℤ → ℂ) p := by
  let c : ℂ := Complex.ofReal (((deltaH τ (gwhH x) : ℝ≥0) : ℝ) ^ (-1 / 2 : ℝ))
  have hsmul : (quasiRegularRep τ μK x : _ →L[ℂ] _) f =
      c • baseShiftLI μK x.left (twistPullback τ μK x.right f) := by
    rw [quasiRegularRep_apply]; rfl
  rw [hsmul, map_smul]
  filter_upwards [Lp.coeFn_smul c (qrPlancherel μK (baseShiftLI μK x.left
    (twistPullback τ μK x.right f))),
    coeFn_plancherel_baseShift μK x.left (twistPullback τ μK x.right f)] with p hp1 hp2
  change _ = c * star ((x.left.2 ^ p.2 : Circle) : ℂ) * star (x.left.1 p.1 : ℂ) * _
  rw [hp1, Pi.smul_apply, smul_eq_mul, hp2]; ring

end PlancherelIntertwining

/-! ### 3. Continuous Wavelet Transform for $\rho$ and Theorem 3.6(i) -/

section ContinuousWaveletTransform

variable {H K : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
  [T2Space K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)]
  (τ : H →* MulAut K) [SemidirectProduct.ContinuousAction τ]
  (μK : Measure K) [μK.IsHaarMeasure]

/-- Continuous wavelet transform $W_\psi f(x) = \langle f, \rho(x)\psi \rangle$ associated with the
quasi-regular representation $\rho$ (`ssquar.int._GWH.tex`, line 224). Note that Lean's complex
inner product `⟪u, v⟫_ℂ` is conjugate-linear in `u` and linear in `v`. -/
noncomputable def cwtQuasiRegular
    (ψ f : Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle)))
    (x : GWHGroup H K τ) : ℂ :=
  ⟪(quasiRegularRep τ μK x : _ →L[ℂ] _) ψ, f⟫_ℂ

/-- Definitional unfolding of `cwtQuasiRegular`. -/
theorem cwtQuasiRegular_def
    (ψ f : Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle)))
    (x : GWHGroup H K τ) :
    cwtQuasiRegular τ μK ψ f x = ⟪(quasiRegularRep τ μK x : _ →L[ℂ] _) ψ, f⟫_ℂ := by rfl

/-- Evaluation of `cwtQuasiRegular` using `quasiRegularLIE`. -/
@[simp]
theorem cwtQuasiRegular_apply
    (ψ f : Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle)))
    (x : GWHGroup H K τ) :
    cwtQuasiRegular τ μK ψ f x = ⟪quasiRegularLIE τ μK x ψ, f⟫_ℂ := by
  rw [cwtQuasiRegular_def, quasiRegularRep_apply]

/-- Continuity of the continuous wavelet transform $x \mapsto W_\psi f(x)$ on $\mathbb{H}(G_\tau)$.
-/
theorem continuous_cwtQuasiRegular
    (ψ f : Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle))) :
    Continuous (cwtQuasiRegular τ μK ψ f) :=
  (continuous_quasiRegularRep_apply τ μK ψ).inner continuous_const

/-- Plancherel inner-product form of `cwtQuasiRegular`. -/
theorem cwtQuasiRegular_eq_inner_plancherel
    (ψ f : Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle)))
    (x : GWHGroup H K τ) :
    cwtQuasiRegular τ μK ψ f x =
      ⟪PontryaginDual.prodCirclePlancherelEquiv μK ((quasiRegularRep τ μK x : _ →L[ℂ] _) ψ),
        PontryaginDual.prodCirclePlancherelEquiv μK f⟫_ℂ :=
  ((PontryaginDual.prodCirclePlancherelEquiv μK).inner_map_map _ _).symm

/-- **Theorem 3.6(i)** (`ssquar.int._GWH.tex`, lines 223–232): explicit Plancherel integral
formula for the continuous wavelet transform $W_\psi f(h, k, \omega, z)$ for all
$\psi, f \in L^2(\widehat{K} \times \mathbb{T})$. -/
theorem cwtQuasiRegular_eq_integral
    (h : H) (k : K) (ω : PontryaginDual K) (z : Circle)
    (ψ f : Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle))) :
    cwtQuasiRegular τ μK ψ f (mkGWH h k ω z) =
      Complex.ofReal (((deltaH τ h : ℝ≥0) : ℝ) ^ (-1 / 2 : ℝ)) *
        ∫ p : K × ℤ,
          (⇑(PontryaginDual.prodCirclePlancherelEquiv μK f) : K × ℤ → ℂ) p *
            ((z ^ p.2 : Circle) : ℂ) * (ω p.1 : ℂ) *
            star ((⇑(PontryaginDual.prodCirclePlancherelEquiv μK
              (twistPullback τ μK ⟨k, h⟩ ψ)) : K × ℤ → ℂ) p)
          ∂(μK.prod (Measure.count : Measure ℤ)) := by
  rw [cwtQuasiRegular_eq_inner_plancherel, L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_plancherel_quasiRegularRep τ μK (mkGWH h k ω z) ψ] with p hp
  have h4 : (mkGWH (τ := τ) h k ω z).right = ⟨k, h⟩ :=
    SemidirectProduct.ext (gwhK_mkGWH h k ω z) (gwhH_mkGWH h k ω z)
  rw [hp, gwhH_mkGWH, gwhZ_mkGWH, gwhOmega_mkGWH, h4, RCLike.inner_apply]
  simp only [_root_.map_mul, Complex.conj_ofReal, ← RCLike.star_def, star_star]; ring

/-- **Fiberwise Plancherel norm identity (Eq. (3.6), line 241 of `ssquar.int._GWH.tex`)**:
for fixed $(h, k) \in H \times K$, integrating $|W_\psi f(h, k, \omega, z)|^2$ over
$\widehat{K} \times \mathbb{T}$ gives $\delta_H(h)^{-1} \int_{K \times \mathbb{Z}}
|\hat{f}(k', n')|^2 |\widehat{\psi \circ \theta_{(h,k)^{-1}}}(k', n')|^2$. -/
theorem lintegral_cwtQuasiRegular_fiber
    (h : H) (k : K)
    (ψ f : Lp ℂ 2 ((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle))) :
    ∫⁻ q : PontryaginDual K × Circle,
        ‖cwtQuasiRegular τ μK ψ f (mkGWH h k q.1 q.2)‖ₑ ^ (2 : ℝ)
        ∂((PontryaginDual.dualMeasure μK).prod (TauCeti.haarProb Circle)) =
      ((deltaH τ h : ℝ≥0) : ℝ≥0∞)⁻¹ *
        ∫⁻ p : K × ℤ,
          ‖(⇑(PontryaginDual.prodCirclePlancherelEquiv μK f) : K × ℤ → ℂ) p‖ₑ ^ (2 : ℝ) *
            ‖(⇑(PontryaginDual.prodCirclePlancherelEquiv μK
              (twistPullback τ μK ⟨k, h⟩ ψ)) : K × ℤ → ℂ) p‖ₑ ^ (2 : ℝ)
          ∂(μK.prod (Measure.count : Measure ℤ)) := by
  let νKM : Measure (K × Multiplicative ℤ) := μK.prod (Measure.count : Measure (Multiplicative ℤ))
  let _ : MeasurableSpace (PontryaginDual (K × Multiplicative ℤ)) := borel _
  have _ : BorelSpace (PontryaginDual (K × Multiplicative ℤ)) := ⟨rfl⟩
  let _ : MeasurableSpace (PontryaginDual (Multiplicative ℤ)) := borel _
  have _ : BorelSpace (PontryaginDual (Multiplicative ℤ)) := ⟨rfl⟩
  have _ : SecondCountableTopology (PontryaginDual (Multiplicative ℤ)) :=
    TauCeti.circleEquivPontryaginDualInt.toHomeomorph.symm.isEmbedding.secondCountableTopology
  have _ : SigmaFinite (PontryaginDual.dualMeasure (Measure.count : Measure (Multiplicative ℤ))) :=
    by rw [PontryaginDual.dualMeasure_count_eq_haarProb]; infer_instance
  let eZ : ℤ ≃ᵐ Multiplicative ℤ := (PontryaginDual.toMultiplicativeHomeomorph ℤ).toMeasurableEquiv
  let eKM : K × ℤ ≃ᵐ K × Multiplicative ℤ := (MeasurableEquiv.refl K).prodCongr eZ
  have heZ : MeasurePreserving ⇑eZ (Measure.count : Measure ℤ) Measure.count :=
    ⟨eZ.measurable, Measure.ext fun s hs ↦ by
      rw [Measure.map_apply eZ.measurable hs, Measure.count_apply (eZ.measurable hs),
        Measure.count_apply hs, show (⇑eZ ⁻¹' s) = ⇑eZ.symm '' s from
          (eZ.toEquiv.image_symm_eq_preimage s).symm, eZ.symm.injective.encard_image]⟩
  have heKM_mp : MeasurePreserving eKM (qrDualMeasure μK) νKM := (MeasurePreserving.id μK).prod heZ
  let F : K × ℤ → ℂ := fun p ↦ (⇑(qrPlancherel μK f) : K × ℤ → ℂ) p *
    star ((⇑(qrPlancherel μK (twistPullback τ μK ⟨k, h⟩ ψ)) : K × ℤ → ℂ) p)
  have hF'_int : Integrable (F ∘ eKM.symm) νKM :=
    (heKM_mp.symm eKM).integrable_comp_emb eKM.symm.measurableEmbedding |>.mpr <|
      (Lp.memLp (qrPlancherel μK f)).integrable_mul
        (Lp.memLp (qrPlancherel μK (twistPullback τ μK ⟨k, h⟩ ψ))).star
  let eC := TauCeti.circleEquivPontryaginDualInt.toHomeomorph
  let eP := (PontryaginDual.prodMulEquiv K (Multiplicative ℤ)).symm.toHomeomorph
  let Φ : PontryaginDual K × Circle ≃ₜ PontryaginDual (K × Multiplicative ℤ) :=
    ((Homeomorph.inv _).prodCongr (Homeomorph.inv _)).trans
      (((Homeomorph.refl _).prodCongr eC).trans eP)
  have hΦ_mp : MeasurePreserving Φ (qrBaseMeasure μK) (PontryaginDual.dualMeasure νKM) := by
    have _ : (PontryaginDual.dualMeasure μK).IsInvInvariant :=
      Measure.IsHaarMeasure.isInvInvariant_of_regular _
    have _ : (TauCeti.haarProb Circle).IsInvInvariant :=
      Measure.IsHaarMeasure.isInvInvariant_of_regular _
    have hmp_Z : MeasurePreserving eC (TauCeti.haarProb Circle)
        (PontryaginDual.dualMeasure (Measure.count : Measure (Multiplicative ℤ))) := by
      have _ := TauCeti.circleEquivPontryaginDualInt.isHaarMeasure_map (TauCeti.haarProb Circle)
      have _ : IsProbabilityMeasure ((TauCeti.haarProb Circle).map eC) :=
        (Measure.isProbabilityMeasure_map_iff eC.continuous.aemeasurable).mpr inferInstance
      rw [PontryaginDual.dualMeasure_count_eq_haarProb (Multiplicative ℤ),
        ← Measure.isHaarMeasure_eq_of_isProbabilityMeasure ((TauCeti.haarProb Circle).map eC)
          (TauCeti.haarProb (PontryaginDual (Multiplicative ℤ)))]
      exact eC.continuous.measurable.measurePreserving _
    have hmp_prod : MeasurePreserving eP ((PontryaginDual.dualMeasure μK).prod
          (PontryaginDual.dualMeasure (Measure.count : Measure (Multiplicative ℤ))))
        (PontryaginDual.dualMeasure νKM) := by
      rw [PontryaginDual.dualMeasure_prod μK (Measure.count : Measure (Multiplicative ℤ))]
      exact eP.continuous.measurable.measurePreserving _
    exact (hmp_prod.comp ((MeasurePreserving.id _).prod hmp_Z)).comp
      ((Measure.measurePreserving_inv _).prod (Measure.measurePreserving_inv _))
  have hl1_eq (q : PontryaginDual K × Circle) :
      cwtQuasiRegular τ μK ψ f (mkGWH h k q.1 q.2) =
        Complex.ofReal (((deltaH τ h : ℝ≥0) : ℝ) ^ (-1 / 2 : ℝ)) *
          PontryaginDual.l1FourierTransform νKM (F ∘ eKM.symm) (Φ q) := by
    rw [cwtQuasiRegular_eq_integral]; congr 1
    rw [PontryaginDual.l1FourierTransform_def,
      ← heKM_mp.integral_comp' (g := fun u ↦ (F ∘ eKM.symm) u * star ((Φ q u : Circle) : ℂ))]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    have hΦq : Φ q (eKM p) = (q.1 p.1)⁻¹ * (q.2 ^ p.2)⁻¹ := by
      change ((PontryaginDual.prodMulEquiv K (Multiplicative ℤ)).symm
        (q.1⁻¹, TauCeti.circleEquivPontryaginDualInt q.2⁻¹) (p.1, Multiplicative.ofAdd p.2)) = _
      rw [PontryaginDual.prodMulEquiv_symm_apply,
        TauCeti.circleEquivPontryaginDualInt_apply_apply, toAdd_ofAdd, inv_zpow]; rfl
    dsimp only [F, Function.comp_apply]
    rw [hΦq, Circle.coe_mul, star_mul', Circle.coe_inv_eq_conj, Circle.coe_inv_eq_conj,
      RCLike.star_def, Complex.conj_conj, Complex.conj_conj, eKM.symm_apply_apply]; ring
  have hsc_enorm : ‖Complex.ofReal (((deltaH τ h : ℝ≥0) : ℝ) ^ (-1 / 2 : ℝ))‖ₑ ^ (2 : ℝ) =
      ((deltaH τ h : ℝ≥0) : ℝ≥0∞)⁻¹ := by
    have hpos : (0 : ℝ) < (deltaH τ h : ℝ≥0) :=
      NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul hpos.le, show (-1 / 2 : ℝ) * 2 = -1 by norm_num, Real.rpow_neg_one,
      ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_coe_nnreal]
  calc ∫⁻ q : PontryaginDual K × Circle,
        ‖cwtQuasiRegular τ μK ψ f (mkGWH h k q.1 q.2)‖ₑ ^ (2 : ℝ) ∂(qrBaseMeasure μK)
      = ((deltaH τ h : ℝ≥0) : ℝ≥0∞)⁻¹ * ∫⁻ q : PontryaginDual K × Circle,
          ‖PontryaginDual.l1FourierTransform νKM (F ∘ eKM.symm) (Φ q)‖ₑ ^ (2 : ℝ)
          ∂(qrBaseMeasure μK) := by
        rw [← lintegral_const_mul' ((deltaH τ h : ℝ≥0) : ℝ≥0∞)⁻¹
            (fun q : PontryaginDual K × Circle ↦
              ‖PontryaginDual.l1FourierTransform νKM (F ∘ eKM.symm) (Φ q)‖ₑ ^ (2 : ℝ))
            (ENNReal.inv_ne_top.mpr (ENNReal.coe_ne_zero.mpr (Units.ne_zero _)))]
        exact lintegral_congr fun q ↦ by
          rw [hl1_eq q, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hsc_enorm]
    _ = ((deltaH τ h : ℝ≥0) : ℝ≥0∞)⁻¹ *
          ∫⁻ u : K × Multiplicative ℤ, ‖(F ∘ eKM.symm) u‖ₑ ^ (2 : ℝ) ∂νKM := by
        rw [← PontryaginDual.lintegral_enorm_sq_l1FourierTransform_eq νKM hF'_int]
        exact congrArg _ (hΦ_mp.lintegral_comp_emb Φ.toMeasurableEquiv.measurableEmbedding
          (fun γ ↦ ‖PontryaginDual.l1FourierTransform νKM (F ∘ eKM.symm) γ‖ₑ ^ (2 : ℝ)))
    _ = ((deltaH τ h : ℝ≥0) : ℝ≥0∞)⁻¹ * ∫⁻ p : K × ℤ, ‖(⇑(qrPlancherel μK f) : K × ℤ → ℂ) p‖ₑ
          ^ (2 : ℝ) * ‖(⇑(qrPlancherel μK (twistPullback τ μK ⟨k, h⟩ ψ)) : K × ℤ → ℂ) p‖ₑ
          ^ (2 : ℝ) ∂(qrDualMeasure μK) := by
        refine congrArg _ ?_
        rw [← heKM_mp.lintegral_comp_emb eKM.measurableEmbedding
          (fun u ↦ ‖(F ∘ eKM.symm) u‖ₑ ^ (2 : ℝ))]
        refine lintegral_congr fun p ↦ ?_; dsimp only [F, Function.comp_apply]
        rw [eKM.symm_apply_apply, eNorm_mul,
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
        simp_rw [← ofReal_norm, norm_star]

end ContinuousWaveletTransform

end Papers.arxiv_2102_08719
