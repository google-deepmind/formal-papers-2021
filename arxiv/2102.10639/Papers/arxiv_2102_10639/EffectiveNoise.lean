module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sina Rezaei Aghdam, Ehsan Amid, Marija
   Furdek, Alexandre Graell i Amat, "Privacy-Preserving Wireless Federated Learning Exploiting
   Inherent Hardware Impairments", arXiv:2102.10639 (v2), https://arxiv.org/abs/2102.10639.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_10639.SystemModel
public import PaperLib.InformationTheory.DifferentialPrivacy.GaussianComposition
public import TauCeti.Probability.Distributions.Gaussian.Affine

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Effective Noise Gaussian Law, Physical Channel Process, and Differential Privacy

This module formalizes Sections II-C and II-D of Sina Rezaei Aghdam, Ehsan Amid, Marija Furdek,
and Alexandre Graell i Amat (`arXiv:2102.10639v2`), proving via characteristic functions that the
sum of receiver thermal noise and $K$ independent power-dependent hardware-distortion vectors has
exact isotropic Gaussian distribution $\mathcal{N}(\mathbf{0}, (\sigma^{(t)})^2 \mathbf{I}_d)$,
equating the physical multi-round server observation law with `flObservationLaw`, and formalizing
device-level dataset adjacency, $(\varepsilon, \delta)$-differential privacy, and Dwork--Roth
Lemma 3.17 privacy-loss tail sufficiency.

## Main declarations

- `Papers.«arxiv-2102.10639».deviceDistortionLaw`, `measurable_effectiveNoise`,
  `isProbabilityMeasure_deviceDistortionLaw`, `effectiveNoiseLaw_eq_multivariateGaussian`,
  `multivariateGaussian_effectiveNoiseStd_eq_map_stdGaussian`: joint law of $K$ independent
  hardware-distortion vectors and exact isotropic Gaussian law
  $\mathcal{N}(\mathbf{0}, (\sigma^{(t)})^2 \mathbf{I}_d)$ of `effectiveNoise`.
- `Papers.«arxiv-2102.10639».DeviceAdjacentDatasets`, `DeviceAdjacentDatasets.of_replacement`,
  `DeviceAdjacentDatasets.of_symmDiff_card_eq_one`, `deviceAdjacentDatasets_nonempty`:
  single-sample device adjacency encompassing both fixed-size replacement and add/remove without
  `[DecidableEq Sample]`.
- `Papers.«arxiv-2102.10639».flRoundMean`, `physicalObservationLaw`, `flObservationLaw`,
  `physicalObservationLaw_eq_flObservationLaw`, `IsFLDifferentiallyPrivate`,
  `isApproxIndistinguishable_of_privacyLoss_tail`: equivalence between the physical multi-round
  uplink channel process and `flObservationLaw`, $(\varepsilon, \delta)$-DP, and privacy-loss tail
  sufficiency.

## Source correspondence

From `CAMAD_v1.tex` (`arXiv:2102.10639v2`, Section II,
compiled Eqs. (8)–(13)):

- Eqs. (8)–(10) (`\label{eq:y_t_2}`, `\label{eq:b_k^t}`, `\label{eq:std}`, lines 288–299):
  `deviceDistortionLaw`, `effectiveNoiseLaw_eq_multivariateGaussian`,
  `multivariateGaussian_effectiveNoiseStd_eq_map_stdGaussian`.
- Section II-D & Definition 1, Eq. (11) (`\label{eq:DP}`, lines 308–320):
  `DeviceAdjacentDatasets`, `DeviceAdjacentDatasets.of_replacement`,
  `DeviceAdjacentDatasets.of_symmDiff_card_eq_one`, `flRoundMean`, `physicalObservationLaw`,
  `flObservationLaw`, `physicalObservationLaw_eq_flObservationLaw`, `IsFLDifferentiallyPrivate`.
- Eqs. (12)–(13) (`\label{eq:DP_loss_prob}`, `\label{eq:DPLoss}`, lines 322–330):
  `isApproxIndistinguishable_of_privacyLoss_tail`.

## Formalization notes

None in Sections II-C–II-D (see `## Formalization Notes` in `Papers/arxiv-2102.10639/README.md`
for Sections III–IV).
-/

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2102_10639

public section

/-! ### Exact Gaussian distribution of the effective noise $\boldsymbol{w}_{\mathrm{eff}}^{(t)}$ -/

section EffectiveNoiseGaussian

/-- Recursive joint distribution on $\mathrm{Fin}\,K \to \mathbb{R}^d$ of $K$ independent
isotropic hardware-distortion vectors $\boldsymbol{e}_k \sim \mathcal{N}(\mathbf{0}, v_k
\mathbf{I}_d)$. -/
@[expose] noncomputable def deviceDistortionLaw (d : ℕ) :
    ∀ {K : ℕ}, (Fin K → ℝ) → Measure (Fin K → EuclideanSpace ℝ (Fin d))
  | 0, _ => Measure.dirac Fin.elim0
  | K + 1, v =>
    (deviceDistortionLaw d (fun k ↦ v k.castSucc)).bind fun e ↦
      (multivariateGaussian 0 (v (Fin.last K) • (1 : Matrix (Fin d) (Fin d) ℝ))).map
        (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) e)

private lemma measurable_snocVec {d K : ℕ} :
    Measurable (fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) p.1 p.2) := by
  refine Measurable.of_eval fun i ↦ ?_
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa using measurable_snd
  · simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply (X := fun _ : Fin K ↦ EuclideanSpace ℝ (Fin d)) j).comp
      measurable_fst

/-- Joint measurability of `effectiveNoise` in `(w, e)`. -/
lemma measurable_effectiveNoise {K d : ℕ} (hAbs : Fin K → ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × (Fin K → EuclideanSpace ℝ (Fin d)) ↦
      effectiveNoise hAbs p.2 p.1) := by
  simp_rw [effectiveNoise_def]
  exact measurable_fst.add (Finset.measurable_sum Finset.univ fun k _ ↦
    ((measurable_pi_apply (X := fun _ : Fin K ↦ EuclideanSpace ℝ (Fin d)) k).comp
      measurable_snd).const_smul (hAbs k))

private lemma measurable_distortionStep {d K : ℕ} (vLast : ℝ) :
    Measurable (fun e : Fin K → EuclideanSpace ℝ (Fin d) ↦
      (multivariateGaussian 0 (vLast • (1 : Matrix (Fin d) (Fin d) ℝ))).map
        (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) e)) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  have h1 : ∀ e : Fin K → EuclideanSpace ℝ (Fin d),
      Measurable (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) e) := fun e ↦
    measurable_snocVec.comp (measurable_const.prodMk measurable_id)
  simp_rw [Measure.map_apply (h1 _) hA]
  exact measurable_measure_prodMk_left (measurable_snocVec hA)

/-- `deviceDistortionLaw d v` is a probability measure for all $d, K$ and variances $v$. -/
lemma isProbabilityMeasure_deviceDistortionLaw (d : ℕ) :
    ∀ {K : ℕ} (v : Fin K → ℝ), IsProbabilityMeasure (deviceDistortionLaw d v)
  | 0, _ => by
    rw [deviceDistortionLaw]
    infer_instance
  | K + 1, v => by
    rw [deviceDistortionLaw]
    have _ : IsProbabilityMeasure (deviceDistortionLaw d (fun k ↦ v k.castSucc)) :=
      isProbabilityMeasure_deviceDistortionLaw d _
    refine MeasureTheory.isProbabilityMeasure_bind
      (measurable_distortionStep (v (Fin.last K))).aemeasurable
      (Eventually.of_forall fun e ↦ ?_)
    have h1 : Measurable (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) e) :=
      measurable_snocVec.comp (measurable_const.prodMk measurable_id)
    exact (Measure.isProbabilityMeasure_map_iff h1.aemeasurable).mpr inferInstance

private lemma add_multivariateGaussian_isotropic {d : ℕ} {v₁ v₂ : ℝ}
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) :
    ((multivariateGaussian 0 (v₁ • (1 : Matrix (Fin d) (Fin d) ℝ))).prod
      (multivariateGaussian 0 (v₂ • (1 : Matrix (Fin d) (Fin d) ℝ)))).map
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 + p.2) =
      multivariateGaussian 0 ((v₁ + v₂) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  have hS₁ : (v₁ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hv₁
  have hS₂ : (v₂ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hv₂
  have hS₁₂ : ((v₁ + v₂) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (add_nonneg hv₁ hv₂)
  have hadd : Measurable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 + p.2) := by fun_prop
  have _ : IsProbabilityMeasure
      (((multivariateGaussian 0 (v₁ • (1 : Matrix (Fin d) (Fin d) ℝ))).prod
        (multivariateGaussian 0 (v₂ • (1 : Matrix (Fin d) (Fin d) ℝ)))).map
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 + p.2)) :=
    (Measure.isProbabilityMeasure_map_iff hadd.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun t : EuclideanSpace ℝ (Fin d) ↦ ?_)
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (⟪z, t⟫ * Complex.I)) := by fun_prop
  rw [charFun_apply, integral_map hadd.aemeasurable hcont.aestronglyMeasurable]
  have hsplit : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      Complex.exp (⟪p.1 + p.2, t⟫ * Complex.I) =
        Complex.exp (⟪p.1, t⟫ * Complex.I) * Complex.exp (⟪p.2, t⟫ * Complex.I) := fun p ↦ by
    rw [inner_add_left, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hint : Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (⟪p.1, t⟫ * Complex.I) * Complex.exp (⟪p.2, t⟫ * Complex.I))
      ((multivariateGaussian 0 (v₁ • (1 : Matrix (Fin d) (Fin d) ℝ))).prod
        (multivariateGaussian 0 (v₂ • (1 : Matrix (Fin d) (Fin d) ℝ)))) := by
    refine Integrable.mul_prod
      (f := fun x : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (⟪x, t⟫ * Complex.I))
      (g := fun y : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (⟪y, t⟫ * Complex.I)) ?_ ?_
    · exact Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun x ↦ by
        rw [Complex.norm_exp_ofReal_mul_I])
    · exact Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun y ↦ by
        rw [Complex.norm_exp_ofReal_mul_I])
  simp_rw [hsplit]
  rw [integral_prod _ hint]
  simp_rw [integral_const_mul, integral_mul_const, ← charFun_apply,
    charFun_multivariateGaussian hS₁, charFun_multivariateGaussian hS₂,
    charFun_multivariateGaussian hS₁₂, ← Complex.exp_add]
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  push_cast
  ring

private lemma effectiveNoiseLaw_inductive {d : ℕ} :
    ∀ {K : ℕ} (v hAbs : Fin K → ℝ) {v₀ : ℝ}, (∀ k, 0 ≤ v k) → 0 ≤ v₀ →
      ((multivariateGaussian 0 (v₀ • (1 : Matrix (Fin d) (Fin d) ℝ))).prod
        (deviceDistortionLaw d v)).map (fun p ↦ effectiveNoise hAbs p.2 p.1) =
        multivariateGaussian 0
          ((v₀ + ∑ k : Fin K, v k * (hAbs k) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))
  | 0, _, hAbs, _, _, _ => by
    have hmap : (fun p : EuclideanSpace ℝ (Fin d) × (Fin 0 → EuclideanSpace ℝ (Fin d)) ↦
        effectiveNoise hAbs p.2 p.1) = Prod.fst := by
      funext p
      simp [effectiveNoise_def]
    rw [deviceDistortionLaw, hmap, Measure.map_fst_prod]
    simp
  | K + 1, v, hAbs, v₀, hv, hv₀ => by
    have _ : IsProbabilityMeasure (deviceDistortionLaw d v) :=
      isProbabilityMeasure_deviceDistortionLaw d v
    have _ : IsProbabilityMeasure (deviceDistortionLaw d (fun k ↦ v k.castSucc)) :=
      isProbabilityMeasure_deviceDistortionLaw d _
    let μ₀ := multivariateGaussian 0 (v₀ • (1 : Matrix (Fin d) (Fin d) ℝ))
    let μE := deviceDistortionLaw d (fun k ↦ v k.castSucc)
    let μLast := multivariateGaussian 0 (v (Fin.last K) • (1 : Matrix (Fin d) (Fin d) ℝ))
    let F : (EuclideanSpace ℝ (Fin d) × (Fin K → EuclideanSpace ℝ (Fin d))) ×
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun q ↦ effectiveNoise (fun k ↦ hAbs k.castSucc) q.1.2 q.1.1 +
        hAbs (Fin.last K) • q.2
    have hF : Measurable F :=
      ((measurable_effectiveNoise (fun k ↦ hAbs k.castSucc)).comp measurable_fst).add
        (measurable_snd.const_smul (hAbs (Fin.last K)))
    have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) ×
        (Fin (K + 1) → EuclideanSpace ℝ (Fin d)) ↦ effectiveNoise hAbs p.2 p.1) :=
      measurable_effectiveNoise hAbs
    have hprod_eq : (μ₀.prod (deviceDistortionLaw d v)).map (fun p ↦ effectiveNoise hAbs p.2 p.1) =
        ((μ₀.prod μE).prod μLast).map F := by
      refine Measure.ext fun A hA ↦ ?_
      rw [Measure.map_apply h1 hA, Measure.map_apply hF hA,
        Measure.prod_apply (h1 hA), Measure.prod_apply (hF hA),
        lintegral_prod _ (measurable_measure_prodMk_left (hF hA)).aemeasurable]
      refine lintegral_congr fun w ↦ ?_
      dsimp only [deviceDistortionLaw, μE, μLast]
      rw [Measure.bind_apply (measurable_prodMk_left (h1 hA))
        (measurable_distortionStep (v (Fin.last K))).aemeasurable]
      refine lintegral_congr fun e ↦ ?_
      have hsnoc : Measurable (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) e) :=
        measurable_snocVec.comp (measurable_const.prodMk measurable_id)
      rw [Measure.map_apply hsnoc (measurable_prodMk_left (h1 hA))]
      congr 1
      ext g
      simp only [Set.mem_preimage, effectiveNoise_def, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
        Fin.snoc_last, F]
      abel_nf
    have hscale : μLast.map (fun g : EuclideanSpace ℝ (Fin d) ↦ hAbs (Fin.last K) • g) =
        multivariateGaussian 0
          ((v (Fin.last K) * (hAbs (Fin.last K)) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
      have hSLast : (v (Fin.last K) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
        Matrix.PosSemidef.one.smul (hv (Fin.last K))
      have hlin := TauCeti.Probability.map_add_smul_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin d)) hSLast (0 : EuclideanSpace ℝ (Fin d)) (hAbs (Fin.last K))
      simp only [zero_add, smul_zero, smul_smul] at hlin
      convert hlin using 3
      ring
    have hpair : ((μ₀.prod μE).prod μLast).map F =
        ((multivariateGaussian 0 ((v₀ + ∑ k : Fin K, v k.castSucc * (hAbs k.castSucc) ^ 2) •
          (1 : Matrix (Fin d) (Fin d) ℝ))).prod
        (multivariateGaussian 0
          ((v (Fin.last K) * (hAbs (Fin.last K)) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))).map
          (fun r ↦ r.1 + r.2) := by
      have hm1 := measurable_effectiveNoise (d := d) (fun k ↦ hAbs k.castSucc)
      have hm2 : Measurable (fun g : EuclideanSpace ℝ (Fin d) ↦ hAbs (Fin.last K) • g) :=
        measurable_id.const_smul (hAbs (Fin.last K))
      have hmap_prod := Measure.map_prod_map (μ₀.prod μE) μLast hm1 hm2
      have hcomp : F = (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ r.1 + r.2) ∘
          Prod.map (fun p : EuclideanSpace ℝ (Fin d) × (Fin K → EuclideanSpace ℝ (Fin d)) ↦
            effectiveNoise (fun k ↦ hAbs k.castSucc) p.2 p.1)
            (fun g : EuclideanSpace ℝ (Fin d) ↦ hAbs (Fin.last K) • g) := rfl
      rw [hcomp, ← Measure.map_map (by fun_prop) (hm1.prodMap hm2),
        ← hmap_prod, effectiveNoiseLaw_inductive (fun k ↦ v k.castSucc) (fun k ↦ hAbs k.castSucc)
          (fun k ↦ hv k.castSucc) hv₀, hscale]
    rw [hprod_eq, hpair, add_multivariateGaussian_isotropic
      (add_nonneg hv₀ (Finset.sum_nonneg fun k _ ↦
        mul_nonneg (hv k.castSucc) (sq_nonneg _)))
      (mul_nonneg (hv (Fin.last K)) (sq_nonneg _)),
      Fin.sum_univ_castSucc, ← add_assoc]

/-- Exact Gaussian law of the effective noise $\boldsymbol{w}_{\mathrm{eff}}^{(t)}$:
when $\boldsymbol{w}^{(t)} \sim \mathcal{N}(\mathbf{0}, N_0 \mathbf{I}_d)$ and
$\boldsymbol{e}_k^{(t)} \sim \mathcal{N}(\mathbf{0}, \kappa_k \rho_k^{(t)} \mathbf{I}_d)$
are mutually independent, $\boldsymbol{w}_{\mathrm{eff}}^{(t)} \sim
\mathcal{N}(\mathbf{0}, (\sigma^{(t)})^2 \mathbf{I}_d)$. -/
theorem effectiveNoiseLaw_eq_multivariateGaussian {K T : ℕ} (d : ℕ)
    (C : FadingUplinkChannel K T) (t : Fin T) :
    ((multivariateGaussian 0 (C.N₀ • (1 : Matrix (Fin d) (Fin d) ℝ))).prod
      (deviceDistortionLaw d (fun k ↦ C.κ k * C.ρ t k))).map
        (fun p ↦ effectiveNoise (C.hAbs t) p.2 p.1) =
      multivariateGaussian 0 ((effectiveNoiseStd C t) ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [effectiveNoiseLaw_inductive (fun k ↦ C.κ k * C.ρ t k) (C.hAbs t)
    (fun k ↦ mul_nonneg (C.hκ_nonneg k) (C.hρ_nonneg t k)) C.hN₀_pos.le,
    effectiveNoiseStd_sq]

/-- Equivalence between $\mathcal{N}(\mathbf{0}, (\sigma^{(t)})^2 \mathbf{I}_d)$ and the scaled
standard isotropic Gaussian $(\sigma^{(t)} \cdot)_* \gamma_{\mathbb{R}^d}$. -/
theorem multivariateGaussian_effectiveNoiseStd_eq_map_stdGaussian {K T : ℕ} (d : ℕ)
    (C : FadingUplinkChannel K T) (t : Fin T) :
    multivariateGaussian 0 ((effectiveNoiseStd C t) ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun g ↦ effectiveNoiseStd C t • g) := by
  have hlin := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosSemidef.one
    (0 : EuclideanSpace ℝ (Fin d)) (effectiveNoiseStd C t)
  simp only [zero_add, smul_zero, multivariateGaussian_zero_one] at hlin
  exact hlin.symm

end EffectiveNoiseGaussian

/-! ### Physical observation law, dataset adjacency, and $(\varepsilon, \delta)$-DP -/

section DifferentialPrivacyDef

/-- Device-level single-sample dataset adjacency: global datasets
$\mathcal{B}' = \bigcup_{k=1}^K \mathcal{B}_k'$ and $\mathcal{B}'' = \bigcup_{k=1}^K
\mathcal{B}_k''$ coincide on all devices $k \neq i$ and differ by at most one sample in each
set-difference direction on device $i$ (encompassing both fixed-size single-sample replacement and
single-sample addition/removal, with no `DecidableEq` assumption on `Sample`). -/
@[expose] def DeviceAdjacentDatasets {K : ℕ} {Sample : Type*}
    (D' D'' : Fin K → Finset Sample) : Prop :=
  ∃ i : Fin K,
    (∀ k : Fin K, k ≠ i → D' k = D'' k) ∧
    ((D' i : Set Sample) \ (D'' i : Set Sample)).Subsingleton ∧
    ((D'' i : Set Sample) \ (D' i : Set Sample)).Subsingleton

/-- Unfolding characterization of `DeviceAdjacentDatasets`. -/
lemma deviceAdjacentDatasets_iff {K : ℕ} {Sample : Type*}
    (D' D'' : Fin K → Finset Sample) :
    DeviceAdjacentDatasets D' D'' ↔
      ∃ i : Fin K,
        (∀ k : Fin K, k ≠ i → D' k = D'' k) ∧
        ((D' i : Set Sample) \ (D'' i : Set Sample)).Subsingleton ∧
        ((D'' i : Set Sample) \ (D' i : Set Sample)).Subsingleton := Iff.rfl

/-- Symmetry of `DeviceAdjacentDatasets`. -/
lemma DeviceAdjacentDatasets.symm {K : ℕ} {Sample : Type*}
    {D' D'' : Fin K → Finset Sample} (h : DeviceAdjacentDatasets D' D'') :
    DeviceAdjacentDatasets D'' D' := by
  obtain ⟨i, hRest, hSub1, hSub2⟩ := h
  exact ⟨i, fun k hk ↦ (hRest k hk).symm, hSub2, hSub1⟩

/-- Fixed-size single-sample replacement adjacency ($\lvert \mathcal{B}_k' \rvert =
\lvert \mathcal{B}_k'' \rvert$ and $\lvert \mathcal{B}_i' \setminus \mathcal{B}_i'' \rvert = 1$)
implies `DeviceAdjacentDatasets`. -/
lemma DeviceAdjacentDatasets.of_replacement {K : ℕ} {Sample : Type*} [DecidableEq Sample]
    {D' D'' : Fin K → Finset Sample} (i : Fin K)
    (hRest : ∀ k : Fin K, k ≠ i → D' k = D'' k)
    (hCard : (D' i).card = (D'' i).card)
    (hDiff : (D' i \ D'' i).card = 1) :
    DeviceAdjacentDatasets D' D'' := by
  have hDiff2 : (D'' i \ D' i).card = 1 := by
    have h1 := Finset.card_sdiff_add_card_inter (D' i) (D'' i)
    have h2 := Finset.card_sdiff_add_card_inter (D'' i) (D' i)
    rw [Finset.inter_comm] at h2
    omega
  refine ⟨i, hRest, ?_, ?_⟩
  · intro x hx y hy
    exact Finset.card_le_one_iff.mp hDiff.le (Finset.mem_sdiff.mpr hx) (Finset.mem_sdiff.mpr hy)
  · intro x hx y hy
    exact Finset.card_le_one_iff.mp hDiff2.le (Finset.mem_sdiff.mpr hx) (Finset.mem_sdiff.mpr hy)

/-- Single-sample add/remove adjacency ($\lvert \mathcal{B}_i' \setminus \mathcal{B}_i'' \rvert +
\lvert \mathcal{B}_i'' \setminus \mathcal{B}_i' \rvert = 1$) implies `DeviceAdjacentDatasets`. -/
lemma DeviceAdjacentDatasets.of_symmDiff_card_eq_one {K : ℕ} {Sample : Type*} [DecidableEq Sample]
    {D' D'' : Fin K → Finset Sample} (i : Fin K)
    (hRest : ∀ k : Fin K, k ≠ i → D' k = D'' k)
    (hCard : (D' i \ D'' i).card + (D'' i \ D' i).card = 1) :
    DeviceAdjacentDatasets D' D'' := by
  refine ⟨i, hRest, ?_, ?_⟩
  · intro x hx y hy
    exact Finset.card_le_one_iff.mp (by omega) (Finset.mem_sdiff.mpr hx) (Finset.mem_sdiff.mpr hy)
  · intro x hx y hy
    exact Finset.card_le_one_iff.mp (by omega) (Finset.mem_sdiff.mpr hx) (Finset.mem_sdiff.mpr hy)

/-- Non-vacuity witness for `DeviceAdjacentDatasets`: for $K \ge 1$, single-sample replacement
datasets (`{false}` vs `{true}` on device $0$) satisfy `DeviceAdjacentDatasets`. -/
lemma deviceAdjacentDatasets_nonempty {K : ℕ} (hK : 0 < K) :
    ∃ D' D'' : Fin K → Finset Bool, DeviceAdjacentDatasets D' D'' := by
  let i₀ : Fin K := ⟨0, hK⟩
  let D' : Fin K → Finset Bool := fun _ ↦ {true}
  let D'' : Fin K → Finset Bool := Function.update D' i₀ {false}
  refine ⟨D', D'', DeviceAdjacentDatasets.of_replacement i₀ (fun k hk ↦ ?_) ?_ ?_⟩
  · simp [D'', Function.update_of_ne hk]
  · simp [D', D'']
  · simp only [D', D'', Function.update_self]
    decide

/-- Coherent noiseless signal mean $\sum_{k=1}^K b_k^{(t)}(\mathcal{B}_k) \lvert h_k^{(t)} \rvert
\boldsymbol{g}_k^{(t)}(\mathcal{B}_k)$ at round $t$ given observation history
$\boldsymbol{y}^{(1:t-1)}$. -/
@[expose] noncomputable def flRoundMean {K T d : ℕ} {Sample : Type*}
    (C : FadingUplinkChannel K T)
    (gSeq : (Fin K → Finset Sample) → ∀ t : Fin T,
      (Fin t → EuclideanSpace ℝ (Fin d)) → Fin K → EuclideanSpace ℝ (Fin d))
    (D : Fin K → Finset Sample) (t : Fin T)
    (hist : Fin t → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ k : Fin K,
    (amplitudeScale (C.ρ t k) ‖gSeq D t hist k‖ * C.hAbs t k) • gSeq D t hist k

/-- Unfolding formula for `flRoundMean`. -/
lemma flRoundMean_def {K T d : ℕ} {Sample : Type*}
    (C : FadingUplinkChannel K T)
    (gSeq : (Fin K → Finset Sample) → ∀ t : Fin T,
      (Fin t → EuclideanSpace ℝ (Fin d)) → Fin K → EuclideanSpace ℝ (Fin d))
    (D : Fin K → Finset Sample) (t : Fin T)
    (hist : Fin t → EuclideanSpace ℝ (Fin d)) :
    flRoundMean C gSeq D t hist =
      ∑ k : Fin K,
        (amplitudeScale (C.ρ t k) ‖gSeq D t hist k‖ * C.hAbs t k) • gSeq D t hist k := rfl

/-- Physical $T$-round server observation law generated directly from receiver thermal noise
$\boldsymbol{w}^{(t)} \sim \mathcal{N}(\mathbf{0}, N_0 \mathbf{I}_d)$ and per-device hardware
distortion `deviceDistortionLaw` through `transmittedSignal` and `receivedSignal`. -/
@[expose] noncomputable def physicalObservationLaw {K d : ℕ} {Sample : Type*} :
    ∀ {T : ℕ}, FadingUplinkChannel K T →
      ((Fin K → Finset Sample) → ∀ t : Fin T,
        (Fin t → EuclideanSpace ℝ (Fin d)) → Fin K → EuclideanSpace ℝ (Fin d)) →
      (Fin K → Finset Sample) → Measure (Fin T → EuclideanSpace ℝ (Fin d))
  | 0, _, _, _ => Measure.dirac Fin.elim0
  | T + 1, C, gSeq, D =>
    let Cprev : FadingUplinkChannel K T :=
      { ρ := fun t ↦ C.ρ t.castSucc
        hAbs := fun t ↦ C.hAbs t.castSucc
        κ := C.κ
        N₀ := C.N₀
        hρ_nonneg := fun t k ↦ C.hρ_nonneg t.castSucc k
        hhAbs_nonneg := fun t k ↦ C.hhAbs_nonneg t.castSucc k
        hκ_nonneg := C.hκ_nonneg
        hκ_lt_one := C.hκ_lt_one
        hN₀_pos := C.hN₀_pos }
    (physicalObservationLaw Cprev (fun D₀ t hist ↦ gSeq D₀ t.castSucc hist) D).bind fun hist ↦
      (((multivariateGaussian 0 (C.N₀ • (1 : Matrix (Fin d) (Fin d) ℝ))).prod
        (deviceDistortionLaw d (fun k ↦ C.κ k * C.ρ (Fin.last T) k))).map
          (fun p ↦ receivedSignal (C.hAbs (Fin.last T))
            (fun k ↦ transmittedSignal (C.ρ (Fin.last T) k) (gSeq D (Fin.last T) hist k) (p.2 k))
            p.1)).map (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) hist)

/-- Base case $T = 0$ of `physicalObservationLaw`. -/
@[simp] lemma physicalObservationLaw_zero {K d : ℕ} {Sample : Type*}
    (C : FadingUplinkChannel K 0)
    (gSeq : (Fin K → Finset Sample) → ∀ t : Fin 0,
      (Fin t → EuclideanSpace ℝ (Fin d)) → Fin K → EuclideanSpace ℝ (Fin d))
    (D : Fin K → Finset Sample) :
    physicalObservationLaw C gSeq D = Measure.dirac Fin.elim0 := rfl

/-- Step $T + 1$ of `physicalObservationLaw`, showing that round $T$'s server observation is drawn
from receiver thermal noise $\mathcal{N}(\mathbf{0}, N_0 \mathbf{I}_d)$ and per-device distortion
`deviceDistortionLaw` via `transmittedSignal` and `receivedSignal`. -/
lemma physicalObservationLaw_succ {K T d : ℕ} {Sample : Type*}
    (C : FadingUplinkChannel K (T + 1))
    (gSeq : (Fin K → Finset Sample) → ∀ t : Fin (T + 1),
      (Fin t → EuclideanSpace ℝ (Fin d)) → Fin K → EuclideanSpace ℝ (Fin d))
    (D : Fin K → Finset Sample) :
    let Cprev : FadingUplinkChannel K T :=
      { ρ := fun t ↦ C.ρ t.castSucc
        hAbs := fun t ↦ C.hAbs t.castSucc
        κ := C.κ
        N₀ := C.N₀
        hρ_nonneg := fun t k ↦ C.hρ_nonneg t.castSucc k
        hhAbs_nonneg := fun t k ↦ C.hhAbs_nonneg t.castSucc k
        hκ_nonneg := C.hκ_nonneg
        hκ_lt_one := C.hκ_lt_one
        hN₀_pos := C.hN₀_pos }
    physicalObservationLaw C gSeq D =
      (physicalObservationLaw Cprev (fun D₀ t hist ↦ gSeq D₀ t.castSucc hist) D).bind fun hist ↦
        (((multivariateGaussian 0 (C.N₀ • (1 : Matrix (Fin d) (Fin d) ℝ))).prod
          (deviceDistortionLaw d (fun k ↦ C.κ k * C.ρ (Fin.last T) k))).map
            (fun p ↦ receivedSignal (C.hAbs (Fin.last T))
              (fun k ↦ transmittedSignal (C.ρ (Fin.last T) k) (gSeq D (Fin.last T) hist k) (p.2 k))
              p.1)).map (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) hist) := rfl

/-- Joint probability distribution $\mathrm{P}(\boldsymbol{y}^{(1:T)} \mid \mathcal{B})$ of the
$T$-round server observation sequence represented via `adaptiveGaussianSeq`. -/
@[expose] noncomputable def flObservationLaw {K T d : ℕ} {Sample : Type*}
    (C : FadingUplinkChannel K T)
    (gSeq : (Fin K → Finset Sample) → ∀ t : Fin T,
      (Fin t → EuclideanSpace ℝ (Fin d)) → Fin K → EuclideanSpace ℝ (Fin d))
    (D : Fin K → Finset Sample) : Measure (Fin T → EuclideanSpace ℝ (Fin d)) :=
  adaptiveGaussianSeq (fun t hist ↦ flRoundMean C gSeq D t hist) (fun t ↦ effectiveNoiseStd C t)

/-- Unfolding formula for `flObservationLaw`. -/
lemma flObservationLaw_def {K T d : ℕ} {Sample : Type*}
    (C : FadingUplinkChannel K T)
    (gSeq : (Fin K → Finset Sample) → ∀ t : Fin T,
      (Fin t → EuclideanSpace ℝ (Fin d)) → Fin K → EuclideanSpace ℝ (Fin d))
    (D : Fin K → Finset Sample) :
    flObservationLaw C gSeq D =
      adaptiveGaussianSeq (fun t hist ↦ flRoundMean C gSeq D t hist)
        (fun t ↦ effectiveNoiseStd C t) := rfl

/-- Exact equivalence between the physical multi-round server observation law (generated by
`transmittedSignal`, `receivedSignal`, receiver AWGN, and `deviceDistortionLaw`) and
`flObservationLaw`. -/
theorem physicalObservationLaw_eq_flObservationLaw {K d : ℕ} {Sample : Type*} :
    ∀ {T : ℕ} (C : FadingUplinkChannel K T)
      (gSeq : (Fin K → Finset Sample) → ∀ t : Fin T,
        (Fin t → EuclideanSpace ℝ (Fin d)) → Fin K → EuclideanSpace ℝ (Fin d))
      (D : Fin K → Finset Sample),
      physicalObservationLaw C gSeq D = flObservationLaw C gSeq D
  | 0, _, _, _ => rfl
  | T + 1, C, gSeq, D => by
    let Cprev : FadingUplinkChannel K T :=
      { ρ := fun t ↦ C.ρ t.castSucc
        hAbs := fun t ↦ C.hAbs t.castSucc
        κ := C.κ
        N₀ := C.N₀
        hρ_nonneg := fun t k ↦ C.hρ_nonneg t.castSucc k
        hhAbs_nonneg := fun t k ↦ C.hhAbs_nonneg t.castSucc k
        hκ_nonneg := C.hκ_nonneg
        hκ_lt_one := C.hκ_lt_one
        hN₀_pos := C.hN₀_pos }
    simp only [physicalObservationLaw_succ, flObservationLaw_def, adaptiveGaussianSeq_succ]
    have hprev :=
      physicalObservationLaw_eq_flObservationLaw Cprev (fun D₀ t hist ↦ gSeq D₀ t.castSucc hist) D
    rw [flObservationLaw_def] at hprev
    have hmean_prev :
        (fun (t : Fin T) (hist : Fin t → EuclideanSpace ℝ (Fin d)) ↦
          flRoundMean Cprev (fun D₀ s h ↦ gSeq D₀ s.castSucc h) D t hist) =
        fun (t : Fin T) (hist : Fin t → EuclideanSpace ℝ (Fin d)) ↦
          flRoundMean C gSeq D t.castSucc hist := rfl
    have hstd_prev : (fun t : Fin T ↦ effectiveNoiseStd Cprev t) =
        fun t : Fin T ↦ effectiveNoiseStd C t.castSucc := rfl
    rw [hmean_prev, hstd_prev] at hprev
    rw [hprev]
    congr 1
    funext hist
    congr 1
    let μMean : EuclideanSpace ℝ (Fin d) := flRoundMean C gSeq D (Fin.last T) hist
    have hfun :
        (fun p : EuclideanSpace ℝ (Fin d) × (Fin K → EuclideanSpace ℝ (Fin d)) ↦
          receivedSignal (C.hAbs (Fin.last T))
            (fun k ↦ transmittedSignal (C.ρ (Fin.last T) k) (gSeq D (Fin.last T) hist k) (p.2 k))
            p.1) =
        (fun w : EuclideanSpace ℝ (Fin d) ↦ μMean + w) ∘
          (fun p : EuclideanSpace ℝ (Fin d) × (Fin K → EuclideanSpace ℝ (Fin d)) ↦
            effectiveNoise (C.hAbs (Fin.last T)) p.2 p.1) := by
      funext p
      dsimp [Function.comp, μMean, flRoundMean]
      exact receivedSignal_eq_signal_plus_effectiveNoise
        (C.ρ (Fin.last T)) (C.hAbs (Fin.last T)) (gSeq D (Fin.last T) hist) p.2 p.1
    rw [hfun, ← Measure.map_map (by fun_prop) (measurable_effectiveNoise _),
      effectiveNoiseLaw_eq_multivariateGaussian d C (Fin.last T),
      multivariateGaussian_effectiveNoiseStd_eq_map_stdGaussian d C (Fin.last T),
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl

/-- $(\varepsilon, \delta)$-differential privacy of the wireless federated learning mechanism across
all device-adjacent global datasets $\mathcal{B}', \mathcal{B}''$. -/
@[expose] def IsFLDifferentiallyPrivate {K T d : ℕ} {Sample : Type*}
    (C : FadingUplinkChannel K T)
    (gSeq : (Fin K → Finset Sample) → ∀ t : Fin T,
      (Fin t → EuclideanSpace ℝ (Fin d)) → Fin K → EuclideanSpace ℝ (Fin d))
    (ε δ : ℝ) : Prop :=
  ∀ D' D'' : Fin K → Finset Sample,
    DeviceAdjacentDatasets D' D'' →
    IsApproxIndistinguishable ε δ (flObservationLaw C gSeq D') (flObservationLaw C gSeq D'')

/-- Unfolding characterization of `IsFLDifferentiallyPrivate`. -/
lemma isFLDifferentiallyPrivate_iff {K T d : ℕ} {Sample : Type*}
    (C : FadingUplinkChannel K T)
    (gSeq : (Fin K → Finset Sample) → ∀ t : Fin T,
      (Fin t → EuclideanSpace ℝ (Fin d)) → Fin K → EuclideanSpace ℝ (Fin d))
    (ε δ : ℝ) :
    IsFLDifferentiallyPrivate C gSeq ε δ ↔
      ∀ D' D'' : Fin K → Finset Sample,
        DeviceAdjacentDatasets D' D'' →
        IsApproxIndistinguishable ε δ
          (flObservationLaw C gSeq D') (flObservationLaw C gSeq D'') := Iff.rfl

/-- Dwork--Roth Lemma 3.17 sufficiency: if two finite measures $P, Q$ have positive densities
$p, q > 0$ with respect to a reference measure $\mu$ and the privacy loss
$\mathcal{L}_{P,Q}(y) = \ln(p(y)/q(y))$ satisfies
$P(\{\lvert \mathcal{L}_{P,Q} \rvert > \varepsilon\}) \le \delta$ and
$Q(\{\lvert \mathcal{L}_{Q,P} \rvert > \varepsilon\}) \le \delta$, then
$P \approx_{\varepsilon, \delta} Q$. -/
theorem isApproxIndistinguishable_of_privacyLoss_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p q : Ω → ℝ}
    (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp_pos : ∀ y, 0 < p y) (hq_pos : ∀ y, 0 < q y)
    {P Q : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hP_dens : P = μ.withDensity (fun y ↦ ENNReal.ofReal (p y)))
    (hQ_dens : Q = μ.withDensity (fun y ↦ ENNReal.ofReal (q y)))
    {ε δ : ℝ} (hδ : 0 ≤ δ)
    (hTailPQ : P {y | ε < |Real.log (p y / q y)|} ≤ ENNReal.ofReal δ)
    (hTailQP : Q {y | ε < |Real.log (q y / p y)|} ≤ ENNReal.ofReal δ) :
    IsApproxIndistinguishable ε δ P Q := by
  have hOneSide : ∀ {p₁ q₁ : Ω → ℝ} {P₁ Q₁ : Measure Ω},
      [IsFiniteMeasure P₁] → [IsFiniteMeasure Q₁] →
      Measurable p₁ → Measurable q₁ → (∀ y, 0 < p₁ y) → (∀ y, 0 < q₁ y) →
      P₁ = μ.withDensity (fun y ↦ ENNReal.ofReal (p₁ y)) →
      Q₁ = μ.withDensity (fun y ↦ ENNReal.ofReal (q₁ y)) →
      P₁ {y | ε < |Real.log (p₁ y / q₁ y)|} ≤ ENNReal.ofReal δ →
      ∀ S : Set Ω, MeasurableSet S → P₁.real S ≤ Real.exp ε * Q₁.real S + δ := by
    intro p₁ q₁ P₁ Q₁ _ _ hp₁m hq₁m hp₁p hq₁p hP₁ hQ₁ hTail S hS
    let B : Set Ω := {y | ε < |Real.log (p₁ y / q₁ y)|}
    have hB : MeasurableSet B :=
      measurableSet_lt measurable_const (hp₁m.div hq₁m).log.norm
    have hSplit : S ⊆ (S \ B) ∪ B := by
      intro y hy
      by_cases hyB : y ∈ B
      · exact Or.inr hyB
      · exact Or.inl ⟨hy, hyB⟩
    have hSB_le : P₁ (S \ B) ≤ ENNReal.ofReal (Real.exp ε) * Q₁ (S \ B) := by
      rw [hP₁, hQ₁, withDensity_apply _ (hS.diff hB), withDensity_apply _ (hS.diff hB),
        ← lintegral_const_mul _ hq₁m.ennreal_ofReal]
      refine setLIntegral_mono' (hS.diff hB) fun y hy ↦ ?_
      have hnotB : |Real.log (p₁ y / q₁ y)| ≤ ε := not_lt.mp hy.2
      have hlog_le : Real.log (p₁ y / q₁ y) ≤ ε := le_trans (le_abs_self _) hnotB
      have hdiv_le : p₁ y / q₁ y ≤ Real.exp ε :=
        (Real.log_le_iff_le_exp (div_pos (hp₁p y) (hq₁p y))).mp hlog_le
      have hp_le : p₁ y ≤ Real.exp ε * q₁ y :=
        (div_le_iff₀ (hq₁p y)).mp hdiv_le
      rw [← ENNReal.ofReal_mul (Real.exp_pos ε).le]
      exact ENNReal.ofReal_le_ofReal hp_le
    have hENN : P₁ S ≤ ENNReal.ofReal (Real.exp ε * Q₁.real S + δ) := by
      calc
        P₁ S ≤ P₁ ((S \ B) ∪ B) := measure_mono hSplit
        _ ≤ P₁ (S \ B) + P₁ B := measure_union_le _ _
        _ ≤ ENNReal.ofReal (Real.exp ε) * Q₁ (S \ B) + ENNReal.ofReal δ :=
            add_le_add hSB_le hTail
        _ ≤ ENNReal.ofReal (Real.exp ε) * Q₁ S + ENNReal.ofReal δ :=
            add_le_add_left
              (mul_le_mul_of_nonneg_left (measure_mono Set.sdiff_subset)
                (zero_le : 0 ≤ ENNReal.ofReal (Real.exp ε))) _
        _ = ENNReal.ofReal (Real.exp ε * Q₁.real S + δ) := by
            rw [ENNReal.ofReal_add (mul_nonneg (Real.exp_pos ε).le measureReal_nonneg) hδ,
              ENNReal.ofReal_mul (Real.exp_pos ε).le,
              ← ENNReal.ofReal_toReal (measure_ne_top Q₁ S)]
            rfl
    exact ENNReal.toReal_le_of_le_ofReal
      (add_nonneg (mul_nonneg (Real.exp_pos ε).le measureReal_nonneg) hδ) hENN
  rw [isApproxIndistinguishable_iff]
  exact ⟨measure_ne_top P Set.univ, measure_ne_top Q Set.univ, fun S hS ↦
    ⟨hOneSide hp_meas hq_meas hp_pos hq_pos hP_dens hQ_dens hTailPQ S hS,
     hOneSide hq_meas hp_meas hq_pos hp_pos hQ_dens hP_dens hTailQP S hS⟩⟩

end DifferentialPrivacyDef

end

end Papers.arxiv_2102_10639
