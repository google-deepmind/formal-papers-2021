module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Bruna, M. Burger, A. Esposito, S. M.
   Schulz, "Phase Separation in Systems of Interacting Active Brownian Particles",
   arXiv:2110.07054 (v4), https://arxiv.org/abs/2110.07054. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07054.EntropyDissipation

import PaperLib.Probability.LogSobolev.Torus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Nonlinear Exponential Stability of Model 1 via Logarithmic Sobolev and Pinsker Bounds

This module completes the global nonlinear stability proof for the nonlocal mean-field active
Brownian PDE (Model 1) around `homogeneousState φ` on `PhaseTorus` for *Phase Separation in Systems
of Interacting Active Brownian Particles* (`arXiv:2110.07054v4`), verified under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2110_07054.relativeEntropy_le_phaseFisherInfo`,
  `Papers.arxiv_2110_07054.model1LSIConst_mul_relativeEntropy_le_phaseFisherInfo`,
  `Papers.arxiv_2110_07054.deriv_relativeEntropy_le_neg_model1LSIConst_mul`: phase-space
  logarithmic Sobolev inequality on `PhaseTorus` and differential relative-entropy dissipation
  inequality along classical solutions of Model 1.
* `Papers.arxiv_2110_07054.csiszar_kullback_pinsker_phaseTorus`,
  `Papers.arxiv_2110_07054.csiszar_kullback_pinsker_phaseTorus_of_pos`,
  `Papers.arxiv_2110_07054.csiszar_kullback_pinsker_phaseTorus_of_le_one`: phase-space
  Csiszár–Kullback–Pinsker inequalities for arbitrary mass `φ > 0` and occupied fraction
  `φ ∈ (0, 1]`.
* `Papers.arxiv_2110_07054.csiszar_kullback_pinsker_half_fails_of_one_lt`: refutation showing
  that for every `φ > 1`, the unweighted Csiszár–Kullback–Pinsker constant `1 / 2` fails on smooth
  strictly positive densities of mass `φ`.
* `Papers.arxiv_2110_07054.relativeEntropy_model1_le_exp_mul`,
  `Papers.arxiv_2110_07054.l1_dist_model1_le_exp`,
  `Papers.arxiv_2110_07054.l1_dist_model1_le_exp_of_le_one`: exponential Grönwall decay of
  relative entropy and global exponential `L¹` convergence to `homogeneousState φ`.
* `Papers.arxiv_2110_07054.firstSpatialHarmonic`,
  `Papers.arxiv_2110_07054.isRepulsivePotential_firstSpatialHarmonic`,
  `Papers.arxiv_2110_07054.angularModeSolution`,
  `Papers.arxiv_2110_07054.exists_nonconstant_model1_stability_witness`: non-constant smooth
  repulsive potential and non-stationary positive PDE solution witnessing joint satisfiability of
  all Model 1 stability hypotheses.

## Source correspondence

* `p1_arxivF.tex` (`arXiv:2110.07054v4`):
  `\label{sec:stabmodel1}` (lines 552–570).

## Formalization Notes

* In `p1_arxivF.tex` (line 569), the Csiszár–Kullback–Pinsker inequality is stated with constant
  `1 / 2` for densities of total mass `φ`. This holds for `φ ∈ (0, 1]`
  (`csiszar_kullback_pinsker_phaseTorus_of_le_one`) and fails for every `φ > 1`
  (`csiszar_kullback_pinsker_half_fails_of_one_lt`); the sharp general-mass constant is
  `1 / (2 * φ)` (`csiszar_kullback_pinsker_phaseTorus`,
  `csiszar_kullback_pinsker_phaseTorus_of_pos`).
-/

public section

noncomputable section

namespace Papers.arxiv_2110_07054

open AddCircle Filter MeasureTheory Real Set Topology TauCeti.UnitAddTorus
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

/-! ### Phase-space logarithmic Sobolev inequality and differential Grönwall bound -/

private lemma volume_phaseTorus_eq_smul_haar :
    (volume : Measure PhaseTorus) =
      ENNReal.ofReal (2 * Real.pi) •
        ((volume : Measure SpatialTorus).prod (AddCircle.haarAddCircle (T := 2 * Real.pi))) := by
  change (volume : Measure SpatialTorus).prod (volume : Measure AngleCircle) = _
  rw [AddCircle.volume_eq_smul_haarAddCircle, Measure.prod_smul_right]

/-- Phase-space Fisher-information logarithmic Sobolev inequality for densities of mass `φ > 0`:
`relativeEntropy f (homogeneousState φ) ≤ (10 * π²) * phaseFisherInfo f`. -/
theorem relativeEntropy_le_phaseFisherInfo {φ : ℝ} (hφ : 0 < φ) {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase 1 f) (hf_pos : ∀ ξ, 0 < f ξ) (hmass : (∫ ξ : PhaseTorus, f ξ) = φ) :
    relativeEntropy f (homogeneousState φ) ≤ (10 * Real.pi ^ 2) * phaseFisherInfo f := by
  let ν : Measure PhaseTorus :=
    (volume : Measure SpatialTorus).prod (AddCircle.haarAddCircle (T := 2 * Real.pi))
  let g : PhaseTorus → ℝ := fun ξ ↦ f ξ / homogeneousState φ ξ
  have hfStar_pos : 0 < φ / (2 * Real.pi) := div_pos hφ Real.two_pi_pos
  have hg_pos : ∀ ξ, 0 < g ξ := fun ξ ↦ by
    dsimp only [g]; rw [homogeneousState_apply]; exact div_pos (hf_pos ξ) hfStar_pos
  have hg_cd : ContDiff ℝ 1 (fun p : (Fin 2 → ℝ) × ℝ ↦
      g (fun i ↦ (p.1 i : UnitAddCircle), (p.2 : AngleCircle))) := by
    rw [isSmoothPhase_iff] at hf
    have heq : (fun p : (Fin 2 → ℝ) × ℝ ↦
        g (fun i ↦ (p.1 i : UnitAddCircle), (p.2 : AngleCircle))) =
        fun p ↦ phaseLift f p / (φ / (2 * Real.pi)) := funext fun p ↦ by
      dsimp only [g]; rw [homogeneousState_apply, phaseLift_apply]
    rw [heq]
    exact hf.div_const _
  have hg_mass : ∫ ξ, g ξ ∂ν = 1 := by
    have hvol : ∫ ξ : PhaseTorus, f ξ = (2 * Real.pi) * ∫ ξ, f ξ ∂ν := by
      rw [volume_phaseTorus_eq_smul_haar, integral_smul_measure,
        ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul]
    have hg_eq : g = fun ξ ↦ (2 * Real.pi / φ) * f ξ := funext fun ξ ↦ by
      dsimp only [g]; rw [homogeneousState_apply]; field_simp [hφ.ne', Real.two_pi_pos.ne']
    rw [hg_eq, integral_const_mul]
    have hne1 : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
    have hne2 : φ ≠ 0 := hφ.ne'
    field_simp [hne1, hne2]
    linarith
  have hent_eq : relativeEntropy f (homogeneousState φ) = φ * ν.entropy g := by
    rw [relativeEntropy_apply, volume_phaseTorus_eq_smul_haar, integral_smul_measure,
      ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul, Measure.entropy_def, hg_mass,
      Real.log_one, mul_zero, sub_zero]
    have hpt : (fun ξ : PhaseTorus ↦ f ξ * Real.log (f ξ / homogeneousState φ ξ)) =
        fun ξ ↦ (φ / (2 * Real.pi)) * (g ξ * Real.log (g ξ)) := funext fun ξ ↦ by
      dsimp only [g]
      rw [homogeneousState_apply]
      have hcne : φ / (2 * Real.pi) ≠ 0 := hfStar_pos.ne'
      field_simp [hcne]
    rw [hpt, integral_const_mul]
    dsimp only [ν]
    field_simp [Real.two_pi_pos.ne']
  have hfish_eq : phaseFisherInfo f =
      φ * ∫ p : PhaseTorus,
        ((∑ i : Fin 2, torusPartDeriv (fun x ↦ g (x, p.2)) i p.1 ^ 2) +
          addCircleDeriv (fun θ ↦ g (p.1, θ)) p.2 ^ 2) / g p ∂ν := by
    rw [phaseFisherInfo_apply, volume_phaseTorus_eq_smul_haar, integral_smul_measure,
      ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul]
    have hpt : ∀ p : PhaseTorus,
        ((∑ i : Fin 2, torusPartDeriv (fun x ↦ g (x, p.2)) i p.1 ^ 2) +
          addCircleDeriv (fun θ ↦ g (p.1, θ)) p.2 ^ 2) / g p =
          (2 * Real.pi / φ) * ((‖phaseGradX f p‖ ^ 2 + phaseDerivTheta f p ^ 2) / f p) :=
      fun p ↦ by
        have hgx : ∀ i : Fin 2, torusPartDeriv (fun x ↦ g (x, p.2)) i p.1 =
            (2 * Real.pi / φ) * (phaseGradX f p).ofLp i := fun i ↦ by
          rw [phaseGradX_apply_coord, torusPartDeriv_apply, torusPartDeriv_apply]
          have hfun : (fun s : ℝ ↦ g (p.1 + Pi.single i (s : UnitAddCircle), p.2)) =
              fun s : ℝ ↦ (2 * Real.pi / φ) * f (p.1 + Pi.single i (s : UnitAddCircle), p.2) :=
            funext fun s ↦ by
              dsimp only [g]; rw [homogeneousState_apply]
              field_simp [hφ.ne', Real.two_pi_pos.ne']
          rw [hfun, deriv_const_mul_field]
        have hgθ : addCircleDeriv (fun θ ↦ g (p.1, θ)) p.2 =
            (2 * Real.pi / φ) * phaseDerivTheta f p := by
          rw [phaseDerivTheta_apply, addCircleDeriv_apply, addCircleDeriv_apply]
          have hfun : (fun s : ℝ ↦ g (p.1, p.2 + (s : AngleCircle))) =
              fun s : ℝ ↦ (2 * Real.pi / φ) * f (p.1, p.2 + (s : AngleCircle)) :=
            funext fun s ↦ by
              dsimp only [g]; rw [homogeneousState_apply]
              field_simp [hφ.ne', Real.two_pi_pos.ne']
          rw [hfun, deriv_const_mul_field]
        have hnorm : ‖phaseGradX f p‖ ^ 2 = ∑ i : Fin 2, (phaseGradX f p).ofLp i ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]
        simp_rw [hgx, hgθ, hnorm]
        dsimp only [g]
        rw [homogeneousState_apply, Fin.sum_univ_two, Fin.sum_univ_two]
        have hne1 : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
        have hne2 : φ ≠ 0 := hφ.ne'
        have hne3 : f p ≠ 0 := (hf_pos p).ne'
        field_simp [hne1, hne2, hne3]
    simp_rw [hpt]
    rw [integral_const_mul]
    dsimp only [ν]
    field_simp [hφ.ne', Real.two_pi_pos.ne']
  have hlsi := MeasureTheory.Measure.entropy_unitAddTorus_prod_haarAddCircle_le_fisher
    (k := 2) (T := 2 * Real.pi) hg_cd hg_pos
  have hmax : max 10 (10 * (2 * Real.pi) ^ 2) / 4 = 10 * Real.pi ^ 2 := by
    have hge : (10 : ℝ) ≤ 10 * (2 * Real.pi) ^ 2 := by
      nlinarith [Real.two_le_pi]
    rw [max_eq_right hge]
    ring
  rw [hmax] at hlsi
  rw [hent_eq, hfish_eq]
  nlinarith [mul_le_mul_of_nonneg_left hlsi hφ.le]

/-- Rate-form phase-space logarithmic Sobolev inequality:
`model1LSIConst * relativeEntropy f (homogeneousState φ) ≤ phaseFisherInfo f`. -/
theorem model1LSIConst_mul_relativeEntropy_le_phaseFisherInfo {φ : ℝ} (hφ : 0 < φ)
    {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 1 f) (hf_pos : ∀ ξ, 0 < f ξ)
    (hmass : (∫ ξ : PhaseTorus, f ξ) = φ) :
    model1LSIConst * relativeEntropy f (homogeneousState φ) ≤ phaseFisherInfo f := by
  have h := relativeEntropy_le_phaseFisherInfo hφ hf hf_pos hmass
  rw [model1LSIConst_def, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  linarith

/-- Differential entropy-dissipation inequality along mass-conserving positive solutions of
Model 1: `(d/dt) relativeEntropy (f t) f_* ≤ -model1LSIConst * relativeEntropy (f t) f_*`. -/
theorem deriv_relativeEntropy_le_neg_model1LSIConst_mul (Pe : ℝ) {φ : ℝ} (hφ : 0 < φ)
    {u : SpatialTorus → ℝ} (hu : IsSmoothSpatial 2 u) (hrep : IsRepulsivePotential u)
    {f : ℝ → PhaseTorus → ℝ} (hsol : IsClassicalSolution (model1RHS Pe u) f)
    (hcd : ContDiff ℝ 1 (fun p : ℝ × ((Fin 2 → ℝ) × ℝ) ↦ phaseLift (f p.1) p.2))
    (hf2 : ∀ s, IsSmoothPhase 2 (f s)) (hmass0 : (∫ ξ : PhaseTorus, f 0 ξ) = φ)
    {t : ℝ} (hpos : ∀ ξ, 0 < f t ξ) :
    deriv (fun s ↦ relativeEntropy (f s) (homogeneousState φ)) t ≤
      -model1LSIConst * relativeEntropy (f t) (homogeneousState φ) := by
  have hdiss := deriv_relativeEntropy_le_neg_phaseFisherInfo Pe hφ hu hrep hsol hcd (hf2 t) hpos
  have hmt : (∫ ξ : PhaseTorus, f t ξ) = φ := by
    rw [(integral_model1_solution_eq_initial Pe hu hsol hcd hf2 t).2, hmass0]
  have hlsi := model1LSIConst_mul_relativeEntropy_le_phaseFisherInfo hφ
    ((hf2 t).of_le one_le_two) hpos hmt
  linarith

/-! ### Csiszár–Kullback–Pinsker inequality and exponential `L¹` convergence -/

/-- Phase-space Csiszár–Kullback–Pinsker inequality for general mass `φ > 0`:
`(1 / (2 * φ)) * (∫_Υ |f(ξ) - f_*(ξ)| dξ)² ≤ relativeEntropy f f_*`. -/
theorem csiszar_kullback_pinsker_phaseTorus {φ : ℝ} (hφ : 0 < φ) {f : PhaseTorus → ℝ}
    (hf : Continuous f) (hf_nn : ∀ ξ, 0 ≤ f ξ) (hmass : (∫ ξ : PhaseTorus, f ξ) = φ) :
    (1 / (2 * φ)) * (∫ ξ : PhaseTorus, |f ξ - homogeneousState φ ξ|) ^ 2 ≤
      relativeEntropy f (homogeneousState φ) := by
  let ν : Measure PhaseTorus :=
    (volume : Measure SpatialTorus).prod (AddCircle.haarAddCircle (T := 2 * Real.pi))
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  let g : PhaseTorus → ℝ := fun ξ ↦ f ξ / homogeneousState φ ξ
  have hfStar_pos : 0 < φ / (2 * Real.pi) := div_pos hφ Real.two_pi_pos
  have hg_cont : Continuous g := by
    have heq : g = fun ξ ↦ f ξ / (φ / (2 * Real.pi)) :=
      funext fun ξ ↦ by dsimp only [g]; rw [homogeneousState_apply]
    rw [heq]; exact hf.div_const _
  have hg_nn : ∀ ξ, 0 ≤ g ξ := fun ξ ↦ by
    dsimp only [g]; rw [homogeneousState_apply]; exact div_nonneg (hf_nn ξ) hfStar_pos.le
  have hg_int : Integrable g ν := hg_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hglog_int : Integrable (fun ξ ↦ g ξ * Real.log (g ξ)) ν :=
    (Real.continuous_mul_log.comp hg_cont).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hg_mass : ∫ ξ, g ξ ∂ν = 1 := by
    have hvol : ∫ ξ : PhaseTorus, f ξ = (2 * Real.pi) * ∫ ξ, f ξ ∂ν := by
      rw [volume_phaseTorus_eq_smul_haar, integral_smul_measure,
        ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul]
    have hg_eq : g = fun ξ ↦ (2 * Real.pi / φ) * f ξ := funext fun ξ ↦ by
      dsimp only [g]; rw [homogeneousState_apply]; field_simp [hφ.ne', Real.two_pi_pos.ne']
    rw [hg_eq, integral_const_mul]
    field_simp [hφ.ne', Real.two_pi_pos.ne']
    linarith
  have hent_eq : relativeEntropy f (homogeneousState φ) = φ * ν.entropy g := by
    rw [relativeEntropy_apply, volume_phaseTorus_eq_smul_haar, integral_smul_measure,
      ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul, Measure.entropy_def, hg_mass,
      Real.log_one, mul_zero, sub_zero]
    have hpt : (fun ξ : PhaseTorus ↦ f ξ * Real.log (f ξ / homogeneousState φ ξ)) =
        fun ξ ↦ (φ / (2 * Real.pi)) * (g ξ * Real.log (g ξ)) := funext fun ξ ↦ by
      dsimp only [g]; rw [homogeneousState_apply]
      have hcne : φ / (2 * Real.pi) ≠ 0 := hfStar_pos.ne'
      field_simp [hcne]
    rw [hpt, integral_const_mul]
    dsimp only [ν]
    field_simp [Real.two_pi_pos.ne']
  let μ : Measure PhaseTorus := ν.withDensity fun ξ ↦ ENNReal.ofReal (g ξ)
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg_int (Filter.Eventually.of_forall hg_nn),
      hg_mass, ENNReal.ofReal_one]
  let s : Set PhaseTorus := {ξ | 1 ≤ g ξ}
  have hs_meas : MeasurableSet s := (isClosed_le continuous_const hg_cont).measurableSet
  have hμs : μ.real s = ∫ ξ in s, g ξ ∂ν := by
    rw [Measure.real_def, withDensity_apply _ hs_meas,
      ← ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn
        (Filter.Eventually.of_forall hg_nn),
      ENNReal.toReal_ofReal (setIntegral_nonneg hs_meas fun ξ _ ↦ hg_nn ξ)]
  have hνs : ν.real s = ∫ _ in s, (1 : ℝ) ∂ν := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
  have hdiff_s : μ.real s - ν.real s = ∫ ξ in s, (g ξ - 1) ∂ν := by
    rw [hμs, hνs, ← integral_sub hg_int.integrableOn (integrable_const (1 : ℝ)).integrableOn]
  have hl1_g : (∫ ξ, |g ξ - 1| ∂ν) = 2 * (μ.real s - ν.real s) := by
    have hpt : ∀ ξ : PhaseTorus,
        |g ξ - 1| + (g ξ - 1) = 2 * s.indicator (fun η ↦ g η - 1) ξ := fun ξ ↦ by
      by_cases hξ : ξ ∈ s
      · have hge : 1 ≤ g ξ := hξ
        rw [indicator_of_mem hξ, abs_of_nonneg (sub_nonneg.2 hge)]; ring
      · have hlt : g ξ < 1 := not_le.1 hξ
        rw [indicator_of_notMem hξ, abs_of_neg (sub_neg.2 hlt)]; ring
    have hi_abs : Integrable (fun ξ ↦ |g ξ - 1|) ν :=
      (hg_int.sub (integrable_const 1)).norm
    have hi_sub : Integrable (fun ξ ↦ g ξ - 1) ν := hg_int.sub (integrable_const 1)
    have hint_sub0 : ∫ ξ, (g ξ - 1) ∂ν = 0 := by
      rw [integral_sub hg_int (integrable_const 1), hg_mass, integral_const, probReal_univ,
        smul_eq_mul, one_mul, sub_self]
    have hsum := congrArg (fun h : PhaseTorus → ℝ ↦ ∫ ξ, h ξ ∂ν) (funext hpt)
    rw [integral_add hi_abs hi_sub, hint_sub0, add_zero, integral_const_mul,
      integral_indicator hs_meas, ← hdiff_s] at hsum
    exact hsum
  have hl1_f :
      (∫ ξ : PhaseTorus, |f ξ - homogeneousState φ ξ|) = 2 * φ * (μ.real s - ν.real s) := by
    rw [volume_phaseTorus_eq_smul_haar, integral_smul_measure,
      ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul]
    have hpt : (fun ξ : PhaseTorus ↦ |f ξ - homogeneousState φ ξ|) =
        fun ξ ↦ (φ / (2 * Real.pi)) * |g ξ - 1| := funext fun ξ ↦ by
      have hsub : f ξ - homogeneousState φ ξ = (φ / (2 * Real.pi)) * (g ξ - 1) := by
        dsimp only [g]; rw [homogeneousState_apply]
        have hcne : φ / (2 * Real.pi) ≠ 0 := hfStar_pos.ne'
        field_simp [hcne]
      rw [hsub, abs_mul, abs_of_pos hfStar_pos]
    rw [hpt, integral_const_mul, hl1_g]
    field_simp [Real.two_pi_pos.ne']
  have hpinsker := TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := μ) (ν := ν) hs_meas
  have hkl := MeasureTheory.Measure.klDiv_withDensity_eq_ofReal_entropy
    (Filter.Eventually.of_forall hg_nn) hg_int hglog_int hg_mass
  rw [hkl] at hpinsker
  have hent_nn : 0 ≤ ν.entropy g :=
    MeasureTheory.Measure.entropy_nonneg (Filter.Eventually.of_forall hg_nn) hg_int hglog_int
  have hineq : 2 * (μ.real s - ν.real s) ^ 2 ≤ ν.entropy g :=
    (ENNReal.ofReal_le_ofReal_iff hent_nn).1 hpinsker
  rw [hl1_f, hent_eq]
  have halg : 1 / (2 * φ) * (2 * φ * (μ.real s - ν.real s)) ^ 2 =
      φ * (2 * (μ.real s - ν.real s) ^ 2) := by
    field_simp [hφ.ne']
  rw [halg]
  exact mul_le_mul_of_nonneg_left hineq hφ.le

/-- Phase-space Csiszár–Kullback–Pinsker inequality for occupied fraction `φ ∈ (0, 1]`:
`(1 / 2) * (∫_Υ |f(ξ) - f_*(ξ)| dξ)² ≤ relativeEntropy f f_*`. -/
theorem csiszar_kullback_pinsker_phaseTorus_of_le_one {φ : ℝ} (hφ : φ ∈ Ioc (0 : ℝ) 1)
    {f : PhaseTorus → ℝ} (hf : Continuous f) (hf_nn : ∀ ξ, 0 ≤ f ξ)
    (hmass : (∫ ξ : PhaseTorus, f ξ) = φ) :
    (1 / 2 : ℝ) * (∫ ξ : PhaseTorus, |f ξ - homogeneousState φ ξ|) ^ 2 ≤
      relativeEntropy f (homogeneousState φ) := by
  have hckp := csiszar_kullback_pinsker_phaseTorus hφ.1 hf hf_nn hmass
  have hcoeff : (1 / 2 : ℝ) ≤ 1 / (2 * φ) :=
    one_div_le_one_div_of_le (mul_pos two_pos hφ.1) (by linarith [hφ.2])
  exact (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)).trans hckp

/-- General-mass phase-space Csiszár–Kullback–Pinsker inequality for arbitrary continuous
densities `f, f_* : PhaseTorus → ℝ` of total mass `φ > 0` with `f ≥ 0` and `f_* > 0`:
`(1 / (2 * φ)) * (∫_Υ |f(ξ) - f_*(ξ)| dξ)² ≤ relativeEntropy f f_*`. -/
theorem csiszar_kullback_pinsker_phaseTorus_of_pos {φ : ℝ} (hφ : 0 < φ)
    {f fStar : PhaseTorus → ℝ} (hf : Continuous f) (hfStar : Continuous fStar)
    (hf_nn : ∀ ξ, 0 ≤ f ξ) (hfStar_pos : ∀ ξ, 0 < fStar ξ)
    (hmass_f : (∫ ξ : PhaseTorus, f ξ) = φ) (hmass_fStar : (∫ ξ : PhaseTorus, fStar ξ) = φ) :
    (1 / (2 * φ)) * (∫ ξ : PhaseTorus, |f ξ - fStar ξ|) ^ 2 ≤ relativeEntropy f fStar := by
  let w : PhaseTorus → ℝ := fun ξ ↦ fStar ξ / φ
  have hw_cont : Continuous w := hfStar.div_const φ
  have hw_nn : ∀ ξ, 0 ≤ w ξ := fun ξ ↦ div_nonneg (hfStar_pos ξ).le hφ.le
  have hw_int : Integrable w volume := hw_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hw_meas : Measurable fun ξ ↦ ENNReal.ofReal (w ξ) :=
    ENNReal.measurable_ofReal.comp hw_cont.measurable
  have hw_lt : ∀ᵐ ξ ∂(volume : Measure PhaseTorus), ENNReal.ofReal (w ξ) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  let ν : Measure PhaseTorus :=
    (volume : Measure PhaseTorus).withDensity fun ξ ↦ ENNReal.ofReal (w ξ)
  have hν_int : ∀ {h : PhaseTorus → ℝ}, ∫ ξ, h ξ ∂ν = ∫ ξ, w ξ * h ξ := fun {h} ↦ by
    rw [integral_withDensity_eq_integral_toReal_smul hw_meas hw_lt h]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (hw_nn ξ), smul_eq_mul])
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hw_int (Filter.Eventually.of_forall hw_nn)]
    have hw_mass : (∫ ξ : PhaseTorus, w ξ) = 1 := by
      rw [show w = fun ξ ↦ fStar ξ / φ from rfl, integral_div, hmass_fStar, div_self hφ.ne']
    rw [hw_mass, ENNReal.ofReal_one]
  let g : PhaseTorus → ℝ := fun ξ ↦ f ξ / fStar ξ
  have hg_cont : Continuous g := hf.div hfStar fun ξ ↦ (hfStar_pos ξ).ne'
  have hg_nn : ∀ ξ, 0 ≤ g ξ := fun ξ ↦ div_nonneg (hf_nn ξ) (hfStar_pos ξ).le
  have hg_int : Integrable g ν := hg_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hglog_int : Integrable (fun ξ ↦ g ξ * Real.log (g ξ)) ν :=
    (Real.continuous_mul_log.comp hg_cont).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hg_mass : ∫ ξ, g ξ ∂ν = 1 := by
    rw [hν_int]
    have hpt : (fun ξ : PhaseTorus ↦ w ξ * g ξ) = fun ξ ↦ f ξ / φ := funext fun ξ ↦ by
      dsimp only [w, g]
      field_simp [hφ.ne', (hfStar_pos ξ).ne']
    rw [hpt, integral_div, hmass_f, div_self hφ.ne']
  have hent_eq : relativeEntropy f fStar = φ * ν.entropy g := by
    rw [Measure.entropy_def, hg_mass, Real.log_one, mul_zero, sub_zero, hν_int,
      relativeEntropy_apply]
    have hpt : (fun ξ : PhaseTorus ↦ w ξ * (g ξ * Real.log (g ξ))) =
        fun ξ ↦ (1 / φ) * (f ξ * Real.log (f ξ / fStar ξ)) := funext fun ξ ↦ by
      dsimp only [w, g]
      field_simp [hφ.ne', (hfStar_pos ξ).ne']
    rw [hpt, integral_const_mul]
    field_simp [hφ.ne']
  let μ : Measure PhaseTorus := ν.withDensity fun ξ ↦ ENNReal.ofReal (g ξ)
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg_int (Filter.Eventually.of_forall hg_nn),
      hg_mass, ENNReal.ofReal_one]
  let s : Set PhaseTorus := {ξ | 1 ≤ g ξ}
  have hs_meas : MeasurableSet s := (isClosed_le continuous_const hg_cont).measurableSet
  have hμs : μ.real s = ∫ ξ in s, g ξ ∂ν := by
    rw [Measure.real_def, withDensity_apply _ hs_meas,
      ← ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn
        (Filter.Eventually.of_forall hg_nn),
      ENNReal.toReal_ofReal (setIntegral_nonneg hs_meas fun ξ _ ↦ hg_nn ξ)]
  have hνs : ν.real s = ∫ _ in s, (1 : ℝ) ∂ν := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
  have hdiff_s : μ.real s - ν.real s = ∫ ξ in s, (g ξ - 1) ∂ν := by
    rw [hμs, hνs, ← integral_sub hg_int.integrableOn (integrable_const (1 : ℝ)).integrableOn]
  have hl1_g : (∫ ξ, |g ξ - 1| ∂ν) = 2 * (μ.real s - ν.real s) := by
    have hpt : ∀ ξ : PhaseTorus,
        |g ξ - 1| + (g ξ - 1) = 2 * s.indicator (fun η ↦ g η - 1) ξ := fun ξ ↦ by
      by_cases hξ : ξ ∈ s
      · have hge : 1 ≤ g ξ := hξ
        rw [indicator_of_mem hξ, abs_of_nonneg (sub_nonneg.2 hge)]; ring
      · have hlt : g ξ < 1 := not_le.1 hξ
        rw [indicator_of_notMem hξ, abs_of_neg (sub_neg.2 hlt)]; ring
    have hi_abs : Integrable (fun ξ ↦ |g ξ - 1|) ν := (hg_int.sub (integrable_const 1)).norm
    have hi_sub : Integrable (fun ξ ↦ g ξ - 1) ν := hg_int.sub (integrable_const 1)
    have hint_sub0 : ∫ ξ, (g ξ - 1) ∂ν = 0 := by
      rw [integral_sub hg_int (integrable_const 1), hg_mass, integral_const, probReal_univ,
        smul_eq_mul, one_mul, sub_self]
    have hsum := congrArg (fun h : PhaseTorus → ℝ ↦ ∫ ξ, h ξ ∂ν) (funext hpt)
    rw [integral_add hi_abs hi_sub, hint_sub0, add_zero, integral_const_mul,
      integral_indicator hs_meas, ← hdiff_s] at hsum
    exact hsum
  have hl1_f : (∫ ξ : PhaseTorus, |f ξ - fStar ξ|) = 2 * φ * (μ.real s - ν.real s) := by
    have hpt : (fun ξ : PhaseTorus ↦ |f ξ - fStar ξ|) =
        fun ξ ↦ φ * (w ξ * |g ξ - 1|) := funext fun ξ ↦ by
      have hsub : f ξ - fStar ξ = fStar ξ * (g ξ - 1) := by
        dsimp only [g]; field_simp [(hfStar_pos ξ).ne']
      rw [hsub, abs_mul, abs_of_pos (hfStar_pos ξ)]
      dsimp only [w]; field_simp [hφ.ne']
    rw [hpt, integral_const_mul, ← hν_int, hl1_g]
    ring
  have hpinsker := TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := μ) (ν := ν) hs_meas
  have hkl := MeasureTheory.Measure.klDiv_withDensity_eq_ofReal_entropy
    (Filter.Eventually.of_forall hg_nn) hg_int hglog_int hg_mass
  rw [hkl] at hpinsker
  have hent_nn : 0 ≤ ν.entropy g :=
    MeasureTheory.Measure.entropy_nonneg (Filter.Eventually.of_forall hg_nn) hg_int hglog_int
  have hineq : 2 * (μ.real s - ν.real s) ^ 2 ≤ ν.entropy g :=
    (ENNReal.ofReal_le_ofReal_iff hent_nn).1 hpinsker
  rw [hl1_f, hent_eq]
  have halg : 1 / (2 * φ) * (2 * φ * (μ.real s - ν.real s)) ^ 2 =
      φ * (2 * (μ.real s - ν.real s) ^ 2) := by
    field_simp [hφ.ne']
  rw [halg]
  exact mul_le_mul_of_nonneg_left hineq hφ.le

private lemma one_add_mul_log_sub_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {u : ℝ} (hu : -δ ≤ u) :
    (1 + u) * Real.log (1 + u) - u ≤ u ^ 2 / (2 * (1 - δ)) := by
  let a : ℝ := 1 - δ
  have ha_pos : 0 < a := sub_pos.2 hδ1
  let D : Set ℝ := Ici (-δ)
  have hD_conv : Convex ℝ D := convex_Ici (-δ)
  have hD_int : interior D = Ioi (-δ) := interior_Ici
  let G : ℝ → ℝ := fun t ↦ t ^ 2 / (2 * a) - ((1 + t) * Real.log (1 + t) - t)
  let G' : ℝ → ℝ := fun t ↦ t / a - Real.log (1 + t)
  have hpos_t : ∀ t ∈ D, 0 < 1 + t := fun t ht ↦ by
    have : -δ ≤ t := ht; linarith
  have hG'_deriv : ∀ t ∈ D, HasDerivAt G (G' t) t := fun t ht ↦ by
    have h1t : 0 < 1 + t := hpos_t t ht
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / (2 * a)) (t / a) t := by
      refine ((hasDerivAt_pow 2 t).div_const (2 * a)).congr_deriv ?_
      field_simp [ha_pos.ne']; ring
    have hlog : HasDerivAt (fun s : ℝ ↦ (1 + s) * Real.log (1 + s) - s)
        (Real.log (1 + t)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id' t).const_add 1
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) ((1 + t)⁻¹ * 1) t :=
        (Real.hasDerivAt_log h1t.ne').comp t h1
      refine ((h1.mul h2).sub (hasDerivAt_id' t)).congr_deriv ?_
      have hne : 1 + t ≠ 0 := h1t.ne'
      field_simp [hne]; ring
    exact hsq.sub hlog
  have hG''_deriv : ∀ t ∈ D, HasDerivAt G' (1 / a - (1 + t)⁻¹) t := fun t ht ↦ by
    have h1t : 0 < 1 + t := hpos_t t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ s / a) (1 / a) t := by
      simpa only [one_div] using (hasDerivAt_id' t).div_const a
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) ((1 + t)⁻¹ * 1) t :=
      (Real.hasDerivAt_log h1t.ne').comp t ((hasDerivAt_id' t).const_add 1)
    exact (h1.sub h2).congr_deriv (by ring)
  have hG'_mono : MonotoneOn G' D := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg hD_conv (f' := fun t ↦ 1 / a - (1 + t)⁻¹)
      (fun t ht ↦ (hG''_deriv t ht).continuousAt.continuousWithinAt) ?_ ?_
    · intro t ht; rw [hD_int] at ht
      exact (hG''_deriv t ht.le).hasDerivWithinAt
    · intro t ht
      rw [hD_int] at ht
      have hle : (1 + t)⁻¹ ≤ 1 / a := by
        rw [one_div]; exact inv_anti₀ ha_pos (by change -δ < t at ht; dsimp only [a]; linarith)
      linarith
  have hG'0 : G' 0 = 0 := by simp [G']
  have h0D : (0 : ℝ) ∈ D := by change -δ ≤ (0 : ℝ); linarith
  have hG_anti : AntitoneOn G (Icc (-δ) 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (-δ) 0) (f' := G')
      (fun t ht ↦ (hG'_deriv t ht.1).continuousAt.continuousWithinAt) ?_ ?_
    · intro t ht; rw [interior_Icc] at ht
      exact (hG'_deriv t ht.1.le).hasDerivWithinAt
    · intro t ht; rw [interior_Icc] at ht
      rw [← hG'0]
      exact hG'_mono ht.1.le h0D ht.2.le
  have hG_mono : MonotoneOn G (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (f' := G') (fun t ht ↦ ?_) ?_ ?_
    · have htD : t ∈ D := by have h0t : 0 ≤ t := ht; change -δ ≤ t; linarith
      exact (hG'_deriv t htD).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Ici] at ht
      have htD : t ∈ D := by have h0t : 0 < t := ht; change -δ ≤ t; linarith
      exact (hG'_deriv t htD).hasDerivWithinAt
    · intro t ht; rw [interior_Ici] at ht
      have htD : t ∈ D := by have h0t : 0 < t := ht; change -δ ≤ t; linarith
      rw [← hG'0]
      exact hG'_mono h0D htD ht.le
  have hG0 : G 0 = 0 := by simp [G]
  have hG_nn : 0 ≤ G u := by
    by_cases hu0 : u ≤ 0
    · rw [← hG0]; exact hG_anti ⟨hu, hu0⟩ ⟨by linarith, le_rfl⟩ hu0
    · rw [← hG0]; exact hG_mono (le_rfl : (0 : ℝ) ∈ Ici 0) (not_le.1 hu0).le (not_le.1 hu0).le
  dsimp only [G, a] at hG_nn
  linarith

private noncomputable def angleSat (k : ℕ) (θ : AngleCircle) : ℝ :=
  (k : ℝ) * (orientationVec θ).ofLp 0 /
    Real.sqrt (1 + ((k : ℝ) * (orientationVec θ).ofLp 0) ^ 2)

private lemma angleSat_coe (k : ℕ) (r : ℝ) :
    angleSat k (r : AngleCircle) =
      (k : ℝ) * Real.cos r / Real.sqrt (1 + ((k : ℝ) * Real.cos r) ^ 2) := by
  simp only [angleSat, orientationVec_coe_zero]

private lemma angleSat_continuous (k : ℕ) : Continuous (angleSat k) := by
  have hor : Continuous fun θ : AngleCircle ↦ (orientationVec θ).ofLp 0 :=
    continuous_orientationVec_coord 0
  have hden : ∀ θ : AngleCircle,
      Real.sqrt (1 + ((k : ℝ) * (orientationVec θ).ofLp 0) ^ 2) ≠ 0 := fun θ ↦
    (Real.sqrt_pos.2 (by positivity)).ne'
  exact (continuous_const.mul hor).div
    ((continuous_const.add ((continuous_const.mul hor).pow 2)).sqrt) hden

private lemma angleSat_coe_continuous (k : ℕ) : Continuous fun r : ℝ ↦ angleSat k (r : AngleCircle)
    := by
  simp_rw [angleSat_coe]
  exact (continuous_const.mul Real.continuous_cos).div
    ((continuous_const.add ((continuous_const.mul Real.continuous_cos).pow 2)).sqrt)
    fun r ↦ (Real.sqrt_pos.2 (by positivity)).ne'

private lemma angleSat_abs_lt_one (k : ℕ) (θ : AngleCircle) : |angleSat k θ| < 1 := by
  let t : ℝ := (k : ℝ) * (orientationVec θ).ofLp 0
  have hden : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.2 (by positivity)
  change |t / Real.sqrt (1 + t ^ 2)| < 1
  rw [abs_div, abs_of_pos hden, div_lt_one hden, ← Real.sqrt_sq_eq_abs t]
  exact Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith)

private lemma angleSat_integral_eq_zero (k : ℕ) : (∫ θ : AngleCircle, angleSat k θ) = 0 := by
  rw [← AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi / 2) (angleSat k)]
  have hend : -Real.pi / 2 + 2 * Real.pi = 3 * Real.pi / 2 := by ring
  rw [hend, ← intervalIntegral.integral_add_adjacent_intervals
    ((angleSat_coe_continuous k).intervalIntegrable (-Real.pi / 2) (Real.pi / 2))
    ((angleSat_coe_continuous k).intervalIntegrable (Real.pi / 2) (3 * Real.pi / 2))]
  have hshift : (∫ r : ℝ in (Real.pi / 2)..(3 * Real.pi / 2), angleSat k (r : AngleCircle)) =
      ∫ r : ℝ in (-Real.pi / 2)..(Real.pi / 2), angleSat k ((r + Real.pi : ℝ) : AngleCircle) := by
    rw [intervalIntegral.integral_comp_add_right
      (fun r : ℝ ↦ angleSat k (r : AngleCircle)) Real.pi]
    congr 1 <;> ring
  have hneg : (fun r : ℝ ↦ angleSat k ((r + Real.pi : ℝ) : AngleCircle)) =
      fun r : ℝ ↦ -angleSat k (r : AngleCircle) := funext fun r ↦ by
    simp only [angleSat_coe, Real.cos_add_pi]; ring_nf
  rw [hshift, hneg, intervalIntegral.integral_neg, add_neg_cancel]

private lemma angleSat_l1_lower_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ∃ k : ℕ, 2 * Real.pi * (1 - ε) ≤ ∫ θ : AngleCircle, |angleSat k θ| := by
  let δ₁ : ℝ := Real.pi * ε / 4
  have hδ₁_pos : 0 < δ₁ := by dsimp only [δ₁]; positivity
  have hδ₁_lt : δ₁ < Real.pi / 4 := by dsimp only [δ₁]; nlinarith [Real.pi_pos]
  let sδ₁ : ℝ := Real.sin δ₁
  have hsδ₁_pos : 0 < sδ₁ :=
    Real.sin_pos_of_pos_of_lt_pi hδ₁_pos (hδ₁_lt.trans (by linarith [Real.pi_pos]))
  let c₁ : ℝ := 1 - ε / 2
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; linarith
  have hc₁_lt1 : c₁ < 1 := by dsimp only [c₁]; linarith
  have h1mc : 0 < 1 - c₁ ^ 2 := by nlinarith
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (1 + c₁ ^ 2 / ((1 - c₁ ^ 2) * sδ₁ ^ 2))
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by
    have : 0 < c₁ ^ 2 / ((1 - c₁ ^ 2) * sδ₁ ^ 2) :=
      div_pos (sq_pos_of_pos hc₁_pos) (mul_pos h1mc (sq_pos_of_pos hsδ₁_pos))
    linarith
  have hk_sq_gt : c₁ ^ 2 / ((1 - c₁ ^ 2) * sδ₁ ^ 2) ≤ (k : ℝ) ^ 2 := by
    have h1 : c₁ ^ 2 / ((1 - c₁ ^ 2) * sδ₁ ^ 2) < (k : ℝ) := by linarith
    have h2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    exact h1.le.trans h2
  refine ⟨k, ?_⟩
  have hc_abs : Continuous fun r : ℝ ↦ |angleSat k (r : AngleCircle)| :=
    (angleSat_coe_continuous k).abs
  rw [← AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi / 2) (fun θ ↦ |angleSat k θ|)]
  have hend : -Real.pi / 2 + 2 * Real.pi = 3 * Real.pi / 2 := by ring
  rw [hend, ← intervalIntegral.integral_add_adjacent_intervals
    (hc_abs.intervalIntegrable (-Real.pi / 2) (Real.pi / 2))
    (hc_abs.intervalIntegrable (Real.pi / 2) (3 * Real.pi / 2))]
  have hshift : (∫ r : ℝ in (Real.pi / 2)..(3 * Real.pi / 2), |angleSat k (r : AngleCircle)|) =
      ∫ r : ℝ in (-Real.pi / 2)..(Real.pi / 2),
        |angleSat k ((r + Real.pi : ℝ) : AngleCircle)| := by
    rw [intervalIntegral.integral_comp_add_right
      (fun r : ℝ ↦ |angleSat k (r : AngleCircle)|) Real.pi]
    congr 1 <;> ring
  have hsame : (fun r : ℝ ↦ |angleSat k ((r + Real.pi : ℝ) : AngleCircle)|) =
      fun r : ℝ ↦ |angleSat k (r : AngleCircle)| := funext fun r ↦ by
    have hneg : angleSat k ((r + Real.pi : ℝ) : AngleCircle) = -angleSat k (r : AngleCircle) := by
      simp only [angleSat_coe, Real.cos_add_pi]; ring_nf
    rw [hneg, abs_neg]
  rw [hshift, hsame, ← two_mul]
  let a₁ : ℝ := -Real.pi / 2 + δ₁
  let b₁ : ℝ := Real.pi / 2 - δ₁
  have hab : a₁ ≤ b₁ := by dsimp only [a₁, b₁]; linarith
  have ha_le : -Real.pi / 2 ≤ a₁ := by dsimp only [a₁]; linarith
  have hb_le : b₁ ≤ Real.pi / 2 := by dsimp only [b₁]; linarith
  have hsub1 : (0 : ℝ) ≤ ∫ r : ℝ in (-Real.pi / 2)..a₁, |angleSat k (r : AngleCircle)| := by
    simpa only [intervalIntegral.integral_zero] using intervalIntegral.integral_mono_on ha_le
      (intervalIntegrable_const (μ := volume)) (hc_abs.intervalIntegrable _ _) fun _ _ ↦
        abs_nonneg _
  have hsub2 : (0 : ℝ) ≤ ∫ r : ℝ in b₁..(Real.pi / 2), |angleSat k (r : AngleCircle)| := by
    simpa only [intervalIntegral.integral_zero] using intervalIntegral.integral_mono_on hb_le
      (intervalIntegrable_const (μ := volume)) (hc_abs.intervalIntegrable _ _) fun _ _ ↦
        abs_nonneg _
  have hmid_pt : ∀ r ∈ Icc a₁ b₁, c₁ ≤ |angleSat k (r : AngleCircle)| := fun r hr ↦ by
    have hlo : -Real.pi / 2 + δ₁ ≤ r := hr.1
    have hhi : r ≤ Real.pi / 2 - δ₁ := hr.2
    have hcos_lb : sδ₁ ≤ Real.cos r := by
      have habs : |r| ≤ Real.pi / 2 - δ₁ := abs_le.2 ⟨by linarith, by linarith⟩
      have hmono := Real.antitoneOn_cos
        ⟨abs_nonneg r, habs.trans (by linarith [Real.pi_pos])⟩
        ⟨by linarith [Real.pi_pos, hδ₁_lt], by linarith [Real.pi_pos]⟩ habs
      rw [← Real.cos_abs r]
      simpa only [sδ₁, Real.cos_pi_div_two_sub] using hmono
    have ht_ge : (k : ℝ) * sδ₁ ≤ (k : ℝ) * Real.cos r :=
      mul_le_mul_of_nonneg_left hcos_lb (by positivity)
    have ht_pos : 0 < (k : ℝ) * Real.cos r :=
      lt_of_lt_of_le (mul_pos (by linarith) hsδ₁_pos) ht_ge
    let t : ℝ := (k : ℝ) * Real.cos r
    have ht_sq : c₁ ^ 2 / (1 - c₁ ^ 2) ≤ t ^ 2 := by
      have h1 : c₁ ^ 2 / (1 - c₁ ^ 2) = (c₁ ^ 2 / ((1 - c₁ ^ 2) * sδ₁ ^ 2)) * sδ₁ ^ 2 := by
        field_simp [hsδ₁_pos.ne', h1mc.ne']
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_right hk_sq_gt (sq_nonneg sδ₁)
      have h3 : (k : ℝ) ^ 2 * sδ₁ ^ 2 ≤ t ^ 2 := by
        dsimp only [t]; rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsδ₁_pos.le hcos_lb 2) (sq_nonneg _)
      exact h2.trans h3
    have hcross : c₁ ^ 2 ≤ (1 - c₁ ^ 2) * t ^ 2 := by
      rw [mul_comm]; exact (div_le_iff₀ h1mc).1 ht_sq
    have hrat : c₁ ^ 2 ≤ t ^ 2 / (1 + t ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hsqrt : c₁ ≤ t / Real.sqrt (1 + t ^ 2) := by
      have hsq_eq : t ^ 2 / (1 + t ^ 2) = (t / Real.sqrt (1 + t ^ 2)) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by positivity)]
      rw [hsq_eq] at hrat
      have hle := Real.sqrt_le_sqrt hrat
      rwa [Real.sqrt_sq hc₁_pos.le,
        Real.sqrt_sq (div_nonneg ht_pos.le (Real.sqrt_pos.2 (by positivity)).le)] at hle
    rw [angleSat_coe]
    exact hsqrt.trans (le_abs_self _)
  have hsub_mid : (b₁ - a₁) * c₁ ≤ ∫ r : ℝ in a₁..b₁, |angleSat k (r : AngleCircle)| := by
    have hle := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (μ := volume))
      (hc_abs.intervalIntegrable a₁ b₁) hmid_pt
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using hle
  have hsplit : (∫ r : ℝ in (-Real.pi / 2)..(Real.pi / 2), |angleSat k (r : AngleCircle)|) =
      (∫ r : ℝ in (-Real.pi / 2)..a₁, |angleSat k (r : AngleCircle)|) +
        (∫ r : ℝ in a₁..b₁, |angleSat k (r : AngleCircle)|) +
        (∫ r : ℝ in b₁..(Real.pi / 2), |angleSat k (r : AngleCircle)|) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc_abs.intervalIntegrable (-Real.pi / 2) b₁)
      (hc_abs.intervalIntegrable b₁ (Real.pi / 2)),
      ← intervalIntegral.integral_add_adjacent_intervals
      (hc_abs.intervalIntegrable (-Real.pi / 2) a₁)
      (hc_abs.intervalIntegrable a₁ b₁)]
  have hlen : b₁ - a₁ = Real.pi * c₁ := by dsimp only [a₁, b₁, δ₁, c₁]; ring
  rw [hlen] at hsub_mid
  have hcsq : 1 - ε ≤ c₁ ^ 2 := by dsimp only [c₁]; nlinarith [sq_nonneg ε]
  have hhalf_lb : Real.pi * (1 - ε) ≤
      ∫ r : ℝ in (-Real.pi / 2)..(Real.pi / 2), |angleSat k (r : AngleCircle)| := by
    have hm1 : Real.pi * (1 - ε) ≤ Real.pi * c₁ ^ 2 :=
      mul_le_mul_of_nonneg_left hcsq Real.pi_pos.le
    have hm2 : Real.pi * c₁ * c₁ = Real.pi * c₁ ^ 2 := by ring
    linarith
  linarith

/-- Refutation of the unweighted Csiszár–Kullback–Pinsker constant `1 / 2` for `φ > 1`:
for every `φ > 1`, there exist smooth strictly positive densities `f, f_* : PhaseTorus → ℝ`
of mass `φ` violating `(1 / 2) * ‖f - f_*‖_{L¹}² ≤ relativeEntropy f f_*`. -/
theorem csiszar_kullback_pinsker_half_fails_of_one_lt {φ : ℝ} (hφ : 1 < φ) :
    ∃ f fStar : PhaseTorus → ℝ,
      IsSmoothPhase ⊤ f ∧ IsSmoothPhase ⊤ fStar ∧
      (∀ ξ, 0 < f ξ) ∧ (∀ ξ, 0 < fStar ξ) ∧
      (∫ ξ : PhaseTorus, f ξ) = φ ∧ (∫ ξ : PhaseTorus, fStar ξ) = φ ∧
      relativeEntropy f fStar < (1 / 2 : ℝ) * (∫ ξ : PhaseTorus, |f ξ - fStar ξ|) ^ 2 := by
  have hφ_pos : 0 < φ := by linarith
  let r₀ : ℝ := 2 / (φ + 1)
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_lt1 : r₀ < 1 := (div_lt_one (by linarith)).2 (by linarith)
  let ε : ℝ := (1 - r₀) / 4
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hε_lt : ε < 1 / 4 := by dsimp only [ε]; linarith
  obtain ⟨k, hl1_lb⟩ := angleSat_l1_lower_bound hε_pos hε_lt
  let δ : ℝ := (φ - 1) / (2 * φ)
  have hδ_pos : 0 < δ := div_pos (by linarith) (by linarith)
  have hδ_lt1 : δ < 1 := (div_lt_one (by linarith)).2 (by linarith)
  let h : AngleCircle → ℝ := angleSat k
  let f : PhaseTorus → ℝ := fun ξ ↦ (φ / (2 * Real.pi)) * (1 + δ * h ξ.2)
  let fStar : PhaseTorus → ℝ := homogeneousState φ
  have hh_cont : Continuous h := angleSat_continuous k
  have hh_abs_lt1 : ∀ θ : AngleCircle, |h θ| < 1 := angleSat_abs_lt_one k
  have hh_sq_le1 : ∀ θ : AngleCircle, h θ ^ 2 ≤ 1 := fun θ ↦ by
    rw [← sq_abs]
    nlinarith [(hh_abs_lt1 θ).le, abs_nonneg (h θ)]
  have hf_pos : ∀ ξ : PhaseTorus, 0 < f ξ := fun ξ ↦ by
    have hlb : -1 < h ξ.2 := (abs_lt.1 (hh_abs_lt1 ξ.2)).1
    have h1 : 0 < 1 + δ * h ξ.2 := by nlinarith
    exact mul_pos (div_pos hφ_pos Real.two_pi_pos) h1
  have hfStar_pos : ∀ ξ : PhaseTorus, 0 < fStar ξ := fun ξ ↦ by
    dsimp only [fStar]; rw [homogeneousState_apply]; exact div_pos hφ_pos Real.two_pi_pos
  have hf_sm : IsSmoothPhase ⊤ f := by
    rw [isSmoothPhase_iff]
    have hlift : phaseLift f = fun p : (Fin 2 → ℝ) × ℝ ↦
        (φ / (2 * Real.pi)) *
          (1 + δ * ((k : ℝ) * Real.cos p.2 /
            Real.sqrt (1 + ((k : ℝ) * Real.cos p.2) ^ 2))) := funext fun p ↦ by
      simp only [f, h, phaseLift_apply, angleSat_coe]
    rw [hlift]
    have hcos : ContDiff ℝ ⊤ (fun p : (Fin 2 → ℝ) × ℝ ↦ (k : ℝ) * Real.cos p.2) :=
      contDiff_const.mul (Real.contDiff_cos.comp contDiff_snd)
    have hden_cd : ContDiff ℝ ⊤
        (fun p : (Fin 2 → ℝ) × ℝ ↦ Real.sqrt (1 + ((k : ℝ) * Real.cos p.2) ^ 2)) :=
      (contDiff_const.add (hcos.pow 2)).sqrt fun p ↦ by positivity
    exact contDiff_const.mul (contDiff_const.add (contDiff_const.mul
      (hcos.div hden_cd fun p ↦ (Real.sqrt_pos.2 (by positivity)).ne')))
  have hfStar_sm : IsSmoothPhase ⊤ fStar := by
    rw [isSmoothPhase_iff]
    have hlift : phaseLift fStar = fun _ : (Fin 2 → ℝ) × ℝ ↦ φ / (2 * Real.pi) := funext fun p ↦ by
      simp only [fStar, phaseLift_apply, homogeneousState_apply]
    rw [hlift]; exact contDiff_const
  have hh_int0 : (∫ θ : AngleCircle, h θ) = 0 := angleSat_integral_eq_zero k
  have hmass_f : (∫ ξ : PhaseTorus, f ξ) = φ := by
    rw [integral_phaseTorus_eq hf_sm.continuous]
    have hcol : ∀ x : SpatialTorus, ∫ θ : AngleCircle, f (x, θ) = φ := fun x ↦ by
      have hi1 : Integrable (fun _ : AngleCircle ↦ (1 : ℝ)) volume := integrable_const 1
      have hi2 : Integrable (fun θ : AngleCircle ↦ δ * h θ) volume :=
        (hh_cont.const_mul δ).integrable_of_hasCompactSupport (.of_compactSpace _)
      simp only [f, integral_const_mul, integral_add hi1 hi2, integral_const,
        volume_real_angleCircle_univ, smul_eq_mul, mul_one, hh_int0, mul_zero, add_zero]
      field_simp [Real.two_pi_pos.ne']
    simp_rw [hcol, integral_const, volume_real_spatialTorus_univ, smul_eq_mul, one_mul]
  have hmass_fStar : (∫ ξ : PhaseTorus, fStar ξ) = φ := by
    dsimp only [fStar]
    simp_rw [homogeneousState_apply, integral_const, volume_real_phaseTorus_univ, smul_eq_mul]
    field_simp [Real.two_pi_pos.ne']
  have hkl_ub : relativeEntropy f fStar ≤ φ ^ 2 * δ ^ 2 / (φ + 1) := by
    have hf_cont : Continuous f := hf_sm.continuous
    have hfStar_cont : Continuous fStar := hfStar_sm.continuous
    have hlog_cont : Continuous fun ξ : PhaseTorus ↦ Real.log (f ξ / fStar ξ) :=
      (hf_cont.div hfStar_cont fun ξ ↦ (hfStar_pos ξ).ne').log
        fun ξ ↦ (div_pos (hf_pos ξ) (hfStar_pos ξ)).ne'
    have hi1 : Integrable (fun ξ : PhaseTorus ↦ f ξ * Real.log (f ξ / fStar ξ)) volume :=
      (show Continuous fun ξ : PhaseTorus ↦ f ξ * Real.log (f ξ / fStar ξ) from
        hf_cont.mul hlog_cont).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hi2 : Integrable (fun ξ : PhaseTorus ↦ f ξ - fStar ξ) volume :=
      (show Continuous fun ξ : PhaseTorus ↦ f ξ - fStar ξ from
        hf_cont.sub hfStar_cont).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hkl_diff : relativeEntropy f fStar =
        ∫ ξ : PhaseTorus, (f ξ * Real.log (f ξ / fStar ξ) - (f ξ - fStar ξ)) := by
      rw [relativeEntropy_apply, integral_sub hi1 hi2,
        integral_sub (hf_cont.integrable_of_hasCompactSupport (.of_compactSpace _))
          (hfStar_cont.integrable_of_hasCompactSupport (.of_compactSpace _)),
        hmass_f, hmass_fStar, sub_self, sub_zero]
    have hpt_le : ∀ ξ : PhaseTorus,
        f ξ * Real.log (f ξ / fStar ξ) - (f ξ - fStar ξ) ≤
          (φ / (2 * Real.pi)) * (δ ^ 2 / (2 * (1 - δ))) * h ξ.2 ^ 2 := fun ξ ↦ by
      have hu : -δ ≤ δ * h ξ.2 := by
        have hlb : -1 ≤ h ξ.2 := (abs_lt.1 (hh_abs_lt1 ξ.2)).1.le
        nlinarith
      have h1d := one_add_mul_log_sub_le hδ_pos.le hδ_lt1 hu
      have hid1 : f ξ / fStar ξ = 1 + δ * h ξ.2 := by
        dsimp only [f, fStar]; rw [homogeneousState_apply]
        field_simp [hφ_pos.ne', Real.two_pi_pos.ne']
      have hid2 : f ξ * Real.log (f ξ / fStar ξ) - (f ξ - fStar ξ) =
          (φ / (2 * Real.pi)) *
            ((1 + δ * h ξ.2) * Real.log (1 + δ * h ξ.2) - δ * h ξ.2) := by
        rw [hid1]; dsimp only [f, fStar]; rw [homogeneousState_apply]; ring
      rw [hid2]
      calc (φ / (2 * Real.pi)) * ((1 + δ * h ξ.2) * Real.log (1 + δ * h ξ.2) - δ * h ξ.2)
          ≤ (φ / (2 * Real.pi)) * ((δ * h ξ.2) ^ 2 / (2 * (1 - δ))) :=
            mul_le_mul_of_nonneg_left h1d (div_pos hφ_pos Real.two_pi_pos).le
        _ = (φ / (2 * Real.pi)) * (δ ^ 2 / (2 * (1 - δ))) * h ξ.2 ^ 2 := by ring
    have hiL : Integrable
        (fun ξ : PhaseTorus ↦ f ξ * Real.log (f ξ / fStar ξ) - (f ξ - fStar ξ)) volume :=
      hi1.sub hi2
    have hiR : Integrable (fun ξ : PhaseTorus ↦
        (φ / (2 * Real.pi)) * (δ ^ 2 / (2 * (1 - δ))) * h ξ.2 ^ 2) volume :=
      (show Continuous fun ξ : PhaseTorus ↦
          (φ / (2 * Real.pi)) * (δ ^ 2 / (2 * (1 - δ))) * h ξ.2 ^ 2 from
        continuous_const.mul ((hh_cont.comp continuous_snd).pow 2)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hsq_int : (∫ ξ : PhaseTorus, h ξ.2 ^ 2) ≤ 2 * Real.pi := by
      have hc2 : Continuous fun ξ : PhaseTorus ↦ h ξ.2 ^ 2 := (hh_cont.comp continuous_snd).pow 2
      rw [integral_phaseTorus_eq hc2]
      have hcol : ∀ _ : SpatialTorus, (∫ θ : AngleCircle, h θ ^ 2) ≤ 2 * Real.pi := fun _ ↦ by
        calc (∫ θ : AngleCircle, h θ ^ 2) ≤ ∫ _ : AngleCircle, (1 : ℝ) :=
              integral_mono ((show Continuous fun θ ↦ h θ ^ 2 from
                hh_cont.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
                (integrable_const 1) hh_sq_le1
          _ = 2 * Real.pi := by
              rw [integral_const, volume_real_angleCircle_univ, smul_eq_mul, mul_one]
      calc (∫ _ : SpatialTorus, ∫ θ : AngleCircle, h θ ^ 2)
          ≤ ∫ _ : SpatialTorus, (2 * Real.pi : ℝ) :=
            integral_mono (integrable_const _) (integrable_const _) hcol
        _ = 2 * Real.pi := by
            rw [integral_const, volume_real_spatialTorus_univ, smul_eq_mul, one_mul]
    have hcoeff_eq : (φ / (2 * Real.pi)) * (δ ^ 2 / (2 * (1 - δ))) * (2 * Real.pi) =
        φ ^ 2 * δ ^ 2 / (φ + 1) := by
      have h1δ : 1 - δ = (φ + 1) / (2 * φ) := by dsimp only [δ]; field_simp [hφ_pos.ne']; ring
      rw [h1δ]
      field_simp [hφ_pos.ne', Real.two_pi_pos.ne', (by linarith : φ + 1 ≠ 0)]
    calc relativeEntropy f fStar
        = ∫ ξ : PhaseTorus, (f ξ * Real.log (f ξ / fStar ξ) - (f ξ - fStar ξ)) := hkl_diff
      _ ≤ ∫ ξ : PhaseTorus, (φ / (2 * Real.pi)) * (δ ^ 2 / (2 * (1 - δ))) * h ξ.2 ^ 2 :=
          integral_mono hiL hiR hpt_le
      _ = (φ / (2 * Real.pi)) * (δ ^ 2 / (2 * (1 - δ))) * ∫ ξ : PhaseTorus, h ξ.2 ^ 2 :=
          integral_const_mul _ _
      _ ≤ (φ / (2 * Real.pi)) * (δ ^ 2 / (2 * (1 - δ))) * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_left hsq_int
            (mul_nonneg (div_nonneg hφ_pos.le Real.two_pi_pos.le)
              (div_nonneg (sq_nonneg δ) (mul_nonneg zero_le_two (sub_pos.2 hδ_lt1).le)))
      _ = φ ^ 2 * δ ^ 2 / (φ + 1) := hcoeff_eq
  have hl1_eq : (∫ ξ : PhaseTorus, |f ξ - fStar ξ|) =
      (φ * δ / (2 * Real.pi)) * ∫ θ : AngleCircle, |h θ| := by
    have hpt : ∀ (x : SpatialTorus) (θ : AngleCircle),
        |f (x, θ) - fStar (x, θ)| = (φ * δ / (2 * Real.pi)) * |h θ| := fun x θ ↦ by
      dsimp only [f, fStar]; rw [homogeneousState_apply]
      have hsub : (φ / (2 * Real.pi)) * (1 + δ * h θ) - φ / (2 * Real.pi) =
          (φ * δ / (2 * Real.pi)) * h θ := by ring
      rw [hsub, abs_mul, abs_of_pos (by positivity)]
    have hc_abs : Continuous fun ξ : PhaseTorus ↦ |f ξ - fStar ξ| :=
      (hf_sm.continuous.sub hfStar_sm.continuous).abs
    rw [integral_phaseTorus_eq hc_abs]
    simp_rw [hpt, integral_const_mul, integral_const, volume_real_spatialTorus_univ,
      smul_eq_mul, one_mul]
  have hl1_sq_lb : (φ * δ * (1 - ε)) ^ 2 ≤ (∫ ξ : PhaseTorus, |f ξ - fStar ξ|) ^ 2 := by
    have hlin : φ * δ * (1 - ε) ≤ ∫ ξ : PhaseTorus, |f ξ - fStar ξ| := by
      rw [hl1_eq]
      have h1 := mul_le_mul_of_nonneg_left hl1_lb (by positivity : 0 ≤ φ * δ / (2 * Real.pi))
      have h2 : (φ * δ / (2 * Real.pi)) * (2 * Real.pi * (1 - ε)) = φ * δ * (1 - ε) := by
        field_simp [Real.two_pi_pos.ne']
      linarith
    have hlin_nn : 0 ≤ φ * δ * (1 - ε) :=
      mul_nonneg (mul_nonneg hφ_pos.le hδ_pos.le) (by linarith)
    exact pow_le_pow_left₀ hlin_nn hlin 2
  have hstrict : φ ^ 2 * δ ^ 2 / (φ + 1) < (1 / 2 : ℝ) * (φ * δ * (1 - ε)) ^ 2 := by
    have hsq_gt : r₀ < (1 - ε) ^ 2 := by
      have : r₀ < 1 - 2 * ε := by dsimp only [ε]; linarith
      nlinarith [sq_nonneg ε]
    have hhalf_gt : 1 / (φ + 1) < (1 / 2 : ℝ) * (1 - ε) ^ 2 := by
      rw [show (1 : ℝ) / (φ + 1) = r₀ / 2 by dsimp only [r₀]; ring]
      linarith
    have hpos_pd : 0 < φ ^ 2 * δ ^ 2 := mul_pos (sq_pos_of_pos hφ_pos) (sq_pos_of_pos hδ_pos)
    have hmul := mul_lt_mul_of_pos_left hhalf_gt hpos_pd
    have h1 : φ ^ 2 * δ ^ 2 * (1 / (φ + 1)) = φ ^ 2 * δ ^ 2 / (φ + 1) := by ring
    have h2 : φ ^ 2 * δ ^ 2 * ((1 / 2 : ℝ) * (1 - ε) ^ 2) =
        (1 / 2 : ℝ) * (φ * δ * (1 - ε)) ^ 2 := by ring
    linarith
  exact ⟨f, fStar, hf_sm, hfStar_sm, hf_pos, hfStar_pos, hmass_f, hmass_fStar,
    hkl_ub.trans_lt (hstrict.trans_le (mul_le_mul_of_nonneg_left hl1_sq_lb (by positivity)))⟩

/-- Exponential Grönwall decay of the relative entropy along positive `C^{1,2}` classical solutions
of Model 1 for all `t ≥ 0`. -/
theorem relativeEntropy_model1_le_exp_mul (Pe : ℝ) {φ : ℝ} (hφ : 0 < φ)
    {u : SpatialTorus → ℝ} (hu : IsSmoothSpatial 2 u) (hrep : IsRepulsivePotential u)
    {f : ℝ → PhaseTorus → ℝ} (hsol : IsClassicalSolution (model1RHS Pe u) f)
    (hcd : ContDiff ℝ 1 (fun p : ℝ × ((Fin 2 → ℝ) × ℝ) ↦ phaseLift (f p.1) p.2))
    (hf2 : ∀ s, IsSmoothPhase 2 (f s)) (hpos : ∀ s ≥ 0, ∀ ξ, 0 < f s ξ)
    (hmass0 : (∫ ξ : PhaseTorus, f 0 ξ) = φ) {t : ℝ} (ht : 0 ≤ t) :
    relativeEntropy (f t) (homogeneousState φ) ≤
      Real.exp (-model1LSIConst * t) * relativeEntropy (f 0) (homogeneousState φ) := by
  let H : ℝ → ℝ := fun s ↦ relativeEntropy (f s) (homogeneousState φ)
  let Ψ : ℝ → ℝ := fun s ↦ Real.exp (model1LSIConst * s) * H s
  have hH_deriv : ∀ s ≥ 0, ∃ d : ℝ, HasDerivAt H d s ∧ d ≤ -model1LSIConst * H s := fun s hs ↦ by
    have hd := hasDerivAt_relativeEntropy_model1 Pe hφ hu hsol hcd (hf2 s) (hpos s hs)
    refine ⟨_, hd, ?_⟩
    rw [← hd.deriv]
    exact deriv_relativeEntropy_le_neg_model1LSIConst_mul Pe hφ hu hrep hsol hcd hf2 hmass0
      (hpos s hs)
  have hΨ_deriv : ∀ s ≥ 0, ∃ q : ℝ, HasDerivAt Ψ q s ∧ q ≤ 0 := fun s hs ↦ by
    obtain ⟨d, hd, hd_le⟩ := hH_deriv s hs
    have hexp : HasDerivAt (fun τ ↦ Real.exp (model1LSIConst * τ))
        (model1LSIConst * Real.exp (model1LSIConst * s)) s :=
      (((hasDerivAt_id' s).const_mul model1LSIConst).exp).congr_deriv (by ring)
    refine ⟨_, hexp.mul hd, ?_⟩
    have hfactor : model1LSIConst * Real.exp (model1LSIConst * s) * H s +
        Real.exp (model1LSIConst * s) * d =
        Real.exp (model1LSIConst * s) * (d + model1LSIConst * H s) := by ring
    rw [hfactor]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hΨ_cont : ContinuousOn Ψ (Ici (0 : ℝ)) := fun s hs ↦ by
    obtain ⟨q, hq, _⟩ := hΨ_deriv s hs
    exact hq.continuousAt.continuousWithinAt
  have hanti : AntitoneOn Ψ (Ici (0 : ℝ)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hΨ_cont
      (f' := fun s ↦ deriv Ψ s) ?_ ?_
    · intro s hs
      rw [interior_Ici] at hs
      obtain ⟨q, hq, _⟩ := hΨ_deriv s hs.le
      rw [hq.deriv]
      exact hq.hasDerivWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      obtain ⟨q, hq, hq_le⟩ := hΨ_deriv s hs.le
      rwa [hq.deriv]
  have hle : Ψ t ≤ Ψ 0 := hanti (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
  dsimp only [Ψ] at hle
  simp only [mul_zero, Real.exp_zero, one_mul] at hle
  calc H t = Real.exp (-model1LSIConst * t) * (Real.exp (model1LSIConst * t) * H t) := by
        rw [← mul_assoc, ← Real.exp_add]
        simp
    _ ≤ Real.exp (-model1LSIConst * t) * H 0 :=
        mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le

/-- Exponential `L¹` convergence of positive `C^{1,2}` classical solutions of Model 1 to the
homogeneous state `f_* = φ / (2π)` for arbitrary mass `φ > 0`. -/
theorem l1_dist_model1_le_exp (Pe : ℝ) {φ : ℝ} (hφ : 0 < φ)
    {u : SpatialTorus → ℝ} (hu : IsSmoothSpatial 2 u) (hrep : IsRepulsivePotential u)
    {f : ℝ → PhaseTorus → ℝ} (hsol : IsClassicalSolution (model1RHS Pe u) f)
    (hcd : ContDiff ℝ 1 (fun p : ℝ × ((Fin 2 → ℝ) × ℝ) ↦ phaseLift (f p.1) p.2))
    (hf2 : ∀ s, IsSmoothPhase 2 (f s)) (hpos : ∀ s ≥ 0, ∀ ξ, 0 < f s ξ)
    (hmass0 : (∫ ξ : PhaseTorus, f 0 ξ) = φ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ ξ : PhaseTorus, |f t ξ - homogeneousState φ ξ|) ≤
      Real.sqrt (2 * φ * relativeEntropy (f 0) (homogeneousState φ)) *
        Real.exp (-(model1LSIConst / 2) * t) := by
  have hmt : (∫ ξ : PhaseTorus, f t ξ) = φ := by
    rw [(integral_model1_solution_eq_initial Pe hu hsol hcd hf2 t).2, hmass0]
  have hckp := csiszar_kullback_pinsker_phaseTorus hφ (hf2 t).continuous
    (fun ξ ↦ (hpos t ht ξ).le) hmt
  have hgron := relativeEntropy_model1_le_exp_mul Pe hφ hu hrep hsol hcd hf2 hpos hmass0 ht
  have hsq : (∫ ξ : PhaseTorus, |f t ξ - homogeneousState φ ξ|) ^ 2 ≤
      (2 * φ * relativeEntropy (f 0) (homogeneousState φ)) *
        Real.exp (-(model1LSIConst / 2) * t) ^ 2 := by
    have h1 := hckp.trans hgron
    have hexp_sq : Real.exp (-model1LSIConst * t) =
        Real.exp (-(model1LSIConst / 2) * t) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hexp_sq] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos two_pos hφ).le
    have hcancel : (2 * φ) * ((1 / (2 * φ)) *
        (∫ ξ : PhaseTorus, |f t ξ - homogeneousState φ ξ|) ^ 2) =
        (∫ ξ : PhaseTorus, |f t ξ - homogeneousState φ ξ|) ^ 2 := by
      field_simp [hφ.ne']
    linarith
  have hckp0 := csiszar_kullback_pinsker_phaseTorus hφ (hf2 0).continuous
    (fun ξ ↦ (hpos 0 le_rfl ξ).le) hmass0
  have hH0_nn : 0 ≤ 2 * φ * relativeEntropy (f 0) (homogeneousState φ) :=
    mul_nonneg (mul_pos two_pos hφ).le
      ((mul_nonneg (by positivity) (sq_nonneg _)).trans hckp0)
  have hl1_nn : 0 ≤ ∫ ξ : PhaseTorus, |f t ξ - homogeneousState φ ξ| :=
    integral_nonneg fun _ ↦ abs_nonneg _
  calc (∫ ξ : PhaseTorus, |f t ξ - homogeneousState φ ξ|)
      = Real.sqrt ((∫ ξ : PhaseTorus, |f t ξ - homogeneousState φ ξ|) ^ 2) :=
        (Real.sqrt_sq hl1_nn).symm
    _ ≤ Real.sqrt ((2 * φ * relativeEntropy (f 0) (homogeneousState φ)) *
          Real.exp (-(model1LSIConst / 2) * t) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (2 * φ * relativeEntropy (f 0) (homogeneousState φ)) *
          Real.exp (-(model1LSIConst / 2) * t) := by
        rw [Real.sqrt_mul hH0_nn, Real.sqrt_sq (Real.exp_pos _).le]

/-- Exponential `L¹` convergence for physical occupied fraction `φ ∈ (0, 1]`:
`∫_Υ |f(t, ξ) - f_*(ξ)| dξ ≤ √(2 * relativeEntropy (f 0) f_*) * exp(-(c / 2) * t)`. -/
theorem l1_dist_model1_le_exp_of_le_one (Pe : ℝ) {φ : ℝ} (hφ : φ ∈ Ioc (0 : ℝ) 1)
    {u : SpatialTorus → ℝ} (hu : IsSmoothSpatial 2 u) (hrep : IsRepulsivePotential u)
    {f : ℝ → PhaseTorus → ℝ} (hsol : IsClassicalSolution (model1RHS Pe u) f)
    (hcd : ContDiff ℝ 1 (fun p : ℝ × ((Fin 2 → ℝ) × ℝ) ↦ phaseLift (f p.1) p.2))
    (hf2 : ∀ s, IsSmoothPhase 2 (f s)) (hpos : ∀ s ≥ 0, ∀ ξ, 0 < f s ξ)
    (hmass0 : (∫ ξ : PhaseTorus, f 0 ξ) = φ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ ξ : PhaseTorus, |f t ξ - homogeneousState φ ξ|) ≤
      Real.sqrt (2 * relativeEntropy (f 0) (homogeneousState φ)) *
        Real.exp (-(model1LSIConst / 2) * t) := by
  have hl1 := l1_dist_model1_le_exp Pe hφ.1 hu hrep hsol hcd hf2 hpos hmass0 ht
  have hckp0 := csiszar_kullback_pinsker_phaseTorus hφ.1 (hf2 0).continuous
    (fun ξ ↦ (hpos 0 le_rfl ξ).le) hmass0
  have hH0_nn : 0 ≤ relativeEntropy (f 0) (homogeneousState φ) :=
    (mul_nonneg (div_nonneg zero_le_one (mul_nonneg zero_le_two hφ.1.le))
      (sq_nonneg _)).trans hckp0
  have hsq : Real.sqrt (2 * φ * relativeEntropy (f 0) (homogeneousState φ)) ≤
      Real.sqrt (2 * relativeEntropy (f 0) (homogeneousState φ)) :=
    Real.sqrt_le_sqrt (by nlinarith [hφ.2])
  exact hl1.trans (mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le)

/-! ### Non-vacuity witness: non-constant repulsive potential and decaying PDE solution -/

/-- Non-constant smooth interaction potential `u(x) = cos(2π x₀)` on `SpatialTorus`. -/
def firstSpatialHarmonic (x : SpatialTorus) : ℝ :=
  (AddCircle.toCircle (x 0) : ℂ).re

theorem firstSpatialHarmonic_def :
    firstSpatialHarmonic = fun x ↦ (AddCircle.toCircle (x 0) : ℂ).re := by rfl

@[simp, grind =]
theorem firstSpatialHarmonic_apply (x : SpatialTorus) :
    firstSpatialHarmonic x = (AddCircle.toCircle (x 0) : ℂ).re := by rfl

private lemma toCircle_unit_re_coe (r : ℝ) :
    (AddCircle.toCircle (r : UnitAddCircle) : ℂ).re = Real.cos (2 * Real.pi * r) := by
  have h := fourier_coe_apply (T := (1 : ℝ)) (n := (1 : ℤ)) (x := r)
  rw [fourier_one] at h
  rw [show (AddCircle.toCircle (r : UnitAddCircle) : ℂ) =
      Complex.exp ((2 * Real.pi * r : ℝ) * Complex.I) by rw [h]; congr 1; push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

private lemma toCircle_unit_im_coe (r : ℝ) :
    (AddCircle.toCircle (r : UnitAddCircle) : ℂ).im = Real.sin (2 * Real.pi * r) := by
  have h := fourier_coe_apply (T := (1 : ℝ)) (n := (1 : ℤ)) (x := r)
  rw [fourier_one] at h
  rw [show (AddCircle.toCircle (r : UnitAddCircle) : ℂ) =
      Complex.exp ((2 * Real.pi * r : ℝ) * Complex.I) by rw [h]; congr 1; push_cast; ring,
    Complex.exp_ofReal_mul_I_im]

private lemma integrable_of_continuous_spatial {g : SpatialTorus → ℝ} (hg : Continuous g) :
    Integrable g volume :=
  hg.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- `firstSpatialHarmonic` is `C^∞` (and in particular `C²`) and satisfies
`IsRepulsivePotential`. -/
theorem isRepulsivePotential_firstSpatialHarmonic :
    IsSmoothSpatial 2 firstSpatialHarmonic ∧
      firstSpatialHarmonic 0 ≠ firstSpatialHarmonic (fun _ ↦ ((1 / 2 : ℝ) : UnitAddCircle)) ∧
      IsRepulsivePotential firstSpatialHarmonic := by
  have hlift : torusLift firstSpatialHarmonic = fun z : Fin 2 → ℝ ↦ Real.cos (2 * Real.pi * z 0) :=
    funext fun z ↦ by rw [torusLift_apply, firstSpatialHarmonic_apply, toCircle_unit_re_coe]
  have hsmooth : IsSmoothSpatial 2 firstSpatialHarmonic := by
    rw [isSmoothSpatial_iff, hlift]
    exact Real.contDiff_cos.comp
      (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)))
  have hnonconst :
      firstSpatialHarmonic 0 ≠ firstSpatialHarmonic (fun _ ↦ ((1 / 2 : ℝ) : UnitAddCircle)) := by
    have h0 : firstSpatialHarmonic 0 = 1 := by
      change (AddCircle.toCircle ((0 : ℝ) : UnitAddCircle) : ℂ).re = 1
      rw [toCircle_unit_re_coe, mul_zero, Real.cos_zero]
    have hhalf : firstSpatialHarmonic (fun _ ↦ ((1 / 2 : ℝ) : UnitAddCircle)) = -1 := by
      rw [firstSpatialHarmonic_apply, toCircle_unit_re_coe,
        show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
    rw [h0, hhalf]; norm_num
  refine ⟨hsmooth, hnonconst, ?_⟩
  rw [isRepulsivePotential_iff]
  intro g hg _
  let s₁ : SpatialTorus → ℝ := fun x ↦ (AddCircle.toCircle (x 0) : ℂ).im
  have hs₁_lift : torusLift s₁ = fun z : Fin 2 → ℝ ↦ Real.sin (2 * Real.pi * z 0) :=
    funext fun z ↦ by rw [torusLift_apply]; exact toCircle_unit_im_coe (z 0)
  have hs₁_cd : ContDiff ℝ 1 (torusLift s₁) := by
    rw [hs₁_lift]
    exact Real.contDiff_sin.comp
      (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)))
  have hc₁_cd : ContDiff ℝ 1 (torusLift firstSpatialHarmonic) :=
    (isSmoothSpatial_iff 1 _).1 (hsmooth.of_le one_le_two)
  have hc₁_cont : Continuous firstSpatialHarmonic := continuous_of_contDiff_torusLift hc₁_cd
  have hs₁_cont : Continuous s₁ := continuous_of_contDiff_torusLift hs₁_cd
  have hρ_cont : Continuous (spaceDensity g) := continuous_spaceDensity hg.continuous
  let Cg : ℝ := ∫ y : SpatialTorus, firstSpatialHarmonic y * spaceDensity g y
  let Sg : ℝ := ∫ y : SpatialTorus, s₁ y * spaceDensity g y
  have hi1 : Integrable (fun y : SpatialTorus ↦ firstSpatialHarmonic y * spaceDensity g y) volume :=
    integrable_of_continuous_spatial (hc₁_cont.mul hρ_cont)
  have hi2 : Integrable (fun y : SpatialTorus ↦ s₁ y * spaceDensity g y) volume :=
    integrable_of_continuous_spatial (hs₁_cont.mul hρ_cont)
  have hpot : meanFieldPotential firstSpatialHarmonic g =
      fun x ↦ Cg * firstSpatialHarmonic x + Sg * s₁ x := funext fun x ↦ by
    rw [meanFieldPotential_apply, torusConv_apply]
    have hsub : ∀ y : SpatialTorus,
        firstSpatialHarmonic (x - y) * spaceDensity g y =
          firstSpatialHarmonic x * (firstSpatialHarmonic y * spaceDensity g y) +
            s₁ x * (s₁ y * spaceDensity g y) := fun y ↦ by
      obtain ⟨zx, rfl⟩ := surjective_coe x
      obtain ⟨zy, rfl⟩ := surjective_coe y
      have hxy : ((fun i ↦ (zx i : UnitAddCircle)) - fun i ↦ (zy i : UnitAddCircle)) 0 =
          ((zx 0 - zy 0 : ℝ) : UnitAddCircle) := by simp [QuotientAddGroup.mk_sub]
      simp only [firstSpatialHarmonic_apply, s₁, hxy, toCircle_unit_re_coe, toCircle_unit_im_coe]
      rw [show 2 * Real.pi * (zx 0 - zy 0) = 2 * Real.pi * zx 0 - 2 * Real.pi * zy 0 by ring,
        Real.cos_sub]
      ring
    simp_rw [hsub]
    rw [integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul]
    dsimp only [Cg, Sg]; ring
  have hdc0 : ∀ x : SpatialTorus,
      torusPartDeriv firstSpatialHarmonic 0 x = -2 * Real.pi * s₁ x := fun x ↦ by
    obtain ⟨z, rfl⟩ := surjective_coe x
    rw [torusPartDeriv_coe, hlift]
    have hfun : (fun r : ℝ ↦ Real.cos (2 * Real.pi * Function.update z 0 r 0)) =
        fun r : ℝ ↦ Real.cos (2 * Real.pi * r) := funext fun r ↦ by simp
    rw [hfun]
    have hd := (((hasDerivAt_id' (z 0)).const_mul (2 * Real.pi)).cos).deriv
    rw [hd]; dsimp only [s₁]; rw [toCircle_unit_im_coe]; ring
  have hds0 : ∀ x : SpatialTorus,
      torusPartDeriv s₁ 0 x = 2 * Real.pi * firstSpatialHarmonic x := fun x ↦ by
    obtain ⟨z, rfl⟩ := surjective_coe x
    rw [torusPartDeriv_coe, hs₁_lift]
    have hfun : (fun r : ℝ ↦ Real.sin (2 * Real.pi * Function.update z 0 r 0)) =
        fun r : ℝ ↦ Real.sin (2 * Real.pi * r) := funext fun r ↦ by simp
    rw [hfun]
    have hd := (((hasDerivAt_id' (z 0)).const_mul (2 * Real.pi)).sin).deriv
    rw [hd, firstSpatialHarmonic_apply, toCircle_unit_re_coe]; ring
  have hdc1 : ∀ x : SpatialTorus, torusPartDeriv firstSpatialHarmonic 1 x = 0 := fun x ↦ by
    obtain ⟨z, rfl⟩ := surjective_coe x
    rw [torusPartDeriv_coe, hlift]
    have hfun : (fun r : ℝ ↦ Real.cos (2 * Real.pi * Function.update z 1 r 0)) =
        fun _ : ℝ ↦ Real.cos (2 * Real.pi * z 0) := funext fun r ↦ by simp
    rw [hfun, deriv_const]
  have hds1 : ∀ x : SpatialTorus, torusPartDeriv s₁ 1 x = 0 := fun x ↦ by
    obtain ⟨z, rfl⟩ := surjective_coe x
    rw [torusPartDeriv_coe, hs₁_lift]
    have hfun : (fun r : ℝ ↦ Real.sin (2 * Real.pi * Function.update z 1 r 0)) =
        fun _ : ℝ ↦ Real.sin (2 * Real.pi * z 0) := funext fun r ↦ by simp
    rw [hfun, deriv_const]
  let w : SpatialTorus → ℝ := fun x ↦ 2 * Real.pi * (-Cg * s₁ x + Sg * firstSpatialHarmonic x)
  have hw_cd : ContDiff ℝ 1 (torusLift w) := by
    have heq : torusLift w =
        fun z ↦ 2 * Real.pi * (-Cg * torusLift s₁ z + Sg * torusLift firstSpatialHarmonic z) :=
      funext fun z ↦ by simp only [w, torusLift_apply]
    rw [heq]
    exact contDiff_const.mul ((contDiff_const.mul hs₁_cd).add (contDiff_const.mul hc₁_cd))
  have hw_deriv : ∀ x : SpatialTorus,
      torusPartDeriv w 0 x = -(2 * Real.pi) ^ 2 * (Cg * firstSpatialHarmonic x + Sg * s₁ x) :=
    fun x ↦ by
      obtain ⟨z, rfl⟩ := surjective_coe x
      rw [torusPartDeriv_coe]
      have hfun : (fun r : ℝ ↦ torusLift w (Function.update z 0 r)) =
          fun r ↦ 2 * Real.pi * (-Cg * Real.sin (2 * Real.pi * r) +
            Sg * Real.cos (2 * Real.pi * r)) := funext fun r ↦ by
        simp only [w, s₁, torusLift_apply, toCircle_unit_im_coe, firstSpatialHarmonic_apply,
          toCircle_unit_re_coe, Function.update_self]
      rw [hfun]
      have hd1 := (((hasDerivAt_id' (z 0)).const_mul (2 * Real.pi)).sin).const_mul (-Cg)
      have hd2 := (((hasDerivAt_id' (z 0)).const_mul (2 * Real.pi)).cos).const_mul Sg
      have hd : HasDerivAt
          (fun r : ℝ ↦ 2 * Real.pi * (-Cg * Real.sin (2 * Real.pi * r) +
            Sg * Real.cos (2 * Real.pi * r)))
          (2 * Real.pi * (-Cg * (Real.cos (2 * Real.pi * z 0) * (2 * Real.pi * 1)) +
            Sg * (-Real.sin (2 * Real.pi * z 0) * (2 * Real.pi * 1)))) (z 0) :=
        ((hd1.add hd2).const_mul (2 * Real.pi)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      rw [hd.deriv]
      simp only [firstSpatialHarmonic_apply, s₁, toCircle_unit_re_coe, toCircle_unit_im_coe]
      ring
  have hgrad0 : ∀ x : SpatialTorus,
      (spatialGrad (meanFieldPotential firstSpatialHarmonic g) x).ofLp 0 = w x := fun x ↦ by
    rw [spatialGrad_apply_coord, hpot, torusPartDeriv_apply]
    have h1 := hasDerivAt_torus_single hc₁_cd 0 x 0
    have h2 := hasDerivAt_torus_single hs₁_cd 0 x 0
    have hx0 : x + Pi.single 0 ((0 : ℝ) : UnitAddCircle) = x := by simp
    rw [hx0] at h1 h2
    have hd : HasDerivAt
        (fun s : ℝ ↦ Cg * firstSpatialHarmonic (x + Pi.single 0 (s : UnitAddCircle)) +
          Sg * s₁ (x + Pi.single 0 (s : UnitAddCircle)))
        (Cg * torusPartDeriv firstSpatialHarmonic 0 x + Sg * torusPartDeriv s₁ 0 x) 0 :=
      ((h1.const_mul Cg).add (h2.const_mul Sg)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [hd.deriv, hdc0, hds0]
    dsimp only [w]; ring
  have hgrad1 : ∀ x : SpatialTorus,
      (spatialGrad (meanFieldPotential firstSpatialHarmonic g) x).ofLp 1 = 0 := fun x ↦ by
    rw [spatialGrad_apply_coord, hpot, torusPartDeriv_apply]
    have h1 := hasDerivAt_torus_single hc₁_cd 1 x 0
    have h2 := hasDerivAt_torus_single hs₁_cd 1 x 0
    have hx1 : x + Pi.single 1 ((0 : ℝ) : UnitAddCircle) = x := by simp
    rw [hx1] at h1 h2
    have hd : HasDerivAt
        (fun s : ℝ ↦ Cg * firstSpatialHarmonic (x + Pi.single 1 (s : UnitAddCircle)) +
          Sg * s₁ (x + Pi.single 1 (s : UnitAddCircle)))
        (Cg * torusPartDeriv firstSpatialHarmonic 1 x + Sg * torusPartDeriv s₁ 1 x) 0 :=
      ((h1.const_mul Cg).add (h2.const_mul Sg)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [hd.deriv, hdc1, hds1]; ring
  have hinner : ∀ ξ : PhaseTorus,
      ⟪phaseGradX g ξ, spatialGrad (meanFieldPotential firstSpatialHarmonic g) ξ.1⟫ =
        (phaseGradX g ξ).ofLp 0 * w ξ.1 := fun ξ ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two, hgrad0, hgrad1]
    simp [mul_comm]
  simp_rw [hinner]
  have hw_cont : Continuous w := continuous_of_contDiff_torusLift hw_cd
  have hcont_int : Continuous fun ξ : PhaseTorus ↦ (phaseGradX g ξ).ofLp 0 * w ξ.1 :=
    (continuous_phaseGradX_coord hg 0).mul (hw_cont.comp continuous_fst)
  rw [integral_phaseTorus_eq_symm hcont_int]
  have hsl : ∀ θ : AngleCircle,
      (∫ x : SpatialTorus, (phaseGradX g (x, θ)).ofLp 0 * w x) =
        (2 * Real.pi) ^ 2 * ∫ x : SpatialTorus,
          g (x, θ) * (Cg * firstSpatialHarmonic x + Sg * s₁ x) := fun θ ↦ by
    have hgθ : ContDiff ℝ 1 (torusLift fun x ↦ g (x, θ)) :=
      (isSmoothSpatial_iff 1 _).1 (hg.spatialSlice θ)
    have hcomm : (fun x : SpatialTorus ↦ (phaseGradX g (x, θ)).ofLp 0 * w x) =
        fun x ↦ w x * torusPartDeriv (fun y ↦ g (y, θ)) 0 x :=
      funext fun x ↦ by rw [phaseGradX_apply_coord, mul_comm]
    rw [hcomm, integral_mul_torusPartDeriv hw_cd hgθ 0]
    simp_rw [hw_deriv]
    have hpull : (fun x : SpatialTorus ↦
        -(2 * Real.pi) ^ 2 * (Cg * firstSpatialHarmonic x + Sg * s₁ x) * g (x, θ)) =
        fun x ↦ -(2 * Real.pi) ^ 2 * (g (x, θ) * (Cg * firstSpatialHarmonic x + Sg * s₁ x)) :=
      funext fun _ ↦ by ring
    rw [hpull, integral_const_mul]
    ring
  simp_rw [hsl]
  rw [integral_const_mul]
  have hc_rhs : Continuous fun ξ : PhaseTorus ↦
      g ξ * (Cg * firstSpatialHarmonic ξ.1 + Sg * s₁ ξ.1) :=
    hg.continuous.mul (((continuous_const.mul hc₁_cont).add
      (continuous_const.mul hs₁_cont)).comp continuous_fst)
  rw [← integral_phaseTorus_eq_symm hc_rhs, integral_phaseTorus_eq hc_rhs]
  have hsl2 : ∀ x : SpatialTorus,
      (∫ θ : AngleCircle, g (x, θ) * (Cg * firstSpatialHarmonic x + Sg * s₁ x)) =
        Cg * (firstSpatialHarmonic x * spaceDensity g x) + Sg * (s₁ x * spaceDensity g x) :=
    fun x ↦ by
      rw [integral_mul_const, ← spaceDensity_apply]
      ring
  simp_rw [hsl2]
  rw [integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul]
  change 0 ≤ (2 * Real.pi) ^ 2 * (Cg * Cg + Sg * Sg)
  nlinarith [sq_nonneg Cg, sq_nonneg Sg, sq_nonneg (2 * Real.pi)]

/-- Non-stationary smooth positive angular-mode classical solution
`f(t, (x, θ)) = (φ / (2π)) * (1 + (1/2) exp(-t) cos θ)` of Model 1 for any `Pe` and `u`. -/
def angularModeSolution (φ : ℝ) (t : ℝ) (ξ : PhaseTorus) : ℝ :=
  (φ / (2 * Real.pi)) * (1 + (1 / 2 : ℝ) * Real.exp (-t) * (orientationVec ξ.2).ofLp 0)

theorem angularModeSolution_def (φ : ℝ) :
    angularModeSolution φ = fun t ξ ↦
      (φ / (2 * Real.pi)) * (1 + (1 / 2 : ℝ) * Real.exp (-t) * (orientationVec ξ.2).ofLp 0) := by
  rfl

@[simp, grind =]
theorem angularModeSolution_apply (φ : ℝ) (t : ℝ) (ξ : PhaseTorus) :
    angularModeSolution φ t ξ =
      (φ / (2 * Real.pi)) * (1 + (1 / 2 : ℝ) * Real.exp (-t) * (orientationVec ξ.2).ofLp 0) := by
  rfl

/-- Simultaneous non-vacuity witness for Model 1 nonlinear stability: for every Péclet number
`Pe`, `firstSpatialHarmonic` and `angularModeSolution (1 / 2)` satisfy every hypothesis of the
relative-entropy dissipation, logarithmic Sobolev, and exponential `L¹` convergence theorems
with non-constant repulsive potential and strictly positive initial relative entropy. -/
theorem exists_nonconstant_model1_stability_witness (Pe : ℝ) :
    ∃ (u : SpatialTorus → ℝ) (f : ℝ → PhaseTorus → ℝ),
      IsSmoothSpatial 2 u ∧
      (∃ x y, u x ≠ u y) ∧
      IsRepulsivePotential u ∧
      IsClassicalSolution (model1RHS Pe u) f ∧
      ContDiff ℝ 1 (fun p : ℝ × ((Fin 2 → ℝ) × ℝ) ↦ phaseLift (f p.1) p.2) ∧
      (∀ s, IsSmoothPhase 2 (f s)) ∧
      (∀ s ≥ 0, ∀ ξ, 0 < f s ξ) ∧
      (∫ ξ : PhaseTorus, f 0 ξ) = (1 / 2 : ℝ) ∧
      0 < relativeEntropy (f 0) (homogeneousState (1 / 2)) := by
  obtain ⟨hu_s, hu_ne, hu_rep⟩ := isRepulsivePotential_firstSpatialHarmonic
  let f := angularModeSolution (1 / 2)
  have hcd_top : ContDiff ℝ ⊤ (fun p : ℝ × ((Fin 2 → ℝ) × ℝ) ↦ phaseLift (f p.1) p.2) := by
    have heq : (fun p : ℝ × ((Fin 2 → ℝ) × ℝ) ↦ phaseLift (f p.1) p.2) =
        fun p ↦ ((1 / 2 : ℝ) / (2 * Real.pi)) *
          (1 + (1 / 2 : ℝ) * Real.exp (-p.1) * Real.cos p.2.2) :=
      funext fun p ↦ by
        dsimp only [f]
        rw [phaseLift_apply, angularModeSolution_apply, orientationVec_coe_zero]
    rw [heq]
    exact contDiff_const.mul (contDiff_const.add
      ((contDiff_const.mul (Real.contDiff_exp.comp contDiff_fst.neg)).mul
        (Real.contDiff_cos.comp (contDiff_snd.comp contDiff_snd))))
  have hf2 : ∀ s, IsSmoothPhase 2 (f s) := fun s ↦ by
    rw [isSmoothPhase_iff]
    exact (hcd_top.comp (contDiff_const.prodMk contDiff_id)).of_le le_top
  have hpos : ∀ s ≥ 0, ∀ ξ, 0 < f s ξ := fun s hs ξ ↦ by
    dsimp only [f]
    rw [angularModeSolution_apply]
    obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective ξ.2
    rw [← hr, orientationVec_coe_zero]
    have hexp_le : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hexp_pos : 0 < Real.exp (-s) := Real.exp_pos _
    have hcos : -1 ≤ Real.cos r := Real.neg_one_le_cos r
    have hinner : 0 < 1 + (1 / 2 : ℝ) * Real.exp (-s) * Real.cos r := by nlinarith
    exact mul_pos (div_pos (by norm_num) Real.two_pi_pos) hinner
  have hρ : ∀ s x, spaceDensity (f s) x = (1 / 2 : ℝ) := fun s x ↦ by
    dsimp only [f]
    rw [spaceDensity_apply]
    simp_rw [angularModeSolution_apply]
    have h1 : Integrable (fun _ : AngleCircle ↦ (1 : ℝ)) volume := integrable_const 1
    have h2 : Integrable (fun θ : AngleCircle ↦
        (1 / 2 : ℝ) * Real.exp (-s) * (orientationVec θ).ofLp 0) volume :=
      ((continuous_orientationVec_coord 0).const_mul _).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    rw [integral_const_mul, integral_add h1 h2, integral_const, volume_real_angleCircle_univ,
      smul_eq_mul, mul_one, integral_const_mul, integral_orientationVec_coord 0, mul_zero,
      add_zero]
    field_simp [Real.two_pi_pos.ne']
  have hmass0 : (∫ ξ : PhaseTorus, f 0 ξ) = (1 / 2 : ℝ) := by
    rw [← integral_spaceDensity_eq (hf2 0).continuous]
    simp_rw [hρ 0, integral_const, volume_real_spatialTorus_univ, smul_eq_mul, one_mul]
  have hsol : IsClassicalSolution (model1RHS Pe firstSpatialHarmonic) f := by
    rw [isClassicalSolution_iff]
    intro s ξ
    have hpot_const : meanFieldPotential firstSpatialHarmonic (f s) =
        fun _ ↦ (1 / 2 : ℝ) * ∫ y : SpatialTorus, firstSpatialHarmonic y := funext fun x ↦ by
      rw [meanFieldPotential_apply, torusConv_apply]
      simp_rw [hρ s, mul_comm _ (1 / 2 : ℝ)]
      rw [integral_const_mul]
      have hmp := meanFieldPotential_homogeneousState firstSpatialHarmonic 1 x
      rw [meanFieldPotential_apply, torusConv_apply] at hmp
      simp_rw [spaceDensity_homogeneousState, mul_one, one_mul] at hmp
      rw [hmp]
    have hadv0 : phaseDivX (fun η ↦ f s η • orientationVec η.2) ξ = 0 := by
      rw [phaseDivX_smul_orientationVec]
      have hgx : phaseGradX (f s) ξ = 0 := by
        ext i; rw [phaseGradX_apply_coord, torusPartDeriv_apply]
        dsimp only [f]; simp_rw [angularModeSolution_apply, deriv_const]; rfl
      rw [hgx, inner_zero_left]
    have hlapX0 : phaseLaplacianX (f s) ξ = 0 := by
      rw [phaseLaplacianX_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have h0 : torusPartDeriv (fun x ↦ f s (x, ξ.2)) i = fun _ ↦ 0 := funext fun x ↦ by
        rw [torusPartDeriv_apply]; dsimp only [f]; simp_rw [angularModeSolution_apply, deriv_const]
      rw [h0, torusPartDeriv_apply, deriv_const]
    have hpot0 : phaseDivX
        (fun η ↦ f s η • spatialGrad (meanFieldPotential firstSpatialHarmonic (f s)) η.1) ξ = 0 :=
      by
        have hg0 : spatialGrad (meanFieldPotential firstSpatialHarmonic (f s)) = fun _ ↦ 0 := by
          ext x i; rw [spatialGrad_apply_coord, hpot_const, torusPartDeriv_apply, deriv_const]
          rfl
        simp [phaseDivX_apply, hg0, torusPartDeriv_apply]
    have hlapθ : phaseLaplacianTheta (f s) ξ =
        -((1 / 2 : ℝ) / (2 * Real.pi)) * ((1 / 2 : ℝ) * Real.exp (-s)) *
          (orientationVec ξ.2).ofLp 0 := by
      rw [phaseLaplacianTheta_apply]
      have hd1 : addCircleDeriv (fun ψ ↦ f s (ξ.1, ψ)) = fun ψ ↦
          (((1 / 2 : ℝ) / (2 * Real.pi)) * ((1 / 2 : ℝ) * Real.exp (-s))) *
            addCircleDeriv (fun θ' ↦ (orientationVec θ').ofLp 0) ψ := funext fun ψ ↦ by
        obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective ψ
        rw [addCircleDeriv_coe, addCircleDeriv_coe]
        dsimp only [f]
        have hfun : (fun q : ℝ ↦ angularModeSolution (1 / 2) s (ξ.1, (q : AngleCircle))) =
            fun q : ℝ ↦ ((1 / 2 : ℝ) / (2 * Real.pi)) +
              (((1 / 2 : ℝ) / (2 * Real.pi)) * ((1 / 2 : ℝ) * Real.exp (-s))) *
                (orientationVec (q : AngleCircle)).ofLp 0 := funext fun q ↦ by
          rw [angularModeSolution_apply]; ring
        rw [hfun, deriv_const_add, deriv_const_mul_field]
      rw [hd1]
      obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective ξ.2
      rw [← hr, addCircleDeriv_coe, deriv_const_mul_field, ← addCircleDeriv_coe,
        addCircleDeriv_two_orientationVec 0]
      ring
    have hrhs : model1RHS Pe firstSpatialHarmonic (f s) ξ =
        -((1 / 2 : ℝ) / (2 * Real.pi)) * ((1 / 2 : ℝ) * Real.exp (-s)) *
          (orientationVec ξ.2).ofLp 0 := by
      rw [model1RHS_apply, hadv0, hlapX0, hpot0, hlapθ]; ring
    rw [hrhs]
    have hd_exp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-s)) s :=
      ((hasDerivAt_id' s).neg.exp).congr_deriv (by simp)
    have hd_f : HasDerivAt (fun τ : ℝ ↦ f τ ξ)
        (((1 / 2 : ℝ) / (2 * Real.pi)) *
          (0 + (1 / 2 : ℝ) * (-Real.exp (-s)) * (orientationVec ξ.2).ofLp 0)) s := by
      dsimp only [f]
      simp_rw [angularModeSolution_apply]
      exact (((hasDerivAt_const s (1 : ℝ)).add
        ((hd_exp.const_mul (1 / 2 : ℝ)).mul_const ((orientationVec ξ.2).ofLp 0))).const_mul _)
    exact hd_f.congr_deriv (by ring)
  have hent_pos : 0 < relativeEntropy (f 0) (homogeneousState (1 / 2)) := by
    have hckp := csiszar_kullback_pinsker_phaseTorus_of_le_one ⟨by norm_num, by norm_num⟩
      (hf2 0).continuous (fun ξ ↦ (hpos 0 le_rfl ξ).le) hmass0
    have hl1_pos : 0 < ∫ ξ : PhaseTorus, |f 0 ξ - homogeneousState (1 / 2) ξ| := by
      have hc : Continuous fun ξ : PhaseTorus ↦ |f 0 ξ - homogeneousState (1 / 2) ξ| :=
        ((hf2 0).continuous.sub (isSmoothPhase_homogeneousState 0 (1 / 2)).continuous).abs
      rw [integral_phaseTorus_eq hc]
      have hsl : ∀ x : SpatialTorus,
          (∫ θ : AngleCircle, |f 0 (x, θ) - homogeneousState (1 / 2) (x, θ)|) =
            ((1 / 4 : ℝ) / (2 * Real.pi)) *
              ∫ r : ℝ in (0 : ℝ)..(2 * Real.pi), |Real.cos r| := fun x ↦ by
        rw [← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0
          (fun θ ↦ |f 0 (x, θ) - homogeneousState (1 / 2) (x, θ)|), zero_add]
        have hpt : (fun r : ℝ ↦
            |f 0 (x, (r : AngleCircle)) - homogeneousState (1 / 2) (x, (r : AngleCircle))|) =
            fun r : ℝ ↦ ((1 / 4 : ℝ) / (2 * Real.pi)) * |Real.cos r| := funext fun r ↦ by
          dsimp only [f]
          rw [angularModeSolution_apply, homogeneousState_apply, orientationVec_coe_zero,
            neg_zero, Real.exp_zero, mul_one]
          have hsub : (1 / 2 : ℝ) / (2 * Real.pi) * (1 + 1 / 2 * Real.cos r) -
              (1 / 2 : ℝ) / (2 * Real.pi) =
              ((1 / 4 : ℝ) / (2 * Real.pi)) * Real.cos r := by ring
          rw [hsub, abs_mul, abs_of_pos (div_pos (by norm_num) Real.two_pi_pos)]
        rw [hpt, intervalIntegral.integral_const_mul]
      simp_rw [hsl, integral_const, volume_real_spatialTorus_univ, smul_eq_mul, one_mul]
      have hint_cos : 0 < ∫ r : ℝ in (0 : ℝ)..(2 * Real.pi), |Real.cos r| :=
        intervalIntegral.integral_pos Real.two_pi_pos Real.continuous_cos.abs.continuousOn
          (fun _ _ ↦ abs_nonneg _)
          ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩, by simp⟩
      exact mul_pos (div_pos (by norm_num) Real.two_pi_pos) hint_cos
    nlinarith [sq_pos_of_pos hl1_pos]
  exact ⟨firstSpatialHarmonic, f, hu_s, ⟨0, _, hu_ne⟩, hu_rep, hsol,
    hcd_top.of_le le_top, hf2, hpos, hmass0, hent_pos⟩

end Papers.arxiv_2110_07054
end
