module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ari Pakman, Amin Nejatbakhsh, Dar Gilboa,
   Abdullah Makkeh, Luca Mazzucato, Michael Wibral, Elad Schneidman, "Estimating the Unique
   Information of Continuous Variables", arXiv:2102.00218 (v5),
   https://arxiv.org/abs/2102.00218. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_00218.CopulaParametrization
public import PaperLib.InformationTheory.KullbackLeibler.ImportanceWeightedBound
public import PaperLib.Probability.Copula.Gaussian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Variational Upper Bound and Reparametrization Gradients

Formalization of Section 3.2 and Appendix A of `arXiv:2102.00218` under standard Lean axioms:
* **Section 3.2**: pair-copula factorization `toReal_condIndepMutualInfo_pairFactored_eq`,
  multi-sample IWAE bound `variationalLowerBound`, KL gap, monotonicity, asymptotic tightness,
  and `toReal_condIndepMutualInfo_le_variationalUpper`.
* **Appendix A**: pathwise reparametrization derivative, IBP identity, single-coordinate and
  `A`-sample DREGs identities (`dregs_gradient_identity`), and `eq_B2_estimate_K_erratum` (`1/K`).

## Formalization Notes
* Appendix A (`eq:B2_estimate`, line 1168): prints `1/K` for `1/A`;
  see `eq_B2_estimate_K_erratum`.
-/

public section

namespace Papers.arxiv_2102_00218

open Filter Function MeasureTheory InformationTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

section CopulaObjective

private lemma setIntegral_Ioo_zero_one_eq_interval {g : ℝ → ℝ} :
    ∫ x in Ioo (0 : ℝ) 1, g x = ∫ x in (0 : ℝ)..1, g x := by
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioo_ae_eq_Ioc]

private lemma integrableOn_Ioo_of_intervalIntegral_ne_zero {g : ℝ → ℝ}
    (hpos : ∫ x in (0 : ℝ)..1, g x ≠ 0) : IntegrableOn g (Ioo (0 : ℝ) 1) volume := by
  have hii : IntervalIntegrable g volume 0 1 := by
    by_contra h; exact hpos (intervalIntegral.integral_undef h)
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hii).congr_set_ae
    Ioo_ae_eq_Ioc

private lemma lintegral_Ioo_eq_ofReal_intervalIntegral {g : ℝ → ℝ}
    (hg_nn : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ g x) (hg_int : IntegrableOn g (Ioo (0 : ℝ) 1)) :
    ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (g x) =
      ENNReal.ofReal (∫ x in (0 : ℝ)..1, g x) := by
  rw [← setIntegral_Ioo_zero_one_eq_interval]
  exact (ofReal_integral_eq_lintegral_ofReal hg_int
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hg_nn))).symm

private lemma ae_pos_marginal₂₃_of_pos {c : ℝ × ℝ × ℝ → ℝ} (hc : IsCopulaDensity₃ c) :
    ∀ᵐ u ∂((volume : Measure (ℝ × ℝ × ℝ)).restrict
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)),
      c u = 0 ∨ 0 < IsCopulaDensity₃.marginal₂₃ c (u.2.1, u.2.2) := by
  let I : Set ℝ := Ioo 0 1; let I₂ : Set (ℝ × ℝ) := I ×ˢ I
  let S : Set (ℝ × ℝ) := {p ∈ I₂ | IsCopulaDensity₃.marginal₂₃ c p = 0}
  have hS : MeasurableSet S := (measurableSet_Ioo.prod measurableSet_Ioo).inter
    (measurableSet_eq_fun hc.marginal₂₃_isCopulaDensity₂.measurable measurable_const)
  have hvol : (volume : Measure (ℝ × ℝ × ℝ)).restrict (I ×ˢ S) =
      (volume.restrict I).prod (volume.restrict S) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hint_E : IntegrableOn c (I ×ˢ S) volume := hc.integrable.integrableOn
  have hzero_int : ∫ u in I ×ˢ S, c u = 0 := by
    rw [hvol, integral_prod_symm c (hvol ▸ hint_E)]
    refine setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦ ?_
    rw [setIntegral_Ioo_zero_one_eq_interval, ← IsCopulaDensity₃.marginal₂₃_def]; exact hp.2
  have hae_E := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hc.nonneg) hint_E).mp
    hzero_int
  have hIS : MeasurableSet (I ×ˢ S) := measurableSet_Ioo.prod hS
  change ∀ᵐ u ∂((volume : Measure (ℝ × ℝ × ℝ)).restrict (I ×ˢ S)), c u = 0 at hae_E
  rw [show (volume : Measure (ℝ × ℝ × ℝ)).restrict (I ×ˢ S) =
      ((volume : Measure (ℝ × ℝ × ℝ)).restrict (I ×ˢ I₂)).restrict (I ×ˢ S) from
      (Measure.restrict_restrict_of_subset (Set.prod_mono Subset.rfl (sep_subset I₂ _))).symm,
    ae_restrict_iff' hIS] at hae_E
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod
    (measurableSet_Ioo.prod measurableSet_Ioo)), hae_E] with u hu hE0
  by_cases hm0 : IsCopulaDensity₃.marginal₂₃ c (u.2.1, u.2.2) = 0
  · exact Or.inl (hE0 ⟨hu.1, ⟨hu.2.1, hu.2.2⟩, hm0⟩)
  · exact Or.inr (lt_of_le_of_ne (hc.marginal₂₃_isCopulaDensity₂.nonneg _) (Ne.symm hm0))

private lemma integral_prod_marginal₂₃_log {c : ℝ × ℝ × ℝ → ℝ} (hc : IsCopulaDensity₃ c)
    (hint₂ : IntegrableOn
      (fun p ↦ IsCopulaDensity₃.marginal₂₃ c p * Real.log (IsCopulaDensity₃.marginal₂₃ c p))
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) volume) :
    IntegrableOn (fun u ↦ c u * Real.log (IsCopulaDensity₃.marginal₂₃ c (u.2.1, u.2.2)))
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) volume ∧
      ∫ u in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
        c u * Real.log (IsCopulaDensity₃.marginal₂₃ c (u.2.1, u.2.2)) =
      ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
        IsCopulaDensity₃.marginal₂₃ c p * Real.log (IsCopulaDensity₃.marginal₂₃ c p) := by
  let I : Set ℝ := Ioo 0 1; let I₂ : Set (ℝ × ℝ) := I ×ˢ I
  let f : ℝ × ℝ × ℝ → ℝ := fun u ↦ c u * Real.log (IsCopulaDensity₃.marginal₂₃ c (u.2.1, u.2.2))
  have hf_meas : Measurable f := hc.measurable.mul
    (Real.measurable_log.comp (hc.marginal₂₃_isCopulaDensity₂.measurable.comp measurable_snd))
  have hvol : (volume : Measure (ℝ × ℝ × ℝ)).restrict (I ×ˢ I₂) =
      (volume.restrict I).prod (volume.restrict I₂) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hae_slice : ∀ᵐ p ∂(volume.restrict I₂), Integrable (fun u_y ↦ c (u_y, p.1, p.2))
      (volume.restrict I) :=
    (by rw [← hvol]; exact hc.integrable.integrableOn :
      Integrable c ((volume.restrict I).prod (volume.restrict I₂))).prod_left_ae
  have hfin : HasFiniteIntegral f ((volume : Measure (ℝ × ℝ × ℝ)).restrict (I ×ˢ I₂)) := by
    rw [HasFiniteIntegral, hvol, lintegral_prod_symm _ hf_meas.eNorm.aemeasurable]
    have hcongr : (fun p : ℝ × ℝ ↦ ∫⁻ u_y in I, ‖f (u_y, p.1, p.2)‖ₑ) =ᵐ[volume.restrict I₂]
        fun p ↦ ‖IsCopulaDensity₃.marginal₂₃ c p *
          Real.log (IsCopulaDensity₃.marginal₂₃ c p)‖ₑ := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo), hae_slice]
        with p _ hp_int
      have hslice_eq : (fun u_y ↦ ‖f (u_y, p.1, p.2)‖ₑ) = fun u_y ↦
          ENNReal.ofReal (c (u_y, p.1, p.2)) * ‖Real.log (IsCopulaDensity₃.marginal₂₃ c p)‖ₑ :=
        funext fun u_y ↦ by simp only [f, eNorm_mul, Real.eNorm_eq_ofReal (hc.nonneg _)]
      have hm_slice : Measurable (fun u_y : ℝ ↦ ENNReal.ofReal (c (u_y, p.1, p.2))) :=
        (hc.measurable.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
      rw [hslice_eq, lintegral_mul_const _ hm_slice,
        lintegral_Ioo_eq_ofReal_intervalIntegral (fun u_y _ ↦ hc.nonneg _) hp_int,
        ← IsCopulaDensity₃.marginal₂₃_def,
        ← Real.eNorm_eq_ofReal (hc.marginal₂₃_isCopulaDensity₂.nonneg p), ← eNorm_mul]
    rw [lintegral_congr_ae hcongr]; exact hint₂.hasFiniteIntegral
  have hf_int : IntegrableOn f (I ×ˢ I₂) volume := ⟨hf_meas.aestronglyMeasurable, hfin⟩
  refine ⟨hf_int, ?_⟩
  change ∫ u : ℝ × ℝ × ℝ, f u ∂((volume : Measure (ℝ × ℝ × ℝ)).restrict (I ×ˢ I₂)) = _
  rw [hvol, integral_prod_symm f (hvol ▸ hf_int)]
  refine setIntegral_congr_ae (measurableSet_Ioo.prod measurableSet_Ioo) ?_
  filter_upwards [(ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)).mp hae_slice]
    with p hp_int hp_mem
  have := hp_int hp_mem
  rw [show (fun u_y ↦ f (u_y, p.1, p.2)) = fun u_y ↦ c (u_y, p.1, p.2) *
      Real.log (IsCopulaDensity₃.marginal₂₃ c p) from rfl,
    integral_mul_const, setIntegral_Ioo_zero_one_eq_interval, ← IsCopulaDensity₃.marginal₂₃_def]

/-- **Pair-copula variational objective (`eq:I_q_theta`, lines 637–647)**: for a trivariate
copula density `c` factoring on `(0, 1)³` as `c_y₁(u_y, u₁) * c_y₂(u_y, u₂) * c_cond(u)` with
`marginal₁₃ c = c_y₂`, its conditional mutual information splits into the `B₁` expectation minus
the bivariate marginal entropy term `- E_{c(u₁, u₂)}[log c(u₁, u₂)]`. -/
theorem toReal_condIndepMutualInfo_pairFactored_eq {c : ℝ × ℝ × ℝ → ℝ}
    {c_y₁ c_y₂ : ℝ × ℝ → ℝ} {c_cond : ℝ × ℝ × ℝ → ℝ} (hc : IsCopulaDensity₃ c)
    (hfin : let _ := hc.isProbabilityMeasure_withDensity
      condIndepMutualInfo (volume.withDensity fun u ↦ ENNReal.ofReal (c u)) ≠ ∞)
    (hfactor : ∀ u ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
      c u = c_y₁ (u.1, u.2.1) * c_y₂ (u.1, u.2.2) * c_cond u)
    (hmarg₁₃ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
      IsCopulaDensity₃.marginal₁₃ c p = c_y₂ p)
    (hint₁ : IntegrableOn (fun u ↦ c u * Real.log (c_y₁ (u.1, u.2.1) * c_cond u))
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) volume)
    (hint₂ : IntegrableOn
      (fun p ↦ IsCopulaDensity₃.marginal₂₃ c p * Real.log (IsCopulaDensity₃.marginal₂₃ c p))
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) volume) :
    let _ := hc.isProbabilityMeasure_withDensity
    (condIndepMutualInfo (volume.withDensity fun u ↦ ENNReal.ofReal (c u))).toReal =
      (∫ u in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
        c u * Real.log (c_y₁ (u.1, u.2.1) * c_cond u)) -
      (∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
        IsCopulaDensity₃.marginal₂₃ c p * Real.log (IsCopulaDensity₃.marginal₂₃ c p)) := by
  intro _
  obtain ⟨hint_prod, hprod_eq⟩ := integral_prod_marginal₂₃_log hc hint₂
  rw [toReal_condIndepMutualInfo_copulaDensity hc hfin, ← hprod_eq,
    ← integral_sub hint₁ hint_prod]
  have hI₃ : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
    measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)
  refine setIntegral_congr_ae hI₃ ?_
  filter_upwards [(ae_restrict_iff' hI₃).mp (ae_pos_marginal₂₃_of_pos hc)] with u hm23 hu
  by_cases hcu : c u = 0
  · simp [hcu]
  · have hm23_pos : 0 < IsCopulaDensity₃.marginal₂₃ c (u.2.1, u.2.2) := (hm23 hu).resolve_left hcu
    have hm13_eq := hmarg₁₃ (u.1, u.2.2) ⟨hu.1, hu.2.2⟩; have hfac := hfactor u hu
    have hcy2_pos : 0 < c_y₂ (u.1, u.2.2) := by
      rw [← hm13_eq]; refine lt_of_le_of_ne (hc.marginal₁₃_isCopulaDensity₂.nonneg _) fun h0 ↦ ?_
      rw [← hm13_eq, ← h0] at hfac; simp [hfac] at hcu
    have hnum_pos : 0 < c_y₁ (u.1, u.2.1) * c_cond u := by
      refine (mul_pos_iff_of_pos_right hcy2_pos).mp ?_
      rw [show c_y₁ (u.1, u.2.1) * c_cond u * c_y₂ (u.1, u.2.2) = c u by rw [hfac]; ring]
      exact lt_of_le_of_ne (hc.nonneg u) (Ne.symm hcu)
    have hdiv : c u / (IsCopulaDensity₃.marginal₁₃ c (u.1, u.2.2) *
        IsCopulaDensity₃.marginal₂₃ c (u.2.1, u.2.2)) =
        (c_y₁ (u.1, u.2.1) * c_cond u) / IsCopulaDensity₃.marginal₂₃ c (u.2.1, u.2.2) := by
      rw [hfac, hm13_eq]; field_simp [hcy2_pos.ne', hm23_pos.ne']
    rw [hdiv, Real.log_div hnum_pos.ne' hm23_pos.ne', mul_sub]

end CopulaObjective

section VariationalUpperBound

/-- Conditional inference density `r_φ(u_y | u₁, u₂)` on `u_y ∈ (0, 1)` parametrized by
`(u₁, u₂) ∈ (0, 1)²`: measurable in `u_y`, strictly positive on `(0, 1)`, and normalized to `1`
on `[0, 1]` for every conditioning pair `(u₁, u₂) ∈ (0, 1)²`. -/
def IsConditionalInferenceDensity (r : ℝ → ℝ × ℝ → ℝ) : Prop :=
  ∀ u₁ ∈ Ioo (0 : ℝ) 1, ∀ u₂ ∈ Ioo (0 : ℝ) 1, Measurable (fun u_y ↦ r u_y (u₁, u₂)) ∧
    (∀ u_y ∈ Ioo (0 : ℝ) 1, 0 < r u_y (u₁, u₂)) ∧ (∫ u_y in (0 : ℝ)..1, r u_y (u₁, u₂) = 1)

theorem isConditionalInferenceDensity_def (r : ℝ → ℝ × ℝ → ℝ) :
    IsConditionalInferenceDensity r ↔ ∀ u₁ ∈ Ioo (0 : ℝ) 1, ∀ u₂ ∈ Ioo (0 : ℝ) 1,
      Measurable (fun u_y ↦ r u_y (u₁, u₂)) ∧ (∀ u_y ∈ Ioo (0 : ℝ) 1, 0 < r u_y (u₁, u₂)) ∧
        (∫ u_y in (0 : ℝ)..1, r u_y (u₁, u₂) = 1) := Iff.rfl

@[simp, grind =]
theorem isConditionalInferenceDensity_iff {r : ℝ → ℝ × ℝ → ℝ} :
    IsConditionalInferenceDensity r ↔ ∀ u₁ ∈ Ioo (0 : ℝ) 1, ∀ u₂ ∈ Ioo (0 : ℝ) 1,
      Measurable (fun u_y ↦ r u_y (u₁, u₂)) ∧ (∀ u_y ∈ Ioo (0 : ℝ) 1, 0 < r u_y (u₁, u₂)) ∧
        (∫ u_y in (0 : ℝ)..1, r u_y (u₁, u₂) = 1) := Iff.rfl

namespace IsConditionalInferenceDensity

theorem measurable {r : ℝ → ℝ × ℝ → ℝ} (hr : IsConditionalInferenceDensity r) {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ Ioo 0 1) (hu₂ : u₂ ∈ Ioo 0 1) :
    Measurable (fun u_y ↦ r u_y (u₁, u₂)) := (hr u₁ hu₁ u₂ hu₂).1

theorem pos {r : ℝ → ℝ × ℝ → ℝ} (hr : IsConditionalInferenceDensity r) {u₁ u₂ u_y : ℝ}
    (hu₁ : u₁ ∈ Ioo 0 1) (hu₂ : u₂ ∈ Ioo 0 1) (huy : u_y ∈ Ioo 0 1) :
    0 < r u_y (u₁, u₂) := (hr u₁ hu₁ u₂ hu₂).2.1 u_y huy

theorem integral_eq_one {r : ℝ → ℝ × ℝ → ℝ} (hr : IsConditionalInferenceDensity r) {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ Ioo 0 1) (hu₂ : u₂ ∈ Ioo 0 1) :
    ∫ u_y in (0 : ℝ)..1, r u_y (u₁, u₂) = 1 := (hr u₁ hu₁ u₂ hu₂).2.2

end IsConditionalInferenceDensity

/-- Conditional inference probability measure on `ℝ` supported on `(0, 1)` induced by the
conditional inference density `r_φ(· | u₁, u₂)`. -/
noncomputable def inferenceConditionalMeasure (r : ℝ → ℝ × ℝ → ℝ) (u₁ u₂ : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo (0 : ℝ) 1)).withDensity fun u_y ↦ ENNReal.ofReal (r u_y (u₁, u₂))

theorem inferenceConditionalMeasure_def (r : ℝ → ℝ × ℝ → ℝ) (u₁ u₂ : ℝ) :
    inferenceConditionalMeasure r u₁ u₂ =
      (volume.restrict (Ioo (0 : ℝ) 1)).withDensity fun u_y ↦ ENNReal.ofReal (r u_y (u₁, u₂)) :=
  (rfl)

theorem isProbabilityMeasure_inferenceConditionalMeasure {r : ℝ → ℝ × ℝ → ℝ}
    (hr : IsConditionalInferenceDensity r) {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ Ioo 0 1) (hu₂ : u₂ ∈ Ioo 0 1) :
    IsProbabilityMeasure (inferenceConditionalMeasure r u₁ u₂) := by
  refine isProbabilityMeasure_iff.mpr ?_
  rw [inferenceConditionalMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have hint := integrableOn_Ioo_of_intervalIntegral_ne_zero
    (by rw [hr.integral_eq_one hu₁ hu₂]; exact one_ne_zero)
  rw [lintegral_Ioo_eq_ofReal_intervalIntegral (fun _ h ↦ (hr.pos hu₁ hu₂ h).le) hint,
    hr.integral_eq_one hu₁ hu₂, ENNReal.ofReal_one]

/-- Multi-sample IWAE variational lower bound `D_{A, θ, φ}(u₁, u₂)` (`eq:Dk_leq`, lines 698–706)
on `log c_θ(u₁, u₂)`. -/
noncomputable def variationalLowerBound (A : ℕ) (c_θ : ℝ × ℝ × ℝ → ℝ)
    (r_φ : ℝ → ℝ × ℝ → ℝ) (u₁ u₂ : ℝ) : ℝ :=
  iwaeBound (inferenceConditionalMeasure r_φ u₁ u₂)
    (fun u_y ↦ c_θ (u_y, u₁, u₂) / r_φ u_y (u₁, u₂)) A

theorem variationalLowerBound_def (A : ℕ) (c_θ : ℝ × ℝ × ℝ → ℝ) (r_φ : ℝ → ℝ × ℝ → ℝ)
    (u₁ u₂ : ℝ) : variationalLowerBound A c_θ r_φ u₁ u₂ =
      iwaeBound (inferenceConditionalMeasure r_φ u₁ u₂)
        (fun u_y ↦ c_θ (u_y, u₁, u₂) / r_φ u_y (u₁, u₂)) A := (rfl)

theorem variationalLowerBound_one (c_θ : ℝ × ℝ × ℝ → ℝ) (r_φ : ℝ → ℝ × ℝ → ℝ) (u₁ u₂ : ℝ) :
    variationalLowerBound 1 c_θ r_φ u₁ u₂ = elboBound (inferenceConditionalMeasure r_φ u₁ u₂)
      (fun u_y ↦ c_θ (u_y, u₁, u₂) / r_φ u_y (u₁, u₂)) := by
  rw [variationalLowerBound_def, iwaeBound_one]

/-- First variational objective term `B₁[θ]` (`eq:I_q_bound`, lines 726–731). -/
noncomputable def variationalUpperB1 (c_y₁ : ℝ × ℝ → ℝ) (c_cond c_θ : ℝ × ℝ × ℝ → ℝ) : ℝ :=
  ∫ u in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
    c_θ u * Real.log (c_y₁ (u.1, u.2.1) * c_cond u)

theorem variationalUpperB1_def (c_y₁ : ℝ × ℝ → ℝ) (c_cond c_θ : ℝ × ℝ × ℝ → ℝ) :
    variationalUpperB1 c_y₁ c_cond c_θ =
      ∫ u in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
        c_θ u * Real.log (c_y₁ (u.1, u.2.1) * c_cond u) := (rfl)

/-- Second variational objective term `B₂[θ, φ]` (`eq:I_q_bound`, lines 733–736). -/
noncomputable def variationalUpperB2 (A : ℕ) (c_θ : ℝ × ℝ × ℝ → ℝ) (r_φ : ℝ → ℝ × ℝ → ℝ) : ℝ :=
  -∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
    IsCopulaDensity₃.marginal₂₃ c_θ p * variationalLowerBound A c_θ r_φ p.1 p.2

theorem variationalUpperB2_def (A : ℕ) (c_θ : ℝ × ℝ × ℝ → ℝ) (r_φ : ℝ → ℝ × ℝ → ℝ) :
    variationalUpperB2 A c_θ r_φ = -∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
      IsCopulaDensity₃.marginal₂₃ c_θ p * variationalLowerBound A c_θ r_φ p.1 p.2 := (rfl)

private lemma inference_weight_props {c_θ : ℝ × ℝ × ℝ → ℝ} {r_φ : ℝ → ℝ × ℝ → ℝ}
    (hc : IsCopulaDensity₃ c_θ) (hr : IsConditionalInferenceDensity r_φ) {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ Ioo 0 1) (hu₂ : u₂ ∈ Ioo 0 1)
    (hc_pos : ∀ᵐ u_y ∂(volume.restrict (Ioo (0 : ℝ) 1)), 0 < c_θ (u_y, u₁, u₂))
    (hm_pos : 0 < IsCopulaDensity₃.marginal₂₃ c_θ (u₁, u₂)) :
    let μ_r := inferenceConditionalMeasure r_φ u₁ u₂
    let w : ℝ → ℝ := fun u_y ↦ c_θ (u_y, u₁, u₂) / r_φ u_y (u₁, u₂)
    (∀ᵐ u_y ∂μ_r, 0 < w u_y) ∧ Integrable w μ_r ∧
      ∫ u_y, w u_y ∂μ_r = IsCopulaDensity₃.marginal₂₃ c_θ (u₁, u₂) := by
  intro μ_r w
  have hr_m := hr.measurable hu₁ hu₂
  have hw_m : Measurable w := (hc.measurable.comp (by fun_prop)).div hr_m
  have hw_pos : ∀ᵐ u_y ∂μ_r, 0 < w u_y := (inferenceConditionalMeasure_def _ _ _ ▸
    withDensity_absolutelyContinuous _ _).ae_le <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hc_pos] with u_y huy hcy
      exact div_pos hcy (hr.pos hu₁ hu₂ huy)
  have hc_int := integrableOn_Ioo_of_intervalIntegral_ne_zero
    (by simpa only [IsCopulaDensity₃.marginal₂₃_def] using hm_pos.ne')
  have hlin : ∫⁻ u_y, ENNReal.ofReal (w u_y) ∂μ_r =
      ENNReal.ofReal (IsCopulaDensity₃.marginal₂₃ c_θ (u₁, u₂)) := by
    rw [show μ_r = (volume.restrict (Ioo (0 : ℝ) 1)).withDensity
        fun u_y ↦ ENNReal.ofReal (r_φ u_y (u₁, u₂)) from inferenceConditionalMeasure_def _ _ _,
      lintegral_withDensity_eq_lintegral_mul _ hr_m.ennreal_ofReal hw_m.ennreal_ofReal]
    have hcongr : (fun u_y ↦ ENNReal.ofReal (r_φ u_y (u₁, u₂)) * ENNReal.ofReal (w u_y))
        =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun u_y ↦ ENNReal.ofReal (c_θ (u_y, u₁, u₂)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u_y huy
      have hrp := hr.pos hu₁ hu₂ huy; rw [← ENNReal.ofReal_mul hrp.le, mul_div_cancel₀ _ hrp.ne']
    simp_rw [Pi.mul_apply]; rw [lintegral_congr_ae hcongr,
      lintegral_Ioo_eq_ofReal_intervalIntegral (fun u_y _ ↦ hc.nonneg _) hc_int,
      IsCopulaDensity₃.marginal₂₃_def]
  have hw_nn : ∀ᵐ u_y ∂μ_r, 0 ≤ w u_y := hw_pos.mono fun _ h ↦ h.le
  have hw_int : Integrable w μ_r := ⟨hw_m.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_norm, lintegral_congr_ae (show (fun a ↦ ENNReal.ofReal ‖w a‖)
        =ᵐ[μ_r] fun a ↦ ENNReal.ofReal (w a) from hw_nn.mono fun _ h ↦
          congrArg ENNReal.ofReal (Real.norm_of_nonneg h)), hlin]
    exact ENNReal.ofReal_lt_top⟩
  exact ⟨hw_pos, hw_int, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hw_nn) hm_pos.le).mp
    ((ofReal_integral_eq_lintegral_ofReal hw_int hw_nn).trans hlin)⟩

/-- **Single-sample variational lower bound (`eq:lower_bound`, lines 680–688)**:
`variationalLowerBound 1 c_θ r_φ u₁ u₂` equals `log c_θ(u₁, u₂)` minus the Kullback--Leibler
divergence from `inferenceConditionalMeasure r_φ u₁ u₂` to `c_θ(· | u₁, u₂)`. -/
theorem variationalLowerBound_one_eq_log_sub_klDiv {c_θ : ℝ × ℝ × ℝ → ℝ}
    {r_φ : ℝ → ℝ × ℝ → ℝ} (hc : IsCopulaDensity₃ c_θ) (hr : IsConditionalInferenceDensity r_φ)
    {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Ioo 0 1) (hu₂ : u₂ ∈ Ioo 0 1)
    (hc_pos : ∀ᵐ u_y ∂(volume.restrict (Ioo (0 : ℝ) 1)), 0 < c_θ (u_y, u₁, u₂))
    (hm_pos : 0 < IsCopulaDensity₃.marginal₂₃ c_θ (u₁, u₂))
    (hlog_int : Integrable (fun u_y ↦ Real.log (c_θ (u_y, u₁, u₂) / r_φ u_y (u₁, u₂)))
      (inferenceConditionalMeasure r_φ u₁ u₂)) :
    variationalLowerBound 1 c_θ r_φ u₁ u₂ =
      Real.log (IsCopulaDensity₃.marginal₂₃ c_θ (u₁, u₂)) -
        (klDiv (inferenceConditionalMeasure r_φ u₁ u₂)
          ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity fun u_y ↦
            ENNReal.ofReal (c_θ (u_y, u₁, u₂) /
              IsCopulaDensity₃.marginal₂₃ c_θ (u₁, u₂)))).toReal := by
  have _ := isProbabilityMeasure_inferenceConditionalMeasure hr hu₁ hu₂
  obtain ⟨hw_pos, hw_int, hw_eq⟩ := inference_weight_props hc hr hu₁ hu₂ hc_pos hm_pos
  have hkl := elboBound_eq_log_integral_sub_klDiv hw_pos hw_int hlog_int
  rw [← variationalLowerBound_one, hw_eq] at hkl
  have hr_m := (hr.measurable hu₁ hu₂).ennreal_ofReal
  have hw_m : Measurable fun u_y ↦ ENNReal.ofReal
      ((c_θ (u_y, u₁, u₂) / r_φ u_y (u₁, u₂)) / IsCopulaDensity₃.marginal₂₃ c_θ (u₁, u₂)) :=
    (((hc.measurable.comp (by fun_prop)).div (hr.measurable hu₁ hu₂)).div_const _).ennreal_ofReal
  have hwd : (inferenceConditionalMeasure r_φ u₁ u₂).withDensity
      (fun u_y ↦ ENNReal.ofReal ((c_θ (u_y, u₁, u₂) / r_φ u_y (u₁, u₂)) /
        IsCopulaDensity₃.marginal₂₃ c_θ (u₁, u₂))) =
      (volume.restrict (Ioo (0 : ℝ) 1)).withDensity fun u_y ↦ ENNReal.ofReal
        (c_θ (u_y, u₁, u₂) / IsCopulaDensity₃.marginal₂₃ c_θ (u₁, u₂)) := by
    rw [inferenceConditionalMeasure_def, ← withDensity_mul _ hr_m hw_m]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u_y huy
    have hrp := hr.pos hu₁ hu₂ huy; simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul hrp.le, mul_div_assoc', mul_div_cancel₀ _ hrp.ne']
  rwa [hwd] at hkl

/-- **Exact tightness characterization for the single-sample bound (`eq:lower_bound`, line 686)**:
equality holds iff `r_φ(· | u₁, u₂)` agrees a.e. on `(0, 1)` with `c_θ(· | u₁, u₂)`. -/
theorem variationalLowerBound_one_eq_log_iff {c_θ : ℝ × ℝ × ℝ → ℝ} {r_φ : ℝ → ℝ × ℝ → ℝ}
    (hc : IsCopulaDensity₃ c_θ) (hr : IsConditionalInferenceDensity r_φ) {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ Ioo 0 1) (hu₂ : u₂ ∈ Ioo 0 1)
    (hc_pos : ∀ᵐ u_y ∂(volume.restrict (Ioo (0 : ℝ) 1)), 0 < c_θ (u_y, u₁, u₂))
    (hm_pos : 0 < IsCopulaDensity₃.marginal₂₃ c_θ (u₁, u₂))
    (hlog_int : Integrable (fun u_y ↦ Real.log (c_θ (u_y, u₁, u₂) / r_φ u_y (u₁, u₂)))
      (inferenceConditionalMeasure r_φ u₁ u₂)) :
    variationalLowerBound 1 c_θ r_φ u₁ u₂ = Real.log (IsCopulaDensity₃.marginal₂₃ c_θ (u₁, u₂)) ↔
      (fun u_y ↦ r_φ u_y (u₁, u₂)) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun u_y ↦ c_θ (u_y, u₁, u₂) / IsCopulaDensity₃.marginal₂₃ c_θ (u₁, u₂) := by
  have _ := isProbabilityMeasure_inferenceConditionalMeasure hr hu₁ hu₂
  obtain ⟨hw_pos, hw_int, hw_eq⟩ := inference_weight_props hc hr hu₁ hu₂ hc_pos hm_pos
  dsimp only at hw_eq
  rw [variationalLowerBound_one, ← hw_eq, elboBound_eq_log_integral_iff hw_pos hw_int hlog_int,
    hw_eq]
  have hac₁ : inferenceConditionalMeasure r_φ u₁ u₂ ≪ volume.restrict (Ioo (0 : ℝ) 1) :=
    withDensity_absolutelyContinuous _ _
  have hac₂ : volume.restrict (Ioo (0 : ℝ) 1) ≪ inferenceConditionalMeasure r_φ u₁ u₂ := by
    rw [inferenceConditionalMeasure_def]
    exact absolutelyContinuous_withDensity_ofReal (hr.measurable hu₁ hu₂).aemeasurable
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun _ h ↦ hr.pos hu₁ hu₂ h))
  refine ⟨fun hae ↦ ?_, fun hae ↦ ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo, hac₂.ae_le hae] with u_y huy h
    have h' := (div_eq_iff (hr.pos hu₁ hu₂ huy).ne').mp h
    exact ((div_eq_iff hm_pos.ne').mpr (by linarith)).symm
  · filter_upwards [hac₁.ae_le hae, hac₁.ae_le hc_pos] with u_y h hcy
    rw [h]; field_simp [hm_pos.ne', hcy.ne']

/-- **Multi-sample IWAE lower bound (`eq:Dk_leq`, lines 698–706)**: for every `0 < A`,
`variationalLowerBound A c_θ r_φ u₁ u₂ ≤ Real.log (marginal₂₃ c_θ (u₁, u₂))`. -/
theorem variationalLowerBound_le_log {A : ℕ} (hA : 0 < A) {c_θ : ℝ × ℝ × ℝ → ℝ}
    {r_φ : ℝ → ℝ × ℝ → ℝ} (hc : IsCopulaDensity₃ c_θ) (hr : IsConditionalInferenceDensity r_φ)
    {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Ioo 0 1) (hu₂ : u₂ ∈ Ioo 0 1)
    (hc_pos : ∀ᵐ u_y ∂(volume.restrict (Ioo (0 : ℝ) 1)), 0 < c_θ (u_y, u₁, u₂))
    (hm_pos : 0 < IsCopulaDensity₃.marginal₂₃ c_θ (u₁, u₂))
    (hlog_int : Integrable (fun u_y ↦ Real.log (c_θ (u_y, u₁, u₂) / r_φ u_y (u₁, u₂)))
      (inferenceConditionalMeasure r_φ u₁ u₂)) :
    variationalLowerBound A c_θ r_φ u₁ u₂ ≤
      Real.log (IsCopulaDensity₃.marginal₂₃ c_θ (u₁, u₂)) := by
  have _ := isProbabilityMeasure_inferenceConditionalMeasure hr hu₁ hu₂
  obtain ⟨hw_pos, hw_int, hw_eq⟩ := inference_weight_props hc hr hu₁ hu₂ hc_pos hm_pos
  rw [variationalLowerBound_def, ← hw_eq]
  exact iwaeBound_le_log_integral hA hw_pos hw_int hlog_int

/-- **One-step tightening (`line 711`)**: `variationalLowerBound A ≤ variationalLowerBound (A+1)`
for all `0 < A`. -/
theorem variationalLowerBound_le_succ {A : ℕ} (hA : 0 < A) {c_θ : ℝ × ℝ × ℝ → ℝ}
    {r_φ : ℝ → ℝ × ℝ → ℝ} (hc : IsCopulaDensity₃ c_θ) (hr : IsConditionalInferenceDensity r_φ)
    {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Ioo 0 1) (hu₂ : u₂ ∈ Ioo 0 1)
    (hc_pos : ∀ᵐ u_y ∂(volume.restrict (Ioo (0 : ℝ) 1)), 0 < c_θ (u_y, u₁, u₂))
    (hm_pos : 0 < IsCopulaDensity₃.marginal₂₃ c_θ (u₁, u₂))
    (hlog_int : Integrable (fun u_y ↦ Real.log (c_θ (u_y, u₁, u₂) / r_φ u_y (u₁, u₂)))
      (inferenceConditionalMeasure r_φ u₁ u₂)) :
    variationalLowerBound A c_θ r_φ u₁ u₂ ≤ variationalLowerBound (A + 1) c_θ r_φ u₁ u₂ := by
  have _ := isProbabilityMeasure_inferenceConditionalMeasure hr hu₁ hu₂
  obtain ⟨hw_pos, hw_int, _⟩ := inference_weight_props hc hr hu₁ hu₂ hc_pos hm_pos
  exact iwaeBound_le_succ hA hw_pos hw_int hlog_int

/-- **Monotonicity in sample count (`line 711`)**:
`variationalLowerBound A ≤ variationalLowerBound B` for all `1 ≤ A ≤ B`. -/
theorem variationalLowerBound_mono {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) {c_θ : ℝ × ℝ × ℝ → ℝ}
    {r_φ : ℝ → ℝ × ℝ → ℝ} (hc : IsCopulaDensity₃ c_θ) (hr : IsConditionalInferenceDensity r_φ)
    {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Ioo 0 1) (hu₂ : u₂ ∈ Ioo 0 1)
    (hc_pos : ∀ᵐ u_y ∂(volume.restrict (Ioo (0 : ℝ) 1)), 0 < c_θ (u_y, u₁, u₂))
    (hm_pos : 0 < IsCopulaDensity₃.marginal₂₃ c_θ (u₁, u₂))
    (hlog_int : Integrable (fun u_y ↦ Real.log (c_θ (u_y, u₁, u₂) / r_φ u_y (u₁, u₂)))
      (inferenceConditionalMeasure r_φ u₁ u₂)) :
    variationalLowerBound A c_θ r_φ u₁ u₂ ≤ variationalLowerBound B c_θ r_φ u₁ u₂ := by
  have _ := isProbabilityMeasure_inferenceConditionalMeasure hr hu₁ hu₂
  obtain ⟨hw_pos, hw_int, _⟩ := inference_weight_props hc hr hu₁ hu₂ hc_pos hm_pos
  exact iwaeBound_mono hA hAB hw_pos hw_int hlog_int

/-- **Asymptotic tightness (`line 713`)**: as `A → ∞`, `variationalLowerBound A c_θ r_φ u₁ u₂`
converges to `Real.log (marginal₂₃ c_θ (u₁, u₂))`. -/
theorem tendsto_variationalLowerBound_atTop {c_θ : ℝ × ℝ × ℝ → ℝ} {r_φ : ℝ → ℝ × ℝ → ℝ}
    (hc : IsCopulaDensity₃ c_θ) (hr : IsConditionalInferenceDensity r_φ) {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ Ioo 0 1) (hu₂ : u₂ ∈ Ioo 0 1)
    (hc_pos : ∀ᵐ u_y ∂(volume.restrict (Ioo (0 : ℝ) 1)), 0 < c_θ (u_y, u₁, u₂))
    (hm_pos : 0 < IsCopulaDensity₃.marginal₂₃ c_θ (u₁, u₂))
    (hlog_int : Integrable (fun u_y ↦ Real.log (c_θ (u_y, u₁, u₂) / r_φ u_y (u₁, u₂)))
      (inferenceConditionalMeasure r_φ u₁ u₂)) :
    Tendsto (fun A ↦ variationalLowerBound A c_θ r_φ u₁ u₂) atTop
      (𝓝 (Real.log (IsCopulaDensity₃.marginal₂₃ c_θ (u₁, u₂)))) := by
  have _ := isProbabilityMeasure_inferenceConditionalMeasure hr hu₁ hu₂
  obtain ⟨hw_pos, hw_int, hw_eq⟩ := inference_weight_props hc hr hu₁ hu₂ hc_pos hm_pos
  rw [← hw_eq]; exact tendsto_iwaeBound_atTop hw_pos hw_int hlog_int

/-- **Global variational upper bound (`eq:I_q_bound`, line 720)**: for any `0 < A`, the
conditional mutual information of a pair-factored copula density `c_θ` is bounded above by
`variationalUpperB1 c_y₁ c_cond c_θ + variationalUpperB2 A c_θ r_φ`. -/
theorem toReal_condIndepMutualInfo_le_variationalUpper {A : ℕ} (hA : 0 < A)
    {c_θ : ℝ × ℝ × ℝ → ℝ} {c_y₁ c_y₂ : ℝ × ℝ → ℝ} {c_cond : ℝ × ℝ × ℝ → ℝ}
    {r_φ : ℝ → ℝ × ℝ → ℝ} (hc : IsCopulaDensity₃ c_θ) (hr : IsConditionalInferenceDensity r_φ)
    (hfin : let _ := hc.isProbabilityMeasure_withDensity
      condIndepMutualInfo (volume.withDensity fun u ↦ ENNReal.ofReal (c_θ u)) ≠ ∞)
    (hfactor : ∀ u ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
      c_θ u = c_y₁ (u.1, u.2.1) * c_y₂ (u.1, u.2.2) * c_cond u)
    (hmarg₁₃ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
      IsCopulaDensity₃.marginal₁₃ c_θ p = c_y₂ p)
    (hint₁ : IntegrableOn (fun u ↦ c_θ u * Real.log (c_y₁ (u.1, u.2.1) * c_cond u))
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) volume)
    (hint₂ : IntegrableOn
      (fun p ↦ IsCopulaDensity₃.marginal₂₃ c_θ p * Real.log (IsCopulaDensity₃.marginal₂₃ c_θ p))
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) volume)
    (hint_B2 : IntegrableOn
      (fun p ↦ IsCopulaDensity₃.marginal₂₃ c_θ p * variationalLowerBound A c_θ r_φ p.1 p.2)
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) volume)
    (hae : ∀ᵐ p ∂((volume : Measure (ℝ × ℝ)).restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)),
      0 < IsCopulaDensity₃.marginal₂₃ c_θ p →
      (∀ᵐ u_y ∂(volume.restrict (Ioo (0 : ℝ) 1)), 0 < c_θ (u_y, p.1, p.2)) ∧
      Integrable (fun u_y ↦ Real.log (c_θ (u_y, p.1, p.2) / r_φ u_y p))
        (inferenceConditionalMeasure r_φ p.1 p.2)) :
    let _ := hc.isProbabilityMeasure_withDensity
    (condIndepMutualInfo (volume.withDensity fun u ↦ ENNReal.ofReal (c_θ u))).toReal ≤
      variationalUpperB1 c_y₁ c_cond c_θ + variationalUpperB2 A c_θ r_φ := by
  intro _
  rw [toReal_condIndepMutualInfo_pairFactored_eq hc hfin hfactor hmarg₁₃ hint₁ hint₂,
    variationalUpperB1_def, variationalUpperB2_def, sub_eq_add_neg]
  refine add_le_add_right (neg_le_neg (integral_mono_ae hint_B2 hint₂ ?_)) _
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo), hae] with p hp hcond
  have hm_nn := hc.marginal₂₃_isCopulaDensity₂.nonneg p
  rcases eq_or_lt_of_le hm_nn with hm0 | hm_pos
  · simp [← hm0]
  · obtain ⟨hc_pos, hlog_int⟩ := hcond hm_pos
    exact mul_le_mul_of_nonneg_left
      (variationalLowerBound_le_log hA hc hr hp.1 hp.2 hc_pos hm_pos hlog_int) hm_nn

/-- **BROJA unique information variational upper bound (`eq:I_q_bound`, line 720)**:
`brojaUniqueInfoOneDensity c_θ ≤ ENNReal.ofReal (B₁ + B₂)`. -/
theorem brojaUniqueInfoOneDensity_le_variationalUpper {A : ℕ} (hA : 0 < A)
    {c_θ : ℝ × ℝ × ℝ → ℝ} {c_y₁ c_y₂ : ℝ × ℝ → ℝ} {c_cond : ℝ × ℝ × ℝ → ℝ}
    {r_φ : ℝ → ℝ × ℝ → ℝ} (hc : IsCopulaDensity₃ c_θ) (hr : IsConditionalInferenceDensity r_φ)
    (hfin : let _ := hc.isProbabilityMeasure_withDensity
      condIndepMutualInfo (volume.withDensity fun u ↦ ENNReal.ofReal (c_θ u)) ≠ ∞)
    (hfactor : ∀ u ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
      c_θ u = c_y₁ (u.1, u.2.1) * c_y₂ (u.1, u.2.2) * c_cond u)
    (hmarg₁₃ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
      IsCopulaDensity₃.marginal₁₃ c_θ p = c_y₂ p)
    (hint₁ : IntegrableOn (fun u ↦ c_θ u * Real.log (c_y₁ (u.1, u.2.1) * c_cond u))
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) volume)
    (hint₂ : IntegrableOn
      (fun p ↦ IsCopulaDensity₃.marginal₂₃ c_θ p * Real.log (IsCopulaDensity₃.marginal₂₃ c_θ p))
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) volume)
    (hint_B2 : IntegrableOn
      (fun p ↦ IsCopulaDensity₃.marginal₂₃ c_θ p * variationalLowerBound A c_θ r_φ p.1 p.2)
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) volume)
    (hae : ∀ᵐ p ∂((volume : Measure (ℝ × ℝ)).restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)),
      0 < IsCopulaDensity₃.marginal₂₃ c_θ p →
      (∀ᵐ u_y ∂(volume.restrict (Ioo (0 : ℝ) 1)), 0 < c_θ (u_y, p.1, p.2)) ∧
      Integrable (fun u_y ↦ Real.log (c_θ (u_y, p.1, p.2) / r_φ u_y p))
        (inferenceConditionalMeasure r_φ p.1 p.2)) :
    brojaUniqueInfoOneDensity c_θ ≤
      ENNReal.ofReal (variationalUpperB1 c_y₁ c_cond c_θ + variationalUpperB2 A c_θ r_φ) := by
  have _ := hc.isProbabilityMeasure_withDensity
  exact (brojaUniqueInfoOneDensity_le_self hc.isJointDensity₃).trans
    ((ENNReal.ofReal_toReal hfin).symm.trans_le (ENNReal.ofReal_le_ofReal
      (toReal_condIndepMutualInfo_le_variationalUpper hA hc hr hfin hfactor hmarg₁₃ hint₁ hint₂
        hint_B2 hae)))

end VariationalUpperBound

section AppendixADREGs

private lemma intervalIntegral_congr_Ioo {f g : ℝ → ℝ} (h : ∀ u ∈ Ioo (0 : ℝ) 1, f u = g u) :
    ∫ u in (0 : ℝ)..1, f u = ∫ u in (0 : ℝ)..1, g u := by
  refine intervalIntegral.integral_congr_ae ?_
  have hs : ({(1 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]; exact measure_singleton 1
  filter_upwards [hs] with u hu hIoc
  rw [uIoc_of_le zero_le_one] at hIoc
  exact h u ⟨hIoc.1, lt_of_le_of_ne hIoc.2 (by simpa using hu)⟩

/-- **Pathwise reparametrization derivative**: differentiating `φ ↦ R φ (u_map φ) = ε` yields
`du = -dR_dφ / r_val`. -/
theorem deriv_reparam_of_hasFDerivAt {R : ℝ → ℝ → ℝ} {u_map : ℝ → ℝ} {φ₀ dR_dφ r_val du ε : ℝ}
    {L : ℝ × ℝ →L[ℝ] ℝ} (hR : HasFDerivAt (Function.uncurry R) L (φ₀, u_map φ₀))
    (hL₁ : L (1, 0) = dR_dφ) (hL₂ : L (0, 1) = r_val) (hu : HasDerivAt u_map du φ₀)
    (hconst : ∀ φ, R φ (u_map φ) = ε) (hr_ne : r_val ≠ 0) : du = -dR_dφ / r_val := by
  have hcomp := (hR.comp φ₀ ((hasDerivAt_id φ₀).hasFDerivAt.prodMk hu.hasFDerivAt)).hasDerivAt
  have hzero : HasDerivAt (Function.uncurry R ∘ fun φ ↦ (φ, u_map φ)) 0 φ₀ := by
    rw [show (Function.uncurry R ∘ fun φ ↦ (φ, u_map φ)) = fun _ ↦ ε from funext hconst]
    exact hasDerivAt_const φ₀ ε
  have heq : L (1, du) = 0 := by
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply] using hcomp.unique hzero
  have hsplit : L (1, du) = dR_dφ + r_val * du := by
    rw [show ((1 : ℝ), du) = ((1 : ℝ), (0 : ℝ)) + du • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
      map_add, map_smul, hL₁, hL₂, smul_eq_mul, mul_comm du r_val]
  rw [hsplit] at heq; exact eq_div_of_mul_eq hr_ne (by linarith)

/-- **Pathwise integration-by-parts identity**: when `g = ∂_φ R` satisfies `g'(u) = dr u`,
`g 0 = g 1 = 0`, and `r_val u * du u = -g u` on `(0, 1)`, the score integral equals the
pathwise derivative integral `∫_0^1 dr(u) h(u) du = ∫_0^1 r(u) h'(u) (∂_φ u) du`. -/
theorem integral_deriv_density_mul_eq {g h dr dh r_val du : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc 0 1)) (hh_cont : ContinuousOn h (Icc 0 1))
    (hg_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt g (dr u) u)
    (hh_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt h (dh u) u) (hg0 : g 0 = 0) (hg1 : g 1 = 0)
    (hdr_int : IntervalIntegrable dr volume 0 1) (hdh_int : IntervalIntegrable dh volume 0 1)
    (h_reparam : ∀ u ∈ Ioo (0 : ℝ) 1, r_val u * du u = -g u) :
    ∫ u in (0 : ℝ)..1, dr u * h u = ∫ u in (0 : ℝ)..1, r_val u * dh u * du u := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hg_cont)
    (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hh_cont)
    (by simpa [min_eq_left zero_le_one, max_eq_right zero_le_one] using hg_deriv)
    (by simpa [min_eq_left zero_le_one, max_eq_right zero_le_one] using hh_deriv) hdr_int hdh_int
  rw [hg0, hg1, zero_mul, zero_mul, sub_self, zero_sub] at hibp
  have hcongr : ∫ u in (0 : ℝ)..1, r_val u * dh u * du u = -∫ u in (0 : ℝ)..1, g u * dh u := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral_congr_Ioo fun u hu ↦ by rw [mul_right_comm, h_reparam u hu, neg_mul]
  rw [hcongr]; linarith [hibp]

private lemma intervalIntegrable_mul_of_continuousOn_bound {f ψ : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hψ_cont : ContinuousOn ψ (Icc 0 1))
    (hψ_bd : ∀ u ∈ Ioo (0 : ℝ) 1, |ψ u| ≤ 1) :
    IntervalIntegrable (fun u ↦ f u * ψ u) volume 0 1 := by
  refine hf.mono_fun ?_ ?_
  · rw [uIoc_of_le zero_le_one]
    exact hf.1.aestronglyMeasurable.mul
      ((hψ_cont.aestronglyMeasurable (μ := volume) measurableSet_Icc).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
  · rw [uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    calc ‖f u * ψ u‖ = ‖f u‖ * |ψ u| := by rw [norm_mul, Real.norm_eq_abs (ψ u)]
      _ ≤ ‖f u‖ * 1 := mul_le_mul_of_nonneg_left (hψ_bd u hu) (norm_nonneg _)
      _ = ‖f u‖ := mul_one _

private lemma dregs_single_coord_identity_aux {r dr w dw g du : ℝ → ℝ} {S_rest : ℝ}
    (hr_pos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < r u) (hw_pos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < w u)
    (hS_nn : 0 ≤ S_rest) (hg_cont : ContinuousOn g (Icc 0 1))
    (hw_cont : ContinuousOn w (Icc 0 1))
    (hg_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt g (dr u) u)
    (hw_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt w (dw u) u)
    (hg0 : g 0 = 0) (hg1 : g 1 = 0) (hw0 : 0 < w 0 + S_rest) (hw1 : 0 < w 1 + S_rest)
    (h_reparam : ∀ u ∈ Ioo (0 : ℝ) 1, r u * du u = -g u)
    (hdr_int : IntervalIntegrable dr volume 0 1)
    (hdlogw_int : IntervalIntegrable (fun u ↦ dw u / w u) volume 0 1)
    (hrdu_int : IntervalIntegrable (fun u ↦ r u * (dw u / w u) * du u) volume 0 1) :
    ∫ u in (0 : ℝ)..1, r u * ((w u / (w u + S_rest)) * (dr u / r u) -
        (w u / (w u + S_rest)) * (dw u / w u) * du u) =
      -∫ u in (0 : ℝ)..1, r u * (w u / (w u + S_rest)) ^ 2 * (dw u / w u) * du u := by
  let h : ℝ → ℝ := fun u ↦ w u / (w u + S_rest)
  let dh : ℝ → ℝ := fun u ↦ (w u / (w u + S_rest) - (w u / (w u + S_rest)) ^ 2) * (dw u / w u)
  have hS_pos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < w u + S_rest := fun u hu ↦
    add_pos_of_pos_of_nonneg (hw_pos u hu) hS_nn
  have hh_cont : ContinuousOn h (Icc 0 1) := hw_cont.div (hw_cont.add continuousOn_const)
    fun u hu ↦ by
      rcases eq_or_lt_of_le hu.1 with rfl | h0
      · exact hw0.ne'
      · rcases eq_or_lt_of_le hu.2 with rfl | h1
        · exact hw1.ne'
        · exact (hS_pos u ⟨h0, h1⟩).ne'
  have hh_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt h (dh u) u := fun u hu ↦ by
    have hd := (hw_deriv u hu).div ((hw_deriv u hu).add (hasDerivAt_const u S_rest))
      (hS_pos u hu).ne'
    convert hd using 1
    simp only [dh, Pi.add_apply]; field_simp [(hw_pos u hu).ne', (hS_pos u hu).ne']; ring
  have hh_bd : ∀ u ∈ Ioo (0 : ℝ) 1, |h u| ≤ 1 := fun u hu ↦ abs_le.mpr
    ⟨by linarith [div_nonneg (hw_pos u hu).le (hS_pos u hu).le],
      div_le_one_of_le₀ (le_add_of_nonneg_right hS_nn) (hS_pos u hu).le⟩
  have hdiff_bd : ∀ u ∈ Ioo (0 : ℝ) 1, |h u - h u ^ 2| ≤ 1 := fun u hu ↦ by
    have h0 : 0 ≤ h u := div_nonneg (hw_pos u hu).le (hS_pos u hu).le
    have h1 : h u ≤ 1 := div_le_one_of_le₀ (le_add_of_nonneg_right hS_nn) (hS_pos u hu).le
    rw [abs_of_nonneg (sub_nonneg.mpr (by nlinarith))]; nlinarith
  have hdh_int : IntervalIntegrable dh volume 0 1 := by
    rw [show dh = fun u ↦ (dw u / w u) * (h u - h u ^ 2) from funext fun u ↦ by
      dsimp only [dh, h]; ring]
    exact intervalIntegrable_mul_of_continuousOn_bound hdlogw_int (hh_cont.sub (hh_cont.pow 2))
      hdiff_bd
  have hibp := integral_deriv_density_mul_eq hg_cont hh_cont hg_deriv hh_deriv hg0 hg1
    hdr_int hdh_int h_reparam
  have h1_int := intervalIntegrable_mul_of_continuousOn_bound hdr_int hh_cont hh_bd
  have h2_int : IntervalIntegrable (fun u ↦ r u * h u * (dw u / w u) * du u) volume 0 1 := by
    convert intervalIntegrable_mul_of_continuousOn_bound hrdu_int hh_cont hh_bd using 2 with u
    ring
  have h3_int : IntervalIntegrable (fun u ↦ r u * dh u * du u) volume 0 1 := by
    rw [show (fun u ↦ r u * dh u * du u) = fun u ↦ (r u * (dw u / w u) * du u) * (h u - h u ^ 2)
      from funext fun u ↦ by dsimp only [dh, h]; ring]
    exact intervalIntegrable_mul_of_continuousOn_bound hrdu_int (hh_cont.sub (hh_cont.pow 2))
      hdiff_bd
  have hL := intervalIntegral_congr_Ioo (f := fun u ↦ r u * ((w u / (w u + S_rest)) * (dr u / r u)
      - (w u / (w u + S_rest)) * (dw u / w u) * du u))
    (g := fun u ↦ dr u * h u - r u * h u * (dw u / w u) * du u) fun u hu ↦ by
      dsimp only [h]; field_simp [(hr_pos u hu).ne']
  rw [hL, intervalIntegral.integral_sub h1_int h2_int, hibp, ← intervalIntegral.integral_neg,
    ← intervalIntegral.integral_sub h3_int h2_int]
  exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun u _ ↦ by
    dsimp only [dh, h]; ring)

/-- **Single-coordinate DREGs expectation identity**: integrating the single-sample score minus
pathwise derivative over `(volume.restrict (0, 1)).withDensity (ofReal ∘ r)` cancels the score
term against `∂_u log w`, leaving the DREGs squared-weight estimator. -/
theorem dregs_single_coord_identity {r dr w dw g du : ℝ → ℝ} {S_rest : ℝ}
    (hr_m : Measurable r) (hr_pos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < r u)
    (hw_pos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < w u) (hS_nn : 0 ≤ S_rest)
    (hg_cont : ContinuousOn g (Icc 0 1)) (hw_cont : ContinuousOn w (Icc 0 1))
    (hg_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt g (dr u) u)
    (hw_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt w (dw u) u)
    (hg0 : g 0 = 0) (hg1 : g 1 = 0) (hw0 : 0 < w 0 + S_rest) (hw1 : 0 < w 1 + S_rest)
    (h_reparam : ∀ u ∈ Ioo (0 : ℝ) 1, r u * du u = -g u)
    (hdr_int : IntervalIntegrable dr volume 0 1)
    (hdlogw_int : IntervalIntegrable (fun u ↦ dw u / w u) volume 0 1)
    (hrdu_int : IntervalIntegrable (fun u ↦ r u * (dw u / w u) * du u) volume 0 1) :
    let μ_r := (volume.restrict (Ioo (0 : ℝ) 1)).withDensity fun u ↦ ENNReal.ofReal (r u)
    ∫ u, ((w u / (w u + S_rest)) * (dr u / r u) -
        (w u / (w u + S_rest)) * (dw u / w u) * du u) ∂μ_r =
      -∫ u, (w u / (w u + S_rest)) ^ 2 * (dw u / w u) * du u ∂μ_r := by
  intro μ_r
  have hr_lt : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)), ENNReal.ofReal (r u) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hr_m.ennreal_ofReal hr_lt,
    integral_withDensity_eq_integral_toReal_smul hr_m.ennreal_ofReal hr_lt]
  have hcongr : ∀ (φ : ℝ → ℝ),
      ∫ u in Ioo (0 : ℝ) 1, (ENNReal.ofReal (r u)).toReal • φ u =
        ∫ u in (0 : ℝ)..1, r u * φ u := fun φ ↦ by
    rw [← setIntegral_Ioo_zero_one_eq_interval]
    refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun u hu ↦ ?_)
    rw [ENNReal.toReal_ofReal (hr_pos u hu).le, smul_eq_mul]
  rw [hcongr, hcongr]
  simpa only [mul_assoc] using dregs_single_coord_identity_aux hr_pos hw_pos hS_nn hg_cont
    hw_cont hg_deriv hw_deriv hg0 hg1 hw0 hw1 h_reparam hdr_int hdlogw_int hrdu_int

/-- **Pointwise derivative of `-log (iwaeSampleAvg w)` (`lines 1168–1190`)**: differentiating
the `A`-sample IWAE objective `-log ((1/A) ∑_a c(u_a(φ)) / r(φ, u_a(φ)))` w.r.t. `φ` splits into
the score term minus the pathwise `∂_u log w` derivative term. -/
theorem deriv_neg_log_iwaeSampleAvg_eq {A : ℕ} (hA : 0 < A) {c : ℝ → ℝ} {r u_map : ℝ → ℝ → ℝ}
    {ε : Fin A → ℝ} {φ₀ : ℝ} {du dc dr_dφ dr_du : Fin A → ℝ} {Lr : Fin A → (ℝ × ℝ →L[ℝ] ℝ)}
    (hu : ∀ a, HasDerivAt (fun φ ↦ u_map φ (ε a)) (du a) φ₀)
    (hc : ∀ a, HasDerivAt c (dc a) (u_map φ₀ (ε a)))
    (hr : ∀ a, HasFDerivAt (Function.uncurry r) (Lr a) (φ₀, u_map φ₀ (ε a)))
    (hL₁ : ∀ a, Lr a (1, 0) = dr_dφ a) (hL₂ : ∀ a, Lr a (0, 1) = dr_du a)
    (hc_pos : ∀ a, 0 < c (u_map φ₀ (ε a))) (hr_pos : ∀ a, 0 < r φ₀ (u_map φ₀ (ε a))) :
    let w : Fin A → ℝ := fun a ↦ c (u_map φ₀ (ε a)) / r φ₀ (u_map φ₀ (ε a))
    let S : ℝ := ∑ a : Fin A, w a
    HasDerivAt
      (fun φ ↦ -Real.log (iwaeSampleAvg (fun a ↦ c (u_map φ (ε a)) / r φ (u_map φ (ε a))) id))
      (∑ a : Fin A, ((w a / S) * (dr_dφ a / r φ₀ (u_map φ₀ (ε a))) -
        (w a / S) * (dc a / c (u_map φ₀ (ε a)) - dr_du a / r φ₀ (u_map φ₀ (ε a))) * du a))
      φ₀ := by
  intro w S
  have hw_pos : ∀ a, 0 < w a := fun a ↦ div_pos (hc_pos a) (hr_pos a)
  have hS_pos : 0 < S := Finset.sum_pos (fun a _ ↦ hw_pos a) ⟨⟨0, hA⟩, Finset.mem_univ _⟩
  let dw : Fin A → ℝ := fun a ↦
    ((dc a * du a) * r φ₀ (u_map φ₀ (ε a)) -
      c (u_map φ₀ (ε a)) * (dr_dφ a + dr_du a * du a)) / (r φ₀ (u_map φ₀ (ε a))) ^ 2
  have hdw : ∀ a, HasDerivAt (fun φ ↦ c (u_map φ (ε a)) / r φ (u_map φ (ε a))) (dw a) φ₀ :=
    fun a ↦ by
      have hc' := (hc a).comp φ₀ (hu a)
      have hr' : HasDerivAt (fun φ ↦ r φ (u_map φ (ε a))) (dr_dφ a + dr_du a * du a) φ₀ := by
        have hcomp : HasDerivAt (fun φ ↦ r φ (u_map φ (ε a))) (Lr a (1, du a)) φ₀ := by
          change HasDerivAt (Function.uncurry r ∘ fun φ : ℝ ↦ (id φ, u_map φ (ε a)))
            (Lr a (1, du a)) φ₀
          convert ((hr a).comp φ₀
            ((hasDerivAt_id φ₀).hasFDerivAt.prodMk (hu a).hasFDerivAt)).hasDerivAt using 1
          simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
            ContinuousLinearMap.toSpanSingleton_apply]
        convert hcomp using 1
        rw [show ((1 : ℝ), du a) = ((1 : ℝ), (0 : ℝ)) + du a • ((0 : ℝ), (1 : ℝ)) from by
            ext <;> simp,
          map_add, map_smul, hL₁ a, hL₂ a, smul_eq_mul, mul_comm (du a)]
      exact hc'.div hr' (hr_pos a).ne'
  have havg : HasDerivAt
      (fun φ ↦ (∑ a : Fin A, c (u_map φ (ε a)) / r φ (u_map φ (ε a))) / (A : ℝ))
      ((∑ a : Fin A, dw a) / (A : ℝ)) φ₀ := (HasDerivAt.fun_sum fun a _ ↦ hdw a).div_const _
  simp_rw [iwaeSampleAvg_apply, id_eq]
  have havg_pos : 0 < (∑ a : Fin A, c (u_map φ₀ (ε a)) / r φ₀ (u_map φ₀ (ε a))) / (A : ℝ) :=
    div_pos hS_pos (Nat.cast_pos.mpr hA)
  convert (havg.log havg_pos.ne').neg using 1
  change _ = -((∑ a : Fin A, dw a) / (A : ℝ) / (S / (A : ℝ)))
  rw [div_div_div_cancel_right₀ (Nat.cast_pos.mpr hA).ne', ← neg_div, ← Finset.sum_neg_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  dsimp only [dw, w]; field_simp [(hc_pos a).ne', (hr_pos a).ne', hS_pos.ne']; ring

private lemma integrable_div_withDensity {r f : ℝ → ℝ} (hr_m : Measurable r)
    (hr_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < r x) (hf_int : IntervalIntegrable f volume 0 1) :
    Integrable (fun x ↦ f x / r x)
      ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity fun u ↦ ENNReal.ofReal (r u)) := by
  let μ_r := (volume.restrict (Ioo (0 : ℝ) 1)).withDensity fun u ↦ ENNReal.ofReal (r u)
  have hf_ae : AEStronglyMeasurable f μ_r := (hf_int.1.aestronglyMeasurable.mono_measure <| by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]).mono_ac (withDensity_absolutelyContinuous _ _)
  refine ⟨(hf_ae.aemeasurable.div hr_m.aemeasurable).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_withDensity_eq_lintegral_mul_non_measurable _
    hr_m.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (fun x ↦ ENNReal.ofReal (r x) * ‖f x / r x‖ₑ) =ᵐ[volume.restrict (Ioo 0 1)]
      fun x ↦ ‖f x‖ₑ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [← Real.eNorm_eq_ofReal (hr_pos x hx).le, ← eNorm_mul, mul_div_cancel₀ _ (hr_pos x hx).ne']
  simp_rw [Pi.mul_apply]; rw [lintegral_congr_ae hcongr]
  exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hf_int).congr_set_ae
    Ioo_ae_eq_Ioc).hasFiniteIntegral

/-- **Full `A`-sample DREGs gradient identity (Tucker et al. 2018; `lines 1187–1195`)**:
taking expectation over `A` i.i.d. samples `u ~ r^{\otimes A}` cancels the score term across all
`A` coordinates, leaving the DREGs estimator `-\mathbb{E}[\sum_a (w_a/S)^2 ∂_u log w_a ∂_φ u_a]`.
-/
theorem dregs_gradient_identity {A : ℕ} (hA : 0 < A) {r dr w dw g du : ℝ → ℝ}
    (hr_m : Measurable r) (hr_pos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < r u)
    (hr_int1 : ∫ u in (0 : ℝ)..1, r u = 1) (hw_pos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < w u)
    (hg_cont : ContinuousOn g (Icc 0 1)) (hw_cont : ContinuousOn w (Icc 0 1))
    (hg_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt g (dr u) u)
    (hw_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt w (dw u) u)
    (hg0 : g 0 = 0) (hg1 : g 1 = 0) (hw0 : 0 < w 0) (hw1 : 0 < w 1)
    (h_reparam : ∀ u ∈ Ioo (0 : ℝ) 1, r u * du u = -g u)
    (hdr_int : IntervalIntegrable dr volume 0 1)
    (hdlogw_int : IntervalIntegrable (fun u ↦ dw u / w u) volume 0 1)
    (hrdu_int : IntervalIntegrable (fun u ↦ r u * (dw u / w u) * du u) volume 0 1) :
    let μ_r := (volume.restrict (Ioo (0 : ℝ) 1)).withDensity fun u ↦ ENNReal.ofReal (r u)
    let μ_pi := Measure.pi fun _ : Fin A ↦ μ_r
    (∫ u : Fin A → ℝ, ∑ a : Fin A,
        ((w (u a) / ∑ s, w (u s)) * (dr (u a) / r (u a)) -
          (w (u a) / ∑ s, w (u s)) * (dw (u a) / w (u a)) * du (u a)) ∂μ_pi) =
      -∫ u : Fin A → ℝ, ∑ a : Fin A,
        (w (u a) / ∑ s, w (u s)) ^ 2 * (dw (u a) / w (u a)) * du (u a) ∂μ_pi := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hA.ne'
  intro μ_r μ_pi
  have _ : IsProbabilityMeasure μ_r := isProbabilityMeasure_iff.mpr <| by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hint := integrableOn_Ioo_of_intervalIntegral_ne_zero (by rw [hr_int1]; exact one_ne_zero)
    rw [lintegral_Ioo_eq_ofReal_intervalIntegral (fun _ h ↦ (hr_pos _ h).le) hint, hr_int1,
      ENNReal.ofReal_one]
  have hac_r : μ_r ≪ volume.restrict (Ioo (0 : ℝ) 1) := withDensity_absolutelyContinuous _ _
  have hae_r : ∀ᵐ x ∂μ_r, x ∈ Ioo (0 : ℝ) 1 := hac_r.ae_le (ae_restrict_mem measurableSet_Ioo)
  have hae_pi : ∀ᵐ u ∂μ_pi, ∀ a : Fin (n + 1), u a ∈ Ioo (0 : ℝ) 1 := ae_all_iff.mpr fun a ↦
    (measurePreserving_eval (fun _ ↦ μ_r) a).quasiMeasurePreserving.ae hae_r
  have hw_aesm : AEStronglyMeasurable w μ_r :=
    ((hw_cont.aestronglyMeasurable (μ := volume) measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)).mono_ac hac_r
  have hint_dr_r := integrable_div_withDensity hr_m hr_pos hdr_int
  have hint_dudu : Integrable (fun x ↦ (dw x / w x) * du x) μ_r :=
    (integrable_congr (by filter_upwards [hae_r] with x hx; field_simp [(hr_pos x hx).ne'])).mpr
      (integrable_div_withDensity hr_m hr_pos hrdu_int)
  have hwt_aesm : ∀ a : Fin (n + 1),
      AEStronglyMeasurable (fun u : Fin (n + 1) → ℝ ↦ w (u a) / ∑ s, w (u s)) μ_pi := fun a ↦ by
    have hnum := (hw_aesm.comp_quasiMeasurePreserving
      (measurePreserving_eval (fun _ : Fin (n + 1) ↦ μ_r) a).quasiMeasurePreserving).aemeasurable
    have hden := Finset.aemeasurable_sum Finset.univ fun s _ ↦
      (hw_aesm.comp_quasiMeasurePreserving
        (measurePreserving_eval (fun _ : Fin (n + 1) ↦ μ_r) s).quasiMeasurePreserving).aemeasurable
    exact (hnum.div hden).aestronglyMeasurable.congr (Eventually.of_forall fun u ↦ by
      simp only [Pi.div_apply, Finset.sum_apply, comp_apply])
  have hwt_bd : ∀ a : Fin (n + 1), ∀ᵐ u ∂μ_pi, ‖w (u a) / ∑ s, w (u s)‖ ≤ 1 := fun a ↦ by
    filter_upwards [hae_pi] with u hu
    have hpos : ∀ s, 0 < w (u s) := fun s ↦ hw_pos (u s) (hu s)
    have hS : 0 < ∑ s : Fin (n + 1), w (u s) := Finset.sum_pos (fun s _ ↦ hpos s)
      Finset.univ_nonempty
    rw [Real.norm_of_nonneg (div_nonneg (hpos a).le hS.le)]
    exact div_le_one_of_le₀ (Finset.single_le_sum (fun s _ ↦ (hpos s).le) (Finset.mem_univ a))
      hS.le
  have hint_F : ∀ a : Fin (n + 1), Integrable (fun u : Fin (n + 1) → ℝ ↦
      (w (u a) / ∑ s, w (u s)) * (dr (u a) / r (u a)) -
      (w (u a) / ∑ s, w (u s)) * (dw (u a) / w (u a)) * du (u a)) μ_pi := fun a ↦ by
    have h1 := ((measurePreserving_eval (fun _ ↦ μ_r) a).integrable_comp hint_dr_r.1).mpr
      hint_dr_r
    have h2 := ((measurePreserving_eval (fun _ ↦ μ_r) a).integrable_comp hint_dudu.1).mpr
      hint_dudu
    have hsub := (h1.bdd_mul (hwt_aesm a) (hwt_bd a)).sub (h2.bdd_mul (hwt_aesm a) (hwt_bd a))
    convert hsub using 1; ext u; simp only [Pi.sub_apply, Function.comp_apply]; ring
  have hint_G : ∀ a : Fin (n + 1), Integrable (fun u : Fin (n + 1) → ℝ ↦
      (w (u a) / ∑ s, w (u s)) ^ 2 * (dw (u a) / w (u a)) * du (u a)) μ_pi := fun a ↦ by
    have h2 := ((measurePreserving_eval (fun _ ↦ μ_r) a).integrable_comp hint_dudu.1).mpr
      hint_dudu
    have hsq : ∀ᵐ u ∂μ_pi, ‖(w (u a) / ∑ s, w (u s)) ^ 2‖ ≤ 1 := (hwt_bd a).mono fun _ h ↦ by
      rw [norm_pow, Real.norm_eq_abs, sq_le_one_iff_abs_le_one, abs_abs]
      simpa only [Real.norm_eq_abs] using h
    have hmul := h2.bdd_mul ((hwt_aesm a).pow 2) hsq
    convert hmul using 1; ext u; simp only [Function.comp_apply, Pi.pow_apply]; ring
  rw [integral_finsetSum _ fun a _ ↦ hint_F a, integral_finsetSum _ fun a _ ↦ hint_G a,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  let μ_n := Measure.pi fun _ : Fin n ↦ μ_r
  have _ : IsProbabilityMeasure μ_n := MeasureTheory.Measure.pi.instIsProbabilityMeasure _
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ_r) a).symm
  have he := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) a).symm.measurableEmbedding
  have hae_n : ∀ᵐ q ∂μ_n, ∀ j : Fin n, q j ∈ Ioo (0 : ℝ) 1 := ae_all_iff.mpr fun j ↦
    (measurePreserving_eval (fun _ : Fin n ↦ μ_r) j).quasiMeasurePreserving.ae hae_r
  have hPF := integral_prod_symm _ ((hmp.integrable_comp (hint_F a).1).mpr (hint_F a))
  have hPG := integral_prod_symm _ ((hmp.integrable_comp (hint_G a).1).mpr (hint_G a))
  dsimp only [Function.comp_apply] at hPF hPG
  rw [← hmp.integral_comp he, ← hmp.integral_comp he, hPF, hPG, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [hae_n] with q hq
  let S_rest : ℝ := ∑ j : Fin n, w (q j)
  have hS_nn : 0 ≤ S_rest := Finset.sum_nonneg fun j _ ↦ (hw_pos (q j) (hq j)).le
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
  have hsum : ∀ u_a : ℝ, (∑ s, w (a.insertNth (α := fun _ ↦ ℝ) u_a q s)) = w u_a + S_rest :=
    fun u_a ↦ by
      rw [Fin.sum_univ_succAbove (fun s ↦ w (a.insertNth (α := fun _ ↦ ℝ) u_a q s)) a,
        Fin.insertNth_apply_same]
      simp only [Fin.insertNth_apply_succAbove, S_rest]
  simp_rw [Fin.insertNth_apply_same, hsum]
  exact dregs_single_coord_identity hr_m hr_pos hw_pos hS_nn hg_cont hw_cont hg_deriv
    hw_deriv hg0 hg1 (by linarith) (by linarith) h_reparam hdr_int hdlogw_int hrdu_int

/-- Corrected `B₂` Monte Carlo estimator (`eq:B2_estimate`, line 1168) dividing the inner sum by
`A` (matching `eq:Dk`). -/
noncomputable def b2Estimator {M A : ℕ} (w : Fin M → Fin A → ℝ) : ℝ :=
  -(∑ m : Fin M, Real.log ((∑ a : Fin A, w m a) / (A : ℝ))) / (M : ℝ)

theorem b2Estimator_def {M A : ℕ} (w : Fin M → Fin A → ℝ) :
    b2Estimator w = -(∑ m : Fin M, Real.log ((∑ a : Fin A, w m a) / (A : ℝ))) / (M : ℝ) := (rfl)

/-- Literal printed expression in `eq:B2_estimate` (`line 1168`) with `\frac{1}{K}` in place of
`\frac{1}{A}`. -/
noncomputable def b2EstimatorPaperErratum {M A : ℕ} (K : ℕ) (w : Fin M → Fin A → ℝ) : ℝ :=
  -(∑ m : Fin M, Real.log ((∑ a : Fin A, w m a) / (K : ℝ))) / (M : ℝ)

theorem b2EstimatorPaperErratum_def {M A : ℕ} (K : ℕ) (w : Fin M → Fin A → ℝ) :
    b2EstimatorPaperErratum K w =
      -(∑ m : Fin M, Real.log ((∑ a : Fin A, w m a) / (K : ℝ))) / (M : ℝ) := (rfl)

/-- **Erratum (`eq:B2_estimate`, line 1168)**: replacing `\frac{1}{A}` by `\frac{1}{K}` produces a
strictly different value already at `M = 1, A = 1, K = 2, w = 1`. -/
theorem eq_B2_estimate_K_erratum :
    let w : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    b2Estimator w = 0 ∧ b2EstimatorPaperErratum 2 w = Real.log 2 ∧
      b2EstimatorPaperErratum 2 w ≠ b2Estimator w := by
  intro w
  have hb : b2Estimator w = 0 := by simp [b2Estimator_def, w]
  have he : b2EstimatorPaperErratum 2 w = Real.log 2 := by
    simp [b2EstimatorPaperErratum_def, w, Real.log_inv]
  exact ⟨hb, he, by rw [hb, he]; exact (Real.log_pos (by norm_num)).ne'⟩

end AppendixADREGs

end Papers.arxiv_2102_00218
