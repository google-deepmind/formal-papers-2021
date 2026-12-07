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

public import Papers.arxiv_2102_00218.Defs
public import PaperLib.Probability.Copula.Measure
public import PaperLib.Probability.Copula.Multivariate.Measure

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Quantile

/-!
# Copula Parametrization and Invariance of BROJA Unique Information

This module formalizes the copula parametrization of the BROJA optimization space `Q` from
Section 3.1 ("Parametrizing the optimization space with copulas") under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2102_00218.IsCopulaDensity₂`,
  `Papers.arxiv_2102_00218.isCopulaDensity₂_def`,
  `Papers.arxiv_2102_00218.IsCopulaDensity₃`,
  `Papers.arxiv_2102_00218.isCopulaDensity₃_def`,
  `Papers.arxiv_2102_00218.sklar_density_factorization`,
  `Papers.arxiv_2102_00218.sklar_density_extraction`: bivariate and trivariate copula densities
  on `(0, 1)ⁿ`, uniform 1D/2D marginal extractions, and Sklar density change-of-variables
  factorization.
* `Papers.arxiv_2102_00218.brojaUniqueInfoOne_map_strictMono`,
  `Papers.arxiv_2102_00218.brojaUniqueInfoTwo_map_strictMono`,
  `Papers.arxiv_2102_00218.brojaRedundantInfo_map_strictMono`,
  `Papers.arxiv_2102_00218.brojaSynergisticInfo_map_strictMono`,
  `Papers.arxiv_2102_00218.brojaCoInfo_map_strictMono`,
  `Papers.arxiv_2102_00218.map_grade_eq`,
  `Papers.arxiv_2102_00218.brojaUniqueInfoOne_eq_of_sklarCopula_eq`,
  `Papers.arxiv_2102_00218.toReal_condIndepMutualInfo_copulaDensity`: Proposition 1 —
  univariate-marginal independence and strictly monotone reparametrization invariance of all
  BROJA PID quantities, grade pushforward onto the Sklar copula law, and the copula integral
  formula for `I_q(Y : X₁ | X₂)`.

## Source correspondence

* `arXiv:2102.00218v5`, `unique_info_camera_ready.tex:470-535`:
  * `` (lines 473–488): `IsCopulaDensity₂`, `isCopulaDensity₂_def`,
    `IsCopulaDensity₃`, `isCopulaDensity₃_def`, `sklar_density_factorization`,
    `sklar_density_extraction`.
  * Proposition 1 and `` (lines 496–535): `brojaUniqueInfoOne_map_strictMono`,
    `brojaUniqueInfoTwo_map_strictMono`, `brojaRedundantInfo_map_strictMono`,
    `brojaSynergisticInfo_map_strictMono`, `brojaCoInfo_map_strictMono`, `map_grade_eq`,
    `brojaUniqueInfoOne_eq_of_sklarCopula_eq`, `toReal_condIndepMutualInfo_copulaDensity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_00218

open Filter Function MeasureTheory InformationTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

section CopulaDensities

private lemma integrable_of_lintegral_ofReal_eq_one {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hf_m : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_l : ∫⁻ x, ENNReal.ofReal (f x) ∂μ = 1) : Integrable f μ := by
  refine ⟨hf_m.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm, show (fun x ↦ ENNReal.ofReal ‖f x‖) = fun x ↦
    ENNReal.ofReal (f x) from funext fun x ↦ by rw [Real.norm_of_nonneg (hf_nn x)], hf_l]
  exact ENNReal.one_lt_top

private lemma integral_eq_intervalIntegral_zero_one {g : ℝ → ℝ}
    (hg : ∀ x, x ∉ Set.Ioo (0 : ℝ) 1 → g x = 0) : ∫ x : ℝ, g x = ∫ x in (0 : ℝ)..1, g x := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hg).symm

private lemma lintegral_Ioo_zero_one_of_intervalIntegral {g : ℝ → ℝ}
    (hg_nn : ∀ x, 0 ≤ g x) (hpos : ∫ x in (0 : ℝ)..1, g x ≠ 0) :
    IntegrableOn g (Set.Ioo (0 : ℝ) 1) volume ∧
      ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (g x) =
        ENNReal.ofReal (∫ x in (0 : ℝ)..1, g x) := by
  have hii : IntervalIntegrable g volume 0 1 := by
    by_contra h; exact hpos (intervalIntegral.integral_undef h)
  have hioo : IntegrableOn g (Set.Ioo (0 : ℝ) 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hii).congr_set_ae Ioo_ae_eq_Ioc
  exact ⟨hioo, by rw [intervalIntegral.integral_of_le zero_le_one,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc,
    ofReal_integral_eq_lintegral_ofReal hioo (Eventually.of_forall hg_nn)]⟩

private lemma lintegral_prod_Ioo_eq_of_integral {g : ℝ × ℝ → ℝ} (hg_nn : ∀ p, 0 ≤ g p)
    (hg_out : ∀ p, p ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 → g p = 0)
    (hpos : ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, g p ≠ 0) :
    Integrable g volume ∧
      ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (g p) =
        ENNReal.ofReal (∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, g p) := by
  have hon : IntegrableOn g (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) volume := by
    by_contra h; exact hpos (integral_undef h)
  have hint : Integrable g volume := by
    rw [show g = (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1).indicator g from by
      ext p; by_cases hp : p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 <;> simp [hp, hg_out]]
    exact (integrable_indicator_iff (measurableSet_Ioo.prod measurableSet_Ioo)).mpr hon
  exact ⟨hint, (ofReal_integral_eq_lintegral_ofReal hon (Eventually.of_forall hg_nn)).symm⟩

private lemma setLIntegral_ite_Ioo_one (s : Set ℝ) :
    ∫⁻ x in s, (if x ∈ Set.Ioo (0 : ℝ) 1 then (1 : ℝ≥0∞) else 0) =
      volume (s ∩ Set.Ioo (0 : ℝ) 1) := by
  rw [show (fun x : ℝ ↦ if x ∈ Set.Ioo (0 : ℝ) 1 then (1 : ℝ≥0∞) else 0) =
      (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) from by
      ext x; by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1 <;> simp [hx],
    setLIntegral_indicator measurableSet_Ioo, setLIntegral_const, one_mul, Set.inter_comm]

/-- A **bivariate copula density** on `(0, 1)²`: measurable, non-negative, vanishing outside
`(0, 1) × (0, 1)`, and having unit marginal integrals on `(0, 1)`. -/
def IsCopulaDensity₂ (c : ℝ × ℝ → ℝ) : Prop :=
  Measurable c ∧ (∀ p, 0 ≤ c p) ∧ (∀ p, p ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 → c p = 0) ∧
    (∀ u₁ ∈ Set.Ioo (0 : ℝ) 1, ∫ u₂ in (0 : ℝ)..1, c (u₁, u₂) = 1) ∧
    (∀ u₂ ∈ Set.Ioo (0 : ℝ) 1, ∫ u₁ in (0 : ℝ)..1, c (u₁, u₂) = 1)

theorem isCopulaDensity₂_def (c : ℝ × ℝ → ℝ) :
    IsCopulaDensity₂ c ↔ Measurable c ∧ (∀ p, 0 ≤ c p) ∧
      (∀ p, p ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 → c p = 0) ∧
      (∀ u₁ ∈ Set.Ioo (0 : ℝ) 1, ∫ u₂ in (0 : ℝ)..1, c (u₁, u₂) = 1) ∧
      (∀ u₂ ∈ Set.Ioo (0 : ℝ) 1, ∫ u₁ in (0 : ℝ)..1, c (u₁, u₂) = 1) := Iff.rfl

@[simp, grind =]
theorem isCopulaDensity₂_iff {c : ℝ × ℝ → ℝ} :
    IsCopulaDensity₂ c ↔ Measurable c ∧ (∀ p, 0 ≤ c p) ∧
      (∀ p, p ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 → c p = 0) ∧
      (∀ u₁ ∈ Set.Ioo (0 : ℝ) 1, ∫ u₂ in (0 : ℝ)..1, c (u₁, u₂) = 1) ∧
      (∀ u₂ ∈ Set.Ioo (0 : ℝ) 1, ∫ u₁ in (0 : ℝ)..1, c (u₁, u₂) = 1) := Iff.rfl

namespace IsCopulaDensity₂

theorem measurable {c : ℝ × ℝ → ℝ} (hc : IsCopulaDensity₂ c) : Measurable c := hc.1
theorem nonneg {c : ℝ × ℝ → ℝ} (hc : IsCopulaDensity₂ c) (p : ℝ × ℝ) : 0 ≤ c p := hc.2.1 p
theorem eq_zero_of_notMem {c : ℝ × ℝ → ℝ} (hc : IsCopulaDensity₂ c) {p : ℝ × ℝ}
    (hp : p ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) : c p = 0 := hc.2.2.1 p hp
theorem integral_right {c : ℝ × ℝ → ℝ} (hc : IsCopulaDensity₂ c) {u₁ : ℝ}
    (hu₁ : u₁ ∈ Set.Ioo (0 : ℝ) 1) : ∫ u₂ in (0 : ℝ)..1, c (u₁, u₂) = 1 := hc.2.2.2.1 u₁ hu₁
theorem integral_left {c : ℝ × ℝ → ℝ} (hc : IsCopulaDensity₂ c) {u₂ : ℝ}
    (hu₂ : u₂ ∈ Set.Ioo (0 : ℝ) 1) : ∫ u₁ in (0 : ℝ)..1, c (u₁, u₂) = 1 := hc.2.2.2.2 u₂ hu₂

private lemma swap {c : ℝ × ℝ → ℝ} (hc : IsCopulaDensity₂ c) :
    IsCopulaDensity₂ (fun p ↦ c (p.2, p.1)) :=
  ⟨hc.measurable.comp measurable_swap, fun p ↦ hc.nonneg (p.2, p.1),
    fun p hp ↦ hc.eq_zero_of_notMem (p := (p.2, p.1)) (by rintro ⟨h1, h2⟩; exact hp ⟨h2, h1⟩),
    fun _ hu₂ ↦ hc.integral_left hu₂, fun _ hu₁ ↦ hc.integral_right hu₁⟩

theorem integrable_right {c : ℝ × ℝ → ℝ} (hc : IsCopulaDensity₂ c) (u₁ : ℝ) :
    Integrable (fun u₂ ↦ c (u₁, u₂)) volume := by
  by_cases hu₁ : u₁ ∈ Set.Ioo (0 : ℝ) 1
  · have h := lintegral_Ioo_zero_one_of_intervalIntegral (fun u₂ ↦ hc.nonneg (u₁, u₂))
      (by rw [hc.integral_right hu₁]; exact one_ne_zero)
    rw [show (fun u₂ ↦ c (u₁, u₂)) = (Set.Ioo (0 : ℝ) 1).indicator (fun u₂ ↦ c (u₁, u₂)) from by
      ext u₂; by_cases hu₂ : u₂ ∈ Set.Ioo (0 : ℝ) 1 <;>
        simp [hu₂, hc.eq_zero_of_notMem (p := (u₁, u₂))]]
    exact (integrable_indicator_iff measurableSet_Ioo).mpr h.1
  · rw [show (fun u₂ ↦ c (u₁, u₂)) = 0 from
      funext fun u₂ ↦ hc.eq_zero_of_notMem (p := (u₁, u₂)) (by simp [hu₁])]
    exact integrable_zero _ _ _

theorem integrable_left {c : ℝ × ℝ → ℝ} (hc : IsCopulaDensity₂ c) (u₂ : ℝ) :
    Integrable (fun u₁ ↦ c (u₁, u₂)) volume := hc.swap.integrable_right u₂

lemma lintegral_right_eq {c : ℝ × ℝ → ℝ} (hc : IsCopulaDensity₂ c) (u₁ : ℝ) :
    ∫⁻ u₂ : ℝ, ENNReal.ofReal (c (u₁, u₂)) = if u₁ ∈ Set.Ioo (0 : ℝ) 1 then 1 else 0 := by
  by_cases hu₁ : u₁ ∈ Set.Ioo (0 : ℝ) 1
  · simp only [hu₁, ↓reduceIte]
    rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrable_right u₁)
        (Eventually.of_forall fun u₂ ↦ hc.nonneg (u₁, u₂)), integral_eq_intervalIntegral_zero_one
        (fun u₂ hu₂ ↦ hc.eq_zero_of_notMem (p := (u₁, u₂)) (by simp [hu₂])),
      hc.integral_right hu₁, ENNReal.ofReal_one]
  · simp [hu₁, hc.eq_zero_of_notMem (p := (u₁, _)) (by simp [hu₁])]

private lemma lintegral_eq_one {c : ℝ × ℝ → ℝ} (hc : IsCopulaDensity₂ c) :
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (c p) = 1 := by
  rw [Measure.volume_eq_prod, lintegral_prod _ hc.measurable.ennreal_ofReal.aemeasurable]
  simp_rw [hc.lintegral_right_eq]
  have h := setLIntegral_ite_Ioo_one Set.univ; rw [Measure.restrict_univ, Set.univ_inter] at h
  simpa using h

theorem integrable {c : ℝ × ℝ → ℝ} (hc : IsCopulaDensity₂ c) :
    Integrable c (volume : Measure (ℝ × ℝ)) :=
  integrable_of_lintegral_ofReal_eq_one hc.measurable hc.nonneg hc.lintegral_eq_one

theorem integral_eq_one {c : ℝ × ℝ → ℝ} (hc : IsCopulaDensity₂ c) : ∫ p : ℝ × ℝ, c p = 1 := by
  have h := congrArg ENNReal.toReal ((ofReal_integral_eq_lintegral_ofReal hc.integrable
    (Eventually.of_forall hc.nonneg)).trans hc.lintegral_eq_one)
  rwa [ENNReal.toReal_ofReal (integral_nonneg hc.nonneg), ENNReal.toReal_one] at h

theorem isProbabilityMeasure_withDensity {c : ℝ × ℝ → ℝ} (hc : IsCopulaDensity₂ c) :
    IsProbabilityMeasure ((volume : Measure (ℝ × ℝ)).withDensity fun p ↦ ENNReal.ofReal (c p)) :=
  isProbabilityMeasure_withDensity_of_integral_eq_one hc.nonneg hc.integral_eq_one

theorem withDensity_map_fst {c : ℝ × ℝ → ℝ} (hc : IsCopulaDensity₂ c) :
    ((volume : Measure (ℝ × ℝ)).withDensity fun p ↦ ENNReal.ofReal (c p)).map Prod.fst =
      unitUniformMeasure := by
  rw [unitUniformMeasure_eq_Ioo]; ext s hs
  rw [Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs),
    Measure.restrict_apply hs, show (Prod.fst ⁻¹' s : Set (ℝ × ℝ)) = s ×ˢ Set.univ from by
      ext ⟨_, _⟩; simp, Measure.volume_eq_prod, ← Measure.prod_restrict s Set.univ,
    Measure.restrict_univ, lintegral_prod _ hc.measurable.ennreal_ofReal.aemeasurable]
  simp_rw [hc.lintegral_right_eq]; exact setLIntegral_ite_Ioo_one s

theorem withDensity_map_snd {c : ℝ × ℝ → ℝ} (hc : IsCopulaDensity₂ c) :
    ((volume : Measure (ℝ × ℝ)).withDensity fun p ↦ ENNReal.ofReal (c p)).map Prod.snd =
      unitUniformMeasure := by
  have hmp : MeasurePreserving MeasurableEquiv.prodComm
      (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
  have hmap : ((volume : Measure (ℝ × ℝ)).withDensity fun p ↦ ENNReal.ofReal (c p)) =
      ((volume : Measure (ℝ × ℝ)).withDensity fun p ↦ ENNReal.ofReal (c (p.2, p.1))).map
        MeasurableEquiv.prodComm := by rw [MeasurableEquiv.map_withDensity, hmp.map_eq]; rfl
  rw [hmap, Measure.map_map measurable_snd MeasurableEquiv.prodComm.measurable]
  exact hc.swap.withDensity_map_fst

end IsCopulaDensity₂

/-- A **trivariate copula density** on `(0, 1)³`: measurable, non-negative, vanishing outside
`(0, 1)³`, and having unit 2D marginal slice integrals on `(0, 1)²` along every coordinate. -/
def IsCopulaDensity₃ (c : ℝ × ℝ × ℝ → ℝ) : Prop :=
  Measurable c ∧ (∀ u, 0 ≤ c u) ∧
    (∀ u, u ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 → c u = 0) ∧
    (∀ u₁ ∈ Set.Ioo (0 : ℝ) 1, ∫ p in Set.Ioo 0 1 ×ˢ Set.Ioo 0 1, c (u₁, p.1, p.2) = 1) ∧
    (∀ u₂ ∈ Set.Ioo (0 : ℝ) 1, ∫ p in Set.Ioo 0 1 ×ˢ Set.Ioo 0 1, c (p.1, u₂, p.2) = 1) ∧
    (∀ u₃ ∈ Set.Ioo (0 : ℝ) 1, ∫ p in Set.Ioo 0 1 ×ˢ Set.Ioo 0 1, c (p.1, p.2, u₃) = 1)

theorem isCopulaDensity₃_def (c : ℝ × ℝ × ℝ → ℝ) :
    IsCopulaDensity₃ c ↔ Measurable c ∧ (∀ u, 0 ≤ c u) ∧
      (∀ u, u ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 → c u = 0) ∧
      (∀ u₁ ∈ Set.Ioo (0 : ℝ) 1, ∫ p in Set.Ioo 0 1 ×ˢ Set.Ioo 0 1, c (u₁, p.1, p.2) = 1) ∧
      (∀ u₂ ∈ Set.Ioo (0 : ℝ) 1, ∫ p in Set.Ioo 0 1 ×ˢ Set.Ioo 0 1, c (p.1, u₂, p.2) = 1) ∧
      (∀ u₃ ∈ Set.Ioo (0 : ℝ) 1, ∫ p in Set.Ioo 0 1 ×ˢ Set.Ioo 0 1, c (p.1, p.2, u₃) = 1) :=
  Iff.rfl

@[simp, grind =]
theorem isCopulaDensity₃_iff {c : ℝ × ℝ × ℝ → ℝ} :
    IsCopulaDensity₃ c ↔ Measurable c ∧ (∀ u, 0 ≤ c u) ∧
      (∀ u, u ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 → c u = 0) ∧
      (∀ u₁ ∈ Set.Ioo (0 : ℝ) 1, ∫ p in Set.Ioo 0 1 ×ˢ Set.Ioo 0 1, c (u₁, p.1, p.2) = 1) ∧
      (∀ u₂ ∈ Set.Ioo (0 : ℝ) 1, ∫ p in Set.Ioo 0 1 ×ˢ Set.Ioo 0 1, c (p.1, u₂, p.2) = 1) ∧
      (∀ u₃ ∈ Set.Ioo (0 : ℝ) 1, ∫ p in Set.Ioo 0 1 ×ˢ Set.Ioo 0 1, c (p.1, p.2, u₃) = 1) :=
  Iff.rfl

namespace IsCopulaDensity₃

theorem measurable {c : ℝ × ℝ × ℝ → ℝ} (hc : IsCopulaDensity₃ c) : Measurable c := hc.1
theorem nonneg {c : ℝ × ℝ × ℝ → ℝ} (hc : IsCopulaDensity₃ c) (u : ℝ × ℝ × ℝ) : 0 ≤ c u := hc.2.1 u
theorem eq_zero_of_notMem {c : ℝ × ℝ × ℝ → ℝ} (hc : IsCopulaDensity₃ c) {u : ℝ × ℝ × ℝ}
    (hu : u ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) : c u = 0 :=
  hc.2.2.1 u hu
theorem integral_slice₁ {c : ℝ × ℝ × ℝ → ℝ} (hc : IsCopulaDensity₃ c) {u₁ : ℝ}
    (hu₁ : u₁ ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, c (u₁, p.1, p.2) = 1 := hc.2.2.2.1 u₁ hu₁
theorem integral_slice₂ {c : ℝ × ℝ × ℝ → ℝ} (hc : IsCopulaDensity₃ c) {u₂ : ℝ}
    (hu₂ : u₂ ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, c (p.1, u₂, p.2) = 1 := hc.2.2.2.2.1 u₂ hu₂
theorem integral_slice₃ {c : ℝ × ℝ × ℝ → ℝ} (hc : IsCopulaDensity₃ c) {u₃ : ℝ}
    (hu₃ : u₃ ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, c (p.1, p.2, u₃) = 1 := hc.2.2.2.2.2 u₃ hu₃

private lemma setIntegral_prod_swap_Ioo (g : ℝ × ℝ → ℝ) :
    ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, g (p.2, p.1) =
      ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, g p := by
  have hmp : MeasurePreserving Prod.swap
      ((volume : Measure (ℝ × ℝ)).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1))
      ((volume : Measure (ℝ × ℝ)).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]; exact Measure.measurePreserving_swap
  exact hmp.integral_comp (MeasurableEquiv.prodComm).measurableEmbedding g

private lemma swap₂₃ {c : ℝ × ℝ × ℝ → ℝ} (hc : IsCopulaDensity₃ c) :
    IsCopulaDensity₃ (fun u ↦ c (u.1, u.2.2, u.2.1)) :=
  ⟨hc.measurable.comp (by fun_prop), fun _ ↦ hc.nonneg _, fun u hu ↦ hc.eq_zero_of_notMem
      (u := (u.1, u.2.2, u.2.1)) (by rintro ⟨h1, h2, h3⟩; exact hu ⟨h1, h3, h2⟩),
    fun _ h ↦ (setIntegral_prod_swap_Ioo (fun p ↦ c (_, p.1, p.2))).trans (hc.integral_slice₁ h),
    fun _ hu₃ ↦ hc.integral_slice₃ hu₃, fun _ hu₂ ↦ hc.integral_slice₂ hu₂⟩

private lemma rotLeft {c : ℝ × ℝ × ℝ → ℝ} (hc : IsCopulaDensity₃ c) :
    IsCopulaDensity₃ (fun u ↦ c (u.2.2, u.1, u.2.1)) :=
  ⟨hc.measurable.comp (by fun_prop), fun _ ↦ hc.nonneg _, fun u hu ↦ hc.eq_zero_of_notMem
      (u := (u.2.2, u.1, u.2.1)) (by rintro ⟨h1, h2, h3⟩; exact hu ⟨h2, h3, h1⟩),
    fun _ h ↦ (setIntegral_prod_swap_Ioo (fun p ↦ c (p.1, _, p.2))).trans (hc.integral_slice₂ h),
    fun _ h ↦ (setIntegral_prod_swap_Ioo (fun p ↦ c (p.1, p.2, _))).trans (hc.integral_slice₃ h),
    fun _ hu₃ ↦ hc.integral_slice₁ hu₃⟩

private lemma slice₁_integrable {c : ℝ × ℝ × ℝ → ℝ} (hc : IsCopulaDensity₃ c) {u₁ : ℝ}
    (hu₁ : u₁ ∈ Set.Ioo (0 : ℝ) 1) : Integrable (fun p : ℝ × ℝ ↦ c (u₁, p.1, p.2)) volume :=
  (lintegral_prod_Ioo_eq_of_integral (fun p ↦ hc.nonneg (u₁, p.1, p.2))
    (fun p hp ↦ hc.eq_zero_of_notMem (u := (u₁, p.1, p.2))
      (by rintro ⟨_, h2, h3⟩; exact hp ⟨h2, h3⟩))
    (by rw [hc.integral_slice₁ hu₁]; exact one_ne_zero)).1

private lemma lintegral_slice₁_eq {c : ℝ × ℝ × ℝ → ℝ} (hc : IsCopulaDensity₃ c) (u₁ : ℝ) :
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (c (u₁, p.1, p.2)) =
      if u₁ ∈ Set.Ioo (0 : ℝ) 1 then 1 else 0 := by
  by_cases hu₁ : u₁ ∈ Set.Ioo (0 : ℝ) 1
  · simp only [hu₁, ↓reduceIte]
    rw [← ofReal_integral_eq_lintegral_ofReal (hc.slice₁_integrable hu₁)
        (Eventually.of_forall fun p ↦ hc.nonneg _),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioo 0 1 ×ˢ Set.Ioo 0 1)
        (fun p hp ↦ hc.eq_zero_of_notMem (u := (u₁, p.1, p.2))
          (by rintro ⟨_, h2, h3⟩; exact hp ⟨h2, h3⟩)),
      hc.integral_slice₁ hu₁, ENNReal.ofReal_one]
  · simp [hu₁, hc.eq_zero_of_notMem (u := (u₁, _, _)) (by simp [hu₁])]

theorem integral_slice₃_univ {c : ℝ × ℝ × ℝ → ℝ} (hc : IsCopulaDensity₃ c) {u₃ : ℝ}
    (hu₃ : u₃ ∈ Set.Ioo (0 : ℝ) 1) : ∫ p : ℝ × ℝ, c (p.1, p.2, u₃) = 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioo 0 1 ×ˢ Set.Ioo 0 1)
    (fun p hp ↦ hc.eq_zero_of_notMem (u := (p.1, p.2, u₃))
      (by rintro ⟨h1, h2, _⟩; exact hp ⟨h1, h2⟩)), hc.integral_slice₃ hu₃]

private lemma lintegral_eq_one {c : ℝ × ℝ × ℝ → ℝ} (hc : IsCopulaDensity₃ c) :
    ∫⁻ u : ℝ × ℝ × ℝ, ENNReal.ofReal (c u) = 1 := by
  rw [Measure.volume_eq_prod, lintegral_prod _ hc.measurable.ennreal_ofReal.aemeasurable,
    show (fun u₁ ↦ ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (c (u₁, p))) =
      fun u₁ ↦ if u₁ ∈ Set.Ioo (0 : ℝ) 1 then 1 else 0 from
      funext fun u₁ ↦ by simpa [Prod.mk.eta] using hc.lintegral_slice₁_eq u₁]
  have h := setLIntegral_ite_Ioo_one Set.univ; rw [Measure.restrict_univ, Set.univ_inter] at h
  simpa using h

theorem integrable {c : ℝ × ℝ × ℝ → ℝ} (hc : IsCopulaDensity₃ c) :
    Integrable c (volume : Measure (ℝ × ℝ × ℝ)) :=
  integrable_of_lintegral_ofReal_eq_one hc.measurable hc.nonneg hc.lintegral_eq_one

theorem integral_eq_one {c : ℝ × ℝ × ℝ → ℝ} (hc : IsCopulaDensity₃ c) :
    ∫ u : ℝ × ℝ × ℝ, c u = 1 := by
  have h := congrArg ENNReal.toReal ((ofReal_integral_eq_lintegral_ofReal hc.integrable
    (Eventually.of_forall hc.nonneg)).trans hc.lintegral_eq_one)
  rwa [ENNReal.toReal_ofReal (integral_nonneg hc.nonneg), ENNReal.toReal_one] at h

theorem isJointDensity₃ {c : ℝ × ℝ × ℝ → ℝ} (hc : IsCopulaDensity₃ c) : IsJointDensity₃ c :=
  isJointDensity₃_iff.mpr ⟨hc.measurable, hc.nonneg, hc.integral_eq_one⟩

theorem isProbabilityMeasure_withDensity {c : ℝ × ℝ × ℝ → ℝ} (hc : IsCopulaDensity₃ c) :
    IsProbabilityMeasure
      ((volume : Measure (ℝ × ℝ × ℝ)).withDensity fun u ↦ ENNReal.ofReal (c u)) :=
  hc.isJointDensity₃.isProbabilityMeasure_withDensity

/-- The `(u₁, u₂)` bivariate marginal density obtained by integrating out the third coordinate. -/
noncomputable def marginal₁₂ (c : ℝ × ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p ↦ ∫ u₂ in (0 : ℝ)..1, c (p.1, p.2, u₂)

/-- The `(u₁, u₃)` bivariate marginal density obtained by integrating out the second coordinate. -/
noncomputable def marginal₁₃ (c : ℝ × ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p ↦ ∫ u₁ in (0 : ℝ)..1, c (p.1, u₁, p.2)

/-- The `(u₂, u₃)` bivariate marginal density obtained by integrating out the first coordinate. -/
noncomputable def marginal₂₃ (c : ℝ × ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p ↦ ∫ u_y in (0 : ℝ)..1, c (u_y, p.1, p.2)

theorem marginal₁₂_def (c : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    marginal₁₂ c p = ∫ u₂ in (0 : ℝ)..1, c (p.1, p.2, u₂) := (rfl)
theorem marginal₁₃_def (c : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    marginal₁₃ c p = ∫ u₁ in (0 : ℝ)..1, c (p.1, u₁, p.2) := (rfl)
theorem marginal₂₃_def (c : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    marginal₂₃ c p = ∫ u_y in (0 : ℝ)..1, c (u_y, p.1, p.2) := (rfl)

private lemma slice₂_integrable {c : ℝ × ℝ × ℝ → ℝ} (hc : IsCopulaDensity₃ c) {u₂ : ℝ}
    (hu₂ : u₂ ∈ Set.Ioo (0 : ℝ) 1) : Integrable (fun p : ℝ × ℝ ↦ c (p.1, u₂, p.2)) volume :=
  (lintegral_prod_Ioo_eq_of_integral (fun p ↦ hc.nonneg (p.1, u₂, p.2))
    (fun p hp ↦ hc.eq_zero_of_notMem (u := (p.1, u₂, p.2))
      (by rintro ⟨h1, _, h3⟩; exact hp ⟨h1, h3⟩))
    (by rw [hc.integral_slice₂ hu₂]; exact one_ne_zero)).1

private lemma intervalIntegral_double_Ioo (f : ℝ → ℝ → ℝ)
    (hf : Integrable (fun p : ℝ × ℝ ↦ f p.1 p.2)
      ((volume : Measure (ℝ × ℝ)).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1))) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, f x y) =
      ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, f p.1 p.2 := by
  have hvol : (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1)) =
      (volume : Measure (ℝ × ℝ)).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  rw [← setIntegral_congr_set Ioo_ae_eq_Ioc]
  simp_rw [← setIntegral_congr_set (f := fun y ↦ f _ y) Ioo_ae_eq_Ioc]
  rw [← integral_prod (fun p : ℝ × ℝ ↦ f p.1 p.2) (hvol ▸ hf), hvol]

theorem marginal₁₂_isCopulaDensity₂ {c : ℝ × ℝ × ℝ → ℝ} (hc : IsCopulaDensity₃ c) :
    IsCopulaDensity₂ (marginal₁₂ c) := by
  refine ⟨?_, fun p ↦ intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ hc.nonneg _,
    fun p hp ↦ by simp [marginal₁₂, fun u₂ ↦ hc.eq_zero_of_notMem (u := (p.1, p.2, u₂))
      (by rintro ⟨h1, h2, _⟩; exact hp ⟨h1, h2⟩)], fun u₁ hu₁ ↦ ?_, fun u₂ hu₂ ↦ ?_⟩
  · rw [show marginal₁₂ c = fun p : ℝ × ℝ ↦ ∫ u₂ in Set.Ioc (0 : ℝ) 1, c (p.1, p.2, u₂) from
      funext fun p ↦ by rw [marginal₁₂_def, intervalIntegral.integral_of_le zero_le_one]]
    exact ((hc.measurable.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ ↦
      (q.1.1, q.1.2, q.2))).stronglyMeasurable.integral_prod_right
      (f := fun (p : ℝ × ℝ) (u₂ : ℝ) ↦ c (p.1, p.2, u₂))).measurable
  · simp_rw [marginal₁₂_def]
    rw [intervalIntegral_double_Ioo (fun u₂ u₃ ↦ c (u₁, u₂, u₃))
      ((hc.slice₁_integrable hu₁).integrableOn (s := Set.Ioo 0 1 ×ˢ Set.Ioo 0 1)),
      hc.integral_slice₁ hu₁]
  · simp_rw [marginal₁₂_def]
    rw [intervalIntegral_double_Ioo (fun u₁ u₃ ↦ c (u₁, u₂, u₃))
      ((hc.slice₂_integrable hu₂).integrableOn (s := Set.Ioo 0 1 ×ˢ Set.Ioo 0 1)),
      hc.integral_slice₂ hu₂]

theorem marginal₁₃_isCopulaDensity₂ {c : ℝ × ℝ × ℝ → ℝ} (hc : IsCopulaDensity₃ c) :
    IsCopulaDensity₂ (marginal₁₃ c) := hc.swap₂₃.marginal₁₂_isCopulaDensity₂

theorem marginal₂₃_isCopulaDensity₂ {c : ℝ × ℝ × ℝ → ℝ} (hc : IsCopulaDensity₃ c) :
    IsCopulaDensity₂ (marginal₂₃ c) := hc.rotLeft.marginal₁₂_isCopulaDensity₂

end IsCopulaDensity₃

private lemma map_withDensity_of_hasDerivAt {F p : ℝ → ℝ} (hF : ∀ x, HasDerivAt F (p x) x)
    (hp : ∀ x, 0 < p x) (hF_range : Set.range F = Set.Ioo (0 : ℝ) 1) (g : ℝ → ℝ≥0∞) :
    ((volume : Measure ℝ).withDensity fun x ↦ ENNReal.ofReal (p x) * g (F x)).map F =
      (volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity g := by
  have hF_m := strictMono_of_deriv_pos fun x ↦ by rw [(hF x).deriv]; exact hp x
  have hcov := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul (φ := F) (φ' := p) (f := g)
    MeasurableSet.univ (fun x _ ↦ (hF x).hasDerivWithinAt) hF_m.injective.injOn
  rw [Measure.restrict_univ, Set.image_univ, hF_range] at hcov
  rwa [show (fun t ↦ ENNReal.ofReal |p t| * g (F t)) = fun t ↦ ENNReal.ofReal (p t) * g (F t) from
    funext fun t ↦ by rw [abs_of_pos (hp t)]] at hcov

private lemma sklarMarginal_pushforward {F p : ℝ → ℝ} (hF : ∀ x, HasDerivAt F (p x) x)
    (hp : ∀ x, 0 < p x) (hF_range : Set.range F = Set.Ioo (0 : ℝ) 1) :
    let μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (p x)
    IsProbabilityMeasure μ ∧ Measurable p ∧ Continuous F ∧ StrictMono F ∧
      μ.map F = volume.restrict (Set.Ioo (0 : ℝ) 1) ∧ cdf μ = F ∧
      ∀ x, μ.quantile (F x) = x := by
  intro μ
  have hp_m : Measurable p := by
    rw [show p = deriv F from funext fun x ↦ (hF x).deriv.symm]; exact measurable_deriv F
  have hF_c : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ (hF x).continuousAt
  have hF_m := strictMono_of_deriv_pos fun x ↦ by rw [(hF x).deriv]; exact hp x
  have hmap : μ.map F = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
    simpa only [μ, mul_one, show (fun _ : ℝ ↦ (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one] using
      map_withDensity_of_hasDerivAt hF hp hF_range (fun _ ↦ 1)
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_iff.mpr <| by
    rw [← Set.preimage_univ (f := F), ← Measure.map_apply hF_c.measurable MeasurableSet.univ,
      hmap, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
  have hcdf : cdf μ = F := funext fun x ↦ by
    have hFx : F x ∈ Set.Ioo (0 : ℝ) 1 := hF_range ▸ Set.mem_range_self x
    have hpre : F ⁻¹' Set.Iic (F x) = Set.Iic x := by ext t; simp [hF_m.le_iff_le]
    have henn : ENNReal.ofReal (cdf μ x) = ENNReal.ofReal (F x) := by
      rw [ofReal_cdf, ← hpre, ← Measure.map_apply hF_c.measurable measurableSet_Iic, hmap,
        Measure.restrict_apply measurableSet_Iic, show Set.Iic (F x) ∩ Set.Ioo (0 : ℝ) 1 =
          Set.Ioc (0 : ℝ) (F x) from by
            ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
            exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans_lt hFx.2⟩⟩,
        Real.volume_Ioc, sub_zero]
    exact (ENNReal.ofReal_eq_ofReal_iff (cdf_nonneg _ x) hFx.1.le).mp henn
  exact ⟨hprob, hp_m, hF_c, hF_m, hmap, hcdf, fun x ↦ by
    rw [← hcdf]; exact μ.quantile_cdf (by rw [hcdf]; exact hF_m.strictMonoOn _)
      (by rw [hcdf]; exact hF_range ▸ Set.mem_range_self x)⟩

private lemma prod_withDensity₂ {p₁ p₂ : ℝ → ℝ} (hp₁ : Measurable p₁) (hp₂ : Measurable p₂)
    (hn₁ : ∀ x, 0 ≤ p₁ x) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (p₁ x)).prod
        (volume.withDensity fun x ↦ ENNReal.ofReal (p₂ x)) =
      (volume : Measure (ℝ × ℝ)).withDensity fun x ↦ ENNReal.ofReal (p₁ x.1 * p₂ x.2) := by
  rw [Measure.volume_eq_prod, prod_withDensity hp₁.ennreal_ofReal hp₂.ennreal_ofReal]
  congr 1; ext x; rw [ENNReal.ofReal_mul (hn₁ x.1)]

/-- **Sklar density factorization (`eq:sklar`)**: weighting Lebesgue measure on `ℝ × ℝ × ℝ` by
`p_y(y) p₁(x₁) p₂(x₂) c(F_y(y), F₁(x₁), F₂(x₂))` yields a probability joint density whose
pushforward along `(F_y, F₁, F₂)` is the copula measure `volume.withDensity (ofReal ∘ c)`. -/
theorem sklar_density_factorization {F_y p_y F₁ p₁ F₂ p₂ : ℝ → ℝ} {c : ℝ × ℝ × ℝ → ℝ}
    (hFy : ∀ y, HasDerivAt F_y (p_y y) y) (hp_y : ∀ y, 0 < p_y y)
    (hFy_range : Set.range F_y = Set.Ioo (0 : ℝ) 1)
    (hF₁ : ∀ x₁, HasDerivAt F₁ (p₁ x₁) x₁) (hp₁ : ∀ x₁, 0 < p₁ x₁)
    (hF₁_range : Set.range F₁ = Set.Ioo (0 : ℝ) 1)
    (hF₂ : ∀ x₂, HasDerivAt F₂ (p₂ x₂) x₂) (hp₂ : ∀ x₂, 0 < p₂ x₂)
    (hF₂_range : Set.range F₂ = Set.Ioo (0 : ℝ) 1) (hc : IsCopulaDensity₃ c) :
    let q : ℝ × ℝ × ℝ → ℝ :=
      fun z ↦ p_y z.1 * p₁ z.2.1 * p₂ z.2.2 * c (F_y z.1, F₁ z.2.1, F₂ z.2.2)
    IsJointDensity₃ q ∧
      ((volume : Measure (ℝ × ℝ × ℝ)).withDensity fun z ↦ ENNReal.ofReal (q z)).map
          (Prod.map F_y (Prod.map F₁ F₂)) =
        (volume : Measure (ℝ × ℝ × ℝ)).withDensity fun u ↦ ENNReal.ofReal (c u) := by
  intro q
  obtain ⟨_, hpy_m, hFy_c, _, hm_y, _, _⟩ := sklarMarginal_pushforward hFy hp_y hFy_range
  obtain ⟨_, hp1_m, hF₁_c, _, hm_1, _, _⟩ := sklarMarginal_pushforward hF₁ hp₁ hF₁_range
  obtain ⟨_, hp2_m, hF₂_c, _, hm_2, _, _⟩ := sklarMarginal_pushforward hF₂ hp₂ hF₂_range
  have hΦ_m := hFy_c.measurable.prodMap (hF₁_c.measurable.prodMap hF₂_c.measurable)
  have hp_m : Measurable (fun z : ℝ × ℝ × ℝ ↦ p_y z.1 * p₁ z.2.1 * p₂ z.2.2) :=
    ((hpy_m.comp measurable_fst).mul (hp1_m.comp (measurable_fst.comp measurable_snd))).mul
      (hp2_m.comp (measurable_snd.comp measurable_snd))
  have hq_m : Measurable q := hp_m.mul (hc.measurable.comp hΦ_m)
  have hq_nn : ∀ z, 0 ≤ q z := fun z ↦
    mul_nonneg (mul_nonneg (mul_nonneg (hp_y z.1).le (hp₁ z.2.1).le) (hp₂ z.2.2).le)
      (hc.nonneg _)
  let μ_y : Measure ℝ := volume.withDensity fun y ↦ ENNReal.ofReal (p_y y)
  let μ₁ : Measure ℝ := volume.withDensity fun x₁ ↦ ENNReal.ofReal (p₁ x₁)
  let μ₂ : Measure ℝ := volume.withDensity fun x₂ ↦ ENNReal.ofReal (p₂ x₂)
  have hprod123 : μ_y.prod (μ₁.prod μ₂) = (volume : Measure (ℝ × ℝ × ℝ)).withDensity
      fun z ↦ ENNReal.ofReal (p_y z.1 * p₁ z.2.1 * p₂ z.2.2) := by
    have hm12 : Measurable (fun x : ℝ × ℝ ↦ ENNReal.ofReal (p₁ x.1 * p₂ x.2)) :=
      ((hp1_m.comp measurable_fst).mul (hp2_m.comp measurable_snd)).ennreal_ofReal
    dsimp only [μ_y]
    rw [prod_withDensity₂ hp1_m hp2_m (fun x ↦ (hp₁ x).le),
      Measure.volume_eq_prod (α := ℝ) (β := ℝ × ℝ), prod_withDensity hpy_m.ennreal_ofReal hm12]
    congr 1; ext z; rw [mul_assoc (p_y z.1), ENNReal.ofReal_mul (hp_y z.1).le]
  have hmap_eq : ((volume : Measure (ℝ × ℝ × ℝ)).withDensity fun z ↦ ENNReal.ofReal (q z)).map
      (Prod.map F_y (Prod.map F₁ F₂)) =
      (volume : Measure (ℝ × ℝ × ℝ)).withDensity fun u ↦ ENNReal.ofReal (c u) := by
    have hmc : Measurable (fun z : ℝ × ℝ × ℝ ↦ ENNReal.ofReal (c (F_y z.1, F₁ z.2.1, F₂ z.2.2))) :=
      (hc.measurable.comp hΦ_m).ennreal_ofReal
    have hwd : (volume : Measure (ℝ × ℝ × ℝ)).withDensity (fun z ↦ ENNReal.ofReal (q z)) =
        (μ_y.prod (μ₁.prod μ₂)).withDensity
          ((fun u ↦ ENNReal.ofReal (c u)) ∘ Prod.map F_y (Prod.map F₁ F₂)) := by
      rw [hprod123]
      change _ = ((volume : Measure (ℝ × ℝ × ℝ)).withDensity
          fun z ↦ ENNReal.ofReal (p_y z.1 * p₁ z.2.1 * p₂ z.2.2)).withDensity
        fun z ↦ ENNReal.ofReal (c (F_y z.1, F₁ z.2.1, F₂ z.2.2))
      rw [← withDensity_mul _ hp_m.ennreal_ofReal hmc]
      congr 1; ext z; simp only [Pi.mul_apply, q]
      rw [ENNReal.ofReal_mul
        (mul_nonneg (mul_nonneg (hp_y z.1).le (hp₁ z.2.1).le) (hp₂ z.2.2).le)]
    rw [hwd, Measure.map_withDensity_comp hΦ_m hc.measurable.ennreal_ofReal,
      ← Measure.map_prod_map μ_y (μ₁.prod μ₂) hFy_c.measurable
        (hF₁_c.measurable.prodMap hF₂_c.measurable),
      ← Measure.map_prod_map μ₁ μ₂ hF₁_c.measurable hF₂_c.measurable, hm_y, hm_1, hm_2,
      Measure.prod_restrict, Measure.prod_restrict, ← Measure.volume_eq_prod,
      ← Measure.volume_eq_prod]
    ext s hs; rw [withDensity_apply _ hs, withDensity_apply _ hs, Measure.restrict_restrict hs]
    conv_rhs => rw [show (fun u ↦ ENNReal.ofReal (c u)) =
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1).indicator
        (fun u ↦ ENNReal.ofReal (c u)) from by
      ext u; by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 <;>
        simp [hu, hc.eq_zero_of_notMem]]
    rw [setLIntegral_indicator (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)),
      Set.inter_comm]
  have hlint_q : ∫⁻ z : ℝ × ℝ × ℝ, ENNReal.ofReal (q z) = 1 := by
    have h1 := congrArg (fun ν : Measure (ℝ × ℝ × ℝ) ↦ ν Set.univ) hmap_eq
    have _ := hc.isProbabilityMeasure_withDensity
    simpa [Measure.map_apply hΦ_m MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ]
      using h1.trans measure_univ
  have hq_one : ∫ z : ℝ × ℝ × ℝ, q z = 1 := by
    have h := congrArg ENNReal.toReal ((ofReal_integral_eq_lintegral_ofReal
      (integrable_of_lintegral_ofReal_eq_one hq_m hq_nn hlint_q)
      (Eventually.of_forall hq_nn)).trans hlint_q)
    rwa [ENNReal.toReal_ofReal (integral_nonneg hq_nn), ENNReal.toReal_one] at h
  exact ⟨isJointDensity₃_iff.mpr ⟨hq_m, hq_nn, hq_one⟩, hmap_eq⟩

private lemma copulaSlice₁_eq_one {p : ℝ × ℝ × ℝ → ℝ} (hp_m : Measurable p) (hp_nn : ∀ z, 0 ≤ p z)
    {F_a p_a F_b p_b F_c p_c : ℝ → ℝ} {c : ℝ × ℝ × ℝ → ℝ}
    (hFa : ∀ y, HasDerivAt F_a (p_a y) y) (hpa : ∀ y, 0 < p_a y)
    (hFa_r : Set.range F_a = Set.Ioo (0 : ℝ) 1)
    (hFb : ∀ x₁, HasDerivAt F_b (p_b x₁) x₁) (hpb : ∀ x₁, 0 < p_b x₁)
    (hFb_r : Set.range F_b = Set.Ioo (0 : ℝ) 1)
    (hFc : ∀ x₂, HasDerivAt F_c (p_c x₂) x₂) (hpc : ∀ x₂, 0 < p_c x₂)
    (hFc_r : Set.range F_c = Set.Ioo (0 : ℝ) 1) (hma : ∀ y, ∫ q : ℝ × ℝ, p (y, q.1, q.2) = p_a y)
    (hc_m : Measurable c) (hc_nn : ∀ u, 0 ≤ c u)
    (hc_out : ∀ u, u ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 → c u = 0)
    (hfact : ∀ y x₁ x₂, p (y, x₁, x₂) = p_a y * p_b x₁ * p_c x₂ * c (F_a y, F_b x₁, F_c x₂))
    {u₁ : ℝ} (hu₁ : u₁ ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, c (u₁, q.1, q.2) = 1 := by
  let μ_a : Measure ℝ := volume.withDensity fun y ↦ ENNReal.ofReal (p_a y)
  let μ_b : Measure ℝ := volume.withDensity fun x₁ ↦ ENNReal.ofReal (p_b x₁)
  let μ_c : Measure ℝ := volume.withDensity fun x₂ ↦ ENNReal.ofReal (p_c x₂)
  obtain ⟨_, _, _, _, _, hcdf_a, _⟩ := sklarMarginal_pushforward hFa hpa hFa_r
  obtain ⟨_, hpb_m, hFb_c, _, hm_b, _, _⟩ := sklarMarginal_pushforward hFb hpb hFb_r
  obtain ⟨_, hpc_m, hFc_c, _, hm_c, _, _⟩ := sklarMarginal_pushforward hFc hpc hFc_r
  let y := μ_a.quantile u₁
  have hy_eq : F_a y = u₁ := by rw [← hcdf_a]; exact μ_a.cdf_quantile_of_noAtoms hu₁.1 hu₁.2
  have hlint :
      ∫⁻ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (c (u₁, q.1, q.2)) = 1 := by
    rw [show volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) =
        (μ_b.prod μ_c).map (Prod.map F_b F_c) from by
      rw [← Measure.map_prod_map μ_b μ_c hFb_c.measurable hFc_c.measurable, hm_b, hm_c,
        Measure.prod_restrict, Measure.volume_eq_prod],
      lintegral_map (f := fun q : ℝ × ℝ ↦ ENNReal.ofReal (c (u₁, q.1, q.2)))
        ((hc_m.comp (by fun_prop)).ennreal_ofReal) (hFb_c.measurable.prodMap hFc_c.measurable)]
    change ∫⁻ x : ℝ × ℝ, ENNReal.ofReal (c (u₁, F_b x.1, F_c x.2)) ∂(μ_b.prod μ_c) = 1
    have hmpb : Measurable (fun x : ℝ × ℝ ↦ ENNReal.ofReal (p_b x.1 * p_c x.2)) :=
      ((hpb_m.comp measurable_fst).mul (hpc_m.comp measurable_snd)).ennreal_ofReal
    have hmc : Measurable (fun x : ℝ × ℝ ↦ ENNReal.ofReal (c (u₁, F_b x.1, F_c x.2))) :=
      (hc_m.comp (measurable_const.prodMk ((hFb_c.measurable.comp measurable_fst).prodMk
        (hFc_c.measurable.comp measurable_snd)))).ennreal_ofReal
    rw [prod_withDensity₂ hpb_m hpc_m (fun x ↦ (hpb x).le),
      lintegral_withDensity_eq_lintegral_mul _ hmpb hmc]
    have hint_p : Integrable (fun q : ℝ × ℝ ↦ p (y, q.1, q.2)) volume := by
      by_contra hni; have h0 := integral_undef hni; rw [hma y] at h0; linarith [hpa y]
    simp only [Pi.mul_apply]
    rw [show (fun x : ℝ × ℝ ↦ ENNReal.ofReal (p_b x.1 * p_c x.2) *
          ENNReal.ofReal (c (u₁, F_b x.1, F_c x.2))) =
        fun x : ℝ × ℝ ↦ (ENNReal.ofReal (p_a y))⁻¹ * ENNReal.ofReal (p (y, x.1, x.2)) from by
      ext x; rw [← ENNReal.ofReal_mul (mul_nonneg (hpb x.1).le (hpc x.2).le), ← hy_eq,
        show p_b x.1 * p_c x.2 * c (F_a y, F_b x.1, F_c x.2) = p (y, x.1, x.2) / p_a y from by
          have h := hfact y x.1 x.2; field_simp [(hpa y).ne'] at h ⊢; linarith,
        div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr (hpa y).le),
        ENNReal.ofReal_inv_of_pos (hpa y)],
      lintegral_const_mul (ENNReal.ofReal (p_a y))⁻¹ (f := fun x : ℝ × ℝ ↦
        ENNReal.ofReal (p (y, x.1, x.2))) (hp_m.comp (by fun_prop)).ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal hint_p (Eventually.of_forall fun _ ↦ hp_nn _), hma y,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (hpa y)).ne' ENNReal.ofReal_ne_top]
  have hint : Integrable (fun q : ℝ × ℝ ↦ c (u₁, q.1, q.2)) volume := by
    refine integrable_of_lintegral_ofReal_eq_one
      (hc_m.comp (measurable_const.prodMk measurable_id)) (fun q ↦ hc_nn _) ?_
    rw [← setLIntegral_eq_of_support_subset (s := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)
      fun q hq ↦ by by_contra hn; exact hq (by simp [hc_out (u₁, q.1, q.2) (by simp [hu₁, hn])]),
      hlint]
  have h := congrArg ENNReal.toReal ((ofReal_integral_eq_lintegral_ofReal
    (hint.integrableOn (s := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1))
    (Eventually.of_forall fun q ↦ hc_nn _)).trans hlint)
  rwa [ENNReal.toReal_ofReal (setIntegral_nonneg (measurableSet_Ioo.prod measurableSet_Ioo)
    fun q _ ↦ hc_nn _), ENNReal.toReal_one] at h

/-- **Sklar density extraction (`eq:sklar`)**: given a joint probability density `p` on
`ℝ × ℝ × ℝ` whose marginal densities `p_y, p₁, p₂` are everywhere positive derivatives of marginal
CDFs `F_y, F₁, F₂` onto `(0, 1)`, there exists a copula density `c` (`IsCopulaDensity₃ c`) such
that `p(y, x₁, x₂) = p_y(y) p₁(x₁) p₂(x₂) c(F_y(y), F₁(x₁), F₂(x₂))` everywhere. -/
theorem sklar_density_extraction
    {p : ℝ × ℝ × ℝ → ℝ} (hp : IsJointDensity₃ p) {F_y p_y F₁ p₁ F₂ p₂ : ℝ → ℝ}
    (hFy : ∀ y, HasDerivAt F_y (p_y y) y) (hp_y : ∀ y, 0 < p_y y)
    (hFy_range : Set.range F_y = Set.Ioo (0 : ℝ) 1)
    (hF₁ : ∀ x₁, HasDerivAt F₁ (p₁ x₁) x₁) (hp₁ : ∀ x₁, 0 < p₁ x₁)
    (hF₁_range : Set.range F₁ = Set.Ioo (0 : ℝ) 1)
    (hF₂ : ∀ x₂, HasDerivAt F₂ (p₂ x₂) x₂) (hp₂ : ∀ x₂, 0 < p₂ x₂)
    (hF₂_range : Set.range F₂ = Set.Ioo (0 : ℝ) 1)
    (hmy : ∀ y, ∫ q : ℝ × ℝ, p (y, q.1, q.2) = p_y y)
    (hm₁ : ∀ x₁, ∫ q : ℝ × ℝ, p (q.1, x₁, q.2) = p₁ x₁)
    (hm₂ : ∀ x₂, ∫ q : ℝ × ℝ, p (q.1, q.2, x₂) = p₂ x₂) :
    ∃ c : ℝ × ℝ × ℝ → ℝ, IsCopulaDensity₃ c ∧
      (∀ y x₁ x₂, p (y, x₁, x₂) = p_y y * p₁ x₁ * p₂ x₂ * c (F_y y, F₁ x₁, F₂ x₂)) ∧
      ((volume : Measure (ℝ × ℝ × ℝ)).withDensity fun z ↦ ENNReal.ofReal (p z)).map
          (Prod.map F_y (Prod.map F₁ F₂)) =
        (volume : Measure (ℝ × ℝ × ℝ)).withDensity fun u ↦ ENNReal.ofReal (c u) := by
  let μ_y : Measure ℝ := volume.withDensity fun y ↦ ENNReal.ofReal (p_y y)
  let μ₁ : Measure ℝ := volume.withDensity fun x₁ ↦ ENNReal.ofReal (p₁ x₁)
  let μ₂ : Measure ℝ := volume.withDensity fun x₂ ↦ ENNReal.ofReal (p₂ x₂)
  obtain ⟨_, hp_y_m, _, _, _, _, hq_y⟩ := sklarMarginal_pushforward hFy hp_y hFy_range
  obtain ⟨_, hp₁_m, _, _, _, _, hq₁⟩ := sklarMarginal_pushforward hF₁ hp₁ hF₁_range
  obtain ⟨_, hp₂_m, _, _, _, _, hq₂⟩ := sklarMarginal_pushforward hF₂ hp₂ hF₂_range
  let c : ℝ × ℝ × ℝ → ℝ := fun u ↦
    if u ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 then
      let y := μ_y.quantile u.1; let x₁ := μ₁.quantile u.2.1; let x₂ := μ₂.quantile u.2.2
      p (y, x₁, x₂) / (p_y y * p₁ x₁ * p₂ x₂)
    else 0
  have hc_m : Measurable c := by
    refine Measurable.ite (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))
      ?_ measurable_const
    have hm_y : Measurable (fun u : ℝ × ℝ × ℝ ↦ μ_y.quantile u.1) :=
      (Measure.measurable_quantile μ_y).comp measurable_fst
    have hm₁ : Measurable (fun u : ℝ × ℝ × ℝ ↦ μ₁.quantile u.2.1) :=
      (Measure.measurable_quantile μ₁).comp (measurable_fst.comp measurable_snd)
    have hm₂ : Measurable (fun u : ℝ × ℝ × ℝ ↦ μ₂.quantile u.2.2) :=
      (Measure.measurable_quantile μ₂).comp (measurable_snd.comp measurable_snd)
    exact (hp.measurable.comp (hm_y.prodMk (hm₁.prodMk hm₂))).div
      (((hp_y_m.comp hm_y).mul (hp₁_m.comp hm₁)).mul (hp₂_m.comp hm₂))
  have hc_nn : ∀ u, 0 ≤ c u := fun u ↦ by
    dsimp only [c]; split_ifs
    · exact div_nonneg (hp.nonneg _) (mul_nonneg (mul_nonneg (hp_y _).le (hp₁ _).le) (hp₂ _).le)
    · exact le_rfl
  have hc_out : ∀ u, u ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 → c u = 0 :=
    fun u hu ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hu h)
  have hfact : ∀ y x₁ x₂, p (y, x₁, x₂) = p_y y * p₁ x₁ * p₂ x₂ * c (F_y y, F₁ x₁, F₂ x₂) := by
    intro y x₁ x₂
    have hmem :
        (F_y y, F₁ x₁, F₂ x₂) ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 :=
      ⟨hFy_range ▸ Set.mem_range_self y, hF₁_range ▸ Set.mem_range_self x₁,
        hF₂_range ▸ Set.mem_range_self x₂⟩
    simp only [c, μ_y, μ₁, μ₂, hmem, ↓reduceIte, hq_y y, hq₁ x₁, hq₂ x₂]
    field_simp [(hp_y y).ne', (hp₁ x₁).ne', (hp₂ x₂).ne']
  have hc_dens : IsCopulaDensity₃ c :=
    ⟨hc_m, hc_nn, hc_out,
      fun _ hu₁ ↦ copulaSlice₁_eq_one hp.measurable hp.nonneg hFy hp_y hFy_range hF₁ hp₁ hF₁_range
        hF₂ hp₂ hF₂_range hmy hc_m hc_nn hc_out hfact hu₁,
      fun _ hu₂ ↦ copulaSlice₁_eq_one (p := fun z : ℝ × ℝ × ℝ ↦ p (z.2.1, z.1, z.2.2))
        (c := fun u : ℝ × ℝ × ℝ ↦ c (u.2.1, u.1, u.2.2)) (hp.measurable.comp (by fun_prop))
        (fun _ ↦ hp.nonneg _) hF₁ hp₁ hF₁_range hFy hp_y hFy_range hF₂ hp₂ hF₂_range hm₁
        (hc_m.comp (by fun_prop)) (fun _ ↦ hc_nn _)
        (fun _ hu ↦ hc_out _ (by rintro ⟨h1, h2, h3⟩; exact hu ⟨h2, h1, h3⟩))
        (fun x₁ y x₂ ↦ by dsimp only; rw [hfact y x₁ x₂]; ring) hu₂,
      fun _ hu₃ ↦ copulaSlice₁_eq_one (p := fun z : ℝ × ℝ × ℝ ↦ p (z.2.1, z.2.2, z.1))
        (c := fun u : ℝ × ℝ × ℝ ↦ c (u.2.1, u.2.2, u.1)) (hp.measurable.comp (by fun_prop))
        (fun _ ↦ hp.nonneg _) hF₂ hp₂ hF₂_range hFy hp_y hFy_range hF₁ hp₁ hF₁_range hm₂
        (hc_m.comp (by fun_prop)) (fun _ ↦ hc_nn _)
        (fun _ hu ↦ hc_out _ (by rintro ⟨h1, h2, h3⟩; exact hu ⟨h3, h1, h2⟩))
        (fun x₂ y x₁ ↦ by dsimp only; rw [hfact y x₁ x₂]; ring) hu₃⟩
  refine ⟨c, hc_dens, hfact, ?_⟩
  rw [show p = fun z ↦ p_y z.1 * p₁ z.2.1 * p₂ z.2.2 * c (F_y z.1, F₁ z.2.1, F₂ z.2.2) from
    by ext ⟨y, x₁, x₂⟩; exact hfact y x₁ x₂]
  exact (sklar_density_factorization hFy hp_y hFy_range hF₁ hp₁ hF₁_range hF₂ hp₂ hF₂_range
    hc_dens).2

end CopulaDensities

section Proposition1Invariance

private lemma isProb_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr ‹_›

private lemma map_pair_fst {α β γ α' β' γ' : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace α'] [MeasurableSpace β'] [MeasurableSpace γ']
    (μ : Measure (α × β × γ)) {f : α → α'} {g : β → β'} {h : γ → γ'}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    (μ.map (Prod.map f (Prod.map g h))).map (fun p ↦ (p.1, p.2.1)) =
      (μ.map fun p ↦ (p.1, p.2.1)).map (Prod.map f g) := by
  rw [Measure.map_map (by fun_prop) (hf.prodMap (hg.prodMap hh)),
    Measure.map_map (hf.prodMap hg) (by fun_prop)]; rfl

private lemma map_pair_snd {α β γ α' β' γ' : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace α'] [MeasurableSpace β'] [MeasurableSpace γ']
    (μ : Measure (α × β × γ)) {f : α → α'} {g : β → β'} {h : γ → γ'}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    (μ.map (Prod.map f (Prod.map g h))).map (fun p ↦ (p.1, p.2.2)) =
      (μ.map fun p ↦ (p.1, p.2.2)).map (Prod.map f h) := by
  rw [Measure.map_map (by fun_prop) (hf.prodMap (hg.prodMap hh)),
    Measure.map_map (hf.prodMap hh) (by fun_prop)]; rfl

private lemma ae_comp_eq_id_of_prod {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableEq α] [MeasurableEq β] [MeasurableEq γ]
    (ρ : Measure (α × β × γ)) {k₁ : α → α} {k₂ : β → β} {k₃ : γ → γ}
    (hk₁ : Measurable k₁) (hk₂ : Measurable k₂) (hk₃ : Measurable k₃)
    (h1 : k₁ =ᵐ[ρ.map Prod.fst] id) (h2 : k₂ =ᵐ[ρ.map fun p ↦ p.2.1] id)
    (h3 : k₃ =ᵐ[ρ.map fun p ↦ p.2.2] id) : Prod.map k₁ (Prod.map k₂ k₃) =ᵐ[ρ] id := by
  have ha := (ae_map_iff measurable_fst.aemeasurable (measurableSet_eq_fun hk₁ measurable_id)).mp h1
  have hb := (ae_map_iff (measurable_fst.comp measurable_snd).aemeasurable
    (measurableSet_eq_fun hk₂ measurable_id)).mp h2
  have hc := (ae_map_iff (measurable_snd.comp measurable_snd).aemeasurable
    (measurableSet_eq_fun hk₃ measurable_id)).mp h3
  filter_upwards [ha, hb, hc] with z hza hzb hzc; exact Prod.ext hza (Prod.ext hzb hzc)

private lemma map_pair_cancel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableEq α] [MeasurableEq β] (ρ : Measure (α × β)) {k₁ : α → α} {k₂ : β → β}
    (hk₁ : Measurable k₁) (hk₂ : Measurable k₂)
    (h1 : k₁ =ᵐ[ρ.map Prod.fst] id) (h2 : k₂ =ᵐ[ρ.map Prod.snd] id) :
    ρ.map (Prod.map k₁ k₂) = ρ := by
  have ha := (ae_map_iff measurable_fst.aemeasurable (measurableSet_eq_fun hk₁ measurable_id)).mp h1
  have hb := (ae_map_iff measurable_snd.aemeasurable (measurableSet_eq_fun hk₂ measurable_id)).mp h2
  have hab : Prod.map k₁ k₂ =ᵐ[ρ] id := by
    filter_upwards [ha, hb] with p hpa hpb; exact Prod.ext hpa hpb
  rw [Measure.map_congr hab, Measure.map_id]

private lemma condIndepProduct_prod₃' {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]
    (μ : Measure (α × β × γ)) [IsFiniteMeasure μ] {s : Set α} {t : Set β} {u : Set γ}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hu : MeasurableSet u) :
    condIndepProduct μ (s ×ˢ t ×ˢ u) = ∫⁻ z in u,
      condDistrib (fun p ↦ p.1) (fun p ↦ p.2.2) μ z s *
        condDistrib (fun p ↦ p.2.1) (fun p ↦ p.2.2) μ z t ∂(μ.map fun p ↦ p.2.2) := by
  rw [condIndepProduct_def, Measure.map_apply (by fun_prop) (hs.prod (ht.prod hu))]
  have hpre : (fun q : γ × (α × β) ↦ (q.2.1, q.2.2, q.1)) ⁻¹' (s ×ˢ t ×ˢ u) = u ×ˢ (s ×ˢ t) := by
    ext ⟨z, x, y⟩; simp only [Set.mem_preimage, Set.mem_prod]; tauto
  rw [hpre, Measure.compProd_apply (hu.prod (hs.prod ht))]
  have h_ind : ∀ z : γ, (condDistrib (fun p ↦ p.1) (fun p ↦ p.2.2) μ ×ₖ
      condDistrib (fun p ↦ p.2.1) (fun p ↦ p.2.2) μ) z (Prod.mk z ⁻¹' (u ×ˢ (s ×ˢ t))) =
      u.indicator (fun z' ↦ condDistrib (fun p ↦ p.1) (fun p ↦ p.2.2) μ z' s *
        condDistrib (fun p ↦ p.2.1) (fun p ↦ p.2.2) μ z' t) z := fun z ↦ by
    by_cases hz : z ∈ u
    · rw [show Prod.mk z ⁻¹' (u ×ˢ (s ×ˢ t)) = s ×ˢ t from by ext ⟨x, y⟩; simp [hz],
        Set.indicator_of_mem hz, Kernel.prod_apply, Measure.prod_prod]
    · rw [show Prod.mk z ⁻¹' (u ×ˢ (s ×ˢ t)) = ∅ from by ext ⟨x, y⟩; simp [hz],
        Set.indicator_of_notMem hz, measure_empty]
  simp_rw [h_ind]; exact lintegral_indicator hu _

private lemma condDistrib_map_of_ae_leftInverse {α β γ α' β' γ' X X' : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace α'] [MeasurableSpace β'] [MeasurableSpace γ']
    [MeasurableSpace X] [MeasurableSpace X']
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace X'] [Nonempty X']
    (μ : Measure (α × β × γ)) [IsProbabilityMeasure μ]
    {f₁ : α → α'} {f₂ : β → β'} {f₃ : γ → γ'} {g₃ : γ' → γ}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hf₃ : Measurable f₃) (hg₃ : Measurable g₃)
    (hgf : g₃ ∘ f₃ =ᵐ[μ.map fun p ↦ p.2.2] id) (proj : α × β × γ → X) (proj' : α' × β' × γ' → X')
    (fX : X → X') (hproj : Measurable proj) (hproj' : Measurable proj')
    (hcomm : ∀ p, proj' (Prod.map f₁ (Prod.map f₂ f₃) p) = fX (proj p)) (hfX : Measurable fX) :
    condDistrib proj' (fun p' ↦ p'.2.2) (μ.map (Prod.map f₁ (Prod.map f₂ f₃)))
      =ᵐ[(μ.map (Prod.map f₁ (Prod.map f₂ f₃))).map fun p' ↦ p'.2.2]
      ((condDistrib proj (fun p ↦ p.2.2) μ).map fX).comap g₃ hg₃ := by
  let F := Prod.map f₁ (Prod.map f₂ f₃); have hF : Measurable F := hf₁.prodMap (hf₂.prodMap hf₃)
  let μ' := μ.map F; let ν := μ.map fun p ↦ p.2.2
  have hν' : μ'.map (fun p' ↦ p'.2.2) = ν.map f₃ := by
    rw [Measure.map_map (by fun_prop) hF, Measure.map_map hf₃ (by fun_prop)]; rfl
  let η := ((condDistrib proj (fun p ↦ p.2.2) μ).map fX).comap g₃ hg₃
  refine condDistrib_ae_eq_of_measure_eq_compProd (by fun_prop) hproj'.aemeasurable ?_
  have _ : IsFiniteMeasure ((μ'.map fun p' ↦ p'.2.2).compProd η) := inferInstance
  have _ : IsFiniteMeasure (μ'.map fun p' ↦ (p'.2.2, proj' p')) := inferInstance
  refine Measure.ext_prod fun {u' s'} hu' hs' ↦ ?_
  rw [Measure.compProd_apply_prod hu' hs', hν',
    setLIntegral_map (f := fun z' ↦ η z' s') hu' (Kernel.measurable_coe η hs') hf₃]
  have h_ae : (fun z ↦ η (f₃ z) s') =ᵐ[ν.restrict (f₃ ⁻¹' u')]
      fun z ↦ condDistrib proj (fun p ↦ p.2.2) μ z (fX ⁻¹' s') := by
    filter_upwards [ae_restrict_of_ae hgf] with z hz
    simp only [η, Kernel.comap_apply, Kernel.map_apply _ hfX, Measure.map_apply hfX hs',
      Function.comp_apply, id_eq] at hz ⊢; rw [hz]
  rw [lintegral_congr_ae h_ae]
  have happ := congrArg (fun ρ : Measure (γ × X) ↦ ρ ((f₃ ⁻¹' u') ×ˢ (fX ⁻¹' s')))
    (compProd_map_condDistrib (μ := μ) (X := fun p ↦ p.2.2) (Y := proj)
      (by fun_prop) hproj.aemeasurable)
  have hmp_p' : Measurable (fun p' : α' × β' × γ' ↦ (p'.2.2, proj' p')) := by fun_prop
  rw [Measure.compProd_apply_prod (hf₃ hu') (hfX hs')] at happ
  rw [happ, Measure.map_apply (by fun_prop : Measurable fun a : α × β × γ ↦ (a.2.2, proj a))
      ((hf₃ hu').prod (hfX hs')),
    Measure.map_map hmp_p' hF, Measure.map_apply (hmp_p'.comp hF) (hu'.prod hs')]
  congr 1; ext p; simp [F, hcomm p]

private lemma condIndepProduct_map_of_ae_leftInverse {α β γ α' β' γ' : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace α'] [MeasurableSpace β'] [MeasurableSpace γ']
    [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]
    [StandardBorelSpace α'] [Nonempty α'] [StandardBorelSpace β'] [Nonempty β']
    (μ : Measure (α × β × γ)) [IsProbabilityMeasure μ]
    {f₁ : α → α'} {f₂ : β → β'} {f₃ : γ → γ'} {g₃ : γ' → γ}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hf₃ : Measurable f₃) (hg₃ : Measurable g₃)
    (hgf : g₃ ∘ f₃ =ᵐ[μ.map fun p ↦ p.2.2] id) :
    condIndepProduct (μ.map (Prod.map f₁ (Prod.map f₂ f₃))) =
      (condIndepProduct μ).map (Prod.map f₁ (Prod.map f₂ f₃)) := by
  let F := Prod.map f₁ (Prod.map f₂ f₃); have hF : Measurable F := hf₁.prodMap (hf₂.prodMap hf₃)
  let μ' := μ.map F; let ν := μ.map fun p ↦ p.2.2
  have hν' : μ'.map (fun p' ↦ p'.2.2) = ν.map f₃ := by
    rw [Measure.map_map (by fun_prop) hF, Measure.map_map hf₃ (by fun_prop)]; rfl
  let η₁ := ((condDistrib (fun p ↦ p.1) (fun p ↦ p.2.2) μ).map f₁).comap g₃ hg₃
  let η₂ := ((condDistrib (fun p ↦ p.2.1) (fun p ↦ p.2.2) μ).map f₂).comap g₃ hg₃
  have hη₁ := condDistrib_map_of_ae_leftInverse μ hf₁ hf₂ hf₃ hg₃ hgf
    (fun p ↦ p.1) (fun p' ↦ p'.1) f₁ measurable_fst measurable_fst (fun _ ↦ rfl) hf₁
  have hη₂ := condDistrib_map_of_ae_leftInverse μ hf₁ hf₂ hf₃ hg₃ hgf
    (fun p ↦ p.2.1) (fun p' ↦ p'.2.1) f₂ (measurable_fst.comp measurable_snd)
    (measurable_fst.comp measurable_snd) (fun _ ↦ rfl) hf₂
  have _ : IsFiniteMeasure (condIndepProduct μ') := inferInstance
  refine Measure.ext_prod₃_iff.mpr fun {s' t' u'} hs' ht' hu' ↦ ?_
  rw [condIndepProduct_prod₃' μ' hs' ht' hu', Measure.map_apply hF (hs'.prod (ht'.prod hu')),
    show F ⁻¹' (s' ×ˢ t' ×ˢ u') = (f₁ ⁻¹' s') ×ˢ (f₂ ⁻¹' t') ×ˢ (f₃ ⁻¹' u') from by
      ext ⟨x, y, z⟩; simp [F],
    condIndepProduct_prod₃' μ (hf₁ hs') (hf₂ ht') (hf₃ hu')]
  have hcongr : ∫⁻ z' in u', condDistrib (fun p' ↦ p'.1) (fun p' ↦ p'.2.2) μ' z' s' *
      condDistrib (fun p' ↦ p'.2.1) (fun p' ↦ p'.2.2) μ' z' t' ∂(μ'.map fun p' ↦ p'.2.2) =
      ∫⁻ z' in u', η₁ z' s' * η₂ z' t' ∂(ν.map f₃) := by
    rw [← hν']; refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hη₁, ae_restrict_of_ae hη₂] with z' hz₁ hz₂; rw [hz₁, hz₂]
  rw [hcongr, setLIntegral_map (f := fun z' ↦ η₁ z' s' * η₂ z' t') hu'
    ((Kernel.measurable_coe η₁ hs').mul (Kernel.measurable_coe η₂ ht')) hf₃]
  refine lintegral_congr_ae ?_; filter_upwards [ae_restrict_of_ae hgf] with z hz
  simp only [η₁, η₂, Kernel.comap_apply, Kernel.map_apply _ hf₁, Kernel.map_apply _ hf₂,
    Measure.map_apply hf₁ hs', Measure.map_apply hf₂ ht', Function.comp_apply, id_eq] at hz ⊢
  rw [hz]

private lemma condIndepMutualInfo_map_le_of_ae_leftInverse {α β γ α' β' γ' : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace α'] [MeasurableSpace β'] [MeasurableSpace γ']
    [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]
    [StandardBorelSpace α'] [Nonempty α'] [StandardBorelSpace β'] [Nonempty β']
    (μ : Measure (α × β × γ)) [IsProbabilityMeasure μ]
    {f₁ : α → α'} {f₂ : β → β'} {f₃ : γ → γ'} {g₃ : γ' → γ}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hf₃ : Measurable f₃) (hg₃ : Measurable g₃)
    (hgf : g₃ ∘ f₃ =ᵐ[μ.map fun p ↦ p.2.2] id) :
    condIndepMutualInfo (μ.map (Prod.map f₁ (Prod.map f₂ f₃))) ≤ condIndepMutualInfo μ := by
  have _ := isProb_map μ (hf₁.prodMap (hf₂.prodMap hf₃))
  rw [condIndepMutualInfo_def, condIndepMutualInfo_def,
    condIndepProduct_map_of_ae_leftInverse μ hf₁ hf₂ hf₃ hg₃ hgf]
  exact klDiv_map_le μ (condIndepProduct μ) (hf₁.prodMap (hf₂.prodMap hf₃))

private lemma mutualInfo_map_of_ae_inv {α β α' β' : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace α'] [MeasurableSpace β']
    [MeasurableEq α] [MeasurableEq β] (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    {f₁ : α → α'} {f₂ : β → β'} {g₁ : α' → α} {g₂ : β' → β}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hgf₁ : g₁ ∘ f₁ =ᵐ[ρ.map Prod.fst] id) (hgf₂ : g₂ ∘ f₂ =ᵐ[ρ.map Prod.snd] id) :
    mutualInfo (ρ.map (Prod.map f₁ f₂)) = mutualInfo ρ := by
  refine le_antisymm (mutualInfo_map_prodMap_le ρ hf₁ hf₂) ?_
  have hback : (ρ.map (Prod.map f₁ f₂)).map (Prod.map g₁ g₂) = ρ := by
    rw [Measure.map_map (hg₁.prodMap hg₂) (hf₁.prodMap hf₂)]
    exact map_pair_cancel ρ (hg₁.comp hf₁) (hg₂.comp hf₂) hgf₁ hgf₂
  have _ := isProb_map ρ (hf₁.prodMap hf₂)
  calc mutualInfo ρ = mutualInfo ((ρ.map (Prod.map f₁ f₂)).map (Prod.map g₁ g₂)) := by rw [hback]
    _ ≤ mutualInfo (ρ.map (Prod.map f₁ f₂)) := mutualInfo_map_prodMap_le _ hg₁ hg₂

private lemma brojaUniqueInfoOne_le_map_of_ae_inv (μ : Measure (ℝ × ℝ × ℝ))
    {f_y f₁ f₂ g_y g₁ g₂ : ℝ → ℝ}
    (hf_y : Measurable f_y) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hg_y : Measurable g_y) (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hgf_y : g_y ∘ f_y =ᵐ[μ.map Prod.fst] id) (hgf₁ : g₁ ∘ f₁ =ᵐ[μ.map fun p ↦ p.2.1] id)
    (hgf₂ : g₂ ∘ f₂ =ᵐ[μ.map fun p ↦ p.2.2] id)
    (hfg₂ : f₂ ∘ g₂ =ᵐ[(μ.map (Prod.map f_y (Prod.map f₁ f₂))).map fun p ↦ p.2.2] id) :
    brojaUniqueInfoOne (μ.map (Prod.map f_y (Prod.map f₁ f₂))) ≤ brojaUniqueInfoOne μ := by
  let Φ := Prod.map f_y (Prod.map f₁ f₂); let Ψ := Prod.map g_y (Prod.map g₁ g₂)
  have hΦ : Measurable Φ := hf_y.prodMap (hf₁.prodMap hf₂)
  have hΨ : Measurable Ψ := hg_y.prodMap (hg₁.prodMap hg₂)
  have hΦ₂ : (μ.map Φ).map (fun p ↦ p.2.2) = (μ.map fun p ↦ p.2.2).map f₂ := by
    rw [Measure.map_map (by fun_prop) hΦ, Measure.map_map hf₂ (by fun_prop)]; rfl
  refine le_brojaUniqueInfoOne fun q hq ↦ ?_
  have _ := isProbabilityMeasure_of_mem_brojaFamily hq; have hm_q := mem_brojaFamily_iff.mp hq
  have hq_mem : q.map Φ ∈ brojaFamily (μ.map Φ) := mem_brojaFamily_iff.mpr ⟨isProb_map q hΦ,
    by rw [map_pair_fst q hf_y hf₁ hf₂, map_pair_fst μ hf_y hf₁ hf₂, hm_q.2.1],
    by rw [map_pair_snd q hf_y hf₁ hf₂, map_pair_snd μ hf_y hf₁ hf₂, hm_q.2.2]⟩
  have hq2 : q.map (fun p ↦ p.2.2) = μ.map (fun p ↦ p.2.2) := by
    rw [← show (q.map fun p ↦ (p.1, p.2.2)).map Prod.snd = q.map fun p ↦ p.2.2 from by
        rw [Measure.map_map measurable_snd (by fun_prop)]; rfl, hm_q.2.2,
      Measure.map_map measurable_snd (by fun_prop)]; rfl
  have hqΦ2 : (q.map Φ).map (fun p ↦ p.2.2) = (μ.map Φ).map (fun p ↦ p.2.2) := by
    rw [Measure.map_map (by fun_prop) hΦ,
      show (fun p : ℝ × ℝ × ℝ ↦ p.2.2) ∘ Φ = f₂ ∘ (fun p ↦ p.2.2) from rfl,
      ← Measure.map_map hf₂ (by fun_prop), hq2, ← hΦ₂]
  have _ := isProb_map q hΦ
  have hq_id : (q.map Φ).map Ψ = q := by
    rw [Measure.map_map hΨ hΦ]
    refine (Measure.map_congr (ae_comp_eq_id_of_prod q (hg_y.comp hf_y) (hg₁.comp hf₁)
      (hg₂.comp hf₂) ?_ ?_ (hq2 ▸ hgf₂))).trans Measure.map_id
    · have hp : ∀ ρ : Measure (ℝ × ℝ × ℝ),
          (ρ.map fun p ↦ (p.1, p.2.1)).map Prod.fst = ρ.map Prod.fst := fun ρ ↦ by
        rw [Measure.map_map measurable_fst (by fun_prop)]; rfl
      rwa [← hp q, hm_q.2.1, hp μ]
    · have hp : ∀ ρ : Measure (ℝ × ℝ × ℝ),
          (ρ.map fun p ↦ (p.1, p.2.1)).map Prod.snd = ρ.map fun p ↦ p.2.1 := fun ρ ↦ by
        rw [Measure.map_map measurable_snd (by fun_prop)]; rfl
      rwa [← hp q, hm_q.2.1, hp μ]
  have hcmi : condIndepMutualInfo (q.map Φ) = condIndepMutualInfo q := le_antisymm
    (condIndepMutualInfo_map_le_of_ae_leftInverse q hf_y hf₁ hf₂ hg₂ (hq2 ▸ hgf₂))
    (calc condIndepMutualInfo q = condIndepMutualInfo ((q.map Φ).map Ψ) := by
            congr!; exact hq_id.symm
      _ ≤ condIndepMutualInfo (q.map Φ) :=
          condIndepMutualInfo_map_le_of_ae_leftInverse (q.map Φ) hg_y hg₁ hg₂ hf₂ (hqΦ2 ▸ hfg₂))
  simpa [hcmi] using brojaUniqueInfoOne_le hq_mem

private lemma brojaUniqueInfoOne_map_of_ae_inv (μ : Measure (ℝ × ℝ × ℝ))
    {f_y f₁ f₂ g_y g₁ g₂ : ℝ → ℝ}
    (hf_y : Measurable f_y) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hg_y : Measurable g_y) (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hgf_y : g_y ∘ f_y =ᵐ[μ.map Prod.fst] id) (hgf₁ : g₁ ∘ f₁ =ᵐ[μ.map fun p ↦ p.2.1] id)
    (hgf₂ : g₂ ∘ f₂ =ᵐ[μ.map fun p ↦ p.2.2] id)
    (hfg_y : f_y ∘ g_y =ᵐ[(μ.map (Prod.map f_y (Prod.map f₁ f₂))).map Prod.fst] id)
    (hfg₁ : f₁ ∘ g₁ =ᵐ[(μ.map (Prod.map f_y (Prod.map f₁ f₂))).map fun p ↦ p.2.1] id)
    (hfg₂ : f₂ ∘ g₂ =ᵐ[(μ.map (Prod.map f_y (Prod.map f₁ f₂))).map fun p ↦ p.2.2] id) :
    brojaUniqueInfoOne (μ.map (Prod.map f_y (Prod.map f₁ f₂))) = brojaUniqueInfoOne μ := by
  let Φ := Prod.map f_y (Prod.map f₁ f₂); let Ψ := Prod.map g_y (Prod.map g₁ g₂)
  have hback : (μ.map Φ).map Ψ = μ := by
    rw [Measure.map_map (hg_y.prodMap (hg₁.prodMap hg₂)) (hf_y.prodMap (hf₁.prodMap hf₂))]
    exact (Measure.map_congr (ae_comp_eq_id_of_prod μ (hg_y.comp hf_y) (hg₁.comp hf₁)
      (hg₂.comp hf₂) hgf_y hgf₁ hgf₂)).trans Measure.map_id
  refine le_antisymm
    (brojaUniqueInfoOne_le_map_of_ae_inv μ hf_y hf₁ hf₂ hg_y hg₁ hg₂ hgf_y hgf₁ hgf₂ hfg₂) ?_
  have hrev := brojaUniqueInfoOne_le_map_of_ae_inv (μ.map Φ) hg_y hg₁ hg₂ hf_y hf₁ hf₂
    hfg_y hfg₁ hfg₂ (by rw [hback]; exact hgf₂)
  rwa [hback] at hrev

private lemma broja_derived_map_of_ae_inv (μ : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure μ]
    {f_y f₁ f₂ g_y g₁ g₂ : ℝ → ℝ}
    (hf_y : Measurable f_y) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hg_y : Measurable g_y) (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hgf_y : g_y ∘ f_y =ᵐ[μ.map Prod.fst] id) (hgf₁ : g₁ ∘ f₁ =ᵐ[μ.map fun p ↦ p.2.1] id)
    (hgf₂ : g₂ ∘ f₂ =ᵐ[μ.map fun p ↦ p.2.2] id)
    (hU1 : brojaUniqueInfoOne (μ.map (Prod.map f_y (Prod.map f₁ f₂))) = brojaUniqueInfoOne μ)
    (hU2 : brojaUniqueInfoTwo (μ.map (Prod.map f_y (Prod.map f₁ f₂))) = brojaUniqueInfoTwo μ) :
    brojaRedundantInfo (μ.map (Prod.map f_y (Prod.map f₁ f₂))) = brojaRedundantInfo μ ∧
    brojaSynergisticInfo (μ.map (Prod.map f_y (Prod.map f₁ f₂))) = brojaSynergisticInfo μ ∧
    brojaCoInfo (μ.map (Prod.map f_y (Prod.map f₁ f₂))) = brojaCoInfo μ := by
  have _ := isProb_map μ (by fun_prop : Measurable fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.1))
  have _ := isProb_map μ (by fun_prop : Measurable fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.2))
  have h12 : (Prod.map g₁ g₂) ∘ (Prod.map f₁ f₂) =ᵐ[μ.map Prod.snd] id := by
    have ha := (ae_map_iff measurable_fst.aemeasurable
      (measurableSet_eq_fun (hg₁.comp hf₁) measurable_id)).mp
      (by rw [Measure.map_map measurable_fst measurable_snd]; exact hgf₁)
    have hb := (ae_map_iff measurable_snd.aemeasurable
      (measurableSet_eq_fun (hg₂.comp hf₂) measurable_id)).mp
      (by rw [Measure.map_map measurable_snd measurable_snd]; exact hgf₂)
    filter_upwards [ha, hb] with p hpa hpb; exact Prod.ext hpa hpb
  have hI := mutualInfo_map_of_ae_inv μ hf_y (hf₁.prodMap hf₂) hg_y (hg₁.prodMap hg₂) hgf_y h12
  have hI1 : mutualInfo ((μ.map (Prod.map f_y (Prod.map f₁ f₂))).map fun p ↦ (p.1, p.2.1)) =
      mutualInfo (μ.map fun p ↦ (p.1, p.2.1)) := by
    rw [map_pair_fst μ hf_y hf₁ hf₂]; exact mutualInfo_map_of_ae_inv _ hf_y hf₁ hg_y hg₁
      (by rw [Measure.map_map measurable_fst (by fun_prop)]; exact hgf_y)
      (by rw [Measure.map_map measurable_snd (by fun_prop)]; exact hgf₁)
  have hI2 : mutualInfo ((μ.map (Prod.map f_y (Prod.map f₁ f₂))).map fun p ↦ (p.1, p.2.2)) =
      mutualInfo (μ.map fun p ↦ (p.1, p.2.2)) := by
    rw [map_pair_snd μ hf_y hf₁ hf₂]; exact mutualInfo_map_of_ae_inv _ hf_y hf₂ hg_y hg₂
      (by rw [Measure.map_map measurable_fst (by fun_prop)]; exact hgf_y)
      (by rw [Measure.map_map measurable_snd (by fun_prop)]; exact hgf₂)
  have hR : brojaRedundantInfo (μ.map (Prod.map f_y (Prod.map f₁ f₂))) = brojaRedundantInfo μ := by
    rw [brojaRedundantInfo_def, brojaRedundantInfo_def, hI1, hU1]
  refine ⟨hR, ?_, ?_⟩
  · rw [brojaSynergisticInfo_def, brojaSynergisticInfo_def, hI, hU1, hU2, hR]
  · rw [brojaCoInfo_def, brojaCoInfo_def, hI, hI1, hI2]

private theorem strictMonoEmb {f : ℝ → ℝ} (hf : StrictMono f) : MeasurableEmbedding f :=
  hf.monotone.measurable.measurableEmbedding hf.injective

private lemma ae_comp_invFun_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableEq β] [Nonempty α] (ν : Measure α) {f : α → β} (e : MeasurableEmbedding f) :
    f ∘ e.invFun =ᵐ[ν.map f] id := by
  refine ae_iff.mpr ?_; change (ν.map f) {b | (f ∘ e.invFun) b = id b}ᶜ = 0
  rw [Measure.map_apply e.measurable (measurableSet_eq_fun (e.measurable.comp e.measurable_invFun)
    measurable_id).compl, show f ⁻¹' {b | (f ∘ e.invFun) b = id b}ᶜ = ∅ from by
      ext a; simp [e.leftInverse_invFun a], measure_empty]

private lemma map_strictMono_proj {μ : Measure (ℝ × ℝ × ℝ)} {φ_y φ₁ φ₂ : ℝ → ℝ}
    (hφ_y : StrictMono φ_y) (hφ₁ : StrictMono φ₁) (hφ₂ : StrictMono φ₂) :
    ((μ.map (Prod.map φ_y (Prod.map φ₁ φ₂))).map Prod.fst = (μ.map Prod.fst).map φ_y) ∧
    ((μ.map (Prod.map φ_y (Prod.map φ₁ φ₂))).map (fun p ↦ p.2.1) =
      (μ.map fun p ↦ p.2.1).map φ₁) ∧
    ((μ.map (Prod.map φ_y (Prod.map φ₁ φ₂))).map (fun p ↦ p.2.2) =
      (μ.map fun p ↦ p.2.2).map φ₂) := by
  have hy := hφ_y.monotone.measurable; have h1 := hφ₁.monotone.measurable
  have h2 := hφ₂.monotone.measurable; have hΦ := hy.prodMap (h1.prodMap h2)
  refine ⟨?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hΦ, Measure.map_map hy measurable_fst]; rfl
  · rw [Measure.map_map (by fun_prop) hΦ, Measure.map_map h1 (by fun_prop)]; rfl
  · rw [Measure.map_map (by fun_prop) hΦ, Measure.map_map h2 (by fun_prop)]; rfl

/-- **Proposition 1 (`brojaUniqueInfoOne`)**: `U₁` is invariant under strictly monotone maps. -/
theorem brojaUniqueInfoOne_map_strictMono (μ : Measure (ℝ × ℝ × ℝ)) {φ_y φ₁ φ₂ : ℝ → ℝ}
    (hφ_y : StrictMono φ_y) (hφ₁ : StrictMono φ₁) (hφ₂ : StrictMono φ₂) :
    brojaUniqueInfoOne (μ.map (Prod.map φ_y (Prod.map φ₁ φ₂))) = brojaUniqueInfoOne μ := by
  have ey := strictMonoEmb hφ_y; have e₁ := strictMonoEmb hφ₁; have e₂ := strictMonoEmb hφ₂
  obtain ⟨hp0, hp1, hp2⟩ := map_strictMono_proj (μ := μ) hφ_y hφ₁ hφ₂
  exact brojaUniqueInfoOne_map_of_ae_inv μ ey.measurable e₁.measurable e₂.measurable
    ey.measurable_invFun e₁.measurable_invFun e₂.measurable_invFun
    (Eventually.of_forall ey.leftInverse_invFun) (Eventually.of_forall e₁.leftInverse_invFun)
    (Eventually.of_forall e₂.leftInverse_invFun) (hp0 ▸ ae_comp_invFun_map (μ.map Prod.fst) ey)
    (hp1 ▸ ae_comp_invFun_map (μ.map fun p ↦ p.2.1) e₁)
    (hp2 ▸ ae_comp_invFun_map (μ.map fun p ↦ p.2.2) e₂)

/-- **Proposition 1 (`brojaUniqueInfoTwo`)**: `U₂` is invariant under strictly monotone maps. -/
theorem brojaUniqueInfoTwo_map_strictMono (μ : Measure (ℝ × ℝ × ℝ)) {φ_y φ₁ φ₂ : ℝ → ℝ}
    (hφ_y : StrictMono φ_y) (hφ₁ : StrictMono φ₁) (hφ₂ : StrictMono φ₂) :
    brojaUniqueInfoTwo (μ.map (Prod.map φ_y (Prod.map φ₁ φ₂))) = brojaUniqueInfoTwo μ := by
  rw [brojaUniqueInfoTwo_eq_brojaUniqueInfoOne_map_swapSourcesEquiv,
    brojaUniqueInfoTwo_eq_brojaUniqueInfoOne_map_swapSourcesEquiv]
  have hΦ := hφ_y.monotone.measurable.prodMap
    (hφ₁.monotone.measurable.prodMap hφ₂.monotone.measurable)
  have hΨ := hφ_y.monotone.measurable.prodMap
    (hφ₂.monotone.measurable.prodMap hφ₁.monotone.measurable)
  have hcomm : (μ.map (Prod.map φ_y (Prod.map φ₁ φ₂))).map (swapSourcesEquiv ℝ ℝ ℝ) =
      (μ.map (swapSourcesEquiv ℝ ℝ ℝ)).map (Prod.map φ_y (Prod.map φ₂ φ₁)) := by
    rw [Measure.map_map (swapSourcesEquiv ℝ ℝ ℝ).measurable hΦ,
      Measure.map_map hΨ (swapSourcesEquiv ℝ ℝ ℝ).measurable]
    congr 1; funext ⟨y, x₁, x₂⟩; simp [swapSourcesEquiv_apply]
  rw [hcomm]; exact brojaUniqueInfoOne_map_strictMono _ hφ_y hφ₂ hφ₁

private lemma broja_derived_map_strictMono (μ : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure μ]
    {φ_y φ₁ φ₂ : ℝ → ℝ} (hφ_y : StrictMono φ_y) (hφ₁ : StrictMono φ₁) (hφ₂ : StrictMono φ₂) :
    brojaRedundantInfo (μ.map (Prod.map φ_y (Prod.map φ₁ φ₂))) = brojaRedundantInfo μ ∧
    brojaSynergisticInfo (μ.map (Prod.map φ_y (Prod.map φ₁ φ₂))) = brojaSynergisticInfo μ ∧
    brojaCoInfo (μ.map (Prod.map φ_y (Prod.map φ₁ φ₂))) = brojaCoInfo μ :=
  let ey := strictMonoEmb hφ_y; let e₁ := strictMonoEmb hφ₁; let e₂ := strictMonoEmb hφ₂
  broja_derived_map_of_ae_inv μ ey.measurable e₁.measurable e₂.measurable
    ey.measurable_invFun e₁.measurable_invFun e₂.measurable_invFun
    (Eventually.of_forall ey.leftInverse_invFun) (Eventually.of_forall e₁.leftInverse_invFun)
    (Eventually.of_forall e₂.leftInverse_invFun)
    (brojaUniqueInfoOne_map_strictMono μ hφ_y hφ₁ hφ₂)
    (brojaUniqueInfoTwo_map_strictMono μ hφ_y hφ₁ hφ₂)

/-- **Proposition 1 (`brojaRedundantInfo`)**: `R` is invariant under strictly monotone maps. -/
theorem brojaRedundantInfo_map_strictMono (μ : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure μ]
    {φ_y φ₁ φ₂ : ℝ → ℝ} (hφ_y : StrictMono φ_y) (hφ₁ : StrictMono φ₁) (hφ₂ : StrictMono φ₂) :
    brojaRedundantInfo (μ.map (Prod.map φ_y (Prod.map φ₁ φ₂))) = brojaRedundantInfo μ :=
  (broja_derived_map_strictMono μ hφ_y hφ₁ hφ₂).1

/-- **Proposition 1 (`brojaSynergisticInfo`)**: `S` is invariant under strictly monotone maps. -/
theorem brojaSynergisticInfo_map_strictMono (μ : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure μ]
    {φ_y φ₁ φ₂ : ℝ → ℝ} (hφ_y : StrictMono φ_y) (hφ₁ : StrictMono φ₁) (hφ₂ : StrictMono φ₂) :
    brojaSynergisticInfo (μ.map (Prod.map φ_y (Prod.map φ₁ φ₂))) = brojaSynergisticInfo μ :=
  (broja_derived_map_strictMono μ hφ_y hφ₁ hφ₂).2.1

/-- **Proposition 1 (`brojaCoInfo`)**: `Δ` is invariant under strictly monotone maps. -/
theorem brojaCoInfo_map_strictMono (μ : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure μ]
    {φ_y φ₁ φ₂ : ℝ → ℝ} (hφ_y : StrictMono φ_y) (hφ₁ : StrictMono φ₁) (hφ₂ : StrictMono φ₂) :
    brojaCoInfo (μ.map (Prod.map φ_y (Prod.map φ₁ φ₂))) = brojaCoInfo μ :=
  (broja_derived_map_strictMono μ hφ_y hφ₁ hφ₂).2.2

/-- The probability-integral (grade) transformation `(y, x₁, x₂) ↦ (F_y(y), F₁(x₁), F₂(x₂))`. -/
noncomputable def gradeMap (μ : Measure (ℝ × ℝ × ℝ)) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  fun z ↦ (cdf (μ.map Prod.fst) z.1, cdf (μ.map fun p ↦ p.2.1) z.2.1,
    cdf (μ.map fun p ↦ p.2.2) z.2.2)

theorem gradeMap_def (μ : Measure (ℝ × ℝ × ℝ)) :
    gradeMap μ = fun z ↦ (cdf (μ.map Prod.fst) z.1, cdf (μ.map fun p ↦ p.2.1) z.2.1,
      cdf (μ.map fun p ↦ p.2.2) z.2.2) := (rfl)

@[simp, grind =]
theorem gradeMap_apply (μ : Measure (ℝ × ℝ × ℝ)) (z : ℝ × ℝ × ℝ) :
    gradeMap μ z = (cdf (μ.map Prod.fst) z.1, cdf (μ.map fun p ↦ p.2.1) z.2.1,
      cdf (μ.map fun p ↦ p.2.2) z.2.2) := (rfl)

theorem measurable_gradeMap (μ : Measure (ℝ × ℝ × ℝ)) : Measurable (gradeMap μ) :=
  (monotone_cdf _).measurable.prodMap
    ((monotone_cdf _).measurable.prodMap (monotone_cdf _).measurable)

/-- Canonical identification of `ℝ × ℝ × ℝ` with `Fin 3 → ℝ`. -/
def tripleToFin (z : ℝ × ℝ × ℝ) : Fin 3 → ℝ := ![z.1, z.2.1, z.2.2]

theorem tripleToFin_def : tripleToFin = fun z : ℝ × ℝ × ℝ ↦ ![z.1, z.2.1, z.2.2] := (rfl)

@[simp, grind =]
theorem tripleToFin_apply (z : ℝ × ℝ × ℝ) : tripleToFin z = ![z.1, z.2.1, z.2.2] := (rfl)

theorem measurable_tripleToFin : Measurable tripleToFin :=
  measurable_pi_iff.mpr fun i ↦ by rw [tripleToFin_def]; fin_cases i <;> dsimp <;> fun_prop

/-- Pushing `μ` forward to `Fin 3 → ℝ` preserves atomless univariate marginals. -/
theorem nullSingletonClass_map_tripleToFin (μ : Measure (ℝ × ℝ × ℝ))
    [h0 : NullSingletonClass (μ.map Prod.fst)] [h1 : NullSingletonClass (μ.map fun p ↦ p.2.1)]
    [h2 : NullSingletonClass (μ.map fun p ↦ p.2.2)] (i : Fin 3) :
    NullSingletonClass ((μ.map tripleToFin).map fun x ↦ x i) := by
  fin_cases i <;> dsimp
  · rwa [Measure.map_map (measurable_pi_apply 0) measurable_tripleToFin]
  · rwa [Measure.map_map (measurable_pi_apply 1) measurable_tripleToFin]
  · rwa [Measure.map_map (measurable_pi_apply 2) measurable_tripleToFin]

section GradePushforward

variable (μ : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure μ]
  [NullSingletonClass (μ.map Prod.fst)] [NullSingletonClass (μ.map fun p ↦ p.2.1)]
  [NullSingletonClass (μ.map fun p ↦ p.2.2)]

/-- The trivariate Sklar copula of a probability measure on `ℝ × ℝ × ℝ` with atomless marginals. -/
noncomputable def sklarCopula₃ : MultivariateCopula 3 :=
  @multivariateSklarCopula 3 (μ.map tripleToFin)
    ((Measure.isProbabilityMeasure_map_iff measurable_tripleToFin.aemeasurable).mpr inferInstance)
    (nullSingletonClass_map_tripleToFin μ)

theorem sklarCopula₃_def :
    sklarCopula₃ μ = @multivariateSklarCopula 3 (μ.map tripleToFin)
      ((Measure.isProbabilityMeasure_map_iff measurable_tripleToFin.aemeasurable).mpr inferInstance)
      (nullSingletonClass_map_tripleToFin μ) := (rfl)

/-- **Grade pushforward equals the Sklar copula measure**: pushing `μ` along `gradeMap μ`
produces the measure of its multivariate Sklar copula `sklarCopula₃ μ`. -/
theorem map_grade_eq : (μ.map (gradeMap μ)).map tripleToFin = (sklarCopula₃ μ).measure := by
  let π := μ.map tripleToFin
  let F : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun z i ↦ cdf (π.map fun w ↦ w i) (z i)
  have hF : Measurable F :=
    measurable_pi_iff.mpr fun i ↦ (monotone_cdf _).measurable.comp (measurable_pi_apply i)
  have _ := isProb_map μ measurable_tripleToFin
  have _ := isProb_map μ (measurable_tripleToFin.comp (measurable_gradeMap μ))
  have hpi0 : π.map (fun w ↦ w 0) = μ.map Prod.fst := by
    rw [Measure.map_map (measurable_pi_apply 0) measurable_tripleToFin]; rfl
  have hpi1 : π.map (fun w ↦ w 1) = μ.map (fun p ↦ p.2.1) := by
    rw [Measure.map_map (measurable_pi_apply 1) measurable_tripleToFin]; rfl
  have hpi2 : π.map (fun w ↦ w 2) = μ.map (fun p ↦ p.2.2) := by
    rw [Measure.map_map (measurable_pi_apply 2) measurable_tripleToFin]; rfl
  have hmap_comp : (μ.map (gradeMap μ)).map tripleToFin = π.map F := by
    rw [Measure.map_map measurable_tripleToFin (measurable_gradeMap μ),
      Measure.map_map hF measurable_tripleToFin]
    congr 1; funext ⟨y, x₁, x₂⟩; ext i; fin_cases i <;> simp [F, hpi0, hpi1, hpi2]
  rw [sklarCopula₃_def, MultivariateCopula.eq_measure_iff_forall_Iic]
  intro x; rw [hmap_comp, map_measureReal_apply hF measurableSet_Iic]
  by_cases hneg : ∃ i : Fin 3, x i < 0
  · obtain ⟨i, hi⟩ := hneg
    have hemp : F ⁻¹' Set.Iic x = ∅ := by
      ext z; simp only [Set.mem_preimage, Set.mem_Iic, Pi.le_def, Set.mem_empty_iff_false,
        iff_false, not_forall]
      exact ⟨i, not_le_of_gt (lt_of_lt_of_le hi (cdf_nonneg _ _))⟩
    rw [hemp, measureReal_empty]; symm
    have hmc := (@multivariateSklarCopula 3 π _
      (nullSingletonClass_map_tripleToFin μ)).isMultivariateCopula
    exact (isMultivariateCopula_iff.mp hmc).1 _ ⟨i, Set.projIcc_of_le_left zero_le_one hi.le⟩
  · push Not at hneg
    have hpre : F ⁻¹' Set.Iic x = {z : Fin 3 → ℝ | ∀ i : Fin 3,
        cdfUnit (π.map fun w ↦ w i) (z i) ≤ Set.projIcc (0 : ℝ) 1 zero_le_one (x i)} := by
      ext z; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
      refine forall_congr' fun i ↦ ?_
      rw [← Subtype.coe_le_coe, coe_cdfUnit, Set.coe_projIcc]
      by_cases hx1 : x i ≤ 1
      · rw [min_eq_right hx1, max_eq_right (hneg i)]
      · have hle1 : 1 ≤ x i := le_of_not_ge hx1
        rw [min_eq_left hle1, max_eq_right zero_le_one]
        exact iff_of_true ((cdf_le_one _ _).trans hle1) (cdf_le_one _ _)
    rw [hpre]; exact (@multivariateSklarCopula_apply 3 π _ (nullSingletonClass_map_tripleToFin μ)
      (fun i ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (x i))).symm

private lemma map_grade_marginals :
    ((μ.map (gradeMap μ)).map Prod.fst = volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
    ((μ.map (gradeMap μ)).map (fun p ↦ p.2.1) = volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
    ((μ.map (gradeMap μ)).map (fun p ↦ p.2.2) = volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [Measure.map_map (by fun_prop) (measurable_gradeMap μ), gradeMap_def]
    first
    | rw [show Prod.fst ∘ _ = cdf (μ.map Prod.fst) ∘ Prod.fst from rfl,
        ← Measure.map_map (monotone_cdf _).measurable measurable_fst]
    | rw [show (fun p : ℝ × ℝ × ℝ ↦ p.2.1) ∘ _ =
          cdf (μ.map fun p ↦ p.2.1) ∘ (fun p ↦ p.2.1) from rfl,
        ← Measure.map_map (monotone_cdf _).measurable (by fun_prop)]
    | rw [show (fun p : ℝ × ℝ × ℝ ↦ p.2.2) ∘ _ =
          cdf (μ.map fun p ↦ p.2.2) ∘ (fun p ↦ p.2.2) from rfl,
        ← Measure.map_map (monotone_cdf _).measurable (by fun_prop)]
    exact Measure.cdf_map_eq_volume_restrict _

theorem ae_mem_Ioo_map_grade : ∀ᵐ u ∂(μ.map (gradeMap μ)),
    u ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨hm0, hm1, hm2⟩ := map_grade_marginals μ
  have hae0 := (ae_map_iff measurable_fst.aemeasurable measurableSet_Ioo).mp
    (hm0 ▸ unitUniformMeasure_def ▸ ae_mem_Ioo_unitUniformMeasure)
  have hae1 := (ae_map_iff (by fun_prop : Measurable fun p : ℝ × ℝ × ℝ ↦ p.2.1).aemeasurable
    measurableSet_Ioo).mp (hm1 ▸ unitUniformMeasure_def ▸ ae_mem_Ioo_unitUniformMeasure)
  have hae2 := (ae_map_iff (by fun_prop : Measurable fun p : ℝ × ℝ × ℝ ↦ p.2.2).aemeasurable
    measurableSet_Ioo).mp (hm2 ▸ unitUniformMeasure_def ▸ ae_mem_Ioo_unitUniformMeasure)
  filter_upwards [hae0, hae1, hae2] with u h0 h1 h2; exact ⟨h0, h1, h2⟩

/-- Conditional mutual information `I_μ(Y : X₁ | X₂)` is preserved by `gradeMap μ`. -/
theorem condIndepMutualInfo_map_grade :
    let _ : IsProbabilityMeasure (μ.map (gradeMap μ)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_gradeMap μ).aemeasurable).mpr inferInstance
    condIndepMutualInfo (μ.map (gradeMap μ)) = condIndepMutualInfo μ := by
  intro _; let μ_y := μ.map Prod.fst; let μ₁ := μ.map fun p ↦ p.2.1
  let μ₂ := μ.map fun p ↦ p.2.2; let Ψ := Prod.map μ_y.quantile (Prod.map μ₁.quantile μ₂.quantile)
  obtain ⟨_, _, hm2⟩ := map_grade_marginals μ
  refine le_antisymm
    (condIndepMutualInfo_map_le_of_ae_leftInverse μ (monotone_cdf _).measurable
      (monotone_cdf _).measurable (monotone_cdf _).measurable
      (Measure.measurable_quantile μ₂) (Measure.quantile_cdf_ae μ₂)) ?_
  have hback : (μ.map (gradeMap μ)).map Ψ = μ := by
    rw [Measure.map_map ((Measure.measurable_quantile μ_y).prodMap
      ((Measure.measurable_quantile μ₁).prodMap (Measure.measurable_quantile μ₂)))
      (measurable_gradeMap μ)]
    exact (Measure.map_congr (ae_comp_eq_id_of_prod μ
      ((Measure.measurable_quantile μ_y).comp (monotone_cdf _).measurable)
      ((Measure.measurable_quantile μ₁).comp (monotone_cdf _).measurable)
      ((Measure.measurable_quantile μ₂).comp (monotone_cdf _).measurable)
      (Measure.quantile_cdf_ae μ_y) (Measure.quantile_cdf_ae μ₁)
      (Measure.quantile_cdf_ae μ₂))).trans Measure.map_id
  calc condIndepMutualInfo μ
      = condIndepMutualInfo ((μ.map (gradeMap μ)).map Ψ) := by congr!; exact hback.symm
    _ ≤ condIndepMutualInfo (μ.map (gradeMap μ)) :=
        condIndepMutualInfo_map_le_of_ae_leftInverse (μ.map (gradeMap μ))
          (Measure.measurable_quantile μ_y) (Measure.measurable_quantile μ₁)
          (Measure.measurable_quantile μ₂) (monotone_cdf _).measurable
          (hm2 ▸ Measure.cdf_quantile_ae μ₂)

/-- **Proposition 1 (`brojaUniqueInfoOne_map_grade`)**: `U₁` is preserved by `gradeMap μ`. -/
theorem brojaUniqueInfoOne_map_grade :
    brojaUniqueInfoOne (μ.map (gradeMap μ)) = brojaUniqueInfoOne μ := by
  let μ_y := μ.map Prod.fst; let μ₁ := μ.map fun p ↦ p.2.1; let μ₂ := μ.map fun p ↦ p.2.2
  obtain ⟨hm0, hm1, hm2⟩ := map_grade_marginals μ; rw [gradeMap_def] at hm0 hm1 hm2 ⊢
  exact brojaUniqueInfoOne_map_of_ae_inv μ (monotone_cdf _).measurable (monotone_cdf _).measurable
    (monotone_cdf _).measurable (Measure.measurable_quantile μ_y)
    (Measure.measurable_quantile μ₁) (Measure.measurable_quantile μ₂)
    (Measure.quantile_cdf_ae μ_y) (Measure.quantile_cdf_ae μ₁) (Measure.quantile_cdf_ae μ₂)
    (hm0 ▸ Measure.cdf_quantile_ae μ_y) (hm1 ▸ Measure.cdf_quantile_ae μ₁)
    (hm2 ▸ Measure.cdf_quantile_ae μ₂)

/-- **Proposition 1 (`brojaUniqueInfoTwo_map_grade`)**: `U₂` is preserved by `gradeMap μ`. -/
theorem brojaUniqueInfoTwo_map_grade :
    brojaUniqueInfoTwo (μ.map (gradeMap μ)) = brojaUniqueInfoTwo μ := by
  rw [brojaUniqueInfoTwo_eq_brojaUniqueInfoOne_map_swapSourcesEquiv,
    brojaUniqueInfoTwo_eq_brojaUniqueInfoOne_map_swapSourcesEquiv]
  let sw := swapSourcesEquiv ℝ ℝ ℝ
  have hfst : (μ.map sw).map Prod.fst = μ.map Prod.fst := by
    rw [Measure.map_map measurable_fst sw.measurable]; congr 1; funext ⟨y, x₁, x₂⟩; simp [sw]
  have hsnd1 : (μ.map sw).map (fun p ↦ p.2.1) = μ.map (fun p ↦ p.2.2) := by
    rw [Measure.map_map (by fun_prop) sw.measurable]; congr 1; funext ⟨y, x₁, x₂⟩; simp [sw]
  have hsnd2 : (μ.map sw).map (fun p ↦ p.2.2) = μ.map (fun p ↦ p.2.1) := by
    rw [Measure.map_map (by fun_prop) sw.measurable]; congr 1; funext ⟨y, x₁, x₂⟩; simp [sw]
  have hcomm : (μ.map (gradeMap μ)).map sw = (μ.map sw).map (gradeMap (μ.map sw)) := by
    rw [Measure.map_map sw.measurable (measurable_gradeMap μ),
      Measure.map_map (measurable_gradeMap _) sw.measurable]
    congr 1; funext ⟨y, x₁, x₂⟩; simp [sw, gradeMap_def, hfst, hsnd1, hsnd2]
  have _ : IsProbabilityMeasure (μ.map sw) := isProb_map μ sw.measurable
  have _ : NullSingletonClass ((μ.map sw).map Prod.fst) := by rwa [hfst]
  have _ : NullSingletonClass ((μ.map sw).map fun p ↦ p.2.1) := by rwa [hsnd1]
  have _ : NullSingletonClass ((μ.map sw).map fun p ↦ p.2.2) := by rwa [hsnd2]
  rw [hcomm]; exact brojaUniqueInfoOne_map_grade (μ.map sw)

private lemma broja_derived_map_grade :
    brojaRedundantInfo (μ.map (gradeMap μ)) = brojaRedundantInfo μ ∧
    brojaSynergisticInfo (μ.map (gradeMap μ)) = brojaSynergisticInfo μ ∧
    brojaCoInfo (μ.map (gradeMap μ)) = brojaCoInfo μ := by
  let μ_y := μ.map Prod.fst; let μ₁ := μ.map fun p ↦ p.2.1; let μ₂ := μ.map fun p ↦ p.2.2
  rw [gradeMap_def]
  exact broja_derived_map_of_ae_inv μ (monotone_cdf _).measurable (monotone_cdf _).measurable
    (monotone_cdf _).measurable (Measure.measurable_quantile μ_y)
    (Measure.measurable_quantile μ₁) (Measure.measurable_quantile μ₂)
    (Measure.quantile_cdf_ae μ_y) (Measure.quantile_cdf_ae μ₁) (Measure.quantile_cdf_ae μ₂)
    (brojaUniqueInfoOne_map_grade μ) (brojaUniqueInfoTwo_map_grade μ)

/-- **Proposition 1 (`brojaRedundantInfo_map_grade`)**: `R` is preserved by `gradeMap μ`. -/
theorem brojaRedundantInfo_map_grade :
    brojaRedundantInfo (μ.map (gradeMap μ)) = brojaRedundantInfo μ :=
  (broja_derived_map_grade μ).1

/-- **Proposition 1 (`brojaSynergisticInfo_map_grade`)**: `S` is preserved by `gradeMap μ`. -/
theorem brojaSynergisticInfo_map_grade :
    brojaSynergisticInfo (μ.map (gradeMap μ)) = brojaSynergisticInfo μ :=
  (broja_derived_map_grade μ).2.1

/-- **Proposition 1 (`brojaCoInfo_map_grade`)**: `Δ` is preserved by `gradeMap μ`. -/
theorem brojaCoInfo_map_grade : brojaCoInfo (μ.map (gradeMap μ)) = brojaCoInfo μ :=
  (broja_derived_map_grade μ).2.2

end GradePushforward

section SklarEq

variable (μ ν : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [NullSingletonClass (μ.map Prod.fst)] [NullSingletonClass (μ.map fun p ↦ p.2.1)]
  [NullSingletonClass (μ.map fun p ↦ p.2.2)] [NullSingletonClass (ν.map Prod.fst)]
  [NullSingletonClass (ν.map fun p ↦ p.2.1)] [NullSingletonClass (ν.map fun p ↦ p.2.2)]

private lemma map_grade_eq_of_sklarCopula_eq (hcop : sklarCopula₃ μ = sklarCopula₃ ν) :
    μ.map (gradeMap μ) = ν.map (gradeMap ν) := by
  let fromFin : (Fin 3 → ℝ) → ℝ × ℝ × ℝ := fun x ↦ (x 0, x 1, x 2)
  have hfrom : Measurable fromFin :=
    (measurable_pi_apply 0).prodMk ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2))
  have hid : fromFin ∘ tripleToFin = id := by ext ⟨y, x₁, x₂⟩ <;> rfl
  have h := congrArg (Measure.map fromFin) ((map_grade_eq μ).trans
    ((congrArg MultivariateCopula.measure hcop).trans (map_grade_eq ν).symm))
  rwa [Measure.map_map hfrom measurable_tripleToFin, Measure.map_map hfrom measurable_tripleToFin,
    hid, Measure.map_id, Measure.map_id] at h

/-- **Proposition 1 (marginal independence of `U₁`)**: equal Sklar copulas yield equal `U₁`. -/
theorem brojaUniqueInfoOne_eq_of_sklarCopula_eq (hcop : sklarCopula₃ μ = sklarCopula₃ ν) :
    brojaUniqueInfoOne μ = brojaUniqueInfoOne ν := by
  rw [← brojaUniqueInfoOne_map_grade μ, ← brojaUniqueInfoOne_map_grade ν,
    map_grade_eq_of_sklarCopula_eq μ ν hcop]

/-- **Proposition 1 (marginal independence of `U₂`)**: equal Sklar copulas yield equal `U₂`. -/
theorem brojaUniqueInfoTwo_eq_of_sklarCopula_eq (hcop : sklarCopula₃ μ = sklarCopula₃ ν) :
    brojaUniqueInfoTwo μ = brojaUniqueInfoTwo ν := by
  rw [← brojaUniqueInfoTwo_map_grade μ, ← brojaUniqueInfoTwo_map_grade ν,
    map_grade_eq_of_sklarCopula_eq μ ν hcop]

/-- **Proposition 1 (marginal independence of `R`)**: equal Sklar copulas yield equal `R`. -/
theorem brojaRedundantInfo_eq_of_sklarCopula_eq (hcop : sklarCopula₃ μ = sklarCopula₃ ν) :
    brojaRedundantInfo μ = brojaRedundantInfo ν := by
  rw [← brojaRedundantInfo_map_grade μ, ← brojaRedundantInfo_map_grade ν,
    map_grade_eq_of_sklarCopula_eq μ ν hcop]

/-- **Proposition 1 (marginal independence of `S`)**: equal Sklar copulas yield equal `S`. -/
theorem brojaSynergisticInfo_eq_of_sklarCopula_eq (hcop : sklarCopula₃ μ = sklarCopula₃ ν) :
    brojaSynergisticInfo μ = brojaSynergisticInfo ν := by
  rw [← brojaSynergisticInfo_map_grade μ, ← brojaSynergisticInfo_map_grade ν,
    map_grade_eq_of_sklarCopula_eq μ ν hcop]

/-- **Proposition 1 (marginal independence of `Δ`)**: equal Sklar copulas yield equal `Δ`. -/
theorem brojaCoInfo_eq_of_sklarCopula_eq (hcop : sklarCopula₃ μ = sklarCopula₃ ν) :
    brojaCoInfo μ = brojaCoInfo ν := by
  rw [← brojaCoInfo_map_grade μ, ← brojaCoInfo_map_grade ν,
    map_grade_eq_of_sklarCopula_eq μ ν hcop]

end SklarEq

/-- **Copula conditional mutual information integral (`eq:I_q`) over `ℝ³`**. -/
theorem toReal_condIndepMutualInfo_copulaDensity_univ {c : ℝ × ℝ × ℝ → ℝ}
    (hc : IsCopulaDensity₃ c)
    (hfin : let _ := hc.isProbabilityMeasure_withDensity
      condIndepMutualInfo (volume.withDensity fun u ↦ ENNReal.ofReal (c u)) ≠ ∞) :
    let _ := hc.isProbabilityMeasure_withDensity
    (condIndepMutualInfo (volume.withDensity fun u ↦ ENNReal.ofReal (c u))).toReal =
      ∫ u : ℝ × ℝ × ℝ, c u * Real.log (c u / (IsCopulaDensity₃.marginal₁₃ c (u.1, u.2.2) *
        IsCopulaDensity₃.marginal₂₃ c (u.2.1, u.2.2))) := by
  intro _; rw [condIndepMutualInfo_withDensity_eq_integral hc.isJointDensity₃ hfin]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1
  · have hm₃ : ∫ yx : ℝ × ℝ, c (yx.1, yx.2, u.2.2) = 1 := hc.integral_slice₃_univ hu.2.2
    have hm₁₃ : ∫ x₁ : ℝ, c (u.1, x₁, u.2.2) = IsCopulaDensity₃.marginal₁₃ c (u.1, u.2.2) := by
      rw [IsCopulaDensity₃.marginal₁₃_def]; exact integral_eq_intervalIntegral_zero_one
        fun x₁ hx₁ ↦ hc.eq_zero_of_notMem (u := (u.1, x₁, u.2.2)) (by simp [hx₁])
    have hm₂₃ : ∫ y : ℝ, c (y, u.2.1, u.2.2) = IsCopulaDensity₃.marginal₂₃ c (u.2.1, u.2.2) := by
      rw [IsCopulaDensity₃.marginal₂₃_def]; exact integral_eq_intervalIntegral_zero_one
        fun y hy ↦ hc.eq_zero_of_notMem (u := (y, u.2.1, u.2.2)) (by simp [hy])
    dsimp only; rw [hm₃, mul_one, hm₁₃, hm₂₃]
  · simp [hc.eq_zero_of_notMem hu]

/-- **Copula conditional mutual information integral (`eq:I_q`) on `(0, 1)³`**. -/
theorem toReal_condIndepMutualInfo_copulaDensity {c : ℝ × ℝ × ℝ → ℝ}
    (hc : IsCopulaDensity₃ c)
    (hfin : let _ := hc.isProbabilityMeasure_withDensity
      condIndepMutualInfo (volume.withDensity fun u ↦ ENNReal.ofReal (c u)) ≠ ∞) :
    let _ := hc.isProbabilityMeasure_withDensity
    (condIndepMutualInfo (volume.withDensity fun u ↦ ENNReal.ofReal (c u))).toReal =
      ∫ u in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
        c u * Real.log (c u / (IsCopulaDensity₃.marginal₁₃ c (u.1, u.2.2) *
          IsCopulaDensity₃.marginal₂₃ c (u.2.1, u.2.2))) := by
  intro _; rw [toReal_condIndepMutualInfo_copulaDensity_univ hc hfin]; symm
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ by simp [hc.eq_zero_of_notMem hu]

end Proposition1Invariance

end Papers.arxiv_2102_00218
