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

public import Papers.arxiv_2102_00218.PairCopula
public import Papers.arxiv_2102_00218.VariationalBound
public import PaperLib.Probability.Copula.Gaussian
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Sigmoid
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Quantile

/-!
# Rosenblatt Sampling and Variational Inference Parametrization

This module formalizes Appendices C and D of `arXiv:2102.00218` under standard Lean axioms:

## Main declarations

* **Appendix C (`app:inverse_CDF`)**:
  `Papers.arxiv_2102_00218.rosenblattForward`,
  `Papers.arxiv_2102_00218.rosenblattInverse`,
  `Papers.arxiv_2102_00218.paperLine1265Inverse`,
  `Papers.arxiv_2102_00218.map_rosenblattInverse_eq_withDensity`,
  `Papers.arxiv_2102_00218.map_rosenblattForward_withDensity`, and
  `Papers.arxiv_2102_00218.paperLine1265Inverse_erratum`: forward and repaired inverse
  Rosenblatt transformations for the trivariate pair-copula model, two-sided inverse identities
  on `(0, 1)³`, measure pushforward onto the pair-copula density, and refutation of the literal
  printed expression at line 1265.
* **Appendix D (`app:inference`)**:
  `Papers.arxiv_2102_00218.condCopulaTanhNet`, `Papers.arxiv_2102_00218.logit`,
  `Papers.arxiv_2102_00218.logisticLogitCdf`,
  `Papers.arxiv_2102_00218.logisticLogitDensity`,
  `Papers.arxiv_2102_00218.logisticLogitInvCdf`,
  `Papers.arxiv_2102_00218.isConditionalInferenceDensity_logisticLogitDensity`,
  `Papers.arxiv_2102_00218.map_logisticLogitInvCdf_eq_inferenceConditionalMeasure`, and
  `Papers.arxiv_2102_00218.variationalLowerBound_le_log_condCopulaTanhNet_witness`:
  16-unit `tanh` neural parametrization of the conditional Gaussian copula correlation,
  logistic-logit inference CDF/density/quantile parametrization, pushforward sampling equivalence,
  and joint non-vacuity instantiation of `VariationalBound`.

## Source correspondence

* `arXiv:2102.00218`, `unique_info_camera_ready.tex:1213-1316`:
  * Appendix C `` (lines 1213–1270).
  * Appendix D `` (lines 1273–1316).

## Formalization Notes

* Appendix C (`unique_info_camera_ready.tex`, line 1265): the printed inverse formula uses
  `h_{y1}(u_y, u_1)` inside `u_2` in place of `h_{1y}(u_1, u_y)`; see
  `Papers.arxiv_2102_00218.rosenblattInverse`,
  `Papers.arxiv_2102_00218.paperLine1265Inverse`, and
  `Papers.arxiv_2102_00218.paperLine1265Inverse_erratum`.
-/

public section

namespace Papers.arxiv_2102_00218

open Filter Function MeasureTheory InformationTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

section AppendixCRosenblatt

private lemma isCopulaDensity₂_swap {c : ℝ × ℝ → ℝ} (hc : IsCopulaDensity₂ c) :
    IsCopulaDensity₂ (fun p ↦ c (p.2, p.1)) :=
  isCopulaDensity₂_iff.mpr
    ⟨hc.measurable.comp measurable_swap, fun p ↦ hc.nonneg (p.2, p.1),
      fun p hp ↦ hc.eq_zero_of_notMem (p := (p.2, p.1)) (by rintro ⟨h1, h2⟩; exact hp ⟨h2, h1⟩),
      fun _ hu₂ ↦ hc.integral_left hu₂, fun _ hu₁ ↦ hc.integral_right hu₁⟩

private lemma continuousOn_swap {c : ℝ × ℝ → ℝ}
    (hc : ContinuousOn c (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) :
    ContinuousOn (fun p ↦ c (p.2, p.1)) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
  hc.comp (continuous_snd.prodMk continuous_fst).continuousOn fun _ h ↦ ⟨h.2, h.1⟩

private lemma pos_swap {c : ℝ × ℝ → ℝ}
    (hpos : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c p) :
    ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c (p.2, p.1) :=
  fun _ hp ↦ hpos _ ⟨hp.2, hp.1⟩

private lemma lintegral_Ioo_right_eq_one {c : ℝ × ℝ → ℝ} (hc : IsCopulaDensity₂ c)
    {u₁ : ℝ} (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1) :
    ∫⁻ u₂ in Ioo (0 : ℝ) 1, ENNReal.ofReal (c (u₁, u₂)) = 1 := by
  have hint : IntegrableOn (fun u₂ ↦ c (u₁, u₂)) (Ioo (0 : ℝ) 1) volume :=
    (hc.integrable_right u₁).integrableOn
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun _ _ ↦ hc.nonneg _)),
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    hc.integral_right hu₁, ENNReal.ofReal_one]

private lemma lintegral_Ioo_left_eq_one {c : ℝ × ℝ → ℝ} (hc : IsCopulaDensity₂ c)
    {u₂ : ℝ} (hu₂ : u₂ ∈ Ioo (0 : ℝ) 1) :
    ∫⁻ u₁ in Ioo (0 : ℝ) 1, ENNReal.ofReal (c (u₁, u₂)) = 1 :=
  lintegral_Ioo_right_eq_one (isCopulaDensity₂_swap hc) hu₂

private lemma lintegral_Ioo_comp_condCdf {c₂ : ℝ × ℝ → ℝ} (hc₂ : IsCopulaDensity₂ c₂)
    (hcont : ContinuousOn c₂ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c₂ p)
    {u_y : ℝ} (hu_y : u_y ∈ Ioo (0 : ℝ) 1) {g : ℝ → ℝ≥0∞} (_ : Measurable g) :
    ∫⁻ v in Ioo (0 : ℝ) 1, g v =
      ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (c₂ (u_y, u)) * g (copulaDensityCondCdf c₂ u_y u) := by
  have h := congrArg (fun ν : Measure ℝ ↦ ν univ)
    (map_withDensity_copulaDensityCondCdf_mul hc₂ hcont hpos hu_y g)
  rw [Measure.map_apply (continuous_copulaDensityCondCdf hc₂ u_y).measurable MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h
  rw [← h, ← lintegral_indicator measurableSet_Ioo]; congr 1; ext u
  by_cases hu : u ∈ Ioo (0 : ℝ) 1 <;> simp [hu, hc₂.eq_zero_of_notMem (p := (u_y, u))]

private lemma lintegral_Ioo_comp_condQuantile {c₂ : ℝ × ℝ → ℝ} (hc₂ : IsCopulaDensity₂ c₂)
    (hcont : ContinuousOn c₂ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
    (hpos : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c₂ p)
    {u_y : ℝ} (hu_y : u_y ∈ Ioo (0 : ℝ) 1) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ v in Ioo (0 : ℝ) 1, f (copulaDensityCondQuantile c₂ u_y v) =
      ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (c₂ (u_y, u)) * f u := by
  have hQ_m : Measurable (copulaDensityCondQuantile c₂ u_y) :=
    (measurable_copulaDensityCondQuantile hc₂).comp (measurable_const.prodMk measurable_id)
  have h1 : ∫⁻ v in Ioo (0 : ℝ) 1, f (copulaDensityCondQuantile c₂ u_y v) =
      ∫⁻ u, f u ∂(volume.withDensity fun u ↦ ENNReal.ofReal (c₂ (u_y, u))) := by
    rw [← (measurePreserving_copulaDensityCondQuantile hc₂ hcont hpos hu_y).map_eq,
      lintegral_map hf hQ_m]
  rw [h1, lintegral_withDensity_eq_lintegral_mul volume
      (f := fun u ↦ ENNReal.ofReal (c₂ (u_y, u)))
      (hc₂.measurable.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal hf,
    ← lintegral_indicator measurableSet_Ioo]
  congr 1; ext u; by_cases hu : u ∈ Ioo (0 : ℝ) 1 <;>
    simp [hu, hc₂.eq_zero_of_notMem (p := (u_y, u))]

private lemma measurable_condCdf_param {θ : ℝ → ℝ × ℝ → ℝ} (hθ : Measurable (Function.uncurry θ)) :
    Measurable (fun q : ℝ × ℝ × ℝ ↦ copulaDensityCondCdf (θ q.1) q.2.1 q.2.2) := by
  classical
  let s₁ : Set ((ℝ × ℝ × ℝ) × ℝ) := {a | 0 < a.2 ∧ a.2 ≤ a.1.2.2}
  let s₂ : Set ((ℝ × ℝ × ℝ) × ℝ) := {a | a.1.2.2 < a.2 ∧ a.2 ≤ 0}
  have hs₁ : MeasurableSet s₁ :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.snd.snd)
  have hs₂ : MeasurableSet s₂ :=
    (measurableSet_lt measurable_fst.snd.snd measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have heq : (fun q : ℝ × ℝ × ℝ ↦ copulaDensityCondCdf (θ q.1) q.2.1 q.2.2) =
      fun q ↦ if (0 : ℝ) ≤ q.2.2 then
        ∫ t : ℝ, s₁.indicator (fun a ↦ θ a.1.1 (a.1.2.1, a.2)) (q, t)
      else -∫ t : ℝ, s₂.indicator (fun a ↦ θ a.1.1 (a.1.2.1, a.2)) (q, t) := by
    ext ⟨u_y, a, b⟩
    rcases le_or_gt 0 b with hb | hb
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hb h), copulaDensityCondCdf_apply,
        intervalIntegral.integral_of_le hb, ← integral_indicator measurableSet_Ioc]
      congr 1
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hb)), copulaDensityCondCdf_apply,
        intervalIntegral.integral_symm, intervalIntegral.integral_of_le hb.le,
        ← integral_indicator measurableSet_Ioc]
      congr 2
  have hm_int : ∀ {s : Set ((ℝ × ℝ × ℝ) × ℝ)}, MeasurableSet s →
      Measurable fun q : ℝ × ℝ × ℝ ↦
        ∫ t : ℝ, s.indicator (fun a ↦ θ a.1.1 (a.1.2.1, a.2)) (q, t) := by
    intro s hs
    have hsm : StronglyMeasurable (Function.uncurry fun (q : ℝ × ℝ × ℝ) (t : ℝ) ↦
        s.indicator (fun a ↦ θ a.1.1 (a.1.2.1, a.2)) (q, t)) :=
      ((hθ.comp (measurable_fst.fst.prodMk
        (measurable_fst.snd.fst.prodMk measurable_snd))).indicator hs).stronglyMeasurable
    exact hsm.integral_prod_right.measurable
  rw [heq]
  exact Measurable.ite (measurableSet_le measurable_const measurable_snd.snd)
    (hm_int hs₁) (hm_int hs₂).neg

private lemma measurable_condQuantile_param {θ : ℝ → ℝ × ℝ → ℝ}
    (hθ_m : Measurable (Function.uncurry θ))
    (hθ_cop : ∀ u_y ∈ Ioo (0 : ℝ) 1, IsCopulaDensity₂ (θ u_y)) :
    Measurable (fun q : ℝ × ℝ × ℝ ↦
      if q.1 ∈ Ioo (0 : ℝ) 1 then copulaDensityCondQuantile (θ q.1) q.2.1 q.2.2 else 0) := by
  let K : ℝ × ℝ → ℝ → ℝ := fun p t ↦
    if p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 then copulaDensityCondCdf (θ p.1) p.2 t
    else cdf unitUniformMeasure t
  have hK_cdf : ∀ p : ℝ × ℝ, IsUnitCdf (K p) := fun p ↦ by
    dsimp only [K]; split_ifs with hp
    · exact isUnitCdf_copulaDensityCondCdf (hθ_cop p.1 hp.1) hp.2
    · exact isUnitCdf_cdf_unitUniformMeasure
  have hK_m : ∀ t : ℝ, Measurable (fun p : ℝ × ℝ ↦ K p t) := fun t ↦
    Measurable.ite ((measurableSet_Ioo.preimage measurable_fst).inter
        (measurableSet_Ioo.preimage measurable_snd))
      ((measurable_condCdf_param hθ_m).comp
        (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
      measurable_const
  have hq : Measurable (fun q : ℝ × ℝ × ℝ ↦ unitQuantile (K (q.1, q.2.1)) q.2.2) :=
    (measurable_unitQuantile_uncurry hK_cdf hK_m).comp
      ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  have heq : (fun q : ℝ × ℝ × ℝ ↦
        if q.1 ∈ Ioo (0 : ℝ) 1 then copulaDensityCondQuantile (θ q.1) q.2.1 q.2.2 else 0) =
      fun q ↦ if q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2.1 ∈ Ioo (0 : ℝ) 1 then
        unitQuantile (K (q.1, q.2.1)) q.2.2 else 0 := by
    ext ⟨u_y, a, v⟩
    by_cases huy : u_y ∈ Ioo (0 : ℝ) 1 <;> by_cases ha : a ∈ Ioo (0 : ℝ) 1
    · have hK : K (u_y, a) = copulaDensityCondCdf (θ u_y) a :=
        funext fun t ↦ ite_eq_left_iff.mpr fun h ↦ absurd ⟨huy, ha⟩ h
      simp [huy, ha, hK]
    · simp [huy, ha]
    · simp [huy, ha]
    · simp [huy, ha]
  rw [heq]
  exact Measurable.ite ((measurableSet_Ioo.preimage measurable_fst).inter
    (measurableSet_Ioo.preimage measurable_snd.fst)) hq measurable_const

/-- **Forward Rosenblatt transformation (`app:inverse_CDF`, lines 1243–1258)** mapping
`(u_y, u₁, u₂) ↦ (u₁, h_{y1}(u_y, u₁), h_{21|θ(u_y)}(h_{2y}(u₂, u_y), h_{1y}(u₁, u_y)))`. -/
noncomputable def rosenblattForward (c_y₁ c_y₂ : ℝ × ℝ → ℝ) (θ : ℝ → ℝ × ℝ → ℝ) :
    ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun u ↦
  let u_y := u.1
  let u₁ := u.2.1
  let u₂ := u.2.2
  let v₁ := u₁
  let v_y := copulaDensityCondCdf (fun p ↦ c_y₁ (p.2, p.1)) u₁ u_y
  let u₁_cond := copulaDensityCondCdf c_y₁ u_y u₁
  let u₂_cond := copulaDensityCondCdf c_y₂ u_y u₂
  let v₂ := copulaDensityCondCdf (θ u_y) u₁_cond u₂_cond
  (v₁, v_y, v₂)

theorem rosenblattForward_def (c_y₁ c_y₂ : ℝ × ℝ → ℝ) (θ : ℝ → ℝ × ℝ → ℝ) :
    rosenblattForward c_y₁ c_y₂ θ = fun u : ℝ × ℝ × ℝ ↦
      (u.2.1,
       copulaDensityCondCdf (fun p ↦ c_y₁ (p.2, p.1)) u.2.1 u.1,
       copulaDensityCondCdf (θ u.1) (copulaDensityCondCdf c_y₁ u.1 u.2.1)
         (copulaDensityCondCdf c_y₂ u.1 u.2.2)) := (rfl)

@[simp, grind =]
theorem rosenblattForward_apply (c_y₁ c_y₂ : ℝ × ℝ → ℝ) (θ : ℝ → ℝ × ℝ → ℝ) (u : ℝ × ℝ × ℝ) :
    rosenblattForward c_y₁ c_y₂ θ u =
      (u.2.1,
       copulaDensityCondCdf (fun p ↦ c_y₁ (p.2, p.1)) u.2.1 u.1,
       copulaDensityCondCdf (θ u.1) (copulaDensityCondCdf c_y₁ u.1 u.2.1)
         (copulaDensityCondCdf c_y₂ u.1 u.2.2)) := (rfl)

/-- **Repaired inverse Rosenblatt transformation (`app:inverse_CDF`, lines 1261–1266)** mapping
`(v₁, v_y, v₂)` to `(u_y, u₁, u₂)` using `h_{1y}(u₁, u_y)` (correcting the printed `h_{y1}` at
line 1265). -/
noncomputable def rosenblattInverse (c_y₁ c_y₂ : ℝ × ℝ → ℝ) (θ : ℝ → ℝ × ℝ → ℝ) :
    ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun v ↦
  let u₁ := v.1
  let u_y := copulaDensityCondQuantile (fun p ↦ c_y₁ (p.2, p.1)) u₁ v.2.1
  let u₁_cond := copulaDensityCondCdf c_y₁ u_y u₁
  let u₂_cond := copulaDensityCondQuantile (θ u_y) u₁_cond v.2.2
  let u₂ := copulaDensityCondQuantile c_y₂ u_y u₂_cond
  (u_y, u₁, u₂)

theorem rosenblattInverse_def (c_y₁ c_y₂ : ℝ × ℝ → ℝ) (θ : ℝ → ℝ × ℝ → ℝ) :
    rosenblattInverse c_y₁ c_y₂ θ = fun v : ℝ × ℝ × ℝ ↦
      let u₁ := v.1
      let u_y := copulaDensityCondQuantile (fun p ↦ c_y₁ (p.2, p.1)) u₁ v.2.1
      let u₂ := copulaDensityCondQuantile c_y₂ u_y
        (copulaDensityCondQuantile (θ u_y) (copulaDensityCondCdf c_y₁ u_y u₁) v.2.2)
      (u_y, u₁, u₂) := (rfl)

@[simp, grind =]
theorem rosenblattInverse_apply (c_y₁ c_y₂ : ℝ × ℝ → ℝ) (θ : ℝ → ℝ × ℝ → ℝ) (v : ℝ × ℝ × ℝ) :
    rosenblattInverse c_y₁ c_y₂ θ v =
      (copulaDensityCondQuantile (fun p ↦ c_y₁ (p.2, p.1)) v.1 v.2.1,
       v.1,
       copulaDensityCondQuantile c_y₂
         (copulaDensityCondQuantile (fun p ↦ c_y₁ (p.2, p.1)) v.1 v.2.1)
         (copulaDensityCondQuantile
           (θ (copulaDensityCondQuantile (fun p ↦ c_y₁ (p.2, p.1)) v.1 v.2.1))
           (copulaDensityCondCdf c_y₁
             (copulaDensityCondQuantile (fun p ↦ c_y₁ (p.2, p.1)) v.1 v.2.1) v.1)
           v.2.2)) := (rfl)

/-- Literal printed expression from `unique_info_camera_ready.tex` line 1265, using
`h_{y1}(u_y, u₁)` in place of `h_{1y}(u₁, u_y)` inside `u₂`. -/
noncomputable def paperLine1265Inverse (c_y₁ c_y₂ : ℝ × ℝ → ℝ) (θ : ℝ → ℝ × ℝ → ℝ) :
    ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun v ↦
  let u₁ := v.1
  let u_y := copulaDensityCondQuantile (fun p ↦ c_y₁ (p.2, p.1)) u₁ v.2.1
  let wrong_cond := copulaDensityCondCdf (fun p ↦ c_y₁ (p.2, p.1)) u₁ u_y
  let u₂_cond := copulaDensityCondQuantile (θ u_y) wrong_cond v.2.2
  let u₂ := copulaDensityCondQuantile c_y₂ u_y u₂_cond
  (u_y, u₁, u₂)

theorem paperLine1265Inverse_def (c_y₁ c_y₂ : ℝ × ℝ → ℝ) (θ : ℝ → ℝ × ℝ → ℝ) :
    paperLine1265Inverse c_y₁ c_y₂ θ = fun v : ℝ × ℝ × ℝ ↦
      let u₁ := v.1
      let u_y := copulaDensityCondQuantile (fun p ↦ c_y₁ (p.2, p.1)) u₁ v.2.1
      let u₂ := copulaDensityCondQuantile c_y₂ u_y
        (copulaDensityCondQuantile (θ u_y)
          (copulaDensityCondCdf (fun p ↦ c_y₁ (p.2, p.1)) u₁ u_y) v.2.2)
      (u_y, u₁, u₂) := (rfl)

@[simp, grind =]
theorem paperLine1265Inverse_apply (c_y₁ c_y₂ : ℝ × ℝ → ℝ) (θ : ℝ → ℝ × ℝ → ℝ) (v : ℝ × ℝ × ℝ) :
    paperLine1265Inverse c_y₁ c_y₂ θ v =
      (copulaDensityCondQuantile (fun p ↦ c_y₁ (p.2, p.1)) v.1 v.2.1,
       v.1,
       copulaDensityCondQuantile c_y₂
         (copulaDensityCondQuantile (fun p ↦ c_y₁ (p.2, p.1)) v.1 v.2.1)
         (copulaDensityCondQuantile
           (θ (copulaDensityCondQuantile (fun p ↦ c_y₁ (p.2, p.1)) v.1 v.2.1))
           (copulaDensityCondCdf (fun p ↦ c_y₁ (p.2, p.1)) v.1
             (copulaDensityCondQuantile (fun p ↦ c_y₁ (p.2, p.1)) v.1 v.2.1))
           v.2.2)) := (rfl)

theorem rosenblattInverse_fst_indep (c_y₁ c_y₂ : ℝ × ℝ → ℝ) (θ₁ θ₂ : ℝ → ℝ × ℝ → ℝ)
    (v : ℝ × ℝ × ℝ) :
    (rosenblattInverse c_y₁ c_y₂ θ₁ v).1 = (rosenblattInverse c_y₁ c_y₂ θ₂ v).1 := (rfl)

theorem rosenblattInverse_snd_fst_indep (c_y₁ c_y₂ : ℝ × ℝ → ℝ) (θ₁ θ₂ : ℝ → ℝ × ℝ → ℝ)
    (v : ℝ × ℝ × ℝ) :
    (rosenblattInverse c_y₁ c_y₂ θ₁ v).2.1 = (rosenblattInverse c_y₁ c_y₂ θ₂ v).2.1 := (rfl)

theorem measurable_rosenblattForward {c_y₁ c_y₂ : ℝ × ℝ → ℝ} {θ : ℝ → ℝ × ℝ → ℝ}
    (hc₁ : IsCopulaDensity₂ c_y₁) (hc₂ : IsCopulaDensity₂ c_y₂)
    (hθ : Measurable (Function.uncurry θ)) :
    Measurable (rosenblattForward c_y₁ c_y₂ θ) := by
  have hm_hy1 : Measurable fun u : ℝ × ℝ × ℝ ↦
      copulaDensityCondCdf (fun p ↦ c_y₁ (p.2, p.1)) u.2.1 u.1 :=
    (measurable_copulaDensityCondCdf (isCopulaDensity₂_swap hc₁)).comp
      (measurable_snd.fst.prodMk measurable_fst)
  have hm_h1y : Measurable fun u : ℝ × ℝ × ℝ ↦ copulaDensityCondCdf c_y₁ u.1 u.2.1 :=
    (measurable_copulaDensityCondCdf hc₁).comp (measurable_fst.prodMk measurable_snd.fst)
  have hm_h2y : Measurable fun u : ℝ × ℝ × ℝ ↦ copulaDensityCondCdf c_y₂ u.1 u.2.2 :=
    (measurable_copulaDensityCondCdf hc₂).comp (measurable_fst.prodMk measurable_snd.snd)
  have hm_v2 := (measurable_condCdf_param hθ).comp (measurable_fst.prodMk (hm_h1y.prodMk hm_h2y))
  rw [rosenblattForward_def]
  exact measurable_snd.fst.prodMk (hm_hy1.prodMk hm_v2)

theorem measurable_rosenblattInverse {c_y₁ c_y₂ : ℝ × ℝ → ℝ} {θ : ℝ → ℝ × ℝ → ℝ}
    (hc₁ : IsCopulaDensity₂ c_y₁) (hc₂ : IsCopulaDensity₂ c_y₂)
    (hθ_m : Measurable (Function.uncurry θ))
    (hθ_cop : ∀ u_y ∈ Ioo (0 : ℝ) 1, IsCopulaDensity₂ (θ u_y)) :
    Measurable (rosenblattInverse c_y₁ c_y₂ θ) := by
  let uy : ℝ × ℝ × ℝ → ℝ := fun v ↦ copulaDensityCondQuantile (fun p ↦ c_y₁ (p.2, p.1)) v.1 v.2.1
  have hm_uy : Measurable uy :=
    (measurable_copulaDensityCondQuantile (isCopulaDensity₂_swap hc₁)).comp
      (measurable_fst.prodMk measurable_snd.fst)
  have hm_h1y : Measurable fun v ↦ copulaDensityCondCdf c_y₁ (uy v) v.1 :=
    (measurable_copulaDensityCondCdf hc₁).comp (hm_uy.prodMk measurable_fst)
  have hm_qθ : Measurable fun v ↦
      if uy v ∈ Ioo (0 : ℝ) 1 then
        copulaDensityCondQuantile (θ (uy v)) (copulaDensityCondCdf c_y₁ (uy v) v.1) v.2.2
      else 0 :=
    (measurable_condQuantile_param hθ_m hθ_cop).comp
      (hm_uy.prodMk (hm_h1y.prodMk measurable_snd.snd))
  have hm_u2 : Measurable fun v ↦ copulaDensityCondQuantile c_y₂ (uy v)
      (if uy v ∈ Ioo (0 : ℝ) 1 then
        copulaDensityCondQuantile (θ (uy v)) (copulaDensityCondCdf c_y₁ (uy v) v.1) v.2.2
      else 0) :=
    (measurable_copulaDensityCondQuantile hc₂).comp (hm_uy.prodMk hm_qθ)
  have heq : rosenblattInverse c_y₁ c_y₂ θ = fun v ↦ (uy v, v.1, copulaDensityCondQuantile c_y₂
      (uy v) (if uy v ∈ Ioo (0 : ℝ) 1 then
        copulaDensityCondQuantile (θ (uy v)) (copulaDensityCondCdf c_y₁ (uy v) v.1) v.2.2
      else 0)) := by
    ext v
    · rfl
    · rfl
    · dsimp only [rosenblattInverse_apply]
      change copulaDensityCondQuantile c_y₂ (uy v)
          (copulaDensityCondQuantile (θ (uy v)) (copulaDensityCondCdf c_y₁ (uy v) v.1) v.2.2) =
        copulaDensityCondQuantile c_y₂ (uy v)
          (if uy v ∈ Ioo (0 : ℝ) 1 then
            copulaDensityCondQuantile (θ (uy v)) (copulaDensityCondCdf c_y₁ (uy v) v.1) v.2.2
          else 0)
      by_cases huy : uy v ∈ Ioo (0 : ℝ) 1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd huy h]
      · have hz : ∀ w, copulaDensityCondQuantile c_y₂ (uy v) w = 0 := fun w ↦ by
          rw [copulaDensityCondQuantile_apply, ite_eq_right_iff.mpr fun h ↦ absurd h huy]
        rw [hz, hz]
  rw [heq]
  exact hm_uy.prodMk (measurable_fst.prodMk hm_u2)

theorem rosenblattForward_mem_Ioo₃ {c_y₁ c_y₂ : ℝ × ℝ → ℝ} {θ : ℝ → ℝ × ℝ → ℝ}
    (hc₁ : IsCopulaDensity₂ c_y₁) (hcont₁ : ContinuousOn c_y₁ (Ioo 0 1 ×ˢ Ioo 0 1))
    (hpos₁ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₁ p)
    (hc₂ : IsCopulaDensity₂ c_y₂) (hcont₂ : ContinuousOn c_y₂ (Ioo 0 1 ×ˢ Ioo 0 1))
    (hpos₂ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₂ p)
    (hθ_cop : ∀ u_y ∈ Ioo (0 : ℝ) 1, IsCopulaDensity₂ (θ u_y))
    (hθ_cont : ∀ u_y ∈ Ioo (0 : ℝ) 1, ContinuousOn (θ u_y) (Ioo 0 1 ×ˢ Ioo 0 1))
    (hθ_pos : ∀ u_y ∈ Ioo (0 : ℝ) 1, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < θ u_y p)
    {u : ℝ × ℝ × ℝ} (hu : u ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    rosenblattForward c_y₁ c_y₂ θ u ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 :=
  ⟨hu.2.1,
    copulaDensityCondCdf_mem_Ioo (isCopulaDensity₂_swap hc₁) (continuousOn_swap hcont₁)
      (pos_swap hpos₁) hu.2.1 hu.1,
    copulaDensityCondCdf_mem_Ioo (hθ_cop u.1 hu.1) (hθ_cont u.1 hu.1) (hθ_pos u.1 hu.1)
      (copulaDensityCondCdf_mem_Ioo hc₁ hcont₁ hpos₁ hu.1 hu.2.1)
      (copulaDensityCondCdf_mem_Ioo hc₂ hcont₂ hpos₂ hu.1 hu.2.2)⟩

theorem rosenblattInverse_mem_Ioo₃ {c_y₁ c_y₂ : ℝ × ℝ → ℝ} {θ : ℝ → ℝ × ℝ → ℝ}
    (hc₁ : IsCopulaDensity₂ c_y₁) (hcont₁ : ContinuousOn c_y₁ (Ioo 0 1 ×ˢ Ioo 0 1))
    (hpos₁ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₁ p)
    (hc₂ : IsCopulaDensity₂ c_y₂) (hcont₂ : ContinuousOn c_y₂ (Ioo 0 1 ×ˢ Ioo 0 1))
    (hpos₂ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₂ p)
    (hθ_cop : ∀ u_y ∈ Ioo (0 : ℝ) 1, IsCopulaDensity₂ (θ u_y))
    (hθ_cont : ∀ u_y ∈ Ioo (0 : ℝ) 1, ContinuousOn (θ u_y) (Ioo 0 1 ×ˢ Ioo 0 1))
    (hθ_pos : ∀ u_y ∈ Ioo (0 : ℝ) 1, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < θ u_y p)
    {v : ℝ × ℝ × ℝ} (hv : v ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    rosenblattInverse c_y₁ c_y₂ θ v ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  have huy := copulaDensityCondQuantile_mem_Ioo (isCopulaDensity₂_swap hc₁)
    (continuousOn_swap hcont₁) (pos_swap hpos₁) hv.1 hv.2.1
  have h1y := copulaDensityCondCdf_mem_Ioo hc₁ hcont₁ hpos₁ huy hv.1
  have hu2c := copulaDensityCondQuantile_mem_Ioo (hθ_cop _ huy) (hθ_cont _ huy)
    (hθ_pos _ huy) h1y hv.2.2
  exact ⟨huy, hv.1, copulaDensityCondQuantile_mem_Ioo hc₂ hcont₂ hpos₂ huy hu2c⟩

theorem rosenblattForward_rosenblattInverse {c_y₁ c_y₂ : ℝ × ℝ → ℝ} {θ : ℝ → ℝ × ℝ → ℝ}
    (hc₁ : IsCopulaDensity₂ c_y₁) (hcont₁ : ContinuousOn c_y₁ (Ioo 0 1 ×ˢ Ioo 0 1))
    (hpos₁ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₁ p)
    (hc₂ : IsCopulaDensity₂ c_y₂) (hcont₂ : ContinuousOn c_y₂ (Ioo 0 1 ×ˢ Ioo 0 1))
    (hpos₂ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₂ p)
    (hθ_cop : ∀ u_y ∈ Ioo (0 : ℝ) 1, IsCopulaDensity₂ (θ u_y))
    (hθ_cont : ∀ u_y ∈ Ioo (0 : ℝ) 1, ContinuousOn (θ u_y) (Ioo 0 1 ×ˢ Ioo 0 1))
    (hθ_pos : ∀ u_y ∈ Ioo (0 : ℝ) 1, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < θ u_y p)
    {v : ℝ × ℝ × ℝ} (hv : v ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    rosenblattForward c_y₁ c_y₂ θ (rosenblattInverse c_y₁ c_y₂ θ v) = v := by
  have huy := copulaDensityCondQuantile_mem_Ioo (isCopulaDensity₂_swap hc₁)
    (continuousOn_swap hcont₁) (pos_swap hpos₁) hv.1 hv.2.1
  have h1y := copulaDensityCondCdf_mem_Ioo hc₁ hcont₁ hpos₁ huy hv.1
  have hu2c := copulaDensityCondQuantile_mem_Ioo (hθ_cop _ huy) (hθ_cont _ huy)
    (hθ_pos _ huy) h1y hv.2.2
  rw [rosenblattInverse_apply, rosenblattForward_apply]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · exact copulaDensityCondCdf_copulaDensityCondQuantile (isCopulaDensity₂_swap hc₁)
      (continuousOn_swap hcont₁) (pos_swap hpos₁) hv.1 hv.2.1
  · rw [copulaDensityCondCdf_copulaDensityCondQuantile hc₂ hcont₂ hpos₂ huy hu2c]
    exact copulaDensityCondCdf_copulaDensityCondQuantile (hθ_cop _ huy) (hθ_cont _ huy)
      (hθ_pos _ huy) h1y hv.2.2

theorem rosenblattInverse_rosenblattForward {c_y₁ c_y₂ : ℝ × ℝ → ℝ} {θ : ℝ → ℝ × ℝ → ℝ}
    (hc₁ : IsCopulaDensity₂ c_y₁) (hcont₁ : ContinuousOn c_y₁ (Ioo 0 1 ×ˢ Ioo 0 1))
    (hpos₁ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₁ p)
    (hc₂ : IsCopulaDensity₂ c_y₂) (hcont₂ : ContinuousOn c_y₂ (Ioo 0 1 ×ˢ Ioo 0 1))
    (hpos₂ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₂ p)
    (hθ_cop : ∀ u_y ∈ Ioo (0 : ℝ) 1, IsCopulaDensity₂ (θ u_y))
    (hθ_cont : ∀ u_y ∈ Ioo (0 : ℝ) 1, ContinuousOn (θ u_y) (Ioo 0 1 ×ˢ Ioo 0 1))
    (hθ_pos : ∀ u_y ∈ Ioo (0 : ℝ) 1, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < θ u_y p)
    {u : ℝ × ℝ × ℝ} (hu : u ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    rosenblattInverse c_y₁ c_y₂ θ (rosenblattForward c_y₁ c_y₂ θ u) = u := by
  have h1y := copulaDensityCondCdf_mem_Ioo hc₁ hcont₁ hpos₁ hu.1 hu.2.1
  have h2y := copulaDensityCondCdf_mem_Ioo hc₂ hcont₂ hpos₂ hu.1 hu.2.2
  have huy_eq : copulaDensityCondQuantile (fun p ↦ c_y₁ (p.2, p.1)) u.2.1
      (copulaDensityCondCdf (fun p ↦ c_y₁ (p.2, p.1)) u.2.1 u.1) = u.1 :=
    copulaDensityCondQuantile_copulaDensityCondCdf (isCopulaDensity₂_swap hc₁)
      (continuousOn_swap hcont₁) (pos_swap hpos₁) hu.2.1 hu.1
  rw [rosenblattForward_apply, rosenblattInverse_apply, huy_eq]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  rw [copulaDensityCondQuantile_copulaDensityCondCdf (hθ_cop u.1 hu.1) (hθ_cont u.1 hu.1)
    (hθ_pos u.1 hu.1) h1y h2y]
  exact copulaDensityCondQuantile_copulaDensityCondCdf hc₂ hcont₂ hpos₂ hu.1 hu.2.2

theorem map_rosenblattInverse_eq_withDensity {c_y₁ c_y₂ : ℝ × ℝ → ℝ} {θ : ℝ → ℝ × ℝ → ℝ}
    (hc₁ : IsCopulaDensity₂ c_y₁) (hcont₁ : ContinuousOn c_y₁ (Ioo 0 1 ×ˢ Ioo 0 1))
    (hpos₁ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₁ p)
    (hc₂ : IsCopulaDensity₂ c_y₂) (hcont₂ : ContinuousOn c_y₂ (Ioo 0 1 ×ˢ Ioo 0 1))
    (hpos₂ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₂ p)
    (hθ_m : Measurable (Function.uncurry θ))
    (hθ_cop : ∀ u_y ∈ Ioo (0 : ℝ) 1, IsCopulaDensity₂ (θ u_y))
    (hθ_cont : ∀ u_y ∈ Ioo (0 : ℝ) 1, ContinuousOn (θ u_y) (Ioo 0 1 ×ˢ Ioo 0 1))
    (hθ_pos : ∀ u_y ∈ Ioo (0 : ℝ) 1, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < θ u_y p) :
    (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)).map
        (rosenblattInverse c_y₁ c_y₂ θ) =
      volume.withDensity fun u ↦ ENNReal.ofReal (pairCopulaDensity₃ c_y₁ c_y₂ θ u) := by
  let I : Set ℝ := Ioo 0 1
  let I₃ : Set (ℝ × ℝ × ℝ) := I ×ˢ I ×ˢ I
  let μ₁ : Measure ℝ := volume.restrict I
  have hT_m := measurable_rosenblattInverse hc₁ hc₂ hθ_m hθ_cop
  have hvol : (volume : Measure (ℝ × ℝ × ℝ)).restrict I₃ = μ₁.prod (μ₁.prod μ₁) := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod, Measure.prod_restrict,
      Measure.prod_restrict]
  ext S hS
  let g : ℝ × ℝ × ℝ → ℝ≥0∞ := S.indicator fun _ ↦ 1
  have hg_m : Measurable g := measurable_const.indicator hS
  rw [Measure.map_apply hT_m hS, withDensity_apply _ hS, ← lintegral_indicator hS]
  have hL : (volume.restrict I₃) (rosenblattInverse c_y₁ c_y₂ θ ⁻¹' S) =
      ∫⁻ v in I₃, g (rosenblattInverse c_y₁ c_y₂ θ v) := by
    rw [show (fun v ↦ g (rosenblattInverse c_y₁ c_y₂ θ v)) =
        (rosenblattInverse c_y₁ c_y₂ θ ⁻¹' S).indicator fun _ ↦ 1 from by
      ext v; dsimp only [g]
      by_cases hv : rosenblattInverse c_y₁ c_y₂ θ v ∈ S
      · rw [Set.indicator_of_mem hv, Set.indicator_of_mem (Set.mem_preimage.mpr hv)]
      · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem (Set.mem_preimage.not.mpr hv)],
      lintegral_indicator (hT_m hS), setLIntegral_one]
  rw [hL, hvol, lintegral_prod (fun v ↦ g (rosenblattInverse c_y₁ c_y₂ θ v))
    (hg_m.comp hT_m).aemeasurable]
  have hstep1 : ∀ v₁ ∈ I, ∫⁻ q, g (rosenblattInverse c_y₁ c_y₂ θ (v₁, q)) ∂(μ₁.prod μ₁) =
      ∫⁻ u_y in I, ∫⁻ u₂ in I,
        ENNReal.ofReal (c_y₁ (u_y, v₁) * (c_y₂ (u_y, u₂) *
          θ u_y (copulaDensityCondCdf c_y₁ u_y v₁, copulaDensityCondCdf c_y₂ u_y u₂))) *
          g (u_y, v₁, u₂) := by
    intro v₁ hv₁
    rw [lintegral_prod (fun q ↦ g (rosenblattInverse c_y₁ c_y₂ θ (v₁, q)))
      ((hg_m.comp hT_m).comp (measurable_const.prodMk measurable_id)).aemeasurable]
    have hinner : ∀ v_y ∈ I,
        (∫⁻ v₂ in I, g (rosenblattInverse c_y₁ c_y₂ θ (v₁, v_y, v₂))) =
          (fun u_y ↦ ∫⁻ u₂ in I, ENNReal.ofReal (c_y₂ (u_y, u₂) *
            θ u_y (copulaDensityCondCdf c_y₁ u_y v₁, copulaDensityCondCdf c_y₂ u_y u₂)) *
            g (u_y, v₁, u₂)) (copulaDensityCondQuantile (fun p ↦ c_y₁ (p.2, p.1)) v₁ v_y) := by
      intro v_y hv_y
      let u_y := copulaDensityCondQuantile (fun p ↦ c_y₁ (p.2, p.1)) v₁ v_y
      have huy := copulaDensityCondQuantile_mem_Ioo (isCopulaDensity₂_swap hc₁)
        (continuousOn_swap hcont₁) (pos_swap hpos₁) hv₁ hv_y
      have h1y := copulaDensityCondCdf_mem_Ioo hc₁ hcont₁ hpos₁ huy hv₁
      have hQ2_m : Measurable (copulaDensityCondQuantile c_y₂ u_y) :=
        (measurable_copulaDensityCondQuantile hc₂).comp (measurable_const.prodMk measurable_id)
      have hf1 : Measurable fun w ↦ g (u_y, v₁, copulaDensityCondQuantile c_y₂ u_y w) :=
        hg_m.comp (measurable_const.prodMk (measurable_const.prodMk hQ2_m))
      rw [show (fun v₂ ↦ g (rosenblattInverse c_y₁ c_y₂ θ (v₁, v_y, v₂))) =
          fun v₂ ↦ g (u_y, v₁, copulaDensityCondQuantile c_y₂ u_y
            (copulaDensityCondQuantile (θ u_y) (copulaDensityCondCdf c_y₁ u_y v₁) v₂)) from rfl,
        lintegral_Ioo_comp_condQuantile (hθ_cop u_y huy) (hθ_cont u_y huy) (hθ_pos u_y huy) h1y hf1]
      have hf2 : Measurable fun w ↦
          ENNReal.ofReal (θ u_y (copulaDensityCondCdf c_y₁ u_y v₁, w)) *
            g (u_y, v₁, copulaDensityCondQuantile c_y₂ u_y w) :=
        (hθ_m.comp (measurable_const.prodMk
          (measurable_const.prodMk measurable_id))).ennreal_ofReal.mul hf1
      rw [lintegral_Ioo_comp_condCdf hc₂ hcont₂ hpos₂ huy hf2]
      refine setLIntegral_congr_fun measurableSet_Ioo fun u₂ hu₂ ↦ ?_
      rw [copulaDensityCondQuantile_copulaDensityCondCdf hc₂ hcont₂ hpos₂ huy hu₂,
        ← mul_assoc, ← ENNReal.ofReal_mul (hc₂.nonneg _)]
    have hF_m : Measurable fun u_y ↦ ∫⁻ u₂ in I, ENNReal.ofReal (c_y₂ (u_y, u₂) *
        θ u_y (copulaDensityCondCdf c_y₁ u_y v₁, copulaDensityCondCdf c_y₂ u_y u₂)) *
        g (u_y, v₁, u₂) := by
      have hm_c1 : Measurable fun p : ℝ × ℝ ↦ copulaDensityCondCdf c_y₁ p.1 v₁ :=
        (measurable_copulaDensityCondCdf hc₁).comp (measurable_fst.prodMk measurable_const)
      have hm_θ : Measurable fun p : ℝ × ℝ ↦
          θ p.1 (copulaDensityCondCdf c_y₁ p.1 v₁, copulaDensityCondCdf c_y₂ p.1 p.2) :=
        hθ_m.comp (measurable_fst.prodMk (hm_c1.prodMk (measurable_copulaDensityCondCdf hc₂)))
      exact (((hc₂.measurable.mul hm_θ).ennreal_ofReal).mul
        (hg_m.comp (measurable_fst.prodMk
          (measurable_const.prodMk measurable_snd)))).lintegral_prod_right'
    rw [lintegral_congr_ae ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hinner)),
      lintegral_Ioo_comp_condQuantile (isCopulaDensity₂_swap hc₁) (continuousOn_swap hcont₁)
        (pos_swap hpos₁) hv₁ hF_m]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u_y _ ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun u₂ ↦ by rw [← mul_assoc, ← ENNReal.ofReal_mul (hc₁.nonneg _)]
  have hcongr1 : (fun v₁ ↦ ∫⁻ q, g (rosenblattInverse c_y₁ c_y₂ θ (v₁, q)) ∂(μ₁.prod μ₁)) =ᵐ[μ₁]
      fun u₁ ↦ ∫⁻ u_y in I, ∫⁻ u₂ in I,
        ENNReal.ofReal (pairCopulaDensity₃ c_y₁ c_y₂ θ (u_y, u₁, u₂)) * g (u_y, u₁, u₂) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u₁ hu₁
    rw [hstep1 u₁ hu₁]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u_y hu_y ↦
      setLIntegral_congr_fun measurableSet_Ioo fun u₂ hu₂ ↦ ?_
    rw [pairCopulaDensity₃_of_mem_Ioo ⟨hu_y, hu₁, hu₂⟩, mul_assoc]
  have hp_m : Measurable fun u : ℝ × ℝ × ℝ ↦
      ENNReal.ofReal (pairCopulaDensity₃ c_y₁ c_y₂ θ u) * g u :=
    (measurable_pairCopulaDensity₃ hc₁ hc₂ hθ_m).ennreal_ofReal.mul hg_m
  have hm_int : Measurable fun p : ℝ × ℝ ↦ ∫⁻ u₂,
      ENNReal.ofReal (pairCopulaDensity₃ c_y₁ c_y₂ θ (p.2, p.1, u₂)) * g (p.2, p.1, u₂) ∂μ₁ :=
    (hp_m.comp (measurable_fst.snd.prodMk
      (measurable_fst.fst.prodMk measurable_snd))).lintegral_prod_right'
  have hμ : volume.restrict I = μ₁ := rfl
  have hm_mid : ∀ u_y, (∫⁻ u₁, ∫⁻ u₂,
      ENNReal.ofReal (pairCopulaDensity₃ c_y₁ c_y₂ θ (u_y, u₁, u₂)) * g (u_y, u₁, u₂) ∂μ₁ ∂μ₁) =
      ∫⁻ q, ENNReal.ofReal (pairCopulaDensity₃ c_y₁ c_y₂ θ (u_y, q)) * g (u_y, q) ∂(μ₁.prod μ₁) :=
    fun u_y ↦ (lintegral_prod _
      (hp_m.comp ((measurable_const (a := u_y)).prodMk measurable_id)).aemeasurable).symm
  have h_mid_step :
      (∫⁻ y, ∫⁻ x, ∫⁻ u₂,
        ENNReal.ofReal (pairCopulaDensity₃ c_y₁ c_y₂ θ ((x, y).2, (x, y).1, u₂)) *
          g ((x, y).2, (x, y).1, u₂) ∂μ₁ ∂μ₁ ∂μ₁) =
      ∫⁻ u_y, ∫⁻ q, ENNReal.ofReal (pairCopulaDensity₃ c_y₁ c_y₂ θ (u_y, q)) *
        g (u_y, q) ∂(μ₁.prod μ₁) ∂μ₁ := by
    change (∫⁻ u_y, ∫⁻ u₁, ∫⁻ u₂,
      ENNReal.ofReal (pairCopulaDensity₃ c_y₁ c_y₂ θ (u_y, u₁, u₂)) *
        g (u_y, u₁, u₂) ∂μ₁ ∂μ₁ ∂μ₁) = _
    exact lintegral_congr hm_mid
  rw [lintegral_congr_ae hcongr1, hμ,
    ← lintegral_prod _ hm_int.aemeasurable,
    lintegral_prod_symm _ hm_int.aemeasurable, h_mid_step]
  have hI₃ : MeasurableSet I₃ := measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)
  rw [← lintegral_prod (fun u : ℝ × ℝ × ℝ ↦
      ENNReal.ofReal (pairCopulaDensity₃ c_y₁ c_y₂ θ u) * g u) hp_m.aemeasurable,
    ← hvol, ← lintegral_indicator hI₃]
  refine lintegral_congr fun u ↦ ?_
  dsimp only [g]
  by_cases hu : u ∈ I₃
  · rw [Set.indicator_of_mem hu]
    by_cases hSu : u ∈ S
    · rw [Set.indicator_of_mem hSu, Set.indicator_of_mem hSu, mul_one]
    · rw [Set.indicator_of_notMem hSu, Set.indicator_of_notMem hSu, mul_zero]
  · rw [Set.indicator_of_notMem hu]
    by_cases hSu : u ∈ S
    · rw [Set.indicator_of_mem hSu, pairCopulaDensity₃_of_notMem hu, ENNReal.ofReal_zero]
    · rw [Set.indicator_of_notMem hSu]

theorem map_rosenblattForward_withDensity {c_y₁ c_y₂ : ℝ × ℝ → ℝ} {θ : ℝ → ℝ × ℝ → ℝ}
    (hc₁ : IsCopulaDensity₂ c_y₁) (hcont₁ : ContinuousOn c_y₁ (Ioo 0 1 ×ˢ Ioo 0 1))
    (hpos₁ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₁ p)
    (hc₂ : IsCopulaDensity₂ c_y₂) (hcont₂ : ContinuousOn c_y₂ (Ioo 0 1 ×ˢ Ioo 0 1))
    (hpos₂ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₂ p)
    (hθ_m : Measurable (Function.uncurry θ))
    (hθ_cop : ∀ u_y ∈ Ioo (0 : ℝ) 1, IsCopulaDensity₂ (θ u_y))
    (hθ_cont : ∀ u_y ∈ Ioo (0 : ℝ) 1, ContinuousOn (θ u_y) (Ioo 0 1 ×ˢ Ioo 0 1))
    (hθ_pos : ∀ u_y ∈ Ioo (0 : ℝ) 1, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < θ u_y p) :
    (volume.withDensity fun u ↦ ENNReal.ofReal (pairCopulaDensity₃ c_y₁ c_y₂ θ u)).map
        (rosenblattForward c_y₁ c_y₂ θ) =
      volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
  let I₃ := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  rw [← map_rosenblattInverse_eq_withDensity hc₁ hcont₁ hpos₁ hc₂ hcont₂ hpos₂
      hθ_m hθ_cop hθ_cont hθ_pos,
    Measure.map_map (measurable_rosenblattForward hc₁ hc₂ hθ_m)
      (measurable_rosenblattInverse hc₁ hc₂ hθ_m hθ_cop)]
  have hae : (rosenblattForward c_y₁ c_y₂ θ ∘ rosenblattInverse c_y₁ c_y₂ θ) =ᵐ[
      volume.restrict I₃] id := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod
      (measurableSet_Ioo.prod measurableSet_Ioo))] with v hv
    exact rosenblattForward_rosenblattInverse hc₁ hcont₁ hpos₁ hc₂ hcont₂ hpos₂
      hθ_cop hθ_cont hθ_pos hv
  rw [Measure.map_congr hae, Measure.map_id]

private lemma setIntegral_Ioo_prod_eq_one_of_lintegral {f : ℝ × ℝ → ℝ}
    (hf_m : Measurable f) (hf_nn : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 ≤ f p)
    (hf_lin : ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, ENNReal.ofReal (f p) = 1) :
    ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, f p = 1 := by
  have hI₂ : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hfin : IntegrableOn f (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) volume :=
    ⟨hf_m.aestronglyMeasurable, by
      rw [HasFiniteIntegral, lintegral_congr_ae ((ae_restrict_iff' hI₂).mpr (Eventually.of_forall
        fun p hp ↦ Real.eNorm_eq_ofReal (hf_nn p hp))), hf_lin]
      exact ENNReal.one_lt_top⟩
  have hof := ofReal_integral_eq_lintegral_ofReal hfin
    ((ae_restrict_iff' hI₂).mpr (Eventually.of_forall hf_nn))
  rw [hf_lin] at hof
  have hnn : 0 ≤ ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, f p := setIntegral_nonneg hI₂ hf_nn
  simpa only [ENNReal.toReal_ofReal hnn, ENNReal.toReal_one] using congrArg ENNReal.toReal hof

private lemma isCopulaDensity₃_pairCopulaDensity₃_aux {c_y₁ c_y₂ : ℝ × ℝ → ℝ}
    {θ : ℝ → ℝ × ℝ → ℝ}
    (hc₁ : IsCopulaDensity₂ c_y₁) (hcont₁ : ContinuousOn c_y₁ (Ioo 0 1 ×ˢ Ioo 0 1))
    (hpos₁ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₁ p)
    (hc₂ : IsCopulaDensity₂ c_y₂) (hcont₂ : ContinuousOn c_y₂ (Ioo 0 1 ×ˢ Ioo 0 1))
    (hpos₂ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_y₂ p)
    (hθ_m : Measurable (Function.uncurry θ))
    (hθ_cop : ∀ u_y ∈ Ioo (0 : ℝ) 1, IsCopulaDensity₂ (θ u_y)) :
    IsCopulaDensity₃ (pairCopulaDensity₃ c_y₁ c_y₂ θ) := by
  let I : Set ℝ := Ioo 0 1
  let μ₁ : Measure ℝ := volume.restrict I
  have hvol : (volume : Measure (ℝ × ℝ)).restrict (I ×ˢ I) = μ₁.prod μ₁ := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hm := measurable_pairCopulaDensity₃ hc₁ hc₂ hθ_m
  have hnn : ∀ u, 0 ≤ pairCopulaDensity₃ c_y₁ c_y₂ θ u :=
    pairCopulaDensity₃_nonneg hc₁ hc₂ fun u_y hu_y v ↦ (hθ_cop u_y hu_y).nonneg v
  have hslice12 : ∀ {u_y u₁ : ℝ}, u_y ∈ I → u₁ ∈ I →
      (∫⁻ u₂ in I, ENNReal.ofReal (pairCopulaDensity₃ c_y₁ c_y₂ θ (u_y, u₁, u₂))) =
        ENNReal.ofReal (c_y₁ (u_y, u₁)) := by
    intro u_y u₁ hu_y hu₁
    have hcongr : (fun u₂ ↦ ENNReal.ofReal (pairCopulaDensity₃ c_y₁ c_y₂ θ (u_y, u₁, u₂))) =ᵐ[μ₁]
        fun u₂ ↦ ENNReal.ofReal (c_y₁ (u_y, u₁)) * (ENNReal.ofReal (c_y₂ (u_y, u₂)) *
          ENNReal.ofReal (θ u_y (copulaDensityCondCdf c_y₁ u_y u₁,
            copulaDensityCondCdf c_y₂ u_y u₂))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u₂ hu₂
      rw [pairCopulaDensity₃_of_mem_Ioo ⟨hu_y, hu₁, hu₂⟩,
        ENNReal.ofReal_mul (mul_nonneg (hc₁.nonneg _) (hc₂.nonneg _)),
        ENNReal.ofReal_mul (hc₁.nonneg _), mul_assoc]
    have hg_m : Measurable fun v₂ ↦
        ENNReal.ofReal (θ u_y (copulaDensityCondCdf c_y₁ u_y u₁, v₂)) :=
      (hθ_m.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).ennreal_ofReal
    rw [lintegral_congr_ae hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_Ioo_comp_condCdf hc₂ hcont₂ hpos₂ hu_y hg_m,
      lintegral_Ioo_right_eq_one (hθ_cop u_y hu_y)
        (copulaDensityCondCdf_mem_Ioo hc₁ hcont₁ hpos₁ hu_y hu₁), mul_one]
  refine isCopulaDensity₃_iff.mpr ⟨hm, hnn, fun u hu ↦ pairCopulaDensity₃_of_notMem hu, ?_, ?_, ?_⟩
  · intro u_y hu_y
    have hm1 : Measurable fun p : ℝ × ℝ ↦ pairCopulaDensity₃ c_y₁ c_y₂ θ (u_y, p.1, p.2) :=
      hm.comp (measurable_const.prodMk measurable_id)
    refine setIntegral_Ioo_prod_eq_one_of_lintegral hm1 (fun _ _ ↦ hnn _) ?_
    rw [hvol, lintegral_prod (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (pairCopulaDensity₃ c_y₁ c_y₂ θ (u_y, p.1, p.2)))
        hm1.ennreal_ofReal.aemeasurable,
      lintegral_congr_ae ((ae_restrict_iff' measurableSet_Ioo).mpr
        (Eventually.of_forall fun u₁ hu₁ ↦ hslice12 hu_y hu₁)),
      lintegral_Ioo_right_eq_one hc₁ hu_y]
  · intro u₁ hu₁
    have hm2 : Measurable fun p : ℝ × ℝ ↦ pairCopulaDensity₃ c_y₁ c_y₂ θ (p.1, u₁, p.2) :=
      hm.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    refine setIntegral_Ioo_prod_eq_one_of_lintegral hm2 (fun _ _ ↦ hnn _) ?_
    rw [hvol, lintegral_prod (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (pairCopulaDensity₃ c_y₁ c_y₂ θ (p.1, u₁, p.2)))
        hm2.ennreal_ofReal.aemeasurable,
      lintegral_congr_ae ((ae_restrict_iff' measurableSet_Ioo).mpr
        (Eventually.of_forall fun u_y hu_y ↦ hslice12 hu_y hu₁)),
      lintegral_Ioo_left_eq_one hc₁ hu₁]
  · intro u₂ hu₂
    have hm3 : Measurable fun p : ℝ × ℝ ↦ pairCopulaDensity₃ c_y₁ c_y₂ θ (p.1, p.2, u₂) :=
      hm.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
    refine setIntegral_Ioo_prod_eq_one_of_lintegral hm3 (fun _ _ ↦ hnn _) ?_
    rw [hvol, lintegral_prod (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (pairCopulaDensity₃ c_y₁ c_y₂ θ (p.1, p.2, u₂)))
        hm3.ennreal_ofReal.aemeasurable]
    have hinner : ∀ u_y ∈ I, (∫⁻ u₁ in I, ENNReal.ofReal
        (pairCopulaDensity₃ c_y₁ c_y₂ θ (u_y, u₁, u₂))) = ENNReal.ofReal (c_y₂ (u_y, u₂)) := by
      intro u_y hu_y
      have hcongr : (fun u₁ ↦ ENNReal.ofReal (pairCopulaDensity₃ c_y₁ c_y₂ θ (u_y, u₁, u₂))) =ᵐ[μ₁]
          fun u₁ ↦ ENNReal.ofReal (c_y₂ (u_y, u₂)) * (ENNReal.ofReal (c_y₁ (u_y, u₁)) *
            ENNReal.ofReal (θ u_y (copulaDensityCondCdf c_y₁ u_y u₁,
              copulaDensityCondCdf c_y₂ u_y u₂))) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u₁ hu₁
        rw [pairCopulaDensity₃_of_mem_Ioo ⟨hu_y, hu₁, hu₂⟩,
          mul_comm (c_y₁ (u_y, u₁)) (c_y₂ (u_y, u₂)), mul_assoc,
          ENNReal.ofReal_mul (hc₂.nonneg _), ENNReal.ofReal_mul (hc₁.nonneg _)]
      have hg_m : Measurable fun v₁ ↦
          ENNReal.ofReal (θ u_y (v₁, copulaDensityCondCdf c_y₂ u_y u₂)) :=
        (hθ_m.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))).ennreal_ofReal
      rw [lintegral_congr_ae hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_Ioo_comp_condCdf hc₁ hcont₁ hpos₁ hu_y hg_m,
        lintegral_Ioo_left_eq_one (hθ_cop u_y hu_y)
          (copulaDensityCondCdf_mem_Ioo hc₂ hcont₂ hpos₂ hu_y hu₂), mul_one]
    rw [lintegral_congr_ae ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hinner)),
      lintegral_Ioo_left_eq_one hc₂ hu₂]

private lemma isCopulaDensity₂_uniform :
    IsCopulaDensity₂ (fun p : ℝ × ℝ ↦ if p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 then 1 else 0) := by
  refine isCopulaDensity₂_iff.mpr ⟨Measurable.ite (measurableSet_Ioo.prod measurableSet_Ioo)
      measurable_const measurable_const, fun p ↦ by split_ifs <;> norm_num, fun p hp ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h hp, ?_, ?_⟩
  · intro u₁ hu₁
    rw [intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
      setIntegral_congr_fun measurableSet_Ioo (fun u₂ hu₂ ↦ by
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hu₁, hu₂⟩ h)]),
      setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo, sub_zero,
      max_eq_left zero_le_one]
  · intro u₂ hu₂
    rw [intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
      setIntegral_congr_fun measurableSet_Ioo (fun u₁ hu₁ ↦ by
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hu₁, hu₂⟩ h)]),
      setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo, sub_zero,
      max_eq_left zero_le_one]

private lemma continuousOn_uniform :
    ContinuousOn (fun p : ℝ × ℝ ↦ if p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 then (1 : ℝ) else 0)
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
  (continuousOn_const (c := (1 : ℝ))).congr fun _ hp ↦
    ite_eq_left_iff.mpr fun h ↦ absurd hp h

private lemma isCopulaDensity₂_gaussianCopulaDensity {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    IsCopulaDensity₂ (fun p : ℝ × ℝ ↦ gaussianCopulaDensity ρ p.1 p.2) :=
  isCopulaDensity₂_iff.mpr
    ⟨measurable_gaussianCopulaDensity ρ, fun p ↦ gaussianCopulaDensity_nonneg ρ p.1 p.2,
      fun p hp ↦ by
        by_cases h1 : p.1 ∈ Ioo (0 : ℝ) 1
        · exact gaussianCopulaDensity_of_notMem_right ρ p.1 fun h2 ↦ hp ⟨h1, h2⟩
        · exact gaussianCopulaDensity_of_notMem_left ρ h1 p.2,
      fun _ hu₁ ↦ integral_gaussianCopulaDensity_right hρ hu₁,
      fun _ hu₂ ↦ integral_gaussianCopulaDensity_left hρ hu₂⟩

private lemma continuousOn_gaussianCopulaDensity {ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    ContinuousOn (fun p : ℝ × ℝ ↦ gaussianCopulaDensity ρ p.1 p.2)
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
  have hq_cont : ContinuousOn (gaussianReal 0 1).quantile (Ioo (0 : ℝ) 1) :=
    (gaussianReal 0 1).continuousOn_quantile
      ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _)
  have hq₁ : ContinuousOn (fun p : ℝ × ℝ ↦ (gaussianReal 0 1).quantile p.1)
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
    hq_cont.comp continuousOn_fst fun _ hp ↦ hp.1
  have hq₂ : ContinuousOn (fun p : ℝ × ℝ ↦ (gaussianReal 0 1).quantile p.2)
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
    hq_cont.comp continuousOn_snd fun _ hp ↦ hp.2
  have hbody : ContinuousOn (fun p : ℝ × ℝ ↦ (Real.sqrt (1 - ρ ^ 2))⁻¹ *
      Real.exp (-(ρ ^ 2 * ((gaussianReal 0 1).quantile p.1 ^ 2 +
          (gaussianReal 0 1).quantile p.2 ^ 2) -
        2 * ρ * (gaussianReal 0 1).quantile p.1 * (gaussianReal 0 1).quantile p.2) /
        (2 * (1 - ρ ^ 2)))) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
    continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      (((continuousOn_const.mul ((hq₁.pow 2).add (hq₂.pow 2))).sub
        ((continuousOn_const.mul hq₁).mul hq₂)).neg.div_const _))
  exact hbody.congr fun p hp ↦ gaussianCopulaDensity_of_mem_Ioo hρ hp.1 hp.2

private lemma quantile_stdNormal_lt_zero {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) (1 / 2)) :
    (gaussianReal 0 1).quantile u < 0 := by
  have hcdf := cdf_quantile_gaussianReal_zero_one ⟨hu.1, hu.2.trans (by norm_num)⟩
  have h0 : cdf (gaussianReal 0 1) (0 : ℝ) = 1 / 2 :=
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt.mp
    (by rw [hcdf, h0]; exact hu.2)

private lemma quantile_stdNormal_one_sub {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (gaussianReal 0 1).quantile (1 - u) = -(gaussianReal 0 1).quantile u :=
  (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).injective <| by
    rw [cdf_quantile_gaussianReal_zero_one ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩,
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg, cdf_quantile_gaussianReal_zero_one hu]

/-- **Erratum (`unique_info_camera_ready.tex`, line 1265)**: the literal printed expression
`paperLine1265Inverse` fails to invert `rosenblattForward` and disagrees with `rosenblattInverse`
on valid strictly positive continuous copula densities (`c_y₁ = c_y₂ = 1_{(0, 1)²}` and
`θ _ = gaussianCopulaDensity (1 / 2)`) at `v = (3 / 4, 1 / 4, 1 / 2)`. -/
theorem paperLine1265Inverse_erratum :
    let c_unif : ℝ × ℝ → ℝ := fun p ↦ if p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 then 1 else 0
    let θ : ℝ → ℝ × ℝ → ℝ := fun _ p ↦ gaussianCopulaDensity (1 / 2) p.1 p.2
    let v : ℝ × ℝ × ℝ := (3 / 4, 1 / 4, 1 / 2)
    IsCopulaDensity₂ c_unif ∧ ContinuousOn c_unif (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ∧
      (∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_unif p) ∧
      (∀ u_y, IsCopulaDensity₂ (θ u_y) ∧
        ContinuousOn (θ u_y) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ∧
        ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < θ u_y p) ∧
      rosenblattForward c_unif c_unif θ (paperLine1265Inverse c_unif c_unif θ v) ≠ v ∧
      paperLine1265Inverse c_unif c_unif θ v ≠ rosenblattInverse c_unif c_unif θ v := by
  intro c_unif θ v
  have hc_unif := isCopulaDensity₂_uniform
  have hcont_u := continuousOn_uniform
  have hpos_u : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_unif p := fun p hp ↦ by
    dsimp only [c_unif]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]; exact one_pos
  have hρ : (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hθ_all : ∀ u_y, IsCopulaDensity₂ (θ u_y) ∧
      ContinuousOn (θ u_y) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ∧
      ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < θ u_y p := fun _ ↦
    ⟨isCopulaDensity₂_gaussianCopulaDensity hρ, continuousOn_gaussianCopulaDensity hρ,
      fun p hp ↦ gaussianCopulaDensity_pos hρ hp.1 hp.2⟩
  refine ⟨hc_unif, hcont_u, hpos_u, hθ_all, ?_⟩
  have hcdf_u : ∀ {u_y u : ℝ}, u_y ∈ Ioo (0 : ℝ) 1 → u ∈ Ioo (0 : ℝ) 1 →
      copulaDensityCondCdf c_unif u_y u = u := fun {u_y u} huy hu ↦ by
    rw [copulaDensityCondCdf_apply, intervalIntegral.integral_of_le hu.1.le,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc,
      setIntegral_congr_fun (g := fun _ ↦ (1 : ℝ)) measurableSet_Ioo (fun t ht ↦ by
        dsimp only [c_unif]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨huy, ⟨ht.1, ht.2.trans hu.2⟩⟩ h]),
      setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo, sub_zero,
      max_eq_left hu.1.le]
  have hswap_u : (fun p : ℝ × ℝ ↦ c_unif (p.2, p.1)) = c_unif := by
    ext ⟨a, b⟩; simp [c_unif, and_comm]
  have hq_u : ∀ {u_y w : ℝ}, u_y ∈ Ioo (0 : ℝ) 1 → w ∈ Ioo (0 : ℝ) 1 →
      copulaDensityCondQuantile c_unif u_y w = w := fun {u_y w} huy hw ↦ by
    calc copulaDensityCondQuantile c_unif u_y w
        = copulaDensityCondQuantile c_unif u_y (copulaDensityCondCdf c_unif u_y w) := by
          rw [hcdf_u huy hw]
      _ = w := copulaDensityCondQuantile_copulaDensityCondCdf hc_unif hcont_u hpos_u huy hw
  have hv1 : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hvy : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hv2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let g : ℝ → ℝ := fun t ↦ gaussianCopulaDensity (1 / 2) (1 / 4) t
  have hpt : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), g (1 - t) < g t := fun t ht ↦ by
    have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
    have h1t : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht1.2, sub_lt_self 1 ht1.1⟩
    have hx := quantile_stdNormal_lt_zero (u := 1 / 4) ⟨by norm_num, by norm_num⟩
    have hy := quantile_stdNormal_lt_zero ht
    dsimp only [g]
    rw [gaussianCopulaDensity_of_mem_Ioo hρ hvy h1t, gaussianCopulaDensity_of_mem_Ioo hρ hvy ht1,
      quantile_stdNormal_one_sub ht1]
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_)
      (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))
    have hxy := mul_pos_of_neg_of_neg hx hy
    rw [neg_sq, mul_neg]
    refine div_lt_div_of_pos_right ?_ (by norm_num)
    linarith
  have hg_int := intervalIntegrable_gaussianCopulaDensity_right (1 / 2) (1 / 4)
  have hg_lo : IntervalIntegrable g volume 0 (1 / 2) := hg_int.mono_set
    (by rw [uIcc_of_le (by norm_num)]; exact Icc_subset_Icc (by norm_num) (by norm_num))
  have hg_hi : IntervalIntegrable g volume (1 / 2) 1 := hg_int.mono_set (by
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc (by norm_num) le_rfl)
  have hg_sub_int : IntervalIntegrable (fun t ↦ g (1 - t)) volume 0 (1 / 2) := by
    have h := (hg_hi.comp_sub_left 1).symm
    rwa [show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  have hsub_pos : 0 < ∫ t in (0 : ℝ)..(1 / 2), (g t - g (1 - t)) := by
    have hon : IntegrableOn (fun t ↦ g t - g (1 - t)) (Ioo (0 : ℝ) (1 / 2)) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
        (hg_lo.sub hg_sub_int)).congr_set_ae Ioo_ae_eq_Ioc
    rw [intervalIntegral.integral_of_le (by norm_num), ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine (setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioo).mpr
      (Eventually.of_forall fun t ht ↦ sub_nonneg.mpr (hpt t ht).le)) hon).mpr ?_
    have hsub : Ioo (0 : ℝ) (1 / 2) ⊆
        Function.support (fun t ↦ g t - g (1 - t)) ∩ Ioo (0 : ℝ) (1 / 2) := fun t ht ↦
      ⟨Function.mem_support.mpr (sub_pos.mpr (hpt t ht)).ne', ht⟩
    exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; norm_num) (measure_mono hsub)
  have hcomp_eq : ∫ t in (0 : ℝ)..(1 / 2), g (1 - t) = ∫ t in (1 / 2 : ℝ)..1, g t := by
    simpa only [sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
      intervalIntegral.integral_comp_sub_left (f := g) (a := (0 : ℝ)) (b := 1 / 2) 1
  have hsum : (∫ t in (0 : ℝ)..(1 / 2), g t) + ∫ t in (1 / 2 : ℝ)..1, g t = 1 := by
    rw [intervalIntegral.integral_add_adjacent_intervals hg_lo hg_hi,
      integral_gaussianCopulaDensity_right hρ hvy]
  have hlt : ∫ t in (0 : ℝ)..(1 / 2), g (1 - t) < ∫ t in (0 : ℝ)..(1 / 2), g t := by
    rw [intervalIntegral.integral_sub hg_lo hg_sub_int] at hsub_pos; linarith
  have hc_lt : 1 / 2 < copulaDensityCondCdf (θ (1 / 4)) (1 / 4) (1 / 2) := by
    rw [copulaDensityCondCdf_apply]
    change 1 / 2 < ∫ t in (0 : ℝ)..(1 / 2), g t
    linarith [hcomp_eq, hsum, hlt]
  have hsymm_g : ∀ t : ℝ, θ (1 / 4) (3 / 4, t) = g (1 - t) := fun t ↦ by
    change gaussianCopulaDensity (1 / 2) (3 / 4) t = gaussianCopulaDensity (1 / 2) (1 / 4) (1 - t)
    calc gaussianCopulaDensity (1 / 2) (3 / 4) t
        = gaussianCopulaDensity (-(1 / 2)) (3 / 4) (1 - t) :=
          (gaussianCopulaDensity_neg_corr (1 / 2) (3 / 4) t).symm
      _ = gaussianCopulaDensity (-(1 / 2)) (1 - t) (3 / 4) := gaussianCopulaDensity_symm _ _ _
      _ = gaussianCopulaDensity (1 / 2) (1 - t) (1 / 4) := by
          have h := gaussianCopulaDensity_neg_corr (1 / 2) (1 - t) (1 / 4)
          rwa [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at h
      _ = gaussianCopulaDensity (1 / 2) (1 / 4) (1 - t) := gaussianCopulaDensity_symm _ _ _
  have hc_gt : copulaDensityCondCdf (θ (1 / 4)) (3 / 4) (1 / 2) < 1 / 2 := by
    rw [copulaDensityCondCdf_apply]; simp_rw [hsymm_g]; linarith [hcomp_eq, hsum, hlt]
  have hp_lt : (paperLine1265Inverse c_unif c_unif θ v).2.2 < 1 / 2 := by
    have hq_mem := copulaDensityCondQuantile_mem_Ioo (hθ_all (1 / 4)).1 (hθ_all (1 / 4)).2.1
      (hθ_all (1 / 4)).2.2 hvy hv2
    rw [paperLine1265Inverse_apply, hswap_u, hq_u hv1 hvy, hcdf_u hv1 hvy, hq_u hvy hq_mem]
    have hsm := strictMonoOn_copulaDensityCondCdf (hθ_all (1 / 4)).1 (hθ_all (1 / 4)).2.1
      (hθ_all (1 / 4)).2.2 hvy
    have hq_eq := copulaDensityCondCdf_copulaDensityCondQuantile (hθ_all (1 / 4)).1
      (hθ_all (1 / 4)).2.1 (hθ_all (1 / 4)).2.2 hvy hv2
    by_contra hge; push Not at hge
    have hle := hsm.monotoneOn ⟨by norm_num, by norm_num⟩ (Ioo_subset_Icc_self hq_mem) hge
    linarith
  have hr_gt : 1 / 2 < (rosenblattInverse c_unif c_unif θ v).2.2 := by
    have hq_mem := copulaDensityCondQuantile_mem_Ioo (hθ_all (1 / 4)).1 (hθ_all (1 / 4)).2.1
      (hθ_all (1 / 4)).2.2 hv1 hv2
    rw [rosenblattInverse_apply, hswap_u, hq_u hv1 hvy, hcdf_u hvy hv1, hq_u hvy hq_mem]
    have hsm := strictMonoOn_copulaDensityCondCdf (hθ_all (1 / 4)).1 (hθ_all (1 / 4)).2.1
      (hθ_all (1 / 4)).2.2 hv1
    have hq_eq := copulaDensityCondCdf_copulaDensityCondQuantile (hθ_all (1 / 4)).1
      (hθ_all (1 / 4)).2.1 (hθ_all (1 / 4)).2.2 hv1 hv2
    by_contra hle; push Not at hle
    have hle' := hsm.monotoneOn (Ioo_subset_Icc_self hq_mem) ⟨by norm_num, by norm_num⟩ hle
    linarith
  have hne : paperLine1265Inverse c_unif c_unif θ v ≠ rosenblattInverse c_unif c_unif θ v :=
    fun heq ↦ by have := congrArg (fun x : ℝ × ℝ × ℝ ↦ x.2.2) heq; linarith
  refine ⟨fun hfwd ↦ hne ?_, hne⟩
  have hmem : paperLine1265Inverse c_unif c_unif θ v ∈
      Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
    rw [paperLine1265Inverse_apply, hswap_u, hq_u hv1 hvy, hcdf_u hv1 hvy]
    exact ⟨hvy, hv1, copulaDensityCondQuantile_mem_Ioo hc_unif hcont_u hpos_u hvy
      (copulaDensityCondQuantile_mem_Ioo (hθ_all (1 / 4)).1 (hθ_all (1 / 4)).2.1
        (hθ_all (1 / 4)).2.2 hvy hv2)⟩
  have hinv := congrArg (rosenblattInverse c_unif c_unif θ) hfwd
  rwa [rosenblattInverse_rosenblattForward hc_unif hcont_u hpos_u hc_unif hcont_u hpos_u
    (fun u_y _ ↦ (hθ_all u_y).1) (fun u_y _ ↦ (hθ_all u_y).2.1)
    (fun u_y _ ↦ (hθ_all u_y).2.2) hmem] at hinv

end AppendixCRosenblatt

section AppendixDInference

/-- **16-unit `tanh` neural parametrization (`app:inference`, line 1281)** of the conditional
Gaussian copula correlation `θ(u_y) = tanh (∑ i : Fin 16, w₂ i * tanh (w₁ i * u_y + b₁) + b₂)`.
-/
noncomputable def condCopulaTanhNet (w₁ w₂ : Fin 16 → ℝ) (b₁ b₂ u_y : ℝ) : ℝ :=
  Real.tanh (∑ i : Fin 16, w₂ i * Real.tanh (w₁ i * u_y + b₁) + b₂)

theorem condCopulaTanhNet_def (w₁ w₂ : Fin 16 → ℝ) (b₁ b₂ : ℝ) :
    condCopulaTanhNet w₁ w₂ b₁ b₂ =
      fun u_y ↦ Real.tanh (∑ i : Fin 16, w₂ i * Real.tanh (w₁ i * u_y + b₁) + b₂) := (rfl)

@[simp, grind =]
theorem condCopulaTanhNet_apply (w₁ w₂ : Fin 16 → ℝ) (b₁ b₂ u_y : ℝ) :
    condCopulaTanhNet w₁ w₂ b₁ b₂ u_y =
      Real.tanh (∑ i : Fin 16, w₂ i * Real.tanh (w₁ i * u_y + b₁) + b₂) := (rfl)

theorem continuous_condCopulaTanhNet (w₁ w₂ : Fin 16 → ℝ) (b₁ b₂ : ℝ) :
    Continuous (condCopulaTanhNet w₁ w₂ b₁ b₂) := by
  rw [condCopulaTanhNet_def]
  refine Real.continuous_tanh.comp ((continuous_finsetSum _ fun i _ ↦ ?_).add continuous_const)
  exact continuous_const.mul
    (Real.continuous_tanh.comp ((continuous_const.mul continuous_id).add continuous_const))

theorem measurable_condCopulaTanhNet (w₁ w₂ : Fin 16 → ℝ) (b₁ b₂ : ℝ) :
    Measurable (condCopulaTanhNet w₁ w₂ b₁ b₂) :=
  (continuous_condCopulaTanhNet w₁ w₂ b₁ b₂).measurable

theorem condCopulaTanhNet_mem_Ioo (w₁ w₂ : Fin 16 → ℝ) (b₁ b₂ u_y : ℝ) :
    condCopulaTanhNet w₁ w₂ b₁ b₂ u_y ∈ Ioo (-1 : ℝ) 1 := by
  rw [condCopulaTanhNet_apply]
  have hsq : Real.tanh (∑ i : Fin 16, w₂ i * Real.tanh (w₁ i * u_y + b₁) + b₂) ^ 2 < 1 := by
    have h := Real.one_sub_tanh_sq (∑ i : Fin 16, w₂ i * Real.tanh (w₁ i * u_y + b₁) + b₂)
    have hc : 0 < 1 / Real.cosh (∑ i : Fin 16, w₂ i * Real.tanh (w₁ i * u_y + b₁) + b₂) ^ 2 :=
      div_pos one_pos (sq_pos_of_pos (Real.cosh_pos _))
    linarith
  exact ⟨by nlinarith, by nlinarith⟩

theorem isCopulaDensity₂_gaussianCopulaDensity_condCopulaTanhNet (w₁ w₂ : Fin 16 → ℝ)
    (b₁ b₂ u_y : ℝ) :
    IsCopulaDensity₂ (fun p : ℝ × ℝ ↦
      gaussianCopulaDensity (condCopulaTanhNet w₁ w₂ b₁ b₂ u_y) p.1 p.2) :=
  isCopulaDensity₂_gaussianCopulaDensity (condCopulaTanhNet_mem_Ioo w₁ w₂ b₁ b₂ u_y)

theorem measurable_gaussianCopulaDensity_condCopulaTanhNet (w₁ w₂ : Fin 16 → ℝ) (b₁ b₂ : ℝ) :
    Measurable (fun q : ℝ × ℝ × ℝ ↦
      gaussianCopulaDensity (condCopulaTanhNet w₁ w₂ b₁ b₂ q.1) q.2.1 q.2.2) := by
  let ρ : ℝ × ℝ × ℝ → ℝ := fun q ↦ condCopulaTanhNet w₁ w₂ b₁ b₂ q.1
  have hρ_m : Measurable ρ := (measurable_condCopulaTanhNet w₁ w₂ b₁ b₂).comp measurable_fst
  have hq₁ : Measurable fun q : ℝ × ℝ × ℝ ↦ (gaussianReal 0 1).quantile q.2.1 :=
    (gaussianReal 0 1).measurable_quantile.comp (by fun_prop)
  have hq₂ : Measurable fun q : ℝ × ℝ × ℝ ↦ (gaussianReal 0 1).quantile q.2.2 :=
    (gaussianReal 0 1).measurable_quantile.comp (by fun_prop)
  have heq : (fun q : ℝ × ℝ × ℝ ↦ gaussianCopulaDensity (ρ q) q.2.1 q.2.2) =
      fun q ↦ if q.2.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2.2 ∈ Ioo (0 : ℝ) 1 then
        (Real.sqrt (1 - ρ q ^ 2))⁻¹ *
          Real.exp (-(ρ q ^ 2 * ((gaussianReal 0 1).quantile q.2.1 ^ 2 +
              (gaussianReal 0 1).quantile q.2.2 ^ 2) -
            2 * ρ q * (gaussianReal 0 1).quantile q.2.1 * (gaussianReal 0 1).quantile q.2.2) /
            (2 * (1 - ρ q ^ 2))) else 0 := by
    ext q
    by_cases h1 : q.2.1 ∈ Ioo (0 : ℝ) 1 <;> by_cases h2 : q.2.2 ∈ Ioo (0 : ℝ) 1
    · rw [gaussianCopulaDensity_of_mem_Ioo (condCopulaTanhNet_mem_Ioo w₁ w₂ b₁ b₂ q.1) h1 h2,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, h2⟩ h]
    · rw [gaussianCopulaDensity_of_notMem_right _ _ h2, ite_eq_right_iff.mpr fun h ↦ absurd h.2 h2]
    · rw [gaussianCopulaDensity_of_notMem_left _ h1, ite_eq_right_iff.mpr fun h ↦ absurd h.1 h1]
    · rw [gaussianCopulaDensity_of_notMem_left _ h1, ite_eq_right_iff.mpr fun h ↦ absurd h.1 h1]
  rw [heq]
  refine Measurable.ite ((measurableSet_Ioo.preimage (by fun_prop)).inter
    (measurableSet_Ioo.preimage (by fun_prop))) ?_ measurable_const
  exact ((measurable_const.sub (hρ_m.pow_const 2)).sqrt.inv).mul (Real.measurable_exp.comp
    ((((hρ_m.pow_const 2).mul ((hq₁.pow_const 2).add (hq₂.pow_const 2))).sub
      (((measurable_const.mul hρ_m).mul hq₁).mul hq₂)).neg.div
        (measurable_const.mul (measurable_const.sub (hρ_m.pow_const 2)))))

/-- **Logit link function (`app:inference`, line 1298)**: `z(u) = log (u / (1 - u))`. -/
noncomputable def logit (u : ℝ) : ℝ := Real.log (u / (1 - u))

theorem logit_def : logit = fun u : ℝ ↦ Real.log (u / (1 - u)) := (rfl)

@[simp, grind =]
theorem logit_apply (u : ℝ) : logit u = Real.log (u / (1 - u)) := (rfl)

theorem measurable_logit : Measurable logit :=
  (measurable_id.div (measurable_const.sub measurable_id)).log

theorem hasDerivAt_logit {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt logit (u⁻¹ + (1 - u)⁻¹) u := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have h1 := Real.hasDerivAt_log hu.1.ne'
  have h2 : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) (-(1 - u)⁻¹) u := by
    rw [show -(1 - u)⁻¹ = (1 - u)⁻¹ * (0 - 1) by ring]
    exact (Real.hasDerivAt_log h1u.ne').comp u
      ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u))
  have hd : HasDerivAt (fun y : ℝ ↦ Real.log y - Real.log (1 - y)) (u⁻¹ + (1 - u)⁻¹) u := by
    rw [← sub_neg_eq_add]
    exact h1.sub h2
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hu] with y hy
  rw [logit_apply, Real.log_div hy.1.ne' (sub_pos.mpr hy.2).ne']

theorem continuousOn_logit : ContinuousOn logit (Ioo (0 : ℝ) 1) := fun _ hu ↦
  (hasDerivAt_logit hu).continuousAt.continuousWithinAt

theorem strictMonoOn_logit : StrictMonoOn logit (Ioo (0 : ℝ) 1) := fun _ hx _ hy hxy ↦
  Real.log_lt_log (div_pos hx.1 (sub_pos.mpr hx.2))
    (by rw [div_lt_div_iff₀ (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)]; nlinarith)

theorem sigmoid_logit {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : Real.sigmoid (logit u) = u :=
  Real.sigmoid_log_div_one_sub hu.1 hu.2

theorem logit_sigmoid (x : ℝ) : logit (Real.sigmoid x) = x := Real.log_sigmoid_div_one_sub x

theorem inv_one_add_exp_neg_logit {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (1 + Real.exp (-logit u))⁻¹ = u := by
  rw [← Real.sigmoid_def, sigmoid_logit hu]

theorem logit_mem_range (x : ℝ) : x ∈ range logit := ⟨Real.sigmoid x, logit_sigmoid x⟩

theorem tendsto_logit_zero : Tendsto logit (𝓝[>] 0) atBot := by
  refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · have h0 : Tendsto (fun u : ℝ ↦ u / (1 - u)) (𝓝[>] 0) (𝓝 (0 / (1 - 0))) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).div
        (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)) (by norm_num)
    rwa [show (0 : ℝ) / (1 - 0) = 0 by norm_num] at h0
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with u hu0 hu1
    exact div_pos hu0 (sub_pos.mpr hu1)

theorem tendsto_logit_one : Tendsto logit (𝓝[<] 1) atTop := by
  refine Real.tendsto_log_atTop.comp ?_
  have h1u_lim : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝[<] 1) (𝓝 (1 - 1)) :=
    tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
  rw [sub_self] at h1u_lim
  have h1u : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨h1u_lim, by filter_upwards [self_mem_nhdsWithin] with u hu; exact sub_pos.mpr hu⟩
  have hmul := Filter.Tendsto.pos_mul_atTop zero_lt_one (tendsto_id.mono_left nhdsWithin_le_nhds)
    (tendsto_inv_nhdsGT_zero.comp h1u)
  rw [show (fun u : ℝ ↦ u / (1 - u)) = fun x ↦ id x * (1 - x)⁻¹ from
    funext fun _ ↦ div_eq_mul_inv _ _]
  exact hmul

/-- **Logistic-logit inference CDF (`R_φ`, line 1295)**:
`R_φ(u_y | u₁, u₂) = (1 + exp (-z(u_y) * a - b))⁻¹`. -/
noncomputable def logisticLogitCdf (a b u_y : ℝ) : ℝ :=
  (1 + Real.exp (-logit u_y * a - b))⁻¹

theorem logisticLogitCdf_def (a b : ℝ) :
    logisticLogitCdf a b = fun u_y ↦ (1 + Real.exp (-logit u_y * a - b))⁻¹ := (rfl)

@[simp, grind =]
theorem logisticLogitCdf_apply (a b u_y : ℝ) :
    logisticLogitCdf a b u_y = (1 + Real.exp (-logit u_y * a - b))⁻¹ := (rfl)

private lemma logisticLogitCdf_eq_sigmoid (a b u_y : ℝ) :
    logisticLogitCdf a b u_y = Real.sigmoid (a * logit u_y + b) := by
  rw [logisticLogitCdf_apply, Real.sigmoid_def]; congr 2; ring_nf

/-- **Logistic-logit inference density (`r_φ`, line 1300)**:
`r_φ(u_y | u₁, u₂) = R_φ (1 - R_φ) a (u_y⁻¹ + (1 - u_y)⁻¹)`. -/
noncomputable def logisticLogitDensity (a b u_y : ℝ) : ℝ :=
  logisticLogitCdf a b u_y * (1 - logisticLogitCdf a b u_y) * a * (u_y⁻¹ + (1 - u_y)⁻¹)

theorem logisticLogitDensity_def (a b : ℝ) :
    logisticLogitDensity a b = fun u_y ↦
      logisticLogitCdf a b u_y * (1 - logisticLogitCdf a b u_y) * a * (u_y⁻¹ + (1 - u_y)⁻¹) :=
  (rfl)

@[simp, grind =]
theorem logisticLogitDensity_apply (a b u_y : ℝ) :
    logisticLogitDensity a b u_y =
      logisticLogitCdf a b u_y * (1 - logisticLogitCdf a b u_y) * a * (u_y⁻¹ + (1 - u_y)⁻¹) :=
  (rfl)

/-- **Logistic-logit inverse CDF (`R_φ⁻¹`, line 1313)**:
`u_y(ε, u₁, u₂) = (1 + exp (-(z(ε) - b) / a))⁻¹`. -/
noncomputable def logisticLogitInvCdf (a b ε : ℝ) : ℝ :=
  (1 + Real.exp (-(logit ε - b) / a))⁻¹

theorem logisticLogitInvCdf_def (a b : ℝ) :
    logisticLogitInvCdf a b = fun ε ↦ (1 + Real.exp (-(logit ε - b) / a))⁻¹ := (rfl)

@[simp, grind =]
theorem logisticLogitInvCdf_apply (a b ε : ℝ) :
    logisticLogitInvCdf a b ε = (1 + Real.exp (-(logit ε - b) / a))⁻¹ := (rfl)

private lemma logisticLogitInvCdf_eq_sigmoid (a b ε : ℝ) :
    logisticLogitInvCdf a b ε = Real.sigmoid ((logit ε - b) / a) := by
  rw [logisticLogitInvCdf_apply, Real.sigmoid_def]; congr 2; ring

theorem logisticLogitCdf_mem_Ioo (a b : ℝ) {u_y : ℝ} (hu : u_y ∈ Ioo (0 : ℝ) 1) :
    logisticLogitCdf a b u_y ∈ Ioo (0 : ℝ) 1 := by
  have hq : 0 < u_y / (1 - u_y) := div_pos hu.1 (sub_pos.mpr hu.2)
  have hpos : 0 < (u_y / (1 - u_y)) ^ (-a) * Real.exp (-b) :=
    mul_pos (Real.rpow_pos_of_pos hq (-a)) (Real.exp_pos (-b))
  rw [logisticLogitCdf_apply, logit_apply, show -Real.log (u_y / (1 - u_y)) * a - b =
      Real.log (u_y / (1 - u_y)) * (-a) + (-b) by ring, Real.exp_add,
    ← Real.rpow_def_of_pos hq (-a)]
  exact ⟨inv_pos.mpr (add_pos one_pos hpos), inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 hpos)⟩

theorem logisticLogitInvCdf_mem_Ioo {a b ε : ℝ} (ha : 0 < a) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    logisticLogitInvCdf a b ε ∈ Ioo (0 : ℝ) 1 := by
  have hq : 0 < ε / (1 - ε) := div_pos hε.1 (sub_pos.mpr hε.2)
  have harg : Real.log (ε / (1 - ε)) * (-a⁻¹) + b / a = -(logit ε - b) / a := by
    refine (eq_div_iff ha.ne').mpr ?_
    calc (Real.log (ε / (1 - ε)) * (-a⁻¹) + b / a) * a
        = Real.log (ε / (1 - ε)) * (-(a⁻¹ * a)) + b / a * a := by ring
      _ = Real.log (ε / (1 - ε)) * (-1) + b := by
        rw [inv_mul_cancel₀ ha.ne', div_mul_cancel₀ b ha.ne']
      _ = -(logit ε - b) := by rw [logit_apply]; ring
  have hpos : 0 < (ε / (1 - ε)) ^ (-a⁻¹) * Real.exp (b / a) :=
    mul_pos (Real.rpow_pos_of_pos hq (-a⁻¹)) (Real.exp_pos (b / a))
  rw [logisticLogitInvCdf_apply, ← harg, Real.exp_add, ← Real.rpow_def_of_pos hq (-a⁻¹)]
  exact ⟨inv_pos.mpr (add_pos one_pos hpos), inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 hpos)⟩

theorem measurable_logisticLogitCdf (a b : ℝ) : Measurable (logisticLogitCdf a b) := by
  rw [logisticLogitCdf_def]
  exact (measurable_const.add
    (((measurable_logit.neg.mul measurable_const).sub measurable_const).exp)).inv

theorem measurable_logisticLogitDensity (a b : ℝ) : Measurable (logisticLogitDensity a b) := by
  rw [logisticLogitDensity_def]
  have hm := measurable_logisticLogitCdf a b
  exact ((hm.mul (measurable_const.sub hm)).mul measurable_const).mul
    (measurable_id.inv.add (measurable_const.sub measurable_id).inv)

theorem measurable_logisticLogitDensity_uncurry {a b : ℝ → ℝ → ℝ}
    (ha_m : Measurable (Function.uncurry a)) (hb_m : Measurable (Function.uncurry b)) :
    Measurable (fun q : ℝ × ℝ × ℝ ↦ logisticLogitDensity (a q.2.1 q.2.2) (b q.2.1 q.2.2) q.1) := by
  have ha : Measurable fun q : ℝ × ℝ × ℝ ↦ a q.2.1 q.2.2 := ha_m.comp measurable_snd
  have hb : Measurable fun q : ℝ × ℝ × ℝ ↦ b q.2.1 q.2.2 := hb_m.comp measurable_snd
  have hR := ((measurable_const (a := (1 : ℝ))).add
    ((((measurable_logit.comp measurable_fst).neg.mul ha).sub hb).exp)).inv
  exact ((hR.mul (measurable_const.sub hR)).mul ha).mul
    ((measurable_fst.inv).add ((measurable_const.sub measurable_fst).inv))

theorem measurable_logisticLogitInvCdf (a b : ℝ) : Measurable (logisticLogitInvCdf a b) := by
  rw [logisticLogitInvCdf_def]
  exact (measurable_const.add
    ((((measurable_logit.sub measurable_const).neg).div_const a).exp)).inv

theorem logisticLogitDensity_pos {a b u_y : ℝ} (ha : 0 < a) (hu : u_y ∈ Ioo (0 : ℝ) 1) :
    0 < logisticLogitDensity a b u_y := by
  have hmem := logisticLogitCdf_mem_Ioo a b hu
  rw [logisticLogitDensity_apply]
  exact mul_pos (mul_pos (mul_pos hmem.1 (sub_pos.mpr hmem.2)) ha)
    (add_pos (inv_pos.mpr hu.1) (inv_pos.mpr (sub_pos.mpr hu.2)))

theorem hasDerivAt_logisticLogitCdf (a b : ℝ) {u_y : ℝ} (hu : u_y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (logisticLogitCdf a b) (logisticLogitDensity a b u_y) u_y := by
  have hs := (Real.hasDerivAt_sigmoid (a * logit u_y + b)).comp u_y
    (((hasDerivAt_logit hu).const_mul a).add_const b)
  rw [show Real.sigmoid ∘ (fun x ↦ a * logit x + b) = logisticLogitCdf a b from
    funext fun x ↦ (logisticLogitCdf_eq_sigmoid a b x).symm] at hs
  convert hs using 1; rw [logisticLogitDensity_apply, logisticLogitCdf_eq_sigmoid]; ring

theorem strictMonoOn_logisticLogitCdf {a : ℝ} (ha : 0 < a) (b : ℝ) :
    StrictMonoOn (logisticLogitCdf a b) (Ioo (0 : ℝ) 1) := fun _ hx _ hy hxy ↦ by
  rw [logisticLogitCdf_eq_sigmoid, logisticLogitCdf_eq_sigmoid]
  exact Real.sigmoid_strictMono
    (by linarith [mul_lt_mul_of_pos_left (strictMonoOn_logit hx hy hxy) ha])

theorem tendsto_logisticLogitCdf_zero {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (logisticLogitCdf a b) (𝓝[>] 0) (𝓝 0) := by
  rw [show logisticLogitCdf a b = fun u_y ↦ Real.sigmoid (a * logit u_y + b) from
    funext (logisticLogitCdf_eq_sigmoid a b)]
  exact Real.tendsto_sigmoid_atBot.comp
    (Tendsto.atBot_add (Tendsto.const_mul_atBot ha tendsto_logit_zero) tendsto_const_nhds)

theorem tendsto_logisticLogitCdf_one {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (logisticLogitCdf a b) (𝓝[<] 1) (𝓝 1) := by
  rw [show logisticLogitCdf a b = fun u_y ↦ Real.sigmoid (a * logit u_y + b) from
    funext (logisticLogitCdf_eq_sigmoid a b)]
  exact Real.tendsto_sigmoid_atTop.comp
    (Tendsto.atTop_add (Tendsto.const_mul_atTop ha tendsto_logit_one) tendsto_const_nhds)

theorem logisticLogitInvCdf_logisticLogitCdf {a b u_y : ℝ} (ha : 0 < a)
    (hu : u_y ∈ Ioo (0 : ℝ) 1) :
    logisticLogitInvCdf a b (logisticLogitCdf a b u_y) = u_y := by
  rw [logisticLogitInvCdf_eq_sigmoid, logisticLogitCdf_eq_sigmoid, logit_sigmoid,
    add_sub_cancel_right, mul_div_cancel_left₀ _ ha.ne', sigmoid_logit hu]

theorem logisticLogitCdf_logisticLogitInvCdf {a b ε : ℝ} (ha : 0 < a) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    logisticLogitCdf a b (logisticLogitInvCdf a b ε) = ε := by
  rw [logisticLogitCdf_eq_sigmoid, logisticLogitInvCdf_eq_sigmoid, logit_sigmoid,
    mul_div_cancel₀ _ ha.ne', sub_add_cancel, sigmoid_logit hε]

private lemma bijOn_logisticLogitCdf {a : ℝ} (ha : 0 < a) (b : ℝ) :
    BijOn (logisticLogitCdf a b) (Ioo (0 : ℝ) 1) (Ioo (0 : ℝ) 1) :=
  ⟨fun _ hu ↦ logisticLogitCdf_mem_Ioo a b hu,
    (strictMonoOn_logisticLogitCdf ha b).injOn,
    fun ε hε ↦ ⟨logisticLogitInvCdf a b ε, logisticLogitInvCdf_mem_Ioo ha hε,
      logisticLogitCdf_logisticLogitInvCdf ha hε⟩⟩

private lemma map_logisticLogitCdf_withDensity {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity
        fun u_y ↦ ENNReal.ofReal (logisticLogitDensity a b u_y)).map (logisticLogitCdf a b) =
      volume.restrict (Ioo (0 : ℝ) 1) := by
  have hcov := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul
    (φ := logisticLogitCdf a b) (φ' := logisticLogitDensity a b) (f := fun _ ↦ (1 : ℝ≥0∞))
    measurableSet_Ioo (fun u hu ↦ (hasDerivAt_logisticLogitCdf a b hu).hasDerivWithinAt)
    (strictMonoOn_logisticLogitCdf ha b).injOn
  rw [(bijOn_logisticLogitCdf ha b).image_eq,
    show (fun _ : ℝ ↦ (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one] at hcov
  rwa [show (volume.restrict (Ioo (0 : ℝ) 1)).withDensity
        (fun u ↦ ENNReal.ofReal |logisticLogitDensity a b u| * 1) =
      (volume.restrict (Ioo (0 : ℝ) 1)).withDensity
        fun u ↦ ENNReal.ofReal (logisticLogitDensity a b u) from
    withDensity_congr_ae ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun u hu ↦
      by dsimp only; rw [mul_one, abs_of_nonneg (logisticLogitDensity_pos ha hu).le]))] at hcov

private lemma lintegral_Ioo_logisticLogitDensity_eq_one {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫⁻ u_y in Ioo (0 : ℝ) 1, ENNReal.ofReal (logisticLogitDensity a b u_y) = 1 := by
  have h := congrArg (fun ν : Measure ℝ ↦ ν univ) (map_logisticLogitCdf_withDensity ha b)
  rw [Measure.map_apply (measurable_logisticLogitCdf a b) MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, Measure.restrict_apply_univ,
    Real.volume_Ioo, sub_zero, ENNReal.ofReal_one] at h
  exact h

theorem integrableOn_Ioo_logisticLogitDensity {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IntegrableOn (logisticLogitDensity a b) (Ioo (0 : ℝ) 1) volume := by
  refine ⟨(measurable_logisticLogitDensity a b).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_congr_ae ((ae_restrict_iff' measurableSet_Ioo).mpr
    (Eventually.of_forall fun u hu ↦ Real.eNorm_eq_ofReal (logisticLogitDensity_pos ha hu).le)),
    lintegral_Ioo_logisticLogitDensity_eq_one ha b]
  exact ENNReal.one_lt_top

theorem integral_Ioo_logisticLogitDensity_eq_one {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫ u_y in Ioo (0 : ℝ) 1, logisticLogitDensity a b u_y = 1 := by
  have hof := ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioo_logisticLogitDensity ha b)
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun u hu ↦
      (logisticLogitDensity_pos ha hu).le))
  rw [lintegral_Ioo_logisticLogitDensity_eq_one ha b] at hof
  have hnn : 0 ≤ ∫ u_y in Ioo (0 : ℝ) 1, logisticLogitDensity a b u_y :=
    setIntegral_nonneg measurableSet_Ioo fun u hu ↦ (logisticLogitDensity_pos ha hu).le
  simpa only [ENNReal.toReal_ofReal hnn, ENNReal.toReal_one] using congrArg ENNReal.toReal hof

theorem intervalIntegral_logisticLogitDensity_eq_one {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫ u_y in (0 : ℝ)..1, logisticLogitDensity a b u_y = 1 := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
    integral_Ioo_logisticLogitDensity_eq_one ha b]

theorem isConditionalInferenceDensity_logisticLogitDensity {a b : ℝ → ℝ → ℝ}
    (ha_pos : ∀ u₁ ∈ Ioo (0 : ℝ) 1, ∀ u₂ ∈ Ioo (0 : ℝ) 1, 0 < a u₁ u₂) :
    IsConditionalInferenceDensity
      (fun u_y p ↦ logisticLogitDensity (a p.1 p.2) (b p.1 p.2) u_y) :=
  isConditionalInferenceDensity_iff.mpr fun u₁ hu₁ u₂ hu₂ ↦
    ⟨measurable_logisticLogitDensity (a u₁ u₂) (b u₁ u₂),
      fun _ huy ↦ logisticLogitDensity_pos (ha_pos u₁ hu₁ u₂ hu₂) huy,
      intervalIntegral_logisticLogitDensity_eq_one (ha_pos u₁ hu₁ u₂ hu₂) (b u₁ u₂)⟩

/-- **Reparametrized inference sampling (`app:inference`, lines 1308–1315)**: pushing
`Unif(0, 1)` forward by `logisticLogitInvCdf (a u₁ u₂) (b u₁ u₂)` produces
`inferenceConditionalMeasure` for `logisticLogitDensity`. -/
theorem map_logisticLogitInvCdf_eq_inferenceConditionalMeasure {a b : ℝ → ℝ → ℝ}
    {u₁ u₂ : ℝ} (ha : 0 < a u₁ u₂) :
    (volume.restrict (Ioo (0 : ℝ) 1)).map (logisticLogitInvCdf (a u₁ u₂) (b u₁ u₂)) =
      inferenceConditionalMeasure
        (fun u_y p ↦ logisticLogitDensity (a p.1 p.2) (b p.1 p.2) u_y) u₁ u₂ := by
  rw [inferenceConditionalMeasure_def]
  have hcomp := congrArg (Measure.map (logisticLogitInvCdf (a u₁ u₂) (b u₁ u₂)))
    (map_logisticLogitCdf_withDensity ha (b u₁ u₂))
  rw [Measure.map_map (measurable_logisticLogitInvCdf (a u₁ u₂) (b u₁ u₂))
      (measurable_logisticLogitCdf (a u₁ u₂) (b u₁ u₂))] at hcomp
  have hae : (logisticLogitInvCdf (a u₁ u₂) (b u₁ u₂) ∘
      logisticLogitCdf (a u₁ u₂) (b u₁ u₂)) =ᵐ[
      (volume.restrict (Ioo (0 : ℝ) 1)).withDensity
        fun u ↦ ENNReal.ofReal (logisticLogitDensity (a u₁ u₂) (b u₁ u₂) u)] id :=
    (withDensity_absolutelyContinuous _ _).ae_le
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun _ hu ↦
        logisticLogitInvCdf_logisticLogitCdf ha hu))
  rw [Measure.map_congr hae, Measure.map_id] at hcomp
  exact hcomp.symm

/-- **Joint non-vacuity connecting Appendices C and D to `VariationalBound`**:
the 16-unit `tanh` conditional copula net `condCopulaTanhNet`, `pairCopulaDensity₃`, and
`logisticLogitDensity` jointly instantiate `IsCopulaDensity₃`, `IsConditionalInferenceDensity`,
pushforward sampling equivalence, and `variationalLowerBound_le_log`. -/
theorem variationalLowerBound_le_log_condCopulaTanhNet_witness {A : ℕ} (hA : 0 < A) :
    let w₁ : Fin 16 → ℝ := fun _ ↦ 1
    let w₂ : Fin 16 → ℝ := fun _ ↦ 1 / 32
    let c_unif : ℝ × ℝ → ℝ := fun p ↦ if p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 then 1 else 0
    let θ : ℝ → ℝ × ℝ → ℝ := fun u_y p ↦
      gaussianCopulaDensity (condCopulaTanhNet w₁ w₂ 0 0 u_y) p.1 p.2
    let c_θ : ℝ × ℝ × ℝ → ℝ := pairCopulaDensity₃ c_unif c_unif θ
    let a : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let b : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let r_φ : ℝ → ℝ × ℝ → ℝ := fun u_y p ↦
      logisticLogitDensity (a p.1 p.2) (b p.1 p.2) u_y
    IsCopulaDensity₃ c_θ ∧ IsConditionalInferenceDensity r_φ ∧
      (volume.restrict (Ioo (0 : ℝ) 1)).map (logisticLogitInvCdf (a (1 / 2) (1 / 2))
        (b (1 / 2) (1 / 2))) = inferenceConditionalMeasure r_φ (1 / 2) (1 / 2) ∧
      variationalLowerBound A c_θ r_φ (1 / 2) (1 / 2) ≤
        Real.log (IsCopulaDensity₃.marginal₂₃ c_θ (1 / 2, 1 / 2)) := by
  intro w₁ w₂ c_unif θ c_θ a b r_φ
  have hc_unif := isCopulaDensity₂_uniform
  have hcont_u := continuousOn_uniform
  have hpos_u : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < c_unif p := fun p hp ↦ by
    dsimp only [c_unif]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]; exact one_pos
  have hc_θ : IsCopulaDensity₃ c_θ := isCopulaDensity₃_pairCopulaDensity₃_aux hc_unif hcont_u
    hpos_u hc_unif hcont_u hpos_u (measurable_gaussianCopulaDensity_condCopulaTanhNet w₁ w₂ 0 0)
    fun u_y _ ↦ isCopulaDensity₂_gaussianCopulaDensity_condCopulaTanhNet w₁ w₂ 0 0 u_y
  have hr_φ : IsConditionalInferenceDensity r_φ :=
    isConditionalInferenceDensity_logisticLogitDensity fun _ _ _ _ ↦ one_pos
  have hmap := map_logisticLogitInvCdf_eq_inferenceConditionalMeasure (a := a) (b := b)
    (u₁ := 1 / 2) (u₂ := 1 / 2) one_pos
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hcdf_half : ∀ u_y ∈ Ioo (0 : ℝ) 1, copulaDensityCondCdf c_unif u_y (1 / 2) = 1 / 2 :=
    fun u_y huy ↦ by
      rw [copulaDensityCondCdf_apply, intervalIntegral.integral_of_le (by norm_num),
        ← setIntegral_congr_set Ioo_ae_eq_Ioc,
        setIntegral_congr_fun (g := fun _ ↦ (1 : ℝ)) measurableSet_Ioo (fun t ht ↦ by
          dsimp only [c_unif]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨huy, ⟨ht.1, ht.2.trans hhalf.2⟩⟩ h]),
        setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo, sub_zero,
        max_eq_left (by norm_num)]
  have hρ_bd : ∀ u_y : ℝ, |condCopulaTanhNet w₁ w₂ 0 0 u_y| ≤ Real.tanh (1 / 2) := fun u_y ↦ by
    have hsum_bd : |∑ i : Fin 16, w₂ i * Real.tanh (w₁ i * u_y + 0) + 0| ≤ 1 / 2 := by
      rw [add_zero]
      calc |∑ i : Fin 16, (1 / 32 : ℝ) * Real.tanh (1 * u_y + 0)|
          ≤ ∑ i : Fin 16, |(1 / 32 : ℝ) * Real.tanh (1 * u_y + 0)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin 16, (1 / 32 : ℝ) := Finset.sum_le_sum fun _ _ ↦ by
            have ht : |Real.tanh (1 * u_y + 0)| ≤ 1 := by
              have h1 := Real.one_sub_tanh_sq (1 * u_y + 0)
              have h2 : 0 < 1 / Real.cosh (1 * u_y + 0) ^ 2 :=
                div_pos one_pos (sq_pos_of_pos (Real.cosh_pos _))
              exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 32)]
            exact mul_le_of_le_one_right (by norm_num) ht
        _ = 1 / 2 := by norm_num
    obtain ⟨hlo, hhi⟩ := abs_le.mp hsum_bd
    rw [condCopulaTanhNet_apply, abs_le]
    refine ⟨?_, Real.tanh_strictMono.monotone hhi⟩
    calc -Real.tanh (1 / 2) = Real.tanh (-(1 / 2)) := (Real.tanh_neg (1 / 2)).symm
      _ ≤ Real.tanh (∑ i : Fin 16, w₂ i * Real.tanh (w₁ i * u_y + 0) + 0) :=
          Real.tanh_strictMono.monotone hlo
  let m₀ : ℝ := 1 - Real.tanh (1 / 2) ^ 2
  have hm₀ : 0 < m₀ := by dsimp [m₀]; rw [Real.one_sub_tanh_sq]; positivity
  have hc_bd : ∀ u_y ∈ Ioo (0 : ℝ) 1,
      1 ≤ c_θ (u_y, 1 / 2, 1 / 2) ∧ c_θ (u_y, 1 / 2, 1 / 2) ≤ (Real.sqrt m₀)⁻¹ := by
    intro u_y huy
    have hc_eq : c_θ (u_y, 1 / 2, 1 / 2) =
        gaussianCopulaDensity (condCopulaTanhNet w₁ w₂ 0 0 u_y) (1 / 2) (1 / 2) := by
      dsimp only [c_θ]
      rw [pairCopulaDensity₃_of_mem_Ioo (u := (u_y, 1 / 2, 1 / 2)) ⟨huy, hhalf, hhalf⟩]
      have hc_val : c_unif (u_y, 1 / 2) = 1 := by
        dsimp only [c_unif]; exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨huy, hhalf⟩ h
      rw [hc_val, one_mul, one_mul, hcdf_half u_y huy]
    rw [hc_eq, gaussianCopulaDensity_one_half (condCopulaTanhNet_mem_Ioo w₁ w₂ 0 0 u_y)]
    have hsq : condCopulaTanhNet w₁ w₂ 0 0 u_y ^ 2 ≤ Real.tanh (1 / 2) ^ 2 := by
      rw [← sq_abs (condCopulaTanhNet w₁ w₂ 0 0 u_y)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hρ_bd u_y) 2
    have hm_le : m₀ ≤ 1 - condCopulaTanhNet w₁ w₂ 0 0 u_y ^ 2 := by dsimp [m₀]; linarith
    refine ⟨(one_le_inv₀ (Real.sqrt_pos.mpr (lt_of_lt_of_le hm₀ hm_le))).mpr
        (Real.sqrt_le_one.mpr (sub_le_self 1 (sq_nonneg _))),
      inv_anti₀ (Real.sqrt_pos.mpr hm₀) (Real.sqrt_le_sqrt hm_le)⟩
  have hr_bd : ∀ u_y ∈ Ioo (0 : ℝ) 1,
      Real.exp (-1) ≤ r_φ u_y (1 / 2, 1 / 2) ∧ r_φ u_y (1 / 2, 1 / 2) ≤ Real.exp 1 := by
    intro u_y huy
    have h1u : 0 < 1 - u_y := sub_pos.mpr huy.2
    have hexp_log : Real.exp (-logit u_y) = (1 - u_y) / u_y := by
      rw [logit_apply, Real.exp_neg, Real.exp_log (div_pos huy.1 h1u), inv_div]
    have hR : logisticLogitCdf 1 1 u_y = u_y / (u_y + (1 - u_y) * Real.exp (-1)) := by
      rw [logisticLogitCdf_apply, mul_one, sub_eq_add_neg, Real.exp_add, hexp_log]
      field_simp [huy.1.ne']
    have hu0 : 0 < u_y := huy.1
    have hden_pos : 0 < u_y + (1 - u_y) * Real.exp (-1) := by positivity
    have hexp1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hden_lo : Real.exp (-1) ≤ u_y + (1 - u_y) * Real.exp (-1) := by nlinarith [huy.1, h1u]
    have hden_hi : u_y + (1 - u_y) * Real.exp (-1) ≤ 1 := by nlinarith [huy.1, h1u]
    have hreq : r_φ u_y (1 / 2, 1 / 2) =
        Real.exp (-1) / (u_y + (1 - u_y) * Real.exp (-1)) ^ 2 := by
      change logisticLogitDensity 1 1 u_y = _
      rw [logisticLogitDensity_apply, hR]; field_simp [huy.1.ne', h1u.ne', hden_pos.ne']; ring
    rw [hreq]
    refine ⟨(le_div_iff₀ (sq_pos_of_pos hden_pos)).mpr
        (mul_le_of_le_one_right (Real.exp_pos _).le (pow_le_one₀ hden_pos.le hden_hi)),
      (div_le_iff₀ (sq_pos_of_pos hden_pos)).mpr ?_⟩
    calc Real.exp (-1) = Real.exp 1 * Real.exp (-1) ^ 2 := by
          rw [sq, ← mul_assoc, ← Real.exp_add]; norm_num
      _ ≤ Real.exp 1 * (u_y + (1 - u_y) * Real.exp (-1)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hden_lo 2)
            (Real.exp_pos _).le
  have hc_pos : ∀ᵐ u_y ∂(volume.restrict (Ioo (0 : ℝ) 1)), 0 < c_θ (u_y, 1 / 2, 1 / 2) :=
    (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun u_y huy ↦
      lt_of_lt_of_le one_pos (hc_bd u_y huy).1)
  have hc_int : IntegrableOn (fun u_y ↦ c_θ (u_y, 1 / 2, 1 / 2)) (Ioo (0 : ℝ) 1) volume := by
    have _ : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    refine Integrable.of_bound
      (hc_θ.measurable.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      ((Real.sqrt m₀)⁻¹) ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall
        fun u_y huy ↦ by
          rw [Real.norm_of_nonneg (lt_of_lt_of_le one_pos (hc_bd u_y huy).1).le]
          exact (hc_bd u_y huy).2))
  have hm_pos : 0 < IsCopulaDensity₃.marginal₂₃ c_θ (1 / 2, 1 / 2) := by
    rw [IsCopulaDensity₃.marginal₂₃_def, intervalIntegral.integral_of_le zero_le_one,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hconst := setIntegral_const (μ := volume) (s := Ioo (0 : ℝ) 1) (1 : ℝ)
    simp only [smul_eq_mul, mul_one, Real.volume_real_Ioo, sub_zero,
      max_eq_left zero_le_one] at hconst
    have h1_le : (∫ _x in Ioo (0 : ℝ) 1, (1 : ℝ)) ≤
        ∫ u_y in Ioo (0 : ℝ) 1, c_θ (u_y, 1 / 2, 1 / 2) :=
      setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Ioo]; exact
        ENNReal.ofReal_ne_top)) hc_int measurableSet_Ioo fun u_y huy ↦ (hc_bd u_y huy).1
    linarith [hconst, h1_le]
  have hlog_int : Integrable (fun u_y ↦ Real.log (c_θ (u_y, 1 / 2, 1 / 2) / r_φ u_y (1 / 2, 1 / 2)))
      (inferenceConditionalMeasure r_φ (1 / 2) (1 / 2)) := by
    have _ := isProbabilityMeasure_inferenceConditionalMeasure hr_φ hhalf hhalf
    have hlog_m : Measurable fun u_y ↦
        Real.log (c_θ (u_y, 1 / 2, 1 / 2) / r_φ u_y (1 / 2, 1 / 2)) :=
      ((hc_θ.measurable.comp (measurable_id.prodMk measurable_const)).div
        (hr_φ.measurable hhalf hhalf)).log
    let C : ℝ := max |Real.log (Real.exp (-1) / Real.exp 1)|
      |Real.log ((Real.sqrt m₀)⁻¹ / Real.exp (-1))|
    refine Integrable.of_bound hlog_m.aestronglyMeasurable C ?_
    rw [inferenceConditionalMeasure_def]
    refine (withDensity_absolutelyContinuous _ _).ae_le
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun u_y huy ↦ ?_))
    have hlo_le : Real.exp (-1) / Real.exp 1 ≤
        c_θ (u_y, 1 / 2, 1 / 2) / r_φ u_y (1 / 2, 1 / 2) := by
      have hexp_le : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      exact div_le_div₀ (by linarith [(hc_bd u_y huy).1]) (hexp_le.trans (hc_bd u_y huy).1)
        (hr_φ.pos hhalf hhalf huy) (hr_bd u_y huy).2
    have hhi_le : c_θ (u_y, 1 / 2, 1 / 2) / r_φ u_y (1 / 2, 1 / 2) ≤
        (Real.sqrt m₀)⁻¹ / Real.exp (-1) :=
      div_le_div₀ (inv_nonneg.mpr (Real.sqrt_nonneg m₀)) (hc_bd u_y huy).2
        (Real.exp_pos _) (hr_bd u_y huy).1
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by
        calc -C ≤ -|Real.log (Real.exp (-1) / Real.exp 1)| := neg_le_neg (le_max_left _ _)
          _ ≤ Real.log (Real.exp (-1) / Real.exp 1) := neg_abs_le _
          _ ≤ Real.log (c_θ (u_y, 1 / 2, 1 / 2) / r_φ u_y (1 / 2, 1 / 2)) :=
              Real.log_le_log (by positivity) hlo_le,
      by
        calc Real.log (c_θ (u_y, 1 / 2, 1 / 2) / r_φ u_y (1 / 2, 1 / 2))
            ≤ Real.log ((Real.sqrt m₀)⁻¹ / Real.exp (-1)) :=
              Real.log_le_log (div_pos (lt_of_lt_of_le one_pos (hc_bd u_y huy).1)
                (lt_of_lt_of_le (Real.exp_pos _) (hr_bd u_y huy).1)) hhi_le
          _ ≤ |Real.log ((Real.sqrt m₀)⁻¹ / Real.exp (-1))| := le_abs_self _
          _ ≤ C := le_max_right _ _⟩
  exact ⟨hc_θ, hr_φ, hmap,
    variationalLowerBound_le_log hA hc_θ hr_φ hhalf hhalf hc_pos hm_pos hlog_int⟩

end AppendixDInference

end Papers.arxiv_2102_00218
