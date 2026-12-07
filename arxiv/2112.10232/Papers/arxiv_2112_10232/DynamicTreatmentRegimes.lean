module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Cella, Ryan Martin, "Direct and
   approximately valid probabilistic inference on a class of statistical functionals",
   arXiv:2112.10232 (v2), https://arxiv.org/abs/2112.10232, DOI:
   https://doi.org/10.1016/j.ijar.2022.09.011. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Causal.PotentialOutcome
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Papers.arxiv_2112_10232.BootstrapDefs

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Independence.Conditional

/-!
# Dynamic Treatment Regimes: Causal Identification, Q-Learning, and Optimal Regimes

Formalizes Section 5 of `arXiv:2112.10232v2` under standard Lean axioms on canonical
`PaperLib.Statistics.Causal.PotentialOutcome` carriers (`ProbabilityTheory.realizedOutcome`,
`ProbabilityTheory.IsUnconfounded`, `ProbabilityTheory.propensityScore`) for binary treatments.

## Main declarations

- `Papers.arxiv_2112_10232.regimePotentialOutcome`, `Papers.arxiv_2112_10232.regimeValue`
- `Papers.arxiv_2112_10232.condExp_potentialOutcome_true_ae_eq_Q`,
  `Papers.arxiv_2112_10232.condExp_potentialOutcome_false_ae_eq_Q`,
  `Papers.arxiv_2112_10232.regimeValue_eq_integral_Q`
- `Papers.arxiv_2112_10232.qLearningLoss`, `Papers.arxiv_2112_10232.linearQFunction`,
  `Papers.arxiv_2112_10232.populationRisk_qLearningLoss_sub`,
  `Papers.arxiv_2112_10232.isPopulationRiskMinimizer_qLearningLoss`
- `Papers.arxiv_2112_10232.IsOptimalRegime`, `Papers.arxiv_2112_10232.optimalQRegime`,
  `Papers.arxiv_2112_10232.regimeValue_optimalQRegime_eq_integral_max`,
  `Papers.arxiv_2112_10232.isOptimalRegime_optimalQRegime`,
  `Papers.arxiv_2112_10232.exists_dtr_causal_qLearning_witness`

## Source correspondence

- `Revision1.tex` `\label{ss:backgroundregime}`, `\label{eq:potout}` (L691–722) —
  `regimePotentialOutcome`, `regimePotentialOutcome_eq_add`, `regimeValue`
- `Revision1.tex` `\label{ss:valueregime}`, `\label{sss:valueregime2}` (L723–804) —
  `condExp_potentialOutcome_true_ae_eq_Q`, `condExp_potentialOutcome_false_ae_eq_Q`,
  `regimeValue_eq_integral_Q`, `qLearningLoss`, `isPopulationRiskMinimizer_qLearningLoss`,
  `linearQFunction`, `treatmentEffectFeature_hypertensionTrueTheta`, `regimeValueFeature`
- `Revision1.tex` `\label{ss:optregime}`, `\label{eq:optregimedef}`–`\label{eq:dstarex}` (L815–869)
  — `IsOptimalRegime`, `optimalQRegime`, `regimeValue_optimalQRegime_eq_integral_max`,
  `isOptimalRegime_optimalQRegime`, `regimeValue_optimalQRegime_linearQFunction`,
  `marginalOracleUpperProb_optimalRegimeValueFeature`,
  `marginalBootUpperProb_optimalRegimeValueFeature`, `exists_dtr_causal_qLearning_witness`
-/

public section

namespace Papers.arxiv_2112_10232

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

/-! ### Section 5.2: Potential outcomes and population value of a treatment regime -/

/-- Potential outcome $Y^*(d)(\omega) = Y^*(d(X(\omega)))(\omega)$ under decision rule $d$. -/
def regimePotentialOutcome {Ω X_space : Type*} (Y : Bool → Ω → ℝ) (X : Ω → X_space)
    (d : X_space → Bool) (ω : Ω) : ℝ := realizedOutcome (d ∘ X) Y ω
lemma regimePotentialOutcome_def {Ω X_space : Type*} (Y : Bool → Ω → ℝ) (X : Ω → X_space)
    (d : X_space → Bool) : regimePotentialOutcome Y X d = realizedOutcome (d ∘ X) Y := by rfl
@[simp, grind =] lemma regimePotentialOutcome_apply {Ω X_space : Type*} (Y : Bool → Ω → ℝ)
    (X : Ω → X_space) (d : X_space → Bool) (ω : Ω) :
    regimePotentialOutcome Y X d ω = realizedOutcome (d ∘ X) Y ω := by rfl

/-- Two-arm switching formula $Y^*(d) = Y^*(1)\, d(X) + Y^*(0)\, \{1 - d(X)\}$. -/
theorem regimePotentialOutcome_eq_add {Ω X_space : Type*} (Y : Bool → Ω → ℝ) (X : Ω → X_space)
    (d : X_space → Bool) (ω : Ω) : regimePotentialOutcome Y X d ω =
      Y true ω * (if d (X ω) then 1 else 0) + Y false ω * (1 - if d (X ω) then 1 else 0) := by
  rw [regimePotentialOutcome_apply, realizedOutcome_apply]; cases hd : d (X ω) <;> simp [hd]

/-- Population value $\mathcal{V}(d) = \mathbb{E}_P[Y^*(d)]$ of a binary decision rule $d$. -/
noncomputable def regimeValue {Ω X_space : Type*} [MeasurableSpace Ω] (Y : Bool → Ω → ℝ)
    (X : Ω → X_space) (P : Measure Ω) (d : X_space → Bool) : ℝ :=
  ∫ ω, regimePotentialOutcome Y X d ω ∂P
lemma regimeValue_def {Ω X_space : Type*} [MeasurableSpace Ω] (Y : Bool → Ω → ℝ) (X : Ω → X_space)
    (P : Measure Ω) : regimeValue Y X P = fun d ↦ ∫ ω, regimePotentialOutcome Y X d ω ∂P := by rfl
@[simp, grind =] lemma regimeValue_apply {Ω X_space : Type*} [MeasurableSpace Ω] (Y : Bool → Ω → ℝ)
    (X : Ω → X_space) (P : Measure Ω) (d : X_space → Bool) :
    regimeValue Y X P d = ∫ ω, regimePotentialOutcome Y X d ω ∂P := by rfl

/-! ### Section 5.3: Causal identification and squared-error Q-learning -/

private lemma integrable_mul_bool_weight {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f w : Ω → ℝ} (hf : Integrable f P) (hw : Measurable w) (hbd : ∀ ω, ‖w ω‖ ≤ 1) :
    Integrable (fun ω ↦ f ω * w ω) P := by
  simpa only [mul_comm] using hf.bdd_mul hw.aestronglyMeasurable (Eventually.of_forall hbd)

private lemma integrable_mul_ite_zero_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {p : Ω → Prop} [DecidablePred p] (hf : Integrable f P)
    (hp : MeasurableSet {ω | p ω}) : Integrable (fun ω ↦ f ω * if p ω then 1 else 0) P :=
  integrable_mul_bool_weight hf (Measurable.ite hp measurable_const measurable_const)
    fun _ ↦ by split_ifs <;> norm_num

private lemma integrable_mul_one_sub_ite {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {p : Ω → Prop} [DecidablePred p] (hf : Integrable f P)
    (hp : MeasurableSet {ω | p ω}) : Integrable (fun ω ↦ f ω * (1 - if p ω then 1 else 0)) P :=
  integrable_mul_bool_weight hf
    (measurable_const.sub (Measurable.ite hp measurable_const measurable_const) :
      Measurable fun ω ↦ 1 - if p ω then (1 : ℝ) else 0)
    fun _ ↦ by split_ifs <;> norm_num

private lemma regimeValue_eq_integral_condExp_potentialOutcome {Ω X_space : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X_space] {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Bool → Ω → ℝ} {X : Ω → X_space} {d : X_space → Bool} (hX : Measurable X)
    (hd : Measurable d) (hY₀_int : Integrable (Y false) P) (hY₁_int : Integrable (Y true) P) :
    regimeValue Y X P d =
      ∫ ω, (P[Y true | MeasurableSpace.comap X inferInstance] ω * (if d (X ω) then 1 else 0) +
        P[Y false | MeasurableSpace.comap X inferInstance] ω *
          (1 - if d (X ω) then 1 else 0)) ∂P := by
  let w₁ : Ω → ℝ := fun ω ↦ if d (X ω) then 1 else 0
  let w₀ : Ω → ℝ := fun ω ↦ 1 - if d (X ω) then 1 else 0
  have hdX : MeasurableSet {ω | d (X ω) = true} := (hd.comp hX) (measurableSet_singleton true)
  have hw₁_sm : StronglyMeasurable[MeasurableSpace.comap X inferInstance] w₁ :=
    (Measurable.ite ((hd.comp (comap_measurable X)) (measurableSet_singleton true))
      measurable_const measurable_const).stronglyMeasurable
  have hw₀_sm : StronglyMeasurable[MeasurableSpace.comap X inferInstance] w₀ :=
    stronglyMeasurable_const.sub hw₁_sm
  have ht₁ : Integrable (Y true * w₁) P := integrable_mul_ite_zero_one hY₁_int hdX
  have ht₀ : Integrable (Y false * w₀) P := integrable_mul_one_sub_ite hY₀_int hdX
  rw [regimeValue_apply, show regimePotentialOutcome Y X d = fun ω ↦ (Y true * w₁) ω +
      (Y false * w₀) ω from funext fun ω ↦ regimePotentialOutcome_eq_add Y X d ω,
    integral_add ht₁ ht₀, ← integral_condExp hX.comap_le (f := Y true * w₁),
    ← integral_condExp hX.comap_le (f := Y false * w₀),
    integral_congr_ae (condExp_mul_of_stronglyMeasurable_right hw₁_sm ht₁ hY₁_int),
    integral_congr_ae (condExp_mul_of_stronglyMeasurable_right hw₀_sm ht₀ hY₀_int),
    ← integral_add (f := P[Y true | MeasurableSpace.comap X inferInstance] * w₁)
      (g := P[Y false | MeasurableSpace.comap X inferInstance] * w₀)
      (integrable_mul_ite_zero_one integrable_condExp hdX)
      (integrable_mul_one_sub_ite integrable_condExp hdX)]
  rfl

private lemma condExp_indicator_arm_mul_realizedOutcome_ae_eq_Q_mul {Ω X_space Θ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X_space] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → X_space} {A : Ω → Bool} {Y : Bool → Ω → ℝ} {Q : Θ → X_space → Bool → ℝ} {θ : Θ}
    (b : Bool) (hX : Measurable X) (hA : Measurable A) (hY₀_int : Integrable (Y false) P)
    (hY₁_int : Integrable (Y true) P) (hQb_meas : Measurable fun x ↦ Q θ x b)
    (hQb_int : Integrable (fun ω ↦ Q θ (X ω) b) P)
    (hQ_spec : P[realizedOutcome A Y |
      MeasurableSpace.comap X inferInstance ⊔ MeasurableSpace.comap A inferInstance] =ᵐ[P]
      fun ω ↦ Q θ (X ω) (A ω)) :
    P[fun ω ↦ {ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ)) ω * realizedOutcome A Y ω |
        MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun ω ↦ Q θ (X ω) b * P[{ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap X inferInstance] ω := by
  let indb : Ω → ℝ := {ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ))
  have hindb_meas : Measurable indb := measurable_const.indicator (hA (measurableSet_singleton b))
  have hindb_bd : ∀ ω, ‖indb ω‖ ≤ 1 := fun ω ↦ by
    simpa only [norm_one] using norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω
  have hYobs_int := hY₀_int.realizedOutcome hA hY₁_int
  have hprod_int : Integrable (indb * realizedOutcome A Y) P :=
    hYobs_int.bdd_mul hindb_meas.aestronglyMeasurable (Eventually.of_forall hindb_bd)
  have hindb_mA : Measurable[MeasurableSpace.comap A inferInstance] indb :=
    measurable_const.indicator ⟨{b}, measurableSet_singleton b, rfl⟩
  have hindb_sm := (hindb_mA.mono (le_sup_right : _ ≤ MeasurableSpace.comap X inferInstance ⊔ _)
    le_rfl).stronglyMeasurable
  have hinner : P[indb * realizedOutcome A Y |
      MeasurableSpace.comap X inferInstance ⊔ MeasurableSpace.comap A inferInstance] =ᵐ[P]
      (fun ω ↦ Q θ (X ω) b) * indb :=
    (condExp_mul_of_stronglyMeasurable_left hindb_sm hprod_int hYobs_int).trans <|
      hQ_spec.mono fun ω hω ↦ by
        simp only [Pi.mul_apply, hω, indb]; by_cases hab : A ω = b <;> simp [hab, mul_comm]
  exact (condExp_condExp_of_le le_sup_left (sup_le hX.comap_le hA.comap_le)).symm.trans
    ((condExp_congr_ae hinner).trans (condExp_mul_of_stronglyMeasurable_left
      (hQb_meas.comp (comap_measurable X)).stronglyMeasurable
      (integrable_mul_bool_weight hQb_int hindb_meas hindb_bd)
      ((integrable_const (1 : ℝ)).indicator (hA (measurableSet_singleton b)))))

section CausalQIdentification
variable {Ω X_space Θ : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X_space]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → X_space} {A : Ω → Bool} {Y : Bool → Ω → ℝ}
  {Q : Θ → X_space → Bool → ℝ} {θ : Θ} (hX : Measurable X) (hA : Measurable A)
  (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
  (hY₀_int : Integrable (Y false) P) (hY₁_int : Integrable (Y true) P)
  (hUnc : IsUnconfounded A (Y false) (Y true) (MeasurableSpace.comap X inferInstance) hX.comap_le P)
  (hQ_spec : P[realizedOutcome A Y |
    MeasurableSpace.comap X inferInstance ⊔ MeasurableSpace.comap A inferInstance] =ᵐ[P]
    fun ω ↦ Q θ (X ω) (A ω))
include hX hA hY₀_meas hY₁_meas hY₀_int hY₁_int hUnc hQ_spec

/-- **Active-arm causal identification (`\eqref{eq:valuereg}`, `\eqref{eq:outreg}`).** -/
theorem condExp_potentialOutcome_true_ae_eq_Q
    (hPos₁ : ∀ᵐ ω ∂P, 0 < propensityScore A (MeasurableSpace.comap X inferInstance) P ω)
    (hQ₁_meas : Measurable fun x ↦ Q θ x true) (hQ₁_int : Integrable (fun ω ↦ Q θ (X ω) true) P) :
    P[Y true | MeasurableSpace.comap X inferInstance] =ᵐ[P] fun ω ↦ Q θ (X ω) true := by
  have h1 := condExp_indicator_true_mul_realizedOutcome_ae_eq
    hX.comap_le hA hY₀_meas hY₁_meas hY₁_int hUnc
  have h2 := condExp_indicator_arm_mul_realizedOutcome_ae_eq_Q_mul
    true hX hA hY₀_int hY₁_int hQ₁_meas hQ₁_int hQ_spec
  rw [← propensityScore_def] at h2
  filter_upwards [h1.symm.trans h2, hPos₁] with ω hω he_pos
  exact mul_left_cancel₀ he_pos.ne' (hω.trans (mul_comm _ _))

/-- **Control-arm causal identification (`\eqref{eq:valuereg}`, `\eqref{eq:outreg}`).** -/
theorem condExp_potentialOutcome_false_ae_eq_Q
    (hPos₀ : ∀ᵐ ω ∂P, propensityScore A (MeasurableSpace.comap X inferInstance) P ω < 1)
    (hQ₀_meas : Measurable fun x ↦ Q θ x false) (hQ₀_int : Integrable (fun ω ↦ Q θ (X ω) false) P) :
    P[Y false | MeasurableSpace.comap X inferInstance] =ᵐ[P] fun ω ↦ Q θ (X ω) false := by
  have h1 := condExp_indicator_false_mul_realizedOutcome_ae_eq
    hX.comap_le hA hY₀_meas hY₁_meas hY₀_int hUnc
  have h2 := (condExp_indicator_arm_mul_realizedOutcome_ae_eq_Q_mul
    false hX hA hY₀_int hY₁_int hQ₀_meas hQ₀_int hQ_spec).trans <| EventuallyEq.mul EventuallyEq.rfl
      (condExp_indicator_false_ae_eq_one_sub_propensityScore hX.comap_le hA)
  filter_upwards [h1.symm.trans h2, hPos₀] with ω hω he_lt
  exact mul_left_cancel₀ (sub_pos.mpr he_lt).ne' (hω.trans (mul_comm _ _))

/-- **Observable Q-function identification of regime value (`\eqref{eq:valuereg*}`).** -/
theorem regimeValue_eq_integral_Q {d : X_space → Bool} (hd : Measurable d)
    (hPos : ∀ᵐ ω ∂P, 0 < propensityScore A (MeasurableSpace.comap X inferInstance) P ω ∧
      propensityScore A (MeasurableSpace.comap X inferInstance) P ω < 1)
    (hQ_meas : ∀ b, Measurable fun x ↦ Q θ x b) (hQ_int : ∀ b, Integrable (fun ω ↦ Q θ (X ω) b) P) :
    regimeValue Y X P d = ∫ ω, (Q θ (X ω) true * (if d (X ω) then 1 else 0) +
      Q θ (X ω) false * (1 - if d (X ω) then 1 else 0)) ∂P := by
  have hc₁ := condExp_potentialOutcome_true_ae_eq_Q hX hA hY₀_meas hY₁_meas hY₀_int hY₁_int hUnc
    hQ_spec (hPos.mono fun _ h ↦ h.1) (hQ_meas true) (hQ_int true)
  have hc₀ := condExp_potentialOutcome_false_ae_eq_Q hX hA hY₀_meas hY₁_meas hY₀_int hY₁_int hUnc
    hQ_spec (hPos.mono fun _ h ↦ h.2) (hQ_meas false) (hQ_int false)
  rw [regimeValue_eq_integral_condExp_potentialOutcome hX hd hY₀_int hY₁_int]
  refine integral_congr_ae ?_; filter_upwards [hc₁, hc₀] with ω hω₁ hω₀; rw [hω₁, hω₀]
end CausalQIdentification

/-- Squared-error Q-learning loss $\ell_\vartheta(x, a, y) = (y - Q_{x, a}(\vartheta))^2$. -/
def qLearningLoss {X_space Θ : Type*} (Q : Θ → X_space → Bool → ℝ) (ϑ : Θ)
    (z : X_space × Bool × ℝ) : ℝ := (z.2.2 - Q ϑ z.1 z.2.1) ^ 2
lemma qLearningLoss_def {X_space Θ : Type*} (Q : Θ → X_space → Bool → ℝ) (ϑ : Θ) :
    qLearningLoss Q ϑ = fun z : X_space × Bool × ℝ ↦ (z.2.2 - Q ϑ z.1 z.2.1) ^ 2 := by rfl
@[simp, grind =] lemma qLearningLoss_apply {X_space Θ : Type*} (Q : Θ → X_space → Bool → ℝ)
    (ϑ : Θ) (z : X_space × Bool × ℝ) : qLearningLoss Q ϑ z = (z.2.2 - Q ϑ z.1 z.2.1) ^ 2 := by rfl

private lemma measurable_qLearningLoss {X_space Θ : Type*} [MeasurableSpace X_space]
    {Q : Θ → X_space → Bool → ℝ} {ϑ : Θ} (hQ_meas : ∀ b, Measurable fun x ↦ Q ϑ x b) :
    Measurable (qLearningLoss Q ϑ) := by
  have hQ_pair : Measurable fun z : X_space × Bool × ℝ ↦ Q ϑ z.1 z.2.1 := by
    rw [show (fun z : X_space × Bool × ℝ ↦ Q ϑ z.1 z.2.1) =
        fun z ↦ if z.2.1 = true then Q ϑ z.1 true else Q ϑ z.1 false by ext z; cases z.2.1 <;> simp]
    exact Measurable.ite ((measurable_fst.comp measurable_snd) (measurableSet_singleton true))
      ((hQ_meas true).comp measurable_fst) ((hQ_meas false).comp measurable_fst)
  exact (continuous_pow 2).measurable.comp ((measurable_snd.comp measurable_snd).sub hQ_pair)

private lemma stronglyMeasurable_Q_comp_XA {Ω X_space Θ : Type*} [MeasurableSpace X_space]
    {X : Ω → X_space} {A : Ω → Bool} {Q : Θ → X_space → Bool → ℝ} {ϑ : Θ}
    (hQ_meas : ∀ b, Measurable fun x ↦ Q ϑ x b) :
    StronglyMeasurable[MeasurableSpace.comap X inferInstance ⊔
      MeasurableSpace.comap A inferInstance] (fun ω ↦ Q ϑ (X ω) (A ω)) := by
  have hX_m : Measurable[MeasurableSpace.comap X inferInstance ⊔
      MeasurableSpace.comap A inferInstance] X := (comap_measurable X).mono le_sup_left le_rfl
  have hA_m : Measurable[MeasurableSpace.comap X inferInstance ⊔
      MeasurableSpace.comap A inferInstance] A := (comap_measurable A).mono le_sup_right le_rfl
  rw [show (fun ω ↦ Q ϑ (X ω) (A ω)) =
      fun ω ↦ if A ω = true then Q ϑ (X ω) true else Q ϑ (X ω) false by ext ω; cases A ω <;> simp]
  exact (Measurable.ite (hA_m (measurableSet_singleton true))
    ((hQ_meas true).comp hX_m) ((hQ_meas false).comp hX_m)).stronglyMeasurable

private lemma integrable_sub_sq_of_memLp_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ (f ω - g ω) ^ 2) P := by
  rw [show (fun ω ↦ (f ω - g ω) ^ 2) = (f - g) * (f - g) from funext fun ω ↦ sq (f ω - g ω)]
  exact (hf.sub hg).integrable_mul (hf.sub hg)

section QLearningRisk
variable {Ω X_space Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace X_space] {P : Measure Ω}
  [IsFiniteMeasure P] {X : Ω → X_space} {A : Ω → Bool} {Y_obs : Ω → ℝ}
  {Q : Θ → X_space → Bool → ℝ} {θ : Θ} (hX : Measurable X) (hA : Measurable A)
  (hY_meas : Measurable Y_obs) (hQ_meas : ∀ ϑ b, Measurable fun x ↦ Q ϑ x b)
  (hY_lp : MemLp Y_obs 2 P) (hQ_lp : ∀ ϑ, MemLp (fun ω ↦ Q ϑ (X ω) (A ω)) 2 P)
  (hQ_spec : P[Y_obs |
    MeasurableSpace.comap X inferInstance ⊔ MeasurableSpace.comap A inferInstance] =ᵐ[P]
    fun ω ↦ Q θ (X ω) (A ω))
include hX hA hY_meas hQ_meas hY_lp hQ_lp hQ_spec

/-- **Orthogonal $L^2$ excess-risk decomposition for squared-error Q-learning.** -/
theorem populationRisk_qLearningLoss_sub (ϑ : Θ) :
    populationRisk (P.map fun ω ↦ (X ω, A ω, Y_obs ω)) (qLearningLoss Q) ϑ -
      populationRisk (P.map fun ω ↦ (X ω, A ω, Y_obs ω)) (qLearningLoss Q) θ =
      ∫ ω, (Q ϑ (X ω) (A ω) - Q θ (X ω) (A ω)) ^ 2 ∂P := by
  have hZ_meas : Measurable fun ω ↦ (X ω, A ω, Y_obs ω) := hX.prodMk (hA.prodMk hY_meas)
  rw [populationRisk_apply, populationRisk_apply,
    integral_map hZ_meas.aemeasurable (measurable_qLearningLoss (hQ_meas ϑ)).aestronglyMeasurable,
    integral_map hZ_meas.aemeasurable (measurable_qLearningLoss (hQ_meas θ)).aestronglyMeasurable]
  let R : Ω → ℝ := fun ω ↦ Y_obs ω - Q θ (X ω) (A ω)
  let Δ : Ω → ℝ := fun ω ↦ Q θ (X ω) (A ω) - Q ϑ (X ω) (A ω)
  have hR_lp : MemLp R 2 P := hY_lp.sub (hQ_lp θ)
  have h_int_ϑ : Integrable (fun ω ↦ qLearningLoss Q ϑ (X ω, A ω, Y_obs ω)) P := by
    simpa only [qLearningLoss_apply] using integrable_sub_sq_of_memLp_two hY_lp (hQ_lp ϑ)
  have h_int_θ : Integrable (fun ω ↦ qLearningLoss Q θ (X ω, A ω, Y_obs ω)) P := by
    simpa only [qLearningLoss_apply] using integrable_sub_sq_of_memLp_two hY_lp (hQ_lp θ)
  have hcross_int : Integrable (Δ * R) P := ((hQ_lp θ).sub (hQ_lp ϑ)).integrable_mul hR_lp
  have hQθ_sm := stronglyMeasurable_Q_comp_XA (X := X) (A := A) (hQ_meas θ)
  have hΔ_sm := hQθ_sm.sub (stronglyMeasurable_Q_comp_XA (X := X) (A := A) (hQ_meas ϑ))
  have hmXA := sup_le hX.comap_le hA.comap_le
  have hcond_R : P[R | MeasurableSpace.comap X inferInstance ⊔
      MeasurableSpace.comap A inferInstance] =ᵐ[P] 0 := by
    have hsub := condExp_sub (hY_lp.integrable one_le_two) ((hQ_lp θ).integrable one_le_two)
      (MeasurableSpace.comap X inferInstance ⊔ MeasurableSpace.comap A inferInstance)
    have hfix := condExp_of_stronglyMeasurable hmXA hQθ_sm ((hQ_lp θ).integrable one_le_two)
    filter_upwards [hsub, hQ_spec] with ω hω₁ hω₂
    have hω : P[R | _] ω = P[Y_obs | _] ω - P[fun ω' ↦ Q θ (X ω') (A ω') | _] ω := hω₁
    change P[R | _] ω = 0; rw [hω, hω₂, hfix, sub_self]
  have hcond_cross : P[Δ * R | MeasurableSpace.comap X inferInstance ⊔
      MeasurableSpace.comap A inferInstance] =ᵐ[P] 0 :=
    (condExp_mul_of_stronglyMeasurable_left hΔ_sm hcross_int
      (hR_lp.integrable one_le_two)).trans (hcond_R.mono fun ω hω ↦ by simp [hω])
  have hcross_zero : ∫ ω, 2 * (Δ * R) ω ∂P = 0 := by
    rw [integral_const_mul, ← integral_condExp hmXA (f := Δ * R), integral_congr_ae hcond_cross]
    simp
  rw [← integral_sub h_int_ϑ h_int_θ, show (fun ω ↦ qLearningLoss Q ϑ (X ω, A ω, Y_obs ω) -
        qLearningLoss Q θ (X ω, A ω, Y_obs ω)) = fun ω ↦ (Q ϑ (X ω) (A ω) - Q θ (X ω) (A ω)) ^ 2 +
        2 * (Δ * R) ω by ext ω; dsimp only [R, Δ, Pi.mul_apply]; simp [qLearningLoss_apply]; ring,
    integral_add (integrable_sub_sq_of_memLp_two (hQ_lp ϑ) (hQ_lp θ)) (hcross_int.const_mul 2),
    hcross_zero, add_zero]

/-- **Correctly specified Q-function parameters minimize population squared-error risk.** -/
theorem isPopulationRiskMinimizer_qLearningLoss :
    IsPopulationRiskMinimizer (P.map fun ω ↦ (X ω, A ω, Y_obs ω)) (qLearningLoss Q) θ := by
  have hZ_meas : Measurable fun ω ↦ (X ω, A ω, Y_obs ω) := hX.prodMk (hA.prodMk hY_meas)
  rw [isPopulationRiskMinimizer_iff]
  refine ⟨fun ϑ ↦ (integrable_map_measure
      (measurable_qLearningLoss (hQ_meas ϑ)).aestronglyMeasurable hZ_meas.aemeasurable).mpr ?_,
    fun ϑ ↦ sub_nonneg.mp ?_⟩
  · simpa only [Function.comp_def, qLearningLoss_apply] using
      integrable_sub_sq_of_memLp_two hY_lp (hQ_lp ϑ)
  · rw [populationRisk_qLearningLoss_sub hX hA hY_meas hQ_meas hY_lp hQ_lp hQ_spec ϑ]
    exact integral_nonneg fun _ ↦ sq_nonneg _
end QLearningRisk

/-! ### Section 5.3: Linear 6-parameter Q-function and marginal features -/

/-- Six-parameter linear Q-function $Q_{x, a}(\theta)$ (`Revision1.tex` `\eqref{eq:Qlinear}`). -/
def linearQFunction (θ : Fin 6 → ℝ) (x : Fin 2 → ℝ) (a : Bool) : ℝ :=
  θ 0 + θ 1 * x 0 + θ 2 * x 1 + if a then θ 3 + θ 4 * x 0 + θ 5 * x 1 else 0
lemma linearQFunction_def (θ : Fin 6 → ℝ) : linearQFunction θ = fun (x : Fin 2 → ℝ) (a : Bool) ↦
    θ 0 + θ 1 * x 0 + θ 2 * x 1 + if a then θ 3 + θ 4 * x 0 + θ 5 * x 1 else 0 := by rfl
@[simp, grind =] lemma linearQFunction_apply (θ : Fin 6 → ℝ) (x : Fin 2 → ℝ) (a : Bool) :
    linearQFunction θ x a =
      θ 0 + θ 1 * x 0 + θ 2 * x 1 + if a then θ 3 + θ 4 * x 0 + θ 5 * x 1 else 0 := by rfl

private lemma measurable_linearQFunction (θ : Fin 6 → ℝ) (b : Bool) :
    Measurable fun x : Fin 2 → ℝ ↦ linearQFunction θ x b := by
  cases b <;> simp only [linearQFunction_apply, ↓reduceIte, Bool.false_eq_true, add_zero] <;>
    fun_prop

/-- Marginal treatment-effect feature $\theta_3 + \theta_4 \mu_{X, 1} + \theta_5 \mu_{X, 2}$. -/
def treatmentEffectFeature (μX : Fin 2 → ℝ) (θ : Fin 6 → ℝ) : ℝ := θ 3 + θ 4 * μX 0 + θ 5 * μX 1
lemma treatmentEffectFeature_def (μX : Fin 2 → ℝ) :
    treatmentEffectFeature μX = fun θ : Fin 6 → ℝ ↦ θ 3 + θ 4 * μX 0 + θ 5 * μX 1 := by rfl
@[simp, grind =] lemma treatmentEffectFeature_apply (μX : Fin 2 → ℝ) (θ : Fin 6 → ℝ) :
    treatmentEffectFeature μX θ = θ 3 + θ 4 * μX 0 + θ 5 * μX 1 := by rfl

/-- Data-generating parameter $\theta = (-15, -0.2, 12, -65, 0.5, -5.5)$ (`Revision1.tex` L760). -/
noncomputable def hypertensionTrueTheta : Fin 6 → ℝ := ![-15, -0.2, 12, -65, 0.5, -5.5]
lemma hypertensionTrueTheta_def : hypertensionTrueTheta = ![-15, -0.2, 12, -65, 0.5, -5.5] := by rfl

/-- Hypertension benchmark (L773): $-65 + 0.5 \times 211 - 5.5 \times 4.2 = 17.4$. -/
theorem treatmentEffectFeature_hypertensionTrueTheta :
    treatmentEffectFeature ![211, 4.2] hypertensionTrueTheta = 17.4 := by
  rw [treatmentEffectFeature_apply, hypertensionTrueTheta_def]; norm_num

/-- Static treatment regime $d_a(x) \equiv a$ assigning fixed treatment $a \in \{0, 1\}$ to all
patients (`Revision1.tex` L773, L785). -/
def staticRegime {X_space : Type*} (a : Bool) : X_space → Bool := Function.const X_space a
lemma staticRegime_def {X_space : Type*} (a : Bool) :
    staticRegime (X_space := X_space) a = Function.const X_space a := by rfl
@[simp, grind =] lemma staticRegime_apply {X_space : Type*} (a : Bool) (x : X_space) :
    staticRegime a x = a := by rfl

/-- Cholesterol-threshold regime $d_c(x) = \mathbf{1}\{x_1 > c\}$ (`\eqref{eq:not.static}`). -/
noncomputable def cholesterolThresholdRegime (c : ℝ) (x : Fin 2 → ℝ) : Bool := decide (c < x 0)
lemma cholesterolThresholdRegime_def (c : ℝ) :
    cholesterolThresholdRegime c = fun x : Fin 2 → ℝ ↦ decide (c < x 0) := by rfl
@[simp, grind =] lemma cholesterolThresholdRegime_apply (c : ℝ) (x : Fin 2 → ℝ) :
    cholesterolThresholdRegime c x = decide (c < x 0) := by rfl

private lemma measurable_cholesterolThresholdRegime (c : ℝ) :
    Measurable (cholesterolThresholdRegime c) := by
  rw [show cholesterolThresholdRegime c = fun x : Fin 2 → ℝ ↦ if c < x 0 then true else false by
    ext x; rw [cholesterolThresholdRegime_apply]; by_cases h : c < x 0 <;> simp [h]]
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply 0))
    measurable_const measurable_const

/-- Model-based regime-value feature $\phi_d(\theta)$ (`\eqref{eq:valuereg*}`). -/
noncomputable def regimeValueFeature {Ω X_space Θ : Type*} [MeasurableSpace Ω]
    (Q : Θ → X_space → Bool → ℝ) (X : Ω → X_space) (P : Measure Ω)
    (d : X_space → Bool) (θ : Θ) : ℝ :=
  ∫ ω, (Q θ (X ω) true * (if d (X ω) then 1 else 0) +
    Q θ (X ω) false * (1 - if d (X ω) then 1 else 0)) ∂P
lemma regimeValueFeature_def {Ω X_space Θ : Type*} [MeasurableSpace Ω]
    (Q : Θ → X_space → Bool → ℝ) (X : Ω → X_space) (P : Measure Ω) (d : X_space → Bool) :
    regimeValueFeature Q X P d = fun θ ↦ ∫ ω, (Q θ (X ω) true * (if d (X ω) then 1 else 0) +
      Q θ (X ω) false * (1 - if d (X ω) then 1 else 0)) ∂P := by rfl
@[simp, grind =] lemma regimeValueFeature_apply {Ω X_space Θ : Type*} [MeasurableSpace Ω]
    (Q : Θ → X_space → Bool → ℝ) (X : Ω → X_space) (P : Measure Ω)
    (d : X_space → Bool) (θ : Θ) : regimeValueFeature Q X P d θ =
      ∫ ω, (Q θ (X ω) true * (if d (X ω) then 1 else 0) +
        Q θ (X ω) false * (1 - if d (X ω) then 1 else 0)) ∂P := by rfl

/-- Exact $\phi_{\mathrm{ST}}$ formula for `staticRegime true` (`Revision1.tex` L795). -/
theorem regimeValueFeature_linear_staticRegime_true {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → Fin 2 → ℝ) (P : Measure Ω) (θ : Fin 6 → ℝ) :
    regimeValueFeature linearQFunction X P (staticRegime true) θ =
      ∫ ω, (θ 0 + θ 3 + (θ 1 + θ 4) * X ω 0 + (θ 2 + θ 5) * X ω 1) ∂P := by
  rw [regimeValueFeature_apply]; congr 1; ext ω
  simp only [staticRegime_apply, linearQFunction_apply, ↓reduceIte, Bool.false_eq_true]
  ring

/-- Control formula for `staticRegime false` (`Revision1.tex` L773). -/
theorem regimeValueFeature_linear_staticRegime_false {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → Fin 2 → ℝ) (P : Measure Ω) (θ : Fin 6 → ℝ) :
    regimeValueFeature linearQFunction X P (staticRegime false) θ =
      ∫ ω, (θ 0 + θ 1 * X ω 0 + θ 2 * X ω 1) ∂P := by
  rw [regimeValueFeature_apply]; congr 1; ext ω
  simp only [staticRegime_apply, linearQFunction_apply, ↓reduceIte, Bool.false_eq_true]
  ring

/-- Average treatment-effect contrast between `staticRegime true` and `staticRegime false` on a
probability space (`Revision1.tex` L773). -/
theorem regimeValueFeature_linear_staticRegime_sub_eq_treatmentEffect {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Fin 2 → ℝ}
    (hX₀ : Integrable (fun ω ↦ X ω 0) P) (hX₁ : Integrable (fun ω ↦ X ω 1) P) (θ : Fin 6 → ℝ) :
    regimeValueFeature linearQFunction X P (staticRegime true) θ -
      regimeValueFeature linearQFunction X P (staticRegime false) θ =
      treatmentEffectFeature (fun i ↦ ∫ ω, X ω i ∂P) θ := by
  have hst₁ : Integrable (fun ω ↦ θ 0 + θ 3 + (θ 1 + θ 4) * X ω 0 + (θ 2 + θ 5) * X ω 1) P :=
    Integrable.add (Integrable.add (integrable_const (θ 0 + θ 3)) (hX₀.const_mul (θ 1 + θ 4)))
      (hX₁.const_mul (θ 2 + θ 5))
  have hst₀ : Integrable (fun ω ↦ θ 0 + θ 1 * X ω 0 + θ 2 * X ω 1) P :=
    Integrable.add (Integrable.add (integrable_const (θ 0)) (hX₀.const_mul (θ 1)))
      (hX₁.const_mul (θ 2))
  rw [regimeValueFeature_linear_staticRegime_true, regimeValueFeature_linear_staticRegime_false,
    ← integral_sub hst₁ hst₀, show (fun ω ↦ (θ 0 + θ 3 + (θ 1 + θ 4) * X ω 0 +
      (θ 2 + θ 5) * X ω 1) - (θ 0 + θ 1 * X ω 0 + θ 2 * X ω 1)) =
      fun ω ↦ (θ 3 + θ 4 * X ω 0) + θ 5 * X ω 1 by ext ω; ring,
    integral_add (f := fun ω ↦ θ 3 + θ 4 * X ω 0) (g := fun ω ↦ θ 5 * X ω 1)
      (Integrable.add (integrable_const (θ 3)) (hX₀.const_mul (θ 4))) (hX₁.const_mul (θ 5)),
    integral_add (f := fun _ ↦ θ 3) (g := fun ω ↦ θ 4 * X ω 0)
      (integrable_const (θ 3)) (hX₀.const_mul (θ 4)),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    treatmentEffectFeature_apply]

/-- Exact $\phi_{\mathrm{CD}}$ formula for `cholesterolThresholdRegime c` (`Revision1.tex` L796). -/
theorem regimeValueFeature_linear_cholesterolThreshold {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → Fin 2 → ℝ) (P : Measure Ω) (c : ℝ) (θ : Fin 6 → ℝ) :
    regimeValueFeature linearQFunction X P (cholesterolThresholdRegime c) θ =
      ∫ ω, (θ 0 + θ 1 * X ω 0 + θ 2 * X ω 1 +
        (θ 3 + θ 4 * X ω 0 + θ 5 * X ω 1) * (if c < X ω 0 then 1 else 0)) ∂P := by
  rw [regimeValueFeature_apply]; congr 1; ext ω
  rw [cholesterolThresholdRegime_apply, linearQFunction_apply, linearQFunction_apply]
  by_cases h : c < X ω 0 <;>
    simp only [h, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] <;> ring

/-- Contrast $\phi_{\mathrm{CD}}(\theta) - \phi_{\mathrm{ST}}(\theta)$ (`Revision1.tex` L800). -/
theorem regimeValueFeature_linear_cholesterolThreshold_sub_staticRegime_true {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → Fin 2 → ℝ} (hX : Measurable X)
    (hX₀ : Integrable (fun ω ↦ X ω 0) P) (hX₁ : Integrable (fun ω ↦ X ω 1) P)
    (c : ℝ) (θ : Fin 6 → ℝ) :
    regimeValueFeature linearQFunction X P (cholesterolThresholdRegime c) θ -
      regimeValueFeature linearQFunction X P (staticRegime true) θ =
      ∫ ω, -(θ 3 + θ 4 * X ω 0 + θ 5 * X ω 1) * (if X ω 0 ≤ c then 1 else 0) ∂P := by
  have hbase : Integrable (fun ω ↦ θ 0 + θ 1 * X ω 0 + θ 2 * X ω 1) P :=
    Integrable.add (Integrable.add (integrable_const (θ 0)) (hX₀.const_mul (θ 1)))
      (hX₁.const_mul (θ 2))
  have hgain : Integrable (fun ω ↦ θ 3 + θ 4 * X ω 0 + θ 5 * X ω 1) P :=
    Integrable.add (Integrable.add (integrable_const (θ 3)) (hX₀.const_mul (θ 4)))
      (hX₁.const_mul (θ 5))
  have hcd : Integrable (fun ω ↦ θ 0 + θ 1 * X ω 0 + θ 2 * X ω 1 +
      (θ 3 + θ 4 * X ω 0 + θ 5 * X ω 1) * if c < X ω 0 then 1 else 0) P :=
    Integrable.add hbase (integrable_mul_ite_zero_one hgain
      (measurableSet_lt (measurable_const (a := c)) ((measurable_pi_apply 0).comp hX)))
  have hst : Integrable (fun ω ↦ θ 0 + θ 3 + (θ 1 + θ 4) * X ω 0 + (θ 2 + θ 5) * X ω 1) P :=
    Integrable.add (Integrable.add (integrable_const (θ 0 + θ 3)) (hX₀.const_mul (θ 1 + θ 4)))
      (hX₁.const_mul (θ 2 + θ 5))
  rw [regimeValueFeature_linear_cholesterolThreshold, regimeValueFeature_linear_staticRegime_true,
    ← integral_sub hcd hst]
  congr 1; ext ω; by_cases h : c < X ω 0
  · simp only [h, not_le.mpr h, ↓reduceIte]; ring
  · simp only [h, not_lt.mp h, ↓reduceIte]; ring

/-! ### Section 5.4: Optimal treatment regime, marginal IM commutation, and non-vacuity -/

/-- Optimality of $d^* \in \mathcal{D}$ over class $\mathcal{D}$ (`\eqref{eq:optregimedef}`). -/
def IsOptimalRegime {Ω X_space : Type*} [MeasurableSpace Ω] (Y : Bool → Ω → ℝ)
    (X : Ω → X_space) (P : Measure Ω) (𝒟 : Set (X_space → Bool)) (d_star : X_space → Bool) : Prop :=
  d_star ∈ 𝒟 ∧ ∀ d ∈ 𝒟, regimeValue Y X P d ≤ regimeValue Y X P d_star
lemma isOptimalRegime_def {Ω X_space : Type*} [MeasurableSpace Ω] (Y : Bool → Ω → ℝ)
    (X : Ω → X_space) (P : Measure Ω) (𝒟 : Set (X_space → Bool)) (d_star : X_space → Bool) :
    IsOptimalRegime Y X P 𝒟 d_star =
      (d_star ∈ 𝒟 ∧ ∀ d ∈ 𝒟, regimeValue Y X P d ≤ regimeValue Y X P d_star) := by rfl
@[simp, grind =] lemma isOptimalRegime_iff {Ω X_space : Type*} [MeasurableSpace Ω]
    {Y : Bool → Ω → ℝ} {X : Ω → X_space} {P : Measure Ω} {𝒟 : Set (X_space → Bool)}
    {d_star : X_space → Bool} : IsOptimalRegime Y X P 𝒟 d_star ↔
      d_star ∈ 𝒟 ∧ ∀ d ∈ 𝒟, regimeValue Y X P d ≤ regimeValue Y X P d_star := by rfl

/-- Model-based optimal rule $d^*_\theta(x) = \mathbf{1}\{Q_{x, 1}(\theta) > Q_{x, 0}(\theta)\}$. -/
noncomputable def optimalQRegime {X_space Θ : Type*} (Q : Θ → X_space → Bool → ℝ)
    (θ : Θ) (x : X_space) : Bool := decide (Q θ x false < Q θ x true)
lemma optimalQRegime_def {X_space Θ : Type*} (Q : Θ → X_space → Bool → ℝ) (θ : Θ) :
    optimalQRegime Q θ = fun x : X_space ↦ decide (Q θ x false < Q θ x true) := by rfl
@[simp, grind =] lemma optimalQRegime_apply {X_space Θ : Type*} (Q : Θ → X_space → Bool → ℝ)
    (θ : Θ) (x : X_space) : optimalQRegime Q θ x = decide (Q θ x false < Q θ x true) := by rfl

private lemma measurable_optimalQRegime {X_space Θ : Type*} [MeasurableSpace X_space]
    {Q : Θ → X_space → Bool → ℝ} {θ : Θ}
    (hQ₀ : Measurable fun x ↦ Q θ x false) (hQ₁ : Measurable fun x ↦ Q θ x true) :
    Measurable (optimalQRegime Q θ) := by
  rw [show optimalQRegime Q θ = fun x : X_space ↦ if Q θ x false < Q θ x true then true else false
    by ext x; rw [optimalQRegime_apply]; by_cases h : Q θ x false < Q θ x true <;> simp [h]]
  exact Measurable.ite (measurableSet_lt hQ₀ hQ₁) measurable_const measurable_const

private lemma q_optimalQRegime_eq_max {X_space Θ : Type*} (Q : Θ → X_space → Bool → ℝ)
    (θ : Θ) (x : X_space) : Q θ x true * (if optimalQRegime Q θ x then 1 else 0) +
      Q θ x false * (1 - if optimalQRegime Q θ x then 1 else 0) =
      max (Q θ x true) (Q θ x false) := by
  rw [optimalQRegime_apply]; by_cases h : Q θ x false < Q θ x true
  · simp [h, max_eq_left h.le]
  · simp [h, max_eq_right (not_lt.mp h)]

/-- Optimal regime-value feature $\phi^*(\theta) = \int \max_a Q_{X, a}(\theta)\, dP$. -/
noncomputable def optimalRegimeValueFeature {Ω X_space Θ : Type*} [MeasurableSpace Ω]
    (Q : Θ → X_space → Bool → ℝ) (X : Ω → X_space) (P : Measure Ω) (θ : Θ) : ℝ :=
  ∫ ω, max (Q θ (X ω) true) (Q θ (X ω) false) ∂P
lemma optimalRegimeValueFeature_def {Ω X_space Θ : Type*} [MeasurableSpace Ω]
    (Q : Θ → X_space → Bool → ℝ) (X : Ω → X_space) (P : Measure Ω) :
    optimalRegimeValueFeature Q X P =
      fun θ ↦ ∫ ω, max (Q θ (X ω) true) (Q θ (X ω) false) ∂P := by rfl
@[simp, grind =] lemma optimalRegimeValueFeature_apply {Ω X_space Θ : Type*} [MeasurableSpace Ω]
    (Q : Θ → X_space → Bool → ℝ) (X : Ω → X_space) (P : Measure Ω) (θ : Θ) :
    optimalRegimeValueFeature Q X P θ = ∫ ω, max (Q θ (X ω) true) (Q θ (X ω) false) ∂P := by rfl

section OptimalQIdentification
variable {Ω X_space Θ : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X_space]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → X_space} {A : Ω → Bool} {Y : Bool → Ω → ℝ}
  {Q : Θ → X_space → Bool → ℝ} {θ : Θ} (hX : Measurable X) (hA : Measurable A)
  (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
  (hY₀_int : Integrable (Y false) P) (hY₁_int : Integrable (Y true) P)
  (hUnc : IsUnconfounded A (Y false) (Y true) (MeasurableSpace.comap X inferInstance) hX.comap_le P)
  (hPos : ∀ᵐ ω ∂P, 0 < propensityScore A (MeasurableSpace.comap X inferInstance) P ω ∧
    propensityScore A (MeasurableSpace.comap X inferInstance) P ω < 1)
  (hQ_meas : ∀ b, Measurable fun x ↦ Q θ x b) (hQ_int : ∀ b, Integrable (fun ω ↦ Q θ (X ω) b) P)
  (hQ_spec : P[realizedOutcome A Y |
    MeasurableSpace.comap X inferInstance ⊔ MeasurableSpace.comap A inferInstance] =ᵐ[P]
    fun ω ↦ Q θ (X ω) (A ω))
include hX hA hY₀_meas hY₁_meas hY₀_int hY₁_int hUnc hPos hQ_meas hQ_int hQ_spec

/-- **Population value of `optimalQRegime` (`\eqref{eq:valueoptregime}`).** -/
theorem regimeValue_optimalQRegime_eq_integral_max :
    regimeValue Y X P (optimalQRegime Q θ) = ∫ ω, max (Q θ (X ω) true) (Q θ (X ω) false) ∂P := by
  rw [regimeValue_eq_integral_Q hX hA hY₀_meas hY₁_meas hY₀_int hY₁_int hUnc hQ_spec
    (measurable_optimalQRegime (hQ_meas false) (hQ_meas true)) hPos hQ_meas hQ_int]
  congr 1; ext ω; exact q_optimalQRegime_eq_max Q θ (X ω)

/-- **Optimality of `optimalQRegime` over all measurable decision rules.** -/
theorem isOptimalRegime_optimalQRegime :
    IsOptimalRegime Y X P {d : X_space → Bool | Measurable d} (optimalQRegime Q θ) := by
  rw [isOptimalRegime_iff]
  refine ⟨measurable_optimalQRegime (hQ_meas false) (hQ_meas true), fun d hd ↦ ?_⟩
  rw [regimeValue_eq_integral_Q hX hA hY₀_meas hY₁_meas hY₀_int hY₁_int hUnc hQ_spec hd
      hPos hQ_meas hQ_int,
    regimeValue_optimalQRegime_eq_integral_max hX hA hY₀_meas hY₁_meas hY₀_int hY₁_int hUnc
      hPos hQ_meas hQ_int hQ_spec]
  have hdX : MeasurableSet {ω | d (X ω) = true} := (hd.comp hX) (measurableSet_singleton true)
  exact integral_mono (Integrable.add (integrable_mul_ite_zero_one (hQ_int true) hdX)
    (integrable_mul_one_sub_ite (hQ_int false) hdX)) ((hQ_int true).sup (hQ_int false))
    fun ω ↦ by cases d (X ω) <;> simp
end OptimalQIdentification

/-- Linear-model optimal rule $d^*_\theta(x) = \mathbf{1}\{\theta_3 + \theta_4 x_1 + \theta_5 x_2 >
0\}$ (`Revision1.tex` L862). -/
theorem optimalQRegime_linearQFunction (θ : Fin 6 → ℝ) (x : Fin 2 → ℝ) :
    optimalQRegime linearQFunction θ x = decide (0 < θ 3 + θ 4 * x 0 + θ 5 * x 1) := by
  rw [optimalQRegime_apply, linearQFunction_apply, linearQFunction_apply]
  simp only [↓reduceIte, Bool.false_eq_true, add_zero]
  exact decide_eq_decide.mpr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Linear-model formula for `optimalRegimeValueFeature` (`\eqref{eq:dstarex}`). -/
theorem optimalRegimeValueFeature_linearQFunction {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → Fin 2 → ℝ) (P : Measure Ω) (θ : Fin 6 → ℝ) :
    optimalRegimeValueFeature linearQFunction X P θ =
      ∫ ω, (θ 0 + θ 1 * X ω 0 + θ 2 * X ω 1 + (θ 3 + θ 4 * X ω 0 + θ 5 * X ω 1) *
        (if 0 < θ 3 + θ 4 * X ω 0 + θ 5 * X ω 1 then 1 else 0)) ∂P := by
  rw [optimalRegimeValueFeature_apply]; congr 1; ext ω
  rw [← q_optimalQRegime_eq_max linearQFunction θ (X ω), optimalQRegime_linearQFunction,
    linearQFunction_apply, linearQFunction_apply]
  by_cases h : 0 < θ 3 + θ 4 * X ω 0 + θ 5 * X ω 1 <;>
    simp only [h, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] <;> ring

section LinearOptimalRegime
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : Ω → Fin 2 → ℝ} {A : Ω → Bool} {Y : Bool → Ω → ℝ} {θ : Fin 6 → ℝ}
  (hX : Measurable X) (hA : Measurable A) (hY₀_meas : Measurable (Y false))
  (hY₁_meas : Measurable (Y true)) (hY₀_int : Integrable (Y false) P)
  (hY₁_int : Integrable (Y true) P)
  (hUnc : IsUnconfounded A (Y false) (Y true) (MeasurableSpace.comap X inferInstance) hX.comap_le P)
  (hPos : ∀ᵐ ω ∂P, 0 < propensityScore A (MeasurableSpace.comap X inferInstance) P ω ∧
    propensityScore A (MeasurableSpace.comap X inferInstance) P ω < 1)
  (hQ_int : ∀ b, Integrable (fun ω ↦ linearQFunction θ (X ω) b) P)
  (hQ_spec : P[realizedOutcome A Y |
    MeasurableSpace.comap X inferInstance ⊔ MeasurableSpace.comap A inferInstance] =ᵐ[P]
    fun ω ↦ linearQFunction θ (X ω) (A ω))
include hX hA hY₀_meas hY₁_meas hY₀_int hY₁_int hUnc hPos hQ_int hQ_spec

/-- **Causal optimal-value formula for `linearQFunction` (`\eqref{eq:dstarex}`).** -/
theorem regimeValue_optimalQRegime_linearQFunction :
    regimeValue Y X P (optimalQRegime linearQFunction θ) =
      ∫ ω, (θ 0 + θ 1 * X ω 0 + θ 2 * X ω 1 + (θ 3 + θ 4 * X ω 0 + θ 5 * X ω 1) *
        (if 0 < θ 3 + θ 4 * X ω 0 + θ 5 * X ω 1 then 1 else 0)) ∂P := by
  rw [regimeValue_optimalQRegime_eq_integral_max hX hA hY₀_meas hY₁_meas hY₀_int hY₁_int
      hUnc hPos (measurable_linearQFunction θ) hQ_int hQ_spec,
    ← optimalRegimeValueFeature_apply, optimalRegimeValueFeature_linearQFunction]

/-- Dominance of `optimalQRegime` over `staticRegime a` under `linearQFunction`. -/
theorem regimeValue_staticRegime_le_optimal_linear (a : Bool) :
    regimeValue Y X P (staticRegime a) ≤
      regimeValue Y X P (optimalQRegime linearQFunction θ) :=
  (isOptimalRegime_optimalQRegime hX hA hY₀_meas hY₁_meas hY₀_int hY₁_int hUnc hPos
    (measurable_linearQFunction θ) hQ_int hQ_spec).2 (staticRegime a) measurable_const

/-- Dominance of `optimalQRegime` over `cholesterolThresholdRegime 120` under `linearQFunction`. -/
theorem regimeValue_cholesterolThreshold_le_optimal_linear :
    regimeValue Y X P (cholesterolThresholdRegime 120) ≤
      regimeValue Y X P (optimalQRegime linearQFunction θ) :=
  (isOptimalRegime_optimalQRegime hX hA hY₀_meas hY₁_meas hY₀_int hY₁_int hUnc hPos
    (measurable_linearQFunction θ) hQ_int hQ_spec).2 (cholesterolThresholdRegime 120)
    (measurable_cholesterolThresholdRegime 120)
end LinearOptimalRegime

/-- Extension-principle preimage commutation for `marginalOracleUpperProb` on $\phi^*$. -/
theorem marginalOracleUpperProb_optimalRegimeValueFeature {Ω X_space Z Θ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Z] {n : ℕ} (P_samp : Measure Z)
    (T : (Fin n → Z) → Θ → ℝ) (θ₀ : Θ) (Q : Θ → X_space → Bool → ℝ) (X : Ω → X_space)
    (P : Measure Ω) (z : Fin n → Z) (C : Set ℝ) :
    marginalOracleUpperProb P_samp T θ₀ (optimalRegimeValueFeature Q X P) z C =
      oracleUpperProb P_samp T θ₀ z
        ((fun θ ↦ ∫ ω, max (Q θ (X ω) true) (Q θ (X ω) false) ∂P) ⁻¹' C) := by
  rw [marginalOracleUpperProb_apply, marginalOracleContour_def,
    possibilityMeasure_marginalContour (oracleContour_nonneg P_samp T θ₀ z)
      (bddAbove_range_oracleContour P_samp T θ₀ z),
    oracleUpperProb_apply, optimalRegimeValueFeature_def]

/-- Extension-principle preimage commutation for `marginalBootUpperProb` on $\phi^*$. -/
theorem marginalBootUpperProb_optimalRegimeValueFeature {Ω X_space Z Θ : Type*}
    [MeasurableSpace Ω] {n : ℕ} [NeZero n] (T : (Fin n → Z) → Θ → ℝ)
    (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ) (Q : Θ → X_space → Bool → ℝ) (X : Ω → X_space)
    (P : Measure Ω) (z : Fin n → Z) (C : Set ℝ) :
    marginalBootUpperProb T T_boot (optimalRegimeValueFeature Q X P) z C =
      bootUpperProb T T_boot z
        ((fun θ ↦ ∫ ω, max (Q θ (X ω) true) (Q θ (X ω) false) ∂P) ⁻¹' C) := by
  rw [marginalBootUpperProb_apply, marginalBootContour_def,
    possibilityMeasure_marginalContour (bootContour_nonneg T T_boot z)
      (bddAbove_range_bootContour T T_boot z),
    bootUpperProb_apply, optimalRegimeValueFeature_def]

/-! ### Non-vacuity witness on a genuine probability space -/

private noncomputable def dtrWitnessMeasure : Measure (Bool × Bool) := (4 : ℝ≥0∞)⁻¹ • Measure.count
private instance instIsProbabilityMeasureDtrWitnessMeasure :
    IsProbabilityMeasure dtrWitnessMeasure := by
  refine ⟨?_⟩
  have huniv : (Set.univ : Set (Bool × Bool)).encard = 4 := by
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]; rfl
  rw [dtrWitnessMeasure, smul_apply, Measure.count_apply MeasurableSet.univ, huniv,
    ENat.toENNReal_ofNat, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma integral_dtrWitnessMeasure (f : Bool × Bool → ℝ) :
    ∫ p, f p ∂dtrWitnessMeasure =
      (f (false, false) + f (false, true) + f (true, false) + f (true, true)) / 4 := by
  have hs (p : Bool × Bool) : dtrWitnessMeasure {p} = (4 : ℝ≥0∞)⁻¹ := by
    rw [dtrWitnessMeasure, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]
  rw [integral_fintype (f := f) Integrable.of_finite, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, measureReal_def, hs, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    smul_eq_mul]; ring

private noncomputable def dtrWitnessX (p : Bool × Bool) : Fin 2 → ℝ :=
  ![if p.1 then 200 else 100, 4]
private noncomputable def dtrWitnessY (b : Bool) (p : Bool × Bool) : ℝ :=
  linearQFunction hypertensionTrueTheta (dtrWitnessX p) b

private lemma comap_dtrWitnessX_eq : MeasurableSpace.comap dtrWitnessX inferInstance =
    MeasurableSpace.comap (Prod.fst : Bool × Bool → Bool) inferInstance := by
  refine le_antisymm ?_ ?_
  · rw [show dtrWitnessX = (fun u : Bool ↦ (![if u then (200 : ℝ) else 100, 4] : Fin 2 → ℝ)) ∘
        Prod.fst from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono Measurable.of_discrete.comap_le
  · have hdec : Measurable fun x : Fin 2 → ℝ ↦ if (150 : ℝ) < x 0 then true else false :=
      Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply 0))
        measurable_const measurable_const
    rw [show (Prod.fst : Bool × Bool → Bool) =
        (fun x : Fin 2 → ℝ ↦ if (150 : ℝ) < x 0 then true else false) ∘ dtrWitnessX by
      ext ⟨u, _⟩; cases u <;> simp [dtrWitnessX] <;> norm_num, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hdec.comap_le

/-- **Joint non-vacuity witness for Section 5 causal identification, Q-learning, and optimal
regimes** on `Bool × Bool` with non-constant covariates $X \in \{(100, 4), (200, 4)\}$ and strict
dominance $9.5 > -9$ of `optimalQRegime` over `staticRegime true`. -/
theorem exists_dtr_causal_qLearning_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : Nontrivial Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P) (X : Ω → Fin 2 → ℝ) (A : Ω → Bool)
      (Y : Bool → Ω → ℝ) (hX : Measurable X),
      Measurable A ∧ Measurable (Y false) ∧ Measurable (Y true) ∧
      MemLp (realizedOutcome A Y) 2 P ∧
      (∀ ϑ, MemLp (fun ω ↦ linearQFunction ϑ (X ω) (A ω)) 2 P) ∧
      IsUnconfounded A (Y false) (Y true) (MeasurableSpace.comap X inferInstance) hX.comap_le P ∧
      (∀ᵐ ω ∂P, 0 < propensityScore A (MeasurableSpace.comap X inferInstance) P ω ∧
        propensityScore A (MeasurableSpace.comap X inferInstance) P ω < 1) ∧
      (P[realizedOutcome A Y |
        MeasurableSpace.comap X inferInstance ⊔ MeasurableSpace.comap A inferInstance] =ᵐ[P]
        fun ω ↦ linearQFunction hypertensionTrueTheta (X ω) (A ω)) ∧
      IsPopulationRiskMinimizer (P.map fun ω ↦ (X ω, A ω, realizedOutcome A Y ω))
        (qLearningLoss linearQFunction) hypertensionTrueTheta ∧
      regimeValue Y X P (staticRegime true) <
        regimeValue Y X P (optimalQRegime linearQFunction hypertensionTrueTheta) := by
  have hmX : Measurable dtrWitnessX := Measurable.of_discrete
  have hmA : Measurable (Prod.snd : Bool × Bool → Bool) := measurable_snd
  have hfst : Measurable (Prod.fst : Bool × Bool → Bool) := measurable_fst
  have hprop : propensityScore Prod.snd (MeasurableSpace.comap dtrWitnessX inferInstance)
      dtrWitnessMeasure =ᵐ[dtrWitnessMeasure] fun _ ↦ (1 / 2 : ℝ) := by
    rw [propensityScore_def, comap_dtrWitnessX_eq]
    refine (TauCeti.MeasureTheory.ae_eq_condExp_of_forall_setIntegral_fiber_eq hfst
      Integrable.of_finite Integrable.of_finite stronglyMeasurable_const.aestronglyMeasurable
      fun u ↦ ?_).symm
    rw [← integral_indicator (hfst (measurableSet_singleton u)),
      ← integral_indicator (hfst (measurableSet_singleton u)),
      integral_dtrWitnessMeasure, integral_dtrWitnessMeasure]
    cases u <;> simp <;> norm_num
  have hUnc : IsUnconfounded Prod.snd (dtrWitnessY false) (dtrWitnessY true)
      (MeasurableSpace.comap dtrWitnessX inferInstance) hmX.comap_le dtrWitnessMeasure := by
    rw [isUnconfounded_iff]
    have hY_le : MeasurableSpace.comap (fun p ↦ (dtrWitnessY false p, dtrWitnessY true p))
        inferInstance ≤ MeasurableSpace.comap dtrWitnessX inferInstance := by
      rw [show (fun p ↦ (dtrWitnessY false p, dtrWitnessY true p)) =
          (fun x ↦ (linearQFunction hypertensionTrueTheta x false,
            linearQFunction hypertensionTrueTheta x true)) ∘ dtrWitnessX from rfl,
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        ((measurable_linearQFunction hypertensionTrueTheta false).prodMk
          (measurable_linearQFunction hypertensionTrueTheta true)).comap_le
    refine condIndep_of_condIndep_of_le_right (TauCeti.Probability.condIndep_of_indicator_condExp_eq
      hmA.comap_le hmX.comap_le hmX.comap_le fun H hH ↦ ?_) hY_le
    have hsm := ((measurable_const.indicator hH) :
      Measurable[MeasurableSpace.comap dtrWitnessX inferInstance]
        (H.indicator fun _ ↦ (1 : ℝ))).stronglyMeasurable
    rw [condExp_of_stronglyMeasurable (sup_le hmA.comap_le hmX.comap_le)
      (hsm.mono le_sup_right) Integrable.of_finite,
      condExp_of_stronglyMeasurable hmX.comap_le hsm Integrable.of_finite]
  have hQ_spec : dtrWitnessMeasure[realizedOutcome Prod.snd dtrWitnessY |
      MeasurableSpace.comap dtrWitnessX inferInstance ⊔
        MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[dtrWitnessMeasure]
      fun ω ↦ linearQFunction hypertensionTrueTheta (dtrWitnessX ω) ω.2 :=
    EventuallyEq.of_eq <| condExp_of_stronglyMeasurable (sup_le hmX.comap_le hmA.comap_le)
      (stronglyMeasurable_Q_comp_XA (measurable_linearQFunction hypertensionTrueTheta))
      Integrable.of_finite
  refine ⟨Bool × Bool, inferInstance, inferInstance, inferInstance, dtrWitnessMeasure,
    inferInstance, dtrWitnessX, Prod.snd, dtrWitnessY, hmX, hmA, Measurable.of_discrete,
    Measurable.of_discrete, MemLp.of_discrete, fun _ ↦ MemLp.of_discrete, hUnc,
    hprop.mono fun _ hω ↦ by rw [hω]; norm_num, hQ_spec,
    isPopulationRiskMinimizer_qLearningLoss hmX hmA
      (hmA.realizedOutcome Measurable.of_discrete Measurable.of_discrete)
      measurable_linearQFunction MemLp.of_discrete (fun _ ↦ MemLp.of_discrete) hQ_spec, ?_⟩
  rw [regimeValue_apply, regimeValue_apply, integral_dtrWitnessMeasure, integral_dtrWitnessMeasure]
  simp only [regimePotentialOutcome_apply, realizedOutcome_apply, Function.comp_apply,
    staticRegime_apply, optimalQRegime_linearQFunction, dtrWitnessY, dtrWitnessX,
    hypertensionTrueTheta_def, linearQFunction_apply]
  norm_num

end Papers.arxiv_2112_10232
