module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dilip Arumugam, Benjamin Van Roy, "The
   Value of Information When Deciding What to Learn", arXiv:2110.13973 (v1),
   https://arxiv.org/abs/2110.13973. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13973.Defs

import PaperLib.InformationTheory.KullbackLeibler.GibbsVariational

/-!
# Measure-Theoretic Blahut–Arimoto Update, Variational Inequalities, and Monotonicity

Well-posedness of the normalization factor $\alpha_{\mathbb{Q}_\chi, \beta}$, the tilted joint
update $d\mathbb{Q}_{\mathcal{E}, \chi} / d(\mathbb{P}_{\mathcal{E}} \times \mathbb{Q}_\chi)$,
source-marginal preservation, exact Kullback–Leibler variational identities and inequalities,
alternating-optimization monotonicity, and finite-alphabet discrete correspondence for
`arXiv:2110.13973v1` (*The Value of Information When Deciding What to Learn*, Dilip Arumugam and
Benjamin Van Roy), proved under standard Lean axioms.

## Main declarations

- Normalization and tilted joint update: `integrable_exp_neg_mul_dist`,
  `integral_exp_neg_mul_dist_pos`, `integral_exp_neg_mul_dist_le_one`, `one_le_baNormFactor`,
  `baNormFactor_pos`, `log_baNormFactor_nonneg`, `measurable_baNormFactor`,
  `baNormFactor_mul_integral_exp_eq_one`, `measurable_baUpdateDensity`, `baUpdateDensity_pos`,
  `baUpdateDensity_lt_top`, `baJointUpdate_absolutelyContinuous`,
  `prod_absolutelyContinuous_baJointUpdate`, `rnDeriv_baJointUpdate`, `baJointUpdate_prod_univ`,
  `baJointUpdate_fst`, `isProbabilityMeasure_baJointUpdate`, `baJointUpdate_mem_rdJointSet`,
  `baJointUpdate_toMeasure_eq_channelJointPMF`.
- Exact KL decompositions and variational inequalities: `baFunctional_snd_eq`,
  `baFunctional_eq_snd_add_klDiv`, `lemma_ba_ineqs_first`, `lemma_ba_ineqs_first_real`,
  `baFunctional_baJointUpdate_eq_lintegral_log`, `baFunctional_eq_klDiv_add_baJointUpdate`,
  `lemma_ba_ineqs_second`, `lemma_ba_ineqs_second_real`, `lemma_ba_ineqs`, `lemma_ba_ineqs_real`.
- Measure-theoretic Blahut–Arimoto alternating optimization:
  `isProbabilityMeasure_baMeasureMargSeq`, `baMeasureJointSeq_mem_rdJointSet`,
  `isProbabilityMeasure_baMeasureJointSeq`, `baFunctional_baMeasureJointSeq_succ_le`,
  `baFunctional_baMeasureMargSeq_succ_le`, `baFunctional_baMeasureSeq_succ_le`,
  `antitone_baFunctional_baMeasureSeq`, `antitone_baFunctionalReal_baMeasureSeq_of_ne_top`,
  `mutualInfo_add_expectedDistortion_baMeasureJointSeq_succ_le`,
  `antitone_mutualInfo_add_expectedDistortion_baMeasureJointSeq`, `baMeasureMargSeq_toMeasure_eq`,
  `baMeasureJointSeq_toMeasure_eq`, `baFunctionalReal_channelJointPMF_eq_rdLagrangian`,
  `baFunctionalReal_baMeasureSeq_succ_eq_rdLagrangian`.

## Source correspondence

In `neurips_arxiv.tex` (`arXiv:2110.13973v1`):
- Section 2.3 (`Eq. (3)`, lines 206–218): normalization bounds,
  Radon–Nikodym derivative of `baJointUpdate`, and source-marginal preservation.
- Section 2.3 (`Lemma 2`, lines 220–227) & Appendix C (lines 492–528): exact
  Kullback–Leibler identities and both Blahut–Arimoto variational inequalities.
- Section 2.3 (line 229 & line 182): measure-theoretic Blahut–Arimoto monotonicity and
  correspondence with finite-alphabet `InformationTheory.blahutArimotoIter`.

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2110_13973

section PartitionAndTiltedUpdate

/-- Every Boltzmann weight `Real.exp (-β * d z)` lies in `(0, 1]` when `0 ≤ β` and `0 ≤ d z`. -/
theorem exp_neg_mul_dist_mem_Ioc {Θ Ξ : Type*} {d : Θ × Ξ → ℝ} (hd_nn : ∀ z, 0 ≤ d z)
    {β : ℝ} (hβ : 0 ≤ β) (z : Θ × Ξ) : Real.exp (-β * d z) ∈ Set.Ioc 0 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by nlinarith [hd_nn z])⟩

/-- The tilted update density `baUpdateDensity Q_χ d β` is finite everywhere. -/
theorem baUpdateDensity_lt_top {Θ Ξ : Type*} [MeasurableSpace Ξ]
    (Q_χ : Measure Ξ) (d : Θ × Ξ → ℝ) (β : ℝ) (z : Θ × Ξ) : baUpdateDensity Q_χ d β z < ⊤ := by
  rw [baUpdateDensity_apply]; exact ENNReal.ofReal_lt_top

variable {Θ Ξ : Type*} [MeasurableSpace Θ] [MeasurableSpace Ξ]

/-- For each `e : Θ`, `x ↦ Real.exp (-β * d (e, x))` is integrable against `Q_χ`. -/
theorem integrable_exp_neg_mul_dist (Q_χ : Measure Ξ) [IsProbabilityMeasure Q_χ]
    {d : Θ × Ξ → ℝ} (hd_meas : Measurable d) (hd_nn : ∀ z, 0 ≤ d z) {β : ℝ} (hβ : 0 ≤ β) (e : Θ) :
    Integrable (fun x ↦ Real.exp (-β * d (e, x))) Q_χ := by
  have hmeas : Measurable (fun x ↦ Real.exp (-β * d (e, x))) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul (hd_meas.comp measurable_prodMk_left))
  refine (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hmem := exp_neg_mul_dist_mem_Ioc hd_nn hβ (e, x)
  rw [Real.norm_of_nonneg hmem.1.le]; exact hmem.2

/-- For each `e : Θ`, the partition integral `∫ x, Real.exp (-β * d (e, x)) ∂Q_χ` is positive. -/
theorem integral_exp_neg_mul_dist_pos (Q_χ : Measure Ξ) [IsProbabilityMeasure Q_χ]
    {d : Θ × Ξ → ℝ} (hd_meas : Measurable d) (hd_nn : ∀ z, 0 ≤ d z) {β : ℝ} (hβ : 0 ≤ β) (e : Θ) :
    0 < ∫ x, Real.exp (-β * d (e, x)) ∂Q_χ := by
  refine (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    (integrable_exp_neg_mul_dist Q_χ hd_meas hd_nn hβ e)).mpr ?_
  have hsupp : Function.support (fun x ↦ Real.exp (-β * d (e, x))) = Set.univ := by
    ext x; simp [(Real.exp_pos _).ne']
  rw [hsupp, measure_univ]; exact one_pos

/-- For each `e : Θ`, the partition integral `∫ x, Real.exp (-β * d (e, x)) ∂Q_χ` is at most `1`. -/
theorem integral_exp_neg_mul_dist_le_one (Q_χ : Measure Ξ) [IsProbabilityMeasure Q_χ]
    {d : Θ × Ξ → ℝ} (hd_meas : Measurable d) (hd_nn : ∀ z, 0 ≤ d z) {β : ℝ} (hβ : 0 ≤ β) (e : Θ) :
    ∫ x, Real.exp (-β * d (e, x)) ∂Q_χ ≤ 1 :=
  (integral_mono_ae (integrable_exp_neg_mul_dist Q_χ hd_meas hd_nn hβ e) (integrable_const (1 : ℝ))
    (ae_of_all _ fun x ↦ (exp_neg_mul_dist_mem_Ioc hd_nn hβ (e, x)).2)).trans_eq (by simp)

/-- The normalization factor `baNormFactor Q_χ d β e` is at least `1`. -/
theorem one_le_baNormFactor (Q_χ : Measure Ξ) [IsProbabilityMeasure Q_χ]
    {d : Θ × Ξ → ℝ} (hd_meas : Measurable d) (hd_nn : ∀ z, 0 ≤ d z) {β : ℝ} (hβ : 0 ≤ β) (e : Θ) :
    1 ≤ baNormFactor Q_χ d β e := by
  rw [baNormFactor_def]
  exact (one_le_inv₀ (integral_exp_neg_mul_dist_pos Q_χ hd_meas hd_nn hβ e)).mpr
    (integral_exp_neg_mul_dist_le_one Q_χ hd_meas hd_nn hβ e)

/-- The normalization factor `baNormFactor Q_χ d β e` is strictly positive. -/
theorem baNormFactor_pos (Q_χ : Measure Ξ) [IsProbabilityMeasure Q_χ]
    {d : Θ × Ξ → ℝ} (hd_meas : Measurable d) (hd_nn : ∀ z, 0 ≤ d z) {β : ℝ} (hβ : 0 ≤ β) (e : Θ) :
    0 < baNormFactor Q_χ d β e :=
  zero_lt_one.trans_le (one_le_baNormFactor Q_χ hd_meas hd_nn hβ e)

/-- The logarithm of `baNormFactor Q_χ d β e` is nonnegative. -/
theorem log_baNormFactor_nonneg (Q_χ : Measure Ξ) [IsProbabilityMeasure Q_χ]
    {d : Θ × Ξ → ℝ} (hd_meas : Measurable d) (hd_nn : ∀ z, 0 ≤ d z) {β : ℝ} (hβ : 0 ≤ β) (e : Θ) :
    0 ≤ Real.log (baNormFactor Q_χ d β e) :=
  Real.log_nonneg (one_le_baNormFactor Q_χ hd_meas hd_nn hβ e)

/-- Multiplying `baNormFactor Q_χ d β e` by the partition integral equals `1`. -/
theorem baNormFactor_mul_integral_exp_eq_one (Q_χ : Measure Ξ) [IsProbabilityMeasure Q_χ]
    {d : Θ × Ξ → ℝ} (hd_meas : Measurable d) (hd_nn : ∀ z, 0 ≤ d z) {β : ℝ} (hβ : 0 ≤ β) (e : Θ) :
    baNormFactor Q_χ d β e * ∫ x, Real.exp (-β * d (e, x)) ∂Q_χ = 1 := by
  rw [baNormFactor_def]
  exact inv_mul_cancel₀ (integral_exp_neg_mul_dist_pos Q_χ hd_meas hd_nn hβ e).ne'

/-- Measurability of `baNormFactor Q_χ d β` as a function of the environment. -/
theorem measurable_baNormFactor (Q_χ : Measure Ξ) [IsProbabilityMeasure Q_χ]
    {d : Θ × Ξ → ℝ} (hd_meas : Measurable d) (hd_nn : ∀ z, 0 ≤ d z) {β : ℝ} (hβ : 0 ≤ β) :
    Measurable (baNormFactor Q_χ d β) := by
  have hker : Measurable (fun z : Θ × Ξ ↦ ENNReal.ofReal (Real.exp (-β * d z))) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul hd_meas)).ennreal_ofReal
  have heq : baNormFactor Q_χ d β = fun e ↦
      ((∫⁻ x, ENNReal.ofReal (Real.exp (-β * d (e, x))) ∂Q_χ).toReal)⁻¹ := by
    ext e
    rw [baNormFactor_def,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_dist Q_χ hd_meas hd_nn hβ e)
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
  rw [heq]; exact (hker.lintegral_prod_right').ennreal_toReal.inv

/-- The tilted update density `baUpdateDensity Q_χ d β` is measurable on `Θ × Ξ`. -/
theorem measurable_baUpdateDensity (Q_χ : Measure Ξ) [IsProbabilityMeasure Q_χ]
    {d : Θ × Ξ → ℝ} (hd_meas : Measurable d) (hd_nn : ∀ z, 0 ≤ d z) {β : ℝ} (hβ : 0 ≤ β) :
    Measurable (baUpdateDensity Q_χ d β) := by
  rw [baUpdateDensity_def]
  exact (((measurable_baNormFactor Q_χ hd_meas hd_nn hβ).comp measurable_fst).mul
    (Real.continuous_exp.measurable.comp (measurable_const.mul hd_meas))).ennreal_ofReal

/-- The tilted update density `baUpdateDensity Q_χ d β` is strictly positive everywhere. -/
theorem baUpdateDensity_pos (Q_χ : Measure Ξ) [IsProbabilityMeasure Q_χ]
    {d : Θ × Ξ → ℝ} (hd_meas : Measurable d) (hd_nn : ∀ z, 0 ≤ d z)
    {β : ℝ} (hβ : 0 ≤ β) (z : Θ × Ξ) : 0 < baUpdateDensity Q_χ d β z := by
  rw [baUpdateDensity_apply, ENNReal.ofReal_pos]
  exact mul_pos (baNormFactor_pos Q_χ hd_meas hd_nn hβ z.1) (Real.exp_pos _)

/-- `baJointUpdate P_E Q_χ d β` is absolutely continuous with respect to `P_E.prod Q_χ`. -/
theorem baJointUpdate_absolutelyContinuous (P_E : Measure Θ) (Q_χ : Measure Ξ)
    (d : Θ × Ξ → ℝ) (β : ℝ) : baJointUpdate P_E Q_χ d β ≪ P_E.prod Q_χ := by
  rw [baJointUpdate_def]; exact withDensity_absolutelyContinuous _ _

/-- `P_E.prod Q_χ` is absolutely continuous with respect to `baJointUpdate P_E Q_χ d β`. -/
theorem prod_absolutelyContinuous_baJointUpdate (P_E : Measure Θ) (Q_χ : Measure Ξ)
    [IsProbabilityMeasure Q_χ] {d : Θ × Ξ → ℝ} (hd_meas : Measurable d) (hd_nn : ∀ z, 0 ≤ d z)
    {β : ℝ} (hβ : 0 ≤ β) : P_E.prod Q_χ ≪ baJointUpdate P_E Q_χ d β := by
  rw [baJointUpdate_def]
  exact withDensity_absolutelyContinuous'
    (measurable_baUpdateDensity Q_χ hd_meas hd_nn hβ).aemeasurable
    (ae_of_all _ fun z ↦ (baUpdateDensity_pos Q_χ hd_meas hd_nn hβ z).ne')

/-- Radon–Nikodym derivative of `baJointUpdate` with respect to `P_E.prod Q_χ`. -/
theorem rnDeriv_baJointUpdate (P_E : Measure Θ) [IsProbabilityMeasure P_E]
    (Q_χ : Measure Ξ) [IsProbabilityMeasure Q_χ] {d : Θ × Ξ → ℝ}
    (hd_meas : Measurable d) (hd_nn : ∀ z, 0 ≤ d z) {β : ℝ} (hβ : 0 ≤ β) :
    (baJointUpdate P_E Q_χ d β).rnDeriv (P_E.prod Q_χ) =ᵐ[P_E.prod Q_χ]
      baUpdateDensity Q_χ d β := by
  rw [baJointUpdate_def]
  exact Measure.rnDeriv_withDensity (P_E.prod Q_χ) (measurable_baUpdateDensity Q_χ hd_meas hd_nn hβ)

private lemma lintegral_baUpdateDensity_eq_one (Q_χ : Measure Ξ) [IsProbabilityMeasure Q_χ]
    {d : Θ × Ξ → ℝ} (hd_meas : Measurable d) (hd_nn : ∀ z, 0 ≤ d z) {β : ℝ} (hβ : 0 ≤ β) (e : Θ) :
    ∫⁻ x, baUpdateDensity Q_χ d β (e, x) ∂Q_χ = 1 := by
  have hint := (integrable_exp_neg_mul_dist Q_χ hd_meas hd_nn hβ e).const_mul
    (baNormFactor Q_χ d β e)
  simp_rw [baUpdateDensity_apply]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ mul_nonneg (baNormFactor_nonneg Q_χ d β e) (Real.exp_pos _).le),
    integral_const_mul, baNormFactor_mul_integral_exp_eq_one Q_χ hd_meas hd_nn hβ e,
    ENNReal.ofReal_one]

/-- Rectangle identity `baJointUpdate P_E Q_χ d β (A ×ˢ Set.univ) = P_E A` via Tonelli. -/
theorem baJointUpdate_prod_univ (P_E : Measure Θ) [IsProbabilityMeasure P_E]
    (Q_χ : Measure Ξ) [IsProbabilityMeasure Q_χ] {d : Θ × Ξ → ℝ}
    (hd_meas : Measurable d) (hd_nn : ∀ z, 0 ≤ d z) {β : ℝ} (hβ : 0 ≤ β)
    {A : Set Θ} (hA : MeasurableSet A) : baJointUpdate P_E Q_χ d β (A ×ˢ Set.univ) = P_E A := by
  rw [baJointUpdate_def, withDensity_apply _ (hA.prod MeasurableSet.univ),
    ← Measure.prod_restrict A Set.univ, Measure.restrict_univ,
    lintegral_prod _ (measurable_baUpdateDensity Q_χ hd_meas hd_nn hβ).aemeasurable]
  simp_rw [lintegral_baUpdateDensity_eq_one Q_χ hd_meas hd_nn hβ]; simp

/-- The first marginal of `baJointUpdate P_E Q_χ d β` equals `P_E`. -/
@[simp]
theorem baJointUpdate_fst (P_E : Measure Θ) [IsProbabilityMeasure P_E]
    (Q_χ : Measure Ξ) [IsProbabilityMeasure Q_χ] {d : Θ × Ξ → ℝ}
    (hd_meas : Measurable d) (hd_nn : ∀ z, 0 ≤ d z) {β : ℝ} (hβ : 0 ≤ β) :
    (baJointUpdate P_E Q_χ d β).fst = P_E := by
  ext A hA
  rw [Measure.fst_apply hA, ← Set.prod_univ, baJointUpdate_prod_univ P_E Q_χ hd_meas hd_nn hβ hA]

/-- `baJointUpdate P_E Q_χ d β` is a probability measure. -/
theorem isProbabilityMeasure_baJointUpdate (P_E : Measure Θ) [IsProbabilityMeasure P_E]
    (Q_χ : Measure Ξ) [IsProbabilityMeasure Q_χ] {d : Θ × Ξ → ℝ}
    (hd_meas : Measurable d) (hd_nn : ∀ z, 0 ≤ d z) {β : ℝ} (hβ : 0 ≤ β) :
    IsProbabilityMeasure (baJointUpdate P_E Q_χ d β) :=
  ⟨by rw [← Set.univ_prod_univ, baJointUpdate_prod_univ P_E Q_χ hd_meas hd_nn hβ
    MeasurableSet.univ, measure_univ]⟩

/-- `baJointUpdate P_E Q_χ d β` belongs to `rdJointSet P_E`. -/
theorem baJointUpdate_mem_rdJointSet (P_E : Measure Θ) [IsProbabilityMeasure P_E]
    (Q_χ : Measure Ξ) [IsProbabilityMeasure Q_χ] {d : Θ × Ξ → ℝ}
    (hd_meas : Measurable d) (hd_nn : ∀ z, 0 ≤ d z) {β : ℝ} (hβ : 0 ≤ β) :
    baJointUpdate P_E Q_χ d β ∈ rdJointSet P_E :=
  mem_rdJointSet_iff.mpr ⟨isProbabilityMeasure_baJointUpdate P_E Q_χ hd_meas hd_nn hβ,
    baJointUpdate_fst P_E Q_χ hd_meas hd_nn hβ⟩

/-- Over finite measurable singleton spaces, `baJointUpdate` applied to `p.toMeasure` and
`q.toMeasure` agrees with `(channelJointPMF p (baChannelStep d β q)).toMeasure`. -/
theorem baJointUpdate_toMeasure_eq_channelJointPMF
    [Finite Θ] [MeasurableSingletonClass Θ] [Fintype Ξ] [MeasurableSingletonClass Ξ]
    (p : PMF Θ) (q : PMF Ξ) (d : Θ → Ξ → ℝ) (β : ℝ) :
    baJointUpdate p.toMeasure q.toMeasure (fun z ↦ d z.1 z.2) β =
      (InformationTheory.channelJointPMF p (InformationTheory.baChannelStep d β q)).toMeasure := by
  let _ : Fintype Θ := Fintype.ofFinite Θ
  refine Measure.ext_of_singleton fun ⟨e, x⟩ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ (e, x) (measurableSet_singleton _),
    baJointUpdate_def, withDensity_apply' _ {(e, x)},
    lintegral_singleton' Measurable.of_discrete (e, x), ← Set.singleton_prod_singleton,
    Measure.prod_prod, p.toMeasure_apply_singleton e (measurableSet_singleton e),
    q.toMeasure_apply_singleton x (measurableSet_singleton x), channelJointPMF_apply,
    baUpdateDensity_apply, show (fun z : Θ × Ξ ↦ d z.1 z.2) = Function.uncurry d from rfl,
    baNormFactor_toMeasure_eq_inv_baPartitionFn]
  dsimp only [Function.uncurry]
  have hstep : baChannelStep d β q e x =
      ENNReal.ofReal ((q x).toReal * Real.exp (-β * d e x) / baPartitionFn d β q e) := by
    rw [baChannelStep_def, PMF.ofFintype_apply]
  have hfactor : ENNReal.ofReal ((baPartitionFn d β q e)⁻¹ * Real.exp (-β * d e x)) * q x =
      ENNReal.ofReal ((q x).toReal * Real.exp (-β * d e x) / baPartitionFn d β q e) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal (q.apply_ne_top x)]
    rw [← ENNReal.ofReal_mul
      (mul_nonneg (inv_nonneg.mpr (baPartitionFn_pos d β q e).le) (Real.exp_pos _).le)]
    congr 1; ring
  calc ENNReal.ofReal ((baPartitionFn d β q e)⁻¹ * Real.exp (-β * d e x)) * (p e * q x)
      = p e * (ENNReal.ofReal ((baPartitionFn d β q e)⁻¹ * Real.exp (-β * d e x)) * q x) := by ring
    _ = p e * baChannelStep d β q e x := by rw [hfactor, hstep]

end PartitionAndTiltedUpdate

section LemmaBAInequalities

variable {Θ Ξ : Type*} [MeasurableSpace Θ] [MeasurableSpace Ξ]

/-- Evaluating `baFunctional` at `P.snd` for `P ∈ rdJointSet P_E` gives
`mutualInfo P + ENNReal.ofReal β * expectedDistortionENNReal P d`. -/
theorem baFunctional_snd_eq {P_E : Measure Θ} {d : Θ × Ξ → ℝ} {β : ℝ}
    {P : Measure (Θ × Ξ)} (hP : P ∈ rdJointSet P_E) :
    baFunctional P_E d β P P.snd =
      InformationTheory.mutualInfo P + ENNReal.ofReal β * expectedDistortionENNReal P d := by
  obtain ⟨_, hfst⟩ := mem_rdJointSet_iff.mp hP
  rw [baFunctional_def, ← hfst, mutualInfo_def]

/-- Exact KL decomposition in the target marginal variable for `P ∈ rdJointSet P_E`. -/
theorem baFunctional_eq_snd_add_klDiv {P_E : Measure Θ} {d : Θ × Ξ → ℝ} {β : ℝ}
    {P : Measure (Θ × Ξ)} (Q_χ : Measure Ξ) [IsProbabilityMeasure Q_χ] (hP : P ∈ rdJointSet P_E) :
    baFunctional P_E d β P Q_χ =
      baFunctional P_E d β P P.snd + InformationTheory.klDiv P.snd Q_χ := by
  obtain ⟨_, hfst⟩ := mem_rdJointSet_iff.mp hP
  rw [baFunctional_snd_eq hP, baFunctional_def, ← hfst, klDiv_fst_prod_eq_mutualInfo_add P Q_χ]
  abel

/-- First Blahut–Arimoto variational inequality in `ℝ≥0∞`. -/
theorem lemma_ba_ineqs_first {P_E : Measure Θ} {d : Θ × Ξ → ℝ} {β : ℝ}
    {P : Measure (Θ × Ξ)} (Q_χ : Measure Ξ) [IsProbabilityMeasure Q_χ] (hP : P ∈ rdJointSet P_E) :
    baFunctional P_E d β P P.snd ≤ baFunctional P_E d β P Q_χ := by
  rw [baFunctional_eq_snd_add_klDiv Q_χ hP]; exact le_self_add

/-- First Blahut–Arimoto variational inequality in `ℝ` when `baFunctional P_E d β P Q_χ ≠ ⊤`. -/
theorem lemma_ba_ineqs_first_real {P_E : Measure Θ} {d : Θ × Ξ → ℝ} {β : ℝ}
    {P : Measure (Θ × Ξ)} (Q_χ : Measure Ξ) [IsProbabilityMeasure Q_χ]
    (hP : P ∈ rdJointSet P_E) (hfin : baFunctional P_E d β P Q_χ ≠ ⊤) :
    baFunctionalReal P_E d β P P.snd ≤ baFunctionalReal P_E d β P Q_χ := by
  rw [baFunctionalReal_def, baFunctionalReal_def]
  exact ENNReal.toReal_mono hfin (lemma_ba_ineqs_first Q_χ hP)

/-- Exact partition-logarithm representation of `baFunctional` evaluated at `baJointUpdate`. -/
theorem baFunctional_baJointUpdate_eq_lintegral_log (P_E : Measure Θ) [IsProbabilityMeasure P_E]
    (Q_χ : Measure Ξ) [IsProbabilityMeasure Q_χ] {d : Θ × Ξ → ℝ}
    (hd_meas : Measurable d) (hd_nn : ∀ z, 0 ≤ d z) {β : ℝ} (hβ : 0 ≤ β) :
    baFunctional P_E d β (baJointUpdate P_E Q_χ d β) Q_χ =
      ∫⁻ e, ENNReal.ofReal (Real.log (baNormFactor Q_χ d β e)) ∂P_E := by
  have := isProbabilityMeasure_baJointUpdate P_E Q_χ hd_meas hd_nn hβ
  let w : Θ × Ξ → ℝ := fun z ↦ baNormFactor Q_χ d β z.1 * Real.exp (-β * d z)
  have hw_pos : ∀ z, 0 < w z := fun z ↦
    mul_pos (baNormFactor_pos Q_χ hd_meas hd_nn hβ z.1) (Real.exp_pos _)
  have hw_meas : Measurable w :=
    ((measurable_baNormFactor Q_χ hd_meas hd_nn hβ).comp measurable_fst).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul hd_meas))
  have hkl : klDiv (baJointUpdate P_E Q_χ d β) (P_E.prod Q_χ) =
      ∫⁻ z, ENNReal.ofReal (klFun (w z)) ∂(P_E.prod Q_χ) := by
    rw [klDiv_eq_lintegral_klFun_of_ac (baJointUpdate_absolutelyContinuous P_E Q_χ d β)]
    refine lintegral_congr_ae ?_
    filter_upwards [rnDeriv_baJointUpdate P_E Q_χ hd_meas hd_nn hβ] with z hz
    rw [hz, baUpdateDensity_apply, ENNReal.toReal_ofReal (hw_pos z).le]
  have hdist : ENNReal.ofReal β * expectedDistortionENNReal (baJointUpdate P_E Q_χ d β) d =
      ∫⁻ z, ENNReal.ofReal (w z * (β * d z)) ∂(P_E.prod Q_χ) := by
    have hmul_meas : Measurable (fun z : Θ × Ξ ↦ ENNReal.ofReal β * ENNReal.ofReal (d z)) :=
      measurable_const.mul hd_meas.ennreal_ofReal
    rw [expectedDistortionENNReal_def, ← lintegral_const_mul _ hd_meas.ennreal_ofReal,
      baJointUpdate_def, lintegral_withDensity_eq_lintegral_mul _
        (measurable_baUpdateDensity Q_χ hd_meas hd_nn hβ) hmul_meas]
    refine lintegral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp; rw [baUpdateDensity_apply, ← ENNReal.ofReal_mul hβ, ← ENNReal.ofReal_mul (hw_pos z).le]
  have hsum : baFunctional P_E d β (baJointUpdate P_E Q_χ d β) Q_χ =
      ∫⁻ z, ENNReal.ofReal (klFun (w z) + w z * (β * d z)) ∂(P_E.prod Q_χ) := by
    rw [baFunctional_def, hkl, hdist,
      ← lintegral_add_left (f := fun z ↦ ENNReal.ofReal (klFun (w z)))
        ((measurable_klFun.comp hw_meas).ennreal_ofReal)]
    refine lintegral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp; rw [ENNReal.ofReal_add (klFun_nonneg (hw_pos z).le)
      (mul_nonneg (hw_pos z).le (mul_nonneg hβ (hd_nn z)))]
  have hcomb_meas : Measurable (fun z : Θ × Ξ ↦ ENNReal.ofReal (klFun (w z) + w z * (β * d z))) :=
    ((measurable_klFun.comp hw_meas).add
      (hw_meas.mul (measurable_const.mul hd_meas))).ennreal_ofReal
  rw [hsum, lintegral_prod _ hcomb_meas.aemeasurable]
  refine lintegral_congr_ae (ae_of_all _ fun e ↦ ?_); dsimp
  let α := baNormFactor Q_χ d β e
  have hα_pos : 0 < α := baNormFactor_pos Q_χ hd_meas hd_nn hβ e
  have hid : ∀ x : Ξ,
      klFun (w (e, x)) + w (e, x) * (β * d (e, x)) = w (e, x) * Real.log α + 1 - w (e, x) :=
    fun x ↦ by
      rw [klFun_apply]; dsimp [w]
      rw [Real.log_mul hα_pos.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  have hw_int : Integrable (fun x ↦ w (e, x)) Q_χ :=
    (integrable_exp_neg_mul_dist Q_χ hd_meas hd_nn hβ e).const_mul α
  have hwa_int : Integrable (fun x ↦ w (e, x) * Real.log α + 1) Q_χ :=
    (hw_int.mul_const (Real.log α)).add (integrable_const (1 : ℝ))
  have hfg_int : Integrable (fun x ↦ klFun (w (e, x)) + w (e, x) * (β * d (e, x))) Q_χ := by
    simp_rw [hid]; exact hwa_int.sub hw_int
  have hfg_nn : ∀ᵐ x ∂Q_χ, 0 ≤ klFun (w (e, x)) + w (e, x) * (β * d (e, x)) :=
    ae_of_all _ fun x ↦ add_nonneg (klFun_nonneg (hw_pos (e, x)).le)
      (mul_nonneg (hw_pos (e, x)).le (mul_nonneg hβ (hd_nn (e, x))))
  rw [← ofReal_integral_eq_lintegral_ofReal hfg_int hfg_nn]
  congr 1; simp_rw [hid]
  have hw_one : ∫ x, w (e, x) ∂Q_χ = 1 := by
    dsimp [w]; rw [integral_const_mul, baNormFactor_mul_integral_exp_eq_one Q_χ hd_meas hd_nn hβ e]
  rw [integral_sub hwa_int hw_int,
    integral_add (hw_int.mul_const (Real.log α)) (integrable_const (1 : ℝ)),
    integral_mul_const, integral_const, probReal_univ, smul_eq_mul, one_mul, hw_one]; ring

/-- Exact KL decomposition in the joint distribution variable for `P ∈ rdJointSet P_E`. -/
theorem baFunctional_eq_klDiv_add_baJointUpdate (P_E : Measure Θ) [IsProbabilityMeasure P_E]
    (Q_χ : Measure Ξ) [IsProbabilityMeasure Q_χ] {d : Θ × Ξ → ℝ}
    (hd_meas : Measurable d) (hd_nn : ∀ z, 0 ≤ d z) {β : ℝ} (hβ : 0 ≤ β)
    {P : Measure (Θ × Ξ)} (hP : P ∈ rdJointSet P_E) :
    baFunctional P_E d β P Q_χ =
      InformationTheory.klDiv P (baJointUpdate P_E Q_χ d β) +
        baFunctional P_E d β (baJointUpdate P_E Q_χ d β) Q_χ := by
  obtain ⟨hP_prob, hP_fst⟩ := mem_rdJointSet_iff.mp hP
  let R := P_E.prod Q_χ
  let Qj := baJointUpdate P_E Q_χ d β
  have := isProbabilityMeasure_baJointUpdate P_E Q_χ hd_meas hd_nn hβ
  rw [baFunctional_baJointUpdate_eq_lintegral_log P_E Q_χ hd_meas hd_nn hβ]
  let L : Θ → ℝ := fun e ↦ Real.log (baNormFactor Q_χ d β e)
  have hL_meas : Measurable L := (measurable_baNormFactor Q_χ hd_meas hd_nn hβ).log
  have hL_nn : ∀ e, 0 ≤ L e := log_baNormFactor_nonneg Q_χ hd_meas hd_nn hβ
  have hL_map : ∫⁻ e, ENNReal.ofReal (L e) ∂P_E = ∫⁻ z, ENNReal.ofReal (L z.1) ∂P := by
    rw [← hP_fst, Measure.fst, lintegral_map hL_meas.ennreal_ofReal measurable_fst]
  have hdist_eq : ENNReal.ofReal β * expectedDistortionENNReal P d =
      ∫⁻ z, ENNReal.ofReal (β * d z) ∂P := by
    rw [expectedDistortionENNReal_def, ← lintegral_const_mul _ hd_meas.ennreal_ofReal]
    refine lintegral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp; rw [← ENNReal.ofReal_mul hβ]
  rw [baFunctional_def, hL_map, hdist_eq]
  by_cases hPR : P ≪ R
  swap
  · have hPQj : ¬ P ≪ Qj := fun h ↦
      hPR (h.trans (baJointUpdate_absolutelyContinuous P_E Q_χ d β))
    simp [R, Qj, klDiv_of_not_ac hPR, klDiv_of_not_ac hPQj]
  have hPQj : P ≪ Qj := hPR.trans (prod_absolutelyContinuous_baJointUpdate P_E Q_χ hd_meas hd_nn hβ)
  have hQj_exp : Qj = R.withDensity (fun z ↦ ENNReal.ofReal (Real.exp (L z.1 - β * d z))) := by
    dsimp [Qj, R]; rw [baJointUpdate_def]
    refine withDensity_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp [L]
    rw [baUpdateDensity_apply, sub_eq_add_neg, Real.exp_add,
      Real.exp_log (baNormFactor_pos Q_χ hd_meas hd_nn hβ z.1), neg_mul]
  have hllr_QjR : llr Qj R =ᵐ[P] fun z ↦ L z.1 - β * d z := by
    refine hPR.ae_eq ?_; rw [hQj_exp]
    exact TauCeti.llr_withDensity_exp
      ((hL_meas.comp measurable_fst).sub (measurable_const.mul hd_meas)).aemeasurable
  have hllr_rel : llr P R =ᵐ[P] fun z ↦ llr P Qj z + (L z.1 - β * d z) := by
    filter_upwards [TauCeti.llr_add_llr hPQj hPR, hllr_QjR] with z h1 h2
    rw [← h1, Pi.add_apply, h2]
  have hiff : Integrable (llr P R) P ∧ Integrable (fun z ↦ β * d z) P ↔
      Integrable (llr P Qj) P ∧ Integrable (fun z ↦ L z.1) P := by
    refine ⟨fun ⟨hPR_int, hd_int⟩ ↦ ?_, fun ⟨hPQj_int, hL_int⟩ ↦ ?_⟩
    · have hPQj_int : Integrable (llr P Qj) P := by
        refine TauCeti.integrable_llr_of_ae_le hPQj (hPR_int.add hd_int) ?_
        filter_upwards [hllr_rel] with z hz; have hLz := hL_nn z.1; dsimp; linarith
      refine ⟨hPQj_int, ((hPR_int.add hd_int).sub hPQj_int).congr ?_⟩
      filter_upwards [hllr_rel] with z hz; dsimp; linarith
    · have hPR_int : Integrable (llr P R) P := by
        refine TauCeti.integrable_llr_of_ae_le hPR (hPQj_int.add hL_int) ?_
        filter_upwards [hllr_rel] with z hz
        have hdz : 0 ≤ β * d z := mul_nonneg hβ (hd_nn z); dsimp; linarith
      refine ⟨hPR_int, ((hPQj_int.add hL_int).sub hPR_int).congr ?_⟩
      filter_upwards [hllr_rel] with z hz; dsimp; linarith
  by_cases hfin : Integrable (llr P R) P ∧ Integrable (fun z ↦ β * d z) P
  swap
  · have hfinR : ¬ (Integrable (llr P Qj) P ∧ Integrable (fun z ↦ L z.1) P) := mt hiff.mpr hfin
    have h1 : klDiv P R + ∫⁻ z, ENNReal.ofReal (β * d z) ∂P = ⊤ := by
      rw [ENNReal.add_eq_top]
      refine (not_and_or.mp hfin).imp klDiv_of_not_integrable fun hni ↦ ?_
      by_contra hne
      exact hni ((lintegral_ofReal_ne_top_iff_integrable
        (measurable_const.mul hd_meas).aestronglyMeasurable
        (ae_of_all _ fun z ↦ mul_nonneg hβ (hd_nn z))).mp hne)
    have h2 : klDiv P Qj + ∫⁻ z, ENNReal.ofReal (L z.1) ∂P = ⊤ := by
      rw [ENNReal.add_eq_top]
      refine (not_and_or.mp hfinR).imp klDiv_of_not_integrable fun hni ↦ ?_
      by_contra hne
      exact hni ((lintegral_ofReal_ne_top_iff_integrable
        (hL_meas.comp measurable_fst).aestronglyMeasurable
        (ae_of_all _ fun z ↦ hL_nn z.1)).mp hne)
    change klDiv P R + ∫⁻ z, ENNReal.ofReal (β * d z) ∂P =
      klDiv P Qj + ∫⁻ z, ENNReal.ofReal (L z.1) ∂P
    rw [h1, h2]
  obtain ⟨hPR_int, hd_int⟩ := hfin
  obtain ⟨hPQj_int, hL_int⟩ := hiff.mp ⟨hPR_int, hd_int⟩
  have hPR_nn : 0 ≤ ∫ z, llr P R z ∂P := by
    simpa [probReal_univ] using integral_llr_add_sub_measure_univ_nonneg hPR hPR_int
  have hPQj_nn : 0 ≤ ∫ z, llr P Qj z ∂P := by
    simpa [probReal_univ] using integral_llr_add_sub_measure_univ_nonneg hPQj hPQj_int
  have hd_nn_P : ∀ᵐ z ∂P, 0 ≤ β * d z := ae_of_all _ fun z ↦ mul_nonneg hβ (hd_nn z)
  have hL_nn_P : ∀ᵐ z ∂P, 0 ≤ L z.1 := ae_of_all _ fun z ↦ hL_nn z.1
  change klDiv P R + ∫⁻ z, ENNReal.ofReal (β * d z) ∂P =
    klDiv P Qj + ∫⁻ z, ENNReal.ofReal (L z.1) ∂P
  rw [klDiv_of_ac_of_integrable hPR hPR_int, klDiv_of_ac_of_integrable hPQj hPQj_int,
    ← ofReal_integral_eq_lintegral_ofReal hd_int hd_nn_P,
    ← ofReal_integral_eq_lintegral_ofReal hL_int hL_nn_P]
  simp only [probReal_univ, add_sub_cancel_right]
  rw [← ENNReal.ofReal_add hPR_nn (integral_nonneg_of_ae hd_nn_P),
    ← ENNReal.ofReal_add hPQj_nn (integral_nonneg_of_ae hL_nn_P),
    ← integral_add hPR_int hd_int, ← integral_add hPQj_int hL_int]
  congr 1
  exact integral_congr_ae (hllr_rel.mono fun _ hz ↦ by dsimp; linarith)

/-- Second Blahut–Arimoto variational inequality in `ℝ≥0∞`. -/
theorem lemma_ba_ineqs_second (P_E : Measure Θ) [IsProbabilityMeasure P_E]
    (Q_χ : Measure Ξ) [IsProbabilityMeasure Q_χ] {d : Θ × Ξ → ℝ}
    (hd_meas : Measurable d) (hd_nn : ∀ z, 0 ≤ d z) {β : ℝ} (hβ : 0 ≤ β)
    {P : Measure (Θ × Ξ)} (hP : P ∈ rdJointSet P_E) :
    baFunctional P_E d β (baJointUpdate P_E Q_χ d β) Q_χ ≤ baFunctional P_E d β P Q_χ := by
  rw [baFunctional_eq_klDiv_add_baJointUpdate P_E Q_χ hd_meas hd_nn hβ hP]; exact le_add_self

/-- Second Blahut–Arimoto variational inequality in `ℝ` when `baFunctional P_E d β P Q_χ ≠ ⊤`. -/
theorem lemma_ba_ineqs_second_real (P_E : Measure Θ) [IsProbabilityMeasure P_E]
    (Q_χ : Measure Ξ) [IsProbabilityMeasure Q_χ] {d : Θ × Ξ → ℝ}
    (hd_meas : Measurable d) (hd_nn : ∀ z, 0 ≤ d z) {β : ℝ} (hβ : 0 ≤ β)
    {P : Measure (Θ × Ξ)} (hP : P ∈ rdJointSet P_E) (hfin : baFunctional P_E d β P Q_χ ≠ ⊤) :
    baFunctionalReal P_E d β (baJointUpdate P_E Q_χ d β) Q_χ ≤ baFunctionalReal P_E d β P Q_χ := by
  rw [baFunctionalReal_def, baFunctionalReal_def]
  exact ENNReal.toReal_mono hfin (lemma_ba_ineqs_second P_E Q_χ hd_meas hd_nn hβ hP)

/-- Both Blahut–Arimoto variational inequalities in `ℝ≥0∞`. -/
theorem lemma_ba_ineqs (P_E : Measure Θ) [IsProbabilityMeasure P_E]
    (Q_χ : Measure Ξ) [IsProbabilityMeasure Q_χ] {d : Θ × Ξ → ℝ}
    (hd_meas : Measurable d) (hd_nn : ∀ z, 0 ≤ d z) {β : ℝ} (hβ : 0 ≤ β)
    {P : Measure (Θ × Ξ)} (hP : P ∈ rdJointSet P_E) :
    baFunctional P_E d β P P.snd ≤ baFunctional P_E d β P Q_χ ∧
      baFunctional P_E d β (baJointUpdate P_E Q_χ d β) Q_χ ≤ baFunctional P_E d β P Q_χ :=
  ⟨lemma_ba_ineqs_first Q_χ hP, lemma_ba_ineqs_second P_E Q_χ hd_meas hd_nn hβ hP⟩

/-- Both Blahut–Arimoto variational inequalities in `ℝ` when `baFunctional P_E d β P Q_χ ≠ ⊤`. -/
theorem lemma_ba_ineqs_real (P_E : Measure Θ) [IsProbabilityMeasure P_E]
    (Q_χ : Measure Ξ) [IsProbabilityMeasure Q_χ] {d : Θ × Ξ → ℝ}
    (hd_meas : Measurable d) (hd_nn : ∀ z, 0 ≤ d z) {β : ℝ} (hβ : 0 ≤ β)
    {P : Measure (Θ × Ξ)} (hP : P ∈ rdJointSet P_E) (hfin : baFunctional P_E d β P Q_χ ≠ ⊤) :
    baFunctionalReal P_E d β P P.snd ≤ baFunctionalReal P_E d β P Q_χ ∧
      baFunctionalReal P_E d β (baJointUpdate P_E Q_χ d β) Q_χ ≤
        baFunctionalReal P_E d β P Q_χ :=
  ⟨lemma_ba_ineqs_first_real Q_χ hP hfin,
   lemma_ba_ineqs_second_real P_E Q_χ hd_meas hd_nn hβ hP hfin⟩

end LemmaBAInequalities

section BlahutArimotoAlternatingOpt

variable {Θ Ξ : Type*} [MeasurableSpace Θ] [MeasurableSpace Ξ]

/-- Every marginal iterate `baMeasureMargSeq P_E d β Q₁ k` is a probability measure. -/
theorem isProbabilityMeasure_baMeasureMargSeq (P_E : Measure Θ) [IsProbabilityMeasure P_E]
    {d : Θ × Ξ → ℝ} (hd_meas : Measurable d) (hd_nn : ∀ z, 0 ≤ d z)
    {β : ℝ} (hβ : 0 ≤ β) (Q₁ : Measure Ξ) [IsProbabilityMeasure Q₁] :
    ∀ k : ℕ, IsProbabilityMeasure (baMeasureMargSeq P_E d β Q₁ k)
  | 0 => by rw [baMeasureMargSeq_zero]; infer_instance
  | k + 1 => by
    have := isProbabilityMeasure_baMeasureMargSeq P_E hd_meas hd_nn hβ Q₁ k
    have := isProbabilityMeasure_baJointUpdate P_E (baMeasureMargSeq P_E d β Q₁ k) hd_meas hd_nn hβ
    rw [baMeasureMargSeq_succ]; infer_instance

/-- Every joint iterate `baMeasureJointSeq P_E d β Q₁ k` belongs to `rdJointSet P_E`. -/
theorem baMeasureJointSeq_mem_rdJointSet (P_E : Measure Θ) [IsProbabilityMeasure P_E]
    {d : Θ × Ξ → ℝ} (hd_meas : Measurable d) (hd_nn : ∀ z, 0 ≤ d z)
    {β : ℝ} (hβ : 0 ≤ β) (Q₁ : Measure Ξ) [IsProbabilityMeasure Q₁] (k : ℕ) :
    baMeasureJointSeq P_E d β Q₁ k ∈ rdJointSet P_E := by
  have := isProbabilityMeasure_baMeasureMargSeq P_E hd_meas hd_nn hβ Q₁ k
  rw [baMeasureJointSeq_def]
  exact baJointUpdate_mem_rdJointSet P_E (baMeasureMargSeq P_E d β Q₁ k) hd_meas hd_nn hβ

/-- Every joint iterate `baMeasureJointSeq P_E d β Q₁ k` is a probability measure. -/
theorem isProbabilityMeasure_baMeasureJointSeq (P_E : Measure Θ) [IsProbabilityMeasure P_E]
    {d : Θ × Ξ → ℝ} (hd_meas : Measurable d) (hd_nn : ∀ z, 0 ≤ d z)
    {β : ℝ} (hβ : 0 ≤ β) (Q₁ : Measure Ξ) [IsProbabilityMeasure Q₁] (k : ℕ) :
    IsProbabilityMeasure (baMeasureJointSeq P_E d β Q₁ k) :=
  (mem_rdJointSet_iff.mp (baMeasureJointSeq_mem_rdJointSet P_E hd_meas hd_nn hβ Q₁ k)).1

/-- Joint-update descent step of the measure-theoretic Blahut–Arimoto sequence. -/
theorem baFunctional_baMeasureJointSeq_succ_le (P_E : Measure Θ) [IsProbabilityMeasure P_E]
    {d : Θ × Ξ → ℝ} (hd_meas : Measurable d) (hd_nn : ∀ z, 0 ≤ d z)
    {β : ℝ} (hβ : 0 ≤ β) (Q₁ : Measure Ξ) [IsProbabilityMeasure Q₁] (k : ℕ) :
    baFunctional P_E d β (baMeasureJointSeq P_E d β Q₁ (k + 1))
        (baMeasureMargSeq P_E d β Q₁ (k + 1)) ≤
      baFunctional P_E d β (baMeasureJointSeq P_E d β Q₁ k)
        (baMeasureMargSeq P_E d β Q₁ (k + 1)) := by
  have := isProbabilityMeasure_baMeasureMargSeq P_E hd_meas hd_nn hβ Q₁ (k + 1)
  rw [baMeasureJointSeq_def P_E d β Q₁ (k + 1)]
  exact lemma_ba_ineqs_second P_E (baMeasureMargSeq P_E d β Q₁ (k + 1)) hd_meas hd_nn hβ
    (baMeasureJointSeq_mem_rdJointSet P_E hd_meas hd_nn hβ Q₁ k)

/-- Marginal-update descent step of the measure-theoretic Blahut–Arimoto sequence. -/
theorem baFunctional_baMeasureMargSeq_succ_le (P_E : Measure Θ) [IsProbabilityMeasure P_E]
    {d : Θ × Ξ → ℝ} (hd_meas : Measurable d) (hd_nn : ∀ z, 0 ≤ d z)
    {β : ℝ} (hβ : 0 ≤ β) (Q₁ : Measure Ξ) [IsProbabilityMeasure Q₁] (k : ℕ) :
    baFunctional P_E d β (baMeasureJointSeq P_E d β Q₁ k)
        (baMeasureMargSeq P_E d β Q₁ (k + 1)) ≤
      baFunctional P_E d β (baMeasureJointSeq P_E d β Q₁ k) (baMeasureMargSeq P_E d β Q₁ k) := by
  have := isProbabilityMeasure_baMeasureMargSeq P_E hd_meas hd_nn hβ Q₁ k
  rw [baMeasureMargSeq_succ_eq_snd]
  exact lemma_ba_ineqs_first (baMeasureMargSeq P_E d β Q₁ k)
    (baMeasureJointSeq_mem_rdJointSet P_E hd_meas hd_nn hβ Q₁ k)

/-- Combined single-step descent of `baFunctional` along the measure-theoretic Blahut–Arimoto
iterates. -/
theorem baFunctional_baMeasureSeq_succ_le (P_E : Measure Θ) [IsProbabilityMeasure P_E]
    {d : Θ × Ξ → ℝ} (hd_meas : Measurable d) (hd_nn : ∀ z, 0 ≤ d z)
    {β : ℝ} (hβ : 0 ≤ β) (Q₁ : Measure Ξ) [IsProbabilityMeasure Q₁] (k : ℕ) :
    baFunctional P_E d β (baMeasureJointSeq P_E d β Q₁ (k + 1))
        (baMeasureMargSeq P_E d β Q₁ (k + 1)) ≤
      baFunctional P_E d β (baMeasureJointSeq P_E d β Q₁ k) (baMeasureMargSeq P_E d β Q₁ k) :=
  (baFunctional_baMeasureJointSeq_succ_le P_E hd_meas hd_nn hβ Q₁ k).trans
    (baFunctional_baMeasureMargSeq_succ_le P_E hd_meas hd_nn hβ Q₁ k)

/-- Antitonicity of `baFunctional` along the measure-theoretic Blahut–Arimoto iterates. -/
theorem antitone_baFunctional_baMeasureSeq (P_E : Measure Θ) [IsProbabilityMeasure P_E]
    {d : Θ × Ξ → ℝ} (hd_meas : Measurable d) (hd_nn : ∀ z, 0 ≤ d z)
    {β : ℝ} (hβ : 0 ≤ β) (Q₁ : Measure Ξ) [IsProbabilityMeasure Q₁] :
    Antitone (fun k ↦
      baFunctional P_E d β (baMeasureJointSeq P_E d β Q₁ k) (baMeasureMargSeq P_E d β Q₁ k)) :=
  antitone_nat_of_succ_le fun k ↦ baFunctional_baMeasureSeq_succ_le P_E hd_meas hd_nn hβ Q₁ k

/-- Antitonicity of `baFunctionalReal` along the measure-theoretic Blahut–Arimoto iterates whenever
the initial objective value is finite. -/
theorem antitone_baFunctionalReal_baMeasureSeq_of_ne_top (P_E : Measure Θ)
    [IsProbabilityMeasure P_E] {d : Θ × Ξ → ℝ} (hd_meas : Measurable d)
    (hd_nn : ∀ z, 0 ≤ d z) {β : ℝ} (hβ : 0 ≤ β) (Q₁ : Measure Ξ) [IsProbabilityMeasure Q₁]
    (hfin : baFunctional P_E d β (baMeasureJointSeq P_E d β Q₁ 0) Q₁ ≠ ⊤) :
    Antitone (fun k ↦
      baFunctionalReal P_E d β (baMeasureJointSeq P_E d β Q₁ k)
        (baMeasureMargSeq P_E d β Q₁ k)) := by
  have hanti := antitone_baFunctional_baMeasureSeq P_E hd_meas hd_nn hβ Q₁
  intro i j hij
  have hi_le : baFunctional P_E d β (baMeasureJointSeq P_E d β Q₁ i)
      (baMeasureMargSeq P_E d β Q₁ i) ≤
      baFunctional P_E d β (baMeasureJointSeq P_E d β Q₁ 0) Q₁ := by
    simpa [baMeasureMargSeq_zero] using hanti (Nat.zero_le i)
  dsimp; rw [baFunctionalReal_def, baFunctionalReal_def]
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top hfin hi_le) (hanti hij)

/-- Single-step descent of `mutualInfo + ENNReal.ofReal β * expectedDistortionENNReal` along
`baMeasureJointSeq`. -/
theorem mutualInfo_add_expectedDistortion_baMeasureJointSeq_succ_le (P_E : Measure Θ)
    [IsProbabilityMeasure P_E] {d : Θ × Ξ → ℝ} (hd_meas : Measurable d)
    (hd_nn : ∀ z, 0 ≤ d z) {β : ℝ} (hβ : 0 ≤ β) (Q₁ : Measure Ξ)
    [IsProbabilityMeasure Q₁] (k : ℕ) :
    InformationTheory.mutualInfo (baMeasureJointSeq P_E d β Q₁ (k + 1)) +
        ENNReal.ofReal β * expectedDistortionENNReal (baMeasureJointSeq P_E d β Q₁ (k + 1)) d ≤
      InformationTheory.mutualInfo (baMeasureJointSeq P_E d β Q₁ k) +
        ENNReal.ofReal β * expectedDistortionENNReal (baMeasureJointSeq P_E d β Q₁ k) d := by
  have := isProbabilityMeasure_baMeasureMargSeq P_E hd_meas hd_nn hβ Q₁ (k + 1)
  have hmem_k := baMeasureJointSeq_mem_rdJointSet P_E hd_meas hd_nn hβ Q₁ k
  have hmem_k1 := baMeasureJointSeq_mem_rdJointSet P_E hd_meas hd_nn hβ Q₁ (k + 1)
  calc InformationTheory.mutualInfo (baMeasureJointSeq P_E d β Q₁ (k + 1)) +
        ENNReal.ofReal β * expectedDistortionENNReal (baMeasureJointSeq P_E d β Q₁ (k + 1)) d
      = baFunctional P_E d β (baMeasureJointSeq P_E d β Q₁ (k + 1))
          (baMeasureJointSeq P_E d β Q₁ (k + 1)).snd := (baFunctional_snd_eq hmem_k1).symm
    _ ≤ baFunctional P_E d β (baMeasureJointSeq P_E d β Q₁ (k + 1))
          (baMeasureMargSeq P_E d β Q₁ (k + 1)) :=
        lemma_ba_ineqs_first (baMeasureMargSeq P_E d β Q₁ (k + 1)) hmem_k1
    _ ≤ baFunctional P_E d β (baMeasureJointSeq P_E d β Q₁ k)
          (baMeasureMargSeq P_E d β Q₁ (k + 1)) :=
        baFunctional_baMeasureJointSeq_succ_le P_E hd_meas hd_nn hβ Q₁ k
    _ = InformationTheory.mutualInfo (baMeasureJointSeq P_E d β Q₁ k) +
          ENNReal.ofReal β * expectedDistortionENNReal (baMeasureJointSeq P_E d β Q₁ k) d := by
        rw [baMeasureMargSeq_succ_eq_snd, baFunctional_snd_eq hmem_k]

/-- Antitonicity of `mutualInfo + ENNReal.ofReal β * expectedDistortionENNReal` along
`baMeasureJointSeq`. -/
theorem antitone_mutualInfo_add_expectedDistortion_baMeasureJointSeq (P_E : Measure Θ)
    [IsProbabilityMeasure P_E] {d : Θ × Ξ → ℝ} (hd_meas : Measurable d)
    (hd_nn : ∀ z, 0 ≤ d z) {β : ℝ} (hβ : 0 ≤ β) (Q₁ : Measure Ξ) [IsProbabilityMeasure Q₁] :
    Antitone (fun k ↦
      InformationTheory.mutualInfo (baMeasureJointSeq P_E d β Q₁ k) +
        ENNReal.ofReal β * expectedDistortionENNReal (baMeasureJointSeq P_E d β Q₁ k) d) :=
  antitone_nat_of_succ_le fun k ↦
    mutualInfo_add_expectedDistortion_baMeasureJointSeq_succ_le P_E hd_meas hd_nn hβ Q₁ k

/-- Finite-alphabet correspondence between `baMeasureMargSeq` and `baMarginalStep` applied to
`blahutArimotoIter`. -/
theorem baMeasureMargSeq_toMeasure_eq
    [Fintype Θ] [MeasurableSingletonClass Θ] [Fintype Ξ] [MeasurableSingletonClass Ξ]
    (p : PMF Θ) (d : Θ → Ξ → ℝ) (β : ℝ) (W₀ : DiscreteChannel Θ Ξ) :
    ∀ k : ℕ,
      baMeasureMargSeq p.toMeasure (fun z ↦ d z.1 z.2) β (baMarginalStep p W₀).toMeasure k =
        (baMarginalStep p (blahutArimotoIter p d β W₀ k)).toMeasure
  | 0 => by rw [baMeasureMargSeq_zero, blahutArimotoIter_zero]
  | k + 1 => by
    rw [baMeasureMargSeq_succ, baMeasureMargSeq_toMeasure_eq p d β W₀ k,
      baJointUpdate_toMeasure_eq_channelJointPMF, Measure.snd,
      PMF.toMeasure_map _ _ measurable_snd, map_snd_channelJointPMF,
      ← baMarginalStep_eq_channelOutputPMF, blahutArimotoIter_succ]

/-- Finite-alphabet correspondence between `baMeasureJointSeq` and `channelJointPMF` along
`blahutArimotoIter`. -/
theorem baMeasureJointSeq_toMeasure_eq
    [Fintype Θ] [MeasurableSingletonClass Θ] [Fintype Ξ] [MeasurableSingletonClass Ξ]
    (p : PMF Θ) (d : Θ → Ξ → ℝ) (β : ℝ) (W₀ : DiscreteChannel Θ Ξ) (k : ℕ) :
    baMeasureJointSeq p.toMeasure (fun z ↦ d z.1 z.2) β (baMarginalStep p W₀).toMeasure k =
      (channelJointPMF p (blahutArimotoIter p d β W₀ (k + 1))).toMeasure := by
  rw [baMeasureJointSeq_def, baMeasureMargSeq_toMeasure_eq p d β W₀ k,
    baJointUpdate_toMeasure_eq_channelJointPMF, blahutArimotoIter_succ]

/-- Real-valued identification of `baFunctionalReal` on `(channelJointPMF p W).toMeasure` and
`(channelOutputPMF p W).toMeasure` with `InformationTheory.rdLagrangian`. -/
theorem baFunctionalReal_channelJointPMF_eq_rdLagrangian
    [Fintype Θ] [MeasurableSingletonClass Θ] [Fintype Ξ] [MeasurableSingletonClass Ξ]
    (p : PMF Θ) {d : Θ → Ξ → ℝ} (hd_nn : ∀ e x, 0 ≤ d e x)
    {β : ℝ} (hβ : 0 ≤ β) (W : DiscreteChannel Θ Ξ) :
    baFunctionalReal p.toMeasure (fun z ↦ d z.1 z.2) β (channelJointPMF p W).toMeasure
        (channelOutputPMF p W).toMeasure =
      rdLagrangian p d β W := by
  let ρ := (channelJointPMF p W).toMeasure
  have hfst : ρ.fst = p.toMeasure := by
    rw [Measure.fst, PMF.toMeasure_map _ _ measurable_fst, map_fst_channelJointPMF]
  have hsnd : ρ.snd = (channelOutputPMF p W).toMeasure := by
    rw [Measure.snd, PMF.toMeasure_map _ _ measurable_snd, map_snd_channelJointPMF]
  have hmem : ρ ∈ rdJointSet p.toMeasure := mem_rdJointSet_iff.mpr ⟨inferInstance, hfst⟩
  have hmi_eq : InformationTheory.mutualInfo ρ = ENNReal.ofReal (channelMutualInfoNat p W) := by
    rw [← toReal_mutualInfo_channelJointPMF_eq_channelMutualInfoNat p W,
      ENNReal.ofReal_toReal (mutualInfo_ne_top_of_fintype ρ)]
  have hdist_eq : expectedDistortionENNReal ρ (fun z ↦ d z.1 z.2) =
      ENNReal.ofReal (expectedDistortion p W d) := by
    rw [expectedDistortionENNReal_def, lintegral_fintype, expectedDistortion_eq_sum_channelJointPMF,
      ENNReal.ofReal_sum_of_nonneg fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg (hd_nn z.1 z.2)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ z (measurableSet_singleton z),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal ((channelJointPMF p W).apply_ne_top z), mul_comm]
  rw [baFunctionalReal_def, ← hsnd, baFunctional_snd_eq hmem, hmi_eq, hdist_eq,
    ← ENNReal.ofReal_mul hβ,
    ← ENNReal.ofReal_add (channelMutualInfoNat_nonneg p W)
      (mul_nonneg hβ (expectedDistortion_nonneg p W hd_nn)),
    ← rdLagrangian_def, ENNReal.toReal_ofReal (rdLagrangian_nonneg p hd_nn hβ W)]

/-- Exact finite-alphabet objective equality relating `baFunctionalReal` along the
measure-theoretic Blahut–Arimoto sequence to `rdLagrangian` along `blahutArimotoIter`. -/
theorem baFunctionalReal_baMeasureSeq_succ_eq_rdLagrangian
    [Fintype Θ] [MeasurableSingletonClass Θ] [Fintype Ξ] [MeasurableSingletonClass Ξ]
    (p : PMF Θ) {d : Θ → Ξ → ℝ} (hd_nn : ∀ e x, 0 ≤ d e x)
    {β : ℝ} (hβ : 0 ≤ β) (W₀ : DiscreteChannel Θ Ξ) (k : ℕ) :
    baFunctionalReal p.toMeasure (fun z ↦ d z.1 z.2) β
        (baMeasureJointSeq p.toMeasure (fun z ↦ d z.1 z.2) β (baMarginalStep p W₀).toMeasure k)
        (baMeasureMargSeq p.toMeasure (fun z ↦ d z.1 z.2) β
          (baMarginalStep p W₀).toMeasure (k + 1)) =
      rdLagrangian p d β (blahutArimotoIter p d β W₀ (k + 1)) := by
  rw [baMeasureJointSeq_toMeasure_eq, baMeasureMargSeq_toMeasure_eq,
    baMarginalStep_eq_channelOutputPMF]
  exact baFunctionalReal_channelJointPMF_eq_rdLagrangian p hd_nn hβ
    (blahutArimotoIter p d β W₀ (k + 1))

end BlahutArimotoAlternatingOpt

end Papers.arxiv_2110_13973
end
end
