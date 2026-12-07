module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Federici, Ryota Tomioka, Patrick
   Forré, "An Information-theoretic Approach to Distribution Shifts", arXiv:2106.03783 (v2),
   https://arxiv.org/abs/2106.03783. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03783.CMNISTSetup

/-!
# CMNIST, d-CMNIST, and y-CMNIST Marginals, Sampling, and Table 1 (`arXiv:2106.03783v2`)

Formalization of uniform digit/label marginals, Appendix C.4 Bayes sampling identities, and all
14 × 3 Table 1 (`tab:measures`) mutual-information and conditional mutual-information entries
for CMNIST, d-CMNIST, and y-CMNIST from Federici, Tomioka, and Forré, *"An
Information-theoretic Approach to Distribution Shifts"* (`arXiv:2106.03783v2`), under standard
Lean axioms.

## Main declarations

* `{cmnist,dcmnist,ycmnist}_{train,test}_map_{D,Y}`: uniform digit ($1/10$) and label ($1/2$)
  marginals on training and test splits across all three datasets.
* `{cmnist,dcmnist,ycmnist}_sampling_bayes`: Appendix C.4 Bayes conditional sampling identities.
* `cmnist_*`, `dcmnist_*`, `ycmnist_*`: all 14 × 3 Table 1 (`tab:measures`) vanishing and
  strict-positivity / finiteness mutual-information entries.
* `core_map_eq`, `dcmnist_train_singleton_core`, `ycmnist_train_singleton_core`,
  `measure_eq_iff_singleton`: public discrete-measure helpers.

## Source correspondence

* Appendix C.1–C.3 & Table 1 (`sections/neurips/appendix.tex:322-461`, `tab:measures`):
  marginal uniformity and all 14 × 3 mutual-information entries.
* Appendix C.4 (`sections/neurips/appendix.tex:463-484`): `*_sampling_bayes`.

## Formalization notes

None in this module (the Table 1 d-CMNIST numerical note for $I_{t=1}(E; C)$ is proved in
`CMNISTCriteriaAndErrata.lean` and documented under `## Formalization Notes` in `README.md`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2106_03783

/-! ### Uniform marginals and Bayes sampling formula -/

section MarginalsAndSampling

private lemma cond_T_singleton_core {μ : Measure CMNISTSample} {nw : CMNISTCore → ℕ}
    (hμ : ∀ ω, μ {ω} = ENNReal.ofReal ((fullCoreNum nw (cmnistReduce ω) : ℝ) / 12000))
    (t₀ : Bool) {p₀ : ℝ≥0∞} (k : ℕ) (hp : μ (cmnistT ⁻¹' {t₀}) = p₀)
    (hinv : p₀⁻¹ = ENNReal.ofReal ((k : ℝ) / 2)) (ω : CMNISTSample) :
    ProbabilityTheory.cond μ (cmnistT ⁻¹' {t₀}) {ω} =
      ENNReal.ofReal (((if (cmnistReduce ω).2.2.2.2 = t₀ then k * nw (cmnistReduce ω) else 0
        : ℕ) : ℝ) / 12000) := by
  rw [ProbabilityTheory.cond_apply (measurable_cmnistT (measurableSet_singleton _)), hp, hinv]
  by_cases ht : cmnistT ω = t₀
  · have hinter : cmnistT ⁻¹' {t₀} ∩ {ω} = {ω} := Set.inter_eq_right.mpr (by simp [ht])
    have hred : (cmnistReduce ω).2.2.2.2 = t₀ := by simpa [cmnistReduce_def] using ht
    rw [hinter, hμ ω, ← ENNReal.ofReal_mul (by positivity)]
    simp only [hred, ↓reduceIte, fullCoreNum_def]; congr 1; push_cast; ring
  · have hinter : cmnistT ⁻¹' {t₀} ∩ {ω} = ∅ := by
      ext ω'; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]; rintro h rfl; exact ht h
    have hred : (cmnistReduce ω).2.2.2.2 ≠ t₀ := by simpa [cmnistReduce_def] using ht
    rw [hinter, measure_empty, mul_zero]; simp [hred]

private lemma trainMeasure_singleton_core {μ : Measure CMNISTSample} {nw : CMNISTCore → ℕ}
    (hμ : ∀ ω, μ {ω} = ENNReal.ofReal ((fullCoreNum nw (cmnistReduce ω) : ℝ) / 12000))
    (htr : μ (cmnistT ⁻¹' {true}) = 2 / 3) (ω : CMNISTSample) :
    (trainMeasure cmnistT μ) {ω} =
      ENNReal.ofReal ((trainCoreNum nw (cmnistReduce ω) : ℝ) / 12000) := by
  simpa [trainMeasure_def, trainCoreNum_def] using cond_T_singleton_core hμ true 3 htr
    (by rw [ENNReal.inv_div (by norm_num) (by norm_num),
      ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num) ω

private lemma testMeasure_singleton_core {μ : Measure CMNISTSample} {nw : CMNISTCore → ℕ}
    (hμ : ∀ ω, μ {ω} = ENNReal.ofReal ((fullCoreNum nw (cmnistReduce ω) : ℝ) / 12000))
    (hte : μ (cmnistT ⁻¹' {false}) = 1 / 3) (ω : CMNISTSample) :
    (testMeasure cmnistT μ) {ω} =
      ENNReal.ofReal ((testCoreNum nw (cmnistReduce ω) : ℝ) / 12000) := by
  simpa [testMeasure_def, testCoreNum_def] using cond_T_singleton_core hμ false 6 hte
    (by rw [one_div, inv_inv, show ((6 : ℕ) : ℝ) / 2 = 3 by norm_num]; norm_num) ω

/-- Pushforward singleton probability of a core-factored observable via `coreNatProb`. -/
lemma core_map_eq {α : Type*} [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure CMNISTSample} {nw : CMNISTCore → ℕ}
    (hμ : ∀ ω, μ {ω} = ENNReal.ofReal ((nw (cmnistReduce ω) : ℝ) / 12000))
    (F₀ : CMNISTCore → α) (a : α) :
    μ.map (F₀ ∘ cmnistReduce) {a} =
      ENNReal.ofReal ((coreNatProb nw (fun κ ↦ decide (F₀ κ = a)) : ℝ) / 2400) := by
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton a),
    show (F₀ ∘ cmnistReduce) ⁻¹' {a} = {ω | (fun κ ↦ decide (F₀ κ = a)) (cmnistReduce ω) = true}
      by ext ω; simp, core_set_prob_eq hμ (fun κ ↦ decide (F₀ κ = a))]

private lemma core_map_nat_sum {α : Type*} [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure CMNISTSample} {nw : CMNISTCore → ℕ}
    (hμ : ∀ ω, μ {ω} = ENNReal.ofReal ((nw (cmnistReduce ω) : ℝ) / 12000))
    (f : CMNISTSample → α) (a : α) : μ.map f {a} = ENNReal.ofReal ((∑ ω : CMNISTSample,
      if f ω = a then nw (cmnistReduce ω) else 0 : ℕ) / 12000) := by
  have : DecidablePred (· ∈ f ⁻¹' {a}) := fun ω ↦ inferInstanceAs (Decidable (f ω = a))
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton a),
    measure_apply_eq_sum_ite]
  simp_rw [Set.mem_preimage, Set.mem_singleton_iff, hμ, ← ENNReal.ofReal_zero,
    ← apply_ite ENNReal.ofReal]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by split_ifs <;> positivity)]
  congr 1; rw [Nat.cast_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> simp

private lemma core_map_D_eq {δ : Type*} [MeasurableSpace δ] [MeasurableSingletonClass δ]
    {μ : Measure CMNISTSample} {nw : CMNISTCore → ℕ}
    (hμ : ∀ ω, μ {ω} = ENNReal.ofReal ((nw (cmnistReduce ω) : ℝ) / 12000))
    (d : Fin 10) (G₀ : CMNISTCore → δ) (g : δ) :
    μ.map (fun ω ↦ (cmnistD ω, G₀ (cmnistReduce ω))) {(d, g)} =
      (5 : ℝ≥0∞)⁻¹ * μ.map (fun ω ↦ ((cmnistReduce ω).2.1, G₀ (cmnistReduce ω)))
        {(decide (d.val < 5), g)} := by
  classical
  rw [core_map_nat_sum hμ, core_map_nat_sum hμ]
  let p : CMNISTCore → Bool := fun κ ↦ decide (κ.2.1 = decide (d.val < 5) ∧ G₀ κ = g)
  have hL : (∑ ω : CMNISTSample,
      if (cmnistD ω, G₀ (cmnistReduce ω)) = (d, g) then nw (cmnistReduce ω) else 0) =
      coreNatProb nw p := by
    rw [coreNatProb_eq_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_eq_single d]
    · have hzero : ∀ b : Bool, b ≠ decide (d.val < 5) →
          (∑ r : Bool × Fin 3 × Bool, if p (c, b, r) then nw (c, b, r) else 0) = 0 :=
        fun b hb ↦ Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ by
          simp only [p, decide_eq_true_eq] at h; exact absurd h.1 hb
      cases hld : decide (d.val < 5) <;>
        [rw [hzero true (by simp [hld]), zero_add]; rw [hzero false (by simp [hld]), add_zero]] <;>
        exact Finset.sum_congr rfl fun ⟨y, e, t⟩ _ ↦ by
          simp [p, cmnistReduce_def, hld, Prod.ext_iff]
    · intro d' _ hd'; exact Finset.sum_eq_zero fun r _ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Prod.fst h) hd'
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hR : (∑ ω : CMNISTSample,
      if ((cmnistReduce ω).2.1, G₀ (cmnistReduce ω)) = (decide (d.val < 5), g) then
        nw (cmnistReduce ω) else 0) = 5 * coreNatProb nw p := by
    simpa [p, Prod.ext_iff] using sum_cmnistSample_core_nat nw p
  rw [hL, hR, show (5 : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((5 : ℝ)⁻¹) by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat],
    ← ENNReal.ofReal_mul (by norm_num)]
  exact congrArg ENNReal.ofReal (by rw [Nat.cast_mul, Nat.cast_ofNat]; ring)

private lemma ofReal_1200_div2400 :
    ENNReal.ofReal (((1200 : ℕ) : ℝ) / 2400) = (2 : ℝ≥0∞)⁻¹ := by
  rw [show ((1200 : ℕ) : ℝ) / 2400 = (2 : ℝ)⁻¹ by norm_num,
    ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

private lemma core_map_D_uniform {μ : Measure CMNISTSample} {nw : CMNISTCore → ℕ}
    (hμ : ∀ ω, μ {ω} = ENNReal.ofReal ((nw (cmnistReduce ω) : ℝ) / 12000))
    (ht : coreNatProb nw (fun κ ↦ decide (κ.2.1 = true)) = 1200)
    (hf : coreNatProb nw (fun κ ↦ decide (κ.2.1 = false)) = 1200) (d : Fin 10) :
    μ.map cmnistD {d} = (10 : ℝ≥0∞)⁻¹ := by
  have hpair := core_map_D_eq hμ d (fun _ ↦ ()) ()
  have hL : μ.map cmnistD {d} = μ.map (fun ω ↦ (cmnistD ω, ())) {(d, ())} := by
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
    congr 1; ext ω; simp
  have hR : μ.map (fun ω ↦ ((cmnistReduce ω).2.1, ())) {(decide (d.val < 5), ())} =
      μ.map ((fun κ : CMNISTCore ↦ κ.2.1) ∘ cmnistReduce) {decide (d.val < 5)} := by
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
    congr 1; ext ω; simp
  rw [← hL, hR, core_map_eq hμ (fun κ ↦ κ.2.1)] at hpair
  have hlow : ENNReal.ofReal ((coreNatProb nw (fun κ ↦ decide (κ.2.1 = decide (d.val < 5))) : ℝ) /
      2400) = (2 : ℝ≥0∞)⁻¹ := by
    cases h : decide (d.val < 5) <;> [rw [hf]; rw [ht]] <;> exact ofReal_1200_div2400
  rw [hpair, hlow, ← ENNReal.mul_inv (by norm_num) (by norm_num)]; norm_num

private lemma core_map_Y_uniform {μ : Measure CMNISTSample} {nw : CMNISTCore → ℕ}
    (hμ : ∀ ω, μ {ω} = ENNReal.ofReal ((nw (cmnistReduce ω) : ℝ) / 12000))
    (ht : coreNatProb nw (fun κ ↦ decide (κ.2.2.1 = true)) = 1200)
    (hf : coreNatProb nw (fun κ ↦ decide (κ.2.2.1 = false)) = 1200) (y : Bool) :
    μ.map cmnistY {y} = (2 : ℝ≥0∞)⁻¹ := by
  change μ.map ((fun κ : CMNISTCore ↦ κ.2.2.1) ∘ cmnistReduce) {y} = _
  rw [core_map_eq hμ (fun κ ↦ κ.2.2.1)]
  cases y <;> [rw [hf]; rw [ht]] <;> exact ofReal_1200_div2400

private lemma cmnist_train_singleton_core (ω : CMNISTSample) :
    (trainMeasure cmnistT cmnistMeasure) {ω} =
      ENNReal.ofReal ((trainCoreNum cmnistCoreNum (cmnistReduce ω) : ℝ) / 12000) :=
  trainMeasure_singleton_core cmnistMeasure_singleton_core cmnistMeasure_train_prob ω

private lemma cmnist_test_singleton_core (ω : CMNISTSample) :
    (testMeasure cmnistT cmnistMeasure) {ω} =
      ENNReal.ofReal ((testCoreNum cmnistCoreNum (cmnistReduce ω) : ℝ) / 12000) :=
  testMeasure_singleton_core cmnistMeasure_singleton_core cmnistMeasure_test_prob ω

/-- Singleton probability under the d-CMNIST training measure in core form. -/
lemma dcmnist_train_singleton_core (ω : CMNISTSample) :
    (trainMeasure cmnistT dcmnistMeasure) {ω} =
      ENNReal.ofReal ((trainCoreNum dcmnistCoreNum (cmnistReduce ω) : ℝ) / 12000) :=
  trainMeasure_singleton_core dcmnistMeasure_singleton_core dcmnistMeasure_train_prob ω

private lemma dcmnist_test_singleton_core (ω : CMNISTSample) :
    (testMeasure cmnistT dcmnistMeasure) {ω} =
      ENNReal.ofReal ((testCoreNum dcmnistCoreNum (cmnistReduce ω) : ℝ) / 12000) :=
  testMeasure_singleton_core dcmnistMeasure_singleton_core dcmnistMeasure_test_prob ω

/-- Singleton probability under the y-CMNIST training measure in core form. -/
lemma ycmnist_train_singleton_core (ω : CMNISTSample) :
    (trainMeasure cmnistT ycmnistMeasure) {ω} =
      ENNReal.ofReal ((trainCoreNum ycmnistCoreNum (cmnistReduce ω) : ℝ) / 12000) :=
  trainMeasure_singleton_core ycmnistMeasure_singleton_core ycmnistMeasure_train_prob ω

private lemma ycmnist_test_singleton_core (ω : CMNISTSample) :
    (testMeasure cmnistT ycmnistMeasure) {ω} =
      ENNReal.ofReal ((testCoreNum ycmnistCoreNum (cmnistReduce ω) : ℝ) / 12000) :=
  testMeasure_singleton_core ycmnistMeasure_singleton_core ycmnistMeasure_test_prob ω

/-- Uniform digit marginal on CMNIST training split. -/
theorem cmnist_train_map_D (d : Fin 10) :
    (trainMeasure cmnistT cmnistMeasure).map cmnistD {d} = (10 : ℝ≥0∞)⁻¹ :=
  core_map_D_uniform cmnist_train_singleton_core (by decide) (by decide) d

/-- Uniform digit marginal on CMNIST test split. -/
theorem cmnist_test_map_D (d : Fin 10) :
    (testMeasure cmnistT cmnistMeasure).map cmnistD {d} = (10 : ℝ≥0∞)⁻¹ :=
  core_map_D_uniform cmnist_test_singleton_core (by decide) (by decide) d

/-- Uniform label marginal on CMNIST training split. -/
theorem cmnist_train_map_Y (y : Bool) :
    (trainMeasure cmnistT cmnistMeasure).map cmnistY {y} = (2 : ℝ≥0∞)⁻¹ :=
  core_map_Y_uniform cmnist_train_singleton_core (by decide) (by decide) y

/-- Uniform label marginal on CMNIST test split. -/
theorem cmnist_test_map_Y (y : Bool) :
    (testMeasure cmnistT cmnistMeasure).map cmnistY {y} = (2 : ℝ≥0∞)⁻¹ :=
  core_map_Y_uniform cmnist_test_singleton_core (by decide) (by decide) y

/-- Uniform digit marginal on d-CMNIST training split. -/
theorem dcmnist_train_map_D (d : Fin 10) :
    (trainMeasure cmnistT dcmnistMeasure).map cmnistD {d} = (10 : ℝ≥0∞)⁻¹ :=
  core_map_D_uniform dcmnist_train_singleton_core (by decide) (by decide) d

/-- Uniform digit marginal on d-CMNIST test split. -/
theorem dcmnist_test_map_D (d : Fin 10) :
    (testMeasure cmnistT dcmnistMeasure).map cmnistD {d} = (10 : ℝ≥0∞)⁻¹ :=
  core_map_D_uniform dcmnist_test_singleton_core (by decide) (by decide) d

/-- Uniform label marginal on d-CMNIST training split. -/
theorem dcmnist_train_map_Y (y : Bool) :
    (trainMeasure cmnistT dcmnistMeasure).map cmnistY {y} = (2 : ℝ≥0∞)⁻¹ :=
  core_map_Y_uniform dcmnist_train_singleton_core (by decide) (by decide) y

/-- Uniform label marginal on d-CMNIST test split. -/
theorem dcmnist_test_map_Y (y : Bool) :
    (testMeasure cmnistT dcmnistMeasure).map cmnistY {y} = (2 : ℝ≥0∞)⁻¹ :=
  core_map_Y_uniform dcmnist_test_singleton_core (by decide) (by decide) y

/-- Uniform digit marginal on y-CMNIST training split. -/
theorem ycmnist_train_map_D (d : Fin 10) :
    (trainMeasure cmnistT ycmnistMeasure).map cmnistD {d} = (10 : ℝ≥0∞)⁻¹ :=
  core_map_D_uniform ycmnist_train_singleton_core (by decide) (by decide) d

/-- Uniform digit marginal on y-CMNIST test split. -/
theorem ycmnist_test_map_D (d : Fin 10) :
    (testMeasure cmnistT ycmnistMeasure).map cmnistD {d} = (10 : ℝ≥0∞)⁻¹ :=
  core_map_D_uniform ycmnist_test_singleton_core (by decide) (by decide) d

/-- Uniform label marginal on y-CMNIST training split. -/
theorem ycmnist_train_map_Y (y : Bool) :
    (trainMeasure cmnistT ycmnistMeasure).map cmnistY {y} = (2 : ℝ≥0∞)⁻¹ :=
  core_map_Y_uniform ycmnist_train_singleton_core (by decide) (by decide) y

/-- Uniform label marginal on y-CMNIST test split. -/
theorem ycmnist_test_map_Y (y : Bool) :
    (testMeasure cmnistT ycmnistMeasure).map cmnistY {y} = (2 : ℝ≥0∞)⁻¹ :=
  core_map_Y_uniform ycmnist_test_singleton_core (by decide) (by decide) y

private lemma sampling_bayes_of_uniform_D {P : Measure CMNISTSample} [IsFiniteMeasure P]
    (hD : ∀ d : Fin 10, P.map cmnistD {d} = (10 : ℝ≥0∞)⁻¹)
    (c : Bool) (e : Fin 3) (y : Bool) (d : Fin 10) :
    condDistrib (fun ω ↦ (cmnistC ω, cmnistE ω, cmnistY ω)) cmnistD P d {(c, e, y)} =
      10 * P.map (fun ω ↦ (cmnistC ω, cmnistE ω, cmnistY ω, cmnistD ω)) {(c, e, y, d)} := by
  have hne : P.map cmnistD {d} ≠ 0 := by rw [hD d]; norm_num
  rw [condDistrib_apply_of_ne_zero measurable_cmnistD (by fun_prop) d hne {(c, e, y)},
    hD d, inv_inv]
  congr 1
  rw [Measure.map_apply (by fun_prop)
      ((measurableSet_singleton d).prod (measurableSet_singleton _)),
    Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  congr 1; ext ω; simp [Prod.ext_iff, and_comm, and_left_comm]

/-- Bayes sampling identity for CMNIST training data. -/
theorem cmnist_sampling_bayes (c : Bool) (e : Fin 3) (y : Bool) (d : Fin 10) :
    condDistrib (fun ω ↦ (cmnistC ω, cmnistE ω, cmnistY ω)) cmnistD
        (trainMeasure cmnistT cmnistMeasure) d {(c, e, y)} =
      10 * (trainMeasure cmnistT cmnistMeasure).map
        (fun ω ↦ (cmnistC ω, cmnistE ω, cmnistY ω, cmnistD ω)) {(c, e, y, d)} :=
  sampling_bayes_of_uniform_D cmnist_train_map_D c e y d

/-- Bayes sampling identity for d-CMNIST training data. -/
theorem dcmnist_sampling_bayes (c : Bool) (e : Fin 3) (y : Bool) (d : Fin 10) :
    condDistrib (fun ω ↦ (cmnistC ω, cmnistE ω, cmnistY ω)) cmnistD
        (trainMeasure cmnistT dcmnistMeasure) d {(c, e, y)} =
      10 * (trainMeasure cmnistT dcmnistMeasure).map
        (fun ω ↦ (cmnistC ω, cmnistE ω, cmnistY ω, cmnistD ω)) {(c, e, y, d)} :=
  sampling_bayes_of_uniform_D dcmnist_train_map_D c e y d

/-- Bayes sampling identity for y-CMNIST training data. -/
theorem ycmnist_sampling_bayes (c : Bool) (e : Fin 3) (y : Bool) (d : Fin 10) :
    condDistrib (fun ω ↦ (cmnistC ω, cmnistE ω, cmnistY ω)) cmnistD
        (trainMeasure cmnistT ycmnistMeasure) d {(c, e, y)} =
      10 * (trainMeasure cmnistT ycmnistMeasure).map
        (fun ω ↦ (cmnistC ω, cmnistE ω, cmnistY ω, cmnistD ω)) {(c, e, y, d)} :=
  sampling_bayes_of_uniform_D ycmnist_train_map_D c e y d

end MarginalsAndSampling

/-! ### Table 1 (`tab:measures`) mutual-information entries -/

section Table1

/-- Two measures on a finite discrete space agree iff they agree on all singletons. -/
lemma measure_eq_iff_singleton {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α) : μ = ν ↔ ∀ a : α, μ {a} = ν {a} := by
  refine ⟨fun h a ↦ h ▸ rfl, fun h ↦ ?_⟩
  ext s _; rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton,
    ← sum_measure_singleton]
  exact Finset.sum_congr rfl fun a _ ↦ h a

private lemma compProd_condDistrib_singleton {Ω γ δ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] [MeasurableSingletonClass γ] [Finite γ] [MeasurableSpace δ]
    [StandardBorelSpace δ] [Nonempty δ] [MeasurableSingletonClass δ] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Y : Ω → γ} {X : Ω → δ} (hY : AEMeasurable Y μ)
    (hX : AEMeasurable X μ) (y : γ) (x : δ) :
    μ.map (fun ω ↦ (Y ω, X ω)) {(y, x)} = μ.map Y {y} * condDistrib X Y μ y {x} := by
  have : Fintype γ := Fintype.ofFinite γ
  have hval := congrArg (fun m : Measure (γ × δ) ↦ m {(y, x)})
    (compProd_map_condDistrib (μ := μ) hY hX).symm
  rw [Measure.compProd_apply (measurableSet_singleton _), lintegral_fintype] at hval
  have hsum : (∑ b : γ, condDistrib X Y μ b (Prod.mk b ⁻¹' {(y, x)}) * (μ.map Y) {b}) =
      condDistrib X Y μ y {x} * (μ.map Y) {y} :=
    (Finset.sum_eq_single y (fun b _ hby ↦ by
      rw [show Prod.mk b ⁻¹' {(y, x)} = ∅ by ext x'; simp [hby]]; simp)
      (fun hy ↦ absurd (Finset.mem_univ y) hy)).trans
      (by rw [show Prod.mk y ⁻¹' {(y, x)} = {x} by ext x'; simp])
  rw [hval, hsum, mul_comm]

private lemma discrete_mutualInfoRV_eq_zero_iff {Ω α β : Type*} [MeasurableSpace Ω]
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α] [Finite β] [MeasurableSpace β]
    [MeasurableSingletonClass β] {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → α} {V : Ω → β}
    (hU : Measurable U) (hV : Measurable V) : mutualInfoRV U V μ = 0 ↔
      ∀ a b, μ.map (fun ω ↦ (U ω, V ω)) {(a, b)} = μ.map U {a} * μ.map V {b} := by
  rw [mutualInfoRV_def, mutualInfo_eq_zero_iff, Measure.fst_map_prodMk hU hV,
    Measure.snd_map_prodMk hU hV, measure_eq_iff_singleton, Prod.forall]
  exact forall₂_congr fun a b ↦ by rw [← Set.singleton_prod_singleton, Measure.prod_prod]

private lemma discrete_condMutualInfoRV_eq_zero_iff {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Finite α] [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSingletonClass α] [Finite β] [MeasurableSpace β] [StandardBorelSpace β]
    [Nonempty β] [MeasurableSingletonClass β] [Finite γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → α} {V : Ω → β}
    {W : Ω → γ} (hU : Measurable U) (hV : Measurable V) (hW : Measurable W) :
    condMutualInfoRV U V W μ = 0 ↔
      ∀ w u v, μ.map W {w} * μ.map (fun ω ↦ (W ω, (U ω, V ω))) {(w, (u, v))} =
        μ.map (fun ω ↦ (W ω, U ω)) {(w, u)} * μ.map (fun ω ↦ (W ω, V ω)) {(w, v)} := by
  have : Fintype γ := Fintype.ofFinite γ
  rw [condMutualInfoRV_eq_zero_iff_map_eq hU.aemeasurable hV.aemeasurable hW.aemeasurable,
    measure_eq_iff_singleton]
  simp only [Prod.forall]
  refine forall₃_congr fun w u v ↦ ?_
  have hval : ((μ.map W) ⊗ₘ (condDistrib U W μ ×ₖ condDistrib V W μ)) {(w, (u, v))} =
      μ.map W {w} * (condDistrib U W μ w {u} * condDistrib V W μ w {v}) := by
    rw [Measure.compProd_apply (measurableSet_singleton _), lintegral_fintype]
    exact (Finset.sum_eq_single w (fun b _ hbw ↦ by
      rw [show Prod.mk b ⁻¹' {(w, (u, v))} = ∅ by ext x; simp [hbw]]; simp)
      (fun hw ↦ absurd (Finset.mem_univ w) hw)).trans (by
      rw [show Prod.mk w ⁻¹' {(w, (u, v))} = {(u, v)} by ext x; simp, Kernel.prod_apply,
        ← Set.singleton_prod_singleton, Measure.prod_prod, mul_comm])
  have hWU := compProd_condDistrib_singleton (μ := μ) hW.aemeasurable hU.aemeasurable w u
  have hWV := compProd_condDistrib_singleton (μ := μ) hW.aemeasurable hV.aemeasurable w v
  rw [hval]
  by_cases hw0 : μ.map W {w} = 0
  · have hWUV0 : μ.map (fun ω ↦ (W ω, (U ω, V ω))) {(w, (u, v))} = 0 := by
      refine le_antisymm ?_ bot_le
      rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _), ← hw0,
        Measure.map_apply hW (measurableSet_singleton _)]
      exact measure_mono fun ω hω ↦ by simp_all
    simp only [hw0, hWUV0, hWU, hWV, zero_mul, mul_zero]
  · refine (ENNReal.mul_left_inj hw0 (measure_ne_top _ _)).symm.trans (iff_of_eq ?_)
    rw [hWU, hWV]; ring_nf

private lemma map_singleton_congr {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] (μ : Measure CMNISTSample)
    (f : CMNISTSample → α) (g : CMNISTSample → β) (a : α) (b : β)
    (h : ∀ ω, f ω = a ↔ g ω = b) : μ.map f {a} = μ.map g {b} := by
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton a),
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton b)]
  congr 1; ext ω; exact h ω

private lemma ofReal_div2400_mul_eq_iff (a b c d : ℕ) :
    ENNReal.ofReal ((a : ℝ) / 2400) * ENNReal.ofReal ((b : ℝ) / 2400) =
      ENNReal.ofReal ((c : ℝ) / 2400) * ENNReal.ofReal ((d : ℝ) / 2400) ↔ a * b = c * d := by
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity),
    div_mul_div_comm, div_mul_div_comm, div_left_inj₀ (by norm_num)]
  exact_mod_cast Iff.rfl

private lemma ofReal_div2400_eq_mul_iff (a b c : ℕ) :
    ENNReal.ofReal ((a : ℝ) / 2400) =
      ENNReal.ofReal ((b : ℝ) / 2400) * ENNReal.ofReal ((c : ℝ) / 2400) ↔ 2400 * a = b * c := by
  have h1 : ENNReal.ofReal (((2400 : ℕ) : ℝ) / 2400) = 1 := by norm_num
  simpa [h1] using ofReal_div2400_mul_eq_iff 2400 a b c

private lemma forall_fin10_lt5_iff (P : Bool → Prop) :
    (∀ d : Fin 10, P (decide (d.val < 5))) ↔ ∀ low : Bool, P low :=
  ⟨fun h low ↦ by cases low with | false => exact h 5 | true => exact h 0, fun h d ↦ h _⟩

private lemma forall_equiv_prod {α β γ : Type*} (e : α ≃ β × γ) (P : α → Prop) :
    (∀ a, P a) ↔ ∀ b c, P (e.symm (b, c)) :=
  ⟨fun h b c ↦ h _, fun h a ↦ by simpa using h (e a).1 (e a).2⟩

private lemma core_map_D_core {α δ : Type*} [DecidableEq δ] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace δ] [MeasurableSingletonClass δ]
    {μ : Measure CMNISTSample} {nw : CMNISTCore → ℕ}
    (hμ : ∀ ω, μ {ω} = ENNReal.ofReal ((nw (cmnistReduce ω) : ℝ) / 12000))
    (f : CMNISTSample → α) (G₀ : CMNISTCore → δ) (a : α) (d : Fin 10) (g : δ)
    (hf : ∀ ω, f ω = a ↔ cmnistD ω = d ∧ G₀ (cmnistReduce ω) = g) :
    μ.map f {a} = (5 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((coreNatProb nw
      (fun κ ↦ decide (κ.2.1 = decide (d.val < 5) ∧ G₀ κ = g)) : ℝ) / 2400) := by
  rw [map_singleton_congr μ f (fun ω ↦ (cmnistD ω, G₀ (cmnistReduce ω))) a (d, g)
      (fun ω ↦ (hf ω).trans (by simp [Prod.ext_iff])),
    core_map_D_eq hμ d G₀ g]
  change (5 : ℝ≥0∞)⁻¹ * μ.map ((fun κ : CMNISTCore ↦ (κ.2.1, G₀ κ)) ∘ cmnistReduce)
      {(decide (d.val < 5), g)} = _
  rw [core_map_eq hμ (fun κ ↦ (κ.2.1, G₀ κ)) (decide (d.val < 5), g)]
  simp only [Prod.ext_iff]

private lemma core_map_D_left_core {α δ η : Type*} [DecidableEq δ]
    [DecidableEq η] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace δ] [MeasurableSingletonClass δ]
    [MeasurableSpace η] [MeasurableSingletonClass η]
    {μ : Measure CMNISTSample} {nw : CMNISTCore → ℕ}
    (hμ : ∀ ω, μ {ω} = ENNReal.ofReal ((nw (cmnistReduce ω) : ℝ) / 12000))
    {W : CMNISTSample → α} {H₀ : CMNISTCore → δ} {eW : α ≃ δ × Fin 10}
    (hW : ∀ ω, eW (W ω) = (H₀ (cmnistReduce ω), cmnistD ω))
    (K : CMNISTCore → η) (w₀ : δ) (d : Fin 10) (z : η) :
    μ.map (fun ω ↦ (W ω, K (cmnistReduce ω))) {(eW.symm (w₀, d), z)} =
      (5 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((coreNatProb nw (fun κ ↦
        decide (κ.2.1 = decide (d.val < 5) ∧ (H₀ κ, K κ) = (w₀, z))) : ℝ) / 2400) :=
  core_map_D_core hμ _ (fun κ ↦ (H₀ κ, K κ)) _ d (w₀, z) (fun ω ↦ by
    simp only [Prod.ext_iff, eW.eq_symm_apply, hW]; tauto)

private lemma core_map_prod_D_core {α β β₀ : Type*} [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    [DecidableEq β₀] [MeasurableSpace β₀] [MeasurableSingletonClass β₀]
    {μ : Measure CMNISTSample} {nw : CMNISTCore → ℕ}
    (hμ : ∀ ω, μ {ω} = ENNReal.ofReal ((nw (cmnistReduce ω) : ℝ) / 12000))
    {U : CMNISTSample → α} (F₀ : CMNISTCore → α) (hU : U = F₀ ∘ cmnistReduce)
    {V : CMNISTSample → β} (G₀ : CMNISTCore → β₀) (eV : β ≃ β₀ × Fin 10)
    (hV : ∀ ω, eV (V ω) = (G₀ (cmnistReduce ω), cmnistD ω)) (a : α) (b₀ : β₀) (d : Fin 10) :
    μ.map (fun ω ↦ (U ω, V ω)) {(a, eV.symm (b₀, d))} =
      (5 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((coreNatProb nw
        (fun κ ↦ decide (κ.2.1 = decide (d.val < 5) ∧ (F₀ κ, G₀ κ) = (a, b₀))) : ℝ) / 2400) := by
  subst hU
  exact core_map_D_core hμ (fun ω ↦ ((F₀ ∘ cmnistReduce) ω, V ω)) (fun κ ↦ (F₀ κ, G₀ κ))
    (a, eV.symm (b₀, d)) d (a, b₀)
    (fun ω ↦ by simp only [Prod.ext_iff, Function.comp_apply, eV.eq_symm_apply, hV]; tauto)

section CoreMI

variable {α β β₀ : Type*}
  [Finite α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
  [DecidableEq β₀] [MeasurableSpace β₀] [MeasurableSingletonClass β₀]

private lemma core_mi_eq_zero_iff [DecidableEq β] {μ : Measure CMNISTSample}
    [IsProbabilityMeasure μ] {nw : CMNISTCore → ℕ}
    (hμ : ∀ ω, μ {ω} = ENNReal.ofReal ((nw (cmnistReduce ω) : ℝ) / 12000))
    {U : CMNISTSample → α} (F₀ : CMNISTCore → α) (hU : U = F₀ ∘ cmnistReduce)
    {V : CMNISTSample → β} (G₀ : CMNISTCore → β) (hV : V = G₀ ∘ cmnistReduce) :
    mutualInfoRV U V μ = 0 ↔ ∀ (a : α) (b : β),
      2400 * coreNatProb nw (fun κ ↦ decide (F₀ κ = a ∧ G₀ κ = b)) =
        coreNatProb nw (fun κ ↦ decide (F₀ κ = a)) *
          coreNatProb nw (fun κ ↦ decide (G₀ κ = b)) := by
  rw [discrete_mutualInfoRV_eq_zero_iff Measurable.of_discrete Measurable.of_discrete, hU, hV]
  refine forall₂_congr fun a b ↦ ?_
  rw [show (fun ω ↦ ((F₀ ∘ cmnistReduce) ω, (G₀ ∘ cmnistReduce) ω)) =
      (fun κ ↦ (F₀ κ, G₀ κ)) ∘ cmnistReduce from rfl,
    core_map_eq hμ (fun κ ↦ (F₀ κ, G₀ κ)) (a, b), core_map_eq hμ F₀ a, core_map_eq hμ G₀ b]
  simp only [Prod.ext_iff, ofReal_div2400_eq_mul_iff]

private lemma core_mi_splitD_eq_zero_iff {μ : Measure CMNISTSample} [IsProbabilityMeasure μ]
    {nw : CMNISTCore → ℕ} (hμ : ∀ ω, μ {ω} = ENNReal.ofReal ((nw (cmnistReduce ω) : ℝ) / 12000))
    {U : CMNISTSample → α} (F₀ : CMNISTCore → α) (hU : U = F₀ ∘ cmnistReduce)
    {V : CMNISTSample → β} (G₀ : CMNISTCore → β₀) (eV : β ≃ β₀ × Fin 10)
    (hV : ∀ ω, eV (V ω) = (G₀ (cmnistReduce ω), cmnistD ω)) :
    mutualInfoRV U V μ = 0 ↔ ∀ (a : α) (b₀ : β₀) (low : Bool),
      2400 * coreNatProb nw (fun κ ↦ decide (F₀ κ = a ∧ G₀ κ = b₀ ∧ κ.2.1 = low)) =
        coreNatProb nw (fun κ ↦ decide (F₀ κ = a)) *
          coreNatProb nw (fun κ ↦ decide (G₀ κ = b₀ ∧ κ.2.1 = low)) := by
  rw [discrete_mutualInfoRV_eq_zero_iff Measurable.of_discrete Measurable.of_discrete, hU]
  refine forall_congr' fun a ↦ ?_
  rw [forall_equiv_prod eV]
  refine forall_congr' fun b₀ ↦ (forall_congr' fun d ↦ ?_).trans (forall_fin10_lt5_iff fun low ↦
    2400 * coreNatProb nw (fun κ ↦ decide (F₀ κ = a ∧ G₀ κ = b₀ ∧ κ.2.1 = low)) =
      coreNatProb nw (fun κ ↦ decide (F₀ κ = a)) *
        coreNatProb nw (fun κ ↦ decide (G₀ κ = b₀ ∧ κ.2.1 = low)))
  rw [core_map_prod_D_core hμ F₀ rfl G₀ eV hV a b₀ d, core_map_eq hμ F₀ a,
    core_map_D_core hμ V G₀ (eV.symm (b₀, d)) d b₀
      (fun ω ↦ by rw [eV.eq_symm_apply, hV, Prod.ext_iff, and_comm]),
    mul_left_comm, ENNReal.mul_right_inj (by norm_num) (by norm_num), ofReal_div2400_eq_mul_iff]
  simp only [Prod.ext_iff, and_comm, and_assoc]

private lemma core_mi_D_eq_zero_iff {μ : Measure CMNISTSample} [IsProbabilityMeasure μ]
    {nw : CMNISTCore → ℕ} (hμ : ∀ ω, μ {ω} = ENNReal.ofReal ((nw (cmnistReduce ω) : ℝ) / 12000))
    {U : CMNISTSample → α} (F₀ : CMNISTCore → α) (hU : U = F₀ ∘ cmnistReduce) :
    mutualInfoRV U cmnistD μ = 0 ↔ ∀ (a : α) (low : Bool),
      2400 * coreNatProb nw (fun κ ↦ decide (F₀ κ = a ∧ κ.2.1 = low)) =
        coreNatProb nw (fun κ ↦ decide (F₀ κ = a)) *
          coreNatProb nw (fun κ ↦ decide (κ.2.1 = low)) := by
  let eD : Fin 10 ≃ Unit × Fin 10 :=
    ⟨fun d ↦ ((), d), Prod.snd, fun _ ↦ rfl, fun ⟨(), _⟩ ↦ rfl⟩
  simpa using core_mi_splitD_eq_zero_iff hμ F₀ hU (fun _ ↦ ()) eD (fun _ ↦ rfl)

end CoreMI

section CoreCMI

variable {α β γ : Type*}
  [Finite α] [DecidableEq α] [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSingletonClass α]
  [Finite β] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β] [MeasurableSingletonClass β]
  [Finite γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]

private lemma core_cmi_eq_zero_iff [DecidableEq β] [DecidableEq γ] {μ : Measure CMNISTSample}
    [IsProbabilityMeasure μ] {nw : CMNISTCore → ℕ}
    (hμ : ∀ ω, μ {ω} = ENNReal.ofReal ((nw (cmnistReduce ω) : ℝ) / 12000))
    {U : CMNISTSample → α} (F₀ : CMNISTCore → α) (hU : U = F₀ ∘ cmnistReduce)
    {V : CMNISTSample → β} (G₀ : CMNISTCore → β) (hV : V = G₀ ∘ cmnistReduce)
    {W : CMNISTSample → γ} (H₀ : CMNISTCore → γ) (hW : W = H₀ ∘ cmnistReduce) :
    condMutualInfoRV U V W μ = 0 ↔ ∀ (w : γ) (u : α) (v : β),
      coreNatProb nw (fun κ ↦ decide (H₀ κ = w)) *
          coreNatProb nw (fun κ ↦ decide (H₀ κ = w ∧ F₀ κ = u ∧ G₀ κ = v)) =
        coreNatProb nw (fun κ ↦ decide (H₀ κ = w ∧ F₀ κ = u)) *
          coreNatProb nw (fun κ ↦ decide (H₀ κ = w ∧ G₀ κ = v)) := by
  rw [discrete_condMutualInfoRV_eq_zero_iff Measurable.of_discrete Measurable.of_discrete
      Measurable.of_discrete, hU, hV, hW]
  refine forall₃_congr fun w u v ↦ ?_
  have h0 : μ.map (H₀ ∘ cmnistReduce) {w} *
      μ.map (fun ω ↦ ((H₀ ∘ cmnistReduce) ω, (F₀ ∘ cmnistReduce) ω, (G₀ ∘ cmnistReduce) ω))
        {(w, u, v)} =
      μ.map (H₀ ∘ cmnistReduce) {w} *
        μ.map ((fun κ ↦ (H₀ κ, (F₀ κ, G₀ κ))) ∘ cmnistReduce) {(w, (u, v))} := rfl
  have h1 : μ.map (fun ω ↦ ((H₀ ∘ cmnistReduce) ω, (F₀ ∘ cmnistReduce) ω)) {(w, u)} *
      μ.map (fun ω ↦ ((H₀ ∘ cmnistReduce) ω, (G₀ ∘ cmnistReduce) ω)) {(w, v)} =
      μ.map ((fun κ ↦ (H₀ κ, F₀ κ)) ∘ cmnistReduce) {(w, u)} *
        μ.map ((fun κ ↦ (H₀ κ, G₀ κ)) ∘ cmnistReduce) {(w, v)} := rfl
  rw [h0, h1, core_map_eq hμ H₀ w,
    core_map_eq hμ (fun κ ↦ (H₀ κ, (F₀ κ, G₀ κ))) (w, (u, v)),
    core_map_eq hμ (fun κ ↦ (H₀ κ, F₀ κ)) (w, u),
    core_map_eq hμ (fun κ ↦ (H₀ κ, G₀ κ)) (w, v)]
  simp only [Prod.ext_iff, ofReal_div2400_mul_eq_iff]

private lemma core_cmi_splitD_right_eq_zero_iff {β₀ : Type*} [DecidableEq β₀] [MeasurableSpace β₀]
    [MeasurableSingletonClass β₀] [DecidableEq γ] {μ : Measure CMNISTSample}
    [IsProbabilityMeasure μ] {nw : CMNISTCore → ℕ}
    (hμ : ∀ ω, μ {ω} = ENNReal.ofReal ((nw (cmnistReduce ω) : ℝ) / 12000))
    {U : CMNISTSample → α} (F₀ : CMNISTCore → α) (hU : U = F₀ ∘ cmnistReduce)
    {V : CMNISTSample → β} (G₀ : CMNISTCore → β₀) (eV : β ≃ β₀ × Fin 10)
    (hV : ∀ ω, eV (V ω) = (G₀ (cmnistReduce ω), cmnistD ω))
    {W : CMNISTSample → γ} (H₀ : CMNISTCore → γ) (hW : W = H₀ ∘ cmnistReduce) :
    condMutualInfoRV U V W μ = 0 ↔ ∀ (w : γ) (u : α) (b₀ : β₀) (low : Bool),
      coreNatProb nw (fun κ ↦ decide (H₀ κ = w)) *
          coreNatProb nw (fun κ ↦ decide (H₀ κ = w ∧ F₀ κ = u ∧ G₀ κ = b₀ ∧ κ.2.1 = low)) =
        coreNatProb nw (fun κ ↦ decide (H₀ κ = w ∧ F₀ κ = u)) *
          coreNatProb nw (fun κ ↦ decide (H₀ κ = w ∧ G₀ κ = b₀ ∧ κ.2.1 = low)) := by
  rw [discrete_condMutualInfoRV_eq_zero_iff Measurable.of_discrete Measurable.of_discrete
      Measurable.of_discrete, hU, hW]
  refine forall₂_congr fun w u ↦ ?_
  rw [forall_equiv_prod eV]
  refine forall_congr' fun b₀ ↦ (forall_congr' fun d ↦ ?_).trans (forall_fin10_lt5_iff fun low ↦
    coreNatProb nw (fun κ ↦ decide (H₀ κ = w)) *
        coreNatProb nw (fun κ ↦ decide (H₀ κ = w ∧ F₀ κ = u ∧ G₀ κ = b₀ ∧ κ.2.1 = low)) =
      coreNatProb nw (fun κ ↦ decide (H₀ κ = w ∧ F₀ κ = u)) *
        coreNatProb nw (fun κ ↦ decide (H₀ κ = w ∧ G₀ κ = b₀ ∧ κ.2.1 = low)))
  have h0 : μ.map (fun ω ↦ ((H₀ ∘ cmnistReduce) ω, (F₀ ∘ cmnistReduce) ω, V ω))
      {(w, u, eV.symm (b₀, d))} =
      μ.map (fun ω ↦ (((fun κ ↦ (H₀ κ, F₀ κ)) ∘ cmnistReduce) ω, V ω))
        {((w, u), eV.symm (b₀, d))} := by
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
    congr 1; ext ω; simp [and_assoc]
  rw [h0, core_map_eq hμ H₀ w,
    core_map_prod_D_core hμ (fun κ ↦ (H₀ κ, F₀ κ)) rfl G₀ eV hV (w, u) b₀ d,
    show (fun ω ↦ ((H₀ ∘ cmnistReduce) ω, (F₀ ∘ cmnistReduce) ω)) =
      (fun κ ↦ (H₀ κ, F₀ κ)) ∘ cmnistReduce from rfl,
    core_map_eq hμ (fun κ ↦ (H₀ κ, F₀ κ)) (w, u),
    core_map_prod_D_core hμ H₀ rfl G₀ eV hV w b₀ d,
    mul_left_comm, mul_left_comm (ENNReal.ofReal _),
    ENNReal.mul_right_inj (by norm_num) (by norm_num), ofReal_div2400_mul_eq_iff]
  simp only [Prod.ext_iff, and_comm, and_left_comm, and_assoc]

private lemma core_cmi_splitD_cond_eq_zero_iff {γ₀ : Type*} [DecidableEq γ₀] [MeasurableSpace γ₀]
    [MeasurableSingletonClass γ₀] [DecidableEq β] {μ : Measure CMNISTSample}
    [IsProbabilityMeasure μ] {nw : CMNISTCore → ℕ}
    (hμ : ∀ ω, μ {ω} = ENNReal.ofReal ((nw (cmnistReduce ω) : ℝ) / 12000))
    {U : CMNISTSample → α} (F₀ : CMNISTCore → α) (hU : U = F₀ ∘ cmnistReduce)
    {V : CMNISTSample → β} (G₀ : CMNISTCore → β) (hV : V = G₀ ∘ cmnistReduce)
    {W : CMNISTSample → γ} (H₀ : CMNISTCore → γ₀) (eW : γ ≃ γ₀ × Fin 10)
    (hW : ∀ ω, eW (W ω) = (H₀ (cmnistReduce ω), cmnistD ω)) :
    condMutualInfoRV U V W μ = 0 ↔ ∀ (w₀ : γ₀) (low : Bool) (u : α) (v : β),
      coreNatProb nw (fun κ ↦ decide (H₀ κ = w₀ ∧ κ.2.1 = low)) *
          coreNatProb nw (fun κ ↦ decide (H₀ κ = w₀ ∧ κ.2.1 = low ∧ F₀ κ = u ∧ G₀ κ = v)) =
        coreNatProb nw (fun κ ↦ decide (H₀ κ = w₀ ∧ κ.2.1 = low ∧ F₀ κ = u)) *
          coreNatProb nw (fun κ ↦ decide (H₀ κ = w₀ ∧ κ.2.1 = low ∧ G₀ κ = v)) := by
  rw [discrete_condMutualInfoRV_eq_zero_iff Measurable.of_discrete Measurable.of_discrete
      Measurable.of_discrete, hU, hV, forall_equiv_prod eW]
  refine forall_congr' fun w₀ ↦
    (forall_congr' fun d ↦ forall₂_congr fun u v ↦ ?_).trans (forall_fin10_lt5_iff fun low ↦ ∀ u v,
      coreNatProb nw (fun κ ↦ decide (H₀ κ = w₀ ∧ κ.2.1 = low)) *
          coreNatProb nw (fun κ ↦ decide (H₀ κ = w₀ ∧ κ.2.1 = low ∧ F₀ κ = u ∧ G₀ κ = v)) =
        coreNatProb nw (fun κ ↦ decide (H₀ κ = w₀ ∧ κ.2.1 = low ∧ F₀ κ = u)) *
          coreNatProb nw (fun κ ↦ decide (H₀ κ = w₀ ∧ κ.2.1 = low ∧ G₀ κ = v)))
  simp only [Function.comp_apply]
  rw [core_map_D_core hμ W H₀ (eW.symm (w₀, d)) d w₀
      (fun ω ↦ by rw [eW.eq_symm_apply, hW, Prod.ext_iff, and_comm]),
    core_map_D_left_core hμ hW (fun κ ↦ (F₀ κ, G₀ κ)) w₀ d (u, v),
    core_map_D_left_core hμ hW F₀ w₀ d u,
    core_map_D_left_core hμ hW G₀ w₀ d v,
    mul_mul_mul_comm (5 : ℝ≥0∞)⁻¹ _ (5 : ℝ≥0∞)⁻¹,
    mul_mul_mul_comm (5 : ℝ≥0∞)⁻¹ _ (5 : ℝ≥0∞)⁻¹,
    ENNReal.mul_right_inj (mul_ne_zero (by norm_num) (by norm_num))
      (ENNReal.mul_ne_top (by norm_num) (by norm_num)),
    ofReal_div2400_mul_eq_iff]
  simp only [Prod.ext_iff, and_comm, and_left_comm, and_assoc]

end CoreCMI

private lemma pos_of_mi_iff {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {U : CMNISTSample → α} {V : CMNISTSample → β}
    {μ : Measure CMNISTSample} [IsProbabilityMeasure μ] {P : Prop}
    (hiff : mutualInfoRV U V μ = 0 ↔ P) (h : ¬ P) :
    0 < mutualInfoRV U V μ ∧ mutualInfoRV U V μ ≠ ∞ :=
  have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  ⟨pos_iff_ne_zero.mpr (mt hiff.mp h), mutualInfoRV_ne_top_of_fintype _ _ _⟩

private lemma pos_of_cmi_iff {α β γ : Type*} [MeasurableSpace α] [StandardBorelSpace α]
    [Nonempty α] [Finite β] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] {U : CMNISTSample → α} {V : CMNISTSample → β} {W : CMNISTSample → γ}
    {μ : Measure CMNISTSample} [IsProbabilityMeasure μ] {P : Prop}
    (hiff : condMutualInfoRV U V W μ = 0 ↔ P) (h : ¬ P) :
    0 < condMutualInfoRV U V W μ ∧ condMutualInfoRV U V W μ ≠ ∞ :=
  ⟨pos_iff_ne_zero.mpr (mt hiff.mp h), condMutualInfoRV_ne_top_of_finite_right _ _ _ _⟩

private def eD : Fin 10 ≃ Unit × Fin 10 :=
  ⟨fun d ↦ ((), d), Prod.snd, fun _ ↦ rfl, fun ⟨(), _⟩ ↦ rfl⟩

private def eX : (Bool × Fin 10) ≃ Bool × Fin 10 := Equiv.refl _

private abbrev rC (κ : CMNISTCore) : Bool := κ.1
private abbrev rY (κ : CMNISTCore) : Bool := κ.2.2.1
private abbrev rE (κ : CMNISTCore) : Fin 3 := κ.2.2.2.1
private abbrev rT (κ : CMNISTCore) : Bool := κ.2.2.2.2

/-- CMNIST Table 1: $I(Y; T \mid X) > 0$ and finite. -/
theorem cmnist_condMutualInfoRV_Y_T_X :
    0 < condMutualInfoRV cmnistY cmnistT cmnistX cmnistMeasure ∧
      condMutualInfoRV cmnistY cmnistT cmnistX cmnistMeasure ≠ ∞ :=
  pos_of_cmi_iff (core_cmi_splitD_cond_eq_zero_iff cmnistMeasure_singleton_core rY rfl rT rfl
    rC eX (fun _ ↦ rfl)) (by decide)

/-- CMNIST Table 1: $I(Y; T \mid C) > 0$ and finite. -/
theorem cmnist_condMutualInfoRV_Y_T_C :
    0 < condMutualInfoRV cmnistY cmnistT cmnistC cmnistMeasure ∧
      condMutualInfoRV cmnistY cmnistT cmnistC cmnistMeasure ≠ ∞ :=
  pos_of_cmi_iff (core_cmi_eq_zero_iff cmnistMeasure_singleton_core rY rfl rT rfl rC rfl)
    (by decide)

/-- CMNIST Table 1: $I(Y; T \mid D) = 0$. -/
theorem cmnist_condMutualInfoRV_Y_T_D :
    condMutualInfoRV cmnistY cmnistT cmnistD cmnistMeasure = 0 :=
  (core_cmi_splitD_cond_eq_zero_iff cmnistMeasure_singleton_core rY rfl rT rfl
    (fun _ ↦ ()) eD (fun _ ↦ rfl)).mpr (by decide)

/-- CMNIST Table 1: $I(Y; T) = 0$. -/
theorem cmnist_mutualInfoRV_Y_T : mutualInfoRV cmnistY cmnistT cmnistMeasure = 0 :=
  (core_mi_eq_zero_iff cmnistMeasure_singleton_core rY rfl rT rfl).mpr (by decide)

/-- CMNIST Table 1: $I_{t=1}(E; X) > 0$ and finite. -/
theorem cmnist_train_mutualInfoRV_E_X :
    0 < mutualInfoRV cmnistE cmnistX (trainMeasure cmnistT cmnistMeasure) ∧
      mutualInfoRV cmnistE cmnistX (trainMeasure cmnistT cmnistMeasure) ≠ ∞ :=
  pos_of_mi_iff (core_mi_splitD_eq_zero_iff cmnist_train_singleton_core rE rfl rC eX
    (fun _ ↦ rfl)) (by decide)

/-- CMNIST Table 1: $I_{t=1}(E; C) = 0$. -/
theorem cmnist_train_mutualInfoRV_E_C :
    mutualInfoRV cmnistE cmnistC (trainMeasure cmnistT cmnistMeasure) = 0 :=
  (core_mi_eq_zero_iff cmnist_train_singleton_core rE rfl rC rfl).mpr (by decide)

/-- CMNIST Table 1: $I_{t=1}(E; D) = 0$. -/
theorem cmnist_train_mutualInfoRV_E_D :
    mutualInfoRV cmnistE cmnistD (trainMeasure cmnistT cmnistMeasure) = 0 :=
  (core_mi_D_eq_zero_iff cmnist_train_singleton_core rE rfl).mpr (by decide)

/-- CMNIST Table 1: $I_{t=1}(Y; E) = 0$. -/
theorem cmnist_train_mutualInfoRV_Y_E :
    mutualInfoRV cmnistY cmnistE (trainMeasure cmnistT cmnistMeasure) = 0 :=
  (core_mi_eq_zero_iff cmnist_train_singleton_core rY rfl rE rfl).mpr (by decide)

/-- CMNIST Table 1: $I_{t=1}(Y; E \mid X) > 0$ and finite. -/
theorem cmnist_train_condMutualInfoRV_Y_E_X :
    0 < condMutualInfoRV cmnistY cmnistE cmnistX (trainMeasure cmnistT cmnistMeasure) ∧
      condMutualInfoRV cmnistY cmnistE cmnistX (trainMeasure cmnistT cmnistMeasure) ≠ ∞ :=
  pos_of_cmi_iff (core_cmi_splitD_cond_eq_zero_iff cmnist_train_singleton_core rY rfl rE rfl
    rC eX (fun _ ↦ rfl)) (by decide)

/-- CMNIST Table 1: $I_{t=1}(Y; E \mid C) > 0$ and finite. -/
theorem cmnist_train_condMutualInfoRV_Y_E_C :
    0 < condMutualInfoRV cmnistY cmnistE cmnistC (trainMeasure cmnistT cmnistMeasure) ∧
      condMutualInfoRV cmnistY cmnistE cmnistC (trainMeasure cmnistT cmnistMeasure) ≠ ∞ :=
  pos_of_cmi_iff (core_cmi_eq_zero_iff cmnist_train_singleton_core rY rfl rE rfl rC rfl)
    (by decide)

/-- CMNIST Table 1: $I_{t=1}(Y; E \mid D) = 0$. -/
theorem cmnist_train_condMutualInfoRV_Y_E_D :
    condMutualInfoRV cmnistY cmnistE cmnistD (trainMeasure cmnistT cmnistMeasure) = 0 :=
  (core_cmi_splitD_cond_eq_zero_iff cmnist_train_singleton_core rY rfl rE rfl
    (fun _ ↦ ()) eD (fun _ ↦ rfl)).mpr (by decide)

/-- CMNIST Table 1: $I_{t=1}(E; X \mid Y) > 0$ and finite. -/
theorem cmnist_train_condMutualInfoRV_E_X_Y :
    0 < condMutualInfoRV cmnistE cmnistX cmnistY (trainMeasure cmnistT cmnistMeasure) ∧
      condMutualInfoRV cmnistE cmnistX cmnistY (trainMeasure cmnistT cmnistMeasure) ≠ ∞ :=
  pos_of_cmi_iff (core_cmi_splitD_right_eq_zero_iff cmnist_train_singleton_core rE rfl rC eX
    (fun _ ↦ rfl) rY rfl) (by decide)

/-- CMNIST Table 1: $I_{t=1}(E; C \mid Y) > 0$ and finite. -/
theorem cmnist_train_condMutualInfoRV_E_C_Y :
    0 < condMutualInfoRV cmnistE cmnistC cmnistY (trainMeasure cmnistT cmnistMeasure) ∧
      condMutualInfoRV cmnistE cmnistC cmnistY (trainMeasure cmnistT cmnistMeasure) ≠ ∞ :=
  pos_of_cmi_iff (core_cmi_eq_zero_iff cmnist_train_singleton_core rE rfl rC rfl rY rfl)
    (by decide)

/-- CMNIST Table 1: $I_{t=1}(E; D \mid Y) = 0$. -/
theorem cmnist_train_condMutualInfoRV_E_D_Y :
    condMutualInfoRV cmnistE cmnistD cmnistY (trainMeasure cmnistT cmnistMeasure) = 0 :=
  (core_cmi_splitD_right_eq_zero_iff cmnist_train_singleton_core rE rfl (fun _ ↦ ()) eD
    (fun _ ↦ rfl) rY rfl).mpr (by decide)

/-- d-CMNIST Table 1: $I(Y; T \mid X) > 0$ and finite. -/
theorem dcmnist_condMutualInfoRV_Y_T_X :
    0 < condMutualInfoRV cmnistY cmnistT cmnistX dcmnistMeasure ∧
      condMutualInfoRV cmnistY cmnistT cmnistX dcmnistMeasure ≠ ∞ :=
  pos_of_cmi_iff (core_cmi_splitD_cond_eq_zero_iff dcmnistMeasure_singleton_core rY rfl rT rfl
    rC eX (fun _ ↦ rfl)) (by decide)

/-- d-CMNIST Table 1: $I(Y; T \mid C) > 0$ and finite. -/
theorem dcmnist_condMutualInfoRV_Y_T_C :
    0 < condMutualInfoRV cmnistY cmnistT cmnistC dcmnistMeasure ∧
      condMutualInfoRV cmnistY cmnistT cmnistC dcmnistMeasure ≠ ∞ :=
  pos_of_cmi_iff (core_cmi_eq_zero_iff dcmnistMeasure_singleton_core rY rfl rT rfl rC rfl)
    (by decide)

/-- d-CMNIST Table 1: $I(Y; T \mid D) = 0$. -/
theorem dcmnist_condMutualInfoRV_Y_T_D :
    condMutualInfoRV cmnistY cmnistT cmnistD dcmnistMeasure = 0 :=
  (core_cmi_splitD_cond_eq_zero_iff dcmnistMeasure_singleton_core rY rfl rT rfl
    (fun _ ↦ ()) eD (fun _ ↦ rfl)).mpr (by decide)

/-- d-CMNIST Table 1: $I(Y; T) = 0$. -/
theorem dcmnist_mutualInfoRV_Y_T : mutualInfoRV cmnistY cmnistT dcmnistMeasure = 0 :=
  (core_mi_eq_zero_iff dcmnistMeasure_singleton_core rY rfl rT rfl).mpr (by decide)

/-- d-CMNIST Table 1: $I_{t=1}(E; X) > 0$ and finite. -/
theorem dcmnist_train_mutualInfoRV_E_X :
    0 < mutualInfoRV cmnistE cmnistX (trainMeasure cmnistT dcmnistMeasure) ∧
      mutualInfoRV cmnistE cmnistX (trainMeasure cmnistT dcmnistMeasure) ≠ ∞ :=
  pos_of_mi_iff (core_mi_splitD_eq_zero_iff dcmnist_train_singleton_core rE rfl rC eX
    (fun _ ↦ rfl)) (by decide)

/-- d-CMNIST Table 1: $I_{t=1}(E; C) > 0$ and finite. -/
theorem dcmnist_train_mutualInfoRV_E_C :
    0 < mutualInfoRV cmnistE cmnistC (trainMeasure cmnistT dcmnistMeasure) ∧
      mutualInfoRV cmnistE cmnistC (trainMeasure cmnistT dcmnistMeasure) ≠ ∞ :=
  pos_of_mi_iff (core_mi_eq_zero_iff dcmnist_train_singleton_core rE rfl rC rfl) (by decide)

/-- d-CMNIST Table 1: $I_{t=1}(E; D) > 0$ and finite. -/
theorem dcmnist_train_mutualInfoRV_E_D :
    0 < mutualInfoRV cmnistE cmnistD (trainMeasure cmnistT dcmnistMeasure) ∧
      mutualInfoRV cmnistE cmnistD (trainMeasure cmnistT dcmnistMeasure) ≠ ∞ :=
  pos_of_mi_iff (core_mi_D_eq_zero_iff dcmnist_train_singleton_core rE rfl) (by decide)

/-- d-CMNIST Table 1: $I_{t=1}(Y; E) > 0$ and finite. -/
theorem dcmnist_train_mutualInfoRV_Y_E :
    0 < mutualInfoRV cmnistY cmnistE (trainMeasure cmnistT dcmnistMeasure) ∧
      mutualInfoRV cmnistY cmnistE (trainMeasure cmnistT dcmnistMeasure) ≠ ∞ :=
  pos_of_mi_iff (core_mi_eq_zero_iff dcmnist_train_singleton_core rY rfl rE rfl) (by decide)

/-- d-CMNIST Table 1: $I_{t=1}(Y; E \mid X) > 0$ and finite. -/
theorem dcmnist_train_condMutualInfoRV_Y_E_X :
    0 < condMutualInfoRV cmnistY cmnistE cmnistX (trainMeasure cmnistT dcmnistMeasure) ∧
      condMutualInfoRV cmnistY cmnistE cmnistX (trainMeasure cmnistT dcmnistMeasure) ≠ ∞ :=
  pos_of_cmi_iff (core_cmi_splitD_cond_eq_zero_iff dcmnist_train_singleton_core rY rfl rE rfl
    rC eX (fun _ ↦ rfl)) (by decide)

/-- d-CMNIST Table 1: $I_{t=1}(Y; E \mid C) > 0$ and finite. -/
theorem dcmnist_train_condMutualInfoRV_Y_E_C :
    0 < condMutualInfoRV cmnistY cmnistE cmnistC (trainMeasure cmnistT dcmnistMeasure) ∧
      condMutualInfoRV cmnistY cmnistE cmnistC (trainMeasure cmnistT dcmnistMeasure) ≠ ∞ :=
  pos_of_cmi_iff (core_cmi_eq_zero_iff dcmnist_train_singleton_core rY rfl rE rfl rC rfl)
    (by decide)

/-- d-CMNIST Table 1: $I_{t=1}(Y; E \mid D) = 0$. -/
theorem dcmnist_train_condMutualInfoRV_Y_E_D :
    condMutualInfoRV cmnistY cmnistE cmnistD (trainMeasure cmnistT dcmnistMeasure) = 0 :=
  (core_cmi_splitD_cond_eq_zero_iff dcmnist_train_singleton_core rY rfl rE rfl
    (fun _ ↦ ()) eD (fun _ ↦ rfl)).mpr (by decide)

/-- d-CMNIST Table 1: $I_{t=1}(E; X \mid Y) > 0$ and finite. -/
theorem dcmnist_train_condMutualInfoRV_E_X_Y :
    0 < condMutualInfoRV cmnistE cmnistX cmnistY (trainMeasure cmnistT dcmnistMeasure) ∧
      condMutualInfoRV cmnistE cmnistX cmnistY (trainMeasure cmnistT dcmnistMeasure) ≠ ∞ :=
  pos_of_cmi_iff (core_cmi_splitD_right_eq_zero_iff dcmnist_train_singleton_core rE rfl rC eX
    (fun _ ↦ rfl) rY rfl) (by decide)

/-- d-CMNIST Table 1: $I_{t=1}(E; C \mid Y) > 0$ and finite. -/
theorem dcmnist_train_condMutualInfoRV_E_C_Y :
    0 < condMutualInfoRV cmnistE cmnistC cmnistY (trainMeasure cmnistT dcmnistMeasure) ∧
      condMutualInfoRV cmnistE cmnistC cmnistY (trainMeasure cmnistT dcmnistMeasure) ≠ ∞ :=
  pos_of_cmi_iff (core_cmi_eq_zero_iff dcmnist_train_singleton_core rE rfl rC rfl rY rfl)
    (by decide)

/-- d-CMNIST Table 1: $I_{t=1}(E; D \mid Y) > 0$ and finite. -/
theorem dcmnist_train_condMutualInfoRV_E_D_Y :
    0 < condMutualInfoRV cmnistE cmnistD cmnistY (trainMeasure cmnistT dcmnistMeasure) ∧
      condMutualInfoRV cmnistE cmnistD cmnistY (trainMeasure cmnistT dcmnistMeasure) ≠ ∞ :=
  pos_of_cmi_iff (core_cmi_splitD_right_eq_zero_iff dcmnist_train_singleton_core rE rfl
    (fun _ ↦ ()) eD (fun _ ↦ rfl) rY rfl) (by decide)

/-- y-CMNIST Table 1: $I(Y; T \mid X) > 0$ and finite. -/
theorem ycmnist_condMutualInfoRV_Y_T_X :
    0 < condMutualInfoRV cmnistY cmnistT cmnistX ycmnistMeasure ∧
      condMutualInfoRV cmnistY cmnistT cmnistX ycmnistMeasure ≠ ∞ :=
  pos_of_cmi_iff (core_cmi_splitD_cond_eq_zero_iff ycmnistMeasure_singleton_core rY rfl rT rfl
    rC eX (fun _ ↦ rfl)) (by decide)

/-- y-CMNIST Table 1: $I(Y; T \mid C) > 0$ and finite. -/
theorem ycmnist_condMutualInfoRV_Y_T_C :
    0 < condMutualInfoRV cmnistY cmnistT cmnistC ycmnistMeasure ∧
      condMutualInfoRV cmnistY cmnistT cmnistC ycmnistMeasure ≠ ∞ :=
  pos_of_cmi_iff (core_cmi_eq_zero_iff ycmnistMeasure_singleton_core rY rfl rT rfl rC rfl)
    (by decide)

/-- y-CMNIST Table 1: $I(Y; T \mid D) = 0$. -/
theorem ycmnist_condMutualInfoRV_Y_T_D :
    condMutualInfoRV cmnistY cmnistT cmnistD ycmnistMeasure = 0 :=
  (core_cmi_splitD_cond_eq_zero_iff ycmnistMeasure_singleton_core rY rfl rT rfl
    (fun _ ↦ ()) eD (fun _ ↦ rfl)).mpr (by decide)

/-- y-CMNIST Table 1: $I(Y; T) = 0$. -/
theorem ycmnist_mutualInfoRV_Y_T : mutualInfoRV cmnistY cmnistT ycmnistMeasure = 0 :=
  (core_mi_eq_zero_iff ycmnistMeasure_singleton_core rY rfl rT rfl).mpr (by decide)

/-- y-CMNIST Table 1: $I_{t=1}(E; X) > 0$ and finite. -/
theorem ycmnist_train_mutualInfoRV_E_X :
    0 < mutualInfoRV cmnistE cmnistX (trainMeasure cmnistT ycmnistMeasure) ∧
      mutualInfoRV cmnistE cmnistX (trainMeasure cmnistT ycmnistMeasure) ≠ ∞ :=
  pos_of_mi_iff (core_mi_splitD_eq_zero_iff ycmnist_train_singleton_core rE rfl rC eX
    (fun _ ↦ rfl)) (by decide)

/-- y-CMNIST Table 1: $I_{t=1}(E; C) > 0$ and finite. -/
theorem ycmnist_train_mutualInfoRV_E_C :
    0 < mutualInfoRV cmnistE cmnistC (trainMeasure cmnistT ycmnistMeasure) ∧
      mutualInfoRV cmnistE cmnistC (trainMeasure cmnistT ycmnistMeasure) ≠ ∞ :=
  pos_of_mi_iff (core_mi_eq_zero_iff ycmnist_train_singleton_core rE rfl rC rfl) (by decide)

/-- y-CMNIST Table 1: $I_{t=1}(E; D) > 0$ and finite. -/
theorem ycmnist_train_mutualInfoRV_E_D :
    0 < mutualInfoRV cmnistE cmnistD (trainMeasure cmnistT ycmnistMeasure) ∧
      mutualInfoRV cmnistE cmnistD (trainMeasure cmnistT ycmnistMeasure) ≠ ∞ :=
  pos_of_mi_iff (core_mi_D_eq_zero_iff ycmnist_train_singleton_core rE rfl) (by decide)

/-- y-CMNIST Table 1: $I_{t=1}(Y; E) > 0$ and finite. -/
theorem ycmnist_train_mutualInfoRV_Y_E :
    0 < mutualInfoRV cmnistY cmnistE (trainMeasure cmnistT ycmnistMeasure) ∧
      mutualInfoRV cmnistY cmnistE (trainMeasure cmnistT ycmnistMeasure) ≠ ∞ :=
  pos_of_mi_iff (core_mi_eq_zero_iff ycmnist_train_singleton_core rY rfl rE rfl) (by decide)

/-- y-CMNIST Table 1: $I_{t=1}(Y; E \mid X) > 0$ and finite. -/
theorem ycmnist_train_condMutualInfoRV_Y_E_X :
    0 < condMutualInfoRV cmnistY cmnistE cmnistX (trainMeasure cmnistT ycmnistMeasure) ∧
      condMutualInfoRV cmnistY cmnistE cmnistX (trainMeasure cmnistT ycmnistMeasure) ≠ ∞ :=
  pos_of_cmi_iff (core_cmi_splitD_cond_eq_zero_iff ycmnist_train_singleton_core rY rfl rE rfl
    rC eX (fun _ ↦ rfl)) (by decide)

/-- y-CMNIST Table 1: $I_{t=1}(Y; E \mid C) > 0$ and finite. -/
theorem ycmnist_train_condMutualInfoRV_Y_E_C :
    0 < condMutualInfoRV cmnistY cmnistE cmnistC (trainMeasure cmnistT ycmnistMeasure) ∧
      condMutualInfoRV cmnistY cmnistE cmnistC (trainMeasure cmnistT ycmnistMeasure) ≠ ∞ :=
  pos_of_cmi_iff (core_cmi_eq_zero_iff ycmnist_train_singleton_core rY rfl rE rfl rC rfl)
    (by decide)

/-- y-CMNIST Table 1: $I_{t=1}(Y; E \mid D) > 0$ and finite. -/
theorem ycmnist_train_condMutualInfoRV_Y_E_D :
    0 < condMutualInfoRV cmnistY cmnistE cmnistD (trainMeasure cmnistT ycmnistMeasure) ∧
      condMutualInfoRV cmnistY cmnistE cmnistD (trainMeasure cmnistT ycmnistMeasure) ≠ ∞ :=
  pos_of_cmi_iff (core_cmi_splitD_cond_eq_zero_iff ycmnist_train_singleton_core rY rfl rE rfl
    (fun _ ↦ ()) eD (fun _ ↦ rfl)) (by decide)

/-- y-CMNIST Table 1: $I_{t=1}(E; X \mid Y) > 0$ and finite. -/
theorem ycmnist_train_condMutualInfoRV_E_X_Y :
    0 < condMutualInfoRV cmnistE cmnistX cmnistY (trainMeasure cmnistT ycmnistMeasure) ∧
      condMutualInfoRV cmnistE cmnistX cmnistY (trainMeasure cmnistT ycmnistMeasure) ≠ ∞ :=
  pos_of_cmi_iff (core_cmi_splitD_right_eq_zero_iff ycmnist_train_singleton_core rE rfl rC eX
    (fun _ ↦ rfl) rY rfl) (by decide)

/-- y-CMNIST Table 1: $I_{t=1}(E; C \mid Y) > 0$ and finite. -/
theorem ycmnist_train_condMutualInfoRV_E_C_Y :
    0 < condMutualInfoRV cmnistE cmnistC cmnistY (trainMeasure cmnistT ycmnistMeasure) ∧
      condMutualInfoRV cmnistE cmnistC cmnistY (trainMeasure cmnistT ycmnistMeasure) ≠ ∞ :=
  pos_of_cmi_iff (core_cmi_eq_zero_iff ycmnist_train_singleton_core rE rfl rC rfl rY rfl)
    (by decide)

/-- y-CMNIST Table 1: $I_{t=1}(E; D \mid Y) = 0$. -/
theorem ycmnist_train_condMutualInfoRV_E_D_Y :
    condMutualInfoRV cmnistE cmnistD cmnistY (trainMeasure cmnistT ycmnistMeasure) = 0 :=
  (core_cmi_splitD_right_eq_zero_iff ycmnist_train_singleton_core rE rfl (fun _ ↦ ()) eD
    (fun _ ↦ rfl) rY rfl).mpr (by decide)

end Table1

end Papers.arxiv_2106_03783
