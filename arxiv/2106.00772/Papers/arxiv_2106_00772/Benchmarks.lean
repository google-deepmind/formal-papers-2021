module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajad Khodadadian, Mohamed Nafea, AmirEmad
   Ghassami, Negar Kiyavash, "Information Theoretic Measures for Fairness-aware Feature
   Selection", arXiv:2106.00772 (v2), https://arxiv.org/abs/2106.00772. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00772.AccuracyDiscrimination
public import Papers.arxiv_2106_00772.ShapleyValue

/-!
# Motivating Counterexamples, Chain Benchmark, and Figure 3 Causal DAG

This module formalizes the motivating bivariate information-decomposition examples,
candidate-measure counterexamples, and causal graphical model benchmarks from Sections 2.3, 2.4,
3, and 4.1 (`synthetic.pdf`) of Khodadadian, Nafea, Ghassami, and
Kiyavash, *Information Theoretic Measures for Fairness-aware Feature Selection*
(`arXiv:2106.00772v2`), in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2106_00772.coinMeasure`, `Papers.arxiv_2106_00772.coinPairMeasure`,
  `Papers.arxiv_2106_00772.shannonEntropyReal_coinMeasure`: fair-coin and independent fair-coin
  pair probability measures on `Bool` and `Bool × Bool`.
- `Papers.arxiv_2106_00772.uniqueInfoRV_duplicate_coin`,
  `Papers.arxiv_2106_00772.synergisticInfoRV_duplicate_coin`,
  `Papers.arxiv_2106_00772.sharedInfoRV_duplicate_coin`,
  `Papers.arxiv_2106_00772.duplicateFeature_benchmark`: Section 2.3 duplicate-feature benchmark
  ($X_1 = X_2 = Y$), showing $SI(Y; X_1, X_2) = \log 2$ and $v^{\mathrm{Acc}}(X_{\{0\}}) = 0$.
- `Papers.arxiv_2106_00772.mutualInfoRVReal_xor_fst_coinPair`,
  `Papers.arxiv_2106_00772.mutualInfoRVReal_xor_snd_coinPair`,
  `Papers.arxiv_2106_00772.uniqueInfoRV_xor_coinPair`,
  `Papers.arxiv_2106_00772.sharedInfoRV_xor_coinPair`,
  `Papers.arxiv_2106_00772.synergisticInfoRV_xor_coinPair`,
  `Papers.arxiv_2106_00772.xorSynergy_benchmark`: Section 2.3 XOR-synergy benchmark
  ($Y = X_1 \oplus X_2$), showing $UI(Y; X_1 \setminus X_2) = 0$, $CI(Y; X_1, X_2) = \log 2$,
  and $v^{\mathrm{Acc}}(X_{\{0\}}) = \log 2 > 0$.
- `Papers.arxiv_2106_00772.mutualInfo_violates_label_indep_coinPair`,
  `Papers.arxiv_2106_00772.mutualInfo_violates_cond_indep_coin`,
  `Papers.arxiv_2106_00772.condMutualInfo_violates_label_and_prot_indep_coinPair`: Section 2.4
  counterexamples showing that $I(X_S; A)$ violates $Y$- and $AY$-independence while
  $I(X_S; A \mid Y)$ violates $Y$- and $A$-independence.
- `Papers.arxiv_2106_00772.figure3DAG`,
  `Papers.arxiv_2106_00772.isFairnessCausalGraph_figure3DAG`,
  `Papers.arxiv_2106_00772.dSeparated_figure3DAG_label_nonParents`,
  `Papers.arxiv_2106_00772.dSeparated_figure3DAG_prot_children`,
  `Papers.arxiv_2106_00772.exists_faithful_figure3_model`: exact 5-feature, 10-edge causal DAG
  of Figure 3 (`synthetic.pdf`), its d-separation properties, and existence
  of a strictly positive faithful Bayesian network realizing Theorems 1–2.
- `Papers.arxiv_2106_00772.chainDAG`, `Papers.arxiv_2106_00772.isFairnessCausalGraph_chainDAG`,
  `Papers.arxiv_2106_00772.exists_faithful_chain_model`,
  `Papers.arxiv_2106_00772.chainPair_benchmark`: two-feature causal chain $A \to X_0 \to X_1 \to
  Y$ jointly instantiating Theorems 1–2 and Corollaries 1–3 on both faithful and explicit binary
  distributions.

## Source correspondence

In `main.tex`:
- Section 2.3 (`\label{sec:accuracy_effect}`, lines 190–199): duplicate-feature and XOR-synergy
  examples (`duplicateFeature_benchmark`, `xorSynergy_benchmark`).
- Section 2.4 (`\label{sec:discrimination_effect}`, lines 234–236): candidate-measure
  counterexamples (`mutualInfo_violates_label_indep_coinPair`,
  `mutualInfo_violates_cond_indep_coin`,
  `condMutualInfo_violates_label_and_prot_indep_coinPair`).
- Section 4.1 (`\label{sec:exp}`, Figure 3 `synthetic.pdf`, lines
  334–378): `figure3DAG`, `isFairnessCausalGraph_figure3DAG`, `exists_faithful_figure3_model`.
- Section 3 (`\label{sec:agg}`, Corollaries 1–3): `chainDAG`, `exists_faithful_chain_model`,
  `chainPair_benchmark`.

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2106_00772

/-! ### Fair-Coin Measures and Private Finite-Measure Helpers -/

section CoinMeasures

/-- Fair coin probability measure on `Bool` assigning mass $1/2$ to `false` and `true`. -/
def coinMeasure : Measure Bool := (PMF.uniformFintype Bool).toMeasure

/-- Definitional unfolding of `coinMeasure`. -/
lemma coinMeasure_def : coinMeasure = (PMF.uniformFintype Bool).toMeasure := by
  rw [coinMeasure]

instance instIsProbabilityMeasureCoinMeasure : IsProbabilityMeasure coinMeasure := by
  rw [coinMeasure_def]; infer_instance

/-- Shannon entropy of `coinMeasure` is $\log 2$. -/
theorem shannonEntropyReal_coinMeasure : shannonEntropyReal coinMeasure = Real.log 2 := by
  have h := (shannonEntropyReal_eq_log_card_iff coinMeasure).2 fun x ↦ by
    rw [coinMeasure_def, PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x),
      PMF.uniformFintype_apply]
  simpa using h

/-- Independent fair-coin pair measure on `Bool × Bool`. -/
def coinPairMeasure : Measure (Bool × Bool) := coinMeasure.prod coinMeasure

/-- Definitional unfolding of `coinPairMeasure`. -/
lemma coinPairMeasure_def : coinPairMeasure = coinMeasure.prod coinMeasure := by
  rw [coinPairMeasure]

instance instIsProbabilityMeasureCoinPairMeasure : IsProbabilityMeasure coinPairMeasure := by
  rw [coinPairMeasure_def]; infer_instance

private lemma measure_ext_of_singleton {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Finite X] {μ ν : Measure X}
    (h : ∀ x : X, μ {x} = ν {x}) : μ = ν := by
  ext s _
  rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
  exact Finset.sum_congr rfl fun x _ ↦ h x

private lemma coinPairMeasure_apply_singleton (p : Bool × Bool) :
    coinPairMeasure {p} = (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
  rcases p with ⟨a, b⟩
  rw [coinPairMeasure_def, ← Set.singleton_prod_singleton, Measure.prod_prod, coinMeasure_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformFintype_apply, PMF.uniformFintype_apply]
  rfl

private lemma coinPairMeasure_real_singleton (p : Bool × Bool) :
    coinPairMeasure.real {p} = 1 / 4 := by
  rw [Measure.real, coinPairMeasure_apply_singleton]
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv]

private lemma coinPairMeasure_real_pair {p q : Bool × Bool} (hpq : p ≠ q) :
    coinPairMeasure.real {p, q} = 1 / 2 := by
  rw [Set.insert_eq, measureReal_union (Set.disjoint_singleton.2 hpq) (measurableSet_singleton q),
    coinPairMeasure_real_singleton, coinPairMeasure_real_singleton]
  norm_num

private lemma coinPairMeasure_real_compl_singleton (p : Bool × Bool) :
    coinPairMeasure.real ({p}ᶜ) = 3 / 4 := by
  rw [measureReal_compl (measurableSet_singleton p), probReal_univ,
    coinPairMeasure_real_singleton]
  norm_num

private lemma map_fst_coinPairMeasure : coinPairMeasure.map Prod.fst = coinMeasure := by
  rw [coinPairMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]

private lemma map_snd_coinPairMeasure : coinPairMeasure.map Prod.snd = coinMeasure := by
  rw [coinPairMeasure_def, Measure.map_snd_prod, measure_univ, one_smul]

private lemma mutualInfoRVReal_id_coinMeasure :
    mutualInfoRVReal (id : Bool → Bool) id coinMeasure = Real.log 2 := by
  have h0 : condEntropyRVReal (id : Bool → Bool) id coinMeasure = 0 :=
    condEntropyRVReal_comp_self (g := id) (V := id) (P := coinMeasure)
      measurable_id measurable_id.aemeasurable
  rw [mutualInfoRVReal_eq_sub_condEntropyRVReal measurable_id.aemeasurable
      measurable_id.aemeasurable, h0, sub_zero, shannonEntropyRVReal_def, Measure.map_id,
    shannonEntropyReal_coinMeasure]

private lemma mutualInfoRVReal_fst_fst_coinPairMeasure :
    mutualInfoRVReal (Prod.fst : Bool × Bool → Bool) Prod.fst coinPairMeasure = Real.log 2 := by
  rw [← mutualInfoRVReal_id_coinMeasure, ← map_fst_coinPairMeasure,
    mutualInfoRVReal_map measurable_id measurable_id measurable_fst.aemeasurable]
  rfl

private lemma mutualInfoRVReal_snd_snd_coinPairMeasure :
    mutualInfoRVReal (Prod.snd : Bool × Bool → Bool) Prod.snd coinPairMeasure = Real.log 2 := by
  rw [← mutualInfoRVReal_id_coinMeasure, ← map_snd_coinPairMeasure,
    mutualInfoRVReal_map measurable_id measurable_id measurable_snd.aemeasurable]
  rfl

private lemma mutualInfoRVReal_fst_snd_coinPairMeasure :
    mutualInfoRVReal (Prod.fst : Bool × Bool → Bool) Prod.snd coinPairMeasure = 0 := by
  rw [mutualInfoRVReal_def, mutualInfoRV_def,
    show coinPairMeasure.map (fun p : Bool × Bool ↦ (p.1, p.2)) =
        coinMeasure.prod coinMeasure from Measure.map_id.trans coinPairMeasure_def,
    mutualInfo_prod, ENNReal.toReal_zero]

private def featureSingletonEquiv {ι : Type*} {χ : ι → Type*} [∀ i, MeasurableSpace (χ i)]
    (a : ι) : (∀ i : ({a} : Finset ι), χ i.1) ≃ᵐ χ a where
  toFun x := x ⟨a, Finset.mem_singleton_self a⟩
  invFun v i := (Finset.mem_singleton.1 i.2).symm ▸ v
  left_inv x := by ext ⟨i, hi⟩; cases Finset.mem_singleton.1 hi; rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_apply (⟨a, Finset.mem_singleton_self a⟩ : ({a} : Finset ι))
  measurable_invFun := by
    refine Measurable.of_eval fun ⟨i, hi⟩ ↦ ?_
    cases Finset.mem_singleton.1 hi
    exact measurable_id

private lemma featureSingletonEquiv_comp_featureSubset {Ω ι : Type*} {χ : ι → Type*}
    [∀ i, MeasurableSpace (χ i)] (X : ∀ i : ι, Ω → χ i) (a : ι) :
    featureSingletonEquiv a ∘ featureSubset X {a} = X a := by
  ext ω
  simp [featureSingletonEquiv, featureSubset_apply]

private lemma mutualInfoRVReal_featureSubset_singleton_left {Ω α ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {χ : ι → Type*} [∀ i, MeasurableSpace (χ i)]
    {X : ∀ i : ι, Ω → χ i} {A : Ω → α} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hA : AEMeasurable A P) (a : ι) :
    mutualInfoRVReal (featureSubset X {a}) A P = mutualInfoRVReal (X a) A P := by
  rw [← featureSingletonEquiv_comp_featureSubset X a]
  exact (mutualInfoRVReal_comp_equiv_left (featureSingletonEquiv a)
    (aemeasurable_featureSubset {a} hX) hA).symm

private lemma condMutualInfoRVReal_featureSubset_singleton_left {Ω α β ι : Type*}
    [MeasurableSpace Ω] [DecidableEq ι] [MeasurableSpace α] [Fintype α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [Fintype β] [MeasurableSingletonClass β]
    {χ : ι → Type*} [∀ i, Fintype (χ i)] [∀ i, MeasurableSpace (χ i)]
    [∀ i, MeasurableSingletonClass (χ i)]
    {X : ∀ i : ι, Ω → χ i} {A : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hA : AEMeasurable A P) (hY : AEMeasurable Y P) (a : ι) :
    condMutualInfoRVReal (featureSubset X {a}) A Y P = condMutualInfoRVReal (X a) A Y P := by
  rw [← featureSingletonEquiv_comp_featureSubset X a]
  exact (condMutualInfoRVReal_comp_equiv_left (featureSingletonEquiv a)
    (aemeasurable_featureSubset {a} hX) hA hY).symm

private lemma mutualInfoRVReal_comp_self_right {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α]
    [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {Y : Ω → α} {Z : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) {g : β → α} (hg : Measurable g) (hY : Y = g ∘ Z) :
    mutualInfoRVReal Y Z P = shannonEntropyRVReal Y P := by
  have _ : Fintype β := Fintype.ofFinite β
  subst hY
  rw [mutualInfoRVReal_eq_sub_condEntropyRVReal (hg.comp_aemeasurable hZ) hZ,
    condEntropyRVReal_comp_self hg hZ, sub_zero]

private lemma shapleyValue_fin2_zero (v : Finset (Fin 2) → ℝ) :
    shapleyValue v 0 = (1 / 2 : ℝ) * (v {0} - v ∅) + (1 / 2 : ℝ) * (v {0, 1} - v {1}) := by
  rw [shapleyValue_def, CooperativeGame.shapleyValue_def, Fintype.card_fin]
  have hp : (Finset.univ.erase (0 : Fin 2)).powerset = {∅, {1}} := by decide
  have hw0 : CooperativeGame.shapleyWeight 2 0 = 1 / 2 := by
    norm_num [CooperativeGame.shapleyWeight_def]
  have hw1 : CooperativeGame.shapleyWeight 2 1 = 1 / 2 := by
    norm_num [CooperativeGame.shapleyWeight_def]
  rw [hp, Finset.sum_pair (by decide)]
  simp only [Finset.card_empty, Finset.card_singleton, hw0, hw1]
  have hi0 : insert (0 : Fin 2) (∅ : Finset (Fin 2)) = {0} := by decide
  have hi1 : insert (0 : Fin 2) ({1} : Finset (Fin 2)) = {0, 1} := by decide
  rw [hi0, hi1]

private lemma shapleyValue_fin2_one (v : Finset (Fin 2) → ℝ) :
    shapleyValue v 1 = (1 / 2 : ℝ) * (v {1} - v ∅) + (1 / 2 : ℝ) * (v {0, 1} - v {0}) := by
  rw [shapleyValue_def, CooperativeGame.shapleyValue_def, Fintype.card_fin]
  have hp : (Finset.univ.erase (1 : Fin 2)).powerset = {∅, {0}} := by decide
  have hw0 : CooperativeGame.shapleyWeight 2 0 = 1 / 2 := by
    norm_num [CooperativeGame.shapleyWeight_def]
  have hw1 : CooperativeGame.shapleyWeight 2 1 = 1 / 2 := by
    norm_num [CooperativeGame.shapleyWeight_def]
  rw [hp, Finset.sum_pair (by decide)]
  simp only [Finset.card_empty, Finset.card_singleton, hw0, hw1]
  have hi0 : insert (1 : Fin 2) (∅ : Finset (Fin 2)) = {1} := by decide
  have hi1 : insert (1 : Fin 2) ({0} : Finset (Fin 2)) = {0, 1} := by decide
  rw [hi0, hi1]

private lemma shapleyValue_pos_of_singleton_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : Finset ι → ℝ} (hv : Monotone v) (hv0 : v ∅ = 0) {k : ι} (hk : 0 < v {k}) :
    0 < shapleyValue v k := by
  rw [shapleyValue_def, CooperativeGame.shapleyValue_def]
  refine Finset.sum_pos' (fun T _ ↦ mul_nonneg (CooperativeGame.shapleyWeight_nonneg _ _)
    (sub_nonneg.2 (hv (Finset.subset_insert k T)))) ⟨∅, Finset.empty_mem_powerset _, ?_⟩
  rw [show insert k (∅ : Finset ι) = {k} from rfl, hv0, sub_zero]
  exact mul_pos (CooperativeGame.shapleyWeight_pos _ _) hk

end CoinMeasures

/-! ### Section 2.3 Duplicate-Feature and XOR-Synergy Benchmarks -/

section Section23Benchmarks

/-- **Section 2.3 duplicate-feature benchmark (`UI = 0`)**: when $R_1 = R_2 = T$, unique
information vanishes. -/
theorem uniqueInfoRV_duplicate_coin : uniqueInfoRV (id : Bool → Bool) id id coinMeasure = 0 := by
  refine uniqueInfoRV_eq_zero_of_condMutualInfoRVReal_eq_zero
    measurable_id.aemeasurable measurable_id.aemeasurable measurable_id.aemeasurable ?_
  rw [condMutualInfoRVReal_eq_cond_sub measurable_id.aemeasurable
    measurable_id.aemeasurable measurable_id.aemeasurable]
  have h1 : condEntropyRVReal (id : Bool → Bool) id coinMeasure = 0 :=
    condEntropyRVReal_comp_self (g := id) (V := id) (P := coinMeasure)
      measurable_id measurable_id.aemeasurable
  have h2 : condEntropyRVReal (id : Bool → Bool) (fun ω ↦ (id ω, id ω)) coinMeasure = 0 :=
    condEntropyRVReal_comp_self (g := Prod.fst) (V := fun ω : Bool ↦ (id ω, id ω))
      (P := coinMeasure) measurable_fst (by fun_prop)
  linarith

/-- **Section 2.3 duplicate-feature benchmark (`CI = 0`)**: when $R_1 = R_2 = T$, synergistic
information vanishes. -/
theorem synergisticInfoRV_duplicate_coin :
    synergisticInfoRV (id : Bool → Bool) id id coinMeasure = 0 := by
  rw [synergisticInfoRV_def, uniqueInfoRV_duplicate_coin, sub_zero,
    condMutualInfoRVReal_eq_cond_sub measurable_id.aemeasurable
      measurable_id.aemeasurable measurable_id.aemeasurable]
  have h1 : condEntropyRVReal (id : Bool → Bool) id coinMeasure = 0 :=
    condEntropyRVReal_comp_self (g := id) (V := id) (P := coinMeasure)
      measurable_id measurable_id.aemeasurable
  have h2 : condEntropyRVReal (id : Bool → Bool) (fun ω ↦ (id ω, id ω)) coinMeasure = 0 :=
    condEntropyRVReal_comp_self (g := Prod.fst) (V := fun ω : Bool ↦ (id ω, id ω))
      (P := coinMeasure) measurable_fst (by fun_prop)
  linarith

/-- **Section 2.3 duplicate-feature benchmark (`SI = log 2`)**: when $R_1 = R_2 = T$ under a fair
coin, shared information equals the full entropy $\log 2$. -/
theorem sharedInfoRV_duplicate_coin :
    sharedInfoRV (id : Bool → Bool) id id coinMeasure = Real.log 2 := by
  rw [sharedInfoRV_def, uniqueInfoRV_duplicate_coin, sub_zero,
    mutualInfoRVReal_eq_sub_condEntropyRVReal measurable_id.aemeasurable measurable_id.aemeasurable]
  have h1 : condEntropyRVReal (id : Bool → Bool) id coinMeasure = 0 :=
    condEntropyRVReal_comp_self (g := id) (V := id) (P := coinMeasure)
      measurable_id measurable_id.aemeasurable
  have h2 : shannonEntropyRVReal (id : Bool → Bool) coinMeasure = Real.log 2 := by
    rw [shannonEntropyRVReal_def, Measure.map_id, shannonEntropyReal_coinMeasure]
  linarith

/-- **Section 2.3 duplicate-feature feature-selection benchmark**: under `coinPairMeasure` with
$A = \mathrm{fst}$ and duplicate features $X_0 = X_1 = Y = \mathrm{snd}$, $I(X_0; Y) = \log 2$ and
$SI(Y; X_0, X_1) = \log 2$, yet $v^{\mathrm{Acc}}(X_{\{0\}}) = v^{\mathrm{Acc}}(X_{\{1\}}) = 0$,
$v^{\mathrm{Acc}}(X_{\{0, 1\}}) = \log 2$, and each duplicate feature receives Shapley value
$\phi_0^{\mathrm{Acc}} = \phi_1^{\mathrm{Acc}} = \frac{1}{2}\log 2$. -/
theorem duplicateFeature_benchmark :
    let Y : Bool × Bool → Bool := Prod.snd
    let A : Bool × Bool → Bool := Prod.fst
    let X : Fin 2 → Bool × Bool → Bool := fun _ ↦ Prod.snd
    sharedInfoRV Y (X 0) (X 1) coinPairMeasure = Real.log 2 ∧
      mutualInfoRVReal (X 0) Y coinPairMeasure = Real.log 2 ∧
      accCoeff Y A X coinPairMeasure {0} = 0 ∧
      accCoeff Y A X coinPairMeasure {1} = 0 ∧
      accCoeff Y A X coinPairMeasure {0, 1} = Real.log 2 ∧
      shapleyValue (accCoeff Y A X coinPairMeasure) 0 = Real.log 2 / 2 ∧
      shapleyValue (accCoeff Y A X coinPairMeasure) 1 = Real.log 2 / 2 := by
  intro Y A X
  have hY : AEMeasurable Y coinPairMeasure := measurable_snd.aemeasurable
  have hA : AEMeasurable A coinPairMeasure := measurable_fst.aemeasurable
  have hX : ∀ i : Fin 2, AEMeasurable (X i) coinPairMeasure :=
    fun _ ↦ measurable_snd.aemeasurable
  have hUI0 : uniqueInfoRV Y (X 0) (X 1) coinPairMeasure = 0 :=
    uniqueInfoRV_eq_zero_of_condMutualInfoRVReal_eq_zero hY (hX 0) (hX 1)
      (condMutualInfoRVReal_comp_self_left (g := id) measurable_id (hX 1) (hX 0))
  have hSI : sharedInfoRV Y (X 0) (X 1) coinPairMeasure = Real.log 2 := by
    rw [sharedInfoRV_def, hUI0, sub_zero]
    exact mutualInfoRVReal_snd_snd_coinPairMeasure
  have hAcc0 : accCoeff Y A X coinPairMeasure {0} = 0 := by
    rw [accCoeff_def]
    let g : Bool × (∀ i : ({0}ᶜ : Finset (Fin 2)), Bool) → Bool := fun p ↦ p.2 ⟨1, by decide⟩
    have hcomp : Y = g ∘ fun ω ↦ (A ω, featureSubset X ({0}ᶜ) ω) := by
      ext ω; simp [Y, g, featureSubset_apply]; rfl
    rw [hcomp]
    exact condMutualInfoRVReal_comp_self_left Measurable.of_discrete
      (aemeasurable_featureSubset {0} hX) (hA.prodMk (aemeasurable_featureSubset {0}ᶜ hX))
  have hAcc1 : accCoeff Y A X coinPairMeasure {1} = 0 := by
    rw [accCoeff_def]
    let g : Bool × (∀ i : ({1}ᶜ : Finset (Fin 2)), Bool) → Bool := fun p ↦ p.2 ⟨0, by decide⟩
    have hcomp : Y = g ∘ fun ω ↦ (A ω, featureSubset X ({1}ᶜ) ω) := by
      ext ω; simp [Y, g, featureSubset_apply]; rfl
    rw [hcomp]
    exact condMutualInfoRVReal_comp_self_left Measurable.of_discrete
      (aemeasurable_featureSubset {1} hX) (hA.prodMk (aemeasurable_featureSubset {1}ᶜ hX))
  have hAcc01 : accCoeff Y A X coinPairMeasure {0, 1} = Real.log 2 := by
    have huniv : ({0, 1} : Finset (Fin 2)) = Finset.univ := by decide
    rw [huniv, accCoeff_eq_mutualInfo_sub hY hA hX Finset.univ]
    let Z : Bool × Bool → Bool × (∀ i : Fin 2, Bool) := fun ω ↦ (A ω, featureAll X ω)
    have hZ : AEMeasurable Z coinPairMeasure := hA.prodMk (aemeasurable_featureAll hX)
    let gZ : Bool × (∀ i : Fin 2, Bool) → Bool := fun p ↦ p.2 0
    have hgZ : Y = gZ ∘ Z := by ext ω; simp [Y, gZ, Z, featureAll_apply]; rfl
    have hMI1 : mutualInfoRVReal Y Z coinPairMeasure = Real.log 2 := by
      rw [mutualInfoRVReal_comp_self_right hZ Measurable.of_discrete hgZ,
        shannonEntropyRVReal_def, map_snd_coinPairMeasure, shannonEntropyReal_coinMeasure]
    let eEmpty : Bool × (∀ i : (Finset.univᶜ : Finset (Fin 2)), Bool) ≃ᵐ Bool :=
      { toFun := Prod.fst
        invFun := fun a ↦
          (a, fun i ↦ (Finset.notMem_empty i.1 (Finset.compl_univ (α := Fin 2) ▸ i.2)).elim)
        left_inv := fun ⟨a, _⟩ ↦ Prod.ext rfl
          (funext fun i ↦ (Finset.notMem_empty i.1 (Finset.compl_univ (α := Fin 2) ▸ i.2)).elim)
        right_inv := fun _ ↦ rfl
        measurable_toFun := measurable_fst
        measurable_invFun := Measurable.of_discrete }
    have hMI2 : mutualInfoRVReal Y (fun ω ↦ (A ω, featureSubset X Finset.univᶜ ω))
        coinPairMeasure = 0 := by
      have hcomp : A = eEmpty ∘ fun ω ↦ (A ω, featureSubset X Finset.univᶜ ω) := rfl
      rw [← mutualInfoRVReal_comp_equiv_right eEmpty hY
          (hA.prodMk (aemeasurable_featureSubset Finset.univᶜ hX)), ← hcomp,
        mutualInfoRVReal_comm hY hA]
      exact mutualInfoRVReal_fst_snd_coinPairMeasure
    rw [hMI1, hMI2, sub_zero]
  have hPhi0 : shapleyValue (accCoeff Y A X coinPairMeasure) 0 = Real.log 2 / 2 := by
    rw [shapleyValue_fin2_zero, hAcc0, hAcc1, hAcc01, accCoeff_empty hY hA hX]; ring
  have hPhi1 : shapleyValue (accCoeff Y A X coinPairMeasure) 1 = Real.log 2 / 2 := by
    rw [shapleyValue_fin2_one, hAcc0, hAcc1, hAcc01, accCoeff_empty hY hA hX]; ring
  exact ⟨hSI, mutualInfoRVReal_snd_snd_coinPairMeasure, hAcc0, hAcc1, hAcc01, hPhi0, hPhi1⟩

private lemma map_xor_fst_coinPairMeasure :
    coinPairMeasure.map (fun p : Bool × Bool ↦ (xor p.1 p.2, p.1)) = coinPairMeasure := by
  refine measure_ext_of_singleton fun ⟨y, x₁⟩ ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton (y, x₁)),
    show (fun p : Bool × Bool ↦ (xor p.1 p.2, p.1)) ⁻¹' {(y, x₁)} = {(x₁, xor x₁ y)} by
      ext ⟨a, b⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      cases a <;> cases b <;> cases y <;> cases x₁ <;> decide,
    coinPairMeasure_apply_singleton, coinPairMeasure_apply_singleton]

private lemma map_xor_snd_coinPairMeasure :
    coinPairMeasure.map (fun p : Bool × Bool ↦ (xor p.1 p.2, p.2)) = coinPairMeasure := by
  refine measure_ext_of_singleton fun ⟨y, x₂⟩ ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton (y, x₂)),
    show (fun p : Bool × Bool ↦ (xor p.1 p.2, p.2)) ⁻¹' {(y, x₂)} = {(xor y x₂, x₂)} by
      ext ⟨a, b⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      cases a <;> cases b <;> cases y <;> cases x₂ <;> decide,
    coinPairMeasure_apply_singleton, coinPairMeasure_apply_singleton]

private lemma map_xor_coinPairMeasure :
    coinPairMeasure.map (fun p : Bool × Bool ↦ xor p.1 p.2) = coinMeasure := by
  rw [show (fun p : Bool × Bool ↦ xor p.1 p.2) =
      Prod.fst ∘ fun p : Bool × Bool ↦ (xor p.1 p.2, p.1) from rfl,
    ← Measure.map_map measurable_fst Measurable.of_discrete, map_xor_fst_coinPairMeasure,
    map_fst_coinPairMeasure]

/-- Under `coinPairMeasure`, the XOR output $Y = X_1 \oplus X_2$ has zero mutual information with
$X_1$. -/
theorem mutualInfoRVReal_xor_fst_coinPair :
    mutualInfoRVReal (fun p : Bool × Bool ↦ xor p.1 p.2) Prod.fst coinPairMeasure = 0 := by
  rw [mutualInfoRVReal_def, mutualInfoRV_def, map_xor_fst_coinPairMeasure, coinPairMeasure_def,
    mutualInfo_prod, ENNReal.toReal_zero]

/-- Under `coinPairMeasure`, the XOR output $Y = X_1 \oplus X_2$ has zero mutual information with
$X_2$. -/
theorem mutualInfoRVReal_xor_snd_coinPair :
    mutualInfoRVReal (fun p : Bool × Bool ↦ xor p.1 p.2) Prod.snd coinPairMeasure = 0 := by
  rw [mutualInfoRVReal_def, mutualInfoRV_def, map_xor_snd_coinPairMeasure, coinPairMeasure_def,
    mutualInfo_prod, ENNReal.toReal_zero]

/-- **Section 2.3 XOR-synergy benchmark (`UI = 0`)**: for $Y = X_1 \oplus X_2$ under independent
fair coins, $UI(Y; X_1 \setminus X_2) = 0$. -/
theorem uniqueInfoRV_xor_coinPair :
    uniqueInfoRV (fun p : Bool × Bool ↦ xor p.1 p.2) Prod.fst Prod.snd coinPairMeasure = 0 :=
  le_antisymm ((uniqueInfoRV_le_mutualInfoRVReal Measurable.of_discrete.aemeasurable
      measurable_fst.aemeasurable measurable_snd.aemeasurable).trans_eq
      mutualInfoRVReal_xor_fst_coinPair)
    (uniqueInfoRV_nonneg _ _ _ _)

/-- **Section 2.3 XOR-synergy benchmark (`SI = 0`)**: for $Y = X_1 \oplus X_2$ under independent
fair coins, $SI(Y; X_1, X_2) = 0$. -/
theorem sharedInfoRV_xor_coinPair :
    sharedInfoRV (fun p : Bool × Bool ↦ xor p.1 p.2) Prod.fst Prod.snd coinPairMeasure = 0 := by
  rw [sharedInfoRV_def, mutualInfoRVReal_xor_fst_coinPair, uniqueInfoRV_xor_coinPair, sub_self]

/-- **Section 2.3 XOR-synergy benchmark (`CI = log 2`)**: for $Y = X_1 \oplus X_2$ under independent
fair coins, all $\log 2$ nats of information about $Y$ are purely synergistic. -/
theorem synergisticInfoRV_xor_coinPair :
    synergisticInfoRV (fun p : Bool × Bool ↦ xor p.1 p.2) Prod.fst Prod.snd coinPairMeasure =
      Real.log 2 := by
  rw [synergisticInfoRV_def, uniqueInfoRV_xor_coinPair, sub_zero,
    condMutualInfoRVReal_eq_cond_sub Measurable.of_discrete.aemeasurable
      measurable_fst.aemeasurable measurable_snd.aemeasurable]
  have h1 : condEntropyRVReal (fun p : Bool × Bool ↦ xor p.1 p.2) Prod.snd coinPairMeasure =
      Real.log 2 := by
    rw [condEntropyRVReal_def, map_xor_snd_coinPairMeasure, coinPairMeasure_def,
      condEntropyReal_prod, shannonEntropyReal_coinMeasure]
  have h2 : condEntropyRVReal (fun p : Bool × Bool ↦ xor p.1 p.2)
      (fun p : Bool × Bool ↦ (p.1, p.2)) coinPairMeasure = 0 :=
    condEntropyRVReal_comp_self (g := fun p : Bool × Bool ↦ xor p.1 p.2)
      (V := fun p : Bool × Bool ↦ (p.1, p.2)) (P := coinPairMeasure)
      Measurable.of_discrete (by fun_prop)
  linarith

private lemma mutualInfoRVReal_const_pair_compl_singleton {Ω : Type*} [MeasurableSpace Ω]
    {Y : Ω → Bool} {X : Fin 2 → Ω → Bool} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hX : ∀ i : Fin 2, AEMeasurable (X i) P)
    {i j : Fin 2} (hc : ({i}ᶜ : Finset (Fin 2)) = {j}) :
    mutualInfoRVReal Y (fun ω ↦ (false, featureSubset X ({i}ᶜ) ω)) P =
      mutualInfoRVReal Y (X j) P := by
  let g₁ : Bool → Bool × (∀ k : ({i}ᶜ : Finset (Fin 2)), Bool) := fun b ↦ (false, fun _ ↦ b)
  let g₂ : Bool × (∀ k : ({i}ᶜ : Finset (Fin 2)), Bool) → Bool :=
    fun p ↦ p.2 ⟨j, hc ▸ Finset.mem_singleton_self j⟩
  have h1 : (fun ω ↦ (false, featureSubset X ({i}ᶜ) ω)) = g₁ ∘ X j := by
    funext ω
    ext1
    · rfl
    · ext ⟨k, hk⟩
      have hkj : k = j := Finset.mem_singleton.1 (hc ▸ hk)
      subst hkj
      simp [g₁, featureSubset_apply]
  have h2 : X j = g₂ ∘ fun ω ↦ (false, featureSubset X ({i}ᶜ) ω) := by
    ext ω
    simp [g₂, featureSubset_apply]
  have hle1 : mutualInfoRVReal Y (fun ω ↦ (false, featureSubset X ({i}ᶜ) ω)) P ≤
      mutualInfoRVReal Y (X j) P := by
    rw [h1]
    exact mutualInfoRVReal_comp_right_le hY (hX j) Measurable.of_discrete
  have hle2 : mutualInfoRVReal Y (X j) P ≤
      mutualInfoRVReal Y (fun ω ↦ (false, featureSubset X ({i}ᶜ) ω)) P := by
    rw [h2]
    exact mutualInfoRVReal_comp_right_le hY
      (measurable_const.aemeasurable.prodMk (aemeasurable_featureSubset {i}ᶜ hX))
      Measurable.of_discrete
  exact le_antisymm hle1 hle2

/-- **Section 2.3 XOR-synergy feature-selection benchmark**: under `coinPairMeasure` with
$X_0 = \mathrm{fst}$, $X_1 = \mathrm{snd}$, $Y(\omega) = \omega_1 \oplus \omega_2$, and
$A(\omega) = \mathrm{false}$, both $I(X_0; Y) = 0$ and $UI(Y; X_0 \setminus X_1) = 0$ vanish,
whereas $CI(Y; X_0, X_1) = \log 2$, $v^{\mathrm{Acc}}(X_{\{0\}}) = \log 2 > 0$, and
$\phi_0^{\mathrm{Acc}} = \frac{1}{2}\log 2 > 0$. -/
theorem xorSynergy_benchmark :
    let Y : Bool × Bool → Bool := fun p ↦ xor p.1 p.2
    let A : Bool × Bool → Bool := fun _ ↦ false
    let X : Fin 2 → Bool × Bool → Bool := fun i p ↦ if i = 0 then p.1 else p.2
    uniqueInfoRV Y (X 0) (X 1) coinPairMeasure = 0 ∧
      sharedInfoRV Y (X 0) (X 1) coinPairMeasure = 0 ∧
      synergisticInfoRV Y (X 0) (X 1) coinPairMeasure = Real.log 2 ∧
      mutualInfoRVReal (X 0) Y coinPairMeasure = 0 ∧
      accCoeff Y A X coinPairMeasure {0} = Real.log 2 ∧
      0 < accCoeff Y A X coinPairMeasure {0} ∧
      accCoeff Y A X coinPairMeasure {1} = Real.log 2 ∧
      accCoeff Y A X coinPairMeasure {0, 1} = Real.log 2 ∧
      shapleyValue (accCoeff Y A X coinPairMeasure) 0 = Real.log 2 / 2 ∧
      0 < shapleyValue (accCoeff Y A X coinPairMeasure) 0 := by
  intro Y A X
  have hY : AEMeasurable Y coinPairMeasure := Measurable.of_discrete.aemeasurable
  have hA : AEMeasurable A coinPairMeasure := measurable_const.aemeasurable
  have hX : ∀ i : Fin 2, AEMeasurable (X i) coinPairMeasure :=
    fun _ ↦ Measurable.of_discrete.aemeasurable
  have hMI_0Y : mutualInfoRVReal (X 0) Y coinPairMeasure = 0 := by
    rw [show X 0 = Prod.fst from rfl, mutualInfoRVReal_comm measurable_fst.aemeasurable hY]
    exact mutualInfoRVReal_xor_fst_coinPair
  let Z : Bool × Bool → Bool × (∀ i : Fin 2, Bool) := fun ω ↦ (A ω, featureAll X ω)
  have hZ : AEMeasurable Z coinPairMeasure := hA.prodMk (aemeasurable_featureAll hX)
  let gZ : Bool × (∀ i : Fin 2, Bool) → Bool := fun p ↦ xor (p.2 0) (p.2 1)
  have hgZ : Y = gZ ∘ Z := by ext ⟨a, b⟩; simp [Y, gZ, Z, featureAll_apply, X]
  have hMI_all : mutualInfoRVReal Y Z coinPairMeasure = Real.log 2 := by
    rw [mutualInfoRVReal_comp_self_right hZ Measurable.of_discrete hgZ,
      shannonEntropyRVReal_def, map_xor_coinPairMeasure, shannonEntropyReal_coinMeasure]
  have hAcc0 : accCoeff Y A X coinPairMeasure {0} = Real.log 2 := by
    rw [accCoeff_eq_mutualInfo_sub hY hA hX {0},
      mutualInfoRVReal_const_pair_compl_singleton hY hX (by decide : ({0}ᶜ : Finset (Fin 2)) = {1}),
      show X 1 = Prod.snd from rfl, mutualInfoRVReal_xor_snd_coinPair, hMI_all, sub_zero]
  have hAcc1 : accCoeff Y A X coinPairMeasure {1} = Real.log 2 := by
    rw [accCoeff_eq_mutualInfo_sub hY hA hX {1},
      mutualInfoRVReal_const_pair_compl_singleton hY hX (by decide : ({1}ᶜ : Finset (Fin 2)) = {0}),
      show X 0 = Prod.fst from rfl, mutualInfoRVReal_xor_fst_coinPair, hMI_all, sub_zero]
  have hAcc01 : accCoeff Y A X coinPairMeasure {0, 1} = Real.log 2 := by
    have huniv : ({0, 1} : Finset (Fin 2)) = Finset.univ := by decide
    rw [huniv, accCoeff_eq_mutualInfo_sub hY hA hX Finset.univ]
    have hconst : (fun ω ↦ (A ω, featureSubset X Finset.univᶜ ω)) =
        fun _ : Bool × Bool ↦ (false, fun i : (Finset.univᶜ : Finset (Fin 2)) ↦
          (Finset.notMem_empty i.1 (Finset.compl_univ (α := Fin 2) ▸ i.2)).elim) := by
      funext ω
      ext1
      · rfl
      · ext i
        exact (Finset.notMem_empty i.1 (Finset.compl_univ (α := Fin 2) ▸ i.2)).elim
    have hMI_c : mutualInfoRVReal Y (fun ω ↦ (A ω, featureSubset X Finset.univᶜ ω))
        coinPairMeasure = 0 := by
      rw [mutualInfoRVReal_eq_sub_condEntropyRVReal hY
          (hA.prodMk (aemeasurable_featureSubset Finset.univᶜ hX)),
        hconst, condEntropyRVReal_const_right _ hY, sub_self]
    rw [hMI_all, hMI_c, sub_zero]
  have hPhi0 : shapleyValue (accCoeff Y A X coinPairMeasure) 0 = Real.log 2 / 2 := by
    rw [shapleyValue_fin2_zero, hAcc0, hAcc1, hAcc01, accCoeff_empty hY hA hX]; ring
  have hPhi0_pos : 0 < shapleyValue (accCoeff Y A X coinPairMeasure) 0 := by
    rw [hPhi0]; exact div_pos (Real.log_pos one_lt_two) two_pos
  exact ⟨uniqueInfoRV_xor_coinPair, sharedInfoRV_xor_coinPair, synergisticInfoRV_xor_coinPair,
    hMI_0Y, hAcc0, hAcc0 ▸ Real.log_pos one_lt_two, hAcc1, hAcc01, hPhi0, hPhi0_pos⟩

end Section23Benchmarks

/-! ### Section 2.4 Candidate-Measure Counterexamples -/

section CandidateMeasureCounterexamples

/-- **Section 2.4 counterexample: $I(X_S; A)$ violates $Y$-independence**.
Under `coinPairMeasure` on `Bool × Bool`, let $A = X_0 = \mathrm{fst}$ and $Y = \mathrm{snd}$. Then
$X_{\{0\}} \perp Y$ holds and $v^D(X_{\{0\}}) = 0$, whereas $I(X_{\{0\}}; A) = \log 2 > 0$. -/
theorem mutualInfo_violates_label_indep_coinPair :
    let Y : Bool × Bool → Bool := Prod.snd
    let A : Bool × Bool → Bool := Prod.fst
    let X : Fin 1 → Bool × Bool → Bool := fun _ ↦ Prod.fst
    featureSubset X {0} ⟂ᵢ[coinPairMeasure] Y ∧
      mutualInfoRVReal (featureSubset X {0}) A coinPairMeasure = Real.log 2 ∧
      0 < mutualInfoRVReal (featureSubset X {0}) A coinPairMeasure ∧
      discrimCoeff Y A X coinPairMeasure {0} = 0 := by
  intro Y A X
  have hX : ∀ i : Fin 1, AEMeasurable (X i) coinPairMeasure := fun _ ↦ measurable_fst.aemeasurable
  have hMI_Y : mutualInfoRVReal (featureSubset X {0}) Y coinPairMeasure = 0 := by
    rw [mutualInfoRVReal_featureSubset_singleton_left hX measurable_snd.aemeasurable 0]
    exact mutualInfoRVReal_fst_snd_coinPairMeasure
  have hind_Y : featureSubset X {0} ⟂ᵢ[coinPairMeasure] Y :=
    (mutualInfoRVReal_eq_zero_iff_indepFun (aemeasurable_featureSubset {0} hX)
      measurable_snd.aemeasurable).1 hMI_Y
  have hMI_A : mutualInfoRVReal (featureSubset X {0}) A coinPairMeasure = Real.log 2 := by
    rw [mutualInfoRVReal_featureSubset_singleton_left hX measurable_fst.aemeasurable 0]
    exact mutualInfoRVReal_fst_fst_coinPairMeasure
  exact ⟨hind_Y, hMI_A, hMI_A ▸ Real.log_pos one_lt_two,
    discrimCoeff_eq_zero_of_indepFun_label measurable_snd.aemeasurable
      measurable_fst.aemeasurable hX hind_Y⟩

/-- **Section 2.4 counterexample: $I(X_S; A)$ violates $AY$-independence**.
Under `coinMeasure` on `Bool`, let $A = Y = X_0 = \mathrm{id}$. Then $I(X_{\{0\}}; A \mid Y) = 0$
and $v^D(X_{\{0\}}) = 0$, whereas $I(X_{\{0\}}; A) = \log 2 > 0$. -/
theorem mutualInfo_violates_cond_indep_coin :
    let Y : Bool → Bool := id
    let A : Bool → Bool := id
    let X : Fin 1 → Bool → Bool := fun _ ↦ id
    condMutualInfoRVReal (featureSubset X {0}) A Y coinMeasure = 0 ∧
      mutualInfoRVReal (featureSubset X {0}) A coinMeasure = Real.log 2 ∧
      0 < mutualInfoRVReal (featureSubset X {0}) A coinMeasure ∧
      discrimCoeff Y A X coinMeasure {0} = 0 := by
  intro Y A X
  have hX : ∀ i : Fin 1, AEMeasurable (X i) coinMeasure := fun _ ↦ measurable_id.aemeasurable
  have hCMI : condMutualInfoRVReal (featureSubset X {0}) A Y coinMeasure = 0 := by
    rw [condMutualInfoRVReal_featureSubset_singleton_left hX measurable_id.aemeasurable
      measurable_id.aemeasurable 0]
    exact condMutualInfoRVReal_comp_self_left (g := id) measurable_id
      measurable_id.aemeasurable measurable_id.aemeasurable
  have hMI : mutualInfoRVReal (featureSubset X {0}) A coinMeasure = Real.log 2 := by
    rw [mutualInfoRVReal_featureSubset_singleton_left hX measurable_id.aemeasurable 0]
    exact mutualInfoRVReal_id_coinMeasure
  exact ⟨hCMI, hMI, hMI ▸ Real.log_pos one_lt_two,
    discrimCoeff_eq_zero_of_condMutualInfoRVReal_eq_zero hCMI⟩

/-- **Section 2.4 counterexample: $I(X_S; A \mid Y)$ violates both $Y$-independence and
$A$-independence**.
Under `coinPairMeasure` on `Bool × Bool`, let $A = \mathrm{fst}$, $X_0 = \mathrm{snd}$, and the XOR
collider $Y(\omega) = \omega.1 \oplus \omega.2$. Then both $X_{\{0\}} \perp Y$ and $X_{\{0\}} \perp
A$ hold and $v^D(X_{\{0\}}) = 0$, whereas $I(X_{\{0\}}; A \mid Y) = \log 2 > 0$. -/
theorem condMutualInfo_violates_label_and_prot_indep_coinPair :
    let Y : Bool × Bool → Bool := fun p ↦ xor p.1 p.2
    let A : Bool × Bool → Bool := Prod.fst
    let X : Fin 1 → Bool × Bool → Bool := fun _ ↦ Prod.snd
    featureSubset X {0} ⟂ᵢ[coinPairMeasure] Y ∧
      featureSubset X {0} ⟂ᵢ[coinPairMeasure] A ∧
      condMutualInfoRVReal (featureSubset X {0}) A Y coinPairMeasure = Real.log 2 ∧
      0 < condMutualInfoRVReal (featureSubset X {0}) A Y coinPairMeasure ∧
      discrimCoeff Y A X coinPairMeasure {0} = 0 := by
  intro Y A X
  have hY : AEMeasurable Y coinPairMeasure := Measurable.of_discrete.aemeasurable
  have hA : AEMeasurable A coinPairMeasure := measurable_fst.aemeasurable
  have hX : ∀ i : Fin 1, AEMeasurable (X i) coinPairMeasure := fun _ ↦ measurable_snd.aemeasurable
  have hMI_Y : mutualInfoRVReal (featureSubset X {0}) Y coinPairMeasure = 0 := by
    rw [mutualInfoRVReal_featureSubset_singleton_left hX hY 0,
      mutualInfoRVReal_comm measurable_snd.aemeasurable hY]
    exact mutualInfoRVReal_xor_snd_coinPair
  have hind_Y : featureSubset X {0} ⟂ᵢ[coinPairMeasure] Y :=
    (mutualInfoRVReal_eq_zero_iff_indepFun (aemeasurable_featureSubset {0} hX) hY).1 hMI_Y
  have hMI_A : mutualInfoRVReal (featureSubset X {0}) A coinPairMeasure = 0 := by
    rw [mutualInfoRVReal_featureSubset_singleton_left hX hA 0,
      mutualInfoRVReal_comm measurable_snd.aemeasurable hA]
    exact mutualInfoRVReal_fst_snd_coinPairMeasure
  have hind_A : featureSubset X {0} ⟂ᵢ[coinPairMeasure] A :=
    (mutualInfoRVReal_eq_zero_iff_indepFun (aemeasurable_featureSubset {0} hX) hA).1 hMI_A
  have hCMI : condMutualInfoRVReal (featureSubset X {0}) A Y coinPairMeasure = Real.log 2 := by
    rw [condMutualInfoRVReal_featureSubset_singleton_left hX hA hY 0,
      condMutualInfoRVReal_comm measurable_snd.aemeasurable hA hY]
    have h1 := synergisticInfoRV_xor_coinPair
    rw [synergisticInfoRV_def, uniqueInfoRV_xor_coinPair, sub_zero] at h1
    have h6 : mutualInfoRVReal A Y coinPairMeasure = 0 := by
      rw [mutualInfoRVReal_comm hA hY]; exact mutualInfoRVReal_xor_fst_coinPair
    have h7 : condEntropyRVReal A (fun ω : Bool × Bool ↦ (ω.2, Y ω)) coinPairMeasure = 0 := by
      have hfn : A = (fun q : Bool × Bool ↦ xor q.1 q.2) ∘ (fun ω : Bool × Bool ↦ (ω.2, Y ω)) := by
        ext ⟨a, b⟩; cases a <;> cases b <;> rfl
      rw [hfn]
      exact condEntropyRVReal_comp_self Measurable.of_discrete
        (measurable_snd.aemeasurable.prodMk hY)
    have h8 : shannonEntropyRVReal A coinPairMeasure = Real.log 2 := by
      rw [shannonEntropyRVReal_def, map_fst_coinPairMeasure, shannonEntropyReal_coinMeasure]
    linarith [condMutualInfoRVReal_eq_cond_sub hY hA measurable_snd.aemeasurable,
      condMutualInfoRVReal_eq_cond_sub hA measurable_snd.aemeasurable hY,
      mutualInfoRVReal_eq_sub_condEntropyRVReal hY measurable_snd.aemeasurable,
      mutualInfoRVReal_eq_sub_condEntropyRVReal hA hY, mutualInfoRVReal_xor_snd_coinPair]
  exact ⟨hind_Y, hind_A, hCMI, hCMI ▸ Real.log_pos one_lt_two,
    discrimCoeff_eq_zero_of_indepFun_label hY hA hX hind_Y⟩

end CandidateMeasureCounterexamples

/-! ### Section 4.1 Figure 3 (`synthetic.pdf`) 5-Feature Causal DAG and Faithful Model -/

section Figure3CausalDAG

/-- Exact 5-feature, 10-edge causal DAG of Figure 3 (`synthetic.pdf`, Section 4.1), where
indices `0, 1, 2, 3, 4` correspond to $X_1, X_2, X_3, X_4, X_5$. -/
def figure3DAG : Digraph (CausalNode (Fin 5)) where
  Adj u v :=
    (u = .prot ∧ v = .feature 0) ∨ (u = .prot ∧ v = .feature 4) ∨
    (u = .feature 0 ∧ v = .feature 1) ∨ (u = .feature 0 ∧ v = .feature 2) ∨
    (u = .feature 0 ∧ v = .feature 4) ∨ (u = .feature 1 ∧ v = .feature 2) ∨
    (u = .feature 3 ∧ v = .feature 2) ∨ (u = .feature 3 ∧ v = .label) ∨
    (u = .feature 2 ∧ v = .label) ∨ (u = .feature 4 ∧ v = .label)

/-- Adjacency characterization for `figure3DAG`. -/
theorem figure3DAG_adj_iff (u v : CausalNode (Fin 5)) :
    figure3DAG.Adj u v ↔
      (u = .prot ∧ v = .feature 0) ∨ (u = .prot ∧ v = .feature 4) ∨
      (u = .feature 0 ∧ v = .feature 1) ∨ (u = .feature 0 ∧ v = .feature 2) ∨
      (u = .feature 0 ∧ v = .feature 4) ∨ (u = .feature 1 ∧ v = .feature 2) ∨
      (u = .feature 3 ∧ v = .feature 2) ∨ (u = .feature 3 ∧ v = .label) ∨
      (u = .feature 2 ∧ v = .label) ∨ (u = .feature 4 ∧ v = .label) := by
  rw [figure3DAG]

private instance instDecidableRelFigure3DAGAdj : DecidableRel figure3DAG.Adj :=
  fun u v ↦ decidable_of_iff' _ (figure3DAG_adj_iff u v)

private def figure3Rank : CausalNode (Fin 5) → ℕ
  | .prot => 0
  | .feature 3 => 1
  | .feature 0 => 2
  | .feature 1 => 3
  | .feature 4 => 4
  | .feature 2 => 5
  | .label => 6

private lemma figure3Rank_lt_of_adj :
    ∀ u v : CausalNode (Fin 5), figure3DAG.Adj u v → figure3Rank u < figure3Rank v := by
  decide

private lemma figure3Rank_lt_of_transGen {u v : CausalNode (Fin 5)}
    (h : Relation.TransGen figure3DAG.Adj u v) : figure3Rank u < figure3Rank v := by
  induction h with
  | single h1 => exact figure3Rank_lt_of_adj _ _ h1
  | tail _ h2 ih => exact ih.trans (figure3Rank_lt_of_adj _ _ h2)

/-- `figure3DAG` is a valid fairness causal DAG (`IsFairnessCausalGraph`). -/
theorem isFairnessCausalGraph_figure3DAG : IsFairnessCausalGraph figure3DAG where
  acyclic := by
    rw [Digraph.isAcyclic_iff]
    intro v hv
    exact (figure3Rank_lt_of_transGen hv).false
  no_parent_prot := by decide
  no_direct_prot_label := by decide
  label_sink := by decide

/-- In Figure 3, $\{.prot\} \cup \mathrm{featureNodeSet}(\{0, 1\}^c)$ d-separates `.label` from
$\mathrm{featureNodeSet}(\{0, 1\})$ ($X_1, X_2$ have no direct edge to $Y$). -/
theorem dSeparated_figure3DAG_label_nonParents :
    figure3DAG.DSeparated {.label} (featureNodeSet {0, 1})
      ({.prot} ∪ featureNodeSet ({0, 1}ᶜ : Finset (Fin 5))) :=
  (isFairnessCausalGraph_figure3DAG.dSeparated_label_featureNodeSet_prot_compl_iff {0, 1}).mpr
    (by decide)

/-- In Figure 3, $\mathrm{featureNodeSet}(\{0, 1\}^c)$ d-separates `.label` from
$\mathrm{featureNodeSet}(\{0, 1\})$. -/
theorem dSeparated_figure3DAG_label_nonParents_compl :
    figure3DAG.DSeparated {.label} (featureNodeSet {0, 1})
      (featureNodeSet ({0, 1}ᶜ : Finset (Fin 5))) :=
  (isFairnessCausalGraph_figure3DAG.dSeparated_label_featureNodeSet_compl_iff {0, 1}).mpr
    (by decide)

/-- In Figure 3, $\{X_1, X_5\}$ (`featureNodeSet {0, 4}`) d-separates $A$ from $\{Y\} \cup
\{X_2, X_3, X_4\}$. -/
theorem dSeparated_figure3DAG_prot_children :
    figure3DAG.DSeparated {.prot} ({.label} ∪ featureNodeSet ({0, 4}ᶜ : Finset (Fin 5)))
      (featureNodeSet {0, 4}) :=
  (isFairnessCausalGraph_figure3DAG.dSeparated_prot_compl_iff {0, 4}).mpr ⟨by decide, by decide⟩

/-- In Figure 3, $\{X_1, X_5\}$ (`featureNodeSet {0, 4}`) d-separates $Y$ from $A$. -/
theorem dSeparated_figure3DAG_label_prot :
    figure3DAG.DSeparated {.label} {.prot} (featureNodeSet {0, 4}) :=
  dSeparated_label_prot_of_dSeparated_prot_compl dSeparated_figure3DAG_prot_children

/-- **Existence of a strictly positive faithful Bayesian network on Figure 3**: there exists a
strictly positive CPT family $K$ on `figure3DAG` whose Bayesian joint distribution $P$ is faithful
to `figure3DAG` and jointly realizes Theorems 1 and 2:
- $v^{\mathrm{Acc}}(X_S) = 0 \iff S \cap \{2, 3, 4\} = \emptyset$ (so
  $v^{\mathrm{Acc}}(X_{\{0, 1\}}) = 0$ while $v^{\mathrm{Acc}}(X_{\{k\}}) > 0$ and
  $\phi_k^{\mathrm{Acc}} > 0$ for $k \in \{2, 3, 4\}$);
- $\{0, 4\}$ is path-discriminatory, $K'$ is directly connected path-discriminatory iff $\{0, 4\}
  \subseteq K'$, and $v^D(X_S) \le v^D(X_{\{0, 4\}})$ for every $S \subseteq \mathrm{Fin}\ 5$. -/
theorem exists_faithful_figure3_model :
    ∃ (K : ∀ v : CausalNode (Fin 5), (figure3DAG.inNeighborSet v → Bool) → Bool → ℝ)
      (_ : IsCondProbTableFamily (α := fun _ ↦ Bool) figure3DAG K)
      (hp : IsProbDist (bayesianJointDist (α := fun _ ↦ Bool) figure3DAG K)),
      let P := hp.toPMF.toMeasure
      (∀ v u a, 0 < K v u a) ∧
      IsFaithfulBayesianNetwork figure3DAG (bayesianJointDist (α := fun _ ↦ Bool) figure3DAG K)
        hp ∧
      (∀ S : Finset (Fin 5),
        accCoeff causalLabel causalProt causalFeature P S = 0 ↔ Disjoint S {2, 3, 4}) ∧
      accCoeff causalLabel causalProt causalFeature P {0, 1} = 0 ∧
      0 < accCoeff causalLabel causalProt causalFeature P {2} ∧
      0 < accCoeff causalLabel causalProt causalFeature P {3} ∧
      0 < accCoeff causalLabel causalProt causalFeature P {4} ∧
      0 < shapleyValue (accCoeff causalLabel causalProt causalFeature P) 2 ∧
      0 < shapleyValue (accCoeff causalLabel causalProt causalFeature P) 3 ∧
      0 < shapleyValue (accCoeff causalLabel causalProt causalFeature P) 4 ∧
      IsPathDiscriminatory causalLabel causalProt causalFeature P {0, 4} ∧
      (∀ K' : Finset (Fin 5),
        IsDirectlyConnectedPathDiscriminatory causalLabel causalProt causalFeature P K' ↔
          {0, 4} ⊆ K') ∧
      (∀ S : Finset (Fin 5),
        discrimCoeff causalLabel causalProt causalFeature P S ≤
          discrimCoeff causalLabel causalProt causalFeature P {0, 4}) := by
  obtain ⟨K, hK, hpos, hf⟩ := exists_isFaithfulBayesianNetwork (V := CausalNode (Fin 5))
    (α := fun _ ↦ Bool) (fun _ ↦ by simp) isFairnessCausalGraph_figure3DAG.acyclic
  refine ⟨K, hK, isProbDist_bayesianJointDist isFairnessCausalGraph_figure3DAG.acyclic hK,
    hpos, hf, ?_⟩
  set hp : IsProbDist (bayesianJointDist (α := fun _ ↦ Bool) figure3DAG K) :=
    isProbDist_bayesianJointDist isFairnessCausalGraph_figure3DAG.acyclic hK
  set P := hp.toPMF.toMeasure
  have _ : IsProbabilityMeasure P := PMF.toMeasure.isProbabilityMeasure _
  have hY : AEMeasurable (causalLabel (α := fun _ : CausalNode (Fin 5) ↦ Bool)) P :=
    measurable_causalLabel.aemeasurable
  have hA : AEMeasurable (causalProt (α := fun _ : CausalNode (Fin 5) ↦ Bool)) P :=
    measurable_causalProt.aemeasurable
  have hX : ∀ i : Fin 5, AEMeasurable (causalFeature (α :=
    fun _ : CausalNode (Fin 5) ↦ Bool) i) P :=
    fun i ↦ (measurable_causalFeature i).aemeasurable
  have hAccIff : ∀ S : Finset (Fin 5),
      accCoeff causalLabel causalProt causalFeature P S = 0 ↔ Disjoint S {2, 3, 4} := by
    intro S
    rw [accCoeff_causal_eq_zero_iff_no_parent isFairnessCausalGraph_figure3DAG hf S]
    decide +revert
  have hAcc01 : accCoeff causalLabel causalProt causalFeature P {0, 1} = 0 :=
    (hAccIff {0, 1}).mpr (by decide)
  have hAcc2 : 0 < accCoeff causalLabel causalProt causalFeature P {2} :=
    lt_of_le_of_ne (accCoeff_nonneg hY hA hX {2}) (Ne.symm (mt (hAccIff {2}).mp (by decide)))
  have hAcc3 : 0 < accCoeff causalLabel causalProt causalFeature P {3} :=
    lt_of_le_of_ne (accCoeff_nonneg hY hA hX {3}) (Ne.symm (mt (hAccIff {3}).mp (by decide)))
  have hAcc4 : 0 < accCoeff causalLabel causalProt causalFeature P {4} :=
    lt_of_le_of_ne (accCoeff_nonneg hY hA hX {4}) (Ne.symm (mt (hAccIff {4}).mp (by decide)))
  have hMono : Monotone (accCoeff causalLabel causalProt causalFeature P) :=
    monotone_accCoeff hY hA hX
  have hEmpty : accCoeff causalLabel causalProt causalFeature P ∅ = 0 := accCoeff_empty hY hA hX
  have hPhi2 : 0 < shapleyValue (accCoeff causalLabel causalProt causalFeature P) 2 :=
    shapleyValue_pos_of_singleton_pos hMono hEmpty hAcc2
  have hPhi3 : 0 < shapleyValue (accCoeff causalLabel causalProt causalFeature P) 3 :=
    shapleyValue_pos_of_singleton_pos hMono hEmpty hAcc3
  have hPhi4 : 0 < shapleyValue (accCoeff causalLabel causalProt causalFeature P) 4 :=
    shapleyValue_pos_of_singleton_pos hMono hEmpty hAcc4
  have hPD : IsPathDiscriminatory causalLabel causalProt causalFeature P {0, 4} :=
    isPathDiscriminatory_causal_of_dSeparated hf.isDirectedGlobalMarkov
      dSeparated_figure3DAG_label_prot
  have hDC : ∀ K' : Finset (Fin 5),
      IsDirectlyConnectedPathDiscriminatory causalLabel causalProt causalFeature P K' ↔
        {0, 4} ⊆ K' := by
    intro K'
    rw [isDirectlyConnectedPathDiscriminatory_causal_iff_children_spouses
      isFairnessCausalGraph_figure3DAG hf K']
    decide +revert
  have hMax : ∀ S : Finset (Fin 5),
      discrimCoeff causalLabel causalProt causalFeature P S ≤
        discrimCoeff causalLabel causalProt causalFeature P {0, 4} :=
    fun S ↦ discrimCoeff_causal_le_of_children_spouses isFairnessCausalGraph_figure3DAG
      hf.isDirectedGlobalMarkov (by decide) (by decide) S
  exact ⟨hAccIff, hAcc01, hAcc2, hAcc3, hAcc4, hPhi2, hPhi3, hPhi4, hPD, hDC, hMax⟩

end Figure3CausalDAG

/-! ### Two-Feature Causal Chain Benchmark ($A \to X_0 \to X_1 \to Y$) -/

section CausalChainBenchmarks

/-- Two-feature causal chain DAG $A \to X_0 \to X_1 \to Y$ on `CausalNode (Fin 2)`. -/
def chainDAG : Digraph (CausalNode (Fin 2)) where
  Adj u v :=
    (u = .prot ∧ v = .feature 0) ∨
    (u = .feature 0 ∧ v = .feature 1) ∨
    (u = .feature 1 ∧ v = .label)

/-- Adjacency characterization for `chainDAG`. -/
theorem chainDAG_adj_iff (u v : CausalNode (Fin 2)) :
    chainDAG.Adj u v ↔
      (u = .prot ∧ v = .feature 0) ∨
      (u = .feature 0 ∧ v = .feature 1) ∨
      (u = .feature 1 ∧ v = .label) := by
  rw [chainDAG]

private instance instDecidableRelChainDAGAdj : DecidableRel chainDAG.Adj :=
  fun u v ↦ decidable_of_iff' _ (chainDAG_adj_iff u v)

private def chainRank : CausalNode (Fin 2) → ℕ
  | .prot => 0
  | .feature 0 => 1
  | .feature 1 => 2
  | .label => 3

private lemma chainRank_lt_of_adj :
    ∀ u v : CausalNode (Fin 2), chainDAG.Adj u v → chainRank u < chainRank v := by
  decide

private lemma chainRank_lt_of_transGen {u v : CausalNode (Fin 2)}
    (h : Relation.TransGen chainDAG.Adj u v) : chainRank u < chainRank v := by
  induction h with
  | single h1 => exact chainRank_lt_of_adj _ _ h1
  | tail _ h2 ih => exact ih.trans (chainRank_lt_of_adj _ _ h2)

/-- `chainDAG` is a valid fairness causal DAG (`IsFairnessCausalGraph`). -/
theorem isFairnessCausalGraph_chainDAG : IsFairnessCausalGraph chainDAG where
  acyclic := by
    rw [Digraph.isAcyclic_iff]
    intro v hv
    exact (chainRank_lt_of_transGen hv).false
  no_parent_prot := by decide
  no_direct_prot_label := by decide
  label_sink := by decide

/-- In `chainDAG`, `.feature 0` is the single child of `.prot` with no spouses, so `{.feature 0}`
d-separates `.prot` from `{.label} ∪ featureNodeSet {0}ᶜ`. -/
theorem dSeparated_chainDAG_prot_zero :
    chainDAG.DSeparated {.prot} ({.label} ∪ featureNodeSet ({0}ᶜ : Finset (Fin 2)))
      (featureNodeSet {0}) :=
  isFairnessCausalGraph_chainDAG.dSeparated_prot_singleChild (by decide) (by decide)

/-- In `chainDAG`, `.feature 1` is the single parent of `.label`, so `{.feature 1}` d-separates
`.label` from `{.prot} ∪ featureNodeSet {1}ᶜ`. -/
theorem dSeparated_chainDAG_label_one :
    chainDAG.DSeparated {.label} ({.prot} ∪ featureNodeSet ({1}ᶜ : Finset (Fin 2)))
      (featureNodeSet {1}) :=
  isFairnessCausalGraph_chainDAG.dSeparated_label_singleParent (by decide)

/-- **Faithful causal chain benchmark**: on $A \to X_0 \to X_1 \to Y$, there exists a strictly
positive faithful Bayesian network jointly realizing Theorems 1–2 and Corollaries 1–3:
- $v^{\mathrm{Acc}}(X_{\{0\}}) = 0 < v^{\mathrm{Acc}}(X_{\{1\}})$ and $0 \le
  \phi_0^{\mathrm{Acc}} < \phi_1^{\mathrm{Acc}}$;
- $\{0\}$ is directly connected path-discriminatory, $v^D(X_S) \le v^D(X_{\{0\}})$ for all $S$,
  and $0 \le \phi_1^D \le \phi_0^D$. -/
theorem exists_faithful_chain_model :
    ∃ (K : ∀ v : CausalNode (Fin 2), (chainDAG.inNeighborSet v → Bool) → Bool → ℝ)
      (_ : IsCondProbTableFamily (α := fun _ ↦ Bool) chainDAG K)
      (hp : IsProbDist (bayesianJointDist (α := fun _ ↦ Bool) chainDAG K)),
      let P := hp.toPMF.toMeasure
      (∀ v u a, 0 < K v u a) ∧
      IsFaithfulBayesianNetwork chainDAG (bayesianJointDist (α := fun _ ↦ Bool) chainDAG K) hp ∧
      accCoeff causalLabel causalProt causalFeature P {0} = 0 ∧
      0 < accCoeff causalLabel causalProt causalFeature P {1} ∧
      0 ≤ shapleyValue (accCoeff causalLabel causalProt causalFeature P) 0 ∧
      0 < shapleyValue (accCoeff causalLabel causalProt causalFeature P) 1 ∧
      shapleyValue (accCoeff causalLabel causalProt causalFeature P) 0 <
        shapleyValue (accCoeff causalLabel causalProt causalFeature P) 1 ∧
      IsDirectlyConnectedPathDiscriminatory causalLabel causalProt causalFeature P {0} ∧
      (∀ S : Finset (Fin 2),
        discrimCoeff causalLabel causalProt causalFeature P S ≤
          discrimCoeff causalLabel causalProt causalFeature P {0}) ∧
      0 ≤ shapleyValue (discrimCoeff causalLabel causalProt causalFeature P) 1 ∧
      shapleyValue (discrimCoeff causalLabel causalProt causalFeature P) 1 ≤
        shapleyValue (discrimCoeff causalLabel causalProt causalFeature P) 0 := by
  obtain ⟨K, hK, hpos, hf⟩ := exists_isFaithfulBayesianNetwork (V := CausalNode (Fin 2))
    (α := fun _ ↦ Bool) (fun _ ↦ by simp) isFairnessCausalGraph_chainDAG.acyclic
  refine ⟨K, hK, isProbDist_bayesianJointDist isFairnessCausalGraph_chainDAG.acyclic hK,
    hpos, hf, ?_⟩
  set hp : IsProbDist (bayesianJointDist (α := fun _ ↦ Bool) chainDAG K) :=
    isProbDist_bayesianJointDist isFairnessCausalGraph_chainDAG.acyclic hK
  set P := hp.toPMF.toMeasure
  have _ : IsProbabilityMeasure P := PMF.toMeasure.isProbabilityMeasure _
  have hY : AEMeasurable (causalLabel (α := fun _ : CausalNode (Fin 2) ↦ Bool)) P :=
    measurable_causalLabel.aemeasurable
  have hA : AEMeasurable (causalProt (α := fun _ : CausalNode (Fin 2) ↦ Bool)) P :=
    measurable_causalProt.aemeasurable
  have hX : ∀ i : Fin 2, AEMeasurable (causalFeature (α :=
    fun _ : CausalNode (Fin 2) ↦ Bool) i) P :=
    fun i ↦ (measurable_causalFeature i).aemeasurable
  have hAcc0 : accCoeff causalLabel causalProt causalFeature P {0} = 0 :=
    (accCoeff_causal_eq_zero_iff_no_parent isFairnessCausalGraph_chainDAG hf {0}).mpr (by decide)
  have hAcc1 : 0 < accCoeff causalLabel causalProt causalFeature P {1} := by
    refine lt_of_le_of_ne (accCoeff_nonneg hY hA hX {1}) (Ne.symm ?_)
    intro h0
    have hadj := (accCoeff_causal_eq_zero_iff_no_parent isFairnessCausalGraph_chainDAG hf {1}).mp
      h0 1 (Finset.mem_singleton_self 1)
    exact hadj (by decide)
  have hMonoAcc : Monotone (accCoeff causalLabel causalProt causalFeature P) :=
    monotone_accCoeff hY hA hX
  have hPhiAcc0_nn : 0 ≤ shapleyValue (accCoeff causalLabel causalProt causalFeature P) 0 :=
    shapleyValue_nonneg_of_monotone hMonoAcc 0
  have hPhiAcc1_pos : 0 < shapleyValue (accCoeff causalLabel causalProt causalFeature P) 1 :=
    shapleyValue_pos_of_singleton_pos hMonoAcc (accCoeff_empty hY hA hX) hAcc1
  have hPhiAcc_lt : shapleyValue (accCoeff causalLabel causalProt causalFeature P) 0 <
      shapleyValue (accCoeff causalLabel causalProt causalFeature P) 1 := by
    rw [shapleyValue_fin2_zero, shapleyValue_fin2_one]
    linarith
  have hDC0 : IsDirectlyConnectedPathDiscriminatory causalLabel causalProt causalFeature P {0} :=
    isDirectlyConnectedPathDiscriminatory_causal_of_dSeparated hf.isDirectedGlobalMarkov
      dSeparated_chainDAG_prot_zero
  have hMaxD : ∀ S : Finset (Fin 2),
      discrimCoeff causalLabel causalProt causalFeature P S ≤
        discrimCoeff causalLabel causalProt causalFeature P {0} :=
    fun S ↦ hDC0.discrimCoeff_le hY hA hX S
  have hMonoD : Monotone (discrimCoeff causalLabel causalProt causalFeature P) :=
    monotone_discrimCoeff hY hA hX
  have hPhiD1_nn : 0 ≤ shapleyValue (discrimCoeff causalLabel causalProt causalFeature P) 1 :=
    shapleyValue_nonneg_of_monotone hMonoD 1
  have hPhiD_le : shapleyValue (discrimCoeff causalLabel causalProt causalFeature P) 1 ≤
      shapleyValue (discrimCoeff causalLabel causalProt causalFeature P) 0 := by
    rw [shapleyValue_fin2_zero, shapleyValue_fin2_one]
    linarith [hMaxD {1}]
  exact ⟨hAcc0, hAcc1, hPhiAcc0_nn, hPhiAcc1_pos, hPhiAcc_lt, hDC0, hMaxD, hPhiD1_nn, hPhiD_le⟩

/-- **Constructive binary chain benchmark with strict accuracy and discrimination separation**:
on `coinPairMeasure` over `Bool × Bool`, let $A(\omega) = \omega_1$, $X_0(\omega) = \omega_1$,
$X_1(\omega) = \omega_1 \land \omega_2$, and $Y(\omega) = \omega_1 \land \omega_2$. Then:
- $X_0$ is a single child of $A$ ($I(A; Y, X_1 \mid X_0) = 0$) and $X_1$ is a single parent of $Y$
  ($I(Y; A, X_0 \mid X_1) = 0$);
- $v^{\mathrm{Acc}}(X_{\{0\}}) = 0 < v^{\mathrm{Acc}}(X_{\{1\}})$ and $\phi_0^{\mathrm{Acc}} = 0 <
  \phi_1^{\mathrm{Acc}}$;
- $v^D(X_{\{1\}}) = 0 < v^D(X_{\{0\}})$ and $\phi_1^D = 0 < \phi_0^D$;
- for every tradeoff $\alpha > 0$, $\phi_0^{\mathrm{Acc}} - \alpha \phi_0^D <
  \phi_1^{\mathrm{Acc}} - \alpha \phi_1^D$. -/
theorem chainPair_benchmark :
    let A : Bool × Bool → Bool := Prod.fst
    let Y : Bool × Bool → Bool := fun p ↦ p.1 && p.2
    let X : Fin 2 → Bool × Bool → Bool := fun i p ↦ if i = 0 then p.1 else p.1 && p.2
    condMutualInfoRVReal A (fun ω ↦ (Y ω, featureSubset X ({0}ᶜ : Finset (Fin 2)) ω))
        (featureSubset X ({0} : Finset (Fin 2))) coinPairMeasure = 0 ∧
      condMutualInfoRVReal Y (fun ω ↦ (A ω, featureSubset X ({1}ᶜ : Finset (Fin 2)) ω))
        (featureSubset X ({1} : Finset (Fin 2))) coinPairMeasure = 0 ∧
      accCoeff Y A X coinPairMeasure {0} = 0 ∧
      0 < accCoeff Y A X coinPairMeasure {1} ∧
      shapleyValue (accCoeff Y A X coinPairMeasure) 0 = 0 ∧
      0 < shapleyValue (accCoeff Y A X coinPairMeasure) 1 ∧
      discrimCoeff Y A X coinPairMeasure {1} = 0 ∧
      0 < discrimCoeff Y A X coinPairMeasure {0} ∧
      shapleyValue (discrimCoeff Y A X coinPairMeasure) 1 = 0 ∧
      0 < shapleyValue (discrimCoeff Y A X coinPairMeasure) 0 ∧
      (∀ α : ℝ, 0 < α →
        shapleyValue (accCoeff Y A X coinPairMeasure) 0 -
          α * shapleyValue (discrimCoeff Y A X coinPairMeasure) 0 <
        shapleyValue (accCoeff Y A X coinPairMeasure) 1 -
          α * shapleyValue (discrimCoeff Y A X coinPairMeasure) 1) := by
  intro A Y X
  have hA : AEMeasurable A coinPairMeasure := measurable_fst.aemeasurable
  have hY : AEMeasurable Y coinPairMeasure := Measurable.of_discrete.aemeasurable
  have hX : ∀ i : Fin 2, AEMeasurable (X i) coinPairMeasure :=
    fun _ ↦ Measurable.of_discrete.aemeasurable
  have hChild0 : condMutualInfoRVReal A (fun ω ↦ (Y ω, featureSubset X ({0}ᶜ : Finset (Fin 2)) ω))
      (featureSubset X ({0} : Finset (Fin 2))) coinPairMeasure = 0 := by
    let g : (∀ i : ({0} : Finset (Fin 2)), Bool) → Bool := fun f ↦ f ⟨0, by decide⟩
    have hcomp : A = g ∘ featureSubset X ({0} : Finset (Fin 2)) := by
      ext ω; simp [A, g, featureSubset_apply]; rfl
    rw [hcomp]
    exact condMutualInfoRVReal_comp_self_left Measurable.of_discrete
      (hY.prodMk (aemeasurable_featureSubset {0}ᶜ hX)) (aemeasurable_featureSubset {0} hX)
  have hPar1 : condMutualInfoRVReal Y (fun ω ↦ (A ω, featureSubset X ({1}ᶜ : Finset (Fin 2)) ω))
      (featureSubset X ({1} : Finset (Fin 2))) coinPairMeasure = 0 := by
    let g : (∀ i : ({1} : Finset (Fin 2)), Bool) → Bool := fun f ↦ f ⟨1, by decide⟩
    have hcomp : Y = g ∘ featureSubset X ({1} : Finset (Fin 2)) := by
      ext ω; simp [Y, g, featureSubset_apply]; rfl
    rw [hcomp]
    exact condMutualInfoRVReal_comp_self_left Measurable.of_discrete
      (hA.prodMk (aemeasurable_featureSubset {1}ᶜ hX)) (aemeasurable_featureSubset {1} hX)
  have hAcc0 : accCoeff Y A X coinPairMeasure {0} = 0 := by
    rw [accCoeff_def]
    let g : Bool × (∀ i : ({0}ᶜ : Finset (Fin 2)), Bool) → Bool := fun p ↦ p.2 ⟨1, by decide⟩
    have hcomp : Y = g ∘ fun ω ↦ (A ω, featureSubset X ({0}ᶜ) ω) := by
      ext ω; simp [Y, g, featureSubset_apply]; rfl
    rw [hcomp]
    exact condMutualInfoRVReal_comp_self_left Measurable.of_discrete
      (aemeasurable_featureSubset {0} hX) (hA.prodMk (aemeasurable_featureSubset {0}ᶜ hX))
  have hAcc1 : 0 < accCoeff Y A X coinPairMeasure {1} := by
    refine lt_of_le_of_ne (accCoeff_nonneg hY hA hX {1}) fun h0 ↦ ?_
    have hiff := (accCoeff_eq_zero_iff_measureReal hY hA hX {1}).1 h0.symm
    let xS : ∀ i : ({1} : Finset (Fin 2)), Bool := featureSubset X {1} (true, true)
    let axSc : Bool × (∀ i : ({1}ᶜ : Finset (Fin 2)), Bool) :=
      (A (true, true), featureSubset X {1}ᶜ (true, true))
    have hprob := hiff true xS axSc
    have h2 : (fun ω ↦ (A ω, featureSubset X {1}ᶜ ω)) ⁻¹' {axSc} =
        {(true, true), (true, false)} := by
      ext ⟨a, b⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff, Prod.mk.injEq,
        A, axSc, funext_iff, featureSubset_apply, Subtype.forall]
      refine ⟨by rintro ⟨rfl, _⟩; cases b <;> simp, ?_⟩
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨rfl, fun _ _ ↦ rfl⟩
      · refine ⟨rfl, fun i hi ↦ ?_⟩
        fin_cases i
        · rfl
        · simp at hi
    have h3 : Y ⁻¹' {true} ∩ (fun ω ↦ (A ω, featureSubset X {1}ᶜ ω)) ⁻¹' {axSc} =
        {(true, true)} := by
      rw [h2]; ext ⟨a, b⟩; cases a <;> cases b <;> simp [Y]
    have h4 : featureSubset X {1} ⁻¹' {xS} ∩
        (fun ω ↦ (A ω, featureSubset X {1}ᶜ ω)) ⁻¹' {axSc} = {(true, true)} := by
      rw [h2]; ext ⟨a, b⟩
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff,
        Prod.mk.injEq, xS, funext_iff, featureSubset_apply, Subtype.forall, Finset.mem_singleton]
      refine ⟨?_, by rintro ⟨rfl, rfl⟩; exact ⟨fun _ _ ↦ rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
      rintro ⟨h4, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨rfl, rfl⟩
      · exact (Bool.false_ne_true (h4 1 rfl)).elim
    have h1 : Y ⁻¹' {true} ∩ (featureSubset X {1} ⁻¹' {xS} ∩
        (fun ω ↦ (A ω, featureSubset X {1}ᶜ ω)) ⁻¹' {axSc}) = {(true, true)} := by
      rw [h4]; ext ⟨a, b⟩; cases a <;> cases b <;> simp [Y]
    rw [h1, h3, h4, h2, coinPairMeasure_real_singleton,
      coinPairMeasure_real_pair (by decide)] at hprob
    norm_num at hprob
  have hAcc01 : accCoeff Y A X coinPairMeasure {0, 1} = accCoeff Y A X coinPairMeasure {1} := by
    have hsub := accCoeff_sub_accCoeff_of_subset hY hA hX (show ({1} : Finset (Fin 2)) ⊆ {0, 1} by
      decide)
    let g : Bool × (∀ i : (({0, 1} : Finset (Fin 2))ᶜ : Finset (Fin 2)), Bool) →
        ∀ i : (({0, 1} \ {1} : Finset (Fin 2)) : Finset (Fin 2)), Bool := fun p _ ↦ p.1
    have hcomp : featureSubset X ({0, 1} \ {1}) =
        g ∘ fun ω ↦ (A ω, featureSubset X ({0, 1}ᶜ) ω) := by
      ext ω ⟨i, hi⟩
      fin_cases i
      · simp [g, A, featureSubset_apply, X]
      · simp at hi
    rw [hcomp, condMutualInfoRVReal_comp_self_right hY Measurable.of_discrete
      (hA.prodMk (aemeasurable_featureSubset {0, 1}ᶜ hX))] at hsub
    linarith
  have hPhiAcc0 : shapleyValue (accCoeff Y A X coinPairMeasure) 0 = 0 := by
    rw [shapleyValue_fin2_zero, hAcc0, hAcc01, accCoeff_empty hY hA hX]; ring
  have hPhiAcc1 : 0 < shapleyValue (accCoeff Y A X coinPairMeasure) 1 := by
    rw [shapleyValue_fin2_one, hAcc0, hAcc01, accCoeff_empty hY hA hX]; linarith
  have hD1 : discrimCoeff Y A X coinPairMeasure {1} = 0 := by
    refine discrimCoeff_eq_zero_of_condMutualInfoRVReal_eq_zero ?_
    let g : Bool → ∀ i : ({1} : Finset (Fin 2)), Bool := fun y _ ↦ y
    have hcomp : featureSubset X {1} = g ∘ Y := by
      ext ω ⟨i, hi⟩
      have hi1 : i = 1 := Finset.mem_singleton.1 hi
      subst hi1
      simp [g, Y, featureSubset_apply, X]
    rw [hcomp]
    exact condMutualInfoRVReal_comp_self_left Measurable.of_discrete hA hY
  have hDC0 : IsDirectlyConnectedPathDiscriminatory Y A X coinPairMeasure {0} :=
    (isDirectlyConnectedPathDiscriminatory_def Y A X coinPairMeasure {0}).mpr hChild0
  have hD0 : 0 < discrimCoeff Y A X coinPairMeasure {0} := by
    rw [(hDC0.isPathDiscriminatory hY hA hX).discrimCoeff_eq hY hA hX,
      mutualInfoRVReal_featureSubset_singleton_left hX hA 0,
      condMutualInfoRVReal_featureSubset_singleton_left hX hA hY 0]
    have hMI_YA : 0 < mutualInfoRVReal Y A coinPairMeasure := by
      refine lt_of_le_of_ne (mutualInfoRVReal_nonneg _ _ _) fun h0 ↦ ?_
      have hind := (mutualInfoRVReal_eq_zero_iff_indepFun hY hA).1 h0.symm
      have hprob := congrArg ENNReal.toReal
        ((indepFun_iff_measure_inter_preimage_eq_mul.1 hind) {true} {true}
          (measurableSet_singleton true) (measurableSet_singleton true))
      rw [ENNReal.toReal_mul, ← Measure.real, ← Measure.real, ← Measure.real] at hprob
      have h1 : Y ⁻¹' {true} ∩ A ⁻¹' {true} = {(true, true)} := by
        ext ⟨a, b⟩; cases a <;> cases b <;> simp [Y, A]
      have h2 : Y ⁻¹' {true} = {(true, true)} := by
        ext ⟨a, b⟩; cases a <;> cases b <;> simp [Y]
      have h3 : A ⁻¹' {true} = {(true, true), (true, false)} := by
        ext ⟨a, b⟩; cases a <;> cases b <;> simp [A]
      rw [h1, h2, h3, coinPairMeasure_real_singleton,
        coinPairMeasure_real_pair (by decide)] at hprob
      norm_num at hprob
    have hMI_0A : 0 < mutualInfoRVReal (X 0) A coinPairMeasure := by
      rw [show X 0 = Prod.fst from rfl, mutualInfoRVReal_fst_fst_coinPairMeasure]
      exact Real.log_pos one_lt_two
    have hCMI_0AY : 0 < condMutualInfoRVReal (X 0) A Y coinPairMeasure := by
      refine lt_of_le_of_ne (condMutualInfoRVReal_nonneg (hX 0) hA hY) fun h0 ↦ ?_
      have hprob := (condMutualInfoRVReal_eq_zero_iff (hX 0) hA hY).1 h0.symm true true false
      have h1 : X 0 ⁻¹' {true} ∩ (A ⁻¹' {true} ∩ Y ⁻¹' {false}) = {(true, false)} := by
        ext ⟨a, b⟩; cases a <;> cases b <;> simp [X, A, Y]
      have h2 : Y ⁻¹' {false} = {(true, true)}ᶜ := by
        ext ⟨a, b⟩; cases a <;> cases b <;> simp [Y]
      have h3 : X 0 ⁻¹' {true} ∩ Y ⁻¹' {false} = {(true, false)} := by
        ext ⟨a, b⟩; cases a <;> cases b <;> simp [X, Y]
      have h4 : A ⁻¹' {true} ∩ Y ⁻¹' {false} = {(true, false)} := by
        ext ⟨a, b⟩; cases a <;> cases b <;> simp [A, Y]
      rw [h1, h3, h4, h2, coinPairMeasure_real_singleton,
        coinPairMeasure_real_compl_singleton] at hprob
      norm_num at hprob
    exact mul_pos (mul_pos hMI_YA hMI_0A) hCMI_0AY
  have hD01 : discrimCoeff Y A X coinPairMeasure {0, 1} = discrimCoeff Y A X coinPairMeasure {0} :=
    hDC0.discrimCoeff_eq_of_subset hY hA hX (by decide)
  have hPhiD1 : shapleyValue (discrimCoeff Y A X coinPairMeasure) 1 = 0 := by
    rw [shapleyValue_fin2_one, hD1, hD01, discrimCoeff_empty hA hX]; ring
  have hPhiD0 : 0 < shapleyValue (discrimCoeff Y A X coinPairMeasure) 0 := by
    rw [shapleyValue_fin2_zero, hD1, hD01, discrimCoeff_empty hA hX]; linarith
  have hTradeoff : ∀ α : ℝ, 0 < α →
      shapleyValue (accCoeff Y A X coinPairMeasure) 0 -
        α * shapleyValue (discrimCoeff Y A X coinPairMeasure) 0 <
      shapleyValue (accCoeff Y A X coinPairMeasure) 1 -
        α * shapleyValue (discrimCoeff Y A X coinPairMeasure) 1 := by
    intro α hα
    rw [hPhiAcc0, hPhiD1, zero_sub, mul_zero, sub_zero]
    exact lt_trans (neg_neg_of_pos (mul_pos hα hPhiD0)) hPhiAcc1
  exact ⟨hChild0, hPar1, hAcc0, hAcc1, hPhiAcc0, hPhiAcc1, hD1, hD0, hPhiD1, hPhiD0, hTradeoff⟩

end CausalChainBenchmarks

end Papers.arxiv_2106_00772
