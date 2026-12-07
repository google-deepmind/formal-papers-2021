module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui-Ray Zhang, "When Janson meets
   McDiarmid: Bounded difference inequalities under graph-dependence", arXiv:2110.05374,
   https://arxiv.org/abs/2110.05374, DOI: https://doi.org/10.1016/j.spl.2021.109272. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2110_05374.FringeSubtree

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Prefix-Suffix Conditional Kernels and Vertex-Exposure Martingale Concentration

Develops coordinate-block prefix/suffix operations, regular conditional distribution kernels on
Standard Borel spaces, the essential-pair Hoeffding MGF bound, and McDiarmid's vertex-exposure
martingale MGF and tail inequalities (in both almost-everywhere oscillation form and
boundedness-free pairwise / guarded `sSup - sInf` oscillation forms), proved under standard Lean
axioms.

## Main declarations

- `vecY`, `subVec`, `mergePrefixSuffix`, `joinStrictPrefix`, `restrictSubVec`,
  `suffixCondKernel`, `stepCondKernel`, `condExpPrefix`.
- `hasSubgaussianMGF_of_ae_sub_le`, `integral_exp_mul_sub_integral_le_of_ae_sub_le`.
- `mcdiarmid_martingale_hasSubgaussianMGF_of_ae`, `mcdiarmid_martingale_mgf_le_of_ae`,
  `mcdiarmid_martingale_tail_le_of_ae`, `mcdiarmid_martingale_hasSubgaussianMGF`,
  `mcdiarmid_martingale_mgf_le`, `mcdiarmid_martingale_tail_le`,
  `forall_sub_le_iff_bdd_and_sSup_sub_sInf_le`,
  `mcdiarmid_martingale_mgf_le_of_sSup_sub_sInf`, `mcdiarmid_martingale_tail_le_of_sSup_sub_sInf`.

## Source correspondence & errata

Corresponds to `main1.tex` (`arXiv:2110.05374v2`), Section 3,
Lemma `\label{McDiarmid's Lemma}` and Eq. `\label{mgf}` (lines 904--923). Errata: None.
-/

public section

namespace Papers.arxiv_2110_05374

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

/-! ### 1. Prefix-Suffix Vector Operations and Regular Conditional Expectations -/

section PrefixSuffix

variable {n : ℕ} {β : Fin n → Type*}

/-- Packs coordinate maps `Y : ∀ j : Fin n, Ω₀ → β j` into a vector-valued random variable. -/
def vecY {Ω₀ : Type*} (Y : ∀ j : Fin n, Ω₀ → β j) (ω : Ω₀) : ∀ j : Fin n, β j := fun j ↦ Y j ω
theorem vecY_def {Ω₀ : Type*} (Y : ∀ j : Fin n, Ω₀ → β j) : vecY Y = fun ω j ↦ Y j ω := by rfl
@[simp, grind =] theorem vecY_apply {Ω₀ : Type*} (Y : ∀ j : Fin n, Ω₀ → β j) (ω : Ω₀) (j : Fin n) :
    vecY Y ω j = Y j ω := by rfl

/-- Restricts a tuple `x : ∀ j : Fin n, β j` to a coordinate finset `S`. -/
def subVec (S : Finset (Fin n)) (x : ∀ j : Fin n, β j) : ∀ j : S, β j.1 := fun j ↦ x j.1
theorem subVec_def (S : Finset (Fin n)) : subVec (β := β) S = fun x j ↦ x j.1 := by rfl
@[simp, grind =] theorem subVec_apply (S : Finset (Fin n)) (x : ∀ j : Fin n, β j) (j : S) :
    subVec S x j = x j.1 := by rfl

/-- Merges a prefix vector on `{j | j ≤ i}` and a suffix vector on `{j | i < j}` into a full
tuple in `∀ j : Fin n, β j`. -/
def mergePrefixSuffix (i : Fin n) (x_le : ∀ j : prefixFinset i, β j.1)
    (x_gt : ∀ j : suffixFinset i, β j.1) : ∀ j : Fin n, β j :=
  fun j ↦ if hj : j ≤ i then x_le ⟨j, mem_prefixFinset_iff.mpr hj⟩
    else x_gt ⟨j, mem_suffixFinset_iff.mpr (lt_of_not_ge hj)⟩
theorem mergePrefixSuffix_def (i : Fin n) : mergePrefixSuffix (β := β) i = fun x_le x_gt j ↦
    if hj : j ≤ i then x_le ⟨j, mem_prefixFinset_iff.mpr hj⟩
    else x_gt ⟨j, mem_suffixFinset_iff.mpr (lt_of_not_ge hj)⟩ := by rfl
@[simp] theorem mergePrefixSuffix_apply_le (i : Fin n) (x_le : ∀ j : prefixFinset i, β j.1)
    (x_gt : ∀ j : suffixFinset i, β j.1) {j : Fin n} (hj : j ≤ i) :
    mergePrefixSuffix i x_le x_gt j = x_le ⟨j, mem_prefixFinset_iff.mpr hj⟩ := by
  simp [mergePrefixSuffix_def, hj]
@[simp] theorem mergePrefixSuffix_apply_gt (i : Fin n) (x_le : ∀ j : prefixFinset i, β j.1)
    (x_gt : ∀ j : suffixFinset i, β j.1) {j : Fin n} (hj : i < j) :
    mergePrefixSuffix i x_le x_gt j = x_gt ⟨j, mem_suffixFinset_iff.mpr hj⟩ := by
  simp [mergePrefixSuffix_def, not_le.mpr hj]
@[simp] theorem mergePrefixSuffix_subVec (i : Fin n) (x : ∀ j : Fin n, β j) :
    mergePrefixSuffix i (subVec (prefixFinset i) x) (subVec (suffixFinset i) x) = x := by
  funext j; by_cases hj : j ≤ i <;> simp [hj, lt_of_not_ge]
@[simp] theorem subVec_prefix_mergePrefixSuffix (i : Fin n) (x_le : ∀ j : prefixFinset i, β j.1)
    (x_gt : ∀ j : suffixFinset i, β j.1) :
    subVec (prefixFinset i) (mergePrefixSuffix i x_le x_gt) = x_le := by
  funext j; simp [mem_prefixFinset_iff.mp j.2]
@[simp] theorem subVec_suffix_mergePrefixSuffix (i : Fin n) (x_le : ∀ j : prefixFinset i, β j.1)
    (x_gt : ∀ j : suffixFinset i, β j.1) :
    subVec (suffixFinset i) (mergePrefixSuffix i x_le x_gt) = x_gt := by
  funext j; simp [mem_suffixFinset_iff.mp j.2]

/-- Extends a strict-prefix vector `x_lt` on `{j | j < i}` with coordinate `a : β i` at `i`. -/
def joinStrictPrefix (i : Fin n) (x_lt : ∀ j : strictPrefixFinset i, β j.1) (a : β i) :
    ∀ j : prefixFinset i, β j.1 :=
  fun j ↦ if hj : j.1 < i then x_lt ⟨j.1, mem_strictPrefixFinset_iff.mpr hj⟩
    else (le_antisymm (mem_prefixFinset_iff.mp j.2) (not_lt.mp hj)).symm ▸ a
theorem joinStrictPrefix_def (i : Fin n) : joinStrictPrefix (β := β) i = fun x_lt a j ↦
    if hj : j.1 < i then x_lt ⟨j.1, mem_strictPrefixFinset_iff.mpr hj⟩
    else (le_antisymm (mem_prefixFinset_iff.mp j.2) (not_lt.mp hj)).symm ▸ a := by rfl
@[simp] theorem joinStrictPrefix_apply_lt (i : Fin n) (x_lt : ∀ j : strictPrefixFinset i, β j.1)
    (a : β i) {j : prefixFinset i} (hj : j.1 < i) :
    joinStrictPrefix i x_lt a j = x_lt ⟨j.1, mem_strictPrefixFinset_iff.mpr hj⟩ := by
  simp [joinStrictPrefix_def, hj]
@[simp] theorem joinStrictPrefix_apply_self (i : Fin n) (x_lt : ∀ j : strictPrefixFinset i, β j.1)
    (a : β i) : joinStrictPrefix i x_lt a ⟨i, mem_prefixFinset_iff.mpr le_rfl⟩ = a := by
  simp [joinStrictPrefix_def]
@[simp] theorem joinStrictPrefix_subVec (i : Fin n) (x : ∀ j : Fin n, β j) :
    joinStrictPrefix i (subVec (strictPrefixFinset i) x) (x i) = subVec (prefixFinset i) x := by
  funext ⟨j, hjmem⟩; by_cases hj : j < i
  · simp [hj]
  · cases le_antisymm (mem_prefixFinset_iff.mp hjmem) (not_lt.mp hj); simp

/-- Finset-inclusion restriction between nested coordinate finsets `S ⊆ T`. -/
def restrictSubVec {S T : Finset (Fin n)} (hST : S ⊆ T) (x : ∀ j : T, β j.1) :
    ∀ j : S, β j.1 := fun j ↦ x ⟨j.1, hST j.2⟩
theorem restrictSubVec_def {S T : Finset (Fin n)} (hST : S ⊆ T) :
    restrictSubVec (β := β) hST = fun x j ↦ x ⟨j.1, hST j.2⟩ := by rfl
@[simp, grind =] theorem restrictSubVec_apply {S T : Finset (Fin n)} (hST : S ⊆ T)
    (x : ∀ j : T, β j.1) (j : S) : restrictSubVec hST x j = x ⟨j.1, hST j.2⟩ := by rfl

variable {Ω₀ : Type*} [MeasurableSpace Ω₀]

/-- Every probability space is nonempty. -/
theorem nonempty_of_isProbabilityMeasure (μ : Measure Ω₀) [IsProbabilityMeasure μ] :
    Nonempty Ω₀ := by
  by_contra h; have _ : IsEmpty Ω₀ := not_nonempty_iff.mp h
  exact IsProbabilityMeasure.ne_zero μ (Subsingleton.elim _ _)

/-- A probability measure with coordinate maps gives nonemptiness of any coordinate block. -/
theorem nonempty_pi_of_isProbabilityMeasure (μ : Measure Ω₀) [IsProbabilityMeasure μ]
    (Y : ∀ j : Fin n, Ω₀ → β j) (S : Finset (Fin n)) : Nonempty (∀ j : S, β j.1) := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ; exact ⟨subVec S (vecY Y ω₀)⟩

/-- A probability measure with coordinate maps gives nonemptiness of each fiber `β i`. -/
theorem nonempty_coord_of_isProbabilityMeasure (μ : Measure Ω₀) [IsProbabilityMeasure μ]
    (Y : ∀ j : Fin n, Ω₀ → β j) (i : Fin n) : Nonempty (β i) := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ; exact ⟨Y i ω₀⟩

private lemma measurable_of_eq {γ δ : Type*} [MeasurableSpace γ] [MeasurableSpace δ]
    {f g : γ → δ} (hg : Measurable g) (h : ∀ x, f x = g x) : Measurable f := funext h ▸ hg

variable [∀ j, MeasurableSpace (β j)]

/-- Measurability of the bundled coordinate vector `vecY Y`. -/
theorem measurable_vecY {Y : ∀ j : Fin n, Ω₀ → β j} (hY : ∀ j, Measurable (Y j)) :
    Measurable (vecY Y) := Measurable.of_eval hY

/-- Measurability of coordinate-block projection `subVec S`. -/
theorem measurable_subVec (S : Finset (Fin n)) : Measurable (subVec (β := β) S) :=
  Measurable.of_eval fun j ↦ measurable_pi_apply j.1

/-- Measurability of nested coordinate-block restriction `restrictSubVec hST`. -/
theorem measurable_restrictSubVec {S T : Finset (Fin n)} (hST : S ⊆ T) :
    Measurable (restrictSubVec (β := β) hST) :=
  Measurable.of_eval fun j ↦ measurable_pi_apply (⟨j.1, hST j.2⟩ : T)

/-- Joint measurability of `mergePrefixSuffix i` on the prefix-suffix product space. -/
theorem measurable_mergePrefixSuffix (i : Fin n) :
    Measurable (fun p : (∀ j : prefixFinset i, β j.1) × (∀ j : suffixFinset i, β j.1) ↦
      mergePrefixSuffix i p.1 p.2) := by
  refine Measurable.of_eval fun j ↦ ?_
  by_cases hj : j ≤ i
  · exact measurable_of_eq ((measurable_pi_apply (⟨j, mem_prefixFinset_iff.mpr hj⟩ :
      prefixFinset i)).comp measurable_fst) fun p ↦ mergePrefixSuffix_apply_le i p.1 p.2 hj
  · have hgt := lt_of_not_ge hj
    exact measurable_of_eq ((measurable_pi_apply (⟨j, mem_suffixFinset_iff.mpr hgt⟩ :
      suffixFinset i)).comp measurable_snd) fun p ↦ mergePrefixSuffix_apply_gt i p.1 p.2 hgt

/-- Measurability of `mergePrefixSuffix i x_le` in the suffix argument for fixed `x_le`. -/
theorem measurable_mergePrefixSuffix_right (i : Fin n) (x_le : ∀ j : prefixFinset i, β j.1) :
    Measurable (mergePrefixSuffix i x_le) :=
  (measurable_mergePrefixSuffix i).comp (measurable_const.prodMk measurable_id)

/-- Joint measurability of `joinStrictPrefix i` on `(∀ j : strictPrefixFinset i, β j.1) × β i`. -/
theorem measurable_joinStrictPrefix (i : Fin n) :
    Measurable (fun p : (∀ j : strictPrefixFinset i, β j.1) × β i ↦
      joinStrictPrefix i p.1 p.2) := by
  refine Measurable.of_eval fun ⟨j, hjmem⟩ ↦ ?_
  by_cases hj : j < i
  · exact measurable_of_eq ((measurable_pi_apply (⟨j, mem_strictPrefixFinset_iff.mpr hj⟩ :
      strictPrefixFinset i)).comp measurable_fst)
      fun p ↦ joinStrictPrefix_apply_lt i p.1 p.2 (j := ⟨j, hjmem⟩) hj
  · cases le_antisymm (mem_prefixFinset_iff.mp hjmem) (not_lt.mp hj)
    exact measurable_of_eq measurable_snd fun p ↦ joinStrictPrefix_apply_self i p.1 p.2

variable [∀ j, StandardBorelSpace (β j)]

/-- Regular conditional distribution kernel of `Y_{> i}` given `Y_{≤ i}`. -/
noncomputable def suffixCondKernel (Y : ∀ j : Fin n, Ω₀ → β j) (μ : Measure Ω₀)
    [IsProbabilityMeasure μ] (i : Fin n) :
    Kernel (∀ j : prefixFinset i, β j.1) (∀ j : suffixFinset i, β j.1) :=
  have _ : Nonempty (∀ j : suffixFinset i, β j.1) :=
    nonempty_pi_of_isProbabilityMeasure μ Y (suffixFinset i)
  condDistrib (fun ω ↦ subVec (suffixFinset i) (vecY Y ω))
    (fun ω ↦ subVec (prefixFinset i) (vecY Y ω)) μ
theorem suffixCondKernel_def (Y : ∀ j : Fin n, Ω₀ → β j) (μ : Measure Ω₀) [IsProbabilityMeasure μ]
    (i : Fin n) [Nonempty (∀ j : suffixFinset i, β j.1)] : suffixCondKernel Y μ i =
    condDistrib (fun ω ↦ subVec (suffixFinset i) (vecY Y ω))
      (fun ω ↦ subVec (prefixFinset i) (vecY Y ω)) μ := by rfl

/-- Regular conditional distribution kernel of `Y i` given `Y_{< i}`. -/
noncomputable def stepCondKernel (Y : ∀ j : Fin n, Ω₀ → β j) (μ : Measure Ω₀)
    [IsProbabilityMeasure μ] (i : Fin n) :
    Kernel (∀ j : strictPrefixFinset i, β j.1) (β i) :=
  have _ : Nonempty (β i) := nonempty_coord_of_isProbabilityMeasure μ Y i
  condDistrib (Y i) (fun ω ↦ subVec (strictPrefixFinset i) (vecY Y ω)) μ
theorem stepCondKernel_def (Y : ∀ j : Fin n, Ω₀ → β j) (μ : Measure Ω₀) [IsProbabilityMeasure μ]
    (i : Fin n) [Nonempty (β i)] : stepCondKernel Y μ i =
    condDistrib (Y i) (fun ω ↦ subVec (strictPrefixFinset i) (vecY Y ω)) μ := by rfl

/-- `suffixCondKernel` is a Markov kernel. -/
instance isMarkovKernel_suffixCondKernel (Y : ∀ j : Fin n, Ω₀ → β j) (μ : Measure Ω₀)
    [IsProbabilityMeasure μ] (i : Fin n) : IsMarkovKernel (suffixCondKernel Y μ i) := by
  unfold suffixCondKernel; infer_instance

/-- `stepCondKernel` is a Markov kernel. -/
instance isMarkovKernel_stepCondKernel (Y : ∀ j : Fin n, Ω₀ → β j) (μ : Measure Ω₀)
    [IsProbabilityMeasure μ] (i : Fin n) : IsMarkovKernel (stepCondKernel Y μ i) := by
  unfold stepCondKernel; infer_instance

/-- Regular conditional expectation `E[f(Y) | Y_{≤ i} = x_le]` realized via `suffixCondKernel`. -/
noncomputable def condExpPrefix (f : (∀ j : Fin n, β j) → ℝ) (Y : ∀ j : Fin n, Ω₀ → β j)
    (μ : Measure Ω₀) [IsProbabilityMeasure μ] (i : Fin n) (x_le : ∀ j : prefixFinset i, β j.1) :
    ℝ := ∫ x_gt, f (mergePrefixSuffix i x_le x_gt) ∂(suffixCondKernel Y μ i x_le)
theorem condExpPrefix_def (f : (∀ j : Fin n, β j) → ℝ) (Y : ∀ j : Fin n, Ω₀ → β j)
    (μ : Measure Ω₀) [IsProbabilityMeasure μ] (i : Fin n) : condExpPrefix f Y μ i =
    fun x_le ↦ ∫ x_gt, f (mergePrefixSuffix i x_le x_gt) ∂(suffixCondKernel Y μ i x_le) := by rfl
@[simp] theorem condExpPrefix_apply (f : (∀ j : Fin n, β j) → ℝ) (Y : ∀ j : Fin n, Ω₀ → β j)
    (μ : Measure Ω₀) [IsProbabilityMeasure μ] (i : Fin n) (x_le : ∀ j : prefixFinset i, β j.1) :
    condExpPrefix f Y μ i x_le =
      ∫ x_gt, f (mergePrefixSuffix i x_le x_gt) ∂(suffixCondKernel Y μ i x_le) := by rfl

private lemma abs_integral_le_of_bound {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {g : α → ℝ} {B : ℝ} (hg : ∀ x, |g x| ≤ B) : |∫ x, g x ∂ν| ≤ B :=
  abs_integral_le_integral_abs.trans <|
    (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (integrable_const B) (Filter.Eventually.of_forall hg)).trans_eq (by simp)

private lemma integrable_of_abs_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {g : α → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ x, |g x| ≤ B) :
    Integrable g ν :=
  Integrable.of_bound hg.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hB x)

private lemma stronglyMeasurable_condExpPrefix {f : (∀ j : Fin n, β j) → ℝ} (hf : Measurable f)
    (Y : ∀ j : Fin n, Ω₀ → β j) (μ : Measure Ω₀) [IsProbabilityMeasure μ] (i : Fin n) :
    StronglyMeasurable (condExpPrefix f Y μ i) := by
  have _ : Nonempty (∀ j : suffixFinset i, β j.1) :=
    nonempty_pi_of_isProbabilityMeasure μ Y (suffixFinset i)
  exact (hf.comp (measurable_mergePrefixSuffix i)).stronglyMeasurable.integral_condDistrib

private lemma abs_condExpPrefix_le {f : (∀ j : Fin n, β j) → ℝ} {B : ℝ} (hfB : ∀ x, |f x| ≤ B)
    (Y : ∀ j : Fin n, Ω₀ → β j) (μ : Measure Ω₀) [IsProbabilityMeasure μ] (i : Fin n)
    (x_le : ∀ j : prefixFinset i, β j.1) : |condExpPrefix f Y μ i x_le| ≤ B :=
  abs_integral_le_of_bound fun _ ↦ hfB _

end PrefixSuffix

/-! ### 2. Essential-Pair Hoeffding Lemma and Vertex-Exposure MGF Bound -/

section McDiarmidMartingale

/-- Essential-pair Hoeffding lemma: if `g : γ → ℝ` is bounded measurable under a probability
measure `ν` and `g a - g b ≤ d` holds `(ν.prod ν)`-almost everywhere with `0 ≤ d`, then
`g - ∫ g ∂ν` is sub-Gaussian with parameter `(d.toNNReal / 2) ^ 2`. -/
theorem hasSubgaussianMGF_of_ae_sub_le {γ : Type*} [MeasurableSpace γ]
    {ν : Measure γ} [IsProbabilityMeasure ν] {g : γ → ℝ} (hg : Measurable g)
    {B : ℝ} (hgB : ∀ a, |g a| ≤ B) {d : ℝ} (hd : 0 ≤ d)
    (hpair : ∀ᵐ p : γ × γ ∂(ν.prod ν), g p.1 - g p.2 ≤ d) :
    HasSubgaussianMGF (fun a ↦ g a - ∫ a', g a' ∂ν) ((d.toNNReal / 2) ^ 2) ν := by
  let U : Set ℝ := {u : ℝ | ∀ᵐ a ∂ν, g a ≤ u}
  have hU_ne : U.Nonempty := ⟨B, show ∀ᵐ a ∂ν, g a ≤ B from
    Filter.Eventually.of_forall fun a ↦ (le_abs_self _).trans (hgB a)⟩
  have hU_bdd : BddBelow U := ⟨-B, fun u hu ↦ by
    have _ : Filter.NeBot (ae ν) := ae_neBot.mpr (IsProbabilityMeasure.ne_zero ν)
    obtain ⟨a, ha⟩ := (show ∀ᵐ a ∂ν, g a ≤ u from hu).exists
    linarith [(abs_le.mp (hgB a)).1]⟩
  let M : ℝ := sInf U
  have hposk : ∀ k : ℕ, (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := fun k ↦
    one_div_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) + 1)
  have hM_le : ∀ᵐ a ∂ν, g a ≤ M := by
    have hstep : ∀ k : ℕ, ∀ᵐ a ∂ν, g a ≤ M + (1 : ℝ) / ((k : ℝ) + 1) := fun k ↦ by
      obtain ⟨u, huU, hu_lt⟩ := exists_lt_of_csInf_lt hU_ne (lt_add_of_pos_right M (hposk k))
      filter_upwards [show ∀ᵐ a ∂ν, g a ≤ u from huU] with a ha using ha.trans hu_lt.le
    filter_upwards [ae_all_iff.mpr hstep] with a ha
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε; exact (ha k).trans (by linarith)
  have hM_ge : ∀ᵐ b ∂ν, M - d ≤ g b := by
    have hnull : ∀ k : ℕ, ν {b | g b ≤ M - d - (1 : ℝ) / ((k : ℝ) + 1)} = 0 := fun k ↦ by
      by_contra hpos
      have hnotU : M - (1 : ℝ) / ((k : ℝ) + 1) ∉ U := fun hmem ↦ by
        linarith [csInf_le hU_bdd hmem, hposk k]
      have hAk_ne : ν {a | M - (1 : ℝ) / ((k : ℝ) + 1) < g a} ≠ 0 := fun h0 ↦
        hnotU (ae_iff.mpr (by convert h0 using 2; ext a; simp))
      have hprod_ne : (ν.prod ν) ({a | M - (1 : ℝ) / ((k : ℝ) + 1) < g a} ×ˢ
          {b | g b ≤ M - d - (1 : ℝ) / ((k : ℝ) + 1)}) ≠ 0 := by
        rw [Measure.prod_prod]; exact mul_ne_zero hAk_ne hpos
      refine hprod_ne (measure_mono_null ?_ (ae_iff.mp hpair))
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      change M - (1 : ℝ) / ((k : ℝ) + 1) < g a at ha
      change g b ≤ M - d - (1 : ℝ) / ((k : ℝ) + 1) at hb
      change ¬ (g a - g b ≤ d); linarith
    have hstep : ∀ k : ℕ, ∀ᵐ b ∂ν, M - d - (1 : ℝ) / ((k : ℝ) + 1) < g b := fun k ↦
      ae_iff.mpr (by convert hnull k using 2; ext b; simp)
    filter_upwards [ae_all_iff.mpr hstep] with b hb
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε; linarith [hb k]
  have hIcc : ∀ᵐ a ∂ν, g a ∈ Set.Icc (M - d) M := by
    filter_upwards [hM_ge, hM_le] with a h1 h2 using ⟨h1, h2⟩
  have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc hg.aemeasurable hIcc
  have hnn : ‖M - (M - d)‖₊ = d.toNNReal := by
    ext; simp [Real.norm_eq_abs, abs_of_nonneg hd, Real.coe_toNNReal d hd]
  rwa [hnn] at hsg

/-- Essential-pair Hoeffding MGF inequality: `∫ exp(s * (g - ∫ g)) ≤ exp(s^2 * d^2 / 8)`. -/
theorem integral_exp_mul_sub_integral_le_of_ae_sub_le {γ : Type*} [MeasurableSpace γ]
    {ν : Measure γ} [IsProbabilityMeasure ν] {g : γ → ℝ} (hg : Measurable g)
    {B : ℝ} (hgB : ∀ a, |g a| ≤ B) {d : ℝ} (hd : 0 ≤ d)
    (hpair : ∀ᵐ p : γ × γ ∂(ν.prod ν), g p.1 - g p.2 ≤ d) (s : ℝ) :
    ∫ a, Real.exp (s * (g a - ∫ a', g a' ∂ν)) ∂ν ≤ Real.exp (s ^ 2 * d ^ 2 / 8) := by
  refine ((hasSubgaussianMGF_of_ae_sub_le hg hgB hd hpair).mgf_le s).trans_eq ?_
  congr 1; simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, Real.coe_toNNReal d hd]
  ring

section MartingaleTower

variable {n : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀] {β : Fin n → Type*}
  [∀ j, MeasurableSpace (β j)] [∀ j, StandardBorelSpace (β j)]
  {f : (∀ j : Fin n, β j) → ℝ} {Y : ∀ j : Fin n, Ω₀ → β j}
  {μ : Measure Ω₀} [IsProbabilityMeasure μ] {d : Fin n → ℝ}

private lemma abs_exp_mul_sub_le {s x m B : ℝ} (hx : |x| ≤ B) :
    |Real.exp (s * (x - m))| ≤ Real.exp (|s| * (B + |m|)) := by
  rw [abs_of_pos (Real.exp_pos _)]
  have h1 : s * (x - m) ≤ |s| * |x - m| := by rw [← abs_mul]; exact le_abs_self _
  exact Real.exp_le_exp.mpr
    (h1.trans (mul_le_mul_of_nonneg_left ((abs_sub x m).trans (by linarith)) (abs_nonneg s)))

private lemma setIntegral_integral_condDistrib {α γ : Type*} [MeasurableSpace α]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    {P : Ω₀ → α} {Q : Ω₀ → γ} (hP : Measurable P) (hQ : Measurable Q)
    {F : α × γ → ℝ} (hFm : Measurable F) {B : ℝ} (hFB : ∀ p, |F p| ≤ B)
    {s : Set α} (hs : MeasurableSet s) :
    ∫ x in s, (∫ y, F (x, y) ∂(condDistrib Q P μ x)) ∂(μ.map P) =
      ∫ ω in P ⁻¹' s, F (P ω, Q ω) ∂μ := by
  have hcp := Measure.setIntegral_compProd (μ := μ.map P) (κ := condDistrib Q P μ) hs
    MeasurableSet.univ (integrable_of_abs_le hFm hFB).integrableOn
  simp only [Measure.restrict_univ] at hcp
  rw [← hcp, compProd_map_condDistrib hP.aemeasurable hQ.aemeasurable,
    setIntegral_map (hs.prod MeasurableSet.univ) hFm.aestronglyMeasurable
      (hP.prodMk hQ).aemeasurable,
    show (fun ω ↦ (P ω, Q ω)) ⁻¹' (s ×ˢ Set.univ) = P ⁻¹' s from by ext ω; simp]

private lemma setIntegral_condExpPrefix (hf : Measurable f) {B : ℝ} (hfB : ∀ x, |f x| ≤ B)
    (hY : ∀ j, Measurable (Y j)) (i : Fin n) {s : Set (∀ j : prefixFinset i, β j.1)}
    (hs : MeasurableSet s) :
    ∫ x in s, condExpPrefix f Y μ i x ∂(μ.map (fun ω ↦ subVec (prefixFinset i) (vecY Y ω))) =
      ∫ ω in (fun ω ↦ subVec (prefixFinset i) (vecY Y ω)) ⁻¹' s, f (vecY Y ω) ∂μ := by
  have _ : Nonempty (∀ j : suffixFinset i, β j.1) :=
    nonempty_pi_of_isProbabilityMeasure μ Y (suffixFinset i)
  have hP : Measurable fun ω ↦ subVec (prefixFinset i) (vecY Y ω) :=
    (measurable_subVec _).comp (measurable_vecY hY)
  have hQ : Measurable fun ω ↦ subVec (suffixFinset i) (vecY Y ω) :=
    (measurable_subVec _).comp (measurable_vecY hY)
  exact (setIntegral_integral_condDistrib hP hQ (hf.comp (measurable_mergePrefixSuffix i))
    (fun p ↦ hfB (mergePrefixSuffix i p.1 p.2)) hs).trans
    (setIntegral_congr_fun (hP hs) fun ω _ ↦ by dsimp only [Function.comp_apply]; simp)

private lemma measurable_stepInt (hf : Measurable f) (i : Fin n) :
    Measurable fun x_lt ↦ ∫ a, condExpPrefix f Y μ i (joinStrictPrefix i x_lt a)
      ∂(stepCondKernel Y μ i x_lt) := by
  have _ : Nonempty (β i) := nonempty_coord_of_isProbabilityMeasure μ Y i
  exact ((stronglyMeasurable_condExpPrefix hf Y μ i).measurable.comp
    (measurable_joinStrictPrefix i)).stronglyMeasurable.integral_condDistrib.measurable

private lemma setIntegral_stepCondKernel_condExpPrefix (hf : Measurable f) {B : ℝ}
    (hfB : ∀ x, |f x| ≤ B) (hY : ∀ j, Measurable (Y j)) (i : Fin n)
    {s : Set (∀ j : strictPrefixFinset i, β j.1)} (hs : MeasurableSet s) :
    ∫ x_lt in s, (∫ a, condExpPrefix f Y μ i (joinStrictPrefix i x_lt a)
        ∂(stepCondKernel Y μ i x_lt))
      ∂(μ.map (fun ω ↦ subVec (strictPrefixFinset i) (vecY Y ω))) =
      ∫ ω in (fun ω ↦ subVec (strictPrefixFinset i) (vecY Y ω)) ⁻¹' s, f (vecY Y ω) ∂μ := by
  have _ : Nonempty (β i) := nonempty_coord_of_isProbabilityMeasure μ Y i
  let Xlt := fun ω ↦ subVec (strictPrefixFinset i) (vecY Y ω)
  let Xle := fun ω ↦ subVec (prefixFinset i) (vecY Y ω)
  have hXlt : Measurable Xlt := (measurable_subVec _).comp (measurable_vecY hY)
  have hXle : Measurable Xle := (measurable_subVec _).comp (measurable_vecY hY)
  let FJ : (∀ j : strictPrefixFinset i, β j.1) × β i → ℝ :=
    fun p ↦ condExpPrefix f Y μ i (joinStrictPrefix i p.1 p.2)
  have hFJm : Measurable FJ :=
    (stronglyMeasurable_condExpPrefix hf Y μ i).measurable.comp (measurable_joinStrictPrefix i)
  have hsub : strictPrefixFinset i ⊆ prefixFinset i := fun _ hj ↦
    mem_prefixFinset_iff.mpr (mem_strictPrefixFinset_iff.mp hj).le
  let s_le : Set (∀ j : prefixFinset i, β j.1) := restrictSubVec hsub ⁻¹' s
  have hs_le : MeasurableSet s_le := (measurable_restrictSubVec hsub) hs
  rw [show (∫ x_lt in s, (∫ a, condExpPrefix f Y μ i (joinStrictPrefix i x_lt a)
        ∂(stepCondKernel Y μ i x_lt)) ∂(μ.map Xlt)) =
      ∫ x_lt in s, (∫ a, FJ (x_lt, a) ∂(condDistrib (Y i) Xlt μ x_lt)) ∂(μ.map Xlt) from rfl,
    setIntegral_integral_condDistrib hXlt (hY i) hFJm
      (fun p ↦ abs_condExpPrefix_le hfB Y μ i (joinStrictPrefix i p.1 p.2)) hs,
    show Xlt ⁻¹' s = Xle ⁻¹' s_le from rfl,
    show (fun ω ↦ FJ (Xlt ω, Y i ω)) = fun ω ↦ condExpPrefix f Y μ i (Xle ω) from
      funext fun ω ↦ congrArg (condExpPrefix f Y μ i) (joinStrictPrefix_subVec i (vecY Y ω)),
    ← setIntegral_map hs_le (stronglyMeasurable_condExpPrefix hf Y μ i).aestronglyMeasurable
      hXle.aemeasurable,
    setIntegral_condExpPrefix hf hfB hY i hs_le]

private lemma strictPrefixFinset_succ_eq_prefixFinset {k : ℕ} (hk : k + 1 < n) :
    strictPrefixFinset (⟨k + 1, hk⟩ : Fin n) = prefixFinset ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  ext j; simp only [mem_strictPrefixFinset_iff, mem_prefixFinset_iff, Fin.lt_def, Fin.le_def,
    Nat.lt_succ_iff]

private lemma step_condExpPrefix_zero_ae_eq (hf : Measurable f) {B : ℝ} (hfB : ∀ x, |f x| ≤ B)
    (hY : ∀ j, Measurable (Y j)) (hn : 0 < n) :
    (fun x_lt ↦ ∫ a, condExpPrefix f Y μ ⟨0, hn⟩ (joinStrictPrefix ⟨0, hn⟩ x_lt a)
        ∂(stepCondKernel Y μ ⟨0, hn⟩ x_lt)) =ᵐ[
      μ.map (fun ω ↦ subVec (strictPrefixFinset ⟨0, hn⟩) (vecY Y ω))]
      fun _ ↦ ∫ ω', f (vecY Y ω') ∂μ := by
  let i₀ : Fin n := ⟨0, hn⟩
  let Xlt := fun ω ↦ subVec (strictPrefixFinset i₀) (vecY Y ω)
  have hXlt : Measurable Xlt := (measurable_subVec _).comp (measurable_vecY hY)
  let G1 : (∀ j : strictPrefixFinset i₀, β j.1) → ℝ :=
    fun x_lt ↦ ∫ a, condExpPrefix f Y μ i₀ (joinStrictPrefix i₀ x_lt a)
      ∂(stepCondKernel Y μ i₀ x_lt)
  have huniq : ∀ x y : ∀ j : strictPrefixFinset i₀, β j.1, x = y := fun _ _ ↦
    funext fun ⟨j, hj⟩ ↦ False.elim (Nat.not_lt_zero j.1 (mem_strictPrefixFinset_iff.mp hj))
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hint := setIntegral_stepCondKernel_condExpPrefix (μ := μ) hf hfB hY i₀
    (s := Set.univ) MeasurableSet.univ
  simp only [Measure.restrict_univ, Set.preimage_univ] at hint
  rw [show (∫ x_lt, G1 x_lt ∂(μ.map Xlt)) = ∫ ω, G1 (Xlt ω) ∂μ from integral_map hXlt.aemeasurable
        (measurable_stepInt (Y := Y) (μ := μ) hf i₀).aestronglyMeasurable,
    show (fun ω ↦ G1 (Xlt ω)) = fun _ ↦ G1 (Xlt ω₀) from
      funext fun _ ↦ congrArg G1 (huniq _ _), integral_const] at hint
  simp only [probReal_univ, one_smul] at hint
  exact Filter.Eventually.of_forall fun x_lt ↦ (congrArg G1 (huniq x_lt (Xlt ω₀))).trans hint

private lemma step_condExpPrefix_succ_ae_eq (hf : Measurable f) {B : ℝ} (hfB : ∀ x, |f x| ≤ B)
    (hY : ∀ j, Measurable (Y j)) {k : ℕ} (hk : k + 1 < n) :
    (fun x_lt ↦ ∫ a, condExpPrefix f Y μ ⟨k + 1, hk⟩ (joinStrictPrefix ⟨k + 1, hk⟩ x_lt a)
        ∂(stepCondKernel Y μ ⟨k + 1, hk⟩ x_lt)) =ᵐ[
      μ.map (fun ω ↦ subVec (strictPrefixFinset ⟨k + 1, hk⟩) (vecY Y ω))]
      fun x_lt ↦ condExpPrefix f Y μ ⟨k, Nat.lt_of_succ_lt hk⟩
        (restrictSubVec (strictPrefixFinset_succ_eq_prefixFinset hk).symm.subset x_lt) := by
  let i₁ : Fin n := ⟨k + 1, hk⟩; let i₀ : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩
  let Xlt₁ := fun ω ↦ subVec (strictPrefixFinset i₁) (vecY Y ω)
  let Xle₀ := fun ω ↦ subVec (prefixFinset i₀) (vecY Y ω)
  have hXlt₁ : Measurable Xlt₁ := (measurable_subVec _).comp (measurable_vecY hY)
  have hXle₀ : Measurable Xle₀ := (measurable_subVec _).comp (measurable_vecY hY)
  let G2 : (∀ j : strictPrefixFinset i₁, β j.1) → ℝ := fun x_lt ↦
    condExpPrefix f Y μ i₀
      (restrictSubVec (strictPrefixFinset_succ_eq_prefixFinset hk).symm.subset x_lt)
  have h2m : Measurable G2 :=
    (stronglyMeasurable_condExpPrefix hf Y μ i₀).measurable.comp (measurable_restrictSubVec _)
  have h1 := integrable_of_abs_le (ν := μ.map Xlt₁) (measurable_stepInt (Y := Y) (μ := μ) hf i₁)
    fun _ ↦ abs_integral_le_of_bound fun _ ↦ abs_condExpPrefix_le hfB Y μ i₁ _
  have h2 := integrable_of_abs_le (ν := μ.map Xlt₁) h2m fun _ ↦ abs_condExpPrefix_le hfB Y μ i₀ _
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ h1 h2 fun s hs _ ↦ ?_
  let s₀ : Set (∀ j : prefixFinset i₀, β j.1) :=
    restrictSubVec (strictPrefixFinset_succ_eq_prefixFinset hk).subset ⁻¹' s
  have hs₀ : MeasurableSet s₀ := (measurable_restrictSubVec _) hs
  rw [setIntegral_stepCondKernel_condExpPrefix hf hfB hY i₁ hs,
    setIntegral_map hs h2m.aestronglyMeasurable hXlt₁.aemeasurable,
    show Xlt₁ ⁻¹' s = Xle₀ ⁻¹' s₀ from rfl,
    show (fun ω ↦ G2 (Xlt₁ ω)) = fun ω ↦ condExpPrefix f Y μ i₀ (Xle₀ ω) from rfl,
    ← setIntegral_map hs₀ (stronglyMeasurable_condExpPrefix hf Y μ i₀).aestronglyMeasurable
      hXle₀.aemeasurable,
    setIntegral_condExpPrefix hf hfB hY i₀ hs₀]

private lemma mgf_condExpPrefix_step_le (hf : Measurable f) {B : ℝ} (hfB : ∀ x, |f x| ≤ B)
    (hY : ∀ j, Measurable (Y j)) {i : Fin n} {di : ℝ} (hdi : 0 ≤ di)
    (hosc_i : ∀ᵐ x_lt ∂(μ.map (fun ω ↦ subVec (strictPrefixFinset i) (vecY Y ω))),
      ∀ᵐ p : β i × β i ∂((stepCondKernel Y μ i x_lt).prod (stepCondKernel Y μ i x_lt)),
        condExpPrefix f Y μ i (joinStrictPrefix i x_lt p.1) -
          condExpPrefix f Y μ i (joinStrictPrefix i x_lt p.2) ≤ di)
    {Z : (∀ j : strictPrefixFinset i, β j.1) → ℝ} (hZm : Measurable Z) (hZB : ∀ x_lt, |Z x_lt| ≤ B)
    (hstep : (fun x_lt ↦ ∫ a, condExpPrefix f Y μ i (joinStrictPrefix i x_lt a)
        ∂(stepCondKernel Y μ i x_lt)) =ᵐ[
      μ.map (fun ω ↦ subVec (strictPrefixFinset i) (vecY Y ω))] Z) (m s : ℝ) :
    ∫ ω, Real.exp (s * (condExpPrefix f Y μ i (subVec (prefixFinset i) (vecY Y ω)) - m)) ∂μ ≤
      Real.exp (s ^ 2 * di ^ 2 / 8) *
        ∫ ω, Real.exp (s * (Z (subVec (strictPrefixFinset i) (vecY Y ω)) - m)) ∂μ := by
  have _ : Nonempty (β i) := nonempty_coord_of_isProbabilityMeasure μ Y i
  let Xlt := fun ω ↦ subVec (strictPrefixFinset i) (vecY Y ω)
  have hXlt : Measurable Xlt := (measurable_subVec _).comp (measurable_vecY hY)
  let FE : (∀ j : strictPrefixFinset i, β j.1) × β i → ℝ :=
    fun p ↦ Real.exp (s * (condExpPrefix f Y μ i (joinStrictPrefix i p.1 p.2) - m))
  have hFEm : Measurable FE := Real.measurable_exp.comp (measurable_const.mul
    (((stronglyMeasurable_condExpPrefix hf Y μ i).measurable.comp
      (measurable_joinStrictPrefix i)).sub measurable_const))
  have hdis := setIntegral_integral_condDistrib (μ := μ) hXlt (hY i) hFEm
    (fun _ ↦ abs_exp_mul_sub_le (abs_condExpPrefix_le hfB Y μ i _))
    (s := Set.univ) MeasurableSet.univ
  simp only [Measure.restrict_univ, Set.preimage_univ] at hdis
  have h_lhs : ∫ ω, Real.exp (s * (condExpPrefix f Y μ i
        (subVec (prefixFinset i) (vecY Y ω)) - m)) ∂μ =
      ∫ x_lt, (∫ a, FE (x_lt, a) ∂(stepCondKernel Y μ i x_lt)) ∂(μ.map Xlt) := by
    rw [show (fun ω ↦ Real.exp (s * (condExpPrefix f Y μ i
          (subVec (prefixFinset i) (vecY Y ω)) - m))) = fun ω ↦ FE (Xlt ω, Y i ω) from
        funext fun ω ↦ congrArg (fun z ↦ Real.exp (s * (condExpPrefix f Y μ i z - m)))
          (joinStrictPrefix_subVec i (vecY Y ω)).symm]
    exact hdis.symm
  have h_hoeff : ∀ᵐ x_lt ∂(μ.map Xlt),
      ∫ a, FE (x_lt, a) ∂(stepCondKernel Y μ i x_lt) ≤
        Real.exp (s ^ 2 * di ^ 2 / 8) * Real.exp (s * (Z x_lt - m)) := by
    filter_upwards [hosc_i, hstep] with x_lt hosc_x hstep_x
    let g : β i → ℝ := fun a ↦ condExpPrefix f Y μ i (joinStrictPrefix i x_lt a)
    have hgm : Measurable g := (stronglyMeasurable_condExpPrefix hf Y μ i).measurable.comp
      ((measurable_joinStrictPrefix i).comp (measurable_const.prodMk measurable_id))
    have h_exp := integral_exp_mul_sub_integral_le_of_ae_sub_le hgm
      (fun a ↦ abs_condExpPrefix_le hfB Y μ i (joinStrictPrefix i x_lt a)) hdi hosc_x s
    have hsplit : (fun a ↦ FE (x_lt, a)) =
        fun a ↦ Real.exp (s * ((∫ a', g a' ∂(stepCondKernel Y μ i x_lt)) - m)) *
          Real.exp (s * (g a - ∫ a', g a' ∂(stepCondKernel Y μ i x_lt))) :=
      funext fun _ ↦ by dsimp [FE, g]; rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, integral_const_mul, mul_comm]
    have hstep_x' : ∫ a', g a' ∂(stepCondKernel Y μ i x_lt) = Z x_lt := hstep_x
    rw [← hstep_x']; exact mul_le_mul_of_nonneg_right h_exp (Real.exp_nonneg _)
  let RE : (∀ j : strictPrefixFinset i, β j.1) → ℝ := fun x_lt ↦ Real.exp (s * (Z x_lt - m))
  have hREm : Measurable RE :=
    Real.measurable_exp.comp (measurable_const.mul (hZm.sub measurable_const))
  have hRE_int := (integrable_of_abs_le (ν := μ.map Xlt) hREm
    fun x_lt ↦ abs_exp_mul_sub_le (hZB x_lt)).const_mul (Real.exp (s ^ 2 * di ^ 2 / 8))
  rw [h_lhs]
  refine (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ Real.exp_nonneg _)
    hRE_int h_hoeff).trans_eq ?_
  rw [integral_const_mul, integral_map hXlt.aemeasurable hREm.aestronglyMeasurable]

private lemma condExpPrefix_last_eq (hn : 0 < n) (x : ∀ j : Fin n, β j) :
    condExpPrefix f Y μ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
      (subVec (prefixFinset ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) x) = f x := by
  let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hmerge : ∀ x_gt, mergePrefixSuffix ilast (subVec (prefixFinset ilast) x) x_gt = x :=
    fun x_gt ↦ funext fun j ↦ mergePrefixSuffix_apply_le ilast _ x_gt
      (Fin.le_iff_val_le_val.mpr (by change j.1 ≤ n - 1; omega))
  rw [condExpPrefix_apply, show (fun x_gt ↦ f (mergePrefixSuffix ilast _ x_gt)) = fun _ ↦ f x
      from funext fun x_gt ↦ congrArg f (hmerge x_gt), integral_const]; simp

private lemma coe_sum_toNNReal_sq_div (hd : ∀ i, 0 ≤ d i) :
    ((∑ i : Fin n, (d i).toNNReal ^ 2 / 4 : ℝ≥0) : ℝ) = (∑ i : Fin n, d i ^ 2) / 4 := by
  push_cast; simp only [Real.coe_toNNReal _ (hd _)]; rw [← Finset.sum_div]

/-- General a.e.-oscillation version of McDiarmid's vertex-exposure martingale sub-Gaussian
bound. -/
theorem mcdiarmid_martingale_hasSubgaussianMGF_of_ae (hf : Measurable f) {B : ℝ}
    (hfB : ∀ x, |f x| ≤ B) (hY : ∀ j, Measurable (Y j)) (hd : ∀ i, 0 ≤ d i)
    (hosc : ∀ i : Fin n, ∀ᵐ x_lt ∂(μ.map (fun ω ↦ subVec (strictPrefixFinset i) (vecY Y ω))),
      ∀ᵐ p : β i × β i ∂((stepCondKernel Y μ i x_lt).prod (stepCondKernel Y μ i x_lt)),
        condExpPrefix f Y μ i (joinStrictPrefix i x_lt p.1) -
          condExpPrefix f Y μ i (joinStrictPrefix i x_lt p.2) ≤ d i) :
    HasSubgaussianMGF (fun ω ↦ f (vecY Y ω) - ∫ ω', f (vecY Y ω') ∂μ)
      (∑ i : Fin n, (d i).toNNReal ^ 2 / 4) μ := by
  let m : ℝ := ∫ ω', f (vecY Y ω') ∂μ
  have hmB : |m| ≤ B := abs_integral_le_of_bound fun ω ↦ hfB (vecY Y ω)
  refine ⟨fun s ↦ integrable_of_abs_le (Real.measurable_exp.comp (measurable_const.mul
      ((hf.comp (measurable_vecY hY)).sub measurable_const)))
    (fun ω ↦ abs_exp_mul_sub_le (hfB (vecY Y ω))), fun s ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
    have hconst : ∀ ω, vecY Y ω = vecY Y ω₀ := fun _ ↦ funext fun j ↦ Fin.elim0 j
    have hm_eq : m = f (vecY Y ω₀) := by
      dsimp [m]; rw [show (fun ω' ↦ f (vecY Y ω')) = fun _ ↦ f (vecY Y ω₀)
        from funext fun ω' ↦ congrArg f (hconst ω'), integral_const]; simp
    rw [mgf, show (fun ω ↦ Real.exp (s * (f (vecY Y ω) - m))) = fun _ ↦ 1 from
      funext fun ω ↦ by rw [hconst ω, hm_eq]; simp, integral_const]; simp
  · have hmgf_ind : ∀ k : ℕ, (hk : k < n) → ∫ ω, Real.exp (s * (condExpPrefix f Y μ ⟨k, hk⟩
          (subVec (prefixFinset ⟨k, hk⟩) (vecY Y ω)) - m)) ∂μ ≤
        Real.exp (s ^ 2 / 8 * ∑ j : Fin n, if j.1 ≤ k then d j ^ 2 else 0) := by
      intro k; induction k with
      | zero =>
        intro hk
        refine (mgf_condExpPrefix_step_le hf hfB hY (hd ⟨0, hk⟩) (hosc ⟨0, hk⟩)
          measurable_const (fun _ ↦ hmB) (step_condExpPrefix_zero_ae_eq hf hfB hY hk) m s
          ).trans_eq ?_
        simp only [sub_self, mul_zero, Real.exp_zero, integral_const, probReal_univ, one_smul,
          mul_one]
        congr 1; rw [show (fun j : Fin n ↦ if j.1 ≤ 0 then d j ^ 2 else 0) =
          fun j : Fin n ↦ if j = ⟨0, hk⟩ then d j ^ 2 else 0 from funext fun j ↦ by
            simp [Fin.ext_iff]]
        simp; ring
      | succ k ih =>
        intro hk
        let i₀ : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩; let i₁ : Fin n := ⟨k + 1, hk⟩
        have hZm : Measurable fun x_lt ↦ condExpPrefix f Y μ i₀
            (restrictSubVec (strictPrefixFinset_succ_eq_prefixFinset hk).symm.subset x_lt) :=
          (stronglyMeasurable_condExpPrefix hf Y μ i₀).measurable.comp (measurable_restrictSubVec _)
        have hstep := mgf_condExpPrefix_step_le hf hfB hY (hd i₁) (hosc i₁) hZm
          (fun _ ↦ abs_condExpPrefix_le hfB Y μ i₀ _)
          (step_condExpPrefix_succ_ae_eq hf hfB hY hk) m s
        refine (hstep.trans (mul_le_mul_of_nonneg_left (ih (Nat.lt_of_succ_lt hk))
          (Real.exp_nonneg _))).trans_eq ?_
        rw [← Real.exp_add]; congr 1
        have hsp : ∀ j : Fin n, (if j.1 ≤ k + 1 then d j ^ 2 else 0) =
            (if j = i₁ then d j ^ 2 else 0) + (if j.1 ≤ k then d j ^ 2 else 0) := fun j ↦ by
          by_cases hjk : j.1 ≤ k
          · have hne : j ≠ i₁ := fun h ↦ by subst h; dsimp [i₁] at hjk; omega
            simp [hjk, hne, Nat.le_succ_of_le hjk]
          · by_cases hjeq : j = i₁
            · subst hjeq; simp [i₁]
            · have hnle : ¬ j.1 ≤ k + 1 := fun h ↦ hjeq (Fin.ext (by dsimp [i₁]; omega))
              simp [hjk, hjeq, hnle]
        simp_rw [hsp, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
    rw [mgf, show (fun ω ↦ Real.exp (s * (f (vecY Y ω) - m))) =
        fun ω ↦ Real.exp (s * (condExpPrefix f Y μ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
          (subVec (prefixFinset ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) (vecY Y ω)) - m))
        from funext fun ω ↦ by rw [condExpPrefix_last_eq (Y := Y) (μ := μ) hn]]
    refine (hmgf_ind (n - 1) (Nat.sub_lt hn Nat.one_pos)).trans_eq ?_
    congr 1; rw [Finset.sum_congr rfl fun j _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h,
      coe_sum_toNNReal_sq_div hd]; ring

/-- General a.e.-oscillation MGF bound for the vertex-exposure martingale. -/
theorem mcdiarmid_martingale_mgf_le_of_ae (hf : Measurable f) {B : ℝ} (hfB : ∀ x, |f x| ≤ B)
    (hY : ∀ j, Measurable (Y j)) (hd : ∀ i, 0 ≤ d i)
    (hosc : ∀ i : Fin n, ∀ᵐ x_lt ∂(μ.map (fun ω ↦ subVec (strictPrefixFinset i) (vecY Y ω))),
      ∀ᵐ p : β i × β i ∂((stepCondKernel Y μ i x_lt).prod (stepCondKernel Y μ i x_lt)),
        condExpPrefix f Y μ i (joinStrictPrefix i x_lt p.1) -
          condExpPrefix f Y μ i (joinStrictPrefix i x_lt p.2) ≤ d i) (s : ℝ) :
    ∫ ω, Real.exp (s * (f (vecY Y ω) - ∫ ω', f (vecY Y ω') ∂μ)) ∂μ ≤
      Real.exp (s ^ 2 / 8 * ∑ i : Fin n, d i ^ 2) := by
  refine ((mcdiarmid_martingale_hasSubgaussianMGF_of_ae hf hfB hY hd hosc).mgf_le s).trans_eq ?_
  congr 1; rw [coe_sum_toNNReal_sq_div hd]; ring

/-- General a.e.-oscillation upper-tail inequality for the vertex-exposure martingale. -/
theorem mcdiarmid_martingale_tail_le_of_ae (hf : Measurable f) {B : ℝ} (hfB : ∀ x, |f x| ≤ B)
    (hY : ∀ j, Measurable (Y j)) (hd : ∀ i, 0 ≤ d i)
    (hosc : ∀ i : Fin n, ∀ᵐ x_lt ∂(μ.map (fun ω ↦ subVec (strictPrefixFinset i) (vecY Y ω))),
      ∀ᵐ p : β i × β i ∂((stepCondKernel Y μ i x_lt).prod (stepCondKernel Y μ i x_lt)),
        condExpPrefix f Y μ i (joinStrictPrefix i x_lt p.1) -
          condExpPrefix f Y μ i (joinStrictPrefix i x_lt p.2) ≤ d i) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ f (vecY Y ω) - ∫ ω', f (vecY Y ω') ∂μ} ≤
      Real.exp (-(2 * t ^ 2) / ∑ i : Fin n, d i ^ 2) := by
  refine ((mcdiarmid_martingale_hasSubgaussianMGF_of_ae hf hfB hY hd hosc).measure_ge_le
    ht.le).trans_eq ?_
  congr 1; rw [coe_sum_toNNReal_sq_div hd]; ring

private lemma exists_abs_le_of_condExpPrefix_osc (hf : Measurable f) (hd : ∀ i, 0 ≤ d i)
    (hosc : ∀ (i : Fin n) (x_lt : ∀ j : strictPrefixFinset i, β j.1) (a b : β i),
      condExpPrefix f Y μ i (joinStrictPrefix i x_lt a) -
        condExpPrefix f Y μ i (joinStrictPrefix i x_lt b) ≤ d i) :
    ∃ B : ℝ, ∀ x : ∀ j : Fin n, β j, |f x| ≤ B := by
  have hind : ∀ m : ℕ, m ≤ n → ∃ C : ℝ, 0 ≤ C ∧
      ∀ x y : ∀ j : Fin n, β j, (∀ j : Fin n, j.1 < n - m → x j = y j) → |f x - f y| ≤ C := by
    intro m; induction m with
    | zero =>
      refine fun _ ↦ ⟨0, le_rfl, fun x y hxy ↦ ?_⟩
      rw [show x = y from funext fun j ↦ hxy j j.2]; simp
    | succ m ih =>
      intro hm; obtain ⟨C, hC0, hC⟩ := ih (Nat.le_of_succ_le hm)
      let i : Fin n := ⟨n - (m + 1), by omega⟩
      have hce_close : ∀ w : ∀ j : Fin n, β j,
          |condExpPrefix f Y μ i (subVec (prefixFinset i) w) - f w| ≤ C := fun w ↦ by
        have hdiff_z : ∀ z : ∀ j : suffixFinset i, β j.1,
            |f (mergePrefixSuffix i (subVec (prefixFinset i) w) z) - f w| ≤ C := fun z ↦
          hC _ _ fun j hj ↦ mergePrefixSuffix_apply_le i _ z
            (Fin.le_iff_val_le_val.mpr (by change j.1 ≤ n - (m + 1); omega))
        have hint_z : Integrable (fun z ↦ f (mergePrefixSuffix i (subVec (prefixFinset i) w) z))
            (suffixCondKernel Y μ i (subVec (prefixFinset i) w)) :=
          integrable_of_abs_le (B := |f w| + C)
            (hf.comp (measurable_mergePrefixSuffix_right i (subVec (prefixFinset i) w))) fun z ↦ by
              linarith [abs_sub_abs_le_abs_sub
                (f (mergePrefixSuffix i (subVec (prefixFinset i) w) z)) (f w), hdiff_z z]
        rw [condExpPrefix_apply,
          show f w = ∫ _z, f w ∂(suffixCondKernel Y μ i (subVec (prefixFinset i) w)) from by simp,
          ← integral_sub hint_z (integrable_const (f w))]
        exact abs_integral_le_of_bound hdiff_z
      refine ⟨d i + 2 * C, by linarith [hd i], fun x y hxy ↦ ?_⟩
      have hxlt : subVec (strictPrefixFinset i) y = subVec (strictPrefixFinset i) x :=
        funext fun ⟨j, hj⟩ ↦ (hxy j (mem_strictPrefixFinset_iff.mp hj)).symm
      have hx_ce := hce_close x; have hy_ce := hce_close y
      rw [← joinStrictPrefix_subVec i x] at hx_ce
      rw [← joinStrictPrefix_subVec i y, hxlt] at hy_ce
      rw [abs_le] at hx_ce hy_ce ⊢
      exact ⟨by linarith [hosc i (subVec (strictPrefixFinset i) x) (y i) (x i)],
        by linarith [hosc i (subVec (strictPrefixFinset i) x) (x i) (y i)]⟩
  obtain ⟨C, _, hC⟩ := hind n le_rfl; obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  refine ⟨|f (vecY Y ω₀)| + C, fun x ↦ ?_⟩
  have h0 := hC x (vecY Y ω₀) fun j hj ↦ False.elim (by omega)
  linarith [abs_sub_abs_le_abs_sub (f x) (f (vecY Y ω₀))]

/-- McDiarmid's vertex-exposure martingale sub-Gaussian MGF property under pointwise conditional
expectation oscillation bounds, with global boundedness of `f` derived automatically. -/
theorem mcdiarmid_martingale_hasSubgaussianMGF (hf : Measurable f) (hY : ∀ j, Measurable (Y j))
    (hd : ∀ i, 0 ≤ d i) (hosc : ∀ (i : Fin n) (x_lt : ∀ j : strictPrefixFinset i, β j.1)
      (a b : β i), condExpPrefix f Y μ i (joinStrictPrefix i x_lt a) -
        condExpPrefix f Y μ i (joinStrictPrefix i x_lt b) ≤ d i) :
    HasSubgaussianMGF (fun ω ↦ f (vecY Y ω) - ∫ ω', f (vecY Y ω') ∂μ)
      (∑ i : Fin n, (d i).toNNReal ^ 2 / 4) μ := by
  obtain ⟨B, hfB⟩ := exists_abs_le_of_condExpPrefix_osc (Y := Y) (μ := μ) hf hd hosc
  exact mcdiarmid_martingale_hasSubgaussianMGF_of_ae hf hfB hY hd fun i ↦
    Filter.Eventually.of_forall fun x_lt ↦ Filter.Eventually.of_forall fun p ↦ hosc i x_lt p.1 p.2

/-- McDiarmid's vertex-exposure martingale MGF inequality under pointwise conditional-expectation
oscillation bounds (requiring no external boundedness hypothesis on `f`). -/
theorem mcdiarmid_martingale_mgf_le (hf : Measurable f) (hY : ∀ j, Measurable (Y j))
    (hd : ∀ i, 0 ≤ d i) (hosc : ∀ (i : Fin n) (x_lt : ∀ j : strictPrefixFinset i, β j.1)
      (a b : β i), condExpPrefix f Y μ i (joinStrictPrefix i x_lt a) -
        condExpPrefix f Y μ i (joinStrictPrefix i x_lt b) ≤ d i) (s : ℝ) :
    ∫ ω, Real.exp (s * (f (vecY Y ω) - ∫ ω', f (vecY Y ω') ∂μ)) ∂μ ≤
      Real.exp (s ^ 2 / 8 * ∑ i : Fin n, d i ^ 2) := by
  refine ((mcdiarmid_martingale_hasSubgaussianMGF hf hY hd hosc).mgf_le s).trans_eq ?_
  congr 1; rw [coe_sum_toNNReal_sq_div hd]; ring

/-- McDiarmid's vertex-exposure martingale upper-tail inequality under pointwise
conditional-expectation oscillation bounds (requiring no external boundedness hypothesis on `f`). -/
theorem mcdiarmid_martingale_tail_le (hf : Measurable f) (hY : ∀ j, Measurable (Y j))
    (hd : ∀ i, 0 ≤ d i) (hosc : ∀ (i : Fin n) (x_lt : ∀ j : strictPrefixFinset i, β j.1)
      (a b : β i), condExpPrefix f Y μ i (joinStrictPrefix i x_lt a) -
        condExpPrefix f Y μ i (joinStrictPrefix i x_lt b) ≤ d i) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ f (vecY Y ω) - ∫ ω', f (vecY Y ω') ∂μ} ≤
      Real.exp (-(2 * t ^ 2) / ∑ i : Fin n, d i ^ 2) := by
  refine ((mcdiarmid_martingale_hasSubgaussianMGF hf hY hd hosc).measure_ge_le ht.le).trans_eq ?_
  congr 1; rw [coe_sum_toNNReal_sq_div hd]; ring

/-- On a nonempty index type `γ`, pairwise oscillation `∀ a b, g a - g b ≤ d` is equivalent to
boundedness above and below of `Set.range g` together with `sSup (Set.range g) - sInf (Set.range g)
≤ d`. -/
theorem forall_sub_le_iff_bdd_and_sSup_sub_sInf_le {γ : Type*} [Nonempty γ] (g : γ → ℝ) (d₀ : ℝ) :
    (∀ a b : γ, g a - g b ≤ d₀) ↔ BddAbove (Set.range g) ∧ BddBelow (Set.range g) ∧
      sSup (Set.range g) - sInf (Set.range g) ≤ d₀ := by
  refine ⟨fun hpair ↦ ?_, fun ⟨hU, hL, hsup⟩ a b ↦ by
    linarith [le_csSup hU ⟨a, rfl⟩, csInf_le hL ⟨b, rfl⟩]⟩
  obtain ⟨a₀⟩ := ‹Nonempty γ›
  refine ⟨⟨g a₀ + d₀, by rintro _ ⟨a, rfl⟩; linarith [hpair a a₀]⟩,
    ⟨g a₀ - d₀, by rintro _ ⟨b, rfl⟩; linarith [hpair a₀ b]⟩, ?_⟩
  have hsup_le : ∀ b : γ, sSup (Set.range g) - d₀ ≤ g b := fun b ↦ by
    linarith [csSup_le (a := g b + d₀) (Set.range_nonempty g)
      (by rintro _ ⟨a, rfl⟩; linarith [hpair a b])]
  linarith [le_csInf (Set.range_nonempty g) (by rintro _ ⟨b, rfl⟩; exact hsup_le b)]

/-- Guarded `sSup - sInf` formulation of McDiarmid's vertex-exposure martingale MGF inequality. -/
theorem mcdiarmid_martingale_mgf_le_of_sSup_sub_sInf (hf : Measurable f)
    (hY : ∀ j, Measurable (Y j)) (hd : ∀ i, 0 ≤ d i)
    (hbddAbove : ∀ (i : Fin n) (x_lt : ∀ j : strictPrefixFinset i, β j.1),
      BddAbove (Set.range fun a ↦ condExpPrefix f Y μ i (joinStrictPrefix i x_lt a)))
    (hbddBelow : ∀ (i : Fin n) (x_lt : ∀ j : strictPrefixFinset i, β j.1),
      BddBelow (Set.range fun b ↦ condExpPrefix f Y μ i (joinStrictPrefix i x_lt b)))
    (hosc : ∀ (i : Fin n) (x_lt : ∀ j : strictPrefixFinset i, β j.1),
      sSup (Set.range fun a ↦ condExpPrefix f Y μ i (joinStrictPrefix i x_lt a)) -
        sInf (Set.range fun b ↦ condExpPrefix f Y μ i (joinStrictPrefix i x_lt b)) ≤ d i) (s : ℝ) :
    ∫ ω, Real.exp (s * (f (vecY Y ω) - ∫ ω', f (vecY Y ω') ∂μ)) ∂μ ≤
      Real.exp (s ^ 2 / 8 * ∑ i : Fin n, d i ^ 2) :=
  mcdiarmid_martingale_mgf_le hf hY hd (fun i x_lt a b ↦ by
    linarith [le_csSup (hbddAbove i x_lt) ⟨a, rfl⟩,
      csInf_le (hbddBelow i x_lt) ⟨b, rfl⟩, hosc i x_lt]) s

/-- Guarded `sSup - sInf` formulation of McDiarmid's vertex-exposure martingale tail inequality. -/
theorem mcdiarmid_martingale_tail_le_of_sSup_sub_sInf (hf : Measurable f)
    (hY : ∀ j, Measurable (Y j)) (hd : ∀ i, 0 ≤ d i)
    (hbddAbove : ∀ (i : Fin n) (x_lt : ∀ j : strictPrefixFinset i, β j.1),
      BddAbove (Set.range fun a ↦ condExpPrefix f Y μ i (joinStrictPrefix i x_lt a)))
    (hbddBelow : ∀ (i : Fin n) (x_lt : ∀ j : strictPrefixFinset i, β j.1),
      BddBelow (Set.range fun b ↦ condExpPrefix f Y μ i (joinStrictPrefix i x_lt b)))
    (hosc : ∀ (i : Fin n) (x_lt : ∀ j : strictPrefixFinset i, β j.1),
      sSup (Set.range fun a ↦ condExpPrefix f Y μ i (joinStrictPrefix i x_lt a)) -
        sInf (Set.range fun b ↦ condExpPrefix f Y μ i (joinStrictPrefix i x_lt b)) ≤ d i)
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ f (vecY Y ω) - ∫ ω', f (vecY Y ω') ∂μ} ≤
      Real.exp (-(2 * t ^ 2) / ∑ i : Fin n, d i ^ 2) :=
  mcdiarmid_martingale_tail_le hf hY hd (fun i x_lt a b ↦ by
    linarith [le_csSup (hbddAbove i x_lt) ⟨a, rfl⟩,
      csInf_le (hbddBelow i x_lt) ⟨b, rfl⟩, hosc i x_lt]) ht

end MartingaleTower
end McDiarmidMartingale
end Papers.arxiv_2110_05374

