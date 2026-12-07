module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Granda, Miguel Flores, "Category
   theory with examples in probability theory", arXiv:2111.13837,
   https://arxiv.org/abs/2111.13837. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Probability.Kernel.Category.Stoch
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

import Mathlib.Probability.Kernel.Integral

/-!
# Stochastic Functions and the Category Stoch

This module formalizes stochastic functions, characteristic and deterministic stochastic
functions, composition of stochastic functions, and the category `Stoch` from Gabriel Granda and
Miguel Flores, *Category theory with examples in probability theory* (`arXiv:2111.13837v2`,
CC0 1.0), Chapter 3 (`03Categorias.tex`, lines 195–489), on Mathlib's `ProbabilityTheory.Kernel`
and `ProbabilityTheory.Stoch`.

## Main declarations

All declarations live in `Papers.arxiv_2111_13837`:

* **Stochastic functions (`Papers.arxiv_2111_13837.StochasticKernel`)**:
  `isMarkovKernel_toReal_mem_Icc`, `isMarkovKernel_toReal_univ`, `isMarkovKernel_apply_iUnion`,
  `isMarkovKernel_toReal_summable`, `isMarkovKernel_toReal_iUnion`, `measurable_toReal_apply`,
  `isMarkovKernel_stochasticFunction_axioms`, `setFunction_empty_eq_zero`,
  `setFunction_summable`, `setFunction_iUnion_ofReal`, `ofSetFunction`, `ofSetFunction_def`,
  `ofSetFunction_apply`, `ofSetFunction_toReal`, `isMarkovKernel_ofSetFunction`,
  `existsUnique_isMarkovKernel_ofSetFunction`.
* **Characteristic and deterministic stochastic functions
  (`Papers.arxiv_2111_13837.StochasticKernel`)**:
  `id_isMarkovKernel`, `id_apply_measurableSet`, `id_apply_toReal`, `measurable_id_apply_toReal`,
  `deterministic_isMarkovKernel`, `deterministic_apply_ite`, `deterministic_apply_toReal`,
  `measurable_deterministic_apply_toReal`, `deterministic_id_eq_id`,
  `deterministic_comp_deterministic_toReal`, `deterministic_comp_deterministic_eq`,
  `deterministic_comp_order_counterexample`.
* **Composition of stochastic functions (`Papers.arxiv_2111_13837.StochasticKernel`)**:
  `comp_apply_lintegral`, `integrable_toReal_comp`, `comp_apply_integral`, `comp_isMarkovKernel`,
  `comp_toReal_mem_Icc`, `comp_toReal_univ`, `comp_apply_iUnion`, `comp_toReal_iUnion`,
  `measurable_comp_toReal`, `deterministic_comp_apply`, `deterministic_comp_toReal`,
  `measurable_deterministic_comp_toReal`.
* **Category `Stoch` and concrete `Bool` witness (`Papers.arxiv_2111_13837.StochCat`)**:
  `of`, `of_def`, `of_obj`, `homMk`, `homMk_def`, `homMk_kernel`, `homEquiv`, `homEquiv_apply`,
  `homEquiv_symm_apply`, `id_kernel`, `comp_kernel`, `id_apply`, `id_toReal`, `comp_apply`,
  `comp_toReal`, `comp_assoc_lintegral`, `comp_assoc_integral`, `assoc_via_category`,
  `assoc_via_integral`, `id_comp_via_dirac`, `id_comp_toReal_via_dirac`, `id_comp_eq`,
  `comp_id_via_indicator`, `comp_id_toReal_via_indicator`, `comp_id_eq`, `boolObj`,
  `boolKernelOne`, `boolKernelOne_def`, `boolKernelOne_apply`, `boolKernelTwo`,
  `boolKernelTwo_def`, `boolKernelTwo_apply`, `boolHomOne`, `boolHomOne_def`,
  `boolHomOne_kernel`, `boolHomTwo`, `boolHomTwo_def`, `boolHomTwo_kernel`,
  `boolKernelOne_not_isDeterministic`, `boolKernelTwo_not_isDeterministic`, `boolHom_comp_eq`,
  `boolHom_comp_toReal`, `boolHom_comp_not_isDeterministic`, `boolHom_comp_not_comm`.

## Source correspondence

* `Capitulos/03Categorias.tex` (`arXiv:2111.13837v2`),
  lines 198–220 (Definition of stochastic function):
  `Papers.arxiv_2111_13837.StochasticKernel.isMarkovKernel_stochasticFunction_axioms`,
  `Papers.arxiv_2111_13837.StochasticKernel.ofSetFunction`,
  `Papers.arxiv_2111_13837.StochasticKernel.existsUnique_isMarkovKernel_ofSetFunction`.
* Lines 224–238 (`\label{ejem:funcaracteristica}`, characteristic stochastic function):
  `Papers.arxiv_2111_13837.StochasticKernel.id_isMarkovKernel`,
  `Papers.arxiv_2111_13837.StochasticKernel.id_apply_measurableSet`,
  `Papers.arxiv_2111_13837.StochasticKernel.id_apply_toReal`,
  `Papers.arxiv_2111_13837.StochasticKernel.measurable_id_apply_toReal`.
* Lines 240–252 (Deterministic stochastic functions):
  `Papers.arxiv_2111_13837.StochasticKernel.deterministic_isMarkovKernel`,
  `Papers.arxiv_2111_13837.StochasticKernel.deterministic_apply_ite`,
  `Papers.arxiv_2111_13837.StochasticKernel.deterministic_apply_toReal`,
  `Papers.arxiv_2111_13837.StochasticKernel.deterministic_id_eq_id`.
* Lines 254–260 and 306–372 (`\label{def:composicionstoch}`, composition of stochastic functions):
  `Papers.arxiv_2111_13837.StochasticKernel.comp_apply_lintegral`,
  `Papers.arxiv_2111_13837.StochasticKernel.integrable_toReal_comp`,
  `Papers.arxiv_2111_13837.StochasticKernel.comp_apply_integral`,
  `Papers.arxiv_2111_13837.StochasticKernel.comp_isMarkovKernel`,
  `Papers.arxiv_2111_13837.StochasticKernel.comp_toReal_mem_Icc`,
  `Papers.arxiv_2111_13837.StochasticKernel.comp_toReal_univ`,
  `Papers.arxiv_2111_13837.StochasticKernel.comp_toReal_iUnion`,
  `Papers.arxiv_2111_13837.StochasticKernel.measurable_comp_toReal`,
  `Papers.arxiv_2111_13837.StochasticKernel.deterministic_comp_apply`,
  `Papers.arxiv_2111_13837.StochasticKernel.deterministic_comp_toReal`.
* Lines 262–304 (Composition of deterministic stochastic functions):
  `Papers.arxiv_2111_13837.StochasticKernel.deterministic_comp_deterministic_toReal`,
  `Papers.arxiv_2111_13837.StochasticKernel.deterministic_comp_deterministic_eq`,
  `Papers.arxiv_2111_13837.StochasticKernel.deterministic_comp_order_counterexample`.
* Lines 376–489 (Category `Stoch`, associativity, and unit laws):
  `Papers.arxiv_2111_13837.StochCat.of`, `Papers.arxiv_2111_13837.StochCat.homMk`,
  `Papers.arxiv_2111_13837.StochCat.homEquiv`,
  `Papers.arxiv_2111_13837.StochCat.comp_assoc_lintegral`,
  `Papers.arxiv_2111_13837.StochCat.comp_assoc_integral`,
  `Papers.arxiv_2111_13837.StochCat.assoc_via_category`,
  `Papers.arxiv_2111_13837.StochCat.assoc_via_integral`,
  `Papers.arxiv_2111_13837.StochCat.id_comp_via_dirac`,
  `Papers.arxiv_2111_13837.StochCat.id_comp_eq`,
  `Papers.arxiv_2111_13837.StochCat.comp_id_via_indicator`,
  `Papers.arxiv_2111_13837.StochCat.comp_id_eq`, plus the concrete `Bool` witness
  `Papers.arxiv_2111_13837.StochCat.boolHom_comp_eq`.
-/

public section

namespace Papers.arxiv_2111_13837

open CategoryTheory MeasureTheory ProbabilityTheory
open scoped ENNReal Function

namespace StochasticKernel

section SetFunctionHelpers

variable {X Y : Type*} [MeasurableSpace Y]

/-- Countable additivity on pairwise disjoint measurable sets forces `T x ∅ = 0`. -/
theorem setFunction_empty_eq_zero
    {T : X → Set Y → ℝ}
    (h_iUnion : ∀ x (F : ℕ → Set Y),
      (∀ n, MeasurableSet (F n)) → Pairwise (Disjoint on F) →
      T x (⋃ n, F n) = ∑' n, T x (F n))
    (x : X) : T x ∅ = 0 := by
  have hconst : T x ∅ = ∑' _ : ℕ, T x ∅ := by
    simpa only [Set.iUnion_empty] using
      h_iUnion x (fun _ ↦ ∅) (fun _ ↦ MeasurableSet.empty) fun _ _ _ ↦ by simp
  by_cases hsum : Summable (fun _ : ℕ ↦ T x ∅)
  · exact tendsto_const_nhds_iff.mp hsum.tendsto_atTop_zero
  · simpa [tsum_eq_zero_of_not_summable hsum] using hconst

/-- Partial-sum boundedness by `1` implies summability of `n ↦ T x (F n)` for pairwise disjoint
measurable sets. -/
theorem setFunction_summable
    {T : X → Set Y → ℝ}
    (h_bounds : ∀ x s, MeasurableSet s → 0 ≤ T x s ∧ T x s ≤ 1)
    (h_iUnion : ∀ x (F : ℕ → Set Y),
      (∀ n, MeasurableSet (F n)) → Pairwise (Disjoint on F) →
      T x (⋃ n, F n) = ∑' n, T x (F n))
    (x : X) {F : ℕ → Set Y} (hF : ∀ n, MeasurableSet (F n)) (hd : Pairwise (Disjoint on F)) :
    Summable fun n ↦ T x (F n) := by
  have h0 : T x ∅ = 0 := setFunction_empty_eq_zero h_iUnion x
  refine summable_of_sum_range_le (c := 1) (fun n ↦ (h_bounds x (F n) (hF n)).1) fun N ↦ ?_
  let G : ℕ → Set Y := fun n ↦ if n < N then F n else ∅
  have hG_meas : ∀ n, MeasurableSet (G n) := fun n ↦ by
    by_cases hn : n < N <;> simp [G, hn, hF n]
  have hG_disj : Pairwise (Disjoint on G) := by
    intro i j hij
    dsimp [Function.onFun, G]
    split_ifs
    · exact hd hij
    · simp
    · simp
    · simp
  have hG_sum : (∑' n, T x (G n)) = ∑ n ∈ Finset.range N, T x (F n) := by
    rw [tsum_eq_sum (s := Finset.range N)]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      simp [G, Finset.mem_range.mp hn]
    · intro n hn
      have hnot : ¬ n < N := by simpa [Finset.mem_range] using hn
      simp [G, hnot, h0]
  calc
    ∑ n ∈ Finset.range N, T x (F n) = ∑' n, T x (G n) := hG_sum.symm
    _ = T x (⋃ n, G n) := (h_iUnion x G hG_meas hG_disj).symm
    _ ≤ 1 := (h_bounds x (⋃ n, G n) (MeasurableSet.iUnion hG_meas)).2

/-- Extended nonnegative countable additivity of `ENNReal.ofReal ∘ T x` on pairwise disjoint
measurable sets. -/
theorem setFunction_iUnion_ofReal
    {T : X → Set Y → ℝ}
    (h_bounds : ∀ x s, MeasurableSet s → 0 ≤ T x s ∧ T x s ≤ 1)
    (h_iUnion : ∀ x (F : ℕ → Set Y),
      (∀ n, MeasurableSet (F n)) → Pairwise (Disjoint on F) →
      T x (⋃ n, F n) = ∑' n, T x (F n))
    (x : X) {F : ℕ → Set Y} (hF : ∀ n, MeasurableSet (F n)) (hd : Pairwise (Disjoint on F)) :
    ENNReal.ofReal (T x (⋃ n, F n)) = ∑' n, ENNReal.ofReal (T x (F n)) := by
  have hsum := setFunction_summable h_bounds h_iUnion x hF hd
  rw [h_iUnion x F hF hd,
    ENNReal.ofReal_tsum_of_nonneg (fun n ↦ (h_bounds x (F n) (hF n)).1) hsum]

end SetFunctionHelpers

section StochasticFunctions

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Every probability assigned by a Markov kernel takes real values in `[0, 1]`. -/
theorem isMarkovKernel_toReal_mem_Icc (κ : Kernel X Y) [IsMarkovKernel κ] (x : X) (s : Set Y) :
    0 ≤ (κ x s).toReal ∧ (κ x s).toReal ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := κ x) (s := s))

/-- Every Markov kernel assigns real probability `1` to the whole codomain `Set.univ`. -/
theorem isMarkovKernel_toReal_univ (κ : Kernel X Y) [IsMarkovKernel κ] (x : X) :
    (κ x Set.univ).toReal = 1 := by
  simp

/-- A kernel is countably additive on pairwise disjoint measurable sets in `ℝ≥0∞`. -/
theorem isMarkovKernel_apply_iUnion (κ : Kernel X Y) (x : X)
    {F : ℕ → Set Y} (hF : ∀ n, MeasurableSet (F n)) (hd : Pairwise (Disjoint on F)) :
    κ x (⋃ n, F n) = ∑' n, κ x (F n) :=
  measure_iUnion hd hF

/-- The real probabilities assigned by a Markov kernel to a pairwise disjoint sequence of
measurable sets are summable. -/
theorem isMarkovKernel_toReal_summable (κ : Kernel X Y) [IsMarkovKernel κ] (x : X)
    {F : ℕ → Set Y} (hF : ∀ n, MeasurableSet (F n)) (hd : Pairwise (Disjoint on F)) :
    Summable fun n ↦ (κ x (F n)).toReal := by
  refine summable_of_sum_range_le (c := 1) (fun _ ↦ ENNReal.toReal_nonneg) fun N ↦ ?_
  have hle : (∑ n ∈ Finset.range N, κ x (F n)) ≤ 1 := by
    calc
      ∑ n ∈ Finset.range N, κ x (F n) = κ x (⋃ n ∈ Finset.range N, F n) := by
        symm
        exact measure_biUnion_finset (fun i _ j _ hij ↦ hd hij) fun i _ ↦ hF i
      _ ≤ κ x Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have hfin : ∀ n ∈ Finset.range N, κ x (F n) ≠ ∞ := fun _ _ ↦ measure_ne_top _ _
  calc
    ∑ n ∈ Finset.range N, (κ x (F n)).toReal = (∑ n ∈ Finset.range N, κ x (F n)).toReal :=
      (ENNReal.toReal_sum hfin).symm
    _ ≤ (1 : ℝ≥0∞).toReal := ENNReal.toReal_mono ENNReal.one_ne_top hle
    _ = 1 := ENNReal.toReal_one

/-- Real-valued countable additivity of a Markov kernel on pairwise disjoint measurable sets. -/
theorem isMarkovKernel_toReal_iUnion (κ : Kernel X Y) [IsMarkovKernel κ] (x : X)
    {F : ℕ → Set Y} (hF : ∀ n, MeasurableSet (F n)) (hd : Pairwise (Disjoint on F)) :
    (κ x (⋃ n, F n)).toReal = ∑' n, (κ x (F n)).toReal := by
  rw [measure_iUnion hd hF, ENNReal.tsum_toReal_eq fun n ↦ measure_ne_top _ _]

/-- For every measurable set `s`, the evaluation map `x ↦ (κ x s).toReal` is measurable. -/
theorem measurable_toReal_apply (κ : Kernel X Y) {s : Set Y} (hs : MeasurableSet s) :
    Measurable fun x ↦ (κ x s).toReal :=
  (κ.measurable_coe hs).ennreal_toReal

/-- Every `κ : Kernel X Y` with `IsMarkovKernel κ` satisfies all four `[0, 1]`-valued
stochastic-function axioms on `(X, Y)`. -/
theorem isMarkovKernel_stochasticFunction_axioms (κ : Kernel X Y) [IsMarkovKernel κ] :
    (∀ x s, 0 ≤ (κ x s).toReal ∧ (κ x s).toReal ≤ 1) ∧
    (∀ x, (κ x Set.univ).toReal = 1) ∧
    (∀ x (F : ℕ → Set Y), (∀ n, MeasurableSet (F n)) → Pairwise (Disjoint on F) →
      (κ x (⋃ n, F n)).toReal = ∑' n, (κ x (F n)).toReal) ∧
    (∀ s, MeasurableSet s → Measurable fun x ↦ (κ x s).toReal) :=
  ⟨fun x s ↦ isMarkovKernel_toReal_mem_Icc κ x s,
    fun x ↦ isMarkovKernel_toReal_univ κ x,
    fun x _ hF hd ↦ isMarkovKernel_toReal_iUnion κ x hF hd,
    fun _ hs ↦ measurable_toReal_apply κ hs⟩

/-- Construct a `Kernel X Y` via `Measure.ofMeasurable` from a real set function
`T : X → Set Y → ℝ` bounded in `[0, 1]` on measurable sets, countably additive on pairwise
disjoint measurable sets, and measurable in `x` on measurable sets. -/
noncomputable def ofSetFunction
    (T : X → Set Y → ℝ)
    (h_bounds : ∀ x s, MeasurableSet s → 0 ≤ T x s ∧ T x s ≤ 1)
    (h_iUnion : ∀ x (F : ℕ → Set Y),
      (∀ n, MeasurableSet (F n)) → Pairwise (Disjoint on F) →
      T x (⋃ n, F n) = ∑' n, T x (F n))
    (h_meas : ∀ s, MeasurableSet s → Measurable fun x ↦ T x s) :
    Kernel X Y where
  toFun x := Measure.ofMeasurable (fun s _ ↦ ENNReal.ofReal (T x s))
    (by rw [setFunction_empty_eq_zero h_iUnion x, ENNReal.ofReal_zero])
    (fun _ hF hd ↦ setFunction_iUnion_ofReal h_bounds h_iUnion x hF hd)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have heq :
        (fun x ↦ Measure.ofMeasurable (fun t _ ↦ ENNReal.ofReal (T x t))
          (by rw [setFunction_empty_eq_zero h_iUnion x, ENNReal.ofReal_zero])
          (fun _ hF hd ↦ setFunction_iUnion_ofReal h_bounds h_iUnion x hF hd) s) =
        fun x ↦ ENNReal.ofReal (T x s) := by
      funext x
      exact Measure.ofMeasurable_apply s hs
    rw [heq]
    exact ENNReal.measurable_ofReal.comp (h_meas s hs)

/-- Unfolding lemma for `StochasticKernel.ofSetFunction` at a point `x : X`. -/
theorem ofSetFunction_def
    (T : X → Set Y → ℝ)
    (h_bounds : ∀ x s, MeasurableSet s → 0 ≤ T x s ∧ T x s ≤ 1)
    (h_iUnion : ∀ x (F : ℕ → Set Y),
      (∀ n, MeasurableSet (F n)) → Pairwise (Disjoint on F) →
      T x (⋃ n, F n) = ∑' n, T x (F n))
    (h_meas : ∀ s, MeasurableSet s → Measurable fun x ↦ T x s)
    (x : X) :
    ofSetFunction T h_bounds h_iUnion h_meas x =
      Measure.ofMeasurable (fun s _ ↦ ENNReal.ofReal (T x s))
        (by rw [setFunction_empty_eq_zero h_iUnion x, ENNReal.ofReal_zero])
        (fun _ hF hd ↦ setFunction_iUnion_ofReal h_bounds h_iUnion x hF hd) := by
  rfl

/-- Evaluation of `StochasticKernel.ofSetFunction` on a measurable set `s` in `ℝ≥0∞`. -/
@[simp, grind =]
theorem ofSetFunction_apply
    (T : X → Set Y → ℝ)
    (h_bounds : ∀ x s, MeasurableSet s → 0 ≤ T x s ∧ T x s ≤ 1)
    (h_iUnion : ∀ x (F : ℕ → Set Y),
      (∀ n, MeasurableSet (F n)) → Pairwise (Disjoint on F) →
      T x (⋃ n, F n) = ∑' n, T x (F n))
    (h_meas : ∀ s, MeasurableSet s → Measurable fun x ↦ T x s)
    (x : X) {s : Set Y} (hs : MeasurableSet s) :
    ofSetFunction T h_bounds h_iUnion h_meas x s = ENNReal.ofReal (T x s) := by
  rw [ofSetFunction_def, Measure.ofMeasurable_apply s hs]

/-- Real-valued evaluation of `StochasticKernel.ofSetFunction` on a measurable set `s` recovers
`T x s`. -/
theorem ofSetFunction_toReal
    (T : X → Set Y → ℝ)
    (h_bounds : ∀ x s, MeasurableSet s → 0 ≤ T x s ∧ T x s ≤ 1)
    (h_iUnion : ∀ x (F : ℕ → Set Y),
      (∀ n, MeasurableSet (F n)) → Pairwise (Disjoint on F) →
      T x (⋃ n, F n) = ∑' n, T x (F n))
    (h_meas : ∀ s, MeasurableSet s → Measurable fun x ↦ T x s)
    (x : X) {s : Set Y} (hs : MeasurableSet s) :
    (ofSetFunction T h_bounds h_iUnion h_meas x s).toReal = T x s := by
  rw [ofSetFunction_apply T h_bounds h_iUnion h_meas x hs,
    ENNReal.toReal_ofReal (h_bounds x s hs).1]

/-- If `T x Set.univ = 1` for all `x`, then `StochasticKernel.ofSetFunction` is a Markov
kernel. -/
theorem isMarkovKernel_ofSetFunction
    (T : X → Set Y → ℝ)
    (h_bounds : ∀ x s, MeasurableSet s → 0 ≤ T x s ∧ T x s ≤ 1)
    (h_univ : ∀ x, T x Set.univ = 1)
    (h_iUnion : ∀ x (F : ℕ → Set Y),
      (∀ n, MeasurableSet (F n)) → Pairwise (Disjoint on F) →
      T x (⋃ n, F n) = ∑' n, T x (F n))
    (h_meas : ∀ s, MeasurableSet s → Measurable fun x ↦ T x s) :
    IsMarkovKernel (ofSetFunction T h_bounds h_iUnion h_meas) where
  isProbabilityMeasure x :=
    ⟨by rw [ofSetFunction_apply T h_bounds h_iUnion h_meas x MeasurableSet.univ,
          h_univ x, ENNReal.ofReal_one]⟩

/-- Any `[0, 1]`-valued set function `T : X → Set Y → ℝ` satisfying the stochastic-function
axioms on measurable sets corresponds to a unique Markov kernel `κ : Kernel X Y` with
`(κ x s).toReal = T x s` on measurable sets `s`. -/
theorem existsUnique_isMarkovKernel_ofSetFunction
    (T : X → Set Y → ℝ)
    (h_bounds : ∀ x s, MeasurableSet s → 0 ≤ T x s ∧ T x s ≤ 1)
    (h_univ : ∀ x, T x Set.univ = 1)
    (h_iUnion : ∀ x (F : ℕ → Set Y),
      (∀ n, MeasurableSet (F n)) → Pairwise (Disjoint on F) →
      T x (⋃ n, F n) = ∑' n, T x (F n))
    (h_meas : ∀ s, MeasurableSet s → Measurable fun x ↦ T x s) :
    ∃! κ : Kernel X Y,
      IsMarkovKernel κ ∧ ∀ x s, MeasurableSet s → (κ x s).toReal = T x s := by
  refine ⟨ofSetFunction T h_bounds h_iUnion h_meas,
    ⟨isMarkovKernel_ofSetFunction T h_bounds h_univ h_iUnion h_meas,
      fun x _ hs ↦ ofSetFunction_toReal T h_bounds h_iUnion h_meas x hs⟩,
    ?_⟩
  rintro κ ⟨hκ, hκ_eq⟩
  ext x s hs
  have h1 : κ x s ≠ ∞ :=
    (((measure_mono (Set.subset_univ s)).trans_eq (hκ.isProbabilityMeasure x).measure_univ).trans_lt
      ENNReal.one_lt_top).ne
  rw [ofSetFunction_apply T h_bounds h_iUnion h_meas x hs, ← ENNReal.ofReal_toReal h1,
    hκ_eq x s hs]

end StochasticFunctions

section CharacteristicAndDeterministic

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- The characteristic (identity/Dirac) kernel `Kernel.id` is a Markov kernel. -/
theorem id_isMarkovKernel : IsMarkovKernel (Kernel.id : Kernel X X) :=
  inferInstance

/-- On a measurable set `s`, `Kernel.id x s` equals the indicator `s.indicator 1 x`. -/
theorem id_apply_measurableSet (x : X) {s : Set X} (hs : MeasurableSet s) :
    (Kernel.id : Kernel X X) x s = s.indicator 1 x := by
  rw [Kernel.id_apply, Measure.dirac_apply' x hs]

/-- On a measurable set `s`, `((Kernel.id : Kernel X X) x s).toReal` equals `1` if `x ∈ s`
and `0` otherwise. -/
theorem id_apply_toReal (x : X) {s : Set X} (hs : MeasurableSet s) [Decidable (x ∈ s)] :
    ((Kernel.id : Kernel X X) x s).toReal = if x ∈ s then 1 else 0 := by
  rw [id_apply_measurableSet x hs]
  by_cases hx : x ∈ s <;> simp [hx]

/-- For every measurable set `s`, `x ↦ ((Kernel.id : Kernel X X) x s).toReal` is measurable. -/
theorem measurable_id_apply_toReal {s : Set X} (hs : MeasurableSet s) :
    Measurable fun x : X ↦ ((Kernel.id : Kernel X X) x s).toReal :=
  measurable_toReal_apply (Kernel.id : Kernel X X) hs

/-- The deterministic kernel induced by a measurable map `f` is a Markov kernel. -/
theorem deterministic_isMarkovKernel {f : X → Y} (hf : Measurable f) :
    IsMarkovKernel (Kernel.deterministic f hf) :=
  Kernel.isMarkovKernel_deterministic hf

/-- On a measurable set `s`, `Kernel.deterministic f hf x s` equals `1` if `f x ∈ s` and `0`
otherwise. -/
theorem deterministic_apply_ite {f : X → Y} (hf : Measurable f) (x : X)
    {s : Set Y} (hs : MeasurableSet s) [Decidable (f x ∈ s)] :
    Kernel.deterministic f hf x s = if f x ∈ s then 1 else 0 := by
  rw [Kernel.deterministic_apply' hf x hs]
  by_cases hx : f x ∈ s <;> simp [hx]

/-- On a measurable set `s`, `(Kernel.deterministic f hf x s).toReal` equals `1` if `f x ∈ s`
and `0` otherwise. -/
theorem deterministic_apply_toReal {f : X → Y} (hf : Measurable f) (x : X)
    {s : Set Y} (hs : MeasurableSet s) [Decidable (f x ∈ s)] :
    (Kernel.deterministic f hf x s).toReal = if f x ∈ s then 1 else 0 := by
  rw [deterministic_apply_ite hf x hs]
  split_ifs <;> simp

/-- For every measurable set `s`, `x ↦ (Kernel.deterministic f hf x s).toReal` is measurable. -/
theorem measurable_deterministic_apply_toReal {f : X → Y} (hf : Measurable f)
    {s : Set Y} (hs : MeasurableSet s) :
    Measurable fun x ↦ (Kernel.deterministic f hf x s).toReal :=
  measurable_toReal_apply (Kernel.deterministic f hf) hs

/-- The deterministic kernel induced by `id` coincides with `Kernel.id`. -/
theorem deterministic_id_eq_id :
    Kernel.deterministic (id : X → X) measurable_id = (Kernel.id : Kernel X X) :=
  rfl

/-- Pointwise real-valued evaluation of the composition of two deterministic kernels
`Kernel.deterministic g hg ∘ₖ Kernel.deterministic f hf`, via Dirac integration on `g ⁻¹' s`. -/
theorem deterministic_comp_deterministic_toReal {f : X → Y} {g : Y → Z}
    (hf : Measurable f) (hg : Measurable g) (x : X) {s : Set Z} (hs : MeasurableSet s)
    [Decidable (g (f x) ∈ s)] :
    ((Kernel.deterministic g hg ∘ₖ Kernel.deterministic f hf) x s).toReal =
      if g (f x) ∈ s then 1 else 0 := by
  classical
  have hind : (fun y ↦ (Kernel.deterministic g hg y s).toReal) = (g ⁻¹' s).indicator 1 := by
    funext y
    rw [deterministic_apply_toReal hg y hs]
    by_cases hy : g y ∈ s <;> simp [hy]
  calc
    ((Kernel.deterministic g hg ∘ₖ Kernel.deterministic f hf) x s).toReal
        = (∫⁻ y, Kernel.deterministic g hg y s ∂Kernel.deterministic f hf x).toReal := by
          rw [Kernel.comp_apply' _ _ x hs]
    _ = ∫ y, (Kernel.deterministic g hg y s).toReal ∂Kernel.deterministic f hf x := by
          symm
          exact integral_toReal ((Kernel.deterministic g hg).measurable_coe hs).aemeasurable
            (ae_of_all _ fun y ↦ measure_lt_top _ _)
    _ = ∫ y, (g ⁻¹' s).indicator 1 y ∂Kernel.deterministic f hf x := by rw [hind]
    _ = (Kernel.deterministic f hf x).real (g ⁻¹' s) :=
          integral_indicator_one (hs.preimage hg)
    _ = (Kernel.deterministic f hf x (g ⁻¹' s)).toReal := Measure.real_def _ _
    _ = if g (f x) ∈ s then 1 else 0 := by
          simpa only [Set.mem_preimage] using deterministic_apply_toReal hf x (hs.preimage hg)

/-- Composition of two deterministic kernels is the deterministic kernel of the composite map. -/
theorem deterministic_comp_deterministic_eq {f : X → Y} {g : Y → Z}
    (hf : Measurable f) (hg : Measurable g) :
    Kernel.deterministic g hg ∘ₖ Kernel.deterministic f hf =
      Kernel.deterministic (g ∘ f) (hg.comp hf) :=
  Kernel.deterministic_comp_deterministic hf hg

/-- Counterexample to the reversed summary equation $\delta_f \circ \delta_g = \delta_{g \circ f}$
printed at `Capitulos/03Categorias.tex`, line 302: taking $f(b) = \mathrm{true}$ and
$g(b) = \neg b$ on `Bool`, we have `δ_f ∘ₖ δ_g ≠ δ_{g ∘ f}` since they disagree on
`(false, {true})`. -/
theorem deterministic_comp_order_counterexample :
    let f : Bool → Bool := fun _ ↦ true
    let g : Bool → Bool := Bool.not
    Kernel.deterministic f measurable_const ∘ₖ Kernel.deterministic g (measurable_of_finite g) ≠
      Kernel.deterministic (g ∘ f) ((measurable_of_finite g).comp measurable_const) := by
  intro f g h
  have hval := congrArg (fun κ : Kernel Bool Bool ↦ κ false {true}) h
  rw [deterministic_comp_deterministic_eq (measurable_of_finite g) measurable_const] at hval
  simp [f, g, Kernel.deterministic_apply' _ _ (measurableSet_singleton true)] at hval

end CharacteristicAndDeterministic

section Composition

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Lebesgue-integral formula for the composition of two kernels. -/
theorem comp_apply_lintegral (U : Kernel Y Z) (T : Kernel X Y) (x : X)
    {s : Set Z} (hs : MeasurableSet s) :
    (U ∘ₖ T) x s = ∫⁻ y, U y s ∂(T x) :=
  Kernel.comp_apply' U T x hs

/-- For Markov kernels `T` and `U`, `y ↦ (U y s).toReal` is `T x`-integrable for every
measurable set `s`. -/
theorem integrable_toReal_comp (U : Kernel Y Z) [IsMarkovKernel U]
    (T : Kernel X Y) [IsMarkovKernel T] (x : X) {s : Set Z} (hs : MeasurableSet s) :
    Integrable (fun y ↦ (U y s).toReal) (T x) := by
  simpa only [Measure.real_def] using Kernel.IsMarkovKernel.integrable (T x) U hs

/-- Bochner-integral evaluation formula for kernel composition, matching the paper's
real-valued integral definition. -/
theorem comp_apply_integral (U : Kernel Y Z) [IsMarkovKernel U] (T : Kernel X Y) (x : X)
    {s : Set Z} (hs : MeasurableSet s) :
    ((U ∘ₖ T) x s).toReal = ∫ y, (U y s).toReal ∂(T x) := by
  rw [Kernel.comp_apply' U T x hs]
  symm
  exact integral_toReal (U.measurable_coe hs).aemeasurable
    (ae_of_all _ fun y ↦ measure_lt_top (U y) s)

/-- The composition of two Markov kernels is a Markov kernel. -/
theorem comp_isMarkovKernel (U : Kernel Y Z) [IsMarkovKernel U]
    (T : Kernel X Y) [IsMarkovKernel T] : IsMarkovKernel (U ∘ₖ T) :=
  inferInstance

/-- Real probabilities of a composite Markov kernel lie in `[0, 1]`. -/
theorem comp_toReal_mem_Icc (U : Kernel Y Z) [IsMarkovKernel U]
    (T : Kernel X Y) [IsMarkovKernel T] (x : X) (s : Set Z) :
    0 ≤ ((U ∘ₖ T) x s).toReal ∧ ((U ∘ₖ T) x s).toReal ≤ 1 :=
  isMarkovKernel_toReal_mem_Icc (U ∘ₖ T) x s

/-- A composite Markov kernel assigns real probability `1` to `Set.univ`. -/
theorem comp_toReal_univ (U : Kernel Y Z) [IsMarkovKernel U]
    (T : Kernel X Y) [IsMarkovKernel T] (x : X) :
    ((U ∘ₖ T) x Set.univ).toReal = 1 :=
  isMarkovKernel_toReal_univ (U ∘ₖ T) x

/-- Countable additivity of a composite kernel in `ℝ≥0∞`. -/
theorem comp_apply_iUnion (U : Kernel Y Z) (T : Kernel X Y) (x : X) {F : ℕ → Set Z}
    (hF : ∀ n, MeasurableSet (F n)) (hd : Pairwise (Disjoint on F)) :
    (U ∘ₖ T) x (⋃ n, F n) = ∑' n, (U ∘ₖ T) x (F n) :=
  isMarkovKernel_apply_iUnion (U ∘ₖ T) x hF hd

/-- Real-valued countable additivity of a composite Markov kernel on pairwise disjoint
measurable sets. -/
theorem comp_toReal_iUnion (U : Kernel Y Z) [IsMarkovKernel U]
    (T : Kernel X Y) [IsMarkovKernel T] (x : X) {F : ℕ → Set Z}
    (hF : ∀ n, MeasurableSet (F n)) (hd : Pairwise (Disjoint on F)) :
    ((U ∘ₖ T) x (⋃ n, F n)).toReal = ∑' n, ((U ∘ₖ T) x (F n)).toReal :=
  isMarkovKernel_toReal_iUnion (U ∘ₖ T) x hF hd

/-- For every measurable set `s`, `x ↦ ((U ∘ₖ T) x s).toReal` is measurable. -/
theorem measurable_comp_toReal (U : Kernel Y Z) (T : Kernel X Y)
    {s : Set Z} (hs : MeasurableSet s) :
    Measurable fun x ↦ ((U ∘ₖ T) x s).toReal :=
  measurable_toReal_apply (U ∘ₖ T) hs

/-- Deterministic pushforward formula for kernel composition in `ℝ≥0∞`. -/
theorem deterministic_comp_apply (T : Kernel X Y) {f : Y → Z} (hf : Measurable f)
    (x : X) {s : Set Z} (hs : MeasurableSet s) :
    (Kernel.deterministic f hf ∘ₖ T) x s = T x (f ⁻¹' s) := by
  rw [Kernel.deterministic_comp_eq_map hf T, Kernel.map_apply' T hf x hs]

/-- Real-valued deterministic pushforward formula for kernel composition. -/
theorem deterministic_comp_toReal (T : Kernel X Y) {f : Y → Z} (hf : Measurable f)
    (x : X) {s : Set Z} (hs : MeasurableSet s) :
    ((Kernel.deterministic f hf ∘ₖ T) x s).toReal = (T x (f ⁻¹' s)).toReal := by
  rw [deterministic_comp_apply T hf x hs]

/-- Measurability of `x ↦ ((Kernel.deterministic f hf ∘ₖ T) x s).toReal` deduced from `T` on
`f ⁻¹' s`. -/
theorem measurable_deterministic_comp_toReal (T : Kernel X Y) {f : Y → Z} (hf : Measurable f)
    {s : Set Z} (hs : MeasurableSet s) :
    Measurable fun x ↦ ((Kernel.deterministic f hf ∘ₖ T) x s).toReal := by
  have heq : (fun x ↦ ((Kernel.deterministic f hf ∘ₖ T) x s).toReal) =
      fun x ↦ (T x (f ⁻¹' s)).toReal := by
    funext x
    exact deterministic_comp_toReal T hf x hs
  rw [heq]
  exact measurable_toReal_apply T (hs.preimage hf)

end Composition

end StochasticKernel

namespace StochCat

universe u

/-- Construct an object of Mathlib's category `Stoch` from a measurable space `X`. -/
abbrev of (X : Type u) [MeasurableSpace X] : Stoch.{u} :=
  ⟨SFinKer.of X⟩

/-- Unfolding lemma for `StochCat.of`. -/
theorem of_def (X : Type u) [MeasurableSpace X] : StochCat.of X = ⟨SFinKer.of X⟩ :=
  rfl

/-- The underlying `SFinKer` object of `StochCat.of X` is `SFinKer.of X`. -/
theorem of_obj (X : Type u) [MeasurableSpace X] : (StochCat.of X).obj = SFinKer.of X :=
  rfl

/-- Bundle a Markov kernel `κ : Kernel X.obj Y.obj` as a morphism `X ⟶ Y` in `Stoch`. -/
def homMk {X Y : Stoch.{u}} (κ : Kernel X.obj Y.obj) [IsMarkovKernel κ] : X ⟶ Y :=
  ⟨⟨κ, inferInstance⟩, inferInstance⟩

/-- Unfolding lemma for `StochCat.homMk`. -/
theorem homMk_def {X Y : Stoch.{u}} (κ : Kernel X.obj Y.obj) [IsMarkovKernel κ] :
    StochCat.homMk κ = ⟨⟨κ, inferInstance⟩, inferInstance⟩ := by
  rfl

/-- The underlying Markov kernel of `StochCat.homMk κ` is `κ`. -/
@[simp, grind =]
theorem homMk_kernel {X Y : Stoch.{u}} (κ : Kernel X.obj Y.obj) [IsMarkovKernel κ] :
    (StochCat.homMk κ).hom.hom = κ := by
  rfl

/-- Equivalence between morphisms `X ⟶ Y` in `Stoch` and Markov kernels from `X.obj` to
`Y.obj`. -/
def homEquiv (X Y : Stoch.{u}) : (X ⟶ Y) ≃ {κ : Kernel X.obj Y.obj // IsMarkovKernel κ} where
  toFun T := ⟨T.hom.hom, T.2⟩
  invFun κ := @StochCat.homMk X Y κ.1 κ.2
  left_inv T := by
    ext : 2
    rfl
  right_inv κ := by
    ext : 1
    rfl

/-- Evaluating `StochCat.homEquiv` returns the underlying Markov kernel. -/
@[simp]
theorem homEquiv_apply {X Y : Stoch.{u}} (T : X ⟶ Y) :
    (StochCat.homEquiv X Y T).1 = T.hom.hom := by
  rfl

/-- Evaluating the inverse of `StochCat.homEquiv` constructs `StochCat.homMk`. -/
@[simp]
theorem homEquiv_symm_apply {X Y : Stoch.{u}}
    (κ : {κ : Kernel X.obj Y.obj // IsMarkovKernel κ}) :
    (StochCat.homEquiv X Y).symm κ = @StochCat.homMk X Y κ.1 κ.2 := by
  rfl

/-- The underlying kernel of the identity morphism `𝟙 X` in `Stoch` is `Kernel.id`. -/
theorem id_kernel (X : Stoch.{u}) : (𝟙 X : X ⟶ X).hom.hom = Kernel.id :=
  rfl

/-- The underlying kernel of categorical composition `T ≫ U` in `Stoch` is `U.hom.hom ∘ₖ
T.hom.hom`. -/
theorem comp_kernel {X Y Z : Stoch.{u}} (T : X ⟶ Y) (U : Y ⟶ Z) :
    (T ≫ U).hom.hom = U.hom.hom ∘ₖ T.hom.hom :=
  rfl

/-- Pointwise evaluation of the identity morphism in `Stoch` on measurable sets. -/
theorem id_apply {X : Stoch.{u}} (x : X.obj) {s : Set X.obj} (hs : MeasurableSet s) :
    (𝟙 X : X ⟶ X).hom.hom x s = s.indicator 1 x :=
  StochasticKernel.id_apply_measurableSet x hs

/-- Real-valued evaluation of the identity morphism in `Stoch` on measurable sets. -/
theorem id_toReal {X : Stoch.{u}} (x : X.obj) {s : Set X.obj} (hs : MeasurableSet s)
    [Decidable (x ∈ s)] :
    ((𝟙 X : X ⟶ X).hom.hom x s).toReal = if x ∈ s then 1 else 0 :=
  StochasticKernel.id_apply_toReal x hs

/-- Lebesgue-integral evaluation of composition `T ≫ U` in `Stoch`. -/
theorem comp_apply {X Y Z : Stoch.{u}} (T : X ⟶ Y) (U : Y ⟶ Z) (x : X.obj)
    {s : Set Z.obj} (hs : MeasurableSet s) :
    (T ≫ U).hom.hom x s = ∫⁻ y, U.hom.hom y s ∂(T.hom.hom x) :=
  StochasticKernel.comp_apply_lintegral U.hom.hom T.hom.hom x hs

/-- Bochner-integral evaluation of composition `T ≫ U` in `Stoch`. -/
theorem comp_toReal {X Y Z : Stoch.{u}} (T : X ⟶ Y) (U : Y ⟶ Z) (x : X.obj)
    {s : Set Z.obj} (hs : MeasurableSet s) :
    ((T ≫ U).hom.hom x s).toReal = ∫ y, (U.hom.hom y s).toReal ∂(T.hom.hom x) :=
  StochasticKernel.comp_apply_integral U.hom.hom T.hom.hom x hs

/-- Explicit double Lebesgue-integral evaluation of both associations `(T ≫ U) ≫ V` and
`T ≫ (U ≫ V)` in `Stoch`. -/
theorem comp_assoc_lintegral {X Y Z W : Stoch.{u}}
    (T : X ⟶ Y) (U : Y ⟶ Z) (V : Z ⟶ W) (x : X.obj) {s : Set W.obj} (hs : MeasurableSet s) :
    ((T ≫ U) ≫ V).hom.hom x s =
      ∫⁻ y, (∫⁻ z, V.hom.hom z s ∂(U.hom.hom y)) ∂(T.hom.hom x) ∧
    (T ≫ (U ≫ V)).hom.hom x s =
      ∫⁻ y, (∫⁻ z, V.hom.hom z s ∂(U.hom.hom y)) ∂(T.hom.hom x) := by
  constructor
  · rw [comp_kernel (T ≫ U) V, Kernel.comp_apply' _ _ x hs, comp_kernel T U,
      Kernel.lintegral_comp _ _ x (V.hom.hom.measurable_coe hs)]
  · rw [comp_kernel T (U ≫ V), Kernel.comp_apply' _ _ x hs]
    refine lintegral_congr fun y ↦ ?_
    rw [comp_kernel U V, Kernel.comp_apply' _ _ y hs]

/-- Explicit double Bochner-integral evaluation of both associations `(T ≫ U) ≫ V` and
`T ≫ (U ≫ V)` in `Stoch`, matching the iterated real-integral proof in the source. -/
theorem comp_assoc_integral {X Y Z W : Stoch.{u}}
    (T : X ⟶ Y) (U : Y ⟶ Z) (V : Z ⟶ W) (x : X.obj) {s : Set W.obj} (hs : MeasurableSet s) :
    (((T ≫ U) ≫ V).hom.hom x s).toReal =
      ∫ y, (∫ z, (V.hom.hom z s).toReal ∂(U.hom.hom y)) ∂(T.hom.hom x) ∧
    ((T ≫ (U ≫ V)).hom.hom x s).toReal =
      ∫ y, (∫ z, (V.hom.hom z s).toReal ∂(U.hom.hom y)) ∂(T.hom.hom x) := by
  have hint : Integrable (fun z ↦ (V.hom.hom z s).toReal) ((U.hom.hom ∘ₖ T.hom.hom) x) :=
    StochasticKernel.integrable_toReal_comp V.hom.hom (U.hom.hom ∘ₖ T.hom.hom) x hs
  constructor
  · rw [comp_toReal (T ≫ U) V x hs, comp_kernel T U, Kernel.integral_comp hint]
  · rw [comp_toReal T (U ≫ V) x hs]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    exact comp_toReal U V y hs

/-- Associativity in `Stoch` via `Category.assoc`. -/
theorem assoc_via_category {X Y Z W : Stoch.{u}}
    (T : X ⟶ Y) (U : Y ⟶ Z) (V : Z ⟶ W) :
    (T ≫ U) ≫ V = T ≫ (U ≫ V) :=
  Category.assoc T U V

/-- Associativity in `Stoch` proved directly from the iterated integral formulas. -/
theorem assoc_via_integral {X Y Z W : Stoch.{u}}
    (T : X ⟶ Y) (U : Y ⟶ Z) (V : Z ⟶ W) :
    (T ≫ U) ≫ V = T ≫ (U ≫ V) := by
  ext x s hs
  exact (comp_assoc_lintegral T U V x hs).1.trans (comp_assoc_lintegral T U V x hs).2.symm

/-- Left identity law in `Stoch` evaluated via Dirac integration. -/
theorem id_comp_via_dirac {X Y : Stoch.{u}} (T : X ⟶ Y) (x : X.obj)
    {s : Set Y.obj} (hs : MeasurableSet s) :
    (𝟙 X ≫ T).hom.hom x s = ∫⁻ y, T.hom.hom y s ∂(Measure.dirac x) ∧
    ∫⁻ y, T.hom.hom y s ∂(Measure.dirac x) = T.hom.hom x s := by
  constructor
  · rw [comp_apply _ _ x hs, id_kernel, Kernel.id_apply]
  · exact lintegral_dirac' x (T.hom.hom.measurable_coe hs)

/-- Real-valued left identity law in `Stoch` evaluated via Dirac integration. -/
theorem id_comp_toReal_via_dirac {X Y : Stoch.{u}} (T : X ⟶ Y) (x : X.obj)
    {s : Set Y.obj} (hs : MeasurableSet s) :
    ((𝟙 X ≫ T).hom.hom x s).toReal = ∫ y, (T.hom.hom y s).toReal ∂(Measure.dirac x) ∧
    ∫ y, (T.hom.hom y s).toReal ∂(Measure.dirac x) = (T.hom.hom x s).toReal := by
  constructor
  · rw [comp_toReal _ _ x hs, id_kernel, Kernel.id_apply]
  · exact integral_dirac' _ x
      (StochasticKernel.measurable_toReal_apply T.hom.hom hs).stronglyMeasurable

/-- Left unit law `𝟙 X ≫ T = T` in `Stoch` via Dirac integration (matching `Category.id_comp`). -/
theorem id_comp_eq {X Y : Stoch.{u}} (T : X ⟶ Y) : 𝟙 X ≫ T = T := by
  ext x s hs
  exact (id_comp_via_dirac T x hs).1.trans (id_comp_via_dirac T x hs).2

/-- Right identity law in `Stoch` evaluated via indicator integration. -/
theorem comp_id_via_indicator {X Y : Stoch.{u}} (T : X ⟶ Y) (x : X.obj)
    {s : Set Y.obj} (hs : MeasurableSet s) :
    (T ≫ 𝟙 Y).hom.hom x s = ∫⁻ y, s.indicator 1 y ∂(T.hom.hom x) ∧
    ∫⁻ y, s.indicator 1 y ∂(T.hom.hom x) = T.hom.hom x s := by
  constructor
  · rw [comp_apply _ _ x hs]
    refine lintegral_congr fun y ↦ ?_
    exact id_apply y hs
  · exact lintegral_indicator_one hs

/-- Real-valued right identity law in `Stoch` evaluated via indicator integration. -/
theorem comp_id_toReal_via_indicator {X Y : Stoch.{u}} (T : X ⟶ Y) (x : X.obj)
    {s : Set Y.obj} (hs : MeasurableSet s) [DecidablePred (· ∈ s)] :
    ((T ≫ 𝟙 Y).hom.hom x s).toReal = ∫ y, (if y ∈ s then (1 : ℝ) else 0) ∂(T.hom.hom x) ∧
    ∫ y, (if y ∈ s then (1 : ℝ) else 0) ∂(T.hom.hom x) = (T.hom.hom x s).toReal := by
  have hind : (fun y ↦ if y ∈ s then (1 : ℝ) else 0) = s.indicator 1 := by
    funext y
    by_cases hy : y ∈ s <;> simp [hy]
  constructor
  · rw [comp_toReal _ _ x hs]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    exact id_toReal y hs
  · rw [hind, integral_indicator_one hs, Measure.real_def]

/-- Right unit law `T ≫ 𝟙 Y = T` in `Stoch` via indicator integration
(matching `Category.comp_id`). -/
theorem comp_id_eq {X Y : Stoch.{u}} (T : X ⟶ Y) : T ≫ 𝟙 Y = T := by
  ext x s hs
  exact (comp_id_via_indicator T x hs).1.trans (comp_id_via_indicator T x hs).2

section BoolWitness

/-- The two-point measurable space `Bool` viewed as an object in Mathlib's category `Stoch`. -/
abbrev boolObj : Stoch.{0} :=
  StochCat.of Bool

/-- First concrete non-deterministic Markov kernel on `Bool`, sending `false` to
`(3/4) δ_false + (1/4) δ_true` and `true` to `(1/2) δ_false + (1/2) δ_true`. -/
noncomputable def boolKernelOne : Kernel Bool Bool :=
  Kernel.boolKernel
    ((3 / 4 : ℝ≥0∞) • Measure.dirac false + (1 / 4 : ℝ≥0∞) • Measure.dirac true)
    ((1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true)

/-- Second concrete non-deterministic Markov kernel on `Bool`, sending `false` to
`(2/3) δ_false + (1/3) δ_true` and `true` to `(1/5) δ_false + (4/5) δ_true`. -/
noncomputable def boolKernelTwo : Kernel Bool Bool :=
  Kernel.boolKernel
    ((2 / 3 : ℝ≥0∞) • Measure.dirac false + (1 / 3 : ℝ≥0∞) • Measure.dirac true)
    ((1 / 5 : ℝ≥0∞) • Measure.dirac false + (4 / 5 : ℝ≥0∞) • Measure.dirac true)

private theorem isProbabilityMeasure_boolMix (a b : ℝ≥0∞) (hab : a + b = 1) :
    IsProbabilityMeasure (a • Measure.dirac false + b • Measure.dirac true) :=
  ⟨by simp [hab]⟩

private theorem ennreal_div_add_div_eq_one (a b c : ℕ) (hc : c ≠ 0) (hab : a + b = c) :
    (a : ℝ≥0∞) / c + (b : ℝ≥0∞) / c = 1 := by
  rw [← ENNReal.add_div, ← Nat.cast_add, hab, ENNReal.div_self (Nat.cast_ne_zero.mpr hc)
    (ENNReal.natCast_ne_top c)]

private theorem boolMix_apply (a b : ℝ≥0∞) (s : Set Bool) [DecidablePred (· ∈ s)] :
    (a • Measure.dirac false + b • Measure.dirac true) s =
      (if false ∈ s then a else 0) + (if true ∈ s then b else 0) := by
  by_cases h0 : false ∈ s <;> by_cases h1 : true ∈ s <;> simp [h0, h1]

private theorem boolMix_lintegral (a b : ℝ≥0∞) (f : Bool → ℝ≥0∞) :
    ∫⁻ y, f y ∂(a • Measure.dirac false + b • Measure.dirac true) =
      a * f false + b * f true := by
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac, smul_eq_mul, smul_eq_mul]

/-- `boolKernelOne` is a Markov kernel. -/
instance instIsMarkovKernelBoolKernelOne : IsMarkovKernel boolKernelOne where
  isProbabilityMeasure b := by
    cases b
    · exact isProbabilityMeasure_boolMix _ _ (by
        simpa using ennreal_div_add_div_eq_one 3 1 4 (by decide) (by decide))
    · exact isProbabilityMeasure_boolMix _ _ (by
        simpa using ennreal_div_add_div_eq_one 1 1 2 (by decide) (by decide))

/-- `boolKernelTwo` is a Markov kernel. -/
instance instIsMarkovKernelBoolKernelTwo : IsMarkovKernel boolKernelTwo where
  isProbabilityMeasure b := by
    cases b
    · exact isProbabilityMeasure_boolMix _ _ (by
        simpa using ennreal_div_add_div_eq_one 2 1 3 (by decide) (by decide))
    · exact isProbabilityMeasure_boolMix _ _ (by
        simpa using ennreal_div_add_div_eq_one 1 4 5 (by decide) (by decide))

/-- Unfolding lemma for `boolKernelOne`. -/
theorem boolKernelOne_def :
    boolKernelOne =
      Kernel.boolKernel
        ((3 / 4 : ℝ≥0∞) • Measure.dirac false + (1 / 4 : ℝ≥0∞) • Measure.dirac true)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true) := by
  rfl

/-- Evaluation of `boolKernelOne` at `b : Bool`. -/
@[simp, grind =]
theorem boolKernelOne_apply (b : Bool) :
    boolKernelOne b =
      if b then (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
      else (3 / 4 : ℝ≥0∞) • Measure.dirac false + (1 / 4 : ℝ≥0∞) • Measure.dirac true := by
  rfl

/-- Unfolding lemma for `boolKernelTwo`. -/
theorem boolKernelTwo_def :
    boolKernelTwo =
      Kernel.boolKernel
        ((2 / 3 : ℝ≥0∞) • Measure.dirac false + (1 / 3 : ℝ≥0∞) • Measure.dirac true)
        ((1 / 5 : ℝ≥0∞) • Measure.dirac false + (4 / 5 : ℝ≥0∞) • Measure.dirac true) := by
  rfl

/-- Evaluation of `boolKernelTwo` at `b : Bool`. -/
@[simp, grind =]
theorem boolKernelTwo_apply (b : Bool) :
    boolKernelTwo b =
      if b then (1 / 5 : ℝ≥0∞) • Measure.dirac false + (4 / 5 : ℝ≥0∞) • Measure.dirac true
      else (2 / 3 : ℝ≥0∞) • Measure.dirac false + (1 / 3 : ℝ≥0∞) • Measure.dirac true := by
  rfl

/-- First concrete non-deterministic morphism `boolObj ⟶ boolObj` in `Stoch`. -/
noncomputable def boolHomOne : boolObj ⟶ boolObj :=
  StochCat.homMk boolKernelOne

/-- Unfolding lemma for `boolHomOne`. -/
theorem boolHomOne_def : boolHomOne = StochCat.homMk boolKernelOne := by
  rfl

/-- Underlying kernel of `boolHomOne`. -/
@[simp, grind =]
theorem boolHomOne_kernel : boolHomOne.hom.hom = boolKernelOne := by
  rfl

/-- Second concrete non-deterministic morphism `boolObj ⟶ boolObj` in `Stoch`. -/
noncomputable def boolHomTwo : boolObj ⟶ boolObj :=
  StochCat.homMk boolKernelTwo

/-- Unfolding lemma for `boolHomTwo`. -/
theorem boolHomTwo_def : boolHomTwo = StochCat.homMk boolKernelTwo := by
  rfl

/-- Underlying kernel of `boolHomTwo`. -/
@[simp, grind =]
theorem boolHomTwo_kernel : boolHomTwo.hom.hom = boolKernelTwo := by
  rfl

private theorem not_isDeterministic_of_false_true (κ : Kernel Bool Bool) (hκ : IsMarkovKernel κ)
    (h0 : κ false {true} ≠ 0) (h1 : κ false {true} ≠ 1) : ¬ IsDeterministic κ := by
  intro hdet
  have hz : IsZeroOneMeasure (κ false) :=
    (Kernel.isDeterministic_iff_isZeroOneMeasure κ).mp hdet false
  rcases hz.zero_one₀ (measurableSet_singleton true) with ha | hb
  · exact h0 ha
  · exact h1 hb

/-- `boolKernelOne` is genuinely non-deterministic (`boolKernelOne false {true} = 1/4 ∉ {0, 1}`). -/
theorem boolKernelOne_not_isDeterministic : ¬ IsDeterministic boolKernelOne := by
  refine not_isDeterministic_of_false_true boolKernelOne inferInstance ?_ ?_ <;>
  · intro h
    have hval : boolKernelOne false {true} = 1 / 4 := by
      simp [boolKernelOne, Measure.dirac_apply']
    have hto := congrArg ENNReal.toReal (hval.symm.trans h)
    norm_num at hto

/-- `boolKernelTwo` is genuinely non-deterministic (`boolKernelTwo false {true} = 1/3 ∉ {0, 1}`). -/
theorem boolKernelTwo_not_isDeterministic : ¬ IsDeterministic boolKernelTwo := by
  refine not_isDeterministic_of_false_true boolKernelTwo inferInstance ?_ ?_ <;>
  · intro h
    have hval : boolKernelTwo false {true} = 1 / 3 := by
      simp [boolKernelTwo, Measure.dirac_apply']
    have hto := congrArg ENNReal.toReal (hval.symm.trans h)
    norm_num at hto

private theorem ennreal_frac_mix {a b c d e : ℝ≥0∞}
    (ha : a ≠ ∞ := by finiteness) (hb : b ≠ ∞ := by finiteness)
    (hc : c ≠ ∞ := by finiteness) (hd : d ≠ ∞ := by finiteness)
    (he : e ≠ ∞ := by finiteness)
    (h : a.toReal * b.toReal + c.toReal * d.toReal = e.toReal) :
    a * b + c * d = e := by
  refine (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ha hb, ENNReal.mul_ne_top hc hd⟩) he).mp ?_
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ha hb) (ENNReal.mul_ne_top hc hd),
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  exact h

/-- Explicit kernel formula for the `Stoch` composition `boolHomOne ≫ boolHomTwo`. -/
theorem boolHom_comp_eq :
    (boolHomOne ≫ boolHomTwo).hom.hom =
      Kernel.boolKernel
        ((11 / 20 : ℝ≥0∞) • Measure.dirac false + (9 / 20 : ℝ≥0∞) • Measure.dirac true)
        ((13 / 30 : ℝ≥0∞) • Measure.dirac false + (17 / 30 : ℝ≥0∞) • Measure.dirac true) := by
  classical
  ext x s hs
  rw [comp_apply boolHomOne boolHomTwo x hs]
  have h11 : (3 / 4 : ℝ≥0∞) * (2 / 3) + (1 / 4) * (1 / 5) = 11 / 20 :=
    ennreal_frac_mix (h := by simp [ENNReal.toReal_div]; norm_num)
  have h9 : (3 / 4 : ℝ≥0∞) * (1 / 3) + (1 / 4) * (4 / 5) = 9 / 20 :=
    ennreal_frac_mix (h := by simp [ENNReal.toReal_div]; norm_num)
  have h13 : (1 / 2 : ℝ≥0∞) * (2 / 3) + (1 / 2) * (1 / 5) = 13 / 30 :=
    ennreal_frac_mix (h := by simp [ENNReal.toReal_div]; norm_num)
  have h17 : (1 / 2 : ℝ≥0∞) * (1 / 3) + (1 / 2) * (4 / 5) = 17 / 30 :=
    ennreal_frac_mix (h := by simp [ENNReal.toReal_div]; norm_num)
  cases x
  · simp only [boolHomOne, boolHomTwo, homMk_kernel, boolKernelOne, boolKernelTwo,
      Kernel.boolKernel_apply, Bool.false_eq_true, ↓reduceIte, boolMix_lintegral, boolMix_apply]
    rw [← h11, ← h9]
    by_cases h0 : false ∈ s <;> by_cases h1 : true ∈ s <;> simp [h0, h1]; ring
  · simp only [boolHomOne, boolHomTwo, homMk_kernel, boolKernelOne, boolKernelTwo,
      Kernel.boolKernel_apply, ↓reduceIte, Bool.false_eq_true, boolMix_lintegral, boolMix_apply]
    rw [← h13, ← h17]
    by_cases h0 : false ∈ s <;> by_cases h1 : true ∈ s <;> simp [h0, h1]; ring

/-- Explicit real-valued transition probabilities for `boolHomOne ≫ boolHomTwo`. -/
theorem boolHom_comp_toReal :
    (((boolHomOne ≫ boolHomTwo).hom.hom false {false}).toReal = 11 / 20) ∧
    (((boolHomOne ≫ boolHomTwo).hom.hom false {true}).toReal = 9 / 20) ∧
    (((boolHomOne ≫ boolHomTwo).hom.hom true {false}).toReal = 13 / 30) ∧
    (((boolHomOne ≫ boolHomTwo).hom.hom true {true}).toReal = 17 / 30) := by
  rw [boolHom_comp_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [Kernel.boolKernel_apply, Bool.false_eq_true, ↓reduceIte, add_apply,
      smul_apply, smul_eq_mul, Measure.dirac_apply, Set.mem_singleton_iff,
      Bool.true_eq_false, mul_one, mul_zero, add_zero, zero_add, Set.indicator_of_mem,
      Set.indicator_of_notMem, not_false_eq_true, Pi.one_apply]
    simp [ENNReal.toReal_div]

/-- The composite morphism `boolHomOne ≫ boolHomTwo` is also genuinely non-deterministic. -/
theorem boolHom_comp_not_isDeterministic :
    ¬ IsDeterministic (boolHomOne ≫ boolHomTwo).hom.hom := by
  refine not_isDeterministic_of_false_true (boolHomOne ≫ boolHomTwo).hom.hom
    (boolHomOne ≫ boolHomTwo).2 ?_ ?_ <;>
  · intro h
    have hval : ((boolHomOne ≫ boolHomTwo).hom.hom false {true}).toReal = 9 / 20 :=
      boolHom_comp_toReal.2.1
    have hto := congrArg ENNReal.toReal h
    rw [hval] at hto
    norm_num at hto

/-- Composition in `Stoch` is non-commutative on the concrete `Bool` witness. -/
theorem boolHom_comp_not_comm : boolHomOne ≫ boolHomTwo ≠ boolHomTwo ≫ boolHomOne := by
  intro h
  have h1 : ((boolHomOne ≫ boolHomTwo).hom.hom false {false}).toReal =
      ((boolHomTwo ≫ boolHomOne).hom.hom false {false}).toReal := by
    rw [h]
  have hL : ((boolHomOne ≫ boolHomTwo).hom.hom false {false}).toReal = 11 / 20 :=
    boolHom_comp_toReal.1
  have hR : ((boolHomTwo ≫ boolHomOne).hom.hom false {false}).toReal = 2 / 3 := by
    rw [comp_apply boolHomTwo boolHomOne false (measurableSet_singleton false)]
    simp only [boolHomOne, boolHomTwo, homMk_kernel, boolKernelOne, boolKernelTwo,
      Kernel.boolKernel_apply, Bool.false_eq_true, ↓reduceIte, boolMix_lintegral]
    have hdir :
        ((3 / 4 : ℝ≥0∞) • Measure.dirac false + (1 / 4 : ℝ≥0∞) • Measure.dirac true) {false} =
          3 / 4 ∧
        ((1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true) {false} =
          1 / 2 := by
      constructor <;> simp [Measure.dirac_apply']
    rw [hdir.1, hdir.2, ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    simp [ENNReal.toReal_div]
    norm_num
  rw [hL, hR] at h1
  norm_num at h1

end BoolWitness

end StochCat

end Papers.arxiv_2111_13837
