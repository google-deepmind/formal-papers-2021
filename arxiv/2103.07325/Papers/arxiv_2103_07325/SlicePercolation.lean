module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lyuben Lichev, "The giant component after
   percolation of product graphs", arXiv:2103.07325v3, https://arxiv.org/abs/2103.07325, DOI:
   https://doi.org/10.1002/jgt.22758. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BoxProductMetric
public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree
public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import PaperLib.Probability.Percolation.GraphPercolation
public import PaperLib.Probability.Percolation.ThinningSprinkling

import PaperLib.Combinatorics.SimpleGraph.BoxProductIsoperimetry
import Papers.arxiv_2103_07325.BranchingBounds
import Papers.arxiv_2103_07325.Defs

/-!
# Degree Concentration, Subcube Slices, Bond Bridges, and FKG Monotonicity

Vertex-degree concentration in `piBoxProd` (Equation (3)), coordinate subcube slice embeddings,
bond-percolation restriction and sprinkling bridges, Harris–FKG monotonicity and conditional lower
bounds, and the disjoint neighbor-seeded coordinate slice family for Lyuben Lichev, *The giant
component after percolation of product graphs* (`arXiv:2103.07325v3`,
`main.tex`), proved under standard Lean axioms.

## Main declarations

- **Degree concentration**: `card_filter_degree_piBoxProd_ge_le_exp_averageDegree_sq`,
  `card_filter_degree_piBoxProd_ge_le_exp`, `card_filter_degree_piBoxProd_le_le_exp`,
  `card_filter_abs_degree_piBoxProd_sub_averageDegree_ge_le_exp_averageDegree_sq`,
  `card_filter_abs_degree_piBoxProd_sub_averageDegree_ge_le_exp`,
  `card_filter_degree_piBoxProd_ge_add_half_le_exp`,
  `card_filter_abs_degree_piBoxProd_sub_averageDegree_ge_half_le_exp`.
- **Slices, bridges & FKG**: `splitCoordConfig`, `piBoxSliceEmbedding`,
  `averageDegree_piBoxProd_le_piBoxSlice_add`, `edgeLift`, `bondRestrict`,
  `measurePreserving_bondRestrict`, `bondOpenGraphEmbedding`, `ncard_bondCluster_le_of_embedding`,
  `iIndepFun_bondRestrict_of_disjoint_range`, `bondUnion`, `map_bondUnion_bondMeasure`,
  `bondMeasure_real_mul_le_inter_of_isUpperSet`, `one_sub_two_mul_compl_le_measureReal_inter_div`,
  `sliceTailCoords`, `sliceNeighborEmbedding`, `disjoint_range_sliceNeighborEmbedding`,
  `degree_sliceTailRoot_ge`, `averageDegree_piBoxProd_le_sliceTail_add`,
  `iIndepFun_bondRestrict_sliceNeighborEmbedding`.

## Source correspondence

`main.tex` (`arXiv:2103.07325v3`): Section 3 (Equation (3), lines 273–277) and
Section 4 (lines 312–316, 358–401, 455–487).
-/

public section

namespace Papers.arxiv_2103_07325

open SimpleGraph MeasureTheory ProbabilityTheory Filter Set
open scoped Finset ENNReal unitInterval

/-! ### 1. Degree Concentration in `piBoxProd` -/

section DegreeConcentration

private noncomputable def uniformFinMeasure (α : Type*) [Fintype α] [MeasurableSpace α] :
    Measure α := (Fintype.card α : ℝ≥0∞)⁻¹ • Measure.sum fun a : α ↦ Measure.dirac a
private lemma isProbabilityMeasure_uniformFinMeasure (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] : IsProbabilityMeasure (uniformFinMeasure α) := ⟨by
  rw [uniformFinMeasure, smul_apply, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)]⟩

private lemma pi_uniformFinMeasure_singleton {n : ℕ} {V : Fin n → Type*} [∀ j, Fintype (V j)]
    [∀ j, Nonempty (V j)] [∀ j, MeasurableSpace (V j)] [∀ j, DiscreteMeasurableSpace (V j)]
    (x : ∀ j, V j) :
    Measure.pi (fun j ↦ uniformFinMeasure (V j)) {x} = (Fintype.card (∀ j, V j) : ℝ≥0∞)⁻¹ := by
  have _ := fun j ↦ isProbabilityMeasure_uniformFinMeasure (V j)
  have hsing : ∀ j, uniformFinMeasure (V j) {x j} = (Fintype.card (V j) : ℝ≥0∞)⁻¹ := fun j ↦ by
    rw [uniformFinMeasure, smul_apply, Measure.sum_apply _ (MeasurableSet.singleton _),
      tsum_fintype, Finset.sum_eq_single_of_mem (x j) (Finset.mem_univ _)]
    · simp [Measure.dirac_apply' _ (MeasurableSet.singleton _)]
    · intro y _ hyx; simp [Measure.dirac_apply' _ (MeasurableSet.singleton _), hyx]
  rw [show ({x} : Set (∀ j, V j)) = Set.univ.pi fun j ↦ {x j} by ext y; simp [funext_iff],
    Measure.pi_pi]
  simp only [hsing, ← ENNReal.prod_inv_distrib fun _ _ _ _ _ ↦ Or.inr (ENNReal.natCast_ne_top _),
    Fintype.card_pi, Nat.cast_prod]

private lemma pi_uniformFinMeasure_real_eq_div {n : ℕ} {V : Fin n → Type*} [∀ j, Fintype (V j)]
    [∀ j, Nonempty (V j)] [∀ j, MeasurableSpace (V j)] [∀ j, DiscreteMeasurableSpace (V j)]
    (q : (∀ j, V j) → Prop) [DecidablePred q] :
    (Measure.pi fun j ↦ uniformFinMeasure (V j)).real {x | q x} =
      (#(Finset.univ.filter q) : ℝ) / (Fintype.card (∀ j, V j) : ℝ) := by
  have _ := fun j ↦ isProbabilityMeasure_uniformFinMeasure (V j)
  rw [measureReal_def, show (Measure.pi fun j ↦ uniformFinMeasure (V j)) {x | q x} =
      (#(Finset.univ.filter q) : ℝ≥0∞) * (Fintype.card (∀ j, V j) : ℝ≥0∞)⁻¹ by
    rw [show {x | q x} = ⋃ x ∈ Finset.univ.filter q, ({x} : Set (∀ j, V j)) by ext x; simp,
      measure_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h) fun x _ ↦
        (show ({x} : Set (∀ j, V j)) = Set.univ.pi fun j ↦ {x j} by ext y; simp [funext_iff]) ▸
          MeasurableSet.univ_pi fun _ ↦ MeasurableSet.singleton _,
      Finset.sum_congr rfl fun x _ ↦ pi_uniformFinMeasure_singleton x, Finset.sum_const,
      nsmul_eq_mul], ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, div_eq_mul_inv]

private lemma integral_pi_uniformFinMeasure_degree {n : ℕ} {V : Fin n → Type*}
    [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)] [∀ j, Nonempty (V j)]
    [∀ j, MeasurableSpace (V j)] [∀ j, DiscreteMeasurableSpace (V j)]
    (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj] :
    (∫ v, ((piBoxProd G).degree v : ℝ) ∂Measure.pi (fun j ↦ uniformFinMeasure (V j))) =
      (piBoxProd G).averageDegree := by
  have _ := fun j ↦ isProbabilityMeasure_uniformFinMeasure (V j)
  rw [integral_fintype Integrable.of_finite]
  simp_rw [fun y : ∀ j, V j ↦ show ((Measure.pi fun j ↦ uniformFinMeasure (V j)).real {y}) •
      ((piBoxProd G).degree y : ℝ) =
        ((piBoxProd G).degree y : ℝ) / (Fintype.card (∀ j, V j) : ℝ) by
    rw [measureReal_def, pi_uniformFinMeasure_singleton y, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, smul_eq_mul, mul_comm, div_eq_mul_inv],
    ← Finset.sum_div, (piBoxProd G).averageDegree_eq_sum_degrees_div]
  congr 2; ext y; rw [degree_piBoxProd_cast_eq_sum, degree_piBoxProd, Nat.cast_sum]

private lemma hasBoundedDifferences_degree_piBoxProd {n : ℕ} {V : Fin n → Type*}
    [∀ j, Fintype (V j)] (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj]
    {C : ℕ} (hmax : ∀ j, (G j).maxDegree ≤ C) :
    HasBoundedDifferences (fun v : ∀ j, V j ↦ ((piBoxProd G).degree v : ℝ)) (fun _ ↦ (C : ℝ)) := by
  rw [show (fun v : ∀ j, V j ↦ ((piBoxProd G).degree v : ℝ)) =
      fun v ↦ ∑ j : Fin n, ((G j).degree (v j) : ℝ) from funext (degree_piBoxProd_cast_eq_sum G)]
  refine hasBoundedDifferences_sum_coord (g := fun j (y : V j) ↦ ((G j).degree y : ℝ))
    (c := fun _ ↦ (C : ℝ)) fun j y y' ↦ ?_
  have hbd : ∀ u : V j, ((G j).degree u : ℝ) ≤ C :=
    fun u ↦ Nat.cast_le.mpr (((G j).degree_le_maxDegree u).trans (hmax j))
  rw [abs_le]; constructor <;> linarith [hbd y, hbd y',
    Nat.cast_nonneg (α := ℝ) ((G j).degree y), Nat.cast_nonneg (α := ℝ) ((G j).degree y')]

private lemma measurable_degree_piBoxProd {n : ℕ} {V : Fin n → Type*} [∀ j, Fintype (V j)]
    [∀ j, MeasurableSpace (V j)] [∀ j, DiscreteMeasurableSpace (V j)]
    (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj] :
    Measurable (fun v : ∀ j, V j ↦ ((piBoxProd G).degree v : ℝ)) := by
  rw [show (fun v : ∀ j, V j ↦ ((piBoxProd G).degree v : ℝ)) =
      fun v ↦ ∑ j : Fin n, ((G j).degree (v j) : ℝ) from funext (degree_piBoxProd_cast_eq_sum G)]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    (measurable_of_countable fun u : V j ↦ ((G j).degree u : ℝ)).comp (measurable_pi_apply j)

private lemma exp_azuma_piBoxProd_le {n : ℕ} (hn : 1 ≤ n) {V : Fin n → Type*} [∀ j, Fintype (V j)]
    [∀ j, DecidableEq (V j)] (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj]
    (hconn : ∀ j, (G j).Connected) (hedge : ∀ j, (G j).edgeSet.Nonempty) {C : ℕ}
    (hmax : ∀ j, (G j).maxDegree ≤ C) (δ k : ℝ) (hk : 0 < k) :
    Real.exp (-δ ^ 2 * (piBoxProd G).averageDegree ^ 2 / (k * (C : ℝ) ^ 2 * (n : ℝ))) ≤
      Real.exp (-δ ^ 2 * (n : ℝ) / (k * (C : ℝ) ^ 2)) := by
  have hC : (0 : ℝ) < C := Nat.cast_pos.mpr (one_le_of_maxDegree_le hn hedge hmax)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine Real.exp_le_exp.mpr ?_
  have heq : -δ ^ 2 * (n : ℝ) / (k * (C : ℝ) ^ 2) =
      -(δ ^ 2 * (n : ℝ) ^ 2 / (k * (C : ℝ) ^ 2 * (n : ℝ))) := by
    field_simp [hn'.ne', hC.ne', hk.ne']
  rw [show -δ ^ 2 * (piBoxProd G).averageDegree ^ 2 / (k * (C : ℝ) ^ 2 * (n : ℝ)) =
      -(δ ^ 2 * (piBoxProd G).averageDegree ^ 2 / (k * (C : ℝ) ^ 2 * (n : ℝ))) by ring, heq]
  exact neg_le_neg (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hn'.le (natCast_le_averageDegree_piBoxProd G hconn hedge) 2) (sq_nonneg δ))
    (by positivity))

private lemma card_filter_degree_tail_pos_le {n : ℕ} {V : Fin n → Type*} [∀ j, Fintype (V j)]
    [∀ j, DecidableEq (V j)] (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj]
    (hconn : ∀ j, (G j).Connected) {C : ℕ} (hmax : ∀ j, (G j).maxDegree ≤ C) {δ : ℝ}
    (hδ : 0 ≤ δ) (sign : Int) (hsign : sign = 1 ∨ sign = -1) :
    (#(Finset.univ.filter fun v : ∀ j, V j ↦ δ * (piBoxProd G).averageDegree ≤
        (sign : ℝ) * (((piBoxProd G).degree v : ℝ) - (piBoxProd G).averageDegree)) : ℝ) ≤
      Real.exp (-δ ^ 2 * (piBoxProd G).averageDegree ^ 2 /
        (2 * (C : ℝ) ^ 2 * (n : ℝ))) * (Fintype.card (∀ j, V j) : ℝ) := by
  classical
  let _ : ∀ j, Nonempty (V j) := fun j ↦ (hconn j).nonempty
  let _ : ∀ j, MeasurableSpace (V j) := fun _ ↦ ⊤
  let _ : ∀ j, DiscreteMeasurableSpace (V j) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  let _ := fun j ↦ isProbabilityMeasure_uniformFinMeasure (V j)
  set dbar : ℝ := (piBoxProd G).averageDegree
  have hmc : (Measure.pi fun j ↦ uniformFinMeasure (V j)).real
      {v : ∀ j, V j | δ * dbar ≤ (sign : ℝ) * (((piBoxProd G).degree v : ℝ) - dbar)} ≤
      Real.exp (-2 * (δ * dbar) ^ 2 / ∑ _i : Fin n, (C : ℝ) ^ 2) := by
    have hε : 0 ≤ δ * dbar := mul_nonneg hδ (piBoxProd G).averageDegree_nonneg
    rcases hsign with rfl | rfl
    · simpa [integral_pi_uniformFinMeasure_degree G] using
        (hasBoundedDifferences_degree_piBoxProd G hmax).measureReal_sub_integral_ge_le
          (fun j ↦ uniformFinMeasure (V j)) (measurable_degree_piBoxProd G) hε
    · have := (hasBoundedDifferences_degree_piBoxProd G hmax).measureReal_sub_integral_le_neg_le
        (fun j ↦ uniformFinMeasure (V j)) (measurable_degree_piBoxProd G) hε
      rw [integral_pi_uniformFinMeasure_degree G] at this; convert this using 2; ext v
      simp only [Set.mem_ofPred_eq, Int.cast_neg, Int.cast_one, neg_one_mul]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [pi_uniformFinMeasure_real_eq_div, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)] at hmc
  refine hmc.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _))
  rw [show (∑ _i : Fin n, (C : ℝ) ^ 2) = (n : ℝ) * (C : ℝ) ^ 2 by simp]
  by_cases h0 : (n : ℝ) * (C : ℝ) ^ 2 = 0
  · simp [h0, show 2 * (C : ℝ) ^ 2 * (n : ℝ) = 0 by linear_combination 2 * h0]
  · have hpos : 0 < (n : ℝ) * (C : ℝ) ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    rw [div_le_div_iff₀ hpos (by linarith)]; nlinarith [sq_nonneg (δ * dbar)]

/-- **Upper-tail degree concentration in `piBoxProd` (`d̄²` form)**. -/
theorem card_filter_degree_piBoxProd_ge_le_exp_averageDegree_sq {n : ℕ} {V : Fin n → Type*}
    [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)] (G : ∀ j, SimpleGraph (V j))
    [∀ j, DecidableRel (G j).Adj] (hconn : ∀ j, (G j).Connected) {C : ℕ}
    (hmax : ∀ j, (G j).maxDegree ≤ C) {δ : ℝ} (hδ : 0 ≤ δ) :
    (#(Finset.univ.filter fun v : ∀ j, V j ↦
        (1 + δ) * (piBoxProd G).averageDegree ≤ ((piBoxProd G).degree v : ℝ)) : ℝ) ≤
      Real.exp (-δ ^ 2 * (piBoxProd G).averageDegree ^ 2 / (2 * (C : ℝ) ^ 2 * (n : ℝ))) *
        (Fintype.card (∀ j, V j) : ℝ) := by
  rw [show (Finset.univ.filter fun v : ∀ j, V j ↦
      (1 + δ) * (piBoxProd G).averageDegree ≤ ((piBoxProd G).degree v : ℝ)) =
      Finset.univ.filter fun v : ∀ j, V j ↦ δ * (piBoxProd G).averageDegree ≤
        ((1 : Int) : ℝ) * (((piBoxProd G).degree v : ℝ) - (piBoxProd G).averageDegree) by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Int.cast_one, one_mul]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩]
  exact card_filter_degree_tail_pos_le G hconn hmax hδ 1 (Or.inl rfl)

/-- **Upper-tail degree concentration in `piBoxProd` (`n` form)**. -/
theorem card_filter_degree_piBoxProd_ge_le_exp {n : ℕ} (hn : 1 ≤ n) {V : Fin n → Type*}
    [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)] (G : ∀ j, SimpleGraph (V j))
    [∀ j, DecidableRel (G j).Adj] (hconn : ∀ j, (G j).Connected)
    (hedge : ∀ j, (G j).edgeSet.Nonempty) {C : ℕ} (hmax : ∀ j, (G j).maxDegree ≤ C) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    (#(Finset.univ.filter fun v : ∀ j, V j ↦
        (1 + δ) * (piBoxProd G).averageDegree ≤ ((piBoxProd G).degree v : ℝ)) : ℝ) ≤
      Real.exp (-δ ^ 2 * (n : ℝ) / (2 * (C : ℝ) ^ 2)) * (Fintype.card (∀ j, V j) : ℝ) :=
  (card_filter_degree_piBoxProd_ge_le_exp_averageDegree_sq G hconn hmax hδ).trans <|
    mul_le_mul_of_nonneg_right (exp_azuma_piBoxProd_le hn G hconn hedge hmax δ 2 zero_lt_two)
      (Nat.cast_nonneg _)

/-- **Lower-tail degree concentration in `piBoxProd`**. -/
theorem card_filter_degree_piBoxProd_le_le_exp {n : ℕ} (hn : 1 ≤ n) {V : Fin n → Type*}
    [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)] (G : ∀ j, SimpleGraph (V j))
    [∀ j, DecidableRel (G j).Adj] (hconn : ∀ j, (G j).Connected)
    (hedge : ∀ j, (G j).edgeSet.Nonempty) {C : ℕ} (hmax : ∀ j, (G j).maxDegree ≤ C) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    (#(Finset.univ.filter fun v : ∀ j, V j ↦
        ((piBoxProd G).degree v : ℝ) ≤ (1 - δ) * (piBoxProd G).averageDegree) : ℝ) ≤
      Real.exp (-δ ^ 2 * (n : ℝ) / (2 * (C : ℝ) ^ 2)) * (Fintype.card (∀ j, V j) : ℝ) := by
  rw [show (Finset.univ.filter fun v : ∀ j, V j ↦
      ((piBoxProd G).degree v : ℝ) ≤ (1 - δ) * (piBoxProd G).averageDegree) =
      Finset.univ.filter fun v : ∀ j, V j ↦ δ * (piBoxProd G).averageDegree ≤
        ((-1 : Int) : ℝ) * (((piBoxProd G).degree v : ℝ) - (piBoxProd G).averageDegree) by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Int.cast_neg, Int.cast_one]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩]
  exact (card_filter_degree_tail_pos_le G hconn hmax hδ (-1) (Or.inr rfl)).trans <|
    mul_le_mul_of_nonneg_right (exp_azuma_piBoxProd_le hn G hconn hedge hmax δ 2 zero_lt_two)
      (Nat.cast_nonneg _)

/-- **Two-sided degree concentration in `piBoxProd` (`d̄²` form)**. -/
theorem card_filter_abs_degree_piBoxProd_sub_averageDegree_ge_le_exp_averageDegree_sq
    {n : ℕ} {V : Fin n → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj]
    (hconn : ∀ j, (G j).Connected) {C : ℕ} (hmax : ∀ j, (G j).maxDegree ≤ C) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    (#(Finset.univ.filter fun v : ∀ j, V j ↦ δ * (piBoxProd G).averageDegree ≤
        |((piBoxProd G).degree v : ℝ) - (piBoxProd G).averageDegree|) : ℝ) ≤
      2 * Real.exp (-δ ^ 2 * (piBoxProd G).averageDegree ^ 2 / (2 * (C : ℝ) ^ 2 * (n : ℝ))) *
        (Fintype.card (∀ j, V j) : ℝ) := by
  classical
  let _ : ∀ j, Nonempty (V j) := fun j ↦ (hconn j).nonempty
  let _ : ∀ j, MeasurableSpace (V j) := fun _ ↦ ⊤
  let _ : ∀ j, DiscreteMeasurableSpace (V j) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  let _ := fun j ↦ isProbabilityMeasure_uniformFinMeasure (V j)
  have hmc := measureReal_abs_sub_integral_ge_le_two_mul_exp (fun j ↦ uniformFinMeasure (V j))
    (measurable_degree_piBoxProd G) (hasBoundedDifferences_degree_piBoxProd G hmax)
    (mul_nonneg hδ (piBoxProd G).averageDegree_nonneg)
  rw [integral_pi_uniformFinMeasure_degree G, pi_uniformFinMeasure_real_eq_div,
    div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)] at hmc
  exact hmc.trans_eq (by
    rw [show (∑ _i : Fin n, (C : ℝ) ^ 2) = (n : ℝ) * (C : ℝ) ^ 2 by simp]; congr 3; ring)

/-- **Two-sided degree concentration in `piBoxProd` (`n` form)**. -/
theorem card_filter_abs_degree_piBoxProd_sub_averageDegree_ge_le_exp
    {n : ℕ} (hn : 1 ≤ n) {V : Fin n → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj] (hconn : ∀ j, (G j).Connected)
    (hedge : ∀ j, (G j).edgeSet.Nonempty) {C : ℕ} (hmax : ∀ j, (G j).maxDegree ≤ C) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    (#(Finset.univ.filter fun v : ∀ j, V j ↦ δ * (piBoxProd G).averageDegree ≤
        |((piBoxProd G).degree v : ℝ) - (piBoxProd G).averageDegree|) : ℝ) ≤
      2 * Real.exp (-δ ^ 2 * (n : ℝ) / (2 * (C : ℝ) ^ 2)) * (Fintype.card (∀ j, V j) : ℝ) :=
  (card_filter_abs_degree_piBoxProd_sub_averageDegree_ge_le_exp_averageDegree_sq
    G hconn hmax hδ).trans <| mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (exp_azuma_piBoxProd_le hn G hconn hedge hmax δ 2 zero_lt_two) (by positivity))
      (Nat.cast_nonneg _)

/-- **Subcritical high-degree set bound**: `|{v | (1 + ε / 2) * d̄ ≤ deg(v)}|`. -/
theorem card_filter_degree_piBoxProd_ge_add_half_le_exp
    {n : ℕ} (hn : 1 ≤ n) {V : Fin n → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj] (hconn : ∀ j, (G j).Connected)
    (hedge : ∀ j, (G j).edgeSet.Nonempty) {C : ℕ} (hmax : ∀ j, (G j).maxDegree ≤ C) {ε : ℝ}
    (hε : 0 ≤ ε) :
    (#(Finset.univ.filter fun v : ∀ j, V j ↦
        (1 + ε / 2) * (piBoxProd G).averageDegree ≤ ((piBoxProd G).degree v : ℝ)) : ℝ) ≤
      Real.exp (-ε ^ 2 * (n : ℝ) / (8 * (C : ℝ) ^ 2)) * (Fintype.card (∀ j, V j) : ℝ) :=
  (card_filter_degree_piBoxProd_ge_le_exp hn G hconn hedge hmax (δ := ε / 2)
    (by linarith)).trans_eq (by congr 2; ring)

/-- **Two-sided half-epsilon degree concentration in `piBoxProd`**. -/
theorem card_filter_abs_degree_piBoxProd_sub_averageDegree_ge_half_le_exp
    {n : ℕ} (hn : 1 ≤ n) {V : Fin n → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj] (hconn : ∀ j, (G j).Connected)
    (hedge : ∀ j, (G j).edgeSet.Nonempty) {C : ℕ} (hmax : ∀ j, (G j).maxDegree ≤ C) {ε : ℝ}
    (hε : 0 ≤ ε) :
    (#(Finset.univ.filter fun v : ∀ j, V j ↦ ε * (piBoxProd G).averageDegree / 2 ≤
        |((piBoxProd G).degree v : ℝ) - (piBoxProd G).averageDegree|) : ℝ) ≤
      2 * Real.exp (-ε ^ 2 * (piBoxProd G).averageDegree ^ 2 / (8 * (C : ℝ) ^ 2 * (n : ℝ))) *
        (Fintype.card (∀ j, V j) : ℝ) ∧
    2 * Real.exp (-ε ^ 2 * (piBoxProd G).averageDegree ^ 2 / (8 * (C : ℝ) ^ 2 * (n : ℝ))) *
        (Fintype.card (∀ j, V j) : ℝ) ≤
      2 * Real.exp (-ε ^ 2 * (n : ℝ) / (8 * (C : ℝ) ^ 2)) * (Fintype.card (∀ j, V j) : ℝ) := by
  refine ⟨?_, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (exp_azuma_piBoxProd_le hn G hconn hedge hmax ε 8 (by positivity)) (by positivity))
    (Nat.cast_nonneg _)⟩
  have hf : (Finset.univ.filter fun v : ∀ j, V j ↦ ε * (piBoxProd G).averageDegree / 2 ≤
      |((piBoxProd G).degree v : ℝ) - (piBoxProd G).averageDegree|) =
      Finset.univ.filter fun v : ∀ j, V j ↦ (ε / 2) * (piBoxProd G).averageDegree ≤
        |((piBoxProd G).degree v : ℝ) - (piBoxProd G).averageDegree| := by
    ext v; simp [div_mul_eq_mul_div]
  exact hf ▸ (card_filter_abs_degree_piBoxProd_sub_averageDegree_ge_le_exp_averageDegree_sq
    G hconn hmax (δ := ε / 2) (by linarith)).trans_eq (by congr 3; ring)

end DegreeConcentration

/-! ### 2. Coordinate-Slice Embeddings and Subgraph Average Degrees -/

section SubcubeSlices

/-- Coordinate-splitting constructor assembling `z` on `J` and `w` on `Jᶜ`. -/
@[nolint defsWithUnderscore]
def splitCoordConfig {n : ℕ} {V : Fin n → Type*} (J : Finset (Fin n))
    (z : ∀ j : J, V j.1) (w : ∀ j : {j : Fin n // j ∉ J}, V j.1) (j : Fin n) : V j :=
  if hj : j ∈ J then z ⟨j, hj⟩ else w ⟨j, hj⟩
theorem splitCoordConfig_def {n : ℕ} {V : Fin n → Type*} (J : Finset (Fin n))
    (z : ∀ j : J, V j.1) (w : ∀ j : {j : Fin n // j ∉ J}, V j.1) (j : Fin n) :
    splitCoordConfig J z w j = if hj : j ∈ J then z ⟨j, hj⟩ else w ⟨j, hj⟩ := by rfl

/-- Canonical graph embedding of `piBoxProd (fun j : J ↦ G j.1)` into `piBoxProd G`. -/
@[nolint defsWithUnderscore]
def piBoxSliceEmbedding {n : ℕ} {V : Fin n → Type*} (G : ∀ j, SimpleGraph (V j))
    (J : Finset (Fin n)) (w : ∀ j : {j : Fin n // j ∉ J}, V j.1) :
    piBoxProd (fun j : J ↦ G j.1) ↪g piBoxProd G where
  toFun z := splitCoordConfig J z w
  inj' z₁ z₂ h := by ext ⟨j, hj⟩; simpa [splitCoordConfig_def, hj] using congrFun h j
  map_rel_iff' {z₁ z₂} := by
    change (piBoxProd G).Adj (splitCoordConfig J z₁ w) (splitCoordConfig J z₂ w) ↔ _
    simp only [piBoxProd_adj]; refine ⟨fun ⟨j, hadj, hrest⟩ ↦ ?_, fun ⟨⟨j, hj⟩, hadj, hrest⟩ ↦ ?_⟩
    · by_cases hj : j ∈ J
      · exact ⟨⟨j, hj⟩, by simpa [splitCoordConfig_def, hj] using hadj, fun ⟨k, hk⟩ hkj ↦ by
          simpa [splitCoordConfig_def, hk] using hrest k fun h ↦ hkj (Subtype.ext h)⟩
      · simp [splitCoordConfig_def, hj] at hadj
    · refine ⟨j, by simpa [splitCoordConfig_def, hj] using hadj, fun k hkj ↦ ?_⟩
      by_cases hk : k ∈ J
      · simpa [splitCoordConfig_def, hk] using hrest ⟨k, hk⟩ fun h ↦ hkj (congrArg Subtype.val h)
      · simp [splitCoordConfig_def, hk]

theorem piBoxSliceEmbedding_apply {n : ℕ} {V : Fin n → Type*} (G : ∀ j, SimpleGraph (V j))
    (J : Finset (Fin n)) (w : ∀ j : {j : Fin n // j ∉ J}, V j.1) (z : ∀ j : J, V j.1) :
    piBoxSliceEmbedding G J w z = splitCoordConfig J z w := by rfl
@[simp, grind =]
theorem piBoxSliceEmbedding_apply_mem {n : ℕ} {V : Fin n → Type*} (G : ∀ j, SimpleGraph (V j))
    (J : Finset (Fin n)) (w : ∀ j : {j : Fin n // j ∉ J}, V j.1) (z : ∀ j : J, V j.1)
    {j : Fin n} (hj : j ∈ J) : piBoxSliceEmbedding G J w z j = z ⟨j, hj⟩ := by
  rw [piBoxSliceEmbedding_apply, splitCoordConfig_def]; simp [hj]
@[simp, grind =]
theorem piBoxSliceEmbedding_apply_notMem {n : ℕ} {V : Fin n → Type*} (G : ∀ j, SimpleGraph (V j))
    (J : Finset (Fin n)) (w : ∀ j : {j : Fin n // j ∉ J}, V j.1) (z : ∀ j : J, V j.1)
    {j : Fin n} (hj : j ∉ J) : piBoxSliceEmbedding G J w z j = w ⟨j, hj⟩ := by
  rw [piBoxSliceEmbedding_apply, splitCoordConfig_def]; simp [hj]
theorem range_piBoxSliceEmbedding {n : ℕ} {V : Fin n → Type*} (G : ∀ j, SimpleGraph (V j))
    (J : Finset (Fin n)) (w : ∀ j : {j : Fin n // j ∉ J}, V j.1) :
    Set.range (piBoxSliceEmbedding G J w) =
      {x : ∀ j, V j | ∀ j : {j : Fin n // j ∉ J}, x j.1 = w j} := by
  ext x; refine ⟨fun ⟨z, hz⟩ ⟨j, hj⟩ ↦ hz ▸ piBoxSliceEmbedding_apply_notMem G J w z hj,
    fun hx ↦ ⟨fun j ↦ x j.1, funext fun j ↦ by
      by_cases hj : j ∈ J
      · exact piBoxSliceEmbedding_apply_mem G J w _ hj
      · rw [piBoxSliceEmbedding_apply_notMem G J w _ hj, hx ⟨j, hj⟩]⟩⟩
theorem disjoint_range_piBoxSliceEmbedding {n : ℕ} {V : Fin n → Type*}
    (G : ∀ j, SimpleGraph (V j)) (J : Finset (Fin n))
    {w₁ w₂ : ∀ j : {j : Fin n // j ∉ J}, V j.1} (hne : w₁ ≠ w₂) :
    Disjoint (Set.range (piBoxSliceEmbedding G J w₁)) (Set.range (piBoxSliceEmbedding G J w₂)) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ hne <| funext fun j ↦ by
    rw [range_piBoxSliceEmbedding] at h1 h2; exact (h1 j).symm.trans (h2 j)
theorem degree_piBoxSlice_eq {n : ℕ} {V : Fin n → Type*} [∀ j, Fintype (V j)]
    (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj] (J : Finset (Fin n))
    (z : ∀ j : J, V j.1) :
    (piBoxProd (fun j : J ↦ G j.1)).degree z = ∑ j : J, (G j.1).degree (z j) := by
  classical simp only [← ncard_neighborSet, ncard_neighborSet_piBoxProd]
theorem degree_piBoxSlice_le {n : ℕ} {V : Fin n → Type*} [∀ j, Fintype (V j)]
    (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj] {C : ℕ}
    (hmax : ∀ j, (G j).maxDegree ≤ C) (J : Finset (Fin n)) (z : ∀ j : J, V j.1) :
    (piBoxProd (fun j : J ↦ G j.1)).degree z ≤ C * J.card :=
  (degree_piBoxSlice_eq G J z).le.trans <|
    (Finset.sum_le_sum fun j _ ↦ ((G j.1).degree_le_maxDegree (z j)).trans (hmax j.1)).trans_eq
      (by simp [mul_comm])
theorem averageDegree_piBoxSlice {n : ℕ} {V : Fin n → Type*} [∀ j, Fintype (V j)]
    [∀ j, DecidableEq (V j)] (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj]
    (hconn : ∀ j, (G j).Connected) (J : Finset (Fin n)) :
    (piBoxProd (fun j : J ↦ G j.1)).averageDegree = ∑ j : J, (G j.1).averageDegree :=
  have _ : ∀ j : J, Nonempty (V j.1) := fun j ↦ (hconn j.1).nonempty
  averageDegree_piBoxProd (fun j : J ↦ G j.1)
theorem natCast_le_averageDegree_piBoxSlice {n : ℕ} {V : Fin n → Type*} [∀ j, Fintype (V j)]
    [∀ j, DecidableEq (V j)] (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj]
    (hconn : ∀ j, (G j).Connected) (hedge : ∀ j, (G j).edgeSet.Nonempty) (J : Finset (Fin n)) :
    (J.card : ℝ) ≤ (piBoxProd (fun j : J ↦ G j.1)).averageDegree := by
  rw [averageDegree_piBoxSlice G hconn J]
  exact (Finset.sum_le_sum fun j _ ↦
    one_le_averageDegree_of_connected_of_edgeSet_nonempty (hconn j.1) (hedge j.1)).trans_eq'
    (by simp)
theorem averageDegree_piBoxProd_le_piBoxSlice_add {n : ℕ} {V : Fin n → Type*}
    [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)] (G : ∀ j, SimpleGraph (V j))
    [∀ j, DecidableRel (G j).Adj] (hconn : ∀ j, (G j).Connected) {C : ℕ}
    (hmax : ∀ j, (G j).maxDegree ≤ C) (J : Finset (Fin n)) :
    (piBoxProd G).averageDegree ≤
      (piBoxProd (fun j : J ↦ G j.1)).averageDegree + (C : ℝ) * ((n - J.card : ℕ) : ℝ) := by
  rw [averageDegree_piBoxProd_of_connected G hconn, averageDegree_piBoxSlice G hconn J,
    ← Finset.sum_sdiff (Finset.subset_univ J) (f := fun j ↦ (G j).averageDegree),
    Finset.sum_coe_sort J fun j ↦ (G j).averageDegree, add_comm]
  exact add_le_add_right ((Finset.sum_le_sum fun j _ ↦
    averageDegree_le_of_maxDegree_le (hmax j)).trans_eq (by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset (Finset.subset_univ J),
      Finset.card_univ, Fintype.card_fin, mul_comm])) _

end SubcubeSlices

/-! ### 3. Bond-Percolation Restriction, Cluster Embedding, and Sprinkling Bridges -/

section BondPercolationBridges

/-- Lifts an edge `e ∈ H.edgeSet` along a graph embedding `φ : H ↪g G` to an edge of `G`. -/
@[nolint defsWithUnderscore]
def edgeLift {U W : Type*} {H : SimpleGraph U} {G : SimpleGraph W} (φ : H ↪g G)
    (e : H.edgeSet) : G.edgeSet :=
  ⟨Sym2.map φ e.1, Sym2.ind (fun _ _ huv ↦ by
    simpa [Sym2.map_mk] using φ.map_adj_iff.mpr huv) e.1 e.2⟩
@[simp, grind =]
theorem coe_edgeLift {U W : Type*} {H : SimpleGraph U} {G : SimpleGraph W} (φ : H ↪g G)
    (e : H.edgeSet) : (edgeLift φ e : Sym2 W) = Sym2.map φ e.1 := by rfl
private lemma edgeLift_mk_eq {U W : Type*} {H : SimpleGraph U} {G : SimpleGraph W} (φ : H ↪g G)
    {u v : U} {h₁ : s(u, v) ∈ H.edgeSet} (h₂ : s(φ u, φ v) ∈ G.edgeSet) :
    edgeLift φ ⟨s(u, v), h₁⟩ = ⟨s(φ u, φ v), h₂⟩ :=
  Subtype.ext (by simp [coe_edgeLift, Sym2.map_mk])
@[simp, grind =]
theorem edgeLift_mk {U W : Type*} {H : SimpleGraph U} {G : SimpleGraph W} (φ : H ↪g G)
    {u v : U} (h : H.Adj u v) : edgeLift φ ⟨s(u, v), H.mem_edgeSet.mpr h⟩ =
      ⟨s(φ u, φ v), G.mem_edgeSet.mpr (φ.map_adj_iff.mpr h)⟩ := edgeLift_mk_eq φ _
theorem edgeLift_injective {U W : Type*} {H : SimpleGraph U} {G : SimpleGraph W} (φ : H ↪g G) :
    Function.Injective (edgeLift φ) := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
  Subtype.ext ((Sym2.map.injective φ.injective) (congrArg Subtype.val h))

/-- Restricts a bond configuration `ω : G.edgeSet → Bool` along `φ : H ↪g G`. -/
@[nolint defsWithUnderscore]
def bondRestrict {U W : Type*} {H : SimpleGraph U} {G : SimpleGraph W} (φ : H ↪g G)
    (ω : G.edgeSet → Bool) : H.edgeSet → Bool := fun e ↦ ω (edgeLift φ e)
theorem bondRestrict_def {U W : Type*} {H : SimpleGraph U} {G : SimpleGraph W} (φ : H ↪g G)
    (ω : G.edgeSet → Bool) : bondRestrict φ ω = fun e ↦ ω (edgeLift φ e) := by rfl
@[simp, grind =]
theorem bondRestrict_apply {U W : Type*} {H : SimpleGraph U} {G : SimpleGraph W} (φ : H ↪g G)
    (ω : G.edgeSet → Bool) (e : H.edgeSet) : bondRestrict φ ω e = ω (edgeLift φ e) := by rfl
theorem measurable_bondRestrict {U W : Type*} {H : SimpleGraph U} {G : SimpleGraph W}
    (φ : H ↪g G) : Measurable (bondRestrict φ) :=
  Measurable.of_eval fun e ↦ measurable_pi_apply (edgeLift φ e)
theorem bondRestrict_mono {U W : Type*} {H : SimpleGraph U} {G : SimpleGraph W} (φ : H ↪g G) :
    Monotone (bondRestrict φ) := fun _ _ h e ↦ h (edgeLift φ e)

/-- Pushing `G.bondMeasure p` forward along `bondRestrict φ` yields `H.bondMeasure p`. -/
theorem map_bondRestrict_bondMeasure {U W : Type*} {H : SimpleGraph U} {G : SimpleGraph W}
    (φ : H ↪g G) (p : unitInterval) :
    (G.bondMeasure p).map (bondRestrict φ) = H.bondMeasure p := by
  simp only [bondMeasure_def]; exact map_precomp_bernoulliHomMeasure (edgeLift_injective φ) p

/-- `bondRestrict φ` is measure-preserving from `G.bondMeasure p` to `H.bondMeasure p`. -/
theorem measurePreserving_bondRestrict {U W : Type*} {H : SimpleGraph U} {G : SimpleGraph W}
    (φ : H ↪g G) (p : unitInterval) :
    MeasurePreserving (bondRestrict φ) (G.bondMeasure p) (H.bondMeasure p) :=
  ⟨measurable_bondRestrict φ, map_bondRestrict_bondMeasure φ p⟩

/-- Lifting `φ : H ↪g G` to an embedding of open bond subgraphs. -/
@[nolint defsWithUnderscore]
def bondOpenGraphEmbedding {U W : Type*} {H : SimpleGraph U} {G : SimpleGraph W} (φ : H ↪g G)
    (ω : G.edgeSet → Bool) : H.bondOpenGraph (bondRestrict φ ω) ↪g G.bondOpenGraph ω where
  toEmbedding := φ.toEmbedding
  map_rel_iff' {u v} := by
    simp only [bondOpenGraph_adj, RelEmbedding.coe_toEmbedding]
    refine ⟨fun ⟨hG, hω⟩ ↦ ⟨φ.map_adj_iff.mp hG, ?_⟩,
      fun ⟨hH, hω⟩ ↦ ⟨φ.map_adj_iff.mpr hH, ?_⟩⟩
    · rw [bondRestrict_apply, edgeLift_mk_eq φ (G.mem_edgeSet.mpr hG)]; exact hω
    · rw [bondRestrict_apply, edgeLift_mk_eq φ (G.mem_edgeSet.mpr (φ.map_adj_iff.mpr hH))] at hω
      exact hω
@[simp, grind =]
theorem bondOpenGraphEmbedding_apply {U W : Type*} {H : SimpleGraph U} {G : SimpleGraph W}
    (φ : H ↪g G) (ω : G.edgeSet → Bool) (u : U) : bondOpenGraphEmbedding φ ω u = φ u := by rfl

/-- Open cluster embedding: `φ '' H.bondCluster (bondRestrict φ ω) u ⊆ G.bondCluster ω (φ u)`. -/
theorem image_bondCluster_subset_bondCluster {U W : Type*} {H : SimpleGraph U} {G : SimpleGraph W}
    (φ : H ↪g G) (ω : G.edgeSet → Bool) (u : U) :
    φ '' H.bondCluster (bondRestrict φ ω) u ⊆ G.bondCluster ω (φ u) := by
  rintro _ ⟨x, hx, rfl⟩; rw [mem_bondCluster] at hx ⊢
  exact hx.map (bondOpenGraphEmbedding φ ω).toHom

/-- Cardinality of the embedded cluster image equals the cluster cardinality in `H`. -/
theorem ncard_image_bondCluster {U W : Type*} {H : SimpleGraph U} {G : SimpleGraph W}
    (φ : H ↪g G) (ω : G.edgeSet → Bool) (u : U) :
    (φ '' H.bondCluster (bondRestrict φ ω) u).ncard =
      (H.bondCluster (bondRestrict φ ω) u).ncard := Set.ncard_image_of_injective _ φ.injective

/-- Cluster-cardinality monotonicity along a graph embedding `φ : H ↪g G` on finite graphs. -/
theorem ncard_bondCluster_le_of_embedding {U W : Type*} [Finite W] {H : SimpleGraph U}
    {G : SimpleGraph W} (φ : H ↪g G) (ω : G.edgeSet → Bool) (u : U) :
    (H.bondCluster (bondRestrict φ ω) u).ncard ≤ (G.bondCluster ω (φ u)).ncard :=
  (ncard_image_bondCluster φ ω u).symm.trans_le <|
    Set.ncard_le_ncard (image_bondCluster_subset_bondCluster φ ω u) (Set.toFinite _)

/-- The image `φ '' H.bondCluster (bondRestrict φ ω) u` is connected in `G.bondOpenGraph ω`. -/
theorem connected_induce_image_bondCluster {U W : Type*} {H : SimpleGraph U} {G : SimpleGraph W}
    (φ : H ↪g G) (ω : G.edgeSet → Bool) (u : U) :
    ((G.bondOpenGraph ω).induce (φ '' H.bondCluster (bondRestrict φ ω) u)).Connected := by
  classical
  have hconnH : ((H.bondOpenGraph (bondRestrict φ ω)).induce
      (H.bondCluster (bondRestrict φ ω) u)).Connected := by
    have _ : Nonempty (H.bondCluster (bondRestrict φ ω) u) := ⟨⟨u, self_mem_bondCluster _ _ _⟩⟩
    refine ⟨fun a b ↦ ?_⟩
    have ha := (H.mem_bondCluster (bondRestrict φ ω) u a.1).mp a.2
    obtain ⟨p⟩ := ha.symm.trans ((H.mem_bondCluster (bondRestrict φ ω) u b.1).mp b.2)
    exact ⟨p.induce _ fun v hv ↦
      (H.mem_bondCluster (bondRestrict φ ω) u v).mpr (ha.trans ⟨p.takeUntil v hv⟩)⟩
  refine hconnH.map { toFun := fun x ↦ ⟨φ x.1, Set.mem_image_of_mem φ x.2⟩
                      map_rel' := fun h ↦ (bondOpenGraphEmbedding φ ω).map_adj_iff.mpr h } ?_
  rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩

/-- **Edge-disjoint slice independence**: embeddings with pairwise disjoint lifted edge sets yield
mutually independent restricted bond configurations under `G.bondMeasure p`. -/
theorem iIndepFun_bondRestrict_of_disjoint_edgeLift {ι W : Type*} {U : ι → Type*}
    {H : ∀ i, SimpleGraph (U i)} {G : SimpleGraph W} (φ : ∀ i, H i ↪g G)
    (hdisj : Pairwise fun i₁ i₂ ↦
      Disjoint (Set.range (edgeLift (φ i₁))) (Set.range (edgeLift (φ i₂))))
    (p : unitInterval) :
    iIndepFun (fun i (ω : G.edgeSet → Bool) ↦ bondRestrict (φ i) ω) (G.bondMeasure p) := by
  classical
  have _ : IsProbabilityMeasure (G.bondMeasure p) := inferInstance
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have hs : ∀ i ∈ s, MeasurableSet (sets i) := fun i hi ↦ hsets i (Finset.mem_insert_of_mem hi)
    let Ta := Set.range (edgeLift (φ a)); let Ts := ⋃ i ∈ s, Set.range (edgeLift (φ i))
    have hind : IndepFun (fun ω : G.edgeSet → Bool ↦ Ta.domRestrict ω)
        (fun ω : G.edgeSet → Bool ↦ Ts.domRestrict ω) (G.bondMeasure p) := by
      rw [bondMeasure_def, bernoulliHomMeasure_def]
      exact indepFun_domRestrict_bernoulliProdMeasure _
        (Set.disjoint_iUnion₂_right.mpr fun i hi ↦ hdisj fun h ↦ has (h ▸ hi))
    let ga : (Ta → Bool) → ((H a).edgeSet → Bool) := fun z e ↦ z ⟨edgeLift (φ a) e, e, rfl⟩
    let gs : (Ts → Bool) → (G.edgeSet → Bool) := fun z e ↦ if he : e ∈ Ts then z ⟨e, he⟩ else false
    have hga : Measurable ga := Measurable.of_eval fun _ ↦ measurable_pi_apply _
    have hgs : Measurable gs := Measurable.of_eval fun e ↦ by
      by_cases he : e ∈ Ts
      · rw [show (fun z : Ts → Bool ↦ gs z e) = fun z ↦ z ⟨e, he⟩ from funext fun z ↦ by
          simp [gs, he]]; exact measurable_pi_apply _
      · rw [show (fun z : Ts → Bool ↦ gs z e) = fun _ ↦ false from funext fun z ↦ by
          simp [gs, he]]; exact measurable_const
    let B : Set (G.edgeSet → Bool) := ⋂ i ∈ s, (fun ω ↦ bondRestrict (φ i) ω) ⁻¹' sets i
    have hB_mem : B = (gs ∘ Ts.domRestrict) ⁻¹' B := by
      ext ω; simp only [Set.mem_preimage, Set.mem_iInter, Function.comp_apply, B]
      refine forall₂_congr fun i hi ↦ ?_
      rw [show bondRestrict (φ i) (gs (Ts.domRestrict ω)) = bondRestrict (φ i) ω from funext fun e ↦
        by have hsub : edgeLift (φ i) e ∈ Ts := Set.mem_iUnion₂.mpr ⟨i, hi, e, rfl⟩
           simp [bondRestrict_apply, gs, hsub]]
    rw [Finset.set_biInter_insert, Finset.prod_insert has]
    have hA : (fun ω ↦ bondRestrict (φ a) ω) ⁻¹' sets a = (ga ∘ Ta.domRestrict) ⁻¹' sets a := rfl
    change (G.bondMeasure p) (((fun ω ↦ bondRestrict (φ a) ω) ⁻¹' sets a) ∩ B) =
      (G.bondMeasure p) ((fun ω ↦ bondRestrict (φ a) ω) ⁻¹' sets a) * ∏ x ∈ s, _
    rw [hA, hB_mem, (hind.comp hga hgs).measure_inter_preimage_eq_mul _ _
      (hsets a (Finset.mem_insert_self a s)) (Finset.measurableSet_biInter s fun i hi ↦
        (hs i hi).preimage (measurable_bondRestrict _)), ← hA, ← hB_mem, ih hs]

/-- Disjoint vertex-set ranges imply disjoint lifted edge sets, so `bondRestrict (φ i)` are
mutually independent under `G.bondMeasure p`. -/
theorem iIndepFun_bondRestrict_of_disjoint_range {ι W : Type*} {U : ι → Type*}
    {H : ∀ i, SimpleGraph (U i)} {G : SimpleGraph W} (φ : ∀ i, H i ↪g G)
    (hdisj : Pairwise fun i₁ i₂ ↦ Disjoint (Set.range (φ i₁)) (Set.range (φ i₂)))
    (p : unitInterval) :
    iIndepFun (fun i (ω : G.edgeSet → Bool) ↦ bondRestrict (φ i) ω) (G.bondMeasure p) := by
  refine iIndepFun_bondRestrict_of_disjoint_edgeLift φ (fun i₁ i₂ hne ↦ ?_) p
  dsimp only; rw [Set.disjoint_left]; rintro _ ⟨⟨e₁, he₁'⟩, rfl⟩ ⟨e₂, he₂⟩
  have hval : Sym2.map (φ i₁) e₁ = Sym2.map (φ i₂) e₂.1 := by
    rw [← coe_edgeLift (φ i₁) ⟨e₁, he₁'⟩, ← coe_edgeLift (φ i₂) e₂, he₂]
  refine Sym2.ind (fun u₁ _ _ he₁'' ↦ ?_) e₁ he₁' hval
  rcases Sym2.mem_map.mp (by rw [← he₁'']; simp [Sym2.map_mk] :
      φ i₁ u₁ ∈ Sym2.map (φ i₂) e₂.1) with ⟨x₂, _, hx₂⟩
  exact Set.disjoint_left.mp (hdisj hne) ⟨u₁, rfl⟩ ⟨x₂, hx₂⟩

/-- Pointwise OR of two bond configurations `ω₁, ω₂ : G.edgeSet → Bool` (two-round sprinkling). -/
@[nolint defsWithUnderscore]
def bondUnion {W : Type*} {G : SimpleGraph W} (ω₁ ω₂ : G.edgeSet → Bool) : G.edgeSet → Bool :=
  fun e ↦ ω₁ e || ω₂ e
theorem bondUnion_def {W : Type*} {G : SimpleGraph W} (ω₁ ω₂ : G.edgeSet → Bool) :
    bondUnion ω₁ ω₂ = fun e ↦ ω₁ e || ω₂ e := by rfl
@[simp, grind =]
theorem bondUnion_apply {W : Type*} {G : SimpleGraph W} (ω₁ ω₂ : G.edgeSet → Bool)
    (e : G.edgeSet) : bondUnion ω₁ ω₂ e = (ω₁ e || ω₂ e) := by rfl
theorem measurable_bondUnion {W : Type*} {G : SimpleGraph W} :
    Measurable (fun z : (G.edgeSet → Bool) × (G.edgeSet → Bool) ↦ bondUnion z.1 z.2) :=
  measurable_pi_iff.mpr fun e ↦ (measurable_of_countable fun b : Bool × Bool ↦ b.1 || b.2).comp
    (Measurable.prodMk ((measurable_pi_apply e).comp measurable_fst)
      ((measurable_pi_apply e).comp measurable_snd))
theorem le_bondUnion_left {W : Type*} {G : SimpleGraph W} (ω₁ ω₂ : G.edgeSet → Bool) :
    ω₁ ≤ bondUnion ω₁ ω₂ := fun e ↦ by cases h : ω₁ e <;> simp [h]
theorem le_bondUnion_right {W : Type*} {G : SimpleGraph W} (ω₁ ω₂ : G.edgeSet → Bool) :
    ω₂ ≤ bondUnion ω₁ ω₂ := fun e ↦ by cases h : ω₂ e <;> simp [h]

/-- `G.bondOpenGraph (bondUnion ω₁ ω₂) = G.bondOpenGraph ω₁ ⊔ G.bondOpenGraph ω₂`. -/
theorem bondOpenGraph_bondUnion {W : Type*} {G : SimpleGraph W} (ω₁ ω₂ : G.edgeSet → Bool) :
    G.bondOpenGraph (bondUnion ω₁ ω₂) = G.bondOpenGraph ω₁ ⊔ G.bondOpenGraph ω₂ := by
  ext u v; simp only [bondOpenGraph_adj, sup_adj, bondUnion_apply, Bool.or_eq_true]
  exact ⟨fun ⟨h, h'⟩ ↦ h'.elim (fun h1 ↦ Or.inl ⟨h, h1⟩) (fun h2 ↦ Or.inr ⟨h, h2⟩),
    fun h ↦ h.elim (fun ⟨h, h1⟩ ↦ ⟨h, Or.inl h1⟩) (fun ⟨h, h2⟩ ↦ ⟨h, Or.inr h2⟩)⟩

/-- **Two-round sprinkling pushforward law**: for `q ≤ p` with `(q : ℝ) < 1`, taking independent
`ω₁ ~ G.bondMeasure q` and `ω₂ ~ G.bondMeasure (sprinklingProb q p)` gives
`bondUnion ω₁ ω₂ ~ G.bondMeasure p`. -/
theorem map_bondUnion_bondMeasure {W : Type*} {G : SimpleGraph W} {q p : unitInterval}
    (hqp : q ≤ p) (hq : (q : ℝ) < 1) :
    ((G.bondMeasure q).prod (G.bondMeasure (sprinklingProb q p))).map
        (fun z ↦ bondUnion z.1 z.2) = G.bondMeasure p := by
  simp only [bondMeasure_def, bernoulliHomMeasure_def]
  exact map_snd_sprinklingMap_bernoulliProdMeasure fun _ ↦ add_one_sub_mul_sprinklingProb hqp hq

end BondPercolationBridges

/-! ### 4. Upper-Set Monotonicity, Conditioning, and Disjoint Coordinate Slices -/

section UpperSetFKGAndDisjointSliceFamily

/-- On a finite graph `H`, `{ω | k ≤ (H.bondCluster ω v).ncard}` is an upper set. -/
theorem isUpperSet_ncard_bondCluster_ge {W : Type*} [Finite W] (H : SimpleGraph W) (v : W)
    (k : ℕ) : IsUpperSet {ω : H.edgeSet → Bool | k ≤ (H.bondCluster ω v).ncard} :=
  fun _ _ hle hk ↦ hk.trans (Set.ncard_le_ncard (H.bondCluster_mono v hle) (Set.toFinite _))

/-- **Harris–FKG inequality on `H.bondMeasure p`** for upper sets on finite graphs. -/
theorem bondMeasure_real_mul_le_inter_of_isUpperSet {W : Type*} [Finite W]
    (H : SimpleGraph W) (p : unitInterval) {A B : Set (H.edgeSet → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) :
    (H.bondMeasure p).real A * (H.bondMeasure p).real B ≤ (H.bondMeasure p).real (A ∩ B) := by
  rw [bondMeasure_def, bernoulliHomMeasure_def]
  exact bernoulliProdMeasure_real_mul_le_inter_of_isUpperSet _ hA hB
    (Set.to_countable A).measurableSet (Set.to_countable B).measurableSet

/-- **Harris–FKG inequality on `H.bondMeasure p`** for complements of upper sets. -/
theorem bondMeasure_real_compl_inter_ge {W : Type*} [Finite W] (H : SimpleGraph W)
    (p : unitInterval) {A B : Set (H.edgeSet → Bool)} (hA : IsUpperSet A) (hB : IsUpperSet B) :
    (H.bondMeasure p).real Aᶜ * (H.bondMeasure p).real Bᶜ ≤
      (H.bondMeasure p).real (Aᶜ ∩ Bᶜ) := by
  rw [bondMeasure_def, bernoulliHomMeasure_def]
  exact bernoulliProdMeasure_real_mul_le_inter_of_isLowerSet _ hA.compl hB.compl
    (Set.to_countable Aᶜ).measurableSet (Set.to_countable Bᶜ).measurableSet

/-- **Harris–FKG conditional probability lower bound**: for upper sets `A, B` on a finite graph `H`
with `0 < (H.bondMeasure p).real A`, `P(B) ≤ P(A ∩ B) / P(A)`. -/
theorem bondMeasure_real_inter_div_ge_of_isUpperSet {W : Type*} [Finite W]
    (H : SimpleGraph W) (p : unitInterval) {A B : Set (H.edgeSet → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) (hpos : 0 < (H.bondMeasure p).real A) :
    (H.bondMeasure p).real B ≤ (H.bondMeasure p).real (A ∩ B) / (H.bondMeasure p).real A :=
  (le_div_iff₀ hpos).mpr <| by
    simpa [mul_comm] using bondMeasure_real_mul_le_inter_of_isUpperSet H p hA hB

/-- Elementary conditional lower bound: `1 - P.real Bᶜ / P.real A ≤ P.real (A ∩ B) / P.real A`. -/
theorem measureReal_inter_compl_div_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {A B : Set Ω} (hmB : MeasurableSet B) (hA : 0 < P.real A) :
    1 - P.real Bᶜ / P.real A ≤ P.real (A ∩ B) / P.real A := by
  rw [show 1 - P.real Bᶜ / P.real A = (P.real A - P.real Bᶜ) / P.real A by field_simp [hA.ne']]
  exact div_le_div_of_nonneg_right (by
    linarith [measureReal_inter_add_sdiff (μ := P) (s := A) hmB,
      measureReal_mono (μ := P) (s₁ := A \ B) (s₂ := Bᶜ) fun _ h ↦ h.2]) hA.le

/-- When `1 / 2 ≤ P.real A`, conditioning on `A` amplifies `P.real Bᶜ` by at most `2`. -/
theorem measureReal_sdiff_div_le_two_mul {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {A B : Set Ω} (hA : 1 / 2 ≤ P.real A) :
    P.real (A \ B) / P.real A ≤ 2 * P.real Bᶜ :=
  (div_le_div₀ measureReal_nonneg (measureReal_mono (s₁ := A \ B) (s₂ := Bᶜ) fun _ h ↦ h.2)
    (by norm_num) hA).trans_eq (by ring)

/-- When `1 / 2 ≤ P.real A`, `1 - 2 * P.real Bᶜ ≤ P.real (A ∩ B) / P.real A`. -/
theorem one_sub_two_mul_compl_le_measureReal_inter_div {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {A B : Set Ω} (hmB : MeasurableSet B)
    (hA : 1 / 2 ≤ P.real A) : 1 - 2 * P.real Bᶜ ≤ P.real (A ∩ B) / P.real A := by
  linarith [measureReal_inter_compl_div_le P hmB (by linarith : 0 < P.real A),
    (div_le_div₀ measureReal_nonneg le_rfl (by norm_num) hA).trans_eq (by ring :
      P.real Bᶜ / (1 / 2) = 2 * P.real Bᶜ)]

/-- Any vertex `x` in a connected simple graph with at least one edge has a neighbor `y`. -/
theorem exists_adj_of_connected_of_edgeSet_nonempty {W : Type*} {H : SimpleGraph W}
    (hconn : H.Connected) (hedge : H.edgeSet.Nonempty) (x : W) : ∃ y : W, H.Adj x y := by
  have _ : Nontrivial W := nontrivial_of_edgeSet_nonempty hedge
  obtain ⟨z, hzx⟩ := exists_ne x; obtain ⟨p⟩ := hconn x z
  cases p with | nil => exact False.elim (hzx rfl) | cons hadj _ => exact ⟨_, hadj⟩

/-- Tail coordinates `{k : Fin n | (i : ℕ) < (k : ℕ)}` strictly after `i : Fin n`. -/
@[nolint defsWithUnderscore]
def sliceTailCoords (n : ℕ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun k : Fin n ↦ (i : ℕ) < (k : ℕ)
theorem sliceTailCoords_def (n : ℕ) (i : Fin n) :
    sliceTailCoords n i = Finset.univ.filter fun k : Fin n ↦ (i : ℕ) < (k : ℕ) := by rfl
@[simp, grind =]
theorem mem_sliceTailCoords {n : ℕ} (i k : Fin n) :
    k ∈ sliceTailCoords n i ↔ (i : ℕ) < (k : ℕ) := by simp [sliceTailCoords_def]
theorem notMem_sliceTailCoords_of_le {n : ℕ} {i k : Fin n} (hle : (k : ℕ) ≤ (i : ℕ)) :
    k ∉ sliceTailCoords n i := by simp only [mem_sliceTailCoords]; omega
theorem card_sliceTailCoords {n : ℕ} (i : Fin n) :
    (sliceTailCoords n i).card = n - ((i : ℕ) + 1) := by
  rw [← Nat.card_Ico ((i : ℕ) + 1) n]
  exact Finset.card_bij (fun k _ ↦ (k : ℕ))
    (fun k hk ↦ Finset.mem_Ico.mpr ⟨by rw [mem_sliceTailCoords] at hk; omega, k.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext h) fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
      (mem_sliceTailCoords i _).mpr (by dsimp; have := (Finset.mem_Ico.mp hm).1; omega), rfl⟩

/-- Fixed prefix/anchor configuration outside `sliceTailCoords n i`. -/
@[nolint defsWithUnderscore]
def sliceTailBase {n : ℕ} {V : Fin n → Type*} (v : ∀ j, V j) (i : Fin n) (u_i : V i) :
    ∀ k : {k : Fin n // k ∉ sliceTailCoords n i}, V k.1 := fun k ↦ Function.update v i u_i k.1
theorem sliceTailBase_def {n : ℕ} {V : Fin n → Type*} (v : ∀ j, V j) (i : Fin n) (u_i : V i)
    (k : {k : Fin n // k ∉ sliceTailCoords n i}) :
    sliceTailBase v i u_i k = Function.update v i u_i k.1 := by rfl
@[simp, grind =]
theorem sliceTailBase_self {n : ℕ} {V : Fin n → Type*} (v : ∀ j, V j) (i : Fin n) (u_i : V i)
    (hi : i ∉ sliceTailCoords n i) : sliceTailBase v i u_i ⟨i, hi⟩ = u_i := by
  rw [sliceTailBase_def]; simp
@[simp, grind =]
theorem sliceTailBase_of_ne {n : ℕ} {V : Fin n → Type*} (v : ∀ j, V j) (i : Fin n) (u_i : V i)
    {k : Fin n} (hk : k ∉ sliceTailCoords n i) (hki : k ≠ i) :
    sliceTailBase v i u_i ⟨k, hk⟩ = v k := by
  rw [sliceTailBase_def]; exact Function.update_of_ne hki u_i v

/-- Root vertex `v|_{sliceTailCoords n i}` inside the coordinate subcube slice indexed by `i`. -/
@[nolint defsWithUnderscore]
def sliceTailRoot {n : ℕ} {V : Fin n → Type*} (v : ∀ j, V j) (i : Fin n) :
    ∀ j : sliceTailCoords n i, V j.1 := fun j ↦ v j.1
theorem sliceTailRoot_def {n : ℕ} {V : Fin n → Type*} (v : ∀ j, V j) (i : Fin n) :
    sliceTailRoot v i = fun j : sliceTailCoords n i ↦ v j.1 := by rfl
@[simp, grind =]
theorem sliceTailRoot_apply {n : ℕ} {V : Fin n → Type*} (v : ∀ j, V j) (i : Fin n)
    (j : sliceTailCoords n i) : sliceTailRoot v i j = v j.1 := by rfl

/-- Neighbor-seeded coordinate subcube embedding `H_i ↪g piBoxProd G` fixing `j < i` to `v j`,
`i` to a neighbor `u_i` of `v i`, and varying `k > i`. -/
@[nolint defsWithUnderscore]
def sliceNeighborEmbedding {n : ℕ} {V : Fin n → Type*} (G : ∀ j, SimpleGraph (V j))
    (v : ∀ j, V j) (i : Fin n) (u_i : V i) :
    piBoxProd (fun j : sliceTailCoords n i ↦ G j.1) ↪g piBoxProd G :=
  piBoxSliceEmbedding G (sliceTailCoords n i) (sliceTailBase v i u_i)
theorem sliceNeighborEmbedding_def {n : ℕ} {V : Fin n → Type*} (G : ∀ j, SimpleGraph (V j))
    (v : ∀ j, V j) (i : Fin n) (u_i : V i) :
    sliceNeighborEmbedding G v i u_i =
      piBoxSliceEmbedding G (sliceTailCoords n i) (sliceTailBase v i u_i) := by rfl

/-- The embedded slice root `v̂_i` equals `Function.update v i u_i`. -/
theorem sliceNeighborEmbedding_root_eq_update {n : ℕ} {V : Fin n → Type*}
    (G : ∀ j, SimpleGraph (V j)) (v : ∀ j, V j) (i : Fin n) (u_i : V i) :
    sliceNeighborEmbedding G v i u_i (sliceTailRoot v i) = Function.update v i u_i := by
  ext k; rw [sliceNeighborEmbedding_def]
  by_cases hk : k ∈ sliceTailCoords n i
  · rw [piBoxSliceEmbedding_apply_mem _ _ _ _ hk, sliceTailRoot_apply,
      Function.update_of_ne (fun h : k = i ↦ notMem_sliceTailCoords_of_le (h ▸ le_rfl) hk)]
  · rw [piBoxSliceEmbedding_apply_notMem _ _ _ _ hk, sliceTailBase_def]

/-- Whenever `(G i).Adj (v i) u_i`, `v̂_i` is adjacent to `v` in `piBoxProd G`. -/
theorem adj_sliceNeighborEmbedding_root {n : ℕ} {V : Fin n → Type*}
    (G : ∀ j, SimpleGraph (V j)) (v : ∀ j, V j) (i : Fin n) {u_i : V i}
    (hadj : (G i).Adj (v i) u_i) :
    (piBoxProd G).Adj v (sliceNeighborEmbedding G v i u_i (sliceTailRoot v i)) := by
  rw [sliceNeighborEmbedding_root_eq_update, piBoxProd_adj]
  exact ⟨i, by simpa using hadj, fun j hji ↦ by simp [hji]⟩

/-- Base vertex `v` lies outside `Set.range (sliceNeighborEmbedding G v i u_i)` if `u_i ≠ v i`. -/
theorem notMem_range_sliceNeighborEmbedding {n : ℕ} {V : Fin n → Type*}
    (G : ∀ j, SimpleGraph (V j)) (v : ∀ j, V j) (i : Fin n) {u_i : V i} (hne : u_i ≠ v i) :
    v ∉ Set.range (sliceNeighborEmbedding G v i u_i) := by
  rintro ⟨z, hz⟩; have hi := congrFun hz i
  rw [sliceNeighborEmbedding_def, piBoxSliceEmbedding_apply_notMem _ _ _ _
    (notMem_sliceTailCoords_of_le le_rfl), sliceTailBase_self] at hi; exact hne hi

/-- The subcube slices `Set.range (sliceNeighborEmbedding G v i (u i))` are pairwise disjoint
across `i : Fin n` whenever `∀ i, u i ≠ v i`. -/
theorem disjoint_range_sliceNeighborEmbedding {n : ℕ} {V : Fin n → Type*}
    (G : ∀ j, SimpleGraph (V j)) (v : ∀ j, V j) {u : ∀ i : Fin n, V i}
    (hne : ∀ i, u i ≠ v i) :
    Pairwise fun i₁ i₂ ↦ Disjoint (Set.range (sliceNeighborEmbedding G v i₁ (u i₁)))
      (Set.range (sliceNeighborEmbedding G v i₂ (u i₂))) := by
  have hlt : ∀ {i₁ i₂ : Fin n}, (i₁ : ℕ) < (i₂ : ℕ) → Disjoint
      (Set.range (sliceNeighborEmbedding G v i₁ (u i₁)))
      (Set.range (sliceNeighborEmbedding G v i₂ (u i₂))) := fun {i₁ i₂} h ↦ by
    rw [Set.disjoint_left]; rintro _ ⟨_, rfl⟩ ⟨_, h2⟩
    have hval := (congrFun h2 i₁).symm
    rw [sliceNeighborEmbedding_def, sliceNeighborEmbedding_def,
      piBoxSliceEmbedding_apply_notMem _ _ _ _ (notMem_sliceTailCoords_of_le le_rfl),
      sliceTailBase_self,
      piBoxSliceEmbedding_apply_notMem _ _ _ _ (notMem_sliceTailCoords_of_le h.le),
      sliceTailBase_of_ne _ _ _ _ (Fin.ne_of_lt h)] at hval
    exact hne i₁ hval
  exact fun _ _ h12 ↦ (Fin.val_ne_of_ne h12).lt_or_gt.elim hlt fun h ↦ (hlt h).symm

/-- Lower bound on slice degree: `deg_G(v) - C * (i + 1) ≤ deg_{H_i}(v̂_i)`. -/
theorem degree_sliceTailRoot_ge {n : ℕ} {V : Fin n → Type*} [∀ j, Fintype (V j)]
    (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj] {C : ℕ}
    (hmax : ∀ j, (G j).maxDegree ≤ C) (v : ∀ j, V j) (i : Fin n) :
    ((piBoxProd G).degree v : ℝ) - (C : ℝ) * ((i : ℕ) + 1 : ℝ) ≤
      ((piBoxProd (fun j : sliceTailCoords n i ↦ G j.1)).degree (sliceTailRoot v i) : ℝ) := by
  rw [degree_piBoxProd_cast_eq_sum G v, degree_piBoxSlice_eq G (sliceTailCoords n i) _,
    sliceTailRoot_def]; push_cast
  have hsplit := Finset.sum_sdiff (Finset.subset_univ (sliceTailCoords n i))
    (f := fun j ↦ ((G j).degree (v j) : ℝ))
  rw [← Finset.sum_coe_sort (sliceTailCoords n i) fun j ↦ ((G j).degree (v j) : ℝ)] at hsplit
  have hrem : ∑ j ∈ (Finset.univ \ sliceTailCoords n i), ((G j).degree (v j) : ℝ) ≤
      (C : ℝ) * ((i : ℕ) + 1 : ℝ) :=
    (Finset.sum_le_sum fun j _ ↦ Nat.cast_le.mpr
      (((G j).degree_le_maxDegree (v j)).trans (hmax j))).trans_eq (by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, card_sliceTailCoords i,
      show n - (n - ((i : ℕ) + 1)) = (i : ℕ) + 1 by have := i.isLt; omega,
      Nat.cast_add, Nat.cast_one, mul_comm])
  linarith

/-- Average-degree bound for the tail slice `H_i`: `d̄(G) ≤ d̄(H_i) + C * (i + 1)`. -/
theorem averageDegree_piBoxProd_le_sliceTail_add {n : ℕ} {V : Fin n → Type*}
    [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)] (G : ∀ j, SimpleGraph (V j))
    [∀ j, DecidableRel (G j).Adj] (hconn : ∀ j, (G j).Connected) {C : ℕ}
    (hmax : ∀ j, (G j).maxDegree ≤ C) (i : Fin n) :
    (piBoxProd G).averageDegree ≤
      (piBoxProd (fun j : sliceTailCoords n i ↦ G j.1)).averageDegree +
        (C : ℝ) * ((i : ℕ) + 1 : ℝ) :=
  (averageDegree_piBoxProd_le_piBoxSlice_add G hconn hmax (sliceTailCoords n i)).trans_eq (by
    rw [card_sliceTailCoords i,
      show n - (n - ((i : ℕ) + 1)) = (i : ℕ) + 1 by have := i.isLt; omega,
      Nat.cast_add, Nat.cast_one])

/-- Mutual independence of restricted bond configurations across the disjoint subcube slices
`sliceNeighborEmbedding G v i (u i)`. -/
theorem iIndepFun_bondRestrict_sliceNeighborEmbedding {n : ℕ} {V : Fin n → Type*}
    (G : ∀ j, SimpleGraph (V j)) (v : ∀ j, V j) {u : ∀ i : Fin n, V i}
    (hne : ∀ i, u i ≠ v i) (p : unitInterval) :
    iIndepFun (fun i (ω : (piBoxProd G).edgeSet → Bool) ↦
      bondRestrict (sliceNeighborEmbedding G v i (u i)) ω) ((piBoxProd G).bondMeasure p) :=
  iIndepFun_bondRestrict_of_disjoint_range _ (disjoint_range_sliceNeighborEmbedding G v hne) p

end UpperSetFKGAndDisjointSliceFamily

end Papers.arxiv_2103_07325

end
