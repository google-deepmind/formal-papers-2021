module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Navneet Garg, Tharmalingam Ratnarajah,
   "Low-complexity Rank-Efficient Tensor Completion For Prediction And Online Wireless Edge
   Caching", arXiv:2101.12146 (v3), https://arxiv.org/abs/2101.12146. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Order.Extension.TopK
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Wireless Edge Caching System Model, Hit Rate, and MPC Optimality

This module formalizes the multi-cell wireless edge caching system model, binary and fractional
cache placement constraints, fourth-order request tensors and their linear equivalence with
order-4 multi-index tensors, single-slot normalized cache hit rate, measure-theoretic
conditional expected hit-rate maximization, and single- and multi-base-station Most-Popular
Caching (MPC) optimality from Section II (up to Section II.B) and Algorithm 2 of Navneet Garg
and Tharmalingam Ratnarajah, *"Low-complexity Rank-Efficient Tensor Completion For Prediction
And Online Wireless Edge Caching"* (`arXiv:2101.12146v3`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2101_12146.IsBinaryCachePlacement`,
  `Papers.arxiv_2101_12146.IsFractionalCachePlacement`, and
  `Papers.arxiv_2101_12146.indicatorCachePlacement`: binary and fractional cache constraints
  and subset indicator placements.
* `Papers.arxiv_2101_12146.RequestTensor`, `Papers.arxiv_2101_12146.SlotRequestSlice`, and
  `Papers.arxiv_2101_12146.requestOrderTensorEquiv`: fourth-order request tensor, single-slot
  slice, and $\mathbb{R}$-linear equivalence with `((k : Fin 4) → Fin (![F, F, nBS, τ] k)) → ℝ`.
* `Papers.arxiv_2101_12146.cacheHitRate`,
  `Papers.arxiv_2101_12146.expectedTotalCacheHitRate`,
  `Papers.arxiv_2101_12146.expectedPrimaryRequestShare`,
  `Papers.arxiv_2101_12146.expectedRecommendedRequestShare`, and
  `Papers.arxiv_2101_12146.eq2bObjective`: single-slot hit rate and Bochner-integral
  conditional expected hit-rate objectives on an arbitrary measurable space.
* `Papers.arxiv_2101_12146.IsTopKSubset`, `Papers.arxiv_2101_12146.mpcTopKSubset`,
  `Papers.arxiv_2101_12146.mpcCachePlacement`, and
  `Papers.arxiv_2101_12146.multiBSMpcPlacement`: top-$L_{BS}$ subsets and single- and
  multi-BS Most-Popular Caching policies with fractional and binary optimality theorems.

## Source correspondence

* Section II (`sec:System-model`, lines 325–375) and Section II.A (lines 376–408):
  `IsBinaryCachePlacement`, `IsFractionalCachePlacement`, `indicatorCachePlacement`,
  `exists_isBinaryCachePlacement`, `RequestTensor`, `IsNonnegRequestTensor`, `SlotRequestSlice`,
  `IsNonnegSlotRequest`, `requestTensorSlice`, `requestToOrderTensor`, `orderToRequestTensor`,
  `requestOrderTensorEquiv`.
* Section II.B (lines 409–447, Eq. (1) and Eq. (2a)–(2b)) and Algorithm 2 (`alg:ALGO2`,
  lines 842–843): `primaryFileDemand`, `recommendedFileDemand`, `totalBSDemand`, `cacheHitRate`,
  `cacheHitRate_eq_sum_primary_div`, `expectedTotalCacheHitRate`, `expectedPrimaryRequestShare`,
  `expectedRecommendedRequestShare`, `eq2bObjective`, `integrable_primaryShare`,
  `integrable_recommendedShare`, `expectedTotalCacheHitRate_eq_sum_primary`,
  `expectedTotalCacheHitRate_eq_eq2b_of_symmetric`, `exists_asymmetric_expectedHitRate_ne_eq2b`,
  `IsTopKSubset`, `mpcTopKSubset`, `mpcCachePlacement`, `mpcCachePlacement_optimal_fractional`,
  `mpcCachePlacement_optimal_binary`, `multiBSMpcPlacement`,
  `multiBSMpcPlacement_optimal_fractional`, `multiBSMpcPlacement_optimal_binary`.

## Formalization Notes

* In Section II.B (`arXiv:2101.12146v3`, lines 416–435), Eq. (1) defines the single-slot hit
  rate $\mathcal{H}_{bt} = (\sum_{f,i} D_{fibt} \mathbf{c}_{bt}(f)) / (\sum_{f,i} D_{fibt})$,
  weighting $\mathbf{c}_{bt}(f)$ by the primary share $(\sum_i D_{fibt}) / (\sum_{f,i} D_{fibt})$
  (`cacheHitRate_eq_sum_primary_div` and `expectedTotalCacheHitRate_eq_sum_primary`), whereas
  Eq. (2b) writes $\sum_b \sum_f \mathbf{c}_{bt}(f)
  \mathbb{E}_D[(\sum_i D_{ifb,t+1}) / (\sum_{f,i} D_{ifb,t+1}) \mid \mathcal{D}_t]$ with
  transposed file indices $D_{ifb,t+1}$ (matching $\bar{D}_{fbt}$ in Section II.C, line 450) and
  subscript $\mathbf{c}_{bt}(f)$ under $\arg\max_{\mathbf{c}_{b,t+1}}$. Both coincide under
  file-index symmetry (`expectedTotalCacheHitRate_eq_eq2b_of_symmetric`), while
  `exists_asymmetric_expectedHitRate_ne_eq2b` gives a 2-file, 2-base-station probability-space
  witness where `expectedTotalCacheHitRate` is $2$ (uniquely optimal) and `eq2bObjective` is $0$.
-/

public section

open scoped BigOperators

namespace Order

@[expose] noncomputable def topKFinset {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : Finset (Fin n) :=
  (((Finset.univ : Finset (Fin n)).sort (topKRel x)).take k).toFinset

theorem topKFinset_zero {n : ℕ} (x : Fin n → ℝ) : topKFinset 0 x = ∅ := by
  simp [topKFinset]

theorem card_topKFinset {n k : ℕ} (hk : k ≤ n) (x : Fin n → ℝ) :
    (topKFinset k x).card = k := by
  rw [topKFinset,
    List.toFinset_card_of_nodup ((Finset.sort_nodup _ _).sublist (List.take_sublist _ _)),
    List.length_take, Finset.length_sort, Finset.card_fin]
  omega

theorem le_of_mem_topKFinset_of_notMem {n k : ℕ} {x : Fin n → ℝ} {i j : Fin n}
    (hi : i ∈ topKFinset k x) (hj : j ∉ topKFinset k x) : x j ≤ x i := by
  have hl : (((Finset.univ : Finset (Fin n)).sort (topKRel x))).Pairwise (topKRel x) :=
    Finset.pairwise_sort Finset.univ (topKRel x)
  rw [← List.take_append_drop k ((Finset.univ : Finset (Fin n)).sort (topKRel x)),
    List.pairwise_append] at hl
  have hi' : i ∈ ((Finset.univ : Finset (Fin n)).sort (topKRel x)).take k := by
    simpa [topKFinset] using hi
  have hj_mem : j ∈ (Finset.univ : Finset (Fin n)).sort (topKRel x) :=
    (Finset.mem_sort (topKRel x)).mpr (Finset.mem_univ j)
  have hj_not : j ∉ ((Finset.univ : Finset (Fin n)).sort (topKRel x)).take k := by
    simpa [topKFinset] using hj
  have hj' : j ∈ ((Finset.univ : Finset (Fin n)).sort (topKRel x)).drop k := by
    rw [← List.take_append_drop k ((Finset.univ : Finset (Fin n)).sort (topKRel x)),
      List.mem_append] at hj_mem
    exact hj_mem.resolve_left hj_not
  exact le_of_topKRel (hl.2.2 i hi' j hj')

@[expose] noncomputable def topKIndicator {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if i ∈ topKFinset k x then 1 else 0

theorem topKIndicator_apply {n : ℕ} (k : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    topKIndicator k x i = if i ∈ topKFinset k x then 1 else 0 := rfl

theorem topKIndicator_mem_zero_one {n : ℕ} (k : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    topKIndicator k x i = 0 ∨ topKIndicator k x i = 1 := by
  by_cases hi : i ∈ topKFinset k x <;> simp [topKIndicator, hi]

theorem sum_topKIndicator {n k : ℕ} (hk : k ≤ n) (x : Fin n → ℝ) :
    ∑ i : Fin n, topKIndicator k x i = k := by
  simp [topKIndicator, card_topKFinset hk x]

end Order

namespace Papers.arxiv_2101_12146

open MeasureTheory

/-! ### System Model, Cache Placements, and Fourth-Order Request Tensors -/

section CachePlacements
variable {F : ℕ}

/-- Binary cache placement constraint: $c(f) \in \{0, 1\}$ and $\sum_f c(f) = L_{BS}$. -/
def IsBinaryCachePlacement (LBS : ℕ) (c : Fin F → ℝ) : Prop :=
  (∀ f : Fin F, c f = 0 ∨ c f = 1) ∧ (∑ f : Fin F, c f) = (LBS : ℝ)
theorem isBinaryCachePlacement_def (LBS : ℕ) (c : Fin F → ℝ) :
    IsBinaryCachePlacement LBS c =
      ((∀ f : Fin F, c f = 0 ∨ c f = 1) ∧ (∑ f : Fin F, c f) = (LBS : ℝ)) := by rfl
@[simp, grind =] theorem isBinaryCachePlacement_iff {LBS : ℕ} {c : Fin F → ℝ} :
    IsBinaryCachePlacement LBS c ↔
      (∀ f : Fin F, c f = 0 ∨ c f = 1) ∧ (∑ f : Fin F, c f) = (LBS : ℝ) := by rfl

/-- Fractional cache placement constraint: $c(f) \in [0, 1]$ and $\sum_f c(f) = L_{BS}$. -/
def IsFractionalCachePlacement (LBS : ℝ) (c : Fin F → ℝ) : Prop :=
  (∀ f : Fin F, 0 ≤ c f ∧ c f ≤ 1) ∧ (∑ f : Fin F, c f) = LBS
theorem isFractionalCachePlacement_def (LBS : ℝ) (c : Fin F → ℝ) :
    IsFractionalCachePlacement LBS c =
      ((∀ f : Fin F, 0 ≤ c f ∧ c f ≤ 1) ∧ (∑ f : Fin F, c f) = LBS) := by rfl
@[simp, grind =] theorem isFractionalCachePlacement_iff {LBS : ℝ} {c : Fin F → ℝ} :
    IsFractionalCachePlacement LBS c ↔
      (∀ f : Fin F, 0 ≤ c f ∧ c f ≤ 1) ∧ (∑ f : Fin F, c f) = LBS := by rfl

/-- Every binary cache placement of capacity `LBS` is a fractional placement of capacity `LBS`. -/
theorem IsBinaryCachePlacement.toIsFractionalCachePlacement {LBS : ℕ} {c : Fin F → ℝ}
    (hc : IsBinaryCachePlacement LBS c) : IsFractionalCachePlacement (LBS : ℝ) c :=
  ⟨fun f ↦ by rcases hc.1 f with h | h <;> simp [h], hc.2⟩

/-- Binary cache status vector caching the subset of files `S : Finset (Fin F)`. -/
def indicatorCachePlacement (S : Finset (Fin F)) : Fin F → ℝ := fun f ↦ if f ∈ S then 1 else 0
theorem indicatorCachePlacement_def (S : Finset (Fin F)) :
    indicatorCachePlacement S = fun f ↦ if f ∈ S then (1 : ℝ) else 0 := by rfl
@[simp, grind =] theorem indicatorCachePlacement_apply (S : Finset (Fin F)) (f : Fin F) :
    indicatorCachePlacement S f = if f ∈ S then 1 else 0 := by rfl

/-- If `f ∈ S`, `indicatorCachePlacement S` assigns status `1` to file `f`. -/
theorem indicatorCachePlacement_of_mem {S : Finset (Fin F)} {f : Fin F} (hf : f ∈ S) :
    indicatorCachePlacement S f = 1 := by simp [hf]

/-- If `f ∉ S`, `indicatorCachePlacement S` assigns status `0` to file `f`. -/
theorem indicatorCachePlacement_of_notMem {S : Finset (Fin F)} {f : Fin F} (hf : f ∉ S) :
    indicatorCachePlacement S f = 0 := by simp [hf]

/-- The sum of `indicatorCachePlacement S` over the library equals `(S.card : ℝ)`. -/
theorem sum_indicatorCachePlacement (S : Finset (Fin F)) :
    (∑ f : Fin F, indicatorCachePlacement S f) = (S.card : ℝ) := by simp [indicatorCachePlacement]

/-- For `S.card = LBS`, `indicatorCachePlacement S` satisfies `IsBinaryCachePlacement LBS`. -/
theorem isBinaryCachePlacement_indicatorCachePlacement {LBS : ℕ} (S : Finset (Fin F))
    (hS : S.card = LBS) : IsBinaryCachePlacement LBS (indicatorCachePlacement S) :=
  ⟨fun f ↦ by by_cases hf : f ∈ S <;> simp [hf], by rw [sum_indicatorCachePlacement, hS]⟩

/-- `indicatorCachePlacement S` satisfies `IsBinaryCachePlacement LBS` iff `S.card = LBS`. -/
theorem isBinaryCachePlacement_indicatorCachePlacement_iff {LBS : ℕ} (S : Finset (Fin F)) :
    IsBinaryCachePlacement LBS (indicatorCachePlacement S) ↔ S.card = LBS :=
  ⟨fun h ↦ Nat.cast_injective (R := ℝ) (by simpa [sum_indicatorCachePlacement] using h.2),
    isBinaryCachePlacement_indicatorCachePlacement S⟩

/-- For `S.card = LBS`, `indicatorCachePlacement S` is a valid fractional cache placement. -/
theorem isFractionalCachePlacement_indicatorCachePlacement {LBS : ℕ} (S : Finset (Fin F))
    (hS : S.card = LBS) : IsFractionalCachePlacement (LBS : ℝ) (indicatorCachePlacement S) :=
  (isBinaryCachePlacement_indicatorCachePlacement S hS).toIsFractionalCachePlacement

/-- When `LBS ≤ F`, there exists a binary cache placement of capacity `LBS`. -/
theorem exists_isBinaryCachePlacement {LBS : ℕ} (hL : LBS ≤ F) :
    ∃ c : Fin F → ℝ, IsBinaryCachePlacement LBS c := by
  rcases Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin F)))
    (by simpa [Fintype.card_fin] using hL) with ⟨S, -, hScard⟩
  exact ⟨indicatorCachePlacement S, isBinaryCachePlacement_indicatorCachePlacement S hScard⟩

/-- When `LBS ≤ F`, there exists a fractional cache placement of capacity `(LBS : ℝ)`. -/
theorem exists_isFractionalCachePlacement {LBS : ℕ} (hL : LBS ≤ F) :
    ∃ c : Fin F → ℝ, IsFractionalCachePlacement (LBS : ℝ) c :=
  let ⟨c, hc⟩ := exists_isBinaryCachePlacement hL; ⟨c, hc.toIsFractionalCachePlacement⟩

end CachePlacements

/-- Fourth-order observed request tensor $\mathcal{D}_t$ on
$F \times F \times N_{BS} \times \tau$. -/
abbrev RequestTensor (F nBS τ : ℕ) : Type := Fin F → Fin F → Fin nBS → Fin τ → ℝ

/-- Single-slot request tensor slice $D_{fibt}$ of dimensions $F \times F \times N_{BS}$. -/
abbrev SlotRequestSlice (F nBS : ℕ) : Type := Fin F → Fin F → Fin nBS → ℝ

section RequestTensors
variable {F nBS τ : ℕ}

/-- Pointwise nonnegativity predicate $D_{fibj} \ge 0$ for a fourth-order request tensor. -/
def IsNonnegRequestTensor (D : RequestTensor F nBS τ) : Prop := ∀ f i b j, 0 ≤ D f i b j
theorem isNonnegRequestTensor_def (D : RequestTensor F nBS τ) :
    IsNonnegRequestTensor D = (∀ f i b j, 0 ≤ D f i b j) := by rfl
@[simp, grind =] theorem isNonnegRequestTensor_iff {D : RequestTensor F nBS τ} :
    IsNonnegRequestTensor D ↔ ∀ f i b j, 0 ≤ D f i b j := by rfl

/-- Pointwise nonnegativity predicate $D_{fibt} \ge 0$ for a single-slot request slice. -/
def IsNonnegSlotRequest (D : SlotRequestSlice F nBS) : Prop := ∀ f i b, 0 ≤ D f i b
theorem isNonnegSlotRequest_def (D : SlotRequestSlice F nBS) :
    IsNonnegSlotRequest D = (∀ f i b, 0 ≤ D f i b) := by rfl
@[simp, grind =] theorem isNonnegSlotRequest_iff {D : SlotRequestSlice F nBS} :
    IsNonnegSlotRequest D ↔ ∀ f i b, 0 ≤ D f i b := by rfl

/-- Extraction of the single-slot request slice at temporal index `j` from `D`. -/
def requestTensorSlice (D : RequestTensor F nBS τ) (j : Fin τ) : SlotRequestSlice F nBS :=
  fun f i b ↦ D f i b j
theorem requestTensorSlice_def (D : RequestTensor F nBS τ) (j : Fin τ) :
    requestTensorSlice D j = fun f i b ↦ D f i b j := by rfl
@[simp, grind =] theorem requestTensorSlice_apply (D : RequestTensor F nBS τ) (j : Fin τ)
    (f i : Fin F) (b : Fin nBS) : requestTensorSlice D j f i b = D f i b j := by rfl

/-- Every temporal slice of a nonnegative request tensor is a nonnegative slot request slice. -/
theorem IsNonnegRequestTensor.isNonnegSlotRequest {D : RequestTensor F nBS τ}
    (hD : IsNonnegRequestTensor D) (j : Fin τ) : IsNonnegSlotRequest (requestTensorSlice D j) :=
  fun f i b ↦ hD f i b j

/-- Conversion of `RequestTensor F nBS τ` to an order-4 multi-index tensor. -/
def requestToOrderTensor (D : RequestTensor F nBS τ) :
    ((k : Fin 4) → Fin (![F, F, nBS, τ] k)) → ℝ := fun idx ↦ D (idx 0) (idx 1) (idx 2) (idx 3)
theorem requestToOrderTensor_def (D : RequestTensor F nBS τ) :
    requestToOrderTensor D = fun idx ↦ D (idx 0) (idx 1) (idx 2) (idx 3) := by rfl
@[simp, grind =] theorem requestToOrderTensor_apply (D : RequestTensor F nBS τ)
    (idx : (k : Fin 4) → Fin (![F, F, nBS, τ] k)) :
    requestToOrderTensor D idx = D (idx 0) (idx 1) (idx 2) (idx 3) := by rfl

/-- Conversion of an order-4 multi-index tensor into a curried `RequestTensor F nBS τ`. -/
def orderToRequestTensor (X : ((k : Fin 4) → Fin (![F, F, nBS, τ] k)) → ℝ) :
    RequestTensor F nBS τ :=
  fun f i b j ↦ X (Fin.cons f (Fin.cons i (Fin.cons b (Fin.cons j finZeroElim))))
theorem orderToRequestTensor_def (X : ((k : Fin 4) → Fin (![F, F, nBS, τ] k)) → ℝ) :
    orderToRequestTensor X =
      fun f i b j ↦ X (Fin.cons f (Fin.cons i (Fin.cons b (Fin.cons j finZeroElim)))) := by rfl
@[simp, grind =] theorem orderToRequestTensor_apply
    (X : ((k : Fin 4) → Fin (![F, F, nBS, τ] k)) → ℝ) (f i : Fin F) (b : Fin nBS) (j : Fin τ) :
    orderToRequestTensor X f i b j =
      X (Fin.cons f (Fin.cons i (Fin.cons b (Fin.cons j finZeroElim)))) := by rfl

@[simp, grind =] theorem orderToRequestTensor_requestToOrderTensor (D : RequestTensor F nBS τ) :
    orderToRequestTensor (requestToOrderTensor D) = D := by rfl

@[simp, grind =] theorem requestToOrderTensor_orderToRequestTensor
    (X : ((k : Fin 4) → Fin (![F, F, nBS, τ] k)) → ℝ) :
    requestToOrderTensor (orderToRequestTensor X) = X := by
  funext idx; rw [requestToOrderTensor_apply]
  exact congrArg X (funext fun k ↦ by fin_cases k <;> rfl)

end RequestTensors

/-- Linear equivalence between `RequestTensor F nBS τ` and order-4 multi-index tensors. -/
def requestOrderTensorEquiv (F nBS τ : ℕ) :
    RequestTensor F nBS τ ≃ₗ[ℝ] (((k : Fin 4) → Fin (![F, F, nBS, τ] k)) → ℝ) where
  toFun := requestToOrderTensor
  invFun := orderToRequestTensor
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv := orderToRequestTensor_requestToOrderTensor
  right_inv := requestToOrderTensor_orderToRequestTensor
@[simp, grind =] theorem requestOrderTensorEquiv_apply {F nBS τ : ℕ} (D : RequestTensor F nBS τ) :
    requestOrderTensorEquiv F nBS τ D = requestToOrderTensor D := by rfl
@[simp, grind =] theorem requestOrderTensorEquiv_symm_apply {F nBS τ : ℕ}
    (X : ((k : Fin 4) → Fin (![F, F, nBS, τ] k)) → ℝ) :
    (requestOrderTensorEquiv F nBS τ).symm X = orderToRequestTensor X := by rfl

/-! ### Normalized Cache Hit Rate and Measure-Theoretic Conditional Expectation -/

section SlotHitRate
variable {F nBS : ℕ}

/-- Primary file request load $\sum_i D_{fibt}$ at base station `b` and file `f`. -/
def primaryFileDemand (D : SlotRequestSlice F nBS) (b : Fin nBS) (f : Fin F) : ℝ :=
  ∑ i : Fin F, D f i b
theorem primaryFileDemand_def (D : SlotRequestSlice F nBS) (b : Fin nBS) :
    primaryFileDemand D b = fun f ↦ ∑ i : Fin F, D f i b := by rfl
@[simp, grind =] theorem primaryFileDemand_apply (D : SlotRequestSlice F nBS) (b : Fin nBS)
    (f : Fin F) : primaryFileDemand D b f = ∑ i : Fin F, D f i b := by rfl

/-- Recommended file request load $\sum_i D_{ifbt}$ at base station `b` and file `f`. -/
def recommendedFileDemand (D : SlotRequestSlice F nBS) (b : Fin nBS) (f : Fin F) : ℝ :=
  ∑ i : Fin F, D i f b
theorem recommendedFileDemand_def (D : SlotRequestSlice F nBS) (b : Fin nBS) :
    recommendedFileDemand D b = fun f ↦ ∑ i : Fin F, D i f b := by rfl
@[simp, grind =] theorem recommendedFileDemand_apply (D : SlotRequestSlice F nBS) (b : Fin nBS)
    (f : Fin F) : recommendedFileDemand D b f = ∑ i : Fin F, D i f b := by rfl

/-- Total request load $\sum_{f, i} D_{fibt}$ across all files at base station `b`. -/
def totalBSDemand (D : SlotRequestSlice F nBS) (b : Fin nBS) : ℝ :=
  ∑ f : Fin F, ∑ i : Fin F, D f i b
theorem totalBSDemand_def (D : SlotRequestSlice F nBS) :
    totalBSDemand D = fun b ↦ ∑ f : Fin F, ∑ i : Fin F, D f i b := by rfl
@[simp, grind =] theorem totalBSDemand_apply (D : SlotRequestSlice F nBS) (b : Fin nBS) :
    totalBSDemand D b = ∑ f : Fin F, ∑ i : Fin F, D f i b := by rfl

/-- Under nonnegative slot requests, `primaryFileDemand` is nonnegative. -/
theorem primaryFileDemand_nonneg {D : SlotRequestSlice F nBS} (hD : IsNonnegSlotRequest D)
    (b : Fin nBS) (f : Fin F) : 0 ≤ primaryFileDemand D b f :=
  Finset.sum_nonneg fun i _ ↦ hD f i b

/-- Under nonnegative slot requests, `recommendedFileDemand` is nonnegative. -/
theorem recommendedFileDemand_nonneg {D : SlotRequestSlice F nBS} (hD : IsNonnegSlotRequest D)
    (b : Fin nBS) (f : Fin F) : 0 ≤ recommendedFileDemand D b f :=
  Finset.sum_nonneg fun i _ ↦ hD i f b

/-- Under nonnegative slot requests, `totalBSDemand` is nonnegative. -/
theorem totalBSDemand_nonneg {D : SlotRequestSlice F nBS} (hD : IsNonnegSlotRequest D)
    (b : Fin nBS) : 0 ≤ totalBSDemand D b :=
  Finset.sum_nonneg fun f _ ↦ Finset.sum_nonneg fun i _ ↦ hD f i b

/-- Summing `primaryFileDemand D b f` over all files `f` recovers `totalBSDemand D b`. -/
theorem sum_primaryFileDemand_eq_totalBSDemand (D : SlotRequestSlice F nBS) (b : Fin nBS) :
    (∑ f : Fin F, primaryFileDemand D b f) = totalBSDemand D b := by rfl

/-- Summing `recommendedFileDemand D b f` over all files `f` recovers `totalBSDemand D b`. -/
theorem sum_recommendedFileDemand_eq_totalBSDemand (D : SlotRequestSlice F nBS) (b : Fin nBS) :
    (∑ f : Fin F, recommendedFileDemand D b f) = totalBSDemand D b := by
  simp only [recommendedFileDemand_apply, totalBSDemand_apply]; exact Finset.sum_comm

private lemma primaryShare_bounds {D : SlotRequestSlice F nBS} (hD : IsNonnegSlotRequest D)
    (b : Fin nBS) (f : Fin F) :
    0 ≤ primaryFileDemand D b f / totalBSDemand D b ∧
      primaryFileDemand D b f / totalBSDemand D b ≤ 1 := by
  refine ⟨div_nonneg (primaryFileDemand_nonneg hD b f) (totalBSDemand_nonneg hD b), ?_⟩
  by_cases htot : totalBSDemand D b ≤ 0
  · rw [le_antisymm htot (totalBSDemand_nonneg hD b), div_zero]; exact zero_le_one
  · push Not at htot
    rw [div_le_one htot, ← sum_primaryFileDemand_eq_totalBSDemand]
    exact Finset.single_le_sum (fun f' _ ↦ primaryFileDemand_nonneg hD b f') (Finset.mem_univ f)

/-- Single-slot normalized cache hit rate $(\sum_{f, i} D_{fibt} c(f)) / (\sum_{f, i} D_{fibt})$. -/
noncomputable def cacheHitRate (D : SlotRequestSlice F nBS) (b : Fin nBS) (c : Fin F → ℝ) : ℝ :=
  (∑ f : Fin F, ∑ i : Fin F, D f i b * c f) / totalBSDemand D b
theorem cacheHitRate_def (D : SlotRequestSlice F nBS) (b : Fin nBS) :
    cacheHitRate D b =
      fun c ↦ (∑ f : Fin F, ∑ i : Fin F, D f i b * c f) / totalBSDemand D b := by rfl
@[simp, grind =] theorem cacheHitRate_apply (D : SlotRequestSlice F nBS) (b : Fin nBS)
    (c : Fin F → ℝ) :
    cacheHitRate D b c =
      (∑ f : Fin F, ∑ i : Fin F, D f i b * c f) / (∑ f : Fin F, ∑ i : Fin F, D f i b) := by rfl

/-- Factorization of `cacheHitRate` into `c f` weighted by primary file demand shares. -/
theorem cacheHitRate_eq_sum_primary_div (D : SlotRequestSlice F nBS) (b : Fin nBS)
    (c : Fin F → ℝ) :
    cacheHitRate D b c = ∑ f : Fin F, c f * (primaryFileDemand D b f / totalBSDemand D b) := by
  rw [cacheHitRate_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [primaryFileDemand_apply, totalBSDemand_apply, ← Finset.sum_mul, mul_comm, mul_div_assoc]

/-- When slot requests and cache status entries are nonnegative, `cacheHitRate` is nonnegative. -/
theorem cacheHitRate_nonneg {D : SlotRequestSlice F nBS} {b : Fin nBS} {c : Fin F → ℝ}
    (hD : IsNonnegSlotRequest D) (hc : ∀ f : Fin F, 0 ≤ c f) : 0 ≤ cacheHitRate D b c := by
  rw [cacheHitRate_apply, ← totalBSDemand_apply]
  exact div_nonneg (Finset.sum_nonneg fun f _ ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hD f i b) (hc f)) (totalBSDemand_nonneg hD b)

/-- When slot requests are nonnegative and $c(f) \le 1$, `cacheHitRate` is at most $1$. -/
theorem cacheHitRate_le_one {D : SlotRequestSlice F nBS} {b : Fin nBS} {c : Fin F → ℝ}
    (hD : IsNonnegSlotRequest D) (hc : ∀ f : Fin F, c f ≤ 1) : cacheHitRate D b c ≤ 1 := by
  rw [cacheHitRate_apply, ← totalBSDemand_apply]
  by_cases htot : totalBSDemand D b ≤ 0
  · rw [le_antisymm htot (totalBSDemand_nonneg hD b), div_zero]; exact zero_le_one
  · push Not at htot
    rw [div_le_one htot, totalBSDemand_apply]
    exact Finset.sum_le_sum fun f _ ↦ Finset.sum_le_sum fun i _ ↦
      (mul_le_mul_of_nonneg_left (hc f) (hD f i b)).trans_eq (mul_one _)

/-- If every file is cached (`∀ f, c f = 1`) and `0 < totalBSDemand D b`, `cacheHitRate` is `1`. -/
theorem cacheHitRate_eq_one_of_forall_eq_one {D : SlotRequestSlice F nBS} {b : Fin nBS}
    {c : Fin F → ℝ} (hc : ∀ f : Fin F, c f = 1) (htot : 0 < totalBSDemand D b) :
    cacheHitRate D b c = 1 := by
  rw [cacheHitRate_apply, ← totalBSDemand_apply]
  have hnum : (∑ f : Fin F, ∑ i : Fin F, D f i b * c f) = totalBSDemand D b := by
    rw [totalBSDemand_apply]
    exact Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hc f, mul_one]
  rw [hnum, div_self (ne_of_gt htot)]

/-- If no file is cached (`∀ f, c f = 0`), `cacheHitRate` equals `0`. -/
theorem cacheHitRate_eq_zero_of_forall_eq_zero (D : SlotRequestSlice F nBS) (b : Fin nBS)
    {c : Fin F → ℝ} (hc : ∀ f : Fin F, c f = 0) : cacheHitRate D b c = 0 := by simp [hc]

end SlotHitRate

section ConditionalExpectation
variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integrable_finset_sum_aux {ι : Type*} {μ : Measure Ω} (s : Finset ι)
    {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, g i ω) μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    simp_rw [Finset.sum_cons]
    exact (hg a (Finset.mem_cons_self a t)).add (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))

private lemma integral_finset_sum_aux {ι : Type*} {μ : Measure Ω} (s : Finset ι)
    {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    (∫ ω, (∑ i ∈ s, g i ω) ∂μ) = ∑ i ∈ s, ∫ ω, g i ω ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    have hgt : ∀ i ∈ t, Integrable (g i) μ := fun i hi ↦ hg i (Finset.mem_cons_of_mem hi)
    simp_rw [Finset.sum_cons]
    rw [integral_add (hg a (Finset.mem_cons_self a t)) (integrable_finset_sum_aux t hgt), ih hgt]

/-- Measure-theoretic conditional expected total cache hit rate across all base stations. -/
noncomputable def expectedTotalCacheHitRate (μ : Measure Ω) {F nBS : ℕ}
    (D : Ω → SlotRequestSlice F nBS) (c : Fin nBS → Fin F → ℝ) : ℝ :=
  ∫ ω, (∑ b : Fin nBS, cacheHitRate (D ω) b (c b)) ∂μ
theorem expectedTotalCacheHitRate_def (μ : Measure Ω) {F nBS : ℕ}
    (D : Ω → SlotRequestSlice F nBS) :
    expectedTotalCacheHitRate μ D =
      fun c ↦ ∫ ω, (∑ b : Fin nBS, cacheHitRate (D ω) b (c b)) ∂μ := by rfl
@[simp, grind =] theorem expectedTotalCacheHitRate_apply (μ : Measure Ω) {F nBS : ℕ}
    (D : Ω → SlotRequestSlice F nBS) (c : Fin nBS → Fin F → ℝ) :
    expectedTotalCacheHitRate μ D c =
      ∫ ω, (∑ b : Fin nBS, cacheHitRate (D ω) b (c b)) ∂μ := by rfl

/-- Expected normalized primary request share at base station `b` and file `f`. -/
noncomputable def expectedPrimaryRequestShare (μ : Measure Ω) {F nBS : ℕ}
    (D : Ω → SlotRequestSlice F nBS) (b : Fin nBS) (f : Fin F) : ℝ :=
  ∫ ω, (primaryFileDemand (D ω) b f / totalBSDemand (D ω) b) ∂μ
theorem expectedPrimaryRequestShare_def (μ : Measure Ω) {F nBS : ℕ}
    (D : Ω → SlotRequestSlice F nBS) :
    expectedPrimaryRequestShare μ D =
      fun b f ↦ ∫ ω, (primaryFileDemand (D ω) b f / totalBSDemand (D ω) b) ∂μ := by rfl
@[simp, grind =] theorem expectedPrimaryRequestShare_apply (μ : Measure Ω) {F nBS : ℕ}
    (D : Ω → SlotRequestSlice F nBS) (b : Fin nBS) (f : Fin F) :
    expectedPrimaryRequestShare μ D b f =
      ∫ ω, (primaryFileDemand (D ω) b f / totalBSDemand (D ω) b) ∂μ := by rfl

/-- Expected normalized recommended request share at base station `b` and file `f`. -/
noncomputable def expectedRecommendedRequestShare (μ : Measure Ω) {F nBS : ℕ}
    (D : Ω → SlotRequestSlice F nBS) (b : Fin nBS) (f : Fin F) : ℝ :=
  ∫ ω, (recommendedFileDemand (D ω) b f / totalBSDemand (D ω) b) ∂μ
theorem expectedRecommendedRequestShare_def (μ : Measure Ω) {F nBS : ℕ}
    (D : Ω → SlotRequestSlice F nBS) :
    expectedRecommendedRequestShare μ D =
      fun b f ↦ ∫ ω, (recommendedFileDemand (D ω) b f / totalBSDemand (D ω) b) ∂μ := by rfl
@[simp, grind =] theorem expectedRecommendedRequestShare_apply (μ : Measure Ω) {F nBS : ℕ}
    (D : Ω → SlotRequestSlice F nBS) (b : Fin nBS) (f : Fin F) :
    expectedRecommendedRequestShare μ D b f =
      ∫ ω, (recommendedFileDemand (D ω) b f / totalBSDemand (D ω) b) ∂μ := by rfl

/-- Transposed-index expected hit-rate objective weighting `c b f` by recommended request shares. -/
noncomputable def eq2bObjective (μ : Measure Ω) {F nBS : ℕ} (D : Ω → SlotRequestSlice F nBS)
    (c : Fin nBS → Fin F → ℝ) : ℝ :=
  ∑ b : Fin nBS, ∑ f : Fin F, c b f * expectedRecommendedRequestShare μ D b f
theorem eq2bObjective_def (μ : Measure Ω) {F nBS : ℕ} (D : Ω → SlotRequestSlice F nBS) :
    eq2bObjective μ D =
      fun c ↦ ∑ b : Fin nBS, ∑ f : Fin F, c b f * expectedRecommendedRequestShare μ D b f := by rfl
@[simp, grind =] theorem eq2bObjective_apply (μ : Measure Ω) {F nBS : ℕ}
    (D : Ω → SlotRequestSlice F nBS) (c : Fin nBS → Fin F → ℝ) :
    eq2bObjective μ D c =
      ∑ b : Fin nBS, ∑ f : Fin F, c b f * expectedRecommendedRequestShare μ D b f := by rfl

/-- Under a finite measure `μ` and measurable nonnegative request slices `D`, each normalized
primary request share lies in `[0, 1]` and is Bochner integrable. -/
theorem integrable_primaryShare (μ : Measure Ω) [IsFiniteMeasure μ] {F nBS : ℕ}
    (D : Ω → SlotRequestSlice F nBS) (b : Fin nBS) (f : Fin F)
    (hMeas : ∀ f i b, Measurable fun ω ↦ D ω f i b)
    (hNonneg : ∀ ω, IsNonnegSlotRequest (D ω)) :
    Integrable (fun ω ↦ primaryFileDemand (D ω) b f / totalBSDemand (D ω) b) μ := by
  have hNum : Measurable fun ω ↦ primaryFileDemand (D ω) b f :=
    Finset.measurable_sum Finset.univ fun i _ ↦ hMeas f i b
  have hDen : Measurable fun ω ↦ totalBSDemand (D ω) b :=
    Finset.measurable_sum Finset.univ fun f' _ ↦
      Finset.measurable_sum Finset.univ fun i _ ↦ hMeas f' i b
  refine Integrable.of_bound (hNum.div hDen).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hb := primaryShare_bounds (hNonneg ω) b f
  rw [Real.norm_of_nonneg hb.1]; exact hb.2

/-- Under a finite measure `μ` and measurable nonnegative request slices `D`, each normalized
recommended request share lies in `[0, 1]` and is Bochner integrable. -/
theorem integrable_recommendedShare (μ : Measure Ω) [IsFiniteMeasure μ] {F nBS : ℕ}
    (D : Ω → SlotRequestSlice F nBS) (b : Fin nBS) (f : Fin F)
    (hMeas : ∀ f i b, Measurable fun ω ↦ D ω f i b)
    (hNonneg : ∀ ω, IsNonnegSlotRequest (D ω)) :
    Integrable (fun ω ↦ recommendedFileDemand (D ω) b f / totalBSDemand (D ω) b) μ := by
  refine (integrable_primaryShare μ (fun ω f' i b' ↦ D ω i f' b') b f
    (fun f' i b' ↦ hMeas i f' b') (fun ω f' i b' ↦ hNonneg ω i f' b')).congr
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [primaryFileDemand_apply, recommendedFileDemand_apply, totalBSDemand_apply]
  rw [Finset.sum_comm]

/-- Linearity of Bochner integration rewrites `expectedTotalCacheHitRate` as the finite sum of
`c b f * expectedPrimaryRequestShare μ D b f`. -/
theorem expectedTotalCacheHitRate_eq_sum_primary (μ : Measure Ω) [IsFiniteMeasure μ] {F nBS : ℕ}
    (D : Ω → SlotRequestSlice F nBS) (c : Fin nBS → Fin F → ℝ)
    (hMeas : ∀ f i b, Measurable fun ω ↦ D ω f i b)
    (hNonneg : ∀ ω, IsNonnegSlotRequest (D ω)) :
    expectedTotalCacheHitRate μ D c =
      ∑ b : Fin nBS, ∑ f : Fin F, c b f * expectedPrimaryRequestShare μ D b f := by
  rw [expectedTotalCacheHitRate_apply]; simp_rw [cacheHitRate_eq_sum_primary_div]
  have hInt : ∀ b f,
      Integrable (fun ω ↦ c b f * (primaryFileDemand (D ω) b f / totalBSDemand (D ω) b)) μ :=
    fun b f ↦ (integrable_primaryShare μ D b f hMeas hNonneg).const_mul (c b f)
  rw [integral_finset_sum_aux Finset.univ fun b _ ↦
    integrable_finset_sum_aux Finset.univ fun f _ ↦ hInt b f]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [integral_finset_sum_aux Finset.univ fun f _ ↦ hInt b f]
  exact Finset.sum_congr rfl fun f _ ↦ by rw [integral_const_mul, expectedPrimaryRequestShare_apply]

/-- Under file-index symmetry `D ω f i b = D ω i f b`, `expectedTotalCacheHitRate` equals
`eq2bObjective`. -/
theorem expectedTotalCacheHitRate_eq_eq2b_of_symmetric (μ : Measure Ω) [IsFiniteMeasure μ]
    {F nBS : ℕ} (D : Ω → SlotRequestSlice F nBS) (c : Fin nBS → Fin F → ℝ)
    (hMeas : ∀ f i b, Measurable fun ω ↦ D ω f i b) (hNonneg : ∀ ω, IsNonnegSlotRequest (D ω))
    (hSymm : ∀ ω f i b, D ω f i b = D ω i f b) :
    expectedTotalCacheHitRate μ D c = eq2bObjective μ D c := by
  rw [expectedTotalCacheHitRate_eq_sum_primary μ D c hMeas hNonneg, eq2bObjective_apply]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun f _ ↦ congrArg (c b f * ·) ?_
  simp only [expectedPrimaryRequestShare_apply, expectedRecommendedRequestShare_apply,
    primaryFileDemand_apply, recommendedFileDemand_apply]
  exact congrArg (integral μ) (funext fun ω ↦
    congrArg (· / totalBSDemand (D ω) b) (Finset.sum_congr rfl fun i _ ↦ hSymm ω f i b))

end ConditionalExpectation

/-- Asymmetric 2-file, 2-base-station probability-space witness showing that
`expectedTotalCacheHitRate` and `eq2bObjective` disagree and induce opposite optimizers: `c`
uniquely maximizes `expectedTotalCacheHitRate` (`= 2`) while minimizing `eq2bObjective` (`= 0`). -/
theorem exists_asymmetric_expectedHitRate_ne_eq2b :
    ∃ (μ : Measure Bool) (D : Bool → SlotRequestSlice 2 2) (c : Fin 2 → Fin 2 → ℝ),
      IsProbabilityMeasure μ ∧ (∀ f i b, Measurable fun ω ↦ D ω f i b) ∧
      (∀ ω, IsNonnegSlotRequest (D ω)) ∧ (∀ ω b, 0 < totalBSDemand (D ω) b) ∧
      (∀ b : Fin 2, IsBinaryCachePlacement 1 (c b)) ∧
      expectedTotalCacheHitRate μ D c = 2 ∧ eq2bObjective μ D c = 0 ∧
      expectedTotalCacheHitRate μ D c ≠ eq2bObjective μ D c ∧
      (∀ c' : Fin 2 → Fin 2 → ℝ, (∀ b : Fin 2, IsBinaryCachePlacement 1 (c' b)) →
        expectedTotalCacheHitRate μ D c' ≤ expectedTotalCacheHitRate μ D c ∧
        (expectedTotalCacheHitRate μ D c' = expectedTotalCacheHitRate μ D c → c' = c) ∧
        eq2bObjective μ D c ≤ eq2bObjective μ D c') := by
  let μ : Measure Bool :=
    (2⁻¹ : ENNReal) • Measure.dirac true + (2⁻¹ : ENNReal) • Measure.dirac false
  have hProb : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      mul_one]
    exact ENNReal.inv_two_add_inv_two
  let D : Bool → SlotRequestSlice 2 2 :=
    fun ω f i _ ↦ if f = 0 ∧ i = 1 then (if ω then 1 else 2) else 0
  let c : Fin 2 → Fin 2 → ℝ := fun _ f ↦ if f = 0 then 1 else 0
  have hMeas : ∀ f i b, Measurable fun ω ↦ D ω f i b :=
    fun f i b ↦ Measurable.of_discrete
  have hNonneg : ∀ ω, IsNonnegSlotRequest (D ω) := fun ω f i _ ↦ by
    dsimp [D]; split_ifs <;> norm_num
  have hTot : ∀ ω b, totalBSDemand (D ω) b = if ω then 1 else 2 := fun ω b ↦ by
    simp only [totalBSDemand_apply, Fin.sum_univ_two, D]; cases ω <;> norm_num
  have hTotPos : ∀ ω b, 0 < totalBSDemand (D ω) b := fun ω b ↦ by
    rw [hTot ω b]; cases ω <;> norm_num
  have hPrimShare : ∀ b f : Fin 2,
      expectedPrimaryRequestShare μ D b f = if f = 0 then 1 else 0 := fun b f ↦ by
    rw [expectedPrimaryRequestShare_apply]
    have hfun : (fun ω : Bool ↦ primaryFileDemand (D ω) b f / totalBSDemand (D ω) b) =
        fun _ ↦ if f = 0 then (1 : ℝ) else 0 := funext fun ω ↦ by
      simp only [primaryFileDemand_apply, Fin.sum_univ_two, hTot ω b, D]
      fin_cases f <;> cases ω <;> norm_num
    rw [hfun, integral_const, probReal_univ, one_smul]
  have hRecShare : ∀ b f : Fin 2,
      expectedRecommendedRequestShare μ D b f = if f = 1 then 1 else 0 := fun b f ↦ by
    rw [expectedRecommendedRequestShare_apply]
    have hfun : (fun ω : Bool ↦ recommendedFileDemand (D ω) b f / totalBSDemand (D ω) b) =
        fun _ ↦ if f = 1 then (1 : ℝ) else 0 := funext fun ω ↦ by
      simp only [recommendedFileDemand_apply, Fin.sum_univ_two, hTot ω b, D]
      fin_cases f <;> cases ω <;> norm_num
    rw [hfun, integral_const, probReal_univ, one_smul]
  have hEvalHit : ∀ c' : Fin 2 → Fin 2 → ℝ,
      expectedTotalCacheHitRate μ D c' = c' 0 0 + c' 1 0 := fun c' ↦ by
    rw [expectedTotalCacheHitRate_eq_sum_primary μ D c' hMeas hNonneg]
    simp only [hPrimShare, Fin.sum_univ_two]; norm_num
  have hEvalEq2b : ∀ c' : Fin 2 → Fin 2 → ℝ,
      eq2bObjective μ D c' = c' 0 1 + c' 1 1 := fun c' ↦ by
    rw [eq2bObjective_apply]
    simp only [hRecShare, Fin.sum_univ_two]; norm_num
  have hcHit : expectedTotalCacheHitRate μ D c = 2 := by rw [hEvalHit]; simp [c]; norm_num
  have hcEq2b : eq2bObjective μ D c = 0 := by rw [hEvalEq2b]; simp [c]
  refine ⟨μ, D, c, hProb, hMeas, hNonneg, hTotPos,
    fun b ↦ ⟨fun f ↦ by fin_cases f <;> simp [c], by simp only [Fin.sum_univ_two, c]; norm_num⟩,
    hcHit, hcEq2b, by rw [hcHit, hcEq2b]; norm_num, fun c' hc' ↦ ?_⟩
  have hsum0 : c' 0 0 + c' 0 1 = 1 := by simpa [Fin.sum_univ_two] using (hc' 0).2
  have hsum1 : c' 1 0 + c' 1 1 = 1 := by simpa [Fin.sum_univ_two] using (hc' 1).2
  have hfrac0 := (hc' 0).toIsFractionalCachePlacement
  have hfrac1 := (hc' 1).toIsFractionalCachePlacement
  refine ⟨by rw [hEvalHit, hcHit]; linarith [(hfrac0.1 0).2, (hfrac1.1 0).2], fun heq ↦ ?_,
    by rw [hcEq2b, hEvalEq2b]; exact add_nonneg (hfrac0.1 1).1 (hfrac1.1 1).1⟩
  rw [hEvalHit, hcHit] at heq
  have hc'00 : c' 0 0 = 1 := by linarith [(hfrac0.1 0).2, (hfrac1.1 0).2]
  have hc'10 : c' 1 0 = 1 := by linarith [(hfrac0.1 0).2, (hfrac1.1 0).2]
  have hc'01 : c' 0 1 = 0 := by linarith
  have hc'11 : c' 1 1 = 0 := by linarith
  funext b f; fin_cases b <;> fin_cases f
  · simpa [c] using hc'00
  · simpa [c] using hc'01
  · simpa [c] using hc'10
  · simpa [c] using hc'11

/-! ### Most-Popular Caching (MPC) and Single- and Multi-BS Optimality -/

section MPC
variable {F : ℕ}

/-- A subset `S : Finset (Fin F)` is a top-`LBS` file subset for `score : Fin F → ℝ` if
`S.card = LBS` and every file in `S` dominates every file outside `S`. -/
def IsTopKSubset (LBS : ℕ) (score : Fin F → ℝ) (S : Finset (Fin F)) : Prop :=
  S.card = LBS ∧ ∀ f ∈ S, ∀ g ∉ S, score g ≤ score f
theorem isTopKSubset_def (LBS : ℕ) (score : Fin F → ℝ) (S : Finset (Fin F)) :
    IsTopKSubset LBS score S = (S.card = LBS ∧ ∀ f ∈ S, ∀ g ∉ S, score g ≤ score f) := by rfl
@[simp, grind =] theorem isTopKSubset_iff {LBS : ℕ} {score : Fin F → ℝ} {S : Finset (Fin F)} :
    IsTopKSubset LBS score S ↔ S.card = LBS ∧ ∀ f ∈ S, ∀ g ∉ S, score g ≤ score f := by rfl

/-- Any top-`LBS` file subset `S` maximizes $\sum_f c(f) \cdot \mathrm{score}(f)$ over all
fractional cache placements of capacity `(LBS : ℝ)`. -/
theorem indicatorCachePlacement_optimal_fractional {LBS : ℕ} {score : Fin F → ℝ}
    {S : Finset (Fin F)} (hS : IsTopKSubset LBS score S) {c : Fin F → ℝ}
    (hc : IsFractionalCachePlacement (LBS : ℝ) c) :
    (∑ f : Fin F, c f * score f) ≤ ∑ f : Fin F, indicatorCachePlacement S f * score f := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · have hL0 : LBS = 0 := by simpa using hS.1.symm
    have hsum0 : (∑ f : Fin F, c f) = 0 := by simpa [hL0] using hc.2
    have hc0 : ∀ f ∈ (Finset.univ : Finset (Fin F)), c f = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun f _ ↦ (hc.1 f).1).mp hsum0
    rw [Finset.sum_eq_zero fun f hf ↦ by rw [hc0 f hf, zero_mul]]; simp [indicatorCachePlacement]
  · rcases Finset.exists_min_image S score hSne with ⟨f₀, hf₀S, hf₀min⟩
    let m : ℝ := score f₀
    have hdiff : 0 ≤ ∑ f : Fin F, (indicatorCachePlacement S f - c f) * (score f - m) := by
      refine Finset.sum_nonneg fun f _ ↦ ?_
      by_cases hf : f ∈ S
      · exact mul_nonneg (by rw [indicatorCachePlacement_of_mem hf]; linarith [(hc.1 f).2])
          (sub_nonneg.mpr (hf₀min f hf))
      · exact mul_nonneg_of_nonpos_of_nonpos
          (by rw [indicatorCachePlacement_of_notMem hf]; linarith [(hc.1 f).1])
          (sub_nonpos.mpr (hS.2 f₀ hf₀S f hf))
    have hident :
        (∑ f : Fin F, indicatorCachePlacement S f * score f) - (∑ f : Fin F, c f * score f) =
          (∑ f : Fin F, (indicatorCachePlacement S f - c f) * (score f - m)) +
            ((∑ f : Fin F, indicatorCachePlacement S f) - (∑ f : Fin F, c f)) * m := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [sum_indicatorCachePlacement, hS.1, hc.2, sub_self, zero_mul, add_zero] at hident; linarith

/-- Any top-`LBS` file subset `S` maximizes $\sum_f c(f) \cdot \mathrm{score}(f)$ over all
binary cache placements of capacity `LBS`. -/
theorem indicatorCachePlacement_optimal_binary {LBS : ℕ} {score : Fin F → ℝ}
    {S : Finset (Fin F)} (hS : IsTopKSubset LBS score S) {c : Fin F → ℝ}
    (hc : IsBinaryCachePlacement LBS c) :
    (∑ f : Fin F, c f * score f) ≤ ∑ f : Fin F, indicatorCachePlacement S f * score f :=
  indicatorCachePlacement_optimal_fractional hS hc.toIsFractionalCachePlacement

/-- Top-`LBS` file subset `Order.topKFinset LBS score` for Most-Popular Caching (MPC). -/
noncomputable def mpcTopKSubset (LBS : ℕ) (score : Fin F → ℝ) : Finset (Fin F) :=
  Order.topKFinset LBS score
theorem mpcTopKSubset_def (LBS : ℕ) (score : Fin F → ℝ) :
    mpcTopKSubset LBS score = Order.topKFinset LBS score := by rfl
@[simp, grind =] theorem mpcTopKSubset_zero (score : Fin F → ℝ) : mpcTopKSubset 0 score = ∅ :=
  Order.topKFinset_zero score

/-- When `LBS ≤ F`, `mpcTopKSubset LBS score` satisfies `IsTopKSubset LBS score`. -/
theorem isTopKSubset_mpcTopKSubset {LBS : ℕ} (score : Fin F → ℝ) (hL : LBS ≤ F) :
    IsTopKSubset LBS score (mpcTopKSubset LBS score) :=
  ⟨Order.card_topKFinset hL score, fun _ hf _ hg ↦ Order.le_of_mem_topKFinset_of_notMem hf hg⟩

/-- The cardinality of `mpcTopKSubset LBS score` equals `LBS` whenever `LBS ≤ F`. -/
@[simp] theorem card_mpcTopKSubset {LBS : ℕ} (score : Fin F → ℝ) (hL : LBS ≤ F) :
    (mpcTopKSubset LBS score).card = LBS := Order.card_topKFinset hL score

/-- Single-BS Most-Popular Caching (MPC) placement caching the `LBS` highest-score files. -/
noncomputable def mpcCachePlacement (LBS : ℕ) (score : Fin F → ℝ) : Fin F → ℝ :=
  Order.topKIndicator LBS score
theorem mpcCachePlacement_def (LBS : ℕ) (score : Fin F → ℝ) :
    mpcCachePlacement LBS score = Order.topKIndicator LBS score := by rfl
theorem mpcCachePlacement_eq_indicatorCachePlacement (LBS : ℕ) (score : Fin F → ℝ) :
    mpcCachePlacement LBS score = indicatorCachePlacement (mpcTopKSubset LBS score) := by
  ext f; exact Order.topKIndicator_apply LBS score f
@[simp, grind =] theorem mpcCachePlacement_apply (LBS : ℕ) (score : Fin F → ℝ) (f : Fin F) :
    mpcCachePlacement LBS score f = if f ∈ mpcTopKSubset LBS score then 1 else 0 :=
  Order.topKIndicator_apply LBS score f

/-- When `LBS ≤ F`, `mpcCachePlacement LBS score` satisfies `IsBinaryCachePlacement LBS`. -/
theorem isBinaryCachePlacement_mpcCachePlacement {LBS : ℕ} (score : Fin F → ℝ) (hL : LBS ≤ F) :
    IsBinaryCachePlacement LBS (mpcCachePlacement LBS score) :=
  ⟨Order.topKIndicator_mem_zero_one LBS score, Order.sum_topKIndicator hL score⟩

/-- When `LBS ≤ F`, `mpcCachePlacement LBS score` satisfies `IsFractionalCachePlacement`. -/
theorem isFractionalCachePlacement_mpcCachePlacement {LBS : ℕ} (score : Fin F → ℝ) (hL : LBS ≤ F) :
    IsFractionalCachePlacement (LBS : ℝ) (mpcCachePlacement LBS score) :=
  (isBinaryCachePlacement_mpcCachePlacement score hL).toIsFractionalCachePlacement

/-- Single-BS MPC maximizes $\sum_f c(f) \cdot \mathrm{score}(f)$ over fractional placements. -/
theorem mpcCachePlacement_optimal_fractional {LBS : ℕ} (score : Fin F → ℝ) (hL : LBS ≤ F)
    {c : Fin F → ℝ} (hc : IsFractionalCachePlacement (LBS : ℝ) c) :
    (∑ f : Fin F, c f * score f) ≤ ∑ f : Fin F, mpcCachePlacement LBS score f * score f := by
  rw [mpcCachePlacement_eq_indicatorCachePlacement]
  exact indicatorCachePlacement_optimal_fractional (isTopKSubset_mpcTopKSubset score hL) hc

/-- Single-BS MPC maximizes $\sum_f c(f) \cdot \mathrm{score}(f)$ over binary placements. -/
theorem mpcCachePlacement_optimal_binary {LBS : ℕ} (score : Fin F → ℝ) (hL : LBS ≤ F)
    {c : Fin F → ℝ} (hc : IsBinaryCachePlacement LBS c) :
    (∑ f : Fin F, c f * score f) ≤ ∑ f : Fin F, mpcCachePlacement LBS score f * score f :=
  mpcCachePlacement_optimal_fractional score hL hc.toIsFractionalCachePlacement

end MPC

section MultiBSMPC
variable {F nBS : ℕ}

/-- Multi-BS Most-Popular Caching (MPC) placement applying `mpcCachePlacement LBS` per BS. -/
noncomputable def multiBSMpcPlacement (LBS : ℕ) (score : Fin nBS → Fin F → ℝ) :
    Fin nBS → Fin F → ℝ := fun b ↦ mpcCachePlacement LBS (score b)
theorem multiBSMpcPlacement_def (LBS : ℕ) (score : Fin nBS → Fin F → ℝ) :
    multiBSMpcPlacement LBS score = fun b ↦ mpcCachePlacement LBS (score b) := by rfl
@[simp, grind =] theorem multiBSMpcPlacement_apply (LBS : ℕ) (score : Fin nBS → Fin F → ℝ)
    (b : Fin nBS) (f : Fin F) :
    multiBSMpcPlacement LBS score b f = mpcCachePlacement LBS (score b) f := by rfl

/-- When `LBS ≤ F`, `multiBSMpcPlacement LBS score` is a valid binary cache placement per BS. -/
theorem isBinaryCachePlacement_multiBSMpcPlacement {LBS : ℕ} (score : Fin nBS → Fin F → ℝ)
    (hL : LBS ≤ F) (b : Fin nBS) :
    IsBinaryCachePlacement LBS (multiBSMpcPlacement LBS score b) :=
  isBinaryCachePlacement_mpcCachePlacement (score b) hL

/-- When `LBS ≤ F`, `multiBSMpcPlacement LBS score` is a valid fractional placement per BS. -/
theorem isFractionalCachePlacement_multiBSMpcPlacement {LBS : ℕ} (score : Fin nBS → Fin F → ℝ)
    (hL : LBS ≤ F) (b : Fin nBS) :
    IsFractionalCachePlacement (LBS : ℝ) (multiBSMpcPlacement LBS score b) :=
  isFractionalCachePlacement_mpcCachePlacement (score b) hL

/-- Multi-BS MPC maximizes $\sum_b \sum_f c_b(f) \cdot \mathrm{score}_b(f)$ over per-BS
fractional cache placements when `LBS ≤ F`. -/
theorem multiBSMpcPlacement_optimal_fractional {LBS : ℕ} (score : Fin nBS → Fin F → ℝ)
    (hL : LBS ≤ F) {c : Fin nBS → Fin F → ℝ}
    (hc : ∀ b : Fin nBS, IsFractionalCachePlacement (LBS : ℝ) (c b)) :
    (∑ b : Fin nBS, ∑ f : Fin F, c b f * score b f) ≤
      ∑ b : Fin nBS, ∑ f : Fin F, multiBSMpcPlacement LBS score b f * score b f :=
  Finset.sum_le_sum fun b _ ↦ mpcCachePlacement_optimal_fractional (score b) hL (hc b)

/-- Multi-BS MPC maximizes $\sum_b \sum_f c_b(f) \cdot \mathrm{score}_b(f)$ over per-BS binary
cache placements when `LBS ≤ F`. -/
theorem multiBSMpcPlacement_optimal_binary {LBS : ℕ} (score : Fin nBS → Fin F → ℝ)
    (hL : LBS ≤ F) {c : Fin nBS → Fin F → ℝ}
    (hc : ∀ b : Fin nBS, IsBinaryCachePlacement LBS (c b)) :
    (∑ b : Fin nBS, ∑ f : Fin F, c b f * score b f) ≤
      ∑ b : Fin nBS, ∑ f : Fin F, multiBSMpcPlacement LBS score b f * score b f :=
  Finset.sum_le_sum fun b _ ↦ mpcCachePlacement_optimal_binary (score b) hL (hc b)

/-- Multi-BS MPC on `expectedPrimaryRequestShare μ D` maximizes `expectedTotalCacheHitRate μ D`
over all per-BS fractional cache placements when `LBS ≤ F`. -/
theorem multiBSMpcPlacement_optimal_expectedTotalCacheHitRate {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {LBS : ℕ} (D : Ω → SlotRequestSlice F nBS)
    (hL : LBS ≤ F) (hMeas : ∀ f i b, Measurable fun ω ↦ D ω f i b)
    (hNonneg : ∀ ω, IsNonnegSlotRequest (D ω)) {c : Fin nBS → Fin F → ℝ}
    (hc : ∀ b : Fin nBS, IsFractionalCachePlacement (LBS : ℝ) (c b)) :
    expectedTotalCacheHitRate μ D c ≤
      expectedTotalCacheHitRate μ D
        (multiBSMpcPlacement LBS (expectedPrimaryRequestShare μ D)) := by
  rw [expectedTotalCacheHitRate_eq_sum_primary μ D c hMeas hNonneg,
    expectedTotalCacheHitRate_eq_sum_primary μ D _ hMeas hNonneg]
  exact multiBSMpcPlacement_optimal_fractional (expectedPrimaryRequestShare μ D) hL hc

/-- Multi-BS MPC on `expectedPrimaryRequestShare μ D` maximizes `expectedTotalCacheHitRate μ D`
over all per-BS binary cache placements when `LBS ≤ F`. -/
theorem multiBSMpcPlacement_optimal_expectedTotalCacheHitRate_binary {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] {LBS : ℕ}
    (D : Ω → SlotRequestSlice F nBS) (hL : LBS ≤ F)
    (hMeas : ∀ f i b, Measurable fun ω ↦ D ω f i b)
    (hNonneg : ∀ ω, IsNonnegSlotRequest (D ω)) {c : Fin nBS → Fin F → ℝ}
    (hc : ∀ b : Fin nBS, IsBinaryCachePlacement LBS (c b)) :
    expectedTotalCacheHitRate μ D c ≤
      expectedTotalCacheHitRate μ D
        (multiBSMpcPlacement LBS (expectedPrimaryRequestShare μ D)) :=
  multiBSMpcPlacement_optimal_expectedTotalCacheHitRate μ D hL hMeas hNonneg
    fun b ↦ (hc b).toIsFractionalCachePlacement

/-- Multi-BS MPC on `expectedRecommendedRequestShare μ D` maximizes `eq2bObjective μ D` over all
per-BS fractional cache placements when `LBS ≤ F`. -/
theorem multiBSMpcPlacement_optimal_eq2bObjective {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {LBS : ℕ} (D : Ω → SlotRequestSlice F nBS) (hL : LBS ≤ F)
    {c : Fin nBS → Fin F → ℝ} (hc : ∀ b : Fin nBS, IsFractionalCachePlacement (LBS : ℝ) (c b)) :
    eq2bObjective μ D c ≤
      eq2bObjective μ D (multiBSMpcPlacement LBS (expectedRecommendedRequestShare μ D)) :=
  multiBSMpcPlacement_optimal_fractional (expectedRecommendedRequestShare μ D) hL hc

end MultiBSMPC

end Papers.arxiv_2101_12146
