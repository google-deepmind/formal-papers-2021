module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Na Tang, Hongying Tang, Tho Le-Ngoc,
   Baoqing Li, and Xiaobing Yuan, "Lifetime Maximization for UAV-Enabled Cognitive-NOMA IoT
   Networks: Joint Location, Power, and Decoding Order Optimization", arXiv:2110.01133 (v2),
   https://arxiv.org/abs/2110.01133. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_01133.Defs
public import PaperLib.Combinatorics.Digraph.Tournament

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card

/-!
# Binary-Order Reformulation and Decoding-Order Equivalence

This module formalizes Section IV-A and Appendices B–D of `arXiv:2110.01133v2` (Na Tang, Hongying
Tang, Tho Le-Ngoc, Baoqing Li, and Xiaobing Yuan), establishing the exact equivalence between the
permutation-based formulation (`IsFeasibleP2`) and the binary-matrix reformulation (`IsFeasibleP3`)
via transitive tournaments on `Fin K`:

1. **Transitive tournament structure**: `alphaDigraph α` is a transitive tournament on `Fin K`
   whenever `IsBinaryOrder w H q α` holds (`isTournament_and_isTrans_alphaDigraph`), and satisfies
   the quadratic transitivity inequality `α k j * α j i ≤ α k i` (`alpha_mul_le_of_isBinaryOrder`).
2. **Row sums and rank-order bijection**: distinct rows of `α` satisfy
   `1 ≤ |rowSum α k - rowSum α i|` (`lemma01_rowSum_abs_diff_ge_one`), inducing the canonical rank
   map `orderIndex α : Fin K → Fin K` and permutation `orderIndexPerm α hα : Equiv.Perm (Fin K)`
   with `α k j = 1 ↔ orderIndex α k < orderIndex α j` (`lemma02_alpha_eq_one_iff_orderIndex_lt`).
3. **QoS interference equivalence**: under `IsBinaryOrder w H q α`, the binary interference sum
   equals the rank-ordered interference sum (`interferenceBinary_eq_orderIndex_sum`), yielding
   `prop1_qos_iff_orderIndex_qos`.
4. **Exact feasibility and optimal-value equivalence**: `prop2_P3_to_P2` maps any feasible solution
   of `IsFeasibleP3` to a feasible solution of `IsFeasibleP2` via `(orderIndexPerm α _).symm`,
   `prop3_P2_to_P3` maps any feasible solution of `IsFeasibleP2` to `IsFeasibleP3` via
   `alphaOfPerm π`, and `prop4_feasibleObjectiveSet_eq`, `prop4_sInf_eq`, and `prop4_isLeast_iff`
   prove equality of feasible objective sets, infima, and minima.

## Main declarations

* `Papers.arxiv_2110_01133.alphaDigraph`, `isTournament_and_isTrans_alphaDigraph`,
  `alpha_mul_le_of_isBinaryOrder`.
* `Papers.arxiv_2110_01133.rowSum`, `rowSumNat`, `orderIndex`, `orderIndexPerm`,
  `lemma01_rowSum_abs_diff_ge_one`, `lemma02_alpha_eq_one_iff_orderIndex_lt`.
* `Papers.arxiv_2110_01133.interferenceBinary_eq_orderIndex_sum`,
  `prop1_qos_iff_orderIndex_qos`.
* `Papers.arxiv_2110_01133.prop2_P3_to_P2`, `alphaOfPerm`, `prop3_P2_to_P3`,
  `prop4_feasibleObjectiveSet_eq`, `prop4_sInf_eq`, `prop4_isLeast_iff`,
  `exists_intended_feasible_P3_fin2`.

## Source correspondence

Read against `IEEEtran.tex` (`arXiv:2110.01133v2`):

* Section IV-A (Problem (24), `IEEEtran.tex:634–645`): `alphaDigraph`,
  `isTournament_and_isTrans_alphaDigraph`, `alpha_mul_le_of_isBinaryOrder`.
* Appendix B, Lemma 3 (`IEEEtran.tex:1143–1145`): `rowSum`, `lemma01_rowSum_abs_diff_ge_one`.
* Appendix B, Lemma 4 (`IEEEtran.tex:1180–1185`): `rowSumNat`, `rowSumNat_cast_eq_rowSum`,
  `rowSumNat_lt`, `orderIndex`, `orderIndex_injective`, `orderIndexPerm`,
  `lemma02_alpha_eq_one_iff_orderIndex_lt`, `lemma02_alpha_eq_zero_iff_orderIndex_le`,
  `alpha_orderIndexPerm_symm`.
* Proposition 1 (`IEEEtran.tex:663–669` and Appendix B): `interferenceBinary_eq_orderIndex_sum`,
  `prop1_qos_iff_orderIndex_qos`.
* Proposition 2 (`IEEEtran.tex:676–680` and Appendix C, `IEEEtran.tex:1243–1295`):
  `dist3D_gap_eq_of_isBinaryOrder`, `isDistSorted_orderIndexPerm_symm`,
  `sinr_orderIndexPerm_symm_eq_sinrBinary`, `prop2_P3_to_P2`.
* Proposition 3 (`IEEEtran.tex:684–692` and Appendix D, `IEEEtran.tex:1297–1351`):
  `alphaOfPerm`, `isBinaryOrder_alphaOfPerm`, `sinrBinary_alphaOfPerm_eq_sinr`, `prop3_P2_to_P3`.
* Proposition 4 (`IEEEtran.tex:701–703`): `prop4_feasibleObjectiveSet_eq`, `prop4_sInf_eq`,
  `prop4_isLeast_iff`.
-/

public section
noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2110_01133

/-! ### 1. Binary Order Digraph and Transitive Tournament Structure -/

section TournamentStructure

/-- Directed graph on `Fin K` induced by a binary decoding-order matrix `α`, with an arc from `k`
to `j` whenever `α k j = 1` (signifying that device `k` is decoded before device `j`). -/
def alphaDigraph {K : ℕ} (α : Fin K → Fin K → ℝ) : Digraph (Fin K) where
  Adj k j := α k j = 1

/-- Defining formula for `alphaDigraph`. -/
theorem alphaDigraph_def {K : ℕ} (α : Fin K → Fin K → ℝ) :
    alphaDigraph α = ⟨fun k j ↦ α k j = 1⟩ := by rfl

/-- Adjacency characterization for `alphaDigraph`. -/
@[simp, grind =]
theorem alphaDigraph_adj {K : ℕ} (α : Fin K → Fin K → ℝ) (k j : Fin K) :
    (alphaDigraph α).Adj k j ↔ α k j = 1 := by rfl

/-- Linear transitivity and `{0, 1}`-valuedness imply the multiplicative transitivity constraint
`α k j * α j i ≤ α k i`. -/
theorem alpha_mul_le_of_isBinaryOrder {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)} {H : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} {α : Fin K → Fin K → ℝ}
    (hα : IsBinaryOrder w H q α) (k j i : Fin K) :
    α k j * α j i ≤ α k i := by
  have htr := ((isBinaryOrder_def w H q α).mp hα).2.2.2 k j i
  rcases isBinaryOrder_zero_or_one hα k j with hkj | hkj <;>
    rcases isBinaryOrder_zero_or_one hα j i with hji | hji <;>
    rcases isBinaryOrder_zero_or_one hα k i with hki | hki <;>
    · rw [hkj, hji, hki] at htr ⊢
      linarith

/-- Any binary decoding-order matrix satisfying `IsBinaryOrder` defines a transitive tournament on
`Fin K`. -/
theorem isTournament_and_isTrans_alphaDigraph {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)}
    {H : ℝ} {q : EuclideanSpace ℝ (Fin 2)} {α : Fin K → Fin K → ℝ}
    (hα : IsBinaryOrder w H q α) :
    (alphaDigraph α).IsTournament ∧ IsTrans (Fin K) (alphaDigraph α).Adj := by
  have hbin := (isBinaryOrder_def w H q α).mp hα
  refine ⟨?_, ⟨fun k j i hkj hji ↦ ?_⟩⟩
  · rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
    refine ⟨fun k hk ↦ ?_, fun k j hne ↦ ?_⟩
    · rw [alphaDigraph_adj] at hk
      linarith [hbin.2.1 k]
    · have hpair := hbin.2.2.1 k j hne
      rw [alphaDigraph_adj, alphaDigraph_adj]
      refine ⟨fun h1 h2 ↦ by linarith, fun hn ↦ ?_⟩
      have hjk0 := (isBinaryOrder_zero_or_one hα j k).resolve_right hn
      linarith
  · rw [alphaDigraph_adj] at hkj hji ⊢
    have htr := hbin.2.2.2 k j i
    rcases isBinaryOrder_zero_or_one hα k i with hki | hki
    · linarith
    · exact hki

end TournamentStructure

/-! ### 2. Row Sums, Strict Separation, and Rank-Order Permutation -/

section RowSumsAndRankOrder

/-- Row sum `∑ j, α k j` counting how many devices are decoded strictly after device `k`. -/
def rowSum {K : ℕ} (α : Fin K → Fin K → ℝ) (k : Fin K) : ℝ :=
  ∑ j : Fin K, α k j

/-- Defining formula for `rowSum`. -/
theorem rowSum_def {K : ℕ} (α : Fin K → Fin K → ℝ) :
    rowSum α = fun k ↦ ∑ j : Fin K, α k j := by rfl

/-- Evaluation lemma for `rowSum`. -/
@[simp, grind =]
theorem rowSum_apply {K : ℕ} (α : Fin K → Fin K → ℝ) (k : Fin K) :
    rowSum α k = ∑ j : Fin K, α k j := by rfl

private lemma rowSum_sub_rowSum_eq {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)} {H : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} {α : Fin K → Fin K → ℝ}
    (hα : IsBinaryOrder w H q α) {k i : Fin K} (hki : k ≠ i) :
    rowSum α k - rowSum α i =
      (α k i - α i k) + ∑ j ∈ (Finset.univ.erase k).erase i, (α k j - α i j) := by
  have hbin := (isBinaryOrder_def w H q α).mp hα
  rw [rowSum_apply, rowSum_apply, ← Finset.sum_sub_distrib]
  have hi_mem : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ i⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase _ _ hi_mem, hbin.2.1 k, hbin.2.1 i]
  ring

private lemma rowSum_sub_le_neg_one_of_zero {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)} {H : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} {α : Fin K → Fin K → ℝ}
    (hα : IsBinaryOrder w H q α) {k i : Fin K} (hki : k ≠ i) (h0 : α k i = 0) :
    rowSum α k - rowSum α i ≤ -1 := by
  have hbin := (isBinaryOrder_def w H q α).mp hα
  have hpair_ki := hbin.2.2.1 k i hki
  have h1 : α i k = 1 := by linarith
  rw [rowSum_sub_rowSum_eq hα hki, h0, h1]
  have hsum : ∑ j ∈ (Finset.univ.erase k).erase i, (α k j - α i j) ≤ 0 := by
    refine Finset.sum_nonpos fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hpair_ij := hbin.2.2.1 i j hji.symm
    have htr := hbin.2.2.2 k j i
    linarith
  linarith

private lemma one_le_rowSum_sub_of_one {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)} {H : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} {α : Fin K → Fin K → ℝ}
    (hα : IsBinaryOrder w H q α) {k i : Fin K} (hki : k ≠ i) (h1 : α k i = 1) :
    1 ≤ rowSum α k - rowSum α i := by
  have hbin := (isBinaryOrder_def w H q α).mp hα
  have hpair_ki := hbin.2.2.1 k i hki
  have h0 : α i k = 0 := by linarith
  rw [rowSum_sub_rowSum_eq hα hki, h1, h0]
  have hsum : 0 ≤ ∑ j ∈ (Finset.univ.erase k).erase i, (α k j - α i j) := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have htr := hbin.2.2.2 k i j
    linarith
  linarith

/-- Any two distinct devices have row sums separated by at least `1` under `IsBinaryOrder`. -/
theorem lemma01_rowSum_abs_diff_ge_one {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)} {H : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} {α : Fin K → Fin K → ℝ}
    (hα : IsBinaryOrder w H q α) {k i : Fin K} (hki : k ≠ i) :
    1 ≤ |rowSum α k - rowSum α i| := by
  rcases isBinaryOrder_zero_or_one hα k i with h0 | h1
  · have hle := rowSum_sub_le_neg_one_of_zero hα hki h0
    have := neg_le_abs (rowSum α k - rowSum α i)
    linarith
  · have hge := one_le_rowSum_sub_of_one hα hki h1
    exact hge.trans (le_abs_self _)

/-- Distinct devices have distinct row sums under `IsBinaryOrder`. -/
theorem lemma01_rowSum_ne {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)} {H : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} {α : Fin K → Fin K → ℝ}
    (hα : IsBinaryOrder w H q α) {k i : Fin K} (hki : k ≠ i) :
    rowSum α k ≠ rowSum α i := by
  intro heq
  have hge := lemma01_rowSum_abs_diff_ge_one hα hki
  rw [heq, sub_self, abs_zero] at hge
  linarith

/-- Characterization of `α k i = 1` via strict ordering of row sums under `IsBinaryOrder`. -/
theorem alpha_eq_one_iff_rowSum_lt {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)} {H : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} {α : Fin K → Fin K → ℝ}
    (hα : IsBinaryOrder w H q α) (k i : Fin K) :
    α k i = 1 ↔ rowSum α i < rowSum α k := by
  have hbin := (isBinaryOrder_def w H q α).mp hα
  by_cases hki : k = i
  · subst hki
    rw [hbin.2.1 k]
    constructor <;> intro h
    · norm_num at h
    · exact absurd h (lt_irrefl _)
  · constructor
    · intro h1
      have hge := one_le_rowSum_sub_of_one hα hki h1
      linarith
    · intro hlt
      rcases isBinaryOrder_zero_or_one hα k i with h0 | h1
      · have hle := rowSum_sub_le_neg_one_of_zero hα hki h0
        linarith
      · exact h1

/-- Natural-number count of entries equal to `1` in row `k` of `α`. -/
def rowSumNat {K : ℕ} (α : Fin K → Fin K → ℝ) (k : Fin K) : ℕ := by
  classical exact (Finset.univ.filter fun j ↦ α k j = 1).card

/-- Characterization of `rowSumNat` as the cardinality of `{j | α k j = 1}`. -/
theorem rowSumNat_def {K : ℕ} (α : Fin K → Fin K → ℝ) (k : Fin K) :
    rowSumNat α k = ({j : Fin K | α k j = 1} : Set (Fin K)).ncard := by
  classical
  rw [rowSumNat, ← Set.ncard_coe_finset]
  congr 1
  ext j
  simp

/-- `rowSumNat α k` equals the out-degree of vertex `k` in `alphaDigraph α`. -/
theorem rowSumNat_eq_outDegree {K : ℕ} (α : Fin K → Fin K → ℝ) (k : Fin K) :
    rowSumNat α k = (alphaDigraph α).outDegree k := by
  rw [rowSumNat_def, Digraph.outDegree_eq_ncard]
  rfl

/-- Characterization of `rowSumNat` as a `Finset.filter` cardinality for any decidable instance. -/
theorem rowSumNat_eq_card_filter {K : ℕ} (α : Fin K → Fin K → ℝ) (k : Fin K)
    [DecidablePred fun j ↦ α k j = 1] :
    rowSumNat α k = (Finset.univ.filter fun j ↦ α k j = 1).card := by
  rw [rowSumNat]
  congr

/-- Under `IsBinaryOrder`, the natural-number row count casts to the real row sum `rowSum α k`. -/
theorem rowSumNat_cast_eq_rowSum {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)} {H : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} {α : Fin K → Fin K → ℝ}
    (hα : IsBinaryOrder w H q α) (k : Fin K) :
    (rowSumNat α k : ℝ) = rowSum α k := by
  classical
  rw [rowSumNat_eq_card_filter, rowSum_apply, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases isBinaryOrder_zero_or_one hα k j with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Under `IsBinaryOrder`, `rowSumNat α k` is strictly less than `K` because `α k k = 0`. -/
theorem rowSumNat_lt {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)} {H : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} {α : Fin K → Fin K → ℝ}
    (hα : IsBinaryOrder w H q α) (k : Fin K) :
    rowSumNat α k < K := by
  classical
  have hbin := (isBinaryOrder_def w H q α).mp hα
  rw [rowSumNat_eq_card_filter]
  have hsub : (Finset.univ.filter fun j ↦ α k j = 1) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩
    have hmem : k ∈ Finset.univ.filter fun j ↦ α k j = 1 := heq.symm ▸ Finset.mem_univ k
    have hk1 : α k k = 1 := (Finset.mem_filter.mp hmem).2
    linarith [hbin.2.1 k]
  simpa using Finset.card_lt_card hsub

/-- Zero-based decoding rank `K - 1 - rowSumNat α k` of device `k` induced by `α`. -/
def orderIndex {K : ℕ} (α : Fin K → Fin K → ℝ) (k : Fin K) : Fin K :=
  ⟨K - 1 - rowSumNat α k, by have hk := k.isLt; omega⟩

/-- Defining formula for `orderIndex`. -/
theorem orderIndex_def {K : ℕ} (α : Fin K → Fin K → ℝ) :
    orderIndex α = fun k : Fin K ↦ ⟨K - 1 - rowSumNat α k, by have hk := k.isLt; omega⟩ := by
  rfl

/-- Evaluation formula for `orderIndex`. -/
theorem orderIndex_apply {K : ℕ} (α : Fin K → Fin K → ℝ) (k : Fin K) :
    orderIndex α k = ⟨K - 1 - rowSumNat α k, by have hk := k.isLt; omega⟩ := by rfl

/-- Value of `orderIndex α k` in `ℕ`. -/
@[simp, grind =]
theorem orderIndex_val {K : ℕ} (α : Fin K → Fin K → ℝ) (k : Fin K) :
    (orderIndex α k).val = K - 1 - rowSumNat α k := by rfl

/-- Under `IsBinaryOrder`, `(orderIndex α k).val` equals the in-degree of `k` in `alphaDigraph α`.
-/
theorem orderIndex_val_eq_inDegree {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)} {H : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} {α : Fin K → Fin K → ℝ}
    (hα : IsBinaryOrder w H q α) (k : Fin K) :
    (orderIndex α k).val = (alphaDigraph α).inDegree k := by
  have ht := (isTournament_and_isTrans_alphaDigraph hα).1
  have hdeg := ht.outDegree_add_inDegree k
  rw [Fintype.card_fin, ← rowSumNat_eq_outDegree] at hdeg
  rw [orderIndex_val]
  omega

/-- The rank-order map `orderIndex α` is injective whenever `IsBinaryOrder w H q α` holds. -/
theorem orderIndex_injective {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)} {H : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} {α : Fin K → Fin K → ℝ}
    (hα : IsBinaryOrder w H q α) :
    Function.Injective (orderIndex α) := by
  intro k i hki
  by_contra hne
  have hval : (orderIndex α k).val = (orderIndex α i).val := congrArg Fin.val hki
  rw [orderIndex_val, orderIndex_val] at hval
  have hk_lt := rowSumNat_lt hα k
  have hi_lt := rowSumNat_lt hα i
  have hnat : rowSumNat α k = rowSumNat α i := by omega
  have hreal : rowSum α k = rowSum α i := by
    rw [← rowSumNat_cast_eq_rowSum hα k, ← rowSumNat_cast_eq_rowSum hα i, hnat]
  exact lemma01_rowSum_ne hα hne hreal

/-- The decoding-rank permutation `Fin K ≃ Fin K` sending device `k` to its decoding position
`orderIndex α k`. -/
def orderIndexPerm {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)} {H : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} (α : Fin K → Fin K → ℝ)
    (hα : IsBinaryOrder w H q α) : Equiv.Perm (Fin K) :=
  Equiv.ofBijective (orderIndex α)
    ((Fintype.bijective_iff_injective_and_card (orderIndex α)).mpr
      ⟨orderIndex_injective hα, rfl⟩)

/-- Defining formula for `orderIndexPerm`. -/
theorem orderIndexPerm_def {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)} {H : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} (α : Fin K → Fin K → ℝ)
    (hα : IsBinaryOrder w H q α) :
    orderIndexPerm α hα =
      Equiv.ofBijective (orderIndex α)
        ((Fintype.bijective_iff_injective_and_card (orderIndex α)).mpr
          ⟨orderIndex_injective hα, rfl⟩) := by rfl

/-- Forward evaluation of `orderIndexPerm`. -/
@[simp]
theorem orderIndexPerm_apply {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)} {H : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} (α : Fin K → Fin K → ℝ)
    (hα : IsBinaryOrder w H q α) (k : Fin K) :
    orderIndexPerm α hα k = orderIndex α k := by rfl

/-- Applying `orderIndex` to `(orderIndexPerm α hα).symm m` recovers `m`. -/
@[simp]
theorem orderIndex_orderIndexPerm_symm {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)} {H : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} (α : Fin K → Fin K → ℝ)
    (hα : IsBinaryOrder w H q α) (m : Fin K) :
    orderIndex α ((orderIndexPerm α hα).symm m) = m :=
  (orderIndexPerm α hα).apply_symm_apply m

/-- Applying `(orderIndexPerm α hα).symm` to `orderIndex α k` recovers `k`. -/
@[simp]
theorem orderIndexPerm_symm_orderIndex {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)} {H : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} (α : Fin K → Fin K → ℝ)
    (hα : IsBinaryOrder w H q α) (k : Fin K) :
    (orderIndexPerm α hα).symm (orderIndex α k) = k :=
  (orderIndexPerm α hα).symm_apply_apply k

/-- Under `IsBinaryOrder`, `α k j = 1` holds if and only if `orderIndex α k < orderIndex α j`. -/
theorem lemma02_alpha_eq_one_iff_orderIndex_lt {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)}
    {H : ℝ} {q : EuclideanSpace ℝ (Fin 2)} {α : Fin K → Fin K → ℝ}
    (hα : IsBinaryOrder w H q α) (k j : Fin K) :
    α k j = 1 ↔ orderIndex α k < orderIndex α j := by
  have hk_lt := rowSumNat_lt hα k
  have hj_lt := rowSumNat_lt hα j
  have hlt_iff : orderIndex α k < orderIndex α j ↔ rowSum α j < rowSum α k := by
    rw [Fin.lt_def, orderIndex_val, orderIndex_val, ← rowSumNat_cast_eq_rowSum hα k,
      ← rowSumNat_cast_eq_rowSum hα j, Nat.cast_lt]
    omega
  rw [hlt_iff]
  exact alpha_eq_one_iff_rowSum_lt hα k j

/-- Under `IsBinaryOrder`, `α k j = 0` holds if and only if `orderIndex α j ≤ orderIndex α k`. -/
theorem lemma02_alpha_eq_zero_iff_orderIndex_le {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)}
    {H : ℝ} {q : EuclideanSpace ℝ (Fin 2)} {α : Fin K → Fin K → ℝ}
    (hα : IsBinaryOrder w H q α) (k j : Fin K) :
    α k j = 0 ↔ orderIndex α j ≤ orderIndex α k := by
  rw [← not_lt, ← lemma02_alpha_eq_one_iff_orderIndex_lt hα k j]
  rcases isBinaryOrder_zero_or_one hα k j with h | h <;> simp [h]

/-- Sorted entry formula for `α` indexed by decoding rank `(orderIndexPerm α hα).symm`. -/
theorem alpha_orderIndexPerm_symm {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)} {H : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} {α : Fin K → Fin K → ℝ}
    (hα : IsBinaryOrder w H q α) (m n : Fin K) :
    α ((orderIndexPerm α hα).symm m) ((orderIndexPerm α hα).symm n) =
      if m < n then 1 else 0 := by
  split_ifs with hmn
  · exact (lemma02_alpha_eq_one_iff_orderIndex_lt hα _ _).mpr (by simpa using hmn)
  · exact (lemma02_alpha_eq_zero_iff_orderIndex_le hα _ _).mpr (by simpa using not_lt.mp hmn)

end RowSumsAndRankOrder

/-! ### 3. Binary Interference Reformulation (Proposition 1) -/

section Proposition1

/-- Under `IsBinaryOrder`, the binary NOMA interference sum at device `k` equals the sum of
received powers over all devices `j` with strictly larger decoding rank `orderIndex α k <
orderIndex α j`. -/
theorem interferenceBinary_eq_orderIndex_sum {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)}
    {H ρ₀ : ℝ} {q : EuclideanSpace ℝ (Fin 2)} {p : Fin K → ℝ} {α : Fin K → Fin K → ℝ}
    (hα : IsBinaryOrder w H q α) (k : Fin K) :
    (∑ j : Fin K, if j ≠ k then α k j * p j * channelGain ρ₀ H q (w j) else 0) =
      ∑ j : Fin K, if orderIndex α k < orderIndex α j then
        p j * channelGain ρ₀ H q (w j) else 0 := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjk : j = k
  · subst hjk; simp
  · simp only [hjk, ne_eq, not_false_eq_true, ↓reduceIte]
    split_ifs with hlt
    · rw [(lemma02_alpha_eq_one_iff_orderIndex_lt hα k j).mpr hlt, one_mul]
    · rw [(lemma02_alpha_eq_zero_iff_orderIndex_le hα k j).mpr (not_lt.mp hlt), zero_mul,
        zero_mul]

/-- Equivalent rank-ordered form of the binary-order QoS constraint under `IsBinaryOrder`. -/
theorem prop1_qos_iff_orderIndex_qos {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)}
    {H ρ₀ sigmaSq r_star : ℝ} {q : EuclideanSpace ℝ (Fin 2)} {p : Fin K → ℝ}
    {α : Fin K → Fin K → ℝ} (hα : IsBinaryOrder w H q α) (k : Fin K) :
    r_star ≤ Real.logb 2 (1 + sinrBinary w H ρ₀ sigmaSq q p α k) ↔
      r_star ≤ Real.logb 2 (1 + (p k * channelGain ρ₀ H q (w k)) /
        ((∑ j : Fin K, if orderIndex α k < orderIndex α j then
          p j * channelGain ρ₀ H q (w j) else 0) + sigmaSq)) := by
  rw [sinrBinary_apply, interferenceBinary_eq_orderIndex_sum hα k]

end Proposition1

/-! ### 4. From Binary Matrix to Decoding Permutation (Proposition 2) -/

section Proposition2

/-- Distance-gap sign identity `(2 α_{k,j} - 1)(d_k - d_j) + |d_k - d_j| = 0` for `k ≠ j` under
`IsBinaryOrder`. -/
theorem dist3D_gap_eq_of_isBinaryOrder {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)} {H : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} {α : Fin K → Fin K → ℝ}
    (hα : IsBinaryOrder w H q α) {k j : Fin K} (hkj : k ≠ j) :
    (2 * α k j - 1) * (dist3D q (w k) H - dist3D q (w j) H) +
      |dist3D q (w k) H - dist3D q (w j) H| = 0 := by
  have hcomp := ((isBinaryOrder_def w H q α).mp hα).1 k j hkj
  rcases lt_trichotomy (dist3D q (w k) H) (dist3D q (w j) H) with hlt | heq | hgt
  · rw [hcomp.2.1 hlt, abs_of_neg (sub_neg.mpr hlt)]
    ring
  · rw [heq, sub_self, mul_zero, zero_add, abs_zero]
  · rw [hcomp.1 hgt, abs_of_pos (sub_pos.mpr hgt)]
    ring

/-- The inverse decoding-rank permutation `(orderIndexPerm α hα).symm` satisfies `IsDistSorted`.
-/
theorem isDistSorted_orderIndexPerm_symm {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)} {H : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} {α : Fin K → Fin K → ℝ}
    (hα : IsBinaryOrder w H q α) :
    IsDistSorted w H q (orderIndexPerm α hα).symm := by
  rw [isDistSorted_def]
  intro m n hmn
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact le_rfl
  · let π' := (orderIndexPerm α hα).symm
    have hne : π' m ≠ π' n := π'.injective.ne hlt.ne
    have h1 : α (π' m) (π' n) = 1 :=
      (lemma02_alpha_eq_one_iff_orderIndex_lt hα (π' m) (π' n)).mpr (by simpa [π'] using hlt)
    have hgap := dist3D_gap_eq_of_isBinaryOrder hα hne
    rw [h1] at hgap
    have habs := le_abs_self (dist3D q (w (π' m)) H - dist3D q (w (π' n)) H)
    change dist3D q (w (π' m)) H ≤ dist3D q (w (π' n)) H
    linarith

/-- Under `IsBinaryOrder`, the permutation-based SINR at rank `m` under
`(orderIndexPerm α hα).symm` equals the binary-matrix SINR at device `(orderIndexPerm α hα).symm m`.
-/
theorem sinr_orderIndexPerm_symm_eq_sinrBinary {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)}
    {H ρ₀ sigmaSq : ℝ} {q : EuclideanSpace ℝ (Fin 2)} {p : Fin K → ℝ}
    {α : Fin K → Fin K → ℝ} (hα : IsBinaryOrder w H q α) (m : Fin K) :
    sinr w H ρ₀ sigmaSq q p (orderIndexPerm α hα).symm m =
      sinrBinary w H ρ₀ sigmaSq q p α ((orderIndexPerm α hα).symm m) := by
  let π' := (orderIndexPerm α hα).symm
  rw [sinr_apply, sinrBinary_apply, interferencePower_apply,
    interferenceBinary_eq_orderIndex_sum hα (π' m)]
  congr 2
  refine Fintype.sum_equiv π' _ _ fun n ↦ ?_
  simp [π']

/-- Every feasible tuple `(ζ, q, p, α)` for `IsFeasibleP3` yields a feasible tuple
`(ζ, q, p, (orderIndexPerm α _).symm)` for `IsFeasibleP2` with the same objective value `ζ`. -/
theorem prop2_P3_to_P2 {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)}
    {H ρ₀ sigmaSq : ℝ} {E P_tilde : Fin K → ℝ} {P_c r_star ζ : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} {p : Fin K → ℝ} {α : Fin K → Fin K → ℝ}
    (hfeas : IsFeasibleP3 w H ρ₀ sigmaSq E P_tilde P_c r_star ζ q p α) :
    IsFeasibleP2 w H ρ₀ sigmaSq E P_tilde P_c r_star ζ q p
      (orderIndexPerm α ((isFeasibleP3_def w H ρ₀ sigmaSq E P_tilde P_c r_star ζ q p α).mp
        hfeas).2.2.2).symm := by
  have hP3 := (isFeasibleP3_def w H ρ₀ sigmaSq E P_tilde P_c r_star ζ q p α).mp hfeas
  rcases hP3 with ⟨h1, h2, h3, h4⟩
  rw [isFeasibleP2_def]
  refine ⟨fun m ↦ h1 _, fun m ↦ h2 _, fun m ↦ ?_, isDistSorted_orderIndexPerm_symm h4⟩
  rw [sinr_orderIndexPerm_symm_eq_sinrBinary h4 m]
  exact h3 _

end Proposition2

/-! ### 5. From Decoding Permutation to Binary Matrix (Proposition 3) -/

section Proposition3

/-- Binary decoding-order matrix induced by a decoding permutation `π`, setting entry `(k, j)` to
`1` if `π.symm k < π.symm j` and `0` otherwise. -/
def alphaOfPerm {K : ℕ} (π : Equiv.Perm (Fin K)) (k j : Fin K) : ℝ :=
  if π.symm k < π.symm j then 1 else 0

/-- Defining formula for `alphaOfPerm`. -/
theorem alphaOfPerm_def {K : ℕ} (π : Equiv.Perm (Fin K)) :
    alphaOfPerm π = fun k j ↦ if π.symm k < π.symm j then 1 else 0 := by rfl

/-- Evaluation formula for `alphaOfPerm`. -/
@[simp, grind =]
theorem alphaOfPerm_apply {K : ℕ} (π : Equiv.Perm (Fin K)) (k j : Fin K) :
    alphaOfPerm π k j = if π.symm k < π.symm j then 1 else 0 := by rfl

/-- Evaluation of `alphaOfPerm π` on permuted indices `π m` and `π n`. -/
theorem alphaOfPerm_perm {K : ℕ} (π : Equiv.Perm (Fin K)) (m n : Fin K) :
    alphaOfPerm π (π m) (π n) = if m < n then 1 else 0 := by
  simp

/-- The binary matrix `alphaOfPerm π` satisfies `IsBinaryOrder` whenever `IsDistSorted w H q π`.
-/
theorem isBinaryOrder_alphaOfPerm {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)} {H : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} {π : Equiv.Perm (Fin K)} (hsort : IsDistSorted w H q π) :
    IsBinaryOrder w H q (alphaOfPerm π) := by
  rw [isDistSorted_def] at hsort
  rw [isBinaryOrder_def]
  refine ⟨fun k j hkj ↦ ⟨fun hgt ↦ ?_, fun hlt ↦ ?_, fun _ ↦ ?_⟩, fun k ↦ ?_,
    fun k j hkj ↦ ?_, fun k j i ↦ ?_⟩
  · rw [alphaOfPerm_apply]
    split_ifs with hmn
    · have hle := hsort (π.symm k) (π.symm j) hmn.le
      simp only [Equiv.apply_symm_apply] at hle
      linarith
    · rfl
  · rw [alphaOfPerm_apply]
    split_ifs with hmn
    · rfl
    · have hle := hsort (π.symm j) (π.symm k) (not_lt.mp hmn)
      simp only [Equiv.apply_symm_apply] at hle
      linarith
  · rw [alphaOfPerm_apply]
    split_ifs <;> simp
  · simp
  · have hne : π.symm k ≠ π.symm j := π.symm.injective.ne hkj
    rw [alphaOfPerm_apply, alphaOfPerm_apply]
    rcases lt_trichotomy (π.symm k) (π.symm j) with hlt | heq | hgt
    · simp [hlt, lt_asymm hlt]
    · exact (hne heq).elim
    · simp [hgt, lt_asymm hgt]
  · simp only [alphaOfPerm_apply]
    split_ifs <;> norm_num
    rename_i h1 h2 h3
    exact absurd (lt_trans h1 h2) h3

/-- The binary SINR under `alphaOfPerm π` at device `k` equals the permutation SINR under `π` at
rank `π.symm k`. -/
theorem sinrBinary_alphaOfPerm_eq_sinr {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)}
    {H ρ₀ sigmaSq : ℝ} {q : EuclideanSpace ℝ (Fin 2)} {p : Fin K → ℝ}
    (π : Equiv.Perm (Fin K)) (k : Fin K) :
    sinrBinary w H ρ₀ sigmaSq q p (alphaOfPerm π) k =
      sinr w H ρ₀ sigmaSq q p π (π.symm k) := by
  rw [sinrBinary_apply, sinr_apply, Equiv.apply_symm_apply, interferencePower_apply]
  congr 2
  refine Fintype.sum_equiv π.symm _ _ fun j ↦ ?_
  by_cases hjk : j = k
  · subst hjk; simp
  · simp only [hjk, ne_eq, not_false_eq_true, ↓reduceIte, alphaOfPerm_apply,
      Equiv.apply_symm_apply]
    split_ifs <;> simp

/-- Every feasible tuple `(ζ, q, p, π)` for `IsFeasibleP2` yields a feasible tuple
`(ζ, q, p, alphaOfPerm π)` for `IsFeasibleP3` with the same objective value `ζ`. -/
theorem prop3_P2_to_P3 {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)}
    {H ρ₀ sigmaSq : ℝ} {E P_tilde : Fin K → ℝ} {P_c r_star ζ : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} {p : Fin K → ℝ} {π : Equiv.Perm (Fin K)}
    (hfeas : IsFeasibleP2 w H ρ₀ sigmaSq E P_tilde P_c r_star ζ q p π) :
    IsFeasibleP3 w H ρ₀ sigmaSq E P_tilde P_c r_star ζ q p (alphaOfPerm π) := by
  rw [isFeasibleP2_def] at hfeas
  rcases hfeas with ⟨h1, h2, h3, h4⟩
  rw [isFeasibleP3_def]
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, isBinaryOrder_alphaOfPerm h4⟩
  · simpa using h1 (π.symm k)
  · simpa using h2 (π.symm k)
  · rw [sinrBinary_alphaOfPerm_eq_sinr π k]
    exact h3 (π.symm k)

end Proposition3

/-! ### 6. Equivalence of Feasible Sets and Optimal Values (Proposition 4) -/

section Proposition4

/-- The feasible objective value sets of `IsFeasibleP2` and `IsFeasibleP3` coincide. -/
theorem prop4_feasibleObjectiveSet_eq {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (H ρ₀ sigmaSq : ℝ) (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ) :
    {ζ : ℝ | ∃ q p π, IsFeasibleP2 w H ρ₀ sigmaSq E P_tilde P_c r_star ζ q p π} =
      {ζ : ℝ | ∃ q p α, IsFeasibleP3 w H ρ₀ sigmaSq E P_tilde P_c r_star ζ q p α} := by
  ext ζ
  constructor
  · rintro ⟨q, p, π, h⟩
    exact ⟨q, p, alphaOfPerm π, prop3_P2_to_P3 h⟩
  · rintro ⟨q, p, α, h⟩
    exact ⟨q, p, _, prop2_P3_to_P2 h⟩

/-- The infima of the feasible objective values of `IsFeasibleP2` and `IsFeasibleP3` coincide. -/
theorem prop4_sInf_eq {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (H ρ₀ sigmaSq : ℝ) (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ) :
    sInf {ζ : ℝ | ∃ q p π, IsFeasibleP2 w H ρ₀ sigmaSq E P_tilde P_c r_star ζ q p π} =
      sInf {ζ : ℝ | ∃ q p α, IsFeasibleP3 w H ρ₀ sigmaSq E P_tilde P_c r_star ζ q p α} :=
  congrArg sInf (prop4_feasibleObjectiveSet_eq w H ρ₀ sigmaSq E P_tilde P_c r_star)

/-- `IsFeasibleP2` and `IsFeasibleP3` attain the exact same minimum objective value `ζ₀`. -/
theorem prop4_isLeast_iff {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (H ρ₀ sigmaSq : ℝ) (E P_tilde : Fin K → ℝ) (P_c r_star ζ₀ : ℝ) :
    IsLeast {ζ : ℝ | ∃ q p π, IsFeasibleP2 w H ρ₀ sigmaSq E P_tilde P_c r_star ζ q p π} ζ₀ ↔
      IsLeast {ζ : ℝ | ∃ q p α, IsFeasibleP3 w H ρ₀ sigmaSq E P_tilde P_c r_star ζ q p α} ζ₀ := by
  rw [prop4_feasibleObjectiveSet_eq]

/-- Non-vacuous intended-domain witness for `IsFeasibleP3` and its transitive tournament
`alphaDigraph α` on two distinct devices. -/
theorem exists_intended_feasible_P3_fin2 :
    ∃ (w : Fin 2 → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ) (E P_tilde : Fin 2 → ℝ)
      (P_c r_star ζ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (p : Fin 2 → ℝ)
      (α : Fin 2 → Fin 2 → ℝ),
      w 0 ≠ w 1 ∧ 0 < H ∧ 0 < ρ₀ ∧ 0 < sigmaSq ∧ (∀ k, 0 < E k) ∧ 0 < P_c ∧ 0 < r_star ∧
      IsFeasibleP3 w H ρ₀ sigmaSq E P_tilde P_c r_star ζ q p α ∧
      (alphaDigraph α).IsTournament ∧ IsTrans (Fin 2) (alphaDigraph α).Adj := by
  obtain ⟨w, H, ρ₀, sigmaSq, E, P_tilde, P_c, r_star, η, _, q, p, π,
    hw, hH, hρ, hσ, hE, hPc, hr, _, _, hP2, _⟩ := exists_intended_feasible_fin2
  have hP3 := prop3_P2_to_P3 hP2
  have hbin := ((isFeasibleP3_def w H ρ₀ sigmaSq E P_tilde P_c r_star η⁻¹ q p
    (alphaOfPerm π)).mp hP3).2.2.2
  exact ⟨w, H, ρ₀, sigmaSq, E, P_tilde, P_c, r_star, η⁻¹, q, p, alphaOfPerm π,
    hw, hH, hρ, hσ, hE, hPc, hr, hP3, isTournament_and_isTrans_alphaDigraph hbin⟩

end Proposition4

end Papers.arxiv_2110_01133
