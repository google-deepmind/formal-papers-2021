module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lauziere, Ryan Christensen, Hari
   Shroff, Radu Balan, "An Exact Hypergraph Matching Algorithm for Nuclear Identification in
   Embryonic Caenorhabditis elegans", arXiv:2104.10003 (v3), https://arxiv.org/abs/2104.10003,
   DOI: https://doi.org/10.1371/journal.pone.0277343. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_10003.Defs
public import Papers.arxiv_2104_10003.Decomposition
public import Papers.arxiv_2104_10003.PostureModeling
public import Mathlib.Order.WithBot

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Exact Hypergraph Matching Algorithms and Global Convergence (`arXiv:2104.10003v3`)

Formalizes Algorithms 1–4 (`ehgm`, `visit`, `enqueue`, `backtrackStep`), the top-`x` ranked
tracker `ehgmTop` (line 172), global optimality convergence (Theorem 2), end-to-end Mahalanobis
posture-matching optimality bridges, and genuine-carrier counterexamples for
`plos_latex_template.tex` discrepancies under standard Lean axioms (see
`Papers/arxiv_2104_10003/README.md`).

* **Main declarations**: `prefixFun`, `prefixToEmbedding`, `prefixToEmbeddingOption`, `enqueue`,
  `enqueue_length_le`, `backtrackStep`, `visit`, `ehgm`, `ehgm_sound`,
  `ehgm_converges_to_global_optimum`, `ehgm_optimal_on_assignmentMatrixSet`, `ehgmTop`,
  `ehgmTop_sound`, `ehgmTop_one_eq_ehgm`, `ehgmTop_contains_global_optimum`,
  `ehgm_mahalanobis_converges_to_global_optimum`, `ehgm_mahalanobis_sampleScatter_optimal`,
  `ehgm_wormPosture_pairs_optimal`, `ehgm_wormPosture20_optimal`, `ehgm_wormPosture22_optimal`,
  `ehgm_wormPosture20_mahalanobis_nonvacuity`, `ehgm_negative_dissimilarity_counterexample`,
  `ehgm_negative_dissimilarity_top_counterexample`, `ehgm_eq_none_of_le_minObj`,
  `ehgm_tight_upper_bound_counterexample`, `literalVisit`, `literalEhgm`,
  `literal_visit_preincrement_skips_leaf_counterexample`.
* **Source correspondence**: `plos_latex_template.tex` (`arXiv:2104.10003v3`): line 172
  (`ehgmTop`), Algorithm 1 (*EHGM*, L561–591), Algorithm 2 (*Visit*, L594–637), Algorithm 3
  (*Enqueue*, L642–659), Algorithm 4 (*Backtrack*, L662–673), Theorem 2 (Supporting Information
  *Convergence & Exactness of EHGM*, L896–956), and Supporting Information *Model Fitting* /
  *Posture Modeling* (L958–1000).
-/

public section

namespace Papers.arxiv_2104_10003

/-! ### 1. Partial Prefix Representation and Embedding Extraction -/
section PrefixRepresentation
/-- Monotonicity of `assignedPrefixLen n₁ k m` in the branch index `m`. -/
theorem assignedPrefixLen_mono (n₁ k : ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    assignedPrefixLen n₁ k m₁ ≤ assignedPrefixLen n₁ k m₂ := by
  simp only [assignedPrefixLen_apply]; exact min_le_min_right n₁ (Nat.mul_le_mul_right k hm)
/-- Advancing `assignedPrefixLen` by one branch adds `branchBlockSize n₁ k (m + 1)`. -/
theorem assignedPrefixLen_add_branchBlockSize (n₁ k m : ℕ) :
    assignedPrefixLen n₁ k m + branchBlockSize n₁ k (m + 1) = assignedPrefixLen n₁ k (m + 1) := by
  rw [branchBlockSize_def, Nat.add_sub_cancel]
  exact Nat.add_sub_of_le (assignedPrefixLen_mono n₁ k (Nat.le_succ m))
/-- Total extension `Fin n₁ → Fin n₂` agreeing with `acc` on indices `< acc.length`. -/
def prefixFun {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (acc : List (Fin n₂)) (i : Fin n₁) : Fin n₂ :=
  if h : (i : ℕ) < acc.length then acc[i.val]
  else ⟨0, lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le i.isLt hn)⟩
theorem prefixFun_def {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (acc : List (Fin n₂)) :
    prefixFun hn acc = fun i : Fin n₁ ↦ if h : (i : ℕ) < acc.length then acc[i.val]
      else ⟨0, lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le i.isLt hn)⟩ := by rfl
@[simp, grind =] theorem prefixFun_apply {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (acc : List (Fin n₂))
    (i : Fin n₁) : prefixFun hn acc i = if h : (i : ℕ) < acc.length then acc[i.val]
      else ⟨0, lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le i.isLt hn)⟩ := by rfl
/-- Evaluation of `prefixFun` on an index within `acc.length`. -/
theorem prefixFun_eq_getElem {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) {acc : List (Fin n₂)} {i : Fin n₁}
    (hi : (i : ℕ) < acc.length) : prefixFun hn acc i = acc[i.val] := by simp [hi]
/-- Appending a suffix preserves `prefixFun` on the existing prefix. -/
theorem prefixFun_append_lt {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (acc κ : List (Fin n₂)) {i : Fin n₁}
    (hi : (i : ℕ) < acc.length) : prefixFun hn (acc ++ κ) i = prefixFun hn acc i := by
  have hi' : (i : ℕ) < (acc ++ κ).length := lt_of_lt_of_le hi (by simp)
  rw [prefixFun_eq_getElem hn hi, prefixFun_eq_getElem hn hi', List.getElem_append_left hi]
/-- Injective vertex embedding `Fin n₁ ↪ Fin n₂` extracted from a duplicate-free full list. -/
def prefixToEmbedding {n₁ n₂ : ℕ} (acc : List (Fin n₂))
    (hlen : acc.length = n₁) (hnodup : acc.Nodup) : Fin n₁ ↪ Fin n₂ where
  toFun i := acc[i.val]'(hlen ▸ i.isLt)
  inj' _ _ h := by ext; exact hnodup.getElem_inj_iff.mp h
@[simp, grind =] theorem prefixToEmbedding_apply {n₁ n₂ : ℕ} (acc : List (Fin n₂))
    (hlen : acc.length = n₁) (hnodup : acc.Nodup) (i : Fin n₁) :
    prefixToEmbedding acc hlen hnodup i = acc[i.val]'(hlen ▸ i.isLt) := by rfl
/-- On a full duplicate-free list `acc` of length `n₁`, `prefixFun` equals `prefixToEmbedding`. -/
theorem prefixFun_eq_prefixToEmbedding {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (acc : List (Fin n₂))
    (hlen : acc.length = n₁) (hnodup : acc.Nodup) :
    prefixFun hn acc = prefixToEmbedding acc hlen hnodup := by
  ext i; rw [prefixFun_eq_getElem hn (hlen ▸ i.isLt), prefixToEmbedding_apply]
/-- Checked extraction returning `some (prefixToEmbedding ...)` on valid full lists. -/
def prefixToEmbeddingOption {n₁ n₂ : ℕ} (acc : List (Fin n₂)) : Option (Fin n₁ ↪ Fin n₂) :=
  if h : acc.length = n₁ ∧ acc.Nodup then some (prefixToEmbedding acc h.1 h.2) else none
theorem prefixToEmbeddingOption_def {n₁ n₂ : ℕ} (acc : List (Fin n₂)) :
    prefixToEmbeddingOption acc = (if h : acc.length = n₁ ∧ acc.Nodup then
      some (prefixToEmbedding acc h.1 h.2) else none : Option (Fin n₁ ↪ Fin n₂)) := by rfl
@[simp] theorem prefixToEmbeddingOption_of_valid {n₁ n₂ : ℕ} (acc : List (Fin n₂))
    (hlen : acc.length = n₁) (hnodup : acc.Nodup) :
    (prefixToEmbeddingOption acc : Option (Fin n₁ ↪ Fin n₂)) =
      some (prefixToEmbedding acc hlen hnodup) := by simp [prefixToEmbeddingOption, hlen, hnodup]
private lemma foldl_ind {α S : Type*} {P : S → Prop} {q : List α} {f : S → α → S} {s : S}
    (hs : P s) (hf : ∀ s a, P s → a ∈ q → P (f s a)) : P (q.foldl f s) := by
  induction q generalizing s with | nil => exact hs | cons a t ih =>
    exact ih (hf s a hs List.mem_cons_self) fun s' b hs' hb ↦
      hf s' b hs' (List.mem_cons_of_mem a hb)
private lemma foldl_map_comm {α S T : Type*} {P : S → Prop} {g : S → T} {q : List α}
    {f : S → α → S} {f' : T → α → T} {s : S} (hs : P s)
    (hf : ∀ s a, P s → a ∈ q → P (f s a) ∧ g (f s a) = f' (g s) a) :
    g (q.foldl f s) = q.foldl f' (g s) := by
  induction q generalizing s with | nil => rfl | cons a t ih =>
    have h0 := hf s a hs List.mem_cons_self; rw [List.foldl_cons, List.foldl_cons, ← h0.2]
    exact ih h0.1 fun s' b hs' hb ↦ hf s' b hs' (List.mem_cons_of_mem a hb)
private lemma extend_prefix_invariants {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k : ℕ)
    (hn : n₁ ≤ n₂) {m : ℕ} {acc κ : List (Fin n₂)} {Ctilde : ℝ}
    (hlen : acc.length = assignedPrefixLen n₁ k m) (hnodup : acc.Nodup)
    (hC : Ctilde = branchPartialCost Z k m (prefixFun hn acc))
    (hκl : κ.length = branchBlockSize n₁ k (m + 1)) (hκn : κ.Nodup) (hκd : ∀ y ∈ κ, y ∉ acc) :
    (acc ++ κ).length = assignedPrefixLen n₁ k (m + 1) ∧ (acc ++ κ).Nodup ∧
      Ctilde + selectionRule Z k (m + 1) (prefixFun hn (acc ++ κ)) +
          aggregationRule Z k (m + 1) (prefixFun hn (acc ++ κ)) =
        branchPartialCost Z k (m + 1) (prefixFun hn (acc ++ κ)) := by
  refine ⟨by rw [List.length_append, hlen, hκl, assignedPrefixLen_add_branchBlockSize],
    List.nodup_append.mpr ⟨hnodup, hκn, fun y hy1 z hy2 heq ↦ hκd z hy2 (heq ▸ hy1)⟩, ?_⟩
  rw [branchPartialCost_succ,
    branchPartialCost_congr Z k m fun v hv ↦ prefixFun_append_lt hn acc κ (hlen ▸ hv), ← hC]
private def embeddingBlock {n₁ n₂ : ℕ} (σ : Fin n₁ ↪ Fin n₂) (k m : ℕ) : List (Fin n₂) :=
  (List.finRange (branchBlockSize n₁ k (m + 1))).map fun j ↦
    σ ⟨assignedPrefixLen n₁ k m + j.val, by
      have := assignedPrefixLen_add_branchBlockSize n₁ k m
      have : assignedPrefixLen n₁ k (m + 1) ≤ n₁ := by simp
      omega⟩
private lemma embeddingBlock_step_valid {n₁ n₂ k : ℕ} (hk : 0 < k) (hn : n₁ ≤ n₂)
    {Z : DissimilarityFamily n₁ n₂} (hZ : IsNonnegDissimilarity Z) (σ : Fin n₁ ↪ Fin n₂)
    {m : ℕ} (hm : m < branchCount n₁ k) {acc : List (Fin n₂)}
    (hlen : acc.length = assignedPrefixLen n₁ k m)
    (hpref : ∀ i : Fin n₁, (i : ℕ) < assignedPrefixLen n₁ k m → prefixFun hn acc i = σ i)
    {Ctilde : ℝ} (hC : Ctilde = branchPartialCost Z k m (prefixFun hn acc)) :
    (embeddingBlock σ k m).length = branchBlockSize n₁ k (m + 1) ∧
      (embeddingBlock σ k m).Nodup ∧ (∀ y ∈ embeddingBlock σ k m, y ∉ acc) ∧
      (∀ i : Fin n₁, (i : ℕ) < assignedPrefixLen n₁ k (m + 1) →
        prefixFun hn (acc ++ embeddingBlock σ k m) i = σ i) ∧
      Ctilde + selectionRule Z k (m + 1) (prefixFun hn (acc ++ embeddingBlock σ k m)) ≤
        hypergraphObjective Z (embeddingToMatrix σ) := by
  have hlκ : (embeddingBlock σ k m).length = branchBlockSize n₁ k (m + 1) := by
    simp [embeddingBlock]
  have hnκ : (embeddingBlock σ k m).Nodup :=
    (List.nodup_map_iff_inj_on (List.nodup_finRange _)).mpr fun a _ b _ h ↦
      Fin.ext (by have := congrArg Fin.val (σ.injective h); dsimp at this; omega)
  have hdisj : ∀ y ∈ embeddingBlock σ k m, y ∉ acc := fun y hy ha ↦ by
    simp only [embeddingBlock, List.mem_map, List.mem_finRange, true_and] at hy
    rcases hy with ⟨j, rfl⟩; rcases List.mem_iff_getElem.mp ha with ⟨r, hr, hreq⟩
    have hr' : r < assignedPrefixLen n₁ k m := hlen ▸ hr
    have hσeq : σ ⟨r, lt_of_lt_of_le hr' (by simp)⟩ = acc[r] := by
      rw [← hpref _ hr', prefixFun_eq_getElem hn hr]
    have := congrArg Fin.val (σ.injective (hreq ▸ hσeq)); dsimp at this; omega
  have hpref' : ∀ i : Fin n₁, (i : ℕ) < assignedPrefixLen n₁ k (m + 1) →
      prefixFun hn (acc ++ embeddingBlock σ k m) i = σ i := fun i hi ↦ by
    rw [prefixFun_eq_getElem hn (by
      rw [List.length_append, hlen, hlκ, assignedPrefixLen_add_branchBlockSize]; exact hi)]
    by_cases hia : (i : ℕ) < acc.length
    · rw [List.getElem_append_left hia, ← prefixFun_eq_getElem hn hia]
      exact hpref i (hlen ▸ hia)
    · rw [List.getElem_append_right (Nat.le_of_not_lt hia)]
      have := assignedPrefixLen_add_branchBlockSize n₁ k m
      simp only [embeddingBlock, List.getElem_map, List.getElem_finRange]
      congr 1; ext; dsimp; omega
  refine ⟨hlκ, hnκ, hdisj, hpref', ?_⟩
  rw [hC, branchPartialCost_congr Z k m hpref, selectionRule_congr Z k (m + 1) hpref']
  exact branchPartialCost_add_selection_le_hypergraphObjective hk hZ hm σ
end PrefixRepresentation

/-! ### 2. Algorithms 1–4 (`enqueue`, `backtrackStep`, `visit`, `ehgm`) -/
section Algorithms
/-- Algorithm 3 (*Enqueue*, L642–659): filters `branchPermutations` for block `m + 1`
by disjointness from `acc` and strict lower-bound pruning `< CStar`. -/
noncomputable def enqueue {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k : ℕ)
    (hn : n₁ ≤ n₂) (m : ℕ) (acc : List (Fin n₂)) (Ctilde : ℝ) (CStar : WithTop ℝ) :
    List (List (Fin n₂)) :=
  (branchPermutations n₂ (branchBlockSize n₁ k (m + 1))).filter fun κ ↦
    decide (∀ y ∈ κ, y ∉ acc) && @decide ((Ctilde + selectionRule Z k (m + 1)
      (prefixFun hn (acc ++ κ)) : WithTop ℝ) < CStar) (Classical.propDecidable _)
theorem enqueue_def {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k : ℕ) (hn : n₁ ≤ n₂) (m : ℕ)
    (acc : List (Fin n₂)) (Ctilde : ℝ) (CStar : WithTop ℝ) : enqueue Z k hn m acc Ctilde CStar =
      (branchPermutations n₂ (branchBlockSize n₁ k (m + 1))).filter fun κ ↦
        decide (∀ y ∈ κ, y ∉ acc) && @decide ((Ctilde + selectionRule Z k (m + 1)
          (prefixFun hn (acc ++ κ)) : WithTop ℝ) < CStar) (Classical.propDecidable _) := by rfl
@[simp, grind =] theorem mem_enqueue_iff {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k : ℕ)
    (hn : n₁ ≤ n₂) (m : ℕ) (acc : List (Fin n₂)) (Ctilde : ℝ) (CStar : WithTop ℝ)
    (κ : List (Fin n₂)) : κ ∈ enqueue Z k hn m acc Ctilde CStar ↔
      κ.length = branchBlockSize n₁ k (m + 1) ∧ κ.Nodup ∧ (∀ y ∈ κ, y ∉ acc) ∧
        (Ctilde + selectionRule Z k (m + 1) (prefixFun hn (acc ++ κ)) : WithTop ℝ) < CStar := by
  rw [enqueue_def, List.mem_filter]
  simp only [mem_branchPermutations_iff, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
/-- Every queue returned by `enqueue` is duplicate-free. -/
theorem nodup_enqueue {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k : ℕ) (hn : n₁ ≤ n₂)
    (m : ℕ) (acc : List (Fin n₂)) (Ctilde : ℝ) (CStar : WithTop ℝ) :
    (enqueue Z k hn m acc Ctilde CStar).Nodup := by
  rw [enqueue_def]; exact (nodup_branchPermutations n₂ (branchBlockSize n₁ k (m + 1))).filter _
/-- Upper bound on `(enqueue ...).length` in terms of `descFactorial`. -/
theorem enqueue_length_le {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k : ℕ) (hn : n₁ ≤ n₂)
    (m : ℕ) (acc : List (Fin n₂)) (Ctilde : ℝ) (CStar : WithTop ℝ) :
    (enqueue Z k hn m acc Ctilde CStar).length ≤
      n₂.descFactorial (branchBlockSize n₁ k (m + 1)) := by
  rw [enqueue_def, ← length_branchPermutations n₂ (branchBlockSize n₁ k (m + 1))]
  exact List.length_filter_le _ _
/-- Divisible queue length bound `(enqueue ...).length ≤ n₂.descFactorial k` when `k ∣ n₁`
and `m + 1 ≤ n₁ / k`. -/
theorem enqueue_length_le_of_dvd {n₁ n₂ k : ℕ} (hk : 0 < k) (hdvd : k ∣ n₁)
    (Z : DissimilarityFamily n₁ n₂) (hn : n₁ ≤ n₂) {m : ℕ} (hm : m + 1 ≤ n₁ / k)
    (acc : List (Fin n₂)) (Ctilde : ℝ) (CStar : WithTop ℝ) :
    (enqueue Z k hn m acc Ctilde CStar).length ≤ n₂.descFactorial k := by
  simpa [branchBlockSize_eq_of_dvd hk hdvd (Nat.succ_pos m) hm] using
    enqueue_length_le Z k hn m acc Ctilde CStar

/-- Algorithm 4 (*Backtrack*, L662–673): drops the explored head from `q`, pops
the last block from `acc'`, and recomputes `Ctilde` from prefix `H` and `I` sums. -/
def backtrackStep {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k : ℕ) (hn : n₁ ≤ n₂) (m : ℕ)
    (q : List (List (Fin n₂))) (acc' : List (Fin n₂)) :
    List (List (Fin n₂)) × List (Fin n₂) × ℝ :=
  let accPrev := acc'.take (assignedPrefixLen n₁ k m)
  (q.tail, accPrev, branchPartialCost Z k m (prefixFun hn accPrev))
theorem backtrackStep_def {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k : ℕ) (hn : n₁ ≤ n₂)
    (m : ℕ) : backtrackStep Z k hn m = fun q acc' ↦
      let accPrev := acc'.take (assignedPrefixLen n₁ k m)
      (q.tail, accPrev, branchPartialCost Z k m (prefixFun hn accPrev)) := by rfl
@[simp, grind =] theorem backtrackStep_apply {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k : ℕ)
    (hn : n₁ ≤ n₂) (m : ℕ) (q : List (List (Fin n₂))) (acc' : List (Fin n₂)) :
    backtrackStep Z k hn m q acc' = let accPrev := acc'.take (assignedPrefixLen n₁ k m)
      (q.tail, accPrev, branchPartialCost Z k m (prefixFun hn accPrev)) := by rfl
/-- Backtracking after exploring `κ` restores `(qTail, acc, Ctilde)` exactly. -/
theorem backtrackStep_eq_parent {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k : ℕ)
    (hn : n₁ ≤ n₂) {m : ℕ} {acc κ : List (Fin n₂)} (qTail : List (List (Fin n₂)))
    (hlen : acc.length = assignedPrefixLen n₁ k m) (Ctilde : ℝ)
    (hC : Ctilde = branchPartialCost Z k m (prefixFun hn acc)) :
    backtrackStep Z k hn m (κ :: qTail) (acc ++ κ) = (qTail, acc, Ctilde) := by
  rw [backtrackStep_apply]; dsimp only; rw [← hlen, List.take_left, ← hC]; rfl

/-- Algorithm 2 (*Visit*, L594–637): depth-first branch-and-bound recursion over
remaining branch depth `rem = branchCount n₁ k - m`. -/
noncomputable def visit {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k : ℕ) (hn : n₁ ≤ n₂)
    (m : ℕ) (acc : List (Fin n₂)) (Ctilde : ℝ) (best : Option (Fin n₁ ↪ Fin n₂) × WithTop ℝ) :
    ℕ → Option (Fin n₁ ↪ Fin n₂) × WithTop ℝ
  | 0 => if h : acc.length = n₁ ∧ acc.Nodup then
      @ite _ ((Ctilde : WithTop ℝ) ≤ best.2) (Classical.propDecidable _)
        (some (prefixToEmbedding acc h.1 h.2), (Ctilde : WithTop ℝ)) best else best
  | rem + 1 => (enqueue Z k hn m acc Ctilde best.2).foldl (fun curBest κ ↦
      let acc' := acc ++ κ; let φ' := prefixFun hn acc'
      visit Z k hn (m + 1) acc'
        (Ctilde + selectionRule Z k (m + 1) φ' + aggregationRule Z k (m + 1) φ') curBest rem) best
@[simp] theorem visit_zero {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k : ℕ) (hn : n₁ ≤ n₂)
    (m : ℕ) (acc : List (Fin n₂)) (Ctilde : ℝ) (best : Option (Fin n₁ ↪ Fin n₂) × WithTop ℝ) :
    visit Z k hn m acc Ctilde best 0 = if h : acc.length = n₁ ∧ acc.Nodup then
        @ite _ ((Ctilde : WithTop ℝ) ≤ best.2) (Classical.propDecidable _)
          (some (prefixToEmbedding acc h.1 h.2), (Ctilde : WithTop ℝ)) best else best := by rfl
theorem visit_succ {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k : ℕ) (hn : n₁ ≤ n₂)
    (m : ℕ) (acc : List (Fin n₂)) (Ctilde : ℝ) (best : Option (Fin n₁ ↪ Fin n₂) × WithTop ℝ)
    (rem : ℕ) : visit Z k hn m acc Ctilde best (rem + 1) =
      (enqueue Z k hn m acc Ctilde best.2).foldl (fun curBest κ ↦
        let acc' := acc ++ κ; let φ' := prefixFun hn acc'
        visit Z k hn (m + 1) acc' (Ctilde + selectionRule Z k (m + 1) φ' +
          aggregationRule Z k (m + 1) φ') curBest rem) best := by rfl
/-- Correspondence between one `foldl` step in `visit` and `backtrackStep` restoration. -/
theorem visit_cons_eq_backtrackStep {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k : ℕ)
    (hn : n₁ ≤ n₂) (m : ℕ) (acc κ : List (Fin n₂)) (qTail : List (List (Fin n₂)))
    (hlen : acc.length = assignedPrefixLen n₁ k m) (Ctilde : ℝ)
    (hC : Ctilde = branchPartialCost Z k m (prefixFun hn acc))
    (best : Option (Fin n₁ ↪ Fin n₂) × WithTop ℝ) (rem : ℕ) :
    let step : (Option (Fin n₁ ↪ Fin n₂) × WithTop ℝ) → List (Fin n₂) →
        Option (Fin n₁ ↪ Fin n₂) × WithTop ℝ := fun curBest b ↦
      let acc' := acc ++ b; let φ' := prefixFun hn acc'
      visit Z k hn (m + 1) acc'
        (Ctilde + selectionRule Z k (m + 1) φ' + aggregationRule Z k (m + 1) φ') curBest rem
    let bt := backtrackStep Z k hn m (κ :: qTail) (acc ++ κ)
    (κ :: qTail).foldl step best = bt.1.foldl (fun curBest b ↦
      let acc' := bt.2.1 ++ b; let φ' := prefixFun hn acc'
      visit Z k hn (m + 1) acc' (bt.2.2 + selectionRule Z k (m + 1) φ' +
        aggregationRule Z k (m + 1) φ') curBest rem) (step best κ) := by
  dsimp only; rw [backtrackStep_eq_parent Z k hn qTail hlen Ctilde hC, List.foldl_cons]

/-- Algorithm 1 (*EHGM*, L561–591): exact hypergraph matching starting from empty
partial assignment `[]`, cost `0`, and initial upper bound `C₀`. -/
noncomputable def ehgm {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k : ℕ) (C₀ : WithTop ℝ) :
    Option (Fin n₁ ↪ Fin n₂) × WithTop ℝ := if _hk : 0 < k then
  if hn : n₁ ≤ n₂ then visit Z k hn 0 [] 0 (none, C₀) (branchCount n₁ k) else (none, C₀)
  else (none, C₀)
theorem ehgm_def {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k : ℕ) (C₀ : WithTop ℝ) :
    ehgm Z k C₀ = if _hk : 0 < k then if hn : n₁ ≤ n₂ then visit Z k hn 0 [] 0 (none, C₀)
      (branchCount n₁ k) else (none, C₀) else (none, C₀) := by rfl
/-- Evaluation of `ehgm` in terms of `visit` whenever `0 < k` and `n₁ ≤ n₂`. -/
theorem ehgm_eq_visit {n₁ n₂ k : ℕ} (hk : 0 < k) (hn : n₁ ≤ n₂)
    (Z : DissimilarityFamily n₁ n₂) (C₀ : WithTop ℝ) :
    ehgm Z k C₀ = visit Z k hn 0 [] 0 (none, C₀) (branchCount n₁ k) := by
  simp only [ehgm_def, hk, hn, ↓reduceDIte]
/-- When `n₂ < n₁`, `ehgm` returns `(none, C₀)`. -/
theorem ehgm_eq_none_of_lt {n₁ n₂ : ℕ} (h : n₂ < n₁)
    (Z : DissimilarityFamily n₁ n₂) (k : ℕ) (C₀ : WithTop ℝ) : ehgm Z k C₀ = (none, C₀) := by
  rw [ehgm_def]; split_ifs with hk hn <;> [omega; rfl; rfl]
end Algorithms

/-! ### 3. Invariants, Monotonicity, and Global Convergence (Theorem 2) -/
section Convergence
/-- Extending an assigned prefix monotonically increases `branchPartialCost` under
`IsNonnegDissimilarity`. -/
theorem branchPartialCost_le_of_extend {n₁ n₂ : ℕ} {Z : DissimilarityFamily n₁ n₂}
    (hZ : IsNonnegDissimilarity Z) (k m : ℕ) (hn : n₁ ≤ n₂) (acc κ : List (Fin n₂))
    (hlen : acc.length = assignedPrefixLen n₁ k m) : branchPartialCost Z k m (prefixFun hn acc) ≤
      branchPartialCost Z k (m + 1) (prefixFun hn (acc ++ κ)) := by
  rw [← branchPartialCost_congr Z k m fun v hv ↦ prefixFun_append_lt hn acc κ (hlen ▸ hv)]
  exact branchPartialCost_mono hZ k (Nat.le_succ m) (prefixFun hn (acc ++ κ))
private def BestInv {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (C₀ : WithTop ℝ)
    (b : Option (Fin n₁ ↪ Fin n₂) × WithTop ℝ) : Prop :=
  b.2 ≤ C₀ ∧ (b.1 = none → b.2 = C₀) ∧
    ∀ σ, b.1 = some σ → b.2 = (hypergraphObjective Z (embeddingToMatrix σ) : WithTop ℝ)
private lemma visit_step_le_and_sound {n₁ n₂ k : ℕ} (hk : 0 < k) (hn : n₁ ≤ n₂)
    (Z : DissimilarityFamily n₁ n₂) (C₀ : WithTop ℝ) : ∀ (rem m : ℕ) (acc : List (Fin n₂))
      (Ctilde : ℝ) (best : Option (Fin n₁ ↪ Fin n₂) × WithTop ℝ), m + rem = branchCount n₁ k →
      acc.length = assignedPrefixLen n₁ k m → acc.Nodup →
      Ctilde = branchPartialCost Z k m (prefixFun hn acc) → BestInv Z C₀ best →
      BestInv Z C₀ (visit Z k hn m acc Ctilde best rem) ∧
        (visit Z k hn m acc Ctilde best rem).2 ≤ best.2 ∧
        (best.1.isSome → (visit Z k hn m acc Ctilde best rem).1.isSome) := by
  intro rem; induction rem with
  | zero =>
    intro m acc Ctilde best hm hl hn' hC hi; rw [visit_zero]
    have hm' : m = branchCount n₁ k := by omega
    have hl' : acc.length = n₁ := by rw [hl, hm', assignedPrefixLen_branchCount hk]
    simp only [hl', hn', and_self, ↓reduceDIte]; split_ifs with hle
    · refine ⟨⟨hle.trans hi.1, fun h ↦ by simp at h, fun σ hσ ↦ by
        cases hσ; rw [hC, hm', prefixFun_eq_prefixToEmbedding hn acc hl' hn',
          branchPartialCost_branchCount hk Z _]⟩, hle, fun _ ↦ rfl⟩
    · exact ⟨hi, le_rfl, id⟩
  | succ rem ih =>
    intro m acc Ctilde best hm hl hn' hC hi; rw [visit_succ]
    refine foldl_ind (P := fun b ↦ BestInv Z C₀ b ∧ b.2 ≤ best.2 ∧
      (best.1.isSome → b.1.isSome)) ⟨hi, le_rfl, id⟩ fun s κ hs hκ ↦ ?_
    rcases (mem_enqueue_iff _ _ _ _ _ _ _ _).mp hκ with ⟨hκl, hκn, hκd, _⟩
    have ex := extend_prefix_invariants Z k hn hl hn' hC hκl hκn hκd
    have hr := ih (m + 1) _ _ s (by omega) ex.1 ex.2.1 ex.2.2 hs.1
    exact ⟨hr.1, hr.2.1.trans hs.2.1, fun h ↦ hr.2.2 (hs.2.2 h)⟩
private lemma visit_foldl_inv {n₁ n₂ k : ℕ} (hk : 0 < k) (hn : n₁ ≤ n₂)
    (Z : DissimilarityFamily n₁ n₂) (C₀ : WithTop ℝ) {rem m : ℕ} {acc : List (Fin n₂)}
    {Ctilde : ℝ} (thr : WithTop ℝ) (hm : m + (rem + 1) = branchCount n₁ k)
    (hl : acc.length = assignedPrefixLen n₁ k m) (hn' : acc.Nodup)
    (hC : Ctilde = branchPartialCost Z k m (prefixFun hn acc)) (q : List (List (Fin n₂)))
    (init : Option (Fin n₁ ↪ Fin n₂) × WithTop ℝ)
    (hq : ∀ κ ∈ q, κ ∈ enqueue Z k hn m acc Ctilde thr) (hinit : BestInv Z C₀ init) :
    let out := q.foldl (fun curBest κ ↦ let acc' := acc ++ κ; let φ' := prefixFun hn acc'
      visit Z k hn (m + 1) acc' (Ctilde + selectionRule Z k (m + 1) φ' +
        aggregationRule Z k (m + 1) φ') curBest rem) init
    BestInv Z C₀ out ∧ out.2 ≤ init.2 ∧ (init.1.isSome → out.1.isSome) := by
  refine foldl_ind (P := fun b ↦ BestInv Z C₀ b ∧ b.2 ≤ init.2 ∧
    (init.1.isSome → b.1.isSome)) ⟨hinit, le_rfl, id⟩ fun s κ hs hκ ↦ ?_
  rcases (mem_enqueue_iff _ _ _ _ _ _ _ _).mp (hq κ hκ) with ⟨hκl, hκn, hκd, _⟩
  have ex := extend_prefix_invariants Z k hn hl hn' hC hκl hκn hκd
  have hr := visit_step_le_and_sound hk hn Z C₀ rem (m + 1) _ _ s (by omega) ex.1 ex.2.1 ex.2.2
    hs.1
  exact ⟨hr.1, hr.2.1.trans hs.2.1, fun h ↦ hr.2.2 (hs.2.2 h)⟩

/-- Incumbent soundness for `ehgm` on arbitrary dissimilarity families: the returned cost never
exceeds `C₀`, any returned embedding `σ*` has exact objective value, and `none` preserves `C₀`.
-/
theorem ehgm_sound {n₁ n₂ k : ℕ} (hk : 0 < k) (hn : n₁ ≤ n₂)
    (Z : DissimilarityFamily n₁ n₂) (C₀ : WithTop ℝ) :
    (ehgm Z k C₀).2 ≤ C₀ ∧ ((ehgm Z k C₀).1 = none → (ehgm Z k C₀).2 = C₀) ∧
      ∀ σ, (ehgm Z k C₀).1 = some σ →
        (ehgm Z k C₀).2 = (hypergraphObjective Z (embeddingToMatrix σ) : WithTop ℝ) := by
  rw [ehgm_eq_visit hk hn]
  exact (visit_step_le_and_sound hk hn Z C₀ (branchCount n₁ k) 0 [] 0 (none, C₀) (zero_add _)
    (by simp) List.nodup_nil (by simp) ⟨le_rfl, fun _ ↦ rfl, fun _ h ↦ by cases h⟩).1
private lemma leaf_cost_eq {n₁ n₂ k : ℕ} (hk : 0 < k) (hn : n₁ ≤ n₂)
    (Z : DissimilarityFamily n₁ n₂) (σ : Fin n₁ ↪ Fin n₂) {m : ℕ} (hm : m = branchCount n₁ k)
    {acc : List (Fin n₂)} (hlen : acc.length = assignedPrefixLen n₁ k m)
    (hpref : ∀ i : Fin n₁, (i : ℕ) < assignedPrefixLen n₁ k m → prefixFun hn acc i = σ i) :
    acc.length = n₁ ∧ prefixFun hn acc = σ ∧ branchPartialCost Z k m (prefixFun hn acc) =
      hypergraphObjective Z (embeddingToMatrix σ) := by
  have hl' : acc.length = n₁ := by rw [hlen, hm, assignedPrefixLen_branchCount hk]
  have hfun : prefixFun hn acc = σ :=
    funext fun i ↦ hpref i (by rw [hm, assignedPrefixLen_branchCount hk]; exact i.isLt)
  exact ⟨hl', hfun, by rw [hm, hfun, branchPartialCost_branchCount hk Z σ]⟩
private lemma visit_le_embedding_of_prefix {n₁ n₂ k : ℕ} (hk : 0 < k) (hn : n₁ ≤ n₂)
    {Z : DissimilarityFamily n₁ n₂} (hZ : IsNonnegDissimilarity Z) (C₀ : WithTop ℝ)
    (σ : Fin n₁ ↪ Fin n₂) (hlt : (hypergraphObjective Z (embeddingToMatrix σ) : WithTop ℝ) < C₀) :
    ∀ (rem m : ℕ) (acc : List (Fin n₂)) (Ctilde : ℝ)
      (best : Option (Fin n₁ ↪ Fin n₂) × WithTop ℝ), m + rem = branchCount n₁ k →
      acc.length = assignedPrefixLen n₁ k m → acc.Nodup →
      Ctilde = branchPartialCost Z k m (prefixFun hn acc) →
      (∀ i : Fin n₁, (i : ℕ) < assignedPrefixLen n₁ k m → prefixFun hn acc i = σ i) →
      BestInv Z C₀ best → (visit Z k hn m acc Ctilde best rem).1.isSome ∧
        (visit Z k hn m acc Ctilde best rem).2 ≤
          (hypergraphObjective Z (embeddingToMatrix σ) : WithTop ℝ) := by
  intro rem; induction rem with
  | zero =>
    intro m acc Ctilde best hm hl hn' hC hp hi; rw [visit_zero]
    rcases leaf_cost_eq hk hn Z σ (by omega) hl hp with ⟨hl', _, hCo⟩
    rw [← hC] at hCo; simp only [hl', hn', and_self, ↓reduceDIte]; split_ifs with hle
    · exact ⟨rfl, by rw [hCo]⟩
    · have hltC := lt_of_not_ge hle; rw [hCo] at hltC; cases h1 : best.1 <;>
        [exact absurd hlt (not_lt_of_gt (hi.2.1 h1 ▸ hltC)); exact ⟨rfl, hltC.le⟩]
  | succ rem ih =>
    intro m acc Ctilde best hm hl hn' hC hp hi; rw [visit_succ]
    by_cases hbest : (hypergraphObjective Z (embeddingToMatrix σ) : WithTop ℝ) < best.2
    · rcases embeddingBlock_step_valid hk hn hZ σ (by omega) hl hp hC with
        ⟨hκl, hκn, hκd, hp', hbd⟩
      rcases List.append_of_mem ((mem_enqueue_iff Z k hn m acc Ctilde best.2 _).mpr
        ⟨hκl, hκn, hκd, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hbd) hbest⟩) with ⟨q₁, q₂, hqeq⟩
      rw [hqeq, List.foldl_append, List.foldl_cons]
      have hq₁ := visit_foldl_inv hk hn Z C₀ best.2 hm hl hn' hC q₁ best
        (fun b hb ↦ hqeq ▸ List.mem_append_left _ hb) hi
      have ex := extend_prefix_invariants Z k hn hl hn' hC hκl hκn hκd
      have hb₂ := ih (m + 1) _ _ _ (by omega) ex.1 ex.2.1 ex.2.2 hp' hq₁.1
      have hq₂ := visit_foldl_inv hk hn Z C₀ best.2 hm hl hn' hC q₂ _
        (fun b hb ↦ hqeq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hb))
        (visit_step_le_and_sound hk hn Z C₀ rem (m + 1) _ _ _ (by omega)
          ex.1 ex.2.1 ex.2.2 hq₁.1).1
      exact ⟨hq₂.2.2 hb₂.1, hq₂.2.1.trans hb₂.2⟩
    · have hle := le_of_not_gt hbest
      have his : best.1.isSome := by
        cases h1 : best.1 <;> [exact absurd (hi.2.1 h1) (lt_of_le_of_lt hle hlt).ne; rfl]
      have hf := visit_foldl_inv hk hn Z C₀ best.2 hm hl hn' hC _ best (fun _ h ↦ h) hi
      exact ⟨hf.2.2 his, hf.2.1.trans hle⟩

/-- Global convergence of `ehgm` (Theorem 2, general initial upper bound): for
`0 < k`, `n₁ ≤ n₂`, `IsNonnegDissimilarity Z`, and any initial bound `C₀` strictly exceeding the
minimum objective on `assignmentMatrixSet n₁ n₂`, `ehgm Z k C₀` returns `(some σ*, c*)` achieving
the global minimum over all assignment matrices. -/
theorem ehgm_converges_to_global_optimum_of_lt {n₁ n₂ k : ℕ} (hk : 0 < k) (hn : n₁ ≤ n₂)
    {Z : DissimilarityFamily n₁ n₂} (hZ : IsNonnegDissimilarity Z) {C₀ : WithTop ℝ}
    (hC₀ : ∃ X₀ ∈ assignmentMatrixSet n₁ n₂, (hypergraphObjective Z X₀ : WithTop ℝ) < C₀) :
    ∃ (σStar : Fin n₁ ↪ Fin n₂) (cStar : WithTop ℝ), ehgm Z k C₀ = (some σStar, cStar) ∧
      embeddingToMatrix σStar ∈ assignmentMatrixSet n₁ n₂ ∧
      cStar = (hypergraphObjective Z (embeddingToMatrix σStar) : WithTop ℝ) ∧
      ∀ X ∈ assignmentMatrixSet n₁ n₂,
        hypergraphObjective Z (embeddingToMatrix σStar) ≤ hypergraphObjective Z X := by
  obtain ⟨σMin, _, hσMin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n₁ ↪ Fin n₂))
    (fun σ ↦ hypergraphObjective Z (embeddingToMatrix σ)) ⟨Fin.castLEEmb hn, Finset.mem_univ _⟩
  rcases hC₀ with ⟨X₀, hX₀, hlt⟩
  have hv := visit_le_embedding_of_prefix hk hn hZ C₀ σMin (lt_of_le_of_lt (WithTop.coe_le_coe.mpr
    (by rw [← embeddingToMatrix_matrixToEmbedding (mem_assignmentMatrixSet_iff.mp hX₀)]
        exact hσMin _ (Finset.mem_univ _))) hlt) (branchCount n₁ k) 0 [] 0 (none, C₀) (zero_add _)
    (by simp) List.nodup_nil (by simp) (fun i hi ↦ by simp at hi)
    ⟨le_rfl, fun _ ↦ rfl, fun _ h ↦ by cases h⟩
  rw [← ehgm_eq_visit hk hn] at hv; have hs := ehgm_sound hk hn Z C₀
  rcases hres : ehgm Z k C₀ with ⟨opt, cStar⟩
  rw [hres] at hv hs; cases opt with | none => simp at hv | some σStar =>
    refine ⟨σStar, cStar, rfl, mem_assignmentMatrixSet_iff.mpr
      (isAssignmentMatrix_embeddingToMatrix σStar), hs.2.2 σStar rfl, fun X hX ↦ ?_⟩
    have hle := hv.2; rw [hs.2.2 σStar rfl, WithTop.coe_le_coe] at hle
    rw [← embeddingToMatrix_matrixToEmbedding (mem_assignmentMatrixSet_iff.mp hX)]
    exact hle.trans (hσMin _ (Finset.mem_univ _))

/-- Global convergence of `ehgm` (Theorem 2, uninformed initialization `C₀ = ⊤`):
for all `0 < k`, `n₁ ≤ n₂`, and `IsNonnegDissimilarity Z`, `ehgm Z k ⊤` returns `(some σ*, c*)`
minimizing `hypergraphObjective Z` over `assignmentMatrixSet n₁ n₂`. -/
theorem ehgm_converges_to_global_optimum {n₁ n₂ k : ℕ} (hk : 0 < k) (hn : n₁ ≤ n₂)
    {Z : DissimilarityFamily n₁ n₂} (hZ : IsNonnegDissimilarity Z) :
    ∃ (σStar : Fin n₁ ↪ Fin n₂) (cStar : WithTop ℝ), ehgm Z k ⊤ = (some σStar, cStar) ∧
      embeddingToMatrix σStar ∈ assignmentMatrixSet n₁ n₂ ∧
      cStar = (hypergraphObjective Z (embeddingToMatrix σStar) : WithTop ℝ) ∧
      ∀ X ∈ assignmentMatrixSet n₁ n₂,
        hypergraphObjective Z (embeddingToMatrix σStar) ≤ hypergraphObjective Z X :=
  ehgm_converges_to_global_optimum_of_lt hk hn hZ ⟨embeddingToMatrix (Fin.castLEEmb hn),
    mem_assignmentMatrixSet_iff.mpr (isAssignmentMatrix_embeddingToMatrix _),
    WithTop.coe_lt_top _⟩

/-- Matrix-domain form of global convergence asserting that `ehgm Z k ⊤` produces an assignment
matrix `X* ∈ assignmentMatrixSet n₁ n₂` achieving the global minimum. -/
theorem ehgm_optimal_on_assignmentMatrixSet {n₁ n₂ k : ℕ} (hk : 0 < k) (hn : n₁ ≤ n₂)
    {Z : DissimilarityFamily n₁ n₂} (hZ : IsNonnegDissimilarity Z) :
    ∃ XStar ∈ assignmentMatrixSet n₁ n₂, ∃ σStar : Fin n₁ ↪ Fin n₂,
      ehgm Z k ⊤ = (some σStar, (hypergraphObjective Z XStar : WithTop ℝ)) ∧
        XStar = embeddingToMatrix σStar ∧ ∀ X ∈ assignmentMatrixSet n₁ n₂,
          hypergraphObjective Z XStar ≤ hypergraphObjective Z X := by
  rcases ehgm_converges_to_global_optimum hk hn hZ with ⟨σStar, cStar, heq, hmem, hc, hmin⟩
  exact ⟨embeddingToMatrix σStar, hmem, σStar, by rwa [hc] at heq, rfl, hmin⟩
end Convergence

/-! ### 4. Top-`x` Ranked Solution Tracker (Line 172) -/
section TopXTracker
/-- Inserts a scored embedding `(σ, c)` into an ascending cost-sorted list. -/
noncomputable def insertTopItem {n₁ n₂ : ℕ} (e : (Fin n₁ ↪ Fin n₂) × ℝ) :
    List ((Fin n₁ ↪ Fin n₂) × ℝ) → List ((Fin n₁ ↪ Fin n₂) × ℝ)
  | [] => [e]
  | h :: t =>
      @ite _ (e.2 ≤ h.2) (Classical.propDecidable _) (e :: h :: t) (h :: insertTopItem e t)
@[simp] theorem insertTopItem_nil {n₁ n₂ : ℕ} (e : (Fin n₁ ↪ Fin n₂) × ℝ) :
    insertTopItem e [] = [e] := by rfl
theorem insertTopItem_cons {n₁ n₂ : ℕ} (e h : (Fin n₁ ↪ Fin n₂) × ℝ)
    (t : List ((Fin n₁ ↪ Fin n₂) × ℝ)) : insertTopItem e (h :: t) = @ite _ (e.2 ≤ h.2)
      (Classical.propDecidable _) (e :: h :: t) (h :: insertTopItem e t) := by rfl
private lemma mem_insertTopItem_iff {n₁ n₂ : ℕ} (e a : (Fin n₁ ↪ Fin n₂) × ℝ)
    (l : List ((Fin n₁ ↪ Fin n₂) × ℝ)) : a ∈ insertTopItem e l ↔ a = e ∨ a ∈ l := by
  induction l with | nil => simp | cons h t ih =>
    rw [insertTopItem_cons]; split_ifs <;> simp [ih, or_left_comm]
private lemma length_insertTopItem {n₁ n₂ : ℕ} (e : (Fin n₁ ↪ Fin n₂) × ℝ)
    (l : List ((Fin n₁ ↪ Fin n₂) × ℝ)) : (insertTopItem e l).length = l.length + 1 := by
  induction l with | nil => simp | cons h t ih => rw [insertTopItem_cons]; split_ifs <;> simp [ih]
private lemma pairwise_insertTopItem {n₁ n₂ : ℕ} (e : (Fin n₁ ↪ Fin n₂) × ℝ)
    {l : List ((Fin n₁ ↪ Fin n₂) × ℝ)} (hl : l.Pairwise fun a b ↦ a.2 ≤ b.2) :
    (insertTopItem e l).Pairwise fun a b ↦ a.2 ≤ b.2 := by
  induction l with | nil => simp | cons h t ih =>
    rw [insertTopItem_cons, List.pairwise_cons] at *; split_ifs with he
    · exact List.pairwise_cons.mpr ⟨fun a ha ↦ (List.mem_cons.mp ha).elim (fun eq ↦ eq ▸ he)
        (fun hat ↦ le_trans he (hl.1 a hat)), List.pairwise_cons.mpr hl⟩
    · exact List.pairwise_cons.mpr ⟨fun a ha ↦ ((mem_insertTopItem_iff e a t).mp ha).elim
        (fun eq ↦ eq ▸ le_of_not_ge he) (hl.1 a), ih hl.2⟩
private lemma head_take_insertTopItem {n₁ n₂ : ℕ} (e : (Fin n₁ ↪ Fin n₂) × ℝ)
    (top : List ((Fin n₁ ↪ Fin n₂) × ℝ)) (x : ℕ) (hx : 0 < x) :
    ∃ m ∈ (insertTopItem e top).take x, m.2 ≤ e.2 ∧
      (top.Pairwise (fun u v ↦ u.2 ≤ v.2) → ∀ a ∈ top, m.2 ≤ a.2) := by
  rcases Nat.exists_eq_succ_of_ne_zero hx.ne' with ⟨k', rfl⟩; cases top with
  | nil => exact ⟨e, by simp, le_rfl, fun _ _ h ↦ by cases h⟩
  | cons hd tl =>
    rw [insertTopItem_cons]; split_ifs with hc
    · exact ⟨e, by simp, le_rfl, fun hp a ha ↦ (List.mem_cons.mp ha).elim (fun h ↦ h ▸ hc)
        fun h ↦ le_trans hc ((List.pairwise_cons.mp hp).1 a h)⟩
    · exact ⟨hd, by simp, le_of_not_ge hc, fun hp a ha ↦
        (List.mem_cons.mp ha).elim (fun h ↦ h ▸ le_rfl) ((List.pairwise_cons.mp hp).1 a)⟩

/-- Current pruning threshold for maintaining the `x` lowest-cost complete solutions. -/
noncomputable def topThreshold {n₁ n₂ : ℕ} (x : ℕ)
    (top : List ((Fin n₁ ↪ Fin n₂) × ℝ)) (C₀ : WithTop ℝ) : WithTop ℝ :=
  if h : 0 < x ∧ x ≤ top.length then min C₀ (top[x - 1].2 : WithTop ℝ) else C₀
theorem topThreshold_def {n₁ n₂ : ℕ} (x : ℕ) (top : List ((Fin n₁ ↪ Fin n₂) × ℝ))
    (C₀ : WithTop ℝ) : topThreshold x top C₀ =
      if h : 0 < x ∧ x ≤ top.length then min C₀ (top[x - 1].2 : WithTop ℝ) else C₀ := by rfl
private lemma topThreshold_le_self {n₁ n₂ : ℕ} (x : ℕ) (top : List ((Fin n₁ ↪ Fin n₂) × ℝ))
    (C₀ : WithTop ℝ) : topThreshold x top C₀ ≤ C₀ := by
  rw [topThreshold_def]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
private lemma mem_of_topThreshold_le {n₁ n₂ : ℕ} {x : ℕ} {top : List ((Fin n₁ ↪ Fin n₂) × ℝ)}
    {C₀ c : WithTop ℝ} (hc : c < C₀) (hle : topThreshold x top C₀ ≤ c) :
    ∃ a ∈ top, (a.2 : WithTop ℝ) ≤ c := by
  rw [topThreshold_def] at hle; split_ifs at hle with hcond
  · exact ⟨top[x - 1], List.getElem_mem (by omega),
      (min_le_iff.mp hle).elim (fun h ↦ absurd hc (not_lt_of_ge h)) id⟩
  · exact absurd hc (not_lt_of_ge hle)

/-- Recursive branch-and-bound traversal maintaining up to `x` lowest-cost solutions. -/
noncomputable def visitTop {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k : ℕ) (hn : n₁ ≤ n₂)
    (x : ℕ) (C₀ : WithTop ℝ) (m : ℕ) (acc : List (Fin n₂)) (Ctilde : ℝ)
    (top : List ((Fin n₁ ↪ Fin n₂) × ℝ)) : ℕ → List ((Fin n₁ ↪ Fin n₂) × ℝ)
  | 0 => if h : acc.length = n₁ ∧ acc.Nodup then
      @ite _ ((Ctilde : WithTop ℝ) ≤ topThreshold x top C₀) (Classical.propDecidable _)
        ((insertTopItem (prefixToEmbedding acc h.1 h.2, Ctilde) top).take x) top else top
  | rem + 1 => (enqueue Z k hn m acc Ctilde (topThreshold x top C₀)).foldl (fun curTop κ ↦
      let acc' := acc ++ κ; let φ' := prefixFun hn acc'
      visitTop Z k hn x C₀ (m + 1) acc'
        (Ctilde + selectionRule Z k (m + 1) φ' + aggregationRule Z k (m + 1) φ') curTop rem) top
@[simp] theorem visitTop_zero {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k : ℕ) (hn : n₁ ≤ n₂)
    (x : ℕ) (C₀ : WithTop ℝ) (m : ℕ) (acc : List (Fin n₂)) (Ctilde : ℝ)
    (top : List ((Fin n₁ ↪ Fin n₂) × ℝ)) : visitTop Z k hn x C₀ m acc Ctilde top 0 =
      if h : acc.length = n₁ ∧ acc.Nodup then
        @ite _ ((Ctilde : WithTop ℝ) ≤ topThreshold x top C₀) (Classical.propDecidable _)
          ((insertTopItem (prefixToEmbedding acc h.1 h.2, Ctilde) top).take x) top
      else top := by rfl
theorem visitTop_succ {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k : ℕ) (hn : n₁ ≤ n₂)
    (x : ℕ) (C₀ : WithTop ℝ) (m : ℕ) (acc : List (Fin n₂)) (Ctilde : ℝ)
    (top : List ((Fin n₁ ↪ Fin n₂) × ℝ)) (rem : ℕ) :
    visitTop Z k hn x C₀ m acc Ctilde top (rem + 1) =
      (enqueue Z k hn m acc Ctilde (topThreshold x top C₀)).foldl (fun curTop κ ↦
        let acc' := acc ++ κ; let φ' := prefixFun hn acc'
        visitTop Z k hn x C₀ (m + 1) acc' (Ctilde + selectionRule Z k (m + 1) φ' +
          aggregationRule Z k (m + 1) φ') curTop rem) top := by rfl

/-- Top-`x` ranked solutions returned by `EHGM` (line 172), ordered ascending by cost. -/
noncomputable def ehgmTop {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k : ℕ)
    (C₀ : WithTop ℝ) (x : ℕ) : List ((Fin n₁ ↪ Fin n₂) × ℝ) :=
  if _hk : 0 < k then
    if hn : n₁ ≤ n₂ then visitTop Z k hn x C₀ 0 [] 0 [] (branchCount n₁ k) else [] else []
theorem ehgmTop_def {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k : ℕ)
    (C₀ : WithTop ℝ) (x : ℕ) : ehgmTop Z k C₀ x = if _hk : 0 < k then
      if hn : n₁ ≤ n₂ then visitTop Z k hn x C₀ 0 [] 0 [] (branchCount n₁ k) else []
    else [] := by rfl
private lemma ehgmTop_eq_visitTop {n₁ n₂ k : ℕ} (hk : 0 < k) (hn : n₁ ≤ n₂)
    (Z : DissimilarityFamily n₁ n₂) (C₀ : WithTop ℝ) (x : ℕ) :
    ehgmTop Z k C₀ x = visitTop Z k hn x C₀ 0 [] 0 [] (branchCount n₁ k) := by
  simp only [ehgmTop_def, hk, hn, ↓reduceDIte]
private def TopInv {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (x : ℕ) (C₀ : WithTop ℝ)
    (t : List ((Fin n₁ ↪ Fin n₂) × ℝ)) : Prop :=
  t.length ≤ x ∧ t.Pairwise (fun a b ↦ a.2 ≤ b.2) ∧
    ∀ e ∈ t, e.2 = hypergraphObjective Z (embeddingToMatrix e.1) ∧ (e.2 : WithTop ℝ) ≤ C₀
private lemma visitTop_sound {n₁ n₂ k : ℕ} (hk : 0 < k) (hn : n₁ ≤ n₂)
    (Z : DissimilarityFamily n₁ n₂) (x : ℕ) (C₀ : WithTop ℝ) : ∀ (rem m : ℕ) (acc : List (Fin n₂))
      (Ctilde : ℝ) (top : List ((Fin n₁ ↪ Fin n₂) × ℝ)), m + rem = branchCount n₁ k →
      acc.length = assignedPrefixLen n₁ k m → acc.Nodup →
      Ctilde = branchPartialCost Z k m (prefixFun hn acc) → TopInv Z x C₀ top →
      TopInv Z x C₀ (visitTop Z k hn x C₀ m acc Ctilde top rem) ∧
        ∀ a ∈ top, ∃ b ∈ visitTop Z k hn x C₀ m acc Ctilde top rem, b.2 ≤ a.2 := by
  intro rem; induction rem with
  | zero =>
    intro m acc Ctilde top hm hlen hnodup hC htop; rw [visitTop_zero]
    have hm' : m = branchCount n₁ k := by omega
    have hlen' : acc.length = n₁ := by rw [hlen, hm', assignedPrefixLen_branchCount hk]
    simp only [hlen', hnodup, and_self, ↓reduceDIte]; split_ifs with hleC
    · refine ⟨⟨List.length_take_le x _, (pairwise_insertTopItem _ htop.2.1).sublist
        (List.take_prefix x _).sublist, fun e he ↦ ?_⟩, fun a ha ↦ ?_⟩
      · rcases (mem_insertTopItem_iff _ e top).mp (List.mem_of_mem_take he) with rfl | het
        · exact ⟨by rw [hC, hm', prefixFun_eq_prefixToEmbedding hn acc hlen' hnodup,
            branchPartialCost_branchCount hk Z _], le_trans hleC (topThreshold_le_self x top C₀)⟩
        · exact htop.2.2 e het
      · rcases head_take_insertTopItem _ top x
            (lt_of_lt_of_le (List.length_pos_of_mem ha) htop.1) with ⟨m, hm, _, hle⟩
        exact ⟨m, hm, hle htop.2.1 a ha⟩
    · exact ⟨htop, fun a ha ↦ ⟨a, ha, le_rfl⟩⟩
  | succ rem ih =>
    intro m acc Ctilde top hm hlen hnodup hC htop; rw [visitTop_succ]
    refine foldl_ind (P := fun t ↦ TopInv Z x C₀ t ∧ ∀ a ∈ top, ∃ b ∈ t, b.2 ≤ a.2)
      ⟨htop, fun a ha ↦ ⟨a, ha, le_rfl⟩⟩ fun s κ hs hκ ↦ ?_
    rcases (mem_enqueue_iff _ _ _ _ _ _ _ _).mp hκ with ⟨hκl, hκn, hκd, _⟩
    have ex := extend_prefix_invariants Z k hn hlen hnodup hC hκl hκn hκd
    have hr := ih (m + 1) _ _ s (by omega) ex.1 ex.2.1 ex.2.2 hs.1
    exact ⟨hr.1, fun a ha ↦ let ⟨b, hb, hba⟩ := hs.2 a ha; let ⟨c, hc, hcb⟩ := hr.2 b hb
      ⟨c, hc, le_trans hcb hba⟩⟩
private lemma visitTop_foldl_inv {n₁ n₂ k : ℕ} (hk : 0 < k) (hn : n₁ ≤ n₂)
    (Z : DissimilarityFamily n₁ n₂) (x : ℕ) (C₀ : WithTop ℝ) {rem m : ℕ}
    {acc : List (Fin n₂)} {Ctilde : ℝ} (thr : WithTop ℝ) (hm : m + (rem + 1) = branchCount n₁ k)
    (hlen : acc.length = assignedPrefixLen n₁ k m) (hnodup : acc.Nodup)
    (hC : Ctilde = branchPartialCost Z k m (prefixFun hn acc)) (q : List (List (Fin n₂)))
    (init : List ((Fin n₁ ↪ Fin n₂) × ℝ)) (hq : ∀ κ ∈ q, κ ∈ enqueue Z k hn m acc Ctilde thr)
    (hinit : TopInv Z x C₀ init) : let out := q.foldl (fun curTop κ ↦ let acc' := acc ++ κ
      let φ' := prefixFun hn acc'; visitTop Z k hn x C₀ (m + 1) acc'
        (Ctilde + selectionRule Z k (m + 1) φ' + aggregationRule Z k (m + 1) φ') curTop rem) init
    TopInv Z x C₀ out ∧ ∀ a ∈ init, ∃ b ∈ out, b.2 ≤ a.2 := by
  refine foldl_ind (P := fun t ↦ TopInv Z x C₀ t ∧ ∀ a ∈ init, ∃ b ∈ t, b.2 ≤ a.2)
    ⟨hinit, fun a ha ↦ ⟨a, ha, le_rfl⟩⟩ fun s κ hs hκ ↦ ?_
  rcases (mem_enqueue_iff Z k hn m acc Ctilde thr κ).mp (hq κ hκ) with ⟨hκl, hκn, hκd, _⟩
  have ex := extend_prefix_invariants Z k hn hlen hnodup hC hκl hκn hκd
  have hr := visitTop_sound hk hn Z x C₀ rem (m + 1) _ _ s (by omega) ex.1 ex.2.1 ex.2.2 hs.1
  exact ⟨hr.1, fun a ha ↦ let ⟨b, hb, hba⟩ := hs.2 a ha; let ⟨c, hc, hcb⟩ := hr.2 b hb
    ⟨c, hc, le_trans hcb hba⟩⟩
private lemma visitTop_contains_of_prefix {n₁ n₂ k x : ℕ} (hk : 0 < k) (hn : n₁ ≤ n₂)
    {Z : DissimilarityFamily n₁ n₂} (hZ : IsNonnegDissimilarity Z) (hx : 1 ≤ x)
    (C₀ : WithTop ℝ) (σ : Fin n₁ ↪ Fin n₂)
    (hlt : (hypergraphObjective Z (embeddingToMatrix σ) : WithTop ℝ) < C₀) :
    ∀ (rem m : ℕ) (acc : List (Fin n₂)) (Ctilde : ℝ) (top : List ((Fin n₁ ↪ Fin n₂) × ℝ)),
      m + rem = branchCount n₁ k → acc.length = assignedPrefixLen n₁ k m → acc.Nodup →
      Ctilde = branchPartialCost Z k m (prefixFun hn acc) →
      (∀ i : Fin n₁, (i : ℕ) < assignedPrefixLen n₁ k m → prefixFun hn acc i = σ i) →
      TopInv Z x C₀ top → ∃ e ∈ visitTop Z k hn x C₀ m acc Ctilde top rem,
        e.2 ≤ hypergraphObjective Z (embeddingToMatrix σ) := by
  intro rem; induction rem with
  | zero =>
    intro m acc Ctilde top hm hlen hnodup hC hpref _; rw [visitTop_zero]
    rcases leaf_cost_eq hk hn Z σ (by omega) hlen hpref with ⟨hlen', _, hCobj⟩
    rw [← hC] at hCobj; simp only [hlen', hnodup, and_self, ↓reduceDIte]; split_ifs with hleC
    · rcases head_take_insertTopItem _ top x hx with ⟨m, hm, _, _⟩
      exact ⟨m, hm, by rwa [← hCobj]⟩
    · rcases mem_of_topThreshold_le hlt (by rw [← hCobj]; exact le_of_not_ge hleC) with
        ⟨a, ha, hac⟩; exact ⟨a, ha, WithTop.coe_le_coe.mp hac⟩
  | succ rem ih =>
    intro m acc Ctilde top hm hlen hnodup hC hpref htop; rw [visitTop_succ]
    set thr := topThreshold x top C₀
    by_cases hthr : (hypergraphObjective Z (embeddingToMatrix σ) : WithTop ℝ) < thr
    · rcases embeddingBlock_step_valid hk hn hZ σ (by omega) hlen hpref hC with
        ⟨hκl, hκn, hκd, hpref', hbound⟩
      rcases List.append_of_mem ((mem_enqueue_iff Z k hn m acc Ctilde thr _).mpr ⟨hκl, hκn, hκd,
        lt_of_le_of_lt (WithTop.coe_le_coe.mpr hbound) hthr⟩) with ⟨q₁, q₂, hqeq⟩
      rw [hqeq, List.foldl_append, List.foldl_cons]
      have hq₁ := visitTop_foldl_inv hk hn Z x C₀ thr hm hlen hnodup hC q₁ top
        (fun b hb ↦ hqeq ▸ List.mem_append_left _ hb) htop
      have ex := extend_prefix_invariants Z k hn hlen hnodup hC hκl hκn hκd
      rcases ih (m + 1) _ _ _ (by omega) ex.1 ex.2.1 ex.2.2 hpref' hq₁.1 with ⟨e, he, hele⟩
      have hq₂ := visitTop_foldl_inv hk hn Z x C₀ thr hm hlen hnodup hC q₂ _
        (fun b hb ↦ hqeq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hb))
        (visitTop_sound hk hn Z x C₀ rem (m + 1) _ _ _ (by omega) ex.1 ex.2.1 ex.2.2 hq₁.1).1
      rcases hq₂.2 e he with ⟨e', he', he'le⟩; exact ⟨e', he', le_trans he'le hele⟩
    · rcases mem_of_topThreshold_le hlt (le_of_not_gt hthr) with ⟨a, ha, hac⟩
      rcases (visitTop_foldl_inv hk hn Z x C₀ thr hm hlen hnodup hC _ top
        (fun _ h ↦ h) htop).2 a ha with ⟨b, hb, hba⟩
      exact ⟨b, hb, le_trans hba (WithTop.coe_le_coe.mp hac)⟩

/-- Soundness and ranking invariants of `ehgmTop`: length at most `x`, ascending cost order,
and exact objective values bounded by `C₀`. -/
theorem ehgmTop_sound {n₁ n₂ k : ℕ} (hk : 0 < k) (hn : n₁ ≤ n₂)
    (Z : DissimilarityFamily n₁ n₂) (C₀ : WithTop ℝ) (x : ℕ) :
    (ehgmTop Z k C₀ x).length ≤ x ∧ (ehgmTop Z k C₀ x).Pairwise (fun a b ↦ a.2 ≤ b.2) ∧
      ∀ e ∈ ehgmTop Z k C₀ x,
        e.2 = hypergraphObjective Z (embeddingToMatrix e.1) ∧ (e.2 : WithTop ℝ) ≤ C₀ := by
  rw [ehgmTop_eq_visitTop hk hn]
  exact (visitTop_sound hk hn Z x C₀ (branchCount n₁ k) 0 [] 0 [] (zero_add _) (by simp)
    List.nodup_nil (by simp) ⟨Nat.zero_le x, List.Pairwise.nil, fun _ h ↦ by cases h⟩).1

/-- Consistency between `ehgmTop` at `x = 1` and `ehgm`. -/
theorem ehgmTop_one_eq_ehgm {n₁ n₂ k : ℕ} (hk : 0 < k) (hn : n₁ ≤ n₂)
    (Z : DissimilarityFamily n₁ n₂) (C₀ : WithTop ℝ) :
    (match (ehgmTop Z k C₀ 1).head? with
      | none => (none, C₀) | some e => (some e.1, (e.2 : WithTop ℝ))) = ehgm Z k C₀ := by
  let toBest : List ((Fin n₁ ↪ Fin n₂) × ℝ) → Option (Fin n₁ ↪ Fin n₂) × WithTop ℝ
    | [] => (none, C₀) | e :: _ => (some e.1, (e.2 : WithTop ℝ))
  have hthr : ∀ {top}, TopInv Z 1 C₀ top → topThreshold 1 top C₀ = (toBest top).2 := by
    intro top htop; cases top with | nil => simp [topThreshold, toBest] | cons e t =>
      cases List.length_eq_zero_iff.mp (by simpa using htop.1)
      rw [topThreshold_def]; simp [toBest, min_eq_right (htop.2.2 e List.mem_cons_self).2]
  have hinv : ∀ (rem m : ℕ) (acc : List (Fin n₂)) (Ctilde : ℝ)
      (top : List ((Fin n₁ ↪ Fin n₂) × ℝ)), m + rem = branchCount n₁ k →
      acc.length = assignedPrefixLen n₁ k m → acc.Nodup →
      Ctilde = branchPartialCost Z k m (prefixFun hn acc) → TopInv Z 1 C₀ top →
      toBest (visitTop Z k hn 1 C₀ m acc Ctilde top rem) =
        visit Z k hn m acc Ctilde (toBest top) rem := by
    intro rem; induction rem with
    | zero =>
      intro m acc Ctilde top _ _ _ _ htop; rw [visitTop_zero, visit_zero]
      by_cases hv : acc.length = n₁ ∧ acc.Nodup
      · simp only [hv.1, hv.2, and_self, ↓reduceDIte, hthr htop]
        split_ifs with hcmp
        · cases top with | nil => simp [toBest] | cons e t =>
            cases List.length_eq_zero_iff.mp (by simpa using htop.1)
            simp [insertTopItem_cons, WithTop.coe_le_coe.mp hcmp, toBest]
        · rfl
      · simp [hv]
    | succ rem ih =>
      intro m acc Ctilde top hm hlen hnodup hC htop
      rw [visitTop_succ, visit_succ, hthr htop]
      refine foldl_map_comm (P := TopInv Z 1 C₀) (g := toBest) htop fun s κ hs hκ ↦ ?_
      rcases (mem_enqueue_iff _ _ _ _ _ _ _ _).mp hκ with ⟨hκl, hκn, hκd, _⟩
      have ex := extend_prefix_invariants Z k hn hlen hnodup hC hκl hκn hκd
      exact ⟨(visitTop_sound hk hn Z 1 C₀ rem (m + 1) _ _ s (by omega)
        ex.1 ex.2.1 ex.2.2 hs).1, ih (m + 1) _ _ s (by omega) ex.1 ex.2.1 ex.2.2 hs⟩
  rw [ehgmTop_eq_visitTop hk hn, ehgm_eq_visit hk hn]
  have hr := hinv (branchCount n₁ k) 0 [] 0 [] (zero_add _) (by simp) List.nodup_nil
    (by simp) ⟨Nat.zero_le 1, List.Pairwise.nil, fun _ h ↦ by cases h⟩
  cases heq : visitTop Z k hn 1 C₀ 0 [] 0 [] (branchCount n₁ k) <;> simpa [heq] using hr

/-- Top-`x` optimality theorem (line 172): for `0 < k`, `n₁ ≤ n₂`, `IsNonnegDissimilarity Z`,
and `1 ≤ x`, `ehgmTop Z k ⊤ x` is nonempty, sorted ascending, has length at most `x`, and its
elements contain a global minimum over `assignmentMatrixSet n₁ n₂`. -/
theorem ehgmTop_contains_global_optimum {n₁ n₂ k x : ℕ} (hk : 0 < k) (hn : n₁ ≤ n₂)
    (hx : 1 ≤ x) {Z : DissimilarityFamily n₁ n₂} (hZ : IsNonnegDissimilarity Z) :
    let res := ehgmTop Z k ⊤ x
    1 ≤ res.length ∧ res.length ≤ x ∧ res.Pairwise (fun a b ↦ a.2 ≤ b.2) ∧
      (∀ e ∈ res, embeddingToMatrix e.1 ∈ assignmentMatrixSet n₁ n₂ ∧
        e.2 = hypergraphObjective Z (embeddingToMatrix e.1)) ∧
      ∃ e ∈ res, ∀ X ∈ assignmentMatrixSet n₁ n₂, e.2 ≤ hypergraphObjective Z X := by
  obtain ⟨σMin, _, hσMin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n₁ ↪ Fin n₂))
    (fun σ ↦ hypergraphObjective Z (embeddingToMatrix σ)) ⟨Fin.castLEEmb hn, Finset.mem_univ _⟩
  have hs := ehgmTop_sound hk hn Z ⊤ x
  have hc := visitTop_contains_of_prefix hk hn hZ hx ⊤ σMin (WithTop.coe_lt_top _)
    (branchCount n₁ k) 0 [] 0 [] (zero_add _) (by simp) List.nodup_nil (by simp)
    (fun i hi ↦ by simp at hi) ⟨Nat.zero_le x, List.Pairwise.nil, fun _ h ↦ by cases h⟩
  rw [← ehgmTop_eq_visitTop hk hn] at hc; rcases hc with ⟨eOpt, heMem, heLe⟩
  refine ⟨List.length_pos_of_mem heMem, hs.1, hs.2.1, fun e he ↦
    ⟨mem_assignmentMatrixSet_iff.mpr (isAssignmentMatrix_embeddingToMatrix e.1),
      (hs.2.2 e he).1⟩, eOpt, heMem, fun X hX ↦ ?_⟩
  rw [← embeddingToMatrix_matrixToEmbedding (mem_assignmentMatrixSet_iff.mp hX)]
  exact le_trans heLe (hσMin _ (Finset.mem_univ _))
end TopXTracker

/-! ### 5. End-to-End Mahalanobis Posture-Matching Optimality Bridge -/
section PostureMatchingBridge
private lemma branchCount_two_mul (P : ℕ) : branchCount (2 * P) 2 = P := by
  rw [branchCount_eq_div_of_dvd (by decide : 0 < 2) ⟨P, rfl⟩]
  exact Nat.mul_div_cancel_left P (by decide)
/-- End-to-end global optimality of `ehgm` on any `mahalanobisDissimilarityFamily` with
positive-semidefinite covariance/scatter matrices. -/
theorem ehgm_mahalanobis_converges_to_global_optimum {n₁ n₂ k : ℕ} (hk : 0 < k) (hn : n₁ ≤ n₂)
    (q : ℕ → ℕ) (feat : ∀ d, (Fin d → Fin n₁) → (Fin d → Fin n₂) → EuclideanSpace ℝ (Fin (q d)))
    (μ : ∀ d, (Fin d → Fin n₁) → EuclideanSpace ℝ (Fin (q d)))
    {S : ∀ d, (Fin d → Fin n₁) → Matrix (Fin (q d)) (Fin (q d)) ℝ}
    (hS : ∀ d l, (S d l).PosSemidef) : let Z := mahalanobisDissimilarityFamily q feat μ S
    ∃ (σStar : Fin n₁ ↪ Fin n₂) (cStar : WithTop ℝ), ehgm Z k ⊤ = (some σStar, cStar) ∧
      embeddingToMatrix σStar ∈ assignmentMatrixSet n₁ n₂ ∧
      cStar = (hypergraphObjective Z (embeddingToMatrix σStar) : WithTop ℝ) ∧
      0 ≤ hypergraphObjective Z (embeddingToMatrix σStar) ∧ ∀ X ∈ assignmentMatrixSet n₁ n₂,
        hypergraphObjective Z (embeddingToMatrix σStar) ≤ hypergraphObjective Z X := by
  have hZ := isNonnegDissimilarity_mahalanobis q feat μ hS
  rcases ehgm_converges_to_global_optimum hk hn hZ with ⟨σ, c, heq, hm, hc, hmin⟩
  exact ⟨σ, c, heq, hm, hc,
    hypergraphObjective_nonneg hZ (isAssignmentMatrix_embeddingToMatrix σ), hmin⟩

/-- Empirical sample-scatter Mahalanobis optimality for `P`-pair posture matching (`n₁ = 2 * P`,
`k = 2`), producing an optimal `SeamCellPosture P`. -/
theorem ehgm_mahalanobis_sampleScatter_optimal {P n₂ : ℕ} (hn : 2 * P ≤ n₂)
    (obs : Fin n₂ → EuclideanSpace ℝ (Fin 3)) (q N : ℕ → ℕ)
    (feat : ∀ d, (Fin d → Fin (2 * P)) → (Fin d → Fin n₂) → EuclideanSpace ℝ (Fin (q d)))
    (train : ∀ d, (Fin d → Fin (2 * P)) → Fin (N d) → EuclideanSpace ℝ (Fin (q d))) :
    let Z := mahalanobisDissimilarityFamily q feat (fun d l ↦ sampleFeatureMeanVec (train d l))
      (fun d l ↦ sampleFeatureScatterVec (train d l))
    branchCount (2 * P) 2 = P ∧ ∃ (σStar : Fin (2 * P) ↪ Fin n₂) (cStar : WithTop ℝ),
      ehgm Z 2 ⊤ = (some σStar, cStar) ∧
      embeddingToMatrix σStar ∈ assignmentMatrixSet (2 * P) n₂ ∧
      cStar = (hypergraphObjective Z (embeddingToMatrix σStar) : WithTop ℝ) ∧
      (∀ X ∈ assignmentMatrixSet (2 * P) n₂,
        hypergraphObjective Z (embeddingToMatrix σStar) ≤ hypergraphObjective Z X) ∧
      ∀ i : Fin P, (inducedPosture obs σStar).left i = obs (σStar ⟨2 * i.val, by omega⟩) ∧
        (inducedPosture obs σStar).right i = obs (σStar ⟨2 * i.val + 1, by omega⟩) := by
  rcases ehgm_converges_to_global_optimum (by decide : 0 < 2) hn
    (isNonnegDissimilarity_mahalanobis_sampleScatter q N feat train) with ⟨σ, c, h, hm, hc, mn⟩
  exact ⟨branchCount_two_mul P, σ, c, h, hm, hc, mn,
    fun i ↦ ⟨inducedPosture_left obs σ i, inducedPosture_right obs σ i⟩⟩

/-- General `P`-pair (`n₁ = 2 * P`, `k = 2`) Mahalanobis posture-matching optimality theorem. -/
theorem ehgm_wormPosture_pairs_optimal {P n₂ : ℕ} (hn : 2 * P ≤ n₂)
    (obs : Fin n₂ → EuclideanSpace ℝ (Fin 3)) (q : ℕ → ℕ)
    (feat : ∀ d, (Fin d → Fin (2 * P)) → (Fin d → Fin n₂) → EuclideanSpace ℝ (Fin (q d)))
    (μ : ∀ d, (Fin d → Fin (2 * P)) → EuclideanSpace ℝ (Fin (q d)))
    {S : ∀ d, (Fin d → Fin (2 * P)) → Matrix (Fin (q d)) (Fin (q d)) ℝ}
    (hS : ∀ d l, (S d l).PosSemidef) : let Z := mahalanobisDissimilarityFamily q feat μ S
    branchCount (2 * P) 2 = P ∧ ∃ (σStar : Fin (2 * P) ↪ Fin n₂) (cStar : WithTop ℝ),
      ehgm Z 2 ⊤ = (some σStar, cStar) ∧
      embeddingToMatrix σStar ∈ assignmentMatrixSet (2 * P) n₂ ∧
      cStar = (hypergraphObjective Z (embeddingToMatrix σStar) : WithTop ℝ) ∧
      0 ≤ hypergraphObjective Z (embeddingToMatrix σStar) ∧
      (∀ X ∈ assignmentMatrixSet (2 * P) n₂,
        hypergraphObjective Z (embeddingToMatrix σStar) ≤ hypergraphObjective Z X) ∧
      (inducedPosture obs σStar : SeamCellPosture P).left =
        fun i ↦ obs (σStar ⟨2 * i.val, by omega⟩) := by
  rcases ehgm_mahalanobis_converges_to_global_optimum (by decide : 0 < 2) hn q feat μ hS with
    ⟨σ, c, heq, hm, hc, hnn, hmin⟩; exact ⟨branchCount_two_mul P, σ, c, heq, hm, hc, hnn, hmin,
    funext fun i ↦ inducedPosture_left obs σ i⟩

/-- Pre-`Q` embryonic worm specialization (`n₁ = 20`, `P = 10`, `k = 2`, `M = 10` branches). -/
theorem ehgm_wormPosture20_optimal {n₂ : ℕ} (hn : 20 ≤ n₂)
    (obs : Fin n₂ → EuclideanSpace ℝ (Fin 3)) (q : ℕ → ℕ)
    (feat : ∀ d, (Fin d → Fin 20) → (Fin d → Fin n₂) → EuclideanSpace ℝ (Fin (q d)))
    (μ : ∀ d, (Fin d → Fin 20) → EuclideanSpace ℝ (Fin (q d)))
    {S : ∀ d, (Fin d → Fin 20) → Matrix (Fin (q d)) (Fin (q d)) ℝ}
    (hS : ∀ d l, (S d l).PosSemidef) : let Z := mahalanobisDissimilarityFamily q feat μ S
    branchCount 20 2 = 10 ∧ ∃ (σStar : Fin 20 ↪ Fin n₂) (cStar : WithTop ℝ),
      ehgm Z 2 ⊤ = (some σStar, cStar) ∧ embeddingToMatrix σStar ∈ assignmentMatrixSet 20 n₂ ∧
      cStar = (hypergraphObjective Z (embeddingToMatrix σStar) : WithTop ℝ) ∧
      (∀ X ∈ assignmentMatrixSet 20 n₂,
        hypergraphObjective Z (embeddingToMatrix σStar) ≤ hypergraphObjective Z X) ∧
      ∀ i : Fin 10, (inducedPosture obs σStar).left i = obs (σStar ⟨2 * i.val, by omega⟩) := by
  rcases ehgm_wormPosture_pairs_optimal (P := 10) hn obs q feat μ hS with ⟨b, σ, c, h, m, e, _,
    mn, _⟩; exact ⟨b, σ, c, h, m, e, mn, fun i ↦ inducedPosture_left obs σ i⟩

/-- Mature `Q`-neuroblast embryonic worm specialization (`n₁ = 22`, `P = 11`, `k = 2`,
`M = 11` branches). -/
theorem ehgm_wormPosture22_optimal {n₂ : ℕ} (hn : 22 ≤ n₂)
    (obs : Fin n₂ → EuclideanSpace ℝ (Fin 3)) (q : ℕ → ℕ)
    (feat : ∀ d, (Fin d → Fin 22) → (Fin d → Fin n₂) → EuclideanSpace ℝ (Fin (q d)))
    (μ : ∀ d, (Fin d → Fin 22) → EuclideanSpace ℝ (Fin (q d)))
    {S : ∀ d, (Fin d → Fin 22) → Matrix (Fin (q d)) (Fin (q d)) ℝ}
    (hS : ∀ d l, (S d l).PosSemidef) : let Z := mahalanobisDissimilarityFamily q feat μ S
    branchCount 22 2 = 11 ∧ ∃ (σStar : Fin 22 ↪ Fin n₂) (cStar : WithTop ℝ),
      ehgm Z 2 ⊤ = (some σStar, cStar) ∧ embeddingToMatrix σStar ∈ assignmentMatrixSet 22 n₂ ∧
      cStar = (hypergraphObjective Z (embeddingToMatrix σStar) : WithTop ℝ) ∧
      (∀ X ∈ assignmentMatrixSet 22 n₂,
        hypergraphObjective Z (embeddingToMatrix σStar) ≤ hypergraphObjective Z X) ∧
      ∀ i : Fin 11, (inducedPosture obs σStar).left i = obs (σStar ⟨2 * i.val, by omega⟩) := by
  rcases ehgm_wormPosture_pairs_optimal (P := 11) hn obs q feat μ hS with ⟨b, σ, c, h, m, e, _,
    mn, _⟩; exact ⟨b, σ, c, h, m, e, mn, fun i ↦ inducedPosture_left obs σ i⟩

/-- Non-vacuous end-to-end instantiation of `ehgm_converges_to_global_optimum` on `wormPosture20`
(`n₁ = n₂ = 20`, `k = 2`, strictly positive-definite scatter and positive degree-`20` cost). -/
theorem ehgm_wormPosture20_mahalanobis_nonvacuity :
    ∃ (q : ℕ → ℕ) (feat : ∀ d, (Fin d → Fin 20) → (Fin d → Fin 20) → EuclideanSpace ℝ (Fin (q d)))
      (μ : ∀ d, (Fin d → Fin 20) → EuclideanSpace ℝ (Fin (q d)))
      (S : ∀ d, (Fin d → Fin 20) → Matrix (Fin (q d)) (Fin (q d)) ℝ)
      (σStar : Fin 20 ↪ Fin 20) (cStar : WithTop ℝ),
      let Z := mahalanobisDissimilarityFamily q feat μ S
      (∀ d l, (S d l).PosDef) ∧ 0 < Z 20 id id ∧ ehgm Z 2 ⊤ = (some σStar, cStar) ∧
        embeddingToMatrix σStar ∈ assignmentMatrixSet 20 20 ∧
        cStar = (hypergraphObjective Z (embeddingToMatrix σStar) : WithTop ℝ) ∧
        ∀ X ∈ assignmentMatrixSet 20 20,
          hypergraphObjective Z (embeddingToMatrix σStar) ≤ hypergraphObjective Z X := by
  rcases wormPosture20_mahalanobis_nonvacuity with ⟨q, feat, μ, S, hPD, hNonneg, _, _, _, hPos20⟩
  rcases ehgm_converges_to_global_optimum (by decide : 0 < 2) (le_refl 20) hNonneg with
    ⟨σ, c, heq, hmem, hc, hmin⟩; exact ⟨q, feat, μ, S, σ, c, hPD, hPos20, heq, hmem, hc, hmin⟩
end PostureMatchingBridge

/-! ### 6. Genuine-Carrier Counterexamples for Formalization Notes -/
section ErrataCounterexamples
private lemma branchBlockSize_one_of_dvd {n₁ m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n₁) :
    branchBlockSize n₁ 1 m = 1 := by
  simpa using branchBlockSize_eq_of_dvd (n₁ := n₁) (k := 1) (m := m) (by decide)
    (one_dvd n₁) hm1 (by simpa using hmn)
private lemma eq_singleton_of_mem_nodup {α : Type*} {l : List α} {a : α}
    (hn : l.Nodup) (ha : a ∈ l) (hall : ∀ x ∈ l, x = a) : l = [a] := by
  cases l with | nil => cases ha | cons x t =>
    cases hall x List.mem_cons_self; cases t with | nil => rfl | cons y _ =>
      exact absurd (hall y (by simp) ▸ List.mem_cons_self) (List.nodup_cons.mp hn).1
private lemma const_one_obj_1 (σ : Fin 1 ↪ Fin 1) :
    hypergraphObjective (fun _ _ _ ↦ (1 : ℝ)) (embeddingToMatrix σ) = 1 := by
  rw [hypergraphObjective_embeddingToMatrix, Finset.Icc_self, Finset.sum_singleton,
    sum_strictMonoTuples_one, Fin.sum_univ_one]
private lemma const_one_obj_2 (σ : Fin 2 ↪ Fin 2) :
    hypergraphObjective (fun _ _ _ ↦ (1 : ℝ)) (embeddingToMatrix σ) = 3 := by
  rw [hypergraphObjective_embeddingToMatrix, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by
    decide, Finset.sum_pair (by decide), sum_strictMonoTuples_one, sum_strictMonoTuples_two,
    Fin.sum_univ_two, Fin.sum_univ_two,
    show Finset.univ.filter (fun i₂ : Fin 2 ↦ (0 : Fin 2) < i₂) = {1} by decide,
    show Finset.univ.filter (fun i₂ : Fin 2 ↦ (1 : Fin 2) < i₂) = ∅ by decide]; simp; norm_num
private def negDissim2 : DissimilarityFamily 2 2
  | 1, l, l' => if l 0 = 0 ∧ l' 0 = 1 then 2 else 0
  | 2, l, l' => if l = ![0, 1] ∧ l' = ![1, 0] then -10 else 0
  | _, _, _ => 0
private lemma negDissim2_sel1 (φ : Fin 2 → Fin 2) :
    selectionRule negDissim2 1 1 φ = if φ 0 = 1 then 2 else 0 := by
  rw [selectionRule_one, selectionRule1_single (by decide)]
  change negDissim2 1 ![0] ![φ 0] = if φ 0 = 1 then 2 else 0; simp [negDissim2]
private lemma negDissim2_sel2 (φ : Fin 2 → Fin 2) :
    selectionRule negDissim2 1 2 φ = if φ 0 = 1 ∧ φ 1 = 0 then -10 else 0 := by
  rw [selectionRule_single_of_two_le (by decide) (le_refl 2),
    show (⟨2 - 1, by omega⟩ : Fin 2) = 1 from rfl,
    show Finset.univ.filter (fun i₁ : Fin 2 ↦ i₁ < 1) = {0} by decide, Finset.sum_singleton,
    show negDissim2 1 ![1] ![φ 1] = 0 by simp [negDissim2], zero_add]
  by_cases hp : φ 0 = 1 ∧ φ 1 = 0 <;> simp [negDissim2, hp]

/-- Counterexample 1 (see `README.md`, Formalization Notes): omitting `IsNonnegDissimilarity Z`
from Theorem 2 (L900–914, though assumed at L948) causes `ehgm Z 1 1` (`n₁ = n₂ = 2, k = 1,
minObj = -8 < C₀ = 1`) to prune `(1, 0)` at branch 1 and return `(0, 1)` with cost `0`. -/
theorem ehgm_negative_dissimilarity_counterexample :
    ∃ (Z : DissimilarityFamily 2 2) (σStar : Fin 2 ↪ Fin 2) (XAlt : Matrix (Fin 2) (Fin 2) ℝ),
      ¬ IsNonnegDissimilarity Z ∧ (assignmentMatrixSet 2 2).Nonempty ∧
        XAlt ∈ assignmentMatrixSet 2 2 ∧
        (hypergraphObjective Z XAlt : WithTop ℝ) < (1 : WithTop ℝ) ∧
        ehgm Z 1 (1 : WithTop ℝ) = (some σStar, (0 : WithTop ℝ)) ∧
        hypergraphObjective Z (embeddingToMatrix σStar) = 0 ∧ hypergraphObjective Z XAlt = -8 ∧
        hypergraphObjective Z XAlt < hypergraphObjective Z (embeddingToMatrix σStar) := by
  have hneZ : ¬ IsNonnegDissimilarity negDissim2 := fun h ↦ by
    have h0 := isNonnegDissimilarity_iff.mp h 2 ![0, 1] ![1, 0]; norm_num [negDissim2] at h0
  have hQ0 : enqueue negDissim2 1 (le_refl 2) 0 [] 0 (1 : WithTop ℝ) = [[0]] := by
    refine eq_singleton_of_mem_nodup (nodup_enqueue _ _ _ _ _ _ _) ?_ fun κ hκ ↦ ?_ <;>
      rw [mem_enqueue_iff, branchBlockSize_one_of_dvd (by decide) (by decide)] at *
    · exact ⟨rfl, List.nodup_singleton _, fun _ _ ↦ List.not_mem_nil, by
        rw [Nat.zero_add, negDissim2_sel1, prefixFun_eq_getElem (le_refl 2) (by decide)]
        norm_cast⟩
    · rcases List.length_eq_one_iff.mp hκ.1 with ⟨a, rfl⟩; fin_cases a; · rfl
      have hlt := hκ.2.2.2; rw [Nat.zero_add, List.nil_append, negDissim2_sel1,
        prefixFun_eq_getElem (le_refl 2) (by decide)] at hlt; exact absurd hlt (by norm_cast)
  have hQ1 : enqueue negDissim2 1 (le_refl 2) 1 [0] 0 (1 : WithTop ℝ) = [[1]] := by
    refine eq_singleton_of_mem_nodup (nodup_enqueue _ _ _ _ _ _ _) ?_ fun κ hκ ↦ ?_ <;>
      rw [mem_enqueue_iff, branchBlockSize_one_of_dvd (by decide) (by decide)] at *
    · exact ⟨rfl, List.nodup_singleton _, by decide, by
        rw [negDissim2_sel2]; simp [prefixFun_apply]⟩
    · rcases List.length_eq_one_iff.mp hκ.1 with ⟨a, rfl⟩; fin_cases a <;>
        [exact absurd List.mem_cons_self (hκ.2.2.1 0 List.mem_cons_self); rfl]
  let σId : Fin 2 ↪ Fin 2 := prefixToEmbedding ([0, 1] : List (Fin 2)) rfl (by decide)
  have hehgm : ehgm negDissim2 1 (1 : WithTop ℝ) = (some σId, (0 : WithTop ℝ)) := by
    rw [ehgm_eq_visit (by decide : 0 < 1) (le_refl 2), branchCount_one, visit_succ, hQ0,
      List.foldl_cons, List.foldl_nil]; dsimp only
    rw [Nat.zero_add, List.nil_append, aggregationRule_of_le_two _ _ (by decide),
      show selectionRule negDissim2 1 1 (prefixFun (le_refl 2) [0]) = 0 by
        rw [negDissim2_sel1]; simp [prefixFun_apply], zero_add, add_zero, visit_succ, hQ1,
      List.foldl_cons, List.foldl_nil]; dsimp only
    rw [List.cons_append, List.nil_append, aggregationRule_of_le_two _ _ (by decide),
      show selectionRule negDissim2 1 2 (prefixFun (le_refl 2) [0, 1]) = 0 by
        rw [negDissim2_sel2]; simp [prefixFun_apply], zero_add, add_zero, visit_zero]
    simp [show ([0, 1] : List (Fin 2)).Nodup by decide, WithTop.coe_zero, zero_le_one]; rfl
  have hobj_id : hypergraphObjective negDissim2 (embeddingToMatrix σId) = 0 :=
    WithTop.coe_inj.mp (((congrArg Prod.snd hehgm).symm.trans ((ehgm_sound (by decide : 0 < 1)
      (le_refl 2) negDissim2 1).2.2 σId (congrArg Prod.fst hehgm))).symm)
  let σAlt : Fin 2 ↪ Fin 2 := (Equiv.swap (0 : Fin 2) 1).toEmbedding
  have hobj_alt : hypergraphObjective negDissim2 (embeddingToMatrix σAlt) = -8 := by
    rw [← branchPartialCost_branchCount (by decide : 0 < 1) negDissim2 σAlt, branchCount_one,
      branchPartialCost_apply, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
      Finset.sum_pair (by decide), show Finset.Icc 3 2 = ∅ by decide, Finset.sum_empty,
      add_zero, negDissim2_sel1, negDissim2_sel2]
    simp [σAlt]; norm_num
  exact ⟨negDissim2, σId, embeddingToMatrix σAlt, hneZ, assignmentMatrixSet_nonempty_iff.mpr
    (le_refl 2), mem_assignmentMatrixSet_iff.mpr (isAssignmentMatrix_embeddingToMatrix σAlt),
    by rw [hobj_alt]; norm_cast, hehgm, hobj_id, hobj_alt, by linarith⟩

private def negDissim3 : DissimilarityFamily 3 3
  | 1, l, l' =>
      if l 0 = 0 ∧ l' 0 = 0 then 1
      else if (l 0 = 0 ∧ l' 0 = 1) ∨ (l 0 = 1 ∧ l' 0 = 0) ∨ (l 0 = 1 ∧ l' 0 = 1) then 2
      else 0
  | 3, l, l' => if l = ![0, 1, 2] ∧ l' = ![2, 0, 1] then -10 else 0
  | _, _, _ => 0
private lemma negDissim3_sel1 (φ : Fin 3 → Fin 3) : selectionRule negDissim3 1 1 φ =
    if φ 0 = 0 then 1 else if φ 0 = 1 then 2 else 0 := by
  rw [selectionRule_one, selectionRule1_single (by decide)]
  change negDissim3 1 ![0] ![φ 0] = _; simp only [negDissim3, Matrix.cons_val_zero]
  generalize φ 0 = x; fin_cases x <;> simp
private lemma negDissim3_sel2 (φ : Fin 3 → Fin 3) :
    selectionRule negDissim3 1 2 φ = if φ 1 = 0 ∨ φ 1 = 1 then 2 else 0 := by
  rw [selectionRule_single_of_two_le (by decide) (by decide)]
  have h1 : (⟨2 - 1, by omega⟩ : Fin 3) = 1 := rfl
  have hf : Finset.univ.filter (fun i₁ : Fin 3 ↦ i₁ < 1) = {0} := by decide
  rw [h1, hf, Finset.sum_singleton, show negDissim3 2 ![0, 1] ![φ 0, φ 1] = 0 from rfl, add_zero]
  change negDissim3 1 ![1] ![φ 1] = _
  simp only [negDissim3, Matrix.cons_val_zero]; generalize φ 1 = x; fin_cases x <;> simp
private lemma negDissim3_sel3 (φ : Fin 3 → Fin 3) : selectionRule negDissim3 1 3 φ = 0 := by
  rw [selectionRule_single_of_two_le (by decide) (by decide)]
  have h2 : (⟨3 - 1, by omega⟩ : Fin 3) = 2 := rfl
  have hf : Finset.univ.filter (fun i₁ : Fin 3 ↦ i₁ < 2) = {0, 1} := by decide
  rw [h2, hf, Finset.sum_pair (by decide)]
  simp [negDissim3]
private lemma negDissim3_agg3 (φ : Fin 3 → Fin 3) : aggregationRule negDissim3 1 3 φ =
    if ![φ 0, φ 1, φ 2] = ![2, 0, 1] then -10 else 0 := by
  rw [aggregationRule_apply, mul_one, mul_one, Finset.Icc_self, Finset.sum_singleton,
    branchDegreeCost_three_eq_sum, branchVertices_one (n₁ := 3) (m := 3) (by decide) (by decide),
    show (⟨3 - 1, by omega⟩ : Fin 3) = 2 from rfl, Finset.sum_singleton,
    show Finset.univ.filter (fun i : Fin 3 ↦ i < 2) = {0, 1} by decide, Finset.sum_pair
      (by decide), show Finset.univ.filter (fun i : Fin 3 ↦ i < 0) = ∅ by decide,
    show Finset.univ.filter (fun i : Fin 3 ↦ i < 1) = {0} by decide, Finset.sum_empty,
    Finset.sum_singleton, zero_add]
  simp [negDissim3]
private lemma branchPermutations_three_one :
    branchPermutations 3 1 = ([[0], [1], [2]] : List (List (Fin 3))) := by
  rw [branchPermutations_succ, branchPermutations_zero]; decide
private lemma filter_three_one_eq (q : List (Fin 3) → Bool) {b₀ b₁ b₂ : Bool}
    (h₀ : q [0] = b₀) (h₁ : q [1] = b₁) (h₂ : q [2] = b₂) :
    ([[0], [1], [2]] : List (List (Fin 3))).filter q =
      (if b₀ then [[0]] else []) ++ (if b₁ then [[1]] else []) ++
        (if b₂ then [[2]] else []) := by
  simp only [List.filter_cons, List.filter_nil, h₀, h₁, h₂]
  cases b₀ <;> cases b₁ <;> cases b₂ <;> rfl

/-- Counterexample 1b (see `README.md`, Formalization Notes): even under uninformed initialization
`C₀ = ⊤` (L942), omitting `IsNonnegDissimilarity Z` from Theorem 2 (L900–914) fails on
`n₁ = n₂ = 3, k = 1`, where `ehgm Z 1 ⊤` returns cost `1` despite global minimum `-8`. -/
theorem ehgm_negative_dissimilarity_top_counterexample :
    ∃ (Z : DissimilarityFamily 3 3) (σStar : Fin 3 ↪ Fin 3) (XAlt : Matrix (Fin 3) (Fin 3) ℝ),
      ¬ IsNonnegDissimilarity Z ∧ (assignmentMatrixSet 3 3).Nonempty ∧
        XAlt ∈ assignmentMatrixSet 3 3 ∧ ehgm Z 1 ⊤ = (some σStar, (1 : WithTop ℝ)) ∧
        hypergraphObjective Z (embeddingToMatrix σStar) = 1 ∧ hypergraphObjective Z XAlt = -8 ∧
        hypergraphObjective Z XAlt < hypergraphObjective Z (embeddingToMatrix σStar) := by
  have hneZ : ¬ IsNonnegDissimilarity negDissim3 := fun h ↦ by
    have h0 := isNonnegDissimilarity_iff.mp h 3 ![0, 1, 2] ![2, 0, 1]
    norm_num [negDissim3] at h0
  have hQ0 : enqueue negDissim3 1 (le_refl 3) 0 [] 0 ⊤ = [[0], [1], [2]] := by
    rw [enqueue_def, branchBlockSize_one_of_dvd (by decide) (by decide),
      branchPermutations_three_one]
    refine filter_three_one_eq _ (b₀ := true) (b₁ := true) (b₂ := true) ?_ ?_ ?_ <;>
      · simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by decide, by rw [← WithTop.coe_add]; exact WithTop.coe_lt_top _⟩
  have hQ1_0 : enqueue negDissim3 1 (le_refl 3) 1 [0] 1 ⊤ = [[1], [2]] := by
    rw [enqueue_def, branchBlockSize_one_of_dvd (by decide) (by decide),
      branchPermutations_three_one]
    refine filter_three_one_eq _ (b₀ := false) (b₁ := true) (b₂ := true) ?_ ?_ ?_
    · rw [Bool.and_eq_false_iff]; exact Or.inl (by decide)
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by decide, by rw [← WithTop.coe_add]; exact WithTop.coe_lt_top _⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by decide, by rw [← WithTop.coe_add]; exact WithTop.coe_lt_top _⟩
  have hQ2_01 : enqueue negDissim3 1 (le_refl 3) 2 [0, 1] 3 ⊤ = [[2]] := by
    rw [enqueue_def, branchBlockSize_one_of_dvd (by decide) (by decide),
      branchPermutations_three_one]
    refine filter_three_one_eq _ (b₀ := false) (b₁ := false) (b₂ := true) ?_ ?_ ?_
    · rw [Bool.and_eq_false_iff]; exact Or.inl (by decide)
    · rw [Bool.and_eq_false_iff]; exact Or.inl (by decide)
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by decide, by rw [← WithTop.coe_add]; exact WithTop.coe_lt_top _⟩
  have hQ2_02 : enqueue negDissim3 1 (le_refl 3) 2 [0, 2] 1 (3 : WithTop ℝ) = [[1]] := by
    rw [enqueue_def, branchBlockSize_one_of_dvd (by decide) (by decide),
      branchPermutations_three_one]
    refine filter_three_one_eq _ (b₀ := false) (b₁ := true) (b₂ := false) ?_ ?_ ?_
    · rw [Bool.and_eq_false_iff]; exact Or.inl (by decide)
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨by decide, ?_⟩
      rw [show (2 + 1 : ℕ) = 3 from rfl, negDissim3_sel3]; norm_cast; norm_num
    · rw [Bool.and_eq_false_iff]; exact Or.inl (by decide)
  have hQ1_1 : enqueue negDissim3 1 (le_refl 3) 1 [1] 2 (1 : WithTop ℝ) = [] := by
    rw [List.eq_nil_iff_forall_not_mem]; intro κ hκ
    rcases (mem_enqueue_iff _ _ _ _ _ _ _ _).mp hκ with ⟨_, _, _, hlt⟩
    rw [negDissim3_sel2] at hlt; split_ifs at hlt <;> norm_cast at hlt
  have hQ1_2 : enqueue negDissim3 1 (le_refl 3) 1 [2] 0 (1 : WithTop ℝ) = [] := by
    rw [enqueue_def, branchBlockSize_one_of_dvd (by decide) (by decide),
      branchPermutations_three_one]
    refine filter_three_one_eq _ (b₀ := false) (b₁ := false) (b₂ := false) ?_ ?_ ?_
    · rw [Bool.and_eq_false_iff]; right; rw [decide_eq_false_iff_not]
      rw [show (1 + 1 : ℕ) = 2 from rfl, negDissim3_sel2,
        show prefixFun (le_refl 3) ([2] ++ [0]) 1 = 0 by simp [prefixFun_apply]]
      simp
    · rw [Bool.and_eq_false_iff]; right; rw [decide_eq_false_iff_not]
      rw [show (1 + 1 : ℕ) = 2 from rfl, negDissim3_sel2,
        show prefixFun (le_refl 3) ([2] ++ [1]) 1 = 1 by simp [prefixFun_apply]]
      simp
    · rw [Bool.and_eq_false_iff]; exact Or.inl (by decide)
  let σ012 : Fin 3 ↪ Fin 3 := prefixToEmbedding ([0, 1, 2] : List (Fin 3)) rfl (by decide)
  let σ021 : Fin 3 ↪ Fin 3 := prefixToEmbedding ([0, 2, 1] : List (Fin 3)) rfl (by decide)
  have h_01 : visit negDissim3 1 (le_refl 3) 2 [0, 1] 3 (none, ⊤) 1 =
      (some σ012, (3 : WithTop ℝ)) := by
    rw [visit_succ, hQ2_01, List.foldl_cons, List.foldl_nil]; dsimp only
    simp only [List.cons_append, List.nil_append, show (2 + 1 : ℕ) = 3 from rfl,
      negDissim3_sel3, negDissim3_agg3, add_zero]
    rw [show ![prefixFun (le_refl 3) [0, 1, 2] 0, prefixFun (le_refl 3) [0, 1, 2] 1,
        prefixFun (le_refl 3) [0, 1, 2] 2] = ![0, 1, 2] by
        ext i; fin_cases i <;> simp [prefixFun_apply]]
    simp only [show ¬((![0, 1, 2] : Fin 3 → Fin 3) = ![2, 0, 1]) by decide, ↓reduceIte,
      add_zero, visit_zero]
    simp [show ([0, 1, 2] : List (Fin 3)).Nodup by decide, le_top]; rfl
  have h_02 : visit negDissim3 1 (le_refl 3) 2 [0, 2] 1 (some σ012, (3 : WithTop ℝ)) 1 =
      (some σ021, (1 : WithTop ℝ)) := by
    rw [visit_succ, hQ2_02, List.foldl_cons, List.foldl_nil]; dsimp only
    simp only [List.cons_append, List.nil_append, show (2 + 1 : ℕ) = 3 from rfl,
      negDissim3_sel3, negDissim3_agg3, add_zero]
    rw [show ![prefixFun (le_refl 3) [0, 2, 1] 0, prefixFun (le_refl 3) [0, 2, 1] 1,
        prefixFun (le_refl 3) [0, 2, 1] 2] = ![0, 2, 1] by
        ext i; fin_cases i <;> simp [prefixFun_apply]]
    simp only [show ¬((![0, 2, 1] : Fin 3 → Fin 3) = ![2, 0, 1]) by decide, ↓reduceIte,
      add_zero, visit_zero]
    simp only [show ([0, 2, 1] : List (Fin 3)).length = 3 by rfl,
      show ([0, 2, 1] : List (Fin 3)).Nodup by decide, and_self, ↓reduceDIte,
      show ((1 : ℝ) : WithTop ℝ) ≤ (3 : WithTop ℝ) by norm_cast; norm_num, ↓reduceIte]
    rfl
  have h_0 : visit negDissim3 1 (le_refl 3) 1 [0] 1 (none, ⊤) 2 =
      (some σ021, (1 : WithTop ℝ)) := by
    rw [visit_succ, hQ1_0, List.foldl_cons, List.foldl_cons, List.foldl_nil]; dsimp only
    simp only [List.cons_append, List.nil_append, show (1 + 1 : ℕ) = 2 from rfl,
      aggregationRule_of_le_two negDissim3 1 (m := 2) (by decide), add_zero]
    rw [show selectionRule negDissim3 1 2 (prefixFun (le_refl 3) [0, 1]) = 2 by
        rw [negDissim3_sel2]; simp [prefixFun_apply],
      show selectionRule negDissim3 1 2 (prefixFun (le_refl 3) [0, 2]) = 0 by
        rw [negDissim3_sel2]; simp [prefixFun_apply],
      show (1 + 2 : ℝ) = 3 by norm_num, add_zero, h_01, h_02]
  have h_1 : visit negDissim3 1 (le_refl 3) 1 [1] 2 (some σ021, (1 : WithTop ℝ)) 2 =
      (some σ021, (1 : WithTop ℝ)) := by
    rw [visit_succ]; dsimp only; rw [hQ1_1, List.foldl_nil]
  have h_2 : visit negDissim3 1 (le_refl 3) 1 [2] 0 (some σ021, (1 : WithTop ℝ)) 2 =
      (some σ021, (1 : WithTop ℝ)) := by
    rw [visit_succ]; dsimp only; rw [hQ1_2, List.foldl_nil]
  have hehgm : ehgm negDissim3 1 ⊤ = (some σ021, (1 : WithTop ℝ)) := by
    rw [ehgm_eq_visit (by decide : 0 < 1) (le_refl 3), branchCount_one, visit_succ, hQ0,
      List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil]; dsimp only
    simp only [List.nil_append, show (0 + 1 : ℕ) = 1 from rfl,
      aggregationRule_of_le_two negDissim3 1 (m := 1) (by decide), zero_add, add_zero]
    rw [show selectionRule negDissim3 1 1 (prefixFun (le_refl 3) [0]) = 1 by
        rw [negDissim3_sel1]; simp [prefixFun_apply],
      show selectionRule negDissim3 1 1 (prefixFun (le_refl 3) [1]) = 2 by
        rw [negDissim3_sel1]; simp [prefixFun_apply],
      show selectionRule negDissim3 1 1 (prefixFun (le_refl 3) [2]) = 0 by
        rw [negDissim3_sel1]; simp [prefixFun_apply],
      h_0, h_1, h_2]
  have hobj_021 : hypergraphObjective negDissim3 (embeddingToMatrix σ021) = 1 :=
    WithTop.coe_inj.mp (((congrArg Prod.snd hehgm).symm.trans ((ehgm_sound (by decide : 0 < 1)
      (le_refl 3) negDissim3 ⊤).2.2 σ021 (congrArg Prod.fst hehgm))).symm)
  let σAlt : Fin 3 ↪ Fin 3 := prefixToEmbedding ([2, 0, 1] : List (Fin 3)) rfl (by decide)
  have hobj_alt : hypergraphObjective negDissim3 (embeddingToMatrix σAlt) = -8 := by
    rw [← branchPartialCost_branchCount (by decide : 0 < 1) negDissim3 σAlt, branchCount_one,
      branchPartialCost_apply, show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide), Finset.Icc_self,
      Finset.sum_singleton, negDissim3_sel1, negDissim3_sel2, negDissim3_sel3, negDissim3_agg3]
    simp [σAlt]; norm_num
  exact ⟨negDissim3, σ021, embeddingToMatrix σAlt, hneZ, assignmentMatrixSet_nonempty_iff.mpr
    (le_refl 3), mem_assignmentMatrixSet_iff.mpr (isAssignmentMatrix_embeddingToMatrix σAlt),
    hehgm, hobj_021, hobj_alt, by linarith⟩

/-- When `0 < k`, `0 < n₁ ≤ n₂`, `branchCount n₁ k ≤ 2`, `IsNonnegDissimilarity Z`, and `C₀`
is at most the minimum objective, strict `< C*` pruning yields `ehgm Z k C₀ = (none, C₀)`. -/
theorem ehgm_eq_none_of_le_minObj {n₁ n₂ k : ℕ} (hk : 0 < k) (hn1 : 0 < n₁) (hn : n₁ ≤ n₂)
    (hM : branchCount n₁ k ≤ 2) {Z : DissimilarityFamily n₁ n₂} (_hZ : IsNonnegDissimilarity Z)
    {C₀ : WithTop ℝ}
    (hC₀ : ∀ X ∈ assignmentMatrixSet n₁ n₂, C₀ ≤ (hypergraphObjective Z X : WithTop ℝ)) :
    ehgm Z k C₀ = (none, C₀) := by
  have hremPos : 0 < branchCount n₁ k := branchCount_pos hn1 hk
  have hinv : ∀ (r m : ℕ) (acc : List (Fin n₂)) (Ctilde : ℝ), m + (r + 1) = branchCount n₁ k →
      acc.length = assignedPrefixLen n₁ k m → acc.Nodup →
      Ctilde = branchPartialCost Z k m (prefixFun hn acc) →
      visit Z k hn m acc Ctilde (none, C₀) (r + 1) = (none, C₀) := by
    intro r; induction r with
    | zero =>
      intro m acc Ctilde hm hlen hn' hC; rw [visit_succ]
      suffices enqueue Z k hn m acc Ctilde C₀ = [] by rw [this, List.foldl_nil]
      rw [List.eq_nil_iff_forall_not_mem]; intro κ hκ
      rcases (mem_enqueue_iff Z k hn m acc Ctilde C₀ κ).mp hκ with ⟨hκl, hκn, hκd, hlt⟩
      rcases extend_prefix_invariants Z k hn hlen hn' hC hκl hκn hκd with ⟨hl1, hn1', hC1⟩
      have hl' : (acc ++ κ).length = n₁ := by
        rw [hl1, show m + 1 = branchCount n₁ k by omega, assignedPrefixLen_branchCount hk]
      let σ := prefixToEmbedding (acc ++ κ) hl' hn1'
      rw [← WithTop.coe_add, ← add_zero (Ctilde + _), ← aggregationRule_of_le_two Z k
        (m := m + 1) (by omega) (prefixFun hn (acc ++ κ)), hC1,
        prefixFun_eq_prefixToEmbedding hn _ hl' hn1', show m + 1 = branchCount n₁ k by omega,
        branchPartialCost_branchCount hk Z σ] at hlt
      exact not_lt_of_ge (hC₀ _ (mem_assignmentMatrixSet_iff.mpr
        (isAssignmentMatrix_embeddingToMatrix σ))) hlt
    | succ r ih =>
      intro m acc Ctilde hm hlen hn' hC; rw [visit_succ]
      refine foldl_ind (P := fun b ↦ b = (none, C₀)) rfl fun s κ hs hκ ↦ ?_; subst hs
      rcases (mem_enqueue_iff _ _ _ _ _ _ _ _).mp hκ with ⟨hκl, hκn, hκd, _⟩
      have ex := extend_prefix_invariants Z k hn hlen hn' hC hκl hκn hκd
      exact ih (m + 1) _ _ (by omega) ex.1 ex.2.1 ex.2.2
  rw [ehgm_eq_visit hk hn, ← Nat.sub_add_cancel hremPos]
  exact hinv (branchCount n₁ k - 1) 0 [] 0 (by omega) (by simp) List.nodup_nil (by simp)

/-- Counterexample 2 (see `README.md`, Formalization Notes): when `C₀` equals the global minimum
(allowed at line 555), strict `< C*` pruning in `enqueue` (line 651) returns `(none, C₀)` for
`n₁ = n₂ = k = 1` and `n₁ = n₂ = k = 2`. -/
theorem ehgm_tight_upper_bound_counterexample :
    (∃ (Z₁ : DissimilarityFamily 1 1) (X₁ : Matrix (Fin 1) (Fin 1) ℝ),
      IsNonnegDissimilarity Z₁ ∧ X₁ ∈ assignmentMatrixSet 1 1 ∧
        (∀ X ∈ assignmentMatrixSet 1 1, (1 : ℝ) ≤ hypergraphObjective Z₁ X) ∧
        hypergraphObjective Z₁ X₁ = 1 ∧ ehgm Z₁ 1 (1 : WithTop ℝ) = (none, (1 : WithTop ℝ))) ∧
      (∃ (Z₂ : DissimilarityFamily 2 2) (X₂ : Matrix (Fin 2) (Fin 2) ℝ),
        IsNonnegDissimilarity Z₂ ∧ X₂ ∈ assignmentMatrixSet 2 2 ∧
          (∀ X ∈ assignmentMatrixSet 2 2, (3 : ℝ) ≤ hypergraphObjective Z₂ X) ∧
          hypergraphObjective Z₂ X₂ = 3 ∧
          ehgm Z₂ 2 (3 : WithTop ℝ) = (none, (3 : WithTop ℝ))) := by
  have htight : ∀ {n : ℕ}, 0 < n → ∀ k, 0 < k → branchCount n k ≤ 2 → ∀ c : ℝ,
      (∀ σ : Fin n ↪ Fin n,
        hypergraphObjective (fun _ _ _ ↦ (1 : ℝ)) (embeddingToMatrix σ) = c) →
      ∃ (Z : DissimilarityFamily n n) (X : Matrix (Fin n) (Fin n) ℝ),
        IsNonnegDissimilarity Z ∧ X ∈ assignmentMatrixSet n n ∧
          (∀ X' ∈ assignmentMatrixSet n n, c ≤ hypergraphObjective Z X') ∧
          hypergraphObjective Z X = c ∧ ehgm Z k (c : WithTop ℝ) = (none, (c : WithTop ℝ)) := by
    intro n hn k hk hM c hc; let Z : DissimilarityFamily n n := fun _ _ _ ↦ 1
    have hZ : IsNonnegDissimilarity Z := isNonnegDissimilarity_iff.mpr fun _ _ _ ↦ zero_le_one
    have hobj : ∀ X ∈ assignmentMatrixSet n n, hypergraphObjective Z X = c := fun X hX ↦ by
      rw [← embeddingToMatrix_matrixToEmbedding (mem_assignmentMatrixSet_iff.mp hX)]; exact hc _
    let σ := Fin.castLEEmb (le_refl n)
    have hmem := mem_assignmentMatrixSet_iff.mpr (isAssignmentMatrix_embeddingToMatrix σ)
    exact ⟨Z, embeddingToMatrix σ, hZ, hmem, fun X hX ↦ (hobj X hX).ge, hobj _ hmem,
      ehgm_eq_none_of_le_minObj hk hn (le_refl n) hM hZ (fun X hX ↦ by rw [hobj X hX])⟩
  refine ⟨?_, ?_⟩
  · simpa using htight (n := 1) (by decide) 1 (by decide) (by rw [branchCount_one]; decide) 1
      const_one_obj_1
  · simpa using htight (n := 2) (by decide) 2 (by decide)
      (by rw [branchCount_self (by decide)]; decide) 3 const_one_obj_2

/-- Literal Algorithm 2 (`Visit`, L594–637) including the pre-increment `m += 1` (L604) before
evaluating `H_m` (L605) and branching on `m < M` / `m = M` (L618, L623). -/
noncomputable def literalVisit {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k : ℕ) (hn : n₁ ≤ n₂)
    (M m : ℕ) (acc : List (Fin n₂)) (Ctilde : ℝ)
    (best : Option (Fin n₁ ↪ Fin n₂) × WithTop ℝ) : ℕ → Option (Fin n₁ ↪ Fin n₂) × WithTop ℝ
  | 0 => best
  | fuel + 1 => (enqueue Z k hn (m - 1) acc Ctilde best.2).foldl (fun curBest κ ↦
      let acc' := acc ++ κ; let φ' := prefixFun hn acc'; let m' := m + 1
      let Ctilde' := Ctilde + selectionRule Z k m' φ' +
        if 3 ≤ m' then aggregationRule Z k m' φ' else 0
      if m' < M then literalVisit Z k hn M m' acc' Ctilde' curBest fuel else if m' = M then
        if h : acc'.length = n₁ ∧ acc'.Nodup then @ite _ ((Ctilde' : WithTop ℝ) ≤ curBest.2)
          (Classical.propDecidable _) (some (prefixToEmbedding acc' h.1 h.2),
          (Ctilde' : WithTop ℝ)) curBest else curBest else curBest) best
@[simp] theorem literalVisit_zero {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k : ℕ)
    (hn : n₁ ≤ n₂) (M m : ℕ) (acc : List (Fin n₂)) (Ctilde : ℝ)
    (best : Option (Fin n₁ ↪ Fin n₂) × WithTop ℝ) :
    literalVisit Z k hn M m acc Ctilde best 0 = best := by rfl
theorem literalVisit_succ {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k : ℕ) (hn : n₁ ≤ n₂)
    (M m : ℕ) (acc : List (Fin n₂)) (Ctilde : ℝ) (best : Option (Fin n₁ ↪ Fin n₂) × WithTop ℝ)
    (fuel : ℕ) : literalVisit Z k hn M m acc Ctilde best (fuel + 1) =
      (enqueue Z k hn (m - 1) acc Ctilde best.2).foldl (fun curBest κ ↦
        let acc' := acc ++ κ; let φ' := prefixFun hn acc'; let m' := m + 1
        let Ctilde' := Ctilde + selectionRule Z k m' φ' +
          if 3 ≤ m' then aggregationRule Z k m' φ' else 0
        if m' < M then literalVisit Z k hn M m' acc' Ctilde' curBest fuel else if m' = M then
          if h : acc'.length = n₁ ∧ acc'.Nodup then @ite _ ((Ctilde' : WithTop ℝ) ≤ curBest.2)
            (Classical.propDecidable _) (some (prefixToEmbedding acc' h.1 h.2),
            (Ctilde' : WithTop ℝ)) curBest else curBest else curBest) best := by rfl
/-- Literal Algorithm 1 (`EHGM`, L561–591) calling `literalVisit` at `m = 2`. -/
noncomputable def literalEhgm {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k : ℕ)
    (C₀ : WithTop ℝ) : Option (Fin n₁ ↪ Fin n₂) × WithTop ℝ := if _hk : 0 < k then
  if hn : n₁ ≤ n₂ then let M := branchCount n₁ k; (enqueue Z k hn 0 [] 0 C₀).foldl
    (fun curBest κ ↦ literalVisit Z k hn M 2 κ (selectionRule1 Z k (prefixFun hn κ))
      curBest M) (none, C₀) else (none, C₀) else (none, C₀)
theorem literalEhgm_def {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k : ℕ) (C₀ : WithTop ℝ) :
    literalEhgm Z k C₀ = if _hk : 0 < k then if hn : n₁ ≤ n₂ then let M := branchCount n₁ k
      (enqueue Z k hn 0 [] 0 C₀).foldl (fun curBest κ ↦ literalVisit Z k hn M 2 κ
        (selectionRule1 Z k (prefixFun hn κ)) curBest M) (none, C₀) else (none, C₀) else
      (none, C₀) := by rfl
/-- When `M ≤ m`, `m' = m + 1 > M` in `literalVisit` skips both branches, leaving `best`. -/
theorem literalVisit_eq_of_le {n₁ n₂ : ℕ} (Z : DissimilarityFamily n₁ n₂) (k : ℕ) (hn : n₁ ≤ n₂)
    {M m : ℕ} (hm : M ≤ m) (acc : List (Fin n₂)) (Ctilde : ℝ)
    (best : Option (Fin n₁ ↪ Fin n₂) × WithTop ℝ) (fuel : ℕ) :
    literalVisit Z k hn M m acc Ctilde best fuel = best := by
  cases fuel with | zero => rfl | succ fuel =>
    rw [literalVisit_succ]; refine foldl_ind (P := fun b ↦ b = best) rfl fun s _ hs _ ↦ ?_
    subst hs; simp [show ¬ m + 1 < M by omega, show m + 1 ≠ M by omega]

/-- Counterexample 3 (see `README.md`, Formalization Notes): on `M = 2` (`n₁ = n₂ = 2`, `k = 1`)
with positive dissimilarity, the literal `m += 1` pre-increment (L604) reaches `m' = 3 > M`,
returning `literalEhgm Z 1 ⊤ = (none, ⊤)`, whereas repaired `ehgm Z 1 ⊤` returns the optimum. -/
theorem literal_visit_preincrement_skips_leaf_counterexample :
    ∃ (Z : DissimilarityFamily 2 2) (σStar : Fin 2 ↪ Fin 2),
      IsNonnegDissimilarity Z ∧ branchCount 2 1 = 2 ∧
        (assignmentMatrixSet 2 2).Nonempty ∧ literalEhgm Z 1 ⊤ = (none, ⊤) ∧
        ehgm Z 1 ⊤ = (some σStar, (3 : WithTop ℝ)) ∧ ∀ X ∈ assignmentMatrixSet 2 2,
          hypergraphObjective Z (embeddingToMatrix σStar) ≤ hypergraphObjective Z X := by
  let Z : DissimilarityFamily 2 2 := fun _ _ _ ↦ 1
  have hZ : IsNonnegDissimilarity Z := isNonnegDissimilarity_iff.mpr fun _ _ _ ↦ zero_le_one
  have hlit : literalEhgm Z 1 ⊤ = (none, ⊤) := by
    rw [literalEhgm_def, branchCount_one]; simp only [zero_lt_one, le_refl, ↓reduceDIte]
    exact foldl_ind (P := fun b ↦ b = (none, ⊤)) rfl fun s κ hs _ ↦
      hs ▸ literalVisit_eq_of_le Z 1 (le_refl 2) (le_refl 2) _ _ _ _
  rcases ehgm_converges_to_global_optimum (by decide : 0 < 1) (le_refl 2) hZ with
    ⟨σStar, cStar, heq, _, hc, hmin⟩
  rw [const_one_obj_2 σStar] at hc; rw [hc] at heq
  exact ⟨Z, σStar, hZ, branchCount_one 2, assignmentMatrixSet_nonempty_iff.mpr (le_refl 2),
    hlit, heq, hmin⟩
end ErrataCounterexamples

end Papers.arxiv_2104_10003
