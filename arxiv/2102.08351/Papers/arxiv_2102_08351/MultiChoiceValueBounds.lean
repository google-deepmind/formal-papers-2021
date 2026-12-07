module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jongeun Kim, Sven Leyffer, Prasanna
   Balaprakash, "Learning Symbolic Expressions: Mixed-Integer Formulations, Cuts, and
   Heuristics", arXiv:2102.08351 (v2), https://arxiv.org/abs/2102.08351. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_08351.ValueConstraints

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Choice Variable Bounds, Lemma 2.3 (`lem:valuedef`), and Full MINLP Feasibility

Formalizes Section 2.4.2 (`(8a)--(8b)`, `\label{lem:valuedef}`), Section 2.5 (Summary), and
Appendix A.2 (`(19a)--(19d)`) of `arXiv:2102.08351v2`:

- **Improved vs. Cozad value bounds**: `SatisfiesImprovedVarBounds` (`(8a)--(8b)`),
  `SatisfiesVarDisjunction` (lines 728--748), literal `(19a)--(19d)` refutation
  `literalCozadVarBounds_refutes_lemma23`, repaired `SatisfiesCozadVarBounds`
  (`1 - y_n^{none} = opSum y n O`), binary exactness (`varBounds_binary_set_eq`,
  `varBounds_binary_box_set_eq`), strict continuous-relaxation tightening
  (`varBounds_ssubset_cozadVarBounds_relax`), and `d = 0` sharpness
  (`varBounds_relax_eq_of_d_zero`).
- **Full MINLP feasible sets**: `SatisfiesLiteralImprovedMINLP` and `SatisfiesImprovedMINLP`
  (Section 2.5 Summary, with symmetry breaking `(13)` at the first data point `0`).

## Main declarations

- `Papers.«arxiv-2102.08351».SatisfiesImprovedVarBounds`,
  `Papers.«arxiv-2102.08351».SatisfiesLiteralCozadVarBounds`,
  `Papers.«arxiv-2102.08351».SatisfiesCozadVarBounds`,
  `Papers.«arxiv-2102.08351».SatisfiesVarDisjunction`,
  `Papers.«arxiv-2102.08351».satisfiesImprovedVarBounds_iff_disjunction_of_binary`.
- `Papers.«arxiv-2102.08351».literalCozadVarBounds_refutes_lemma23`,
  `Papers.«arxiv-2102.08351».improvedVarBounds_imp_cozadVarBounds`,
  `Papers.«arxiv-2102.08351».varBounds_binary_set_eq`,
  `Papers.«arxiv-2102.08351».varBounds_binary_box_set_eq`,
  `Papers.«arxiv-2102.08351».varBounds_relax_subset`,
  `Papers.«arxiv-2102.08351».varBounds_ssubset_cozadVarBounds_relax`,
  `Papers.«arxiv-2102.08351».varBounds_relax_eq_of_d_zero`.
- `Papers.«arxiv-2102.08351».SatisfiesLiteralImprovedMINLP`,
  `Papers.«arxiv-2102.08351».SatisfiesImprovedMINLP`.

## Source correspondence

Corresponds to `main.tex`:
- Section 2.4.2 (`(8a)--(8b)`, `\label{lem:valuedef}`), Section 2.5 (Summary),
  and Appendix A.2 (`(19a)--(19d)`).

## Formalization notes

- **Appendix A.2 `(19a)--(19b)` (`eqn:noneub`--`eqn:nonelb`) and Lemma 2.3 (`lem:valuedef`)**:
  Appendix A.2 prints `(1 - ∑_{o ∈ O} y_n^o)` instead of `(1 - y_n^{none}) = ∑_{o ∈ O} y_n^o`,
  which forces `v_{i,n} = 0` on active nodes and refutes `(eqn:valuedef1)`
  (`literalCozadVarBounds_refutes_lemma23`). Repairing `(19a)--(19b)` to `∑_{o ∈ O} y_n^o`
  restores Lemma 2.3 (`varBounds_binary_box_set_eq`), with strict relaxation tightening requiring
  `vLo ≤ 0 < vUp`, standing data box bounds, and at least one interior entry
  `x_{i₀, j₀} ∈ (vLo, vUp)` (`varBounds_relax_eq_of_d_zero` when `d = 0`).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2102_08351

/-! ### Improved vs. Cozad value bounds `(8a)--(8b)` vs. `(19a)--(19d)` and Lemma 2.3 -/

section VarBoundsAndLemma23

variable {nData d : ℕ}

/-- Improved variable/no-assignment upper and lower bounds `(8a)--(8b)` (`eqn:varub`,
`eqn:varlb`). Here `opSum y n (binSet P ∪ unSet P) + y n .cst` equals
`∑_{o ∈ B ∪ U ∪ {cst}} y_n^o`. -/
def SatisfiesImprovedVarBounds (N : FullHeapTree) (P : Finset (ExprOp d))
    (x : Fin nData → Fin d → ℝ) (vLo vUp : ℝ)
    (y : AssignMap d) (v : Fin nData → ℕ → ℝ) : Prop :=
  ∀ i : Fin nData, ∀ n ∈ N.nodes,
    v i n ≤ (∑ j : Fin d, x i j * y n (.var j)) +
      vUp * (opSum y n (ExprOp.binSet P ∪ ExprOp.unSet P) + y n .cst) ∧
    (∑ j : Fin d, x i j * y n (.var j)) +
      vLo * (opSum y n (ExprOp.binSet P ∪ ExprOp.unSet P) + y n .cst) ≤ v i n

lemma satisfiesImprovedVarBounds_iff {N : FullHeapTree} {P : Finset (ExprOp d)}
    {x : Fin nData → Fin d → ℝ} {vLo vUp : ℝ} {y : AssignMap d} {v : Fin nData → ℕ → ℝ} :
    SatisfiesImprovedVarBounds N P x vLo vUp y v ↔
      ∀ i : Fin nData, ∀ n ∈ N.nodes,
        v i n ≤ (∑ j : Fin d, x i j * y n (.var j)) +
          vUp * (opSum y n (ExprOp.binSet P ∪ ExprOp.unSet P) + y n .cst) ∧
        (∑ j : Fin d, x i j * y n (.var j)) +
          vLo * (opSum y n (ExprOp.binSet P ∪ ExprOp.unSet P) + y n .cst) ≤ v i n := Iff.rfl

/-- Literal printed Appendix A.2 `(19a)--(19d)` (`eqn:noneub`--`eqn:indeplb`), which writes
`1 - opSum y n (opSet P)` instead of `1 - y_n^{none} = opSum y n (opSet P)` in `(19a)--(19b)`. -/
def SatisfiesLiteralCozadVarBounds (N : FullHeapTree) (P : Finset (ExprOp d))
    (x : Fin nData → Fin d → ℝ) (vLo vUp : ℝ)
    (y : AssignMap d) (v : Fin nData → ℕ → ℝ) : Prop :=
  ∀ i : Fin nData, ∀ n ∈ N.nodes,
    v i n ≤ vUp * (1 - opSum y n (ExprOp.opSet P)) ∧
    vLo * (1 - opSum y n (ExprOp.opSet P)) ≤ v i n ∧
    (∀ j : Fin d, v i n ≤ x i j * y n (.var j) + vUp * (1 - y n (.var j))) ∧
    (∀ j : Fin d, x i j * y n (.var j) + vLo * (1 - y n (.var j)) ≤ v i n)

/-- Repaired Cozad--Sahinidis (2018) disjoint no-assignment and independent-variable constraints
`(19a)'--(19d)` using `1 - y_n^{none} = opSum y n (ExprOp.opSet P)` in `(19a)'--(19b)'`, matching
the Section 2.4.2 disjunction (lines 736--740) and the proof of Lemma 2.3 (lines 801--804). -/
def SatisfiesCozadVarBounds (N : FullHeapTree) (P : Finset (ExprOp d))
    (x : Fin nData → Fin d → ℝ) (vLo vUp : ℝ)
    (y : AssignMap d) (v : Fin nData → ℕ → ℝ) : Prop :=
  ∀ i : Fin nData, ∀ n ∈ N.nodes,
    v i n ≤ vUp * opSum y n (ExprOp.opSet P) ∧
    vLo * opSum y n (ExprOp.opSet P) ≤ v i n ∧
    (∀ j : Fin d, v i n ≤ x i j * y n (.var j) + vUp * (1 - y n (.var j))) ∧
    (∀ j : Fin d, x i j * y n (.var j) + vLo * (1 - y n (.var j)) ≤ v i n)

lemma satisfiesCozadVarBounds_iff {N : FullHeapTree} {P : Finset (ExprOp d)}
    {x : Fin nData → Fin d → ℝ} {vLo vUp : ℝ} {y : AssignMap d} {v : Fin nData → ℕ → ℝ} :
    SatisfiesCozadVarBounds N P x vLo vUp y v ↔
      ∀ i : Fin nData, ∀ n ∈ N.nodes,
        v i n ≤ vUp * opSum y n (ExprOp.opSet P) ∧
        vLo * opSum y n (ExprOp.opSet P) ≤ v i n ∧
        (∀ j : Fin d, v i n ≤ x i j * y n (.var j) + vUp * (1 - y n (.var j))) ∧
        (∀ j : Fin d, x i j * y n (.var j) + vLo * (1 - y n (.var j)) ≤ v i n) := Iff.rfl

/-- Three-branch disjunctive specification from Section 2.4.2 (lines 728--748). -/
def SatisfiesVarDisjunction (N : FullHeapTree) (P : Finset (ExprOp d))
    (x : Fin nData → Fin d → ℝ) (vLo vUp : ℝ)
    (y : AssignMap d) (v : Fin nData → ℕ → ℝ) : Prop :=
  ∀ n ∈ N.nodes,
    (∃ j : Fin d, y n (.var j) = 1 ∧ ∀ i : Fin nData, v i n = x i j) ∨
    (opSum y n (ExprOp.opSet P) = 0 ∧ ∀ i : Fin nData, v i n = 0) ∨
    (opSum y n (ExprOp.binSet P ∪ ExprOp.unSet P) + y n .cst = 1 ∧
      ∀ i : Fin nData, vLo ≤ v i n ∧ v i n ≤ vUp)

/-- **Source erratum counterexample for literal `(19a)--(19b)` (`eqn:noneub`--`eqn:nonelb`)**:
on `N = completeTree 0`, `d = 1`, `nData = 1`, `x = ![![2]]`, `vLo = -10`, `vUp = 10`, assigning
`y 1 (.var 0) = 1` and `v 0 1 = 2` lies in `F_B` and satisfies `(8a)--(8b)`, yet violates literal
`(19a)` (`2 ≤ 10 * (1 - 1) = 0`). -/
theorem literalCozadVarBounds_refutes_lemma23 :
    let N := FullHeapTree.completeTree 0
    let P : Finset (ExprOp 1) := ∅
    let x : Fin 1 → Fin 1 → ℝ := ![![2]]
    let y : AssignMap 1 := fun n o ↦ if n = 1 ∧ o = .var 0 then 1 else 0
    let v : Fin 1 → ℕ → ℝ := fun _ n ↦ if n = 1 then 2 else 0
    IsValidBinaryY N P y ∧
    SatisfiesAtMostOneOp N P y ∧
    (∀ i : Fin 1, ∀ n ∈ N.nodes, (-10 : ℝ) ≤ v i n ∧ v i n ≤ 10) ∧
    SatisfiesImprovedVarBounds N P x (-10) 10 y v ∧
    ¬ SatisfiesLiteralCozadVarBounds N P x (-10) 10 y v := by
  intro N P x y v
  have hnodes : N.nodes = {1} := by
    ext n; simp only [N, FullHeapTree.mem_completeTree_nodes, Finset.mem_singleton]; omega
  have h1term : 1 ∈ N.terminals := by
    rw [FullHeapTree.mem_terminals, hnodes]; simp
  have hy_bin : IsValidBinaryY N P y := by
    refine ⟨fun p _ ↦ ?_, fun n o hnot ↦ ?_⟩
    · dsimp only [y]
      split_ifs <;> [exact Optimization.isBinary_one; exact Optimization.isBinary_zero]
    · dsimp only [y]; split_ifs with h
      · exfalso; rcases h with ⟨rfl, rfl⟩
        exact hnot (FullHeapTree.mem_validPairs.mpr
          (Or.inr ⟨h1term, ExprOp.mem_leafSet.mpr (ExprOp.isLeaf_var 0)⟩))
      · rfl
  have hbu : ExprOp.binSet P ∪ ExprOp.unSet P = ∅ := by ext o; simp [P]
  have hsumO1 : opSum y 1 (ExprOp.opSet P) = 1 := by
    rw [opSum_def, ExprOp.opSet_def, hbu, Finset.empty_union, Finset.sum_eq_single (ExprOp.var 0)]
    · simp [y]
    · intro o _ ho; simp [y, ho]
    · intro h; exact absurd (ExprOp.mem_leafSet.mpr (ExprOp.isLeaf_var 0)) h
  refine ⟨hy_bin, fun n hn ↦ ?_, fun i n _ ↦ ?_, fun i n hn ↦ ?_, fun hlit ↦ ?_⟩
  · rw [hnodes, Finset.mem_singleton] at hn; subst hn; rw [hsumO1]
  · dsimp only [v]; split_ifs <;> norm_num
  · rw [hnodes, Finset.mem_singleton] at hn; subst hn
    fin_cases i
    have hbu0 : opSum y 1 (ExprOp.binSet P ∪ ExprOp.unSet P) = 0 := by
      rw [opSum_def, hbu, Finset.sum_empty]
    rw [hbu0, zero_add, Fintype.sum_unique]
    dsimp only [y, v, x]; norm_num
  · have h1 := (hlit 0 1 N.one_mem).1
    rw [hsumO1] at h1
    dsimp only [v] at h1; norm_num at h1

private noncomputable def varBoundsSimplex (P : Finset (ExprOp d)) (y : AssignMap d) (n : ℕ) :
    Option (Option (Fin d)) → ℝ
  | none => 1 - opSum y n (ExprOp.opSet P)
  | some none => opSum y n (ExprOp.binSet P ∪ ExprOp.unSet P) + y n .cst
  | some (some j) => y n (.var j)

private def varBoundsActiveSet (d : ℕ) : Finset (Option (Option (Fin d))) :=
  insert none (Finset.univ.image (fun j : Fin d ↦ some (some j)))

private lemma varBoundsSimplex_sum_eq_one (P : Finset (ExprOp d)) (y : AssignMap d) (n : ℕ) :
    ∑ k : Option (Option (Fin d)), varBoundsSimplex P y n k = 1 := by
  have hleaf : opSum y n (ExprOp.leafSet d) = y n .cst + ∑ j : Fin d, y n (.var j) := by
    rw [opSum_def, ExprOp.leafSet_eq_insert, Finset.sum_insert (by simp), Finset.sum_image]
    intro a _ b _ h; exact ExprOp.var.inj h
  have hO : opSum y n (ExprOp.opSet P) =
      opSum y n (ExprOp.binSet P ∪ ExprOp.unSet P) + y n .cst +
        ∑ j : Fin d, y n (.var j) := by
    rw [opSum_bin_un_add_leaf, hleaf]; ring
  rw [Fintype.sum_option, Fintype.sum_option]
  simp only [varBoundsSimplex, hO]
  ring

private lemma varBoundsSimplex_nonneg {N : FullHeapTree} {P : Finset (ExprOp d)} {y : AssignMap d}
    (hy : IsValidRelaxY N P y) (h1 : SatisfiesAtMostOneOp N P y)
    {n : ℕ} (hn : n ∈ N.nodes) (k : Option (Option (Fin d))) :
    0 ≤ varBoundsSimplex P y n k := by
  rcases k with _ | _ | j
  · simp only [varBoundsSimplex]; linarith [h1 n hn]
  · exact add_nonneg (opSum_nonneg_of_relax hy n _) (hy.nonneg n .cst)
  · exact hy.nonneg n (.var j)

private lemma varBoundsSimplex_isSos1 {N : FullHeapTree} {P : Finset (ExprOp d)} {y : AssignMap d}
    (hy : IsValidBinaryY N P y) (h1 : SatisfiesAtMostOneOp N P y)
    {n : ℕ} (hn : n ∈ N.nodes) :
    Optimization.IsSos1 (varBoundsSimplex P y n) := by
  refine ⟨fun k ↦ ?_, varBoundsSimplex_sum_eq_one P y n⟩
  rcases k with _ | _ | j
  · by_cases hact : isActiveNode y P n
    · rw [isActiveNode_def] at hact
      simp only [varBoundsSimplex, hact, sub_self]
      exact Optimization.isBinary_zero
    · have hall0 : ∀ o ∈ ExprOp.opSet P, y n o = 0 := fun o ho ↦
        op_eq_zero_of_not_active hy h1 hn hact ho
      have h0 : opSum y n (ExprOp.opSet P) = 0 := Finset.sum_eq_zero hall0
      simp only [varBoundsSimplex, h0, sub_zero]
      exact Optimization.isBinary_one
  · have hnonneg := varBoundsSimplex_nonneg hy.isValidRelaxY h1 hn
    have hsum1 := varBoundsSimplex_sum_eq_one P y n
    by_cases hact : isActiveNode y P n
    · obtain ⟨o, ⟨hoO, hyno⟩, ho_uniq⟩ := existsUnique_op_of_active hy h1 hn hact
      have hother : ∀ o' ∈ ExprOp.opSet P, o' ≠ o → y n o' = 0 := fun o' ho' hne ↦ by
        by_contra hx0
        exact hne (ho_uniq o' ⟨ho', (hy.isBinary n o').eq_one_of_ne_zero hx0⟩)
      have hcst_or_bu : (o ∈ ExprOp.binSet P ∪ ExprOp.unSet P ∨ o = .cst) ∨
          (∃ j : Fin d, o = .var j) := by
        cases o with
        | var j => exact Or.inr ⟨j, rfl⟩
        | cst => exact Or.inl (Or.inr rfl)
        | _ => exact Or.inl (Or.inl (by
            rcases ExprOp.mem_opSet_iff.mp hoO with ⟨hp, hb | hu⟩ | hl
            · exact Finset.mem_union_left _ (ExprOp.mem_binSet.mpr ⟨hp, hb⟩)
            · exact Finset.mem_union_right _ (ExprOp.mem_unSet.mpr ⟨hp, hu⟩)
            · simp at hl))
      rcases hcst_or_bu with hbu | ⟨j, rfl⟩
      · have htot : opSum y n (ExprOp.opSet P) = 1 := hact
        have hvar0 : ∀ j : Fin d, y n (.var j) = 0 := fun j ↦
          hother (.var j) (ExprOp.mem_opSet_iff.mpr (Or.inr (ExprOp.isLeaf_var j)))
            (by rcases hbu with h | rfl
                · intro heq; rw [← heq] at h
                  rcases Finset.mem_union.mp h with hb | hu
                  · have := (ExprOp.mem_binSet.mp hb).2; simp at this
                  · have := (ExprOp.mem_unSet.mp hu).2; simp at this
                · simp)
        have hsum_rem : varBoundsSimplex P y n none = 0 := by
          dsimp only [varBoundsSimplex]; rw [htot, sub_self]
        have hval1 : varBoundsSimplex P y n (some none) = 1 := by
          have := hsum1
          rw [Fintype.sum_option, Fintype.sum_option, hsum_rem] at this
          have hvars0 : ∑ k : Fin d, varBoundsSimplex P y n (some (some k)) = 0 :=
            Finset.sum_eq_zero fun k _ ↦ hvar0 k
          rw [hvars0] at this
          linarith
        rw [hval1]; exact Optimization.isBinary_one
      · have hle1 : varBoundsSimplex P y n (some none) + y n (.var j) ≤ 1 := by
          have := hsum1
          rw [Fintype.sum_option, Fintype.sum_option] at this
          have hnn_none := hnonneg none
          have hnn_vars : varBoundsSimplex P y n (some (some j)) ≤
              ∑ k : Fin d, varBoundsSimplex P y n (some (some k)) :=
            Finset.single_le_sum (fun k _ ↦ hnonneg (some (some k))) (Finset.mem_univ j)
          have hvarj : varBoundsSimplex P y n (some (some j)) = y n (.var j) := rfl
          linarith
        have h0 : varBoundsSimplex P y n (some none) = 0 := by
          have := hnonneg (some none)
          linarith
        rw [h0]; exact Optimization.isBinary_zero
    · have hall0 : ∀ o ∈ ExprOp.opSet P, y n o = 0 := fun o ho ↦
        op_eq_zero_of_not_active hy h1 hn hact ho
      have hbu0 : opSum y n (ExprOp.binSet P ∪ ExprOp.unSet P) = 0 :=
        Finset.sum_eq_zero fun o ho ↦ hall0 o (Finset.mem_union_left _ ho)
      have hc0 : y n .cst = 0 := hall0 .cst (ExprOp.mem_opSet_iff.mpr (Or.inr ExprOp.isLeaf_cst))
      dsimp only [varBoundsSimplex]
      rw [hbu0, hc0, add_zero]
      exact Optimization.isBinary_zero
  · exact hy.isBinary n (.var j)

/-- Equivalence between `(8a)--(8b)` (`SatisfiesImprovedVarBounds`) and the 3-way disjunction
`SatisfiesVarDisjunction` (lines 728--748) on binary box-bounded points satisfying `(18a)`. -/
theorem satisfiesImprovedVarBounds_iff_disjunction_of_binary {N : FullHeapTree}
    {P : Finset (ExprOp d)} {x : Fin nData → Fin d → ℝ} {vLo vUp : ℝ}
    {y : AssignMap d} {v : Fin nData → ℕ → ℝ}
    (hy : IsValidBinaryY N P y) (h1 : SatisfiesAtMostOneOp N P y)
    (hbox : ∀ i : Fin nData, ∀ n ∈ N.nodes, vLo ≤ v i n ∧ v i n ≤ vUp) :
    SatisfiesImprovedVarBounds N P x vLo vUp y v ↔
      SatisfiesVarDisjunction N P x vLo vUp y v := by
  constructor
  · intro h8 n hn
    have hsos := varBoundsSimplex_isSos1 hy h1 hn
    obtain ⟨k, hk1, _⟩ := hsos.existsUnique_eq_one
    have hk0 : ∀ k', k' ≠ k → varBoundsSimplex P y n k' = 0 :=
      fun k' hk' ↦ hsos.eq_zero_of_ne hk1 hk'
    rcases k with _ | _ | j
    · refine Or.inr (Or.inl ⟨?_, fun i ↦ ?_⟩)
      · dsimp only [varBoundsSimplex] at hk1; linarith
      · have hsn : varBoundsSimplex P y n (some none) = 0 := hk0 (some none) (by simp)
        have hvj : ∀ j : Fin d, y n (.var j) = 0 := fun j ↦ hk0 (some (some j)) (by simp)
        have hb := h8 i n hn
        dsimp only [varBoundsSimplex] at hsn
        simp only [hvj, mul_zero, Finset.sum_const_zero, zero_add, hsn] at hb
        linarith
    · refine Or.inr (Or.inr ⟨hk1, fun i ↦ hbox i n hn⟩)
    · refine Or.inl ⟨j, hk1, fun i ↦ ?_⟩
      have hsn : varBoundsSimplex P y n (some none) = 0 := hk0 (some none) (by simp)
      have hv_other : ∀ j' : Fin d, j' ≠ j → y n (.var j') = 0 := fun j' hj' ↦
        hk0 (some (some j')) (by simp [hj'])
      have hsum_x : ∑ j' : Fin d, x i j' * y n (.var j') = x i j := by
        rw [Finset.sum_eq_single j]
        · dsimp only [varBoundsSimplex] at hk1; rw [hk1, mul_one]
        · intro j' _ hj'; rw [hv_other j' hj', mul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hb := h8 i n hn
      dsimp only [varBoundsSimplex] at hsn
      rw [hsum_x, hsn, mul_zero, mul_zero, add_zero] at hb
      linarith
  · intro hdisj i n hn
    have hsos := varBoundsSimplex_isSos1 hy h1 hn
    rcases hdisj n hn with ⟨j, hj1, hvj⟩ | ⟨hO0, hv0⟩ | ⟨hbu1, _⟩
    · have hk1 : varBoundsSimplex P y n (some (some j)) = 1 := hj1
      have hsn0 : varBoundsSimplex P y n (some none) = 0 :=
        hsos.eq_zero_of_ne hk1 (by simp)
      have hsum_x : ∑ j' : Fin d, x i j' * y n (.var j') = x i j := by
        rw [Finset.sum_eq_single j]
        · rw [hj1, mul_one]
        · intro j' _ hj'
          have h0 : varBoundsSimplex P y n (some (some j')) = 0 :=
            hsos.eq_zero_of_ne hk1 (by simp [hj'])
          dsimp only [varBoundsSimplex] at h0; rw [h0, mul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      dsimp only [varBoundsSimplex] at hsn0
      rw [hvj i, hsum_x, hsn0, mul_zero, mul_zero, add_zero]
      exact ⟨le_rfl, le_rfl⟩
    · have hk1 : varBoundsSimplex P y n none = 1 := by
        dsimp only [varBoundsSimplex]; linarith
      have hsn0 : varBoundsSimplex P y n (some none) = 0 := hsos.eq_zero_of_ne hk1 (by simp)
      have hvj0 : ∀ j' : Fin d, y n (.var j') = 0 := fun j' ↦ by
        have h0 : varBoundsSimplex P y n (some (some j')) = 0 := hsos.eq_zero_of_ne hk1 (by simp)
        exact h0
      dsimp only [varBoundsSimplex] at hsn0
      simp only [hv0 i, hvj0, mul_zero, Finset.sum_const_zero, zero_add, hsn0]
      exact ⟨le_rfl, le_rfl⟩
    · have hk1 : varBoundsSimplex P y n (some none) = 1 := hbu1
      have hvj0 : ∀ j' : Fin d, y n (.var j') = 0 := fun j' ↦ by
        have h0 : varBoundsSimplex P y n (some (some j')) = 0 := hsos.eq_zero_of_ne hk1 (by simp)
        exact h0
      simp only [hvj0, mul_zero, Finset.sum_const_zero, zero_add, hbu1, mul_one]
      exact ⟨(hbox i n hn).2, (hbox i n hn).1⟩

private def varBoundsWeights (x_i : Fin d → ℝ) : Option (Option (Fin d)) → ℝ
  | none => 0
  | some none => 0
  | some (some j) => x_i j

private lemma varBounds_multiChoice_ub_iff (P : Finset (ExprOp d)) (x_i : Fin d → ℝ)
    (vUp v_in : ℝ) (y : AssignMap d) (n : ℕ) :
    Optimization.SatisfiesMultiChoiceBigM (varBoundsActiveSet d) (varBoundsWeights x_i)
        vUp v_in (varBoundsSimplex P y n) ↔
      v_in ≤ (∑ j : Fin d, x_i j * y n (.var j)) +
        vUp * (opSum y n (ExprOp.binSet P ∪ ExprOp.unSet P) + y n .cst) := by
  rw [Optimization.satisfiesMultiChoiceBigM_iff]
  have hdisj : (none : Option (Option (Fin d))) ∉
      Finset.univ.image (fun j : Fin d ↦ some (some j)) := by simp
  have hw : ∑ k ∈ varBoundsActiveSet d, varBoundsWeights x_i k * varBoundsSimplex P y n k =
      ∑ j : Fin d, x_i j * y n (.var j) := by
    rw [varBoundsActiveSet, Finset.sum_insert hdisj, Finset.sum_image]
    · simp [varBoundsWeights, varBoundsSimplex]
    · intro a _ b _ h; exact Option.some.inj (Option.some.inj h)
  have hy_sum : 1 - ∑ k ∈ varBoundsActiveSet d, varBoundsSimplex P y n k =
      opSum y n (ExprOp.binSet P ∪ ExprOp.unSet P) + y n .cst := by
    have htot := varBoundsSimplex_sum_eq_one P y n
    rw [Fintype.sum_option, Fintype.sum_option] at htot
    rw [varBoundsActiveSet, Finset.sum_insert hdisj, Finset.sum_image]
    · dsimp only [varBoundsSimplex] at htot ⊢; linarith
    · intro a _ b _ h; exact Option.some.inj (Option.some.inj h)
  rw [hw, hy_sum]

private lemma varBounds_multiChoice_lb_iff (P : Finset (ExprOp d)) (x_i : Fin d → ℝ)
    (vLo v_in : ℝ) (y : AssignMap d) (n : ℕ) :
    Optimization.SatisfiesMultiChoiceLowerBigM (varBoundsActiveSet d) (varBoundsWeights x_i)
        vLo v_in (varBoundsSimplex P y n) ↔
      (∑ j : Fin d, x_i j * y n (.var j)) +
        vLo * (opSum y n (ExprOp.binSet P ∪ ExprOp.unSet P) + y n .cst) ≤ v_in := by
  rw [Optimization.satisfiesMultiChoiceLowerBigM_iff]
  have hdisj : (none : Option (Option (Fin d))) ∉
      Finset.univ.image (fun j : Fin d ↦ some (some j)) := by simp
  have hw : ∑ k ∈ varBoundsActiveSet d, varBoundsWeights x_i k * varBoundsSimplex P y n k =
      ∑ j : Fin d, x_i j * y n (.var j) := by
    rw [varBoundsActiveSet, Finset.sum_insert hdisj, Finset.sum_image]
    · simp [varBoundsWeights, varBoundsSimplex]
    · intro a _ b _ h; exact Option.some.inj (Option.some.inj h)
  have hy_sum : 1 - ∑ k ∈ varBoundsActiveSet d, varBoundsSimplex P y n k =
      opSum y n (ExprOp.binSet P ∪ ExprOp.unSet P) + y n .cst := by
    have htot := varBoundsSimplex_sum_eq_one P y n
    rw [Fintype.sum_option, Fintype.sum_option] at htot
    rw [varBoundsActiveSet, Finset.sum_insert hdisj, Finset.sum_image]
    · dsimp only [varBoundsSimplex] at htot ⊢; linarith
    · intro a _ b _ h; exact Option.some.inj (Option.some.inj h)
  rw [hw, hy_sum]

private lemma varBounds_disjoint_iff (P : Finset (ExprOp d)) (x_i : Fin d → ℝ)
    (vLo vUp v_in : ℝ) (y : AssignMap d) (n : ℕ) :
    (Optimization.SatisfiesDisjointBigM (varBoundsActiveSet d) (varBoundsWeights x_i) vUp v_in
        (varBoundsSimplex P y n) ∧
      Optimization.SatisfiesDisjointLowerBigM (varBoundsActiveSet d) (varBoundsWeights x_i) vLo v_in
        (varBoundsSimplex P y n)) ↔
      v_in ≤ vUp * opSum y n (ExprOp.opSet P) ∧
      vLo * opSum y n (ExprOp.opSet P) ≤ v_in ∧
      (∀ j : Fin d, v_in ≤ x_i j * y n (.var j) + vUp * (1 - y n (.var j))) ∧
      (∀ j : Fin d, x_i j * y n (.var j) + vLo * (1 - y n (.var j)) ≤ v_in) := by
  rw [Optimization.satisfiesDisjointBigM_iff, Optimization.satisfiesDisjointLowerBigM_iff]
  simp only [varBoundsActiveSet, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
    forall_eq_or_imp, forall_exists_index, forall_apply_eq_imp_iff, varBoundsWeights,
    varBoundsSimplex, zero_mul, zero_add, sub_sub_cancel]
  tauto

/-- **Lemma 2.3 (`lem:valuedef`)** forward continuous-relaxation tightening: under
`SatisfiesAtMostOneOp`, `IsValidRelaxY`, and data range bounds `∀ i j, vLo ≤ x i j ∧ x i j ≤ vUp`
with `vLo ≤ 0 ≤ vUp`, every point satisfying `(8a)--(8b)` satisfies repaired `(19a)'--(19d)`. -/
theorem improvedVarBounds_imp_cozadVarBounds {N : FullHeapTree} {P : Finset (ExprOp d)}
    {x : Fin nData → Fin d → ℝ} {vLo vUp : ℝ} {y : AssignMap d} {v : Fin nData → ℕ → ℝ}
    (hv0 : vLo ≤ 0 ∧ 0 ≤ vUp) (hx : ∀ i : Fin nData, ∀ j : Fin d, vLo ≤ x i j ∧ x i j ≤ vUp)
    (hy : IsValidRelaxY N P y) (h1 : SatisfiesAtMostOneOp N P y)
    (h8 : SatisfiesImprovedVarBounds N P x vLo vUp y v) :
    SatisfiesCozadVarBounds N P x vLo vUp y v := by
  intro i n hn
  have hM : ∀ k ∈ varBoundsActiveSet d, varBoundsWeights (x i) k ≤ vUp := by
    rintro k hk
    simp only [varBoundsActiveSet, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
      true_and] at hk
    rcases hk with rfl | ⟨j, _, rfl⟩ <;> [exact hv0.2; exact (hx i j).2]
  have hm : ∀ k ∈ varBoundsActiveSet d, vLo ≤ varBoundsWeights (x i) k := by
    rintro k hk
    simp only [varBoundsActiveSet, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
      true_and] at hk
    rcases hk with rfl | ⟨j, _, rfl⟩ <;> [exact hv0.1; exact (hx i j).1]
  rw [← varBounds_disjoint_iff P (x i) vLo vUp (v i n) y n]
  exact ⟨Optimization.satisfiesMultiChoiceBigM_imp_disjoint_of_nonneg hM
      (fun k _ ↦ varBoundsSimplex_nonneg hy h1 hn k)
      ((varBounds_multiChoice_ub_iff P (x i) vUp (v i n) y n).mpr (h8 i n hn).1),
    Optimization.satisfiesMultiChoiceLowerBigM_imp_disjoint_of_nonneg hm
      (fun k _ ↦ varBoundsSimplex_nonneg hy h1 hn k)
      ((varBounds_multiChoice_lb_iff P (x i) vLo (v i n) y n).mpr (h8 i n hn).2)⟩

/-- **Lemma 2.3 (`lem:valuedef`)** binary exactness (`eqn:valuedef1`, general `v`): over binary
assignments satisfying `(18a)` (`SatisfiesAtMostOneOp`), `(8a)--(8b)` and repaired `(19a)'--(19d)`
are equivalent. -/
theorem varBounds_binary_set_eq (N : FullHeapTree) (P : Finset (ExprOp d))
    (x : Fin nData → Fin d → ℝ) {vLo vUp : ℝ} (hv0 : vLo ≤ 0 ∧ 0 ≤ vUp)
    (hx : ∀ i : Fin nData, ∀ j : Fin d, vLo ≤ x i j ∧ x i j ≤ vUp) :
    {p : AssignMap d × (Fin nData → ℕ → ℝ) |
        IsValidBinaryY N P p.1 ∧ SatisfiesAtMostOneOp N P p.1 ∧
        SatisfiesImprovedVarBounds N P x vLo vUp p.1 p.2} =
      {p : AssignMap d × (Fin nData → ℕ → ℝ) |
        IsValidBinaryY N P p.1 ∧ SatisfiesAtMostOneOp N P p.1 ∧
        SatisfiesCozadVarBounds N P x vLo vUp p.1 p.2} := by
  ext ⟨y, v⟩
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  rintro hy h1
  constructor
  · exact improvedVarBounds_imp_cozadVarBounds hv0 hx hy.isValidRelaxY h1
  · intro hcoz i n hn
    have hKne : (varBoundsActiveSet d).Nonempty := ⟨none, by simp [varBoundsActiveSet]⟩
    have hM : ∀ k ∈ varBoundsActiveSet d, varBoundsWeights (x i) k ≤ vUp := by
      rintro k hk
      simp only [varBoundsActiveSet, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
        true_and] at hk
      rcases hk with rfl | ⟨j, _, rfl⟩ <;> [exact hv0.2; exact (hx i j).2]
    have hm : ∀ k ∈ varBoundsActiveSet d, vLo ≤ varBoundsWeights (x i) k := by
      rintro k hk
      simp only [varBoundsActiveSet, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
        true_and] at hk
      rcases hk with rfl | ⟨j, _, rfl⟩ <;> [exact hv0.1; exact (hx i j).1]
    have hdisj := (varBounds_disjoint_iff P (x i) vLo vUp (v i n) y n).mpr (hcoz i n hn)
    refine ⟨?_, ?_⟩
    · rw [← varBounds_multiChoice_ub_iff,
        Optimization.satisfiesMultiChoiceBigM_iff_disjoint_of_isSos1 hKne
          (varBoundsSimplex_isSos1 hy h1 hn) hM]
      exact hdisj.1
    · rw [← varBounds_multiChoice_lb_iff,
        Optimization.satisfiesMultiChoiceLowerBigM_iff_disjoint_of_isSos1 hKne
          (varBoundsSimplex_isSos1 hy h1 hn) hm]
      exact hdisj.2

/-- **Lemma 2.3 (`lem:valuedef`)** binary exactness restricted to `[vLo, vUp]` (`F_B`, line 784). -/
theorem varBounds_binary_box_set_eq (N : FullHeapTree) (P : Finset (ExprOp d))
    (x : Fin nData → Fin d → ℝ) {vLo vUp : ℝ} (hv0 : vLo ≤ 0 ∧ 0 ≤ vUp)
    (hx : ∀ i : Fin nData, ∀ j : Fin d, vLo ≤ x i j ∧ x i j ≤ vUp) :
    {p : AssignMap d × (Fin nData → ℕ → ℝ) |
        IsValidBinaryY N P p.1 ∧ SatisfiesAtMostOneOp N P p.1 ∧
        (∀ i : Fin nData, ∀ n ∈ N.nodes, vLo ≤ p.2 i n ∧ p.2 i n ≤ vUp) ∧
        SatisfiesImprovedVarBounds N P x vLo vUp p.1 p.2} =
      {p : AssignMap d × (Fin nData → ℕ → ℝ) |
        IsValidBinaryY N P p.1 ∧ SatisfiesAtMostOneOp N P p.1 ∧
        (∀ i : Fin nData, ∀ n ∈ N.nodes, vLo ≤ p.2 i n ∧ p.2 i n ≤ vUp) ∧
        SatisfiesCozadVarBounds N P x vLo vUp p.1 p.2} := by
  have heq := varBounds_binary_set_eq N P x hv0 hx
  ext ⟨y, v⟩
  have hmem := Set.ext_iff.mp heq (y, v)
  simp only [Set.mem_ofPred_eq] at hmem ⊢
  tauto

/-- Continuous-relaxation subset direction `(⊆)` of **Lemma 2.3 (`lem:valuedef`)**. -/
theorem varBounds_relax_subset (N : FullHeapTree) (P : Finset (ExprOp d))
    (x : Fin nData → Fin d → ℝ) {vLo vUp : ℝ} (hv0 : vLo ≤ 0 ∧ 0 ≤ vUp)
    (hx : ∀ i : Fin nData, ∀ j : Fin d, vLo ≤ x i j ∧ x i j ≤ vUp) :
    {p : AssignMap d × (Fin nData → ℕ → ℝ) |
        IsValidRelaxY N P p.1 ∧ SatisfiesAtMostOneOp N P p.1 ∧
        (∀ i : Fin nData, ∀ n ∈ N.nodes, vLo ≤ p.2 i n ∧ p.2 i n ≤ vUp) ∧
        SatisfiesImprovedVarBounds N P x vLo vUp p.1 p.2} ⊆
      {p : AssignMap d × (Fin nData → ℕ → ℝ) |
        IsValidRelaxY N P p.1 ∧ SatisfiesAtMostOneOp N P p.1 ∧
        (∀ i : Fin nData, ∀ n ∈ N.nodes, vLo ≤ p.2 i n ∧ p.2 i n ≤ vUp) ∧
        SatisfiesCozadVarBounds N P x vLo vUp p.1 p.2} :=
  fun _ ⟨hy, h1, hbox, h8⟩ ↦ ⟨hy, h1, hbox, improvedVarBounds_imp_cozadVarBounds hv0 hx hy h1 h8⟩

/-- **Lemma 2.3 (`lem:valuedef`)** strict continuous-relaxation tightening (`⊂`, `eqn:valuedef2`)
under the exact non-vacuity hypotheses: `vLo ≤ 0 < vUp`, standing data box bounds
`∀ i j, vLo ≤ x i j ∧ x i j ≤ vUp`, and at least one interior entry
`∃ i₀ j₀, vLo < x i₀ j₀ ∧ x i₀ j₀ < vUp` (which also forces `1 ≤ d` and `1 ≤ nData`). -/
theorem varBounds_ssubset_cozadVarBounds_relax (N : FullHeapTree) (P : Finset (ExprOp d))
    (x : Fin nData → Fin d → ℝ) {vLo vUp : ℝ} (hv0 : vLo ≤ 0 ∧ 0 < vUp)
    (hx : ∀ i : Fin nData, ∀ j : Fin d, vLo ≤ x i j ∧ x i j ≤ vUp)
    (hx_int : ∃ (i₀ : Fin nData) (j₀ : Fin d), vLo < x i₀ j₀ ∧ x i₀ j₀ < vUp) :
    {p : AssignMap d × (Fin nData → ℕ → ℝ) |
        IsValidRelaxY N P p.1 ∧ SatisfiesAtMostOneOp N P p.1 ∧
        (∀ i : Fin nData, ∀ n ∈ N.nodes, vLo ≤ p.2 i n ∧ p.2 i n ≤ vUp) ∧
        SatisfiesImprovedVarBounds N P x vLo vUp p.1 p.2} ⊂
      {p : AssignMap d × (Fin nData → ℕ → ℝ) |
        IsValidRelaxY N P p.1 ∧ SatisfiesAtMostOneOp N P p.1 ∧
        (∀ i : Fin nData, ∀ n ∈ N.nodes, vLo ≤ p.2 i n ∧ p.2 i n ≤ vUp) ∧
        SatisfiesCozadVarBounds N P x vLo vUp p.1 p.2} := by
  classical
  refine Set.ssubset_iff_subset_ne.mpr
    ⟨varBounds_relax_subset N P x ⟨hv0.1, hv0.2.le⟩ hx, fun heq ↦ ?_⟩
  obtain ⟨i₀, j₀, hlo_int, hup_int⟩ := hx_int
  let y : AssignMap d := fun n o ↦ if n = 1 ∧ o = .var j₀ then (1 / 2 : ℝ) else 0
  let v : Fin nData → ℕ → ℝ := fun i n ↦
    if n = 1 then (min 0 (x i j₀) + vUp) / 2 else 0
  have hy_relax : IsValidRelaxY N P y := by
    refine ⟨fun p _ ↦ ?_, fun n o hnot ↦ ?_⟩
    · dsimp only [y]; split_ifs <;> norm_num
    · dsimp only [y]; split_ifs with h
      · exfalso
        have h1L : (1, o) ∈ N.validPairs P := by
          rw [FullHeapTree.mem_validPairs]
          by_cases h1t : 1 ∈ N.terminals
          · exact Or.inr ⟨h1t, ExprOp.mem_leafSet.mpr (h.2 ▸ ExprOp.isLeaf_var j₀)⟩
          · have h1nt : 1 ∈ N.nonterminals := by
              rw [FullHeapTree.mem_nonterminals]; rw [FullHeapTree.mem_terminals] at h1t
              exact ⟨N.one_mem, not_not.mp fun h2 ↦ h1t ⟨N.one_mem, h2⟩⟩
            exact Or.inl ⟨h1nt, ExprOp.mem_opSet_iff.mpr (Or.inr (h.2 ▸ ExprOp.isLeaf_var j₀))⟩
        exact hnot (h.1 ▸ h1L)
      · rfl
  have hy_B : ∀ n, opSum y n (ExprOp.binSet P) = 0 := fun n ↦
    Finset.sum_eq_zero fun o ho ↦ by
      have hb := (ExprOp.mem_binSet.mp ho).2
      dsimp only [y]; split_ifs with h
      · exfalso; rw [h.2] at hb; simp at hb
      · rfl
  have hy_U : ∀ n, opSum y n (ExprOp.unSet P) = 0 := fun n ↦
    Finset.sum_eq_zero fun o ho ↦ by
      have hu := (ExprOp.mem_unSet.mp ho).2
      dsimp only [y]; split_ifs with h
      · exfalso; rw [h.2] at hu; simp at hu
      · rfl
  have hy_O : ∀ n, opSum y n (ExprOp.opSet P) = if n = 1 then (1 / 2 : ℝ) else 0 := by
    intro n
    rw [opSum_opSet_eq, hy_B n, hy_U n, zero_add, zero_add, opSum_def]
    by_cases h1 : n = 1
    · subst h1
      rw [Finset.sum_eq_single (ExprOp.var j₀)]
      · simp [y]
      · intro o _ ho; simp [y, ho]
      · intro h; exact absurd (ExprOp.mem_leafSet.mpr (ExprOp.isLeaf_var j₀)) h
    · simp only [h1, ↓reduceIte]
      exact Finset.sum_eq_zero fun o _ ↦ by simp [y, h1]
  have h1op : SatisfiesAtMostOneOp N P y := fun n _ ↦ by
    rw [hy_O]; split_ifs <;> norm_num
  have hbox : ∀ i : Fin nData, ∀ n ∈ N.nodes, vLo ≤ v i n ∧ v i n ≤ vUp := by
    intro i n _
    dsimp only [v]; split_ifs
    · have hmin_lo : vLo ≤ min 0 (x i j₀) := le_min hv0.1 (hx i j₀).1
      have hmin_le0 : min 0 (x i j₀) ≤ 0 := min_le_left _ _
      exact ⟨by linarith [hv0.2], by linarith⟩
    · exact ⟨hv0.1, hv0.2.le⟩
  have hcoz : SatisfiesCozadVarBounds N P x vLo vUp y v := by
    intro i n _
    by_cases h1 : n = 1
    · subst h1
      have hmin_lo : vLo ≤ min 0 (x i j₀) := le_min hv0.1 (hx i j₀).1
      have hmin_le0 : min 0 (x i j₀) ≤ 0 := min_le_left _ _
      have hmin_lex : min 0 (x i j₀) ≤ x i j₀ := min_le_right _ _
      have hv_eq : v i 1 = (min 0 (x i j₀) + vUp) / 2 := by simp [v]
      have hO1 : opSum y 1 (ExprOp.opSet P) = 1 / 2 := by rw [hy_O 1]; simp
      refine ⟨?_, ?_, fun j ↦ ?_, fun j ↦ ?_⟩
      · rw [hv_eq, hO1]; linarith
      · rw [hv_eq, hO1]; linarith
      · by_cases hj : j = j₀
        · subst hj; have hy1 : y 1 (.var j) = 1 / 2 := by simp [y]
          rw [hv_eq, hy1]; linarith
        · have hy0 : y 1 (.var j) = 0 := by simp [y, hj]
          rw [hv_eq, hy0]; linarith
      · by_cases hj : j = j₀
        · subst hj; have hy1 : y 1 (.var j) = 1 / 2 := by simp [y]
          have hxj := (hx i j).2
          rw [hv_eq, hy1]; linarith
        · have hy0 : y 1 (.var j) = 0 := by simp [y, hj]
          rw [hv_eq, hy0]; linarith
    · simp only [v, h1, ↓reduceIte, y, false_and, hy_O n, mul_zero, sub_zero, mul_one, zero_add]
      exact ⟨le_rfl, le_rfl, fun _ ↦ hv0.2.le, fun _ ↦ hv0.1⟩
  have hmem : (y, v) ∈ {p : AssignMap d × (Fin nData → ℕ → ℝ) |
      IsValidRelaxY N P p.1 ∧ SatisfiesAtMostOneOp N P p.1 ∧
      (∀ i : Fin nData, ∀ n ∈ N.nodes, vLo ≤ p.2 i n ∧ p.2 i n ≤ vUp) ∧
      SatisfiesImprovedVarBounds N P x vLo vUp p.1 p.2} := by
    rw [heq]; exact ⟨hy_relax, h1op, hbox, hcoz⟩
  have hbad := (hmem.2.2.2 i₀ 1 N.one_mem).1
  dsimp only at hbad
  have hv_i0 : v i₀ 1 = (min 0 (x i₀ j₀) + vUp) / 2 := by simp [v]
  have hsum_x : ∑ j : Fin d, x i₀ j * y 1 (.var j) = x i₀ j₀ * (1 / 2) := by
    rw [Finset.sum_eq_single j₀]
    · simp [y]
    · intro j _ hj; simp [y, hj]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  have hbu_eq : opSum y 1 (ExprOp.binSet P ∪ ExprOp.unSet P) = 0 := by
    rw [opSum_union_disjoint (ExprOp.disjoint_binSet_unSet P), hy_B 1, hy_U 1, zero_add]
  have hy_cst : y 1 .cst = 0 := by simp [y]
  rw [hv_i0, hsum_x, hbu_eq, hy_cst] at hbad
  rcases le_or_gt (x i₀ j₀) 0 with hxle | hxgt
  · have hmin : min 0 (x i₀ j₀) = x i₀ j₀ := min_eq_right hxle
    rw [hmin] at hbad; linarith [hv0.2]
  · have hmin : min 0 (x i₀ j₀) = 0 := min_eq_left hxgt.le
    rw [hmin] at hbad; linarith

/-- **Sharpness of `1 ≤ d` in Lemma 2.3**: when `d = 0`, `SatisfiesImprovedVarBounds` and
`SatisfiesCozadVarBounds` coincide identically on all `(y, v)`. -/
theorem varBounds_relax_eq_of_d_zero (N : FullHeapTree) (P : Finset (ExprOp 0))
    (x : Fin nData → Fin 0 → ℝ) (vLo vUp : ℝ) :
    {p : AssignMap 0 × (Fin nData → ℕ → ℝ) |
        SatisfiesImprovedVarBounds N P x vLo vUp p.1 p.2} =
      {p : AssignMap 0 × (Fin nData → ℕ → ℝ) |
        SatisfiesCozadVarBounds N P x vLo vUp p.1 p.2} := by
  have hO : ∀ (y : AssignMap 0) n,
      opSum y n (ExprOp.binSet P ∪ ExprOp.unSet P) + y n .cst = opSum y n (ExprOp.opSet P) := by
    intro y n
    have hleaf0 : ExprOp.leafSet 0 = {.cst} := by
      rw [ExprOp.leafSet_eq_insert]; simp
    rw [opSum_bin_un_add_leaf, hleaf0]
    simp [opSum_def]
  ext ⟨y, v⟩
  simp only [Set.mem_ofPred_eq, SatisfiesImprovedVarBounds, SatisfiesCozadVarBounds]
  refine forall₂_congr fun i n ↦ forall_congr' fun _ ↦ ?_
  rw [hO y n, Fintype.sum_empty, zero_add, zero_add]
  simp [IsEmpty.forall_iff]

end VarBoundsAndLemma23

/-! ### Full MINLP Feasibility (Section 2.5 Summary) -/

section FullMINLP

variable {nData d : ℕ}

/-- Literal compiled MINLP feasible constraint system from Section 2.5 (Summary, lines
1160--1173), using `SatisfiesLiteralOperatorValueConstrs` and symmetry breaking `(13)` at the
first data point `⟨0, h⟩` (when `0 < nData`). -/
def SatisfiesLiteralImprovedMINLP (N : FullHeapTree) (P : Finset (ExprOp d))
    (x : Fin nData → Fin d → ℝ) (cLo cUp vLo vUp ε : ℝ)
    (y : AssignMap d) (c : ℕ → ℝ) (v : Fin nData → ℕ → ℝ) : Prop :=
  IsValidBinaryY N P y ∧
  SatisfiesBoxBounds N cLo cUp vLo vUp c v ∧
  SatisfiesImprovedTree N P y ∧
  SatisfiesImprovedVarBounds N P x vLo vUp y v ∧
  SatisfiesLiteralOperatorValueConstrs N cLo cUp vLo vUp ε y c v ∧
  SatisfiesImprovedRedundancy N P y ∧
  SatisfiesDepth1ImplCuts N x y ∧
  (∀ h : 0 < nData, SatisfiesSymmetryBreaking N vLo vUp y v ⟨0, h⟩)

lemma satisfiesLiteralImprovedMINLP_iff {N : FullHeapTree} {P : Finset (ExprOp d)}
    {x : Fin nData → Fin d → ℝ} {cLo cUp vLo vUp ε : ℝ}
    {y : AssignMap d} {c : ℕ → ℝ} {v : Fin nData → ℕ → ℝ} :
    SatisfiesLiteralImprovedMINLP N P x cLo cUp vLo vUp ε y c v ↔
      IsValidBinaryY N P y ∧
      SatisfiesBoxBounds N cLo cUp vLo vUp c v ∧
      SatisfiesImprovedTree N P y ∧
      SatisfiesImprovedVarBounds N P x vLo vUp y v ∧
      SatisfiesLiteralOperatorValueConstrs N cLo cUp vLo vUp ε y c v ∧
      SatisfiesImprovedRedundancy N P y ∧
      SatisfiesDepth1ImplCuts N x y ∧
      (∀ h : 0 < nData, SatisfiesSymmetryBreaking N vLo vUp y v ⟨0, h⟩) := Iff.rfl

/-- Repaired full improved MINLP feasible constraint system from Section 2.5 (Summary, lines
1160--1173): combines variable restrictions `(5a)-(5c)`, tree-defining `(7a)-(7b),(18a)-(18b)`,
improved value-defining `(8a)-(8b)` and `(19e)-(19x)` with principal square-root nonnegativity,
redundancy-eliminating `(9a)-(9c),(21d)-(21f)`, depth-1 implication cuts `(11a)-(11c)`, and
symmetry-breaking `(13)` at the first data point `⟨0, h⟩`. -/
def SatisfiesImprovedMINLP (N : FullHeapTree) (P : Finset (ExprOp d))
    (x : Fin nData → Fin d → ℝ) (cLo cUp vLo vUp ε : ℝ)
    (y : AssignMap d) (c : ℕ → ℝ) (v : Fin nData → ℕ → ℝ) : Prop :=
  IsValidBinaryY N P y ∧
  SatisfiesBoxBounds N cLo cUp vLo vUp c v ∧
  SatisfiesImprovedTree N P y ∧
  SatisfiesImprovedVarBounds N P x vLo vUp y v ∧
  SatisfiesOperatorValueConstrs N cLo cUp vLo vUp ε y c v ∧
  SatisfiesImprovedRedundancy N P y ∧
  SatisfiesDepth1ImplCuts N x y ∧
  (∀ h : 0 < nData, SatisfiesSymmetryBreaking N vLo vUp y v ⟨0, h⟩)

lemma satisfiesImprovedMINLP_iff {N : FullHeapTree} {P : Finset (ExprOp d)}
    {x : Fin nData → Fin d → ℝ} {cLo cUp vLo vUp ε : ℝ}
    {y : AssignMap d} {c : ℕ → ℝ} {v : Fin nData → ℕ → ℝ} :
    SatisfiesImprovedMINLP N P x cLo cUp vLo vUp ε y c v ↔
      IsValidBinaryY N P y ∧
      SatisfiesBoxBounds N cLo cUp vLo vUp c v ∧
      SatisfiesImprovedTree N P y ∧
      SatisfiesImprovedVarBounds N P x vLo vUp y v ∧
      SatisfiesOperatorValueConstrs N cLo cUp vLo vUp ε y c v ∧
      SatisfiesImprovedRedundancy N P y ∧
      SatisfiesDepth1ImplCuts N x y ∧
      (∀ h : 0 < nData, SatisfiesSymmetryBreaking N vLo vUp y v ⟨0, h⟩) := Iff.rfl

lemma SatisfiesImprovedMINLP.toLiteral {N : FullHeapTree} {P : Finset (ExprOp d)}
    {x : Fin nData → Fin d → ℝ} {cLo cUp vLo vUp ε : ℝ}
    {y : AssignMap d} {c : ℕ → ℝ} {v : Fin nData → ℕ → ℝ}
    (h : SatisfiesImprovedMINLP N P x cLo cUp vLo vUp ε y c v) :
    SatisfiesLiteralImprovedMINLP N P x cLo cUp vLo vUp ε y c v :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

end FullMINLP

end Papers.arxiv_2102_08351
