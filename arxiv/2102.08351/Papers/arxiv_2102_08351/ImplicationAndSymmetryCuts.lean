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

public import Papers.arxiv_2102_08351.AssociativityWitnesses

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Implication Cuts, Example 2.5, and Symmetry Breaking `(13)`

Formalizes Sections 2.4.4, 2.4.5 and Appendix A.4 of `arXiv:2102.08351v2`:

- **Implication cuts (`sec:implication`)**: independent-variable sign sets `xPosi`, `xNega`,
  `xZero`, depth-1 cuts `(11a)--(11c)` (`SatisfiesDepth1ImplCuts`), validity on domain-restricted
  binary points (`depth1ImplCuts_valid_of_binary`), depth-2 cut `(12)` (`SatisfiesLiteralDepth2Cut`)
  counterexample (`depth2_literal_counterexample`) showing why independent `j ∈ xPosi` / `k ∈ xNega`
  witnesses erroneously exclude `\sqrt{x_0 * x_1}` when `x = ![![1, 1], ![-1, -1]]`, together with
  a sound common-point depth-2 condition, and verification of **Example 2.5**
  (`example_implication_relax_witness`).
- **Symmetry-breaking constraint `(13)` (`sec:symmetry`)**: `SatisfiesSymmetryBreaking` over
  $\mathcal{N}_{\mathrm{perfect}}$.

## Main declarations

- `Papers.«arxiv-2102.08351».xPosi`, `Papers.«arxiv-2102.08351».xNega`,
  `Papers.«arxiv-2102.08351».xZero`, `Papers.«arxiv-2102.08351».SatisfiesDepth1ImplCuts`,
  `Papers.«arxiv-2102.08351».SatisfiesLiteralDepth2Cut`.
- `Papers.«arxiv-2102.08351».depth1ImplCuts_valid_of_binary`,
  `Papers.«arxiv-2102.08351».depth2_literal_counterexample`,
  `Papers.«arxiv-2102.08351».example_implication_relax_witness`.
- `Papers.«arxiv-2102.08351».SatisfiesSymmetryBreaking`,
  `Papers.«arxiv-2102.08351».satisfiesSymmetryBreaking_iff`.

## Source correspondence

Corresponds to `main.tex`:
- Section 2.4.4 (`\label{sec:implication}`), `(11a)--(11c)`, `(12)`, `\label{fig:implication}`,
  `\label{exam:implication}`.
- Section 2.4.5 (`\label{sec:symmetry}`), `(13)` (`\label{eqn:main:sym}`).
- Appendix A.4 (`\label{sec:form-sym}`), `(22)` (`\label{cozad:sym}`).

## Formalization notes

- In Section 2.4.4, depth-2 cut `(12)` quantifies independently over `j ∈ xPosi` and `k ∈ xNega`
  using existential data witnesses, which erroneously excludes valid expressions such as
  `\sqrt{x_1 * x_2}` on `x = ![![1, 1], ![-1, -1]]`; soundness requires a common data point `i`
  with `(x i j) * (x i k) < ε`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2102_08351

section ImplicationAndSymmetry

variable {nData d : ℕ}

/-- $\mathcal{X}_{\mathrm{posi}} = \{j \in \mathrm{Fin}\,d \mid \exists i, x_{i,j} > 0\}$. -/
noncomputable def xPosi (x : Fin nData → Fin d → ℝ) : Finset (Fin d) := by
  classical
  exact Finset.univ.filter fun j ↦ ∃ i : Fin nData, 0 < x i j

/-- $\mathcal{X}_{\mathrm{nega}} = \{j \in \mathrm{Fin}\,d \mid \exists i, x_{i,j} < 0\}$. -/
noncomputable def xNega (x : Fin nData → Fin d → ℝ) : Finset (Fin d) := by
  classical
  exact Finset.univ.filter fun j ↦ ∃ i : Fin nData, x i j < 0

/-- $\mathcal{X}_{\mathrm{zero}} = \{j \in \mathrm{Fin}\,d \mid \exists i, x_{i,j} = 0\}$. -/
noncomputable def xZero (x : Fin nData → Fin d → ℝ) : Finset (Fin d) := by
  classical
  exact Finset.univ.filter fun j ↦ ∃ i : Fin nData, x i j = 0

lemma mem_xPosi {x : Fin nData → Fin d → ℝ} {j : Fin d} :
    j ∈ xPosi x ↔ ∃ i : Fin nData, 0 < x i j := by
  classical
  simp [xPosi]

lemma mem_xNega {x : Fin nData → Fin d → ℝ} {j : Fin d} :
    j ∈ xNega x ↔ ∃ i : Fin nData, x i j < 0 := by
  classical
  simp [xNega]

lemma mem_xZero {x : Fin nData → Fin d → ℝ} {j : Fin d} :
    j ∈ xZero x ↔ ∃ i : Fin nData, x i j = 0 := by
  classical
  simp [xZero]

/-- Depth-1 implication cuts `(11a)--(11c)` (`constr:impl1`, `constr:impl2`, `constr:impl4`):
- `(11a)`: `y_n^/ + y_{2n+1}^{x_j} ≤ 1` for `j ∈ xZero x`;
- `(11b)`: `y_n^{\sqrt{}} + y_{2n+1}^{x_j} ≤ 1` for `j ∈ xNega x`;
- `(11c)`: `y_n^{\log} + y_{2n+1}^{x_j} ≤ 1` for `j ∈ xNega x ∪ xZero x`. -/
def SatisfiesDepth1ImplCuts (N : FullHeapTree) (x : Fin nData → Fin d → ℝ)
    (y : AssignMap d) : Prop :=
  (∀ j ∈ xZero x, ∀ n ∈ N.nonterminals, y n .div + y (2 * n + 1) (.var j) ≤ 1) ∧
  (∀ j ∈ xNega x, ∀ n ∈ N.nonterminals, y n .sqrt + y (2 * n + 1) (.var j) ≤ 1) ∧
  (∀ j ∈ xNega x ∪ xZero x, ∀ n ∈ N.nonterminals, y n .log + y (2 * n + 1) (.var j) ≤ 1)

lemma satisfiesDepth1ImplCuts_iff {N : FullHeapTree} {x : Fin nData → Fin d → ℝ}
    {y : AssignMap d} :
    SatisfiesDepth1ImplCuts N x y ↔
      (∀ j ∈ xZero x, ∀ n ∈ N.nonterminals, y n .div + y (2 * n + 1) (.var j) ≤ 1) ∧
      (∀ j ∈ xNega x, ∀ n ∈ N.nonterminals, y n .sqrt + y (2 * n + 1) (.var j) ≤ 1) ∧
      (∀ j ∈ xNega x ∪ xZero x, ∀ n ∈ N.nonterminals,
        y n .log + y (2 * n + 1) (.var j) ≤ 1) := Iff.rfl

/-- Literal depth-2 implication cut `(12)` from Section 2.4.4 (`\sqrt{x_j x_k}`). Note that
when `j ∈ xPosi x` and `k ∈ xNega x` are witnessed at *different* data points, `x_j * x_k` can
remain strictly positive at every data point (see `depth2_literal_counterexample`). -/
def SatisfiesLiteralDepth2Cut (N : FullHeapTree) (x : Fin nData → Fin d → ℝ)
    (y : AssignMap d) : Prop :=
  ∀ j ∈ xPosi x, ∀ k ∈ xNega x, ∀ n ∈ N.nodes,
    4 * n + 2 ∈ N.nodes → 4 * n + 3 ∈ N.nodes →
      y n .sqrt + y (2 * n + 1) .mul + y (4 * n + 2) (.var j) + y (4 * n + 3) (.var k) ≤ 3

lemma satisfiesLiteralDepth2Cut_iff {N : FullHeapTree} {x : Fin nData → Fin d → ℝ}
    {y : AssignMap d} :
    SatisfiesLiteralDepth2Cut N x y ↔
      ∀ j ∈ xPosi x, ∀ k ∈ xNega x, ∀ n ∈ N.nodes,
        4 * n + 2 ∈ N.nodes → 4 * n + 3 ∈ N.nodes →
          y n .sqrt + y (2 * n + 1) .mul + y (4 * n + 2) (.var j) + y (4 * n + 3) (.var k) ≤ 3 :=
  Iff.rfl

/-- Repaired depth-2 implication cut `(12)`: adds the common-data-point condition
`∃ i, x i j * x i k < ε` (in fact `≤ 0` already suffices for all `ε > 0`). -/
def SatisfiesSoundDepth2Cut (N : FullHeapTree) (x : Fin nData → Fin d → ℝ) (ε : ℝ)
    (y : AssignMap d) : Prop :=
  ∀ j k : Fin d, (∃ i : Fin nData, x i j * x i k < ε) → ∀ n ∈ N.nodes,
    4 * n + 2 ∈ N.nodes → 4 * n + 3 ∈ N.nodes →
      y n .sqrt + y (2 * n + 1) .mul + y (4 * n + 2) (.var j) + y (4 * n + 3) (.var k) ≤ 3

lemma satisfiesSoundDepth2Cut_iff {N : FullHeapTree} {x : Fin nData → Fin d → ℝ} {ε : ℝ}
    {y : AssignMap d} :
    SatisfiesSoundDepth2Cut N x ε y ↔
      ∀ j k : Fin d, (∃ i : Fin nData, x i j * x i k < ε) → ∀ n ∈ N.nodes,
        4 * n + 2 ∈ N.nodes → 4 * n + 3 ∈ N.nodes →
          y n .sqrt + y (2 * n + 1) .mul + y (4 * n + 2) (.var j) + y (4 * n + 3) (.var k) ≤ 3 :=
  Iff.rfl

/-- Soundness of depth-1 implication cuts `(11a)--(11c)` on any binary assignment `y` paired with
intermediate values `v` satisfying independent-variable exactness `(8a)-(8b)` and Cozad's domain
inequalities `(20o)` (`ε * y_n^/ ≤ v_{i,2n+1}^2`),
`(20r)` (`ε - v_{i,2n+1} ≤ (ε - v_lo)(1 - y_n^√)`), and
`(20w)` (`ε - v_{i,2n+1} ≤ (ε - v_lo)(1 - y_n^log)`) with `0 < ε`. -/
theorem depth1ImplCuts_valid_of_binary {N : FullHeapTree} {P : Finset (ExprOp d)}
    {x : Fin nData → Fin d → ℝ} {y : AssignMap d} {v : Fin nData → ℕ → ℝ} {ε vLo : ℝ}
    (hε : 0 < ε) (hy : IsValidBinaryY N P y)
    (hdiv_dom : ∀ i : Fin nData, ∀ n ∈ N.nonterminals, ε * y n .div ≤ (v i (2 * n + 1)) ^ 2)
    (hsqrt_dom : ∀ i : Fin nData, ∀ n ∈ N.nonterminals,
      ε - v i (2 * n + 1) ≤ (ε - vLo) * (1 - y n .sqrt))
    (hlog_dom : ∀ i : Fin nData, ∀ n ∈ N.nonterminals,
      ε - v i (2 * n + 1) ≤ (ε - vLo) * (1 - y n .log))
    (hvar_exact : ∀ i : Fin nData, ∀ n ∈ N.nodes, ∀ j : Fin d,
      y n (.var j) = 1 → v i n = x i j) :
    SatisfiesDepth1ImplCuts N x y := by
  refine ⟨fun j hj n hnt ↦ ?_, fun j hj n hnt ↦ ?_, fun j hj n hnt ↦ ?_⟩
  · have h2n1 : 2 * n + 1 ∈ N.nodes := (FullHeapTree.child_mem_of_nonterminal hnt).2
    rcases hy.isBinary n .div with hd0 | hd1
    · have := (hy.isBinary (2 * n + 1) (.var j)).le_one
      linarith
    · rcases hy.isBinary (2 * n + 1) (.var j) with hv0 | hv1
      · linarith
      · obtain ⟨i, hi⟩ := mem_xZero.mp hj
        have hdom := hdiv_dom i n hnt
        have hv := hvar_exact i (2 * n + 1) h2n1 j hv1
        rw [hd1, mul_one, hv, hi] at hdom
        norm_num at hdom
        linarith
  · have h2n1 : 2 * n + 1 ∈ N.nodes := (FullHeapTree.child_mem_of_nonterminal hnt).2
    rcases hy.isBinary n .sqrt with hs0 | hs1
    · have := (hy.isBinary (2 * n + 1) (.var j)).le_one
      linarith
    · rcases hy.isBinary (2 * n + 1) (.var j) with hv0 | hv1
      · linarith
      · obtain ⟨i, hi⟩ := mem_xNega.mp hj
        have hdom := hsqrt_dom i n hnt
        have hv := hvar_exact i (2 * n + 1) h2n1 j hv1
        rw [hs1, sub_self, mul_zero, hv] at hdom
        linarith
  · have h2n1 : 2 * n + 1 ∈ N.nodes := (FullHeapTree.child_mem_of_nonterminal hnt).2
    rcases hy.isBinary n .log with hl0 | hl1
    · have := (hy.isBinary (2 * n + 1) (.var j)).le_one
      linarith
    · rcases hy.isBinary (2 * n + 1) (.var j) with hv0 | hv1
      · linarith
      · have hle0 : ∃ i : Fin nData, x i j ≤ 0 := by
          rcases Finset.mem_union.mp hj with hneg | hzero
          · obtain ⟨i, hi⟩ := mem_xNega.mp hneg; exact ⟨i, hi.le⟩
          · obtain ⟨i, hi⟩ := mem_xZero.mp hzero; exact ⟨i, hi.le⟩
        obtain ⟨i, hi⟩ := hle0
        have hdom := hlog_dom i n hnt
        have hv := hvar_exact i (2 * n + 1) h2n1 j hv1
        rw [hl1, sub_self, mul_zero, hv] at hdom
        linarith

/-- Soundness of the repaired common-data-point depth-2 implication cut. -/
theorem soundDepth2Cut_valid_of_binary {N : FullHeapTree} {P : Finset (ExprOp d)}
    {x : Fin nData → Fin d → ℝ} {y : AssignMap d} {v : Fin nData → ℕ → ℝ} {ε vLo : ℝ}
    (hy : IsValidBinaryY N P y)
    (hmul_exact : ∀ i : Fin nData, ∀ n ∈ N.nonterminals,
      y n .mul = 1 → v i n = v i (2 * n) * v i (2 * n + 1))
    (hsqrt_dom : ∀ i : Fin nData, ∀ n ∈ N.nonterminals,
      ε - v i (2 * n + 1) ≤ (ε - vLo) * (1 - y n .sqrt))
    (hvar_exact : ∀ i : Fin nData, ∀ n ∈ N.nodes, ∀ j : Fin d,
      y n (.var j) = 1 → v i n = x i j) :
    SatisfiesSoundDepth2Cut N x ε y := by
  intro j k ⟨i, hi⟩ n hn h42 h43
  rcases hy.isBinary n .sqrt with hs0 | hs1
  · have := (hy.isBinary (2 * n + 1) .mul).le_one
    have := (hy.isBinary (4 * n + 2) (.var j)).le_one
    have := (hy.isBinary (4 * n + 3) (.var k)).le_one
    linarith
  rcases hy.isBinary (2 * n + 1) .mul with hm0 | hm1
  · have := (hy.isBinary (4 * n + 2) (.var j)).le_one
    have := (hy.isBinary (4 * n + 3) (.var k)).le_one
    linarith
  rcases hy.isBinary (4 * n + 2) (.var j) with hj0 | hj1
  · have := (hy.isBinary (4 * n + 3) (.var k)).le_one
    linarith
  rcases hy.isBinary (4 * n + 3) (.var k) with hk0 | hk1
  · linarith
  · have h2n1_in : 2 * n + 1 ∈ N.nodes := by
      have := N.parent_mem (4 * n + 2) h42 (by have := N.pos_mem n hn; omega)
      rwa [show (4 * n + 2) / 2 = 2 * n + 1 by omega] at this
    have h42_2 : 2 * (2 * n + 1) = 4 * n + 2 := by omega
    have h43_2 : 2 * (2 * n + 1) + 1 = 4 * n + 3 := by omega
    have h2n1_nt : 2 * n + 1 ∈ N.nonterminals :=
      FullHeapTree.mem_nonterminals.mpr ⟨h2n1_in, h42_2 ▸ h42⟩
    have hn_pos := N.pos_mem n hn
    have h2n_in : 2 * n ∈ N.nodes := (N.full_children n hn).mpr h2n1_in
    have hnt : n ∈ N.nonterminals := FullHeapTree.mem_nonterminals.mpr ⟨hn, h2n_in⟩
    have hdom := hsqrt_dom i n hnt
    have hmul := hmul_exact i (2 * n + 1) h2n1_nt hm1
    have hvl := hvar_exact i (4 * n + 2) h42 j hj1
    have hvr := hvar_exact i (4 * n + 3) h43 k hk1
    rw [hs1, sub_self, mul_zero] at hdom
    rw [hmul, h43_2, h42_2, hvl, hvr] at hdom
    linarith

/-- **Source erratum in depth-2 cut `(12)`**: on two features `x₀, x₁` with data points
`x = ![ ![1, 1], ![-1, -1] ]`, `0 ∈ xPosi x` and `1 ∈ xNega x`, yet `x i 0 * x i 1 = 1 ≥ ε` at
every data point `i ∈ Fin 2` for `ε = 0.01`, so `\sqrt{x_0 * x_1}` is completely domain-valid
while violating literal cut `(12)`. -/
theorem depth2_literal_counterexample :
    let x : Fin 2 → Fin 2 → ℝ := ![ ![1, 1], ![-1, -1] ]
    let e : SymExpr 2 := .unary .sqrt (.binary .mul (.var 0) (.var 1))
    (0 ∈ xPosi x) ∧ (1 ∈ xNega x) ∧
    (∀ i : Fin 2, e.domainValid (0.01 : ℝ) (x i) ∧ e.eval (x i) = 1) ∧
    ¬ SatisfiesLiteralDepth2Cut (FullHeapTree.completeTree 2) x
      (fun n o ↦
        if (n = 1 ∧ o = .sqrt) ∨ (n = 3 ∧ o = .mul) ∨
           (n = 6 ∧ o = .var 0) ∨ (n = 7 ∧ o = .var 1) then 1 else 0) := by
  intro x e
  refine ⟨mem_xPosi.mpr ⟨0, by simp [x]⟩, mem_xNega.mpr ⟨1, by simp [x]⟩, ?_, ?_⟩
  · intro i
    fin_cases i <;>
      simp [e, x, SymExpr.domainValid_sqrt, SymExpr.domainValid_mul, SymExpr.domainValid_var,
        SymExpr.eval_sqrt, SymExpr.eval_mul, SymExpr.eval_var] <;>
      norm_num
  · intro hcut
    have h1_in : 1 ∈ (FullHeapTree.completeTree 2).nodes := (FullHeapTree.completeTree 2).one_mem
    have h6_in : 4 * 1 + 2 ∈ (FullHeapTree.completeTree 2).nodes :=
      FullHeapTree.mem_completeTree_nodes.mpr ⟨by norm_num, by norm_num⟩
    have h7_in : 4 * 1 + 3 ∈ (FullHeapTree.completeTree 2).nodes :=
      FullHeapTree.mem_completeTree_nodes.mpr ⟨by norm_num, by norm_num⟩
    have hbad := hcut 0 (mem_xPosi.mpr ⟨0, by simp [x]⟩) 1 (mem_xNega.mpr ⟨1, by simp [x]⟩)
      1 h1_in h6_in h7_in
    norm_num at hbad

/-- **Example 2.5 (`exam:implication`)**: on the two-active-node tree embedded in
`N = completeTree 1` (`{1, 2, 3}` with zero weight at `2`), the paper's exact relaxation point
`(y₁^{√}, y₁^{x₁}, y₃^{x₁}, v₁,₁, v₁,₃) = (0.9, 0.1, 0.9, 0, -0.9)` satisfies every
tree-defining and value-defining constraint of Example 2.5 and violates `(11b)`. -/
theorem example_implication_relax_witness :
    let P : Finset (ExprOp 1) := {.sqrt}
    let N : FullHeapTree := FullHeapTree.completeTree 1
    let x : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ -1
    let y : AssignMap 1 := fun n o ↦
      if n = 1 ∧ o = .sqrt then (0.9 : ℝ)
      else if n = 1 ∧ o = .var 0 then (0.1 : ℝ)
      else if n = 3 ∧ o = .var 0 then (0.9 : ℝ)
      else 0
    let v11 : ℝ := 0
    let v13 : ℝ := -0.9
    IsValidRelaxY N P y ∧
    (0 ∈ xNega x) ∧
    (y 1 .sqrt + y 1 (.var 0) ≤ 1 ∧ y 3 (.var 0) ≤ 1 ∧
      1 ≤ y 1 (.var 0) + y 3 (.var 0) ∧ y 1 .sqrt = y 3 (.var 0)) ∧
    (v11 ≤ (-1) * y 1 (.var 0) + 10 * y 1 .sqrt ∧
      (-1) * y 1 (.var 0) - 10 * y 1 .sqrt ≤ v11 ∧
      v13 ≤ (-1) * y 3 (.var 0) ∧ (-1) * y 3 (.var 0) ≤ v13 ∧
      v11 ^ 2 - v13 ≤ 90 * (1 - y 1 .sqrt) ∧
      -10 * (1 - y 1 .sqrt) ≤ v11 ^ 2 - v13 ∧
      (0.01 : ℝ) - v13 ≤ (10.01 : ℝ) * (1 - y 1 .sqrt) ∧
      (-10 ≤ v11 ∧ v11 ≤ 10) ∧ (-10 ≤ v13 ∧ v13 ≤ 10)) ∧
    ¬ SatisfiesDepth1ImplCuts N x y := by
  intro P N x y v11 v13
  have hy_relax : IsValidRelaxY N P y := by
    refine ⟨fun p _ ↦ ?_, fun n o hnot ↦ ?_⟩
    · dsimp only [y]; split_ifs <;> norm_num
    · dsimp only [y]; split_ifs with h1 h2 h3
      · exfalso; rcases h1 with ⟨rfl, rfl⟩
        exact hnot (FullHeapTree.mem_validPairs.mpr (Or.inl ⟨by
          rw [FullHeapTree.mem_nonterminals]
          exact ⟨N.one_mem, FullHeapTree.mem_completeTree_nodes.mpr ⟨by norm_num, by norm_num⟩⟩,
          ExprOp.mem_opSet_iff.mpr (Or.inl ⟨by simp [P], Or.inr rfl⟩)⟩))
      · exfalso; rcases h2 with ⟨rfl, rfl⟩
        exact hnot (FullHeapTree.mem_validPairs.mpr (Or.inl ⟨by
          rw [FullHeapTree.mem_nonterminals]
          exact ⟨N.one_mem, FullHeapTree.mem_completeTree_nodes.mpr ⟨by norm_num, by norm_num⟩⟩,
          ExprOp.mem_opSet_iff.mpr (Or.inr (ExprOp.isLeaf_var 0))⟩))
      · exfalso; rcases h3 with ⟨rfl, rfl⟩
        exact hnot (FullHeapTree.mem_validPairs.mpr (Or.inr ⟨by
          rw [FullHeapTree.mem_terminals]
          refine ⟨FullHeapTree.mem_completeTree_nodes.mpr ⟨by norm_num, by norm_num⟩, fun h ↦ ?_⟩
          have := (FullHeapTree.mem_completeTree_nodes.mp h).2; norm_num at this,
          ExprOp.mem_leafSet.mpr (ExprOp.isLeaf_var 0)⟩))
      · rfl
  refine ⟨hy_relax, mem_xNega.mpr ⟨0, by simp [x]⟩, ?_, ?_, fun himpl ↦ ?_⟩
  · dsimp only [y]; norm_num
  · dsimp only [y, v11, v13]; norm_num
  · have h1nt : 1 ∈ N.nonterminals := by
      rw [FullHeapTree.mem_nonterminals]
      exact ⟨N.one_mem, FullHeapTree.mem_completeTree_nodes.mpr ⟨by norm_num, by norm_num⟩⟩
    have h11b := himpl.2.1 0 (mem_xNega.mpr ⟨0, by simp [x]⟩) 1 h1nt
    dsimp only [y] at h11b
    norm_num at h11b

/-- Symmetry-breaking constraint `(13)` (`eqn:main:sym` / `cozad:sym`) over
$\mathcal{N}_{\mathrm{perfect}}$: `v_{i₀, 2n} - v_{i₀, 2n+1} ≥ (v_lo - v_up) * (1 - y_n^+ - y_n^*)`
when `nData ≥ 1` (indexed at data point `i₀ : Fin nData`, typically `0`). -/
def SatisfiesSymmetryBreaking (N : FullHeapTree) (vLo vUp : ℝ)
    (y : AssignMap d) (v : Fin nData → ℕ → ℝ) (i₀ : Fin nData) : Prop :=
  ∀ n ∈ N.perfectRoots, n ∈ N.nonterminals →
    (vLo - vUp) * (1 - y n .add - y n .mul) ≤ v i₀ (2 * n) - v i₀ (2 * n + 1)

lemma satisfiesSymmetryBreaking_iff (N : FullHeapTree) (vLo vUp : ℝ)
    (y : AssignMap d) (v : Fin nData → ℕ → ℝ) (i₀ : Fin nData) :
    SatisfiesSymmetryBreaking N vLo vUp y v i₀ ↔
      ∀ n ∈ N.perfectRoots, n ∈ N.nonterminals →
        (vLo - vUp) * (1 - y n .add - y n .mul) ≤ v i₀ (2 * n) - v i₀ (2 * n + 1) :=
  Iff.rfl

end ImplicationAndSymmetry

end Papers.arxiv_2102_08351
