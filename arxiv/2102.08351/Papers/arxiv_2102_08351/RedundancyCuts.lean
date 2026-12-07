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

public import PaperLib.Optimization.BigM.MultiChoiceMerge
public import Papers.arxiv_2102_08351.TreeExtraction

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Redundancy-Eliminating Constraints and Lemma 2.4 (`lem:redundancy`)

Formalizes Section 2.4.3 (`\label{sec:redundancy}`), Appendix A.3 (`\label{sec:form-redun}`), and
**Lemma 2.4 (`lem:redundancy`)** of `arXiv:2102.08351v2` (sharpness edge cases and Figures 3–4
associativity witnesses appear in `AssociativityWitnesses.lean`):

- **Redundancy-eliminating constraints**: associativity cuts `(9a)--(9b)`, right-constant cut
  `(9c)` (`SatisfiesRightCstCut`), Cozad's right-constant exclusions `(21a)--(21c)`
  (`SatisfiesCozadRightCstCuts`), double-constant cut `(21d)`, and inverse unary cuts
  `(21e)--(21f)` (`SatisfiesCozadRedundancy` vs. `SatisfiesImprovedRedundancy`).
- **Lemma 2.4 (`lem:redundancy`)**: proves binary exactness (`rightCstCut_binary_set_eq`) and
  continuous-relaxation tightening via
  `Optimization.satisfiesMultiChoiceBigM_imp_disjoint_of_nonneg`, together with strict relaxation
  separation under the exact non-vacuity hypotheses (`rightCstCut_ssubset_cozadRightCstCuts_relax`).

## Main declarations

- `Papers.«arxiv-2102.08351».SatisfiesRightCstCut`,
  `Papers.«arxiv-2102.08351».SatisfiesCozadRightCstCuts`,
  `Papers.«arxiv-2102.08351».SatisfiesSharedRedundancyCuts`,
  `Papers.«arxiv-2102.08351».SatisfiesImprovedRedundancy`,
  `Papers.«arxiv-2102.08351».SatisfiesCozadRedundancy`.
- `Papers.«arxiv-2102.08351».rightCstCut_imp_cozadRightCstCuts`,
  `Papers.«arxiv-2102.08351».rightCstCut_binary_set_eq`,
  `Papers.«arxiv-2102.08351».rightCstCut_relax_subset`,
  `Papers.«arxiv-2102.08351».rightCstCut_ssubset_cozadRightCstCuts_relax`.

## Source correspondence

Corresponds to `main.tex`:
- Section 2.4.3 (`\label{sec:redundancy}`), `(9a)--(9c)`, `\label{lem:redundancy}`.
- Appendix A.3 (`\label{sec:form-redun}`), `(21a)--(21f)`.

## Formalization notes

- In Lemma 2.4 (`\label{lem:redundancy}`), the paper cites `\cref{cozad:redun2}-\cref{cozad:redun4}`
  (rendering `(21b)-(21d)`) for the constraints merged into `(9c)`, whereas the actual
  constraints in Appendix A.3 are `(21a)-(21c)` (`cozad:redun1`–`cozad:redun3`). Moreover,
  strict relaxation inclusion `(10b)` fails whenever `binSet P = ∅` (where `(7a)-(7b)` and
  `(18b)` force `y_{n}^{cst} = 0` at every node `n ∈ N`), whenever `P ⊆ {.add, .mul}`, and
  whenever `N = completeTree 1` with `.sub, .div ∉ P`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2102_08351

/-! ### Redundancy-eliminating constraints and Lemma 2.4 (`lem:redundancy`) -/

section RedundancyEliminating

variable {d : ℕ}

/-- Right-constant exclusion cut `(9c)` (`constr:redun1`): `y_{2n+1}^{cst} ≤ y_n^+ + y_n^*`
for every nonterminal `n ∉ T`. -/
def SatisfiesRightCstCut (N : FullHeapTree) (y : AssignMap d) : Prop :=
  ∀ n ∈ N.nonterminals, y (2 * n + 1) .cst ≤ y n .add + y n .mul

lemma satisfiesRightCstCut_iff {N : FullHeapTree} {y : AssignMap d} :
    SatisfiesRightCstCut N y ↔ ∀ n ∈ N.nonterminals, y (2 * n + 1) .cst ≤ y n .add + y n .mul :=
  Iff.rfl

/-- Cozad--Sahinidis (2018) right-constant exclusions `(21a)--(21c)`
(`cozad:redun1`–`cozad:redun3`):
- `(21a)`: `y_{2n+1}^{cst} + ∑_{o ∈ U} y_n^o ≤ 1`;
- `(21b)`: `y_{2n+1}^{cst} + y_n^- ≤ 1`;
- `(21c)`: `y_{2n+1}^{cst} + y_n^/ ≤ 1`. -/
def SatisfiesCozadRightCstCuts (N : FullHeapTree) (P : Finset (ExprOp d))
    (y : AssignMap d) : Prop :=
  (∀ n ∈ N.nonterminals, y (2 * n + 1) .cst + opSum y n (ExprOp.unSet P) ≤ 1) ∧
  (∀ n ∈ N.nonterminals, y (2 * n + 1) .cst + y n .sub ≤ 1) ∧
  (∀ n ∈ N.nonterminals, y (2 * n + 1) .cst + y n .div ≤ 1)

lemma satisfiesCozadRightCstCuts_iff {N : FullHeapTree} {P : Finset (ExprOp d)}
    {y : AssignMap d} :
    SatisfiesCozadRightCstCuts N P y ↔
      (∀ n ∈ N.nonterminals, y (2 * n + 1) .cst + opSum y n (ExprOp.unSet P) ≤ 1) ∧
      (∀ n ∈ N.nonterminals, y (2 * n + 1) .cst + y n .sub ≤ 1) ∧
      (∀ n ∈ N.nonterminals, y (2 * n + 1) .cst + y n .div ≤ 1) := Iff.rfl

/-- Double-constant and inverse-unary exclusions `(21d)--(21f)` (`cozad:redun4`–`cozad:redun6`),
shared by both Cozad--Sahinidis (2018) and the improved formulation. -/
def SatisfiesSharedRedundancyCuts (N : FullHeapTree) (P : Finset (ExprOp d))
    (y : AssignMap d) : Prop :=
  (∀ n ∈ N.nonterminals, y (2 * n) .cst + y (2 * n + 1) .cst ≤ 1) ∧
  (∀ n ∈ N.nonterminals, ∀ o o' : ExprOp d,
    o ∈ P → o' ∈ P → ExprOp.isInverseUnaryPair o o' → y n o + y (2 * n + 1) o' ≤ 1)

lemma satisfiesSharedRedundancyCuts_iff {N : FullHeapTree} {P : Finset (ExprOp d)}
    {y : AssignMap d} :
    SatisfiesSharedRedundancyCuts N P y ↔
      (∀ n ∈ N.nonterminals, y (2 * n) .cst + y (2 * n + 1) .cst ≤ 1) ∧
      (∀ n ∈ N.nonterminals, ∀ o o' : ExprOp d,
        o ∈ P → o' ∈ P → ExprOp.isInverseUnaryPair o o' → y n o + y (2 * n + 1) o' ≤ 1) := Iff.rfl

/-- Improved redundancy-eliminating system `(9a)--(9c)` together with `(21d)--(21f)`:
adds associativity cuts `(9a)`: `y_n^+ + y_{2n+1}^- ≤ 1` and `(9b)`: `y_n^* + y_{2n+1}^/ ≤ 1` for
`n ∈ N.nonterminals \ N.perfectRoots`, plus `SatisfiesRightCstCut` and
`SatisfiesSharedRedundancyCuts`. -/
def SatisfiesImprovedRedundancy (N : FullHeapTree) (P : Finset (ExprOp d))
    (y : AssignMap d) : Prop :=
  (∀ n ∈ N.nonterminals, n ∉ N.perfectRoots → y n .add + y (2 * n + 1) .sub ≤ 1) ∧
  (∀ n ∈ N.nonterminals, n ∉ N.perfectRoots → y n .mul + y (2 * n + 1) .div ≤ 1) ∧
  SatisfiesRightCstCut N y ∧
  SatisfiesSharedRedundancyCuts N P y

lemma satisfiesImprovedRedundancy_iff {N : FullHeapTree} {P : Finset (ExprOp d)}
    {y : AssignMap d} :
    SatisfiesImprovedRedundancy N P y ↔
      (∀ n ∈ N.nonterminals, n ∉ N.perfectRoots → y n .add + y (2 * n + 1) .sub ≤ 1) ∧
      (∀ n ∈ N.nonterminals, n ∉ N.perfectRoots → y n .mul + y (2 * n + 1) .div ≤ 1) ∧
      SatisfiesRightCstCut N y ∧
      SatisfiesSharedRedundancyCuts N P y := Iff.rfl

/-- Full Cozad--Sahinidis (2018) redundancy-eliminating system `(21a)--(21f)`. -/
def SatisfiesCozadRedundancy (N : FullHeapTree) (P : Finset (ExprOp d))
    (y : AssignMap d) : Prop :=
  SatisfiesCozadRightCstCuts N P y ∧ SatisfiesSharedRedundancyCuts N P y

lemma satisfiesCozadRedundancy_iff {N : FullHeapTree} {P : Finset (ExprOp d)}
    {y : AssignMap d} :
    SatisfiesCozadRedundancy N P y ↔
      SatisfiesCozadRightCstCuts N P y ∧ SatisfiesSharedRedundancyCuts N P y := Iff.rfl

/-- Partition of `binSet P` sum into `{.add, .mul}` plus `{.sub, .div}` for any `y` satisfying
`ZeroOutsideY N P y` at nonterminal `n`. -/
private lemma opSum_binSet_eq {N : FullHeapTree} {P : Finset (ExprOp d)} {y : AssignMap d}
    (hzero : ZeroOutsideY N P y) {n : ℕ} (hn : n ∈ N.nonterminals) :
    opSum y n (ExprOp.binSet P) = y n .add + y n .sub + y n .mul + y n .div := by
  have hsub : ExprOp.binSet P ⊆ ({.add, .sub, .mul, .div} : Finset (ExprOp d)) := by
    intro o ho
    have hb := (ExprOp.mem_binSet.mp ho).2
    cases o <;> simp at hb ⊢
  rw [opSum_def]
  have hsum := Finset.sum_subset hsub fun o ho_sub ho_not ↦ by
    apply hzero n o
    intro hmem
    rw [FullHeapTree.mem_validPairs] at hmem
    rcases hmem with ⟨_, hoO⟩ | ⟨ht, _⟩
    · rcases ExprOp.mem_opSet_iff.mp hoO with ⟨hoP, hbu⟩ | hl
      · rcases hbu with hb | hu
        · exact ho_not (ExprOp.mem_binSet.mpr ⟨hoP, hb⟩)
        · exfalso; cases o <;> simp at hu ho_sub
      · exfalso; cases o <;> simp at hl ho_sub
    · exact absurd hn
        (Finset.disjoint_left.mp (FullHeapTree.terminals_disjoint_nonterminals N) ht)
  rw [hsum, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_singleton]
  ring

/-- Helper simplex `Fin 5 → ℝ` aggregating the five mutually exclusive categories at `n`:
`0 ↦ opSum U`, `1 ↦ y n .sub`, `2 ↦ y n .div`, `3 ↦ 1 - opSum (B ∪ U)`,
`4 ↦ y n .add + y n .mul`. -/
private noncomputable def redunSimplex (P : Finset (ExprOp d)) (y : AssignMap d) (n : ℕ) :
    Fin 5 → ℝ
  | 0 => opSum y n (ExprOp.unSet P)
  | 1 => y n .sub
  | 2 => y n .div
  | 3 => 1 - opSum y n (ExprOp.binSet P ∪ ExprOp.unSet P)
  | 4 => y n .add + y n .mul

private lemma redunSimplex_sum_eq_one {N : FullHeapTree} {P : Finset (ExprOp d)} {y : AssignMap d}
    (hzero : ZeroOutsideY N P y) {n : ℕ} (hnt : n ∈ N.nonterminals) :
    ∑ i : Fin 5, redunSimplex P y n i = 1 := by
  rw [Fin.sum_univ_five]
  have hBU : opSum y n (ExprOp.binSet P ∪ ExprOp.unSet P) =
      opSum y n (ExprOp.binSet P) + opSum y n (ExprOp.unSet P) :=
    opSum_union_disjoint (ExprOp.disjoint_binSet_unSet P)
  have hbin := opSum_binSet_eq hzero hnt
  simp only [redunSimplex, hBU, hbin]
  ring

private lemma redunSimplex_nonneg {N : FullHeapTree} {P : Finset (ExprOp d)} {y : AssignMap d}
    (hy : IsValidRelaxY N P y) (h1 : SatisfiesAtMostOneOp N P y)
    {n : ℕ} (hnt : n ∈ N.nonterminals) (i : Fin 5) :
    0 ≤ redunSimplex P y n i := by
  have hn : n ∈ N.nodes := (FullHeapTree.mem_nonterminals.mp hnt).1
  fin_cases i
  · exact opSum_nonneg_of_relax hy n _
  · exact hy.nonneg n .sub
  · exact hy.nonneg n .div
  · have hle1 : opSum y n (ExprOp.binSet P ∪ ExprOp.unSet P) ≤ opSum y n (ExprOp.opSet P) := by
      rw [opSum_bin_un_add_leaf]
      exact le_add_of_nonneg_right (opSum_nonneg_of_relax hy n _)
    have := h1 n hn
    simp only [redunSimplex]
    linarith
  · exact add_nonneg (hy.nonneg n .add) (hy.nonneg n .mul)

private lemma opSum_subset_isBinary {N : FullHeapTree} {P : Finset (ExprOp d)} {y : AssignMap d}
    (hy : IsValidBinaryY N P y) (h1 : SatisfiesAtMostOneOp N P y) {n : ℕ} (hn : n ∈ N.nodes)
    {S : Finset (ExprOp d)} (hS : S ⊆ ExprOp.opSet P) :
    Optimization.IsBinary (opSum y n S) := by
  by_cases hex : ∃ o ∈ S, y n o = 1
  · obtain ⟨o, hoS, hyno⟩ := hex
    have hoO : o ∈ ExprOp.opSet P := hS hoS
    have hge : 1 ≤ opSum y n (ExprOp.opSet P) := by
      simpa [opSum_def, hyno] using
        Finset.single_le_sum (fun x _ ↦ hy.isValidRelaxY.nonneg n x) hoO
    have hact : isActiveNode y P n := le_antisymm (h1 n hn) hge
    have huniq := existsUnique_op_of_active hy h1 hn hact
    have hval : opSum y n S = 1 := by
      rw [opSum_def, Finset.sum_eq_single o]
      · exact hyno
      · intro x hxS hne
        by_contra hx0
        have hx1 : y n x = 1 := (hy.isBinary n x).eq_one_of_ne_zero hx0
        exact hne (huniq.unique ⟨hS hxS, hx1⟩ ⟨hoO, hyno⟩)
      · intro h; exact absurd hoS h
    rw [hval]
    exact Optimization.isBinary_one
  · have h0 : opSum y n S = 0 := by
      refine Finset.sum_eq_zero fun x hxS ↦ ?_
      rcases hy.isBinary n x with hx | hx
      · exact hx
      · exact absurd ⟨x, hxS, hx⟩ hex
    rw [h0]
    exact Optimization.isBinary_zero

private lemma redunSimplex_isSos1 {N : FullHeapTree} {P : Finset (ExprOp d)} {y : AssignMap d}
    (hy : IsValidBinaryY N P y) (h1 : SatisfiesAtMostOneOp N P y)
    {n : ℕ} (hnt : n ∈ N.nonterminals) :
    Optimization.IsSos1 (redunSimplex P y n) := by
  have hn : n ∈ N.nodes := (FullHeapTree.mem_nonterminals.mp hnt).1
  have hsum_one := redunSimplex_sum_eq_one hy.2 hnt
  refine ⟨fun i ↦ ?_, hsum_one⟩
  have hnonneg : ∀ k : Fin 5, 0 ≤ redunSimplex P y n k :=
    redunSimplex_nonneg hy.isValidRelaxY h1 hnt
  fin_cases i
  · exact opSum_subset_isBinary hy h1 hn fun o ho ↦
      ExprOp.mem_opSet_iff.mpr
        (Or.inl ⟨(ExprOp.mem_unSet.mp ho).1, Or.inr (ExprOp.mem_unSet.mp ho).2⟩)
  · exact hy.isBinary n .sub
  · exact hy.isBinary n .div
  · have hBU_bin : Optimization.IsBinary (opSum y n (ExprOp.binSet P ∪ ExprOp.unSet P)) :=
      opSum_subset_isBinary hy h1 hn Finset.subset_union_left
    rcases hBU_bin with h0 | h1v
    · simp only [redunSimplex, h0, sub_zero]
      exact Optimization.isBinary_one
    · simp only [redunSimplex, h1v, sub_self]
      exact Optimization.isBinary_zero
  · have hsum_add_mul : y n .add + y n .mul ≤ 1 := by
      have h0 := hnonneg 0
      have h1v := hnonneg 1
      have h2 := hnonneg 2
      have h3 := hnonneg 3
      dsimp only [redunSimplex] at h0 h1v h2 h3
      rw [Fin.sum_univ_five] at hsum_one
      dsimp only [redunSimplex] at hsum_one
      linarith
    rcases hy.isBinary n .add with ha | ha <;>
      rcases hy.isBinary n .mul with hm | hm
    · simp only [redunSimplex, ha, hm, add_zero]; exact Optimization.isBinary_zero
    · simp only [redunSimplex, ha, hm, zero_add]; exact Optimization.isBinary_one
    · simp only [redunSimplex, ha, hm, add_zero]; exact Optimization.isBinary_one
    · exfalso; linarith

private lemma redun_multiChoice_iff {N : FullHeapTree} {P : Finset (ExprOp d)} {y : AssignMap d}
    (hzero : ZeroOutsideY N P y) {n : ℕ} (hnt : n ∈ N.nonterminals) :
    Optimization.SatisfiesMultiChoiceBigM ({0, 1, 2, 3} : Finset (Fin 5)) (fun _ ↦ 0) 1
        (y (2 * n + 1) .cst) (redunSimplex P y n) ↔
      y (2 * n + 1) .cst ≤ y n .add + y n .mul := by
  rw [Optimization.satisfiesMultiChoiceBigM_iff]
  have hsum : ∑ i ∈ ({0, 1, 2, 3} : Finset (Fin 5)), redunSimplex P y n i =
      1 - (y n .add + y n .mul) := by
    have hall := redunSimplex_sum_eq_one hzero hnt
    rw [Fin.sum_univ_five] at hall
    have h4 : redunSimplex P y n 4 = y n .add + y n .mul := rfl
    have hset : ∑ i ∈ ({0, 1, 2, 3} : Finset (Fin 5)), redunSimplex P y n i =
        redunSimplex P y n 0 + redunSimplex P y n 1 + redunSimplex P y n 2 +
          redunSimplex P y n 3 := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      ring
    linarith
  have hw0 : (∑ i ∈ ({0, 1, 2, 3} : Finset (Fin 5)), (0 : ℝ) * redunSimplex P y n i) = 0 := by
    simp
  simp only [hw0, zero_add, hsum]
  constructor <;> intro h <;> linarith

private lemma redun_disjoint_iff {N : FullHeapTree} {P : Finset (ExprOp d)} {y : AssignMap d}
    (himp : SatisfiesImprovedTree N P y) (hy : IsValidRelaxY N P y)
    {n : ℕ} (hnt : n ∈ N.nonterminals) :
    Optimization.SatisfiesDisjointBigM ({0, 1, 2, 3} : Finset (Fin 5)) (fun _ ↦ 0) 1
        (y (2 * n + 1) .cst) (redunSimplex P y n) ↔
      y (2 * n + 1) .cst + opSum y n (ExprOp.unSet P) ≤ 1 ∧
      y (2 * n + 1) .cst + y n .sub ≤ 1 ∧
      y (2 * n + 1) .cst + y n .div ≤ 1 := by
  rw [Optimization.satisfiesDisjointBigM_iff]
  have h7a := himp.2.2.1 n hnt
  have hauto : y (2 * n + 1) .cst ≤ opSum y n (ExprOp.binSet P ∪ ExprOp.unSet P) := by
    rw [h7a]
    exact Finset.single_le_sum (fun x _ ↦ hy.nonneg (2 * n + 1) x)
      (ExprOp.mem_opSet_iff.mpr (Or.inr ExprOp.isLeaf_cst))
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have h0 := h 0 (by decide)
      simp only [redunSimplex, zero_mul, zero_add] at h0
      linarith
    · have h1 := h 1 (by decide)
      simp only [redunSimplex, zero_mul, zero_add] at h1
      linarith
    · have h2 := h 2 (by decide)
      simp only [redunSimplex, zero_mul, zero_add] at h2
      linarith
  · rintro ⟨ha, hb, hc⟩ i hi
    fin_cases i
    · simp only [redunSimplex, zero_mul, zero_add]; linarith
    · simp only [redunSimplex, zero_mul, zero_add]; linarith
    · simp only [redunSimplex, zero_mul, zero_add]; linarith
    · simp only [redunSimplex, zero_mul, zero_add]; linarith
    · simp at hi

/-- **Lemma 2.4 (`lem:redundancy`)** continuous forward inclusion: on any relaxation point
satisfying `SatisfiesImprovedTree`, `(9c)` implies `(21a)--(21c)`, proved directly via
`Optimization.satisfiesMultiChoiceBigM_imp_disjoint_of_nonneg`. -/
theorem rightCstCut_imp_cozadRightCstCuts {N : FullHeapTree} {P : Finset (ExprOp d)}
    {y : AssignMap d} (hy : IsValidRelaxY N P y) (himp : SatisfiesImprovedTree N P y)
    (h9c : SatisfiesRightCstCut N y) :
    SatisfiesCozadRightCstCuts N P y := by
  have hpoint : ∀ n ∈ N.nonterminals,
      y (2 * n + 1) .cst + opSum y n (ExprOp.unSet P) ≤ 1 ∧
      y (2 * n + 1) .cst + y n .sub ≤ 1 ∧
      y (2 * n + 1) .cst + y n .div ≤ 1 := by
    intro n hnt
    rw [← redun_disjoint_iff himp hy hnt]
    refine Optimization.satisfiesMultiChoiceBigM_imp_disjoint_of_nonneg
      (fun _ _ ↦ by norm_num) (fun i _ ↦ redunSimplex_nonneg hy himp.1 hnt i) ?_
    rw [redun_multiChoice_iff hy.2 hnt]
    exact h9c n hnt
  exact ⟨fun n hn ↦ (hpoint n hn).1, fun n hn ↦ (hpoint n hn).2.1, fun n hn ↦ (hpoint n hn).2.2⟩

/-- **Lemma 2.4 (`lem:redundancy`)** binary equivalence (`(10a)`): over binary points satisfying
`SatisfiesImprovedTree`, `(9c)` and `(21a)--(21c)` cut out the identical feasible set. -/
theorem rightCstCut_binary_set_eq (N : FullHeapTree) (P : Finset (ExprOp d)) :
    {y : AssignMap d | IsValidBinaryY N P y ∧ SatisfiesImprovedTree N P y ∧
        SatisfiesRightCstCut N y} =
      {y : AssignMap d | IsValidBinaryY N P y ∧ SatisfiesImprovedTree N P y ∧
        SatisfiesCozadRightCstCuts N P y} := by
  ext y
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  rintro hy himp
  constructor
  · exact rightCstCut_imp_cozadRightCstCuts hy.isValidRelaxY himp
  · intro hcoz n hnt
    rw [← redun_multiChoice_iff hy.2 hnt,
      Optimization.satisfiesMultiChoiceBigM_iff_disjoint_of_isSos1 (by simp)
        (redunSimplex_isSos1 hy himp.1 hnt) (fun _ _ ↦ by norm_num),
      redun_disjoint_iff himp hy.isValidRelaxY hnt]
    exact ⟨hcoz.1 n hnt, hcoz.2.1 n hnt, hcoz.2.2 n hnt⟩

/-- Relaxation inclusion `(10b)` (`⊆` direction of **Lemma 2.4**). -/
theorem rightCstCut_relax_subset (N : FullHeapTree) (P : Finset (ExprOp d)) :
    {y : AssignMap d | IsValidRelaxY N P y ∧ SatisfiesImprovedTree N P y ∧
        SatisfiesRightCstCut N y} ⊆
      {y : AssignMap d | IsValidRelaxY N P y ∧ SatisfiesImprovedTree N P y ∧
        SatisfiesCozadRightCstCuts N P y} :=
  fun _ ⟨hy, himp, h9c⟩ ↦ ⟨hy, himp, rightCstCut_imp_cozadRightCstCuts hy himp h9c⟩

private lemma leaf_mem_validPairs_of_mem_nodes {N : FullHeapTree} (P : Finset (ExprOp d))
    {m : ℕ} (hm : m ∈ N.nodes) {o : ExprOp d} (ho : o.isLeaf = true) :
    (m, o) ∈ N.validPairs P := by
  by_cases ht : m ∈ N.terminals
  · exact FullHeapTree.mem_validPairs.mpr (Or.inr ⟨ht, ExprOp.mem_leafSet.mpr ho⟩)
  · have hnt : m ∈ N.nonterminals := by
      rw [FullHeapTree.mem_nonterminals]; rw [FullHeapTree.mem_terminals] at ht
      exact ⟨hm, not_not.mp fun h ↦ ht ⟨hm, h⟩⟩
    exact FullHeapTree.mem_validPairs.mpr (Or.inl ⟨hnt, ExprOp.mem_opSet_iff.mpr (Or.inr ho)⟩)

/-- **Lemma 2.4 (`lem:redundancy`)** strict continuous-relaxation tightening (`⊂`, `(10b)`)
under the exact necessary and sufficient non-vacuity hypotheses: `1 ≤ d`, `1 ∈ N.nonterminals`,
and either `.sub ∈ P ∨ .div ∈ P` or `(.add ∈ P ∨ .mul ∈ P) ∧ (unSet P).Nonempty` at depth `≥ 2`. -/
theorem rightCstCut_ssubset_cozadRightCstCuts_relax {N : FullHeapTree} {P : Finset (ExprOp d)}
    (hd : 1 ≤ d) (hn1 : 1 ∈ N.nonterminals)
    (hnonvac : (.sub ∈ P ∨ .div ∈ P) ∨
      ((.add ∈ P ∨ .mul ∈ P) ∧ (ExprOp.unSet P).Nonempty ∧
        (2 ∈ N.nonterminals ∨ 3 ∈ N.nonterminals))) :
    {y : AssignMap d | IsValidRelaxY N P y ∧ SatisfiesImprovedTree N P y ∧
        SatisfiesRightCstCut N y} ⊂
      {y : AssignMap d | IsValidRelaxY N P y ∧ SatisfiesImprovedTree N P y ∧
        SatisfiesCozadRightCstCuts N P y} := by
  classical
  refine Set.ssubset_iff_subset_ne.mpr ⟨rightCstCut_relax_subset N P, fun heq ↦ ?_⟩
  let x0 : ExprOp d := ExprOp.var ⟨0, hd⟩
  have h1_nodes : 1 ∈ N.nodes := N.one_mem
  have h2_nodes : 2 ∈ N.nodes := (FullHeapTree.mem_nonterminals_iff_children.mp hn1).2.1
  have h3_nodes : 3 ∈ N.nodes := (FullHeapTree.mem_nonterminals_iff_children.mp hn1).2.2
  have hleaf_x0 : x0 ∈ ExprOp.leafSet d := ExprOp.mem_leafSet.mpr (ExprOp.isLeaf_var _)
  have hleaf_cst : ExprOp.cst ∈ ExprOp.leafSet d := ExprOp.mem_leafSet.mpr ExprOp.isLeaf_cst
  rcases hnonvac with hsub_div | ⟨hadd_mul, ⟨u0, hu0_mem⟩, hdepth2⟩
  · obtain ⟨b0, hb0B, hb0_sd⟩ : ∃ b0 ∈ ExprOp.binSet P, b0 = .sub ∨ b0 = .div := by
      rcases hsub_div with hs | hd0
      · exact ⟨.sub, ExprOp.mem_binSet.mpr ⟨hs, rfl⟩, Or.inl rfl⟩
      · exact ⟨.div, ExprOp.mem_binSet.mpr ⟨hd0, rfl⟩, Or.inr rfl⟩
    have hb0_ne_add : b0 ≠ .add := by rcases hb0_sd with rfl | rfl <;> simp
    have hb0_ne_mul : b0 ≠ .mul := by rcases hb0_sd with rfl | rfl <;> simp
    let y : AssignMap d := fun n o ↦
      if (n = 1 ∧ (o = b0 ∨ o = x0)) ∨ (n = 2 ∧ o = x0) ∨ (n = 3 ∧ o = .cst) then (1 / 2 : ℝ)
      else 0
    have hy_relax : IsValidRelaxY N P y := by
      refine ⟨fun p _ ↦ ?_, fun n o hnot ↦ ?_⟩
      · dsimp only [y]; split_ifs <;> norm_num
      · dsimp only [y]; split_ifs with h
        · exfalso
          rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnot (FullHeapTree.mem_validPairs.mpr (Or.inl ⟨hn1, Finset.mem_union_left _
              (Finset.mem_union_left _ hb0B)⟩))
          · exact hnot (leaf_mem_validPairs_of_mem_nodes P h1_nodes (ExprOp.isLeaf_var _))
          · exact hnot (leaf_mem_validPairs_of_mem_nodes P h2_nodes (ExprOp.isLeaf_var _))
          · exact hnot (leaf_mem_validPairs_of_mem_nodes P h3_nodes ExprOp.isLeaf_cst)
        · rfl
    have hy_U : ∀ n, opSum y n (ExprOp.unSet P) = 0 := fun n ↦
      Finset.sum_eq_zero fun o ho ↦ by
        have hu := (ExprOp.mem_unSet.mp ho).2
        dsimp only [y]; split_ifs with h
        · rcases h with ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
          · rcases hb0_sd with rfl | rfl <;> simp at hu
          · simp [x0] at hu
          · simp [x0] at hu
          · simp at hu
        · rfl
    have hy_B : ∀ n, opSum y n (ExprOp.binSet P) = if n = 1 then 1 / 2 else 0 := fun n ↦ by
      rw [opSum_def]
      by_cases hn : n = 1
      · subst hn; rw [Finset.sum_eq_single b0]
        · simp [y]
        · intro o hoB ho; dsimp only [y]; split_ifs with h
          · rcases h with ⟨_, h1 | h2⟩ | ⟨h12, _⟩ | ⟨h13, _⟩
            · exact absurd h1 ho
            · have hb := (ExprOp.mem_binSet.mp hoB).2; rw [h2] at hb; simp [x0] at hb
            · omega
            · omega
          · rfl
        · intro h; exact absurd hb0B h
      · simp only [hn, ↓reduceIte]
        exact Finset.sum_eq_zero fun o ho ↦ by
          have hb := (ExprOp.mem_binSet.mp ho).2
          dsimp only [y]; split_ifs with h
          · rcases h with ⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact absurd h1 hn
            · simp [x0] at hb
            · simp at hb
          · rfl
    have hy_O : ∀ n, opSum y n (ExprOp.opSet P) =
        if n = 1 then 1 else if n = 2 ∨ n = 3 then 1 / 2 else 0 := by
      intro n
      rw [opSum_opSet_eq, hy_B n, hy_U n, opSum_def]
      by_cases h1 : n = 1
      · subst h1
        have hx0_sum : ∑ o ∈ ExprOp.leafSet d, y 1 o = 1 / 2 := by
          rw [Finset.sum_eq_single x0]
          · simp [y]
          · intro o hoL ho; dsimp only [y]; split_ifs with h
            · rcases h with ⟨_, rfl | h2⟩ | ⟨h12, _⟩ | ⟨h13, _⟩
              · have hl := ExprOp.mem_leafSet.mp hoL
                rcases hb0_sd with rfl | rfl <;> simp at hl
              · exact absurd h2 ho
              · omega
              · omega
            · rfl
          · intro h; exact absurd hleaf_x0 h
        rw [hx0_sum]; norm_num
      · by_cases h2 : n = 2
        · subst h2
          have hx0_sum : ∑ o ∈ ExprOp.leafSet d, y 2 o = 1 / 2 := by
            rw [Finset.sum_eq_single x0]
            · simp [y]
            · intro o _ ho; dsimp only [y]; split_ifs with h
              · rcases h with ⟨h21, _⟩ | ⟨_, h2⟩ | ⟨h23, _⟩
                · omega
                · exact absurd h2 ho
                · omega
              · rfl
            · intro h; exact absurd hleaf_x0 h
          rw [hx0_sum]; norm_num
        · by_cases h3 : n = 3
          · subst h3
            have hcst_sum : ∑ o ∈ ExprOp.leafSet d, y 3 o = 1 / 2 := by
              rw [Finset.sum_eq_single ExprOp.cst]
              · simp [y]
              · intro o _ ho; dsimp only [y]; split_ifs with h
                · rcases h with ⟨h31, _⟩ | ⟨h32, _⟩ | ⟨_, h3⟩
                  · omega
                  · omega
                  · exact absurd h3 ho
                · rfl
              · intro h; exact absurd hleaf_cst h
            rw [hcst_sum]; norm_num
          · simp only [h1, h2, h3, or_self, ↓reduceIte]
            have hzero : ∑ o ∈ ExprOp.leafSet d, y n o = 0 :=
              Finset.sum_eq_zero fun o _ ↦ by dsimp only [y]; simp [h1, h2, h3]
            rw [hzero]; norm_num
    have himp : SatisfiesImprovedTree N P y := by
      refine ⟨fun n _ ↦ ?_, ?_, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
      · rw [hy_O]; split_ifs <;> norm_num
      · rw [satisfiesAtLeastOneVar_def]
        have h1_ge : (1 / 2 : ℝ) ≤ ∑ j : Fin d, y 1 (.var j) := by
          have := Finset.single_le_sum (fun j _ ↦ hy_relax.nonneg 1 (.var j))
            (Finset.mem_univ (⟨0, hd⟩ : Fin d))
          have hy1 : y 1 x0 = 1 / 2 := by simp [y]
          linarith
        have h2_ge : (1 / 2 : ℝ) ≤ ∑ j : Fin d, y 2 (.var j) := by
          have := Finset.single_le_sum (fun j _ ↦ hy_relax.nonneg 2 (.var j))
            (Finset.mem_univ (⟨0, hd⟩ : Fin d))
          have hy2 : y 2 x0 = 1 / 2 := by simp [y]
          linarith
        have h12_le : (∑ j : Fin d, y 1 (.var j)) + (∑ j : Fin d, y 2 (.var j)) ≤
            ∑ n ∈ N.nodes, ∑ j : Fin d, y n (.var j) := by
          have hpair : ({1, 2} : Finset ℕ) ⊆ N.nodes := by
            intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl <;> assumption
          have hsum : ∑ n ∈ ({1, 2} : Finset ℕ), ∑ j : Fin d, y n (.var j) ≤
              ∑ n ∈ N.nodes, ∑ j : Fin d, y n (.var j) :=
            Finset.sum_le_sum_of_subset_of_nonneg hpair
              fun n _ _ ↦ Finset.sum_nonneg fun j _ ↦ hy_relax.nonneg n (.var j)
          rw [Finset.sum_pair (by decide)] at hsum
          exact hsum
        linarith
      · rw [opSum_union_disjoint (ExprOp.disjoint_binSet_unSet P), hy_B, hy_U, hy_O]
        have hpos := N.pos_mem n (FullHeapTree.mem_nonterminals.mp hn).1
        rcases eq_or_ne n 1 with rfl | h1
        · norm_num
        · have hne0 : n ≠ 0 := by omega
          have h23_1 : 2 * n + 1 ≠ 2 ∧ 2 * n + 1 ≠ 3 := ⟨by omega, by omega⟩
          simp [h1, hne0, h23_1.1, h23_1.2]
      · rw [hy_B, hy_O]
        have hpos := N.pos_mem n (FullHeapTree.mem_nonterminals.mp hn).1
        rcases eq_or_ne n 1 with rfl | h1
        · norm_num
        · have h23_0 : 2 * n ≠ 2 ∧ 2 * n ≠ 3 := ⟨by omega, by omega⟩
          simp [h1, h23_0.1, h23_0.2]
    have hcoz : SatisfiesCozadRightCstCuts N P y := by
      refine ⟨fun n _ ↦ ?_, fun n _ ↦ ?_, fun n _ ↦ ?_⟩
      · rw [hy_U]; dsimp only [y]; split_ifs <;> norm_num
      · dsimp only [y]; split_ifs <;> norm_num
      · dsimp only [y]; split_ifs <;> norm_num
    have h9c : y ∈ {y : AssignMap d | IsValidRelaxY N P y ∧ SatisfiesImprovedTree N P y ∧
        SatisfiesRightCstCut N y} := by rw [heq]; exact ⟨hy_relax, himp, hcoz⟩
    have h1cut := h9c.2.2 1 hn1
    have hy3c : y 3 .cst = 1 / 2 := by simp [y]
    have hy1am : y 1 .add = 0 ∧ y 1 .mul = 0 :=
      ⟨by simp [y, hb0_ne_add.symm], by simp [y, hb0_ne_mul.symm]⟩
    linarith [hy1am.1, hy1am.2]
  · obtain ⟨b0, hb0_mem, hb0_am⟩ : ∃ b0 ∈ ExprOp.binSet P, b0 = .add ∨ b0 = .mul := by
      rcases hadd_mul with h | h
      · exact ⟨.add, ExprOp.mem_binSet.mpr ⟨h, rfl⟩, Or.inl rfl⟩
      · exact ⟨.mul, ExprOp.mem_binSet.mpr ⟨h, rfl⟩, Or.inr rfl⟩
    have hu0_unary : u0.isUnary = true := (ExprOp.mem_unSet.mp hu0_mem).2
    have hu0_ne_x0 : u0 ≠ x0 := fun h ↦ by rw [h] at hu0_unary; simp [x0] at hu0_unary
    have hu0_ne_cst : u0 ≠ .cst := fun h ↦ by rw [h] at hu0_unary; simp at hu0_unary
    have hadd_ne_u0 : ExprOp.add ≠ u0 := fun h ↦ by rw [← h] at hu0_unary; simp at hu0_unary
    have hmul_ne_u0 : ExprOp.mul ≠ u0 := fun h ↦ by rw [← h] at hu0_unary; simp at hu0_unary
    have hdepth2_witness : ∀ k sib r : ℕ,
        (k = 2 ∧ sib = 3 ∧ r = 5 ∨ k = 3 ∧ sib = 2 ∧ r = 7) →
        k ∈ N.nonterminals → sib ∈ N.nodes → r ∈ N.nodes → False := by
      intro k sib r hksr hknt hsib_nodes hr_nodes
      have hks_ne : k ≠ sib := by omega
      have h1k_ne : 1 ≠ k := by omega
      have h1s_ne : 1 ≠ sib := by omega
      have h1r_ne : 1 ≠ r := by omega
      have hkr_ne : k ≠ r := by omega
      have hsr_ne : sib ≠ r := by omega
      let y : AssignMap d := fun n o ↦
        if (n = 1 ∧ o = b0) ∨ (n = sib ∧ o = x0) then 1
        else if (n = k ∧ (o = u0 ∨ o = x0)) ∨ (n = r ∧ o = .cst) then (1 / 2 : ℝ)
        else 0
      have hy_relax : IsValidRelaxY N P y := by
        refine ⟨fun p _ ↦ ?_, fun n o hnot ↦ ?_⟩
        · dsimp only [y]; split_ifs <;> norm_num
        · dsimp only [y]; split_ifs with h1 h2
          · exfalso
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hnot (FullHeapTree.mem_validPairs.mpr (Or.inl ⟨hn1,
                Finset.mem_union_left _ (Finset.mem_union_left _ hb0_mem)⟩))
            · exact hnot (leaf_mem_validPairs_of_mem_nodes P hsib_nodes (ExprOp.isLeaf_var _))
          · exfalso
            rcases h2 with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
            · exact hnot (FullHeapTree.mem_validPairs.mpr (Or.inl ⟨hknt,
                Finset.mem_union_left _ (Finset.mem_union_right _ hu0_mem)⟩))
            · exact hnot (leaf_mem_validPairs_of_mem_nodes P
                (FullHeapTree.mem_nonterminals.mp hknt).1 (ExprOp.isLeaf_var _))
            · exact hnot (leaf_mem_validPairs_of_mem_nodes P hr_nodes ExprOp.isLeaf_cst)
          · rfl
      have hy_B : ∀ n, opSum y n (ExprOp.binSet P) = if n = 1 then 1 else 0 := fun n ↦ by
        rw [opSum_def]
        by_cases h1 : n = 1
        · subst h1; rw [Finset.sum_eq_single b0]
          · simp [y]
          · intro o _ ho; dsimp only [y]; split_ifs with h1 h2
            · rcases h1 with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact absurd h ho; omega]
            · rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
            · rfl
          · intro h; exact absurd hb0_mem h
        · simp only [h1, ↓reduceIte]
          exact Finset.sum_eq_zero fun o hoB ↦ by
            have hb := (ExprOp.mem_binSet.mp hoB).2
            dsimp only [y]; split_ifs with hA hB
            · rcases hA with ⟨h1', _⟩ | ⟨_, rfl⟩
              · exact absurd h1' h1
              · simp [x0] at hb
            · rcases hB with ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩
              · exact absurd hb (by rw [ExprOp.isBinary_eq_false_of_isUnary hu0_unary]; decide)
              · simp [x0] at hb
              · simp at hb
            · rfl
      have hy_U : ∀ n, opSum y n (ExprOp.unSet P) = if n = k then 1 / 2 else 0 := fun n ↦ by
        rw [opSum_def]
        by_cases hk : n = k
        · rw [hk]; simp only [↓reduceIte]; rw [Finset.sum_eq_single u0]
          · simp [y, h1k_ne.symm, hks_ne]
          · intro o hoU ho; dsimp only [y]; split_ifs with hA hB
            · rcases hA with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
            · rcases hB with ⟨_, h | rfl⟩ | ⟨h, _⟩
              · exact absurd h ho
              · have hu := (ExprOp.mem_unSet.mp hoU).2; simp [x0] at hu
              · omega
            · rfl
          · intro h; exact absurd hu0_mem h
        · simp only [hk, ↓reduceIte]
          exact Finset.sum_eq_zero fun o hoU ↦ by
            have hu := (ExprOp.mem_unSet.mp hoU).2
            dsimp only [y]; split_ifs with hA hB
            · rcases hA with ⟨_, rfl⟩ | ⟨_, rfl⟩
              · exact absurd hu (by rw [ExprOp.isUnary_eq_false_of_isBinary
                  (ExprOp.mem_binSet.mp hb0_mem).2]; decide)
              · simp [x0] at hu
            · rcases hB with ⟨hk', _⟩ | ⟨_, rfl⟩
              · exact absurd hk' hk
              · simp at hu
            · rfl
      have hy_O : ∀ n, opSum y n (ExprOp.opSet P) =
          if n = 1 ∨ n = k ∨ n = sib then 1 else if n = r then 1 / 2 else 0 := by
        intro n
        rw [opSum_opSet_eq, hy_B n, hy_U n, opSum_def]
        by_cases h1 : n = 1
        · rw [h1]
          have hL : ∑ o ∈ ExprOp.leafSet d, y 1 o = 0 :=
            Finset.sum_eq_zero fun o ho ↦ by
              dsimp only [y]; split_ifs with hA hB
              · rcases hA with ⟨_, rfl⟩ | ⟨h, _⟩
                · have hl := ExprOp.mem_leafSet.mp ho
                  exact absurd hl (by rw [ExprOp.isLeaf_eq_false_of_isBinary
                    (ExprOp.mem_binSet.mp hb0_mem).2]; decide)
                · omega
              · rcases hB with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
              · rfl
          simp [h1k_ne, hL]
        · by_cases hk : n = k
          · rw [hk]
            have hL : ∑ o ∈ ExprOp.leafSet d, y k o = 1 / 2 := by
              rw [Finset.sum_eq_single x0]
              · simp [y, h1k_ne.symm, hks_ne, hu0_ne_x0.symm]
              · intro o hoL ho; dsimp only [y]; split_ifs with hA hB
                · rcases hA with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
                · rcases hB with ⟨_, h | h⟩ | ⟨h, _⟩
                  · rw [h] at hoL
                    exact absurd (ExprOp.mem_leafSet.mp hoL)
                      (by rw [ExprOp.isLeaf_eq_false_of_isUnary hu0_unary]; decide)
                  · exact absurd h ho
                  · omega
                · rfl
              · intro h; exact absurd hleaf_x0 h
            simp [h1k_ne.symm, hL]; norm_num
          · by_cases hsib : n = sib
            · rw [hsib]
              have hL : ∑ o ∈ ExprOp.leafSet d, y sib o = 1 := by
                rw [Finset.sum_eq_single x0]
                · simp [y]
                · intro o _ ho; dsimp only [y]; split_ifs with hA hB
                  · rcases hA with ⟨h, _⟩ | ⟨_, h⟩ <;> [omega; exact absurd h ho]
                  · rcases hB with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
                  · rfl
                · intro h; exact absurd hleaf_x0 h
              simp [h1s_ne.symm, hks_ne.symm, hL]
            · by_cases hr : n = r
              · rw [hr]
                have hL : ∑ o ∈ ExprOp.leafSet d, y r o = 1 / 2 := by
                  rw [Finset.sum_eq_single ExprOp.cst]
                  · simp [y, h1r_ne.symm, hsr_ne.symm, hu0_ne_cst.symm]
                  · intro o _ ho; dsimp only [y]; split_ifs with hA hB
                    · rcases hA with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
                    · rcases hB with ⟨h, _⟩ | ⟨_, h⟩ <;> [omega; exact absurd h ho]
                    · rfl
                  · intro h; exact absurd hleaf_cst h
                simp [h1r_ne.symm, hkr_ne.symm, hsr_ne.symm, hL]
              · simp only [h1, hk, hsib, hr, or_self, ↓reduceIte]
                have hL : ∑ o ∈ ExprOp.leafSet d, y n o = 0 :=
                  Finset.sum_eq_zero fun o _ ↦ by dsimp only [y]; simp [h1, hk, hsib, hr]
                rw [hL]; norm_num
      have himp : SatisfiesImprovedTree N P y := by
        refine ⟨fun n _ ↦ ?_, ?_, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
        · rw [hy_O]; split_ifs <;> norm_num
        · rw [satisfiesAtLeastOneVar_def]
          have hs_ge : (1 : ℝ) ≤ ∑ j : Fin d, y sib (.var j) := by
            have := Finset.single_le_sum (fun j _ ↦ hy_relax.nonneg sib (.var j))
              (Finset.mem_univ (⟨0, hd⟩ : Fin d))
            have hys : y sib x0 = 1 := by simp [y]
            linarith
          have hle := Finset.single_le_sum
            (fun n _ ↦ Finset.sum_nonneg (s := Finset.univ)
              fun j _ ↦ hy_relax.nonneg n (.var j)) hsib_nodes
          linarith
        · rw [opSum_union_disjoint (ExprOp.disjoint_binSet_unSet P), hy_B, hy_U, hy_O]
          have hpos := N.pos_mem n (FullHeapTree.mem_nonterminals.mp hn).1
          rcases eq_or_ne n 1 with rfl | h1
          · rcases hksr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num
          · rcases eq_or_ne n k with rfl | hk
            · rcases hksr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num
            · have hne21 : n ≠ 0 ∧ 2 * n + 1 ≠ k ∧ 2 * n + 1 ≠ sib ∧ 2 * n + 1 ≠ r := by
                refine ⟨by omega, by omega, by omega, by omega⟩
              simp [h1, hk, hne21.1, hne21.2.1, hne21.2.2.1, hne21.2.2.2]
        · rw [hy_B, hy_O]
          have hpos := N.pos_mem n (FullHeapTree.mem_nonterminals.mp hn).1
          rcases eq_or_ne n 1 with rfl | h1
          · rcases hksr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num
          · have hne2 : 2 * n ≠ 1 ∧ 2 * n ≠ k ∧ 2 * n ≠ sib ∧ 2 * n ≠ r := by omega
            simp [h1, hne2.1, hne2.2.1, hne2.2.2.1, hne2.2.2.2]
      have hcoz : SatisfiesCozadRightCstCuts N P y := by
        have hpos := fun {m} (hm : m ∈ N.nonterminals) ↦
          N.pos_mem m (FullHeapTree.mem_nonterminals.mp hm).1
        have hc1_of : ∀ n ∈ N.nonterminals,
            ¬ (2 * n + 1 = 1 ∧ (ExprOp.cst : ExprOp d) = b0 ∨
                2 * n + 1 = sib ∧ (ExprOp.cst : ExprOp d) = x0) := by
          intro n hn; have := hpos hn
          rintro (⟨h2, _⟩ | ⟨_, h2⟩) <;> [omega; simp [x0] at h2]
        have h21_ne_r : ∀ n ∈ N.nonterminals, n ≠ k → 2 * n + 1 ≠ r := fun n _ hnk ↦ by omega
        refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
        · have := hpos hn
          rw [hy_U]; dsimp only [y]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (hc1_of n hn))]
          by_cases hnk : n = k
          · have h2r : 2 * n + 1 = r := by omega
            rw [h2r, hnk]
            simp [hu0_ne_cst.symm]; norm_num
          · have h2nr := h21_ne_r n hn hnk
            simp only [hnk, h2nr, ↓reduceIte]
            split_ifs <;> norm_num
        · have hb_ne_sub : b0 ≠ .sub := by rcases hb0_am with rfl | rfl <;> simp
          have hsub0 : y n .sub = 0 := by
            dsimp only [y]
            rw [ite_eq_right_iff.mpr (by
              rintro (⟨_, h⟩ | ⟨_, h⟩) <;> [exact absurd h hb_ne_sub.symm; simp [x0] at h]),
              ite_eq_right_iff.mpr (by
                rintro (⟨_, rfl | h⟩ | ⟨_, h⟩)
                · simp at hu0_unary
                · simp [x0] at h
                · simp at h)]
          rw [hsub0, add_zero]; dsimp only [y]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (hc1_of n hn))]; split_ifs <;> norm_num
        · have hb_ne_div : b0 ≠ .div := by rcases hb0_am with rfl | rfl <;> simp
          have hdiv0 : y n .div = 0 := by
            dsimp only [y]
            rw [ite_eq_right_iff.mpr (by
              rintro (⟨_, h⟩ | ⟨_, h⟩) <;> [exact absurd h hb_ne_div.symm; simp [x0] at h]),
              ite_eq_right_iff.mpr (by
                rintro (⟨_, rfl | h⟩ | ⟨_, h⟩)
                · simp at hu0_unary
                · simp [x0] at h
                · simp at h)]
          rw [hdiv0, add_zero]; dsimp only [y]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (hc1_of n hn))]; split_ifs <;> norm_num
      have h9c : y ∈ {y : AssignMap d | IsValidRelaxY N P y ∧ SatisfiesImprovedTree N P y ∧
          SatisfiesRightCstCut N y} := by
        rw [heq]; exact ⟨hy_relax, himp, hcoz⟩
      have hkcut := h9c.2.2 k hknt
      have hyrc : y r .cst = 1 / 2 := by
        dsimp only [y]
        have h1f : ¬ (r = 1 ∧ (ExprOp.cst : ExprOp d) = b0 ∨
            r = sib ∧ (ExprOp.cst : ExprOp d) = x0) := by
          rintro (⟨h, _⟩ | ⟨h, _⟩) <;> omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1f),
          ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr ⟨rfl, rfl⟩) h)]
      have hyka : y k .add = 0 := by simp [y, h1k_ne.symm, hks_ne, hadd_ne_u0]
      have hykm : y k .mul = 0 := by simp [y, h1k_ne.symm, hks_ne, hmul_ne_u0]
      have h2k1 : 2 * k + 1 = r := by omega
      rw [h2k1] at hkcut
      linarith
    rcases hdepth2 with h2nt | h3nt
    · exact hdepth2_witness 2 3 5 (Or.inl ⟨rfl, rfl, rfl⟩) h2nt h3_nodes
        (FullHeapTree.mem_nonterminals_iff_children.mp h2nt).2.2
    · exact hdepth2_witness 3 2 7 (Or.inr ⟨rfl, rfl, rfl⟩) h3nt h2_nodes
        (FullHeapTree.mem_nonterminals_iff_children.mp h3nt).2.2

end RedundancyEliminating

end Papers.arxiv_2102_08351
