module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khyodeno Mozhui, K. V. Krishna, "On the
   Representation Number of Bipartite Graphs", arXiv:2109.03458 (v1),
   https://arxiv.org/abs/2109.03458. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.WordRepresentable.Comparability
public import PaperLib.Order.Dimension.LexSum
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Tactic.FinCases
import Papers.arxiv_2109_03458.Algorithm

/-!
# Upper Bounds, Isolated-Vertex Equality, and Worked Example for Bipartite Graphs

Formalization of Section 3 Remark 3 (isolated-vertex deletion and equality), Example 1 (Figures 1
and 2), and Section 3.3 (Corollaries 1, 2, and 3, together with crown-graph tightness) of
`main.tex` (`arXiv:2109.03458v1`).

## Main declarations

- **Worked example (`Example 1`, Figures 1 and 2)**: `exampleOneGraph`,
  `exampleOneRelabeledGraph`, `exampleOneEquiv`, `exampleOneGraph_isBipartiteWith`,
  `exampleOneIso`, `exampleOneRelabeledPerm₁`, `exampleOneRelabeledPerm₂`,
  `exampleOneRelabeledPerm₃`, `exampleOneRelabeledPerms`, `exampleOneRelabeledWord`,
  `exampleOnePerm₁`, `exampleOnePerm₂`, `exampleOnePerm₃`, `exampleOnePerms`, `exampleOneWord`,
  `exampleOneRelabeledWord_represents`, `exampleOneWord_represents`,
  `exampleOneGraph_isPermKRepresentable_three`, `exampleOneGraph_permRepNum_le_three`.
- **Isolated-vertex deletion and equality (`Remark 3`)**: `induce_compl_isPermKRepresentable`,
  `isPermKRepresentable_iff_induce_compl_isolated`, `isPermRepresentable_iff_induce_compl_isolated`,
  `permRepNum_induce_compl_le`, `permRepNum_le_max_induce_compl_isolated`,
  `permRepNum_eq_permRepNum_induce_compl_isolated`,
  `permRepNum_eq_permRepNum_induce_compl_isolated_of_ne_top`.
- **General bipartite upper bounds (`Corollary 1` and crown-graph sharpness)**:
  `bipartite_isPermKRepresentable_max`, `bipartite_isPermRepresentable`,
  `bipartite_permRepNum_le_max`, `bipartite_repNum_le_max`, `bipartite_permRepNum_le`,
  `bipartite_permRepNum_le_min_of_card_le`, `bipartite_repNum_le`,
  `bipartite_permRepNum_tight_crownGraph`, `exists_bipartition_crownGraph_permRepNum_eq`.
- **Poset dimension upper bound (`Corollary 2`)**: `bipartite_posetDim_le_max`,
  `bipartite_posetDim_le`, `bipartite_posetDim_le_min_of_card_le`.
- **Universal-vertex refinement (`Corollary 3`)**:
  `bipartite_permRepNum_le_sub_add_of_not_isolated`,
  `bipartite_isPermKRepresentable_max_sub_add`, `bipartite_permRepNum_le_max_sub_add`,
  `bipartite_permRepNum_le_sub_add_of_lt`, `bipartite_repNum_le_max_sub_add`.

## Source correspondence

`main.tex` (`arXiv:2109.03458v1`):
- Section 3, Remark 3 (isolated-vertex deletion and equality): `induce_compl_isPermKRepresentable`,
  `isPermKRepresentable_iff_induce_compl_isolated`, `isPermRepresentable_iff_induce_compl_isolated`,
  `permRepNum_induce_compl_le`, `permRepNum_le_max_induce_compl_isolated`,
  `permRepNum_eq_permRepNum_induce_compl_isolated`,
  `permRepNum_eq_permRepNum_induce_compl_isolated_of_ne_top`.
- Section 3.1, Example 1 (Figures 1 and 2): `exampleOneGraph`,
  `exampleOneRelabeledGraph`, `exampleOneEquiv`, `exampleOneIso`, `exampleOneRelabeledWord`,
  `exampleOneWord`, `exampleOneRelabeledWord_represents`, `exampleOneWord_represents`,
  `exampleOneGraph_isPermKRepresentable_three`, `exampleOneGraph_permRepNum_le_three`.
- Section 3.3, Corollary 1 and crown-graph tightness:
  `bipartite_isPermKRepresentable_max`, `bipartite_isPermRepresentable`,
  `bipartite_permRepNum_le_max`, `bipartite_repNum_le_max`, `bipartite_permRepNum_le`,
  `bipartite_permRepNum_le_min_of_card_le`, `bipartite_repNum_le`,
  `bipartite_permRepNum_tight_crownGraph`, `exists_bipartition_crownGraph_permRepNum_eq`.
- Section 3.3, Corollary 2: `bipartite_posetDim_le_max`, `bipartite_posetDim_le`,
  `bipartite_posetDim_le_min_of_card_le`.
- Section 3.3, Corollary 3: `bipartite_permRepNum_le_sub_add_of_not_isolated`,
  `bipartite_isPermKRepresentable_max_sub_add`, `bipartite_permRepNum_le_max_sub_add`,
  `bipartite_permRepNum_le_sub_add_of_lt`, `bipartite_repNum_le_max_sub_add`.

## Formalization Notes

1. In Section 3.3 (`arXiv:2109.03458v1`), the bounds $\mathcal{R}^p(G) \le m$ and
   $\dim(P) \le m$ require $m = |V_1| \ge 2$ (for $K_{1, n}$ with $n \ge 2$, $|V_1| = 1$ while
   $\mathcal{R}^p(K_{1, n}) = \dim(P) = 2$), so the unconditional upper bound is $\max(|V_1|, 2)$.
2. In Section 3.3 (`arXiv:2109.03458v1`), the universal-vertex upper bound
   $\mathcal{R}^p(G) \le m - k + 1$ requires $k < m$ (for complete bipartite graphs $K_{m, n}$
   with $m, n \ge 1$, $k = m$ gives $m - k + 1 = 1$ whereas $\mathcal{R}^p(K_{m, n}) = 2$), so
   the unconditional bound is $\max(m - k + 1, 2)$.
-/

public section

namespace Papers.arxiv_2109_03458

/-! ### 1. Worked $9$-Vertex Bipartite Example -/

section WorkedExample

/-- The $9$-vertex bipartite graph $G$ on `Fin 4 ⊕ Fin 5` with left part
$V_1 = \{a_1, a_2, a_3, a_4\}$ (`Sum.inl 0..3`) and right part
$V_2 = \{b_1, b_2, b_3, b_4, b_5\}$ (`Sum.inr 0..4`), where $a_1, a_3$ are adjacent to all of
$V_2$, $a_2$ is adjacent to $\{b_1, b_2, b_3\}$, and $a_4$ is adjacent to $\{b_2, b_3\}$. -/
@[expose] def exampleOneGraph : SimpleGraph (Fin 4 ⊕ Fin 5) where
  Adj u v :=
    ∃ (i : Fin 4) (j : Fin 5),
      ((u = .inl i ∧ v = .inr j) ∨ (u = .inr j ∧ v = .inl i)) ∧
        ((i = 0 ∨ i = 2) ∨ (i = 1 ∧ j.1 ≤ 2) ∨ (i = 3 ∧ (j = 1 ∨ j = 2)))
  symm.symm _ _ := by
    rintro ⟨i, j, h | h, hadj⟩
    · exact ⟨i, j, Or.inr h.symm, hadj⟩
    · exact ⟨i, j, Or.inl h.symm, hadj⟩
  loopless.irrefl _ := by
    rintro ⟨i, j, ⟨h1, h2⟩ | ⟨h1, h2⟩, _⟩
    · exact Sum.inl_ne_inr (h1.symm.trans h2)
    · exact Sum.inl_ne_inr (h2.symm.trans h1)

/-- Decidable adjacency instance for `exampleOneGraph`. -/
instance instDecidableRelExampleOneGraphAdj : DecidableRel exampleOneGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    (∃ (i : Fin 4) (j : Fin 5),
      ((u = .inl i ∧ v = .inr j) ∨ (u = .inr j ∧ v = .inl i)) ∧
        ((i = 0 ∨ i = 2) ∨ (i = 1 ∧ j.1 ≤ 2) ∨ (i = 3 ∧ (j = 1 ∨ j = 2)))))

@[simp, grind =]
theorem exampleOneGraph_adj_inl_inr (i : Fin 4) (j : Fin 5) :
    exampleOneGraph.Adj (Sum.inl i) (Sum.inr j) ↔
      (i = 0 ∨ i = 2) ∨ (i = 1 ∧ j.1 ≤ 2) ∨ (i = 3 ∧ (j = 1 ∨ j = 2)) := by
  change (∃ (i' : Fin 4) (j' : Fin 5), _) ↔ _
  simp

@[simp, grind =]
theorem exampleOneGraph_adj_inr_inl (j : Fin 5) (i : Fin 4) :
    exampleOneGraph.Adj (Sum.inr j) (Sum.inl i) ↔
      (i = 0 ∨ i = 2) ∨ (i = 1 ∧ j.1 ≤ 2) ∨ (i = 3 ∧ (j = 1 ∨ j = 2)) := by
  change (∃ (i' : Fin 4) (j' : Fin 5), _) ↔ _
  simp

@[simp, grind =]
theorem exampleOneGraph_adj_inl_inl (i j : Fin 4) :
    exampleOneGraph.Adj (Sum.inl i) (Sum.inl j) ↔ False := by
  change (∃ (i' : Fin 4) (j' : Fin 5), _) ↔ False
  simp

@[simp, grind =]
theorem exampleOneGraph_adj_inr_inr (i j : Fin 5) :
    exampleOneGraph.Adj (Sum.inr i) (Sum.inr j) ↔ False := by
  change (∃ (i' : Fin 4) (j' : Fin 5), _) ↔ False
  simp

/-- `exampleOneGraph` is bipartite with parts `Set.range Sum.inl` and `Set.range Sum.inr`. -/
theorem exampleOneGraph_isBipartiteWith :
    exampleOneGraph.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := Set.disjoint_left.mpr fun _ ⟨i, hi⟩ ⟨j, hj⟩ ↦ Sum.inl_ne_inr (hi.trans hj.symm)
  mem_of_adj := by
    rintro (i | i) (j | j) h
    · exact False.elim ((exampleOneGraph_adj_inl_inl i j).mp h)
    · exact Or.inl ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
    · exact Or.inr ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
    · exact False.elim ((exampleOneGraph_adj_inr_inr i j).mp h)

/-- The relabeled $9$-vertex bipartite graph $G'$ on `Fin 9` (with `0..8` corresponding to
$c_1, \dots, c_9$). -/
@[expose] def exampleOneRelabeledGraph : SimpleGraph (Fin 9) where
  Adj u v :=
    (((u = 2 ∨ u = 3) ∧ 4 ≤ v.1) ∨ (u = 1 ∧ 6 ≤ v.1) ∨ (u = 0 ∧ 7 ≤ v.1)) ∨
      (((v = 2 ∨ v = 3) ∧ 4 ≤ u.1) ∨ (v = 1 ∧ 6 ≤ u.1) ∨ (v = 0 ∧ 7 ≤ u.1))
  symm.symm _ _ h := h.symm
  loopless.irrefl u h := by
    rcases h with h | h <;>
      rcases h with ⟨rfl | rfl, hu⟩ | ⟨rfl, hu⟩ | ⟨rfl, hu⟩ <;>
      omega

/-- Decidable adjacency instance for `exampleOneRelabeledGraph`. -/
instance instDecidableRelExampleOneRelabeledGraphAdj :
    DecidableRel exampleOneRelabeledGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((((u = 2 ∨ u = 3) ∧ 4 ≤ v.1) ∨ (u = 1 ∧ 6 ≤ v.1) ∨ (u = 0 ∧ 7 ≤ v.1)) ∨
      (((v = 2 ∨ v = 3) ∧ 4 ≤ u.1) ∨ (v = 1 ∧ 6 ≤ u.1) ∨ (v = 0 ∧ 7 ≤ u.1))))

/-- Adjacency characterization for `exampleOneRelabeledGraph`. -/
theorem exampleOneRelabeledGraph_adj (u v : Fin 9) :
    exampleOneRelabeledGraph.Adj u v ↔
      (((u = 2 ∨ u = 3) ∧ 4 ≤ v.1) ∨ (u = 1 ∧ 6 ≤ v.1) ∨ (u = 0 ∧ 7 ≤ v.1)) ∨
        (((v = 2 ∨ v = 3) ∧ 4 ≤ u.1) ∨ (v = 1 ∧ 6 ≤ u.1) ∨ (v = 0 ∧ 7 ≤ u.1)) :=
  Iff.rfl

/-- Explicit vertex relabeling `(Fin 4 ⊕ Fin 5) ≃ Fin 9` sending
$(a_1, a_2, a_3, a_4) \mapsto (c_4, c_2, c_3, c_1)$ and
$(b_1, b_2, b_3, b_4, b_5) \mapsto (c_7, c_9, c_8, c_6, c_5)$. -/
@[expose] def exampleOneEquiv : (Fin 4 ⊕ Fin 5) ≃ Fin 9 where
  toFun
    | .inl 0 => 3
    | .inl 1 => 1
    | .inl 2 => 2
    | .inl 3 => 0
    | .inr 0 => 6
    | .inr 1 => 8
    | .inr 2 => 7
    | .inr 3 => 5
    | .inr 4 => 4
  invFun
    | 0 => .inl 3
    | 1 => .inl 1
    | 2 => .inl 2
    | 3 => .inl 0
    | 4 => .inr 4
    | 5 => .inr 3
    | 6 => .inr 0
    | 7 => .inr 2
    | 8 => .inr 1
  left_inv u := by
    rcases u with i | j
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl
  right_inv v := by
    fin_cases v <;> rfl

/-- Graph isomorphism `exampleOneGraph ≃g exampleOneRelabeledGraph` induced by
`exampleOneEquiv`. -/
@[expose] def exampleOneIso : exampleOneGraph ≃g exampleOneRelabeledGraph :=
  { exampleOneEquiv with
    map_rel_iff' := by
      intro u v
      rcases u with i | i <;> rcases v with j | j
      · fin_cases i <;> fin_cases j <;> decide
      · fin_cases i <;> fin_cases j <;> decide
      · fin_cases i <;> fin_cases j <;> decide
      · fin_cases i <;> fin_cases j <;> decide }

/-- First permutation word $w_1' = c_4 c_3 c_2 c_5 c_6 c_7 c_1 c_8 c_9$ on `Fin 9`. -/
@[expose] def exampleOneRelabeledPerm₁ : List (Fin 9) :=
  [3, 2, 1, 4, 5, 6, 0, 7, 8]

/-- Second permutation word $w_2' = c_1 c_3 c_4 c_6 c_5 c_2 c_9 c_8 c_7$ on `Fin 9`. -/
@[expose] def exampleOneRelabeledPerm₂ : List (Fin 9) :=
  [0, 2, 3, 5, 4, 1, 8, 7, 6]

/-- Third permutation word $w_5' = c_1 c_2 c_3 c_4 c_9 c_8 c_7 c_6 c_5$ on `Fin 9`. -/
@[expose] def exampleOneRelabeledPerm₃ : List (Fin 9) :=
  [0, 1, 2, 3, 8, 7, 6, 5, 4]

/-- The $3$-tuple of permutation words representing `exampleOneRelabeledGraph`. -/
@[expose] def exampleOneRelabeledPerms : Fin 3 → List (Fin 9)
  | ⟨0, _⟩ => exampleOneRelabeledPerm₁
  | ⟨1, _⟩ => exampleOneRelabeledPerm₂
  | ⟨2, _⟩ => exampleOneRelabeledPerm₃

/-- The $27$-letter word $w' = w_1' w_2' w_5'$ over `Fin 9`. -/
@[expose] def exampleOneRelabeledWord : List (Fin 9) :=
  exampleOneRelabeledPerm₁ ++ exampleOneRelabeledPerm₂ ++ exampleOneRelabeledPerm₃

/-- Definitional expansion of `exampleOneRelabeledWord`. -/
theorem exampleOneRelabeledWord_def :
    exampleOneRelabeledWord =
      exampleOneRelabeledPerm₁ ++ exampleOneRelabeledPerm₂ ++ exampleOneRelabeledPerm₃ :=
  rfl

/-- First permutation word $a_1 a_3 a_2 b_5 b_4 b_1 a_4 b_3 b_2$ on `Fin 4 ⊕ Fin 5`. -/
@[expose] def exampleOnePerm₁ : List (Fin 4 ⊕ Fin 5) :=
  [.inl 0, .inl 2, .inl 1, .inr 4, .inr 3, .inr 0, .inl 3, .inr 2, .inr 1]

/-- Second permutation word $a_4 a_3 a_1 b_4 b_5 a_2 b_2 b_3 b_1$ on `Fin 4 ⊕ Fin 5`. -/
@[expose] def exampleOnePerm₂ : List (Fin 4 ⊕ Fin 5) :=
  [.inl 3, .inl 2, .inl 0, .inr 3, .inr 4, .inl 1, .inr 1, .inr 2, .inr 0]

/-- Third permutation word $a_4 a_2 a_3 a_1 b_2 b_3 b_1 b_4 b_5$ on `Fin 4 ⊕ Fin 5`. -/
@[expose] def exampleOnePerm₃ : List (Fin 4 ⊕ Fin 5) :=
  [.inl 3, .inl 1, .inl 2, .inl 0, .inr 1, .inr 2, .inr 0, .inr 3, .inr 4]

/-- The $3$-tuple of permutation words representing `exampleOneGraph`. -/
@[expose] def exampleOnePerms : Fin 3 → List (Fin 4 ⊕ Fin 5)
  | ⟨0, _⟩ => exampleOnePerm₁
  | ⟨1, _⟩ => exampleOnePerm₂
  | ⟨2, _⟩ => exampleOnePerm₃

/-- The $27$-letter word $w$ over `Fin 4 ⊕ Fin 5` representing `exampleOneGraph`. -/
@[expose] def exampleOneWord : List (Fin 4 ⊕ Fin 5) :=
  exampleOnePerm₁ ++ exampleOnePerm₂ ++ exampleOnePerm₃

/-- Definitional expansion of `exampleOneWord`. -/
theorem exampleOneWord_def :
    exampleOneWord = exampleOnePerm₁ ++ exampleOnePerm₂ ++ exampleOnePerm₃ :=
  rfl

/-- `exampleOneRelabeledPerm₁` is a permutation word over `Fin 9`. -/
theorem exampleOneRelabeledPerm₁_isPermWord : exampleOneRelabeledPerm₁.IsPermWord := by
  rw [List.isPermWord_iff]
  decide

/-- `exampleOneRelabeledPerm₂` is a permutation word over `Fin 9`. -/
theorem exampleOneRelabeledPerm₂_isPermWord : exampleOneRelabeledPerm₂.IsPermWord := by
  rw [List.isPermWord_iff]
  decide

/-- `exampleOneRelabeledPerm₃` is a permutation word over `Fin 9`. -/
theorem exampleOneRelabeledPerm₃_isPermWord : exampleOneRelabeledPerm₃.IsPermWord := by
  rw [List.isPermWord_iff]
  decide

/-- Every block of `exampleOneRelabeledPerms` is a permutation word over `Fin 9`. -/
theorem exampleOneRelabeledPerms_isPermWord (i : Fin 3) :
    (exampleOneRelabeledPerms i).IsPermWord := by
  fin_cases i
  · exact exampleOneRelabeledPerm₁_isPermWord
  · exact exampleOneRelabeledPerm₂_isPermWord
  · exact exampleOneRelabeledPerm₃_isPermWord

/-- `exampleOnePerm₁` is a permutation word over `Fin 4 ⊕ Fin 5`. -/
theorem exampleOnePerm₁_isPermWord : exampleOnePerm₁.IsPermWord :=
  exampleOneRelabeledPerm₁_isPermWord.map_equiv exampleOneEquiv.symm

/-- `exampleOnePerm₂` is a permutation word over `Fin 4 ⊕ Fin 5`. -/
theorem exampleOnePerm₂_isPermWord : exampleOnePerm₂.IsPermWord :=
  exampleOneRelabeledPerm₂_isPermWord.map_equiv exampleOneEquiv.symm

/-- `exampleOnePerm₃` is a permutation word over `Fin 4 ⊕ Fin 5`. -/
theorem exampleOnePerm₃_isPermWord : exampleOnePerm₃.IsPermWord :=
  exampleOneRelabeledPerm₃_isPermWord.map_equiv exampleOneEquiv.symm

/-- Every block of `exampleOnePerms` is a permutation word over `Fin 4 ⊕ Fin 5`. -/
theorem exampleOnePerms_isPermWord (i : Fin 3) :
    (exampleOnePerms i).IsPermWord := by
  fin_cases i
  · exact exampleOnePerm₁_isPermWord
  · exact exampleOnePerm₂_isPermWord
  · exact exampleOnePerm₃_isPermWord

private lemma stepSixPerms_exampleOneRelabeledGraph :
    stepSixPerms (m := 4) (n := 5) exampleOneRelabeledGraph 3 =
      [exampleOneRelabeledPerm₁, exampleOneRelabeledPerm₂, exampleOneRelabeledPerm₃] := by
  decide

/-- The $27$-letter word `exampleOneRelabeledWord` represents `exampleOneRelabeledGraph`. -/
theorem exampleOneRelabeledWord_represents :
    exampleOneRelabeledGraph.WordRepresents exampleOneRelabeledWord := by
  have hbip : exampleOneRelabeledGraph.IsBipartiteWith
      {i : Fin 9 | i.1 < 4} {j : Fin 9 | 4 ≤ j.1} := by
    refine ⟨Set.disjoint_left.mpr (fun _ (hi : _ < 4) (hj : 4 ≤ _) ↦ by omega), ?_⟩
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all [exampleOneRelabeledGraph_adj]
  have hiso : ∀ i : Fin 9, ¬ exampleOneRelabeledGraph.IsIsolated i := by
    intro i hi
    fin_cases i
    · exact hi 7 (by decide)
    · exact hi 6 (by decide)
    · exact hi 4 (by decide)
    · exact hi 4 (by decide)
    · exact hi 2 (by decide)
    · exact hi 2 (by decide)
    · exact hi 1 (by decide)
    · exact hi 0 (by decide)
    · exact hi 0 (by decide)
  have h0 : ∀ j : Fin 9, 4 ≤ j.1 →
      (j.1 < 4 + 3 ↔ ¬ exampleOneRelabeledGraph.Adj ⟨0, by omega⟩ j) := by
    intro j hj
    fin_cases j <;> simp_all [exampleOneRelabeledGraph_adj]
  have hsep : ∀ p q : Fin 9, 4 + 3 ≤ q.1 → q.1 < p.1 →
      (∀ r : Fin 9, exampleOneRelabeledGraph.Adj r q → r.1 = 0) →
      (∀ r : Fin 9, exampleOneRelabeledGraph.Adj r p → r.1 = 0) := by
    intro p q hq hqp hpriv
    have hr2 : (2 : Fin 9).1 = 0 :=
      hpriv 2 (by fin_cases q <;> simp_all [exampleOneRelabeledGraph_adj])
    exact absurd hr2 (by decide)
  have hrep := stepSixPerms_represents (m := 4) (n := 5) exampleOneRelabeledGraph 3
    (by omega) hbip hiso h0 hsep
  have hflat : (stepSixPerms (m := 4) (n := 5) exampleOneRelabeledGraph 3).flatten =
      exampleOneRelabeledWord := by
    rw [stepSixPerms_exampleOneRelabeledGraph]
    rfl
  rwa [hflat] at hrep

/-- The $27$-letter word `exampleOneWord` represents `exampleOneGraph`. -/
theorem exampleOneWord_represents :
    exampleOneGraph.WordRepresents exampleOneWord := by
  have hmap : exampleOneRelabeledWord.map exampleOneIso.symm = exampleOneWord := rfl
  rw [← hmap]
  exact (exampleOneIso.symm.wordRepresents_iff exampleOneRelabeledWord).mpr
    exampleOneRelabeledWord_represents

/-- `exampleOneGraph` is permutation $3$-representable. -/
theorem exampleOneGraph_isPermKRepresentable_three :
    exampleOneGraph.IsPermKRepresentable 3 := by
  refine ⟨by omega, exampleOnePerms, exampleOnePerms_isPermWord, ?_⟩
  have hflat : (List.ofFn exampleOnePerms).flatten = exampleOneWord := by
    simp [List.ofFn_succ, exampleOnePerms, exampleOneWord, List.append_assoc]
  rw [hflat]
  exact exampleOneWord_represents

/-- The permutation representation number of `exampleOneGraph` is at most $3$. -/
theorem exampleOneGraph_permRepNum_le_three :
    exampleOneGraph.permRepNum ≤ 3 := by
  have hperm : exampleOneGraph.IsPermRepresentable :=
    ⟨3, exampleOneGraph_isPermKRepresentable_three⟩
  exact hperm.permRepNum_le_iff.mpr exampleOneGraph_isPermKRepresentable_three

end WorkedExample

/-! ### 2. Isolated-Vertex Reduction Helpers -/

section IsolatedReduction

variable {V : Type*}

private abbrev NonIsolatedVert (G : SimpleGraph V) : Type _ :=
  {v : V // v ∉ ({u : V | G.IsIsolated u} : Set V)}

private def nonIsolatedGraph (G : SimpleGraph V) : SimpleGraph (NonIsolatedVert G) :=
  G.induce ({u : V | G.IsIsolated u} : Set V)ᶜ

private lemma nonIsolatedGraph_not_isolated (G : SimpleGraph V) (x : NonIsolatedVert G) :
    ¬ (nonIsolatedGraph G).IsIsolated x := by
  classical
  have hx : ¬ G.IsIsolated x.1 := x.2
  rw [SimpleGraph.IsIsolated] at hx
  push Not at hx
  obtain ⟨y, hxy⟩ := hx
  have hy : y ∉ ({u : V | G.IsIsolated u} : Set V) := fun hy_iso ↦ hy_iso x.1 hxy.symm
  exact fun hx' ↦ hx' ⟨y, hy⟩ hxy

private noncomputable def nonIsolatedPart (S : Finset V) (G : SimpleGraph V) :
    Finset (NonIsolatedVert G) := by
  classical
  exact S.subtype (fun v ↦ v ∉ ({u : V | G.IsIsolated u} : Set V))

private lemma mem_nonIsolatedPart {S : Finset V} {G : SimpleGraph V} {x : NonIsolatedVert G} :
    x ∈ nonIsolatedPart S G ↔ x.1 ∈ S := by
  classical
  simp [nonIsolatedPart]

private lemma nonIsolatedPart_disjoint {V₁ V₂ : Finset V} (G : SimpleGraph V)
    (hdisj : Disjoint V₁ V₂) :
    Disjoint (nonIsolatedPart V₁ G) (nonIsolatedPart V₂ G) :=
  Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
    Finset.disjoint_left.mp hdisj (mem_nonIsolatedPart.mp hx₁) (mem_nonIsolatedPart.mp hx₂)

private lemma nonIsolatedPart_union [Fintype V] [DecidableEq V] {V₁ V₂ : Finset V}
    (G : SimpleGraph V) (huniv : V₁ ∪ V₂ = Finset.univ) [Fintype (NonIsolatedVert G)] :
    nonIsolatedPart V₁ G ∪ nonIsolatedPart V₂ G = Finset.univ := by
  ext x
  simp only [Finset.mem_union, mem_nonIsolatedPart, Finset.mem_univ, iff_true]
  exact Finset.mem_union.mp (huniv ▸ Finset.mem_univ x.1)

private lemma nonIsolatedGraph_isBipartiteWith {V₁ V₂ : Finset V} (G : SimpleGraph V)
    (hdisj : Disjoint V₁ V₂) (hbip : G.IsBipartiteWith (V₁ : Set V) (V₂ : Set V)) :
    (nonIsolatedGraph G).IsBipartiteWith
      (nonIsolatedPart V₁ G : Set (NonIsolatedVert G))
      (nonIsolatedPart V₂ G : Set (NonIsolatedVert G)) where
  disjoint := Finset.disjoint_coe.mpr (nonIsolatedPart_disjoint G hdisj)
  mem_of_adj x y hxy := by
    rcases hbip.mem_of_adj hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl ⟨mem_nonIsolatedPart.mpr hx, mem_nonIsolatedPart.mpr hy⟩
    · exact Or.inr ⟨mem_nonIsolatedPart.mpr hx, mem_nonIsolatedPart.mpr hy⟩

private lemma nonIsolatedPart_card_le (S : Finset V) (G : SimpleGraph V) :
    (nonIsolatedPart S G).card ≤ S.card := by
  have hsub : (nonIsolatedPart S G).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ S := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv
    exact mem_nonIsolatedPart.mp hx
  simpa using Finset.card_le_card hsub

end IsolatedReduction

/-! ### 2b. Isolated-Vertex Deletion and Representation-Number Equality (Remark 3) -/

section IsolatedVertexEquality

/-- Deleting any vertex subset `s` preserves permutation `k`-representability (Remark 3 deletion
direction). -/
theorem induce_compl_isPermKRepresentable {V : Type*} {G : SimpleGraph V} (s : Set V)
    {k : ℕ} (hrep : G.IsPermKRepresentable k) :
    (G.induce sᶜ).IsPermKRepresentable k := by
  classical
  obtain ⟨hk, ws, hws, hwr⟩ := hrep
  let restrictList : List V → List {v : V // v ∉ s} :=
    List.filterMap fun v ↦ if hv : v ∉ s then some ⟨v, hv⟩ else none
  let ws' : Fin k → List {v : V // v ∉ s} := fun i ↦ restrictList (ws i)
  have hmap_restrict : ∀ l : List V,
      (restrictList l).map Subtype.val = l.filter (fun v ↦ decide (v ∉ s)) := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      by_cases hx : x ∉ s
      · simpa [restrictList, hx] using ih
      · simpa [restrictList, hx] using ih
  have hmem_restrict : ∀ {l : List V} {x : {v : V // v ∉ s}},
      x ∈ restrictList l ↔ x.1 ∈ l := by
    intro l ⟨v, hv⟩
    simp only [restrictList, List.mem_filterMap]
    constructor
    · rintro ⟨w, hw, hsome⟩
      by_cases hws' : w ∉ s
      · have hsome' : (some ⟨w, hws'⟩ : Option {v : V // v ∉ s}) = some ⟨v, hv⟩ := by
          simpa [hws'] using hsome
        cases hsome'
        exact hw
      · have hsome' : (none : Option {v : V // v ∉ s}) = some ⟨v, hv⟩ := by
          simp [hws'] at hsome
        cases hsome'
    · intro hv_mem
      exact ⟨v, hv_mem, by simp [hv]⟩
  have hnodup_restrict : ∀ {l : List V}, l.Nodup → (restrictList l).Nodup := by
    intro l hl
    refine List.Nodup.of_map Subtype.val ?_
    rw [hmap_restrict]
    exact hl.filter _
  refine ⟨hk, ws', fun i ↦ List.isPermWord_iff.mpr ⟨hnodup_restrict (hws i).1, fun x ↦ ?_⟩, ?_⟩
  · exact hmem_restrict.mpr ((hws i).2 x.1)
  · refine (SimpleGraph.wordRepresents_iff _).mpr ⟨fun x ↦ ?_, fun a b hab ↦ ?_⟩
    · have hk0 : 0 < k := by omega
      exact List.mem_flatten.mpr ⟨ws' ⟨0, hk0⟩, List.mem_ofFn.mpr ⟨⟨0, hk0⟩, rfl⟩,
        hmem_restrict.mpr ((hws ⟨0, hk0⟩).2 x.1)⟩
    · have hab_val : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
      have ha_ns : a.1 ∉ s := a.2
      have hb_ns : b.1 ∉ s := b.2
      have hflat_map : (List.ofFn ws').flatten.map Subtype.val =
          (List.ofFn ws).flatten.filter (fun v ↦ decide (v ∉ s)) := by
        rw [List.map_flatten, List.map_ofFn, List.filter_flatten, List.map_ofFn]
        exact congrArg List.flatten (congrArg List.ofFn (funext fun i ↦ hmap_restrict (ws i)))
      let p : V → Bool := fun x ↦ decide (x = a.1 ∨ x = b.1)
      have hfilt_eq :
          ((List.ofFn ws').flatten.map Subtype.val).filter p =
            (List.ofFn ws).flatten.filter p := by
        rw [hflat_map, List.filter_filter]
        congr 1
        funext x
        by_cases hxa : x = a.1
        · subst hxa; simp [p, ha_ns]
        · by_cases hxb : x = b.1
          · subst hxb; simp [p, hb_ns]
          · simp [p, hxa, hxb]
      have halt_iff : (List.ofFn ws').flatten.AlternatesIn a b ↔
          (List.ofFn ws).flatten.AlternatesIn a.1 b.1 := by
        rw [← List.alternatesIn_map_iff_of_injective Subtype.val_injective,
          List.alternatesIn_iff_filter, List.alternatesIn_iff_filter]
        change (2 ≤ (((List.ofFn ws').flatten.map Subtype.val).filter p).length ∧
            (((List.ofFn ws').flatten.map Subtype.val).filter p).IsChain (· ≠ ·)) ↔
          (2 ≤ ((List.ofFn ws).flatten.filter p).length ∧
            ((List.ofFn ws).flatten.filter p).IsChain (· ≠ ·))
        rw [hfilt_eq]
      exact (((SimpleGraph.wordRepresents_iff G).mp hwr).2 a.1 b.1 hab_val).trans halt_iff.symm

/-- For every `k ≥ 2`, adding or deleting finitely many isolated vertices preserves permutation
`k`-representability. -/
theorem isPermKRepresentable_iff_induce_compl_isolated {V : Type*} {G : SimpleGraph V}
    {s : Set V} [Finite s] {k : ℕ} (hk : 2 ≤ k) (hiso : ∀ v ∈ s, G.IsIsolated v) :
    G.IsPermKRepresentable k ↔ (G.induce sᶜ).IsPermKRepresentable k :=
  ⟨induce_compl_isPermKRepresentable s, isPermKRepresentable_of_induce_compl_isolated hk hiso⟩

/-- A graph with finitely many isolated vertices `s` is permutationally representable if and only
if the induced subgraph on `sᶜ` is permutationally representable. -/
theorem isPermRepresentable_iff_induce_compl_isolated {V : Type*} {G : SimpleGraph V}
    {s : Set V} [Finite s] (hiso : ∀ v ∈ s, G.IsIsolated v) :
    G.IsPermRepresentable ↔ (G.induce sᶜ).IsPermRepresentable := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, induce_compl_isPermKRepresentable s hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨max k 2, isPermKRepresentable_of_induce_compl_isolated (le_max_right k 2) hiso
      (hk.mono (le_max_left k 2))⟩

/-- Deleting any vertex subset `s` does not increase the permutation representation number. -/
theorem permRepNum_induce_compl_le {V : Type*} {G : SimpleGraph V} (s : Set V)
    (hrep : G.IsPermRepresentable) :
    (G.induce sᶜ).permRepNum ≤ G.permRepNum := by
  have hH_rep : (G.induce sᶜ).IsPermRepresentable :=
    let ⟨k, hk⟩ := hrep; ⟨k, induce_compl_isPermKRepresentable s hk⟩
  exact hH_rep.permRepNum_le_iff.mpr
    (induce_compl_isPermKRepresentable s hrep.exists_isPermKRepresentable_permRepNum)

/-- Adding finitely many isolated vertices increases the permutation representation number to at
most `max (G.induce sᶜ).permRepNum 2`. -/
theorem permRepNum_le_max_induce_compl_isolated {V : Type*} {G : SimpleGraph V}
    {s : Set V} [Finite s] (hiso : ∀ v ∈ s, G.IsIsolated v)
    (hrep : (G.induce sᶜ).IsPermRepresentable) :
    G.permRepNum ≤ max (G.induce sᶜ).permRepNum 2 := by
  have hG_rep : G.IsPermRepresentable :=
    (isPermRepresentable_iff_induce_compl_isolated hiso).mpr hrep
  exact hG_rep.permRepNum_le_iff.mpr
    (isPermKRepresentable_of_induce_compl_isolated (le_max_right _ 2) hiso
      (hrep.exists_isPermKRepresentable_permRepNum.mono (le_max_left _ 2)))

/-- Adding or deleting finitely many isolated vertices preserves the permutation representation
number whenever the non-isolated induced subgraph has permutation representation number at least `2`
(Remark 3 equality). -/
theorem permRepNum_eq_permRepNum_induce_compl_isolated {V : Type*} {G : SimpleGraph V}
    {s : Set V} [Finite s] (hiso : ∀ v ∈ s, G.IsIsolated v)
    (hrep : (G.induce sᶜ).IsPermRepresentable) (h2 : 2 ≤ (G.induce sᶜ).permRepNum) :
    G.permRepNum = (G.induce sᶜ).permRepNum := by
  have hG_rep : G.IsPermRepresentable :=
    (isPermRepresentable_iff_induce_compl_isolated hiso).mpr hrep
  have hle1 : G.permRepNum ≤ (G.induce sᶜ).permRepNum := by
    simpa [max_eq_left h2] using permRepNum_le_max_induce_compl_isolated hiso hrep
  exact le_antisymm hle1 (permRepNum_induce_compl_le s hG_rep)

/-- For any finite graph `G` with isolated vertex set `s`, if the induced subgraph `G.induce sᶜ` is
permutationally representable and not complete, then `G.permRepNum = (G.induce sᶜ).permRepNum`. -/
theorem permRepNum_eq_permRepNum_induce_compl_isolated_of_ne_top {V : Type*} [Finite V]
    {G : SimpleGraph V} {s : Set V} (hiso : ∀ v ∈ s, G.IsIsolated v)
    (hrep : (G.induce sᶜ).IsPermRepresentable) (hne : G.induce sᶜ ≠ ⊤) :
    G.permRepNum = (G.induce sᶜ).permRepNum := by
  have h1 : 1 ≤ (G.induce sᶜ).permRepNum := hrep.one_le_permRepNum
  have hne1 : (G.induce sᶜ).permRepNum ≠ 1 := fun h ↦ by
    have hrep1 : (G.induce sᶜ).IsPermKRepresentable 1 :=
      h ▸ hrep.exists_isPermKRepresentable_permRepNum
    exact hne ((SimpleGraph.isPermKRepresentable_one_iff_eq_top _).mp hrep1)
  exact permRepNum_eq_permRepNum_induce_compl_isolated hiso hrep (by omega)

end IsolatedVertexEquality

/-! ### 3. General Bipartite Upper Bounds and Crown-Graph Sharpness -/

section GeneralUpperBounds

/-- **Bipartite permutation representation upper bound**: every finite bipartite graph with
vertex partition `(V₁, V₂)` is permutation `max V₁.card 2`-representable. -/
theorem bipartite_isPermKRepresentable_max {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {V₁ V₂ : Finset V}
    (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Finset.univ)
    (hbip : G.IsBipartiteWith (V₁ : Set V) (V₂ : Set V)) :
    G.IsPermKRepresentable (max V₁.card 2) := by
  classical
  let _ : Fintype (NonIsolatedVert G) := Fintype.ofFinite (NonIsolatedVert G)
  let H := nonIsolatedGraph G
  let V₁' := nonIsolatedPart V₁ G
  let V₂' := nonIsolatedPart V₂ G
  have hdisj' := nonIsolatedPart_disjoint G hdisj
  have huniv' := nonIsolatedPart_union G huniv
  have hbip' := nonIsolatedGraph_isBipartiteWith G hdisj hbip
  have hiso' := nonIsolatedGraph_not_isolated G
  have hH_rep : H.IsPermKRepresentable (relabelingPerms H V₁' V₂' hdisj' huniv').length :=
    isPermKRepresentable_relabelingPerms H V₁' V₂' hdisj' huniv' hbip' hiso'
  have hlen : (relabelingPerms H V₁' V₂' hdisj' huniv').length ≤ max V₁.card 2 :=
    (relabelingPerms_length_le_max H V₁' V₂' hdisj' huniv').trans
      (max_le_max_right 2 (nonIsolatedPart_card_le V₁ G))
  exact isPermKRepresentable_of_induce_compl_isolated (Nat.le_max_right _ 2)
    (fun _ hv ↦ hv) (hH_rep.mono hlen)

/-- Every finite bipartite graph is permutation-representable. -/
theorem bipartite_isPermRepresentable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {V₁ V₂ : Finset V}
    (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Finset.univ)
    (hbip : G.IsBipartiteWith (V₁ : Set V) (V₂ : Set V)) :
    G.IsPermRepresentable :=
  ⟨max V₁.card 2, bipartite_isPermKRepresentable_max G hdisj huniv hbip⟩

/-- For every finite bipartite graph with vertex partition `(V₁, V₂)`,
$\mathcal{R}^p(G) \le \max(|V_1|, 2)$. -/
theorem bipartite_permRepNum_le_max {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {V₁ V₂ : Finset V}
    (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Finset.univ)
    (hbip : G.IsBipartiteWith (V₁ : Set V) (V₂ : Set V)) :
    G.permRepNum ≤ max V₁.card 2 :=
  (bipartite_isPermRepresentable G hdisj huniv hbip).permRepNum_le_iff.mpr
    (bipartite_isPermKRepresentable_max G hdisj huniv hbip)

/-- For every finite bipartite graph with vertex partition `(V₁, V₂)`,
$\mathcal{R}(G) \le \max(|V_1|, 2)$. -/
theorem bipartite_repNum_le_max {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {V₁ V₂ : Finset V}
    (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Finset.univ)
    (hbip : G.IsBipartiteWith (V₁ : Set V) (V₂ : Set V)) :
    G.repNum ≤ max V₁.card 2 :=
  (bipartite_isPermRepresentable G hdisj huniv hbip).repNum_le_permRepNum.trans
    (bipartite_permRepNum_le_max G hdisj huniv hbip)

/-- Whenever $2 \le |V_1|$, every finite bipartite graph with vertex partition `(V₁, V₂)` satisfies
$\mathcal{R}^p(G) \le |V_1|$. -/
theorem bipartite_permRepNum_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {V₁ V₂ : Finset V}
    (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Finset.univ)
    (hbip : G.IsBipartiteWith (V₁ : Set V) (V₂ : Set V)) (hm : 2 ≤ V₁.card) :
    G.permRepNum ≤ V₁.card := by
  simpa [max_eq_left hm] using bipartite_permRepNum_le_max G hdisj huniv hbip

/-- Whenever $2 \le |V_1| \le |V_2|$, every finite bipartite graph with vertex partition
`(V₁, V₂)` satisfies $\mathcal{R}^p(G) \le \min(|V_1|, |V_2|)$. -/
theorem bipartite_permRepNum_le_min_of_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {V₁ V₂ : Finset V}
    (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Finset.univ)
    (hbip : G.IsBipartiteWith (V₁ : Set V) (V₂ : Set V))
    (hm : 2 ≤ V₁.card) (hmn : V₁.card ≤ V₂.card) :
    G.permRepNum ≤ min V₁.card V₂.card := by
  rw [min_eq_left hmn]
  exact bipartite_permRepNum_le G hdisj huniv hbip hm

/-- Whenever $2 \le |V_1|$, every finite bipartite graph with vertex partition `(V₁, V₂)` satisfies
$\mathcal{R}(G) \le |V_1|$. -/
theorem bipartite_repNum_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {V₁ V₂ : Finset V}
    (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Finset.univ)
    (hbip : G.IsBipartiteWith (V₁ : Set V) (V₂ : Set V)) (hm : 2 ≤ V₁.card) :
    G.repNum ≤ V₁.card :=
  (bipartite_isPermRepresentable G hdisj huniv hbip).repNum_le_permRepNum.trans
    (bipartite_permRepNum_le G hdisj huniv hbip hm)

/-- Sharpness of the bipartite upper bound on crown graphs: for every $m \ge 2$, the crown graph
$H_{m, m}$ has $\mathcal{R}^p(H_{m, m}) = m$. -/
theorem bipartite_permRepNum_tight_crownGraph {m : ℕ} (hm : 2 ≤ m) :
    (SimpleGraph.crownGraph m).permRepNum = m :=
  SimpleGraph.permRepNum_crownGraph hm

/-- Explicit bipartition witness for crown-graph sharpness: for every $m \ge 2$, $H_{m, m}$ admits
a bipartition `(V₁, V₂)` with $|V_1| = |V_2| = m$ attaining $\mathcal{R}^p(H_{m, m}) = m$. -/
theorem exists_bipartition_crownGraph_permRepNum_eq {m : ℕ} (hm : 2 ≤ m) :
    ∃ V₁ V₂ : Finset (Fin 2 × Fin m),
      Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Finset.univ ∧
        (SimpleGraph.crownGraph m).IsBipartiteWith
          (V₁ : Set (Fin 2 × Fin m)) (V₂ : Set (Fin 2 × Fin m)) ∧
        V₁.card = m ∧ V₂.card = m ∧ (SimpleGraph.crownGraph m).permRepNum = m := by
  let V₁ : Finset (Fin 2 × Fin m) := Finset.univ.filter (fun u ↦ u.1 = 0)
  let V₂ : Finset (Fin 2 × Fin m) := Finset.univ.filter (fun u ↦ u.1 = 1)
  have hV₁_coe : (V₁ : Set (Fin 2 × Fin m)) = {u : Fin 2 × Fin m | u.1 = 0} := by
    ext u; simp [V₁]
  have hV₂_coe : (V₂ : Set (Fin 2 × Fin m)) = {u : Fin 2 × Fin m | u.1 = 1} := by
    ext u; simp [V₂]
  have hV₁_card : V₁.card = m := by
    trans (Finset.univ : Finset (Fin m)).card
    · refine Finset.card_bij (fun u _ ↦ u.2) (fun _ _ ↦ Finset.mem_univ _)
        (fun u hu v hv huv ↦ Prod.ext ?_ huv) (fun i _ ↦ ⟨(0, i), by simp [V₁], rfl⟩)
      have hu0 : u.1 = 0 := (Finset.mem_filter.mp hu).2
      have hv0 : v.1 = 0 := (Finset.mem_filter.mp hv).2
      exact hu0.trans hv0.symm
    · simp
  have hV₂_card : V₂.card = m := by
    trans (Finset.univ : Finset (Fin m)).card
    · refine Finset.card_bij (fun u _ ↦ u.2) (fun _ _ ↦ Finset.mem_univ _)
        (fun u hu v hv huv ↦ Prod.ext ?_ huv) (fun j _ ↦ ⟨(1, j), by simp [V₂], rfl⟩)
      have hu1 : u.1 = 1 := (Finset.mem_filter.mp hu).2
      have hv1 : v.1 = 1 := (Finset.mem_filter.mp hv).2
      exact hu1.trans hv1.symm
    · simp
  refine ⟨V₁, V₂, ?_, ?_, ?_, hV₁_card, hV₂_card, SimpleGraph.permRepNum_crownGraph hm⟩
  · exact Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ by
      have h0 : u.1 = 0 := (Finset.mem_filter.mp hu₁).2
      have h1 : u.1 = 1 := (Finset.mem_filter.mp hu₂).2
      exact absurd (h0.symm.trans h1) (by decide)
  · ext ⟨a, i⟩
    simp only [V₁, V₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [hV₁_coe, hV₂_coe]
    exact SimpleGraph.isBipartiteWith_crownGraph m

end GeneralUpperBounds

/-! ### 4. Poset Dimension Upper Bound for Bipartite Comparability Graphs -/

section PosetDimensionUpperBound

private lemma connected_comparabilityGraph_of_isConnectedPoset {Q : Type*} [PartialOrder Q]
    [Nonempty Q] (hconn : Order.IsConnectedPoset Q) :
    (Order.comparabilityGraph Q).Connected where
  preconnected x y := by
    have hwalk := Order.isConnectedPoset_iff_reflTransGen.mp hconn x y
    induction hwalk with
    | refl => exact SimpleGraph.Reachable.refl x
    | @tail u v _ huv ih =>
      by_cases heq : u = v
      · subst heq; exact ih
      · have hadj : (Order.comparabilityGraph Q).Adj u v := by
          rw [Order.comparabilityGraph_adj]
          rcases huv with hle | hle
          · exact Or.inl (lt_of_le_of_ne hle heq)
          · exact Or.inr (lt_of_le_of_ne hle (Ne.symm heq))
        exact ih.trans hadj.reachable
  nonempty := ‹Nonempty Q›

private lemma posetDim_le_of_isPermKRepresentable_of_connected {Q : Type*}
    [instQ : PartialOrder Q] [Finite Q]
    (hconn : (Order.comparabilityGraph Q).Connected)
    (hbip : (Order.comparabilityGraph Q).IsBipartite) {k : ℕ}
    (hrep : (Order.comparabilityGraph Q).IsPermKRepresentable k) :
    Order.posetDim Q ≤ k := by
  have hall : ∀ e f : (Order.comparabilityGraph Q).edgeSet,
      (Order.comparabilityGraph Q).SameEdgeClass e f :=
    hbip.forall_sameEdgeClass_of_connected hconn
  obtain ⟨inst, hcomp, hdim⟩ := hrep.exists_partialOrder_posetDim_le
  exact (@SimpleGraph.posetDim_eq_of_forall_sameEdgeClass Q Q _ instQ _ _
    hall SimpleGraph.Iso.refl inst hcomp).symm.trans_le hdim

/-- **Poset dimension upper bound for bipartite comparability graphs**: if $P$ is a finite
partial order whose comparability graph has bipartition `(V₁, V₂)`, then
$\dim(P) \le \max(|V_1|, 2)$. -/
theorem bipartite_posetDim_le_max {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    {V₁ V₂ : Finset P} (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Finset.univ)
    (hbip : (Order.comparabilityGraph P).IsBipartiteWith (V₁ : Set P) (V₂ : Set P)) :
    Order.posetDim P ≤ max V₁.card 2 := by
  by_cases hneP : Nonempty P
  · obtain ⟨n, hn, C, hpo, hfin, hne, hconn, ⟨iso⟩⟩ := Order.exists_orderIso_sigma_connected P
    let _ : ∀ i, PartialOrder (C i) := hpo
    let _ : ∀ i, Finite (C i) := hfin
    let _ : ∀ i, Nonempty (C i) := hne
    have hdim_comp : ∀ i : Fin n, Order.posetDim (C i) ≤ max V₁.card 2 := fun i ↦ by
      classical
      let _ : Fintype (C i) := Fintype.ofFinite (C i)
      let f : C i ↪o P := (OrderEmbedding.sigmaMk i).trans iso.symm.toOrderEmbedding
      let V₁_i : Finset (C i) := Finset.univ.filter (fun x ↦ f x ∈ V₁)
      let V₂_i : Finset (C i) := Finset.univ.filter (fun x ↦ f x ∈ V₂)
      have hdisj_i : Disjoint V₁_i V₂_i := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
        Finset.disjoint_left.mp hdisj
          (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2
      have huniv_i : V₁_i ∪ V₂_i = Finset.univ := by
        ext x
        simp only [V₁_i, V₂_i, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        exact Finset.mem_union.mp (huniv ▸ Finset.mem_univ (f x))
      have hbip_i : (Order.comparabilityGraph (C i)).IsBipartiteWith
          (V₁_i : Set (C i)) (V₂_i : Set (C i)) := by
        refine ⟨Finset.disjoint_coe.mpr hdisj_i, fun x y hxy ↦ ?_⟩
        have hfxy : (Order.comparabilityGraph P).Adj (f x) (f y) := by
          rw [Order.comparabilityGraph_adj] at hxy ⊢
          exact hxy.imp f.lt_iff_lt.mpr f.lt_iff_lt.mpr
        rcases hbip.mem_of_adj hfxy with ⟨hx₁, hy₂⟩ | ⟨hx₂, hy₁⟩
        · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx₁⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy₂⟩⟩
        · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx₂⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy₁⟩⟩
      have hcard_i : V₁_i.card ≤ V₁.card := by
        have hsub : V₁_i.image f ⊆ V₁ := fun y hy ↦ by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          exact (Finset.mem_filter.mp hx).2
        simpa [Finset.card_image_of_injective _ f.injective] using Finset.card_le_card hsub
      have hrep_i : (Order.comparabilityGraph (C i)).IsPermKRepresentable (max V₁_i.card 2) :=
        bipartite_isPermKRepresentable_max (Order.comparabilityGraph (C i)) hdisj_i huniv_i hbip_i
      have hgraph_conn : (Order.comparabilityGraph (C i)).Connected :=
        connected_comparabilityGraph_of_isConnectedPoset (hconn i)
      exact (posetDim_le_of_isPermKRepresentable_of_connected
        hgraph_conn hbip_i.isBipartite hrep_i).trans (max_le_max_right 2 hcard_i)
    rw [iso.posetDim_eq]
    rcases eq_or_lt_of_le (NeZero.one_le (n := n)) with rfl | hn2
    · exact (OrderIso.uniqueSigma C).posetDim_eq.trans_le (hdim_comp 0)
    · rw [Order.posetDim_sigma_of_two_le hn2]
      exact max_le (Nat.le_max_right _ _) (Finset.sup_le fun i _ ↦ hdim_comp i)
  · have : Subsingleton P := ⟨fun x ↦ False.elim (hneP ⟨x⟩)⟩
    rw [Order.posetDim_of_subsingleton P]
    exact Nat.zero_le _

/-- Whenever $2 \le |V_1|$, every finite partial order $P$ whose comparability graph has
bipartition `(V₁, V₂)` satisfies $\dim(P) \le |V_1|$. -/
theorem bipartite_posetDim_le {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    {V₁ V₂ : Finset P} (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Finset.univ)
    (hbip : (Order.comparabilityGraph P).IsBipartiteWith (V₁ : Set P) (V₂ : Set P))
    (hm : 2 ≤ V₁.card) :
    Order.posetDim P ≤ V₁.card := by
  simpa [max_eq_left hm] using bipartite_posetDim_le_max hdisj huniv hbip

/-- Whenever $2 \le |V_1| \le |V_2|$, every finite partial order $P$ whose comparability graph
has bipartition `(V₁, V₂)` satisfies $\dim(P) \le \min(|V_1|, |V_2|)$. -/
theorem bipartite_posetDim_le_min_of_card_le {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableEq P] {V₁ V₂ : Finset P}
    (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Finset.univ)
    (hbip : (Order.comparabilityGraph P).IsBipartiteWith (V₁ : Set P) (V₂ : Set P))
    (hm : 2 ≤ V₁.card) (hmn : V₁.card ≤ V₂.card) :
    Order.posetDim P ≤ min V₁.card V₂.card := by
  rw [min_eq_left hmn]
  exact bipartite_posetDim_le hdisj huniv hbip hm

end PosetDimensionUpperBound

/-! ### 5. Universal-Vertex Refinement of the Bipartite Upper Bound -/

section UniversalVertices

/-- **Universal-vertex upper bound without isolated vertices**: if $G$ has no isolated vertices
and $k < |V_1|$ vertices of $V_1$ are adjacent to all of $V_2$, then
$\mathcal{R}^p(G) \le |V_1| - k + 1$. -/
theorem bipartite_permRepNum_le_sub_add_of_not_isolated {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {V₁ V₂ : Finset V}
    (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Finset.univ)
    (hbip : G.IsBipartiteWith (V₁ : Set V) (V₂ : Set V))
    (hiso : ∀ v, ¬ G.IsIsolated v)
    (hk_lt : (V₁.filter (fun a ↦ V₂ ⊆ G.neighborFinset a)).card < V₁.card) :
    G.permRepNum ≤ V₁.card - (V₁.filter (fun a ↦ V₂ ⊆ G.neighborFinset a)).card + 1 := by
  have hrep : G.IsPermKRepresentable (relabelingPerms G V₁ V₂ hdisj huniv).length :=
    isPermKRepresentable_relabelingPerms G V₁ V₂ hdisj huniv hbip hiso
  have hperm : G.IsPermRepresentable := ⟨_, hrep⟩
  exact (hperm.permRepNum_le_iff.mpr hrep).trans
    (relabelingPerms_length_le_sub_add G V₁ V₂ hdisj huniv hk_lt)

/-- **Universal-vertex permutation `k`-representability**: every finite bipartite graph with
vertex partition `(V₁, V₂)` having $k$ universal vertices in $V_1$ is permutation
$\max(|V_1| - k + 1, 2)$-representable. -/
theorem bipartite_isPermKRepresentable_max_sub_add {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {V₁ V₂ : Finset V}
    (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Finset.univ)
    (hbip : G.IsBipartiteWith (V₁ : Set V) (V₂ : Set V)) :
    G.IsPermKRepresentable
      (max (V₁.card - (V₁.filter (fun a ↦ V₂ ⊆ G.neighborFinset a)).card + 1) 2) := by
  let U := V₁.filter (fun a ↦ V₂ ⊆ G.neighborFinset a)
  classical
  by_cases hcomp : ∀ a ∈ V₁, V₂ ⊆ G.neighborFinset a
  · exact (isPermKRepresentable_two_of_complete_bipartite hdisj huniv hbip hcomp).mono
      (Nat.le_max_right _ 2)
  · let _ : Fintype (NonIsolatedVert G) := Fintype.ofFinite (NonIsolatedVert G)
    let H := nonIsolatedGraph G
    let V₁' := nonIsolatedPart V₁ G
    let V₂' := nonIsolatedPart V₂ G
    have hdisj' := nonIsolatedPart_disjoint G hdisj
    have huniv' := nonIsolatedPart_union G huniv
    have hbip' := nonIsolatedGraph_isBipartiteWith G hdisj hbip
    have hiso' := nonIsolatedGraph_not_isolated G
    let U' := V₁'.filter (fun a ↦ V₂' ⊆ H.neighborFinset a)
    have hH_rep : H.IsPermKRepresentable (relabelingPerms H V₁' V₂' hdisj' huniv').length :=
      isPermKRepresentable_relabelingPerms H V₁' V₂' hdisj' huniv' hbip' hiso'
    have hlen : (relabelingPerms H V₁' V₂' hdisj' huniv').length ≤
        max (V₁.card - U.card + 1) 2 := by
      by_cases hcomp' : ∀ a ∈ V₁', V₂' ⊆ H.neighborFinset a
      · rw [relabelingPerms_length_of_complete H V₁' V₂' hdisj' huniv' hcomp']
        exact Nat.le_max_right _ 2
      · push Not at hcomp'
        obtain ⟨a₀, ha₀, hnot₀⟩ := hcomp'
        have hk'_lt : U'.card < V₁'.card := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq ↦
            hnot₀ (Finset.mem_filter.mp (heq.symm ▸ ha₀ : a₀ ∈ U')).2⟩)
        have hsub : (V₁' \ U').map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ V₁ \ U := by
          intro v hv
          obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv
          rw [Finset.mem_sdiff, Finset.mem_filter, not_and] at hx
          refine Finset.mem_sdiff.mpr ⟨mem_nonIsolatedPart.mp hx.1, fun hxU ↦ ?_⟩
          apply hx.2 hx.1
          intro y hy
          have hy₂ : y.1 ∈ V₂ := mem_nonIsolatedPart.mp hy
          have hadj : G.Adj x.1 y.1 :=
            (G.mem_neighborFinset x.1 y.1).mp ((Finset.mem_filter.mp hxU).2 hy₂)
          exact (H.mem_neighborFinset x y).mpr hadj
        have hdiff_le : V₁'.card - U'.card ≤ V₁.card - U.card := by
          have hU'_sub : U' ⊆ V₁' := fun _ hx ↦ (Finset.mem_filter.mp hx).1
          have hU_sub : U ⊆ V₁ := fun _ hx ↦ (Finset.mem_filter.mp hx).1
          have h1 : (V₁' \ U').card = V₁'.card - U'.card := Finset.card_sdiff_of_subset hU'_sub
          have h2 : (V₁ \ U).card = V₁.card - U.card := Finset.card_sdiff_of_subset hU_sub
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_map, h1, h2] at hcard
          exact hcard
        exact (relabelingPerms_length_le_sub_add H V₁' V₂' hdisj' huniv' hk'_lt).trans
          ((Nat.add_le_add_right hdiff_le 1).trans (Nat.le_max_left _ 2))
    exact isPermKRepresentable_of_induce_compl_isolated (Nat.le_max_right _ 2)
      (fun _ hv ↦ hv) (hH_rep.mono hlen)

/-- **Improved bipartite upper bound with universal vertices**: for every finite bipartite graph
with vertex partition `(V₁, V₂)` having $k$ universal vertices in $V_1$,
$\mathcal{R}^p(G) \le \max(|V_1| - k + 1, 2)$. -/
theorem bipartite_permRepNum_le_max_sub_add {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {V₁ V₂ : Finset V}
    (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Finset.univ)
    (hbip : G.IsBipartiteWith (V₁ : Set V) (V₂ : Set V)) :
    G.permRepNum ≤
      max (V₁.card - (V₁.filter (fun a ↦ V₂ ⊆ G.neighborFinset a)).card + 1) 2 :=
  (bipartite_isPermRepresentable G hdisj huniv hbip).permRepNum_le_iff.mpr
    (bipartite_isPermKRepresentable_max_sub_add G hdisj huniv hbip)

/-- Whenever $k < |V_1|$ vertices of $V_1$ are universal to $V_2$, every finite bipartite graph
(even with isolated vertices) satisfies $\mathcal{R}^p(G) \le |V_1| - k + 1$. -/
theorem bipartite_permRepNum_le_sub_add_of_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {V₁ V₂ : Finset V}
    (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Finset.univ)
    (hbip : G.IsBipartiteWith (V₁ : Set V) (V₂ : Set V))
    (hk_lt : (V₁.filter (fun a ↦ V₂ ⊆ G.neighborFinset a)).card < V₁.card) :
    G.permRepNum ≤ V₁.card - (V₁.filter (fun a ↦ V₂ ⊆ G.neighborFinset a)).card + 1 := by
  have hmax : max (V₁.card - (V₁.filter (fun a ↦ V₂ ⊆ G.neighborFinset a)).card + 1) 2 =
      V₁.card - (V₁.filter (fun a ↦ V₂ ⊆ G.neighborFinset a)).card + 1 := by
    omega
  simpa [hmax] using bipartite_permRepNum_le_max_sub_add G hdisj huniv hbip

/-- For every finite bipartite graph with vertex partition `(V₁, V₂)` having $k$ universal
vertices in $V_1$, $\mathcal{R}(G) \le \max(|V_1| - k + 1, 2)$. -/
theorem bipartite_repNum_le_max_sub_add {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {V₁ V₂ : Finset V}
    (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Finset.univ)
    (hbip : G.IsBipartiteWith (V₁ : Set V) (V₂ : Set V)) :
    G.repNum ≤
      max (V₁.card - (V₁.filter (fun a ↦ V₂ ⊆ G.neighborFinset a)).card + 1) 2 :=
  (bipartite_isPermRepresentable G hdisj huniv hbip).repNum_le_permRepNum.trans
    (bipartite_permRepNum_le_max_sub_add G hdisj huniv hbip)

end UniversalVertices

end Papers.arxiv_2109_03458
