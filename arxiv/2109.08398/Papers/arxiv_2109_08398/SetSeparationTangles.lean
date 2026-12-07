module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Reinhard Diestel, Christian Elbracht, Joshua Erde, and Maximilian Teegen,
"Duality and tangles of set separations", arXiv:2109.08398 (arXiv:2109.08398v2),
https://arxiv.org/abs/2109.08398. Original paper copyright (c) 2021 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2109_08398.DualityBasics
public import Papers.arxiv_2109_08398.ErrataWitnesses
public import Mathlib.Algebra.Notation.Indicator

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shifts, Submodularity, and Tangles of Set Separations (`arXiv:2109.08398v2`, Section 4.1)

Formalizes Section 4.1 (`sec:vtx_tangles_sets`) of Diestel, Elbracht, Erde, and Teegen
(*Duality and tangles of set separations*, `arXiv:2109.08398v2`):

- **Shifts and pullbacks**: `shiftRight G` (`(·)▷`), `shiftLeft G` (`(·)◁`), pullback maps
  `pullbackLeft` (`◁τ`) and `pullbackRight` (`▷τ`), commutation with orientation reversal
  (`shiftRight_rev`, `shiftLeft_rev`), and symmetry under swapping `X` and `Y`
  (`shiftLeft_eq_shiftRight_swap`).
- **Incidence order functions**: `leftOrder G` (`|·|_X`) and `rightOrder G` (`|·|_Y`),
  expressed directly via `Combinatorics.incidenceOrder` on `rightNeighbors G` and
  `leftNeighbors G`, nonnegativity, reversal invariance, and submodularity
  (`lem:order_submodular`: `leftOrder_isSubmodular`, `rightOrder_isSubmodular`).
- **Alternative edge-cut representation & monotonicity**: bipartite cut-edge count
  `bipartiteCutCard` (`|E(U, W)|`), `lem:set_shift_order_fn` (`leftOrder_eq_cut_identity`,
  plus the `K_{4,4}` counterexample `erratum_set_shift_order_fn_k44_fails`), and
  `lem:set_fixed_shift_order` (`rightOrder_shiftRight_le`, `leftOrder_shiftLeft_le`).
- **Direct standard Lean axioms proofs of main theorems**:
  - `thm:shifttangle_set` (`isSetTangle_pullbackRight`, `isSetTangle_pullbackLeft`): if `τ` is a
    set-separation tangle of `S_{4k}(X)`, then `▷τ ∩ S_k(Y)` is a set-separation tangle of `S_k(Y)`.
  - `thm:double_shift_set` (`double_shift_subset_set`): if `τ` is a set-separation tangle of
    `S_{16k}(X)`, `τ' = ▷τ ∩ S_{4k}(Y)`, and `τ'' = ◁τ' ∩ S_k(X)`, then `τ'' ⊆ τ`.
- **Concrete non-vacuity on `K_{4,4}`**: `k44OrderLtThreeTangle`, proving it is a genuine
  non-degenerate set-separation tangle of `sublevel Set.univ (leftOrder k44Graph) 3` (containing
  every singleton separation `({i}, univ)` of order `2 < 3`), and shifting via
  `isSetTangle_pullbackRight` to `Fin 4`.

## Main declarations

- `Papers.arxiv_2109_08398.shiftRight`, `Papers.arxiv_2109_08398.shiftLeft`,
  `Papers.arxiv_2109_08398.pullbackLeft`, `Papers.arxiv_2109_08398.pullbackRight`,
  `Papers.arxiv_2109_08398.shiftRight_rev`, `Papers.arxiv_2109_08398.shiftLeft_rev`.
- `Papers.arxiv_2109_08398.leftOrder`, `Papers.arxiv_2109_08398.rightOrder`,
  `Papers.arxiv_2109_08398.leftOrder_isSubmodular` (`lem:order_submodular`),
  `Papers.arxiv_2109_08398.rightOrder_isSubmodular`.
- `Papers.arxiv_2109_08398.bipartiteCutCard`,
  `Papers.arxiv_2109_08398.leftOrder_eq_cut_identity` (`lem:set_shift_order_fn`),
  `Papers.arxiv_2109_08398.literalSetShiftOrderRHS`,
  `Papers.arxiv_2109_08398.erratum_set_shift_order_fn_k44_fails`,
  `Papers.arxiv_2109_08398.rightOrder_shiftRight_le` (`lem:set_fixed_shift_order`),
  `Papers.arxiv_2109_08398.leftOrder_shiftLeft_le` (`lem:set_fixed_shift_order`).
- `Papers.arxiv_2109_08398.isSetTangle_pullbackRight` (`thm:shifttangle_set`),
  `Papers.arxiv_2109_08398.isSetTangle_pullbackLeft`,
  `Papers.arxiv_2109_08398.double_shift_subset_set` (`thm:double_shift_set`).
- `Papers.arxiv_2109_08398.k44OrderLtThreeTangle`,
  `Papers.arxiv_2109_08398.isSetTangle_k44OrderLtThreeTangle`,
  `Papers.arxiv_2109_08398.isSetTangle_k44_shifted`.

## Source correspondence

- `DualityASS.tex` (`arXiv:2109.08398v2`, Section 4.1):
  - Shift operators and pullbacks: `shiftRight`, `shiftLeft`, `pullbackLeft`, `pullbackRight`.
  - Order functions `|·|_X`, `|·|_Y`: `leftOrder`, `rightOrder`.
  - ``: `leftOrder_isSubmodular`, `rightOrder_isSubmodular`.
  - ``: `leftOrder_eq_cut_identity`,
    `erratum_set_shift_order_fn_k44_fails`.
  - ``: `rightOrder_shiftRight_le`, `leftOrder_shiftLeft_le`.
  - ``: `isSetTangle_pullbackRight`, `isSetTangle_pullbackLeft`.
  - ``: `double_shift_subset_set`.

## Formalization Notes

`leftOrder_eq_cut_identity` (``) includes the missing overlap
correction `- |E(A ∩ B, A_B^▷ ∩ B_A^▷)| / 2` omitted in `DualityASS.tex` (`arXiv:2109.08398v2`,
lines 403–405), disproved in the literal form on `K_{4,4}` by
`erratum_set_shift_order_fn_k44_fails`. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2109_08398

open Combinatorics

/-! ### 1. Shift Maps and Pullbacks Between `SetSeparation X` and `SetSeparation Y` -/

section Shifts

variable {X Y : Type*} (G : SimpleGraph (X ⊕ Y))

/-- First side of `(A, B)^▷` on `Y`: vertices `y ∈ Y` with `|N(y) ∩ A| ≥ |N(y) ∩ B|`. -/
noncomputable def shiftRightFst (s : SetSeparation X) : Set Y :=
  {y : Y | (rightNeighbors G y ∩ s.snd).ncard ≤ (rightNeighbors G y ∩ s.fst).ncard}

/-- Second side of `(A, B)^▷` on `Y`: vertices `y ∈ Y` with `|N(y) ∩ A| ≤ |N(y) ∩ B|`. -/
noncomputable def shiftRightSnd (s : SetSeparation X) : Set Y :=
  {y : Y | (rightNeighbors G y ∩ s.fst).ncard ≤ (rightNeighbors G y ∩ s.snd).ncard}

theorem shiftRight_union (s : SetSeparation X) :
    shiftRightFst G s ∪ shiftRightSnd G s = Set.univ := by
  ext y
  simp only [Set.mem_union, shiftRightFst, shiftRightSnd, Set.mem_ofPred_eq, Set.mem_univ,
    iff_true]
  exact le_total _ _

/-- The shift `(A, B)^▷` of an oriented separation of `X` to an oriented separation of `Y`. -/
noncomputable def shiftRight (s : SetSeparation X) : SetSeparation Y where
  fst := shiftRightFst G s
  snd := shiftRightSnd G s
  union_eq := shiftRight_union G s

/-- Definitional expansion of `shiftRight`. -/
theorem shiftRight_def (s : SetSeparation X) :
    shiftRight G s = ⟨shiftRightFst G s, shiftRightSnd G s, shiftRight_union G s⟩ := rfl

@[simp, grind =]
theorem mem_shiftRight_fst (s : SetSeparation X) (y : Y) :
    y ∈ (shiftRight G s).fst ↔
      (rightNeighbors G y ∩ s.snd).ncard ≤ (rightNeighbors G y ∩ s.fst).ncard := Iff.rfl

@[simp, grind =]
theorem mem_shiftRight_snd (s : SetSeparation X) (y : Y) :
    y ∈ (shiftRight G s).snd ↔
      (rightNeighbors G y ∩ s.fst).ncard ≤ (rightNeighbors G y ∩ s.snd).ncard := Iff.rfl

@[simp, grind =]
theorem shiftRight_rev (s : SetSeparation X) :
    shiftRight G (SeparationOrder.rev s) = SeparationOrder.rev (shiftRight G s) := by
  ext y <;> rfl

/-- First side of `(C, D)^◁` on `X`: vertices `x ∈ X` with `|N(x) ∩ C| ≥ |N(x) ∩ D|`. -/
noncomputable def shiftLeftFst (t : SetSeparation Y) : Set X :=
  {x : X | (leftNeighbors G x ∩ t.snd).ncard ≤ (leftNeighbors G x ∩ t.fst).ncard}

/-- Second side of `(C, D)^◁` on `X`: vertices `x ∈ X` with `|N(x) ∩ C| ≤ |N(x) ∩ D|`. -/
noncomputable def shiftLeftSnd (t : SetSeparation Y) : Set X :=
  {x : X | (leftNeighbors G x ∩ t.fst).ncard ≤ (leftNeighbors G x ∩ t.snd).ncard}

theorem shiftLeft_union (t : SetSeparation Y) :
    shiftLeftFst G t ∪ shiftLeftSnd G t = Set.univ := by
  ext x
  simp only [Set.mem_union, shiftLeftFst, shiftLeftSnd, Set.mem_ofPred_eq, Set.mem_univ,
    iff_true]
  exact le_total _ _

/-- The shift `(C, D)^◁` of an oriented separation of `Y` to an oriented separation of `X`. -/
noncomputable def shiftLeft (t : SetSeparation Y) : SetSeparation X where
  fst := shiftLeftFst G t
  snd := shiftLeftSnd G t
  union_eq := shiftLeft_union G t

/-- Definitional expansion of `shiftLeft`. -/
theorem shiftLeft_def (t : SetSeparation Y) :
    shiftLeft G t = ⟨shiftLeftFst G t, shiftLeftSnd G t, shiftLeft_union G t⟩ := rfl

@[simp, grind =]
theorem mem_shiftLeft_fst (t : SetSeparation Y) (x : X) :
    x ∈ (shiftLeft G t).fst ↔
      (leftNeighbors G x ∩ t.snd).ncard ≤ (leftNeighbors G x ∩ t.fst).ncard := Iff.rfl

@[simp, grind =]
theorem mem_shiftLeft_snd (t : SetSeparation Y) (x : X) :
    x ∈ (shiftLeft G t).snd ↔
      (leftNeighbors G x ∩ t.fst).ncard ≤ (leftNeighbors G x ∩ t.snd).ncard := Iff.rfl

@[simp, grind =]
theorem shiftLeft_rev (t : SetSeparation Y) :
    shiftLeft G (SeparationOrder.rev t) = SeparationOrder.rev (shiftLeft G t) := by
  ext x <;> rfl

/-- Graph symmetry identifies `shiftLeft G` with `shiftRight` on the swapped graph. -/
theorem shiftLeft_eq_shiftRight_swap (t : SetSeparation Y) :
    shiftLeft G t = shiftRight (G.comap (Equiv.sumComm Y X)) t := by
  ext x <;> simp [rightNeighbors_eq_leftNeighbors_swap]

/-- Pullback `◁τ := {s ∈ S(X) | s^▷ ∈ τ}` of a set of separations of `Y` along `shiftRight G`. -/
def pullbackLeft (τ : Set (SetSeparation Y)) : Set (SetSeparation X) :=
  {s : SetSeparation X | shiftRight G s ∈ τ}

/-- Pullback `▷τ := {t ∈ S(Y) | t^◁ ∈ τ}` of a set of separations of `X` along `shiftLeft G`. -/
def pullbackRight (τ : Set (SetSeparation X)) : Set (SetSeparation Y) :=
  {t : SetSeparation Y | shiftLeft G t ∈ τ}

@[simp, grind =]
theorem mem_pullbackLeft_iff (τ : Set (SetSeparation Y)) (s : SetSeparation X) :
    s ∈ pullbackLeft G τ ↔ shiftRight G s ∈ τ := Iff.rfl

@[simp, grind =]
theorem mem_pullbackRight_iff (τ : Set (SetSeparation X)) (t : SetSeparation Y) :
    t ∈ pullbackRight G τ ↔ shiftLeft G t ∈ τ := Iff.rfl

end Shifts

/-! ### 2. Order Functions `|·|_X`, `|·|_Y` and Submodularity (`lem:order_submodular`) -/

section OrderFunctions

variable {X Y : Type*} (G : SimpleGraph (X ⊕ Y))

/-- Order function `|A, B|_X` on `SetSeparation X` defined as
`∑ y ∈ Y, (min |N(y) ∩ A| |N(y) ∩ B| - |N(y) ∩ A ∩ B| / 2)`. -/
noncomputable def leftOrder [Fintype Y] (s : SetSeparation X) : ℝ :=
  incidenceOrder (rightNeighbors G) s

/-- Definitional expansion of `leftOrder`. -/
theorem leftOrder_def [Fintype Y] (s : SetSeparation X) :
    leftOrder G s = incidenceOrder (rightNeighbors G) s := rfl

/-- Order function `|C, D|_Y` on `SetSeparation Y` defined as
`∑ x ∈ X, (min |N(x) ∩ C| |N(x) ∩ D| - |N(x) ∩ C ∩ D| / 2)`. -/
noncomputable def rightOrder [Fintype X] (t : SetSeparation Y) : ℝ :=
  incidenceOrder (leftNeighbors G) t

/-- Definitional expansion of `rightOrder`. -/
theorem rightOrder_def [Fintype X] (t : SetSeparation Y) :
    rightOrder G t = incidenceOrder (leftNeighbors G) t := rfl

@[simp, grind =]
theorem leftOrder_rev [Fintype Y] (s : SetSeparation X) :
    leftOrder G (SeparationOrder.rev s) = leftOrder G s :=
  incidenceOrder_rev (rightNeighbors G) s

@[simp, grind =]
theorem rightOrder_rev [Fintype X] (t : SetSeparation Y) :
    rightOrder G (SeparationOrder.rev t) = rightOrder G t :=
  incidenceOrder_rev (leftNeighbors G) t

/-- Graph symmetry identifies `rightOrder G` with `leftOrder` on the swapped graph. -/
theorem rightOrder_eq_leftOrder_swap [Fintype X] (t : SetSeparation Y) :
    rightOrder G t = leftOrder (G.comap (Equiv.sumComm Y X)) t := by
  simp only [rightOrder_def, leftOrder_def, incidenceOrder_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hn : rightNeighbors (G.comap (Equiv.sumComm Y X)) x = leftNeighbors G x := by
    ext y
    change (G.comap (Equiv.sumComm Y X)).Adj (.inl y) (.inr x) ↔ G.Adj (.inl x) (.inr y)
    rw [SimpleGraph.comap_adj]
    exact G.adj_comm _ _
  rw [hn]

/-- `leftOrder G s` is nonnegative for finite `X, Y`. -/
theorem leftOrder_nonneg [Finite X] [Fintype Y] (s : SetSeparation X) :
    0 ≤ leftOrder G s :=
  incidenceOrder_nonneg (fun _ ↦ Set.toFinite _) s

/-- `rightOrder G t` is nonnegative for finite `X, Y`. -/
theorem rightOrder_nonneg [Fintype X] [Finite Y] (t : SetSeparation Y) :
    0 ≤ rightOrder G t :=
  incidenceOrder_nonneg (fun _ ↦ Set.toFinite _) t

/-- `lem:order_submodular`: `|·|_X` is submodular on `SetSeparation X`. -/
theorem leftOrder_isSubmodular [Finite X] [Fintype Y] :
    TauCeti.IsSubmodular (leftOrder G) :=
  isSubmodular_incidenceOrder (fun _ ↦ Set.toFinite _)

/-- Symmetry counterpart of `lem:order_submodular`: `|·|_Y` is submodular on `SetSeparation Y`. -/
theorem rightOrder_isSubmodular [Fintype X] [Finite Y] :
    TauCeti.IsSubmodular (rightOrder G) :=
  isSubmodular_incidenceOrder (fun _ ↦ Set.toFinite _)

end OrderFunctions

/-! ### 3. Cut-Edge Identity and Shift Order Monotonicity
(`lem:set_shift_order_fn`, `lem:set_fixed_shift_order`) -/

section ShiftOrderMonotonicity

variable {X Y : Type*} (G : SimpleGraph (X ⊕ Y))

/-- Cardinality `|E_G(A, C)|` of edges in `G` between `A ⊆ X` and `C ⊆ Y`, defined via the
bipartite incidence sum `∑ a ∈ A, |N(a) ∩ C|`. -/
noncomputable def bipartiteCutCard [Fintype X] (A : Set X) (C : Set Y) : ℕ :=
  ∑ x : X, A.indicator (fun x ↦ (leftNeighbors G x ∩ C).ncard) x

/-- Definitional expansion of `bipartiteCutCard`. -/
theorem bipartiteCutCard_def [Fintype X] (A : Set X) (C : Set Y) :
    bipartiteCutCard G A C =
      ∑ x : X, A.indicator (fun x ↦ (leftNeighbors G x ∩ C).ncard) x := rfl

private theorem ncard_setOf_eq_sum_ite {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] :
    ({a : α | P a} : Set α).ncard = ∑ a : α, if P a then 1 else 0 := by
  have h1 : ({a : α | P a} : Set α).ncard = (Finset.univ.filter P).card := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    congr 1
    ext a
    simp
  rw [h1, Finset.card_filter]

/-- Double counting for `bipartiteCutCard G A C`: summing `|N(x) ∩ C|` over `x ∈ A` equals
summing `|N(y) ∩ A|` over `y ∈ C`. -/
theorem bipartiteCutCard_eq_sum_right [Fintype X] [Fintype Y] (A : Set X) (C : Set Y) :
    bipartiteCutCard G A C =
      ∑ y : Y, C.indicator (fun y ↦ (rightNeighbors G y ∩ A).ncard) y := by
  classical
  let rel : X → Y → Prop := fun x y ↦ G.Adj (.inl x) (.inr y) ∧ x ∈ A ∧ y ∈ C
  have hl : (∑ x : X, A.indicator (fun x ↦ (leftNeighbors G x ∩ C).ncard) x) =
      ∑ x : X, ∑ y : Y, if rel x y then 1 else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      have heq : leftNeighbors G x ∩ C = ({y : Y | rel x y} : Set Y) := by
        ext y; simp [rel, hx]
      rw [heq]
      exact ncard_setOf_eq_sum_ite (fun y ↦ rel x y)
    · rw [Set.indicator_of_notMem hx]
      symm
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      simp [rel, hx]
  have hr : (∑ y : Y, C.indicator (fun y ↦ (rightNeighbors G y ∩ A).ncard) y) =
      ∑ y : Y, ∑ x : X, if rel x y then 1 else 0 := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y ∈ C
    · rw [Set.indicator_of_mem hy]
      have heq : rightNeighbors G y ∩ A = ({x : X | rel x y} : Set X) := by
        ext x; simp [rel, hy]
      rw [heq]
      exact ncard_setOf_eq_sum_ite (fun x ↦ rel x y)
    · rw [Set.indicator_of_notMem hy]
      symm
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      simp [rel, hy]
  rw [bipartiteCutCard_def, hl, hr, Finset.sum_comm]

/-- Cast identity expressing `(bipartiteCutCard G A C : ℝ)` as a real indicator sum over `X`. -/
theorem bipartiteCutCard_sum_split [Fintype X] (A : Set X) (C : Set Y) :
    (bipartiteCutCard G A C : ℝ) =
      ∑ x : X, A.indicator (fun x ↦ ((leftNeighbors G x ∩ C).ncard : ℝ)) x := by
  rw [bipartiteCutCard_def]
  push_cast
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ A
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx]

private theorem bipartiteCutCard_cast_right [Fintype X] [Fintype Y] (A : Set X) (C : Set Y) :
    (bipartiteCutCard G A C : ℝ) =
      ∑ y : Y, C.indicator (fun y ↦ ((rightNeighbors G y ∩ A).ncard : ℝ)) y := by
  rw [bipartiteCutCard_eq_sum_right]
  push_cast
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : y ∈ C
  · simp [Set.indicator_of_mem hy]
  · simp [Set.indicator_of_notMem hy]

/-- Repaired `lem:set_shift_order_fn`: for every `(A, B) ∈ S(X)`,
`|A, B|_X = |E(B, A^▷_B)| + |E(A, B^▷_A)| - |E(X, A^▷_B ∩ B^▷_A)| / 2 - |E(A ∩ B, Y)| / 2`
`- |E(A ∩ B, A^▷_B ∩ B^▷_A)| / 2` (accounting for the double subtraction on tied vertices `y`
adjacent to elements of `A ∩ B`). -/
theorem leftOrder_eq_cut_identity [Fintype X] [Fintype Y] (s : SetSeparation X) :
    leftOrder G s =
      (bipartiteCutCard G s.snd (shiftRight G s).fst : ℝ) +
      (bipartiteCutCard G s.fst (shiftRight G s).snd : ℝ) -
      (bipartiteCutCard G Set.univ ((shiftRight G s).fst ∩ (shiftRight G s).snd) : ℝ) / 2 -
      (bipartiteCutCard G (s.fst ∩ s.snd) Set.univ : ℝ) / 2 -
      (bipartiteCutCard G (s.fst ∩ s.snd)
        ((shiftRight G s).fst ∩ (shiftRight G s).snd) : ℝ) / 2 := by
  have hL : leftOrder G s =
      ∑ y : Y, ((min (rightNeighbors G y ∩ s.fst).ncard (rightNeighbors G y ∩ s.snd).ncard : ℝ) -
        ((rightNeighbors G y ∩ s.fst ∩ s.snd).ncard : ℝ) / 2) := by
    simp only [leftOrder_def, incidenceOrder_def, fiberOrder_def]
  have h1 : (bipartiteCutCard G s.snd (shiftRight G s).fst : ℝ) =
      ∑ y : Y, (shiftRight G s).fst.indicator
        (fun y ↦ ((rightNeighbors G y ∩ s.snd).ncard : ℝ)) y :=
    bipartiteCutCard_cast_right G s.snd (shiftRight G s).fst
  have h2 : (bipartiteCutCard G s.fst (shiftRight G s).snd : ℝ) =
      ∑ y : Y, (shiftRight G s).snd.indicator
        (fun y ↦ ((rightNeighbors G y ∩ s.fst).ncard : ℝ)) y :=
    bipartiteCutCard_cast_right G s.fst (shiftRight G s).snd
  have h3 : (bipartiteCutCard G Set.univ ((shiftRight G s).fst ∩ (shiftRight G s).snd) : ℝ) =
      ∑ y : Y, ((shiftRight G s).fst ∩ (shiftRight G s).snd).indicator
        (fun y ↦ ((rightNeighbors G y).ncard : ℝ)) y := by
    rw [bipartiteCutCard_cast_right]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp
  have h4 : (bipartiteCutCard G (s.fst ∩ s.snd) Set.univ : ℝ) =
      ∑ y : Y, ((rightNeighbors G y ∩ s.fst ∩ s.snd).ncard : ℝ) := by
    rw [bipartiteCutCard_cast_right]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Set.indicator_of_mem (Set.mem_univ y)]
    congr 2
    ext x; simp only [Set.mem_inter_iff]; tauto
  have h5 : (bipartiteCutCard G (s.fst ∩ s.snd)
        ((shiftRight G s).fst ∩ (shiftRight G s).snd) : ℝ) =
      ∑ y : Y, ((shiftRight G s).fst ∩ (shiftRight G s).snd).indicator
        (fun y ↦ ((rightNeighbors G y ∩ s.fst ∩ s.snd).ncard : ℝ)) y := by
    rw [bipartiteCutCard_cast_right]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y ∈ (shiftRight G s).fst ∩ (shiftRight G s).snd
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
      congr 2
      ext x; simp only [Set.mem_inter_iff]; tauto
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
  rw [hL, h1, h2, h3, h4, h5]
  simp_rw [Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hy_fst : y ∈ (shiftRight G s).fst ↔
      (rightNeighbors G y ∩ s.snd).ncard ≤ (rightNeighbors G y ∩ s.fst).ncard := Iff.rfl
  have hy_snd : y ∈ (shiftRight G s).snd ↔
      (rightNeighbors G y ∩ s.fst).ncard ≤ (rightNeighbors G y ∩ s.snd).ncard := Iff.rfl
  rcases lt_trichotomy (rightNeighbors G y ∩ s.fst).ncard (rightNeighbors G y ∩ s.snd).ncard with
    hlt | heq | hgt
  · have hnf : y ∉ (shiftRight G s).fst := fun h ↦ absurd (hy_fst.mp h) (not_le_of_gt hlt)
    have hys : y ∈ (shiftRight G s).snd := hy_snd.mpr hlt.le
    have hni : y ∉ (shiftRight G s).fst ∩ (shiftRight G s).snd := fun h ↦ hnf h.1
    rw [Set.indicator_of_notMem hnf, Set.indicator_of_mem hys, Set.indicator_of_notMem hni,
      Set.indicator_of_notMem hni, min_eq_left (Nat.cast_le.mpr hlt.le)]
    ring
  · have hyf : y ∈ (shiftRight G s).fst := hy_fst.mpr heq.ge
    have hys : y ∈ (shiftRight G s).snd := hy_snd.mpr heq.le
    have hyi : y ∈ (shiftRight G s).fst ∩ (shiftRight G s).snd := ⟨hyf, hys⟩
    have hu : (rightNeighbors G y ∩ s.fst) ∪ (rightNeighbors G y ∩ s.snd) =
        rightNeighbors G y := by
      ext x
      simp only [Set.mem_union, Set.mem_inter_iff]
      refine ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ ?_⟩
      rcases s.mem_fst_or_snd x with hf | hs
      · exact Or.inl ⟨hx, hf⟩
      · exact Or.inr ⟨hx, hs⟩
    have hi : (rightNeighbors G y ∩ s.fst) ∩ (rightNeighbors G y ∩ s.snd) =
        rightNeighbors G y ∩ s.fst ∩ s.snd := by
      ext x; simp only [Set.mem_inter_iff]; tauto
    have hc := Set.ncard_union_add_ncard_inter (rightNeighbors G y ∩ s.fst)
      (rightNeighbors G y ∩ s.snd) (Set.toFinite _) (Set.toFinite _)
    rw [hu, hi] at hc
    have hcR : ((rightNeighbors G y).ncard : ℝ) +
        ((rightNeighbors G y ∩ s.fst ∩ s.snd).ncard : ℝ) =
        ((rightNeighbors G y ∩ s.fst).ncard : ℝ) + ((rightNeighbors G y ∩ s.snd).ncard : ℝ) := by
      exact_mod_cast hc
    rw [Set.indicator_of_mem hyf, Set.indicator_of_mem hys, Set.indicator_of_mem hyi,
      Set.indicator_of_mem hyi, min_eq_left (by simp [heq])]
    have heqR : ((rightNeighbors G y ∩ s.fst).ncard : ℝ) =
        ((rightNeighbors G y ∩ s.snd).ncard : ℝ) := by exact_mod_cast heq
    rw [heqR] at hcR ⊢
    generalize ((rightNeighbors G y ∩ s.snd).ncard : ℝ) = a at hcR ⊢
    generalize ((rightNeighbors G y).ncard : ℝ) = d at hcR ⊢
    generalize ((rightNeighbors G y ∩ s.fst ∩ s.snd).ncard : ℝ) = c at hcR ⊢
    linarith
  · have hyf : y ∈ (shiftRight G s).fst := hy_fst.mpr hgt.le
    have hns : y ∉ (shiftRight G s).snd := fun h ↦ absurd (hy_snd.mp h) (not_le_of_gt hgt)
    have hni : y ∉ (shiftRight G s).fst ∩ (shiftRight G s).snd := fun h ↦ hns h.2
    rw [Set.indicator_of_mem hyf, Set.indicator_of_notMem hns, Set.indicator_of_notMem hni,
      Set.indicator_of_notMem hni, min_eq_right (Nat.cast_le.mpr hgt.le)]
    ring

private theorem fiberOrder_shiftRight_le (s : SetSeparation X) (x : X)
    [Finite (leftNeighbors G x)] :
    fiberOrder (leftNeighbors G x) (shiftRight G s) ≤
      s.fst.indicator (fun x ↦ ((leftNeighbors G x ∩ (shiftRight G s).snd).ncard : ℝ)) x +
      s.snd.indicator (fun x ↦ ((leftNeighbors G x ∩ (shiftRight G s).fst).ncard : ℝ)) x -
      ((leftNeighbors G x ∩ (shiftRight G s).fst ∩ (shiftRight G s).snd).ncard : ℝ) / 2 -
      (s.fst ∩ s.snd).indicator (fun x ↦ ((leftNeighbors G x).ncard : ℝ)) x / 2 -
      (s.fst ∩ s.snd).indicator (fun x ↦
        ((leftNeighbors G x ∩ ((shiftRight G s).fst ∩ (shiftRight G s).snd)).ncard : ℝ)) x /
        2 := by
  rw [fiberOrder_def]
  have hinter_eq : leftNeighbors G x ∩ ((shiftRight G s).fst ∩ (shiftRight G s).snd) =
      leftNeighbors G x ∩ (shiftRight G s).fst ∩ (shiftRight G s).snd := by
    ext y; simp only [Set.mem_inter_iff]; tauto
  rcases s.mem_fst_or_snd x with hx_fst | hx_snd
  · by_cases hx_snd : x ∈ s.snd
    · have hmem_inter : x ∈ s.fst ∩ s.snd := ⟨hx_fst, hx_snd⟩
      rw [Set.indicator_of_mem hx_fst, Set.indicator_of_mem hx_snd,
        Set.indicator_of_mem hmem_inter, Set.indicator_of_mem hmem_inter, hinter_eq]
      have hu : (leftNeighbors G x ∩ (shiftRight G s).fst) ∪
          (leftNeighbors G x ∩ (shiftRight G s).snd) = leftNeighbors G x := by
        ext y
        simp only [Set.mem_union, Set.mem_inter_iff]
        refine ⟨fun h ↦ h.elim And.left And.left, fun hy ↦ ?_⟩
        rcases (shiftRight G s).mem_fst_or_snd y with hf | hs
        · exact Or.inl ⟨hy, hf⟩
        · exact Or.inr ⟨hy, hs⟩
      have hi : (leftNeighbors G x ∩ (shiftRight G s).fst) ∩
          (leftNeighbors G x ∩ (shiftRight G s).snd) =
          leftNeighbors G x ∩ (shiftRight G s).fst ∩ (shiftRight G s).snd := by
        ext y; simp only [Set.mem_inter_iff]; tauto
      have hfin : (leftNeighbors G x).Finite := ‹_›
      have hc := Set.ncard_union_add_ncard_inter (leftNeighbors G x ∩ (shiftRight G s).fst)
        (leftNeighbors G x ∩ (shiftRight G s).snd) (hfin.inter_of_left _) (hfin.inter_of_left _)
      rw [hu, hi] at hc
      have hcR : ((leftNeighbors G x).ncard : ℝ) +
          ((leftNeighbors G x ∩ (shiftRight G s).fst ∩ (shiftRight G s).snd).ncard : ℝ) =
          ((leftNeighbors G x ∩ (shiftRight G s).fst).ncard : ℝ) +
          ((leftNeighbors G x ∩ (shiftRight G s).snd).ncard : ℝ) := by
        exact_mod_cast hc
      have hmin : min ((leftNeighbors G x ∩ (shiftRight G s).fst).ncard : ℝ)
          ((leftNeighbors G x ∩ (shiftRight G s).snd).ncard : ℝ) ≤
          (((leftNeighbors G x ∩ (shiftRight G s).fst).ncard : ℝ) +
          ((leftNeighbors G x ∩ (shiftRight G s).snd).ncard : ℝ)) / 2 := by
        rcases le_total (leftNeighbors G x ∩ (shiftRight G s).fst).ncard
          (leftNeighbors G x ∩ (shiftRight G s).snd).ncard with h | h
        · have hR : ((leftNeighbors G x ∩ (shiftRight G s).fst).ncard : ℝ) ≤
            ((leftNeighbors G x ∩ (shiftRight G s).snd).ncard : ℝ) := Nat.cast_le.mpr h
          rw [min_eq_left hR]; linarith
        · have hR : ((leftNeighbors G x ∩ (shiftRight G s).snd).ncard : ℝ) ≤
            ((leftNeighbors G x ∩ (shiftRight G s).fst).ncard : ℝ) := Nat.cast_le.mpr h
          rw [min_eq_right hR]; linarith
      linarith
    · have hni : x ∉ s.fst ∩ s.snd := fun h ↦ hx_snd h.2
      rw [Set.indicator_of_mem hx_fst, Set.indicator_of_notMem hx_snd,
        Set.indicator_of_notMem hni, Set.indicator_of_notMem hni]
      have hm : min ((leftNeighbors G x ∩ (shiftRight G s).fst).ncard : ℝ)
          ((leftNeighbors G x ∩ (shiftRight G s).snd).ncard : ℝ) ≤
          ((leftNeighbors G x ∩ (shiftRight G s).snd).ncard : ℝ) := min_le_right _ _
      linarith
  · by_cases hx_fst : x ∈ s.fst
    · have hni : x ∈ s.fst ∩ s.snd := ⟨hx_fst, hx_snd⟩
      rw [Set.indicator_of_mem hx_fst, Set.indicator_of_mem hx_snd,
        Set.indicator_of_mem hni, Set.indicator_of_mem hni, hinter_eq]
      have hu : (leftNeighbors G x ∩ (shiftRight G s).fst) ∪
          (leftNeighbors G x ∩ (shiftRight G s).snd) = leftNeighbors G x := by
        ext y
        simp only [Set.mem_union, Set.mem_inter_iff]
        refine ⟨fun h ↦ h.elim And.left And.left, fun hy ↦ ?_⟩
        rcases (shiftRight G s).mem_fst_or_snd y with hf | hs
        · exact Or.inl ⟨hy, hf⟩
        · exact Or.inr ⟨hy, hs⟩
      have hi : (leftNeighbors G x ∩ (shiftRight G s).fst) ∩
          (leftNeighbors G x ∩ (shiftRight G s).snd) =
          leftNeighbors G x ∩ (shiftRight G s).fst ∩ (shiftRight G s).snd := by
        ext y; simp only [Set.mem_inter_iff]; tauto
      have hfin : (leftNeighbors G x).Finite := ‹_›
      have hc := Set.ncard_union_add_ncard_inter (leftNeighbors G x ∩ (shiftRight G s).fst)
        (leftNeighbors G x ∩ (shiftRight G s).snd) (hfin.inter_of_left _) (hfin.inter_of_left _)
      rw [hu, hi] at hc
      have hcR : ((leftNeighbors G x).ncard : ℝ) +
          ((leftNeighbors G x ∩ (shiftRight G s).fst ∩ (shiftRight G s).snd).ncard : ℝ) =
          ((leftNeighbors G x ∩ (shiftRight G s).fst).ncard : ℝ) +
          ((leftNeighbors G x ∩ (shiftRight G s).snd).ncard : ℝ) := by
        exact_mod_cast hc
      have hmin : min ((leftNeighbors G x ∩ (shiftRight G s).fst).ncard : ℝ)
          ((leftNeighbors G x ∩ (shiftRight G s).snd).ncard : ℝ) ≤
          (((leftNeighbors G x ∩ (shiftRight G s).fst).ncard : ℝ) +
          ((leftNeighbors G x ∩ (shiftRight G s).snd).ncard : ℝ)) / 2 := by
        rcases le_total (leftNeighbors G x ∩ (shiftRight G s).fst).ncard
          (leftNeighbors G x ∩ (shiftRight G s).snd).ncard with h | h
        · have hR : ((leftNeighbors G x ∩ (shiftRight G s).fst).ncard : ℝ) ≤
            ((leftNeighbors G x ∩ (shiftRight G s).snd).ncard : ℝ) := Nat.cast_le.mpr h
          rw [min_eq_left hR]; linarith
        · have hR : ((leftNeighbors G x ∩ (shiftRight G s).snd).ncard : ℝ) ≤
            ((leftNeighbors G x ∩ (shiftRight G s).fst).ncard : ℝ) := Nat.cast_le.mpr h
          rw [min_eq_right hR]; linarith
      linarith
    · have hni : x ∉ s.fst ∩ s.snd := fun h ↦ hx_fst h.1
      rw [Set.indicator_of_notMem hx_fst, Set.indicator_of_mem hx_snd,
        Set.indicator_of_notMem hni, Set.indicator_of_notMem hni]
      have hm : min ((leftNeighbors G x ∩ (shiftRight G s).fst).ncard : ℝ)
          ((leftNeighbors G x ∩ (shiftRight G s).snd).ncard : ℝ) ≤
          ((leftNeighbors G x ∩ (shiftRight G s).fst).ncard : ℝ) := min_le_left _ _
      linarith

/-- `lem:set_fixed_shift_order` (forward): shifting `(A, B) ∈ S(X)` to `(A, B)^▷ ∈ S(Y)` never
increases the incidence order: `|(A, B)^▷|_Y ≤ |A, B|_X`. -/
theorem rightOrder_shiftRight_le [Fintype X] [Fintype Y] (s : SetSeparation X) :
    rightOrder G (shiftRight G s) ≤ leftOrder G s := by
  rw [leftOrder_eq_cut_identity]
  have hr : rightOrder G (shiftRight G s) =
      ∑ x : X, fiberOrder (leftNeighbors G x) (shiftRight G s) := rfl
  have h1 : (bipartiteCutCard G s.snd (shiftRight G s).fst : ℝ) =
      ∑ x : X, s.snd.indicator
        (fun x ↦ ((leftNeighbors G x ∩ (shiftRight G s).fst).ncard : ℝ)) x :=
    bipartiteCutCard_sum_split G s.snd (shiftRight G s).fst
  have h2 : (bipartiteCutCard G s.fst (shiftRight G s).snd : ℝ) =
      ∑ x : X, s.fst.indicator
        (fun x ↦ ((leftNeighbors G x ∩ (shiftRight G s).snd).ncard : ℝ)) x :=
    bipartiteCutCard_sum_split G s.fst (shiftRight G s).snd
  have h3 : (bipartiteCutCard G Set.univ ((shiftRight G s).fst ∩ (shiftRight G s).snd) : ℝ) =
      ∑ x : X, ((leftNeighbors G x ∩ (shiftRight G s).fst ∩ (shiftRight G s).snd).ncard : ℝ) := by
    rw [bipartiteCutCard_sum_split]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Set.indicator_of_mem (Set.mem_univ x)]
    congr 2; ext y; simp only [Set.mem_inter_iff]; tauto
  have h4 : (bipartiteCutCard G (s.fst ∩ s.snd) Set.univ : ℝ) =
      ∑ x : X, (s.fst ∩ s.snd).indicator (fun x ↦ ((leftNeighbors G x).ncard : ℝ)) x := by
    rw [bipartiteCutCard_sum_split]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp
  have h5 : (bipartiteCutCard G (s.fst ∩ s.snd)
        ((shiftRight G s).fst ∩ (shiftRight G s).snd) : ℝ) =
      ∑ x : X, (s.fst ∩ s.snd).indicator
        (fun x ↦ ((leftNeighbors G x ∩
          ((shiftRight G s).fst ∩ (shiftRight G s).snd)).ncard : ℝ)) x :=
    bipartiteCutCard_sum_split G (s.fst ∩ s.snd) ((shiftRight G s).fst ∩ (shiftRight G s).snd)
  rw [hr, h1, h2, h3, h4, h5]
  simp_rw [Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have : Finite (leftNeighbors G x) := Set.toFinite _
  have h := fiberOrder_shiftRight_le G s x
  linarith

/-- `lem:set_fixed_shift_order` (reverse): shifting `(C, D) ∈ S(Y)` to `(C, D)^◁ ∈ S(X)` never
increases the incidence order: `|(C, D)^◁|_X ≤ |C, D|_Y`. -/
theorem leftOrder_shiftLeft_le [Fintype X] [Fintype Y] (t : SetSeparation Y) :
    leftOrder G (shiftLeft G t) ≤ rightOrder G t := by
  rw [shiftLeft_eq_shiftRight_swap, rightOrder_eq_leftOrder_swap]
  have heq : leftOrder G (shiftRight (G.comap (Equiv.sumComm Y X)) t) =
      rightOrder (G.comap (Equiv.sumComm Y X))
        (shiftRight (G.comap (Equiv.sumComm Y X)) t) := by
    rw [rightOrder_eq_leftOrder_swap]
    simp only [leftOrder_def, incidenceOrder_def]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hn : rightNeighbors ((G.comap (Equiv.sumComm Y X)).comap (Equiv.sumComm X Y)) y =
        rightNeighbors G y := by
      ext x
      change ((G.comap (Equiv.sumComm Y X)).comap (Equiv.sumComm X Y)).Adj (.inl x) (.inr y) ↔
        G.Adj (.inl x) (.inr y)
      rw [SimpleGraph.comap_adj, SimpleGraph.comap_adj]
      simp
    rw [hn]
  rw [heq]
  exact rightOrder_shiftRight_le (G.comap (Equiv.sumComm Y X)) t

end ShiftOrderMonotonicity

/-! ### 4. Direct Proofs of `thm:shifttangle_set` (`4k`) and `thm:double_shift_set` (`16k`) -/

section TangleShiftTheorems

variable {X Y : Type*} (G : SimpleGraph (X ⊕ Y))

/-- Exact evaluation `|(Z, X)|_X = ∑ z ∈ Z, |N(z)| / 2` for `(Z, Set.univ)`. -/
theorem leftOrder_univ_right [Fintype X] [Fintype Y] (Z : Set X) :
    leftOrder G ⟨Z, Set.univ, Set.union_univ Z⟩ =
      ∑ x : X, Z.indicator (fun x ↦ ((leftNeighbors G x).ncard : ℝ) / 2) x := by
  have hsum : (∑ x : X, Z.indicator (fun x ↦ ((leftNeighbors G x).ncard : ℝ)) x) =
      (bipartiteCutCard G Z Set.univ : ℝ) := by
    rw [bipartiteCutCard_sum_split]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp
  have hhalf : (bipartiteCutCard G Z Set.univ : ℝ) / 2 =
      ∑ x : X, Z.indicator (fun x ↦ ((leftNeighbors G x).ncard : ℝ) / 2) x := by
    rw [← hsum, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ Z
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  rw [← hhalf, bipartiteCutCard_cast_right, leftOrder_def, incidenceOrder_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Set.indicator_of_mem (Set.mem_univ y), fiberOrder_def, Set.inter_univ]
  have hle : (rightNeighbors G y ∩ Z).ncard ≤ (rightNeighbors G y).ncard :=
    Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)
  have hleR : ((rightNeighbors G y ∩ Z).ncard : ℝ) ≤ ((rightNeighbors G y).ncard : ℝ) :=
    Nat.cast_le.mpr hle
  have hinter : rightNeighbors G y ∩ Z ∩ Set.univ = rightNeighbors G y ∩ Z := Set.inter_univ _
  rw [hinter, min_eq_left hleR]
  ring

private theorem half_ncard_le_fiberOrder_of_le [Finite Y] {t : SetSeparation Y} {z : X}
    (hle : (leftNeighbors G z ∩ t.fst).ncard ≤ (leftNeighbors G z ∩ t.snd).ncard) :
    ((leftNeighbors G z ∩ t.fst).ncard : ℝ) / 2 ≤ fiberOrder (leftNeighbors G z) t := by
  rw [fiberOrder_def, min_eq_left (Nat.cast_le.mpr hle)]
  have hsub : (leftNeighbors G z ∩ t.fst ∩ t.snd).ncard ≤ (leftNeighbors G z ∩ t.fst).ncard :=
    Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)
  have hsubR : ((leftNeighbors G z ∩ t.fst ∩ t.snd).ncard : ℝ) ≤
      ((leftNeighbors G z ∩ t.fst).ncard : ℝ) := Nat.cast_le.mpr hsub
  linarith

/-- Key covering inequality: if `Z = X \ (C₁^◁ ∪ C₂^◁ ∪ C₃^◁)` and `C₁ ∪ C₂ ∪ C₃ = Y`, then
`|(Z, X)|_X ≤ |C₁, D₁|_Y + |C₂, D₂|_Y + |C₃, D₃|_Y`. -/
private theorem leftOrder_sdiff_union_le [Fintype X] [Fintype Y]
    {t₁ t₂ t₃ : SetSeparation Y} (huniv : t₁.fst ∪ t₂.fst ∪ t₃.fst = Set.univ) :
    let Z : Set X := ((shiftLeft G t₁).fst ∪ (shiftLeft G t₂).fst ∪ (shiftLeft G t₃).fst)ᶜ
    leftOrder G ⟨Z, Set.univ, Set.union_univ Z⟩ ≤
      rightOrder G t₁ + rightOrder G t₂ + rightOrder G t₃ := by
  intro Z
  rw [leftOrder_univ_right]
  have hZ : ∀ z ∈ Z, ((leftNeighbors G z).ncard : ℝ) / 2 ≤
      fiberOrder (leftNeighbors G z) t₁ + fiberOrder (leftNeighbors G z) t₂ +
      fiberOrder (leftNeighbors G z) t₃ := by
    intro z hz
    have hle1 : (leftNeighbors G z ∩ t₁.fst).ncard ≤ (leftNeighbors G z ∩ t₁.snd).ncard := by
      have hnot : z ∉ (shiftLeft G t₁).fst := fun h ↦ hz (Or.inl (Or.inl h))
      exact (mem_shiftLeft_snd G t₁ z).mp (((shiftLeft G t₁).mem_fst_or_snd z).resolve_left hnot)
    have hle2 : (leftNeighbors G z ∩ t₂.fst).ncard ≤ (leftNeighbors G z ∩ t₂.snd).ncard := by
      have hnot : z ∉ (shiftLeft G t₂).fst := fun h ↦ hz (Or.inl (Or.inr h))
      exact (mem_shiftLeft_snd G t₂ z).mp (((shiftLeft G t₂).mem_fst_or_snd z).resolve_left hnot)
    have hle3 : (leftNeighbors G z ∩ t₃.fst).ncard ≤ (leftNeighbors G z ∩ t₃.snd).ncard := by
      have hnot : z ∉ (shiftLeft G t₃).fst := fun h ↦ hz (Or.inr h)
      exact (mem_shiftLeft_snd G t₃ z).mp (((shiftLeft G t₃).mem_fst_or_snd z).resolve_left hnot)
    have hhalf1 := half_ncard_le_fiberOrder_of_le G hle1
    have hhalf2 := half_ncard_le_fiberOrder_of_le G hle2
    have hhalf3 := half_ncard_le_fiberOrder_of_le G hle3
    have hu : leftNeighbors G z = (leftNeighbors G z ∩ t₁.fst) ∪
        (leftNeighbors G z ∩ t₂.fst) ∪ (leftNeighbors G z ∩ t₃.fst) := by
      ext y
      have hy : y ∈ t₁.fst ∪ t₂.fst ∪ t₃.fst := huniv.symm ▸ Set.mem_univ y
      simp only [Set.mem_union, Set.mem_inter_iff] at hy ⊢
      tauto
    have h12 := Set.ncard_union_le (leftNeighbors G z ∩ t₁.fst) (leftNeighbors G z ∩ t₂.fst)
    have h123 := Set.ncard_union_le
      ((leftNeighbors G z ∩ t₁.fst) ∪ (leftNeighbors G z ∩ t₂.fst)) (leftNeighbors G z ∩ t₃.fst)
    rw [← hu] at h123
    have hcov : (leftNeighbors G z).ncard ≤ (leftNeighbors G z ∩ t₁.fst).ncard +
        (leftNeighbors G z ∩ t₂.fst).ncard + (leftNeighbors G z ∩ t₃.fst).ncard := by omega
    have hcovR : ((leftNeighbors G z).ncard : ℝ) ≤
        ((leftNeighbors G z ∩ t₁.fst).ncard : ℝ) +
        ((leftNeighbors G z ∩ t₂.fst).ncard : ℝ) +
        ((leftNeighbors G z ∩ t₃.fst).ncard : ℝ) := by
      exact_mod_cast hcov
    linarith
  have hsum : (∑ x : X, Z.indicator (fun x ↦ ((leftNeighbors G x).ncard : ℝ) / 2) x) ≤
      ∑ x : X, (fiberOrder (leftNeighbors G x) t₁ + fiberOrder (leftNeighbors G x) t₂ +
        fiberOrder (leftNeighbors G x) t₃) := by
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hx : x ∈ Z
    · rw [Set.indicator_of_mem hx]; exact hZ x hx
    · rw [Set.indicator_of_notMem hx]
      have h1 := fiberOrder_nonneg (Set.toFinite (leftNeighbors G x)) t₁
      have h2 := fiberOrder_nonneg (Set.toFinite (leftNeighbors G x)) t₂
      have h3 := fiberOrder_nonneg (Set.toFinite (leftNeighbors G x)) t₃
      linarith
  have hsplit : (∑ x : X, (fiberOrder (leftNeighbors G x) t₁ + fiberOrder (leftNeighbors G x) t₂ +
      fiberOrder (leftNeighbors G x) t₃)) =
      rightOrder G t₁ + rightOrder G t₂ + rightOrder G t₃ := by
    simp only [Finset.sum_add_distrib, rightOrder_def, incidenceOrder_def]
  exact hsum.trans_eq hsplit

private theorem mem_tangle_univ_right_of_sublevel {S τ : Set (SetSeparation X)}
    (hτ : IsSetTangle S τ) {Z : Set X} (hsub : ⟨Z, Set.univ, Set.union_univ Z⟩ ∈ S) :
    ⟨Z, Set.univ, Set.union_univ Z⟩ ∈ τ := by
  rcases hτ.1.mem_or_rev_mem hsub with h | hrev
  · exact h
  · exfalso
    have huniv : (SeparationOrder.rev (⟨Z, Set.univ, Set.union_univ Z⟩ : SetSeparation X)).fst ∪
        (SeparationOrder.rev (⟨Z, Set.univ, Set.union_univ Z⟩ : SetSeparation X)).fst ∪
        (SeparationOrder.rev (⟨Z, Set.univ, Set.union_univ Z⟩ : SetSeparation X)).fst =
        Set.univ := by
      ext x; simp
    exact hτ.2 hrev hrev hrev huniv

/-- `thm:shifttangle_set` (rightward pullback): if `τ` is a tangle of `S_{4k}(X)`, then
`▷τ ∩ S_k(Y)` is a tangle of `S_k(Y)`. -/
theorem isSetTangle_pullbackRight [Fintype X] [Fintype Y] {k : ℝ}
    {τ : Set (SetSeparation X)}
    (hτ : IsSetTangle (sublevel Set.univ (leftOrder G) (4 * k)) τ) :
    IsSetTangle (sublevel Set.univ (rightOrder G) k)
      (pullbackRight G τ ∩ sublevel Set.univ (rightOrder G) k) := by
  refine ⟨⟨Set.inter_subset_right, fun t ht ↦ ?_⟩, ?_⟩
  · have hlt : leftOrder G (shiftLeft G t) < 4 * k := by
      have h1 : leftOrder G (shiftLeft G t) ≤ rightOrder G t := leftOrder_shiftLeft_le G t
      have h2 : 0 ≤ rightOrder G t := rightOrder_nonneg G t
      linarith [ht.2]
    have hsub : shiftLeft G t ∈ sublevel Set.univ (leftOrder G) (4 * k) := ⟨trivial, hlt⟩
    rcases hτ.1.mem_or_rev_mem hsub with hmem | hrev
    · refine ⟨Or.inl ⟨hmem, ht⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
      have h2' : SeparationOrder.rev (shiftLeft G t) ∈ τ := by
        simpa only [mem_pullbackRight_iff, shiftLeft_rev] using h2.1
      exact hτ.1.toIsPartialOrientation h1.1 h2'
    · have ht_rev : SeparationOrder.rev t ∈ sublevel Set.univ (rightOrder G) k :=
        ⟨trivial, by simpa only [rightOrder_rev] using ht.2⟩
      refine ⟨Or.inr ⟨by simpa only [mem_pullbackRight_iff, shiftLeft_rev] using hrev, ht_rev⟩,
        fun ⟨h1, _⟩ ↦ ?_⟩
      exact hτ.1.toIsPartialOrientation h1.1 hrev
  · intro t₁ t₂ t₃ h₁ h₂ h₃ huniv
    let s₁ := shiftLeft G t₁
    let s₂ := shiftLeft G t₂
    let s₃ := shiftLeft G t₃
    have hs₁ : s₁ ∈ τ := h₁.1
    have hs₂ : s₂ ∈ τ := h₂.1
    have hs₃ : s₃ ∈ τ := h₃.1
    let Z : Set X := (s₁.fst ∪ s₂.fst ∪ s₃.fst)ᶜ
    let sZ : SetSeparation X := ⟨Z, Set.univ, Set.union_univ Z⟩
    have h1_nonneg : 0 ≤ rightOrder G t₁ := rightOrder_nonneg G t₁
    have h2_nonneg : 0 ≤ rightOrder G t₂ := rightOrder_nonneg G t₂
    have h3_nonneg : 0 ≤ rightOrder G t₃ := rightOrder_nonneg G t₃
    have h1_lt : rightOrder G t₁ < k := h₁.2.2
    have h2_lt : rightOrder G t₂ < k := h₂.2.2
    have h3_lt : rightOrder G t₃ < k := h₃.2.2
    have hZ_le : leftOrder G sZ ≤ rightOrder G t₁ + rightOrder G t₂ + rightOrder G t₃ :=
      leftOrder_sdiff_union_le G huniv
    have hZ_lt : leftOrder G sZ < 4 * k := by linarith
    have hsZ : sZ ∈ τ := mem_tangle_univ_right_of_sublevel hτ ⟨trivial, hZ_lt⟩
    have hs₃_lt : leftOrder G s₃ < k := by
      calc leftOrder G s₃ ≤ rightOrder G t₃ := leftOrder_shiftLeft_le G t₃
      _ < k := h3_lt
    have hsup_lt : leftOrder G (s₃ ⊔ sZ) < 4 * k := by
      have hsubm := (leftOrder_isSubmodular G).apply s₃ sZ
      have hinf_nonneg : 0 ≤ leftOrder G (s₃ ⊓ sZ) := leftOrder_nonneg G (s₃ ⊓ sZ)
      linarith
    have hsup_mem : s₃ ⊔ sZ ∈ τ := by
      rcases hτ.1.mem_or_rev_mem ⟨trivial, hsup_lt⟩ with hm | hrev
      · exact hm
      · exfalso
        have hcov : s₃.fst ∪ sZ.fst ∪ (SeparationOrder.rev (s₃ ⊔ sZ)).fst = Set.univ := by
          ext x
          have hx3 := s₃.mem_fst_or_snd x
          simp only [SetSeparation.rev_fst, SetSeparation.sup_snd, Set.mem_union,
            Set.mem_inter_iff, Set.mem_univ, iff_true]
          rcases hx3 with h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr ⟨h, trivial⟩
        exact hτ.2 hs₃ hsZ hrev hcov
    have hcov3 : s₁.fst ∪ s₂.fst ∪ (s₃ ⊔ sZ).fst = Set.univ := by
      ext x
      simp only [SetSeparation.sup_fst, Set.mem_union, Set.mem_univ, iff_true]
      by_cases hx : x ∈ s₁.fst ∪ s₂.fst ∪ s₃.fst
      · rcases hx with (h | h) | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr hx)
    exact hτ.2 hs₁ hs₂ hsup_mem hcov3

/-- `thm:shifttangle_set` (symmetry counterpart): if `τ` is a tangle of `S_{4k}(Y)`, then
`◁τ ∩ S_k(X)` is a tangle of `S_k(X)`. -/
theorem isSetTangle_pullbackLeft [Fintype X] [Fintype Y] {k : ℝ}
    {τ : Set (SetSeparation Y)}
    (hτ : IsSetTangle (sublevel Set.univ (rightOrder G) (4 * k)) τ) :
    IsSetTangle (sublevel Set.univ (leftOrder G) k)
      (pullbackLeft G τ ∩ sublevel Set.univ (leftOrder G) k) := by
  let G' := G.comap (Equiv.sumComm Y X)
  have heq_sub : sublevel Set.univ (rightOrder G) (4 * k) =
      sublevel Set.univ (leftOrder G') (4 * k) := by
    ext t; simp [rightOrder_eq_leftOrder_swap, G']
  have hτ' : IsSetTangle (sublevel Set.univ (leftOrder G') (4 * k)) τ := heq_sub ▸ hτ
  have hres := isSetTangle_pullbackRight G' hτ'
  have heq_subL : sublevel Set.univ (rightOrder G') k = sublevel Set.univ (leftOrder G) k := by
    ext s
    have hr : rightOrder G' s = leftOrder G s := by
      rw [rightOrder_eq_leftOrder_swap]
      simp only [leftOrder_def, incidenceOrder_def]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hn : rightNeighbors (G'.comap (Equiv.sumComm X Y)) y = rightNeighbors G y := by
        ext x
        change ((G.comap (Equiv.sumComm Y X)).comap (Equiv.sumComm X Y)).Adj (.inl x) (.inr y) ↔
          G.Adj (.inl x) (.inr y)
        rw [SimpleGraph.comap_adj, SimpleGraph.comap_adj]
        simp
      rw [hn]
    simp [hr]
  have heq_pb : pullbackRight G' τ ∩ sublevel Set.univ (leftOrder G) k =
      pullbackLeft G τ ∩ sublevel Set.univ (leftOrder G) k := by
    ext s
    have hsl : shiftLeft G' s = shiftRight G s := by
      rw [shiftLeft_eq_shiftRight_swap]
      ext y <;> simp [G', rightNeighbors_eq_leftNeighbors_swap]
    simp [hsl]
  rw [heq_subL] at hres
  rwa [heq_pb] at hres

/-- Covering inequality on the common second side `B₁ ∩ B₂ ∩ B₃` of three shifts
`(Aᵢ, Bᵢ) = shiftLeft G tᵢ` when `t₁.fst ∪ t₂.fst ∪ t₃.fst = Set.univ`:
`|(B₁ ∩ B₂ ∩ B₃, X)|_X ≤ |t₁|_Y + |t₂|_Y + |t₃|_Y`. -/
theorem leftOrder_triple_snd_le [Fintype X] [Fintype Y]
    {t₁ t₂ t₃ : SetSeparation Y} (huniv : t₁.fst ∪ t₂.fst ∪ t₃.fst = Set.univ) :
    let Z : Set X := (shiftLeft G t₁).snd ∩ (shiftLeft G t₂).snd ∩ (shiftLeft G t₃).snd
    leftOrder G ⟨Z, Set.univ, Set.union_univ Z⟩ ≤
      rightOrder G t₁ + rightOrder G t₂ + rightOrder G t₃ := by
  intro Z
  rw [leftOrder_univ_right]
  have hZ : ∀ z ∈ Z, ((leftNeighbors G z).ncard : ℝ) / 2 ≤
      fiberOrder (leftNeighbors G z) t₁ + fiberOrder (leftNeighbors G z) t₂ +
      fiberOrder (leftNeighbors G z) t₃ := by
    intro z hz
    have hle1 : (leftNeighbors G z ∩ t₁.fst).ncard ≤ (leftNeighbors G z ∩ t₁.snd).ncard :=
      (mem_shiftLeft_snd G t₁ z).mp hz.1.1
    have hle2 : (leftNeighbors G z ∩ t₂.fst).ncard ≤ (leftNeighbors G z ∩ t₂.snd).ncard :=
      (mem_shiftLeft_snd G t₂ z).mp hz.1.2
    have hle3 : (leftNeighbors G z ∩ t₃.fst).ncard ≤ (leftNeighbors G z ∩ t₃.snd).ncard :=
      (mem_shiftLeft_snd G t₃ z).mp hz.2
    have hhalf1 := half_ncard_le_fiberOrder_of_le G hle1
    have hhalf2 := half_ncard_le_fiberOrder_of_le G hle2
    have hhalf3 := half_ncard_le_fiberOrder_of_le G hle3
    have hu : leftNeighbors G z = (leftNeighbors G z ∩ t₁.fst) ∪
        (leftNeighbors G z ∩ t₂.fst) ∪ (leftNeighbors G z ∩ t₃.fst) := by
      ext y
      have hy : y ∈ t₁.fst ∪ t₂.fst ∪ t₃.fst := huniv.symm ▸ Set.mem_univ y
      simp only [Set.mem_union, Set.mem_inter_iff] at hy ⊢
      tauto
    have h12 := Set.ncard_union_le (leftNeighbors G z ∩ t₁.fst) (leftNeighbors G z ∩ t₂.fst)
    have h123 := Set.ncard_union_le
      ((leftNeighbors G z ∩ t₁.fst) ∪ (leftNeighbors G z ∩ t₂.fst)) (leftNeighbors G z ∩ t₃.fst)
    rw [← hu] at h123
    have hcov : (leftNeighbors G z).ncard ≤ (leftNeighbors G z ∩ t₁.fst).ncard +
        (leftNeighbors G z ∩ t₂.fst).ncard + (leftNeighbors G z ∩ t₃.fst).ncard := by omega
    have hcovR : ((leftNeighbors G z).ncard : ℝ) ≤
        ((leftNeighbors G z ∩ t₁.fst).ncard : ℝ) +
        ((leftNeighbors G z ∩ t₂.fst).ncard : ℝ) +
        ((leftNeighbors G z ∩ t₃.fst).ncard : ℝ) := by
      exact_mod_cast hcov
    linarith
  have hsum : (∑ x : X, Z.indicator (fun x ↦ ((leftNeighbors G x).ncard : ℝ) / 2) x) ≤
      ∑ x : X, (fiberOrder (leftNeighbors G x) t₁ + fiberOrder (leftNeighbors G x) t₂ +
        fiberOrder (leftNeighbors G x) t₃) := by
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hx : x ∈ Z
    · rw [Set.indicator_of_mem hx]; exact hZ x hx
    · rw [Set.indicator_of_notMem hx]
      have h1 := fiberOrder_nonneg (Set.toFinite (leftNeighbors G x)) t₁
      have h2 := fiberOrder_nonneg (Set.toFinite (leftNeighbors G x)) t₂
      have h3 := fiberOrder_nonneg (Set.toFinite (leftNeighbors G x)) t₃
      linarith
  have hsplit : (∑ x : X, (fiberOrder (leftNeighbors G x) t₁ + fiberOrder (leftNeighbors G x) t₂ +
      fiberOrder (leftNeighbors G x) t₃)) =
      rightOrder G t₁ + rightOrder G t₂ + rightOrder G t₃ := by
    simp only [Finset.sum_add_distrib, rightOrder_def, incidenceOrder_def]
  exact hsum.trans_eq hsplit

/-- Direct helper for `thm:double_shift_set`: for `s = (A, B)` and `s' = (A', B') = ((s▷)◁)`,
`Z = X \ (B ∪ A')` satisfies `|Z, X|_X ≤ |A, B|_X`. -/
theorem leftOrder_doubleShift_gap_le [Finite X] [Fintype Y] (s : SetSeparation X) :
    let t := shiftRight G s
    let s' := shiftLeft G t
    let Z : Set X := (s.snd ∪ s'.fst)ᶜ
    leftOrder G ⟨Z, Set.univ, Set.union_univ Z⟩ ≤ leftOrder G s := by
  let _ : Fintype X := Fintype.ofFinite X
  intro t s' Z
  have hZ_sub_fst : Z ⊆ s.fst := fun x hx ↦ s.compl_snd_subset_fst fun h ↦ hx (Or.inl h)
  have hZ_disj_snd : Disjoint Z s.snd := Set.disjoint_left.mpr fun _ hx hsnd ↦ hx (Or.inl hsnd)
  have hcut_le : (∑ x : X, Z.indicator (fun x ↦ ((leftNeighbors G x ∩ t.snd).ncard : ℝ)) x) ≤
      leftOrder G s := by
    have hZ_sum_eq :
        (∑ x : X, Z.indicator (fun x ↦ ((leftNeighbors G x ∩ t.snd).ncard : ℝ)) x) =
        ∑ y : Y, t.snd.indicator (fun y ↦ ((rightNeighbors G y ∩ Z).ncard : ℝ)) y := by
      rw [← bipartiteCutCard_sum_split G Z t.snd, bipartiteCutCard_cast_right]
    rw [hZ_sum_eq, leftOrder_def, incidenceOrder_def]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    rw [fiberOrder_def]
    have hZ_inter_le : (rightNeighbors G y ∩ Z).ncard +
        (rightNeighbors G y ∩ s.fst ∩ s.snd).ncard ≤ (rightNeighbors G y ∩ s.fst).ncard := by
      have hsub : (rightNeighbors G y ∩ Z) ∪ (rightNeighbors G y ∩ s.fst ∩ s.snd) ⊆
          rightNeighbors G y ∩ s.fst := by
        rintro x (hx | hx)
        · exact ⟨hx.1, hZ_sub_fst hx.2⟩
        · exact hx.1
      have hdisj : Disjoint (rightNeighbors G y ∩ Z) (rightNeighbors G y ∩ s.fst ∩ s.snd) :=
        Set.disjoint_of_subset_left Set.inter_subset_right
          (Set.disjoint_of_subset_right (fun _ h ↦ h.2) hZ_disj_snd)
      have hu := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      omega
    by_cases hy : y ∈ t.snd
    · rw [Set.indicator_of_mem hy]
      have hys : (rightNeighbors G y ∩ s.fst).ncard ≤ (rightNeighbors G y ∩ s.snd).ncard := hy
      rw [min_eq_left (Nat.cast_le.mpr hys)]
      have hsub : (rightNeighbors G y ∩ s.fst ∩ s.snd).ncard ≤
          (rightNeighbors G y ∩ s.fst).ncard :=
        Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)
      have h1R : ((rightNeighbors G y ∩ Z).ncard : ℝ) +
          ((rightNeighbors G y ∩ s.fst ∩ s.snd).ncard : ℝ) ≤
          ((rightNeighbors G y ∩ s.fst).ncard : ℝ) := by exact_mod_cast hZ_inter_le
      have h2R : ((rightNeighbors G y ∩ s.fst ∩ s.snd).ncard : ℝ) ≤
          ((rightNeighbors G y ∩ s.fst).ncard : ℝ) := Nat.cast_le.mpr hsub
      linarith
    · rw [Set.indicator_of_notMem hy]
      exact fiberOrder_nonneg (Set.toFinite (rightNeighbors G y)) s
  rw [leftOrder_univ_right]
  have hhalf_le : (∑ x : X, Z.indicator (fun x ↦ ((leftNeighbors G x).ncard : ℝ) / 2) x) ≤
      ∑ x : X, Z.indicator (fun x ↦ ((leftNeighbors G x ∩ t.snd).ncard : ℝ)) x := by
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hx : x ∈ Z
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      have hnot : x ∉ s'.fst := fun h ↦ hx (Or.inr h)
      have hsnd : x ∈ s'.snd := (s'.mem_fst_or_snd x).resolve_left hnot
      have hle : (leftNeighbors G x ∩ t.fst).ncard ≤ (leftNeighbors G x ∩ t.snd).ncard :=
        (mem_shiftLeft_snd G t x).mp hsnd
      have hu : (leftNeighbors G x ∩ t.fst) ∪ (leftNeighbors G x ∩ t.snd) =
          leftNeighbors G x := by
        ext y; simp only [Set.mem_union, Set.mem_inter_iff]
        refine ⟨fun h ↦ h.elim And.left And.left, fun hy ↦ ?_⟩
        rcases t.mem_fst_or_snd y with hf | hs
        · exact Or.inl ⟨hy, hf⟩
        · exact Or.inr ⟨hy, hs⟩
      have hcov := Set.ncard_union_le (leftNeighbors G x ∩ t.fst) (leftNeighbors G x ∩ t.snd)
      rw [hu] at hcov
      have hle2 : (leftNeighbors G x).ncard ≤ 2 * (leftNeighbors G x ∩ t.snd).ncard := by omega
      have hle2R : ((leftNeighbors G x).ncard : ℝ) ≤
          2 * ((leftNeighbors G x ∩ t.snd).ncard : ℝ) := by exact_mod_cast hle2
      linarith
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
  exact hhalf_le.trans hcut_le

/-- `thm:double_shift_set`: if `τ` is a tangle of `S_{16k}(X)`, `τ' = ▷τ ∩ S_{4k}(Y)`, and
`τ'' = ◁τ' ∩ S_k(X)`, then `τ'' ⊆ τ`. -/
theorem double_shift_subset_set [Fintype X] [Fintype Y] {k : ℝ}
    {τ : Set (SetSeparation X)}
    (hτ : IsSetTangle (sublevel Set.univ (leftOrder G) (16 * k)) τ) :
    let τ' := pullbackRight G τ ∩ sublevel Set.univ (rightOrder G) (4 * k)
    let τ'' := pullbackLeft G τ' ∩ sublevel Set.univ (leftOrder G) k
    τ'' ⊆ τ := by
  intro τ' τ'' s hs''
  have hs_sub_16k : s ∈ sublevel Set.univ (leftOrder G) (16 * k) := by
    have hnonneg : 0 ≤ leftOrder G s := leftOrder_nonneg G s
    have hlt : leftOrder G s < k := hs''.2.2
    exact ⟨trivial, by linarith⟩
  by_contra hnot_mem
  have hrev_in_τ : SeparationOrder.rev s ∈ τ := (hτ.1.rev_mem_iff hs_sub_16k).mpr hnot_mem
  let t : SetSeparation Y := shiftRight G s
  let s' : SetSeparation X := shiftLeft G t
  have ht_in_τ' : t ∈ τ' := hs''.1
  have hs'_in_τ : s' ∈ τ := ht_in_τ'.1
  let Z : Set X := (s.snd ∪ s'.fst)ᶜ
  let sZ : SetSeparation X := ⟨Z, Set.univ, Set.union_univ Z⟩
  have hs_nonneg : 0 ≤ leftOrder G s := leftOrder_nonneg G s
  have hs_lt_k : leftOrder G s < k := hs''.2.2
  have hsZ_lt : leftOrder G sZ < 16 * k := by
    have hgap := leftOrder_doubleShift_gap_le G s
    linarith
  have hsZ_in_τ : sZ ∈ τ := mem_tangle_univ_right_of_sublevel hτ ⟨trivial, hsZ_lt⟩
  let u : SetSeparation X := SeparationOrder.rev s ⊔ sZ
  have hu_lt : leftOrder G u < 16 * k := by
    have hsubm := (leftOrder_isSubmodular G).apply (SeparationOrder.rev s) sZ
    have hinf_nonneg : 0 ≤ leftOrder G (SeparationOrder.rev s ⊓ sZ) :=
      leftOrder_nonneg G (SeparationOrder.rev s ⊓ sZ)
    have hrev_lt : leftOrder G (SeparationOrder.rev s) < k := by
      simpa only [leftOrder_rev] using hs_lt_k
    have hgap := leftOrder_doubleShift_gap_le G s
    linarith
  have hu_in_τ : u ∈ τ := by
    rcases hτ.1.mem_or_rev_mem ⟨trivial, hu_lt⟩ with hm | hrev
    · exact hm
    · exfalso
      have hcov : (SeparationOrder.rev s).fst ∪ sZ.fst ∪ (SeparationOrder.rev u).fst =
          Set.univ := by
        ext x
        have hxs := (SeparationOrder.rev s).mem_fst_or_snd x
        simp only [u, SetSeparation.rev_fst, SetSeparation.sup_snd, Set.mem_union,
          Set.mem_inter_iff, Set.mem_univ, iff_true]
        rcases hxs with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr ⟨h, trivial⟩
      exact hτ.2 hrev_in_τ hsZ_in_τ hrev hcov
  have hcov_final : s'.fst ∪ s'.fst ∪ u.fst = Set.univ := by
    ext x
    simp only [u, SetSeparation.sup_fst, SetSeparation.rev_fst, Set.mem_union, Set.mem_univ,
      iff_true]
    by_cases hx : x ∈ s.snd ∪ s'.fst
    · rcases hx with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inr hx)
  exact hτ.2 hs'_in_τ hs'_in_τ hu_in_τ hcov_final

/-! ### 5. Concrete Intended-Domain Tangle Witness on `K_{4,4}` -/

/-- Non-degenerate set-separation tangle on the left class `Fin 4` of `K_{4,4}` at threshold `3`:
every separation `(A, B)` of `Fin 4` of `leftOrder k44Graph` strictly below `3` oriented
towards the strictly larger side (`|A| < |B|`). -/
def k44OrderLtThreeTangle : Set (SetSeparation (Fin 4)) :=
  {s ∈ sublevel Set.univ (leftOrder k44Graph) 3 | s.fst.ncard < s.snd.ncard}

private theorem k44_leftOrder_eq_four_mul_fiberOrder (s : SetSeparation (Fin 4)) :
    leftOrder k44Graph s = 4 * fiberOrder (Set.univ : Set (Fin 4)) s := by
  have hfiber : ∀ y : Fin 4, rightNeighbors k44Graph y = Set.univ := by
    intro y
    ext x
    simp [mem_rightNeighbors_iff]
  simp only [leftOrder_def, incidenceOrder_def, hfiber, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

/-- `k44OrderLtThreeTangle` is a genuine set-separation tangle on
`sublevel univ (leftOrder k44Graph) 3`, inhabiting the hypotheses of `isSetTangle_pullbackRight`
on `K_{4,4}` at `k = 3 / 4`. -/
theorem isSetTangle_k44OrderLtThreeTangle :
    IsSetTangle (sublevel Set.univ (leftOrder k44Graph) 3) k44OrderLtThreeTangle := by
  have hsub : sublevel Set.univ (leftOrder k44Graph) 3 =
      sublevel Set.univ (fiberOrder (Set.univ : Set (Fin 4))) (1 : ℝ) := by
    ext s
    rw [mem_sublevel_iff, mem_sublevel_iff, k44_leftOrder_eq_four_mul_fiberOrder]
    have h2 := two_mul_fiberOrder_eq Set.finite_univ s
    have hcard : (Set.univ : Set (Fin 4)).ncard = 4 := by simp
    rw [hcard, Set.univ_inter, Set.univ_inter] at h2
    have hZ : ∃ m : ℤ, 2 * fiberOrder (Set.univ : Set (Fin 4)) s = (m : ℝ) := by
      refine ⟨(4 : ℤ) - |((s.fst.ncard : ℤ)) - ((s.snd.ncard : ℤ))|, ?_⟩
      rw [h2]
      push_cast
      ring
    rcases hZ with ⟨m, hm⟩
    constructor <;> rintro ⟨_, hlt⟩
    · refine ⟨trivial, ?_⟩
      have h4 : (2 * m : ℝ) < 3 := by linarith
      have h4Z : 2 * m < 3 := by exact_mod_cast h4
      have hm_le : m ≤ 1 := by omega
      have h2lt : 2 * fiberOrder (Set.univ : Set (Fin 4)) s < 2 := by
        rw [hm]
        exact_mod_cast (by omega : m < 2)
      linarith
    · refine ⟨trivial, ?_⟩
      have h2m : (m : ℝ) < 2 := by linarith
      have hm_lt2 : m < 2 := by exact_mod_cast h2m
      have h4Z : 2 * m < 3 := by omega
      have h4 : (2 * m : ℝ) < 3 := by exact_mod_cast h4Z
      linarith
  have heq : k44OrderLtThreeTangle = fin4SmallSepOrientation := by
    ext s
    rw [Set.mem_ofPred_eq, mem_fin4SmallSepOrientation_iff, ← hsub]
    rfl
  rw [hsub, heq]
  exact isSetTangle_fin4SmallSep

/-- Concrete pullback tangle on the right class of `K_{4,4}` obtained by applying
`thm:shifttangle_set` (`isSetTangle_pullbackRight`) to `k44OrderLtThreeTangle` at `k = 3 / 4`. -/
theorem isSetTangle_k44_shifted :
    IsSetTangle (sublevel Set.univ (rightOrder k44Graph) (3 / 4 : ℝ))
      (pullbackRight k44Graph k44OrderLtThreeTangle ∩
        sublevel Set.univ (rightOrder k44Graph) (3 / 4 : ℝ)) := by
  have h4k : (4 * (3 / 4 : ℝ)) = 3 := by norm_num
  have hτ : IsSetTangle (sublevel Set.univ (leftOrder k44Graph) (4 * (3 / 4 : ℝ)))
      k44OrderLtThreeTangle := by
    simpa only [h4k] using isSetTangle_k44OrderLtThreeTangle
  exact isSetTangle_pullbackRight k44Graph hτ

/-- Forward shift `shiftRight G` is monotone with respect to the separation order when `X` is
finite. -/
theorem shiftRight_mono {X Y : Type*} [Finite X] (G : SimpleGraph (X ⊕ Y))
    {s₁ s₂ : SetSeparation X} (hle : s₁ ≤ s₂) : shiftRight G s₁ ≤ shiftRight G s₂ := by
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [mem_shiftRight_fst] at hy ⊢
    have hf : (rightNeighbors G y ∩ s₁.fst).ncard ≤ (rightNeighbors G y ∩ s₂.fst).ncard :=
      Set.ncard_le_ncard (fun x hx ↦ ⟨hx.1, hle.1 hx.2⟩) (Set.toFinite _)
    have hs : (rightNeighbors G y ∩ s₂.snd).ncard ≤ (rightNeighbors G y ∩ s₁.snd).ncard :=
      Set.ncard_le_ncard (fun x hx ↦ ⟨hx.1, hle.2 hx.2⟩) (Set.toFinite _)
    omega
  · rw [mem_shiftRight_snd] at hy ⊢
    have hf : (rightNeighbors G y ∩ s₁.fst).ncard ≤ (rightNeighbors G y ∩ s₂.fst).ncard :=
      Set.ncard_le_ncard (fun x hx ↦ ⟨hx.1, hle.1 hx.2⟩) (Set.toFinite _)
    have hs : (rightNeighbors G y ∩ s₂.snd).ncard ≤ (rightNeighbors G y ∩ s₁.snd).ncard :=
      Set.ncard_le_ncard (fun x hx ↦ ⟨hx.1, hle.2 hx.2⟩) (Set.toFinite _)
    omega

/-- Backward shift `shiftLeft G` is monotone with respect to the separation order when `Y` is
finite. -/
theorem shiftLeft_mono {X Y : Type*} [Finite Y] (G : SimpleGraph (X ⊕ Y))
    {t₁ t₂ : SetSeparation Y} (hle : t₁ ≤ t₂) : shiftLeft G t₁ ≤ shiftLeft G t₂ := by
  rw [shiftLeft_eq_shiftRight_swap, shiftLeft_eq_shiftRight_swap]
  exact shiftRight_mono (G.comap (Equiv.sumComm Y X)) hle

end TangleShiftTheorems

/-! ### 6. Erratum Counterexample for `lem:set_shift_order_fn` on `K_{4,4}` -/

section OverlapErratum

/-- Literal right-hand side of `lem:set_shift_order_fn` written in `DualityASS.tex`
(`arXiv:2109.08398v2`, lines 403–405), omitting the overlap correction
`- |E(A ∩ B, A_B^▷ ∩ B_A^▷)| / 2`. -/
noncomputable def literalSetShiftOrderRHS {X Y : Type*} [Fintype X]
    (G : SimpleGraph (X ⊕ Y)) (s : SetSeparation X) : ℝ :=
  (bipartiteCutCard G s.snd (shiftRight G s).fst : ℝ) +
  (bipartiteCutCard G s.fst (shiftRight G s).snd : ℝ) -
  (bipartiteCutCard G Set.univ ((shiftRight G s).fst ∩ (shiftRight G s).snd) : ℝ) / 2 -
  (bipartiteCutCard G (s.fst ∩ s.snd) Set.univ : ℝ) / 2

/-- Overlapping separation `({0, 1, 2}, {1, 2, 3})` of `Fin 4` refuting the literal formula in
`lem:set_shift_order_fn`. -/
def k44OverlapWitnessSep : SetSeparation (Fin 4) where
  fst := {(0 : Fin 4), 1, 2}
  snd := {(1 : Fin 4), 2, 3}
  union_eq := by
    ext x
    fin_cases x <;> simp

private theorem k44OverlapWitnessSep_ncards :
    k44OverlapWitnessSep.fst.ncard = 3 ∧
    k44OverlapWitnessSep.snd.ncard = 3 ∧
    (k44OverlapWitnessSep.fst ∩ k44OverlapWitnessSep.snd).ncard = 2 := by
  have h1 : k44OverlapWitnessSep.fst = ↑({0, 1, 2} : Finset (Fin 4)) := by
    ext x; fin_cases x <;> simp [k44OverlapWitnessSep]
  have h2 : k44OverlapWitnessSep.snd = ↑({1, 2, 3} : Finset (Fin 4)) := by
    ext x; fin_cases x <;> simp [k44OverlapWitnessSep]
  have h12 : k44OverlapWitnessSep.fst ∩ k44OverlapWitnessSep.snd =
      ↑({1, 2} : Finset (Fin 4)) := by
    ext x; fin_cases x <;> simp [k44OverlapWitnessSep]
  rw [h12, h1, h2, Set.ncard_coe_finset, Set.ncard_coe_finset, Set.ncard_coe_finset]
  decide

private theorem k44_bipartiteCutCard_univ (U : Set (Fin 4)) :
    bipartiteCutCard k44Graph U Set.univ = 4 * U.ncard := by
  classical
  have hleft : ∀ x : Fin 4, leftNeighbors k44Graph x = Set.univ := fun x ↦ by
    ext y; simp [mem_leftNeighbors_iff]
  rw [bipartiteCutCard_def]
  simp only [hleft, Set.inter_univ, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hsum : (∑ x : Fin 4, U.indicator (fun _ ↦ 4) x) =
      ∑ x : Fin 4, if x ∈ U then 4 else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ U <;> simp [hx]
  rw [hsum, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
    Set.ncard_eq_toFinset_card U (Set.toFinite _), mul_comm]
  congr 1
  refine Finset.card_bij (fun x _ ↦ x) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ h) (fun x hx ↦ ?_)
  · simpa using hx
  · exact ⟨x, by simpa using hx, rfl⟩

/-- **Erratum witness (`lem:set_shift_order_fn`, `DualityASS.tex` lines 403–405)**: on `K_{4,4}`
with `k44OverlapWitnessSep = ({0, 1, 2}, {1, 2, 3})`, `leftOrder k44Graph s = 8` whereas the
literal formula omitting `- |E(A ∩ B, A_B^▷ ∩ B_A^▷)| / 2` evaluates to `12`. -/
theorem erratum_set_shift_order_fn_k44_fails :
    leftOrder k44Graph k44OverlapWitnessSep = 8 ∧
    literalSetShiftOrderRHS k44Graph k44OverlapWitnessSep = 12 ∧
    leftOrder k44Graph k44OverlapWitnessSep ≠
      literalSetShiftOrderRHS k44Graph k44OverlapWitnessSep := by
  have hcards := k44OverlapWitnessSep_ncards
  have hright : ∀ y : Fin 4, rightNeighbors k44Graph y = Set.univ := fun y ↦ by
    ext x; simp [mem_rightNeighbors_iff]
  have hleftOrd : leftOrder k44Graph k44OverlapWitnessSep = 8 := by
    rw [k44_leftOrder_eq_four_mul_fiberOrder]
    simp only [fiberOrder_def, Set.univ_inter, hcards.1, hcards.2.1]
    have hinter : (k44OverlapWitnessSep.fst ∩ k44OverlapWitnessSep.snd).ncard = 2 := hcards.2.2
    rw [hinter]
    norm_num
  have hshift_fst : (shiftRight k44Graph k44OverlapWitnessSep).fst = Set.univ := by
    ext y; simp [mem_shiftRight_fst, hright y, hcards.1, hcards.2.1]
  have hshift_snd : (shiftRight k44Graph k44OverlapWitnessSep).snd = Set.univ := by
    ext y; simp [mem_shiftRight_snd, hright y, hcards.1, hcards.2.1]
  have hlit : literalSetShiftOrderRHS k44Graph k44OverlapWitnessSep = 12 := by
    rw [literalSetShiftOrderRHS, hshift_fst, hshift_snd, Set.inter_univ,
      k44_bipartiteCutCard_univ, k44_bipartiteCutCard_univ,
      k44_bipartiteCutCard_univ, k44_bipartiteCutCard_univ]
    have hcard_univ : (Set.univ : Set (Fin 4)).ncard = 4 := by simp
    rw [hcards.1, hcards.2.1, hcards.2.2, hcard_univ]
    norm_num
  refine ⟨hleftOrd, hlit, ?_⟩
  rw [hleftOrd, hlit]
  norm_num

end OverlapErratum

end Papers.arxiv_2109_08398
