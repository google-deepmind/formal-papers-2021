module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Irving, Amarpreet Rattan,
   "$k$-Factorizations of the full cycle and generalized Mahonian statistics on $k$-forests",
   arXiv:2110.13906 (v2), https://arxiv.org/abs/2110.13906, DOI:
   https://doi.org/10.1016/j.aam.2023.102566. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LabeledTree.ForestHook
public import PaperLib.Combinatorics.LabeledTree.RootedForest
public import PaperLib.Combinatorics.LabeledTree.RootedForestPrufer
public import Mathlib.Order.Lex
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2110_13906.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

/-!
# Block-Lexicographic Join Bijections and Hook-Length Scaling

This module formalizes the block-lexicographic vertex labeling of `Fin (k * n)` by
`Lex (Fin n × Fin k)` and the two join bijections from the lower- and upper-decomposition
subfamilies `RStar k n` and `RHat k n` of `RootedForestN (k * n)` onto `RootedKForest k n`,
together with the hook-length scaling identities (`h(j_top) = k · h(j)`).

All results are proved under standard Lean axioms.

## Main declarations

* `blockVertex`: order isomorphism `Lex (Fin n × Fin k) ≃o Fin (k * n)` sending
  `toLex (j, i)` to `j.1 * k + i.1`, with `blockVertex_*` API lemmas.
* `IsRStar`, `RStar`: lower-block rooted forest subfamily where `(j, i)` is a child of
  `(j, i + 1)` for `i + 1 < k`.
* `joinRStar`, `unjoinRStar`, `joinRStarEquiv`: explicit edge-colored quotient bijection
  `RStar k n ≃ RootedKForest k n` (`1 ≤ k`), with root, child, adjacency, and color API.
* `IsRHat`, `RHat`: upper-block rooted forest subfamily where `(j, i + 1)` is a child of
  `(j, i)` for `i + 1 < k`.
* `joinRHat`, `unjoinRHat`, `joinRHatEquiv`: explicit edge-colored quotient bijection
  `RHat k n ≃ RootedKForest k n` (`1 ≤ k`), with root, child, adjacency, and color API.
* `hook_joinRStar`, `hookLength_joinRStar`, `hook_joinRHat`, `hookLength_joinRHat`:
  hook decomposition and `k`-scaling at block-top vertices.

## Source correspondence

* `kparking.tex` (`arXiv:2110.13906v2`), Section 3.1:
  `\label{eq:labsverts}`,
  Proposition 3.1, and Proposition 3.4.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_13906

/-! ### 1. Block-Lexicographic Vertex Labelling -/

/-- Order isomorphism `Lex (Fin n × Fin k) ≃o Fin (k * n)` ordering vertices block-by-block
(`j₁ < j₂` or `j₁ = j₂ ∧ i₁ < i₂`) via `(j, i) ↦ j * k + i`. -/
def blockVertex (k n : ℕ) : Lex (Fin n × Fin k) ≃o Fin (k * n) where
  toFun x :=
    ⟨(ofLex x).1.1 * k + (ofLex x).2.1, by
      have hj : (ofLex x).1.1 + 1 ≤ n := (ofLex x).1.2
      have hk_mul : ((ofLex x).1.1 + 1) * k ≤ k * n :=
        Nat.mul_comm n k ▸ Nat.mul_le_mul_right k hj
      calc
        (ofLex x).1.1 * k + (ofLex x).2.1
            < (ofLex x).1.1 * k + k := Nat.add_lt_add_left (ofLex x).2.2 _
        _ = ((ofLex x).1.1 + 1) * k := (Nat.add_one_mul _ k).symm
        _ ≤ k * n := hk_mul⟩
  invFun v :=
    have hk : 0 < k := Nat.pos_of_ne_zero fun h ↦ by have := v.2; simp [h] at this
    toLex
      (⟨v.1 / k, (Nat.div_lt_iff_lt_mul hk).mpr (Nat.mul_comm k n ▸ v.2)⟩,
       ⟨v.1 % k, Nat.mod_lt v.1 hk⟩)
  left_inv x := by
    have hk : 0 < k := Nat.pos_of_ne_zero fun h ↦ by have := (ofLex x).2.2; omega
    have hdiv : ((ofLex x).1.1 * k + (ofLex x).2.1) / k = (ofLex x).1.1 := by
      rw [Nat.mul_comm (ofLex x).1.1 k, Nat.mul_add_div hk, Nat.div_eq_of_lt (ofLex x).2.2,
        add_zero]
    have hmod : ((ofLex x).1.1 * k + (ofLex x).2.1) % k = (ofLex x).2.1 := by
      rw [Nat.mul_comm (ofLex x).1.1 k, Nat.mul_add_mod, Nat.mod_eq_of_lt (ofLex x).2.2]
    exact ofLex.injective (Prod.ext (Fin.ext hdiv) (Fin.ext hmod))
  right_inv v := Fin.ext (Nat.div_add_mod' v.1 k)
  map_rel_iff' {x y} := by
    change (ofLex x).1.1 * k + (ofLex x).2.1 ≤ (ofLex y).1.1 * k + (ofLex y).2.1 ↔ x ≤ y
    rw [Prod.Lex.le_iff]
    have hxi : (ofLex x).2.1 < k := (ofLex x).2.2
    have hyi : (ofLex y).2.1 < k := (ofLex y).2.2
    constructor
    · intro hle
      rcases lt_trichotomy (ofLex x).1 (ofLex y).1 with hlt | heq | hgt
      · exact Or.inl hlt
      · refine Or.inr ⟨heq, Fin.le_def.mpr ?_⟩
        rw [heq] at hle
        omega
      · exfalso
        have hsucc : (ofLex y).1.1 + 1 ≤ (ofLex x).1.1 := Fin.lt_def.mp hgt
        have hmul : ((ofLex y).1.1 + 1) * k ≤ (ofLex x).1.1 * k := Nat.mul_le_mul_right k hsucc
        rw [Nat.add_one_mul] at hmul
        omega
    · rintro (hlt | ⟨heq, hle⟩)
      · have hsucc : (ofLex x).1.1 + 1 ≤ (ofLex y).1.1 := Fin.lt_def.mp hlt
        have hmul : ((ofLex x).1.1 + 1) * k ≤ (ofLex y).1.1 * k := Nat.mul_le_mul_right k hsucc
        rw [Nat.add_one_mul] at hmul
        omega
      · rw [heq]
        have hle' : (ofLex x).2.1 ≤ (ofLex y).2.1 := Fin.le_def.mp hle
        omega

/-- Value of `blockVertex k n x` as a natural number. -/
theorem blockVertex_val (k n : ℕ) (x : Lex (Fin n × Fin k)) :
    (blockVertex k n x).1 = (ofLex x).1.1 * k + (ofLex x).2.1 := by rfl

/-- Applying `blockVertex k n` to `toLex (j, i)` produces `j.1 * k + i.1`. -/
@[simp, grind =]
theorem blockVertex_apply (k n : ℕ) (j : Fin n) (i : Fin k) :
    (blockVertex k n (toLex (j, i))).1 = j.1 * k + i.1 := by rfl

/-- First coordinate (block index) of `(blockVertex k n).symm v`. -/
@[simp, grind =]
theorem blockVertex_symm_fst (k n : ℕ) (v : Fin (k * n)) :
    ((ofLex ((blockVertex k n).symm v)).1).1 = v.1 / k := by rfl

/-- Second coordinate (intra-block offset) of `(blockVertex k n).symm v`. -/
@[simp, grind =]
theorem blockVertex_symm_snd (k n : ℕ) (v : Fin (k * n)) :
    ((ofLex ((blockVertex k n).symm v)).2).1 = v.1 % k := by rfl

/-- `blockVertex k n` is strictly monotone. -/
theorem blockVertex_strictMono (k n : ℕ) : StrictMono (blockVertex k n) :=
  (blockVertex k n).strictMono

/-- `blockVertex k n` is injective. -/
theorem blockVertex_injective (k n : ℕ) : Function.Injective (blockVertex k n) :=
  (blockVertex k n).injective

/-- Lexicographic strict-order characterization of `blockVertex k n`. -/
theorem blockVertex_lt_iff (k n : ℕ) (j₁ j₂ : Fin n) (i₁ i₂ : Fin k) :
    blockVertex k n (toLex (j₁, i₁)) < blockVertex k n (toLex (j₂, i₂)) ↔
      j₁ < j₂ ∨ (j₁ = j₂ ∧ i₁ < i₂) := by
  rw [(blockVertex k n).lt_iff_lt, Prod.Lex.toLex_lt_toLex]

/-- Lexicographic order characterization of `blockVertex k n`. -/
theorem blockVertex_le_iff (k n : ℕ) (j₁ j₂ : Fin n) (i₁ i₂ : Fin k) :
    blockVertex k n (toLex (j₁, i₁)) ≤ blockVertex k n (toLex (j₂, i₂)) ↔
      j₁ < j₂ ∨ (j₁ = j₂ ∧ i₁ ≤ i₂) := by
  rw [(blockVertex k n).le_iff_le, Prod.Lex.toLex_le_toLex]

/-- Consecutive intra-block vertices `(j, i)` and `(j, i + 1)` have consecutive `Fin (k * n)`
values. -/
theorem blockVertex_succ_val (k n : ℕ) (j : Fin n) (i : ℕ) (hi : i + 1 < k) :
    (blockVertex k n (toLex (j, ⟨i + 1, hi⟩))).1 =
      (blockVertex k n (toLex (j, ⟨i, Nat.lt_of_succ_lt hi⟩))).1 + 1 := by
  simp only [blockVertex_apply]
  omega

/-- Within block `j`, `(j, i)` is strictly smaller than `(j, i + 1)`. -/
theorem blockVertex_lt_succ (k n : ℕ) (j : Fin n) (i : ℕ) (hi : i + 1 < k) :
    blockVertex k n (toLex (j, ⟨i, Nat.lt_of_succ_lt hi⟩)) <
      blockVertex k n (toLex (j, ⟨i + 1, hi⟩)) :=
  (blockVertex_lt_iff k n j j ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩).mpr
    (Or.inr ⟨rfl, Nat.lt_succ_self i⟩)

private lemma blockVertex_eta (k n : ℕ) (v : Fin (k * n)) :
    blockVertex k n
      (toLex ((ofLex ((blockVertex k n).symm v)).1, (ofLex ((blockVertex k n).symm v)).2)) =
      v := by
  change blockVertex k n (toLex (ofLex ((blockVertex k n).symm v))) = v
  simp

private lemma blockVertex_pair_inj {k n : ℕ} {j₁ j₂ : Fin n} {i₁ i₂ : Fin k}
    (h : blockVertex k n (toLex (j₁, i₁)) = blockVertex k n (toLex (j₂, i₂))) :
    j₁ = j₂ ∧ i₁ = i₂ := by
  have h1 := congrArg ofLex ((blockVertex k n).injective h)
  exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩

/-! ### 2. Extensionality and Shared Block-Quotient Infrastructure -/

private lemma isRootedForest_adj_iff_isChild {V : Type*} {F : SimpleGraph V} {roots : Set V}
    (hF : F.IsRootedForest roots) (u v : V) :
    F.Adj u v ↔ hF.IsChild u v ∨ hF.IsChild v u := by
  constructor
  · intro hadj
    have hstep : F.dist u (hF.rootOf u) = F.dist v (hF.rootOf u) + 1 ∨
        F.dist v (hF.rootOf u) = F.dist u (hF.rootOf u) + 1 := by
      simpa only [SimpleGraph.dist_comm] using
        hF.isAcyclic.dist_eq_dist_add_one_of_adj_of_reachable (hF.rootOf u) hadj
          (hF.reachable_rootOf u).symm
    rcases hstep with hu | hv
    · right
      refine (hF.isChild_iff_adj_and_dist_lt v u).mpr ⟨hadj.symm, ?_⟩
      rw [← hF.rootOf_eq_of_adj hadj]
      omega
    · left
      exact (hF.isChild_iff_adj_and_dist_lt u v).mpr ⟨hadj, by omega⟩
  · rintro (h | h)
    · exact h.adj
    · exact h.adj.symm

private lemma heq_edgeSet_val {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ = G₂)
    {a : G₁.edgeSet} {b : G₂.edgeSet} (hab : HEq a b) : a.1 = b.1 := by
  subst h
  exact congrArg Subtype.val (eq_of_heq hab)

private lemma edgeLabel_of_isChild {k n : ℕ} {D : RootedKForest k n} {u v : Fin n}
    (hc : D.isRootedForest.IsChild u v) :
    D.edgeLabel ⟨s(u, v), D.graph.mem_edgeSet.mpr hc.adj⟩ =
      edgeColor D v hc.notMem_roots := by
  have hsub : D.isRootedForest.edgeEquivNonRoot.symm ⟨v, hc.notMem_roots⟩ =
      ⟨s(u, v), D.graph.mem_edgeSet.mpr hc.adj⟩ := by
    apply Subtype.ext
    rw [D.isRootedForest.edgeEquivNonRoot_symm_apply, hc.forestParent_eq, Sym2.eq_swap]
  rw [edgeColor_def, hsub]

/-- Extensionality for `RootedKForest k n` via roots, directed children, and `edgeColor`. -/
theorem rootedKForest_ext_isChild {k n : ℕ} {D₁ D₂ : RootedKForest k n}
    (hroots : ∀ j : Fin n, j ∈ D₁.roots ↔ j ∈ D₂.roots)
    (hchild : ∀ r j : Fin n,
      D₁.isRootedForest.IsChild r j ↔ D₂.isRootedForest.IsChild r j)
    (hcol : ∀ (j : Fin n) (hj₁ : j ∉ D₁.roots) (hj₂ : j ∉ D₂.roots),
      edgeColor D₁ j hj₁ = edgeColor D₂ j hj₂) : D₁ = D₂ := by
  have hR : D₁.roots = D₂.roots := Set.ext hroots
  have hG : D₁.graph = D₂.graph := by
    ext u v
    rw [isRootedForest_adj_iff_isChild D₁.isRootedForest,
      isRootedForest_adj_iff_isChild D₂.isRootedForest, hchild u v, hchild v u]
  apply SimpleGraph.DecoratedRootedForest.ext hG hR
  · refine Function.hfunext (by rw [hG]) fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hab ↦ ?_
    have he_eq : e₁ = e₂ := heq_edgeSet_val hG hab
    subst he_eq
    refine heq_of_eq ?_
    induction e₁ using Sym2.inductionOn with | _ u v =>
      have hadj₁ : D₁.graph.Adj u v := D₁.graph.mem_edgeSet.mp he₁
      rcases (isRootedForest_adj_iff_isChild D₁.isRootedForest u v).mp hadj₁ with hc₁ | hc₁
      · have hc₂ := (hchild u v).mp hc₁
        calc
          D₁.edgeLabel ⟨s(u, v), he₁⟩
              = edgeColor D₁ v hc₁.notMem_roots := edgeLabel_of_isChild hc₁
          _ = edgeColor D₂ v hc₂.notMem_roots := hcol v _ _
          _ = D₂.edgeLabel ⟨s(u, v), he₂⟩ := (edgeLabel_of_isChild hc₂).symm
      · have hc₂ := (hchild v u).mp hc₁
        have hs₁ : (⟨s(u, v), he₁⟩ : D₁.graph.edgeSet) =
            ⟨s(v, u), D₁.graph.mem_edgeSet.mpr hc₁.adj⟩ := Subtype.ext Sym2.eq_swap
        have hs₂ : (⟨s(u, v), he₂⟩ : D₂.graph.edgeSet) =
            ⟨s(v, u), D₂.graph.mem_edgeSet.mpr hc₂.adj⟩ := Subtype.ext Sym2.eq_swap
        rw [hs₁, hs₂, edgeLabel_of_isChild hc₁, edgeLabel_of_isChild hc₂]
        exact hcol u _ _
  · refine Function.hfunext (by rw [hR]) fun _ _ _ ↦ heq_of_eq (Subsingleton.elim _ _)

private noncomputable def forestOfOptionParent {V : Type*} (pOpt : Option V → Option V)
    (hp0 : pOpt none = none) (hp : ∀ x : Option V, ∃ m, pOpt^[m] x = none) :
    {p : SimpleGraph V × Set V // p.1.IsRootedForest p.2} :=
  SimpleGraph.rootedForestEquivTreeOption.symm
    ⟨SimpleGraph.graphOfParentMap pOpt, SimpleGraph.isTree_graphOfParentMap hp0 hp⟩

private lemma mem_roots_forestOfOptionParent {V : Type*} {pOpt : Option V → Option V}
    {hp0 : pOpt none = none} {hp : ∀ x : Option V, ∃ m, pOpt^[m] x = none} (v : V) :
    v ∈ (forestOfOptionParent pOpt hp0 hp).1.2 ↔ pOpt (some v) = none := by
  dsimp only [forestOfOptionParent]
  rw [SimpleGraph.rootedForestEquivTreeOption_symm_apply_mem_roots,
    SimpleGraph.graphOfParentMap_adj]
  constructor
  · rintro ⟨_, h1 | h2⟩
    · rw [hp0] at h1; cases h1
    · exact h2
  · intro hv
    exact ⟨(Option.some_ne_none v).symm, Or.inr hv⟩

private lemma adj_forestOfOptionParent {V : Type*} {pOpt : Option V → Option V}
    {hp0 : pOpt none = none} {hp : ∀ x : Option V, ∃ m, pOpt^[m] x = none} (u v : V) :
    (forestOfOptionParent pOpt hp0 hp).1.1.Adj u v ↔
      u ≠ v ∧ (pOpt (some u) = some v ∨ pOpt (some v) = some u) := by
  dsimp only [forestOfOptionParent]
  rw [SimpleGraph.rootedForestEquivTreeOption_symm_apply_adj, SimpleGraph.graphOfParentMap_adj]
  simp only [ne_eq, Option.some.injEq]

private lemma forestParent_forestOfOptionParent {V : Type*} {pOpt : Option V → Option V}
    {hp0 : pOpt none = none} {hp : ∀ x : Option V, ∃ m, pOpt^[m] x = none}
    {v w : V} (hv : pOpt (some v) = some w) :
    (forestOfOptionParent pOpt hp0 hp).2.forestParent v = w := by
  let B := forestOfOptionParent pOpt hp0 hp
  let T := SimpleGraph.graphOfParentMap pOpt
  have hT : T.IsTree := SimpleGraph.isTree_graphOfParentMap hp0 hp
  have hT_eq : SimpleGraph.optionTreeOfForest B.1.1 B.1.2 = T :=
    congrArg Subtype.val (SimpleGraph.rootedForestEquivTreeOption.right_inv ⟨T, hT⟩)
  have hrootParent : hT.rootParent none = pOpt := by
    have hsymm : (SimpleGraph.rootedTreeEquivParentMap (none : Option V)).symm ⟨pOpt, hp0, hp⟩ =
        ⟨T, hT⟩ := rfl
    have happ := congrArg (SimpleGraph.rootedTreeEquivParentMap (none : Option V)) hsymm
    rw [Equiv.apply_symm_apply] at happ
    exact (congrArg Subtype.val happ).symm
  have hv_not : v ∉ B.1.2 := fun h ↦ by
    rw [mem_roots_forestOfOptionParent, hv] at h
    exact Option.some_ne_none w h
  have hv_ne : v ≠ B.2.rootOf v := fun h ↦ hv_not (h ▸ B.2.rootOf_mem_roots v)
  let q := (B.2.reachable_rootOf v).exists_path_of_dist.choose
  have hq_path : q.IsPath := (B.2.reachable_rootOf v).exists_path_of_dist.choose_spec.1
  have hq_nil : ¬ q.Nil := SimpleGraph.Walk.not_nil_of_ne hv_ne
  let f : B.1.1 →g T :=
    ⟨Option.some, fun hadj ↦ (SimpleGraph.rootedForestEquivTreeOption_symm_apply_adj _ _ _).mp hadj⟩
  let qOpt : T.Walk (some v) (some (B.2.rootOf v)) := q.map f
  have hqOpt_path : qOpt.IsPath := hq_path.map (Option.some_injective V)
  have hnone_not : none ∉ qOpt.support := by
    rw [SimpleGraph.Walk.support_map, List.mem_map]
    rintro ⟨x, _, hx⟩
    exact Option.some_ne_none x hx
  have hadj_end : T.Adj (some (B.2.rootOf v)) none := by
    rw [← hT_eq, SimpleGraph.optionTreeOfForest_adj_some_none]
    exact B.2.rootOf_mem_roots v
  let qFull : T.Walk (some v) none := qOpt.concat hadj_end
  have hqFull_path : qFull.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_concat, List.nodup_append]
    refine ⟨hqOpt_path.support_nodup, List.nodup_singleton none, ?_⟩
    intro a ha b hb hab
    rw [List.mem_singleton] at hb
    subst hab hb
    exact hnone_not ha
  have hwalk_eq : qFull = (hT.connected (some v) none).exists_path_of_dist.choose :=
    Subtype.ext_iff.mp ((hT.isAcyclic.subsingleton_path (some v) none).elim
      ⟨qFull, hqFull_path⟩
      ⟨_, (hT.connected (some v) none).exists_path_of_dist.choose_spec.1⟩)
  have hsnd_full : qFull.snd = some (B.2.forestParent v) := by
    have haux : ∀ {a b : V} (p : B.1.1.Walk a b), ¬ p.Nil →
        ∀ (hb : T.Adj (some b) none), ((p.map f).concat hb).snd = some p.snd := by
      intro a b p hp hb
      cases p with
      | nil => simp at hp
      | cons _ _ =>
        rw [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.concat_cons,
          SimpleGraph.Walk.snd_cons, SimpleGraph.Walk.snd_cons]
        rfl
    exact haux q hq_nil hadj_end
  have hsnd_root : (hT.connected (some v) none).exists_path_of_dist.choose.snd = some w := by
    change hT.rootParent none (some v) = some w
    rw [hrootParent, hv]
  exact Option.some.inj (hsnd_full.symm.trans ((congrArg SimpleGraph.Walk.snd hwalk_eq).trans
    hsnd_root))

private lemma isChild_forestOfOptionParent {V : Type*} {pOpt : Option V → Option V}
    {hp0 : pOpt none = none} {hp : ∀ x : Option V, ∃ m, pOpt^[m] x = none} (u v : V) :
    (forestOfOptionParent pOpt hp0 hp).2.IsChild u v ↔ pOpt (some v) = some u := by
  rw [SimpleGraph.IsRootedForest.isChild_iff]
  constructor
  · rintro ⟨hv_not, hpar⟩
    cases hpv : pOpt (some v) with
    | none => exact absurd ((mem_roots_forestOfOptionParent v).mpr hpv) hv_not
    | some w =>
      have hw := forestParent_forestOfOptionParent (hp0 := hp0) (hp := hp) hpv
      rw [← hpar, hw]
  · intro hv
    refine ⟨fun hmem ↦ ?_, forestParent_forestOfOptionParent (hp0 := hp0) (hp := hp) hv⟩
    rw [mem_roots_forestOfOptionParent, hv] at hmem
    exact Option.some_ne_none u hmem

private structure BlockScheme (k : ℕ) where
  top : Fin k
  par : Fin k → Option (Fin k)
  par_eq_none_iff : ∀ i : Fin k, par i = none ↔ i = top
  reach : Fin k → ℕ
  reach_zero : ∀ i : Fin k, reach i = 0 ↔ i = top
  reach_step : ∀ i p : Fin k, par i = some p → reach p + 1 = reach i

private def IsBlockForest {k n : ℕ} (B : BlockScheme k) (F : RootedForestN (k * n)) : Prop :=
  ∀ (j : Fin n) (i p : Fin k), B.par i = some p →
    F.2.IsChild (blockVertex k n (toLex (j, p))) (blockVertex k n (toLex (j, i)))

private lemma block_isChild_of_par {k n : ℕ} {B : BlockScheme k} {F : RootedForestN (k * n)}
    (hF : IsBlockForest B F) (j : Fin n) {i p : Fin k} (hp : B.par i = some p) :
    F.2.IsChild (blockVertex k n (toLex (j, p))) (blockVertex k n (toLex (j, i))) :=
  hF j i p hp

private lemma block_isAncestor_top {k n : ℕ} {B : BlockScheme k} {F : RootedForestN (k * n)}
    (hF : IsBlockForest B F) (j : Fin n) (i : Fin k) :
    F.2.IsAncestor (blockVertex k n (toLex (j, B.top))) (blockVertex k n (toLex (j, i))) := by
  suffices h : ∀ d : ℕ, ∀ i : Fin k, B.reach i = d →
      F.2.IsAncestor (blockVertex k n (toLex (j, B.top))) (blockVertex k n (toLex (j, i))) from
    h (B.reach i) i rfl
  intro d
  induction d with
  | zero =>
    intro i hd
    rw [(B.reach_zero i).mp hd]
    exact F.2.isAncestor_refl _
  | succ d ih =>
    intro i hd
    have hne : i ≠ B.top := fun h ↦ by have := (B.reach_zero i).mpr h; omega
    cases hp : B.par i with
    | none => exact absurd ((B.par_eq_none_iff i).mp hp) hne
    | some p =>
      have hreach_p : B.reach p = d := by have := B.reach_step i p hp; omega
      exact (ih p hreach_p).trans (block_isChild_of_par hF j hp).isAncestor

private lemma block_mem_roots_snd_eq {k n : ℕ} {B : BlockScheme k} {F : RootedForestN (k * n)}
    (hF : IsBlockForest B F) {v : Fin (k * n)} (hv : v ∈ F.1.2) :
    (ofLex ((blockVertex k n).symm v)).2 = B.top := by
  let j := (ofLex ((blockVertex k n).symm v)).1
  let i := (ofLex ((blockVertex k n).symm v)).2
  have hv_eq : blockVertex k n (toLex (j, i)) = v := blockVertex_eta k n v
  by_contra hne
  cases hp : B.par i with
  | none => exact hne ((B.par_eq_none_iff i).mp hp)
  | some p => exact (block_isChild_of_par hF j hp).notMem_roots (hv_eq ▸ hv)

private lemma block_climb_forestParent {k n : ℕ} {B : BlockScheme k} {F : RootedForestN (k * n)}
    (hF : IsBlockForest B F) (d : ℕ) (j : Fin n) (i : Fin k) (hd : B.reach i = d) :
    (F.2.forestParent)^[d] (blockVertex k n (toLex (j, i))) =
      blockVertex k n (toLex (j, B.top)) ∧
      ∀ t ≤ d, ∃ s : Fin k,
        (F.2.forestParent)^[t] (blockVertex k n (toLex (j, i))) =
          blockVertex k n (toLex (j, s)) := by
  induction d generalizing i with
  | zero =>
    rw [(B.reach_zero i).mp hd]
    refine ⟨rfl, fun t ht ↦ ?_⟩
    obtain rfl : t = 0 := Nat.eq_zero_of_le_zero ht
    exact ⟨B.top, rfl⟩
  | succ d ih =>
    have hne : i ≠ B.top := fun h ↦ by have := (B.reach_zero i).mpr h; omega
    cases hp : B.par i with
    | none => exact absurd ((B.par_eq_none_iff i).mp hp) hne
    | some p =>
      have hreach_p : B.reach p = d := by have := B.reach_step i p hp; omega
      have hpar : F.2.forestParent (blockVertex k n (toLex (j, i))) =
          blockVertex k n (toLex (j, p)) := (block_isChild_of_par hF j hp).forestParent_eq
      obtain ⟨ih_top, ih_le⟩ := ih p hreach_p
      refine ⟨by rw [Function.iterate_succ_apply, hpar, ih_top], fun t ht ↦ ?_⟩
      cases t with
      | zero => exact ⟨i, rfl⟩
      | succ t =>
        rw [Function.iterate_succ_apply, hpar]
        exact ih_le t (Nat.le_of_succ_le_succ ht)

private noncomputable def joinBlockOpt {k n : ℕ} (B : BlockScheme k)
    (F : RootedForestN (k * n)) : Option (Fin n) → Option (Fin n)
  | none => none
  | some j => by
    classical
    let topV := blockVertex k n (toLex (j, B.top))
    exact if topV ∈ F.1.2 then none
      else some (ofLex ((blockVertex k n).symm (F.2.forestParent topV))).1

private lemma joinBlockOpt_none {k n : ℕ} (B : BlockScheme k) (F : RootedForestN (k * n)) :
    joinBlockOpt B F none = none := rfl

private lemma joinBlockOpt_iter {k n : ℕ} {B : BlockScheme k} {F : RootedForestN (k * n)}
    (hF : IsBlockForest B F) (x : Option (Fin n)) :
    ∃ m, (joinBlockOpt B F)^[m] x = none := by
  classical
  cases x with
  | none => exact ⟨0, rfl⟩
  | some j =>
    let topV : Fin n → Fin (k * n) := fun r ↦ blockVertex k n (toLex (r, B.top))
    suffices h : ∀ d : ℕ, ∀ j : Fin n,
        F.1.1.dist (topV j) (F.2.rootOf (topV j)) = d →
          ∃ m, (joinBlockOpt B F)^[m] (some j) = none from
      h (F.1.1.dist (topV j) (F.2.rootOf (topV j))) j rfl
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro j hd
      by_cases hj : topV j ∈ F.1.2
      · exact ⟨1, by simp [joinBlockOpt, topV, hj]⟩
      · let p := F.2.forestParent (topV j)
        let r := (ofLex ((blockVertex k n).symm p)).1
        let s := (ofLex ((blockVertex k n).symm p)).2
        have hp_eq : p = blockVertex k n (toLex (r, s)) := (blockVertex_eta k n p).symm
        have hstep : joinBlockOpt B F (some j) = some r := by
          simp [joinBlockOpt, topV, hj, p, r]
        have hadj : F.1.1.Adj (topV j) p := F.2.adj_forestParent_of_notMem_roots hj
        have hroot_p : F.2.rootOf p = F.2.rootOf (topV j) := (F.2.rootOf_eq_of_adj hadj).symm
        have hdist_p : F.1.1.dist p (F.2.rootOf (topV j)) + 1 = d := by
          rw [← hd]
          exact F.2.dist_forestParent_add_one hj
        have hanc : F.2.IsAncestor (topV r) p := by
          rw [hp_eq]
          exact block_isAncestor_top hF r s
        have hroot_r : F.2.rootOf (topV r) = F.2.rootOf p := hanc.rootOf_eq
        have hle_r : F.1.1.dist (topV r) (F.2.rootOf (topV r)) ≤
            F.1.1.dist p (F.2.rootOf p) := hanc.dist_le
        have hlt_r : F.1.1.dist (topV r) (F.2.rootOf (topV r)) < d := by
          rw [hroot_p] at hle_r
          omega
        obtain ⟨m, hm⟩ := ih _ hlt_r r rfl
        exact ⟨m + 1, by rw [Function.iterate_succ_apply, hstep, hm]⟩

private noncomputable def joinBlock {k n : ℕ} {B : BlockScheme k} {F : RootedForestN (k * n)}
    (hF : IsBlockForest B F) : RootedKForest k n :=
  let base := forestOfOptionParent (joinBlockOpt B F) (joinBlockOpt_none B F)
    (joinBlockOpt_iter hF)
  { graph := base.1.1
    roots := base.1.2
    isRootedForest := base.2
    edgeLabel := fun e ↦
      let j := (base.2.edgeEquivNonRoot e).1
      let p := F.2.forestParent (blockVertex k n (toLex (j, B.top)))
      let i := (ofLex ((blockVertex k n).symm p)).2
      ⟨k - 1 - i.1, by omega⟩
    rootLabel := fun _ ↦ () }

private lemma joinBlock_roots {k n : ℕ} {B : BlockScheme k} {F : RootedForestN (k * n)}
    (hF : IsBlockForest B F) (j : Fin n) :
    j ∈ (joinBlock hF).roots ↔ blockVertex k n (toLex (j, B.top)) ∈ F.1.2 := by
  classical
  change j ∈ (forestOfOptionParent (joinBlockOpt B F) (joinBlockOpt_none B F)
    (joinBlockOpt_iter hF)).1.2 ↔ _
  rw [mem_roots_forestOfOptionParent]
  dsimp only [joinBlockOpt]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false id h

private lemma joinBlock_forestParent {k n : ℕ} {B : BlockScheme k} {F : RootedForestN (k * n)}
    (hF : IsBlockForest B F) {j : Fin n} (hj : j ∉ (joinBlock hF).roots) :
    (joinBlock hF).isRootedForest.forestParent j =
      (ofLex ((blockVertex k n).symm
        (F.2.forestParent (blockVertex k n (toLex (j, B.top)))))).1 := by
  classical
  have hj' : blockVertex k n (toLex (j, B.top)) ∉ F.1.2 := by rwa [← joinBlock_roots hF j]
  have hp : joinBlockOpt B F (some j) = some (ofLex ((blockVertex k n).symm
      (F.2.forestParent (blockVertex k n (toLex (j, B.top)))))).1 := by
    simp [joinBlockOpt, hj']
  change (forestOfOptionParent (joinBlockOpt B F) (joinBlockOpt_none B F)
    (joinBlockOpt_iter hF)).2.forestParent j = _
  exact forestParent_forestOfOptionParent (hp0 := joinBlockOpt_none B F)
    (hp := joinBlockOpt_iter hF) hp

private lemma isChild_joinBlock_iff {k n : ℕ} {B : BlockScheme k} {F : RootedForestN (k * n)}
    (hF : IsBlockForest B F) (r j : Fin n) :
    (joinBlock hF).isRootedForest.IsChild r j ↔
      ∃ i : Fin k, F.2.IsChild (blockVertex k n (toLex (r, i)))
        (blockVertex k n (toLex (j, B.top))) := by
  classical
  change (forestOfOptionParent (joinBlockOpt B F) (joinBlockOpt_none B F)
    (joinBlockOpt_iter hF)).2.IsChild r j ↔ _
  rw [isChild_forestOfOptionParent]
  dsimp only [joinBlockOpt]
  split_ifs with hj
  · constructor
    · intro h; cases h
    · rintro ⟨i, hc⟩; exact absurd hj hc.notMem_roots
  · simp only [Option.some.injEq]
    let topV := blockVertex k n (toLex (j, B.top))
    let p := F.2.forestParent topV
    constructor
    · intro hr
      refine ⟨(ofLex ((blockVertex k n).symm p)).2,
        (SimpleGraph.IsRootedForest.isChild_iff _ _ _).mpr ⟨hj, ?_⟩⟩
      change p = _
      rw [← hr]
      exact (blockVertex_eta k n p).symm
    · rintro ⟨i, hc⟩
      rw [hc.forestParent_eq]
      simp

private lemma edgeColor_joinBlock {k n : ℕ} {B : BlockScheme k} {F : RootedForestN (k * n)}
    (hF : IsBlockForest B F) {j : Fin n} (hj : j ∉ (joinBlock hF).roots) :
    edgeColor (joinBlock hF) j hj =
      ⟨k - 1 - ((ofLex ((blockVertex k n).symm
        (F.2.forestParent (blockVertex k n (toLex (j, B.top)))))).2).1, by omega⟩ := by
  rw [edgeColor_def]
  apply Fin.ext
  have hsub : ((joinBlock hF).isRootedForest.edgeEquivNonRoot
      ((joinBlock hF).isRootedForest.edgeEquivNonRoot.symm ⟨j, hj⟩)).1 = j :=
    congrArg Subtype.val
      ((joinBlock hF).isRootedForest.edgeEquivNonRoot.apply_symm_apply ⟨j, hj⟩)
  change k - 1 - ((ofLex ((blockVertex k n).symm (F.2.forestParent (blockVertex k n (toLex
    (((joinBlock hF).isRootedForest.edgeEquivNonRoot
      ((joinBlock hF).isRootedForest.edgeEquivNonRoot.symm ⟨j, hj⟩)).1, B.top)))))).2).1 =
    k - 1 - ((ofLex ((blockVertex k n).symm
      (F.2.forestParent (blockVertex k n (toLex (j, B.top)))))).2).1
  rw [hsub]

private lemma joinBlock_adj_iff {k n : ℕ} {B : BlockScheme k} {F : RootedForestN (k * n)}
    (hF : IsBlockForest B F) (j r : Fin n) :
    (joinBlock hF).graph.Adj j r ↔
      j ≠ r ∧ ∃ i s : Fin k,
        F.1.1.Adj (blockVertex k n (toLex (j, i))) (blockVertex k n (toLex (r, s))) := by
  rw [isRootedForest_adj_iff_isChild (joinBlock hF).isRootedForest]
  constructor
  · rintro (hc | hc)
    · obtain ⟨s, hcs⟩ := (isChild_joinBlock_iff hF j r).mp hc
      exact ⟨hc.ne, s, B.top, hcs.adj⟩
    · obtain ⟨i, hcs⟩ := (isChild_joinBlock_iff hF r j).mp hc
      exact ⟨hc.ne.symm, B.top, i, hcs.adj.symm⟩
  · rintro ⟨hne, i, s, hadj⟩
    rcases (isRootedForest_adj_iff_isChild F.2 _ _).mp hadj with hc | hc
    · have hs_top : s = B.top := by
        by_contra hs_ne
        cases hp : B.par s with
        | none => exact hs_ne ((B.par_eq_none_iff s).mp hp)
        | some p =>
          have heq := hc.forestParent_eq.symm.trans (block_isChild_of_par hF r hp).forestParent_eq
          exact hne (blockVertex_pair_inj heq).1
      rw [hs_top] at hc
      exact Or.inl ((isChild_joinBlock_iff hF j r).mpr ⟨i, hc⟩)
    · have hi_top : i = B.top := by
        by_contra hi_ne
        cases hp : B.par i with
        | none => exact hi_ne ((B.par_eq_none_iff i).mp hp)
        | some p =>
          have heq := hc.forestParent_eq.symm.trans (block_isChild_of_par hF j hp).forestParent_eq
          exact hne.symm (blockVertex_pair_inj heq).1
      rw [hi_top] at hc
      exact Or.inr ((isChild_joinBlock_iff hF r j).mpr ⟨s, hc⟩)

private noncomputable def unjoinBlockOpt {k n : ℕ} (B : BlockScheme k) (D : RootedKForest k n) :
    Option (Fin (k * n)) → Option (Fin (k * n))
  | none => none
  | some v => by
    classical
    let j := (ofLex ((blockVertex k n).symm v)).1
    let i := (ofLex ((blockVertex k n).symm v)).2
    exact match B.par i with
      | some p => some (blockVertex k n (toLex (j, p)))
      | none =>
        if hj : j ∈ D.roots then none
        else
          let r := D.isRootedForest.forestParent j
          let c := edgeColor D j hj
          some (blockVertex k n (toLex (r, ⟨k - 1 - c.1, by omega⟩)))

private lemma unjoinBlockOpt_none {k n : ℕ} (B : BlockScheme k) (D : RootedKForest k n) :
    unjoinBlockOpt B D none = none := rfl

private lemma unjoinBlockOpt_iter {k n : ℕ} (B : BlockScheme k) (D : RootedKForest k n)
    (x : Option (Fin (k * n))) : ∃ m, (unjoinBlockOpt B D)^[m] x = none := by
  classical
  cases x with
  | none => exact ⟨0, rfl⟩
  | some v =>
    have hclimb : ∀ (j : Fin n) (i : Fin k),
        ∃ m, (unjoinBlockOpt B D)^[m] (some (blockVertex k n (toLex (j, i)))) =
          some (blockVertex k n (toLex (j, B.top))) := by
      intro j i
      suffices hs : ∀ d : ℕ, ∀ i : Fin k, B.reach i = d →
          ∃ m, (unjoinBlockOpt B D)^[m] (some (blockVertex k n (toLex (j, i)))) =
            some (blockVertex k n (toLex (j, B.top))) from hs (B.reach i) i rfl
      intro d
      induction d with
      | zero =>
        intro i hd
        rw [(B.reach_zero i).mp hd]
        exact ⟨0, rfl⟩
      | succ d ih =>
        intro i hd
        have hne : i ≠ B.top := fun h ↦ by have := (B.reach_zero i).mpr h; omega
        cases hp : B.par i with
        | none => exact absurd ((B.par_eq_none_iff i).mp hp) hne
        | some p =>
          have hreach_p : B.reach p = d := by have := B.reach_step i p hp; omega
          have hstep : unjoinBlockOpt B D (some (blockVertex k n (toLex (j, i)))) =
              some (blockVertex k n (toLex (j, p))) := by
            simp [unjoinBlockOpt, hp]
          obtain ⟨m, hm⟩ := ih p hreach_p
          exact ⟨m + 1, by rw [Function.iterate_succ_apply, hstep, hm]⟩
    have htop : ∀ d : ℕ, ∀ j : Fin n,
        D.graph.dist j (D.isRootedForest.rootOf j) = d →
          ∃ m, (unjoinBlockOpt B D)^[m] (some (blockVertex k n (toLex (j, B.top)))) = none := by
      intro d
      induction d with
      | zero =>
        intro j hd
        have hj_mem : j ∈ D.roots := by
          have heq := (D.isRootedForest.reachable_rootOf j).dist_eq_zero_iff.mp hd
          exact heq ▸ D.isRootedForest.rootOf_mem_roots j
        have hpar : B.par B.top = none := (B.par_eq_none_iff B.top).mpr rfl
        exact ⟨1, by simp [unjoinBlockOpt, hpar, hj_mem]⟩
      | succ d ih =>
        intro j hd
        have hj_not : j ∉ D.roots := fun hr ↦ by
          rw [D.isRootedForest.rootOf_eq_of_mem_roots hr, SimpleGraph.dist_self] at hd
          omega
        let r := D.isRootedForest.forestParent j
        let c := edgeColor D j hj_not
        have hpar : B.par B.top = none := (B.par_eq_none_iff B.top).mpr rfl
        have hstep : unjoinBlockOpt B D (some (blockVertex k n (toLex (j, B.top)))) =
            some (blockVertex k n (toLex (r, ⟨k - 1 - c.1, by omega⟩))) := by
          simp [unjoinBlockOpt, hpar, hj_not, r, c]
        have hr_dist : D.graph.dist r (D.isRootedForest.rootOf r) = d := by
          have hroot := (D.isRootedForest.rootOf_eq_of_adj
            (D.isRootedForest.adj_forestParent_of_notMem_roots hj_not)).symm
          have hd1 := D.isRootedForest.dist_forestParent_add_one hj_not
          change D.graph.dist r (D.isRootedForest.rootOf j) + 1 =
            D.graph.dist j (D.isRootedForest.rootOf j) at hd1
          rw [hroot]
          omega
        obtain ⟨m₁, hm₁⟩ := hclimb r ⟨k - 1 - c.1, by omega⟩
        obtain ⟨m₂, hm₂⟩ := ih r hr_dist
        refine ⟨m₂ + m₁ + 1, ?_⟩
        rw [add_assoc, Function.iterate_add_apply, Function.iterate_succ_apply, hstep, hm₁, hm₂]
    let j := (ofLex ((blockVertex k n).symm v)).1
    let i := (ofLex ((blockVertex k n).symm v)).2
    obtain ⟨m₁, hm₁⟩ := hclimb j i
    obtain ⟨m₂, hm₂⟩ := htop (D.graph.dist j (D.isRootedForest.rootOf j)) j rfl
    have hv_eq : blockVertex k n (toLex (j, i)) = v := blockVertex_eta k n v
    refine ⟨m₂ + m₁, ?_⟩
    rw [← hv_eq, Function.iterate_add_apply, hm₁, hm₂]

private noncomputable def unjoinBlock {k n : ℕ} (B : BlockScheme k) (D : RootedKForest k n) :
    RootedForestN (k * n) :=
  forestOfOptionParent (unjoinBlockOpt B D) (unjoinBlockOpt_none B D) (unjoinBlockOpt_iter B D)

private lemma unjoinBlock_isBlockForest {k n : ℕ} (B : BlockScheme k) (D : RootedKForest k n) :
    IsBlockForest B (unjoinBlock B D) := by
  classical
  intro j i p hp
  change (forestOfOptionParent (unjoinBlockOpt B D) (unjoinBlockOpt_none B D)
    (unjoinBlockOpt_iter B D)).2.IsChild _ _
  rw [isChild_forestOfOptionParent]
  simp [unjoinBlockOpt, hp]

private lemma unjoinBlock_roots {k n : ℕ} (B : BlockScheme k) (D : RootedKForest k n)
    (v : Fin (k * n)) :
    v ∈ (unjoinBlock B D).1.2 ↔
      (ofLex ((blockVertex k n).symm v)).2 = B.top ∧
        (ofLex ((blockVertex k n).symm v)).1 ∈ D.roots := by
  classical
  change v ∈ (forestOfOptionParent (unjoinBlockOpt B D) (unjoinBlockOpt_none B D)
    (unjoinBlockOpt_iter B D)).1.2 ↔ _
  rw [mem_roots_forestOfOptionParent]
  dsimp only [unjoinBlockOpt]
  cases hp : B.par (ofLex ((blockVertex k n).symm v)).2 with
  | some p =>
    dsimp only
    refine iff_of_false (Option.some_ne_none _) fun ⟨htop, _⟩ ↦ ?_
    have hnone := (B.par_eq_none_iff _).mpr htop
    rw [hp] at hnone
    cases hnone
  | none =>
    dsimp only
    have htop : (ofLex ((blockVertex k n).symm v)).2 = B.top := (B.par_eq_none_iff _).mp hp
    split_ifs with hj
    · exact iff_of_true rfl ⟨htop, hj⟩
    · exact iff_of_false id fun ⟨_, hmem⟩ ↦ hj hmem

private lemma isChild_unjoinBlock_iff {k n : ℕ} (B : BlockScheme k) (D : RootedKForest k n)
    (u v : Fin (k * n)) :
    (unjoinBlock B D).2.IsChild u v ↔
      (∃ p : Fin k, B.par (ofLex ((blockVertex k n).symm v)).2 = some p ∧
        u = blockVertex k n (toLex ((ofLex ((blockVertex k n).symm v)).1, p))) ∨
      ((ofLex ((blockVertex k n).symm v)).2 = B.top ∧
        ∃ hj : (ofLex ((blockVertex k n).symm v)).1 ∉ D.roots,
          u = blockVertex k n (toLex (D.isRootedForest.forestParent
            (ofLex ((blockVertex k n).symm v)).1,
            ⟨k - 1 - (edgeColor D _ hj).1, by omega⟩))) := by
  classical
  change (forestOfOptionParent (unjoinBlockOpt B D) (unjoinBlockOpt_none B D)
    (unjoinBlockOpt_iter B D)).2.IsChild u v ↔ _
  rw [isChild_forestOfOptionParent]
  dsimp only [unjoinBlockOpt]
  cases hp : B.par (ofLex ((blockVertex k n).symm v)).2 with
  | some p =>
    simp only [Option.some.injEq]
    constructor
    · intro h; exact Or.inl ⟨p, rfl, h.symm⟩
    · rintro (⟨p', hp', h⟩ | ⟨htop, _⟩)
      · cases hp'; exact h.symm
      · have hnone := (B.par_eq_none_iff _).mpr htop; rw [hp] at hnone; cases hnone
  | none =>
    have htop : (ofLex ((blockVertex k n).symm v)).2 = B.top := (B.par_eq_none_iff _).mp hp
    split_ifs with hj
    · constructor
      · intro h; cases h
      · rintro (⟨_, hp', _⟩ | ⟨_, hnot, _⟩)
        · cases hp'
        · exact absurd hj hnot
    · simp only [Option.some.injEq]
      constructor
      · intro h; exact Or.inr ⟨htop, hj, h.symm⟩
      · rintro (⟨_, hp', _⟩ | ⟨_, _, h⟩)
        · cases hp'
        · exact h.symm

private lemma unjoinBlock_joinBlock {k n : ℕ} {B : BlockScheme k} {F : RootedForestN (k * n)}
    (hF : IsBlockForest B F) :
    unjoinBlock B (joinBlock hF) = F := by
  apply Subtype.ext
  have hroots : ∀ v : Fin (k * n), v ∈ (unjoinBlock B (joinBlock hF)).1.2 ↔ v ∈ F.1.2 := by
    intro v
    rw [unjoinBlock_roots, joinBlock_roots]
    let j := (ofLex ((blockVertex k n).symm v)).1
    let i := (ofLex ((blockVertex k n).symm v)).2
    have hv_eq : blockVertex k n (toLex (j, i)) = v := blockVertex_eta k n v
    constructor
    · rintro ⟨hi, hj⟩
      have hi_eq : i = B.top := hi
      rwa [← hv_eq, hi_eq]
    · intro hv
      have hi := block_mem_roots_snd_eq hF hv
      refine ⟨hi, ?_⟩
      have hi_eq : i = B.top := hi
      rwa [← hi_eq, hv_eq]
  have hchild : ∀ u v : Fin (k * n),
      (unjoinBlock B (joinBlock hF)).2.IsChild u v ↔ F.2.IsChild u v := by
    intro u v
    rw [isChild_unjoinBlock_iff]
    let j := (ofLex ((blockVertex k n).symm v)).1
    let i := (ofLex ((blockVertex k n).symm v)).2
    have hv_eq : blockVertex k n (toLex (j, i)) = v := blockVertex_eta k n v
    constructor
    · rintro (⟨p, hp, rfl⟩ | ⟨hi, hj, rfl⟩)
      · have hc := block_isChild_of_par hF j hp
        rwa [hv_eq] at hc
      · have hj' : blockVertex k n (toLex (j, B.top)) ∉ F.1.2 := by
          rwa [← joinBlock_roots hF j]
        have hi_eq : i = B.top := hi
        let p := F.2.forestParent (blockVertex k n (toLex (j, B.top)))
        have harg :
            blockVertex k n (toLex ((joinBlock hF).isRootedForest.forestParent
              (ofLex ((blockVertex k n).symm v)).1,
              ⟨k - 1 - (edgeColor (joinBlock hF)
                (ofLex ((blockVertex k n).symm v)).1 hj).1, by omega⟩)) = p := by
          refine Eq.trans ?_ (blockVertex_eta k n p)
          congr 2
          refine Prod.ext (joinBlock_forestParent hF hj) (Fin.ext ?_)
          dsimp only
          rw [edgeColor_joinBlock hF hj]
          have := ((ofLex ((blockVertex k n).symm p)).2).2
          dsimp only [p, j]
          omega
        rw [harg, ← hv_eq, hi_eq]
        exact (SimpleGraph.IsRootedForest.isChild_iff _ _ _).mpr ⟨hj', rfl⟩
    · intro hcv
      cases hp : B.par i with
      | some p =>
        refine Or.inl ⟨p, rfl, ?_⟩
        have hc := block_isChild_of_par hF j hp
        rw [hv_eq] at hc
        exact hcv.forestParent_eq.symm.trans hc.forestParent_eq
      | none =>
        have hi_eq : i = B.top := (B.par_eq_none_iff i).mp hp
        have hj : j ∉ (joinBlock hF).roots := by
          rw [joinBlock_roots, ← hi_eq, hv_eq]
          exact hcv.notMem_roots
        refine Or.inr ⟨hi_eq, hj, ?_⟩
        have hv_top : blockVertex k n (toLex (j, B.top)) = v := by rw [← hi_eq, hv_eq]
        refine Eq.trans (blockVertex_eta k n u).symm ?_
        congr 2
        refine Prod.ext ?_ (Fin.ext ?_)
        · rw [joinBlock_forestParent hF hj, hv_top, hcv.forestParent_eq]
        · dsimp only
          rw [edgeColor_joinBlock hF hj]
          dsimp only
          rw [hv_top, hcv.forestParent_eq]
          have := ((ofLex ((blockVertex k n).symm u)).2).2
          omega
  have hR : (unjoinBlock B (joinBlock hF)).1.2 = F.1.2 := Set.ext hroots
  have hG : (unjoinBlock B (joinBlock hF)).1.1 = F.1.1 := by
    ext u v
    rw [isRootedForest_adj_iff_isChild (unjoinBlock B (joinBlock hF)).2,
      isRootedForest_adj_iff_isChild F.2, hchild u v, hchild v u]
  exact Prod.ext hG hR

private lemma joinBlock_unjoinBlock {k n : ℕ} (B : BlockScheme k) (D : RootedKForest k n) :
    joinBlock (unjoinBlock_isBlockForest B D) = D := by
  apply rootedKForest_ext_isChild
  · intro j
    rw [joinBlock_roots, unjoinBlock_roots]
    simp only [OrderIso.symm_apply_apply, ofLex_toLex, true_and]
  · intro r j
    rw [isChild_joinBlock_iff]
    constructor
    · rintro ⟨i, hc⟩
      rw [isChild_unjoinBlock_iff] at hc
      simp only [OrderIso.symm_apply_apply, ofLex_toLex] at hc
      rcases hc with ⟨p, hp, _⟩ | ⟨_, hj, heq⟩
      · have hnone := (B.par_eq_none_iff B.top).mpr rfl
        rw [hp] at hnone; cases hnone
      · have hpair := blockVertex_pair_inj heq
        exact (SimpleGraph.IsRootedForest.isChild_iff _ _ _).mpr ⟨hj, hpair.1.symm⟩
    · intro hcrj
      have hcu : (unjoinBlock B D).2.IsChild
          (blockVertex k n (toLex (r, ⟨k - 1 - (edgeColor D j hcrj.notMem_roots).1, by omega⟩)))
          (blockVertex k n (toLex (j, B.top))) := by
        rw [isChild_unjoinBlock_iff]
        simp only [OrderIso.symm_apply_apply, ofLex_toLex]
        refine Or.inr ⟨trivial, hcrj.notMem_roots, ?_⟩
        rw [hcrj.forestParent_eq]
      exact ⟨_, hcu⟩
  · intro j hj₁ hj₂
    rw [edgeColor_joinBlock (unjoinBlock_isBlockForest B D) hj₁]
    have hcu : (unjoinBlock B D).2.IsChild
        (blockVertex k n (toLex (D.isRootedForest.forestParent j,
          ⟨k - 1 - (edgeColor D j hj₂).1, by omega⟩)))
        (blockVertex k n (toLex (j, B.top))) := by
      rw [isChild_unjoinBlock_iff]
      simp only [OrderIso.symm_apply_apply, ofLex_toLex]
      exact Or.inr ⟨trivial, hj₂, trivial⟩
    apply Fin.ext
    dsimp only
    rw [hcu.forestParent_eq]
    simp only [OrderIso.symm_apply_apply, ofLex_toLex]
    have := (edgeColor D j hj₂).2
    omega

private lemma blockVertex_mem_hook_joinBlock_iff {k n : ℕ} {B : BlockScheme k}
    {F : RootedForestN (k * n)} (hF : IsBlockForest B F) (j j' : Fin n) (i' : Fin k) :
    blockVertex k n (toLex (j', i')) ∈ F.2.hook (blockVertex k n (toLex (j, B.top))) ↔
      j' ∈ (joinBlock hF).isRootedForest.hook j := by
  let topV : Fin n → Fin (k * n) := fun r ↦ blockVertex k n (toLex (r, B.top))
  let J := (joinBlock hF).isRootedForest
  rw [SimpleGraph.IsRootedForest.mem_hook, SimpleGraph.IsRootedForest.mem_hook]
  have htop_iff : ∀ j' : Fin n, F.2.IsAncestor (topV j) (topV j') ↔ J.IsAncestor j j' := by
    intro j'
    rw [SimpleGraph.IsRootedForest.isAncestor_iff, SimpleGraph.IsRootedForest.isAncestor_iff]
    constructor
    · rintro ⟨m, hm⟩
      induction m using Nat.strong_induction_on generalizing j' with
      | ind m ih =>
        by_cases hj_eq : j' = j
        · subst hj_eq; exact ⟨0, rfl⟩
        · cases m with
          | zero =>
            simp only [Function.iterate_zero_apply] at hm
            exact absurd (blockVertex_pair_inj hm).1 hj_eq
          | succ m =>
            have hj'_not : topV j' ∉ F.1.2 := fun hmem ↦ by
              rw [Function.iterate_fixed (F.2.forestParent_of_mem_roots hmem)] at hm
              exact hj_eq (blockVertex_pair_inj hm).1
            let p := F.2.forestParent (topV j')
            let r := (ofLex ((blockVertex k n).symm p)).1
            let s := (ofLex ((blockVertex k n).symm p)).2
            have hp_eq : p = blockVertex k n (toLex (r, s)) := (blockVertex_eta k n p).symm
            have hchild : J.IsChild r j' :=
              (isChild_joinBlock_iff hF r j').mpr
                ⟨s, (SimpleGraph.IsRootedForest.isChild_iff _ _ _).mpr ⟨hj'_not, hp_eq⟩⟩
            have hm' : (F.2.forestParent)^[m] (blockVertex k n (toLex (r, s))) = topV j := by
              rw [← hp_eq]
              simpa [Function.iterate_succ_apply] using hm
            obtain ⟨hclimb_top, hclimb_le⟩ := block_climb_forestParent hF (B.reach s) r s rfl
            rcases le_or_gt m (B.reach s) with hmd | hdm
            · obtain ⟨t, ht⟩ := hclimb_le m hmd
              have hr_eq : r = j := (blockVertex_pair_inj (ht.symm.trans hm')).1
              rw [← hr_eq]
              exact (SimpleGraph.IsRootedForest.isAncestor_iff _ _ _).mp hchild.isAncestor
            · have hm_sub : (F.2.forestParent)^[m - B.reach s] (topV r) = topV j := by
                dsimp only [topV]
                rw [← hclimb_top, ← Function.iterate_add_apply]
                have hadd : m - B.reach s + B.reach s = m := Nat.sub_add_cancel (le_of_lt hdm)
                rwa [hadd]
              have hanc_r : J.IsAncestor j r :=
                (SimpleGraph.IsRootedForest.isAncestor_iff _ _ _).mpr
                  (ih (m - B.reach s) (by omega) r hm_sub)
              exact (SimpleGraph.IsRootedForest.isAncestor_iff _ _ _).mp
                (hanc_r.trans hchild.isAncestor)
    · rintro ⟨m, hm⟩
      induction m generalizing j' with
      | zero =>
        change j' = j at hm
        subst hm
        exact ⟨0, rfl⟩
      | succ m ih =>
        by_cases hj' : j' ∈ (joinBlock hF).roots
        · have hpar := J.forestParent_of_mem_roots hj'
          change (J.forestParent)^[m] (J.forestParent j') = j at hm
          rw [hpar] at hm
          exact ih j' hm
        · let r := J.forestParent j'
          have hcrj : J.IsChild r j' :=
            (SimpleGraph.IsRootedForest.isChild_iff _ _ _).mpr ⟨hj', rfl⟩
          obtain ⟨s, hcs⟩ := (isChild_joinBlock_iff hF r j').mp hcrj
          have hanc_s : F.2.IsAncestor (topV r) (blockVertex k n (toLex (r, s))) :=
            block_isAncestor_top hF r s
          have hanc_j' : F.2.IsAncestor (topV r) (topV j') := hanc_s.trans hcs.isAncestor
          have hm' : (J.forestParent)^[m] r = j := by
            simpa [Function.iterate_succ_apply] using hm
          have hanc_r : F.2.IsAncestor (topV j) (topV r) :=
            (SimpleGraph.IsRootedForest.isAncestor_iff _ _ _).mpr (ih r hm')
          exact (SimpleGraph.IsRootedForest.isAncestor_iff _ _ _).mp (hanc_r.trans hanc_j')
  constructor
  · intro hanc
    rw [SimpleGraph.IsRootedForest.isAncestor_iff] at hanc
    rcases hanc with ⟨m, hm⟩
    obtain ⟨hclimb_top, hclimb_le⟩ := block_climb_forestParent hF (B.reach i') j' i' rfl
    rcases le_or_gt m (B.reach i') with hmi | him
    · obtain ⟨t, ht⟩ := hclimb_le m hmi
      have hj_eq : j' = j := (blockVertex_pair_inj (ht.symm.trans hm)).1
      rw [hj_eq]
      exact J.isAncestor_refl j
    · have hm_sub : (F.2.forestParent)^[m - B.reach i'] (topV j') = topV j := by
        dsimp only [topV]
        rw [← hclimb_top, ← Function.iterate_add_apply]
        have hadd : m - B.reach i' + B.reach i' = m := Nat.sub_add_cancel (le_of_lt him)
        rwa [hadd]
      exact (htop_iff j').mp ((SimpleGraph.IsRootedForest.isAncestor_iff _ _ _).mpr
        ⟨m - B.reach i', hm_sub⟩)
  · intro hanc
    exact ((htop_iff j').mpr hanc).trans (block_isAncestor_top hF j' i')

/-! ### 3. The Lower-Block Subfamily `RStar` and Bijection `joinRStarEquiv` -/

/-- Lower-block rooted forest predicate: for every `j : Fin n` and `i + 1 < k`, `(j, i)` is a
child of `(j, i + 1)`. -/
def IsRStar (k n : ℕ) (F : RootedForestN (k * n)) : Prop :=
  ∀ (j : Fin n) (i : ℕ) (hi : i + 1 < k),
    F.2.IsChild (blockVertex k n (toLex (j, ⟨i + 1, hi⟩)))
      (blockVertex k n (toLex (j, ⟨i, Nat.lt_of_succ_lt hi⟩)))

/-- Definitional unfolding of `IsRStar`. -/
theorem isRStar_def (k n : ℕ) (F : RootedForestN (k * n)) :
    IsRStar k n F =
      (∀ (j : Fin n) (i : ℕ) (hi : i + 1 < k),
        F.2.IsChild (blockVertex k n (toLex (j, ⟨i + 1, hi⟩)))
          (blockVertex k n (toLex (j, ⟨i, Nat.lt_of_succ_lt hi⟩)))) := by rfl

/-- Logical characterization of `IsRStar`. -/
@[simp, grind =]
theorem isRStar_iff {k n : ℕ} {F : RootedForestN (k * n)} :
    IsRStar k n F ↔
      ∀ (j : Fin n) (i : ℕ) (hi : i + 1 < k),
        F.2.IsChild (blockVertex k n (toLex (j, ⟨i + 1, hi⟩)))
          (blockVertex k n (toLex (j, ⟨i, Nat.lt_of_succ_lt hi⟩))) := by rfl

/-- Subfamily `R*_{kn}` of rooted forests satisfying `IsRStar`. -/
abbrev RStar (k n : ℕ) : Type := {F : RootedForestN (k * n) // IsRStar k n F}

/-- Finite type instance for `RStar k n`. -/
noncomputable instance instFintypeRStar (k n : ℕ) : Fintype (RStar k n) := by
  classical exact Subtype.fintype (IsRStar k n)

private def rStarScheme {k : ℕ} (hk : 1 ≤ k) : BlockScheme k where
  top := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  par i := if hi : i.1 + 1 < k then some ⟨i.1 + 1, hi⟩ else none
  par_eq_none_iff i := by
    split_ifs with h
    · exact iff_of_false id fun heq ↦ by
        have := congrArg Fin.val heq; dsimp at this; omega
    · exact iff_of_true rfl (Fin.ext (by dsimp only; have := i.2; omega))
  reach i := k - 1 - i.1
  reach_zero i := by
    rw [Fin.ext_iff]
    have := i.2
    dsimp; omega
  reach_step i p hp := by
    split_ifs at hp with hi
    cases hp; dsimp; omega

private lemma isRStar_iff_isBlockForest {k n : ℕ} (hk : 1 ≤ k) (F : RootedForestN (k * n)) :
    IsRStar k n F ↔ IsBlockForest (rStarScheme hk) F := by
  constructor
  · intro hF j i p hp
    dsimp only [rStarScheme] at hp
    split_ifs at hp with hi
    cases hp
    exact hF j i.1 hi
  · intro hF j i hi
    exact hF j ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ (by simp [rStarScheme, hi])

/-- Quotient join map `R*_{kn} → 𝓡_n^k` assigning color `k - 1 - i` to cross-block parent
`(r, i)` of non-root `(j, k - 1)`. -/
noncomputable def joinRStar {k n : ℕ} (hk : 1 ≤ k) (F : RStar k n) : RootedKForest k n :=
  joinBlock ((isRStar_iff_isBlockForest hk F.1).mp F.2)

/-- Root characterization of `joinRStar hk F`. -/
@[simp]
theorem joinRStar_roots {k n : ℕ} (hk : 1 ≤ k) (F : RStar k n) (j : Fin n) :
    j ∈ (joinRStar hk F).roots ↔
      blockVertex k n (toLex (j, ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ∈ F.1.1.2 :=
  joinBlock_roots ((isRStar_iff_isBlockForest hk F.1).mp F.2) j

/-- Forest parent of a non-root vertex `j` in `joinRStar hk F`. -/
theorem joinRStar_forestParent {k n : ℕ} (hk : 1 ≤ k) (F : RStar k n) {j : Fin n}
    (hj : j ∉ (joinRStar hk F).roots) :
    (joinRStar hk F).isRootedForest.forestParent j =
      (ofLex ((blockVertex k n).symm (F.1.2.forestParent
        (blockVertex k n (toLex (j, ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)))))).1 :=
  joinBlock_forestParent ((isRStar_iff_isBlockForest hk F.1).mp F.2) hj

/-- Directed child characterization of `joinRStar hk F`. -/
theorem isChild_joinRStar_iff {k n : ℕ} (hk : 1 ≤ k) (F : RStar k n) (r j : Fin n) :
    (joinRStar hk F).isRootedForest.IsChild r j ↔
      ∃ i : Fin k, F.1.2.IsChild (blockVertex k n (toLex (r, i)))
        (blockVertex k n (toLex (j, ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩))) :=
  isChild_joinBlock_iff ((isRStar_iff_isBlockForest hk F.1).mp F.2) r j

/-- Edge color of `joinRStar hk F` at any non-root vertex `j`. -/
theorem edgeColor_joinRStar {k n : ℕ} (hk : 1 ≤ k) (F : RStar k n) {j : Fin n}
    (hj : j ∉ (joinRStar hk F).roots) :
    edgeColor (joinRStar hk F) j hj =
      ⟨k - 1 - ((ofLex ((blockVertex k n).symm (F.1.2.forestParent
        (blockVertex k n (toLex (j, ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)))))).2).1,
        by omega⟩ :=
  edgeColor_joinBlock ((isRStar_iff_isBlockForest hk F.1).mp F.2) hj

/-- Edge color of `joinRStar hk F` when `j` has cross-block parent `(r, i)`. -/
theorem edgeColor_joinRStar_eq {k n : ℕ} (hk : 1 ≤ k) (F : RStar k n) {r j : Fin n} {i : Fin k}
    (hj : j ∉ (joinRStar hk F).roots)
    (hc : F.1.2.IsChild (blockVertex k n (toLex (r, i)))
      (blockVertex k n (toLex (j, ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)))) :
    edgeColor (joinRStar hk F) j hj = ⟨k - 1 - i.1, by omega⟩ := by
  rw [edgeColor_joinRStar hk F hj]
  apply Fin.ext
  dsimp only
  rw [hc.forestParent_eq]
  simp

/-- Adjacency characterization of `joinRStar hk F`: `j` and `r` are adjacent iff `j ≠ r` and some
edge of `F` connects block `j` to block `r`. -/
theorem joinRStar_adj_iff {k n : ℕ} (hk : 1 ≤ k) (F : RStar k n) (j r : Fin n) :
    (joinRStar hk F).graph.Adj j r ↔
      j ≠ r ∧ ∃ i s : Fin k,
        F.1.1.1.Adj (blockVertex k n (toLex (j, i))) (blockVertex k n (toLex (r, s))) :=
  joinBlock_adj_iff ((isRStar_iff_isBlockForest hk F.1).mp F.2) j r

/-- Inverse splitting map `𝓡_n^k → R*_{kn}`. -/
noncomputable def unjoinRStar {k n : ℕ} (hk : 1 ≤ k) (D : RootedKForest k n) : RStar k n :=
  ⟨unjoinBlock (rStarScheme hk) D,
    (isRStar_iff_isBlockForest hk _).mpr (unjoinBlock_isBlockForest (rStarScheme hk) D)⟩

/-- Root characterization of `unjoinRStar hk D`. -/
theorem unjoinRStar_roots {k n : ℕ} (hk : 1 ≤ k) (D : RootedKForest k n) (v : Fin (k * n)) :
    v ∈ (unjoinRStar hk D).1.1.2 ↔
      ((ofLex ((blockVertex k n).symm v)).2).1 = k - 1 ∧
        (ofLex ((blockVertex k n).symm v)).1 ∈ D.roots := by
  change v ∈ (unjoinBlock (rStarScheme hk) D).1.2 ↔ _
  rw [unjoinBlock_roots, Fin.ext_iff]
  rfl

/-- Explicit bijection `joinRStarEquiv : R*_{kn} ≃ 𝓡_n^k` for `1 ≤ k`. -/
noncomputable def joinRStarEquiv {k n : ℕ} (hk : 1 ≤ k) : RStar k n ≃ RootedKForest k n where
  toFun := joinRStar hk
  invFun := unjoinRStar hk
  left_inv F := Subtype.ext (unjoinBlock_joinBlock ((isRStar_iff_isBlockForest hk F.1).mp F.2))
  right_inv D := joinBlock_unjoinBlock (rStarScheme hk) D

/-- Forward evaluation of `joinRStarEquiv`. -/
@[simp, grind =]
theorem joinRStarEquiv_apply {k n : ℕ} (hk : 1 ≤ k) (F : RStar k n) :
    joinRStarEquiv hk F = joinRStar hk F := by rfl

/-- Inverse evaluation of `joinRStarEquiv`. -/
@[simp, grind =]
theorem joinRStarEquiv_symm_apply {k n : ℕ} (hk : 1 ≤ k) (D : RootedKForest k n) :
    (joinRStarEquiv hk).symm D = unjoinRStar hk D := by rfl

/-- Enumeration of `RStar k n` for `1 ≤ k` and `1 ≤ n`. -/
theorem card_rStar (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    Fintype.card (RStar k n) = (k * n + 1) ^ (n - 1) := by
  rw [Fintype.card_congr (joinRStarEquiv hk), card_rootedKForest k n hn]

/-! ### 4. The Upper-Block Subfamily `RHat` and Bijection `joinRHatEquiv` -/

/-- Upper-block rooted forest predicate: for every `j : Fin n` and `i + 1 < k`, `(j, i + 1)` is a
child of `(j, i)`. -/
def IsRHat (k n : ℕ) (F : RootedForestN (k * n)) : Prop :=
  ∀ (j : Fin n) (i : ℕ) (hi : i + 1 < k),
    F.2.IsChild (blockVertex k n (toLex (j, ⟨i, Nat.lt_of_succ_lt hi⟩)))
      (blockVertex k n (toLex (j, ⟨i + 1, hi⟩)))

/-- Definitional unfolding of `IsRHat`. -/
theorem isRHat_def (k n : ℕ) (F : RootedForestN (k * n)) :
    IsRHat k n F =
      (∀ (j : Fin n) (i : ℕ) (hi : i + 1 < k),
        F.2.IsChild (blockVertex k n (toLex (j, ⟨i, Nat.lt_of_succ_lt hi⟩)))
          (blockVertex k n (toLex (j, ⟨i + 1, hi⟩)))) := by rfl

/-- Logical characterization of `IsRHat`. -/
@[simp, grind =]
theorem isRHat_iff {k n : ℕ} {F : RootedForestN (k * n)} :
    IsRHat k n F ↔
      ∀ (j : Fin n) (i : ℕ) (hi : i + 1 < k),
        F.2.IsChild (blockVertex k n (toLex (j, ⟨i, Nat.lt_of_succ_lt hi⟩)))
          (blockVertex k n (toLex (j, ⟨i + 1, hi⟩))) := by rfl

/-- Subfamily `\hat{R}_{kn}` of rooted forests satisfying `IsRHat`. -/
abbrev RHat (k n : ℕ) : Type := {F : RootedForestN (k * n) // IsRHat k n F}

/-- Finite type instance for `RHat k n`. -/
noncomputable instance instFintypeRHat (k n : ℕ) : Fintype (RHat k n) := by
  classical exact Subtype.fintype (IsRHat k n)

private def rHatScheme {k : ℕ} (hk : 1 ≤ k) : BlockScheme k where
  top := ⟨0, hk⟩
  par i := if hi : 0 < i.1 then some ⟨i.1 - 1, by have := i.2; omega⟩ else none
  par_eq_none_iff i := by
    split_ifs with h
    · exact iff_of_false id fun heq ↦ by
        have := congrArg Fin.val heq; dsimp at this; omega
    · exact iff_of_true rfl (Fin.ext (by dsimp; omega))
  reach i := i.1
  reach_zero i := by rw [Fin.ext_iff]
  reach_step i p hp := by
    split_ifs at hp with hi
    cases hp; dsimp; omega

private lemma isRHat_iff_isBlockForest {k n : ℕ} (hk : 1 ≤ k) (F : RootedForestN (k * n)) :
    IsRHat k n F ↔ IsBlockForest (rHatScheme hk) F := by
  constructor
  · intro hF j i p hp
    dsimp only [rHatScheme] at hp
    split_ifs at hp with hi
    cases hp
    have hi1 : i.1 - 1 + 1 < k := by have := i.2; omega
    have h := hF j (i.1 - 1) hi1
    have heq : (⟨i.1 - 1 + 1, hi1⟩ : Fin k) = i := Fin.ext (by dsimp only; omega)
    rwa [heq] at h
  · intro hF j i hi
    exact hF j ⟨i + 1, hi⟩ ⟨i, Nat.lt_of_succ_lt hi⟩ (by simp [rHatScheme])

/-- Quotient join map `\hat{R}_{kn} → 𝓡_n^k` assigning color `k - 1 - i` to cross-block parent
`(r, i)` of non-root `(j, 0)`. -/
noncomputable def joinRHat {k n : ℕ} (hk : 1 ≤ k) (F : RHat k n) : RootedKForest k n :=
  joinBlock ((isRHat_iff_isBlockForest hk F.1).mp F.2)

/-- Root characterization of `joinRHat hk F`. -/
@[simp]
theorem joinRHat_roots {k n : ℕ} (hk : 1 ≤ k) (F : RHat k n) (j : Fin n) :
    j ∈ (joinRHat hk F).roots ↔ blockVertex k n (toLex (j, ⟨0, hk⟩)) ∈ F.1.1.2 :=
  joinBlock_roots ((isRHat_iff_isBlockForest hk F.1).mp F.2) j

/-- Forest parent of a non-root vertex `j` in `joinRHat hk F`. -/
theorem joinRHat_forestParent {k n : ℕ} (hk : 1 ≤ k) (F : RHat k n) {j : Fin n}
    (hj : j ∉ (joinRHat hk F).roots) :
    (joinRHat hk F).isRootedForest.forestParent j =
      (ofLex ((blockVertex k n).symm
        (F.1.2.forestParent (blockVertex k n (toLex (j, ⟨0, hk⟩)))))).1 :=
  joinBlock_forestParent ((isRHat_iff_isBlockForest hk F.1).mp F.2) hj

/-- Directed child characterization of `joinRHat hk F`. -/
theorem isChild_joinRHat_iff {k n : ℕ} (hk : 1 ≤ k) (F : RHat k n) (r j : Fin n) :
    (joinRHat hk F).isRootedForest.IsChild r j ↔
      ∃ i : Fin k, F.1.2.IsChild (blockVertex k n (toLex (r, i)))
        (blockVertex k n (toLex (j, ⟨0, hk⟩))) :=
  isChild_joinBlock_iff ((isRHat_iff_isBlockForest hk F.1).mp F.2) r j

/-- Edge color of `joinRHat hk F` at any non-root vertex `j`. -/
theorem edgeColor_joinRHat {k n : ℕ} (hk : 1 ≤ k) (F : RHat k n) {j : Fin n}
    (hj : j ∉ (joinRHat hk F).roots) :
    edgeColor (joinRHat hk F) j hj =
      ⟨k - 1 - ((ofLex ((blockVertex k n).symm
        (F.1.2.forestParent (blockVertex k n (toLex (j, ⟨0, hk⟩)))))).2).1, by omega⟩ :=
  edgeColor_joinBlock ((isRHat_iff_isBlockForest hk F.1).mp F.2) hj

/-- Edge color of `joinRHat hk F` when `j` has cross-block parent `(r, i)`. -/
theorem edgeColor_joinRHat_eq {k n : ℕ} (hk : 1 ≤ k) (F : RHat k n) {r j : Fin n} {i : Fin k}
    (hj : j ∉ (joinRHat hk F).roots)
    (hc : F.1.2.IsChild (blockVertex k n (toLex (r, i)))
      (blockVertex k n (toLex (j, ⟨0, hk⟩)))) :
    edgeColor (joinRHat hk F) j hj = ⟨k - 1 - i.1, by omega⟩ := by
  rw [edgeColor_joinRHat hk F hj]
  apply Fin.ext
  dsimp only
  rw [hc.forestParent_eq]
  simp

/-- Adjacency characterization of `joinRHat hk F`: `j` and `r` are adjacent iff `j ≠ r` and some
edge of `F` connects block `j` to block `r`. -/
theorem joinRHat_adj_iff {k n : ℕ} (hk : 1 ≤ k) (F : RHat k n) (j r : Fin n) :
    (joinRHat hk F).graph.Adj j r ↔
      j ≠ r ∧ ∃ i s : Fin k,
        F.1.1.1.Adj (blockVertex k n (toLex (j, i))) (blockVertex k n (toLex (r, s))) :=
  joinBlock_adj_iff ((isRHat_iff_isBlockForest hk F.1).mp F.2) j r

/-- Inverse splitting map `𝓡_n^k → \hat{R}_{kn}`. -/
noncomputable def unjoinRHat {k n : ℕ} (hk : 1 ≤ k) (D : RootedKForest k n) : RHat k n :=
  ⟨unjoinBlock (rHatScheme hk) D,
    (isRHat_iff_isBlockForest hk _).mpr (unjoinBlock_isBlockForest (rHatScheme hk) D)⟩

/-- Root characterization of `unjoinRHat hk D`. -/
theorem unjoinRHat_roots {k n : ℕ} (hk : 1 ≤ k) (D : RootedKForest k n) (v : Fin (k * n)) :
    v ∈ (unjoinRHat hk D).1.1.2 ↔
      ((ofLex ((blockVertex k n).symm v)).2).1 = 0 ∧
        (ofLex ((blockVertex k n).symm v)).1 ∈ D.roots := by
  change v ∈ (unjoinBlock (rHatScheme hk) D).1.2 ↔ _
  rw [unjoinBlock_roots, Fin.ext_iff]
  rfl

/-- Explicit bijection `joinRHatEquiv : \hat{R}_{kn} ≃ 𝓡_n^k` for `1 ≤ k`. -/
noncomputable def joinRHatEquiv {k n : ℕ} (hk : 1 ≤ k) : RHat k n ≃ RootedKForest k n where
  toFun := joinRHat hk
  invFun := unjoinRHat hk
  left_inv F := Subtype.ext (unjoinBlock_joinBlock ((isRHat_iff_isBlockForest hk F.1).mp F.2))
  right_inv D := joinBlock_unjoinBlock (rHatScheme hk) D

/-- Forward evaluation of `joinRHatEquiv`. -/
@[simp, grind =]
theorem joinRHatEquiv_apply {k n : ℕ} (hk : 1 ≤ k) (F : RHat k n) :
    joinRHatEquiv hk F = joinRHat hk F := by rfl

/-- Inverse evaluation of `joinRHatEquiv`. -/
@[simp, grind =]
theorem joinRHatEquiv_symm_apply {k n : ℕ} (hk : 1 ≤ k) (D : RootedKForest k n) :
    (joinRHatEquiv hk).symm D = unjoinRHat hk D := by rfl

/-- Enumeration of `RHat k n` for `1 ≤ k` and `1 ≤ n`. -/
theorem card_rHat (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    Fintype.card (RHat k n) = (k * n + 1) ^ (n - 1) := by
  rw [Fintype.card_congr (joinRHatEquiv hk), card_rootedKForest k n hn]

/-! ### 5. Hook-Length Scaling for `joinRStar` and `joinRHat` -/

/-- Hook membership characterization for `joinRStar hk F`. -/
theorem mem_hook_joinRStar {k n : ℕ} (hk : 1 ≤ k) (F : RStar k n) (j : Fin n)
    (v : Fin (k * n)) :
    v ∈ F.1.2.hook (blockVertex k n (toLex (j, ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩))) ↔
      (ofLex ((blockVertex k n).symm v)).1 ∈ (joinRStar hk F).isRootedForest.hook j := by
  let j' := (ofLex ((blockVertex k n).symm v)).1
  let i' := (ofLex ((blockVertex k n).symm v)).2
  have hv_eq : blockVertex k n (toLex (j', i')) = v := blockVertex_eta k n v
  conv_lhs => rw [← hv_eq]
  exact blockVertex_mem_hook_joinBlock_iff ((isRStar_iff_isBlockForest hk F.1).mp F.2) j j' i'

/-- Product decomposition of the hook at `(j, k - 1)` in `F : RStar k n`. -/
theorem hook_joinRStar {k n : ℕ} (hk : 1 ≤ k) (F : RStar k n) (j : Fin n) :
    F.1.2.hook (blockVertex k n (toLex (j, ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩))) =
      ((joinRStar hk F).isRootedForest.hook j ×ˢ (Finset.univ : Finset (Fin k))).image
        (fun p ↦ blockVertex k n (toLex p)) := by
  classical
  ext v
  rw [mem_hook_joinRStar hk F j v, Finset.mem_image]
  constructor
  · intro hv
    refine ⟨((ofLex ((blockVertex k n).symm v)).1, (ofLex ((blockVertex k n).symm v)).2),
      Finset.mem_product.mpr ⟨hv, Finset.mem_univ _⟩, blockVertex_eta k n v⟩
  · rintro ⟨⟨j', i'⟩, hp, rfl⟩
    simp only [Finset.mem_product, Finset.mem_univ, and_true] at hp
    simpa using hp

/-- Hook-length scaling for `RStar k n`: `h_F(j, k - 1) = k · h_{join(F)}(j)`. -/
theorem hookLength_joinRStar {k n : ℕ} (hk : 1 ≤ k) (F : RStar k n) (j : Fin n) :
    F.1.2.hookLength (blockVertex k n (toLex (j, ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩))) =
      k * (joinRStar hk F).isRootedForest.hookLength j := by
  rw [SimpleGraph.IsRootedForest.hookLength_def, hook_joinRStar hk F j,
    Finset.card_image_of_injective _
      (fun _ _ h ↦ toLex.injective ((blockVertex k n).injective h)),
    Finset.card_product, Finset.card_univ, Fintype.card_fin,
    SimpleGraph.IsRootedForest.hookLength_def, mul_comm]

/-- Hook membership characterization for `joinRHat hk F`. -/
theorem mem_hook_joinRHat {k n : ℕ} (hk : 1 ≤ k) (F : RHat k n) (j : Fin n)
    (v : Fin (k * n)) :
    v ∈ F.1.2.hook (blockVertex k n (toLex (j, ⟨0, hk⟩))) ↔
      (ofLex ((blockVertex k n).symm v)).1 ∈ (joinRHat hk F).isRootedForest.hook j := by
  let j' := (ofLex ((blockVertex k n).symm v)).1
  let i' := (ofLex ((blockVertex k n).symm v)).2
  have hv_eq : blockVertex k n (toLex (j', i')) = v := blockVertex_eta k n v
  conv_lhs => rw [← hv_eq]
  exact blockVertex_mem_hook_joinBlock_iff ((isRHat_iff_isBlockForest hk F.1).mp F.2) j j' i'

/-- Product decomposition of the hook at `(j, 0)` in `F : RHat k n`. -/
theorem hook_joinRHat {k n : ℕ} (hk : 1 ≤ k) (F : RHat k n) (j : Fin n) :
    F.1.2.hook (blockVertex k n (toLex (j, ⟨0, hk⟩))) =
      ((joinRHat hk F).isRootedForest.hook j ×ˢ (Finset.univ : Finset (Fin k))).image
        (fun p ↦ blockVertex k n (toLex p)) := by
  classical
  ext v
  rw [mem_hook_joinRHat hk F j v, Finset.mem_image]
  constructor
  · intro hv
    refine ⟨((ofLex ((blockVertex k n).symm v)).1, (ofLex ((blockVertex k n).symm v)).2),
      Finset.mem_product.mpr ⟨hv, Finset.mem_univ _⟩, blockVertex_eta k n v⟩
  · rintro ⟨⟨j', i'⟩, hp, rfl⟩
    simp only [Finset.mem_product, Finset.mem_univ, and_true] at hp
    simpa using hp

/-- Hook-length scaling for `RHat k n`: `h_F(j, 0) = k · h_{join(F)}(j)`. -/
theorem hookLength_joinRHat {k n : ℕ} (hk : 1 ≤ k) (F : RHat k n) (j : Fin n) :
    F.1.2.hookLength (blockVertex k n (toLex (j, ⟨0, hk⟩))) =
      k * (joinRHat hk F).isRootedForest.hookLength j := by
  rw [SimpleGraph.IsRootedForest.hookLength_def, hook_joinRHat hk F j,
    Finset.card_image_of_injective _
      (fun _ _ h ↦ toLex.injective ((blockVertex k n).injective h)),
    Finset.card_product, Finset.card_univ, Fintype.card_fin,
    SimpleGraph.IsRootedForest.hookLength_def, mul_comm]

end Papers.arxiv_2110_13906
