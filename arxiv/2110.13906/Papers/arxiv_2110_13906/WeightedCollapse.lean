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
public import Papers.arxiv_2110_13906.JoinMap

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted `k`-Forests, Edge Collapsing, and Join Mahonian Identities (Lemma 3.3)

This module formalizes vertex-weighted `k`-forests `WeightedKForest`, their weighted hook and
Mahonian statistics (`wtHookLength`, `wtLeftHookLength`, `wtRightHookLength`, `wtMaj`, `wtComaj`,
`wtChrK`, `wtCochrK`, `wtMajK`, `wtComajK`), the edge-collapsing operation `collapseEdge` together
with identities `\eqref{eq:weight}`, `\eqref{eq:wtchrk}`, and `\eqref{eq:iterate}`, and Lemma
3.3 along with its upper-decomposition companion `\eqref{eq:hatforestanal}`.

All results are proved under standard Lean axioms.

## Main declarations

* `WeightedKForest`, `wtEdgeColor`, `wtHookLength`, `wtLeftHookLength`, `wtRightHookLength`,
  `wtMaj`, `wtComaj`, `wtChrK`, `wtCochrK`, `wtMajK`, `wtComajK`, `ofConstWeight`:
  weighted `k`-forests, weighted hook/Mahonian statistics, and uniform-weight scaling.
* `collapseEdge`, `wtHookLength_collapseEdge`, `wtMaj_collapseEdge`, `wtComaj_collapseEdge`,
  `wtChrK_collapseEdge`, `wtMajK_collapseEdge`, `exists_collapseEdge_witness_fin3`:
  edge collapsing on weighted `k`-forests, identities `\eqref{eq:weight}`, `\eqref{eq:wtchrk}`,
  `\eqref{eq:iterate}`, and non-vacuity witness on `Fin 3`.
* `comaj_joinRStar`, `maj_joinRStar`, `lemma_majrel`:
  Lemma 3.3 relating `(maj, comaj)` on `RStar k n` to `(majK, comaj)` on
  `RootedKForest k n`.
* `maj_joinRHat`, `comaj_joinRHat`, `lemma_majrel_hat`:
  upper-decomposition companion `\eqref{eq:hatforestanal}` relating `(maj, comaj)` on `RHat k n`
  to `(maj, comajK)` on `RootedKForest k n`.

## Source correspondence

* `kparking.tex` (`arXiv:2110.13906v2`), Section 3.2:
  weighted `k`-forests (p. 21), Lemma 3.3, `\eqref{eq:weight}`,
  `\eqref{eq:wtchrk}`, `\eqref{eq:iterate}`, and `\eqref{eq:hatforestanal}`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_13906

/-! ### 1. Weighted `k`-Forests and Weighted Hook/Mahonian Statistics -/

/-- A weighted `k`-forest on vertex type `V`: a `Fin k`-edge-colored rooted forest together with a
strictly positive integer weight `wt : V → ℕ` at every vertex. -/
structure WeightedKForest (V : Type*) (k : ℕ) where
  /-- Underlying `Fin k`-edge-colored rooted forest on `V`. -/
  forest : SimpleGraph.DecoratedRootedForest V (Fin k) Unit
  /-- Positive integer vertex weight `wt : V → ℕ`. -/
  wt : V → ℕ
  /-- Every vertex carries strictly positive weight `1 ≤ wt v`. -/
  wt_pos : ∀ v : V, 1 ≤ wt v

/-- Color in `Fin k` of the unique parent edge attached to a non-root vertex `v` in `W`. -/
noncomputable def wtEdgeColor {V : Type*} {k : ℕ} (W : WeightedKForest V k) (v : V)
    (hv : v ∉ W.forest.roots) : Fin k :=
  W.forest.edgeLabel (W.forest.isRootedForest.edgeEquivNonRoot.symm ⟨v, hv⟩)

/-- Definitional unfolding of `wtEdgeColor`. -/
theorem wtEdgeColor_def {V : Type*} {k : ℕ} (W : WeightedKForest V k) (v : V)
    (hv : v ∉ W.forest.roots) :
    wtEdgeColor W v hv =
      W.forest.edgeLabel (W.forest.isRootedForest.edgeEquivNonRoot.symm ⟨v, hv⟩) := by
  rfl

/-- Weighted hook length `\bar{h}(v) = ∑_{u ∈ H(v)} wt(u)` of vertex `v` in `W`. -/
noncomputable def wtHookLength {V : Type*} [Fintype V] {k : ℕ}
    (W : WeightedKForest V k) (v : V) : ℕ :=
  ∑ u ∈ W.forest.isRootedForest.hook v, W.wt u

/-- Definitional unfolding of `wtHookLength`. -/
theorem wtHookLength_def {V : Type*} [Fintype V] {k : ℕ}
    (W : WeightedKForest V k) (v : V) :
    wtHookLength W v = ∑ u ∈ W.forest.isRootedForest.hook v, W.wt u := by rfl

/-- Weighted hook length at `v` is at least `W.wt v`. -/
theorem wt_le_wtHookLength {V : Type*} [Fintype V] {k : ℕ}
    (W : WeightedKForest V k) (v : V) :
    W.wt v ≤ wtHookLength W v := by
  rw [wtHookLength_def]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (W.forest.isRootedForest.self_mem_hook v)

/-- Every weighted hook length is at least `1`. -/
theorem one_le_wtHookLength {V : Type*} [Fintype V] {k : ℕ}
    (W : WeightedKForest V k) (v : V) :
    1 ≤ wtHookLength W v :=
  (W.wt_pos v).trans (wt_le_wtHookLength W v)

/-- Recursive child formula `\bar{h}(u) = wt(u) + ∑_{v ∈ children(u)} \bar{h}(v)`. -/
theorem wtHookLength_eq_wt_add_sum_children {V : Type*} [Fintype V] {k : ℕ}
    (W : WeightedKForest V k) (u : V) :
    wtHookLength W u =
      W.wt u + ∑ v ∈ W.forest.isRootedForest.children u, wtHookLength W v := by
  classical
  rw [wtHookLength_def, W.forest.isRootedForest.hook_eq_insert_biUnion_children u,
    Finset.sum_insert (W.forest.isRootedForest.notMem_biUnion_children_hook u),
    Finset.sum_biUnion (fun v₁ hv₁ v₂ hv₂ hne ↦
      W.forest.isRootedForest.disjoint_hook_of_mem_children hv₁ hv₂ hne)]
  rfl

/-- Weighted left hook length `\bar{h}_L(u) = ∑_{v ∈ children(u), v < u} \bar{h}(v)`. -/
noncomputable def wtLeftHookLength {V : Type*} [Fintype V] [LinearOrder V] {k : ℕ}
    (W : WeightedKForest V k) (u : V) : ℕ :=
  ∑ v ∈ (W.forest.isRootedForest.children u).filter (· < u), wtHookLength W v

/-- Definitional unfolding of `wtLeftHookLength`. -/
theorem wtLeftHookLength_def {V : Type*} [Fintype V] [LinearOrder V] {k : ℕ}
    (W : WeightedKForest V k) (u : V) :
    wtLeftHookLength W u =
      ∑ v ∈ (W.forest.isRootedForest.children u).filter (· < u), wtHookLength W v := by rfl

/-- Weighted right hook length `\bar{h}_R(u) = ∑_{v ∈ children(u), u < v} \bar{h}(v)`. -/
noncomputable def wtRightHookLength {V : Type*} [Fintype V] [LinearOrder V] {k : ℕ}
    (W : WeightedKForest V k) (u : V) : ℕ :=
  ∑ v ∈ (W.forest.isRootedForest.children u).filter (u < ·), wtHookLength W v

/-- Definitional unfolding of `wtRightHookLength`. -/
theorem wtRightHookLength_def {V : Type*} [Fintype V] [LinearOrder V] {k : ℕ}
    (W : WeightedKForest V k) (u : V) :
    wtRightHookLength W u =
      ∑ v ∈ (W.forest.isRootedForest.children u).filter (u < ·), wtHookLength W v := by rfl

/-- Decomposition `\bar{h}(u) = \bar{h}_L(u) + \bar{h}_R(u) + wt(u)`. -/
theorem wtHookLength_eq_wtLeftHookLength_add_wtRightHookLength_add_wt
    {V : Type*} [Fintype V] [LinearOrder V] {k : ℕ} (W : WeightedKForest V k) (u : V) :
    wtHookLength W u = wtLeftHookLength W u + wtRightHookLength W u + W.wt u := by
  let hF := W.forest.isRootedForest
  rw [wtHookLength_eq_wt_add_sum_children W u, wtLeftHookLength_def, wtRightHookLength_def]
  have hpart : hF.children u =
      (hF.children u).filter (· < u) ∪ (hF.children u).filter (u < ·) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hv ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    rcases lt_trichotomy v u with hlt | rfl | hgt
    · exact Or.inl ⟨hv, hlt⟩
    · exact (((hF.mem_children v v).mp hv).ne rfl).elim
    · exact Or.inr ⟨hv, hgt⟩
  have hdisj : Disjoint ((hF.children u).filter (· < u)) ((hF.children u).filter (u < ·)) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      lt_asymm (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
  rw [← Finset.sum_union hdisj, ← hpart]
  omega

/-- Weighted major index `\overline{maj}(W) = ∑ u, \bar{h}_L(u)`. -/
noncomputable def wtMaj {V : Type*} [Fintype V] [LinearOrder V] {k : ℕ}
    (W : WeightedKForest V k) : ℕ :=
  ∑ u : V, wtLeftHookLength W u

/-- Definitional unfolding of `wtMaj`. -/
theorem wtMaj_def {V : Type*} [Fintype V] [LinearOrder V] {k : ℕ}
    (W : WeightedKForest V k) :
    wtMaj W = ∑ u : V, wtLeftHookLength W u := by rfl

/-- Weighted comajor index `\overline{comaj}(W) = ∑ u, \bar{h}_R(u)`. -/
noncomputable def wtComaj {V : Type*} [Fintype V] [LinearOrder V] {k : ℕ}
    (W : WeightedKForest V k) : ℕ :=
  ∑ u : V, wtRightHookLength W u

/-- Definitional unfolding of `wtComaj`. -/
theorem wtComaj_def {V : Type*} [Fintype V] [LinearOrder V] {k : ℕ}
    (W : WeightedKForest V k) :
    wtComaj W = ∑ u : V, wtRightHookLength W u := by rfl

/-- Weighted chromatic depth `\overline{chr}_k(W) = ∑_{v ∉ roots} col(v) · \bar{h}(v)`. -/
noncomputable def wtChrK {V : Type*} [Fintype V] {k : ℕ} (W : WeightedKForest V k) : ℕ := by
  classical
  exact ∑ v : {v : V // v ∉ W.forest.roots},
    (wtEdgeColor W v.1 v.2).1 * wtHookLength W v.1

/-- Definitional unfolding of `wtChrK`. -/
theorem wtChrK_def {V : Type*} [Fintype V] {k : ℕ} (W : WeightedKForest V k)
    [DecidablePred (· ∉ W.forest.roots)] :
    wtChrK W = ∑ v : {v : V // v ∉ W.forest.roots},
      (wtEdgeColor W v.1 v.2).1 * wtHookLength W v.1 := by
  unfold wtChrK; congr 2; exact Subsingleton.elim _ _

/-- Weighted chromatic codepth
`\overline{cochr}_k(W) = ∑_{v ∉ roots} (k - 1 - col(v)) · \bar{h}(v)`. -/
noncomputable def wtCochrK {V : Type*} [Fintype V] {k : ℕ} (W : WeightedKForest V k) : ℕ := by
  classical
  exact ∑ v : {v : V // v ∉ W.forest.roots},
    (k - 1 - (wtEdgeColor W v.1 v.2).1) * wtHookLength W v.1

/-- Definitional unfolding of `wtCochrK`. -/
theorem wtCochrK_def {V : Type*} [Fintype V] {k : ℕ} (W : WeightedKForest V k)
    [DecidablePred (· ∉ W.forest.roots)] :
    wtCochrK W = ∑ v : {v : V // v ∉ W.forest.roots},
      (k - 1 - (wtEdgeColor W v.1 v.2).1) * wtHookLength W v.1 := by
  unfold wtCochrK; congr 2; exact Subsingleton.elim _ _

/-- Weighted `k`-major index `\overline{maj}_k(W) = \overline{maj}(W) + \overline{chr}_k(W)`. -/
noncomputable def wtMajK {V : Type*} [Fintype V] [LinearOrder V] {k : ℕ}
    (W : WeightedKForest V k) : ℕ :=
  wtMaj W + wtChrK W

/-- Definitional unfolding of `wtMajK`. -/
theorem wtMajK_def {V : Type*} [Fintype V] [LinearOrder V] {k : ℕ}
    (W : WeightedKForest V k) :
    wtMajK W = wtMaj W + wtChrK W := by rfl

/-- Weighted `k`-comajor index
`\overline{comaj}_k(W) = \overline{comaj}(W) + \overline{cochr}_k(W)`. -/
noncomputable def wtComajK {V : Type*} [Fintype V] [LinearOrder V] {k : ℕ}
    (W : WeightedKForest V k) : ℕ :=
  wtComaj W + wtCochrK W

/-- Definitional unfolding of `wtComajK`. -/
theorem wtComajK_def {V : Type*} [Fintype V] [LinearOrder V] {k : ℕ}
    (W : WeightedKForest V k) :
    wtComajK W = wtComaj W + wtCochrK W := by rfl

/-- Equip a `RootedKForest k n` with uniform positive vertex weight `c ≥ 1`. -/
def ofConstWeight {k n : ℕ} (D : RootedKForest k n) (c : ℕ) (hc : 1 ≤ c) :
    WeightedKForest (Fin n) k where
  forest := D
  wt _ := c
  wt_pos _ := hc

/-- Definitional unfolding of `ofConstWeight`. -/
theorem ofConstWeight_def {k n : ℕ} (D : RootedKForest k n) (c : ℕ) (hc : 1 ≤ c) :
    ofConstWeight D c hc = ⟨D, fun _ ↦ c, fun _ ↦ hc⟩ := by rfl

/-- Uniform weight `c` scales all hook, chromatic, and Mahonian statistics on `D` by `c`. -/
theorem ofConstWeight_stats {k n : ℕ} (D : RootedKForest k n) (c : ℕ) (hc : 1 ≤ c) :
    (∀ v : Fin n, wtHookLength (ofConstWeight D c hc) v = c * D.isRootedForest.hookLength v) ∧
      wtMaj (ofConstWeight D c hc) = c * D.isRootedForest.maj ∧
      wtComaj (ofConstWeight D c hc) = c * D.isRootedForest.comaj ∧
      wtChrK (ofConstWeight D c hc) = c * chrK D ∧
      wtMajK (ofConstWeight D c hc) = c * majK D ∧
      wtComajK (ofConstWeight D c hc) = c * comajK D := by
  classical
  have hhook : ∀ v : Fin n,
      wtHookLength (ofConstWeight D c hc) v = c * D.isRootedForest.hookLength v := fun v ↦ by
    rw [wtHookLength_def]
    dsimp only [ofConstWeight]
    rw [Finset.sum_const, smul_eq_mul, mul_comm, SimpleGraph.IsRootedForest.hookLength_def]
  have hmaj : wtMaj (ofConstWeight D c hc) = c * D.isRootedForest.maj := by
    rw [wtMaj_def, D.isRootedForest.maj_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [wtLeftHookLength_def, D.isRootedForest.leftHookLength_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ hhook v
  have hcomaj : wtComaj (ofConstWeight D c hc) = c * D.isRootedForest.comaj := by
    rw [wtComaj_def, D.isRootedForest.comaj_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [wtRightHookLength_def, D.isRootedForest.rightHookLength_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ hhook v
  have hchr : wtChrK (ofConstWeight D c hc) = c * chrK D := by
    rw [wtChrK_def, chrK_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hhook v.1, wtEdgeColor_def, ← edgeColor_def]
    dsimp only [ofConstWeight]
    ring
  have hcochr : wtCochrK (ofConstWeight D c hc) = c * cochrK D := by
    rw [wtCochrK_def, cochrK_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hhook v.1, wtEdgeColor_def, ← edgeColor_def]
    dsimp only [ofConstWeight]
    ring
  exact ⟨hhook, hmaj, hcomaj, hchr,
    by rw [wtMajK_def, majK_def, hmaj, hchr, mul_add],
    by rw [wtComajK_def, comajK_def, hcomaj, hcochr, mul_add]⟩

/-! ### 2. Edge Collapsing on Weighted `k`-Forests (`\eqref{eq:weight}`, `\eqref{eq:wtchrk}`,
`\eqref{eq:iterate}`) -/

private noncomputable def collapseForestOfOptionParent {U : Type*} (pOpt : Option U → Option U)
    (hp0 : pOpt none = none) (hp : ∀ x : Option U, ∃ m, pOpt^[m] x = none) :
    {p : SimpleGraph U × Set U // p.1.IsRootedForest p.2} :=
  SimpleGraph.rootedForestEquivTreeOption.symm
    ⟨SimpleGraph.graphOfParentMap pOpt, SimpleGraph.isTree_graphOfParentMap hp0 hp⟩

private lemma mem_roots_collapseForest {U : Type*} {pOpt : Option U → Option U}
    {hp0 : pOpt none = none} {hp : ∀ x : Option U, ∃ m, pOpt^[m] x = none} (v : U) :
    v ∈ (collapseForestOfOptionParent pOpt hp0 hp).1.2 ↔ pOpt (some v) = none := by
  dsimp only [collapseForestOfOptionParent]
  rw [SimpleGraph.rootedForestEquivTreeOption_symm_apply_mem_roots,
    SimpleGraph.graphOfParentMap_adj]
  constructor
  · rintro ⟨_, h1 | h2⟩
    · rw [hp0] at h1; cases h1
    · exact h2
  · intro hv
    exact ⟨(Option.some_ne_none v).symm, Or.inr hv⟩

private lemma forestParent_collapseForest {U : Type*} {pOpt : Option U → Option U}
    {hp0 : pOpt none = none} {hp : ∀ x : Option U, ∃ m, pOpt^[m] x = none}
    {v w : U} (hv : pOpt (some v) = some w) :
    (collapseForestOfOptionParent pOpt hp0 hp).2.forestParent v = w := by
  let B := collapseForestOfOptionParent pOpt hp0 hp
  let T := SimpleGraph.graphOfParentMap pOpt
  have hT : T.IsTree := SimpleGraph.isTree_graphOfParentMap hp0 hp
  have hT_eq : SimpleGraph.optionTreeOfForest B.1.1 B.1.2 = T :=
    congrArg Subtype.val (SimpleGraph.rootedForestEquivTreeOption.right_inv ⟨T, hT⟩)
  have hrootParent : hT.rootParent none = pOpt := by
    have hsymm : (SimpleGraph.rootedTreeEquivParentMap (none : Option U)).symm ⟨pOpt, hp0, hp⟩ =
        ⟨T, hT⟩ := rfl
    have happ := congrArg (SimpleGraph.rootedTreeEquivParentMap (none : Option U)) hsymm
    rw [Equiv.apply_symm_apply] at happ
    exact (congrArg Subtype.val happ).symm
  have hv_not : v ∉ B.1.2 := fun h ↦ by
    rw [mem_roots_collapseForest, hv] at h
    exact Option.some_ne_none w h
  have hv_ne : v ≠ B.2.rootOf v := fun h ↦ hv_not (h ▸ B.2.rootOf_mem_roots v)
  let q := (B.2.reachable_rootOf v).exists_path_of_dist.choose
  have hq_path : q.IsPath := (B.2.reachable_rootOf v).exists_path_of_dist.choose_spec.1
  have hq_nil : ¬ q.Nil := SimpleGraph.Walk.not_nil_of_ne hv_ne
  let f : B.1.1 →g T :=
    ⟨Option.some, fun hadj ↦
      (SimpleGraph.rootedForestEquivTreeOption_symm_apply_adj _ _ _).mp hadj⟩
  let qOpt : T.Walk (some v) (some (B.2.rootOf v)) := q.map f
  have hqOpt_path : qOpt.IsPath := hq_path.map (Option.some_injective U)
  have hnone_not : none ∉ qOpt.support := by
    rw [SimpleGraph.Walk.support_map, List.mem_map]
    rintro ⟨z, _, hz⟩
    exact Option.some_ne_none z hz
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
    have haux : ∀ {a b : U} (p : B.1.1.Walk a b), ¬ p.Nil →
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

private lemma isChild_collapseForest {U : Type*} {pOpt : Option U → Option U}
    {hp0 : pOpt none = none} {hp : ∀ x : Option U, ∃ m, pOpt^[m] x = none} (u v : U) :
    (collapseForestOfOptionParent pOpt hp0 hp).2.IsChild u v ↔ pOpt (some v) = some u := by
  rw [SimpleGraph.IsRootedForest.isChild_iff]
  constructor
  · rintro ⟨hv_not, hpar⟩
    cases hpv : pOpt (some v) with
    | none => exact absurd ((mem_roots_collapseForest v).mpr hpv) hv_not
    | some w =>
      have hw := forestParent_collapseForest (hp0 := hp0) (hp := hp) hpv
      rw [← hpar, hw]
  · intro hv
    refine ⟨fun hmem ↦ ?_, forestParent_collapseForest (hp0 := hp0) (hp := hp) hv⟩
    rw [mem_roots_collapseForest, hv] at hmem
    exact Option.some_ne_none u hmem

private noncomputable def collapseParentOpt {V : Type*} {k : ℕ} (W : WeightedKForest V k)
    {x y : V} (hc : W.forest.isRootedForest.IsChild x y) :
    Option {u : V // u ≠ y} → Option {u : V // u ≠ y}
  | none => none
  | some u => by
    classical
    exact if u.1 ∈ W.forest.roots then none
      else
        let p := W.forest.isRootedForest.forestParent u.1
        if hp : p = y then some ⟨x, hc.ne⟩ else some ⟨p, hp⟩

private lemma collapseParentOpt_none {V : Type*} {k : ℕ} (W : WeightedKForest V k)
    {x y : V} (hc : W.forest.isRootedForest.IsChild x y) :
    collapseParentOpt W hc none = none := rfl

private lemma collapseParentOpt_iter {V : Type*} {k : ℕ} (W : WeightedKForest V k)
    {x y : V} (hc : W.forest.isRootedForest.IsChild x y) (z : Option {u : V // u ≠ y}) :
    ∃ m, (collapseParentOpt W hc)^[m] z = none := by
  classical
  cases z with
  | none => exact ⟨0, rfl⟩
  | some u =>
    let hF := W.forest.isRootedForest
    suffices h : ∀ d : ℕ, ∀ u : {u : V // u ≠ y},
        W.forest.graph.dist u.1 (hF.rootOf u.1) = d →
          ∃ m, (collapseParentOpt W hc)^[m] (some u) = none from
      h (W.forest.graph.dist u.1 (hF.rootOf u.1)) u rfl
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro u hd
      by_cases hu : u.1 ∈ W.forest.roots
      · exact ⟨1, by simp [collapseParentOpt, hu]⟩
      · let p := hF.forestParent u.1
        have hadj_u : W.forest.graph.Adj u.1 p := hF.adj_forestParent_of_notMem_roots hu
        have hroot_p : hF.rootOf p = hF.rootOf u.1 := (hF.rootOf_eq_of_adj hadj_u).symm
        have hdist_p : W.forest.graph.dist p (hF.rootOf u.1) + 1 = d := by
          rw [← hd]; exact hF.dist_forestParent_add_one hu
        by_cases hp : p = y
        · have hstep : collapseParentOpt W hc (some u) = some ⟨x, hc.ne⟩ := by
            simp [collapseParentOpt, hu, p, hp]
          have hdist_y : W.forest.graph.dist y (hF.rootOf y) =
              W.forest.graph.dist x (hF.rootOf x) + 1 := by
            rw [hc.rootOf_eq]; exact hc.dist_eq
          have hlt_x : W.forest.graph.dist x (hF.rootOf x) < d := by
            rw [hp] at hdist_p hroot_p
            rw [hroot_p] at hdist_y
            omega
          obtain ⟨m, hm⟩ := ih _ hlt_x ⟨x, hc.ne⟩ rfl
          exact ⟨m + 1, by rw [Function.iterate_succ_apply, hstep, hm]⟩
        · have hstep : collapseParentOpt W hc (some u) = some ⟨p, hp⟩ := by
            simp [collapseParentOpt, hu, p, hp]
          have hlt_p : W.forest.graph.dist p (hF.rootOf p) < d := by
            rw [hroot_p]; omega
          obtain ⟨m, hm⟩ := ih _ hlt_p ⟨p, hp⟩ rfl
          exact ⟨m + 1, by rw [Function.iterate_succ_apply, hstep, hm]⟩

private noncomputable def collapseEdgeLabel {V : Type*} {k : ℕ} (W : WeightedKForest V k)
    {x y : V} (hc : W.forest.isRootedForest.IsChild x y)
    (hcol_y : ∀ (v : V) (hv : W.forest.isRootedForest.IsChild y v),
      (wtEdgeColor W v hv.notMem_roots).1 + 1 < k)
    (z : {v : {u : V // u ≠ y} // v ∉ (collapseForestOfOptionParent (collapseParentOpt W hc)
      (collapseParentOpt_none W hc) (collapseParentOpt_iter W hc)).1.2}) : Fin k := by
  classical
  have hb_not : z.1.1 ∉ W.forest.roots := fun hr ↦ z.2 <| by
    rw [mem_roots_collapseForest]
    simp [collapseParentOpt, hr]
  exact if hyb : W.forest.isRootedForest.IsChild y z.1.1 then
    ⟨(wtEdgeColor W z.1.1 hyb.notMem_roots).1 + 1, hcol_y z.1.1 hyb⟩
  else
    wtEdgeColor W z.1.1 hb_not

/-- Collapse directed edge `(x, y)` (`hc : W.forest.isRootedForest.IsChild x y`) in a weighted
`k`-forest `W`: replace each child edge `(y, v)` by `(x, v)` of color `col(y, v) + 1`, add `wt(y)`
to `wt(x)`, and delete vertex `y`. -/
noncomputable def collapseEdge {V : Type*} {k : ℕ} (W : WeightedKForest V k)
    {x y : V} (hc : W.forest.isRootedForest.IsChild x y)
    (hcol_y : ∀ (v : V) (hv : W.forest.isRootedForest.IsChild y v),
      (wtEdgeColor W v hv.notMem_roots).1 + 1 < k) :
    WeightedKForest {u : V // u ≠ y} k := by
  classical
  let base := collapseForestOfOptionParent (collapseParentOpt W hc)
    (collapseParentOpt_none W hc) (collapseParentOpt_iter W hc)
  exact {
    forest := {
      graph := base.1.1
      roots := base.1.2
      isRootedForest := base.2
      edgeLabel := fun e ↦ collapseEdgeLabel W hc hcol_y (base.2.edgeEquivNonRoot e)
      rootLabel := fun _ ↦ ()
    }
    wt := fun u ↦ if u.1 = x then W.wt x + W.wt y else W.wt u.1
    wt_pos := fun u ↦ by
      split_ifs
      · have := W.wt_pos x; omega
      · exact W.wt_pos u.1
  }

/-- Vertex weight of the collapsed parent `⟨x, hc.ne⟩` equals `W.wt x + W.wt y`. -/
@[simp, grind =]
theorem collapseEdge_wt_parent {V : Type*} {k : ℕ} (W : WeightedKForest V k)
    {x y : V} (hc : W.forest.isRootedForest.IsChild x y)
    (hcol_y : ∀ (v : V) (hv : W.forest.isRootedForest.IsChild y v),
      (wtEdgeColor W v hv.notMem_roots).1 + 1 < k) :
    (collapseEdge W hc hcol_y).wt ⟨x, hc.ne⟩ = W.wt x + W.wt y := by
  classical simp [collapseEdge]

/-- Vertex weight of any surviving vertex `u` with `u.1 ≠ x` is unchanged. -/
theorem collapseEdge_wt_other {V : Type*} {k : ℕ} (W : WeightedKForest V k)
    {x y : V} (hc : W.forest.isRootedForest.IsChild x y)
    (hcol_y : ∀ (v : V) (hv : W.forest.isRootedForest.IsChild y v),
      (wtEdgeColor W v hv.notMem_roots).1 + 1 < k)
    {u : {u : V // u ≠ y}} (hux : u.1 ≠ x) :
    (collapseEdge W hc hcol_y).wt u = W.wt u.1 := by
  classical simp [collapseEdge, hux]

/-- Root characterization of `collapseEdge W hc hcol_y`. -/
@[simp, grind =]
theorem collapseEdge_mem_roots_iff {V : Type*} {k : ℕ} (W : WeightedKForest V k)
    {x y : V} (hc : W.forest.isRootedForest.IsChild x y)
    (hcol_y : ∀ (v : V) (hv : W.forest.isRootedForest.IsChild y v),
      (wtEdgeColor W v hv.notMem_roots).1 + 1 < k) (u : {u : V // u ≠ y}) :
    u ∈ (collapseEdge W hc hcol_y).forest.roots ↔ u.1 ∈ W.forest.roots := by
  classical
  change u ∈ (collapseForestOfOptionParent (collapseParentOpt W hc)
    (collapseParentOpt_none W hc) (collapseParentOpt_iter W hc)).1.2 ↔ _
  rw [mem_roots_collapseForest]
  dsimp only [collapseParentOpt]
  split_ifs with hr hp
  · exact iff_of_true rfl hr
  · exact ⟨False.elim, fun h ↦ absurd h hr⟩
  · exact ⟨False.elim, fun h ↦ absurd h hr⟩

/-- Directed child characterization of `collapseEdge W hc hcol_y`. -/
theorem collapseEdge_isChild_iff {V : Type*} {k : ℕ} (W : WeightedKForest V k)
    {x y : V} (hc : W.forest.isRootedForest.IsChild x y)
    (hcol_y : ∀ (v : V) (hv : W.forest.isRootedForest.IsChild y v),
      (wtEdgeColor W v hv.notMem_roots).1 + 1 < k)
    (a b : {u : V // u ≠ y}) :
    (collapseEdge W hc hcol_y).forest.isRootedForest.IsChild a b ↔
      W.forest.isRootedForest.IsChild a.1 b.1 ∨
        (a = ⟨x, hc.ne⟩ ∧ W.forest.isRootedForest.IsChild y b.1) := by
  classical
  change (collapseForestOfOptionParent (collapseParentOpt W hc)
    (collapseParentOpt_none W hc) (collapseParentOpt_iter W hc)).2.IsChild a b ↔ _
  rw [isChild_collapseForest]
  dsimp only [collapseParentOpt]
  split_ifs with hbr hpy
  · constructor
    · intro h; cases h
    · rintro (h | ⟨_, h⟩) <;> exact absurd hbr h.notMem_roots
  · simp only [Option.some.injEq]
    constructor
    · intro ha
      subst ha
      exact Or.inr ⟨rfl, (W.forest.isRootedForest.isChild_iff _ _).mpr ⟨hbr, hpy⟩⟩
    · rintro (hab | ⟨rfl, _⟩)
      · exact absurd (hab.forestParent_eq.symm.trans hpy) a.2
      · rfl
  · simp only [Option.some.injEq]
    constructor
    · intro hpa
      exact Or.inl ((W.forest.isRootedForest.isChild_iff _ _).mpr
        ⟨hbr, congrArg Subtype.val hpa⟩)
    · rintro (hab | ⟨_, hyb⟩)
      · exact Subtype.ext hab.forestParent_eq
      · exact absurd hyb.forestParent_eq hpy

/-- Edge color of `collapseEdge W hc hcol_y` at a promoted child `b` of `y` increments by `1`. -/
theorem collapseEdge_wtEdgeColor_of_isChild {V : Type*} {k : ℕ} (W : WeightedKForest V k)
    {x y : V} (hc : W.forest.isRootedForest.IsChild x y)
    (hcol_y : ∀ (v : V) (hv : W.forest.isRootedForest.IsChild y v),
      (wtEdgeColor W v hv.notMem_roots).1 + 1 < k)
    (b : {u : V // u ≠ y}) (hb : b ∉ (collapseEdge W hc hcol_y).forest.roots)
    (hyb : W.forest.isRootedForest.IsChild y b.1) :
    (wtEdgeColor (collapseEdge W hc hcol_y) b hb).1 =
      (wtEdgeColor W b.1 hyb.notMem_roots).1 + 1 := by
  classical
  let base := collapseForestOfOptionParent (collapseParentOpt W hc)
    (collapseParentOpt_none W hc) (collapseParentOpt_iter W hc)
  have hdef : wtEdgeColor (collapseEdge W hc hcol_y) b hb =
      collapseEdgeLabel W hc hcol_y (base.2.edgeEquivNonRoot (base.2.edgeEquivNonRoot.symm ⟨b, hb⟩))
      := wtEdgeColor_def _ b hb
  rw [hdef, Equiv.apply_symm_apply]
  dsimp only [collapseEdgeLabel]
  split_ifs with h
  · rfl
  · exact absurd hyb h

/-- Edge color of `collapseEdge W hc hcol_y` at any non-root `b` not a child of `y` is unchanged. -/
theorem collapseEdge_wtEdgeColor_of_not_isChild {V : Type*} {k : ℕ} (W : WeightedKForest V k)
    {x y : V} (hc : W.forest.isRootedForest.IsChild x y)
    (hcol_y : ∀ (v : V) (hv : W.forest.isRootedForest.IsChild y v),
      (wtEdgeColor W v hv.notMem_roots).1 + 1 < k)
    (b : {u : V // u ≠ y}) (hb : b ∉ (collapseEdge W hc hcol_y).forest.roots)
    (hny : ¬ W.forest.isRootedForest.IsChild y b.1) :
    (wtEdgeColor (collapseEdge W hc hcol_y) b hb).1 =
      (wtEdgeColor W b.1 (mt (collapseEdge_mem_roots_iff W hc hcol_y b).mpr hb)).1 := by
  classical
  let base := collapseForestOfOptionParent (collapseParentOpt W hc)
    (collapseParentOpt_none W hc) (collapseParentOpt_iter W hc)
  have hdef : wtEdgeColor (collapseEdge W hc hcol_y) b hb =
      collapseEdgeLabel W hc hcol_y (base.2.edgeEquivNonRoot (base.2.edgeEquivNonRoot.symm ⟨b, hb⟩))
      := wtEdgeColor_def _ b hb
  rw [hdef, Equiv.apply_symm_apply]
  dsimp only [collapseEdgeLabel]
  split_ifs with h
  · exact absurd h hny
  · rfl

/-- Collapsing `(x, y)` preserves `wtHookLength` at every surviving vertex `u ≠ y`
(including `u = x`, whose weight absorbs `wt(y)`). -/
theorem wtHookLength_collapseEdge {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (W : WeightedKForest V k) {x y : V} (hc : W.forest.isRootedForest.IsChild x y)
    (hcol_y : ∀ (v : V) (hv : W.forest.isRootedForest.IsChild y v),
      (wtEdgeColor W v hv.notMem_roots).1 + 1 < k)
    (u : {u : V // u ≠ y}) :
    wtHookLength (collapseEdge W hc hcol_y) u = wtHookLength W u.1 := by
  classical
  let W' := collapseEdge W hc hcol_y
  let hF := W.forest.isRootedForest
  let hF' := W'.forest.isRootedForest
  suffices h : ∀ d : ℕ, ∀ u : {u : V // u ≠ y}, hF'.hookLength u = d →
      wtHookLength W' u = wtHookLength W u.1 from
    h (hF'.hookLength u) u rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro u hd
    have hchild_lt : ∀ v ∈ hF'.children u, hF'.hookLength v < d := fun v hv ↦ by
      have hsum := hF'.hookLength_eq_one_add_sum_children u
      have hle : hF'.hookLength v ≤ ∑ w ∈ hF'.children u, hF'.hookLength w :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hv
      omega
    have hih : ∀ v ∈ hF'.children u, wtHookLength W' v = wtHookLength W v.1 :=
      fun v hv ↦ ih _ (hchild_lt v hv) v rfl
    rw [wtHookLength_eq_wt_add_sum_children W' u, Finset.sum_congr rfl hih]
    by_cases hux : u = ⟨x, hc.ne⟩
    · subst hux
      rw [collapseEdge_wt_parent]
      let A := (hF.children x).erase y
      let B := hF.children y
      have hy_mem : y ∈ hF.children x := (hF.mem_children x y).mpr hc
      have hAB_not_y : ∀ w ∈ A ∪ B, w ≠ y := by
        intro w hw
        rcases Finset.mem_union.mp hw with hwA | hwB
        · exact (Finset.mem_erase.mp hwA).1
        · exact ((hF.mem_children y w).mp hwB).ne.symm
      have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun w hwA hwB ↦ by
        have hcx : hF.IsChild x w := (hF.mem_children x w).mp (Finset.mem_erase.mp hwA).2
        have hcy : hF.IsChild y w := (hF.mem_children y w).mp hwB
        exact hc.ne (hcx.forestParent_eq.symm.trans hcy.forestParent_eq)
      have hbij : ∑ v ∈ hF'.children ⟨x, hc.ne⟩, wtHookLength W v.1 =
          ∑ w ∈ A ∪ B, wtHookLength W w := by
        refine Finset.sum_bij (fun v _ ↦ v.1)
          (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun w hw ↦ ⟨⟨w, hAB_not_y w hw⟩, ?_, rfl⟩) (fun _ _ ↦ rfl)
        · rw [hF'.mem_children, collapseEdge_isChild_iff] at hv
          rcases hv with hcx | ⟨_, hcy⟩
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨v.2,
              (hF.mem_children x v.1).mpr hcx⟩))
          · exact Finset.mem_union.mpr (Or.inr ((hF.mem_children y v.1).mpr hcy))
        · rw [hF'.mem_children, collapseEdge_isChild_iff]
          rcases Finset.mem_union.mp hw with hwA | hwB
          · exact Or.inl ((hF.mem_children x w).mp (Finset.mem_erase.mp hwA).2)
          · exact Or.inr ⟨rfl, (hF.mem_children y w).mp hwB⟩
      rw [hbij, Finset.sum_union hAB_disj]
      have hy_eq := wtHookLength_eq_wt_add_sum_children W y
      have hx_eq := wtHookLength_eq_wt_add_sum_children W x
      have herase := Finset.add_sum_erase (hF.children x) (wtHookLength W) hy_mem
      dsimp only [A, B]
      omega
    · have hux_val : u.1 ≠ x := fun h ↦ hux (Subtype.ext h)
      rw [collapseEdge_wt_other W hc hcol_y hux_val, wtHookLength_eq_wt_add_sum_children W u.1]
      congr 1
      refine Finset.sum_bij (fun v _ ↦ v.1)
        (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun w hw ↦ ?_) (fun _ _ ↦ rfl)
      · rw [hF'.mem_children, collapseEdge_isChild_iff] at hv
        exact (hF.mem_children u.1 v.1).mpr (hv.resolve_right fun h ↦ hux h.1)
      · have hcw : hF.IsChild u.1 w := (hF.mem_children u.1 w).mp hw
        have hwy : w ≠ y := fun h ↦ by
          subst h; exact hux_val (hcw.forestParent_eq.symm.trans hc.forestParent_eq)
        exact ⟨⟨w, hwy⟩, (hF'.mem_children u ⟨w, hwy⟩).mpr
          ((collapseEdge_isChild_iff W hc hcol_y u ⟨w, hwy⟩).mpr (Or.inl hcw)), rfl⟩

/-- Under Condition (A) (`y < x` and no vertex strictly between `y` and `x`), collapsing `(x, y)`
decreases `wtMaj` by `wtHookLength W y` (`\eqref{eq:weight}`, first identity). -/
theorem wtMaj_collapseEdge {V : Type*} [Fintype V] [LinearOrder V] {k : ℕ}
    (W : WeightedKForest V k) {x y : V} (hc : W.forest.isRootedForest.IsChild x y)
    (hyx : y < x) (hconsec : ∀ z : V, ¬ (y < z ∧ z < x))
    (hcol_y : ∀ (v : V) (hv : W.forest.isRootedForest.IsChild y v),
      (wtEdgeColor W v hv.notMem_roots).1 + 1 < k) :
    wtMaj (collapseEdge W hc hcol_y) + wtHookLength W y = wtMaj W ∧
      wtMaj (collapseEdge W hc hcol_y) = wtMaj W - wtHookLength W y := by
  let W' := collapseEdge W hc hcol_y
  let hF := W.forest.isRootedForest
  let hF' := W'.forest.isRootedForest
  let x' : {u : V // u ≠ y} := ⟨x, hc.ne⟩
  have hother : ∀ u : {u : V // u ≠ y}, u ≠ x' →
      wtLeftHookLength W' u = wtLeftHookLength W u.1 := fun u hux ↦ by
    have hux_val : u.1 ≠ x := fun h ↦ hux (Subtype.ext h)
    rw [wtLeftHookLength_def, wtLeftHookLength_def]
    refine Finset.sum_bij (fun v _ ↦ v.1)
      (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun w hw ↦ ?_) (fun v _ ↦ wtHookLength_collapseEdge W hc hcol_y v)
    · obtain ⟨hcv, hlt⟩ := Finset.mem_filter.mp hv
      rw [hF'.mem_children, collapseEdge_isChild_iff] at hcv
      exact Finset.mem_filter.mpr
        ⟨(hF.mem_children u.1 v.1).mpr (hcv.resolve_right fun h ↦ hux h.1), hlt⟩
    · obtain ⟨hcw, hlt⟩ := Finset.mem_filter.mp hw
      have hcw' := (hF.mem_children u.1 w).mp hcw
      have hwy : w ≠ y := fun h ↦ by
        subst h; exact hux_val (hcw'.forestParent_eq.symm.trans hc.forestParent_eq)
      refine ⟨⟨w, hwy⟩, Finset.mem_filter.mpr ⟨(hF'.mem_children u ⟨w, hwy⟩).mpr
        ((collapseEdge_isChild_iff W hc hcol_y u ⟨w, hwy⟩).mpr (Or.inl hcw')), hlt⟩, rfl⟩
  have hx' : wtLeftHookLength W' x' + wtHookLength W y =
      wtLeftHookLength W x + wtLeftHookLength W y := by
    rw [wtLeftHookLength_def, wtLeftHookLength_def, wtLeftHookLength_def]
    let Lx := ((hF.children x).filter (· < x)).erase y
    let Ly := (hF.children y).filter (· < y)
    have hy_Lx : y ∈ (hF.children x).filter (· < x) :=
      Finset.mem_filter.mpr ⟨(hF.mem_children x y).mpr hc, hyx⟩
    have hdisj : Disjoint Lx Ly := Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by
      have h1 := (hF.mem_children x w).mp (Finset.mem_filter.mp (Finset.mem_erase.mp hw1).2).1
      have h2 := (hF.mem_children y w).mp (Finset.mem_filter.mp hw2).1
      exact hc.ne (h1.forestParent_eq.symm.trans h2.forestParent_eq)
    have hnot_y : ∀ w ∈ Lx ∪ Ly, w ≠ y := fun w hw ↦ by
      rcases Finset.mem_union.mp hw with hw1 | hw2
      · exact (Finset.mem_erase.mp hw1).1
      · exact ((hF.mem_children y w).mp (Finset.mem_filter.mp hw2).1).ne.symm
    have hbij : ∑ v ∈ (hF'.children x').filter (· < x'), wtHookLength W' v =
        ∑ w ∈ Lx ∪ Ly, wtHookLength W w := by
      refine Finset.sum_bij (fun v _ ↦ v.1)
        (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun w hw ↦ ⟨⟨w, hnot_y w hw⟩, ?_, rfl⟩)
        (fun v _ ↦ wtHookLength_collapseEdge W hc hcol_y v)
      · obtain ⟨hcv, hlt⟩ := Finset.mem_filter.mp hv
        rw [hF'.mem_children, collapseEdge_isChild_iff] at hcv
        rcases hcv with hcx | ⟨_, hcy⟩
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr
            ⟨v.2, Finset.mem_filter.mpr ⟨(hF.mem_children x v.1).mpr hcx, hlt⟩⟩))
        · have hvlt_y : v.1 < y := by
            by_contra hge
            exact hconsec v.1 ⟨lt_of_le_of_ne (not_lt.mp hge) v.2.symm, hlt⟩
          exact Finset.mem_union.mpr (Or.inr
            (Finset.mem_filter.mpr ⟨(hF.mem_children y v.1).mpr hcy, hvlt_y⟩))
      · rcases Finset.mem_union.mp hw with hw1 | hw2
        · obtain ⟨hwy, hfilt⟩ := Finset.mem_erase.mp hw1
          obtain ⟨hcw, hlt⟩ := Finset.mem_filter.mp hfilt
          exact Finset.mem_filter.mpr ⟨(hF'.mem_children x' ⟨w, hwy⟩).mpr
            ((collapseEdge_isChild_iff W hc hcol_y x' ⟨w, hwy⟩).mpr
              (Or.inl ((hF.mem_children x w).mp hcw))), hlt⟩
        · obtain ⟨hcw, hlt⟩ := Finset.mem_filter.mp hw2
          exact Finset.mem_filter.mpr ⟨(hF'.mem_children x' ⟨w, hnot_y w hw⟩).mpr
            ((collapseEdge_isChild_iff W hc hcol_y x' ⟨w, hnot_y w hw⟩).mpr
              (Or.inr ⟨rfl, (hF.mem_children y w).mp hcw⟩)),
            show w < x from lt_trans hlt hyx⟩
    rw [hbij, Finset.sum_union hdisj]
    have herase := Finset.add_sum_erase ((hF.children x).filter (· < x)) (wtHookLength W) hy_Lx
    dsimp only [Lx, Ly]
    omega
  have hsum : wtMaj W' + wtHookLength W y = wtMaj W := by
    rw [wtMaj_def, wtMaj_def]
    have hsplit_W' := Finset.add_sum_erase Finset.univ (wtLeftHookLength W') (Finset.mem_univ x')
    have hsplit_W1 := Finset.add_sum_erase Finset.univ (wtLeftHookLength W) (Finset.mem_univ y)
    have hsplit_W2 := Finset.add_sum_erase (Finset.univ.erase y) (wtLeftHookLength W)
      (Finset.mem_erase.mpr ⟨hc.ne, Finset.mem_univ x⟩)
    have hrest : ∑ u ∈ (Finset.univ : Finset {u : V // u ≠ y}).erase x', wtLeftHookLength W' u =
        ∑ w ∈ (Finset.univ.erase y).erase x, wtLeftHookLength W w := by
      refine Finset.sum_bij (fun u _ ↦ u.1)
        (fun u hu ↦ Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hu).1 (Subtype.ext h),
          Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun w hw ↦ ⟨⟨w, (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1⟩,
          Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hw).1 (congrArg Subtype.val h),
            Finset.mem_univ _⟩, rfl⟩)
        (fun u hu ↦ hother u (Finset.mem_erase.mp hu).1)
    rw [← hsplit_W', ← hsplit_W1, ← hsplit_W2, hrest]
    omega
  exact ⟨hsum, Nat.eq_sub_of_add_eq hsum⟩

/-- Under Condition (A) (`y < x` and no vertex strictly between `y` and `x`), collapsing `(x, y)`
preserves `wtComaj` (`\eqref{eq:weight}`, second identity). -/
theorem wtComaj_collapseEdge {V : Type*} [Fintype V] [LinearOrder V] {k : ℕ}
    (W : WeightedKForest V k) {x y : V} (hc : W.forest.isRootedForest.IsChild x y)
    (hyx : y < x) (hconsec : ∀ z : V, ¬ (y < z ∧ z < x))
    (hcol_y : ∀ (v : V) (hv : W.forest.isRootedForest.IsChild y v),
      (wtEdgeColor W v hv.notMem_roots).1 + 1 < k) :
    wtComaj (collapseEdge W hc hcol_y) = wtComaj W := by
  let W' := collapseEdge W hc hcol_y
  let hF := W.forest.isRootedForest
  let hF' := W'.forest.isRootedForest
  let x' : {u : V // u ≠ y} := ⟨x, hc.ne⟩
  have hother : ∀ u : {u : V // u ≠ y}, u ≠ x' →
      wtRightHookLength W' u = wtRightHookLength W u.1 := fun u hux ↦ by
    have hux_val : u.1 ≠ x := fun h ↦ hux (Subtype.ext h)
    rw [wtRightHookLength_def, wtRightHookLength_def]
    refine Finset.sum_bij (fun v _ ↦ v.1)
      (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun w hw ↦ ?_) (fun v _ ↦ wtHookLength_collapseEdge W hc hcol_y v)
    · obtain ⟨hcv, hgt⟩ := Finset.mem_filter.mp hv
      rw [hF'.mem_children, collapseEdge_isChild_iff] at hcv
      exact Finset.mem_filter.mpr
        ⟨(hF.mem_children u.1 v.1).mpr (hcv.resolve_right fun h ↦ hux h.1), hgt⟩
    · obtain ⟨hcw, hgt⟩ := Finset.mem_filter.mp hw
      have hcw' := (hF.mem_children u.1 w).mp hcw
      have hwy : w ≠ y := fun h ↦ by
        subst h; exact hux_val (hcw'.forestParent_eq.symm.trans hc.forestParent_eq)
      refine ⟨⟨w, hwy⟩, Finset.mem_filter.mpr ⟨(hF'.mem_children u ⟨w, hwy⟩).mpr
        ((collapseEdge_isChild_iff W hc hcol_y u ⟨w, hwy⟩).mpr (Or.inl hcw')), hgt⟩, rfl⟩
  have hx' : wtRightHookLength W' x' = wtRightHookLength W x + wtRightHookLength W y := by
    rw [wtRightHookLength_def, wtRightHookLength_def, wtRightHookLength_def]
    let Rx := (hF.children x).filter (x < ·)
    let Ry := (hF.children y).filter (y < ·)
    have hdisj : Disjoint Rx Ry := Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by
      have h1 := (hF.mem_children x w).mp (Finset.mem_filter.mp hw1).1
      have h2 := (hF.mem_children y w).mp (Finset.mem_filter.mp hw2).1
      exact hc.ne (h1.forestParent_eq.symm.trans h2.forestParent_eq)
    have hnot_y : ∀ w ∈ Rx ∪ Ry, w ≠ y := fun w hw ↦ by
      rcases Finset.mem_union.mp hw with hw1 | hw2
      · exact fun h ↦ lt_asymm hyx (h ▸ (Finset.mem_filter.mp hw1).2)
      · exact (ne_of_gt (Finset.mem_filter.mp hw2).2)
    have hbij : ∑ v ∈ (hF'.children x').filter (x' < ·), wtHookLength W' v =
        ∑ w ∈ Rx ∪ Ry, wtHookLength W w := by
      refine Finset.sum_bij (fun v _ ↦ v.1)
        (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun w hw ↦ ⟨⟨w, hnot_y w hw⟩, ?_, rfl⟩)
        (fun v _ ↦ wtHookLength_collapseEdge W hc hcol_y v)
      · obtain ⟨hcv, hgt⟩ := Finset.mem_filter.mp hv
        rw [hF'.mem_children, collapseEdge_isChild_iff] at hcv
        rcases hcv with hcx | ⟨_, hcy⟩
        · exact Finset.mem_union.mpr
            (Or.inl (Finset.mem_filter.mpr ⟨(hF.mem_children x v.1).mpr hcx, hgt⟩))
        · exact Finset.mem_union.mpr
            (Or.inr (Finset.mem_filter.mpr ⟨(hF.mem_children y v.1).mpr hcy, lt_trans hyx hgt⟩))
      · rcases Finset.mem_union.mp hw with hw1 | hw2
        · obtain ⟨hcw, hgt⟩ := Finset.mem_filter.mp hw1
          exact Finset.mem_filter.mpr ⟨(hF'.mem_children x' ⟨w, hnot_y w hw⟩).mpr
            ((collapseEdge_isChild_iff W hc hcol_y x' ⟨w, hnot_y w hw⟩).mpr
              (Or.inl ((hF.mem_children x w).mp hcw))), hgt⟩
        · obtain ⟨hcw, hgt⟩ := Finset.mem_filter.mp hw2
          have hcy : hF.IsChild y w := (hF.mem_children y w).mp hcw
          have hwx : w ≠ x := fun h ↦ by
            subst h; exact hc.ne (hc.isAncestor.antisymm hcy.isAncestor)
          have hgt_x : x < w := by
            by_contra hle
            exact hconsec w ⟨hgt, lt_of_le_of_ne (not_lt.mp hle) hwx⟩
          exact Finset.mem_filter.mpr ⟨(hF'.mem_children x' ⟨w, hnot_y w hw⟩).mpr
            ((collapseEdge_isChild_iff W hc hcol_y x' ⟨w, hnot_y w hw⟩).mpr
              (Or.inr ⟨rfl, hcy⟩)), hgt_x⟩
    rw [hbij, Finset.sum_union hdisj]
  rw [wtComaj_def, wtComaj_def]
  have hsplit_W' := Finset.add_sum_erase Finset.univ (wtRightHookLength W') (Finset.mem_univ x')
  have hsplit_W1 := Finset.add_sum_erase Finset.univ (wtRightHookLength W) (Finset.mem_univ y)
  have hsplit_W2 := Finset.add_sum_erase (Finset.univ.erase y) (wtRightHookLength W)
    (Finset.mem_erase.mpr ⟨hc.ne, Finset.mem_univ x⟩)
  have hrest : ∑ u ∈ (Finset.univ : Finset {u : V // u ≠ y}).erase x', wtRightHookLength W' u =
      ∑ w ∈ (Finset.univ.erase y).erase x, wtRightHookLength W w := by
    refine Finset.sum_bij (fun u _ ↦ u.1)
      (fun u hu ↦ Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hu).1 (Subtype.ext h),
        Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun w hw ↦ ⟨⟨w, (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1⟩,
        Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hw).1 (congrArg Subtype.val h),
          Finset.mem_univ _⟩, rfl⟩)
      (fun u hu ↦ hother u (Finset.mem_erase.mp hu).1)
  have hsum : wtComaj W' = wtComaj W := by
    rw [wtComaj_def, wtComaj_def, ← hsplit_W', ← hsplit_W1, ← hsplit_W2, hrest]
    omega
  exact hsum

/-- Under Condition (B) (`col(x, y) = 0`), collapsing `(x, y)` changes `wtChrK` by
`+ wtHookLength W y - W.wt y` (`\eqref{eq:wtchrk}`). -/
theorem wtChrK_collapseEdge {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (W : WeightedKForest V k) {x y : V} (hc : W.forest.isRootedForest.IsChild x y)
    (hcol_xy : (wtEdgeColor W y hc.notMem_roots).1 = 0)
    (hcol_y : ∀ (v : V) (hv : W.forest.isRootedForest.IsChild y v),
      (wtEdgeColor W v hv.notMem_roots).1 + 1 < k) :
    wtChrK (collapseEdge W hc hcol_y) + W.wt y = wtChrK W + wtHookLength W y ∧
      wtChrK (collapseEdge W hc hcol_y) = wtChrK W + wtHookLength W y - W.wt y := by
  classical
  let W' := collapseEdge W hc hcol_y
  let hF := W.forest.isRootedForest
  have hchr_W' : wtChrK W' =
      ∑ v : {v : V // v ∉ W.forest.roots ∧ v ≠ y},
        (wtEdgeColor W v.1 v.2.1).1 * wtHookLength W v.1 +
      ∑ w ∈ hF.children y, wtHookLength W w := by
    rw [wtChrK_def]
    let e : {b : {u : V // u ≠ y} // b ∉ W'.forest.roots} ≃
        {v : V // v ∉ W.forest.roots ∧ v ≠ y} :=
      { toFun := fun b ↦ ⟨b.1.1, mt (collapseEdge_mem_roots_iff W hc hcol_y b.1).mpr b.2, b.1.2⟩
        invFun := fun v ↦ ⟨⟨v.1, v.2.2⟩,
          mt (collapseEdge_mem_roots_iff W hc hcol_y ⟨v.1, v.2.2⟩).mp v.2.1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Equiv.sum_comp e.symm]
    have hterm : ∀ v : {v : V // v ∉ W.forest.roots ∧ v ≠ y},
        (wtEdgeColor W' (e.symm v).1 (e.symm v).2).1 * wtHookLength W' (e.symm v).1 =
          (wtEdgeColor W v.1 v.2.1).1 * wtHookLength W v.1 +
            if hF.IsChild y v.1 then wtHookLength W v.1 else 0 := fun v ↦ by
      rw [wtHookLength_collapseEdge W hc hcol_y (e.symm v).1]
      by_cases hyb : hF.IsChild y v.1
      · have hc_col := collapseEdge_wtEdgeColor_of_isChild W hc hcol_y (e.symm v).1 (e.symm v).2 hyb
        rw [hc_col, ite_eq_left_iff.mpr fun h ↦ absurd hyb h]
        dsimp only [e, Equiv.coe_fn_symm_mk]
        rw [Nat.add_mul, one_mul]
      · have hc_col := collapseEdge_wtEdgeColor_of_not_isChild W hc hcol_y (e.symm v).1
          (e.symm v).2 hyb
        rw [hc_col, ite_eq_right_iff.mpr fun h ↦ absurd h hyb, add_zero]
        rfl
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun v _ ↦ v.1)
      (fun v hv ↦ (hF.mem_children y v.1).mpr (Finset.mem_filter.mp hv).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun w hw ↦ ?_) (fun _ _ ↦ rfl)
    have hcw : hF.IsChild y w := (hF.mem_children y w).mp hw
    exact ⟨⟨w, hcw.notMem_roots, hcw.ne.symm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcw⟩, rfl⟩
  have hchr_W : wtChrK W =
      ∑ v : {v : V // v ∉ W.forest.roots ∧ v ≠ y},
        (wtEdgeColor W v.1 v.2.1).1 * wtHookLength W v.1 := by
    rw [wtChrK_def]
    let ySub : {v : V // v ∉ W.forest.roots} := ⟨y, hc.notMem_roots⟩
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun v : {v : V // v ∉ W.forest.roots} ↦
        (wtEdgeColor W v.1 v.2).1 * wtHookLength W v.1)
      (Finset.mem_univ ySub)
    have hy0 : (wtEdgeColor W ySub.1 ySub.2).1 * wtHookLength W ySub.1 = 0 := by
      dsimp only [ySub]; rw [hcol_xy, zero_mul]
    rw [hy0, zero_add] at hsplit
    rw [← hsplit]
    refine Finset.sum_bij
      (fun v hv ↦ ⟨v.1, v.2, fun h ↦ (Finset.mem_erase.mp hv).1 (Subtype.ext h)⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦
        Subtype.ext (congrArg (fun z : {v : V // v ∉ W.forest.roots ∧ v ≠ y} ↦ z.1) h))
      (fun v _ ↦ ⟨⟨v.1, v.2.1⟩, Finset.mem_erase.mpr
        ⟨fun h ↦ v.2.2 (congrArg Subtype.val h), Finset.mem_univ _⟩,
        Subtype.ext rfl⟩)
      (fun _ _ ↦ rfl)
  have hy_hook := wtHookLength_eq_wt_add_sum_children W y
  have h1 : wtChrK W' + W.wt y = wtChrK W + wtHookLength W y := by omega
  exact ⟨h1, Nat.eq_sub_of_add_eq h1⟩

/-- Under Conditions (A) and (B), collapsing `(x, y)` decreases `wtMajK` by `W.wt y`
(`\eqref{eq:iterate}`). -/
theorem wtMajK_collapseEdge {V : Type*} [Fintype V] [LinearOrder V] {k : ℕ}
    (W : WeightedKForest V k) {x y : V} (hc : W.forest.isRootedForest.IsChild x y)
    (hyx : y < x) (hconsec : ∀ z : V, ¬ (y < z ∧ z < x))
    (hcol_xy : (wtEdgeColor W y hc.notMem_roots).1 = 0)
    (hcol_y : ∀ (v : V) (hv : W.forest.isRootedForest.IsChild y v),
      (wtEdgeColor W v hv.notMem_roots).1 + 1 < k) :
    wtMajK (collapseEdge W hc hcol_y) + W.wt y = wtMajK W ∧
      wtMajK (collapseEdge W hc hcol_y) = wtMajK W - W.wt y := by
  have hmaj := (wtMaj_collapseEdge W hc hyx hconsec hcol_y).1
  have hchr := (wtChrK_collapseEdge W hc hcol_xy hcol_y).1
  have h1 : wtMajK (collapseEdge W hc hcol_y) + W.wt y = wtMajK W := by
    rw [wtMajK_def, wtMajK_def]; omega
  exact ⟨h1, Nat.eq_sub_of_add_eq h1⟩

/-! ### 3. Join Mahonian Identities: Lemma 3.3 and
`\eqref{eq:hatforestanal}` -/

private lemma comaj_eq_sum_nonroot {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} {roots : Set V} [DecidablePred (· ∈ roots)]
    (hG : G.IsRootedForest roots) :
    hG.comaj = ∑ v ∈ Finset.univ.filter (fun v : V ↦ v ∉ roots ∧ hG.forestParent v < v),
      hG.hookLength v := by
  rw [hG.comaj_def]
  simp_rw [hG.rightHookLength_def]
  rw [← Finset.sum_biUnion]
  · congr 1; ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, hG.mem_children,
      hG.isChild_iff]
    exact ⟨fun ⟨u, ⟨hv, hpu⟩, huv⟩ ↦ ⟨hv, hpu ▸ huv⟩, fun ⟨hv, hlt⟩ ↦ ⟨hG.forestParent v,
      ⟨hv, rfl⟩, hlt⟩⟩
  · intro u₁ _ u₂ _ hne
    exact Finset.disjoint_left.mpr fun v h₁ h₂ ↦ hne
      (((hG.mem_children u₁ v).mp (Finset.mem_filter.mp h₁).1).forestParent_eq.symm.trans
        ((hG.mem_children u₂ v).mp (Finset.mem_filter.mp h₂).1).forestParent_eq)

private lemma maj_eq_sum_nonroot {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} {roots : Set V} [DecidablePred (· ∈ roots)]
    (hG : G.IsRootedForest roots) :
    hG.maj = ∑ v ∈ Finset.univ.filter (fun v : V ↦ v ∉ roots ∧ v < hG.forestParent v),
      hG.hookLength v := by
  rw [hG.maj_def]
  simp_rw [hG.leftHookLength_def]
  rw [← Finset.sum_biUnion]
  · congr 1; ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, hG.mem_children,
      hG.isChild_iff]
    exact ⟨fun ⟨u, ⟨hv, hpu⟩, hvu⟩ ↦ ⟨hv, hpu ▸ hvu⟩, fun ⟨hv, hlt⟩ ↦ ⟨hG.forestParent v,
      ⟨hv, rfl⟩, hlt⟩⟩
  · intro u₁ _ u₂ _ hne
    exact Finset.disjoint_left.mpr fun v h₁ h₂ ↦ hne
      (((hG.mem_children u₁ v).mp (Finset.mem_filter.mp h₁).1).forestParent_eq.symm.trans
        ((hG.mem_children u₂ v).mp (Finset.mem_filter.mp h₂).1).forestParent_eq)

private lemma sum_fin_val (k : ℕ) : ∑ s : Fin k, s.1 = Nat.choose k 2 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Nat.choose_succ_succ m 1, Nat.choose_one_right]
    simp only [Fin.val_castSucc, Fin.val_last, ih, add_comm]

private lemma sum_fin_rev_val {k : ℕ} (_hk : 1 ≤ k) :
    ∑ s : Fin k, (k - 1 - s.1) = Nat.choose k 2 := by
  have heq : ∑ s : Fin k, (k - 1 - s.1) = ∑ s : Fin k, (Fin.revPerm s).1 :=
    Finset.sum_congr rfl fun s _ ↦ by
      change k - 1 - s.1 = (Fin.rev s).1
      rw [Fin.val_rev]; omega
  rw [heq, Equiv.sum_comp Fin.revPerm (fun s : Fin k ↦ s.1), sum_fin_val]

/-- **Lemma 3.3 (comajor part)**: For `1 ≤ k` and `F : RStar k n`,
`comaj(F) = k · comaj(join(F))`. -/
theorem comaj_joinRStar {k n : ℕ} (hk : 1 ≤ k) (F : RStar k n) :
    F.1.2.comaj = k * (joinRStar hk F).isRootedForest.comaj := by
  classical
  let D := joinRStar hk F
  let topK : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  rw [comaj_eq_sum_nonroot F.1.2, comaj_eq_sum_nonroot D.isRootedForest, Finset.mul_sum]
  refine (Finset.sum_bij (fun r _ ↦ blockVertex k n (toLex (r, topK)))
    (fun r hr ↦ ?_)
    (fun r₁ _ r₂ _ h ↦ congrArg Prod.fst (congrArg ofLex ((blockVertex k n).injective h)))
    (fun v hv ↦ ?_)
    (fun r _ ↦ (hookLength_joinRStar hk F r).symm)).symm
  · obtain ⟨_, hr_not, hlt_r⟩ := Finset.mem_filter.mp hr
    have hv_not : blockVertex k n (toLex (r, topK)) ∉ F.1.1.2 :=
      mt (joinRStar_roots hk F r).mpr hr_not
    have hpar_D := joinRStar_forestParent hk F hr_not
    let p := F.1.2.forestParent (blockVertex k n (toLex (r, topK)))
    let pr := (ofLex ((blockVertex k n).symm p)).1
    let ps := (ofLex ((blockVertex k n).symm p)).2
    have hp_eta : blockVertex k n (toLex (pr, ps)) = p := by
      change blockVertex k n (toLex (ofLex ((blockVertex k n).symm p))) = p; simp
    have hpr_eq : D.isRootedForest.forestParent r = pr := hpar_D
    rw [hpr_eq] at hlt_r
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_not, ?_⟩
    change p < blockVertex k n (toLex (r, topK))
    rw [← hp_eta]
    exact (blockVertex_lt_iff k n pr r ps topK).mpr (Or.inl hlt_r)
  · obtain ⟨_, hv_not, hlt_v⟩ := Finset.mem_filter.mp hv
    let r := (ofLex ((blockVertex k n).symm v)).1
    let s := (ofLex ((blockVertex k n).symm v)).2
    have hv_eta : blockVertex k n (toLex (r, s)) = v := by
      change blockVertex k n (toLex (ofLex ((blockVertex k n).symm v))) = v; simp
    have hs_top : s = topK := by
      by_contra hne
      have hs1 : s.1 + 1 < k := by
        have := s.2; have hne' : s.1 ≠ k - 1 := fun h ↦ hne (Fin.ext h); omega
      have hc := (isRStar_iff.mp F.2) r s.1 hs1
      have hs_eq : (⟨s.1, Nat.lt_of_succ_lt hs1⟩ : Fin k) = s := Fin.ext rfl
      rw [hs_eq, hv_eta] at hc
      rw [hc.forestParent_eq, ← hv_eta] at hlt_v
      rcases (blockVertex_lt_iff k n r r ⟨s.1 + 1, hs1⟩ s).mp hlt_v with hb | ⟨_, hb⟩
      · exact lt_irrefl r hb
      · have := Fin.lt_def.mp hb; dsimp at this; omega
    rw [hs_top] at hv_eta
    have hr_not : r ∉ D.roots := by
      rw [joinRStar_roots hk F r, hv_eta]; exact hv_not
    have hpar_D := joinRStar_forestParent hk F hr_not
    let p := F.1.2.forestParent (blockVertex k n (toLex (r, topK)))
    let pr := (ofLex ((blockVertex k n).symm p)).1
    let ps := (ofLex ((blockVertex k n).symm p)).2
    have hp_eta : blockVertex k n (toLex (pr, ps)) = p := by
      change blockVertex k n (toLex (ofLex ((blockVertex k n).symm p))) = p; simp
    have hlt_p : blockVertex k n (toLex (pr, ps)) < blockVertex k n (toLex (r, topK)) := by
      rw [hp_eta, hv_eta]
      have hp_eq : p = F.1.2.forestParent v := congrArg F.1.2.forestParent hv_eta
      rwa [hp_eq]
    have hpr_lt : pr < r := by
      rcases (blockVertex_lt_iff k n pr r ps topK).mp hlt_p with h | ⟨h, _⟩
      · exact h
      · exfalso
        have hne_pr : D.isRootedForest.forestParent r ≠ r :=
          (D.isRootedForest.adj_forestParent_of_notMem_roots hr_not).ne'
        exact hne_pr (hpar_D.trans h)
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_not, hpar_D.symm ▸ hpr_lt⟩, hv_eta⟩

private lemma dist_rStar_step {k n : ℕ} (hk : 1 ≤ k) (F : RStar k n) (j : Fin n) (s : Fin k) :
    F.1.1.1.dist (blockVertex k n (toLex (j, s)))
        (F.1.2.rootOf (blockVertex k n (toLex (j, s)))) =
      F.1.1.1.dist (blockVertex k n (toLex (j, ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)))
        (F.1.2.rootOf (blockVertex k n (toLex (j, ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)))) +
        (k - 1 - s.1) := by
  suffices h : ∀ d : ℕ, ∀ s : Fin k, k - 1 - s.1 = d →
      F.1.1.1.dist (blockVertex k n (toLex (j, s)))
          (F.1.2.rootOf (blockVertex k n (toLex (j, s)))) =
        F.1.1.1.dist (blockVertex k n (toLex (j, ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)))
          (F.1.2.rootOf (blockVertex k n (toLex (j, ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)))) + d from
    h (k - 1 - s.1) s rfl
  intro d
  induction d with
  | zero =>
    intro s hd
    have hs : s = ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ := Fin.ext (by have := s.2; dsimp; omega)
    rw [hs, add_zero]
  | succ d ih =>
    intro s hd
    have hs1 : s.1 + 1 < k := by have := s.2; omega
    have hc := (isRStar_iff.mp F.2) j s.1 hs1
    have hs_eq : (⟨s.1, Nat.lt_of_succ_lt hs1⟩ : Fin k) = s := Fin.ext rfl
    rw [hs_eq] at hc
    rw [hc.rootOf_eq, hc.dist_eq, ih ⟨s.1 + 1, hs1⟩ (by dsimp; omega), add_assoc]

/-- **Lemma 3.3 (major part)**: For `1 ≤ k` and `F : RStar k n`,
`maj(F) = n · k.choose 2 + k · maj_k(join(F))`. -/
theorem maj_joinRStar {k n : ℕ} (hk : 1 ≤ k) (F : RStar k n) :
    F.1.2.maj = n * Nat.choose k 2 + k * majK (joinRStar hk F) := by
  classical
  let D := joinRStar hk F
  let hD := D.isRootedForest
  let topV := fun r : Fin n ↦ blockVertex k n (toLex (r, ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩))
  have hdist_top : ∀ j : Fin n,
      F.1.1.1.dist (topV j) (F.1.2.rootOf (topV j)) =
        D.graph.dist j (hD.rootOf j) +
          ∑ v : {v : Fin n // v ∉ D.roots},
            if hD.IsAncestor v.1 j then (edgeColor D v.1 v.2).1 else 0 := by
    suffices h : ∀ d : ℕ, ∀ j : Fin n, D.graph.dist j (hD.rootOf j) = d →
        F.1.1.1.dist (topV j) (F.1.2.rootOf (topV j)) =
          d + ∑ v : {v : Fin n // v ∉ D.roots},
            if hD.IsAncestor v.1 j then (edgeColor D v.1 v.2).1 else 0 from
      fun j ↦ h (D.graph.dist j (hD.rootOf j)) j rfl
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro j hd
      by_cases hj : j ∈ D.roots
      · have hd0 : d = 0 := by rw [← hd, hD.rootOf_eq_of_mem_roots hj, SimpleGraph.dist_self]
        have htop_r : topV j ∈ F.1.1.2 := (joinRStar_roots hk F j).mp hj
        have hf0 : F.1.1.1.dist (topV j) (F.1.2.rootOf (topV j)) = 0 := by
          rw [F.1.2.rootOf_eq_of_mem_roots htop_r, SimpleGraph.dist_self]
        have hsum0 : (∑ v : {v : Fin n // v ∉ D.roots},
            if hD.IsAncestor v.1 j then (edgeColor D v.1 v.2).1 else 0) = 0 :=
          Finset.sum_eq_zero fun v _ ↦ by
            rw [ite_eq_right_iff]; intro hanc
            exact absurd ((hD.isAncestor_mem_roots_right_iff v.1 hj).mp hanc ▸ hj) v.2
        rw [hd0, hf0, hsum0, add_zero]
      · let p := hD.forestParent j
        have hcpj : hD.IsChild p j := (hD.isChild_iff p j).mpr ⟨hj, rfl⟩
        have hdp : D.graph.dist p (hD.rootOf p) + 1 = d := by
          rw [← hd, hcpj.rootOf_eq, hcpj.dist_eq]
        obtain ⟨i, hcF⟩ := (isChild_joinRStar_iff hk F p j).mp hcpj
        have hcol : (edgeColor D j hj).1 = k - 1 - i.1 :=
          congrArg Fin.val (edgeColor_joinRStar_eq hk F hj hcF)
        have hdist_F : F.1.1.1.dist (topV j) (F.1.2.rootOf (topV j)) =
            F.1.1.1.dist (topV p) (F.1.2.rootOf (topV p)) + (k - 1 - i.1) + 1 := by
          rw [hcF.rootOf_eq, hcF.dist_eq, dist_rStar_step hk F p i]
        have hih_p := ih (D.graph.dist p (hD.rootOf p)) (by omega) p rfl
        let jSub : {v : Fin n // v ∉ D.roots} := ⟨j, hj⟩
        have hanc_split : ∀ v : {v : Fin n // v ∉ D.roots}, v ≠ jSub →
            (hD.IsAncestor v.1 j ↔ hD.IsAncestor v.1 p) := fun v hvne ↦ by
          have hvj : v.1 ≠ j := fun h ↦ hvne (Subtype.ext h)
          rw [hD.isAncestor_iff, hD.isAncestor_iff]
          constructor
          · rintro ⟨m, hm⟩
            cases m with
            | zero => exact absurd hm.symm hvj
            | succ m => exact ⟨m, hm⟩
          · rintro ⟨m, hm⟩
            exact ⟨m + 1, hm⟩
        have hnot_j_anc_p : ¬ hD.IsAncestor j p := fun hjp ↦
          hcpj.ne (hcpj.isAncestor.antisymm hjp)
        have hsum_j := Finset.add_sum_erase Finset.univ
          (fun v : {v : Fin n // v ∉ D.roots} ↦
            if hD.IsAncestor v.1 j then (edgeColor D v.1 v.2).1 else 0)
          (Finset.mem_univ jSub)
        have hsum_p := Finset.add_sum_erase Finset.univ
          (fun v : {v : Fin n // v ∉ D.roots} ↦
            if hD.IsAncestor v.1 p then (edgeColor D v.1 v.2).1 else 0)
          (Finset.mem_univ jSub)
        have herase_eq : ∑ v ∈ Finset.univ.erase jSub,
              (if hD.IsAncestor v.1 j then (edgeColor D v.1 v.2).1 else 0) =
            ∑ v ∈ Finset.univ.erase jSub,
              (if hD.IsAncestor v.1 p then (edgeColor D v.1 v.2).1 else 0) :=
          Finset.sum_congr rfl fun v hv ↦ by
            rw [hanc_split v (Finset.mem_erase.mp hv).1]
        have hj_self : (if hD.IsAncestor jSub.1 j then (edgeColor D jSub.1 jSub.2).1 else 0) =
            (edgeColor D j hj).1 :=
          ite_eq_left_iff.mpr fun h ↦ absurd (hD.isAncestor_refl j) h
        have hj_p : (if hD.IsAncestor jSub.1 p then (edgeColor D jSub.1 jSub.2).1 else 0) = 0 :=
          ite_eq_right_iff.mpr fun h ↦ absurd h hnot_j_anc_p
        rw [hj_self] at hsum_j
        rw [hj_p, zero_add, ← herase_eq] at hsum_p
        omega
  let e : Fin n × Fin k ≃ Fin (k * n) := toLex.trans (blockVertex k n).toEquiv
  have hdepth : F.1.2.depth =
      n * Nat.choose k 2 + k * D.isRootedForest.depth + k * chrK D := by
    rw [F.1.2.depth_eq_sum_dist_rootOf, ← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hinner : ∀ j : Fin n,
        ∑ s : Fin k, F.1.1.1.dist (e (j, s)) (F.1.2.rootOf (e (j, s))) =
          Nat.choose k 2 + k * D.graph.dist j (D.isRootedForest.rootOf j) +
            k * ∑ v : {v : Fin n // v ∉ D.roots},
              if hD.IsAncestor v.1 j then (edgeColor D v.1 v.2).1 else 0 :=
      fun j ↦ by
        have hstep : ∀ s : Fin k, F.1.1.1.dist (e (j, s)) (F.1.2.rootOf (e (j, s))) =
            (D.graph.dist j (hD.rootOf j) + ∑ v : {v : Fin n // v ∉ D.roots},
              if hD.IsAncestor v.1 j then (edgeColor D v.1 v.2).1 else 0) + (k - 1 - s.1) :=
          fun s ↦ (dist_rStar_step hk F j s).trans (by rw [hdist_top j])
        simp_rw [hstep]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, sum_fin_rev_val hk]
        ring
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum, ← D.isRootedForest.depth_eq_sum_dist_rootOf,
      ← Finset.mul_sum, Finset.sum_comm]
    have hchr_eq : (∑ v : {v : Fin n // v ∉ D.roots}, ∑ j : Fin n,
          if hD.IsAncestor v.1 j then (edgeColor D v.1 v.2).1 else 0) = chrK D := by
      rw [chrK_def]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm,
        D.isRootedForest.hookLength_def]
      congr 2; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, D.isRootedForest.mem_hook]
    rw [hchr_eq]
  have hmc_F := F.1.2.maj_add_comaj_eq_depth
  have hmc_D := D.isRootedForest.maj_add_comaj_eq_depth
  have hcomaj : F.1.2.comaj = k * D.isRootedForest.comaj := comaj_joinRStar hk F
  have hmul : k * D.isRootedForest.depth =
      k * D.isRootedForest.maj + k * D.isRootedForest.comaj := by rw [← hmc_D, mul_add]
  change F.1.2.maj = n * Nat.choose k 2 + k * majK D
  rw [majK_def, mul_add]
  omega

/-- **Lemma 3.3**: Combined major and comajor identities for
`joinRStar hk F`. -/
theorem lemma_majrel {k n : ℕ} (hk : 1 ≤ k) (F : RStar k n) :
    F.1.2.maj = n * Nat.choose k 2 + k * majK (joinRStar hk F) ∧
      F.1.2.comaj = k * (joinRStar hk F).isRootedForest.comaj :=
  ⟨maj_joinRStar hk F, comaj_joinRStar hk F⟩

/-- **Upper-decomposition companion (major part)** (`\eqref{eq:hatforestanal}`): For `1 ≤ k` and
`F : RHat k n`, `maj(F) = k · maj(join(F))`. -/
theorem maj_joinRHat {k n : ℕ} (hk : 1 ≤ k) (F : RHat k n) :
    F.1.2.maj = k * (joinRHat hk F).isRootedForest.maj := by
  classical
  let D := joinRHat hk F
  let botK : Fin k := ⟨0, hk⟩
  rw [maj_eq_sum_nonroot F.1.2, maj_eq_sum_nonroot D.isRootedForest, Finset.mul_sum]
  refine (Finset.sum_bij (fun r _ ↦ blockVertex k n (toLex (r, botK)))
    (fun r hr ↦ ?_)
    (fun r₁ _ r₂ _ h ↦ congrArg Prod.fst (congrArg ofLex ((blockVertex k n).injective h)))
    (fun v hv ↦ ?_)
    (fun r _ ↦ (hookLength_joinRHat hk F r).symm)).symm
  · obtain ⟨_, hr_not, hlt_r⟩ := Finset.mem_filter.mp hr
    have hv_not : blockVertex k n (toLex (r, botK)) ∉ F.1.1.2 :=
      mt (joinRHat_roots hk F r).mpr hr_not
    have hpar_D := joinRHat_forestParent hk F hr_not
    let p := F.1.2.forestParent (blockVertex k n (toLex (r, botK)))
    let pr := (ofLex ((blockVertex k n).symm p)).1
    let ps := (ofLex ((blockVertex k n).symm p)).2
    have hp_eta : blockVertex k n (toLex (pr, ps)) = p := by
      change blockVertex k n (toLex (ofLex ((blockVertex k n).symm p))) = p; simp
    rw [hpar_D] at hlt_r
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_not, ?_⟩
    change blockVertex k n (toLex (r, botK)) < p
    rw [← hp_eta]
    exact (blockVertex_lt_iff k n r pr botK ps).mpr (Or.inl hlt_r)
  · obtain ⟨_, hv_not, hlt_v⟩ := Finset.mem_filter.mp hv
    let r := (ofLex ((blockVertex k n).symm v)).1
    let s := (ofLex ((blockVertex k n).symm v)).2
    have hv_eta : blockVertex k n (toLex (r, s)) = v := by
      change blockVertex k n (toLex (ofLex ((blockVertex k n).symm v))) = v; simp
    have hs_bot : s = botK := by
      by_contra hne
      have hs_pos : 0 < s.1 := Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h)
      have hs1 : (s.1 - 1) + 1 < k := by have := s.2; omega
      have hc := (isRHat_iff.mp F.2) r (s.1 - 1) hs1
      have hs_eq : (⟨(s.1 - 1) + 1, hs1⟩ : Fin k) = s := Fin.ext (by dsimp; omega)
      rw [hs_eq, hv_eta] at hc
      rw [hc.forestParent_eq, ← hv_eta] at hlt_v
      rcases (blockVertex_lt_iff k n r r s ⟨s.1 - 1, Nat.lt_of_succ_lt hs1⟩).mp hlt_v with
        hb | ⟨_, hb⟩
      · exact lt_irrefl r hb
      · have := Fin.lt_def.mp hb; dsimp at this; omega
    rw [hs_bot] at hv_eta
    have hr_not : r ∉ D.roots := by
      rw [joinRHat_roots hk F r, hv_eta]; exact hv_not
    have hpar_D := joinRHat_forestParent hk F hr_not
    let p := F.1.2.forestParent (blockVertex k n (toLex (r, botK)))
    let pr := (ofLex ((blockVertex k n).symm p)).1
    let ps := (ofLex ((blockVertex k n).symm p)).2
    have hp_eta : blockVertex k n (toLex (pr, ps)) = p := by
      change blockVertex k n (toLex (ofLex ((blockVertex k n).symm p))) = p; simp
    have hlt_p : blockVertex k n (toLex (r, botK)) < blockVertex k n (toLex (pr, ps)) := by
      rw [hp_eta, hv_eta]
      have hp_eq : p = F.1.2.forestParent v := congrArg F.1.2.forestParent hv_eta
      rwa [hp_eq]
    have hr_lt : r < pr := by
      rcases (blockVertex_lt_iff k n r pr botK ps).mp hlt_p with h | ⟨h, _⟩
      · exact h
      · exfalso
        have hne_pr : D.isRootedForest.forestParent r ≠ r :=
          (D.isRootedForest.adj_forestParent_of_notMem_roots hr_not).ne'
        exact hne_pr (hpar_D.trans h.symm)
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_not, hpar_D.symm ▸ hr_lt⟩, hv_eta⟩

private lemma dist_rHat_step {k n : ℕ} (hk : 1 ≤ k) (F : RHat k n) (j : Fin n) (s : Fin k) :
    F.1.1.1.dist (blockVertex k n (toLex (j, s)))
        (F.1.2.rootOf (blockVertex k n (toLex (j, s)))) =
      F.1.1.1.dist (blockVertex k n (toLex (j, ⟨0, hk⟩)))
        (F.1.2.rootOf (blockVertex k n (toLex (j, ⟨0, hk⟩)))) + s.1 := by
  suffices h : ∀ d : ℕ, ∀ s : Fin k, s.1 = d →
      F.1.1.1.dist (blockVertex k n (toLex (j, s)))
          (F.1.2.rootOf (blockVertex k n (toLex (j, s)))) =
        F.1.1.1.dist (blockVertex k n (toLex (j, ⟨0, hk⟩)))
          (F.1.2.rootOf (blockVertex k n (toLex (j, ⟨0, hk⟩)))) + d from
    h s.1 s rfl
  intro d
  induction d with
  | zero =>
    intro s hd
    have hs : s = ⟨0, hk⟩ := Fin.ext hd
    rw [hs, add_zero]
  | succ d ih =>
    intro s hd
    have hd_lt : d + 1 < k := hd ▸ s.2
    have hc := (isRHat_iff.mp F.2) j d hd_lt
    have hs_eq : (⟨d + 1, hd_lt⟩ : Fin k) = s := Fin.ext hd.symm
    rw [hs_eq] at hc
    rw [hc.rootOf_eq, hc.dist_eq, ih ⟨d, Nat.lt_of_succ_lt hd_lt⟩ rfl, add_assoc]

/-- **Upper-decomposition companion (comajor part)** (`\eqref{eq:hatforestanal}`): For `1 ≤ k` and
`F : RHat k n`, `comaj(F) = n · k.choose 2 + k · comaj_k(join(F))`. -/
theorem comaj_joinRHat {k n : ℕ} (hk : 1 ≤ k) (F : RHat k n) :
    F.1.2.comaj = n * Nat.choose k 2 + k * comajK (joinRHat hk F) := by
  classical
  let D := joinRHat hk F
  let hD := D.isRootedForest
  let botV := fun r : Fin n ↦ blockVertex k n (toLex (r, ⟨0, hk⟩))
  have hdist_bot : ∀ j : Fin n,
      F.1.1.1.dist (botV j) (F.1.2.rootOf (botV j)) =
        D.graph.dist j (hD.rootOf j) +
          ∑ v : {v : Fin n // v ∉ D.roots},
            if hD.IsAncestor v.1 j then (k - 1 - (edgeColor D v.1 v.2).1) else 0 := by
    suffices h : ∀ d : ℕ, ∀ j : Fin n, D.graph.dist j (hD.rootOf j) = d →
        F.1.1.1.dist (botV j) (F.1.2.rootOf (botV j)) =
          d + ∑ v : {v : Fin n // v ∉ D.roots},
            if hD.IsAncestor v.1 j then (k - 1 - (edgeColor D v.1 v.2).1) else 0 from
      fun j ↦ h (D.graph.dist j (hD.rootOf j)) j rfl
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro j hd
      by_cases hj : j ∈ D.roots
      · have hd0 : d = 0 := by rw [← hd, hD.rootOf_eq_of_mem_roots hj, SimpleGraph.dist_self]
        have hbot_r : botV j ∈ F.1.1.2 := (joinRHat_roots hk F j).mp hj
        have hf0 : F.1.1.1.dist (botV j) (F.1.2.rootOf (botV j)) = 0 := by
          rw [F.1.2.rootOf_eq_of_mem_roots hbot_r, SimpleGraph.dist_self]
        have hsum0 : (∑ v : {v : Fin n // v ∉ D.roots},
            if hD.IsAncestor v.1 j then (k - 1 - (edgeColor D v.1 v.2).1) else 0) = 0 :=
          Finset.sum_eq_zero fun v _ ↦ by
            rw [ite_eq_right_iff]; intro hanc
            exact absurd ((hD.isAncestor_mem_roots_right_iff v.1 hj).mp hanc ▸ hj) v.2
        rw [hd0, hf0, hsum0, add_zero]
      · let p := hD.forestParent j
        have hcpj : hD.IsChild p j := (hD.isChild_iff p j).mpr ⟨hj, rfl⟩
        have hdp : D.graph.dist p (hD.rootOf p) + 1 = d := by
          rw [← hd, hcpj.rootOf_eq, hcpj.dist_eq]
        obtain ⟨i, hcF⟩ := (isChild_joinRHat_iff hk F p j).mp hcpj
        have hcol : (edgeColor D j hj).1 = k - 1 - i.1 :=
          congrArg Fin.val (edgeColor_joinRHat_eq hk F hj hcF)
        have hcol_lt : (edgeColor D j hj).1 < k := (edgeColor D j hj).2
        have hi_val : i.1 = k - 1 - (edgeColor D j hj).1 := by have := i.2; omega
        have hdist_F : F.1.1.1.dist (botV j) (F.1.2.rootOf (botV j)) =
            F.1.1.1.dist (botV p) (F.1.2.rootOf (botV p)) + i.1 + 1 := by
          rw [hcF.rootOf_eq, hcF.dist_eq, dist_rHat_step hk F p i]
        have hih_p := ih (D.graph.dist p (hD.rootOf p)) (by omega) p rfl
        let jSub : {v : Fin n // v ∉ D.roots} := ⟨j, hj⟩
        have hanc_split : ∀ v : {v : Fin n // v ∉ D.roots}, v ≠ jSub →
            (hD.IsAncestor v.1 j ↔ hD.IsAncestor v.1 p) := fun v hvne ↦ by
          have hvj : v.1 ≠ j := fun h ↦ hvne (Subtype.ext h)
          rw [hD.isAncestor_iff, hD.isAncestor_iff]
          constructor
          · rintro ⟨m, hm⟩
            cases m with
            | zero => exact absurd hm.symm hvj
            | succ m => exact ⟨m, hm⟩
          · rintro ⟨m, hm⟩
            exact ⟨m + 1, hm⟩
        have hnot_j_anc_p : ¬ hD.IsAncestor j p := fun hjp ↦
          hcpj.ne (hcpj.isAncestor.antisymm hjp)
        have hsum_j := Finset.add_sum_erase Finset.univ
          (fun v : {v : Fin n // v ∉ D.roots} ↦
            if hD.IsAncestor v.1 j then (k - 1 - (edgeColor D v.1 v.2).1) else 0)
          (Finset.mem_univ jSub)
        have hsum_p := Finset.add_sum_erase Finset.univ
          (fun v : {v : Fin n // v ∉ D.roots} ↦
            if hD.IsAncestor v.1 p then (k - 1 - (edgeColor D v.1 v.2).1) else 0)
          (Finset.mem_univ jSub)
        have herase_eq : ∑ v ∈ Finset.univ.erase jSub,
              (if hD.IsAncestor v.1 j then (k - 1 - (edgeColor D v.1 v.2).1) else 0) =
            ∑ v ∈ Finset.univ.erase jSub,
              (if hD.IsAncestor v.1 p then (k - 1 - (edgeColor D v.1 v.2).1) else 0) :=
          Finset.sum_congr rfl fun v hv ↦ by
            rw [hanc_split v (Finset.mem_erase.mp hv).1]
        have hj_self :
            (if hD.IsAncestor jSub.1 j then (k - 1 - (edgeColor D jSub.1 jSub.2).1) else 0) =
            k - 1 - (edgeColor D j hj).1 :=
          ite_eq_left_iff.mpr fun h ↦ absurd (hD.isAncestor_refl j) h
        have hj_p :
            (if hD.IsAncestor jSub.1 p then (k - 1 - (edgeColor D jSub.1 jSub.2).1) else 0) = 0 :=
          ite_eq_right_iff.mpr fun h ↦ absurd h hnot_j_anc_p
        rw [hj_self] at hsum_j
        rw [hj_p, zero_add, ← herase_eq] at hsum_p
        omega
  let e : Fin n × Fin k ≃ Fin (k * n) := toLex.trans (blockVertex k n).toEquiv
  have hdepth : F.1.2.depth =
      n * Nat.choose k 2 + k * D.isRootedForest.depth + k * cochrK D := by
    rw [F.1.2.depth_eq_sum_dist_rootOf, ← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hinner : ∀ j : Fin n,
        ∑ s : Fin k, F.1.1.1.dist (e (j, s)) (F.1.2.rootOf (e (j, s))) =
          Nat.choose k 2 + k * D.graph.dist j (D.isRootedForest.rootOf j) +
            k * ∑ v : {v : Fin n // v ∉ D.roots},
              if hD.IsAncestor v.1 j then
                (k - 1 - (edgeColor D v.1 v.2).1) else 0 :=
      fun j ↦ by
        have hstep : ∀ s : Fin k, F.1.1.1.dist (e (j, s)) (F.1.2.rootOf (e (j, s))) =
            (D.graph.dist j (hD.rootOf j) + ∑ v : {v : Fin n // v ∉ D.roots},
              if hD.IsAncestor v.1 j then (k - 1 - (edgeColor D v.1 v.2).1) else 0) + s.1 :=
          fun s ↦ (dist_rHat_step hk F j s).trans (by rw [hdist_bot j])
        simp_rw [hstep]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, sum_fin_val k]
        ring
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum, ← D.isRootedForest.depth_eq_sum_dist_rootOf,
      ← Finset.mul_sum, Finset.sum_comm]
    have hcochr_eq : (∑ v : {v : Fin n // v ∉ D.roots}, ∑ j : Fin n,
          if hD.IsAncestor v.1 j then
            (k - 1 - (edgeColor D v.1 v.2).1) else 0) = cochrK D := by
      rw [cochrK_def]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm,
        D.isRootedForest.hookLength_def]
      congr 2; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, D.isRootedForest.mem_hook]
    rw [hcochr_eq]
  have hmc_F := F.1.2.maj_add_comaj_eq_depth
  have hmc_D := D.isRootedForest.maj_add_comaj_eq_depth
  have hmaj : F.1.2.maj = k * D.isRootedForest.maj := maj_joinRHat hk F
  have hmul : k * D.isRootedForest.depth =
      k * D.isRootedForest.maj + k * D.isRootedForest.comaj := by rw [← hmc_D, mul_add]
  change F.1.2.comaj = n * Nat.choose k 2 + k * comajK D
  rw [comajK_def, mul_add]
  omega

/-- Combined upper-decomposition join Mahonian identities (`\eqref{eq:hatforestanal}`). -/
theorem lemma_majrel_hat {k n : ℕ} (hk : 1 ≤ k) (F : RHat k n) :
    F.1.2.comaj = n * Nat.choose k 2 + k * comajK (joinRHat hk F) ∧
      F.1.2.maj = k * (joinRHat hk F).isRootedForest.maj :=
  ⟨comaj_joinRHat hk F, maj_joinRHat hk F⟩

/-- Non-degenerate joint-hypothesis witness for `collapseEdge` and `wtMajK_collapseEdge` on
`Fin 3` (`k = 2`) with edge `(1, 0)` of color `0`, child `(0, 2)` of color `0`, and weights `u + 1`.
-/
theorem exists_collapseEdge_witness_fin3 :
    ∃ (W : WeightedKForest (Fin 3) 2) (x y : Fin 3)
      (hc : W.forest.isRootedForest.IsChild x y)
      (hcol_y : ∀ (v : Fin 3) (hv : W.forest.isRootedForest.IsChild y v),
        (wtEdgeColor W v hv.notMem_roots).1 + 1 < 2),
      y < x ∧ (∀ z : Fin 3, ¬ (y < z ∧ z < x)) ∧
        (wtEdgeColor W y hc.notMem_roots).1 = 0 ∧
        (∃ v : Fin 3, W.forest.isRootedForest.IsChild y v) ∧
        wtMajK (collapseEdge W hc hcol_y) + W.wt y = wtMajK W := by
  let p : Option (Fin 3) → Option (Fin 3)
    | some 0 => some 1 | some 2 => some 0 | _ => none
  have hp : ∀ z : Option (Fin 3), ∃ m, p^[m] z = none := by
    rintro (_ | ⟨_ | _ | _ | _, hz⟩)
    exacts [⟨0, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, ⟨3, rfl⟩, by omega]
  let base := collapseForestOfOptionParent p rfl hp
  let W : WeightedKForest (Fin 3) 2 :=
    ⟨⟨base.1.1, base.1.2, base.2, fun _ ↦ 0, fun _ ↦ ()⟩, (·.1 + 1), fun u ↦ Nat.succ_pos u.1⟩
  have hc : W.forest.isRootedForest.IsChild 1 0 :=
    (isChild_collapseForest (hp0 := rfl) (hp := hp) 1 0).mpr rfl
  have hc2 : W.forest.isRootedForest.IsChild 0 2 :=
    (isChild_collapseForest (hp0 := rfl) (hp := hp) 0 2).mpr rfl
  have hcol_y : ∀ (v : Fin 3) (hv : W.forest.isRootedForest.IsChild 0 v),
      (wtEdgeColor W v hv.notMem_roots).1 + 1 < 2 := fun v hv ↦ by
    rw [wtEdgeColor_def]; exact Nat.one_lt_two
  have hyx : (0 : Fin 3) < 1 := by decide
  have hconsec : ∀ z : Fin 3, ¬ ((0 : Fin 3) < z ∧ z < 1) := fun z ⟨h1, h2⟩ ↦ by omega
  exact ⟨W, 1, 0, hc, hcol_y, hyx, hconsec, rfl, ⟨2, hc2⟩,
    (wtMajK_collapseEdge W hc hyx hconsec rfl hcol_y).1⟩

end Papers.arxiv_2110_13906
