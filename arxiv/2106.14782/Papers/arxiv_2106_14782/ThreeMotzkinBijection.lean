module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Weighted unary-binary
   trees, Hex-trees, marked ordered trees, and related structures", arXiv:2106.14782 (v2),
   https://arxiv.org/abs/2106.14782. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatticePath.Motzkin
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Papers.arxiv_2106_14782.MultiEdgeTrees

import Mathlib.Tactic.LinearCombination

/-!
# Three-Coloured Motzkin Paths and the Multi-Edge Tree Bijection

Formalization of `c`-coloured Motzkin paths, their generating series, and the reversible 3-stage
combinatorial bijection between multi-edge plane trees and `3`-coloured Motzkin paths from
Section 6 ("A bijection between multi-edge trees and 3-coloured Motzkin paths", lines 942–1401)
of Helmut Prodinger, *"Weighted unary-binary trees, Hex-trees, marked ordered trees, and related
structures"* (`arXiv:2106.14782v2`, text revision August 16, 2021), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_14782.ColoredMotzkinStep`,
  `Papers.arxiv_2106_14782.ColoredMotzkinPath`,
  `Papers.arxiv_2106_14782.coloredMotzkinStepListEquiv`.
* `Papers.arxiv_2106_14782.multiEdgeTreeEquivDyckExcess`,
  `Papers.arxiv_2106_14782.dyckWordEquivTwoMotzkin`,
  `Papers.arxiv_2106_14782.twoMotzkinExcessEquivThreeMotzkin`,
  `Papers.arxiv_2106_14782.multiEdgeTreeEquivThreeMotzkin`.
* `Papers.arxiv_2106_14782.threeMotzkinCount`,
  `Papers.arxiv_2106_14782.threeMotzkinSeries`,
  `Papers.arxiv_2106_14782.threeMotzkinSeries_eq`,
  `Papers.arxiv_2106_14782.multiEdgeTreeSeries_eq_one_add_X_mul_threeMotzkinSeries`,
  `Papers.arxiv_2106_14782.multiEdgeTreeEquivThreeMotzkin_examples`.

## Source correspondence

Anchored to Section 6 of `main.tex` (lines 942–1401):
* `3`-coloured Motzkin paths and generating series $M(z)$ (lines 942–948): `ColoredMotzkinPath`,
  `threeMotzkinSeries_eq`, `two_mul_X_sq_mul_threeMotzkinSeries_eq_sub_posSqrt`,
  `multiEdgeTreeSeries_eq_one_add_X_mul_threeMotzkinSeries`.
* 3-stage reversible bijection and Table 1 examples (lines 951–1401):
  `multiEdgeTreeEquivDyckExcess`, `dyckWordEquivTwoMotzkin`, `twoMotzkinExcessEquivThreeMotzkin`,
  `multiEdgeTreeEquivThreeMotzkin`, `card_coloredMotzkinPath_three_two`,
  `multiEdgeTreeEquivThreeMotzkin_examples`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_14782

open BinaryTree Finset PowerSeries

/-! ### `c`-coloured Motzkin paths on canonical `Combinatorics.MotzkinPath` -/

/-- Elementary step of a `c`-coloured Motzkin path: up `(1, 1)`, down `(1, -1)`, or horizontal
`(1, 0)` carrying one of `c` colours in `Fin c`. -/
inductive ColoredMotzkinStep (c : ℕ) : Type
  | up : ColoredMotzkinStep c
  | down : ColoredMotzkinStep c
  | level (color : Fin c) : ColoredMotzkinStep c
  deriving DecidableEq, Repr

/-- Underlying uncoloured `Combinatorics.MotzkinStep` of a `ColoredMotzkinStep c`. -/
@[expose] def ColoredMotzkinStep.toMotzkinStep {c : ℕ} :
    ColoredMotzkinStep c → Combinatorics.MotzkinStep
  | .up => .up
  | .down => .down
  | .level _ => .level

@[simp] theorem ColoredMotzkinStep.toMotzkinStep_up {c : ℕ} :
    (ColoredMotzkinStep.up : ColoredMotzkinStep c).toMotzkinStep = .up := by rfl

@[simp] theorem ColoredMotzkinStep.toMotzkinStep_down {c : ℕ} :
    (ColoredMotzkinStep.down : ColoredMotzkinStep c).toMotzkinStep = .down := by rfl

@[simp] theorem ColoredMotzkinStep.toMotzkinStep_level {c : ℕ} (col : Fin c) :
    (ColoredMotzkinStep.level col).toMotzkinStep = .level := by rfl

/-- A `c`-coloured Motzkin path of length `n` starting and ending at height `0`, represented on
canonical `Combinatorics.MotzkinPath n 0 0` together with a `Fin c` colour on every horizontal
(`.level`) step. -/
structure ColoredMotzkinPath (c n : ℕ) : Type where
  /-- Underlying uncoloured Motzkin path of length `n` from height `0` to `0`. -/
  path : Combinatorics.MotzkinPath n 0 0
  /-- Colour assignment in `Fin c` for every horizontal (`.level`) step. -/
  levelColor : (i : Fin n) → path.step i = .level → Fin c

/-- Coloured step of `p : ColoredMotzkinPath c n` at index `i : Fin n`. -/
@[expose] def ColoredMotzkinPath.coloredStep {c n : ℕ} (p : ColoredMotzkinPath c n) (i : Fin n) :
    ColoredMotzkinStep c :=
  match hs : p.path.step i with
  | .up => .up
  | .down => .down
  | .level => .level (p.levelColor i hs)

@[simp] theorem ColoredMotzkinPath.toMotzkinStep_coloredStep {c n : ℕ}
    (p : ColoredMotzkinPath c n) (i : Fin n) :
    (p.coloredStep i).toMotzkinStep = p.path.step i := by
  unfold ColoredMotzkinPath.coloredStep
  split <;> simp_all

theorem ColoredMotzkinPath.coloredStep_of_level {c n : ℕ} (p : ColoredMotzkinPath c n)
    (i : Fin n) (hs : p.path.step i = .level) :
    p.coloredStep i = .level (p.levelColor i hs) := by
  unfold ColoredMotzkinPath.coloredStep
  split
  · next h => rw [h] at hs; nomatch hs
  · next h => rw [h] at hs; nomatch hs
  · rfl

@[ext]
theorem ColoredMotzkinPath.ext {c n : ℕ} {p₁ p₂ : ColoredMotzkinPath c n}
    (h : ∀ i : Fin n, p₁.coloredStep i = p₂.coloredStep i) : p₁ = p₂ := by
  have hstep : p₁.path.step = p₂.path.step := funext fun i ↦ by
    rw [← p₁.toMotzkinStep_coloredStep i, ← p₂.toMotzkinStep_coloredStep i, h i]
  have hpath : p₁.path = p₂.path := Combinatorics.MotzkinPath.step_injective hstep
  rcases p₁ with ⟨ω₁, col₁⟩
  rcases p₂ with ⟨ω₂, col₂⟩
  dsimp at hpath
  subst hpath
  congr 1
  funext i hs
  have hi := h i
  rw [ColoredMotzkinPath.coloredStep_of_level _ i hs,
    ColoredMotzkinPath.coloredStep_of_level _ i hs] at hi
  injection hi

instance ColoredMotzkinPath.instDecidableEq {c n : ℕ} :
    DecidableEq (ColoredMotzkinPath c n) := fun p₁ p₂ ↦
  decidable_of_iff (∀ i : Fin n, p₁.coloredStep i = p₂.coloredStep i)
    ColoredMotzkinPath.ext_iff.symm

/-- Canonical equivalence between `ColoredMotzkinPath c n` and the dependent pair of an
uncoloured `Combinatorics.MotzkinPath n 0 0` and its horizontal colour function. -/
def ColoredMotzkinPath.equivSigma (c n : ℕ) :
    ColoredMotzkinPath c n ≃
      Σ ω : Combinatorics.MotzkinPath n 0 0, ((i : Fin n) → ω.step i = .level → Fin c) where
  toFun p := ⟨p.path, p.levelColor⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv p := by cases p; rfl
  right_inv s := by cases s; rfl

instance ColoredMotzkinPath.instFintype {c n : ℕ} : Fintype (ColoredMotzkinPath c n) :=
  Fintype.ofEquiv _ (ColoredMotzkinPath.equivSigma c n).symm

/-- Height transition of a list of `ColoredMotzkinStep c` starting at height `j`, returning `none`
if the walk ever drops below `0`. -/
def coloredStepsHeight? {c : ℕ} (j : ℕ) : List (ColoredMotzkinStep c) → Option ℕ
  | [] => some j
  | s :: rest => (s.toMotzkinStep.nextHeight? j).bind fun k ↦ coloredStepsHeight? k rest

@[simp] theorem coloredStepsHeight?_nil {c : ℕ} (j : ℕ) :
    coloredStepsHeight? (c := c) j [] = some j := by rfl

@[simp] theorem coloredStepsHeight?_cons {c : ℕ} (j : ℕ) (s : ColoredMotzkinStep c)
    (rest : List (ColoredMotzkinStep c)) :
    coloredStepsHeight? j (s :: rest) =
      (s.toMotzkinStep.nextHeight? j).bind fun k ↦ coloredStepsHeight? k rest := by rfl

theorem coloredStepsHeight?_append {c : ℕ} (j : ℕ) (L₁ L₂ : List (ColoredMotzkinStep c)) :
    coloredStepsHeight? j (L₁ ++ L₂) =
      (coloredStepsHeight? j L₁).bind fun k ↦ coloredStepsHeight? k L₂ := by
  induction L₁ generalizing j with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.cons_append, coloredStepsHeight?_cons]
    cases s.toMotzkinStep.nextHeight? j <;> simp [ih]

@[simp] theorem coloredStepsHeight?_replicate_level {c : ℕ} (j m : ℕ) (col : Fin c) :
    coloredStepsHeight? j (List.replicate m (.level col)) = some j := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, ih]

private def stepHeadColor {c : ℕ} : (s : ColoredMotzkinStep c) → s.toMotzkinStep = .level → Fin c
  | .up, h => nomatch h
  | .down, h => nomatch h
  | .level col, _ => col

private def coloredStepAt {c p j l : ℕ} (ω : Combinatorics.MotzkinPath p j l)
    (col : (i : Fin p) → ω.step i = .level → Fin c) (i : Fin p) : ColoredMotzkinStep c :=
  match hs : ω.step i with
  | .up => .up | .down => .down | .level => .level (col i hs)

private lemma coloredStepsHeight?_ofFn {c p j l : ℕ} (ω : Combinatorics.MotzkinPath p j l)
    (col : (i : Fin p) → ω.step i = .level → Fin c) :
    coloredStepsHeight? j (List.ofFn (coloredStepAt ω col)) = some l := by
  induction ω with
  | nil j => rfl
  | @cons p j k l s hs tail ih =>
    rw [List.ofFn_succ]
    have h0 : (coloredStepAt (.cons s hs tail) col 0).toMotzkinStep = s := by
      unfold coloredStepAt
      simp only [Combinatorics.MotzkinPath.step_cons_zero]
      cases s <;> rfl
    rw [coloredStepsHeight?_cons, h0, hs]
    exact ih (fun i h ↦ col i.succ h)

private def buildMotzkinFromSteps {c : ℕ} :
    (L : List (ColoredMotzkinStep c)) → {j l : ℕ} → coloredStepsHeight? j L = some l →
      Σ ω : Combinatorics.MotzkinPath L.length j l,
        ((i : Fin L.length) → ω.step i = .level → Fin c)
  | [], _, _, h => Option.some.inj h ▸ ⟨.nil _, fun i ↦ i.elim0⟩
  | s :: rest, j, l, h =>
    match hs : s.toMotzkinStep.nextHeight? j with
    | none => False.elim (by rw [coloredStepsHeight?_cons, hs] at h; nomatch h)
    | some k =>
      let sub := buildMotzkinFromSteps rest (l := l) (by rwa [coloredStepsHeight?_cons, hs] at h)
      ⟨.cons s.toMotzkinStep hs sub.1,
        Fin.cases (motive := fun i ↦
          (Combinatorics.MotzkinPath.cons s.toMotzkinStep hs sub.1).step i =
            Combinatorics.MotzkinStep.level → Fin c) (stepHeadColor s) sub.2⟩

private lemma ofFn_buildMotzkinFromSteps {c : ℕ} (L : List (ColoredMotzkinStep c)) {j l : ℕ}
    (h : coloredStepsHeight? j L = some l) :
    List.ofFn (coloredStepAt (buildMotzkinFromSteps L h).1 (buildMotzkinFromSteps L h).2) = L := by
  induction L generalizing j with
  | nil => obtain rfl : j = l := Option.some.inj h; rfl
  | cons s rest ih =>
    dsimp [buildMotzkinFromSteps]; split
    · next hs => exfalso; rw [coloredStepsHeight?_cons, hs] at h; nomatch h
    · next k hs =>
      rw [List.ofFn_succ]; congr 1
      · unfold coloredStepAt
        simp only [Combinatorics.MotzkinPath.step_cons_zero]
        cases s <;> rfl
      · exact ih _

private def coloredPathToStepList {c n : ℕ} (p : ColoredMotzkinPath c n) :
    {L : List (ColoredMotzkinStep c) // L.length = n ∧ coloredStepsHeight? 0 L = some 0} :=
  ⟨List.ofFn p.coloredStep, List.length_ofFn, coloredStepsHeight?_ofFn p.path p.levelColor⟩

private lemma coloredPathToStepList_injective {c n : ℕ} :
    Function.Injective (@coloredPathToStepList c n) := by
  intro p₁ p₂ h
  have hL : List.ofFn p₁.coloredStep = List.ofFn p₂.coloredStep := congrArg Subtype.val h
  ext i; simpa using congrArg (fun L ↦ L[i.1]?) hL

private def stepListToColoredPath {c n : ℕ}
    (x : {L : List (ColoredMotzkinStep c) // L.length = n ∧ coloredStepsHeight? 0 L = some 0}) :
    ColoredMotzkinPath c n :=
  x.2.1 ▸ let built := buildMotzkinFromSteps x.1 x.2.2; ⟨built.1, built.2⟩

private lemma coloredPathToStepList_stepListToColoredPath {c n : ℕ}
    (x : {L : List (ColoredMotzkinStep c) // L.length = n ∧ coloredStepsHeight? 0 L = some 0}) :
    coloredPathToStepList (stepListToColoredPath x) = x := by
  rcases x with ⟨L, rfl, hL⟩; ext1; exact ofFn_buildMotzkinFromSteps L hL

/-- Equivalence between `ColoredMotzkinPath c n` and valid step lists of length `n` starting and
ending at height `0`. -/
def coloredMotzkinStepListEquiv (c n : ℕ) :
    ColoredMotzkinPath c n ≃
      {L : List (ColoredMotzkinStep c) // L.length = n ∧ coloredStepsHeight? 0 L = some 0} where
  toFun := coloredPathToStepList
  invFun := stepListToColoredPath
  left_inv p := coloredPathToStepList_injective
    (coloredPathToStepList_stepListToColoredPath (coloredPathToStepList p))
  right_inv := coloredPathToStepList_stepListToColoredPath

@[simp] theorem coloredMotzkinStepListEquiv_apply_val {c n : ℕ} (p : ColoredMotzkinPath c n) :
    (coloredMotzkinStepListEquiv c n p).1 = List.ofFn p.coloredStep := by rfl

/-! ### Stage 1: Pre-order excess multiplicity extraction -/

/-- Underlying unmarked skeleton binary tree obtained by ignoring edge multiplicities and applying
the rotation correspondence. -/
def MultiEdgeTree.skeleton : MultiEdgeTree → BinaryTree Unit
  | .node cs => go cs
where
  go : List (ℕ+ × MultiEdgeTree) → BinaryTree Unit
    | [] => .nil
    | (_, sub) :: rest => .node () sub.skeleton (go rest)

@[simp] theorem MultiEdgeTree.skeleton_nil : (MultiEdgeTree.node []).skeleton = .nil := by rfl

@[simp] theorem MultiEdgeTree.skeleton_cons (m : ℕ+) (sub : MultiEdgeTree)
    (rest : List (ℕ+ × MultiEdgeTree)) :
    (MultiEdgeTree.node ((m, sub) :: rest)).skeleton =
      .node () sub.skeleton (MultiEdgeTree.node rest).skeleton := by rfl

@[simp] theorem MultiEdgeTree.numNodes_skeleton (t : MultiEdgeTree) :
    t.skeleton.numNodes = t.skeletonEdges := by
  induction t using MultiEdgeTree.consRec with
  | nil => simp
  | cons m sub rest ihs ihr =>
    simp only [skeleton_cons, BinaryTree.numNodes, skeletonEdges_cons, ihs, ihr]; omega

/-- Pre-order list of excess multiplicities `m - 1` along the edges of a `MultiEdgeTree`. -/
def MultiEdgeTree.preorderExcess : MultiEdgeTree → List ℕ
  | .node cs => go cs
where
  go : List (ℕ+ × MultiEdgeTree) → List ℕ
    | [] => []
    | (m, sub) :: rest => (m.1 - 1) :: (sub.preorderExcess ++ go rest)

@[simp] theorem MultiEdgeTree.preorderExcess_nil :
    (MultiEdgeTree.node []).preorderExcess = [] := by rfl

@[simp] theorem MultiEdgeTree.preorderExcess_cons (m : ℕ+) (sub : MultiEdgeTree)
    (rest : List (ℕ+ × MultiEdgeTree)) :
    (MultiEdgeTree.node ((m, sub) :: rest)).preorderExcess =
      (m.1 - 1) :: (sub.preorderExcess ++ (MultiEdgeTree.node rest).preorderExcess) := by rfl

@[simp] theorem MultiEdgeTree.length_preorderExcess (t : MultiEdgeTree) :
    t.preorderExcess.length = t.skeletonEdges := by
  induction t using MultiEdgeTree.consRec with
  | nil => simp
  | cons m sub rest ihs ihr =>
    simp only [preorderExcess_cons, List.length_cons, List.length_append, skeletonEdges_cons,
      ihs, ihr]; omega

theorem MultiEdgeTree.sum_preorderExcess_add_skeletonEdges (t : MultiEdgeTree) :
    t.preorderExcess.sum + t.skeletonEdges = t.totalEdges := by
  induction t using MultiEdgeTree.consRec with
  | nil => simp
  | cons m sub rest ihs ihr =>
    simp only [preorderExcess_cons, List.sum_cons, List.sum_append, skeletonEdges_cons,
      totalEdges_cons]
    have hm : 1 ≤ m.1 := m.2; omega

private def pnatSucc (e : ℕ) : ℕ+ := ⟨e + 1, Nat.succ_pos e⟩
@[simp] private lemma val_pnatSucc (e : ℕ) : (pnatSucc e).1 = e + 1 := rfl

private def ofSkeletonExcess :
    (b : BinaryTree Unit) → (mults : List ℕ) → mults.length = b.numNodes → MultiEdgeTree
  | .nil, _, _ => .node []
  | .node _ l r, [], h => False.elim (by simp [BinaryTree.numNodes] at h)
  | .node _ l r, e :: rest, h =>
    have hrest : rest.length = l.numNodes + r.numNodes := by
      simp only [List.length_cons, BinaryTree.numNodes] at h; omega
    .node ((pnatSucc e, ofSkeletonExcess l (rest.take l.numNodes) (by simp [hrest])) ::
      (ofSkeletonExcess r (rest.drop l.numNodes) (by simp [hrest])).children)

private lemma ofSkeletonExcess_congr {b₁ b₂ : BinaryTree Unit} {m₁ m₂ : List ℕ}
    (hb : b₁ = b₂) (hm : m₁ = m₂) (h₁ : m₁.length = b₁.numNodes) (h₂ : m₂.length = b₂.numNodes) :
    ofSkeletonExcess b₁ m₁ h₁ = ofSkeletonExcess b₂ m₂ h₂ := by subst hb; subst hm; rfl

private lemma ofSkeletonExcess_skeleton (t : MultiEdgeTree)
    (h : t.preorderExcess.length = t.skeleton.numNodes) :
    ofSkeletonExcess t.skeleton t.preorderExcess h = t := by
  induction t using MultiEdgeTree.consRec with
  | nil => rfl
  | cons m sub rest ihs ihr =>
    simp only [MultiEdgeTree.skeleton_cons, MultiEdgeTree.preorderExcess_cons] at h ⊢
    dsimp [ofSkeletonExcess]
    have hsl : sub.preorderExcess.length = sub.skeleton.numNodes := by simp
    have hrl : (MultiEdgeTree.node rest).preorderExcess.length =
        (MultiEdgeTree.node rest).skeleton.numNodes := by simp
    rw [ofSkeletonExcess_congr rfl (List.take_left' hsl) _ hsl, ihs hsl,
      ofSkeletonExcess_congr rfl (List.drop_left' hsl) _ hrl, ihr hrl, MultiEdgeTree.children_node]
    have hm : pnatSucc (m.1 - 1) = m := Subtype.ext (Nat.sub_add_cancel m.2)
    rw [hm]

private lemma skeleton_and_excess_ofSkeletonExcess (b : BinaryTree Unit) (mults : List ℕ)
    (h : mults.length = b.numNodes) :
    (ofSkeletonExcess b mults h).skeleton = b ∧
      (ofSkeletonExcess b mults h).preorderExcess = mults := by
  induction b generalizing mults with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero h
    exact ⟨MultiEdgeTree.skeleton_nil, MultiEdgeTree.preorderExcess_nil⟩
  | node u l r ihl ihr =>
    cases u; rcases mults with _ | ⟨e, rest⟩
    · simp [BinaryTree.numNodes] at h
    · have hrest : rest.length = l.numNodes + r.numNodes := by
        simp only [List.length_cons, BinaryTree.numNodes] at h; omega
      obtain ⟨hsl, hpl⟩ := ihl (rest.take l.numNodes) (by simp [hrest])
      obtain ⟨hsr, hpr⟩ := ihr (rest.drop l.numNodes) (by simp [hrest])
      dsimp [ofSkeletonExcess]
      rw [MultiEdgeTree.skeleton_cons, MultiEdgeTree.preorderExcess_cons, val_pnatSucc,
        MultiEdgeTree.node_children, hsl, hsr, hpl, hpr, List.take_append_drop]
      exact ⟨rfl, rfl⟩

private lemma skeletonEdges_pos_of_totalEdges_succ {N : ℕ} {t : MultiEdgeTree}
    (ht : t.totalEdges = N + 1) : 0 < t.skeletonEdges := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  rw [MultiEdgeTree.skeletonEdges_eq_zero_iff.mp h0, MultiEdgeTree.totalEdges_nil] at ht; omega

private lemma dyckSemilength_of_totalEdges_succ {N : ℕ} {t : MultiEdgeTree}
    (ht : t.totalEdges = N + 1) :
    (DyckWord.equivTree.symm t.skeleton).semilength = (t.skeletonEdges - 1) + 1 := by
  rw [← DyckWord.numNodes_toTree, ← DyckWord.equivTree_apply, DyckWord.equivTree.apply_symm_apply,
    MultiEdgeTree.numNodes_skeleton, Nat.sub_add_cancel (skeletonEdges_pos_of_totalEdges_succ ht)]

private lemma excess_props_of_totalEdges_succ {N : ℕ} {t : MultiEdgeTree}
    (ht : t.totalEdges = N + 1) :
    t.preorderExcess.length = (t.skeletonEdges - 1) + 1 ∧
      t.preorderExcess.sum + (t.skeletonEdges - 1) = N := by
  have hpos := skeletonEdges_pos_of_totalEdges_succ ht
  have htot := t.sum_preorderExcess_add_skeletonEdges
  exact ⟨by simp [Nat.sub_add_cancel hpos], by omega⟩

private def treeToDyckExcess (N : ℕ) (x : {t : MultiEdgeTree // t.totalEdges = N + 1}) :
    Σ n : ℕ, {w : DyckWord // w.semilength = n + 1} ×
      {mults : List ℕ // mults.length = n + 1 ∧ mults.sum + n = N} :=
  ⟨x.1.skeletonEdges - 1,
    ⟨DyckWord.equivTree.symm x.1.skeleton, dyckSemilength_of_totalEdges_succ x.2⟩,
    ⟨x.1.preorderExcess, excess_props_of_totalEdges_succ x.2⟩⟩

private lemma mults_length_eq_numNodes {n : ℕ} {w : DyckWord} {mults : List ℕ}
    (hw : w.semilength = n + 1) (hlen : mults.length = n + 1) :
    mults.length = (DyckWord.equivTree w).numNodes := by
  change mults.length = w.toTree.numNodes; rw [DyckWord.numNodes_toTree, hw, hlen]

private lemma totalEdges_ofSkeletonExcess_dyck {N n : ℕ} {w : DyckWord} {mults : List ℕ}
    (hw : w.semilength = n + 1) (hlen : mults.length = n + 1) (hsum : mults.sum + n = N) :
    (ofSkeletonExcess (DyckWord.equivTree w) mults
      (mults_length_eq_numNodes hw hlen)).totalEdges = N + 1 := by
  have hpair := skeleton_and_excess_ofSkeletonExcess (DyckWord.equivTree w) mults
    (mults_length_eq_numNodes hw hlen)
  have htot := (ofSkeletonExcess (DyckWord.equivTree w) mults
    (mults_length_eq_numNodes hw hlen)).sum_preorderExcess_add_skeletonEdges
  have hskel : (ofSkeletonExcess (DyckWord.equivTree w) mults
      (mults_length_eq_numNodes hw hlen)).skeletonEdges = n + 1 := by
    rw [← MultiEdgeTree.numNodes_skeleton, hpair.1]
    change w.toTree.numNodes = n + 1; rw [DyckWord.numNodes_toTree, hw]
  rw [hpair.2, hskel] at htot; omega

private def dyckExcessToTree (N : ℕ)
    (y : Σ n : ℕ, {w : DyckWord // w.semilength = n + 1} ×
      {mults : List ℕ // mults.length = n + 1 ∧ mults.sum + n = N}) :
    {t : MultiEdgeTree // t.totalEdges = N + 1} :=
  ⟨ofSkeletonExcess (DyckWord.equivTree y.2.1.1) y.2.2.1
    (mults_length_eq_numNodes y.2.1.2 y.2.2.2.1),
    totalEdges_ofSkeletonExcess_dyck y.2.1.2 y.2.2.2.1 y.2.2.2.2⟩

private lemma sigma_dyck_excess_ext {N n₁ n₂ : ℕ} {w₁ w₂ : DyckWord}
    {hw₁ : w₁.semilength = n₁ + 1} {hw₂ : w₂.semilength = n₂ + 1}
    {m₁ m₂ : List ℕ} {hm₁ : m₁.length = n₁ + 1 ∧ m₁.sum + n₁ = N}
    {hm₂ : m₂.length = n₂ + 1 ∧ m₂.sum + n₂ = N}
    (hn : n₁ = n₂) (hw : w₁ = w₂) (hm : m₁ = m₂) :
    (⟨n₁, ⟨w₁, hw₁⟩, ⟨m₁, hm₁⟩⟩ :
      Σ n : ℕ, {w : DyckWord // w.semilength = n + 1} ×
        {mults : List ℕ // mults.length = n + 1 ∧ mults.sum + n = N}) =
      ⟨n₂, ⟨w₂, hw₂⟩, ⟨m₂, hm₂⟩⟩ := by subst hn; subst hw; subst hm; rfl

/-- Stage 1 bijection: a multi-edge tree with `N + 1` total edges decomposes uniquely into its
underlying Dyck word of semilength `n + 1` (`1 ≤ n + 1 ≤ N + 1` skeleton edges) and the pre-order
list of `n + 1` excess multiplicities summing to `N - n`. -/
def multiEdgeTreeEquivDyckExcess (N : ℕ) :
    {t : MultiEdgeTree // t.totalEdges = N + 1} ≃
      Σ n : ℕ, {w : DyckWord // w.semilength = n + 1} ×
        {mults : List ℕ // mults.length = n + 1 ∧ mults.sum + n = N} where
  toFun := treeToDyckExcess N
  invFun := dyckExcessToTree N
  left_inv x := by
    rcases x with ⟨t, ht⟩
    ext1; dsimp [treeToDyckExcess, dyckExcessToTree]
    exact (ofSkeletonExcess_congr (DyckWord.equivTree.apply_symm_apply _) rfl _ _).trans
      (ofSkeletonExcess_skeleton t (by simp))
  right_inv y := by
    rcases y with ⟨n, ⟨w, hw⟩, ⟨mults, hlen, hsum⟩⟩
    dsimp [treeToDyckExcess, dyckExcessToTree]
    obtain ⟨hs, hp⟩ := skeleton_and_excess_ofSkeletonExcess (DyckWord.equivTree w) mults
      (mults_length_eq_numNodes hw hlen)
    have hskel : (ofSkeletonExcess (DyckWord.equivTree w) mults
        (mults_length_eq_numNodes hw hlen)).skeletonEdges = n + 1 := by
      rw [← MultiEdgeTree.numNodes_skeleton, hs]
      change w.toTree.numNodes = n + 1
      rw [DyckWord.numNodes_toTree, hw]
    refine sigma_dyck_excess_ext (by omega) ?_ hp
    rw [hs, DyckWord.equivTree.symm_apply_apply]

/-! ### Stage 2: Deutsch–Shapiro pairwise coding of Dyck words into `2`-Motzkin paths -/

private def dyckStepHeight? (h : ℕ) : DyckStep → Option ℕ
  | .U => some (h + 1)
  | .D => match h with | 0 => none | h' + 1 => some h'

private def dyckWalk? (h : ℕ) : List DyckStep → Option ℕ
  | [] => some h
  | s :: rest => (dyckStepHeight? h s).bind fun h' ↦ dyckWalk? h' rest

private lemma dyckWalk?_append (h : ℕ) (L₁ L₂ : List DyckStep) :
    dyckWalk? h (L₁ ++ L₂) = (dyckWalk? h L₁).bind fun h' ↦ dyckWalk? h' L₂ := by
  induction L₁ generalizing h with
  | nil => rfl
  | cons s rest ih => dsimp [dyckWalk?]; cases dyckStepHeight? h s <;> simp [ih]

private lemma count_cons_U_U (L : List DyckStep) :
    (DyckStep.U :: L).count .U = L.count .U + 1 := by simp

private lemma count_cons_U_D (L : List DyckStep) :
    (DyckStep.U :: L).count .D = L.count .D := by simp

private lemma count_cons_D_U (L : List DyckStep) :
    (DyckStep.D :: L).count .U = L.count .U := by simp

private lemma count_cons_D_D (L : List DyckStep) :
    (DyckStep.D :: L).count .D = L.count .D + 1 := by simp

private lemma dyckWalk?_eq_some_iff {h h' : ℕ} {L : List DyckStep} :
    dyckWalk? h L = some h' ↔
      h + L.count .U = h' + L.count .D ∧
        ∀ i : ℕ, (L.take i).count .D ≤ h + (L.take i).count .U := by
  induction L generalizing h with
  | nil => simp [dyckWalk?]
  | cons s rest ih =>
    cases s with
    | U =>
      change dyckWalk? (h + 1) rest = some h' ↔ _
      rw [ih, count_cons_U_U, count_cons_U_D]
      refine ⟨fun ⟨hc, hp⟩ ↦ ⟨by omega, fun i ↦ ?_⟩, fun ⟨hc, hp⟩ ↦ ⟨by omega, fun k ↦ ?_⟩⟩
      · cases i with
        | zero => simp
        | succ k => rw [List.take_succ_cons, count_cons_U_D, count_cons_U_U]; have := hp k; omega
      · have hk := hp (k + 1)
        rw [List.take_succ_cons, count_cons_U_D, count_cons_U_U] at hk; omega
    | D =>
      cases h with
      | zero =>
        simp only [dyckWalk?, dyckStepHeight?, Option.bind_none, reduceCtorEq, false_iff]
        rintro ⟨_, hp⟩
        have h1 := hp 1
        simp at h1
      | succ h₀ =>
        change dyckWalk? h₀ rest = some h' ↔ _
        rw [ih, count_cons_D_U, count_cons_D_D]
        refine ⟨fun ⟨hc, hp⟩ ↦ ⟨by omega, fun i ↦ ?_⟩, fun ⟨hc, hp⟩ ↦ ⟨by omega, fun k ↦ ?_⟩⟩
        · cases i with
          | zero => simp
          | succ k => rw [List.take_succ_cons, count_cons_D_D, count_cons_D_U]; have := hp k; omega
        · have hk := hp (k + 1)
          rw [List.take_succ_cons, count_cons_D_D, count_cons_D_U] at hk; omega

/-- Pairwise translation of consecutive `DyckStep`s into a `2`-coloured Motzkin step:
`(U, U) ↦ up`, `(D, D) ↦ down`, `(U, D) ↦ level 0` (red), `(D, U) ↦ level 1` (green). -/
def dyckPairToMotzkin : DyckStep × DyckStep → ColoredMotzkinStep 2
  | (.U, .U) => .up
  | (.D, .D) => .down
  | (.U, .D) => .level 0
  | (.D, .U) => .level 1

/-- Inverse pairwise translation of a `2`-coloured Motzkin step into a pair of `DyckStep`s. -/
def motzkinToDyckPair : ColoredMotzkinStep 2 → DyckStep × DyckStep
  | .up => (.U, .U)
  | .down => (.D, .D)
  | .level c => if c.1 = 0 then (.U, .D) else (.D, .U)

@[simp] theorem dyckPairToMotzkin_motzkinToDyckPair (s : ColoredMotzkinStep 2) :
    dyckPairToMotzkin (motzkinToDyckPair s) = s := by
  rcases s with _ | _ | ⟨⟨_ | ⟨_ | k⟩, hk⟩⟩ <;> try rfl
  omega

@[simp] theorem motzkinToDyckPair_dyckPairToMotzkin (p : DyckStep × DyckStep) :
    motzkinToDyckPair (dyckPairToMotzkin p) = p := by
  rcases p with ⟨_ | _, _ | _⟩ <;> rfl

/-- Pairwise encoding of an inner `DyckStep` list into `2`-coloured Motzkin steps. -/
def encodeDyckPairs : List DyckStep → List (ColoredMotzkinStep 2)
  | a :: b :: rest => dyckPairToMotzkin (a, b) :: encodeDyckPairs rest
  | _ => []

private def decodeDyckPairs : List (ColoredMotzkinStep 2) → List DyckStep
  | [] => []
  | s :: rest => (motzkinToDyckPair s).1 :: (motzkinToDyckPair s).2 :: decodeDyckPairs rest

private lemma length_decodeDyckPairs (S : List (ColoredMotzkinStep 2)) :
    (decodeDyckPairs S).length = 2 * S.length := by
  induction S with
  | nil => rfl
  | cons s rest ih => simp only [decodeDyckPairs, List.length_cons, ih]; omega

private lemma encodeDyckPairs_decodeDyckPairs (S : List (ColoredMotzkinStep 2)) :
    encodeDyckPairs (decodeDyckPairs S) = S := by
  induction S with
  | nil => rfl
  | cons s rest ih => simp [decodeDyckPairs, encodeDyckPairs, ih]

private lemma decodeDyckPairs_encodeDyckPairs :
    ∀ {n : ℕ} {L : List DyckStep}, L.length = 2 * n → decodeDyckPairs (encodeDyckPairs L) = L
  | 0, L, hL => by obtain rfl := List.eq_nil_of_length_eq_zero hL; rfl
  | n + 1, [], hL => by simp at hL
  | n + 1, [_], hL => by simp only [List.length_singleton] at hL; omega
  | n + 1, a :: b :: rest, hL => by
    have hrest : rest.length = 2 * n := by simp only [List.length_cons] at hL; omega
    simp [encodeDyckPairs, decodeDyckPairs, decodeDyckPairs_encodeDyckPairs hrest]

private lemma dyckWalk?_pair_step (j : ℕ) (s : ColoredMotzkinStep 2) (rest : List DyckStep) :
    dyckWalk? (2 * j + 1) ((motzkinToDyckPair s).1 :: (motzkinToDyckPair s).2 :: rest) =
      (s.toMotzkinStep.nextHeight? j).bind fun k ↦ dyckWalk? (2 * k + 1) rest := by
  rcases s with _ | _ | ⟨⟨_ | ⟨_ | c⟩, hc⟩⟩
  · dsimp [motzkinToDyckPair, dyckWalk?, dyckStepHeight?]
    rw [ColoredMotzkinStep.toMotzkinStep_up, Combinatorics.MotzkinStep.nextHeight?_up,
      Option.bind_some]
    exact congrArg (fun m ↦ dyckWalk? m rest) (by omega)
  · cases j with
    | zero =>
      dsimp [motzkinToDyckPair, dyckWalk?, dyckStepHeight?]
      rw [ColoredMotzkinStep.toMotzkinStep_down, Combinatorics.MotzkinStep.nextHeight?_down_zero]
      rfl
    | succ j' =>
      have h1 : 2 * (j' + 1) + 1 = (2 * j' + 1) + 2 := by omega
      rw [h1]
      dsimp [motzkinToDyckPair, dyckWalk?, dyckStepHeight?]
      rw [ColoredMotzkinStep.toMotzkinStep_down, Combinatorics.MotzkinStep.nextHeight?_down_succ]
      rfl
  · dsimp [motzkinToDyckPair, dyckWalk?, dyckStepHeight?]
    rw [ColoredMotzkinStep.toMotzkinStep_level, Combinatorics.MotzkinStep.nextHeight?_level]
    rfl
  · dsimp [motzkinToDyckPair, dyckWalk?, dyckStepHeight?]
    rw [ColoredMotzkinStep.toMotzkinStep_level, Combinatorics.MotzkinStep.nextHeight?_level]
    rfl
  · omega

private lemma dyckWalk?_decodeDyckPairs (j : ℕ) (S : List (ColoredMotzkinStep 2)) :
    dyckWalk? (2 * j + 1) (decodeDyckPairs S) =
      (coloredStepsHeight? j S).map fun k ↦ 2 * k + 1 := by
  induction S generalizing j with
  | nil => rfl
  | cons s rest ih =>
    simp only [decodeDyckPairs, dyckWalk?_pair_step, coloredStepsHeight?_cons]
    cases s.toMotzkinStep.nextHeight? j with
    | none => rfl
    | some k => exact ih k

private lemma dyckWalk?_wrap_eq_some_zero_iff (S : List (ColoredMotzkinStep 2)) :
    dyckWalk? 0 (.U :: (decodeDyckPairs S ++ [.D])) = some 0 ↔
      coloredStepsHeight? 0 S = some 0 := by
  change dyckWalk? 1 (decodeDyckPairs S ++ [.D]) = some 0 ↔ _
  rw [dyckWalk?_append, show (1 : ℕ) = 2 * 0 + 1 from rfl, dyckWalk?_decodeDyckPairs]
  cases coloredStepsHeight? 0 S with
  | none => simp
  | some k => cases k <;> simp [dyckWalk?, dyckStepHeight?]

private lemma inner_length_of_semilength {n : ℕ} {w : DyckWord} (hw : w.semilength = n + 1) :
    w.toList.dropLast.tail.length = 2 * n := by
  have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, DyckWord.semilength_zero] at hw; omega
  have hdecomp : DyckStep.U :: (w.toList.dropLast.tail ++ [DyckStep.D]) = w.toList := by
    simpa using DyckWord.cons_tail_dropLast_concat hw_ne
  have hlen := w.two_mul_semilength_eq_length
  rw [hw, ← hdecomp] at hlen
  simp only [List.length_cons, List.length_append, List.length_nil] at hlen
  omega

private lemma encode_dyck_props {n : ℕ} (x : {w : DyckWord // w.semilength = n + 1}) :
    (encodeDyckPairs x.1.toList.dropLast.tail).length = n ∧
      coloredStepsHeight? 0 (encodeDyckPairs x.1.toList.dropLast.tail) = some 0 := by
  rcases x with ⟨w, hw⟩
  have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, DyckWord.semilength_zero] at hw; omega
  have hdecomp : DyckStep.U :: (w.toList.dropLast.tail ++ [DyckStep.D]) = w.toList := by
    simpa using DyckWord.cons_tail_dropLast_concat hw_ne
  have hinner_len := inner_length_of_semilength hw
  have hdec := decodeDyckPairs_encodeDyckPairs hinner_len
  have hS_len : (encodeDyckPairs w.toList.dropLast.tail).length = n := by
    have hl := length_decodeDyckPairs (encodeDyckPairs w.toList.dropLast.tail)
    rw [hdec, hinner_len] at hl; omega
  have hw_walk : dyckWalk? 0 w.toList = some 0 :=
    dyckWalk?_eq_some_iff.mpr ⟨by simp [w.count_U_eq_count_D],
      fun i ↦ by simpa using w.count_D_le_count_U i⟩
  refine ⟨hS_len, ?_⟩
  rw [← dyckWalk?_wrap_eq_some_zero_iff, hdec, hdecomp]
  exact hw_walk

private def decodeTwoMotzkinToDyck {n : ℕ} (p : ColoredMotzkinPath 2 n) :
    {w : DyckWord // w.semilength = n + 1} :=
  let s := coloredMotzkinStepListEquiv 2 n p
  let L := DyckStep.U :: (decodeDyckPairs s.1 ++ [DyckStep.D])
  have hwalk : dyckWalk? 0 L = some 0 := (dyckWalk?_wrap_eq_some_zero_iff s.1).mpr s.2.2
  have hpair := dyckWalk?_eq_some_iff.mp hwalk
  let w : DyckWord := ⟨L, by have := hpair.1; omega, fun i ↦ by have := hpair.2 i; omega⟩
  have hsemi : w.semilength = n + 1 := by
    have h2 : 2 * w.semilength = L.length := w.two_mul_semilength_eq_length
    have hlen : L.length = 2 * n + 2 := by
      simp only [L, List.length_cons, List.length_append, List.length_nil,
        length_decodeDyckPairs, s.2.1]
    omega
  ⟨w, hsemi⟩

/-- Stage 2 (Deutsch–Shapiro bijection): deleting the first `U` and last `D` of a Dyck word of
semilength `n + 1` and coding consecutive pairs of the remaining `2n` steps gives a bijection with
`2`-coloured Motzkin paths of length `n`. -/
def dyckWordEquivTwoMotzkin (n : ℕ) :
    {w : DyckWord // w.semilength = n + 1} ≃ ColoredMotzkinPath 2 n where
  toFun x :=
    (coloredMotzkinStepListEquiv 2 n).symm
      ⟨encodeDyckPairs x.1.toList.dropLast.tail,
        (encode_dyck_props x).1, (encode_dyck_props x).2⟩
  invFun := decodeTwoMotzkinToDyck
  left_inv x := by
    rcases x with ⟨w, hw⟩
    have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, DyckWord.semilength_zero] at hw; omega
    have hdecomp : DyckStep.U :: (w.toList.dropLast.tail ++ [DyckStep.D]) = w.toList := by
      simpa using DyckWord.cons_tail_dropLast_concat hw_ne
    ext1; ext1
    dsimp [decodeTwoMotzkinToDyck]
    simp only [Equiv.apply_symm_apply]
    rw [decodeDyckPairs_encodeDyckPairs (inner_length_of_semilength hw), hdecomp]
  right_inv p := by
    apply (coloredMotzkinStepListEquiv 2 n).injective
    simp only [Equiv.apply_symm_apply]
    ext1
    dsimp [decodeTwoMotzkinToDyck]
    let S := (coloredMotzkinStepListEquiv 2 n p).1
    have hdrop : (DyckStep.U :: (decodeDyckPairs S ++ [DyckStep.D])).dropLast.tail =
        decodeDyckPairs S := by
      change ((DyckStep.U :: decodeDyckPairs S) ++ [DyckStep.D]).dropLast.tail = _
      rw [List.dropLast_concat]; rfl
    rw [hdrop, encodeDyckPairs_decodeDyckPairs]

/-! ### Stage 3: Blue horizontal step insertion and the full 3-stage bijection -/

/-- Embed a `2`-coloured Motzkin step (red `0`, green `1`) as a non-blue `3`-coloured step. -/
def embedTwoThree : ColoredMotzkinStep 2 → ColoredMotzkinStep 3
  | .up => .up
  | .down => .down
  | .level c => .level ⟨c.1, by omega⟩

@[simp] theorem toMotzkinStep_embedTwoThree (s : ColoredMotzkinStep 2) :
    (embedTwoThree s).toMotzkinStep = s.toMotzkinStep := by cases s <;> rfl

@[simp] theorem embedTwoThree_ne_blue (s : ColoredMotzkinStep 2) :
    embedTwoThree s ≠ .level 2 := by
  rcases s with _ | _ | ⟨c, hc⟩
  · decide
  · decide
  · intro h; injection h with hfin; have hval := congrArg Fin.val hfin; dsimp at hval; omega

private def unembedTwoThree :
    (s : ColoredMotzkinStep 3) → s ≠ .level 2 → ColoredMotzkinStep 2
  | .up, _ => .up
  | .down, _ => .down
  | .level ⟨0, _⟩, _ => .level 0
  | .level ⟨1, _⟩, _ => .level 1
  | .level ⟨2, _⟩, hs => False.elim (hs rfl)
  | .level ⟨_ + 3, hc⟩, _ => False.elim (by omega)

private lemma embedTwoThree_unembedTwoThree (s : ColoredMotzkinStep 3) (hs : s ≠ .level 2) :
    embedTwoThree (unembedTwoThree s hs) = s := by
  rcases s with _ | _ | ⟨⟨_ | ⟨_ | ⟨_ | k⟩⟩, hk⟩⟩ <;> try rfl
  · exact False.elim (hs rfl)
  · omega

private lemma unembedTwoThree_embedTwoThree (s : ColoredMotzkinStep 2)
    (hs : embedTwoThree s ≠ .level 2) :
    unembedTwoThree (embedTwoThree s) hs = s := by
  rcases s with _ | _ | ⟨⟨_ | ⟨_ | k⟩, hk⟩⟩ <;> try rfl
  omega

/-- Insert excess multiplicities `mults` as blue horizontal steps (`.level 2`) into the `n + 1`
slots before, between, and after the `n` steps of a `2`-coloured Motzkin step list. -/
def insertBlueSteps : List (ColoredMotzkinStep 2) → List ℕ → List (ColoredMotzkinStep 3)
  | [], [] => []
  | [], m :: _ => List.replicate m (.level 2)
  | s :: restS, [] => embedTwoThree s :: insertBlueSteps restS []
  | s :: restS, m :: restM =>
    List.replicate m (.level 2) ++ embedTwoThree s :: insertBlueSteps restS restM

private lemma length_insertBlueSteps :
    ∀ (S : List (ColoredMotzkinStep 2)) (mults : List ℕ),
      mults.length = S.length + 1 →
        (insertBlueSteps S mults).length = mults.sum + S.length
  | [], [], h => by simp at h
  | [], [m], _ => by simp [insertBlueSteps]
  | [], _ :: _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | s :: restS, m :: restM, h => by
    have hrest : restM.length = restS.length + 1 := by simp only [List.length_cons] at h; omega
    simp only [insertBlueSteps, List.length_append, List.length_replicate, List.length_cons,
      length_insertBlueSteps restS restM hrest, List.sum_cons]
    omega

private lemma coloredStepsHeight?_insertBlueSteps :
    ∀ (j : ℕ) (S : List (ColoredMotzkinStep 2)) (mults : List ℕ),
      mults.length = S.length + 1 →
        coloredStepsHeight? j (insertBlueSteps S mults) = coloredStepsHeight? j S
  | _, [], [], h => by simp at h
  | j, [], [m], _ => by simp [insertBlueSteps]
  | _, [], _ :: _ :: _, h => by simp at h
  | _, _ :: _, [], h => by simp at h
  | j, s :: restS, m :: restM, h => by
    have hrest : restM.length = restS.length + 1 := by simp only [List.length_cons] at h; omega
    rw [insertBlueSteps, coloredStepsHeight?_append, coloredStepsHeight?_replicate_level]
    change coloredStepsHeight? j (embedTwoThree s :: insertBlueSteps restS restM) =
      coloredStepsHeight? j (s :: restS)
    rw [coloredStepsHeight?_cons, coloredStepsHeight?_cons, toMotzkinStep_embedTwoThree]
    cases s.toMotzkinStep.nextHeight? j with
    | none => rfl
    | some k => exact coloredStepsHeight?_insertBlueSteps k restS restM hrest

private def extractBlueSteps :
    List (ColoredMotzkinStep 3) → List (ColoredMotzkinStep 2) × List ℕ
  | [] => ([], [0])
  | s :: rest =>
    let res := extractBlueSteps rest
    if hs : s = .level 2 then
      (res.1, match res.2 with | [] => [1] | m :: ms => (m + 1) :: ms)
    else
      (unembedTwoThree s hs :: res.1, 0 :: res.2)

private lemma insertBlueSteps_succ_head (S : List (ColoredMotzkinStep 2)) (m : ℕ) (ms : List ℕ) :
    insertBlueSteps S ((m + 1) :: ms) = .level 2 :: insertBlueSteps S (m :: ms) := by
  cases S <;> simp [insertBlueSteps, List.replicate_succ]

private lemma extractBlueSteps_props (T : List (ColoredMotzkinStep 3)) :
    (extractBlueSteps T).2.length = (extractBlueSteps T).1.length + 1 ∧
      (extractBlueSteps T).2.sum + (extractBlueSteps T).1.length = T.length ∧
      insertBlueSteps (extractBlueSteps T).1 (extractBlueSteps T).2 = T := by
  induction T with
  | nil => simp [extractBlueSteps, insertBlueSteps]
  | cons s rest ih =>
    obtain ⟨hlen, hsum, hins⟩ := ih
    dsimp [extractBlueSteps]; split_ifs with hs
    · subst hs
      rcases hm : (extractBlueSteps rest).2 with _ | ⟨m, ms⟩
      · rw [hm] at hlen; simp at hlen
      · rw [hm] at hlen hsum hins
        refine ⟨by simpa using hlen, ?_, by dsimp; rw [insertBlueSteps_succ_head, hins]⟩
        simp only [List.sum_cons] at hsum ⊢
        have hcons_len : (ColoredMotzkinStep.level 2 :: rest).length = rest.length + 1 := rfl
        omega
    · refine ⟨by simp [hlen], ?_, ?_⟩
      · simp only [List.sum_cons, List.length_cons]; omega
      · dsimp [insertBlueSteps]; rw [embedTwoThree_unembedTwoThree s hs, hins]

private lemma extractBlueSteps_replicate_blue_append (m : ℕ) (T : List (ColoredMotzkinStep 3))
    {S : List (ColoredMotzkinStep 2)} {m₀ : ℕ} {ms : List ℕ}
    (hT : extractBlueSteps T = (S, m₀ :: ms)) :
    extractBlueSteps (List.replicate m (.level 2) ++ T) = (S, (m + m₀) :: ms) := by
  induction m with
  | zero => simpa using hT
  | succ m ih =>
    simp only [List.replicate_succ, List.cons_append, extractBlueSteps, ↓reduceDIte, ih]
    congr 2; omega

private lemma extractBlueSteps_insertBlueSteps :
    ∀ (S : List (ColoredMotzkinStep 2)) (mults : List ℕ),
      mults.length = S.length + 1 →
        extractBlueSteps (insertBlueSteps S mults) = (S, mults)
  | [], [], h => by simp at h
  | [], [m], _ => by
    have h0 : extractBlueSteps ([] : List (ColoredMotzkinStep 3)) = ([], [0]) := rfl
    simpa [insertBlueSteps] using extractBlueSteps_replicate_blue_append m [] h0
  | [], _ :: _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | s :: restS, m :: restM, h => by
    have hrest : restM.length = restS.length + 1 := by simp only [List.length_cons] at h; omega
    have ih := extractBlueSteps_insertBlueSteps restS restM hrest
    have hcons : extractBlueSteps (embedTwoThree s :: insertBlueSteps restS restM) =
        (s :: restS, 0 :: restM) := by
      simp [extractBlueSteps, embedTwoThree_ne_blue, unembedTwoThree_embedTwoThree, ih]
    simpa [insertBlueSteps] using extractBlueSteps_replicate_blue_append m _ hcons

private def spliceThreeMotzkin (N : ℕ)
    (x : Σ n : ℕ, ColoredMotzkinPath 2 n ×
      {mults : List ℕ // mults.length = n + 1 ∧ mults.sum + n = N}) :
    ColoredMotzkinPath 3 N :=
  let s := coloredMotzkinStepListEquiv 2 x.1 x.2.1
  have hlen' : x.2.2.1.length = s.1.length + 1 := by rw [s.2.1, x.2.2.2.1]
  have hT_len : (insertBlueSteps s.1 x.2.2.1).length = N := by
    rw [length_insertBlueSteps s.1 x.2.2.1 hlen', s.2.1, x.2.2.2.2]
  have hT_height : coloredStepsHeight? 0 (insertBlueSteps s.1 x.2.2.1) = some 0 := by
    rw [coloredStepsHeight?_insertBlueSteps 0 s.1 x.2.2.1 hlen', s.2.2]
  (coloredMotzkinStepListEquiv 3 N).symm ⟨insertBlueSteps s.1 x.2.2.1, hT_len, hT_height⟩

private def unspliceThreeMotzkin (N : ℕ) (q : ColoredMotzkinPath 3 N) :
    Σ n : ℕ, ColoredMotzkinPath 2 n ×
      {mults : List ℕ // mults.length = n + 1 ∧ mults.sum + n = N} :=
  let t := coloredMotzkinStepListEquiv 3 N q
  let res := extractBlueSteps t.1
  have hprops := extractBlueSteps_props t.1
  have hS_height : coloredStepsHeight? 0 res.1 = some 0 := by
    rw [← coloredStepsHeight?_insertBlueSteps 0 res.1 res.2 hprops.1, hprops.2.2, t.2.2]
  ⟨res.1.length,
    (coloredMotzkinStepListEquiv 2 res.1.length).symm ⟨res.1, rfl, hS_height⟩,
    ⟨res.2, hprops.1, hprops.2.1.trans t.2.1⟩⟩

private lemma sigma_twoMotzkin_ext {N n₁ n₂ : ℕ} {p₁ : ColoredMotzkinPath 2 n₁}
    {p₂ : ColoredMotzkinPath 2 n₂} {m₁ m₂ : List ℕ}
    {hm₁ : m₁.length = n₁ + 1 ∧ m₁.sum + n₁ = N}
    {hm₂ : m₂.length = n₂ + 1 ∧ m₂.sum + n₂ = N}
    (hS : (coloredMotzkinStepListEquiv 2 n₁ p₁).1 = (coloredMotzkinStepListEquiv 2 n₂ p₂).1)
    (hm : m₁ = m₂) :
    (⟨n₁, p₁, ⟨m₁, hm₁⟩⟩ :
      Σ n : ℕ, ColoredMotzkinPath 2 n × {m : List ℕ // m.length = n + 1 ∧ m.sum + n = N}) =
      ⟨n₂, p₂, ⟨m₂, hm₂⟩⟩ := by
  have hn : n₁ = n₂ := by
    have h1 := (coloredMotzkinStepListEquiv 2 n₁ p₁).2.1
    have h2 := (coloredMotzkinStepListEquiv 2 n₂ p₂).2.1
    rw [hS] at h1; exact h1.symm.trans h2
  subst hn
  have hp : p₁ = p₂ := (coloredMotzkinStepListEquiv 2 n₁).injective (Subtype.ext hS)
  subst hp; subst hm; rfl

private lemma spliceThreeMotzkin_val (N : ℕ)
    (x : Σ n : ℕ, ColoredMotzkinPath 2 n ×
      {mults : List ℕ // mults.length = n + 1 ∧ mults.sum + n = N}) :
    (coloredMotzkinStepListEquiv 3 N (spliceThreeMotzkin N x)).1 =
      insertBlueSteps (coloredMotzkinStepListEquiv 2 x.1 x.2.1).1 x.2.2.1 := by
  dsimp [spliceThreeMotzkin]
  rw [Equiv.apply_symm_apply]

private lemma unspliceThreeMotzkin_parts (N : ℕ) (q : ColoredMotzkinPath 3 N) :
    (coloredMotzkinStepListEquiv 2 (unspliceThreeMotzkin N q).1
      (unspliceThreeMotzkin N q).2.1).1 =
        (extractBlueSteps (coloredMotzkinStepListEquiv 3 N q).1).1 ∧
      (unspliceThreeMotzkin N q).2.2.1 =
        (extractBlueSteps (coloredMotzkinStepListEquiv 3 N q).1).2 :=
  ⟨congrArg Subtype.val ((coloredMotzkinStepListEquiv 2 _).apply_symm_apply _), rfl⟩

/-- Stage 3 bijection: inserting `mults` blue horizontal steps (`.level 2`) into the `n + 1` slots
of a `2`-coloured Motzkin path of length `n` gives an equivalence with `3`-coloured Motzkin paths
of length `N`. -/
def twoMotzkinExcessEquivThreeMotzkin (N : ℕ) :
    (Σ n : ℕ, ColoredMotzkinPath 2 n ×
      {mults : List ℕ // mults.length = n + 1 ∧ mults.sum + n = N}) ≃
        ColoredMotzkinPath 3 N where
  toFun := spliceThreeMotzkin N
  invFun := unspliceThreeMotzkin N
  left_inv x := by
    rcases x with ⟨n, p, ⟨mults, hlen, hsum⟩⟩
    dsimp [spliceThreeMotzkin, unspliceThreeMotzkin]
    let S := (coloredMotzkinStepListEquiv 2 n p).1
    have hS_len : S.length = n := (coloredMotzkinStepListEquiv 2 n p).2.1
    have hext := extractBlueSteps_insertBlueSteps S mults (by omega)
    refine sigma_twoMotzkin_ext ?_ ?_
    · simp only [Equiv.apply_symm_apply]
      exact congrArg Prod.fst hext
    · simp only [Equiv.apply_symm_apply]
      exact congrArg Prod.snd hext
  right_inv q := by
    apply (coloredMotzkinStepListEquiv 3 N).injective
    ext1
    rw [spliceThreeMotzkin_val, (unspliceThreeMotzkin_parts N q).1,
      (unspliceThreeMotzkin_parts N q).2]
    exact (extractBlueSteps_props (coloredMotzkinStepListEquiv 3 N q).1).2.2

/-- Complete reversible 3-stage combinatorial bijection between multi-edge plane trees with
`N + 1` total edges and `3`-coloured Motzkin paths of length `N`. -/
def multiEdgeTreeEquivThreeMotzkin (N : ℕ) :
    {t : MultiEdgeTree // t.totalEdges = N + 1} ≃ ColoredMotzkinPath 3 N :=
  (multiEdgeTreeEquivDyckExcess N).trans <|
    (Equiv.sigmaCongrRight fun n ↦
      Equiv.prodCongrLeft fun _ ↦ dyckWordEquivTwoMotzkin n).trans
      (twoMotzkinExcessEquivThreeMotzkin N)

/-- Explicit step-list computation of `multiEdgeTreeEquivThreeMotzkin`: it forms the Dyck word of
`t.skeleton`, deletes its first `U` and last `D`, codes consecutive pairs into `2`-Motzkin steps,
and inserts `t.preorderExcess` blue horizontal steps. -/
theorem ofFn_coloredStep_multiEdgeTreeEquivThreeMotzkin {N : ℕ}
    (x : {t : MultiEdgeTree // t.totalEdges = N + 1}) :
    List.ofFn (multiEdgeTreeEquivThreeMotzkin N x).coloredStep =
      insertBlueSteps
        (encodeDyckPairs (DyckWord.ofTree x.1.skeleton).toList.dropLast.tail)
        x.1.preorderExcess := by
  rw [← coloredMotzkinStepListEquiv_apply_val]
  dsimp [multiEdgeTreeEquivThreeMotzkin, multiEdgeTreeEquivDyckExcess, treeToDyckExcess,
    Equiv.sigmaCongrRight, Equiv.prodCongrLeft, dyckWordEquivTwoMotzkin,
    twoMotzkinExcessEquivThreeMotzkin, spliceThreeMotzkin]
  simp only [Equiv.apply_symm_apply, DyckWord.equivTree_symm_apply]

/-! ### Enumeration, generating series, and worked examples of `3`-coloured Motzkin paths -/

/-- Weighted path-sum formula for the cardinality of `ColoredMotzkinPath c n`. -/
theorem card_coloredMotzkinPath_eq_motzkinWeightSum (c n : ℕ) :
    Fintype.card (ColoredMotzkinPath c n) =
      Combinatorics.motzkinWeightSum (fun _ ↦ c) (fun _ ↦ 1) n 0 0 := by
  classical
  rw [Fintype.card_congr (ColoredMotzkinPath.equivSigma c n), Fintype.card_sigma,
    Combinatorics.motzkinWeightSum_def]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [Fintype.card_pi, Combinatorics.MotzkinPath.weight_eq_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases hs : ω.step i with
  | up =>
    have : IsEmpty (Combinatorics.MotzkinStep.up = .level) := ⟨fun h ↦ by cases h⟩
    simp [Combinatorics.MotzkinStep.weight_up]
  | down =>
    have : IsEmpty (Combinatorics.MotzkinStep.down = .level) := ⟨fun h ↦ by cases h⟩
    simp [Combinatorics.MotzkinStep.weight_down]
  | level =>
    let e : (Combinatorics.MotzkinStep.level = .level → Fin c) ≃ Fin c :=
      ⟨fun f ↦ f rfl, fun x _ ↦ x, fun _ ↦ funext fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Fintype.card_congr e, Fintype.card_fin, Combinatorics.MotzkinStep.weight_level]

/-- Number of `3`-coloured Motzkin paths of length `n`. -/
def threeMotzkinCount (n : ℕ) : ℕ := Fintype.card (ColoredMotzkinPath 3 n)

/-- Definitional expansion of `threeMotzkinCount`. -/
theorem threeMotzkinCount_def (n : ℕ) :
    threeMotzkinCount n = Fintype.card (ColoredMotzkinPath 3 n) := by rfl

/-- `threeMotzkinCount N` equals `multiEdgeTreeCount (N + 1)` via
`multiEdgeTreeEquivThreeMotzkin`. -/
@[simp, grind =] theorem threeMotzkinCount_eq_multiEdgeTreeCount_succ (N : ℕ) :
    threeMotzkinCount N = multiEdgeTreeCount (N + 1) := by
  rw [threeMotzkinCount_def, ← Fintype.card_congr (multiEdgeTreeEquivThreeMotzkin N),
    multiEdgeTreeCount_def]
  exact Fintype.card_ofFinset (multiEdgeTreesOfEdgesEq (N + 1))
    (p := {t : MultiEdgeTree | t.totalEdges = N + 1}) fun _ ↦ mem_multiEdgeTreesOfEdgesEq

/-- There are `10` `3`-coloured Motzkin paths of length `2`. -/
theorem card_coloredMotzkinPath_three_two : Fintype.card (ColoredMotzkinPath 3 2) = 10 := by
  rw [← threeMotzkinCount_def, threeMotzkinCount_eq_multiEdgeTreeCount_succ,
    multiEdgeTreeCount_three]

/-- Generating series $M(z) = \sum_{n \ge 0} \mathrm{threeMotzkinCount}(n)\, z^n$ in `R⟦X⟧`. -/
noncomputable def threeMotzkinSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (threeMotzkinCount n : R)

/-- Definitional expansion of `threeMotzkinSeries`. -/
theorem threeMotzkinSeries_def (R : Type*) [CommRing R] :
    threeMotzkinSeries R = PowerSeries.mk fun n ↦ (threeMotzkinCount n : R) := by rfl

@[simp, grind =] theorem coeff_threeMotzkinSeries {R : Type*} [CommRing R] (n : ℕ) :
    coeff n (threeMotzkinSeries R) = (threeMotzkinCount n : R) := by
  rw [threeMotzkinSeries_def, coeff_mk]

/-- Shift identity `F(X) = 1 + X * M(X)` relating `multiEdgeTreeSeries` and `threeMotzkinSeries`. -/
theorem multiEdgeTreeSeries_eq_one_add_X_mul_threeMotzkinSeries (R : Type*) [CommRing R] :
    multiEdgeTreeSeries R = 1 + X * threeMotzkinSeries R := by
  ext n
  cases n with
  | zero => simp
  | succ N =>
    have h1 : coeff (N + 1) (1 : R⟦X⟧) = 0 := by simp [coeff_one]
    rw [map_add, h1, zero_add, coeff_succ_X_mul, coeff_multiEdgeTreeSeries,
      coeff_threeMotzkinSeries, threeMotzkinCount_eq_multiEdgeTreeCount_succ]

/-- Quadratic functional equation for `threeMotzkinSeries R`:
`M(X) = 1 + 3 * X * M(X) + X ^ 2 * M(X) ^ 2`. -/
theorem threeMotzkinSeries_eq (R : Type*) [CommRing R] :
    threeMotzkinSeries R =
      1 + 3 * X * threeMotzkinSeries R + X ^ 2 * threeMotzkinSeries R ^ 2 := by
  have hF := multiEdgeTreeSeries_eq_quad R
  rw [multiEdgeTreeSeries_eq_one_add_X_mul_threeMotzkinSeries] at hF
  have hX : X * threeMotzkinSeries R =
      X * (1 + 3 * X * threeMotzkinSeries R + X ^ 2 * threeMotzkinSeries R ^ 2) := by
    linear_combination hF
  ext n
  simpa only [coeff_succ_X_mul] using congrArg (coeff (n + 1)) hX

/-- Closed-form square-root formula for `threeMotzkinSeries R`:
`2 * X ^ 2 * M(X) = 1 - 3 * X - posSqrt (1 - 6 * X + 5 * X ^ 2)`. -/
theorem two_mul_X_sq_mul_threeMotzkinSeries_eq_sub_posSqrt
    (R : Type*) [CommRing R] [Invertible (2 : R)] :
    2 * X ^ 2 * threeMotzkinSeries R = 1 - 3 * X - posSqrt (1 - 6 * X + 5 * X ^ 2) := by
  have hF := two_mul_X_mul_multiEdgeTreeSeries_eq_sub_posSqrt R
  rw [multiEdgeTreeSeries_eq_one_add_X_mul_threeMotzkinSeries] at hF
  linear_combination hF

/-- Concrete spot-checks of `multiEdgeTreeEquivThreeMotzkin 2` on four distinct multi-edge trees
with `3` total edges:
1. Path of three unit edges `1 - 1 - 1` maps to `[up, down]`.
2. Two-edge chain `2 - 1` maps to `[level 2, level 0]` (blue, red).
3. Single triple edge `3` maps to `[level 2, level 2]` (blue, blue).
4. Binary fork with left unit chain `1 - 1` and right unit leaf `1` maps to `[level 0, level 1]`
   (red, green). -/
theorem multiEdgeTreeEquivThreeMotzkin_examples :
    List.ofFn (multiEdgeTreeEquivThreeMotzkin 2
        ⟨.node [(1, .node [(1, .node [(1, .node [])])])], rfl⟩).coloredStep =
      [.up, .down] ∧
    List.ofFn (multiEdgeTreeEquivThreeMotzkin 2
        ⟨.node [(2, .node [(1, .node [])])], rfl⟩).coloredStep =
      [.level 2, .level 0] ∧
    List.ofFn (multiEdgeTreeEquivThreeMotzkin 2
        ⟨.node [(3, .node [])], rfl⟩).coloredStep =
      [.level 2, .level 2] ∧
    List.ofFn (multiEdgeTreeEquivThreeMotzkin 2
        ⟨.node [(1, .node [(1, .node [])]), (1, .node [])], rfl⟩).coloredStep =
      [.level 0, .level 1] := by
  simp only [ofFn_coloredStep_multiEdgeTreeEquivThreeMotzkin]
  decide

end Papers.arxiv_2106_14782
