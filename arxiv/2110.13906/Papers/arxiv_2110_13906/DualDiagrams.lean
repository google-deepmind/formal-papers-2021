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

public import Papers.arxiv_2110_13906.ArchFactEquiv

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Planar Dual Diagrams, Region Points on `H_n`, and the Hasse Forest

This module formalizes Section 2.2 of Irving and Rattan (`arXiv:2110.13906v2`):

1. Dual diagrams `DualDiagram n` (`\mathcal{D}_n`) on `H_n ≅ Fin (n + 1)` rooted at `Fin.last n`
   with counterclockwise-decreasing edge labels (`(1')–(3')`), their reflection equivalence
   `dualReflectEquiv n` with `ArchDiagram n`, and the skeletal tree equivalence
   `dualToTreeEquiv n : DualDiagram n ≃ EdgeLabelledTree n`.
2. Planar regions of an arch diagram `A : ArchDiagram n` on `H_n` (`regionBelow`, `regionAbove`),
   the Hasse forest `hasseForest A : RootedForestN n` of the arch-span inclusion poset, interval
   partition monotonicity along touching arch chains, and the planar dual map
   `dualOfArch : ArchDiagram n → DualDiagram n` (`\mathsc{dual}`).

All results are proved under standard Lean axioms.

## Main declarations

* `DualDiagram`, `dualReflectEquiv`, `dualToTree`, `dualChildEnd`, `dualToTreeEquiv`: dual diagrams
  `\mathcal{D}_n`, horizontal vertex-reversal equivalence with `\mathcal{A}_n`, and skeletal tree
  bijection `\mathcal{D}_n ≃ \mathcal{E}_n`.
* `regionBelowEquiv`, `regionBelow`, `regionAbove`, `hasseEdgeTree`, `hasseForest`: unique points
  of `H_n` in each planar region of `A` and the Hasse forest of `(Fin n, A.span · ⊆ A.span ·)`.
* `ArchDiagram.covers_lt_iff_rightEnd_le_regionBelow`, `dualOfArch`, `dualOfArch_leftEnd`,
  `dualOfArch_rightEnd`, `cayleyEquiv_dualToTree_dualOfArch`, `dualChildEnd_dualOfArch`: left/right
  child-label split around `regionBelow A i` and the geometric planar dual `\mathsc{dual}(A)`.

## Source correspondence

* `kparking.tex` (`arXiv:2110.13906v2`), Section 2.2: dual diagrams `\mathcal{D}_n`, skeletal
  tree identification with
  `\mathcal{E}_n`, `\mathsc{dual} : \mathcal{A}_n \to \mathcal{D}_n`, and Hasse-diagram
  characterization `\mathsc{cay}(\mathsc{dual}(A))`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_13906

/-! ### 1. Vertex Reversal, Dual Diagrams (`\mathcal{D}_n`), and Skeletal Trees -/

/-- Order-reversing involution `Fin.rev` on `Fin (n + 1)` packaged as an equivalence. -/
def finRevEquiv (n : ℕ) : Fin (n + 1) ≃ Fin (n + 1) where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

private lemma fin_rev_lt_rev {n : ℕ} {a b : Fin (n + 1)} : a.rev < b.rev ↔ b < a := by
  simp only [Fin.lt_def, Fin.val_rev]; have := a.2; have := b.2; omega

/-- Reversing `Fin (n + 1)` via `Fin.rev` reverses `ccwLt` on distinct neighbors of `v`. -/
theorem ccwLt_rev {n : ℕ} {v w₁ w₂ : Fin (n + 1)} (hw₁ : w₁ ≠ v) (hw₂ : w₂ ≠ v) :
    ccwLt v.rev w₁.rev w₂.rev ↔ ccwLt v w₂ w₁ := by
  have hne₁ : w₁.rev ≠ v.rev := (finRevEquiv n).injective.ne hw₁
  have hne₂ : w₂.rev ≠ v.rev := (finRevEquiv n).injective.ne hw₂
  rw [ccwLt_iff_of_ne hne₁ hne₂, ccwLt_iff_of_ne hw₂ hw₁]
  have hv := v.2; have h1v := w₁.2; have h2v := w₂.2
  rcases lt_or_gt_of_ne hw₁ with h1 | h1 <;> rcases lt_or_gt_of_ne hw₂ with h2 | h2 <;>
    simp only [Fin.lt_def, Fin.val_rev] at * <;> omega

/-- Dual diagram `D ∈ \mathcal{D}_n` on `H_n ≅ Fin (n + 1)` rooted at `Fin.last n`, with
noncrossing upper-half-plane arches whose labels decrease counterclockwise from `+x` around every
vertex (`(1')–(3')` of Section 2.2). -/
@[ext] structure DualDiagram (n : ℕ) where
  /-- Left endpoint of dual arch `\bar{e}`. -/
  leftEnd : Fin n → Fin (n + 1)
  /-- Right endpoint of dual arch `\bar{e}`. -/
  rightEnd : Fin n → Fin (n + 1)
  /-- Every dual arch satisfies `leftEnd e < rightEnd e`. -/
  lt : ∀ e : Fin n, leftEnd e < rightEnd e
  /-- Distinct dual arches do not cross in the upper half-plane. -/
  noncrossing : ∀ e₁ e₂ : Fin n,
    ¬ (leftEnd e₁ < leftEnd e₂ ∧ leftEnd e₂ < rightEnd e₁ ∧ rightEnd e₁ < rightEnd e₂)
  /-- Around every vertex `v`, incident dual edge labels decrease counterclockwise from `+x`. -/
  ccwDec : ∀ {e₁ e₂ : Fin n} {v : Fin (n + 1)},
    (v = leftEnd e₁ ∨ v = rightEnd e₁) → (v = leftEnd e₂ ∨ v = rightEnd e₂) → e₁ < e₂ →
    ccwLt v (if v = leftEnd e₂ then rightEnd e₂ else leftEnd e₂)
      (if v = leftEnd e₁ then rightEnd e₁ else leftEnd e₁)
  /-- Underlying graph of the dual diagram is a tree. -/
  isTree : (archGraphOf leftEnd rightEnd).IsTree

/-- Underlying tree graph of `D : DualDiagram n`. -/
def DualDiagram.graph {n : ℕ} (D : DualDiagram n) : SimpleGraph (Fin (n + 1)) :=
  archGraphOf D.leftEnd D.rightEnd

/-- Definitional unfolding of `DualDiagram.graph`. -/
theorem DualDiagram.graph_def {n : ℕ} (D : DualDiagram n) :
    D.graph = archGraphOf D.leftEnd D.rightEnd := by rfl

/-- Proof that `D.graph` is a tree. -/
theorem DualDiagram.isTree_graph {n : ℕ} (D : DualDiagram n) : D.graph.IsTree := by
  rw [DualDiagram.graph_def]; exact D.isTree

/-- Adjacency characterization for `D.graph`. -/
@[simp, grind =] theorem DualDiagram.graph_adj {n : ℕ} (D : DualDiagram n) (u v : Fin (n + 1)) :
    D.graph.Adj u v ↔
      ∃ e : Fin n, (D.leftEnd e = u ∧ D.rightEnd e = v) ∨
        (D.leftEnd e = v ∧ D.rightEnd e = u) := by
  rw [DualDiagram.graph_def, archGraphOf_adj]; refine ⟨And.right, ?_⟩
  rintro ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  exacts [⟨(D.lt e).ne, e, Or.inl ⟨rfl, rfl⟩⟩, ⟨(D.lt e).ne', e, Or.inr ⟨rfl, rfl⟩⟩]

/-- Opposite endpoint of dual arch `e` from vertex `v`. -/
def DualDiagram.otherEnd {n : ℕ} (D : DualDiagram n) (e : Fin n) (v : Fin (n + 1)) :
    Fin (n + 1) :=
  if v = D.leftEnd e then D.rightEnd e else D.leftEnd e

/-- Distinct edge labels in `DualDiagram n` correspond to distinct edges of `D.graph`. -/
theorem DualDiagram.edgeInj {n : ℕ} (D : DualDiagram n) {e₁ e₂ : Fin n} (hne : e₁ ≠ e₂) :
    s(D.leftEnd e₁, D.rightEnd e₁) ≠ s(D.leftEnd e₂, D.rightEnd e₂) := by
  wlog hlt : e₁ < e₂ with H
  · exact (H D hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  intro heq; rcases Sym2.eq_iff.mp heq with ⟨hl, hr⟩ | ⟨_, _⟩
  · have hccw := D.ccwDec (Or.inl rfl) (Or.inl hl) hlt
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_left_iff.mpr fun h ↦ absurd hl h,
      ← hr] at hccw
    exact ccwLt_irrefl _ _ hccw
  · have := D.lt e₁; have := D.lt e₂; omega

/-- Canonical edge bijection `Fin n ≃ D.graph.edgeSet` for a dual diagram. -/
noncomputable def DualDiagram.edgeEquiv {n : ℕ} (D : DualDiagram n) : Fin n ≃ D.graph.edgeSet := by
  classical
  refine Equiv.ofBijective
    (fun e ↦ ⟨s(D.leftEnd e, D.rightEnd e),
      D.graph.mem_edgeSet.mpr ((D.graph_adj _ _).mpr ⟨e, Or.inl ⟨rfl, rfl⟩⟩)⟩)
    ⟨fun _ _ h ↦ by_contra fun hne ↦ D.edgeInj hne (congrArg Subtype.val h), fun ⟨x, hx⟩ ↦ ?_⟩
  induction x using Sym2.inductionOn with | _ u v =>
  rw [D.graph.mem_edgeSet, D.graph_adj] at hx
  rcases hx with ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  exacts [⟨e, rfl⟩, ⟨e, Subtype.ext Sym2.eq_swap⟩]

/-- Underlying `Sym2` of `D.edgeEquiv e` is `s(D.leftEnd e, D.rightEnd e)`. -/
@[simp, grind =] theorem DualDiagram.edgeEquiv_apply_coe {n : ℕ} (D : DualDiagram n)
    (e : Fin n) : (D.edgeEquiv e : Sym2 (Fin (n + 1))) = s(D.leftEnd e, D.rightEnd e) := by rfl

/-- Finite type instance on `DualDiagram n`. -/
noncomputable instance instFintypeDualDiagram (n : ℕ) : Fintype (DualDiagram n) := by
  classical
  exact Fintype.ofInjective (fun D : DualDiagram n ↦ (D.leftEnd, D.rightEnd))
    (fun _ _ h ↦ DualDiagram.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

private def archGraphRevIso {n : ℕ} (L R : Fin n → Fin (n + 1)) :
    archGraphOf L R ≃g archGraphOf (fun e ↦ (R e).rev) (fun e ↦ (L e).rev) where
  toEquiv := finRevEquiv n
  map_rel_iff' {u v} := by
    simp only [archGraphOf_adj, finRevEquiv, Equiv.coe_fn_mk]
    rw [Fin.rev_injective.ne_iff]
    refine and_congr_right' (exists_congr fun e ↦ ?_)
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inr ⟨Fin.rev_injective h2, Fin.rev_injective h1⟩
      · exact Or.inl ⟨Fin.rev_injective h2, Fin.rev_injective h1⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inr ⟨congrArg Fin.rev h2, congrArg Fin.rev h1⟩
      · exact Or.inl ⟨congrArg Fin.rev h2, congrArg Fin.rev h1⟩

/-- Horizontal vertex-reversal equivalence `DualDiagram n ≃ ArchDiagram n` sending vertex `x` to
`x.rev` (mapping dual root `Fin.last n` to primal root `0` and reversing CCW order). -/
def dualReflectEquiv (n : ℕ) : DualDiagram n ≃ ArchDiagram n where
  toFun D :=
    { leftEnd := fun e ↦ (D.rightEnd e).rev
      rightEnd := fun e ↦ (D.leftEnd e).rev
      lt := fun e ↦ fin_rev_lt_rev.mpr (D.lt e)
      noncrossing := fun e₁ e₂ ⟨h1, h2, h3⟩ ↦ D.noncrossing e₂ e₁
        ⟨fin_rev_lt_rev.mp h3, fin_rev_lt_rev.mp h2, fin_rev_lt_rev.mp h1⟩
      ccwInc := fun {e₁ e₂ v} hv₁ hv₂ he ↦ by
        have hv₁' : v.rev = D.leftEnd e₁ ∨ v.rev = D.rightEnd e₁ :=
          hv₁.symm.imp (fun h ↦ by simpa using congrArg Fin.rev h)
            (fun h ↦ by simpa using congrArg Fin.rev h)
        have hv₂' : v.rev = D.leftEnd e₂ ∨ v.rev = D.rightEnd e₂ :=
          hv₂.symm.imp (fun h ↦ by simpa using congrArg Fin.rev h)
            (fun h ↦ by simpa using congrArg Fin.rev h)
        have hccw := D.ccwDec hv₁' hv₂' he
        have hw₁ : (if v.rev = D.leftEnd e₁ then D.rightEnd e₁ else D.leftEnd e₁) ≠ v.rev := by
          rcases hv₁' with h | h
          · rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h']; exact (h ▸ D.lt e₁).ne'
          · rw [ite_eq_right_iff.mpr fun h' ↦ absurd (h.symm.trans h') (D.lt e₁).ne']
            exact (h ▸ D.lt e₁).ne
        have hw₂ : (if v.rev = D.leftEnd e₂ then D.rightEnd e₂ else D.leftEnd e₂) ≠ v.rev := by
          rcases hv₂' with h | h
          · rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h']; exact (h ▸ D.lt e₂).ne'
          · rw [ite_eq_right_iff.mpr fun h' ↦ absurd (h.symm.trans h') (D.lt e₂).ne']
            exact (h ▸ D.lt e₂).ne
        rw [← ccwLt_rev hw₁ hw₂, Fin.rev_rev] at hccw
        have hif : ∀ e : Fin n, (v = (D.rightEnd e).rev ∨ v = (D.leftEnd e).rev) →
            (if v.rev = D.leftEnd e then D.rightEnd e else D.leftEnd e).rev =
              if v = (D.rightEnd e).rev then (D.leftEnd e).rev else (D.rightEnd e).rev := by
          intro e hve; rcases hve with rfl | rfl
          · rw [Fin.rev_rev, ite_eq_right_iff.mpr fun h ↦ absurd h (D.lt e).ne',
              ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          · rw [Fin.rev_rev, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
              ite_eq_right_iff.mpr fun h ↦ absurd (Fin.rev_injective h) (D.lt e).ne]
        rwa [hif e₁ hv₁, hif e₂ hv₂] at hccw
      isTree := (SimpleGraph.Iso.isTree_iff (archGraphRevIso D.leftEnd D.rightEnd)).mp D.isTree }
  invFun A :=
    { leftEnd := fun e ↦ (A.rightEnd e).rev
      rightEnd := fun e ↦ (A.leftEnd e).rev
      lt := fun e ↦ fin_rev_lt_rev.mpr (A.lt e)
      noncrossing := fun e₁ e₂ ⟨h1, h2, h3⟩ ↦ A.noncrossing e₂ e₁
        ⟨fin_rev_lt_rev.mp h3, fin_rev_lt_rev.mp h2, fin_rev_lt_rev.mp h1⟩
      ccwDec := fun {e₁ e₂ v} hv₁ hv₂ he ↦ by
        have hv₁' : v.rev = A.leftEnd e₁ ∨ v.rev = A.rightEnd e₁ :=
          hv₁.symm.imp (fun h ↦ by simpa using congrArg Fin.rev h)
            (fun h ↦ by simpa using congrArg Fin.rev h)
        have hv₂' : v.rev = A.leftEnd e₂ ∨ v.rev = A.rightEnd e₂ :=
          hv₂.symm.imp (fun h ↦ by simpa using congrArg Fin.rev h)
            (fun h ↦ by simpa using congrArg Fin.rev h)
        have hccw := A.ccwInc hv₁' hv₂' he
        have hw₁ : (if v.rev = A.leftEnd e₁ then A.rightEnd e₁ else A.leftEnd e₁) ≠ v.rev := by
          rcases hv₁' with h | h
          · rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h']; exact (h ▸ A.lt e₁).ne'
          · rw [ite_eq_right_iff.mpr fun h' ↦ absurd (h.symm.trans h') (A.lt e₁).ne']
            exact (h ▸ A.lt e₁).ne
        have hw₂ : (if v.rev = A.leftEnd e₂ then A.rightEnd e₂ else A.leftEnd e₂) ≠ v.rev := by
          rcases hv₂' with h | h
          · rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h']; exact (h ▸ A.lt e₂).ne'
          · rw [ite_eq_right_iff.mpr fun h' ↦ absurd (h.symm.trans h') (A.lt e₂).ne']
            exact (h ▸ A.lt e₂).ne
        rw [← ccwLt_rev hw₂ hw₁, Fin.rev_rev] at hccw
        have hif : ∀ e : Fin n, (v = (A.rightEnd e).rev ∨ v = (A.leftEnd e).rev) →
            (if v.rev = A.leftEnd e then A.rightEnd e else A.leftEnd e).rev =
              if v = (A.rightEnd e).rev then (A.leftEnd e).rev else (A.rightEnd e).rev := by
          intro e hve; rcases hve with rfl | rfl
          · rw [Fin.rev_rev, ite_eq_right_iff.mpr fun h ↦ absurd h (A.lt e).ne',
              ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          · rw [Fin.rev_rev, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
              ite_eq_right_iff.mpr fun h ↦ absurd (Fin.rev_injective h) (A.lt e).ne]
        rwa [hif e₁ hv₁, hif e₂ hv₂] at hccw
      isTree := (SimpleGraph.Iso.isTree_iff (archGraphRevIso A.leftEnd A.rightEnd)).mp A.isTree }
  left_inv D := DualDiagram.ext (funext fun _ ↦ Fin.rev_rev _) (funext fun _ ↦ Fin.rev_rev _)
  right_inv A := ArchDiagram.ext (funext fun _ ↦ Fin.rev_rev _) (funext fun _ ↦ Fin.rev_rev _)

/-- Left endpoint of `(dualReflectEquiv n).symm A`. -/
@[simp, grind =] theorem dualReflectEquiv_symm_leftEnd {n : ℕ} (A : ArchDiagram n) (e : Fin n) :
    ((dualReflectEquiv n).symm A).leftEnd e = (A.rightEnd e).rev := by rfl

/-- Right endpoint of `(dualReflectEquiv n).symm A`. -/
@[simp, grind =] theorem dualReflectEquiv_symm_rightEnd {n : ℕ} (A : ArchDiagram n) (e : Fin n) :
    ((dualReflectEquiv n).symm A).rightEnd e = (A.leftEnd e).rev := by rfl

/-- Skeletal tree extraction `DualDiagram n → EdgeLabelledTree n` rooted at `Fin.last n`. -/
noncomputable def dualToTree {n : ℕ} (D : DualDiagram n) : EdgeLabelledTree n :=
  ofConcreteRootedEdgeTree D.graph D.isTree_graph (Fin.last n) D.edgeEquiv

/-- Definitional unfolding of `dualToTree`. -/
theorem dualToTree_def {n : ℕ} (D : DualDiagram n) :
    dualToTree D = ofConcreteRootedEdgeTree D.graph D.isTree_graph (Fin.last n) D.edgeEquiv := by
  rfl

/-- Child endpoint `d(\bar{i})` of dual edge `\bar{i}` in `D : DualDiagram n` rooted at
`Fin.last n`. -/
noncomputable def dualChildEnd {n : ℕ} (D : DualDiagram n) (i : Fin n) : Fin (n + 1) :=
  cayleyPush D.graph D.isTree_graph (Fin.last n) D.edgeEquiv i

/-- Definitional unfolding of `dualChildEnd`. -/
theorem dualChildEnd_def {n : ℕ} (D : DualDiagram n) (i : Fin n) :
    dualChildEnd D i = cayleyPush D.graph D.isTree_graph (Fin.last n) D.edgeEquiv i := by rfl

/-- Every `dualChildEnd D i` is strictly less than `Fin.last n`. -/
theorem dualChildEnd_lt_last {n : ℕ} (D : DualDiagram n) (i : Fin n) :
    dualChildEnd D i < Fin.last n :=
  lt_of_le_of_ne (Fin.le_last _) (cayleyPush_ne_root D.graph D.isTree_graph (Fin.last n)
    D.edgeEquiv i)

/-- Injectivity of `dualChildEnd D : Fin n → Fin (n + 1)`. -/
theorem dualChildEnd_injective {n : ℕ} (D : DualDiagram n) :
    Function.Injective (dualChildEnd D) :=
  cayleyPush_injective D.graph D.isTree_graph (Fin.last n) D.edgeEquiv

/-- Skeletal tree extraction on `DualDiagram n` agrees with `archToTree` across
`dualReflectEquiv n`. -/
theorem dualToTree_eq_archToTree_reflect {n : ℕ} (D : DualDiagram n) :
    dualToTree D = archToTree (dualReflectEquiv n D) := by
  rw [dualToTree_def, archToTree_def]
  let A' := dualReflectEquiv n D
  let revIso : D.graph ≃g A'.graph :=
    { toEquiv := finRevEquiv n
      map_rel_iff' := fun {u v} ↦ by
        rw [D.graph_def, A'.graph_def]
        exact (archGraphRevIso D.leftEnd D.rightEnd).map_rel_iff }
  let φ := (ofConcreteRootedEdgeTreeIso D.graph D.isTree_graph (Fin.last n) D.edgeEquiv).trans
    revIso
  have hnone : φ none = 0 := by
    simp [φ, revIso, finRevEquiv]
  refine eq_ofConcreteRootedEdgeTree_of_iso A'.isTree_graph 0 A'.edgeEquiv φ hnone fun i ↦ ?_
  dsimp only [φ, revIso, finRevEquiv, RelIso.trans_apply]
  change (ofConcreteRootedEdgeTreeIso D.graph D.isTree_graph (Fin.last n) D.edgeEquiv (some i)).rev
    = cayleyPush A'.graph A'.isTree_graph 0 A'.edgeEquiv i
  rw [ofConcreteRootedEdgeTreeIso_apply, cayleyVertexEquiv_some, ← dualChildEnd_def]
  let hFA := A'.isTree_graph.isRootedForest_singleton (0 : Fin (n + 1))
  have hpar := isTree_forestParent_iso D.isTree_graph A'.isTree_graph revIso
    (Fin.rev_last n) (dualChildEnd D i)
  have hedgeD := cayleyPush_forestParent_mem_edge D.graph D.isTree_graph (Fin.last n)
    D.edgeEquiv i
  rw [← dualChildEnd_def, D.edgeEquiv_apply_coe] at hedgeD
  have hedgeA : (A'.edgeEquiv i : Sym2 (Fin (n + 1))) =
      s((dualChildEnd D i).rev, hFA.forestParent (dualChildEnd D i).rev) := by
    rw [A'.edgeEquiv_apply_coe]
    change s((D.rightEnd i).rev, (D.leftEnd i).rev) = _
    rw [Sym2.eq_swap]
    have hmap := congrArg (Sym2.map Fin.rev) hedgeD
    change s((D.leftEnd i).rev, (D.rightEnd i).rev) =
      s((dualChildEnd D i).rev,
        ((D.isTree_graph.isRootedForest_singleton (Fin.last n)).forestParent
          (dualChildEnd D i)).rev) at hmap
    exact hmap.trans (congrArg (fun z ↦ s((dualChildEnd D i).rev, z)) hpar.symm)
  have hne0 : (dualChildEnd D i).rev ≠ 0 := by
    rw [← Fin.rev_last n]; exact (finRevEquiv n).injective.ne (dualChildEnd_lt_last D i).ne
  have hsub : (⟨(dualChildEnd D i).rev, by simp [hne0]⟩ :
      {v : Fin (n + 1) // v ∉ ({0} : Set (Fin (n + 1)))}) =
      hFA.edgeEquivNonRoot (A'.edgeEquiv i) := by
    apply hFA.edgeEquivNonRoot.symm.injective; apply Subtype.ext
    rw [Equiv.symm_apply_apply, hFA.edgeEquivNonRoot_symm_apply, ← hedgeA]
  rw [cayleyPush_def]
  exact congrArg Subtype.val hsub

/-- Canonical equivalence `DualDiagram n ≃ EdgeLabelledTree n` (`\mathcal{D}_n ≃ \mathcal{E}_n`). -/
noncomputable def dualToTreeEquiv (n : ℕ) : DualDiagram n ≃ EdgeLabelledTree n where
  toFun := dualToTree
  invFun T := (dualReflectEquiv n).symm (archOfTree T)
  left_inv D := by
    dsimp only
    rw [dualToTree_eq_archToTree_reflect, archOfTree_archToTree, Equiv.symm_apply_apply]
  right_inv T := by
    dsimp only
    rw [dualToTree_eq_archToTree_reflect, Equiv.apply_symm_apply, archToTree_archOfTree]

/-- Forward evaluation of `dualToTreeEquiv n`. -/
@[simp, grind =] theorem dualToTreeEquiv_apply {n : ℕ} (D : DualDiagram n) :
    dualToTreeEquiv n D = dualToTree D := by rfl

/-- Inverse evaluation of `dualToTreeEquiv n`. -/
@[simp, grind =] theorem dualToTreeEquiv_symm_apply {n : ℕ} (T : EdgeLabelledTree n) :
    (dualToTreeEquiv n).symm T = (dualReflectEquiv n).symm (archOfTree T) := by rfl

/-- Cardinality of `DualDiagram n` equals `Fintype.card (ArchDiagram n)` for all `n : ℕ`. -/
theorem card_dualDiagram_eq_card_archDiagram (n : ℕ) :
    Fintype.card (DualDiagram n) = Fintype.card (ArchDiagram n) :=
  Fintype.card_congr (dualReflectEquiv n)

/-! ### 2. Planar Regions on `H_n`, Hasse Forest, and the Dual Map `\mathsc{dual}` -/

/-- Every vertex `x < Fin.last n` lies in the span of at least one arch of `A : ArchDiagram n`. -/
theorem ArchDiagram.exists_mem_span_of_lt_last {n : ℕ} (A : ArchDiagram n)
    {x : Fin (n + 1)} (hx : x < Fin.last n) : ∃ e : Fin n, x ∈ A.span e := by
  obtain ⟨w⟩ := A.isTree_graph.connected 0 (Fin.last n)
  have hstep : ∀ {u v : Fin (n + 1)} (p : A.graph.Walk u v),
      u ≤ x → ¬ (v ≤ x) → ∃ e : Fin n, x ∈ A.span e := by
    intro u v p
    induction p with
    | nil => intro hu hv; exact absurd hu hv
    | @cons a b _ hab rest ih =>
      intro ha hc
      by_cases hb : b ≤ x
      · exact ih hb hc
      · obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (A.graph_adj a b).mp hab
        · exact ⟨e, (A.mem_span e x).mpr ⟨ha, not_le.mp hb⟩⟩
        · exact (lt_asymm (A.lt e) (lt_of_le_of_lt ha (not_le.mp hb))).elim
  exact hstep w (Fin.zero_le x) (not_le.mpr hx)

/-- Uniqueness of the covering parent in `A.Covers`. -/
theorem ArchDiagram.covers_unique {n : ℕ} (A : ArchDiagram n) {p₁ p₂ i : Fin n}
    (h₁ : A.Covers p₁ i) (h₂ : A.Covers p₂ i) : p₁ = p₂ := by
  obtain ⟨hss₁, hno₁⟩ := (A.covers_iff p₁ i).mp h₁
  obtain ⟨hss₂, hno₂⟩ := (A.covers_iff p₂ i).mp h₂
  have hnd : ¬ Disjoint (A.span p₁) (A.span p₂) :=
    Set.not_disjoint_iff.mpr ⟨A.leftEnd i, hss₁.subset (A.leftEnd_mem_span i),
      hss₂.subset (A.leftEnd_mem_span i)⟩
  rcases A.span_subset_or_disjoint p₁ p₂ with hsub | hsub | hd
  · by_contra hne
    exact hno₂ ⟨p₁, hss₁, ssubset_iff_subset_ne.mpr ⟨hsub, (A.span_eq_iff p₁ p₂).not.mpr hne⟩⟩
  · by_contra hne
    exact hno₁ ⟨p₂, hss₂,
      ssubset_iff_subset_ne.mpr ⟨hsub, (A.span_eq_iff p₂ p₁).not.mpr (Ne.symm hne)⟩⟩
  · exact absurd hd hnd

/-- Every arch `i` with `A.span i ⊂ A.span q` is covered by some `p` with `A.span p ⊆ A.span q`. -/
theorem ArchDiagram.exists_covers_of_ssubset {n : ℕ} (A : ArchDiagram n) {i q : Fin n}
    (hq : A.span i ⊂ A.span q) : ∃ p : Fin n, A.Covers p i ∧ A.span p ⊆ A.span q := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun p ↦ A.span i ⊂ A.span p ∧ A.span p ⊆ A.span q
  obtain ⟨p, hpS, hpmin⟩ := S.exists_min_image (fun p ↦ (A.span p).ncard)
    ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq, Set.Subset.rfl⟩⟩
  obtain ⟨_, hip, hpq⟩ := Finset.mem_filter.mp hpS
  refine ⟨p, (A.covers_iff p i).mpr ⟨hip, fun ⟨l, hil, hlp⟩ ↦ ?_⟩, hpq⟩
  have hlS : l ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ l, hil, hlp.subset.trans hpq⟩
  exact not_lt_of_ge (hpmin l hlS) (Set.ncard_lt_ncard hlp (Set.toFinite _))

/-- Distinct arches covered by the same arch `p` have disjoint spans. -/
theorem ArchDiagram.disjoint_of_covers {n : ℕ} (A : ArchDiagram n) {p j₁ j₂ : Fin n}
    (h₁ : A.Covers p j₁) (h₂ : A.Covers p j₂) (hne : j₁ ≠ j₂) :
    Disjoint (A.span j₁) (A.span j₂) := by
  obtain ⟨hss₁, hno₁⟩ := (A.covers_iff p j₁).mp h₁
  obtain ⟨hss₂, hno₂⟩ := (A.covers_iff p j₂).mp h₂
  rcases A.span_subset_or_disjoint j₁ j₂ with hsub | hsub | hd
  · exact absurd ⟨j₂, ssubset_iff_subset_ne.mpr ⟨hsub, (A.span_eq_iff j₁ j₂).not.mpr hne⟩, hss₂⟩
      hno₁
  · exact absurd ⟨j₁,
      ssubset_iff_subset_ne.mpr ⟨hsub, (A.span_eq_iff j₂ j₁).not.mpr hne.symm⟩, hss₁⟩ hno₂
  · exact hd

/-- Every arch `i` of `A : ArchDiagram n` contains at least one point `x ∈ A.span i` not belonging
to any strict subspan `A.span j ⊂ A.span i`. -/
theorem ArchDiagram.exists_uncovered_in_span {n : ℕ} (A : ArchDiagram n) (i : Fin n) :
    ∃ x ∈ A.span i, ∀ j : Fin n, A.span j ⊂ A.span i → x ∉ A.span j := by
  classical
  by_contra hall
  push Not at hall
  have hcov : ∀ x ∈ A.span i, ∃ j : Fin n, A.Covers i j ∧ x ∈ A.span j := fun x hx ↦ by
    obtain ⟨j₀, hj₀, hxj₀⟩ := hall x hx
    let S : Finset (Fin n) := Finset.univ.filter fun j ↦ x ∈ A.span j ∧ A.span j ⊂ A.span i
    obtain ⟨j, hjS, hjmax⟩ := S.exists_max_image (fun j ↦ (A.span j).ncard)
      ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj₀, hj₀⟩⟩
    obtain ⟨_, hxj, hji⟩ := Finset.mem_filter.mp hjS
    refine ⟨j, (A.covers_iff i j).mpr ⟨hji, fun ⟨l, hjl, hli⟩ ↦ ?_⟩, hxj⟩
    have hlS : l ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjl.subset hxj, hli⟩
    exact not_lt_of_ge (hjmax l hlS) (Set.ncard_lt_ncard hjl (Set.toFinite _))
  have hwalk : ∀ (d : ℕ) (u : Fin (n + 1)), (A.rightEnd i).1 - u.1 = d →
      A.leftEnd i ≤ u → u ≤ A.rightEnd i →
      (∀ k : Fin n, A.Covers i k → ¬ (A.leftEnd k < u ∧ u < A.rightEnd k)) →
      ∃ w : A.graph.Walk u (A.rightEnd i), s(A.leftEnd i, A.rightEnd i) ∉ w.edges := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro u hd hlu hur hno
      rcases eq_or_lt_of_le hur with rfl | hlt
      · exact ⟨.nil, by simp⟩
      · obtain ⟨j, hjcov, huj⟩ := hcov u ((A.mem_span i u).mpr ⟨hlu, hlt⟩)
        obtain ⟨huj₁, huj₂⟩ := (A.mem_span j u).mp huj
        have hlj : A.leftEnd j = u :=
          le_antisymm huj₁ (not_lt.mp fun hlt_l ↦ hno j hjcov ⟨hlt_l, huj₂⟩)
        let u' := A.rightEnd j
        have hu'_le : u' ≤ A.rightEnd i := ((A.span_subset_iff j i).mp hjcov.ssubset.subset).2
        have hlt_u' : u < u' := hlj ▸ A.lt j
        have hd' : (A.rightEnd i).1 - u'.1 < d := by
          have := Fin.lt_def.mp hlt_u'; have := Fin.le_def.mp hu'_le; omega
        have hno' : ∀ k : Fin n, A.Covers i k → ¬ (A.leftEnd k < u' ∧ u' < A.rightEnd k) := by
          intro k hk ⟨hlk, hu'k⟩
          have hkj : k ≠ j := fun h ↦
            lt_irrefl u' (by dsimp [u'] at hu'k ⊢; rw [h] at hu'k; exact hu'k)
          let z := max u (A.leftEnd k)
          have hzj : z ∈ A.span j :=
            (A.mem_span j z).mpr ⟨hlj ▸ le_max_left _ _, max_lt hlt_u' hlk⟩
          have hzk : z ∈ A.span k :=
            (A.mem_span k z).mpr ⟨le_max_right _ _, lt_trans (max_lt hlt_u' hlk) hu'k⟩
          exact Set.disjoint_left.mp (A.disjoint_of_covers hjcov hk hkj.symm) hzj hzk
        obtain ⟨rest, hrest⟩ := ih _ hd' u' rfl (le_trans hlu hlt_u'.le) hu'_le hno'
        have hadj_j : A.graph.Adj u u' :=
          (A.graph_adj u u').mpr ⟨j, Or.inl ⟨hlj, rfl⟩⟩
        have hne_ij : s(u, u') ≠ s(A.leftEnd i, A.rightEnd i) := by
          rw [← hlj]; exact A.edgeInj (fun h ↦ hjcov.ssubset.ne (congrArg A.span h))
        refine ⟨.cons hadj_j rest, ?_⟩
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or]
        exact ⟨hne_ij.symm, hrest⟩
  obtain ⟨w, hw⟩ := hwalk _ (A.leftEnd i) rfl le_rfl (A.lt i).le fun k hk ⟨hlk, _⟩ ↦
    not_lt_of_ge ((A.span_subset_iff k i).mp hk.ssubset.subset).1 hlk
  let p := w.bypass
  have hp : p.IsPath := w.bypass_isPath
  have hadj_rl : A.graph.Adj (A.rightEnd i) (A.leftEnd i) :=
    (A.graph_adj _ _).mpr ⟨i, Or.inr ⟨rfl, rfl⟩⟩
  have hnot_p : s(A.rightEnd i, A.leftEnd i) ∉ p.edges := by
    rw [Sym2.eq_swap]; exact fun hm ↦ hw (w.edges_bypass_subset_edges hm)
  exact A.isTree_graph.isAcyclic (.cons hadj_rl p)
    ((SimpleGraph.Walk.cons_isCycle_iff p hadj_rl).mpr ⟨hp, hnot_p⟩)

private noncomputable def regionArch {n : ℕ} (A : ArchDiagram n)
    (x : {x : Fin (n + 1) // x ≠ Fin.last n}) : Fin n := by
  classical
  have hxlt : x.1 < Fin.last n := lt_of_le_of_ne (Fin.le_last x.1) x.2
  let S : Finset (Fin n) := Finset.univ.filter fun e ↦ x.1 ∈ A.span e
  have hne : S.Nonempty := by
    obtain ⟨e, he⟩ := A.exists_mem_span_of_lt_last hxlt
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩⟩
  exact (S.exists_min_image (fun e ↦ (A.span e).ncard) hne).choose

private lemma regionArch_spec {n : ℕ} (A : ArchDiagram n)
    (x : {x : Fin (n + 1) // x ≠ Fin.last n}) :
    x.1 ∈ A.span (regionArch A x) ∧
      ∀ e : Fin n, x.1 ∈ A.span e → A.span (regionArch A x) ⊆ A.span e := by
  classical
  have hxlt : x.1 < Fin.last n := lt_of_le_of_ne (Fin.le_last x.1) x.2
  let S : Finset (Fin n) := Finset.univ.filter fun e ↦ x.1 ∈ A.span e
  have hne : S.Nonempty := by
    obtain ⟨e, he⟩ := A.exists_mem_span_of_lt_last hxlt
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩⟩
  have hch := (S.exists_min_image (fun e ↦ (A.span e).ncard) hne).choose_spec
  change regionArch A x ∈ S ∧ _ at hch
  refine ⟨(Finset.mem_filter.mp hch.1).2, fun e he ↦ ?_⟩
  have hnd : ¬ Disjoint (A.span (regionArch A x)) (A.span e) :=
    Set.not_disjoint_iff.mpr ⟨x.1, (Finset.mem_filter.mp hch.1).2, he⟩
  rcases A.span_subset_or_disjoint (regionArch A x) e with hsub | hsub | hd
  · exact hsub
  · by_cases heq : e = regionArch A x
    · exact heq ▸ Set.Subset.rfl
    · have hss : A.span e ⊂ A.span (regionArch A x) :=
        ssubset_iff_subset_ne.mpr ⟨hsub, (A.span_eq_iff _ _).not.mpr heq⟩
      exact absurd (Set.ncard_lt_ncard hss (Set.toFinite _))
        (not_lt_of_ge (hch.2 e (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩)))
  · exact absurd hd hnd

private lemma regionArch_eq_iff {n : ℕ} (A : ArchDiagram n)
    (x : {x : Fin (n + 1) // x ≠ Fin.last n}) (i : Fin n) :
    regionArch A x = i ↔
      x.1 ∈ A.span i ∧ ∀ j : Fin n, A.span j ⊂ A.span i → x.1 ∉ A.span j := by
  obtain ⟨hx_mem, hx_min⟩ := regionArch_spec A x
  constructor
  · rintro rfl
    exact ⟨hx_mem, fun j hji hxj ↦ hji.not_subset (hx_min j hxj)⟩
  · rintro ⟨hxi, huncov⟩
    by_contra hne
    exact huncov (regionArch A x)
      (ssubset_iff_subset_ne.mpr ⟨hx_min i hxi, (A.span_eq_iff _ _).not.mpr hne⟩) hx_mem

/-- Bijection `Fin n ≃ {x : Fin (n + 1) // x ≠ Fin.last n}` mapping each arch `i` of `A` to the
unique point of `H_n \ {Fin.last n}` in the planar region directly below arch `i`. -/
noncomputable def regionBelowEquiv {n : ℕ} (A : ArchDiagram n) :
    Fin n ≃ {x : Fin (n + 1) // x ≠ Fin.last n} := by
  classical
  have hsurj : Function.Surjective (regionArch A) := fun i ↦ by
    obtain ⟨x, hxi, huncov⟩ := A.exists_uncovered_in_span i
    have hxne : x ≠ Fin.last n := (lt_of_lt_of_le ((A.mem_span i x).mp hxi).2 (Fin.le_last _)).ne
    exact ⟨⟨x, hxne⟩, (regionArch_eq_iff A ⟨x, hxne⟩ i).mpr ⟨hxi, huncov⟩⟩
  have hcard : Fintype.card {x : Fin (n + 1) // x ≠ Fin.last n} = Fintype.card (Fin n) := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_fin, Fintype.card_subtype_eq]
    omega
  exact (Equiv.ofBijective (regionArch A)
    ((Fintype.bijective_iff_surjective_and_card (regionArch A)).mpr ⟨hsurj, hcard⟩)).symm

private lemma regionArch_regionBelowEquiv {n : ℕ} (A : ArchDiagram n) (i : Fin n) :
    regionArch A (regionBelowEquiv A i) = i := by
  unfold regionBelowEquiv
  exact Equiv.ofBijective_apply_symm_apply (regionArch A) _ i

private lemma regionBelowEquiv_symm_apply {n : ℕ} (A : ArchDiagram n)
    (x : {x : Fin (n + 1) // x ≠ Fin.last n}) :
    (regionBelowEquiv A).symm x = regionArch A x := by
  unfold regionBelowEquiv
  rfl

/-- Point `regionBelow A i` of `H_n` lying in the planar region directly below arch `i` of `A`. -/
noncomputable def regionBelow {n : ℕ} (A : ArchDiagram n) (i : Fin n) : Fin (n + 1) :=
  (regionBelowEquiv A i).1

/-- `regionBelow A i` is strictly less than `Fin.last n`. -/
theorem regionBelow_lt_last {n : ℕ} (A : ArchDiagram n) (i : Fin n) :
    regionBelow A i < Fin.last n :=
  lt_of_le_of_ne (Fin.le_last _) (regionBelowEquiv A i).2

/-- `regionBelow A` is injective. -/
theorem regionBelow_injective {n : ℕ} (A : ArchDiagram n) : Function.Injective (regionBelow A) :=
  fun _ _ h ↦ (regionBelowEquiv A).injective (Subtype.ext h)

/-- Characterization of `regionBelow A i` as the unique uncovered vertex in `A.span i`. -/
theorem regionBelow_mem_and_uncovered {n : ℕ} (A : ArchDiagram n) (i : Fin n) :
    regionBelow A i ∈ A.span i ∧
      ∀ j : Fin n, A.span j ⊂ A.span i → regionBelow A i ∉ A.span j :=
  (regionArch_eq_iff A (regionBelowEquiv A i) i).mp (regionArch_regionBelowEquiv A i)

/-- Uniqueness characterization of `regionBelow A i`. -/
theorem eq_regionBelow_iff {n : ℕ} (A : ArchDiagram n) (x : Fin (n + 1)) (i : Fin n) :
    x = regionBelow A i ↔
      x ∈ A.span i ∧ ∀ j : Fin n, A.span j ⊂ A.span i → x ∉ A.span j := by
  constructor
  · rintro rfl; exact regionBelow_mem_and_uncovered A i
  · rintro ⟨hxi, huncov⟩
    have hxne : x ≠ Fin.last n := (lt_of_lt_of_le ((A.mem_span i x).mp hxi).2 (Fin.le_last _)).ne
    have h := (regionArch_eq_iff A ⟨x, hxne⟩ i).mpr ⟨hxi, huncov⟩
    rw [← regionBelowEquiv_symm_apply] at h
    exact congrArg Subtype.val ((regionBelowEquiv A).symm_apply_eq.mp h)

/-- `regionBelow A k` belongs to `A.span i` if and only if `A.span k ⊆ A.span i`. -/
theorem regionBelow_mem_span_iff {n : ℕ} (A : ArchDiagram n) (i k : Fin n) :
    regionBelow A k ∈ A.span i ↔ A.span k ⊆ A.span i := by
  constructor
  · intro hmem
    have hk : regionArch A (regionBelowEquiv A k) = k := regionArch_regionBelowEquiv A k
    exact hk ▸ (regionArch_spec A (regionBelowEquiv A k)).2 i hmem
  · exact fun hsub ↦ hsub (regionBelow_mem_and_uncovered A k).1

/-- Point `regionAbove A i` of `H_n` lying in the planar region directly above arch `i` of `A`
(`regionBelow A p` if `A.Covers p i`, and `Fin.last n` if `i` is span-maximal). -/
noncomputable def regionAbove {n : ℕ} (A : ArchDiagram n) (i : Fin n) : Fin (n + 1) := by
  classical
  exact if hp : ∃ p : Fin n, A.Covers p i then regionBelow A hp.choose else Fin.last n

private noncomputable def hasseParentMap {n : ℕ} (A : ArchDiagram n) :
    Option (Fin n) → Option (Fin n)
  | none => none
  | some i => by
    classical
    exact if hp : ∃ p : Fin n, A.Covers p i then some hp.choose else none

private lemma hasseParentMap_reaches_none {n : ℕ} (A : ArchDiagram n) (v : Option (Fin n)) :
    ∃ k : ℕ, (hasseParentMap A)^[k] v = none := by
  classical
  suffices ∀ (d : ℕ) (x : Option (Fin n)),
      (match x with | none => 0 | some i => n + 1 - (A.span i).ncard) ≤ d →
      ∃ k : ℕ, (hasseParentMap A)^[k] x = none from
    this (n + 1) v (by cases v <;> dsimp <;> omega)
  intro d
  induction d with
  | zero =>
    intro x hx
    cases x with
    | none => exact ⟨0, rfl⟩
    | some i =>
      dsimp at hx
      have hle : (A.span i).ncard ≤ n := by
        rw [A.ncard_span]; have := (A.rightEnd i).2; omega
      omega
  | succ d ih =>
    intro x hx
    cases x with
    | none => exact ⟨0, rfl⟩
    | some i =>
      by_cases hp : ∃ p : Fin n, A.Covers p i
      · have hstep : hasseParentMap A (some i) = some hp.choose := by
          dsimp [hasseParentMap]; split_ifs; rfl
        have hlt : (A.span i).ncard < (A.span hp.choose).ncard :=
          Set.ncard_lt_ncard hp.choose_spec.ssubset (Set.toFinite _)
        have hpos : 1 ≤ (A.span i).ncard := by
          rw [A.ncard_span]; have := Fin.lt_def.mp (A.lt i); omega
        obtain ⟨k, hk⟩ := ih (some hp.choose) (by dsimp at hx ⊢; omega)
        exact ⟨k + 1, by rw [Function.iterate_succ_apply, hstep, hk]⟩
      · have hstep : hasseParentMap A (some i) = none := by
          dsimp [hasseParentMap]; split_ifs; rfl
        exact ⟨1, hstep⟩

/-- Edge-labelled tree `hasseEdgeTree A : EdgeLabelledTree n` whose parent map is
`hasseParentMap A`. -/
noncomputable def hasseEdgeTree {n : ℕ} (A : ArchDiagram n) : EdgeLabelledTree n :=
  let T := (SimpleGraph.rootedTreeEquivParentMap (none : Option (Fin n))).symm
    ⟨hasseParentMap A, rfl, hasseParentMap_reaches_none A⟩
  ⟨T.1, T.2⟩

/-- Hasse forest `hasseForest A : RootedForestN n` of `(Fin n, A.span · ⊆ A.span ·)`. -/
noncomputable def hasseForest {n : ℕ} (A : ArchDiagram n) : RootedForestN n :=
  cayleyEquiv n (hasseEdgeTree A)

private lemma hasseEdgeTree_forestParent {n : ℕ} (A : ArchDiagram n) (x : Option (Fin n)) :
    ((hasseEdgeTree A).isTree.isRootedForest_singleton none).forestParent x =
      hasseParentMap A x := by
  let T := hasseEdgeTree A
  let hFT := T.isTree.isRootedForest_singleton (none : Option (Fin n))
  have hr : hFT.rootOf x = none := Set.mem_singleton_iff.mp (hFT.rootOf_mem_roots x)
  have heq : hFT.forestParent x = T.isTree.rootParent none x := by
    rw [hFT.forestParent_eq_iff, hr, ← T.isTree.rootParent_eq_iff]
  have hrt := congrArg Subtype.val ((SimpleGraph.rootedTreeEquivParentMap
    (none : Option (Fin n))).apply_symm_apply
      ⟨hasseParentMap A, rfl, hasseParentMap_reaches_none A⟩)
  exact heq.trans (congrFun hrt x)

/-- Child characterization at `none` in `hasseEdgeTree A`. -/
theorem hasseEdgeTree_isChild_none {n : ℕ} (A : ArchDiagram n) (j : Fin n) :
    ((hasseEdgeTree A).isTree.isRootedForest_singleton none).IsChild none (some j) ↔
      ¬ ∃ q : Fin n, A.span j ⊂ A.span q := by
  classical
  rw [SimpleGraph.IsRootedForest.isChild_iff, hasseEdgeTree_forestParent]
  simp only [Set.mem_singleton_iff, reduceCtorEq, not_false_eq_true, true_and, hasseParentMap]
  split_ifs with hp
  · exact iff_of_false (by simp) (not_not.mpr ⟨hp.choose, hp.choose_spec.ssubset⟩)
  · exact iff_of_true rfl fun ⟨q, hq⟩ ↦ hp ⟨_, (A.exists_covers_of_ssubset hq).choose_spec.1⟩

/-- Child characterization between `some p` and `some j` in `hasseEdgeTree A`. -/
theorem hasseEdgeTree_isChild_some {n : ℕ} (A : ArchDiagram n) (p j : Fin n) :
    ((hasseEdgeTree A).isTree.isRootedForest_singleton none).IsChild (some p) (some j) ↔
      A.Covers p j := by
  classical
  rw [SimpleGraph.IsRootedForest.isChild_iff, hasseEdgeTree_forestParent]
  simp only [Set.mem_singleton_iff, reduceCtorEq, not_false_eq_true, true_and, hasseParentMap]
  split_ifs with hp
  · simp only [Option.some.injEq]
    exact ⟨fun h ↦ h ▸ hp.choose_spec, fun hc ↦ A.covers_unique hp.choose_spec hc⟩
  · exact iff_of_false (by simp) fun hc ↦ hp ⟨p, hc⟩

/-- Directed child relation in `hasseForest A` coincides with `A.Covers`. -/
@[grind =] theorem hasseForest_isChild_iff {n : ℕ} (A : ArchDiagram n) (p j : Fin n) :
    (hasseForest A).2.IsChild p j ↔ A.Covers p j := by
  rw [hasseForest, ← edgeTree_isChild_some_iff, hasseEdgeTree_isChild_some]

/-- Root membership in `hasseForest A` characterizes span-maximal arches of `A`. -/
theorem hasseForest_mem_roots_iff {n : ℕ} (A : ArchDiagram n) (j : Fin n) :
    j ∈ (hasseForest A).1.2 ↔ ¬ ∃ q : Fin n, A.span j ⊂ A.span q := by
  rw [hasseForest, cayleyEquiv_apply_mem_roots, ← hasseEdgeTree_isChild_none]
  let hFT := (hasseEdgeTree A).isTree.isRootedForest_singleton (none : Option (Fin n))
  refine ⟨fun hadj ↦ ?_, fun hc ↦ hc.adj⟩
  rcases (isRootedForest_adj_iff_isChild hFT).mp hadj with hc | hc
  exacts [hc, absurd rfl hc.notMem_roots]

/-- Ancestor relation on `some`-vertices of `hasseEdgeTree A` coincides with `A.span j ⊆ A.span i`.
-/
theorem hasseEdgeTree_isAncestor_some_iff {n : ℕ} (A : ArchDiagram n) (i j : Fin n) :
    ((hasseEdgeTree A).isTree.isRootedForest_singleton none).IsAncestor (some i) (some j) ↔
      A.span j ⊆ A.span i := by
  let hFT := (hasseEdgeTree A).isTree.isRootedForest_singleton (none : Option (Fin n))
  constructor
  · intro hanc
    obtain ⟨k, hk⟩ := (hFT.isAncestor_iff _ _).mp hanc
    clear hanc
    induction k generalizing j with
    | zero => exact Option.some.inj hk ▸ Set.Subset.rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply] at hk
      by_cases hp : ∃ p : Fin n, A.Covers p j
      · have hpar : hFT.forestParent (some j) = some hp.choose :=
          (hasseEdgeTree_isChild_some A hp.choose j).mpr hp.choose_spec |>.forestParent_eq
        rw [hpar] at hk
        exact hp.choose_spec.ssubset.subset.trans (ih hp.choose hk)
      · have hpar : hFT.forestParent (some j) = none :=
          (hasseEdgeTree_isChild_none A j).mpr
            (fun ⟨q, hq⟩ ↦ hp ⟨_, (A.exists_covers_of_ssubset hq).choose_spec.1⟩) |>.forestParent_eq
        rw [hpar,
          Function.iterate_fixed (hFT.forestParent_of_mem_roots (Set.mem_singleton _))] at hk
        cases hk
  · intro hsub
    suffices ∀ d (m : Fin n), (A.span i).ncard - (A.span m).ncard ≤ d →
        A.span m ⊆ A.span i → hFT.IsAncestor (some i) (some m) from
      this n j (by rw [A.ncard_span]; have := (A.rightEnd i).2; omega) hsub
    intro d
    induction d with
    | zero =>
      intro m hd hmi
      by_cases hmeq : m = i
      · exact hmeq ▸ hFT.isAncestor_refl _
      · have hss : A.span m ⊂ A.span i :=
          ssubset_iff_subset_ne.mpr ⟨hmi, (A.span_eq_iff _ _).not.mpr hmeq⟩
        have := Set.ncard_lt_ncard hss (Set.toFinite _)
        omega
    | succ d ih =>
      intro m hd hmi
      by_cases hmeq : m = i
      · exact hmeq ▸ hFT.isAncestor_refl _
      · have hss : A.span m ⊂ A.span i :=
          ssubset_iff_subset_ne.mpr ⟨hmi, (A.span_eq_iff _ _).not.mpr hmeq⟩
        obtain ⟨p, hpm, hpi⟩ := A.exists_covers_of_ssubset hss
        have hlt := Set.ncard_lt_ncard hpm.ssubset (Set.toFinite _)
        have hc : hFT.IsChild (some p) (some m) := (hasseEdgeTree_isChild_some A p m).mpr hpm
        exact (ih p (by omega) hpi).trans hc.isAncestor

/-- Ancestor relation in `hasseForest A` coincides with span inclusion `A.span j ⊆ A.span i`. -/
theorem hasseForest_isAncestor_iff {n : ℕ} (A : ArchDiagram n) (i j : Fin n) :
    (hasseForest A).2.IsAncestor i j ↔ A.span j ⊆ A.span i := by
  suffices ∀ (d : ℕ) (m : Fin n), (hasseForest A).2.hookLength m = d →
      ((hasseForest A).2.IsAncestor m j ↔ A.span j ⊆ A.span m) from
    this ((hasseForest A).2.hookLength i) i rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro m hd
    rw [(hasseForest A).2.isAncestor_iff_eq_or_exists_isChild]
    constructor
    · rintro (rfl | ⟨v, hmv, hvj⟩)
      · exact Set.Subset.rfl
      · have hlt : (hasseForest A).2.hookLength v < d :=
          hd ▸ hookLength_lt_of_isChild (hasseForest A).2 hmv
        exact ((ih _ hlt v rfl).mp hvj).trans
          ((hasseForest_isChild_iff A m v).mp hmv).ssubset.subset
    · intro hsub
      by_cases hmj : m = j
      · exact Or.inl hmj
      · right
        classical
        have hss : A.span j ⊂ A.span m :=
          ssubset_iff_subset_ne.mpr ⟨hsub, (A.span_eq_iff j m).not.mpr (Ne.symm hmj)⟩
        let S : Finset (Fin n) := Finset.univ.filter fun v ↦
          A.span j ⊆ A.span v ∧ A.span v ⊂ A.span m
        obtain ⟨v, hvS, hvmax⟩ := S.exists_max_image (fun v ↦ (A.span v).ncard)
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, Set.Subset.rfl, hss⟩⟩
        obtain ⟨_, hjv, hvm⟩ := Finset.mem_filter.mp hvS
        have hcov_mv : A.Covers m v := (A.covers_iff m v).mpr ⟨hvm, fun ⟨l, hvl, hlm⟩ ↦ by
          have hlS : l ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ l, hjv.trans hvl.subset, hlm⟩
          exact not_lt_of_ge (hvmax l hlS) (Set.ncard_lt_ncard hvl (Set.toFinite _))⟩
        have hmv : (hasseForest A).2.IsChild m v := (hasseForest_isChild_iff A m v).mpr hcov_mv
        have hlt : (hasseForest A).2.hookLength v < d :=
          hd ▸ hookLength_lt_of_isChild (hasseForest A).2 hmv
        exact ⟨v, hmv, (ih _ hlt v rfl).mpr hjv⟩

/-- Partition-chain label monotonicity: if pairwise-disjoint spans satisfying `Q` cover `[a, b)`
inside `[a, b)`, then `A.rightEnd k₁ ≤ A.leftEnd k₂` implies `k₂ < k₁`. -/
theorem arch_partition_label_gt {n : ℕ} (A : ArchDiagram n) {a b : Fin (n + 1)}
    {Q : Fin n → Prop}
    (hcov : ∀ x : Fin (n + 1), a ≤ x → x < b → ∃ k : Fin n, Q k ∧ x ∈ A.span k)
    (hsub : ∀ k : Fin n, Q k → a ≤ A.leftEnd k ∧ A.rightEnd k ≤ b)
    (hdisj : ∀ k₁ k₂ : Fin n, Q k₁ → Q k₂ → k₁ ≠ k₂ → Disjoint (A.span k₁) (A.span k₂)) :
    ∀ {k₁ k₂ : Fin n}, Q k₁ → Q k₂ → A.rightEnd k₁ ≤ A.leftEnd k₂ → k₂ < k₁ := by
  suffices ∀ (d : ℕ) {k₁ k₂ : Fin n}, (A.leftEnd k₂).1 - (A.rightEnd k₁).1 = d →
      Q k₁ → Q k₂ → A.rightEnd k₁ ≤ A.leftEnd k₂ → k₂ < k₁ from
    fun {k₁ k₂} h₁ h₂ hle ↦ this _ rfl h₁ h₂ hle
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro k₁ k₂ hd hQ₁ hQ₂ hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · let v := A.rightEnd k₁
      have hlv : A.leftEnd k₁ < v := A.lt k₁
      have hvr : v < A.rightEnd k₂ := by dsimp [v]; rw [heq]; exact A.lt k₂
      have hccw_true : ccwLt v (A.rightEnd k₂) (A.leftEnd k₁) :=
        (ccwLt_iff_of_ne hvr.ne' hlv.ne).mpr (Or.inl ⟨hvr, hlv⟩)
      have hne : k₁ ≠ k₂ := fun h ↦ lt_irrefl (A.leftEnd k₂) (by
        have hlt₁ := A.lt k₁; rw [heq, h] at hlt₁; exact hlt₁)
      rcases lt_or_gt_of_ne hne with hklt | hkgt
      · have hccw := A.ccwInc_otherEnd (Or.inr rfl) (Or.inl heq) hklt
        rw [A.otherEnd_rightEnd, heq, A.otherEnd_leftEnd, ← heq] at hccw
        exact absurd hccw (ccwLt_asymm hccw_true)
      · exact hkgt
    · have hua : a ≤ A.rightEnd k₁ := le_trans (hsub k₁ hQ₁).1 (A.lt k₁).le
      have hub : A.rightEnd k₁ < b := lt_trans hlt (lt_of_lt_of_le (A.lt k₂) (hsub k₂ hQ₂).2)
      obtain ⟨m, hQm, hm_mem⟩ := hcov (A.rightEnd k₁) hua hub
      obtain ⟨hm₁, hm₂⟩ := (A.mem_span m (A.rightEnd k₁)).mp hm_mem
      have hmk₁ : m ≠ k₁ := fun h ↦ A.rightEnd_notMem_span k₁ (h ▸ hm_mem)
      have hlm : A.rightEnd k₁ = A.leftEnd m := by
        apply le_antisymm _ hm₁
        by_contra hgt; push Not at hgt
        let z := max (A.leftEnd k₁) (A.leftEnd m)
        have hz₁ : z ∈ A.span k₁ := (A.mem_span k₁ z).mpr ⟨le_max_left _ _, max_lt (A.lt k₁) hgt⟩
        have hz₂ : z ∈ A.span m :=
          (A.mem_span m z).mpr ⟨le_max_right _ _,
            max_lt (lt_trans (A.lt k₁) hm₂) (lt_trans hgt hm₂)⟩
        exact Set.disjoint_left.mp (hdisj k₁ m hQ₁ hQm hmk₁.symm) hz₁ hz₂
      have hmk₂ : m ≠ k₂ := fun h ↦ not_le_of_gt hlt (h ▸ hm₁)
      have hrm : A.rightEnd m ≤ A.leftEnd k₂ := by
        by_contra hgt; push Not at hgt
        have hzm : A.leftEnd k₂ ∈ A.span m :=
          (A.mem_span m (A.leftEnd k₂)).mpr ⟨le_trans hm₁ hlt.le, hgt⟩
        exact Set.disjoint_left.mp (hdisj m k₂ hQm hQ₂ hmk₂) hzm (A.leftEnd_mem_span k₂)
      have hd_pos : 0 < d := by have := Fin.lt_def.mp hlt; omega
      have hm_lt_k₁ : m < k₁ :=
        ih 0 hd_pos (by rw [← hlm, Nat.sub_self]) hQ₁ hQm hlm.le
      have hd_m : (A.leftEnd k₂).1 - (A.rightEnd m).1 < d := by
        have := Fin.lt_def.mp (A.lt m); have := Fin.le_def.mp hrm; rw [hlm] at hd; omega
      exact lt_trans (ih _ hd_m rfl hQm hQ₂ hrm) hm_lt_k₁

private lemma arch_max_partition {n : ℕ} (A : ArchDiagram n) :
    let Q := fun k : Fin n ↦ ¬ ∃ p : Fin n, A.span k ⊂ A.span p
    (∀ x : Fin (n + 1), 0 ≤ x → x < Fin.last n → ∃ k : Fin n, Q k ∧ x ∈ A.span k) ∧
      (∀ k : Fin n, Q k → 0 ≤ A.leftEnd k ∧ A.rightEnd k ≤ Fin.last n) ∧
      (∀ k₁ k₂ : Fin n, Q k₁ → Q k₂ → k₁ ≠ k₂ → Disjoint (A.span k₁) (A.span k₂)) := by
  classical
  refine ⟨fun x _ hx ↦ ?_, fun k _ ↦ ⟨Fin.zero_le _, Fin.le_last _⟩, fun k₁ k₂ h₁ h₂ hne ↦ ?_⟩
  · obtain ⟨e₀, he₀⟩ := A.exists_mem_span_of_lt_last hx
    let S : Finset (Fin n) := Finset.univ.filter fun e ↦ x ∈ A.span e
    obtain ⟨k, hkS, hkmax⟩ := S.exists_max_image (fun e ↦ (A.span e).ncard)
      ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₀⟩⟩
    refine ⟨k, fun ⟨p, hkp⟩ ↦ ?_, (Finset.mem_filter.mp hkS).2⟩
    have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hkp.subset (Finset.mem_filter.mp hkS).2⟩
    exact not_lt_of_ge (hkmax p hpS) (Set.ncard_lt_ncard hkp (Set.toFinite _))
  · rcases A.span_subset_or_disjoint k₁ k₂ with hsub | hsub | hd
    · exact absurd ⟨k₂, ssubset_iff_subset_ne.mpr ⟨hsub, (A.span_eq_iff _ _).not.mpr hne⟩⟩ h₁
    · exact absurd ⟨k₁, ssubset_iff_subset_ne.mpr ⟨hsub, (A.span_eq_iff _ _).not.mpr hne.symm⟩⟩ h₂
    · exact hd

private lemma exists_covered_by_of_ssubset {n : ℕ} (A : ArchDiagram n) {j₀ i : Fin n}
    (hj₀ : A.span j₀ ⊂ A.span i) :
    ∃ k : Fin n, A.Covers i k ∧ A.span j₀ ⊆ A.span k := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun k ↦ A.span j₀ ⊆ A.span k ∧ A.span k ⊂ A.span i
  obtain ⟨k, hkS, hkmax⟩ := S.exists_max_image (fun k ↦ (A.span k).ncard)
    ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, Set.Subset.rfl, hj₀⟩⟩
  obtain ⟨_, hj₀k, hki⟩ := Finset.mem_filter.mp hkS
  refine ⟨k, (A.covers_iff i k).mpr ⟨hki, fun ⟨l, hkl, hli⟩ ↦ ?_⟩, hj₀k⟩
  have hlS : l ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ l, hj₀k.trans hkl.subset, hli⟩
  exact not_lt_of_ge (hkmax l hlS) (Set.ncard_lt_ncard hkl (Set.toFinite _))

/-- Partition of `[A.leftEnd i, regionBelow A i)` by arches covered by `i` to the left of
`regionBelow A i`. -/
theorem arch_left_children_partition {n : ℕ} (A : ArchDiagram n) (i : Fin n) :
    let d := regionBelow A i
    let Q := fun k : Fin n ↦ A.Covers i k ∧ A.rightEnd k ≤ d
    (∀ x : Fin (n + 1), A.leftEnd i ≤ x → x < d → ∃ k : Fin n, Q k ∧ x ∈ A.span k) ∧
      (∀ k : Fin n, Q k → A.leftEnd i ≤ A.leftEnd k ∧ A.rightEnd k ≤ d) ∧
      (∀ k₁ k₂ : Fin n, Q k₁ → Q k₂ → k₁ ≠ k₂ → Disjoint (A.span k₁) (A.span k₂)) := by
  classical
  let d := regionBelow A i
  obtain ⟨hd_mem, hd_uncov⟩ := regionBelow_mem_and_uncovered A i
  obtain ⟨_, hd₂⟩ := (A.mem_span i d).mp hd_mem
  refine ⟨fun x hlx hxd ↦ ?_,
    fun k hk ↦ ⟨((A.span_subset_iff k i).mp hk.1.ssubset.subset).1, hk.2⟩,
    fun k₁ k₂ h₁ h₂ hne ↦ A.disjoint_of_covers h₁.1 h₂.1 hne⟩
  have hxi : x ∈ A.span i := (A.mem_span i x).mpr ⟨hlx, lt_trans hxd hd₂⟩
  have hx_ne : x ≠ d := hxd.ne
  have hnot_uncov : ∃ j₀ : Fin n, A.span j₀ ⊂ A.span i ∧ x ∈ A.span j₀ := by
    by_contra h; push Not at h
    exact hx_ne ((eq_regionBelow_iff A x i).mpr ⟨hxi, h⟩)
  obtain ⟨j₀, hj₀, hxj₀⟩ := hnot_uncov
  obtain ⟨k, hki, hj₀k⟩ := exists_covered_by_of_ssubset A hj₀
  have hxk : x ∈ A.span k := Set.mem_of_subset_of_mem hj₀k hxj₀
  obtain ⟨hxk₁, _⟩ := (A.mem_span k x).mp hxk
  have hrk : A.rightEnd k ≤ d := not_lt.mp fun hdr ↦
    hd_uncov k hki.ssubset ((A.mem_span k d).mpr ⟨le_trans hxk₁ hxd.le, hdr⟩)
  exact ⟨k, ⟨hki, hrk⟩, hxk⟩

/-- Partition of `[regionBelow A i + 1, A.rightEnd i)` by arches covered by `i` to the right of
`regionBelow A i`. -/
theorem arch_right_children_partition {n : ℕ} (A : ArchDiagram n) (i : Fin n)
    (hd_lt : (regionBelow A i).1 + 1 ≤ (A.rightEnd i).1) :
    let d1 : Fin (n + 1) := ⟨(regionBelow A i).1 + 1,
      lt_of_le_of_lt hd_lt (A.rightEnd i).2⟩
    let Q := fun k : Fin n ↦ A.Covers i k ∧ d1 ≤ A.leftEnd k
    (∀ x : Fin (n + 1), d1 ≤ x → x < A.rightEnd i → ∃ k : Fin n, Q k ∧ x ∈ A.span k) ∧
      (∀ k : Fin n, Q k → d1 ≤ A.leftEnd k ∧ A.rightEnd k ≤ A.rightEnd i) ∧
      (∀ k₁ k₂ : Fin n, Q k₁ → Q k₂ → k₁ ≠ k₂ → Disjoint (A.span k₁) (A.span k₂)) := by
  classical
  let d := regionBelow A i
  let d1 : Fin (n + 1) := ⟨d.1 + 1, lt_of_le_of_lt hd_lt (A.rightEnd i).2⟩
  obtain ⟨hd_mem, hd_uncov⟩ := regionBelow_mem_and_uncovered A i
  obtain ⟨hd₁, _⟩ := (A.mem_span i d).mp hd_mem
  refine ⟨fun x hd1x hxr ↦ ?_,
    fun k hk ↦ ⟨hk.2, ((A.span_subset_iff k i).mp hk.1.ssubset.subset).2⟩,
    fun k₁ k₂ h₁ h₂ hne ↦ A.disjoint_of_covers h₁.1 h₂.1 hne⟩
  have hdx : d < x := Fin.lt_def.mpr (by have := Fin.le_def.mp hd1x; dsimp [d1] at this; omega)
  have hxi : x ∈ A.span i := (A.mem_span i x).mpr ⟨le_trans hd₁ hdx.le, hxr⟩
  have hnot_uncov : ∃ j₀ : Fin n, A.span j₀ ⊂ A.span i ∧ x ∈ A.span j₀ := by
    by_contra h; push Not at h
    exact hdx.ne' ((eq_regionBelow_iff A x i).mpr ⟨hxi, h⟩)
  obtain ⟨j₀, hj₀, hxj₀⟩ := hnot_uncov
  obtain ⟨k, hki, hj₀k⟩ := exists_covered_by_of_ssubset A hj₀
  have hxk : x ∈ A.span k := Set.mem_of_subset_of_mem hj₀k hxj₀
  obtain ⟨_, hxk₂⟩ := (A.mem_span k x).mp hxk
  have hlk : d < A.leftEnd k := not_le.mp fun hld ↦
    hd_uncov k hki.ssubset ((A.mem_span k d).mpr ⟨hld, lt_trans hdx hxk₂⟩)
  exact ⟨k, ⟨hki, Fin.le_def.mpr (by have := Fin.lt_def.mp hlk; dsimp [d1]; omega)⟩, hxk⟩

/-- Children `j` covered by `i` in `A` split by label comparison with `i` according to whether
`A.span j` lies strictly left or strictly right of `regionBelow A i`. -/
theorem ArchDiagram.covers_lt_iff_rightEnd_le_regionBelow {n : ℕ} (A : ArchDiagram n)
    {i j : Fin n} (hc : A.Covers i j) :
    (j < i ↔ A.rightEnd j ≤ regionBelow A i) ∧
      (i < j ↔ regionBelow A i < A.leftEnd j) := by
  let d := regionBelow A i
  obtain ⟨hd_mem, hd_uncov⟩ := regionBelow_mem_and_uncovered A i
  obtain ⟨hd₁, hd₂⟩ := (A.mem_span i d).mp hd_mem
  have hd_not : d ∉ A.span j := hd_uncov j hc.ssubset
  have hsplit : A.rightEnd j ≤ d ∨ d < A.leftEnd j := by
    rcases le_or_gt (A.rightEnd j) d with hr | hr
    · exact Or.inl hr
    · exact Or.inr (not_le.mp fun hl ↦ hd_not ((A.mem_span j d).mpr ⟨hl, hr⟩))
  have hleft_lt : A.rightEnd j ≤ d → j < i := fun hrj ↦ by
    obtain ⟨hcov, hsub, hdisj⟩ := arch_left_children_partition A i
    have hlt_ld : A.leftEnd i < d := lt_of_le_of_lt
      ((A.span_subset_iff j i).mp hc.ssubset.subset).1 (lt_of_lt_of_le (A.lt j) hrj)
    obtain ⟨k_L, hkL_Q, hkL_mem⟩ := hcov (A.leftEnd i) le_rfl hlt_ld
    have hl_eq : A.leftEnd k_L = A.leftEnd i :=
      le_antisymm ((A.mem_span k_L _).mp hkL_mem).1 (hsub k_L hkL_Q).1
    have hr_lt : A.rightEnd k_L < A.rightEnd i := lt_of_le_of_lt hkL_Q.2 hd₂
    have hkL_lt_i : k_L < i := by
      by_contra hge
      have hccw := A.ccwInc_otherEnd (Or.inl rfl) (Or.inl hl_eq.symm)
        (lt_of_le_of_ne (not_lt.mp hge) (fun h ↦ lt_irrefl _ (h ▸ hr_lt)))
      rw [A.otherEnd_leftEnd, ← hl_eq, A.otherEnd_leftEnd, hl_eq] at hccw
      rw [ccwLt_iff_of_ne (A.lt i).ne' (hl_eq ▸ A.lt k_L).ne'] at hccw
      rcases hccw with ⟨_, hbad⟩ | ⟨_, hbad⟩
      · exact not_lt_of_gt (hl_eq ▸ A.lt k_L) hbad
      · exact not_lt_of_gt hr_lt hbad
    by_cases hjk : j = k_L
    · exact hjk ▸ hkL_lt_i
    · have hk_right : A.rightEnd k_L ≤ A.leftEnd j := by
        by_contra hgt; push Not at hgt
        have hzk : A.leftEnd j ∈ A.span k_L :=
          (A.mem_span k_L _).mpr ⟨hl_eq ▸ ((A.span_subset_iff j i).mp hc.ssubset.subset).1, hgt⟩
        exact Set.disjoint_left.mp (hdisj k_L j hkL_Q ⟨hc, hrj⟩ (Ne.symm hjk)) hzk
          (A.leftEnd_mem_span j)
      exact lt_trans (arch_partition_label_gt A hcov hsub hdisj hkL_Q ⟨hc, hrj⟩ hk_right) hkL_lt_i
  have hright_gt : d < A.leftEnd j → i < j := fun hlj ↦ by
    have hrj_le : A.rightEnd j ≤ A.rightEnd i := ((A.span_subset_iff j i).mp hc.ssubset.subset).2
    have hd1_le : d.1 + 1 ≤ (A.rightEnd i).1 := by
      have := Fin.lt_def.mp hlj; have := Fin.lt_def.mp (lt_of_lt_of_le (A.lt j) hrj_le); omega
    let d1 : Fin (n + 1) := ⟨d.1 + 1, lt_of_le_of_lt hd1_le (A.rightEnd i).2⟩
    obtain ⟨hcov, hsub, hdisj⟩ := arch_right_children_partition A i hd1_le
    let b1 : Fin (n + 1) := ⟨(A.rightEnd i).1 - 1, by have := (A.rightEnd i).2; omega⟩
    have hd1_b1 : d1 ≤ b1 := by
      rw [Fin.le_def]; dsimp [d1, b1]
      have := Fin.lt_def.mp hlj; have := Fin.lt_def.mp (lt_of_lt_of_le (A.lt j) hrj_le); omega
    have hb1_lt : b1 < A.rightEnd i := Fin.lt_def.mpr (by
      dsimp [b1]; have := Fin.lt_def.mp (A.lt i); omega)
    obtain ⟨k_R, hkR_Q, hkR_mem⟩ := hcov b1 hd1_b1 hb1_lt
    have hr_eq : A.rightEnd k_R = A.rightEnd i := by
      apply le_antisymm (hsub k_R hkR_Q).2
      rw [Fin.le_def]; have := Fin.lt_def.mp ((A.mem_span k_R b1).mp hkR_mem).2
      dsimp [b1] at this; omega
    have hl_gt : A.leftEnd i < A.leftEnd k_R := lt_of_le_of_lt hd₁
      (Fin.lt_def.mpr (by
        have h2 : d1 ≤ A.leftEnd k_R := hkR_Q.2
        have := Fin.le_def.mp h2; dsimp [d1] at this; omega))
    have hi_lt_kR : i < k_R := by
      by_contra hge
      have hlt_ki : k_R < i := lt_of_le_of_ne (not_lt.mp hge) (fun h ↦ hl_gt.ne (h ▸ rfl))
      have hccw := A.ccwInc_otherEnd (Or.inr rfl) (Or.inr hr_eq) hlt_ki
      rw [A.otherEnd_rightEnd, hr_eq, A.otherEnd_rightEnd] at hccw
      rw [ccwLt_iff_of_ne (hr_eq ▸ A.lt k_R).ne (A.lt i).ne] at hccw
      rcases hccw with ⟨hbad, _⟩ | ⟨_, hbad⟩
      · exact not_lt_of_gt (hr_eq ▸ A.lt k_R) hbad
      · exact not_lt_of_gt hl_gt hbad
    by_cases hjk : j = k_R
    · exact hjk ▸ hi_lt_kR
    · have hj_Q : A.Covers i j ∧ d1 ≤ A.leftEnd j :=
        ⟨hc, Fin.le_def.mpr (by have := Fin.lt_def.mp hlj; dsimp [d1]; omega)⟩
      have hj_left : A.rightEnd j ≤ A.leftEnd k_R := by
        by_contra hgt; push Not at hgt
        let z := max (A.leftEnd j) (A.leftEnd k_R)
        have hzj : z ∈ A.span j := (A.mem_span j z).mpr ⟨le_max_left _ _, max_lt (A.lt j) hgt⟩
        have hzk : z ∈ A.span k_R := (A.mem_span k_R z).mpr ⟨le_max_right _ _,
          max_lt (lt_of_lt_of_le (A.lt j) (hrj_le.trans hr_eq.symm.le)) (A.lt k_R)⟩
        exact Set.disjoint_left.mp (hdisj j k_R hj_Q hkR_Q hjk) hzj hzk
      exact lt_trans hi_lt_kR (arch_partition_label_gt A hcov hsub hdisj hj_Q hkR_Q hj_left)
  exact ⟨⟨fun hji ↦ hsplit.resolve_right fun hlj ↦ lt_asymm hji (hright_gt hlj), hleft_lt⟩,
    ⟨fun hij ↦ hsplit.resolve_left fun hrj ↦ lt_asymm hij (hleft_lt hrj), hright_gt⟩⟩

/-- In `hasseEdgeTree A`, the DFS layout `dfsEquiv (hasseEdgeTree A)` maps `none ↦ 0` and
`some i ↦ (regionBelow A i).rev`. -/
theorem dfsEquiv_hasseEdgeTree {n : ℕ} (A : ArchDiagram n) :
    (dfsEquiv (hasseEdgeTree A) none).rev = Fin.last n ∧
      ∀ i : Fin n, (dfsEquiv (hasseEdgeTree A) (some i)).rev = regionBelow A i := by
  let T := hasseEdgeTree A
  let hFT := T.isTree.isRootedForest_singleton (none : Option (Fin n))
  let f : Option (Fin n) → Fin (n + 1) := fun
    | none => 0
    | some i => (regionBelow A i).rev
  have hf_inj : Function.Injective f := by
    rintro (_ | i₁) (_ | i₂) h
    · rfl
    · exfalso
      dsimp [f] at h
      have := (finRevEquiv n).injective ((Fin.rev_last n).trans h)
      exact (regionBelow_lt_last A i₂).ne this.symm
    · exfalso
      dsimp [f] at h
      have := (finRevEquiv n).injective (h.trans (Fin.rev_last n).symm)
      exact (regionBelow_lt_last A i₁).ne this
    · dsimp [f] at h
      exact congrArg some (regionBelow_injective A ((finRevEquiv n).injective h))
  have hsub_mem : ∀ {j : Fin n} {z : Option (Fin n)}, z ∈ dfsSublist T (some j) →
      ∃ k : Fin n, z = some k ∧ regionBelow A k ∈ A.span j := fun {j z} hz ↦ by
    rw [mem_dfsSublist] at hz
    cases z with
    | none =>
      cases (hFT.isAncestor_mem_roots_right_iff (some j) (Set.mem_singleton none)).mp hz
    | some k =>
      exact ⟨k, rfl, ((hasseEdgeTree_isAncestor_some_iff A j k).mp hz)
        (regionBelow_mem_and_uncovered A k).1⟩
  have hpairwise : ∀ x : Option (Fin n), ((dfsSublist T x).map f).Pairwise (· < ·) := by
    suffices ∀ m x, hFT.hookLength x = m → ((dfsSublist T x).map f).Pairwise (· < ·) from
      fun x ↦ this _ x rfl
    intro m; induction m using Nat.strong_induction_on with | ind m ih =>
    intro x hx
    have hflat_of : ∀ (L : List (Fin n)), L.Pairwise (· < ·) → (∀ j ∈ L, hFT.IsChild x (some j)) →
        (∀ j₁ ∈ L, ∀ j₂ ∈ L, j₁ < j₂ → A.rightEnd j₂ ≤ A.leftEnd j₁) →
        (L.flatMap fun j ↦ (dfsSublist T (some j)).map f).Pairwise (· < ·) :=
      fun L hpw hL hord ↦ List.pairwise_flatMap.mpr
        ⟨fun j hj ↦ ih _ (hx ▸ hookLength_lt_of_isChild hFT (hL j hj)) (some j) rfl,
          hpw.imp_of_mem fun {j₁ j₂} hj₁ hj₂ hlt w₁ hw₁ w₂ hw₂ ↦ by
            rcases List.mem_map.mp hw₁ with ⟨z₁, hz₁, rfl⟩
            rcases List.mem_map.mp hw₂ with ⟨z₂, hz₂, rfl⟩
            obtain ⟨k₁, rfl, hk₁_in⟩ := hsub_mem hz₁
            obtain ⟨k₂, rfl, hk₂_in⟩ := hsub_mem hz₂
            change (regionBelow A k₁).rev < (regionBelow A k₂).rev
            rw [fin_rev_lt_rev]
            exact lt_of_lt_of_le ((A.mem_span j₂ _).mp hk₂_in).2
              (le_trans (hord j₁ hj₁ j₂ hj₂ hlt) ((A.mem_span j₁ _).mp hk₁_in).1)⟩
    rw [dfsSublist_eq, List.map_append, List.map_append, List.map_singleton,
      List.map_flatMap, List.map_flatMap, List.pairwise_append, List.pairwise_append]
    cases x with
    | none =>
      have hL_nil : dfsLeft T none = [] := dfsLeft_none T
      obtain ⟨hcov, hsub, hdisj⟩ := arch_max_partition A
      have hpw_R := hflat_of (dfsRight T none) (pairwise_lt_dfsRight T none)
        (fun _ ↦ isChild_of_mem_dfsRight) fun j₁ hj₁ j₂ hj₂ hlt ↦ by
          have hm₁ := (hasseEdgeTree_isChild_none A j₁).mp (isChild_of_mem_dfsRight hj₁)
          have hm₂ := (hasseEdgeTree_isChild_none A j₂).mp (isChild_of_mem_dfsRight hj₂)
          have hdj := hdisj j₁ j₂ hm₁ hm₂ hlt.ne
          by_contra hgt; push Not at hgt
          have hrle : A.rightEnd j₁ ≤ A.leftEnd j₂ := by
            by_contra hgt'; push Not at hgt'
            let z := max (A.leftEnd j₁) (A.leftEnd j₂)
            have hz₁ := (A.mem_span j₁ z).mpr ⟨le_max_left _ _, max_lt (A.lt j₁) hgt'⟩
            have hz₂ := (A.mem_span j₂ z).mpr ⟨le_max_right _ _, max_lt hgt (A.lt j₂)⟩
            exact Set.disjoint_left.mp hdj hz₁ hz₂
          exact lt_asymm hlt (arch_partition_label_gt A hcov hsub hdisj hm₁ hm₂ hrle)
      refine ⟨⟨by simp [hL_nil], List.pairwise_singleton _ _, fun _ ha ↦ by simp [hL_nil] at ha⟩,
        hpw_R, fun a ha b hb ↦ ?_⟩
      simp only [hL_nil, List.flatMap_nil, List.nil_append, List.mem_singleton] at ha; subst ha
      rcases List.mem_flatMap.mp hb with ⟨j, _, hb⟩
      rcases List.mem_map.mp hb with ⟨z, hz, rfl⟩
      obtain ⟨k, rfl, _⟩ := hsub_mem hz
      change (0 : Fin (n + 1)) < (regionBelow A k).rev
      rw [← Fin.rev_last n, fin_rev_lt_rev]
      exact regionBelow_lt_last A k
    | some i =>
      let d := regionBelow A i
      have hpw_L := hflat_of (dfsLeft T (some i)) (pairwise_lt_dfsLeft T (some i))
        (fun _ ↦ isChild_of_mem_dfsLeft) fun j₁ hj₁ j₂ hj₂ hlt ↦ by
          have hc₁ := (hasseEdgeTree_isChild_some A i j₁).mp (isChild_of_mem_dfsLeft hj₁)
          have hc₂ := (hasseEdgeTree_isChild_some A i j₂).mp (isChild_of_mem_dfsLeft hj₂)
          have hl₁ : d < A.leftEnd j₁ := (A.covers_lt_iff_rightEnd_le_regionBelow hc₁).2.mp
            ((mem_dfsLeft_some T i j₁).mp hj₁).2
          have hl₂ : d < A.leftEnd j₂ := (A.covers_lt_iff_rightEnd_le_regionBelow hc₂).2.mp
            ((mem_dfsLeft_some T i j₂).mp hj₂).2
          have hd1_le : d.1 + 1 ≤ (A.rightEnd i).1 := by
            have := Fin.lt_def.mp hl₁
            have := Fin.lt_def.mp (lt_of_lt_of_le (A.lt j₁)
              ((A.span_subset_iff j₁ i).mp hc₁.ssubset.subset).2)
            omega
          let d1 : Fin (n + 1) := ⟨d.1 + 1, lt_of_le_of_lt hd1_le (A.rightEnd i).2⟩
          obtain ⟨hcov, hsub, hdisj⟩ := arch_right_children_partition A i hd1_le
          have hQ₁ : A.Covers i j₁ ∧ d1 ≤ A.leftEnd j₁ :=
            ⟨hc₁, Fin.le_def.mpr (by have := Fin.lt_def.mp hl₁; dsimp [d1]; omega)⟩
          have hQ₂ : A.Covers i j₂ ∧ d1 ≤ A.leftEnd j₂ :=
            ⟨hc₂, Fin.le_def.mpr (by have := Fin.lt_def.mp hl₂; dsimp [d1]; omega)⟩
          have hdj := hdisj j₁ j₂ hQ₁ hQ₂ hlt.ne
          by_contra hgt; push Not at hgt
          have hrle : A.rightEnd j₁ ≤ A.leftEnd j₂ := by
            by_contra hgt'; push Not at hgt'
            let z := max (A.leftEnd j₁) (A.leftEnd j₂)
            have hz₁ := (A.mem_span j₁ z).mpr ⟨le_max_left _ _, max_lt (A.lt j₁) hgt'⟩
            have hz₂ := (A.mem_span j₂ z).mpr ⟨le_max_right _ _, max_lt hgt (A.lt j₂)⟩
            exact Set.disjoint_left.mp hdj hz₁ hz₂
          exact lt_asymm hlt (arch_partition_label_gt A hcov hsub hdisj hQ₁ hQ₂ hrle)
      have hpw_R := hflat_of (dfsRight T (some i)) (pairwise_lt_dfsRight T (some i))
        (fun _ ↦ isChild_of_mem_dfsRight) fun j₁ hj₁ j₂ hj₂ hlt ↦ by
          have hc₁ := (hasseEdgeTree_isChild_some A i j₁).mp (isChild_of_mem_dfsRight hj₁)
          have hc₂ := (hasseEdgeTree_isChild_some A i j₂).mp (isChild_of_mem_dfsRight hj₂)
          have hr₁ : A.rightEnd j₁ ≤ d := (A.covers_lt_iff_rightEnd_le_regionBelow hc₁).1.mp
            ((mem_dfsRight_some T i j₁).mp hj₁).2
          have hr₂ : A.rightEnd j₂ ≤ d := (A.covers_lt_iff_rightEnd_le_regionBelow hc₂).1.mp
            ((mem_dfsRight_some T i j₂).mp hj₂).2
          obtain ⟨hcov, hsub, hdisj⟩ := arch_left_children_partition A i
          have hQ₁ : A.Covers i j₁ ∧ A.rightEnd j₁ ≤ d := ⟨hc₁, hr₁⟩
          have hQ₂ : A.Covers i j₂ ∧ A.rightEnd j₂ ≤ d := ⟨hc₂, hr₂⟩
          have hdj := hdisj j₁ j₂ hQ₁ hQ₂ hlt.ne
          by_contra hgt; push Not at hgt
          have hrle : A.rightEnd j₁ ≤ A.leftEnd j₂ := by
            by_contra hgt'; push Not at hgt'
            let z := max (A.leftEnd j₁) (A.leftEnd j₂)
            have hz₁ := (A.mem_span j₁ z).mpr ⟨le_max_left _ _, max_lt (A.lt j₁) hgt'⟩
            have hz₂ := (A.mem_span j₂ z).mpr ⟨le_max_right _ _, max_lt hgt (A.lt j₂)⟩
            exact Set.disjoint_left.mp hdj hz₁ hz₂
          exact lt_asymm hlt (arch_partition_label_gt A hcov hsub hdisj hQ₁ hQ₂ hrle)
      have hL_lt : ∀ w ∈ (dfsLeft T (some i)).flatMap (fun j ↦ (dfsSublist T (some j)).map f),
          w < d.rev := fun w hw ↦ by
        rcases List.mem_flatMap.mp hw with ⟨j, hj, hw⟩
        rcases List.mem_map.mp hw with ⟨z, hz, rfl⟩
        obtain ⟨k, rfl, hk_in⟩ := hsub_mem hz
        have hc := (hasseEdgeTree_isChild_some A i j).mp (isChild_of_mem_dfsLeft hj)
        have hlj : d < A.leftEnd j := (A.covers_lt_iff_rightEnd_le_regionBelow hc).2.mp
          ((mem_dfsLeft_some T i j).mp hj).2
        exact fin_rev_lt_rev.mpr (lt_of_lt_of_le hlj ((A.mem_span j _).mp hk_in).1)
      have hR_gt : ∀ w ∈ (dfsRight T (some i)).flatMap (fun j ↦ (dfsSublist T (some j)).map f),
          d.rev < w := fun w hw ↦ by
        rcases List.mem_flatMap.mp hw with ⟨j, hj, hw⟩
        rcases List.mem_map.mp hw with ⟨z, hz, rfl⟩
        obtain ⟨k, rfl, hk_in⟩ := hsub_mem hz
        have hc := (hasseEdgeTree_isChild_some A i j).mp (isChild_of_mem_dfsRight hj)
        have hrj : A.rightEnd j ≤ d := (A.covers_lt_iff_rightEnd_le_regionBelow hc).1.mp
          ((mem_dfsRight_some T i j).mp hj).2
        exact fin_rev_lt_rev.mpr (lt_of_lt_of_le ((A.mem_span j _).mp hk_in).2 hrj)
      refine ⟨⟨hpw_L, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩, hpw_R, fun a ha b hb ↦ ?_⟩
      · rw [List.mem_singleton] at hb; subst hb; exact hL_lt a ha
      · rw [List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | rfl; exacts [lt_trans (hL_lt a ha) (hR_gt b hb), hR_gt b hb]
  have hsm : StrictMono (fun k : Fin (n + 1) ↦ f ((dfsEquiv T).symm k)) := fun k₁ k₂ hk ↦ by
    have hp := List.pairwise_iff_getElem.mp (dfsList_def T ▸ hpairwise none)
    have hlen : (dfsList T).length = n + 1 := length_dfsList T
    have hget := hp k₁.1 k₂.1 (by rw [List.length_map, hlen]; exact k₁.2)
      (by rw [List.length_map, hlen]; exact k₂.2) hk
    rw [List.getElem_map, List.getElem_map, ← dfsEquiv_symm_apply T k₁,
      ← dfsEquiv_symm_apply T k₂] at hget
    exact hget
  have hid : ∀ k : Fin (n + 1), f ((dfsEquiv T).symm k) = k := by
    intro k
    have hle : ∀ u : Fin (n + 1), u.1 ≤ (f ((dfsEquiv T).symm u)).1 := fun u ↦ by
      induction u using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ u ih =>
        have hlt := Fin.lt_def.mp (hsm (Fin.castSucc_lt_succ (i := u)))
        dsimp only at hlt
        simp only [Fin.val_castSucc, Fin.val_succ] at ih ⊢; omega
    have hsum : ∑ u : Fin (n + 1), (f ((dfsEquiv T).symm u)).1 = ∑ u : Fin (n + 1), u.1 :=
      Fintype.sum_bijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨hf_inj.comp (dfsEquiv T).symm.injective, rfl⟩) _ _ (fun _ ↦ rfl)
    exact Fin.ext
      ((Finset.sum_eq_sum_iff_of_le (fun u _ ↦ hle u)).mp hsum.symm k (Finset.mem_univ k)).symm
  have hfeq : ∀ z : Option (Fin n), dfsEquiv T z = f z := fun z ↦ by
    simpa only [Equiv.symm_apply_apply] using (hid (dfsEquiv T z)).symm
  exact ⟨by rw [hfeq none]; dsimp [f]; exact Fin.rev_zero n,
    fun i ↦ by rw [hfeq (some i)]; exact Fin.rev_rev _⟩

/-- Planar dual construction `\mathsc{dual} : ArchDiagram n → DualDiagram n` joining the two points
`regionBelow A i` and `regionAbove A i` of `H_n` separated by arch `i` of `A`. -/
noncomputable def dualOfArch {n : ℕ} (A : ArchDiagram n) : DualDiagram n :=
  (dualToTreeEquiv n).symm (hasseEdgeTree A)

/-- Left endpoint of `dualOfArch A` at `i` is `min (regionBelow A i) (regionAbove A i)`. -/
theorem dualOfArch_leftEnd {n : ℕ} (A : ArchDiagram n) (i : Fin n) :
    (dualOfArch A).leftEnd i = min (regionBelow A i) (regionAbove A i) := by
  classical
  obtain ⟨hnone, hsome⟩ := dfsEquiv_hasseEdgeTree A
  let T := hasseEdgeTree A
  have hpar_rev : (dfsEquiv T ((T.isTree.isRootedForest_singleton none).forestParent (some i))).rev
      = regionAbove A i := by
    rw [hasseEdgeTree_forestParent]
    dsimp only [hasseParentMap, regionAbove]
    split_ifs with hp
    · exact hsome hp.choose
    · exact hnone
  change ((archOfTree T).rightEnd i).rev = _
  rw [archOfTree_rightEnd, dfsMax_def]
  rcases le_total (dfsEquiv T (some i))
      (dfsEquiv T ((T.isTree.isRootedForest_singleton none).forestParent (some i))) with hle | hle
  · have hrev : regionAbove A i ≤ regionBelow A i := by
      rw [← hpar_rev, ← hsome i]
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact (congrArg Fin.rev heq).symm.le
      · exact (fin_rev_lt_rev.mpr hlt).le
    rw [max_eq_right hle, min_eq_right hrev, hpar_rev]
  · have hrev : regionBelow A i ≤ regionAbove A i := by
      rw [← hpar_rev, ← hsome i]
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact (congrArg Fin.rev heq).symm.le
      · exact (fin_rev_lt_rev.mpr hlt).le
    rw [max_eq_left hle, min_eq_left hrev, hsome i]

/-- Right endpoint of `dualOfArch A` at `i` is `max (regionBelow A i) (regionAbove A i)`. -/
theorem dualOfArch_rightEnd {n : ℕ} (A : ArchDiagram n) (i : Fin n) :
    (dualOfArch A).rightEnd i = max (regionBelow A i) (regionAbove A i) := by
  classical
  obtain ⟨hnone, hsome⟩ := dfsEquiv_hasseEdgeTree A
  let T := hasseEdgeTree A
  have hpar_rev : (dfsEquiv T ((T.isTree.isRootedForest_singleton none).forestParent (some i))).rev
      = regionAbove A i := by
    rw [hasseEdgeTree_forestParent]
    dsimp only [hasseParentMap, regionAbove]
    split_ifs with hp
    · exact hsome hp.choose
    · exact hnone
  change ((archOfTree T).leftEnd i).rev = _
  rw [archOfTree_leftEnd, dfsMin_def]
  rcases le_total (dfsEquiv T (some i))
      (dfsEquiv T ((T.isTree.isRootedForest_singleton none).forestParent (some i))) with hle | hle
  · have hrev : regionAbove A i ≤ regionBelow A i := by
      rw [← hpar_rev, ← hsome i]
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact (congrArg Fin.rev heq).symm.le
      · exact (fin_rev_lt_rev.mpr hlt).le
    rw [min_eq_left hle, max_eq_left hrev, hsome i]
  · have hrev : regionBelow A i ≤ regionAbove A i := by
      rw [← hpar_rev, ← hsome i]
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact (congrArg Fin.rev heq).symm.le
      · exact (fin_rev_lt_rev.mpr hlt).le
    rw [min_eq_right hle, max_eq_right hrev, hpar_rev]

/-- Skeletal tree of `dualOfArch A` equals `hasseEdgeTree A`. -/
@[simp, grind =] theorem dualToTree_dualOfArch {n : ℕ} (A : ArchDiagram n) :
    dualToTree (dualOfArch A) = hasseEdgeTree A :=
  (dualToTreeEquiv n).apply_symm_apply (hasseEdgeTree A)

/-- Applying `cayleyEquiv n` to the skeletal tree of `dualOfArch A` yields `hasseForest A`. -/
@[grind =] theorem cayleyEquiv_dualToTree_dualOfArch {n : ℕ} (A : ArchDiagram n) :
    cayleyEquiv n (dualToTree (dualOfArch A)) = hasseForest A := by
  rw [dualToTree_dualOfArch]; rfl

/-- Child endpoint `d(\bar{i}) = dualChildEnd (dualOfArch A) i` coincides with `regionBelow A i`. -/
@[simp, grind =] theorem dualChildEnd_dualOfArch {n : ℕ} (A : ArchDiagram n) (i : Fin n) :
    dualChildEnd (dualOfArch A) i = regionBelow A i := by
  let D := dualOfArch A
  let T := hasseEdgeTree A
  let hFD := D.isTree_graph.isRootedForest_singleton (Fin.last n)
  obtain ⟨hnone, hsome⟩ := dfsEquiv_hasseEdgeTree A
  let g : Option (Fin n) ≃ Fin (n + 1) := (dfsEquiv T).trans (finRevEquiv n)
  have hg_none : g none = Fin.last n := hnone
  have hg_some : ∀ j : Fin n, g (some j) = regionBelow A j := hsome
  have hiso_adj : ∀ x y : Option (Fin n), T.graph.Adj x y ↔ D.graph.Adj (g x) (g y) := by
    intro x y
    have h1 := (archOfTreeIso T).map_rel_iff (a := x) (b := y)
    rw [archOfTreeIso_apply, archOfTreeIso_apply, ArchDiagram.graph_def] at h1
    have h2 := (archGraphRevIso (archOfTree T).leftEnd (archOfTree T).rightEnd).map_rel_iff
      (a := dfsEquiv T x) (b := dfsEquiv T y)
    exact h1.symm.trans h2.symm
  let φ : T.graph ≃g D.graph := ⟨g, fun {x y} ↦ (hiso_adj x y).symm⟩
  have hpar := isTree_forestParent_iso T.isTree D.isTree_graph φ hg_none (some i)
  change hFD.forestParent (g (some i)) =
    g ((T.isTree.isRootedForest_singleton none).forestParent (some i)) at hpar
  have hedge_i : (D.edgeEquiv i : Sym2 (Fin (n + 1))) =
      s(regionBelow A i, hFD.forestParent (regionBelow A i)) := by
    rw [D.edgeEquiv_apply_coe, dualOfArch_leftEnd, dualOfArch_rightEnd, sym2_min_max, ← hg_some i,
      hpar]
    congr 2
    rw [hasseEdgeTree_forestParent]
    classical
    dsimp only [hasseParentMap, regionAbove]
    split_ifs with hp
    · exact (hg_some hp.choose).symm
    · exact hg_none.symm
  have hsub : (⟨regionBelow A i, by simp [(regionBelow_lt_last A i).ne]⟩ :
      {v : Fin (n + 1) // v ∉ ({Fin.last n} : Set (Fin (n + 1)))}) =
      hFD.edgeEquivNonRoot (D.edgeEquiv i) := by
    apply hFD.edgeEquivNonRoot.symm.injective; apply Subtype.ext
    rw [Equiv.symm_apply_apply, hFD.edgeEquivNonRoot_symm_apply, ← hedge_i]
  rw [dualChildEnd_def, cayleyPush_def]
  exact (congrArg Subtype.val hsub).symm

end Papers.arxiv_2110_13906
