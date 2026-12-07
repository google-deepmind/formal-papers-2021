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

public import Papers.arxiv_2110_13906.EdgeTrees

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Counterclockwise Order and Arch Diagrams

Formalizes the counterclockwise vertex-neighbor order `ccwLt`, noncrossing arch diagrams
`ArchDiagram n` (`𝓐_n`), their spans `ArchDiagram.span` and covering poset relation
`ArchDiagram.Covers`, and the skeletal tree extraction `archToTree : ArchDiagram n →
EdgeLabelledTree n`.

All results are proved under standard Lean axioms.

## Main declarations

* `ccwLt`, `ccwLt_iff_of_ne`: counterclockwise neighbor order around a vertex on the `x`-axis.
* `archGraphOf`, `ArchDiagram`, `ArchDiagram.edgeEquiv`: noncrossing upper-half-plane arch
  diagrams with counterclockwise-increasing edge labels.
* `ArchDiagram.span`, `ArchDiagram.span_subset_or_disjoint`, `ArchDiagram.Covers`, `archToTree`:
  half-open arch spans, laminar nesting/disjointness, covering relation, and skeletal tree map.

## Source correspondence

* `kparking.tex` (`arXiv:2110.13906v2`), Section 2.1: CCW edge ordering, arch diagrams
  `\mathcal{A}_n`, half-open spans
  `\mathrm{span}(i)`, covering relation, and skeletal tree mapping `\mathcal{A}_n \to
  \mathcal{E}_n`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_13906

/-! ### 1. Counterclockwise Order Around a Vertex -/

/-- Counterclockwise neighbor order around `v : Fin (n + 1)` from `+x`: `w₁ - v < w₂ - v`. -/
def ccwLt {n : ℕ} (v w₁ w₂ : Fin (n + 1)) : Prop := (w₁ - v) < (w₂ - v)

/-- Definitional unfolding of `ccwLt`. -/
theorem ccwLt_def {n : ℕ} (v w₁ w₂ : Fin (n + 1)) :
    ccwLt v w₁ w₂ = ((w₁ - v) < (w₂ - v)) := by rfl

/-- Characterization of `ccwLt`. -/
@[simp, grind =] theorem ccwLt_iff {n : ℕ} (v w₁ w₂ : Fin (n + 1)) :
    ccwLt v w₁ w₂ ↔ (w₁ - v) < (w₂ - v) := by rfl

/-- At `v = 0`, `ccwLt 0 w₁ w₂` coincides with `w₁ < w₂`. -/
theorem ccwLt_zero {n : ℕ} (w₁ w₂ : Fin (n + 1)) :
    ccwLt 0 w₁ w₂ ↔ w₁ < w₂ := by rw [ccwLt_iff, sub_zero, sub_zero]

/-- Irreflexivity of `ccwLt v`. -/
theorem ccwLt_irrefl {n : ℕ} (v w : Fin (n + 1)) : ¬ ccwLt v w w := lt_irrefl _

/-- Asymmetry of `ccwLt v`. -/
theorem ccwLt_asymm {n : ℕ} {v w₁ w₂ : Fin (n + 1)} (h : ccwLt v w₁ w₂) : ¬ ccwLt v w₂ w₁ :=
  lt_asymm h

/-- Transitivity of `ccwLt v`. -/
theorem ccwLt_trans {n : ℕ} {v w₁ w₂ w₃ : Fin (n + 1)} (h₁ : ccwLt v w₁ w₂)
    (h₂ : ccwLt v w₂ w₃) : ccwLt v w₁ w₃ := lt_trans h₁ h₂

/-- Totality of `ccwLt v` on distinct vertices. -/
theorem ccwLt_total {n : ℕ} (v : Fin (n + 1)) {w₁ w₂ : Fin (n + 1)} (hne : w₁ ≠ w₂) :
    ccwLt v w₁ w₂ ∨ ccwLt v w₂ w₁ := by
  rcases lt_trichotomy (w₁ - v) (w₂ - v) with h | h | h
  exacts [Or.inl h, absurd (sub_left_injective h) hne, Or.inr h]

private lemma fin_sub_val_lt {m : ℕ} {v w : Fin m} (h : w < v) : (w - v).1 = m - v.1 + w.1 := by
  rw [Fin.val_sub]; have := v.2; have := Fin.lt_def.mp h; exact Nat.mod_eq_of_lt (by omega)

private lemma fin_sub_val_gt {m : ℕ} {v w : Fin m} (h : v < w) : (w - v).1 = w.1 - v.1 := by
  rw [Fin.val_sub]; have := v.2; have := Fin.lt_def.mp h; have := w.2
  rw [show m - v.1 + w.1 = (w.1 - v.1) + m by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

/-- For `w₁ ≠ v` and `w₂ ≠ v`, `ccwLt v w₁ w₂` characterizes CCW order around `v`. -/
theorem ccwLt_iff_of_ne {n : ℕ} {v w₁ w₂ : Fin (n + 1)} (hw₁ : w₁ ≠ v) (hw₂ : w₂ ≠ v) :
    ccwLt v w₁ w₂ ↔ (v < w₁ ∧ w₂ < v) ∨ (((v < w₁) ↔ (v < w₂)) ∧ w₁ < w₂) := by
  rw [ccwLt_iff, Fin.lt_def]; have hv := v.2; have h1v := w₁.2; have h2v := w₂.2
  rcases lt_or_gt_of_ne hw₁ with h1 | h1 <;> rcases lt_or_gt_of_ne hw₂ with h2 | h2 <;>
    simp only [Fin.lt_def] at *
  · rw [fin_sub_val_lt h1, fin_sub_val_lt h2]; omega
  · rw [fin_sub_val_lt h1, fin_sub_val_gt h2]; omega
  · rw [fin_sub_val_gt h1, fin_sub_val_lt h2]; omega
  · rw [fin_sub_val_gt h1, fin_sub_val_gt h2]; omega

/-! ### 2. Arch Diagrams (`ArchDiagram n`), Spans, and Covering -/

/-- Underlying simple graph on `Fin (n + 1)` determined by `leftEnd` and `rightEnd`. -/
def archGraphOf {n : ℕ} (leftEnd rightEnd : Fin n → Fin (n + 1)) : SimpleGraph (Fin (n + 1)) where
  Adj u v := u ≠ v ∧ ∃ e : Fin n,
    (leftEnd e = u ∧ rightEnd e = v) ∨ (leftEnd e = v ∧ rightEnd e = u)
  symm := ⟨fun _ _ ⟨hne, e, h⟩ ↦ ⟨hne.symm, e, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization for `archGraphOf`. -/
theorem archGraphOf_adj {n : ℕ} (leftEnd rightEnd : Fin n → Fin (n + 1)) (u v : Fin (n + 1)) :
    (archGraphOf leftEnd rightEnd).Adj u v ↔
      u ≠ v ∧ ∃ e : Fin n, (leftEnd e = u ∧ rightEnd e = v) ∨
        (leftEnd e = v ∧ rightEnd e = u) := by rfl

/-- An arch diagram `A ∈ 𝓐_n` on vertices `0, ..., n` (root `0`) with noncrossing upper
arches labelled `Fin n` ordered increasingly counterclockwise around every vertex. -/
@[ext] structure ArchDiagram (n : ℕ) where
  /-- Left endpoint `l(e)` of arch `e`. -/
  leftEnd : Fin n → Fin (n + 1)
  /-- Right endpoint `r(e)` of arch `e`. -/
  rightEnd : Fin n → Fin (n + 1)
  /-- Every arch satisfies `l(e) < r(e)`. -/
  lt : ∀ e : Fin n, leftEnd e < rightEnd e
  /-- Distinct arches do not cross in the upper half-plane. -/
  noncrossing : ∀ e₁ e₂ : Fin n,
    ¬ (leftEnd e₁ < leftEnd e₂ ∧ leftEnd e₂ < rightEnd e₁ ∧ rightEnd e₁ < rightEnd e₂)
  /-- Around every vertex `v`, incident edge labels increase counterclockwise from `+x`. -/
  ccwInc : ∀ {e₁ e₂ : Fin n} {v : Fin (n + 1)},
    (v = leftEnd e₁ ∨ v = rightEnd e₁) → (v = leftEnd e₂ ∨ v = rightEnd e₂) → e₁ < e₂ →
    ccwLt v (if v = leftEnd e₁ then rightEnd e₁ else leftEnd e₁)
      (if v = leftEnd e₂ then rightEnd e₂ else leftEnd e₂)
  /-- Underlying graph of the arch diagram is a tree. -/
  isTree : (archGraphOf leftEnd rightEnd).IsTree

/-- Underlying tree graph of `A : ArchDiagram n`. -/
def ArchDiagram.graph {n : ℕ} (A : ArchDiagram n) : SimpleGraph (Fin (n + 1)) :=
  archGraphOf A.leftEnd A.rightEnd

/-- Definitional unfolding of `ArchDiagram.graph`. -/
theorem ArchDiagram.graph_def {n : ℕ} (A : ArchDiagram n) :
    A.graph = archGraphOf A.leftEnd A.rightEnd := by rfl

/-- Proof that `A.graph` is a tree. -/
theorem ArchDiagram.isTree_graph {n : ℕ} (A : ArchDiagram n) : A.graph.IsTree := by
  rw [ArchDiagram.graph_def]; exact A.isTree

/-- Adjacency characterization for `A.graph`. -/
@[simp, grind =] theorem ArchDiagram.graph_adj {n : ℕ} (A : ArchDiagram n) (u v : Fin (n + 1)) :
    A.graph.Adj u v ↔
      ∃ e : Fin n, (A.leftEnd e = u ∧ A.rightEnd e = v) ∨
        (A.leftEnd e = v ∧ A.rightEnd e = u) := by
  rw [ArchDiagram.graph_def, archGraphOf_adj]; refine ⟨And.right, ?_⟩
  rintro ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  exacts [⟨(A.lt e).ne, e, Or.inl ⟨rfl, rfl⟩⟩, ⟨(A.lt e).ne', e, Or.inr ⟨rfl, rfl⟩⟩]

/-- Opposite endpoint of arch `e` from vertex `v`. -/
def ArchDiagram.otherEnd {n : ℕ} (A : ArchDiagram n) (e : Fin n) (v : Fin (n + 1)) :
    Fin (n + 1) :=
  if v = A.leftEnd e then A.rightEnd e else A.leftEnd e

/-- Definitional unfolding of `ArchDiagram.otherEnd`. -/
theorem ArchDiagram.otherEnd_def {n : ℕ} (A : ArchDiagram n) (e : Fin n) (v : Fin (n + 1)) :
    A.otherEnd e v = if v = A.leftEnd e then A.rightEnd e else A.leftEnd e := by rfl

/-- Opposite endpoint of `e` from `A.leftEnd e` is `A.rightEnd e`. -/
@[simp, grind =] theorem ArchDiagram.otherEnd_leftEnd {n : ℕ} (A : ArchDiagram n) (e : Fin n) :
    A.otherEnd e (A.leftEnd e) = A.rightEnd e := by
  rw [ArchDiagram.otherEnd_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Opposite endpoint of `e` from `A.rightEnd e` is `A.leftEnd e`. -/
@[simp, grind =] theorem ArchDiagram.otherEnd_rightEnd {n : ℕ} (A : ArchDiagram n) (e : Fin n) :
    A.otherEnd e (A.rightEnd e) = A.leftEnd e := by
  rw [ArchDiagram.otherEnd_def, ite_eq_right_iff.mpr fun h ↦ absurd h (A.lt e).ne']

/-- When `v` is an endpoint of `e`, `A.otherEnd e v ≠ v`. -/
theorem ArchDiagram.otherEnd_ne {n : ℕ} (A : ArchDiagram n) {e : Fin n} {v : Fin (n + 1)}
    (hv : v = A.leftEnd e ∨ v = A.rightEnd e) : A.otherEnd e v ≠ v := by
  rcases hv with rfl | rfl <;> simp [(A.lt e).ne, (A.lt e).ne']

/-- When `v` is an endpoint of `e`, `v` and `A.otherEnd e v` are adjacent in `A.graph`. -/
theorem ArchDiagram.adj_otherEnd {n : ℕ} (A : ArchDiagram n) {e : Fin n} {v : Fin (n + 1)}
    (hv : v = A.leftEnd e ∨ v = A.rightEnd e) : A.graph.Adj v (A.otherEnd e v) := by
  rw [A.graph_adj]; rcases hv with rfl | rfl
  exacts [⟨e, Or.inl ⟨rfl, (A.otherEnd_leftEnd e).symm⟩⟩,
    ⟨e, Or.inr ⟨(A.otherEnd_rightEnd e).symm, rfl⟩⟩]

/-- When `v` is an endpoint of `e`, `s(v, A.otherEnd e v) = s(A.leftEnd e, A.rightEnd e)`. -/
theorem ArchDiagram.sym2_otherEnd {n : ℕ} (A : ArchDiagram n) {e : Fin n} {v : Fin (n + 1)}
    (hv : v = A.leftEnd e ∨ v = A.rightEnd e) :
    s(v, A.otherEnd e v) = s(A.leftEnd e, A.rightEnd e) := by
  rcases hv with rfl | rfl <;> simp [Sym2.eq_swap]

/-- Counterclockwise monotonicity restated via `ArchDiagram.otherEnd`. -/
theorem ArchDiagram.ccwInc_otherEnd {n : ℕ} (A : ArchDiagram n) {e₁ e₂ : Fin n} {v : Fin (n + 1)}
    (hv₁ : v = A.leftEnd e₁ ∨ v = A.rightEnd e₁)
    (hv₂ : v = A.leftEnd e₂ ∨ v = A.rightEnd e₂) (he : e₁ < e₂) :
    ccwLt v (A.otherEnd e₁ v) (A.otherEnd e₂ v) := A.ccwInc hv₁ hv₂ he

/-- Distinct edge labels in `ArchDiagram n` correspond to distinct edges of `A.graph`. -/
theorem ArchDiagram.edgeInj {n : ℕ} (A : ArchDiagram n) {e₁ e₂ : Fin n} (hne : e₁ ≠ e₂) :
    s(A.leftEnd e₁, A.rightEnd e₁) ≠ s(A.leftEnd e₂, A.rightEnd e₂) := by
  wlog hlt : e₁ < e₂ with H
  · exact (H A hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  intro heq; rcases Sym2.eq_iff.mp heq with ⟨hl, hr⟩ | ⟨_, _⟩
  · have hccw := A.ccwInc_otherEnd (Or.inl rfl) (Or.inl hl) hlt
    rw [A.otherEnd_leftEnd, hl, A.otherEnd_leftEnd, ← hr] at hccw; exact ccwLt_irrefl _ _ hccw
  · have := A.lt e₁; have := A.lt e₂; omega

/-- Canonical edge bijection `Fin n ≃ A.graph.edgeSet` for an arch diagram. -/
noncomputable def ArchDiagram.edgeEquiv {n : ℕ} (A : ArchDiagram n) : Fin n ≃ A.graph.edgeSet := by
  classical
  refine Equiv.ofBijective
    (fun e ↦ ⟨s(A.leftEnd e, A.rightEnd e),
      A.graph.mem_edgeSet.mpr ((A.graph_adj _ _).mpr ⟨e, Or.inl ⟨rfl, rfl⟩⟩)⟩)
    ⟨fun _ _ h ↦ by_contra fun hne ↦ A.edgeInj hne (congrArg Subtype.val h), fun ⟨x, hx⟩ ↦ ?_⟩
  induction x using Sym2.inductionOn with | _ u v =>
  rw [A.graph.mem_edgeSet, A.graph_adj] at hx
  rcases hx with ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  exacts [⟨e, rfl⟩, ⟨e, Subtype.ext Sym2.eq_swap⟩]

/-- The underlying `Sym2` of `A.edgeEquiv e` is `s(A.leftEnd e, A.rightEnd e)`. -/
@[simp, grind =] theorem ArchDiagram.edgeEquiv_apply_coe {n : ℕ} (A : ArchDiagram n)
    (e : Fin n) : (A.edgeEquiv e : Sym2 (Fin (n + 1))) = s(A.leftEnd e, A.rightEnd e) := by rfl

/-- Recovering `A.leftEnd e` and `A.rightEnd e` from an ordered endpoint pair of `A.edgeEquiv e`.
-/
theorem ArchDiagram.leftEnd_rightEnd_eq_of_edgeEquiv {n : ℕ} (A : ArchDiagram n) {e : Fin n}
    {u v : Fin (n + 1)} (huv : u < v)
    (heq : s(u, v) = (A.edgeEquiv e : Sym2 (Fin (n + 1)))) :
    A.leftEnd e = u ∧ A.rightEnd e = v := by
  rw [A.edgeEquiv_apply_coe] at heq; rcases Sym2.eq_iff.mp heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
  exacts [⟨hu.symm, hv.symm⟩,
    absurd huv (lt_asymm (by have h := A.lt e; rw [← hu, ← hv] at h; exact h))]

/-- Finite type instance on `ArchDiagram n`. -/
noncomputable instance instFintypeArchDiagram (n : ℕ) : Fintype (ArchDiagram n) := by
  classical
  exact Fintype.ofInjective (fun A : ArchDiagram n ↦ (A.leftEnd, A.rightEnd))
    (fun _ _ h ↦ ArchDiagram.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

/-- Half-open span `[l(e), r(e))` of arch `e` in `A : ArchDiagram n`. -/
def ArchDiagram.span {n : ℕ} (A : ArchDiagram n) (e : Fin n) : Set (Fin (n + 1)) :=
  {x : Fin (n + 1) | A.leftEnd e ≤ x ∧ x < A.rightEnd e}

/-- Definitional unfolding of `ArchDiagram.span`. -/
theorem ArchDiagram.span_def {n : ℕ} (A : ArchDiagram n) (e : Fin n) :
    A.span e = {x : Fin (n + 1) | A.leftEnd e ≤ x ∧ x < A.rightEnd e} := by rfl

/-- Membership characterization for `A.span e`. -/
@[simp, grind =] theorem ArchDiagram.mem_span {n : ℕ} (A : ArchDiagram n) (e : Fin n)
    (x : Fin (n + 1)) : x ∈ A.span e ↔ A.leftEnd e ≤ x ∧ x < A.rightEnd e := by rfl

/-- The left endpoint of arch `e` lies in `A.span e`. -/
theorem ArchDiagram.leftEnd_mem_span {n : ℕ} (A : ArchDiagram n) (e : Fin n) :
    A.leftEnd e ∈ A.span e := ⟨le_rfl, A.lt e⟩

/-- The right endpoint of arch `e` does not lie in `A.span e`. -/
theorem ArchDiagram.rightEnd_notMem_span {n : ℕ} (A : ArchDiagram n) (e : Fin n) :
    A.rightEnd e ∉ A.span e := fun h ↦ lt_irrefl _ h.2

/-- Every arch span is nonempty. -/
theorem ArchDiagram.span_nonempty {n : ℕ} (A : ArchDiagram n) (e : Fin n) :
    (A.span e).Nonempty := ⟨A.leftEnd e, A.leftEnd_mem_span e⟩

/-- Span inclusion `A.span i ⊆ A.span j` characterized via endpoints. -/
theorem ArchDiagram.span_subset_iff {n : ℕ} (A : ArchDiagram n) (i j : Fin n) :
    A.span i ⊆ A.span j ↔ A.leftEnd j ≤ A.leftEnd i ∧ A.rightEnd i ≤ A.rightEnd j := by
  refine ⟨fun hsub ↦ ?_, fun ⟨hl, hr⟩ x hx ↦ ⟨le_trans hl hx.1, lt_of_lt_of_le hx.2 hr⟩⟩
  have hlt_i : (A.leftEnd i).1 < (A.rightEnd i).1 := A.lt i
  have hp : ⟨(A.rightEnd i).1 - 1, by have := (A.rightEnd i).2; omega⟩ ∈ A.span j :=
    hsub ⟨Fin.le_def.mpr (by dsimp; omega), Fin.lt_def.mpr (by dsimp; omega)⟩
  have hr := Fin.lt_def.mp hp.2; change (A.rightEnd i).1 - 1 < (A.rightEnd j).1 at hr
  exact ⟨(hsub (A.leftEnd_mem_span i)).1, Fin.le_def.mpr (by omega)⟩

/-- The map `e ↦ A.span e` is injective. -/
theorem ArchDiagram.span_injective {n : ℕ} (A : ArchDiagram n) : Function.Injective A.span := by
  intro e₁ e₂ h; by_contra hne
  have h₁₂ := (A.span_subset_iff e₁ e₂).mp (h ▸ Set.Subset.rfl)
  have h₂₁ := (A.span_subset_iff e₂ e₁).mp (h.symm ▸ Set.Subset.rfl)
  exact A.edgeInj hne (by rw [le_antisymm h₂₁.1 h₁₂.1, le_antisymm h₁₂.2 h₂₁.2])

/-- Two arches have equal spans iff they are the same arch. -/
@[simp, grind =] theorem ArchDiagram.span_eq_iff {n : ℕ} (A : ArchDiagram n) (e₁ e₂ : Fin n) :
    A.span e₁ = A.span e₂ ↔ e₁ = e₂ := A.span_injective.eq_iff

/-- Any two arches in `A` have either nested or disjoint spans. -/
theorem ArchDiagram.span_subset_or_disjoint {n : ℕ} (A : ArchDiagram n) (e₁ e₂ : Fin n) :
    A.span e₁ ⊆ A.span e₂ ∨ A.span e₂ ⊆ A.span e₁ ∨ Disjoint (A.span e₁) (A.span e₂) := by
  by_cases hdisj : Disjoint (A.span e₁) (A.span e₂); · exact Or.inr (Or.inr hdisj)
  obtain ⟨_, hx₁, hx₂⟩ := Set.not_disjoint_iff.mp hdisj
  rcases lt_trichotomy (A.leftEnd e₁) (A.leftEnd e₂) with hlt | heq | hgt
  · have hle : A.rightEnd e₂ ≤ A.rightEnd e₁ := by_contra fun hgt_r ↦
      A.noncrossing e₁ e₂ ⟨hlt, lt_of_le_of_lt hx₂.1 hx₁.2, not_le.mp hgt_r⟩
    exact Or.inr (Or.inl fun _ hy ↦ ⟨le_trans hlt.le hy.1, lt_of_lt_of_le hy.2 hle⟩)
  · rcases le_total (A.rightEnd e₁) (A.rightEnd e₂) with hr | hr
    exacts [Or.inl fun _ hy ↦ ⟨heq ▸ hy.1, lt_of_lt_of_le hy.2 hr⟩,
      Or.inr (Or.inl fun _ hy ↦ ⟨heq.symm ▸ hy.1, lt_of_lt_of_le hy.2 hr⟩)]
  · have hle : A.rightEnd e₁ ≤ A.rightEnd e₂ := by_contra fun hgt_r ↦
      A.noncrossing e₂ e₁ ⟨hgt, lt_of_le_of_lt hx₁.1 hx₂.2, not_le.mp hgt_r⟩
    exact Or.inl fun _ hy ↦ ⟨le_trans hgt.le hy.1, lt_of_lt_of_le hy.2 hle⟩

/-- Strict span inclusion `A.span i ⊂ A.span j` characterized via endpoints. -/
theorem ArchDiagram.span_ssubset_iff {n : ℕ} (A : ArchDiagram n) (i j : Fin n) :
    A.span i ⊂ A.span j ↔ A.leftEnd j ≤ A.leftEnd i ∧ A.rightEnd i ≤ A.rightEnd j ∧ i ≠ j := by
  rw [ssubset_iff_subset_ne, A.span_subset_iff, ne_eq, A.span_eq_iff]; tauto

/-- Number of vertices in `A.span e` equals `(A.rightEnd e).1 - (A.leftEnd e).1`. -/
theorem ArchDiagram.ncard_span {n : ℕ} (A : ArchDiagram n) (e : Fin n) :
    (A.span e).ncard = (A.rightEnd e).1 - (A.leftEnd e).1 := by
  classical
  have h1 : A.span e = (Finset.Ico (A.leftEnd e) (A.rightEnd e) : Set (Fin (n + 1))) := by
    ext x; simp [ArchDiagram.mem_span]
  rw [h1, Set.ncard_coe_finset, Fin.card_Ico]

/-- Arch `j` covers arch `i` in `A` if `A.span i ⊂ A.span j` with no intermediate span. -/
def ArchDiagram.Covers {n : ℕ} (A : ArchDiagram n) (j i : Fin n) : Prop :=
  A.span i ⊂ A.span j ∧ ¬ ∃ l : Fin n, A.span i ⊂ A.span l ∧ A.span l ⊂ A.span j

/-- Definitional unfolding of `ArchDiagram.Covers`. -/
theorem ArchDiagram.covers_def {n : ℕ} (A : ArchDiagram n) (j i : Fin n) :
    A.Covers j i = (A.span i ⊂ A.span j ∧
      ¬ ∃ l : Fin n, A.span i ⊂ A.span l ∧ A.span l ⊂ A.span j) := by rfl

/-- Characterization of `ArchDiagram.Covers`. -/
@[simp, grind =] theorem ArchDiagram.covers_iff {n : ℕ} (A : ArchDiagram n) (j i : Fin n) :
    A.Covers j i ↔
      A.span i ⊂ A.span j ∧ ¬ ∃ l : Fin n, A.span i ⊂ A.span l ∧ A.span l ⊂ A.span j := by rfl

/-- Covering implies strict span inclusion. -/
theorem ArchDiagram.Covers.ssubset {n : ℕ} {A : ArchDiagram n} {j i : Fin n}
    (h : A.Covers j i) : A.span i ⊂ A.span j := h.1

/-- Forward map `ArchDiagram n → EdgeLabelledTree n` extracting the skeletal tree rooted at `0`. -/
noncomputable def archToTree {n : ℕ} (A : ArchDiagram n) : EdgeLabelledTree n :=
  ofConcreteRootedEdgeTree A.graph A.isTree_graph 0 A.edgeEquiv

/-- Definitional unfolding of `archToTree`. -/
theorem archToTree_def {n : ℕ} (A : ArchDiagram n) :
    archToTree A = ofConcreteRootedEdgeTree A.graph A.isTree_graph 0 A.edgeEquiv := by rfl

end Papers.arxiv_2110_13906
