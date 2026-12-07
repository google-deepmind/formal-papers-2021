module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Reinhard Diestel, Christian Elbracht, Joshua Erde, and Maximilian Teegen,
"Duality and tangles of set separations", arXiv:2109.08398 (arXiv:2109.08398v2),
https://arxiv.org/abs/2109.08398. Original paper copyright (c) 2021 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2109_08398.SetSeparationTangles

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sum

/-!
# Edge Separations, Incidence Order, and Shifts (`arXiv:2109.08398v2`, Section 4.2)

Formalizes the foundational definitions, submodularity (`lem:edge_submod`), bipartite
edge-lift/shift identities, and `X ↔ Y` edge-symmetry machinery for Section 4.2
(`subsec:tangles_edges`) of Diestel, Elbracht, Erde, and Teegen (*Duality and tangles of set
separations*, `arXiv:2109.08398v2`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_08398.edgeIncident`, `Papers.arxiv_2109_08398.edgeOrder`,
  `Papers.arxiv_2109_08398.edgeOrder_isSubmodular` (`lem:edge_submod`),
  `Papers.arxiv_2109_08398.ncard_leftNeighbors_inter_eq`,
  `Papers.arxiv_2109_08398.ncard_rightNeighbors_inter_eq`.
- `Papers.arxiv_2109_08398.setEdgeLift`, `Papers.arxiv_2109_08398.rightSetEdgeLift`,
  `Papers.arxiv_2109_08398.setToEdgeSep`, `Papers.arxiv_2109_08398.rightSetToEdgeSep`,
  `Papers.arxiv_2109_08398.edgeToLeftSep`, `Papers.arxiv_2109_08398.edgeToRightSep`.
- `Papers.arxiv_2109_08398.leftTangleEdge`, `Papers.arxiv_2109_08398.rightTangleEdge`,
  `Papers.arxiv_2109_08398.edgeTangleLeft`, `Papers.arxiv_2109_08398.edgeTangleRight`,
  `Papers.arxiv_2109_08398.leftPullbackEdge`, `Papers.arxiv_2109_08398.rightPullbackEdge`,
  `Papers.arxiv_2109_08398.edgeToLeftSep_setToEdgeSep`,
  `Papers.arxiv_2109_08398.leftPullbackEdge_subset_edgeTangleLeft`,
  `Papers.arxiv_2109_08398.edgeToLeftSep_rightSetToEdgeSep`.
- `Papers.arxiv_2109_08398.edgeSwapEquiv`, `Papers.arxiv_2109_08398.sepSwapEquiv`,
  `Papers.arxiv_2109_08398.edgeOrder_swap`, `Papers.arxiv_2109_08398.edgeToLeftSep_swap`,
  `Papers.arxiv_2109_08398.edgeToRightSep_rightSetToEdgeSep`,
  `Papers.arxiv_2109_08398.edgeToRightSep_setToEdgeSep`.

## Source correspondence

- `DualityASS.tex` (`arXiv:2109.08398v2`, Section 4.2):
  - Order function `|·|_E` and ``: `edgeOrder`, `edgeOrder_isSubmodular`.
  - Lifts `(·)^E`, shifts `(·)^◀`, `(·)^▶`, pullbacks/pushforwards `τ_E`, `τ_X`, `^X τ`:
    `setToEdgeSep`, `edgeToLeftSep`, `leftTangleEdge`, `edgeTangleLeft`, `leftPullbackEdge`.
  (The identity `((A, B)^E)^◀ = (A, B)` in `DualityASS.tex` lines 517 and 527 holds under
  the non-isolation hypothesis `∀ x : X, (leftNeighbors G x).Nonempty` formalized in
  `edgeToLeftSep_setToEdgeSep`; necessity is shown in `EdgeTangles.lean`.)
-/

public section

namespace Papers.arxiv_2109_08398

open Combinatorics

/-! ### 1. Edge Incidence, Edge Order Function, and Bipartite Incidence Bijections -/

section EdgeOrder

variable {X Y : Type*} (G : SimpleGraph (X ⊕ Y))

/-- The set `E(v)` of edges of `G` incident with vertex `v : X ⊕ Y`. -/
def edgeIncident (v : X ⊕ Y) : Set G.edgeSet := {e : G.edgeSet | v ∈ e.1}

/-- Definitional expansion of `edgeIncident`. -/
theorem edgeIncident_def (v : X ⊕ Y) : edgeIncident G v = {e : G.edgeSet | v ∈ e.1} := by
  unfold edgeIncident; rfl

@[simp, grind =]
theorem mem_edgeIncident_iff {v : X ⊕ Y} {e : G.edgeSet} :
    e ∈ edgeIncident G v ↔ v ∈ e.1 := by
  unfold edgeIncident; rfl

/-- Edge order function `|C, D|_E := ∑ v, (min |E(v) ∩ C| |E(v) ∩ D| - |E(v) ∩ C ∩ D| / 2)`. -/
noncomputable def edgeOrder [Fintype X] [Fintype Y] (t : SetSeparation G.edgeSet) : ℝ :=
  incidenceOrder (edgeIncident G) t

/-- Definitional expansion of `edgeOrder`. -/
theorem edgeOrder_def [Fintype X] [Fintype Y] (t : SetSeparation G.edgeSet) :
    edgeOrder G t = incidenceOrder (edgeIncident G) t := by
  unfold edgeOrder; rfl

@[simp, grind =]
theorem edgeOrder_rev [Fintype X] [Fintype Y] (t : SetSeparation G.edgeSet) :
    edgeOrder G (SeparationOrder.rev t) = edgeOrder G t :=
  incidenceOrder_rev (edgeIncident G) t

/-- `edgeOrder G t` is nonnegative when `X` and `Y` are finite. -/
theorem edgeOrder_nonneg [Fintype X] [Fintype Y] (t : SetSeparation G.edgeSet) :
    0 ≤ edgeOrder G t :=
  incidenceOrder_nonneg (fun _ ↦ Set.toFinite _) t

/-- `lem:edge_submod`: `|·|_E` is submodular on `SetSeparation G.edgeSet`. -/
theorem edgeOrder_isSubmodular [Fintype X] [Fintype Y] :
    TauCeti.IsSubmodular (edgeOrder G) :=
  isSubmodular_incidenceOrder (fun _ ↦ Set.toFinite _)

/-- Every edge of `G ≤ completeBipartiteGraph X Y` has the form `s(.inl x, .inr y)`. -/
theorem edge_eq_s_inl_inr_of_le (hG : G ≤ completeBipartiteGraph X Y) (e : G.edgeSet) :
    ∃ x : X, ∃ y : Y, G.Adj (.inl x) (.inr y) ∧ e.1 = s(.inl x, .inr y) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet] at he
    have hc := hG he
    rcases u with x | y <;> rcases v with x' | y'
    · simp at hc
    · exact ⟨x, y', he, rfl⟩
    · exact ⟨x', y, he.symm, Sym2.eq_swap⟩
    · simp at hc

/-- Every edge containing `v` has the form `s(v, w)` with `v ≠ w` and `G.Adj v w`. -/
theorem edge_eq_s_of_mem {v : X ⊕ Y} {e : G.edgeSet} (hv : v ∈ e.1) :
    ∃ w : X ⊕ Y, v ≠ w ∧ G.Adj v w ∧ e.1 = s(v, w) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet] at he
    change v ∈ s(a, b) at hv
    rw [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact ⟨b, G.ne_of_adj he, he, rfl⟩
    · exact ⟨a, G.ne_of_adj he.symm, he.symm, Sym2.eq_swap⟩

/-- Under `hG`, compatible subsets `U : Set Y` and `V : Set G.edgeSet` have equal intersection
cardinalities at `.inl x`. -/
theorem ncard_leftNeighbors_inter_eq (hG : G ≤ completeBipartiteGraph X Y) (x : X)
    (U : Set Y) (V : Set G.edgeSet)
    (hcompat : ∀ ⦃y : Y⦄ (hy : G.Adj (.inl x) (.inr y)),
      (⟨s(.inl x, .inr y), (SimpleGraph.mem_edgeSet G).mpr hy⟩ : G.edgeSet) ∈ V ↔ y ∈ U) :
    (edgeIncident G (.inl x) ∩ V).ncard = (leftNeighbors G x ∩ U).ncard := by
  symm
  refine Set.ncard_congr
    (fun y hy ↦ (⟨s(.inl x, .inr y), (SimpleGraph.mem_edgeSet G).mpr hy.1⟩ : G.edgeSet))
    ?_ ?_ ?_
  · intro y hy; exact ⟨by simp [edgeIncident_def], (hcompat hy.1).mpr hy.2⟩
  · intro y₁ y₂ _ _ h
    have h1 : s(Sum.inl x, Sum.inr y₁) = s(Sum.inl x, Sum.inr y₂) := congrArg Subtype.val h
    rw [Sym2.eq_iff] at h1
    rcases h1 with ⟨_, hy⟩ | ⟨hxy, _⟩
    · exact Sum.inr.inj hy
    · cases hxy
  · rintro ⟨e, he⟩ ⟨hinc, hV⟩
    rcases edge_eq_s_inl_inr_of_le G hG ⟨e, he⟩ with ⟨x', y, hadj, rfl⟩
    have hx' : x' = x := by
      rw [mem_edgeIncident_iff] at hinc
      change Sum.inl x ∈ s(Sum.inl x', Sum.inr y) at hinc
      rw [Sym2.mem_iff] at hinc
      rcases hinc with h | h <;> [exact (Sum.inl.inj h).symm; cases h]
    subst hx'
    exact ⟨y, ⟨hadj, (hcompat hadj).mp hV⟩, rfl⟩

/-- Under `hG`, compatible subsets `U : Set X` and `V : Set G.edgeSet` have equal intersection
cardinalities at `.inr y`. -/
theorem ncard_rightNeighbors_inter_eq (hG : G ≤ completeBipartiteGraph X Y) (y : Y)
    (U : Set X) (V : Set G.edgeSet)
    (hcompat : ∀ ⦃x : X⦄ (hx : G.Adj (.inl x) (.inr y)),
      (⟨s(.inl x, .inr y), (SimpleGraph.mem_edgeSet G).mpr hx⟩ : G.edgeSet) ∈ V ↔ x ∈ U) :
    (edgeIncident G (.inr y) ∩ V).ncard = (rightNeighbors G y ∩ U).ncard := by
  symm
  refine Set.ncard_congr
    (fun x hx ↦ (⟨s(.inl x, .inr y), (SimpleGraph.mem_edgeSet G).mpr hx.1⟩ : G.edgeSet))
    ?_ ?_ ?_
  · intro x hx; exact ⟨by simp [edgeIncident_def], (hcompat hx.1).mpr hx.2⟩
  · intro x₁ x₂ _ _ h
    have h1 : s(Sum.inl x₁, Sum.inr y) = s(Sum.inl x₂, Sum.inr y) := congrArg Subtype.val h
    rw [Sym2.eq_iff] at h1
    rcases h1 with ⟨hx, _⟩ | ⟨hxy, _⟩
    · exact Sum.inl.inj hx
    · cases hxy
  · rintro ⟨e, he⟩ ⟨hinc, hV⟩
    rcases edge_eq_s_inl_inr_of_le G hG ⟨e, he⟩ with ⟨x, y', hadj, rfl⟩
    have hy' : y' = y := by
      rw [mem_edgeIncident_iff] at hinc
      change Sum.inr y ∈ s(Sum.inl x, Sum.inr y') at hinc
      rw [Sym2.mem_iff] at hinc
      rcases hinc with h | h <;> [cases h; exact (Sum.inr.inj h).symm]
    subst hy'
    exact ⟨x, ⟨hadj, (hcompat hadj).mp hV⟩, rfl⟩

/-- Under `hG`, `|edgeIncident G (.inl x)| = |leftNeighbors G x|`. -/
theorem edgeIncident_inl_ncard_eq (hG : G ≤ completeBipartiteGraph X Y) (x : X) :
    (edgeIncident G (.inl x)).ncard = (leftNeighbors G x).ncard := by
  simpa only [Set.inter_univ] using
    ncard_leftNeighbors_inter_eq G hG x Set.univ Set.univ (fun _ _ ↦ Iff.rfl)

/-- Under `hG`, `|edgeIncident G (.inr y)| = |rightNeighbors G y|`. -/
theorem edgeIncident_inr_ncard_eq (hG : G ≤ completeBipartiteGraph X Y) (y : Y) :
    (edgeIncident G (.inr y)).ncard = (rightNeighbors G y).ncard := by
  simpa only [Set.inter_univ] using
    ncard_rightNeighbors_inter_eq G hG y Set.univ Set.univ (fun _ _ ↦ Iff.rfl)

end EdgeOrder

/-! ### 2. Edge Lifts, Edge-to-Vertex Shifts, and Tangle Maps -/

section EdgeShifts

variable {X Y : Type*} (G : SimpleGraph (X ⊕ Y))

/-- Edge lift `E(A)` of `A ⊆ X`: edges incident with at least one `x ∈ A`. -/
def setEdgeLift (A : Set X) : Set G.edgeSet := {e : G.edgeSet | ∃ x ∈ A, Sum.inl x ∈ e.1}

/-- Definitional expansion of `setEdgeLift`. -/
theorem setEdgeLift_def (A : Set X) :
    setEdgeLift G A = {e : G.edgeSet | ∃ x ∈ A, Sum.inl x ∈ e.1} := by
  unfold setEdgeLift; rfl

@[simp, grind =]
theorem mem_setEdgeLift_iff {A : Set X} {e : G.edgeSet} :
    e ∈ setEdgeLift G A ↔ ∃ x ∈ A, Sum.inl x ∈ e.1 := by
  unfold setEdgeLift; rfl

/-- Symmetric edge lift `E(C)` of `C ⊆ Y`: edges incident with at least one `y ∈ C`. -/
def rightSetEdgeLift (C : Set Y) : Set G.edgeSet := {e : G.edgeSet | ∃ y ∈ C, Sum.inr y ∈ e.1}

/-- Definitional expansion of `rightSetEdgeLift`. -/
theorem rightSetEdgeLift_def (C : Set Y) :
    rightSetEdgeLift G C = {e : G.edgeSet | ∃ y ∈ C, Sum.inr y ∈ e.1} := by
  unfold rightSetEdgeLift; rfl

@[simp, grind =]
theorem mem_rightSetEdgeLift_iff {C : Set Y} {e : G.edgeSet} :
    e ∈ rightSetEdgeLift G C ↔ ∃ y ∈ C, Sum.inr y ∈ e.1 := by
  unfold rightSetEdgeLift; rfl

/-- Union compatibility of `setEdgeLift`. -/
theorem setEdgeLift_union (A B : Set X) :
    setEdgeLift G (A ∪ B) = setEdgeLift G A ∪ setEdgeLift G B := by
  ext e
  simp only [mem_setEdgeLift_iff, Set.mem_union]
  exact ⟨fun ⟨x, hx, hm⟩ ↦ hx.elim (fun h ↦ Or.inl ⟨x, h, hm⟩) (fun h ↦ Or.inr ⟨x, h, hm⟩),
    fun h ↦ h.elim (fun ⟨x, h, hm⟩ ↦ ⟨x, Or.inl h, hm⟩) (fun ⟨x, h, hm⟩ ↦ ⟨x, Or.inr h, hm⟩)⟩

/-- Intersection compatibility of `setEdgeLift` on bipartite graphs. -/
theorem setEdgeLift_inter (hG : G ≤ completeBipartiteGraph X Y) (A B : Set X) :
    setEdgeLift G (A ∩ B) = setEdgeLift G A ∩ setEdgeLift G B := by
  ext e; simp only [mem_setEdgeLift_iff, Set.mem_inter_iff]
  refine ⟨fun ⟨x, ⟨hA, hB⟩, hm⟩ ↦ ⟨⟨x, hA, hm⟩, ⟨x, hB, hm⟩⟩, ?_⟩
  rintro ⟨⟨x₁, hx₁, hm₁⟩, ⟨x₂, hx₂, hm₂⟩⟩
  rcases edge_eq_s_inl_inr_of_le G hG e with ⟨x, _, _, heq⟩
  rw [heq, Sym2.mem_iff] at hm₁ hm₂
  have h1 : x₁ = x := by rcases hm₁ with h | h <;> [exact Sum.inl.inj h; cases h]
  have h2 : x₂ = x := by rcases hm₂ with h | h <;> [exact Sum.inl.inj h; cases h]
  exact ⟨x, ⟨h1 ▸ hx₁, h2 ▸ hx₂⟩, by rw [heq]; exact (Sym2.mem_iff).mpr (Or.inl rfl)⟩

/-- Union compatibility of `rightSetEdgeLift`. -/
theorem rightSetEdgeLift_union (C D : Set Y) :
    rightSetEdgeLift G (C ∪ D) = rightSetEdgeLift G C ∪ rightSetEdgeLift G D := by
  ext e
  simp only [mem_rightSetEdgeLift_iff, Set.mem_union]
  exact ⟨fun ⟨y, hy, hm⟩ ↦ hy.elim (fun h ↦ Or.inl ⟨y, h, hm⟩) (fun h ↦ Or.inr ⟨y, h, hm⟩),
    fun h ↦ h.elim (fun ⟨y, h, hm⟩ ↦ ⟨y, Or.inl h, hm⟩) (fun ⟨y, h, hm⟩ ↦ ⟨y, Or.inr h, hm⟩)⟩

/-- Intersection compatibility of `rightSetEdgeLift` on bipartite graphs. -/
theorem rightSetEdgeLift_inter (hG : G ≤ completeBipartiteGraph X Y) (C D : Set Y) :
    rightSetEdgeLift G (C ∩ D) = rightSetEdgeLift G C ∩ rightSetEdgeLift G D := by
  ext e; simp only [mem_rightSetEdgeLift_iff, Set.mem_inter_iff]
  refine ⟨fun ⟨y, ⟨hC, hD⟩, hm⟩ ↦ ⟨⟨y, hC, hm⟩, ⟨y, hD, hm⟩⟩, ?_⟩
  rintro ⟨⟨y₁, hy₁, hm₁⟩, ⟨y₂, hy₂, hm₂⟩⟩
  rcases edge_eq_s_inl_inr_of_le G hG e with ⟨_, y, _, heq⟩
  rw [heq, Sym2.mem_iff] at hm₁ hm₂
  have h1 : y₁ = y := by rcases hm₁ with h | h <;> [cases h; exact Sum.inr.inj h]
  have h2 : y₂ = y := by rcases hm₂ with h | h <;> [cases h; exact Sum.inr.inj h]
  exact ⟨y, ⟨h1 ▸ hy₁, h2 ▸ hy₂⟩, by rw [heq]; exact (Sym2.mem_iff).mpr (Or.inr rfl)⟩

theorem mem_setEdgeLift_of_inl_inr
    {A : Set X} {x : X} {y : Y} (hx : G.Adj (.inl x) (.inr y)) :
    (⟨s(.inl x, .inr y), (SimpleGraph.mem_edgeSet G).mpr hx⟩ : G.edgeSet) ∈ setEdgeLift G A ↔
      x ∈ A := by
  rw [mem_setEdgeLift_iff]
  refine ⟨fun ⟨_, hx', hm⟩ ↦ ?_, fun hxA ↦ ⟨x, hxA, (Sym2.mem_iff).mpr (Or.inl rfl)⟩⟩
  rw [Sym2.mem_iff] at hm
  rcases hm with h | h <;> [exact Sum.inl.inj h ▸ hx'; cases h]

theorem mem_rightSetEdgeLift_of_inl_inr
    {C : Set Y} {x : X} {y : Y} (hy : G.Adj (.inl x) (.inr y)) :
    (⟨s(.inl x, .inr y), (SimpleGraph.mem_edgeSet G).mpr hy⟩ : G.edgeSet) ∈
        rightSetEdgeLift G C ↔ y ∈ C := by
  rw [mem_rightSetEdgeLift_iff]
  refine ⟨fun ⟨_, hy', hm⟩ ↦ ?_, fun hyC ↦ ⟨y, hyC, (Sym2.mem_iff).mpr (Or.inr rfl)⟩⟩
  rw [Sym2.mem_iff] at hm
  rcases hm with h | h <;> [cases h; exact Sum.inr.inj h ▸ hy']

/-- Induced edge separation `(A, B)^E := (E(A), E(B))` for `(A, B) ∈ S(X)`. -/
def setToEdgeSep (hG : G ≤ completeBipartiteGraph X Y)
    (s : SetSeparation X) : SetSeparation G.edgeSet where
  fst := setEdgeLift G s.fst
  snd := setEdgeLift G s.snd
  union_eq := by
    rw [← setEdgeLift_union, s.union_eq]
    ext e; simp only [mem_setEdgeLift_iff, Set.mem_univ, true_and, iff_true]
    rcases edge_eq_s_inl_inr_of_le G hG e with ⟨x, _, _, heq⟩
    exact ⟨x, by rw [heq]; exact (Sym2.mem_iff).mpr (Or.inl rfl)⟩

@[simp, grind =]
theorem setToEdgeSep_fst (hG : G ≤ completeBipartiteGraph X Y) (s : SetSeparation X) :
    (setToEdgeSep G hG s).fst = setEdgeLift G s.fst := by
  unfold setToEdgeSep; rfl

@[simp, grind =]
theorem setToEdgeSep_snd (hG : G ≤ completeBipartiteGraph X Y) (s : SetSeparation X) :
    (setToEdgeSep G hG s).snd = setEdgeLift G s.snd := by
  unfold setToEdgeSep; rfl

/-- Definitional expansion of `setToEdgeSep`. -/
theorem setToEdgeSep_def (hG : G ≤ completeBipartiteGraph X Y) (s : SetSeparation X) :
    setToEdgeSep G hG s =
      ⟨setEdgeLift G s.fst, setEdgeLift G s.snd,
        by rw [← setToEdgeSep_fst G hG s, ← setToEdgeSep_snd G hG s]
           exact (setToEdgeSep G hG s).union_eq⟩ := by
  ext e <;> simp

@[simp, grind =]
theorem setToEdgeSep_rev (hG : G ≤ completeBipartiteGraph X Y) (s : SetSeparation X) :
    setToEdgeSep G hG (SeparationOrder.rev s) =
      SeparationOrder.rev (setToEdgeSep G hG s) := by
  ext e <;> simp

@[simp, grind =]
theorem setToEdgeSep_sup (hG : G ≤ completeBipartiteGraph X Y) (s₁ s₂ : SetSeparation X) :
    setToEdgeSep G hG (s₁ ⊔ s₂) = setToEdgeSep G hG s₁ ⊔ setToEdgeSep G hG s₂ := by
  ext e <;> simp [setEdgeLift_union, setEdgeLift_inter G hG]

@[simp, grind =]
theorem setToEdgeSep_inf (hG : G ≤ completeBipartiteGraph X Y) (s₁ s₂ : SetSeparation X) :
    setToEdgeSep G hG (s₁ ⊓ s₂) = setToEdgeSep G hG s₁ ⊓ setToEdgeSep G hG s₂ := by
  ext e <;> simp [setEdgeLift_union, setEdgeLift_inter G hG]

/-- `setToEdgeSep` is monotone with respect to separation order. -/
theorem setToEdgeSep_mono (hG : G ≤ completeBipartiteGraph X Y)
    {s₁ s₂ : SetSeparation X} (hle : s₁ ≤ s₂) :
    setToEdgeSep G hG s₁ ≤ setToEdgeSep G hG s₂ := by
  refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
  · rw [setToEdgeSep_fst, mem_setEdgeLift_iff] at he ⊢
    rcases he with ⟨x, hx, hm⟩
    exact ⟨x, hle.1 hx, hm⟩
  · rw [setToEdgeSep_snd, mem_setEdgeLift_iff] at he ⊢
    rcases he with ⟨x, hx, hm⟩
    exact ⟨x, hle.2 hx, hm⟩

/-- Symmetric induced edge separation `(C, D)^E := (E(C), E(D))` for `(C, D) ∈ S(Y)`. -/
def rightSetToEdgeSep (hG : G ≤ completeBipartiteGraph X Y)
    (t : SetSeparation Y) : SetSeparation G.edgeSet where
  fst := rightSetEdgeLift G t.fst
  snd := rightSetEdgeLift G t.snd
  union_eq := by
    rw [← rightSetEdgeLift_union, t.union_eq]
    ext e; simp only [mem_rightSetEdgeLift_iff, Set.mem_univ, true_and, iff_true]
    rcases edge_eq_s_inl_inr_of_le G hG e with ⟨_, y, _, heq⟩
    exact ⟨y, by rw [heq]; exact (Sym2.mem_iff).mpr (Or.inr rfl)⟩

@[simp, grind =]
theorem rightSetToEdgeSep_fst (hG : G ≤ completeBipartiteGraph X Y) (t : SetSeparation Y) :
    (rightSetToEdgeSep G hG t).fst = rightSetEdgeLift G t.fst := by
  unfold rightSetToEdgeSep; rfl

@[simp, grind =]
theorem rightSetToEdgeSep_snd (hG : G ≤ completeBipartiteGraph X Y) (t : SetSeparation Y) :
    (rightSetToEdgeSep G hG t).snd = rightSetEdgeLift G t.snd := by
  unfold rightSetToEdgeSep; rfl

/-- Definitional expansion of `rightSetToEdgeSep`. -/
theorem rightSetToEdgeSep_def (hG : G ≤ completeBipartiteGraph X Y) (t : SetSeparation Y) :
    rightSetToEdgeSep G hG t =
      ⟨rightSetEdgeLift G t.fst, rightSetEdgeLift G t.snd,
        by rw [← rightSetToEdgeSep_fst G hG t, ← rightSetToEdgeSep_snd G hG t]
           exact (rightSetToEdgeSep G hG t).union_eq⟩ := by
  ext e <;> simp

@[simp, grind =]
theorem rightSetToEdgeSep_rev (hG : G ≤ completeBipartiteGraph X Y) (t : SetSeparation Y) :
    rightSetToEdgeSep G hG (SeparationOrder.rev t) =
      SeparationOrder.rev (rightSetToEdgeSep G hG t) := by
  ext e <;> simp

@[simp, grind =]
theorem rightSetToEdgeSep_sup (hG : G ≤ completeBipartiteGraph X Y)
    (t₁ t₂ : SetSeparation Y) :
    rightSetToEdgeSep G hG (t₁ ⊔ t₂) =
      rightSetToEdgeSep G hG t₁ ⊔ rightSetToEdgeSep G hG t₂ := by
  ext e <;> simp [rightSetEdgeLift_union, rightSetEdgeLift_inter G hG]

@[simp, grind =]
theorem rightSetToEdgeSep_inf (hG : G ≤ completeBipartiteGraph X Y)
    (t₁ t₂ : SetSeparation Y) :
    rightSetToEdgeSep G hG (t₁ ⊓ t₂) =
      rightSetToEdgeSep G hG t₁ ⊓ rightSetToEdgeSep G hG t₂ := by
  ext e <;> simp [rightSetEdgeLift_union, rightSetEdgeLift_inter G hG]

/-- Edge-to-left shift `(C, D)^◀ := (C^◀_D, D^◀_C)` on `X`. -/
noncomputable def edgeToLeftSep (t : SetSeparation G.edgeSet) : SetSeparation X where
  fst := {x : X | (edgeIncident G (.inl x) ∩ t.snd).ncard ≤
    (edgeIncident G (.inl x) ∩ t.fst).ncard}
  snd := {x : X | (edgeIncident G (.inl x) ∩ t.fst).ncard ≤
    (edgeIncident G (.inl x) ∩ t.snd).ncard}
  union_eq := by
    ext x; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact le_total _ _

@[simp, grind =]
theorem mem_edgeToLeftSep_fst (t : SetSeparation G.edgeSet) (x : X) :
    x ∈ (edgeToLeftSep G t).fst ↔
      (edgeIncident G (.inl x) ∩ t.snd).ncard ≤
        (edgeIncident G (.inl x) ∩ t.fst).ncard := by
  unfold edgeToLeftSep; rfl

@[simp, grind =]
theorem mem_edgeToLeftSep_snd (t : SetSeparation G.edgeSet) (x : X) :
    x ∈ (edgeToLeftSep G t).snd ↔
      (edgeIncident G (.inl x) ∩ t.fst).ncard ≤
        (edgeIncident G (.inl x) ∩ t.snd).ncard := by
  unfold edgeToLeftSep; rfl

/-- Definitional expansion of `edgeToLeftSep`. -/
theorem edgeToLeftSep_def (t : SetSeparation G.edgeSet) :
    edgeToLeftSep G t =
      ⟨{x : X | (edgeIncident G (.inl x) ∩ t.snd).ncard ≤
          (edgeIncident G (.inl x) ∩ t.fst).ncard},
       {x : X | (edgeIncident G (.inl x) ∩ t.fst).ncard ≤
          (edgeIncident G (.inl x) ∩ t.snd).ncard},
       by ext x; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          exact le_total _ _⟩ := by
  ext x <;> simp

@[simp, grind =]
theorem edgeToLeftSep_rev (t : SetSeparation G.edgeSet) :
    edgeToLeftSep G (SeparationOrder.rev t) = SeparationOrder.rev (edgeToLeftSep G t) := by
  ext x <;> simp

/-- Symmetric edge-to-right shift `(C, D)^▶` on `Y`. -/
noncomputable def edgeToRightSep (t : SetSeparation G.edgeSet) : SetSeparation Y where
  fst := {y : Y | (edgeIncident G (.inr y) ∩ t.snd).ncard ≤
    (edgeIncident G (.inr y) ∩ t.fst).ncard}
  snd := {y : Y | (edgeIncident G (.inr y) ∩ t.fst).ncard ≤
    (edgeIncident G (.inr y) ∩ t.snd).ncard}
  union_eq := by
    ext y; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact le_total _ _

@[simp, grind =]
theorem mem_edgeToRightSep_fst (t : SetSeparation G.edgeSet) (y : Y) :
    y ∈ (edgeToRightSep G t).fst ↔
      (edgeIncident G (.inr y) ∩ t.snd).ncard ≤
        (edgeIncident G (.inr y) ∩ t.fst).ncard := by
  unfold edgeToRightSep; rfl

@[simp, grind =]
theorem mem_edgeToRightSep_snd (t : SetSeparation G.edgeSet) (y : Y) :
    y ∈ (edgeToRightSep G t).snd ↔
      (edgeIncident G (.inr y) ∩ t.fst).ncard ≤
        (edgeIncident G (.inr y) ∩ t.snd).ncard := by
  unfold edgeToRightSep; rfl

/-- Definitional expansion of `edgeToRightSep`. -/
theorem edgeToRightSep_def (t : SetSeparation G.edgeSet) :
    edgeToRightSep G t =
      ⟨{y : Y | (edgeIncident G (.inr y) ∩ t.snd).ncard ≤
          (edgeIncident G (.inr y) ∩ t.fst).ncard},
       {y : Y | (edgeIncident G (.inr y) ∩ t.fst).ncard ≤
          (edgeIncident G (.inr y) ∩ t.snd).ncard},
       by ext y; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          exact le_total _ _⟩ := by
  ext y <;> simp

@[simp, grind =]
theorem edgeToRightSep_rev (t : SetSeparation G.edgeSet) :
    edgeToRightSep G (SeparationOrder.rev t) = SeparationOrder.rev (edgeToRightSep G t) := by
  ext y <;> simp

/-- Pullback `τ_E := {t ∈ S(E) | t^◀ ∈ τ}` from `S(X)` to `S(E)`. -/
noncomputable def leftTangleEdge (τ : Set (SetSeparation X)) : Set (SetSeparation G.edgeSet) :=
  {t : SetSeparation G.edgeSet | edgeToLeftSep G t ∈ τ}

/-- Pullback `τ_E := {t ∈ S(E) | t^▶ ∈ τ}` from `S(Y)` to `S(E)`. -/
noncomputable def rightTangleEdge (τ : Set (SetSeparation Y)) : Set (SetSeparation G.edgeSet) :=
  {t : SetSeparation G.edgeSet | edgeToRightSep G t ∈ τ}

/-- Pushforward `τ_X := {t^◀ | t ∈ τ}` from `S(E)` to `S(X)`. -/
noncomputable def edgeTangleLeft (τ : Set (SetSeparation G.edgeSet)) : Set (SetSeparation X) :=
  edgeToLeftSep G '' τ

/-- Pushforward `τ_Y := {t^▶ | t ∈ τ}` from `S(E)` to `S(Y)`. -/
noncomputable def edgeTangleRight (τ : Set (SetSeparation G.edgeSet)) : Set (SetSeparation Y) :=
  edgeToRightSep G '' τ

/-- Pullback `{}^X τ := {s ∈ S(X) | s^E ∈ τ}` from `S(E)` to `S(X)`. -/
def leftPullbackEdge (hG : G ≤ completeBipartiteGraph X Y)
    (τ : Set (SetSeparation G.edgeSet)) : Set (SetSeparation X) :=
  {s : SetSeparation X | setToEdgeSep G hG s ∈ τ}

/-- Pullback `{}^Y τ := {t ∈ S(Y) | t^E ∈ τ}` from `S(E)` to `S(Y)`. -/
def rightPullbackEdge (hG : G ≤ completeBipartiteGraph X Y)
    (τ : Set (SetSeparation G.edgeSet)) : Set (SetSeparation Y) :=
  {t : SetSeparation Y | rightSetToEdgeSep G hG t ∈ τ}

@[simp, grind =]
theorem mem_leftTangleEdge_iff {τ : Set (SetSeparation X)} {t : SetSeparation G.edgeSet} :
    t ∈ leftTangleEdge G τ ↔ edgeToLeftSep G t ∈ τ := by
  unfold leftTangleEdge; rfl

@[simp, grind =]
theorem mem_rightTangleEdge_iff {τ : Set (SetSeparation Y)} {t : SetSeparation G.edgeSet} :
    t ∈ rightTangleEdge G τ ↔ edgeToRightSep G t ∈ τ := by
  unfold rightTangleEdge; rfl

@[simp, grind =]
theorem mem_edgeTangleLeft_iff {τ : Set (SetSeparation G.edgeSet)} {s : SetSeparation X} :
    s ∈ edgeTangleLeft G τ ↔ ∃ t ∈ τ, edgeToLeftSep G t = s := by
  unfold edgeTangleLeft; rfl

@[simp, grind =]
theorem mem_edgeTangleRight_iff {τ : Set (SetSeparation G.edgeSet)} {s : SetSeparation Y} :
    s ∈ edgeTangleRight G τ ↔ ∃ t ∈ τ, edgeToRightSep G t = s := by
  unfold edgeTangleRight; rfl

@[simp, grind =]
theorem mem_leftPullbackEdge_iff {hG : G ≤ completeBipartiteGraph X Y}
    {τ : Set (SetSeparation G.edgeSet)} {s : SetSeparation X} :
    s ∈ leftPullbackEdge G hG τ ↔ setToEdgeSep G hG s ∈ τ := by
  unfold leftPullbackEdge; rfl

@[simp, grind =]
theorem mem_rightPullbackEdge_iff {hG : G ≤ completeBipartiteGraph X Y}
    {τ : Set (SetSeparation G.edgeSet)} {t : SetSeparation Y} :
    t ∈ rightPullbackEdge G hG τ ↔ rightSetToEdgeSep G hG t ∈ τ := by
  unfold rightPullbackEdge; rfl

theorem edgeIncident_inl_inter_setEdgeLift_of_mem {A : Set X} {x : X} (hx : x ∈ A) :
    edgeIncident G (.inl x) ∩ setEdgeLift G A = edgeIncident G (.inl x) := by
  ext e; simp only [Set.mem_inter_iff, mem_edgeIncident_iff, mem_setEdgeLift_iff]
  exact ⟨And.left, fun h ↦ ⟨h, ⟨x, hx, h⟩⟩⟩

theorem edgeIncident_inl_inter_setEdgeLift_of_notMem
    (hG : G ≤ completeBipartiteGraph X Y) {A : Set X} {x : X} (hx : x ∉ A) :
    edgeIncident G (.inl x) ∩ setEdgeLift G A = ∅ := by
  ext e; simp only [Set.mem_inter_iff, mem_edgeIncident_iff, mem_setEdgeLift_iff,
    Set.mem_empty_iff_false, iff_false, not_and]
  rintro hinc ⟨x', hx', hmem⟩
  rcases edge_eq_s_inl_inr_of_le G hG e with ⟨x'', _, _, heq⟩
  rw [heq, Sym2.mem_iff] at hinc hmem
  have h1 : x'' = x := by rcases hinc with h | h <;> [exact Sum.inl.inj h.symm; cases h]
  have h2 : x'' = x' := by rcases hmem with h | h <;> [exact Sum.inl.inj h.symm; cases h]
  exact hx (h1 ▸ h2 ▸ hx')

private theorem setEdgeLift_ncard_le_iff [Finite Y] (hG : G ≤ completeBipartiteGraph X Y)
    (hx : ∀ x : X, (leftNeighbors G x).Nonempty) {A B : Set X} (huniv : A ∪ B = Set.univ)
    (x : X) :
    (edgeIncident G (.inl x) ∩ setEdgeLift G B).ncard ≤
      (edgeIncident G (.inl x) ∩ setEdgeLift G A).ncard ↔ x ∈ A := by
  have hpos : 0 < (edgeIncident G (.inl x)).ncard := by
    rw [edgeIncident_inl_ncard_eq G hG x]; exact (Set.ncard_pos (Set.toFinite _)).mpr (hx x)
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B
  · rw [edgeIncident_inl_inter_setEdgeLift_of_mem G hA,
      edgeIncident_inl_inter_setEdgeLift_of_mem G hB]; simp [hA]
  · rw [edgeIncident_inl_inter_setEdgeLift_of_mem G hA,
      edgeIncident_inl_inter_setEdgeLift_of_notMem G hG hB]; simp [hA]
  · rw [edgeIncident_inl_inter_setEdgeLift_of_notMem G hG hA,
      edgeIncident_inl_inter_setEdgeLift_of_mem G hB, Set.ncard_empty]
    exact ⟨fun h ↦ absurd h (not_le_of_gt hpos), fun h ↦ absurd h hA⟩
  · have hmem : x ∈ A ∪ B := huniv.symm ▸ Set.mem_univ x
    exact absurd hmem (not_or.mpr ⟨hA, hB⟩)

/-- When every `x ∈ X` has at least one neighbor in `Y`, `((A, B)^E)^◀ = (A, B)`. -/
theorem edgeToLeftSep_setToEdgeSep [Finite Y] (hG : G ≤ completeBipartiteGraph X Y)
    (hx : ∀ x : X, (leftNeighbors G x).Nonempty) (s : SetSeparation X) :
    edgeToLeftSep G (setToEdgeSep G hG s) = s := by
  ext x
  · rw [mem_edgeToLeftSep_fst, setToEdgeSep_fst, setToEdgeSep_snd]
    exact setEdgeLift_ncard_le_iff G hG hx s.union_eq x
  · rw [mem_edgeToLeftSep_snd, setToEdgeSep_fst, setToEdgeSep_snd]
    exact setEdgeLift_ncard_le_iff G hG hx (Set.union_comm _ _ ▸ s.union_eq) x

/-- `{}^X τ ⊆ τ_X` whenever every vertex in `X` has a neighbor in `Y`. -/
theorem leftPullbackEdge_subset_edgeTangleLeft [Finite Y] (hG : G ≤ completeBipartiteGraph X Y)
    (hx : ∀ x : X, (leftNeighbors G x).Nonempty) (τ : Set (SetSeparation G.edgeSet)) :
    leftPullbackEdge G hG τ ⊆ edgeTangleLeft G τ :=
  fun s hs ↦ ⟨setToEdgeSep G hG s, hs, edgeToLeftSep_setToEdgeSep G hG hx s⟩

/-- Lifting `t ∈ S(Y)` to `S(E)` and shifting back to `X` recovers `shiftLeft G t`. -/
theorem edgeToLeftSep_rightSetToEdgeSep (hG : G ≤ completeBipartiteGraph X Y)
    (t : SetSeparation Y) :
    edgeToLeftSep G (rightSetToEdgeSep G hG t) = shiftLeft G t := by
  ext x <;>
    simp only [mem_edgeToLeftSep_fst, mem_edgeToLeftSep_snd, mem_shiftLeft_fst, mem_shiftLeft_snd,
      rightSetToEdgeSep_fst, rightSetToEdgeSep_snd] <;>
    rw [ncard_leftNeighbors_inter_eq G hG x t.snd (rightSetEdgeLift G t.snd)
          (fun _ hy ↦ mem_rightSetEdgeLift_of_inl_inr G hy),
        ncard_leftNeighbors_inter_eq G hG x t.fst (rightSetEdgeLift G t.fst)
          (fun _ hy ↦ mem_rightSetEdgeLift_of_inl_inr G hy)]

end EdgeShifts

/-! ### 3. Graph Symmetry `X ↔ Y` for Edge Separations -/

section EdgeSymmetry

variable {X Y : Type*} (G : SimpleGraph (X ⊕ Y))

/-- Canonical edge equivalence between `(G.comap (Equiv.sumComm Y X)).edgeSet` and
`G.edgeSet`. -/
def edgeSwapEquiv : (G.comap (Equiv.sumComm Y X)).edgeSet ≃ G.edgeSet where
  toFun e := ⟨e.1.map (Equiv.sumComm Y X), by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      exact (SimpleGraph.mem_edgeSet G).mpr he⟩
  invFun e := ⟨e.1.map (Equiv.sumComm X Y), by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v => simpa [SimpleGraph.mem_edgeSet, SimpleGraph.comap_adj] using he⟩
  left_inv e := by
    ext : 1; rcases e with ⟨e, _⟩; induction e using Sym2.ind with | _ u v => simp
  right_inv e := by
    ext : 1; rcases e with ⟨e, _⟩; induction e using Sym2.ind with | _ u v => simp

@[simp, grind =]
theorem edgeSwapEquiv_mem_iff (e : (G.comap (Equiv.sumComm Y X)).edgeSet) (v : Y ⊕ X) :
    v.swap ∈ (edgeSwapEquiv G e).1 ↔ v ∈ e.1 := by
  unfold edgeSwapEquiv
  rcases e with ⟨e, _⟩
  induction e using Sym2.ind with
  | _ a b =>
    change v.swap ∈ s(a.swap, b.swap) ↔ v ∈ s(a, b)
    cases v <;> cases a <;> cases b <;> simp [Sym2.mem_iff]

/-- Induced equivalence between edge separations of `G.comap (Equiv.sumComm Y X)` and `G`. -/
def sepSwapEquiv :
    SetSeparation (G.comap (Equiv.sumComm Y X)).edgeSet ≃ SetSeparation G.edgeSet where
  toFun t := ⟨(edgeSwapEquiv G).symm ⁻¹' t.fst, (edgeSwapEquiv G).symm ⁻¹' t.snd, by
    ext e; simp only [Set.mem_union, Set.mem_preimage, Set.mem_univ, iff_true]
    exact t.mem_fst_or_snd ((edgeSwapEquiv G).symm e)⟩
  invFun t := ⟨edgeSwapEquiv G ⁻¹' t.fst, edgeSwapEquiv G ⁻¹' t.snd, by
    ext e; simp only [Set.mem_union, Set.mem_preimage, Set.mem_univ, iff_true]
    exact t.mem_fst_or_snd (edgeSwapEquiv G e)⟩
  left_inv t := by ext e <;> simp
  right_inv t := by ext e <;> simp

@[simp, grind =]
theorem sepSwapEquiv_fst (t : SetSeparation (G.comap (Equiv.sumComm Y X)).edgeSet) :
    (sepSwapEquiv G t).fst = (edgeSwapEquiv G).symm ⁻¹' t.fst := by
  unfold sepSwapEquiv; rfl

@[simp, grind =]
theorem sepSwapEquiv_snd (t : SetSeparation (G.comap (Equiv.sumComm Y X)).edgeSet) :
    (sepSwapEquiv G t).snd = (edgeSwapEquiv G).symm ⁻¹' t.snd := by
  unfold sepSwapEquiv; rfl

@[simp, grind =]
theorem sepSwapEquiv_symm_fst (t : SetSeparation G.edgeSet) :
    ((sepSwapEquiv G).symm t).fst = edgeSwapEquiv G ⁻¹' t.fst := by
  unfold sepSwapEquiv; rfl

@[simp, grind =]
theorem sepSwapEquiv_symm_snd (t : SetSeparation G.edgeSet) :
    ((sepSwapEquiv G).symm t).snd = edgeSwapEquiv G ⁻¹' t.snd := by
  unfold sepSwapEquiv; rfl

@[simp, grind =]
theorem sepSwapEquiv_rev (t : SetSeparation (G.comap (Equiv.sumComm Y X)).edgeSet) :
    sepSwapEquiv G (SeparationOrder.rev t) = SeparationOrder.rev (sepSwapEquiv G t) := by
  ext e <;> simp

@[simp, grind =]
theorem sepSwapEquiv_sup (t₁ t₂ : SetSeparation (G.comap (Equiv.sumComm Y X)).edgeSet) :
    sepSwapEquiv G (t₁ ⊔ t₂) = sepSwapEquiv G t₁ ⊔ sepSwapEquiv G t₂ := by
  ext e <;> simp

/-- Order-preservation equivalence for `sepSwapEquiv G`. -/
theorem sepSwapEquiv_le_iff {t₁ t₂ : SetSeparation (G.comap (Equiv.sumComm Y X)).edgeSet} :
    sepSwapEquiv G t₁ ≤ sepSwapEquiv G t₂ ↔ t₁ ≤ t₂ := by
  simp only [SetSeparation.le_iff, sepSwapEquiv_fst, sepSwapEquiv_snd]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
    · have := @h1 (edgeSwapEquiv G e) (by simpa using he); simpa using this
    · have := @h2 (edgeSwapEquiv G e) (by simpa using he); simpa using this
  · rintro ⟨h1, h2⟩
    exact ⟨fun e he ↦ h1 he, fun e he ↦ h2 he⟩

private theorem ncard_edgeIncident_swap (v : Y ⊕ X)
    (A : Set (G.comap (Equiv.sumComm Y X)).edgeSet) :
    (edgeIncident (G.comap (Equiv.sumComm Y X)) v ∩ A).ncard =
      (edgeIncident G (Equiv.sumComm Y X v) ∩ ((edgeSwapEquiv G).symm ⁻¹' A)).ncard := by
  refine Set.ncard_congr (fun e _ ↦ edgeSwapEquiv G e) ?_ ?_ ?_
  · intro e he; exact ⟨(edgeSwapEquiv_mem_iff G e v).mpr he.1, by simpa using he.2⟩
  · intro e₁ e₂ _ _ h; exact (edgeSwapEquiv G).injective h
  · intro e he
    refine ⟨(edgeSwapEquiv G).symm e, ⟨?_, he.2⟩, (edgeSwapEquiv G).apply_symm_apply e⟩
    exact (edgeSwapEquiv_mem_iff G ((edgeSwapEquiv G).symm e) v).mp (by simpa using he.1)

/-- `edgeOrder` is preserved under swapping `X` and `Y`. -/
theorem edgeOrder_swap [Fintype X] [Fintype Y]
    (t : SetSeparation (G.comap (Equiv.sumComm Y X)).edgeSet) :
    edgeOrder (G.comap (Equiv.sumComm Y X)) t = edgeOrder G (sepSwapEquiv G t) := by
  simp only [edgeOrder_def, incidenceOrder_def]
  refine Fintype.sum_equiv (Equiv.sumComm Y X) _ _ fun v ↦ ?_
  have h1 := ncard_edgeIncident_swap G v t.fst
  have h2 := ncard_edgeIncident_swap G v t.snd
  have h12 : (edgeIncident (G.comap (Equiv.sumComm Y X)) v ∩ t.fst ∩ t.snd).ncard =
      (edgeIncident G (Equiv.sumComm Y X v) ∩
        (sepSwapEquiv G t).fst ∩ (sepSwapEquiv G t).snd).ncard := by
    rw [Set.inter_assoc, Set.inter_assoc]; exact ncard_edgeIncident_swap G v (t.fst ∩ t.snd)
  simp only [fiberOrder_def, sepSwapEquiv_fst, sepSwapEquiv_snd, h1, h2, h12]

/-- `edgeToLeftSep` on the swapped graph coincides with `edgeToRightSep` across
`sepSwapEquiv G`. -/
theorem edgeToLeftSep_swap (t : SetSeparation (G.comap (Equiv.sumComm Y X)).edgeSet) :
    edgeToLeftSep (G.comap (Equiv.sumComm Y X)) t = edgeToRightSep G (sepSwapEquiv G t) := by
  ext y <;>
    simp only [mem_edgeToLeftSep_fst, mem_edgeToLeftSep_snd, mem_edgeToRightSep_fst,
      mem_edgeToRightSep_snd, sepSwapEquiv_fst, sepSwapEquiv_snd,
      ncard_edgeIncident_swap G (.inl y), Equiv.sumComm_apply, Sum.swap_inl]

/-- Swapping vertex parts preserves the `completeBipartiteGraph` bound. -/
theorem comap_le_completeBipartite (hG : G ≤ completeBipartiteGraph X Y) :
    G.comap (Equiv.sumComm Y X) ≤ completeBipartiteGraph Y X := by
  rintro (y₁ | x₁) (y₂ | x₂) hadj
  · have := hG hadj; simp at this
  · simp
  · simp
  · have := hG hadj; simp at this

theorem sepSwapEquiv_setToEdgeSep (hG : G ≤ completeBipartiteGraph X Y) (t : SetSeparation Y) :
    sepSwapEquiv G (setToEdgeSep (G.comap (Equiv.sumComm Y X))
      (comap_le_completeBipartite G hG) t) = rightSetToEdgeSep G hG t := by
  ext e <;> simp only [sepSwapEquiv_fst, sepSwapEquiv_snd, Set.mem_preimage, setToEdgeSep_fst,
    setToEdgeSep_snd, rightSetToEdgeSep_fst, rightSetToEdgeSep_snd, mem_setEdgeLift_iff,
    mem_rightSetEdgeLift_iff] <;>
    exact ⟨fun ⟨y, hy, hm⟩ ↦ ⟨y, hy, by
        simpa using (edgeSwapEquiv_mem_iff G ((edgeSwapEquiv G).symm e) (.inl y)).mpr hm⟩,
      fun ⟨y, hy, hm⟩ ↦ ⟨y, hy,
        (edgeSwapEquiv_mem_iff G ((edgeSwapEquiv G).symm e) (.inl y)).mp (by simpa using hm)⟩⟩

/-- Transporting a set tangle across `sepSwapEquiv G`. -/
theorem isSetTangle_image_sepSwapEquiv
    {S τ : Set (SetSeparation (G.comap (Equiv.sumComm Y X)).edgeSet)}
    (hτ : IsSetTangle S τ) :
    IsSetTangle (sepSwapEquiv G '' S) (sepSwapEquiv G '' τ) := by
  refine ⟨⟨Set.image_mono hτ.1.subset, ?_⟩, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨?_, ?_⟩
    · rcases hτ.1.mem_or_rev_mem ht with h | h
      · exact Or.inl ⟨t, h, rfl⟩
      · exact Or.inr ⟨SeparationOrder.rev t, h, sepSwapEquiv_rev G t⟩
    · rintro ⟨⟨t₁, ht₁, he₁⟩, ⟨t₂, ht₂, he₂⟩⟩
      have ht₁' : t₁ = t := (sepSwapEquiv G).injective he₁
      have ht₂' : t₂ = SeparationOrder.rev t :=
        (sepSwapEquiv G).injective (he₂.trans (sepSwapEquiv_rev G t).symm)
      subst ht₁'; subst ht₂'
      exact hτ.1.toIsPartialOrientation ht₁ ht₂
  · rintro _ _ _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, rfl⟩ ⟨t₃, ht₃, rfl⟩ huniv
    apply hτ.2 ht₁ ht₂ ht₃
    ext e; simp only [Set.mem_union, Set.mem_univ, iff_true]
    have hm : edgeSwapEquiv G e ∈ (sepSwapEquiv G t₁).fst ∪ (sepSwapEquiv G t₂).fst ∪
        (sepSwapEquiv G t₃).fst := huniv.symm ▸ Set.mem_univ (edgeSwapEquiv G e)
    simpa only [Set.mem_union, sepSwapEquiv_fst, Set.mem_preimage,
      Equiv.symm_apply_apply] using hm

/-- Symmetric form of `edgeToLeftSep_setToEdgeSep` on `Y`. -/
theorem edgeToRightSep_rightSetToEdgeSep [Finite X] (hG : G ≤ completeBipartiteGraph X Y)
    (hy : ∀ y : Y, (rightNeighbors G y).Nonempty) (t : SetSeparation Y) :
    edgeToRightSep G (rightSetToEdgeSep G hG t) = t := by
  have hy' : ∀ y : Y, (leftNeighbors (G.comap (Equiv.sumComm Y X)) y).Nonempty := fun y ↦ by
    simpa [rightNeighbors_eq_leftNeighbors_swap] using hy y
  rw [← sepSwapEquiv_setToEdgeSep G hG t, ← edgeToLeftSep_swap G]
  exact edgeToLeftSep_setToEdgeSep _ (comap_le_completeBipartite G hG) hy' t

/-- Symmetric form of `edgeToLeftSep_rightSetToEdgeSep`: `((A, B)^E)^▶ = (A, B)^▷`. -/
theorem edgeToRightSep_setToEdgeSep (hG : G ≤ completeBipartiteGraph X Y)
    (s : SetSeparation X) :
    edgeToRightSep G (setToEdgeSep G hG s) = shiftRight G s := by
  ext y <;>
    simp only [mem_edgeToRightSep_fst, mem_edgeToRightSep_snd, mem_shiftRight_fst,
      mem_shiftRight_snd, setToEdgeSep_fst, setToEdgeSep_snd] <;>
    rw [ncard_rightNeighbors_inter_eq G hG y s.snd (setEdgeLift G s.snd)
          (fun _ hx ↦ mem_setEdgeLift_of_inl_inr G hx),
        ncard_rightNeighbors_inter_eq G hG y s.fst (setEdgeLift G s.fst)
          (fun _ hx ↦ mem_setEdgeLift_of_inl_inr G hx)]

end EdgeSymmetry

end Papers.arxiv_2109_08398
