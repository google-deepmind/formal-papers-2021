module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saieed Akbari, Arash Beikmohammadi, Sandi
   Klavžar, Nazanin Movarraei, "On the chromatic vertex stability number of graphs",
   arXiv:2108.12994 (arXiv:2108.12994v2), https://arxiv.org/abs/2108.12994, DOI:
   https://doi.org/10.1016/j.ejc.2021.103504. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2108_12994.Defs

import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Cycle Double-Clique Graphs and the Half-Delta Chromatic Stability Problem

Formalization of Remark 3.1 (`\label{rem:1}`) and Problem 3.2 (`\label{problem1}`) in Section 3
(`\label{sec:discuss}`) of Saieed Akbari, Arash Beikmohammadi, Sandi Klavžar, and Nazanin
Movarraei, *On the chromatic vertex stability number of graphs* (`arXiv:2108.12994v2`):

1. **Cycle double-clique construction $G_{n, k}$ (`\label{rem:1}`)**: obtained from $C_{2n}$
   (`2 ≤ n`, `3 ≤ k`) by identifying two disjoint copies of $K_k$ at each cycle vertex, satisfying
   $\chi(G_{n, k}) = k$, $\Delta(G_{n, k}) = 2k$, $\mathrm{vs}_\chi(G_{n, k}) = 2n$, and
   $\mathrm{ivs}_\chi(G_{n, k}) = 3n$.
2. **Open threshold problem (`\label{problem1}`)**: `HalfDeltaIndepVertexStabilityProblem`,
   asking whether $\chi(G) \ge \Delta(G) / 2 + 1$ implies
   $\mathrm{vs}_\chi(G) = \mathrm{ivs}_\chi(G)$ for every finite non-edgeless simple graph, with
   cleared-denominator natural-number and canonical `Fin n` equivalences.

## Main declarations

- **Remark 3.1 construction $G_{n, k}$**: `cycleDoubleCliqueGraph`,
  `instDecidableRelCycleDoubleCliqueGraph`, `cycleDoubleCliqueGraphCycleEmbedding`,
  `cycleDoubleCliqueGraphBladeEmbedding`, `range_cycleDoubleCliqueGraphBladeEmbedding_inter_of_ne`,
  `disjoint_range_cycleDoubleCliqueGraphBladeEmbedding_of_ne`, `cycleDoubleCliqueGraph_ne_bot`,
  `chromaticNumber_cycleDoubleCliqueGraph`, `maxDegree_cycleDoubleCliqueGraph`,
  `chromaticVertexStability_cycleDoubleCliqueGraph`,
  `indepChromaticVertexStability_cycleDoubleCliqueGraph`, `cycleDoubleCliqueGraph_invariants`,
  `chromaticNumber_le_half_maxDegree_and_lt_cycleDoubleCliqueGraph`.
- **Problem 3.2 threshold predicate**: `HalfDeltaIndepVertexStabilityProblem`,
  `halfDeltaIndepVertexStabilityProblem_iff`, `halfDeltaIndepVertexStabilityProblem_iff_nat`,
  `halfDeltaIndepVertexStabilityProblem_iff_fin`, `HalfDeltaIndepVertexStabilityProblem.eq_of_le`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2108.12994v2`), Section 3:
- Remark 3.1 (`\label{rem:1}`, `main.tex` lines 306–310): `cycleDoubleCliqueGraph`,
  `cycleDoubleCliqueGraph_invariants`.
- Problem 3.2 (`\label{problem1}`, `main.tex` lines 314–316):
  `HalfDeltaIndepVertexStabilityProblem`, `halfDeltaIndepVertexStabilityProblem_iff_nat`,
  `halfDeltaIndepVertexStabilityProblem_iff_fin`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2108_12994

open SimpleGraph

section PrivateHelpers

private lemma chromaticNumber_eq_of_embedding_completeGraph_of_colorable {V : Type*}
    {G : SimpleGraph V} {k : ℕ} (emb : completeGraph (Fin k) ↪g G) (hcol : G.Colorable k) :
    G.chromaticNumber = k := by
  refine le_antisymm hcol.chromaticNumber_le ?_
  have htop : (completeGraph (Fin k)).chromaticNumber = k := by simp
  exact htop ▸ chromaticNumber_mono_of_hom emb.toHom

private lemma exists_mem_of_isChromaticVertexStabilizing_of_embedding_completeGraph {V : Type*}
    {G : SimpleGraph V} {k : ℕ} {S : Finset V} (hchi : G.chromaticNumber = k)
    (hS : IsChromaticVertexStabilizing G (S : Set V)) (emb : completeGraph (Fin k) ↪g G) :
    ∃ i : Fin k, emb i ∈ S := by
  by_contra hno; push Not at hno
  let f : completeGraph (Fin k) →g G.induce ((S : Set V)ᶜ) :=
    { toFun := fun i ↦ ⟨emb i, hno i⟩, map_rel' := fun hij ↦ emb.map_rel_iff.mpr hij }
  have hle : (k : ℕ∞) ≤ (G.induce ((S : Set V)ᶜ)).chromaticNumber := by
    have htop : (completeGraph (Fin k)).chromaticNumber = k := by simp
    exact htop ▸ chromaticNumber_mono_of_hom f
  have hEq : (G.induce ((S : Set V)ᶜ)).chromaticNumber + 1 = k :=
    (isChromaticVertexStabilizing_iff.mp hS).trans hchi
  cases hc : (G.induce ((S : Set V)ᶜ)).chromaticNumber with
  | top => rw [hc] at hEq; exact ENat.top_ne_natCast k hEq
  | coe m =>
    rw [hc] at hle hEq
    have : k ≤ m := by exact_mod_cast hle
    have : m + 1 = k := by exact_mod_cast hEq
    omega

private lemma iso_maxDegree_eq {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.maxDegree = H.maxDegree :=
  le_antisymm e.toCopy.maxDegree_mono e.symm.toCopy.maxDegree_mono


private lemma cycleGraph_even_mod_two_ne {n : ℕ} (hn : 2 ≤ n) {u v : Fin (2 * n)}
    (hadj : (cycleGraph (2 * n)).Adj u v) : u.val % 2 ≠ v.val % 2 := by
  have : NeZero (2 * n) := ⟨by omega⟩
  have hstep : ∀ w : Fin (2 * n), (w + 1).val % 2 ≠ w.val % 2 := fun w ↦ by
    rw [Fin.val_add, Fin.val_one' (2 * n), Nat.mod_eq_of_lt (by omega : 1 < 2 * n)]
    by_cases hlast : w.val + 1 = 2 * n
    · rw [hlast, Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt (by omega : w.val + 1 < 2 * n)]; omega
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
  · exact (hstep u).symm
  · exact hstep v

private lemma degree_cycleGraph_of_three_le {m : ℕ} (hm : 3 ≤ m) (u : Fin m) :
    (cycleGraph m).degree u = 2 := by
  have : NeZero m := ⟨by omega⟩
  have hval_add : ∀ i : Fin m, (i + 1).val = if i.val + 1 = m then 0 else i.val + 1 := fun i ↦ by
    rw [Fin.val_add, Fin.val_one' m, Nat.mod_eq_of_lt (by omega : 1 < m)]
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have hne : u + 1 ≠ u - 1 := fun hEq ↦ by
    have hv := congrArg Fin.val (show u + 1 + 1 = u by rw [hEq, sub_add_cancel])
    rw [hval_add (u + 1), hval_add u] at hv; split_ifs at hv <;> omega
  have hnbr : (cycleGraph m).neighborFinset u = {u + 1, u - 1} := by
    ext v; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hadj ↦ ?_, fun hv ↦ ?_⟩
    · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (add_sub_cancel_right v 1).symm
    · rcases hv with rfl | rfl
      · exact TauCeti.cycleGraph_adj_add_one hm u
      · simpa only [sub_add_cancel] using (TauCeti.cycleGraph_adj_add_one hm (u - 1)).symm
  rw [← card_neighborFinset_eq_degree, hnbr, Finset.card_pair hne]

end PrivateHelpers

/-! ### 1. Cycle Double-Clique Construction $G_{n, k}$ -/

section CycleDoubleClique

/-- The graph $G_{n, k}$ obtained from the even cycle $C_{2n}$ by attaching at each cycle vertex
`u : Fin (2 * n)` two complete-graph blades $K_k$ (`b = false` and `b = true`) whose selected apex
vertices are identified with `u`. Cycle vertices are `Sum.inl u` and non-apex blade vertices are
`Sum.inr (u, b, j)` for `j : Fin (k - 1)`. -/
def cycleDoubleCliqueGraph (n k : ℕ) :
    SimpleGraph (Fin (2 * n) ⊕ (Fin (2 * n) × Bool × Fin (k - 1))) where
  Adj
    | .inl u, .inl v => (cycleGraph (2 * n)).Adj u v
    | .inl u, .inr p => u = p.1
    | .inr p, .inl u => p.1 = u
    | .inr p, .inr q => p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2 ≠ q.2.2
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y <;> first | exact h.symm | exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    cases x <;> first | exact (cycleGraph (2 * n)).loopless.irrefl _ h | exact h.2.2 rfl⟩

/-- Decidable adjacency on `cycleDoubleCliqueGraph n k`. -/
instance instDecidableRelCycleDoubleCliqueGraph (n k : ℕ) :
    DecidableRel (cycleDoubleCliqueGraph n k).Adj := fun x y ↦
  match x, y with
  | .inl u, .inl v => inferInstanceAs (Decidable ((cycleGraph (2 * n)).Adj u v))
  | .inl u, .inr p => inferInstanceAs (Decidable (u = p.1))
  | .inr p, .inl u => inferInstanceAs (Decidable (p.1 = u))
  | .inr p, .inr q => inferInstanceAs (Decidable (p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2 ≠ q.2.2))

/-- Definitional expansion of adjacency in `cycleDoubleCliqueGraph n k`. -/
lemma cycleDoubleCliqueGraph_def (n k : ℕ)
    (x y : Fin (2 * n) ⊕ (Fin (2 * n) × Bool × Fin (k - 1))) :
    (cycleDoubleCliqueGraph n k).Adj x y =
      match x, y with
      | .inl u, .inl v => (cycleGraph (2 * n)).Adj u v
      | .inl u, .inr p => u = p.1
      | .inr p, .inl u => p.1 = u
      | .inr p, .inr q => p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2 ≠ q.2.2 := by rfl

@[simp, grind =] theorem cycleDoubleCliqueGraph_adj_inl_inl {n k : ℕ} (u v : Fin (2 * n)) :
    (cycleDoubleCliqueGraph n k).Adj (.inl u) (.inl v) ↔ (cycleGraph (2 * n)).Adj u v := by rfl

@[simp, grind =] theorem cycleDoubleCliqueGraph_adj_inl_inr {n k : ℕ} (u : Fin (2 * n))
    (p : Fin (2 * n) × Bool × Fin (k - 1)) :
    (cycleDoubleCliqueGraph n k).Adj (.inl u) (.inr p) ↔ u = p.1 := by rfl

@[simp, grind =] theorem cycleDoubleCliqueGraph_adj_inr_inl {n k : ℕ}
    (p : Fin (2 * n) × Bool × Fin (k - 1)) (u : Fin (2 * n)) :
    (cycleDoubleCliqueGraph n k).Adj (.inr p) (.inl u) ↔ p.1 = u := by rfl

@[simp, grind =] theorem cycleDoubleCliqueGraph_adj_inr_inr {n k : ℕ}
    (p q : Fin (2 * n) × Bool × Fin (k - 1)) :
    (cycleDoubleCliqueGraph n k).Adj (.inr p) (.inr q) ↔
      p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2 ≠ q.2.2 := by rfl

/-- Canonical induced graph embedding of `cycleGraph (2 * n)` into `cycleDoubleCliqueGraph n k`. -/
def cycleDoubleCliqueGraphCycleEmbedding (n k : ℕ) :
    cycleGraph (2 * n) ↪g cycleDoubleCliqueGraph n k :=
  ⟨⟨Sum.inl, Sum.inl_injective⟩, Iff.rfl⟩

/-- Definitional expansion of `cycleDoubleCliqueGraphCycleEmbedding`. -/
lemma cycleDoubleCliqueGraphCycleEmbedding_def (n k : ℕ) (u : Fin (2 * n)) :
    cycleDoubleCliqueGraphCycleEmbedding n k u = .inl u := by rfl

@[simp, grind =]
theorem cycleDoubleCliqueGraphCycleEmbedding_apply (n k : ℕ) (u : Fin (2 * n)) :
    cycleDoubleCliqueGraphCycleEmbedding n k u = .inl u := by rfl

/-- Canonical induced graph embedding of the `(u, b)`-blade `completeGraph (Fin k)` into
`cycleDoubleCliqueGraph n k`, sending `0` to `Sum.inl u` and `j + 1` to `Sum.inr (u, b, j)`. -/
def cycleDoubleCliqueGraphBladeEmbedding {n k : ℕ} (u : Fin (2 * n)) (b : Bool) :
    completeGraph (Fin k) ↪g cycleDoubleCliqueGraph n k :=
  ⟨⟨fun i ↦ if hi : i.val = 0 then .inl u else .inr (u, b, ⟨i.val - 1, by omega⟩), by
      intro i₁ i₂ h; dsimp only at h
      by_cases h1 : i₁.val = 0 <;> by_cases h2 : i₂.val = 0 <;> simp [h1, h2, Fin.ext_iff] at h
      · exact Fin.ext (h1.trans h2.symm)
      · exact Fin.ext (by omega)⟩,
    fun {i₁ i₂} ↦ by
      change (cycleDoubleCliqueGraph n k).Adj (if _ : i₁.val = 0 then _ else _)
        (if _ : i₂.val = 0 then _ else _) ↔ i₁ ≠ i₂
      by_cases h1 : i₁.val = 0 <;> by_cases h2 : i₂.val = 0
      · simp [h1, h2, Fin.ext_iff]
      · simp [h1, h2, Ne.symm h2, Fin.ext_iff]
      · simp [h1, h2, Fin.ext_iff]
      · simp only [h1, h2, ↓reduceDIte, cycleDoubleCliqueGraph_adj_inr_inr, true_and, ne_eq,
          Fin.ext_iff]
        exact not_congr ⟨fun h ↦ by omega, fun h ↦ by omega⟩⟩

/-- Definitional expansion of `cycleDoubleCliqueGraphBladeEmbedding`. -/
lemma cycleDoubleCliqueGraphBladeEmbedding_def {n k : ℕ} (u : Fin (2 * n)) (b : Bool) (i : Fin k) :
    cycleDoubleCliqueGraphBladeEmbedding (k := k) u b i =
      if hi : i.val = 0 then .inl u else .inr (u, b, ⟨i.val - 1, by omega⟩) := by rfl

@[simp, grind =] theorem cycleDoubleCliqueGraphBladeEmbedding_apply_zero {n k : ℕ} (hk : 1 ≤ k)
    (u : Fin (2 * n)) (b : Bool) :
    cycleDoubleCliqueGraphBladeEmbedding (k := k) u b ⟨0, hk⟩ = .inl u := by
  simp [cycleDoubleCliqueGraphBladeEmbedding_def]

@[simp, grind =] theorem cycleDoubleCliqueGraphBladeEmbedding_apply_succ {n k : ℕ} (hk : 1 ≤ k)
    (u : Fin (2 * n)) (b : Bool) (j : Fin (k - 1)) :
    cycleDoubleCliqueGraphBladeEmbedding (k := k) u b ⟨j.val + 1, by omega⟩ = .inr (u, b, j) := by
  simp [cycleDoubleCliqueGraphBladeEmbedding_def]

/-- At each cycle vertex `u`, the two $K_k$ blades (`b₁ ≠ b₂`, `1 ≤ k`) intersect solely in
`Sum.inl u`. -/
theorem range_cycleDoubleCliqueGraphBladeEmbedding_inter_of_ne {n k : ℕ} (hk : 1 ≤ k)
    (u : Fin (2 * n)) {b₁ b₂ : Bool} (hb : b₁ ≠ b₂) :
    Set.range (cycleDoubleCliqueGraphBladeEmbedding (k := k) u b₁) ∩
        Set.range (cycleDoubleCliqueGraphBladeEmbedding (k := k) u b₂) = {.inl u} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ h ▸ ⟨⟨⟨0, hk⟩, by simp⟩, ⟨⟨0, hk⟩, by simp⟩⟩⟩
  rintro ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩⟩
  rw [cycleDoubleCliqueGraphBladeEmbedding_def] at hi₁ hi₂
  split_ifs at hi₁ with h1
  · exact hi₁.symm
  · split_ifs at hi₂ with h2
    · exact hi₂.symm
    · exact False.elim (hb (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj (hi₁.trans hi₂.symm))).2).1)

/-- Blades attached at distinct cycle vertices `u₁ ≠ u₂` are vertex-disjoint. -/
theorem disjoint_range_cycleDoubleCliqueGraphBladeEmbedding_of_ne {n k : ℕ}
    {u₁ u₂ : Fin (2 * n)} (hu : u₁ ≠ u₂) (b₁ b₂ : Bool) :
    Disjoint (Set.range (cycleDoubleCliqueGraphBladeEmbedding (k := k) u₁ b₁))
      (Set.range (cycleDoubleCliqueGraphBladeEmbedding (k := k) u₂ b₂)) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨i₁, rfl⟩ ⟨i₂, hEq⟩
  rw [cycleDoubleCliqueGraphBladeEmbedding_def, cycleDoubleCliqueGraphBladeEmbedding_def] at hEq
  split_ifs at hEq <;> simp_all

/-- Every cycle vertex `Sum.inl u` in `cycleDoubleCliqueGraph n k` (`2 ≤ n`, `1 ≤ k`) has degree
`2 * k`. -/
theorem degree_cycleDoubleCliqueGraph_inl {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (u : Fin (2 * n)) :
    (cycleDoubleCliqueGraph n k).degree (.inl u) = 2 * k := by
  let S₁ := ((cycleGraph (2 * n)).neighborFinset u).image
    (Sum.inl : Fin (2 * n) → Fin (2 * n) ⊕ (Fin (2 * n) × Bool × Fin (k - 1)))
  let S₂ := (Finset.univ : Finset (Bool × Fin (k - 1))).image fun p ↦
    (Sum.inr (u, p) : Fin (2 * n) ⊕ (Fin (2 * n) × Bool × Fin (k - 1)))
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun _ hx hy ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hy
    exact nomatch hEq
  have hnbr : (cycleDoubleCliqueGraph n k).neighborFinset (.inl u) = S₁ ∪ S₂ := by
    ext x; rcases x with v | ⟨u', b, j⟩
    · simp [S₁, S₂]
    · rw [mem_neighborFinset, cycleDoubleCliqueGraph_adj_inl_inr, Finset.mem_union,
        Finset.mem_image, Finset.mem_image]
      refine ⟨fun h ↦ Or.inr ⟨(b, j), Finset.mem_univ _, by simp [h]⟩, ?_⟩
      rintro (⟨_, _, hEq⟩ | ⟨_, -, hEq⟩)
      · exact nomatch hEq
      · exact (Prod.mk.inj (Sum.inr.inj hEq)).1
  rw [← card_neighborFinset_eq_degree, hnbr, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2),
    card_neighborFinset_eq_degree, degree_cycleGraph_of_three_le (by omega) u, Finset.card_univ,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  omega

/-- Every non-apex blade vertex `Sum.inr (u, b, j)` in `cycleDoubleCliqueGraph n k` (`2 ≤ k`) has
degree `k - 1`. -/
theorem degree_cycleDoubleCliqueGraph_inr {n k : ℕ} (hk : 2 ≤ k) (u : Fin (2 * n)) (b : Bool)
    (j : Fin (k - 1)) :
    (cycleDoubleCliqueGraph n k).degree (.inr (u, b, j)) = k - 1 := by
  let S₀ := ((Finset.univ : Finset (Fin (k - 1))).erase j).image fun j' ↦
    (Sum.inr (u, b, j') : Fin (2 * n) ⊕ (Fin (2 * n) × Bool × Fin (k - 1)))
  have hnbr : (cycleDoubleCliqueGraph n k).neighborFinset (.inr (u, b, j)) =
      insert (.inl u) S₀ := by
    ext x; rcases x with v | ⟨u', b', j'⟩
    · simp [S₀, eq_comm]
    · rw [mem_neighborFinset, cycleDoubleCliqueGraph_adj_inr_inr, Finset.mem_insert,
        Finset.mem_image]
      refine ⟨fun ⟨hu, hb, hj⟩ ↦ Or.inr ⟨j', Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ _⟩,
        congrArg Sum.inr (Prod.ext hu (Prod.ext hb rfl))⟩, ?_⟩
      rintro (hEq | ⟨a, ha, hEq⟩)
      · exact nomatch hEq
      · obtain ⟨rfl, rfl, rfl⟩ : u = u' ∧ b = b' ∧ a = j' := by simpa using Sum.inr.inj hEq
        exact ⟨rfl, rfl, (Finset.mem_erase.mp ha).1.symm⟩
  have hnotMem : (.inl u : Fin (2 * n) ⊕ (Fin (2 * n) × Bool × Fin (k - 1))) ∉ S₀ := by simp [S₀]
  rw [← card_neighborFinset_eq_degree, hnbr, Finset.card_insert_of_notMem hnotMem,
    Finset.card_image_of_injective _
      (fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h)).2).2),
    Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  omega

/-- For `2 ≤ n` and `3 ≤ k`, `cycleDoubleCliqueGraph n k` has at least one edge. -/
theorem cycleDoubleCliqueGraph_ne_bot {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    cycleDoubleCliqueGraph n k ≠ ⊥ := by
  intro hbot
  have hadj : (cycleDoubleCliqueGraph n k).Adj (.inl ⟨0, by omega⟩)
      (.inr (⟨0, by omega⟩, false, ⟨0, by omega⟩)) := by rfl
  rw [hbot] at hadj; exact hadj

/-- For `2 ≤ n` and `3 ≤ k`, `(cycleDoubleCliqueGraph n k).chromaticNumber = k`. -/
theorem chromaticNumber_cycleDoubleCliqueGraph {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    (cycleDoubleCliqueGraph n k).chromaticNumber = k := by
  refine chromaticNumber_eq_of_embedding_completeGraph_of_colorable
    (cycleDoubleCliqueGraphBladeEmbedding ⟨0, by omega⟩ false) ⟨Coloring.mk ?_ ?_⟩
  · intro x
    match x with
    | .inl u => exact if u.val % 2 = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
    | .inr (u, _, j) =>
      exact if u.val % 2 = 0 then ⟨j.val + 1, by omega⟩
        else if j.val = 0 then ⟨0, by omega⟩ else ⟨j.val + 1, by omega⟩
  · intro x y hadj
    rcases x with u | ⟨u', b, j⟩ <;> rcases y with v | ⟨u₂, b₂, j₂⟩
    · have hpar := cycleGraph_even_mod_two_ne hn hadj
      dsimp only; split_ifs with hu hv hv <;> simp [Fin.ext_iff] <;> omega
    · obtain rfl : u = u₂ := hadj; dsimp only; split_ifs <;> simp [Fin.ext_iff]; omega
    · obtain rfl : u' = v := hadj; dsimp only; split_ifs <;> simp [Fin.ext_iff]; omega
    · obtain ⟨rfl, rfl, hj⟩ := hadj
      have hjv : j.val ≠ j₂.val := Fin.val_ne_of_ne hj
      dsimp only; split_ifs <;> simp [Fin.ext_iff] <;> omega

/-- For `2 ≤ n` and `3 ≤ k`, `(cycleDoubleCliqueGraph n k).maxDegree = 2 * k`. -/
theorem maxDegree_cycleDoubleCliqueGraph {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    (cycleDoubleCliqueGraph n k).maxDegree = 2 * k := by
  refine le_antisymm ?_ ?_
  · refine (cycleDoubleCliqueGraph n k).maxDegree_le_of_forall_degree_le (2 * k) fun x ↦ ?_
    cases x with
    | inl u => exact (degree_cycleDoubleCliqueGraph_inl hn (by omega) u).le
    | inr p => rw [degree_cycleDoubleCliqueGraph_inr (by omega) p.1 p.2.1 p.2.2]; omega
  · exact (degree_cycleDoubleCliqueGraph_inl hn (by omega) ⟨0, by omega⟩).symm.trans_le
      ((cycleDoubleCliqueGraph n k).degree_le_maxDegree _)

private def cycleDoubleCliqueProj {n k : ℕ} :
    Fin (2 * n) ⊕ (Fin (2 * n) × Bool × Fin (k - 1)) → Fin (2 * n)
  | .inl u => u
  | .inr (u, _, _) => u

private lemma cycleDoubleCliqueProj_blade {n k : ℕ} (u : Fin (2 * n)) (b : Bool) (i : Fin k) :
    cycleDoubleCliqueProj (cycleDoubleCliqueGraphBladeEmbedding (k := k) u b i) = u := by
  rw [cycleDoubleCliqueGraphBladeEmbedding_def]; split_ifs <;> rfl

/-- For `2 ≤ n` and `3 ≤ k`, `chromaticVertexStability (cycleDoubleCliqueGraph n k) = 2 * n`. -/
theorem chromaticVertexStability_cycleDoubleCliqueGraph {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    chromaticVertexStability (cycleDoubleCliqueGraph n k) = 2 * n := by
  have hchi := chromaticNumber_cycleDoubleCliqueGraph hn hk
  have : Nonempty (Fin (2 * n) ⊕ (Fin (2 * n) × Bool × Fin (k - 1))) := ⟨.inl ⟨0, by omega⟩⟩
  refine le_antisymm ?_ ?_
  · let emb : Fin (2 * n) ↪ Fin (2 * n) ⊕ (Fin (2 * n) × Bool × Fin (k - 1)) :=
      ⟨Sum.inl, Sum.inl_injective⟩
    let S : Finset (Fin (2 * n) ⊕ (Fin (2 * n) × Bool × Fin (k - 1))) := Finset.univ.map emb
    have hScard : S.card = 2 * n := by simp [S]
    have hcol : ((cycleDoubleCliqueGraph n k).induce ((S : Set _)ᶜ)).Colorable (k - 1) := by
      refine ⟨Coloring.mk (fun x ↦ match x.1 with | .inl _ => ⟨0, by omega⟩ | .inr p => p.2.2) ?_⟩
      intro ⟨x1, hx⟩ ⟨y1, hy⟩ hadj
      have hadj' : (cycleDoubleCliqueGraph n k).Adj x1 y1 := hadj
      rcases x1 with u | p
      · exact False.elim (hx (Finset.mem_map_of_mem emb (Finset.mem_univ u)))
      · rcases y1 with v | q
        · exact False.elim (hy (Finset.mem_map_of_mem emb (Finset.mem_univ v)))
        · exact hadj'.2.2
    exact (chromaticVertexStability_le_card_of_colorable hchi (by omega) hcol).trans_eq hScard
  · rw [le_chromaticVertexStability_iff]
    intro S hS
    have hsub : (Finset.univ : Finset (Fin (2 * n))) ⊆ S.image cycleDoubleCliqueProj := by
      intro u _
      obtain ⟨i, hi⟩ := exists_mem_of_isChromaticVertexStabilizing_of_embedding_completeGraph
        hchi hS (cycleDoubleCliqueGraphBladeEmbedding u false)
      exact Finset.mem_image.mpr ⟨_, hi, cycleDoubleCliqueProj_blade u false i⟩
    calc 2 * n = (Finset.univ : Finset (Fin (2 * n))).card := by simp
      _ ≤ (S.image cycleDoubleCliqueProj).card := Finset.card_le_card hsub
      _ ≤ S.card := Finset.card_image_le

/-- For `2 ≤ n` and `3 ≤ k`,
`indepChromaticVertexStability (cycleDoubleCliqueGraph n k) = 3 * n`. -/
theorem indepChromaticVertexStability_cycleDoubleCliqueGraph {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    indepChromaticVertexStability (cycleDoubleCliqueGraph n k) = 3 * n := by
  have hchi := chromaticNumber_cycleDoubleCliqueGraph hn hk
  have : Nonempty (Fin (2 * n) ⊕ (Fin (2 * n) × Bool × Fin (k - 1))) := ⟨.inl ⟨0, by omega⟩⟩
  refine le_antisymm ?_ ?_
  · let witnessMap : Fin n × Fin 3 → Fin (2 * n) ⊕ (Fin (2 * n) × Bool × Fin (k - 1)) := fun p ↦
      match p.2 with
      | 0 => .inl ⟨2 * p.1.val, by omega⟩
      | 1 => .inr (⟨2 * p.1.val + 1, by omega⟩, false, ⟨0, by omega⟩)
      | 2 => .inr (⟨2 * p.1.val + 1, by omega⟩, true, ⟨0, by omega⟩)
    have hwinj : Function.Injective witnessMap := by
      rintro ⟨i₁, c₁⟩ ⟨i₂, c₂⟩ h
      fin_cases c₁ <;> fin_cases c₂ <;> simp [witnessMap, Fin.ext_iff] at h ⊢ <;> omega
    let S := (Finset.univ : Finset (Fin n × Fin 3)).map ⟨witnessMap, hwinj⟩
    have hScard : S.card = 3 * n := by simp [S, Nat.mul_comm]
    have hIndep : (cycleDoubleCliqueGraph n k).IsIndepSet (S : Set _) := by
      intro x hx y hy _ hadj
      obtain ⟨⟨i₁, c₁⟩, -, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨⟨i₂, c₂⟩, -, rfl⟩ := Finset.mem_map.mp hy
      fin_cases c₁ <;> fin_cases c₂
      · exact cycleGraph_even_mod_two_ne hn hadj (by dsimp only; omega)
      · have hv := congrArg Fin.val (hadj : _ = _); dsimp at hv; omega
      · have hv := congrArg Fin.val (hadj : _ = _); dsimp at hv; omega
      · have hv := congrArg Fin.val (hadj : _ = _); dsimp at hv; omega
      · exact hadj.2.2 rfl
      · exact hadj.2.2 rfl
      · have hv := congrArg Fin.val (hadj : _ = _); dsimp at hv; omega
      · exact hadj.2.2 rfl
      · exact hadj.2.2 rfl
    have hmem_even : ∀ u : Fin (2 * n), u.val % 2 = 0 → (.inl u : Fin (2 * n) ⊕ _) ∈ S :=
      fun u _ ↦ Finset.mem_map.mpr
        ⟨(⟨u.val / 2, by omega⟩, 0), Finset.mem_univ _, by simp [witnessMap, Fin.ext_iff]; omega⟩
    have hmem_odd : ∀ (u : Fin (2 * n)) (b : Bool), u.val % 2 = 1 →
        (.inr (u, b, ⟨0, by omega⟩) : Fin (2 * n) ⊕ _) ∈ S := fun u b _ ↦ by
      cases b <;> refine Finset.mem_map.mpr ⟨(⟨u.val / 2, by omega⟩, ?_), Finset.mem_univ _, ?_⟩
      · exact 1
      · simp [witnessMap, Fin.ext_iff]; omega
      · exact 2
      · simp [witnessMap, Fin.ext_iff]; omega
    have hcol : ((cycleDoubleCliqueGraph n k).induce ((S : Set _)ᶜ)).Colorable (k - 1) := by
      refine ⟨Coloring.mk (fun x ↦ match x.1 with
        | .inl _ => ⟨0, by omega⟩ | .inr (_, _, j) => j) ?_⟩
      intro ⟨x1, hx⟩ ⟨y1, hy⟩ hadj
      have hadj' : (cycleDoubleCliqueGraph n k).Adj x1 y1 := hadj
      have hx' : x1 ∉ S := hx; have hy' : y1 ∉ S := hy
      rcases x1 with u | ⟨u, b, j⟩
      · have hu : u.val % 2 = 1 := by have := mt (hmem_even u) hx'; omega
        rcases y1 with v | ⟨u', b, j⟩
        · have hv : v.val % 2 = 1 := by have := mt (hmem_even v) hy'; omega
          exact False.elim (cycleGraph_even_mod_two_ne hn hadj' (hu.trans hv.symm))
        · obtain rfl : u = u' := hadj'
          intro hEq; dsimp only at hEq; exact hy' (hEq ▸ hmem_odd u b hu)
      · rcases y1 with v | q
        · obtain rfl : u = v := hadj'
          have hu : u.val % 2 = 1 := by have := mt (hmem_even u) hy'; omega
          intro hEq; dsimp only at hEq; exact hx' (hEq ▸ hmem_odd u b hu)
        · exact hadj'.2.2
    exact (indepChromaticVertexStability_le_card_of_colorable hchi (by omega) hIndep hcol).trans_eq
      hScard
  · rw [le_indepChromaticVertexStability_iff]
    intro S hS
    let f : Fin (2 * n) → ℕ := fun u ↦ (S.filter fun x ↦ cycleDoubleCliqueProj x = u).card
    have hf_ge_one : ∀ u : Fin (2 * n), 1 ≤ f u := fun u ↦ by
      obtain ⟨i, hi⟩ := exists_mem_of_isChromaticVertexStabilizing_of_embedding_completeGraph
        hchi hS.isChromaticVertexStabilizing (cycleDoubleCliqueGraphBladeEmbedding u false)
      exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr
        ⟨hi, cycleDoubleCliqueProj_blade u false i⟩⟩
    have hf_ge_two : ∀ u : Fin (2 * n), (.inl u : Fin (2 * n) ⊕ _) ∉ S → 2 ≤ f u := fun u hu ↦ by
      obtain ⟨i₁, hi₁⟩ := exists_mem_of_isChromaticVertexStabilizing_of_embedding_completeGraph
        hchi hS.isChromaticVertexStabilizing (cycleDoubleCliqueGraphBladeEmbedding u false)
      obtain ⟨i₂, hi₂⟩ := exists_mem_of_isChromaticVertexStabilizing_of_embedding_completeGraph
        hchi hS.isChromaticVertexStabilizing (cycleDoubleCliqueGraphBladeEmbedding u true)
      let x₁ := cycleDoubleCliqueGraphBladeEmbedding (k := k) u false i₁
      let x₂ := cycleDoubleCliqueGraphBladeEmbedding (k := k) u true i₂
      have hx1_ne : x₁ ≠ .inl u := fun hEq ↦ hu (hEq ▸ hi₁)
      have hx12_ne : x₁ ≠ x₂ := fun hEq ↦ by
        have hmem : x₁ ∈ Set.range (cycleDoubleCliqueGraphBladeEmbedding (k := k) u false) ∩
            Set.range (cycleDoubleCliqueGraphBladeEmbedding (k := k) u true) :=
          ⟨⟨i₁, rfl⟩, ⟨i₂, hEq.symm⟩⟩
        rw [range_cycleDoubleCliqueGraphBladeEmbedding_inter_of_ne (by omega) u (by decide)] at hmem
        exact hx1_ne hmem
      exact Finset.one_lt_card.mpr ⟨x₁, Finset.mem_filter.mpr
        ⟨hi₁, cycleDoubleCliqueProj_blade u false i₁⟩, x₂, Finset.mem_filter.mpr
        ⟨hi₂, cycleDoubleCliqueProj_blade u true i₂⟩, hx12_ne⟩
    have hpair : ∀ i : Fin n, 3 ≤ f ⟨2 * i.val, by omega⟩ + f ⟨2 * i.val + 1, by omega⟩ :=
      fun i ↦ by
        have : NeZero (2 * n) := ⟨by omega⟩
        have hu1_eq : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) = ⟨2 * i.val, by omega⟩ + 1 := by
          ext; rw [Fin.val_add, Fin.val_one' (2 * n), Nat.mod_eq_of_lt (by omega : 1 < 2 * n),
            Nat.mod_eq_of_lt (by omega : 2 * i.val + 1 < 2 * n)]
        have hadj : (cycleDoubleCliqueGraph n k).Adj (.inl ⟨2 * i.val, by omega⟩)
            (.inl ⟨2 * i.val + 1, by omega⟩) :=
          hu1_eq ▸ TauCeti.cycleGraph_adj_add_one (by omega) ⟨2 * i.val, by omega⟩
        by_cases h0 : (.inl ⟨2 * i.val, by omega⟩ : Fin (2 * n) ⊕ _) ∈ S
        · have h1 : (.inl ⟨2 * i.val + 1, by omega⟩ : Fin (2 * n) ⊕ _) ∉ S := fun h1 ↦
            hS.isIndepSet h0 h1 (by simp [Fin.ext_iff]) hadj
          have := hf_ge_one ⟨2 * i.val, by omega⟩
          have := hf_ge_two ⟨2 * i.val + 1, by omega⟩ h1; omega
        · have := hf_ge_two ⟨2 * i.val, by omega⟩ h0
          have := hf_ge_one ⟨2 * i.val + 1, by omega⟩; omega
    let e : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
      { toFun := fun s ↦ match s with
          | .inl i => ⟨2 * i.val, by omega⟩
          | .inr i => ⟨2 * i.val + 1, by omega⟩
        invFun := fun u ↦ if u.val % 2 = 0 then .inl ⟨u.val / 2, by omega⟩
          else .inr ⟨u.val / 2, by omega⟩
        left_inv := fun s ↦ by
          cases s with
          | inl i =>
            have hpar : (2 * i.val) % 2 = 0 := by omega
            simp only [hpar, ↓reduceIte, Sum.inl.injEq, Fin.ext_iff]; omega
          | inr i =>
            have hpar : (2 * i.val + 1) % 2 ≠ 0 := by omega
            simp only [hpar, ↓reduceIte, Sum.inr.injEq, Fin.ext_iff]; omega
        right_inv := fun u ↦ by dsimp only; split_ifs with hpar <;> ext <;> dsimp only <;> omega }
    have hsum_pair : ∑ i : Fin n, (f ⟨2 * i.val, by omega⟩ + f ⟨2 * i.val + 1, by omega⟩) =
        ∑ u : Fin (2 * n), f u := by
      rw [Finset.sum_add_distrib]
      change ∑ i : Fin n, f (e (.inl i)) + ∑ i : Fin n, f (e (.inr i)) = ∑ u : Fin (2 * n), f u
      rw [← Fintype.sum_sum_type (fun s : Fin n ⊕ Fin n ↦ f (e s))]
      exact Fintype.sum_equiv e _ f fun _ ↦ rfl
    have hsum_S : ∑ u : Fin (2 * n), f u = S.card :=
      (Finset.card_eq_sum_card_fiberwise (f := cycleDoubleCliqueProj) (t := Finset.univ)
        fun _ _ ↦ Finset.mem_univ _).symm
    calc 3 * n = ∑ _i : Fin n, 3 := by simp [Nat.mul_comm]
      _ ≤ ∑ i : Fin n, (f ⟨2 * i.val, by omega⟩ + f ⟨2 * i.val + 1, by omega⟩) :=
          Finset.sum_le_sum fun i _ ↦ hpair i
      _ = S.card := hsum_pair.trans hsum_S

/-- Combined invariant evaluation for $G_{n, k}$ (`2 ≤ n`, `3 ≤ k`):
$\chi(G_{n, k}) = k$, $\Delta(G_{n, k}) = 2k$, $\mathrm{vs}_\chi(G_{n, k}) = 2n$, and
$\mathrm{ivs}_\chi(G_{n, k}) = 3n$. -/
theorem cycleDoubleCliqueGraph_invariants {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    cycleDoubleCliqueGraph n k ≠ ⊥ ∧
      (cycleDoubleCliqueGraph n k).chromaticNumber = k ∧
      (cycleDoubleCliqueGraph n k).maxDegree = 2 * k ∧
      chromaticVertexStability (cycleDoubleCliqueGraph n k) = 2 * n ∧
      indepChromaticVertexStability (cycleDoubleCliqueGraph n k) = 3 * n :=
  ⟨cycleDoubleCliqueGraph_ne_bot hn hk, chromaticNumber_cycleDoubleCliqueGraph hn hk,
    maxDegree_cycleDoubleCliqueGraph hn hk, chromaticVertexStability_cycleDoubleCliqueGraph hn hk,
    indepChromaticVertexStability_cycleDoubleCliqueGraph hn hk⟩

/-- For `2 ≤ n` and `3 ≤ k`, `cycleDoubleCliqueGraph n k` satisfies
`χ(G) ≤ Δ(G) / 2` while `vs_χ(G) < ivs_χ(G)`. -/
theorem chromaticNumber_le_half_maxDegree_and_lt_cycleDoubleCliqueGraph {n k : ℕ} (hn : 2 ≤ n)
    (hk : 3 ≤ k) :
    (cycleDoubleCliqueGraph n k).chromaticNumber.toNat ≤
        (cycleDoubleCliqueGraph n k).maxDegree / 2 ∧
      chromaticVertexStability (cycleDoubleCliqueGraph n k) <
        indepChromaticVertexStability (cycleDoubleCliqueGraph n k) := by
  rw [chromaticNumber_cycleDoubleCliqueGraph hn hk, maxDegree_cycleDoubleCliqueGraph hn hk,
    chromaticVertexStability_cycleDoubleCliqueGraph hn hk,
    indepChromaticVertexStability_cycleDoubleCliqueGraph hn hk, ENat.toNat_natCast]
  omega

end CycleDoubleClique

/-! ### 2. Open Threshold Problem at $\chi(G) \ge \frac{\Delta(G)}{2} + 1$ -/

section Problem1

universe u v

/-- Open threshold problem: does every finite simple graph $G$ with at least one edge and
$\chi(G) \ge \frac{\Delta(G)}{2} + 1$ satisfy $\mathrm{vs}_\chi(G) = \mathrm{ivs}_\chi(G)$? -/
def HalfDeltaIndepVertexStabilityProblem : Prop :=
  ∀ ⦃V : Type u⦄ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G ≠ ⊥ → (G.maxDegree : ℝ) / 2 + 1 ≤ (G.chromaticNumber.toNat : ℝ) →
      chromaticVertexStability G = indepChromaticVertexStability G

/-- Definitional expansion of `HalfDeltaIndepVertexStabilityProblem`. -/
lemma halfDeltaIndepVertexStabilityProblem_def :
    HalfDeltaIndepVertexStabilityProblem.{u} =
      ∀ ⦃V : Type u⦄ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G ≠ ⊥ → (G.maxDegree : ℝ) / 2 + 1 ≤ (G.chromaticNumber.toNat : ℝ) →
          chromaticVertexStability G = indepChromaticVertexStability G := by rfl

@[simp, grind =]
theorem halfDeltaIndepVertexStabilityProblem_iff :
    HalfDeltaIndepVertexStabilityProblem.{u} ↔
      ∀ ⦃V : Type u⦄ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G ≠ ⊥ → (G.maxDegree : ℝ) / 2 + 1 ≤ (G.chromaticNumber.toNat : ℝ) →
          chromaticVertexStability G = indepChromaticVertexStability G := by rfl

/-- Cleared-denominator natural-number characterization of
`HalfDeltaIndepVertexStabilityProblem` (`Δ(G) + 2 ≤ 2 * χ(G)`). -/
theorem halfDeltaIndepVertexStabilityProblem_iff_nat :
    HalfDeltaIndepVertexStabilityProblem.{u} ↔
      ∀ ⦃V : Type u⦄ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G ≠ ⊥ → G.maxDegree + 2 ≤ 2 * G.chromaticNumber.toNat →
          chromaticVertexStability G = indepChromaticVertexStability G := by
  have hreal_iff : ∀ a b : ℕ, (a : ℝ) / 2 + 1 ≤ (b : ℝ) ↔ a + 2 ≤ 2 * b := fun a b ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h2 : ((a + 2 : ℕ) : ℝ) ≤ ((2 * b : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast h2
    · have h2 : ((a + 2 : ℕ) : ℝ) ≤ ((2 * b : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at h2; linarith
  rw [halfDeltaIndepVertexStabilityProblem_iff]
  exact ⟨fun h V _ G _ hG hle ↦ h G hG ((hreal_iff _ _).mpr hle),
    fun h V _ G _ hG hle ↦ h G hG ((hreal_iff _ _).mp hle)⟩

private lemma transport_stability_eq {V : Type*} {W : Type*} [Fintype V] [Fintype W] (e : V ≃ W)
    (hW : ∀ (H : SimpleGraph W) [DecidableRel H.Adj],
      H ≠ ⊥ → (H.maxDegree : ℝ) / 2 + 1 ≤ (H.chromaticNumber.toNat : ℝ) →
        chromaticVertexStability H = indepChromaticVertexStability H)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G ≠ ⊥)
    (hle : (G.maxDegree : ℝ) / 2 + 1 ≤ (G.chromaticNumber.toNat : ℝ)) :
    chromaticVertexStability G = indepChromaticVertexStability G := by
  let H : SimpleGraph W :=
    { Adj := fun i j ↦ G.Adj (e.symm i) (e.symm j)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun i h ↦ G.loopless.irrefl _ h⟩ }
  let instDec : DecidableRel H.Adj := fun i j ↦
    inferInstanceAs (Decidable (G.Adj (e.symm i) (e.symm j)))
  let φ : G ≃g H :=
    { toEquiv := e
      map_rel_iff' := by intro a b; change G.Adj (e.symm (e a)) (e.symm (e b)) ↔ G.Adj a b; simp }
  have hH_ne : H ≠ ⊥ := fun hbot ↦ hG <| by
    ext a b; simp only [bot_adj, iff_false]; intro hab
    have hadjH : H.Adj (e a) (e b) := φ.map_rel_iff.mpr hab
    rw [hbot] at hadjH; exact hadjH
  have hmax : H.maxDegree = G.maxDegree := iso_maxDegree_eq φ.symm
  have hchi : H.chromaticNumber = G.chromaticNumber := chromaticNumber_congr φ.symm
  rw [chromaticVertexStability_congr φ, indepChromaticVertexStability_congr φ]
  exact @hW H instDec hH_ne (by rw [hmax, hchi]; exact hle)

/-- Equivalent formulation of `HalfDeltaIndepVertexStabilityProblem` restricted to canonical vertex
types `Fin n`. -/
theorem halfDeltaIndepVertexStabilityProblem_iff_fin :
    HalfDeltaIndepVertexStabilityProblem.{u} ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G ≠ ⊥ → (G.maxDegree : ℝ) / 2 + 1 ≤ (G.chromaticNumber.toNat : ℝ) →
          chromaticVertexStability G = indepChromaticVertexStability G :=
  ⟨fun h n G _ hG hle ↦
      transport_stability_eq (Equiv.ulift.{u, 0} (α := Fin n)).symm (fun H _ ↦ h H) G hG hle,
    fun h V _ G _ hG hle ↦
      transport_stability_eq (Fintype.equivFin V) (h (Fintype.card V)) G hG hle⟩

/-- Universe-polymorphic elimination of `HalfDeltaIndepVertexStabilityProblem` to any finite vertex
type `V : Type*`. -/
theorem HalfDeltaIndepVertexStabilityProblem.eq_of_le {V : Type v} [Fintype V]
    (hprob : HalfDeltaIndepVertexStabilityProblem.{u}) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G ≠ ⊥) (hle : (G.maxDegree : ℝ) / 2 + 1 ≤ (G.chromaticNumber.toNat : ℝ)) :
    chromaticVertexStability G = indepChromaticVertexStability G :=
  transport_stability_eq (Fintype.equivFin V)
    ((halfDeltaIndepVertexStabilityProblem_iff_fin.{u}.mp hprob) (Fintype.card V)) G hG hle

end Problem1

end Papers.arxiv_2108_12994
