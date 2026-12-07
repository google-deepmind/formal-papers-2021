module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luz Grisales, Antoine Labelle, Rodrigo
   Posada, Stoyan Dimitrov, "Digraphs with exactly one Eulerian tour", arXiv:2104.10734v3,
   https://arxiv.org/abs/2104.10734. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_10734.Section1
public import PaperLib.Combinatorics.Enumerative.LabeledDyckWord

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Data.List.OfFn

/-!
# Section 3: Bijection with Labeled Parentheses Arrangements and Second Proof of Theorem 1

This module formalizes Section 3 of Grisales, Labelle, Posada, and Dimitrov,
*Digraphs with exactly one Eulerian tour* (`arXiv:2104.10734v3`, `main.tex` lines 452–508),
constructing the second combinatorial proof of `th:main` via valid labeled parentheses
arrangements (`LabeledDyckWord (Fin n)`) under standard Lean axioms:

1. **The classes `B_n` and `B_n^*` and small-`n` disproof (`main.tex` lines 458–468)**:
   `B n` of Eulerian digraphs (allowing loops) on `Fin n` with every indegree and outdegree
   equal to `2`, `BStar n` of pairs `(D, e)` with a marked arc `e`,
   `card_BStar : |B_n^*| = 2 * n * |B_n|`, and the explicit `n = 1` disproof `card_BStar_one_ne`
   (`|B_1^*| = 0 ≠ 1 = |LabeledDyckWord (Fin 1)|`).
2. **Lemma `|B_n| = |A_n|` (`main.tex` lines 458–465)**:
   adding self-loops at vertices of outdegree `1` (`addLoopsToOneOut`) and deleting all loops
   (`Digraph.loopless`) form mutually inverse bijections `equivBToA : B n ≃ A n`, yielding
   `card_B_eq_card_A : |B_n| = |A_n|`.
3. **Theorem `B_n^* ≃ LabeledDyckWord (Fin n)` (`main.tex` lines 469–507, for `2 ≤ n`)**:
   the forward map `bStarToDyck`, inverse map `dyckToBStar` via `dyckDigraph`, tour-uniqueness
   proof by Type-A / Type-B separation, and equivalence `equivBStarLabeledDyckWord`.
4. **Example `fig:par_example` and Section 3 proof of `th:main` (`main.tex` lines 467, 494)**:
   `parExampleBStar : BStar 3` mapping to `(_1)_1(_2(_3)_3)_2`, and
   `two_mul_card_A_eq_of_parentheses : 2 * |A_n| = (n - 1)! * C_n` for `2 ≤ n`.
-/

public section

namespace Papers.arxiv_2104_10734

private lemma nonempty_of_hasUniqueEulerianTour {V : Type*} {D : Digraph V}
    (h : D.HasUniqueEulerianTour) : Nonempty V := by
  obtain ⟨a, ha, -⟩ := (Digraph.hasUniqueEulerianTour_iff_def.mp h).2
  exact ⟨a.head (Digraph.isEulerianTour_iff.mp ha).1⟩

/-! ### Section 3.1: The Classes `B_n` and `B_n^*` and the `n = 1` Boundary -/

section ClassBn

/-- The type `B_n` of unique-Eulerian-tour digraphs (possibly with loops) on `Fin n` in which
every vertex has indegree `2` and outdegree `2`. -/
@[expose] def B (n : ℕ) : Type :=
  { D : Digraph (Fin n) //
    D.HasUniqueEulerianTour ∧ ∀ v : Fin n, D.inDegree v = 2 ∧ D.outDegree v = 2 }

/-- Definitional unfolding of `B n`. -/
theorem B_def (n : ℕ) :
    B n = { D : Digraph (Fin n) //
      D.HasUniqueEulerianTour ∧ ∀ v : Fin n, D.inDegree v = 2 ∧ D.outDegree v = 2 } := rfl

/-- Extract the unique-Eulerian-tour property from an element of `B n`. -/
theorem B.hasUniqueEulerianTour {n : ℕ} (D : B n) : D.1.HasUniqueEulerianTour := D.2.1

/-- Every vertex in `D : B n` has indegree `2`. -/
theorem B.inDegree_eq_two {n : ℕ} (D : B n) (v : Fin n) : D.1.inDegree v = 2 := (D.2.2 v).1

/-- Every vertex in `D : B n` has outdegree `2`. -/
theorem B.outDegree_eq_two {n : ℕ} (D : B n) (v : Fin n) : D.1.outDegree v = 2 := (D.2.2 v).2

noncomputable instance instDecidableEqB (n : ℕ) : DecidableEq (B n) :=
  fun a b ↦ Classical.propDecidable (a = b)

noncomputable instance instFintypeB (n : ℕ) : Fintype (B n) := by
  classical
  have hfin : Finite (Digraph (Fin n)) :=
    Finite.of_injective Digraph.arcSet (Function.LeftInverse.injective Digraph.ofArcSet_arcSet)
  exact @Fintype.ofFinite _ (@Subtype.finite _ hfin _)

/-- `B 0` is empty because every Eulerian tour is nonempty. -/
instance instIsEmptyBZero : IsEmpty (B 0) :=
  ⟨fun ⟨_, hE, _⟩ ↦ Fin.elim0 (nonempty_of_hasUniqueEulerianTour hE).some⟩

/-- `B 1` is empty because no digraph on `Fin 1` can have a vertex of outdegree `2`. -/
instance instIsEmptyBOne : IsEmpty (B 1) :=
  ⟨fun D ↦ by
    classical
    have hout := D.outDegree_eq_two 0
    rw [D.1.outDegree_eq_card_filter] at hout
    have hle : (Finset.univ.filter fun w : Fin 1 ↦ D.1.Adj 0 w).card ≤ 1 :=
      (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin 1)
    omega⟩

/-- The type `B_n^*` of digraphs in `B_n` together with an identified directed arc. -/
@[expose] def BStar (n : ℕ) : Type :=
  Σ D : B n, { e : Fin n × Fin n // D.1.Adj e.1 e.2 }

/-- Definitional unfolding of `BStar n`. -/
theorem BStar_def (n : ℕ) :
    BStar n = Σ D : B n, { e : Fin n × Fin n // D.1.Adj e.1 e.2 } := rfl

noncomputable instance instDecidableEqBStar (n : ℕ) : DecidableEq (BStar n) :=
  fun a b ↦ Classical.propDecidable (a = b)

noncomputable instance instFintypeBStar (n : ℕ) : Fintype (BStar n) := by
  classical
  exact Sigma.instFintype

/-- `BStar 0` is empty since `B 0` is empty. -/
instance instIsEmptyBStarZero : IsEmpty (BStar 0) :=
  ⟨fun x ↦ IsEmpty.false x.1⟩

/-- `BStar 1` is empty since `B 1` is empty. -/
instance instIsEmptyBStarOne : IsEmpty (BStar 1) :=
  ⟨fun x ↦ IsEmpty.false x.1⟩

/-- `|B_n^*| = 2 * n * |B_n|` since every digraph in `B_n` has `2 * n` arcs (`main.tex` line
467). -/
theorem card_BStar (n : ℕ) : Fintype.card (BStar n) = 2 * n * Fintype.card (B n) := by
  classical
  have harc : ∀ D : B n, Fintype.card { e : Fin n × Fin n // D.1.Adj e.1 e.2 } = 2 * n := by
    intro D; rw [Fintype.card_subtype, ← D.1.arcCount_eq_card_filter,
      ← D.1.sum_outDegree_eq_arcCount, Finset.sum_congr rfl fun v _ ↦ D.outDegree_eq_two v,
      Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.mul_comm]
  change Fintype.card (Σ D : B n, { e : Fin n × Fin n // D.1.Adj e.1 e.2 }) = _
  rw [Fintype.card_sigma, Finset.sum_congr rfl fun D _ ↦ harc D,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm]

/-- `|B_1^*| = 0`. -/
theorem card_BStar_one : Fintype.card (BStar 1) = 0 := Fintype.card_eq_zero

/-- Explicit `n = 1` disproof showing `B_1^*` and `LabeledDyckWord (Fin 1)` do not have the same
cardinality (`0 ≠ 1`), so `2 ≤ n` is necessary in Section 3. -/
theorem card_BStar_one_ne :
    Fintype.card (BStar 1) ≠ Fintype.card (LabeledDyckWord (Fin 1)) := by
  rw [card_BStar_one, LabeledDyckWord.card_fin_one]; decide

end ClassBn

/-! ### Section 3.2: Bijection `B_n ≃ A_n` (`main.tex` lines 458–465) -/

section EquivBToA

/-- Add a self-loop `(u, u)` to every vertex `u` whose outdegree in `D` equals `1`. -/
def addLoopsToOneOut {n : ℕ} (D : Digraph (Fin n)) : Digraph (Fin n) where
  Adj u w := D.Adj u w ∨ (u = w ∧ D.outDegree u = 1)

/-- Definitional unfolding of `addLoopsToOneOut`. -/
theorem addLoopsToOneOut_def {n : ℕ} (D : Digraph (Fin n)) :
    addLoopsToOneOut D = ⟨fun u w ↦ D.Adj u w ∨ (u = w ∧ D.outDegree u = 1)⟩ := by rfl

/-- Adjacency characterization in `addLoopsToOneOut D`. -/
@[simp, grind =]
theorem addLoopsToOneOut_adj {n : ℕ} (D : Digraph (Fin n)) (u w : Fin n) :
    (addLoopsToOneOut D).Adj u w ↔ D.Adj u w ∨ (u = w ∧ D.outDegree u = 1) := by rfl

private lemma loopless_addLoopsToOneOut_of_isLoopless {n : ℕ} {D : Digraph (Fin n)}
    (hloop : D.IsLoopless) : (addLoopsToOneOut D).loopless = D := by
  ext u w
  rw [Digraph.loopless_adj, addLoopsToOneOut_adj]
  refine ⟨?_, fun h ↦ ⟨.inl h, hloop.ne_of_adj h⟩⟩
  rintro ⟨h | ⟨rfl, _⟩, hne⟩
  · exact h
  · exact absurd rfl hne

private lemma card_filter_insert_of_notMem {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] {v : α} (hv : ¬ P v) :
    (Finset.univ.filter fun x ↦ P x ∨ x = v).card = (Finset.univ.filter P).card + 1 := by
  have hfilt : (Finset.univ.filter fun x ↦ P x ∨ x = v) = insert v (Finset.univ.filter P) := by
    ext x; simp [Finset.mem_insert, or_comm]
  rw [hfilt, Finset.card_insert_of_notMem (by simp [hv])]

/-- Adding self-loops at vertices of outdegree `1` maps every `D ∈ A_n` into `B_n`. -/
theorem addLoopsToOneOut_mem_B {n : ℕ} (D : A n) :
    (addLoopsToOneOut D.1).HasUniqueEulerianTour ∧
      ∀ v : Fin n, (addLoopsToOneOut D.1).inDegree v = 2 ∧
        (addLoopsToOneOut D.1).outDegree v = 2 := by
  classical
  let _ : Nonempty (Fin n) := nonempty_of_hasUniqueEulerianTour D.hasUniqueEulerianTour
  have hloop := D.isLoopless; have hE := D.hasUniqueEulerianTour
  have hdeg' : ∀ v : Fin n,
      (addLoopsToOneOut D.1).inDegree v = 2 ∧ (addLoopsToOneOut D.1).outDegree v = 2 := by
    intro v; have hvin := hE.isBalanced.inDegree_eq_outDegree v
    rcases hE.outDegree_eq_one_or_two v with hv1 | hv2
    · rw [Digraph.inDegree_eq_card_filter, Digraph.outDegree_eq_card_filter,
        show (Finset.univ.filter fun u : Fin n ↦ (addLoopsToOneOut D.1).Adj u v) =
          Finset.univ.filter fun u : Fin n ↦ D.1.Adj u v ∨ u = v from by
            ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, addLoopsToOneOut_adj]
            exact ⟨fun h ↦ h.elim .inl fun ⟨rfl, _⟩ ↦ .inr rfl,
              fun h ↦ h.elim .inl fun h' ↦ .inr ⟨h', h' ▸ hv1⟩⟩,
        show (Finset.univ.filter fun w : Fin n ↦ (addLoopsToOneOut D.1).Adj v w) =
          Finset.univ.filter fun w : Fin n ↦ D.1.Adj v w ∨ w = v from by
            ext w; simp [addLoopsToOneOut_adj, hv1, eq_comm],
        card_filter_insert_of_notMem (fun u ↦ D.1.Adj u v) (hloop.not_adj_self v),
        card_filter_insert_of_notMem (fun w ↦ D.1.Adj v w) (hloop.not_adj_self v),
        ← D.1.inDegree_eq_card_filter, ← D.1.outDegree_eq_card_filter, hvin, hv1]
      exact ⟨rfl, rfl⟩
    · rw [Digraph.inDegree_eq_card_filter, Digraph.outDegree_eq_card_filter,
        show (Finset.univ.filter fun u : Fin n ↦ (addLoopsToOneOut D.1).Adj u v) =
          Finset.univ.filter fun u : Fin n ↦ D.1.Adj u v from by
            ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, addLoopsToOneOut_adj]
            exact ⟨fun h ↦ h.elim id fun ⟨rfl, h1⟩ ↦ by omega, .inl⟩,
        show (Finset.univ.filter fun w : Fin n ↦ (addLoopsToOneOut D.1).Adj v w) =
          Finset.univ.filter fun w : Fin n ↦ D.1.Adj v w from by
            ext w; simp [addLoopsToOneOut_adj, hv2],
        ← D.1.inDegree_eq_card_filter, ← D.1.outDegree_eq_card_filter, hvin, hv2]
      exact ⟨rfl, rfl⟩
  refine ⟨Digraph.hasUniqueEulerianTour_iff.mpr ⟨fun v ↦ ?_, fun v ↦ .inr (hdeg' v).2⟩, hdeg'⟩
  rw [← Digraph.spanningInArborescenceCount_loopless,
    loopless_addLoopsToOneOut_of_isLoopless hloop]
  exact (Digraph.hasUniqueEulerianTour_iff.mp hE).1 v

private lemma loopless_outDegree_eq_one_iff_adj_self {n : ℕ} {D' : B n} (v : Fin n) :
    (D'.1.loopless.outDegree v = 1 ∨ D'.1.loopless.outDegree v = 2) ∧
      (D'.1.loopless.outDegree v = 1 ↔ D'.1.Adj v v) := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun w : Fin n ↦ D'.1.Adj v w
  have h2 : S.card = 2 := by
    change (Finset.univ.filter fun w : Fin n ↦ D'.1.Adj v w).card = 2
    rw [← D'.1.outDegree_eq_card_filter]; exact D'.outDegree_eq_two v
  have hcard : D'.1.loopless.outDegree v + (if D'.1.Adj v v then 1 else 0) = 2 := by
    rw [D'.1.loopless.outDegree_eq_card_filter,
      show (Finset.univ.filter fun w : Fin n ↦ D'.1.loopless.Adj v w) = S.erase v from by
        ext w; simp [S, Digraph.loopless_adj, eq_comm, and_comm]]
    split_ifs with hvv
    · rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvv⟩), h2]
    · rw [Finset.erase_eq_of_notMem (by simp [S, hvv]), h2]
  split_ifs at hcard with hvv
  · exact ⟨.inl (by omega), ⟨fun _ ↦ hvv, fun _ ↦ by omega⟩⟩
  · exact ⟨.inr (by omega), ⟨fun h ↦ by omega, fun h ↦ absurd h hvv⟩⟩

/-- Deleting all self-loops maps every `D' ∈ B_n` into `A_n`. -/
theorem loopless_mem_A {n : ℕ} (D' : B n) :
    D'.1.loopless.IsLoopless ∧ D'.1.loopless.HasUniqueEulerianTour := by
  let _ : Nonempty (Fin n) := nonempty_of_hasUniqueEulerianTour D'.hasUniqueEulerianTour
  refine ⟨Digraph.isLoopless_loopless D'.1,
    Digraph.hasUniqueEulerianTour_iff.mpr ⟨fun v ↦ ?_, fun v ↦ ?_⟩⟩
  · rw [Digraph.spanningInArborescenceCount_loopless]
    exact (Digraph.hasUniqueEulerianTour_iff.mp D'.hasUniqueEulerianTour).1 v
  · exact (loopless_outDegree_eq_one_iff_adj_self v).1

private lemma addLoopsToOneOut_loopless {n : ℕ} (D' : B n) :
    addLoopsToOneOut D'.1.loopless = D'.1 := by
  ext u w
  rw [addLoopsToOneOut_adj, Digraph.loopless_adj,
    (loopless_outDegree_eq_one_iff_adj_self (D' := D') u).2]
  refine ⟨fun h ↦ h.elim And.left fun ⟨rfl, h⟩ ↦ h, fun h ↦ ?_⟩
  by_cases huw : u = w
  · subst huw; exact .inr ⟨rfl, h⟩
  · exact .inl ⟨h, huw⟩

/-- Explicit bijection `B n ≃ A n` (`main.tex` lines 458–465). -/
def equivBToA (n : ℕ) : B n ≃ A n where
  toFun D' := ⟨D'.1.loopless, loopless_mem_A D'⟩
  invFun D := ⟨addLoopsToOneOut D.1, addLoopsToOneOut_mem_B D⟩
  left_inv D' := Subtype.ext (addLoopsToOneOut_loopless D')
  right_inv D := Subtype.ext (loopless_addLoopsToOneOut_of_isLoopless D.isLoopless)

@[simp]
theorem equivBToA_apply_coe {n : ℕ} (D' : B n) : (equivBToA n D').1 = D'.1.loopless := by rfl

@[simp]
theorem equivBToA_symm_apply_coe {n : ℕ} (D : A n) :
    ((equivBToA n).symm D).1 = addLoopsToOneOut D.1 := by rfl

/-- **Lemma (`main.tex` line 459)**: `|B_n| = |A_n|`. -/
theorem card_B_eq_card_A (n : ℕ) : Fintype.card (B n) = Fintype.card (A n) :=
  Fintype.card_congr (equivBToA n)

end EquivBToA

/-! ### Section 3.3: Forward Map `B_n^* → LabeledDyckWord (Fin n)` (`main.tex` lines 475–499) -/

section ForwardMap

private lemma existsUnique_isEulerianTour_startsWithArc {V : Type*} {D : Digraph V}
    (hE : D.HasUniqueEulerianTour) {v w : V} (he : D.Adj v w) :
    ∃! a : List V, D.IsEulerianTour a ∧ Digraph.StartsWithArc a v w := by
  obtain ⟨a₀, ha₀, huniq⟩ := (Digraph.hasUniqueEulerianTour_iff_def.mp hE).2
  obtain ⟨a, ⟨harot, hastart⟩, hauniq⟩ := ha₀.existsUnique_isRotated_startsWithArc he
  exact ⟨a, ⟨ha₀.of_isRotated harot, hastart⟩, fun b ⟨hb, hbstart⟩ ↦
    hauniq b ⟨huniq b hb, hbstart⟩⟩

/-- The unique Eulerian tour of `x.1.1` starting with the identified arc `x.2.1`. -/
noncomputable def canonicalTour {n : ℕ} (x : BStar n) : List (Fin n) :=
  (existsUnique_isEulerianTour_startsWithArc x.1.hasUniqueEulerianTour x.2.2).choose

/-- `canonicalTour x` is an Eulerian tour of `x.1.1`. -/
theorem canonicalTour_isEulerianTour {n : ℕ} (x : BStar n) :
    x.1.1.IsEulerianTour (canonicalTour x) :=
  (existsUnique_isEulerianTour_startsWithArc x.1.hasUniqueEulerianTour x.2.2).choose_spec.1.1

/-- `canonicalTour x` starts with the identified arc `x.2.1`. -/
theorem canonicalTour_startsWithArc {n : ℕ} (x : BStar n) :
    Digraph.StartsWithArc (canonicalTour x) x.2.1.1 x.2.1.2 :=
  (existsUnique_isEulerianTour_startsWithArc x.1.hasUniqueEulerianTour x.2.2).choose_spec.1.2

/-- Uniqueness of `canonicalTour x` among Eulerian tours starting with `x.2.1`. -/
theorem canonicalTour_eq_of_isEulerianTour_startsWithArc {n : ℕ} {x : BStar n}
    {b : List (Fin n)} (hb : x.1.1.IsEulerianTour b)
    (hbstart : Digraph.StartsWithArc b x.2.1.1 x.2.1.2) :
    b = canonicalTour x :=
  (existsUnique_isEulerianTour_startsWithArc x.1.hasUniqueEulerianTour x.2.2).choose_spec.2
    b ⟨hb, hbstart⟩

/-- Every canonical tour of `x : BStar n` has length `2 * n`. -/
theorem length_canonicalTour {n : ℕ} (x : BStar n) : (canonicalTour x).length = 2 * n := by
  rw [(canonicalTour_isEulerianTour x).length_eq_arcCount, ← x.1.1.sum_outDegree_eq_arcCount]
  have hsum : (∑ v : Fin n, x.1.1.outDegree v) = ∑ _ : Fin n, 2 :=
    Finset.sum_congr rfl fun v _ ↦ x.1.outDegree_eq_two v
  rw [hsum, Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.mul_comm]

private lemma count_eq_outDegree_of_isEulerianTour {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {a : List V} (ha : D.IsEulerianTour a) (u : V) :
    a.count u = D.outDegree u := by
  classical
  obtain ⟨_, hnd, hmem⟩ := Digraph.isEulerianTour_iff.mp ha
  rw [← Digraph.map_fst_tourArcs a, D.outDegree_eq_card_filter]
  have hlen : ∀ l : List (V × V),
      (l.map Prod.fst).count u = (l.filter fun p ↦ p.1 == u).length := by
    intro l; induction l with
    | nil => rfl
    | cons p l ih =>
      simp only [List.map_cons, List.count_cons, List.filter_cons]
      split_ifs <;> simp [List.length_cons, ih]
  rw [hlen, ← List.toFinset_card_of_nodup (hnd.filter _)]
  refine Finset.card_bij (fun p _ ↦ p.2)
    (fun ⟨x, y⟩ hp ↦ by
      simp only [List.mem_toFinset, List.mem_filter, beq_iff_eq] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hp.2 ▸ (hmem x y).mp hp.1⟩)
    (fun ⟨_, _⟩ hp₁ ⟨_, _⟩ hp₂ hEq ↦ by
      simp only [List.mem_toFinset, List.mem_filter, beq_iff_eq] at hp₁ hp₂
      exact Prod.ext (hp₁.2.trans hp₂.2.symm) hEq)
    (fun y hy ↦ ⟨(u, y), by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      simp [(hmem u y).mpr hy], rfl⟩)

private lemma count_rotate_one_canonicalTour {n : ℕ} (x : BStar n) (i : Fin n) :
    ((canonicalTour x).rotate 1).count i = 2 := by
  rw [(List.rotate_perm (canonicalTour x) 1).count_eq,
    count_eq_outDegree_of_isEulerianTour (canonicalTour_isEulerianTour x) i,
    x.1.outDegree_eq_two i]

private def tagFirstSecond {α : Type*} [DecidableEq α] (s : List α) : List (DyckStep × α) :=
  List.ofFn fun k : Fin s.length ↦ (if s[k] ∈ s.take k then DyckStep.D else DyckStep.U, s[k])

private lemma length_tagFirstSecond {α : Type*} [DecidableEq α] (s : List α) :
    (tagFirstSecond s).length = s.length := by simp [tagFirstSecond]

private lemma getElem_tagFirstSecond {α : Type*} [DecidableEq α] (s : List α)
    {k : ℕ} (hk : k < (tagFirstSecond s).length) :
    (tagFirstSecond s)[k] =
      let hk' : k < s.length := by simpa [tagFirstSecond] using hk
      (if s[k]'hk' ∈ s.take k then DyckStep.D else DyckStep.U, s[k]'hk') := by
  simp [tagFirstSecond]

private lemma map_snd_tagFirstSecond {α : Type*} [DecidableEq α] (s : List α) :
    (tagFirstSecond s).map Prod.snd = s := by
  rw [tagFirstSecond, List.map_ofFn]; exact List.ofFn_getElem

private lemma count_eq_card_filter_fin {α : Type*} [DecidableEq α] (s : List α) (a : α) :
    (Finset.univ.filter fun j : Fin s.length ↦ s[j] = a).card = s.count a := by
  have hfn : s = List.ofFn fun j : Fin s.length ↦ s[j] := (List.ofFn_getElem).symm
  conv_rhs => rw [hfn, ← List.take_length (l := List.ofFn _), List.length_ofFn,
    List.count_take_ofFn]
  congr 1; ext j; simp

private lemma not_three_idx_of_count_eq_two {α : Type*} [DecidableEq α] {s : List α}
    {a : α} (hcnt : s.count a = 2) {i₁ i₂ i₃ : ℕ} (hi₁ : i₁ < s.length)
    (hi₂ : i₂ < s.length) (hi₃ : i₃ < s.length) (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃)
    (h₂₃ : i₂ ≠ i₃) (h₁ : s[i₁]'hi₁ = a) (h₂ : s[i₂]'hi₂ = a) (h₃ : s[i₃]'hi₃ = a) :
    False := by
  have hsub : ({⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩, ⟨i₃, hi₃⟩} : Finset (Fin s.length)) ⊆
      Finset.univ.filter fun j : Fin s.length ↦ s[j] = a := by
    intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
  have hcard : ({⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩, ⟨i₃, hi₃⟩} : Finset (Fin s.length)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair (Fin.ne_of_val_ne h₂₃)]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      h₁₂, h₁₃, or_self, not_false_eq_true]
  have hle := Finset.card_le_card hsub; rw [hcard, count_eq_card_filter_fin, hcnt] at hle; omega

private lemma not_mem_take_of_count_eq_two {α : Type*} [DecidableEq α] {s : List α}
    (hcnt : ∀ a : α, s.count a = 2) {k₁ k₂ : ℕ} (hlt : k₁ < k₂) (hk₂ : k₂ < s.length)
    (heq : s[k₁] = s[k₂]) : s[k₁] ∉ s.take k₁ := by
  intro hmem; obtain ⟨k₀, hk₀, hk₀_eq⟩ := List.mem_iff_getElem.mp hmem
  have hk₀_lt : k₀ < k₁ := by rw [List.length_take] at hk₀; omega
  have hk₀_val : s[k₀]'(by omega) = s[k₁] := by simpa [List.getElem_take] using hk₀_eq
  exact not_three_idx_of_count_eq_two (hcnt (s[k₁])) (i₁ := k₀) (i₂ := k₁) (i₃ := k₂)
    (by omega) (by omega) hk₂ (by omega) (by omega) (by omega) hk₀_val rfl heq.symm

private lemma mem_take_of_lt {α : Type*} {s : List α} {k₁ k₂ : ℕ}
    (hlt : k₁ < k₂) (hk₂ : k₂ < s.length) (heq : s[k₁] = s[k₂]) : s[k₂] ∈ s.take k₂ :=
  List.mem_iff_getElem.mpr
    ⟨k₁, by rw [List.length_take]; omega, by rw [List.getElem_take]; exact heq⟩

private lemma exists_two_idx_of_count_eq_two {α : Type*} [DecidableEq α] {s : List α}
    (hcnt : ∀ a : α, s.count a = 2) (a : α) :
    ∃ k₁ k₂ : Fin s.length, k₁ < k₂ ∧ s[k₁] = a ∧ s[k₂] = a := by
  have hcard : (Finset.univ.filter fun j : Fin s.length ↦ s[j] = a).card = 2 := by
    rw [count_eq_card_filter_fin, hcnt a]
  obtain ⟨j₁, j₂, hne, hset⟩ := Finset.card_eq_two.mp hcard
  have hf₁ : j₁ ∈ Finset.univ.filter fun j : Fin s.length ↦ s[j] = a := by
    rw [hset]; exact Finset.mem_insert_self j₁ _
  have hf₂ : j₂ ∈ Finset.univ.filter fun j : Fin s.length ↦ s[j] = a := by
    rw [hset]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j₂)
  have hm₁ : s[j₁] = a := (Finset.mem_filter.mp hf₁).2
  have hm₂ : s[j₂] = a := (Finset.mem_filter.mp hf₂).2
  rcases lt_trichotomy j₁.1 j₂.1 with hlt | heq | hgt
  · exact ⟨j₁, j₂, hlt, hm₁, hm₂⟩
  · exact absurd (Fin.ext heq) hne
  · exact ⟨j₂, j₁, hgt, hm₂, hm₁⟩

private lemma tagFirstSecond_nodup {α : Type*} [DecidableEq α] {s : List α}
    (hcnt : ∀ a : α, s.count a = 2) : (tagFirstSecond s).Nodup := by
  rw [tagFirstSecond, List.nodup_ofFn]
  intro i j hij
  have hs : s[i.1] = s[j.1] := congrArg Prod.snd hij
  have hstep : (if s[i.1] ∈ s.take i.1 then DyckStep.D else DyckStep.U) =
      if s[j.1] ∈ s.take j.1 then DyckStep.D else DyckStep.U := congrArg Prod.fst hij
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · simp [not_mem_take_of_count_eq_two hcnt hlt j.2 hs, mem_take_of_lt hlt j.2 hs] at hstep
  · exact Fin.ext heq
  · simp [not_mem_take_of_count_eq_two hcnt hgt i.2 hs.symm,
      mem_take_of_lt hgt i.2 hs.symm] at hstep

private lemma tagFirstSecond_mem {α : Type*} [DecidableEq α] {s : List α}
    (hcnt : ∀ a : α, s.count a = 2) (st : DyckStep) (a : α) :
    (st, a) ∈ tagFirstSecond s := by
  obtain ⟨k₁, k₂, hlt, h₁, h₂⟩ := exists_two_idx_of_count_eq_two hcnt a
  cases st with
  | U =>
    refine List.mem_iff_getElem.mpr ⟨k₁.1, by rw [length_tagFirstSecond]; exact k₁.2, ?_⟩
    have hnot := not_mem_take_of_count_eq_two hcnt hlt k₂.2 (h₁.trans h₂.symm)
    simp only [Fin.getElem_fin] at h₁ hnot; rw [h₁] at hnot
    simp [getElem_tagFirstSecond, h₁, hnot]
  | D =>
    refine List.mem_iff_getElem.mpr ⟨k₂.1, by rw [length_tagFirstSecond]; exact k₂.2, ?_⟩
    have hmem := mem_take_of_lt hlt k₂.2 (h₁.trans h₂.symm)
    simp only [Fin.getElem_fin] at h₂ hmem; rw [h₂] at hmem
    simp [getElem_tagFirstSecond, h₂, hmem]

private lemma tagFirstSecond_open_before_close {α : Type*} [DecidableEq α] {s : List α}
    (i j : Fin (tagFirstSecond s).length) (a : α)
    (hi : (tagFirstSecond s)[i] = (DyckStep.U, a))
    (hj : (tagFirstSecond s)[j] = (DyckStep.D, a)) : i < j := by
  have hi' : i.1 < s.length := by simpa [tagFirstSecond] using i.2
  have hj' : j.1 < s.length := by simpa [tagFirstSecond] using j.2
  rw [Fin.getElem_fin, getElem_tagFirstSecond] at hi hj
  have hsi : s[i.1]'hi' = a := congrArg Prod.snd hi
  have hsj : s[j.1]'hj' = a := congrArg Prod.snd hj
  have hstep_i : (if s[i.1]'hi' ∈ s.take i.1 then DyckStep.D else DyckStep.U) = DyckStep.U :=
    congrArg Prod.fst hi
  have hstep_j : (if s[j.1]'hj' ∈ s.take j.1 then DyckStep.D else DyckStep.U) = DyckStep.D :=
    congrArg Prod.fst hj
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · exact hlt
  · exfalso
    have hcongr : (if s[i.1]'hi' ∈ s.take i.1 then DyckStep.D else DyckStep.U) =
        if s[j.1]'hj' ∈ s.take j.1 then DyckStep.D else DyckStep.U := by simp only [heq]
    rw [hstep_i, hstep_j] at hcongr; exact absurd hcongr (by decide)
  · exfalso; simp [mem_take_of_lt hgt hi' (hsj.trans hsi.symm)] at hstep_i

private lemma tourArcs_four_blocks {V : Type*} (a b : V) (A₀ B₀ C₀ D₀ : List V) :
    let X₁ := a :: A₀; let X₂ := b :: B₀; let X₃ := a :: C₀; let X₄ := b :: D₀
    Digraph.tourArcs (X₁ ++ X₂ ++ X₃ ++ X₄) =
      X₁.zip (A₀ ++ [b]) ++ X₂.zip (B₀ ++ [a]) ++ X₃.zip (C₀ ++ [b]) ++ X₄.zip (D₀ ++ [a]) := by
  intro X₁ X₂ X₃ X₄
  rw [Digraph.tourArcs_def]
  have hrot : (X₁ ++ X₂ ++ X₃ ++ X₄).rotate 1 =
      (A₀ ++ [b]) ++ (B₀ ++ [a]) ++ (C₀ ++ [b]) ++ (D₀ ++ [a]) := by
    have hhead : X₁ ++ X₂ ++ X₃ ++ X₄ = a :: (A₀ ++ X₂ ++ X₃ ++ X₄) := by
      simp [X₁, List.append_assoc]
    rw [hhead, List.rotate_cons_succ, List.rotate_zero]; simp [X₂, X₃, X₄, List.append_assoc]
  rw [hrot, List.zip_append (by simp [X₁, X₂, X₃]; omega),
    List.zip_append (by simp [X₁, X₂]; omega), List.zip_append (by simp [X₁])]

private lemma perm_four_blocks {α : Type*} (E₁ E₂ E₃ E₄ : List α) :
    (E₁ ++ E₄ ++ E₃ ++ E₂).Perm (E₁ ++ E₂ ++ E₃ ++ E₄) := by
  simp only [List.append_assoc]
  exact List.Perm.append_left E₁ (by simpa [List.append_assoc] using
    (List.perm_append_comm.trans (List.Perm.append_right E₄ List.perm_append_comm)))

private lemma nodup_four_blocks_ne_head {α : Type*} {E₁ E₂ E₃ E₄ : List α}
    (hnd : (E₁ ++ E₂ ++ E₃ ++ E₄).Nodup) (h₂ : E₂ ≠ []) (h₄ : E₄ ≠ []) :
    E₁ ++ E₄ ++ E₃ ++ E₂ ≠ E₁ ++ E₂ ++ E₃ ++ E₄ := by
  intro hEq; simp only [List.append_assoc] at hEq hnd
  have hhead : (E₄ ++ (E₃ ++ E₂)).head? = (E₂ ++ (E₃ ++ E₄)).head? :=
    congrArg List.head? (List.append_cancel_left hEq)
  rw [List.head?_append_of_ne_nil E₄ h₄, List.head?_append_of_ne_nil E₂ h₂,
    List.head?_eq_some_head h₄, List.head?_eq_some_head h₂] at hhead
  have hnd' := (List.nodup_append).mp hnd.of_append_right
  have hm : E₂.head h₂ ∈ E₃ ++ E₄ :=
    (Option.some.inj hhead) ▸ List.mem_append_right E₃ (List.head_mem h₄)
  exact hnd'.2.2 (E₂.head h₂) (List.head_mem h₂) (E₂.head h₂) hm rfl

private lemma list_split_four {V : Type*} {L : List V} {p₂ p₃ p₄ : ℕ}
    (hp₂ : 0 < p₂) (hp₂₃ : p₂ < p₃) (hp₃₄ : p₃ < p₄) (hp₄ : p₄ < L.length)
    {a b : V} (ha₀ : L[0] = a) (hb₂ : L[p₂] = b) (ha₃ : L[p₃] = a) (hb₄ : L[p₄] = b) :
    ∃ A₀ B₀ C₀ D₀ : List V, L = (a :: A₀) ++ (b :: B₀) ++ (a :: C₀) ++ (b :: D₀) := by
  let X₁ := L.take p₂; let X₂ := (L.drop p₂).take (p₃ - p₂)
  let X₃ := (L.drop p₃).take (p₄ - p₃); let X₄ := L.drop p₄
  have hL : X₁ ++ X₂ ++ X₃ ++ X₄ = L := by
    have h34 : X₃ ++ X₄ = L.drop p₃ := by
      have hdrop : L.drop p₄ = (L.drop p₃).drop (p₄ - p₃) := by
        rw [List.drop_drop, show p₃ + (p₄ - p₃) = p₄ by omega]
      change X₃ ++ L.drop p₄ = L.drop p₃; rw [hdrop, List.take_append_drop]
    have h234 : X₂ ++ (X₃ ++ X₄) = L.drop p₂ := by
      have hdrop : L.drop p₃ = (L.drop p₂).drop (p₃ - p₂) := by
        rw [List.drop_drop, show p₂ + (p₃ - p₂) = p₃ by omega]
      rw [h34, hdrop]; exact List.take_append_drop _ _
    rw [List.append_assoc X₁ X₂ X₃, List.append_assoc X₁ (X₂ ++ X₃) X₄,
      List.append_assoc X₂ X₃ X₄, h234]; exact List.take_append_drop _ _
  have mk_cons : ∀ {L' : List V} {v : V} (hlen : 0 < L'.length),
      L'[0]'hlen = v → L' = v :: L'.tail := fun {L' v} hlen h0 ↦ by
    nth_rw 1 [← List.cons_head_tail (List.length_pos_iff.mp hlen)]
    congr 1; rw [List.head_eq_getElem_zero]; exact h0
  have hX₁ : X₁ = a :: X₁.tail := mk_cons (by simp [X₁]; omega) (by dsimp only [X₁]; simp [ha₀])
  have hX₂ : X₂ = b :: X₂.tail := mk_cons (by simp [X₂]; omega) (by dsimp only [X₂]; simp [hb₂])
  have hX₃ : X₃ = a :: X₃.tail := mk_cons (by simp [X₃]; omega) (by dsimp only [X₃]; simp [ha₃])
  have hX₄ : X₄ = b :: X₄.tail := mk_cons (by simp [X₄]; omega) (by dsimp only [X₄]; simp [hb₄])
  exact ⟨X₁.tail, X₂.tail, X₃.tail, X₄.tail, by rw [← hX₁, ← hX₂, ← hX₃, ← hX₄, hL]⟩

private lemma not_interlaced_of_hasUniqueEulerianTour {V : Type*} {D : Digraph V}
    (hE : D.HasUniqueEulerianTour) {seq : List V} (hseq : D.IsEulerianTour seq)
    {k₁ k₂ k₃ k₄ : ℕ} (h₁₂ : k₁ < k₂) (h₂₃ : k₂ < k₃) (h₃₄ : k₃ < k₄) (hk₄ : k₄ < seq.length)
    {a b : V} (ha₁ : seq[k₁] = a) (hb₁ : seq[k₂] = b)
    (ha₂ : seq[k₃] = a) (hb₂ : seq[k₄] = b) : False := by
  let L := seq.rotate k₁; have hL : D.IsEulerianTour L := hseq.rotate k₁
  have hLlen : L.length = seq.length := List.length_rotate seq k₁
  have hL_at : ∀ {k : ℕ} (_ : k₁ ≤ k) (hk : k < seq.length), L[k - k₁]'(by omega) = seq[k]'hk :=
    fun {k} _ hk ↦ by
      simp [L, List.getElem_rotate, show k - k₁ + k₁ = k by omega, Nat.mod_eq_of_lt hk]
  obtain ⟨A₀, B₀, C₀, D₀, hL_eq⟩ := list_split_four (by omega : 0 < k₂ - k₁)
    (by omega : k₂ - k₁ < k₃ - k₁) (by omega : k₃ - k₁ < k₄ - k₁) (by omega : k₄ - k₁ < L.length)
    (by simpa using (hL_at (le_refl _) (by omega)).trans ha₁)
    ((hL_at h₁₂.le (by omega)).trans hb₁) ((hL_at (by omega) (by omega)).trans ha₂)
    ((hL_at (by omega) hk₄).trans hb₂)
  let X₁ := a :: A₀; let X₂ := b :: B₀; let X₃ := a :: C₀; let X₄ := b :: D₀
  let L' := X₁ ++ X₄ ++ X₃ ++ X₂
  let E₁ := X₁.zip (A₀ ++ [b]); let E₂ := X₂.zip (B₀ ++ [a])
  let E₃ := X₃.zip (C₀ ++ [b]); let E₄ := X₄.zip (D₀ ++ [a])
  have hArcL : Digraph.tourArcs L = E₁ ++ E₂ ++ E₃ ++ E₄ :=
    hL_eq ▸ tourArcs_four_blocks a b A₀ B₀ C₀ D₀
  have hArcL' : Digraph.tourArcs L' = E₁ ++ E₄ ++ E₃ ++ E₂ :=
    tourArcs_four_blocks a b A₀ D₀ C₀ B₀
  have hPerm : (Digraph.tourArcs L').Perm (Digraph.tourArcs L) :=
    hArcL' ▸ hArcL ▸ perm_four_blocks E₁ E₂ E₃ E₄
  have hL_spec := Digraph.isEulerianTour_iff.mp hL
  have hL' : D.IsEulerianTour L' := by
    rw [Digraph.isEulerianTour_iff]
    refine ⟨by simp [L', X₁], hPerm.nodup_iff.mpr hL_spec.2.1, fun u w ↦ ?_⟩
    rw [hPerm.mem_iff]; exact hL_spec.2.2 u w
  obtain ⟨_, _, huniq⟩ := (Digraph.hasUniqueEulerianTour_iff_def.mp hE).2
  have hrot : L' ~r L := (huniq L' hL').trans (huniq L hL).symm
  obtain ⟨hE₁_ne, hE₂_ne, hE₄_ne⟩ : E₁ ≠ [] ∧ E₂ ≠ [] ∧ E₄ ≠ [] := by
    simp [E₁, E₂, E₄, X₁, X₂, X₄]
  let e₀ := E₁.head hE₁_ne
  have he₀_L : Digraph.StartsWithArc L e₀.1 e₀.2 := by
    rw [Digraph.startsWithArc_iff, hArcL, List.append_assoc, List.append_assoc,
      List.head?_append_of_ne_nil E₁ hE₁_ne, List.head?_eq_some_head hE₁_ne]
  have he₀_L' : Digraph.StartsWithArc L' e₀.1 e₀.2 := by
    rw [Digraph.startsWithArc_iff, hArcL', List.append_assoc, List.append_assoc,
      List.head?_append_of_ne_nil E₁ hE₁_ne, List.head?_eq_some_head hE₁_ne]
  have hadj₀ : D.Adj e₀.1 e₀.2 := (hL_spec.2.2 e₀.1 e₀.2).mp (hArcL ▸
    List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.head_mem hE₁_ne))))
  obtain ⟨_, -, huniq_start⟩ := hL.existsUnique_isRotated_startsWithArc hadj₀
  have hArcEq := congrArg Digraph.tourArcs
    ((huniq_start L' ⟨hrot, he₀_L'⟩).trans (huniq_start L ⟨.refl L, he₀_L⟩).symm)
  rw [hArcL', hArcL] at hArcEq
  exact nodup_four_blocks_ne_head (hArcL ▸ hL_spec.2.1) hE₂_ne hE₄_ne hArcEq

/-- **Forward map (`main.tex` lines 477–499)**: send `(D, e) ∈ B_n^*` to the labeled Dyck word
obtained by traversing `canonicalTour x` starting with `e` (`(canonicalTour x).rotate 1`) and
opening `i` at its first visit and closing `i` at its second visit. -/
noncomputable def bStarToDyck {n : ℕ} (x : BStar n) : LabeledDyckWord (Fin n) where
  toList := tagFirstSecond ((canonicalTour x).rotate 1)
  nodup := tagFirstSecond_nodup (count_rotate_one_canonicalTour x)
  mem_toList s a := tagFirstSecond_mem (count_rotate_one_canonicalTour x) s a
  open_before_close := tagFirstSecond_open_before_close
  not_interlaced i₁ j₁ i₂ j₂ a b h₁₂ h₂₃ h₃₄ hi₁ hj₁ hi₂ hj₂ := by
    let seq := (canonicalTour x).rotate 1
    have hseq : x.1.1.IsEulerianTour seq := (canonicalTour_isEulerianTour x).rotate 1
    have hlen_seq : (tagFirstSecond seq).length = seq.length := length_tagFirstSecond seq
    rw [Fin.getElem_fin, getElem_tagFirstSecond] at hi₁ hj₁ hi₂ hj₂
    exact not_interlaced_of_hasUniqueEulerianTour x.1.hasUniqueEulerianTour hseq h₁₂ h₂₃ h₃₄
      (hlen_seq ▸ j₂.2) (congrArg Prod.snd hi₁) (congrArg Prod.snd hj₁)
      (congrArg Prod.snd hi₂) (congrArg Prod.snd hj₂)

private theorem toList_bStarToDyck {n : ℕ} (x : BStar n) :
    (bStarToDyck x).toList = tagFirstSecond ((canonicalTour x).rotate 1) := by rfl

/-- Label sequence `(bStarToDyck x).labelList` is `(canonicalTour x).rotate 1`. -/
@[simp]
theorem labelList_bStarToDyck {n : ℕ} (x : BStar n) :
    (bStarToDyck x).labelList = (canonicalTour x).rotate 1 := by
  rw [LabeledDyckWord.labelList_def, toList_bStarToDyck, map_snd_tagFirstSecond]

end ForwardMap

/-! ### Section 3.4: Backward Map `LabeledDyckWord (Fin n) → B_n^*` (`main.tex` lines 500–505) -/

section BackwardMap

private def prevIdx (N p : ℕ) : ℕ := if p = 0 then N - 1 else p - 1
private def nextIdx (N p : ℕ) : ℕ := (p + 1) % N

private lemma prevIdx_lt {N p : ℕ} (hN : 0 < N) (hp : p < N) : prevIdx N p < N := by
  dsimp [prevIdx]; split_ifs <;> omega

private lemma nextIdx_lt {N p : ℕ} (hN : 0 < N) : nextIdx N p < N := Nat.mod_lt _ hN

private lemma nextIdx_prevIdx {N p : ℕ} (hN : 0 < N) (hp : p < N) :
    nextIdx N (prevIdx N p) = p := by
  dsimp [prevIdx, nextIdx]; split_ifs with h0
  · subst h0; rw [show N - 1 + 1 = N by omega, Nat.mod_self]
  · rw [show p - 1 + 1 = p by omega, Nat.mod_eq_of_lt hp]

private lemma prevIdx_nextIdx {N p : ℕ} (hN : 0 < N) (hp : p < N) :
    prevIdx N (nextIdx N p) = p := by
  dsimp [prevIdx, nextIdx]; by_cases hlast : p + 1 = N
  · rw [hlast, Nat.mod_self]; simp; omega
  · rw [Nat.mod_eq_of_lt (by omega : p + 1 < N)]; simp

private lemma prevIdx_inj {N p q : ℕ} (hN : 0 < N) (hp : p < N) (hq : q < N)
    (h : prevIdx N p = prevIdx N q) : p = q := by
  have := congrArg (nextIdx N) h; rwa [nextIdx_prevIdx hN hp, nextIdx_prevIdx hN hq] at this

private lemma nextIdx_inj {N p q : ℕ} (hN : 0 < N) (hp : p < N) (hq : q < N)
    (h : nextIdx N p = nextIdx N q) : p = q := by
  have := congrArg (prevIdx N) h; rwa [prevIdx_nextIdx hN hp, prevIdx_nextIdx hN hq] at this

private lemma tourArcs_getElem_eq {V : Type*} (a : List V) {k : ℕ} (hk : k < a.length) :
    (Digraph.tourArcs a)[k]'(by rw [Digraph.length_tourArcs]; exact hk) =
      (a[k], a[(k + 1) % a.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk))) :=
  Digraph.getElem_tourArcs a (by rw [Digraph.length_tourArcs]; exact hk)

private lemma adj_of_tour_idx {V : Type*} {D : Digraph V} {T : List V}
    (hT : D.IsEulerianTour T) {q : ℕ} (hq : q < T.length) :
    D.Adj (T[q]'hq) (T[(q + 1) % T.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hq))) := by
  rw [← (Digraph.isEulerianTour_iff.mp hT).2.2 _ _, Digraph.mem_tourArcs_iff_exists_idx]
  exact ⟨q, hq, rfl, rfl⟩

private lemma idx_eq_of_tourArcs_eq {V : Type*} {T : List V} (hnd : (Digraph.tourArcs T).Nodup)
    {p q : ℕ} (hp : p < T.length) (hq : q < T.length) (hfst : T[p]'hp = T[q]'hq)
    (hsnd : T[(p + 1) % T.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hp)) =
      T[(q + 1) % T.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hq))) : p = q := by
  have harc : (Digraph.tourArcs T)[p]'(by rw [Digraph.length_tourArcs]; exact hp) =
      (Digraph.tourArcs T)[q]'(by rw [Digraph.length_tourArcs]; exact hq) := by
    rw [tourArcs_getElem_eq T hp, tourArcs_getElem_eq T hq]; exact Prod.ext hfst hsnd
  exact Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hnd)
    (a₁ := ⟨p, by rw [Digraph.length_tourArcs]; exact hp⟩)
    (a₂ := ⟨q, by rw [Digraph.length_tourArcs]; exact hq⟩) harc)

/-- Digraph `h⁻¹(w)` constructed from the consecutive cyclic pairs in `w.labelList`. -/
def dyckDigraph {n : ℕ} (w : LabeledDyckWord (Fin n)) : Digraph (Fin n) where
  Adj u v := (u, v) ∈ Digraph.tourArcs w.labelList

/-- Definitional unfolding of `dyckDigraph`. -/
theorem dyckDigraph_def {n : ℕ} (w : LabeledDyckWord (Fin n)) :
    dyckDigraph w = ⟨fun u v ↦ (u, v) ∈ Digraph.tourArcs w.labelList⟩ := by rfl

/-- Adjacency characterization in `dyckDigraph w`. -/
@[simp, grind =]
theorem dyckDigraph_adj {n : ℕ} (w : LabeledDyckWord (Fin n)) (u v : Fin n) :
    (dyckDigraph w).Adj u v ↔ (u, v) ∈ Digraph.tourArcs w.labelList := by rfl

private lemma labelList_length {n : ℕ} (w : LabeledDyckWord (Fin n)) :
    w.labelList.length = 2 * n := by simp

private lemma openPos_lt {n : ℕ} (w : LabeledDyckWord (Fin n)) (i : Fin n) :
    (w.openPos i : ℕ) < 2 * n := by simpa using (w.openPos i).2

private lemma closePos_lt {n : ℕ} (w : LabeledDyckWord (Fin n)) (i : Fin n) :
    (w.closePos i : ℕ) < 2 * n := by simpa using (w.closePos i).2

private lemma eq_openPos_or_eq_closePos_nat {n : ℕ} (w : LabeledDyckWord (Fin n))
    {q : ℕ} (hq : q < 2 * n) {a : Fin n} (ha : w.labelList[q]'(by simpa using hq) = a) :
    q = (w.openPos a : ℕ) ∨ q = (w.closePos a : ℕ) := by
  let q' : Fin w.toList.length := ⟨q, by simpa using hq⟩
  have h := w.eq_openPos_or_eq_closePos_of_getElem_labelList q' (by simpa using hq) ha
  rcases h with h | h <;> simp only [Fin.ext_iff, q'] at h <;> [exact .inl h; exact .inr h]

private lemma labelList_ne_of_ne_pos {n : ℕ} (w : LabeledDyckWord (Fin n)) {i : Fin n}
    {q : ℕ} (hq : q < 2 * n) (h1 : q ≠ (w.openPos i : ℕ)) (h2 : q ≠ (w.closePos i : ℕ)) :
    w.labelList[q]'(by rw [labelList_length]; exact hq) ≠ i := fun h ↦
  (eq_openPos_or_eq_closePos_nat w hq h).elim h1 h2

/-- For `2 ≤ n`, the cyclic arc list `Digraph.tourArcs w.labelList` has no repeated arcs. -/
theorem nodup_tourArcs_labelList {n : ℕ} (hn : 2 ≤ n) (w : LabeledDyckWord (Fin n)) :
    (Digraph.tourArcs w.labelList).Nodup := by
  have hlen_L := labelList_length w
  have hlen_T : (Digraph.tourArcs w.labelList).length = 2 * n := by simp
  rw [List.nodup_iff_injective_getElem]; intro p' q' hEq
  suffices hlt_absurd : ∀ (i j : ℕ) (_ : i < j) (_ : j < 2 * n),
      (Digraph.tourArcs w.labelList)[i]'(by rw [hlen_T]; omega) =
        (Digraph.tourArcs w.labelList)[j]'(by rw [hlen_T]; omega) → False by
    rcases lt_trichotomy p'.1 q'.1 with h | h | h
    · exact False.elim (hlt_absurd p'.1 q'.1 h (by omega) hEq)
    · exact Fin.ext h
    · exact False.elim (hlt_absurd q'.1 p'.1 h (by omega) hEq.symm)
  intro i j hij hj hEqij; have hi : i < 2 * n := by omega
  rw [Digraph.getElem_tourArcs w.labelList (by rw [hlen_T]; omega),
    Digraph.getElem_tourArcs w.labelList (by rw [hlen_T]; omega)] at hEqij
  obtain ⟨hFst, hSnd⟩ := Prod.mk.inj hEqij
  let a := w.labelList[i]'(by rw [hlen_L]; omega)
  let b := w.labelList[(i + 1) % w.labelList.length]'(Nat.mod_lt _ (by omega))
  have hia : i = (w.openPos a : ℕ) ∧ j = (w.closePos a : ℕ) := by
    have := Fin.lt_def.mp (w.openPos_lt_closePos a)
    have h1 : i = (w.openPos a : ℕ) ∨ i = (w.closePos a : ℕ) :=
      eq_openPos_or_eq_closePos_nat w hi rfl
    have h2 : j = (w.openPos a : ℕ) ∨ j = (w.closePos a : ℕ) :=
      eq_openPos_or_eq_closePos_nat w hj hFst.symm
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
  have hni_eq : (i + 1) % w.labelList.length = i + 1 := hlen_L ▸ Nat.mod_eq_of_lt (by omega)
  have hnj_lt : (j + 1) % w.labelList.length < 2 * n := hlen_L ▸ Nat.mod_lt _ (by omega)
  have hnj_ne : (i + 1) % w.labelList.length ≠ (j + 1) % w.labelList.length := by
    rw [hlen_L]; exact fun h ↦ absurd (nextIdx_inj (by omega) hi hj h) (by omega)
  have hbi' : (i + 1) % w.labelList.length = (w.openPos b : ℕ) ∨
      (i + 1) % w.labelList.length = (w.closePos b : ℕ) :=
    eq_openPos_or_eq_closePos_nat w (by omega) rfl
  have hbj' : (j + 1) % w.labelList.length = (w.openPos b : ℕ) ∨
      (j + 1) % w.labelList.length = (w.closePos b : ℕ) :=
    eq_openPos_or_eq_closePos_nat w hnj_lt hSnd.symm
  rcases hbi' with hbi | hbi <;> rcases hbj' with hbj | hbj
  · exact hnj_ne (hbi.trans hbj.symm)
  · have hcb_pos : 0 < (w.closePos b : ℕ) :=
      lt_of_le_of_lt (Nat.zero_le _) (w.openPos_lt_closePos b)
    have hbj2n : (j + 1) % (2 * n) = (w.closePos b : ℕ) := hlen_L ▸ hbj
    have hj1_lt : j + 1 < 2 * n := by
      by_contra hge; rw [show j + 1 = 2 * n by omega, Nat.mod_self] at hbj2n; omega
    have hnj_eq : (j + 1) % (2 * n) = j + 1 := Nat.mod_eq_of_lt hj1_lt
    have hne_ij : i + 1 ≠ j := fun hEq_mid ↦
      w.openPos_ne_closePos b a (Fin.ext (by rw [← hbi, hni_eq, hEq_mid, hia.2]))
    exact w.not_interlaced (w.openPos a) (w.openPos b) (w.closePos a) (w.closePos b) a b
      (Fin.lt_def.mpr (by rw [← hia.1, ← hbi, hni_eq]; omega))
      (Fin.lt_def.mpr (by rw [← hbi, ← hia.2, hni_eq]; omega))
      (Fin.lt_def.mpr (by rw [← hia.2, ← hbj2n, hnj_eq]; omega))
      (w.getElem_openPos a) (w.getElem_openPos b) (w.getElem_closePos a) (w.getElem_closePos b)
  · have hopen_a : w.toList[i]'(by simp; omega) = (DyckStep.U, a) :=
      (by congr 1; exact hia.1 :
        w.toList[i]'(by simp; omega) = w.toList[(w.openPos a : ℕ)]).trans (w.getElem_openPos a)
    have hclose_b : w.toList[i + 1]'(by simp; omega) = (DyckStep.D, b) :=
      (by congr 1; rw [← hbi, hni_eq] : w.toList[i + 1]'(by simp; omega) =
        w.toList[(w.closePos b : ℕ)]).trans (w.getElem_closePos b)
    have hab : a = b := w.eq_of_adjacent_U_D (by simp; omega) hopen_a hclose_b
    have hj_eq : j = i + 1 := by rw [hia.2, hab, ← hbi, hni_eq]
    have hmod_eq : (i + 2) % (2 * n) = i := by
      rw [← hlen_L, show i + 2 = j + 1 by omega, hbj, ← hab, hia.1]
    by_cases hlt2n : i + 2 < 2 * n
    · rw [Nat.mod_eq_of_lt hlt2n] at hmod_eq; omega
    · rw [show i + 2 = 2 * n by omega, Nat.mod_self] at hmod_eq; omega
  · exact hnj_ne (hbi.trans hbj.symm)

/-- `w.labelList` is an Eulerian tour of `dyckDigraph w` for `2 ≤ n`. -/
theorem dyckDigraph_isEulerianTour {n : ℕ} (hn : 2 ≤ n) (w : LabeledDyckWord (Fin n)) :
    (dyckDigraph w).IsEulerianTour w.labelList := by
  rw [Digraph.isEulerianTour_iff]
  refine ⟨?_, nodup_tourArcs_labelList hn w, fun u v ↦ .rfl⟩
  intro hnil; have hlen := labelList_length w; rw [hnil] at hlen; simp at hlen; omega

private lemma length_eq_of_isEulerianTour {n : ℕ} (hn : 2 ≤ n) {w : LabeledDyckWord (Fin n)}
    {T : List (Fin n)} (hT : (dyckDigraph w).IsEulerianTour T) : T.length = 2 * n := by
  rw [hT.length_eq_arcCount, ← (dyckDigraph_isEulerianTour hn w).length_eq_arcCount,
    labelList_length]

/-- Every vertex in `dyckDigraph w` has outdegree `2` when `2 ≤ n`. -/
theorem dyckDigraph_outDegree_eq_two {n : ℕ} (hn : 2 ≤ n) (w : LabeledDyckWord (Fin n))
    (v : Fin n) : (dyckDigraph w).outDegree v = 2 := by
  rw [← count_eq_outDegree_of_isEulerianTour (dyckDigraph_isEulerianTour hn w) v,
    w.count_labelList v]

/-- Every vertex in `dyckDigraph w` has indegree `2` when `2 ≤ n`. -/
theorem dyckDigraph_inDegree_eq_two {n : ℕ} (hn : 2 ≤ n) (w : LabeledDyckWord (Fin n))
    (v : Fin n) : (dyckDigraph w).inDegree v = 2 := by
  rw [(dyckDigraph_isEulerianTour hn w).isBalanced.inDegree_eq_outDegree v,
    dyckDigraph_outDegree_eq_two hn w v]

private noncomputable def ell {n : ℕ} (w : LabeledDyckWord (Fin n)) (i : Fin n) : Fin n :=
  w.labelList[prevIdx (2 * n) (w.openPos i : ℕ)]'(by
    rw [labelList_length]; exact prevIdx_lt (by have := openPos_lt w i; omega) (openPos_lt w i))

private noncomputable def succOpen {n : ℕ} (w : LabeledDyckWord (Fin n)) (i : Fin n) : Fin n :=
  w.labelList[nextIdx (2 * n) (w.openPos i : ℕ)]'(by
    rw [labelList_length]; exact nextIdx_lt (by have := openPos_lt w i; omega))

private noncomputable def predClose {n : ℕ} (w : LabeledDyckWord (Fin n)) (i : Fin n) : Fin n :=
  w.labelList[prevIdx (2 * n) (w.closePos i : ℕ)]'(by
    rw [labelList_length]; exact prevIdx_lt (by have := closePos_lt w i; omega) (closePos_lt w i))

private noncomputable def kappa {n : ℕ} (w : LabeledDyckWord (Fin n)) (i : Fin n) : Fin n :=
  w.labelList[nextIdx (2 * n) (w.closePos i : ℕ)]'(by
    rw [labelList_length]; exact nextIdx_lt (by have := closePos_lt w i; omega))

private lemma getElem_labelList_nextIdx_prevIdx {n : ℕ} (hn : 2 ≤ n)
    (w : LabeledDyckWord (Fin n)) {p : ℕ} (hp : p < 2 * n) :
    w.labelList[(prevIdx (2 * n) p + 1) % w.labelList.length]'(Nat.mod_lt _
      (by rw [labelList_length]; omega)) = w.labelList[p]'(by rw [labelList_length]; exact hp) := by
  congr 1; rw [labelList_length]; exact nextIdx_prevIdx (by omega) hp

private lemma dyckDigraph_adj_neighbors {n : ℕ} (hn : 2 ≤ n) (w : LabeledDyckWord (Fin n))
    (i : Fin n) :
    (dyckDigraph w).Adj (ell w i) i ∧ (dyckDigraph w).Adj i (succOpen w i) ∧
      (dyckDigraph w).Adj (predClose w i) i ∧ (dyckDigraph w).Adj i (kappa w i) := by
  have hlen := labelList_length w; have hop := openPos_lt w i; have hcl := closePos_lt w i
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [dyckDigraph_adj, Digraph.mem_tourArcs_iff_exists_idx]
  · exact ⟨prevIdx (2 * n) (w.openPos i : ℕ), by rw [hlen]; exact prevIdx_lt (by omega) hop,
      rfl, (getElem_labelList_nextIdx_prevIdx hn w hop).trans (w.getElem_labelList_openPos i)⟩
  · exact ⟨(w.openPos i : ℕ), by omega, w.getElem_labelList_openPos i,
      by simp [succOpen, nextIdx, hlen]⟩
  · exact ⟨prevIdx (2 * n) (w.closePos i : ℕ), by rw [hlen]; exact prevIdx_lt (by omega) hcl,
      rfl, (getElem_labelList_nextIdx_prevIdx hn w hcl).trans (w.getElem_labelList_closePos i)⟩
  · exact ⟨(w.closePos i : ℕ), by omega, w.getElem_labelList_closePos i,
      by simp [kappa, nextIdx, hlen]⟩

private lemma ell_ne_predClose {n : ℕ} (hn : 2 ≤ n) (w : LabeledDyckWord (Fin n)) (i : Fin n) :
    ell w i ≠ predClose w i := by
  intro hEq; have hop := openPos_lt w i; have hcl := closePos_lt w i
  have hlen := labelList_length w
  have hp1 : prevIdx (2 * n) (w.openPos i : ℕ) < w.labelList.length := by
    rw [hlen]; exact prevIdx_lt (by omega) hop
  have hp2 : prevIdx (2 * n) (w.closePos i : ℕ) < w.labelList.length := by
    rw [hlen]; exact prevIdx_lt (by omega) hcl
  have hidx := idx_eq_of_tourArcs_eq (nodup_tourArcs_labelList hn w) hp1 hp2 hEq
    (((getElem_labelList_nextIdx_prevIdx hn w hop).trans (w.getElem_labelList_openPos i)).trans
      ((getElem_labelList_nextIdx_prevIdx hn w hcl).trans (w.getElem_labelList_closePos i)).symm)
  exact ne_of_lt (w.openPos_lt_closePos i) (Fin.ext (prevIdx_inj (by omega) hop hcl hidx))

private lemma succOpen_ne_kappa {n : ℕ} (hn : 2 ≤ n) (w : LabeledDyckWord (Fin n)) (i : Fin n) :
    succOpen w i ≠ kappa w i := by
  intro hEq; have hlen := labelList_length w
  have hidx := idx_eq_of_tourArcs_eq (nodup_tourArcs_labelList hn w)
    (hlen.symm ▸ openPos_lt w i) (hlen.symm ▸ closePos_lt w i)
    (by simp [w.getElem_labelList_openPos, w.getElem_labelList_closePos])
    (by simpa [succOpen, kappa, nextIdx, hlen] using hEq)
  exact ne_of_lt (w.openPos_lt_closePos i) (Fin.ext hidx)

private lemma dyckDigraph_adj_right_eq {n : ℕ} (w : LabeledDyckWord (Fin n)) {u i : Fin n}
    (h : (dyckDigraph w).Adj u i) : u = ell w i ∨ u = predClose w i := by
  rw [dyckDigraph_adj, Digraph.mem_tourArcs_iff_exists_idx] at h
  obtain ⟨q, hq, hu, hi⟩ := h; have hlen := labelList_length w
  let r := nextIdx (2 * n) q; have hr : r < 2 * n := nextIdx_lt (by omega)
  have hr_eq : w.labelList[r]'(by rw [hlen]; exact hr) = i := by simpa [r, nextIdx, hlen] using hi
  have hprev : prevIdx (2 * n) r = q := prevIdx_nextIdx (by omega) (by omega)
  rcases eq_openPos_or_eq_closePos_nat w hr hr_eq with h1 | h2
  · left; rw [← hu]; simp [ell, ← hprev, h1]
  · right; rw [← hu]; simp [predClose, ← hprev, h2]

private lemma dyckDigraph_adj_left_eq {n : ℕ} (w : LabeledDyckWord (Fin n)) {i v : Fin n}
    (h : (dyckDigraph w).Adj i v) : v = succOpen w i ∨ v = kappa w i := by
  rw [dyckDigraph_adj, Digraph.mem_tourArcs_iff_exists_idx] at h
  obtain ⟨q, hq, hi, hv⟩ := h; have hlen := labelList_length w
  rcases eq_openPos_or_eq_closePos_nat w (by omega) hi with h1 | h2
  · left; rw [← hv]; simp [succOpen, nextIdx, hlen, h1]
  · right; rw [← hv]; simp [kappa, nextIdx, hlen, h2]

private def IsTypeA {n : ℕ} (w : LabeledDyckWord (Fin n)) (i v : Fin n) : Prop :=
  (w.openPos i : ℕ) < (w.openPos v : ℕ) ∧ (w.closePos v : ℕ) < (w.closePos i : ℕ)

private def IsTypeB {n : ℕ} (w : LabeledDyckWord (Fin n)) (i v : Fin n) : Prop :=
  ((w.openPos v : ℕ) < (w.openPos i : ℕ) ∨ (w.closePos i : ℕ) < (w.openPos v : ℕ)) ∧
    ((w.closePos v : ℕ) < (w.openPos i : ℕ) ∨ (w.closePos i : ℕ) < (w.closePos v : ℕ))

private lemma not_isTypeA_self {n : ℕ} (w : LabeledDyckWord (Fin n)) (i : Fin n) :
    ¬ IsTypeA w i i := fun h ↦ lt_irrefl _ h.1

private lemma not_isTypeA_of_isTypeB {n : ℕ} (w : LabeledDyckWord (Fin n)) {i v : Fin n}
    (hB : IsTypeB w i v) : ¬ IsTypeA w i v := by
  intro hA; have := Fin.lt_def.mp (w.openPos_lt_closePos v)
  rcases hB.1 with h1 | h1 <;> [exact absurd hA.1 (by omega); exact absurd hA.2 (by omega)]

private lemma isTypeA_of_between {n : ℕ} (w : LabeledDyckWord (Fin n)) {i : Fin n}
    {q : ℕ} (hq1 : (w.openPos i : ℕ) < q) (hq2 : q < (w.closePos i : ℕ))
    (hq : q < w.labelList.length) : IsTypeA w i (w.labelList[q]'hq) := by
  have hq_lt : q < 2 * n := by simpa using hq
  let v := w.labelList[q]'hq
  have hv_pos := eq_openPos_or_eq_closePos_nat w hq_lt (a := v) rfl
  have hvi : v ≠ i := fun hEq ↦ by
    rcases eq_openPos_or_eq_closePos_nat w hq_lt hEq with h | h <;> omega
  have hvlt := Fin.lt_def.mp (w.openPos_lt_closePos v)
  rcases w.nesting_dichotomy hvi with ⟨ha, hb⟩ | ⟨ho, hc⟩
  · exact ⟨ha, hb⟩
  · exfalso; rcases hv_pos with h | h
    · rcases ho with h1 | h1 <;> have h1' := Fin.lt_def.mp h1 <;> omega
    · rcases hc with h1 | h1 <;> have h1' := Fin.lt_def.mp h1 <;> omega

private lemma isTypeB_of_outside {n : ℕ} (w : LabeledDyckWord (Fin n)) {i : Fin n}
    {q : ℕ} (hq_out : q < (w.openPos i : ℕ) ∨ (w.closePos i : ℕ) < q)
    (hq : q < w.labelList.length) : IsTypeB w i (w.labelList[q]'hq) := by
  have hq_lt : q < 2 * n := by simpa using hq
  have hilt := Fin.lt_def.mp (w.openPos_lt_closePos i)
  let v := w.labelList[q]'hq
  have hv_pos := eq_openPos_or_eq_closePos_nat w hq_lt (a := v) rfl
  have hvi : v ≠ i := fun hEq ↦ by
    rcases eq_openPos_or_eq_closePos_nat w hq_lt hEq with h | h <;>
      rcases hq_out with hq1 | hq2 <;> omega
  have hvlt := Fin.lt_def.mp (w.openPos_lt_closePos v)
  rcases w.nesting_dichotomy hvi with ⟨ha, hb⟩ | ⟨ho, hc⟩
  · exfalso; have ha' := Fin.lt_def.mp ha; have hb' := Fin.lt_def.mp hb
    rcases hv_pos with h | h <;> rcases hq_out with hq1 | hq2 <;> omega
  · exact ⟨ho, hc⟩

private lemma adj_isTypeA_imp {n : ℕ} (w : LabeledDyckWord (Fin n)) {i u v : Fin n}
    (hadj : (dyckDigraph w).Adj u v) (hv : IsTypeA w i v) : u = i ∨ IsTypeA w i u := by
  obtain ⟨hv1, hv2⟩ := hv
  rw [dyckDigraph_adj, Digraph.mem_tourArcs_iff_exists_idx] at hadj
  obtain ⟨q, hq, hu, hv_eq⟩ := hadj; have hlen := labelList_length w
  have hv_next_in : (w.openPos i : ℕ) < (q + 1) % w.labelList.length ∧
      (q + 1) % w.labelList.length < (w.closePos i : ℕ) := by
    have hq_lt : (q + 1) % w.labelList.length < 2 * n := hlen ▸ Nat.mod_lt _ (by omega)
    have := Fin.lt_def.mp (w.openPos_lt_closePos v)
    rcases eq_openPos_or_eq_closePos_nat w hq_lt hv_eq with h | h <;> rw [h] <;> omega
  have hq1_lt : q + 1 < w.labelList.length := by
    by_contra hge
    rw [show q + 1 = w.labelList.length by omega, Nat.mod_self] at hv_next_in; omega
  rw [Nat.mod_eq_of_lt hq1_lt] at hv_next_in
  by_cases hqi : q = (w.openPos i : ℕ)
  · left; rw [← hu]; simp [hqi]
  · right; rw [← hu]; exact isTypeA_of_between w (by omega) (by omega) hq

private lemma no_ell_i_kappa_wrap {n : ℕ} (hn : 2 ≤ n) (w : LabeledDyckWord (Fin n))
    (i : Fin n) {T₀ : List (Fin n)} (hT₀ : (dyckDigraph w).IsEulerianTour T₀)
    (hT₀_len : T₀.length = 2 * n) (h0 : T₀[0]'(by omega) = ell w i)
    (h1 : T₀[1]'(by omega) = i) (h2 : T₀[2]'(by omega) = kappa w i)
    (hwrap : (w.openPos i : ℕ) = 0 ∧ (w.closePos i : ℕ) = 2 * n - 1) : False := by
  have hlen_L := labelList_length w
  have hell_eq : ell w i = i := by
    have heq : ell w i = w.labelList[(w.closePos i : ℕ)]'(by rw [hlen_L]; omega) := by
      dsimp [ell, prevIdx]; congr 1; rw [hwrap.1, hwrap.2]; simp
    exact heq.trans (w.getElem_labelList_closePos i)
  have hkap_eq : kappa w i = i := by
    have heq : kappa w i = w.labelList[(w.openPos i : ℕ)]'(by rw [hlen_L]; omega) := by
      dsimp [kappa, nextIdx]; congr 1
      rw [hwrap.2, hwrap.1, show 2 * n - 1 + 1 = 2 * n by omega, Nat.mod_self]
    exact heq.trans (w.getElem_labelList_openPos i)
  have hidx := idx_eq_of_tourArcs_eq (Digraph.isEulerianTour_iff.mp hT₀).2.1
    (by omega : 0 < T₀.length) (by omega : 1 < T₀.length) (by rw [h0, hell_eq, h1])
    (by simp only [zero_add, Nat.mod_eq_of_lt (by omega : 1 < T₀.length),
      Nat.mod_eq_of_lt (by omega : 1 + 1 < T₀.length), h1, h2, hkap_eq])
  omega

private lemma no_ell_i_kappa_adj {n : ℕ} (hn : 2 ≤ n) (w : LabeledDyckWord (Fin n))
    (i : Fin n) {T₀ : List (Fin n)} (hT₀ : (dyckDigraph w).IsEulerianTour T₀)
    (hT₀_len : T₀.length = 2 * n) (h0 : T₀[0]'(by omega) = ell w i)
    (h1 : T₀[1]'(by omega) = i) (h2 : T₀[2]'(by omega) = kappa w i)
    (hadj_pp : (w.closePos i : ℕ) = (w.openPos i : ℕ) + 1) : False := by
  have hlen_L := labelList_length w; have hop := openPos_lt w i; have hcl := closePos_lt w i
  have hj_eq : succOpen w i = i := by
    have heq : succOpen w i = w.labelList[(w.closePos i : ℕ)]'(by rw [hlen_L]; omega) := by
      dsimp [succOpen, nextIdx]; congr 1; rw [Nat.mod_eq_of_lt (by omega), hadj_pp]
    exact heq.trans (w.getElem_labelList_closePos i)
  have hadj_ii : (dyckDigraph w).Adj i i := by
    have h := (dyckDigraph_adj_neighbors hn w i).2.1; rw [hj_eq] at h; exact h
  obtain ⟨s, hs, hs0, hs1⟩ := Digraph.mem_tourArcs_iff_exists_idx.mp
    (((Digraph.isEulerianTour_iff.mp hT₀).2.2 i i).mpr hadj_ii)
  have hs_ne : s ≠ (s + 1) % T₀.length := fun hEq ↦ by
    by_cases hlast : s + 1 = T₀.length <;>
      [rw [hlast, Nat.mod_self] at hEq; rw [Nat.mod_eq_of_lt (by omega)] at hEq] <;> omega
  have hcnt : T₀.count i = 2 := by
    rw [count_eq_outDegree_of_isEulerianTour hT₀ i, dyckDigraph_outDegree_eq_two hn w i]
  have hell_ne : ell w i ≠ i := labelList_ne_of_ne_pos w (prevIdx_lt (by omega) hop)
    (by dsimp [prevIdx]; split_ifs <;> omega) (by dsimp [prevIdx]; split_ifs <;> omega)
  have hkap_ne : kappa w i ≠ i := by
    have hnx : nextIdx (2 * n) (w.closePos i : ℕ) ≠ (w.openPos i : ℕ) ∧
        nextIdx (2 * n) (w.closePos i : ℕ) ≠ (w.closePos i : ℕ) := by
      dsimp [nextIdx]; by_cases hlast : (w.closePos i : ℕ) + 1 = 2 * n
      · rw [hlast, Nat.mod_self]; constructor <;> omega
      · rw [Nat.mod_eq_of_lt (by omega)]; constructor <;> omega
    exact labelList_ne_of_ne_pos w (nextIdx_lt (by omega)) hnx.1 hnx.2
  by_cases h1s : 1 = s
  · have hT2 : T₀[(s + 1) % T₀.length]'(Nat.mod_lt _ (by omega)) = T₀[2]'(by omega) := by
      congr 1; rw [← h1s, Nat.mod_eq_of_lt (by omega)]
    rw [hs1, h2] at hT2; exact hkap_ne hT2.symm
  · by_cases h1n : 1 = (s + 1) % T₀.length
    · have hs0_idx : s = 0 := by
        by_cases hlast : s + 1 = T₀.length <;>
          [rw [hlast, Nat.mod_self] at h1n; rw [Nat.mod_eq_of_lt (by omega)] at h1n] <;> omega
      exact hell_ne (by subst hs0_idx; exact (hs0.symm.trans h0).symm)
    · exact not_three_idx_of_count_eq_two hcnt (by omega : 1 < T₀.length) hs
        (Nat.mod_lt _ (by omega)) h1s h1n hs_ne h1 hs0 hs1

private lemma no_ell_i_kappa_mid {n : ℕ} (hn : 2 ≤ n) (w : LabeledDyckWord (Fin n))
    (i : Fin n) {T₀ : List (Fin n)} (hT₀ : (dyckDigraph w).IsEulerianTour T₀)
    (hT₀_len : T₀.length = 2 * n) (h0 : T₀[0]'(by omega) = ell w i)
    (h1 : T₀[1]'(by omega) = i) (h2 : T₀[2]'(by omega) = kappa w i)
    (hwrap : ¬ ((w.openPos i : ℕ) = 0 ∧ (w.closePos i : ℕ) = 2 * n - 1))
    (hp_mid : (w.openPos i : ℕ) + 1 < (w.closePos i : ℕ)) : False := by
  have hlen_L := labelList_length w; have hcl := closePos_lt w i
  have hTypeA_j : IsTypeA w i (succOpen w i) := by
    have hj_eq : succOpen w i = w.labelList[(w.openPos i : ℕ) + 1]'(by rw [hlen_L]; omega) := by
      dsimp [succOpen, nextIdx]; congr 1; exact Nat.mod_eq_of_lt (by omega)
    exact hj_eq ▸ isTypeA_of_between w (by omega) (by omega) (by rw [hlen_L]; omega)
  have hTypeB_ell : IsTypeB w i (ell w i) := by
    refine isTypeB_of_outside w ?_ (hlen_L ▸ prevIdx_lt (by omega) (by omega))
    dsimp [prevIdx]; split_ifs with h0' <;> [right; left] <;> omega
  have hTypeB_kap : IsTypeB w i (kappa w i) := by
    refine isTypeB_of_outside w ?_ (hlen_L ▸ nextIdx_lt (by omega))
    dsimp [nextIdx]; by_cases hlast : (w.closePos i : ℕ) + 1 = 2 * n
    · left; rw [hlast, Nat.mod_self]; omega
    · right; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hTypeA_m : IsTypeA w i (predClose w i) := by
    have hm_eq : predClose w i =
        w.labelList[(w.closePos i : ℕ) - 1]'(by rw [hlen_L]; omega) := by
      dsimp [predClose, prevIdx]; congr 1; split_ifs <;> omega
    exact hm_eq ▸ isTypeA_of_between w (by omega) (by omega) (by rw [hlen_L]; omega)
  have hT₀_spec := Digraph.isEulerianTour_iff.mp hT₀
  obtain ⟨r₀, hr₀, hr₀_eq⟩ := List.mem_iff_getElem.mp (Digraph.mem_of_mem_tourArcs_snd
    ((hT₀_spec.2.2 i (succOpen w i)).mpr (dyckDigraph_adj_neighbors hn w i).2.1))
  classical
  let S_A := Finset.univ.filter fun r : Fin T₀.length ↦ IsTypeA w i (T₀[r])
  have hS_ne : S_A.Nonempty := ⟨⟨r₀, hr₀⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by simpa [hr₀_eq] using hTypeA_j⟩⟩
  let r := S_A.min' hS_ne
  have hrA : IsTypeA w i (T₀[r]) := (Finset.mem_filter.mp (S_A.min'_mem hS_ne)).2
  have hr_min : ∀ q : Fin T₀.length, q < r → ¬ IsTypeA w i (T₀[q]) := fun q hqr hqA ↦
    not_lt_of_ge (S_A.min'_le q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqA⟩)) hqr
  have hr_ge3 : 3 ≤ r.1 := by
    by_contra hlt; rcases (by omega : r.1 = 0 ∨ r.1 = 1 ∨ r.1 = 2) with h | h | h
    · have heq : T₀[r] = ell w i :=
        (congrArg (fun k : Fin T₀.length ↦ T₀[k]) (Fin.ext h : r = ⟨0, by omega⟩)).trans h0
      have hA := hrA; rw [heq] at hA; exact not_isTypeA_of_isTypeB w hTypeB_ell hA
    · have heq : T₀[r] = i :=
        (congrArg (fun k : Fin T₀.length ↦ T₀[k]) (Fin.ext h : r = ⟨1, by omega⟩)).trans h1
      have hA := hrA; rw [heq] at hA; exact not_isTypeA_self w i hA
    · have heq : T₀[r] = kappa w i :=
        (congrArg (fun k : Fin T₀.length ↦ T₀[k]) (Fin.ext h : r = ⟨2, by omega⟩)).trans h2
      have hA := hrA; rw [heq] at hA; exact not_isTypeA_of_isTypeB w hTypeB_kap hA
  let r1 : Fin T₀.length := ⟨r.1 - 1, by omega⟩; let r2 : Fin T₀.length := ⟨r.1 - 2, by omega⟩
  have h1eq : T₀[(r1.1 + 1) % T₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r1.2)) = T₀[r] := by
    congr 1; dsimp [r1]; rw [show r.1 - 1 + 1 = r.1 by omega, Nat.mod_eq_of_lt r.2]
  have hadj1 : (dyckDigraph w).Adj (T₀[r1]) (T₀[r]) := h1eq ▸ adj_of_tour_idx hT₀ r1.2
  have hr1_eq : T₀[r1] = i := (adj_isTypeA_imp w hadj1 hrA).resolve_right
    (hr_min r1 (Fin.lt_def.mpr (by dsimp [r1]; omega)))
  have hr2_mod : (r2.1 + 1) % T₀.length = r1.1 := by
    dsimp [r1, r2]; rw [show r.1 - 2 + 1 = r.1 - 1 by omega, Nat.mod_eq_of_lt r1.2]
  have hadj2' : (dyckDigraph w).Adj (T₀[r2]) i := by
    have h := adj_of_tour_idx hT₀ r2.2
    rw [(by congr 1 : T₀[(r2.1 + 1) % T₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r2.2)) =
      T₀[r1]), hr1_eq] at h
    exact h
  have hr2_eq : T₀[r2] = ell w i := (dyckDigraph_adj_right_eq w hadj2').resolve_right fun h ↦
    hr_min r2 (Fin.lt_def.mpr (by dsimp [r2]; omega)) (h ▸ hTypeA_m)
  have hidx := idx_eq_of_tourArcs_eq hT₀_spec.2.1 (by omega : 0 < T₀.length) r2.2
    (h0.trans hr2_eq.symm)
    (by simpa [Nat.mod_eq_of_lt (by omega : 1 < T₀.length), hr2_mod, h1] using hr1_eq.symm)
  dsimp [r2] at hidx; omega

private lemma no_ell_i_kappa_in_tour {n : ℕ} (hn : 2 ≤ n) (w : LabeledDyckWord (Fin n))
    (i : Fin n) {T₀ : List (Fin n)} (hT₀ : (dyckDigraph w).IsEulerianTour T₀)
    (h0 : T₀[0]? = some (ell w i)) (h1 : T₀[1]? = some i) (h2 : T₀[2]? = some (kappa w i)) :
    False := by
  have hT₀_len := length_eq_of_isEulerianTour hn hT₀; have hp₁₂ := w.openPos_lt_closePos i
  have h0' : T₀[0]'(by omega) = ell w i :=
    by simpa [List.getElem?_eq_getElem (by omega : 0 < T₀.length)] using h0
  have h1' : T₀[1]'(by omega) = i :=
    by simpa [List.getElem?_eq_getElem (by omega : 1 < T₀.length)] using h1
  have h2' : T₀[2]'(by omega) = kappa w i :=
    by simpa [List.getElem?_eq_getElem (by omega : 2 < T₀.length)] using h2
  by_cases hwrap : (w.openPos i : ℕ) = 0 ∧ (w.closePos i : ℕ) = 2 * n - 1
  · exact no_ell_i_kappa_wrap hn w i hT₀ hT₀_len h0' h1' h2' hwrap
  · by_cases hadj_pp : (w.closePos i : ℕ) = (w.openPos i : ℕ) + 1
    · exact no_ell_i_kappa_adj hn w i hT₀ hT₀_len h0' h1' h2' hadj_pp
    · exact no_ell_i_kappa_mid hn w i hT₀ hT₀_len h0' h1' h2' hwrap (by omega)

private lemma tour_succ_of_ell {n : ℕ} (hn : 2 ≤ n) (w : LabeledDyckWord (Fin n))
    {T' : List (Fin n)} (hT' : (dyckDigraph w).IsEulerianTour T')
    {i : Fin n} {t : ℕ} (ht : t < T'.length) (ht0 : T'[t] = ell w i)
    (ht1 : T'[(t + 1) % T'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ht)) = i) :
    T'[(t + 2) % T'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ht)) = succOpen w i := by
  have hadj : (dyckDigraph w).Adj i
      (T'[(t + 2) % T'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ht))) := by
    have h := adj_of_tour_idx hT' (Nat.mod_lt (t + 1) (Nat.zero_lt_of_lt ht))
    rw [ht1, (by congr 1; rw [Nat.add_mod ((t + 1) % T'.length) 1, Nat.mod_mod, ← Nat.add_mod,
      Nat.add_assoc] :
      T'[((t + 1) % T'.length + 1) % T'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ht)) =
        T'[(t + 2) % T'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ht)))] at h
    exact h
  rcases dyckDigraph_adj_left_eq w hadj with h | h
  · exact h
  · exfalso; have hN : 4 ≤ T'.length := by have := length_eq_of_isEulerianTour hn hT'; omega
    exact no_ell_i_kappa_in_tour hn w i (hT'.rotate t)
      (by rw [List.getElem?_eq_getElem (by simp; omega)]
          simp [List.getElem_rotate, Nat.mod_eq_of_lt ht, ht0])
      (by rw [List.getElem?_eq_getElem (by simp; omega)]
          simpa [List.getElem_rotate, Nat.add_comm 1 t] using ht1)
      (by rw [List.getElem?_eq_getElem (by simp; omega)]
          simpa [List.getElem_rotate, Nat.add_comm 2 t] using h)

private lemma tour_succ_of_predClose {n : ℕ} (hn : 2 ≤ n) (w : LabeledDyckWord (Fin n))
    {T' : List (Fin n)} (hT' : (dyckDigraph w).IsEulerianTour T')
    {i : Fin n} {t : ℕ} (ht : t < T'.length) (ht0 : T'[t] = predClose w i)
    (ht1 : T'[(t + 1) % T'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ht)) = i) :
    T'[(t + 2) % T'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ht)) = kappa w i := by
  have hT'_spec := Digraph.isEulerianTour_iff.mp hT'
  have hlen := length_eq_of_isEulerianTour hn hT'; have hpos : 0 < T'.length := by omega
  obtain ⟨s, hs, hs0, hs1⟩ := Digraph.mem_tourArcs_iff_exists_idx.mp
    ((hT'_spec.2.2 i (kappa w i)).mpr (dyckDigraph_adj_neighbors hn w i).2.2.2)
  let p := prevIdx T'.length s; have hp : p < T'.length := prevIdx_lt hpos hs
  have hp_next : (p + 1) % T'.length = s := nextIdx_prevIdx hpos hs
  have hadj_in : (dyckDigraph w).Adj (T'[p]'hp) i := by
    have h := adj_of_tour_idx hT' hp
    rw [(by congr 1 : T'[(p + 1) % T'.length]'(Nat.mod_lt _ hpos) = T'[s]'hs), hs0] at h
    exact h
  have hnext2_p : (p + 2) % T'.length = (s + 1) % T'.length := by
    rw [show p + 2 = (p + 1) + 1 from rfl, Nat.add_mod (p + 1) 1, hp_next,
      Nat.mod_eq_of_lt (a := 1) (by omega)]
  have hp_eq : T'[p]'hp = predClose w i :=
    (dyckDigraph_adj_right_eq w hadj_in).resolve_left fun h ↦ by
      have hsucc := tour_succ_of_ell hn w hT' hp h (by simpa [hp_next] using hs0)
      exact succOpen_ne_kappa hn w i (Eq.symm (by rw [← hs1]; simpa [hnext2_p] using hsucc))
  have htp := idx_eq_of_tourArcs_eq hT'_spec.2.1 ht hp (ht0.trans hp_eq.symm)
    (by simpa [hp_next, hs0] using ht1)
  simpa [htp, hnext2_p] using hs1

/-- **Tour uniqueness (`main.tex` lines 502–505)**: for `2 ≤ n`, `dyckDigraph w` has a unique
Eulerian tour (every vertex active and `w.labelList` is unique up to cyclic shift). -/
theorem dyckDigraph_hasUniqueEulerianTour {n : ℕ} (hn : 2 ≤ n) (w : LabeledDyckWord (Fin n)) :
    (dyckDigraph w).HasUniqueEulerianTour := by
  rw [Digraph.hasUniqueEulerianTour_iff_def]
  have hact : ∀ v : Fin n, (dyckDigraph w).IsActive v := fun v ↦
    Digraph.isActive_iff_outDegree_add_inDegree_pos.mpr (by
      rw [dyckDigraph_outDegree_eq_two hn w v, dyckDigraph_inDegree_eq_two hn w v]; decide)
  refine ⟨hact, w.labelList, dyckDigraph_isEulerianTour hn w, fun T' hT' ↦ ?_⟩
  have hlen_L := labelList_length w
  have hadj01 : (dyckDigraph w).Adj (w.labelList[0]'(by rw [hlen_L]; omega))
      (w.labelList[1]'(by rw [hlen_L]; omega)) := by
    rw [dyckDigraph_adj, Digraph.mem_tourArcs_iff_exists_idx]
    refine ⟨0, by omega, rfl, ?_⟩; congr 1; rw [hlen_L]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨T₁, ⟨hrot₁, hstart₁⟩, -⟩ := hT'.existsUnique_isRotated_startsWithArc hadj01
  have hT₁ := hT'.of_isRotated hrot₁; have hlen_T₁ := length_eq_of_isEulerianTour hn hT₁
  have hArc_ne : Digraph.tourArcs T₁ ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, Digraph.length_tourArcs, hlen_T₁]; omega
  rw [Digraph.startsWithArc_iff, List.head?_eq_some_head hArc_ne, List.head_eq_getElem_zero,
    tourArcs_getElem_eq T₁ (by omega)] at hstart₁
  obtain ⟨h0, h1⟩ := Prod.mk.inj (Option.some.inj hstart₁)
  have h1' : T₁[1]'(by omega) = w.labelList[1]'(by rw [hlen_L]; omega) := by
    simpa [Nat.mod_eq_of_lt (by omega : 1 < T₁.length)] using h1
  have hget : ∀ (r : ℕ) (hr : r < 2 * n),
      T₁[r]'(by rw [hlen_T₁]; exact hr) = w.labelList[r]'(by rw [hlen_L]; exact hr) := by
    intro r; induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr; rcases r with _ | _ | q
      · exact h0
      · exact h1'
      · have hq0 := ih q (by omega) (by omega); have hq1 := ih (q + 1) (by omega) (by omega)
        let i := w.labelList[q + 1]'(by rw [hlen_L]; omega)
        have hq1_mod : (q + 1) % T₁.length = q + 1 := Nat.mod_eq_of_lt (by omega)
        have hq2_mod : (q + 2) % T₁.length = q + 2 := Nat.mod_eq_of_lt (by omega)
        rcases eq_openPos_or_eq_closePos_nat w (by omega : q + 1 < 2 * n) (rfl : _ = i) with
          hopen | hclose
        · have h_ell : ell w i = w.labelList[q]'(by rw [hlen_L]; omega) := by
            dsimp [ell, prevIdx]; congr 1; simp [← hopen]
          have h_succ : succOpen w i = w.labelList[q + 2]'(by rw [hlen_L]; omega) := by
            dsimp [succOpen, nextIdx]; congr 1; rw [← hopen, Nat.mod_eq_of_lt hr]
          simpa [hq2_mod, h_succ] using tour_succ_of_ell hn w hT₁ (by omega : q < T₁.length)
            (hq0.trans h_ell.symm) (by simpa [hq1_mod] using hq1)
        · have h_pred : predClose w i = w.labelList[q]'(by rw [hlen_L]; omega) := by
            dsimp [predClose, prevIdx]; congr 1; simp [← hclose]
          have h_kap : kappa w i = w.labelList[q + 2]'(by rw [hlen_L]; omega) := by
            dsimp [kappa, nextIdx]; congr 1; rw [← hclose, Nat.mod_eq_of_lt hr]
          simpa [hq2_mod, h_kap] using tour_succ_of_predClose hn w hT₁ (by omega : q < T₁.length)
            (hq0.trans h_pred.symm) (by simpa [hq1_mod] using hq1)
  have hT₁_eq : T₁ = w.labelList :=
    List.ext_getElem (by rw [hlen_T₁, hlen_L]) fun r hr₁ _ ↦ hget r (hlen_T₁ ▸ hr₁)
  rw [← hT₁_eq]; exact hrot₁.symm

/-- **Backward map (`main.tex` lines 500–505)**: for `2 ≤ n`, send `w : LabeledDyckWord (Fin n)`
to `(dyckDigraph w, (w.labelList[2 * n - 1], w.labelList[0])) ∈ B_n^*`. -/
def dyckToBStar {n : ℕ} (hn : 2 ≤ n) (w : LabeledDyckWord (Fin n)) : BStar n :=
  ⟨⟨dyckDigraph w, dyckDigraph_hasUniqueEulerianTour hn w, fun v ↦
      ⟨dyckDigraph_inDegree_eq_two hn w v, dyckDigraph_outDegree_eq_two hn w v⟩⟩,
    ⟨(w.labelList[2 * n - 1]'(by simp; omega), w.labelList[0]'(by simp; omega)), by
      rw [dyckDigraph_adj, Digraph.mem_tourArcs_iff_exists_idx]
      refine ⟨2 * n - 1, by rw [labelList_length]; omega, rfl, ?_⟩
      congr 1; rw [labelList_length, show 2 * n - 1 + 1 = 2 * n by omega, Nat.mod_self]⟩⟩

@[simp]
theorem dyckToBStar_fst_coe {n : ℕ} (hn : 2 ≤ n) (w : LabeledDyckWord (Fin n)) :
    (dyckToBStar hn w).1.1 = dyckDigraph w := by rfl

@[simp]
theorem dyckToBStar_snd_coe {n : ℕ} (hn : 2 ≤ n) (w : LabeledDyckWord (Fin n)) :
    (dyckToBStar hn w).2.1 =
      (w.labelList[2 * n - 1]'(by simp; omega), w.labelList[0]'(by simp; omega)) := by rfl

end BackwardMap

/-! ### Section 3.5: Equivalence `B_n^* ≃ LabeledDyckWord (Fin n)` and Theorem 1 -/

section EquivalenceAndMainTheorem

private lemma bStar_ext {n : ℕ} {x y : BStar n} (hD : x.1.1 = y.1.1) (he : x.2.1 = y.2.1) :
    x = y := by
  rcases x with ⟨⟨D₁, h₁⟩, ⟨e₁, he₁⟩⟩; rcases y with ⟨⟨D₂, h₂⟩, ⟨e₂, he₂⟩⟩
  dsimp only at hD he; subst hD; subst he; rfl

/-- `bStarToDyck` is left-inverse to `dyckToBStar` for `2 ≤ n`. -/
theorem bStarToDyck_dyckToBStar {n : ℕ} (hn : 2 ≤ n) (w : LabeledDyckWord (Fin n)) :
    bStarToDyck (dyckToBStar hn w) = w := by
  let x := dyckToBStar hn w; have hlen := labelList_length w
  have hrot_tour : x.1.1.IsEulerianTour (w.labelList.rotate (2 * n - 1)) := by
    simpa [x] using (dyckDigraph_isEulerianTour hn w).rotate (2 * n - 1)
  have hrot_start : Digraph.StartsWithArc (w.labelList.rotate (2 * n - 1)) x.2.1.1 x.2.1.2 := by
    have hne : (Digraph.tourArcs w.labelList).rotate (2 * n - 1) ≠ [] := by
      rw [← List.length_pos_iff_ne_nil, List.length_rotate, Digraph.length_tourArcs, hlen]; omega
    rw [Digraph.startsWithArc_iff, Digraph.tourArcs_rotate, List.head?_eq_some_head hne,
      List.head_eq_getElem_zero]
    simp only [List.getElem_rotate, zero_add, Digraph.length_tourArcs, hlen,
      Nat.mod_eq_of_lt (by omega : 2 * n - 1 < 2 * n)]
    rw [tourArcs_getElem_eq w.labelList (by rw [hlen]; omega), dyckToBStar_snd_coe]
    congr 2; simp only [hlen, show 2 * n - 1 + 1 = 2 * n by omega, Nat.mod_self]
  have hseq : (canonicalTour x).rotate 1 = w.labelList := by
    rw [← canonicalTour_eq_of_isEulerianTour_startsWithArc hrot_tour hrot_start,
      List.rotate_rotate, show 2 * n - 1 + 1 = 2 * n by omega, ← hlen, List.rotate_length]
  ext1; rw [toList_bStarToDyck, hseq]
  refine List.ext_getElem (by rw [length_tagFirstSecond, hlen, w.length_toList, Fintype.card_fin])
    fun k hk₁ hk₂ ↦ ?_
  rw [getElem_tagFirstSecond]
  let k' : Fin w.toList.length := ⟨k, hk₂⟩; let a := (w.toList[k']).2
  have hk_L : k < w.labelList.length := w.length_labelList_eq_length_toList.symm ▸ hk₂
  have ha_eq : w.labelList[k]'hk_L = a := by simp [LabeledDyckWord.labelList_def, a, k']
  rcases w.eq_openPos_or_eq_closePos k' with hk_open | hk_close
  · have hlt := w.openPos_lt_closePos a
    have hcl_lt : (w.closePos a : ℕ) < w.labelList.length := hlen.symm ▸ closePos_lt w a
    have hk_op : (w.openPos a : ℕ) = k := congrArg Fin.val hk_open.symm
    have hnot : a ∉ w.labelList.take k := by
      have heq : w.labelList[k]'hk_L = w.labelList[(w.closePos a : ℕ)]'hcl_lt := by
        rw [ha_eq, w.getElem_labelList_closePos a]
      simpa [ha_eq] using not_mem_take_of_count_eq_two w.count_labelList
        (by omega : k < (w.closePos a : ℕ)) hcl_lt heq
    rw [show w.toList[k] = (DyckStep.U, a) by simp [hk_op.symm]]
    simp only [ha_eq, hnot, ↓reduceIte]
  · have hk_cl : (w.closePos a : ℕ) = k := congrArg Fin.val hk_close.symm
    have hmem : a ∈ w.labelList.take k := by
      have := w.openPos_lt_closePos a
      exact List.mem_iff_getElem.mpr ⟨(w.openPos a : ℕ), by rw [List.length_take, hlen]; omega,
        by rw [List.getElem_take]; exact w.getElem_labelList_openPos a⟩
    rw [show w.toList[k] = (DyckStep.D, a) by simp [hk_cl.symm]]
    simp only [ha_eq, hmem, ↓reduceIte]

/-- `dyckToBStar` is left-inverse to `bStarToDyck` for `2 ≤ n`. -/
theorem dyckToBStar_bStarToDyck {n : ℕ} (hn : 2 ≤ n) (x : BStar n) :
    dyckToBStar hn (bStarToDyck x) = x := by
  let w := bStarToDyck x; have hcan_len : (canonicalTour x).length = 2 * n := length_canonicalTour x
  have hD : (dyckToBStar hn w).1.1 = x.1.1 := by
    ext u v; rw [dyckToBStar_fst_coe, dyckDigraph_adj, labelList_bStarToDyck,
      Digraph.tourArcs_rotate, List.mem_rotate]
    exact (Digraph.isEulerianTour_iff.mp (canonicalTour_isEulerianTour x)).2.2 u v
  refine bStar_ext hD ?_
  rw [dyckToBStar_snd_coe]
  have hw_eq : w.labelList = (canonicalTour x).rotate 1 := labelList_bStarToDyck x
  have hstart := canonicalTour_startsWithArc x
  have hArc_ne : Digraph.tourArcs (canonicalTour x) ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, Digraph.length_tourArcs, hcan_len]; omega
  rw [Digraph.startsWithArc_iff, List.head?_eq_some_head hArc_ne, List.head_eq_getElem_zero,
    tourArcs_getElem_eq (canonicalTour x) (by omega)] at hstart
  obtain ⟨h0, h1⟩ := Prod.mk.inj (Option.some.inj hstart)
  rw [List.getElem_of_eq hw_eq (by rw [labelList_length]; omega),
    List.getElem_of_eq hw_eq (by rw [labelList_length]; omega)]
  simp only [List.getElem_rotate, hcan_len, zero_add,
    show 2 * n - 1 + 1 = 2 * n by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega : 1 < 2 * n)]
  exact Prod.ext h0
    (by simpa [Nat.mod_eq_of_lt (by omega : 1 < (canonicalTour x).length)] using h1)

/-- **Theorem (`main.tex` line 469)**: explicit bijection between `B_n^*` and valid labeled Dyck
words over `Fin n` for `2 ≤ n`. -/
noncomputable def equivBStarLabeledDyckWord {n : ℕ} (hn : 2 ≤ n) :
    BStar n ≃ LabeledDyckWord (Fin n) where
  toFun := bStarToDyck
  invFun := dyckToBStar hn
  left_inv := dyckToBStar_bStarToDyck hn
  right_inv := bStarToDyck_dyckToBStar hn

@[simp]
theorem equivBStarLabeledDyckWord_apply {n : ℕ} (hn : 2 ≤ n) (x : BStar n) :
    equivBStarLabeledDyckWord hn x = bStarToDyck x := by rfl

@[simp]
theorem equivBStarLabeledDyckWord_symm_apply {n : ℕ} (hn : 2 ≤ n)
    (w : LabeledDyckWord (Fin n)) :
    (equivBStarLabeledDyckWord hn).symm w = dyckToBStar hn w := by rfl

/-- **Second combinatorial proof of Theorem 1 (`th:main`, `main.tex` line 467)**:
`2 * |A_n| = (n - 1)! * C_n` for `2 ≤ n`. -/
theorem two_mul_card_A_eq_of_parentheses {n : ℕ} (hn : 2 ≤ n) :
    2 * Fintype.card (A n) = (n - 1).factorial * catalan n := by
  have h3 : n * (2 * Fintype.card (A n)) = n * ((n - 1).factorial * catalan n) := by
    calc n * (2 * Fintype.card (A n))
      _ = 2 * n * Fintype.card (A n) := by ring
      _ = Fintype.card (BStar n) := by rw [card_BStar, card_B_eq_card_A]
      _ = n.factorial * catalan n := by
        rw [Fintype.card_congr (equivBStarLabeledDyckWord hn),
          LabeledDyckWord.card_labeledDyckWord, Fintype.card_fin]
      _ = n * ((n - 1).factorial * catalan n) := by rw [← Nat.mul_factorial_pred (by omega)]; ring
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) h3

/-- Natural-number division form of Theorem 1 via the parentheses bijection for `2 ≤ n`. -/
theorem card_A_eq_div_two_of_parentheses {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card (A n) = ((n - 1).factorial * catalan n) / 2 := by
  rw [← two_mul_card_A_eq_of_parentheses hn]; omega

/-- Rational-valued form `|A_n| = (1 / 2) * (n - 1)! * C_n` via the parentheses bijection for
`2 ≤ n`. -/
theorem card_A_cast_rat_eq_of_parentheses {n : ℕ} (hn : 2 ≤ n) :
    (Fintype.card (A n) : ℚ) = (1 / 2 : ℚ) * ((n - 1).factorial : ℚ) * (catalan n : ℚ) := by
  have hq : (2 * Fintype.card (A n) : ℚ) = ((n - 1).factorial * catalan n : ℚ) := by
    exact_mod_cast two_mul_card_A_eq_of_parentheses hn
  linarith

end EquivalenceAndMainTheorem

/-! ### Section 3.6: Example `fig:par_example` (`main.tex` line 494) -/

section ParExample

/-- Explicit digraph on `Fin 3` from `fig:par_example` (labels `{1, 2, 3}` shifted to
`{0, 1, 2}`), with arcs `1 → 0`, `0 → 0`, `0 → 1`, `1 → 2`, `2 → 2`, `2 → 1`. -/
def parExampleDigraph : Digraph (Fin 3) where
  Adj u v := (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 0) ∨ (u = 0 ∧ v = 1) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 2) ∨ (u = 2 ∧ v = 1)

/-- Definitional unfolding of `parExampleDigraph`. -/
theorem parExampleDigraph_def :
    parExampleDigraph = ⟨fun u v ↦ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 0) ∨ (u = 0 ∧ v = 1) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 2) ∨ (u = 2 ∧ v = 1)⟩ := by rfl

/-- Adjacency characterization in `parExampleDigraph`. -/
@[simp, grind =]
theorem parExampleDigraph_adj (u v : Fin 3) :
    parExampleDigraph.Adj u v ↔ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 0) ∨ (u = 0 ∧ v = 1) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by rfl

private def parExampleDyckWord : LabeledDyckWord (Fin 3) where
  toList :=
    [(DyckStep.U, 0), (DyckStep.D, 0), (DyckStep.U, 1),
      (DyckStep.U, 2), (DyckStep.D, 2), (DyckStep.D, 1)]
  nodup := by decide
  mem_toList s a := by cases s <;> fin_cases a <;> decide
  open_before_close := by decide
  not_interlaced i₁ j₁ i₂ j₂ a b h₁₂ h₂₃ h₃₄ hu₁ hu₂ hd₁ hd₂ := by
    have h5 : j₂.1 < 6 := by simp
    have ha1 : i₁.1 < j₁.1 := h₁₂; have ha2 : j₁.1 < i₂.1 := h₂₃; have ha3 : i₂.1 < j₂.1 := h₃₄
    fin_cases i₁ <;> try (exfalso; simp at hu₁; done)
    · have : 0 = a := by simpa using hu₁
      subst this; have : i₂.1 = 1 := by fin_cases i₂ <;> simp_all
      omega
    · have : 1 = a := by simpa using hu₁
      subst this; have : i₂.1 = 5 := by fin_cases i₂ <;> simp_all
      omega
    · dsimp at ha1; omega

private lemma parExampleDyckWord_labelList :
    parExampleDyckWord.labelList = [0, 0, 1, 2, 2, 1] := by
  rw [LabeledDyckWord.labelList_def]; decide

private lemma parExampleDigraph_eq_dyckDigraph :
    parExampleDigraph = dyckDigraph parExampleDyckWord := by
  ext u v
  rw [parExampleDigraph_adj, dyckDigraph_adj, parExampleDyckWord_labelList, Digraph.tourArcs_def]
  fin_cases u <;> fin_cases v <;> decide

/-- Witness `parExampleBStar : BStar 3` from `fig:par_example` (`main.tex` line 494) with
identified arc `1 → 0` (shifted from `2 → 1`). -/
def parExampleBStar : BStar 3 :=
  ⟨⟨parExampleDigraph,
      parExampleDigraph_eq_dyckDigraph ▸ dyckDigraph_hasUniqueEulerianTour (by decide) _,
      fun v ↦ ⟨parExampleDigraph_eq_dyckDigraph ▸ dyckDigraph_inDegree_eq_two (by decide) _ v,
        parExampleDigraph_eq_dyckDigraph ▸ dyckDigraph_outDegree_eq_two (by decide) _ v⟩⟩,
    ⟨(1, 0), by simp⟩⟩

/-- **Example `fig:par_example` (`main.tex` line 494)**: applying `bStarToDyck` to
`parExampleBStar` produces `(_1)_1(_2(_3)_3)_2` (on `Fin 3`). -/
theorem toList_bStarToDyck_parExampleBStar :
    (bStarToDyck parExampleBStar).toList =
      [(DyckStep.U, 0), (DyckStep.D, 0), (DyckStep.U, 1),
        (DyckStep.U, 2), (DyckStep.D, 2), (DyckStep.D, 1)] := by
  have hEq : parExampleBStar = dyckToBStar (by decide) parExampleDyckWord := by
    refine bStar_ext parExampleDigraph_eq_dyckDigraph ?_
    change ((1, 0) : Fin 3 × Fin 3) =
      (parExampleDyckWord.labelList[2 * 3 - 1]'(by simp),
        parExampleDyckWord.labelList[0]'(by simp))
    exact Prod.ext
      (Eq.symm ((List.getElem_of_eq parExampleDyckWord_labelList (by simp)).trans (by decide)))
      (Eq.symm ((List.getElem_of_eq parExampleDyckWord_labelList (by simp)).trans (by decide)))
  rw [hEq, bStarToDyck_dyckToBStar]; rfl

end ParExample

end Papers.arxiv_2104_10734

end
