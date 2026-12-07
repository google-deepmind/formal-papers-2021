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

public import PaperLib.Combinatorics.Digraph.BestTheorem
public import Mathlib.Data.List.Cycle
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases

/-!
# Section 1: Unique-Tour Eulerian Digraphs, Small Cases, BEST Corollary, and Cycle-Path Lemma

This module formalizes Section 1 of Grisales, Labelle, Posada, and Dimitrov,
*Digraphs with exactly one Eulerian tour* (`arXiv:2104.10734v3`, `main.tex` lines 63–256), using
canonical carriers and theorems from `PaperLib.Combinatorics.Digraph.BestTheorem` and
`Mathlib.Data.List.Cycle` under standard Lean axioms:

1. **The class `A n` and small-`n` boundaries (`th:main`, `fig:A3`)**:
   `A n` of loopless unique-Eulerian-tour digraphs (called *Eulerian digraphs* in Definition 2) on
   `Fin n`, emptiness at `n = 0` (`card_A_zero`) and `n = 1` (`card_A_one`) together with the
   explicit `n = 1` counterexample `two_mul_card_A_one_ne` to the unguarded `th:main` formula,
   the five digraphs `wedgeTwoCycles` / `directedCycle 3` / `(directedCycle 3).reverse` on
   `Fin 3`, and `card_A_three : |A_3| = 5`.
2. **BEST theorem and Corollary 1 (`th:BEST`, `corr:BEST`)**:
   `best_theorem`, `isLoopless_and_hasUniqueEulerianTour_iff_BEST`, and `mem_A_iff_BEST`.
3. **Simple oriented cycles, Lemma 1 (`lemma:1`), and Corollary 2 (`corr:lem1`)**:
   `IsSimpleCycle` and `CycleHasArc` on `Cycle V`, arc/path/cycle surgery helpers,
   `outDegree_eq_card_cycles_of_unique_path`, `lemma_1`, `corr_lem1`, and downstream cycle APIs.
-/

public section

namespace Papers.arxiv_2104_10734

/-! ### Section 1.1: The Class `A_n`, Small-`n` Edge Cases, and `|A_3| = 5` -/

section ClassAn

/-- The type `A_n` of loopless unique-Eulerian-tour digraphs (no isolated vertices, unique
Eulerian tour up to cyclic shift; called *Eulerian digraphs* in Definition 2) on `Fin n`. -/
@[expose] def A (n : ℕ) : Type :=
  { D : Digraph (Fin n) // D.IsLoopless ∧ D.HasUniqueEulerianTour }

/-- Definitional unfolding of `A n`. -/
theorem A_def (n : ℕ) :
    A n = { D : Digraph (Fin n) // D.IsLoopless ∧ D.HasUniqueEulerianTour } := rfl

/-- Extract looplessness from an element of `A n`. -/
theorem A.isLoopless {n : ℕ} (D : A n) : D.1.IsLoopless := D.2.1

/-- Extract the unique-Eulerian-tour property from an element of `A n`. -/
theorem A.hasUniqueEulerianTour {n : ℕ} (D : A n) : D.1.HasUniqueEulerianTour := D.2.2

noncomputable instance instDecidableEqA (n : ℕ) : DecidableEq (A n) :=
  fun a b ↦ Classical.propDecidable (a = b)

noncomputable instance instFintypeA (n : ℕ) : Fintype (A n) := by
  classical
  have hfin : Finite (Digraph (Fin n)) :=
    Finite.of_injective Digraph.arcSet (Function.LeftInverse.injective Digraph.ofArcSet_arcSet)
  exact @Fintype.ofFinite _ (@Subtype.finite _ hfin _)

/-- `A 0` is empty because every Eulerian tour is nonempty. -/
instance instIsEmptyAZero : IsEmpty (A 0) :=
  ⟨fun ⟨_, _, hE⟩ ↦ by
    obtain ⟨_, a, ha, _⟩ := Digraph.hasUniqueEulerianTour_iff_def.mp hE
    exact Fin.elim0 (a.head (Digraph.isEulerianTour_iff.mp ha).1)⟩

/-- `|A_0| = 0`. -/
theorem card_A_zero : Fintype.card (A 0) = 0 :=
  Fintype.card_eq_zero

/-- `A 1` is empty because an active vertex in `Fin 1` would require a self-loop. -/
instance instIsEmptyAOne : IsEmpty (A 1) :=
  ⟨fun ⟨_, hloop, hE⟩ ↦ by
    obtain ⟨w, hw | hw⟩ := hE.isActive 0 <;> exact hloop 0 (Fin.eq_zero w ▸ hw)⟩

/-- `|A_1| = 0`. -/
theorem card_A_one : Fintype.card (A 1) = 0 :=
  Fintype.card_eq_zero

/-- Explicit `n = 1` boundary disproof: `2 * |A_1| = 0 ≠ 1 = (1 - 1)! * C_1`, showing `th:main`
requires `2 ≤ n`. -/
theorem two_mul_card_A_one_ne : 2 * Fintype.card (A 1) ≠ (1 - 1).factorial * catalan 1 := by
  simp

/-- The wedge of two directed `2`-cycles meeting at center vertex `c : Fin 3`. -/
def wedgeTwoCycles (c : Fin 3) : Digraph (Fin 3) where
  Adj u w := u ≠ w ∧ (u = c ∨ w = c)

/-- Definitional unfolding of `wedgeTwoCycles`. -/
theorem wedgeTwoCycles_def (c : Fin 3) :
    wedgeTwoCycles c = ⟨fun u w ↦ u ≠ w ∧ (u = c ∨ w = c)⟩ := by rfl

/-- Adjacency characterization in `wedgeTwoCycles c`. -/
@[simp, grind =]
theorem wedgeTwoCycles_adj (c u w : Fin 3) :
    (wedgeTwoCycles c).Adj u w ↔ u ≠ w ∧ (u = c ∨ w = c) := .rfl

private theorem iso_hasUniqueEulerianTour {V W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (hD : D.HasUniqueEulerianTour) : E.HasUniqueEulerianTour := by
  have htour : ∀ {a : List V}, D.IsEulerianTour a → E.IsEulerianTour (a.map φ) := by
    intro a ha
    rw [Digraph.isEulerianTour_iff] at ha ⊢
    have hmap_arc : Digraph.tourArcs (a.map φ) =
        (Digraph.tourArcs a).map (Prod.map φ φ) := by
      simp only [Digraph.tourArcs_def, ← List.map_rotate]
      exact List.zip_map
    refine ⟨by simpa using ha.1, ?_, fun u w ↦ ?_⟩
    · rw [hmap_arc]
      exact ha.2.1.map (φ.injective.prodMap φ.injective)
    · obtain ⟨x, rfl⟩ := φ.surjective u
      obtain ⟨y, rfl⟩ := φ.surjective w
      rw [hmap_arc, List.mem_map]
      refine ⟨?_, fun hxy ↦ ⟨(x, y), (ha.2.2 x y).mpr (φ.map_rel_iff.mp hxy), rfl⟩⟩
      rintro ⟨⟨x', y'⟩, hm, hEq⟩
      obtain ⟨hx, hy⟩ := Prod.mk.inj hEq
      rw [← φ.injective hx, ← φ.injective hy]
      exact φ.map_rel_iff.mpr ((ha.2.2 x' y').mp hm)
  have htour_inv : ∀ {b : List W}, E.IsEulerianTour b → D.IsEulerianTour (b.map φ.symm) := by
    intro b hb
    rw [Digraph.isEulerianTour_iff] at hb ⊢
    have hmap_arc : Digraph.tourArcs (b.map φ.symm) =
        (Digraph.tourArcs b).map (Prod.map φ.symm φ.symm) := by
      simp only [Digraph.tourArcs_def, ← List.map_rotate]
      exact List.zip_map
    refine ⟨by simpa using hb.1, ?_, fun u w ↦ ?_⟩
    · rw [hmap_arc]
      exact hb.2.1.map (φ.symm.injective.prodMap φ.symm.injective)
    · rw [hmap_arc, List.mem_map]
      refine ⟨?_, fun huw ↦
        ⟨(φ u, φ w), (hb.2.2 (φ u) (φ w)).mpr (φ.map_rel_iff.mpr huw), by simp⟩⟩
      rintro ⟨⟨x', y'⟩, hm, hEq⟩
      obtain ⟨hx, hy⟩ := Prod.mk.inj hEq
      have hx' : x' = φ u := by rw [← hx]; simp
      have hy' : y' = φ w := by rw [← hy]; simp
      rw [hx', hy'] at hm
      exact φ.map_rel_iff.mp ((hb.2.2 (φ u) (φ w)).mp hm)
  obtain ⟨_, a, ha, huniq⟩ := Digraph.hasUniqueEulerianTour_iff_def.mp hD
  rw [Digraph.hasUniqueEulerianTour_iff_def]
  refine ⟨fun w ↦ by simpa using (φ.isActive_iff).mpr (hD.isActive (φ.symm w)),
    a.map φ, htour ha, fun b hb ↦ ?_⟩
  have hrot : b.map φ.symm ~r a := huniq (b.map φ.symm) (htour_inv hb)
  have hrot' : (b.map φ.symm).map φ ~r a.map φ := hrot.map φ
  simpa [List.map_map] using hrot'

/-- `directedCycle 3` belongs to `A 3` (`fig:A3`). -/
theorem directedCycle_three_mem_A :
    (Digraph.directedCycle 3).IsLoopless ∧ (Digraph.directedCycle 3).HasUniqueEulerianTour :=
  ⟨Digraph.isLoopless_directedCycle (by decide),
    Digraph.hasUniqueEulerianTour_directedCycle_fin3⟩

/-- `(directedCycle 3).reverse` belongs to `A 3` (`fig:A3`). -/
theorem reverse_directedCycle_three_mem_A :
    (Digraph.directedCycle 3).reverse.IsLoopless ∧
      (Digraph.directedCycle 3).reverse.HasUniqueEulerianTour := by
  let φ : (Digraph.directedCycle 3).Iso (Digraph.directedCycle 3).reverse :=
    ⟨Equiv.neg (Fin 3), fun {a b} ↦ by
      rw [Digraph.reverse_adj, Digraph.directedCycle_adj, Digraph.directedCycle_adj]
      rcases a with ⟨a, ha⟩
      rcases b with ⟨b, hb⟩
      simp only [Equiv.neg_apply, Fin.val_neg, Fin.ext_iff, Fin.val_zero]
      interval_cases a <;> interval_cases b <;> decide⟩
  exact ⟨Digraph.isLoopless_reverse_iff.mpr directedCycle_three_mem_A.1,
    iso_hasUniqueEulerianTour φ directedCycle_three_mem_A.2⟩

private theorem wedgeTwoCycles_zero_hasUniqueEulerianTour :
    (wedgeTwoCycles 0).HasUniqueEulerianTour := by
  classical
  rw [Digraph.hasUniqueEulerianTour_iff_def]
  refine ⟨fun v ↦ ?_, [0, 1, 0, 2], ?_, fun b hb ↦ ?_⟩
  · fin_cases v
    · exact Digraph.IsActive.of_adj_left (by simp : (wedgeTwoCycles 0).Adj 0 1)
    · exact Digraph.IsActive.of_adj_left (by simp : (wedgeTwoCycles 0).Adj 1 0)
    · exact Digraph.IsActive.of_adj_left (by simp : (wedgeTwoCycles 0).Adj 2 0)
  · rw [Digraph.isEulerianTour_iff]
    refine ⟨by decide, by rw [Digraph.tourArcs_def]; decide, fun u w ↦ ?_⟩
    fin_cases u <;> fin_cases w <;> simp [Digraph.tourArcs_def]
  · obtain ⟨b', ⟨hb'_rot, hb'_start⟩, -⟩ :=
      hb.existsUnique_isRotated_startsWithArc (by simp : (wedgeTwoCycles 0).Adj 0 1)
    have hb' : (wedgeTwoCycles 0).IsEulerianTour b' := hb.of_isRotated hb'_rot
    have harc : (wedgeTwoCycles 0).arcCount = 4 := by
      rw [Digraph.arcCount_eq_card_filter]
      have hset : (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦
          (wedgeTwoCycles 0).Adj p.1 p.2) = {(0, 1), (1, 0), (0, 2), (2, 0)} := by
        ext ⟨u, w⟩; fin_cases u <;> fin_cases w <;> simp
      rw [hset]; decide
    have hlen : b'.length = 4 := hb'.length_eq_arcCount.trans harc
    rcases hb'_eq : b' with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | ⟨_, _⟩⟩⟩⟩⟩ <;>
      simp [hb'_eq] at hlen
    have h01 : (x₀, x₁) = (0, 1) :=
      Option.some.inj (by simpa [hb'_eq, Digraph.startsWithArc_iff, Digraph.tourArcs_def] using
        hb'_start)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h01
    have h1x₂ : (wedgeTwoCycles 0).Adj 1 x₂ :=
      ((Digraph.isEulerianTour_iff.mp hb').2.2 1 x₂).mp (by simp [hb'_eq, Digraph.tourArcs_def])
    have hx₂ : x₂ = 0 := by fin_cases x₂ <;> simp_all
    subst hx₂
    have h02 : (0, 2) ∈ Digraph.tourArcs b' :=
      ((Digraph.isEulerianTour_iff.mp hb').2.2 0 2).mpr (by simp)
    rw [hb'_eq] at h02
    have hx₃ : x₃ = 2 := by
      fin_cases x₃ <;> simp_all [Digraph.tourArcs_def]
    subst hx₃
    rw [← hb'_eq]
    exact hb'_rot.symm

/-- Each `wedgeTwoCycles c` (`c : Fin 3`) belongs to `A 3` (`fig:A3`). -/
theorem wedgeTwoCycles_mem_A (c : Fin 3) :
    (wedgeTwoCycles c).IsLoopless ∧ (wedgeTwoCycles c).HasUniqueEulerianTour := by
  have hloop : (wedgeTwoCycles c).IsLoopless := fun v hv ↦ hv.1 rfl
  let φ : (wedgeTwoCycles 0).Iso (wedgeTwoCycles c) :=
    ⟨Equiv.swap 0 c, fun {a b} ↦ by
      have hswap : ∀ x : Fin 3, Equiv.swap (0 : Fin 3) c x = c ↔ x = 0 := fun x ↦ by
        rw [← Equiv.eq_symm_apply, Equiv.symm_swap, Equiv.swap_apply_right]
      rw [wedgeTwoCycles_adj, wedgeTwoCycles_adj, (Equiv.swap (0 : Fin 3) c).injective.ne_iff,
        hswap a, hswap b]⟩
  exact ⟨hloop, iso_hasUniqueEulerianTour φ wedgeTwoCycles_zero_hasUniqueEulerianTour⟩

private lemma forall_adj_of_outDegree_two {D : Digraph (Fin 3)} (hloop : D.IsLoopless)
    {v : Fin 3} (hv : D.outDegree v = 2) {w : Fin 3} (hwv : w ≠ v) : D.Adj v w := by
  classical
  let S : Finset (Fin 3) := Finset.univ.filter fun x ↦ D.Adj v x
  let T : Finset (Fin 3) := Finset.univ.erase v
  have hST : S ⊆ T := fun x hx ↦ Finset.mem_erase.mpr
    ⟨fun hxv ↦ hloop v (hxv ▸ (Finset.mem_filter.mp hx).2), Finset.mem_univ x⟩
  have hS : S.card = 2 := by rw [← D.outDegree_eq_card_filter]; exact hv
  have hT : T.card = 2 := by simp [T]
  have hEq : S = T := Finset.eq_of_subset_of_card_le hST (by omega)
  have hwT : w ∈ T := Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ w⟩
  rw [← hEq] at hwT
  exact (Finset.mem_filter.mp hwT).2

private lemma forall_adj_of_inDegree_two {D : Digraph (Fin 3)} (hloop : D.IsLoopless)
    {v : Fin 3} (hv : D.inDegree v = 2) {u : Fin 3} (huv : u ≠ v) : D.Adj u v :=
  forall_adj_of_outDegree_two (Digraph.isLoopless_reverse_iff.mpr hloop)
    (by simpa using hv) huv

private lemma eq_of_outDegree_eq_one {D : Digraph (Fin 3)} {v w₁ w₂ : Fin 3}
    (hv : D.outDegree v = 1) (h₁ : D.Adj v w₁) (h₂ : D.Adj v w₂) : w₁ = w₂ := by
  classical
  by_contra hne
  have hsub : ({w₁, w₂} : Finset (Fin 3)) ⊆ Finset.univ.filter fun x ↦ D.Adj v x := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
  have hcard : 2 ≤ (Finset.univ.filter fun x ↦ D.Adj v x).card := by
    simpa [Finset.card_pair hne] using Finset.card_le_card hsub
  rw [← D.outDegree_eq_card_filter, hv] at hcard
  omega

private lemma eq_of_inDegree_eq_one {D : Digraph (Fin 3)} {u₁ u₂ v : Fin 3}
    (hv : D.inDegree v = 1) (h₁ : D.Adj u₁ v) (h₂ : D.Adj u₂ v) : u₁ = u₂ :=
  eq_of_outDegree_eq_one (D := D.reverse) (by simpa using hv) h₁ h₂

/-- Every loopless unique-Eulerian-tour digraph on `Fin 3` is one of the five digraphs of
`fig:A3`. -/
theorem eq_five_of_mem_A_three {D : Digraph (Fin 3)}
    (hD : D.IsLoopless ∧ D.HasUniqueEulerianTour) :
    D = Digraph.directedCycle 3 ∨ D = (Digraph.directedCycle 3).reverse ∨
      ∃ c : Fin 3, D = wedgeTwoCycles c := by
  have hloop := hD.1
  have hE := hD.2
  have hbal : D.IsBalanced := hE.isBalanced
  have hdeg : ∀ v : Fin 3, D.outDegree v = 1 ∨ D.outDegree v = 2 :=
    fun v ↦ hE.outDegree_eq_one_or_two v
  have hnot_top : D ≠ (⊤ : Digraph (Fin 3)).loopless :=
    fun h ↦ Digraph.not_hasUniqueEulerianTour_loopless_top_fin3 (h ▸ hE)
  by_cases hex2 : ∃ v : Fin 3, D.outDegree v = 2
  · obtain ⟨v, hv2⟩ := hex2
    have hvin2 : D.inDegree v = 2 := (hbal v).trans hv2
    have hno_other2 : ∀ u : Fin 3, u ≠ v → D.outDegree u = 1 := by
      intro u huv
      rcases hdeg u with hu1 | hu2
      · exact hu1
      · exfalso
        have hw : ∃ w : Fin 3, w ≠ v ∧ w ≠ u := by
          fin_cases v <;> fin_cases u
          · exact absurd rfl huv
          · exact ⟨2, by decide, by decide⟩
          · exact ⟨1, by decide, by decide⟩
          · exact ⟨2, by decide, by decide⟩
          · exact absurd rfl huv
          · exact ⟨0, by decide, by decide⟩
          · exact ⟨1, by decide, by decide⟩
          · exact ⟨0, by decide, by decide⟩
          · exact absurd rfl huv
        obtain ⟨w, hwv, hwu⟩ := hw
        have hvw : D.Adj v w := forall_adj_of_outDegree_two hloop hv2 hwv
        have huw : D.Adj u w := forall_adj_of_outDegree_two hloop hu2 hwu
        have hinw : D.inDegree w = 2 := by
          classical
          have hsub : ({v, u} : Finset (Fin 3)) ⊆ Finset.univ.filter fun x ↦ D.Adj x w := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
          have hcard : 2 ≤ D.inDegree w := by
            rw [D.inDegree_eq_card_filter]
            simpa [Finset.card_pair huv.symm] using Finset.card_le_card hsub
          have houtw := hdeg w
          rw [← hbal w] at houtw
          omega
        have hw2 : D.outDegree w = 2 := (hbal w).symm.trans hinw
        have hall2 : ∀ x : Fin 3, D.outDegree x = 2 := by
          intro x
          fin_cases x <;> fin_cases v <;> fin_cases u <;> fin_cases w <;> simp_all
        apply hnot_top
        ext a b
        rw [Digraph.loopless_adj]
        refine ⟨fun hab ↦ ⟨trivial, hloop.ne_of_adj hab⟩,
          fun ⟨_, hne⟩ ↦ forall_adj_of_outDegree_two hloop (hall2 a) hne.symm⟩
    refine .inr (.inr ⟨v, ?_⟩)
    ext x y
    rw [wedgeTwoCycles_adj]
    constructor
    · intro hxy
      refine ⟨hloop.ne_of_adj hxy, ?_⟩
      by_cases hxv : x = v
      · exact .inl hxv
      · exact .inr (eq_of_outDegree_eq_one (hno_other2 x hxv) hxy
          (forall_adj_of_inDegree_two hloop hvin2 hxv))
    · rintro ⟨hne, rfl | rfl⟩
      · exact forall_adj_of_outDegree_two hloop hv2 hne.symm
      · exact forall_adj_of_inDegree_two hloop hvin2 hne
  · push Not at hex2
    have hall1 : ∀ v : Fin 3, D.outDegree v = 1 :=
      fun v ↦ (hdeg v).resolve_right (hex2 v)
    have hin1 : ∀ v : Fin 3, D.inDegree v = 1 :=
      fun v ↦ (hbal v).trans (hall1 v)
    obtain ⟨w, h0w⟩ := Digraph.outDegree_pos_iff.mp (by rw [hall1 0]; decide)
    fin_cases w
    · exact absurd h0w (hloop 0)
    · have h12 : D.Adj 1 2 := by
        obtain ⟨z, h1z⟩ := Digraph.outDegree_pos_iff.mp (by rw [hall1 1]; decide)
        fin_cases z
        · obtain ⟨y, h2y⟩ := Digraph.outDegree_pos_iff.mp (by rw [hall1 2]; decide)
          fin_cases y
          · have : (2 : Fin 3) = 1 := eq_of_inDegree_eq_one (hin1 0) h2y h1z
            exact absurd this (by decide)
          · have : (2 : Fin 3) = 0 := eq_of_inDegree_eq_one (hin1 1) h2y h0w
            exact absurd this (by decide)
          · exact absurd h2y (hloop 2)
        · exact absurd h1z (hloop 1)
        · exact h1z
      have h20 : D.Adj 2 0 := by
        obtain ⟨y, h2y⟩ := Digraph.outDegree_pos_iff.mp (by rw [hall1 2]; decide)
        fin_cases y
        · exact h2y
        · have : (2 : Fin 3) = 0 := eq_of_inDegree_eq_one (hin1 1) h2y h0w
          exact absurd this (by decide)
        · exact absurd h2y (hloop 2)
      refine .inl ?_
      ext u v
      rw [Digraph.directedCycle_adj]
      fin_cases u <;> fin_cases v
      · exact iff_of_false (hloop 0) (by decide)
      · exact iff_of_true h0w (by decide)
      · exact iff_of_false (fun h ↦ absurd (eq_of_outDegree_eq_one (hall1 0) h h0w) (by decide))
          (by decide)
      · exact iff_of_false (fun h ↦ absurd (eq_of_outDegree_eq_one (hall1 1) h h12) (by decide))
          (by decide)
      · exact iff_of_false (hloop 1) (by decide)
      · exact iff_of_true h12 (by decide)
      · exact iff_of_true h20 (by decide)
      · exact iff_of_false (fun h ↦ absurd (eq_of_outDegree_eq_one (hall1 2) h h20) (by decide))
          (by decide)
      · exact iff_of_false (hloop 2) (by decide)
    · have h21 : D.Adj 2 1 := by
        obtain ⟨z, h2z⟩ := Digraph.outDegree_pos_iff.mp (by rw [hall1 2]; decide)
        fin_cases z
        · obtain ⟨y, h1y⟩ := Digraph.outDegree_pos_iff.mp (by rw [hall1 1]; decide)
          fin_cases y
          · have : (1 : Fin 3) = 2 := eq_of_inDegree_eq_one (hin1 0) h1y h2z
            exact absurd this (by decide)
          · exact absurd h1y (hloop 1)
          · have : (1 : Fin 3) = 0 := eq_of_inDegree_eq_one (hin1 2) h1y h0w
            exact absurd this (by decide)
        · exact h2z
        · exact absurd h2z (hloop 2)
      have h10 : D.Adj 1 0 := by
        obtain ⟨y, h1y⟩ := Digraph.outDegree_pos_iff.mp (by rw [hall1 1]; decide)
        fin_cases y
        · exact h1y
        · exact absurd h1y (hloop 1)
        · have : (1 : Fin 3) = 0 := eq_of_inDegree_eq_one (hin1 2) h1y h0w
          exact absurd this (by decide)
      refine .inr (.inl ?_)
      ext u v
      rw [Digraph.reverse_adj, Digraph.directedCycle_adj]
      fin_cases u <;> fin_cases v
      · exact iff_of_false (hloop 0) (by decide)
      · exact iff_of_false (fun h ↦ absurd (eq_of_outDegree_eq_one (hall1 0) h h0w) (by decide))
          (by decide)
      · exact iff_of_true h0w (by decide)
      · exact iff_of_true h10 (by decide)
      · exact iff_of_false (hloop 1) (by decide)
      · exact iff_of_false (fun h ↦ absurd (eq_of_outDegree_eq_one (hall1 1) h h10) (by decide))
          (by decide)
      · exact iff_of_false (fun h ↦ absurd (eq_of_outDegree_eq_one (hall1 2) h h21) (by decide))
          (by decide)
      · exact iff_of_true h21 (by decide)
      · exact iff_of_false (hloop 2) (by decide)

/-- Characterization of the elements of `A 3`: the two directed `3`-cycles and the three wedges
of two `2`-cycles (`fig:A3`). -/
theorem mem_A_three_iff {D : Digraph (Fin 3)} :
    (D.IsLoopless ∧ D.HasUniqueEulerianTour) ↔
      D = Digraph.directedCycle 3 ∨ D = (Digraph.directedCycle 3).reverse ∨
        ∃ c : Fin 3, D = wedgeTwoCycles c := by
  refine ⟨eq_five_of_mem_A_three, ?_⟩
  rintro (rfl | rfl | ⟨c, rfl⟩)
  · exact directedCycle_three_mem_A
  · exact reverse_directedCycle_three_mem_A
  · exact wedgeTwoCycles_mem_A c

/-- `|A_3| = 5` (`main.tex` line 85, `fig:A3`). -/
theorem card_A_three : Fintype.card (A 3) = 5 := by
  let fiveA3 : Fin 5 → A 3
    | 0 => ⟨Digraph.directedCycle 3, directedCycle_three_mem_A⟩
    | 1 => ⟨(Digraph.directedCycle 3).reverse, reverse_directedCycle_three_mem_A⟩
    | 2 => ⟨wedgeTwoCycles 0, wedgeTwoCycles_mem_A 0⟩
    | 3 => ⟨wedgeTwoCycles 1, wedgeTwoCycles_mem_A 1⟩
    | 4 => ⟨wedgeTwoCycles 2, wedgeTwoCycles_mem_A 2⟩
  have hinj : Function.Injective fiveA3 := by
    intro i j hEq
    have hadj : ∀ u w : Fin 3, (fiveA3 i).1.Adj u w ↔ (fiveA3 j).1.Adj u w := by
      rw [hEq]; intro _ _; exact .rfl
    have h01 := hadj 0 1
    have h02 := hadj 0 2
    have h10 := hadj 1 0
    have h12 := hadj 1 2
    have h20 := hadj 2 0
    have h21 := hadj 2 1
    fin_cases i <;> fin_cases j <;>
      simp [fiveA3, Digraph.directedCycle_adj] at h01 h02 h10 h12 h20 h21 <;> rfl
  have hsurj : Function.Surjective fiveA3 := by
    rintro ⟨D, hD⟩
    rcases eq_five_of_mem_A_three hD with rfl | rfl | ⟨c, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · fin_cases c
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
  rw [← Fintype.card_fin 5]
  exact Fintype.card_congr (Equiv.ofBijective fiveA3 ⟨hinj, hsurj⟩).symm

end ClassAn

/-! ### Section 1.2: BEST Theorem and Corollary 1 (`th:BEST`, `corr:BEST`) -/

section BestCorollary

/-- **Theorem (`th:BEST`)**: On a finite connected balanced digraph `D` with an arc `(v, w)`,
`ε(D, v, w) = τ(D, v) * ∏ u, (outdeg(u) - 1)!`. -/
theorem best_theorem {V : Type*} [Fintype V] {D : Digraph V}
    (hconn : D.toSimpleGraphInclusive.Connected) (hbal : D.IsBalanced) {v w : V}
    (he : D.Adj v w) :
    D.eulerianTourCountFrom v w =
      D.spanningInArborescenceCount v * ∏ u : V, (D.outDegree u - 1).factorial :=
  Digraph.eulerianTourCountFrom_eq_spanningInArborescenceCount_mul_prod hconn hbal he

/-- General **Corollary 1 (`corr:BEST`)**: a finite nonempty loopless digraph has a unique
Eulerian tour if and only if every vertex has a unique spanning in-arborescence and outdegree `1`
or `2`. -/
theorem isLoopless_and_hasUniqueEulerianTour_iff_BEST {V : Type*} [Fintype V] [Nonempty V]
    {D : Digraph V} :
    (D.IsLoopless ∧ D.HasUniqueEulerianTour) ↔
      D.IsLoopless ∧ (∀ v : V, D.spanningInArborescenceCount v = 1) ∧
        (∀ v : V, D.outDegree v = 1 ∨ D.outDegree v = 2) := by
  rw [Digraph.hasUniqueEulerianTour_iff]

/-- **Corollary 1 (`corr:BEST`)** for `A n` (`1 ≤ n`): `D ∈ A_n` if and only if `D` is loopless,
has `τ(D, v) = 1` for every vertex `v`, and has `outdeg(v) ∈ {1, 2}` for every vertex `v`. -/
theorem mem_A_iff_BEST {n : ℕ} (hn : 1 ≤ n) {D : Digraph (Fin n)} :
    (D.IsLoopless ∧ D.HasUniqueEulerianTour) ↔
      D.IsLoopless ∧ (∀ v : Fin n, D.spanningInArborescenceCount v = 1) ∧
        (∀ v : Fin n, D.outDegree v = 1 ∨ D.outDegree v = 2) := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  exact isLoopless_and_hasUniqueEulerianTour_iff_BEST

end BestCorollary

/-! ### Section 1.3: Simple Oriented Cycles, Lemma 1 (`lemma:1`), and Corollary 2 (`corr:lem1`) -/

section CycleAndLemma1

/-- A cyclic vertex sequence `c : Cycle V` is a simple oriented cycle in `D` if its
representative lists are directed cycles (`Digraph.IsDirectedCycle`). -/
def IsSimpleCycle {V : Type*} (D : Digraph V) (c : Cycle V) : Prop :=
  Quotient.liftOn c D.IsDirectedCycle
    fun _ _ h ↦ propext ⟨fun hC ↦ hC.of_isRotated h, fun hC ↦ hC.of_isRotated h.symm⟩

/-- Coercing a list `C` to `Cycle V` yields a simple cycle in `D` iff `D.IsDirectedCycle C`. -/
@[simp, grind =]
theorem isSimpleCycle_coe {V : Type*} {D : Digraph V} {C : List V} :
    IsSimpleCycle D (C : Cycle V) ↔ D.IsDirectedCycle C := .rfl

/-- `c` is a simple oriented cycle in `D` if and only if some representative list `C` of `c` is a
directed cycle in `D`. -/
theorem isSimpleCycle_iff_exists {V : Type*} {D : Digraph V} {c : Cycle V} :
    IsSimpleCycle D c ↔ ∃ C : List V, (C : Cycle V) = c ∧ D.IsDirectedCycle C := by
  induction c using Quotient.inductionOn' with
  | _ C =>
    rw [Cycle.mk''_eq_coe, isSimpleCycle_coe]
    refine ⟨fun hC ↦ ⟨C, rfl, hC⟩, fun ⟨C', hEq, hC'⟩ ↦ ?_⟩
    exact hC'.of_isRotated (Cycle.coe_eq_coe.mp hEq)

/-- Every simple oriented cycle is duplicate-free. -/
theorem IsSimpleCycle.nodup {V : Type*} {D : Digraph V} {c : Cycle V}
    (hc : IsSimpleCycle D c) : c.Nodup := by
  induction c using Quotient.inductionOn' with
  | _ C =>
    rw [Cycle.mk''_eq_coe] at hc ⊢
    exact Cycle.nodup_coe_iff.mpr (Digraph.IsDirectedCycle.nodup (isSimpleCycle_coe.mp hc))

/-- Every simple oriented cycle is nonempty (`c ≠ Cycle.nil`). -/
theorem IsSimpleCycle.ne_nil {V : Type*} {D : Digraph V} {c : Cycle V}
    (hc : IsSimpleCycle D c) : c ≠ Cycle.nil := by
  induction c using Quotient.inductionOn' with
  | _ C =>
    rw [Cycle.mk''_eq_coe] at hc ⊢
    intro h
    exact (Digraph.IsDirectedCycle.ne_nil (isSimpleCycle_coe.mp hc)) ((Cycle.coe_eq_nil C).mp h)

/-- Every simple oriented cycle in a loopless digraph has length at least `2`. -/
theorem IsSimpleCycle.two_le_length_of_isLoopless {V : Type*} {D : Digraph V} {c : Cycle V}
    (hc : IsSimpleCycle D c) (hloop : D.IsLoopless) : 2 ≤ c.length := by
  induction c using Quotient.inductionOn' with
  | _ C =>
    rw [Cycle.mk''_eq_coe] at hc ⊢
    exact (Digraph.IsDirectedCycle.two_le_length_of_isLoopless (isSimpleCycle_coe.mp hc) hloop)

/-- Simple oriented cycles are preserved under spanning subdigraph inclusion. -/
theorem IsSimpleCycle.mono {V : Type*} {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {c : Cycle V}
    (hc : IsSimpleCycle D₁ c) : IsSimpleCycle D₂ c := by
  induction c using Quotient.inductionOn' with
  | _ C =>
    rw [Cycle.mk''_eq_coe] at hc ⊢
    exact isSimpleCycle_coe.mpr ((Digraph.IsDirectedCycle.mono hle (isSimpleCycle_coe.mp hc)))

/-- Predicate stating that the oriented cycle `c : Cycle V` traverses the directed arc `(u, w)`. -/
def CycleHasArc {V : Type*} (c : Cycle V) (u w : V) : Prop :=
  Quotient.liftOn c (fun C ↦ (u, w) ∈ Digraph.tourArcs C)
    fun C₁ C₂ h ↦ propext <| by
      obtain ⟨k, rfl⟩ := h
      rw [Digraph.tourArcs_rotate, List.mem_rotate]

/-- A coerced list cycle `(C : Cycle V)` has arc `(u, w)` iff `(u, w) ∈ Digraph.tourArcs C`. -/
@[simp, grind =]
theorem cycleHasArc_coe {V : Type*} {C : List V} {u w : V} :
    CycleHasArc (C : Cycle V) u w ↔ (u, w) ∈ Digraph.tourArcs C := .rfl

/-- Characterization of `CycleHasArc` via representative lists. -/
theorem cycleHasArc_iff_exists {V : Type*} {c : Cycle V} {u w : V} :
    CycleHasArc c u w ↔ ∃ C : List V, (C : Cycle V) = c ∧ (u, w) ∈ Digraph.tourArcs C := by
  induction c using Quotient.inductionOn' with
  | _ C =>
    rw [Cycle.mk''_eq_coe, cycleHasArc_coe]
    refine ⟨fun h ↦ ⟨C, rfl, h⟩, fun ⟨C', hEq, h⟩ ↦ ?_⟩
    obtain ⟨k, hk⟩ := Cycle.coe_eq_coe.mp hEq
    rw [← hk, Digraph.tourArcs_rotate, List.mem_rotate]
    exact h

/-- If `CycleHasArc c u w`, then `u ∈ c`. -/
theorem CycleHasArc.mem_left {V : Type*} {c : Cycle V} {u w : V}
    (h : CycleHasArc c u w) : u ∈ c := by
  induction c using Quotient.inductionOn' with
  | _ C =>
    rw [Cycle.mk''_eq_coe] at h ⊢
    exact Digraph.mem_of_mem_tourArcs_fst (cycleHasArc_coe.mp h)

/-- If `CycleHasArc c u w`, then `w ∈ c`. -/
theorem CycleHasArc.mem_right {V : Type*} {c : Cycle V} {u w : V}
    (h : CycleHasArc c u w) : w ∈ c := by
  induction c using Quotient.inductionOn' with
  | _ C =>
    rw [Cycle.mk''_eq_coe] at h ⊢
    exact Digraph.mem_of_mem_tourArcs_snd (cycleHasArc_coe.mp h)

/-- Every arc of a simple cycle `c` in `D` is an arc of `D`. -/
theorem CycleHasArc.adj {V : Type*} {D : Digraph V} {c : Cycle V} (hc : IsSimpleCycle D c)
    {u w : V} (h : CycleHasArc c u w) : D.Adj u w := by
  induction c using Quotient.inductionOn' with
  | _ C =>
    rw [Cycle.mk''_eq_coe, isSimpleCycle_coe] at hc
    rw [Cycle.mk''_eq_coe, cycleHasArc_coe] at h
    obtain ⟨i, hi, rfl, rfl⟩ := Digraph.mem_tourArcs_iff_exists_idx.mp h
    by_cases hlast : i + 1 < C.length
    · have hget : C[(i + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) =
          C[i + 1]'hlast := by
        congr 1; exact Nat.mod_eq_of_lt hlast
      rw [hget]
      exact List.isChain_iff_getElem.mp hc.isChain i hlast
    · have hi_last : i = C.length - 1 := by omega
      have hmod0 : (i + 1) % C.length = 0 := by
        rw [show i + 1 = C.length by omega, Nat.mod_self]
      have hlast_eq : C[i]'hi = C.getLast hc.ne_nil := by
        rw [List.getLast_eq_getElem]; congr 1
      have hhead_eq : C[(i + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) =
          C.head hc.ne_nil := by
        rw [List.head_eq_getElem_zero]; congr 1
      rw [hlast_eq, hhead_eq]
      exact hc.adj_getLast_head

/-- Endpoints of an arc in a simple cycle of a loopless digraph are distinct. -/
theorem CycleHasArc.ne_of_isLoopless {V : Type*} {D : Digraph V} {c : Cycle V}
    (hc : IsSimpleCycle D c) (hloop : D.IsLoopless) {u w : V} (h : CycleHasArc c u w) :
    u ≠ w :=
  hloop.ne_of_adj (h.adj hc)

/-- A vertex `u` has at most one successor along a simple oriented cycle `c`. -/
theorem IsSimpleCycle.eq_of_cycleHasArc_left {V : Type*} {D : Digraph V} {c : Cycle V}
    (hc : IsSimpleCycle D c) {u w₁ w₂ : V}
    (h₁ : CycleHasArc c u w₁) (h₂ : CycleHasArc c u w₂) : w₁ = w₂ := by
  induction c using Quotient.inductionOn' with
  | _ C =>
    rw [Cycle.mk''_eq_coe, isSimpleCycle_coe] at hc
    rw [Cycle.mk''_eq_coe, cycleHasArc_coe] at h₁ h₂
    obtain ⟨i₁, hi₁, hu₁, rfl⟩ := Digraph.mem_tourArcs_iff_exists_idx.mp h₁
    obtain ⟨i₂, hi₂, hu₂, rfl⟩ := Digraph.mem_tourArcs_iff_exists_idx.mp h₂
    have hidx : (⟨i₁, hi₁⟩ : Fin C.length) = ⟨i₂, hi₂⟩ :=
      (List.nodup_iff_injective_getElem.mp hc.nodup) (hu₁.trans hu₂.symm)
    obtain rfl := Fin.mk.inj hidx
    rfl

/-- A vertex `v` has at most one predecessor along a simple oriented cycle `c`. -/
theorem IsSimpleCycle.eq_of_cycleHasArc_right {V : Type*} {D : Digraph V} {c : Cycle V}
    (hc : IsSimpleCycle D c) {u₁ u₂ v : V}
    (h₁ : CycleHasArc c u₁ v) (h₂ : CycleHasArc c u₂ v) : u₁ = u₂ := by
  induction c using Quotient.inductionOn' with
  | _ C =>
    rw [Cycle.mk''_eq_coe, isSimpleCycle_coe] at hc
    rw [Cycle.mk''_eq_coe, cycleHasArc_coe] at h₁ h₂
    obtain ⟨i₁, hi₁, rfl, hv₁⟩ := Digraph.mem_tourArcs_iff_exists_idx.mp h₁
    obtain ⟨i₂, hi₂, rfl, hv₂⟩ := Digraph.mem_tourArcs_iff_exists_idx.mp h₂
    have hidx : (⟨(i₁ + 1) % C.length, Nat.mod_lt _ (Nat.zero_lt_of_lt hi₁)⟩ : Fin C.length) =
        ⟨(i₂ + 1) % C.length, Nat.mod_lt _ (Nat.zero_lt_of_lt hi₂)⟩ :=
      (List.nodup_iff_injective_getElem.mp hc.nodup) (hv₁.trans hv₂.symm)
    have hmod := Fin.mk.inj hidx
    have hi_eq : i₁ = i₂ := by
      by_cases h1 : i₁ + 1 < C.length <;> by_cases h2 : i₂ + 1 < C.length
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
      · have h2e : i₂ + 1 = C.length := by omega
        rw [Nat.mod_eq_of_lt h1, h2e, Nat.mod_self] at hmod; omega
      · have h1e : i₁ + 1 = C.length := by omega
        rw [h1e, Nat.mod_self, Nat.mod_eq_of_lt h2] at hmod; omega
      · omega
    subst hi_eq
    rfl

/-- Every vertex belonging to a simple oriented cycle `c` has an outgoing arc in `c`. -/
theorem IsSimpleCycle.exists_cycleHasArc_of_mem {V : Type*} {D : Digraph V} {c : Cycle V}
    (_hc : IsSimpleCycle D c) {v : V} (hv : v ∈ c) : ∃ w : V, CycleHasArc c v w := by
  induction c using Quotient.inductionOn' with
  | _ C =>
    rw [Cycle.mk''_eq_coe] at hv ⊢
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (Cycle.mem_coe_iff.mp hv)
    refine ⟨C[(i + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)), ?_⟩
    exact cycleHasArc_coe.mpr (Digraph.mem_tourArcs_iff_exists_idx.mpr ⟨i, hi, rfl, rfl⟩)

/-- Every vertex belonging to a simple oriented cycle `c` has an incoming arc in `c`. -/
theorem IsSimpleCycle.exists_cycleHasArc_left_of_mem {V : Type*} {D : Digraph V} {c : Cycle V}
    (_hc : IsSimpleCycle D c) {v : V} (hv : v ∈ c) : ∃ u : V, CycleHasArc c u v := by
  induction c using Quotient.inductionOn' with
  | _ C =>
    rw [Cycle.mk''_eq_coe] at hv ⊢
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (Cycle.mem_coe_iff.mp hv)
    let j := if i = 0 then C.length - 1 else i - 1
    have hj : j < C.length := by dsimp [j]; split_ifs <;> omega
    have hjmod : (j + 1) % C.length = i := by
      dsimp [j]; split_ifs with hi0
      · subst hi0; rw [show C.length - 1 + 1 = C.length by omega, Nat.mod_self]
      · rw [show i - 1 + 1 = i by omega]; exact Nat.mod_eq_of_lt hi
    refine ⟨C[j]'hj, cycleHasArc_coe.mpr (Digraph.mem_tourArcs_iff_exists_idx.mpr ⟨j, hj, rfl, ?_⟩)⟩
    congr 1

/-- Opening a simple oriented cycle `c` at an arc `(u, v)` yields a simple directed path `P`
from `v` to `u` whose cyclic equivalence class is `c`. -/
theorem IsSimpleCycle.directedPathFromTo_of_cycleHasArc {V : Type*} {D : Digraph V} {c : Cycle V}
    (hc : IsSimpleCycle D c) {u v : V} (huv : CycleHasArc c u v) :
    ∃ P : List V, D.IsDirectedPathFromTo P v u ∧ (P : Cycle V) = c := by
  induction c using Quotient.inductionOn' with
  | _ C =>
    rw [Cycle.mk''_eq_coe, isSimpleCycle_coe] at hc
    rw [Cycle.mk''_eq_coe, cycleHasArc_coe] at huv
    obtain ⟨i, hi, hu, hv⟩ := Digraph.mem_tourArcs_iff_exists_idx.mp huv
    let k : ℕ := (i + 1) % C.length
    have hk : k < C.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hi)
    let P : List V := C.rotate k
    have hPcyc : D.IsDirectedCycle P := hc.rotate k
    have hPne : P ≠ [] := hPcyc.ne_nil
    have hPlen : P.length = C.length := List.length_rotate C k
    have hPpos : 0 < P.length := List.length_pos_iff.mpr hPne
    have hPhead : P.head? = some v := by
      rw [List.head?_eq_some_head hPne, List.head_eq_getElem_zero]
      simp only [P, List.getElem_rotate]
      have hidx : (0 + k) % C.length = k := by rw [zero_add, Nat.mod_eq_of_lt hk]
      have hget : C[(0 + k) % C.length]'(Nat.mod_lt _ (by omega)) = C[k]'hk := by congr 1
      rw [hget]
      exact congrArg some hv
    have hPlast : P.getLast? = some u := by
      rw [List.getLast?_eq_some_getLast hPne, List.getLast_eq_getElem]
      simp only [P, hPlen, List.getElem_rotate]
      have hidx : (C.length - 1 + k) % C.length = i := by
        dsimp [k]
        rw [Nat.add_mod_mod, show C.length - 1 + (i + 1) = C.length + i by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt hi]
      have hget : C[(C.length - 1 + k) % C.length]'(Nat.mod_lt _ (by omega)) = C[i]'hi := by
        congr 1
      rw [hget]
      exact congrArg some hu
    exact ⟨P, ⟨hPcyc.isDirectedPath, hPhead, hPlast⟩,
      (Cycle.coe_eq_coe.mpr ⟨k, rfl⟩).symm⟩

/-- Closing a simple directed path `P` from `w` to `v` via an arc `(v, w)` produces a simple
oriented cycle `(P : Cycle V)` containing the arc `(v, w)` and both vertices `v` and `w`. -/
theorem isSimpleCycle_of_isDirectedPathFromTo_of_adj {V : Type*} {D : Digraph V} {P : List V}
    {v w : V} (hP : D.IsDirectedPathFromTo P w v) (hvw : D.Adj v w) :
    IsSimpleCycle D (P : Cycle V) ∧ CycleHasArc (P : Cycle V) v w ∧
      v ∈ (P : Cycle V) ∧ w ∈ (P : Cycle V) := by
  have hne : P ≠ [] := hP.1.ne_nil
  have hhead : P.head hne = w :=
    Option.some.inj ((List.head?_eq_some_head hne).symm.trans hP.2.1)
  have hlast : P.getLast hne = v :=
    Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hP.2.2)
  have hcyc : D.IsDirectedCycle P := ⟨hne, hP.1.nodup, hP.1.isChain, hlast ▸ hhead ▸ hvw⟩
  have hpos : 0 < P.length := hP.1.length_pos
  have harc : CycleHasArc (P : Cycle V) v w := by
    rw [cycleHasArc_coe, Digraph.mem_tourArcs_iff_exists_idx]
    refine ⟨P.length - 1, Nat.sub_lt hpos Nat.one_pos, ?_, ?_⟩
    · rw [← List.getLast_eq_getElem hne]; exact hlast
    · have hmod : (P.length - 1 + 1) % P.length = 0 := by
        rw [show P.length - 1 + 1 = P.length by omega, Nat.mod_self]
      rw [show P[(P.length - 1 + 1) % P.length]'(Nat.mod_lt _ hpos) = P[0]'hpos by congr 1,
        ← List.head_eq_getElem_zero hne]
      exact hhead
  exact ⟨isSimpleCycle_coe.mpr hcyc, harc, harc.mem_left, harc.mem_right⟩

/-- Under global uniqueness of simple directed paths, no two simple oriented cycles share an arc. -/
theorem eq_of_cycleHasArc_of_unique_path {V : Type*} {D : Digraph V}
    (hpath : ∀ u v : V, ∃! P : List V, D.IsDirectedPathFromTo P u v)
    {c₁ c₂ : Cycle V} (hc₁ : IsSimpleCycle D c₁) (hc₂ : IsSimpleCycle D c₂)
    {u v : V} (h₁ : CycleHasArc c₁ u v) (h₂ : CycleHasArc c₂ u v) : c₁ = c₂ := by
  obtain ⟨P₁, hP₁, hEq₁⟩ := hc₁.directedPathFromTo_of_cycleHasArc h₁
  obtain ⟨P₂, hP₂, hEq₂⟩ := hc₂.directedPathFromTo_of_cycleHasArc h₂
  rw [← hEq₁, ← hEq₂, (hpath v u).unique hP₁ hP₂]

/-- Under global uniqueness of simple directed paths, every arc `(v, w)` of `D` lies in a unique
simple oriented cycle of `D`. -/
theorem existsUnique_isSimpleCycle_of_adj_of_unique_path {V : Type*} {D : Digraph V}
    (hpath : ∀ u v : V, ∃! P : List V, D.IsDirectedPathFromTo P u v)
    {v w : V} (hvw : D.Adj v w) :
    ∃! c : Cycle V, IsSimpleCycle D c ∧ CycleHasArc c v w := by
  obtain ⟨P, hP, -⟩ := hpath w v
  have hspec := isSimpleCycle_of_isDirectedPathFromTo_of_adj hP hvw
  refine ⟨(P : Cycle V), ⟨hspec.1, hspec.2.1⟩, fun c' ⟨hc', harc'⟩ ↦ ?_⟩
  exact eq_of_cycleHasArc_of_unique_path hpath hc' hspec.1 harc' hspec.2.1

/-- Under global uniqueness of simple directed paths, the out-neighborhood of `v` is in bijection
with the simple oriented cycles of `D` passing through `v`. -/
noncomputable def outNeighborEquivSimpleCycle {V : Type*} {D : Digraph V}
    (hpath : ∀ u v : V, ∃! P : List V, D.IsDirectedPathFromTo P u v) (v : V) :
    D.outNeighborSet v ≃ { c : Cycle V // IsSimpleCycle D c ∧ v ∈ c } := by
  classical
  let toFun : D.outNeighborSet v → { c : Cycle V // IsSimpleCycle D c ∧ v ∈ c } := fun w ↦
    let h := isSimpleCycle_of_isDirectedPathFromTo_of_adj (hpath w.1 v).choose_spec.1 w.2
    ⟨((hpath w.1 v).choose : Cycle V), h.1, h.2.2.1⟩
  have hbij : Function.Bijective toFun := by
    refine ⟨fun w₁ w₂ hEq ↦ Subtype.ext ?_, fun ⟨c, hc, hvc⟩ ↦ ?_⟩
    · have hc₁ := isSimpleCycle_of_isDirectedPathFromTo_of_adj
        (hpath w₁.1 v).choose_spec.1 w₁.2
      have hc₂ := isSimpleCycle_of_isDirectedPathFromTo_of_adj
        (hpath w₂.1 v).choose_spec.1 w₂.2
      have hcEq : ((hpath w₁.1 v).choose : Cycle V) = ((hpath w₂.1 v).choose : Cycle V) :=
        congrArg Subtype.val hEq
      exact hc₁.1.eq_of_cycleHasArc_left hc₁.2.1 (hcEq ▸ hc₂.2.1)
    · obtain ⟨w, hcw⟩ := hc.exists_cycleHasArc_of_mem hvc
      have hvw : D.Adj v w := hcw.adj hc
      refine ⟨⟨w, hvw⟩, Subtype.ext ?_⟩
      have hspec := isSimpleCycle_of_isDirectedPathFromTo_of_adj (hpath w v).choose_spec.1 hvw
      exact eq_of_cycleHasArc_of_unique_path hpath hspec.1 hc hspec.2.1 hcw
  exact Equiv.ofBijective toFun hbij

/-- Under global uniqueness of simple directed paths, the outdegree of every vertex `v` equals the
number of simple oriented cycles passing through `v`. -/
theorem outDegree_eq_card_cycles_of_unique_path {V : Type*} [Fintype V] {D : Digraph V}
    (hpath : ∀ u v : V, ∃! P : List V, D.IsDirectedPathFromTo P u v) (v : V) :
    Nat.card { c : Cycle V // IsSimpleCycle D c ∧ v ∈ c } = D.outDegree v := by
  rw [← Nat.card_congr (outNeighborEquivSimpleCycle hpath v), Nat.card_coe_set_eq,
    ← D.outDegree_eq_ncard]

/-- General **Lemma 1 (`lemma:1`)** on any finite nonempty vertex type `V`: a loopless digraph `D`
has a unique Eulerian tour if and only if there is a unique simple directed path between every
pair of vertices and every vertex belongs to `1` or `2` simple oriented cycles. -/
theorem isLoopless_and_hasUniqueEulerianTour_iff_unique_path_and_cycles {V : Type*} [Finite V]
    [Nonempty V] {D : Digraph V} :
    (D.IsLoopless ∧ D.HasUniqueEulerianTour) ↔
      D.IsLoopless ∧
        (∀ u v : V, ∃! P : List V, D.IsDirectedPathFromTo P u v) ∧
        (∀ v : V,
          Nat.card { c : Cycle V // IsSimpleCycle D c ∧ v ∈ c } = 1 ∨
          Nat.card { c : Cycle V // IsSimpleCycle D c ∧ v ∈ c } = 2) := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [isLoopless_and_hasUniqueEulerianTour_iff_BEST]
  constructor
  · rintro ⟨hloop, harb, hdeg⟩
    have hDloop : D.loopless = D := Digraph.isLoopless_iff_loopless_eq.mp hloop
    have hpath : ∀ u v : V, ∃! P : List V, D.IsDirectedPathFromTo P u v := by
      simpa [hDloop] using (Digraph.forall_spanningInArborescenceCount_eq_one_iff_unique_path D).mp
        harb
    refine ⟨hloop, hpath, fun v ↦ ?_⟩
    rw [outDegree_eq_card_cycles_of_unique_path hpath v]
    exact hdeg v
  · rintro ⟨hloop, hpath, hcyc⟩
    have hDloop : D.loopless = D := Digraph.isLoopless_iff_loopless_eq.mp hloop
    have harb : ∀ v : V, D.spanningInArborescenceCount v = 1 :=
      (Digraph.forall_spanningInArborescenceCount_eq_one_iff_unique_path D).mpr (by
        simpa [hDloop] using hpath)
    refine ⟨hloop, harb, fun v ↦ ?_⟩
    rw [← outDegree_eq_card_cycles_of_unique_path hpath v]
    exact hcyc v

/-- **Lemma 1 (`lemma:1`, `main.tex` lines 186–248)**: for `1 ≤ n`, a digraph `D` on `Fin n` lies
in `A_n` if and only if `D` is loopless, there exists a unique simple oriented path between any
two vertices of `D`, and every vertex of `D` belongs to `1` or `2` simple oriented cycles. -/
theorem lemma_1 {n : ℕ} (hn : 1 ≤ n) {D : Digraph (Fin n)} :
    (D.IsLoopless ∧ D.HasUniqueEulerianTour) ↔
      D.IsLoopless ∧
        (∀ u v : Fin n, ∃! P : List (Fin n), D.IsDirectedPathFromTo P u v) ∧
        (∀ v : Fin n,
          Nat.card { c : Cycle (Fin n) // IsSimpleCycle D c ∧ v ∈ c } = 1 ∨
          Nat.card { c : Cycle (Fin n) // IsSimpleCycle D c ∧ v ∈ c } = 2) := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  exact isLoopless_and_hasUniqueEulerianTour_iff_unique_path_and_cycles

/-- **Corollary 2 (`corr:lem1`, `main.tex` lines 249–255)**: if `D ∈ A_n`, then no two distinct
simple oriented cycles of `D` share a directed arc. -/
theorem corr_lem1 {n : ℕ} {D : Digraph (Fin n)}
    (hD : D.IsLoopless ∧ D.HasUniqueEulerianTour)
    {c₁ c₂ : Cycle (Fin n)} (hc₁ : IsSimpleCycle D c₁) (hc₂ : IsSimpleCycle D c₂)
    {u v : Fin n} (h₁ : CycleHasArc c₁ u v) (h₂ : CycleHasArc c₂ u v) : c₁ = c₂ := by
  let _ : Nonempty (Fin n) := ⟨u⟩
  have hpath := (isLoopless_and_hasUniqueEulerianTour_iff_unique_path_and_cycles.mp hD).2.1
  exact eq_of_cycleHasArc_of_unique_path hpath hc₁ hc₂ h₁ h₂

/-- For any `D ∈ A_n`, every vertex `v` admits unique simple directed paths to all vertices `w`. -/
theorem A.unique_directedPath {n : ℕ} (D : A n) (u v : Fin n) :
    ∃! P : List (Fin n), D.1.IsDirectedPathFromTo P u v := by
  let _ : Nonempty (Fin n) := ⟨u⟩
  exact (isLoopless_and_hasUniqueEulerianTour_iff_unique_path_and_cycles.mp D.2).2.1 u v

/-- For any `D ∈ A_n`, every directed arc `(u, v)` belongs to a unique simple oriented cycle. -/
theorem existsUnique_isSimpleCycle_of_cycleHasArc {n : ℕ} {D : Digraph (Fin n)}
    (hD : D.IsLoopless ∧ D.HasUniqueEulerianTour) {u v : Fin n} (huv : D.Adj u v) :
    ∃! c : Cycle (Fin n), IsSimpleCycle D c ∧ CycleHasArc c u v := by
  let _ : Nonempty (Fin n) := ⟨u⟩
  have hpath := (isLoopless_and_hasUniqueEulerianTour_iff_unique_path_and_cycles.mp hD).2.1
  exact existsUnique_isSimpleCycle_of_adj_of_unique_path hpath huv

/-- For any `D ∈ A_n` and every vertex `v`, the outdegree of `v` equals the number of simple
oriented cycles passing through `v`. -/
theorem outDegree_eq_card_cycles {n : ℕ} {D : Digraph (Fin n)}
    (hD : D.IsLoopless ∧ D.HasUniqueEulerianTour) (v : Fin n) :
    D.outDegree v = Nat.card { c : Cycle (Fin n) // IsSimpleCycle D c ∧ v ∈ c } := by
  let _ : Nonempty (Fin n) := ⟨v⟩
  have hpath := (isLoopless_and_hasUniqueEulerianTour_iff_unique_path_and_cycles.mp hD).2.1
  exact (outDegree_eq_card_cycles_of_unique_path hpath v).symm

end CycleAndLemma1

end Papers.arxiv_2104_10734

end
