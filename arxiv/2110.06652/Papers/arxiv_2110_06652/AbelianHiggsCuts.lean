module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Descombes, Boris Pioline, "On the
   existence of scaling multi-centered black holes", arXiv:2110.06652 (v3),
   https://arxiv.org/abs/2110.06652, DOI: https://doi.org/10.1007/s00023-022-01185-x. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_06652.HiggsSelfStability
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Abelian Weak-Cut Bounds and the Sharp `(4, 3, 3)` Cyclic Quiver Witness

This module formalizes the Higgs-branch weak-cut cardinality bound for self-stable Abelian
representations and the sharp `(4, 3, 3)` cyclic quiver witness from Section 3.2 and Appendix A.5
of Pierre Descombes and Boris Pioline, *On the existence of scaling multi-centered black holes*
(`arXiv:2110.06652v3`). All definitions and theorems in this module are verified under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2110_06652.weakCut_card_bound_of_abelian_selfStable`,
  `Papers.arxiv_2110_06652.weakCut_card_le_compl_sub_card_add_one`: Proposition 3.2
  (Proposition A.10, Section 3.2 and Appendix A.5).
* `Papers.arxiv_2110_06652.Cyclic433`, `Papers.arxiv_2110_06652.Cyclic433.isCut_cut01`,
  `Papers.arxiv_2110_06652.exists_generic_selfStable_cyclic433`: sharp `(4, 3, 3)` cyclic quiver
  saturating the weak-cut bound with an explicit generic potential and self-stable Abelian witness.

## Source correspondence

* Section 3.2, Appendix A.5 (Proposition A.10)

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_06652

open Quiver Topology Filter
open scoped BigOperators Topology

universe u v

/-! ### 1. Weak-Cut Cardinality Bound for Abelian Self-Stable Representations
(Proposition 3.2 / Proposition A.10, Section 3.2 and Appendix A.5) -/

section AbelianWeakCutBound

private def subGraphOfArrows {V : Type u} [Quiver.{v} V] (E : Set (Total V)) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ a ∈ E, (a.left = x ∧ a.right = y) ∨ (a.left = y ∧ a.right = x)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨a, ha, hor⟩ := h.2; ⟨a, ha, hor.symm⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private theorem reachable_subGraphOfArrows_of_path {V : Type u} [Quiver.{v} V]
    {E : Set (Total V)} {x y : V} (p : Path x y) (hp : ∀ e ∈ p.toTotalList, e ∈ E) :
    (subGraphOfArrows E).Reachable x y := by
  induction p with
  | nil => exact .rfl
  | @cons w z q e ih =>
    have hq := ih fun a ha ↦ hp a (by rw [Path.toTotalList_cons]; exact List.mem_append_left _ ha)
    by_cases hwz : w = z
    · subst hwz; exact hq
    · have heE : (⟨w, z, e⟩ : Total V) ∈ E := hp ⟨w, z, e⟩ (by rw [Path.toTotalList_cons]; simp)
      exact hq.trans (SimpleGraph.Adj.reachable ⟨hwz, ⟨⟨w, z, e⟩, heE, Or.inl ⟨rfl, rfl⟩⟩⟩)

private theorem sum_path_diff_complex {V : Type u} [Quiver.{v} V] (u : V → ℂ) {x y : V}
    (p : Path x y) :
    (p.toTotalList.map fun e : Total V ↦ u e.right - u e.left).sum = u y - u x := by
  induction p with
  | nil => simp
  | cons q e ih =>
    rw [Path.toTotalList_cons, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ih]; ring

private theorem potentialDeriv_filter_apply {V : Type u} [Quiver.{v} V] [DecidableEq V]
    [∀ a b : V, DecidableEq (a ⟶ b)] [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]
    (ν : SimpleCycle V → ℂ) (C : Finset (SimpleCycle V)) (a : Total V)
    (φ : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1)) :
    potentialDeriv (fun w ↦ if w ∈ C then ν w else 0) a φ 1 0 =
      ∑ w ∈ C, ν w * cycleDeriv w a φ 1 0 := by
  change (∑ w : SimpleCycle V, (if w ∈ C then ν w else 0) • cycleDeriv w a φ) 1 0 = _
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [← Finset.sum_subset (Finset.subset_univ C) fun w _ hw ↦ by simp [hw]]
  exact Finset.sum_congr rfl fun w hw ↦ by simp [hw]

private theorem existsUnique_inter_of_card_one {α : Type*} [DecidableEq α] {s t : Finset α}
    (h : (s ∩ t).card = 1) : ∃ b, b ∈ s ∧ b ∈ t ∧ s ∩ t = {b} := by
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h
  have hmem := Finset.mem_inter.mp (hb ▸ Finset.mem_singleton_self b)
  exact ⟨b, hmem.1, hmem.2, hb⟩

/-- If a finite quiver `V` with a generic potential `ν ∈ genericPotentialSet V` admits a King
self-stable Abelian representation `φ` solving `IsPotentialSolution ν φ`, then every weak cut
`I : Finset (Total V)` satisfies `2 * I.card + Fintype.card V ≤ Fintype.card (Total V) + 1`. -/
theorem weakCut_card_bound_of_abelian_selfStable {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] {ν : SimpleCycle V → ℂ} (hν : ν ∈ genericPotentialSet V)
    {φ : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1)} (hpot : IsPotentialSolution ν φ)
    (hstab : TauCeti.IsKingStable (selfStabilityZeta V (fun _ ↦ 1)) φ.toQuiverRep)
    {I : Finset (Total V)} (hI : IsWeakCut I) :
    2 * I.card + Fintype.card V ≤ Fintype.card (Total V) + 1 := by
  classical
  obtain ⟨⟨hneV, hconn_act⟩, x, hx_spec, hx_bd⟩ := exists_circulation_of_isKingStable_abelian hstab
  let J : Finset (Total V) := Finset.univ.filter fun a ↦ φ a.left a.right a.hom = 0
  let E₀ : Finset (Total V) := Finset.univ \ (J ∪ I)
  let G₀ : SimpleGraph V := subGraphOfArrows (E₀ : Set (Total V))
  let K : Finset (Total V) := (I \ J).filter fun a ↦ G₀.Reachable a.left a.right
  have hJK_disj : Disjoint J K := Finset.disjoint_left.mpr fun a haJ haK ↦
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp haK).1).2 haJ
  let E' : Finset (Total V) := Finset.univ \ (J ∪ K)
  let G' : SimpleGraph V := subGraphOfArrows (E' : Set (Total V))
  have hG0_le_G' : G₀ ≤ G' := fun u v ⟨hne, a, ha, hor⟩ ↦ ⟨hne, a, Finset.mem_sdiff.mpr
    ⟨Finset.mem_univ a, fun hJK ↦ (Finset.mem_sdiff.mp ha).2 (Finset.mem_union.mpr
      ((Finset.mem_union.mp hJK).imp_right fun haK ↦
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp haK).1).1))⟩, hor⟩
  have hG'_conn : G'.Connected := by
    refine ⟨fun u v ↦ ?_⟩; obtain ⟨w⟩ := hconn_act.preconnected ⟨u⟩ ⟨v⟩
    have hwalk : ∀ {q₁ q₂ : ActiveVertex φ},
        (TauCeti.Quiver.underlyingGraph (ActiveVertex φ)).Walk q₁ q₂ →
          G'.Reachable q₁.val q₂.val := by
      intro q₁ q₂ w; induction w with
      | nil => exact .rfl
      | @cons p q r hadj _ ih =>
        rw [TauCeti.Quiver.underlyingGraph_adj] at hadj
        have hne_pq : p.val ≠ q.val := fun h ↦ hadj.1 (ActiveVertex.ext h)
        have hadj_or : ∀ (a : Total V), φ a.left a.right a.hom ≠ 0 →
            ((a.left = p.val ∧ a.right = q.val) ∨ (a.left = q.val ∧ a.right = p.val)) →
            G'.Reachable p.val q.val := fun a hne hor ↦ by
          have ha_notJ : a ∉ J := fun hJ ↦ hne (Finset.mem_filter.mp hJ).2
          by_cases haK : a ∈ K
          · have hr' : G'.Reachable a.left a.right := ((Finset.mem_filter.mp haK).2).mono hG0_le_G'
            rcases hor with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> rw [← hl, ← hr] <;> [exact hr'; exact hr'.symm]
          · exact SimpleGraph.Adj.reachable ⟨hne_pq, a, Finset.mem_sdiff.mpr
              ⟨Finset.mem_univ a, by simp [ha_notJ, haK]⟩, hor⟩
        exact (hadj.2.elim (fun ⟨⟨e, hne⟩⟩ ↦ hadj_or ⟨p.val, q.val, e⟩ hne (Or.inl ⟨rfl, rfl⟩))
          (fun ⟨⟨e, hne⟩⟩ ↦ hadj_or ⟨q.val, p.val, e⟩ hne (Or.inr ⟨rfl, rfl⟩))).trans ih
    exact hwalk w
  let ψ : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1) := fun i j e ↦
    if (⟨i, j, e⟩ : Total V) ∈ K then 0 else φ i j e
  have hψ_zero_iff : ∀ a : Total V, ψ a.left a.right a.hom = 0 ↔ a ∈ J ∪ K := fun a ↦ by
    dsimp only [ψ]; by_cases haK : a ∈ K <;> simp [haK, J]
  let ψVal : Total V → ℂ := fun a ↦ ψ a.left a.right a.hom 1 0
  have hψVal_ne : ∀ e : E', ψVal e.1 ≠ 0 := fun e h0 ↦
    (Finset.mem_sdiff.mp e.2).2 ((hψ_zero_iff e.1).mp ((abelianArrow_eq_zero_iff _).mpr h0))
  let WI : Finset (SimpleCycle V) := cutSupportedCycles I
  let Cstar : Finset (SimpleCycle V) := WI.filter fun w ↦ (w.arrows ∩ (J ∪ K)).card = 1
  let L : Finset (Total V) := (J ∪ K).filter fun a ↦ ∃ w ∈ Cstar, a ∈ w.arrows
  let μStar : SimpleCycle V → ℂ := fun w ↦ if w ∈ Cstar then ν w else 0
  have hsplit_reach : ∀ {w : SimpleCycle V} {a b : Total V} (ha : a ∈ w.arrows),
      b ∈ w.arrows.erase a → (∀ e ∈ (w.arrows.erase a).erase b, e ∈ E₀) →
      G₀.Reachable a.right b.left ∧ G₀.Reachable b.right a.left := by
    intro w a b ha hb hE0
    obtain ⟨p₁, p₂, hp_eq⟩ := exists_path_split_of_mem_toTotalList
      ((mem_toTotalList_complPath_iff w ha b).mpr
        ⟨Finset.mem_of_mem_erase hb, Finset.ne_of_mem_erase hb⟩)
    have hnd := nodup_toTotalList_complPath w ha
    rw [hp_eq, Path.toTotalList_comp, Path.toTotalList_comp, Path.toTotalList_toPath,
      List.singleton_append] at hnd
    have hnd1 := List.nodup_append.mp hnd; have hnd2 := List.nodup_cons.mp hnd1.2.1
    refine ⟨reachable_subGraphOfArrows_of_path p₁ fun e he ↦ ?_,
      reachable_subGraphOfArrows_of_path p₂ fun e he ↦ ?_⟩
    · have ⟨hew, hnea⟩ := (mem_toTotalList_complPath_iff w ha e).mp
        (by rw [hp_eq, Path.toTotalList_comp]; exact List.mem_append_left _ he)
      exact hE0 e (Finset.mem_erase.mpr ⟨fun h ↦ hnd1.2.2 e he b List.mem_cons_self h,
        Finset.mem_erase.mpr ⟨hnea, hew⟩⟩)
    · have ⟨hew, hnea⟩ := (mem_toTotalList_complPath_iff w ha e).mp (by
        rw [hp_eq, Path.toTotalList_comp, Path.toTotalList_comp, Path.toTotalList_toPath]
        exact List.mem_append_right _ (List.mem_append_right _ he))
      exact hE0 e (Finset.mem_erase.mpr ⟨fun h ↦ hnd2.1 (h ▸ he),
        Finset.mem_erase.mpr ⟨hnea, hew⟩⟩)
  have hderiv_L : ∀ a ∈ L, potentialDeriv μStar a ψ = 0 := by
    intro a haL; have haJK : a ∈ J ∪ K := (Finset.mem_filter.mp haL).1
    have hCstar_eq_WI : ∀ w : SimpleCycle V,
        (if w ∈ Cstar then ν w else 0) • cycleDeriv w a ψ =
          (if w ∈ WI then ν w else 0) • cycleDeriv w a ψ := fun w ↦ by
      by_cases hwWI : w ∈ WI
      · by_cases hwC : w ∈ Cstar
        · simp [hwWI, hwC]
        · simp only [hwWI, hwC, ↓reduceIte, zero_smul]
          by_cases haw : a ∈ w.arrows
          · let S_JK := w.arrows ∩ (J ∪ K)
            have hne1 : S_JK.card ≠ 1 := fun h1 ↦ hwC (Finset.mem_filter.mpr ⟨hwWI, h1⟩)
            have hpos : 0 < S_JK.card :=
              Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨haw, haJK⟩⟩
            obtain ⟨e, he_in, hea⟩ := Finset.exists_mem_ne (by omega : 1 < S_JK.card) a
            have hψe0 : ψVal e = 0 := (abelianArrow_eq_zero_iff _).mp
              ((hψ_zero_iff e).mpr (Finset.mem_inter.mp he_in).2)
            symm; rw [smul_eq_zero]; right; apply (abelianArrow_eq_zero_iff _).mpr
            rw [cycleDeriv_abelian_of_mem_apply w haw ψ]
            exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hea, (Finset.mem_inter.mp he_in).1⟩)
              hψe0
          · rw [cycleDeriv_of_not_mem w haw, smul_zero]
      · simp [hwWI, show w ∉ Cstar from fun h ↦ hwWI (Finset.mem_filter.mp h).1]
    change (∑ w : SimpleCycle V, μStar w • cycleDeriv w a ψ) = 0
    simp_rw [μStar, hCstar_eq_WI]
    have hpot_a : (∑ w : SimpleCycle V, ν w • cycleDeriv w a φ) = 0 := hpot a
    rw [← hpot_a]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases haw : a ∈ w.arrows
    · by_cases haI : a ∈ I
      · have hle1 := (isWeakCut_iff I).mp hI w
        have hw_sub : w.arrows ∩ I = {a} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨Finset.mem_inter.mpr ⟨haw, haI⟩,
            fun b hb ↦ Finset.card_le_one.mp hle1 b hb a (Finset.mem_inter.mpr ⟨haw, haI⟩)⟩
        have hwWI : w ∈ WI := (mem_cutSupportedCycles_iff I w).mpr (by rw [hw_sub]; simp)
        rw [ite_eq_left hwWI]; congr 1; refine cycleDeriv_congr w a fun e hew hnea ↦ ?_
        have he_notI : e ∉ I := fun heI ↦
          hnea (Finset.mem_singleton.mp (hw_sub ▸ Finset.mem_inter.mpr ⟨hew, heI⟩))
        have he_notK : e ∉ K := fun heK ↦
          he_notI (Finset.mem_sdiff.mp (Finset.mem_filter.mp heK).1).1
        dsimp only [ψ]; exact ite_eq_right he_notK
      · have haJ : a ∈ J := (Finset.mem_union.mp haJK).resolve_right fun haK ↦
          haI (Finset.mem_sdiff.mp (Finset.mem_filter.mp haK).1).1
        obtain ⟨w₀, hw₀C, haw₀⟩ := (Finset.mem_filter.mp haL).2
        obtain ⟨b, hb_w0, hb_I, hb_eq⟩ := existsUnique_inter_of_card_one
          ((mem_cutSupportedCycles_iff I w₀).mp (Finset.mem_filter.mp hw₀C).1)
        have hba : b ≠ a := fun h ↦ haI (h ▸ hb_I)
        have hw₀_JK : w₀.arrows ∩ (J ∪ K) = {a} := by
          obtain ⟨x₀, _, _, hx₀⟩ := existsUnique_inter_of_card_one (Finset.mem_filter.mp hw₀C).2
          have hx₀_eq : a = x₀ := Finset.mem_singleton.mp
            (hx₀ ▸ Finset.mem_inter.mpr ⟨haw₀, Finset.mem_union_left K haJ⟩)
          rwa [← hx₀_eq] at hx₀
        have hb_notJK : b ∉ J ∪ K := fun hbJK ↦
          hba (Finset.mem_singleton.mp (hw₀_JK ▸ Finset.mem_inter.mpr ⟨hb_w0, hbJK⟩))
        have hb_not_reach : ¬ G₀.Reachable b.left b.right := fun hbr ↦
          hb_notJK (Finset.mem_union_right J (Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨hb_I, fun hbJ ↦ hb_notJK (Finset.mem_union_left K hbJ)⟩, hbr⟩))
        have ⟨hr_ab, hr_ba⟩ := hsplit_reach haw₀ (Finset.mem_erase.mpr ⟨hba, hb_w0⟩) fun e he ↦ by
          have ⟨he_nb, he_er⟩ := Finset.mem_erase.mp he
          have ⟨he_na, he_w0⟩ := Finset.mem_erase.mp he_er
          have he_nJK : e ∉ J ∪ K := fun h ↦
            he_na (Finset.mem_singleton.mp (hw₀_JK ▸ Finset.mem_inter.mpr ⟨he_w0, h⟩))
          have he_nI : e ∉ I := fun h ↦
            he_nb (Finset.mem_singleton.mp (hb_eq ▸ Finset.mem_inter.mpr ⟨he_w0, h⟩))
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, fun hJI ↦
            (Finset.mem_union.mp hJI).elim (fun hJ ↦ he_nJK (Finset.mem_union_left K hJ)) he_nI⟩
        by_cases hexJ : ∃ e ∈ w.arrows.erase a, e ∈ J
        · obtain ⟨e, he_er, heJ⟩ := hexJ
          have hφe0 := (abelianArrow_eq_zero_iff _).mp (Finset.mem_filter.mp heJ).2
          have hψe0 := (abelianArrow_eq_zero_iff _).mp
            ((hψ_zero_iff e).mpr (Finset.mem_union_left K heJ))
          have hdψ : cycleDeriv w a ψ = 0 := (abelianArrow_eq_zero_iff _).mpr
            (by rw [cycleDeriv_abelian_of_mem_apply w haw ψ]; exact Finset.prod_eq_zero he_er hψe0)
          have hdφ : cycleDeriv w a φ = 0 := (abelianArrow_eq_zero_iff _).mpr
            (by rw [cycleDeriv_abelian_of_mem_apply w haw φ]; exact Finset.prod_eq_zero he_er hφe0)
          rw [hdψ, hdφ, smul_zero, smul_zero]
        · push Not at hexJ; by_cases hwWI : w ∈ WI
          · obtain ⟨c, hc_w, hc_I, hc_eq⟩ :=
              existsUnique_inter_of_card_one ((mem_cutSupportedCycles_iff I w).mp hwWI)
            have hca : c ≠ a := fun h ↦ haI (h ▸ hc_I)
            by_cases hcK : c ∈ K
            · exfalso
              have ⟨hr_ac, hr_ca⟩ := hsplit_reach haw (Finset.mem_erase.mpr ⟨hca, hc_w⟩)
                fun e he ↦ by
                  have ⟨he_nc, he_er⟩ := Finset.mem_erase.mp he
                  have he_nJ := hexJ e he_er
                  have he_nI : e ∉ I := fun h ↦ he_nc (Finset.mem_singleton.mp
                    (hc_eq ▸ Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase he_er, h⟩))
                  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, by simp [he_nJ, he_nI]⟩
              exact hb_not_reach (hr_ab.symm.trans
                (hr_ac.trans ((Finset.mem_filter.mp hcK).2.trans (hr_ca.trans hr_ba.symm))))
            · rw [ite_eq_left hwWI]; congr 1; refine cycleDeriv_congr w a fun e hew _ ↦ ?_
              have he_notK : e ∉ K := fun heK ↦ hcK <| by
                have heI := (Finset.mem_sdiff.mp (Finset.mem_filter.mp heK).1).1
                exact (Finset.mem_singleton.mp (hc_eq ▸ Finset.mem_inter.mpr ⟨hew, heI⟩)) ▸ heK
              dsimp only [ψ]; exact ite_eq_right he_notK
          · exfalso
            have hle1 := (isWeakCut_iff I).mp hI w
            have hne1 : (w.arrows ∩ I).card ≠ 1 :=
              fun h1 ↦ hwWI ((mem_cutSupportedCycles_iff I w).mpr h1)
            have hempI := Finset.card_eq_zero.mp (by omega : (w.arrows ∩ I).card = 0)
            have hp_E0 : ∀ e ∈ (complPath w haw).toTotalList, e ∈ E₀ := fun e he ↦ by
              have ⟨hew, hnea⟩ := (mem_toTotalList_complPath_iff w haw e).mp he
              have he_nJ := hexJ e (Finset.mem_erase.mpr ⟨hnea, hew⟩)
              have he_nI : e ∉ I := fun heI ↦
                Finset.notMem_empty e (hempI ▸ Finset.mem_inter.mpr ⟨hew, heI⟩)
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, by simp [he_nJ, he_nI]⟩
            exact hb_not_reach (hr_ab.symm.trans
              ((reachable_subGraphOfArrows_of_path (complPath w haw) hp_E0).trans hr_ba.symm))
    · rw [cycleDeriv_of_not_mem w haw, cycleDeriv_of_not_mem w haw, smul_zero, smul_zero]
  let coeff (a e : Total V) : ℂ := ∑ w ∈ Cstar, if a ∈ w.arrows ∧ e ∈ w.arrows.erase a then
    ν w * ∏ f ∈ (w.arrows.erase a).erase e, ψVal f else 0
  let linF : (E' → ℂ) →ₗ[ℂ] (L → ℂ) :=
    { toFun δ a := ∑ e : E', δ e * coeff a.1 e.1
      map_add' δ₁ δ₂ := funext fun a ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' r δ := funext fun a ↦ by simp [mul_assoc, Finset.mul_sum] }
  let linFT : (L → ℂ) →ₗ[ℂ] (E' → ℂ) :=
    { toFun c e := ∑ a : L, c a * coeff a.1 e.1
      map_add' c₁ c₂ := funext fun e ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' r c := funext fun e ↦ by simp [mul_assoc, Finset.mul_sum] }
  let Gmap : (V → ℂ) →ₗ[ℂ] (E' → ℂ) :=
    { toFun u e := (u e.1.right - u e.1.left) * ψVal e.1
      map_add' u₁ u₂ := funext fun e ↦ by simp only [Pi.add_apply]; ring
      map_smul' r u := funext fun e ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hF_G : ∀ u : V → ℂ, linF (Gmap u) = 0 := fun u ↦ by
    ext ⟨a, haL⟩; rw [Pi.zero_apply]
    change (∑ e : E', ((u e.1.right - u e.1.left) * ψVal e.1) * coeff a e.1) = 0
    simp_rw [coeff, Finset.mul_sum]; rw [Finset.sum_comm]
    have hterm : ∀ w ∈ Cstar,
        (∑ e : E', ((u e.1.right - u e.1.left) * ψVal e.1) *
          (if a ∈ w.arrows ∧ e.1 ∈ w.arrows.erase a then
            ν w * ∏ f ∈ (w.arrows.erase a).erase e.1, ψVal f else 0)) =
        (u a.left - u a.right) * (ν w * cycleDeriv w a ψ 1 0) := fun w hwC ↦ by
      by_cases haw : a ∈ w.arrows
      · have haJK : a ∈ J ∪ K := (Finset.mem_filter.mp haL).1
        have hw_JK : w.arrows ∩ (J ∪ K) = {a} := by
          obtain ⟨x₀, _, _, hx₀⟩ := existsUnique_inter_of_card_one (Finset.mem_filter.mp hwC).2
          have hx₀_eq : a = x₀ := Finset.mem_singleton.mp
            (hx₀ ▸ Finset.mem_inter.mpr ⟨haw, haJK⟩)
          rwa [← hx₀_eq] at hx₀
        have herase_E' : ∀ e₁ ∈ w.arrows.erase a, e₁ ∈ E' := fun e₁ he₁ ↦
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ e₁, fun hJK ↦
            Finset.ne_of_mem_erase he₁ (Finset.mem_singleton.mp
              (hw_JK ▸ Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase he₁, hJK⟩))⟩
        let embE : (w.arrows.erase a) ↪ E' := ⟨fun e₁ ↦ ⟨e₁.1, herase_E' e₁.1 e₁.2⟩,
          fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (congrArg (fun z : E' ↦ z.1) h)⟩
        have hsum_er : (∑ e : E', ((u e.1.right - u e.1.left) * ψVal e.1) *
            (if a ∈ w.arrows ∧ e.1 ∈ w.arrows.erase a then
              ν w * ∏ f ∈ (w.arrows.erase a).erase e.1, ψVal f else 0)) =
            ∑ e₁ ∈ w.arrows.erase a,
              (u e₁.right - u e₁.left) * (ν w * cycleDeriv w a ψ 1 0) := by
          rw [← Finset.sum_subset (Finset.subset_univ ((w.arrows.erase a).attach.map embE)),
            Finset.sum_map, ← Finset.sum_attach (w.arrows.erase a) (fun e₁ ↦
              (u e₁.right - u e₁.left) * (ν w * cycleDeriv w a ψ 1 0))]
          · refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
            have hemb : (embE e₁).1 = e₁.1 := rfl
            rw [hemb, ite_eq_left ⟨haw, e₁.2⟩, cycleDeriv_abelian_of_mem_apply w haw ψ,
              ← Finset.mul_prod_erase (w.arrows.erase a) ψVal e₁.2]; ring
          · intro e _ he_not
            have hnot : ¬ (a ∈ w.arrows ∧ e.1 ∈ w.arrows.erase a) := fun ⟨_, he1⟩ ↦
              he_not (Finset.mem_map.mpr ⟨⟨e.1, he1⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩)
            rw [ite_eq_right hnot, mul_zero]
        rw [hsum_er, ← Finset.sum_mul]
        have hfin_c : w.arrows.erase a = (complPath w haw).toTotalList.toFinset := by
          ext e; rw [Finset.mem_erase, List.mem_toFinset, mem_toTotalList_complPath_iff, and_comm]
        rw [hfin_c, List.sum_toFinset _ (nodup_toTotalList_complPath w haw),
          sum_path_diff_complex u (complPath w haw)]
      · simp [haw]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← potentialDeriv_filter_apply ν Cstar a ψ,
      hderiv_L a haL, LinearMap.zero_apply, Pi.zero_apply, mul_zero]
  have hG_rank : Module.finrank ℂ (LinearMap.range Gmap) = Fintype.card V - 1 := by
    have hker_eq : LinearMap.ker Gmap = Submodule.span ℂ {fun _ : V ↦ (1 : ℂ)} := by
      refine le_antisymm ?_ ?_
      · intro u hu; rw [LinearMap.mem_ker] at hu; obtain ⟨v₀⟩ := hneV
        have hwalk : ∀ {p r : V}, G'.Walk p r → u p = u r := by
          intro p r wk; induction wk with
          | nil => rfl
          | @cons p q r hadj _ ih =>
            rcases hadj.2 with ⟨a, haE', ⟨hl, hr⟩ | ⟨hl, hr⟩⟩
            · have ha0 := congrFun hu ⟨a, haE'⟩; rw [Pi.zero_apply] at ha0
              have hsub0 : u q - u p = 0 := by
                rw [← hl, ← hr]; exact (mul_eq_zero.mp ha0).resolve_right (hψVal_ne ⟨a, haE'⟩)
              exact (sub_eq_zero.mp hsub0).symm.trans ih
            · have ha0 := congrFun hu ⟨a, haE'⟩; rw [Pi.zero_apply] at ha0
              have hsub0 : u p - u q = 0 := by
                rw [← hl, ← hr]; exact (mul_eq_zero.mp ha0).resolve_right (hψVal_ne ⟨a, haE'⟩)
              exact (sub_eq_zero.mp hsub0).trans ih
        rw [Submodule.mem_span_singleton]
        exact ⟨u v₀, funext fun v ↦ by simp [hwalk (hG'_conn.preconnected v v₀).some]⟩
      · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]; ext e; simp [Gmap]
    have hsp_dim : Module.finrank ℂ (LinearMap.ker Gmap) = 1 :=
      hker_eq ▸ finrank_span_singleton (fun h ↦ one_ne_zero (congrFun h hneV.some))
    have hrn := LinearMap.finrank_range_add_finrank_ker Gmap
    rw [hsp_dim, Module.finrank_pi] at hrn; have := Fintype.card_pos (α := V); omega
  have hFT_inj : Function.Injective linFT := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro c hc; rw [LinearMap.mem_ker] at hc
    let φHat : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1) := fun i j e ↦
      let a : Total V := ⟨i, j, e⟩
      if a ∈ E' then ψ i j e else if haL : a ∈ L then c ⟨a, haL⟩ • LinearMap.id else 0
    have hφHat_val : ∀ a : Total V, φHat a.left a.right a.hom 1 0 =
        if a ∈ E' then ψVal a else if haL : a ∈ L then c ⟨a, haL⟩ else 0 := fun a ↦ by
      dsimp only [φHat, ψVal]; split_ifs with hE' hL <;> simp
    have hsol_hat : IsPotentialSolution μStar φHat := by
      intro a; apply (abelianArrow_eq_zero_iff _).mpr
      rw [potentialDeriv_filter_apply ν Cstar a φHat]
      by_cases haE' : a ∈ E'
      · have hprod_eq : ∀ w ∈ Cstar, cycleDeriv w a φHat 1 0 =
            ∑ b : L, if b.1 ∈ w.arrows ∧ a ∈ w.arrows.erase b.1 then
              c b * ∏ f ∈ (w.arrows.erase b.1).erase a, ψVal f else 0 := fun w hwC ↦ by
          by_cases haw : a ∈ w.arrows
          · obtain ⟨b₀, hb₀_w, hb₀_JK, hb₀_eq⟩ :=
              existsUnique_inter_of_card_one (Finset.mem_filter.mp hwC).2
            have hb₀L : b₀ ∈ L := Finset.mem_filter.mpr ⟨hb₀_JK, ⟨w, hwC, hb₀_w⟩⟩
            have hb₀_ne : b₀ ≠ a := fun h ↦ (Finset.mem_sdiff.mp haE').2 (h ▸ hb₀_JK)
            rw [Finset.sum_eq_single (⟨b₀, hb₀L⟩ : L)]
            · rw [ite_eq_left ⟨hb₀_w, Finset.mem_erase.mpr ⟨hb₀_ne.symm, haw⟩⟩,
                cycleDeriv_abelian_of_mem_apply w haw φHat,
                ← Finset.mul_prod_erase (w.arrows.erase a) (fun f ↦ φHat f.left f.right f.hom 1 0)
                  (Finset.mem_erase.mpr ⟨hb₀_ne, hb₀_w⟩)]
              have hb₀_notE' : b₀ ∉ E' := fun h ↦ (Finset.mem_sdiff.mp h).2 hb₀_JK
              rw [hφHat_val b₀, ite_eq_right hb₀_notE', dite_eq_left hb₀L]
              congr 1; rw [Finset.erase_right_comm]; refine Finset.prod_congr rfl fun f hf ↦ ?_
              have hf_er := Finset.mem_of_mem_erase hf
              have hf_nb0 := Finset.ne_of_mem_erase hf_er
              have hf_w := Finset.mem_of_mem_erase hf_er
              have hf_notJK : f ∉ J ∪ K := fun hJK ↦ by
                have hf_in : f ∈ ({b₀} : Finset (Total V)) :=
                  hb₀_eq ▸ Finset.mem_inter.mpr ⟨hf_w, hJK⟩
                exact hf_nb0 (Finset.mem_singleton.mp hf_in)
              rw [hφHat_val f, ite_eq_left (Finset.mem_sdiff.mpr ⟨Finset.mem_univ f, hf_notJK⟩)]
            · intro b _ hbne; refine ite_eq_right ?_; rintro ⟨hbw, _⟩
              have hb_in : b.1 ∈ ({b₀} : Finset (Total V)) :=
                hb₀_eq ▸ Finset.mem_inter.mpr ⟨hbw, (Finset.mem_filter.mp b.2).1⟩
              exact hbne (Subtype.ext (Finset.mem_singleton.mp hb_in))
            · intro hb; exact (hb (Finset.mem_univ (⟨b₀, hb₀L⟩ : L))).elim
          · rw [cycleDeriv_of_not_mem w haw, LinearMap.zero_apply, Pi.zero_apply]
            symm; refine Finset.sum_eq_zero fun b _ ↦ ite_eq_right ?_
            rintro ⟨_, ha⟩; exact haw (Finset.mem_of_mem_erase ha)
        rw [Finset.sum_congr rfl fun w hwC ↦ by rw [hprod_eq w hwC, Finset.mul_sum],
          Finset.sum_comm]
        have hzero : (∑ b : L, ∑ w ∈ Cstar, ν w *
            (if b.1 ∈ w.arrows ∧ a ∈ w.arrows.erase b.1 then
              c b * ∏ f ∈ (w.arrows.erase b.1).erase a, ψVal f else 0)) =
            linFT c ⟨a, haE'⟩ := by
          dsimp only [linFT, LinearMap.coe_mk, AddHom.coe_mk, coeff]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_; split_ifs <;> ring
        rw [hzero, hc, Pi.zero_apply]
      · by_cases haL : a ∈ L
        · have heq_ψ : (∑ w ∈ Cstar, ν w * cycleDeriv w a φHat 1 0) =
              ∑ w ∈ Cstar, ν w * cycleDeriv w a ψ 1 0 := by
            refine Finset.sum_congr rfl fun w hwC ↦ ?_; congr 1
            by_cases haw : a ∈ w.arrows
            · refine congrArg (fun m : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ) ↦ m 1 0) ?_
              refine cycleDeriv_congr w a fun e hew hnea ↦ ?_
              have haJK : a ∈ J ∪ K := (Finset.mem_filter.mp haL).1
              obtain ⟨x₀, _, _, hx₀⟩ :=
                existsUnique_inter_of_card_one (Finset.mem_filter.mp hwC).2
              have hax0 : a = x₀ :=
                Finset.mem_singleton.mp (hx₀ ▸ Finset.mem_inter.mpr ⟨haw, haJK⟩)
              have he_notJK : e ∉ J ∪ K := fun heJK ↦ by
                have he_in : e ∈ ({x₀} : Finset (Total V)) :=
                  hx₀ ▸ Finset.mem_inter.mpr ⟨hew, heJK⟩
                exact hnea (hax0 ▸ Finset.mem_singleton.mp he_in)
              dsimp only [φHat]
              exact ite_eq_left (Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, he_notJK⟩)
            · rw [cycleDeriv_of_not_mem w haw, cycleDeriv_of_not_mem w haw]
          rw [heq_ψ, ← potentialDeriv_filter_apply ν Cstar a ψ, hderiv_L a haL,
            LinearMap.zero_apply, Pi.zero_apply]
        · have hnotC : ∀ w ∈ Cstar, a ∉ w.arrows := fun w hwC haw ↦
            haL (Finset.mem_filter.mpr ⟨by
              by_contra hn; exact haE' (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, hn⟩),
              ⟨w, hwC, haw⟩⟩)
          exact Finset.sum_eq_zero fun w hw ↦ by
            rw [cycleDeriv_of_not_mem w (hnotC w hw), LinearMap.zero_apply, Pi.zero_apply, mul_zero]
    ext ⟨a, haL⟩; rw [Pi.zero_apply]
    obtain ⟨w₀, hw₀C, haw₀⟩ := (Finset.mem_filter.mp haL).2
    have htr0 : simpleCycleTrace w₀ φHat = 0 :=
      (simpleCycleTrace_eq_zero_of_mem_genericPotentialSet hν I (Finset.filter_subset _ _)
        (fun w hw ↦ ite_eq_left hw) (fun w hw ↦ ite_eq_right hw) hsol_hat hw₀C).1
    rw [simpleCycleTrace_abelian_eq_prod,
      ← Finset.mul_prod_erase w₀.arrows (fun f ↦ φHat f.left f.right f.hom 1 0) haw₀] at htr0
    have haJK : a ∈ J ∪ K := (Finset.mem_filter.mp haL).1
    have ha_notE' : a ∉ E' := fun h ↦ (Finset.mem_sdiff.mp h).2 haJK
    rw [hφHat_val a, ite_eq_right ha_notE', dite_eq_left haL] at htr0
    have hprod_ne : (∏ f ∈ w₀.arrows.erase a, φHat f.left f.right f.hom 1 0) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun f hf ↦ ?_
      obtain ⟨x₀, _, _, hx₀⟩ := existsUnique_inter_of_card_one (Finset.mem_filter.mp hw₀C).2
      have hax0 : a = x₀ := Finset.mem_singleton.mp (hx₀ ▸ Finset.mem_inter.mpr ⟨haw₀, haJK⟩)
      have hf_notJK : f ∉ J ∪ K := fun hfJK ↦ by
        have hf_in : f ∈ ({x₀} : Finset (Total V)) :=
          hx₀ ▸ Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hf, hfJK⟩
        exact Finset.ne_of_mem_erase hf (hax0 ▸ Finset.mem_singleton.mp hf_in)
      have hfE' : f ∈ E' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ f, hf_notJK⟩
      rw [hφHat_val f, ite_eq_left hfE']; exact hψVal_ne ⟨f, hfE'⟩
    exact (mul_eq_zero.mp htr0).resolve_right hprod_ne
  have hF_surj : LinearMap.range linF = ⊤ := by
    let M : Matrix L E' ℂ := Matrix.of fun a e ↦ coeff a.1 e.1
    have hFT_mat : ∀ c : L → ℂ, linFT c = M.transpose.mulVec c := fun c ↦ by
      ext e; simp only [linFT, LinearMap.coe_mk, AddHom.coe_mk, M, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Matrix.of_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hF_mat : ∀ δ : E' → ℂ, linF δ = M.mulVec δ := fun δ ↦ by
      ext a; simp only [linF, LinearMap.coe_mk, AddHom.coe_mk, M, Matrix.mulVec, dotProduct,
        Matrix.of_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hrank_FT : M.transpose.rank = Fintype.card L := by
      have hker0 : LinearMap.ker (Matrix.mulVecLin M.transpose) = ⊥ := by
        rw [Submodule.eq_bot_iff]; intro c hc
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← hFT_mat c] at hc
        exact hFT_inj (by rw [hc, map_zero])
      have hr := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin M.transpose)
      rw [hker0, finrank_bot, add_zero, Module.finrank_pi] at hr; exact hr
    rw [Matrix.rank_transpose] at hrank_FT
    have hrF : Module.finrank ℂ (LinearMap.range linF) = Fintype.card L :=
      (LinearMap.ext hF_mat : linF = Matrix.mulVecLin M) ▸ hrank_FT
    apply Submodule.eq_top_of_finrank_eq; rw [hrF, Module.finrank_pi]
  have hL_bound : L.card + Fintype.card V ≤ E'.card + 1 := by
    have hdim_le :
        Module.finrank ℂ (LinearMap.range Gmap) ≤ Module.finrank ℂ (LinearMap.ker linF) := by
      apply Submodule.finrank_mono; rintro _ ⟨u, rfl⟩; exact hF_G u
    have hrn := LinearMap.finrank_range_add_finrank_ker linF
    rw [hF_surj, finrank_top, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_coe, Fintype.card_coe] at hrn
    rw [hG_rank] at hdim_le; have := Fintype.card_pos (α := V); omega
  let Rfn : Total V → ℝ := fun a ↦ if a ∈ J then if a ∈ L then 2 else 1 else 0
  let R'fn : Total V → ℝ := fun a ↦ if a ∈ K then if a ∈ L then 2 else 1 else 0
  have hsum_R_R' : (∑ a : Total V, (Rfn a + R'fn a)) = (J.card + K.card + L.card : ℝ) := by
    have hsplit : ∀ a : Total V, Rfn a + R'fn a =
        (if a ∈ J then (1 : ℝ) else 0) + (if a ∈ K then 1 else 0) + (if a ∈ L then 1 else 0) := by
      intro a; dsimp only [Rfn, R'fn]
      by_cases haJ : a ∈ J <;> by_cases haK : a ∈ K <;> by_cases haL : a ∈ L
      · exact (Finset.disjoint_left.mp hJK_disj haJ haK).elim
      · exact (Finset.disjoint_left.mp hJK_disj haJ haK).elim
      · simp only [haJ, haK, haL, ↓reduceIte]; norm_num
      · simp [haJ, haK, haL]
      · simp only [haJ, haK, haL, ↓reduceIte]; norm_num
      · simp [haJ, haK, haL]
      · exact ((Finset.mem_union.mp (Finset.mem_filter.mp haL).1).elim haJ haK).elim
      · simp [haJ, haK, haL]
    have hcard_boole (S : Finset (Total V)) :
        (∑ z : Total V, if z ∈ S then (1 : ℝ) else 0) = S.card := by
      rw [← Finset.sum_filter]; simp
    simp_rw [hsplit, Finset.sum_add_distrib, hcard_boole]
  have hE'_card : E'.card + J.card + K.card = Fintype.card (Total V) := by
    have hJK : (J ∪ K).card = J.card + K.card := Finset.card_union_of_disjoint hJK_disj
    have hcs : E'.card = Fintype.card (Total V) - (J ∪ K).card := by
      dsimp only [E']; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    have := Finset.card_le_univ (J ∪ K); omega
  have hineq_RR' : (∑ a : Total V, (Rfn a + R'fn a)) ≤
      (Fintype.card (Total V) : ℝ) - (Fintype.card V : ℝ) + 1 := by
    rw [hsum_R_R']
    have hreal : ((J.card + K.card + L.card + Fintype.card V : ℕ) : ℝ) ≤
        ((Fintype.card (Total V) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    push_cast at hreal; linarith
  have hineq_cycle : ∀ w : SimpleCycle V,
      cycleCharge (cutCharge I - R'fn) w ≤ cycleCharge Rfn w := by
    intro w
    have hdiff : cycleCharge (cutCharge I - R'fn) w =
        cycleCharge (cutCharge I) w - cycleCharge R'fn w := by
      simp only [cycleCharge_def, Pi.sub_apply, Finset.sum_sub_distrib]
    have hadd : cycleCharge Rfn w + cycleCharge R'fn w =
        cycleCharge (fun a ↦ Rfn a + R'fn a) w := by
      simp only [cycleCharge_def, Finset.sum_add_distrib]
    rw [hdiff, sub_le_iff_le_add, hadd, cycleCharge_cutCharge]
    by_cases hwI : (w.arrows ∩ I).Nonempty
    · have hle1 := (isWeakCut_iff I).mp hI w
      obtain ⟨a₀, ha₀_in⟩ := hwI
      have hcardI : (w.arrows ∩ I).card = 1 := le_antisymm hle1 (Finset.card_pos.mpr ⟨a₀, ha₀_in⟩)
      rw [hcardI, Nat.cast_one, mul_one]
      have ⟨ha₀_w, ha₀_I⟩ := Finset.mem_inter.mp ha₀_in
      have hJK_ne : (w.arrows ∩ (J ∪ K)).Nonempty := by
        by_cases hJ : (w.arrows ∩ J).Nonempty
        · obtain ⟨b, hb⟩ := hJ
          exact ⟨b, Finset.mem_inter.mpr
            ⟨(Finset.mem_inter.mp hb).1, Finset.mem_union_left K (Finset.mem_inter.mp hb).2⟩⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hJ
          have ha₀_nJ : a₀ ∉ J := fun ha₀J ↦
            Finset.notMem_empty a₀ (hJ ▸ Finset.mem_inter.mpr ⟨ha₀_w, ha₀J⟩)
          have hp_E0 : ∀ e ∈ (complPath w ha₀_w).toTotalList, e ∈ E₀ := fun e he ↦ by
            have ⟨hew, hnea⟩ := (mem_toTotalList_complPath_iff w ha₀_w e).mp he
            have he_nJ : e ∉ J := fun heJ ↦
              Finset.notMem_empty e (hJ ▸ Finset.mem_inter.mpr ⟨hew, heJ⟩)
            have he_nI : e ∉ I := fun heI ↦ hnea (Finset.card_le_one.mp hle1 e
              (Finset.mem_inter.mpr ⟨hew, heI⟩) a₀ ha₀_in)
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, by simp [he_nJ, he_nI]⟩
          have ha₀_K : a₀ ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ha₀_I, ha₀_nJ⟩,
            (reachable_subGraphOfArrows_of_path (complPath w ha₀_w) hp_E0).symm⟩
          exact ⟨a₀, Finset.mem_inter.mpr ⟨ha₀_w, Finset.mem_union_right J ha₀_K⟩⟩
      by_cases hJK1 : (w.arrows ∩ (J ∪ K)).card = 1
      · obtain ⟨b, hb_w, hb_JK, _⟩ := existsUnique_inter_of_card_one hJK1
        have hwWI : w ∈ WI := (mem_cutSupportedCycles_iff I w).mpr hcardI
        have hbL : b ∈ L :=
          Finset.mem_filter.mpr ⟨hb_JK, ⟨w, Finset.mem_filter.mpr ⟨hwWI, hJK1⟩, hb_w⟩⟩
        have hb_val : Rfn b + R'fn b = 2 := by
          rcases Finset.mem_union.mp hb_JK with hbJ | hbK
          · have hb_nK := Finset.disjoint_left.mp hJK_disj hbJ; dsimp only [Rfn, R'fn]
            rw [ite_eq_left hbJ, ite_eq_left hbL, ite_eq_right hb_nK]; norm_num
          · have hb_nJ := Finset.disjoint_right.mp hJK_disj hbK; dsimp only [Rfn, R'fn]
            rw [ite_eq_right hb_nJ, ite_eq_left hbK, ite_eq_left hbL]; norm_num
        rw [cycleCharge_def]
        exact hb_val.symm.trans_le (Finset.single_le_sum (f := fun a : Total V ↦ Rfn a + R'fn a)
          (fun a _ ↦ by dsimp only [Rfn, R'fn]; split_ifs <;> norm_num) hb_w)
      · have hpos_JK := Finset.card_pos.mpr hJK_ne
        have hge2 : 2 ≤ (w.arrows ∩ (J ∪ K)).card := by omega
        have h1 : ∀ a ∈ w.arrows ∩ (J ∪ K), (1 : ℝ) ≤ Rfn a + R'fn a := fun a ha ↦ by
          rcases Finset.mem_union.mp (Finset.mem_inter.mp ha).2 with haJ | haK <;>
            (dsimp only [Rfn, R'fn]; split_ifs <;> norm_num)
        have hsum_ge : 2 ≤ ∑ a ∈ w.arrows ∩ (J ∪ K), (Rfn a + R'fn a) :=
          calc (2 : ℝ) ≤ ((w.arrows ∩ (J ∪ K)).card : ℝ) := by exact_mod_cast hge2
            _ = ∑ _a ∈ w.arrows ∩ (J ∪ K), (1 : ℝ) := by simp
            _ ≤ ∑ a ∈ w.arrows ∩ (J ∪ K), (Rfn a + R'fn a) := Finset.sum_le_sum h1
        rw [cycleCharge_def]
        exact hsum_ge.trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
          fun a _ _ ↦ by dsimp only [Rfn, R'fn]; split_ifs <;> norm_num)
    · rw [Finset.not_nonempty_iff_eq_empty] at hwI
      rw [hwI, Finset.card_empty, Nat.cast_zero, mul_zero, cycleCharge_def]
      exact Finset.sum_nonneg fun a _ ↦ by dsimp only [Rfn, R'fn]; split_ifs <;> norm_num
  let lam : Total V → ℝ := fun a ↦ 1 + x a
  have hlam_pos : IsPosConservedCurrent lam := by
    rw [isPosConservedCurrent_iff, isConservedCurrent_iff]; refine ⟨?_, fun a ↦ ?_⟩
    · have hadd : lam = (fun _ ↦ (1 : ℝ)) + x := rfl
      rw [hadd, map_add, hx_bd, ← selfStabilityZeta_one_eq_boundaryMap₁]; exact add_neg_cancel _
    · by_cases h0 : φ a.left a.right a.hom = 0 <;>
        [simp [lam, (hx_spec a).1 h0]; linarith [(hx_spec a).2 h0]]
  obtain ⟨μ, hμ_pos, hμ_eq⟩ := exists_pos_cycle_decomposition hlam_pos
  have hpair_le : (∑ a : Total V, (cutCharge I a - R'fn a) * lam a) ≤
      ∑ a : Total V, Rfn a * lam a := by
    rw [← hμ_eq, sum_mul_boundaryMap₂, sum_mul_boundaryMap₂]
    exact Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (hineq_cycle w) (hμ_pos w).le
  have hR_mul_lam : (∑ a : Total V, Rfn a * lam a) = ∑ a : Total V, Rfn a :=
    Finset.sum_congr rfl fun a _ ↦ by
      by_cases haJ : a ∈ J
      · simp [lam, (hx_spec a).1 (Finset.mem_filter.mp haJ).2]
      · simp [Rfn, haJ]
  have hcut_sub_R'_nonneg : ∀ a : Total V, 0 ≤ cutCharge I a - R'fn a := fun a ↦ by
    by_cases haK : a ∈ K
    · rw [cutCharge_apply, ite_eq_left (Finset.mem_sdiff.mp (Finset.mem_filter.mp haK).1).1]
      dsimp only [R'fn]; split_ifs <;> norm_num
    · rw [show R'fn a = 0 by simp [R'fn, haK], sub_zero, cutCharge_apply]; split_ifs <;> norm_num
  have h1 : (∑ a : Total V, (cutCharge I a - R'fn a) * 1) ≤
      ∑ a : Total V, (cutCharge I a - R'fn a) * lam a :=
    Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (by
      dsimp only [lam]
      by_cases h0 : φ a.left a.right a.hom = 0 <;>
        [rw [(hx_spec a).1 h0, add_zero]; linarith [(hx_spec a).2 h0]]) (hcut_sub_R'_nonneg a)
  have h2 : (∑ a : Total V, cutCharge I a) = 2 * (I.card : ℝ) := by
    simp_rw [cutCharge_apply, ← Finset.sum_filter]
    rw [show Finset.univ.filter (· ∈ I) = I by ext a; simp, Finset.sum_const, nsmul_eq_mul,
      mul_comm]
  have h3 : (∑ a : Total V, (cutCharge I a - R'fn a) * 1) + ∑ a : Total V, R'fn a =
      ∑ a : Total V, cutCharge I a := by
    simp_rw [mul_one, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h4 : (∑ a : Total V, Rfn a) + ∑ a : Total V, R'fn a =
      ∑ a : Total V, (Rfn a + R'fn a) := Finset.sum_add_distrib.symm
  have hnat_cast : ((2 * I.card + Fintype.card V : ℕ) : ℝ) ≤
      ((Fintype.card (Total V) + 1 : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast hnat_cast

/-- Integral form of the weak-cut bound for generic self-stable Abelian representations:
$|I| \le |Q_1 \setminus I| - |Q_0| + 1$. -/
theorem weakCut_card_le_compl_sub_card_add_one {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] [DecidableEq V] [∀ a b : V, DecidableEq (a ⟶ b)]
    {ν : SimpleCycle V → ℂ} (hν : ν ∈ genericPotentialSet V)
    {φ : TauCeti.dimensionRepSpace ℂ V (fun _ ↦ 1)} (hpot : IsPotentialSolution ν φ)
    (hstab : TauCeti.IsKingStable (selfStabilityZeta V (fun _ ↦ 1)) φ.toQuiverRep)
    {I : Finset (Total V)} (hI : IsWeakCut I) :
    (I.card : ℤ) ≤ ((Finset.univ \ I).card : ℤ) - (Fintype.card V : ℤ) + 1 := by
  have hbd := weakCut_card_bound_of_abelian_selfStable hν hpot hstab hI
  have hcompl : (Finset.univ \ I).card + I.card = Fintype.card (Total V) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ]
    have := Finset.card_le_univ I; omega
  omega

end AbelianWeakCutBound

/-! ### 2. Sharp `(4, 3, 3)` Cyclic Quiver Witness -/

section Cyclic433Witness

/-- Vertices of the 3-node cyclic quiver `Cyclic433` with `(4, 3, 3)` arrows along
`0 → 1 → 2 → 0`. -/
@[ext]
structure Cyclic433 : Type where
  /-- Underlying vertex index in `Fin 3`. -/
  val : Fin 3

namespace Cyclic433

/-- Equivalence between `Cyclic433` and `Fin 3`. -/
def equiv : Cyclic433 ≃ Fin 3 := ⟨Cyclic433.val, Cyclic433.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Arrow counts between pairs of vertices of `Cyclic433`: `4` from `0` to `1`, `3` from `1` to
`2`, `3` from `2` to `0`, and `0` otherwise. -/
@[expose] def arrowCount (i j : Cyclic433) : ℕ :=
  match i.val, j.val with | 0, 1 => 4 | 1, 2 => 3 | 2, 0 => 3 | _, _ => 0

end Cyclic433

/-- Decidable equality on `Cyclic433`. -/
@[instance_reducible]
def Cyclic433.instDecidableEq : DecidableEq Cyclic433 := Equiv.decidableEq Cyclic433.equiv

/-- Finiteness of `Cyclic433`. -/
@[instance_reducible]
def Cyclic433.instFintype : Fintype Cyclic433 := Fintype.ofEquiv (Fin 3) Cyclic433.equiv.symm

/-- Nonemptiness of `Cyclic433`. -/
theorem Cyclic433.instNonempty : Nonempty Cyclic433 := ⟨⟨0⟩⟩

/-- Quiver structure on `Cyclic433` with `arrowCount i j` arrows from `i` to `j`. -/
@[expose, instance_reducible]
def Cyclic433.instQuiver : Quiver.{0} Cyclic433 where
  Hom i j := Fin (Cyclic433.arrowCount i j)

scoped[Papers.arxiv_2110_06652] attribute [instance]
  Cyclic433.instDecidableEq Cyclic433.instFintype Cyclic433.instNonempty Cyclic433.instQuiver

/-- Finiteness of hom-types on `Cyclic433`. -/
@[instance_reducible]
def Cyclic433.instFintypeHom (i j : Cyclic433) : Fintype (i ⟶ j) :=
  inferInstanceAs (Fintype (Fin (Cyclic433.arrowCount i j)))

/-- Decidable equality on hom-types of `Cyclic433`. -/
@[instance_reducible]
def Cyclic433.instDecidableEqHom (i j : Cyclic433) : DecidableEq (i ⟶ j) :=
  inferInstanceAs (DecidableEq (Fin (Cyclic433.arrowCount i j)))

scoped[Papers.arxiv_2110_06652] attribute [instance]
  Cyclic433.instFintypeHom Cyclic433.instDecidableEqHom

namespace Cyclic433

/-- The weak cut $I_{01}$ consisting of all `4` arrows from `0` to `1` in `Cyclic433`. -/
def cut01 : Finset (Total Cyclic433) := Finset.univ.filter fun a ↦ a.left = ⟨0⟩ ∧ a.right = ⟨1⟩

/-- Arrow `r : Fin 4` from vertex `0` to vertex `1` in `Cyclic433`. -/
abbrev hom01 (r : Fin 4) : (⟨0⟩ : Cyclic433) ⟶ ⟨1⟩ := r
/-- Arrow `s : Fin 3` from vertex `1` to vertex `2` in `Cyclic433`. -/
abbrev hom12 (s : Fin 3) : (⟨1⟩ : Cyclic433) ⟶ ⟨2⟩ := s
/-- Arrow `t : Fin 3` from vertex `2` to vertex `0` in `Cyclic433`. -/
abbrev hom20 (t : Fin 3) : (⟨2⟩ : Cyclic433) ⟶ ⟨0⟩ := t

private theorem hom_step_mod3 {i j : Cyclic433} (e : i ⟶ j) : j.val.val = (i.val.val + 1) % 3 := by
  rcases i with ⟨i⟩; rcases j with ⟨j⟩; fin_cases i <;> fin_cases j
  all_goals first | decide | exact Fin.elim0 (e : Fin 0)

/-- The simple cycle in `Cyclic433` formed by arrows `r : 0 ⟶ 1`, `s : 1 ⟶ 2`, `t : 2 ⟶ 0`. -/
def cycleOfTriple (r : Fin 4) (s : Fin 3) (t : Fin 3) : SimpleCycle Cyclic433 where
  arrows := {⟨⟨0⟩, ⟨1⟩, hom01 r⟩, ⟨⟨1⟩, ⟨2⟩, hom12 s⟩, ⟨⟨2⟩, ⟨0⟩, hom20 t⟩}
  isSimpleCycle := by
    let c : Path (⟨0⟩ : Cyclic433) ⟨0⟩ := ((hom01 r).toPath.cons (hom12 s)).cons (hom20 t)
    refine ⟨⟨0⟩, c, ⟨by simp [c], ?_⟩, fun a ↦ ?_⟩
    · rw [← map_left_toTotalList]
      simp only [c, Path.toTotalList_cons, Path.toTotalList_toPath, List.cons_append,
        List.nil_append, List.map_cons, List.map_nil]
      decide
    · simp only [c, Path.toTotalList_cons, Path.toTotalList_toPath, List.mem_append,
        List.mem_singleton, Finset.mem_insert, Finset.mem_singleton, or_assoc]

private theorem cycleOfTriple_arrows (r : Fin 4) (s : Fin 3) (t : Fin 3) :
    (cycleOfTriple r s t).arrows =
      {⟨⟨0⟩, ⟨1⟩, hom01 r⟩, ⟨⟨1⟩, ⟨2⟩, hom12 s⟩, ⟨⟨2⟩, ⟨0⟩, hom20 t⟩} := rfl

/-- Every simple oriented cycle of `Cyclic433` is uniquely of the form `cycleOfTriple r s t`. -/
theorem exists_triple_of_simpleCycle (w : SimpleCycle Cyclic433) :
    ∃! p : Fin 4 × Fin 3 × Fin 3, cycleOfTriple p.1 p.2.1 p.2.2 = w := by
  rcases w.isSimpleCycle with ⟨v, c, hc, hmem⟩
  have hmod : ∀ {x y : Cyclic433} (p : Path x y), y.val.val = (x.val.val + p.length) % 3 := by
    intro x y p; induction p with
    | nil => exact (Nat.mod_eq_of_lt x.val.isLt).symm
    | cons _ e ih => rw [Path.length_cons, hom_step_mod3 e, ih]; omega
  have hlen3 : c.length = 3 := by
    have h0 := hmod c; have hv_lt := v.val.isLt
    have hl : c.vertices.dropLast.length ≤ Fintype.card Cyclic433 := hc.2.length_le_card
    rw [List.length_dropLast, Path.vertices_length] at hl
    have hcard : Fintype.card Cyclic433 = 3 := by decide
    have := hc.1; omega
  have hdecomp : ∀ {u : Cyclic433} (p : Path u u), p.length = 3 →
      ∃ (r : Fin 4) (s : Fin 3) (t : Fin 3), (∀ a : Total Cyclic433, a ∈ p.toTotalList ↔
        a = ⟨⟨0⟩, ⟨1⟩, hom01 r⟩ ∨ a = ⟨⟨1⟩, ⟨2⟩, hom12 s⟩ ∨ a = ⟨⟨2⟩, ⟨0⟩, hom20 t⟩) := by
    intro u p hp
    cases p with
    | nil => simp at hp
    | @cons z _ p₂ e₃ =>
      cases p₂ with
      | nil => simp at hp
      | @cons y _ p₁ e₂ =>
        cases p₁ with
        | nil => simp at hp
        | @cons x _ p₀ e₁ =>
          cases p₀ with
          | cons _ _ => simp [Path.length_cons] at hp
          | nil =>
            rcases u with ⟨u⟩; rcases y with ⟨y⟩; rcases z with ⟨z⟩
            fin_cases u <;> fin_cases y <;> fin_cases z
            all_goals first
              | exact Fin.elim0 (e₁ : Fin 0) | exact Fin.elim0 (e₂ : Fin 0)
              | (refine ⟨e₁, e₂, e₃, fun a ↦ ?_⟩
                 simp only [Path.toTotalList_cons, Path.toTotalList_nil, List.nil_append,
                   List.cons_append, List.mem_cons, List.not_mem_nil, or_false]; tauto)
              | (refine ⟨e₃, e₁, e₂, fun a ↦ ?_⟩
                 simp only [Path.toTotalList_cons, Path.toTotalList_nil, List.nil_append,
                   List.cons_append, List.mem_cons, List.not_mem_nil, or_false]; tauto)
              | (refine ⟨e₂, e₃, e₁, fun a ↦ ?_⟩
                 simp only [Path.toTotalList_cons, Path.toTotalList_nil, List.nil_append,
                   List.cons_append, List.mem_cons, List.not_mem_nil, or_false]; tauto)
  obtain ⟨r, s, t, hiff⟩ := hdecomp c hlen3
  refine ⟨⟨r, s, t⟩, ?_, ?_⟩
  · dsimp only; ext a; rw [cycleOfTriple_arrows, hmem, hiff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
  · rintro ⟨r', s', t'⟩ heq; dsimp only at heq
    have hm1 := SimpleCycle.ext_iff.mp heq
    have hr := Finset.ext_iff.mp hm1 ⟨⟨0⟩, ⟨1⟩, hom01 r'⟩
    have hs := Finset.ext_iff.mp hm1 ⟨⟨1⟩, ⟨2⟩, hom12 s'⟩
    have ht := Finset.ext_iff.mp hm1 ⟨⟨2⟩, ⟨0⟩, hom20 t'⟩
    simp only [cycleOfTriple_arrows, Finset.mem_insert, Finset.mem_singleton, true_or, or_true,
      true_iff, hmem, hiff] at hr hs ht
    rcases hr with hr | hr | hr <;> cases hr
    rcases hs with hs | hs | hs <;> cases hs
    rcases ht with ht | ht | ht <;> cases ht
    rfl

/-- Equivalence between triples `(r, s, t) : Fin 4 × Fin 3 × Fin 3` and simple oriented cycles of
`Cyclic433`. -/
noncomputable def tripleEquivSimpleCycle :
    (Fin 4 × Fin 3 × Fin 3) ≃ SimpleCycle Cyclic433 where
  toFun p := cycleOfTriple p.1 p.2.1 p.2.2
  invFun w := (exists_triple_of_simpleCycle w).choose
  left_inv p :=
    ((exists_triple_of_simpleCycle (cycleOfTriple p.1 p.2.1 p.2.2)).choose_spec.2 p rfl).symm
  right_inv w := (exists_triple_of_simpleCycle w).choose_spec.1

private theorem tripleEquivSimpleCycle_apply (p : Fin 4 × Fin 3 × Fin 3) :
    tripleEquivSimpleCycle p = cycleOfTriple p.1 p.2.1 p.2.2 := rfl

/-- `cut01` is a cut (hence a weak cut) of `Cyclic433` of cardinality `4`, saturating the bound
`2 * cut01.card + Fintype.card Cyclic433 = Fintype.card (Total Cyclic433) + 1`. -/
theorem isCut_cut01 : IsCut cut01 ∧ cut01.card = 4 ∧ Fintype.card (Total Cyclic433) = 10 := by
  refine ⟨fun w ↦ ?_, by decide, by decide⟩
  obtain ⟨⟨r, s, t⟩, hw, _⟩ := exists_triple_of_simpleCycle w; dsimp only at hw; rw [← hw]
  refine ⟨⟨⟨0⟩, ⟨1⟩, hom01 r⟩, ⟨by simp [cycleOfTriple_arrows], by simp [cut01]⟩, ?_⟩
  rintro a ⟨haw, haI⟩; rw [cycleOfTriple_arrows] at haw
  simp only [Finset.mem_insert, Finset.mem_singleton] at haw
  rcases haw with rfl | rfl | rfl <;> [rfl; simp [cut01] at haI; simp [cut01] at haI]

private def rep433 (x : Fin 3 → ℂ) (y : Fin 3 → ℂ) :
    TauCeti.dimensionRepSpace ℂ Cyclic433 (fun _ ↦ 1) := fun i j e ↦
  if h12 : i = ⟨1⟩ ∧ j = ⟨2⟩ then
    x ⟨e.val, by rcases h12 with ⟨rfl, rfl⟩; exact e.isLt⟩ • LinearMap.id
  else if h20 : i = ⟨2⟩ ∧ j = ⟨0⟩ then
    y ⟨e.val, by rcases h20 with ⟨rfl, rfl⟩; exact e.isLt⟩ • LinearMap.id
  else 0

private theorem isPotentialSolution_rep433 (ν : SimpleCycle Cyclic433 → ℂ) (x y : Fin 3 → ℂ)
    (hrow : ∀ r : Fin 4,
      (∑ q : Fin 3 × Fin 3, ν (cycleOfTriple r q.1 q.2) * x q.1 * y q.2) = 0) :
    IsPotentialSolution ν (rep433 x y) := by
  intro a; apply (abelianArrow_eq_zero_iff _).mpr
  change (∑ w : SimpleCycle Cyclic433, ν w • cycleDeriv w a (rep433 x y)) 1 0 = 0
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [← Equiv.sum_comp tripleEquivSimpleCycle]; simp only [tripleEquivSimpleCycle_apply]
  rcases a with ⟨⟨i⟩, ⟨j⟩, e⟩; fin_cases i <;> fin_cases j
  all_goals try exact Fin.elim0 (e : Fin 0)
  · revert e
    change ∀ e : Fin 4, (∑ p : Fin 4 × Fin 3 × Fin 3, ν (cycleOfTriple p.1 p.2.1 p.2.2) *
      cycleDeriv (cycleOfTriple p.1 p.2.1 p.2.2) ⟨⟨0⟩, ⟨1⟩, hom01 e⟩ (rep433 x y) 1 0) = 0
    intro e; rw [Fintype.sum_prod_type, Finset.sum_eq_single e]
    · dsimp only; rw [← hrow e]; refine Finset.sum_congr rfl fun ⟨s, t⟩ _ ↦ ?_
      have hm : (⟨⟨0⟩, ⟨1⟩, hom01 e⟩ : Total Cyclic433) ∈ (cycleOfTriple e s t).arrows := by
        simp [cycleOfTriple_arrows]
      rw [cycleDeriv_abelian_of_mem_apply _ hm]
      have her : (cycleOfTriple e s t).arrows.erase ⟨⟨0⟩, ⟨1⟩, hom01 e⟩ =
          {⟨⟨1⟩, ⟨2⟩, hom12 s⟩, ⟨⟨2⟩, ⟨0⟩, hom20 t⟩} := by
        ext a; simp only [Finset.mem_erase, cycleOfTriple_arrows, Finset.mem_insert,
          Finset.mem_singleton]
        exact ⟨fun ⟨hne, h⟩ ↦ h.elim (fun h1 ↦ (hne h1).elim) id,
          fun h ↦ ⟨(by rcases h with rfl | rfl <;> intro hc <;> cases hc), Or.inr h⟩⟩
      rw [her, Finset.prod_pair (by intro h; cases h)]
      change ν (cycleOfTriple e s t) *
        ((rep433 x y ⟨1⟩ ⟨2⟩ (hom12 s) 1 0) * (rep433 x y ⟨2⟩ ⟨0⟩ (hom20 t) 1 0)) =
        ν (cycleOfTriple e s t) * x s * y t
      simp only [rep433, and_self, ↓reduceDIte, show ¬ ((⟨2⟩ : Cyclic433) = ⟨1⟩ ∧
        (⟨0⟩ : Cyclic433) = ⟨2⟩) by decide, Fin.eta, LinearMap.smul_apply, LinearMap.id_apply,
        Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]; ring
    · intro r _ hre; dsimp only; refine Finset.sum_eq_zero fun ⟨s, t⟩ _ ↦ ?_
      have hnot : (⟨⟨0⟩, ⟨1⟩, hom01 e⟩ : Total Cyclic433) ∉ (cycleOfTriple r s t).arrows := by
        simp only [cycleOfTriple_arrows, Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h | h) <;>
          [exact hre (eq_of_heq (Total.mk.inj h).2.2).symm; cases h; cases h]
      rw [cycleDeriv_of_not_mem _ hnot, LinearMap.zero_apply, Pi.zero_apply, mul_zero]
    · intro he; exact (he (Finset.mem_univ e)).elim
  · revert e
    change ∀ e : Fin 3, (∑ p : Fin 4 × Fin 3 × Fin 3, ν (cycleOfTriple p.1 p.2.1 p.2.2) *
      cycleDeriv (cycleOfTriple p.1 p.2.1 p.2.2) ⟨⟨1⟩, ⟨2⟩, hom12 e⟩ (rep433 x y) 1 0) = 0
    intro e; refine Finset.sum_eq_zero fun ⟨r, s, t⟩ _ ↦ ?_; dsimp only
    by_cases hm : (⟨⟨1⟩, ⟨2⟩, hom12 e⟩ : Total Cyclic433) ∈ (cycleOfTriple r s t).arrows
    · rw [cycleDeriv_abelian_of_mem_apply _ hm, Finset.prod_eq_zero
        (Finset.mem_erase.mpr ⟨(by intro h; cases h), by simp [cycleOfTriple_arrows]⟩ :
          (⟨⟨0⟩, ⟨1⟩, hom01 r⟩ : Total Cyclic433) ∈ _) (by simp [rep433]), mul_zero]
    · rw [cycleDeriv_of_not_mem _ hm, LinearMap.zero_apply, Pi.zero_apply, mul_zero]
  · revert e
    change ∀ e : Fin 3, (∑ p : Fin 4 × Fin 3 × Fin 3, ν (cycleOfTriple p.1 p.2.1 p.2.2) *
      cycleDeriv (cycleOfTriple p.1 p.2.1 p.2.2) ⟨⟨2⟩, ⟨0⟩, hom20 e⟩ (rep433 x y) 1 0) = 0
    intro e; refine Finset.sum_eq_zero fun ⟨r, s, t⟩ _ ↦ ?_; dsimp only
    by_cases hm : (⟨⟨2⟩, ⟨0⟩, hom20 e⟩ : Total Cyclic433) ∈ (cycleOfTriple r s t).arrows
    · rw [cycleDeriv_abelian_of_mem_apply _ hm, Finset.prod_eq_zero
        (Finset.mem_erase.mpr ⟨(by intro h; cases h), by simp [cycleOfTriple_arrows]⟩ :
          (⟨⟨0⟩, ⟨1⟩, hom01 r⟩ : Total Cyclic433) ∈ _) (by simp [rep433]), mul_zero]
    · rw [cycleDeriv_of_not_mem _ hm, LinearMap.zero_apply, Pi.zero_apply, mul_zero]

private theorem isKingStable_rep433 {x y : Fin 3 → ℂ} (hx1 : x 1 ≠ 0) (hy1 : y 1 ≠ 0) :
    TauCeti.IsKingStable (selfStabilityZeta Cyclic433 (fun _ ↦ 1)) (rep433 x y).toQuiverRep := by
  let ζ := selfStabilityZeta Cyclic433 (fun _ ↦ 1)
  have hζ_val (i : Cyclic433) : ζ i =
      ((Finset.univ.filter fun a : Total Cyclic433 ↦ a.right = i).card : ℝ) -
        ((Finset.univ.filter fun a : Total Cyclic433 ↦ a.left = i).card : ℝ) := by
    dsimp only [ζ]; rw [selfStabilityZeta_apply]; simp [Finset.sum_boole]
  have hζ0 : ζ ⟨0⟩ = -1 := by
    rw [hζ_val, show (Finset.univ.filter fun a : Total Cyclic433 ↦ a.right = ⟨0⟩).card = 3 by
      decide, show (Finset.univ.filter fun a : Total Cyclic433 ↦ a.left = ⟨0⟩).card = 4 by decide]
    norm_num
  have hζ2 : ζ ⟨2⟩ = 0 := by
    rw [hζ_val, show (Finset.univ.filter fun a : Total Cyclic433 ↦ a.right = ⟨2⟩).card = 3 by
      decide, show (Finset.univ.filter fun a : Total Cyclic433 ↦ a.left = ⟨2⟩).card = 3 by decide]
    norm_num
  rw [TauCeti.isKingStable_iff]
  have hdim_pos : 0 < (⊤ : TauCeti.QuiverSubrep (rep433 x y).toQuiverRep).totalDim := by
    rw [TauCeti.QuiverSubrep.totalDim_top]; simp_rw [dimVector_toQuiverRep]; decide
  refine ⟨hdim_pos, kingPairing_selfStabilityZeta_top (rep433 x y), fun N hbot htop ↦ ?_⟩
  let S : Finset Cyclic433 := abelianSupport N
  obtain ⟨⟨u, huS⟩, ⟨v, hvSc⟩⟩ := proper_subrep_support_nonempty hbot htop
  have h12 : (⟨1⟩ : Cyclic433) ∈ S → (⟨2⟩ : Cyclic433) ∈ S := fun h1 ↦
    mem_abelianSupport_right_of_ne_zero N (a := ⟨⟨1⟩, ⟨2⟩, hom12 1⟩) (fun h0 ↦ hx1 <| by
      simpa [rep433] using congrArg (fun f : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ) ↦ f 1 0) h0) h1
  have h20 : (⟨2⟩ : Cyclic433) ∈ S → (⟨0⟩ : Cyclic433) ∈ S := fun h2 ↦
    mem_abelianSupport_right_of_ne_zero N (a := ⟨⟨2⟩, ⟨0⟩, hom20 1⟩) (fun h0 ↦ hy1 <| by
      simpa [rep433] using congrArg (fun f : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ) ↦ f 1 0) h0) h2
  rw [kingPairing_abelian_eq_sum]; change ∑ i ∈ S, ζ i < 0
  by_cases h0 : (⟨0⟩ : Cyclic433) ∈ S <;> by_cases h1 : (⟨1⟩ : Cyclic433) ∈ S <;>
    by_cases h2 : (⟨2⟩ : Cyclic433) ∈ S
  · rcases v with ⟨v⟩; have := (Finset.mem_sdiff.mp hvSc).2; fin_cases v <;> contradiction
  · exact (h2 (h12 h1)).elim
  · rw [show S = ({⟨0⟩, ⟨2⟩} : Finset Cyclic433) by ext ⟨i⟩; fin_cases i <;> simp [h0, h1, h2],
      Finset.sum_pair (by decide), hζ0, hζ2]; norm_num
  · rw [show S = ({⟨0⟩} : Finset Cyclic433) by ext ⟨i⟩; fin_cases i <;> simp [h0, h1, h2],
      Finset.sum_singleton, hζ0]; norm_num
  · exact (h0 (h20 h2)).elim
  · exact (h2 (h12 h1)).elim
  · exact (h0 (h20 h2)).elim
  · exfalso; rcases u with ⟨u⟩; fin_cases u <;> contradiction

end Cyclic433

private theorem isPotentialSolution_gauge_smul {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] {d : V → ℕ} {ν : SimpleCycle V → ℂ}
    (g : TauCeti.GaugeGroup ℂ (fun i ↦ Fin (d i) → ℂ))
    {φ : TauCeti.dimensionRepSpace ℂ V d} (hsol : IsPotentialSolution ν φ) :
    IsPotentialSolution ν (g • φ) := by
  rw [isPotentialSolution_iff_forall_potentialDirectionalDeriv_eq_zero] at hsol ⊢
  intro δφ
  have hd1 := hasDerivAt_potentialTraceVal ν (g • φ) δφ
  have hd2 := hasDerivAt_potentialTraceVal ν φ (g⁻¹ • δφ)
  have hfun : (fun t : ℂ ↦ potentialTraceVal ν ((g • φ) + t • δφ)) =
      fun t : ℂ ↦ potentialTraceVal ν (φ + t • (g⁻¹ • δφ)) := funext fun t ↦ by
    have hsm : (g • φ) + t • δφ = g • (φ + t • (g⁻¹ • δφ)) := by
      rw [smul_add, smul_comm g t (g⁻¹ • δφ), smul_inv_smul]
    rw [hsm, potentialTraceVal_smul]
  rw [hfun] at hd1
  exact (hd1.unique hd2).trans (hsol (g⁻¹ • δφ))

/-- Joint F-term, D-term, King self-stability, and cut zero-locus witness on `Cyclic433`:
there exist `ν ∈ genericPotentialSet Cyclic433` and `ψ` simultaneously satisfying F-term
criticality, D-term equations at `selfStabilityZeta`, King self-stability, and exact vanishing
on the cut `Cyclic433.cut01`. -/
theorem exists_generic_selfStable_dterm_cut_cyclic433 :
    ∃ (ν : SimpleCycle Cyclic433 → ℂ)
      (ψ : TauCeti.dimensionRepSpace ℂ Cyclic433 (fun _ ↦ 1)),
      ν ∈ genericPotentialSet Cyclic433 ∧
        IsPotentialSolution ν ψ ∧
        IsDTermSolution (selfStabilityZeta Cyclic433 (fun _ ↦ 1)) ψ ∧
        TauCeti.IsKingStable (selfStabilityZeta Cyclic433 (fun _ ↦ 1)) ψ.toQuiverRep ∧
        (∀ a : Total Cyclic433, a ∈ Cyclic433.cut01 ↔ ψ a.left a.right a.hom = 0) := by
  let idx := Fin 4 × Fin 3 × Fin 3
  let xVar : (idx → ℂ) → Fin 3 → ℂ := fun z s ↦
    match s with | 0 => 1 | 1 => z (0, 0, 0) | 2 => z (1, 0, 0)
  let yVar : (idx → ℂ) → Fin 3 → ℂ := fun z t ↦
    match t with | 0 => 1 | 1 => z (2, 0, 0) | 2 => z (3, 0, 0)
  let partner : Fin 4 → Fin 3 × Fin 3 := fun r ↦
    match r with | 0 => (1, 0) | 1 => (2, 0) | 2 => (0, 1) | 3 => (0, 2)
  let Phi : (idx → ℂ) → (idx → ℂ) := fun z p ↦
    if p.2.1 = 0 ∧ p.2.2 = 0 then
      -∑ q : Fin 3 × Fin 3, if q = (0, 0) then 0 else z (p.1, q.1, q.2) * xVar z q.1 * yVar z q.2
    else z p
  let z₀ : idx → ℂ := fun p ↦
    if p.2.1 = 0 ∧ p.2.2 = 0 then 1 else if p.2 = partner p.1 then 1 else 0
  have hx₀ : ∀ s, xVar z₀ s = 1 := fun s ↦ by fin_cases s <;> simp [xVar, z₀]
  have hy₀ : ∀ t, yVar z₀ t = 1 := fun t ↦ by fin_cases t <;> simp [yVar, z₀]
  let dx : Fin 3 → (idx → ℂ) →L[ℂ] ℂ := fun s ↦ match s with
    | 0 => 0 | 1 => ContinuousLinearMap.proj (0, 0, 0) | 2 => ContinuousLinearMap.proj (1, 0, 0)
  let dy : Fin 3 → (idx → ℂ) →L[ℂ] ℂ := fun t ↦ match t with
    | 0 => 0 | 1 => ContinuousLinearMap.proj (2, 0, 0) | 2 => ContinuousLinearMap.proj (3, 0, 0)
  have hxVar_deriv : ∀ s : Fin 3, HasStrictFDerivAt (fun z ↦ xVar z s) (dx s) z₀ := by
    rintro ⟨s, hs⟩; rcases s with _ | _ | _ | s
    · exact hasStrictFDerivAt_const 1 z₀
    · exact ContinuousLinearMap.hasStrictFDerivAt
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : idx ↦ ℂ) (0, 0, 0))
    · exact ContinuousLinearMap.hasStrictFDerivAt
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : idx ↦ ℂ) (1, 0, 0))
    · omega
  have hyVar_deriv : ∀ t : Fin 3, HasStrictFDerivAt (fun z ↦ yVar z t) (dy t) z₀ := by
    rintro ⟨t, ht⟩; rcases t with _ | _ | _ | t
    · exact hasStrictFDerivAt_const 1 z₀
    · exact ContinuousLinearMap.hasStrictFDerivAt
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : idx ↦ ℂ) (2, 0, 0))
    · exact ContinuousLinearMap.hasStrictFDerivAt
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : idx ↦ ℂ) (3, 0, 0))
    · omega
  let L_fun : (idx → ℂ) →ₗ[ℂ] (idx → ℂ) :=
    { toFun v p :=
        if p.2.1 = 0 ∧ p.2.2 = 0 then -∑ q : Fin 3 × Fin 3, v (p.1, q.1, q.2) else v p
      map_add' v₁ v₂ := funext fun p ↦ by
        simp only [Pi.add_apply]; split_ifs <;> [ (rw [Finset.sum_add_distrib]; ring); rfl]
      map_smul' c v := funext fun p ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> [simp [← Finset.mul_sum, mul_neg]; rfl] }
  let L : (idx → ℂ) →L[ℂ] (idx → ℂ) := L_fun.toContinuousLinearMap
  have hL_inv : Function.LeftInverse L L := fun v ↦ funext fun p ↦ by
    by_cases h : p.2.1 = 0 ∧ p.2.2 = 0
    · obtain ⟨r, s, t⟩ := p; dsimp only at h; rcases h with ⟨rfl, rfl⟩
      simp only [L, LinearMap.coe_toContinuousLinearMap', L_fun, LinearMap.coe_mk, AddHom.coe_mk,
        and_self, ↓reduceIte, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.isValue, one_ne_zero,
        (by decide : (2 : Fin 3) ≠ 0), false_and, and_false]
      ring
    · simp [L, L_fun, h]
  let L_equiv : (idx → ℂ) ≃L[ℂ] (idx → ℂ) :=
    ContinuousLinearEquiv.equivOfInverse L L hL_inv hL_inv
  have hPhi_deriv : HasStrictFDerivAt Phi (L_equiv : (idx → ℂ) →L[ℂ] (idx → ℂ)) z₀ := by
    rw [ContinuousLinearEquiv.toContinuousLinearMap_equivOfInverse]
    refine hasStrictFDerivAt_pi'' fun p ↦ ?_
    by_cases h00 : p.2.1 = 0 ∧ p.2.2 = 0
    · obtain ⟨r, s, t⟩ := p; dsimp only at h00; rcases h00 with ⟨rfl, rfl⟩
      have hterm (q : Fin 3 × Fin 3) :
          HasStrictFDerivAt
            (fun z ↦ if q = (0, 0) then (0 : ℂ) else z (r, q.1, q.2) * xVar z q.1 * yVar z q.2)
            (if q = (0, 0) then 0 else
              ContinuousLinearMap.proj (r, q.1, q.2) + z₀ (r, q.1, q.2) • (dx q.1 + dy q.2))
            z₀ := by
        by_cases hq : q = (0, 0)
        · simp only [hq, ↓reduceIte]; exact hasStrictFDerivAt_const 0 z₀
        · simp only [hq, ↓reduceIte]
          have h1 := ContinuousLinearMap.hasStrictFDerivAt
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : idx ↦ ℂ) (r, q.1, q.2)) (x := z₀)
          convert (h1.mul (hxVar_deriv q.1)).mul (hyVar_deriv q.2) using 1
          · rfl
          · ext v
            simp only [hx₀, hy₀, ContinuousLinearMap.proj_apply, Pi.mul_apply, add_apply,
              smul_apply, smul_eq_mul]
            ring
      convert (HasStrictFDerivAt.sum (u := Finset.univ) fun q _ ↦ hterm q).neg using 1
      · ext z; simp [Phi]
      · ext v
        simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
          ContinuousLinearMap.proj_apply, neg_apply, L,
          LinearMap.coe_toContinuousLinearMap', L_fun, LinearMap.coe_mk, AddHom.coe_mk, and_self,
          ↓reduceIte, Fintype.sum_prod_type, Fin.sum_univ_three]
        fin_cases r <;>
          simp only [z₀, partner, dx, dy, Prod.mk.injEq, Fin.isValue, Fin.zero_eta, Fin.mk_one,
            show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, show (⟨3, by decide⟩ : Fin 4) = 3 from rfl,
            one_ne_zero, zero_ne_one, (by decide : (2 : Fin 3) ≠ 0), (by decide : (0 : Fin 3) ≠ 2),
            (by decide : (1 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 1), and_self, and_false,
            false_and, ↓reduceIte, add_apply, smul_apply, smul_eq_mul,
            ContinuousLinearMap.proj_apply, one_mul, zero_mul, add_zero, zero_add] <;> ring
    · convert ContinuousLinearMap.hasStrictFDerivAt
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : idx ↦ ℂ) p) (x := z₀) using 1
      · ext z; simp [Phi, h00]
      · ext v; simp [L, L_fun, h00]
  let Vnz : Set (idx → ℂ) :=
    {z | z (0, 0, 0) ≠ 0 ∧ z (1, 0, 0) ≠ 0 ∧ z (2, 0, 0) ≠ 0 ∧ z (3, 0, 0) ≠ 0}
  have h0open : IsOpen ({(0 : ℂ)}ᶜ) := isOpen_compl_singleton
  have hcoord (p : idx) : IsOpen {z : idx → ℂ | z p ≠ 0} :=
    (continuous_apply (A := fun _ : idx ↦ ℂ) p).isOpen_preimage {(0 : ℂ)}ᶜ h0open
  have hVnz_open : IsOpen Vnz :=
    (hcoord (0, 0, 0)).inter
      ((hcoord (1, 0, 0)).inter ((hcoord (2, 0, 0)).inter (hcoord (3, 0, 0))))
  have hz0_Vnz : z₀ ∈ Vnz := by simp [Vnz, z₀]
  have him_nhd : Phi '' Vnz ∈ 𝓝 (Phi z₀) := by
    rw [← hPhi_deriv.map_nhds_eq_of_equiv]
    exact Filter.image_mem_map (hVnz_open.mem_nhds hz0_Vnz)
  obtain ⟨U, hU_sub, hU_open, hPhi_U⟩ := mem_nhds_iff.mp him_nhd
  let eHomeo : (idx → ℂ) ≃ₜ (SimpleCycle Cyclic433 → ℂ) :=
    (Homeomorph.piCongrLeft (Y := fun _ : idx ↦ ℂ) Cyclic433.tripleEquivSimpleCycle.symm).symm
  have hpreG_dense : Dense (eHomeo ⁻¹' genericPotentialSet Cyclic433) :=
    dense_genericPotentialSet.preimage eHomeo.isOpenMap
  obtain ⟨μ, hμU, hμG⟩ := hpreG_dense.inter_open_nonempty U hU_open ⟨Phi z₀, hPhi_U⟩
  obtain ⟨z, hzV, hzPhi⟩ := hU_sub hμU
  let ν : SimpleCycle Cyclic433 → ℂ := eHomeo μ
  let φ := Cyclic433.rep433 (xVar z) (yVar z)
  have hpot : IsPotentialSolution ν φ := by
    refine Cyclic433.isPotentialSolution_rep433 ν (xVar z) (yVar z) fun r ↦ ?_
    have hν_eq (r' : Fin 4) (s' t' : Fin 3) :
        ν (Cyclic433.cycleOfTriple r' s' t') = μ (r', s', t') := by
      change μ (Cyclic433.tripleEquivSimpleCycle.symm
        (Cyclic433.tripleEquivSimpleCycle (r', s', t'))) = _
      rw [Equiv.symm_apply_apply]
    simp_rw [hν_eq, ← hzPhi]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ((0 : Fin 3), (0 : Fin 3))),
      show Phi z (r, 0, 0) * xVar z 0 * yVar z 0 = Phi z (r, 0, 0) by simp [xVar, yVar],
      show Phi z (r, 0, 0) = -∑ q : Fin 3 × Fin 3,
        if q = (0, 0) then 0 else z (r, q.1, q.2) * xVar z q.1 * yVar z q.2 by simp [Phi]]
    have hrem : (∑ q ∈ Finset.univ.erase ((0 : Fin 3), (0 : Fin 3)),
        Phi z (r, q.1, q.2) * xVar z q.1 * yVar z q.2) =
        ∑ q : Fin 3 × Fin 3,
          if q = (0, 0) then 0 else z (r, q.1, q.2) * xVar z q.1 * yVar z q.2 := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ ((0 : Fin 3), (0 : Fin 3)))]
      simp only [↓reduceIte, add_zero]; refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hne := Finset.ne_of_mem_erase hq
      simp [Phi, hne, show ¬ (q.1 = 0 ∧ q.2 = 0) from fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)]
    rw [hrem, neg_add_cancel]
  have hstab : TauCeti.IsKingStable (selfStabilityZeta Cyclic433 (fun _ ↦ 1)) φ.toQuiverRep :=
    Cyclic433.isKingStable_rep433 hzV.1 hzV.2.2.1
  obtain ⟨_, g, hgD⟩ :=
    (isKingStable_abelian_iff_exists_gauge_isDTermSolution
      (selfStabilityZeta Cyclic433 (fun _ ↦ 1)) φ).mp hstab
  have hx_ne : ∀ s : Fin 3, xVar z s ≠ 0 := fun s ↦ by
    fin_cases s <;> [exact one_ne_zero; exact hzV.1; exact hzV.2.1]
  have hy_ne : ∀ t : Fin 3, yVar z t ≠ 0 := fun t ↦ by
    fin_cases t <;> [exact one_ne_zero; exact hzV.2.2.1; exact hzV.2.2.2]
  have hφ_zero : ∀ a : Total Cyclic433, a ∈ Cyclic433.cut01 ↔ φ a.left a.right a.hom = 0 := by
    rintro ⟨⟨i⟩, ⟨j⟩, e⟩
    rw [Cyclic433.cut01, Finset.mem_filter]
    fin_cases i <;> fin_cases j
    all_goals try exact Fin.elim0 (e : Fin 0)
    · simp [φ, Cyclic433.rep433]
    · have hnot : ¬ ((⟨1⟩ : Cyclic433) = ⟨0⟩ ∧ (⟨2⟩ : Cyclic433) = ⟨1⟩) := by decide
      refine ⟨fun h ↦ (hnot h.2).elim, fun h0 ↦ ?_⟩
      exact (hx_ne ⟨e.val, e.isLt⟩ (by
        simpa [φ, Cyclic433.rep433] using
          congrArg (fun f : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ) ↦ f 1 0) h0)).elim
    · have hnot : ¬ ((⟨2⟩ : Cyclic433) = ⟨0⟩ ∧ (⟨0⟩ : Cyclic433) = ⟨1⟩) := by decide
      refine ⟨fun h ↦ (hnot h.2).elim, fun h0 ↦ ?_⟩
      exact (hy_ne ⟨e.val, e.isLt⟩ (by
        simpa [φ, Cyclic433.rep433] using
          congrArg (fun f : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ) ↦ f 1 0) h0)).elim
  have hstab_g :
      TauCeti.IsKingStable (selfStabilityZeta Cyclic433 (fun _ ↦ 1)) (g • φ).toQuiverRep :=
    (TauCeti.isKingStable_congr (TauCeti.RepSpace.isoOfSmulEq g rfl)
      (selfStabilityZeta Cyclic433 (fun _ ↦ 1))).mp hstab
  refine ⟨ν, g • φ, hμG, isPotentialSolution_gauge_smul g hpot, hgD, hstab_g, fun a ↦ ?_⟩
  rw [hφ_zero a, TauCeti.RepSpace.gaugeSmul_apply]
  refine ⟨fun h0 ↦ by rw [h0, LinearMap.zero_comp, LinearMap.comp_zero], fun h0 ↦ ?_⟩
  have h' := congrArg (fun m ↦ ((g a.right).symm.toLinearMap.comp m).comp (g a.left).toLinearMap)
    h0
  dsimp only at h'
  rw [LinearMap.comp_zero, LinearMap.zero_comp] at h'
  refine LinearMap.ext fun v ↦ funext fun k ↦ ?_
  have hv := LinearMap.congr_fun h' v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] at hv
  exact congrFun hv k

/-- Sharp joint intended-domain witness on `Cyclic433`: there exist a generic potential
`ν ∈ genericPotentialSet Cyclic433` and an Abelian representation `φ` simultaneously satisfying
`IsPotentialSolution ν φ` and `TauCeti.IsKingStable (selfStabilityZeta Cyclic433 (fun _ ↦ 1))`. -/
theorem exists_generic_selfStable_cyclic433 :
    ∃ (ν : SimpleCycle Cyclic433 → ℂ)
      (φ : TauCeti.dimensionRepSpace ℂ Cyclic433 (fun _ ↦ 1)),
      ν ∈ genericPotentialSet Cyclic433 ∧
        IsPotentialSolution ν φ ∧
        TauCeti.IsKingStable (selfStabilityZeta Cyclic433 (fun _ ↦ 1)) φ.toQuiverRep :=
  let ⟨ν, ψ, hν, hpot, _, hstab, _⟩ := exists_generic_selfStable_dterm_cut_cyclic433
  ⟨ν, ψ, hν, hpot, hstab⟩

end Cyclic433Witness

end Papers.arxiv_2110_06652
