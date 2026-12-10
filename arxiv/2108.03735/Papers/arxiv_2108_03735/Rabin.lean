module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: León Bohn, Christof Löding, "Constructing
   deterministic $\omega$-automata from examples by an extension of the RPNI algorithm",
   arXiv:2108.03735 (v1), https://arxiv.org/abs/2108.03735. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2108_03735.Basic

/-! # Theorem 5: Rabin consistency (Lemmas 20, 21) -/

public section

namespace Papers.arxiv_2108_03735

namespace PartialCond
variable {α : Type*}

/-- Union of the `⊆`-maximal negative subsets of `P` (`N₁ ∪ … ∪ N_k` in `RabinCons`). -/
@[expose] def negSub (H : PartialCond α) (P : Set α) : Set α :=
  ⋃₀ {N | Maximal (fun N => N ∈ H.neg ∧ N ⊆ P) N}

end PartialCond

open Classical in
/-- `RabinCons`: one pair `(Pᶜ, P \ (N₁ ∪ … ∪ N_k))` per positive set `P`. -/
@[expose] noncomputable def rabinCons {α : Type*} (H : PartialCond α) :
    Option (Set (Set α × Set α)) :=
  if ∃ P ∈ H.pos, P \ H.negSub P = ∅ then none
  else some {EF | ∃ P ∈ H.pos, EF = (Pᶜ, P \ H.negSub P)}

/-- A union of rejected sets is rejected by a Rabin condition. -/
lemma rabin_unsat_sUnion {α : Type*} (R : Set (Set α × Set α)) (A : Set (Set α))
    (hA : ∀ X ∈ A, ¬ RabinSat R X) : ¬ RabinSat R (⋃₀ A) := by
  rintro ⟨⟨E, F⟩, hR, hE, x, ⟨Y, hY, hxY⟩, hxF⟩
  exact hA Y hY ⟨(E, F), hR, hE.mono_left (Set.subset_sUnion_of_mem hY), x, hxY, hxF⟩

/-- Theorem 5 (correctness part; Lemmas 20 and 21). Needs finitely many negative sets. -/
theorem rabinCons_spec {α : Type*} (H : PartialCond α) (hfin : H.neg.Finite) :
    (∀ R, rabinCons H = some R → H.Fits (RabinSat R)) ∧
    (rabinCons H = none ↔ ¬ ∃ R, H.Fits (RabinSat R)) := by
  classical
  unfold rabinCons
  split_ifs with h
  · refine ⟨by simp, ?_⟩
    simp only [true_iff, not_exists]
    obtain ⟨P, hP, hemp⟩ := h
    rintro R ⟨hpos, hneg⟩
    have hsub : P ⊆ ⋃₀ {N | Maximal (fun N => N ∈ H.neg ∧ N ⊆ P) N} := by
      simpa [PartialCond.negSub] using Set.sdiff_eq_empty.1 hemp
    have : P = ⋃₀ {N | Maximal (fun N => N ∈ H.neg ∧ N ⊆ P) N} :=
      hsub.antisymm (Set.sUnion_subset fun N hN => (show N ∈ H.neg ∧ N ⊆ P from hN.1).2)
    refine rabin_unsat_sUnion R {N | Maximal (fun N => N ∈ H.neg ∧ N ⊆ P) N}
      (fun N hN => hneg N (show N ∈ H.neg ∧ N ⊆ P from hN.1).1) (this ▸ hpos P hP)
  · push Not at h
    have fits : H.Fits (RabinSat {EF | ∃ P ∈ H.pos, EF = (Pᶜ, P \ H.negSub P)}) := by
      refine ⟨fun P hP => ⟨(Pᶜ, P \ H.negSub P), ⟨P, hP, rfl⟩, ?_, ?_⟩, ?_⟩
      · exact Set.disjoint_compl_right_iff_subset.2 subset_rfl
      · obtain ⟨x, hx⟩ := h P hP
        exact ⟨x, hx.1, hx⟩
      · rintro N hN ⟨_, ⟨P, hP, rfl⟩, hd, x, hxN, hxP, hxn⟩
        have hNP : N ⊆ P := Set.disjoint_compl_right_iff_subset.1 hd
        obtain ⟨N', hle, hN'⟩ :=
          (hfin.subset (fun N hN => hN.1 : {N | N ∈ H.neg ∧ N ⊆ P} ⊆ H.neg)).exists_le_maximal
          (show N ∈ {N | N ∈ H.neg ∧ N ⊆ P} from ⟨hN, hNP⟩)
        exact hxn ⟨N', hN', hle hxN⟩
    exact ⟨fun R hR => by cases hR; exact fits,
      ⟨fun h' => (nomatch h'), fun h' => absurd ⟨_, fits⟩ h'⟩⟩

end Papers.arxiv_2108_03735
