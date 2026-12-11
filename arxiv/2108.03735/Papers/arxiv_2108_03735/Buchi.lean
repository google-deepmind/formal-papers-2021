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

/-! # Theorem 1: (generalized) Büchi consistency (Lemmas 14, 15) -/

public section

namespace Papers.arxiv_2108_03735

open Classical in
/-- `BuchiCons`: `none` plays the role of `⊥`. -/
@[expose] noncomputable def buchiCons {α : Type*} (H : PartialCond α) : Option (Set α) :=
  if ∃ P ∈ H.pos, P ⊆ ⋃₀ H.neg then none else some ((⋃₀ H.neg)ᶜ)

/-- Lemma 14 (+ Theorem 1, Büchi part). -/
theorem buchiCons_spec {α : Type*} (H : PartialCond α) :
    (∀ F, buchiCons H = some F → H.Fits (BuchiSat F)) ∧
    (buchiCons H = none ↔ ¬ ∃ F, H.Fits (BuchiSat F)) := by
  classical
  unfold buchiCons
  split_ifs with h
  · refine ⟨by simp, ?_⟩
    simp only [true_iff, not_exists]
    obtain ⟨P, hP, hsub⟩ := h
    rintro F ⟨hpos, hneg⟩
    obtain ⟨p, hpP, hpF⟩ := hpos P hP
    obtain ⟨N, hN, hpN⟩ := hsub hpP
    exact hneg N hN ⟨p, hpN, hpF⟩
  · push Not at h
    have fits : H.Fits (BuchiSat (⋃₀ H.neg)ᶜ) := by
      refine ⟨fun P hP => ?_, fun N hN ⟨x, hxN, hxF⟩ => hxF ⟨N, hN, hxN⟩⟩
      obtain ⟨p, hpP, hp⟩ := Set.not_subset.1 (h P hP)
      exact ⟨p, hpP, hp⟩
    exact ⟨fun R hR => by cases hR; exact fits,
      ⟨fun h' => (nomatch h'), fun h' => absurd ⟨_, fits⟩ h'⟩⟩

open Classical in
/-- `genBuchiCons`: complements of the `⊆`-maximal negative sets. -/
@[expose] noncomputable def genBuchiCons {α : Type*} (H : PartialCond α) : Option (Set (Set α)) :=
  if ∃ P ∈ H.pos, ∃ N, Maximal (· ∈ H.neg) N ∧ P ⊆ N then none
  else some {F | ∃ N, Maximal (· ∈ H.neg) N ∧ F = Nᶜ}

/-- Lemma 15 (+ Theorem 1, generalized Büchi part); needs only finitely many negative sets. -/
theorem genBuchiCons_spec {α : Type*} (H : PartialCond α) (hfin : H.neg.Finite) :
    (∀ B, genBuchiCons H = some B → H.Fits (GenBuchiSat B)) ∧
    (genBuchiCons H = none ↔ ¬ ∃ B, H.Fits (GenBuchiSat B)) := by
  classical
  unfold genBuchiCons
  split_ifs with h
  · refine ⟨by simp, ?_⟩
    simp only [true_iff, not_exists]
    obtain ⟨P, hP, N, hN, hsub⟩ := h
    rintro B ⟨hpos, hneg⟩
    refine hneg N hN.1 fun F hF => ?_
    obtain ⟨x, hxP, hxF⟩ := hpos P hP F hF
    exact ⟨x, hsub hxP, hxF⟩
  · push Not at h
    have fits : H.Fits (GenBuchiSat {F | ∃ N, Maximal (· ∈ H.neg) N ∧ F = Nᶜ}) := by
      refine ⟨fun P hP F ⟨N, hN, hF⟩ => ?_, fun N hN hsat => ?_⟩
      · obtain ⟨p, hpP, hp⟩ := Set.not_subset.1 (h P hP N hN)
        exact ⟨p, hpP, hF ▸ hp⟩
      · obtain ⟨N', hle, hN'⟩ := hfin.exists_le_maximal hN
        obtain ⟨x, hxN, hx⟩ := hsat _ ⟨N', hN', rfl⟩
        exact hx (hle hxN)
    exact ⟨fun R hR => by cases hR; exact fits,
      ⟨fun h' => (nomatch h'), fun h' => absurd ⟨_, fits⟩ h'⟩⟩

end Papers.arxiv_2108_03735
