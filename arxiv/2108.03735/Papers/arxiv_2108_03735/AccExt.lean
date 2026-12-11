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

public import Papers.arxiv_2108_03735.Preliminaries

/-!
# Acceptance types are closed under adding an accepting "gadget"

If `e : γ → γ'` is injective, every condition on `γ` extends to one on `γ'` that agrees on
sets in the image of `e` and accepts every nonempty set of new transitions (outside `range e`).
This is what `Extend` in Sprout needs.
-/

public section

namespace Papers.arxiv_2108_03735

/-- The four acceptance types of the paper. -/
inductive AccKind | buchi | genBuchi | parity | rabin

/-- The acceptance type `Ω` of a kind. -/
@[expose] def AccKind.type : AccKind → (γ : Type*) → AccType γ
  | .buchi => AccType.buchi
  | .genBuchi => AccType.genBuchi
  | .parity => AccType.parity
  | .rabin => AccType.rabin

variable {γ γ' : Type*}

/-- `sat'` extends `sat` along `e` and accepts all nonempty sets of new transitions. -/
@[expose] def ExtendsAlong (e : γ → γ') (sat : Set γ → Prop) (sat' : Set γ' → Prop) : Prop :=
  (∀ X : Set γ, sat' (e '' X) ↔ sat X) ∧
    ∀ X' : Set γ', X' ⊆ (Set.range e)ᶜ → X'.Nonempty → sat' X'

theorem AccKind.extend (κ : AccKind) {e : γ → γ'} (he : Function.Injective e)
    {sat : Set γ → Prop} (h : sat ∈ κ.type γ) : ∃ sat' ∈ κ.type γ', ExtendsAlong e sat sat' := by
  cases κ with
  | buchi =>
    obtain ⟨F, rfl⟩ := h
    refine ⟨BuchiSat (e '' F ∪ (Set.range e)ᶜ), ⟨_, rfl⟩, fun X => ?_, fun X' hX' hne => ?_⟩
    · simp only [BuchiSat]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, hF⟩
        rcases hF with ⟨z, hz, hzy⟩ | hF
        · exact ⟨y, hy, he hzy ▸ hz⟩
        · exact absurd ⟨y, rfl⟩ hF
      · rintro ⟨y, hy, hF⟩
        exact ⟨e y, ⟨y, hy, rfl⟩, Or.inl ⟨y, hF, rfl⟩⟩
    · obtain ⟨x, hx⟩ := hne
      exact ⟨x, hx, Or.inr (hX' hx)⟩
  | genBuchi =>
    obtain ⟨B, hB, rfl⟩ := h
    refine ⟨GenBuchiSat ((fun F => e '' F ∪ (Set.range e)ᶜ) '' B), ⟨_, hB.image _, rfl⟩,
      fun X => ?_, fun X' hX' hne => ?_⟩
    · simp only [GenBuchiSat, Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      refine forall₂_congr fun F _ => ?_
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, hF⟩
        rcases hF with ⟨z, hz, hzy⟩ | hF
        · exact ⟨y, hy, he hzy ▸ hz⟩
        · exact absurd ⟨y, rfl⟩ hF
      · rintro ⟨y, hy, hF⟩
        exact ⟨e y, ⟨y, hy, rfl⟩, Or.inl ⟨y, hF, rfl⟩⟩
    · rintro _ ⟨F, _, rfl⟩
      obtain ⟨x, hx⟩ := hne
      exact ⟨x, hx, Or.inr (hX' hx)⟩
  | parity =>
    obtain ⟨κ, rfl⟩ := h
    let κ' : γ' → ℕ := Function.extend e κ (fun _ => 0)
    have h1 : ∀ y, κ' (e y) = κ y := fun y => he.extend_apply _ _ y
    have h0 : ∀ t, t ∈ (Set.range e)ᶜ → κ' t = 0 := fun t ht =>
      Function.extend_apply' _ _ _ (fun ⟨y, hy⟩ => ht ⟨y, hy⟩)
    refine ⟨ParitySat κ', ⟨_, rfl⟩, fun X => ?_, fun X' hX' hne => ?_⟩
    · constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, hev, hmin⟩
        exact ⟨y, hy, by rwa [h1] at hev, fun z hz => by
          have := hmin (e z) ⟨z, hz, rfl⟩; rwa [h1, h1] at this⟩
      · rintro ⟨y, hy, hev, hmin⟩
        exact ⟨e y, ⟨y, hy, rfl⟩, by rwa [h1], by
          rintro _ ⟨z, hz, rfl⟩; rw [h1, h1]; exact hmin z hz⟩
    · obtain ⟨x, hx⟩ := hne
      exact ⟨x, hx, by rw [h0 x (hX' hx)]; exact ⟨0, rfl⟩,
        fun q hq => by rw [h0 x (hX' hx)]; exact Nat.zero_le _⟩
  | rabin =>
    obtain ⟨R, hR, rfl⟩ := h
    refine ⟨RabinSat ((fun EF : Set γ × Set γ => (e '' EF.1, e '' EF.2)) '' R ∪
        {(Set.range e, (Set.range e)ᶜ)}),
      ⟨_, (hR.image _).union (Set.finite_singleton _), rfl⟩, fun X => ?_, fun X' hX' hne => ?_⟩
    · constructor
      · rintro ⟨EF, hEF | hEF, hd, hn⟩
        · obtain ⟨⟨E, F⟩, hR', rfl⟩ := hEF
          refine ⟨(E, F), hR', ?_, ?_⟩
          · simpa [Set.disjoint_image_iff he] using hd
          · obtain ⟨_, ⟨y, hy, rfl⟩, ⟨z, hz, hzy⟩⟩ := hn
            exact ⟨y, hy, he hzy ▸ hz⟩
        · exfalso
          rw [Set.mem_singleton_iff] at hEF; subst hEF
          obtain ⟨_, ⟨y, hy, rfl⟩, hy'⟩ := hn
          exact hy' ⟨y, rfl⟩
      · rintro ⟨⟨E, F⟩, hR', hd, y, hy, hF⟩
        refine ⟨(e '' E, e '' F), Or.inl ⟨(E, F), hR', rfl⟩, ?_, e y, ⟨y, hy, rfl⟩, y, hF, rfl⟩
        simpa [Set.disjoint_image_iff he] using hd
    · obtain ⟨x, hx⟩ := hne
      refine ⟨_, Or.inr rfl, ?_, x, hx, hX' hx⟩
      exact Set.disjoint_left.2 fun t ht hr => hX' ht hr

end Papers.arxiv_2108_03735
