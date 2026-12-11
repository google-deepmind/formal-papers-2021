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

public import Papers.arxiv_2108_03735.ThmSample

/-!
# Theorem 9 (core), part 4: characteristic samples (Definition 25)

Besides the two conditions of Definition 25 we require a witness word for every loop of the live
part of the congruence automaton.  (The paper only asks for the loops that matter for the
acceptance condition, which gives a polynomial bound; asking for all of them lets us avoid
Lemmas 31–34 at the price of an exponential bound on the size of the sample.)
-/

public section

namespace Papers.arxiv_2108_03735

namespace Sprout
variable {α : Type*} [LinearOrder α]

/-- Loops of the live part of the congruence automaton. -/
@[expose] def Loops (L : Set (ℕ → α)) : Set (Set (Cls L × α)) :=
  {X | ∃ w, (TLive L).HasRun w ∧ (TLive L).inf w = X}

/-- The sample contains the minimal (transition) representatives, separating words and loops. -/
@[expose] def CharCond (L : Set (ℕ → α)) (S : Sample α) : Prop :=
  (∀ v ∈ MTR L, ∃ w, prepend v w ∈ S.pos) ∧
  (∀ u ∈ MR L, ∀ v ∈ MTR L, ¬ canonRel L u v → ∃ w,
    (prepend u w ∈ S.pos ∧ prepend v w ∈ S.neg) ∨ (prepend u w ∈ S.neg ∧ prepend v w ∈ S.pos)) ∧
  (∀ X ∈ Loops L, ∃ w, (w ∈ S.pos ∨ w ∈ S.neg) ∧ (TLive L).HasRun w ∧ (TLive L).inf w = X)

lemma CharCond.mono {L : Set (ℕ → α)} {S S' : Sample α} (h : CharCond L S)
    (hp : S.pos ⊆ S'.pos) (hn : S.neg ⊆ S'.neg) : CharCond L S' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun v hv => ?_, fun u hu v hv hne => ?_, fun X hX => ?_⟩
  · obtain ⟨w, hw⟩ := h1 v hv; exact ⟨w, hp hw⟩
  · obtain ⟨w, hw⟩ := h2 u hu v hv hne
    exact ⟨w, hw.imp (fun h => ⟨hp h.1, hn h.2⟩) (fun h => ⟨hn h.1, hp h.2⟩)⟩
  · obtain ⟨w, hw, hr, hi⟩ := h3 X hX
    exact ⟨w, hw.imp (fun h => hp h) (fun h => hn h), hr, hi⟩

lemma finite_select {ι β : Type*} (I : Set ι) (hI : I.Finite) (R : ι → Set β)
    (hne : ∀ i ∈ I, (R i).Nonempty) :
    ∃ W : Set β, W.Finite ∧ (∀ i ∈ I, ∃ w ∈ W, w ∈ R i) ∧ (∀ w ∈ W, ∃ i ∈ I, w ∈ R i) := by
  choose f hf using fun i : I => hne i.1 i.2
  have := hI.to_subtype
  refine ⟨Set.range f, Set.finite_range f, fun i hi => ⟨f ⟨i, hi⟩, ⟨_, rfl⟩, hf ⟨i, hi⟩⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact ⟨i.1, i.2, hf i⟩

variable [Finite α]

/-- **A characteristic sample exists.** It is a finite, consistent sample of ultimately periodic
words satisfying `CharCond`. -/
theorem exists_charSample {κ : AccKind} {L : Set (ℕ → α)} (hL : IsIRCLang κ L) :
    ∃ S0 : Sample α, S0.ConsistentWith L ∧ CharCond L S0 := by
  obtain ⟨hfin, sat, -, hsat⟩ := hL
  -- the three families of witnesses
  obtain ⟨W1, hW1f, hW1a, hW1b⟩ := finite_select (MTR L) (MTR_finite hfin)
    (fun v => {z | ∃ w, IsUP w ∧ z = prepend v w ∧ z ∈ L})
    (fun v hv => by
      obtain ⟨u, hu, a, rfl, hlive⟩ := hv
      obtain ⟨w, hw, hmem⟩ := exists_up_live hsat hlive
      exact ⟨_, w, hw, rfl, hmem⟩)
  obtain ⟨W2, hW2f, hW2a, hW2b⟩ := finite_select
    {p : List α × List α | p.1 ∈ MR L ∧ p.2 ∈ MTR L ∧ ¬ canonRel L p.1 p.2}
    (((MR_finite hfin).prod (MTR_finite hfin)).subset fun p hp => ⟨hp.1, hp.2.1⟩)
    (fun p => {z : (ℕ → α) × (ℕ → α) | ∃ w, IsUP w ∧ z = (prepend p.1 w, prepend p.2 w) ∧
      ¬ (prepend p.1 w ∈ L ↔ prepend p.2 w ∈ L)})
    (fun p hp => by
      obtain ⟨w, hw, hn⟩ := exists_up_sep hsat hp.2.2
      exact ⟨_, w, hw, rfl, hn⟩)
  obtain ⟨W3, hW3f, hW3a, hW3b⟩ := finite_select (Loops L)
    (Set.toFinite (Loops L))
    (fun X => {z | IsUP z ∧ (TLive L).HasRun z ∧ (TLive L).inf z = X})
    (fun X hX => by
      obtain ⟨w, hw, rfl⟩ := hX
      obtain ⟨u, v, hv, hr, hi⟩ := exists_up_same_inf (TLive L) hw
      exact ⟨_, ⟨u, v, hv, rfl⟩, hr, hi⟩)
  let Wall : Set (ℕ → α) := W1 ∪ W3 ∪ (Prod.fst '' W2) ∪ (Prod.snd '' W2)
  have hWup : ∀ z ∈ Wall, IsUP z := by
    rintro z (((hz | hz) | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩)
    · obtain ⟨i, -, w, hw, rfl, -⟩ := hW1b z hz; exact isUP_prepend _ hw
    · obtain ⟨i, -, hz⟩ := hW3b z hz; exact hz.1
    · obtain ⟨i, -, w, hw, rfl, -⟩ := hW2b p hp; exact isUP_prepend _ hw
    · obtain ⟨i, -, w, hw, rfl, -⟩ := hW2b p hp; exact isUP_prepend _ hw
  have hWfin : Wall.Finite :=
    (((hW1f.union hW3f).union (hW2f.image _)).union (hW2f.image _))
  refine ⟨⟨{z | z ∈ Wall ∧ z ∈ L}, {z | z ∈ Wall ∧ z ∉ L}, hWfin.subset fun z h => h.1,
    hWfin.subset fun z h => h.1, fun z h => hWup z h.1, fun z h => hWup z h.1,
    Set.disjoint_left.2 fun z h1 h2 => h2.2 h1.2⟩,
    ⟨fun z h => h.2, Set.disjoint_left.2 fun z h1 h2 => h1.2 h2⟩, ?_⟩
  refine ⟨fun v hv => ?_, fun u hu v hv hne => ?_, fun X hX => ?_⟩
  · obtain ⟨z, hz, w, -, rfl, hzL⟩ := hW1a v hv
    exact ⟨w, Or.inl (Or.inl (Or.inl hz)), hzL⟩
  · obtain ⟨p, hp, w, -, rfl, hn⟩ := hW2a (u, v) ⟨hu, hv, hne⟩
    have h1 : prepend u w ∈ Wall := Or.inl (Or.inr ⟨_, hp, rfl⟩)
    have h2 : prepend v w ∈ Wall := Or.inr ⟨_, hp, rfl⟩
    refine ⟨w, ?_⟩
    by_cases hu' : prepend u w ∈ L
    · exact Or.inl ⟨⟨h1, hu'⟩, ⟨h2, fun hv' => hn ⟨fun _ => hv', fun _ => hu'⟩⟩⟩
    · exact Or.inr ⟨⟨h1, hu'⟩,
        ⟨h2, by_contra fun hv' => hn ⟨fun h => absurd h hu', fun h => absurd h hv'⟩⟩⟩
  · obtain ⟨z, hz, hzu, hzr, hzi⟩ := hW3a X hX
    refine ⟨z, ?_, hzr, hzi⟩
    by_cases hzL : z ∈ L
    · exact Or.inl ⟨Or.inl (Or.inl (Or.inr hz)), hzL⟩
    · exact Or.inr ⟨Or.inl (Or.inl (Or.inr hz)), hzL⟩

end Sprout

end Papers.arxiv_2108_03735
