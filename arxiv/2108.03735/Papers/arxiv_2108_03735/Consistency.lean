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
public import Papers.arxiv_2108_03735.Buchi
public import Papers.arxiv_2108_03735.Rabin
public import Papers.arxiv_2108_03735.Parity

/-!
# Section 2 meets Section 3

For a transition system `T` and sample `S`, `Ω`-consistency (Section 2) is decided by the
algorithms of Section 3 applied to the induced partial condition `samplePC T S`,
together with the "no indistinguishable pair" check.
-/

public section

namespace Papers.arxiv_2108_03735

namespace TS
variable {Q α : Type*} (T : TS Q α) (S : Sample α)

/-- The sample has no indistinguishable pair in `S₊ × S₋`. -/
@[expose] def NoIndist : Prop := ¬ ∃ w₁ ∈ S.pos, ∃ w₂ ∈ S.neg, T.Indistinguishable w₁ w₂

lemma samplePC_pos_finite : (T.samplePC S).pos.Finite :=
  (S.pos_finite.image T.inf).subset fun _ ⟨w, hw, _, h⟩ => ⟨w, hw, h.symm⟩

lemma samplePC_neg_finite : (T.samplePC S).neg.Finite :=
  (S.neg_finite.image T.inf).subset fun _ ⟨w, hw, _, h⟩ => ⟨w, hw, h.symm⟩

/-- Infinity sets of infinite runs are nonempty. -/
lemma nonempty_inf [Finite Q] [Finite α] {w : ℕ → α} (hr : T.HasRun w) : (T.inf w).Nonempty := by
  let f : ℕ → Q × α := fun n => ((T.reach w n).get (hr n), w n)
  obtain ⟨t, ht⟩ := Finite.exists_infinite_fiber f
  refine ⟨t, fun N => ?_⟩
  obtain ⟨n, hn, hNn⟩ := (Set.infinite_coe_iff.1 ht).exists_gt N
  have hn' : f n = t := hn
  refine ⟨n, hNn.le, ?_, by rw [← hn']⟩
  rw [← hn']; simp [f]

lemma Fits.consistent {γ : Type*} {H : PartialCond γ} {sat : Set γ → Prop} (h : H.Fits sat) :
    H.Consistent :=
  Set.disjoint_left.2 fun X hp hn => h.2 X hn (h.1 X hp)

/-- Büchi: `T` is Büchi-consistent with `S` iff `BuchiCons` succeeds and there is no
indistinguishable pair. -/
theorem omegaConsistent_buchi :
    T.OmegaConsistent (AccType.buchi (Q × α)) S ↔
      buchiCons (T.samplePC S) ≠ none ∧ T.NoIndist S := by
  rw [omegaConsistent_iff, NoIndist]
  refine and_congr_left fun _ => ?_
  rw [Ne, (buchiCons_spec _).2, not_not]
  exact ⟨fun ⟨_, ⟨F, rfl⟩, h⟩ => ⟨F, h⟩, fun ⟨F, h⟩ => ⟨_, ⟨F, rfl⟩, h⟩⟩

lemma genBuchiCons_finite {γ : Type*} {H : PartialCond γ} {B : Set (Set γ)} (hfin : H.neg.Finite)
    (h : genBuchiCons H = some B) : B.Finite := by
  unfold genBuchiCons at h
  split_ifs at h
  cases h
  exact (hfin.image compl).subset fun F ⟨N, hN, hF⟩ => ⟨N, hN.1, hF.symm⟩

theorem omegaConsistent_genBuchi :
    T.OmegaConsistent (AccType.genBuchi (Q × α)) S ↔
      genBuchiCons (T.samplePC S) ≠ none ∧ T.NoIndist S := by
  rw [omegaConsistent_iff, NoIndist]
  refine and_congr_left fun _ => ?_
  have hs := genBuchiCons_spec (T.samplePC S) (T.samplePC_neg_finite S)
  rw [Ne, hs.2, not_not]
  refine ⟨fun ⟨_, ⟨B, _, rfl⟩, h⟩ => ⟨B, h⟩, fun hex => ?_⟩
  cases hx : genBuchiCons (T.samplePC S) with
  | none => exact absurd hex (hs.2.1 hx)
  | some B =>
    exact ⟨_, ⟨B, genBuchiCons_finite (T.samplePC_neg_finite S) hx, rfl⟩, hs.1 B hx⟩

lemma rabinCons_finite {γ : Type*} {H : PartialCond γ} {R : Set (Set γ × Set γ)}
    (hfin : H.pos.Finite) (h : rabinCons H = some R) : R.Finite := by
  unfold rabinCons at h
  split_ifs at h
  cases h
  exact (hfin.image fun P => (Pᶜ, P \ H.negSub P)).subset fun EF ⟨P, hP, h⟩ => ⟨P, hP, h.symm⟩

theorem omegaConsistent_rabin :
    T.OmegaConsistent (AccType.rabin (Q × α)) S ↔
      rabinCons (T.samplePC S) ≠ none ∧ T.NoIndist S := by
  rw [omegaConsistent_iff, NoIndist]
  refine and_congr_left fun _ => ?_
  have hs := rabinCons_spec (T.samplePC S) (T.samplePC_neg_finite S)
  rw [Ne, hs.2, not_not]
  refine ⟨fun ⟨_, ⟨R, _, rfl⟩, h⟩ => ⟨R, h⟩, fun hex => ?_⟩
  cases hx : rabinCons (T.samplePC S) with
  | none => exact absurd hex (hs.2.1 hx)
  | some R =>
    exact ⟨_, ⟨R, rabinCons_finite (T.samplePC_pos_finite S) hx, rfl⟩, hs.1 R hx⟩

/-- Parity (finite alphabet and state set; `ParityCons` needs a consistent partial condition,
which is also necessary). -/
theorem omegaConsistent_parity [Finite Q] [Finite α] [Nonempty α] [Nonempty Q] :
    T.OmegaConsistent (AccType.parity (Q × α)) S ↔
      (T.samplePC S).Consistent ∧ PartialCond.parityCons (T.samplePC S) ≠ none ∧ T.NoIndist S := by
  rw [omegaConsistent_iff, NoIndist]
  have hfin : (T.samplePC S).all.Finite :=
    (T.samplePC_pos_finite S).union (T.samplePC_neg_finite S)
  have hne : ∀ X ∈ (T.samplePC S).all, X.Nonempty := by
    rintro X (⟨w, hw, he, rfl⟩ | ⟨w, hw, he, rfl⟩) <;>
      exact T.nonempty_inf ((T.hasRun_iff_not_escaping w).2 he)
  have key : (∃ sat ∈ AccType.parity (Q × α), (T.samplePC S).Fits sat) ↔
      (T.samplePC S).Consistent ∧ PartialCond.parityCons (T.samplePC S) ≠ none := by
    constructor
    · rintro ⟨_, ⟨κ, rfl⟩, h⟩
      refine ⟨Fits.consistent h, fun hn => ?_⟩
      exact ((PartialCond.parityCons_spec hfin hne (Fits.consistent h)).2.1 hn) κ h
    · rintro ⟨hc, hn⟩
      cases hx : PartialCond.parityCons (T.samplePC S) with
      | none => exact absurd hx hn
      | some κ => exact ⟨_, ⟨κ, rfl⟩, ((PartialCond.parityCons_spec hfin hne hc).1 κ hx).1⟩
  rw [key, and_assoc]

end TS

end Papers.arxiv_2108_03735
