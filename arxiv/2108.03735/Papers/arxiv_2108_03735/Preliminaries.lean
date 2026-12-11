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

/-!
# Section 2: Preliminaries (Bohn–Löding, MFCS 2021)

* deterministic (partial) transition systems, runs, infinity sets, SCCs;
* acceptance types `Ω` and the language of an automaton;
* ultimately periodic words, samples, consistency;
* canonical right congruence and informative right congruence (IRC);
* escaping words, indistinguishability, `Ω`-consistency of a transition system with a sample;
* the bridge to Section 3: a sample induces a partial condition.

Infinite words are `ℕ → α`.  `δ q a = none` is the paper's `δ(q, a) = ⊥`.
Not covered here: reduced forms of words, sizes of conditions, learners (Section 4).
-/

public section

namespace Papers.arxiv_2108_03735

/-- A deterministic (partial) transition system. -/
structure TS (Q α : Type*) where
  /-- The initial state. -/
  q0 : Q
  /-- The partial transition function (`none` is `⊥`). -/
  δ : Q → α → Option Q

namespace TS
variable {Q α : Type*} (T : TS Q α)

/-- `δ*`. -/
@[expose] def deltaStar (q : Q) (w : List α) : Option Q := w.foldlM T.δ q

/-- State reached after reading the first `n` letters of `w` from `q₀`. -/
@[expose] def reach (w : ℕ → α) (n : ℕ) : Option Q := T.deltaStar T.q0 ((List.range n).map w)

/-- The run of `w` is infinite, i.e. `w` is not escaping. -/
@[expose] def HasRun (w : ℕ → α) : Prop := ∀ n, (T.reach w n).isSome

/-- `inf(ρ)`: the transitions (state–symbol pairs) taken infinitely often. -/
@[expose] def inf (w : ℕ → α) : Set (Q × α) :=
  {t | ∀ N, ∃ n ≥ N, T.reach w n = some t.1 ∧ w n = t.2}

/-- `w` escapes from `p` with exit string `x` (`x = a v` for `w = u a v`, `δ*(q₀,u) = p`,
`δ(p,a) = ⊥`). -/
@[expose] def Escapes (w : ℕ → α) (p : Q) (x : ℕ → α) : Prop :=
  ∃ n, T.reach w n = some p ∧ T.δ p (w n) = none ∧ x = fun k => w (n + k)

/-- `w` escapes `T`: it leaves `T` at some state. -/
@[expose] def Escaping (w : ℕ → α) : Prop := ∃ p x, T.Escapes w p x

/-- Two escaping words escape from the same state with the same exit string. -/
@[expose] def Indistinguishable (w₁ w₂ : ℕ → α) : Prop := ∃ p x, T.Escapes w₁ p x ∧ T.Escapes w₂ p x

/-- `L(⟨T, C⟩)` for a condition given by its satisfaction predicate. -/
@[expose] def lang (sat : Set (Q × α) → Prop) : Set (ℕ → α) := {w | T.HasRun w ∧ sat (T.inf w)}

/-- `C ⊆ Q` is strongly connected. -/
@[expose] def StronglyConnected (C : Set Q) : Prop :=
  C.Nonempty ∧ ∀ p ∈ C, ∀ q ∈ C, ∃ w : List α, w ≠ [] ∧ T.deltaStar p w = some q

/-- Strongly connected components: `⊆`-maximal strongly connected sets. -/
@[expose] def IsSCC (C : Set Q) : Prop := Maximal T.StronglyConnected C

/-- `δ` is total. -/
@[expose] def Complete : Prop := ∀ q a, (T.δ q a).isSome

lemma reach_zero (w : ℕ → α) : T.reach w 0 = some T.q0 := by simp [reach, deltaStar]

lemma reach_succ (w : ℕ → α) (n : ℕ) :
    T.reach w (n + 1) = (T.reach w n).bind (fun q => T.δ q (w n)) := by
  simp [reach, deltaStar, List.range_succ, List.foldlM_append]

/-- A word is non-escaping iff its run is infinite. -/
lemma hasRun_iff_not_escaping (w : ℕ → α) : T.HasRun w ↔ ¬ T.Escaping w := by
  constructor
  · rintro hr ⟨p, x, n, hp, hδ, -⟩
    have := hr (n + 1)
    simp [reach_succ, hp, hδ] at this
  · intro hne
    have : ∀ n, (T.reach w n).isSome := by
      intro n
      induction n with
      | zero => simp [reach_zero]
      | succ n ih =>
        obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ih
        rw [reach_succ, hp]
        by_contra h
        exact hne ⟨p, _, n, hp, by simpa using h, rfl⟩
    exact this

end TS

/-! ### Acceptance types -/

/-- An acceptance type `Ω` is a set of satisfaction predicates on sets of transitions. -/
abbrev AccType (γ : Type*) := Set (Set γ → Prop)

/-- Büchi conditions. -/
@[expose] def AccType.buchi (γ : Type*) : AccType γ := {sat | ∃ F, sat = BuchiSat F}
/-- Generalized Büchi conditions (finitely many sets). -/
@[expose] def AccType.genBuchi (γ : Type*) : AccType γ :=
  {sat | ∃ B, B.Finite ∧ sat = GenBuchiSat B}
/-- Parity conditions. -/
@[expose] def AccType.parity (γ : Type*) : AccType γ := {sat | ∃ κ : γ → ℕ, sat = ParitySat κ}
/-- Rabin conditions (finitely many pairs). -/
@[expose] def AccType.rabin (γ : Type*) : AccType γ := {sat | ∃ R, R.Finite ∧ sat = RabinSat R}

/-! ### Words, samples -/

section Words
variable {α : Type*}

/-- `u · w` for a finite `u` and an infinite `w`. -/
@[expose] def prepend (u : List α) (w : ℕ → α) : ℕ → α :=
  fun n => if h : n < u.length then u[n] else w (n - u.length)

/-- `vᵚ` for `v ≠ ε`. -/
@[expose] def cyc (v : List α) (hv : v ≠ []) : ℕ → α :=
  fun n => v[n % v.length]'(Nat.mod_lt _ (List.length_pos_iff.2 hv))

/-- `u vᵚ`. -/
@[expose] def upWord (u v : List α) (hv : v ≠ []) : ℕ → α := prepend u (cyc v hv)

/-- Ultimately periodic words `UP_Σ`. -/
@[expose] def IsUP (w : ℕ → α) : Prop := ∃ u v, ∃ hv : v ≠ [], w = upWord u v hv

/-- A sample: disjoint finite sets of positive and negative ultimately periodic words. -/
structure Sample (α : Type*) where
  /-- The positive example words `S₊`. -/
  pos : Set (ℕ → α)
  /-- The negative example words `S₋`. -/
  neg : Set (ℕ → α)
  pos_finite : pos.Finite
  neg_finite : neg.Finite
  pos_up : ∀ w ∈ pos, IsUP w
  neg_up : ∀ w ∈ neg, IsUP w
  disjoint : Disjoint pos neg

namespace Sample
variable (S : Sample α)

/-- `S` is consistent with the language `L`. -/
@[expose] def ConsistentWith (L : Set (ℕ → α)) : Prop := S.pos ⊆ L ∧ Disjoint S.neg L

end Sample

/-! ### Right congruences -/

/-- `u ∼_L v` iff `u⁻¹L = v⁻¹L`. -/
@[expose] def canonRel (L : Set (ℕ → α)) (u v : List α) : Prop :=
  ∀ w, prepend u w ∈ L ↔ prepend v w ∈ L

/-- Right congruence on finite words. -/
@[expose] def IsRightCong (r : List α → List α → Prop) : Prop :=
  Equivalence r ∧ ∀ u v a, r u v → r (u ++ [a]) (v ++ [a])

lemma prepend_append_singleton (u : List α) (a : α) (w : ℕ → α) :
    prepend (u ++ [a]) w = prepend u (Stream'.cons a w) := by
  funext n
  simp only [prepend, List.length_append, List.length_singleton, Stream'.cons]
  by_cases h1 : n < u.length
  · have h0 : n < u.length + 1 := by omega
    simp [h1, h0, List.getElem_append_left]
  · by_cases h2 : n = u.length
    · subst h2; simp
    · have h3 : ¬ n < u.length + 1 := by omega
      have h4 : n - u.length = (n - (u.length + 1)) + 1 := by omega
      simp [h1, h3, h4]

/-- `∼_L` is a right congruence. -/
theorem canonRel_isRightCong (L : Set (ℕ → α)) : IsRightCong (canonRel L) := by
  refine ⟨⟨fun _ _ => Iff.rfl, fun h w => (h w).symm, fun h h' w => (h w).trans (h' w)⟩,
    fun u v a h w => ?_⟩
  simpa only [prepend_append_singleton] using h (Stream'.cons a w)

/-- `ind(L)`: number of classes of `∼_L`. -/
@[expose] noncomputable def ind (L : Set (ℕ → α)) : ℕ :=
  Nat.card (Quotient (⟨canonRel L, (canonRel_isRightCong L).1⟩ : Setoid (List α)))

namespace TS
variable {Q : Type*} (T : TS Q α)

/-- An automaton `⟨T, C⟩` has an informative right congruence (IRC). -/
@[expose] def IsIRC (sat : Set (Q × α) → Prop) : Prop :=
  ∀ u v, canonRel (T.lang sat) u v → T.deltaStar T.q0 u = T.deltaStar T.q0 v

/-- `L` has an `Ω`-IRC: some complete `Ω`-automaton with an IRC recognises it. -/
@[expose] def HasIRC (Ω : AccType (Q × α)) (L : Set (ℕ → α)) : Prop :=
  T.Complete ∧ ∃ sat ∈ Ω, T.IsIRC sat ∧ T.lang sat = L

/-! ### Ω-consistency of a transition system with a sample -/

/-- `T` is `Ω`-consistent with `S`. -/
@[expose] def OmegaConsistent (Ω : AccType (Q × α)) (S : Sample α) : Prop :=
  (∃ sat ∈ Ω, {w ∈ S.pos | ¬ T.Escaping w} ⊆ T.lang sat ∧ Disjoint S.neg (T.lang sat)) ∧
  ¬ ∃ w₁ ∈ S.pos, ∃ w₂ ∈ S.neg, T.Indistinguishable w₁ w₂

/-- The partial condition induced by the (non-escaping) sample words. -/
@[expose] def samplePC (S : Sample α) : PartialCond (Q × α) where
  pos := {X | ∃ w ∈ S.pos, ¬ T.Escaping w ∧ X = T.inf w}
  neg := {X | ∃ w ∈ S.neg, ¬ T.Escaping w ∧ X = T.inf w}

/-- Bridge to Section 3: separating the sample by `sat` is the same as `sat` being consistent
with the induced partial condition. -/
theorem fits_samplePC_iff (S : Sample α) (sat : Set (Q × α) → Prop) :
    (T.samplePC S).Fits sat ↔
      ({w ∈ S.pos | ¬ T.Escaping w} ⊆ T.lang sat ∧ Disjoint S.neg (T.lang sat)) := by
  constructor
  · rintro ⟨hp, hn⟩
    refine ⟨fun w ⟨hw, he⟩ => ⟨(T.hasRun_iff_not_escaping w).2 he, hp _ ⟨w, hw, he, rfl⟩⟩,
      Set.disjoint_left.2 fun w hw ⟨hr, hs⟩ => hn _ ⟨w, hw, ?_, rfl⟩ hs⟩
    exact (T.hasRun_iff_not_escaping w).1 hr
  · rintro ⟨hp, hn⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨w, hw, he, rfl⟩
      exact (hp ⟨hw, he⟩).2
    · rintro _ ⟨w, hw, he, rfl⟩ hs
      exact Set.disjoint_left.1 hn hw ⟨(T.hasRun_iff_not_escaping w).2 he, hs⟩

/-- `Ω`-consistency of `T` with `S` = `Ω`-Consistency (Section 3) for the induced partial
condition, plus no indistinguishable positive/negative pair. -/
theorem omegaConsistent_iff (Ω : AccType (Q × α)) (S : Sample α) :
    T.OmegaConsistent Ω S ↔
      (∃ sat ∈ Ω, (T.samplePC S).Fits sat) ∧
        ¬ ∃ w₁ ∈ S.pos, ∃ w₂ ∈ S.neg, T.Indistinguishable w₁ w₂ := by
  simp only [OmegaConsistent, fits_samplePC_iff]

end TS
end Words

end Papers.arxiv_2108_03735
