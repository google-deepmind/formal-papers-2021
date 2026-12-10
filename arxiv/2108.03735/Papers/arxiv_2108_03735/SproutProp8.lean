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

public import Papers.arxiv_2108_03735.SproutExtend

/-!
# Proposition 8 (consistency of the output of Sprout)
-/

public section

namespace Papers.arxiv_2108_03735

namespace Sprout
universe u

/-- A deterministic automaton: a transition system with the set of accepting infinity sets. -/
structure Result (α : Type u) where
  /-- The state set. -/
  Q : Type u
  /-- The transition system. -/
  T : TS Q α
  /-- The accepting infinity sets (a Muller-style presentation of the acceptance condition). -/
  acc : Set (Set (Q × α))

/-- The satisfaction predicate of the acceptance condition of a result. -/
@[expose] def Result.sat {α : Type u} (R : Result α) : Set (R.Q × α) → Prop := fun X => X ∈ R.acc

variable {α : Type u} [LinearOrder α]

open Classical in
/-- `Aut(T, S, Ω)`: some `Ω`-condition separating `S` on `T`, if one exists. -/
@[expose] noncomputable def autCond {Q : Type u} (Ω : AccType (Q × α)) (S : Sample α) (T : TS Q α) :
    Set (Q × α) → Prop :=
  if h : ∃ sat ∈ Ω, S.pos ⊆ T.lang sat ∧ Disjoint S.neg (T.lang sat) then Classical.choose h
  else fun _ => False

omit [LinearOrder α] in
/-- `autCond` is a separating `Ω`-condition whenever one exists. -/
lemma autCond_spec {Q : Type u} {Ω : AccType (Q × α)} {S : Sample α} {T : TS Q α}
    (h : ∃ sat ∈ Ω, S.pos ⊆ T.lang sat ∧ Disjoint S.neg (T.lang sat)) :
    autCond Ω S T ∈ Ω ∧ S.pos ⊆ T.lang (autCond Ω S T) ∧
      Disjoint S.neg (T.lang (autCond Ω S T)) := by
  simp only [autCond, dite_eq_left h]
  exact Classical.choose_spec h

/-- Maximal period length `l_e` over the sample. -/
@[expose] noncomputable def perSup (S : Sample α) : ℕ :=
  (S.pos_finite.union S.neg_finite).toFinset.sup perLen

lemma accKind_nonempty (κ : AccKind) (γ : Type*) : (κ.type γ).Nonempty := by
  cases κ
  · exact ⟨BuchiSat ∅, ∅, rfl⟩
  · exact ⟨GenBuchiSat ∅, ∅, Set.finite_empty, rfl⟩
  · exact ⟨ParitySat (fun _ => 0), _, rfl⟩
  · exact ⟨RabinSat ∅, ∅, Set.finite_empty, rfl⟩

/-- Index at which the main loop has stopped. -/
@[expose] noncomputable def stopIdx (κ : AccKind) (S : Sample α) : ℕ :=
  Classical.choose (exists_stop (κ.type (List α × α)) S)

/-- The final configuration of the main loop. -/
@[expose] noncomputable def sproutCfg (κ : AccKind) (S : Sample α) : Cfg α :=
  run (κ.type (List α × α)) S (stopIdx κ S)

lemma sproutCfg_stopped (κ : AccKind) (S : Sample α) :
    step (κ.type (List α × α)) S (sproutCfg κ S) = sproutCfg κ S :=
  (Classical.choose_spec (exists_stop (κ.type (List α × α)) S)).2

/-- **Sprout**: main loop, then `Extend` (if some positive word still escapes) and `Aut`. -/
@[expose] noncomputable def sprout (κ : AccKind) (S : Sample α) : Result α :=
  let c := sproutCfg κ S
  if escSet c.T S = ∅ then ⟨List α, c.T, {X | autCond (κ.type (List α × α)) S c.T X}⟩
  else
    let T' := extTS c.T (exitSet c.T S) (perSup S).factorial
    ⟨List α ⊕ GS α, T', {X | autCond (κ.type ((List α ⊕ GS α) × α)) S T' X}⟩

/-- Escape steps of a stopped configuration with exceeded threshold. -/
lemma exceeded_escape {T : TS (List α) α} {S : Sample α} {ua : List α}
    (hmin : minBy lkey (escSet T S) = some ua) (hth : thres S < ua.dropLast.length)
    {w : ℕ → α} (hw : w ∈ S.pos) {n : ℕ} (hn : EscAt T w n) : thres S < n := by
  obtain ⟨-, hle⟩ := minBy_some hmin
  obtain ⟨p, h1, h2⟩ := hn
  have := hle ((List.range (n + 1)).map w) ⟨w, hw, n, p, h1, h2, rfl⟩
  simp only [lkey, Prod.Lex.toLex_le_toLex] at this
  rcases this with h | ⟨h, -⟩
  · simp at h; simp at hth; omega
  · simp at h; simp at hth; omega

/-- Exit strings of a stopped configuration are `P`-periodic. -/
lemma exit_periodic {T : TS (List α) α} {S : Sample α} {ua : List α}
    (hmin : minBy lkey (escSet T S) = some ua) (hth : thres S < ua.dropLast.length) (q : List α) :
    ∀ y ∈ exitSet T S q, ∀ i, y (i % (perSup S).factorial) = y i := by
  rintro y ⟨w, hw, n, h1, h2, rfl⟩ i
  have hn := exceeded_escape hmin hth hw ⟨q, h1, h2⟩
  have hup := S.pos_up w hw
  have hmem : w ∈ (S.pos_finite.union S.neg_finite).toFinset := by simp [hw]
  have hpre : prefLen w ≤ thres S := by
    have := Finset.le_sup (f := prefLen) hmem
    unfold thres; omega
  have hper : perLen w ∣ (perSup S).factorial :=
    Nat.dvd_factorial (perLen_pos hup) (Finset.le_sup (f := perLen) hmem)
  obtain ⟨k, hk⟩ := hper
  have hp := periodic_iter (periodic_reduced hup)
  have hP : ∀ j, w (n + j + (perSup S).factorial) = w (n + j) := by
    intro j
    rw [hk, mul_comm]; exact hp (n + j) (by omega) k
  have hper' : ∀ j, (fun k => w (n + k)) (j + (perSup S).factorial) = (fun k => w (n + k)) j := by
    intro j; simp only; rw [← add_assoc]; exact hP j
  have := periodic_iter (w := fun k => w (n + k)) (a := 0) (p := (perSup S).factorial)
    (fun j _ => hper' j) (i % (perSup S).factorial) (by omega) (i / (perSup S).factorial)
  simp only at this ⊢
  rw [← this, mul_comm, Nat.mod_add_div]

variable [Finite α]

/-- **Proposition 8**: Sprout returns an `Ω`-automaton consistent with the sample. -/
theorem sprout_consistent (κ : AccKind) (S : Sample α) :
    (sprout κ S).sat ∈ κ.type ((sprout κ S).Q × α) ∧
      S.pos ⊆ (sprout κ S).T.lang (sprout κ S).sat ∧
        Disjoint S.neg ((sprout κ S).T.lang (sprout κ S).sat) := by
  have hinv := inv_run (κ.type (List α × α)) S (accKind_nonempty κ _) (stopIdx κ S)
  have hstop := sproutCfg_stopped κ S
  have hinv' : Inv (κ.type (List α × α)) S (sproutCfg κ S) := hinv
  by_cases hE : escSet (sproutCfg κ S).T S = ∅
  · have e : sprout κ S = ⟨List α, (sproutCfg κ S).T,
        {X | autCond (κ.type (List α × α)) S (sproutCfg κ S).T X}⟩ := by
      simp only [sprout]; exact ite_eq_left_of_eq_true _ _ (eq_true hE)
    rw [e]; dsimp only [Result.sat]
    have hnoesc : ∀ w ∈ S.pos, ¬ (sproutCfg κ S).T.Escaping w := by
      rintro w hw ⟨q, x, n, h1, h2, -⟩
      have : (List.range (n + 1)).map w ∈ escSet (sproutCfg κ S).T S := ⟨w, hw, n, q, h1, h2, rfl⟩
      rw [hE] at this; exact this
    obtain ⟨⟨sat, hΩ, hpos, hneg⟩, -⟩ := hinv'.cons
    have hex : ∃ sat ∈ κ.type (List α × α), S.pos ⊆ (sproutCfg κ S).T.lang sat ∧
        Disjoint S.neg ((sproutCfg κ S).T.lang sat) :=
      ⟨sat, hΩ, fun w hw => hpos ⟨hw, hnoesc w hw⟩, hneg⟩
    exact autCond_spec hex
  · have e : sprout κ S = ⟨List α ⊕ GS α,
        extTS (sproutCfg κ S).T (exitSet (sproutCfg κ S).T S) (perSup S).factorial,
        {X | autCond (κ.type ((List α ⊕ GS α) × α)) S
          (extTS (sproutCfg κ S).T (exitSet (sproutCfg κ S).T S) (perSup S).factorial) X}⟩ := by
      simp only [sprout]; exact ite_eq_right_of_eq_false _ _ (eq_false hE)
    rw [e]; dsimp only [Result.sat]
    rcases stopped_spec _ S _ hstop with h | ⟨ua, hmin, hth⟩
    · exact absurd h hE
    · have hP := exit_periodic hmin hth
      obtain ⟨-, sat', hΩ', hpos, hneg⟩ := extend_spec (P := (perSup S).factorial) κ hinv'.cons
        (Nat.factorial_pos _) (fun q => hP q)
      have hex : ∃ sat ∈ κ.type ((List α ⊕ GS α) × α), S.pos ⊆
          (extTS (sproutCfg κ S).T (exitSet (sproutCfg κ S).T S) (perSup S).factorial).lang sat ∧
          Disjoint S.neg ((extTS (sproutCfg κ S).T (exitSet (sproutCfg κ S).T S)
            (perSup S).factorial).lang sat) := ⟨sat', hΩ', hpos, hneg⟩
      exact autCond_spec hex

end Sprout

end Papers.arxiv_2108_03735
