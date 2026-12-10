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

public import Papers.arxiv_2108_03735.Consistency

/-!
# Lemma 6 (correctness of the reduction): 3-colouring ≤ 3-generalized-Büchi consistency

For a finite directed graph `(V, E)` without self-loops we build the transition system `T_G`
and the sample `S_G` of the paper and show

  `G` is 3-colourable  ⇔  `T_G` is 3-generalized-Büchi-consistent with `S_G`.

Not formalised: that the reduction is polynomial-time, and membership in NP.

Notes. States are `Option V` (`none` is the paper's state `0`).  The paper's sets `F_k` are
sets of states; since we use transition-based acceptance they are sets of transitions
`(q, a)` here.  Self-loops are excluded: for `E i i` the word `p_ii = (iijj)^ω = i^ω`
would be both positive and negative, so `S_G` is not a sample (and `G` is trivially not
3-colourable).
-/

public section

namespace Papers.arxiv_2108_03735

/-- `k`-generalized Büchi conditions: at most `k` sets. -/
@[expose] def AccType.kGenBuchi (k : ℕ) (γ : Type*) : AccType γ :=
  {sat | ∃ B, B.Finite ∧ B.ncard ≤ k ∧ sat = GenBuchiSat B}

namespace Lemma6
variable {V : Type*} [DecidableEq V]

/-- `T_G`: `0 -a→ a` and `a -a→ 0`. -/
@[expose] def TG (V : Type*) [DecidableEq V] : TS (Option V) V where
  q0 := none
  δ q a := match q with
    | none => some (some a)
    | some i => if a = i then some none else none

/-- `i^ω` -/
@[expose] def loopW (i : V) : ℕ → V := upWord [] [i] (by simp)

/-- `(iijj)^ω` -/
@[expose] def pW (i j : V) : ℕ → V := upWord [] [i, i, j, j] (by simp)

omit [DecidableEq V] in
lemma loopW_apply (i : V) (n : ℕ) : loopW i n = i := by simp [loopW, upWord, prepend, cyc]

omit [DecidableEq V] in
lemma pW_apply (i j : V) (n : ℕ) : pW i j n = if n % 4 < 2 then i else j := by
  have h : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h <;>
    simp [pW, upWord, prepend, cyc, h]

lemma loop_reach (i : V) (n : ℕ) :
    (TG V).reach (loopW i) n = some (if n % 2 = 0 then none else some i) := by
  induction n with
  | zero => simp [TS.reach_zero, TG]
  | succ n ih =>
    rw [TS.reach_succ, ih, loopW_apply]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · simp [h, TG, show (n + 1) % 2 = 1 by omega]
    · simp [h, TG, show (n + 1) % 2 = 0 by omega]

/-- State of the run on `(iijj)^ω` after `n` steps. -/
@[expose] def pState (i j : V) (n : ℕ) : Option V :=
  if n % 4 = 1 then some i else if n % 4 = 3 then some j else none

lemma p_reach (i j : V) (n : ℕ) : (TG V).reach (pW i j) n = some (pState i j n) := by
  induction n with
  | zero => simp [TS.reach_zero, TG, pState]
  | succ n ih =>
    rw [TS.reach_succ, ih, pW_apply]
    rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h <;>
      simp [h, TG, pState, show (n + 1) % 4 = (n % 4 + 1) % 4 by omega]

lemma hasRun_loop (i : V) : (TG V).HasRun (loopW i) := fun n => by simp [loop_reach]
lemma hasRun_p (i j : V) : (TG V).HasRun (pW i j) := fun n => by simp [p_reach]

lemma inf_loop (i : V) : (TG V).inf (loopW i) = {(none, i), (some i, i)} := by
  ext ⟨q, a⟩
  simp only [TS.inf, Set.mem_ofPred_eq, loop_reach, loopW_apply, Option.some.injEq,
    Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro h
    obtain ⟨n, -, hq, rfl⟩ := h 0
    by_cases hn : n % 2 = 0 <;> simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) N
    · exact ⟨2 * N, by omega, by simp, rfl⟩
    · exact ⟨2 * N + 1, by omega, by simp [Nat.add_mod], rfl⟩

lemma inf_p (i j : V) : (TG V).inf (pW i j) = (TG V).inf (loopW i) ∪ (TG V).inf (loopW j) := by
  ext ⟨q, a⟩
  rw [inf_loop, inf_loop]
  simp only [TS.inf, Set.mem_ofPred_eq, p_reach, pW_apply, Option.some.injEq,
    Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro h
    obtain ⟨n, -, hq, ha⟩ := h 0
    subst hq
    rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h <;>
      simp_all [pState]
  · intro h N
    rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨4 * N, by omega, by simp [pState], by simp [Nat.mul_mod_right]⟩
    · exact ⟨4 * N + 1, by omega, by simp [pState, Nat.add_mod], by simp [Nat.add_mod]⟩
    · exact ⟨4 * N + 2, by omega, by simp [pState, Nat.add_mod], by simp [Nat.add_mod]⟩
    · exact ⟨4 * N + 3, by omega, by simp [pState, Nat.add_mod], by simp [Nat.add_mod]⟩

lemma inf_loop_letter {i : V} {t : Option V × V} (h : t ∈ (TG V).inf (loopW i)) : t.2 = i := by
  rw [inf_loop] at h; rcases h with rfl | rfl <;> rfl

lemma inf_loop_nonempty (i : V) : ((TG V).inf (loopW i)).Nonempty := by
  rw [inf_loop]; exact ⟨_, Or.inl rfl⟩

variable [Finite V]

/-- The sample `S_G` (for loop-free `E`). -/
@[expose] def SG (E : V → V → Prop) (hE : ∀ i, ¬ E i i) : Sample V where
  pos := {w | ∃ i j, E i j ∧ w = pW i j}
  neg := {w | ∃ i, w = loopW i}
  pos_finite := (Set.finite_range fun p : V × V => pW p.1 p.2).subset
    fun _ ⟨i, j, _, h⟩ => ⟨(i, j), h.symm⟩
  neg_finite := (Set.finite_range loopW).subset fun _ ⟨i, h⟩ => ⟨i, h.symm⟩
  pos_up := fun _ ⟨i, j, _, h⟩ => ⟨[], [i, i, j, j], by simp, h⟩
  neg_up := fun _ ⟨i, h⟩ => ⟨[], [i], by simp, h⟩
  disjoint := Set.disjoint_left.2 fun w ⟨i, j, hij, h⟩ ⟨k, hk⟩ => by
    have h0 := congrFun (h.symm.trans hk) 0
    have h2 := congrFun (h.symm.trans hk) 2
    simp [pW_apply, loopW_apply] at h0 h2
    exact hE i (h0.trans h2.symm ▸ hij)

/-- **Lemma 6** (reduction correctness). -/
theorem three_colorable_iff (E : V → V → Prop) (hE : ∀ i, ¬ E i i) :
    (∃ c : V → Fin 3, ∀ i j, E i j → c i ≠ c j) ↔
      (TG V).OmegaConsistent (AccType.kGenBuchi 3 (Option V × V)) (SG E hE) := by
  have noEsc : ∀ w ∈ (SG E hE).pos ∪ (SG E hE).neg, ¬ (TG V).Escaping w := by
    rintro w (⟨i, j, -, rfl⟩ | ⟨i, rfl⟩) <;> rw [← TS.hasRun_iff_not_escaping]
    exacts [hasRun_p i j, hasRun_loop i]
  have noInd : ¬ ∃ w₁ ∈ (SG E hE).pos, ∃ w₂ ∈ (SG E hE).neg, (TG V).Indistinguishable w₁ w₂ :=
    fun ⟨w₁, h1, w₂, h2, p, x, hx, _⟩ => noEsc w₁ (Or.inl h1) ⟨p, x, hx⟩
  -- consistency with a condition `sat`, spelled out on the sample words
  have spell : ∀ sat, ({w ∈ (SG E hE).pos | ¬ (TG V).Escaping w} ⊆ (TG V).lang sat ∧
        Disjoint (SG E hE).neg ((TG V).lang sat)) ↔
      ((∀ i j, E i j → sat ((TG V).inf (pW i j))) ∧ ∀ i, ¬ sat ((TG V).inf (loopW i))) := by
    intro sat
    constructor
    · rintro ⟨hp, hn⟩
      exact ⟨fun i j hij => (hp ⟨⟨i, j, hij, rfl⟩, noEsc _ (Or.inl ⟨i, j, hij, rfl⟩)⟩).2,
        fun i hs => Set.disjoint_left.1 hn ⟨i, rfl⟩ ⟨hasRun_loop i, hs⟩⟩
    · rintro ⟨hp, hn⟩
      refine ⟨?_, Set.disjoint_left.2 ?_⟩
      · rintro w ⟨⟨i, j, hij, rfl⟩, -⟩
        exact ⟨hasRun_p i j, hp i j hij⟩
      · rintro w ⟨i, rfl⟩ ⟨-, hs⟩
        exact hn i hs
  rw [TS.OmegaConsistent]
  simp only [spell, noInd, not_false_eq_true, and_true]
  constructor
  · rintro ⟨c, hc⟩
    let F : Fin 3 → Set (Option V × V) := fun k => {t | c t.2 ≠ k}
    refine ⟨_, ⟨Set.range F, Set.finite_range F, ?_, rfl⟩, ?_, ?_⟩
    · calc (Set.range F).ncard ≤ (Set.univ : Set (Fin 3)).ncard := by
            rw [← Set.image_univ]; exact Set.ncard_image_le
        _ = 3 := by simp
    · rintro i j hij _ ⟨k, rfl⟩
      obtain ⟨t, ht⟩ := inf_loop_nonempty i
      obtain ⟨s, hs⟩ := inf_loop_nonempty j
      by_cases hk : c i = k
      · refine ⟨s, by rw [inf_p]; exact Or.inr hs, ?_⟩
        simp only [F, Set.mem_ofPred_eq, inf_loop_letter hs]
        exact hk ▸ (hc i j hij).symm
      · exact ⟨t, by rw [inf_p]; exact Or.inl ht, by simpa [F, inf_loop_letter ht] using hk⟩
    · intro i hs
      obtain ⟨t, ht, hF⟩ := hs (F (c i)) ⟨c i, rfl⟩
      exact hF (inf_loop_letter ht ▸ rfl)
  · rintro ⟨_, ⟨B, hBf, hBc, rfl⟩, hp, hn⟩
    -- each negative word is rejected by some set of `B`
    have hg : ∀ i, ∃ F ∈ B, ∀ t ∈ (TG V).inf (loopW i), t ∉ F := by
      intro i
      by_contra h
      push Not at h
      exact hn i fun F hF => by
        obtain ⟨t, ht, htF⟩ := h F hF
        exact ⟨t, ht, htF⟩
    choose g hgB hgF using hg
    let g' : V → B := fun i => ⟨g i, hgB i⟩
    have hproper : ∀ i j, E i j → g' i ≠ g' j := by
      intro i j hij heq
      obtain ⟨t, ht, htF⟩ := hp i j hij (g i) (hgB i)
      rw [inf_p] at ht
      have : g j = g i := congrArg Subtype.val heq.symm
      rcases ht with ht | ht
      · exact hgF i t ht htF
      · exact hgF j t ht (this ▸ htF)
    have : Fintype B := hBf.fintype
    have hcard : Fintype.card B ≤ Fintype.card (Fin 3) := by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; exact hBc
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
    exact ⟨fun i => e (g' i), fun i j hij h => hproper i j hij (e.injective h)⟩

end Lemma6

end Papers.arxiv_2108_03735
