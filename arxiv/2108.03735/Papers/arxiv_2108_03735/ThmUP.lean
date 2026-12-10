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

public import Papers.arxiv_2108_03735.ThmCong

/-!
# Theorem 9 (core), part 2: ultimately periodic witnesses (Lemma 30)
-/

public section

namespace Papers.arxiv_2108_03735

namespace Sprout

section UP
variable {Q α : Type*}

lemma exists_inf_sub {β : Type*} [Finite β] (P : ℕ → Prop) (hP : ∀ N, ∃ n ≥ N, P n) (f : ℕ → β) :
    ∃ y, ∀ N, ∃ n ≥ N, P n ∧ f n = y := by
  by_contra h
  push Not at h
  choose N hN using h
  have := Fintype.ofFinite β
  obtain ⟨n, hn, hPn⟩ := hP (Finset.univ.sup N)
  exact hN (f n) n (le_trans (Finset.le_sup (Finset.mem_univ _)) hn) hPn rfl

variable [Finite Q] [Finite α]

/-- **Lemma 30.** An infinite run has an ultimately periodic word with the same infinity set. -/
theorem exists_up_same_inf (T : TS Q α) {w : ℕ → α} (hw : T.HasRun w) :
    ∃ u v, ∃ hv : v ≠ [], T.HasRun (upWord u v hv) ∧ T.inf (upWord u v hv) = T.inf w := by
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite α
  let s : ℕ → Q := fun n => (T.reach w n).get (hw n)
  have hreach : ∀ n, T.reach w n = some (s n) := fun n => (Option.some_get (hw n)).symm
  have h2 : ∃ N, ∀ n ≥ N, (s n, w n) ∈ T.inf w := by
    have : ∀ t : Q × α, ∃ N, t ∉ T.inf w → ∀ n ≥ N, ¬ (T.reach w n = some t.1 ∧ w n = t.2) := by
      intro t
      by_cases ht : t ∈ T.inf w
      · exact ⟨0, fun h => absurd ht h⟩
      · have : ∃ N, ∀ n ≥ N, ¬ (T.reach w n = some t.1 ∧ w n = t.2) := by
          by_contra hc
          apply ht
          intro N
          by_contra hn
          exact hc ⟨N, fun n hn' h => hn ⟨n, hn', h⟩⟩
        obtain ⟨N, hN⟩ := this
        exact ⟨N, fun _ => hN⟩
    choose N hN using this
    refine ⟨Finset.univ.sup N, fun n hn => ?_⟩
    by_contra hnot
    exact hN (s n, w n) hnot n (le_trans (Finset.le_sup (Finset.mem_univ _)) hn) ⟨hreach n, rfl⟩
  obtain ⟨N, hN⟩ := h2
  obtain ⟨σ, hσ⟩ := exists_inf_sub (fun _ => True) (fun N => ⟨N, le_rfl, trivial⟩) s
  obtain ⟨N1, hN1, -, hσ1⟩ := hσ N
  have h5 : ∀ t : Q × α, ∃ n, t ∈ T.inf w → (N1 ≤ n ∧ T.reach w n = some t.1 ∧ w n = t.2) := by
    intro t
    by_cases ht : t ∈ T.inf w
    · obtain ⟨n, hn, h⟩ := ht N1; exact ⟨n, fun _ => ⟨hn, h⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose nt hnt using h5
  obtain ⟨N2, hN2, -, hσ2⟩ := hσ (max (Finset.univ.sup nt + 1) (N1 + 1))
  have hN2a : N1 < N2 := by omega
  obtain ⟨d, hd⟩ : ∃ d, d = N2 - N1 := ⟨_, rfl⟩
  have hdpos : 0 < d := by omega
  have hN2d : N2 = N1 + d := by omega
  let u : List α := pfx w N1
  let v : List α := (List.range d).map (fun i => w (N1 + i))
  have hvlen : v.length = d := by simp [v]
  have hv : v ≠ [] := by intro h; rw [h] at hvlen; simp at hvlen; omega
  refine ⟨u, v, hv, ?_⟩
  set w' := upWord u v hv with hw'
  have hul : u.length = N1 := by simp [u]
  have F1 : ∀ n < N1, w' n = w n := by
    intro n hn
    change prepend u (cyc v hv) n = w n
    rw [prepend_lt _ _ (by omega)]; simp [u, pfx]
  have F2 : ∀ j < d, w' (N1 + j) = w (N1 + j) := by
    intro j hj
    have h := prepend_ge u (cyc v hv) j
    rw [hul] at h
    change prepend u (cyc v hv) (N1 + j) = w (N1 + j)
    rw [h]
    simp [cyc, v, Nat.mod_eq_of_lt hj]
  have F3 : ∀ n ≥ N1, w' (n + d) = w' n := by
    intro n hn
    have := upWord_periodic u v hv (j := n) (by omega)
    rwa [hvlen] at this
  have F4 : ∀ n ≥ N1, ∀ k, w' (n + d * k) = w' n := by
    intro n hn k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← add_assoc, F3 _ (by omega), ih]
  have R1 : ∀ n ≤ N1, T.reach w' n = T.reach w n := by
    intro n
    induction n with
    | zero => intro _; simp [TS.reach_zero]
    | succ n ih =>
      intro hn
      rw [TS.reach_succ, TS.reach_succ, ih (by omega), F1 n (by omega)]
  have R2 : ∀ j ≤ d, T.reach w' (N1 + j) = T.reach w (N1 + j) := by
    intro j
    induction j with
    | zero => intro _; exact R1 N1 le_rfl
    | succ j ih =>
      intro hj
      rw [← add_assoc, TS.reach_succ, TS.reach_succ, ih (by omega), F2 j (by omega)]
  have R3 : ∀ n ≥ N1, T.reach w' (n + d) = T.reach w' n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      rw [R2 d le_rfl, R1 N1 le_rfl, ← hN2d, hreach N2, hreach N1, hσ1, hσ2]
    | succ n hn ih =>
      rw [show n + 1 + d = (n + d) + 1 by omega, TS.reach_succ, TS.reach_succ, ih, F3 n hn]
  have R4 : ∀ n ≥ N1, ∀ k, T.reach w' (n + d * k) = T.reach w' n := by
    intro n hn k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← add_assoc, R3 _ (by omega), ih]
  have decomp : ∀ n ≥ N1, ∃ j k, j < d ∧ n = N1 + j + d * k := by
    intro n hn
    refine ⟨(n - N1) % d, (n - N1) / d, Nat.mod_lt _ hdpos, ?_⟩
    have := Nat.div_add_mod (n - N1) d
    omega
  have hrun' : T.HasRun w' := by
    intro n
    by_cases hn : n ≤ N1
    · rw [R1 n hn]; exact hw n
    · obtain ⟨j, k, hj, rfl⟩ := decomp n (by omega)
      rw [R4 _ (by omega) k, R2 j hj.le]; exact hw _
  refine ⟨hrun', ?_⟩
  ext ⟨q, a⟩
  constructor
  · intro h
    obtain ⟨n, hn, h1, h2⟩ := h N1
    change T.reach w' n = some q at h1
    change w' n = a at h2
    obtain ⟨j, k, hj, rfl⟩ := decomp n hn
    rw [R4 _ (by omega) k, R2 j hj.le, hreach] at h1
    rw [F4 _ (by omega) k, F2 j hj] at h2
    obtain rfl := Option.some.inj h1
    subst h2
    exact hN _ (by omega)
  · intro h
    obtain ⟨hn1, hr, hw_⟩ := hnt (q, a) h
    have hlt : nt (q, a) < N2 := by
      have : nt (q, a) ≤ Finset.univ.sup nt := Finset.le_sup (Finset.mem_univ _)
      omega
    obtain ⟨j, hj'⟩ : ∃ j, nt (q, a) = N1 + j := ⟨nt (q, a) - N1, by omega⟩
    have hj : j < d := by omega
    rw [hj'] at hr hw_
    intro N
    refine ⟨N1 + j + d * N, ?_, ?_, ?_⟩
    · have : N ≤ d * N := Nat.le_mul_of_pos_left N hdpos
      omega
    · change T.reach w' _ = some q
      rw [R4 _ (by omega) N, R2 j hj.le]; exact hr
    · change w' _ = a
      rw [F4 _ (by omega) N, F2 j hj]; exact hw_

end UP
end Sprout

end Papers.arxiv_2108_03735
