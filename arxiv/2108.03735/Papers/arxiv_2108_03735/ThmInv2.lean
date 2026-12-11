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

public import Papers.arxiv_2108_03735.ThmHom

/-!
# Theorem 9 (core), part 6: Lemma 23, Lemma 28 and helper facts about Sprout configurations
-/

public section

namespace Papers.arxiv_2108_03735

namespace Sprout
variable {α : Type*} [LinearOrder α] [Finite α]

/-! ### Lemma 23 -/

omit [LinearOrder α] [Finite α] in
lemma up_eq_of_agree {w1 w2 : ℕ → α} (h1 : IsUP w1) (h2 : IsUP w2)
    (h : ∀ i < max (prefLen w1) (prefLen w2) + perLen w1 * perLen w2, w1 i = w2 i) : w1 = w2 := by
  have p1 := perLen_pos h1
  have p2 := perLen_pos h2
  have hp1 := periodic_iter (periodic_reduced h1)
  have hp2 := periodic_iter (periodic_reduced h2)
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < max (prefLen w1) (prefLen w2) + perLen w1 * perLen w2
    · exact h n hn
    · push Not at hn
      have hP : 0 < perLen w1 * perLen w2 := Nat.mul_pos p1 p2
      obtain ⟨j, hj⟩ : ∃ j, j = n - perLen w1 * perLen w2 := ⟨_, rfl⟩
      have hjn : n = j + perLen w1 * perLen w2 := by omega
      have hj1 : prefLen w1 ≤ j := by omega
      have hj2 : prefLen w2 ≤ j := by omega
      have e1 := hp1 j hj1 (perLen w2)
      have e2 := hp2 j hj2 (perLen w1)
      have c : j + perLen w1 * perLen w2 = j + perLen w2 * perLen w1 := by rw [mul_comm]
      have a1 : w1 n = w1 j := by rw [hjn, c]; exact e1
      have a2 : w2 n = w2 j := by rw [hjn]; exact e2
      rw [a1, a2]
      exact ih j (by omega)

/-! ### sample bounds -/

omit [LinearOrder α] [Finite α] in
lemma prefLen_le_sup {S : Sample α} {w : ℕ → α} (hw : w ∈ S.pos ∨ w ∈ S.neg) :
    prefLen w ≤ (S.pos_finite.union S.neg_finite).toFinset.sup prefLen :=
  Finset.le_sup (f := prefLen) (by simpa using hw)

omit [LinearOrder α] [Finite α] in
lemma perLen_le_sup {S : Sample α} {w : ℕ → α} (hw : w ∈ S.pos ∨ w ∈ S.neg) :
    perLen w ≤ perSup S :=
  Finset.le_sup (f := perLen) (by simpa using hw)

omit [LinearOrder α] [Finite α] in
lemma isUP_of_mem {S : Sample α} {w : ℕ → α} (hw : w ∈ S.pos ∨ w ∈ S.neg) : IsUP w :=
  hw.elim (S.pos_up w) (S.neg_up w)

omit [Finite α] in
/-- **Lemma 28 (length bound).** Every minimal representative is shorter than the threshold. -/
theorem MR_len_le {L : Set (ℕ → α)} {S : Sample α} (hC : CharCond L S) :
    ∀ p ∈ MR L, p.length ≤ thres S - 1 := by
  intro p hp
  rcases List.eq_nil_or_concat p with rfl | ⟨p', b, rfl⟩
  · simp
  simp only [List.concat_eq_append] at hp ⊢
  have hp' : p' ∈ MR L := MR_dropLast hp
  have hMTR : p' ++ [b] ∈ MTR L := ⟨p', hp', b, rfl, hp.1⟩
  have hne : ¬ canonRel L p' (p' ++ [b]) := by
    intro h
    have := hp.2 p' (canonRel_symm h)
    exact absurd (lkey_lt_of_length (by simp : p'.length < (p' ++ [b]).length)) (not_lt.2 this)
  obtain ⟨w, hw⟩ := hC.2.1 p' hp' _ hMTR hne
  have hmem : (prepend p' w ∈ S.pos ∨ prepend p' w ∈ S.neg) ∧
      (prepend (p' ++ [b]) w ∈ S.pos ∨ prepend (p' ++ [b]) w ∈ S.neg) := by
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨Or.inl h1, Or.inr h2⟩
    · exact ⟨Or.inr h1, Or.inl h2⟩
  have hdiff : prepend p' w ≠ prepend (p' ++ [b]) w := by
    intro h
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Set.disjoint_left.1 S.disjoint h1 (h ▸ h2)
    · exact Set.disjoint_left.1 S.disjoint (h ▸ h2) h1
  by_contra hlen
  apply hdiff
  refine up_eq_of_agree (isUP_of_mem hmem.1) (isUP_of_mem hmem.2) fun i hi => ?_
  by_cases hi' : i < p'.length
  · rw [prepend_lt _ _ hi', prepend_lt _ _ (by simp; omega)]
    simp [List.getElem_append_left hi']
  · exfalso
    have b1 : max (prefLen (prepend p' w)) (prefLen (prepend (p' ++ [b]) w)) ≤
        (S.pos_finite.union S.neg_finite).toFinset.sup prefLen :=
      max_le (prefLen_le_sup hmem.1) (prefLen_le_sup hmem.2)
    have b2 : perLen (prepend p' w) * perLen (prepend (p' ++ [b]) w) ≤ perSup S ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (perLen_le_sup hmem.1) (perLen_le_sup hmem.2)
    have hth : thres S =
        (S.pos_finite.union S.neg_finite).toFinset.sup prefLen + perSup S ^ 2 + 1 := rfl
    obtain ⟨E, hE⟩ : ∃ E, E = perSup S ^ 2 := ⟨_, rfl⟩
    rw [← hE] at b2 hth
    simp only [List.length_append, List.length_singleton] at hlen
    omega


/-! ### the invariant -/

/-- Lemma 27's invariant: the configuration is a homomorphic image in the congruence automaton,
all its states are minimal representatives and all its transitions are live. -/
structure Inv2 (L : Set (ℕ → α)) (c : Cfg α) : Prop where
  hd : HomData L c.T (c.Q : Set (List α))
  live : ∀ r b r', c.T.δ r b = some r' → Live L (r ++ [b])

omit [LinearOrder α] [Finite α] in
lemma star_self {Ω : AccType (List α × α)} {S : Sample α} {c : Cfg α} (H : Inv Ω S c) :
    ∀ n, ∀ q ∈ c.Q, q.length = n → c.T.deltaStar c.T.q0 q = some q := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro q hq hn
    by_cases h0 : q = []
    · subst h0; simp [TS.deltaStar, H.q0.1]
    · obtain ⟨v, b, rfl, hd⟩ := H.named q hq h0
      have hv : v ∈ c.Q := (H.closed _ _ _ hd).1
      have := ih v.length (by simp at hn; omega) v hv rfl
      rw [deltaStar_snoc, this]; simpa using hd

omit [LinearOrder α] [Finite α] in
lemma addEdge_deltaStar {T : TS (List α) α} {p t : List α} {a : α} (hu : T.δ p a = none) :
    ∀ (s : List α) {r : List α}, T.deltaStar T.q0 s = some r →
      (addEdge T p a t).deltaStar T.q0 s = some r := by
  intro s
  induction s using List.reverseRecOn with
  | nil => intro r h; simpa [TS.deltaStar] using h
  | append_singleton s b ih =>
    intro r h
    rw [deltaStar_snoc] at h ⊢
    rcases hs : T.deltaStar T.q0 s with _ | r0
    · simp [hs] at h
    · simp [hs] at h
      have := ih hs
      simp [this, addEdge_old hu h]

omit [Finite α] in
/-- Escape prefixes are processed in length-lexicographic order: a positive word that agrees with
`m` on its first `|m|` letters does not escape before `m` if `m` is smaller than the current
escape prefix. -/
lemma reach_isSome_of_lt {c : Cfg α} {S : Sample α} {ua : List α}
    (hmin : minBy lkey (escSet c.T S) = some ua) {w' : ℕ → α} (hw' : w' ∈ S.pos) {m : List α}
    (hm : pfx w' m.length = m) (hlt : lkey m < lkey ua) :
    ∀ n ≤ m.length, (c.T.reach w' n).isSome := by
  intro n hn
  by_contra hns
  have hex : ∃ k, ¬ (c.T.reach w' k).isSome := ⟨n, hns⟩
  have hk : ¬ (c.T.reach w' (Nat.find hex)).isSome := Nat.find_spec hex
  have hkn : Nat.find hex ≤ n := Nat.find_min' hex hns
  have hk0 : Nat.find hex ≠ 0 := by
    intro h; rw [h] at hk; simp [TS.reach_zero] at hk
  obtain ⟨k', hk'⟩ : ∃ k', Nat.find hex = k' + 1 := Nat.exists_eq_succ_of_ne_zero hk0
  have hprev : (c.T.reach w' k').isSome := by
    by_contra h; exact Nat.find_min hex (by omega) h
  obtain ⟨p0, hp0⟩ := Option.isSome_iff_exists.1 hprev
  rw [hk', TS.reach_succ, hp0] at hk
  have hδ : c.T.δ p0 (w' k') = none := by simpa using hk
  have hesc : pfx w' (k' + 1) ∈ escSet c.T S := ⟨w', hw', k', p0, hp0, hδ, rfl⟩
  have hle := (minBy_some hmin).2 _ hesc
  have h3 : lkey (pfx w' (k' + 1)) ≤ lkey m := by
    rcases Nat.lt_or_ge (k' + 1) m.length with h | h
    · exact (lkey_lt_of_length (by simpa using h)).le
    · have : k' + 1 = m.length := by omega
      rw [← hm, this]
  exact absurd (lt_of_le_of_lt (le_trans hle h3) hlt) (lt_irrefl _)


omit [Finite α] in
lemma Inv2.withEdge {L : Set (ℕ → α)} {c : Cfg α} (H : Inv2 L c) {p t : List α} {a : α}
    {Q' : Finset (List α)} (hsub : c.Q ⊆ Q') (hp : p ∈ Q') (ht : t ∈ Q')
    (hrel : canonRel L (p ++ [a]) t) (hlive : Live L (p ++ [a])) (hmr : ∀ q ∈ Q', q ∈ MR L) :
    Inv2 L (⟨addEdge c.T p a t, Q'⟩ : Cfg α) := by
  refine ⟨⟨H.hd.q0, hsub H.hd.q0mem, ?_, ?_, hmr⟩, ?_⟩
  · intro r b r' h
    simp only [addEdge] at h
    split_ifs at h with hc
    · cases h; exact ⟨hc.1 ▸ hp, ht⟩
    · have x := H.hd.closed _ _ _ h
      exact ⟨hsub x.1, hsub x.2⟩
  · intro r b r' h
    simp only [addEdge] at h
    split_ifs at h with hc
    · cases h; obtain ⟨rfl, rfl⟩ := hc; exact hrel
    · exact H.hd.hom _ _ _ h
  · intro r b r' h
    simp only [addEdge] at h
    split_ifs at h with hc
    · obtain ⟨rfl, rfl⟩ := hc; exact hlive
    · exact H.live _ _ _ h

omit [Finite α] in
lemma lkey_nil_le (v : List α) : lkey ([] : List α) ≤ lkey v := by
  cases v with
  | nil => exact le_rfl
  | cons x v => exact (lkey_lt_of_length (by simp)).le

omit [Finite α] in
lemma Inv2.init {L : Set (ℕ → α)} (h0 : Live L []) : Inv2 L (Cfg.init : Cfg α) := by
  refine ⟨⟨rfl, by simp [Cfg.init], ?_, ?_, ?_⟩, ?_⟩
  · intro r b r' h; simp [Cfg.init, initTS] at h
  · intro r b r' h; simp [Cfg.init, initTS] at h
  · intro q hq
    simp only [Cfg.init, Finset.coe_singleton, Set.mem_singleton_iff] at hq
    subst hq
    exact ⟨h0, fun v _ => lkey_nil_le v⟩
  · intro r b r' h; simp [Cfg.init, initTS] at h

/-- **Lemma 27**, one step: Sprout keeps the invariant on every sample containing a
characteristic sample of `L`. -/
theorem Inv2.step {κ : AccKind} {L : Set (ℕ → α)} {satL : Set (Cls L × α) → Prop}
    (hsat : (TL L).lang satL = L) (hΩ : satL ∈ κ.type (Cls L × α)) {S : Sample α}
    (hS : S.ConsistentWith L) (hC : CharCond L S) {c : Cfg α}
    (H : Inv (κ.type (List α × α)) S c) (H2 : Inv2 L c) :
    Inv2 L (step (κ.type (List α × α)) S c) := by
  unfold Sprout.step
  split
  · exact H2
  · rename_i ua hmin
    obtain ⟨⟨w, hwS, hw⟩, hle⟩ := minBy_some hmin
    obtain ⟨n, p, h1, h2, rfl⟩ := hw
    have hl : (List.range (n + 1)).map w = (List.range n).map w ++ [w n] := by
      simp [List.range_succ]
    split
    · exact H2
    · rename_i a' ha'
      rw [hl] at ha'
      simp only [List.getLast?_append, List.getLast?_singleton, List.getLast?_map, Option.some_or,
          Option.some.injEq] at ha'; subst ha'
      split_ifs with hth
      · exact H2
      · split
        · exact H2
        · rename_i û hû
          rw [hl] at hû
          simp only [ne_eq, List.cons_ne_self, not_false_eq_true, List.dropLast_append_of_ne_nil,
              List.dropLast_singleton, List.append_nil] at hû
          have h1' : c.T.deltaStar c.T.q0 ((List.range n).map w) = some p := h1
          have hûp : û = p := by rw [h1'] at hû; exact (Option.some.inj hû).symm
          have h1û : c.T.reach w n = some û := hûp ▸ h1
          have h2û : c.T.δ û (w n) = none := hûp ▸ h2
          have hreach := H2.hd.reach h1û
          have hûQ : û ∈ c.Q := hreach.2
          have hûMR : û ∈ MR L := H2.hd.mr û hreach.2
          have hlive : Live L (û ++ [w n]) := by
            have hL : Live L (pfx w (n + 1)) := ⟨_, by rw [prepend_pfx]; exact hS.1 hwS⟩
            rw [pfx_succ] at hL
            exact (Live.congr (canonRel_append hreach.1 (w n))).1 hL
          have hMTR : û ++ [w n] ∈ MTR L := ⟨û, hûMR, w n, rfl, hlive⟩
          have hkey : lkey (û ++ [w n]) ≤ lkey ((List.range (n + 1)).map w) := by
            rw [hl]
            exact lkey_append_mono (hûMR.2 _ (canonRel_symm hreach.1)) _
          split
          · rename_i q hq
            obtain ⟨⟨hqQ, hqc⟩, -⟩ := minBy_some hq
            have hrel : canonRel L (û ++ [w n]) q := by
              by_contra hne
              have hqMR := H2.hd.mr q hqQ
              obtain ⟨w3, hw3⟩ := hC.2.1 q hqMR (û ++ [w n]) hMTR (fun h => hne (canonRel_symm h))
              have dq := addEdge_deltaStar (t := q) h2û _ (star_self H q.length q hqQ rfl)
              have dpa : (addEdge c.T û (w n) q).deltaStar (addEdge c.T û (w n) q).q0
                  (û ++ [w n]) = some q := by
                rw [deltaStar_snoc]
                have := addEdge_deltaStar (t := q) h2û _ (star_self H û.length û hûQ rfl)
                have e : (addEdge c.T û (w n) q).deltaStar (addEdge c.T û (w n) q).q0 û = some û :=
                  this
                rw [e]
                simp [addEdge]
              rcases hw3 with ⟨h3p, h3n⟩ | ⟨h3n, h3p⟩
              · exact hqc.no_same_state dq dpa h3p h3n
              · exact hqc.no_same_state dpa dq h3p h3n
            exact H2.withEdge (Finset.Subset.refl _) hûQ hqQ hrel hlive
              (fun q hq => H2.hd.mr q hq)
          · rename_i hnone
            have hMR : û ++ [w n] ∈ MR L := by
              obtain ⟨m, hmMR, hrel, hlk⟩ := exists_mr hlive
              by_cases hm : m = û ++ [w n]
              · exact hm ▸ hmMR
              · exfalso
                have hlt : lkey m < lkey (û ++ [w n]) :=
                  lt_of_le_of_ne hlk (fun h => hm (lkey_injective h))
                have hmQ : m ∈ c.Q := by
                  by_cases hm0 : m = []
                  · subst hm0; exact H.q0.2
                  · obtain ⟨m', b, hmeq⟩ := (List.eq_nil_or_concat m).resolve_left hm0
                    rw [List.concat_eq_append] at hmeq
                    subst hmeq
                    have hm' : m' ∈ MR L := MR_dropLast hmMR
                    have hmT : m' ++ [b] ∈ MTR L := ⟨m', hm', b, rfl, hmMR.1⟩
                    obtain ⟨w3, hw3⟩ := hC.1 _ hmT
                    have hsome := reach_isSome_of_lt hmin hw3 (m := m' ++ [b])
                      (pfx_prepend _ w3) (lt_of_lt_of_le hlt hkey)
                    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (hsome _ le_rfl)
                    have hr' := H2.hd.reach hr
                    rw [pfx_prepend] at hr'
                    have := mr_unique hmMR (H2.hd.mr r hr'.2) hr'.1
                    exact this ▸ hr'.2
                have hHD := (H2.withEdge (Finset.Subset.refl _) hûQ hmQ hrel hlive
                  (fun q hq => H2.hd.mr q hq)).hd
                have hcons := HomData.consistent hsat hΩ hHD hS
                have hfin : {q | q ∈ c.Q ∧ (addEdge c.T û (w n) q).OmegaConsistent
                    (κ.type (List α × α)) S}.Finite :=
                  (c.Q.finite_toSet).subset fun q hq => hq.1
                have hset := minBy_none hfin hnone
                have hmem : m ∈ {q | q ∈ c.Q ∧ (addEdge c.T û (w n) q).OmegaConsistent
                    (κ.type (List α × α)) S} := ⟨hmQ, hcons⟩
                rw [hset] at hmem
                exact hmem
            refine H2.withEdge (Finset.subset_insert _ _) (Finset.mem_insert_of_mem hûQ)
              (Finset.mem_insert_self _ _) ((canonRel_isRightCong L).1.refl _) hlive ?_
            intro q hq
            rcases Finset.mem_insert.1 hq with rfl | hq
            · exact hMR
            · exact H2.hd.mr q hq

end Sprout

end Papers.arxiv_2108_03735
