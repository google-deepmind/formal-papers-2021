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

public import Papers.arxiv_2108_03735.ThmInv2

/-!
# Theorem 9 (core): Sprout learns every `Ω`-IRC language from a characteristic sample
-/

public section

namespace Papers.arxiv_2108_03735

namespace Sprout
universe u
variable {α : Type u} [LinearOrder α] [Finite α]

omit [LinearOrder α] [Finite α] in
lemma prepend_nil (w : ℕ → α) : prepend [] w = w := by funext n; simp [prepend]

omit [LinearOrder α] [Finite α] in
lemma pfx_prepend_le (s : List α) (w : ℕ → α) {k : ℕ} (hk : k ≤ s.length) :
    pfx (prepend s w) k = s.take k := by
  apply List.ext_getElem (by simp [hk])
  intro i h1 h2
  simp only [pfx, List.getElem_map, List.getElem_range, List.getElem_take]
  exact prepend_lt s w (by simp at h2; omega)

omit [LinearOrder α] [Finite α] in
/-- An undefined transition at a state `r` is the escape of a positive word through `r b`. -/
lemma esc_of_undefined {Ω : AccType (List α × α)} {S : Sample α} {c : Cfg α} (H : Inv Ω S c)
    {r : List α} (hr : r ∈ c.Q) {b : α} (hu : c.T.δ r b = none) {z : ℕ → α}
    (hz : prepend (r ++ [b]) z ∈ S.pos) : (r ++ [b]) ∈ escSet c.T S := by
  have hstar := star_self H r.length r hr rfl
  have e1 : pfx (prepend (r ++ [b]) z) r.length = r := by
    rw [pfx_prepend_le _ _ (by simp)]; simp
  have e2 : (prepend (r ++ [b]) z) r.length = b := by
    rw [prepend_lt _ _ (by simp)]; simp
  refine ⟨_, hz, r.length, r, ?_, by rw [e2]; exact hu, ?_⟩
  · change c.T.deltaStar c.T.q0 (pfx _ r.length) = some r
    rw [e1]; exact hstar
  · change r ++ [b] = pfx _ (r.length + 1)
    rw [pfx_prepend_le _ _ (by simp)]; simp

variable {κ : AccKind} {L : Set (ℕ → α)} {S : Sample α}

omit [Finite α] in
/-- At a stopped configuration the threshold is not exceeded (Lemma 28). -/
theorem not_exceeded (hS : S.ConsistentWith L) (hC : CharCond L S) {c : Cfg α}
    (H : Inv (κ.type (List α × α)) S c) (H2 : Inv2 L c) {ua : List α}
    (hmin : minBy lkey (escSet c.T S) = some ua) : ua.dropLast.length ≤ thres S := by
  obtain ⟨⟨w, hwS, hw⟩, hle⟩ := minBy_some hmin
  obtain ⟨n, p, h1, h2, rfl⟩ := hw
  have hl : (List.range (n + 1)).map w = (List.range n).map w ++ [w n] := by
    simp [List.range_succ]
  have hreach := H2.hd.reach h1
  have hpMR : p ∈ MR L := H2.hd.mr p hreach.2
  have hlive : Live L (p ++ [w n]) := by
    have hL : Live L (pfx w (n + 1)) := ⟨_, by rw [prepend_pfx]; exact hS.1 hwS⟩
    rw [pfx_succ] at hL
    exact (Live.congr (canonRel_append hreach.1 (w n))).1 hL
  obtain ⟨w3, hw3⟩ := hC.1 (p ++ [w n]) ⟨p, hpMR, w n, rfl, hlive⟩
  have hesc := esc_of_undefined H hreach.2 h2 hw3
  have hlen := (lkey_le_iff _ _).1 (hle _ hesc)
  have hb := MR_len_le hC p hpMR
  have hul : ((List.range (n + 1)).map w).length = n + 1 := by simp
  have hdl : ((List.range (n + 1)).map w).dropLast.length = n := by
    rw [List.length_dropLast, hul]; rfl
  rw [hdl]
  rw [hul] at hlen
  simp only [List.length_append, List.length_singleton] at hlen
  omega

omit [Finite α] in
/-- No positive word escapes a stopped configuration. -/
theorem stopped_noesc (hS : S.ConsistentWith L) (hC : CharCond L S) {c : Cfg α}
    (H : Inv (κ.type (List α × α)) S c) (H2 : Inv2 L c)
    (hstop : step (κ.type (List α × α)) S c = c) : escSet c.T S = ∅ := by
  rcases stopped_spec _ S c hstop with h | ⟨ua, hmin, hth⟩
  · exact h
  · exact absurd (not_exceeded hS hC H H2 hmin) (not_le.2 hth)


section Final
variable {satL : Set (Cls L × α) → Prop}

omit [Finite α] in
/-- At a stopped configuration every live transition of a state is defined. -/
theorem edge_defined (hC : CharCond L S) {c : Cfg α} (H : Inv (κ.type (List α × α)) S c)
    (H2 : Inv2 L c) (hE : escSet c.T S = ∅) {r : List α} (hr : r ∈ c.Q) {b : α}
    (hl : Live L (r ++ [b])) : ∃ r', c.T.δ r b = some r' := by
  by_contra hne
  have hu : c.T.δ r b = none := by
    cases h : c.T.δ r b with
    | none => rfl
    | some r' => exact absurd ⟨r', h⟩ hne
  obtain ⟨w3, hw3⟩ := hC.1 (r ++ [b]) ⟨r, H2.hd.mr r hr, b, rfl, hl⟩
  have := esc_of_undefined H hr hu hw3
  rw [hE] at this
  exact this

omit [Finite α] in
/-- At a stopped configuration every word with an infinite run in the live automaton has an
infinite run. -/
theorem hasRun_of_live (hC : CharCond L S) {c : Cfg α} (H : Inv (κ.type (List α × α)) S c)
    (H2 : Inv2 L c) (hE : escSet c.T S = ∅) {z : ℕ → α} (hz : (TLive L).HasRun z) :
    c.T.HasRun z := by
  have hlive := (tlive_hasRun_iff L z).1 hz
  have key : ∀ n, ∃ r, c.T.reach z n = some r := by
    intro n
    induction n with
    | zero => exact ⟨c.T.q0, TS.reach_zero _ _⟩
    | succ n ih =>
      obtain ⟨r, hr⟩ := ih
      have hrel := H2.hd.reach hr
      have hl : Live L (r ++ [z n]) := by
        have := hlive (n + 1)
        rw [pfx_succ] at this
        exact (Live.congr (canonRel_append hrel.1 (z n))).1 this
      obtain ⟨r', hr'⟩ := edge_defined hC H H2 hE hrel.2 hl
      exact ⟨r', by rw [TS.reach_succ, hr]; simpa using hr'⟩
  intro n
  obtain ⟨r, hr⟩ := key n
  simp [hr]

omit [Finite α] in
/-- The language of a stopped configuration under any separating condition is `L`. -/
theorem key_lang (hsat : (TL L).lang satL = L) (hS : S.ConsistentWith L) (hC : CharCond L S)
    (h0 : Live L []) {c : Cfg α} (H : Inv (κ.type (List α × α)) S c) (H2 : Inv2 L c)
    (hE : escSet c.T S = ∅) {sat' : Set (List α × α) → Prop}
    (hpos : S.pos ⊆ c.T.lang sat') (hneg : Disjoint S.neg (c.T.lang sat')) :
    c.T.lang sat' = L := by
  have hmemL : ∀ z, z ∈ L ↔ satL ((TL L).inf z) := fun z =>
    ⟨fun h => ((Set.ext_iff.1 hsat z).2 h).2, fun h => (Set.ext_iff.1 hsat z).1 ⟨TL_hasRun L z, h⟩⟩
  -- for a word with an infinite run: `sat'` classifies it as `L` does
  have K : ∀ w, c.T.HasRun w → (sat' (c.T.inf w) ↔ w ∈ L) := by
    intro w hw
    have hz : (TLive L).HasRun w := by
      rw [tlive_hasRun_iff]
      intro n
      induction n with
      | zero => simpa [pfx] using h0
      | succ n ih =>
        obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (hw n)
        obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.1 (hw (n + 1))
        rw [TS.reach_succ, hr] at hr'
        have hδ : c.T.δ r (w n) = some r' := by simpa using hr'
        have := H2.live _ _ _ hδ
        rw [pfx_succ]
        exact (Live.congr (canonRel_append (H2.hd.reach hr).1 (w n))).2 this
    obtain ⟨z, hzS, hzr, hzi⟩ := hC.2.2 ((TLive L).inf w) ⟨w, hz, rfl⟩
    have hzT : c.T.HasRun z := hasRun_of_live hC H H2 hE hzr
    have hinf : (TL L).inf z = (TL L).inf w := by
      rw [← tlive_inf hzr, hzi, tlive_inf hz]
    have hTinf : c.T.inf z = c.T.inf w := H2.hd.inf_inj hzT hw hinf
    have hzw : z ∈ L ↔ w ∈ L := by rw [hmemL, hmemL, hinf]
    constructor
    · intro hs
      by_contra hwL
      have hzL : z ∉ L := fun h => hwL (hzw.1 h)
      have hzn : z ∈ S.neg := hzS.resolve_left fun h => hzL (hS.1 h)
      exact Set.disjoint_left.1 hneg hzn ⟨hzT, hTinf ▸ hs⟩
    · intro hwL
      have hzp : z ∈ S.pos := hzS.resolve_right fun h => Set.disjoint_left.1 hS.2 h (hzw.2 hwL)
      exact hTinf ▸ (hpos hzp).2
  ext w
  constructor
  · rintro ⟨hr, hs⟩
    exact (K w hr).1 hs
  · intro hw
    have hz : (TLive L).HasRun w := by
      rw [tlive_hasRun_iff]
      intro n
      exact ⟨fun k => w (n + k), by rw [prepend_pfx]; exact hw⟩
    have hr := hasRun_of_live hC H H2 hE hz
    exact ⟨hr, (K w hr).2 hw⟩

end Final

section Thm
variable {κ : AccKind} {L : Set (ℕ → α)} {S : Sample α}

omit [Finite α] in
lemma minBy_empty {β : Type*} (f : β → ℕ ×ₗ List α) : minBy f (∅ : Set β) = none := by
  simp [minBy]

omit [Finite α] in
lemma step_of_noesc (Ω : AccType (List α × α)) {S : Sample α} {c : Cfg α}
    (h : escSet c.T S = ∅) : step Ω S c = c := by
  simp [Sprout.step, h, minBy_empty]

lemma inv2_run {satL : Set (Cls L × α) → Prop} (hsat : (TL L).lang satL = L)
    (hΩ : satL ∈ κ.type (Cls L × α)) (hS : S.ConsistentWith L) (hC : CharCond L S)
    (h0 : Live L []) (k : ℕ) : Inv2 L (run (κ.type (List α × α)) S k) := by
  induction k with
  | zero => exact Inv2.init h0
  | succ k ih =>
    rw [run, Function.iterate_succ_apply']
    exact Inv2.step hsat hΩ hS hC (inv_run _ S (accKind_nonempty κ _) k) ih

omit [Finite α] in
/-- When no positive word escapes the final configuration, `sprout` returns that configuration's
transition system. -/
lemma sprout_eq_of_noesc (κ : AccKind) (S : Sample α) (hE : escSet (sproutCfg κ S).T S = ∅) :
    sprout κ S = ⟨List α, (sproutCfg κ S).T,
      {X | autCond (κ.type (List α × α)) S (sproutCfg κ S).T X}⟩ := by
  simp only [sprout]; exact ite_eq_left_of_eq_true _ _ (eq_true hE)

/-- **Theorem 9 (core statement).**  For every language `L` with an `Ω`-informative right
congruence there is a finite sample `S₀` of ultimately periodic words, consistent with `L`, such
that Sprout (with target acceptance type `Ω`) outputs an automaton recognising exactly `L` on every
sample consistent with `L` that extends `S₀`. -/
theorem theorem9_core {κ : AccKind} {L : Set (ℕ → α)} (hL : IsIRCLang κ L) :
    ∃ S0 : Sample α, S0.ConsistentWith L ∧ ∀ S : Sample α, S.ConsistentWith L →
      S0.pos ⊆ S.pos → S0.neg ⊆ S.neg → (sprout κ S).T.lang (sprout κ S).sat = L := by
  obtain ⟨S0, hS0, hC0⟩ := exists_charSample hL
  refine ⟨S0, hS0, fun S hS hp hn => ?_⟩
  have hC := hC0.mono hp hn
  obtain ⟨hfin, satL, hΩ, hsat⟩ := hL
  by_cases h0 : Live L []
  · have hI2 := inv2_run hsat hΩ hS hC h0
    have hI := inv_run (κ.type (List α × α)) S (accKind_nonempty κ _) (stopIdx κ S)
    have hstop := sproutCfg_stopped κ S
    have hE : escSet (sproutCfg κ S).T S = ∅ :=
      stopped_noesc hS hC hI (hI2 (stopIdx κ S)) hstop
    have hcons := sprout_consistent κ S
    have e := sprout_eq_of_noesc κ S hE
    rw [e] at hcons ⊢
    exact key_lang hsat hS hC h0 hI (hI2 (stopIdx κ S)) hE hcons.2.1 hcons.2.2
  · have hLe : ∀ w, w ∉ L := fun w hw => h0 ⟨w, by rw [prepend_nil]; exact hw⟩
    have hP : S.pos = ∅ := Set.eq_empty_iff_forall_notMem.2 fun w hw => hLe w (hS.1 hw)
    have hE0 : escSet (Cfg.init : Cfg α).T S = ∅ := by
      ext ua; simp [escSet, hP]
    have hrun : ∀ k, run (κ.type (List α × α)) S k = Cfg.init := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [run, Function.iterate_succ_apply']
        have ih' : (step (κ.type (List α × α)) S)^[k] Cfg.init = Cfg.init := ih
        rw [ih']; exact step_of_noesc _ hE0
    have hc : sproutCfg κ S = Cfg.init := hrun _
    have hE : escSet (sproutCfg κ S).T S = ∅ := by rw [hc]; exact hE0
    have e := sprout_eq_of_noesc κ S hE
    rw [e]
    ext w
    constructor
    · rintro ⟨hr, -⟩
      exfalso
      have := hr 1
      rw [hc] at this
      simp [TS.reach_succ, TS.reach_zero, Cfg.init, initTS] at this
    · intro hw; exact absurd hw (hLe w)

omit [LinearOrder α] in
/-- Non-vacuity of the hypothesis of `theorem9_core`: the language of all words has a parity
informative right congruence (a single class). -/
theorem isIRCLang_univ : IsIRCLang AccKind.parity (Set.univ : Set (ℕ → α)) := by
  have hsub : Subsingleton (Cls (Set.univ : Set (ℕ → α))) := by
    refine ⟨fun a b => ?_⟩
    induction a using Quotient.inductionOn with | _ u =>
    induction b using Quotient.inductionOn with | _ v =>
    exact Quotient.sound (s := canonSetoid _) fun w => Iff.rfl
  have : Finite (Cls (Set.univ : Set (ℕ → α))) := Finite.of_subsingleton
  refine ⟨this, ParitySat (fun _ => 0), ⟨_, rfl⟩, ?_⟩
  ext w
  refine ⟨fun _ => trivial, fun _ => ⟨TL_hasRun _ w, ?_⟩⟩
  obtain ⟨t, ht⟩ := (TL (Set.univ : Set (ℕ → α))).nonempty_inf (TL_hasRun _ w)
  exact ⟨t, ht, ⟨0, rfl⟩, fun _ _ => le_rfl⟩

end Thm
end Sprout

end Papers.arxiv_2108_03735
