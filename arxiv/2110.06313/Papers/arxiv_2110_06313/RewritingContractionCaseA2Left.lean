module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elod P. Csirmaz, Laszlo Csirmaz, "Algebra
   of Data Reconciliation", arXiv:2110.06313 (v3), https://arxiv.org/abs/2110.06313. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2110_06313.RewritingContraction
public import «Papers».arxiv_2110_06313.RewritingContractionBreak
public import «Papers».arxiv_2110_06313.RewritingContractionCaseA
public import «Papers».arxiv_2110_06313.RewritingContractionCaseA2

/-!
# Case A (`u < k₀ < v`, `k₀ ∈ p₁`) Left-Breaking Subcase

This module formalizes the `BadA T σ.node (f u) ∧ BreakCond T (f u) σ` subcase of
`u < k₀ < v` with `k₀ ∈ p₁` in Case A (`σ.inType = .dir ∧ τ.outType = .dir`) of Theorem
`` of *Algebra of Data Reconciliation* (`arXiv:2110.06313v3`) under standard
Lean axioms.

## Main declarations

* `caseA_ukv_p1_badA_left`.

## Source correspondence

* Contraction preservation step in Theorem `` (Case A, `u < k₀ < v`,
  `k₀ ∈ p₁`, left-breaking branch `BreakCond T (f u) σ`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2110_06313

public section

universe u v w z

section RewritingContractionCaseA2Left

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

private def PushROk (T : NodeStructure N) (n : N) (fv σ x : Command N D F E) : Prop :=
  T.lt n x.node ∧ BreakCond T x σ ∧ ¬ (x.inType = .empty ∧ x.outType = .empty) ∧
    (fv.inType = .empty ∧ fv.outType = .empty ∧ T.lt n fv.node →
      T.le fv.node x.node ∧ (fv.node = x.node → x.outType ≠ .empty)) ∧
    (∀ c, T.parent c = some n → T.le c x.node → ¬ T.IndepNodes c fv.node) ∧
    (fv.inType = .dir ∧ fv.outType = .dir →
      ¬ T.lt fv.node x.node ∧ (fv.node = x.node → x.outType ≠ .dir))

private theorem caseA_pushR_step_nonempty {T : NodeStructure N} {n : N}
    {fv σ x y : Command N D F E} (hσn : σ.node = n) (hσo : σ.outType ≠ .dir)
    (hx : PushROk T n fv σ x) (hy_lt : T.lt n y.node) (hyfv : Indep T y fv)
    (hy_ne : ¬ (y.inType = .empty ∧ y.outType = .empty)) :
    Indep T x y ∨ BreakCond T x y ∨ PushROk T n fv σ y := by
  by_cases hind : Indep T x y
  · exact Or.inl hind
  · by_cases hbc : BreakCond T x y
    · exact Or.inr (Or.inl hbc)
    · right; right
      rcases hx with ⟨hx_lt, _, _, hx4, hx5, hx6⟩
      have hne_or : (x.node = y.node ∧ x.outType = y.inType) ∨
          (x.node ≠ y.node ∧ OrderRel T x y) := by
        by_cases hne : x.node = y.node
        · refine Or.inl ⟨hne, ?_⟩
          by_contra htp
          exact hbc (breakCond_iff.mpr (Or.inl ⟨hne, htp⟩))
        · refine Or.inr ⟨hne, ?_⟩
          by_contra hnord
          exact hbc (breakCond_iff.mpr (Or.inr ⟨hne, hnord, hind⟩))
      have hle_yx_or : T.le y.node x.node ∨
          (T.parent y.node = some x.node ∧ x.outType = .dir) := by
        rcases hne_or with ⟨hxy, _⟩ | ⟨_, hord⟩
        · exact Or.inl (hxy ▸ T.le_refl _)
        · rcases orderRel_iff.mp hord with ⟨hp, _, hxo, _, _⟩ | ⟨hp, _, hxo, _, _⟩
          · exact Or.inl (T.le_of_lt (T.lt_of_parent hp))
          · exact Or.inr ⟨hp, hxo⟩
      have hby : BreakCond T y σ := by
        by_contra hnbc
        have hne_yσ : y.node ≠ σ.node := fun h ↦ T.lt_irrefl _ (h ▸ hσn ▸ hy_lt)
        have hnind_yσ : ¬ Indep T y σ := fun hind' ↦ by
          rcases (indep_iff.mp hind').2 with hinc | ⟨hlt, _⟩ | ⟨hlt, hty⟩
          · exact (T.indepNodes_iff.mp hinc).2 (T.le_of_lt (hσn ▸ hy_lt))
          · exact T.lt_asymm (hσn ▸ hy_lt) hlt
          · rcases hty with ⟨_, h2⟩ | hye
            · exact hσo h2
            · exact hy_ne hye
        have hord_yσ : OrderRel T y σ := by
          by_contra hnord
          exact hnbc (breakCond_iff.mpr (Or.inr ⟨hne_yσ, hnord, hnind_yσ⟩))
        have hy_down : T.parent y.node = some n ∧ y.outType = .empty := by
          rcases orderRel_iff.mp hord_yσ with ⟨hp, _, hyo, _, _⟩ | ⟨hp, _⟩
          · exact ⟨hσn ▸ hp, hyo⟩
          · exact absurd (T.lt_trans (hσn ▸ hy_lt) (T.lt_of_parent hp)) (T.lt_irrefl _)
        have hle_yx : T.le y.node x.node := by
          rcases hle_yx_or with h | ⟨hp, _⟩
          · exact h
          · rw [hy_down.1, Option.some.injEq] at hp
            exact absurd (hp ▸ hx_lt) (T.lt_irrefl _)
        rcases (indep_iff.mp hyfv).2 with hinc | ⟨hlt, hty⟩ | ⟨hlt, hty⟩
        · exact hx5 y.node hy_down.1 hle_yx hinc
        · rcases hty with ⟨_, hyo⟩ | hfve
          · rw [hy_down.2] at hyo; cases hyo
          · obtain ⟨hfv_le, hfv_eq⟩ := hx4 ⟨hfve.1, hfve.2, T.lt_trans hy_lt hlt⟩
            rcases hne_or with ⟨hxy, _⟩ | ⟨_, hord⟩
            · exact T.lt_irrefl _ (T.lt_of_lt_of_le hlt (hxy ▸ hfv_le))
            · rcases orderRel_iff.mp hord with ⟨hp, _, hxo, _, _⟩ | ⟨hp, _⟩
              · have hne_fx : fv.node ≠ x.node := fun h ↦ hfv_eq h hxo
                rcases T.le_iff_eq_or_lt.mp hfv_le with h | hlt_fx
                · exact hne_fx h
                · exact T.lt_irrefl _ (T.lt_of_lt_of_le hlt (T.le_parent_of_lt hlt_fx hp))
              · rw [hy_down.1, Option.some.injEq] at hp
                exact absurd (hp ▸ hx_lt) (T.lt_irrefl _)
        · rcases hty with hfvd | hye
          · exact (hx6 hfvd).1 (T.lt_of_lt_of_le hlt hle_yx)
          · exact hy_ne hye
      have h4' : fv.inType = .empty ∧ fv.outType = .empty ∧ T.lt n fv.node →
          T.le fv.node y.node ∧ (fv.node = y.node → y.outType ≠ .empty) := by
        intro hfve
        obtain ⟨hfv_le, hfv_eq⟩ := hx4 hfve
        refine ⟨?_, fun h ↦ absurd h.symm hyfv.ne_node⟩
        rcases hne_or with ⟨hxy, _⟩ | ⟨_, hord⟩
        · exact hxy ▸ hfv_le
        · rcases orderRel_iff.mp hord with ⟨hp, _, hxo, _, _⟩ | ⟨hp, _⟩
          · rcases T.le_iff_eq_or_lt.mp hfv_le with heq | hlt_fx
            · exact absurd heq (fun h ↦ hfv_eq h hxo)
            · exact T.le_parent_of_lt hlt_fx hp
          · exact T.le_trans hfv_le (T.le_of_lt (T.lt_of_parent hp))
      have h5' : ∀ c, T.parent c = some n → T.le c y.node → ¬ T.IndepNodes c fv.node := by
        intro c hc hcy
        rcases hne_or with ⟨hxy, _⟩ | ⟨_, hord⟩
        · exact hx5 c hc (hxy ▸ hcy)
        · rcases orderRel_iff.mp hord with ⟨hp, _⟩ | ⟨hp, _⟩
          · exact hx5 c hc (T.le_trans hcy (T.le_of_lt (T.lt_of_parent hp)))
          · obtain ⟨c', hc', hcx⟩ := T.exists_child_le_of_lt hx_lt
            have heq : c = c' :=
              parent_eq_of_le_common hc hc' hcy (T.le_trans hcx (T.le_of_lt (T.lt_of_parent hp)))
            exact hx5 c hc (heq ▸ hcx)
      have h6' : fv.inType = .dir ∧ fv.outType = .dir →
          ¬ T.lt fv.node y.node ∧ (fv.node = y.node → y.outType ≠ .dir) := by
        intro hfvd
        refine ⟨fun hlt_fy ↦ ?_, fun h ↦ absurd h.symm hyfv.ne_node⟩
        rcases hne_or with ⟨hxy, _⟩ | ⟨_, hord⟩
        · exact (hx6 hfvd).1 (hxy ▸ hlt_fy)
        · rcases orderRel_iff.mp hord with ⟨hp, _⟩ | ⟨hp, _, hxo, _⟩
          · exact (hx6 hfvd).1 (T.lt_trans hlt_fy (T.lt_of_parent hp))
          · have hle_fx := T.le_parent_of_lt hlt_fy hp
            rcases T.le_iff_eq_or_lt.mp hle_fx with heq | hlt_fx
            · exact (hx6 hfvd).2 heq hxo
            · exact (hx6 hfvd).1 hlt_fx
      exact ⟨hy_lt, hby, hy_ne, h4', h5', h6'⟩

private theorem empty_indep_or_break_of_ne_node {T : NodeStructure N}
    {a b : Command N D F E} (hai : a.inType = .empty) (hao : a.outType = .empty)
    (hne : a.node ≠ b.node) : Indep T a b ∨ BreakCond T a b := by
  by_cases hind : Indep T a b
  · exact Or.inl hind
  · right; refine breakCond_iff.mpr (Or.inr ⟨hne, fun hord ↦ ?_, hind⟩)
    rcases orderRel_iff.mp hord with ⟨_, h1 | h1, _⟩ | ⟨_, _, h2, _⟩
    · rw [hai] at h1; cases h1
    · rw [hai] at h1; cases h1
    · rw [hao] at h2; cases h2

private theorem empty_indep_sigma_tau {T : NodeStructure N} {σ τ y : Command N D F E}
    (hnode : σ.node = τ.node) (hyi : y.inType = .empty) (hyo : y.outType = .empty)
    (hlt : T.lt σ.node y.node) : Indep T y σ ∧ Indep T y τ :=
  ⟨indep_iff.mpr ⟨fun h ↦ T.lt_irrefl _ (h ▸ hlt), Or.inr (Or.inr ⟨hlt, Or.inr ⟨hyi, hyo⟩⟩)⟩,
   indep_iff.mpr ⟨fun h ↦ T.lt_irrefl _ (h ▸ hnode ▸ hlt),
     Or.inr (Or.inr ⟨hnode ▸ hlt, Or.inr ⟨hyi, hyo⟩⟩)⟩⟩

private theorem caseA_pushR_z_after_empty {T : NodeStructure N} {n : N}
    {fv σ x z : Command N D F E} (hσn : σ.node = n) (hσo : σ.outType ≠ .dir)
    (hx : PushROk T n fv σ x) (hz_lt : T.lt n z.node) (hzfv : Indep T z fv)
    (hz_ne : ¬ (z.inType = .empty ∧ z.outType = .empty))
    (hz_node : z.node = x.node) (hz_in : z.inType = .empty) :
    PushROk T n fv σ z := by
  rcases hx with ⟨_, _, _, hx4, hx5, hx6⟩
  have hbz : BreakCond T z σ := by
    refine breakCond_iff.mpr (Or.inr ⟨fun h ↦ T.lt_irrefl _ (h ▸ hσn ▸ hz_lt), fun hord ↦ ?_,
      fun hind ↦ ?_⟩)
    · rcases orderRel_iff.mp hord with ⟨_, h1 | h1, _⟩ | ⟨hp, _⟩
      · rw [hz_in] at h1; cases h1
      · rw [hz_in] at h1; cases h1
      · exact T.lt_irrefl _ (T.lt_trans (hσn ▸ hz_lt) (T.lt_of_parent hp))
    · rcases (indep_iff.mp hind).2 with hinc | ⟨hlt, _⟩ | ⟨hlt, hty⟩
      · exact (T.indepNodes_iff.mp hinc).2 (T.le_of_lt (hσn ▸ hz_lt))
      · exact T.lt_asymm (hσn ▸ hz_lt) hlt
      · rcases hty with ⟨_, h2⟩ | hze
        · exact hσo h2
        · exact hz_ne hze
  exact ⟨hz_lt, hbz, hz_ne,
    fun hfve ↦ ⟨hz_node ▸ (hx4 hfve).1, fun h ↦ absurd h.symm hzfv.ne_node⟩,
    fun c hc hcz ↦ hx5 c hc (hz_node ▸ hcz),
    fun hfvd ↦ ⟨hz_node ▸ (hx6 hfvd).1, fun h ↦ absurd h.symm hzfv.ne_node⟩⟩

private theorem indep_or_break_of_empty_right {T : NodeStructure N}
    {a b : Command N D F E} (hbi : b.inType = .empty) (hbo : b.outType = .empty)
    (hne : a.node ≠ b.node) : Indep T a b ∨ BreakCond T a b := by
  by_cases hind : Indep T a b
  · exact Or.inl hind
  · right; refine breakCond_iff.mpr (Or.inr ⟨hne, fun hord ↦ ?_, hind⟩)
    rcases orderRel_iff.mp hord with ⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, h2 | h2⟩
    · rw [hbi] at h1; cases h1
    · rw [hbo] at h2; cases h2
    · rw [hbo] at h2; cases h2

private theorem caseA_pushR_swap_diff_left {T : NodeStructure N}
    {l : List (Command N D F E)} (σ τ x yd : Command N D F E)
    (hyd_i : yd.inType = .empty) (hyd_o : yd.outType = .empty) (hne : yd.node ≠ x.node)
    (ys₁ tail L₁ L₂ : List (Command N D F E))
    (hys₁ : ∀ y ∈ ys₁, y.inType = .empty ∧ y.outType = .empty ∧ y.node = x.node)
    (hsw : Relation.ReflTransGen (SwapStep T) l
      (L₁ ++ [x] ++ ys₁ ++ [yd] ++ tail ++ [σ, τ] ++ L₂)) :
    Wequiv T (listW l) 0 ∨
      Relation.ReflTransGen (SwapStep T) l
        (L₁ ++ [yd] ++ [x] ++ ys₁ ++ tail ++ [σ, τ] ++ L₂) := by
  induction ys₁ using List.reverseRecOn generalizing tail with
  | nil =>
    rcases indep_or_break_of_empty_right hyd_i hyd_o hne.symm with hind | hby
    · right
      exact hsw.tail <| by
        simpa [List.append_assoc] using SwapStep.swap L₁ (tail ++ [σ, τ] ++ L₂) hind
    · left
      exact wequiv_zero_of_swap_break hsw (p := L₁) (q := tail ++ [σ, τ] ++ L₂)
        (by simp [List.append_assoc]) hby
  | append_singleton ys₁' ya ih =>
    have hya := hys₁ ya (by simp)
    have hya_ne : ya.node ≠ yd.node := by rw [hya.2.2]; exact hne.symm
    rcases empty_indep_or_break_of_ne_node hya.1 hya.2.1 hya_ne with hind | hby
    · have hsw' : Relation.ReflTransGen (SwapStep T) l
          (L₁ ++ [x] ++ ys₁' ++ [yd] ++ (ya :: tail) ++ [σ, τ] ++ L₂) :=
        hsw.tail <| by
          simpa [List.append_assoc] using
            SwapStep.swap (L₁ ++ [x] ++ ys₁') (tail ++ [σ, τ] ++ L₂) hind
      rcases ih (ya :: tail) (fun z hz ↦ hys₁ z (List.mem_append_left [ya] hz)) hsw' with
        h0 | hsw''
      · exact Or.inl h0
      · exact Or.inr (by simpa [List.append_assoc] using hsw'')
    · left
      exact wequiv_zero_of_swap_break hsw (p := L₁ ++ [x] ++ ys₁') (q := tail ++ [σ, τ] ++ L₂)
        (by simp [List.append_assoc]) hby

private theorem split_empty_prefix (l : List (Command N D F E)) :
    ∃ ys rest : List (Command N D F E), l = ys ++ rest ∧
      (∀ y ∈ ys, y.inType = .empty ∧ y.outType = .empty) ∧
      (rest = [] ∨ ∃ z rest', rest = z :: rest' ∧ ¬ (z.inType = .empty ∧ z.outType = .empty)) := by
  induction l with
  | nil => exact ⟨[], [], rfl, fun _ h ↦ by simp at h, Or.inl rfl⟩
  | cons a l' ih =>
    by_cases ha : a.inType = .empty ∧ a.outType = .empty
    · obtain ⟨ys, rest, heq, hys, hrest⟩ := ih
      exact ⟨a :: ys, rest, by simp [heq], fun y hy ↦ by
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact ha
        · exact hys y hy', hrest⟩
    · exact ⟨[], a :: l', rfl, fun _ h ↦ by simp at h, Or.inr ⟨a, l', rfl, ha⟩⟩

private theorem exists_first_diff_node (n₀ : N) (ys : List (Command N D F E))
    (h : ¬ ∀ y ∈ ys, y.node = n₀) :
    ∃ ys₁ ys₂ : List (Command N D F E), ∃ yd : Command N D F E,
      ys = ys₁ ++ [yd] ++ ys₂ ∧ (∀ y ∈ ys₁, y.node = n₀) ∧ yd.node ≠ n₀ := by
  induction ys with
  | nil => exact absurd (fun _ hy ↦ by simp at hy) h
  | cons a ys' ih =>
    by_cases ha : a.node = n₀
    · have h' : ¬ ∀ y ∈ ys', y.node = n₀ := fun h'' ↦ h fun y hy ↦ by
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact ha
        · exact h'' y hy'
      obtain ⟨ys₁, ys₂, yd, heq, hys₁, hyd⟩ := ih h'
      exact ⟨a :: ys₁, ys₂, yd, by simp [heq], fun y hy ↦ by
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact ha
        · exact hys₁ y hy', hyd⟩
    · exact ⟨[], ys', a, by simp, fun _ hy ↦ by simp at hy, ha⟩

private theorem caseA_pushR {T : NodeStructure N} {l : List (Command N D F E)}
    (σ τ fv : Command N D F E) (hnode : σ.node = τ.node) (hσo : σ.outType ≠ .dir) :
    ∀ (m : ℕ) (mid : List (Command N D F E)), mid.length = m →
      ∀ {x : Command N D F E} {L₁ L₂ : List (Command N D F E)},
      PushROk T σ.node fv σ x →
      (∀ y ∈ mid, T.lt σ.node y.node ∧ Indep T y fv) →
      Relation.ReflTransGen (SwapStep T) l (L₁ ++ [x] ++ mid ++ [σ, τ] ++ L₂) →
      Wequiv T (listW l) 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro mid hlen x L₁ L₂ hx hmid hsw
    obtain ⟨ys, rest, rfl, hys_e, hrest⟩ := split_empty_prefix mid
    have hsplit : ∀ (ys : List (Command N D F E)),
        ∀ (rest : List (Command N D F E)),
        ys.length + rest.length = m →
        ∀ (L₁ L₂ : List (Command N D F E)),
        (∀ y ∈ ys, y.inType = .empty ∧ y.outType = .empty) →
        (rest = [] ∨ ∃ z rest', rest = z :: rest' ∧ ¬ (z.inType = .empty ∧ z.outType = .empty)) →
        (∀ y ∈ ys ++ rest, T.lt σ.node y.node ∧ Indep T y fv) →
        Relation.ReflTransGen (SwapStep T) l (L₁ ++ [x] ++ ys ++ rest ++ [σ, τ] ++ L₂) →
        Wequiv T (listW l) 0 := by
      intro ys'
      induction ys' using List.reverseRecOn with
      | nil =>
        intro rest' hlen' L₁' L₂' _ hrest' hmid' hsw'
        rcases hrest' with rfl | ⟨z, rest'', rfl, hz_ne⟩
        · exact wequiv_zero_of_swap_break hsw' (p := L₁') (q := τ :: L₂')
            (by simp [List.append_assoc]) hx.2.1
        · have hz_info := hmid' z (by simp)
          have hlen_lt : rest''.length < m := by simp at hlen'; omega
          have hrest_mid : ∀ w ∈ rest'', T.lt σ.node w.node ∧ Indep T w fv :=
            fun w hw ↦ hmid' w (by simp [hw])
          rcases caseA_pushR_step_nonempty rfl hσo hx hz_info.1 hz_info.2 hz_ne with
            hind | hbc | hpush_z
          · have hsw'' : Relation.ReflTransGen (SwapStep T) l
                ((L₁' ++ [z]) ++ [x] ++ rest'' ++ [σ, τ] ++ L₂') :=
              hsw'.tail <| by
                simpa [List.append_assoc] using SwapStep.swap L₁' (rest'' ++ [σ, τ] ++ L₂') hind
            exact ih rest''.length hlen_lt rest'' rfl hx hrest_mid hsw''
          · exact wequiv_zero_of_swap_break hsw' (p := L₁') (q := rest'' ++ [σ, τ] ++ L₂')
              (by simp [List.append_assoc]) hbc
          · exact ih rest''.length hlen_lt rest'' rfl (L₁ := L₁' ++ [x]) (L₂ := L₂')
              hpush_z hrest_mid (by simpa [List.append_assoc] using hsw')
      | append_singleton ys₀ ya ih_ys =>
        intro rest' hlen' L₁' L₂' hys'_e hrest' hmid' hsw'
        by_cases hall : ∀ y ∈ ys₀ ++ [ya], y.node = x.node
        · have hya_node : ya.node = x.node := hall ya (by simp)
          have hya_info := hmid' ya (by simp)
          have hya_e := hys'_e ya (by simp)
          rcases hrest' with rfl | ⟨z, rest'', rfl, hz_ne⟩
          · obtain ⟨hind_σ, hind_τ⟩ := empty_indep_sigma_tau hnode hya_e.1 hya_e.2 hya_info.1
            have h1 : Relation.ReflTransGen (SwapStep T) l
                (L₁' ++ [x] ++ ys₀ ++ [σ, ya] ++ (τ :: L₂')) :=
              hsw'.tail <| by
                simpa [List.append_assoc] using
                  SwapStep.swap (L₁' ++ [x] ++ ys₀) (τ :: L₂') hind_σ
            have h2 : Relation.ReflTransGen (SwapStep T) l
                (L₁' ++ [x] ++ ys₀ ++ [σ, τ] ++ (ya :: L₂')) :=
              h1.tail <| by
                simpa [List.append_assoc] using
                  SwapStep.swap (L₁' ++ [x] ++ ys₀ ++ [σ]) L₂' hind_τ
            have hlen_lt : ys₀.length < m := by simp at hlen'; omega
            exact ih ys₀.length hlen_lt ys₀ rfl (L₁ := L₁') (L₂ := ya :: L₂') hx
              (fun w hw ↦ hmid' w (by simp [hw])) (by simpa [List.append_assoc] using h2)
          · have hz_info := hmid' z (by simp)
            by_cases hind : Indep T ya z
            · have hsw'' : Relation.ReflTransGen (SwapStep T) l
                  (L₁' ++ [x] ++ ys₀ ++ (z :: ya :: rest'') ++ [σ, τ] ++ L₂') :=
                hsw'.tail <| by
                  simpa [List.append_assoc] using
                    SwapStep.swap (L₁' ++ [x] ++ ys₀) (rest'' ++ [σ, τ] ++ L₂') hind
              exact ih_ys (z :: ya :: rest'') (by simp at hlen' ⊢; omega) L₁' L₂'
                (fun w hw ↦ hys'_e w (List.mem_append_left [ya] hw))
                (Or.inr ⟨z, ya :: rest'', rfl, hz_ne⟩)
                (fun w hw ↦ hmid' w (by
                  simp only [List.mem_append, List.mem_cons] at hw ⊢
                  rcases hw with hw | rfl | rfl | hw <;> simp [*]))
                hsw''
            · by_cases hbc : BreakCond T ya z
              · exact wequiv_zero_of_swap_break hsw'
                  (p := L₁' ++ [x] ++ ys₀) (q := rest'' ++ [σ, τ] ++ L₂')
                  (by simp [List.append_assoc]) hbc
              · have hz_node : z.node = x.node := by
                  rw [← hya_node]; by_contra hne
                  exact (empty_indep_or_break_of_ne_node hya_e.1 hya_e.2
                    (Ne.symm hne)).elim hind hbc
                have hz_in : z.inType = .empty := by
                  by_contra hne
                  exact hbc (breakCond_iff.mpr (Or.inl ⟨hya_node.trans hz_node.symm,
                    fun h ↦ hne (h.symm.trans hya_e.2)⟩))
                have hpush_z := caseA_pushR_z_after_empty rfl hσo hx hz_info.1 hz_info.2 hz_ne
                  hz_node hz_in
                have hlen_lt : rest''.length < m := by simp at hlen'; omega
                exact ih rest''.length hlen_lt rest'' rfl
                  (L₁ := L₁' ++ [x] ++ ys₀ ++ [ya]) (L₂ := L₂') hpush_z
                  (fun w hw ↦ hmid' w (by simp [hw])) (by simpa [List.append_assoc] using hsw')
        · obtain ⟨ys₁, ys₂, yd, heq, hys₁, hyd⟩ :=
            exists_first_diff_node x.node (ys₀ ++ [ya]) hall
          have hyd_mem : yd ∈ ys₀ ++ [ya] := by rw [heq]; simp
          have hyd_e := hys'_e yd hyd_mem
          have hys₁_info : ∀ y ∈ ys₁, y.inType = .empty ∧ y.outType = .empty ∧ y.node = x.node :=
            fun y hy ↦ ⟨(hys'_e y (by rw [heq]; simp [hy])).1,
              (hys'_e y (by rw [heq]; simp [hy])).2, hys₁ y hy⟩
          have hsw1 : Relation.ReflTransGen (SwapStep T) l
              (L₁' ++ [x] ++ ys₁ ++ [yd] ++ (ys₂ ++ rest') ++ [σ, τ] ++ L₂') := by
            simpa [heq, List.append_assoc] using hsw'
          rcases caseA_pushR_swap_diff_left σ τ x yd hyd_e.1 hyd_e.2 hyd ys₁ (ys₂ ++ rest')
              L₁' L₂' hys₁_info hsw1 with h0 | hsw''
          · exact h0
          · have hlen_lt : (ys₁ ++ ys₂ ++ rest').length < m := by
              have hlen_eq : (ys₀ ++ [ya]).length = ys₁.length + 1 + ys₂.length := by
                rw [heq]; simp; omega
              simp only [List.length_append, List.length_cons, List.length_nil] at hlen' hlen_eq ⊢
              omega
            exact ih (ys₁ ++ ys₂ ++ rest').length hlen_lt (ys₁ ++ ys₂ ++ rest') rfl
              (L₁ := L₁' ++ [yd]) (L₂ := L₂') hx
              (fun w hw ↦ hmid' w (by
                rw [heq]; simp only [List.mem_append, List.mem_cons] at hw ⊢
                rcases hw with (hw | hw) | hw <;> simp [*]))
              (by simpa [List.append_assoc] using hsw'')
    exact hsplit ys rest (by simpa using hlen) L₁ L₂ hys_e hrest hmid
      (by simpa [List.append_assoc] using hsw)

theorem caseA_ukv_p1_badA_left {T : NodeStructure N}
    (pre post : List (Command N D F E)) (σ τ : Command N D F E) {π p₁ p₂ : List ℕ} {u v : ℕ}
    (hnode : σ.node = τ.node) (hσo : σ.outType ≠ .dir) (hτo : τ.outType = .dir)
    (hsp : SwapPerm T
      (fun i ↦ (pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD i σ)
      (List.range (pre.length + 1 + post.length)) π)
    (hπ : π = p₁ ++ [u, v] ++ p₂) (huk : u < pre.length) (hkv : pre.length < v)
    (hk₀_p1 : pre.length ∈ p₁)
    (hbc : BreakCond T
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD u σ)
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD v σ))
    (hbad : BadA T σ.node
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD u σ))
    (hbx : BreakCond T
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD u σ) σ) :
    Wequiv T (listW (pre ++ [σ, τ] ++ post)) 0 := by
  classical
  let ω : Command N D F E := ⟨σ.node, σ.inType, τ.outVal⟩
  let f := fun i ↦ (pre ++ [ω] ++ post).getD i σ
  let k₀ := pre.length
  let s := List.range (k₀ + 1 + post.length)
  let bucket : ℕ → ℕ := fun m ↦
    if m < u then 0
    else if m = u then 1
    else if m = k₀ then 3
    else if m < k₀ then if m ∈ p₁ then 0 else if T.lt σ.node (f m).node then 2 else 4
    else 4
  have hb_lt : ∀ m ∈ s, bucket m < 5 := fun m _ ↦ by
    dsimp [bucket]
    by_cases h1 : m < u
    · rw [ite_of_pos h1]; decide
    · rw [ite_of_neg h1]; by_cases h2 : m = u
      · rw [ite_of_pos h2]; decide
      · rw [ite_of_neg h2]; by_cases h3 : m = k₀
        · rw [ite_of_pos h3]; decide
        · rw [ite_of_neg h3]; by_cases h4 : m < k₀
          · rw [ite_of_pos h4]; by_cases h5 : m ∈ p₁
            · rw [ite_of_pos h5]; decide
            · rw [ite_of_neg h5]; by_cases h6 : T.lt σ.node (f m).node
              · rw [ite_of_pos h6]; decide
              · rw [ite_of_neg h6]; decide
          · rw [ite_of_neg h4]; decide
  have hf_k0 : f k₀ = ω := by
    dsimp [f, k₀]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
      List.getElem_append_left (by simp), List.getElem_append_right (Nat.le_refl _)]
    simp
  have hnd : (p₁ ++ [u, v] ++ p₂).Nodup := by
    rw [← hπ]; exact hsp.perm.nodup_iff.mpr (hsp.pairwise.imp Nat.ne_of_lt)
  have hp_mem_p2 : ∀ m ∈ s, m ≠ u → m ≠ v → m ∉ p₁ → m ∈ p₂ := by
    intro m hm hmu hmv hmp1
    rcases mem_pair_split (hπ ▸ hsp.perm.mem_iff.mpr hm) hmu hmv with h | h
    · exact absurd h hmp1
    · exact h
  have hu_np1 : u ∉ p₁ := fun hmem ↦ by
    have hnd' := hnd
    rw [List.nodup_append, List.nodup_append] at hnd'
    exact hnd'.1.2.2 u hmem u (by simp) rfl
  have hp1_bucket : ∀ m ∈ p₁,
      bucket m = if m < k₀ then 0 else if m = k₀ then 3 else 4 := by
    intro m hm
    have hmu : m ≠ u := fun h ↦ hu_np1 (h ▸ hm)
    dsimp [bucket]
    by_cases h1 : m < u
    · have hk : m < k₀ := by omega
      rw [ite_of_pos h1, ite_of_pos hk]
    · rw [ite_of_neg h1, ite_of_neg hmu]
      by_cases h3 : m = k₀
      · rw [ite_of_pos h3, ite_of_neg (by omega), ite_of_pos h3]
      · rw [ite_of_neg h3]
        by_cases h4 : m < k₀
        · rw [ite_of_pos h4, ite_of_pos hm, ite_of_pos h4]
        · rw [ite_of_neg h4, ite_of_neg h4, ite_of_neg h3]
  have hbucket : ∀ i ∈ s, ∀ j ∈ s, i < j → Precedes π i j → bucket j < bucket i →
      Indep T (f i) (f j) := by
    intro i hi j hj hij hp_ij hbj
    have hj_np1 : j ∉ p₁ := fun hjp1 ↦ by
      have hip1 : i ∈ p₁ := precedes_asymm_of_mem_pair hnd (hπ ▸ hp_ij) hjp1
      rw [hp1_bucket i hip1, hp1_bucket j hjp1] at hbj
      split_ifs at hbj <;> omega
    have hju_gt : u < j := by
      by_contra hle
      rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hle) with hlt | rfl
      · have : bucket j = 0 := by dsimp [bucket]; rw [ite_of_pos hlt]
        have : bucket i = 0 := by dsimp [bucket]; rw [ite_of_pos (lt_trans hij hlt)]
        omega
      · have : bucket i = 0 := by dsimp [bucket]; rw [ite_of_pos hij]
        omega
    have hj_lt_k0 : j < k₀ := by
      by_contra hnl
      by_cases hjk : j = k₀
      · exact hj_np1 (hjk ▸ hk₀_p1)
      · have : bucket j = 4 := by
          dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hju_gt.ne', ite_of_neg hjk,
            ite_of_neg hnl]
        have := hb_lt i hi; omega
    have hj_lt_v : j < v := by omega
    have hjp2 : j ∈ p₂ := hp_mem_p2 j hj hju_gt.ne' hj_lt_v.ne hj_np1
    by_cases hlt_j : T.lt σ.node (f j).node
    · have hbj2 : bucket j = 2 := by
        dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hju_gt.ne', ite_of_neg hj_lt_k0.ne,
          ite_of_pos hj_lt_k0, ite_of_neg hj_np1, ite_of_pos hlt_j]
      have hik_lt : i < k₀ := by omega
      have hi_np1 : i ∉ p₁ := fun hip1 ↦ by
        rw [hp1_bucket i hip1, ite_of_pos hik_lt] at hbj; omega
      have hiu_gt : u < i := by
        by_contra hle
        rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hle) with hlt | heq
        · have : bucket i = 0 := by dsimp [bucket]; rw [ite_of_pos hlt]
          omega
        · have hbu : bucket u = 1 := by
            dsimp [bucket]; rw [ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl]
          have : bucket i = 1 := heq ▸ hbu
          omega
      have hnlt_i : ¬ T.lt σ.node (f i).node := fun hlti ↦ by
        have : bucket i = 2 := by
          dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hiu_gt.ne',
            ite_of_neg hik_lt.ne, ite_of_pos hik_lt, ite_of_neg hi_np1, ite_of_pos hlti]
        omega
      have hip2 : i ∈ p₂ := hp_mem_p2 i hi hiu_gt.ne' (by omega) hi_np1
      have hind_iω : Indep T (f i) ω := by
        rw [← hf_k0]; exact hsp.indep hik_lt (by rw [hπ]; exact precedes_left_right hk₀_p1 hip2)
      exact caseA_indep_of_not_lt_omega hτo hind_iω hnlt_i hlt_j
    · have hbj4 : bucket j = 4 := by
        dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hju_gt.ne', ite_of_neg hj_lt_k0.ne,
          ite_of_pos hj_lt_k0, ite_of_neg hj_np1, ite_of_neg hlt_j]
      have := hb_lt i hi; omega
  have hk₀_cross : ∀ m ∈ s, m ≠ k₀ →
      (m < k₀ ∧ bucket k₀ ≤ bucket m ∨ k₀ < m ∧ bucket m ≤ bucket k₀) →
      Indep T σ (f m) ∧ Indep T τ (f m) := by
    intro m hm hne hcross
    have hk3 : bucket k₀ = 3 := by
      dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg huk.ne', ite_of_pos rfl]
    rw [hk3] at hcross
    rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hmu_gt : u < m := by
        by_contra hle
        rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hle) with hlt | heq
        · have : bucket m = 0 := by dsimp [bucket]; rw [ite_of_pos hlt]
          omega
        · have hbu : bucket u = 1 := by
            dsimp [bucket]; rw [ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl]
          have : bucket m = 1 := heq ▸ hbu
          omega
      have hmp1 : m ∉ p₁ := fun hmem ↦ by
        rw [hp1_bucket m hmem, ite_of_pos h1] at h2; omega
      have hnlt_m : ¬ T.lt σ.node (f m).node := fun hlt ↦ by
        have : bucket m = 2 := by
          dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hmu_gt.ne', ite_of_neg hne,
            ite_of_pos h1, ite_of_neg hmp1, ite_of_pos hlt]
        omega
      have hmp2 : m ∈ p₂ := hp_mem_p2 m hm hmu_gt.ne' (by omega) hmp1
      have hind_ωm : Indep T ω (f m) := by
        rw [← hf_k0]
        exact (hsp.indep h1 (by rw [hπ]; exact precedes_left_right hk₀_p1 hmp2)).symm
      exact caseA_indep_of_not_badA hnode hτo hind_ωm (fun h ↦ hnlt_m (badA_iff.mp h).1)
    · have : bucket m = 4 := by
        dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg hne,
          ite_of_neg (Nat.not_lt.mpr h1.le)]
      omega
  have hsw := swapStar_bucket_expand pre post σ τ hsp 5 bucket hb_lt hbucket hk₀_cross
  have hfu : s.filter (fun i ↦ decide (bucket i = 1)) = [u] :=
    filter_range_singleton_prop (by omega) fun m _ ↦ by
      dsimp [bucket]; by_cases h1 : m < u
      · rw [ite_of_pos h1]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
      · rw [ite_of_neg h1]; by_cases h2 : m = u
        · rw [ite_of_pos h2]; exact ⟨fun _ ↦ h2, fun _ ↦ rfl⟩
        · rw [ite_of_neg h2]; by_cases h3 : m = k₀
          · rw [ite_of_pos h3]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
          · rw [ite_of_neg h3]; by_cases h4 : m < k₀
            · rw [ite_of_pos h4]; by_cases h5 : m ∈ p₁
              · rw [ite_of_pos h5]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
              · rw [ite_of_neg h5]; by_cases h6 : T.lt σ.node (f m).node
                · rw [ite_of_pos h6]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
                · rw [ite_of_neg h6]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
            · rw [ite_of_neg h4]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
  have hfk : s.filter (fun i ↦ decide (bucket i = 3)) = [k₀] :=
    filter_range_singleton_prop (by omega) fun m _ ↦ by
      dsimp [bucket]; by_cases h1 : m < u
      · rw [ite_of_pos h1]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
      · rw [ite_of_neg h1]; by_cases h2 : m = u
        · rw [ite_of_pos h2]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
        · rw [ite_of_neg h2]; by_cases h3 : m = k₀
          · rw [ite_of_pos h3]; exact ⟨fun _ ↦ h3, fun _ ↦ rfl⟩
          · rw [ite_of_neg h3]; by_cases h4 : m < k₀
            · rw [ite_of_pos h4]; by_cases h5 : m ∈ p₁
              · rw [ite_of_pos h5]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h3⟩
              · rw [ite_of_neg h5]; by_cases h6 : T.lt σ.node (f m).node
                · rw [ite_of_pos h6]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h3⟩
                · rw [ite_of_neg h6]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h3⟩
            · rw [ite_of_neg h4]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h3⟩
  let ins : ℕ → List ℕ := fun i ↦ if i = k₀ then [k₀, k₀ + 1] else if i < k₀ then [i] else [i + 1]
  let g := fun i ↦ (pre ++ [σ, τ] ++ post).getD i σ
  have hgu : g u = f u := by
    dsimp [g, f, k₀]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
      List.getElem_append_left (by simp; omega), List.getElem_append_left huk,
      List.getElem_append_left (by simp; omega), List.getElem_append_left huk]
  have hgk0 : g k₀ = σ := by
    dsimp [g, k₀]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp),
      Option.getD_some, List.getElem_append_left (by simp),
      List.getElem_append_right (Nat.le_refl _)]; simp
  have hgk1 : g (k₀ + 1) = τ := by
    dsimp [g, k₀]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp),
      Option.getD_some, List.getElem_append_left (by simp),
      List.getElem_append_right (Nat.le_succ _)]
    simp [Nat.add_sub_cancel_left]
  have hr5 : List.range 5 = [0, 1, 2, 3, 4] := by decide
  change Relation.ReflTransGen (SwapStep T) (pre ++ [σ, τ] ++ post)
    ((((List.range 5).flatMap (fun b ↦ s.filter (fun i ↦ decide (bucket i = b)))).flatMap
      ins).map g) at hsw
  rw [hr5] at hsw
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hfu, hfk,
    List.flatMap_append, List.map_append] at hsw
  have hinsu : (ins u).map g = [f u] := by
    dsimp [ins]; rw [ite_of_neg huk.ne, ite_of_pos huk]; simp [hgu]
  have hinsk : (ins k₀).map g = [σ, τ] := by
    dsimp [ins]; rw [ite_of_pos rfl]; simp [hgk0, hgk1]
  rw [hinsu, hinsk] at hsw
  have hmid : ∀ y ∈ ((s.filter (fun i ↦ decide (bucket i = 2))).flatMap ins).map g,
      T.lt σ.node y.node ∧ Indep T y (f v) := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨m, hm, hzm⟩ := List.mem_flatMap.mp hz
    have hmb : m ∈ s ∧ bucket m = 2 := by simpa using hm
    have hmk : m < k₀ := by
      by_contra hnl; dsimp [bucket] at hmb
      by_cases h1 : m < u
      · rw [ite_of_pos h1] at hmb; omega
      · rw [ite_of_neg h1] at hmb; by_cases h2 : m = u
        · rw [ite_of_pos h2] at hmb; omega
        · rw [ite_of_neg h2] at hmb; by_cases h3 : m = k₀
          · rw [ite_of_pos h3] at hmb; omega
          · rw [ite_of_neg h3, ite_of_neg hnl] at hmb; omega
    have hmu_gt : u < m := by
      by_contra hle; rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hle) with h1 | heq
      · have : bucket m = 0 := by dsimp [bucket]; rw [ite_of_pos h1]
        omega
      · have hbu : bucket u = 1 := by
          dsimp [bucket]; rw [ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl]
        have : bucket m = 1 := heq ▸ hbu
        omega
    have hmp1 : m ∉ p₁ := fun hmem ↦ by
      rw [hp1_bucket m hmem, ite_of_pos hmk] at hmb; omega
    have hlt_m : T.lt σ.node (f m).node := by
      by_contra hnlt
      have : bucket m = 4 := by
        dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hmu_gt.ne', ite_of_neg hmk.ne,
          ite_of_pos hmk, ite_of_neg hmp1, ite_of_neg hnlt]
      omega
    have hmp2 : m ∈ p₂ := hp_mem_p2 m hmb.1 hmu_gt.ne' (by omega) hmp1
    dsimp [ins] at hzm; rw [ite_of_neg hmk.ne, ite_of_pos hmk] at hzm
    simp only [List.mem_singleton] at hzm; rw [hzm]
    have hgm : g m = f m := by
      dsimp [g, f, k₀]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
        List.getElem_append_left (by simp; omega), List.getElem_append_left hmk,
        List.getElem_append_left (by simp; omega), List.getElem_append_left hmk]
    rw [hgm]
    exact ⟨hlt_m, hsp.indep (by omega) (by rw [hπ]; exact precedes_v_right hmp2)⟩
  change BreakCond T (f u) (f v) at hbc
  change BadA T σ.node (f u) at hbad
  change BreakCond T (f u) σ at hbx
  have hpush_fu : PushROk T σ.node (f v) σ (f u) := by
    have hbad' := badA_iff.mp hbad
    refine ⟨hbad'.1, hbx, hbad'.2, fun hfve ↦ ?_, fun c hc hcu hinc ↦ ?_, fun hfvd ↦ ?_⟩
    · have hne : (f v).node = (f u).node → (f u).outType ≠ .empty := fun heq he ↦
        hbc.not_break_same heq.symm (he.trans hfve.1.symm)
      refine ⟨?_, hne⟩
      by_contra hnle
      have hne_uv : (f u).node ≠ (f v).node := fun heq ↦ hnle (heq ▸ T.le_refl _)
      rcases node_lt_trichotomy T hne_uv with hinc | hlt | hlt
      · exact hbc.not_indep (indep_iff.mpr ⟨hne_uv, Or.inl hinc⟩)
      · exact hbc.not_indep (indep_iff.mpr
          ⟨hne_uv, Or.inr (Or.inl ⟨hlt, Or.inr ⟨hfve.1, hfve.2.1⟩⟩)⟩)
      · exact hnle (T.le_of_lt hlt)
    · have hne_uv : (f u).node ≠ (f v).node := fun heq ↦
        (T.indepNodes_iff.mp hinc).1 (heq ▸ hcu)
      rcases node_lt_trichotomy T hne_uv with hinc' | hlt | hlt
      · exact hbc.not_indep (indep_iff.mpr ⟨hne_uv, Or.inl hinc'⟩)
      · exact (T.indepNodes_iff.mp hinc).1 (T.le_trans hcu (T.le_of_lt hlt))
      · rcases T.comparable_of_le_of_le hcu (T.le_of_lt hlt) with hcv | hvc
        · exact (T.indepNodes_iff.mp hinc).1 hcv
        · exact (T.indepNodes_iff.mp hinc).2 hvc
    · refine ⟨fun hlt ↦ hbc.not_indep (indep_iff.mpr
          ⟨fun heq ↦ T.lt_irrefl _ (heq ▸ hlt), Or.inr (Or.inr ⟨hlt, Or.inl hfvd⟩)⟩),
        fun heq ho ↦ hbc.not_break_same heq.symm (ho.trans hfvd.1.symm)⟩
  exact caseA_pushR σ τ (f v) hnode hσo _ _ rfl hpush_fu hmid
    (by simpa [List.append_assoc] using hsw)

end RewritingContractionCaseA2Left

end

end Papers.arxiv_2110_06313
