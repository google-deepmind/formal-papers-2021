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
# Case A (`u < k₀ < v`, `k₀ ∈ p₂`) Left-Breaking Subcase

This module formalizes the `BadA T σ.node (f v) ∧ BreakCond T τ (f v)` subcase of
`u < k₀ < v` with `k₀ ∈ p₂` in Case A (`σ.inType = .dir ∧ τ.outType = .dir`) of Theorem
`` of *Algebra of Data Reconciliation* (`arXiv:2110.06313v3`) under standard
Lean axioms.

## Main declarations

* `caseA_ukv_p2_badA_left`.

## Source correspondence

* Contraction preservation step in Theorem `` (Case A, `u < k₀ < v`,
  `k₀ ∈ p₂`, left-breaking branch `BreakCond T τ (f v)`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2110_06313

public section

universe u v w z

section RewritingContractionCaseA3Left

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

private def PushLOk (T : NodeStructure N) (n : N) (fu τ x : Command N D F E) : Prop :=
  T.lt n x.node ∧ BreakCond T τ x ∧ ¬ (x.inType = .empty ∧ x.outType = .empty) ∧
    (fu.inType = .empty ∧ fu.outType = .empty ∧ T.lt n fu.node →
      T.le fu.node x.node ∧ (fu.node = x.node → x.inType ≠ .empty)) ∧
    (∀ c, T.parent c = some n → T.le c x.node → ¬ T.IndepNodes c fu.node) ∧
    (fu.inType = .dir ∧ fu.outType = .dir →
      ¬ T.lt fu.node x.node ∧ (fu.node = x.node → x.inType ≠ .dir))

private theorem caseA_pushL_step_nonempty {T : NodeStructure N} {n : N}
    {fu τ x y : Command N D F E} (hτn : τ.node = n) (hτi : τ.inType ≠ .dir)
    (hx : PushLOk T n fu τ x) (hy_lt : T.lt n y.node) (hyfu : Indep T fu y)
    (hy_ne : ¬ (y.inType = .empty ∧ y.outType = .empty)) :
    Indep T y x ∨ BreakCond T y x ∨ PushLOk T n fu τ y := by
  by_cases hind : Indep T y x
  · exact Or.inl hind
  · by_cases hbc : BreakCond T y x
    · exact Or.inr (Or.inl hbc)
    · right; right
      rcases hx with ⟨hx_lt, _, _, hx4, hx5, hx6⟩
      have hne_or : (y.node = x.node ∧ y.outType = x.inType) ∨
          (y.node ≠ x.node ∧ OrderRel T y x) := by
        by_cases hne : y.node = x.node
        · refine Or.inl ⟨hne, ?_⟩
          by_contra htp
          exact hbc (breakCond_iff.mpr (Or.inl ⟨hne, htp⟩))
        · refine Or.inr ⟨hne, ?_⟩
          by_contra hnord
          exact hbc (breakCond_iff.mpr (Or.inr ⟨hne, hnord, hind⟩))
      have hle_yx_or : T.le y.node x.node ∨ T.parent y.node = some x.node := by
        rcases hne_or with ⟨hyx, _⟩ | ⟨_, hord⟩
        · exact Or.inl (hyx ▸ T.le_refl _)
        · rcases orderRel_iff.mp hord with ⟨hp, _⟩ | ⟨hp, _⟩
          · exact Or.inr hp
          · exact Or.inl (T.le_of_lt (T.lt_of_parent hp))
      have hby : BreakCond T τ y := by
        by_contra hnbc
        have hne_τy : τ.node ≠ y.node := fun h ↦ T.lt_irrefl _ (h ▸ hτn ▸ hy_lt)
        have hnind_τy : ¬ Indep T τ y := fun hind' ↦ by
          rcases (indep_iff.mp hind').2 with hinc | ⟨hlt, hty⟩ | ⟨hlt, _⟩
          · exact (T.indepNodes_iff.mp hinc).1 (T.le_of_lt (hτn ▸ hy_lt))
          · rcases hty with ⟨h1, _⟩ | hye
            · exact hτi h1
            · exact hy_ne hye
          · exact T.lt_asymm (hτn ▸ hy_lt) hlt
        have hord_τy : OrderRel T τ y := by
          by_contra hnord
          exact hnbc (breakCond_iff.mpr (Or.inr ⟨hne_τy, hnord, hnind_τy⟩))
        have hy_up : T.parent y.node = some n ∧ y.inType = .empty := by
          rcases orderRel_iff.mp hord_τy with ⟨hp, _⟩ | ⟨hp, _, _, hyi, _⟩
          · exact absurd (T.lt_trans (hτn ▸ hy_lt) (T.lt_of_parent hp)) (T.lt_irrefl _)
          · exact ⟨hτn ▸ hp, hyi⟩
        have hle_yx : T.le y.node x.node := by
          rcases hle_yx_or with h | hp
          · exact h
          · rw [hy_up.1, Option.some.injEq] at hp
            exact absurd (hp ▸ hx_lt) (T.lt_irrefl _)
        rcases (indep_iff.mp hyfu).2 with hinc | ⟨hlt, hty⟩ | ⟨hlt, hty⟩
        · exact hx5 y.node hy_up.1 hle_yx (T.indepNodes_iff.mpr (T.indepNodes_iff.mp hinc).symm)
        · rcases hty with hfud | hye
          · exact (hx6 hfud).1 (T.lt_of_lt_of_le hlt hle_yx)
          · exact hy_ne hye
        · rcases hty with ⟨hy_d, _⟩ | hfue
          · rw [hy_up.2] at hy_d; cases hy_d
          · obtain ⟨hfu_le, hfu_eq⟩ := hx4 ⟨hfue.1, hfue.2, T.lt_trans hy_lt hlt⟩
            rcases hne_or with ⟨hyx, _⟩ | ⟨_, hord⟩
            · exact T.lt_irrefl _ (T.lt_of_lt_of_le hlt (hyx ▸ hfu_le))
            · rcases orderRel_iff.mp hord with ⟨hp, _⟩ | ⟨hp, _, _, hxi, _⟩
              · rw [hy_up.1, Option.some.injEq] at hp
                exact absurd (hp ▸ hx_lt) (T.lt_irrefl _)
              · have hne_fx : fu.node ≠ x.node := fun h ↦ hfu_eq h hxi
                rcases T.le_iff_eq_or_lt.mp hfu_le with h | hlt_fx
                · exact hne_fx h
                · exact T.lt_irrefl _ (T.lt_of_lt_of_le hlt (T.le_parent_of_lt hlt_fx hp))
      have h4' : fu.inType = .empty ∧ fu.outType = .empty ∧ T.lt n fu.node →
          T.le fu.node y.node ∧ (fu.node = y.node → y.inType ≠ .empty) := by
        intro hfue
        obtain ⟨hfu_le, hfu_eq⟩ := hx4 hfue
        refine ⟨?_, fun h ↦ absurd h hyfu.ne_node⟩
        rcases hne_or with ⟨hyx, _⟩ | ⟨_, hord⟩
        · exact hyx ▸ hfu_le
        · rcases orderRel_iff.mp hord with ⟨hp, _⟩ | ⟨hp, _, _, hxi, _⟩
          · exact T.le_trans hfu_le (T.le_of_lt (T.lt_of_parent hp))
          · rcases T.le_iff_eq_or_lt.mp hfu_le with heq | hlt_fx
            · exact absurd heq (fun h ↦ hfu_eq h hxi)
            · exact T.le_parent_of_lt hlt_fx hp
      have h5' : ∀ c, T.parent c = some n → T.le c y.node → ¬ T.IndepNodes c fu.node := by
        intro c hc hcy
        rcases hne_or with ⟨hyx, _⟩ | ⟨_, hord⟩
        · exact hx5 c hc (hyx ▸ hcy)
        · rcases orderRel_iff.mp hord with ⟨hp, _⟩ | ⟨hp, _⟩
          · obtain ⟨c', hc', hcx⟩ := T.exists_child_le_of_lt hx_lt
            have heq : c = c' :=
              parent_eq_of_le_common hc hc' hcy (T.le_trans hcx (T.le_of_lt (T.lt_of_parent hp)))
            exact hx5 c hc (heq ▸ hcx)
          · exact hx5 c hc (T.le_trans hcy (T.le_of_lt (T.lt_of_parent hp)))
      have h6' : fu.inType = .dir ∧ fu.outType = .dir →
          ¬ T.lt fu.node y.node ∧ (fu.node = y.node → y.inType ≠ .dir) := by
        intro hfud
        refine ⟨fun hlt_fy ↦ ?_, fun h ↦ absurd h hyfu.ne_node⟩
        rcases hne_or with ⟨hyx, _⟩ | ⟨_, hord⟩
        · exact (hx6 hfud).1 (hyx ▸ hlt_fy)
        · rcases orderRel_iff.mp hord with ⟨hp, _, _, hxi, _⟩ | ⟨hp, _⟩
          · have hle_fx := T.le_parent_of_lt hlt_fy hp
            rcases T.le_iff_eq_or_lt.mp hle_fx with heq | hlt_fx
            · exact (hx6 hfud).2 heq hxi
            · exact (hx6 hfud).1 hlt_fx
          · exact (hx6 hfud).1 (T.lt_trans hlt_fy (T.lt_of_parent hp))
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

private theorem empty_indep_sigma_tau {T : NodeStructure N} {σ τ y : Command N D F E}
    (hnode : σ.node = τ.node) (hyi : y.inType = .empty) (hyo : y.outType = .empty)
    (hlt : T.lt σ.node y.node) : Indep T y σ ∧ Indep T y τ :=
  ⟨indep_iff.mpr ⟨fun h ↦ T.lt_irrefl _ (h ▸ hlt), Or.inr (Or.inr ⟨hlt, Or.inr ⟨hyi, hyo⟩⟩)⟩,
   indep_iff.mpr ⟨fun h ↦ T.lt_irrefl _ (h ▸ hnode ▸ hlt),
     Or.inr (Or.inr ⟨hnode ▸ hlt, Or.inr ⟨hyi, hyo⟩⟩)⟩⟩

private theorem caseA_pushL_z_after_empty {T : NodeStructure N} {n : N}
    {fu τ x z : Command N D F E} (hτn : τ.node = n) (hτi : τ.inType ≠ .dir)
    (hx : PushLOk T n fu τ x) (hz_lt : T.lt n z.node) (hzfu : Indep T fu z)
    (hz_ne : ¬ (z.inType = .empty ∧ z.outType = .empty))
    (hz_node : z.node = x.node) (hz_out : z.outType = .empty) :
    PushLOk T n fu τ z := by
  rcases hx with ⟨_, _, _, hx4, hx5, hx6⟩
  have hbz : BreakCond T τ z := by
    refine breakCond_iff.mpr (Or.inr ⟨fun h ↦ T.lt_irrefl _ (h ▸ hτn ▸ hz_lt), fun hord ↦ ?_,
      fun hind ↦ ?_⟩)
    · rcases orderRel_iff.mp hord with ⟨hp, _⟩ | ⟨_, _, _, _, h2 | h2⟩
      · exact T.lt_irrefl _ (T.lt_trans (hτn ▸ hz_lt) (T.lt_of_parent hp))
      · rw [hz_out] at h2; cases h2
      · rw [hz_out] at h2; cases h2
    · rcases (indep_iff.mp hind).2 with hinc | ⟨hlt, hty⟩ | ⟨hlt, _⟩
      · exact (T.indepNodes_iff.mp hinc).1 (T.le_of_lt (hτn ▸ hz_lt))
      · rcases hty with ⟨h1, _⟩ | hze
        · exact hτi h1
        · exact hz_ne hze
      · exact T.lt_asymm (hτn ▸ hz_lt) hlt
  exact ⟨hz_lt, hbz, hz_ne,
    fun hfue ↦ ⟨hz_node ▸ (hx4 hfue).1, fun h ↦ absurd h hzfu.ne_node⟩,
    fun c hc hcz ↦ hx5 c hc (hz_node ▸ hcz),
    fun hfud ↦ ⟨hz_node ▸ (hx6 hfud).1, fun h ↦ absurd h hzfu.ne_node⟩⟩

private theorem caseA_pushL_swap_diff_right {T : NodeStructure N}
    {l : List (Command N D F E)} (σ τ x yd : Command N D F E)
    (hyd_i : yd.inType = .empty) (hyd_o : yd.outType = .empty) (hne : yd.node ≠ x.node)
    (ys₂ pref L₁ L₂ : List (Command N D F E))
    (hys₂ : ∀ y ∈ ys₂, y.inType = .empty ∧ y.outType = .empty ∧ y.node = x.node)
    (hsw : Relation.ReflTransGen (SwapStep T) l
      (L₁ ++ [σ, τ] ++ pref ++ [yd] ++ ys₂ ++ [x] ++ L₂)) :
    Wequiv T (listW l) 0 ∨
      Relation.ReflTransGen (SwapStep T) l
        (L₁ ++ [σ, τ] ++ pref ++ ys₂ ++ [x] ++ [yd] ++ L₂) := by
  induction ys₂ generalizing pref with
  | nil =>
    rcases empty_indep_or_break_of_ne_node hyd_i hyd_o hne with hind | hby
    · right
      exact hsw.tail <| by
        simpa [List.append_assoc] using SwapStep.swap (L₁ ++ [σ, τ] ++ pref) L₂ hind
    · left
      exact wequiv_zero_of_swap_break hsw (p := L₁ ++ [σ, τ] ++ pref) (q := L₂)
        (by simp [List.append_assoc]) hby
  | cons ya ys₂' ih =>
    have hya := hys₂ ya (List.mem_cons_self ..)
    have hyd_ya : yd.node ≠ ya.node := by rw [hya.2.2]; exact hne
    rcases empty_indep_or_break_of_ne_node hyd_i hyd_o hyd_ya with hind | hby
    · have hsw' : Relation.ReflTransGen (SwapStep T) l
          (L₁ ++ [σ, τ] ++ (pref ++ [ya]) ++ [yd] ++ ys₂' ++ [x] ++ L₂) :=
        hsw.tail <| by
          simpa [List.append_assoc] using
            SwapStep.swap (L₁ ++ [σ, τ] ++ pref) (ys₂' ++ [x] ++ L₂) hind
      rcases ih (pref ++ [ya]) (fun z hz ↦ hys₂ z (List.mem_cons_of_mem ya hz)) hsw' with
        h0 | hsw''
      · exact Or.inl h0
      · exact Or.inr (by simpa [List.append_assoc] using hsw'')
    · left
      exact wequiv_zero_of_swap_break hsw (p := L₁ ++ [σ, τ] ++ pref) (q := ys₂' ++ [x] ++ L₂)
        (by simp [List.append_assoc]) hby

private theorem split_empty_suffix (l : List (Command N D F E)) :
    ∃ rest ys : List (Command N D F E), l = rest ++ ys ∧
      (∀ y ∈ ys, y.inType = .empty ∧ y.outType = .empty) ∧
      (rest = [] ∨
        ∃ rest' z, rest = rest' ++ [z] ∧ ¬ (z.inType = .empty ∧ z.outType = .empty)) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨[], [], rfl, fun _ h ↦ by simp at h, Or.inl rfl⟩
  | append_singleton l' a ih =>
    by_cases ha : a.inType = .empty ∧ a.outType = .empty
    · obtain ⟨rest, ys, heq, hys, hrest⟩ := ih
      exact ⟨rest, ys ++ [a], by simp [heq, List.append_assoc], fun y hy ↦ by
        simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy' | rfl
        · exact hys y hy'
        · exact ha, hrest⟩
    · exact ⟨l' ++ [a], [], by simp, fun _ h ↦ by simp at h, Or.inr ⟨l', a, rfl, ha⟩⟩

private theorem exists_last_diff_node (n₀ : N) (ys : List (Command N D F E))
    (h : ¬ ∀ y ∈ ys, y.node = n₀) :
    ∃ ys₁ ys₂ : List (Command N D F E), ∃ yd : Command N D F E,
      ys = ys₁ ++ [yd] ++ ys₂ ∧ (∀ y ∈ ys₂, y.node = n₀) ∧ yd.node ≠ n₀ := by
  induction ys using List.reverseRecOn with
  | nil => exact absurd (fun _ hy ↦ by simp at hy) h
  | append_singleton ys' a ih =>
    by_cases ha : a.node = n₀
    · have h' : ¬ ∀ y ∈ ys', y.node = n₀ := fun h'' ↦ h fun y hy ↦ by
        simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy' | rfl
        · exact h'' y hy'
        · exact ha
      obtain ⟨ys₁, ys₂, yd, heq, hys₂, hyd⟩ := ih h'
      exact ⟨ys₁, ys₂ ++ [a], yd, by simp [heq, List.append_assoc], fun y hy ↦ by
        simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy' | rfl
        · exact hys₂ y hy'
        · exact ha, hyd⟩
    · exact ⟨ys', [], a, by simp, fun _ hy ↦ by simp at hy, ha⟩

private theorem caseA_pushL {T : NodeStructure N} {l : List (Command N D F E)}
    (σ τ fu : Command N D F E) (hnode : σ.node = τ.node) (hτi : τ.inType ≠ .dir) :
    ∀ (m : ℕ) (mid : List (Command N D F E)), mid.length = m →
      ∀ {x : Command N D F E} {L₁ L₂ : List (Command N D F E)},
      PushLOk T τ.node fu τ x →
      (∀ y ∈ mid, T.lt τ.node y.node ∧ Indep T fu y) →
      Relation.ReflTransGen (SwapStep T) l (L₁ ++ [σ, τ] ++ mid ++ [x] ++ L₂) →
      Wequiv T (listW l) 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro mid hlen x L₁ L₂ hx hmid hsw
    obtain ⟨rest, ys, rfl, hys_e, hrest⟩ := split_empty_suffix mid
    have hsplit : ∀ (ys : List (Command N D F E)),
        ∀ (rest : List (Command N D F E)),
        rest.length + ys.length = m →
        ∀ (L₁ L₂ : List (Command N D F E)),
        (∀ y ∈ ys, y.inType = .empty ∧ y.outType = .empty) →
        (rest = [] ∨
          ∃ rest' z, rest = rest' ++ [z] ∧ ¬ (z.inType = .empty ∧ z.outType = .empty)) →
        (∀ y ∈ rest ++ ys, T.lt τ.node y.node ∧ Indep T fu y) →
        Relation.ReflTransGen (SwapStep T) l (L₁ ++ [σ, τ] ++ rest ++ ys ++ [x] ++ L₂) →
        Wequiv T (listW l) 0 := by
      intro ys'
      induction ys' with
      | nil =>
        intro rest' hlen' L₁' L₂' _ hrest' hmid' hsw'
        rcases hrest' with rfl | ⟨rest'', z, rfl, hz_ne⟩
        · exact wequiv_zero_of_swap_break hsw' (p := L₁' ++ [σ]) (q := L₂')
            (by simp [List.append_assoc]) hx.2.1
        · have hz_info := hmid' z (by simp)
          have hlen_lt : rest''.length < m := by simp at hlen'; omega
          have hrest_mid : ∀ w ∈ rest'', T.lt τ.node w.node ∧ Indep T fu w :=
            fun w hw ↦ hmid' w (by simp [hw])
          rcases caseA_pushL_step_nonempty rfl hτi hx hz_info.1 hz_info.2 hz_ne with
            hind | hbc | hpush_z
          · have hsw'' : Relation.ReflTransGen (SwapStep T) l
                (L₁' ++ [σ, τ] ++ rest'' ++ [x] ++ (z :: L₂')) :=
              hsw'.tail <| by
                simpa [List.append_assoc] using
                  SwapStep.swap (L₁' ++ [σ, τ] ++ rest'') L₂' hind
            exact ih rest''.length hlen_lt rest'' rfl hx hrest_mid hsw''
          · exact wequiv_zero_of_swap_break hsw' (p := L₁' ++ [σ, τ] ++ rest'') (q := L₂')
              (by simp [List.append_assoc]) hbc
          · exact ih rest''.length hlen_lt rest'' rfl (L₁ := L₁') (L₂ := x :: L₂')
              hpush_z hrest_mid (by simpa [List.append_assoc] using hsw')
      | cons ya ys₀ ih_ys =>
        intro rest' hlen' L₁' L₂' hys'_e hrest' hmid' hsw'
        by_cases hall : ∀ y ∈ ya :: ys₀, y.node = x.node
        · have hya_node : ya.node = x.node := hall ya (List.mem_cons_self ..)
          have hya_info := hmid' ya (by simp)
          have hya_e := hys'_e ya (List.mem_cons_self ..)
          rcases hrest' with rfl | ⟨rest'', z, rfl, hz_ne⟩
          · obtain ⟨hind_σ, hind_τ⟩ := empty_indep_sigma_tau hnode hya_e.1 hya_e.2
              (hnode ▸ hya_info.1)
            have h1 : Relation.ReflTransGen (SwapStep T) l
                (L₁' ++ [σ, ya, τ] ++ ys₀ ++ [x] ++ L₂') :=
              hsw'.tail <| by
                simpa [List.append_assoc] using
                  SwapStep.swap (L₁' ++ [σ]) (ys₀ ++ [x] ++ L₂') hind_τ.symm
            have h2 : Relation.ReflTransGen (SwapStep T) l
                ((L₁' ++ [ya]) ++ [σ, τ] ++ ys₀ ++ [x] ++ L₂') :=
              h1.tail <| by
                simpa [List.append_assoc] using
                  SwapStep.swap L₁' (τ :: ys₀ ++ [x] ++ L₂') hind_σ.symm
            have hlen_lt : ys₀.length < m := by simp at hlen'; omega
            exact ih ys₀.length hlen_lt ys₀ rfl (L₁ := L₁' ++ [ya]) (L₂ := L₂') hx
              (fun w hw ↦ hmid' w (by simp [hw])) (by simpa [List.append_assoc] using h2)
          · have hz_info := hmid' z (by simp)
            by_cases hind : Indep T z ya
            · have hsw'' : Relation.ReflTransGen (SwapStep T) l
                  (L₁' ++ [σ, τ] ++ (rest'' ++ [ya, z]) ++ ys₀ ++ [x] ++ L₂') :=
                hsw'.tail <| by
                  simpa [List.append_assoc] using
                    SwapStep.swap (L₁' ++ [σ, τ] ++ rest'') (ys₀ ++ [x] ++ L₂') hind
              exact ih_ys (rest'' ++ [ya, z]) (by simp at hlen' ⊢; omega) L₁' L₂'
                (fun w hw ↦ hys'_e w (List.mem_cons_of_mem ya hw))
                (Or.inr ⟨rest'' ++ [ya], z, by simp [List.append_assoc], hz_ne⟩)
                (fun w hw ↦ hmid' w (by
                  simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
                    or_false] at hw ⊢
                  tauto))
                hsw''
            · by_cases hbc : BreakCond T z ya
              · exact wequiv_zero_of_swap_break hsw'
                  (p := L₁' ++ [σ, τ] ++ rest'') (q := ys₀ ++ [x] ++ L₂')
                  (by simp [List.append_assoc]) hbc
              · have hz_node : z.node = x.node := by
                  rw [← hya_node]; by_contra hne
                  exact (indep_or_break_of_empty_right hya_e.1 hya_e.2 hne).elim hind hbc
                have hz_out : z.outType = .empty := by
                  by_contra hne
                  exact hbc (breakCond_iff.mpr (Or.inl ⟨hz_node.trans hya_node.symm,
                    fun h ↦ hne (h.trans hya_e.1)⟩))
                have hpush_z := caseA_pushL_z_after_empty rfl hτi hx hz_info.1 hz_info.2 hz_ne
                  hz_node hz_out
                have hlen_lt : rest''.length < m := by simp at hlen'; omega
                have hsw'' : Relation.ReflTransGen (SwapStep T) l
                    (L₁' ++ [σ, τ] ++ rest'' ++ [z] ++ (ya :: ys₀ ++ [x] ++ L₂')) := by
                  simpa [List.append_assoc] using hsw'
                exact ih rest''.length hlen_lt rest'' rfl
                  (L₁ := L₁') (L₂ := ya :: ys₀ ++ [x] ++ L₂') hpush_z
                  (fun w hw ↦ hmid' w (by simp [hw])) hsw''
        · obtain ⟨ys₁, ys₂, yd, heq, hys₂, hyd⟩ :=
            exists_last_diff_node x.node (ya :: ys₀) hall
          have hyd_mem : yd ∈ ya :: ys₀ := by rw [heq]; simp
          have hyd_e := hys'_e yd hyd_mem
          have hys₂_info : ∀ y ∈ ys₂, y.inType = .empty ∧ y.outType = .empty ∧ y.node = x.node :=
            fun y hy ↦ ⟨(hys'_e y (by rw [heq]; simp [hy])).1,
              (hys'_e y (by rw [heq]; simp [hy])).2, hys₂ y hy⟩
          have hsw1 : Relation.ReflTransGen (SwapStep T) l
              (L₁' ++ [σ, τ] ++ (rest' ++ ys₁) ++ [yd] ++ ys₂ ++ [x] ++ L₂') := by
            simpa [heq, List.append_assoc] using hsw'
          rcases caseA_pushL_swap_diff_right σ τ x yd hyd_e.1 hyd_e.2 hyd ys₂ (rest' ++ ys₁)
              L₁' L₂' hys₂_info hsw1 with h0 | hsw''
          · exact h0
          · have hlen_lt : (rest' ++ ys₁ ++ ys₂).length < m := by
              have hlen_eq : (ya :: ys₀).length = ys₁.length + 1 + ys₂.length := by
                rw [heq]; simp; omega
              simp only [List.length_append, List.length_cons] at hlen' hlen_eq ⊢
              omega
            exact ih (rest' ++ ys₁ ++ ys₂).length hlen_lt (rest' ++ ys₁ ++ ys₂) rfl
              (L₁ := L₁') (L₂ := yd :: L₂') hx
              (fun w hw ↦ hmid' w (by
                rw [heq]; simp only [List.mem_append, List.mem_cons] at hw ⊢
                rcases hw with (hw | hw) | hw <;> simp [*]))
              (by simpa [List.append_assoc] using hsw'')
    exact hsplit ys rest (by simpa using hlen) L₁ L₂ hys_e hrest hmid
      (by simpa [List.append_assoc] using hsw)

theorem caseA_ukv_p2_badA_left {T : NodeStructure N}
    (pre post : List (Command N D F E)) (σ τ : Command N D F E) {π p₁ p₂ : List ℕ} {u v : ℕ}
    (hnode : σ.node = τ.node) (hτi : τ.inType ≠ .dir) (hτo : τ.outType = .dir)
    (hsp : SwapPerm T
      (fun i ↦ (pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD i σ)
      (List.range (pre.length + 1 + post.length)) π)
    (hπ : π = p₁ ++ [u, v] ++ p₂) (huk : u < pre.length) (hkv : pre.length < v)
    (hv_len : v < pre.length + 1 + post.length) (hk₀_p2 : pre.length ∈ p₂)
    (hbc : BreakCond T
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD u σ)
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD v σ))
    (hbad : BadA T σ.node
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD v σ))
    (hby : BreakCond T τ
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD v σ)) :
    Wequiv T (listW (pre ++ [σ, τ] ++ post)) 0 := by
  classical
  let ω : Command N D F E := ⟨σ.node, σ.inType, τ.outVal⟩
  let f := fun i ↦ (pre ++ [ω] ++ post).getD i σ
  let k₀ := pre.length
  let s := List.range (k₀ + 1 + post.length)
  let bucket : ℕ → ℕ := fun m ↦
    if m < k₀ then 0
    else if m = k₀ then 1
    else if m = v then 3
    else if m < v then if m ∈ p₂ then 4 else if T.lt σ.node (f m).node then 2 else 0
    else 4
  have hb_lt : ∀ m ∈ s, bucket m < 5 := fun m _ ↦ by
    dsimp [bucket]
    by_cases h1 : m < k₀
    · rw [ite_of_pos h1]; decide
    · rw [ite_of_neg h1]; by_cases h2 : m = k₀
      · rw [ite_of_pos h2]; decide
      · rw [ite_of_neg h2]; by_cases h3 : m = v
        · rw [ite_of_pos h3]; decide
        · rw [ite_of_neg h3]; by_cases h4 : m < v
          · rw [ite_of_pos h4]; by_cases h5 : m ∈ p₂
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
  have hp_mem_p1 : ∀ m ∈ s, m ≠ u → m ≠ v → m ∉ p₂ → m ∈ p₁ := by
    intro m hm hmu hmv hmp2
    rcases mem_pair_split (hπ ▸ hsp.perm.mem_iff.mpr hm) hmu hmv with h | h
    · exact h
    · exact absurd h hmp2
  have hv_np2 : v ∉ p₂ := fun hmem ↦ by
    have hnd' := hnd
    rw [List.nodup_append, List.nodup_append] at hnd'
    exact hnd'.2.2 v (by simp) v hmem rfl
  have hk₀_np1 : k₀ ∉ p₁ := fun hmem ↦ by
    have hnd' := hnd
    rw [List.nodup_append] at hnd'
    exact hnd'.2.2 k₀ (List.mem_append_left [u, v] hmem) k₀ hk₀_p2 rfl
  have hp2_bucket : ∀ m ∈ p₂,
      bucket m = if m < k₀ then 0 else if m = k₀ then 1 else 4 := by
    intro m hm
    have hmv : m ≠ v := fun h ↦ hv_np2 (h ▸ hm)
    dsimp [bucket]
    by_cases h1 : m < k₀
    · rw [ite_of_pos h1, ite_of_pos h1]
    · rw [ite_of_neg h1, ite_of_neg h1]
      by_cases h2 : m = k₀
      · rw [ite_of_pos h2, ite_of_pos h2]
      · rw [ite_of_neg h2, ite_of_neg h2, ite_of_neg hmv]
        by_cases h4 : m < v
        · rw [ite_of_pos h4, ite_of_pos hm]
        · rw [ite_of_neg h4]
  have hbucket : ∀ i ∈ s, ∀ j ∈ s, i < j → Precedes π i j → bucket j < bucket i →
      Indep T (f i) (f j) := by
    intro i hi j hj hij hp_ij hbj
    have hj_np2 : j ∉ p₂ := fun hjp2 ↦ by
      by_cases hjk : j < k₀
      · have : bucket j = 0 := by dsimp [bucket]; rw [ite_of_pos hjk]
        have : bucket i = 0 := by dsimp [bucket]; rw [ite_of_pos (lt_trans hij hjk)]
        omega
      · by_cases hje : j = k₀
        · have : bucket j = 1 := by dsimp [bucket]; rw [ite_of_neg hjk, ite_of_pos hje]
          have : bucket i = 0 := by dsimp [bucket]; rw [ite_of_pos (by omega)]
          omega
        · rw [hp2_bucket j hjp2, ite_of_neg hjk, ite_of_neg hje] at hbj
          have := hb_lt i hi; omega
    by_cases hjv : j = v
    · subst j
      have hbv3 : bucket v = 3 := by
        dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hkv.ne',
          ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl]
      have hbi4 : bucket i = 4 := by have := hb_lt i hi; omega
      have hki_gt : k₀ < i := by
        by_contra hle; rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hle) with hlt | rfl
        · have : bucket i = 0 := by dsimp [bucket]; rw [ite_of_pos hlt]
          omega
        · have : bucket k₀ = 1 := by
            dsimp [bucket]; rw [ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl]
          omega
      have hip2 : i ∈ p₂ := by
        by_contra hni
        have : bucket i ≤ 2 := by
          dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hki_gt.ne', ite_of_neg hij.ne,
            ite_of_pos hij, ite_of_neg hni]
          split_ifs <;> decide
        omega
      exact hsp.indep hij (by rw [hπ]; exact precedes_v_right hip2)
    · have hj_lt_v : j < v := by
        by_contra hnl
        have hbj4 : bucket j = 4 := by
          dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg hjv,
            ite_of_neg hnl]
        have := hb_lt i hi; omega
      have hjk_gt : k₀ < j := by
        by_contra hle; rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hle) with hlt | rfl
        · have : bucket j = 0 := by dsimp [bucket]; rw [ite_of_pos hlt]
          have : bucket i = 0 := by dsimp [bucket]; rw [ite_of_pos (lt_trans hij hlt)]
          omega
        · exact hj_np2 hk₀_p2
      have hjp1 : j ∈ p₁ := hp_mem_p1 j hj (by omega) hjv hj_np2
      have hnlt_j : ¬ T.lt σ.node (f j).node := fun hltj ↦ by
        have hbj2 : bucket j = 2 := by
          dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hjk_gt.ne', ite_of_neg hjv,
            ite_of_pos hj_lt_v, ite_of_neg hj_np2, ite_of_pos hltj]
        have hik_lt_or : i < k₀ ∨ i = k₀ ∨ (k₀ < i ∧ i < v) := by omega
        rcases hik_lt_or with h1 | rfl | ⟨h1, h2⟩
        · have : bucket i = 0 := by dsimp [bucket]; rw [ite_of_pos h1]
          omega
        · have : bucket k₀ = 1 := by
            dsimp [bucket]; rw [ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl]
          omega
        · have hip1 : i ∈ p₁ := precedes_asymm_of_mem_pair hnd (hπ ▸ hp_ij) hjp1
          have hip2 : i ∉ p₂ := fun hmem ↦ by
            have hnd' := hnd; rw [List.nodup_append] at hnd'
            exact hnd'.2.2 i (List.mem_append_left [u, v] hip1) i hmem rfl
          have : bucket i ≤ 2 := by
            dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg h1.ne', ite_of_neg h2.ne,
              ite_of_pos h2, ite_of_neg hip2]
            split_ifs <;> decide
          omega
      have hbj0 : bucket j = 0 := by
        dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hjk_gt.ne', ite_of_neg hjv,
          ite_of_pos hj_lt_v, ite_of_neg hj_np2, ite_of_neg hnlt_j]
      have hind_jω : Indep T (f j) ω := by
        rw [← hf_k0]
        exact (hsp.indep hjk_gt (by rw [hπ]; exact precedes_left_right hjp1 hk₀_p2)).symm
      by_cases hik : i = k₀
      · subst i; rw [hf_k0]; exact hind_jω.symm
      · have hki : k₀ < i := by
          by_contra hle
          have : bucket i = 0 := by
            dsimp [bucket]; rw [ite_of_pos (lt_of_le_of_ne (Nat.not_lt.mp hle) hik)]
          omega
        have hip1 : i ∈ p₁ := precedes_asymm_of_mem_pair hnd (hπ ▸ hp_ij) hjp1
        have hip2 : i ∉ p₂ := fun hmem ↦ by
          have hnd' := hnd; rw [List.nodup_append] at hnd'
          exact hnd'.2.2 i (List.mem_append_left [u, v] hip1) i hmem rfl
        have hlt_i : T.lt σ.node (f i).node := by
          by_contra hni
          have : bucket i = 0 := by
            dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hki.ne', ite_of_neg (by omega),
              ite_of_pos (by omega), ite_of_neg hip2, ite_of_neg hni]
          omega
        exact (caseA_indep_of_not_lt_omega hτo hind_jω hnlt_j hlt_i).symm
  have hk₀_cross : ∀ m ∈ s, m ≠ k₀ →
      (m < k₀ ∧ bucket k₀ ≤ bucket m ∨ k₀ < m ∧ bucket m ≤ bucket k₀) →
      Indep T σ (f m) ∧ Indep T τ (f m) := by
    intro m hm hne hcross
    have hk1 : bucket k₀ = 1 := by
      dsimp [bucket]; rw [ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl]
    rw [hk1] at hcross
    rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : bucket m = 0 := by dsimp [bucket]; rw [ite_of_pos h1]
      omega
    · have hmv : m < v := by
        by_contra hnl
        dsimp [bucket] at h2; rw [ite_of_neg (by omega), ite_of_neg hne] at h2
        by_cases h3 : m = v
        · rw [ite_of_pos h3] at h2; omega
        · rw [ite_of_neg h3, ite_of_neg hnl] at h2; omega
      have hmp2 : m ∉ p₂ := fun hmem ↦ by
        have : bucket m = 4 := by
          dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hne, ite_of_neg hmv.ne,
            ite_of_pos hmv, ite_of_pos hmem]
        omega
      have hnlt_m : ¬ T.lt σ.node (f m).node := fun hlt ↦ by
        have : bucket m = 2 := by
          dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hne, ite_of_neg hmv.ne,
            ite_of_pos hmv, ite_of_neg hmp2, ite_of_pos hlt]
        omega
      have hmp1 : m ∈ p₁ := hp_mem_p1 m hm (by omega) hmv.ne hmp2
      have hind_ωm : Indep T ω (f m) := by
        rw [← hf_k0]
        exact hsp.indep h1 (by rw [hπ]; exact precedes_left_right hmp1 hk₀_p2)
      exact caseA_indep_of_not_badA hnode hτo hind_ωm (fun h ↦ hnlt_m (badA_iff.mp h).1)
  have hsw := swapStar_bucket_expand pre post σ τ hsp 5 bucket hb_lt hbucket hk₀_cross
  have hfk : s.filter (fun i ↦ decide (bucket i = 1)) = [k₀] :=
    filter_range_singleton_prop (by omega) fun m _ ↦ by
      dsimp [bucket]; by_cases h1 : m < k₀
      · rw [ite_of_pos h1]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
      · rw [ite_of_neg h1]; by_cases h2 : m = k₀
        · rw [ite_of_pos h2]; exact ⟨fun _ ↦ h2, fun _ ↦ rfl⟩
        · rw [ite_of_neg h2]; by_cases h3 : m = v
          · rw [ite_of_pos h3]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
          · rw [ite_of_neg h3]; by_cases h4 : m < v
            · rw [ite_of_pos h4]; by_cases h5 : m ∈ p₂
              · rw [ite_of_pos h5]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
              · rw [ite_of_neg h5]; by_cases h6 : T.lt σ.node (f m).node
                · rw [ite_of_pos h6]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
                · rw [ite_of_neg h6]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
            · rw [ite_of_neg h4]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
  have hfv : s.filter (fun i ↦ decide (bucket i = 3)) = [v] :=
    filter_range_singleton_prop hv_len fun m _ ↦ by
      dsimp [bucket]; by_cases h1 : m < k₀
      · rw [ite_of_pos h1]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
      · rw [ite_of_neg h1]; by_cases h2 : m = k₀
        · rw [ite_of_pos h2]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
        · rw [ite_of_neg h2]; by_cases h3 : m = v
          · rw [ite_of_pos h3]; exact ⟨fun _ ↦ h3, fun _ ↦ rfl⟩
          · rw [ite_of_neg h3]; by_cases h4 : m < v
            · rw [ite_of_pos h4]; by_cases h5 : m ∈ p₂
              · rw [ite_of_pos h5]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h3⟩
              · rw [ite_of_neg h5]; by_cases h6 : T.lt σ.node (f m).node
                · rw [ite_of_pos h6]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h3⟩
                · rw [ite_of_neg h6]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h3⟩
            · rw [ite_of_neg h4]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h3⟩
  let ins : ℕ → List ℕ := fun i ↦ if i = k₀ then [k₀, k₀ + 1] else if i < k₀ then [i] else [i + 1]
  let g := fun i ↦ (pre ++ [σ, τ] ++ post).getD i σ
  have hgv : g (v + 1) = f v := by
    dsimp [g, f, k₀]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some]
    have h1 : (pre ++ [σ, τ]).length ≤ v + 1 := by simp; omega
    have h2 : (pre ++ [ω]).length ≤ v := by simp; omega
    rw [List.getElem_append_right h1, List.getElem_append_right h2]
    congr 1; simp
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
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hfk, hfv,
    List.flatMap_append, List.map_append] at hsw
  have hinsk : (ins k₀).map g = [σ, τ] := by
    dsimp [ins]; rw [ite_of_pos rfl]; simp [hgk0, hgk1]
  have hinsv : (ins v).map g = [f v] := by
    dsimp [ins]; rw [ite_of_neg hkv.ne', ite_of_neg (Nat.not_lt.mpr hkv.le)]; simp [hgv]
  rw [hinsk, hinsv] at hsw
  have hmid : ∀ y ∈ ((s.filter (fun i ↦ decide (bucket i = 2))).flatMap ins).map g,
      T.lt τ.node y.node ∧ Indep T (f u) y := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨m, hm, hzm⟩ := List.mem_flatMap.mp hz
    have hmb : m ∈ s ∧ bucket m = 2 := by simpa using hm
    have hkm : k₀ < m := by
      by_contra hnl; dsimp [bucket] at hmb
      rcases lt_or_eq_of_le (Nat.not_lt.mp hnl) with h1 | rfl
      · rw [ite_of_pos h1] at hmb; omega
      · rw [ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl] at hmb; omega
    have hmv : m < v := by
      by_contra hnl; dsimp [bucket] at hmb
      rw [ite_of_neg (by omega), ite_of_neg hkm.ne'] at hmb
      by_cases h3 : m = v
      · rw [ite_of_pos h3] at hmb; omega
      · rw [ite_of_neg h3, ite_of_neg hnl] at hmb; omega
    have hmp2 : m ∉ p₂ := fun hmem ↦ by
      have : bucket m = 4 := by
        dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hkm.ne', ite_of_neg hmv.ne,
          ite_of_pos hmv, ite_of_pos hmem]
      omega
    have hlt_m : T.lt σ.node (f m).node := by
      by_contra hnlt
      have : bucket m = 0 := by
        dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hkm.ne', ite_of_neg hmv.ne,
          ite_of_pos hmv, ite_of_neg hmp2, ite_of_neg hnlt]
      omega
    have hmp1 : m ∈ p₁ := hp_mem_p1 m hmb.1 (by omega) hmv.ne hmp2
    dsimp [ins] at hzm; rw [ite_of_neg hkm.ne', ite_of_neg (Nat.not_lt.mpr hkm.le)] at hzm
    simp only [List.mem_singleton] at hzm; subst hzm
    have hgm : g (m + 1) = f m := by
      dsimp [g, f, k₀]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some]
      have h1 : (pre ++ [σ, τ]).length ≤ m + 1 := by simp; omega
      have h2 : (pre ++ [ω]).length ≤ m := by simp; omega
      rw [List.getElem_append_right h1, List.getElem_append_right h2]
      congr 1; simp
    rw [hgm]
    exact ⟨hnode ▸ hlt_m, hsp.indep (by omega) (by rw [hπ]; exact precedes_left_u hmp1)⟩
  change BreakCond T (f u) (f v) at hbc
  change BadA T σ.node (f v) at hbad
  change BreakCond T τ (f v) at hby
  have hpush_fv : PushLOk T τ.node (f u) τ (f v) := by
    have hbad' := badA_iff.mp hbad
    refine ⟨hnode ▸ hbad'.1, hby, hbad'.2, fun hfue ↦ ?_, fun c hc hcv hinc ↦ ?_, fun hfud ↦ ?_⟩
    · have hne : (f u).node = (f v).node → (f v).inType ≠ .empty := fun heq he ↦
        hbc.not_break_same heq (hfue.2.1.trans he.symm)
      refine ⟨?_, hne⟩
      by_contra hnle
      have hne_uv : (f u).node ≠ (f v).node := fun heq ↦ hnle (heq ▸ T.le_refl _)
      rcases node_lt_trichotomy T hne_uv with hinc | hlt | hlt
      · exact hbc.not_indep (indep_iff.mpr ⟨hne_uv, Or.inl hinc⟩)
      · exact hnle (T.le_of_lt hlt)
      · exact hbc.not_indep (indep_iff.mpr
          ⟨hne_uv, Or.inr (Or.inr ⟨hlt, Or.inr ⟨hfue.1, hfue.2.1⟩⟩)⟩)
    · have hne_uv : (f u).node ≠ (f v).node := fun heq ↦
        (T.indepNodes_iff.mp hinc).1 (heq.symm ▸ hcv)
      rcases node_lt_trichotomy T hne_uv with hinc' | hlt | hlt
      · exact hbc.not_indep (indep_iff.mpr ⟨hne_uv, Or.inl hinc'⟩)
      · rcases T.comparable_of_le_of_le hcv (T.le_of_lt hlt) with hcu | huc
        · exact (T.indepNodes_iff.mp hinc).1 hcu
        · exact (T.indepNodes_iff.mp hinc).2 huc
      · exact (T.indepNodes_iff.mp hinc).1 (T.le_trans hcv (T.le_of_lt hlt))
    · refine ⟨fun hlt ↦ hbc.not_indep (indep_iff.mpr
          ⟨fun heq ↦ T.lt_irrefl _ (heq ▸ hlt), Or.inr (Or.inl ⟨hlt, Or.inl hfud⟩)⟩),
        fun heq hi ↦ hbc.not_break_same heq (hfud.2.trans hi.symm)⟩
  exact caseA_pushL σ τ (f u) hnode hτi _ _ rfl hpush_fv hmid
    (by simpa [List.append_assoc] using hsw)

end RewritingContractionCaseA3Left

end

end Papers.arxiv_2110_06313
