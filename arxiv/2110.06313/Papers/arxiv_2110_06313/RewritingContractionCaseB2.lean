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
public import «Papers».arxiv_2110_06313.RewritingContractionCaseA2
public import «Papers».arxiv_2110_06313.RewritingContractionCaseB

/-!
# Case B (`u < k₀ < v`, `k₀ ∈ p₁`) Base Dichotomy and `¬ BadB` Subcase

This module formalizes the `¬ BadB T σ.node (f u)` subcase and the `BadB` breaking-pair
trichotomy for `u < k₀ < v` with `k₀ ∈ p₁` in Case B (`σ.inType = .empty ∧ τ.outType = .empty`) of
Theorem `` of *Algebra of Data Reconciliation* (`arXiv:2110.06313v3`) under
standard Lean axioms.

## Main declarations

* `caseB_order_of_badB_not_break`, `caseB_badB_break_either`, `caseB_ukv_p1_not_badB`.

## Source correspondence

* Contraction preservation step in Theorem `` (Case B, `u < k₀ < v`,
  `k₀ ∈ p₁`, base trichotomy and `¬ BadB` subcase).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2110_06313

public section

universe u v w z

section RewritingContractionCaseB2

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

theorem caseB_order_of_badB_not_break {T : NodeStructure N}
    {σ x : Command N D F E} (hσo : σ.outType ≠ .empty)
    (hbad : BadB T σ.node x) (hbx : ¬ BreakCond T x σ) :
    T.parent σ.node = some x.node ∧
      (x.inType = .empty ∨ x.inType = .file) ∧ x.outType = .dir := by
  rcases badB_iff.mp hbad with ⟨hlt_xσ, hnxd⟩
  have hne_xσ : x.node ≠ σ.node := fun h ↦ T.lt_irrefl _ (h ▸ hlt_xσ)
  have hnind_xσ : ¬ Indep T x σ := fun hind ↦ by
    rcases (indep_iff.mp hind).2 with hinc | ⟨_, hty⟩ | ⟨hlt, _⟩
    · exact (T.indepNodes_iff.mp hinc).1 (T.le_of_lt hlt_xσ)
    · rcases hty with hxd | ⟨_, h2⟩
      · exact hnxd hxd
      · exact hσo h2
    · exact T.lt_asymm hlt_xσ hlt
  have hord_xσ : OrderRel T x σ := by
    by_contra hnord
    exact hbx (breakCond_iff.mpr (Or.inr ⟨hne_xσ, hnord, hnind_xσ⟩))
  rcases orderRel_iff.mp hord_xσ with ⟨hp, _⟩ | ⟨hp, h1, h2, _⟩
  · exact absurd (T.lt_trans (T.lt_of_parent hp) hlt_xσ) (T.lt_irrefl _)
  · exact ⟨hp, h1, h2⟩

theorem caseB_badB_break_either {T : NodeStructure N}
    {σ τ x y : Command N D F E} (hnode : σ.node = τ.node)
    (hσo : σ.outType ≠ .empty)
    (hτi : τ.inType ≠ .empty) (hτo : τ.outType = .empty)
    (hbad : BadB T σ.node x) (hbc : BreakCond T x y) :
    BreakCond T x σ ∨ BreakCond T τ y ∨ T.IndepNodes σ.node y.node := by
  by_cases hbx : BreakCond T x σ
  · exact Or.inl hbx
  · by_cases hby : BreakCond T τ y
    · exact Or.inr (Or.inl hby)
    · right; right
      have hx_up := caseB_order_of_badB_not_break hσo hbad hbx
      obtain ⟨hlt_xσ, _⟩ := badB_iff.mp hbad
      have hne_xσ : x.node ≠ σ.node := fun h ↦ T.lt_irrefl _ (h ▸ hlt_xσ)
      have hne_τy : τ.node ≠ y.node := by
        intro heq
        have htp_τy : τ.outType = y.inType := by
          by_contra hne_tp; exact hby (breakCond_iff.mpr (Or.inl ⟨heq, hne_tp⟩))
        have hy_node : y.node = σ.node := heq.symm.trans hnode.symm
        have hy_in : y.inType = .empty := htp_τy.symm.trans hτo
        have hne_xy : x.node ≠ y.node := hy_node ▸ hne_xσ
        apply hbc.not_indep
        cases hyo : y.outType with
        | empty =>
          exact indep_iff.mpr ⟨hne_xy, Or.inr (Or.inl ⟨hy_node ▸ hlt_xσ, Or.inr ⟨hy_in, hyo⟩⟩)⟩
        | file =>
          exfalso; apply hbc.not_orderRel
          exact orderRel_iff.mpr (Or.inr ⟨hy_node ▸ hx_up.1, hx_up.2.1, hx_up.2.2,
            hy_in, Or.inl hyo⟩)
        | dir =>
          exfalso; apply hbc.not_orderRel
          exact orderRel_iff.mpr (Or.inr ⟨hy_node ▸ hx_up.1, hx_up.2.1, hx_up.2.2,
            hy_in, Or.inr hyo⟩)
      have hind_or_ord : Indep T τ y ∨ OrderRel T τ y := by
        by_cases hind : Indep T τ y
        · exact Or.inl hind
        · right; by_contra hnord
          exact hby (breakCond_iff.mpr (Or.inr ⟨hne_τy, hnord, hind⟩))
      rcases hind_or_ord with hind_τy | hord_τy
      · rcases (indep_iff.mp hind_τy).2 with hinc | ⟨hlt, hty⟩ | ⟨hlt, hty⟩
        · exact hnode ▸ hinc
        · exfalso; apply hbc.not_indep
          rcases hty with ⟨_, h2⟩ | hye
          · rw [hτo] at h2; cases h2
          · have hlt' : T.lt σ.node y.node := hnode ▸ hlt
            exact indep_iff.mpr ⟨fun h ↦ T.lt_irrefl _ (h ▸ T.lt_trans hlt_xσ hlt'),
              Or.inr (Or.inl ⟨T.lt_trans hlt_xσ hlt', Or.inr hye⟩)⟩
        · exfalso; apply hbc.not_indep
          rcases hty with hyd | ⟨h1, _⟩
          · have hlt' : T.lt y.node σ.node := hnode ▸ hlt
            rcases T.comparable_of_le_of_le (T.le_of_lt hlt_xσ) (T.le_of_lt hlt') with h | h
            · rcases T.le_iff_eq_or_lt.mp h with heq | hxy
              · exact False.elim (hbc.not_break_same heq (hx_up.2.2.trans hyd.1.symm))
              · have hle_yx : T.le y.node x.node := T.le_parent_of_lt hlt' hx_up.1
                exact absurd (T.lt_of_lt_of_le hxy hle_yx) (T.lt_irrefl _)
            · rcases T.le_iff_eq_or_lt.mp h with heq | hyx
              · exact False.elim (hbc.not_break_same heq.symm (hx_up.2.2.trans hyd.1.symm))
              · exact indep_iff.mpr ⟨fun h0 ↦ T.lt_irrefl _ (h0 ▸ hyx),
                  Or.inr (Or.inr ⟨hyx, Or.inl hyd⟩)⟩
          · exact absurd h1 hτi
      · exfalso
        rcases orderRel_iff.mp hord_τy with ⟨hp_τ, _, _, hyi, _⟩ | ⟨_, _, hτo', _⟩
        · have heq : x.node = y.node :=
            Option.some.inj (hx_up.1.symm.trans (hnode ▸ hp_τ))
          exact hbc.not_break_same heq (hx_up.2.2.trans hyi.symm)
        · rw [hτo] at hτo'; cases hτo'

private theorem caseB_push_right_to_sigma {T : NodeStructure N}
    {l : List (Command N D F E)} (σ τ fu fv : Command N D F E)
    (hnode : σ.node = τ.node) (hσi : σ.inType = .empty) (hτo : τ.outType = .empty)
    (hbc : BreakCond T fu fv) (hnb : ¬ BadB T σ.node fu)
    (hind_σ : Indep T σ fu) (hind_τ : Indep T τ fu)
    (hind_B₄ : ∀ y : Command N D F E, y ∈ ([] : List (Command N D F E)) → Indep T fu y)
    {L₁ B₂ B₄ L₂ : List (Command N D F E)}
    (hsw : Relation.ReflTransGen (SwapStep T) l
      (L₁ ++ [fu] ++ B₂ ++ [σ, τ] ++ B₄ ++ [fv] ++ L₂))
    (hB₂ : ∀ y ∈ B₂, Indep T fu y ∨ BreakCond T fu y)
    (hB₄ : ∀ y ∈ B₄, Indep T fu y) :
    Wequiv T (listW l) 0 := by
  have _ := hind_B₄
  have _ := hnode; have _ := hσi; have _ := hτo; have _ := hnb
  induction B₂ generalizing L₁ with
  | nil =>
    have h1 : Relation.ReflTransGen (SwapStep T) l
        ((L₁ ++ [σ]) ++ [fu, τ] ++ B₄ ++ [fv] ++ L₂) :=
      hsw.tail (by simpa [List.append_assoc] using
        SwapStep.swap L₁ (τ :: B₄ ++ [fv] ++ L₂) hind_σ.symm)
    have h2 : Relation.ReflTransGen (SwapStep T) l
        ((L₁ ++ [σ, τ]) ++ fu :: B₄ ++ fv :: L₂) :=
      h1.tail (by simpa [List.append_assoc] using
        SwapStep.swap (L₁ ++ [σ]) (B₄ ++ [fv] ++ L₂) hind_τ.symm)
    have hstep := swapStar_push_right (L₁ ++ [σ, τ]) B₄ (fv :: L₂) hB₄
    exact wequiv_zero_of_swap_break (h2.trans hstep)
      (p := L₁ ++ [σ, τ] ++ B₄) (q := L₂) (by simp [List.append_assoc]) hbc
  | cons y B₂' ih =>
    rcases hB₂ y (List.mem_cons_self ..) with hind | hby
    · have hsw' : Relation.ReflTransGen (SwapStep T) l
          ((L₁ ++ [y]) ++ [fu] ++ B₂' ++ [σ, τ] ++ B₄ ++ [fv] ++ L₂) :=
        hsw.tail (by simpa [List.append_assoc] using
          SwapStep.swap L₁ (B₂' ++ [σ, τ] ++ B₄ ++ [fv] ++ L₂) hind)
      exact ih hsw' (fun z hz ↦ hB₂ z (List.mem_cons_of_mem y hz))
    · exact wequiv_zero_of_swap_break hsw
        (p := L₁) (q := B₂' ++ [σ, τ] ++ B₄ ++ [fv] ++ L₂) (by simp [List.append_assoc]) hby

private theorem exists_min_badB_index {T : NodeStructure N} {n : N} {f : ℕ → Command N D F E}
    (l : List ℕ) (hl : l ≠ []) (hlt : ∀ m ∈ l, T.lt (f m).node n) :
    ∃ m₀ ∈ l, ∀ m ∈ l, T.le (f m₀).node (f m).node := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a l' ih =>
    cases l' with
    | nil => exact ⟨a, by simp, fun m hm ↦ by simp only [List.mem_singleton] at hm; subst hm; simp⟩
    | cons b l'' =>
      obtain ⟨m₀, hm₀, hmin⟩ := ih (List.cons_ne_nil b l'') fun m hm ↦ hlt m (by simp [hm])
      have ha : T.le (f a).node n := T.le_of_lt (hlt a (by simp))
      have hm₀_le : T.le (f m₀).node n := T.le_of_lt (hlt m₀ (by simp [hm₀]))
      rcases T.comparable_of_le_of_le ha hm₀_le with h1 | h2
      · refine ⟨a, by simp, fun m hm ↦ ?_⟩
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact T.le_refl _
        · exact T.le_trans h1 (hmin m hm')
      · refine ⟨m₀, by simp [hm₀], fun m hm ↦ ?_⟩
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact h2
        · exact hmin m hm'

private theorem caseB_fu_not_badB_mid_step {T : NodeStructure N} {n : N}
    {fu fv y₀ y : Command N D F E}
    (hnb : ¬ BadB T n fu) (hbc : BreakCond T fu fv)
    (hy₀_bad : BadB T n y₀) (hy₀_fv : Indep T y₀ fv) (hy_fv : Indep T y fv)
    (hkeep : T.le y₀.node y.node ∧ (T.lt y.node n ∨ ¬ T.le fv.node y.node)) :
    Indep T fu y ∨ BreakCond T fu y := by
  by_cases hind : Indep T fu y
  · exact Or.inl hind
  · by_cases hby : BreakCond T fu y
    · exact Or.inr hby
    · exfalso
      obtain ⟨hy₀_lt, hy₀_nd⟩ := badB_iff.mp hy₀_bad
      have hne_fv_d : ∀ z : Command N D F E,
          T.le y₀.node z.node → T.lt fv.node z.node → ¬ (fv.inType = .dir ∧ fv.outType = .dir) := by
        intro z hzy hfz hfd
        rcases T.comparable_of_le_of_le hzy (T.le_of_lt hfz) with hyf | hfy
        · rcases T.le_iff_eq_or_lt.mp hyf with heq | hlt
          · exact hy₀_fv.ne_node heq
          · rcases (indep_iff.mp hy₀_fv).2 with hinc | ⟨_, hty⟩ | ⟨hlt', _⟩
            · exact (T.indepNodes_iff.mp hinc).1 (T.le_of_lt hlt)
            · rcases hty with h | hve
              · exact hy₀_nd h
              · rw [hve.1] at hfd; cases hfd.1
            · exact T.lt_asymm hlt hlt'
        · have hfn : T.lt fv.node n := T.lt_of_le_of_lt hfy hy₀_lt
          rcases node_lt_trichotomy T (fun (h : fu.node = fv.node) ↦ by
              have : T.lt fu.node n := h ▸ hfn
              have hfud : fu.inType = .dir ∧ fu.outType = .dir := by
                by_contra h'; exact hnb (badB_iff.mpr ⟨this, h'⟩)
              exact hbc.not_break_same h (hfud.2.trans hfd.1.symm)) with hinc | h1 | h2
          · exact hbc.not_indep (indep_iff.mpr ⟨fun h ↦ (T.indepNodes_iff.mp hinc).1
              (h ▸ T.le_refl _), Or.inl hinc⟩)
          · have : T.lt fu.node n := T.lt_trans h1 hfn
            have hfud : fu.inType = .dir ∧ fu.outType = .dir := by
              by_contra h'; exact hnb (badB_iff.mpr ⟨this, h'⟩)
            exact hbc.not_indep (indep_iff.mpr ⟨fun h ↦ T.lt_irrefl _ (h ▸ h1),
              Or.inr (Or.inl ⟨h1, Or.inl hfud⟩)⟩)
          · exact hbc.not_indep (indep_iff.mpr ⟨fun h ↦ T.lt_irrefl _ (h ▸ h2),
              Or.inr (Or.inr ⟨h2, Or.inl hfd⟩)⟩)
      by_cases hle_fvy : T.le fv.node y.node
      · have hlt_fvy : T.lt fv.node y.node :=
          (T.le_iff_eq_or_lt.mp hle_fvy).resolve_left (fun h ↦ hy_fv.ne_node h.symm)
        have hlt_yn : T.lt y.node n := hkeep.2.resolve_right (fun hn ↦ hn hle_fvy)
        have hye : y.inType = .empty ∧ y.outType = .empty := by
          rcases (indep_iff.mp hy_fv).2 with hinc | ⟨hlt, _⟩ | ⟨_, hty⟩
          · exact absurd hle_fvy (T.indepNodes_iff.mp hinc).2
          · exact absurd hlt (T.lt_asymm hlt_fvy)
          · exact hty.elim (fun h ↦ absurd h (hne_fv_d y hkeep.1 hlt_fvy)) id
        by_cases heq_fuy : fu.node = y.node
        · have hlt_fun : T.lt fu.node n := heq_fuy ▸ hlt_yn
          have hfud : fu.inType = .dir ∧ fu.outType = .dir := by
            by_contra h'; exact hnb (badB_iff.mpr ⟨hlt_fun, h'⟩)
          exact hby (breakCond_iff.mpr (Or.inl ⟨heq_fuy, fun h ↦ by
            rw [hfud.2, hye.1] at h; cases h⟩))
        · rcases node_lt_trichotomy T heq_fuy with hinc | h1 | h2
          · exact hind (indep_iff.mpr ⟨heq_fuy, Or.inl hinc⟩)
          · have hlt_fun : T.lt fu.node n := T.lt_trans h1 hlt_yn
            have hfud : fu.inType = .dir ∧ fu.outType = .dir := by
              by_contra h'; exact hnb (badB_iff.mpr ⟨hlt_fun, h'⟩)
            exact hind (indep_iff.mpr ⟨heq_fuy, Or.inr (Or.inl ⟨h1, Or.inl hfud⟩)⟩)
          · have hord : OrderRel T fu y := by
              by_contra hn; exact hby (breakCond_iff.mpr (Or.inr ⟨heq_fuy, hn, hind⟩))
            rcases orderRel_iff.mp hord with ⟨_, _, _, hyi, _⟩ | ⟨hp, _⟩
            · rw [hye.1] at hyi; cases hyi
            · exact T.lt_asymm h2 (T.lt_of_parent hp)
      · have hn_fvy₀ : ¬ T.lt fv.node y₀.node := fun h ↦
          hle_fvy (T.le_trans (T.le_of_lt h) hkeep.1)
        rcases node_lt_trichotomy T hy₀_fv.ne_node with hinc_y₀ | hlt_y₀fv | hlt_fvy₀
        · have hinc_y : T.IndepNodes y.node fv.node := T.indepNodes_iff.mpr ⟨fun hyf ↦
            (T.indepNodes_iff.mp hinc_y₀).1 (T.le_trans hkeep.1 hyf), hle_fvy⟩
          by_cases heq_fuy : fu.node = y.node
          · have hinc_fu : T.IndepNodes fu.node fv.node := heq_fuy.symm ▸ hinc_y
            exact hbc.not_indep (indep_iff.mpr ⟨fun h ↦ (T.indepNodes_iff.mp hinc_fu).1
              (h ▸ T.le_refl _), Or.inl hinc_fu⟩)
          · have hord : OrderRel T fu y := by
              by_contra hn; exact hby (breakCond_iff.mpr (Or.inr ⟨heq_fuy, hn, hind⟩))
            rcases orderRel_iff.mp hord with ⟨hp, _⟩ | ⟨hp, h1, _⟩
            · have hle_yfu : T.le y.node fu.node := T.le_of_lt (T.lt_of_parent hp)
              have hle_fu_fv : ¬ T.le fu.node fv.node := fun h ↦
                (T.indepNodes_iff.mp hinc_y).1 (T.le_trans hle_yfu h)
              have hle_fv_fu : ¬ T.le fv.node fu.node := fun h ↦ by
                rcases T.comparable_of_le_of_le hle_yfu h with h' | h'
                · exact (T.indepNodes_iff.mp hinc_y).1 h'
                · exact (T.indepNodes_iff.mp hinc_y).2 h'
              exact hbc.not_indep (indep_iff.mpr ⟨fun h ↦ hle_fv_fu (h ▸ T.le_refl _),
                Or.inl (T.indepNodes_iff.mpr ⟨hle_fu_fv, hle_fv_fu⟩)⟩)
            · have hlt_fu_y : T.lt fu.node y.node := T.lt_of_parent hp
              rcases T.comparable_of_le_of_le (T.le_of_lt hlt_fu_y) hkeep.1 with hfu_y₀ | hy₀_fu
              · rcases T.le_iff_eq_or_lt.mp hfu_y₀ with heq | hlt_fu_y₀
                · exact hnb (badB_iff.mpr ⟨heq ▸ hy₀_lt, fun hd ↦ by
                    rcases h1 with h | h <;> rw [h] at hd <;> cases hd.1⟩)
                · exact hnb (badB_iff.mpr ⟨T.lt_trans hlt_fu_y₀ hy₀_lt, fun hd ↦ by
                    rcases h1 with h | h <;> rw [h] at hd <;> cases hd.1⟩)
              · have hinc_fu : T.IndepNodes fu.node fv.node := T.indepNodes_iff.mpr
                  ⟨fun h ↦ (T.indepNodes_iff.mp hinc_y₀).1 (T.le_trans hy₀_fu h),
                   fun h ↦ by
                     rcases T.comparable_of_le_of_le hy₀_fu h with h' | h'
                     · exact (T.indepNodes_iff.mp hinc_y₀).1 h'
                     · exact (T.indepNodes_iff.mp hinc_y₀).2 h'⟩
                exact hbc.not_indep (indep_iff.mpr ⟨fun h ↦ (T.indepNodes_iff.mp hinc_fu).1
                  (h ▸ T.le_refl _), Or.inl hinc_fu⟩)
        · have hfve : fv.inType = .empty ∧ fv.outType = .empty := by
            rcases (indep_iff.mp hy₀_fv).2 with hinc | ⟨_, hty⟩ | ⟨hlt', _⟩
            · exact absurd (T.le_of_lt hlt_y₀fv) (T.indepNodes_iff.mp hinc).1
            · exact hty.elim (fun h ↦ absurd h hy₀_nd) id
            · exact absurd hlt_y₀fv (T.lt_asymm hlt')
          by_cases heq_fuy : fu.node = y.node
          · rcases (indep_iff.mp hy_fv).2 with hinc | ⟨hlt, _⟩ | ⟨hlt, _⟩
            · have hinc' : T.IndepNodes fu.node fv.node := heq_fuy.symm ▸ hinc
              exact hbc.not_indep (indep_iff.mpr ⟨fun h ↦ (T.indepNodes_iff.mp hinc').1
                (h ▸ T.le_refl _), Or.inl hinc'⟩)
            · exact hbc.not_indep (indep_iff.mpr ⟨fun h ↦ T.lt_irrefl _ (h ▸ heq_fuy ▸ hlt),
                Or.inr (Or.inl ⟨heq_fuy ▸ hlt, Or.inr hfve⟩)⟩)
            · exact hle_fvy (T.le_of_lt hlt)
          · have hord : OrderRel T fu y := by
              by_contra hn; exact hby (breakCond_iff.mpr (Or.inr ⟨heq_fuy, hn, hind⟩))
            rcases orderRel_iff.mp hord with ⟨hp, _⟩ | ⟨hp, h1, _⟩
            · have hle_yfu : T.le y.node fu.node := T.le_of_lt (T.lt_of_parent hp)
              rcases (indep_iff.mp hy_fv).2 with hinc | ⟨hlt_yfv, _⟩ | ⟨hlt_fvy, _⟩
              · have hle_fu_fv : ¬ T.le fu.node fv.node := fun h ↦
                  (T.indepNodes_iff.mp hinc).1 (T.le_trans hle_yfu h)
                have hle_fv_fu : ¬ T.le fv.node fu.node := fun h ↦ by
                  rcases T.comparable_of_le_of_le hle_yfu h with h' | h'
                  · exact (T.indepNodes_iff.mp hinc).1 h'
                  · exact (T.indepNodes_iff.mp hinc).2 h'
                exact hbc.not_indep (indep_iff.mpr ⟨fun h ↦ hle_fu_fv (h ▸ T.le_refl _),
                  Or.inl (T.indepNodes_iff.mpr ⟨hle_fu_fv, hle_fv_fu⟩)⟩)
              · by_cases hle_fu_fv : T.lt fu.node fv.node
                · exact hbc.not_indep (indep_iff.mpr ⟨fun h ↦ T.lt_irrefl _ (h ▸ hle_fu_fv),
                    Or.inr (Or.inl ⟨hle_fu_fv, Or.inr hfve⟩)⟩)
                · by_cases hle_fv_fu : T.le fv.node fu.node
                  · rcases T.le_iff_eq_or_lt.mp hle_fv_fu with heq | hlt_fv_fu
                    · have hfuo : fu.outType = .empty := (orderRel_iff.mp hord).elim
                        (fun h ↦ h.2.2.1) (fun h ↦ absurd (T.lt_trans (T.lt_of_parent hp)
                          (T.lt_of_parent h.1)) (T.lt_irrefl _))
                      exact hbc.not_break_same heq.symm (hfuo.trans hfve.1.symm)
                    · exact T.lt_irrefl _
                        (T.lt_of_lt_of_le hlt_yfv (T.le_parent_of_lt hlt_fv_fu hp))
                  · have hinc_fu : T.IndepNodes fu.node fv.node := T.indepNodes_iff.mpr
                      ⟨fun h ↦ (T.le_iff_eq_or_lt.mp h).elim (fun h' ↦ hle_fv_fu (h' ▸ T.le_refl _))
                        hle_fu_fv, hle_fv_fu⟩
                    exact hbc.not_indep (indep_iff.mpr ⟨fun h ↦ (T.indepNodes_iff.mp hinc_fu).1
                      (h ▸ T.le_refl _), Or.inl hinc_fu⟩)
              · exact hle_fvy (T.le_of_lt hlt_fvy)
            · rcases (indep_iff.mp hy_fv).2 with hinc | ⟨hlt_yfv, _⟩ | ⟨hlt_fvy, _⟩
              · have hle_fu_fv : ¬ T.le fu.node fv.node := fun h ↦ by
                  have hlt_fu_fv : T.lt fu.node fv.node :=
                    (T.le_iff_eq_or_lt.mp h).resolve_left fun h' ↦
                      (T.indepNodes_iff.mp hinc).2 (h' ▸ T.le_of_lt (T.lt_of_parent hp))
                  exact hbc.not_indep (indep_iff.mpr ⟨fun h0 ↦ T.lt_irrefl _ (h0 ▸ hlt_fu_fv),
                    Or.inr (Or.inl ⟨hlt_fu_fv, Or.inr hfve⟩)⟩)
                have hle_fv_fu : ¬ T.le fv.node fu.node := fun h ↦
                  (T.indepNodes_iff.mp hinc).2 (T.le_trans h (T.le_of_lt (T.lt_of_parent hp)))
                exact hbc.not_indep (indep_iff.mpr ⟨fun h ↦ hle_fu_fv (h ▸ T.le_refl _),
                  Or.inl (T.indepNodes_iff.mpr ⟨hle_fu_fv, hle_fv_fu⟩)⟩)
              · exact hbc.not_indep (indep_iff.mpr ⟨fun h ↦ T.lt_irrefl _
                  (h ▸ T.lt_trans (T.lt_of_parent hp) hlt_yfv),
                  Or.inr (Or.inl ⟨T.lt_trans (T.lt_of_parent hp) hlt_yfv, Or.inr hfve⟩)⟩)
              · exact hle_fvy (T.le_of_lt hlt_fvy)
        · exact absurd hlt_fvy₀ hn_fvy₀

theorem caseB_ukv_p1_not_badB {T : NodeStructure N}
    (pre post : List (Command N D F E)) (σ τ : Command N D F E) {π p₁ p₂ : List ℕ} {u v : ℕ}
    (hnode : σ.node = τ.node) (hσi : σ.inType = .empty) (hτo : τ.outType = .empty)
    (hsp : SwapPerm T
      (fun i ↦ (pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD i σ)
      (List.range (pre.length + 1 + post.length)) π)
    (hπ : π = p₁ ++ [u, v] ++ p₂) (huk : u < pre.length) (hkv : pre.length < v)
    (hv_len : v < pre.length + 1 + post.length) (hk₀_p1 : pre.length ∈ p₁)
    (hbc : BreakCond T
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD u σ)
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD v σ))
    (hnb : ¬ BadB T σ.node
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD u σ)) :
    Wequiv T (listW (pre ++ [σ, τ] ++ post)) 0 := by
  classical
  let ω : Command N D F E := ⟨σ.node, σ.inType, τ.outVal⟩
  let f := fun i ↦ (pre ++ [ω] ++ post).getD i σ
  let k₀ := pre.length
  let s := List.range (k₀ + 1 + post.length)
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
  have hv_np1 : v ∉ p₁ := fun hmem ↦ by
    have hnd' := hnd
    rw [List.nodup_append, List.nodup_append] at hnd'
    exact hnd'.1.2.2 v hmem v (by simp) rfl
  have hind_uω : Indep T (f u) ω := by
    rw [← hf_k0]; exact hsp.indep huk (by rw [hπ]; exact precedes_left_u hk₀_p1)
  obtain ⟨hind_σu, hind_τu⟩ := caseB_indep_of_not_badB hnode hσi hind_uω.symm hnb
  let badList : List ℕ := s.filter fun m ↦ decide (u < m ∧ m < k₀ ∧ m ∉ p₁ ∧ BadB T σ.node (f m))
  have hrun : ∀ (Keep : ℕ → Prop) [DecidablePred Keep],
      (∀ m ∈ s, u < m → m < k₀ → m ∉ p₁ → BadB T σ.node (f m) → Keep m) →
      (∀ i ∈ s, ∀ j ∈ s, i < j → u < i → j < k₀ → i ∉ p₁ → j ∉ p₁ →
        ¬ Keep i → Keep j → Indep T (f i) (f j)) →
      (∀ m ∈ s, u < m → m < k₀ → m ∉ p₁ → Keep m →
        Indep T (f u) (f m) ∨ BreakCond T (f u) (f m)) →
      Wequiv T (listW (pre ++ [σ, τ] ++ post)) 0 := by
    intro Keep _ hkeep_bad hkeep_indep hkeep_push
    let bucket : ℕ → ℕ := fun m ↦
      if m < u then 0
      else if m = u then 1
      else if m = k₀ then 3
      else if m = v then 5
      else if m < k₀ then if m ∈ p₁ then 0 else if Keep m then 2 else 6
      else if m < v then if m ∈ p₁ then 4 else 6
      else 6
    have hb_lt : ∀ m ∈ s, bucket m < 7 := fun m _ ↦ by
      dsimp [bucket]
      by_cases h1 : m < u
      · rw [ite_of_pos h1]; decide
      · rw [ite_of_neg h1]; by_cases h2 : m = u
        · rw [ite_of_pos h2]; decide
        · rw [ite_of_neg h2]; by_cases h3 : m = k₀
          · rw [ite_of_pos h3]; decide
          · rw [ite_of_neg h3]; by_cases h4 : m = v
            · rw [ite_of_pos h4]; decide
            · rw [ite_of_neg h4]; by_cases h5 : m < k₀
              · rw [ite_of_pos h5]; by_cases h6 : m ∈ p₁
                · rw [ite_of_pos h6]; decide
                · rw [ite_of_neg h6]; by_cases h7 : Keep m
                  · rw [ite_of_pos h7]; decide
                  · rw [ite_of_neg h7]; decide
              · rw [ite_of_neg h5]; by_cases h8 : m < v
                · rw [ite_of_pos h8]; by_cases h9 : m ∈ p₁
                  · rw [ite_of_pos h9]; decide
                  · rw [ite_of_neg h9]; decide
                · rw [ite_of_neg h8]; decide
    have hp1_bucket : ∀ m ∈ p₁,
        bucket m = if m < k₀ then 0 else if m = k₀ then 3 else if m < v then 4 else 6 := by
      intro m hm
      have hmu : m ≠ u := fun h ↦ hu_np1 (h ▸ hm)
      have hmv : m ≠ v := fun h ↦ hv_np1 (h ▸ hm)
      dsimp [bucket]
      by_cases h1 : m < u
      · have hk : m < k₀ := by omega
        rw [ite_of_pos h1, ite_of_pos hk]
      · rw [ite_of_neg h1, ite_of_neg hmu]
        by_cases h3 : m = k₀
        · rw [ite_of_pos h3, ite_of_neg (by omega), ite_of_pos h3]
        · rw [ite_of_neg h3, ite_of_neg hmv]
          by_cases h5 : m < k₀
          · rw [ite_of_pos h5, ite_of_pos hm, ite_of_pos h5]
          · rw [ite_of_neg h5, ite_of_neg h5, ite_of_neg h3]
            by_cases h8 : m < v
            · rw [ite_of_pos h8, ite_of_pos hm, ite_of_pos h8]
            · rw [ite_of_neg h8, ite_of_neg h8]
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
      by_cases hjv : j = v
      · subst j
        have hbv : bucket v = 5 := by
          dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hju_gt.ne', ite_of_neg hkv.ne',
            ite_of_pos rfl]
        have hbi6 : bucket i = 6 := by have := hb_lt i hi; omega
        have hiu_ne : i ≠ u := fun heq ↦ by
          subst i
          have : bucket u = 1 := by
            dsimp [bucket]; rw [ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl]
          omega
        have hi_np1 : i ∉ p₁ := fun hip1 ↦ by
          rw [hp1_bucket i hip1] at hbi6
          split_ifs at hbi6 <;> omega
        have hip2 : i ∈ p₂ := hp_mem_p2 i hi hiu_ne hij.ne hi_np1
        exact hsp.indep hij (by rw [hπ]; exact precedes_v_right hip2)
      · have hjk0 : j ≠ k₀ := fun h ↦ hj_np1 (h ▸ hk₀_p1)
        by_cases hjk_lt : j < k₀
        · have hj_keep : Keep j := by
            by_contra hnj
            have hbj6 : bucket j = 6 := by
              dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hju_gt.ne', ite_of_neg hjk0,
                ite_of_neg hjv, ite_of_pos hjk_lt, ite_of_neg hj_np1, ite_of_neg hnj]
            have := hb_lt i hi; omega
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
              have hbj2 : bucket j = 2 := by
                dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hju_gt.ne', ite_of_neg hjk0,
                  ite_of_neg hjv, ite_of_pos hjk_lt, ite_of_neg hj_np1, ite_of_pos hj_keep]
              omega
          have hi_nkeep : ¬ Keep i := fun hki ↦ by
            have : bucket i = 2 := by
              dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hiu_gt.ne',
                ite_of_neg hik_lt.ne, ite_of_neg (by omega), ite_of_pos hik_lt,
                ite_of_neg hi_np1, ite_of_pos hki]
            have hbj2 : bucket j = 2 := by
              dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hju_gt.ne', ite_of_neg hjk0,
                ite_of_neg hjv, ite_of_pos hjk_lt, ite_of_neg hj_np1, ite_of_pos hj_keep]
            omega
          exact hkeep_indep i hi j hj hij hiu_gt hjk_lt hi_np1 hj_np1 hi_nkeep hj_keep
        · have hbj6 : bucket j = 6 := by
            dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hju_gt.ne', ite_of_neg hjk0,
              ite_of_neg hjv, ite_of_neg hjk_lt]
            by_cases h8 : j < v
            · rw [ite_of_pos h8, ite_of_neg hj_np1]
            · rw [ite_of_neg h8]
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
        have hnkeep : ¬ Keep m := fun hk ↦ by
          have : bucket m = 2 := by
            dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hmu_gt.ne', ite_of_neg hne,
              ite_of_neg (by omega), ite_of_pos h1, ite_of_neg hmp1, ite_of_pos hk]
          omega
        have hmp2 : m ∈ p₂ := hp_mem_p2 m hm hmu_gt.ne' (by omega) hmp1
        have hind_ωm : Indep T ω (f m) := by
          rw [← hf_k0]
          exact (hsp.indep h1 (by rw [hπ]; exact precedes_left_right hk₀_p1 hmp2)).symm
        exact caseB_indep_of_not_badB hnode hσi hind_ωm
          fun hbad ↦ hnkeep (hkeep_bad m hm hmu_gt h1 hmp1 hbad)
      · have hge4 : 4 ≤ bucket m := by
          dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg hne]
          by_cases h4 : m = v
          · rw [ite_of_pos h4]; decide
          · rw [ite_of_neg h4, ite_of_neg (Nat.not_lt.mpr h1.le)]
            by_cases h8 : m < v
            · rw [ite_of_pos h8]; by_cases h9 : m ∈ p₁
              · rw [ite_of_pos h9]
              · rw [ite_of_neg h9]; decide
            · rw [ite_of_neg h8]; decide
        omega
    have hsw := swapStar_bucket_expand pre post σ τ hsp 7 bucket hb_lt hbucket hk₀_cross
    have hfu : s.filter (fun i ↦ decide (bucket i = 1)) = [u] :=
      filter_range_singleton_prop (by omega) fun m _ ↦ by
        dsimp [bucket]; by_cases h1 : m < u
        · rw [ite_of_pos h1]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
        · rw [ite_of_neg h1]; by_cases h2 : m = u
          · rw [ite_of_pos h2]; exact ⟨fun _ ↦ h2, fun _ ↦ rfl⟩
          · rw [ite_of_neg h2]; by_cases h3 : m = k₀
            · rw [ite_of_pos h3]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
            · rw [ite_of_neg h3]; by_cases h4 : m = v
              · rw [ite_of_pos h4]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
              · rw [ite_of_neg h4]; by_cases h5 : m < k₀
                · rw [ite_of_pos h5]; by_cases h6 : m ∈ p₁
                  · rw [ite_of_pos h6]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
                  · rw [ite_of_neg h6]; split_ifs <;> exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
                · rw [ite_of_neg h5]; by_cases h8 : m < v
                  · rw [ite_of_pos h8]; split_ifs <;> exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
                  · rw [ite_of_neg h8]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
    have hfk : s.filter (fun i ↦ decide (bucket i = 3)) = [k₀] :=
      filter_range_singleton_prop (by omega) fun m _ ↦ by
        dsimp [bucket]; by_cases h1 : m < u
        · rw [ite_of_pos h1]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
        · rw [ite_of_neg h1]; by_cases h2 : m = u
          · rw [ite_of_pos h2]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
          · rw [ite_of_neg h2]; by_cases h3 : m = k₀
            · rw [ite_of_pos h3]; exact ⟨fun _ ↦ h3, fun _ ↦ rfl⟩
            · rw [ite_of_neg h3]; by_cases h4 : m = v
              · rw [ite_of_pos h4]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h3⟩
              · rw [ite_of_neg h4]; by_cases h5 : m < k₀
                · rw [ite_of_pos h5]; by_cases h6 : m ∈ p₁
                  · rw [ite_of_pos h6]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h3⟩
                  · rw [ite_of_neg h6]; split_ifs <;> exact ⟨fun h ↦ by omega, fun h ↦ absurd h h3⟩
                · rw [ite_of_neg h5]; by_cases h8 : m < v
                  · rw [ite_of_pos h8]; split_ifs <;> exact ⟨fun h ↦ by omega, fun h ↦ absurd h h3⟩
                  · rw [ite_of_neg h8]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h3⟩
    have hfv : s.filter (fun i ↦ decide (bucket i = 5)) = [v] :=
      filter_range_singleton_prop hv_len fun m _ ↦ by
        dsimp [bucket]; by_cases h1 : m < u
        · rw [ite_of_pos h1]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
        · rw [ite_of_neg h1]; by_cases h2 : m = u
          · rw [ite_of_pos h2]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
          · rw [ite_of_neg h2]; by_cases h3 : m = k₀
            · rw [ite_of_pos h3]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
            · rw [ite_of_neg h3]; by_cases h4 : m = v
              · rw [ite_of_pos h4]; exact ⟨fun _ ↦ h4, fun _ ↦ rfl⟩
              · rw [ite_of_neg h4]; by_cases h5 : m < k₀
                · rw [ite_of_pos h5]; by_cases h6 : m ∈ p₁
                  · rw [ite_of_pos h6]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h4⟩
                  · rw [ite_of_neg h6]; split_ifs <;> exact ⟨fun h ↦ by omega, fun h ↦ absurd h h4⟩
                · rw [ite_of_neg h5]; by_cases h8 : m < v
                  · rw [ite_of_pos h8]; split_ifs <;> exact ⟨fun h ↦ by omega, fun h ↦ absurd h h4⟩
                  · rw [ite_of_neg h8]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h4⟩
    let ins : ℕ → List ℕ := fun i ↦ if i = k₀ then [k₀, k₀ + 1] else if i < k₀ then [i] else [i + 1]
    let g := fun i ↦ (pre ++ [σ, τ] ++ post).getD i σ
    have hgu : g u = f u := by
      dsimp [g, f, k₀]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
        List.getElem_append_left (by simp; omega), List.getElem_append_left huk,
        List.getElem_append_left (by simp; omega), List.getElem_append_left huk]
    have hgv : g (v + 1) = f v := by
      dsimp [g, f, k₀]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some]
      have h1 : (pre ++ [σ, τ]).length ≤ v + 1 := by simp; omega
      have h2 : (pre ++ [ω]).length ≤ v := by simp; omega
      rw [List.getElem_append_right h1, List.getElem_append_right h2]; congr 1; simp
    have hgk0 : g k₀ = σ := by
      dsimp [g, k₀]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp),
        Option.getD_some, List.getElem_append_left (by simp),
        List.getElem_append_right (Nat.le_refl _)]; simp
    have hgk1 : g (k₀ + 1) = τ := by
      dsimp [g, k₀]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp),
        Option.getD_some, List.getElem_append_left (by simp),
        List.getElem_append_right (Nat.le_succ _)]; simp [Nat.add_sub_cancel_left]
    have hr7 : List.range 7 = [0, 1, 2, 3, 4, 5, 6] := by decide
    change Relation.ReflTransGen (SwapStep T) (pre ++ [σ, τ] ++ post)
      ((((List.range 7).flatMap (fun b ↦ s.filter (fun i ↦ decide (bucket i = b)))).flatMap
        ins).map g) at hsw
    rw [hr7] at hsw
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hfu, hfk, hfv,
      List.flatMap_append, List.map_append] at hsw
    have hinsu : (ins u).map g = [f u] := by
      dsimp [ins]; rw [ite_of_neg huk.ne, ite_of_pos huk]; simp [hgu]
    have hinsk : (ins k₀).map g = [σ, τ] := by
      dsimp [ins]; rw [ite_of_pos rfl]; simp [hgk0, hgk1]
    have hinsv : (ins v).map g = [f v] := by
      dsimp [ins]; rw [ite_of_neg hkv.ne', ite_of_neg (Nat.not_lt.mpr hkv.le)]; simp [hgv]
    rw [hinsu, hinsk, hinsv] at hsw
    have hB₂ : ∀ y ∈ ((s.filter (fun i ↦ decide (bucket i = 2))).flatMap ins).map g,
        Indep T (f u) y ∨ BreakCond T (f u) y := by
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
            · rw [ite_of_neg h3] at hmb; by_cases h4 : m = v
              · rw [ite_of_pos h4] at hmb; omega
              · rw [ite_of_neg h4, ite_of_neg hnl] at hmb
                by_cases h8 : m < v
                · rw [ite_of_pos h8] at hmb; split_ifs at hmb <;> omega
                · rw [ite_of_neg h8] at hmb; omega
      have hmu : u < m := by
        by_contra hle; rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hle) with h1 | heq
        · have : bucket m = 0 := by dsimp [bucket]; rw [ite_of_pos h1]
          omega
        · subst heq; dsimp [bucket] at hmb
          rw [ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl] at hmb; omega
      have hmp1 : m ∉ p₁ := fun hmem ↦ by
        rw [hp1_bucket m hmem, ite_of_pos hmk] at hmb; omega
      have hk_m : Keep m := by
        by_contra hnk; dsimp [bucket] at hmb
        rw [ite_of_neg (by omega), ite_of_neg hmu.ne', ite_of_neg hmk.ne,
          ite_of_neg (by omega), ite_of_pos hmk, ite_of_neg hmp1, ite_of_neg hnk] at hmb
        omega
      dsimp [ins] at hzm; rw [ite_of_neg hmk.ne, ite_of_pos hmk] at hzm
      simp only [List.mem_singleton] at hzm; rw [hzm]
      have hgm : g m = f m := by
        dsimp [g, f, k₀]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
          List.getElem_append_left (by simp; omega), List.getElem_append_left hmk,
          List.getElem_append_left (by simp; omega), List.getElem_append_left hmk]
      rw [hgm]
      exact hkeep_push m hmb.1 hmu hmk hmp1 hk_m
    have hB₄ : ∀ y ∈ ((s.filter (fun i ↦ decide (bucket i = 4))).flatMap ins).map g,
        Indep T (f u) y := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      obtain ⟨m, hm, hzm⟩ := List.mem_flatMap.mp hz
      have hmb : m ∈ s ∧ bucket m = 4 := by simpa using hm
      have hkm : k₀ < m := by
        by_contra hnl; dsimp [bucket] at hmb
        rcases lt_or_eq_of_le (Nat.not_lt.mp hnl) with hlt | rfl
        · have hne4 : bucket m ≠ 4 := by
            dsimp [bucket]
            by_cases h1 : m < u
            · rw [ite_of_pos h1]; decide
            · rw [ite_of_neg h1]; by_cases h2 : m = u
              · rw [ite_of_pos h2]; decide
              · rw [ite_of_neg h2, ite_of_neg hlt.ne, ite_of_neg (by omega), ite_of_pos hlt]
                split_ifs <;> decide
          exact hne4 hmb.2
        · rw [ite_of_neg (by omega), ite_of_neg huk.ne', ite_of_pos rfl] at hmb; omega
      have hmv : m < v := by
        by_contra hnl; dsimp [bucket] at hmb
        rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg hkm.ne'] at hmb
        by_cases h4 : m = v
        · rw [ite_of_pos h4] at hmb; omega
        · rw [ite_of_neg h4, ite_of_neg (Nat.not_lt.mpr hkm.le), ite_of_neg hnl] at hmb; omega
      have hmp1 : m ∈ p₁ := by
        by_contra hnp1; dsimp [bucket] at hmb
        rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg hkm.ne',
          ite_of_neg hmv.ne, ite_of_neg (Nat.not_lt.mpr hkm.le), ite_of_pos hmv,
          ite_of_neg hnp1] at hmb
        omega
      dsimp [ins] at hzm; rw [ite_of_neg hkm.ne', ite_of_neg (Nat.not_lt.mpr hkm.le)] at hzm
      simp only [List.mem_singleton] at hzm; subst hzm
      have hgm : g (m + 1) = f m := by
        dsimp [g, f, k₀]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some]
        have h1 : (pre ++ [σ, τ]).length ≤ m + 1 := by simp; omega
        have h2 : (pre ++ [ω]).length ≤ m := by simp; omega
        rw [List.getElem_append_right h1, List.getElem_append_right h2]; congr 1; simp
      rw [hgm]
      exact hsp.indep (by omega) (by rw [hπ]; exact precedes_left_u hmp1)
    exact caseB_push_right_to_sigma σ τ (f u) (f v) hnode hσi hτo hbc hnb hind_σu hind_τu
      (fun _ h ↦ by simp at h) (by simpa [List.append_assoc] using hsw) hB₂ hB₄
  by_cases hbl : badList = []
  · refine hrun (fun _ ↦ False) (fun m hm hmu hmk hmp1 hbad ↦ ?_)
      (fun _ _ _ _ _ _ _ _ _ _ hk ↦ False.elim hk) (fun _ _ _ _ _ hk ↦ False.elim hk)
    have hmem : m ∈ badList :=
      List.mem_filter.mpr ⟨hm, decide_eq_true ⟨hmu, hmk, hmp1, hbad⟩⟩
    rw [hbl] at hmem; simp at hmem
  · obtain ⟨m₀, hm₀, hmin⟩ := exists_min_badB_index badList hbl fun m hm ↦ by
      have hm' : m ∈ s ∧ u < m ∧ m < k₀ ∧ m ∉ p₁ ∧ BadB T σ.node (f m) := by
        simp only [badList, List.mem_filter, decide_eq_true_eq] at hm
        exact hm
      exact (badB_iff.mp hm'.2.2.2.2).1
    have hm₀' : m₀ ∈ s ∧ u < m₀ ∧ m₀ < k₀ ∧ m₀ ∉ p₁ ∧ BadB T σ.node (f m₀) := by
      simp only [badList, List.mem_filter, decide_eq_true_eq] at hm₀
      exact hm₀
    have hm₀_p2 : m₀ ∈ p₂ := hp_mem_p2 m₀ hm₀'.1 hm₀'.2.1.ne' (by omega) hm₀'.2.2.2.1
    have hy₀_fv : Indep T (f m₀) (f v) :=
      hsp.indep (by omega) (by rw [hπ]; exact precedes_v_right hm₀_p2)
    let Keep : ℕ → Prop := fun m ↦
      T.le (f m₀).node (f m).node ∧ (T.lt (f m).node σ.node ∨ ¬ T.le (f v).node (f m).node)
    refine hrun Keep ?_ ?_ ?_
    · intro m hm hmu hmk hmp1 hbad
      have hm_bad : m ∈ badList :=
        List.mem_filter.mpr ⟨hm, decide_eq_true ⟨hmu, hmk, hmp1, hbad⟩⟩
      exact ⟨hmin m hm_bad, Or.inl (badB_iff.mp hbad).1⟩
    · intro i hi j hj hij hiu hjk hip1 hjp1 hni hkj
      have hbad_i : ¬ BadB T σ.node (f i) := fun hbad ↦
        hni ⟨hmin i (List.mem_filter.mpr ⟨hi, decide_eq_true ⟨hiu, by omega, hip1, hbad⟩⟩),
          Or.inl (badB_iff.mp hbad).1⟩
      have hi_p2 : i ∈ p₂ := hp_mem_p2 i hi hiu.ne' (by omega) hip1
      have hj_p2 : j ∈ p₂ := hp_mem_p2 j hj (by omega) (by omega) hjp1
      have hi_fv : Indep T (f i) (f v) :=
        hsp.indep (by omega) (by rw [hπ]; exact precedes_v_right hi_p2)
      have hj_fv : Indep T (f j) (f v) :=
        hsp.indep (by omega) (by rw [hπ]; exact precedes_v_right hj_p2)
      by_cases hle_i : T.le (f m₀).node (f i).node
      · have hnot_lt : ¬ T.lt (f i).node σ.node := fun hlt ↦ hni ⟨hle_i, Or.inl hlt⟩
        have hle_fv_i : T.le (f v).node (f i).node := by
          by_contra hnl; exact hni ⟨hle_i, Or.inr hnl⟩
        have hlt_fv_i : T.lt (f v).node (f i).node :=
          (T.le_iff_eq_or_lt.mp hle_fv_i).resolve_left (fun h ↦ hi_fv.ne_node h.symm)
        have hn_fvd : ¬ (f v).inType = .dir ∨ ¬ (f v).outType = .dir := by
          by_contra h'; push Not at h'
          rcases T.comparable_of_le_of_le hle_i (T.le_of_lt hlt_fv_i) with h1 | h2
          · rcases T.le_iff_eq_or_lt.mp h1 with heq | hlt
            · exact hy₀_fv.ne_node heq
            · rcases (indep_iff.mp hy₀_fv).2 with hinc | ⟨_, hty⟩ | ⟨hlt', _⟩
              · exact (T.indepNodes_iff.mp hinc).1 (T.le_of_lt hlt)
              · rcases hty with h | hve
                · exact (badB_iff.mp hm₀'.2.2.2.2).2 h
                · rw [hve.1] at h'; cases h'.1
              · exact T.lt_asymm hlt hlt'
          · have hfn : T.lt (f v).node σ.node :=
              T.lt_of_le_of_lt h2 (badB_iff.mp hm₀'.2.2.2.2).1
            rcases node_lt_trichotomy T (fun (h : (f u).node = (f v).node) ↦ by
                have hfud : (f u).inType = .dir ∧ (f u).outType = .dir := by
                  by_contra h0; exact hnb (badB_iff.mpr ⟨h ▸ hfn, h0⟩)
                exact hbc.not_break_same h (hfud.2.trans h'.1.symm)) with hinc | h1 | h2'
            · exact hbc.not_indep (indep_iff.mpr ⟨fun h ↦ (T.indepNodes_iff.mp hinc).1
                (h ▸ T.le_refl _), Or.inl hinc⟩)
            · have hfud : (f u).inType = .dir ∧ (f u).outType = .dir := by
                by_contra h0; exact hnb (badB_iff.mpr ⟨T.lt_trans h1 hfn, h0⟩)
              exact hbc.not_indep (indep_iff.mpr ⟨fun h ↦ T.lt_irrefl _ (h ▸ h1),
                Or.inr (Or.inl ⟨h1, Or.inl hfud⟩)⟩)
            · exact hbc.not_indep (indep_iff.mpr ⟨fun h ↦ T.lt_irrefl _ (h ▸ h2'),
                Or.inr (Or.inr ⟨h2', Or.inl h'⟩)⟩)
        have hfie : (f i).inType = .empty ∧ (f i).outType = .empty := by
          rcases (indep_iff.mp hi_fv).2 with hinc | ⟨hlt, _⟩ | ⟨_, hty⟩
          · exact absurd hle_fv_i (T.indepNodes_iff.mp hinc).2
          · exact absurd hlt (T.lt_asymm hlt_fv_i)
          · exact hty.elim (fun hd ↦ by
              by_cases h1 : (f v).inType = .dir
              · exact absurd (hn_fvd.resolve_left (not_not.mpr h1)) (fun h2 ↦ h2 hd.2)
              · exact absurd hd.1 h1) id
        have hne_ij : (f i).node ≠ (f j).node := fun heq ↦ by
          rcases hkj.2 with hltj | hnlj
          · exact hnot_lt (heq ▸ hltj)
          · exact hnlj (heq ▸ hle_fv_i)
        rcases node_lt_trichotomy T hne_ij with hinc | hij' | hji'
        · exact indep_iff.mpr ⟨hne_ij, Or.inl hinc⟩
        · have hlt_fvj : T.lt (f v).node (f j).node := T.lt_trans hlt_fv_i hij'
          have hfje : (f j).inType = .empty ∧ (f j).outType = .empty := by
            rcases (indep_iff.mp hj_fv).2 with hinc | ⟨hlt, _⟩ | ⟨_, hty⟩
            · exact absurd (T.le_of_lt hlt_fvj) (T.indepNodes_iff.mp hinc).2
            · exact absurd hlt (T.lt_asymm hlt_fvj)
            · exact hty.elim (fun hd ↦ by
                by_cases h1 : (f v).inType = .dir
                · exact absurd (hn_fvd.resolve_left (not_not.mpr h1)) (fun h2 ↦ h2 hd.2)
                · exact absurd hd.1 h1) id
          exact indep_iff.mpr ⟨hne_ij, Or.inr (Or.inl ⟨hij', Or.inr hfje⟩)⟩
        · exact indep_iff.mpr ⟨hne_ij, Or.inr (Or.inr ⟨hji', Or.inr hfie⟩)⟩
      · have hne_ij : (f i).node ≠ (f j).node := fun heq ↦ hle_i (heq ▸ hkj.1)
        rcases node_lt_trichotomy T hne_ij with hinc | hij' | hji'
        · exact indep_iff.mpr ⟨hne_ij, Or.inl hinc⟩
        · rcases T.comparable_of_le_of_le (T.le_of_lt hij') hkj.1 with h1 | h2
          · have hlt_in : T.lt (f i).node σ.node :=
              T.lt_of_le_of_lt h1 (badB_iff.mp hm₀'.2.2.2.2).1
            have hfid : (f i).inType = .dir ∧ (f i).outType = .dir := by
              by_contra h'; exact hbad_i (badB_iff.mpr ⟨hlt_in, h'⟩)
            exact indep_iff.mpr ⟨hne_ij, Or.inr (Or.inl ⟨hij', Or.inl hfid⟩)⟩
          · exact absurd h2 hle_i
        · exact absurd (T.le_trans hkj.1 (T.le_of_lt hji')) hle_i
    · intro m hm hmu hmk hmp1 hkeep
      have hm_p2 : m ∈ p₂ := hp_mem_p2 m hm hmu.ne' (by omega) hmp1
      have hm_fv : Indep T (f m) (f v) :=
        hsp.indep (by omega) (by rw [hπ]; exact precedes_v_right hm_p2)
      exact caseB_fu_not_badB_mid_step hnb hbc hm₀'.2.2.2.2 hy₀_fv hm_fv hkeep

end RewritingContractionCaseB2

end

end Papers.arxiv_2110_06313
