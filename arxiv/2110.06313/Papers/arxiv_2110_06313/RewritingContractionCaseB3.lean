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
# Case B (`u < k₀ < v`, `k₀ ∈ p₂`) Right Trichotomy and `¬ BadB` Subcase

This module formalizes the `BadB` breaking-pair trichotomy for `y = f v` and the
`¬ BadB T σ.node (f v)` subcase for `u < k₀ < v` with `k₀ ∈ p₂` in Case B
(`σ.inType = .empty ∧ τ.outType = .empty`) of Theorem `` of *Algebra of Data
Reconciliation* (`arXiv:2110.06313v3`) under standard Lean axioms.

## Main declarations

* `caseB_order_of_badB_not_break_right`, `caseB_badB_break_either_right`, `caseB_ukv_p2_not_badB`.

## Source correspondence

* Contraction preservation step in Theorem `` (Case B, `u < k₀ < v`,
  `k₀ ∈ p₂`, right trichotomy and `¬ BadB` subcase).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2110_06313

public section

universe u v w z

section RewritingContractionCaseB3

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

/-- If `BadB T σ.node y` holds, `τ.inType ≠ .empty`, and `τ y` does not break, then `y` must be
the parent of `σ.node` with `y.inType = .dir` and `y.outType ∈ {.empty, .file}`. -/
theorem caseB_order_of_badB_not_break_right {T : NodeStructure N}
    {σ τ y : Command N D F E} (hnode : σ.node = τ.node) (hτi : τ.inType ≠ .empty)
    (hbad : BadB T σ.node y) (hnby : ¬ BreakCond T τ y) :
    T.parent σ.node = some y.node ∧ y.inType = .dir ∧ (y.outType = .empty ∨ y.outType = .file) := by
  rcases badB_iff.mp hbad with ⟨hlt_yσ, hnyd⟩
  have hlt_yτ : T.lt y.node τ.node := hnode ▸ hlt_yσ
  have hne_τy : τ.node ≠ y.node := fun h ↦ T.lt_irrefl _ (h ▸ hlt_yτ)
  have hnind_τy : ¬ Indep T τ y := fun hind ↦ by
    rcases (indep_iff.mp hind).2 with hinc | ⟨hlt, _⟩ | ⟨_, hty⟩
    · exact (T.indepNodes_iff.mp hinc).2 (T.le_of_lt hlt_yτ)
    · exact T.lt_asymm hlt_yτ hlt
    · rcases hty with hyd | ⟨h1, _⟩
      · exact hnyd hyd
      · exact hτi h1
  have hord_τy : OrderRel T τ y := by
    by_contra hnord
    exact hnby (breakCond_iff.mpr (Or.inr ⟨hne_τy, hnord, hnind_τy⟩))
  rcases orderRel_iff.mp hord_τy with ⟨hp, _, _, hyi, hyo⟩ | ⟨hp, _⟩
  · exact ⟨hnode ▸ hp, hyi, hyo.symm⟩
  · exact absurd (T.lt_trans (T.lt_of_parent hp) hlt_yτ) (T.lt_irrefl _)

/-- Right `BadB` breaking-pair trichotomy: if `BreakCond T x y` and `BadB T σ.node y`, then
either `τ y` breaks, `x σ` breaks, or `σ.node` and `x.node` are incomparable. -/
theorem caseB_badB_break_either_right {T : NodeStructure N}
    {σ τ x y : Command N D F E} (hnode : σ.node = τ.node)
    (hσi : σ.inType = .empty) (hσo : σ.outType ≠ .empty)
    (hτi : τ.inType ≠ .empty) (hbad : BadB T σ.node y) (hbc : BreakCond T x y) :
    BreakCond T τ y ∨ BreakCond T x σ ∨ T.IndepNodes σ.node x.node := by
  by_cases hby : BreakCond T τ y
  · exact Or.inl hby
  · by_cases hbx : BreakCond T x σ
    · exact Or.inr (Or.inl hbx)
    · right; right
      have hy_up := caseB_order_of_badB_not_break_right hnode hτi hbad hby
      obtain ⟨hlt_yσ, _⟩ := badB_iff.mp hbad
      have hne_xσ : x.node ≠ σ.node := by
        intro heq
        have htp_xσ : x.outType = σ.inType := by
          by_contra hne_tp; exact hbx (breakCond_iff.mpr (Or.inl ⟨heq, hne_tp⟩))
        have hxo : x.outType = .empty := htp_xσ.trans hσi
        have hlt_yx : T.lt y.node x.node := heq ▸ hlt_yσ
        have hne_xy : x.node ≠ y.node := fun h ↦ T.lt_irrefl _ (h ▸ hlt_yx)
        apply hbc.not_indep
        cases hxi : x.inType with
        | empty =>
          exact indep_iff.mpr ⟨hne_xy, Or.inr (Or.inr ⟨hlt_yx, Or.inr ⟨hxi, hxo⟩⟩)⟩
        | file =>
          exfalso; apply hbc.not_orderRel
          exact orderRel_iff.mpr
            (Or.inl ⟨heq ▸ hy_up.1, Or.inr hxi, hxo, hy_up.2.1, hy_up.2.2.symm⟩)
        | dir =>
          exfalso; apply hbc.not_orderRel
          exact orderRel_iff.mpr
            (Or.inl ⟨heq ▸ hy_up.1, Or.inl hxi, hxo, hy_up.2.1, hy_up.2.2.symm⟩)
      have hind_or_ord : Indep T x σ ∨ OrderRel T x σ := by
        by_cases hind : Indep T x σ
        · exact Or.inl hind
        · right; by_contra hnord
          exact hbx (breakCond_iff.mpr (Or.inr ⟨hne_xσ, hnord, hind⟩))
      rcases hind_or_ord with hind_xσ | hord_xσ
      · rcases (indep_iff.mp hind_xσ).2 with hinc | ⟨hlt, hty⟩ | ⟨hlt, hty⟩
        · exact T.indepNodes_symm hinc
        · exfalso; apply hbc.not_indep
          rcases hty with hxd | ⟨_, h2⟩
          · rcases T.le_iff_eq_or_lt.mp (T.le_parent_of_lt hlt hy_up.1) with heq | hlt_xy
            · exact False.elim (hbc.not_break_same heq (hxd.2.trans hy_up.2.1.symm))
            · exact indep_iff.mpr ⟨fun h ↦ T.lt_irrefl _ (h ▸ hlt_xy),
                Or.inr (Or.inl ⟨hlt_xy, Or.inl hxd⟩)⟩
          · exact absurd h2 hσo
        · exfalso; apply hbc.not_indep
          rcases hty with ⟨h1, _⟩ | hxe
          · rw [hσi] at h1; cases h1
          · exact indep_iff.mpr ⟨fun h ↦ T.lt_irrefl _ (h ▸ T.lt_trans hlt_yσ hlt),
              Or.inr (Or.inr ⟨T.lt_trans hlt_yσ hlt, Or.inr hxe⟩)⟩
      · exfalso
        rcases orderRel_iff.mp hord_xσ with ⟨_, _, _, h1, _⟩ | ⟨hp_σ, _, hxo, _, _⟩
        · rw [hσi] at h1; cases h1
        · have heq : x.node = y.node := Option.some.inj (hp_σ.symm.trans hy_up.1)
          exact hbc.not_break_same heq (hxo.trans hy_up.2.1.symm)

private theorem caseB_pull_left_to_tau {T : NodeStructure N}
    {l : List (Command N D F E)} (σ τ fu fv : Command N D F E)
    (hbc : BreakCond T fu fv) (hind_σ : Indep T σ fv) (hind_τ : Indep T τ fv)
    {L₁ B₂ B₄ L₂ : List (Command N D F E)}
    (hsw : Relation.ReflTransGen (SwapStep T) l
      (L₁ ++ [fu] ++ B₂ ++ [σ, τ] ++ B₄ ++ [fv] ++ L₂))
    (hB₂ : ∀ y ∈ B₂, Indep T y fv)
    (hB₄ : ∀ y ∈ B₄, Indep T y fv ∨ BreakCond T y fv) :
    Wequiv T (listW l) 0 := by
  induction B₄ using List.reverseRecOn generalizing L₂ with
  | nil =>
    have h1 : Relation.ReflTransGen (SwapStep T) l
        ((L₁ ++ [fu] ++ B₂ ++ [σ]) ++ [fv, τ] ++ L₂) :=
      hsw.tail (by simpa [List.append_assoc] using
        SwapStep.swap (L₁ ++ [fu] ++ B₂ ++ [σ]) L₂ hind_τ)
    have h2 : Relation.ReflTransGen (SwapStep T) l
        ((L₁ ++ [fu]) ++ B₂ ++ [fv] ++ ([σ, τ] ++ L₂)) :=
      h1.tail (by simpa [List.append_assoc] using
        SwapStep.swap (L₁ ++ [fu] ++ B₂) (τ :: L₂) hind_σ)
    have hstep := swapStar_congr_mid (L₁ ++ [fu]) []
      (swapStar_pull_left B₂ ([σ, τ] ++ L₂) hB₂)
    exact wequiv_zero_of_swap_break (h2.trans (by simpa [List.append_assoc] using hstep))
      (p := L₁) (q := B₂ ++ [σ, τ] ++ L₂) (by simp [List.append_assoc]) hbc
  | append_singleton B₄' y ih =>
    rcases hB₄ y (by simp) with hind | hby
    · have hsw' : Relation.ReflTransGen (SwapStep T) l
          (L₁ ++ [fu] ++ B₂ ++ [σ, τ] ++ B₄' ++ [fv] ++ (y :: L₂)) :=
        hsw.tail (by simpa [List.append_assoc] using
          SwapStep.swap (L₁ ++ [fu] ++ B₂ ++ [σ, τ] ++ B₄') L₂ hind)
      exact ih hsw' (fun z hz ↦ hB₄ z (List.mem_append_left [y] hz))
    · exact wequiv_zero_of_swap_break hsw
        (p := L₁ ++ [fu] ++ B₂ ++ [σ, τ] ++ B₄') (q := L₂) (by simp [List.append_assoc]) hby

private theorem exists_min_badB_index' {T : NodeStructure N} {n : N} {f : ℕ → Command N D F E}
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

private theorem caseB_fv_not_badB_mid_step {T : NodeStructure N} {n : N}
    {fu fv y₀ y : Command N D F E}
    (hnb : ¬ BadB T n fv) (hbc : BreakCond T fu fv)
    (hy₀_bad : BadB T n y₀) (hy₀_fu : Indep T fu y₀) (hy_fu : Indep T fu y)
    (hkeep : T.le y₀.node y.node ∧ (T.lt y.node n ∨ ¬ T.le fu.node y.node)) :
    Indep T y fv ∨ BreakCond T y fv := by
  by_cases hind : Indep T y fv
  · exact Or.inl hind
  · by_cases hby : BreakCond T y fv
    · exact Or.inr hby
    · exfalso
      obtain ⟨hy₀_lt, hy₀_nd⟩ := badB_iff.mp hy₀_bad
      have hne_fu_d : ∀ z : Command N D F E,
          T.le y₀.node z.node → T.lt fu.node z.node → ¬ (fu.inType = .dir ∧ fu.outType = .dir) := by
        intro z hzy hfz hfd
        rcases T.comparable_of_le_of_le hzy (T.le_of_lt hfz) with hyf | hfy
        · rcases T.le_iff_eq_or_lt.mp hyf with heq | hlt
          · exact hy₀_fu.ne_node heq.symm
          · rcases (indep_iff.mp hy₀_fu).2 with hinc | ⟨hlt', _⟩ | ⟨_, hty⟩
            · exact (T.indepNodes_iff.mp hinc).2 (T.le_of_lt hlt)
            · exact T.lt_asymm hlt hlt'
            · rcases hty with h | hue
              · exact hy₀_nd h
              · rw [hue.1] at hfd; cases hfd.1
        · have hfn : T.lt fu.node n := T.lt_of_le_of_lt hfy hy₀_lt
          rcases node_lt_trichotomy T (fun (h : fu.node = fv.node) ↦ by
              have : T.lt fv.node n := h ▸ hfn
              have hfvd : fv.inType = .dir ∧ fv.outType = .dir := by
                by_contra h'; exact hnb (badB_iff.mpr ⟨this, h'⟩)
              exact hbc.not_break_same h (hfd.2.trans hfvd.1.symm)) with hinc | h1 | h2
          · exact hbc.not_indep (indep_iff.mpr ⟨fun h ↦ (T.indepNodes_iff.mp hinc).1
              (h ▸ T.le_refl _), Or.inl hinc⟩)
          · exact hbc.not_indep (indep_iff.mpr ⟨fun h ↦ T.lt_irrefl _ (h ▸ h1),
              Or.inr (Or.inl ⟨h1, Or.inl hfd⟩)⟩)
          · have : T.lt fv.node n := T.lt_trans h2 hfn
            have hfvd : fv.inType = .dir ∧ fv.outType = .dir := by
              by_contra h'; exact hnb (badB_iff.mpr ⟨this, h'⟩)
            exact hbc.not_indep (indep_iff.mpr ⟨fun h ↦ T.lt_irrefl _ (h ▸ h2),
              Or.inr (Or.inr ⟨h2, Or.inl hfvd⟩)⟩)
      by_cases hle_fuy : T.le fu.node y.node
      · have hlt_fuy : T.lt fu.node y.node :=
          (T.le_iff_eq_or_lt.mp hle_fuy).resolve_left hy_fu.ne_node
        have hlt_yn : T.lt y.node n := hkeep.2.resolve_right (fun hn ↦ hn hle_fuy)
        have hye : y.inType = .empty ∧ y.outType = .empty := by
          rcases (indep_iff.mp hy_fu).2 with hinc | ⟨_, hty⟩ | ⟨hlt, _⟩
          · exact absurd hle_fuy (T.indepNodes_iff.mp hinc).1
          · exact hty.elim (fun h ↦ absurd h (hne_fu_d y hkeep.1 hlt_fuy)) id
          · exact absurd hlt (T.lt_asymm hlt_fuy)
        by_cases heq_yfv : y.node = fv.node
        · have hlt_fvn : T.lt fv.node n := heq_yfv ▸ hlt_yn
          have hfvd : fv.inType = .dir ∧ fv.outType = .dir := by
            by_contra h'; exact hnb (badB_iff.mpr ⟨hlt_fvn, h'⟩)
          exact hby (breakCond_iff.mpr (Or.inl ⟨heq_yfv, fun h ↦ by
            rw [hye.2, hfvd.1] at h; cases h⟩))
        · rcases node_lt_trichotomy T heq_yfv with hinc | h1 | h2
          · exact hind (indep_iff.mpr ⟨heq_yfv, Or.inl hinc⟩)
          · have hord : OrderRel T y fv := by
              by_contra hn; exact hby (breakCond_iff.mpr (Or.inr ⟨heq_yfv, hn, hind⟩))
            rcases orderRel_iff.mp hord with ⟨hp, _⟩ | ⟨_, _, h2, _⟩
            · exact T.lt_asymm h1 (T.lt_of_parent hp)
            · rw [hye.2] at h2; cases h2
          · have hlt_fvn : T.lt fv.node n := T.lt_trans h2 hlt_yn
            have hfvd : fv.inType = .dir ∧ fv.outType = .dir := by
              by_contra h'; exact hnb (badB_iff.mpr ⟨hlt_fvn, h'⟩)
            exact hind (indep_iff.mpr ⟨heq_yfv, Or.inr (Or.inr ⟨h2, Or.inl hfvd⟩)⟩)
      · have hn_fuy₀ : ¬ T.lt fu.node y₀.node := fun h ↦
          hle_fuy (T.le_trans (T.le_of_lt h) hkeep.1)
        rcases node_lt_trichotomy T hy₀_fu.ne_node.symm with hinc_y₀ | hlt_y₀fu | hlt_fuy₀
        · have hinc_y : T.IndepNodes y.node fu.node := T.indepNodes_iff.mpr ⟨fun hyf ↦
            (T.indepNodes_iff.mp hinc_y₀).1 (T.le_trans hkeep.1 hyf), hle_fuy⟩
          by_cases heq_yfv : y.node = fv.node
          · have hinc_fu : T.IndepNodes fu.node fv.node :=
              heq_yfv ▸ T.indepNodes_symm hinc_y
            exact hbc.not_indep (indep_iff.mpr ⟨fun h ↦ (T.indepNodes_iff.mp hinc_fu).1
              (h ▸ T.le_refl _), Or.inl hinc_fu⟩)
          · have hord : OrderRel T y fv := by
              by_contra hn; exact hby (breakCond_iff.mpr (Or.inr ⟨heq_yfv, hn, hind⟩))
            rcases orderRel_iff.mp hord with ⟨hp, _, _, _, hfv_o⟩ | ⟨hp, _⟩
            · have hlt_fvy : T.lt fv.node y.node := T.lt_of_parent hp
              have hle_fu_fv : ¬ T.le fu.node fv.node := fun h ↦
                (T.indepNodes_iff.mp hinc_y).2 (T.le_trans h (T.le_of_lt hlt_fvy))
              have hle_fv_fu : ¬ T.le fv.node fu.node := fun hle ↦ by
                rcases T.comparable_of_le_of_le (T.le_of_lt hlt_fvy) hkeep.1 with hfvy₀ | hy₀fv
                · have hfn : T.lt fv.node n := T.lt_of_le_of_lt hfvy₀ hy₀_lt
                  exact hnb (badB_iff.mpr ⟨hfn, fun hd ↦ by
                    rcases hfv_o with h | h <;> rw [h] at hd <;> cases hd.2⟩)
                · exact (T.indepNodes_iff.mp hinc_y₀).1 (T.le_trans hy₀fv hle)
              exact hbc.not_indep (indep_iff.mpr ⟨fun h ↦ hle_fv_fu (h ▸ T.le_refl _),
                Or.inl (T.indepNodes_iff.mpr ⟨hle_fu_fv, hle_fv_fu⟩)⟩)
            · have hlt_yfv : T.lt y.node fv.node := T.lt_of_parent hp
              have hle_fv_fu : ¬ T.le fv.node fu.node := fun h ↦
                (T.indepNodes_iff.mp hinc_y).1 (T.le_trans (T.le_of_lt hlt_yfv) h)
              have hle_fu_fv : ¬ T.le fu.node fv.node := fun h ↦ by
                rcases T.comparable_of_le_of_le (T.le_of_lt hlt_yfv) h with h' | h'
                · exact (T.indepNodes_iff.mp hinc_y).1 h'
                · exact (T.indepNodes_iff.mp hinc_y).2 h'
              exact hbc.not_indep (indep_iff.mpr ⟨fun h ↦ hle_fv_fu (h ▸ T.le_refl _),
                Or.inl (T.indepNodes_iff.mpr ⟨hle_fu_fv, hle_fv_fu⟩)⟩)
        · have hfue : fu.inType = .empty ∧ fu.outType = .empty := by
            rcases (indep_iff.mp hy₀_fu).2 with hinc | ⟨hlt', _⟩ | ⟨_, hty⟩
            · exact absurd (T.le_of_lt hlt_y₀fu) (T.indepNodes_iff.mp hinc).2
            · exact absurd hlt_y₀fu (T.lt_asymm hlt')
            · exact hty.elim (fun h ↦ absurd h hy₀_nd) id
          by_cases heq_yfv : y.node = fv.node
          · rcases (indep_iff.mp hy_fu).2 with hinc | ⟨hlt, _⟩ | ⟨hlt, _⟩
            · have hinc' : T.IndepNodes fu.node fv.node := heq_yfv ▸ hinc
              exact hbc.not_indep (indep_iff.mpr ⟨fun h ↦ (T.indepNodes_iff.mp hinc').1
                (h ▸ T.le_refl _), Or.inl hinc'⟩)
            · exact hle_fuy (T.le_of_lt hlt)
            · exact hbc.not_indep (indep_iff.mpr ⟨fun h ↦ T.lt_irrefl _ (h ▸ heq_yfv ▸ hlt),
                Or.inr (Or.inr ⟨heq_yfv ▸ hlt, Or.inr hfue⟩)⟩)
          · have hord : OrderRel T y fv := by
              by_contra hn; exact hby (breakCond_iff.mpr (Or.inr ⟨heq_yfv, hn, hind⟩))
            rcases orderRel_iff.mp hord with ⟨hp, _⟩ | ⟨hp, _, _, hfv_i, _⟩
            · have hlt_fvy : T.lt fv.node y.node := T.lt_of_parent hp
              rcases (indep_iff.mp hy_fu).2 with hinc | ⟨hlt_fuy, _⟩ | ⟨hlt_yfu, _⟩
              · have hle_fu_fv : ¬ T.le fu.node fv.node := fun h ↦
                  (T.indepNodes_iff.mp hinc).1 (T.le_trans h (T.le_of_lt hlt_fvy))
                have hle_fv_fu : ¬ T.le fv.node fu.node := fun h ↦ by
                  rcases T.le_iff_eq_or_lt.mp h with heq | hlt
                  · exact hle_fu_fv (heq ▸ T.le_refl _)
                  · exact hbc.not_indep (indep_iff.mpr ⟨fun h0 ↦ T.lt_irrefl _ (h0 ▸ hlt),
                      Or.inr (Or.inr ⟨hlt, Or.inr hfue⟩)⟩)
                exact hbc.not_indep (indep_iff.mpr ⟨fun h ↦ hle_fv_fu (h ▸ T.le_refl _),
                  Or.inl (T.indepNodes_iff.mpr ⟨hle_fu_fv, hle_fv_fu⟩)⟩)
              · exact hle_fuy (T.le_of_lt hlt_fuy)
              · exact hbc.not_indep (indep_iff.mpr ⟨fun h ↦ T.lt_irrefl _
                  (h ▸ T.lt_trans hlt_fvy hlt_yfu),
                  Or.inr (Or.inr ⟨T.lt_trans hlt_fvy hlt_yfu, Or.inr hfue⟩)⟩)
            · have hlt_yfv : T.lt y.node fv.node := T.lt_of_parent hp
              rcases (indep_iff.mp hy_fu).2 with hinc | ⟨hlt_fuy, _⟩ | ⟨hlt_yfu, _⟩
              · have hle_fv_fu : ¬ T.le fv.node fu.node := fun h ↦
                  (T.indepNodes_iff.mp hinc).2 (T.le_trans (T.le_of_lt hlt_yfv) h)
                have hle_fu_fv : ¬ T.le fu.node fv.node := fun h ↦ by
                  rcases T.comparable_of_le_of_le (T.le_of_lt hlt_yfv) h with h' | h'
                  · exact (T.indepNodes_iff.mp hinc).2 h'
                  · exact (T.indepNodes_iff.mp hinc).1 h'
                exact hbc.not_indep (indep_iff.mpr ⟨fun h ↦ hle_fv_fu (h ▸ T.le_refl _),
                  Or.inl (T.indepNodes_iff.mpr ⟨hle_fu_fv, hle_fv_fu⟩)⟩)
              · exact hle_fuy (T.le_of_lt hlt_fuy)
              · by_cases hle_fv_fu : T.lt fv.node fu.node
                · exact hbc.not_indep (indep_iff.mpr ⟨fun h ↦ T.lt_irrefl _ (h ▸ hle_fv_fu),
                    Or.inr (Or.inr ⟨hle_fv_fu, Or.inr hfue⟩)⟩)
                · by_cases hle_fu_fv : T.le fu.node fv.node
                  · rcases T.le_iff_eq_or_lt.mp hle_fu_fv with heq | hlt_fu_fv
                    · exact hbc.not_break_same heq (hfue.2.trans hfv_i.symm)
                    · exact T.lt_irrefl _
                        (T.lt_of_lt_of_le hlt_yfu (T.le_parent_of_lt hlt_fu_fv hp))
                  · have hinc_fu : T.IndepNodes fu.node fv.node := T.indepNodes_iff.mpr
                      ⟨hle_fu_fv, fun h ↦ (T.le_iff_eq_or_lt.mp h).elim
                        (fun h' ↦ hle_fu_fv (h' ▸ T.le_refl _)) hle_fv_fu⟩
                    exact hbc.not_indep (indep_iff.mpr ⟨fun h ↦ (T.indepNodes_iff.mp hinc_fu).1
                      (h ▸ T.le_refl _), Or.inl hinc_fu⟩)
        · exact absurd hlt_fuy₀ hn_fuy₀

/-- Case B (`u < k₀ < v`, `k₀ ∈ p₂`), `¬ BadB T σ.node (f v)` subcase: if `f u` and `f v` break
and `f v` is not a Case B obstruction for `σ.node`, then `pre ++ [σ, τ] ++ post ≡ʷ 0`. -/
theorem caseB_ukv_p2_not_badB {T : NodeStructure N}
    (pre post : List (Command N D F E)) (σ τ : Command N D F E) {π p₁ p₂ : List ℕ} {u v : ℕ}
    (hnode : σ.node = τ.node) (hσi : σ.inType = .empty)
    (hsp : SwapPerm T
      (fun i ↦ (pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD i σ)
      (List.range (pre.length + 1 + post.length)) π)
    (hπ : π = p₁ ++ [u, v] ++ p₂) (huk : u < pre.length) (hkv : pre.length < v)
    (hv_len : v < pre.length + 1 + post.length) (hk₀_p2 : pre.length ∈ p₂)
    (hbc : BreakCond T
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD u σ)
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD v σ))
    (hnb : ¬ BadB T σ.node
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD v σ)) :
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
  have hp_mem_p1 : ∀ m ∈ s, m ≠ u → m ≠ v → m ∉ p₂ → m ∈ p₁ := by
    intro m hm hmu hmv hmp2
    rcases mem_pair_split (hπ ▸ hsp.perm.mem_iff.mpr hm) hmu hmv with h | h
    · exact h
    · exact absurd h hmp2
  have hu_np1 : u ∉ p₁ := fun hmem ↦ by
    have hnd' := hnd
    rw [List.nodup_append, List.nodup_append] at hnd'
    exact hnd'.1.2.2 u hmem u (by simp) rfl
  have hv_np1 : v ∉ p₁ := fun hmem ↦ by
    have hnd' := hnd
    rw [List.nodup_append, List.nodup_append] at hnd'
    exact hnd'.1.2.2 v hmem v (by simp) rfl
  have hu_np2 : u ∉ p₂ := fun hmem ↦ by
    have hnd' := hnd
    rw [List.nodup_append] at hnd'
    exact hnd'.2.2 u (by simp) u hmem rfl
  have hv_np2 : v ∉ p₂ := fun hmem ↦ by
    have hnd' := hnd
    rw [List.nodup_append] at hnd'
    exact hnd'.2.2 v (by simp) v hmem rfl
  have hk₀_np1 : k₀ ∉ p₁ := fun hmem ↦ by
    have hnd' := hnd
    rw [List.nodup_append] at hnd'
    exact hnd'.2.2 k₀ (List.mem_append_left [u, v] hmem) k₀ hk₀_p2 rfl
  have hind_ωv : Indep T ω (f v) := by
    have h : Indep T (f k₀) (f v) := by
      dsimp [f, k₀, ω]; exact hsp.indep hkv (by rw [hπ]; exact precedes_v_right hk₀_p2)
    rwa [hf_k0] at h
  obtain ⟨hind_σv, hind_τv⟩ := caseB_indep_of_not_badB hnode hσi hind_ωv hnb
  let badList : List ℕ := s.filter fun m ↦ decide (k₀ < m ∧ m < v ∧ m ∈ p₁ ∧ BadB T σ.node (f m))
  have hrun : ∀ (Keep : ℕ → Prop) [DecidablePred Keep],
      (∀ m ∈ s, k₀ < m → m < v → m ∈ p₁ → BadB T σ.node (f m) → Keep m) →
      (∀ i ∈ s, ∀ j ∈ s, i < j → k₀ < i → j < v → i ∈ p₁ → j ∈ p₁ →
        Keep i → ¬ Keep j → Indep T (f i) (f j)) →
      (∀ m ∈ s, k₀ < m → m < v → m ∈ p₁ → Keep m →
        Indep T (f m) (f v) ∨ BreakCond T (f m) (f v)) →
      Wequiv T (listW (pre ++ [σ, τ] ++ post)) 0 := by
    intro Keep _ hkeep_bad hkeep_indep hkeep_pull
    let bucket : ℕ → ℕ := fun m ↦
      if m < u then 0
      else if m = u then 1
      else if m = k₀ then 3
      else if m = v then 5
      else if m < k₀ then if m ∈ p₂ then 2 else 0
      else if m < v then if m ∈ p₂ then 6 else if Keep m then 4 else 0
      else 6
    have hb_lt : ∀ m ∈ s, bucket m < 7 := fun m _ ↦ by
      dsimp [bucket]; repeat' split_ifs <;> omega
    have hp2_bucket : ∀ m ∈ p₂,
        bucket m = if m < u then 0 else if m < k₀ then 2 else if m = k₀ then 3 else 6 := by
      intro m hm
      have hmu : m ≠ u := fun h ↦ hu_np2 (h ▸ hm)
      have hmv : m ≠ v := fun h ↦ hv_np2 (h ▸ hm)
      dsimp [bucket]
      by_cases h1 : m < u
      · rw [ite_of_pos h1, ite_of_pos h1]
      · rw [ite_of_neg h1, ite_of_neg hmu, ite_of_neg h1]
        by_cases h3 : m = k₀
        · rw [ite_of_pos h3, ite_of_neg (by omega), ite_of_pos h3]
        · rw [ite_of_neg h3, ite_of_neg hmv, ite_of_neg h3]
          by_cases h5 : m < k₀
          · rw [ite_of_pos h5, ite_of_pos hm, ite_of_pos h5]
          · rw [ite_of_neg h5, ite_of_neg h5]
            by_cases h8 : m < v
            · rw [ite_of_pos h8, ite_of_pos hm]
            · rw [ite_of_neg h8]
    have hbucket : ∀ i ∈ s, ∀ j ∈ s, i < j → Precedes π i j → bucket j < bucket i →
        Indep T (f i) (f j) := by
      intro i hi j hj hij hp_ij hbj
      have hj_np2 : j ∉ p₂ := fun hjp2 ↦ by
        rw [hp2_bucket j hjp2] at hbj
        by_cases hj1 : j < u
        · have : bucket i = 0 := by dsimp [bucket]; rw [ite_of_pos (lt_trans hij hj1)]
          rw [ite_of_pos hj1] at hbj; omega
        · rw [ite_of_neg hj1] at hbj
          by_cases hj2 : j < k₀
          · have hbi_le2 : bucket i ≤ 2 := by
              have hik : i < k₀ := lt_trans hij hj2
              dsimp [bucket]; by_cases h1 : i < u
              · rw [ite_of_pos h1]; decide
              · rw [ite_of_neg h1]; by_cases h2 : i = u
                · rw [ite_of_pos h2]; decide
                · rw [ite_of_neg h2, ite_of_neg hik.ne, ite_of_neg (by omega), ite_of_pos hik]
                  split_ifs <;> decide
            rw [ite_of_pos hj2] at hbj; omega
          · rw [ite_of_neg hj2] at hbj
            by_cases hj3 : j = k₀
            · have hbi_le2 : bucket i ≤ 2 := by
                have hik : i < k₀ := hj3 ▸ hij
                dsimp [bucket]; by_cases h1 : i < u
                · rw [ite_of_pos h1]; decide
                · rw [ite_of_neg h1]; by_cases h2 : i = u
                  · rw [ite_of_pos h2]; decide
                  · rw [ite_of_neg h2, ite_of_neg hik.ne, ite_of_neg (by omega), ite_of_pos hik]
                    split_ifs <;> decide
              rw [ite_of_pos hj3] at hbj; omega
            · rw [ite_of_neg hj3] at hbj; have := hb_lt i hi; omega
      have hju_ne : j ≠ u := fun heq ↦ by
        subst j; have : bucket i = 0 := by dsimp [bucket]; rw [ite_of_pos hij]
        have : bucket u = 1 := by dsimp [bucket]; rw [ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl]
        omega
      have hjv_ne : j ≠ v := fun heq ↦ by
        subst j
        have hbv : bucket v = 5 := by
          dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hju_ne, ite_of_neg hkv.ne',
            ite_of_pos rfl]
        have hbi6 : bucket i = 6 := by have := hb_lt i hi; omega
        have hip2 : i ∈ p₂ := by
          by_contra hni
          have : bucket i ≤ 5 := by
            dsimp [bucket]
            by_cases h1 : i < u
            · rw [ite_of_pos h1]; decide
            · rw [ite_of_neg h1]; by_cases h2 : i = u
              · rw [ite_of_pos h2]; decide
              · rw [ite_of_neg h2]; by_cases h3 : i = k₀
                · rw [ite_of_pos h3]; decide
                · rw [ite_of_neg h3, ite_of_neg hij.ne]; by_cases h5 : i < k₀
                  · rw [ite_of_pos h5]; split_ifs; decide
                  · rw [ite_of_neg h5, ite_of_pos hij, ite_of_neg hni]; split_ifs <;> decide
          omega
        exact Precedes.asymm_of_nodup hnd (hπ ▸ hp_ij) (precedes_v_right hip2)
      have hjp1 : j ∈ p₁ := hp_mem_p1 j hj hju_ne hjv_ne hj_np2
      have hip1 : i ∈ p₁ := precedes_asymm_of_mem_pair hnd (hπ ▸ hp_ij) hjp1
      have hjp2_not : j ∉ p₂ := hj_np2
      have hip2_not : i ∉ p₂ := fun him ↦ by
        have hnd' := hnd; rw [List.nodup_append] at hnd'
        exact hnd'.2.2 i (List.mem_append_left [u, v] hip1) i him rfl
      have hp1_val : ∀ m, m ∈ p₁ → m ∉ p₂ →
          bucket m = if m < k₀ then 0 else if m < v then if Keep m then 4 else 0 else 6 := by
        intro m hm1 hm2
        have hmu : m ≠ u := fun h ↦ hu_np1 (h ▸ hm1)
        have hmv : m ≠ v := fun h ↦ hv_np1 (h ▸ hm1)
        have hmk : m ≠ k₀ := fun h ↦ hk₀_np1 (h ▸ hm1)
        dsimp [bucket]
        by_cases h1 : m < u
        · rw [ite_of_pos h1, ite_of_pos (lt_trans h1 huk)]
        · rw [ite_of_neg h1, ite_of_neg hmu, ite_of_neg hmk, ite_of_neg hmv]
          by_cases h5 : m < k₀
          · rw [ite_of_pos h5, ite_of_neg hm2, ite_of_pos h5]
          · rw [ite_of_neg h5, ite_of_neg h5]
            by_cases h8 : m < v
            · rw [ite_of_pos h8, ite_of_neg hm2, ite_of_pos h8]
            · rw [ite_of_neg h8, ite_of_neg h8]
      rw [hp1_val i hip1 hip2_not, hp1_val j hjp1 hjp2_not] at hbj
      have hjk_gt : k₀ < j := by
        by_contra hnl
        have hj_lt : j < k₀ := lt_of_le_of_ne (Nat.not_lt.mp hnl) (fun h ↦ hk₀_np1 (h ▸ hjp1))
        rw [ite_of_pos hj_lt, ite_of_pos (lt_trans hij hj_lt)] at hbj; omega
      have hjv_lt : j < v := by
        by_contra hnv
        rw [ite_of_neg (Nat.not_lt.mpr hjk_gt.le), ite_of_neg hnv] at hbj
        split_ifs at hbj <;> omega
      have hik_gt : k₀ < i := by
        by_contra hnl
        have hi_le : i < k₀ := lt_of_le_of_ne (Nat.not_lt.mp hnl) (fun h ↦ hk₀_np1 (h ▸ hip1))
        rw [ite_of_pos hi_le, ite_of_neg (Nat.not_lt.mpr hjk_gt.le), ite_of_pos hjv_lt] at hbj
        split_ifs at hbj <;> omega
      have hiv_lt : i < v := lt_trans hij hjv_lt
      rw [ite_of_neg (Nat.not_lt.mpr hik_gt.le), ite_of_pos hiv_lt,
        ite_of_neg (Nat.not_lt.mpr hjk_gt.le), ite_of_pos hjv_lt] at hbj
      have hki : Keep i := by by_contra hni; rw [ite_of_neg hni] at hbj; split_ifs at hbj <;> omega
      have hkj : ¬ Keep j := fun hkj ↦ by rw [ite_of_pos hki, ite_of_pos hkj] at hbj; omega
      exact hkeep_indep i hi j hj hij hik_gt hjv_lt hip1 hjp1 hki hkj
    have hk₀_cross : ∀ m ∈ s, m ≠ k₀ →
        (m < k₀ ∧ bucket k₀ ≤ bucket m ∨ k₀ < m ∧ bucket m ≤ bucket k₀) →
        Indep T σ (f m) ∧ Indep T τ (f m) := by
      intro m hm hne hcross
      have hk3 : bucket k₀ = 3 := by
        dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg huk.ne', ite_of_pos rfl]
      rw [hk3] at hcross
      rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hbm_le2 : bucket m ≤ 2 := by
          dsimp [bucket]; by_cases h1' : m < u
          · rw [ite_of_pos h1']; decide
          · rw [ite_of_neg h1']; by_cases h2' : m = u
            · rw [ite_of_pos h2']; decide
            · rw [ite_of_neg h2', ite_of_neg hne, ite_of_neg (by omega), ite_of_pos h1]
              split_ifs <;> decide
        omega
      · have hmv : m < v := by
          by_contra hnl; dsimp [bucket] at h2
          rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg hne] at h2
          by_cases h4 : m = v
          · rw [ite_of_pos h4] at h2; omega
          · rw [ite_of_neg h4, ite_of_neg (Nat.not_lt.mpr h1.le), ite_of_neg hnl] at h2; omega
        have hmp2 : m ∉ p₂ := fun hm2 ↦ by
          have : bucket m = 6 := by
            dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg hne,
              ite_of_neg hmv.ne, ite_of_neg (Nat.not_lt.mpr h1.le), ite_of_pos hmv,
              ite_of_pos hm2]
          omega
        have hmp1 : m ∈ p₁ := hp_mem_p1 m hm (by omega) hmv.ne hmp2
        have hnkeep : ¬ Keep m := fun hk ↦ by
          have : bucket m = 4 := by
            dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg hne,
              ite_of_neg hmv.ne, ite_of_neg (Nat.not_lt.mpr h1.le), ite_of_pos hmv,
              ite_of_neg hmp2, ite_of_pos hk]
          omega
        have hind_ωm : Indep T ω (f m) := by
          have h : Indep T (f k₀) (f m) := by
            dsimp [f, k₀]; exact hsp.indep h1 (by rw [hπ]; exact precedes_left_right hmp1 hk₀_p2)
          rwa [hf_k0] at h
        exact caseB_indep_of_not_badB hnode hσi hind_ωm
          fun hbad ↦ hnkeep (hkeep_bad m hm h1 hmv hmp1 hbad)
    have hsw := swapStar_bucket_expand pre post σ τ hsp 7 bucket hb_lt hbucket hk₀_cross
    have hfu : s.filter (fun i ↦ decide (bucket i = 1)) = [u] :=
      filter_range_singleton_prop (by omega) fun m _ ↦ by
        dsimp [bucket]; by_cases h1 : m < u
        · rw [ite_of_pos h1]; exact ⟨fun h ↦ (by cases h), fun h ↦ by omega⟩
        · rw [ite_of_neg h1]; by_cases h2 : m = u
          · rw [ite_of_pos h2]; exact ⟨fun _ ↦ h2, fun _ ↦ rfl⟩
          · rw [ite_of_neg h2]; split_ifs <;> exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h h2⟩
    have hfk : s.filter (fun i ↦ decide (bucket i = 3)) = [k₀] :=
      filter_range_singleton_prop (by omega) fun m _ ↦ by
        dsimp [bucket]; by_cases h1 : m < u
        · rw [ite_of_pos h1]; exact ⟨fun h ↦ (by cases h), fun h ↦ by omega⟩
        · rw [ite_of_neg h1]; by_cases h2 : m = u
          · rw [ite_of_pos h2]; exact ⟨fun h ↦ (by cases h), fun h ↦ by omega⟩
          · rw [ite_of_neg h2]; by_cases h3 : m = k₀
            · rw [ite_of_pos h3]; exact ⟨fun _ ↦ h3, fun _ ↦ rfl⟩
            · rw [ite_of_neg h3]; split_ifs <;> exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h h3⟩
    have hfv : s.filter (fun i ↦ decide (bucket i = 5)) = [v] :=
      filter_range_singleton_prop hv_len fun m _ ↦ by
        dsimp [bucket]; by_cases h1 : m < u
        · rw [ite_of_pos h1]; exact ⟨fun h ↦ (by cases h), fun h ↦ by omega⟩
        · rw [ite_of_neg h1]; by_cases h2 : m = u
          · rw [ite_of_pos h2]; exact ⟨fun h ↦ (by cases h), fun h ↦ by omega⟩
          · rw [ite_of_neg h2]; by_cases h3 : m = k₀
            · rw [ite_of_pos h3]; exact ⟨fun h ↦ (by cases h), fun h ↦ by omega⟩
            · rw [ite_of_neg h3]; by_cases h4 : m = v
              · rw [ite_of_pos h4]; exact ⟨fun _ ↦ h4, fun _ ↦ rfl⟩
              · rw [ite_of_neg h4]; split_ifs <;> exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h h4⟩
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
        Indep T y (f v) := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      obtain ⟨m, hm, hzm⟩ := List.mem_flatMap.mp hz
      obtain ⟨_, hmb⟩ : m ∈ s ∧ bucket m = 2 := by simpa using hm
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
              · rw [ite_of_neg h4, ite_of_neg hnl] at hmb; split_ifs at hmb <;> omega
      have hmu : u < m := by
        by_contra hle; rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hle) with h1 | heq
        · have : bucket m = 0 := by dsimp [bucket]; rw [ite_of_pos h1]
          omega
        · subst heq; dsimp [bucket] at hmb
          rw [ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl] at hmb; omega
      have hmp2 : m ∈ p₂ := by
        by_contra hnp2; dsimp [bucket] at hmb
        rw [ite_of_neg (by omega), ite_of_neg hmu.ne', ite_of_neg hmk.ne,
          ite_of_neg (by omega), ite_of_pos hmk, ite_of_neg hnp2] at hmb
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
      exact hsp.indep (by omega) (by rw [hπ]; exact precedes_v_right hmp2)
    have hB₄ : ∀ y ∈ ((s.filter (fun i ↦ decide (bucket i = 4))).flatMap ins).map g,
        Indep T y (f v) ∨ BreakCond T y (f v) := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      obtain ⟨m, hm, hzm⟩ := List.mem_flatMap.mp hz
      obtain ⟨hms, hmb⟩ : m ∈ s ∧ bucket m = 4 := by simpa using hm
      have hkm : k₀ < m := by
        by_contra hnl; dsimp [bucket] at hmb
        rcases lt_or_eq_of_le (Nat.not_lt.mp hnl) with hlt | rfl
        · have hne4 : bucket m ≠ 4 := by
            dsimp [bucket]; by_cases h1 : m < u
            · rw [ite_of_pos h1]; decide
            · rw [ite_of_neg h1]; by_cases h2 : m = u
              · rw [ite_of_pos h2]; decide
              · rw [ite_of_neg h2, ite_of_neg hlt.ne, ite_of_neg (by omega), ite_of_pos hlt]
                split_ifs <;> decide
          exact hne4 hmb
        · rw [ite_of_neg (by omega), ite_of_neg huk.ne', ite_of_pos rfl] at hmb; omega
      have hmv : m < v := by
        by_contra hnl; dsimp [bucket] at hmb
        rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg hkm.ne'] at hmb
        by_cases h4 : m = v
        · rw [ite_of_pos h4] at hmb; omega
        · rw [ite_of_neg h4, ite_of_neg (Nat.not_lt.mpr hkm.le), ite_of_neg hnl] at hmb; omega
      have hmp2 : m ∉ p₂ := fun hm2 ↦ by
        dsimp [bucket] at hmb
        rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg hkm.ne',
          ite_of_neg hmv.ne, ite_of_neg (Nat.not_lt.mpr hkm.le), ite_of_pos hmv,
          ite_of_pos hm2] at hmb
        omega
      have hmp1 : m ∈ p₁ := hp_mem_p1 m hms (by omega) hmv.ne hmp2
      have hk_m : Keep m := by
        by_contra hnk; dsimp [bucket] at hmb
        rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg hkm.ne',
          ite_of_neg hmv.ne, ite_of_neg (Nat.not_lt.mpr hkm.le), ite_of_pos hmv,
          ite_of_neg hmp2, ite_of_neg hnk] at hmb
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
      exact hkeep_pull m hms hkm hmv hmp1 hk_m
    exact caseB_pull_left_to_tau σ τ (f u) (f v) hbc hind_σv hind_τv
      (by simpa [List.append_assoc] using hsw) hB₂ hB₄
  by_cases hbl : badList = []
  · refine hrun (fun _ ↦ False) (fun m hm hkm hmv hmp1 hbad ↦ ?_)
      (fun _ _ _ _ _ _ _ _ _ hk _ ↦ False.elim hk) (fun _ _ _ _ _ hk ↦ False.elim hk)
    have hmem : m ∈ badList :=
      List.mem_filter.mpr ⟨hm, decide_eq_true ⟨hkm, hmv, hmp1, hbad⟩⟩
    rw [hbl] at hmem; simp at hmem
  · obtain ⟨m₀, hm₀, hmin⟩ := exists_min_badB_index' badList hbl fun m hm ↦ by
      have hm' : m ∈ s ∧ k₀ < m ∧ m < v ∧ m ∈ p₁ ∧ BadB T σ.node (f m) := by
        simp only [badList, List.mem_filter, decide_eq_true_eq] at hm
        exact hm
      exact (badB_iff.mp hm'.2.2.2.2).1
    have hm₀' : m₀ ∈ s ∧ k₀ < m₀ ∧ m₀ < v ∧ m₀ ∈ p₁ ∧ BadB T σ.node (f m₀) := by
      simp only [badList, List.mem_filter, decide_eq_true_eq] at hm₀
      exact hm₀
    have hy₀_fu : Indep T (f u) (f m₀) :=
      hsp.indep (by omega) (by rw [hπ]; exact precedes_left_u hm₀'.2.2.2.1)
    let Keep : ℕ → Prop := fun m ↦
      T.le (f m₀).node (f m).node ∧ (T.lt (f m).node σ.node ∨ ¬ T.le (f u).node (f m).node)
    refine hrun Keep ?_ ?_ ?_
    · intro m hm hkm hmv hmp1 hbad
      have hm_bad : m ∈ badList :=
        List.mem_filter.mpr ⟨hm, decide_eq_true ⟨hkm, hmv, hmp1, hbad⟩⟩
      exact ⟨hmin m hm_bad, Or.inl (badB_iff.mp hbad).1⟩
    · intro i hi j hj hij hki hjv hip1 hjp1 hki_k hnj_k
      have hbad_j : ¬ BadB T σ.node (f j) := fun hbad ↦
        hnj_k ⟨hmin j (List.mem_filter.mpr ⟨hj, decide_eq_true ⟨by omega, hjv, hjp1, hbad⟩⟩),
          Or.inl (badB_iff.mp hbad).1⟩
      have hi_fu : Indep T (f u) (f i) :=
        hsp.indep (by omega) (by rw [hπ]; exact precedes_left_u hip1)
      have hj_fu : Indep T (f u) (f j) :=
        hsp.indep (by omega) (by rw [hπ]; exact precedes_left_u hjp1)
      by_cases hle_j : T.le (f m₀).node (f j).node
      · have hnot_lt : ¬ T.lt (f j).node σ.node := fun hlt ↦ hnj_k ⟨hle_j, Or.inl hlt⟩
        have hle_fu_j : T.le (f u).node (f j).node := by
          by_contra hnl; exact hnj_k ⟨hle_j, Or.inr hnl⟩
        have hlt_fu_j : T.lt (f u).node (f j).node :=
          (T.le_iff_eq_or_lt.mp hle_fu_j).resolve_left hj_fu.ne_node
        have hn_fud : ¬ (f u).inType = .dir ∨ ¬ (f u).outType = .dir := by
          by_contra h'; push Not at h'
          rcases T.comparable_of_le_of_le hle_j (T.le_of_lt hlt_fu_j) with h1 | h2
          · rcases T.le_iff_eq_or_lt.mp h1 with heq | hlt
            · exact hy₀_fu.ne_node heq.symm
            · rcases (indep_iff.mp hy₀_fu).2 with hinc | ⟨hlt', _⟩ | ⟨_, hty⟩
              · exact (T.indepNodes_iff.mp hinc).2 (T.le_of_lt hlt)
              · exact T.lt_asymm hlt hlt'
              · rcases hty with h | hue
                · exact (badB_iff.mp hm₀'.2.2.2.2).2 h
                · rw [hue.1] at h'; cases h'.1
          · have hfn : T.lt (f u).node σ.node :=
              T.lt_of_le_of_lt h2 (badB_iff.mp hm₀'.2.2.2.2).1
            rcases node_lt_trichotomy T (fun (h : (f u).node = (f v).node) ↦ by
                have hfvd : (f v).inType = .dir ∧ (f v).outType = .dir := by
                  by_contra h0; exact hnb (badB_iff.mpr ⟨h ▸ hfn, h0⟩)
                exact hbc.not_break_same h (h'.2.trans hfvd.1.symm)) with hinc | h1 | h2'
            · exact hbc.not_indep (indep_iff.mpr ⟨fun h ↦ (T.indepNodes_iff.mp hinc).1
                (h ▸ T.le_refl _), Or.inl hinc⟩)
            · exact hbc.not_indep (indep_iff.mpr ⟨fun h ↦ T.lt_irrefl _ (h ▸ h1),
                Or.inr (Or.inl ⟨h1, Or.inl h'⟩)⟩)
            · have hfvd : (f v).inType = .dir ∧ (f v).outType = .dir := by
                by_contra h0; exact hnb (badB_iff.mpr ⟨T.lt_trans h2' hfn, h0⟩)
              exact hbc.not_indep (indep_iff.mpr ⟨fun h ↦ T.lt_irrefl _ (h ▸ h2'),
                Or.inr (Or.inr ⟨h2', Or.inl hfvd⟩)⟩)
        have hfje : (f j).inType = .empty ∧ (f j).outType = .empty := by
          rcases (indep_iff.mp hj_fu).2 with hinc | ⟨_, hty⟩ | ⟨hlt, _⟩
          · exact absurd hle_fu_j (T.indepNodes_iff.mp hinc).1
          · exact hty.elim (fun hd ↦ by
              by_cases h1 : (f u).inType = .dir
              · exact absurd (hn_fud.resolve_left (not_not.mpr h1)) (fun h2 ↦ h2 hd.2)
              · exact absurd hd.1 h1) id
          · exact absurd hlt (T.lt_asymm hlt_fu_j)
        have hne_ij : (f i).node ≠ (f j).node := fun heq ↦ by
          rcases hki_k.2 with hlti | hnli
          · exact hnot_lt (heq ▸ hlti)
          · exact hnli (heq ▸ hle_fu_j)
        rcases node_lt_trichotomy T hne_ij with hinc | hij' | hji'
        · exact indep_iff.mpr ⟨hne_ij, Or.inl hinc⟩
        · exact indep_iff.mpr ⟨hne_ij, Or.inr (Or.inl ⟨hij', Or.inr hfje⟩)⟩
        · have hlt_fui : T.lt (f u).node (f i).node := T.lt_trans hlt_fu_j hji'
          have hfie : (f i).inType = .empty ∧ (f i).outType = .empty := by
            rcases (indep_iff.mp hi_fu).2 with hinc | ⟨_, hty⟩ | ⟨hlt, _⟩
            · exact absurd (T.le_of_lt hlt_fui) (T.indepNodes_iff.mp hinc).1
            · exact hty.elim (fun hd ↦ by
                by_cases h1 : (f u).inType = .dir
                · exact absurd (hn_fud.resolve_left (not_not.mpr h1)) (fun h2 ↦ h2 hd.2)
                · exact absurd hd.1 h1) id
            · exact absurd hlt (T.lt_asymm hlt_fui)
          exact indep_iff.mpr ⟨hne_ij, Or.inr (Or.inr ⟨hji', Or.inr hfie⟩)⟩
      · have hne_ij : (f i).node ≠ (f j).node := fun heq ↦ hle_j (heq ▸ hki_k.1)
        rcases node_lt_trichotomy T hne_ij with hinc | hij' | hji'
        · exact indep_iff.mpr ⟨hne_ij, Or.inl hinc⟩
        · exact absurd (T.le_trans hki_k.1 (T.le_of_lt hij')) hle_j
        · rcases T.comparable_of_le_of_le (T.le_of_lt hji') hki_k.1 with h1 | h2
          · have hlt_jn : T.lt (f j).node σ.node :=
              T.lt_of_le_of_lt h1 (badB_iff.mp hm₀'.2.2.2.2).1
            have hfjd : (f j).inType = .dir ∧ (f j).outType = .dir := by
              by_contra h'; exact hbad_j (badB_iff.mpr ⟨hlt_jn, h'⟩)
            exact indep_iff.mpr ⟨hne_ij, Or.inr (Or.inr ⟨hji', Or.inl hfjd⟩)⟩
          · exact absurd h2 hle_j
    · intro m hm hkm hmv hmp1 hkeep
      have hm_fu : Indep T (f u) (f m) :=
        hsp.indep (by omega) (by rw [hπ]; exact precedes_left_u hmp1)
      exact caseB_fv_not_badB_mid_step hnb hbc hm₀'.2.2.2.2 hy₀_fu hm_fu hkeep

end RewritingContractionCaseB3

end

end Papers.arxiv_2110_06313
