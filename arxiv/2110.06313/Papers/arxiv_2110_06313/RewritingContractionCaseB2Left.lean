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
public import «Papers».arxiv_2110_06313.RewritingContractionCaseB2
public import «Papers».arxiv_2110_06313.RewritingContractionCaseB2Indep
public import «Papers».arxiv_2110_06313.RewritingContractionCaseB2Right

/-!
# Case B (`u < k₀ < v`, `k₀ ∈ p₁`) Left-Breaking Subcase and Dispatch

This module formalizes the `BadB T σ.node (f u) ∧ BreakCond T (f u) σ` subcase (assuming
`¬ BreakCond T τ (f v)` and `¬ T.IndepNodes σ.node (f v).node`) and assembles `caseB_ukv_p1` for
Case B (`σ.inType = .empty ∧ τ.outType = .empty`) of Theorem `` of *Algebra
of Data Reconciliation* (`arXiv:2110.06313v3`) under standard Lean axioms.

## Main declarations

* `caseB_ukv_p1_badB_left`, `caseB_ukv_p1`.

## Source correspondence

* Contraction preservation step in Theorem `` (Case B, `u < k₀ < v`,
  `k₀ ∈ p₁`, left-breaking branch and complete `caseB_ukv_p1` dispatch).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2110_06313

public section

universe u v w z

section RewritingContractionCaseB2Left

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

private theorem exists_min_badB_index_left {T : NodeStructure N} {n : N}
    {f : ℕ → Command N D F E} (l : List ℕ) (hl : l ≠ [])
    (hlt : ∀ m ∈ l, T.lt (f m).node n) :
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

private theorem caseB_push_right_direct {T : NodeStructure N}
    {l : List (Command N D F E)} (σ τ fu : Command N D F E) (hbx : BreakCond T fu σ)
    {L₁ B₂ L₂ : List (Command N D F E)}
    (hsw : Relation.ReflTransGen (SwapStep T) l (L₁ ++ [fu] ++ B₂ ++ [σ, τ] ++ L₂))
    (hB₂ : ∀ y ∈ B₂, Indep T fu y ∨ BreakCond T fu y) :
    Wequiv T (listW l) 0 := by
  induction B₂ generalizing L₁ with
  | nil =>
    exact wequiv_zero_of_swap_break hsw (p := L₁) (q := τ :: L₂)
      (by simp [List.append_assoc]) hbx
  | cons y B₂' ih =>
    rcases hB₂ y (List.mem_cons_self ..) with hind | hby
    · have hsw' : Relation.ReflTransGen (SwapStep T) l
          ((L₁ ++ [y]) ++ [fu] ++ B₂' ++ [σ, τ] ++ L₂) :=
        hsw.tail (by
          simpa [List.append_assoc] using
            SwapStep.swap L₁ (B₂' ++ [σ, τ] ++ L₂) hind)
      exact ih hsw' fun z hz ↦ hB₂ z (List.mem_cons_of_mem y hz)
    · exact wequiv_zero_of_swap_break hsw (p := L₁) (q := B₂' ++ [σ, τ] ++ L₂)
        (by simp [List.append_assoc]) hby

private theorem caseB_fu_badB_left_step {T : NodeStructure N}
    {σ τ fu fv y₀ y : Command N D F E}
    (hnode : σ.node = τ.node) (hτi : τ.inType ≠ .empty) (hτo : τ.outType = .empty)
    (hfu_bad : BadB T σ.node fu) (hbc : BreakCond T fu fv)
    (hnby : ¬ BreakCond T τ fv) (hninc : ¬ T.IndepNodes σ.node fv.node)
    (hy₀_bad : BadB T σ.node y₀) (hy₀_fv : Indep T y₀ fv)
    (hle_y : T.le y₀.node y.node) :
    Indep T fu y ∨ BreakCond T fu y := by
  obtain ⟨hlt_fuσ, _⟩ := badB_iff.mp hfu_bad
  obtain ⟨hlt_y₀σ, hy₀_nd⟩ := badB_iff.mp hy₀_bad
  have hn_lt_σfv : ¬ T.lt σ.node fv.node := fun hlt ↦ by
    have hlt_τ : T.lt τ.node fv.node := hnode ▸ hlt
    have hne : τ.node ≠ fv.node := fun h ↦ T.lt_irrefl _ (h ▸ hlt_τ)
    have hord : ¬ OrderRel T τ fv := fun hord ↦ by
      rcases orderRel_iff.mp hord with ⟨hp, _⟩ | ⟨_, _, h2, _⟩
      · exact T.lt_asymm hlt_τ (T.lt_of_parent hp)
      · rw [hτo] at h2; cases h2
    have hind : Indep T τ fv := by
      by_contra hni; exact hnby (breakCond_iff.mpr (Or.inr ⟨hne, hord, hni⟩))
    rcases (indep_iff.mp hind).2 with hinc | ⟨_, hty⟩ | ⟨hlt', _⟩
    · exact hninc (hnode ▸ hinc)
    · rcases hty with ⟨_, h2⟩ | hfve
      · rw [hτo] at h2; cases h2
      · exact hbc.not_indep (indep_iff.mpr
          ⟨fun h ↦ T.lt_irrefl _ (h ▸ T.lt_trans hlt_fuσ hlt),
            Or.inr (Or.inl ⟨T.lt_trans hlt_fuσ hlt, Or.inr hfve⟩)⟩)
    · exact T.lt_asymm hlt_τ hlt'
  have hne_σfv : σ.node ≠ fv.node := fun heq ↦ by
    have hfv_in : fv.inType = .empty := by
      by_contra hne_tp; exact hnby (breakCond_iff.mpr (Or.inl ⟨hnode.symm.trans heq,
        fun h ↦ hne_tp (h.symm.trans hτo)⟩))
    have hlt_y₀fv : T.lt y₀.node fv.node := heq ▸ hlt_y₀σ
    have hfve : fv.inType = .empty ∧ fv.outType = .empty := by
      rcases (indep_iff.mp hy₀_fv).2 with hinc | ⟨_, hty⟩ | ⟨hlt', _⟩
      · exact absurd (T.le_of_lt hlt_y₀fv) (T.indepNodes_iff.mp hinc).1
      · exact hty.elim (fun h ↦ absurd h hy₀_nd) id
      · exact absurd hlt_y₀fv (T.lt_asymm hlt')
    have hlt_fufv : T.lt fu.node fv.node := heq ▸ hlt_fuσ
    exact hbc.not_indep (indep_iff.mpr ⟨fun h ↦ T.lt_irrefl _ (h ▸ hlt_fufv),
      Or.inr (Or.inl ⟨hlt_fufv, Or.inr hfve⟩)⟩)
  have hlt_fvσ : T.lt fv.node σ.node := by
    rcases node_lt_trichotomy T hne_σfv with hinc | h1 | h2
    · exact absurd hinc hninc
    · exact absurd h1 hn_lt_σfv
    · exact h2
  have hlt_fvτ : T.lt fv.node τ.node := hnode ▸ hlt_fvσ
  have hfvd : fv.inType = .dir ∧ fv.outType = .dir := by
    by_cases hind : Indep T τ fv
    · rcases (indep_iff.mp hind).2 with hinc | ⟨hlt', _⟩ | ⟨_, hty⟩
      · exact absurd (hnode ▸ hinc) hninc
      · exact absurd hlt' (T.lt_asymm hlt_fvτ)
      · exact hty.elim id (fun ⟨h1, _⟩ ↦ absurd h1 hτi)
    · have hord : OrderRel T τ fv := by
        by_contra hnord
        exact hnby (breakCond_iff.mpr (Or.inr ⟨fun h ↦ T.lt_irrefl _ (h.symm ▸ hlt_fvτ),
          hnord, hind⟩))
      rcases orderRel_iff.mp hord with ⟨hp, _, _, hfvi, _⟩ | ⟨hp, _⟩
      · have hle_y₀fv : T.le y₀.node fv.node := T.le_parent_of_lt hlt_y₀σ (hnode ▸ hp)
        have hlt_y₀fv : T.lt y₀.node fv.node :=
          (T.le_iff_eq_or_lt.mp hle_y₀fv).resolve_left hy₀_fv.ne_node
        rcases (indep_iff.mp hy₀_fv).2 with hinc | ⟨_, hty⟩ | ⟨hlt', _⟩
        · exact absurd (T.le_of_lt hlt_y₀fv) (T.indepNodes_iff.mp hinc).1
        · rcases hty with h | ⟨h1, _⟩
          · exact absurd h hy₀_nd
          · rw [hfvi] at h1; cases h1
        · exact absurd hlt_y₀fv (T.lt_asymm hlt')
      · exact absurd (T.lt_trans hlt_fvτ (T.lt_of_parent hp)) (T.lt_irrefl _)
  have hlt_fvy₀ : T.lt fv.node y₀.node := by
    rcases T.comparable_of_le_of_le (T.le_of_lt hlt_fvσ) (T.le_of_lt hlt_y₀σ) with h | h
    · exact (T.le_iff_eq_or_lt.mp h).resolve_left (fun heq ↦ hy₀_fv.ne_node heq.symm)
    · rcases T.le_iff_eq_or_lt.mp h with heq | hlt'
      · exact absurd heq hy₀_fv.ne_node
      · rcases (indep_iff.mp hy₀_fv).2 with hinc | ⟨_, hty⟩ | ⟨hlt'', _⟩
        · exact absurd (T.le_of_lt hlt') (T.indepNodes_iff.mp hinc).1
        · rcases hty with hnd | ⟨h1, _⟩
          · exact absurd hnd hy₀_nd
          · rw [hfvd.1] at h1; cases h1
        · exact absurd hlt' (T.lt_asymm hlt'')
  have hle_fufv : T.le fu.node fv.node := by
    rcases T.comparable_of_le_of_le (T.le_of_lt hlt_fuσ) (T.le_of_lt hlt_fvσ) with h | h
    · exact h
    · rcases T.le_iff_eq_or_lt.mp h with heq | hlt'
      · exact heq.symm ▸ T.le_refl _
      · exact absurd (indep_iff.mpr ⟨fun heq ↦ T.lt_irrefl _ (heq ▸ hlt'),
          Or.inr (Or.inr ⟨hlt', Or.inl hfvd⟩)⟩) hbc.not_indep
  have hlt_fuy : T.lt fu.node y.node :=
    T.lt_of_le_of_lt hle_fufv (T.lt_of_lt_of_le hlt_fvy₀ hle_y)
  have hne_fuy : fu.node ≠ y.node := fun h ↦ T.lt_irrefl _ (h ▸ hlt_fuy)
  by_cases hind : Indep T fu y
  · exact Or.inl hind
  · right
    refine breakCond_iff.mpr (Or.inr ⟨hne_fuy, fun hord ↦ ?_, hind⟩)
    rcases orderRel_iff.mp hord with ⟨hp, _⟩ | ⟨hp, _, hfuo, _⟩
    · exact T.lt_asymm hlt_fuy (T.lt_of_parent hp)
    · rcases T.le_iff_eq_or_lt.mp hle_fufv with heq | hlt_fufv
      · exact hbc.not_break_same heq (hfuo.trans hfvd.1.symm)
      · have hle_fvfu : T.le fv.node fu.node :=
          T.le_parent_of_lt (T.lt_of_lt_of_le hlt_fvy₀ hle_y) hp
        exact T.lt_irrefl _ (T.lt_of_lt_of_le hlt_fufv hle_fvfu)

theorem caseB_ukv_p1_badB_left {T : NodeStructure N}
    (pre post : List (Command N D F E)) (σ τ : Command N D F E) {π p₁ p₂ : List ℕ} {u v : ℕ}
    (hnode : σ.node = τ.node) (hσi : σ.inType = .empty)
    (hτi : τ.inType ≠ .empty) (hτo : τ.outType = .empty)
    (hsp : SwapPerm T
      (fun i ↦ (pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD i σ)
      (List.range (pre.length + 1 + post.length)) π)
    (hπ : π = p₁ ++ [u, v] ++ p₂) (huk : u < pre.length) (hkv : pre.length < v)
    (hk₀_p1 : pre.length ∈ p₁)
    (hbc : BreakCond T
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD u σ)
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD v σ))
    (hbad : BadB T σ.node
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD u σ))
    (hbx : BreakCond T
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD u σ) σ)
    (hnby : ¬ BreakCond T τ
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD v σ))
    (hninc : ¬ T.IndepNodes σ.node
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD v σ).node) :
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
      else if m < k₀ then if m ∈ p₁ then 0 else if Keep m then 2 else 4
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
              · rw [ite_of_neg h5]; by_cases h6 : Keep m
                · rw [ite_of_pos h6]; decide
                · rw [ite_of_neg h6]; decide
            · rw [ite_of_neg h4]; decide
    have hp1_bucket : ∀ m ∈ p₁, bucket m = if m < k₀ then 0 else if m = k₀ then 3 else 4 := by
      intro m hm
      have hmu : m ≠ u := fun h ↦ hu_np1 (h ▸ hm)
      dsimp [bucket]
      by_cases h1 : m < u
      · rw [ite_of_pos h1, ite_of_pos (by omega : m < k₀)]
      · rw [ite_of_neg h1, ite_of_neg hmu]
        by_cases h3 : m = k₀
        · rw [ite_of_pos h3, ite_of_neg (by omega), ite_of_pos h3]
        · rw [ite_of_neg h3]; by_cases h4 : m < k₀
          · rw [ite_of_pos h4, ite_of_pos hm, ite_of_pos h4]
          · rw [ite_of_neg h4, ite_of_neg h4, ite_of_neg h3]
    have hbucket : ∀ i ∈ s, ∀ j ∈ s, i < j → Precedes π i j → bucket j < bucket i →
        Indep T (f i) (f j) := by
      intro i hi j hj hij hp_ij hbj
      have hj_np1 : j ∉ p₁ := fun hjp1 ↦ by
        have hip1 : i ∈ p₁ := precedes_asymm_of_mem_pair hnd (hπ ▸ hp_ij) hjp1
        rw [hp1_bucket i hip1, hp1_bucket j hjp1] at hbj
        split_ifs at hbj <;> omega
      have hj_lt : j < k₀ := by
        by_contra hnl; by_cases hjk : j = k₀
        · exact hj_np1 (hjk ▸ hk₀_p1)
        · have : bucket j = 4 := by
            dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg hjk,
              ite_of_neg hnl]
          have := hb_lt i hi; omega
      have hju_gt : u < j := by
        by_contra hle; rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hle) with hlt | rfl
        · have : bucket j = 0 := by dsimp [bucket]; rw [ite_of_pos hlt]
          have : bucket i = 0 := by dsimp [bucket]; rw [ite_of_pos (lt_trans hij hlt)]
          omega
        · have : bucket i = 0 := by dsimp [bucket]; rw [ite_of_pos hij]
          omega
      have hj_keep : Keep j := by
        by_contra hnj
        have : bucket j = 4 := by
          dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hju_gt.ne', ite_of_neg hj_lt.ne,
            ite_of_pos hj_lt, ite_of_neg hj_np1, ite_of_neg hnj]
        have := hb_lt i hi; omega
      have hik_lt : i < k₀ := by omega
      have hi_np1 : i ∉ p₁ := fun hip1 ↦ by
        rw [hp1_bucket i hip1, ite_of_pos hik_lt] at hbj; omega
      have hiu_gt : u < i := by
        by_contra hle; rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hle) with hlt | heq
        · have : bucket i = 0 := by dsimp [bucket]; rw [ite_of_pos hlt]
          omega
        · have hbu : bucket u = 1 := by
            dsimp [bucket]; rw [ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl]
          have hbi : bucket i = 1 := heq ▸ hbu
          have hbj2 : bucket j = 2 := by
            dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hju_gt.ne', ite_of_neg hj_lt.ne,
              ite_of_pos hj_lt, ite_of_neg hj_np1, ite_of_pos hj_keep]
          omega
      have hi_nkeep : ¬ Keep i := fun hki ↦ by
        have hbi : bucket i = 2 := by
          dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hiu_gt.ne', ite_of_neg hik_lt.ne,
            ite_of_pos hik_lt, ite_of_neg hi_np1, ite_of_pos hki]
        have hbj2 : bucket j = 2 := by
          dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hju_gt.ne', ite_of_neg hj_lt.ne,
            ite_of_pos hj_lt, ite_of_neg hj_np1, ite_of_pos hj_keep]
        omega
      exact hkeep_indep i hi j hj hij hiu_gt hj_lt hi_np1 hj_np1 hi_nkeep hj_keep
    have hk₀_cross : ∀ m ∈ s, m ≠ k₀ →
        (m < k₀ ∧ bucket k₀ ≤ bucket m ∨ k₀ < m ∧ bucket m ≤ bucket k₀) →
        Indep T σ (f m) ∧ Indep T τ (f m) := by
      intro m hm hne hcross
      have hk3 : bucket k₀ = 3 := by
        dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg huk.ne', ite_of_pos rfl]
      rw [hk3] at hcross
      rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hmu_gt : u < m := by
          by_contra hle; rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hle) with hlt | heq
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
              ite_of_pos h1, ite_of_neg hmp1, ite_of_pos hk]
          omega
        have hmp2 : m ∈ p₂ := hp_mem_p2 m hm hmu_gt.ne' (by omega) hmp1
        have hind_ωm : Indep T ω (f m) := by
          rw [← hf_k0]
          exact (hsp.indep h1 (by rw [hπ]; exact precedes_left_right hk₀_p1 hmp2)).symm
        exact caseB_indep_of_not_badB hnode hσi hind_ωm
          fun hbadm ↦ hnkeep (hkeep_bad m hm hmu_gt h1 hmp1 hbadm)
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
                · rw [ite_of_pos h5]; exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h h2⟩
                · rw [ite_of_neg h5]; by_cases h6 : Keep m
                  · rw [ite_of_pos h6]; exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h h2⟩
                  · rw [ite_of_neg h6]; exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h h2⟩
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
                · rw [ite_of_pos h5]; exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h h3⟩
                · rw [ite_of_neg h5]; by_cases h6 : Keep m
                  · rw [ite_of_pos h6]; exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h h3⟩
                  · rw [ite_of_neg h6]; exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h h3⟩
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
        List.getElem_append_right (Nat.le_succ _)]; simp [Nat.add_sub_cancel_left]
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
            · rw [ite_of_neg h3, ite_of_neg hnl] at hmb; omega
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
          ite_of_pos hmk, ite_of_neg hmp1, ite_of_neg hnk] at hmb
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
    exact caseB_push_right_direct σ τ (f u) hbx (by simpa [List.append_assoc] using hsw) hB₂
  by_cases hbl : badList = []
  · refine hrun (fun _ ↦ False) (fun m hm hmu hmk hmp1 hbadm ↦ ?_)
      (fun _ _ _ _ _ _ _ _ _ _ hk ↦ False.elim hk) (fun _ _ _ _ _ hk ↦ False.elim hk)
    have hmem : m ∈ badList :=
      List.mem_filter.mpr ⟨hm, decide_eq_true ⟨hmu, hmk, hmp1, hbadm⟩⟩
    rw [hbl] at hmem; simp at hmem
  · obtain ⟨m₀, hm₀, hmin⟩ := exists_min_badB_index_left badList hbl fun m hm ↦ by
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
    let Keep : ℕ → Prop := fun m ↦ T.le (f m₀).node (f m).node
    refine hrun Keep ?_ ?_ ?_
    · intro m hm hmu hmk hmp1 hbadm
      exact hmin m (List.mem_filter.mpr ⟨hm, decide_eq_true ⟨hmu, hmk, hmp1, hbadm⟩⟩)
    · intro i hi j _ hij hiu hjk hip1 _ hni hkj
      have hbad_i : ¬ BadB T σ.node (f i) := fun hbadm ↦
        hni (hmin i (List.mem_filter.mpr ⟨hi, decide_eq_true ⟨hiu, by omega, hip1, hbadm⟩⟩))
      have hne_ij : (f i).node ≠ (f j).node :=
        fun heq ↦ hni (by dsimp [Keep] at *; rw [heq]; exact hkj)
      rcases node_lt_trichotomy T hne_ij with hinc | hij' | hji'
      · exact indep_iff.mpr ⟨hne_ij, Or.inl hinc⟩
      · rcases T.comparable_of_le_of_le (T.le_of_lt hij') hkj with h1 | h2
        · have hlt_in : T.lt (f i).node σ.node :=
            T.lt_of_le_of_lt h1 (badB_iff.mp hm₀'.2.2.2.2).1
          have hfid : (f i).inType = .dir ∧ (f i).outType = .dir := by
            by_contra h'; exact hbad_i (badB_iff.mpr ⟨hlt_in, h'⟩)
          exact indep_iff.mpr ⟨hne_ij, Or.inr (Or.inl ⟨hij', Or.inl hfid⟩)⟩
        · exact absurd h2 hni
      · exact absurd (T.le_trans hkj (T.le_of_lt hji')) hni
    · intro _ _ _ _ _ hkeep
      exact caseB_fu_badB_left_step hnode hτi hτo hbad hbc hnby hninc hm₀'.2.2.2.2 hy₀_fv hkeep

theorem caseB_ukv_p1 {T : NodeStructure N}
    (pre post : List (Command N D F E)) (σ τ : Command N D F E) {π p₁ p₂ : List ℕ} {u v : ℕ}
    (hnode : σ.node = τ.node) (hσi : σ.inType = .empty) (hσo : σ.outType ≠ .empty)
    (hτi : τ.inType ≠ .empty) (hτo : τ.outType = .empty)
    (hsp : SwapPerm T
      (fun i ↦ (pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD i σ)
      (List.range (pre.length + 1 + post.length)) π)
    (hπ : π = p₁ ++ [u, v] ++ p₂) (huk : u < pre.length) (hkv : pre.length < v)
    (hv_len : v < pre.length + 1 + post.length) (hk₀_p1 : pre.length ∈ p₁)
    (hbc : BreakCond T
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD u σ)
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD v σ)) :
    Wequiv T (listW (pre ++ [σ, τ] ++ post)) 0 := by
  let ω : Command N D F E := ⟨σ.node, σ.inType, τ.outVal⟩
  let fu := (pre ++ [ω] ++ post).getD u σ
  let fv := (pre ++ [ω] ++ post).getD v σ
  by_cases hbad : BadB T σ.node fu
  · by_cases hinc : T.IndepNodes σ.node fv.node
    · exact caseB_ukv_p1_indep_fv pre post σ τ hnode hσi hτo hsp hπ huk hkv hv_len hk₀_p1
        hbc hbad hinc
    · by_cases hby : BreakCond T τ fv
      · exact caseB_ukv_p1_badB_right pre post σ τ hnode hτi hτo hsp hπ huk hkv hv_len hk₀_p1
          hbad hby
      · have hbx : BreakCond T fu σ :=
          ((caseB_badB_break_either hnode hσo hτi hτo hbad hbc).resolve_right
            (not_or.mpr ⟨hby, hinc⟩))
        exact caseB_ukv_p1_badB_left pre post σ τ hnode hσi hτi hτo hsp hπ huk hkv hk₀_p1
          hbc hbad hbx hby hinc
  · exact caseB_ukv_p1_not_badB pre post σ τ hnode hσi hτo hsp hπ huk hkv hv_len hk₀_p1 hbc hbad

end RewritingContractionCaseB2Left

end

end Papers.arxiv_2110_06313
