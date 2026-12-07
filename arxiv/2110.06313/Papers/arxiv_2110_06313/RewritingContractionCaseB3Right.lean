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
public import «Papers».arxiv_2110_06313.RewritingContractionCaseB2Left
public import «Papers».arxiv_2110_06313.RewritingContractionCaseB3
public import «Papers».arxiv_2110_06313.RewritingContractionCaseB3Indep
public import «Papers».arxiv_2110_06313.RewritingContractionCaseB3Left

/-!
# Case B (`u < k₀ < v`, `k₀ ∈ p₂`) Right-Breaking Subcase and Complete Case B Dispatch

This module formalizes the `BadB T σ.node (f v) ∧ BreakCond T τ (f v)` subcase (assuming
`¬ BreakCond T (f u) σ` and `¬ T.IndepNodes σ.node (f u).node`), assembles `caseB_ukv_p2`, and
dispatches all position cases into `wequiv_zero_of_contract_caseB` for Case B
(`σ.inType = .empty ∧ τ.outType = .empty`) of Theorem `` of *Algebra of
Data Reconciliation* (`arXiv:2110.06313v3`) under standard Lean axioms.

## Main declarations

* `caseB_ukv_p2_badB_right`, `caseB_ukv_p2`, `wequiv_zero_of_contract_caseB`.

## Source correspondence

* Contraction preservation step in Theorem `` (Case B complete dispatch).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2110_06313

public section

universe u v w z

section RewritingContractionCaseB3Right

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

private theorem exists_min_badB_index_right {T : NodeStructure N} {n : N}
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

private theorem caseB_pull_left_direct {T : NodeStructure N}
    {l : List (Command N D F E)} (σ τ fv : Command N D F E) (hby : BreakCond T τ fv)
    {L₁ B₂ L₂ : List (Command N D F E)}
    (hsw : Relation.ReflTransGen (SwapStep T) l (L₁ ++ [σ, τ] ++ B₂ ++ [fv] ++ L₂))
    (hB₂ : ∀ y ∈ B₂, Indep T y fv ∨ BreakCond T y fv) :
    Wequiv T (listW l) 0 := by
  induction B₂ using List.reverseRecOn generalizing L₂ with
  | nil =>
    exact wequiv_zero_of_swap_break hsw (p := L₁ ++ [σ]) (q := L₂)
      (by simp [List.append_assoc]) hby
  | append_singleton B₂' y ih =>
    rcases hB₂ y (by simp) with hind | hby'
    · have hsw' : Relation.ReflTransGen (SwapStep T) l
          (L₁ ++ [σ, τ] ++ B₂' ++ [fv] ++ (y :: L₂)) :=
        hsw.tail (by
          simpa [List.append_assoc] using
            SwapStep.swap (L₁ ++ [σ, τ] ++ B₂') L₂ hind)
      exact ih hsw' fun z hz ↦ hB₂ z (List.mem_append_left [y] hz)
    · exact wequiv_zero_of_swap_break hsw (p := L₁ ++ [σ, τ] ++ B₂') (q := L₂)
        (by simp [List.append_assoc]) hby'

private theorem caseB_fv_badB_right_step {T : NodeStructure N}
    {σ fu fv y₀ y : Command N D F E}
    (hσi : σ.inType = .empty) (hσo : σ.outType ≠ .empty)
    (hfv_bad : BadB T σ.node fv) (hbc : BreakCond T fu fv)
    (hnbx : ¬ BreakCond T fu σ) (hninc : ¬ T.IndepNodes σ.node fu.node)
    (hy₀_bad : BadB T σ.node y₀) (hy₀_fu : Indep T fu y₀)
    (hle_y : T.le y₀.node y.node) :
    Indep T y fv ∨ BreakCond T y fv := by
  obtain ⟨hlt_fvσ, _⟩ := badB_iff.mp hfv_bad
  obtain ⟨hlt_y₀σ, hy₀_nd⟩ := badB_iff.mp hy₀_bad
  have hn_lt_σfu : ¬ T.lt σ.node fu.node := fun hlt ↦ by
    have hne : fu.node ≠ σ.node := fun h ↦ T.lt_irrefl _ (h ▸ hlt)
    have hord : ¬ OrderRel T fu σ := fun hord ↦ by
      rcases orderRel_iff.mp hord with ⟨_, _, _, h1, _⟩ | ⟨hp, _⟩
      · rw [hσi] at h1; cases h1
      · exact T.lt_asymm hlt (T.lt_of_parent hp)
    have hind : Indep T fu σ := by
      by_contra hni; exact hnbx (breakCond_iff.mpr (Or.inr ⟨hne, hord, hni⟩))
    rcases (indep_iff.mp hind).2 with hinc | ⟨hlt', _⟩ | ⟨_, hty⟩
    · exact hninc (T.indepNodes_symm hinc)
    · exact T.lt_asymm hlt hlt'
    · rcases hty with ⟨h1, _⟩ | hfue
      · rw [hσi] at h1; cases h1
      · exact hbc.not_indep (indep_iff.mpr
          ⟨fun h ↦ T.lt_irrefl _ (h ▸ T.lt_trans hlt_fvσ hlt),
            Or.inr (Or.inr ⟨T.lt_trans hlt_fvσ hlt, Or.inr hfue⟩)⟩)
  have hne_σfu : σ.node ≠ fu.node := fun heq ↦ by
    have hlt_y₀fu : T.lt y₀.node fu.node := heq ▸ hlt_y₀σ
    have hfue : fu.inType = .empty ∧ fu.outType = .empty := by
      rcases (indep_iff.mp hy₀_fu).2 with hinc | ⟨hlt', _⟩ | ⟨_, hty⟩
      · exact absurd (T.le_of_lt hlt_y₀fu) (T.indepNodes_iff.mp hinc).2
      · exact absurd hlt_y₀fu (T.lt_asymm hlt')
      · exact hty.elim (fun h ↦ absurd h hy₀_nd) id
    have hlt_fvfu : T.lt fv.node fu.node := heq ▸ hlt_fvσ
    exact hbc.not_indep (indep_iff.mpr ⟨fun h ↦ T.lt_irrefl _ (h ▸ hlt_fvfu),
      Or.inr (Or.inr ⟨hlt_fvfu, Or.inr hfue⟩)⟩)
  have hlt_fuσ : T.lt fu.node σ.node := by
    rcases node_lt_trichotomy T hne_σfu with hinc | h1 | h2
    · exact absurd hinc hninc
    · exact absurd h1 hn_lt_σfu
    · exact h2
  have hfud : fu.inType = .dir ∧ fu.outType = .dir := by
    by_cases hind : Indep T fu σ
    · rcases (indep_iff.mp hind).2 with hinc | ⟨_, hty⟩ | ⟨hlt', _⟩
      · exact absurd (T.indepNodes_symm hinc) hninc
      · exact hty.elim id (fun ⟨_, h2⟩ ↦ absurd h2 hσo)
      · exact absurd hlt' (T.lt_asymm hlt_fuσ)
    · have hord : OrderRel T fu σ := by
        by_contra hnord
        exact hnbx (breakCond_iff.mpr (Or.inr ⟨fun h ↦ T.lt_irrefl _ (h ▸ hlt_fuσ),
          hnord, hind⟩))
      rcases orderRel_iff.mp hord with ⟨_, _, _, h1, _⟩ | ⟨hp, _, hfuo, _, _⟩
      · rw [hσi] at h1; cases h1
      · have hle_y₀fu : T.le y₀.node fu.node := T.le_parent_of_lt hlt_y₀σ hp
        have hlt_y₀fu : T.lt y₀.node fu.node :=
          (T.le_iff_eq_or_lt.mp hle_y₀fu).resolve_left hy₀_fu.ne_node.symm
        rcases (indep_iff.mp hy₀_fu).2 with hinc | ⟨hlt', _⟩ | ⟨_, hty⟩
        · exact absurd (T.le_of_lt hlt_y₀fu) (T.indepNodes_iff.mp hinc).2
        · exact absurd hlt_y₀fu (T.lt_asymm hlt')
        · rcases hty with h | ⟨_, h2⟩
          · exact absurd h hy₀_nd
          · rw [hfuo] at h2; cases h2
  have hlt_fuy₀ : T.lt fu.node y₀.node := by
    rcases T.comparable_of_le_of_le (T.le_of_lt hlt_fuσ) (T.le_of_lt hlt_y₀σ) with h | h
    · exact (T.le_iff_eq_or_lt.mp h).resolve_left hy₀_fu.ne_node
    · rcases T.le_iff_eq_or_lt.mp h with heq | hlt'
      · exact absurd heq.symm hy₀_fu.ne_node
      · rcases (indep_iff.mp hy₀_fu).2 with hinc | ⟨hlt'', _⟩ | ⟨_, hty⟩
        · exact absurd (T.le_of_lt hlt') (T.indepNodes_iff.mp hinc).2
        · exact absurd hlt' (T.lt_asymm hlt'')
        · rcases hty with hnd | ⟨_, h2⟩
          · exact absurd hnd hy₀_nd
          · rw [hfud.2] at h2; cases h2
  have hle_fvfu : T.le fv.node fu.node := by
    rcases T.comparable_of_le_of_le (T.le_of_lt hlt_fvσ) (T.le_of_lt hlt_fuσ) with h | h
    · exact h
    · rcases T.le_iff_eq_or_lt.mp h with heq | hlt'
      · exact heq.symm ▸ T.le_refl _
      · exact absurd (indep_iff.mpr ⟨fun heq ↦ T.lt_irrefl _ (heq ▸ hlt'),
          Or.inr (Or.inl ⟨hlt', Or.inl hfud⟩)⟩) hbc.not_indep
  have hlt_fvy : T.lt fv.node y.node :=
    T.lt_of_le_of_lt hle_fvfu (T.lt_of_lt_of_le hlt_fuy₀ hle_y)
  have hne_yfv : y.node ≠ fv.node := fun h ↦ T.lt_irrefl _ (h ▸ hlt_fvy)
  by_cases hind : Indep T y fv
  · exact Or.inl hind
  · right
    refine breakCond_iff.mpr (Or.inr ⟨hne_yfv, fun hord ↦ ?_, hind⟩)
    rcases orderRel_iff.mp hord with ⟨hp, _, _, hfvi, _⟩ | ⟨hp, _⟩
    · have hle_fufv : T.le fu.node fv.node :=
        T.le_parent_of_lt (T.lt_of_lt_of_le hlt_fuy₀ hle_y) hp
      rcases T.le_iff_eq_or_lt.mp hle_fvfu with heq | hlt_fvfu
      · exact hbc.not_break_same heq.symm (hfud.2.trans hfvi.symm)
      · exact T.lt_irrefl _ (T.lt_of_lt_of_le hlt_fvfu hle_fufv)
    · exact T.lt_asymm hlt_fvy (T.lt_of_parent hp)

/-- Case B (`u < k₀ < v`, `k₀ ∈ p₂`), right-breaking branch: if `BadB T σ.node (f v)`, `τ`
breaks with `f v`, `f u` does not break with `σ`, and `σ.node` is comparable to `(f u).node`,
then `pre ++ [σ, τ] ++ post ≡ʷ 0`. -/
theorem caseB_ukv_p2_badB_right {T : NodeStructure N}
    (pre post : List (Command N D F E)) (σ τ : Command N D F E) {π p₁ p₂ : List ℕ} {u v : ℕ}
    (hnode : σ.node = τ.node) (hσi : σ.inType = .empty) (hσo : σ.outType ≠ .empty)
    (hsp : SwapPerm T
      (fun i ↦ (pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD i σ)
      (List.range (pre.length + 1 + post.length)) π)
    (hπ : π = p₁ ++ [u, v] ++ p₂) (huk : u < pre.length) (hkv : pre.length < v)
    (hv_len : v < pre.length + 1 + post.length) (hk₀_p2 : pre.length ∈ p₂)
    (hbc : BreakCond T
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD u σ)
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD v σ))
    (hbad : BadB T σ.node
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD v σ))
    (hby : BreakCond T τ
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD v σ))
    (hnbx : ¬ BreakCond T
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD u σ) σ)
    (hninc : ¬ T.IndepNodes σ.node
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD u σ).node) :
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
  have hv_np2 : v ∉ p₂ := fun hmem ↦ by
    have hnd' := hnd
    rw [List.nodup_append] at hnd'
    exact hnd'.2.2 v (by simp) v hmem rfl
  let badList : List ℕ := s.filter fun m ↦ decide (k₀ < m ∧ m < v ∧ m ∉ p₂ ∧ BadB T σ.node (f m))
  have hrun : ∀ (Keep : ℕ → Prop) [DecidablePred Keep],
      (∀ m ∈ s, k₀ < m → m < v → m ∉ p₂ → BadB T σ.node (f m) → Keep m) →
      (∀ i ∈ s, ∀ j ∈ s, i < j → k₀ < i → j < v → i ∉ p₂ → j ∉ p₂ →
        Keep i → ¬ Keep j → Indep T (f i) (f j)) →
      (∀ m ∈ s, k₀ < m → m < v → m ∉ p₂ → Keep m →
        Indep T (f m) (f v) ∨ BreakCond T (f m) (f v)) →
      Wequiv T (listW (pre ++ [σ, τ] ++ post)) 0 := by
    intro Keep _ hkeep_bad hkeep_indep hkeep_pull
    let bucket : ℕ → ℕ := fun m ↦
      if m < k₀ then 0
      else if m = k₀ then 1
      else if m < v then if m ∈ p₂ then 4 else if Keep m then 2 else 0
      else if m = v then 3
      else 4
    have hb_lt : ∀ m ∈ s, bucket m < 5 := fun m _ ↦ by
      dsimp [bucket]
      by_cases h1 : m < k₀
      · rw [ite_of_pos h1]; decide
      · rw [ite_of_neg h1]; by_cases h2 : m = k₀
        · rw [ite_of_pos h2]; decide
        · rw [ite_of_neg h2]; by_cases h3 : m < v
          · rw [ite_of_pos h3]; by_cases h4 : m ∈ p₂
            · rw [ite_of_pos h4]; decide
            · rw [ite_of_neg h4]; by_cases h5 : Keep m
              · rw [ite_of_pos h5]; decide
              · rw [ite_of_neg h5]; decide
          · rw [ite_of_neg h3]; by_cases h6 : m = v
            · rw [ite_of_pos h6]; decide
            · rw [ite_of_neg h6]; decide
    have hp2_bucket : ∀ m ∈ p₂, bucket m = if m < k₀ then 0 else if m = k₀ then 1 else 4 := by
      intro m hm
      have hmv : m ≠ v := fun h ↦ hv_np2 (h ▸ hm)
      dsimp [bucket]
      by_cases h1 : m < k₀
      · rw [ite_of_pos h1, ite_of_pos h1]
      · rw [ite_of_neg h1, ite_of_neg h1]; by_cases h2 : m = k₀
        · rw [ite_of_pos h2, ite_of_pos h2]
        · rw [ite_of_neg h2, ite_of_neg h2]; by_cases h3 : m < v
          · rw [ite_of_pos h3, ite_of_pos hm]
          · rw [ite_of_neg h3, ite_of_neg hmv]
    have hbucket : ∀ i ∈ s, ∀ j ∈ s, i < j → Precedes π i j → bucket j < bucket i →
        Indep T (f i) (f j) := by
      intro i hi j hj hij hp_ij hbj
      have hi_np2 : i ∉ p₂ := fun hip2 ↦ by
        have hjp2 : j ∈ p₂ := by
          have hb : j ∈ p₁ ++ [u, v] ++ p₂ := hπ ▸ hsp.perm.mem_iff.mpr hj
          by_cases hju : j = u
          · subst hju; exact absurd (hπ ▸ hp_ij) fun h ↦
              Precedes.asymm_of_nodup hnd h (precedes_u_right hip2)
          · by_cases hjv : j = v
            · subst hjv; exact absurd (hπ ▸ hp_ij) fun h ↦
                Precedes.asymm_of_nodup hnd h (precedes_v_right hip2)
            · rcases mem_pair_split hb hju hjv with hjp1 | hjp2
              · exact absurd (hπ ▸ hp_ij) fun h ↦
                  Precedes.asymm_of_nodup hnd h (precedes_left_right hjp1 hip2)
              · exact hjp2
        rw [hp2_bucket i hip2, hp2_bucket j hjp2] at hbj
        split_ifs at hbj <;> omega
      have hki_gt : k₀ < i := by
        by_contra hnl; rcases lt_or_eq_of_le (Nat.not_lt.mp hnl) with hlt | rfl
        · have : bucket i = 0 := by dsimp [bucket]; rw [ite_of_pos hlt]
          omega
        · exact hi_np2 hk₀_p2
      have hiv_lt : i < v := by
        by_contra hnl; rcases lt_or_eq_of_le (Nat.not_lt.mp hnl) with hlt | rfl
        · have : bucket i = 4 := by
            dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hki_gt.ne',
              ite_of_neg (by omega : ¬ i < v), ite_of_neg (by omega : i ≠ v)]
          have : bucket j = 4 := by
            dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg (by omega : j ≠ k₀),
              ite_of_neg (by omega : ¬ j < v), ite_of_neg (by omega : j ≠ v)]
          omega
        · have : bucket v = 3 := by
            dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hkv.ne',
              ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl]
          have : bucket j = 4 := by
            dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg (by omega : j ≠ k₀),
              ite_of_neg (by omega : ¬ j < v), ite_of_neg hij.ne']
          omega
      have hi_keep : Keep i := by
        by_contra hni
        have : bucket i = 0 := by
          dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hki_gt.ne', ite_of_pos hiv_lt,
            ite_of_neg hi_np2, ite_of_neg hni]
        omega
      have hbi2 : bucket i = 2 := by
        dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hki_gt.ne', ite_of_pos hiv_lt,
          ite_of_neg hi_np2, ite_of_pos hi_keep]
      have hjv_lt : j < v := by
        by_contra hnl; by_cases hjv : j = v
        · have : bucket j = 3 := by
            dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg (by omega : j ≠ k₀),
              ite_of_neg hnl, ite_of_pos hjv]
          omega
        · have : bucket j = 4 := by
            dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg (by omega : j ≠ k₀),
              ite_of_neg hnl, ite_of_neg hjv]
          omega
      have hj_np2 : j ∉ p₂ := fun hjp2 ↦ by
        have : bucket j = 4 := by
          dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg (by omega : j ≠ k₀),
            ite_of_pos hjv_lt, ite_of_pos hjp2]
        omega
      have hnj_keep : ¬ Keep j := fun hkj ↦ by
        have : bucket j = 2 := by
          dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg (by omega : j ≠ k₀),
            ite_of_pos hjv_lt, ite_of_neg hj_np2, ite_of_pos hkj]
        omega
      exact hkeep_indep i hi j hj hij hki_gt hjv_lt hi_np2 hj_np2 hi_keep hnj_keep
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
          by_contra hnl; dsimp [bucket] at h2
          rw [ite_of_neg (by omega), ite_of_neg hne, ite_of_neg hnl] at h2
          split_ifs at h2 <;> omega
        have hmp2 : m ∉ p₂ := fun hmem ↦ by
          have : bucket m = 4 := by
            dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hne, ite_of_pos hmv,
              ite_of_pos hmem]
          omega
        have hnkeep : ¬ Keep m := fun hk ↦ by
          have : bucket m = 2 := by
            dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hne, ite_of_pos hmv,
              ite_of_neg hmp2, ite_of_pos hk]
          omega
        have hmp1 : m ∈ p₁ := hp_mem_p1 m hm (by omega) hmv.ne hmp2
        have hind_ωm : Indep T ω (f m) := by
          rw [← hf_k0]
          exact hsp.indep h1 (by rw [hπ]; exact precedes_left_right hmp1 hk₀_p2)
        exact caseB_indep_of_not_badB hnode hσi hind_ωm
          fun hbadm ↦ hnkeep (hkeep_bad m hm h1 hmv hmp2 hbadm)
    have hsw := swapStar_bucket_expand pre post σ τ hsp 5 bucket hb_lt hbucket hk₀_cross
    have hfk : s.filter (fun i ↦ decide (bucket i = 1)) = [k₀] :=
      filter_range_singleton_prop (by omega) fun m _ ↦ by
        dsimp [bucket]; by_cases h1 : m < k₀
        · rw [ite_of_pos h1]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
        · rw [ite_of_neg h1]; by_cases h2 : m = k₀
          · rw [ite_of_pos h2]; exact ⟨fun _ ↦ h2, fun _ ↦ rfl⟩
          · rw [ite_of_neg h2]; by_cases h3 : m < v
            · rw [ite_of_pos h3]; by_cases h4 : m ∈ p₂
              · rw [ite_of_pos h4]; exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h h2⟩
              · rw [ite_of_neg h4]; by_cases h5 : Keep m
                · rw [ite_of_pos h5]; exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h h2⟩
                · rw [ite_of_neg h5]; exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h h2⟩
            · rw [ite_of_neg h3]; by_cases h6 : m = v
              · rw [ite_of_pos h6]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
              · rw [ite_of_neg h6]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
    have hfv : s.filter (fun i ↦ decide (bucket i = 3)) = [v] :=
      filter_range_singleton_prop hv_len fun m _ ↦ by
        dsimp [bucket]; by_cases h1 : m < k₀
        · rw [ite_of_pos h1]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
        · rw [ite_of_neg h1]; by_cases h2 : m = k₀
          · rw [ite_of_pos h2]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
          · rw [ite_of_neg h2]; by_cases h3 : m < v
            · rw [ite_of_pos h3]; by_cases h4 : m ∈ p₂
              · rw [ite_of_pos h4]; exact ⟨fun h ↦ (by cases h), fun h ↦ by omega⟩
              · rw [ite_of_neg h4]; by_cases h5 : Keep m
                · rw [ite_of_pos h5]; exact ⟨fun h ↦ (by cases h), fun h ↦ by omega⟩
                · rw [ite_of_neg h5]; exact ⟨fun h ↦ (by cases h), fun h ↦ by omega⟩
            · rw [ite_of_neg h3]; by_cases h6 : m = v
              · rw [ite_of_pos h6]; exact ⟨fun _ ↦ h6, fun _ ↦ rfl⟩
              · rw [ite_of_neg h6]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h6⟩
    let ins : ℕ → List ℕ := fun i ↦ if i = k₀ then [k₀, k₀ + 1] else if i < k₀ then [i] else [i + 1]
    let g := fun i ↦ (pre ++ [σ, τ] ++ post).getD i σ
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
    have hB₂ : ∀ y ∈ ((s.filter (fun i ↦ decide (bucket i = 2))).flatMap ins).map g,
        Indep T y (f v) ∨ BreakCond T y (f v) := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      obtain ⟨m, hm, hzm⟩ := List.mem_flatMap.mp hz
      have hmb : m ∈ s ∧ bucket m = 2 := by simpa using hm
      have hkm : k₀ < m := by
        by_contra hnl; dsimp [bucket] at hmb
        rcases lt_or_eq_of_le (Nat.not_lt.mp hnl) with hlt | rfl
        · rw [ite_of_pos hlt] at hmb; omega
        · rw [ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl] at hmb; omega
      have hmv : m < v := by
        by_contra hnl; dsimp [bucket] at hmb
        rw [ite_of_neg (by omega), ite_of_neg hkm.ne', ite_of_neg hnl] at hmb
        by_cases h5 : m = v
        · rw [ite_of_pos h5] at hmb; omega
        · rw [ite_of_neg h5] at hmb; omega
      have hmp2 : m ∉ p₂ := fun hmem ↦ by
        dsimp [bucket] at hmb
        rw [ite_of_neg (by omega), ite_of_neg hkm.ne', ite_of_pos hmv, ite_of_pos hmem] at hmb
        omega
      have hk_m : Keep m := by
        by_contra hnk; dsimp [bucket] at hmb
        rw [ite_of_neg (by omega), ite_of_neg hkm.ne', ite_of_pos hmv, ite_of_neg hmp2,
          ite_of_neg hnk] at hmb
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
      exact hkeep_pull m hmb.1 hkm hmv hmp2 hk_m
    exact caseB_pull_left_direct σ τ (f v) hby (by simpa [List.append_assoc] using hsw) hB₂
  by_cases hbl : badList = []
  · refine hrun (fun _ ↦ False) (fun m hm hkm hmv hmp2 hbadm ↦ ?_)
      (fun _ _ _ _ _ _ _ _ _ hk _ ↦ False.elim hk) (fun _ _ _ _ _ hk ↦ False.elim hk)
    have hmem : m ∈ badList :=
      List.mem_filter.mpr ⟨hm, decide_eq_true ⟨hkm, hmv, hmp2, hbadm⟩⟩
    rw [hbl] at hmem; simp at hmem
  · obtain ⟨m₀, hm₀, hmin⟩ := exists_min_badB_index_right badList hbl fun m hm ↦ by
      have hm' : m ∈ s ∧ k₀ < m ∧ m < v ∧ m ∉ p₂ ∧ BadB T σ.node (f m) := by
        simp only [badList, List.mem_filter, decide_eq_true_eq] at hm
        exact hm
      exact (badB_iff.mp hm'.2.2.2.2).1
    have hm₀' : m₀ ∈ s ∧ k₀ < m₀ ∧ m₀ < v ∧ m₀ ∉ p₂ ∧ BadB T σ.node (f m₀) := by
      simp only [badList, List.mem_filter, decide_eq_true_eq] at hm₀
      exact hm₀
    have hm₀_p1 : m₀ ∈ p₁ := hp_mem_p1 m₀ hm₀'.1 (by omega) hm₀'.2.2.1.ne hm₀'.2.2.2.1
    have hy₀_fu : Indep T (f u) (f m₀) :=
      hsp.indep (by omega) (by rw [hπ]; exact precedes_left_u hm₀_p1)
    let Keep : ℕ → Prop := fun m ↦ T.le (f m₀).node (f m).node
    refine hrun Keep ?_ ?_ ?_
    · intro m hm hkm hmv hmp2 hbadm
      exact hmin m (List.mem_filter.mpr ⟨hm, decide_eq_true ⟨hkm, hmv, hmp2, hbadm⟩⟩)
    · intro i _ j hj _ hki hjv _ hjp2 hki_k hnj
      have hbad_j : ¬ BadB T σ.node (f j) := fun hbadm ↦
        hnj (hmin j (List.mem_filter.mpr ⟨hj, decide_eq_true ⟨by omega, hjv, hjp2, hbadm⟩⟩))
      have hne_ij : (f i).node ≠ (f j).node :=
        fun heq ↦ hnj (by dsimp [Keep] at *; rw [← heq]; exact hki_k)
      rcases node_lt_trichotomy T hne_ij with hinc | hij' | hji'
      · exact indep_iff.mpr ⟨hne_ij, Or.inl hinc⟩
      · exact absurd (T.le_trans hki_k (T.le_of_lt hij')) hnj
      · rcases T.comparable_of_le_of_le (T.le_of_lt hji') hki_k with h1 | h2
        · have hlt_jn : T.lt (f j).node σ.node :=
            T.lt_of_le_of_lt h1 (badB_iff.mp hm₀'.2.2.2.2).1
          have hfjd : (f j).inType = .dir ∧ (f j).outType = .dir := by
            by_contra h'; exact hbad_j (badB_iff.mpr ⟨hlt_jn, h'⟩)
          exact indep_iff.mpr ⟨hne_ij, Or.inr (Or.inr ⟨hji', Or.inl hfjd⟩)⟩
        · exact absurd h2 hnj
    · intro _ _ _ _ _ hkeep
      exact caseB_fv_badB_right_step hσi hσo hbad hbc hnbx hninc hm₀'.2.2.2.2 hy₀_fu hkeep

/-- Case B (`u < k₀ < v`, `k₀ ∈ p₂`) complete dispatch. -/
theorem caseB_ukv_p2 {T : NodeStructure N}
    (pre post : List (Command N D F E)) (σ τ : Command N D F E) {π p₁ p₂ : List ℕ} {u v : ℕ}
    (hnode : σ.node = τ.node) (hσi : σ.inType = .empty) (hσo : σ.outType ≠ .empty)
    (hτi : τ.inType ≠ .empty)
    (hsp : SwapPerm T
      (fun i ↦ (pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD i σ)
      (List.range (pre.length + 1 + post.length)) π)
    (hπ : π = p₁ ++ [u, v] ++ p₂) (huk : u < pre.length) (hkv : pre.length < v)
    (hv_len : v < pre.length + 1 + post.length) (hk₀_p2 : pre.length ∈ p₂)
    (hbc : BreakCond T
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD u σ)
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD v σ)) :
    Wequiv T (listW (pre ++ [σ, τ] ++ post)) 0 := by
  let ω : Command N D F E := ⟨σ.node, σ.inType, τ.outVal⟩
  let fu := (pre ++ [ω] ++ post).getD u σ
  let fv := (pre ++ [ω] ++ post).getD v σ
  by_cases hbad : BadB T σ.node fv
  · by_cases hinc : T.IndepNodes σ.node fu.node
    · exact caseB_ukv_p2_indep_fu pre post σ τ hnode hsp hπ huk hkv hv_len hk₀_p2 hbc hbad hinc
    · by_cases hbx : BreakCond T fu σ
      · exact caseB_ukv_p2_badB_left pre post σ τ hnode hσi hσo hsp hπ huk hkv hk₀_p2 hbad hbx
      · have hby : BreakCond T τ fv :=
          (caseB_badB_break_either_right hnode hσi hσo hτi hbad hbc).resolve_right
            (not_or.mpr ⟨hbx, hinc⟩)
        exact caseB_ukv_p2_badB_right pre post σ τ hnode hσi hσo hsp hπ huk hkv hv_len hk₀_p2
          hbc hbad hby hbx hinc
  · exact caseB_ukv_p2_not_badB pre post σ τ hnode hσi hsp hπ huk hkv hv_len hk₀_p2 hbc hbad

private theorem list_map_split_pair {α β : Type*} {f : α → β} {l : List α}
    {pre post : List β} {a b : β} (h : l.map f = pre ++ [a, b] ++ post) :
    ∃ l₁ l₂ x y, l = l₁ ++ [x, y] ++ l₂ ∧ f x = a ∧ f y = b ∧
      l₁.map f = pre ∧ l₂.map f = post := by
  induction l generalizing pre with
  | nil => cases pre <;> simp at h
  | cons x l' ih =>
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.map_cons, List.cons.injEq] at h
      rcases h with ⟨rfl, h2⟩
      cases l' with
      | nil => simp at h2
      | cons y l'' =>
        simp only [List.map_cons, List.cons.injEq] at h2
        exact ⟨[], l'', x, y, rfl, rfl, h2.1, rfl, h2.2⟩
    | cons z pre' =>
      simp only [List.cons_append, List.map_cons, List.cons.injEq] at h
      rcases h with ⟨rfl, h2⟩
      obtain ⟨l₁, l₂, u, v, rfl, hfu, hfv, h1, h2'⟩ := ih h2
      exact ⟨x :: l₁, l₂, u, v, rfl, hfu, hfv, by simp [h1], h2'⟩

/-- Case B (`σ.inType = .empty ∧ τ.outType = .empty`) contraction preservation step: if
`pre ++ [ω] ++ post ≡ʷ 0`, then `pre ++ [σ, τ] ++ post ≡ʷ 0`. -/
theorem wequiv_zero_of_contract_caseB {T : NodeStructure N}
    {σ τ : Command N D F E} (hnode : σ.node = τ.node) (htp : σ.outType = τ.inType)
    (hσi : σ.inType = .empty) (hτo : τ.outType = .empty)
    {pre post : List (Command N D F E)}
    (h0 : Wequiv T (listW (pre ++ [⟨σ.node, σ.inType, τ.outVal⟩] ++ post)) 0) :
    Wequiv T (listW (pre ++ [σ, τ] ++ post)) 0 := by
  by_cases hσe : σ.outType = .empty
  · exact wequiv_zero_of_contract_pair_direct hnode htp (Or.inl fun h ↦ by cases hσi ▸ h.1)
      (Or.inr hσe) h0
  · have hτi : τ.inType ≠ .empty := fun h ↦ hσe (htp.trans h)
    let ω : Command N D F E := ⟨σ.node, σ.inType, τ.outVal⟩
    let l := pre ++ [ω] ++ post
    let f := fun i ↦ l.getD i σ
    let k₀ := pre.length
    obtain ⟨l', p', q', a, b, hsw, hl', hbc⟩ := wequiv_zero_iff_exists_swap_break h0
    have hl_map : (List.range (k₀ + 1 + post.length)).map f = l := by
      have hlen : k₀ + 1 + post.length = l.length := by simp [l, k₀]; omega
      rw [hlen]; exact map_getD_range l σ
    have hsw' : Relation.ReflTransGen (SwapStep T)
        ((List.range (k₀ + 1 + post.length)).map f) (p' ++ [a, b] ++ q') := by
      rw [hl_map, ← hl']; exact hsw
    obtain ⟨π, hsp, hmap⟩ := exists_swapPerm_of_swapStar f (pairwise_lt_range _) hsw'
    obtain ⟨p₁, p₂, u, v, hπ, rfl, rfl, _, _⟩ := list_map_split_pair hmap
    have huv : u < v := u_lt_v_of_swapPerm_break hsp hπ hbc
    have hv_mem : v ∈ List.range (k₀ + 1 + post.length) :=
      hsp.perm.mem_iff.mp (by rw [hπ]; simp)
    have hv_len : v < k₀ + 1 + post.length := List.mem_range.mp hv_mem
    have hf_k0 : f k₀ = ω := by
      dsimp [f, l, k₀]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
        List.getElem_append_left (by simp), List.getElem_append_right (Nat.le_refl _)]
      simp
    by_cases hvk : v < k₀
    · exact wequiv_zero_of_break_lt_k0 pre post σ τ hsp hπ huv hvk hbc
    · by_cases hveq : v = k₀
      · subst hveq
        have hbc' : BreakCond T ((pre ++ [ω] ++ post).getD u σ) ω := by
          change BreakCond T (f u) (f k₀) at hbc; rwa [hf_k0] at hbc
        exact caseB_vk0 pre post σ τ hnode hσi hτo hsp hπ huv hbc'
      · have hkv : k₀ < v := lt_of_le_of_ne (Nat.not_lt.mp hvk) (Ne.symm hveq)
        by_cases hku : k₀ < u
        · exact wequiv_zero_of_break_gt_k0 pre post σ τ hsp hπ huv hku hv_len hbc
        · by_cases hueq : u = k₀
          · subst hueq
            have hbc' : BreakCond T ω ((pre ++ [ω] ++ post).getD v σ) := by
              change BreakCond T (f k₀) (f v) at hbc; rwa [hf_k0] at hbc
            exact caseB_uk0 pre post σ τ hnode hσi hτo hsp hπ hkv hv_len hbc'
          · have huk : u < k₀ := lt_of_le_of_ne (Nat.not_lt.mp hku) hueq
            have hk₀_mem : k₀ ∈ p₁ ++ [u, v] ++ p₂ :=
              hπ ▸ hsp.perm.mem_iff.mpr (List.mem_range.mpr (by omega))
            rcases mem_pair_split hk₀_mem (Ne.symm hueq) (Ne.symm hveq) with hk1 | hk2
            · exact caseB_ukv_p1 pre post σ τ hnode hσi hσe hτi hτo hsp hπ huk hkv hv_len hk1 hbc
            · exact caseB_ukv_p2 pre post σ τ hnode hσi hσe hτi hsp hπ huk hkv hv_len hk2 hbc

end RewritingContractionCaseB3Right

end

end Papers.arxiv_2110_06313
