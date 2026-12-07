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
# Case B (`u < k₀ < v`, `k₀ ∈ p₂`) Independent-Source Subcase

This module formalizes the `BadB T σ.node (f v) ∧ T.IndepNodes σ.node (f u).node` subcase of
`u < k₀ < v` with `k₀ ∈ p₂` in Case B (`σ.inType = .empty ∧ τ.outType = .empty`) of Theorem
`` of *Algebra of Data Reconciliation* (`arXiv:2110.06313v3`) under standard
Lean axioms.

## Main declarations

* `caseB_ukv_p2_indep_fu`.

## Source correspondence

* Contraction preservation step in Theorem `` (Case B, `u < k₀ < v`,
  `k₀ ∈ p₂`, independent-source branch).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2110_06313

public section

universe u v w z

section RewritingContractionCaseB3Indep

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

private theorem caseB_lt_fvfu_of_indep {T : NodeStructure N} {n : N}
    {fu fv : Command N D F E} (hbad : BadB T n fv) (hinc : T.IndepNodes n fu.node)
    (hbc : BreakCond T fu fv) : T.lt fv.node fu.node := by
  obtain ⟨hlt_fvσ, _⟩ := badB_iff.mp hbad
  have hne : fu.node ≠ fv.node := fun h ↦
    (T.indepNodes_iff.mp hinc).2 (h ▸ T.le_of_lt hlt_fvσ)
  rcases node_lt_trichotomy T hne with hinc' | hlt | hlt'
  · exact absurd (indep_iff.mpr ⟨hne, Or.inl hinc'⟩) hbc.not_indep
  · exact absurd (T.le_of_lt (T.lt_trans hlt hlt_fvσ)) (T.indepNodes_iff.mp hinc).2
  · exact hlt'

private theorem caseB_indep_fv_of_lt {T : NodeStructure N}
    {fv y : Command N D F E} (hfnd : ¬ (fv.inType = .dir ∧ fv.outType = .dir))
    (hlt : T.lt fv.node y.node) (hind : Indep T y fv) :
    y.inType = .empty ∧ y.outType = .empty := by
  rcases (indep_iff.mp hind).2 with hinc | ⟨hlt', _⟩ | ⟨_, hty⟩
  · exact absurd (T.le_of_lt hlt) (T.indepNodes_iff.mp hinc).2
  · exact absurd hlt (T.lt_asymm hlt')
  · exact hty.elim (fun hd ↦ absurd hd hfnd) id

private theorem caseB_indep_or_break_fu {T : NodeStructure N}
    {fu fv y : Command N D F E} (hfnd : ¬ (fv.inType = .dir ∧ fv.outType = .dir))
    (hlt_fvfu : T.lt fv.node fu.node) (hne_fuy : fu.node ≠ y.node)
    (hind : Indep T y fv) : Indep T fu y ∨ BreakCond T fu y := by
  by_cases hfy : Indep T fu y
  · exact Or.inl hfy
  · right
    refine breakCond_iff.mpr (Or.inr ⟨hne_fuy, fun hord ↦ ?_, hfy⟩)
    rcases orderRel_iff.mp hord with ⟨hp, _, _, hyi, _⟩ | ⟨hp, _, _, hyi, hyo⟩
    · have hle_fvy : T.le fv.node y.node := T.le_parent_of_lt hlt_fvfu hp
      have hlt_fvy : T.lt fv.node y.node :=
        (T.le_iff_eq_or_lt.mp hle_fvy).resolve_left (fun h ↦ hind.ne_node h.symm)
      have hye := caseB_indep_fv_of_lt hfnd hlt_fvy hind
      rw [hyi] at hye; cases hye.1
    · have hye := caseB_indep_fv_of_lt hfnd (T.lt_trans hlt_fvfu (T.lt_of_parent hp)) hind
      rcases hyo with h | h <;> rw [h] at hye <;> cases hye.2

private theorem caseB_push_fu_right_pull_fv_left {T : NodeStructure N}
    {l : List (Command N D F E)} (σ τ fu fv : Command N D F E)
    (hnode : σ.node = τ.node) (hbc : BreakCond T fu fv)
    (hinc : T.IndepNodes σ.node fu.node)
    {L₁ B₂ B₄ B₅ L₂ : List (Command N D F E)}
    (hsw : Relation.ReflTransGen (SwapStep T) l
      (L₁ ++ [fu] ++ B₂ ++ [σ, τ] ++ B₄ ++ B₅ ++ [fv] ++ L₂))
    (hB₂ : ∀ y ∈ B₂, Indep T fu y ∨ BreakCond T fu y)
    (hB₄ : ∀ y ∈ B₄, Indep T fu y)
    (hB₅ : ∀ y ∈ B₅, Indep T y fv) :
    Wequiv T (listW l) 0 := by
  have hind_σfu : Indep T fu σ :=
    indep_iff.mpr ⟨fun h ↦ (T.indepNodes_iff.mp hinc).2 (h ▸ T.le_refl _),
      Or.inl (T.indepNodes_symm hinc)⟩
  have hind_τfu : Indep T fu τ :=
    indep_iff.mpr ⟨fun h ↦ (T.indepNodes_iff.mp hinc).2 ((hnode.symm ▸ h) ▸ T.le_refl _),
      Or.inl (T.indepNodes_symm (hnode ▸ hinc))⟩
  induction B₂ generalizing L₁ with
  | nil =>
    have h1 : Relation.ReflTransGen (SwapStep T) l
        (L₁ ++ [σ, fu, τ] ++ B₄ ++ B₅ ++ [fv] ++ L₂) :=
      hsw.tail (by
        simpa [List.append_assoc] using
          SwapStep.swap L₁ (τ :: B₄ ++ B₅ ++ [fv] ++ L₂) hind_σfu)
    have h2 : Relation.ReflTransGen (SwapStep T) l
        ((L₁ ++ [σ, τ]) ++ (fu :: B₄ ++ (B₅ ++ [fv] ++ L₂))) :=
      h1.tail (by
        simpa [List.append_assoc] using
          SwapStep.swap (L₁ ++ [σ]) (B₄ ++ B₅ ++ [fv] ++ L₂) hind_τfu)
    have h3 : Relation.ReflTransGen (SwapStep T) l
        ((L₁ ++ [σ, τ]) ++ (B₄ ++ [fu] ++ (B₅ ++ [fv] ++ L₂))) :=
      h2.trans (by
        simpa [List.append_assoc] using
          swapStar_congr_mid (L₁ ++ [σ, τ]) []
            (swapStar_push_right [] B₄ (B₅ ++ [fv] ++ L₂) hB₄))
    have h4 : Relation.ReflTransGen (SwapStep T) l
        ((L₁ ++ [σ, τ] ++ B₄ ++ [fu]) ++ (fv :: B₅ ++ L₂)) :=
      h3.trans (by
        simpa [List.append_assoc] using
          swapStar_congr_mid (L₁ ++ [σ, τ] ++ B₄ ++ [fu]) []
            (swapStar_pull_left B₅ L₂ hB₅))
    exact wequiv_zero_of_swap_break h4 (p := L₁ ++ [σ, τ] ++ B₄) (q := B₅ ++ L₂)
      (by simp [List.append_assoc]) hbc
  | cons y B₂' ih =>
    rcases hB₂ y (List.mem_cons_self ..) with hind | hby
    · have hsw' : Relation.ReflTransGen (SwapStep T) l
          ((L₁ ++ [y]) ++ [fu] ++ B₂' ++ [σ, τ] ++ B₄ ++ B₅ ++ [fv] ++ L₂) :=
        hsw.tail (by
          simpa [List.append_assoc] using
            SwapStep.swap L₁ (B₂' ++ [σ, τ] ++ B₄ ++ B₅ ++ [fv] ++ L₂) hind)
      exact ih hsw' (fun z hz ↦ hB₂ z (List.mem_cons_of_mem y hz))
    · exact wequiv_zero_of_swap_break hsw (p := L₁)
        (q := B₂' ++ [σ, τ] ++ B₄ ++ B₅ ++ [fv] ++ L₂) (by simp [List.append_assoc]) hby

/-- Case B (`u < k₀ < v`, `k₀ ∈ p₂`), independent-source branch: if `BadB T σ.node (f v)` and
`σ.node` is incomparable to `(f u).node`, then `pre ++ [σ, τ] ++ post ≡ʷ 0`. -/
theorem caseB_ukv_p2_indep_fu {T : NodeStructure N}
    (pre post : List (Command N D F E)) (σ τ : Command N D F E) {π p₁ p₂ : List ℕ} {u v : ℕ}
    (hnode : σ.node = τ.node)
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
    (hinc : T.IndepNodes σ.node
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD u σ).node) :
    Wequiv T (listW (pre ++ [σ, τ] ++ post)) 0 := by
  classical
  let ω : Command N D F E := ⟨σ.node, σ.inType, τ.outVal⟩
  let f := fun i ↦ (pre ++ [ω] ++ post).getD i σ
  let k₀ := pre.length
  let s := List.range (k₀ + 1 + post.length)
  have hlt_fvfu : T.lt (f v).node (f u).node := caseB_lt_fvfu_of_indep hbad hinc hbc
  have hfnd : ¬ ((f v).inType = .dir ∧ (f v).outType = .dir) := (badB_iff.mp hbad).2
  let bucket : ℕ → ℕ := fun m ↦
    if m < u then 0
    else if m = u then 1
    else if m = k₀ then 3
    else if m = v then 6
    else if m < k₀ then if m ∈ p₂ then if (f m).node = (f u).node then 5 else 2 else 0
    else if m < v then if m ∈ p₂ then 7 else 4
    else 7
  have hb_lt : ∀ m ∈ s, bucket m < 8 := fun m _ ↦ by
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
            · rw [ite_of_pos h5]; by_cases h6 : m ∈ p₂
              · rw [ite_of_pos h6]; by_cases h7 : (f m).node = (f u).node
                · rw [ite_of_pos h7]; decide
                · rw [ite_of_neg h7]; decide
              · rw [ite_of_neg h6]; decide
            · rw [ite_of_neg h5]; by_cases h8 : m < v
              · rw [ite_of_pos h8]; by_cases h9 : m ∈ p₂
                · rw [ite_of_pos h9]; decide
                · rw [ite_of_neg h9]; decide
              · rw [ite_of_neg h8]; decide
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
  have hk₀_np1 : k₀ ∉ p₁ := fun hmem ↦ by
    have hnd' := hnd
    rw [List.nodup_append] at hnd'
    exact hnd'.2.2 k₀ (List.mem_append_left [u, v] hmem) k₀ hk₀_p2 rfl
  have hp1_bucket : ∀ m ∈ p₁,
      bucket m = if m < k₀ then 0 else if m < v then 4 else 7 := by
    intro m hm
    have hmu : m ≠ u := fun h ↦ by
      have hnd' := hnd
      rw [List.nodup_append, List.nodup_append] at hnd'
      exact hnd'.1.2.2 u (h ▸ hm) u (by simp) rfl
    have hmv : m ≠ v := fun h ↦ by
      have hnd' := hnd
      rw [List.nodup_append, List.nodup_append] at hnd'
      exact hnd'.1.2.2 v (h ▸ hm) v (by simp) rfl
    have hmk : m ≠ k₀ := fun h ↦ hk₀_np1 (h ▸ hm)
    have hmp2 : m ∉ p₂ := fun hmem ↦ by
      have hnd' := hnd
      rw [List.nodup_append] at hnd'
      exact hnd'.2.2 m (List.mem_append_left [u, v] hm) m hmem rfl
    dsimp [bucket]
    by_cases h1 : m < u
    · rw [ite_of_pos h1, ite_of_pos (by omega : m < k₀)]
    · rw [ite_of_neg h1, ite_of_neg hmu, ite_of_neg hmk, ite_of_neg hmv]
      by_cases h5 : m < k₀
      · rw [ite_of_pos h5, ite_of_neg hmp2, ite_of_pos h5]
      · rw [ite_of_neg h5, ite_of_neg h5]
        by_cases h8 : m < v
        · rw [ite_of_pos h8, ite_of_neg hmp2, ite_of_pos h8]
        · rw [ite_of_neg h8, ite_of_neg h8]
  have hbucket : ∀ i ∈ s, ∀ j ∈ s, i < j → Precedes π i j → bucket j < bucket i →
      Indep T (f i) (f j) := by
    intro i hi j hj hij hp_ij hbj
    by_cases hjp1 : j ∈ p₁
    · have hip1 : i ∈ p₁ := precedes_asymm_of_mem_pair hnd (hπ ▸ hp_ij) hjp1
      rw [hp1_bucket i hip1, hp1_bucket j hjp1] at hbj
      split_ifs at hbj <;> omega
    · have hju_gt : u < j := by
        by_contra hle; rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hle) with hlt | rfl
        · have : bucket j = 0 := by dsimp [bucket]; rw [ite_of_pos hlt]
          have : bucket i = 0 := by dsimp [bucket]; rw [ite_of_pos (lt_trans hij hlt)]
          omega
        · have : bucket i = 0 := by dsimp [bucket]; rw [ite_of_pos hij]
          omega
      by_cases hjv : j = v
      · have hbv : bucket j = 6 := by
          dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hju_gt.ne',
            ite_of_neg (by omega : j ≠ k₀), ite_of_pos hjv]
        have hbi7 : bucket i = 7 := by have := hb_lt i hi; omega
        have hik_gt : k₀ < i := by
          by_contra hnl; dsimp [bucket] at hbi7
          by_cases h1 : i < u
          · rw [ite_of_pos h1] at hbi7; omega
          · rw [ite_of_neg h1] at hbi7; by_cases h2 : i = u
            · rw [ite_of_pos h2] at hbi7; omega
            · rw [ite_of_neg h2] at hbi7; by_cases h3 : i = k₀
              · rw [ite_of_pos h3] at hbi7; omega
              · rw [ite_of_neg h3, ite_of_neg (by omega : i ≠ v), ite_of_pos (by omega : i < k₀)]
                  at hbi7
                split_ifs at hbi7 <;> omega
        have hip2 : i ∈ p₂ := by
          by_contra hnp2; dsimp [bucket] at hbi7
          rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg hik_gt.ne',
            ite_of_neg (by omega : i ≠ v), ite_of_neg (Nat.not_lt.mpr hik_gt.le),
            ite_of_pos (by omega : i < v), ite_of_neg hnp2] at hbi7
          omega
        exact hsp.indep hij (by rw [hπ, hjv]; exact precedes_v_right hip2)
      · have hjp2 : j ∈ p₂ := by
          rcases mem_pair_split (hπ ▸ hsp.perm.mem_iff.mpr hj) hju_gt.ne' hjv with h | h
          · exact absurd h hjp1
          · exact h
        have hjk_le : j ≤ k₀ := by
          by_contra hnl
          have hbj7 : bucket j = 7 := by
            dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hju_gt.ne',
              ite_of_neg (by omega : j ≠ k₀), ite_of_neg hjv, ite_of_neg (by omega : ¬ j < k₀)]
            by_cases h8 : j < v
            · rw [ite_of_pos h8, ite_of_pos hjp2]
            · rw [ite_of_neg h8]
          have := hb_lt i hi; omega
        rcases lt_or_eq_of_le hjk_le with hjk | rfl
        · have hj_ne_fu : (f j).node ≠ (f u).node := by
            intro heq
            have hbj5 : bucket j = 5 := by
              dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hju_gt.ne', ite_of_neg hjk.ne,
                ite_of_neg hjv, ite_of_pos hjk, ite_of_pos hjp2, ite_of_pos heq]
            have hbi_le5 : bucket i ≤ 5 := by
              have hik : i < k₀ := by omega
              dsimp [bucket]; by_cases h1 : i < u
              · rw [ite_of_pos h1]; decide
              · rw [ite_of_neg h1]; by_cases h2 : i = u
                · rw [ite_of_pos h2]; decide
                · rw [ite_of_neg h2, ite_of_neg hik.ne, ite_of_neg (by omega : i ≠ v),
                    ite_of_pos hik]
                  split_ifs <;> decide
            omega
          have hbj2 : bucket j = 2 := by
            dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hju_gt.ne', ite_of_neg hjk.ne,
              ite_of_neg hjv, ite_of_pos hjk, ite_of_pos hjp2, ite_of_neg hj_ne_fu]
          have hiu_gt : u < i := by
            by_contra hle; rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hle) with h1 | heq
            · have : bucket i = 0 := by dsimp [bucket]; rw [ite_of_pos h1]
              omega
            · have : bucket i = 1 := by
                subst heq; dsimp [bucket]; rw [ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl]
              omega
          have hik : i < k₀ := by omega
          have hip2 : i ∈ p₂ := by
            by_contra hnp2
            have : bucket i = 0 := by
              dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hiu_gt.ne',
                ite_of_neg hik.ne, ite_of_neg (by omega : i ≠ v), ite_of_pos hik, ite_of_neg hnp2]
            omega
          have hi_eq_fu : (f i).node = (f u).node := by
            by_contra hne
            have : bucket i = 2 := by
              dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hiu_gt.ne',
                ite_of_neg hik.ne, ite_of_neg (by omega : i ≠ v), ite_of_pos hik,
                ite_of_pos hip2, ite_of_neg hne]
            omega
          have hind_iv : Indep T (f i) (f v) :=
            hsp.indep (by omega) (by rw [hπ]; exact precedes_v_right hip2)
          have hind_jv : Indep T (f j) (f v) :=
            hsp.indep (by omega) (by rw [hπ]; exact precedes_v_right hjp2)
          have hfie : (f i).inType = .empty ∧ (f i).outType = .empty :=
            caseB_indep_fv_of_lt hfnd (hi_eq_fu ▸ hlt_fvfu) hind_iv
          have hne_ij : (f i).node ≠ (f j).node := fun heq ↦ hj_ne_fu (heq.symm.trans hi_eq_fu)
          rcases node_lt_trichotomy T hne_ij with hinc' | hlt_ij | hlt_ji
          · exact indep_iff.mpr ⟨hne_ij, Or.inl hinc'⟩
          · have hfje : (f j).inType = .empty ∧ (f j).outType = .empty :=
              caseB_indep_fv_of_lt hfnd (T.lt_trans (hi_eq_fu ▸ hlt_fvfu) hlt_ij) hind_jv
            exact indep_iff.mpr ⟨hne_ij, Or.inr (Or.inl ⟨hlt_ij, Or.inr hfje⟩)⟩
          · exact indep_iff.mpr ⟨hne_ij, Or.inr (Or.inr ⟨hlt_ji, Or.inr hfie⟩)⟩
        · have hbk3 : bucket k₀ = 3 := by
            dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg huk.ne', ite_of_pos rfl]
          have hiu_gt : u < i := by
            by_contra hle; rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hle) with h1 | heq
            · have : bucket i = 0 := by dsimp [bucket]; rw [ite_of_pos h1]
              omega
            · have : bucket i = 1 := by
                subst heq; dsimp [bucket]; rw [ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl]
              omega
          have hip2 : i ∈ p₂ := by
            by_contra hnp2
            have : bucket i = 0 := by
              dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hiu_gt.ne', ite_of_neg hij.ne,
                ite_of_neg (by omega : i ≠ v), ite_of_pos hij, ite_of_neg hnp2]
            omega
          have hi_eq_fu : (f i).node = (f u).node := by
            by_contra hne
            have : bucket i = 2 := by
              dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hiu_gt.ne', ite_of_neg hij.ne,
                ite_of_neg (by omega : i ≠ v), ite_of_pos hij, ite_of_pos hip2, ite_of_neg hne]
            omega
          rw [hf_k0]
          have hinc' : T.IndepNodes (f i).node ω.node :=
            T.indepNodes_symm (hi_eq_fu ▸ hinc)
          exact indep_iff.mpr ⟨fun h ↦ (T.indepNodes_iff.mp hinc').1 (h ▸ T.le_refl _),
            Or.inl hinc'⟩
  have hk₀_cross : ∀ m ∈ s, m ≠ k₀ →
      (m < k₀ ∧ bucket k₀ ≤ bucket m ∨ k₀ < m ∧ bucket m ≤ bucket k₀) →
      Indep T σ (f m) ∧ Indep T τ (f m) := by
    intro m _ hne hcross
    have hk3 : bucket k₀ = 3 := by
      dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg huk.ne', ite_of_pos rfl]
    rw [hk3] at hcross
    rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hmu_gt : u < m := by
        by_contra hle; rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hle) with hlt | heq
        · have : bucket m = 0 := by dsimp [bucket]; rw [ite_of_pos hlt]
          omega
        · have : bucket m = 1 := by
            subst heq; dsimp [bucket]; rw [ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl]
          omega
      have hmp2 : m ∈ p₂ := by
        by_contra hnp2
        have : bucket m = 0 := by
          dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hmu_gt.ne', ite_of_neg hne,
            ite_of_neg (by omega : m ≠ v), ite_of_pos h1, ite_of_neg hnp2]
        omega
      have hm_eq_fu : (f m).node = (f u).node := by
        by_contra hne'
        have : bucket m = 2 := by
          dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hmu_gt.ne', ite_of_neg hne,
            ite_of_neg (by omega : m ≠ v), ite_of_pos h1, ite_of_pos hmp2, ite_of_neg hne']
        omega
      have hinc' : T.IndepNodes σ.node (f m).node := hm_eq_fu ▸ hinc
      exact ⟨indep_iff.mpr ⟨fun h ↦ (T.indepNodes_iff.mp hinc').1 (h ▸ T.le_refl _), Or.inl hinc'⟩,
        indep_iff.mpr ⟨fun h ↦ (T.indepNodes_iff.mp hinc').1 ((hnode ▸ h) ▸ T.le_refl _),
          Or.inl (hnode ▸ hinc')⟩⟩
    · have hge4 : 4 ≤ bucket m := by
        dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg hne]
        by_cases h4 : m = v
        · rw [ite_of_pos h4]; decide
        · rw [ite_of_neg h4, ite_of_neg (Nat.not_lt.mpr h1.le)]
          by_cases h8 : m < v
          · rw [ite_of_pos h8]; split_ifs <;> decide
          · rw [ite_of_neg h8]; decide
      omega
  have hsw := swapStar_bucket_expand pre post σ τ hsp 8 bucket hb_lt hbucket hk₀_cross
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
              · rw [ite_of_pos h5]; by_cases h6 : m ∈ p₂
                · rw [ite_of_pos h6]; by_cases h7 : (f m).node = (f u).node
                  · rw [ite_of_pos h7]; exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h h2⟩
                  · rw [ite_of_neg h7]; exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h h2⟩
                · rw [ite_of_neg h6]; exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h h2⟩
              · rw [ite_of_neg h5]; by_cases h8 : m < v
                · rw [ite_of_pos h8]; by_cases h9 : m ∈ p₂
                  · rw [ite_of_pos h9]; exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h h2⟩
                  · rw [ite_of_neg h9]; exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h h2⟩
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
              · rw [ite_of_pos h5]; by_cases h6 : m ∈ p₂
                · rw [ite_of_pos h6]; by_cases h7 : (f m).node = (f u).node
                  · rw [ite_of_pos h7]; exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h h3⟩
                  · rw [ite_of_neg h7]; exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h h3⟩
                · rw [ite_of_neg h6]; exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h h3⟩
              · rw [ite_of_neg h5]; by_cases h8 : m < v
                · rw [ite_of_pos h8]; by_cases h9 : m ∈ p₂
                  · rw [ite_of_pos h9]; exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h h3⟩
                  · rw [ite_of_neg h9]; exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h h3⟩
                · rw [ite_of_neg h8]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h3⟩
  have hfv : s.filter (fun i ↦ decide (bucket i = 6)) = [v] :=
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
              · rw [ite_of_pos h5]; by_cases h6 : m ∈ p₂
                · rw [ite_of_pos h6]; by_cases h7 : (f m).node = (f u).node
                  · rw [ite_of_pos h7]; exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h h4⟩
                  · rw [ite_of_neg h7]; exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h h4⟩
                · rw [ite_of_neg h6]; exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h h4⟩
              · rw [ite_of_neg h5]; by_cases h8 : m < v
                · rw [ite_of_pos h8]; by_cases h9 : m ∈ p₂
                  · rw [ite_of_pos h9]; exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h h4⟩
                  · rw [ite_of_neg h9]; exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h h4⟩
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
      List.getElem_append_right (Nat.le_succ _)]
    simp [Nat.add_sub_cancel_left]
  have hr8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  change Relation.ReflTransGen (SwapStep T) (pre ++ [σ, τ] ++ post)
    ((((List.range 8).flatMap (fun b ↦ s.filter (fun i ↦ decide (bucket i = b)))).flatMap
      ins).map g) at hsw
  rw [hr8] at hsw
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
    have hmp2 : m ∈ p₂ := by
      by_contra hnp2; dsimp [bucket] at hmb
      rw [ite_of_neg (by omega), ite_of_neg hmu.ne', ite_of_neg hmk.ne,
        ite_of_neg (by omega : m ≠ v), ite_of_pos hmk, ite_of_neg hnp2] at hmb
      omega
    have hm_ne_fu : (f m).node ≠ (f u).node := by
      intro heq; dsimp [bucket] at hmb
      rw [ite_of_neg (by omega), ite_of_neg hmu.ne', ite_of_neg hmk.ne,
        ite_of_neg (by omega : m ≠ v), ite_of_pos hmk, ite_of_pos hmp2, ite_of_pos heq] at hmb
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
    exact caseB_indep_or_break_fu hfnd hlt_fvfu hm_ne_fu.symm
      (hsp.indep (by omega) (by rw [hπ]; exact precedes_v_right hmp2))
  have hB₄ : ∀ y ∈ ((s.filter (fun i ↦ decide (bucket i = 4))).flatMap ins).map g,
      Indep T (f u) y := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨m, hm, hzm⟩ := List.mem_flatMap.mp hz
    have hmb : m ∈ s ∧ bucket m = 4 := by simpa using hm
    have hkm : k₀ < m := by
      by_contra hnl; dsimp [bucket] at hmb
      by_cases h1 : m < u
      · rw [ite_of_pos h1] at hmb; omega
      · rw [ite_of_neg h1] at hmb; by_cases h2 : m = u
        · rw [ite_of_pos h2] at hmb; omega
        · rw [ite_of_neg h2] at hmb; by_cases h3 : m = k₀
          · rw [ite_of_pos h3] at hmb; omega
          · rw [ite_of_neg h3, ite_of_neg (by omega : m ≠ v),
              ite_of_pos (by omega : m < k₀)] at hmb
            by_cases h5 : m ∈ p₂
            · rw [ite_of_pos h5] at hmb
              by_cases h6 : (f m).node = (f u).node <;>
                [rw [ite_of_pos h6] at hmb; rw [ite_of_neg h6] at hmb] <;> omega
            · rw [ite_of_neg h5] at hmb; omega
    have hmv : m < v := by
      by_contra hnl; dsimp [bucket] at hmb
      rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg hkm.ne'] at hmb
      by_cases h4 : m = v
      · rw [ite_of_pos h4] at hmb; omega
      · rw [ite_of_neg h4, ite_of_neg (Nat.not_lt.mpr hkm.le), ite_of_neg hnl] at hmb; omega
    have hmp2 : m ∉ p₂ := fun hmem ↦ by
      dsimp [bucket] at hmb
      rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg hkm.ne', ite_of_neg hmv.ne,
        ite_of_neg (Nat.not_lt.mpr hkm.le), ite_of_pos hmv, ite_of_pos hmem] at hmb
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
      rw [List.getElem_append_right h1, List.getElem_append_right h2]; congr 1; simp
    rw [hgm]
    exact hsp.indep (by omega) (by rw [hπ]; exact precedes_left_u hmp1)
  have hB₅ : ∀ y ∈ ((s.filter (fun i ↦ decide (bucket i = 5))).flatMap ins).map g,
      Indep T y (f v) := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨m, hm, hzm⟩ := List.mem_flatMap.mp hz
    have hmb : m ∈ s ∧ bucket m = 5 := by simpa using hm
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
    have hmp2 : m ∈ p₂ := by
      by_contra hnp2; dsimp [bucket] at hmb
      rw [ite_of_neg (by omega), ite_of_neg hmu.ne', ite_of_neg hmk.ne,
        ite_of_neg (by omega : m ≠ v), ite_of_pos hmk, ite_of_neg hnp2] at hmb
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
  exact caseB_push_fu_right_pull_fv_left σ τ (f u) (f v) hnode hbc hinc
    (L₁ := ((s.filter (fun i ↦ decide (bucket i = 0))).flatMap ins).map g)
    (B₂ := ((s.filter (fun i ↦ decide (bucket i = 2))).flatMap ins).map g)
    (B₄ := ((s.filter (fun i ↦ decide (bucket i = 4))).flatMap ins).map g)
    (B₅ := ((s.filter (fun i ↦ decide (bucket i = 5))).flatMap ins).map g)
    (L₂ := ((s.filter (fun i ↦ decide (bucket i = 7))).flatMap ins).map g)
    (by simpa [List.append_assoc] using hsw) hB₂ hB₄ hB₅

end RewritingContractionCaseB3Indep

end

end Papers.arxiv_2110_06313
