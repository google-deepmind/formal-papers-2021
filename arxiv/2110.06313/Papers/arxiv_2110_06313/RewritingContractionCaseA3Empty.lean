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
# Case A (`u < k₀ < v`, `k₀ ∈ p₂`) Transient Empty Subcase

This module formalizes the `(f v).inType = .empty ∧ (f v).outType = .empty` subcase of
`u < k₀ < v` with `k₀ ∈ p₂` in Case A (`σ.inType = .dir ∧ τ.outType = .dir`) of Theorem
`` of *Algebra of Data Reconciliation* (`arXiv:2110.06313v3`) under standard
Lean axioms.

## Main declarations

* `caseA_ukv_p2_empty`.

## Source correspondence

* Contraction preservation step in Theorem `` (Case A, `u < k₀ < v`,
  `k₀ ∈ p₂`, empty `(f v)`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2110_06313

public section

universe u v w z

section RewritingContractionCaseA3Empty

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

private theorem indep_or_break_of_empty_right_of_indep_fu {T : NodeStructure N}
    {fu y fv : Command N D F E}
    (hvi : fv.inType = .empty) (hvo : fv.outType = .empty)
    (hfuy : Indep T fu y) (hbc : BreakCond T fu fv) :
    Indep T y fv ∨ BreakCond T y fv := by
  by_cases hind : Indep T y fv
  · exact Or.inl hind
  · right
    rw [breakCond_iff]
    by_cases hne : y.node = fv.node
    · refine Or.inl ⟨hne, fun htp ↦ ?_⟩
      have hyo : y.outType = .empty := by rw [htp, hvi]
      rcases indep_iff.mp hfuy with ⟨hne_fy, hbody⟩
      have hne_fv : fu.node ≠ fv.node := hne ▸ hne_fy
      apply hbc.not_indep
      refine indep_iff.mpr ⟨hne_fv, ?_⟩
      rcases hbody with hinc | ⟨hlt, hty⟩ | ⟨hlt, hty⟩
      · exact Or.inl (hne ▸ hinc)
      · rcases hty with hfd | ⟨_, _⟩
        · exact Or.inr (Or.inl ⟨hne ▸ hlt, Or.inl hfd⟩)
        · exact Or.inr (Or.inl ⟨hne ▸ hlt, Or.inr ⟨hvi, hvo⟩⟩)
      · rcases hty with ⟨_, h2⟩ | hfe
        · rw [hyo] at h2; cases h2
        · exact Or.inr (Or.inr ⟨hne ▸ hlt, Or.inr hfe⟩)
    · refine Or.inr ⟨hne, fun hord ↦ ?_, hind⟩
      rcases orderRel_iff.mp hord with ⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, h2 | h2⟩
      · rw [hvi] at h1; cases h1
      · rw [hvo] at h2; cases h2
      · rw [hvo] at h2; cases h2

private theorem caseA_ukv_p2_empty_push {T : NodeStructure N}
    {l : List (Command N D F E)} (σ τ : Command N D F E) {fu fv : Command N D F E}
    (hvi : fv.inType = .empty) (hvo : fv.outType = .empty)
    (hbc : BreakCond T fu fv)
    (hind_σ : Indep T σ fv) (hind_τ : Indep T τ fv)
    {L₁ B₂ B₄ L₂ : List (Command N D F E)}
    (hsw : Relation.ReflTransGen (SwapStep T) l
      (L₁ ++ [fu] ++ B₂ ++ [σ, τ] ++ B₄ ++ [fv] ++ L₂))
    (hB₂ : ∀ y ∈ B₂, Indep T y fv) (hB₄ : ∀ y ∈ B₄, Indep T fu y) :
    Wequiv T (listW l) 0 := by
  induction B₄ using List.reverseRecOn generalizing L₂ with
  | nil =>
    have h1 : Relation.ReflTransGen (SwapStep T) l
        (L₁ ++ [fu] ++ B₂ ++ [σ] ++ [fv, τ] ++ L₂) :=
      hsw.tail (by simpa [List.append_assoc] using
        SwapStep.swap (L₁ ++ [fu] ++ B₂ ++ [σ]) L₂ hind_τ)
    have h2 : Relation.ReflTransGen (SwapStep T) l
        (L₁ ++ [fu] ++ B₂ ++ [fv] ++ [σ, τ] ++ L₂) :=
      h1.tail (by simpa [List.append_assoc] using
        SwapStep.swap (L₁ ++ [fu] ++ B₂) (τ :: L₂) hind_σ)
    have h2' : Relation.ReflTransGen (SwapStep T) l
        ((L₁ ++ [fu]) ++ (B₂ ++ [fv] ++ ([σ, τ] ++ L₂))) := by
      simpa [List.append_assoc] using h2
    have hstep : Relation.ReflTransGen (SwapStep T)
        ((L₁ ++ [fu]) ++ (B₂ ++ [fv] ++ ([σ, τ] ++ L₂)))
        ((L₁ ++ [fu]) ++ (fv :: B₂ ++ ([σ, τ] ++ L₂))) := by
      simpa using swapStar_congr_mid (L₁ ++ [fu]) []
        (swapStar_pull_left B₂ ([σ, τ] ++ L₂) hB₂)
    exact wequiv_zero_of_swap_break (h2'.trans hstep)
      (p := L₁) (q := B₂ ++ [σ, τ] ++ L₂) (by simp [List.append_assoc]) hbc
  | append_singleton B₄' y ih =>
    have hfuy : Indep T fu y := hB₄ y (by simp)
    rcases indep_or_break_of_empty_right_of_indep_fu hvi hvo hfuy hbc with hind | hby
    · have hsw' : Relation.ReflTransGen (SwapStep T) l
          (L₁ ++ [fu] ++ B₂ ++ [σ, τ] ++ B₄' ++ [fv] ++ (y :: L₂)) :=
        hsw.tail (by simpa [List.append_assoc] using
          SwapStep.swap (L₁ ++ [fu] ++ B₂ ++ [σ, τ] ++ B₄') L₂ hind)
      exact ih (by simpa [List.append_assoc] using hsw')
        (fun z hz ↦ hB₄ z (List.mem_append_left [y] hz))
    · exact wequiv_zero_of_swap_break hsw
        (p := L₁ ++ [fu] ++ B₂ ++ [σ, τ] ++ B₄') (q := L₂) (by simp [List.append_assoc]) hby

theorem caseA_ukv_p2_empty {T : NodeStructure N}
    (pre post : List (Command N D F E)) (σ τ : Command N D F E) {π p₁ p₂ : List ℕ} {u v : ℕ}
    (hnode : σ.node = τ.node) (hτo : τ.outType = .dir)
    (hsp : SwapPerm T
      (fun i ↦ (pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD i σ)
      (List.range (pre.length + 1 + post.length)) π)
    (hπ : π = p₁ ++ [u, v] ++ p₂) (huk : u < pre.length) (hkv : pre.length < v)
    (hv_len : v < pre.length + 1 + post.length) (hk₀_p2 : pre.length ∈ p₂)
    (hbc : BreakCond T
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD u σ)
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD v σ))
    (hvi : ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD v σ).inType =
      .empty)
    (hvo : ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD v σ).outType =
      .empty) :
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
    else if m = v then 5
    else if m < k₀ then if m ∈ p₁ then 0 else 2
    else if m < v then if m ∈ p₁ then if T.lt σ.node (f m).node then 4 else 0 else 6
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
              · rw [ite_of_neg h6]; decide
            · rw [ite_of_neg h5]; by_cases h7 : m < v
              · rw [ite_of_pos h7]; by_cases h8 : m ∈ p₁
                · rw [ite_of_pos h8]; by_cases h9 : T.lt σ.node (f m).node
                  · rw [ite_of_pos h9]; decide
                  · rw [ite_of_neg h9]; decide
                · rw [ite_of_neg h8]; decide
              · rw [ite_of_neg h7]; decide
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
  have hk₀_np1 : k₀ ∉ p₁ := fun hmem ↦ by
    have hnd' := hnd
    rw [List.nodup_append] at hnd'
    exact hnd'.2.2 k₀ (List.mem_append_left [u, v] hmem) k₀ hk₀_p2 rfl
  have hp1_bucket : ∀ m ∈ p₁,
      bucket m =
        if m < k₀ then 0 else if m < v then if T.lt σ.node (f m).node then 4 else 0 else 6 := by
    intro m hm
    have hmu : m ≠ u := fun h ↦ hu_np1 (h ▸ hm)
    have hmv : m ≠ v := fun h ↦ hv_np1 (h ▸ hm)
    have hmk : m ≠ k₀ := fun h ↦ hk₀_np1 (h ▸ hm)
    dsimp [bucket]
    by_cases h1 : m < u
    · rw [ite_of_pos h1, ite_of_pos (by omega : m < k₀)]
    · rw [ite_of_neg h1, ite_of_neg hmu, ite_of_neg hmk, ite_of_neg hmv]
      by_cases h5 : m < k₀
      · rw [ite_of_pos h5, ite_of_pos hm, ite_of_pos h5]
      · rw [ite_of_neg h5, ite_of_neg h5]
        by_cases h7 : m < v
        · rw [ite_of_pos h7, ite_of_pos hm, ite_of_pos h7]
        · rw [ite_of_neg h7, ite_of_neg h7]
  have hind_vω : Indep T (f v) ω := by
    rw [← hf_k0]; exact (hsp.indep hkv (by rw [hπ]; exact precedes_v_right hk₀_p2)).symm
  have hbucket : ∀ i ∈ s, ∀ j ∈ s, i < j → Precedes π i j → bucket j < bucket i →
      Indep T (f i) (f j) := by
    intro i hi j hj hij hp_ij hbj
    by_cases hjp1 : j ∈ p₁
    · have hip1 : i ∈ p₁ := precedes_asymm_of_mem_pair hnd (hπ ▸ hp_ij) hjp1
      have hbi := hp1_bucket i hip1
      have hbj' := hp1_bucket j hjp1
      have hjv : j < v := by
        by_contra hnv
        rw [ite_of_neg (by omega), ite_of_neg hnv] at hbj'
        have : bucket i ≤ 6 := by rw [hbi]; split_ifs <;> decide
        omega
      have hjk : k₀ < j := by
        have : j ≠ k₀ := fun h ↦ hk₀_np1 (h ▸ hjp1)
        by_contra hnk; have hjk_lt : j < k₀ := by omega
        rw [ite_of_pos hjk_lt] at hbj'
        rw [ite_of_pos (lt_trans hij hjk_lt)] at hbi
        omega
      have hik : k₀ < i := by
        have : i ≠ k₀ := fun h ↦ hk₀_np1 (h ▸ hip1)
        by_contra hni; have hik_lt : i < k₀ := by omega
        rw [ite_of_pos hik_lt] at hbi
        omega
      have hiv : i < v := lt_trans hij hjv
      have hlt_i : T.lt σ.node (f i).node := by
        by_contra hni
        rw [ite_of_neg (by omega), ite_of_pos hiv, ite_of_neg hni] at hbi
        omega
      have hnlt_j : ¬ T.lt σ.node (f j).node := fun hlj ↦ by
        rw [ite_of_neg (by omega), ite_of_pos hiv, ite_of_pos hlt_i] at hbi
        rw [ite_of_neg (by omega), ite_of_pos hjv, ite_of_pos hlj] at hbj'
        omega
      have hind_jω : Indep T (f j) ω := by
        rw [← hf_k0]
        exact (hsp.indep hjk (by rw [hπ]; exact precedes_left_right hjp1 hk₀_p2)).symm
      exact (caseA_indep_of_not_lt_omega hτo hind_jω hnlt_j hlt_i).symm
    · have hj_ne_u : j ≠ u := fun hju ↦ by
        subst j
        have : bucket i = 0 := by dsimp [bucket]; rw [ite_of_pos hij]
        omega
      have hju_gt : u < j := by
        by_contra hle
        have hlt : j < u := lt_of_le_of_ne (Nat.not_lt.mp hle) hj_ne_u
        have : bucket j = 0 := by dsimp [bucket]; rw [ite_of_pos hlt]
        have : bucket i = 0 := by dsimp [bucket]; rw [ite_of_pos (lt_trans hij hlt)]
        omega
      by_cases hjv : j = v
      · subst j
        have hbv : bucket v = 5 := by
          dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hju_gt.ne', ite_of_neg hkv.ne',
            ite_of_pos rfl]
        have hbi6 : bucket i = 6 := by have := hb_lt i hi; omega
        have hip2_not : i ∉ p₂ := fun hip2 ↦
          Precedes.asymm_of_nodup hnd (hπ ▸ hp_ij) (precedes_v_right hip2)
        have hik_ne : i ≠ k₀ := fun h ↦ hip2_not (h ▸ hk₀_p2)
        have hiu_ne : i ≠ u := fun heq ↦ by
          subst i
          have : bucket u = 1 := by
            dsimp [bucket]; rw [ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl]
          omega
        have hip1 : i ∈ p₁ := by
          by_contra hni; exact hip2_not (hp_mem_p2 i hi hiu_ne hij.ne hni)
        have hki : k₀ < i := by
          by_contra hni
          rw [hp1_bucket i hip1, ite_of_pos (lt_of_le_of_ne (Nat.not_lt.mp hni) hik_ne)] at hbi6
          omega
        rw [hp1_bucket i hip1, ite_of_neg (by omega), ite_of_pos hij] at hbi6
        split_ifs at hbi6; omega
      · have hjk_lt : j < k₀ := by
          by_contra hnl
          by_cases hjk : j = k₀
          · have hbj3 : bucket j = 3 := by
              dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hju_gt.ne', ite_of_pos hjk]
            have hlt_k0 : ∀ m, m < k₀ → bucket m ≤ 2 := fun m hm ↦ by
              dsimp [bucket]; by_cases h1 : m < u
              · rw [ite_of_pos h1]; decide
              · rw [ite_of_neg h1]; by_cases h2 : m = u
                · rw [ite_of_pos h2]; decide
                · rw [ite_of_neg h2, ite_of_neg hm.ne, ite_of_neg (by omega), ite_of_pos hm]
                  split_ifs <;> decide
            have := hlt_k0 i (by omega)
            omega
          · have hbj6 : bucket j = 6 := by
              dsimp [bucket]
              rw [ite_of_neg (by omega), ite_of_neg hju_gt.ne', ite_of_neg hjk, ite_of_neg hjv,
                ite_of_neg hnl]
              by_cases h7 : j < v
              · rw [ite_of_pos h7, ite_of_neg hjp1]
              · rw [ite_of_neg h7]
            have := hb_lt i hi; omega
        have hbj2 : bucket j = 2 := by
          dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hju_gt.ne', ite_of_neg hjk_lt.ne,
            ite_of_neg (by omega), ite_of_pos hjk_lt, ite_of_neg hjp1]
        have hlt_k0 : ∀ m, m < k₀ → bucket m ≤ 2 := fun m hm ↦ by
          dsimp [bucket]; by_cases h1 : m < u
          · rw [ite_of_pos h1]; decide
          · rw [ite_of_neg h1]; by_cases h2 : m = u
            · rw [ite_of_pos h2]; decide
            · rw [ite_of_neg h2, ite_of_neg hm.ne, ite_of_neg (by omega), ite_of_pos hm]
              split_ifs <;> decide
        have := hlt_k0 i (by omega); omega
  have hk₀_cross : ∀ m ∈ s, m ≠ k₀ →
      (m < k₀ ∧ bucket k₀ ≤ bucket m ∨ k₀ < m ∧ bucket m ≤ bucket k₀) →
      Indep T σ (f m) ∧ Indep T τ (f m) := by
    intro m _ hne hcross
    have hk3 : bucket k₀ = 3 := by
      dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg huk.ne', ite_of_pos rfl]
    rw [hk3] at hcross
    rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hlt_k0 : bucket m ≤ 2 := by
        dsimp [bucket]; by_cases h1' : m < u
        · rw [ite_of_pos h1']; decide
        · rw [ite_of_neg h1']; by_cases h2' : m = u
          · rw [ite_of_pos h2']; decide
          · rw [ite_of_neg h2', ite_of_neg hne, ite_of_neg (by omega), ite_of_pos h1]
            split_ifs <;> decide
      omega
    · have hmv : m < v := by
        by_contra hnl
        dsimp [bucket] at h2
        rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg hne] at h2
        by_cases h4 : m = v
        · rw [ite_of_pos h4] at h2; omega
        · rw [ite_of_neg h4, ite_of_neg (Nat.not_lt.mpr h1.le), ite_of_neg hnl] at h2; omega
      have hmp1 : m ∈ p₁ := by
        by_contra hnp1
        have : bucket m = 6 := by
          dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg hne,
            ite_of_neg hmv.ne, ite_of_neg (Nat.not_lt.mpr h1.le), ite_of_pos hmv, ite_of_neg hnp1]
        omega
      have hnlt_m : ¬ T.lt σ.node (f m).node := fun hlt ↦ by
        have : bucket m = 4 := by
          dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg hne,
            ite_of_neg hmv.ne, ite_of_neg (Nat.not_lt.mpr h1.le), ite_of_pos hmv,
            ite_of_pos hmp1, ite_of_pos hlt]
        omega
      have hind_ωm : Indep T ω (f m) := by
        rw [← hf_k0]
        exact hsp.indep h1 (by rw [hπ]; exact precedes_left_right hmp1 hk₀_p2)
      exact caseA_indep_of_not_badA hnode hτo hind_ωm (fun h ↦ hnlt_m (badA_iff.mp h).1)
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
                · rw [ite_of_neg h6]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
              · rw [ite_of_neg h5]; by_cases h7 : m < v
                · rw [ite_of_pos h7]; by_cases h8 : m ∈ p₁
                  · rw [ite_of_pos h8]; by_cases h9 : T.lt σ.node (f m).node
                    · rw [ite_of_pos h9]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
                    · rw [ite_of_neg h9]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
                  · rw [ite_of_neg h8]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
                · rw [ite_of_neg h7]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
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
                · rw [ite_of_neg h6]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h3⟩
              · rw [ite_of_neg h5]; by_cases h7 : m < v
                · rw [ite_of_pos h7]; by_cases h8 : m ∈ p₁
                  · rw [ite_of_pos h8]; by_cases h9 : T.lt σ.node (f m).node
                    · rw [ite_of_pos h9]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h3⟩
                    · rw [ite_of_neg h9]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h3⟩
                  · rw [ite_of_neg h8]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h3⟩
                · rw [ite_of_neg h7]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h3⟩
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
                · rw [ite_of_neg h6]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h4⟩
              · rw [ite_of_neg h5]; by_cases h7 : m < v
                · rw [ite_of_pos h7]; by_cases h8 : m ∈ p₁
                  · rw [ite_of_pos h8]; by_cases h9 : T.lt σ.node (f m).node
                    · rw [ite_of_pos h9]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h4⟩
                    · rw [ite_of_neg h9]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h4⟩
                  · rw [ite_of_neg h8]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h4⟩
                · rw [ite_of_neg h7]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h4⟩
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
              by_cases h7 : m < v
              · rw [ite_of_pos h7] at hmb; by_cases h8 : m ∈ p₁
                · rw [ite_of_pos h8] at hmb; by_cases h9 : T.lt σ.node (f m).node
                  · rw [ite_of_pos h9] at hmb; omega
                  · rw [ite_of_neg h9] at hmb; omega
                · rw [ite_of_neg h8] at hmb; omega
              · rw [ite_of_neg h7] at hmb; omega
    have hmu_gt : u < m := by
      by_contra hle; rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hle) with hlt | heq
      · have : bucket m = 0 := by dsimp [bucket]; rw [ite_of_pos hlt]
        omega
      · have : bucket m = 1 := by
          subst heq; dsimp [bucket]; rw [ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl]
        omega
    have hmp1 : m ∉ p₁ := fun hmem ↦ by
      rw [hp1_bucket m hmem, ite_of_pos hmk] at hmb; omega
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
    exact hsp.indep (by omega) (by rw [hπ]; exact precedes_v_right hmp2)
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
          dsimp [bucket]; by_cases h1 : m < u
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
      rw [List.getElem_append_right h1, List.getElem_append_right h2]
      congr 1; simp
    rw [hgm]
    exact hsp.indep (by omega) (by rw [hπ]; exact precedes_left_u hmp1)
  change BreakCond T (f u) (f v) at hbc
  change (f v).inType = .empty at hvi
  change (f v).outType = .empty at hvo
  obtain ⟨hind_σv, hind_τv⟩ := caseA_indep_of_not_badA hnode hτo hind_vω.symm
    (fun h ↦ (badA_iff.mp h).2 ⟨hvi, hvo⟩)
  exact caseA_ukv_p2_empty_push σ τ (fu := f u) (fv := f v) hvi hvo hbc hind_σv hind_τv
    (L₁ := ((s.filter (fun i ↦ decide (bucket i = 0))).flatMap ins).map g)
    (B₂ := ((s.filter (fun i ↦ decide (bucket i = 2))).flatMap ins).map g)
    (B₄ := ((s.filter (fun i ↦ decide (bucket i = 4))).flatMap ins).map g)
    (L₂ := ((s.filter (fun i ↦ decide (bucket i = 6))).flatMap ins).map g)
    (by simpa [List.append_assoc] using hsw) hB₂ hB₄

end RewritingContractionCaseA3Empty

end

end Papers.arxiv_2110_06313
