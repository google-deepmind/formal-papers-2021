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

/-!
# Case A (`u < k₀ < v`, `k₀ ∈ p₁`) Transient Empty Subcase

This module formalizes the `(f u).inType = .empty ∧ (f u).outType = .empty` subcase of
`u < k₀ < v` with `k₀ ∈ p₁` in Case A (`σ.inType = .dir ∧ τ.outType = .dir`) of Theorem
`` of *Algebra of Data Reconciliation* (`arXiv:2110.06313v3`) under standard
Lean axioms.

## Main declarations

* `caseA_ukv_p1_empty`.

## Source correspondence

* Contraction preservation step in Theorem `` (Case A, `u < k₀ < v`,
  `k₀ ∈ p₁`, empty `(f u)`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2110_06313

public section

universe u v w z

section RewritingContractionCaseA2Empty

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

private theorem indep_or_break_of_empty_of_indep_fv {T : NodeStructure N}
    {x y fv : Command N D F E}
    (hxi : x.inType = .empty) (hxo : x.outType = .empty)
    (hyfv : Indep T y fv) (hbc : BreakCond T x fv) :
    Indep T x y ∨ BreakCond T x y := by
  by_cases hind : Indep T x y
  · exact Or.inl hind
  · right
    rw [breakCond_iff]
    by_cases hne : x.node = y.node
    · refine Or.inl ⟨hne, fun htp ↦ ?_⟩
      have hyi : y.inType = .empty := by rw [← htp, hxo]
      rcases indep_iff.mp hyfv with ⟨hne_yf, hbody⟩
      have hne_xf : x.node ≠ fv.node := hne ▸ hne_yf
      apply hbc.not_indep
      refine indep_iff.mpr ⟨hne_xf, ?_⟩
      rcases hbody with hinc | ⟨hlt, hty⟩ | ⟨hlt, hty⟩
      · exact Or.inl (hne ▸ hinc)
      · rcases hty with ⟨hy_d, _⟩ | hfve
        · rw [hyi] at hy_d; cases hy_d
        · exact Or.inr (Or.inl ⟨hne ▸ hlt, Or.inr hfve⟩)
      · rcases hty with hfvd | ⟨_, _⟩
        · exact Or.inr (Or.inr ⟨hne ▸ hlt, Or.inl hfvd⟩)
        · exact Or.inr (Or.inr ⟨hne ▸ hlt, Or.inr ⟨hxi, hxo⟩⟩)
    · refine Or.inr ⟨hne, fun hord ↦ ?_, hind⟩
      rcases orderRel_iff.mp hord with ⟨_, h1 | h1, _⟩ | ⟨_, _, h2, _⟩
      · rw [hxi] at h1; cases h1
      · rw [hxi] at h1; cases h1
      · rw [hxo] at h2; cases h2

private theorem caseA_ukv_p1_empty_push {T : NodeStructure N}
    {l : List (Command N D F E)} (σ τ : Command N D F E) {fu fv : Command N D F E}
    (hui : fu.inType = .empty) (huo : fu.outType = .empty)
    (hbc : BreakCond T fu fv)
    (hind_σ : Indep T σ fu) (hind_τ : Indep T τ fu)
    {L₁ B₂ B₄ L₂ : List (Command N D F E)}
    (hsw : Relation.ReflTransGen (SwapStep T) l
      (L₁ ++ [fu] ++ B₂ ++ [σ, τ] ++ B₄ ++ [fv] ++ L₂))
    (hB₂ : ∀ y ∈ B₂, Indep T y fv) (hB₄ : ∀ y ∈ B₄, Indep T fu y) :
    Wequiv T (listW l) 0 := by
  induction B₂ generalizing L₁ with
  | nil =>
    have h1 : Relation.ReflTransGen (SwapStep T) l
        ((L₁ ++ [σ]) ++ [fu, τ] ++ B₄ ++ [fv] ++ L₂) :=
      hsw.tail (by simpa [List.append_assoc] using
        SwapStep.swap L₁ (τ :: B₄ ++ [fv] ++ L₂) hind_σ.symm)
    have h2 : Relation.ReflTransGen (SwapStep T) l
        ((L₁ ++ [σ, τ]) ++ [fu] ++ B₄ ++ [fv] ++ L₂) :=
      h1.tail (by simpa [List.append_assoc] using
        SwapStep.swap (L₁ ++ [σ]) (B₄ ++ [fv] ++ L₂) hind_τ.symm)
    have h2' : Relation.ReflTransGen (SwapStep T) l
        ((L₁ ++ [σ, τ]) ++ fu :: B₄ ++ fv :: L₂) := by
      simpa [List.append_assoc] using h2
    have hstep : Relation.ReflTransGen (SwapStep T)
        ((L₁ ++ [σ, τ]) ++ fu :: B₄ ++ fv :: L₂)
        ((L₁ ++ [σ, τ]) ++ B₄ ++ [fu] ++ fv :: L₂) :=
      swapStar_push_right (L₁ ++ [σ, τ]) B₄ (fv :: L₂) hB₄
    exact wequiv_zero_of_swap_break (h2'.trans hstep) (p := L₁ ++ [σ, τ] ++ B₄) (q := L₂)
      (by simp [List.append_assoc]) hbc
  | cons y B₂' ih =>
    have hyfv : Indep T y fv := hB₂ y (List.mem_cons_self ..)
    rcases indep_or_break_of_empty_of_indep_fv hui huo hyfv hbc with hind | hby
    · have hsw' : Relation.ReflTransGen (SwapStep T) l
          ((L₁ ++ [y]) ++ [fu] ++ B₂' ++ [σ, τ] ++ B₄ ++ [fv] ++ L₂) :=
        hsw.tail (by simpa [List.append_assoc] using
          SwapStep.swap L₁ (B₂' ++ [σ, τ] ++ B₄ ++ [fv] ++ L₂) hind)
      exact ih hsw' (fun z hz ↦ hB₂ z (List.mem_cons_of_mem y hz))
    · exact wequiv_zero_of_swap_break hsw
        (p := L₁) (q := B₂' ++ [σ, τ] ++ B₄ ++ [fv] ++ L₂) (by simp [List.append_assoc]) hby

theorem caseA_ukv_p1_empty {T : NodeStructure N}
    (pre post : List (Command N D F E)) (σ τ : Command N D F E) {π p₁ p₂ : List ℕ} {u v : ℕ}
    (hnode : σ.node = τ.node) (hτo : τ.outType = .dir)
    (hsp : SwapPerm T
      (fun i ↦ (pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD i σ)
      (List.range (pre.length + 1 + post.length)) π)
    (hπ : π = p₁ ++ [u, v] ++ p₂) (huk : u < pre.length) (hkv : pre.length < v)
    (hv_len : v < pre.length + 1 + post.length) (hk₀_p1 : pre.length ∈ p₁)
    (hbc : BreakCond T
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD u σ)
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD v σ))
    (hui : ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD u σ).inType =
      .empty)
    (huo : ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD u σ).outType =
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
    else if m < k₀ then if m ∈ p₁ then 0 else if T.lt σ.node (f m).node then 2 else 6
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
              · rw [ite_of_neg h6]; by_cases h7 : T.lt σ.node (f m).node
                · rw [ite_of_pos h7]; decide
                · rw [ite_of_neg h7]; decide
            · rw [ite_of_neg h5]; by_cases h8 : m < v
              · rw [ite_of_pos h8]; by_cases h9 : m ∈ p₁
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
  have hind_uω : Indep T (f u) ω := by
    rw [← hf_k0]; exact hsp.indep huk (by rw [hπ]; exact precedes_left_u hk₀_p1)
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
        have : bucket u = 1 := by dsimp [bucket]; rw [ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl]
        omega
      have hi_np1 : i ∉ p₁ := fun hip1 ↦ by
        rw [hp1_bucket i hip1] at hbi6
        split_ifs at hbi6 <;> omega
      have hip2 : i ∈ p₂ := hp_mem_p2 i hi hiu_ne hij.ne hi_np1
      exact hsp.indep hij (by rw [hπ]; exact precedes_v_right hip2)
    · have hj_p2 : j ∈ p₂ := hp_mem_p2 j hj hju_gt.ne' hjv hj_np1
      by_cases hjk0 : j = k₀
      · exact absurd (hjk0 ▸ hk₀_p1) hj_np1
      · by_cases hjk_lt : j < k₀
        · by_cases hlt_j : T.lt σ.node (f j).node
          · have hbj2 : bucket j = 2 := by
              dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hju_gt.ne', ite_of_neg hjk0,
                ite_of_neg hjv, ite_of_pos hjk_lt, ite_of_neg hj_np1, ite_of_pos hlt_j]
            have hik_lt : i < k₀ := by omega
            have hi_np1 : i ∉ p₁ := fun hip1 ↦ by
              rw [hp1_bucket i hip1, ite_of_pos hik_lt] at hbj
              omega
            have hiu_gt : u < i := by
              by_contra hle
              rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hle) with hlt | heq
              · have : bucket i = 0 := by dsimp [bucket]; rw [ite_of_pos hlt]
                omega
              · have : bucket u = 1 := by
                  dsimp [bucket]; rw [ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl]
                have : bucket i = 1 := heq.symm ▸ this
                omega
            have hnlt_i : ¬ T.lt σ.node (f i).node := fun hlti ↦ by
              have : bucket i = 2 := by
                dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hiu_gt.ne',
                  ite_of_neg hik_lt.ne, ite_of_neg (by omega), ite_of_pos hik_lt,
                  ite_of_neg hi_np1, ite_of_pos hlti]
              omega
            have hi_p2 : i ∈ p₂ := hp_mem_p2 i hi hiu_gt.ne' (by omega) hi_np1
            have hind_iω : Indep T (f i) ω := by
              rw [← hf_k0]
              exact hsp.indep hik_lt (by rw [hπ]; exact precedes_left_right hk₀_p1 hi_p2)
            exact caseA_indep_of_not_lt_omega hτo hind_iω hnlt_i hlt_j
          · have hbj6 : bucket j = 6 := by
              dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hju_gt.ne', ite_of_neg hjk0,
                ite_of_neg hjv, ite_of_pos hjk_lt, ite_of_neg hj_np1, ite_of_neg hlt_j]
            have := hb_lt i hi
            omega
        · have hbj6 : bucket j = 6 := by
            dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hju_gt.ne', ite_of_neg hjk0,
              ite_of_neg hjv, ite_of_neg hjk_lt]
            by_cases h8 : j < v
            · rw [ite_of_pos h8, ite_of_neg hj_np1]
            · rw [ite_of_neg h8]
          have := hb_lt i hi
          omega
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
        · have : bucket u = 1 := by
            dsimp [bucket]; rw [ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl]
          have : bucket m = 1 := heq.symm ▸ this
          omega
      have hmp1 : m ∉ p₁ := fun hmem ↦ by
        rw [hp1_bucket m hmem, ite_of_pos h1] at h2; omega
      have hnlt_m : ¬ T.lt σ.node (f m).node := fun hlt ↦ by
        have : bucket m = 2 := by
          dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hmu_gt.ne', ite_of_neg hne,
            ite_of_neg (by omega), ite_of_pos h1, ite_of_neg hmp1, ite_of_pos hlt]
        omega
      have hmp2 : m ∈ p₂ := hp_mem_p2 m hm hmu_gt.ne' (by omega) hmp1
      have hind_ωm : Indep T ω (f m) := by
        rw [← hf_k0]
        exact (hsp.indep h1 (by rw [hπ]; exact precedes_left_right hk₀_p1 hmp2)).symm
      exact caseA_indep_of_not_badA hnode hτo hind_ωm (fun h ↦ hnlt_m (badA_iff.mp h).1)
    · have hge4 : 4 ≤ bucket m := by
        dsimp [bucket]
        rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg hne]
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
                · rw [ite_of_neg h6]; by_cases h7 : T.lt σ.node (f m).node
                  · rw [ite_of_pos h7]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
                  · rw [ite_of_neg h7]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
              · rw [ite_of_neg h5]; by_cases h8 : m < v
                · rw [ite_of_pos h8]; by_cases h9 : m ∈ p₁
                  · rw [ite_of_pos h9]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
                  · rw [ite_of_neg h9]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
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
                · rw [ite_of_neg h6]; by_cases h7 : T.lt σ.node (f m).node
                  · rw [ite_of_pos h7]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h3⟩
                  · rw [ite_of_neg h7]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h3⟩
              · rw [ite_of_neg h5]; by_cases h8 : m < v
                · rw [ite_of_pos h8]; by_cases h9 : m ∈ p₁
                  · rw [ite_of_pos h9]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h3⟩
                  · rw [ite_of_neg h9]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h3⟩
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
                · rw [ite_of_neg h6]; by_cases h7 : T.lt σ.node (f m).node
                  · rw [ite_of_pos h7]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h4⟩
                  · rw [ite_of_neg h7]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h4⟩
              · rw [ite_of_neg h5]; by_cases h8 : m < v
                · rw [ite_of_pos h8]; by_cases h9 : m ∈ p₁
                  · rw [ite_of_pos h9]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h4⟩
                  · rw [ite_of_neg h9]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h4⟩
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
              by_cases h8 : m < v
              · rw [ite_of_pos h8] at hmb; split_ifs at hmb <;> omega
              · rw [ite_of_neg h8] at hmb; omega
    have hmu_ne : m ≠ u := fun heq ↦ by
      subst heq; dsimp [bucket] at hmb
      rw [ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl] at hmb; omega
    have hmp1 : m ∉ p₁ := fun hmem ↦ by
      rw [hp1_bucket m hmem, ite_of_pos hmk] at hmb; omega
    have hmp2 : m ∈ p₂ := hp_mem_p2 m hmb.1 hmu_ne (by omega) hmp1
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
      rw [List.getElem_append_right h1, List.getElem_append_right h2]
      congr 1; simp
    rw [hgm]
    exact hsp.indep (by omega) (by rw [hπ]; exact precedes_left_u hmp1)
  change BreakCond T (f u) (f v) at hbc
  change (f u).inType = .empty at hui
  change (f u).outType = .empty at huo
  obtain ⟨hind_σu, hind_τu⟩ := caseA_indep_of_not_badA hnode hτo hind_uω.symm
    (fun h ↦ (badA_iff.mp h).2 ⟨hui, huo⟩)
  exact caseA_ukv_p1_empty_push σ τ (fu := f u) (fv := f v) hui huo hbc hind_σu hind_τu
    (L₁ := ((s.filter (fun i ↦ decide (bucket i = 0))).flatMap ins).map g)
    (B₂ := ((s.filter (fun i ↦ decide (bucket i = 2))).flatMap ins).map g)
    (B₄ := ((s.filter (fun i ↦ decide (bucket i = 4))).flatMap ins).map g)
    (L₂ := ((s.filter (fun i ↦ decide (bucket i = 6))).flatMap ins).map g)
    (by simpa [List.append_assoc] using hsw) hB₂ hB₄

end RewritingContractionCaseA2Empty

end

end Papers.arxiv_2110_06313
