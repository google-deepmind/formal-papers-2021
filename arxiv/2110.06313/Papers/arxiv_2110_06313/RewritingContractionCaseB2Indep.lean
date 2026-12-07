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
# Case B (`u < k₀ < v`, `k₀ ∈ p₁`) Independent-Target Subcase

This module formalizes the `BadB T σ.node (f u) ∧ T.IndepNodes σ.node (f v).node` subcase of
`u < k₀ < v` with `k₀ ∈ p₁` in Case B (`σ.inType = .empty ∧ τ.outType = .empty`) of Theorem
`` of *Algebra of Data Reconciliation* (`arXiv:2110.06313v3`) under standard
Lean axioms.

## Main declarations

* `caseB_ukv_p1_indep_fv`.

## Source correspondence

* Contraction preservation step in Theorem `` (Case B, `u < k₀ < v`,
  `k₀ ∈ p₁`, independent-target branch).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2110_06313

public section

universe u v w z

section RewritingContractionCaseB2Indep

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

private theorem caseB_lt_fufv_of_indep {T : NodeStructure N} {n : N}
    {fu fv : Command N D F E} (hbad : BadB T n fu) (hinc : T.IndepNodes n fv.node)
    (hbc : BreakCond T fu fv) : T.lt fu.node fv.node := by
  obtain ⟨hlt_fuσ, _⟩ := badB_iff.mp hbad
  have hne : fu.node ≠ fv.node := fun h ↦
    (T.indepNodes_iff.mp hinc).2 (h ▸ T.le_of_lt hlt_fuσ)
  rcases node_lt_trichotomy T hne with hinc' | hlt | hlt'
  · exact absurd (indep_iff.mpr ⟨hne, Or.inl hinc'⟩) hbc.not_indep
  · exact hlt
  · exact absurd (T.le_of_lt (T.lt_trans hlt' hlt_fuσ)) (T.indepNodes_iff.mp hinc).2

private theorem caseB_indep_fu_of_lt {T : NodeStructure N}
    {fu y : Command N D F E} (hfnd : ¬ (fu.inType = .dir ∧ fu.outType = .dir))
    (hlt : T.lt fu.node y.node) (hind : Indep T fu y) :
    y.inType = .empty ∧ y.outType = .empty := by
  rcases (indep_iff.mp hind).2 with hinc | ⟨_, hty⟩ | ⟨hlt', _⟩
  · exact absurd (T.le_of_lt hlt) (T.indepNodes_iff.mp hinc).1
  · exact hty.elim (fun hd ↦ absurd hd hfnd) id
  · exact absurd hlt (T.lt_asymm hlt')

private theorem caseB_indep_or_break_fv {T : NodeStructure N}
    {fu fv y : Command N D F E} (hfnd : ¬ (fu.inType = .dir ∧ fu.outType = .dir))
    (hlt_fufv : T.lt fu.node fv.node) (hne_yfv : y.node ≠ fv.node)
    (hind : Indep T fu y) : Indep T y fv ∨ BreakCond T y fv := by
  by_cases hyfv : Indep T y fv
  · exact Or.inl hyfv
  · right
    refine breakCond_iff.mpr (Or.inr ⟨hne_yfv, fun hord ↦ ?_, hyfv⟩)
    rcases orderRel_iff.mp hord with ⟨hp, h1, _⟩ | ⟨hp, _, h2, _⟩
    · have hye := caseB_indep_fu_of_lt hfnd (T.lt_trans hlt_fufv (T.lt_of_parent hp)) hind
      rcases h1 with h | h <;> rw [h] at hye <;> cases hye.1
    · have hle_fuy : T.le fu.node y.node := T.le_parent_of_lt hlt_fufv hp
      have hlt_fuy : T.lt fu.node y.node :=
        (T.le_iff_eq_or_lt.mp hle_fuy).resolve_left hind.ne_node
      have hye := caseB_indep_fu_of_lt hfnd hlt_fuy hind
      rw [h2] at hye; cases hye.2

private theorem caseB_pull_fv_left_push_fu_right {T : NodeStructure N}
    {l : List (Command N D F E)} (σ τ fu fv : Command N D F E)
    (hnode : σ.node = τ.node) (hbc : BreakCond T fu fv)
    (hinc : T.IndepNodes σ.node fv.node)
    {L₁ B₂ B₃ B₅ L₂ : List (Command N D F E)}
    (hsw : Relation.ReflTransGen (SwapStep T) l
      (L₁ ++ [fu] ++ B₂ ++ B₃ ++ [σ, τ] ++ B₅ ++ [fv] ++ L₂))
    (hB₂ : ∀ y ∈ B₂, Indep T fu y)
    (hB₃ : ∀ y ∈ B₃, Indep T y fv)
    (hB₅ : ∀ y ∈ B₅, Indep T y fv ∨ BreakCond T y fv) :
    Wequiv T (listW l) 0 := by
  have hind_σfv : Indep T σ fv :=
    indep_iff.mpr ⟨fun h ↦ (T.indepNodes_iff.mp hinc).1 (h ▸ T.le_refl _), Or.inl hinc⟩
  have hind_τfv : Indep T τ fv :=
    indep_iff.mpr ⟨fun h ↦ (T.indepNodes_iff.mp hinc).1 ((hnode ▸ h) ▸ T.le_refl _),
      Or.inl (hnode ▸ hinc)⟩
  induction B₅ using List.reverseRecOn generalizing L₂ with
  | nil =>
    have h1 : Relation.ReflTransGen (SwapStep T) l
        (L₁ ++ [fu] ++ B₂ ++ B₃ ++ [σ, fv, τ] ++ L₂) :=
      hsw.tail (by
        simpa [List.append_assoc] using
          SwapStep.swap (L₁ ++ [fu] ++ B₂ ++ B₃ ++ [σ]) L₂ hind_τfv)
    have h2 : Relation.ReflTransGen (SwapStep T) l
        ((L₁ ++ [fu] ++ B₂) ++ (B₃ ++ [fv] ++ (σ :: τ :: L₂))) :=
      h1.tail (by
        simpa [List.append_assoc] using
          SwapStep.swap (L₁ ++ [fu] ++ B₂ ++ B₃) (τ :: L₂) hind_σfv)
    have h3 : Relation.ReflTransGen (SwapStep T) l
        ((L₁ ++ [fu] ++ B₂) ++ (fv :: B₃ ++ (σ :: τ :: L₂))) :=
      h2.trans (by
        simpa [List.append_assoc] using
          swapStar_congr_mid (L₁ ++ [fu] ++ B₂) []
            (swapStar_pull_left B₃ (σ :: τ :: L₂) hB₃))
    have h4 : Relation.ReflTransGen (SwapStep T) l
        (L₁ ++ B₂ ++ [fu] ++ (fv :: B₃ ++ σ :: τ :: L₂)) :=
      h3.trans (by
        simpa [List.append_assoc] using
          swapStar_push_right L₁ B₂ (fv :: B₃ ++ σ :: τ :: L₂) hB₂)
    exact wequiv_zero_of_swap_break h4 (p := L₁ ++ B₂) (q := B₃ ++ σ :: τ :: L₂)
      (by simp [List.append_assoc]) hbc
  | append_singleton B₅' y ih =>
    rcases hB₅ y (by simp) with hind | hby
    · have hsw' : Relation.ReflTransGen (SwapStep T) l
          (L₁ ++ [fu] ++ B₂ ++ B₃ ++ [σ, τ] ++ B₅' ++ [fv] ++ (y :: L₂)) :=
        hsw.tail (by
          simpa [List.append_assoc] using
            SwapStep.swap (L₁ ++ [fu] ++ B₂ ++ B₃ ++ [σ, τ] ++ B₅') L₂ hind)
      exact ih hsw' (fun z hz ↦ hB₅ z (List.mem_append_left [y] hz))
    · exact wequiv_zero_of_swap_break hsw
        (p := L₁ ++ [fu] ++ B₂ ++ B₃ ++ [σ, τ] ++ B₅') (q := L₂)
        (by simp [List.append_assoc]) hby

theorem caseB_ukv_p1_indep_fv {T : NodeStructure N}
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
    (hbad : BadB T σ.node
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD u σ))
    (hinc : T.IndepNodes σ.node
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD v σ).node) :
    Wequiv T (listW (pre ++ [σ, τ] ++ post)) 0 := by
  classical
  let ω : Command N D F E := ⟨σ.node, σ.inType, τ.outVal⟩
  let f := fun i ↦ (pre ++ [ω] ++ post).getD i σ
  let k₀ := pre.length
  let s := List.range (k₀ + 1 + post.length)
  have _ := hσi; have _ := hτo
  have hlt_fufv : T.lt (f u).node (f v).node := caseB_lt_fufv_of_indep hbad hinc hbc
  have hfnd : ¬ ((f u).inType = .dir ∧ (f u).outType = .dir) := (badB_iff.mp hbad).2
  let bucket : ℕ → ℕ := fun m ↦
    if m < u then 0
    else if m = u then 1
    else if m = k₀ then 4
    else if m = v then 6
    else if m < k₀ then if m ∈ p₁ then 0 else 3
    else if m < v then if m ∈ p₁ then if (f m).node = (f v).node then 2 else 5 else 7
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
            · rw [ite_of_pos h5]; by_cases h6 : m ∈ p₁
              · rw [ite_of_pos h6]; decide
              · rw [ite_of_neg h6]; decide
            · rw [ite_of_neg h5]; by_cases h7 : m < v
              · rw [ite_of_pos h7]; by_cases h8 : m ∈ p₁
                · rw [ite_of_pos h8]; by_cases h9 : (f m).node = (f v).node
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
  have hp1_bucket : ∀ m ∈ p₁,
      bucket m =
        if m < k₀ then 0 else if m = k₀ then 4
        else if m < v then if (f m).node = (f v).node then 2 else 5 else 7 := by
    intro m hm
    have hmu : m ≠ u := fun h ↦ hu_np1 (h ▸ hm)
    have hmv : m ≠ v := fun h ↦ hv_np1 (h ▸ hm)
    dsimp [bucket]
    by_cases h1 : m < u
    · rw [ite_of_pos h1, ite_of_pos (by omega : m < k₀)]
    · rw [ite_of_neg h1, ite_of_neg hmu]
      by_cases h3 : m = k₀
      · rw [ite_of_pos h3, ite_of_neg (by omega), ite_of_pos h3]
      · rw [ite_of_neg h3, ite_of_neg hmv]
        by_cases h5 : m < k₀
        · rw [ite_of_pos h5, ite_of_pos hm, ite_of_pos h5]
        · rw [ite_of_neg h5, ite_of_neg h5, ite_of_neg h3]
          by_cases h7 : m < v
          · rw [ite_of_pos h7, ite_of_pos hm, ite_of_pos h7]
          · rw [ite_of_neg h7, ite_of_neg h7]
  have hbucket : ∀ i ∈ s, ∀ j ∈ s, i < j → Precedes π i j → bucket j < bucket i →
      Indep T (f i) (f j) := by
    intro i hi j hj hij hp_ij hbj
    by_cases hjp1 : j ∈ p₁
    · have hip1 : i ∈ p₁ := precedes_asymm_of_mem_pair hnd (hπ ▸ hp_ij) hjp1
      have hbi := hp1_bucket i hip1
      have hbj' := hp1_bucket j hjp1
      have hjv : j < v := by
        by_contra hnv
        rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg hnv] at hbj'
        have := hb_lt i hi; omega
      have hjk_gt : k₀ < j := by
        by_contra hnk
        by_cases hjk : j = k₀
        · rw [ite_of_neg (by omega), ite_of_pos hjk] at hbj'
          rw [ite_of_pos (by omega : i < k₀)] at hbi
          omega
        · rw [ite_of_pos (by omega : j < k₀)] at hbj'
          rw [ite_of_pos (by omega : i < k₀)] at hbi
          omega
      have hj_eq_fv : (f j).node = (f v).node := by
        by_contra hne
        rw [ite_of_neg (by omega), ite_of_neg hjk_gt.ne', ite_of_pos hjv, ite_of_neg hne] at hbj'
        have hbi_le5 : bucket i ≤ 5 := by
          rw [hbi]; by_cases h1 : i < k₀
          · rw [ite_of_pos h1]; decide
          · rw [ite_of_neg h1]; by_cases h2 : i = k₀
            · rw [ite_of_pos h2]; decide
            · rw [ite_of_neg h2, ite_of_pos (by omega : i < v)]
              by_cases h3 : (f i).node = (f v).node
              · rw [ite_of_pos h3]; decide
              · rw [ite_of_neg h3]
        omega
      have hind_uj : Indep T (f u) (f j) :=
        hsp.indep (by omega) (by rw [hπ]; exact precedes_left_u hjp1)
      have hfje : (f j).inType = .empty ∧ (f j).outType = .empty :=
        caseB_indep_fu_of_lt hfnd (hj_eq_fv ▸ hlt_fufv) hind_uj
      have hbj2 : bucket j = 2 := by
        rw [ite_of_neg (by omega), ite_of_neg hjk_gt.ne', ite_of_pos hjv,
          ite_of_pos hj_eq_fv] at hbj'
        exact hbj'
      have hik_ge : k₀ ≤ i := by
        by_contra hlt
        rw [ite_of_pos (Nat.not_le.mp hlt)] at hbi
        omega
      rcases lt_or_eq_of_le hik_ge with hki | rfl
      · have hi_ne_fv : (f i).node ≠ (f v).node := fun heq ↦ by
          rw [ite_of_neg (by omega), ite_of_neg hki.ne', ite_of_pos (by omega : i < v),
            ite_of_pos heq] at hbi
          omega
        have hne_ij : (f i).node ≠ (f j).node := fun heq ↦ hi_ne_fv (heq.trans hj_eq_fv)
        rcases node_lt_trichotomy T hne_ij with hinc' | hlt_ij | hlt_ji
        · exact indep_iff.mpr ⟨hne_ij, Or.inl hinc'⟩
        · exact indep_iff.mpr ⟨hne_ij, Or.inr (Or.inl ⟨hlt_ij, Or.inr hfje⟩)⟩
        · have hind_ui : Indep T (f u) (f i) :=
            hsp.indep (by omega) (by rw [hπ]; exact precedes_left_u hip1)
          have hfie : (f i).inType = .empty ∧ (f i).outType = .empty :=
            caseB_indep_fu_of_lt hfnd (T.lt_trans hlt_fufv (hj_eq_fv ▸ hlt_ji)) hind_ui
          exact indep_iff.mpr ⟨hne_ij, Or.inr (Or.inr ⟨hlt_ji, Or.inr hfie⟩)⟩
      · rw [hf_k0]
        have hinc' : T.IndepNodes ω.node (f j).node := hj_eq_fv ▸ hinc
        exact indep_iff.mpr ⟨fun h ↦ (T.indepNodes_iff.mp hinc').1 (h ▸ T.le_refl _),
          Or.inl hinc'⟩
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
        have hiu_ne : i ≠ u := fun heq ↦ by
          have : bucket i = 1 := by
            subst heq; dsimp [bucket]; rw [ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl]
          omega
        have hi_np1 : i ∉ p₁ := fun hip1 ↦ by
          rw [hp1_bucket i hip1] at hbi7
          by_cases h1 : i < k₀
          · rw [ite_of_pos h1] at hbi7; omega
          · rw [ite_of_neg h1] at hbi7; by_cases h2 : i = k₀
            · rw [ite_of_pos h2] at hbi7; omega
            · rw [ite_of_neg h2, ite_of_pos (by omega : i < v)] at hbi7
              by_cases h3 : (f i).node = (f v).node
              · rw [ite_of_pos h3] at hbi7; omega
              · rw [ite_of_neg h3] at hbi7; omega
        have hip2 : i ∈ p₂ := hp_mem_p2 i hi hiu_ne (by omega) hi_np1
        exact hsp.indep hij (by rw [hπ, hjv]; exact precedes_v_right hip2)
      · have hjk0 : j ≠ k₀ := fun h ↦ hjp1 (h ▸ hk₀_p1)
        by_cases hjk_lt : j < k₀
        · have hbj3 : bucket j = 3 := by
            dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hju_gt.ne', ite_of_neg hjk0,
              ite_of_neg hjv, ite_of_pos hjk_lt, ite_of_neg hjp1]
          have hbi_le3 : bucket i ≤ 3 := by
            have hik : i < k₀ := by omega
            dsimp [bucket]; by_cases h1 : i < u
            · rw [ite_of_pos h1]; decide
            · rw [ite_of_neg h1]; by_cases h2 : i = u
              · rw [ite_of_pos h2]; decide
              · rw [ite_of_neg h2, ite_of_neg hik.ne, ite_of_neg (by omega), ite_of_pos hik]
                by_cases h6 : i ∈ p₁
                · rw [ite_of_pos h6]; decide
                · rw [ite_of_neg h6]
          omega
        · have hbj7 : bucket j = 7 := by
            dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hju_gt.ne', ite_of_neg hjk0,
              ite_of_neg hjv, ite_of_neg hjk_lt]
            by_cases h7 : j < v
            · rw [ite_of_pos h7, ite_of_neg hjp1]
            · rw [ite_of_neg h7]
          have := hb_lt i hi; omega
  have hk₀_cross : ∀ m ∈ s, m ≠ k₀ →
      (m < k₀ ∧ bucket k₀ ≤ bucket m ∨ k₀ < m ∧ bucket m ≤ bucket k₀) →
      Indep T σ (f m) ∧ Indep T τ (f m) := by
    intro m _ hne hcross
    have hk4 : bucket k₀ = 4 := by
      dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg huk.ne', ite_of_pos rfl]
    rw [hk4] at hcross
    rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hle3 : bucket m ≤ 3 := by
        dsimp [bucket]; by_cases h1' : m < u
        · rw [ite_of_pos h1']; decide
        · rw [ite_of_neg h1']; by_cases h2' : m = u
          · rw [ite_of_pos h2']; decide
          · rw [ite_of_neg h2', ite_of_neg hne, ite_of_neg (by omega), ite_of_pos h1]
            by_cases h6 : m ∈ p₁
            · rw [ite_of_pos h6]; decide
            · rw [ite_of_neg h6]
      omega
    · have hmv : m < v := by
        by_contra hnl; by_cases h4 : m = v
        · have : bucket m = 6 := by
            dsimp [bucket]; rw [ite_of_neg (by omega : ¬ m < u), ite_of_neg (by omega : m ≠ u),
              ite_of_neg hne, ite_of_pos h4]
          omega
        · have : bucket m = 7 := by
            dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg hne,
              ite_of_neg h4, ite_of_neg (Nat.not_lt.mpr h1.le), ite_of_neg hnl]
          omega
      have hmp1 : m ∈ p₁ := by
        by_contra hnp1
        have : bucket m = 7 := by
          dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg hne,
            ite_of_neg hmv.ne, ite_of_neg (Nat.not_lt.mpr h1.le), ite_of_pos hmv, ite_of_neg hnp1]
        omega
      have hm_eq_fv : (f m).node = (f v).node := by
        by_contra hne'
        have : bucket m = 5 := by
          dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg hne,
            ite_of_neg hmv.ne, ite_of_neg (Nat.not_lt.mpr h1.le), ite_of_pos hmv,
            ite_of_pos hmp1, ite_of_neg hne']
        omega
      have hinc' : T.IndepNodes σ.node (f m).node := hm_eq_fv ▸ hinc
      exact ⟨indep_iff.mpr ⟨fun h ↦ (T.indepNodes_iff.mp hinc').1 (h ▸ T.le_refl _), Or.inl hinc'⟩,
        indep_iff.mpr ⟨fun h ↦ (T.indepNodes_iff.mp hinc').1 ((hnode ▸ h) ▸ T.le_refl _),
          Or.inl (hnode ▸ hinc')⟩⟩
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
              · rw [ite_of_pos h5]; by_cases h6 : m ∈ p₁
                · rw [ite_of_pos h6]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
                · rw [ite_of_neg h6]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
              · rw [ite_of_neg h5]; by_cases h7 : m < v
                · rw [ite_of_pos h7]; by_cases h8 : m ∈ p₁
                  · rw [ite_of_pos h8]; by_cases h9 : (f m).node = (f v).node
                    · rw [ite_of_pos h9]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
                    · rw [ite_of_neg h9]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
                  · rw [ite_of_neg h8]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
                · rw [ite_of_neg h7]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
  have hfk : s.filter (fun i ↦ decide (bucket i = 4)) = [k₀] :=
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
                  · rw [ite_of_pos h8]; by_cases h9 : (f m).node = (f v).node
                    · rw [ite_of_pos h9]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h3⟩
                    · rw [ite_of_neg h9]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h3⟩
                  · rw [ite_of_neg h8]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h3⟩
                · rw [ite_of_neg h7]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h3⟩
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
              · rw [ite_of_pos h5]; by_cases h6 : m ∈ p₁
                · rw [ite_of_pos h6]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h4⟩
                · rw [ite_of_neg h6]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h4⟩
              · rw [ite_of_neg h5]; by_cases h7 : m < v
                · rw [ite_of_pos h7]; by_cases h8 : m ∈ p₁
                  · rw [ite_of_pos h8]; by_cases h9 : (f m).node = (f v).node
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
      Indep T (f u) y := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨m, hm, hzm⟩ := List.mem_flatMap.mp hz
    have hmb : m ∈ s ∧ bucket m = 2 := by simpa using hm
    have hkm : k₀ < m := by
      by_contra hnl; dsimp [bucket] at hmb
      by_cases h1 : m < u
      · rw [ite_of_pos h1] at hmb; omega
      · rw [ite_of_neg h1] at hmb; by_cases h2 : m = u
        · rw [ite_of_pos h2] at hmb; omega
        · rw [ite_of_neg h2] at hmb; by_cases h3 : m = k₀
          · rw [ite_of_pos h3] at hmb; omega
          · rw [ite_of_neg h3] at hmb; by_cases h4 : m = v
            · rw [ite_of_pos h4] at hmb; omega
            · rw [ite_of_neg h4, ite_of_pos (by omega : m < k₀)] at hmb
              by_cases h5 : m ∈ p₁
              · rw [ite_of_pos h5] at hmb; omega
              · rw [ite_of_neg h5] at hmb; omega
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
  have hB₃ : ∀ y ∈ ((s.filter (fun i ↦ decide (bucket i = 3))).flatMap ins).map g,
      Indep T y (f v) := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨m, hm, hzm⟩ := List.mem_flatMap.mp hz
    have hmb : m ∈ s ∧ bucket m = 3 := by simpa using hm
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
                · rw [ite_of_pos h8] at hmb
                  by_cases h9 : (f m).node = (f v).node
                  · rw [ite_of_pos h9] at hmb; omega
                  · rw [ite_of_neg h9] at hmb; omega
                · rw [ite_of_neg h8] at hmb; omega
              · rw [ite_of_neg h7] at hmb; omega
    have hmu : u < m := by
      by_contra hle; rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hle) with h1 | heq
      · have : bucket m = 0 := by dsimp [bucket]; rw [ite_of_pos h1]
        omega
      · subst heq; dsimp [bucket] at hmb
        rw [ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl] at hmb; omega
    have hmp1 : m ∉ p₁ := fun hmem ↦ by
      rw [hp1_bucket m hmem, ite_of_pos hmk] at hmb; omega
    have hmp2 : m ∈ p₂ := hp_mem_p2 m hmb.1 hmu.ne' (by omega) hmp1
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
  have hB₅ : ∀ y ∈ ((s.filter (fun i ↦ decide (bucket i = 5))).flatMap ins).map g,
      Indep T y (f v) ∨ BreakCond T y (f v) := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨m, hm, hzm⟩ := List.mem_flatMap.mp hz
    have hmb : m ∈ s ∧ bucket m = 5 := by simpa using hm
    have hkm : k₀ < m := by
      by_contra hnl; dsimp [bucket] at hmb
      by_cases h1 : m < u
      · rw [ite_of_pos h1] at hmb; omega
      · rw [ite_of_neg h1] at hmb; by_cases h2 : m = u
        · rw [ite_of_pos h2] at hmb; omega
        · rw [ite_of_neg h2] at hmb; by_cases h3 : m = k₀
          · rw [ite_of_pos h3] at hmb; omega
          · rw [ite_of_neg h3] at hmb; by_cases h4 : m = v
            · rw [ite_of_pos h4] at hmb; omega
            · rw [ite_of_neg h4, ite_of_pos (by omega : m < k₀)] at hmb
              by_cases h5 : m ∈ p₁
              · rw [ite_of_pos h5] at hmb; omega
              · rw [ite_of_neg h5] at hmb; omega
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
    have hm_ne_fv : (f m).node ≠ (f v).node := by
      intro heq; dsimp [bucket] at hmb
      rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg hkm.ne',
        ite_of_neg hmv.ne, ite_of_neg (Nat.not_lt.mpr hkm.le), ite_of_pos hmv,
        ite_of_pos hmp1, ite_of_pos heq] at hmb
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
    exact caseB_indep_or_break_fv hfnd hlt_fufv hm_ne_fv
      (hsp.indep (by omega) (by rw [hπ]; exact precedes_left_u hmp1))
  exact caseB_pull_fv_left_push_fu_right σ τ (f u) (f v) hnode hbc hinc
    (L₁ := ((s.filter (fun i ↦ decide (bucket i = 0))).flatMap ins).map g)
    (B₂ := ((s.filter (fun i ↦ decide (bucket i = 2))).flatMap ins).map g)
    (B₃ := ((s.filter (fun i ↦ decide (bucket i = 3))).flatMap ins).map g)
    (B₅ := ((s.filter (fun i ↦ decide (bucket i = 5))).flatMap ins).map g)
    (L₂ := ((s.filter (fun i ↦ decide (bucket i = 7))).flatMap ins).map g)
    (by simpa [List.append_assoc] using hsw) hB₂ hB₃ hB₅

end RewritingContractionCaseB2Indep

end

end Papers.arxiv_2110_06313
