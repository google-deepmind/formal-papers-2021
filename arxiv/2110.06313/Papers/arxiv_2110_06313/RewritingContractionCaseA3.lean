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
# Case A (`u < k₀ < v`, `k₀ ∈ p₂`) Base Dichotomy and Non-Descendant Subcase

This module formalizes the `BadA` breaking-pair dichotomy for `y = f v` and the
`¬ T.lt σ.node (f v).node` non-descendant subcase for `u < k₀ < v` with `k₀ ∈ p₂` in Case A
(`σ.inType = .dir ∧ τ.outType = .dir`) of Theorem `` of *Algebra of Data
Reconciliation* (`arXiv:2110.06313v3`) under standard Lean axioms.

## Main declarations

* `caseA_order_of_badA_not_break_right`, `caseA_badA_break_either_right`.
* `caseA_ukv_p2_not_lt`.

## Source correspondence

* Contraction preservation step in Theorem `` (Case A, `u < k₀ < v`,
  `k₀ ∈ p₂`, base dichotomy and non-descendant subcase).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2110_06313

public section

universe u v w z

section RewritingContractionCaseA3

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

theorem caseA_order_of_badA_not_break_right {T : NodeStructure N}
    {σ τ y : Command N D F E} (hnode : σ.node = τ.node) (hτi : τ.inType ≠ .dir)
    (hbad : BadA T σ.node y) (hnby : ¬ BreakCond T τ y) :
    T.parent y.node = some σ.node ∧
      y.inType = .empty ∧ (y.outType = .file ∨ y.outType = .dir) := by
  rcases badA_iff.mp hbad with ⟨hlt_σy, hnye⟩
  have hlt_τy : T.lt τ.node y.node := hnode ▸ hlt_σy
  have hne_τy : τ.node ≠ y.node := fun h ↦ T.lt_irrefl _ (h ▸ hlt_τy)
  have hnind_τy : ¬ Indep T τ y := fun hind ↦ by
    rcases (indep_iff.mp hind).2 with hinc | ⟨_, hty⟩ | ⟨hlt, _⟩
    · exact (T.indepNodes_iff.mp hinc).1 (T.le_of_lt hlt_τy)
    · rcases hty with ⟨h1, _⟩ | hye
      · exact hτi h1
      · exact hnye hye
    · exact T.lt_asymm hlt_τy hlt
  have hord_τy : OrderRel T τ y := by
    by_contra hnord
    exact hnby (breakCond_iff.mpr (Or.inr ⟨hne_τy, hnord, hnind_τy⟩))
  rcases orderRel_iff.mp hord_τy with ⟨hp, _⟩ | ⟨hp, _, _, hyi, hyo⟩
  · exact absurd (T.lt_trans hlt_τy (T.lt_of_parent hp)) (T.lt_irrefl _)
  · exact ⟨hnode ▸ hp, hyi, hyo⟩

theorem caseA_badA_break_either_right {T : NodeStructure N}
    {σ τ x y : Command N D F E} (hnode : σ.node = τ.node) (hσi : σ.inType = .dir)
    (hσo : σ.outType ≠ .dir) (hτi : τ.inType ≠ .dir)
    (hbad : BadA T σ.node y) (hbc : BreakCond T x y) :
    BreakCond T τ y ∨ BreakCond T x σ := by
  by_cases hby : BreakCond T τ y
  · exact Or.inl hby
  · right
    have hy_up := caseA_order_of_badA_not_break_right hnode hτi hbad hby
    obtain ⟨hlt_σy, _⟩ := badA_iff.mp hbad
    have hne_yσ : y.node ≠ σ.node := fun h ↦ T.lt_irrefl _ (h ▸ hlt_σy)
    by_contra hnbx
    by_cases hne_xσ : x.node = σ.node
    · have htp_xσ : x.outType = σ.inType := by
        by_contra hne_tp; exact hnbx (breakCond_iff.mpr (Or.inl ⟨hne_xσ, hne_tp⟩))
      have hxo : x.outType = .dir := htp_xσ.trans hσi
      have hne_xy : x.node ≠ y.node := hne_xσ ▸ hne_yσ.symm
      apply hbc.not_indep
      cases hxi : x.inType with
      | dir =>
        exact indep_iff.mpr ⟨hne_xy, Or.inr (Or.inl ⟨hne_xσ ▸ hlt_σy, Or.inl ⟨hxi, hxo⟩⟩)⟩
      | file =>
        exfalso; apply hbc.not_orderRel
        exact orderRel_iff.mpr (Or.inr ⟨hne_xσ ▸ hy_up.1, Or.inr hxi, hxo, hy_up.2.1, hy_up.2.2⟩)
      | empty =>
        exfalso; apply hbc.not_orderRel
        exact orderRel_iff.mpr (Or.inr ⟨hne_xσ ▸ hy_up.1, Or.inl hxi, hxo, hy_up.2.1, hy_up.2.2⟩)
    · have hind_or_ord : Indep T x σ ∨ OrderRel T x σ := by
        by_cases hind : Indep T x σ
        · exact Or.inl hind
        · right; by_contra hnord
          exact hnbx (breakCond_iff.mpr (Or.inr ⟨hne_xσ, hnord, hind⟩))
      rcases hind_or_ord with hind_xσ | hord_xσ
      · apply hbc.not_indep
        have hne_xy : x.node ≠ y.node := by
          intro hxy
          rcases (indep_iff.mp hind_xσ).2 with hinc | ⟨hlt, _⟩ | ⟨hlt, hty⟩
          · exact (T.indepNodes_iff.mp hinc).2 (T.le_of_lt (hxy ▸ hlt_σy))
          · exact T.lt_asymm hlt_σy (hxy ▸ hlt)
          · rcases hty with ⟨_, h2⟩ | hxe
            · exact hσo h2
            · exact hbc.not_break_same hxy (hxe.2.trans hy_up.2.1.symm)
        refine indep_iff.mpr ⟨hne_xy, ?_⟩
        rcases (indep_iff.mp hind_xσ).2 with hinc | ⟨hlt, hty⟩ | ⟨hlt, hty⟩
        · refine Or.inl (T.indepNodes_iff.mpr ⟨fun hxy ↦ ?_, fun hyx ↦ ?_⟩)
          · rcases T.comparable_of_le_of_le (T.le_of_lt hlt_σy) hxy with h | h
            · exact (T.indepNodes_iff.mp hinc).2 h
            · exact (T.indepNodes_iff.mp hinc).1 h
          · exact (T.indepNodes_iff.mp hinc).2 (T.le_trans (T.le_of_lt hlt_σy) hyx)
        · rcases hty with hxd | ⟨h1, _⟩
          · exact Or.inr (Or.inl ⟨T.lt_trans hlt hlt_σy, Or.inl hxd⟩)
          · rw [hσi] at h1; cases h1
        · rcases hty with ⟨_, h2⟩ | hxe
          · exact absurd h2 hσo
          · rcases node_lt_trichotomy T hne_xy with hinc | hxy | hyx
            · exact Or.inl hinc
            · exact absurd (T.le_parent_of_lt hxy hy_up.1)
                (fun hle ↦ T.lt_irrefl _ (T.lt_of_lt_of_le hlt hle))
            · exact Or.inr (Or.inr ⟨hyx, Or.inr hxe⟩)
      · rcases orderRel_iff.mp hord_xσ with ⟨hp_x, _, hxo, _, _⟩ | ⟨hp_σ, _, _, h1, _⟩
        · by_cases hxy : x.node = y.node
          · exact hbc.not_break_same hxy (hxo.trans hy_up.2.1.symm)
          · have hinc : T.IndepNodes x.node y.node := T.indepNodes_iff.mpr ⟨fun hle ↦ by
              rcases T.le_iff_eq_or_lt.mp hle with heq | hlt
              · exact hxy heq
              · exact T.lt_irrefl _ (T.lt_of_lt_of_le (T.lt_of_parent hp_x)
                  (T.le_parent_of_lt hlt hy_up.1)),
              fun hle ↦ by
                rcases T.le_iff_eq_or_lt.mp hle with heq | hlt
                · exact hxy heq.symm
                · exact T.lt_irrefl _ (T.lt_of_lt_of_le hlt_σy (T.le_parent_of_lt hlt hp_x))⟩
            exact hbc.not_indep (indep_iff.mpr ⟨hxy, Or.inl hinc⟩)
        · rw [hσi] at h1; cases h1

theorem caseA_ukv_p2_not_lt {T : NodeStructure N}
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
    (hnlt_v : ¬ T.lt σ.node
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD v σ).node) :
    Wequiv T (listW (pre ++ [σ, τ] ++ post)) 0 := by
  classical
  let ω : Command N D F E := ⟨σ.node, σ.inType, τ.outVal⟩
  let f := fun i ↦ (pre ++ [ω] ++ post).getD i σ
  let k₀ := pre.length
  let s := List.range (k₀ + 1 + post.length)
  let bucket : ℕ → ℕ := fun m ↦
    if m < u then 0
    else if m = u then 2
    else if m = k₀ then 5
    else if m = v then 3
    else if m < k₀ then if m ∈ p₁ then 0 else 4
    else if m < v then if m ∈ p₁ then if T.lt σ.node (f m).node then 6 else 1 else 7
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
        if m < k₀ then 0 else if m < v then if T.lt σ.node (f m).node then 6 else 1 else 7 := by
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
        have : bucket i ≤ 7 := by rw [hbi]; split_ifs <;> decide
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
        rw [ite_of_neg (by omega), ite_of_pos hjv] at hbj'
        have : 1 ≤ bucket j := by rw [hbj']; split_ifs <;> decide
        omega
      have hiv : i < v := lt_trans hij hjv
      have hlt_i : T.lt σ.node (f i).node := by
        by_contra hni
        rw [ite_of_neg (by omega), ite_of_pos hiv, ite_of_neg hni] at hbi
        rw [ite_of_neg (by omega), ite_of_pos hjv] at hbj'
        have : 1 ≤ bucket j := by rw [hbj']; split_ifs <;> decide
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
        have hbv : bucket v = 3 := by
          dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hju_gt.ne', ite_of_neg hkv.ne',
            ite_of_pos rfl]
        have hbi_ge4 : 4 ≤ bucket i := by omega
        have hip2_not : i ∉ p₂ := fun hip2 ↦
          Precedes.asymm_of_nodup hnd (hπ ▸ hp_ij) (precedes_v_right hip2)
        have hik_ne : i ≠ k₀ := fun h ↦ hip2_not (h ▸ hk₀_p2)
        have hiu_ne : i ≠ u := fun heq ↦ by
          subst i
          have : bucket u = 2 := by
            dsimp [bucket]; rw [ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl]
          omega
        have hip1 : i ∈ p₁ := by
          by_contra hni; exact hip2_not (hp_mem_p2 i hi hiu_ne hij.ne hni)
        have hki : k₀ < i := by
          by_contra hni
          rw [hp1_bucket i hip1, ite_of_pos (lt_of_le_of_ne (Nat.not_lt.mp hni) hik_ne)] at hbi_ge4
          omega
        have hlt_i : T.lt σ.node (f i).node := by
          by_contra hni
          rw [hp1_bucket i hip1, ite_of_neg (by omega), ite_of_pos hij, ite_of_neg hni] at hbi_ge4
          omega
        exact (caseA_indep_of_not_lt_omega hτo hind_vω hnlt_v hlt_i).symm
      · have hj_p2 : j ∈ p₂ := hp_mem_p2 j hj hju_gt.ne' hjv hjp1
        have hjk_lt : j < k₀ := by
          by_contra hnl
          by_cases hjk : j = k₀
          · have hbj5 : bucket j = 5 := by
              dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hju_gt.ne', ite_of_pos hjk]
            have hlt_k0 : ∀ m, m < k₀ → bucket m ≤ 4 := fun m hm ↦ by
              dsimp [bucket]; by_cases h1 : m < u
              · rw [ite_of_pos h1]; decide
              · rw [ite_of_neg h1]; by_cases h2 : m = u
                · rw [ite_of_pos h2]; decide
                · rw [ite_of_neg h2, ite_of_neg hm.ne, ite_of_neg (by omega), ite_of_pos hm]
                  split_ifs <;> decide
            have := hlt_k0 i (by omega)
            omega
          · have hbj7 : bucket j = 7 := by
              dsimp [bucket]
              rw [ite_of_neg (by omega), ite_of_neg hju_gt.ne', ite_of_neg hjk, ite_of_neg hjv,
                ite_of_neg hnl]
              by_cases h7 : j < v
              · rw [ite_of_pos h7, ite_of_neg hjp1]
              · rw [ite_of_neg h7]
            have := hb_lt i hi; omega
        have hbj4 : bucket j = 4 := by
          dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hju_gt.ne', ite_of_neg hjk_lt.ne,
            ite_of_neg (by omega), ite_of_pos hjk_lt, ite_of_neg hjp1]
        have hlt_k0 : ∀ m, m < k₀ → bucket m ≤ 4 := fun m hm ↦ by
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
    intro m hm hne hcross
    have hk5 : bucket k₀ = 5 := by
      dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg huk.ne', ite_of_pos rfl]
    rw [hk5] at hcross
    rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hlt_k0 : bucket m ≤ 4 := by
        dsimp [bucket]; by_cases h1' : m < u
        · rw [ite_of_pos h1']; decide
        · rw [ite_of_neg h1']; by_cases h2' : m = u
          · rw [ite_of_pos h2']; decide
          · rw [ite_of_neg h2', ite_of_neg hne, ite_of_neg (by omega), ite_of_pos h1]
            split_ifs <;> decide
      omega
    · have hle_v : m ≤ v := by
        by_contra hnl
        have : bucket m = 7 := by
          dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg hne,
            ite_of_neg (by omega), ite_of_neg (Nat.not_lt.mpr h1.le),
            ite_of_neg (by omega : ¬ m < v)]
        omega
      by_cases hmv : m = v
      · subst m
        exact caseA_indep_of_not_badA hnode hτo hind_vω.symm (fun h ↦ hnlt_v (badA_iff.mp h).1)
      · have hmv_lt : m < v := lt_of_le_of_ne hle_v hmv
        have hmp1 : m ∈ p₁ := by
          by_contra hnp1
          have : bucket m = 7 := by
            dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg hne,
              ite_of_neg hmv, ite_of_neg (Nat.not_lt.mpr h1.le), ite_of_pos hmv_lt, ite_of_neg hnp1]
          omega
        have hnlt_m : ¬ T.lt σ.node (f m).node := fun hlt ↦ by
          have : bucket m = 6 := by
            dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg hne,
              ite_of_neg hmv, ite_of_neg (Nat.not_lt.mpr h1.le), ite_of_pos hmv_lt,
              ite_of_pos hmp1, ite_of_pos hlt]
          omega
        have hind_ωm : Indep T ω (f m) := by
          rw [← hf_k0]
          exact hsp.indep h1 (by rw [hπ]; exact precedes_left_right hmp1 hk₀_p2)
        exact caseA_indep_of_not_badA hnode hτo hind_ωm (fun h ↦ hnlt_m (badA_iff.mp h).1)
  have hsw := swapStar_bucket_expand pre post σ τ hsp 8 bucket hb_lt hbucket hk₀_cross
  have hfu : s.filter (fun i ↦ decide (bucket i = 2)) = [u] :=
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
  have hfv : s.filter (fun i ↦ decide (bucket i = 3)) = [v] :=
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
  obtain ⟨L₁, L₂, hsplit⟩ := list_pair_adj_of_filter_singletons 8 bucket s
    (fun i ↦ if i = k₀ then [k₀, k₀ + 1] else if i < k₀ then [i] else [i + 1])
    (fun i ↦ (pre ++ [σ, τ] ++ post).getD i σ) 2 u v hfu hfv (by omega)
  have hgu : (pre ++ [σ, τ] ++ post).getD u σ = f u := by
    dsimp [f]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
      List.getElem_append_left (by simp; omega), List.getElem_append_left huk,
      List.getElem_append_left (by simp; omega), List.getElem_append_left huk]
  have hgv : (pre ++ [σ, τ] ++ post).getD (v + 1) σ = f v := by
    dsimp [f]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some]
    have h1 : (pre ++ [σ, τ]).length ≤ v + 1 := by simp; omega
    have h2 : (pre ++ [ω]).length ≤ v := by simp; omega
    rw [List.getElem_append_right h1, List.getElem_append_right h2]
    congr 1; simp
  rw [ite_of_neg huk.ne, ite_of_pos huk, ite_of_neg hkv.ne',
    ite_of_neg (Nat.not_lt.mpr hkv.le)] at hsplit
  simp only [List.map_cons, List.map_nil, hgu, hgv] at hsplit
  dsimp only [f, s, k₀, ω] at hsplit
  exact wequiv_zero_of_swap_break hsw (p := L₁) (q := L₂)
    (by simpa [List.append_assoc] using hsplit) hbc

end RewritingContractionCaseA3

end

end Papers.arxiv_2110_06313
