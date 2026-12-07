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
# Case A (`u < k₀ < v`, `k₀ ∈ p₁`) Base Dichotomy and Non-Descendant Subcase

This module formalizes the `¬ T.lt σ.node (f u).node` subcase and the `BadA` breaking-pair
dichotomy for `u < k₀ < v` with `k₀ ∈ p₁` in Case A (`σ.inType = .dir ∧ τ.outType = .dir`) of
Theorem `` of *Algebra of Data Reconciliation* (`arXiv:2110.06313v3`) under
standard Lean axioms.

## Main declarations

* `BreakCond.not_orderRel`, `BreakCond.not_break_same`, `parent_eq_of_le_common`.
* `caseA_order_of_badA_not_break`, `caseA_badA_break_either`, `caseA_ukv_p1_not_lt`.

## Source correspondence

* Contraction preservation step in Theorem `` (Case A, `u < k₀ < v`,
  `k₀ ∈ p₁`, base dichotomy and `¬ T.lt σ.node (f u).node`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2110_06313

public section

universe u v w z

section RewritingContractionCaseA2

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

theorem BreakCond.not_orderRel {T : NodeStructure N} {a b : Command N D F E}
    (h : BreakCond T a b) : ¬ OrderRel T a b := fun hord ↦ by
  rw [breakCond_iff] at h
  rcases h with ⟨hn, _⟩ | ⟨_, hnord, _⟩
  · exact hord.ne_node hn
  · exact hnord hord

theorem BreakCond.not_break_same {T : NodeStructure N} {a b : Command N D F E}
    (h : BreakCond T a b) (hn : a.node = b.node) : a.outType ≠ b.inType := fun htp ↦ by
  rw [breakCond_iff] at h
  rcases h with ⟨_, hne⟩ | ⟨hne, _⟩
  · exact hne htp
  · exact hne hn

theorem node_lt_trichotomy (T : NodeStructure N) {a b : N} (hne : a ≠ b) :
    T.IndepNodes a b ∨ T.lt a b ∨ T.lt b a := by
  by_cases hab : T.le a b
  · exact (T.le_iff_eq_or_lt.mp hab).elim (fun h ↦ absurd h hne) (Or.inr ∘ Or.inl)
  · by_cases hba : T.le b a
    · exact (T.le_iff_eq_or_lt.mp hba).elim (fun h ↦ absurd h.symm hne) (Or.inr ∘ Or.inr)
    · exact Or.inl (T.indepNodes_iff.mpr ⟨hab, hba⟩)

theorem parent_eq_of_le_common {T : NodeStructure N} {n c₁ c₂ x : N}
    (h1 : T.parent c₁ = some n) (h2 : T.parent c₂ = some n)
    (hle1 : T.le c₁ x) (hle2 : T.le c₂ x) : c₁ = c₂ := by
  rcases T.comparable_of_le_of_le hle1 hle2 with h12 | h21
  · rcases T.le_iff_eq_or_lt.mp h12 with rfl | hlt
    · rfl
    · exact absurd (T.lt_of_lt_of_le (T.lt_of_parent h1) (T.le_parent_of_lt hlt h2)) (T.lt_irrefl _)
  · rcases T.le_iff_eq_or_lt.mp h21 with rfl | hlt
    · rfl
    · exact absurd (T.lt_of_lt_of_le (T.lt_of_parent h2) (T.le_parent_of_lt hlt h1)) (T.lt_irrefl _)

theorem caseA_order_of_badA_not_break {T : NodeStructure N}
    {σ x : Command N D F E} (hσo : σ.outType ≠ .dir)
    (hbad : BadA T σ.node x) (hbx : ¬ BreakCond T x σ) :
    T.parent x.node = some σ.node ∧
      (x.inType = .dir ∨ x.inType = .file) ∧ x.outType = .empty := by
  rcases badA_iff.mp hbad with ⟨hlt_σx, hnxe⟩
  have hne_xσ : x.node ≠ σ.node := fun h ↦ T.lt_irrefl _ (h ▸ hlt_σx)
  have hnind_xσ : ¬ Indep T x σ := fun hind ↦ by
    rcases (indep_iff.mp hind).2 with hinc | ⟨hlt, _⟩ | ⟨hlt, hty⟩
    · exact (T.indepNodes_iff.mp hinc).2 (T.le_of_lt hlt_σx)
    · exact T.lt_asymm hlt_σx hlt
    · rcases hty with ⟨_, h2⟩ | hxe
      · exact hσo h2
      · exact hnxe hxe
  have hord_xσ : OrderRel T x σ := by
    by_contra hnord
    exact hbx (breakCond_iff.mpr (Or.inr ⟨hne_xσ, hnord, hnind_xσ⟩))
  rcases orderRel_iff.mp hord_xσ with ⟨hp, h1, h2, _⟩ | ⟨hp, _⟩
  · exact ⟨hp, h1, h2⟩
  · exact absurd (T.lt_trans hlt_σx (T.lt_of_parent hp)) (T.lt_irrefl _)

theorem caseA_badA_break_either {T : NodeStructure N}
    {σ τ x y : Command N D F E} (hnode : σ.node = τ.node)
    (hσo : σ.outType ≠ .dir) (hτi : τ.inType ≠ .dir) (hτo : τ.outType = .dir)
    (hbad : BadA T σ.node x) (hbc : BreakCond T x y) :
    BreakCond T x σ ∨ BreakCond T τ y := by
  by_cases hbx : BreakCond T x σ
  · exact Or.inl hbx
  · right
    have hx_down := caseA_order_of_badA_not_break hσo hbad hbx
    obtain ⟨hlt_σx, _⟩ := badA_iff.mp hbad
    have hne_xσ : x.node ≠ σ.node := fun h ↦ T.lt_irrefl _ (h ▸ hlt_σx)
    by_contra hnby
    by_cases hne_τy : τ.node = y.node
    · have htp_τy : τ.outType = y.inType := by
        by_contra hne_tp; exact hnby (breakCond_iff.mpr (Or.inl ⟨hne_τy, hne_tp⟩))
      have hy_node : y.node = σ.node := hne_τy.symm.trans hnode.symm
      have hy_in : y.inType = .dir := htp_τy.symm.trans hτo
      have hne_xy : x.node ≠ y.node := hy_node ▸ hne_xσ
      apply hbc.not_indep
      cases hyo : y.outType with
      | dir =>
        exact indep_iff.mpr ⟨hne_xy, Or.inr (Or.inr ⟨hy_node ▸ hlt_σx, Or.inl ⟨hy_in, hyo⟩⟩)⟩
      | file =>
        exfalso; apply hbc.not_orderRel
        exact orderRel_iff.mpr (Or.inl ⟨hy_node ▸ hx_down.1, hx_down.2.1, hx_down.2.2,
          hy_in, Or.inl hyo⟩)
      | empty =>
        exfalso; apply hbc.not_orderRel
        exact orderRel_iff.mpr (Or.inl ⟨hy_node ▸ hx_down.1, hx_down.2.1, hx_down.2.2,
          hy_in, Or.inr hyo⟩)
    · have hind_or_ord : Indep T τ y ∨ OrderRel T τ y := by
        by_cases hind : Indep T τ y
        · exact Or.inl hind
        · right; by_contra hnord
          exact hnby (breakCond_iff.mpr (Or.inr ⟨hne_τy, hnord, hind⟩))
      rcases hind_or_ord with hind_τy | hord_τy
      · apply hbc.not_indep
        have hne_xy : x.node ≠ y.node := by
          intro hxy
          rcases (indep_iff.mp hind_τy).2 with hinc | ⟨hlt, hty⟩ | ⟨hlt, hty⟩
          · exact (T.indepNodes_iff.mp hinc).1 (T.le_of_lt (hxy ▸ hnode ▸ hlt_σx))
          · rcases hty with ⟨h1, _⟩ | hye
            · exact hτi h1
            · exact hbc.not_break_same hxy (hx_down.2.2.trans hye.1.symm)
          · exact T.lt_asymm (hnode ▸ hlt_σx) (hxy ▸ hlt)
        refine indep_iff.mpr ⟨hne_xy, ?_⟩
        rcases (indep_iff.mp hind_τy).2 with hinc | ⟨hlt, hty⟩ | ⟨hlt, hty⟩
        · have hinc' : T.IndepNodes σ.node y.node := hnode ▸ hinc
          refine Or.inl (T.indepNodes_iff.mpr ⟨fun hxy ↦ ?_, fun hyx ↦ ?_⟩)
          · exact (T.indepNodes_iff.mp hinc').1 (T.le_trans (T.le_of_lt hlt_σx) hxy)
          · rcases T.comparable_of_le_of_le (T.le_of_lt hlt_σx) hyx with h | h
            · exact (T.indepNodes_iff.mp hinc').1 h
            · exact (T.indepNodes_iff.mp hinc').2 h
        · rcases hty with ⟨h1, _⟩ | hye
          · exact absurd h1 hτi
          · have hlt' : T.lt σ.node y.node := hnode ▸ hlt
            rcases node_lt_trichotomy T hne_xy with hinc | hxy | hyx
            · exact Or.inl hinc
            · exact Or.inr (Or.inl ⟨hxy, Or.inr hye⟩)
            · exact absurd (T.le_parent_of_lt hyx hx_down.1)
                (fun hle ↦ T.lt_irrefl _ (T.lt_of_lt_of_le hlt' hle))
        · rcases hty with hyd | ⟨_, h2⟩
          · exact Or.inr (Or.inr ⟨T.lt_trans (hnode ▸ hlt) hlt_σx, Or.inl hyd⟩)
          · rw [hτo] at h2; cases h2
      · rcases orderRel_iff.mp hord_τy with ⟨_, _, hτo', _, _⟩ | ⟨hp_y, _, _, hyi, _⟩
        · rw [hτo] at hτo'; cases hτo'
        · have hp_y' : T.parent y.node = some σ.node := hnode ▸ hp_y
          by_cases hxy : x.node = y.node
          · exact hbc.not_break_same hxy (hx_down.2.2.trans hyi.symm)
          · have hinc : T.IndepNodes x.node y.node := T.indepNodes_iff.mpr ⟨fun hle ↦ by
              rcases T.le_iff_eq_or_lt.mp hle with heq | hlt
              · exact hxy heq
              · exact T.lt_irrefl _ (T.lt_of_lt_of_le hlt_σx (T.le_parent_of_lt hlt hp_y')),
              fun hle ↦ by
                rcases T.le_iff_eq_or_lt.mp hle with heq | hlt
                · exact hxy heq.symm
                · exact T.lt_irrefl _ (T.lt_of_lt_of_le (T.lt_of_parent hp_y')
                    (T.le_parent_of_lt hlt hx_down.1))⟩
            exact hbc.not_indep (indep_iff.mpr ⟨hxy, Or.inl hinc⟩)

theorem caseA_ukv_p1_not_lt {T : NodeStructure N}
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
    (hnlt_u : ¬ T.lt σ.node
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD u σ).node) :
    Wequiv T (listW (pre ++ [σ, τ] ++ post)) 0 := by
  classical
  let ω : Command N D F E := ⟨σ.node, σ.inType, τ.outVal⟩
  let f := fun i ↦ (pre ++ [ω] ++ post).getD i σ
  let k₀ := pre.length
  let s := List.range (k₀ + 1 + post.length)
  let bucket : ℕ → ℕ := fun m ↦
    if m < u then 0
    else if m = u then 4
    else if m = k₀ then 2
    else if m = v then 5
    else if m < k₀ then if m ∈ p₁ then 0 else if T.lt σ.node (f m).node then 1 else 6
    else if m < v then if m ∈ p₁ then 3 else 7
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
      bucket m = if m < k₀ then 0 else if m = k₀ then 2 else if m < v then 3 else 7 := by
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
  have hlt_k0_le6 : ∀ m, m < k₀ → bucket m ≤ 6 := fun m hm ↦ by
    dsimp [bucket]
    by_cases h1 : m < u
    · rw [ite_of_pos h1]; decide
    · rw [ite_of_neg h1]; by_cases h2 : m = u
      · rw [ite_of_pos h2]; decide
      · rw [ite_of_neg h2, ite_of_neg hm.ne, ite_of_neg (by omega), ite_of_pos hm]
        by_cases h6 : m ∈ p₁
        · rw [ite_of_pos h6]; decide
        · rw [ite_of_neg h6]; by_cases h7 : T.lt σ.node (f m).node
          · rw [ite_of_pos h7]; decide
          · rw [ite_of_neg h7]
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
      have hbi_ge6 : 6 ≤ bucket i := by omega
      have hiu_ne : i ≠ u := fun heq ↦ by
        subst i
        have : bucket u = 4 := by dsimp [bucket]; rw [ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl]
        omega
      have hi_np1 : i ∉ p₁ := fun hip1 ↦ by
        rw [hp1_bucket i hip1] at hbi_ge6
        split_ifs at hbi_ge6 <;> omega
      have hip2 : i ∈ p₂ := hp_mem_p2 i hi hiu_ne hij.ne hi_np1
      exact hsp.indep hij (by rw [hπ]; exact precedes_v_right hip2)
    · have hj_p2 : j ∈ p₂ := hp_mem_p2 j hj hju_gt.ne' hjv hj_np1
      have hjk0 : j ≠ k₀ := fun h ↦ hj_np1 (h ▸ hk₀_p1)
      by_cases hjk_lt : j < k₀
      · by_cases hlt_j : T.lt σ.node (f j).node
        · have hbj1 : bucket j = 1 := by
            dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hju_gt.ne', ite_of_neg hjk0,
              ite_of_neg hjv, ite_of_pos hjk_lt, ite_of_neg hj_np1, ite_of_pos hlt_j]
          have hik_lt : i < k₀ := by omega
          have hi_np1 : i ∉ p₁ := fun hip1 ↦ by
            rw [hp1_bucket i hip1, ite_of_pos hik_lt] at hbj
            omega
          by_cases hiu_eq : i = u
          · subst i; exact caseA_indep_of_not_lt_omega hτo hind_uω hnlt_u hlt_j
          · have hiu_gt : u < i := by
              by_contra hle
              have : bucket i = 0 := by
                dsimp [bucket]; rw [ite_of_pos (lt_of_le_of_ne (Nat.not_lt.mp hle) hiu_eq)]
              omega
            have hnlt_i : ¬ T.lt σ.node (f i).node := fun hlti ↦ by
              have : bucket i = 1 := by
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
          have := hlt_k0_le6 i (by omega)
          omega
      · have hbj7 : bucket j = 7 := by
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
    have hk2 : bucket k₀ = 2 := by
      dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg huk.ne', ite_of_pos rfl]
    rw [hk2] at hcross
    rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hmu_le : u ≤ m := by
        by_contra hlt
        have : bucket m = 0 := by dsimp [bucket]; rw [ite_of_pos (Nat.not_le.mp hlt)]
        omega
      rcases eq_or_lt_of_le hmu_le with rfl | hmu_gt
      · exact caseA_indep_of_not_badA hnode hτo hind_uω.symm (fun h ↦ hnlt_u (badA_iff.mp h).1)
      · have hmp1 : m ∉ p₁ := fun hmem ↦ by
          rw [hp1_bucket m hmem, ite_of_pos h1] at h2; omega
        have hnlt_m : ¬ T.lt σ.node (f m).node := fun hlt ↦ by
          have : bucket m = 1 := by
            dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg hmu_gt.ne', ite_of_neg hne,
              ite_of_neg (by omega), ite_of_pos h1, ite_of_neg hmp1, ite_of_pos hlt]
          omega
        have hmp2 : m ∈ p₂ := hp_mem_p2 m hm hmu_gt.ne' (by omega) hmp1
        have hind_ωm : Indep T ω (f m) := by
          rw [← hf_k0]
          exact (hsp.indep h1 (by rw [hπ]; exact precedes_left_right hk₀_p1 hmp2)).symm
        exact caseA_indep_of_not_badA hnode hτo hind_ωm (fun h ↦ hnlt_m (badA_iff.mp h).1)
    · have hge3 : 3 ≤ bucket m := by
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
  have hsw := swapStar_bucket_expand pre post σ τ hsp 8 bucket hb_lt hbucket hk₀_cross
  have hfu : s.filter (fun i ↦ decide (bucket i = 4)) = [u] :=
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
  obtain ⟨L₁, L₂, hsplit⟩ := list_pair_adj_of_filter_singletons 8 bucket s
    (fun i ↦ if i = k₀ then [k₀, k₀ + 1] else if i < k₀ then [i] else [i + 1])
    (fun i ↦ (pre ++ [σ, τ] ++ post).getD i σ) 4 u v hfu hfv (by omega)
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

end RewritingContractionCaseA2

end

end Papers.arxiv_2110_06313
