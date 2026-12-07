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

/-!
# Same-Side Breaking Cases for Contraction Lift

This module handles the two same-side breaking cases (`v < pre.length` and `pre.length < u`) in
the contraction-breaking lift for Theorem `` of *Algebra of Data
Reconciliation* (`arXiv:2110.06313v3`) under standard Lean axioms.

## Main declarations

* `wequiv_zero_of_break_lt_k0`, `wequiv_zero_of_break_gt_k0`.

## Source correspondence

* Contraction preservation step in Theorem `` (same-side breaking pairs).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2110_06313

public section

universe u v w z

section RewritingContractionBreak

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

theorem wequiv_zero_of_break_lt_k0 {T : NodeStructure N}
    (pre post : List (Command N D F E)) (σ τ : Command N D F E) {π p₁ p₂ : List ℕ} {u v : ℕ}
    (hsp : SwapPerm T
      (fun i ↦ (pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD i σ)
      (List.range (pre.length + 1 + post.length)) π)
    (hπ : π = p₁ ++ [u, v] ++ p₂) (huv : u < v) (hvk : v < pre.length)
    (hbc : BreakCond T
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD u σ)
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD v σ)) :
    Wequiv T (listW (pre ++ [σ, τ] ++ post)) 0 := by
  classical
  let ω : Command N D F E := ⟨σ.node, σ.inType, τ.outVal⟩
  let s := List.range (pre.length + 1 + post.length)
  let bucket : ℕ → ℕ := fun m ↦
    if m < u then 0
    else if m = u then 1
    else if m = v then 2
    else if m < pre.length then if m < v ∧ m ∈ p₁ then 0 else 3
    else if m = pre.length then 4 else 5
  have hb_lt : ∀ m ∈ s, bucket m < 6 := fun m _ ↦ by
    dsimp [bucket]
    by_cases h1 : m < u
    · rw [ite_of_pos h1]; decide
    · rw [ite_of_neg h1]; by_cases h2 : m = u
      · rw [ite_of_pos h2]; decide
      · rw [ite_of_neg h2]; by_cases h3 : m = v
        · rw [ite_of_pos h3]; decide
        · rw [ite_of_neg h3]; by_cases h4 : m < pre.length
          · rw [ite_of_pos h4]; by_cases h5 : m < v ∧ m ∈ p₁
            · rw [ite_of_pos h5]; decide
            · rw [ite_of_neg h5]; decide
          · rw [ite_of_neg h4]; by_cases h6 : m = pre.length
            · rw [ite_of_pos h6]; decide
            · rw [ite_of_neg h6]; decide
  have hbucket : ∀ i ∈ s, ∀ j ∈ s, i < j → Precedes π i j → bucket j < bucket i →
      Indep T ((pre ++ [ω] ++ post).getD i σ) ((pre ++ [ω] ++ post).getD j σ) := by
    intro i hi j hj hij _ hbj
    have hi_π : i ∈ p₁ ++ [u, v] ++ p₂ := hπ ▸ hsp.perm.mem_iff.mpr hi
    have hj_lt : j < pre.length := by
      by_contra hnl
      by_cases hil : i < pre.length
      · have hbi_le : bucket i ≤ 3 := by
          dsimp [bucket]
          by_cases h1 : i < u
          · rw [ite_of_pos h1]; decide
          · rw [ite_of_neg h1]; by_cases h2 : i = u
            · rw [ite_of_pos h2]; decide
            · rw [ite_of_neg h2]; by_cases h3 : i = v
              · rw [ite_of_pos h3]; decide
              · rw [ite_of_neg h3, ite_of_pos hil]; by_cases h5 : i < v ∧ i ∈ p₁
                · rw [ite_of_pos h5]; decide
                · rw [ite_of_neg h5]
        have hbj_ge : 4 ≤ bucket j := by
          dsimp [bucket]
          rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg hnl]
          by_cases h6 : j = pre.length
          · rw [ite_of_pos h6]
          · rw [ite_of_neg h6]; decide
        omega
      · have hbj5 : bucket j = 5 := by
          dsimp [bucket]
          rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg (by omega),
            ite_of_neg hnl, ite_of_neg (by omega)]
        have hbi_le5 : bucket i ≤ 5 := Nat.lt_succ_iff.mp (hb_lt i hi)
        omega
    have hiu : u ≤ i := by
      by_contra hlt
      have : bucket i = 0 := by dsimp [bucket]; rw [ite_of_pos (Nat.not_le.mp hlt)]
      omega
    have hj_gt : u < j := by omega
    by_cases hjv : j = v
    · subst j
      have hbi : 2 < bucket i := by
        have hbv : bucket v = 2 := by
          dsimp [bucket]; rw [ite_of_neg (by omega), ite_of_neg huv.ne', ite_of_pos rfl]
        omega
      have hip : i ∉ p₁ := by
        intro hmem
        have : bucket i ≤ 1 := by
          dsimp [bucket]
          rw [ite_of_neg (by omega)]
          by_cases h2 : i = u
          · rw [ite_of_pos h2]
          · rw [ite_of_neg h2, ite_of_neg hij.ne, ite_of_pos (by omega),
              ite_of_pos ⟨hij, hmem⟩]
            decide
        omega
      rcases mem_pair_split hi_π (by
        intro heq; have hbu : bucket u = 1 := by
          dsimp [bucket]; rw [ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl]
        rw [heq] at hbi; omega) hij.ne with h | hi_p2
      · exact absurd h hip
      · exact hsp.indep hij (by rw [hπ]; exact precedes_v_right hi_p2)
    · have hj_p1 : j < v ∧ j ∈ p₁ := by
        by_contra hnot
        have hbj3 : bucket j = 3 := by
          dsimp [bucket]
          rw [ite_of_neg (by omega), ite_of_neg hj_gt.ne', ite_of_neg hjv,
            ite_of_pos hj_lt, ite_of_neg hnot]
        have hbi3 : bucket i ≤ 3 := by
          have hil : i < pre.length := by omega
          dsimp [bucket]
          by_cases h1 : i < u
          · rw [ite_of_pos h1]; decide
          · rw [ite_of_neg h1]; by_cases h2 : i = u
            · rw [ite_of_pos h2]; decide
            · rw [ite_of_neg h2]; by_cases h3 : i = v
              · rw [ite_of_pos h3]; decide
              · rw [ite_of_neg h3, ite_of_pos hil]; by_cases h5 : i < v ∧ i ∈ p₁
                · rw [ite_of_pos h5]; decide
                · rw [ite_of_neg h5]
        omega
      by_cases hiu_eq : i = u
      · subst i; exact hsp.indep hij (by rw [hπ]; exact precedes_left_u hj_p1.2)
      · have hip : i ∉ p₁ := by
          intro hmem
          have : bucket i = 0 := by
            dsimp [bucket]
            rw [ite_of_neg (by omega), ite_of_neg hiu_eq, ite_of_neg (by omega),
              ite_of_pos (by omega), ite_of_pos ⟨by omega, hmem⟩]
          omega
        rcases mem_pair_split hi_π hiu_eq (by omega) with h | hi_p2
        · exact absurd h hip
        · exact hsp.indep hij (by rw [hπ]; exact precedes_left_right hj_p1.2 hi_p2)
  have hk₀_cross : ∀ m ∈ s, m ≠ pre.length →
      (m < pre.length ∧ bucket pre.length ≤ bucket m ∨
        pre.length < m ∧ bucket m ≤ bucket pre.length) →
      Indep T σ ((pre ++ [ω] ++ post).getD m σ) ∧
      Indep T τ ((pre ++ [ω] ++ post).getD m σ) := by
    intro m _ hne hcross
    have hk4 : bucket pre.length = 4 := by
      dsimp [bucket]
      rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg hvk.ne',
        ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl]
    rw [hk4] at hcross
    rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hb3 : bucket m ≤ 3 := by
        dsimp [bucket]
        by_cases hm1 : m < u
        · rw [ite_of_pos hm1]; decide
        · rw [ite_of_neg hm1]; by_cases hm2 : m = u
          · rw [ite_of_pos hm2]; decide
          · rw [ite_of_neg hm2]; by_cases hm3 : m = v
            · rw [ite_of_pos hm3]; decide
            · rw [ite_of_neg hm3, ite_of_pos h1]; by_cases hm5 : m < v ∧ m ∈ p₁
              · rw [ite_of_pos hm5]; decide
              · rw [ite_of_neg hm5]
      omega
    · have hb5 : bucket m = 5 := by
        dsimp [bucket]
        rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg (by omega),
          ite_of_neg (by omega), ite_of_neg hne]
      omega
  have hsw := swapStar_bucket_expand pre post σ τ hsp 6 bucket hb_lt hbucket hk₀_cross
  have hfu : s.filter (fun i ↦ decide (bucket i = 1)) = [u] :=
    filter_range_singleton_prop (by omega) fun m _ ↦ by
      dsimp [bucket]
      by_cases h1 : m < u
      · rw [ite_of_pos h1]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
      · rw [ite_of_neg h1]; by_cases h2 : m = u
        · rw [ite_of_pos h2]; exact ⟨fun _ ↦ h2, fun _ ↦ rfl⟩
        · rw [ite_of_neg h2]; by_cases h3 : m = v
          · rw [ite_of_pos h3]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
          · rw [ite_of_neg h3]; by_cases h4 : m < pre.length
            · rw [ite_of_pos h4]; by_cases h5 : m < v ∧ m ∈ p₁
              · rw [ite_of_pos h5]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
              · rw [ite_of_neg h5]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
            · rw [ite_of_neg h4]; by_cases h6 : m = pre.length
              · rw [ite_of_pos h6]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
              · rw [ite_of_neg h6]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
  have hfv : s.filter (fun i ↦ decide (bucket i = 2)) = [v] :=
    filter_range_singleton_prop (by omega) fun m _ ↦ by
      dsimp [bucket]
      by_cases h1 : m < u
      · rw [ite_of_pos h1]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
      · rw [ite_of_neg h1]; by_cases h2 : m = u
        · rw [ite_of_pos h2]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
        · rw [ite_of_neg h2]; by_cases h3 : m = v
          · rw [ite_of_pos h3]; exact ⟨fun _ ↦ h3, fun _ ↦ rfl⟩
          · rw [ite_of_neg h3]; by_cases h4 : m < pre.length
            · rw [ite_of_pos h4]; by_cases h5 : m < v ∧ m ∈ p₁
              · rw [ite_of_pos h5]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h3⟩
              · rw [ite_of_neg h5]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h3⟩
            · rw [ite_of_neg h4]; by_cases h6 : m = pre.length
              · rw [ite_of_pos h6]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h3⟩
              · rw [ite_of_neg h6]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h3⟩
  obtain ⟨L₁, L₂, hsplit⟩ := list_pair_adj_of_filter_singletons 6 bucket s
    (fun i ↦ if i = pre.length then [pre.length, pre.length + 1]
      else if i < pre.length then [i] else [i + 1])
    (fun i ↦ (pre ++ [σ, τ] ++ post).getD i σ) 1 u v hfu hfv (by omega)
  have hu_ne : u ≠ pre.length := by omega
  have hv_ne : v ≠ pre.length := by omega
  have hu_lt : u < pre.length := by omega
  have hv_lt : v < pre.length := by omega
  have hgu : (pre ++ [σ, τ] ++ post).getD u σ = (pre ++ [ω] ++ post).getD u σ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
      List.getElem_append_left (by simp; omega), List.getElem_append_left hu_lt,
      List.getElem_append_left (by simp; omega), List.getElem_append_left hu_lt]
  have hgv : (pre ++ [σ, τ] ++ post).getD v σ = (pre ++ [ω] ++ post).getD v σ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
      List.getElem_append_left (by simp; omega), List.getElem_append_left hv_lt,
      List.getElem_append_left (by simp; omega), List.getElem_append_left hv_lt]
  rw [ite_of_neg hu_ne, ite_of_pos hu_lt, ite_of_neg hv_ne, ite_of_pos hv_lt] at hsplit
  simp only [List.map_cons, List.map_nil] at hsplit
  rw [hgu, hgv] at hsplit
  exact wequiv_zero_of_swap_break hsw (by simpa [List.append_assoc] using hsplit) hbc

theorem wequiv_zero_of_break_gt_k0 {T : NodeStructure N}
    (pre post : List (Command N D F E)) (σ τ : Command N D F E) {π p₁ p₂ : List ℕ} {u v : ℕ}
    (hsp : SwapPerm T
      (fun i ↦ (pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD i σ)
      (List.range (pre.length + 1 + post.length)) π)
    (hπ : π = p₁ ++ [u, v] ++ p₂) (huv : u < v) (hku : pre.length < u)
    (hv_len : v < pre.length + 1 + post.length)
    (hbc : BreakCond T
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD u σ)
      ((pre ++ [(⟨σ.node, σ.inType, τ.outVal⟩ : Command N D F E)] ++ post).getD v σ)) :
    Wequiv T (listW (pre ++ [σ, τ] ++ post)) 0 := by
  classical
  let ω : Command N D F E := ⟨σ.node, σ.inType, τ.outVal⟩
  let s := List.range (pre.length + 1 + post.length)
  let bucket : ℕ → ℕ := fun m ↦
    if m < pre.length then 0
    else if m = pre.length then 1
    else if m = u then 3
    else if m = v then 4
    else if m < u then 2
    else if m < v ∧ m ∈ p₁ then 2 else 5
  have hb_lt : ∀ m ∈ s, bucket m < 6 := fun m _ ↦ by
    dsimp [bucket]
    by_cases h1 : m < pre.length
    · rw [ite_of_pos h1]; decide
    · rw [ite_of_neg h1]; by_cases h2 : m = pre.length
      · rw [ite_of_pos h2]; decide
      · rw [ite_of_neg h2]; by_cases h3 : m = u
        · rw [ite_of_pos h3]; decide
        · rw [ite_of_neg h3]; by_cases h4 : m = v
          · rw [ite_of_pos h4]; decide
          · rw [ite_of_neg h4]; by_cases h5 : m < u
            · rw [ite_of_pos h5]; decide
            · rw [ite_of_neg h5]; by_cases h6 : m < v ∧ m ∈ p₁
              · rw [ite_of_pos h6]; decide
              · rw [ite_of_neg h6]; decide
  have hbucket : ∀ i ∈ s, ∀ j ∈ s, i < j → Precedes π i j → bucket j < bucket i →
      Indep T ((pre ++ [ω] ++ post).getD i σ) ((pre ++ [ω] ++ post).getD j σ) := by
    intro i hi j hj hij _ hbj
    have hi_π : i ∈ p₁ ++ [u, v] ++ p₂ := hπ ▸ hsp.perm.mem_iff.mpr hi
    have hki : pre.length < i := by
      by_contra hle
      by_cases hil : i < pre.length
      · have : bucket i = 0 := by dsimp [bucket]; rw [ite_of_pos hil]
        omega
      · have hieq : i = pre.length := by omega
        have hbi1 : bucket i = 1 := by dsimp [bucket]; rw [ite_of_neg hil, ite_of_pos hieq]
        have hnl : ¬ j < pre.length := by omega
        have hne : j ≠ pre.length := by omega
        have hbj2 : 2 ≤ bucket j := by
          dsimp [bucket]
          rw [ite_of_neg hnl, ite_of_neg hne]
          by_cases h3 : j = u
          · rw [ite_of_pos h3]; decide
          · rw [ite_of_neg h3]; by_cases h4 : j = v
            · rw [ite_of_pos h4]; decide
            · rw [ite_of_neg h4]; by_cases h5 : j < u
              · rw [ite_of_pos h5]
              · rw [ite_of_neg h5]; by_cases h6 : j < v ∧ j ∈ p₁
                · rw [ite_of_pos h6]
                · rw [ite_of_neg h6]; decide
        omega
    by_cases hjv : j = v
    · subst j
      have hbv4 : bucket v = 4 := by
        dsimp [bucket]
        rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg huv.ne', ite_of_pos rfl]
      have hi5 : bucket i = 5 := by
        have hle5 : bucket i ≤ 5 := Nat.lt_succ_iff.mp (hb_lt i hi)
        omega
      have hiu : i ≠ u := by
        intro heq; subst i
        have : bucket u = 3 := by
          dsimp [bucket]
          rw [ite_of_neg (by omega), ite_of_neg hku.ne', ite_of_pos rfl]
        omega
      have hip : i ∉ p₁ := by
        intro hmem
        have : bucket i ≤ 2 := by
          dsimp [bucket]
          rw [ite_of_neg (by omega), ite_of_neg hki.ne', ite_of_neg hiu, ite_of_neg hij.ne]
          by_cases h5 : i < u
          · rw [ite_of_pos h5]
          · rw [ite_of_neg h5, ite_of_pos ⟨hij, hmem⟩]
        omega
      rcases mem_pair_split hi_π hiu hij.ne with h | hi_p2
      · exact absurd h hip
      · exact hsp.indep hij (by rw [hπ]; exact precedes_v_right hi_p2)
    · have hju : u < j := by
        by_contra hle
        have hiu : i < u := by omega
        have hbi2 : bucket i = 2 := by
          dsimp [bucket]
          rw [ite_of_neg (by omega), ite_of_neg hki.ne', ite_of_neg hiu.ne,
            ite_of_neg (by omega), ite_of_pos hiu]
        have hbj_ge2 : 2 ≤ bucket j := by
          dsimp [bucket]
          rw [ite_of_neg (by omega), ite_of_neg (by omega)]
          by_cases h3 : j = u
          · rw [ite_of_pos h3]; decide
          · rw [ite_of_neg h3, ite_of_neg (by omega), ite_of_pos (by omega)]
        omega
      have hj_p1 : j < v ∧ j ∈ p₁ := by
        by_contra hnot
        have hbj5 : bucket j = 5 := by
          dsimp [bucket]
          rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg hju.ne',
            ite_of_neg hjv, ite_of_neg (by omega), ite_of_neg hnot]
        have hle5 : bucket i ≤ 5 := Nat.lt_succ_iff.mp (hb_lt i hi)
        omega
      by_cases hiu_eq : i = u
      · subst i; exact hsp.indep hij (by rw [hπ]; exact precedes_left_u hj_p1.2)
      · have hip : i ∉ p₁ := by
          intro hmem
          have : bucket i = 2 := by
            dsimp [bucket]
            rw [ite_of_neg (by omega), ite_of_neg hki.ne', ite_of_neg hiu_eq,
              ite_of_neg (by omega)]
            by_cases h5 : i < u
            · rw [ite_of_pos h5]
            · rw [ite_of_neg h5, ite_of_pos ⟨by omega, hmem⟩]
          have : bucket j = 2 := by
            dsimp [bucket]
            rw [ite_of_neg (by omega), ite_of_neg (by omega), ite_of_neg hju.ne',
              ite_of_neg hjv, ite_of_neg (by omega), ite_of_pos hj_p1]
          omega
        rcases mem_pair_split hi_π hiu_eq (by omega) with h | hi_p2
        · exact absurd h hip
        · exact hsp.indep hij (by rw [hπ]; exact precedes_left_right hj_p1.2 hi_p2)
  have hk₀_cross : ∀ m ∈ s, m ≠ pre.length →
      (m < pre.length ∧ bucket pre.length ≤ bucket m ∨
        pre.length < m ∧ bucket m ≤ bucket pre.length) →
      Indep T σ ((pre ++ [ω] ++ post).getD m σ) ∧
      Indep T τ ((pre ++ [ω] ++ post).getD m σ) := by
    intro m _ hne hcross
    have hk1 : bucket pre.length = 1 := by
      dsimp [bucket]; rw [ite_of_neg (Nat.lt_irrefl _), ite_of_pos rfl]
    rw [hk1] at hcross
    rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hb0 : bucket m = 0 := by dsimp [bucket]; rw [ite_of_pos h1]
      omega
    · have hb2 : 2 ≤ bucket m := by
        dsimp [bucket]
        rw [ite_of_neg (by omega), ite_of_neg hne]
        by_cases h3 : m = u
        · rw [ite_of_pos h3]; decide
        · rw [ite_of_neg h3]; by_cases h4 : m = v
          · rw [ite_of_pos h4]; decide
          · rw [ite_of_neg h4]; by_cases h5 : m < u
            · rw [ite_of_pos h5]
            · rw [ite_of_neg h5]; by_cases h6 : m < v ∧ m ∈ p₁
              · rw [ite_of_pos h6]
              · rw [ite_of_neg h6]; decide
      omega
  have hsw := swapStar_bucket_expand pre post σ τ hsp 6 bucket hb_lt hbucket hk₀_cross
  have hfu : s.filter (fun i ↦ decide (bucket i = 3)) = [u] :=
    filter_range_singleton_prop (by omega) fun m _ ↦ by
      dsimp [bucket]
      by_cases h1 : m < pre.length
      · rw [ite_of_pos h1]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
      · rw [ite_of_neg h1]; by_cases h2 : m = pre.length
        · rw [ite_of_pos h2]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
        · rw [ite_of_neg h2]; by_cases h3 : m = u
          · rw [ite_of_pos h3]; exact ⟨fun _ ↦ h3, fun _ ↦ rfl⟩
          · rw [ite_of_neg h3]; by_cases h4 : m = v
            · rw [ite_of_pos h4]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h3⟩
            · rw [ite_of_neg h4]; by_cases h5 : m < u
              · rw [ite_of_pos h5]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h3⟩
              · rw [ite_of_neg h5]; by_cases h6 : m < v ∧ m ∈ p₁
                · rw [ite_of_pos h6]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h3⟩
                · rw [ite_of_neg h6]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h3⟩
  have hfv : s.filter (fun i ↦ decide (bucket i = 4)) = [v] :=
    filter_range_singleton_prop hv_len fun m _ ↦ by
      dsimp [bucket]
      by_cases h1 : m < pre.length
      · rw [ite_of_pos h1]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
      · rw [ite_of_neg h1]; by_cases h2 : m = pre.length
        · rw [ite_of_pos h2]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
        · rw [ite_of_neg h2]; by_cases h3 : m = u
          · rw [ite_of_pos h3]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
          · rw [ite_of_neg h3]; by_cases h4 : m = v
            · rw [ite_of_pos h4]; exact ⟨fun _ ↦ h4, fun _ ↦ rfl⟩
            · rw [ite_of_neg h4]; by_cases h5 : m < u
              · rw [ite_of_pos h5]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h4⟩
              · rw [ite_of_neg h5]; by_cases h6 : m < v ∧ m ∈ p₁
                · rw [ite_of_pos h6]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h4⟩
                · rw [ite_of_neg h6]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h h4⟩
  obtain ⟨L₁, L₂, hsplit⟩ := list_pair_adj_of_filter_singletons 6 bucket s
    (fun i ↦ if i = pre.length then [pre.length, pre.length + 1]
      else if i < pre.length then [i] else [i + 1])
    (fun i ↦ (pre ++ [σ, τ] ++ post).getD i σ) 3 u v hfu hfv (by omega)
  have hu_ne : u ≠ pre.length := by omega
  have hv_ne : v ≠ pre.length := by omega
  have hnu : ¬ u < pre.length := by omega
  have hnv : ¬ v < pre.length := by omega
  have hgu : (pre ++ [σ, τ] ++ post).getD (u + 1) σ = (pre ++ [ω] ++ post).getD u σ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some]
    have h1 : (pre ++ [σ, τ]).length ≤ u + 1 := by simp; omega
    have h2 : (pre ++ [ω]).length ≤ u := by simp; omega
    rw [List.getElem_append_right h1, List.getElem_append_right h2]
    congr 1; simp
  have hgv : (pre ++ [σ, τ] ++ post).getD (v + 1) σ = (pre ++ [ω] ++ post).getD v σ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some]
    have h1 : (pre ++ [σ, τ]).length ≤ v + 1 := by simp; omega
    have h2 : (pre ++ [ω]).length ≤ v := by simp; omega
    rw [List.getElem_append_right h1, List.getElem_append_right h2]
    congr 1; simp
  rw [ite_of_neg hu_ne, ite_of_neg hv_ne, ite_of_neg hnu, ite_of_neg hnv] at hsplit
  simp only [List.map_cons, List.map_nil] at hsplit
  rw [hgu, hgv] at hsplit
  exact wequiv_zero_of_swap_break hsw (by simpa [List.append_assoc] using hsplit) hbc

end RewritingContractionBreak

end

end Papers.arxiv_2110_06313
