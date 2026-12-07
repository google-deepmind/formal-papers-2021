module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samvel Kh. Darbinyan, Gregory Z. Gutin, "On
   d-panconnected tournaments with large semidegrees", arXiv:2112.08807 (v1),
   https://arxiv.org/abs/2112.08807, DOI: https://doi.org/10.1016/j.disc.2022.112931. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_08807.Defs

/-!
# Subset-Constrained Path Surgery Builders and Chord-Exclusion Lemmas

This module develops multi-block path surgery builders inside `{z} ∪ V(P)` and proves the two
chord-exclusion lemmas (`Lemmas 3.3` and `3.4`) of Darbinyan and Gutin (`arXiv:2112.08807v1`,
`main.tex`, Section 3, L294–389) under standard Lean axioms:

1. **Subset-constrained multi-block surgery** (`exists_isDirectedPathFromTo_subset_of_blocks`,
   `exists_path_blocks_5`, `exists_path_blocks_6_z2`, `exists_path_blocks_6_z3`,
   `exists_path_blocks_7_z3`): specializes `hasDirectedPathOfLength_induce_compl_of_blocks` to
   produce simple `(x 0, x r)`-paths of length `r + 1` supported inside `{z} ∪ {x 0, ..., x r}`
   from `5`-, `6`-, and `7`-block slice decompositions.
2. **Forward-arc exclusion across a split pivot** (`lemma_3_3`, `lemma_3_4`): given a simple
   path `P = x_0 x_1 ... x_r` in a tournament `T` and an external pivot vertex `z ∉ V(P)`
   satisfying `{x_{α+1}, ..., x_r} → z → {x_0, ..., x_α}` such that no `(x_0, x_r)`-path of
   length `r + 1` has vertex set `{z} ∪ V(P)`, any forward chord `x_s → x_t` forces backward
   orientations on specified prefix-to-suffix vertex pairs. Note that Part (1) of `lemma_3_3`
   holds cleanly for all `a + 2 ≤ s` (hence all `s ≥ 2`), subsuming `s ≥ 3` in the source.

## Main declarations

- `Papers.arxiv_2112_08807.exists_isDirectedPathFromTo_subset_of_blocks`
- `Papers.arxiv_2112_08807.exists_path_blocks_5`,
  `Papers.arxiv_2112_08807.exists_path_blocks_6_z2`,
  `Papers.arxiv_2112_08807.exists_path_blocks_6_z3`,
  `Papers.arxiv_2112_08807.exists_path_blocks_7_z3`
- `Papers.arxiv_2112_08807.lemma_3_3`, `Papers.arxiv_2112_08807.lemma_3_4`

## Source correspondence

- `main.tex` (Section 3, , , L294–389).

## Formalization Notes

- None in this module; see `README.md#formalization-notes` for paper-level statement notes.
-/

public section

namespace Papers.arxiv_2112_08807

open Digraph Finset Function

/-! ### Section 1: Subset-Constrained Multi-Block Path Builders -/

section SubsetBlockBuilder
variable {V : Type*}

/-- Build a directed `(x 0, x r)`-path of length `r + 1` whose vertex set lies inside
`{z} ∪ V(P)` from a valid block decomposition via `hasDirectedPathOfLength_induce_compl_of_blocks`.
-/
theorem exists_isDirectedPathFromTo_subset_of_blocks {D : Digraph V} {x : ℕ → V} {r : ℕ} {z : V}
    (hzP : ∀ i ≤ r, z ≠ x i) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, D.Adj (x i) (x (i + 1))) (blocks : List ((ℕ × ℕ) ⊕ V))
    (hne : blocks ≠ [])
    (hvalid : ∀ b ∈ blocks, match b with
      | .inl (a, c) => a ≤ c ∧ c ≤ r
      | .inr w => w = z)
    (hdisj : blocks.Pairwise fun b₁ b₂ ↦ match b₁, b₂ with
      | .inl (a₁, c₁), .inl (a₂, c₂) => c₁ < a₂ ∨ c₂ < a₁
      | .inr _, .inr _ => False
      | _, _ => True)
    (hhead : pathBlockHead x (blocks.head hne) = x 0)
    (hlast : pathBlockLast x (blocks.getLast hne) = x r)
    (hchain : blocks.IsChain fun b₁ b₂ ↦ D.Adj (pathBlockLast x b₁) (pathBlockHead x b₂))
    (hlen : (blocks.map pathBlockLen).sum = r + 2) :
    ∃ Q : List V, D.IsDirectedPathFromTo Q (x 0) (x r) ∧ Q.length = r + 2 ∧
      ∀ w ∈ Q, w = z ∨ ∃ i ≤ r, w = x i := by
  let S : Set V := {w : V | w ≠ z ∧ ∀ i ≤ r, w ≠ x i}
  have hxS : ∀ i ≤ r, x i ∉ S := fun i hi hmem ↦ hmem.2 i hi rfl
  have hvalid' : ∀ b ∈ blocks, match b with
      | .inl (a, c) => a ≤ c ∧ c ≤ r
      | .inr w => w ∉ S ∧ ∀ i ≤ r, w ≠ x i := by
    intro b hb
    cases b with
    | inl p => exact hvalid (.inl p) hb
    | inr w =>
      have hw : w = z := hvalid (.inr w) hb
      subst hw
      exact ⟨fun hmem ↦ hmem.1 rfl, hzP⟩
  have hdisj' : blocks.Pairwise fun b₁ b₂ ↦ match b₁, b₂ with
      | .inl (a₁, c₁), .inl (a₂, c₂) => c₁ < a₂ ∨ c₂ < a₁
      | .inr w₁, .inr w₂ => w₁ ≠ w₂
      | _, _ => True := by
    refine hdisj.imp fun {b₁ b₂} hp ↦ ?_
    cases b₁ <;> cases b₂ <;> first | exact hp | exact False.elim hp
  obtain ⟨Q', hQ', hlen'⟩ :=
    hasDirectedPathOfLength_induce_compl_of_blocks (D := D) (S := S)
      hxS hinj hadj blocks hne hvalid' hdisj' hhead hlast hchain hlen
  refine ⟨Q'.map Subtype.val, hQ'.map_subtypeVal, (List.length_map _).trans hlen', fun w hw ↦ ?_⟩
  rcases List.mem_map.mp hw with ⟨⟨w', hw'⟩, _, rfl⟩
  change ¬ (w' ≠ z ∧ ∀ i ≤ r, w' ≠ x i) at hw'
  by_contra hcon
  push Not at hcon
  exact hw' ⟨hcon.1, fun i hi ↦ hcon.2 i hi⟩

private lemma mem_nil_iff {α : Type*} {x : α} : x ∈ ([] : List α) ↔ False :=
  ⟨(fun h ↦ nomatch h), False.elim⟩

/-- Five-block surgery producing a simple `(x 0, x r)`-path of length `r + 1` on `{z} ∪ V(P)`
with `z` at block index `2` along `[0..c₀] → [a₁..c₁] → z → [a₂..c₂] → [a₃..r]`. -/
theorem exists_path_blocks_5 {D : Digraph V} {x : ℕ → V} {r : ℕ} {z : V}
    (hzP : ∀ i ≤ r, z ≠ x i) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, D.Adj (x i) (x (i + 1)))
    {c₀ a₁ c₁ a₂ c₂ a₃ : ℕ}
    (hord : a₂ = c₀ + 1 ∧ a₂ ≤ c₂ ∧ a₁ = c₂ + 1 ∧ a₁ ≤ c₁ ∧ a₃ = c₁ + 1 ∧ a₃ ≤ r)
    (h1 : D.Adj (x c₀) (x a₁)) (h2 : D.Adj (x c₁) z)
    (h3 : D.Adj z (x a₂)) (h4 : D.Adj (x c₂) (x a₃)) :
    ∃ Q : List V, D.IsDirectedPathFromTo Q (x 0) (x r) ∧ Q.length = r + 2 ∧
      ∀ w ∈ Q, w = z ∨ ∃ i ≤ r, w = x i := by
  refine exists_isDirectedPathFromTo_subset_of_blocks hzP hinj hadj
    [.inl (0, c₀), .inl (a₁, c₁), .inr z, .inl (a₂, c₂), .inl (a₃, r)]
    (List.cons_ne_nil _ _) ?_ ?_ rfl rfl
    (.cons_cons h1 (.cons_cons h2 (.cons_cons h3 (.cons_cons h4 (.singleton _))))) ?_
  · simp only [List.mem_cons]
    rintro _ (rfl | rfl | rfl | rfl | rfl | hnil) <;>
      first | nomatch hnil | rfl | (dsimp only; omega)
  · rw [List.pairwise_cons, List.pairwise_cons, List.pairwise_cons, List.pairwise_cons,
      iff_true_intro (List.pairwise_singleton _ _)]
    simp only [List.mem_cons, mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, and_true,
      true_and]
    omega
  · change (c₀ + 1 - 0) + ((c₁ + 1 - a₁) + (1 + ((c₂ + 1 - a₂) + ((r + 1 - a₃) + 0)))) = r + 2
    omega

/-- Six-block surgery producing a simple `(x 0, x r)`-path of length `r + 1` on `{z} ∪ V(P)`
with `z` at block index `2` along `[0..c₀] → [a₁..c₁] → z → [a₂..c₂] → [a₃..c₃] → [a₄..r]`. -/
theorem exists_path_blocks_6_z2 {D : Digraph V} {x : ℕ → V} {r : ℕ} {z : V}
    (hzP : ∀ i ≤ r, z ≠ x i) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, D.Adj (x i) (x (i + 1)))
    {c₀ a₁ c₁ a₂ c₂ a₃ c₃ a₄ : ℕ}
    (hord : a₃ = c₀ + 1 ∧ a₃ ≤ c₃ ∧ a₂ = c₃ + 1 ∧ a₂ ≤ c₂ ∧
      a₁ = c₂ + 1 ∧ a₁ ≤ c₁ ∧ a₄ = c₁ + 1 ∧ a₄ ≤ r)
    (h1 : D.Adj (x c₀) (x a₁)) (h2 : D.Adj (x c₁) z) (h3 : D.Adj z (x a₂))
    (h4 : D.Adj (x c₂) (x a₃)) (h5 : D.Adj (x c₃) (x a₄)) :
    ∃ Q : List V, D.IsDirectedPathFromTo Q (x 0) (x r) ∧ Q.length = r + 2 ∧
      ∀ w ∈ Q, w = z ∨ ∃ i ≤ r, w = x i := by
  refine exists_isDirectedPathFromTo_subset_of_blocks hzP hinj hadj
    [.inl (0, c₀), .inl (a₁, c₁), .inr z, .inl (a₂, c₂), .inl (a₃, c₃), .inl (a₄, r)]
    (List.cons_ne_nil _ _) ?_ ?_ rfl rfl
    (.cons_cons h1 (.cons_cons h2 (.cons_cons h3 (.cons_cons h4 (.cons_cons h5 (.singleton _))))))
    ?_
  · simp only [List.mem_cons]
    rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | hnil) <;>
      first | nomatch hnil | rfl | (dsimp only; omega)
  · rw [List.pairwise_cons, List.pairwise_cons, List.pairwise_cons, List.pairwise_cons,
      List.pairwise_cons, iff_true_intro (List.pairwise_singleton _ _)]
    simp only [List.mem_cons, mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, and_true,
      true_and]
    omega
  · change (c₀ + 1 - 0) + ((c₁ + 1 - a₁) + (1 + ((c₂ + 1 - a₂) + ((c₃ + 1 - a₃) +
      ((r + 1 - a₄) + 0))))) = r + 2
    omega

/-- Six-block surgery producing a simple `(x 0, x r)`-path of length `r + 1` on `{z} ∪ V(P)`
with `z` at block index `3` along `[0..c₀] → [a₁..c₁] → [a₂..c₂] → z → [a₃..c₃] → [a₄..r]`. -/
theorem exists_path_blocks_6_z3 {D : Digraph V} {x : ℕ → V} {r : ℕ} {z : V}
    (hzP : ∀ i ≤ r, z ≠ x i) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, D.Adj (x i) (x (i + 1)))
    {c₀ a₁ c₁ a₂ c₂ a₃ c₃ a₄ : ℕ}
    (hord : a₃ = c₀ + 1 ∧ a₃ ≤ c₃ ∧ a₂ = c₃ + 1 ∧ a₂ ≤ c₂ ∧
      a₁ = c₂ + 1 ∧ a₁ ≤ c₁ ∧ a₄ = c₁ + 1 ∧ a₄ ≤ r)
    (h1 : D.Adj (x c₀) (x a₁)) (h2 : D.Adj (x c₁) (x a₂)) (h3 : D.Adj (x c₂) z)
    (h4 : D.Adj z (x a₃)) (h5 : D.Adj (x c₃) (x a₄)) :
    ∃ Q : List V, D.IsDirectedPathFromTo Q (x 0) (x r) ∧ Q.length = r + 2 ∧
      ∀ w ∈ Q, w = z ∨ ∃ i ≤ r, w = x i := by
  refine exists_isDirectedPathFromTo_subset_of_blocks hzP hinj hadj
    [.inl (0, c₀), .inl (a₁, c₁), .inl (a₂, c₂), .inr z, .inl (a₃, c₃), .inl (a₄, r)]
    (List.cons_ne_nil _ _) ?_ ?_ rfl rfl
    (.cons_cons h1 (.cons_cons h2 (.cons_cons h3 (.cons_cons h4 (.cons_cons h5 (.singleton _))))))
    ?_
  · simp only [List.mem_cons]
    rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | hnil) <;>
      first | nomatch hnil | rfl | (dsimp only; omega)
  · rw [List.pairwise_cons, List.pairwise_cons, List.pairwise_cons, List.pairwise_cons,
      List.pairwise_cons, iff_true_intro (List.pairwise_singleton _ _)]
    simp only [List.mem_cons, mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, and_true,
      true_and]
    omega
  · change (c₀ + 1 - 0) + ((c₁ + 1 - a₁) + ((c₂ + 1 - a₂) + (1 + ((c₃ + 1 - a₃) +
      ((r + 1 - a₄) + 0))))) = r + 2
    omega

/-- Seven-block surgery producing a simple `(x 0, x r)`-path of length `r + 1` on `{z} ∪ V(P)` with
`z` at block index `3` along `[0..c₀] → [a₁..c₁] → [a₂..c₂] → z → [a₃..c₃] → [a₄..c₄] → [a₅..r]`.
-/
theorem exists_path_blocks_7_z3 {D : Digraph V} {x : ℕ → V} {r : ℕ} {z : V}
    (hzP : ∀ i ≤ r, z ≠ x i) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, D.Adj (x i) (x (i + 1)))
    {c₀ a₁ c₁ a₂ c₂ a₃ c₃ a₄ c₄ a₅ : ℕ}
    (hord : a₄ = c₀ + 1 ∧ a₄ ≤ c₄ ∧ a₃ = c₄ + 1 ∧ a₃ ≤ c₃ ∧
      a₂ = c₃ + 1 ∧ a₂ ≤ c₂ ∧ a₁ = c₂ + 1 ∧ a₁ ≤ c₁ ∧ a₅ = c₁ + 1 ∧ a₅ ≤ r)
    (h1 : D.Adj (x c₀) (x a₁)) (h2 : D.Adj (x c₁) (x a₂)) (h3 : D.Adj (x c₂) z)
    (h4 : D.Adj z (x a₃)) (h5 : D.Adj (x c₃) (x a₄)) (h6 : D.Adj (x c₄) (x a₅)) :
    ∃ Q : List V, D.IsDirectedPathFromTo Q (x 0) (x r) ∧ Q.length = r + 2 ∧
      ∀ w ∈ Q, w = z ∨ ∃ i ≤ r, w = x i := by
  refine exists_isDirectedPathFromTo_subset_of_blocks hzP hinj hadj
    [.inl (0, c₀), .inl (a₁, c₁), .inl (a₂, c₂), .inr z, .inl (a₃, c₃), .inl (a₄, c₄),
      .inl (a₅, r)]
    (List.cons_ne_nil _ _) ?_ ?_ rfl rfl
    (.cons_cons h1 (.cons_cons h2 (.cons_cons h3 (.cons_cons h4 (.cons_cons h5
      (.cons_cons h6 (.singleton _))))))) ?_
  · simp only [List.mem_cons]
    rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | hnil) <;>
      first | nomatch hnil | rfl | (dsimp only; omega)
  · rw [List.pairwise_cons, List.pairwise_cons, List.pairwise_cons, List.pairwise_cons,
      List.pairwise_cons, List.pairwise_cons, iff_true_intro (List.pairwise_singleton _ _)]
    simp only [List.mem_cons, mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, and_true,
      true_and]
    omega
  · change (c₀ + 1 - 0) + ((c₁ + 1 - a₁) + ((c₂ + 1 - a₂) + (1 + ((c₃ + 1 - a₃) +
      ((c₄ + 1 - a₄) + ((r + 1 - a₅) + 0)))))) = r + 2
    omega

end SubsetBlockBuilder

/-! ### Section 2: Chord-Exclusion Lemmas  -/

section Lemmas33And34
variable {V : Type*}

private lemma parity_step_reach {P : ℕ → Prop} {m k : ℕ}
    (hstep : ∀ i, m ≤ i → i + 2 ≤ k → P i → P (i + 2))
    (hm : P m) (hmk : m ≤ k) (hpar : (k - m) % 2 = 0) : P k := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmk
  have hd_even : d % 2 = 0 := by omega
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hd_even
  have hP2 : ∀ t ≤ q, P (m + 2 * t) := by
    intro t ht
    induction t with
    | zero => simpa using hm
    | succ t ih =>
      have heq : m + 2 * (t + 1) = (m + 2 * t) + 2 := by omega
      rw [heq]
      exact hstep (m + 2 * t) (by omega) (by omega) (ih (by omega))
  have hkq : k = m + 2 * q := by omega
  exact hkq ▸ hP2 q le_rfl

private lemma lemma_3_3_eq_pred {T : Digraph V} (hT : T.IsTournament) {x : ℕ → V} {r α : ℕ}
    (hinj : Set.InjOn x (Set.Icc 0 r)) (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hα : 2 ≤ α ∧ α + 3 ≤ r) {z : V} (hzP : ∀ i ≤ r, z ≠ x i)
    (hz_right : ∀ i, α + 1 ≤ i → i ≤ r → T.Adj (x i) z)
    (hz_left : ∀ i ≤ α, T.Adj z (x i))
    (hnoQ : ¬ ∃ Q : List V, T.IsDirectedPathFromTo Q (x 0) (x r) ∧ Q.length = r + 2 ∧
      ∀ w ∈ Q, w = z ∨ ∃ i ≤ r, w = x i)
    {s t a b j₀ : ℕ} (hs : 1 ≤ s ∧ s + 1 ≤ α) (ht : α + 3 ≤ t ∧ t ≤ r)
    (hst : T.Adj (x s) (x t)) (hb_low : α + 2 ≤ b) (hbt_eq : b = t - 1)
    (hab : T.Adj (x a) (x b)) (hfact1_i : T.Adj (x (a + 1)) (x (b - 1)))
    (hcase_s : (a + 2 ≤ s ∧ j₀ = s + 1) ∨ (a = s - 1 ∧ j₀ = s + 2 ∧ s + 6 ≤ t))
    (hj₀_bound : s + 1 ≤ j₀ ∧ j₀ + 1 ≤ b - 1)
    (hb1_odd : (b - 1 - j₀) % 2 = 1)
    (h_even_adj : ∀ k, j₀ ≤ k → k ≤ b - 1 → (k - j₀) % 2 = 0 → T.Adj (x k) (x (a + 1)))
    (h_odd_adj : ∀ k, j₀ ≤ k → k ≤ b - 1 → (k - j₀) % 2 = 1 → T.Adj (x (a + 1)) (x k)) :
    False := by
  have hxne : ∀ {i j}, i ≤ r → j ≤ r → i ≠ j → x i ≠ x j := fun hi hj hij heq ↦
    hij (hinj ⟨Nat.zero_le _, hi⟩ ⟨Nat.zero_le _, hj⟩ heq)
  have ha_le : a + 1 ≤ s := by rcases hcase_s with ⟨h, _⟩ | ⟨rfl, _⟩ <;> omega
  by_cases hbs1 : T.Adj (x b) (x (s + 1))
  · exact hnoQ (exists_path_blocks_6_z3 hzP hinj hadj
      (c₀ := a) (a₁ := b) (c₁ := b) (a₂ := s + 1) (c₂ := b - 1) (a₃ := a + 1) (c₃ := s) (a₄ := t)
      (by omega) hab hbs1 (hz_right (b - 1) (by omega) (by omega))
      (hz_left (a + 1) (by omega)) hst)
  · have hs1b : T.Adj (x (s + 1)) (x b) :=
      (hT.adj_iff_not_adj (hxne (by omega) (by omega) (by omega))).mpr hbs1
    rcases hcase_s with ⟨ha2, hj₀_eq⟩ | ⟨haeq, hj₀_eq, hts6⟩
    · have h_s2 : T.Adj (x (a + 1)) (x (s + 2)) :=
        h_odd_adj (s + 2) (by omega) (by omega) (by omega)
      exact hnoQ (exists_path_blocks_5 hzP hinj hadj
        (c₀ := a + 1) (a₁ := s + 2) (c₁ := b - 1) (a₂ := a + 2) (c₂ := s + 1) (a₃ := b)
        (by omega) h_s2 (hz_right (b - 1) (by omega) (by omega))
        (hz_left (a + 2) (by omega)) hs1b)
    · have hs_b1 : T.Adj (x s) (x (b - 1)) := by
        rwa [haeq, show s - 1 + 1 = s by omega] at hfact1_i
      by_cases ht_big : α + 4 ≤ t
      · rcases hT.adj_or_adj
            (hxne (by omega) (by omega) (by omega) : x (b - 1) ≠ x (s + 2)) with
          h_up | h_dn
        · exact hnoQ (exists_path_blocks_6_z3 hzP hinj hadj
            (c₀ := s) (a₁ := b - 1) (c₁ := b - 1) (a₂ := s + 2) (c₂ := b - 2)
            (a₃ := s + 1) (c₃ := s + 1) (a₄ := b) (by omega)
            hs_b1 h_up (hz_right (b - 2) (by omega) (by omega))
            (hz_left (s + 1) (by omega)) hs1b)
        · have hs_s3 : T.Adj (x s) (x (s + 3)) := by
            have := h_odd_adj (s + 3) (by omega) (by omega) (by omega)
            rwa [haeq, show s - 1 + 1 = s by omega] at this
          exact hnoQ (exists_path_blocks_5 hzP hinj hadj
            (c₀ := s) (a₁ := s + 3) (c₁ := b - 2) (a₂ := s + 1) (c₂ := s + 2) (a₃ := b - 1)
            (by omega) hs_s3 (hz_right (b - 2) (by omega) (by omega))
            (hz_left (s + 1) (by omega)) h_dn)
      · have hb4_s : T.Adj (x (b - 4)) (x s) := by
          have := h_even_adj (b - 4) (by omega) (by omega) (by omega)
          rwa [haeq, show s - 1 + 1 = s by omega] at this
        rcases hT.adj_or_adj
            (hxne (by omega) (by omega) (by omega) : x b ≠ x (b - 3)) with
          h_up | h_dn
        · exact hnoQ (exists_path_blocks_7_z3 hzP hinj hadj
            (c₀ := s - 1) (a₁ := b) (c₁ := b) (a₂ := b - 3) (c₂ := b - 1)
            (a₃ := s + 1) (c₃ := b - 4) (a₄ := s) (c₄ := s) (a₅ := t) (by omega)
            (haeq ▸ hab) h_up (hz_right (b - 1) (by omega) (by omega))
            (hz_left (s + 1) (by omega)) hb4_s hst)
        · rcases hT.adj_or_adj
              (hxne (by omega) (by omega) (by omega) : x (b - 2) ≠ x (s + 1)) with
            h2_up | h2_dn
          · exact hnoQ (exists_path_blocks_6_z2 hzP hinj hadj
              (c₀ := s) (a₁ := b - 1) (c₁ := b - 1) (a₂ := b - 2) (c₂ := b - 2)
              (a₃ := s + 1) (c₃ := b - 3) (a₄ := b) (by omega)
              hs_b1 (hz_right (b - 1) (by omega) (by omega)) (hz_left (b - 2) (by omega))
              h2_up h_dn)
          · exact hnoQ (exists_path_blocks_5 hzP hinj hadj
              (c₀ := s + 1) (a₁ := b - 2) (c₁ := b - 1) (a₂ := s + 2) (c₂ := b - 3) (a₃ := b)
              (by omega) h2_dn (hz_right (b - 1) (by omega) (by omega))
              (hz_left (s + 2) (by omega)) h_dn)

/-- Forward-arc exclusion from `x s → x t` across a split pivot `α`: if `{x_{α+1}, ..., x_r} → z`
and `z → {x_0, ..., x_α}` with no `(x 0, x r)`-path of length `r + 1` in `{z} ∪ V(P)`, then
`x a` cannot dominate `x b` for `a + 2 ≤ s` and `α + 2 ≤ b ≤ t - 1`, nor can `x (s - 1)` dominate
`x b` when `t - s ≠ 5`. -/
theorem lemma_3_3 {T : Digraph V} (hT : T.IsTournament) {x : ℕ → V} {r α : ℕ}
    (hinj : Set.InjOn x (Set.Icc 0 r)) (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hα : 2 ≤ α ∧ α + 3 ≤ r) {z : V} (hzP : ∀ i ≤ r, z ≠ x i)
    (hz_right : ∀ i, α + 1 ≤ i → i ≤ r → T.Adj (x i) z)
    (hz_left : ∀ i ≤ α, T.Adj z (x i))
    (hnoQ : ¬ ∃ Q : List V, T.IsDirectedPathFromTo Q (x 0) (x r) ∧ Q.length = r + 2 ∧
      ∀ w ∈ Q, w = z ∨ ∃ i ≤ r, w = x i)
    {s t : ℕ} (hs : 1 ≤ s ∧ s + 1 ≤ α) (ht : α + 3 ≤ t ∧ t ≤ r) (hst : T.Adj (x s) (x t)) :
    (∀ a, a + 2 ≤ s → ∀ b, α + 2 ≤ b → b + 1 ≤ t → ¬ T.Adj (x a) (x b)) ∧
    (t - s ≠ 5 → ∀ b, α + 2 ≤ b → b + 1 ≤ t → ¬ T.Adj (x (s - 1)) (x b)) := by
  have hxne : ∀ {i j}, i ≤ r → j ≤ r → i ≠ j → x i ≠ x j := fun hi hj hij heq ↦
    hij (hinj ⟨Nat.zero_le _, hi⟩ ⟨Nat.zero_le _, hj⟩ heq)
  have hmain : ∀ {a b : ℕ},
      ((a + 2 ≤ s) ∨ (a = s - 1 ∧ t - s ≠ 5)) →
      α + 2 ≤ b → b + 1 ≤ t → ¬ T.Adj (x a) (x b) := by
    intro a b hcase hb_low hb_high hab
    have ha_le : a + 1 ≤ s := by rcases hcase with h | ⟨rfl, _⟩ <;> omega
    have hfact1_i : T.Adj (x (a + 1)) (x (b - 1)) := by
      refine (hT.adj_iff_not_adj (hxne (by omega) (by omega) (by omega))).mpr fun hba ↦
        hnoQ (exists_path_blocks_6_z2 hzP hinj hadj
          (c₀ := a) (a₁ := b) (c₁ := t - 1) (a₂ := s + 1) (c₂ := b - 1)
          (a₃ := a + 1) (c₃ := s) (a₄ := t) (by omega)
          hab (hz_right (t - 1) (by omega) (by omega)) (hz_left (s + 1) (by omega)) hba hst)
    have hfact2 : ∀ i, s + 1 ≤ i → i + 3 ≤ b → T.Adj (x i) (x (a + 1)) →
        T.Adj (x (i + 2)) (x (a + 1)) := by
      intro i hi₁ hi₂ hia
      refine (hT.adj_iff_not_adj (hxne (by omega) (by omega) (by omega))).mpr fun hai2 ↦ hnoQ ?_
      rcases hT.adj_or_adj (hxne (by omega) (by omega) (by omega) : x (t - 1) ≠ x (i + 1)) with
        h_up | h_dn
      · exact exists_path_blocks_7_z3 hzP hinj hadj
          (c₀ := a) (a₁ := b) (c₁ := t - 1) (a₂ := i + 1) (c₂ := b - 1)
          (a₃ := s + 1) (c₃ := i) (a₄ := a + 1) (c₄ := s) (a₅ := t) (by omega)
          hab h_up (hz_right (b - 1) (by omega) (by omega))
          (hz_left (s + 1) (by omega)) hia hst
      · exact exists_path_blocks_5 hzP hinj hadj
          (c₀ := a + 1) (a₁ := i + 2) (c₁ := t - 2) (a₂ := a + 2) (c₂ := i + 1) (a₃ := t - 1)
          (by omega) hai2 (hz_right (t - 2) (by omega) (by omega))
          (hz_left (a + 2) (by omega)) h_dn
    obtain ⟨j₀, hcase_s, hj₀_bound, hj₀_adj⟩ :
        ∃ j₀, ((a + 2 ≤ s ∧ j₀ = s + 1) ∨ (a = s - 1 ∧ j₀ = s + 2 ∧ s + 6 ≤ t)) ∧
          (s + 1 ≤ j₀ ∧ j₀ + 1 ≤ b - 1) ∧ T.Adj (x j₀) (x (a + 1)) := by
      rcases hcase with ha2 | ⟨haeq, ht5⟩
      · have hs1a : T.Adj (x (s + 1)) (x (a + 1)) :=
          (hT.adj_iff_not_adj (hxne (by omega) (by omega) (by omega))).mpr fun has' ↦
            hnoQ (exists_path_blocks_5 hzP hinj hadj
              (c₀ := a + 1) (a₁ := s + 1) (c₁ := t - 1) (a₂ := a + 2) (c₂ := s) (a₃ := t)
              (by omega) has' (hz_right (t - 1) (by omega) (by omega))
              (hz_left (a + 2) (by omega)) hst)
        exact ⟨s + 1, .inl ⟨ha2, rfl⟩, ⟨le_rfl, by omega⟩, hs1a⟩
      · have hxs2 : T.Adj (x (s + 2)) (x s) := by
          refine (hT.adj_iff_not_adj (hxne (by omega) (by omega) (by omega))).mpr fun hs2 ↦ hnoQ ?_
          rcases hT.adj_or_adj (hxne (by omega) (by omega) (by omega) : x (s + 1) ≠ x (t - 1)) with
            h_up | h_dn
          · exact exists_path_blocks_5 hzP hinj hadj
              (c₀ := s) (a₁ := s + 2) (c₁ := t - 2) (a₂ := s + 1) (c₂ := s + 1) (a₃ := t - 1)
              (by omega) hs2 (hz_right (t - 2) (by omega) (by omega))
              (hz_left (s + 1) (by omega)) h_up
          · exact exists_path_blocks_6_z3 hzP hinj hadj
              (c₀ := s - 1) (a₁ := b) (c₁ := t - 1) (a₂ := s + 1) (c₂ := b - 1)
              (a₃ := s) (c₃ := s) (a₄ := t) (by omega)
              (haeq ▸ hab) h_dn (hz_right (b - 1) (by omega) (by omega))
              (hz_left s (by omega)) hst
        have hb1_ne : b - 1 ≠ s + 2 := fun heq ↦ by
          have h1 : T.Adj (x s) (x (s + 2)) := by
            have := hfact1_i
            rwa [haeq, show s - 1 + 1 = s by omega, heq] at this
          exact hT.isOriented.not_adj_symm hxs2 h1
        refine ⟨s + 2, .inr ⟨haeq, rfl, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
        rwa [haeq, show s - 1 + 1 = s by omega]
    have hb1_odd : (b - 1 - j₀) % 2 = 1 := by
      by_contra hev
      have hPb1 : T.Adj (x (b - 1)) (x (a + 1)) :=
        parity_step_reach (P := fun k ↦ T.Adj (x k) (x (a + 1)))
          (fun i _ _ hi ↦ hfact2 i (by omega) (by omega) hi)
          hj₀_adj (by omega) (by omega)
      exact hT.isOriented.not_adj_symm hfact1_i hPb1
    have h_even_adj : ∀ k, j₀ ≤ k → k ≤ b - 1 → (k - j₀) % 2 = 0 → T.Adj (x k) (x (a + 1)) :=
      fun k hk₁ hk₂ hpar ↦
        parity_step_reach (P := fun m ↦ T.Adj (x m) (x (a + 1)))
          (fun i _ _ hi ↦ hfact2 i (by omega) (by omega) hi)
          hj₀_adj hk₁ hpar
    have h_odd_adj : ∀ k, j₀ ≤ k → k ≤ b - 1 → (k - j₀) % 2 = 1 → T.Adj (x (a + 1)) (x k) := by
      intro k hk₁ hk₂ hpar
      refine (hT.adj_iff_not_adj (hxne (by omega) (by omega) (by omega))).mpr fun hk_in ↦ ?_
      have hPb1 : T.Adj (x (b - 1)) (x (a + 1)) :=
        parity_step_reach (P := fun m ↦ T.Adj (x m) (x (a + 1)))
          (fun i _ _ hi ↦ hfact2 i (by omega) (by omega) hi)
          hk_in hk₂ (by omega)
      exact hT.isOriented.not_adj_symm hfact1_i hPb1
    by_cases hbt : b + 2 ≤ t
    · have hb2_adj : T.Adj (x (b - 2)) (x (a + 1)) :=
        h_even_adj (b - 2) (by omega) (by omega) (by omega)
      rcases hT.adj_or_adj (hxne (by omega) (by omega) (by omega) : x (t - 1) ≠ x (b - 1)) with
        h_up | h_dn
      · exact hnoQ (exists_path_blocks_7_z3 hzP hinj hadj
          (c₀ := a) (a₁ := b) (c₁ := t - 1) (a₂ := b - 1) (c₂ := b - 1)
          (a₃ := s + 1) (c₃ := b - 2) (a₄ := a + 1) (c₄ := s) (a₅ := t) (by omega)
          hab h_up (hz_right (b - 1) (by omega) (by omega))
          (hz_left (s + 1) (by omega)) hb2_adj hst)
      · exact hnoQ (exists_path_blocks_5 hzP hinj hadj
          (c₀ := a) (a₁ := b) (c₁ := t - 2) (a₂ := a + 1) (c₂ := b - 1) (a₃ := t - 1)
          (by omega) hab (hz_right (t - 2) (by omega) (by omega))
          (hz_left (a + 1) (by omega)) h_dn)
    · exact lemma_3_3_eq_pred hT hinj hadj hα hzP hz_right hz_left hnoQ hs ht hst
        hb_low (by omega) hab hfact1_i hcase_s hj₀_bound hb1_odd h_even_adj h_odd_adj
  exact ⟨fun a ha b hb1 hb2 ↦ hmain (.inl ha) hb1 hb2,
    fun hne5 b hb1 hb2 ↦ hmain (.inr ⟨rfl, hne5⟩) hb1 hb2⟩

/-- Suffix-chord exclusion across a split pivot `α`: if `x s → x t` with `α ≤ s` and
`s + 2 ≤ t ≤ r` while `{x_{α+1}, ..., x_r} → z → {x_0, ..., x_α}` and no `(x 0, x r)`-path of
length `r + 1` lies in `{z} ∪ V(P)`, then no vertex in `{x_0, ..., x_{α-1}}` dominates any vertex
in `{x_{s+1}, ..., x_{s + (t-s)/2}}`. -/
theorem lemma_3_4 {T : Digraph V} (hT : T.IsTournament) {x : ℕ → V} {r α : ℕ}
    (hinj : Set.InjOn x (Set.Icc 0 r)) (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    {z : V} (hzP : ∀ i ≤ r, z ≠ x i)
    (hz_right : ∀ i, α + 1 ≤ i → i ≤ r → T.Adj (x i) z)
    (hz_left : ∀ i ≤ α, T.Adj z (x i))
    (hnoQ : ¬ ∃ Q : List V, T.IsDirectedPathFromTo Q (x 0) (x r) ∧ Q.length = r + 2 ∧
      ∀ w ∈ Q, w = z ∨ ∃ i ≤ r, w = x i)
    {s t : ℕ} (hs : α ≤ s) (hst : s + 2 ≤ t) (ht : t ≤ r) (hadj_st : T.Adj (x s) (x t)) :
    ∀ i < α, ∀ j, s + 1 ≤ j → j ≤ s + (t - s) / 2 → ¬ T.Adj (x i) (x j) := by
  have hxne : ∀ {i j}, i ≤ r → j ≤ r → i ≠ j → x i ≠ x j := fun hi hj hij heq ↦
    hij (hinj ⟨Nat.zero_le _, hi⟩ ⟨Nat.zero_le _, hj⟩ heq)
  suffices hmain : ∀ d s t, t - s = d → α ≤ s → s + 2 ≤ t → t ≤ r → T.Adj (x s) (x t) →
      ∀ i < α, ∀ j, s + 1 ≤ j → j ≤ s + (t - s) / 2 → ¬ T.Adj (x i) (x j) from
    hmain (t - s) s t rfl hs hst ht hadj_st
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro s t hdiff hs_low hst_gap ht_high hst i hi j hj₁ hj₂ hij
    by_cases hj_s1 : j = s + 1
    · subst hj_s1
      exact hnoQ (exists_path_blocks_5 hzP hinj hadj
        (c₀ := i) (a₁ := s + 1) (c₁ := t - 1) (a₂ := i + 1) (c₂ := s) (a₃ := t)
        (by omega) hij (hz_right (t - 1) (by omega) (by omega))
        (hz_left (i + 1) (by omega)) hst)
    · have hts1_ne : x (t - 1) ≠ x (s + 1) := hxne (by omega) (by omega) (by omega)
      rcases hT.adj_or_adj hts1_ne with h_rev | h_fwd
      · exact hnoQ (exists_path_blocks_6_z3 hzP hinj hadj
          (c₀ := i) (a₁ := j) (c₁ := t - 1) (a₂ := s + 1) (c₂ := j - 1)
          (a₃ := i + 1) (c₃ := s) (a₄ := t) (by omega)
          hij h_rev (hz_right (j - 1) (by omega) (by omega))
          (hz_left (i + 1) (by omega)) hst)
      · exact ih (t - 1 - (s + 1)) (by omega) (s + 1) (t - 1) rfl (by omega) (by omega) (by omega)
          h_fwd i hi j (by omega) (by omega) hij

end Lemmas33And34

end Papers.arxiv_2112_08807
