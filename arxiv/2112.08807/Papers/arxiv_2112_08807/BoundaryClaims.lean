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

public import Papers.arxiv_2112_08807.PathSurgeryLemmas

/-!
# Section 4 Boundary Claims, Canonical Pivot, and Initial Exclusions

This module formalizes the first half of Section 4 (L395–548 of
`main.tex`) of Darbinyan and Gutin (`arXiv:2112.08807v1`) under
standard Lean axioms, under the unified parameter condition
`(5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅)` covering both Theorem 1.5 (`n ≥ 5`) and regular
tournaments of order `9` (`n = 4`, `S = ∅`):

1. **Path complement and duality** (`pathComplement`, `card_pathComplement`, `no_extend_reverse`,
   `pathComplement_nonempty`, `pathComplement_reverse_index`, and multi-vertex surgery bridges).
2. **Boundary claims** (`claim_1`, `claim_1_bounds`, `claim_1_degree_path`, `claim_2`, `claim_3`,
   `claim_4`, `claim_4_adj` — `main.tex` Claims 1–4, L406–511).
3. **Canonical pivot and prefix exclusions** (`fact_1`, `sectionFourAlpha`, `sectionFourAlpha_spec`,
   `fact_2`, `sectionFourB`, `proposition_1` — `main.tex` L513–548).

## Main declarations

- `Papers.arxiv_2112_08807.pathComplement`, `Papers.arxiv_2112_08807.card_pathComplement`,
  `Papers.arxiv_2112_08807.pathComplement_nonempty`,
  `Papers.arxiv_2112_08807.pathComplement_reverse_index`,
  `Papers.arxiv_2112_08807.no_extend_reverse`,
  `Papers.arxiv_2112_08807.not_exists_subset_path_of_no_extend`
- `Papers.arxiv_2112_08807.claim_1`, `Papers.arxiv_2112_08807.claim_1_bounds`,
  `Papers.arxiv_2112_08807.claim_1_degree_path`, `Papers.arxiv_2112_08807.claim_2`,
  `Papers.arxiv_2112_08807.claim_3`, `Papers.arxiv_2112_08807.claim_4`
- `Papers.arxiv_2112_08807.fact_1`, `Papers.arxiv_2112_08807.sectionFourAlpha`,
  `Papers.arxiv_2112_08807.sectionFourAlpha_spec`, `Papers.arxiv_2112_08807.fact_2`,
  `Papers.arxiv_2112_08807.sectionFourB`, `Papers.arxiv_2112_08807.proposition_1`

## Source correspondence

- `main.tex` (Section 4, L395–548). On L486 (Claim 3), the printed
  path `Q = x_0 x_{i+2} ... x_{r-1} a_1 a_2 z x_1 ... x_i x_r` has an extraneous `z`; dropping `z`
  yields the intended `2`-vertex insertion `a_1 → a_2` in `A` of length `r + 1`.

## Formalization Notes

- None in this module; see `README.md#formalization-notes` for paper-level statement notes.
-/

public section

namespace Papers.arxiv_2112_08807

open Digraph Finset Function

/-! ### Section 1: Path Complement, Converse Duality, and Insertion Bridges -/

section PathComplementAndDuality
variable {V : Type*}

/-- Complement `A = V \ (S ∪ {x 0, ..., x r})` of a deleted vertex set `S` and an indexed path
`x 0, ..., x r` inside a finite vertex type `V`. -/
noncomputable def pathComplement [Fintype V] (S : Finset V) (x : ℕ → V) (r : ℕ) : Finset V :=
  @Finset.filter V (fun v ↦ v ∉ S ∧ ∀ i ≤ r, v ≠ x i) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `pathComplement`. -/
lemma pathComplement_def [Fintype V] (S : Finset V) (x : ℕ → V) (r : ℕ) :
    pathComplement S x r = @Finset.filter V (fun v ↦ v ∉ S ∧ ∀ i ≤ r, v ≠ x i)
      (Classical.decPred _) Finset.univ := by rfl

/-- Membership characterization for `pathComplement S x r`. -/
@[simp, grind =] theorem mem_pathComplement [Fintype V] {S : Finset V} {x : ℕ → V} {r : ℕ}
    {v : V} : v ∈ pathComplement S x r ↔ v ∉ S ∧ ∀ i ≤ r, v ≠ x i := by
  classical rw [pathComplement_def]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- `pathComplement S x r` is disjoint from `S`. -/
theorem disjoint_pathComplement_left [Fintype V] (S : Finset V) (x : ℕ → V) (r : ℕ) :
    Disjoint (pathComplement S x r) S :=
  Finset.disjoint_left.mpr fun _ hv ↦ (mem_pathComplement.mp hv).1

/-- Reversing the path indexing along `i ↦ r - i` leaves `pathComplement` unchanged. -/
@[simp] theorem pathComplement_reverse_index [Fintype V] (S : Finset V) (x : ℕ → V) (r : ℕ) :
    pathComplement S (fun i ↦ x (r - i)) r = pathComplement S x r := by
  ext v; simp only [mem_pathComplement, and_congr_right_iff]; intro _
  exact ⟨fun h i hi ↦ by simpa [Nat.sub_sub_self hi] using h (r - i) (Nat.sub_le r i),
    fun h i _ ↦ h (r - i) (Nat.sub_le r i)⟩

/-- Cardinality identity `#(pathComplement S x r) + #S + r = 2 * n` in a digraph of order
`2 * n + 1` when `x` is injective on `[0, r]` and avoids `S`. -/
theorem card_pathComplement [Fintype V] {S : Finset V} {x : ℕ → V} {r n : ℕ}
    (hcard : Fintype.card V = 2 * n + 1) (hxS : ∀ i ≤ r, x i ∉ S)
    (hinj : Set.InjOn x (Set.Icc 0 r)) :
    #(pathComplement S x r) + #S + r = 2 * n := by
  classical
  let P : Finset V := (Finset.Icc 0 r).image x
  have hPcard : #P = r + 1 := by
    rw [Finset.card_image_of_injOn (by simpa [Finset.coe_Icc] using hinj), Nat.card_Icc]; omega
  have hdSP : Disjoint S P := Finset.disjoint_right.mpr fun v hv ↦ by
    rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩; exact hxS i (Finset.mem_Icc.mp hi).2
  have hdA : Disjoint (pathComplement S x r) (S ∪ P) := Finset.disjoint_left.mpr fun v hv hSP ↦ by
    obtain ⟨hvS, hvP⟩ := mem_pathComplement.mp hv; rcases Finset.mem_union.mp hSP with h | h
    · exact hvS h
    · rcases Finset.mem_image.mp h with ⟨i, hi, rfl⟩; exact hvP i (Finset.mem_Icc.mp hi).2 rfl
  have hunion : pathComplement S x r ∪ (S ∪ P) = Finset.univ := by
    ext v; simp only [Finset.mem_union, mem_pathComplement, P, Finset.mem_image, Finset.mem_Icc,
      zero_le, true_and, Finset.mem_univ, iff_true]
    by_cases hvS : v ∈ S
    · exact .inr (.inl hvS)
    · by_cases hvP : ∃ i ≤ r, x i = v
      · exact .inr (.inr hvP)
      · push Not at hvP; exact .inl ⟨hvS, fun i hi h ↦ hvP i hi h.symm⟩
  have htot : #(pathComplement S x r) + (#S + #P) = 2 * n + 1 := by
    rw [← Finset.card_union_of_disjoint hdSP, ← Finset.card_union_of_disjoint hdA, hunion,
      Finset.card_univ, hcard]
  omega

/-- When `r + 1 ≤ 2 * n - #S`, `pathComplement S x r` is nonempty. -/
theorem pathComplement_nonempty [Fintype V] {S : Finset V} {x : ℕ → V} {r n : ℕ}
    (hcard : Fintype.card V = 2 * n + 1) (hr : r + 1 ≤ 2 * n - #S)
    (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r)) :
    (pathComplement S x r).Nonempty := by
  have := card_pathComplement hcard hxS hinj; exact Finset.card_pos.mp (by omega)

/-- Converse duality preserves the absence of an `(x 0, x r)`-path of length `r + 1` in `T - S`
when reversing both the digraph `T` and the indexed path `y i = x (r - i)`. -/
theorem no_extend_reverse {T : Digraph V} {S : Finset V} {x : ℕ → V} {r : ℕ}
    (hxS : ∀ i ≤ r, x i ∉ S)
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1)) :
    ¬ (T.reverse.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x r, hxS r le_rfl⟩ ⟨x (r - r), hxS (r - r) (Nat.sub_le r r)⟩ (r + 1) := fun hrev ↦ by
  obtain ⟨y, hy0, hyr, hyS, hyinj, hyadj⟩ := (hasDirectedPathOfLength_induce_compl_iff
    (hxS r le_rfl) (hxS (r - r) (Nat.sub_le r r))).mp hrev
  have hrev_y := reverse_path_props (D := T.reverse) hyinj hyadj
  exact hnoQ ((hasDirectedPathOfLength_induce_compl_iff (hxS 0 (Nat.zero_le _))
    (hxS r le_rfl)).mpr ⟨fun i ↦ y (r + 1 - i), by simp [hyr], by simp [hy0],
      fun i _ ↦ hyS (r + 1 - i) (Nat.sub_le _ _), hrev_y.1,
      fun i hi ↦ by simpa [reverse_reverse] using hrev_y.2 i hi⟩)

/-- Any `(x 0, x r)`-path of length `r + 1` supported inside `{z} ∪ {x 0, ..., x r}` with
`z ∈ pathComplement S x r` lifts to `(T.induce Sᶜ).HasDirectedPathOfLength ... (r + 1)`. -/
theorem not_exists_subset_path_of_no_extend [Fintype V] {T : Digraph V} {S : Finset V}
    {x : ℕ → V} {r : ℕ} (hxS : ∀ i ≤ r, x i ∉ S)
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1))
    {z : V} (hz : z ∈ pathComplement S x r) :
    ¬ ∃ Q : List V, T.IsDirectedPathFromTo Q (x 0) (x r) ∧ Q.length = r + 2 ∧
      ∀ w ∈ Q, w = z ∨ ∃ i ≤ r, w = x i := by
  rintro ⟨Q, hQ, hlen, hsub⟩
  have hwS : ∀ w ∈ Q, w ∉ (S : Set V) := fun w hw ↦
    (hsub w hw).elim (fun h ↦ h ▸ (mem_pathComplement.mp hz).1) fun ⟨i, hi, h⟩ ↦ h ▸ hxS i hi
  let Q' : List {w : V // w ∈ (S : Set V)ᶜ} := Q.pmap (fun w hw ↦ ⟨w, hw⟩) hwS
  have hmap : Q'.map Subtype.val = Q := by
    clear hQ hlen hsub; induction Q with
    | nil => rfl
    | cons a t ih => exact congrArg (a :: ·) (ih fun w hw ↦ hwS w (List.mem_cons_of_mem a hw))
  refine hnoQ ⟨Q', ⟨⟨fun hnil ↦ ?_, List.Nodup.of_map Subtype.val
    (hmap.symm ▸ hQ.isDirectedPath.nodup), ?_⟩, ?_, ?_⟩, by simp [Q', hlen]⟩
  · have h0 : Q'.length = 0 := by simp [hnil]
    rw [← List.length_map (f := Subtype.val), hmap, hlen] at h0; omega
  · have hch := hQ.isDirectedPath.isChain
    rw [← hmap, List.isChain_map] at hch; exact hch.imp fun _ _ h ↦ induce_adj.mpr h
  · have hhead := List.head?_map.symm.trans (congrArg List.head? hmap)
    rw [hQ.head?_eq] at hhead; cases hq : Q'.head? with
    | none => simp [hq] at hhead
    | some a => simp only [hq, Option.map_some, Option.some.injEq] at hhead
                exact congrArg some (Subtype.ext hhead)
  · have hlast := List.getLast?_map.symm.trans (congrArg List.getLast? hmap)
    rw [hQ.getLast?_eq] at hlast; cases hq : Q'.getLast? with
    | none => simp [hq] at hlast
    | some a => simp only [hq, Option.map_some, Option.some.injEq] at hlast
                exact congrArg some (Subtype.ext hlast)

/-- Adjacent single-vertex insertion: no `z ∈ pathComplement S x r` can satisfy
`x i → z → x (i + 1)` for `i < r`. -/
theorem not_adj_step_through_pathComplement [Fintype V] {T : Digraph V} {S : Finset V}
    {x : ℕ → V} {r : ℕ} (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1))
    {z : V} (hz : z ∈ pathComplement S x r) {i : ℕ} (hi : i < r)
    (h1 : T.Adj (x i) z) (h2 : T.Adj z (x (i + 1))) : False := by
  obtain ⟨hzS, hzP⟩ := mem_pathComplement.mp hz
  refine hnoQ (hasDirectedPathOfLength_induce_compl_of_blocks hxS hinj hadj
    [.inl (0, i), .inr z, .inl (i + 1, r)] (List.cons_ne_nil _ _) ?_ ?_ rfl rfl
    (.cons_cons h1 (.cons_cons h2 (.singleton _)))
    (by change (i + 1 - 0) + (1 + ((r + 1 - (i + 1)) + 0)) = r + 2; omega))
  · simp only [List.mem_cons]; rintro _ (rfl | rfl | rfl | hnil) <;>
      first | nomatch hnil | exact ⟨hzS, hzP⟩ | (dsimp only; omega)
  · rw [List.pairwise_cons, List.pairwise_cons, iff_true_intro (List.pairwise_singleton _ _)]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, and_true,
      true_and]; omega

/-- Two-vertex adjacent insertion: no `z₁ ≠ z₂` in `pathComplement S x r` with `z₁ → z₂` can
satisfy `x i → z₁` and `z₂ → x (i + 2)` for `i + 2 ≤ r`. -/
theorem not_two_step_through_pathComplement [Fintype V] {T : Digraph V} {S : Finset V}
    {x : ℕ → V} {r : ℕ} (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1))
    {z₁ z₂ : V} (hz₁ : z₁ ∈ pathComplement S x r) (hz₂ : z₂ ∈ pathComplement S x r)
    (hne12 : z₁ ≠ z₂) (hadj12 : T.Adj z₁ z₂) {i : ℕ} (hi : i + 2 ≤ r)
    (h1 : T.Adj (x i) z₁) (h2 : T.Adj z₂ (x (i + 2))) : False := by
  obtain ⟨hz₁S, hz₁P⟩ := mem_pathComplement.mp hz₁; obtain ⟨hz₂S, hz₂P⟩ := mem_pathComplement.mp hz₂
  refine hnoQ (hasDirectedPathOfLength_induce_compl_of_blocks hxS hinj hadj
    [.inl (0, i), .inr z₁, .inr z₂, .inl (i + 2, r)] (List.cons_ne_nil _ _) ?_ ?_ rfl rfl
    (.cons_cons h1 (.cons_cons hadj12 (.cons_cons h2 (.singleton _))))
    (by change (i + 1 - 0) + (1 + (1 + ((r + 1 - (i + 2)) + 0))) = r + 2; omega))
  · simp only [List.mem_cons]; rintro _ (rfl | rfl | rfl | rfl | hnil) <;>
      first | nomatch hnil | exact ⟨hz₁S, hz₁P⟩ | exact ⟨hz₂S, hz₂P⟩ | (dsimp only; omega)
  · rw [List.pairwise_cons, List.pairwise_cons, List.pairwise_cons,
      iff_true_intro (List.pairwise_singleton _ _)]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, and_true,
      true_and]; exact ⟨by omega, hne12⟩

/-- Three-vertex adjacent insertion: no pairwise distinct `z₁, z₂, z₃ ∈ pathComplement S x r`
with `z₁ → z₂ → z₃` can satisfy `x i → z₁` and `z₃ → x (i + 3)` for `i + 3 ≤ r`. -/
theorem not_three_step_through_pathComplement [Fintype V] {T : Digraph V} {S : Finset V}
    {x : ℕ → V} {r : ℕ} (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1))
    {z₁ z₂ z₃ : V} (hz₁ : z₁ ∈ pathComplement S x r) (hz₂ : z₂ ∈ pathComplement S x r)
    (hz₃ : z₃ ∈ pathComplement S x r) (hne12 : z₁ ≠ z₂) (hne13 : z₁ ≠ z₃) (hne23 : z₂ ≠ z₃)
    (hadj12 : T.Adj z₁ z₂) (hadj23 : T.Adj z₂ z₃) {i : ℕ} (hi : i + 3 ≤ r)
    (h1 : T.Adj (x i) z₁) (h2 : T.Adj z₃ (x (i + 3))) : False := by
  obtain ⟨hz₁S, hz₁P⟩ := mem_pathComplement.mp hz₁; obtain ⟨hz₂S, hz₂P⟩ := mem_pathComplement.mp hz₂
  obtain ⟨hz₃S, hz₃P⟩ := mem_pathComplement.mp hz₃
  refine hnoQ (hasDirectedPathOfLength_induce_compl_of_blocks hxS hinj hadj
    [.inl (0, i), .inr z₁, .inr z₂, .inr z₃, .inl (i + 3, r)] (List.cons_ne_nil _ _) ?_ ?_ rfl rfl
    (.cons_cons h1 (.cons_cons hadj12 (.cons_cons hadj23 (.cons_cons h2 (.singleton _)))))
    (by change (i + 1 - 0) + (1 + (1 + (1 + ((r + 1 - (i + 3)) + 0)))) = r + 2; omega))
  · simp only [List.mem_cons]; rintro _ (rfl | rfl | rfl | rfl | rfl | hnil) <;>
      first | nomatch hnil | exact ⟨hz₁S, hz₁P⟩ | exact ⟨hz₂S, hz₂P⟩ | exact ⟨hz₃S, hz₃P⟩ |
        (dsimp only; omega)
  · rw [List.pairwise_cons, List.pairwise_cons, List.pairwise_cons, List.pairwise_cons,
      iff_true_intro (List.pairwise_singleton _ _)]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, and_true,
      true_and]; exact ⟨by omega, ⟨hne12, hne13⟩, hne23⟩

/-- Six-block two-vertex surgery contradiction along
`[0..c₀] → [a₁..c₁] → z₁ → z₂ → [a₂..c₂] → [a₃..r]` omitting `x (c₂ + 1)`. -/
theorem not_blocks_6_two_ext [Fintype V] {T : Digraph V} {S : Finset V} {x : ℕ → V} {r : ℕ}
    (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1))
    {z₁ z₂ : V} (hz₁ : z₁ ∈ pathComplement S x r) (hz₂ : z₂ ∈ pathComplement S x r)
    (hne12 : z₁ ≠ z₂) (hadj12 : T.Adj z₁ z₂) {c₀ a₁ c₁ a₂ c₂ a₃ : ℕ}
    (hord : a₂ = c₀ + 1 ∧ a₂ ≤ c₂ ∧ a₁ = c₂ + 2 ∧ a₁ ≤ c₁ ∧ a₃ = c₁ + 1 ∧ a₃ ≤ r)
    (h1 : T.Adj (x c₀) (x a₁)) (h2 : T.Adj (x c₁) z₁)
    (h3 : T.Adj z₂ (x a₂)) (h4 : T.Adj (x c₂) (x a₃)) : False := by
  obtain ⟨hz₁S, hz₁P⟩ := mem_pathComplement.mp hz₁; obtain ⟨hz₂S, hz₂P⟩ := mem_pathComplement.mp hz₂
  refine hnoQ (hasDirectedPathOfLength_induce_compl_of_blocks hxS hinj hadj
    [.inl (0, c₀), .inl (a₁, c₁), .inr z₁, .inr z₂, .inl (a₂, c₂), .inl (a₃, r)]
    (List.cons_ne_nil _ _) ?_ ?_ rfl rfl
    (.cons_cons h1 (.cons_cons h2 (.cons_cons hadj12 (.cons_cons h3 (.cons_cons h4
      (.singleton _))))))
    (by change (c₀ + 1 - 0) + ((c₁ + 1 - a₁) + (1 + (1 + ((c₂ + 1 - a₂) +
      ((r + 1 - a₃) + 0))))) = r + 2; omega))
  · simp only [List.mem_cons]; rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | hnil) <;>
      first | nomatch hnil | exact ⟨hz₁S, hz₁P⟩ | exact ⟨hz₂S, hz₂P⟩ | (dsimp only; omega)
  · rw [List.pairwise_cons, List.pairwise_cons, List.pairwise_cons, List.pairwise_cons,
      List.pairwise_cons, iff_true_intro (List.pairwise_singleton _ _)]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, and_true,
      true_and]; exact ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, hne12, by omega⟩

/-- Seven-block three-vertex surgery contradiction along
`[0..c₀] → [a₁..c₁] → z₁ → z₂ → z₃ → [a₂..c₂] → [a₃..r]` omitting `x (c₂ + 1)` and `x (c₂ + 2)`. -/
theorem not_blocks_7_three_ext [Fintype V] {T : Digraph V} {S : Finset V} {x : ℕ → V} {r : ℕ}
    (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1))
    {z₁ z₂ z₃ : V} (hz₁ : z₁ ∈ pathComplement S x r) (hz₂ : z₂ ∈ pathComplement S x r)
    (hz₃ : z₃ ∈ pathComplement S x r) (hne12 : z₁ ≠ z₂) (hne13 : z₁ ≠ z₃) (hne23 : z₂ ≠ z₃)
    (hadj12 : T.Adj z₁ z₂) (hadj23 : T.Adj z₂ z₃) {c₀ a₁ c₁ a₂ c₂ a₃ : ℕ}
    (hord : a₂ = c₀ + 1 ∧ a₂ ≤ c₂ ∧ a₁ = c₂ + 3 ∧ a₁ ≤ c₁ ∧ a₃ = c₁ + 1 ∧ a₃ ≤ r)
    (h1 : T.Adj (x c₀) (x a₁)) (h2 : T.Adj (x c₁) z₁)
    (h3 : T.Adj z₃ (x a₂)) (h4 : T.Adj (x c₂) (x a₃)) : False := by
  obtain ⟨hz₁S, hz₁P⟩ := mem_pathComplement.mp hz₁; obtain ⟨hz₂S, hz₂P⟩ := mem_pathComplement.mp hz₂
  obtain ⟨hz₃S, hz₃P⟩ := mem_pathComplement.mp hz₃
  refine hnoQ (hasDirectedPathOfLength_induce_compl_of_blocks hxS hinj hadj
    [.inl (0, c₀), .inl (a₁, c₁), .inr z₁, .inr z₂, .inr z₃, .inl (a₂, c₂), .inl (a₃, r)]
    (List.cons_ne_nil _ _) ?_ ?_ rfl rfl
    (.cons_cons h1 (.cons_cons h2 (.cons_cons hadj12 (.cons_cons hadj23
      (.cons_cons h3 (.cons_cons h4 (.singleton _)))))))
    (by change (c₀ + 1 - 0) + ((c₁ + 1 - a₁) + (1 + (1 + (1 + ((c₂ + 1 - a₂) +
      ((r + 1 - a₃) + 0)))))) = r + 2; omega))
  · simp only [List.mem_cons]; rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | hnil) <;>
      first | nomatch hnil | exact ⟨hz₁S, hz₁P⟩ | exact ⟨hz₂S, hz₂P⟩ | exact ⟨hz₃S, hz₃P⟩ |
        (dsimp only; omega)
  · rw [List.pairwise_cons, List.pairwise_cons, List.pairwise_cons, List.pairwise_cons,
      List.pairwise_cons, List.pairwise_cons, iff_true_intro (List.pairwise_singleton _ _)]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, and_true,
      true_and]
    exact ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨hne12, hne13⟩, hne23, by omega⟩

end PathComplementAndDuality

/-! ### Section 2: Boundary Neighborhood Claims (Claims 1–4, `main.tex` L406–511) -/

section BoundaryClaims
variable {V : Type*}

private lemma hnS_bounds {S : Finset V} {n : ℕ}
    (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅)) :
    2 * #S + 2 ≤ n ∧ 4 ≤ n - #S ∧ (2 * #S + 2 = n → 6 ≤ n ∧ 2 ≤ #S) := by
  rcases hnS with ⟨_, hS⟩ | ⟨rfl, rfl⟩
  · exact ⟨hS, by omega, fun _ ↦ ⟨by omega, by omega⟩⟩
  · simp

private lemma regular_degrees [Fintype V] {T : Digraph V} (hreg : T.IsRegularTournament) {n : ℕ}
    (hcard : Fintype.card V = 2 * n + 1) (v : V) :
    T.inDegree v = n ∧ T.outDegree v = n := by
  have : Nonempty V := ⟨v⟩; obtain ⟨n', hc', hd'⟩ := hreg.exists_card_eq_two_mul_add_one
  obtain rfl : n' = n := by omega
  exact hd' v

private lemma exists_two_mul_inDegreeIn_le {D : Digraph V} (hT : D.IsTournament)
    {U : Finset V} (hU : U.Nonempty) :
    ∃ u ∈ U, 2 * #(inNeighborFinset D u U) ≤ #U - 1 := by
  simpa [outNeighborFinset_reverse] using
    exists_two_mul_outDegreeIn_le (isTournament_reverse_iff.mpr hT) hU

private lemma mem_pathComplement_or_exists_eq [Fintype V] [DecidableEq V] {S : Finset V}
    (x : ℕ → V) (r : ℕ) {w : V} (hw : w ∈ Finset.univ \ S) :
    w ∈ pathComplement S x r ∨ ∃ i ≤ r, w = x i := by
  by_cases h : ∃ i ≤ r, w = x i
  · exact .inr h
  · push Not at h; exact .inl (mem_pathComplement.mpr ⟨(Finset.mem_sdiff.mp hw).2, h⟩)

private lemma adj_path_of_not_adj {T : Digraph V} (hT : T.IsTournament) {x : ℕ → V} {r i j : ℕ}
    (hinj : Set.InjOn x (Set.Icc 0 r)) (hi : i ≤ r) (hj : j ≤ r) (hne : i ≠ j)
    (hnot : ¬ T.Adj (x j) (x i)) : T.Adj (x i) (x j) :=
  (hT.adj_iff_not_adj fun h ↦ hne (hinj ⟨Nat.zero_le _, hi⟩ ⟨Nat.zero_le _, hj⟩ h)).mpr hnot

private lemma card_image_Icc_of_injOn [DecidableEq V] {x : ℕ → V} {r : ℕ} (a b : ℕ)
    (hinj : Set.InjOn x (Set.Icc 0 r)) (hbr : b ≤ r) :
    #((Finset.Icc a b).image x) = b + 1 - a := by
  rw [Finset.card_image_of_injOn (hinj.mono fun j hj ↦ by
    simp only [Finset.coe_Icc, Set.mem_Icc] at hj ⊢; omega), Nat.card_Icc]

private lemma disjoint_pathComplement_image_Icc [Fintype V] [DecidableEq V]
    (S : Finset V) (x : ℕ → V) (r a b : ℕ) (hbr : b ≤ r) :
    Disjoint (pathComplement S x r) ((Finset.Icc a b).image x) :=
  Finset.disjoint_right.mpr fun _ hw hwA ↦ by
    rcases Finset.mem_image.mp hw with ⟨i, hi, rfl⟩
    exact (mem_pathComplement.mp hwA).2 i ((Finset.mem_Icc.mp hi).2.trans hbr) rfl

private lemma card_insert_inNeighbor_twoStepIn [DecidableEq V] {T : Digraph V}
    (hT : T.IsTournament) (A : Finset V) {z : V} (hzA : z ∈ A) :
    insert z (inNeighborFinset T z A ∪ twoStepInFinset T z A) ⊆ A ∧
      #(insert z (inNeighborFinset T z A ∪ twoStepInFinset T z A)) =
        1 + #(inNeighborFinset T z A) + #(twoStepInFinset T z A) := by
  refine ⟨Finset.insert_subset hzA (Finset.union_subset
    (inNeighborFinset_subset T z A) (twoStepInFinset_subset T z A)), ?_⟩
  have hz_not : z ∉ inNeighborFinset T z A ∪ twoStepInFinset T z A := by
    rw [Finset.mem_union]; rintro (h1 | h2)
    · exact hT.isLoopless.not_adj_self z (mem_inNeighborFinset.mp h1).2
    · exact (mem_twoStepInFinset.mp h2).2.1 rfl
  rw [Finset.card_insert_of_notMem hz_not,
    Finset.card_union_of_disjoint (disjoint_inNeighborFinset_twoStepInFinset T z A)]; omega

private lemma add_inNeighbor_le_of_dominates [Fintype V] {T : Digraph V}
    (hreg : T.IsRegularTournament) {n : ℕ} (hcard : Fintype.card V = 2 * n + 1)
    (v : V) (B C : Finset V) (hdisj : Disjoint B C) (hdom : ∀ b ∈ B, T.Adj b v) :
    #B + #(inNeighborFinset T v C) ≤ n := by
  have := card_le_inNeighborFinset_of_dominates (Finset.Subset.refl B) hdom
  have := card_inNeighborFinset_add_le_inDegree (D := T) (x := v) hdisj
  have := (regular_degrees hreg hcard v).1; omega

private lemma add_outNeighbor_le_of_dominates [Fintype V] {T : Digraph V}
    (hreg : T.IsRegularTournament) {n : ℕ} (hcard : Fintype.card V = 2 * n + 1)
    (v : V) (B C : Finset V) (hdisj : Disjoint B C) (hdom : ∀ b ∈ B, T.Adj v b) :
    #B + #(outNeighborFinset T v C) ≤ n := by
  have := card_le_outNeighborFinset_of_dominates (Finset.Subset.refl B) hdom
  have := card_outNeighborFinset_add_le_outDegree (D := T) (x := v) hdisj
  have := (regular_degrees hreg hcard v).2; omega

private lemma prefix_dominates_of_adj_pathComplement [Fintype V] {T : Digraph V}
    (hT : T.IsTournament) {S : Finset V} {x : ℕ → V} {r : ℕ}
    (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1))
    {z : V} (hz : z ∈ pathComplement S x r) {k : ℕ} (hk : k ≤ r) (hzk : T.Adj z (x k)) :
    ∀ i ≤ k, T.Adj z (x i) := by
  have hstep : ∀ d ≤ k, T.Adj z (x (k - d)) := fun d hd ↦ by
    induction d with
    | zero => simpa using hzk
    | succ d ih =>
      have hd' : T.Adj z (x (k - d)) := ih (by omega)
      rw [show k - d = k - (d + 1) + 1 by omega] at hd'
      exact (hT.adj_iff_not_adj ((mem_pathComplement.mp hz).2 (k - (d + 1)) (by omega))).mpr
        fun hiz ↦ not_adj_step_through_pathComplement hxS hinj hadj hnoQ hz (by omega) hiz hd'
  exact fun i hi ↦ by simpa [Nat.sub_sub_self hi] using hstep (k - i) (Nat.sub_le k i)

private lemma suffix_dominated_of_adj_pathComplement [Fintype V] {T : Digraph V}
    (hT : T.IsTournament) {S : Finset V} {x : ℕ → V} {r : ℕ}
    (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1))
    {z : V} (hz : z ∈ pathComplement S x r) {k : ℕ} (hkz : T.Adj (x k) z) :
    ∀ i, k ≤ i → i ≤ r → T.Adj (x i) z := by
  have hstep : ∀ d, k + d ≤ r → T.Adj (x (k + d)) z := fun d hd ↦ by
    induction d with
    | zero => simpa using hkz
    | succ d ih =>
      exact (hT.adj_iff_not_adj ((mem_pathComplement.mp hz).2 (k + (d + 1)) hd).symm).mpr
        fun hzk1 ↦ not_adj_step_through_pathComplement hxS hinj hadj hnoQ hz (by omega)
          (ih (by omega)) (by simpa [Nat.add_assoc] using hzk1)
  exact fun i hki hir ↦ by simpa [Nat.add_sub_of_le hki] using hstep (i - k) (by omega)

private lemma claim_1_in_empty [Fintype V] {T : Digraph V} (hreg : T.IsRegularTournament)
    {S : Finset V} {x : ℕ → V} {r n : ℕ} (hcard : Fintype.card V = 2 * n + 1)
    (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅)) (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S)
    (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1)) :
    inNeighborFinset T (x r) (pathComplement S x r) = ∅ := by
  classical
  have hT := hreg.isTournament; obtain ⟨h2S, hnS4, _⟩ := hnS_bounds hnS
  let A := pathComplement S x r; by_contra hne_emp
  obtain ⟨z, hz_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hne_emp
  obtain ⟨hzA, hzr⟩ := mem_inNeighborFinset.mp hz_mem
  have hzP := prefix_dominates_of_adj_pathComplement hT hxS hinj hadj hnoQ hzA le_rfl hzr
  by_cases hcase : n - #S ≤ r
  · -- Case 1.1: `n - #S ≤ r`
    have hin_sub : inNeighborFinset T z (Finset.univ \ S) ⊆ inNeighborFinset T z A := fun w hw ↦ by
      obtain ⟨hwS, hwz⟩ := mem_inNeighborFinset.mp hw
      rcases mem_pathComplement_or_exists_eq x r hwS with hwA | ⟨i, hi, rfl⟩
      · exact mem_inNeighborFinset.mpr ⟨hwA, hwz⟩
      · exact False.elim (hT.isOriented.not_adj_symm hwz (hzP i hi))
    have hd1_low : n - #S ≤ #(inNeighborFinset T z A) :=
      (sub_card_le_inNeighborFinset_sdiff hreg hcard z).trans (Finset.card_le_card hin_sub)
    have hN1_ne : (inNeighborFinset T z A).Nonempty := Finset.card_pos.mp (by omega)
    have heq5 : ∀ i ≤ r - 2, ∀ w ∈ insert z (inNeighborFinset T z A), T.Adj w (x i) :=
      fun i hi w hw ↦ by
        rcases Finset.mem_insert.mp hw with rfl | hw1
        · exact hzP i (by omega)
        · obtain ⟨hwA, hwz⟩ := mem_inNeighborFinset.mp hw1
          exact (hT.adj_iff_not_adj ((mem_pathComplement.mp hwA).2 i (by omega))).mpr fun hxw ↦
            not_two_step_through_pathComplement hxS hinj hadj hnoQ hwA hzA
              (hT.isLoopless.ne_of_adj hwz) hwz (by omega) hxw (hzP (i + 2) (by omega))
    obtain ⟨u, huN1, hu_deg⟩ := exists_two_mul_inDegreeIn_le hT hN1_ne
    obtain ⟨huA, huz⟩ := mem_inNeighborFinset.mp huN1
    have hu_sdiff : inNeighborFinset T u (Finset.univ \ S) ⊆
        {x (r - 1), x r} ∪ (inNeighborFinset T u (inNeighborFinset T z A) ∪
          twoStepInFinset T z A) := fun y hy ↦ by
      obtain ⟨hyS, hyu⟩ := mem_inNeighborFinset.mp hy
      rcases mem_pathComplement_or_exists_eq x r hyS with hyA | ⟨i, hi, rfl⟩
      · have hy_nez : y ≠ z := fun h ↦ hT.isOriented.not_adj_symm (h ▸ hyu) huz
        by_cases hyz : T.Adj y z
        · exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr
            (.inl (mem_inNeighborFinset.mpr ⟨mem_inNeighborFinset.mpr ⟨hyA, hyz⟩, hyu⟩))))
        · exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr
            (.inr (mem_twoStepInFinset.mpr ⟨hyA, hy_nez, hyz, u, huA, huz, hyu⟩))))
      · have hi_gt : ¬ i ≤ r - 2 := fun hle ↦
          hT.isOriented.not_adj_symm hyu (heq5 i hle u (Finset.mem_insert_of_mem huN1))
        rcases (by omega : i = r - 1 ∨ i = r) with rfl | rfl <;> simp
    have hN2_bound : n - #S ≤
        2 + #(inNeighborFinset T u (inNeighborFinset T z A)) + #(twoStepInFinset T z A) := by
      have := (sub_card_le_inNeighborFinset_sdiff hreg hcard u).trans (Finset.card_le_card hu_sdiff)
      have := Finset.card_union_le ({x (r - 1), x r} : Finset V)
        (inNeighborFinset T u (inNeighborFinset T z A) ∪ twoStepInFinset T z A)
      have := Finset.card_union_le (inNeighborFinset T u (inNeighborFinset T z A))
        (twoStepInFinset T z A)
      have : #({x (r - 1), x r} : Finset V) ≤ 2 := Finset.card_insert_le _ _; omega
    have hN2_dom : ∀ i ≤ r - 3, ∀ y ∈ twoStepInFinset T z A, T.Adj y (x i) := fun i hi y hy ↦ by
      obtain ⟨hyA, hy_nez, _, w, hwA, hwz, hyw⟩ := mem_twoStepInFinset.mp hy
      exact (hT.adj_iff_not_adj ((mem_pathComplement.mp hyA).2 i (by omega))).mpr fun hxy ↦
        not_three_step_through_pathComplement hxS hinj hadj hnoQ hyA hwA hzA
          (hT.isLoopless.ne_of_adj hyw) hy_nez (hT.isLoopless.ne_of_adj hwz)
          hyw hwz (by omega) hxy (hzP (i + 3) (by omega))
    let U₀ : Finset V := (Finset.Icc 0 (r - 3)).image x
    have hU₀_card : #U₀ = r - 2 := by
      have := card_image_Icc_of_injOn 0 (r - 3) hinj (by omega)
      change #U₀ = _ at this; have := hr.1; omega
    let Z : Finset V := insert z (inNeighborFinset T z A ∪ twoStepInFinset T z A)
    obtain ⟨hZ_sub, hZ_card⟩ := card_insert_inNeighbor_twoStepIn hT A hzA; change #Z = _ at hZ_card
    have hZ_dom : ∀ w ∈ Z, ∀ v ∈ U₀, T.Adj w v := fun w hw v hv ↦ by
      rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
      have hi_le : i ≤ r - 3 := (Finset.mem_Icc.mp hi).2
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact hzP i (by omega)
      · exact (Finset.mem_union.mp hw').elim
          (fun h1 ↦ heq5 i (by omega) w (Finset.mem_insert_of_mem h1)) (hN2_dom i hi_le w)
    have hZU_disj : Disjoint Z U₀ :=
      (disjoint_pathComplement_image_Icc S x r 0 (r - 3) (by omega)).mono_left hZ_sub
    have hv_deg_bound : ∀ v ∈ U₀, #Z + #(inNeighborFinset T v U₀) ≤ n := fun v hv ↦
      add_inNeighbor_le_of_dominates hreg hcard v Z U₀ hZU_disj fun w hw ↦ hZ_dom w hw v hv
    by_cases hU₀_reg : (T.induce (U₀ : Set V)).IsRegularTournament
    · obtain ⟨_, hdeg_reg⟩ := regular_induce_finset_degree (Finset.card_pos.mp (by omega)) hU₀_reg
      have hdom_xr2 : ∀ v ∈ U₀, T.Adj v (x (r - 2)) := fun v hv ↦ by
        have hv_eq := (hdeg_reg v hv).1
        have hx_not_U : x (r - 2) ∉ U₀ := fun hU ↦ by
          rcases Finset.mem_image.mp hU with ⟨i, hi, heq⟩
          have := (Finset.mem_Icc.mp hi).2; have := hr.1
          have := hinj ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ heq; omega
        have hx_not_Z : x (r - 2) ∉ Z := fun hZ ↦
          (mem_pathComplement.mp (hZ_sub hZ)).2 (r - 2) (by omega) rfl
        refine (hT.adj_iff_not_adj (by rintro rfl; exact hx_not_U hv)).mpr fun hxv ↦ ?_
        have h1 := add_inNeighbor_le_of_dominates hreg hcard v (insert (x (r - 2)) Z) U₀
          (Finset.disjoint_insert_left.mpr ⟨hx_not_U, hZU_disj⟩) fun w hw ↦
            (Finset.mem_insert.mp hw).elim (fun h ↦ h ▸ hxv) (fun h ↦ hZ_dom w h v hv)
        rw [Finset.card_insert_of_notMem hx_not_Z] at h1; omega
      have hZ1_card : #(insert z (inNeighborFinset T z A)) = 1 + #(inNeighborFinset T z A) := by
        rw [Finset.card_insert_of_notMem fun h ↦
          hT.isLoopless.not_adj_self z (mem_inNeighborFinset.mp h).2]; omega
      have hZ1U_disj : Disjoint (insert z (inNeighborFinset T z A)) U₀ :=
        hZU_disj.mono_left (Finset.insert_subset_insert z Finset.subset_union_left)
      have := add_inNeighbor_le_of_dominates hreg hcard (x (r - 2))
        (insert z (inNeighborFinset T z A)) U₀ hZ1U_disj (heq5 (r - 2) le_rfl)
      have := card_le_inNeighborFinset_of_dominates (Finset.Subset.refl U₀) hdom_xr2; omega
    · obtain ⟨v, hvU, hv_strict⟩ := exists_two_mul_inDegreeIn_strict_of_not_regular hT hU₀_reg
      have := hv_deg_bound v hvU; omega
  · -- Case 1.2: `r + 1 ≤ n - #S`
    let N0 := outNeighborFinset T (x 0) A; let N0_2 := twoStepOutFinset T (x 0) A
    let Nr := inNeighborFinset T (x r) A; let Pset : Finset V := (Finset.Icc 0 r).image x
    have hP_card : #Pset = r + 1 := by
      have := card_image_Icc_of_injOn 0 r hinj le_rfl; change #Pset = _ at this; omega
    have hx0_sub : outNeighborFinset T (x 0) (Finset.univ \ S) ⊆ N0 ∪ Pset.erase (x 0) :=
      fun w hw ↦ by
        obtain ⟨hwS, h0w⟩ := mem_outNeighborFinset.mp hw
        rcases mem_pathComplement_or_exists_eq x r hwS with hwA | ⟨i, hi, rfl⟩
        · exact Finset.mem_union.mpr (.inl (mem_outNeighborFinset.mpr ⟨hwA, h0w⟩))
        · exact Finset.mem_union.mpr (.inr (Finset.mem_erase.mpr
            ⟨(hT.isLoopless.ne_of_adj h0w).symm,
              Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hi⟩, rfl⟩⟩))
    have hd0_low : n - #S - r ≤ #N0 := by
      have hc1 := (sub_card_le_outNeighborFinset_sdiff hreg hcard (x 0)).trans
        ((Finset.card_le_card hx0_sub).trans (Finset.card_union_le _ _))
      have hx0P : x 0 ∈ Pset :=
        Finset.mem_image.mpr ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le r⟩, rfl⟩
      rw [Finset.card_erase_of_mem hx0P, hP_card] at hc1; omega
    have hxr_sub : inNeighborFinset T (x r) (Finset.univ \ S) ⊆ Nr ∪ Pset.erase (x r) :=
      fun w hw ↦ by
        obtain ⟨hwS, hwr⟩ := mem_inNeighborFinset.mp hw
        rcases mem_pathComplement_or_exists_eq x r hwS with hwA | ⟨i, hi, rfl⟩
        · exact Finset.mem_union.mpr (.inl (mem_inNeighborFinset.mpr ⟨hwA, hwr⟩))
        · exact Finset.mem_union.mpr (.inr (Finset.mem_erase.mpr
            ⟨hT.isLoopless.ne_of_adj hwr,
              Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hi⟩, rfl⟩⟩))
    have hdr_low : n - #S - r ≤ #Nr := by
      have hc1 := (sub_card_le_inNeighborFinset_sdiff hreg hcard (x r)).trans
        ((Finset.card_le_card hxr_sub).trans (Finset.card_union_le _ _))
      have hxrP : x r ∈ Pset :=
        Finset.mem_image.mpr ⟨r, Finset.mem_Icc.mpr ⟨Nat.zero_le r, le_rfl⟩, rfl⟩
      rw [Finset.card_erase_of_mem hxrP, hP_card] at hc1; omega
    obtain ⟨u, huN0, hu_deg⟩ :=
      exists_two_mul_outDegreeIn_le hT (U := N0) (Finset.card_pos.mp (by omega))
    obtain ⟨huA, h0u⟩ := mem_outNeighborFinset.mp huN0
    have hPu : ∀ i ≤ r, T.Adj (x i) u := fun i hi ↦
      suffix_dominated_of_adj_pathComplement hT hxS hinj hadj hnoQ huA h0u i
        (Nat.zero_le i) hi
    have hu_sub_A : outNeighborFinset T u (Finset.univ \ S) ⊆ outNeighborFinset T u A :=
      fun w hw ↦ by
        obtain ⟨hwS, huw⟩ := mem_outNeighborFinset.mp hw
        rcases mem_pathComplement_or_exists_eq x r hwS with hwA | ⟨i, hi, rfl⟩
        · exact mem_outNeighborFinset.mpr ⟨hwA, huw⟩
        · exact False.elim (hT.isOriented.not_adj_symm huw (hPu i hi))
    have hN0_2_bound : n - #S ≤ #(outNeighborFinset T u N0) + #N0_2 :=
      (sub_card_le_outNeighborFinset_sdiff hreg hcard u).trans ((Finset.card_le_card hu_sub_A).trans
        (card_outNeighborFinset_le_twoStepOut
          (fun h ↦ (mem_pathComplement.mp h).2 0 (Nat.zero_le r) rfl) huN0))
    obtain ⟨y, hyNr, hy_deg⟩ := exists_two_mul_outDegreeIn_ge hT (U := Nr) ⟨z, hz_mem⟩
    obtain ⟨hyA, hyr⟩ := mem_inNeighborFinset.mp hyNr
    have hyP := prefix_dominates_of_adj_pathComplement hT hxS hinj hadj hnoQ hyA le_rfl hyr
    have hy_dom_N0 : ∀ v ∈ N0, T.Adj y v := fun v hv ↦ by
      obtain ⟨hvA, h0v⟩ := mem_outNeighborFinset.mp hv
      have hne_yv : y ≠ v := fun h ↦ hT.isOriented.not_adj_symm (h ▸ hyP 0 (Nat.zero_le r)) h0v
      exact (hT.adj_iff_not_adj hne_yv).mpr fun hvy ↦
        not_two_step_through_pathComplement hxS hinj hadj hnoQ hvA hyA hne_yv.symm hvy
          (by omega) h0v (hyP 2 (by omega))
    have hy_dom_N02 : ∀ w ∈ N0_2, T.Adj y w := fun w hw ↦ by
      obtain ⟨hwA, _, _, v, hvA, h0v, hvw⟩ := mem_twoStepOutFinset.mp hw
      have hyv : T.Adj y v := hy_dom_N0 v (mem_outNeighborFinset.mpr ⟨hvA, h0v⟩)
      have hne_yw : y ≠ w := fun h ↦ hT.isOriented.not_adj_symm hyv (h ▸ hvw)
      exact (hT.adj_iff_not_adj hne_yw).mpr fun hwy ↦
        not_three_step_through_pathComplement hxS hinj hadj hnoQ hvA hwA hyA
          (hT.isLoopless.ne_of_adj hvw) (hT.isLoopless.ne_of_adj hyv).symm hne_yw.symm
          hvw hwy (by omega) h0v (hyP 3 (by omega))
    let W_out := outNeighborFinset T y Nr ∪ (Pset ∪ (N0 ∪ N0_2))
    have hW_sub : W_out ⊆ outNeighborFinset T y Finset.univ := fun w hw ↦ by
      refine mem_outNeighborFinset.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp hw with h1 | h2
      · exact (mem_outNeighborFinset.mp h1).2
      · rcases Finset.mem_union.mp h2 with hP | h3
        · rcases Finset.mem_image.mp hP with ⟨i, hi, rfl⟩; exact hyP i (Finset.mem_Icc.mp hi).2
        · exact (Finset.mem_union.mp h3).elim (hy_dom_N0 w) (hy_dom_N02 w)
    have hd_N0_N02 : Disjoint N0 N0_2 := disjoint_outNeighborFinset_twoStepOutFinset T (x 0) A
    have hd_P_A : Disjoint Pset (N0 ∪ N0_2) :=
      (disjoint_pathComplement_image_Icc S x r 0 r le_rfl).symm.mono_right
        (Finset.union_subset (outNeighborFinset_subset T (x 0) A)
          (twoStepOutFinset_subset T (x 0) A))
    have hd_Nr_rest : Disjoint (outNeighborFinset T y Nr) (Pset ∪ (N0 ∪ N0_2)) := by
      rw [Finset.disjoint_left]; intro w hwNr hwRest
      obtain ⟨hwA, hwr⟩ := mem_inNeighborFinset.mp (mem_outNeighborFinset.mp hwNr).1
      have hwP_all := prefix_dominates_of_adj_pathComplement hT hxS hinj hadj hnoQ hwA le_rfl hwr
      rcases Finset.mem_union.mp hwRest with hP | h3
      · rcases Finset.mem_image.mp hP with ⟨i, hi, rfl⟩
        exact (mem_pathComplement.mp hwA).2 i (Finset.mem_Icc.mp hi).2 rfl
      · rcases Finset.mem_union.mp h3 with h1 | h2
        · exact hT.isOriented.not_adj_symm (hwP_all 0 (Nat.zero_le r))
            (mem_outNeighborFinset.mp h1).2
        · obtain ⟨_, _, _, v, hvA, h0v, hvw⟩ := mem_twoStepOutFinset.mp h2
          have hne_wv : w ≠ v := fun h ↦
            hT.isOriented.not_adj_symm (h ▸ hwP_all 0 (Nat.zero_le r)) h0v
          exact hT.isOriented.not_adj_symm ((hT.adj_iff_not_adj hne_wv).mpr fun hvw' ↦
            not_two_step_through_pathComplement hxS hinj hadj hnoQ hvA hwA hne_wv.symm hvw'
              (by omega) h0v (hwP_all 2 (by omega))) hvw
    have hcW := Finset.card_le_card hW_sub
    rw [card_outNeighborFinset_univ, (regular_degrees hreg hcard y).2,
      Finset.card_union_of_disjoint hd_Nr_rest, Finset.card_union_of_disjoint hd_P_A,
      Finset.card_union_of_disjoint hd_N0_N02, hP_card] at hcW; omega

/-- In a regular tournament of order `2 * n + 1` with no `(x 0, x r)`-path of length `r + 1` in
`T - S`, `x r` dominates `pathComplement S x r` and `pathComplement S x r` dominates `x 0`. -/
theorem claim_1 [Fintype V] {T : Digraph V} (hreg : T.IsRegularTournament)
    {S : Finset V} {x : ℕ → V} {r n : ℕ} (hcard : Fintype.card V = 2 * n + 1)
    (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅)) (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S)
    (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1)) :
    inNeighborFinset T (x r) (pathComplement S x r) = ∅ ∧
      outNeighborFinset T (x 0) (pathComplement S x r) = ∅ := by
  refine ⟨claim_1_in_empty hreg hcard hnS hr hxS hinj hadj hnoQ, ?_⟩
  have hrev := reverse_path_props hinj hadj
  simpa [inNeighborFinset_reverse, pathComplement_reverse_index] using
    claim_1_in_empty (isRegularTournament_reverse_iff.mpr hreg) hcard hnS hr
      (fun i _ ↦ hxS (r - i) (Nat.sub_le r i)) hrev.1 hrev.2 (no_extend_reverse hxS hnoQ)

/-- Pointwise dominance form of the first boundary claim: `x r → a → x 0` for every vertex
`a ∈ pathComplement S x r`. -/
theorem claim_1_adj [Fintype V] {T : Digraph V} (hreg : T.IsRegularTournament)
    {S : Finset V} {x : ℕ → V} {r n : ℕ} (hcard : Fintype.card V = 2 * n + 1)
    (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅)) (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S)
    (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1)) :
    ∀ a ∈ pathComplement S x r, T.Adj (x r) a ∧ T.Adj a (x 0) := by
  obtain ⟨hin, hout⟩ := claim_1 hreg hcard hnS hr hxS hinj hadj hnoQ; have hT := hreg.isTournament
  exact fun a ha ↦ ⟨(hT.adj_iff_not_adj ((mem_pathComplement.mp ha).2 r le_rfl).symm).mpr
    fun har ↦ Finset.notMem_empty a (hin ▸ mem_inNeighborFinset.mpr ⟨ha, har⟩),
    (hT.adj_iff_not_adj ((mem_pathComplement.mp ha).2 0 (Nat.zero_le r))).mpr
    fun h0a ↦ Finset.notMem_empty a (hout ▸ mem_outNeighborFinset.mpr ⟨ha, h0a⟩)⟩

/-- Size and length consequences of the first boundary claim: `#(pathComplement S x r) ≤ n`,
`n - #S ≤ r`, and `4 ≤ r`. -/
theorem claim_1_bounds [Fintype V] {T : Digraph V} (hreg : T.IsRegularTournament)
    {S : Finset V} {x : ℕ → V} {r n : ℕ} (hcard : Fintype.card V = 2 * n + 1)
    (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅)) (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S)
    (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1)) :
    #(pathComplement S x r) ≤ n ∧ n - #S ≤ r ∧ 4 ≤ r := by
  have hadjA := claim_1_adj hreg hcard hnS hr hxS hinj hadj hnoQ
  have := add_outNeighbor_le_of_dominates hreg hcard (x r) (pathComplement S x r) ∅
    (Finset.disjoint_empty_right _) fun a ha ↦ (hadjA a ha).1
  have := card_pathComplement hcard hxS hinj; obtain ⟨_, hnS4, _⟩ := hnS_bounds hnS; omega

/-- Path-degree bounds for `x 0` and `x r`: both `#(outNeighborFinset T (x 0) V(P))` and
`#(inNeighborFinset T (x r) V(P))` are at least `n - #S`. -/
theorem claim_1_degree_path [Fintype V] [DecidableEq V] {T : Digraph V}
    (hreg : T.IsRegularTournament) {S : Finset V} {x : ℕ → V} {r n : ℕ}
    (hcard : Fintype.card V = 2 * n + 1) (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅))
    (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S) (hxS : ∀ i ≤ r, x i ∉ S)
    (hinj : Set.InjOn x (Set.Icc 0 r)) (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1)) :
    n - #S ≤ #(outNeighborFinset T (x 0) ((Finset.Icc 0 r).image x)) ∧
      n - #S ≤ #(inNeighborFinset T (x r) ((Finset.Icc 0 r).image x)) := by
  obtain ⟨hin, hout⟩ := claim_1 hreg hcard hnS hr hxS hinj hadj hnoQ
  refine ⟨(sub_card_le_outNeighborFinset_sdiff hreg hcard (x 0)).trans (Finset.card_le_card ?_),
    (sub_card_le_inNeighborFinset_sdiff hreg hcard (x r)).trans (Finset.card_le_card ?_)⟩
  · intro v hv; obtain ⟨hvS, h0v⟩ := mem_outNeighborFinset.mp hv
    rcases mem_pathComplement_or_exists_eq x r hvS with hvA | ⟨i, hi, rfl⟩
    · exact False.elim (Finset.notMem_empty v (hout ▸ mem_outNeighborFinset.mpr ⟨hvA, h0v⟩))
    · exact mem_outNeighborFinset.mpr
        ⟨Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨Nat.zero_le i, hi⟩, rfl⟩, h0v⟩
  · intro v hv; obtain ⟨hvS, hvr⟩ := mem_inNeighborFinset.mp hv
    rcases mem_pathComplement_or_exists_eq x r hvS with hvA | ⟨i, hi, rfl⟩
    · exact False.elim (Finset.notMem_empty v (hin ▸ mem_inNeighborFinset.mpr ⟨hvA, hvr⟩))
    · exact mem_inNeighborFinset.mpr
        ⟨Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨Nat.zero_le i, hi⟩, rfl⟩, hvr⟩

private lemma card_inNeighborFinset_image_Icc [DecidableEq V] {D : Digraph V} {x : ℕ → V}
    {r a b : ℕ} (hinj : Set.InjOn x (Set.Icc 0 r)) (hbr : b ≤ r) (v : V)
    [DecidablePred fun i ↦ D.Adj (x i) v] :
    #(inNeighborFinset D v ((Finset.Icc a b).image x)) =
      #((Finset.Icc a b).filter fun i ↦ D.Adj (x i) v) := by
  symm; refine Finset.card_bij (fun i _ ↦ x i)
    (fun i hi ↦ mem_inNeighborFinset.mpr
      ⟨Finset.mem_image.mpr ⟨i, (Finset.mem_filter.mp hi).1, rfl⟩, (Finset.mem_filter.mp hi).2⟩)
    (fun i₁ hi₁ i₂ hi₂ heq ↦ hinj
      ⟨Nat.zero_le _, (Finset.mem_Icc.mp (Finset.mem_filter.mp hi₁).1).2.trans hbr⟩
      ⟨Nat.zero_le _, (Finset.mem_Icc.mp (Finset.mem_filter.mp hi₂).1).2.trans hbr⟩ heq)
    fun w hw ↦ by
      obtain ⟨hwP, hwv⟩ := mem_inNeighborFinset.mp hw
      rcases Finset.mem_image.mp hwP with ⟨i, hi, rfl⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, hwv⟩, rfl⟩

private lemma card_in_xr_inner_ge [Fintype V] [DecidableEq V] {T : Digraph V}
    (hreg : T.IsRegularTournament) {S : Finset V} {x : ℕ → V} {r n : ℕ}
    (hcard : Fintype.card V = 2 * n + 1) (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅))
    (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S) (hxS : ∀ i ≤ r, x i ∉ S)
    (hinj : Set.InjOn x (Set.Icc 0 r)) (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1)) :
    n - #S - 2 ≤ #(inNeighborFinset T (x r) ((Finset.Icc 1 (r - 2)).image x)) := by
  have hT := hreg.isTournament
  have hdr := (claim_1_degree_path hreg hcard hnS hr hxS hinj hadj hnoQ).2
  have hsub : inNeighborFinset T (x r) ((Finset.Icc 0 r).image x) ⊆
      {x 0, x (r - 1)} ∪ inNeighborFinset T (x r) ((Finset.Icc 1 (r - 2)).image x) := fun v hv ↦ by
    obtain ⟨hvP, hvr⟩ := mem_inNeighborFinset.mp hv
    rcases Finset.mem_image.mp hvP with ⟨i, hi, rfl⟩; have hi_le := (Finset.mem_Icc.mp hi).2
    have hi_ner : i ≠ r := fun h ↦ hT.isLoopless.not_adj_self (x r) (h ▸ hvr)
    by_cases h0r : i = 0 ∨ i = r - 1
    · rcases h0r with rfl | rfl <;> simp
    · exact Finset.mem_union.mpr (.inr (mem_inNeighborFinset.mpr
        ⟨Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩, hvr⟩))
  have := hdr.trans ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
  have : #({x 0, x (r - 1)} : Finset V) ≤ 2 := Finset.card_insert_le _ _; omega

private lemma bridge_step_not_adj_x0 [Fintype V] {T : Digraph V} (hT : T.IsTournament)
    {S : Finset V} {x : ℕ → V} {r : ℕ} (hxS : ∀ i ≤ r, x i ∉ S)
    (hinj : Set.InjOn x (Set.Icc 0 r)) (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1))
    {y : V} (hyA : y ∈ pathComplement S x r) (hy_in : T.Adj (x (r - 1)) y)
    (hy_out : T.Adj y (x 1)) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i + 2 ≤ r) (hir : T.Adj (x i) (x r)) :
    T.Adj (x (i + 1)) (x 0) :=
  adj_path_of_not_adj hT hinj (by omega) (Nat.zero_le r) (by omega) fun h0i1 ↦
    not_exists_subset_path_of_no_extend hxS hnoQ hyA (exists_path_blocks_5
      (mem_pathComplement.mp hyA).2 hinj hadj (c₀ := 0) (a₂ := 1) (c₂ := i) (a₁ := i + 1)
      (c₁ := r - 1) (a₃ := r) (by omega) h0i1 hy_in hy_out hir)

private lemma inDegree_x0_ge_of_bridge [Fintype V] [DecidableEq V] {T : Digraph V}
    (hreg : T.IsRegularTournament) {S : Finset V} {x : ℕ → V} {r n : ℕ}
    (hcard : Fintype.card V = 2 * n + 1) (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅))
    (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S) (hxS : ∀ i ≤ r, x i ∉ S)
    (hinj : Set.InjOn x (Set.Icc 0 r)) (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1))
    {y : V} (hyA : y ∈ pathComplement S x r) (hy_in : T.Adj (x (r - 1)) y)
    (hy_out : T.Adj y (x 1)) :
    #(inNeighborFinset T (x r) ((Finset.Icc 1 (r - 2)).image x)) ≤
      #(inNeighborFinset T (x 0) ((Finset.Icc 2 (r - 1)).image x)) ∧
      n - #S - 2 ≤ #(inNeighborFinset T (x 0) ((Finset.Icc 2 (r - 1)).image x)) := by
  classical
  have hr4 := (claim_1_bounds hreg hcard hnS hr hxS hinj hadj hnoQ).2.2
  have hmap_le : #((Finset.Icc 1 (r - 2)).filter fun i ↦ T.Adj (x i) (x r)) ≤
      #((Finset.Icc 2 (r - 1)).filter fun j ↦ T.Adj (x j) (x 0)) := by
    refine Finset.card_le_card_of_injOn (fun i ↦ i + 1) (fun i hi ↦ ?_)
      (fun _ _ _ _ (h : _ + 1 = _ + 1) ↦ by omega)
    obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi; obtain ⟨hia, hib⟩ := Finset.mem_Icc.mp hi1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩,
      bridge_step_not_adj_x0 hreg.isTournament hxS hinj hadj hnoQ hyA hy_in hy_out hia
        (by omega) hi2⟩
  rw [← card_inNeighborFinset_image_Icc hinj (by omega),
    ← card_inNeighborFinset_image_Icc hinj (by omega)] at hmap_le
  exact ⟨hmap_le, (card_in_xr_inner_ge hreg hcard hnS hr hxS hinj hadj hnoQ).trans hmap_le⟩

private lemma upward_closed_interval {a b : ℕ} {J : Finset ℕ}
    (hsub : J ⊆ Finset.Icc a b) (hup : ∀ i ∈ J, i + 1 ≤ b → i + 1 ∈ J) :
    J = Finset.Icc (b + 1 - #J) b := by
  by_cases hemp : J = ∅
  · subst hemp; ext k; simp only [Finset.card_empty, Nat.sub_zero, Finset.notMem_empty,
      Finset.mem_Icc, false_iff]; omega
  · have hne := Finset.nonempty_iff_ne_empty.mpr hemp
    let m := J.min' hne; have hmJ : m ∈ J := Finset.min'_mem J hne
    have hm_bounds := Finset.mem_Icc.mp (hsub hmJ)
    have hJ_eq : J = Finset.Icc m b := by
      ext k; simp only [Finset.mem_Icc]; refine ⟨fun hk ↦ ⟨Finset.min'_le J k hk,
        (Finset.mem_Icc.mp (hsub hk)).2⟩, fun ⟨hmk, hkb⟩ ↦ ?_⟩
      have hstep : ∀ d, m + d ≤ b → m + d ∈ J := fun d hd ↦ by
        induction d with
        | zero => simpa using hmJ
        | succ d ih => simpa [Nat.add_assoc] using hup (m + d) (ih (by omega)) (by omega)
      simpa [Nat.add_sub_of_le hmk] using hstep (k - m) (by omega)
    have : #J = b + 1 - m := by rw [hJ_eq, Nat.card_Icc]
    rw [show b + 1 - #J = m by omega, hJ_eq]

private lemma jr_interval_of_card_eq_add_two [Fintype V] {T : Digraph V}
    (hreg : T.IsRegularTournament) {S : Finset V} {x : ℕ → V} {r n : ℕ}
    (hcard : Fintype.card V = 2 * n + 1) (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅))
    (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S) (hxS : ∀ i ≤ r, x i ∉ S)
    (hinj : Set.InjOn x (Set.Icc 0 r)) (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1))
    (hA_eq : #(pathComplement S x r) = #S + 2) {a₁ a₂ : V}
    (ha₁ : a₁ ∈ pathComplement S x r) (ha₂ : a₂ ∈ pathComplement S x r) (ha_ne : a₁ ≠ a₂)
    (ha_adj : T.Adj a₁ a₂) (hr1_a₁ : T.Adj (x (r - 1)) a₁) (ha₁_x1 : T.Adj a₁ (x 1))
    (ha₂_x1 : T.Adj a₂ (x 1)) [DecidablePred fun i ↦ T.Adj (x i) (x r)] :
    ((Finset.Icc 1 (r - 2)).filter fun i ↦ T.Adj (x i) (x r)) =
      Finset.Icc (n - #S - 1) (r - 2) ∧
      ((∀ w ∈ pathComplement S x r, T.Adj w (x 1)) →
        (∃ y ∈ pathComplement S x r, T.Adj (x (r - 1)) y ∧ T.Adj y (x 2)) → False) := by
  classical
  have hT := hreg.isTournament; obtain ⟨h2S, hnS4, _⟩ := hnS_bounds hnS
  have hcA := card_pathComplement hcard hxS hinj
  have hadjA0 := claim_1_adj hreg hcard hnS hr hxS hinj hadj hnoQ
  obtain ⟨hJr_le_J0, hJ0_low⟩ :=
    inDegree_x0_ge_of_bridge hreg hcard hnS hr hxS hinj hadj hnoQ ha₁ hr1_a₁ ha₁_x1
  have hJr_low := card_in_xr_inner_ge hreg hcard hnS hr hxS hinj hadj hnoQ
  have hx0_deg := add_inNeighbor_le_of_dominates hreg hcard (x 0) (pathComplement S x r)
    ((Finset.Icc 2 (r - 1)).image x)
    (disjoint_pathComplement_image_Icc S x r 2 (r - 1) (by omega)) fun w hw ↦ (hadjA0 w hw).2
  let Jr := (Finset.Icc 1 (r - 2)).filter fun i ↦ T.Adj (x i) (x r)
  let J0 := (Finset.Icc 2 (r - 1)).filter fun j ↦ T.Adj (x j) (x 0)
  have hJr_eq_card : #Jr = #(inNeighborFinset T (x r) ((Finset.Icc 1 (r - 2)).image x)) :=
    (card_inNeighborFinset_image_Icc hinj (by omega) (x r)).symm
  have hJ0_eq_card : #J0 = #(inNeighborFinset T (x 0) ((Finset.Icc 2 (r - 1)).image x)) :=
    (card_inNeighborFinset_image_Icc hinj (by omega) (x 0)).symm
  have hshift_sub : Jr.image (· + 1) ⊆ J0 := fun j hj ↦ by
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi; obtain ⟨hia, hib⟩ := Finset.mem_Icc.mp hi1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      bridge_step_not_adj_x0 hT hxS hinj hadj hnoQ ha₁ hr1_a₁ ha₁_x1 hia (by omega) hi2⟩
  have hshift_eq : Jr.image (· + 1) = J0 := Finset.eq_of_subset_of_card_le hshift_sub
    (by rw [Finset.card_image_of_injective _ (add_left_injective 1)]; omega)
  have hJr_up : ∀ i ∈ Jr, i + 1 ≤ r - 2 → i + 1 ∈ Jr := fun i hi hi_le ↦ by
    obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi; obtain ⟨hia, _⟩ := Finset.mem_Icc.mp hi1
    have hi2_J0 : i + 2 ∈ J0 := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      adj_path_of_not_adj hT hinj (by omega) (Nat.zero_le r) (by omega) fun h0i2 ↦
        not_blocks_6_two_ext hxS hinj hadj hnoQ ha₁ ha₂ ha_ne ha_adj (c₀ := 0) (a₂ := 1)
          (c₂ := i) (a₁ := i + 2) (c₁ := r - 1) (a₃ := r) (by omega) h0i2 hr1_a₁ ha₂_x1 hi2⟩
    rw [← hshift_eq] at hi2_J0; rcases Finset.mem_image.mp hi2_J0 with ⟨m, hm, hm_eq⟩
    exact (show m = i + 1 by omega) ▸ hm
  have hJr_interval : Jr = Finset.Icc (n - #S - 1) (r - 2) := by
    have h1 := upward_closed_interval (Finset.filter_subset _ _) hJr_up
    rwa [show r - 2 + 1 - #Jr = n - #S - 1 by omega] at h1
  refine ⟨by convert hJr_interval, fun hA_dom_x1 ⟨y, hyA, hxr1_y, hy_x2⟩ ↦ ?_⟩
  have hQ1_card := card_image_Icc_of_injOn (n - #S) (r - 1) hinj (by omega)
  have hQ1_dom_x1 : ∀ v ∈ (Finset.Icc (n - #S) (r - 1)).image x, T.Adj v (x 1) := fun v hv ↦ by
    rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩; obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    have hj_sub1_Jr : j - 1 ∈ Jr := hJr_interval ▸ Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact adj_path_of_not_adj hT hinj (by omega) (by omega) (by omega) fun h1j ↦
      not_exists_subset_path_of_no_extend hxS hnoQ hyA (exists_path_blocks_5
        (mem_pathComplement.mp hyA).2 hinj hadj (c₀ := 1) (a₂ := 2) (c₂ := j - 1) (a₁ := j)
        (c₁ := r - 1) (a₃ := r) (by omega) h1j hxr1_y hy_x2 (Finset.mem_filter.mp hj_sub1_Jr).2)
  have hx0_not : x 0 ∉ pathComplement S x r ∪ (Finset.Icc (n - #S) (r - 1)).image x := by
    rw [Finset.mem_union]; rintro (hA | hQ)
    · exact (mem_pathComplement.mp hA).2 0 (Nat.zero_le r) rfl
    · rcases Finset.mem_image.mp hQ with ⟨j, hj, heq⟩; obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
      have := hinj ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ heq; omega
  have hd_AQ1 := disjoint_pathComplement_image_Icc S x r (n - #S) (r - 1) (by omega)
  have hcW := add_inNeighbor_le_of_dominates hreg hcard (x 1)
    (insert (x 0) (pathComplement S x r ∪ (Finset.Icc (n - #S) (r - 1)).image x)) ∅
    (Finset.disjoint_empty_right _) fun w hw ↦
      (Finset.mem_insert.mp hw).elim (fun h ↦ h ▸ hadj 0 (by omega)) fun hw' ↦
        (Finset.mem_union.mp hw').elim (hA_dom_x1 w) (hQ1_dom_x1 w)
  rw [Finset.card_insert_of_notMem hx0_not, Finset.card_union_of_disjoint hd_AQ1] at hcW; omega

private lemma claim_2_in_empty [Fintype V] {T : Digraph V} (hreg : T.IsRegularTournament)
    {S : Finset V} {x : ℕ → V} {r n : ℕ} (hcard : Fintype.card V = 2 * n + 1)
    (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅)) (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S)
    (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1)) :
    inNeighborFinset T (x (r - 1)) (pathComplement S x r) = ∅ := by
  classical
  have hT := hreg.isTournament; obtain ⟨h2S, hnS4, hnS_eq⟩ := hnS_bounds hnS
  obtain ⟨_, hnr, hr4⟩ := claim_1_bounds hreg hcard hnS hr hxS hinj hadj hnoQ
  have hadjA := claim_1_adj hreg hcard hnS hr hxS hinj hadj hnoQ
  let A := pathComplement S x r; by_contra hne_emp
  obtain ⟨z, hz_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hne_emp
  obtain ⟨hzA, hzr1⟩ := mem_inNeighborFinset.mp hz_mem
  have hzP := prefix_dominates_of_adj_pathComplement hT hxS hinj hadj hnoQ hzA (Nat.sub_le r 1) hzr1
  have hz_sdiff : inNeighborFinset T z (Finset.univ \ S) ⊆
      insert (x r) (inNeighborFinset T z A) := fun w hw ↦ by
    obtain ⟨hwS, hwz⟩ := mem_inNeighborFinset.mp hw
    rcases mem_pathComplement_or_exists_eq x r hwS with hwA | ⟨i, hi, rfl⟩
    · exact Finset.mem_insert_of_mem (mem_inNeighborFinset.mpr ⟨hwA, hwz⟩)
    · obtain rfl : i = r := by
        by_contra hne_r; exact hT.isOriented.not_adj_symm hwz (hzP i (by omega))
      exact Finset.mem_insert_self _ _
  have hd1_low : n - #S - 1 ≤ #(inNeighborFinset T z A) := by
    have := (sub_card_le_inNeighborFinset_sdiff hreg hcard z).trans
      ((Finset.card_le_card hz_sdiff).trans (Finset.card_insert_le _ _)); omega
  have heq10 : ∀ i ≤ r - 3, ∀ w ∈ inNeighborFinset T z A, T.Adj w (x i) := fun i hi w hw ↦ by
    obtain ⟨hwA, hwz⟩ := mem_inNeighborFinset.mp hw
    exact (hT.adj_iff_not_adj ((mem_pathComplement.mp hwA).2 i (by omega))).mpr fun hxw ↦
      not_two_step_through_pathComplement hxS hinj hadj hnoQ hwA hzA
        (hT.isLoopless.ne_of_adj hwz) hwz (by omega) hxw (hzP (i + 2) (by omega))
  by_cases hcase21 : ∀ w ∈ inNeighborFinset T z A, T.Adj w (x (r - 1))
  · -- Case 2.1: `N⁻(z, A) → x_{r-1}`
    have hw_all : ∀ w ∈ inNeighborFinset T z A, ∀ i ≤ r - 1, T.Adj w (x i) := fun w hw ↦
      prefix_dominates_of_adj_pathComplement hT hxS hinj hadj hnoQ
        (inNeighborFinset_subset T z A hw) (Nat.sub_le r 1) (hcase21 w hw)
    have hN2_dom : ∀ i ≤ r - 3, ∀ y ∈ twoStepInFinset T z A, T.Adj y (x i) := fun i hi y hy ↦ by
      obtain ⟨hyA, _, _, w, hwA, hwz, hyw⟩ := mem_twoStepInFinset.mp hy
      exact (hT.adj_iff_not_adj ((mem_pathComplement.mp hyA).2 i (by omega))).mpr fun hxy ↦
        not_two_step_through_pathComplement hxS hinj hadj hnoQ hyA hwA
          (hT.isLoopless.ne_of_adj hyw) hyw (by omega) hxy
          (hw_all w (mem_inNeighborFinset.mpr ⟨hwA, hwz⟩) (i + 2) (by omega))
    obtain ⟨u, huN1, hu_deg⟩ :=
      exists_two_mul_inDegreeIn_le hT (U := inNeighborFinset T z A) (Finset.card_pos.mp (by omega))
    obtain ⟨huA, huz⟩ := mem_inNeighborFinset.mp huN1
    have hu_sdiff : inNeighborFinset T u (Finset.univ \ S) ⊆
        insert (x r) (inNeighborFinset T u (inNeighborFinset T z A) ∪ twoStepInFinset T z A) :=
      fun y hy ↦ by
        obtain ⟨hyS, hyu⟩ := mem_inNeighborFinset.mp hy
        rcases mem_pathComplement_or_exists_eq x r hyS with hyA | ⟨i, hi, rfl⟩
        · have hy_nez : y ≠ z := fun h ↦ hT.isOriented.not_adj_symm (h ▸ hyu) huz
          by_cases hyz : T.Adj y z
          · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (.inl
              (mem_inNeighborFinset.mpr ⟨mem_inNeighborFinset.mpr ⟨hyA, hyz⟩, hyu⟩)))
          · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (.inr
              (mem_twoStepInFinset.mpr ⟨hyA, hy_nez, hyz, u, huA, huz, hyu⟩)))
        · obtain rfl : i = r := by
            by_contra hne_r; exact hT.isOriented.not_adj_symm hyu (hw_all u huN1 i (by omega))
          exact Finset.mem_insert_self _ _
    have hN2_bound : n - #S ≤
        1 + #(inNeighborFinset T u (inNeighborFinset T z A)) + #(twoStepInFinset T z A) := by
      have := (sub_card_le_inNeighborFinset_sdiff hreg hcard u).trans
        ((Finset.card_le_card hu_sdiff).trans (Finset.card_insert_le _ _))
      have := Finset.card_union_le
        (inNeighborFinset T u (inNeighborFinset T z A)) (twoStepInFinset T z A); omega
    have hU₀_card := card_image_Icc_of_injOn 0 (r - 3) hinj (by omega)
    obtain ⟨v, hvU, hv_deg⟩ := exists_two_mul_inDegreeIn_ge hT
      (U := (Finset.Icc 0 (r - 3)).image x) (Finset.card_pos.mp (by omega))
    obtain ⟨hZ_sub, hZ_card⟩ := card_insert_inNeighbor_twoStepIn hT A hzA
    have hZU_disj := (disjoint_pathComplement_image_Icc S x r 0 (r - 3) (by omega)).mono_left hZ_sub
    have hc1 := add_inNeighbor_le_of_dominates hreg hcard v
      (insert z (inNeighborFinset T z A ∪ twoStepInFinset T z A))
      ((Finset.Icc 0 (r - 3)).image x) hZU_disj (by
        rcases Finset.mem_image.mp hvU with ⟨i, hi, rfl⟩
        have hi_le : i ≤ r - 3 := (Finset.mem_Icc.mp hi).2
        intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hzP i (by omega)
        · exact (Finset.mem_union.mp hw').elim (heq10 i hi_le w) (hN2_dom i hi_le w))
    omega
  · -- Case 2.2: some `y ∈ N⁻(z, A)` satisfies `x_{r-1} → y`
    push Not at hcase21; obtain ⟨y, hyN1, hy_not⟩ := hcase21
    obtain ⟨hyA, hyz⟩ := mem_inNeighborFinset.mp hyN1
    have hxr1_y : T.Adj (x (r - 1)) y :=
      (hT.adj_iff_not_adj ((mem_pathComplement.mp hyA).2 (r - 1) (by omega)).symm).mpr hy_not
    have hy_x1 : T.Adj y (x 1) := heq10 1 (by omega) y hyN1
    obtain ⟨_, hJ0_low⟩ :=
      inDegree_x0_ge_of_bridge hreg hcard hnS hr hxS hinj hadj hnoQ hyA hxr1_y hy_x1
    have hZ1_sub_A : insert z (inNeighborFinset T z A) ⊆ A :=
      Finset.insert_subset hzA (inNeighborFinset_subset T z A)
    have hZ1_card : #(insert z (inNeighborFinset T z A)) = 1 + #(inNeighborFinset T z A) := by
      rw [Finset.card_insert_of_notMem fun h ↦
        hT.isLoopless.not_adj_self z (mem_inNeighborFinset.mp h).2]; omega
    have hA_low : n - #S ≤ #A := by have := Finset.card_le_card hZ1_sub_A; omega
    have hx0_deg := add_inNeighbor_le_of_dominates hreg hcard (x 0) A
      ((Finset.Icc 2 (r - 1)).image x)
      (disjoint_pathComplement_image_Icc S x r 2 (r - 1) (by omega)) fun w hw ↦ (hadjA w hw).2
    obtain ⟨hn6, _⟩ := hnS_eq (by omega); have hcA : #A + #S + r = 2 * n :=
      card_pathComplement hcard hxS hinj
    have hA_eq : #A = #S + 2 := by omega
    have hA_eq_Z1 : insert z (inNeighborFinset T z A) = A :=
      Finset.eq_of_subset_of_card_le hZ1_sub_A (by omega)
    have hA_dom_x1 : ∀ w ∈ A, T.Adj w (x 1) := fun w hw ↦ by
      rw [← hA_eq_Z1] at hw
      exact (Finset.mem_insert.mp hw).elim (fun h ↦ h ▸ hzP 1 (by omega)) (heq10 1 (by omega) w)
    exact (jr_interval_of_card_eq_add_two hreg hcard hnS hr hxS hinj hadj hnoQ hA_eq
      hyA hzA (hT.isLoopless.ne_of_adj hyz) hyz hxr1_y hy_x1 (hzP 1 (by omega))).2
      hA_dom_x1 ⟨y, hyA, hxr1_y, heq10 2 (by omega) y hyN1⟩

/-- Second boundary claim: `x (r - 1)` dominates `pathComplement S x r` and
`pathComplement S x r` dominates `x 1`. -/
theorem claim_2 [Fintype V] {T : Digraph V} (hreg : T.IsRegularTournament)
    {S : Finset V} {x : ℕ → V} {r n : ℕ} (hcard : Fintype.card V = 2 * n + 1)
    (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅)) (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S)
    (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1)) :
    outNeighborFinset T (x 1) (pathComplement S x r) = ∅ ∧
      inNeighborFinset T (x (r - 1)) (pathComplement S x r) = ∅ := by
  have hin := claim_2_in_empty hreg hcard hnS hr hxS hinj hadj hnoQ
  have hr4 := (claim_1_bounds hreg hcard hnS hr hxS hinj hadj hnoQ).2.2
  have hrev := reverse_path_props hinj hadj
  have hd := claim_2_in_empty (isRegularTournament_reverse_iff.mpr hreg) hcard hnS hr
    (fun i _ ↦ hxS (r - i) (Nat.sub_le r i)) hrev.1 hrev.2 (no_extend_reverse hxS hnoQ)
  rw [inNeighborFinset_reverse, pathComplement_reverse_index, show r - (r - 1) = 1 by omega] at hd
  exact ⟨hd, hin⟩

/-- Pointwise dominance and size consequences of the second boundary claim:
`x (r - 1) → a → x 1` for all `a ∈ pathComplement S x r`, `n - #S + 1 ≤ r`, `5 ≤ r`, and
`#(pathComplement S x r) ≤ #S + 2`. -/
theorem claim_2_bounds [Fintype V] {T : Digraph V} (hreg : T.IsRegularTournament)
    {S : Finset V} {x : ℕ → V} {r n : ℕ} (hcard : Fintype.card V = 2 * n + 1)
    (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅)) (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S)
    (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1)) :
    (∀ a ∈ pathComplement S x r, T.Adj (x (r - 1)) a ∧ T.Adj a (x 1)) ∧
      n - #S + 1 ≤ r ∧ 5 ≤ r ∧ #(pathComplement S x r) ≤ #S + 2 := by
  classical
  have hT := hreg.isTournament; obtain ⟨_, hnS4, _⟩ := hnS_bounds hnS
  obtain ⟨hout1, hinr1⟩ := claim_2 hreg hcard hnS hr hxS hinj hadj hnoQ
  obtain ⟨_, _, hr4⟩ := claim_1_bounds hreg hcard hnS hr hxS hinj hadj hnoQ
  have hadjA0 := claim_1_adj hreg hcard hnS hr hxS hinj hadj hnoQ
  have hadjA1 : ∀ a ∈ pathComplement S x r, T.Adj (x (r - 1)) a ∧ T.Adj a (x 1) := fun a ha ↦
    ⟨(hT.adj_iff_not_adj ((mem_pathComplement.mp ha).2 (r - 1) (by omega)).symm).mpr fun har1 ↦
      Finset.notMem_empty a (hinr1 ▸ mem_inNeighborFinset.mpr ⟨ha, har1⟩),
     (hT.adj_iff_not_adj ((mem_pathComplement.mp ha).2 1 (by omega))).mpr fun h1a ↦
      Finset.notMem_empty a (hout1 ▸ mem_outNeighborFinset.mpr ⟨ha, h1a⟩)⟩
  have hxr1_sub : inNeighborFinset T (x (r - 1)) (Finset.univ \ S) ⊆
      (Finset.Icc 0 (r - 2)).image x := fun v hv ↦ by
    obtain ⟨hvS, hvr1⟩ := mem_inNeighborFinset.mp hv
    rcases mem_pathComplement_or_exists_eq x r hvS with hvA | ⟨i, hi, rfl⟩
    · exact False.elim (Finset.notMem_empty v (hinr1 ▸ mem_inNeighborFinset.mpr ⟨hvA, hvr1⟩))
    · have hne_r1 : i ≠ r - 1 := fun h ↦ hT.isLoopless.not_adj_self _ (h ▸ hvr1)
      have hne_r : i ≠ r := fun h ↦ hT.isOriented.not_adj_symm
        (show r - 1 + 1 = r by omega ▸ hadj (r - 1) (by omega)) (h ▸ hvr1)
      exact Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨Nat.zero_le i, by omega⟩, rfl⟩
  have hr_low : n - #S + 1 ≤ r := by
    have := (sub_card_le_inNeighborFinset_sdiff hreg hcard (x (r - 1))).trans
      (Finset.card_le_card hxr1_sub)
    have := card_image_Icc_of_injOn 0 (r - 2) hinj (by omega); omega
  obtain ⟨y, hyA⟩ := pathComplement_nonempty hcard hr.2 hxS hinj
  obtain ⟨_, hJ0_low⟩ := inDegree_x0_ge_of_bridge hreg hcard hnS hr hxS hinj hadj hnoQ hyA
    (hadjA1 y hyA).1 (hadjA1 y hyA).2
  have hx0_deg := add_inNeighbor_le_of_dominates hreg hcard (x 0) (pathComplement S x r)
    ((Finset.Icc 2 (r - 1)).image x)
    (disjoint_pathComplement_image_Icc S x r 2 (r - 1) (by omega)) fun w hw ↦ (hadjA0 w hw).2
  exact ⟨hadjA1, hr_low, by omega, by omega⟩

/-- Third boundary claim: `#(pathComplement S x r) ≤ #S + 1` and `n + 1 ≤ r`. -/
theorem claim_3 [Fintype V] {T : Digraph V} (hreg : T.IsRegularTournament)
    {S : Finset V} {x : ℕ → V} {r n : ℕ} (hcard : Fintype.card V = 2 * n + 1)
    (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅)) (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S)
    (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1)) :
    #(pathComplement S x r) ≤ #S + 1 ∧ n + 1 ≤ r := by
  classical
  have hT := hreg.isTournament; obtain ⟨h2S, hnS4, hnS_eq⟩ := hnS_bounds hnS
  obtain ⟨hadjA1, _, _, hA_le2⟩ := claim_2_bounds hreg hcard hnS hr hxS hinj hadj hnoQ
  have hcA := card_pathComplement hcard hxS hinj
  have hA_le1 : #(pathComplement S x r) ≤ #S + 1 := by
    by_contra hgt; have hA_eq : #(pathComplement S x r) = #S + 2 := by omega
    obtain ⟨w₁, hw₁, w₂, hw₂, hw_ne⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < #(pathComplement S x r))
    obtain ⟨a₁, ha₁, a₂, ha₂, ha_ne, ha_adj⟩ :
        ∃ a₁ ∈ pathComplement S x r, ∃ a₂ ∈ pathComplement S x r, a₁ ≠ a₂ ∧ T.Adj a₁ a₂ := by
      rcases hT.adj_or_adj hw_ne with h12 | h21
      exacts [⟨w₁, hw₁, w₂, hw₂, hw_ne, h12⟩, ⟨w₂, hw₂, w₁, hw₁, hw_ne.symm, h21⟩]
    by_cases hex_x2 : ∃ y ∈ pathComplement S x r, T.Adj y (x 2)
    · rcases hex_x2 with ⟨y, hyA, hy_x2⟩
      exact (jr_interval_of_card_eq_add_two hreg hcard hnS hr hxS hinj hadj hnoQ hA_eq
        ha₁ ha₂ ha_ne ha_adj (hadjA1 a₁ ha₁).1 (hadjA1 a₁ ha₁).2 (hadjA1 a₂ ha₂).2).2
        (fun w hw ↦ (hadjA1 w hw).2) ⟨y, hyA, (hadjA1 y hyA).1, hy_x2⟩
    · push Not at hex_x2
      have hx2_A : ∀ w ∈ pathComplement S x r, ∀ i, 2 ≤ i → i ≤ r → T.Adj (x i) w := fun w hw ↦
        suffix_dominated_of_adj_pathComplement hT hxS hinj hadj hnoQ hw
          ((hT.adj_iff_not_adj ((mem_pathComplement.mp hw).2 2 (by omega)).symm).mpr (hex_x2 w hw))
      obtain ⟨u, huA, hu_deg⟩ :=
        exists_two_mul_inDegreeIn_ge hT (U := pathComplement S x r) (Finset.card_pos.mp (by omega))
      have hP2_card := card_image_Icc_of_injOn 2 r hinj le_rfl
      have hc := add_inNeighbor_le_of_dominates hreg hcard u ((Finset.Icc 2 r).image x)
        (pathComplement S x r) (disjoint_pathComplement_image_Icc S x r 2 r le_rfl).symm
        fun v hv ↦ by
          rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
          exact hx2_A u huA i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
      obtain ⟨_, hS2⟩ := hnS_eq (by omega); omega
  exact ⟨hA_le1, by omega⟩

private lemma claim_4_out_empty [Fintype V] {T : Digraph V} (hreg : T.IsRegularTournament)
    {S : Finset V} {x : ℕ → V} {r n : ℕ} (hcard : Fintype.card V = 2 * n + 1)
    (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅)) (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S)
    (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1)) :
    outNeighborFinset T (x 2) (pathComplement S x r) = ∅ := by
  classical
  have hT := hreg.isTournament; obtain ⟨h2S, hnS4, hnS_eq⟩ := hnS_bounds hnS
  let A := pathComplement S x r; have hadjA0 := claim_1_adj hreg hcard hnS hr hxS hinj hadj hnoQ
  obtain ⟨hadjA1, _, _, _⟩ := claim_2_bounds hreg hcard hnS hr hxS hinj hadj hnoQ
  obtain ⟨hA_le1, hnr1⟩ : #A ≤ #S + 1 ∧ n + 1 ≤ r := claim_3 hreg hcard hnS hr hxS hinj hadj hnoQ
  obtain ⟨hout_x1_A, _⟩ := claim_2 hreg hcard hnS hr hxS hinj hadj hnoQ; by_contra hne_emp
  obtain ⟨z, hz_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hne_emp
  obtain ⟨hzA, hx2z⟩ := mem_outNeighborFinset.mp hz_mem
  have hPz := suffix_dominated_of_adj_pathComplement hT hxS hinj hadj hnoQ hzA hx2z
  have hz_sdiff : outNeighborFinset T z (Finset.univ \ S) ⊆
      {x 0, x 1} ∪ outNeighborFinset T z A := fun w hw ↦ by
    obtain ⟨hwS, hzw⟩ := mem_outNeighborFinset.mp hw
    rcases mem_pathComplement_or_exists_eq x r hwS with hwA | ⟨i, hi, rfl⟩
    · exact Finset.mem_union.mpr (.inr (mem_outNeighborFinset.mpr ⟨hwA, hzw⟩))
    · have hi_lt : i < 2 := by
        by_contra hge; exact hT.isOriented.not_adj_symm hzw (hPz i (by omega) hi)
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp
  have hdz_low : n - #S - 2 ≤ #(outNeighborFinset T z A) := by
    have := (sub_card_le_outNeighborFinset_sdiff hreg hcard z).trans
      ((Finset.card_le_card hz_sdiff).trans (Finset.card_union_le _ _))
    have : #({x 0, x 1} : Finset V) ≤ 2 := Finset.card_insert_le _ _; omega
  have hZ_sub_A : insert z (outNeighborFinset T z A) ⊆ A :=
    Finset.insert_subset hzA (outNeighborFinset_subset T z A)
  have hZ_card : #(insert z (outNeighborFinset T z A)) = 1 + #(outNeighborFinset T z A) := by
    rw [Finset.card_insert_of_notMem fun h ↦
      hT.isLoopless.not_adj_self z (mem_outNeighborFinset.mp h).2]; omega
  have hA_low : n - #S - 1 ≤ #A := by have := Finset.card_le_card hZ_sub_A; omega
  obtain ⟨hn6, hS2⟩ := hnS_eq (by omega); have hA_eq : #A = #S + 1 := by omega
  have hr_eq : r = n + 1 := by
    have : #A + #S + r = 2 * n := card_pathComplement hcard hxS hinj; omega
  have hx1_sdiff : outNeighborFinset T (x 1) (Finset.univ \ S) ⊆
      {x 2, x 3} ∪ outNeighborFinset T (x 1) ((Finset.Icc 4 r).image x) := fun w hw ↦ by
    obtain ⟨hwS, h1w⟩ := mem_outNeighborFinset.mp hw
    rcases mem_pathComplement_or_exists_eq x r hwS with hwA | ⟨i, hi, rfl⟩
    · exact False.elim (Finset.notMem_empty w (hout_x1_A ▸ mem_outNeighborFinset.mpr ⟨hwA, h1w⟩))
    · have hi_ne0 : i ≠ 0 := fun h ↦ hT.isOriented.not_adj_symm h1w (h ▸ hadj 0 (by omega))
      have hi_ne1 : i ≠ 1 := fun h ↦ hT.isLoopless.not_adj_self _ (h ▸ h1w)
      by_cases h23 : i = 2 ∨ i = 3
      · rcases h23 with rfl | rfl <;> simp
      · exact Finset.mem_union.mpr (.inr (mem_outNeighborFinset.mpr
          ⟨Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨by omega, hi⟩, rfl⟩, h1w⟩))
  have hx1_P4_ne : (outNeighborFinset T (x 1) ((Finset.Icc 4 r).image x)).Nonempty := by
    have := (sub_card_le_outNeighborFinset_sdiff hreg hcard (x 1)).trans
      ((Finset.card_le_card hx1_sdiff).trans (Finset.card_union_le _ _))
    have : #({x 2, x 3} : Finset V) ≤ 2 := Finset.card_insert_le _ _
    exact Finset.card_pos.mp (by omega)
  obtain ⟨v₁, hv₁⟩ := hx1_P4_ne; obtain ⟨hv₁_img, h1_v₁⟩ := mem_outNeighborFinset.mp hv₁
  rcases Finset.mem_image.mp hv₁_img with ⟨j₁, hj₁, rfl⟩
  obtain ⟨hj₁_low, hj₁_high⟩ := Finset.mem_Icc.mp hj₁
  have hx2_x0 : T.Adj (x 2) (x 0) :=
    adj_path_of_not_adj hT hinj (by omega) (Nat.zero_le r) (by omega) fun h02 ↦
      not_exists_subset_path_of_no_extend hxS hnoQ hzA (exists_path_blocks_5
        (mem_pathComplement.mp hzA).2 hinj hadj (c₀ := 0) (a₂ := 1) (c₂ := 1) (a₁ := 2)
        (c₁ := j₁ - 1) (a₃ := j₁) (by omega) h02 (hPz (j₁ - 1) (by omega) (by omega))
        (hadjA1 z hzA).2 h1_v₁)
  obtain ⟨y₁, hy₁_mem, y₂, hy₂_mem, hy_ne⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < #(outNeighborFinset T z A))
  obtain ⟨u₁, hu₁_out, u₂, hu₂_out, hu_ne, hu_adj⟩ :
      ∃ u₁ ∈ outNeighborFinset T z A, ∃ u₂ ∈ outNeighborFinset T z A,
        u₁ ≠ u₂ ∧ T.Adj u₁ u₂ := by
    rcases hT.adj_or_adj hy_ne with h12 | h21
    exacts [⟨y₁, hy₁_mem, y₂, hy₂_mem, hy_ne, h12⟩, ⟨y₂, hy₂_mem, y₁, hy₁_mem, hy_ne.symm, h21⟩]
  obtain ⟨hu₁A, hzu₁⟩ := mem_outNeighborFinset.mp hu₁_out
  obtain ⟨hu₂A, hzu₂⟩ := mem_outNeighborFinset.mp hu₂_out
  have hx3_x0 : T.Adj (x 3) (x 0) :=
    adj_path_of_not_adj hT hinj (by omega) (Nat.zero_le r) (by omega) fun h03 ↦
      not_blocks_6_two_ext hxS hinj hadj hnoQ hzA hu₁A (hT.isLoopless.ne_of_adj hzu₁) hzu₁
        (c₀ := 0) (a₂ := 1) (c₂ := 1) (a₁ := 3) (c₁ := j₁ - 1) (a₃ := j₁)
        (by omega) h03 (hPz (j₁ - 1) (by omega) (by omega)) (hadjA1 u₁ hu₁A).2 h1_v₁
  let J4 := (Finset.Icc 4 n).filter fun j ↦ T.Adj (x 0) (x j)
  have hx0_sub : outNeighborFinset T (x 0) ((Finset.Icc 0 r).image x) ⊆
      {x 1, x r} ∪ J4.image x := fun w hw ↦ by
    obtain ⟨hwP, h0w⟩ := mem_outNeighborFinset.mp hw
    rcases Finset.mem_image.mp hwP with ⟨j, hj, rfl⟩
    have hj_le : j ≤ r := (Finset.mem_Icc.mp hj).2
    have hj_ne0 : j ≠ 0 := fun h ↦ hT.isLoopless.not_adj_self _ (h ▸ h0w)
    have hj_ne2 : j ≠ 2 := fun h ↦ hT.isOriented.not_adj_symm h0w (h ▸ hx2_x0)
    have hj_ne3 : j ≠ 3 := fun h ↦ hT.isOriented.not_adj_symm h0w (h ▸ hx3_x0)
    by_cases h1r : j = 1 ∨ j = r
    · rcases h1r with rfl | rfl <;> simp
    · exact Finset.mem_union.mpr (.inr (Finset.mem_image.mpr
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h0w⟩, rfl⟩))
  have hJ4_low : n - #S - 2 ≤ #J4 := by
    have := (claim_1_degree_path hreg hcard hnS hr hxS hinj hadj hnoQ).1.trans
      ((Finset.card_le_card hx0_sub).trans (Finset.card_union_le _ _))
    have : #({x 1, x r} : Finset V) ≤ 2 := Finset.card_insert_le _ _
    have : #(J4.image x) ≤ #J4 := Finset.card_image_le; omega
  have hJ4_ne : J4.Nonempty := Finset.card_pos.mp (by omega); let m := J4.min' hJ4_ne
  obtain ⟨hm_Icc, h0m⟩ := Finset.mem_filter.mp (Finset.min'_mem J4 hJ4_ne)
  obtain ⟨hm4, hmn⟩ := Finset.mem_Icc.mp hm_Icc
  have hxr_j1 : ∀ j ∈ J4, T.Adj (x r) (x (j - 1)) := fun j hj ↦ by
    obtain ⟨hjIcc, h0j⟩ := Finset.mem_filter.mp hj; obtain ⟨hj4, hjn⟩ := Finset.mem_Icc.mp hjIcc
    exact adj_path_of_not_adj hT hinj le_rfl (by omega) (by omega) fun hj1_r ↦
      not_exists_subset_path_of_no_extend hxS hnoQ hzA (exists_path_blocks_5
        (mem_pathComplement.mp hzA).2 hinj hadj (c₀ := 0) (a₂ := 1) (c₂ := j - 1) (a₁ := j)
        (c₁ := n) (a₃ := r) (by omega) h0j (hPz n (by omega) (by omega)) (hadjA1 z hzA).2 hj1_r)
  have hxr_m2 : T.Adj (x r) (x (m - 2)) :=
    adj_path_of_not_adj hT hinj le_rfl (by omega) (by omega) fun hm2_r ↦
      not_blocks_6_two_ext hxS hinj hadj hnoQ hzA hu₁A (hT.isLoopless.ne_of_adj hzu₁) hzu₁
        (c₀ := 0) (a₂ := 1) (c₂ := m - 2) (a₁ := m) (c₁ := n) (a₃ := r)
        (by omega) h0m (hPz n (by omega) (by omega)) (hadjA1 u₁ hu₁A).2 hm2_r
  have hxr_m3 : T.Adj (x r) (x (m - 3)) :=
    adj_path_of_not_adj hT hinj le_rfl (by omega) (by omega) fun hm3_r ↦
      not_blocks_7_three_ext hxS hinj hadj hnoQ hzA hu₁A hu₂A
        (hT.isLoopless.ne_of_adj hzu₁) (hT.isLoopless.ne_of_adj hzu₂) hu_ne hzu₁ hu_adj
        (c₀ := 0) (a₂ := 1) (c₂ := m - 3) (a₁ := m) (c₁ := n) (a₃ := r)
        (by omega) h0m (hPz n (by omega) (by omega)) (hadjA1 u₂ hu₂A).2 hm3_r
  let K_idx : Finset ℕ := insert (m - 3) (insert (m - 2) (J4.image fun j ↦ j - 1))
  have hm2_not : m - 2 ∉ J4.image fun j ↦ j - 1 := fun hmem ↦ by
    rcases Finset.mem_image.mp hmem with ⟨j, hj, _⟩; have := Finset.min'_le J4 j hj; omega
  have hm3_not : m - 3 ∉ insert (m - 2) (J4.image fun j ↦ j - 1) := by
    rw [Finset.mem_insert]; rintro (h1 | h2)
    · omega
    · rcases Finset.mem_image.mp h2 with ⟨j, hj, _⟩; have := Finset.min'_le J4 j hj; omega
  have hJ4_shift_card : #(J4.image fun j ↦ j - 1) = #J4 :=
    Finset.card_image_of_injOn fun j₁ hj₁ j₂ hj₂ (heq : j₁ - 1 = j₂ - 1) ↦ by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj₁).1).1
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj₂).1).1; omega
  have hK_sub : K_idx ⊆ Finset.Icc 1 (r - 1) := fun k hk ↦ by
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rcases Finset.mem_insert.mp hk' with rfl | hk''
      · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · rcases Finset.mem_image.mp hk'' with ⟨j, hj, rfl⟩
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hKx_card : #(K_idx.image x) = 2 + #J4 := by
    rw [Finset.card_image_of_injOn (hinj.mono fun k hk ↦ by
      rw [Set.mem_Icc]
      exact ⟨Nat.zero_le k, (Finset.mem_Icc.mp (hK_sub hk)).2.trans (Nat.sub_le r 1)⟩)]
    change #(insert (m - 3) (insert (m - 2) (J4.image fun j ↦ j - 1))) = _
    rw [Finset.card_insert_of_notMem hm3_not, Finset.card_insert_of_notMem hm2_not, hJ4_shift_card]
    omega
  have hd_AK : Disjoint A (K_idx.image x) :=
    (disjoint_pathComplement_image_Icc S x r 1 (r - 1) (by omega)).mono_right
      (Finset.image_subset_image hK_sub)
  have hc_out := add_outNeighbor_le_of_dominates hreg hcard (x r) A (K_idx.image x) hd_AK
    fun w hw ↦ (hadjA0 w hw).1
  have hK_xr : #(K_idx.image x) ≤ #(outNeighborFinset T (x r) (K_idx.image x)) :=
    card_le_outNeighborFinset_of_dominates (Finset.Subset.refl _) fun v hv ↦ by
      rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact hxr_m3
      · rcases Finset.mem_insert.mp hk' with rfl | hk''
        · exact hxr_m2
        · rcases Finset.mem_image.mp hk'' with ⟨j, hj, rfl⟩; exact hxr_j1 j hj
  omega

/-- Fourth boundary claim: `pathComplement S x r` dominates `x 2` and `x (r - 2)` dominates
`pathComplement S x r`. -/
theorem claim_4 [Fintype V] {T : Digraph V} (hreg : T.IsRegularTournament)
    {S : Finset V} {x : ℕ → V} {r n : ℕ} (hcard : Fintype.card V = 2 * n + 1)
    (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅)) (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S)
    (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1)) :
    outNeighborFinset T (x 2) (pathComplement S x r) = ∅ ∧
      inNeighborFinset T (x (r - 2)) (pathComplement S x r) = ∅ := by
  have hout := claim_4_out_empty hreg hcard hnS hr hxS hinj hadj hnoQ
  have hrev := reverse_path_props hinj hadj
  have hd := claim_4_out_empty (isRegularTournament_reverse_iff.mpr hreg) hcard hnS hr
    (fun i _ ↦ hxS (r - i) (Nat.sub_le r i)) hrev.1 hrev.2 (no_extend_reverse hxS hnoQ)
  rw [outNeighborFinset_reverse, pathComplement_reverse_index] at hd; exact ⟨hout, hd⟩

/-- Combined boundary dominance from the first four claims:
`{x (r - 2), x (r - 1), x r} → pathComplement S x r → {x 0, x 1, x 2}`. -/
theorem claim_4_adj [Fintype V] {T : Digraph V} (hreg : T.IsRegularTournament)
    {S : Finset V} {x : ℕ → V} {r n : ℕ} (hcard : Fintype.card V = 2 * n + 1)
    (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅)) (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S)
    (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1)) :
    (∀ a ∈ pathComplement S x r, ∀ i ≤ 2, T.Adj a (x i)) ∧
      (∀ a ∈ pathComplement S x r, ∀ j, r - 2 ≤ j → j ≤ r → T.Adj (x j) a) := by
  have hT := hreg.isTournament; have hadj0 := claim_1_adj hreg hcard hnS hr hxS hinj hadj hnoQ
  obtain ⟨hadj1, _, hr5, _⟩ := claim_2_bounds hreg hcard hnS hr hxS hinj hadj hnoQ
  obtain ⟨hout2, hinr2⟩ := claim_4 hreg hcard hnS hr hxS hinj hadj hnoQ
  refine ⟨fun a ha i hi ↦ ?_, fun a ha j hj1 hj2 ↦ ?_⟩
  · have h2 := (hT.adj_iff_not_adj ((mem_pathComplement.mp ha).2 2 (by omega))).mpr fun h2a ↦
      Finset.notMem_empty a (hout2 ▸ mem_outNeighborFinset.mpr ⟨ha, h2a⟩)
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    exacts [(hadj0 a ha).2, (hadj1 a ha).2, h2]
  · have hr2 := (hT.adj_iff_not_adj ((mem_pathComplement.mp ha).2 (r - 2) (by omega)).symm).mpr
      fun har2 ↦ Finset.notMem_empty a (hinr2 ▸ mem_inNeighborFinset.mpr ⟨ha, har2⟩)
    rcases (by omega : j = r - 2 ∨ j = r - 1 ∨ j = r) with rfl | rfl | rfl
    exacts [hr2, (hadj1 a ha).1, (hadj0 a ha).1]

end BoundaryClaims

/-! ### Section 3: Canonical Pivot `(α, z)`, Facts 1–2, Set `B`, and Proposition 1 -/

section PivotAndPropositionOne
variable {V : Type*}

/-- Arithmetic lower bounds on `r` and `n - #S - #(pathComplement S x r)` in the tight
(`2 * #S + 2 = n`) and slack (`2 * #S + 3 ≤ n`) regimes, yielding `7 ≤ r` and
`1 ≤ n - #S - #(pathComplement S x r)` unconditionally. -/
theorem fact_1 [Fintype V] {T : Digraph V} (hreg : T.IsRegularTournament)
    {S : Finset V} {x : ℕ → V} {r n : ℕ} (hcard : Fintype.card V = 2 * n + 1)
    (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅)) (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S)
    (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1)) :
    (2 * #S + 2 = n →
      6 ≤ n ∧ 2 ≤ #S ∧ 1 ≤ n - #S - #(pathComplement S x r) ∧ n + 1 ≤ r ∧ 7 ≤ r) ∧
      (2 * #S + 3 ≤ n → 2 ≤ n - #S - #(pathComplement S x r) ∧ n + 2 ≤ r ∧ 7 ≤ r) ∧
      7 ≤ r ∧ 1 ≤ n - #S - #(pathComplement S x r) := by
  obtain ⟨h2S, _, hnS_eq⟩ := hnS_bounds hnS; have hcA := card_pathComplement hcard hxS hinj
  obtain ⟨hA_le1, _⟩ := claim_3 hreg hcard hnS hr hxS hinj hadj hnoQ
  refine ⟨fun heq ↦ ?_, fun hge3 ↦ ?_, ?_⟩
  · obtain ⟨hn6, hS2⟩ := hnS_eq heq; exact ⟨hn6, hS2, by omega, by omega, by omega⟩
  · rcases hnS with ⟨hn5, _⟩ | ⟨rfl, rfl⟩
    · exact ⟨by omega, by omega, by omega⟩
    · simp only [Finset.card_empty] at hA_le1 hcA ⊢; exact ⟨by omega, by omega, by omega⟩
  · by_cases heq : 2 * #S + 2 = n
    · obtain ⟨hn6, hS2⟩ := hnS_eq heq; omega
    · rcases hnS with ⟨hn5, _⟩ | ⟨rfl, rfl⟩
      · omega
      · simp only [Finset.card_empty] at hA_le1 hcA ⊢; omega

/-- Canonical prefix split index `α = max {i ≤ r - 3 | pathComplement S x r → x i}` for the
path-extension analysis. -/
noncomputable def sectionFourAlpha [Fintype V] (T : Digraph V) (S : Finset V) (x : ℕ → V)
    (r : ℕ) : ℕ :=
  (@Finset.filter ℕ (fun i ↦ ∀ a ∈ pathComplement S x r, T.Adj a (x i))
    (Classical.decPred _) (Finset.Icc 0 (r - 3))).sup id

/-- Definitional unfolding of `sectionFourAlpha`. -/
lemma sectionFourAlpha_def [Fintype V] (T : Digraph V) (S : Finset V) (x : ℕ → V) (r : ℕ) :
    sectionFourAlpha T S x r =
      (@Finset.filter ℕ (fun i ↦ ∀ a ∈ pathComplement S x r, T.Adj a (x i))
        (Classical.decPred _) (Finset.Icc 0 (r - 3))).sup id := by rfl

/-- Unconditional upper bound `sectionFourAlpha T S x r ≤ r - 3`. -/
theorem sectionFourAlpha_le_sub_three [Fintype V] (T : Digraph V) (S : Finset V) (x : ℕ → V)
    (r : ℕ) : sectionFourAlpha T S x r ≤ r - 3 := by
  let _inst : DecidablePred (fun i ↦ ∀ a ∈ pathComplement S x r, T.Adj a (x i)) :=
    Classical.decPred _
  rw [sectionFourAlpha_def]
  exact Finset.sup_le fun i hi ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2

/-- Specification of the canonical split index `α = sectionFourAlpha T S x r` and existence of an
external pivot `z ∈ pathComplement S x r` satisfying `{x (α + 1), ..., x r} → z → {x 0, ..., x α}`.
-/
theorem sectionFourAlpha_spec [Fintype V] {T : Digraph V} (hreg : T.IsRegularTournament)
    {S : Finset V} {x : ℕ → V} {r n : ℕ} (hcard : Fintype.card V = 2 * n + 1)
    (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅)) (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S)
    (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1)) :
    (2 ≤ sectionFourAlpha T S x r ∧ sectionFourAlpha T S x r + 3 ≤ r) ∧
      (∀ i ≤ sectionFourAlpha T S x r, ∀ a ∈ pathComplement S x r, T.Adj a (x i)) ∧
      (∀ j, sectionFourAlpha T S x r + 1 ≤ j → j ≤ r →
        (outNeighborFinset T (x j) (pathComplement S x r)).Nonempty) ∧
      ∃ z ∈ pathComplement S x r,
        (∀ i, sectionFourAlpha T S x r + 1 ≤ i → i ≤ r → T.Adj (x i) z) ∧
          (∀ i ≤ sectionFourAlpha T S x r, T.Adj z (x i)) := by
  let _inst : DecidablePred (fun i ↦ ∀ a ∈ pathComplement S x r, T.Adj a (x i)) :=
    Classical.decPred _
  have hT := hreg.isTournament; have hr7 := (fact_1 hreg hcard hnS hr hxS hinj hadj hnoQ).2.2.1
  obtain ⟨hadjA2, hadjAr⟩ := claim_4_adj hreg hcard hnS hr hxS hinj hadj hnoQ
  let I := (Finset.Icc 0 (r - 3)).filter fun i ↦ ∀ a ∈ pathComplement S x r, T.Adj a (x i)
  have h2I : 2 ∈ I := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le 2, by omega⟩, fun a ha ↦ hadjA2 a ha 2 le_rfl⟩
  have hα_le := sectionFourAlpha_le_sub_three T S x r
  have h2_le : 2 ≤ sectionFourAlpha T S x r := Finset.le_sup (f := id) h2I
  have hα_eq_max : sectionFourAlpha T S x r = I.max' ⟨2, h2I⟩ :=
    le_antisymm (Finset.sup_le fun i hi ↦ Finset.le_max' I i hi)
      (Finset.le_sup (f := id) (Finset.max'_mem I ⟨2, h2I⟩))
  have hαI : sectionFourAlpha T S x r ∈ I := hα_eq_max ▸ Finset.max'_mem I ⟨2, h2I⟩
  have hpref : ∀ i ≤ sectionFourAlpha T S x r, ∀ a ∈ pathComplement S x r, T.Adj a (x i) :=
    fun i hi a ha ↦ prefix_dominates_of_adj_pathComplement hT hxS hinj hadj hnoQ ha
      (by omega) ((Finset.mem_filter.mp hαI).2 a ha) i hi
  have hout_ne : ∀ j, sectionFourAlpha T S x r + 1 ≤ j → j ≤ r →
      (outNeighborFinset T (x j) (pathComplement S x r)).Nonempty := fun j hj1 hj2 ↦ by
    by_cases hj3 : j ≤ r - 3
    · have hj_notI : j ∉ I := fun hjI ↦ by
        have : j ≤ sectionFourAlpha T S x r := Finset.le_sup (f := id) hjI; omega
      have hnot_all : ¬ ∀ a ∈ pathComplement S x r, T.Adj a (x j) := fun hall ↦
        hj_notI (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le j, hj3⟩, hall⟩)
      push Not at hnot_all; obtain ⟨a, haA, hna⟩ := hnot_all
      exact ⟨a, mem_outNeighborFinset.mpr ⟨haA,
        (hT.adj_iff_not_adj ((mem_pathComplement.mp haA).2 j hj2).symm).mpr hna⟩⟩
    · obtain ⟨a, haA⟩ := pathComplement_nonempty hcard hr.2 hxS hinj
      exact ⟨a, mem_outNeighborFinset.mpr ⟨haA, hadjAr a haA j (by omega) hj2⟩⟩
  obtain ⟨z, hz_mem⟩ := hout_ne (sectionFourAlpha T S x r + 1) le_rfl (by omega)
  obtain ⟨hzA, hxα1_z⟩ := mem_outNeighborFinset.mp hz_mem
  exact ⟨⟨h2_le, by omega⟩, hpref, hout_ne, z, hzA,
    suffix_dominated_of_adj_pathComplement hT hxS hinj hadj hnoQ hzA hxα1_z,
    fun i hi ↦ hpref i hi z hzA⟩

/-- Two-sided degree bounds on `sectionFourAlpha T S x r`:
`n - #S - #(pathComplement S x r) ≤ α ≤ n - 1 - #(pathComplement S x r) / 2 ≤ n - 1`. -/
theorem fact_2 [Fintype V] {T : Digraph V} (hreg : T.IsRegularTournament)
    {S : Finset V} {x : ℕ → V} {r n : ℕ} (hcard : Fintype.card V = 2 * n + 1)
    (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅)) (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S)
    (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1)) :
    n - #S - #(pathComplement S x r) ≤ sectionFourAlpha T S x r ∧
      sectionFourAlpha T S x r ≤ n - 1 - #(pathComplement S x r) / 2 ∧
      sectionFourAlpha T S x r ≤ n - 1 := by
  classical
  have hT := hreg.isTournament; have hcA := card_pathComplement hcard hxS hinj
  obtain ⟨⟨h2α, hαr⟩, hpref, _, z, hzA, hz_suff, _⟩ :=
    sectionFourAlpha_spec hreg hcard hnS hr hxS hinj hadj hnoQ
  have h_suff_card := card_image_Icc_of_injOn (sectionFourAlpha T S x r + 1) r hinj le_rfl
  have hz_in := add_inNeighbor_le_of_dominates hreg hcard z
    ((Finset.Icc (sectionFourAlpha T S x r + 1) r).image x) ∅ (Finset.disjoint_empty_right _)
    fun v hv ↦ by rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
                  exact hz_suff i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
  obtain ⟨u, huA, hu_deg⟩ := exists_two_mul_outDegreeIn_ge hT (U := pathComplement S x r) ⟨z, hzA⟩
  have hA_pos : 1 ≤ #(pathComplement S x r) := Finset.card_pos.mpr ⟨z, hzA⟩
  have h_pref_card := card_image_Icc_of_injOn 0 (sectionFourAlpha T S x r) hinj (by omega)
  have hu_out := add_outNeighbor_le_of_dominates hreg hcard u
    ((Finset.Icc 0 (sectionFourAlpha T S x r)).image x) (pathComplement S x r)
    (disjoint_pathComplement_image_Icc S x r 0 (sectionFourAlpha T S x r) (by omega)).symm
    fun v hv ↦ by rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
                  exact hpref i (Finset.mem_Icc.mp hi).2 u huA
  omega

/-- Prefix subset `B = {x i | 1 ≤ i ≤ α - 1 ∧ ∃ b ∈ [α + 2, r], x i → x b}` of vertices inside
`{x 1, ..., x (α - 1)}` sending an arc into `{x (α + 2), ..., x r}`. -/
noncomputable def sectionFourB [Fintype V] (T : Digraph V) (S : Finset V) (x : ℕ → V)
    (r : ℕ) : Finset V :=
  @Finset.image ℕ V (Classical.decEq V) x
    (@Finset.filter ℕ
      (fun i ↦ ∃ b ∈ Finset.Icc (sectionFourAlpha T S x r + 2) r, T.Adj (x i) (x b))
      (Classical.decPred _) (Finset.Icc 1 (sectionFourAlpha T S x r - 1)))

/-- Definitional unfolding of `sectionFourB`. -/
lemma sectionFourB_def [Fintype V] (T : Digraph V) (S : Finset V) (x : ℕ → V) (r : ℕ) :
    sectionFourB T S x r = @Finset.image ℕ V (Classical.decEq V) x (@Finset.filter ℕ
      (fun i ↦ ∃ b ∈ Finset.Icc (sectionFourAlpha T S x r + 2) r, T.Adj (x i) (x b))
      (Classical.decPred _) (Finset.Icc 1 (sectionFourAlpha T S x r - 1))) := by rfl

/-- Membership characterization for `sectionFourB T S x r`. -/
@[simp] theorem mem_sectionFourB_iff [Fintype V] {T : Digraph V} {S : Finset V} {x : ℕ → V}
    {r : ℕ} {v : V} :
    v ∈ sectionFourB T S x r ↔
      ∃ i, (1 ≤ i ∧ i ≤ sectionFourAlpha T S x r - 1) ∧
        (∃ b, sectionFourAlpha T S x r + 2 ≤ b ∧ b ≤ r ∧ T.Adj (x i) (x b)) ∧ x i = v := by
  rw [sectionFourB_def]; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨by rintro ⟨i, ⟨hi, b, hb, hadj⟩, rfl⟩; exact ⟨i, hi, ⟨b, hb.1, hb.2, hadj⟩, rfl⟩,
    by rintro ⟨i, hi, ⟨b, hb1, hb2, hadj⟩, rfl⟩; exact ⟨i, ⟨hi, b, ⟨hb1, hb2⟩, hadj⟩, rfl⟩⟩

/-- Index-level membership characterization for `x i ∈ sectionFourB T S x r` when `x` is
injective on `[0, r]` and `i ≤ r`. -/
theorem x_mem_sectionFourB_iff [Fintype V] {T : Digraph V} {S : Finset V} {x : ℕ → V}
    {r i : ℕ} (hinj : Set.InjOn x (Set.Icc 0 r)) (hi : i ≤ r) :
    x i ∈ sectionFourB T S x r ↔
      (1 ≤ i ∧ i ≤ sectionFourAlpha T S x r - 1) ∧
        ∃ b, sectionFourAlpha T S x r + 2 ≤ b ∧ b ≤ r ∧ T.Adj (x i) (x b) := by
  have hα := sectionFourAlpha_le_sub_three T S x r; rw [mem_sectionFourB_iff]
  refine ⟨fun ⟨j, hj, hb, heq⟩ ↦ ?_, fun ⟨hi_bd, hb⟩ ↦ ⟨i, hi_bd, hb, rfl⟩⟩
  obtain rfl : j = i := hinj ⟨Nat.zero_le j, by omega⟩ ⟨Nat.zero_le i, hi⟩ heq; exact ⟨hj, hb⟩

/-- `sectionFourB T S x r` is contained in the prefix segment `(Finset.Icc 1 (α - 1)).image x`. -/
theorem sectionFourB_subset_image_Icc [Fintype V] [DecidableEq V] (T : Digraph V) (S : Finset V)
    (x : ℕ → V) (r : ℕ) :
    sectionFourB T S x r ⊆ (Finset.Icc 1 (sectionFourAlpha T S x r - 1)).image x := fun _ hv ↦ by
  obtain ⟨i, hi, _, rfl⟩ := mem_sectionFourB_iff.mp hv
  exact Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr hi, rfl⟩

/-- Initial forward-arc exclusions relative to `sectionFourAlpha` and `sectionFourB`:
(1) for `1 ≤ i ≤ α - 1` with `x i ∈ sectionFourB T S x r`, `∀ a < i, ¬ T.Adj (x a) (x (i + 1))`
and `T.Adj (x (i + 1)) (x a)`;
(2) for `α ≤ j`, `j + 2 ≤ r`, and `T.Adj (x j) (x r)`, `∀ i < α, ¬ T.Adj (x i) (x (j + 1))`
and `T.Adj (x (j + 1)) (x i)`. -/
theorem proposition_1 [Fintype V] {T : Digraph V} (hreg : T.IsRegularTournament)
    {S : Finset V} {x : ℕ → V} {r n : ℕ} (hcard : Fintype.card V = 2 * n + 1)
    (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅)) (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S)
    (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1)) :
    (∀ i, 1 ≤ i → i ≤ sectionFourAlpha T S x r - 1 → x i ∈ sectionFourB T S x r →
      ∀ a < i, ¬ T.Adj (x a) (x (i + 1)) ∧ T.Adj (x (i + 1)) (x a)) ∧
      (∀ j, sectionFourAlpha T S x r ≤ j → j + 2 ≤ r → T.Adj (x j) (x r) →
        ∀ i < sectionFourAlpha T S x r, ¬ T.Adj (x i) (x (j + 1)) ∧ T.Adj (x (j + 1)) (x i)) := by
  have hT := hreg.isTournament; obtain ⟨⟨h2α, hαr⟩, _, _, z, hzA, hz_suff, hz_pref⟩ :=
    sectionFourAlpha_spec hreg hcard hnS hr hxS hinj hadj hnoQ
  refine ⟨fun i hi1 hi2 hxiB a hai ↦ ?_, fun j hj1 hj2 hjr i hiα ↦ ?_⟩
  · obtain ⟨_, b, hb1, hb2, hxib⟩ := (x_mem_sectionFourB_iff hinj (by omega)).mp hxiB
    have hnot : ¬ T.Adj (x a) (x (i + 1)) := fun hai1 ↦
      not_exists_subset_path_of_no_extend hxS hnoQ hzA (exists_path_blocks_5
        (mem_pathComplement.mp hzA).2 hinj hadj (c₀ := a) (a₂ := a + 1) (c₂ := i) (a₁ := i + 1)
        (c₁ := b - 1) (a₃ := b) (by omega) hai1 (hz_suff (b - 1) (by omega) (by omega))
        (hz_pref (a + 1) (by omega)) hxib)
    exact ⟨hnot, adj_path_of_not_adj hT hinj (by omega) (by omega) (by omega) hnot⟩
  · have hnot := lemma_3_4 hT hinj hadj (mem_pathComplement.mp hzA).2 hz_suff hz_pref
      (not_exists_subset_path_of_no_extend hxS hnoQ hzA)
      hj1 hj2 le_rfl hjr i hiα (j + 1) le_rfl (by omega)
    exact ⟨hnot, adj_path_of_not_adj hT hinj (by omega) (by omega) (by omega) hnot⟩

end PivotAndPropositionOne

end Papers.arxiv_2112_08807
