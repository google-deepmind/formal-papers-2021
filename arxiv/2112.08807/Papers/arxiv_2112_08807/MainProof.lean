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

public import Papers.arxiv_2112_08807.CaseOneSetsWF

/-!
# Section 4 Main Proof: Cases I.1, I.2, II, and Path Extension in `T - S`

This module completes Section 4 (L602 and L772–828 of `main.tex`)
and proves Theorem 1.5 (L121–123) of Darbinyan and Gutin (`arXiv:2112.08807v1`)
under standard Lean axioms:

1. **Unconditional boundary-four dominance** (`right_four_dominates_pathComplement`,
   `three_le_sectionFourAlpha`): without assuming Case I, `{x (r - 3), x (r - 2), x (r - 1), x r}`
   dominates `pathComplement S x r`, and dualizing gives `3 ≤ sectionFourAlpha T S x r` (resolving
   the premature converse-duality remark at L602 without circularity).
2. **Completion of Case I** (`case_one_contradiction`, `main.tex` L772–822): using the rightmost
   index `q` with `(inNeighborFinset T (x q) A).Nonempty`, `2 ≤ #A`, `p = max {i ∈ [α + s, q - 1] |
   x i → x r}`, and `m = max {i ∈ [1, r - 2] | x i → x r}`, both Case I.1 (`q ≤ m`) and Case I.2
   (`m = p < q`) yield degree contradictions.
3. **Completion of Case II and path extension** (`case_two_contradiction`,
   `regular_compl_path_extend`, `theorem_1_5`, `main.tex` L121–123 and L824–828): Case II reduces
   either to Case I in `T.reverse` or directly to `lemma_3_3`, establishing one-step path extension
   from length `r` to `r + 1` in `T - S` both for `(5 ≤ n ∧ 2 * #S + 2 ≤ n)` (Theorem 1.5) and for
   `(n = 4 ∧ S = ∅)` (regular tournaments of order `9`).

## Main declarations

- `Papers.arxiv_2112_08807.right_four_dominates_pathComplement`,
  `Papers.arxiv_2112_08807.three_le_sectionFourAlpha`
- `Papers.arxiv_2112_08807.case_one_contradiction`,
  `Papers.arxiv_2112_08807.case_two_contradiction`
- `Papers.arxiv_2112_08807.regular_compl_path_extend`,
  `Papers.arxiv_2112_08807.theorem_1_5`

## Source correspondence

- `main.tex` ( L121–123; Section 4 L602 and L772–828).
  At L602, the paper remarks `"by duality, {x_{r-3}, x_{r-2}, x_{r-1}, x_r} → A"` inside Case I,
  whereas `T.reverse` need not satisfy Case I; `right_four_dominates_pathComplement` proves this
  unconditionally by handling the `β = 2` non-Case-I configuration in `T.reverse` via Lemma 3.3(2).

## Formalization Notes

- None in this module; see `README.md#formalization-notes` for paper-level statement notes.
-/

public section

namespace Papers.arxiv_2112_08807

open Digraph Finset Function

/-! ### Section 1: Internal Helpers -/

section Helpers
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
  have : Nonempty V := ⟨v⟩
  obtain ⟨n', hc', hd'⟩ := hreg.exists_card_eq_two_mul_add_one
  obtain rfl : n' = n := by omega
  exact hd' v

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

private lemma disjoint_image_Icc_of_lt [DecidableEq V] {x : ℕ → V} {r : ℕ}
    (hinj : Set.InjOn x (Set.Icc 0 r)) {a₁ b₁ a₂ b₂ : ℕ} (hb₁ : b₁ < a₂) (hb₂ : b₂ ≤ r) :
    Disjoint ((Finset.Icc a₁ b₁).image x) ((Finset.Icc a₂ b₂).image x) :=
  Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦ by
    rcases Finset.mem_image.mp hv₁ with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hv₂ with ⟨j, hj, heq⟩
    have hi_le : i ≤ b₁ := (Finset.mem_Icc.mp hi).2
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    have hij := hinj ⟨Nat.zero_le i, by omega⟩ ⟨Nat.zero_le j, hj2.trans hb₂⟩ heq.symm
    omega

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

end Helpers

/-! ### Section 2: Unconditional Four-Vertex Boundary Dominance (`main.tex` L602) -/

section UnconditionalBoundaryFour
variable {V : Type*}

/-- Unconditional suffix-four dominance: `{x (r - 3), x (r - 2), x (r - 1), x r}` dominates
`pathComplement S x r`, equivalently `3 ≤ sectionFourAlpha T.reverse S (fun i ↦ x (r - i)) r`. -/
theorem right_four_dominates_pathComplement [Fintype V] {T : Digraph V}
    (hreg : T.IsRegularTournament) {S : Finset V} {x : ℕ → V} {r n : ℕ}
    (hcard : Fintype.card V = 2 * n + 1)
    (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅)) (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S)
    (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1)) :
    3 ≤ sectionFourAlpha T.reverse S (fun i ↦ x (r - i)) r ∧
      ∀ j, r - 3 ≤ j → j ≤ r → ∀ a ∈ pathComplement S x r, T.Adj (x j) a := by
  classical
  have hT := hreg.isTournament
  obtain ⟨_, hnS4, _⟩ := hnS_bounds hnS
  have hr7 := (fact_1 hreg hcard hnS hr hxS hinj hadj hnoQ).2.2.1
  let y : ℕ → V := fun i ↦ x (r - i)
  have hreg_rev : T.reverse.IsRegularTournament := isRegularTournament_reverse_iff.mpr hreg
  have hyS : ∀ i ≤ r, y i ∉ S := fun i _ ↦ hxS (r - i) (Nat.sub_le r i)
  have hrev := reverse_path_props hinj hadj
  have hnoQ_rev := no_extend_reverse hxS hnoQ
  obtain ⟨⟨h2β, _⟩, hpref_rev, _, z', hz'A_rev, hz'_suff, hz'_pref⟩ :=
    sectionFourAlpha_spec hreg_rev hcard hnS hr hyS hrev.1 hrev.2 hnoQ_rev
  have hz'A : z' ∈ pathComplement S x r := by rwa [pathComplement_reverse_index] at hz'A_rev
  have h3β : 3 ≤ sectionFourAlpha T.reverse S y r := by
    by_cases hCaseI_rev :
        ∀ j, 1 ≤ j → j ≤ sectionFourAlpha T.reverse S y r - 1 → T.reverse.Adj (y r) (y j)
    · exact (three_le_alpha_of_caseI hreg_rev hcard hnS hr hyS hrev.1 hrev.2 hnoQ_rev
        hCaseI_rev).1
    · by_contra hlt3
      have hβ2 : sectionFourAlpha T.reverse S y r = 2 := by omega
      push Not at hCaseI_rev
      obtain ⟨j, hj1, hj2, hnot_rev⟩ := hCaseI_rev
      obtain rfl : j = 1 := by omega
      have hy1_yr : T.reverse.Adj (y 1) (y r) :=
        adj_path_of_not_adj hreg_rev.isTournament hrev.1 (by omega) le_rfl (by omega) hnot_rev
      have hx0_xr1 : T.Adj (x 0) (x (r - 1)) := by simpa [y, reverse_adj] using hy1_yr
      have hle3 := (lemma_3_3 hreg_rev.isTournament hrev.1 hrev.2
        (α := 2) ⟨le_rfl, by omega⟩ (mem_pathComplement.mp hz'A_rev).2
        (by simpa [hβ2] using hz'_suff) (by simpa [hβ2] using hz'_pref)
        (not_exists_subset_path_of_no_extend hyS hnoQ_rev hz'A_rev)
        (s := 1) (t := r) ⟨le_rfl, le_rfl⟩ ⟨by omega, le_rfl⟩ hy1_yr).2 (by omega)
      have hno_in : ∀ i, 1 ≤ i → i ≤ r - 4 → ¬ T.Adj (x i) (x r) := fun i hi1 hi2 hxir ↦ by
        have hnot_b := hle3 (r - i) (by omega) (by omega)
        apply hnot_b
        simpa [y, reverse_adj, Nat.sub_sub_self (by omega : i ≤ r)] using hxir
      have hxr2_xr : T.Adj (x (r - 2)) (x r) := by
        by_contra hnr2
        have hsub : inNeighborFinset T (x r) ((Finset.Icc 0 r).image x) ⊆
            {x 0, x (r - 3), x (r - 1)} := fun w hw ↦ by
          obtain ⟨hwP, hwr⟩ := mem_inNeighborFinset.mp hw
          rcases Finset.mem_image.mp hwP with ⟨i, hi, rfl⟩
          have hi_le := (Finset.mem_Icc.mp hi).2
          have hi_ner : i ≠ r := fun h ↦ hT.isLoopless.not_adj_self _ (h ▸ hwr)
          have hi_ner2 : i ≠ r - 2 := fun h ↦ hnr2 (h ▸ hwr)
          have hi_not_mid : ¬ (1 ≤ i ∧ i ≤ r - 4) := fun ⟨h1, h2⟩ ↦ hno_in i h1 h2 hwr
          rcases (by omega : i = 0 ∨ i = r - 3 ∨ i = r - 1) with rfl | rfl | rfl <;> simp
        have hc := (claim_1_degree_path hreg hcard hnS hr hxS hinj hadj hnoQ).2.trans
          (Finset.card_le_card hsub)
        have hc3 : #({x 0, x (r - 3), x (r - 1)} : Finset V) ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
        omega
      have hc4 := claim_4_adj hreg hcard hnS hr hxS hinj hadj hnoQ
      exact not_exists_subset_path_of_no_extend hxS hnoQ hz'A (exists_path_blocks_5
        (mem_pathComplement.mp hz'A).2 hinj hadj
        (c₀ := 0) (a₂ := 1) (c₂ := r - 2) (a₁ := r - 1) (c₁ := r - 1) (a₃ := r)
        (by omega) hx0_xr1 (hc4.2 z' hz'A (r - 1) (by omega) (by omega))
        (hc4.1 z' hz'A 1 (by omega)) hxr2_xr)
  refine ⟨h3β, fun j hj1 hj2 a ha ↦ ?_⟩
  have ha_rev : a ∈ pathComplement S y r := by rwa [pathComplement_reverse_index]
  have hadj_rev := hpref_rev (r - j) (by omega) a ha_rev
  simpa [y, reverse_adj, Nat.sub_sub_self hj2] using hadj_rev

/-- Unconditional prefix-four dominance: `3 ≤ sectionFourAlpha T S x r` and `pathComplement S x r`
dominates `{x 0, x 1, x 2, x 3}`. -/
theorem three_le_sectionFourAlpha [Fintype V] {T : Digraph V}
    (hreg : T.IsRegularTournament) {S : Finset V} {x : ℕ → V} {r n : ℕ}
    (hcard : Fintype.card V = 2 * n + 1)
    (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅)) (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S)
    (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1)) :
    3 ≤ sectionFourAlpha T S x r ∧
      ∀ i ≤ 3, ∀ a ∈ pathComplement S x r, T.Adj a (x i) := by
  have hT := hreg.isTournament
  have hr7 := (fact_1 hreg hcard hnS hr hxS hinj hadj hnoQ).2.2.1
  obtain ⟨_, hpref, hout_ne, _⟩ := sectionFourAlpha_spec hreg hcard hnS hr hxS hinj hadj hnoQ
  have hrev := reverse_path_props hinj hadj
  have hdom_rev := (right_four_dominates_pathComplement
    (isRegularTournament_reverse_iff.mpr hreg) hcard hnS hr
    (fun i _ ↦ hxS (r - i) (Nat.sub_le r i)) hrev.1 hrev.2 (no_extend_reverse hxS hnoQ)).2
  have hx3 : ∀ a ∈ pathComplement S x r, T.Adj a (x 3) := fun a ha ↦ by
    have ha_rev : a ∈ pathComplement S (fun i ↦ x (r - i)) r := by
      rwa [pathComplement_reverse_index]
    have := hdom_rev (r - 3) le_rfl (by omega) a ha_rev
    simpa [reverse_adj, show r - (r - 3) = 3 by omega] using this
  have h3α : 3 ≤ sectionFourAlpha T S x r := by
    by_contra hlt3
    obtain ⟨a, ha_mem⟩ := hout_ne 3 (by omega) (by omega)
    obtain ⟨haA, h3a⟩ := mem_outNeighborFinset.mp ha_mem
    exact hT.isOriented.not_adj_symm h3a (hx3 a haA)
  exact ⟨h3α, fun i hi a ha ↦ hpref i (hi.trans h3α) a ha⟩

end UnconditionalBoundaryFour

/-! ### Section 3: Completion of Case I, Case II, and Path Extension (`main.tex` L772–828) -/

section MainContradictionAndExtension
variable {V : Type*}

/-- Completion of the prefix-dominance regime: assuming `x r` dominates `{x 1, ..., x (α - 1)}`,
analyzing the rightmost index `q` with `(inNeighborFinset T (x q) A).Nonempty` yields `False`. -/
theorem case_one_contradiction [Fintype V] {T : Digraph V}
    (hreg : T.IsRegularTournament) {S : Finset V} {x : ℕ → V} {r n : ℕ}
    (hcard : Fintype.card V = 2 * n + 1)
    (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅)) (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S)
    (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1))
    (hCaseI : ∀ i, 1 ≤ i → i ≤ sectionFourAlpha T S x r - 1 → T.Adj (x r) (x i)) :
    False := by
  classical
  have hT := hreg.isTournament
  obtain ⟨h2S, hnS4, _⟩ := hnS_bounds hnS
  have hcA := card_pathComplement hcard hxS hinj
  have hA_le := (claim_3 hreg hcard hnS hr hxS hinj hadj hnoQ).1
  have hf2 := fact_2 hreg hcard hnS hr hxS hinj hadj hnoQ
  have h3α := (three_le_alpha_of_caseI hreg hcard hnS hr hxS hinj hadj hnoQ hCaseI).1
  obtain ⟨_, _, hout_ne, _⟩ := sectionFourAlpha_spec hreg hcard hnS hr hxS hinj hadj hnoQ
  obtain ⟨hαs_le, hαs_adj, hmin_s, _⟩ :=
    sectionFourS_spec hreg hcard hnS hr hxS hinj hadj hnoQ hCaseI
  obtain ⟨hnot_αr, hs1⟩ := claim_11 hreg hcard hnS hr hxS hinj hadj hnoQ hCaseI
  have hc9 := claim_9 hreg hcard hnS hr hxS hinj hadj hnoQ hCaseI
  have hc13 := claim_13 hreg hcard hnS hr hxS hinj hadj hnoQ hCaseI
  have hr4_dom := (right_four_dominates_pathComplement hreg hcard hnS hr hxS hinj hadj hnoQ).2
  let α := sectionFourAlpha T S x r
  let s := sectionFourS T S x r
  -- Rightmost index `q` with `(inNeighborFinset T (x q) A).Nonempty`
  let Q_idx := (Finset.Icc 0 r).filter fun i ↦
    (inNeighborFinset T (x i) (pathComplement S x r)).Nonempty
  have hαs1_Q : α + s + 1 ∈ Q_idx :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, hc13⟩
  let q := Q_idx.max' ⟨α + s + 1, hαs1_Q⟩
  have hq_Q : q ∈ Q_idx := Finset.max'_mem Q_idx ⟨α + s + 1, hαs1_Q⟩
  obtain ⟨hqIcc, hzq_ne⟩ := Finset.mem_filter.mp hq_Q
  have hq_ge : α + s + 1 ≤ q := Finset.le_max' Q_idx _ hαs1_Q
  obtain ⟨z', hz'_in⟩ := hzq_ne
  obtain ⟨hz'A, hz'_xq⟩ := mem_inNeighborFinset.mp hz'_in
  have hq_le_r4 : q ≤ r - 4 := by
    by_contra hgt
    have := hr4_dom q (by omega) (Finset.mem_Icc.mp hqIcc).2 z' hz'A
    exact hT.isOriented.not_adj_symm hz'_xq this
  have hz'_pref : ∀ i ≤ q, T.Adj z' (x i) :=
    prefix_dominates_of_adj_pathComplement hT hxS hinj hadj hnoQ hz'A (by omega) hz'_xq
  have hsuff_A : ∀ i, q + 1 ≤ i → i ≤ r → ∀ a ∈ pathComplement S x r, T.Adj (x i) a :=
    fun i hi1 hi2 a ha ↦
      (hT.adj_iff_not_adj ((mem_pathComplement.mp ha).2 i hi2).symm).mpr fun hai ↦ by
        have hiQ : i ∈ Q_idx := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le i, hi2⟩, ⟨a, mem_inNeighborFinset.mpr ⟨ha, hai⟩⟩⟩
        have := Finset.le_max' Q_idx i hiQ; omega
  have hz'_suff : ∀ i, q + 1 ≤ i → i ≤ r → T.Adj (x i) z' := fun i hi1 hi2 ↦
    hsuff_A i hi1 hi2 z' hz'A
  -- Bound `q ≤ n - 1` from `d^+(z')`
  have hq_le_n1 : q ≤ n - 1 := by
    have hout := add_outNeighbor_le_of_dominates hreg hcard z' ((Finset.Icc 0 q).image x) ∅
      (Finset.disjoint_empty_right _) fun v hv ↦ by
        rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
        exact hz'_pref i (Finset.mem_Icc.mp hi).2
    rw [card_image_Icc_of_injOn 0 q hinj (by omega)] at hout; omega
  -- Prove `2 ≤ #A` via an out-neighbor `w ∈ A` of `x (α + s)` distinct from `z'`
  obtain ⟨w, hw_out⟩ := hout_ne (α + s) (by omega) (by omega)
  obtain ⟨hwA, hxαs_w⟩ := mem_outNeighborFinset.mp hw_out
  have hw_nez' : w ≠ z' := fun heq ↦
    hT.isOriented.not_adj_symm (heq ▸ hxαs_w) (hz'_pref (α + s) (by omega))
  have hA2 : 2 ≤ #(pathComplement S x r) := Finset.one_lt_card.mpr ⟨w, hwA, z', hz'A, hw_nez'⟩
  -- Maximum `p ∈ [α + s, q - 1]` with `T.Adj (x p) (x r)` and Lemma 3.3(1) on `(q, z')`
  let Jp := (Finset.Icc (α + s) (q - 1)).filter fun i ↦ T.Adj (x i) (x r)
  have hαs_Jp : α + s ∈ Jp :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hαs_adj⟩
  let p := Jp.max' ⟨α + s, hαs_Jp⟩
  have hp_Jp : p ∈ Jp := Finset.max'_mem Jp ⟨α + s, hαs_Jp⟩
  obtain ⟨hpIcc, hxpr⟩ := Finset.mem_filter.mp hp_Jp
  obtain ⟨hp1, hp2⟩ := Finset.mem_Icc.mp hpIcc
  have hp_excl : ∀ a, a + 2 ≤ p → ∀ b, q + 2 ≤ b → b + 1 ≤ r → ¬ T.Adj (x a) (x b) :=
    (lemma_3_3 hT hinj hadj (α := q) ⟨by omega, by omega⟩ (mem_pathComplement.mp hz'A).2
      hz'_suff hz'_pref (not_exists_subset_path_of_no_extend hxS hnoQ hz'A)
      (s := p) (t := r) ⟨by omega, by omega⟩ ⟨by omega, le_rfl⟩ hxpr).1
  -- Maximum `m ∈ [1, r - 2]` with `T.Adj (x m) (x r)`
  let Jm := (Finset.Icc 1 (r - 2)).filter fun i ↦ T.Adj (x i) (x r)
  have hp_Jm : p ∈ Jm :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hxpr⟩
  let m := Jm.max' ⟨p, hp_Jm⟩
  have hm_Jm : m ∈ Jm := Finset.max'_mem Jm ⟨p, hp_Jm⟩
  obtain ⟨hmIcc, hxmr⟩ := Finset.mem_filter.mp hm_Jm
  obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hmIcc
  have hp_le_m : p ≤ m := Finset.le_max' Jm p hp_Jm
  let U3 : Finset V := (Finset.Icc (q + 2) (r - 1)).image x
  have hU3_card : #U3 = r - q - 2 :=
    (card_image_Icc_of_injOn (q + 2) (r - 1) hinj (by omega)).trans (by omega)
  by_cases hqm : q ≤ m
  · -- Case I.1: `q ≤ m`
    have hxm1_pref : ∀ j < q, T.Adj (x (m + 1)) (x j) := fun j hjq ↦
      adj_path_of_not_adj hT hinj (by omega) (by omega) (by omega) fun hjm1 ↦
        not_exists_subset_path_of_no_extend hxS hnoQ hz'A (exists_path_blocks_5
          (mem_pathComplement.mp hz'A).2 hinj hadj
          (c₀ := j) (a₂ := j + 1) (c₂ := m) (a₁ := m + 1) (c₁ := r - 1) (a₃ := r)
          (by omega) hjm1 (hz'_suff (r - 1) (by omega) (by omega))
          (hz'_pref (j + 1) (by omega)) hxmr)
    let Pq : Finset V := (Finset.Icc 0 (q - 1)).image x
    have hPq_card : #Pq = q :=
      (card_image_Icc_of_injOn 0 (q - 1) hinj (by omega)).trans (by omega)
    have hxm2_not : x (m + 2) ∉ pathComplement S x r ∪ Pq := by
      rw [Finset.mem_union]; rintro (hA | hP)
      · exact (mem_pathComplement.mp hA).2 (m + 2) (by omega) rfl
      · rcases Finset.mem_image.mp hP with ⟨j, hj, heq⟩; have hj2 := (Finset.mem_Icc.mp hj).2
        have := hinj ⟨Nat.zero_le j, by omega⟩ ⟨Nat.zero_le _, by omega⟩ heq; omega
    have hd_APq : Disjoint (pathComplement S x r) Pq :=
      disjoint_pathComplement_image_Icc S x r 0 (q - 1) (by omega)
    have hout_m1 := add_outNeighbor_le_of_dominates hreg hcard (x (m + 1))
      (insert (x (m + 2)) (pathComplement S x r ∪ Pq)) ∅ (Finset.disjoint_empty_right _)
      fun v hv ↦ by
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact hadj (m + 1) (by omega)
        · rcases Finset.mem_union.mp hv' with hvA | hvP
          · exact hsuff_A (m + 1) (by omega) (by omega) v hvA
          · rcases Finset.mem_image.mp hvP with ⟨j, hj, rfl⟩
            exact hxm1_pref j (by have := (Finset.mem_Icc.mp hj).2; omega)
    rw [Finset.card_insert_of_notMem hxm2_not, Finset.card_union_of_disjoint hd_APq,
      hPq_card] at hout_m1
    let M_idx := (Finset.Icc (α + 2) (q + 1)).filter fun b ↦ x b ∈ sectionFourM T S x r
    have hMidx_card : #M_idx = #(sectionFourM T S x r) := by
      refine Finset.card_bij (fun b _ ↦ x b) (fun b hb ↦ (Finset.mem_filter.mp hb).2)
        (fun b₁ hb₁ b₂ hb₂ heq ↦ hinj
          ⟨Nat.zero_le _, by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb₁).1).2; omega⟩
          ⟨Nat.zero_le _, by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb₂).1).2; omega⟩ heq)
        fun v hv ↦ by
          obtain ⟨b, ⟨hb1, hb2⟩, ⟨g, hgα, hgb⟩, rfl⟩ := mem_sectionFourM_iff.mp hv
          have hb_le : b ≤ q + 1 := by
            by_contra hgt; exact hp_excl g (by omega) b (by omega) (by omega) hgb
          exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb1, hb_le⟩, hv⟩, rfl⟩
    let M_pred : Finset V := M_idx.image fun b ↦ x (b - 1)
    have hMpred_card : #M_pred = #(sectionFourM T S x r) := by
      rw [← hMidx_card]
      exact Finset.card_image_of_injOn fun b₁ hb₁ b₂ hb₂ heq ↦ by
        obtain ⟨h1a, h1b⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hb₁).1
        obtain ⟨h2a, h2b⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hb₂).1
        have := hinj ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ heq; omega
    have hMpred_sub : M_pred ⊆ (Finset.Icc (α + 1) q).image x := fun v hv ↦ by
      rcases Finset.mem_image.mp hv with ⟨b, hb, rfl⟩
      obtain ⟨hb1, hb2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
      exact Finset.mem_image.mpr ⟨b - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
    have hdom_U3_Mpred : ∀ u ∈ U3, ∀ v ∈ M_pred, T.Adj u v := fun u hu v hv ↦ by
      rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
      obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
      rcases Finset.mem_image.mp hv with ⟨b, hb, rfl⟩
      obtain ⟨hbIcc, hxbM⟩ := Finset.mem_filter.mp hb
      obtain ⟨hb1, hb2⟩ := Finset.mem_Icc.mp hbIcc
      obtain ⟨_, g, hgα, hgb⟩ := (x_mem_sectionFourM_iff hinj (by omega)).mp hxbM
      exact adj_path_of_not_adj hT hinj (by omega) (by omega) (by omega) fun hb1_i ↦
        not_exists_subset_path_of_no_extend hxS hnoQ hz'A (exists_path_blocks_5
          (mem_pathComplement.mp hz'A).2 hinj hadj
          (c₀ := g) (a₂ := g + 1) (c₂ := b - 1) (a₁ := b) (c₁ := i - 1) (a₃ := i)
          (by omega) hgb (hz'_suff (i - 1) (by omega) (by omega))
          (hz'_pref (g + 1) (by omega)) hb1_i)
    let P_pref : Finset V := (Finset.Icc 0 (α - 1)).image x
    have hPpref_card : #P_pref = α :=
      (card_image_Icc_of_injOn 0 (α - 1) hinj (by omega)).trans (by omega)
    have hd_PM : Disjoint P_pref M_pred :=
      (disjoint_image_Icc_of_lt hinj (by omega) (by omega)).mono_right hMpred_sub
    have hd_A_PM : Disjoint (pathComplement S x r) (P_pref ∪ M_pred) :=
      Finset.disjoint_union_right.mpr ⟨disjoint_pathComplement_image_Icc S x r 0 _ (by omega),
        (disjoint_pathComplement_image_Icc S x r _ _ (by omega)).mono_right hMpred_sub⟩
    have hd_all_U3 : Disjoint (pathComplement S x r ∪ (P_pref ∪ M_pred)) U3 :=
      Finset.disjoint_union_left.mpr ⟨disjoint_pathComplement_image_Icc S x r _ _ (by omega),
        Finset.disjoint_union_left.mpr ⟨disjoint_image_Icc_of_lt hinj (by omega) (by omega),
          (disjoint_image_Icc_of_lt hinj (by omega) (by omega)).mono_left hMpred_sub⟩⟩
    have hU3_ne : U3.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, huU3, hu_deg⟩ := exists_two_mul_outDegreeIn_ge hT hU3_ne
    have hout_u := add_outNeighbor_le_of_dominates hreg hcard u
      (pathComplement S x r ∪ (P_pref ∪ M_pred)) U3 hd_all_U3 fun v hv ↦ by
        rcases Finset.mem_image.mp huU3 with ⟨i, hi, rfl⟩
        obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
        rcases Finset.mem_union.mp hv with hvA | hvPM
        · exact hsuff_A i (by omega) (by omega) v hvA
        · rcases Finset.mem_union.mp hvPM with hvP | hvM
          · rcases Finset.mem_image.mp hvP with ⟨a, ha, rfl⟩
            have ha2 := (Finset.mem_Icc.mp ha).2
            exact adj_path_of_not_adj hT hinj (by omega) (by omega) (by omega)
              (hp_excl a (by omega) i hi1 (by omega))
          · exact hdom_U3_Mpred (x i) huU3 v hvM
    rw [Finset.card_union_of_disjoint hd_A_PM, Finset.card_union_of_disjoint hd_PM,
      hPpref_card, hMpred_card] at hout_u
    change n - #S - #(pathComplement S x r) ≤ α ∧ _ at hf2
    change 2 * n - 2 * #S - α - 3 ≤ 2 * #(sectionFourM T S x r) at hc9
    omega
  · -- Case I.2: `m = p < q`
    have hmp_eq : m = p := le_antisymm
      (Finset.le_max' Jp m (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hxmr⟩)) hp_le_m
    have hxr_sub : inNeighborFinset T (x r) ((Finset.Icc 0 r).image x) ⊆
        {x 0, x (r - 1)} ∪ (Finset.Icc (α + s) m).image x := fun v hv ↦ by
      obtain ⟨hvP, hvr⟩ := mem_inNeighborFinset.mp hv
      rcases Finset.mem_image.mp hvP with ⟨j, hj, rfl⟩
      have hj_le := (Finset.mem_Icc.mp hj).2
      have hj_ner : j ≠ r := fun h ↦ hT.isLoopless.not_adj_self _ (h ▸ hvr)
      by_cases hj0r1 : j = 0 ∨ j = r - 1
      · rcases hj0r1 with rfl | rfl <;> simp
      · have hj_gt_α : α < j := by
          by_contra hle
          by_cases hja : j = sectionFourAlpha T S x r
          · exact hnot_αr (hja ▸ hvr)
          · exact hT.isOriented.not_adj_symm hvr (hCaseI j (by omega) (by omega))
        have hj_ge_αs : α + s ≤ j := by
          by_contra hlt; exact (hmin_s j (by omega) (by omega)).1 hvr
        have hj_le_m : j ≤ m := Finset.le_max' Jm j
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hvr⟩)
        exact Finset.mem_union.mpr (.inr
          (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj_ge_αs, hj_le_m⟩, rfl⟩))
    have hm_low : n - #S + α + s - 3 ≤ m ∧ α + s + 1 ≤ m := by
      have hc1 := (claim_1_degree_path hreg hcard hnS hr hxS hinj hadj hnoQ).2.trans
        ((Finset.card_le_card hxr_sub).trans (Finset.card_union_le _ _))
      have hc2 : #({x 0, x (r - 1)} : Finset V) ≤ 2 := Finset.card_insert_le _ _
      rw [card_image_Icc_of_injOn (α + s) m hinj (by omega)] at hc1
      omega
    have hq_le_n2 : q ≤ n - 2 := by
      by_contra hgt
      have hq_eq : q = n - 1 := by omega
      let Pq_full : Finset V := (Finset.Icc 0 q).image x
      have hPq_sub : Pq_full ⊆ outNeighborFinset T z' Finset.univ := fun v hv ↦ by
        rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
        exact mem_outNeighborFinset.mpr ⟨Finset.mem_univ _, hz'_pref i (Finset.mem_Icc.mp hi).2⟩
      have hPq_eq : outNeighborFinset T z' Finset.univ = Pq_full := by
        refine (Finset.eq_of_subset_of_card_le hPq_sub ?_).symm
        rw [card_outNeighborFinset_univ, (regular_degrees hreg hcard z').2,
          card_image_Icc_of_injOn 0 q hinj (by omega)]
        omega
      have hw_not_out : w ∉ outNeighborFinset T z' Finset.univ := by
        rw [hPq_eq]; intro hwP
        rcases Finset.mem_image.mp hwP with ⟨i, hi, rfl⟩
        exact (mem_pathComplement.mp hwA).2 i ((Finset.mem_Icc.mp hi).2.trans (by omega)) rfl
      have hwz' : T.Adj w z' := (hT.adj_iff_not_adj hw_nez').mpr fun hz'w ↦
        hw_not_out (mem_outNeighborFinset.mpr ⟨Finset.mem_univ _, hz'w⟩)
      exact not_two_step_through_pathComplement hxS hinj hadj hnoQ hwA hz'A hw_nez' hwz'
        (i := α + s) (by omega) hxαs_w (hz'_pref (α + s + 2) (by omega))
    let P_m2 : Finset V := (Finset.Icc 0 (m - 2)).image x
    have hPm2_card : #P_m2 = m - 1 :=
      (card_image_Icc_of_injOn 0 (m - 2) hinj (by omega)).trans (by omega)
    have hd_APm2 : Disjoint (pathComplement S x r) P_m2 :=
      disjoint_pathComplement_image_Icc S x r 0 (m - 2) (by omega)
    have hd_base_U3 : Disjoint (pathComplement S x r ∪ P_m2) U3 :=
      Finset.disjoint_union_left.mpr ⟨disjoint_pathComplement_image_Icc S x r _ _ (by omega),
        disjoint_image_Icc_of_lt hinj (by omega) (by omega)⟩
    have hdom_U3_base : ∀ u ∈ U3, ∀ v ∈ pathComplement S x r ∪ P_m2, T.Adj u v :=
      fun u hu v hv ↦ by
        rcases Finset.mem_image.mp hu with ⟨b, hb, rfl⟩
        obtain ⟨hb1, hb2⟩ := Finset.mem_Icc.mp hb
        rcases Finset.mem_union.mp hv with hvA | hvP
        · exact hsuff_A b (by omega) (by omega) v hvA
        · rcases Finset.mem_image.mp hvP with ⟨a, ha, rfl⟩
          have ha2 := (Finset.mem_Icc.mp ha).2
          exact adj_path_of_not_adj hT hinj (by omega) (by omega) (by omega)
            (hp_excl a (by omega) b hb1 (by omega))
    have hxr1_U3 : x (r - 1) ∈ U3 :=
      Finset.mem_image.mpr ⟨r - 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, rfl⟩
    change n - #S - #(pathComplement S x r) ≤ α ∧ _ at hf2
    by_cases hU3_reg : (T.induce (U3 : Set V)).IsRegularTournament
    · obtain ⟨_, hdeg_reg⟩ := regular_induce_finset_degree ⟨x (r - 1), hxr1_U3⟩ hU3_reg
      have hxr1_deg := (hdeg_reg (x (r - 1)) hxr1_U3).2
      have hxr_not_base : x r ∉ pathComplement S x r ∪ P_m2 := by
        rw [Finset.mem_union]; rintro (hA | hP)
        · exact (mem_pathComplement.mp hA).2 r le_rfl rfl
        · rcases Finset.mem_image.mp hP with ⟨a, ha, heq⟩; have ha2 := (Finset.mem_Icc.mp ha).2
          have := hinj ⟨Nat.zero_le a, by omega⟩ ⟨Nat.zero_le r, le_rfl⟩ heq; omega
      have hxr_not_U3 : x r ∉ U3 := fun h ↦ by
        rcases Finset.mem_image.mp h with ⟨b, hb, heq⟩; have hb2 := (Finset.mem_Icc.mp hb).2
        have := hinj ⟨Nat.zero_le b, by omega⟩ ⟨Nat.zero_le r, le_rfl⟩ heq; omega
      have hadj_r1 : T.Adj (x (r - 1)) (x r) := by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ r)] using hadj (r - 1) (by omega)
      have hout_r1 := add_outNeighbor_le_of_dominates hreg hcard (x (r - 1))
        (insert (x r) (pathComplement S x r ∪ P_m2)) U3
        (Finset.disjoint_insert_left.mpr ⟨hxr_not_U3, hd_base_U3⟩)
        fun v hv ↦ (Finset.mem_insert.mp hv).elim (fun h ↦ h ▸ hadj_r1)
          (fun h ↦ hdom_U3_base (x (r - 1)) hxr1_U3 v h)
      rw [Finset.card_insert_of_notMem hxr_not_base, Finset.card_union_of_disjoint hd_APm2,
        hPm2_card] at hout_r1
      omega
    · obtain ⟨u, huU3, hu_strict⟩ := exists_two_mul_outDegreeIn_strict_of_not_regular hT hU3_reg
      have hout_u := add_outNeighbor_le_of_dominates hreg hcard u
        (pathComplement S x r ∪ P_m2) U3 hd_base_U3 fun v hv ↦ hdom_U3_base u huU3 v hv
      rw [Finset.card_union_of_disjoint hd_APm2, hPm2_card] at hout_u
      omega

/-- Completion of the complementary regime: assuming some `p ∈ [1, α - 1]` satisfies
`T.Adj (x p) (x r)`, either converse duality reduces to `case_one_contradiction` or forward-chord
exclusion eliminates `p`. -/
theorem case_two_contradiction [Fintype V] {T : Digraph V}
    (hreg : T.IsRegularTournament) {S : Finset V} {x : ℕ → V} {r n : ℕ}
    (hcard : Fintype.card V = 2 * n + 1)
    (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅)) (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S)
    (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1))
    (hCaseII : ∃ p, 1 ≤ p ∧ p ≤ sectionFourAlpha T S x r - 1 ∧ T.Adj (x p) (x r)) :
    False := by
  have hT := hreg.isTournament
  have hr7 := (fact_1 hreg hcard hnS hr hxS hinj hadj hnoQ).2.2.1
  obtain ⟨⟨h2α, hαr⟩, hpref, _, z, hzA, hz_suff, hz_pref⟩ :=
    sectionFourAlpha_spec hreg hcard hnS hr hxS hinj hadj hnoQ
  by_cases h0_chord : ∃ b, sectionFourAlpha T S x r + 2 ≤ b ∧ b ≤ r - 1 ∧ T.Adj (x 0) (x b)
  · obtain ⟨b, hb1, hb2, hx0b⟩ := h0_chord
    obtain ⟨p, hp1, hp2, hxpr⟩ := hCaseII
    have hle3 := lemma_3_3 hT hinj hadj ⟨h2α, hαr⟩ (mem_pathComplement.mp hzA).2
      hz_suff hz_pref (not_exists_subset_path_of_no_extend hxS hnoQ hzA)
      (s := p) (t := r) ⟨hp1, by omega⟩ ⟨hαr, le_rfl⟩ hxpr
    by_cases hp_ge2 : 2 ≤ p
    · exact hle3.1 0 (by omega) b hb1 (by omega) hx0b
    · obtain rfl : p = 1 := by omega
      exact hle3.2 (by omega) b hb1 (by omega) hx0b
  · push Not at h0_chord
    let y : ℕ → V := fun i ↦ x (r - i)
    have hreg_rev : T.reverse.IsRegularTournament := isRegularTournament_reverse_iff.mpr hreg
    have hyS : ∀ i ≤ r, y i ∉ S := fun i _ ↦ hxS (r - i) (Nat.sub_le r i)
    have hrev := reverse_path_props hinj hadj
    have hnoQ_rev := no_extend_reverse hxS hnoQ
    obtain ⟨⟨_, hβr⟩, hpref_rev, _⟩ :=
      sectionFourAlpha_spec hreg_rev hcard hnS hr hyS hrev.1 hrev.2 hnoQ_rev
    have hzA_rev : z ∈ pathComplement S y r := by rwa [pathComplement_reverse_index]
    have hα_lt_rβ : sectionFourAlpha T S x r + 1 ≤ r - sectionFourAlpha T.reverse S y r := by
      have hz_rev := hpref_rev (sectionFourAlpha T.reverse S y r) le_rfl z hzA_rev
      have hxrβ_z : T.Adj (x (r - sectionFourAlpha T.reverse S y r)) z := by
        simpa [y, reverse_adj] using hz_rev
      by_contra hlt
      exact hT.isOriented.not_adj_symm hxrβ_z (hpref _ (by omega) z hzA)
    have hCaseI_rev :
        ∀ j, 1 ≤ j → j ≤ sectionFourAlpha T.reverse S y r - 1 → T.reverse.Adj (y r) (y j) :=
      fun j hj1 hj2 ↦ by
        have hnot := h0_chord (r - j) (by omega) (by omega)
        have hadj_T := adj_path_of_not_adj hT hinj (by omega) (Nat.zero_le r) (by omega) hnot
        simpa [y, reverse_adj] using hadj_T
    exact case_one_contradiction hreg_rev hcard hnS hr hyS hrev.1 hrev.2 hnoQ_rev hCaseI_rev

/-- One-step path extension in `T - S` for a regular tournament `T` of order `2 * n + 1` under
either `(5 ≤ n ∧ 2 * #S + 2 ≤ n)` or `(n = 4 ∧ S = ∅)`: every `(x, y)`-path of length `r` with
`3 ≤ r` and `r + 1 ≤ 2 * n - #S` extends to an `(x, y)`-path of length `r + 1` in `T - S`. -/
theorem regular_compl_path_extend [Fintype V] {T : Digraph V}
    (hreg : T.IsRegularTournament) {n : ℕ} (hcard : Fintype.card V = 2 * n + 1)
    {S : Finset V} (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅))
    {x y : V} (hxS : x ∉ S) (hyS : y ∉ S)
    {r : ℕ} (hr_lo : 3 ≤ r) (hr_hi : r + 1 ≤ 2 * n - #S)
    (hpath : (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength ⟨x, hxS⟩ ⟨y, hyS⟩ r) :
    (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength ⟨x, hxS⟩ ⟨y, hyS⟩ (r + 1) := by
  by_contra hnoQ
  obtain ⟨P, hP0, hPr, hPS, hPinj, hPadj⟩ :=
    (hasDirectedPathOfLength_induce_compl_iff hxS hyS).mp hpath
  have hnoQ' : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨P 0, hPS 0 (Nat.zero_le _)⟩ ⟨P r, hPS r le_rfl⟩ (r + 1) := by
    rwa [show (⟨P 0, hPS 0 (Nat.zero_le _)⟩ : {w : V // w ∈ (S : Set V)ᶜ}) = ⟨x, hxS⟩ from
          Subtype.ext hP0,
        show (⟨P r, hPS r le_rfl⟩ : {w : V // w ∈ (S : Set V)ᶜ}) = ⟨y, hyS⟩ from
          Subtype.ext hPr]
  by_cases hCaseI : ∀ i, 1 ≤ i → i ≤ sectionFourAlpha T S P r - 1 → T.Adj (P r) (P i)
  · exact case_one_contradiction hreg hcard hnS ⟨hr_lo, hr_hi⟩ hPS hPinj hPadj hnoQ' hCaseI
  · push Not at hCaseI
    obtain ⟨p, hp1, hp2, hnot⟩ := hCaseI
    have hα := sectionFourAlpha_le_sub_three T S P r
    have hxpr := adj_path_of_not_adj hreg.isTournament hPinj (by omega) le_rfl (by omega) hnot
    exact case_two_contradiction hreg hcard hnS ⟨hr_lo, hr_hi⟩ hPS hPinj hPadj hnoQ'
      ⟨p, hp1, hp2, hxpr⟩

/-- In any regular tournament `T` of order `2 * n + 1 ≥ 11` (`5 ≤ n`), if `S ⊆ V` satisfies
`2 * #S + 2 ≤ n` and `x, y` in `V \ S` are connected by an `(x, y)`-path of length `r` in `T - S`
with `3 ≤ r` and `r + 1 ≤ 2 * n - #S`, then `T - S` also contains an `(x, y)`-path of length
`r + 1` (`x ≠ y` holds automatically from `3 ≤ r` and `hpath`). -/
theorem theorem_1_5 [Fintype V] {T : Digraph V} (hreg : T.IsRegularTournament) {n : ℕ}
    (hcard : Fintype.card V = 2 * n + 1) (hn : 5 ≤ n) {S : Finset V} (hS : 2 * #S + 2 ≤ n)
    {x y : V} (hxS : x ∉ S) (hyS : y ∉ S) {r : ℕ} (hr_lo : 3 ≤ r)
    (hr_hi : r + 1 ≤ 2 * n - #S)
    (hpath : (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength ⟨x, hxS⟩ ⟨y, hyS⟩ r) :
    (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength ⟨x, hxS⟩ ⟨y, hyS⟩ (r + 1) :=
  regular_compl_path_extend hreg hcard (.inl ⟨hn, hS⟩) hxS hyS hr_lo hr_hi hpath

end MainContradictionAndExtension

end Papers.arxiv_2112_08807
