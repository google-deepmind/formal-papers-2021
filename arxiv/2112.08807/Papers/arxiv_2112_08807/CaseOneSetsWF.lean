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

public import Papers.arxiv_2112_08807.CaseOneSetsBM

/-!
# Section 4 Prefix-Dominance Regime: Sets `W` and `F` (Claims 10–13)

This module formalizes the second part of Case I of Section 4 (L661–769 of
`main.tex`) of Darbinyan and Gutin (`arXiv:2112.08807v1`) under
standard Lean axioms. Under the Section 4 path-non-extension setup and the Case I dominance
hypothesis `x r → {x 1, ..., x (α - 1)}` (`hCaseI`), we establish:

1. **Suffix half-chord set `W = sectionFourW T S x r` and offset `s = sectionFourS T S x r`**
   (`sectionFourW`, `dominates_of_mem_sectionFourW`, `dominates_prefix_of_caseI`, `sectionFourS`,
   `sectionFourS_spec`, `sectionFourW_nonempty`, `claim_10` — `main.tex` L661–682):
   `W → {x 0, ..., x (α - 1)}`, `{x r} ∪ A ∪ W → {x 1, ..., x (α - 1)}` (eq. (13)),
   minimality of `α + s` among indices in `[α, r - 2]` dominating `x r`, and
   `n - #S - 2 + (n - #A - α - s + 1) / 2 ≤ #W`.
2. **Exclusion of `x α → x r`** (`claim_11` — `main.tex` Claim 11, L684–715):
   `¬ T.Adj (x α) (x r)` and `1 ≤ s`. In Case 11.2 (`T^1` non-regular), where the paper invokes an
   unjustified one-sided upper-semidegree criterion for almost-regularity, we give a self-contained
   proof via tournament total-indegree deficit counting on `T^1` combined with Proposition 1(1).
3. **Intermediate bridge set `F = sectionFourF T S x r`** (`sectionFourF`, `claim_12`, `claim_13`
   — `main.tex` Claims 12–13, L717–769): `(s + 1) / 2 ≤ #F` (hence `1 ≤ #F`) and
   `(inNeighborFinset T (x (α + s + 1)) A).Nonempty`.

## Main declarations

- `Papers.arxiv_2112_08807.sectionFourW`, `Papers.arxiv_2112_08807.mem_sectionFourW_iff`,
  `Papers.arxiv_2112_08807.x_mem_sectionFourW_iff`,
  `Papers.arxiv_2112_08807.dominates_of_mem_sectionFourW`,
  `Papers.arxiv_2112_08807.dominates_prefix_of_caseI`
- `Papers.arxiv_2112_08807.sectionFourS`, `Papers.arxiv_2112_08807.sectionFourS_spec`,
  `Papers.arxiv_2112_08807.sectionFourW_nonempty`, `Papers.arxiv_2112_08807.claim_10`,
  `Papers.arxiv_2112_08807.claim_11`
- `Papers.arxiv_2112_08807.sectionFourF`, `Papers.arxiv_2112_08807.mem_sectionFourF_iff`,
  `Papers.arxiv_2112_08807.x_mem_sectionFourF_iff`, `Papers.arxiv_2112_08807.claim_12`,
  `Papers.arxiv_2112_08807.claim_13`

## Source correspondence & errata

- `main.tex` (Section 4, Case I, L661–769). On L701–702 (Case 11.2
  of Claim 11), the paper infers that `T^1` is almost regular from the one-sided upper bound
  `d^-(x_i, V(T^1)) < α / 2` via Lemma 3.1(v), which does not hold in general for even-order
  tournaments; `claim_11` proves `¬ T.Adj (x α) (x r)` directly using indegree-deficit counting on
  `T^1` and Proposition 1(1). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2112_08807

open Digraph Finset Function

/-! ### Section 1: Internal Degree, Disjointness, and Tournament Sum Helpers -/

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

private lemma sum_inNeighborFinset_eq_sum_outNeighborFinset {D : Digraph V} (U : Finset V) :
    ∑ v ∈ U, #(inNeighborFinset D v U) = ∑ u ∈ U, #(outNeighborFinset D u U) := by
  classical
  have hin : ∀ v, inNeighborFinset D v U = U.filter fun u ↦ D.Adj u v := fun v ↦ by ext u; simp
  have hout : ∀ u, outNeighborFinset D u U = U.filter fun v ↦ D.Adj u v := fun u ↦ by ext v; simp
  simp only [hin, hout, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

private lemma two_mul_sum_card_inNeighborFinset {D : Digraph V} (hT : D.IsTournament)
    (U : Finset V) :
    2 * ∑ u ∈ U, #(inNeighborFinset D u U) = #U * (#U - 1) := by
  classical
  have hsum : ∑ u ∈ U, (#(outNeighborFinset D u U) + #(inNeighborFinset D u U)) =
      #U * (#U - 1) := by
    calc ∑ u ∈ U, (#(outNeighborFinset D u U) + #(inNeighborFinset D u U))
        = ∑ _u ∈ U, (#U - 1) := Finset.sum_congr rfl fun u hu ↦ by
          rw [card_outNeighborFinset_add_card_inNeighborFinset hT u U,
            Finset.card_erase_of_mem hu]
      _ = #U * (#U - 1) := by simp
  rw [Finset.sum_add_distrib, ← sum_inNeighborFinset_eq_sum_outNeighborFinset] at hsum
  omega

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

end Helpers

/-! ### Section 2: Suffix Set `W`, Minimal Offset `s`, and Claims 10–11 (`main.tex` L661–715) -/

section SetWAndClaimsTenEleven
variable {V : Type*}

/-- Suffix half-chord subset `W = {x i | α + 1 ≤ i ≤ r - 1 ∧ ∃ j ∈ [α, i - 1], x j → x r ∧
i - j ≤ (r - j) / 2}` of path vertices covered by forward chords into `x r`. -/
noncomputable def sectionFourW [Fintype V] (T : Digraph V) (S : Finset V) (x : ℕ → V)
    (r : ℕ) : Finset V :=
  @Finset.image ℕ V (Classical.decEq V) x
    (@Finset.filter ℕ
      (fun i ↦ ∃ j ∈ Finset.Icc (sectionFourAlpha T S x r) (i - 1),
        T.Adj (x j) (x r) ∧ i - j ≤ (r - j) / 2)
      (Classical.decPred _) (Finset.Icc (sectionFourAlpha T S x r + 1) (r - 1)))

/-- Definitional unfolding of `sectionFourW`. -/
lemma sectionFourW_def [Fintype V] (T : Digraph V) (S : Finset V) (x : ℕ → V) (r : ℕ) :
    sectionFourW T S x r =
      @Finset.image ℕ V (Classical.decEq V) x
        (@Finset.filter ℕ
          (fun i ↦ ∃ j ∈ Finset.Icc (sectionFourAlpha T S x r) (i - 1),
            T.Adj (x j) (x r) ∧ i - j ≤ (r - j) / 2)
          (Classical.decPred _) (Finset.Icc (sectionFourAlpha T S x r + 1) (r - 1))) := by rfl

/-- Membership characterization for `sectionFourW T S x r`. -/
@[simp] theorem mem_sectionFourW_iff [Fintype V] {T : Digraph V} {S : Finset V} {x : ℕ → V}
    {r : ℕ} {v : V} :
    v ∈ sectionFourW T S x r ↔
      ∃ i, (sectionFourAlpha T S x r + 1 ≤ i ∧ i ≤ r - 1) ∧
        (∃ j, (sectionFourAlpha T S x r ≤ j ∧ j ≤ i - 1) ∧
          T.Adj (x j) (x r) ∧ i - j ≤ (r - j) / 2) ∧ x i = v := by
  rw [sectionFourW_def]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨by rintro ⟨i, ⟨hi, j, hj, h1, h2⟩, rfl⟩; exact ⟨i, hi, ⟨j, hj, h1, h2⟩, rfl⟩,
    by rintro ⟨i, hi, ⟨j, hj, h1, h2⟩, rfl⟩; exact ⟨i, ⟨hi, j, hj, h1, h2⟩, rfl⟩⟩

/-- Index-level membership characterization for `x i ∈ sectionFourW T S x r` when `x` is
injective on `[0, r]` and `i ≤ r`. -/
theorem x_mem_sectionFourW_iff [Fintype V] {T : Digraph V} {S : Finset V} {x : ℕ → V}
    {r i : ℕ} (hinj : Set.InjOn x (Set.Icc 0 r)) (hi : i ≤ r) :
    x i ∈ sectionFourW T S x r ↔
      (sectionFourAlpha T S x r + 1 ≤ i ∧ i ≤ r - 1) ∧
        ∃ j, (sectionFourAlpha T S x r ≤ j ∧ j ≤ i - 1) ∧
          T.Adj (x j) (x r) ∧ i - j ≤ (r - j) / 2 := by
  rw [mem_sectionFourW_iff]
  refine ⟨fun ⟨i', hi', hj, heq⟩ ↦ ?_, fun ⟨hi_bd, hj⟩ ↦ ⟨i, hi_bd, hj, rfl⟩⟩
  obtain rfl : i' = i := hinj ⟨Nat.zero_le i', hi'.2.trans (Nat.sub_le r 1)⟩ ⟨Nat.zero_le i, hi⟩ heq
  exact ⟨hi', hj⟩

/-- `sectionFourW T S x r` is contained in `(Finset.Icc (α + 1) (r - 1)).image x`. -/
theorem sectionFourW_subset_image_Icc [Fintype V] [DecidableEq V] (T : Digraph V) (S : Finset V)
    (x : ℕ → V) (r : ℕ) :
    sectionFourW T S x r ⊆ (Finset.Icc (sectionFourAlpha T S x r + 1) (r - 1)).image x :=
  fun _ hv ↦ by
    obtain ⟨i, hi, _, rfl⟩ := mem_sectionFourW_iff.mp hv
    exact Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr hi, rfl⟩

/-- Every vertex in `sectionFourW T S x r` dominates `{x 0, ..., x (α - 1)}`. -/
theorem dominates_of_mem_sectionFourW [Fintype V] {T : Digraph V} (hreg : T.IsRegularTournament)
    {S : Finset V} {x : ℕ → V} {r n : ℕ} (hcard : Fintype.card V = 2 * n + 1)
    (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅)) (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S)
    (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1)) :
    ∀ w ∈ sectionFourW T S x r, ∀ k < sectionFourAlpha T S x r,
      ¬ T.Adj (x k) w ∧ T.Adj w (x k) := by
  have hT := hreg.isTournament
  obtain ⟨⟨h2α, hαr⟩, _, _, z, hzA, hz_suff, hz_pref⟩ :=
    sectionFourAlpha_spec hreg hcard hnS hr hxS hinj hadj hnoQ
  intro w hw k hkα
  obtain ⟨i, ⟨hi1, hi2⟩, ⟨j, ⟨hj1, hj2⟩, hjr, hij_half⟩, rfl⟩ := mem_sectionFourW_iff.mp hw
  have hnot := lemma_3_4 hT hinj hadj (mem_pathComplement.mp hzA).2 hz_suff hz_pref
    (not_exists_subset_path_of_no_extend hxS hnoQ hzA)
    hj1 (by omega) le_rfl hjr k hkα i (by omega) (by omega)
  exact ⟨hnot, adj_path_of_not_adj hT hinj (by omega) (by omega) (by omega) hnot⟩

/-- Combined dominance of `{x 1, ..., x (α - 1)}` by `x r`, `pathComplement S x r`, and
`sectionFourW T S x r` when `x r` dominates `{x 1, ..., x (α - 1)}`. -/
theorem dominates_prefix_of_caseI [Fintype V] [DecidableEq V] {T : Digraph V}
    (hreg : T.IsRegularTournament) {S : Finset V} {x : ℕ → V} {r n : ℕ}
    (hcard : Fintype.card V = 2 * n + 1) (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅))
    (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S) (hxS : ∀ i ≤ r, x i ∉ S)
    (hinj : Set.InjOn x (Set.Icc 0 r)) (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1))
    (hCaseI : ∀ i, 1 ≤ i → i ≤ sectionFourAlpha T S x r - 1 → T.Adj (x r) (x i)) :
    ∀ w ∈ insert (x r) (pathComplement S x r ∪ sectionFourW T S x r),
      ∀ i, 1 ≤ i → i ≤ sectionFourAlpha T S x r - 1 → T.Adj w (x i) := by
  obtain ⟨⟨h2α, _⟩, hpref, _⟩ := sectionFourAlpha_spec hreg hcard hnS hr hxS hinj hadj hnoQ
  have hW := dominates_of_mem_sectionFourW hreg hcard hnS hr hxS hinj hadj hnoQ
  intro w hw i hi1 hi2
  rcases Finset.mem_insert.mp hw with rfl | hw'
  · exact hCaseI i hi1 hi2
  · rcases Finset.mem_union.mp hw' with hwA | hwW
    · exact hpref i (by omega) w hwA
    · exact (hW w hwW i (by omega)).2

/-- Minimal non-negative offset `s` such that `α + s ∈ [α, r - 2]` satisfies
`T.Adj (x (α + s)) (x r)` (defaulting to `0` if the filter is empty). -/
noncomputable def sectionFourS [Fintype V] (T : Digraph V) (S : Finset V) (x : ℕ → V)
    (r : ℕ) : ℕ :=
  let J := @Finset.filter ℕ (fun j ↦ T.Adj (x j) (x r)) (Classical.decPred _)
    (Finset.Icc (sectionFourAlpha T S x r) (r - 2))
  if h : J.Nonempty then J.min' h - sectionFourAlpha T S x r else 0

/-- Definitional unfolding of `sectionFourS`. -/
lemma sectionFourS_def [Fintype V] (T : Digraph V) (S : Finset V) (x : ℕ → V) (r : ℕ) :
    sectionFourS T S x r =
      let J := @Finset.filter ℕ (fun j ↦ T.Adj (x j) (x r)) (Classical.decPred _)
        (Finset.Icc (sectionFourAlpha T S x r) (r - 2))
      if h : J.Nonempty then J.min' h - sectionFourAlpha T S x r else 0 := by rfl

/-- Specification of `s = sectionFourS T S x r` when `x r` dominates `{x 1, ..., x (α - 1)}`:
`α + s ≤ r - 2`, `T.Adj (x (α + s)) (x r)`, every `j ∈ [α, α + s - 1]` satisfies
`¬ T.Adj (x j) (x r)` and `T.Adj (x r) (x j)`, and `#A + α + s ≤ n + 1`. -/
theorem sectionFourS_spec [Fintype V] {T : Digraph V} (hreg : T.IsRegularTournament)
    {S : Finset V} {x : ℕ → V} {r n : ℕ} (hcard : Fintype.card V = 2 * n + 1)
    (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅)) (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S)
    (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1))
    (hCaseI : ∀ i, 1 ≤ i → i ≤ sectionFourAlpha T S x r - 1 → T.Adj (x r) (x i)) :
    sectionFourAlpha T S x r + sectionFourS T S x r ≤ r - 2 ∧
      T.Adj (x (sectionFourAlpha T S x r + sectionFourS T S x r)) (x r) ∧
      (∀ j, sectionFourAlpha T S x r ≤ j →
        j < sectionFourAlpha T S x r + sectionFourS T S x r →
        ¬ T.Adj (x j) (x r) ∧ T.Adj (x r) (x j)) ∧
      #(pathComplement S x r) + sectionFourAlpha T S x r + sectionFourS T S x r ≤ n + 1 := by
  classical
  have hT := hreg.isTournament
  obtain ⟨_, hnS4, _⟩ := hnS_bounds hnS
  have hcA := card_pathComplement hcard hxS hinj
  let J := (Finset.Icc (sectionFourAlpha T S x r) (r - 2)).filter fun j ↦ T.Adj (x j) (x r)
  obtain ⟨hJ_bd, hJ2⟩ := card_filter_in_xr_caseI hreg hcard hnS hr hxS hinj hadj hnoQ hCaseI
  change n - #S - 2 ≤ #J at hJ_bd
  change 2 ≤ #J at hJ2
  have hJ_ne : J.Nonempty := Finset.card_pos.mp (by omega)
  have hs_eq : sectionFourS T S x r = J.min' hJ_ne - sectionFourAlpha T S x r := by
    have hJ_def : @Finset.filter ℕ (fun j ↦ T.Adj (x j) (x r)) (Classical.decPred _)
        (Finset.Icc (sectionFourAlpha T S x r) (r - 2)) = J := by congr
    rw [sectionFourS_def]; simp only [hJ_def, hJ_ne, ↓reduceDIte]
  obtain ⟨hmIcc, hmr⟩ := Finset.mem_filter.mp (Finset.min'_mem J hJ_ne)
  obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hmIcc
  have hαs : sectionFourAlpha T S x r + sectionFourS T S x r = J.min' hJ_ne := by omega
  have hmin : ∀ j, sectionFourAlpha T S x r ≤ j →
      j < sectionFourAlpha T S x r + sectionFourS T S x r →
      ¬ T.Adj (x j) (x r) ∧ T.Adj (x r) (x j) := fun j hj1 hj2 ↦ by
    have hnot : ¬ T.Adj (x j) (x r) := fun hjr ↦ by
      have hjJ : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, by omega⟩, hjr⟩
      have := Finset.min'_le J j hjJ; omega
    exact ⟨hnot, adj_path_of_not_adj hT hinj le_rfl (by omega) (by omega) hnot⟩
  have hJ_sub : J ⊆ Finset.Icc (sectionFourAlpha T S x r + sectionFourS T S x r) (r - 2) :=
    fun j hj ↦ Finset.mem_Icc.mpr
      ⟨hαs ▸ Finset.min'_le J j hj, (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).2⟩
  have hcJ := Finset.card_le_card hJ_sub
  rw [Nat.card_Icc] at hcJ
  exact ⟨by omega, hαs.symm ▸ hmr, hmin, by omega⟩

/-- Every element of `sectionFourW T S x r` has index at least `α + s + 1`, so `sectionFourW` lies
in `(Finset.Icc (α + s + 1) (r - 1)).image x`. -/
theorem sectionFourW_subset_image_Icc_of_caseI [Fintype V] [DecidableEq V] {T : Digraph V}
    (hreg : T.IsRegularTournament) {S : Finset V} {x : ℕ → V} {r n : ℕ}
    (hcard : Fintype.card V = 2 * n + 1) (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅))
    (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S) (hxS : ∀ i ≤ r, x i ∉ S)
    (hinj : Set.InjOn x (Set.Icc 0 r)) (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1))
    (hCaseI : ∀ i, 1 ≤ i → i ≤ sectionFourAlpha T S x r - 1 → T.Adj (x r) (x i)) :
    sectionFourW T S x r ⊆
      (Finset.Icc (sectionFourAlpha T S x r + sectionFourS T S x r + 1) (r - 1)).image x := by
  obtain ⟨_, _, hmin, _⟩ := sectionFourS_spec hreg hcard hnS hr hxS hinj hadj hnoQ hCaseI
  intro v hv
  obtain ⟨i, ⟨hi1, hi2⟩, ⟨j, ⟨hj1, hj2⟩, hjr, _⟩, rfl⟩ := mem_sectionFourW_iff.mp hv
  have hj_ge : sectionFourAlpha T S x r + sectionFourS T S x r ≤ j := by
    by_contra hlt; exact (hmin j hj1 (by omega)).1 hjr
  exact Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨by omega, hi2⟩, rfl⟩

/-- When `x r` dominates `{x 1, ..., x (α - 1)}`, `x (α + s + 1) ∈ sectionFourW T S x r`, hence
`sectionFourW T S x r` is nonempty. -/
theorem sectionFourW_nonempty [Fintype V] {T : Digraph V} (hreg : T.IsRegularTournament)
    {S : Finset V} {x : ℕ → V} {r n : ℕ} (hcard : Fintype.card V = 2 * n + 1)
    (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅)) (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S)
    (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1))
    (hCaseI : ∀ i, 1 ≤ i → i ≤ sectionFourAlpha T S x r - 1 → T.Adj (x r) (x i)) :
    x (sectionFourAlpha T S x r + sectionFourS T S x r + 1) ∈ sectionFourW T S x r ∧
      (sectionFourW T S x r).Nonempty := by
  obtain ⟨hαs_le, hαs_adj, _⟩ := sectionFourS_spec hreg hcard hnS hr hxS hinj hadj hnoQ hCaseI
  have hmem : x (sectionFourAlpha T S x r + sectionFourS T S x r + 1) ∈ sectionFourW T S x r :=
    mem_sectionFourW_iff.mpr ⟨sectionFourAlpha T S x r + sectionFourS T S x r + 1,
      ⟨by omega, by omega⟩, ⟨sectionFourAlpha T S x r + sectionFourS T S x r,
        ⟨by omega, by omega⟩, hαs_adj, by omega⟩, rfl⟩
  exact ⟨hmem, ⟨_, hmem⟩⟩

/-- Lower bound `n - #S - 2 + (n - #A - α - s + 1) / 2 ≤ #(sectionFourW T S x r)` when `x r`
dominates `{x 1, ..., x (α - 1)}`. -/
theorem claim_10 [Fintype V] {T : Digraph V} (hreg : T.IsRegularTournament)
    {S : Finset V} {x : ℕ → V} {r n : ℕ} (hcard : Fintype.card V = 2 * n + 1)
    (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅)) (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S)
    (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1))
    (hCaseI : ∀ i, 1 ≤ i → i ≤ sectionFourAlpha T S x r - 1 → T.Adj (x r) (x i)) :
    n - #S - 2 +
      (n - #(pathComplement S x r) - sectionFourAlpha T S x r - sectionFourS T S x r + 1) / 2 ≤
      #(sectionFourW T S x r) := by
  classical
  obtain ⟨_, hnS4, _⟩ := hnS_bounds hnS
  have hcA := card_pathComplement hcard hxS hinj
  have hr7 := (fact_1 hreg hcard hnS hr hxS hinj hadj hnoQ).2.2.1
  obtain ⟨hαs_le, hαs_adj, hmin, hsum_le⟩ :=
    sectionFourS_spec hreg hcard hnS hr hxS hinj hadj hnoQ hCaseI
  let α := sectionFourAlpha T S x r
  let s := sectionFourS T S x r
  let W_idx := (Finset.Icc (α + 1) (r - 1)).filter fun i ↦ x i ∈ sectionFourW T S x r
  have hW_card : #(sectionFourW T S x r) = #W_idx := by
    symm; refine Finset.card_bij (fun i _ ↦ x i)
      (fun i hi ↦ (Finset.mem_filter.mp hi).2)
      (fun i₁ hi₁ i₂ hi₂ heq ↦ hinj
        ⟨Nat.zero_le _, (Finset.mem_Icc.mp (Finset.mem_filter.mp hi₁).1).2.trans (Nat.sub_le r 1)⟩
        ⟨Nat.zero_le _, (Finset.mem_Icc.mp (Finset.mem_filter.mp hi₂).1).2.trans (Nat.sub_le r 1)⟩
        heq)
      fun w hw ↦ by
        obtain ⟨i, hi, _, rfl⟩ := mem_sectionFourW_iff.mp hw
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hi, hw⟩, rfl⟩
  let Bad := (Finset.Icc (α + s + 1) r).filter fun k ↦ k ∉ W_idx
  have hr_Bad : r ∈ Bad := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, fun hrW ↦ by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hrW).1).2; omega⟩
  let L := Bad.min' ⟨r, hr_Bad⟩
  have hL_Bad : L ∈ Bad := Finset.min'_mem Bad ⟨r, hr_Bad⟩
  obtain ⟨hL_Icc, hL_notW⟩ := Finset.mem_filter.mp hL_Bad
  obtain ⟨hL1, hL2⟩ := Finset.mem_Icc.mp hL_Icc
  have hαs1_W : α + s + 1 ∈ W_idx := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      (sectionFourW_nonempty hreg hcard hnS hr hxS hinj hadj hnoQ hCaseI).1⟩
  have hL_ge2 : α + s + 2 ≤ L := by
    have hne : L ≠ α + s + 1 := fun h ↦ hL_notW (h ▸ hαs1_W); omega
  let C_lo := Finset.Icc (α + s + 1) (L - 1)
  have hClo_sub : C_lo ⊆ W_idx := fun k hk ↦ by
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    by_contra hk_notW
    have hk_Bad : k ∈ Bad := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, by omega⟩, hk_notW⟩
    have := Finset.min'_le Bad k hk_Bad; omega
  let J := (Finset.Icc (α + s) (r - 2)).filter fun j ↦ T.Adj (x j) (x r)
  have hJ_eq : J = (Finset.Icc α (r - 2)).filter fun j ↦ T.Adj (x j) (x r) := by
    ext j; simp only [J, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨⟨hj1, hj2⟩, hjr⟩ ↦ ⟨⟨by omega, hj2⟩, hjr⟩,
      fun ⟨⟨hj1, hj2⟩, hjr⟩ ↦ ⟨⟨?_, hj2⟩, hjr⟩⟩
    by_contra hlt; exact (hmin j hj1 (by omega)).1 hjr
  have hJ_bd : n - #S - 2 ≤ #J :=
    hJ_eq ▸ (card_filter_in_xr_caseI hreg hcard hnS hr hxS hinj hadj hnoQ hCaseI).1
  let J_lo := J.filter (· ≤ L - 1)
  let J_hi := J.filter (L ≤ ·)
  have hd_J : Disjoint J_lo J_hi := Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
    have := (Finset.mem_filter.mp hj1).2; have := (Finset.mem_filter.mp hj2).2; omega
  have hunion_J : J_lo ∪ J_hi = J := by
    ext j; simp only [J_lo, J_hi, Finset.mem_union, Finset.mem_filter]
    exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h,
      fun hj ↦ if h : j ≤ L - 1 then .inl ⟨hj, h⟩ else .inr ⟨hj, by omega⟩⟩
  have hJ_split : #J_lo + #J_hi = #J := by rw [← Finset.card_union_of_disjoint hd_J, hunion_J]
  have hαs_Jlo : α + s ∈ J_lo := Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hαs_le⟩, hαs_adj⟩, by omega⟩
  let m' := J_lo.max' ⟨α + s, hαs_Jlo⟩
  obtain ⟨hm'J, hm'_leL⟩ := Finset.mem_filter.mp (Finset.max'_mem J_lo ⟨α + s, hαs_Jlo⟩)
  obtain ⟨hm'Icc, hm'r⟩ := Finset.mem_filter.mp hm'J
  obtain ⟨hm'1, hm'2⟩ := Finset.mem_Icc.mp hm'Icc
  have hJlo_sub : J_lo ⊆ Finset.Icc (α + s) m' := fun j hj ↦ Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1).1,
      Finset.le_max' J_lo j hj⟩
  have hJlo_card : #J_lo ≤ m' + 1 - (α + s) := by
    have := Finset.card_le_card hJlo_sub; rwa [Nat.card_Icc] at this
  have hm'_half : m' + (r - m') / 2 ≤ L - 1 := by
    by_contra hgt
    have hL_W : L ∈ W_idx := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        (x_mem_sectionFourW_iff hinj hL2).mpr ⟨⟨by omega, by omega⟩,
          m', ⟨by omega, by omega⟩, hm'r, by omega⟩⟩
    exact hL_notW hL_W
  have hJhi_sub : J_hi.image (· + 1) ⊆ W_idx := fun k hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
    obtain ⟨hjJ, hjL⟩ := Finset.mem_filter.mp hj
    obtain ⟨hjIcc, hjr⟩ := Finset.mem_filter.mp hjJ
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hjIcc
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      (x_mem_sectionFourW_iff hinj (by omega)).mpr ⟨⟨by omega, by omega⟩,
        j, ⟨by omega, by omega⟩, hjr, by omega⟩⟩
  have hd_CJhi : Disjoint C_lo (J_hi.image (· + 1)) := Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
    have hk_le := (Finset.mem_Icc.mp hk1).2
    rcases Finset.mem_image.mp hk2 with ⟨j, hj, rfl⟩
    have hj_ge := (Finset.mem_filter.mp hj).2; omega
  have hJhi_shift : #(J_hi.image (· + 1)) = #J_hi :=
    Finset.card_image_of_injOn fun _ _ _ _ h ↦ Nat.succ.inj h
  have hW_low : #C_lo + #J_hi ≤ #W_idx := by
    have := Finset.card_le_card (Finset.union_subset hClo_sub hJhi_sub)
    rwa [Finset.card_union_of_disjoint hd_CJhi, hJhi_shift] at this
  have hClo_card : #C_lo = L - 1 + 1 - (α + s + 1) := Nat.card_Icc _ _
  rw [hW_card]
  change n - #S - 2 + (n - #(pathComplement S x r) - α - s + 1) / 2 ≤ #W_idx
  change #(pathComplement S x r) + α + s ≤ n + 1 at hsum_le
  omega

/-- Linearized consequence of `claim_10` free of integer division and truncated subtraction:
`3 * n ≤ 2 * #(sectionFourW T S x r) + #(pathComplement S x r) + α + s + 2 * #S + 4`. -/
theorem three_mul_le_two_mul_card_sectionFourW [Fintype V] {T : Digraph V}
    (hreg : T.IsRegularTournament) {S : Finset V} {x : ℕ → V} {r n : ℕ}
    (hcard : Fintype.card V = 2 * n + 1) (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅))
    (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S) (hxS : ∀ i ≤ r, x i ∉ S)
    (hinj : Set.InjOn x (Set.Icc 0 r)) (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1))
    (hCaseI : ∀ i, 1 ≤ i → i ≤ sectionFourAlpha T S x r - 1 → T.Adj (x r) (x i)) :
    3 * n ≤ 2 * #(sectionFourW T S x r) + #(pathComplement S x r) +
      sectionFourAlpha T S x r + sectionFourS T S x r + 2 * #S + 4 := by
  obtain ⟨_, hnS4, _⟩ := hnS_bounds hnS
  have hc10 := claim_10 hreg hcard hnS hr hxS hinj hadj hnoQ hCaseI
  have hsum := (sectionFourS_spec hreg hcard hnS hr hxS hinj hadj hnoQ hCaseI).2.2.2
  omega

/-- When `x r` dominates `{x 1, ..., x (α - 1)}`, `x α` does not dominate `x r`, equivalently
`1 ≤ sectionFourS T S x r`. -/
theorem claim_11 [Fintype V] {T : Digraph V} (hreg : T.IsRegularTournament)
    {S : Finset V} {x : ℕ → V} {r n : ℕ} (hcard : Fintype.card V = 2 * n + 1)
    (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅)) (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S)
    (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1))
    (hCaseI : ∀ i, 1 ≤ i → i ≤ sectionFourAlpha T S x r - 1 → T.Adj (x r) (x i)) :
    ¬ T.Adj (x (sectionFourAlpha T S x r)) (x r) ∧ 1 ≤ sectionFourS T S x r := by
  classical
  have hnot_αr : ¬ T.Adj (x (sectionFourAlpha T S x r)) (x r) := by
    intro hαr_adj
    have hT := hreg.isTournament
    obtain ⟨h2S, _, _⟩ := hnS_bounds hnS
    have hcA := card_pathComplement hcard hxS hinj
    have hf2 := fact_2 hreg hcard hnS hr hxS hinj hadj hnoQ
    have hprop1 := proposition_1 hreg hcard hnS hr hxS hinj hadj hnoQ
    have h3α := (three_le_alpha_of_caseI hreg hcard hnS hr hxS hinj hadj hnoQ hCaseI).1
    obtain ⟨⟨h2α, hαr⟩, _, _, z, hzA, hz_suff, hz_pref⟩ :=
      sectionFourAlpha_spec hreg hcard hnS hr hxS hinj hadj hnoQ
    have hA_pos : 1 ≤ #(pathComplement S x r) := Finset.card_pos.mpr ⟨z, hzA⟩
    obtain ⟨_, _, hmin, _⟩ := sectionFourS_spec hreg hcard hnS hr hxS hinj hadj hnoQ hCaseI
    have hs0 : sectionFourS T S x r = 0 := by
      by_contra hs_ne
      exact (hmin (sectionFourAlpha T S x r) le_rfl (by omega)).1 hαr_adj
    have h3n := three_mul_le_two_mul_card_sectionFourW hreg hcard hnS hr hxS hinj hadj hnoQ hCaseI
    rw [hs0] at h3n
    let T1_set : Finset V := (Finset.Icc 1 (sectionFourAlpha T S x r - 1)).image x
    let Ext : Finset V := insert (x r) (pathComplement S x r ∪ sectionFourW T S x r)
    have hT1_card : #T1_set = sectionFourAlpha T S x r - 1 :=
      (card_image_Icc_of_injOn 1 (sectionFourAlpha T S x r - 1) hinj (by omega)).trans (by omega)
    have hd_AW : Disjoint (pathComplement S x r) (sectionFourW T S x r) :=
      (disjoint_pathComplement_image_Icc S x r _ _ (by omega)).mono_right
        (sectionFourW_subset_image_Icc T S x r)
    have hxr_not_AW : x r ∉ pathComplement S x r ∪ sectionFourW T S x r := by
      rw [Finset.mem_union]; rintro (hA | hW)
      · exact (mem_pathComplement.mp hA).2 r le_rfl rfl
      · obtain ⟨i, ⟨_, hi2⟩, _, heq⟩ := mem_sectionFourW_iff.mp hW
        have := hinj ⟨Nat.zero_le i, by omega⟩ ⟨Nat.zero_le r, le_rfl⟩ heq; omega
    have hExt_card : #Ext = 1 + #(pathComplement S x r) + #(sectionFourW T S x r) := by
      change #(insert (x r) (pathComplement S x r ∪ sectionFourW T S x r)) = _
      rw [Finset.card_insert_of_notMem hxr_not_AW, Finset.card_union_of_disjoint hd_AW]; omega
    have hd_Ext_T1 : Disjoint Ext T1_set := by
      refine Finset.disjoint_insert_left.mpr ⟨fun h ↦ ?_, Finset.disjoint_union_left.mpr
        ⟨disjoint_pathComplement_image_Icc S x r 1 _ (by omega),
          (disjoint_image_Icc_of_lt hinj (by omega) (by omega)).symm.mono_left
            (sectionFourW_subset_image_Icc T S x r)⟩⟩
      rcases Finset.mem_image.mp h with ⟨i, hi, heq⟩
      have hi2 := (Finset.mem_Icc.mp hi).2
      have := hinj ⟨Nat.zero_le i, by omega⟩ ⟨Nat.zero_le r, le_rfl⟩ heq; omega
    have hdom_Ext := dominates_prefix_of_caseI hreg hcard hnS hr hxS hinj hadj hnoQ hCaseI
    have hdom_Ext_T1 : ∀ w ∈ Ext, ∀ u ∈ T1_set, T.Adj w u := fun w hw u hu ↦ by
      rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
      exact hdom_Ext w hw i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
    have hx0_not_Ext : x 0 ∉ Ext := by
      change x 0 ∉ insert (x r) (pathComplement S x r ∪ sectionFourW T S x r)
      rw [Finset.mem_insert, Finset.mem_union]; rintro (heq | hA | hW)
      · have := hinj ⟨le_rfl, Nat.zero_le r⟩ ⟨Nat.zero_le r, le_rfl⟩ heq; omega
      · exact (mem_pathComplement.mp hA).2 0 (Nat.zero_le r) rfl
      · obtain ⟨i, ⟨hi1, hi2⟩, _, heq⟩ := mem_sectionFourW_iff.mp hW
        have := hinj ⟨Nat.zero_le i, by omega⟩ ⟨le_rfl, Nat.zero_le r⟩ heq; omega
    have hx0_not_T1 : x 0 ∉ T1_set := fun h ↦ by
      rcases Finset.mem_image.mp h with ⟨i, hi, heq⟩
      obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
      have := hinj ⟨Nat.zero_le i, by omega⟩ ⟨le_rfl, Nat.zero_le r⟩ heq; omega
    have hx1_T1 : x 1 ∈ T1_set :=
      Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩
    by_cases hT1_reg : (T.induce (T1_set : Set V)).IsRegularTournament
    · -- Case 11.1: `T^1` is regular
      obtain ⟨_, hdeg_reg⟩ := regular_induce_finset_degree ⟨x 1, hx1_T1⟩ hT1_reg
      have hx1_deg := (hdeg_reg (x 1) hx1_T1).1
      have hin1 := add_inNeighbor_le_of_dominates hreg hcard (x 1) (insert (x 0) Ext) T1_set
        (Finset.disjoint_insert_left.mpr ⟨hx0_not_T1, hd_Ext_T1⟩)
        fun w hw ↦ (Finset.mem_insert.mp hw).elim (fun h ↦ h ▸ hadj 0 (by omega))
          (fun h ↦ hdom_Ext_T1 w h (x 1) hx1_T1)
      rw [Finset.card_insert_of_notMem hx0_not_Ext, hExt_card] at hin1
      rw [hT1_card] at hx1_deg; omega
    · -- Case 11.2: `T^1` is not regular (indegree-deficit counting on `T1_set`)
      have hin_u_bd : ∀ u ∈ T1_set, #Ext + #(inNeighborFinset T u T1_set) ≤ n := fun u hu ↦
        add_inNeighbor_le_of_dominates hreg hcard u Ext T1_set hd_Ext_T1
          fun w hw ↦ hdom_Ext_T1 w hw u hu
      have hin_two_le : ∀ u ∈ T1_set,
          2 * #(inNeighborFinset T u T1_set) ≤ sectionFourAlpha T S x r - 1 := fun u hu ↦ by
        have := hin_u_bd u hu; rw [hExt_card] at this; omega
      have hα1_even : (sectionFourAlpha T S x r - 1) % 2 = 0 := by
        by_contra hodd
        exact hT1_reg (regular_induce_finset_of_forall_two_mul_lt hT fun u hu ↦ by
          have := hin_two_le u hu; rw [hT1_card]; omega)
      let t := (sectionFourAlpha T S x r - 1) / 2
      have ht_eq : sectionFourAlpha T S x r = 2 * t + 1 := by omega
      have ht_pos : 1 ≤ t := by omega
      have hin_le_t : ∀ u ∈ T1_set, #(inNeighborFinset T u T1_set) ≤ t := fun u hu ↦ by
        have := hin_two_le u hu; omega
      have hα1_eq : sectionFourAlpha T S x r - 1 = 2 * t := by omega
      have hsum_in := two_mul_sum_card_inNeighborFinset hT T1_set
      rw [hT1_card, hα1_eq] at hsum_in
      let defFn : V → ℕ := fun u ↦ t - #(inNeighborFinset T u T1_set)
      have hsum_def : ∑ u ∈ T1_set, defFn u = t := by
        have hadd : ∑ u ∈ T1_set, (defFn u + #(inNeighborFinset T u T1_set)) = 2 * t * t := by
          calc ∑ u ∈ T1_set, (defFn u + #(inNeighborFinset T u T1_set))
              = ∑ _u ∈ T1_set, t :=
                Finset.sum_congr rfl fun u hu ↦ Nat.sub_add_cancel (hin_le_t u hu)
            _ = #T1_set * t := by simp
            _ = 2 * t * t := by rw [hT1_card, hα1_eq]
        have hmul : 2 * t * (2 * t - 1) + 2 * t = 2 * (2 * t * t) := by
          rcases t with _ | t'
          · omega
          · have hsub1 : 2 * (t' + 1) - 1 = 2 * t' + 1 := by omega
            rw [hsub1]; ring
        rw [Finset.sum_add_distrib] at hadd; omega
      let Ht := T1_set.filter fun u ↦ #(inNeighborFinset T u T1_set) = t
      have hsum_sdiff : ∑ u ∈ T1_set \ Ht, defFn u = t := by
        have hsp : ∑ u ∈ T1_set \ Ht, defFn u + ∑ u ∈ Ht, defFn u = ∑ u ∈ T1_set, defFn u := by
          rw [← Finset.sum_union Finset.sdiff_disjoint,
            Finset.sdiff_union_of_subset (Finset.filter_subset _ _)]
        have hz_Ht : ∑ u ∈ Ht, defFn u = 0 := Finset.sum_eq_zero fun u hu ↦ by
          have := (Finset.mem_filter.mp hu).2; dsimp [defFn]; omega
        omega
      have hdef_pos : ∀ u ∈ T1_set \ Ht, 1 ≤ defFn u := fun u hu ↦ by
        obtain ⟨huT, hnuH⟩ := Finset.mem_sdiff.mp hu
        have hne : #(inNeighborFinset T u T1_set) ≠ t := fun h ↦
          hnuH (Finset.mem_filter.mpr ⟨huT, h⟩)
        have := hin_le_t u huT; dsimp [defFn]; omega
      have hsdiff_card_le : #(T1_set \ Ht) ≤ t := by
        calc #(T1_set \ Ht) = ∑ _u ∈ T1_set \ Ht, 1 := by simp
          _ ≤ ∑ u ∈ T1_set \ Ht, defFn u := Finset.sum_le_sum hdef_pos
          _ = t := hsum_sdiff
      have hHt_add : #(T1_set \ Ht) + #Ht = 2 * t := by
        rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
          Finset.sdiff_union_of_subset (Finset.filter_subset _ _), hT1_card]; omega
      have ht_le_Ht : t ≤ #Ht := by omega
      obtain ⟨u₀, hu₀Ht⟩ := Finset.card_pos.mp (by omega : 0 < #Ht)
      have hu₀_in := hin_u_bd u₀ (Finset.mem_filter.mp hu₀Ht).1
      rw [(Finset.mem_filter.mp hu₀Ht).2, hExt_card] at hu₀_in
      have h2S_tight : 2 * #S + 2 = n := by omega
      have hA_eq1 : #(pathComplement S x r) = 1 := by omega
      have hW_eq : #(sectionFourW T S x r) = n - 2 - t := by omega
      have hHt_sat : ∀ u ∈ Ht,
          inNeighborFinset T u Finset.univ = Ext ∪ inNeighborFinset T u T1_set := fun u hu ↦ by
        obtain ⟨huT1, hut⟩ := Finset.mem_filter.mp hu
        have hsub : Ext ∪ inNeighborFinset T u T1_set ⊆ inNeighborFinset T u Finset.univ :=
          fun w hw ↦ mem_inNeighborFinset.mpr ⟨Finset.mem_univ w, (Finset.mem_union.mp hw).elim
            (fun hE ↦ hdom_Ext_T1 w hE u huT1) (fun hI ↦ (mem_inNeighborFinset.mp hI).2)⟩
        refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
        rw [card_inNeighborFinset_univ, (regular_degrees hreg hcard u).1,
          Finset.card_union_of_disjoint
            (hd_Ext_T1.mono_right (inNeighborFinset_subset T u T1_set)), hExt_card, hut]
        omega
      have hx1_not_Ht : x 1 ∉ Ht := fun hx1H ↦ by
        have hx0_in : x 0 ∈ inNeighborFinset T (x 1) Finset.univ :=
          mem_inNeighborFinset.mpr ⟨Finset.mem_univ _, hadj 0 (by omega)⟩
        rw [hHt_sat (x 1) hx1H, Finset.mem_union] at hx0_in
        exact hx0_in.elim hx0_not_Ext fun hI ↦ hx0_not_T1 (inNeighborFinset_subset _ _ _ hI)
      let U_out : Finset V :=
        (Finset.Icc (sectionFourAlpha T S x r + 1) (r - 1)).image x \ sectionFourW T S x r
      have hUout_add : #U_out + #(sectionFourW T S x r) = r - 1 - sectionFourAlpha T S x r := by
        rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
          Finset.sdiff_union_of_subset (sectionFourW_subset_image_Icc T S x r),
          card_image_Icc_of_injOn _ (r - 1) hinj (by omega)]
        omega
      obtain ⟨v₀, hv₀U⟩ := Finset.card_pos.mp (by omega : 0 < #U_out)
      obtain ⟨hv₀_img, hnv₀W⟩ := Finset.mem_sdiff.mp hv₀U
      rcases Finset.mem_image.mp hv₀_img with ⟨b, hbIcc, rfl⟩
      obtain ⟨hb1, hb2⟩ := Finset.mem_Icc.mp hbIcc
      have hb_ge2 : sectionFourAlpha T S x r + 2 ≤ b := by
        have hne : b ≠ sectionFourAlpha T S x r + 1 := fun h ↦ hnv₀W (h ▸
          (x_mem_sectionFourW_iff hinj (by omega)).mpr ⟨⟨le_rfl, by omega⟩,
            sectionFourAlpha T S x r, ⟨le_rfl, by omega⟩, hαr_adj, by omega⟩)
        omega
      have hxb_not_Ext : x b ∉ Ext := by
        change x b ∉ insert (x r) (pathComplement S x r ∪ sectionFourW T S x r)
        rw [Finset.mem_insert, Finset.mem_union]; rintro (heq | hA | hW)
        · have := hinj ⟨Nat.zero_le b, by omega⟩ ⟨Nat.zero_le r, le_rfl⟩ heq; omega
        · exact (mem_pathComplement.mp hA).2 b (by omega) rfl
        · exact hnv₀W hW
      have hxb_not_T1 : x b ∉ T1_set := fun h ↦ by
        rcases Finset.mem_image.mp h with ⟨i, hi, heq⟩
        have hi2 := (Finset.mem_Icc.mp hi).2
        have := hinj ⟨Nat.zero_le i, by omega⟩ ⟨Nat.zero_le b, by omega⟩ heq; omega
      have hHt_dom_b : ∀ u ∈ Ht, T.Adj u (x b) := fun u hu ↦ by
        have hnu : x b ∉ inNeighborFinset T u Finset.univ := by
          rw [hHt_sat u hu, Finset.mem_union]
          rintro (hE | hI)
          · exact hxb_not_Ext hE
          · exact hxb_not_T1 (inNeighborFinset_subset _ _ _ hI)
        have hnot_adj : ¬ T.Adj (x b) u := fun h ↦
          hnu (mem_inNeighborFinset.mpr ⟨Finset.mem_univ _, h⟩)
        exact (hT.adj_iff_not_adj fun h : u = x b ↦
          hxb_not_T1 (h ▸ (Finset.mem_filter.mp hu).1)).mpr hnot_adj
      let I_Ht := (Finset.Icc 1 (sectionFourAlpha T S x r - 1)).filter fun j ↦ x j ∈ Ht
      have hIHt_card : #I_Ht = #Ht := by
        refine Finset.card_bij (fun j _ ↦ x j) (fun j hj ↦ (Finset.mem_filter.mp hj).2)
          (fun j₁ hj₁ j₂ hj₂ heq ↦ hinj
            ⟨Nat.zero_le _, by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj₁).1).2; omega⟩
            ⟨Nat.zero_le _, by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj₂).1).2; omega⟩
            heq)
          fun u hu ↦ by
            rcases Finset.mem_image.mp (Finset.mem_filter.mp hu).1 with ⟨j, hj, rfl⟩
            exact ⟨j, Finset.mem_filter.mpr ⟨hj, hu⟩, rfl⟩
      have hshift_in_x1 : (I_Ht.erase (sectionFourAlpha T S x r - 1)).image (fun j ↦ x (j + 1)) ⊆
          inNeighborFinset T (x 1) T1_set := fun w hw ↦ by
        rcases Finset.mem_image.mp hw with ⟨j, hj_er, rfl⟩
        obtain ⟨hj_ne, hjIHt⟩ := Finset.mem_erase.mp hj_er
        obtain ⟨hjIcc, hxjHt⟩ := Finset.mem_filter.mp hjIHt
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hjIcc
        have hj_ne1 : j ≠ 1 := fun h ↦ hx1_not_Ht (h ▸ hxjHt)
        have hxjB : x j ∈ sectionFourB T S x r :=
          (x_mem_sectionFourB_iff hinj (by omega)).mpr
            ⟨⟨hj1, hj2⟩, b, hb_ge2, by omega, hHt_dom_b (x j) hxjHt⟩
        exact mem_inNeighborFinset.mpr
          ⟨Finset.mem_image.mpr ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩,
            (hprop1.1 j hj1 hj2 hxjB 1 (by omega)).2⟩
      have hshift_card :
          #((I_Ht.erase (sectionFourAlpha T S x r - 1)).image (fun j ↦ x (j + 1))) =
            #(I_Ht.erase (sectionFourAlpha T S x r - 1)) :=
        Finset.card_image_of_injOn fun j₁ hj₁ j₂ hj₂ heq ↦ by
          have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hj₁).2).1).2
          have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hj₂).2).1).2
          have := hinj ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ heq; omega
      have hin_x1_ge : #(I_Ht.erase (sectionFourAlpha T S x r - 1)) ≤
          #(inNeighborFinset T (x 1) T1_set) :=
        hshift_card ▸ Finset.card_le_card hshift_in_x1
      have her_ge : #Ht - 1 ≤ #(I_Ht.erase (sectionFourAlpha T S x r - 1)) := by
        have := Finset.card_erase_le (s := I_Ht) (a := sectionFourAlpha T S x r - 1)
        by_cases hmem : sectionFourAlpha T S x r - 1 ∈ I_Ht
        · rw [Finset.card_erase_of_mem hmem, hIHt_card]
        · rw [Finset.erase_eq_of_notMem hmem, hIHt_card]; omega
      have hx1_sdiff : x 1 ∈ T1_set \ Ht := Finset.mem_sdiff.mpr ⟨hx1_T1, hx1_not_Ht⟩
      have hpeel_x1 : defFn (x 1) + #((T1_set \ Ht).erase (x 1)) ≤ t := by
        have h1 := Finset.add_sum_erase (T1_set \ Ht) defFn hx1_sdiff
        have h2 : #((T1_set \ Ht).erase (x 1)) ≤ ∑ u ∈ (T1_set \ Ht).erase (x 1), defFn u := by
          calc #((T1_set \ Ht).erase (x 1)) = ∑ _u ∈ (T1_set \ Ht).erase (x 1), 1 := by simp
            _ ≤ _ := Finset.sum_le_sum fun u hu ↦ hdef_pos u (Finset.mem_of_mem_erase hu)
        omega
      have her_sdiff : #((T1_set \ Ht).erase (x 1)) + 1 = #(T1_set \ Ht) := by
        rw [Finset.card_erase_of_mem hx1_sdiff]
        have : 1 ≤ #(T1_set \ Ht) := Finset.card_pos.mpr ⟨x 1, hx1_sdiff⟩; omega
      have hc_ge1 : 1 ≤ defFn (x 1) := hdef_pos (x 1) hx1_sdiff
      have hx1_in_eq : #(inNeighborFinset T (x 1) T1_set) = t - 1 := by
        dsimp [defFn] at hc_ge1 hpeel_x1; omega
      have hx1_sat : inNeighborFinset T (x 1) Finset.univ =
          insert (x 0) (Ext ∪ inNeighborFinset T (x 1) T1_set) := by
        have hsub : insert (x 0) (Ext ∪ inNeighborFinset T (x 1) T1_set) ⊆
            inNeighborFinset T (x 1) Finset.univ := fun w hw ↦
          mem_inNeighborFinset.mpr ⟨Finset.mem_univ w, (Finset.mem_insert.mp hw).elim
            (fun h0 ↦ h0 ▸ hadj 0 (by omega)) fun h' ↦ (Finset.mem_union.mp h').elim
              (fun hE ↦ hdom_Ext_T1 w hE (x 1) hx1_T1) (fun hI ↦ (mem_inNeighborFinset.mp hI).2)⟩
        have hx0_not_rest : x 0 ∉ Ext ∪ inNeighborFinset T (x 1) T1_set := by
          rw [Finset.mem_union]; rintro (hE | hI)
          · exact hx0_not_Ext hE
          · exact hx0_not_T1 (inNeighborFinset_subset _ _ _ hI)
        refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
        rw [card_inNeighborFinset_univ, (regular_degrees hreg hcard (x 1)).1,
          Finset.card_insert_of_notMem hx0_not_rest,
          Finset.card_union_of_disjoint
            (hd_Ext_T1.mono_right (inNeighborFinset_subset T (x 1) T1_set)),
          hExt_card, hx1_in_eq]; omega
      have hxα_not_in1 : x (sectionFourAlpha T S x r) ∉ inNeighborFinset T (x 1) Finset.univ := by
        rw [hx1_sat, Finset.mem_insert, Finset.mem_union]; rintro (heq | hE | hI)
        · have := hinj ⟨Nat.zero_le _, by omega⟩ ⟨le_rfl, Nat.zero_le r⟩ heq; omega
        · change x (sectionFourAlpha T S x r) ∈
            insert (x r) (pathComplement S x r ∪ sectionFourW T S x r) at hE
          rw [Finset.mem_insert, Finset.mem_union] at hE; rcases hE with heq | hA | hW
          · have := hinj ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le r, le_rfl⟩ heq; omega
          · exact (mem_pathComplement.mp hA).2 _ (by omega) rfl
          · obtain ⟨i, ⟨hi1, hi2⟩, _, heq⟩ := mem_sectionFourW_iff.mp hW
            have := hinj ⟨Nat.zero_le i, by omega⟩ ⟨Nat.zero_le _, by omega⟩ heq; omega
        · rcases Finset.mem_image.mp (inNeighborFinset_subset _ _ _ hI) with ⟨i, hi, heq⟩
          have hi2 := (Finset.mem_Icc.mp hi).2
          have := hinj ⟨Nat.zero_le i, by omega⟩ ⟨Nat.zero_le _, by omega⟩ heq; omega
      have hx1_xα : T.Adj (x 1) (x (sectionFourAlpha T S x r)) :=
        adj_path_of_not_adj hT hinj (by omega) (by omega) (by omega) fun hα1 ↦
          hxα_not_in1 (mem_inNeighborFinset.mpr ⟨Finset.mem_univ _, hα1⟩)
      have hα1_not_IHt : sectionFourAlpha T S x r - 1 ∉ I_Ht := fun hmem ↦ by
        have hα1_b := hHt_dom_b _ (Finset.mem_filter.mp hmem).2
        exact not_exists_subset_path_of_no_extend hxS hnoQ hzA (exists_path_blocks_5
          (mem_pathComplement.mp hzA).2 hinj hadj
          (c₀ := 1) (a₂ := 2) (c₂ := sectionFourAlpha T S x r - 1)
          (a₁ := sectionFourAlpha T S x r) (c₁ := b - 1) (a₃ := b)
          (by omega) hx1_xα (hz_suff (b - 1) (by omega) (by omega)) (hz_pref 2 h2α) hα1_b)
      rw [Finset.erase_eq_of_notMem hα1_not_IHt, hIHt_card, hx1_in_eq] at hin_x1_ge
      omega
  obtain ⟨_, hαs_adj, _⟩ := sectionFourS_spec hreg hcard hnS hr hxS hinj hadj hnoQ hCaseI
  have hs1 : 1 ≤ sectionFourS T S x r := by
    by_contra hs0
    obtain h0 : sectionFourS T S x r = 0 := by omega
    exact hnot_αr (by simpa [h0] using hαs_adj)
  exact ⟨hnot_αr, hs1⟩

end SetWAndClaimsTenEleven

/-! ### Section 3: Bridge Set `F` and Claims 12–13 (`main.tex` L717–769) -/

section SetFAndClaimsTwelveThirteen
variable {V : Type*}

/-- Intermediate bridge subset `F = {x i | α + 1 ≤ i ≤ α + s ∧ ∃ g ∈ [1, α - 1], x g → x i}` of
vertices in `{x (α + 1), ..., x (α + s)}` receiving at least one arc from `{x 1, ..., x (α - 1)}`.
-/
noncomputable def sectionFourF [Fintype V] (T : Digraph V) (S : Finset V) (x : ℕ → V)
    (r : ℕ) : Finset V :=
  @Finset.image ℕ V (Classical.decEq V) x
    (@Finset.filter ℕ
      (fun i ↦ ∃ g ∈ Finset.Icc 1 (sectionFourAlpha T S x r - 1), T.Adj (x g) (x i))
      (Classical.decPred _)
      (Finset.Icc (sectionFourAlpha T S x r + 1)
        (sectionFourAlpha T S x r + sectionFourS T S x r)))

/-- Definitional unfolding of `sectionFourF`. -/
lemma sectionFourF_def [Fintype V] (T : Digraph V) (S : Finset V) (x : ℕ → V) (r : ℕ) :
    sectionFourF T S x r =
      @Finset.image ℕ V (Classical.decEq V) x
        (@Finset.filter ℕ
          (fun i ↦ ∃ g ∈ Finset.Icc 1 (sectionFourAlpha T S x r - 1), T.Adj (x g) (x i))
          (Classical.decPred _)
          (Finset.Icc (sectionFourAlpha T S x r + 1)
            (sectionFourAlpha T S x r + sectionFourS T S x r))) := by rfl

/-- Membership characterization for `sectionFourF T S x r`. -/
@[simp] theorem mem_sectionFourF_iff [Fintype V] {T : Digraph V} {S : Finset V} {x : ℕ → V}
    {r : ℕ} {v : V} :
    v ∈ sectionFourF T S x r ↔
      ∃ i, (sectionFourAlpha T S x r + 1 ≤ i ∧
        i ≤ sectionFourAlpha T S x r + sectionFourS T S x r) ∧
        (∃ g, (1 ≤ g ∧ g ≤ sectionFourAlpha T S x r - 1) ∧ T.Adj (x g) (x i)) ∧ x i = v := by
  rw [sectionFourF_def]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨by rintro ⟨i, ⟨hi, g, hg, hadj⟩, rfl⟩; exact ⟨i, hi, ⟨g, hg, hadj⟩, rfl⟩,
    by rintro ⟨i, hi, ⟨g, hg, hadj⟩, rfl⟩; exact ⟨i, ⟨hi, g, hg, hadj⟩, rfl⟩⟩

/-- Index-level membership characterization for `x i ∈ sectionFourF T S x r` when `x` is
injective on `[0, r]`, `α + s ≤ r`, and `i ≤ r`. -/
theorem x_mem_sectionFourF_iff [Fintype V] {T : Digraph V} {S : Finset V} {x : ℕ → V}
    {r i : ℕ} (hinj : Set.InjOn x (Set.Icc 0 r))
    (hαs : sectionFourAlpha T S x r + sectionFourS T S x r ≤ r) (hi : i ≤ r) :
    x i ∈ sectionFourF T S x r ↔
      (sectionFourAlpha T S x r + 1 ≤ i ∧
        i ≤ sectionFourAlpha T S x r + sectionFourS T S x r) ∧
        ∃ g, (1 ≤ g ∧ g ≤ sectionFourAlpha T S x r - 1) ∧ T.Adj (x g) (x i) := by
  rw [mem_sectionFourF_iff]
  refine ⟨fun ⟨i', hi', hg, heq⟩ ↦ ?_, fun ⟨hi_bd, hg⟩ ↦ ⟨i, hi_bd, hg, rfl⟩⟩
  obtain rfl : i' = i := hinj ⟨Nat.zero_le i', hi'.2.trans hαs⟩ ⟨Nat.zero_le i, hi⟩ heq
  exact ⟨hi', hg⟩

/-- `sectionFourF T S x r` is contained in `(Finset.Icc (α + 1) (α + s)).image x`. -/
theorem sectionFourF_subset_image_Icc [Fintype V] [DecidableEq V] (T : Digraph V) (S : Finset V)
    (x : ℕ → V) (r : ℕ) :
    sectionFourF T S x r ⊆
      (Finset.Icc (sectionFourAlpha T S x r + 1)
        (sectionFourAlpha T S x r + sectionFourS T S x r)).image x :=
  fun _ hv ↦ by
    obtain ⟨i, hi, _, rfl⟩ := mem_sectionFourF_iff.mp hv
    exact Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr hi, rfl⟩

/-- Lower bound `(s + 1) / 2 ≤ #(sectionFourF T S x r)` (hence `1 ≤ #(sectionFourF T S x r)`) when
`x r` dominates `{x 1, ..., x (α - 1)}`. -/
theorem claim_12 [Fintype V] {T : Digraph V} (hreg : T.IsRegularTournament)
    {S : Finset V} {x : ℕ → V} {r n : ℕ} (hcard : Fintype.card V = 2 * n + 1)
    (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅)) (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S)
    (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1))
    (hCaseI : ∀ i, 1 ≤ i → i ≤ sectionFourAlpha T S x r - 1 → T.Adj (x r) (x i)) :
    (sectionFourS T S x r + 1) / 2 ≤ #(sectionFourF T S x r) ∧
      1 ≤ #(sectionFourF T S x r) := by
  classical
  have hs1 := (claim_11 hreg hcard hnS hr hxS hinj hadj hnoQ hCaseI).2
  have hmain : (sectionFourS T S x r + 1) / 2 ≤ #(sectionFourF T S x r) := by
    by_contra hlt
    have hT := hreg.isTournament; obtain ⟨h2S, _, _⟩ := hnS_bounds hnS
    obtain ⟨⟨h2α, hαr⟩, _, _, z, hzA, _⟩ :=
      sectionFourAlpha_spec hreg hcard hnS hr hxS hinj hadj hnoQ
    have hA_pos : 1 ≤ #(pathComplement S x r) := Finset.card_pos.mpr ⟨z, hzA⟩
    have hαs_le := (sectionFourS_spec hreg hcard hnS hr hxS hinj hadj hnoQ hCaseI).1
    have h3n := three_mul_le_two_mul_card_sectionFourW hreg hcard hnS hr hxS hinj hadj hnoQ hCaseI
    let T1_set : Finset V := (Finset.Icc 1 (sectionFourAlpha T S x r - 1)).image x
    let S_F : Finset V := (Finset.Icc (sectionFourAlpha T S x r + 1)
      (sectionFourAlpha T S x r + sectionFourS T S x r)).image x
    let U_noF : Finset V := S_F \ sectionFourF T S x r
    let Ext : Finset V := insert (x r) (pathComplement S x r ∪ sectionFourW T S x r)
    have hT1_card : #T1_set = sectionFourAlpha T S x r - 1 :=
      (card_image_Icc_of_injOn 1 (sectionFourAlpha T S x r - 1) hinj (by omega)).trans (by omega)
    have hSF_card : #S_F = sectionFourS T S x r :=
      (card_image_Icc_of_injOn _ _ hinj (by omega)).trans (by omega)
    have hUnoF_add : #U_noF + #(sectionFourF T S x r) = sectionFourS T S x r := by
      rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
        Finset.sdiff_union_of_subset (sectionFourF_subset_image_Icc T S x r), hSF_card]
    have hd_AW : Disjoint (pathComplement S x r) (sectionFourW T S x r) :=
      (disjoint_pathComplement_image_Icc S x r _ _ (by omega)).mono_right
        (sectionFourW_subset_image_Icc T S x r)
    have hxr_not_AW : x r ∉ pathComplement S x r ∪ sectionFourW T S x r := by
      rw [Finset.mem_union]; rintro (hA | hW)
      · exact (mem_pathComplement.mp hA).2 r le_rfl rfl
      · obtain ⟨i, ⟨_, hi2⟩, _, heq⟩ := mem_sectionFourW_iff.mp hW
        have := hinj ⟨Nat.zero_le i, by omega⟩ ⟨Nat.zero_le r, le_rfl⟩ heq; omega
    have hExt_card : #Ext = 1 + #(pathComplement S x r) + #(sectionFourW T S x r) := by
      change #(insert (x r) (pathComplement S x r ∪ sectionFourW T S x r)) = _
      rw [Finset.card_insert_of_notMem hxr_not_AW, Finset.card_union_of_disjoint hd_AW]; omega
    have hW_sub :=
      sectionFourW_subset_image_Icc_of_caseI hreg hcard hnS hr hxS hinj hadj hnoQ hCaseI
    have hd_Ext_UnoF : Disjoint Ext U_noF := by
      refine (Finset.disjoint_insert_left.mpr ⟨fun h ↦ ?_, Finset.disjoint_union_left.mpr
        ⟨disjoint_pathComplement_image_Icc S x r _ _ (by omega),
          (disjoint_image_Icc_of_lt hinj (by omega) (by omega)).symm.mono_left hW_sub⟩⟩).mono_right
        Finset.sdiff_subset
      rcases Finset.mem_image.mp h with ⟨i, hi, heq⟩
      have hi2 := (Finset.mem_Icc.mp hi).2
      have := hinj ⟨Nat.zero_le i, by omega⟩ ⟨Nat.zero_le r, le_rfl⟩ heq; omega
    have hd_Ext_T1 : Disjoint Ext T1_set := by
      refine Finset.disjoint_insert_left.mpr ⟨fun h ↦ ?_, Finset.disjoint_union_left.mpr
        ⟨disjoint_pathComplement_image_Icc S x r 1 _ (by omega),
          (disjoint_image_Icc_of_lt hinj (by omega) (by omega)).symm.mono_left hW_sub⟩⟩
      rcases Finset.mem_image.mp h with ⟨i, hi, heq⟩
      have hi2 := (Finset.mem_Icc.mp hi).2
      have := hinj ⟨Nat.zero_le i, by omega⟩ ⟨Nat.zero_le r, le_rfl⟩ heq; omega
    have hd_UnoF_T1 : Disjoint U_noF T1_set :=
      (disjoint_image_Icc_of_lt hinj (by omega) (by omega)).symm.mono_left Finset.sdiff_subset
    have hdom_Ext := dominates_prefix_of_caseI hreg hcard hnS hr hxS hinj hadj hnoQ hCaseI
    have hdom_all : ∀ w ∈ Ext ∪ U_noF, ∀ u ∈ T1_set, T.Adj w u := fun w hw u hu ↦ by
      rcases Finset.mem_image.mp hu with ⟨g, hg, rfl⟩
      obtain ⟨hg1, hg2⟩ := Finset.mem_Icc.mp hg
      rcases Finset.mem_union.mp hw with hwE | hwU
      · exact hdom_Ext w hwE g hg1 hg2
      · obtain ⟨hwSF, hnwF⟩ := Finset.mem_sdiff.mp hwU
        rcases Finset.mem_image.mp hwSF with ⟨i, hi, rfl⟩
        obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
        exact adj_path_of_not_adj hT hinj (by omega) (by omega) (by omega) fun hgi ↦
          hnwF ((x_mem_sectionFourF_iff hinj (by omega) (by omega)).mpr
            ⟨⟨hi1, hi2⟩, g, ⟨hg1, hg2⟩, hgi⟩)
    by_cases hT1_reg : (T.induce (T1_set : Set V)).IsRegularTournament
    · have hx1_T1 : x 1 ∈ T1_set :=
        Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩
      obtain ⟨_, hdeg_reg⟩ := regular_induce_finset_degree ⟨x 1, hx1_T1⟩ hT1_reg
      have hx1_deg := (hdeg_reg (x 1) hx1_T1).1
      have hx0_not : x 0 ∉ Ext ∪ U_noF := by
        rw [Finset.mem_union]; rintro (hE | hU)
        · change x 0 ∈ insert (x r) (pathComplement S x r ∪ sectionFourW T S x r) at hE
          rw [Finset.mem_insert, Finset.mem_union] at hE; rcases hE with heq | hA | hW
          · have := hinj ⟨le_rfl, Nat.zero_le r⟩ ⟨Nat.zero_le r, le_rfl⟩ heq; omega
          · exact (mem_pathComplement.mp hA).2 0 (Nat.zero_le r) rfl
          · obtain ⟨i, ⟨hi1, hi2⟩, _, heq⟩ := mem_sectionFourW_iff.mp hW
            have := hinj ⟨Nat.zero_le i, by omega⟩ ⟨le_rfl, Nat.zero_le r⟩ heq; omega
        · rcases Finset.mem_image.mp (Finset.sdiff_subset hU) with ⟨i, hi, heq⟩
          obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
          have := hinj ⟨Nat.zero_le i, by omega⟩ ⟨le_rfl, Nat.zero_le r⟩ heq; omega
      have hx0_not_T1 : x 0 ∉ T1_set := fun h ↦ by
        rcases Finset.mem_image.mp h with ⟨i, hi, heq⟩; obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
        have := hinj ⟨Nat.zero_le i, by omega⟩ ⟨le_rfl, Nat.zero_le r⟩ heq; omega
      have hin1 := add_inNeighbor_le_of_dominates hreg hcard (x 1)
        (insert (x 0) (Ext ∪ U_noF)) T1_set
        (Finset.disjoint_insert_left.mpr ⟨hx0_not_T1,
          Finset.disjoint_union_left.mpr ⟨hd_Ext_T1, hd_UnoF_T1⟩⟩)
        fun w hw ↦ (Finset.mem_insert.mp hw).elim (fun h ↦ h ▸ hadj 0 (by omega))
          (fun h ↦ hdom_all w h (x 1) hx1_T1)
      rw [Finset.card_insert_of_notMem hx0_not, Finset.card_union_of_disjoint hd_Ext_UnoF,
        hExt_card] at hin1
      rw [hT1_card] at hx1_deg; omega
    · obtain ⟨u, huT1, hu_strict⟩ := exists_two_mul_inDegreeIn_strict_of_not_regular hT hT1_reg
      have hinu := add_inNeighbor_le_of_dominates hreg hcard u (Ext ∪ U_noF) T1_set
        (Finset.disjoint_union_left.mpr ⟨hd_Ext_T1, hd_UnoF_T1⟩) fun w hw ↦ hdom_all w hw u huT1
      rw [Finset.card_union_of_disjoint hd_Ext_UnoF, hExt_card] at hinu
      rw [hT1_card] at hu_strict; omega
  exact ⟨hmain, by omega⟩

/-- When `x r` dominates `{x 1, ..., x (α - 1)}`, at least one vertex in `pathComplement S x r`
dominates `x (α + s + 1)`. -/
theorem claim_13 [Fintype V] {T : Digraph V} (hreg : T.IsRegularTournament)
    {S : Finset V} {x : ℕ → V} {r n : ℕ} (hcard : Fintype.card V = 2 * n + 1)
    (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅)) (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S)
    (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1))
    (hCaseI : ∀ i, 1 ≤ i → i ≤ sectionFourAlpha T S x r - 1 → T.Adj (x r) (x i)) :
    (inNeighborFinset T
      (x (sectionFourAlpha T S x r + sectionFourS T S x r + 1))
      (pathComplement S x r)).Nonempty := by
  classical
  by_contra hnot_ne
  have hemp : inNeighborFinset T
      (x (sectionFourAlpha T S x r + sectionFourS T S x r + 1)) (pathComplement S x r) = ∅ :=
    Finset.not_nonempty_iff_eq_empty.mp hnot_ne
  have hT := hreg.isTournament; obtain ⟨h2S, _, _⟩ := hnS_bounds hnS
  have hprop1 := proposition_1 hreg hcard hnS hr hxS hinj hadj hnoQ
  have h3α := (three_le_alpha_of_caseI hreg hcard hnS hr hxS hinj hadj hnoQ hCaseI).1
  have hc6 := claim_6 hreg hcard hnS hr hxS hinj hadj hnoQ hCaseI
  have hc7 := claim_7 hreg hcard hnS hr hxS hinj hadj hnoQ hCaseI
  have hs1 := (claim_11 hreg hcard hnS hr hxS hinj hadj hnoQ hCaseI).2
  have hF1 := (claim_12 hreg hcard hnS hr hxS hinj hadj hnoQ hCaseI).2
  have h3n := three_mul_le_two_mul_card_sectionFourW hreg hcard hnS hr hxS hinj hadj hnoQ hCaseI
  obtain ⟨⟨h2α, hαr⟩, hpref, _, z, hzA, hz_suff, hz_pref⟩ :=
    sectionFourAlpha_spec hreg hcard hnS hr hxS hinj hadj hnoQ
  have hA_pos : 1 ≤ #(pathComplement S x r) := Finset.card_pos.mpr ⟨z, hzA⟩
  have hB_pos : 1 ≤ #(sectionFourB T S x r) := Finset.card_pos.mpr hc6
  have hαs_le := (sectionFourS_spec hreg hcard hnS hr hxS hinj hadj hnoQ hCaseI).1
  have hW_sub := sectionFourW_subset_image_Icc_of_caseI hreg hcard hnS hr hxS hinj hadj hnoQ hCaseI
  have hdom_W_A : ∀ w ∈ sectionFourW T S x r, ∀ a ∈ pathComplement S x r, T.Adj w a :=
    fun w hw a ha ↦ by
      have hx_a : T.Adj (x (sectionFourAlpha T S x r + sectionFourS T S x r + 1)) a :=
        (hT.adj_iff_not_adj ((mem_pathComplement.mp ha).2 _ (by omega)).symm).mpr fun hax ↦
          Finset.notMem_empty a (hemp ▸ mem_inNeighborFinset.mpr ⟨ha, hax⟩)
      rcases Finset.mem_image.mp (hW_sub hw) with ⟨i, hi, rfl⟩
      obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
      exact suffix_dominated_of_adj_pathComplement hT hxS hinj hadj hnoQ ha hx_a i hi1 (by omega)
  -- First inequality: lower bound `d^-(x 1)` on 5 pairwise disjoint sets
  let B_idx := (Finset.Icc 2 (sectionFourAlpha T S x r - 1)).filter fun i ↦
    x i ∈ sectionFourB T S x r
  let B_shift : Finset V := B_idx.image fun i ↦ x (i + 1)
  have hBshift_sub : B_shift ⊆ (Finset.Icc 3 (sectionFourAlpha T S x r)).image x := fun v hv ↦ by
    rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1
    exact Finset.mem_image.mpr ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
  have hBshift_card : #(sectionFourB T S x r) - 1 ≤ #B_shift := by
    have hsubB : sectionFourB T S x r ⊆ insert (x 1) (B_idx.image x) := fun v hv ↦ by
      obtain ⟨i, ⟨hi1, hi2⟩, _, rfl⟩ := mem_sectionFourB_iff.mp hv
      by_cases hi_eq : i = 1
      · exact Finset.mem_insert.mpr (.inl (congrArg x hi_eq))
      · exact Finset.mem_insert.mpr (.inr (Finset.mem_image.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hi2⟩, hv⟩, rfl⟩))
    have hc1 := (Finset.card_le_card hsubB).trans (Finset.card_insert_le _ _)
    have hc2 : #(B_idx.image x) ≤ #B_idx := Finset.card_image_le
    have hc3 : #B_shift = #B_idx := Finset.card_image_of_injOn fun i₁ hi₁ i₂ hi₂ heq ↦ by
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi₁).1).2
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi₂).1).2
      have := hinj ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ heq; omega
    omega
  let S_F : Finset V := (Finset.Icc (sectionFourAlpha T S x r + 1)
    (sectionFourAlpha T S x r + sectionFourS T S x r)).image x
  let U_noF : Finset V := S_F \ sectionFourF T S x r
  have hUnoF_add : #U_noF + #(sectionFourF T S x r) = sectionFourS T S x r := by
    rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
      Finset.sdiff_union_of_subset (sectionFourF_subset_image_Icc T S x r),
      card_image_Icc_of_injOn _ _ hinj (by omega)]
    omega
  let Pair0r : Finset V := {x 0, x r}
  have hPair_card : #Pair0r = 2 := by
    change #(insert (x 0) {x r}) = 2
    rw [Finset.card_insert_of_notMem, Finset.card_singleton]
    rw [Finset.mem_singleton]; intro heq
    have := hinj ⟨le_rfl, Nat.zero_le r⟩ ⟨Nat.zero_le r, le_rfl⟩ heq; omega
  have hd_B_SF : Disjoint B_shift U_noF :=
    (disjoint_image_Icc_of_lt hinj (by omega) (by omega)).mono hBshift_sub Finset.sdiff_subset
  have hd_B_W : Disjoint B_shift (sectionFourW T S x r) :=
    (disjoint_image_Icc_of_lt hinj (by omega) (by omega)).mono hBshift_sub hW_sub
  have hd_SF_W : Disjoint U_noF (sectionFourW T S x r) :=
    (disjoint_image_Icc_of_lt hinj (by omega) (by omega)).mono Finset.sdiff_subset hW_sub
  let PathIn1 : Finset V := B_shift ∪ (U_noF ∪ sectionFourW T S x r)
  have hPathIn1_card : #PathIn1 = #B_shift + #U_noF + #(sectionFourW T S x r) := by
    change #(B_shift ∪ (U_noF ∪ sectionFourW T S x r)) = _
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd_B_SF, hd_B_W⟩),
      Finset.card_union_of_disjoint hd_SF_W]; omega
  have hPathIn1_sub : PathIn1 ⊆ (Finset.Icc 3 (r - 1)).image x :=
    Finset.union_subset
      (hBshift_sub.trans (Finset.image_subset_image (Finset.Icc_subset_Icc_right (by omega))))
      (Finset.union_subset
        (Finset.sdiff_subset.trans (Finset.image_subset_image
          (Finset.Icc_subset_Icc (by omega) (by omega))))
        (hW_sub.trans (Finset.image_subset_image (Finset.Icc_subset_Icc_left (by omega)))))
  have hd_Pair_Path : Disjoint Pair0r PathIn1 := Finset.disjoint_left.mpr fun w hw hP ↦ by
    rcases Finset.mem_image.mp (hPathIn1_sub hP) with ⟨k, hk, rfl⟩
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    rcases Finset.mem_insert.mp hw with heq | hr_mem
    · have := hinj ⟨Nat.zero_le k, by omega⟩ ⟨le_rfl, Nat.zero_le r⟩ heq; omega
    · have heq := Finset.mem_singleton.mp hr_mem
      have := hinj ⟨Nat.zero_le k, by omega⟩ ⟨Nat.zero_le r, le_rfl⟩ heq; omega
  have hd_A_all1 : Disjoint (pathComplement S x r) (Pair0r ∪ PathIn1) :=
    Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_right.mpr fun w hw hwA ↦ by
        rcases Finset.mem_insert.mp hw with rfl | hr_mem
        · exact (mem_pathComplement.mp hwA).2 0 (Nat.zero_le r) rfl
        · exact (mem_pathComplement.mp hwA).2 r le_rfl (Finset.mem_singleton.mp hr_mem),
      (disjoint_pathComplement_image_Icc S x r 3 (r - 1) (by omega)).mono_right hPathIn1_sub⟩
  have hW_dom := dominates_of_mem_sectionFourW hreg hcard hnS hr hxS hinj hadj hnoQ
  have hin_x1 := add_inNeighbor_le_of_dominates hreg hcard (x 1)
    (pathComplement S x r ∪ (Pair0r ∪ PathIn1)) ∅ (Finset.disjoint_empty_right _) fun w hw ↦ by
      rcases Finset.mem_union.mp hw with hwA | hw'
      · exact hpref 1 (by omega) w hwA
      · rcases Finset.mem_union.mp hw' with hw0r | hwP
        · rcases Finset.mem_insert.mp hw0r with rfl | hr_mem
          · exact hadj 0 (by omega)
          · exact (Finset.mem_singleton.mp hr_mem) ▸ hCaseI 1 le_rfl (by omega)
        · rcases Finset.mem_union.mp hwP with hwB | hwUW
          · rcases Finset.mem_image.mp hwB with ⟨i, hi, rfl⟩
            obtain ⟨hiIcc, hxiB⟩ := Finset.mem_filter.mp hi
            obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hiIcc
            exact (hprop1.1 i (by omega) hi2 hxiB 1 (by omega)).2
          · rcases Finset.mem_union.mp hwUW with hwU | hwW
            · obtain ⟨hwSF, hnwF⟩ := Finset.mem_sdiff.mp hwU
              rcases Finset.mem_image.mp hwSF with ⟨i, hi, rfl⟩
              obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
              exact adj_path_of_not_adj hT hinj (by omega) (by omega) (by omega) fun h1i ↦
                hnwF ((x_mem_sectionFourF_iff hinj (by omega) (by omega)).mpr
                  ⟨⟨hi1, hi2⟩, 1, ⟨le_rfl, by omega⟩, h1i⟩)
            · exact (hW_dom w hwW 1 (by omega)).2
  rw [Finset.card_union_of_disjoint hd_A_all1, Finset.card_union_of_disjoint hd_Pair_Path,
    hPair_card, hPathIn1_card] at hin_x1
  have hineq1 : #(pathComplement S x r) + sectionFourS T S x r + 5 * n ≤
      2 * #(sectionFourF T S x r) + 6 * #S + 3 * sectionFourAlpha T S x r + 8 := by omega
  -- Second inequality: lower bound `d^+(w)` for a suitable `w ∈ sectionFourW T S x r`
  let F_idx := (Finset.Icc (sectionFourAlpha T S x r + 1)
    (sectionFourAlpha T S x r + sectionFourS T S x r)).filter fun j ↦ x j ∈ sectionFourF T S x r
  let F_pred : Finset V := F_idx.image fun j ↦ x (j - 1)
  have hFidx_card : #F_idx = #(sectionFourF T S x r) := by
    refine Finset.card_bij (fun j _ ↦ x j) (fun j hj ↦ (Finset.mem_filter.mp hj).2)
      (fun j₁ hj₁ j₂ hj₂ heq ↦ hinj
        ⟨Nat.zero_le _, by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj₁).1).2; omega⟩
        ⟨Nat.zero_le _, by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj₂).1).2; omega⟩ heq)
      fun v hv ↦ by
        obtain ⟨j, hj, _, rfl⟩ := mem_sectionFourF_iff.mp hv
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hj, hv⟩, rfl⟩
  have hFpred_card : #F_pred = #(sectionFourF T S x r) := by
    rw [← hFidx_card]
    exact Finset.card_image_of_injOn fun j₁ hj₁ j₂ hj₂ heq ↦ by
      obtain ⟨h1a, h1b⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hj₁).1
      obtain ⟨h2a, h2b⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hj₂).1
      have := hinj ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ heq; omega
  have hFpred_sub : F_pred ⊆ (Finset.Icc (sectionFourAlpha T S x r)
      (sectionFourAlpha T S x r + sectionFourS T S x r - 1)).image x := fun v hv ↦ by
    rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
    exact Finset.mem_image.mpr ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
  have hdom_W_Fpred : ∀ w ∈ sectionFourW T S x r, ∀ u ∈ F_pred, T.Adj w u := fun w hw u hu ↦ by
    rcases Finset.mem_image.mp (hW_sub hw) with ⟨i, hiIcc, rfl⟩
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hiIcc
    rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
    obtain ⟨hjIcc, hxjF⟩ := Finset.mem_filter.mp hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hjIcc
    obtain ⟨_, g, ⟨hg1, hg2⟩, hgj⟩ := (x_mem_sectionFourF_iff hinj (by omega) (by omega)).mp hxjF
    refine adj_path_of_not_adj hT hinj (by omega) (by omega) (by omega) fun hj1_i ↦
      not_exists_subset_path_of_no_extend hxS hnoQ hzA (exists_path_blocks_5
        (mem_pathComplement.mp hzA).2 hinj hadj
        (c₀ := g) (a₂ := g + 1) (c₂ := j - 1) (a₁ := j) (c₁ := i - 1) (a₃ := i)
        (by omega) hgj (hz_suff (i - 1) (by omega) (by omega)) (hz_pref (g + 1) (by omega)) hj1_i)
  let P_pref : Finset V := (Finset.Icc 0 (sectionFourAlpha T S x r - 1)).image x
  have hPpref_card : #P_pref = sectionFourAlpha T S x r :=
    (card_image_Icc_of_injOn 0 _ hinj (by omega)).trans (by omega)
  let OutBase : Finset V := pathComplement S x r ∪ (P_pref ∪ F_pred)
  have hd_PF : Disjoint P_pref F_pred :=
    (disjoint_image_Icc_of_lt hinj (by omega) (by omega)).mono_right hFpred_sub
  have hd_A_PF : Disjoint (pathComplement S x r) (P_pref ∪ F_pred) :=
    Finset.disjoint_union_right.mpr ⟨disjoint_pathComplement_image_Icc S x r 0 _ (by omega),
      (disjoint_pathComplement_image_Icc S x r _ _ (by omega)).mono_right hFpred_sub⟩
  have hOutBase_card : #OutBase =
      #(pathComplement S x r) + sectionFourAlpha T S x r + #(sectionFourF T S x r) := by
    change #(pathComplement S x r ∪ (P_pref ∪ F_pred)) = _
    rw [Finset.card_union_of_disjoint hd_A_PF, Finset.card_union_of_disjoint hd_PF,
      hPpref_card, hFpred_card]; omega
  have hd_OutBase_W : Disjoint OutBase (sectionFourW T S x r) :=
    Finset.disjoint_union_left.mpr
      ⟨(disjoint_pathComplement_image_Icc S x r _ _ (by omega)).mono_right hW_sub,
      Finset.disjoint_union_left.mpr
        ⟨(disjoint_image_Icc_of_lt hinj (by omega) (by omega)).mono_right hW_sub,
        (disjoint_image_Icc_of_lt hinj (by omega) (by omega)).mono hFpred_sub hW_sub⟩⟩
  have hdom_W_Base : ∀ w ∈ sectionFourW T S x r, ∀ u ∈ OutBase, T.Adj w u := fun w hw u hu ↦ by
    rcases Finset.mem_union.mp hu with huA | huPF
    · exact hdom_W_A w hw u huA
    · rcases Finset.mem_union.mp huPF with huP | huF
      · rcases Finset.mem_image.mp huP with ⟨k, hk, rfl⟩
        exact (hW_dom w hw k (by have := (Finset.mem_Icc.mp hk).2; omega)).2
      · exact hdom_W_Fpred w hw u huF
  have hW_deg_bd :
      2 * #OutBase + #(sectionFourW T S x r) ≤ 2 * n := by
    by_cases hW_reg : (T.induce (sectionFourW T S x r : Set V)).IsRegularTournament
    · let W_idx := (Finset.Icc (sectionFourAlpha T S x r + sectionFourS T S x r + 1)
        (r - 1)).filter fun i ↦ x i ∈ sectionFourW T S x r
      have hαs1_mem : sectionFourAlpha T S x r + sectionFourS T S x r + 1 ∈ W_idx :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
          (sectionFourW_nonempty hreg hcard hnS hr hxS hinj hadj hnoQ hCaseI).1⟩
      let l := W_idx.max' ⟨_, hαs1_mem⟩
      obtain ⟨hlIcc, hxlW⟩ := Finset.mem_filter.mp (Finset.max'_mem W_idx ⟨_, hαs1_mem⟩)
      obtain ⟨hl1, hl2⟩ := Finset.mem_Icc.mp hlIcc
      have hW_pos : 1 ≤ #(sectionFourW T S x r) := Finset.card_pos.mpr ⟨x l, hxlW⟩
      obtain ⟨_, hdeg_reg⟩ := regular_induce_finset_degree ⟨x l, hxlW⟩ hW_reg
      have hxl_deg := (hdeg_reg (x l) hxlW).2
      have hxl1_not_W : x (l + 1) ∉ sectionFourW T S x r := fun hmem ↦ by
        rcases Finset.mem_image.mp (hW_sub hmem) with ⟨k, hkIcc, heq⟩
        obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hkIcc
        have hkeq := hinj ⟨Nat.zero_le k, by omega⟩ ⟨Nat.zero_le _, by omega⟩ heq
        have hl1_idx : l + 1 ∈ W_idx := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hmem⟩
        have := Finset.le_max' W_idx (l + 1) hl1_idx; omega
      have hxl1_not_Base : x (l + 1) ∉ OutBase := by
        change x (l + 1) ∉ pathComplement S x r ∪ (P_pref ∪ F_pred)
        rw [Finset.mem_union, Finset.mem_union]; rintro (hA | hP | hF)
        · exact (mem_pathComplement.mp hA).2 (l + 1) (by omega) rfl
        · rcases Finset.mem_image.mp hP with ⟨k, hk, heq⟩; have hk2 := (Finset.mem_Icc.mp hk).2
          have := hinj ⟨Nat.zero_le k, by omega⟩ ⟨Nat.zero_le _, by omega⟩ heq; omega
        · rcases Finset.mem_image.mp (hFpred_sub hF) with ⟨k, hk, heq⟩
          have hk2 := (Finset.mem_Icc.mp hk).2
          have := hinj ⟨Nat.zero_le k, by omega⟩ ⟨Nat.zero_le _, by omega⟩ heq; omega
      have hout_l := add_outNeighbor_le_of_dominates hreg hcard (x l)
        (insert (x (l + 1)) OutBase) (sectionFourW T S x r)
        (Finset.disjoint_insert_left.mpr ⟨hxl1_not_W, hd_OutBase_W⟩)
        fun w hw ↦ (Finset.mem_insert.mp hw).elim (fun h ↦ h ▸ hadj l (by omega))
          (fun h ↦ hdom_W_Base (x l) hxlW w h)
      rw [Finset.card_insert_of_notMem hxl1_not_Base] at hout_l; omega
    · obtain ⟨w, hwW, hw_strict⟩ := exists_two_mul_outDegreeIn_strict_of_not_regular hT hW_reg
      have hout_w := add_outNeighbor_le_of_dominates hreg hcard w OutBase (sectionFourW T S x r)
        hd_OutBase_W fun u hu ↦ hdom_W_Base w hwW u hu
      omega
  rw [hOutBase_card] at hW_deg_bd
  omega

end SetFAndClaimsTwelveThirteen

end Papers.arxiv_2112_08807
