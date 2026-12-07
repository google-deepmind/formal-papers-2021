module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Baudot, "On Information Links",
   arXiv:2103.02002 (v3), https://arxiv.org/abs/2103.02002, DOI:
   https://doi.org/10.1007/978-3-030-80209-7_68. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02002.FourLinkClassification

/-!
# 4-Brunnian Links: Uniqueness, Marginal Equations, and Information Profile

Formalization of the 10-element full-simplex minimizer finset, repaired uniqueness of the two
chiral 4-Brunnian parity laws under subtuple (and single-pair) independence, explicit 16-state
atomic probability tables, the 64 marginal equations from Figure 2 and the proof of Theorem 3.2,
and the complete 16-conjunct `(H, I, G, J)` profile from Section 3 (Theorem 3.2, Figure 2, and
line 184) of Pierre Baudot, *On Information Links* (`arXiv:2103.02002v3`), proved under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2103.02002».antipodalProb_eq_iff`,
  `Papers.«arxiv-2103.02002».fourLinkMinimizerFinset`,
  `Papers.«arxiv-2103.02002».mem_fourLinkMinimizerFinset`,
  `Papers.«arxiv-2103.02002».card_fourLinkMinimizerFinset`: the exact 10-element finset of
  global minimizers of `interactionInfoBits` on `Fin 4 → Bool`.
- `Papers.«arxiv-2103.02002».fourLink_interactionInfoBits_eq_neg_one_iff` and
  `Papers.«arxiv-2103.02002».fourLink_interactionInfoBits_eq_neg_one_of_pair_totalCorrelation_zero`:
  repaired Theorem 3.2 uniqueness under subtuple independence and under vanishing of a single
  pairwise total correlation `subsetTotalCorrelationBits p {i, j} = 0`.
- `Papers.«arxiv-2103.02002».brunnianParityProb_four_true_table` and
  `Papers.«arxiv-2103.02002».brunnianParityProb_four_false_table`: explicit 16-state atomic
  probability tables of the two chiral 4-Brunnian links.
- `Papers.«arxiv-2103.02002».fourLink_one_marginal_eq`,
  `Papers.«arxiv-2103.02002».fourLink_two_marginal_eq`,
  `Papers.«arxiv-2103.02002».fourLink_three_marginal_edge_eq`,
  `Papers.«arxiv-2103.02002».fourLink_two_marginal_eq_of_isSubtupleIndependent`,
  `Papers.«arxiv-2103.02002».fourLink_three_marginal_edge_eq_of_isSubtupleIndependent`,
  `Papers.«arxiv-2103.02002».fourLink_eq_brunnian_of_edge_eq_and_origin`: the 8
  single-variable, 24 pair-variable, and 32 three-variable / tesseract-edge marginal equations (64
  equations total, both for global minimizers and directly from unbiased singleton marginals plus
  subtuple independence) and unique boundary resolution of the two solutions.
- `Papers.«arxiv-2103.02002».brunnianParityProb_four_profile`: complete 16-conjunct
  `(H, I, G, J)` information profile of `brunnianParityProb 4 b`.

## Source correspondence

In `paper1_GSI2021.tex`, Section 3 (lines 124–185):
- Theorem 3.2 (`4-links of information`, lines 124–128) and explicit 16-state atomic tables
  (lines 126–127): `antipodalProb_eq_iff`, `fourLinkMinimizerFinset`,
  `mem_fourLinkMinimizerFinset`, `card_fourLinkMinimizerFinset`,
  `fourLink_interactionInfoBits_eq_neg_one_iff`,
  `fourLink_interactionInfoBits_eq_neg_one_of_pair_totalCorrelation_zero`,
  `brunnianParityProb_four_true_table`, `brunnianParityProb_four_false_table`.
- Figure 2 (`\label{4-links}`, lines 131–136) and the 64 marginal equations in the proof
  (8 one-variable, lines 149–156; 24 pair-variable, lines 158–167; 32 three-variable and
  tesseract-edge equations, lines 169–181): `fourLink_one_marginal_eq`,
  `fourLink_two_marginal_eq`, `fourLink_three_marginal_edge_eq`,
  `fourLink_two_marginal_eq_of_isSubtupleIndependent`,
  `fourLink_three_marginal_edge_eq_of_isSubtupleIndependent`,
  `fourLink_eq_brunnian_of_edge_eq_and_origin`.
- Line 184 complete 16-conjunct `(H, I, G, J)` profile ($H_1 = 1, H_2 = 2, H_3 = 3, H_4 = 3$,
  $I_1 = 1, I_2 = 0, I_3 = 0, I_4 = 1$, $G_1 = 1, G_2 = 0, G_3 = 0, G_4 = 1$,
  $J_1 = 1, J_2 = 0, J_3 = 0, J_4 = -1$, where line 184 prints `$J_3=-1$` for $J_4 = -1$):
  `brunnianParityProb_four_profile`.
-/

public section
noncomputable section

namespace Papers.arxiv_2103_02002

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

section MinimizerFinset

/-- Two antipodal distributions `antipodalProb u` and `antipodalProb v` on `Fin k → Bool` (`1 ≤ k`)
coincide if and only if `v = u` or `v = fun i ↦ !u i`. -/
theorem antipodalProb_eq_iff {k : ℕ} (hk : 1 ≤ k) (u v : Fin k → Bool) :
    antipodalProb u = antipodalProb v ↔ v = u ∨ v = (fun i ↦ !u i) := by
  constructor
  · intro h
    let i₀ : Fin k := ⟨0, hk⟩
    have hv : antipodalProb u v = 1 / 2 := by
      rw [h, antipodalProb_def, ite_eq_left_iff.mpr fun h' ↦ False.elim (h' (Or.inl rfl))]
    rw [antipodalProb_def] at hv
    split_ifs at hv with hor
    · by_cases h0 : v i₀ = u i₀
      · rcases hor with rfl | hcomp
        · exact Or.inl rfl
        · exfalso; have hc := congrFun hcomp i₀; rw [h0] at hc; exact Bool.self_ne_not (u i₀) hc
      · rcases hor with rfl | hcomp
        · exact False.elim (h0 rfl)
        · exact Or.inr hcomp
    · norm_num at hv
  · rintro (rfl | rfl) <;> [rfl; exact (antipodalProb_complement u).symm]

/-- The explicit finite set of all 10 global minimizers of `interactionInfoBits` on the full
probability 15-simplex `Fin 4 → Bool` (2 chiral 4-Brunnian parity laws plus 8 antipodal laws). -/
def fourLinkMinimizerFinset : Finset ((Fin 4 → Bool) → ℝ) := by
  classical
  exact insert (brunnianParityProb 4 false)
    (insert (brunnianParityProb 4 true)
      ((Finset.univ : Finset (Fin 4 → Bool)).image antipodalProb))

/-- Membership in `fourLinkMinimizerFinset` characterizes probability distributions on
`Fin 4 → Bool` achieving the global minimum `interactionInfoBits p = -1`. -/
@[simp, grind =]
theorem mem_fourLinkMinimizerFinset (p : (Fin 4 → Bool) → ℝ) :
    p ∈ fourLinkMinimizerFinset ↔ IsProbDist p ∧ interactionInfoBits p = -1 := by
  classical
  rw [fourLinkMinimizerFinset, Finset.mem_insert, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro (rfl | rfl | ⟨u, _, rfl⟩)
    · exact ⟨isProbDist_brunnianParityProb (by decide) false,
        interactionInfoBits_brunnianParityProb (by decide) false⟩
    · exact ⟨isProbDist_brunnianParityProb (by decide) true,
        interactionInfoBits_brunnianParityProb (by decide) true⟩
    · exact ⟨isProbDist_antipodalProb (by decide) u,
        interactionInfoBits_antipodalProb_even (by decide) (by decide) u⟩
  · rintro ⟨hp, hJ⟩
    rcases (fourLink_fullSimplex_minimizers_iff hp).mp hJ with h1 | h2 | ⟨u, hu⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨u, Finset.mem_univ u, hu.symm⟩)

/-- There are exactly `10` global minimizers of `interactionInfoBits` on the full probability
15-simplex `Fin 4 → Bool`. -/
theorem card_fourLinkMinimizerFinset : fourLinkMinimizerFinset.card = 10 := by
  classical
  let U₀ : Finset (Fin 4 → Bool) := Finset.univ.filter (fun u : Fin 4 → Bool ↦ u 0 = false)
  have himg_eq : (Finset.univ : Finset (Fin 4 → Bool)).image antipodalProb =
      U₀.image antipodalProb := by
    ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, U₀]
    constructor
    · rintro ⟨u, rfl⟩
      cases hu0 : u 0
      · exact ⟨u, hu0, rfl⟩
      · exact ⟨fun i ↦ !u i, by simp [hu0], antipodalProb_complement u⟩
    · rintro ⟨u, _, rfl⟩; exact ⟨u, rfl⟩
  have hinj : Set.InjOn antipodalProb (U₀ : Set (Fin 4 → Bool)) := by
    intro u hu v hv hEq
    have hu0 : u 0 = false := (Finset.mem_filter.mp hu).2
    have hv0 : v 0 = false := (Finset.mem_filter.mp hv).2
    rcases (antipodalProb_eq_iff (by decide) u v).mp hEq with rfl | hcomp
    · rfl
    · exfalso; have h0 := congrFun hcomp 0; simp [hu0, hv0] at h0
  have himg_card : ((Finset.univ : Finset (Fin 4 → Bool)).image antipodalProb).card = 8 := by
    rw [himg_eq, Finset.card_image_of_injOn hinj]; decide
  have hnot_true : brunnianParityProb 4 true ∉
      (Finset.univ : Finset (Fin 4 → Bool)).image antipodalProb := by
    rw [Finset.mem_image]; rintro ⟨u, _, hu⟩
    exact antipodalProb_ne_brunnianParityProb (by decide) u true hu
  have hnot_false : brunnianParityProb 4 false ∉
      insert (brunnianParityProb 4 true)
        ((Finset.univ : Finset (Fin 4 → Bool)).image antipodalProb) := by
    rw [Finset.mem_insert, Finset.mem_image]
    rintro (hEq | ⟨u, _, hu⟩)
    · exact brunnianParityProb_false_ne_true 4 hEq
    · exact antipodalProb_ne_brunnianParityProb (by decide) u false hu
  rw [fourLinkMinimizerFinset, Finset.card_insert_of_notMem hnot_false,
    Finset.card_insert_of_notMem hnot_true, himg_card]

end MinimizerFinset

section RepairedUniquenessAndProfile

private lemma brunnian_four_val_pos {b : Bool} {x : Fin 4 → Bool} (h : xorParity x = b) :
    brunnianParityProb 4 b x = 1 / 8 := by
  rw [brunnianParityProb_def, ite_eq_left_iff.mpr fun h' ↦ False.elim (h' h)]; norm_num

private lemma brunnian_four_val_zero {b : Bool} {x : Fin 4 → Bool} (h : xorParity x ≠ b) :
    brunnianParityProb 4 b x = 0 := by
  rw [brunnianParityProb_def, ite_eq_right_iff.mpr fun h' ↦ False.elim (h h')]

/-- **Repaired uniqueness of 4-Brunnian links (Theorem 3.2)**: under subtuple (2- and 3-wise)
independence on `Fin 4 → Bool`, `interactionInfoBits p = -1` holds if and only if
`p = brunnianParityProb 4 false ∨ p = brunnianParityProb 4 true`. -/
theorem fourLink_interactionInfoBits_eq_neg_one_iff {p : (Fin 4 → Bool) → ℝ}
    (hp : IsProbDist p) :
    (IsSubtupleIndependent p ∧ interactionInfoBits p = -1) ↔
      (p = brunnianParityProb 4 false ∨ p = brunnianParityProb 4 true) :=
  isSubtupleIndependent_and_interactionInfoBits_eq_neg_one_iff (by decide) hp

/-- **Pairwise-independence sharpening of Theorem 3.2**: if `p : (Fin 4 → Bool) → ℝ` is a
probability distribution achieving `interactionInfoBits p = -1` and even a single pair `{i, j}`
(`i ≠ j`) has vanishing total correlation `subsetTotalCorrelationBits p {i, j} = 0`, then all 8
antipodal minimizers are excluded and
`p = brunnianParityProb 4 false ∨ p = brunnianParityProb 4 true`. -/
theorem fourLink_interactionInfoBits_eq_neg_one_of_pair_totalCorrelation_zero
    {p : (Fin 4 → Bool) → ℝ} (hp : IsProbDist p) {i j : Fin 4} (hij : i ≠ j)
    (hpair : subsetTotalCorrelationBits p {i, j} = 0)
    (hJ : interactionInfoBits p = -1) :
    p = brunnianParityProb 4 false ∨ p = brunnianParityProb 4 true := by
  rcases (fourLink_fullSimplex_minimizers_iff hp).mp hJ with h1 | h2 | ⟨u, rfl⟩
  · exact Or.inl h1
  · exact Or.inr h2
  · exfalso
    rw [subsetTotalCorrelationBits_def, Finset.sum_pair hij,
      subsetEntropyBits_antipodalProb_of_nonempty u (Finset.singleton_nonempty i),
      subsetEntropyBits_antipodalProb_of_nonempty u (Finset.singleton_nonempty j),
      subsetEntropyBits_antipodalProb_of_nonempty u ⟨i, Finset.mem_insert_self i {j}⟩] at hpair
    norm_num at hpair

/-- Explicit 16-state atomic probability table of `brunnianParityProb 4 true` matching line 126 of
`paper1_GSI2021.tex` verbatim. -/
theorem brunnianParityProb_four_true_table :
    brunnianParityProb 4 true (vec4 false false false false) = 0 ∧
    brunnianParityProb 4 true (vec4 false false false true) = 1 / 8 ∧
    brunnianParityProb 4 true (vec4 false false true false) = 1 / 8 ∧
    brunnianParityProb 4 true (vec4 false false true true) = 0 ∧
    brunnianParityProb 4 true (vec4 false true false true) = 0 ∧
    brunnianParityProb 4 true (vec4 true false false true) = 0 ∧
    brunnianParityProb 4 true (vec4 false true true true) = 1 / 8 ∧
    brunnianParityProb 4 true (vec4 true false true true) = 1 / 8 ∧
    brunnianParityProb 4 true (vec4 true true true true) = 0 ∧
    brunnianParityProb 4 true (vec4 true true false true) = 1 / 8 ∧
    brunnianParityProb 4 true (vec4 true true true false) = 1 / 8 ∧
    brunnianParityProb 4 true (vec4 false true true false) = 0 ∧
    brunnianParityProb 4 true (vec4 true false true false) = 0 ∧
    brunnianParityProb 4 true (vec4 true true false false) = 0 ∧
    brunnianParityProb 4 true (vec4 true false false false) = 1 / 8 ∧
    brunnianParityProb 4 true (vec4 false true false false) = 1 / 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | exact brunnian_four_val_zero (by decide) | exact brunnian_four_val_pos (by decide)

/-- Explicit 16-state atomic probability table of `brunnianParityProb 4 false` matching line 127 of
`paper1_GSI2021.tex` verbatim. -/
theorem brunnianParityProb_four_false_table :
    brunnianParityProb 4 false (vec4 false false false false) = 1 / 8 ∧
    brunnianParityProb 4 false (vec4 false false false true) = 0 ∧
    brunnianParityProb 4 false (vec4 false false true false) = 0 ∧
    brunnianParityProb 4 false (vec4 false false true true) = 1 / 8 ∧
    brunnianParityProb 4 false (vec4 false true false true) = 1 / 8 ∧
    brunnianParityProb 4 false (vec4 true false false true) = 1 / 8 ∧
    brunnianParityProb 4 false (vec4 false true true true) = 0 ∧
    brunnianParityProb 4 false (vec4 true false true true) = 0 ∧
    brunnianParityProb 4 false (vec4 true true true true) = 1 / 8 ∧
    brunnianParityProb 4 false (vec4 true true false true) = 0 ∧
    brunnianParityProb 4 false (vec4 true true true false) = 0 ∧
    brunnianParityProb 4 false (vec4 false true true false) = 1 / 8 ∧
    brunnianParityProb 4 false (vec4 true false true false) = 1 / 8 ∧
    brunnianParityProb 4 false (vec4 true true false false) = 1 / 8 ∧
    brunnianParityProb 4 false (vec4 true false false false) = 0 ∧
    brunnianParityProb 4 false (vec4 false true false false) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | exact brunnian_four_val_zero (by decide) | exact brunnian_four_val_pos (by decide)

/-- The 8 single-variable marginal equations (`marginalProb p {i} xS = 1 / 2`) for any global
minimizer `p` of `interactionInfoBits` on `Fin 4 → Bool`. -/
theorem fourLink_one_marginal_eq {p : (Fin 4 → Bool) → ℝ} (hp : IsProbDist p)
    (hJ : interactionInfoBits p = -1) (i : Fin 4)
    (xS : ({i} : Finset (Fin 4)) → Bool) :
    marginalProb p {i} xS = 1 / 2 :=
  (fourLink_min_singleton_and_cond_eq hp hJ).1 i xS

/-- The 24 pair-variable marginal equations (`marginalProb p {i, j} xS = 1 / 4`) for any
subtuple-independent 4-link distribution `p` on `Fin 4 → Bool`. -/
theorem fourLink_two_marginal_eq {p : (Fin 4 → Bool) → ℝ} (hp : IsProbDist p)
    (hind : IsSubtupleIndependent p) (hJ : interactionInfoBits p = -1)
    {i j : Fin 4} (hij : i ≠ j) (xS : ({i, j} : Finset (Fin 4)) → Bool) :
    marginalProb p {i, j} xS = 1 / 4 := by
  have hne : ({i, j} : Finset (Fin 4)) ≠ Finset.univ := fun hEq ↦ by
    have := congrArg Finset.card hEq
    rw [Finset.card_pair hij, Finset.card_univ, Fintype.card_fin] at this; omega
  rcases (fourLink_interactionInfoBits_eq_neg_one_iff hp).mp ⟨hind, hJ⟩ with rfl | rfl <;>
    · rw [marginalProb_brunnianParityProb _ hne xS, Finset.card_pair hij]; norm_num

/-- The 32 three-variable marginal and tesseract-edge equations
(`marginalProb p (Finset.univ.erase i) _ = 1 / 8` and
`p x + p (Function.update x i (!x i)) = 1 / 8`) for any subtuple-independent 4-link distribution
`p` on `Fin 4 → Bool`. -/
theorem fourLink_three_marginal_edge_eq {p : (Fin 4 → Bool) → ℝ} (hp : IsProbDist p)
    (hind : IsSubtupleIndependent p) (hJ : interactionInfoBits p = -1)
    (i : Fin 4) (x : Fin 4 → Bool) :
    marginalProb p (Finset.univ.erase i) ((Finset.univ.erase i).restrict x) = 1 / 8 ∧
      p x + p (Function.update x i (!x i)) = 1 / 8 := by
  have hne : (Finset.univ.erase i : Finset (Fin 4)) ≠ Finset.univ :=
    fun hEq ↦ Finset.notMem_erase i Finset.univ (hEq.symm ▸ Finset.mem_univ i)
  have hmarg : marginalProb p (Finset.univ.erase i) ((Finset.univ.erase i).restrict x) = 1 / 8 := by
    rcases (fourLink_interactionInfoBits_eq_neg_one_iff hp).mp ⟨hind, hJ⟩ with rfl | rfl <;>
      · rw [marginalProb_brunnianParityProb _ hne _,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        norm_num
  exact ⟨hmarg, (marginalProb_erase_eq_add_update p i x).symm.trans hmarg⟩

/-- The 24 pair-variable marginal equations (`marginalProb p {i, j} xS = 1 / 4`) following
directly from unbiased singleton marginals and subtuple independence on `Fin 4 → Bool`, without
requiring `interactionInfoBits p = -1`. -/
theorem fourLink_two_marginal_eq_of_isSubtupleIndependent {p : (Fin 4 → Bool) → ℝ}
    (hunb : ∀ (i : Fin 4) (xS : ({i} : Finset (Fin 4)) → Bool), marginalProb p {i} xS = 1 / 2)
    (hind : IsSubtupleIndependent p) {i j : Fin 4} (hij : i ≠ j)
    (xS : ({i, j} : Finset (Fin 4)) → Bool) :
    marginalProb p {i, j} xS = 1 / 4 := by
  have hne : ({i, j} : Finset (Fin 4)) ≠ Finset.univ := fun hEq ↦ by
    have := congrArg Finset.card hEq
    rw [Finset.card_pair hij, Finset.card_univ, Fintype.card_fin] at this; omega
  rw [hind {i, j} hne xS]
  simp_rw [hunb]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, Finset.card_pair hij]
  norm_num

/-- The 32 three-variable marginal and tesseract-edge equations
(`marginalProb p (Finset.univ.erase i) _ = 1 / 8` and
`p x + p (Function.update x i (!x i)) = 1 / 8`) following directly from unbiased singleton
marginals and subtuple independence on `Fin 4 → Bool`, without requiring
`interactionInfoBits p = -1`. -/
theorem fourLink_three_marginal_edge_eq_of_isSubtupleIndependent {p : (Fin 4 → Bool) → ℝ}
    (hunb : ∀ (i : Fin 4) (xS : ({i} : Finset (Fin 4)) → Bool), marginalProb p {i} xS = 1 / 2)
    (hind : IsSubtupleIndependent p) (i : Fin 4) (x : Fin 4 → Bool) :
    marginalProb p (Finset.univ.erase i) ((Finset.univ.erase i).restrict x) = 1 / 8 ∧
      p x + p (Function.update x i (!x i)) = 1 / 8 := by
  have hne : (Finset.univ.erase i : Finset (Fin 4)) ≠ Finset.univ :=
    fun hEq ↦ Finset.notMem_erase i Finset.univ (hEq.symm ▸ Finset.mem_univ i)
  have hmarg : marginalProb p (Finset.univ.erase i) ((Finset.univ.erase i).restrict x) = 1 / 8 := by
    rw [hind (Finset.univ.erase i) hne _]
    simp_rw [hunb]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    norm_num
  exact ⟨hmarg, (marginalProb_erase_eq_add_update p i x).symm.trans hmarg⟩

/-- Solving the 3-marginal / tesseract-edge linear equations `p x + p (Function.update x i (!x i)) =
1 / 8` together with the boundary constraint `p (fun _ ↦ false) = 0 ∨ p (fun _ ↦ false) = 1 / 8`
(lines 173–180 of `paper1_GSI2021.tex`) uniquely yields `brunnianParityProb 4 true` or
`brunnianParityProb 4 false`. -/
theorem fourLink_eq_brunnian_of_edge_eq_and_origin {p : (Fin 4 → Bool) → ℝ}
    (hedge : ∀ (i : Fin 4) (x : Fin 4 → Bool), p x + p (Function.update x i (!x i)) = 1 / 8)
    (horig : p (fun _ ↦ false) = 0 ∨ p (fun _ ↦ false) = 1 / 8) :
    p = brunnianParityProb 4 false ∨ p = brunnianParityProb 4 true := by
  have hp_form := eq_ite_xorParity_of_add_update_eq (fun x i ↦ hedge i x)
  rcases horig with h0 | h18
  · right
    ext x
    rw [hp_form x, h0, sub_zero, brunnianParityProb_def]
    cases xorParity x <;> norm_num
  · left
    ext x
    rw [hp_form x, h18, sub_self, brunnianParityProb_def]
    cases xorParity x <;> norm_num

/-- Complete 16-conjunct `(H, I, G, J)` information profile of the two chiral 4-Brunnian links
`brunnianParityProb 4 b` (line 184 of `paper1_GSI2021.tex`). -/
theorem brunnianParityProb_four_profile (b : Bool) :
    (∀ i : Fin 4, subsetEntropyBits (brunnianParityProb 4 b) {i} = 1) ∧
    (∀ i j : Fin 4, i ≠ j → subsetEntropyBits (brunnianParityProb 4 b) {i, j} = 2) ∧
    (∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l →
      subsetEntropyBits (brunnianParityProb 4 b) {i, j, l} = 3) ∧
    subsetEntropyBits (brunnianParityProb 4 b) Finset.univ = 3 ∧
    (∀ i : Fin 4, subsetMutualInfoBits (brunnianParityProb 4 b) {i} = 1) ∧
    (∀ i j : Fin 4, i ≠ j → subsetMutualInfoBits (brunnianParityProb 4 b) {i, j} = 0) ∧
    (∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l →
      subsetMutualInfoBits (brunnianParityProb 4 b) {i, j, l} = 0) ∧
    mutualInfoBits (brunnianParityProb 4 b) = 1 ∧
    (∀ i : Fin 4, paperG1Bits (brunnianParityProb 4 b) i = 1) ∧
    (∀ i j : Fin 4, i ≠ j → subsetTotalCorrelationBits (brunnianParityProb 4 b) {i, j} = 0) ∧
    (∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l →
      subsetTotalCorrelationBits (brunnianParityProb 4 b) {i, j, l} = 0) ∧
    totalCorrelationBits (brunnianParityProb 4 b) = 1 ∧
    (∀ i : Fin 4, subsetInteractionInfoBits (brunnianParityProb 4 b) {i} = 1) ∧
    (∀ i j : Fin 4, i ≠ j → subsetInteractionInfoBits (brunnianParityProb 4 b) {i, j} = 0) ∧
    (∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l →
      subsetInteractionInfoBits (brunnianParityProb 4 b) {i, j, l} = 0) ∧
    interactionInfoBits (brunnianParityProb 4 b) = -1 := by
  have hc2 : ∀ i j : Fin 4, i ≠ j → ({i, j} : Finset (Fin 4)).card = 2 := fun i j ↦ Finset.card_pair
  have hc3 : ∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l → ({i, j, l} : Finset (Fin 4)).card = 3 :=
    fun i j l hij hil hjl ↦ by
      rw [Finset.card_insert_of_notMem (by simp [hij, hil]), Finset.card_pair hjl]
  have hne2 : ∀ i j : Fin 4, i ≠ j → ({i, j} : Finset (Fin 4)) ≠ Finset.univ := fun i j hij h ↦ by
    have := congrArg Finset.card h; rw [hc2 i j hij, Finset.card_univ, Fintype.card_fin] at this
    omega
  have hne3 : ∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l →
      ({i, j, l} : Finset (Fin 4)) ≠ Finset.univ := fun i j l hij hil hjl h ↦ by
    have := congrArg Finset.card h
    rw [hc3 i j l hij hil hjl, Finset.card_univ, Fintype.card_fin] at this; omega
  refine ⟨subsetEntropyBits_brunnianParityProb_singleton (by decide) b,
    fun i j hij ↦ by
      rw [subsetEntropyBits_brunnianParityProb_of_ne_univ b (hne2 i j hij), hc2 i j hij]; norm_num,
    fun i j l hij hil hjl ↦ by
      rw [subsetEntropyBits_brunnianParityProb_of_ne_univ b (hne3 i j l hij hil hjl),
        hc3 i j l hij hil hjl]; norm_num,
    by rw [subsetEntropyBits_brunnianParityProb_univ (by decide) b]; norm_num,
    subsetMutualInfoBits_brunnianParityProb_singleton (by decide) b,
    fun i j hij ↦ subsetMutualInfoBits_brunnianParityProb_of_ne_univ (by decide) b
      (by rw [hc2 i j hij]; decide) (hne2 i j hij),
    fun i j l hij hil hjl ↦ subsetMutualInfoBits_brunnianParityProb_of_ne_univ (by decide) b
      (by rw [hc3 i j l hij hil hjl]; decide) (hne3 i j l hij hil hjl),
    by rw [mutualInfoBits_brunnianParityProb (by decide) b]; norm_num,
    paperG1Bits_brunnianParityProb (by decide) b,
    fun i j hij ↦ subsetTotalCorrelationBits_brunnianParityProb_of_ne_univ (by decide) b
      (hne2 i j hij),
    fun i j l hij hil hjl ↦ subsetTotalCorrelationBits_brunnianParityProb_of_ne_univ (by decide) b
      (hne3 i j l hij hil hjl),
    totalCorrelationBits_brunnianParityProb (by decide) b,
    subsetInteractionInfoBits_brunnianParityProb_singleton (by decide) b,
    fun i j hij ↦ subsetInteractionInfoBits_brunnianParityProb_of_ne_univ (by decide) b
      (by rw [hc2 i j hij]; decide) (hne2 i j hij),
    fun i j l hij hil hjl ↦ subsetInteractionInfoBits_brunnianParityProb_of_ne_univ (by decide) b
      (by rw [hc3 i j l hij hil hjl]; decide) (hne3 i j l hij hil hjl),
    interactionInfoBits_brunnianParityProb (by decide) b⟩

end RepairedUniquenessAndProfile

end Papers.arxiv_2103_02002
