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

public import Papers.arxiv_2103_02002.GeneralKLinks

/-!
# Borromean 3-Links of Information

Formalization of Theorem 3.1 (*Borromean links of information*), the explicit atomic probability
tables, the complete `(H, I, G, J)` information profile, the ternary Borromean 3-link in base-3
logarithmic units (trits), and the 3-variable counterexample to the Section 1 strict `1 < k < n`
vanishing condition from Sections 1 and 3 of Pierre Baudot, *On Information Links*
(`arXiv:2103.02002v3`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2103.02002».vec3`, `Papers.«arxiv-2103.02002».vec3_def`: 3-tuple constructor on
  `Fin 3 → α`.
- `Papers.«arxiv-2103.02002».interactionInfoBits_fin_three_decomp`: decomposition of 3-way
  interaction information into pairwise total correlations, conditional entropy, and singleton
  entropy over arbitrary finite alphabets `Y : Fin 3 → Type*`.
- `Papers.«arxiv-2103.02002».borromeanThree_interactionInfoBits_ge_neg_singleton_entropy`,
  `Papers.«arxiv-2103.02002».borromeanThree_interactionInfoBits_ge_neg_one`,
  `Papers.«arxiv-2103.02002».borromeanThree_interactionInfoBits_eq_neg_one_iff`: unconditional
  lower bounds `-H(X_i) ≤ J_3(p)` (over arbitrary finite alphabets) and `-1 ≤ J_3(p)` (on
  `Fin 3 → Bool`), and exact characterization of the two chiral minima on the full 7-simplex
  `Fin 3 → Bool`.
- `Papers.«arxiv-2103.02002».brunnianParityProb_three_false_table`,
  `Papers.«arxiv-2103.02002».brunnianParityProb_three_true_table`,
  `Papers.«arxiv-2103.02002».brunnianParityProb_three_profile`: explicit atomic probability tables
  and complete `(H, I, G, J)` profile of the two binary Borromean 3-links.
- `exists_probDist_fin_three_forall_proper_subsetMutualInfoBits_eq_zero_and_not_mutuallyIndependent`
  witness on `Fin 3 → Bool` (`brunnianParityProb 3 false`) showing that vanishing of
  `subsetMutualInfoBits p S` for all `1 < S.card < Fintype.card (Fin 3)` does not imply mutual
  independence.
- `Papers.«arxiv-2103.02002».ternaryBorromeanProb`,
  `Papers.«arxiv-2103.02002».ternaryBorromeanProb_def`,
  `Papers.«arxiv-2103.02002».ternaryBorromeanProb_table`,
  `Papers.«arxiv-2103.02002».ternaryBorromeanProb_eq_zero_of_ne`,
  `Papers.«arxiv-2103.02002».isProbDist_ternaryBorromeanProb`,
  `Papers.«arxiv-2103.02002».marginalProb_ternaryBorromeanProb_singleton`,
  `Papers.«arxiv-2103.02002».marginalProb_ternaryBorromeanProb_pair`,
  `Papers.«arxiv-2103.02002».isSubtupleIndependent_ternaryBorromeanProb`,
  `Papers.«arxiv-2103.02002».bitsToTrits`, `Papers.«arxiv-2103.02002».bitsToTrits_def`,
  `Papers.«arxiv-2103.02002».ternaryBorromeanProb_trit_profile`,
  `Papers.«arxiv-2103.02002».ternaryBorromeanProb_trit_interactionInfoBits_ge_neg_one`: the
  ternary Borromean 3-link on `Fin 3 → Fin 3`, its uniform 1- and 2-variable marginals, pairwise
  independence, complete trit information profile, and unconditional `-1 ≤ J_3` / `I_3 ≤ 1` trit
  bounds showing `ternaryBorromeanProb` achieves the global ternary minimum.

## Source correspondence

In `paper1_GSI2021.tex`:
- Section 1 (line 46, mutual independence vs. `1 < k < n` vanishing):
  `exists_probDist_fin_three_forall_proper_subsetMutualInfoBits_eq_zero_and_not_mutuallyIndependent`
  (witness on `Fin 3 → Bool`).
- Section 3 (lines 114–121):
  - Theorem 3.1 (lines 116–118): `interactionInfoBits_fin_three_decomp`,
    `borromeanThree_interactionInfoBits_ge_neg_singleton_entropy`,
    `borromeanThree_interactionInfoBits_ge_neg_one`,
    `borromeanThree_interactionInfoBits_eq_neg_one_iff`, `brunnianParityProb_three_false_table`,
    `brunnianParityProb_three_true_table`.
  - Information profile of the two binary minima (line 119): `brunnianParityProb_three_profile`.
  - Ternary Borromean 3-link and trit information profile (line 120): `ternaryBorromeanProb`,
    `ternaryBorromeanProb_table`, `ternaryBorromeanProb_eq_zero_of_ne`,
    `isProbDist_ternaryBorromeanProb`, `marginalProb_ternaryBorromeanProb_singleton`,
    `marginalProb_ternaryBorromeanProb_pair`, `isSubtupleIndependent_ternaryBorromeanProb`,
    `bitsToTrits`, `ternaryBorromeanProb_trit_profile`,
    `ternaryBorromeanProb_trit_interactionInfoBits_ge_neg_one`.
-/

public section
noncomputable section

namespace Papers.arxiv_2103_02002

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

section BorromeanThreeLinks

private lemma brunnian_val_pos {k : ℕ} {b : Bool} {x : Fin k → Bool} (h : xorParity x = b) :
    brunnianParityProb k b x = 1 / (2 : ℝ) ^ (k - 1) := by
  rw [brunnianParityProb_def, ite_eq_left_iff.mpr fun h' ↦ False.elim (h' h)]

private lemma brunnian_val_zero {k : ℕ} {b : Bool} {x : Fin k → Bool} (h : xorParity x ≠ b) :
    brunnianParityProb k b x = 0 := by
  rw [brunnianParityProb_def, ite_eq_right_iff.mpr fun h' ↦ False.elim (h h')]

/-- Helper constructor for a 3-tuple `(a, b, c) : Fin 3 → α`. -/
@[expose] def vec3 {α : Type*} (a b c : α) : Fin 3 → α := ![a, b, c]

/-- Definitional unfolding of `vec3`. -/
lemma vec3_def {α : Type*} (a b c : α) : vec3 a b c = ![a, b, c] := by rfl

/-- For any `p : (∀ i : Fin 3, Y i) → ℝ` over finite alphabets `Y : Fin 3 → Type*` and
permutation `(i, j, l)` of `Fin 3`,
`interactionInfoBits p = G({i, j}) + G({i, l}) + (H(univ) - H({j, l})) - H({i})`. -/
theorem interactionInfoBits_fin_three_decomp {Y : Fin 3 → Type*}
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    (p : (∀ i : Fin 3, Y i) → ℝ) {i j l : Fin 3}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    interactionInfoBits p = subsetTotalCorrelationBits p {i, j} +
      subsetTotalCorrelationBits p {i, l} +
      (subsetEntropyBits p Finset.univ - subsetEntropyBits p {j, l}) -
      subsetEntropyBits p {i} := by
  have huniv : ({i, j, l} : Finset (Fin 3)) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    have hi_not : i ∉ ({j, l} : Finset (Fin 3)) := by simp [hij, hil]
    rw [Finset.card_insert_of_notMem hi_not, Finset.card_pair hjl, Fintype.card_fin]
  have hI3 : interactionInfoBits p = subsetMutualInfoBits p {i, j, l} := by
    rw [interactionInfoBits_def, subsetInteractionInfoBits_def, huniv, Finset.card_univ,
      Fintype.card_fin]; norm_num [mutualInfoBits_def]
  rw [hI3, subsetMutualInfoBits_triple p hij hil hjl, ← huniv, subsetTotalCorrelationBits_def,
    subsetTotalCorrelationBits_def, Finset.sum_pair hij, Finset.sum_pair hil]; ring

/-- Unconditional 3-variable lower bound on `interactionInfoBits p` (and upper bound on
`mutualInfoBits p`) in terms of any single-variable entropy `subsetEntropyBits p {i}`, over
arbitrary finite alphabets `Y : Fin 3 → Type*`. -/
theorem borromeanThree_interactionInfoBits_ge_neg_singleton_entropy
    {Y : Fin 3 → Type*} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    {p : (∀ i : Fin 3, Y i) → ℝ} (hp : IsProbDist p) (i : Fin 3) :
    -subsetEntropyBits p {i} ≤ interactionInfoBits p ∧
      mutualInfoBits p ≤ subsetEntropyBits p {i} := by
  have hex : ∀ x : Fin 3, ∃ j l : Fin 3, x ≠ j ∧ x ≠ l ∧ j ≠ l := by decide
  rcases hex i with ⟨j, l, hij, hil, hjl⟩
  have hJ : -subsetEntropyBits p {i} ≤ interactionInfoBits p := by
    have hd := interactionInfoBits_fin_three_decomp p hij hil hjl
    have htc1 := subsetTotalCorrelationBits_nonneg hp {i, j}
    have htc2 := subsetTotalCorrelationBits_nonneg hp {i, l}
    have hm := subsetEntropyBits_mono hp (Finset.subset_univ ({j, l} : Finset (Fin 3)))
    linarith
  have hI : mutualInfoBits p ≤ subsetEntropyBits p {i} := by
    have huniv : ({i, j, l} : Finset (Fin 3)) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      have hi_not : i ∉ ({j, l} : Finset (Fin 3)) := by simp [hij, hil]
      rw [Finset.card_insert_of_notMem hi_not, Finset.card_pair hjl, Fintype.card_fin]
    have hcomm : ({i, j, l} : Finset (Fin 3)) = insert l {i, j} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hl_not : l ∉ ({i, j} : Finset (Fin 3)) := by simp [hil.symm, hjl.symm]
    have hins := subsetMutualInfoBits_insert p ⟨i, Finset.mem_insert_self i {j}⟩ hl_not
    have hcond := condSubsetMutualInfoBits_pair_singleton_nonneg hp hij hil hjl
    have hpair := subsetMutualInfoBits_pair p hij
    have hmono := subsetEntropyBits_mono hp (Finset.subset_insert i ({j} : Finset (Fin 3)))
    rw [mutualInfoBits_def, ← huniv, hcomm, hins, hpair]
    linarith
  exact ⟨hJ, hI⟩

/-- **Unconditional global lower bound for 3-way interaction information on the 7-simplex**:
for every `p : (Fin 3 → Bool) → ℝ` with `IsProbDist p`, `-1 ≤ interactionInfoBits p` and
`-1 ≤ mutualInfoBits p`. -/
theorem borromeanThree_interactionInfoBits_ge_neg_one {p : (Fin 3 → Bool) → ℝ}
    (hp : IsProbDist p) : -1 ≤ interactionInfoBits p ∧ -1 ≤ mutualInfoBits p := by
  have hdecomp := interactionInfoBits_fin_three_decomp p
    (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
  have htc1 := subsetTotalCorrelationBits_nonneg hp {0, 1}
  have htc2 := subsetTotalCorrelationBits_nonneg hp {0, 2}
  have hmono := subsetEntropyBits_mono hp (Finset.subset_univ ({1, 2} : Finset (Fin 3)))
  have h1 := IsProbDist.subsetEntropyBits_singleton_le_one hp 0
  have hJ : -1 ≤ interactionInfoBits p := by linarith
  have hI : interactionInfoBits p = mutualInfoBits p := by
    rw [interactionInfoBits_eq_neg_one_pow_mul_mutualInfoBits, Fintype.card_fin]; norm_num
  exact ⟨hJ, hI ▸ hJ⟩

/-- **Unconditional Borromean 3-link rigidity on the full probability 7-simplex**:
for any probability distribution `p : (Fin 3 → Bool) → ℝ`, `interactionInfoBits p = -1` holds if
and only if `p = brunnianParityProb 3 false ∨ p = brunnianParityProb 3 true`. -/
theorem borromeanThree_interactionInfoBits_eq_neg_one_iff {p : (Fin 3 → Bool) → ℝ}
    (hp : IsProbDist p) :
    interactionInfoBits p = -1 ↔
      (p = brunnianParityProb 3 false ∨ p = brunnianParityProb 3 true) := by
  constructor
  · intro hJ
    have hstep : ∀ {i j l : Fin 3}, i ≠ j → i ≠ l → j ≠ l →
        subsetEntropyBits p {i} = 1 ∧ subsetTotalCorrelationBits p {i, j} = 0 :=
      fun {i j l} hij hil hjl ↦ by
        have hd := interactionInfoBits_fin_three_decomp p hij hil hjl
        have htc1 := subsetTotalCorrelationBits_nonneg hp {i, j}
        have htc2 := subsetTotalCorrelationBits_nonneg hp {i, l}
        have hm := subsetEntropyBits_mono hp (Finset.subset_univ ({j, l} : Finset (Fin 3)))
        have hs := IsProbDist.subsetEntropyBits_singleton_le_one hp i
        exact ⟨by linarith, by linarith⟩
    have hH1 : ∀ i : Fin 3, subsetEntropyBits p {i} = 1 := fun i ↦ by
      fin_cases i
      · exact (hstep (j := 1) (l := 2) (by decide) (by decide) (by decide)).1
      · exact (hstep (j := 0) (l := 2) (by decide) (by decide) (by decide)).1
      · exact (hstep (j := 0) (l := 1) (by decide) (by decide) (by decide)).1
    have hmarg1 : ∀ (i : Fin 3) (xS : ({i} : Finset (Fin 3)) → Bool),
        marginalProb p {i} xS = 1 / 2 :=
      fun i ↦ (IsProbDist.subsetEntropyBits_singleton_eq_one_iff hp i).mp (hH1 i)
    have hpair_tc : ∀ i j : Fin 3, i ≠ j → subsetTotalCorrelationBits p {i, j} = 0 :=
      fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;>
          first | exact False.elim (hij rfl) |
            exact (hstep hij (l := 2) (by decide) (by decide)).2 |
            exact (hstep hij (l := 1) (by decide) (by decide)).2 |
            exact (hstep hij (l := 0) (by decide) (by decide)).2
    have hind : IsSubtupleIndependent p := by
      intro S hSuniv xS
      have hScard : S.card < 3 := by
        have hle : S.card ≤ Fintype.card (Fin 3) := Finset.card_le_univ S
        rw [Fintype.card_fin] at hle
        exact lt_of_le_of_ne hle fun hEq ↦ hSuniv (Finset.eq_univ_of_card S (by simpa using hEq))
      simp_rw [hmarg1]; rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, one_div_pow]
      interval_cases hcard : S.card
      · obtain rfl := Finset.card_eq_zero.mp hcard; simp [marginalProb_empty, hp.sum_eq_one]
      · rcases Finset.card_eq_one.mp hcard with ⟨i, rfl⟩; simpa using hmarg1 i xS
      · rcases Finset.card_eq_two.mp hcard with ⟨i, j, hij, rfl⟩
        have htc_ij := hpair_tc i j hij
        rw [subsetTotalCorrelationBits_def, Finset.sum_pair hij, hH1 i, hH1 j] at htc_ij
        have hH_ij : subsetEntropyBits p {i, j} = 2 := by linarith
        have hcard4 : Fintype.card (({i, j} : Finset (Fin 3)) → Bool) = 4 := by
          rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Finset.card_pair hij]
          norm_num
        have hlog4 : Real.log (Fintype.card (({i, j} : Finset (Fin 3)) → Bool)) /
            Real.log 2 = 2 := by
          rw [hcard4, show (4 : ℕ) = 2 ^ 2 by rfl, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
            mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']; norm_num
        have hunif := (entropyBits_eq_log_card_iff (isProbDist_marginalProb hp {i, j})).mp
          (hH_ij.trans hlog4.symm) xS
        rw [hcard4] at hunif; norm_num at hunif ⊢; exact hunif
    exact (isSubtupleIndependent_and_interactionInfoBits_eq_neg_one_iff (by decide) hp).mp
      ⟨hind, hJ⟩
  · rintro (rfl | rfl) <;> exact interactionInfoBits_brunnianParityProb (by decide) _

/-- Explicit atomic probability table of `brunnianParityProb 3 false`. -/
theorem brunnianParityProb_three_false_table :
    brunnianParityProb 3 false (vec3 false false false) = 1 / 4 ∧
    brunnianParityProb 3 false (vec3 false false true) = 0 ∧
    brunnianParityProb 3 false (vec3 false true false) = 0 ∧
    brunnianParityProb 3 false (vec3 false true true) = 1 / 4 ∧
    brunnianParityProb 3 false (vec3 true false false) = 0 ∧
    brunnianParityProb 3 false (vec3 true false true) = 1 / 4 ∧
    brunnianParityProb 3 false (vec3 true true false) = 1 / 4 ∧
    brunnianParityProb 3 false (vec3 true true true) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | exact brunnian_val_zero (by decide) | (rw [brunnian_val_pos (by decide)]; norm_num)

/-- Explicit atomic probability table of `brunnianParityProb 3 true`. -/
theorem brunnianParityProb_three_true_table :
    brunnianParityProb 3 true (vec3 false false false) = 0 ∧
    brunnianParityProb 3 true (vec3 false false true) = 1 / 4 ∧
    brunnianParityProb 3 true (vec3 false true false) = 1 / 4 ∧
    brunnianParityProb 3 true (vec3 false true true) = 0 ∧
    brunnianParityProb 3 true (vec3 true false false) = 1 / 4 ∧
    brunnianParityProb 3 true (vec3 true false true) = 0 ∧
    brunnianParityProb 3 true (vec3 true true false) = 0 ∧
    brunnianParityProb 3 true (vec3 true true true) = 1 / 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | exact brunnian_val_zero (by decide) | (rw [brunnian_val_pos (by decide)]; norm_num)

/-- Complete information profile of the two binary Borromean 3-links `brunnianParityProb 3 b`. -/
theorem brunnianParityProb_three_profile (b : Bool) :
    (∀ i : Fin 3, subsetEntropyBits (brunnianParityProb 3 b) {i} = 1) ∧
    (∀ i j : Fin 3, i ≠ j → subsetEntropyBits (brunnianParityProb 3 b) {i, j} = 2) ∧
    subsetEntropyBits (brunnianParityProb 3 b) Finset.univ = 2 ∧
    (∀ i : Fin 3, subsetMutualInfoBits (brunnianParityProb 3 b) {i} = 1) ∧
    (∀ i j : Fin 3, i ≠ j → subsetMutualInfoBits (brunnianParityProb 3 b) {i, j} = 0) ∧
    mutualInfoBits (brunnianParityProb 3 b) = -1 ∧
    (∀ i : Fin 3, paperG1Bits (brunnianParityProb 3 b) i = 1) ∧
    (∀ i j : Fin 3, i ≠ j → subsetTotalCorrelationBits (brunnianParityProb 3 b) {i, j} = 0) ∧
    totalCorrelationBits (brunnianParityProb 3 b) = 1 ∧
    (∀ i : Fin 3, subsetInteractionInfoBits (brunnianParityProb 3 b) {i} = 1) ∧
    (∀ i j : Fin 3, i ≠ j → subsetInteractionInfoBits (brunnianParityProb 3 b) {i, j} = 0) ∧
    interactionInfoBits (brunnianParityProb 3 b) = -1 := by
  have hne : ∀ i j : Fin 3, i ≠ j → ({i, j} : Finset (Fin 3)) ≠ Finset.univ := fun i j hij hEq ↦ by
    have hcard := congrArg Finset.card hEq
    rw [Finset.card_pair hij, Finset.card_univ, Fintype.card_fin] at hcard; omega
  have hk1 : 1 ≤ 3 := by decide
  have hk2 : 2 ≤ 3 := by decide
  refine ⟨subsetEntropyBits_brunnianParityProb_singleton hk2 b,
    fun i j hij ↦ by
      rw [subsetEntropyBits_brunnianParityProb_of_ne_univ b (hne i j hij), Finset.card_pair hij]
      norm_num,
    by rw [subsetEntropyBits_brunnianParityProb_univ hk1 b]; norm_num,
    subsetMutualInfoBits_brunnianParityProb_singleton hk2 b,
    fun i j hij ↦ subsetMutualInfoBits_brunnianParityProb_of_ne_univ hk2 b
      (by rw [Finset.card_pair hij]; decide) (hne i j hij),
    by rw [mutualInfoBits_brunnianParityProb hk2 b]; norm_num,
    paperG1Bits_brunnianParityProb hk2 b,
    fun i j hij ↦ subsetTotalCorrelationBits_brunnianParityProb_of_ne_univ hk2 b (hne i j hij),
    totalCorrelationBits_brunnianParityProb hk2 b,
    subsetInteractionInfoBits_brunnianParityProb_singleton hk2 b,
    fun i j hij ↦ subsetInteractionInfoBits_brunnianParityProb_of_ne_univ hk2 b
      (by rw [Finset.card_pair hij]; decide) (hne i j hij),
    interactionInfoBits_brunnianParityProb hk2 b⟩

/-- Witness on `Fin 3 → Bool` (`brunnianParityProb 3 false`) showing that vanishing of
`subsetMutualInfoBits p S` for all subsets `S` with `1 < S.card ∧ S.card < Fintype.card (Fin 3)`
does not imply mutual independence (`totalCorrelationBits p = 0` or product factorization):
in Section 1 (line 46), mutual independence requires vanishing over `1 < |S| ≤ n` rather than
strict `1 < k < n`. -/
theorem
    exists_probDist_fin_three_forall_proper_subsetMutualInfoBits_eq_zero_and_not_mutuallyIndependent
    : ∃ p : (Fin 3 → Bool) → ℝ, IsProbDist p ∧
      (∀ S : Finset (Fin 3), 1 < S.card ∧ S.card < Fintype.card (Fin 3) →
        subsetMutualInfoBits p S = 0) ∧
      totalCorrelationBits p ≠ 0 ∧
      ¬ (∀ x : Fin 3 → Bool,
        p x = ∏ i : Fin 3, marginalProb p {i} (Finset.restrict {i} x)) := by
  refine ⟨brunnianParityProb 3 false, isProbDist_brunnianParityProb (by decide) false, ?_, ?_, ?_⟩
  · intro S ⟨hS1, hSlt⟩
    have hSuniv : S ≠ Finset.univ := fun hEq ↦ by
      rw [hEq, Finset.card_univ] at hSlt
      exact lt_irrefl _ hSlt
    exact subsetMutualInfoBits_brunnianParityProb_of_ne_univ (by decide) false hS1 hSuniv
  · rw [totalCorrelationBits_brunnianParityProb (by decide) false]
    norm_num
  · intro hfac
    have htot : totalCorrelationBits (brunnianParityProb 3 false) = 0 :=
      (totalCorrelationBits_eq_zero_iff (isProbDist_brunnianParityProb (by decide) false)).mpr hfac
    rw [totalCorrelationBits_brunnianParityProb (by decide) false] at htot
    norm_num at htot

/-- The ternary Borromean 3-link probability distribution on `Fin 3 → Fin 3`. -/
def ternaryBorromeanProb (x : Fin 3 → Fin 3) : ℝ :=
  if x 1 = x 0 + x 2 then (1 : ℝ) / 9 else 0

/-- Definitional unfolding of `ternaryBorromeanProb`. -/
lemma ternaryBorromeanProb_def (x : Fin 3 → Fin 3) :
    ternaryBorromeanProb x = if x 1 = x 0 + x 2 then (1 : ℝ) / 9 else 0 := by rfl

/-- Explicit verification of the 9 nonzero atomic probabilities ($= 1/9$) of
`ternaryBorromeanProb`. -/
theorem ternaryBorromeanProb_table :
    ternaryBorromeanProb (vec3 0 0 0) = 1 / 9 ∧ ternaryBorromeanProb (vec3 1 1 0) = 1 / 9 ∧
    ternaryBorromeanProb (vec3 2 2 0) = 1 / 9 ∧ ternaryBorromeanProb (vec3 0 1 1) = 1 / 9 ∧
    ternaryBorromeanProb (vec3 1 2 1) = 1 / 9 ∧ ternaryBorromeanProb (vec3 2 0 1) = 1 / 9 ∧
    ternaryBorromeanProb (vec3 0 2 2) = 1 / 9 ∧ ternaryBorromeanProb (vec3 1 0 2) = 1 / 9 ∧
    ternaryBorromeanProb (vec3 2 1 2) = 1 / 9 := by
  simp only [ternaryBorromeanProb_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact ite_eq_left_iff.mpr fun h ↦ False.elim (h (by decide))

/-- Every remaining atomic probability of `ternaryBorromeanProb` (`x 1 ≠ x 0 + x 2`) vanishes. -/
theorem ternaryBorromeanProb_eq_zero_of_ne {x : Fin 3 → Fin 3} (hx : x 1 ≠ x 0 + x 2) :
    ternaryBorromeanProb x = 0 := by
  rw [ternaryBorromeanProb_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hx h)]

/-- `ternaryBorromeanProb` is a valid probability distribution on `Fin 3 → Fin 3`. -/
theorem isProbDist_ternaryBorromeanProb : IsProbDist ternaryBorromeanProb := by
  refine ⟨fun x ↦ by rw [ternaryBorromeanProb_def]; split_ifs <;> positivity, ?_⟩
  simp only [ternaryBorromeanProb_def, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun x : Fin 3 → Fin 3 ↦ x 1 = x 0 + x 2)).card = 9 := by
    decide
  rw [hcard]; norm_num

/-- Every 1-variable marginal of `ternaryBorromeanProb` is uniform ($= 1/3$). -/
theorem marginalProb_ternaryBorromeanProb_singleton (i : Fin 3)
    (xS : ({i} : Finset (Fin 3)) → Fin 3) :
    marginalProb ternaryBorromeanProb {i} xS = 1 / 3 := by
  rw [marginalProb_def]
  simp only [ternaryBorromeanProb_def, ← Finset.sum_filter, Finset.filter_filter,
    Finset.sum_const, nsmul_eq_mul]
  let c : Fin 3 := xS ⟨i, Finset.mem_singleton_self i⟩
  have hfilt : Finset.univ.filter (fun x : Fin 3 → Fin 3 ↦
      ({i} : Finset (Fin 3)).restrict x = xS ∧ x 1 = x 0 + x 2) =
    Finset.univ.filter (fun x : Fin 3 → Fin 3 ↦ x i = c ∧ x 1 = x 0 + x 2) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_congr_left_iff]; intro _
    exact ⟨fun h ↦ congrFun h ⟨i, Finset.mem_singleton_self i⟩,
      fun h ↦ by funext ⟨j, hj⟩; obtain rfl := Finset.mem_singleton.mp hj; exact h⟩
  have hcard : (Finset.univ.filter (fun x : Fin 3 → Fin 3 ↦
      x i = c ∧ x 1 = x 0 + x 2)).card = 3 := by revert c i; decide
  rw [hfilt, hcard]; norm_num

/-- Every 2-variable marginal of `ternaryBorromeanProb` is uniform ($= 1/9$). -/
theorem marginalProb_ternaryBorromeanProb_pair {i j : Fin 3} (hij : i ≠ j)
    (xS : ({i, j} : Finset (Fin 3)) → Fin 3) :
    marginalProb ternaryBorromeanProb {i, j} xS = 1 / 9 := by
  rw [marginalProb_def]
  simp only [ternaryBorromeanProb_def, ← Finset.sum_filter, Finset.filter_filter,
    Finset.sum_const, nsmul_eq_mul]
  let ci : Fin 3 := xS ⟨i, Finset.mem_insert_self i {j}⟩
  let cj : Fin 3 := xS ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩
  have hfilt : (Finset.univ.filter (fun x : Fin 3 → Fin 3 ↦
      ({i, j} : Finset (Fin 3)).restrict x = xS ∧ x 1 = x 0 + x 2)) =
    (Finset.univ.filter (fun x : Fin 3 → Fin 3 ↦ x i = ci ∧ x j = cj ∧ x 1 = x 0 + x 2)) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨h, h2⟩ ↦ ⟨congrFun h ⟨i, Finset.mem_insert_self i {j}⟩,
      congrFun h ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩, h2⟩,
      fun ⟨hi, hj, h2⟩ ↦ ⟨?_, h2⟩⟩
    funext ⟨l, hl⟩; rcases Finset.mem_insert.mp hl with rfl | hlj
    · exact hi
    · obtain rfl := Finset.mem_singleton.mp hlj; exact hj
  have hcard : (Finset.univ.filter (fun x : Fin 3 → Fin 3 ↦
      x i = ci ∧ x j = cj ∧ x 1 = x 0 + x 2)).card = 1 := by revert ci cj hij i j; decide
  rw [hfilt, hcard]; norm_num

/-- `ternaryBorromeanProb` is subtuple-independent (pairwise independent). -/
theorem isSubtupleIndependent_ternaryBorromeanProb :
    IsSubtupleIndependent ternaryBorromeanProb := by
  intro S hSuniv xS
  have hScard : S.card < 3 := by
    have hle : S.card ≤ Fintype.card (Fin 3) := Finset.card_le_univ S
    rw [Fintype.card_fin] at hle
    exact lt_of_le_of_ne hle fun hEq ↦ hSuniv (Finset.eq_univ_of_card S (by simpa using hEq))
  simp_rw [marginalProb_ternaryBorromeanProb_singleton]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  interval_cases hcard : S.card
  · obtain rfl := Finset.card_eq_zero.mp hcard
    simp [marginalProb_empty, isProbDist_ternaryBorromeanProb.sum_eq_one]
  · rcases Finset.card_eq_one.mp hcard with ⟨i, rfl⟩
    simpa using marginalProb_ternaryBorromeanProb_singleton i xS
  · rcases Finset.card_eq_two.mp hcard with ⟨i, j, hij, rfl⟩
    rw [marginalProb_ternaryBorromeanProb_pair hij xS]; norm_num

/-- Scaling factor converting base-2 information (bits) into base-3 information (trits). -/
def bitsToTrits (v : ℝ) : ℝ := v * (Real.log 2 / Real.log 3)

/-- Definitional unfolding of `bitsToTrits`. -/
lemma bitsToTrits_def (v : ℝ) : bitsToTrits v = v * (Real.log 2 / Real.log 3) := by rfl

/-- Complete base-3 (trit) information profile of `ternaryBorromeanProb`. -/
theorem ternaryBorromeanProb_trit_profile :
    (∀ i : Fin 3, bitsToTrits (subsetEntropyBits ternaryBorromeanProb {i}) = 1) ∧
    (∀ i j : Fin 3, i ≠ j → bitsToTrits (subsetEntropyBits ternaryBorromeanProb {i, j}) = 2) ∧
    bitsToTrits (subsetEntropyBits ternaryBorromeanProb Finset.univ) = 2 ∧
    (∀ i : Fin 3, bitsToTrits (subsetMutualInfoBits ternaryBorromeanProb {i}) = 1) ∧
    (∀ i j : Fin 3, i ≠ j → subsetMutualInfoBits ternaryBorromeanProb {i, j} = 0) ∧
    bitsToTrits (mutualInfoBits ternaryBorromeanProb) = -1 ∧
    (∀ i : Fin 3, bitsToTrits (paperG1Bits ternaryBorromeanProb i) = 1) ∧
    (∀ i j : Fin 3, i ≠ j → subsetTotalCorrelationBits ternaryBorromeanProb {i, j} = 0) ∧
    bitsToTrits (totalCorrelationBits ternaryBorromeanProb) = 1 ∧
    (∀ i : Fin 3, bitsToTrits (subsetInteractionInfoBits ternaryBorromeanProb {i}) = 1) ∧
    (∀ i j : Fin 3, i ≠ j → subsetInteractionInfoBits ternaryBorromeanProb {i, j} = 0) ∧
    bitsToTrits (interactionInfoBits ternaryBorromeanProb) = -1 := by
  have hlog2 : (Real.log 2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hlog3 : (Real.log 3 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hp := isProbDist_ternaryBorromeanProb
  have h1 : bitsToTrits (Real.log 3 / Real.log 2) = 1 := by
    rw [bitsToTrits_def]; field_simp [hlog2, hlog3]
  have h2 : bitsToTrits (2 * (Real.log 3 / Real.log 2)) = 2 := by
    rw [bitsToTrits_def]; field_simp [hlog2, hlog3]
  have hneg : bitsToTrits (-(Real.log 3 / Real.log 2)) = -1 := by
    rw [bitsToTrits_def]; field_simp [hlog2, hlog3]
  have hH1 : ∀ i : Fin 3,
      subsetEntropyBits ternaryBorromeanProb {i} = Real.log 3 / Real.log 2 := fun i ↦ by
    rw [subsetEntropyBits_def]
    have hmarg : marginalProb ternaryBorromeanProb {i} = fun _ ↦ (1 : ℝ) / 3 :=
      funext (marginalProb_ternaryBorromeanProb_singleton i)
    have hcard : Fintype.card (({i} : Finset (Fin 3)) → Fin 3) = 3 := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Finset.card_singleton, pow_one]
    rw [hmarg, entropyBits_def, infoConst_def, Finset.sum_const, Finset.card_univ, hcard,
      nsmul_eq_mul, one_div, Real.log_inv]; field_simp [hlog2]; ring
  have hH2 : ∀ i j : Fin 3, i ≠ j →
      subsetEntropyBits ternaryBorromeanProb {i, j} = 2 * (Real.log 3 / Real.log 2) :=
    fun i j hij ↦ by
      have hne : ({i, j} : Finset (Fin 3)) ≠ Finset.univ := fun hEq ↦ by
        have hcard := congrArg Finset.card hEq
        rw [Finset.card_pair hij, Finset.card_univ, Fintype.card_fin] at hcard; omega
      rw [IsProbDist.subsetEntropyBits_eq_sum_singleton_of_isSubtupleIndependent hp
        isSubtupleIndependent_ternaryBorromeanProb hne, Finset.sum_pair hij, hH1 i, hH1 j]; ring
  have hH3 : subsetEntropyBits ternaryBorromeanProb Finset.univ =
      2 * (Real.log 3 / Real.log 2) := by
    rw [subsetEntropyBits_univ, entropyBits_def, infoConst_def]
    have hterm : ∀ x : Fin 3 → Fin 3,
        ternaryBorromeanProb x * Real.log (ternaryBorromeanProb x) =
          if x 1 = x 0 + x 2 then ((1 : ℝ) / 9) * Real.log ((1 : ℝ) / 9) else 0 := fun x ↦ by
      rw [ternaryBorromeanProb_def]; split_ifs <;> simp
    simp only [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun x : Fin 3 → Fin 3 ↦ x 1 = x 0 + x 2)).card = 9 := by
      decide
    rw [hcard, show (9 : ℝ) = 3 ^ 2 by norm_num, one_div, Real.log_inv, Real.log_pow]
    field_simp [hlog2]; ring
  have hI2 : ∀ i j : Fin 3, i ≠ j → subsetMutualInfoBits ternaryBorromeanProb {i, j} = 0 :=
    fun i j hij ↦ by rw [subsetMutualInfoBits_pair _ hij, hH1 i, hH1 j, hH2 i j hij]; ring
  have hJ3 : interactionInfoBits ternaryBorromeanProb = -(Real.log 3 / Real.log 2) := by
    rw [IsProbDist.interactionInfoBits_eq_of_isSubtupleIndependent isProbDist_ternaryBorromeanProb
        isSubtupleIndependent_ternaryBorromeanProb (by decide), hH3,
      Fin.sum_univ_three, hH1 0, hH1 1, hH1 2]; ring
  have hI3 : mutualInfoBits ternaryBorromeanProb = -(Real.log 3 / Real.log 2) := by
    have h := interactionInfoBits_eq_neg_one_pow_mul_mutualInfoBits ternaryBorromeanProb
    rw [Fintype.card_fin] at h; norm_num at h; linarith
  have hG3 : totalCorrelationBits ternaryBorromeanProb = Real.log 3 / Real.log 2 := by
    rw [totalCorrelationBits_def, subsetTotalCorrelationBits_def, Fin.sum_univ_three,
      hH1 0, hH1 1, hH1 2, hH3]; ring
  refine ⟨fun i ↦ by rw [hH1 i, h1], fun i j hij ↦ by rw [hH2 i j hij, h2], by rw [hH3, h2],
    fun i ↦ by rw [subsetMutualInfoBits_singleton, hH1 i, h1], hI2, by rw [hI3, hneg],
    fun i ↦ by rw [paperG1Bits_def, hH1 i, h1],
    fun i j hij ↦ by
      rw [subsetTotalCorrelationBits_def, Finset.sum_pair hij, hH1 i, hH1 j, hH2 i j hij]; ring,
    by rw [hG3, h1], fun i ↦ by simp [subsetInteractionInfoBits_def, hH1 i, h1],
    fun i j hij ↦ by rw [subsetInteractionInfoBits_def, hI2 i j hij, mul_zero], by rw [hJ3, hneg]⟩

/-- Unconditional lower bound `-1 ≤ bitsToTrits (interactionInfoBits p)` and upper bound
`bitsToTrits (mutualInfoBits p) ≤ 1` in trits for every probability distribution
`p : (Fin 3 → Fin 3) → ℝ` on ternary 3-tuples. -/
theorem ternaryBorromeanProb_trit_interactionInfoBits_ge_neg_one
    {p : (Fin 3 → Fin 3) → ℝ} (hp : IsProbDist p) :
    -1 ≤ bitsToTrits (interactionInfoBits p) ∧ bitsToTrits (mutualInfoBits p) ≤ 1 := by
  have h0 := borromeanThree_interactionInfoBits_ge_neg_singleton_entropy hp 0
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog2 : (Real.log 2 : ℝ) ≠ 0 := hlog2_pos.ne'
  have hlog3 : (Real.log 3 : ℝ) ≠ 0 := hlog3_pos.ne'
  have hcard : Fintype.card (({0} : Finset (Fin 3)) → Fin 3) = 3 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Finset.card_singleton, pow_one]
  have hH0 : subsetEntropyBits p {0} ≤ Real.log 3 / Real.log 2 := by
    rw [subsetEntropyBits_def]
    simpa [hcard] using entropyBits_le_log_card (isProbDist_marginalProb hp {0})
  have hpos : 0 ≤ Real.log 2 / Real.log 3 := (div_pos hlog2_pos hlog3_pos).le
  have hJ_lb : -(Real.log 3 / Real.log 2) ≤ interactionInfoBits p := by linarith
  have hI_ub : mutualInfoBits p ≤ Real.log 3 / Real.log 2 := by linarith
  refine ⟨?_, ?_⟩
  · rw [bitsToTrits_def]
    have hmul := mul_le_mul_of_nonneg_right hJ_lb hpos
    have hid : -(Real.log 3 / Real.log 2) * (Real.log 2 / Real.log 3) = -1 := by
      field_simp [hlog2, hlog3]
    linarith
  · rw [bitsToTrits_def]
    have hmul := mul_le_mul_of_nonneg_right hI_ub hpos
    have hid : (Real.log 3 / Real.log 2) * (Real.log 2 / Real.log 3) = 1 := by
      field_simp [hlog2, hlog3]
    linarith

end BorromeanThreeLinks

end Papers.arxiv_2103_02002
