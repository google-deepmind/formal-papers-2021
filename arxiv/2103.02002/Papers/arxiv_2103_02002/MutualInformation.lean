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

public import Papers.arxiv_2103_02002.InformationFunctions

/-!
# Multivariate Mutual Information (Co-Information) and Möbius Inversion

Formalization of combinatorial inclusion–exclusion identities on finite powersets, multivariate
mutual information (co-information) $I_k$, odd/even marginal log-ratio formulas, and dual Möbius
inversion recovering subset entropy $H_n$ from co-information $I_k$ from Section 2 of Pierre Baudot,
*On Information Links* (`arXiv:2103.02002v3`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2103.02002».sum_powerset_erase_empty_insert`,
  `Papers.«arxiv-2103.02002».sum_powerset_erase_empty_pair`,
  `Papers.«arxiv-2103.02002».sum_powerset_erase_empty_neg_one_pow_card_sub_one`,
  `Papers.«arxiv-2103.02002».sum_powerset_neg_one_pow_card`,
  `Papers.«arxiv-2103.02002».sum_powerset_erase_empty_eq_sum_Icc_powersetCard`: combinatorial
  inclusion–exclusion and fiberwise level-grouping lemmas on finite powersets.
- `Papers.«arxiv-2103.02002».subsetMutualInfoBits`,
  `Papers.«arxiv-2103.02002».mutualInfoBits`: subset and full-system multivariate mutual
  information (co-information) $I_k$ in bits.
- `Papers.«arxiv-2103.02002».subsetMutualInfoBits_eq_alternating_sum`,
  `Papers.«arxiv-2103.02002».mutualInfoBits_eq_alternating_sum`,
  `Papers.«arxiv-2103.02002».subsetMutualInfoBits_singleton`,
  `Papers.«arxiv-2103.02002».subsetMutualInfoBits_pair`,
  `Papers.«arxiv-2103.02002».subsetMutualInfoBits_triple`: level-grouped alternating sum and
  low-order expansions ($k = 1, 2, 3$) for co-information.
- `Papers.«arxiv-2103.02002».subsetMutualInfoBits_eq_log_ratio`,
  `Papers.«arxiv-2103.02002».subsetMutualInfoBits_eq_log_ratio_sum`,
  `Papers.«arxiv-2103.02002».subsetMutualInfoBits_pair_eq_log_ratio`,
  `Papers.«arxiv-2103.02002».subsetMutualInfoBits_triple_eq_log_ratio`: odd/even marginal log-ratio
  product formulas for co-information.
- `Papers.«arxiv-2103.02002».subsetEntropyBits_eq_alternating_sum_mutualInfo_of_nonempty`,
  `Papers.«arxiv-2103.02002».subsetEntropyBits_eq_alternating_sum_mutualInfo`,
  `Papers.«arxiv-2103.02002».subsetEntropyBits_eq_level_alternating_sum_mutualInfo_of_nonempty`,
  `Papers.«arxiv-2103.02002».subsetEntropyBits_eq_level_alternating_sum_mutualInfo`: dual
  inclusion–exclusion (Möbius inversion) expressing subset entropy in terms of co-information.

## Source correspondence

In `paper1_GSI2021.tex`:
- Section 2, `\label{n-mutual information}` (lines 68–72): `subsetMutualInfoBits`,
  `mutualInfoBits`, `subsetMutualInfoBits_eq_log_ratio`, `subsetMutualInfoBits_eq_log_ratio_sum`,
  `subsetMutualInfoBits_pair_eq_log_ratio`, `subsetMutualInfoBits_triple_eq_log_ratio`.
- Section 2, `\label{Alternated sums of information}` (lines 73–76):
  `subsetMutualInfoBits_eq_alternating_sum`, `mutualInfoBits_eq_alternating_sum`,
  `subsetMutualInfoBits_singleton`, `subsetMutualInfoBits_pair`, `subsetMutualInfoBits_triple`.
- Section 2, `\label{Alternated sums of entropy}` (lines 77–80):
  `subsetEntropyBits_eq_alternating_sum_mutualInfo_of_nonempty`,
  `subsetEntropyBits_eq_alternating_sum_mutualInfo`,
  `subsetEntropyBits_eq_level_alternating_sum_mutualInfo_of_nonempty`,
  `subsetEntropyBits_eq_level_alternating_sum_mutualInfo`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_02002

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

/-! ### Part 1: Combinatorial Inclusion–Exclusion Helpers -/

section CombinatorialHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- Inserting a fresh element `a ∉ T` splits a sum over nonempty subsets of `insert a T`. -/
lemma sum_powerset_erase_empty_insert {β : Type*} [AddCommMonoid β] (f : Finset ι → β)
    {T : Finset ι} {a : ι} (ha : a ∉ T) :
    (∑ S ∈ (insert a T).powerset.erase ∅, f S) =
      f {a} + (∑ S ∈ T.powerset.erase ∅, f S) + (∑ S ∈ T.powerset.erase ∅, f (insert a S)) := by
  have h1 : (insert a T).powerset = T.powerset ∪ T.powerset.image (insert a) :=
    Finset.powerset_insert T a
  have hdisj : Disjoint (T.powerset.erase ∅) ((T.powerset.erase ∅).image (insert a)) := by
    rw [Finset.disjoint_left]; intro S hS himg
    rcases Finset.mem_image.mp himg with ⟨U, _, rfl⟩
    exact ha (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hS) (Finset.mem_insert_self a U))
  have ha_not_mem1 : ({a} : Finset ι) ∉ T.powerset.erase ∅ := fun h ↦
    ha (Finset.mem_powerset.mp (Finset.mem_of_mem_erase h) (Finset.mem_singleton_self a))
  have ha_not_mem2 : ({a} : Finset ι) ∉ (T.powerset.erase ∅).image (insert a) := by
    intro himg; rcases Finset.mem_image.mp himg with ⟨U, hU, hUa⟩
    apply (Finset.mem_erase.mp hU).1; ext x; simp only [Finset.notMem_empty, iff_false]; intro hxU
    have hxa : x = a := Finset.mem_singleton.mp (hUa ▸ Finset.mem_insert_of_mem hxU)
    subst hxa; exact ha (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hU) hxU)
  have hset : (insert a T).powerset.erase ∅ =
      insert ({a} : Finset ι) ((T.powerset.erase ∅) ∪ (T.powerset.erase ∅).image (insert a)) := by
    ext S
    simp only [Finset.mem_erase, h1, Finset.mem_union, Finset.mem_powerset, Finset.mem_image,
      Finset.mem_insert]
    constructor
    · rintro ⟨hne, hST | ⟨U, hUT, rfl⟩⟩
      · exact Or.inr (Or.inl ⟨hne, hST⟩)
      · by_cases hU0 : U = ∅ <;> [ (subst hU0; exact Or.inl rfl);
          exact Or.inr (Or.inr ⟨U, ⟨hU0, hUT⟩, rfl⟩) ]
    · rintro (rfl | ⟨hne, hST⟩ | ⟨U, ⟨hU0, hUT⟩, rfl⟩)
      · exact ⟨Finset.singleton_ne_empty a, Or.inr ⟨∅, Finset.empty_subset T, rfl⟩⟩
      · exact ⟨hne, Or.inl hST⟩
      · exact ⟨Finset.insert_ne_empty a U, Or.inr ⟨U, hUT, rfl⟩⟩
  have hinj : Set.InjOn (insert a) (T.powerset.erase ∅ : Set (Finset ι)) := by
    intro U₁ hU₁ U₂ hU₂ hEq
    have h1not : a ∉ U₁ := fun h ↦ ha (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hU₁) h)
    have h2not : a ∉ U₂ := fun h ↦ ha (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hU₂) h)
    simpa [Finset.erase_insert h1not, Finset.erase_insert h2not] using congrArg (·.erase a) hEq
  rw [hset, Finset.sum_insert (Finset.notMem_union.mpr ⟨ha_not_mem1, ha_not_mem2⟩),
    Finset.sum_union hdisj, Finset.sum_image hinj, add_assoc]

omit [Fintype ι] in
private lemma sum_powerset_erase_empty_singleton {β : Type*} [AddCommMonoid β] (f : Finset ι → β)
    (i : ι) : (∑ S ∈ ({i} : Finset ι).powerset.erase ∅, f S) = f {i} := by
  have hins : ({i} : Finset ι) = insert i ∅ := rfl
  rw [hins, sum_powerset_erase_empty_insert f (Finset.notMem_empty i)]; simp

omit [Fintype ι] in
/-- Sum over nonempty subsets of a two-element finset `{i, j}` with `i ≠ j`. -/
lemma sum_powerset_erase_empty_pair {β : Type*} [AddCommMonoid β] (f : Finset ι → β)
    {i j : ι} (hij : i ≠ j) :
    (∑ S ∈ ({i, j} : Finset ι).powerset.erase ∅, f S) = f {i} + f {j} + f {i, j} := by
  have hij_not : i ∉ ({j} : Finset ι) := by simp [hij]
  rw [sum_powerset_erase_empty_insert f hij_not, sum_powerset_erase_empty_singleton,
    sum_powerset_erase_empty_singleton]

omit [Fintype ι] in
private lemma sum_powerset_erase_empty_triple (f : Finset ι → ℝ) {i j k : ι} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) :
    (∑ S ∈ ({i, j, k} : Finset ι).powerset.erase ∅, f S) =
      f {i} + f {j} + f {k} + f {i, j} + f {i, k} + f {j, k} + f {i, j, k} := by
  have hi_not : i ∉ ({j, k} : Finset ι) := by simp [hij, hik]
  rw [sum_powerset_erase_empty_insert f hi_not, sum_powerset_erase_empty_pair f hjk,
    sum_powerset_erase_empty_pair (fun S ↦ f (insert i S)) hjk]; ring

omit [Fintype ι] in
/-- Alternating sum of `(-1) ^ (S.card - 1)` over nonempty subsets of a nonempty finset `T`. -/
lemma sum_powerset_erase_empty_neg_one_pow_card_sub_one {T : Finset ι} (hT : T.Nonempty) :
    (∑ S ∈ T.powerset.erase ∅, (-1 : ℝ) ^ (S.card - 1)) = 1 := by
  rcases hT with ⟨a, haT⟩
  rw [← Finset.insert_erase haT,
    sum_powerset_erase_empty_insert (fun S ↦ (-1 : ℝ) ^ (S.card - 1)) (Finset.notMem_erase a T)]
  have hcancel : (∑ S ∈ (T.erase a).powerset.erase ∅, (-1 : ℝ) ^ ((insert a S).card - 1)) =
      -(∑ S ∈ (T.erase a).powerset.erase ∅, (-1 : ℝ) ^ (S.card - 1)) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun S hS ↦ ?_
    have haS : a ∉ S := fun h ↦
      (Finset.notMem_erase a T) (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hS) h)
    have hcard : 1 ≤ S.card :=
      Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1)
    rw [Finset.card_insert_of_notMem haS, Nat.add_sub_cancel]
    conv_lhs => rw [← Nat.sub_add_cancel hcard, pow_succ, mul_neg_one]
  rw [hcancel, Finset.card_singleton, Nat.sub_self, pow_zero]; ring

omit [Fintype ι] in
/-- Alternating sum of `(-1) ^ W.card` over all subsets of `A`. -/
lemma sum_powerset_neg_one_pow_card (A : Finset ι) :
    (∑ W ∈ A.powerset, (-1 : ℝ) ^ W.card) = if A = ∅ then 1 else 0 := by
  by_cases hA : A = ∅
  · subst hA; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hA h),
      ← Finset.insert_erase (Finset.empty_mem_powerset A),
      Finset.sum_insert (Finset.notMem_erase ∅ A.powerset), Finset.card_empty, pow_zero]
    have hneg : (∑ W ∈ A.powerset.erase ∅, (-1 : ℝ) ^ W.card) =
        -(∑ W ∈ A.powerset.erase ∅, (-1 : ℝ) ^ (W.card - 1)) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun W hW ↦ ?_
      have hcard : 1 ≤ W.card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hW).1)
      conv_lhs => rw [← Nat.sub_add_cancel hcard, pow_succ, mul_neg_one]
    rw [hneg,
      sum_powerset_erase_empty_neg_one_pow_card_sub_one (Finset.nonempty_iff_ne_empty.mpr hA),
      add_neg_cancel]

omit [Fintype ι] in
/-- Level-grouped fiberwise decomposition of a weighted sum over nonempty subsets of `T`. -/
lemma sum_powerset_erase_empty_eq_sum_Icc_powersetCard (g : ℕ → ℝ) (f : Finset ι → ℝ)
    (T : Finset ι) :
    (∑ S ∈ T.powerset.erase ∅, g S.card * f S) =
      ∑ i ∈ Finset.Icc 1 T.card, g i * ∑ S ∈ T.powersetCard i, f S := by
  have hmaps : ∀ S ∈ T.powerset.erase ∅, S.card ∈ Finset.Icc 1 T.card := fun S hS ↦ by
    rw [Finset.mem_Icc]
    exact ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1),
      Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hS))⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hfilt : (T.powerset.erase ∅).filter (fun S ↦ S.card = i) = T.powersetCard i := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset, Finset.mem_powersetCard]
    refine ⟨fun ⟨⟨_, hST⟩, hcard⟩ ↦ ⟨hST, hcard⟩, fun ⟨hST, hcard⟩ ↦ ⟨⟨?_, hST⟩, hcard⟩⟩
    rintro rfl; simp only [Finset.card_empty] at hcard; omega
  rw [Finset.mul_sum, ← hfilt]
  exact Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]

omit [Fintype ι] in
private lemma sum_powerset_erase_empty_alternating_dual (f : Finset ι → ℝ) (T : Finset ι) :
    (∑ U ∈ T.powerset.erase ∅, (-1 : ℝ) ^ (U.card - 1) *
      ∑ S ∈ U.powerset.erase ∅, (-1 : ℝ) ^ (S.card - 1) * f S) =
    if T = ∅ then 0 else f T := by
  have hinner : ∀ U ∈ T.powerset.erase ∅,
      (-1 : ℝ) ^ (U.card - 1) * (∑ S ∈ U.powerset.erase ∅, (-1 : ℝ) ^ (S.card - 1) * f S) =
        ∑ S ∈ T.powerset.erase ∅,
          if S ⊆ U then (-1 : ℝ) ^ (U.card - 1) * (-1 : ℝ) ^ (S.card - 1) * f S else 0 := by
    intro U hU
    have hUT : U ⊆ T := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hU)
    have hsub : U.powerset.erase ∅ = (T.powerset.erase ∅).filter (fun S ↦ S ⊆ U) := by
      ext S; simp only [Finset.mem_erase, Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun ⟨hne, hSU⟩ ↦ ⟨⟨hne, hSU.trans hUT⟩, hSU⟩, fun ⟨⟨hne, _⟩, hSU⟩ ↦ ⟨hne, hSU⟩⟩
    rw [Finset.mul_sum, hsub, Finset.sum_filter]
    exact Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  have hS : ∀ S ∈ T.powerset.erase ∅,
      (∑ U ∈ T.powerset.erase ∅,
        if S ⊆ U then (-1 : ℝ) ^ (U.card - 1) * (-1 : ℝ) ^ (S.card - 1) * f S else 0) =
      if S = T then f T else 0 := by
    intro S hS
    have hST : S ⊆ T := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hS)
    have hSne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
    have hScard : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    have hbij : (∑ U ∈ T.powerset.erase ∅ with S ⊆ U,
        (-1 : ℝ) ^ (U.card - 1) * (-1 : ℝ) ^ (S.card - 1)) =
        ∑ W ∈ (T \ S).powerset, (-1 : ℝ) ^ W.card := by
      refine Finset.sum_bij' (fun U _ ↦ U \ S) (fun W _ ↦ S ∪ W) ?_ ?_ ?_ ?_ ?_
      · intro U hU; rw [Finset.mem_powerset]
        exact Finset.sdiff_subset_sdiff
          (Finset.mem_powerset.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hU).1))
          Finset.Subset.rfl
      · intro W hW
        have hWT : W ⊆ T := (Finset.mem_powerset.mp hW).trans Finset.sdiff_subset
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_powerset.mpr
          (Finset.union_subset hST hWT)⟩, Finset.subset_union_left⟩
        intro h0; exact hSne (Finset.subset_empty.mp (h0 ▸ Finset.subset_union_left))
      · intro U hU; exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp hU).2
      · intro W hW
        exact Finset.union_sdiff_cancel_left
          (Disjoint.mono_right (Finset.mem_powerset.mp hW) Finset.disjoint_sdiff)
      · intro U hU
        have hSU : S ⊆ U := (Finset.mem_filter.mp hU).2
        have hcardU : U.card = (U \ S).card + S.card :=
          (Finset.card_sdiff_add_card_eq_card hSU).symm
        have hexp : U.card - 1 = (U \ S).card + (S.card - 1) := by omega
        rw [hexp, pow_add, mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]
    rw [hbij, sum_powerset_neg_one_pow_card (T \ S)]
    have hsdiff : T \ S = ∅ ↔ S = T :=
      ⟨fun h ↦ Finset.Subset.antisymm hST (Finset.sdiff_eq_empty_iff_subset.mp h),
       fun h ↦ h ▸ Finset.sdiff_self T⟩
    by_cases hEq : S = T
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (hsdiff.mpr hEq)),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hEq), hEq, one_mul]
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hEq (hsdiff.mp h)),
        ite_eq_right_iff.mpr fun h ↦ False.elim (hEq h), zero_mul]
  rw [Finset.sum_congr rfl hS]
  by_cases hT : T = ∅
  · subst hT; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hT h), Finset.sum_ite_eq']
    have hmem : T ∈ T.powerset.erase ∅ :=
      Finset.mem_erase.mpr ⟨hT, Finset.mem_powerset.mpr Finset.Subset.rfl⟩
    simp [hmem]

end CombinatorialHelpers

/-! ### Part 2: Multivariate Mutual Information (Co-Information) $I_k$ -/

section MultivariateMutualInformation

variable {ι : Type*} {X : ι → Type*} [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- Subset multivariate mutual information (co-information) in bits
$I(X_T; p) = \sum_{\emptyset \ne S \subseteq T} (-1)^{|S|-1} H(X_S; p)$. -/
@[expose] def subsetMutualInfoBits (p : (∀ i : ι, X i) → ℝ) (T : Finset ι) : ℝ :=
  ∑ S ∈ T.powerset.erase ∅, (-1 : ℝ) ^ (S.card - 1) * subsetEntropyBits p S

/-- Definitional unfolding of `subsetMutualInfoBits`. -/
lemma subsetMutualInfoBits_def (p : (∀ i : ι, X i) → ℝ) (T : Finset ι) :
    subsetMutualInfoBits p T =
      ∑ S ∈ T.powerset.erase ∅, (-1 : ℝ) ^ (S.card - 1) * subsetEntropyBits p S := rfl

/-- Subset mutual information on the empty coordinate set vanishes. -/
@[simp, grind =]
theorem subsetMutualInfoBits_empty (p : (∀ i : ι, X i) → ℝ) :
    subsetMutualInfoBits p ∅ = 0 := by simp [subsetMutualInfoBits_def]

/-- Full-system multivariate mutual information (co-information) in bits
$I_n(p) = I(X_{\mathrm{univ}}; p)$. -/
@[expose] def mutualInfoBits (p : (∀ i : ι, X i) → ℝ) : ℝ :=
  subsetMutualInfoBits p Finset.univ

/-- Definitional unfolding of `mutualInfoBits`. -/
lemma mutualInfoBits_def (p : (∀ i : ι, X i) → ℝ) :
    mutualInfoBits p = subsetMutualInfoBits p Finset.univ := rfl

/-- **Level-grouped alternating sum for co-information**:
$I(X_T; p) = \sum_{i = 1}^{|T|} (-1)^{i-1} \sum_{S \subseteq T,\ |S| = i} H(X_S; p)$. -/
theorem subsetMutualInfoBits_eq_alternating_sum (p : (∀ i : ι, X i) → ℝ) (T : Finset ι) :
    subsetMutualInfoBits p T =
      ∑ i ∈ Finset.Icc 1 T.card,
        (-1 : ℝ) ^ (i - 1) * ∑ S ∈ T.powersetCard i, subsetEntropyBits p S :=
  sum_powerset_erase_empty_eq_sum_Icc_powersetCard (fun i ↦ (-1 : ℝ) ^ (i - 1))
    (subsetEntropyBits p) T

/-- Level-grouped alternating sum for full-system co-information `mutualInfoBits p`. -/
theorem mutualInfoBits_eq_alternating_sum (p : (∀ i : ι, X i) → ℝ) :
    mutualInfoBits p =
      ∑ i ∈ Finset.Icc 1 (Fintype.card ι),
        (-1 : ℝ) ^ (i - 1) *
          ∑ S ∈ (Finset.univ : Finset ι).powersetCard i, subsetEntropyBits p S := by
  simpa [mutualInfoBits_def] using subsetMutualInfoBits_eq_alternating_sum p Finset.univ

/-- On a singleton `{i}`, co-information coincides with the marginal entropy
$I_1(X_i; p) = H_1(X_i; p)$. -/
@[simp, grind =]
theorem subsetMutualInfoBits_singleton (p : (∀ i : ι, X i) → ℝ) (i : ι) :
    subsetMutualInfoBits p {i} = subsetEntropyBits p {i} := by
  rw [subsetMutualInfoBits_def, sum_powerset_erase_empty_singleton]; simp

/-- On a pair `{i, j}` with `i ≠ j`, co-information equals
$I_2(X_i; X_j) = H(X_i) + H(X_j) - H(X_i, X_j)$. -/
theorem subsetMutualInfoBits_pair (p : (∀ i : ι, X i) → ℝ) {i j : ι} (hij : i ≠ j) :
    subsetMutualInfoBits p {i, j} =
      subsetEntropyBits p {i} + subsetEntropyBits p {j} - subsetEntropyBits p {i, j} := by
  rw [subsetMutualInfoBits_def, sum_powerset_erase_empty_pair _ hij]
  simp [Finset.card_pair hij]; ring

/-- On a triple `{i, j, k}` of pairwise distinct coordinates, co-information equals
$I_3 = H(X_i) + H(X_j) + H(X_k) - H(X_i, X_j) - H(X_i, X_k) - H(X_j, X_k) + H(X_i, X_j, X_k)$. -/
theorem subsetMutualInfoBits_triple (p : (∀ i : ι, X i) → ℝ) {i j k : ι} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) :
    subsetMutualInfoBits p {i, j, k} =
      subsetEntropyBits p {i} + subsetEntropyBits p {j} + subsetEntropyBits p {k} -
        subsetEntropyBits p {i, j} - subsetEntropyBits p {i, k} - subsetEntropyBits p {j, k} +
        subsetEntropyBits p {i, j, k} := by
  have hi_not : i ∉ ({j, k} : Finset ι) := by simp [hij, hik]
  have hcard3 : ({i, j, k} : Finset ι).card = 3 := by
    rw [Finset.card_insert_of_notMem hi_not, Finset.card_pair hjk]
  rw [subsetMutualInfoBits_def, sum_powerset_erase_empty_triple _ hij hik hjk]
  simp [Finset.card_pair hij, Finset.card_pair hik, Finset.card_pair hjk, hcard3]; ring

/-- **Odd/even marginal log-ratio product formula for multivariate mutual information**:
$$I(X_T; p) = c \sum_x p(x) \ln \frac{\prod_{\emptyset \ne S \subseteq T,\ |S|\text{ odd}} p_S(x_S)}
{\prod_{\emptyset \ne S \subseteq T,\ |S|\text{ even}} p_S(x_S)}.$$ -/
theorem subsetMutualInfoBits_eq_log_ratio {p : (∀ i : ι, X i) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (T : Finset ι) :
    subsetMutualInfoBits p T =
      infoConst * ∑ x : (∀ i : ι, X i),
        if p x = 0 then 0 else p x * Real.log
          ((∏ S ∈ T.powerset.erase ∅ with Odd S.card, marginalProb p S (S.restrict x)) /
           (∏ S ∈ T.powerset.erase ∅ with Even S.card, marginalProb p S (S.restrict x))) := by
  have hterm : ∀ S ∈ T.powerset.erase ∅,
      (-1 : ℝ) ^ (S.card - 1) * subsetEntropyBits p S =
        infoConst * ∑ x : (∀ i : ι, X i),
          (-1 : ℝ) ^ (S.card - 1) * (p x * Real.log (marginalProb p S (S.restrict x))) := by
    intro S _
    rw [subsetEntropyBits_eq_infoConst_sum_full, ← mul_assoc, mul_comm _ infoConst, mul_assoc,
      Finset.mul_sum]
  rw [subsetMutualInfoBits_def, Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
  congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hpx : p x = 0
  · simp [hpx]
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hpx h)]
    have hp_pos : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hpx)
    have hmarg_ne : ∀ S : Finset ι, marginalProb p S (S.restrict x) ≠ 0 := fun S ↦
      (marginalProb_pos_of_pos hp hp_pos S).1.ne'
    have hodd_ne : (∏ S ∈ T.powerset.erase ∅ with Odd S.card,
        marginalProb p S (S.restrict x)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun S _ ↦ hmarg_ne S
    have heven_ne : (∏ S ∈ T.powerset.erase ∅ with Even S.card,
        marginalProb p S (S.restrict x)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun S _ ↦ hmarg_ne S
    rw [Real.log_div hodd_ne heven_ne,
      Real.log_prod fun S _ ↦ hmarg_ne S, Real.log_prod fun S _ ↦ hmarg_ne S,
      mul_sub, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_filter_add_sum_filter_not (T.powerset.erase ∅) (fun S : Finset ι ↦ Odd S.card)]
    have hnot_odd : (T.powerset.erase ∅).filter (fun S : Finset ι ↦ ¬ Odd S.card) =
        (T.powerset.erase ∅).filter (fun S : Finset ι ↦ Even S.card) :=
      Finset.filter_congr fun S _ ↦ Nat.not_odd_iff_even
    rw [hnot_odd, sub_eq_add_neg, ← Finset.sum_neg_distrib]; congr 1
    · refine Finset.sum_congr rfl fun S hS ↦ ?_
      rcases (Finset.mem_filter.mp hS).2 with ⟨m, hm⟩
      have hev : Even (S.card - 1) := ⟨m, by omega⟩
      rw [hev.neg_one_pow, one_mul]
    · refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hcard : 1 ≤ S.card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
          (Finset.mem_erase.mp (Finset.mem_filter.mp hS).1).1)
      rcases (Finset.mem_filter.mp hS).2 with ⟨m, hm⟩
      have hsub : Odd (S.card - 1) := ⟨m - 1, by omega⟩
      rw [hsub.neg_one_pow, neg_one_mul]

/-- Unfiltered form of the odd/even marginal log-ratio formula for `subsetMutualInfoBits`. -/
theorem subsetMutualInfoBits_eq_log_ratio_sum {p : (∀ i : ι, X i) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (T : Finset ι) :
    subsetMutualInfoBits p T =
      infoConst * ∑ x : (∀ i : ι, X i),
        p x * Real.log
          ((∏ S ∈ T.powerset.erase ∅ with Odd S.card, marginalProb p S (S.restrict x)) /
           (∏ S ∈ T.powerset.erase ∅ with Even S.card, marginalProb p S (S.restrict x))) := by
  rw [subsetMutualInfoBits_eq_log_ratio hp T]; congr 1
  exact Finset.sum_congr rfl fun x _ ↦ by split_ifs with hpx <;> simp [hpx]

/-- Explicit $k = 2$ log-ratio formula for pairwise mutual information:
$I_2(X_i; X_j) = c \sum_x p(x) \ln(p_{\{i\}}(x_i) p_{\{j\}}(x_j) / p_{\{i,j\}}(x_i, x_j))$. -/
theorem subsetMutualInfoBits_pair_eq_log_ratio {p : (∀ i : ι, X i) → ℝ} (hp : ∀ x, 0 ≤ p x)
    {i j : ι} (hij : i ≠ j) :
    subsetMutualInfoBits p {i, j} =
      infoConst * ∑ x : (∀ i : ι, X i),
        p x * Real.log
          ((marginalProb p {i} (Finset.restrict {i} x) *
            marginalProb p {j} (Finset.restrict {j} x)) /
            marginalProb p {i, j} (Finset.restrict {i, j} x)) := by
  rw [subsetMutualInfoBits_pair p hij]
  simp only [subsetEntropyBits_eq_infoConst_sum_full, ← mul_add, ← mul_sub,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hpx : p x = 0
  · simp [hpx]
  · have hp_pos : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hpx)
    have hi := (marginalProb_pos_of_pos hp hp_pos {i}).1.ne'
    have hj := (marginalProb_pos_of_pos hp hp_pos {j}).1.ne'
    have hij' := (marginalProb_pos_of_pos hp hp_pos {i, j}).1.ne'
    rw [Real.log_div (mul_ne_zero hi hj) hij', Real.log_mul hi hj]

/-- Explicit $k = 3$ log-ratio formula for 3-way mutual information:
$$I_3(X_i; X_j; X_k) = c \sum_x p(x) \ln \frac{p_{\{i\}} p_{\{j\}} p_{\{k\}} p_{\{i,j,k\}}}
{p_{\{i,j\}} p_{\{i,k\}} p_{\{j,k\}}}.$$ -/
theorem subsetMutualInfoBits_triple_eq_log_ratio {p : (∀ i : ι, X i) → ℝ} (hp : ∀ x, 0 ≤ p x)
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    subsetMutualInfoBits p {i, j, k} =
      infoConst * ∑ x : (∀ i : ι, X i),
        p x * Real.log
          ((marginalProb p {i} (Finset.restrict {i} x) *
            marginalProb p {j} (Finset.restrict {j} x) *
            marginalProb p {k} (Finset.restrict {k} x) *
            marginalProb p {i, j, k} (Finset.restrict {i, j, k} x)) /
           (marginalProb p {i, j} (Finset.restrict {i, j} x) *
            marginalProb p {i, k} (Finset.restrict {i, k} x) *
            marginalProb p {j, k} (Finset.restrict {j, k} x))) := by
  rw [subsetMutualInfoBits_triple p hij hik hjk]
  simp only [subsetEntropyBits_eq_infoConst_sum_full, ← mul_add, ← mul_sub,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hpx : p x = 0
  · simp [hpx]
  · have hp_pos : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hpx)
    have hi := (marginalProb_pos_of_pos hp hp_pos {i}).1.ne'
    have hj := (marginalProb_pos_of_pos hp hp_pos {j}).1.ne'
    have hk := (marginalProb_pos_of_pos hp hp_pos {k}).1.ne'
    have hij' := (marginalProb_pos_of_pos hp hp_pos {i, j}).1.ne'
    have hik' := (marginalProb_pos_of_pos hp hp_pos {i, k}).1.ne'
    have hjk' := (marginalProb_pos_of_pos hp hp_pos {j, k}).1.ne'
    have hijk' := (marginalProb_pos_of_pos hp hp_pos {i, j, k}).1.ne'
    rw [Real.log_div (mul_ne_zero (mul_ne_zero (mul_ne_zero hi hj) hk) hijk')
          (mul_ne_zero (mul_ne_zero hij' hik') hjk'),
        Real.log_mul (mul_ne_zero (mul_ne_zero hi hj) hk) hijk',
        Real.log_mul (mul_ne_zero hi hj) hk, Real.log_mul hi hj,
        Real.log_mul (mul_ne_zero hij' hik') hjk', Real.log_mul hij' hik']; ring

end MultivariateMutualInformation

/-! ### Part 3: Dual Inclusion–Exclusion (Möbius Inversion) -/

section DualInclusionExclusion

variable {ι : Type*} {X : ι → Type*} [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- **Dual inclusion–exclusion (Möbius inversion)** for any nonempty coordinate subset `T`:
$H(X_T; p) = \sum_{\emptyset \ne S \subseteq T} (-1)^{|S|-1} I(X_S; p)$. -/
theorem subsetEntropyBits_eq_alternating_sum_mutualInfo_of_nonempty (p : (∀ i : ι, X i) → ℝ)
    {T : Finset ι} (hT : T.Nonempty) :
    subsetEntropyBits p T =
      ∑ S ∈ T.powerset.erase ∅, (-1 : ℝ) ^ (S.card - 1) * subsetMutualInfoBits p S := by
  have h := sum_powerset_erase_empty_alternating_dual (subsetEntropyBits p) T
  rw [ite_eq_right_iff.mpr fun h0 ↦ False.elim (hT.ne_empty h0)] at h; exact h.symm

/-- **Dual inclusion–exclusion (Möbius inversion)** for any probability distribution `p` and any
coordinate subset `T : Finset ι`:
$H(X_T; p) = \sum_{\emptyset \ne S \subseteq T} (-1)^{|S|-1} I(X_S; p)$. -/
theorem subsetEntropyBits_eq_alternating_sum_mutualInfo
    {p : (∀ i : ι, X i) → ℝ} (hp : IsProbDist p) (T : Finset ι) :
    subsetEntropyBits p T =
      ∑ S ∈ T.powerset.erase ∅, (-1 : ℝ) ^ (S.card - 1) * subsetMutualInfoBits p S := by
  by_cases hT : T = ∅
  · subst hT; simp [subsetEntropyBits_empty hp]
  · exact subsetEntropyBits_eq_alternating_sum_mutualInfo_of_nonempty p
      (Finset.nonempty_iff_ne_empty.mpr hT)

/-- **Level-grouped dual inclusion–exclusion** for any nonempty coordinate subset `T`:
$H(X_T; p) = \sum_{i = 1}^{|T|} (-1)^{i-1} \sum_{S \subseteq T,\ |S| = i} I(X_S; p)$. -/
theorem subsetEntropyBits_eq_level_alternating_sum_mutualInfo_of_nonempty
    (p : (∀ i : ι, X i) → ℝ) {T : Finset ι} (hT : T.Nonempty) :
    subsetEntropyBits p T =
      ∑ i ∈ Finset.Icc 1 T.card,
        (-1 : ℝ) ^ (i - 1) * ∑ S ∈ T.powersetCard i, subsetMutualInfoBits p S := by
  rw [subsetEntropyBits_eq_alternating_sum_mutualInfo_of_nonempty p hT]
  exact sum_powerset_erase_empty_eq_sum_Icc_powersetCard (fun i ↦ (-1 : ℝ) ^ (i - 1))
    (subsetMutualInfoBits p) T

/-- **Level-grouped dual inclusion–exclusion** for any probability distribution `p` and
coordinate subset `T : Finset ι`. -/
theorem subsetEntropyBits_eq_level_alternating_sum_mutualInfo
    {p : (∀ i : ι, X i) → ℝ} (hp : IsProbDist p) (T : Finset ι) :
    subsetEntropyBits p T =
      ∑ i ∈ Finset.Icc 1 T.card,
        (-1 : ℝ) ^ (i - 1) * ∑ S ∈ T.powersetCard i, subsetMutualInfoBits p S := by
  by_cases hT : T = ∅
  · subst hT; simp [subsetEntropyBits_empty hp]
  · exact subsetEntropyBits_eq_level_alternating_sum_mutualInfo_of_nonempty p
      (Finset.nonempty_iff_ne_empty.mpr hT)

end DualInclusionExclusion

end Papers.arxiv_2103_02002
