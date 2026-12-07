module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirill Ivanov, Rüdiger Urbanke, "On the
   efficiency of polar-like decoding for symmetric codes", arXiv:2104.06084 (v4),
   https://arxiv.org/abs/2104.06084. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06084.PartiallySymmetric

/-!
# Prefix/Suffix Block Decomposition and Layered Partially Symmetric Monomial Sets

This module develops the prefix/suffix block decomposition of binary monomial exponent tuples
$\mathbf{v} \in \mathbb{F}_2^m$ underlying Section IV-C ("Code construction") of Kirill Ivanov and
Rüdiger Urbanke, *"On the efficiency of polar-like decoding for symmetric codes"*,
`arXiv:2104.06084v4`:

1. **Prefix/suffix blocks (`suffixMask`, `suffixWeight`, `validSuffixes`, `suffixBlock`,
   `combinePrefixSuffix`)**: decomposition of $\mathbf{v} \in \mathbb{F}_2^m$ by its target weight
   $\tau_{\mathbf{v}}$ on the first $t$ coordinates and suffix $\mathbf{s} \in \mathbb{F}_2^{m-t}$,
   with exact block, suffix-weight, and Reed–Muller shell cardinalities (`card_suffixBlock`,
   `card_suffixBlock_filter_coord`, `card_rm_tau_eq`).
2. **Layered monomial sets (`layeredSet`)**: exact cardinality (`card_layeredSet`), exact target
   partial-derivative dimension (`finrank_partialDerivCode_layeredSet_target`), and strict
   $t$-symmetry and optimality at complete shell boundaries (`isOptimalTSymmetric_shell_code`).

## Main declarations

* `suffixMask`, `suffixMask_def`, `suffixMask_apply`, `suffixWeight`, `suffixWeight_def`,
  `hammingNorm_eq_tauWeight_add_suffixWeight`, `validSuffixes`, `validSuffixes_def`,
  `mem_validSuffixes_iff`, `suffixMask_mem_validSuffixes`, `hammingNorm_suffixMask`,
  `suffixBlock`, `suffixBlock_def`, `mem_suffixBlock_iff`.
* `card_prefix_finset`, `card_suffix_finset`, `card_validSuffixes`, `card_validSuffixes_weight`,
  `combinePrefixSuffix`, `combinePrefixSuffix_def`, `combinePrefixSuffix_apply`,
  `tauWeight_comp_perm`, `suffixWeight_comp_perm`, `tauWeight_combinePrefixSuffix`,
  `suffixMask_combinePrefixSuffix`, `combinePrefixSuffix_injective`, `card_suffixBlock`,
  `card_suffixBlock_filter_coord`, `card_rm_tau_eq`.
* `layeredSet`, `layeredSet_def`, `layeredSet_validSuffixes_eq_le`, `card_layeredSet`,
  `finrank_partialDerivCode_layeredSet_target`, `isOptimalTSymmetric_shell_code`,
  `exists_prop_conv_strict_partial_witness`.

## Source correspondence

* `subcodes.tex` (compiled via `symcodes.tex`):
  Section IV-C ("Code construction"), block decomposition by $\tau_{\mathbf{v}}$ and suffix
  $x^{\mathbf{s}}$, and shell cardinalities for Algorithm 1 and its Reed–Muller subcode variant.
-/

@[expose] public section

noncomputable section

open Finset Submodule
open scoped BigOperators

namespace Papers.arxiv_2104_06084

/-! ### 1. Prefix/suffix block decomposition and shell counts -/

section PrefixSuffixBlocks

private lemma zmod_two_eq_zero_or_one_b (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma zmod_two_ne_zero_iff_one_b (a : ZMod 2) : a ≠ 0 ↔ a = 1 := by
  rcases zmod_two_eq_zero_or_one_b a with rfl | rfl <;> decide

/-- Suffix projection of `v : Fin m → ZMod 2` keeping coordinates `j ≥ t` and zeroing `j < t`. -/
def suffixMask (m t : ℕ) (v : Fin m → ZMod 2) : Fin m → ZMod 2 :=
  fun j ↦ if t ≤ j.1 then v j else 0

/-- Definitional formula for `suffixMask`. -/
theorem suffixMask_def (m t : ℕ) (v : Fin m → ZMod 2) :
    suffixMask m t v = fun j ↦ if t ≤ j.1 then v j else 0 :=
  rfl

/-- Pointwise evaluation formula for `suffixMask`. -/
@[simp, grind =]
theorem suffixMask_apply (m t : ℕ) (v : Fin m → ZMod 2) (j : Fin m) :
    suffixMask m t v j = if t ≤ j.1 then v j else 0 :=
  rfl

/-- Number of active coordinates of `v : Fin m → ZMod 2` outside the first `t` coordinates. -/
def suffixWeight (m t : ℕ) (v : Fin m → ZMod 2) : ℕ :=
  (Finset.univ.filter fun j : Fin m ↦ t ≤ j.1 ∧ v j = 1).card

/-- Definitional formula for `suffixWeight`. -/
theorem suffixWeight_def (m t : ℕ) (v : Fin m → ZMod 2) :
    suffixWeight m t v = (Finset.univ.filter fun j : Fin m ↦ t ≤ j.1 ∧ v j = 1).card :=
  rfl

/-- Hamming weight decomposes as the sum of target weight `tauWeight` and `suffixWeight`. -/
theorem hammingNorm_eq_tauWeight_add_suffixWeight (m t : ℕ) (v : Fin m → ZMod 2) :
    hammingNorm v = tauWeight m t v + suffixWeight m t v := by
  have hpart :
      (Finset.univ.filter fun j : Fin m ↦ v j ≠ 0) =
        (Finset.univ.filter fun j : Fin m ↦ j.1 < t ∧ v j = 1) ∪
          (Finset.univ.filter fun j : Fin m ↦ t ≤ j.1 ∧ v j = 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      zmod_two_ne_zero_iff_one_b]
    by_cases h : j.1 < t
    · simp [h, not_le.mpr h]
    · simp [h, not_lt.mp h]
  have hdisj :
      Disjoint (Finset.univ.filter fun j : Fin m ↦ j.1 < t ∧ v j = 1)
        (Finset.univ.filter fun j : Fin m ↦ t ≤ j.1 ∧ v j = 1) :=
    Finset.disjoint_left.mpr fun j h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2.1
      have := (Finset.mem_filter.mp h2).2.1
      omega
  rw [tauWeight_def, suffixWeight_def, ← Finset.card_union_of_disjoint hdisj, ← hpart]
  rfl

/-- Set of suffix exponent tuples `s : Fin m → ZMod 2` vanishing on the first `t` coordinates. -/
def validSuffixes (m t : ℕ) : Finset (Fin m → ZMod 2) :=
  Finset.univ.filter fun s ↦ ∀ j : Fin m, j.1 < t → s j = 0

/-- Definitional formula for `validSuffixes`. -/
theorem validSuffixes_def (m t : ℕ) :
    validSuffixes m t =
      Finset.univ.filter fun s : Fin m → ZMod 2 ↦ ∀ j : Fin m, j.1 < t → s j = 0 :=
  rfl

/-- Membership criterion for `validSuffixes`. -/
@[simp, grind =]
theorem mem_validSuffixes_iff {m t : ℕ} {s : Fin m → ZMod 2} :
    s ∈ validSuffixes m t ↔ ∀ j : Fin m, j.1 < t → s j = 0 := by
  simp [validSuffixes_def]

/-- The suffix projection `suffixMask m t v` always belongs to `validSuffixes m t`. -/
theorem suffixMask_mem_validSuffixes (m t : ℕ) (v : Fin m → ZMod 2) :
    suffixMask m t v ∈ validSuffixes m t :=
  mem_validSuffixes_iff.mpr fun j hj ↦ by simp [suffixMask_apply, not_le.mpr hj]

/-- The Hamming weight of `suffixMask m t v` equals `suffixWeight m t v`. -/
theorem hammingNorm_suffixMask (m t : ℕ) (v : Fin m → ZMod 2) :
    hammingNorm (suffixMask m t v) = suffixWeight m t v := by
  have hfilt :
      (Finset.univ.filter fun j : Fin m ↦ suffixMask m t v j ≠ 0) =
        Finset.univ.filter fun j : Fin m ↦ t ≤ j.1 ∧ v j = 1 := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, suffixMask_apply]
    by_cases h : t ≤ j.1
    · simp [h, zmod_two_ne_zero_iff_one_b]
    · simp [h]
  change (Finset.univ.filter fun j : Fin m ↦ suffixMask m t v j ≠ 0).card = _
  rw [hfilt, suffixWeight_def]

/-- Block of all exponent tuples `v : Fin m → ZMod 2` having `tauWeight m t v = l` and suffix
`suffixMask m t v = s`. -/
def suffixBlock (m t l : ℕ) (s : Fin m → ZMod 2) : Finset (Fin m → ZMod 2) :=
  Finset.univ.filter fun v ↦ tauWeight m t v = l ∧ suffixMask m t v = s

/-- Definitional formula for `suffixBlock`. -/
theorem suffixBlock_def (m t l : ℕ) (s : Fin m → ZMod 2) :
    suffixBlock m t l s =
      Finset.univ.filter fun v : Fin m → ZMod 2 ↦ tauWeight m t v = l ∧ suffixMask m t v = s :=
  rfl

/-- Membership criterion for `suffixBlock`. -/
@[simp, grind =]
theorem mem_suffixBlock_iff {m t l : ℕ} {s v : Fin m → ZMod 2} :
    v ∈ suffixBlock m t l s ↔ tauWeight m t v = l ∧ suffixMask m t v = s := by
  simp only [suffixBlock_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- For `t ≤ m`, there are `t` prefix coordinates `j : Fin m` satisfying `j.1 < t`. -/
theorem card_prefix_finset {m t : ℕ} (htm : t ≤ m) :
    (Finset.univ.filter fun j : Fin m ↦ j.1 < t).card = t := by
  calc (Finset.univ.filter fun j : Fin m ↦ j.1 < t).card
      = (Finset.range t).card := by
        refine Finset.card_bij (fun j _ ↦ j.1)
          (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
          (fun _ _ _ _ h ↦ Fin.ext h) fun a ha ↦ ?_
        have hat : a < t := Finset.mem_range.mp ha
        exact ⟨⟨a, lt_of_lt_of_le hat htm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hat⟩, rfl⟩
    _ = t := Finset.card_range t

/-- For `t ≤ m`, there are `m - t` suffix coordinates `j : Fin m` satisfying `t ≤ j.1`. -/
theorem card_suffix_finset {m t : ℕ} (htm : t ≤ m) :
    (Finset.univ.filter fun j : Fin m ↦ t ≤ j.1).card = m - t := by
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (p := fun j : Fin m ↦ j.1 < t)
  have hnot : (Finset.univ.filter fun j : Fin m ↦ ¬j.1 < t) =
      Finset.univ.filter fun j : Fin m ↦ t ≤ j.1 := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  rw [hnot, card_prefix_finset htm, Finset.card_univ, Fintype.card_fin] at hsum
  omega

/-- For `t ≤ m`, there are `2 ^ (m - t)` valid suffix tuples in `validSuffixes m t`. -/
theorem card_validSuffixes {m t : ℕ} (htm : t ≤ m) :
    (validSuffixes m t).card = 2 ^ (m - t) := by
  classical
  let e : {s : Fin m → ZMod 2 // s ∈ validSuffixes m t} ≃
      ({j : Fin m // t ≤ j.1} → ZMod 2) :=
    { toFun := fun s j ↦ s.1 j.1
      invFun := fun g ↦
        ⟨fun j ↦ if h : t ≤ j.1 then g ⟨j, h⟩ else 0,
          mem_validSuffixes_iff.mpr fun j hj ↦ by simp [not_le.mpr hj]⟩
      left_inv := fun ⟨s, hs⟩ ↦ Subtype.ext <| funext fun j ↦ by
        by_cases h : t ≤ j.1
        · simp [h]
        · simp [h, mem_validSuffixes_iff.mp hs j (not_le.mp h)]
      right_inv := fun g ↦ funext fun ⟨j, hj⟩ ↦ by simp [hj] }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, ZMod.card,
    Fintype.card_subtype, card_suffix_finset htm]

/-- For `t ≤ m`, the number of valid suffixes of Hamming weight `r` is `(m - t).choose r`. -/
theorem card_validSuffixes_weight {m t r : ℕ} (htm : t ≤ m) :
    ((validSuffixes m t).filter fun s ↦ hammingNorm s = r).card = Nat.choose (m - t) r := by
  classical
  let T : Finset (Fin m) := Finset.univ.filter fun j ↦ t ≤ j.1
  have hbij :
      ((validSuffixes m t).filter fun s ↦ hammingNorm s = r).card = (T.powersetCard r).card := by
    refine Finset.card_bij (fun s _ ↦ Finset.univ.filter fun j : Fin m ↦ s j ≠ 0) ?_ ?_ ?_
    · intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hsV, hsr⟩
      rw [Finset.mem_powersetCard]
      refine ⟨fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩, hsr⟩
      by_contra hlt
      exact (Finset.mem_filter.mp hj).2 (mem_validSuffixes_iff.mp hsV j (not_le.mp hlt))
    · intro u _ v _ heq; ext j
      have hj : u j ≠ 0 ↔ v j ≠ 0 := by simpa using Finset.ext_iff.mp heq j
      rcases zmod_two_eq_zero_or_one_b (u j) with h1 | h1 <;>
        rcases zmod_two_eq_zero_or_one_b (v j) with h2 | h2 <;> simp [h1, h2] at hj ⊢
    · intro A hA
      rcases Finset.mem_powersetCard.mp hA with ⟨hAT, hAr⟩
      let s : Fin m → ZMod 2 := fun j ↦ if j ∈ A then 1 else 0
      have hsupp : (Finset.univ.filter fun j : Fin m ↦ s j ≠ 0) = A := by
        ext j; by_cases hj : j ∈ A <;> simp [s, hj]
      refine ⟨s, Finset.mem_filter.mpr ⟨mem_validSuffixes_iff.mpr fun j hj ↦ ?_, ?_⟩, hsupp⟩
      · have hjA : j ∉ A := fun h ↦ not_le.mpr hj (Finset.mem_filter.mp (hAT h)).2
        simp [s, hjA]
      · change (Finset.univ.filter fun j : Fin m ↦ s j ≠ 0).card = r
        rw [hsupp, hAr]
  rw [hbij, Finset.card_powersetCard, card_suffix_finset htm]

/-- Combining a subset `A ⊆ Fin t` of prefix coordinates with a suffix `s : Fin m → ZMod 2`. -/
def combinePrefixSuffix (m t : ℕ) (A : Finset (Fin t)) (s : Fin m → ZMod 2) : Fin m → ZMod 2 :=
  fun j ↦ if h : j.1 < t then (if ⟨j.1, h⟩ ∈ A then 1 else 0) else s j

/-- Definitional formula for `combinePrefixSuffix`. -/
theorem combinePrefixSuffix_def (m t : ℕ) (A : Finset (Fin t)) (s : Fin m → ZMod 2) :
    combinePrefixSuffix m t A s =
      fun j ↦ if h : j.1 < t then (if ⟨j.1, h⟩ ∈ A then 1 else 0) else s j :=
  rfl

/-- Pointwise evaluation formula for `combinePrefixSuffix`. -/
@[simp, grind =]
theorem combinePrefixSuffix_apply (m t : ℕ) (A : Finset (Fin t)) (s : Fin m → ZMod 2)
    (j : Fin m) :
    combinePrefixSuffix m t A s j =
      if h : j.1 < t then (if ⟨j.1, h⟩ ∈ A then 1 else 0) else s j :=
  rfl

/-- Target weight `tauWeight` is invariant under coordinate permutations preserving
`{j | j < t}`. -/
theorem tauWeight_comp_perm {m t : ℕ} (σ : Equiv.Perm (Fin m))
    (hσ : ∀ j : Fin m, j.1 < t ↔ (σ j).1 < t) (v : Fin m → ZMod 2) :
    tauWeight m t (v ∘ σ) = tauWeight m t v := by
  rw [tauWeight_def, tauWeight_def]
  refine Finset.card_bij (fun j _ ↦ σ j)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hσ j).mp (Finset.mem_filter.mp hj).2.1,
      (Finset.mem_filter.mp hj).2.2⟩)
    (fun _ _ _ _ h ↦ σ.injective h) fun j hj ↦ ?_
  refine ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (hσ (σ.symm j)).mpr (by simpa using (Finset.mem_filter.mp hj).2.1),
    by simpa using (Finset.mem_filter.mp hj).2.2⟩, σ.apply_symm_apply j⟩

/-- Suffix weight `suffixWeight` is invariant under coordinate permutations preserving
`{j | j < t}`. -/
theorem suffixWeight_comp_perm {m t : ℕ} (σ : Equiv.Perm (Fin m))
    (hσ : ∀ j : Fin m, j.1 < t ↔ (σ j).1 < t) (v : Fin m → ZMod 2) :
    suffixWeight m t (v ∘ σ) = suffixWeight m t v := by
  rw [suffixWeight_def, suffixWeight_def]
  refine Finset.card_bij (fun j _ ↦ σ j)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by have := (Finset.mem_filter.mp hj).2.1; have := hσ j; omega,
      (Finset.mem_filter.mp hj).2.2⟩)
    (fun _ _ _ _ h ↦ σ.injective h) fun j hj ↦ ?_
  refine ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by have := (Finset.mem_filter.mp hj).2.1; have := hσ (σ.symm j); simp at this; omega,
    by simpa using (Finset.mem_filter.mp hj).2.2⟩, σ.apply_symm_apply j⟩

/-- The target weight `tauWeight` of `combinePrefixSuffix m t A s` equals `A.card` for `t ≤ m`. -/
theorem tauWeight_combinePrefixSuffix {m t : ℕ} (htm : t ≤ m)
    (A : Finset (Fin t)) (s : Fin m → ZMod 2) :
    tauWeight m t (combinePrefixSuffix m t A s) = A.card := by
  rw [tauWeight_def]
  refine Finset.card_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2.1⟩) ?_ ?_ ?_
  · intro j hj
    rcases (Finset.mem_filter.mp hj).2 with ⟨hjt, hj1⟩
    simp only [combinePrefixSuffix, hjt, ↓reduceDIte] at hj1
    by_contra hnot; simp [hnot] at hj1
  · intro _ _ _ _ h; exact Fin.ext (Fin.mk.inj h)
  · intro a ha
    refine ⟨⟨a.1, lt_of_lt_of_le a.2 htm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2, ?_⟩,
      Fin.ext rfl⟩
    simp [combinePrefixSuffix, a.2, ha]

/-- The suffix projection of `combinePrefixSuffix m t A s` recovers `s` when
`s ∈ validSuffixes m t`. -/
theorem suffixMask_combinePrefixSuffix {m t : ℕ}
    (A : Finset (Fin t)) {s : Fin m → ZMod 2} (hs : s ∈ validSuffixes m t) :
    suffixMask m t (combinePrefixSuffix m t A s) = s := by
  ext j
  by_cases hj : t ≤ j.1
  · simp [suffixMask_apply, combinePrefixSuffix, hj, not_lt.mpr hj]
  · simp [suffixMask_apply, hj, mem_validSuffixes_iff.mp hs j (not_le.mp hj)]

/-- For `t ≤ m`, `combinePrefixSuffix m t · s` is injective on `Finset (Fin t)`. -/
theorem combinePrefixSuffix_injective {m t : ℕ} (htm : t ≤ m) (s : Fin m → ZMod 2) :
    Function.Injective (fun A : Finset (Fin t) ↦ combinePrefixSuffix m t A s) := by
  intro A B h
  ext a
  have ha := congrFun h ⟨a.1, lt_of_lt_of_le a.2 htm⟩
  simp only [combinePrefixSuffix, a.2, ↓reduceDIte] at ha
  by_cases hA : a ∈ A <;> by_cases hB : a ∈ B <;> simp [hA, hB] at ha ⊢

private lemma suffixBlock_eq_image_powersetCard {m t l : ℕ} (htm : t ≤ m)
    {s : Fin m → ZMod 2} (hs : s ∈ validSuffixes m t) :
    suffixBlock m t l s =
      ((Finset.univ : Finset (Fin t)).powersetCard l).image
        (fun A ↦ combinePrefixSuffix m t A s) := by
  ext v
  rw [mem_suffixBlock_iff, Finset.mem_image]
  constructor
  · rintro ⟨htau, hmask⟩
    let A : Finset (Fin t) :=
      Finset.univ.filter fun a : Fin t ↦ v ⟨a.1, lt_of_lt_of_le a.2 htm⟩ = 1
    have hA_card : A.card = l := by
      rw [← htau, tauWeight_def]
      refine Finset.card_bij (fun a _ ↦ ⟨a.1, lt_of_lt_of_le a.2 htm⟩)
        (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2, (Finset.mem_filter.mp ha).2⟩)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) fun j hj ↦ ?_
      rcases (Finset.mem_filter.mp hj).2 with ⟨hjt, hj1⟩
      exact ⟨⟨j.1, hjt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1⟩, Fin.ext rfl⟩
    refine ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hA_card⟩, ?_⟩
    ext j
    by_cases hj : j.1 < t
    · simp only [combinePrefixSuffix, hj, ↓reduceDIte, A, Finset.mem_filter, Finset.mem_univ,
        true_and]
      rcases zmod_two_eq_zero_or_one_b (v j) with h0 | h1
      · simp [h0]
      · simp [h1]
    · have hge : t ≤ j.1 := not_lt.mp hj
      have hm := congrFun hmask j
      simp only [suffixMask_apply, hge, ↓reduceIte] at hm
      simp [combinePrefixSuffix, hj, hm]
  · rintro ⟨A, hA, rfl⟩
    exact ⟨(tauWeight_combinePrefixSuffix htm A s).trans (Finset.mem_powersetCard.mp hA).2,
      suffixMask_combinePrefixSuffix A hs⟩

/-- For `t ≤ m` and `s ∈ validSuffixes m t`, the suffix block `suffixBlock m t l s` has
cardinality `t.choose l`. -/
theorem card_suffixBlock {m t l : ℕ} (htm : t ≤ m) {s : Fin m → ZMod 2}
    (hs : s ∈ validSuffixes m t) :
    (suffixBlock m t l s).card = Nat.choose t l := by
  rw [suffixBlock_eq_image_powersetCard htm hs,
    Finset.card_image_of_injective _ (combinePrefixSuffix_injective htm s),
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- For every target coordinate `i.1 < t` and valid suffix `s`, the number of tuples in
`suffixBlock m t l s` with `v i = 1` equals `0` if `l = 0` and `(t - 1).choose (l - 1)` if
`1 ≤ l`. -/
theorem card_suffixBlock_filter_coord {m t l : ℕ} (htm : t ≤ m) {s : Fin m → ZMod 2}
    (hs : s ∈ validSuffixes m t) {i : Fin m} (hi : i.1 < t) :
    ((suffixBlock m t l s).filter fun v ↦ v i = 1).card =
      if l = 0 then 0 else Nat.choose (t - 1) (l - 1) := by
  classical
  let i' : Fin t := ⟨i.1, hi⟩
  have hbij :
      ((suffixBlock m t l s).filter fun v ↦ v i = 1).card =
        (((Finset.univ : Finset (Fin t)).powersetCard l).filter fun A ↦ i' ∈ A).card := by
    rw [suffixBlock_eq_image_powersetCard htm hs]
    refine Finset.card_bij
      (fun v _ ↦ Finset.univ.filter fun a : Fin t ↦ v ⟨a.1, lt_of_lt_of_le a.2 htm⟩ = 1)
      ?_ ?_ ?_
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvIm, hvi⟩
      rcases Finset.mem_image.mp hvIm with ⟨A, hA, rfl⟩
      have hAe : (Finset.univ.filter fun a : Fin t ↦
          combinePrefixSuffix m t A s ⟨a.1, lt_of_lt_of_le a.2 htm⟩ = 1) = A := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, combinePrefixSuffix, a.2,
          ↓reduceDIte]
        by_cases ha : a ∈ A <;> simp [ha]
      rw [hAe]
      refine Finset.mem_filter.mpr ⟨hA, ?_⟩
      simp only [combinePrefixSuffix, hi, ↓reduceDIte] at hvi
      by_contra hnot; simp [i', hnot] at hvi
    · intro u hu v hv heq
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hu).1 with ⟨A, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hv).1 with ⟨B, _, rfl⟩
      have hAe : ∀ C : Finset (Fin t), (Finset.univ.filter fun a : Fin t ↦
          combinePrefixSuffix m t C s ⟨a.1, lt_of_lt_of_le a.2 htm⟩ = 1) = C := fun C ↦ by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, combinePrefixSuffix, a.2,
          ↓reduceDIte]
        by_cases ha : a ∈ C <;> simp [ha]
      rw [hAe A, hAe B] at heq; rw [heq]
    · intro A hA
      rcases Finset.mem_filter.mp hA with ⟨hAp, hiA⟩
      refine ⟨combinePrefixSuffix m t A s, Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ hAp, ?_⟩, ?_⟩
      · simp [combinePrefixSuffix, hi, i', hiA]
      · ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, combinePrefixSuffix, a.2,
          ↓reduceDIte]
        by_cases ha : a ∈ A <;> simp [ha]
  rw [hbij]
  cases l with
  | zero =>
    simp only [↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro A hA hiA
    have h0 := (Finset.mem_powersetCard.mp hA).2
    exact absurd (Finset.card_pos.mpr ⟨i', hiA⟩) (by omega)
  | succ l' =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hcard_erase : ((Finset.univ : Finset (Fin t)).erase i').card = t - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i'), Finset.card_univ, Fintype.card_fin]
    have hbij2 :
        (((Finset.univ : Finset (Fin t)).powersetCard (l' + 1)).filter fun A ↦ i' ∈ A).card =
          (((Finset.univ : Finset (Fin t)).erase i').powersetCard l').card := by
      refine Finset.card_bij (fun A _ ↦ A.erase i') ?_ ?_ ?_
      · intro A hA
        rcases Finset.mem_filter.mp hA with ⟨hAp, hiA⟩
        rw [Finset.mem_powersetCard]
        refine ⟨fun x hx ↦ Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩, ?_⟩
        have := Finset.card_erase_add_one hiA
        have := (Finset.mem_powersetCard.mp hAp).2
        omega
      · intro A hA B hB heq
        rw [← Finset.insert_erase (Finset.mem_filter.mp hA).2,
          ← Finset.insert_erase (Finset.mem_filter.mp hB).2, heq]
      · intro B hB
        rcases Finset.mem_powersetCard.mp hB with ⟨hBsub, hBcard⟩
        have hiB : i' ∉ B := fun h ↦ (Finset.mem_erase.mp (hBsub h)).1 rfl
        refine ⟨insert i' B, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hiB, hBcard]⟩,
          Finset.mem_insert_self _ _⟩, Finset.erase_insert hiB⟩
    rw [hbij2, Finset.card_powersetCard, hcard_erase]

/-- Exact shell count for the Reed–Muller subcode modification: for `t ≤ m` and `l ≤ r`, the
number of monomials of total degree at most `r` and target weight `l` equals
`t.choose l * ∑ s ≤ min (m - t) (r - l), (m - t).choose s`. -/
theorem card_rm_tau_eq {m t r l : ℕ} (htm : t ≤ m) (hlr : l ≤ r) :
    (Finset.univ.filter fun v : Fin m → ZMod 2 ↦ hammingNorm v ≤ r ∧ tauWeight m t v = l).card =
      Nat.choose t l *
        ∑ s ∈ Finset.range (min (m - t) (r - l) + 1), Nat.choose (m - t) s := by
  classical
  let S : Finset (Fin m → ZMod 2) := (validSuffixes m t).filter fun s ↦ hammingNorm s ≤ r - l
  have hpart :
      (Finset.univ.filter fun v : Fin m → ZMod 2 ↦ hammingNorm v ≤ r ∧ tauWeight m t v = l) =
        S.biUnion (suffixBlock m t l) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      mem_suffixBlock_iff, S]
    constructor
    · rintro ⟨hwt, htau⟩
      refine ⟨suffixMask m t v, ⟨suffixMask_mem_validSuffixes m t v, ?_⟩, htau, rfl⟩
      rw [hammingNorm_suffixMask]
      have := hammingNorm_eq_tauWeight_add_suffixWeight m t v
      omega
    · rintro ⟨s, ⟨_, hs⟩, htau, rfl⟩
      rw [hammingNorm_suffixMask] at hs
      have := hammingNorm_eq_tauWeight_add_suffixWeight m t v
      exact ⟨by omega, htau⟩
  have hdisj : (S : Set (Fin m → ZMod 2)).PairwiseDisjoint (suffixBlock m t l) := by
    intro s₁ _ s₂ _ hne
    refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ hne ?_
    rw [← (mem_suffixBlock_iff.mp hv1).2, (mem_suffixBlock_iff.mp hv2).2]
  rw [hpart, Finset.card_biUnion hdisj]
  have hsum_blk : ∑ s ∈ S, (suffixBlock m t l s).card = S.card * Nat.choose t l := by
    rw [Finset.sum_congr rfl fun s hs ↦ card_suffixBlock htm (Finset.mem_filter.mp hs).1,
      Finset.sum_const, smul_eq_mul]
  rw [hsum_blk, mul_comm]
  congr 1
  have hmaps : ∀ s ∈ S, hammingNorm s ∈ Finset.range (min (m - t) (r - l) + 1) := by
    intro s hs
    rw [Finset.mem_range]
    rcases Finset.mem_filter.mp hs with ⟨hsV, hsr⟩
    have hle_mt : hammingNorm s ≤ m - t := by
      rw [← card_suffix_finset htm]
      refine Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
      by_contra hlt
      exact (Finset.mem_filter.mp hj).2 (mem_validSuffixes_iff.mp hsV j (not_le.mp hlt))
    omega
  rw [Finset.card_eq_sum_card_fiberwise (f := hammingNorm) hmaps]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hw_le : w ≤ r - l := by have := Finset.mem_range.mp hw; omega
  have hfib : (S.filter fun s ↦ hammingNorm s = w) =
      (validSuffixes m t).filter fun s ↦ hammingNorm s = w := by
    ext s; simp only [S, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.symm ▸ hw_le⟩, h.2⟩⟩
  rw [hfib, card_validSuffixes_weight htm]

end PrefixSuffixBlocks

/-! ### 2. Layered monomial sets and shell optimality -/

section LayeredSets

/-- Monomial exponent set consisting of all monomials with `tauWeight m t v < l` together with
all full suffix blocks `suffixBlock m t l s` for `s ∈ S`. -/
def layeredSet (m t l : ℕ) (S : Finset (Fin m → ZMod 2)) : Finset (Fin m → ZMod 2) :=
  (Finset.univ.filter fun v : Fin m → ZMod 2 ↦ tauWeight m t v < l) ∪
    S.biUnion (suffixBlock m t l)

/-- Definitional formula for `layeredSet`. -/
theorem layeredSet_def (m t l : ℕ) (S : Finset (Fin m → ZMod 2)) :
    layeredSet m t l S =
      (Finset.univ.filter fun v : Fin m → ZMod 2 ↦ tauWeight m t v < l) ∪
        S.biUnion (suffixBlock m t l) :=
  rfl

/-- Taking all valid suffixes in `layeredSet m t l` yields the full shell `tauWeight m t v ≤ l`. -/
theorem layeredSet_validSuffixes_eq_le (m t l : ℕ) :
    layeredSet m t l (validSuffixes m t) =
      Finset.univ.filter fun v : Fin m → ZMod 2 ↦ tauWeight m t v ≤ l := by
  ext v
  simp only [layeredSet_def, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_biUnion, mem_suffixBlock_iff]
  constructor
  · rintro (hlt | ⟨_, _, heq, _⟩) <;> omega
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨suffixMask m t v, suffixMask_mem_validSuffixes m t v, heq, rfl⟩

private lemma layeredSet_disjoint (m t l : ℕ) (S : Finset (Fin m → ZMod 2)) :
    Disjoint (Finset.univ.filter fun v : Fin m → ZMod 2 ↦ tauWeight m t v < l)
      (S.biUnion (suffixBlock m t l)) :=
  Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
    have hlt := (Finset.mem_filter.mp hv1).2
    rcases Finset.mem_biUnion.mp hv2 with ⟨_, _, hvB⟩
    have heq := (mem_suffixBlock_iff.mp hvB).1
    omega

private lemma suffixBlock_pairwiseDisjoint (m t l : ℕ) (S : Finset (Fin m → ZMod 2)) :
    (S : Set (Fin m → ZMod 2)).PairwiseDisjoint (suffixBlock m t l) :=
  fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hv1 hv2 ↦
    hne ((mem_suffixBlock_iff.mp hv1).2.symm.trans (mem_suffixBlock_iff.mp hv2).2)

private lemma card_tauWeight_eq {m t s : ℕ} (htm : t ≤ m) :
    (Finset.univ.filter fun v : Fin m → ZMod 2 ↦ tauWeight m t v = s).card =
      Nat.choose t s * 2 ^ (m - t) := by
  have hH : (Finset.univ.filter fun j : Fin m ↦ j.1 < t).card = t := card_prefix_finset htm
  have h := card_bitVec_subsetWeight_eq (Finset.univ.filter fun j : Fin m ↦ j.1 < t) hH s
  rw [← h]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, tauWeight_eq_subsetWeight]

private lemma card_tauWeight_lt {m t l : ℕ} (htm : t ≤ m) :
    (Finset.univ.filter fun v : Fin m → ZMod 2 ↦ tauWeight m t v < l).card =
      ∑ i ∈ Finset.range l, Nat.choose t i * 2 ^ (m - t) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := tauWeight m t) (t := Finset.range l)
    (fun v hv ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hv).2)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hfib :
      ((Finset.univ.filter fun v : Fin m → ZMod 2 ↦ tauWeight m t v < l).filter
          fun v ↦ tauWeight m t v = i) =
        Finset.univ.filter fun v : Fin m → ZMod 2 ↦ tauWeight m t v = i := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ Finset.mem_range.mp hi, h⟩⟩
  rw [hfib, card_tauWeight_eq htm]

/-- Exact cardinality of `layeredSet m t l S` for `S ⊆ validSuffixes m t`. -/
theorem card_layeredSet {m t l : ℕ} (htm : t ≤ m) {S : Finset (Fin m → ZMod 2)}
    (hS : S ⊆ validSuffixes m t) :
    (layeredSet m t l S).card =
      (∑ i ∈ Finset.range l, Nat.choose t i * 2 ^ (m - t)) + S.card * Nat.choose t l := by
  rw [layeredSet_def, Finset.card_union_of_disjoint (layeredSet_disjoint m t l S),
    card_tauWeight_lt htm, Finset.card_biUnion (suffixBlock_pairwiseDisjoint m t l S),
    Finset.sum_congr rfl fun s hs ↦ card_suffixBlock htm (hS hs), Finset.sum_const, smul_eq_mul]

private lemma card_tauWeight_lt_filter_coord {m t l : ℕ} (htm : t ≤ m) {i : Fin m} (hi : i.1 < t) :
    ((Finset.univ.filter fun v : Fin m → ZMod 2 ↦ tauWeight m t v < l).filter
        fun v ↦ v i = 1).card =
      ∑ r ∈ Finset.range (l - 1), Nat.choose (t - 1) r * 2 ^ (m - t) := by
  classical
  have hpart :
      (Finset.univ.filter fun v : Fin m → ZMod 2 ↦ tauWeight m t v < l) =
        (Finset.range l).biUnion fun a ↦ (validSuffixes m t).biUnion (suffixBlock m t a) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range,
      mem_suffixBlock_iff]
    exact ⟨fun h ↦ ⟨tauWeight m t v, h, suffixMask m t v, suffixMask_mem_validSuffixes m t v,
      rfl, rfl⟩, fun ⟨a, ha, _, _, htau, _⟩ ↦ htau.symm ▸ ha⟩
  rw [hpart, Finset.filter_biUnion]
  have hdisj1 :
      (Finset.range l : Set ℕ).PairwiseDisjoint
        (fun a ↦ ((validSuffixes m t).biUnion (suffixBlock m t a)).filter fun v ↦ v i = 1) := by
    intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ hab ?_
    rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hv1).1 with ⟨_, _, hvA⟩
    rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hv2).1 with ⟨_, _, hvB⟩
    exact (mem_suffixBlock_iff.mp hvA).1.symm.trans (mem_suffixBlock_iff.mp hvB).1
  rw [Finset.card_biUnion hdisj1]
  have hlayer : ∀ a : ℕ,
      (((validSuffixes m t).biUnion (suffixBlock m t a)).filter fun v ↦ v i = 1).card =
        (if a = 0 then 0 else Nat.choose (t - 1) (a - 1)) * 2 ^ (m - t) := fun a ↦ by
    rw [Finset.filter_biUnion]
    have hdisj2 :
        (validSuffixes m t : Set (Fin m → ZMod 2)).PairwiseDisjoint
          (fun s ↦ (suffixBlock m t a s).filter fun v ↦ v i = 1) := by
      intro s₁ _ s₂ _ hne
      exact (suffixBlock_pairwiseDisjoint m t a (validSuffixes m t)
        (Finset.mem_coe.mpr ‹_›) (Finset.mem_coe.mpr ‹_›) hne).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [Finset.card_biUnion hdisj2,
      Finset.sum_congr rfl fun s hs ↦ card_suffixBlock_filter_coord htm hs hi,
      Finset.sum_const, card_validSuffixes htm, smul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl fun a _ ↦ hlayer a]
  cases l with
  | zero => simp
  | succ l' =>
    rw [Finset.sum_range_succ', Nat.add_sub_cancel]
    simp

/-- Every target partial derivative (`i.1 < t`) of `monomialCode (layeredSet m t l S)` has exact
dimension `∑ r < l - 1, (t - 1).choose r * 2 ^ (m - t) + S.card * (if l = 0 then 0 else
(t - 1).choose (l - 1))`. -/
theorem finrank_partialDerivCode_layeredSet_target {m t l : ℕ} (htm : t ≤ m)
    {S : Finset (Fin m → ZMod 2)} (hS : S ⊆ validSuffixes m t) {i : Fin m} (hi : i.1 < t) :
    Module.finrank (ZMod 2) (partialDerivCode i (monomialCode (layeredSet m t l S))) =
      (∑ r ∈ Finset.range (l - 1), Nat.choose (t - 1) r * 2 ^ (m - t)) +
        S.card * (if l = 0 then 0 else Nat.choose (t - 1) (l - 1)) := by
  have hbool : boolMonomial (m := m) = fun v x ↦ ∏ j, x j ^ (v j).val := funext boolMonomial_def
  rw [monomialCode_def, hbool, finrank_partialDerivCode_span_boolMonomial, layeredSet_def,
    Finset.filter_union, Finset.card_union_of_disjoint
      ((layeredSet_disjoint m t l S).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
    card_tauWeight_lt_filter_coord htm hi, Finset.filter_biUnion]
  have hdisj : (S : Set (Fin m → ZMod 2)).PairwiseDisjoint
      (fun s ↦ (suffixBlock m t l s).filter fun v ↦ v i = 1) :=
    fun s₁ hs₁ s₂ hs₂ hne ↦
      (suffixBlock_pairwiseDisjoint m t l S hs₁ hs₂ hne).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [Finset.card_biUnion hdisj,
    Finset.sum_congr rfl fun s hs ↦ card_suffixBlock_filter_coord htm (hS hs) hi,
    Finset.sum_const, smul_eq_mul]

private lemma card_tauWeight_lt_filter_nontarget {m t l : ℕ} (htm : t ≤ m)
    {i : Fin m} (hi : t ≤ i.1) :
    2 * ((Finset.univ.filter fun v : Fin m → ZMod 2 ↦ tauWeight m t v < l).filter
        fun v ↦ v i = 1).card =
      ∑ r ∈ Finset.range l, Nat.choose t r * 2 ^ (m - t) := by
  let L := Finset.univ.filter fun v : Fin m → ZMod 2 ↦ tauWeight m t v < l
  have hflip : ∀ v : Fin m → ZMod 2, tauWeight m t (v + Pi.single i 1) = tauWeight m t v := by
    intro v
    rw [tauWeight_def, tauWeight_def]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hjt : j.1 < t
    · have hne : j ≠ i := fun h ↦ by subst h; omega
      simp [hjt, Pi.single_eq_of_ne hne]
    · simp [hjt]
  have hcard_eq : (L.filter fun v ↦ v i = 1).card = (L.filter fun v ↦ v i = 0).card := by
    refine Finset.card_bij (fun v _ ↦ v + Pi.single i 1) ?_ ?_ ?_
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvL, hvi⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [hflip]; exact (Finset.mem_filter.mp hvL).2⟩, ?_⟩
      simp only [Pi.add_apply, Pi.single_eq_same, hvi]
      decide
    · intro u _ v _ heq
      have hsub := congrArg (· + Pi.single i 1) heq
      have h2 : ∀ w : Fin m → ZMod 2, w + Pi.single i 1 + Pi.single i 1 = w := fun w ↦ by
        ext j; by_cases hji : j = i
        · subst hji; simp only [Pi.add_apply, Pi.single_eq_same, add_assoc]
          rcases zmod_two_eq_zero_or_one_b (w j) with h | h <;> (rw [h]; decide)
        · simp [Pi.single_eq_of_ne hji]
      simpa [h2] using hsub
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvL, hvi⟩
      refine ⟨v + Pi.single i 1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [hflip]; exact (Finset.mem_filter.mp hvL).2⟩, by simp [hvi]⟩, ?_⟩
      ext j; by_cases hji : j = i
      · subst hji; simp only [Pi.add_apply, Pi.single_eq_same, add_assoc]
        rcases zmod_two_eq_zero_or_one_b (v j) with h | h <;> (rw [h]; decide)
      · simp [Pi.single_eq_of_ne hji]
  have hsum := Finset.card_filter_add_card_filter_not (s := L) (p := fun v ↦ v i = 1)
  have hnot : (L.filter fun v ↦ ¬v i = 1) = L.filter fun v ↦ v i = 0 := by
    ext v; simp only [Finset.mem_filter]
    rcases zmod_two_eq_zero_or_one_b (v i) with h | h <;> simp [h]
  rw [hnot, ← hcard_eq, ← two_mul] at hsum
  exact hsum.trans (card_tauWeight_lt htm)

private lemma two_mul_sum_choose_pred_lt {t l : ℕ} (hl1 : 1 ≤ l) (hlt : l ≤ t) :
    2 * (∑ r ∈ Finset.range (l - 1), Nat.choose (t - 1) r) <
      ∑ r ∈ Finset.range l, Nat.choose t r := by
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
  have hid : ∑ r ∈ Finset.range (l' + 1), Nat.choose (t' + 1) r =
      2 * (∑ r ∈ Finset.range l', Nat.choose t' r) + Nat.choose t' l' := by
    clear hl1 hlt
    induction l' with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Nat.choose_succ_succ]
      ring
  have hpos : 0 < Nat.choose t' l' := Nat.choose_pos (by omega)
  omega

/-- Complete shell codes `monomialCode (layeredSet m t l ∅)` for `1 ≤ l ≤ t ≤ m` are strictly
`t`-symmetric and achieve `IsOptimalTSymmetric` at `(t, l, 0)`. -/
theorem isOptimalTSymmetric_shell_code {m t l : ℕ} (hl1 : 1 ≤ l) (hlt : l ≤ t) (htm : t ≤ m) :
    IsOptimalTSymmetric (monomialCode (layeredSet m t l ∅)) t l 0 := by
  let kTilde := ∑ r ∈ Finset.range (l - 1), Nat.choose (t - 1) r * 2 ^ (m - t)
  refine ⟨kTilde, ⟨Finset.univ.filter fun i : Fin m ↦ i.1 < t, card_prefix_finset htm, ?_, ?_⟩,
    ?_, ?_, ?_⟩
  · intro i hi
    have h := finrank_partialDerivCode_layeredSet_target htm (Finset.empty_subset _)
      (Finset.mem_filter.mp hi).2 (l := l)
    simpa [kTilde] using h
  · intro i hi
    have hge : t ≤ i.1 := by
      have hnot : ¬i.1 < t := fun hlt' ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt'⟩)
      omega
    have hbool : boolMonomial (m := m) = fun v x ↦ ∏ j, x j ^ (v j).val := funext boolMonomial_def
    have hdim_i :
        2 * Module.finrank (ZMod 2) (partialDerivCode i (monomialCode (layeredSet m t l ∅))) =
          ∑ r ∈ Finset.range l, Nat.choose t r * 2 ^ (m - t) := by
      rw [monomialCode_def, hbool, finrank_partialDerivCode_span_boolMonomial, layeredSet_def,
        Finset.biUnion_empty, Finset.union_empty]
      exact card_tauWeight_lt_filter_nontarget htm hge
    have hstrict := two_mul_sum_choose_pred_lt hl1 hlt
    have hpow : 0 < 2 ^ (m - t) := Nat.two_pow_pos (m - t)
    have hmul :
        2 * kTilde < ∑ r ∈ Finset.range l, Nat.choose t r * 2 ^ (m - t) := by
      dsimp only [kTilde]
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right hstrict hpow
    omega
  · simp [finrank_monomialCode, card_layeredSet htm (Finset.empty_subset _)]
  · simp only [zero_mul]
    exact Nat.mul_pos (Nat.choose_pos hlt) (Nat.two_pow_pos (m - t))
  · simp [kTilde]

private lemma sum_choose_odd_half (q : ℕ) :
    ∑ i ∈ Finset.range (q + 1), Nat.choose (2 * q + 1) i = 2 ^ (2 * q) := by
  have hsym :
      ∑ i ∈ Finset.range (q + 1), Nat.choose (2 * q + 1) i =
        ∑ i ∈ Finset.Ico (q + 1) (2 * q + 2), Nat.choose (2 * q + 1) i := by
    refine Finset.sum_bij (fun i _ ↦ (2 * q + 1) - i) ?_ ?_ ?_ ?_
    · intro i hi
      have hlt := Finset.mem_range.mp hi
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro a ha b hb h
      have := Finset.mem_range.mp ha
      have := Finset.mem_range.mp hb
      omega
    · intro j hj
      rcases Finset.mem_Ico.mp hj with ⟨h1, h2⟩
      exact ⟨(2 * q + 1) - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i hi
      have hlt := Finset.mem_range.mp hi
      exact (Nat.choose_symm (by omega : i ≤ 2 * q + 1)).symm
  have hsplit :
      (∑ i ∈ Finset.range (q + 1), Nat.choose (2 * q + 1) i) +
          ∑ i ∈ Finset.Ico (q + 1) (2 * q + 2), Nat.choose (2 * q + 1) i =
        ∑ i ∈ Finset.range (2 * q + 2), Nat.choose (2 * q + 1) i :=
    Finset.sum_range_add_sum_Ico _ (by omega)
  have htot : ∑ i ∈ Finset.range (2 * q + 2), Nat.choose (2 * q + 1) i = 2 ^ (2 * q + 1) :=
    Nat.sum_range_choose (2 * q + 1)
  rw [← hsym, htot, pow_succ'] at hsplit
  omega

/-- Strictly partially symmetric non-vacuity witness for `prop_conv`: with `t m = 2 * (m / 4) + 1`,
`l m = m / 4 + 1`, and `C m = monomialCode (layeredSet m (t m) (l m) ∅)`, every `m ≥ 4` satisfies
strict partial symmetry `1 < t m < m`, exact parent rate `1 / 2`, and `IsOptimalTSymmetric`, with
`Monotone t`, `t` unbounded, and the target partial-derivative rate converging to `1 / 2`. -/
theorem exists_prop_conv_strict_partial_witness :
    ∃ (C : ∀ m : ℕ, TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2))
      (t l : ℕ → ℕ) (idx : (m : ℕ) → 1 ≤ m → Fin m),
      Monotone t ∧
      (∀ N : ℕ, ∃ m : ℕ, N ≤ t m) ∧
      (∀ m ≥ 4, 1 < t m ∧ t m < m) ∧
      (∀ m ≥ 4, IsOptimalTSymmetric (C m) (t m) (l m) 0) ∧
      (∀ m ≥ 4, (Module.finrank (ZMod 2) (C m) : ℝ) / (2 ^ m : ℝ) = 1 / 2) ∧
      Filter.Tendsto
        (fun m ↦ if hm : 1 ≤ m then
          (Module.finrank (ZMod 2) (partialDerivCode (idx m hm) (C m)) : ℝ) / (2 ^ (m - 1) : ℝ)
        else 1 / 2)
        Filter.atTop (nhds (1 / 2)) := by
  let t : ℕ → ℕ := fun m ↦ 2 * (m / 4) + 1
  let l : ℕ → ℕ := fun m ↦ m / 4 + 1
  let C : ∀ m : ℕ, TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2) :=
    fun m ↦ monomialCode (layeredSet m (t m) (l m) ∅)
  let idx : (m : ℕ) → 1 ≤ m → Fin m := fun m hm ↦ ⟨0, by omega⟩
  have ht_mono : Monotone t := fun a b hab ↦ by
    dsimp [t]; have := Nat.div_le_div_right (c := 4) hab; omega
  have ht_unbdd : ∀ N : ℕ, ∃ m : ℕ, N ≤ t m := fun N ↦ ⟨4 * N, by dsimp [t]; omega⟩
  have hstrict : ∀ m ≥ 4, 1 < t m ∧ t m < m := fun m hm ↦ by dsimp [t]; omega
  have hopt : ∀ m ≥ 4, IsOptimalTSymmetric (C m) (t m) (l m) 0 := fun m hm ↦
    isOptimalTSymmetric_shell_code (by dsimp [l]; omega) (by dsimp [t, l]; omega)
      (by have := (hstrict m hm).2; omega)
  have hrate : ∀ m ≥ 4, (Module.finrank (ZMod 2) (C m) : ℝ) / (2 ^ m : ℝ) = 1 / 2 := by
    intro m hm
    have htm : t m ≤ m := (hstrict m hm).2.le
    have hdim : Module.finrank (ZMod 2) (C m) = 2 ^ (m - 1) := by
      rw [finrank_monomialCode, card_layeredSet htm (Finset.empty_subset _), Finset.card_empty,
        zero_mul, add_zero, ← Finset.sum_mul]
      dsimp only [t, l]
      rw [sum_choose_odd_half (m / 4), ← pow_add]
      congr 1
      omega
    rw [hdim]
    have hpow : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    have hpos : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
    push_cast
    rw [hpow]
    field_simp [hpos]
  have hR : Filter.Tendsto (fun m ↦ (Module.finrank (ZMod 2) (C m) : ℝ) / (2 ^ m : ℝ))
      Filter.atTop (nhds (1 / 2)) :=
    tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨4, fun m hm ↦ (hrate m hm).symm⟩)
  have hidx : ∀ᶠ m in Filter.atTop, ∀ hm : 1 ≤ m, ∀ i : Fin m,
      Module.finrank (ZMod 2) (partialDerivCode (idx m hm) (C m)) ≤
        Module.finrank (ZMod 2) (partialDerivCode i (C m)) := by
    refine Filter.eventually_atTop.mpr ⟨4, fun m hm hm1 i ↦ ?_⟩
    rcases hopt m hm with ⟨kTilde, ⟨H, _, hHeq, hHgt⟩, _, _, hkTilde_eq⟩
    have h0_lt : (idx m hm1).1 < t m := by dsimp [idx, t]; omega
    have htm : t m ≤ m := (hstrict m hm).2.le
    have hdim0 : Module.finrank (ZMod 2) (partialDerivCode (idx m hm1) (C m)) = kTilde := by
      rw [hkTilde_eq, zero_mul, add_zero]
      simpa using finrank_partialDerivCode_layeredSet_target htm (Finset.empty_subset _) h0_lt
        (l := l m)
    rw [hdim0]
    by_cases hi : i ∈ H
    · exact (hHeq i hi).ge
    · exact (hHgt i hi).le
  refine ⟨C, t, l, idx, ht_mono, ht_unbdd, hstrict, hopt, hrate, ?_⟩
  exact prop_conv C t l (fun _ ↦ 0) (1 / 2) 4 ht_mono ht_unbdd
    (Filter.eventually_atTop.mpr ⟨4, fun m hm ↦ ⟨by have := (hstrict m hm).1; omega,
      (hstrict m hm).2.le⟩⟩)
    hopt hR idx hidx

end LayeredSets

end Papers.arxiv_2104_06084
