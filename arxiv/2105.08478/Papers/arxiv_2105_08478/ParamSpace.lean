module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. van Waaij, B. J. K. Kleijn, "Uncertainty
   quantification and testing in a stochastic block model with two unequal communities",
   arXiv:2105.08478 (v2), https://arxiv.org/abs/2105.08478. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Identifiable Parameter Space, Strata, and Hamming Geometry

Formalizes the identifiable two-community parameter space $\Theta_n$, community-size strata
$\Theta_{n, m}$, global label-flip involution, symmetrized Hamming metric, Hamming balls and
shells, ordered vertex pairs, contingency sets $V_{ab}(\theta, \eta)$, and edge-disagreement
cardinality identities for the planted bi-section stochastic block model under standard Lean
axioms.

## Main declarations

- **Parameter space and strata**: `classOneSize`, `isIdentifiable`, `ParamSpace`, `zeroParam`,
  `paramStratum`, `flipLabel`, and exact cardinality and partition theorems (`card_paramSpace`,
  `card_paramStratum_of_lt`, `card_paramStratum_half`, `card_paramStratum_half_real`,
  `card_paramStratum_pos`, `card_paramStratum_le_choose`, `paramStratum_zero`,
  `biUnion_paramStratum`, `pairwiseDisjoint_paramStratum`).
- **Two-vertex stratum API**: `paramTwoOne`, `zeroParamTwo_ne_paramTwoOne`, `univ_paramSpaceTwo`,
  `paramStratum_two_one`, `erase_zeroParamTwo`, and `erase_paramSpaceTwoOne`.
- **Hamming geometry on `ParamSpace n`**: interaction lemmas with Mathlib's `hammingDist`,
  `symmHammingDist` (`symmHammingDist_triangle`), `hammingBall`
  (`sdiff_hammingBall_one_paramTwoOne`), and `hammingShell` decompositions.
- **Ordered vertex pairs, contingency sets, and edge-disagreement counts**: `upperPairs`,
  `vertexClassPair`, `agreeDisagreePairs`, `disagreeAgreePairs`, individual cardinality formulas
  `card_agreeDisagreePairs_eq` and `card_disagreeAgreePairs_eq`, and combined identities
  `card_agreeDisagreePairs_add_disagreeAgreePairs` and
  `card_agreeDisagreePairs_union_disagreeAgreePairs`.

## Source correspondence

* `withmorepriors.tex`, Section 2 and Appendix B.1.
-/

public section

namespace Papers.arxiv_2105_08478

/-! ### Parameter Space and Community-Size Strata -/

/-- Number of vertices assigned to community `true` (the smaller community) by `θ`. -/
def classOneSize {n : ℕ} (θ : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i ↦ θ i = true)).card

theorem classOneSize_def {n : ℕ} (θ : Fin n → Bool) :
    classOneSize θ = (Finset.univ.filter (fun i ↦ θ i = true)).card := by rfl
theorem classOneSize_le {n : ℕ} (θ : Fin n → Bool) : classOneSize θ ≤ n := by
  rw [classOneSize_def]; exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)
@[simp] theorem classOneSize_const_false (n : ℕ) :
    classOneSize (fun _ : Fin n ↦ false) = 0 := by simp [classOneSize_def]
@[simp] theorem classOneSize_const_true (n : ℕ) :
    classOneSize (fun _ : Fin n ↦ true) = n := by simp [classOneSize_def]

@[simp] theorem classOneSize_eq_zero_iff {n : ℕ} {θ : Fin n → Bool} :
    classOneSize θ = 0 ↔ θ = fun _ ↦ false := by
  rw [classOneSize_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  refine ⟨fun h ↦ funext fun i ↦ ?_, ?_⟩
  · have hi := h (Finset.mem_univ i); cases hθ : θ i <;> simp_all
  · rintro rfl i _; simp

/-- Identifiability predicate defining $\Theta_n$: either `2 * classOneSize θ < n`, or
`2 * classOneSize θ = n` and vertex `0` (when `0 < n`) receives label `false`. -/
def isIdentifiable (n : ℕ) (θ : Fin n → Bool) : Prop :=
  2 * classOneSize θ < n ∨ (2 * classOneSize θ = n ∧ ∀ h : 0 < n, θ ⟨0, h⟩ = false)

theorem isIdentifiable_def (n : ℕ) (θ : Fin n → Bool) :
    isIdentifiable n θ ↔
      2 * classOneSize θ < n ∨ (2 * classOneSize θ = n ∧ ∀ h : 0 < n, θ ⟨0, h⟩ = false) := Iff.rfl
theorem isIdentifiable_iff {n : ℕ} {θ : Fin n → Bool} :
    isIdentifiable n θ ↔
      2 * classOneSize θ < n ∨ (2 * classOneSize θ = n ∧ ∀ h : 0 < n, θ ⟨0, h⟩ = false) := Iff.rfl

/-- Decidability of the identifiability predicate `isIdentifiable n θ`. -/
instance instDecidableIsIdentifiable (n : ℕ) (θ : Fin n → Bool) :
    Decidable (isIdentifiable n θ) := by
  refine decidable_of_iff (2 * classOneSize θ < n ∨
    (2 * classOneSize θ = n ∧ if h : 0 < n then θ ⟨0, h⟩ = false else True)) ?_
  rw [isIdentifiable_def]; by_cases h : 0 < n <;> simp [h]

/-- Canonical identifiable parameter space $\Theta_n$ of two-community labelings on `Fin n`. -/
abbrev ParamSpace (n : ℕ) := {θ : Fin n → Bool // isIdentifiable n θ}

/-- All-`false` parameter in $\Theta_{n, 0}$, corresponding to the Erdős–Rényi submodel. -/
def zeroParam (n : ℕ) : ParamSpace n :=
  ⟨fun _ ↦ false, by
    rw [isIdentifiable_def, classOneSize_const_false, mul_zero]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Or.inr ⟨rfl, fun h ↦ absurd h (Nat.lt_irrefl 0)⟩
    · exact Or.inl hn⟩

/-- `ParamSpace n` is inhabited with canonical basepoint `zeroParam n`. -/
instance instInhabitedParamSpace (n : ℕ) : Inhabited (ParamSpace n) := ⟨zeroParam n⟩
theorem zeroParam_val (n : ℕ) : (zeroParam n).1 = fun _ ↦ false := by rfl
@[simp] theorem zeroParam_apply (n : ℕ) (i : Fin n) : (zeroParam n).1 i = false := by rfl
@[simp] theorem classOneSize_zeroParam (n : ℕ) : classOneSize (zeroParam n).1 = 0 := by
  rw [zeroParam_val, classOneSize_const_false]

/-- Parameter stratum $\Theta_{n, m}$ consisting of identifiable labelings with `m` vertices in
community `true`. -/
def paramStratum (n m : ℕ) : Finset (ParamSpace n) :=
  Finset.univ.filter (fun θ ↦ classOneSize θ.1 = m)

theorem paramStratum_def (n m : ℕ) :
    paramStratum n m = Finset.univ.filter (fun θ ↦ classOneSize θ.1 = m) := by rfl
@[simp] theorem mem_paramStratum {n m : ℕ} {θ : ParamSpace n} :
    θ ∈ paramStratum n m ↔ classOneSize θ.1 = m := by simp [paramStratum_def]
@[simp] theorem paramStratum_zero (n : ℕ) : paramStratum n 0 = {zeroParam n} := by
  ext θ; simp [mem_paramStratum, Subtype.ext_iff, zeroParam_val]

/-- Global label-swapping involution sending `θ i` to `!(θ i)`. -/
def flipLabel {n : ℕ} (θ : Fin n → Bool) : Fin n → Bool := fun i ↦ !(θ i)

theorem flipLabel_def {n : ℕ} (θ : Fin n → Bool) : flipLabel θ = fun i ↦ !(θ i) := by rfl
@[simp] theorem flipLabel_apply {n : ℕ} (θ : Fin n → Bool) (i : Fin n) :
    flipLabel θ i = !(θ i) := by rfl
@[simp] theorem flipLabel_flipLabel {n : ℕ} (θ : Fin n → Bool) :
    flipLabel (flipLabel θ) = θ := by ext i; simp

/-- Flipping all community labels complements `classOneSize` within `n`. -/
theorem classOneSize_flipLabel {n : ℕ} (θ : Fin n → Bool) :
    classOneSize (flipLabel θ) = n - classOneSize θ := by
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n ↦ θ i = true))
      (Finset.univ.filter (fun i : Fin n ↦ flipLabel θ i = true)) := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; simp [flipLabel_apply, h1] at h2
  have hunion : Finset.univ.filter (fun i : Fin n ↦ θ i = true) ∪
      Finset.univ.filter (fun i : Fin n ↦ flipLabel θ i = true) = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      flipLabel_apply]; cases θ i <;> simp
  have hpart : classOneSize θ + classOneSize (flipLabel θ) = n := by
    rw [classOneSize_def, classOneSize_def, ← Finset.card_union_of_disjoint hdisj, hunion,
      Finset.card_fin]
  omega

/-- For `1 ≤ n`, flipping an identifiable labeling yields a non-identifiable labeling. -/
theorem not_isIdentifiable_flipLabel {n : ℕ} (hn : 1 ≤ n) {θ : Fin n → Bool}
    (hθ : isIdentifiable n θ) : ¬ isIdentifiable n (flipLabel θ) := by
  rw [isIdentifiable_def] at hθ ⊢; rw [classOneSize_flipLabel]
  have hle : classOneSize θ ≤ n := classOneSize_le θ
  rcases hθ with hlt | ⟨heq, h0⟩
  · rintro (h1 | ⟨h2, _⟩) <;> omega
  · have hfalse : θ ⟨0, hn⟩ = false := h0 hn
    rintro (h1 | ⟨_, h2⟩)
    · omega
    · have h0' : flipLabel θ ⟨0, hn⟩ = false := h2 hn; simp [flipLabel_apply, hfalse] at h0'

/-- Every labeling or its label-flipped partner is identifiable. -/
theorem isIdentifiable_or_flipLabel {n : ℕ} (θ : Fin n → Bool) :
    isIdentifiable n θ ∨ isIdentifiable n (flipLabel θ) := by
  rw [isIdentifiable_def, isIdentifiable_def, classOneSize_flipLabel]
  have hle : classOneSize θ ≤ n := classOneSize_le θ
  rcases Nat.lt_trichotomy (2 * classOneSize θ) n with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Or.inl (Or.inr ⟨by omega, fun h ↦ absurd h (Nat.lt_irrefl 0)⟩)
    · cases h0 : θ ⟨0, hn⟩
      · exact Or.inl (Or.inr ⟨heq, fun _ ↦ h0⟩)
      · exact Or.inr (Or.inr ⟨by omega, fun _ ↦ by simp [flipLabel_apply, h0]⟩)
  · exact Or.inr (Or.inl (by omega))

/-- Every identifiable labeling has `classOneSize θ.1 ≤ n / 2`. -/
theorem classOneSize_le_half {n : ℕ} (θ : ParamSpace n) : classOneSize θ.1 ≤ n / 2 := by
  have hθ := θ.2; rw [isIdentifiable_def] at hθ; rcases hθ with hlt | ⟨heq, _⟩ <;> omega

/-- For `1 ≤ n`, the identifiable parameter space has cardinality $|\Theta_n| = 2^{n - 1}$. -/
theorem card_paramSpace {n : ℕ} (hn : 1 ≤ n) : Fintype.card (ParamSpace n) = 2 ^ (n - 1) := by
  classical
  let f : ParamSpace n ⊕ ParamSpace n → (Fin n → Bool) :=
    Sum.elim (fun θ ↦ θ.1) (fun θ ↦ flipLabel θ.1)
  have hf_inj : Function.Injective f := by
    rintro (a | a) (b | b) hab
    · exact congrArg Sum.inl (Subtype.ext hab)
    · simp only [f, Sum.elim_inl, Sum.elim_inr] at hab
      exact absurd (hab ▸ a.2) (not_isIdentifiable_flipLabel hn b.2)
    · simp only [f, Sum.elim_inr, Sum.elim_inl] at hab
      exact absurd (hab.symm ▸ b.2) (not_isIdentifiable_flipLabel hn a.2)
    · have h' : a.1 = b.1 := by simpa [f, flipLabel_flipLabel] using congrArg flipLabel hab
      exact congrArg Sum.inr (Subtype.ext h')
  have hf_surj : Function.Surjective f := fun θ ↦ by
    rcases isIdentifiable_or_flipLabel θ with hθ | hθ
    · exact ⟨Sum.inl ⟨θ, hθ⟩, rfl⟩
    · exact ⟨Sum.inr ⟨flipLabel θ, hθ⟩, by simp [f]⟩
  have hbij : 2 * Fintype.card (ParamSpace n) = 2 ^ n := by
    simpa [Fintype.card_sum, two_mul] using Fintype.card_of_bijective ⟨hf_inj, hf_surj⟩
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  omega

private def classOneFinset {n : ℕ} (θ : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ θ i = true)
private lemma classOneFinset_card {n : ℕ} (θ : Fin n → Bool) :
    (classOneFinset θ).card = classOneSize θ := rfl
private lemma classOneFinset_injective {n : ℕ} :
    Function.Injective (classOneFinset : (Fin n → Bool) → Finset (Fin n)) := by
  intro θ η h; ext i; have hi := Finset.ext_iff.mp h i
  simp only [classOneFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  cases h1 : θ i <;> cases h2 : η i <;> simp_all

/-- For `2 * m < n`, the stratum $\Theta_{n, m}$ has cardinality $\binom{n}{m}$. -/
theorem card_paramStratum_of_lt {n m : ℕ} (hm : 2 * m < n) :
    (paramStratum n m).card = n.choose m := by
  have hchoose : n.choose m = ((Finset.univ : Finset (Fin n)).powersetCard m).card := by simp
  rw [hchoose]
  refine Finset.card_bij (fun θ _ ↦ classOneFinset θ.1) ?_ ?_ ?_
  · intro θ hθ; rw [mem_paramStratum] at hθ
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [classOneFinset_card, hθ]⟩
  · intro θ₁ _ θ₂ _ h; exact Subtype.ext (classOneFinset_injective h)
  · intro s hs; rw [Finset.mem_powersetCard] at hs
    let θ : Fin n → Bool := fun i ↦ decide (i ∈ s)
    have hfilt : Finset.univ.filter (fun i : Fin n ↦ θ i = true) = s := by ext i; simp [θ]
    have hcard : classOneSize θ = m := by rw [classOneSize_def, hfilt, hs.2]
    refine ⟨⟨θ, (isIdentifiable_def n θ).mpr (Or.inl (by omega))⟩, mem_paramStratum.mpr hcard, ?_⟩
    ext i; simp [classOneFinset, θ]

/-- For `1 ≤ n` even, the balanced stratum satisfies $2 |\Theta_{n, n/2}| = \binom{n}{n/2}$. -/
theorem card_paramStratum_half {n : ℕ} (hn : 1 ≤ n) (heven : Even n) :
    2 * (paramStratum n (n / 2)).card = n.choose (n / 2) := by
  classical
  obtain ⟨k, hk⟩ := heven
  have hchoose :
      n.choose (n / 2) = ((Finset.univ : Finset (Fin n)).powersetCard (n / 2)).card := by simp
  have hpow : (Finset.univ : Finset (Fin n)).powersetCard (n / 2) =
      (paramStratum n (n / 2)).image (fun θ ↦ classOneFinset θ.1) ∪
        (paramStratum n (n / 2)).image (fun θ ↦ classOneFinset (flipLabel θ.1)) := by
    ext s; simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_union,
      Finset.mem_image, mem_paramStratum]
    constructor
    · intro hs
      let θ : Fin n → Bool := fun i ↦ decide (i ∈ s)
      have hfilt : Finset.univ.filter (fun i : Fin n ↦ θ i = true) = s := by ext i; simp [θ]
      have hcard : classOneSize θ = n / 2 := by rw [classOneSize_def, hfilt, hs]
      have h2m : 2 * classOneSize θ = n := by omega
      cases h0 : θ ⟨0, hn⟩
      · exact Or.inl ⟨⟨θ, (isIdentifiable_def n θ).mpr (Or.inr ⟨h2m, fun _ ↦ h0⟩)⟩, hcard, hfilt⟩
      · have hfc : classOneSize (flipLabel θ) = n / 2 := by
          rw [classOneSize_flipLabel, hcard]; omega
        have hid : isIdentifiable n (flipLabel θ) := (isIdentifiable_def n (flipLabel θ)).mpr
          (Or.inr ⟨by omega, fun _ ↦ by simp [flipLabel_apply, h0]⟩)
        refine Or.inr ⟨⟨flipLabel θ, hid⟩, hfc, ?_⟩; ext i; simp [classOneFinset, θ]
    · rintro (⟨θ, hθ, rfl⟩ | ⟨θ, hθ, rfl⟩)
      · rw [classOneFinset_card, hθ]
      · rw [classOneFinset_card, classOneSize_flipLabel, hθ]; omega
  have hdisj : Disjoint ((paramStratum n (n / 2)).image (fun θ ↦ classOneFinset θ.1))
      ((paramStratum n (n / 2)).image (fun θ ↦ classOneFinset (flipLabel θ.1))) := by
    rw [Finset.disjoint_left]; rintro s hs1 hs2
    rw [Finset.mem_image] at hs1 hs2; obtain ⟨θ₁, _, rfl⟩ := hs1; obtain ⟨θ₂, _, h12⟩ := hs2
    have heq : θ₂.1 = flipLabel θ₁.1 := by
      simpa [flipLabel_flipLabel] using congrArg flipLabel (classOneFinset_injective h12)
    exact not_isIdentifiable_flipLabel hn θ₁.2 (heq ▸ θ₂.2)
  have hcard1 : ((paramStratum n (n / 2)).image (fun θ ↦ classOneFinset θ.1)).card =
      (paramStratum n (n / 2)).card :=
    Finset.card_image_of_injective _ fun a b hab ↦ Subtype.ext (classOneFinset_injective hab)
  have hcard2 : ((paramStratum n (n / 2)).image (fun θ ↦ classOneFinset (flipLabel θ.1))).card =
      (paramStratum n (n / 2)).card :=
    Finset.card_image_of_injective _ fun a b hab ↦ by
      have h := classOneFinset_injective hab
      exact Subtype.ext (by simpa [flipLabel_flipLabel] using congrArg flipLabel h)
  rw [hchoose, hpow, Finset.card_union_of_disjoint hdisj, hcard1, hcard2, ← two_mul]

/-- Real-valued balanced-stratum cardinality $|\Theta_{n, n/2}| = \frac{1}{2} \binom{n}{n/2}$. -/
theorem card_paramStratum_half_real {n : ℕ} (hn : 1 ≤ n) (heven : Even n) :
    ((paramStratum n (n / 2)).card : ℝ) = (1 / 2 : ℝ) * (n.choose (n / 2) : ℝ) := by
  have h := congrArg (fun k : ℕ ↦ (k : ℝ)) (card_paramStratum_half hn heven)
  push_cast at h; linarith

/-- Every stratum $\Theta_{n, m}$ with `m ≤ n / 2` is nonempty. -/
theorem card_paramStratum_pos {n m : ℕ} (hm : m ≤ n / 2) : 0 < (paramStratum n m).card := by
  refine Finset.card_pos.mpr ?_
  let θ : Fin n → Bool := fun i ↦ decide (n - m ≤ i.1)
  have hmn : m ≤ n := le_trans hm (Nat.div_le_self n 2)
  have hcard : classOneSize θ = m := by
    have hset : Finset.univ.filter (fun i : Fin n ↦ θ i = true) =
        Finset.univ.filter (fun i : Fin n ↦ n - m ≤ i.1) := by ext i; simp [θ]
    rw [classOneSize_def, hset]
    have hbij :
        (Finset.univ.filter (fun i : Fin n ↦ n - m ≤ i.1)).card = (Finset.range m).card := by
      refine Finset.card_bij (fun i _ ↦ i.1 - (n - m)) ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_filter] at hi; rw [Finset.mem_range]; have := i.isLt; omega
      · intro i hi j hj hij; rw [Finset.mem_filter] at hi hj; ext; omega
      · intro k hk; rw [Finset.mem_range] at hk
        exact ⟨⟨n - m + k, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
    rw [hbij, Finset.card_range]
  have hident : isIdentifiable n θ := by
    rw [isIdentifiable_def, hcard]
    rcases Nat.lt_or_eq_of_le (show 2 * m ≤ n by omega) with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, fun h0 ↦ by simp only [θ, decide_eq_false_iff_not]; omega⟩
  exact ⟨⟨θ, hident⟩, mem_paramStratum.mpr hcard⟩

/-- Every stratum $\Theta_{n, m}$ has at most $\binom{n}{m}$ elements. -/
theorem card_paramStratum_le_choose (n m : ℕ) : (paramStratum n m).card ≤ n.choose m := by
  have hchoose : n.choose m = ((Finset.univ : Finset (Fin n)).powersetCard m).card := by simp
  rw [hchoose]
  refine Finset.card_le_card_of_injOn (fun θ ↦ classOneFinset θ.1) ?_ ?_
  · intro θ hθ; rw [Finset.mem_coe, mem_paramStratum] at hθ
    exact Finset.mem_coe.mpr
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [classOneFinset_card, hθ]⟩)
  · intro θ₁ _ θ₂ _ h; exact Subtype.ext (classOneFinset_injective h)

/-- The strata $\Theta_{n, m}$ for `m ≤ n / 2` partition $\Theta_n$. -/
theorem biUnion_paramStratum (n : ℕ) :
    (Finset.range (n / 2 + 1)).biUnion (paramStratum n) = Finset.univ := by
  ext θ
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_paramStratum, Finset.mem_univ, iff_true]
  exact ⟨classOneSize θ.1, Nat.lt_succ_of_le (classOneSize_le_half θ), rfl⟩

/-- Distinct strata $\Theta_{n, m_1}, \Theta_{n, m_2}$ are disjoint. -/
theorem pairwiseDisjoint_paramStratum (n : ℕ) :
    (Set.univ : Set ℕ).PairwiseDisjoint (paramStratum n) := by
  intro m₁ _ m₂ _ hne; simp only [Function.onFun, Finset.disjoint_left, mem_paramStratum]
  intro θ h1 h2; exact hne (h1.symm.trans h2)

/-! ### Reusable Two-Vertex (`n = 2`) Stratum API -/

/-- The unique balanced identifiable labeling `(false, true)` in $\Theta_{2, 1}$. -/
def paramTwoOne : ParamSpace 2 :=
  ⟨fun i ↦ decide (i.1 = 1), by
    rw [isIdentifiable_def]; right; refine ⟨?_, fun _ ↦ rfl⟩; rw [classOneSize_def]; decide⟩

@[simp] theorem paramTwoOne_apply_zero : paramTwoOne.1 0 = false := by rfl
@[simp] theorem paramTwoOne_apply_one : paramTwoOne.1 1 = true := by rfl
@[simp] theorem classOneSize_paramTwoOne : classOneSize paramTwoOne.1 = 1 := by
  rw [classOneSize_def]; decide

/-- On `n = 2` vertices, `zeroParam 2` and `paramTwoOne` are distinct parameters. -/
theorem zeroParamTwo_ne_paramTwoOne : zeroParam 2 ≠ paramTwoOne := by
  intro h; have h1 := congrArg (fun θ : ParamSpace 2 ↦ θ.1 1) h
  rw [zeroParam_apply, paramTwoOne_apply_one] at h1; exact Bool.false_ne_true h1

/-- Enumeration of the two-element identifiable parameter space $\Theta_2$. -/
theorem univ_paramSpaceTwo :
    (Finset.univ : Finset (ParamSpace 2)) = {zeroParam 2, paramTwoOne} := by
  ext θ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hident := θ.2; rw [isIdentifiable_def, classOneSize_def] at hident
  cases h0 : θ.1 0 <;> cases h1 : θ.1 1
  · left; apply Subtype.ext; ext i; fin_cases i <;> simp [h0, h1]
  · right; apply Subtype.ext; ext i
    fin_cases i <;> simp [paramTwoOne_apply_zero, paramTwoOne_apply_one, h0, h1]
  · exfalso
    have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ θ.1 i = true) = {0} := by
      ext i; fin_cases i <;> simp [h0, h1]
    rw [hfilt, Finset.card_singleton] at hident
    rcases hident with _ | ⟨_, hzero⟩
    · omega
    · have h0_false := hzero (by decide); simp [h0] at h0_false
  · exfalso
    have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ θ.1 i = true) = Finset.univ := by
      ext i; fin_cases i <;> simp [h0, h1]
    rw [hfilt, Finset.card_fin] at hident; rcases hident with _ | ⟨_, _⟩ <;> omega

/-- Stratum $\Theta_{2, 1}$ consists solely of `paramTwoOne`. -/
theorem paramStratum_two_one : paramStratum 2 1 = {paramTwoOne} := by
  ext θ; have hmem : θ ∈ (Finset.univ : Finset (ParamSpace 2)) := Finset.mem_univ θ
  rw [univ_paramSpaceTwo, Finset.mem_insert, Finset.mem_singleton] at hmem
  rw [mem_paramStratum, Finset.mem_singleton]
  rcases hmem with rfl | rfl
  · simp [zeroParamTwo_ne_paramTwoOne]
  · simp [classOneSize_paramTwoOne]

/-- Removing `zeroParam 2` from $\Theta_2$ leaves `{paramTwoOne}`. -/
theorem erase_zeroParamTwo : Finset.univ.erase (zeroParam 2) = {paramTwoOne} := by
  rw [univ_paramSpaceTwo]; ext θ
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨hne, h⟩ ↦ h.resolve_left hne,
    fun h ↦ ⟨h ▸ zeroParamTwo_ne_paramTwoOne.symm, Or.inr h⟩⟩

/-- Removing `paramTwoOne` from $\Theta_2$ leaves `{zeroParam 2}`. -/
theorem erase_paramSpaceTwoOne : Finset.univ.erase paramTwoOne = {zeroParam 2} := by
  rw [univ_paramSpaceTwo]; ext θ
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨hne, h⟩ ↦ h.resolve_right hne,
    fun h ↦ ⟨h ▸ zeroParamTwo_ne_paramTwoOne, Or.inl h⟩⟩

/-! ### Hamming Geometry, Balls, and Shells on `ParamSpace n` -/

private lemma card_filter_ne_eq_hammingDist {n : ℕ} (θ η : Fin n → Bool) :
    (Finset.univ.filter (fun i ↦ θ i ≠ η i)).card = hammingDist θ η := rfl

/-- The Hamming distance between two labelings on `Fin n` is at most `n`. -/
theorem hammingDist_le {n : ℕ} (θ η : Fin n → Bool) : hammingDist θ η ≤ n :=
  hammingDist_le_card_fintype.trans_eq (Fintype.card_fin n)

/-- Flipping the left labeling complements `hammingDist` within `n`. -/
theorem hammingDist_flipLabel_left {n : ℕ} (θ η : Fin n → Bool) :
    hammingDist (flipLabel θ) η = n - hammingDist θ η := by
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n ↦ θ i ≠ η i))
      (Finset.univ.filter (fun i : Fin n ↦ flipLabel θ i ≠ η i)) := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2
    cases hθ : θ i <;> cases hη : η i <;> simp_all [flipLabel_apply]
  have hunion : Finset.univ.filter (fun i : Fin n ↦ θ i ≠ η i) ∪
      Finset.univ.filter (fun i : Fin n ↦ flipLabel θ i ≠ η i) = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      flipLabel_apply]; cases θ i <;> cases η i <;> simp
  have hpart : hammingDist θ η + hammingDist (flipLabel θ) η = n := by
    rw [← card_filter_ne_eq_hammingDist, ← card_filter_ne_eq_hammingDist,
      ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
  omega

/-- Flipping the right labeling complements `hammingDist` within `n`. -/
theorem hammingDist_flipLabel_right {n : ℕ} (θ η : Fin n → Bool) :
    hammingDist θ (flipLabel η) = n - hammingDist θ η := by
  rw [hammingDist_comm, hammingDist_flipLabel_left, hammingDist_comm]

/-- For `1 ≤ n`, two identifiable parameters always satisfy $k(\theta, \eta) < n$. -/
theorem hammingDist_lt_of_mem {n : ℕ} (hn : 1 ≤ n) (θ η : ParamSpace n) :
    hammingDist θ.1 η.1 < n := by
  rcases Nat.lt_or_eq_of_le (hammingDist_le θ.1 η.1) with hlt | heq
  · exact hlt
  · exfalso
    have hcompl : Finset.univ.filter (fun i : Fin n ↦ θ.1 i ≠ η.1 i) = Finset.univ := by
      apply Finset.eq_univ_of_card; rw [card_filter_ne_eq_hammingDist, heq, Fintype.card_fin]
    have hflip : η.1 = flipLabel θ.1 := by
      ext i
      have hi : i ∈ Finset.univ.filter (fun i : Fin n ↦ θ.1 i ≠ η.1 i) := by
        rw [hcompl]; exact Finset.mem_univ i
      rw [Finset.mem_filter] at hi
      cases h1 : θ.1 i <;> cases h2 : η.1 i <;> simp_all [flipLabel_apply]
    exact not_isIdentifiable_flipLabel hn θ.2 (hflip ▸ η.2)

/-- Distinct labelings have strictly positive Hamming distance. -/
theorem hammingDist_pos_of_ne {n : ℕ} {θ η : Fin n → Bool} (h : θ ≠ η) :
    0 < hammingDist θ η := hammingDist_pos.mpr h

/-- Symmetrized Hamming distance $m_n(\theta, \eta) = \min(k(\theta, \eta), n - k(\theta, \eta))$
accounting for global label-flip equivalence. -/
def symmHammingDist {n : ℕ} (θ η : Fin n → Bool) : ℕ :=
  min (hammingDist θ η) (n - hammingDist θ η)

theorem symmHammingDist_def {n : ℕ} (θ η : Fin n → Bool) :
    symmHammingDist θ η = min (hammingDist θ η) (n - hammingDist θ η) := by rfl
theorem symmHammingDist_comm {n : ℕ} (θ η : Fin n → Bool) :
    symmHammingDist θ η = symmHammingDist η θ := by
  simp only [symmHammingDist_def, hammingDist_comm]
@[simp] theorem symmHammingDist_self {n : ℕ} (θ : Fin n → Bool) :
    symmHammingDist θ θ = 0 := by simp [symmHammingDist_def]
theorem symmHammingDist_le {n : ℕ} (θ η : Fin n → Bool) :
    symmHammingDist θ η ≤ n / 2 := by rw [symmHammingDist_def]; omega

/-- Triangle inequality for the symmetrized Hamming distance `symmHammingDist`. -/
theorem symmHammingDist_triangle {n : ℕ} (θ ξ η : Fin n → Bool) :
    symmHammingDist θ η ≤ symmHammingDist θ ξ + symmHammingDist ξ η := by
  have hle1 := hammingDist_le θ ξ; have hle2 := hammingDist_le ξ η
  have hle3 := hammingDist_le θ η; have h1 := hammingDist_triangle θ ξ η
  have h2 := hammingDist_triangle (flipLabel θ) ξ η
  have h3 := hammingDist_triangle θ ξ (flipLabel η)
  have h4 := hammingDist_triangle θ (flipLabel ξ) η
  rw [hammingDist_flipLabel_left, hammingDist_flipLabel_left] at h2
  rw [hammingDist_flipLabel_right, hammingDist_flipLabel_right] at h3
  rw [hammingDist_flipLabel_right, hammingDist_flipLabel_left] at h4
  simp only [symmHammingDist_def]; omega

/-- Open symmetrized Hamming ball
$B_k(\theta) = \{\eta \in \Theta_n : m_n(\theta, \eta) < k\}$. -/
def hammingBall (n k : ℕ) (θ : ParamSpace n) : Finset (ParamSpace n) :=
  Finset.univ.filter (fun η ↦ symmHammingDist θ.1 η.1 < k)

theorem hammingBall_def (n k : ℕ) (θ : ParamSpace n) :
    hammingBall n k θ = Finset.univ.filter (fun η ↦ symmHammingDist θ.1 η.1 < k) := by rfl
@[simp] theorem mem_hammingBall {n k : ℕ} {θ η : ParamSpace n} :
    η ∈ hammingBall n k θ ↔ symmHammingDist θ.1 η.1 < k := by simp [hammingBall_def]
theorem mem_hammingBall_self {n k : ℕ} (hk : 0 < k) (θ : ParamSpace n) :
    θ ∈ hammingBall n k θ := by simp [hk]

/-- Complement of the radius-`1` symmetrized Hamming ball around `paramTwoOne` in $\Theta_2$. -/
theorem sdiff_hammingBall_one_paramTwoOne :
    Finset.univ \ hammingBall 2 1 paramTwoOne = {zeroParam 2} := by
  ext θ; have hmem : θ ∈ (Finset.univ : Finset (ParamSpace 2)) := Finset.mem_univ θ
  rw [univ_paramSpaceTwo, Finset.mem_insert, Finset.mem_singleton] at hmem
  have hdist01 : symmHammingDist paramTwoOne.1 (zeroParam 2).1 = 1 := by
    have hhd : hammingDist paramTwoOne.1 (zeroParam 2).1 = 1 := by
      rw [← card_filter_ne_eq_hammingDist]; decide
    rw [symmHammingDist_def, hhd]; decide
  simp only [Finset.mem_sdiff, Finset.mem_univ, mem_hammingBall, not_lt, true_and,
    Finset.mem_singleton]
  rcases hmem with rfl | rfl <;> [simp [hdist01]; simp [zeroParamTwo_ne_paramTwoOne.symm]]

/-- Hamming shell $V_{n, k}(\theta) = \{\eta \in \Theta_n : k(\theta, \eta) = k\}$. -/
def hammingShell (n k : ℕ) (θ : ParamSpace n) : Finset (ParamSpace n) :=
  Finset.univ.filter (fun η ↦ hammingDist θ.1 η.1 = k)

theorem hammingShell_def (n k : ℕ) (θ : ParamSpace n) :
    hammingShell n k θ = Finset.univ.filter (fun η ↦ hammingDist θ.1 η.1 = k) := by rfl
@[simp] theorem mem_hammingShell {n k : ℕ} {θ η : ParamSpace n} :
    η ∈ hammingShell n k θ ↔ hammingDist θ.1 η.1 = k := by simp [hammingShell_def]
@[simp] theorem hammingShell_zero (n : ℕ) (θ : ParamSpace n) : hammingShell n 0 θ = {θ} := by
  ext η
  rw [mem_hammingShell, hammingDist_eq_zero, Finset.mem_singleton, Subtype.ext_iff, eq_comm]

/-- Each Hamming shell $V_{n, k}(\theta)$ has at most $\binom{n}{k}$ elements. -/
theorem card_hammingShell_le_choose (n k : ℕ) (θ : ParamSpace n) :
    (hammingShell n k θ).card ≤ n.choose k := by
  have hchoose : n.choose k = ((Finset.univ : Finset (Fin n)).powersetCard k).card := by simp
  rw [hchoose]
  refine Finset.card_le_card_of_injOn (fun η ↦ Finset.univ.filter (fun i ↦ θ.1 i ≠ η.1 i)) ?_ ?_
  · intro η hη; rw [Finset.mem_coe, mem_hammingShell] at hη
    exact Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by rw [card_filter_ne_eq_hammingDist, hη]⟩)
  · intro η₁ _ η₂ _ h; apply Subtype.ext; ext i; have hi := Finset.ext_iff.mp h i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    cases h0 : θ.1 i <;> cases h1 : η₁.1 i <;> cases h2 : η₂.1 i <;> simp_all

theorem hammingShell_eq_empty_of_ge {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k) (θ : ParamSpace n) :
    hammingShell n k θ = ∅ := by
  ext η; simp only [mem_hammingShell, Finset.notMem_empty, iff_false]
  have hlt := hammingDist_lt_of_mem hn θ η; omega

/-- Partition of $\Theta_n \setminus \{\theta\}$ into Hamming shells $V_{n, k}(\theta)$ for
`1 ≤ k < n`. -/
theorem erase_univ_eq_biUnion_hammingShell {n : ℕ} (hn : 1 ≤ n) (θ : ParamSpace n) :
    Finset.univ.erase θ = (Finset.Ico 1 n).biUnion (fun k ↦ hammingShell n k θ) := by
  ext η
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_biUnion, Finset.mem_Ico,
    mem_hammingShell]
  refine ⟨fun hne ↦ ⟨hammingDist θ.1 η.1, ⟨hammingDist_pos_of_ne fun h ↦ hne (Subtype.ext h.symm),
    hammingDist_lt_of_mem hn θ η⟩, rfl⟩, ?_⟩
  rintro ⟨k, ⟨hk1, _⟩, hk⟩ rfl; simp only [hammingDist_self] at hk; omega

/-- Partition of $\Theta_n \setminus B_k(\theta)$ into Hamming shells $V_{n, j}(\theta)$ for
`k ≤ j ≤ n - k`. -/
theorem sdiff_hammingBall_eq_biUnion_hammingShell (n k : ℕ) (θ : ParamSpace n) :
    Finset.univ \ hammingBall n k θ =
      (Finset.Icc k (n - k)).biUnion (fun j ↦ hammingShell n j θ) := by
  ext η
  simp only [Finset.mem_sdiff, Finset.mem_univ, mem_hammingBall, not_lt, true_and,
    Finset.mem_biUnion, Finset.mem_Icc, mem_hammingShell, symmHammingDist_def, le_min_iff]
  have hle : hammingDist θ.1 η.1 ≤ n := hammingDist_le θ.1 η.1
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hammingDist θ.1 η.1, ⟨h1, by omega⟩, rfl⟩,
    fun ⟨j, ⟨hj1, hj2⟩, hj⟩ ↦ by subst hj; omega⟩

theorem pairwiseDisjoint_hammingShell (n : ℕ) (θ : ParamSpace n) :
    (Set.univ : Set ℕ).PairwiseDisjoint (fun k ↦ hammingShell n k θ) := by
  intro j _ k _ hne; simp only [Function.onFun, Finset.disjoint_left, mem_hammingShell]
  intro η hj hk; exact hne (hj.symm.trans hk)

/-! ### Ordered Vertex Pairs, Contingency Sets, and Edge-Disagreement Counts -/

/-- Set of ordered vertex pairs `(i, j)` with `i < j` in `Fin n`. -/
def upperPairs (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter (fun e ↦ e.1 < e.2)

theorem upperPairs_def (n : ℕ) : upperPairs n = Finset.univ.filter (fun e ↦ e.1 < e.2) := by rfl
@[simp] theorem mem_upperPairs {n : ℕ} {e : Fin n × Fin n} :
    e ∈ upperPairs n ↔ e.1 < e.2 := by simp [upperPairs_def]

/-- There are $\binom{n}{2}$ ordered vertex pairs `i < j` in `Fin n`. -/
theorem card_upperPairs (n : ℕ) : (upperPairs n).card = n.choose 2 := by
  have hchoose : n.choose 2 = ((Finset.univ : Finset (Fin n)).powersetCard 2).card := by simp
  rw [hchoose]
  refine Finset.card_bij (fun e _ ↦ ({e.1, e.2} : Finset (Fin n))) ?_ ?_ ?_
  · intro e he; rw [mem_upperPairs] at he
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair he.ne⟩
  · intro e₁ he₁ e₂ he₂ h; rw [mem_upperPairs] at he₁ he₂
    have ha : e₁.1 ∈ ({e₂.1, e₂.2} : Finset (Fin n)) := h ▸ Finset.mem_insert_self _ _
    have hb : e₁.2 ∈ ({e₂.1, e₂.2} : Finset (Fin n)) :=
      h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hc : e₂.1 ∈ ({e₁.1, e₁.2} : Finset (Fin n)) := h.symm ▸ Finset.mem_insert_self _ _
    have hd : e₂.2 ∈ ({e₁.1, e₁.2} : Finset (Fin n)) :=
      h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd; ext <;> omega
  · intro s hs; rw [Finset.mem_powersetCard] at hs
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨(a, b), mem_upperPairs.mpr hlt, rfl⟩
    · exact ⟨(b, a), mem_upperPairs.mpr hgt, by simp [Finset.pair_comm]⟩

theorem two_mul_card_upperPairs (n : ℕ) : 2 * (upperPairs n).card = n * (n - 1) := by
  rw [card_upperPairs, Nat.choose_two_right]
  have heven : Even (n * (n - 1)) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · refine ⟨(2 * k + 1) * k, ?_⟩; simp only [Nat.add_sub_cancel]; ring
  obtain ⟨m, hm⟩ := heven; omega

theorem upperPairs_two : upperPairs 2 = {(0, 1)} := by
  ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [mem_upperPairs]

/-- Contingency set $V_{ab}(\theta, \eta) = \{i : \theta_i = a \wedge \eta_i = b\}$ classifying
vertices in `Fin n` by their joint labels under `θ` and `η`. -/
def vertexClassPair {n : ℕ} (θ η : Fin n → Bool) (a b : Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ θ i = a ∧ η i = b)

theorem vertexClassPair_def {n : ℕ} (θ η : Fin n → Bool) (a b : Bool) :
    vertexClassPair θ η a b = Finset.univ.filter (fun i ↦ θ i = a ∧ η i = b) := by rfl
@[simp] theorem mem_vertexClassPair {n : ℕ} {θ η : Fin n → Bool} {a b : Bool} {i : Fin n} :
    i ∈ vertexClassPair θ η a b ↔ θ i = a ∧ η i = b := by simp [vertexClassPair_def]

private lemma disjoint_vertexClassPair {n : ℕ} (θ η : Fin n → Bool) {a₁ b₁ a₂ b₂ : Bool}
    (h : (a₁, b₁) ≠ (a₂, b₂)) :
    Disjoint (vertexClassPair θ η a₁ b₁) (vertexClassPair θ η a₂ b₂) := by
  rw [Finset.disjoint_left]; intro i h1 h2; rw [mem_vertexClassPair] at h1 h2
  exact h (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))

private lemma vertexClassPair_swap {n : ℕ} (θ η : Fin n → Bool) (a b : Bool) :
    vertexClassPair η θ a b = vertexClassPair θ η b a := by ext i; simp [and_comm]

/-- The four contingency sets $V_{00}, V_{01}, V_{10}, V_{11}$ partition the `n` vertices:
$|V_{00}| + |V_{01}| + |V_{10}| + |V_{11}| = n$. -/
theorem card_vertexClassPair_sum {n : ℕ} (θ η : Fin n → Bool) :
    (vertexClassPair θ η false false).card + (vertexClassPair θ η false true).card +
      (vertexClassPair θ η true false).card + (vertexClassPair θ η true true).card = n := by
  have hd1 : Disjoint (vertexClassPair θ η false false) (vertexClassPair θ η false true) :=
    disjoint_vertexClassPair θ η (by decide)
  have hd2 : Disjoint (vertexClassPair θ η false false ∪ vertexClassPair θ η false true)
      (vertexClassPair θ η true false) :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_vertexClassPair θ η (by decide), disjoint_vertexClassPair θ η (by decide)⟩
  have hd3 : Disjoint (vertexClassPair θ η false false ∪ vertexClassPair θ η false true ∪
      vertexClassPair θ η true false) (vertexClassPair θ η true true) :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨disjoint_vertexClassPair θ η (by decide), disjoint_vertexClassPair θ η (by decide)⟩,
      disjoint_vertexClassPair θ η (by decide)⟩
  have huniv : vertexClassPair θ η false false ∪ vertexClassPair θ η false true ∪
      vertexClassPair θ η true false ∪ vertexClassPair θ η true true = Finset.univ := by
    ext i; simp only [Finset.mem_union, mem_vertexClassPair, Finset.mem_univ, iff_true]
    cases θ i <;> cases η i <;> simp
  rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2,
    ← Finset.card_union_of_disjoint hd3, huniv, Finset.card_fin]

/-- The mismatched contingency sets satisfy $|V_{10}| + |V_{01}| = k(\theta, \eta)$. -/
theorem card_vertexClassPair_diff_eq_hammingDist {n : ℕ} (θ η : Fin n → Bool) :
    (vertexClassPair θ η true false).card + (vertexClassPair θ η false true).card =
      hammingDist θ η := by
  have hunion : vertexClassPair θ η true false ∪ vertexClassPair θ η false true =
      Finset.univ.filter (fun i ↦ θ i ≠ η i) := by
    ext i; simp only [Finset.mem_union, mem_vertexClassPair, Finset.mem_filter, Finset.mem_univ,
      true_and]; cases θ i <;> cases η i <;> simp
  rw [← Finset.card_union_of_disjoint (disjoint_vertexClassPair θ η (by decide)), hunion,
    card_filter_ne_eq_hammingDist]

/-- The matched contingency sets satisfy $|V_{00}| + |V_{11}| = n - k(\theta, \eta)$. -/
theorem card_vertexClassPair_same_eq_sub_hammingDist {n : ℕ} (θ η : Fin n → Bool) :
    (vertexClassPair θ η false false).card + (vertexClassPair θ η true true).card =
      n - hammingDist θ η := by
  have hsum := card_vertexClassPair_sum θ η
  have hdiff := card_vertexClassPair_diff_eq_hammingDist θ η
  omega

/-- Edge-disagreement set $D_1(\theta, \eta) = \{(i, j) : i < j, \theta_i = \theta_j,
\eta_i \neq \eta_j\}$. -/
def agreeDisagreePairs {n : ℕ} (θ η : Fin n → Bool) : Finset (Fin n × Fin n) :=
  (upperPairs n).filter (fun e ↦ θ e.1 = θ e.2 ∧ η e.1 ≠ η e.2)

theorem agreeDisagreePairs_def {n : ℕ} (θ η : Fin n → Bool) :
    agreeDisagreePairs θ η =
      (upperPairs n).filter (fun e ↦ θ e.1 = θ e.2 ∧ η e.1 ≠ η e.2) := by rfl
@[simp] theorem mem_agreeDisagreePairs {n : ℕ} {θ η : Fin n → Bool} {e : Fin n × Fin n} :
    e ∈ agreeDisagreePairs θ η ↔ e.1 < e.2 ∧ θ e.1 = θ e.2 ∧ η e.1 ≠ η e.2 := by
  simp [agreeDisagreePairs_def]
@[simp] theorem agreeDisagreePairs_self {n : ℕ} (θ : Fin n → Bool) :
    agreeDisagreePairs θ θ = ∅ := by ext e; simp

/-- Edge-disagreement set $D_2(\theta, \eta) = \{(i, j) : i < j, \theta_i \neq \theta_j,
\eta_i = \eta_j\}$. -/
def disagreeAgreePairs {n : ℕ} (θ η : Fin n → Bool) : Finset (Fin n × Fin n) :=
  (upperPairs n).filter (fun e ↦ θ e.1 ≠ θ e.2 ∧ η e.1 = η e.2)

theorem disagreeAgreePairs_def {n : ℕ} (θ η : Fin n → Bool) :
    disagreeAgreePairs θ η =
      (upperPairs n).filter (fun e ↦ θ e.1 ≠ θ e.2 ∧ η e.1 = η e.2) := by rfl
@[simp] theorem mem_disagreeAgreePairs {n : ℕ} {θ η : Fin n → Bool} {e : Fin n × Fin n} :
    e ∈ disagreeAgreePairs θ η ↔ e.1 < e.2 ∧ θ e.1 ≠ θ e.2 ∧ η e.1 = η e.2 := by
  simp [disagreeAgreePairs_def]
@[simp] theorem disagreeAgreePairs_self {n : ℕ} (θ : Fin n → Bool) :
    disagreeAgreePairs θ θ = ∅ := by ext e; simp

theorem agreeDisagreePairs_swap {n : ℕ} (θ η : Fin n → Bool) :
    agreeDisagreePairs θ η = disagreeAgreePairs η θ := by
  ext e; simp only [mem_agreeDisagreePairs, mem_disagreeAgreePairs]; tauto

theorem disjoint_agreeDisagreePairs_disagreeAgreePairs {n : ℕ} (θ η : Fin n → Bool) :
    Disjoint (agreeDisagreePairs θ η) (disagreeAgreePairs θ η) := by
  rw [Finset.disjoint_left]; intro e h1 h2
  rw [mem_agreeDisagreePairs] at h1; rw [mem_disagreeAgreePairs] at h2; exact h2.2.1 h1.2.1

private lemma card_upperPairs_symm_mem {n : ℕ} {A B : Finset (Fin n)} (hAB : Disjoint A B) :
    ((upperPairs n).filter (fun e ↦ (e.1 ∈ A ∧ e.2 ∈ B) ∨ (e.1 ∈ B ∧ e.2 ∈ A))).card =
      A.card * B.card := by
  rw [← Finset.card_product]
  refine (Finset.card_bij (fun p _ ↦ if p.1 < p.2 then (p.1, p.2) else (p.2, p.1)) ?_ ?_ ?_).symm
  · intro p hp; rw [Finset.mem_product] at hp
    have hne : p.1 ≠ p.2 := fun h ↦ Finset.disjoint_left.mp hAB hp.1 (h ▸ hp.2)
    rw [Finset.mem_filter, mem_upperPairs]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp [hlt, hp.1, hp.2]
    · simp [not_lt_of_gt hgt, hgt, hp.1, hp.2]
  · intro p₁ hp₁ p₂ hp₂ heq; rw [Finset.mem_product] at hp₁ hp₂
    by_cases h1 : p₁.1 < p₁.2 <;> by_cases h2 : p₂.1 < p₂.2 <;>
      simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
    · exact Prod.ext heq.1 heq.2
    · rw [heq.1] at hp₁; exact absurd hp₁.1 (Finset.disjoint_right.mp hAB hp₂.2)
    · rw [← heq.1] at hp₂; exact absurd hp₁.2 (Finset.disjoint_left.mp hAB hp₂.1)
    · exact Prod.ext heq.2 heq.1
  · intro e he; rw [Finset.mem_filter, mem_upperPairs] at he
    rcases he with ⟨hlt, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
    · exact ⟨(e.1, e.2), Finset.mem_product.mpr ⟨ha, hb⟩, by simp [hlt]⟩
    · exact ⟨(e.2, e.1), Finset.mem_product.mpr ⟨ha, hb⟩, by simp [not_lt_of_gt hlt]⟩

/-- Contingency-set formula for $|D_1(\theta, \eta)|$:
$|D_1(\theta, \eta)| = |V_{00}| \cdot |V_{01}| + |V_{11}| \cdot |V_{10}|$. -/
theorem card_agreeDisagreePairs_eq {n : ℕ} (θ η : Fin n → Bool) :
    (agreeDisagreePairs θ η).card =
      (vertexClassPair θ η false false).card * (vertexClassPair θ η false true).card +
        (vertexClassPair θ η true true).card * (vertexClassPair θ η true false).card := by
  let s₀ := (upperPairs n).filter fun e ↦
    (e.1 ∈ vertexClassPair θ η false false ∧ e.2 ∈ vertexClassPair θ η false true) ∨
      (e.1 ∈ vertexClassPair θ η false true ∧ e.2 ∈ vertexClassPair θ η false false)
  let s₁ := (upperPairs n).filter fun e ↦
    (e.1 ∈ vertexClassPair θ η true true ∧ e.2 ∈ vertexClassPair θ η true false) ∨
      (e.1 ∈ vertexClassPair θ η true false ∧ e.2 ∈ vertexClassPair θ η true true)
  have hunion : agreeDisagreePairs θ η = s₀ ∪ s₁ := by
    ext ⟨i, j⟩
    simp only [s₀, s₁, mem_agreeDisagreePairs, Finset.mem_union, Finset.mem_filter,
      mem_upperPairs, mem_vertexClassPair, ← and_or_left]
    refine and_congr_right fun _ ↦ ?_
    cases θ i <;> cases θ j <;> cases η i <;> cases η j <;> decide
  have hdisj : Disjoint s₀ s₁ := by
    rw [Finset.disjoint_left]; intro ⟨i, j⟩ h0 h1
    simp only [s₀, s₁, Finset.mem_filter, mem_vertexClassPair] at h0 h1
    rcases h0.2 with ⟨⟨hi0, _⟩, _⟩ | ⟨⟨hi0, _⟩, _⟩ <;>
      rcases h1.2 with ⟨⟨hi1, _⟩, _⟩ | ⟨⟨hi1, _⟩, _⟩ <;> simp_all
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    card_upperPairs_symm_mem (disjoint_vertexClassPair θ η (by decide)),
    card_upperPairs_symm_mem (disjoint_vertexClassPair θ η (by decide))]

/-- Contingency-set formula for $|D_2(\theta, \eta)|$:
$|D_2(\theta, \eta)| = |V_{00}| \cdot |V_{10}| + |V_{01}| \cdot |V_{11}|$. -/
theorem card_disagreeAgreePairs_eq {n : ℕ} (θ η : Fin n → Bool) :
    (disagreeAgreePairs θ η).card =
      (vertexClassPair θ η false false).card * (vertexClassPair θ η true false).card +
        (vertexClassPair θ η false true).card * (vertexClassPair θ η true true).card := by
  rw [← agreeDisagreePairs_swap, card_agreeDisagreePairs_eq]
  simp only [vertexClassPair_swap]; ring

/-- Additive edge-disagreement count identity:
$|D_1(\theta, \eta)| + |D_2(\theta, \eta)| = k(\theta, \eta) (n - k(\theta, \eta))$. -/
theorem card_agreeDisagreePairs_add_disagreeAgreePairs {n : ℕ} (θ η : Fin n → Bool) :
    (agreeDisagreePairs θ η).card + (disagreeAgreePairs θ η).card =
      hammingDist θ η * (n - hammingDist θ η) := by
  have hfact : (agreeDisagreePairs θ η).card + (disagreeAgreePairs θ η).card =
      ((vertexClassPair θ η true false).card + (vertexClassPair θ η false true).card) *
        ((vertexClassPair θ η false false).card + (vertexClassPair θ η true true).card) := by
    rw [card_agreeDisagreePairs_eq, card_disagreeAgreePairs_eq]; ring
  rw [hfact, card_vertexClassPair_diff_eq_hammingDist,
    card_vertexClassPair_same_eq_sub_hammingDist]

/-- Union edge-disagreement count identity:
$|D_1(\theta, \eta) \cup D_2(\theta, \eta)| = k(\theta, \eta) (n - k(\theta, \eta))$. -/
theorem card_agreeDisagreePairs_union_disagreeAgreePairs {n : ℕ} (θ η : Fin n → Bool) :
    (agreeDisagreePairs θ η ∪ disagreeAgreePairs θ η).card =
      hammingDist θ η * (n - hammingDist θ η) := by
  rw [Finset.card_union_of_disjoint (disjoint_agreeDisagreePairs_disagreeAgreePairs θ η),
    card_agreeDisagreePairs_add_disagreeAgreePairs]

/-- Any two distinct identifiable parameters differ on at least one edge-disagreement pair. -/
theorem one_le_card_agreeDisagree_union_of_ne {n : ℕ} {θ η : ParamSpace n} (hne : θ ≠ η) :
    1 ≤ (agreeDisagreePairs θ.1 η.1 ∪ disagreeAgreePairs θ.1 η.1).card := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd (Subtype.ext (funext fun i ↦ Fin.elim0 i)) hne
  have hpos : 0 < hammingDist θ.1 η.1 := hammingDist_pos_of_ne fun h ↦ hne (Subtype.ext h)
  have hlt : hammingDist θ.1 η.1 < n := hammingDist_lt_of_mem hn θ η
  rw [card_agreeDisagreePairs_union_disagreeAgreePairs]
  exact Nat.mul_pos hpos (Nat.sub_pos_of_lt hlt)

end Papers.arxiv_2105_08478
end
