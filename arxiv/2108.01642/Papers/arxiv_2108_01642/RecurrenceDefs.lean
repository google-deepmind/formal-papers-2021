module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John T. Griesmer, "Separating topological recurrence from measurable recurrence: exposition and
extension of Kriz's example", arXiv:2108.01642 (v4), https://arxiv.org/abs/2108.01642.
Original paper copyright (c) 2021 John T. Griesmer, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Topology.Instances.AddCircle.Real
public import Papers.arxiv_2108_01642.IntDensity

/-!
# Recurrence Predicates in Finite Groups, General Abelian Groups, and the Integers

Foundational recurrence notions from Sections 1, 2.1, 3.1, and 8.1 of John T. Griesmer,
*Separating topological recurrence from measurable recurrence: exposition and extension of Kriz's
example* (`arXiv:2108.01642v4`), formalized under standard Lean axioms:

1. **Finite abelian group recurrence**: `IsFinDensityRecurrent`, `IsFinNonrecurrent`, and
   general-group `IsChromaticRecurrentK`, with Cayley-graph chromatic number characterizations.
2. **Integer recurrence**: `IsIntDensityRecurrent`, `IsIntNonrecurrent`, `IsDensityRecurrent`,
   `IsChromaticRecurrent`, and `IsBohrRecurrent`, with basic closure/implication properties,
   including that every density recurrent set is chromatically recurrent.

## Main declarations

- `Papers.arxiv_2108_01642.IsFinDensityRecurrent`,
  `Papers.arxiv_2108_01642.IsFinNonrecurrent`,
  `Papers.arxiv_2108_01642.isFinNonrecurrent_iff_not_isFinDensityRecurrent`,
  `Papers.arxiv_2108_01642.IsFinNonrecurrent.mono_delta`,
  `Papers.arxiv_2108_01642.IsFinNonrecurrent.anti_set`,
  `Papers.arxiv_2108_01642.isFinNonrecurrent_of_addEquiv`.
- `Papers.arxiv_2108_01642.IsChromaticRecurrentK`,
  `Papers.arxiv_2108_01642.isChromaticRecurrentK_iff_partition`,
  `Papers.arxiv_2108_01642.isChromaticRecurrentK_iff_pairwiseDisjoint_partition`,
  `Papers.arxiv_2108_01642.isChromaticRecurrentK_iff_not_colorable_addCayley`,
  `Papers.arxiv_2108_01642.isChromaticRecurrentK_iff_lt_chromaticNumber_addCayley`,
  `Papers.arxiv_2108_01642.IsChromaticRecurrentK.mono`,
  `Papers.arxiv_2108_01642.IsChromaticRecurrentK.anti_k`,
  `Papers.arxiv_2108_01642.isChromaticRecurrentK_of_zero_mem`,
  `Papers.arxiv_2108_01642.isChromaticRecurrentK_zero`,
  `Papers.arxiv_2108_01642.isChromaticRecurrentK_of_addEquiv`.
- `Papers.arxiv_2108_01642.IsIntDensityRecurrent`,
  `Papers.arxiv_2108_01642.IsIntNonrecurrent`,
  `Papers.arxiv_2108_01642.IsDensityRecurrent`,
  `Papers.arxiv_2108_01642.IsChromaticRecurrent`,
  `Papers.arxiv_2108_01642.isChromaticRecurrent_iff_pairwiseDisjoint_partition`,
  `Papers.arxiv_2108_01642.IsBohrRecurrent`,
  `Papers.arxiv_2108_01642.IsDensityRecurrent.isChromaticRecurrent`.

## Source correspondence

Corresponds to John T. Griesmer, *Separating topological recurrence from measurable recurrence:
exposition and extension of Kriz's example*, `arXiv:2108.01642v4`:

- Section 1 (Kriz's theorem): `IsDensityRecurrent`, `IsChromaticRecurrent`,
  `IsDensityRecurrent.isChromaticRecurrent`.
- Section 2.1: `IsFinDensityRecurrent`, `IsFinNonrecurrent`,
  `IsChromaticRecurrentK`.
- Section 2.2:
  `isChromaticRecurrentK_iff_lt_chromaticNumber_addCayley`.
- Section 3.1: `IsIntDensityRecurrent`, `IsIntNonrecurrent`,
  `isChromaticRecurrentK_iff_partition`, `isChromaticRecurrentK_iff_pairwiseDisjoint_partition`.
- Section 8.1 (`\label{sec:Questions}`, Bohr recurrence): `IsBohrRecurrent`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function
open scoped Pointwise Topology

namespace Papers.arxiv_2108_01642

section FiniteAbelian

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

/-- A subset `S` of a finite abelian group `Γ` is **`δ`-density recurrent** if every subset
`A : Finset Γ` with `|A| > δ |Γ|` satisfies `(A - A) ∩ S ≠ ∅`. -/
def IsFinDensityRecurrent (δ : ℝ) (S : Set Γ) : Prop :=
  ∀ A : Finset Γ, δ * Fintype.card Γ < A.card → (((A : Set Γ) - (A : Set Γ)) ∩ S).Nonempty

/-- Unfolding lemma for `IsFinDensityRecurrent`. -/
lemma isFinDensityRecurrent_def (δ : ℝ) (S : Set Γ) :
    IsFinDensityRecurrent δ S ↔
      ∀ A : Finset Γ, δ * Fintype.card Γ < A.card →
        (((A : Set Γ) - (A : Set Γ)) ∩ S).Nonempty := by
  exact Iff.rfl

/-- A subset `S` of a finite abelian group `Γ` is **`δ`-nonrecurrent** if there exists
`A : Finset Γ` with `|A| > δ |Γ|` such that `(A - A) ∩ S = ∅`. -/
def IsFinNonrecurrent (δ : ℝ) (S : Set Γ) : Prop :=
  ∃ A : Finset Γ, δ * Fintype.card Γ < A.card ∧ Disjoint ((A : Set Γ) - (A : Set Γ)) S

/-- Unfolding lemma for `IsFinNonrecurrent`. -/
lemma isFinNonrecurrent_def (δ : ℝ) (S : Set Γ) :
    IsFinNonrecurrent δ S ↔
      ∃ A : Finset Γ, δ * Fintype.card Γ < A.card ∧ Disjoint ((A : Set Γ) - (A : Set Γ)) S := by
  exact Iff.rfl

/-- `IsFinNonrecurrent δ S` is equivalent to the negation of `IsFinDensityRecurrent δ S`. -/
@[simp]
lemma isFinNonrecurrent_iff_not_isFinDensityRecurrent (δ : ℝ) (S : Set Γ) :
    IsFinNonrecurrent δ S ↔ ¬ IsFinDensityRecurrent δ S := by
  simp only [IsFinNonrecurrent, IsFinDensityRecurrent, not_forall,
    Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty, exists_prop]

/-- If `S` is `δ`-nonrecurrent and `δ' ≤ δ`, then `S` is `δ'`-nonrecurrent. -/
lemma IsFinNonrecurrent.mono_delta {δ δ' : ℝ} {S : Set Γ} (h : IsFinNonrecurrent δ S)
    (hδ : δ' ≤ δ) : IsFinNonrecurrent δ' S := by
  obtain ⟨A, hcard, hdisj⟩ := h
  refine ⟨A, lt_of_le_of_lt ?_ hcard, hdisj⟩
  exact mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)

/-- Nonrecurrence is downward closed under subset inclusion in `S`. -/
lemma IsFinNonrecurrent.anti_set {δ : ℝ} {S T : Set Γ} (hT : IsFinNonrecurrent δ T)
    (hST : S ⊆ T) : IsFinNonrecurrent δ S := by
  obtain ⟨A, hcard, hdisj⟩ := hT
  exact ⟨A, hcard, hdisj.mono_right hST⟩

/-- Finite-group `δ`-density recurrence is upward closed under subset inclusion in `S`. -/
lemma IsFinDensityRecurrent.mono_set {δ : ℝ} {S T : Set Γ} (hS : IsFinDensityRecurrent δ S)
    (hST : S ⊆ T) : IsFinDensityRecurrent δ T := fun A hcard ↦
  (hS A hcard).mono (Set.inter_subset_inter_right _ hST)

/-- If `0 ∈ S` and `0 ≤ δ`, then `S` is `δ`-density recurrent. -/
lemma isFinDensityRecurrent_of_zero_mem {δ : ℝ} (hδ : 0 ≤ δ) {S : Set Γ} (h0 : (0 : Γ) ∈ S) :
    IsFinDensityRecurrent δ S := by
  intro A hcard
  have hAne : (A : Set Γ).Nonempty := by
    by_contra hAe
    rw [Set.not_nonempty_iff_eq_empty, Finset.coe_eq_empty] at hAe
    subst hAe
    have hnonneg : (0 : ℝ) ≤ δ * Fintype.card Γ := mul_nonneg hδ (Nat.cast_nonneg _)
    simp only [Finset.card_empty, Nat.cast_zero] at hcard
    linarith
  exact ⟨0, Set.Nonempty.zero_mem_sub hAne, h0⟩

end FiniteAbelian

/-- Transfer `IsFinNonrecurrent` along an additive group isomorphism `e : Γ₁ ≃+ Γ₂`. -/
lemma isFinNonrecurrent_of_addEquiv {Γ₁ Γ₂ : Type*} [AddCommGroup Γ₁] [Fintype Γ₁]
    [AddCommGroup Γ₂] [Fintype Γ₂] (e : Γ₁ ≃+ Γ₂) {δ : ℝ} {S : Set Γ₁}
    (h : IsFinNonrecurrent δ S) : IsFinNonrecurrent δ (e '' S) := by
  classical
  obtain ⟨A, hcard, hdisj⟩ := h
  refine ⟨A.image e, ?_, ?_⟩
  · rw [Finset.card_image_of_injective A e.injective, ← Fintype.card_congr e.toEquiv]
    exact hcard
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hx, y, hy, rfl⟩ ⟨z, hzS, hz⟩
    simp only [Finset.mem_coe, Finset.mem_image] at hx hy
    obtain ⟨a, haA, rfl⟩ := hx
    obtain ⟨b, hbA, rfl⟩ := hy
    have hsub : e (a - b) = e z := by rw [map_sub, hz]
    exact Set.disjoint_left.mp hdisj (Set.sub_mem_sub haA hbA) (e.injective hsub ▸ hzS)

section GeneralAbelian

variable {Γ : Type*} [AddCommGroup Γ]

/-- A subset `S` of an abelian group `Γ` is **`k`-chromatically recurrent** if every
`k`-coloring `f : Γ → Fin k` admits `a, b : Γ` with `f a = f b` and `b - a ∈ S`. -/
def IsChromaticRecurrentK (k : ℕ) (S : Set Γ) : Prop :=
  ∀ f : Γ → Fin k, ∃ a b : Γ, f a = f b ∧ b - a ∈ S

/-- Unfolding lemma for `IsChromaticRecurrentK`. -/
lemma isChromaticRecurrentK_def (k : ℕ) (S : Set Γ) :
    IsChromaticRecurrentK k S ↔ ∀ f : Γ → Fin k, ∃ a b : Γ, f a = f b ∧ b - a ∈ S := by
  exact Iff.rfl

/-- Characterization of `k`-chromatic recurrence in terms of finite partitions of `Γ` into `k`
cells. -/
theorem isChromaticRecurrentK_iff_partition (k : ℕ) (S : Set Γ) :
    IsChromaticRecurrentK k S ↔
      ∀ P : Fin k → Set Γ, (⋃ i, P i) = Set.univ → ∃ i, ((P i - P i) ∩ S).Nonempty := by
  constructor
  · intro h P hP
    have hex : ∀ x : Γ, ∃ i : Fin k, x ∈ P i := fun x ↦ by
      have hx : x ∈ ⋃ i, P i := hP ▸ Set.mem_univ x
      exact Set.mem_iUnion.mp hx
    choose f hf using hex
    obtain ⟨a, b, hab, hba⟩ := h f
    refine ⟨f b, b - a, Set.sub_mem_sub (hf b) (hab ▸ hf a), hba⟩
  · intro h f
    obtain ⟨i, x, ⟨b, hb, a, ha, rfl⟩, hxS⟩ :=
      h (fun i ↦ f ⁻¹' {i}) (Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨f x, rfl⟩)
    exact ⟨a, b, ha.trans hb.symm, hxS⟩

/-- Characterization of `k`-chromatic recurrence in terms of pairwise disjoint partitions of `Γ`
into `k` cells. -/
theorem isChromaticRecurrentK_iff_pairwiseDisjoint_partition (k : ℕ) (S : Set Γ) :
    IsChromaticRecurrentK k S ↔
      ∀ P : Fin k → Set Γ, Pairwise (Disjoint on P) → (⋃ i, P i) = Set.univ →
        ∃ i, ((P i - P i) ∩ S).Nonempty := by
  constructor
  · intro h P _ hP
    exact (isChromaticRecurrentK_iff_partition k S).mp h P hP
  · intro h f
    have hdisj : Pairwise (Disjoint on fun i : Fin k ↦ f ⁻¹' {i}) := fun i j hij ↦
      Set.disjoint_left.mpr fun x hxi hxj ↦ hij (hxi.symm.trans hxj)
    obtain ⟨i, x, ⟨b, hb, a, ha, rfl⟩, hxS⟩ :=
      h (fun i ↦ f ⁻¹' {i}) hdisj (Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨f x, rfl⟩)
    exact ⟨a, b, ha.trans hb.symm, hxS⟩

/-- When `0 ∉ S`, `S` is `k`-chromatically recurrent iff the Cayley graph `SimpleGraph.addCayley S`
is not `k`-colorable. -/
theorem isChromaticRecurrentK_iff_not_colorable_addCayley {k : ℕ} {S : Set Γ} (h0 : (0 : Γ) ∉ S) :
    IsChromaticRecurrentK k S ↔ ¬ (SimpleGraph.addCayley S).Colorable k := by
  constructor
  · rintro h ⟨C⟩
    obtain ⟨a, b, hab, hba⟩ := h C
    have hne : a ≠ b := by
      rintro rfl
      rw [sub_self] at hba
      exact h0 hba
    have hadj : (SimpleGraph.addCayley S).Adj a b := by
      rw [SimpleGraph.addCayley_adj]
      exact ⟨hne, Or.inl (by rw [neg_add_eq_sub]; exact hba)⟩
    exact C.valid hadj hab
  · intro h f
    by_contra! hno
    apply h
    refine ⟨SimpleGraph.Coloring.mk f ?_⟩
    intro u v hadj hcol
    rw [SimpleGraph.addCayley_adj] at hadj
    rcases hadj.2 with h1 | h2
    · rw [neg_add_eq_sub] at h1
      exact hno u v hcol h1
    · rw [neg_add_eq_sub] at h2
      exact hno v u hcol.symm h2

/-- When `0 ∉ S`, `S` is `k`-chromatically recurrent iff
`k < (SimpleGraph.addCayley S).chromaticNumber` in `ℕ∞`. -/
theorem isChromaticRecurrentK_iff_lt_chromaticNumber_addCayley {k : ℕ} {S : Set Γ}
    (h0 : (0 : Γ) ∉ S) :
    IsChromaticRecurrentK k S ↔ (k : ℕ∞) < (SimpleGraph.addCayley S).chromaticNumber := by
  rw [isChromaticRecurrentK_iff_not_colorable_addCayley h0,
    ← SimpleGraph.chromaticNumber_le_iff_colorable, not_le]

/-- Chromatic recurrence is upward closed under subset inclusion in `S`. -/
lemma IsChromaticRecurrentK.mono {k : ℕ} {S T : Set Γ} (hS : IsChromaticRecurrentK k S)
    (hST : S ⊆ T) : IsChromaticRecurrentK k T := fun f ↦
  let ⟨a, b, hab, hba⟩ := hS f
  ⟨a, b, hab, hST hba⟩

/-- Chromatic recurrence is downward closed in the number of colors `k`. -/
lemma IsChromaticRecurrentK.anti_k {k₁ k₂ : ℕ} {S : Set Γ} (h : IsChromaticRecurrentK k₂ S)
    (hk : k₁ ≤ k₂) : IsChromaticRecurrentK k₁ S := fun f ↦ by
  obtain ⟨a, b, hab, hba⟩ := h (Fin.castLE hk ∘ f)
  exact ⟨a, b, Fin.castLE_injective hk hab, hba⟩

/-- Any set containing `0` is `k`-chromatically recurrent for every `k : ℕ`. -/
lemma isChromaticRecurrentK_of_zero_mem (k : ℕ) {S : Set Γ} (h0 : (0 : Γ) ∈ S) :
    IsChromaticRecurrentK k S := fun f ↦
  ⟨0, 0, rfl, by simpa using h0⟩

/-- Every set is `0`-chromatically recurrent (since `Γ` is nonempty and `Fin 0` is empty). -/
@[simp]
lemma isChromaticRecurrentK_zero (S : Set Γ) : IsChromaticRecurrentK 0 S := fun f ↦
  (f 0).elim0

/-- Transfer `IsChromaticRecurrentK` along an additive group isomorphism `e : Γ₁ ≃+ Γ₂`. -/
lemma isChromaticRecurrentK_of_addEquiv {Γ₁ Γ₂ : Type*} [AddCommGroup Γ₁] [AddCommGroup Γ₂]
    (e : Γ₁ ≃+ Γ₂) {k : ℕ} {S : Set Γ₁} (h : IsChromaticRecurrentK k S) :
    IsChromaticRecurrentK k (e '' S) := fun f ↦ by
  obtain ⟨a, b, hab, hba⟩ := h (f ∘ e)
  exact ⟨e a, e b, hab, ⟨b - a, hba, map_sub e b a⟩⟩

end GeneralAbelian

section IntegerRecurrence

/-- A subset `S ⊆ ℤ` is **`δ`-density recurrent** if every `A ⊆ ℤ` with
`intUpperDensity A > δ` satisfies `((A - A) ∩ S).Nonempty`. -/
def IsIntDensityRecurrent (δ : ℝ) (S : Set ℤ) : Prop :=
  ∀ A : Set ℤ, δ < intUpperDensity A → ((A - A) ∩ S).Nonempty

/-- Unfolding lemma for `IsIntDensityRecurrent`. -/
lemma isIntDensityRecurrent_def (δ : ℝ) (S : Set ℤ) :
    IsIntDensityRecurrent δ S ↔ ∀ A : Set ℤ, δ < intUpperDensity A → ((A - A) ∩ S).Nonempty := by
  exact Iff.rfl

/-- A subset `S ⊆ ℤ` is **`δ`-nonrecurrent** if there exists `A ⊆ ℤ` with
`intUpperDensity A > δ` such that `(A - A) ∩ S = ∅`. -/
def IsIntNonrecurrent (δ : ℝ) (S : Set ℤ) : Prop :=
  ∃ A : Set ℤ, δ < intUpperDensity A ∧ Disjoint (A - A) S

/-- Unfolding lemma for `IsIntNonrecurrent`. -/
lemma isIntNonrecurrent_def (δ : ℝ) (S : Set ℤ) :
    IsIntNonrecurrent δ S ↔ ∃ A : Set ℤ, δ < intUpperDensity A ∧ Disjoint (A - A) S := by
  exact Iff.rfl

/-- `IsIntNonrecurrent δ S` is equivalent to `¬ IsIntDensityRecurrent δ S`. -/
@[simp]
lemma isIntNonrecurrent_iff_not_isIntDensityRecurrent (δ : ℝ) (S : Set ℤ) :
    IsIntNonrecurrent δ S ↔ ¬ IsIntDensityRecurrent δ S := by
  simp only [IsIntNonrecurrent, IsIntDensityRecurrent, not_forall,
    Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty, exists_prop]

/-- Monotonicity of `IsIntNonrecurrent` in `δ`. -/
lemma IsIntNonrecurrent.mono_delta {δ δ' : ℝ} {S : Set ℤ} (h : IsIntNonrecurrent δ S)
    (hδ : δ' ≤ δ) : IsIntNonrecurrent δ' S :=
  let ⟨A, hdens, hdisj⟩ := h
  ⟨A, lt_of_le_of_lt hδ hdens, hdisj⟩

/-- Antitonicity of `IsIntNonrecurrent` under subset inclusion in `S`. -/
lemma IsIntNonrecurrent.anti_set {δ : ℝ} {S T : Set ℤ} (hT : IsIntNonrecurrent δ T)
    (hST : S ⊆ T) : IsIntNonrecurrent δ S :=
  let ⟨A, hdens, hdisj⟩ := hT
  ⟨A, hdens, hdisj.mono_right hST⟩

/-- A subset `S ⊆ ℤ` is **density recurrent** if every `A ⊆ ℤ` with `intUpperDensity A > 0`
satisfies `((A - A) ∩ S).Nonempty`. -/
def IsDensityRecurrent (S : Set ℤ) : Prop :=
  ∀ A : Set ℤ, 0 < intUpperDensity A → ((A - A) ∩ S).Nonempty

/-- Unfolding lemma for `IsDensityRecurrent`. -/
lemma isDensityRecurrent_def (S : Set ℤ) :
    IsDensityRecurrent S ↔ ∀ A : Set ℤ, 0 < intUpperDensity A → ((A - A) ∩ S).Nonempty := by
  exact Iff.rfl

/-- `IsDensityRecurrent S` is equivalent to `IsIntDensityRecurrent 0 S`. -/
lemma isDensityRecurrent_iff_isIntDensityRecurrent_zero (S : Set ℤ) :
    IsDensityRecurrent S ↔ IsIntDensityRecurrent 0 S := by
  exact Iff.rfl

/-- If `S ⊆ ℤ` is `δ`-nonrecurrent for some `δ ≥ 0`, then `S` is not density recurrent. -/
lemma IsIntNonrecurrent.not_isDensityRecurrent {δ : ℝ} (hδ : 0 ≤ δ) {S : Set ℤ}
    (h : IsIntNonrecurrent δ S) : ¬ IsDensityRecurrent S := by
  rw [isDensityRecurrent_iff_isIntDensityRecurrent_zero,
    ← isIntNonrecurrent_iff_not_isIntDensityRecurrent]
  exact h.mono_delta hδ

/-- A subset `S ⊆ ℤ` is **chromatically recurrent** if it is `k`-chromatically recurrent for
every `k : ℕ`. -/
def IsChromaticRecurrent (S : Set ℤ) : Prop :=
  ∀ k : ℕ, IsChromaticRecurrentK k S

/-- Unfolding lemma for `IsChromaticRecurrent`. -/
lemma isChromaticRecurrent_def (S : Set ℤ) :
    IsChromaticRecurrent S ↔ ∀ k : ℕ, IsChromaticRecurrentK k S := by
  exact Iff.rfl

/-- Characterization of `IsChromaticRecurrent` via finite partitions of `ℤ`. -/
theorem isChromaticRecurrent_iff_partition (S : Set ℤ) :
    IsChromaticRecurrent S ↔
      ∀ (k : ℕ) (P : Fin k → Set ℤ),
        (⋃ i, P i) = Set.univ → ∃ i, ((P i - P i) ∩ S).Nonempty := by
  simp only [IsChromaticRecurrent, isChromaticRecurrentK_iff_partition]

/-- Characterization of `IsChromaticRecurrent` via finite pairwise disjoint partitions of `ℤ`. -/
theorem isChromaticRecurrent_iff_pairwiseDisjoint_partition (S : Set ℤ) :
    IsChromaticRecurrent S ↔
      ∀ (k : ℕ) (P : Fin k → Set ℤ), Pairwise (Disjoint on P) →
        (⋃ i, P i) = Set.univ → ∃ i, ((P i - P i) ∩ S).Nonempty := by
  simp only [IsChromaticRecurrent, isChromaticRecurrentK_iff_pairwiseDisjoint_partition]

/-- Chromatic recurrence is upward closed under subset inclusion. -/
lemma IsChromaticRecurrent.mono {S T : Set ℤ} (hS : IsChromaticRecurrent S) (hST : S ⊆ T) :
    IsChromaticRecurrent T := fun k ↦
  (hS k).mono hST

/-- Every density recurrent subset of `ℤ` is chromatically recurrent, by finite subadditivity of
`intUpperDensity`. -/
theorem IsDensityRecurrent.isChromaticRecurrent {S : Set ℤ} (hS : IsDensityRecurrent S) :
    IsChromaticRecurrent S := by
  rw [isChromaticRecurrent_iff_partition]
  intro k P hP
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exfalso
    have hmem : (0 : ℤ) ∈ (⋃ i : Fin 0, P i) := hP ▸ Set.mem_univ (0 : ℤ)
    rcases Set.mem_iUnion.mp hmem with ⟨i, _⟩
    exact i.elim0
  · have hsum : (1 : ℝ) ≤ ∑ i : Fin k, intUpperDensity (P i) := by
      calc (1 : ℝ) = intUpperDensity Set.univ := intUpperDensity_univ.symm
        _ = intUpperDensity (⋃ i ∈ (Finset.univ : Finset (Fin k)), P i) := by
            congr 1
            ext x
            simp [← hP]
        _ ≤ ∑ i : Fin k, intUpperDensity (P i) := intUpperDensity_biUnion_le Finset.univ P
    by_contra! hno
    have hzero : ∀ i : Fin k, intUpperDensity (P i) ≤ 0 := fun i ↦ by
      by_contra! hpos
      exact (Set.not_nonempty_iff_eq_empty.mpr (hno i)) (hS (P i) hpos)
    have hsum_le : ∑ i : Fin k, intUpperDensity (P i) ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ hzero i
    linarith

/-- A subset `S ⊆ ℤ` is a **set of Bohr recurrence** if for every `d : ℕ`, every
`α : UnitAddTorus (Fin d)`, and every `ε > 0`, there exists `n ∈ S` such that
`‖(n • α) j‖ < ε` for all `j : Fin d`. -/
def IsBohrRecurrent (S : Set ℤ) : Prop :=
  ∀ (d : ℕ) (α : UnitAddTorus (Fin d)) (ε : ℝ), 0 < ε → ∃ n ∈ S, ∀ j : Fin d, ‖(n • α) j‖ < ε

/-- Unfolding lemma for `IsBohrRecurrent`. -/
lemma isBohrRecurrent_def (S : Set ℤ) :
    IsBohrRecurrent S ↔
      ∀ (d : ℕ) (α : UnitAddTorus (Fin d)) (ε : ℝ), 0 < ε →
        ∃ n ∈ S, ∀ j : Fin d, ‖(n • α) j‖ < ε := by
  exact Iff.rfl

/-- Characterization of `IsBohrRecurrent` in terms of `Metric.ball 0 ε` in
`UnitAddTorus (Fin d)`. -/
lemma isBohrRecurrent_iff_mem_ball (S : Set ℤ) :
    IsBohrRecurrent S ↔
      ∀ (d : ℕ) (α : UnitAddTorus (Fin d)) (ε : ℝ), 0 < ε →
        ∃ n ∈ S, n • α ∈ Metric.ball (0 : UnitAddTorus (Fin d)) ε := by
  refine forall₄_congr fun d α ε hε ↦ exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  refine forall_congr' fun j ↦ ?_
  rw [Pi.zero_apply, dist_zero_right]

/-- Bohr recurrence is upward closed under subset inclusion. -/
lemma IsBohrRecurrent.mono {S T : Set ℤ} (hS : IsBohrRecurrent S) (hST : S ⊆ T) :
    IsBohrRecurrent T := fun d α ε hε ↦
  let ⟨n, hnS, hnorm⟩ := hS d α ε hε
  ⟨n, hST hnS, hnorm⟩

end IntegerRecurrence

end Papers.arxiv_2108_01642
