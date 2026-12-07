module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dragomir Ž. Đoković, "Some new symmetric
   Hadamard matrices", arXiv:2101.05429 (v2), https://arxiv.org/abs/2101.05429, DOI:
   https://doi.org/10.31799/1684-8853-2022-2-2-10. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DifferenceSet.Defs
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Goethals–Seidel Difference Families and Hadamard Arrays

This module formalizes the foundational definitions and algebraic constructions from Section 1 of
Dragomir Ž. Đoković, *"Some new symmetric Hadamard matrices"* (`arXiv:2101.05429v2`):

- `IsDifferenceFamily`: 4-block difference families with parameter set `(v; k₁, k₂, k₃, k₄; λ)` in
  a finite additive group `G`, together with the counting identity `∑ k_i (k_i - 1) = λ(v - 1)`.
- `IsGoethalsSeidelParamSet`, `IsGoethalsSeidelDiffFamily`: Goethals–Seidel parameter sets
  (`∑ k_i = λ + v`) and difference families, plus block complementation invariance.
- `IsGroupInvariant`, `revIdentityMatrix`, `pmBlockMatrix`, `goethalsSeidelArray`: `G`-invariant
  matrices, the reverse-identity involution `R`, `{±1}`-incidence matrices `A_i` of blocks `X_i`
  (bridged to `Matrix.circulant` and `Finset.IsNegClosed`), and the Goethals–Seidel array.
- `IsGoethalsSeidelDiffFamily.isHadamard_goethalsSeidelArray` and
  `IsGoethalsSeidelDiffFamily.isSkewHadamard_goethalsSeidelArray`: construction of Hadamard and
  skew-Hadamard matrices of order `4v` from Goethals–Seidel difference families.

## Main declarations

- `Papers.arxiv_2101_05429.IsDifferenceFamily`,
  `Papers.arxiv_2101_05429.IsDifferenceFamily.counting_eq`
- `Papers.arxiv_2101_05429.IsGoethalsSeidelParamSet`,
  `Papers.arxiv_2101_05429.IsGoethalsSeidelDiffFamily`,
  `Papers.arxiv_2101_05429.IsGoethalsSeidelDiffFamily.compl`
- `Papers.arxiv_2101_05429.IsGroupInvariant`, `Papers.arxiv_2101_05429.revIdentityMatrix`,
  `Papers.arxiv_2101_05429.pmBlockMatrix`, `Papers.arxiv_2101_05429.IsSkewSubset`,
  `Papers.arxiv_2101_05429.goethalsSeidelArray`
- `Papers.arxiv_2101_05429.IsGoethalsSeidelDiffFamily.isHadamard_goethalsSeidelArray`,
  `Papers.arxiv_2101_05429.IsGoethalsSeidelDiffFamily.isSkewHadamard_goethalsSeidelArray`

## Source correspondence

- `main.tex`:
  - Section 1 (lines 67–100): `IsDifferenceFamily`, `IsDifferenceFamily.counting_eq`,
    `IsGoethalsSeidelParamSet`, `IsGoethalsSeidelDiffFamily`, `IsGoethalsSeidelDiffFamily.compl`,
    `IsGroupInvariant`, `revIdentityMatrix`, `pmBlockMatrix`, `IsSkewSubset`, `goethalsSeidelArray`,
    `IsGoethalsSeidelDiffFamily.isHadamard_goethalsSeidelArray`,
    `IsGoethalsSeidelDiffFamily.isSkewHadamard_goethalsSeidelArray`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_05429

open Finset Matrix

section DifferenceFamilies

variable {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]

/-- A `4`-tuple of finite subsets `X : Fin 4 → Finset G` in a finite additive group `G` is a
`(v; k 0, k 1, k 2, k 3; lam)`-difference family if `Fintype.card G = v`, `#(X i) = k i` for each
`i : Fin 4`, and every nonzero `d ∈ G` has total difference multiplicity
`∑ i : Fin 4, Finset.addDiffCount (X i) (X i) d = lam`. -/
def IsDifferenceFamily (v : ℕ) (k : Fin 4 → ℕ) (lam : ℕ) (X : Fin 4 → Finset G) : Prop :=
  Fintype.card G = v ∧ (∀ i : Fin 4, #(X i) = k i) ∧
    ∀ d : G, d ≠ 0 → ∑ i : Fin 4, Finset.addDiffCount (X i) (X i) d = lam

/-- Definitional unfolding of `IsDifferenceFamily`. -/
lemma isDifferenceFamily_def (v : ℕ) (k : Fin 4 → ℕ) (lam : ℕ) (X : Fin 4 → Finset G) :
    IsDifferenceFamily v k lam X = (Fintype.card G = v ∧ (∀ i : Fin 4, #(X i) = k i) ∧
      ∀ d : G, d ≠ 0 → ∑ i : Fin 4, Finset.addDiffCount (X i) (X i) d = lam) := rfl

/-- Characterization of a `4`-block difference family. -/
@[simp] lemma isDifferenceFamily_iff {v : ℕ} {k : Fin 4 → ℕ} {lam : ℕ} {X : Fin 4 → Finset G} :
    IsDifferenceFamily v k lam X ↔ Fintype.card G = v ∧ (∀ i : Fin 4, #(X i) = k i) ∧
      ∀ d : G, d ≠ 0 → ∑ i : Fin 4, Finset.addDiffCount (X i) (X i) d = lam := Iff.rfl

/-- Parameter counting identity `∑ i : Fin 4, k i * (k i - 1) = lam * (v - 1)` for a difference
family. -/
theorem IsDifferenceFamily.counting_eq {v : ℕ} {k : Fin 4 → ℕ} {lam : ℕ} {X : Fin 4 → Finset G}
    (hX : IsDifferenceFamily v k lam X) :
    ∑ i : Fin 4, k i * (k i - 1) = lam * (v - 1) := by
  rcases hX with ⟨hv, hk, hdiff⟩
  have hsum :
      ∑ d ∈ (univ : Finset G).erase 0, ∑ i : Fin 4, Finset.addDiffCount (X i) (X i) d =
        lam * (v - 1) := by
    rw [sum_congr rfl fun d hd ↦ hdiff d (mem_erase.mp hd).1, sum_const,
      card_erase_of_mem (mem_univ (0 : G)), card_univ, hv, smul_eq_mul, Nat.mul_comm]
  rw [← hsum, sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_addDiffCount_erase_zero, hk i]

/-- A parameter tuple `(v; k 0, k 1, k 2, k 3; lam)` is a Goethals–Seidel parameter set (GSPS) if
`∑ i : Fin 4, k i * (k i - 1) = lam * (v - 1)` and `∑ i : Fin 4, k i = lam + v`. -/
def IsGoethalsSeidelParamSet (v : ℕ) (k : Fin 4 → ℕ) (lam : ℕ) : Prop :=
  ∑ i : Fin 4, k i * (k i - 1) = lam * (v - 1) ∧ ∑ i : Fin 4, k i = lam + v

/-- Definitional unfolding of `IsGoethalsSeidelParamSet`. -/
lemma isGoethalsSeidelParamSet_def (v : ℕ) (k : Fin 4 → ℕ) (lam : ℕ) :
    IsGoethalsSeidelParamSet v k lam =
      (∑ i : Fin 4, k i * (k i - 1) = lam * (v - 1) ∧ ∑ i : Fin 4, k i = lam + v) := rfl

/-- Characterization of a Goethals–Seidel parameter set. -/
@[simp] lemma isGoethalsSeidelParamSet_iff {v : ℕ} {k : Fin 4 → ℕ} {lam : ℕ} :
    IsGoethalsSeidelParamSet v k lam ↔
      ∑ i : Fin 4, k i * (k i - 1) = lam * (v - 1) ∧ ∑ i : Fin 4, k i = lam + v := Iff.rfl

/-- A `4`-block difference family `X : Fin 4 → Finset G` is a Goethals–Seidel difference family
(GSDF) with parameters `(v; k 0, k 1, k 2, k 3; lam)` if it is a difference family with those
parameters and `∑ i : Fin 4, k i = lam + v`. -/
def IsGoethalsSeidelDiffFamily (v : ℕ) (k : Fin 4 → ℕ) (lam : ℕ) (X : Fin 4 → Finset G) : Prop :=
  IsDifferenceFamily v k lam X ∧ ∑ i : Fin 4, k i = lam + v

/-- Definitional unfolding of `IsGoethalsSeidelDiffFamily`. -/
lemma isGoethalsSeidelDiffFamily_def (v : ℕ) (k : Fin 4 → ℕ) (lam : ℕ) (X : Fin 4 → Finset G) :
    IsGoethalsSeidelDiffFamily v k lam X =
      (IsDifferenceFamily v k lam X ∧ ∑ i : Fin 4, k i = lam + v) := rfl

/-- Characterization of a Goethals–Seidel difference family. -/
@[simp] lemma isGoethalsSeidelDiffFamily_iff {v : ℕ} {k : Fin 4 → ℕ} {lam : ℕ}
    {X : Fin 4 → Finset G} :
    IsGoethalsSeidelDiffFamily v k lam X ↔
      IsDifferenceFamily v k lam X ∧ ∑ i : Fin 4, k i = lam + v := Iff.rfl

/-- Every Goethals–Seidel difference family has a Goethals–Seidel parameter set. -/
theorem IsGoethalsSeidelDiffFamily.isGoethalsSeidelParamSet {v : ℕ} {k : Fin 4 → ℕ} {lam : ℕ}
    {X : Fin 4 → Finset G} (hX : IsGoethalsSeidelDiffFamily v k lam X) :
    IsGoethalsSeidelParamSet v k lam :=
  ⟨hX.1.counting_eq, hX.2⟩

/-- Difference multiplicity identity for the set-theoretic complement `univ \ A` in a finite
additive group `G`. -/
theorem addDiffCount_sdiff_univ (A : Finset G) (d : G) :
    Finset.addDiffCount (univ \ A) (univ \ A) d + 2 * #A =
      Fintype.card G + Finset.addDiffCount A A d := by
  let S₁₁ := univ.filter fun y : G ↦ d + y ∈ A ∧ y ∈ A
  let S₁₀ := univ.filter fun y : G ↦ d + y ∈ A ∧ y ∉ A
  let S₀₁ := univ.filter fun y : G ↦ d + y ∉ A ∧ y ∈ A
  let S₀₀ := univ.filter fun y : G ↦ d + y ∉ A ∧ y ∉ A
  have hS₁₁ : #S₁₁ = Finset.addDiffCount A A d := by
    rw [Finset.addDiffCount_eq_card_filter_sub]
    refine Finset.card_bij (fun y _ ↦ (d + y, y)) ?_ ?_ ?_
    · intro y hy
      rw [mem_filter] at hy
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hy.2.1, hy.2.2⟩, add_sub_cancel_right d y⟩
    · intro y₁ _ y₂ _ h
      exact (Prod.mk.inj h).2
    · rintro ⟨a, b⟩ hp
      rw [mem_filter, mem_product] at hp
      dsimp at hp
      have hab : d + b = a := by rw [← hp.2]; exact sub_add_cancel a b
      have ha' : d + b ∈ A := by rw [hab]; exact hp.1.1
      exact ⟨b, mem_filter.mpr ⟨mem_univ b, ha', hp.1.2⟩, Prod.ext hab rfl⟩
  have hS₀₀ : #S₀₀ = Finset.addDiffCount (univ \ A) (univ \ A) d := by
    rw [Finset.addDiffCount_eq_card_filter_sub]
    refine Finset.card_bij (fun y _ ↦ (d + y, y)) ?_ ?_ ?_
    · intro y hy
      rw [mem_filter] at hy
      refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, add_sub_cancel_right d y⟩
      · exact mem_sdiff.mpr ⟨mem_univ _, hy.2.1⟩
      · exact mem_sdiff.mpr ⟨mem_univ _, hy.2.2⟩
    · intro y₁ _ y₂ _ h
      exact (Prod.mk.inj h).2
    · rintro ⟨a, b⟩ hp
      rw [mem_filter, mem_product, mem_sdiff, mem_sdiff] at hp
      dsimp at hp
      have hab : d + b = a := by rw [← hp.2]; exact sub_add_cancel a b
      have ha' : d + b ∉ A := by rw [hab]; exact hp.1.1.2
      exact ⟨b, mem_filter.mpr ⟨mem_univ b, ha', hp.1.2.2⟩, Prod.ext hab rfl⟩
  have h1 : #S₁₁ + #S₁₀ = #A := by
    have hunion : S₁₁ ∪ S₁₀ = univ.filter fun y : G ↦ d + y ∈ A := by
      ext y; simp only [S₁₁, S₁₀, mem_union, mem_filter, mem_univ, true_and]; tauto
    have hdisj : Disjoint S₁₁ S₁₀ :=
      disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₂.2 h₁.2
    rw [← card_union_of_disjoint hdisj, hunion]
    refine Finset.card_bij (fun y _ ↦ d + y) ?_ ?_ ?_
    · intro y hy; exact (mem_filter.mp hy).2
    · intro y₁ _ y₂ _ h; exact add_left_cancel h
    · intro a ha
      refine ⟨-d + a, mem_filter.mpr ⟨mem_univ _, ?_⟩, add_neg_cancel_left d a⟩
      simpa [add_neg_cancel_left] using ha
  have h2 : #S₁₁ + #S₀₁ = #A := by
    have hunion : S₁₁ ∪ S₀₁ = A := by
      ext y; simp only [S₁₁, S₀₁, mem_union, mem_filter, mem_univ, true_and]; tauto
    have hdisj : Disjoint S₁₁ S₀₁ :=
      disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₂.1 h₁.1
    rw [← card_union_of_disjoint hdisj, hunion]
  have htot : (#S₁₁ + #S₁₀) + (#S₀₁ + #S₀₀) = Fintype.card G := by
    have hunion : (S₁₁ ∪ S₁₀) ∪ (S₀₁ ∪ S₀₀) = univ := by
      ext y; simp only [S₁₁, S₁₀, S₀₁, S₀₀, mem_union, mem_filter, mem_univ, iff_true, true_and]
      tauto
    have hdisj1 : Disjoint S₁₁ S₁₀ := disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₂.2 h₁.2
    have hdisj2 : Disjoint S₀₁ S₀₀ := disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₂.2 h₁.2
    have hdisj12 : Disjoint (S₁₁ ∪ S₁₀) (S₀₁ ∪ S₀₀) := by
      rw [disjoint_left]
      intro y hy1 hy2
      simp only [S₁₁, S₁₀, S₀₁, S₀₀, mem_union, mem_filter, mem_univ, true_and] at hy1 hy2
      tauto
    rw [← card_union_of_disjoint hdisj1, ← card_union_of_disjoint hdisj2,
      ← card_union_of_disjoint hdisj12, hunion, card_univ]
  omega

/-- Replacing any block `X j` of a Goethals–Seidel difference family by its complement `univ \ X j`
produces another Goethals–Seidel difference family with parameters
`(v; ..., v - k j, ...; lam + v - 2 * k j)`. -/
theorem IsGoethalsSeidelDiffFamily.compl {v : ℕ} {k : Fin 4 → ℕ} {lam : ℕ}
    {X : Fin 4 → Finset G} (hX : IsGoethalsSeidelDiffFamily v k lam X) (j : Fin 4)
    (hle : 2 * k j ≤ lam + v) :
    IsGoethalsSeidelDiffFamily v (Function.update k j (v - k j)) (lam + v - 2 * k j)
      (Function.update X j (univ \ X j)) := by
  rcases hX with ⟨⟨hv, hk, hdiff⟩, hsum⟩
  have hkj_le : k j ≤ v := by
    rw [← hv, ← hk j]
    exact card_le_univ (X j)
  refine ⟨⟨hv, ?_, ?_⟩, ?_⟩
  · intro i
    by_cases hij : i = j
    · subst hij
      simp only [Function.update_self, card_sdiff_of_subset (subset_univ _), card_univ, hv, hk]
    · simp only [Function.update_of_ne hij, hk]
  · intro d hd
    have hsplit_upd :
        ∑ i : Fin 4, Finset.addDiffCount (Function.update X j (univ \ X j) i)
          (Function.update X j (univ \ X j) i) d =
        Finset.addDiffCount (univ \ X j) (univ \ X j) d +
          ∑ i ∈ (univ : Finset (Fin 4)).erase j, Finset.addDiffCount (X i) (X i) d := by
      rw [← add_sum_erase univ _ (mem_univ j), Function.update_self]
      refine congrArg (Finset.addDiffCount (univ \ X j) (univ \ X j) d + ·) ?_
      exact sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (mem_erase.mp hi).1]
    have hsplit_orig :
        ∑ i : Fin 4, Finset.addDiffCount (X i) (X i) d =
        Finset.addDiffCount (X j) (X j) d +
          ∑ i ∈ (univ : Finset (Fin 4)).erase j, Finset.addDiffCount (X i) (X i) d := by
      rw [← add_sum_erase univ _ (mem_univ j)]
    have horig := hdiff d hd
    have hcomp := addDiffCount_sdiff_univ (X j) d
    rw [hv, hk j] at hcomp
    omega
  · have hsum_upd :
        ∑ i : Fin 4, Function.update k j (v - k j) i =
        (v - k j) + ∑ i ∈ (univ : Finset (Fin 4)).erase j, k i := by
      rw [← add_sum_erase univ _ (mem_univ j), Function.update_self]
      refine congrArg ((v - k j) + ·) ?_
      exact sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (mem_erase.mp hi).1]
    have hsum_orig : ∑ i : Fin 4, k i = k j + ∑ i ∈ (univ : Finset (Fin 4)).erase j, k i := by
      rw [← add_sum_erase univ _ (mem_univ j)]
    omega

end DifferenceFamilies

section GroupInvariantMatrices

/-- A matrix `A : Matrix G G R` indexed by an additive group `G` is `G`-invariant if
`A (x + z) (y + z) = A x y` for all `x, y, z : G`. -/
def IsGroupInvariant {G R : Type*} [Add G] (A : Matrix G G R) : Prop :=
  ∀ x y z : G, A (x + z) (y + z) = A x y

/-- Definitional unfolding of `IsGroupInvariant`. -/
lemma isGroupInvariant_def {G R : Type*} [Add G] (A : Matrix G G R) :
    IsGroupInvariant A = ∀ x y z : G, A (x + z) (y + z) = A x y := rfl

/-- Characterization of `IsGroupInvariant`. -/
@[simp] lemma isGroupInvariant_iff {G R : Type*} [Add G] {A : Matrix G G R} :
    IsGroupInvariant A ↔ ∀ x y z : G, A (x + z) (y + z) = A x y := Iff.rfl

/-- Every circulant matrix over an additive commutative group is `G`-invariant. -/
theorem circulant_isGroupInvariant {G R : Type*} [AddCommGroup G] (f : G → R) :
    IsGroupInvariant (Matrix.circulant f) := by
  intro x y z
  simp [Matrix.circulant_apply, add_sub_add_right_eq_sub]

/-- Every `G`-invariant matrix over an additive group equals `Matrix.circulant (fun d ↦ A d 0)`. -/
theorem IsGroupInvariant.eq_circulant {G R : Type*} [AddGroup G] {A : Matrix G G R}
    (hA : IsGroupInvariant A) :
    A = Matrix.circulant (fun d ↦ A d 0) := by
  ext x y
  rw [Matrix.circulant_apply]
  have h := hA (x - y) 0 y
  simpa [sub_add_cancel, zero_add] using h

/-- The transpose of a `G`-invariant matrix is `G`-invariant. -/
theorem IsGroupInvariant.transpose {G R : Type*} [Add G] {A : Matrix G G R}
    (hA : IsGroupInvariant A) : IsGroupInvariant Aᵀ := by
  intro x y z
  exact hA y x z

/-- The negation of a `G`-invariant matrix is `G`-invariant. -/
theorem IsGroupInvariant.neg {G R : Type*} [Add G] [Neg R] {A : Matrix G G R}
    (hA : IsGroupInvariant A) : IsGroupInvariant (-A) := by
  intro x y z
  simp [hA x y z]

/-- The product of two `G`-invariant matrices over a finite additive group is `G`-invariant. -/
theorem IsGroupInvariant.mul {G R : Type*} [AddGroup G] [Fintype G] [NonUnitalNonAssocSemiring R]
    {A B : Matrix G G R} (hA : IsGroupInvariant A) (hB : IsGroupInvariant B) :
    IsGroupInvariant (A * B) := by
  intro x y z
  simp only [Matrix.mul_apply]
  refine Finset.sum_bij (fun u _ ↦ u - z) (fun _ _ ↦ mem_univ _) ?_ ?_ ?_
  · intro u₁ _ u₂ _ h; exact sub_left_inj.mp h
  · intro w _; exact ⟨w + z, mem_univ _, add_sub_cancel_right w z⟩
  · intro u _
    have h1 : A (x + z) u = A x (u - z) := by
      simpa [sub_add_cancel] using hA x (u - z) z
    have h2 : B u (y + z) = B (u - z) y := by
      simpa [sub_add_cancel] using hB (u - z) y z
    rw [h1, h2]

/-- Two `G`-invariant matrices over a finite additive commutative group and commutative semiring
commute. -/
theorem IsGroupInvariant.mul_comm {G R : Type*} [AddCommGroup G] [Fintype G] [CommSemiring R]
    {A B : Matrix G G R} (hA : IsGroupInvariant A) (hB : IsGroupInvariant B) :
    A * B = B * A := by
  rw [hA.eq_circulant, hB.eq_circulant]
  exact Matrix.circulant_mul_comm _ _

/-- The reverse-identity matrix `R` on an additive group `G`, defined by `R x y = δ_{x + y, 0}`. -/
def revIdentityMatrix (G R : Type*) [Add G] [Zero G] [DecidableEq G] [Zero R] [One R] :
    Matrix G G R :=
  Matrix.of fun x y ↦ if x + y = 0 then 1 else 0

@[simp] lemma revIdentityMatrix_apply {G R : Type*} [Add G] [Zero G] [DecidableEq G]
    [Zero R] [One R] (x y : G) :
    revIdentityMatrix G R x y = if x + y = 0 then 1 else 0 := rfl

/-- Over an additive commutative group, `revIdentityMatrix G R` is symmetric. -/
theorem revIdentityMatrix_isSymm {G R : Type*} [AddCommGroup G] [DecidableEq G]
    [Zero R] [One R] :
    (revIdentityMatrix G R).IsSymm := by
  ext x y
  simp [add_comm]

/-- `revIdentityMatrix G R` is an involution: `R * R = 1`. -/
theorem revIdentityMatrix_mul_self {G R : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Semiring R] :
    revIdentityMatrix G R * revIdentityMatrix G R = 1 := by
  ext x y
  simp only [Matrix.mul_apply, revIdentityMatrix_apply, Matrix.one_apply, ite_mul, one_mul,
    zero_mul, add_eq_zero_iff_neg_eq]
  rw [Finset.sum_ite_eq univ (-x) (fun z ↦ if -z = y then (1 : R) else 0)]
  simp only [mem_univ, ↓reduceIte, neg_neg]

/-- For a `G`-invariant matrix `A` over an abelian group, `A * R = R * Aᵀ`. -/
theorem IsGroupInvariant.mul_revIdentityMatrix_eq_revIdentityMatrix_mul_transpose
    {G R : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Semiring R]
    {A : Matrix G G R} (hA : IsGroupInvariant A) :
    A * revIdentityMatrix G R = revIdentityMatrix G R * Aᵀ := by
  ext x y
  simp only [Matrix.mul_apply, revIdentityMatrix_apply, Matrix.transpose_apply, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, add_eq_zero_iff_eq_neg]
  rw [Finset.sum_ite_eq' univ (-y) (fun z ↦ A x z)]
  have hrhs : (∑ j : G, if x = -j then A y j else 0) =
      ∑ j : G, if j = -x then A y j else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hiff : (x = -j) ↔ (j = -x) := ⟨fun h ↦ by rw [h, neg_neg], fun h ↦ by rw [h, neg_neg]⟩
    simp only [hiff]
  rw [hrhs, Finset.sum_ite_eq' univ (-x) (fun z ↦ A y z)]
  simp only [mem_univ, ↓reduceIte]
  have h := hA x (-y) (y - x)
  have h1 : x + (y - x) = y := add_sub_cancel x y
  have h2 : -y + (y - x) = -x := by abel
  rw [h1, h2] at h
  exact h.symm

/-- For a `G`-invariant matrix `A` over an abelian group, `R * A = Aᵀ * R`. -/
theorem IsGroupInvariant.revIdentityMatrix_mul_eq_transpose_mul
    {G R : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Semiring R]
    {A : Matrix G G R} (hA : IsGroupInvariant A) :
    revIdentityMatrix G R * A = Aᵀ * revIdentityMatrix G R := by
  simpa using (hA.transpose.mul_revIdentityMatrix_eq_revIdentityMatrix_mul_transpose).symm

/-- For a `G`-invariant matrix `A` over an abelian group, `A * R` is symmetric. -/
theorem IsGroupInvariant.mul_revIdentityMatrix_isSymm
    {G R : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [CommSemiring R]
    {A : Matrix G G R} (hA : IsGroupInvariant A) :
    (A * revIdentityMatrix G R).IsSymm := by
  dsimp only [Matrix.IsSymm]
  rw [Matrix.transpose_mul, revIdentityMatrix_isSymm.eq,
    hA.mul_revIdentityMatrix_eq_revIdentityMatrix_mul_transpose]

/-- For a `G`-invariant matrix `A` over an abelian group, `R * A` is symmetric. -/
theorem IsGroupInvariant.revIdentityMatrix_mul_isSymm
    {G R : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [CommSemiring R]
    {A : Matrix G G R} (hA : IsGroupInvariant A) :
    (revIdentityMatrix G R * A).IsSymm := by
  dsimp only [Matrix.IsSymm]
  rw [Matrix.transpose_mul, revIdentityMatrix_isSymm.eq,
    hA.revIdentityMatrix_mul_eq_transpose_mul]

/-- The `{±1}`-incidence matrix `A_X` of a subset `X ⊆ G`, with entries `-1` when `x - y ∈ X` and
`1` otherwise. -/
def pmBlockMatrix {G : Type*} (X : Finset G) (R : Type*) [Sub G] [DecidableEq G]
    [One R] [Neg R] : Matrix G G R :=
  Matrix.of fun x y ↦ if x - y ∈ X then -1 else 1

@[simp] lemma pmBlockMatrix_apply {G : Type*} (X : Finset G) (R : Type*) [Sub G] [DecidableEq G]
    [One R] [Neg R] (x y : G) :
    pmBlockMatrix X R x y = if x - y ∈ X then -1 else 1 := rfl

/-- `pmBlockMatrix X R` is `G`-invariant. -/
theorem pmBlockMatrix_isGroupInvariant {G : Type*} [AddGroup G] [DecidableEq G]
    (X : Finset G) (R : Type*) [One R] [Neg R] :
    IsGroupInvariant (pmBlockMatrix X R) := by
  intro x y z
  simp [add_sub_add_right_eq_sub]

/-- `pmBlockMatrix X R` is symmetric iff `X` is negation-closed (`-X = X`). -/
theorem pmBlockMatrix_isSymm_iff_isNegClosed {G : Type*} [AddGroup G] [DecidableEq G]
    {X : Finset G} {R : Type*} [One R] [Neg R] (hne : (-1 : R) ≠ 1) :
    (pmBlockMatrix X R).IsSymm ↔ X.IsNegClosed := by
  rw [Matrix.IsSymm, Finset.isNegClosed_iff]
  constructor
  · intro h d hd
    have hent := congrFun (congrFun h (-d)) 0
    simp only [Matrix.transpose_apply, pmBlockMatrix_apply, zero_sub, neg_neg, sub_zero, hd,
      ↓reduceIte] at hent
    split_ifs at hent with hnd
    · exact hnd
    · exact absurd hent hne
  · intro h
    ext x y
    simp only [Matrix.transpose_apply, pmBlockMatrix_apply]
    have hmem : y - x ∈ X ↔ x - y ∈ X := by
      constructor
      · intro hyx; simpa using h hyx
      · intro hxy; simpa using h hxy
    simp [hmem]

/-- A finite subset `X ⊆ G` is *skew* if `G` is the disjoint union of `X`, `-X`, and `{0}`. -/
def IsSkewSubset {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] (X : Finset G) : Prop :=
  (0 : G) ∉ X ∧ Disjoint X (X.image Neg.neg) ∧ X ∪ X.image Neg.neg ∪ {0} = univ

/-- Definitional unfolding of `IsSkewSubset`. -/
lemma isSkewSubset_def {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] (X : Finset G) :
    IsSkewSubset X =
      ((0 : G) ∉ X ∧ Disjoint X (X.image Neg.neg) ∧ X ∪ X.image Neg.neg ∪ {0} = univ) := rfl

/-- Characterization of `IsSkewSubset`. -/
@[simp] lemma isSkewSubset_iff {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {X : Finset G} :
    IsSkewSubset X ↔
      (0 : G) ∉ X ∧ Disjoint X (X.image Neg.neg) ∧ X ∪ X.image Neg.neg ∪ {0} = univ := Iff.rfl

/-- `pmBlockMatrix X ℤ` satisfies `A + Aᵀ = 2 • 1` iff `X` is a skew subset of `G`. -/
theorem pmBlockMatrix_add_transpose_eq_two_one_iff_isSkewSubset
    {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] (X : Finset G) :
    pmBlockMatrix X ℤ + (pmBlockMatrix X ℤ)ᵀ = (2 : ℤ) • (1 : Matrix G G ℤ) ↔ IsSkewSubset X := by
  constructor
  · intro h
    have hdiag : (0 : G) ∉ X := by
      intro h0
      have hent := congrFun (congrFun h 0) 0
      simp [pmBlockMatrix_apply, h0] at hent
    have hdisj : Disjoint X (X.image Neg.neg) := by
      rw [disjoint_left]
      intro d hd hnd
      rcases mem_image.mp hnd with ⟨y, hy, rfl⟩
      have hne : -y ≠ 0 := fun h0 ↦ hdiag (neg_eq_zero.mp h0 ▸ hy)
      have hent := congrFun (congrFun h (-y)) 0
      simp [pmBlockMatrix_apply, hd, hy, hne] at hent
    have hunion : X ∪ X.image Neg.neg ∪ {0} = univ := by
      ext d
      simp only [mem_union, mem_image, mem_singleton, mem_univ, iff_true]
      by_cases hd0 : d = 0
      · exact Or.inr hd0
      · left
        by_cases hdX : d ∈ X
        · exact Or.inl hdX
        · right
          refine ⟨-d, ?_, neg_neg d⟩
          by_contra hndX
          have hent := congrFun (congrFun h d) 0
          simp [pmBlockMatrix_apply, hdX, hndX, hd0] at hent
    exact ⟨hdiag, hdisj, hunion⟩
  · rintro ⟨hdiag, hdisj, hunion⟩
    ext x y
    simp only [Matrix.add_apply, Matrix.transpose_apply, pmBlockMatrix_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    by_cases hxy : x = y
    · subst hxy
      simp [hdiag]
    · have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
      have hmem : x - y ∈ univ := mem_univ _
      rw [← hunion, mem_union, mem_union, mem_singleton, mem_image] at hmem
      rcases hmem with (h1 | ⟨z, hz, hzeq⟩) | h0
      · have hnot : y - x ∉ X := by
          intro hyx
          have hneg : -(y - x) ∈ X.image Neg.neg := mem_image_of_mem _ hyx
          rw [neg_sub] at hneg
          exact disjoint_left.mp hdisj h1 hneg
        simp [hxy, h1, hnot]
      · have hyx : y - x ∈ X := by
          have : y - x = z := by rw [← neg_sub, ← hzeq, neg_neg]
          rwa [this]
        have hnot : x - y ∉ X := by
          intro hxyX
          have hneg : -(y - x) ∈ X.image Neg.neg := mem_image_of_mem _ hyx
          rw [neg_sub] at hneg
          exact disjoint_left.mp hdisj hxyX hneg
        simp [hxy, hyx, hnot]
      · exact absurd h0 hsub

/-- Row inner product of `pmBlockMatrix X R` in terms of `Finset.addDiffCount X X (x - y)`. -/
theorem pmBlockMatrix_mul_transpose_apply {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (X : Finset G) (R : Type*) [CommRing R] (x y : G) :
    (pmBlockMatrix X R * (pmBlockMatrix X R)ᵀ) x y =
      (Fintype.card G : R) - 4 * ((#X : R) - (Finset.addDiffCount X X (x - y) : R)) := by
  let S₁₁ := univ.filter fun z : G ↦ x - z ∈ X ∧ y - z ∈ X
  let S₁₀ := univ.filter fun z : G ↦ x - z ∈ X ∧ y - z ∉ X
  let S₀₁ := univ.filter fun z : G ↦ x - z ∉ X ∧ y - z ∈ X
  let S₀₀ := univ.filter fun z : G ↦ x - z ∉ X ∧ y - z ∉ X
  have hS₁₁ : #S₁₁ = Finset.addDiffCount X X (x - y) := by
    rw [Finset.addDiffCount_eq_card_filter_sub]
    refine Finset.card_bij (fun z _ ↦ (x - z, y - z)) ?_ ?_ ?_
    · intro z hz
      rw [mem_filter] at hz
      refine mem_filter.mpr ⟨mem_product.mpr ⟨hz.2.1, hz.2.2⟩, ?_⟩
      dsimp; abel_nf
    · intro z₁ _ z₂ _ h
      exact sub_right_inj.mp (Prod.mk.inj h).1
    · rintro ⟨a, b⟩ hp
      rw [mem_filter, mem_product] at hp
      dsimp at hp
      have hzb : x - (x - a) = a := sub_sub_cancel x a
      have hzc : y - (x - a) = b := by
        have hab : a - b = x - y := hp.2
        calc
          y - (x - a) = a - (x - y) := by abel
          _ = a - (a - b) := by rw [hab]
          _ = b := sub_sub_cancel a b
      have ha' : x - (x - a) ∈ X := by rw [hzb]; exact hp.1.1
      have hb' : y - (x - a) ∈ X := by rw [hzc]; exact hp.1.2
      exact ⟨x - a, mem_filter.mpr ⟨mem_univ _, ha', hb'⟩, Prod.ext hzb hzc⟩
  have h1 : #S₁₁ + #S₁₀ = #X := by
    have hunion : S₁₁ ∪ S₁₀ = univ.filter fun z : G ↦ x - z ∈ X := by
      ext z; simp only [S₁₁, S₁₀, mem_union, mem_filter, mem_univ, true_and]; tauto
    have hdisj : Disjoint S₁₁ S₁₀ := disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₂.2 h₁.2
    rw [← card_union_of_disjoint hdisj, hunion]
    refine Finset.card_bij (fun z _ ↦ x - z) ?_ ?_ ?_
    · intro z hz; exact (mem_filter.mp hz).2
    · intro z₁ _ z₂ _ h; exact sub_right_inj.mp h
    · intro a ha
      have ha' : x - (x - a) ∈ X := by rwa [sub_sub_cancel]
      exact ⟨x - a, mem_filter.mpr ⟨mem_univ _, ha'⟩, sub_sub_cancel x a⟩
  have h2 : #S₁₁ + #S₀₁ = #X := by
    have hunion : S₁₁ ∪ S₀₁ = univ.filter fun z : G ↦ y - z ∈ X := by
      ext z; simp only [S₁₁, S₀₁, mem_union, mem_filter, mem_univ, true_and]; tauto
    have hdisj : Disjoint S₁₁ S₀₁ := disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₂.1 h₁.1
    rw [← card_union_of_disjoint hdisj, hunion]
    refine Finset.card_bij (fun z _ ↦ y - z) ?_ ?_ ?_
    · intro z hz; exact (mem_filter.mp hz).2
    · intro z₁ _ z₂ _ h; exact sub_right_inj.mp h
    · intro b hb
      have hb' : y - (y - b) ∈ X := by rwa [sub_sub_cancel]
      exact ⟨y - b, mem_filter.mpr ⟨mem_univ _, hb'⟩, sub_sub_cancel y b⟩
  have hdisj1 : Disjoint S₁₁ S₁₀ := disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₂.2 h₁.2
  have hdisj2 : Disjoint S₀₁ S₀₀ := disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₂.2 h₁.2
  have hdisj12 : Disjoint (S₁₁ ∪ S₁₀) (S₀₁ ∪ S₀₀) := by
    rw [disjoint_left]
    intro z hy1 hy2
    simp only [S₁₁, S₁₀, S₀₁, S₀₀, mem_union, mem_filter, mem_univ, true_and] at hy1 hy2
    tauto
  have hunion : (S₁₁ ∪ S₁₀) ∪ (S₀₁ ∪ S₀₀) = univ := by
    ext z; simp only [S₁₁, S₁₀, S₀₁, S₀₀, mem_union, mem_filter, mem_univ, iff_true, true_and]
    tauto
  have htot : (#S₁₁ + #S₁₀) + (#S₀₁ + #S₀₀) = Fintype.card G := by
    rw [← card_union_of_disjoint hdisj1, ← card_union_of_disjoint hdisj2,
      ← card_union_of_disjoint hdisj12, hunion, card_univ]
  have hsum_split :
      (pmBlockMatrix X R * (pmBlockMatrix X R)ᵀ) x y =
        ((#S₁₁ : R) + (#S₀₀ : R)) - ((#S₁₀ : R) + (#S₀₁ : R)) := by
    rw [Matrix.mul_apply, ← hunion, sum_union hdisj12, sum_union hdisj1, sum_union hdisj2]
    have hs11 : ∑ z ∈ S₁₁, pmBlockMatrix X R x z * (pmBlockMatrix X R)ᵀ z y = (#S₁₁ : R) := by
      rw [sum_congr rfl fun z hz ↦ ?_, sum_const, nsmul_eq_mul, mul_one]
      have h := (mem_filter.mp hz).2
      simp [pmBlockMatrix_apply, h.1, h.2]
    have hs10 : ∑ z ∈ S₁₀, pmBlockMatrix X R x z * (pmBlockMatrix X R)ᵀ z y = -(#S₁₀ : R) := by
      rw [sum_congr rfl fun z hz ↦ ?_, sum_const, nsmul_eq_mul, mul_neg, mul_one]
      have h := (mem_filter.mp hz).2
      simp [pmBlockMatrix_apply, h.1, h.2]
    have hs01 : ∑ z ∈ S₀₁, pmBlockMatrix X R x z * (pmBlockMatrix X R)ᵀ z y = -(#S₀₁ : R) := by
      rw [sum_congr rfl fun z hz ↦ ?_, sum_const, nsmul_eq_mul, mul_neg, mul_one]
      have h := (mem_filter.mp hz).2
      simp [pmBlockMatrix_apply, h.1, h.2]
    have hs00 : ∑ z ∈ S₀₀, pmBlockMatrix X R x z * (pmBlockMatrix X R)ᵀ z y = (#S₀₀ : R) := by
      rw [sum_congr rfl fun z hz ↦ ?_, sum_const, nsmul_eq_mul, mul_one]
      have h := (mem_filter.mp hz).2
      simp [pmBlockMatrix_apply, h.1, h.2]
    rw [hs11, hs10, hs01, hs00]
    ring
  have hnat : #S₁₁ + #S₀₀ + 2 * #X = Fintype.card G + 2 * #S₁₁ := by omega
  have hcast : ((#S₁₁ + #S₀₀ + 2 * #X : ℕ) : R) = ((Fintype.card G + 2 * #S₁₁ : ℕ) : R) :=
    congrArg Nat.cast hnat
  have hcast1 : ((#S₁₁ + #S₁₀ : ℕ) : R) = ((#X : ℕ) : R) := congrArg Nat.cast h1
  have hcast2 : ((#S₁₁ + #S₀₁ : ℕ) : R) = ((#X : ℕ) : R) := congrArg Nat.cast h2
  push_cast at hcast hcast1 hcast2
  rw [hsum_split, ← hS₁₁]
  linear_combination hcast - hcast1 - hcast2

end GroupInvariantMatrices

section GoethalsSeidelArray

/-- The Goethals–Seidel array built from a `4`-tuple of `v × v` matrices `A : Fin 4 → Matrix G G R`
over an additive group `G` and ring `R`. -/
def goethalsSeidelArray {G R : Type*} [AddGroup G] [Fintype G] [DecidableEq G] [Ring R]
    (A : Fin 4 → Matrix G G R) : Matrix (Fin 4 × G) (Fin 4 × G) R :=
  Matrix.of fun ⟨p, x⟩ ⟨q, y⟩ ↦
    match p, q with
    | 0, 0 => A 0 x y
    | 0, 1 => (A 1 * revIdentityMatrix G R) x y
    | 0, 2 => (A 2 * revIdentityMatrix G R) x y
    | 0, 3 => (A 3 * revIdentityMatrix G R) x y
    | 1, 0 => (-(A 1 * revIdentityMatrix G R)) x y
    | 1, 1 => A 0 x y
    | 1, 2 => (-(revIdentityMatrix G R * A 3)) x y
    | 1, 3 => (revIdentityMatrix G R * A 2) x y
    | 2, 0 => (-(A 2 * revIdentityMatrix G R)) x y
    | 2, 1 => (revIdentityMatrix G R * A 3) x y
    | 2, 2 => A 0 x y
    | 2, 3 => (-(revIdentityMatrix G R * A 1)) x y
    | 3, 0 => (-(A 3 * revIdentityMatrix G R)) x y
    | 3, 1 => (-(revIdentityMatrix G R * A 2)) x y
    | 3, 2 => (revIdentityMatrix G R * A 1) x y
    | 3, 3 => A 0 x y

/-- Entrywise evaluation of `goethalsSeidelArray`. -/
@[simp] lemma goethalsSeidelArray_apply {G R : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    [Ring R] (A : Fin 4 → Matrix G G R) (p q : Fin 4) (x y : G) :
    goethalsSeidelArray A ⟨p, x⟩ ⟨q, y⟩ =
      match p, q with
      | 0, 0 => A 0 x y
      | 0, 1 => (A 1 * revIdentityMatrix G R) x y
      | 0, 2 => (A 2 * revIdentityMatrix G R) x y
      | 0, 3 => (A 3 * revIdentityMatrix G R) x y
      | 1, 0 => (-(A 1 * revIdentityMatrix G R)) x y
      | 1, 1 => A 0 x y
      | 1, 2 => (-(revIdentityMatrix G R * A 3)) x y
      | 1, 3 => (revIdentityMatrix G R * A 2) x y
      | 2, 0 => (-(A 2 * revIdentityMatrix G R)) x y
      | 2, 1 => (revIdentityMatrix G R * A 3) x y
      | 2, 2 => A 0 x y
      | 2, 3 => (-(revIdentityMatrix G R * A 1)) x y
      | 3, 0 => (-(A 3 * revIdentityMatrix G R)) x y
      | 3, 1 => (-(revIdentityMatrix G R * A 2)) x y
      | 3, 2 => (revIdentityMatrix G R * A 1) x y
      | 3, 3 => A 0 x y := rfl

private def gsaBlock {G R : Type*} [AddGroup G] [Fintype G] [DecidableEq G] [Ring R]
    (A : Fin 4 → Matrix G G R) (p q : Fin 4) : Matrix G G R :=
  match p, q with
  | 0, 0 => A 0
  | 0, 1 => A 1 * revIdentityMatrix G R
  | 0, 2 => A 2 * revIdentityMatrix G R
  | 0, 3 => A 3 * revIdentityMatrix G R
  | 1, 0 => -(A 1 * revIdentityMatrix G R)
  | 1, 1 => A 0
  | 1, 2 => -(revIdentityMatrix G R * A 3)
  | 1, 3 => revIdentityMatrix G R * A 2
  | 2, 0 => -(A 2 * revIdentityMatrix G R)
  | 2, 1 => revIdentityMatrix G R * A 3
  | 2, 2 => A 0
  | 2, 3 => -(revIdentityMatrix G R * A 1)
  | 3, 0 => -(A 3 * revIdentityMatrix G R)
  | 3, 1 => -(revIdentityMatrix G R * A 2)
  | 3, 2 => revIdentityMatrix G R * A 1
  | 3, 3 => A 0

private lemma goethalsSeidelArray_mul_transpose_block {G R : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] [CommRing R] (A : Fin 4 → Matrix G G R) (p q : Fin 4) (x y : G) :
    (goethalsSeidelArray A * (goethalsSeidelArray A)ᵀ) (p, x) (q, y) =
      (∑ r : Fin 4, gsaBlock A p r * (gsaBlock A q r)ᵀ) x y := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.transpose_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  fin_cases p <;> fin_cases q <;> fin_cases r <;> rfl

/-- Orthogonality of the Goethals–Seidel array for any `4`-tuple of `G`-invariant matrices over a
finite abelian group `G` and commutative ring `R`. -/
theorem goethalsSeidelArray_mul_transpose {G R : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] [CommRing R] {A : Fin 4 → Matrix G G R}
    (hA : ∀ i : Fin 4, IsGroupInvariant (A i)) :
    goethalsSeidelArray A * (goethalsSeidelArray A)ᵀ =
      Matrix.of fun ⟨p, x⟩ ⟨q, y⟩ ↦
        if p = q then (∑ i : Fin 4, A i * (A i)ᵀ) x y else 0 := by
  have hrev2 : revIdentityMatrix G R * revIdentityMatrix G R = 1 := revIdentityMatrix_mul_self
  have hrevT : (revIdentityMatrix G R)ᵀ = revIdentityMatrix G R := revIdentityMatrix_isSymm.eq
  have hAR : ∀ i : Fin 4, (A i * revIdentityMatrix G R)ᵀ = A i * revIdentityMatrix G R :=
    fun i ↦ (hA i).mul_revIdentityMatrix_isSymm.eq
  have hRA : ∀ i : Fin 4, (revIdentityMatrix G R * A i)ᵀ = revIdentityMatrix G R * A i :=
    fun i ↦ (hA i).revIdentityMatrix_mul_isSymm.eq
  have hAR_eq : ∀ i : Fin 4, A i * revIdentityMatrix G R = revIdentityMatrix G R * (A i)ᵀ :=
    fun i ↦ (hA i).mul_revIdentityMatrix_eq_revIdentityMatrix_mul_transpose
  have hRA_eq : ∀ i : Fin 4, revIdentityMatrix G R * A i = (A i)ᵀ * revIdentityMatrix G R :=
    fun i ↦ (hA i).revIdentityMatrix_mul_eq_transpose_mul
  have hcomm : ∀ i j : Fin 4, A i * A j = A j * A i := fun i j ↦ (hA i).mul_comm (hA j)
  have hcommT : ∀ i j : Fin 4, A i * (A j)ᵀ = (A j)ᵀ * A i :=
    fun i j ↦ (hA i).mul_comm (hA j).transpose
  have hcommTT : ∀ i j : Fin 4, (A i)ᵀ * (A j)ᵀ = (A j)ᵀ * (A i)ᵀ :=
    fun i j ↦ (hA i).transpose.mul_comm (hA j).transpose
  have hdiagT : ∀ i : Fin 4, (A i)ᵀ * A i = A i * (A i)ᵀ := fun i ↦ (hcommT i i).symm
  have hcross1 : ∀ i j : Fin 4,
      (A i * revIdentityMatrix G R) * (revIdentityMatrix G R * A j) = A i * A j := by
    intro i j
    calc
      (A i * revIdentityMatrix G R) * (revIdentityMatrix G R * A j)
        = A i * (revIdentityMatrix G R * revIdentityMatrix G R) * A j := by
            simp [Matrix.mul_assoc]
      _ = A i * A j := by rw [hrev2, Matrix.mul_one]
  have hcross2 : ∀ i j : Fin 4,
      (A i * revIdentityMatrix G R) * (A j * revIdentityMatrix G R) = A i * (A j)ᵀ := by
    intro i j
    rw [hAR_eq j, ← Matrix.mul_assoc, Matrix.mul_assoc (A i), hrev2, Matrix.mul_one]
  have hcross3 : ∀ i j : Fin 4,
      (revIdentityMatrix G R * A i) * (revIdentityMatrix G R * A j) = (A i)ᵀ * A j := by
    intro i j
    calc
      (revIdentityMatrix G R * A i) * (revIdentityMatrix G R * A j)
        = ((A i)ᵀ * revIdentityMatrix G R) * (revIdentityMatrix G R * A j) := by rw [hRA_eq i]
      _ = (A i)ᵀ * (revIdentityMatrix G R * (revIdentityMatrix G R * A j)) := Matrix.mul_assoc _ _ _
      _ = (A i)ᵀ * ((revIdentityMatrix G R * revIdentityMatrix G R) * A j) := by
          rw [← Matrix.mul_assoc (revIdentityMatrix G R)]
      _ = (A i)ᵀ * A j := by rw [hrev2, Matrix.one_mul]
  have h_id1 : ∀ i j : Fin 4,
      A i * (revIdentityMatrix G R * A j) = revIdentityMatrix G R * A j * (A i)ᵀ := by
    intro i j
    calc
      A i * (revIdentityMatrix G R * A j)
        = (A i * revIdentityMatrix G R) * A j := (Matrix.mul_assoc _ _ _).symm
      _ = (revIdentityMatrix G R * (A i)ᵀ) * A j := by rw [hAR_eq i]
      _ = revIdentityMatrix G R * ((A i)ᵀ * A j) := Matrix.mul_assoc _ _ _
      _ = revIdentityMatrix G R * (A j * (A i)ᵀ) := by rw [hcommT j i]
      _ = revIdentityMatrix G R * A j * (A i)ᵀ := (Matrix.mul_assoc _ _ _).symm
  have h_id2 : ∀ i j : Fin 4,
      A i * revIdentityMatrix G R * (A j)ᵀ = A j * (A i * revIdentityMatrix G R) := by
    intro i j
    rw [Matrix.mul_assoc (A i), ← hAR_eq j, ← Matrix.mul_assoc, hcomm i j, Matrix.mul_assoc]
  have h_id3 : ∀ i j : Fin 4,
      revIdentityMatrix G R * A i * (A j * revIdentityMatrix G R) = (A i)ᵀ * (A j)ᵀ := by
    intro i j
    calc
      revIdentityMatrix G R * A i * (A j * revIdentityMatrix G R)
        = ((A i)ᵀ * revIdentityMatrix G R) * (revIdentityMatrix G R * (A j)ᵀ) := by
          rw [hRA_eq i, hAR_eq j]
      _ = (A i)ᵀ * (revIdentityMatrix G R * (revIdentityMatrix G R * (A j)ᵀ)) :=
          Matrix.mul_assoc _ _ _
      _ = (A i)ᵀ * ((revIdentityMatrix G R * revIdentityMatrix G R) * (A j)ᵀ) := by
          rw [← Matrix.mul_assoc (revIdentityMatrix G R)]
      _ = (A i)ᵀ * (A j)ᵀ := by rw [hrev2, Matrix.one_mul]
  ext ⟨p, x⟩ ⟨q, y⟩
  rw [goethalsSeidelArray_mul_transpose_block A p q x y, Matrix.of_apply]
  fin_cases p <;> fin_cases q <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ↓reduceIte, Fin.sum_univ_four,
      gsaBlock, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.add_apply, Matrix.neg_apply,
      hAR, hRA, hcross1, hcross2, hcross3, hdiagT, h_id1, h_id2, h_id3]
  all_goals
    try (split_ifs with h_eq; · exfalso; revert h_eq; decide)
    first
    | (rw [hcomm 1 2]; abel_nf)
    | (rw [hcomm 1 3]; abel_nf)
    | (rw [hcomm 2 3]; abel_nf)
    | (rw [hcommT 1 2]; abel_nf)
    | (rw [hcommT 2 1]; abel_nf)
    | (rw [hcommT 1 3]; abel_nf)
    | (rw [hcommT 2 3]; abel_nf)
    | (rw [hcommT 3 1]; abel_nf)
    | (rw [hcommT 3 2]; abel_nf)
    | (rw [hcommTT 1 2]; abel_nf)
    | (rw [hcommTT 1 3]; abel_nf)
    | (rw [hcommTT 2 3]; abel_nf)
    | abel_nf

/-- Entry formula for `pmBlockMatrix X R * revIdentityMatrix G R`. -/
lemma pmBlockMatrix_mul_revIdentityMatrix_apply {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (X : Finset G) (R : Type*) [Ring R] (x y : G) :
    (pmBlockMatrix X R * revIdentityMatrix G R) x y = if x + y ∈ X then -1 else 1 := by
  simp only [Matrix.mul_apply, pmBlockMatrix_apply, revIdentityMatrix_apply, mul_ite, mul_one,
    mul_zero, add_eq_zero_iff_eq_neg]
  rw [Finset.sum_ite_eq' univ (-y) _]
  simp [sub_neg_eq_add]

/-- Entry formula for `revIdentityMatrix G R * pmBlockMatrix X R`. -/
lemma revIdentityMatrix_mul_pmBlockMatrix_apply {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (X : Finset G) (R : Type*) [Ring R] (x y : G) :
    (revIdentityMatrix G R * pmBlockMatrix X R) x y = if -x - y ∈ X then -1 else 1 := by
  simp only [Matrix.mul_apply, revIdentityMatrix_apply, pmBlockMatrix_apply, ite_mul, one_mul,
    zero_mul, add_eq_zero_iff_neg_eq]
  rw [Finset.sum_ite_eq univ (-x) _]
  simp

/-- **Goethals–Seidel Hadamard theorem**: plugging `pmBlockMatrix (X i) ℤ` of a Goethals–Seidel
difference family `X` in a finite abelian group `G` of order `v` into `goethalsSeidelArray` yields
an integer Hadamard matrix of order `4v`. -/
theorem IsGoethalsSeidelDiffFamily.isHadamard_goethalsSeidelArray
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {v : ℕ} {k : Fin 4 → ℕ} {lam : ℕ} {X : Fin 4 → Finset G}
    (hX : IsGoethalsSeidelDiffFamily v k lam X) :
    (goethalsSeidelArray (fun i ↦ pmBlockMatrix (X i) ℤ)).IsHadamard := by
  rcases hX with ⟨⟨hv, hk, hdiff⟩, hsum⟩
  let A : Fin 4 → Matrix G G ℤ := fun i ↦ pmBlockMatrix (X i) ℤ
  have hA : ∀ i : Fin 4, IsGroupInvariant (A i) := fun i ↦ pmBlockMatrix_isGroupInvariant (X i) ℤ
  have hdiag : ∑ i : Fin 4, A i * (A i)ᵀ = ((4 * v : ℕ) : ℤ) • (1 : Matrix G G ℤ) := by
    ext x y
    dsimp only [A]
    simp only [Matrix.sum_apply, pmBlockMatrix_mul_transpose_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    by_cases hxy : x = y
    · subst hxy
      simp only [sub_self, Finset.addDiffCount_self_zero, sub_self, mul_zero, sub_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hv, ↓reduceIte,
        mul_one, Nat.cast_mul, Nat.cast_ofNat]
    · have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
      have hdiff_cast :
          ((∑ i : Fin 4, Finset.addDiffCount (X i) (X i) (x - y) : ℕ) : ℤ) = (lam : ℤ) :=
        congrArg Nat.cast (hdiff (x - y) hsub)
      have hsum_cast : ((∑ i : Fin 4, #(X i) : ℕ) : ℤ) = ((lam + v : ℕ) : ℤ) := by
        have h1 : ∑ i : Fin 4, #(X i) = ∑ i : Fin 4, k i := sum_congr rfl fun i _ ↦ hk i
        rw [h1, hsum]
      push_cast at hdiff_cast hsum_cast
      simp only [hxy, ↓reduceIte, mul_zero, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hv]
      linear_combination -4 * hsum_cast + 4 * hdiff_cast
  have hmul :
      goethalsSeidelArray A * (goethalsSeidelArray A)ᴴ =
        (Fintype.card (Fin 4 × G) : ℤ) • (1 : Matrix (Fin 4 × G) (Fin 4 × G) ℤ) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, goethalsSeidelArray_mul_transpose hA, hdiag]
    ext ⟨p, x⟩ ⟨q, y⟩
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, Fintype.card_prod,
      Fintype.card_fin, hv, Prod.mk.injEq, smul_eq_mul]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq]
  have hreg : IsRegular (Fintype.card (Fin 4 × G) : ℤ) := by
    rw [Fintype.card_prod, Fintype.card_fin, hv]
    have hvpos : 0 < v := by rw [← hv]; exact Fintype.card_pos
    exact IsRegular.of_ne_zero (by positivity)
  refine Matrix.IsHadamard.of_mul_conjTranspose (fun ⟨p, x⟩ ⟨q, y⟩ ↦ ?_) hmul hreg
  rw [Unitary.mem_iff_eq_one_or_eq_neg_one]
  fin_cases p <;> fin_cases q <;>
    simp only [goethalsSeidelArray, Matrix.of_apply, Matrix.neg_apply, pmBlockMatrix_apply,
      pmBlockMatrix_mul_revIdentityMatrix_apply, revIdentityMatrix_mul_pmBlockMatrix_apply] <;>
    split_ifs <;> simp

/-- **Skew-Hadamard theorem** (Section 1): if the first block `X 0` of a Goethals–Seidel difference
family is skew, then `H = goethalsSeidelArray A` is a skew-Hadamard matrix, i.e., `H` is
Hadamard and `H + Hᵀ = 2 • 1`. -/
theorem IsGoethalsSeidelDiffFamily.isSkewHadamard_goethalsSeidelArray
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {v : ℕ} {k : Fin 4 → ℕ} {lam : ℕ} {X : Fin 4 → Finset G}
    (hX : IsGoethalsSeidelDiffFamily v k lam X) (hskew : IsSkewSubset (X 0)) :
    let H := goethalsSeidelArray (fun i ↦ pmBlockMatrix (X i) ℤ)
    H.IsHadamard ∧ H + Hᵀ = (2 : ℤ) • (1 : Matrix (Fin 4 × G) (Fin 4 × G) ℤ) := by
  intro H
  refine ⟨hX.isHadamard_goethalsSeidelArray, ?_⟩
  let A : Fin 4 → Matrix G G ℤ := fun i ↦ pmBlockMatrix (X i) ℤ
  have hA : ∀ i : Fin 4, IsGroupInvariant (A i) := fun i ↦ pmBlockMatrix_isGroupInvariant (X i) ℤ
  have hA0 : A 0 + (A 0)ᵀ = (2 : ℤ) • (1 : Matrix G G ℤ) :=
    (pmBlockMatrix_add_transpose_eq_two_one_iff_isSkewSubset (X 0)).mpr hskew
  have hAR : ∀ i : Fin 4, (A i * revIdentityMatrix G ℤ)ᵀ = A i * revIdentityMatrix G ℤ :=
    fun i ↦ (hA i).mul_revIdentityMatrix_isSymm.eq
  have hRA : ∀ i : Fin 4, (revIdentityMatrix G ℤ * A i)ᵀ = revIdentityMatrix G ℤ * A i :=
    fun i ↦ (hA i).revIdentityMatrix_mul_isSymm.eq
  have h0_entry : ∀ x y : G,
      pmBlockMatrix (X 0) ℤ x y + pmBlockMatrix (X 0) ℤ y x =
        (2 : ℤ) • if x = y then 1 else 0 := by
    intro x y
    have h0 := congrFun (congrFun hA0 x) y
    simpa [A, Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply]
      using h0
  have hAR_entry : ∀ (i : Fin 4) (x y : G),
      (pmBlockMatrix (X i) ℤ * revIdentityMatrix G ℤ) y x =
        (pmBlockMatrix (X i) ℤ * revIdentityMatrix G ℤ) x y := by
    intro i x y
    simpa [A, Matrix.transpose_apply] using congrFun (congrFun (hAR i) x) y
  have hRA_entry : ∀ (i : Fin 4) (x y : G),
      (revIdentityMatrix G ℤ * pmBlockMatrix (X i) ℤ) y x =
        (revIdentityMatrix G ℤ * pmBlockMatrix (X i) ℤ) x y := by
    intro i x y
    simpa [A, Matrix.transpose_apply] using congrFun (congrFun (hRA i) x) y
  ext ⟨p, x⟩ ⟨q, y⟩
  simp only [H, goethalsSeidelArray, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq]
  fin_cases p <;> fin_cases q <;>
    simp [h0_entry, hAR_entry, hRA_entry, -pmBlockMatrix_apply]

end GoethalsSeidelArray

end Papers.arxiv_2101_05429
