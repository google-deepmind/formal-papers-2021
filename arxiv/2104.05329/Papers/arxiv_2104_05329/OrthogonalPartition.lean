module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Ling, Jinjie Liu, Chen Ouyang, Liqun
   Qi, "ST-SVD Factorization and s-Diagonal Tensors", arXiv:2104.05329 (v3),
   https://arxiv.org/abs/2104.05329. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Setoid.Partition
public import Papers.arxiv_2104_05329.KilmerMartin

import Mathlib.Analysis.Real.Cardinality

/-!
# Orthogonal Partition of Third-Order Tensor Space and Equicardinality of Nonzero Classes

This module formalizes the orthogonal partition theorem for third-order real tensor space
`T(m, n, p)` (`Tensor3 m n p`) under standard Lean axioms. Orthogonal equivalence (`IsOrthEquiv`)
is an equivalence relation partitioning `T(m, n, p)` into disjoint fibers `G⁻¹(S)` of the
Kilmer–Martin mapping `G` (`kilmerMartin`), each containing a unique s-diagonal representative
`S ∈ S(m, n, p)` (`sDiagonalSet m n p`). Consequently, the quotient by orthogonal equivalence is
canonically in bijection with `S(m, n, p)` (`orthQuotientEquivSDiagonal`), and all tensors in an
orthogonal equivalence class share identical tensor tubal rank (`tubalRank`) and T-singular values
(`tSingularValue`), explicitly computable from the diagonal tubes of the s-diagonal tensor in that
class.

We also formalize the exact scope of equicardinality across nonzero orthogonal equivalence classes:
whenever `2 ≤ m ∨ 2 ≤ n`, every nonzero orthogonal equivalence class has continuum cardinality and
any two nonzero classes are in bijection (`nonempty_equiv_orthEquivClass_of_ne_zero`). Under the
standing positivity and mode-3 assumptions `0 < m`, `0 < n`, and `2 ≤ p`, this dimension condition
is both necessary and sufficient (`forall_nonempty_equiv_orthEquivClass_iff`), witnessed by an
explicit two-element equivalence class counterexample on `Tensor3 1 1 p`
(`not_nonempty_equiv_orthEquivClass_one_one`, `orthEquivClass_counterexample_112`).

## Main declarations

* `Papers.arxiv_2104_05329.isOrthEquiv_equivalence`,
  `Papers.arxiv_2104_05329.orthEquivSetoid`, `Papers.arxiv_2104_05329.orthEquivClass`,
  `Papers.arxiv_2104_05329.isOrthEquiv_iff_kilmerMartin_eq`,
  `Papers.arxiv_2104_05329.orthEquivClass_eq_iff`,
  `Papers.arxiv_2104_05329.orthEquivClass_eq_preimage_kilmerMartin`,
  `Papers.arxiv_2104_05329.orthEquivClass_disjoint_or_eq`,
  `Papers.arxiv_2104_05329.iUnion_orthEquivClass`,
  `Papers.arxiv_2104_05329.isPartition_range_orthEquivClass`,
  `Papers.arxiv_2104_05329.iUnion_preimage_kilmerMartin_sDiagonalSet`,
  `Papers.arxiv_2104_05329.orthEquivClass_zero`,
  `Papers.arxiv_2104_05329.ne_zero_of_mem_orthEquivClass`:
  orthogonal equivalence relation, equivalence classes, set-theoretic partition and fiber
  partition `G⁻¹(S)` of `T(m, n, p)`, and singleton zero class.
* `Papers.arxiv_2104_05329.eq_of_isSDiagonal_of_isOrthEquiv`,
  `Papers.arxiv_2104_05329.existsUnique_isSDiagonal_mem_orthEquivClass`,
  `Papers.arxiv_2104_05329.orthQuotientEquivSDiagonal`:
  equality of orthogonally equivalent s-diagonal tensors, unique s-diagonal representative in each
  orthogonal equivalence class, and canonical bijection between the quotient space and
  `sDiagonalSet m n p`.
* `Papers.arxiv_2104_05329.tubalRank_eq_of_isOrthEquiv`,
  `Papers.arxiv_2104_05329.tSingularValue_eq_of_isOrthEquiv`,
  `Papers.arxiv_2104_05329.tSingularValue_eq_of_mem_orthEquivClass_isSDiagonal`,
  `Papers.arxiv_2104_05329.tubalRank_eq_of_mem_orthEquivClass_isSDiagonal`:
  invariance of tensor tubal rank and T-singular values across orthogonal equivalence classes and
  closed-form formulas in terms of the s-diagonal representative.
* `Papers.arxiv_2104_05329.nonempty_equiv_orthEquivClass_of_ne_zero`,
  `Papers.arxiv_2104_05329.constSDiagonal11`,
  `Papers.arxiv_2104_05329.orthEquivClass_constSDiagonal11_eq_pair`,
  `Papers.arxiv_2104_05329.not_nonempty_equiv_orthEquivClass_one_one`,
  `Papers.arxiv_2104_05329.orthEquivClass_counterexample_112`,
  `Papers.arxiv_2104_05329.not_forall_nonempty_equiv_orthEquivClass`,
  `Papers.arxiv_2104_05329.standing_hypotheses_nonvacuous`,
  `Papers.arxiv_2104_05329.forall_nonempty_equiv_orthEquivClass_iff`:
  bijections between nonzero orthogonal equivalence classes when `2 ≤ m ∨ 2 ≤ n`, the `m = n = 1`
  stabilizer discrepancy on `Tensor3 1 1 p` (`2 ≤ p`), refutation of the unrestricted claim,
  non-vacuity witness, and the sharp dimension characterization.

## Source correspondence

Corresponds to `LLOQnew.tex` (`arXiv:2104.05329v3`):
* Section 4, Theorem 4.3 (`\label{t4.4}`, lines 301–312):
  - Clause 1 (partition into orthogonal equivalence classes): `isOrthEquiv_equivalence`,
    `orthEquivSetoid`, `orthEquivClass`, `orthEquivClass_disjoint_or_eq`, `iUnion_orthEquivClass`.
  - Clause 2 (unique s-diagonal tensor per class) & quotient bijection:
    `existsUnique_isSDiagonal_mem_orthEquivClass`, `orthQuotientEquivSDiagonal`.
  - Clause 3 (equicardinality of nonzero classes): `nonempty_equiv_orthEquivClass_of_ne_zero`,
    `constSDiagonal11`, `orthEquivClass_constSDiagonal11_eq_pair`,
    `not_nonempty_equiv_orthEquivClass_one_one`, `orthEquivClass_counterexample_112`,
    `forall_nonempty_equiv_orthEquivClass_iff`.
  - Clause 4 (orthogonally equivalent s-diagonal tensors are equal):
    `eq_of_isSDiagonal_of_isOrthEquiv`.
  - Clause 5 (shared tensor tubal rank and T-singular values from s-diagonal entries):
    `tubalRank_eq_of_isOrthEquiv`, `tSingularValue_eq_of_isOrthEquiv`,
    `tSingularValue_eq_of_mem_orthEquivClass_isSDiagonal`,
    `tubalRank_eq_of_mem_orthEquivClass_isSDiagonal`.
* Section 8, Final Remarks (line 629, `G⁻¹(S)` for `S ∈ S(m, n, p)` partitioning `T(m, n, p)`):
  `orthEquivClass_eq_preimage_kilmerMartin`, `iUnion_preimage_kilmerMartin_sDiagonalSet`.

## Formalization notes

In `arXiv:2104.05329v3`, Section 4, Theorem 4.3 (`\label{t4.4}`, lines 303–312), the third sentence
states without restriction on `m, n ≥ 1` (`p ≥ 2`) that all nonzero orthogonal equivalence classes
in `T(m, n, p)` have the same cardinality. In the proof (lines 307–311), the correspondence
`U * S₁ * Vᵀ ↔ U * S₂ * Vᵀ` is treated as one-to-one without accounting for differences in the
two-sided orthogonal stabilizer of `S₁` and `S₂`. When `m = n = 1` and `p ≥ 2`, the constant
nonzero s-diagonal tensor `constSDiagonal11 p` (with all entries `p⁻¹`) has Fourier slices
`Δ^{(0)} = 1` and `Δ^{(k)} = 0` for `k ≠ 0`; since `Δ^{(0)}(U), Δ^{(0)}(V) ∈ {±1}` for every
`U, V ∈ O(1, 1, p)`, its orthogonal equivalence class `{constSDiagonal11 p, -constSDiagonal11 p}`
has cardinality `2` (`orthEquivClass_constSDiagonal11_eq_pair`), whereas the orthogonal equivalence
class of `identityTensor 1 p` contains at least the `4` distinct signed mode-3 shift tensors
`± cyclicShiftTensor 1 p 0` and `± cyclicShiftTensor 1 p ⟨1, _⟩` (and has cardinality `4` for
`p = 2` and continuum cardinality for `p ≥ 3`), precluding any bijection
(`not_nonempty_equiv_orthEquivClass_one_one`, `orthEquivClass_counterexample_112`). Whenever
`2 ≤ m ∨ 2 ≤ n`, every nonzero orthogonal equivalence class has continuum cardinality
(`nonempty_equiv_orthEquivClass_of_ne_zero`), yielding the exact condition `2 ≤ m ∨ 2 ≤ n`
(`forall_nonempty_equiv_orthEquivClass_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2104_05329

open scoped BigOperators Matrix

/-! ### 1. Orthogonal equivalence relation, classes, and fiber partition of `T(m, n, p)` -/

/-- Orthogonal equivalence `IsOrthEquiv` is an equivalence relation on `Tensor3 m n p`. -/
theorem isOrthEquiv_equivalence (m n p : ℕ) [NeZero p] :
    Equivalence (@IsOrthEquiv m n p _) :=
  ⟨IsOrthEquiv.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Setoid on `Tensor3 m n p` induced by orthogonal equivalence `IsOrthEquiv`. -/
def orthEquivSetoid (m n p : ℕ) [NeZero p] : Setoid (Tensor3 m n p) where
  r := IsOrthEquiv
  iseqv := isOrthEquiv_equivalence m n p

/-- The orthogonal equivalence class `{ B ∈ T(m, n, p) | IsOrthEquiv B A }` of a third-order real
tensor `A : Tensor3 m n p`. -/
def orthEquivClass {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) : Set (Tensor3 m n p) :=
  { B | IsOrthEquiv B A }

/-- Definitional expansion of `orthEquivClass`. -/
theorem orthEquivClass_def {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) :
    orthEquivClass A = { B | IsOrthEquiv B A } := rfl

@[simp, grind =]
theorem mem_orthEquivClass_iff {m n p : ℕ} [NeZero p] {A B : Tensor3 m n p} :
    B ∈ orthEquivClass A ↔ IsOrthEquiv B A :=
  Iff.rfl

/-- Every third-order real tensor belongs to its own orthogonal equivalence class. -/
theorem self_mem_orthEquivClass {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) :
    A ∈ orthEquivClass A :=
  IsOrthEquiv.refl A

/-- Two third-order real tensors are orthogonally equivalent if and only if they have the same
Kilmer–Martin image `G(A) = G(B)`. -/
theorem isOrthEquiv_iff_kilmerMartin_eq {m n p : ℕ} [NeZero p] {A B : Tensor3 m n p} :
    IsOrthEquiv A B ↔ kilmerMartin A = kilmerMartin B := by
  refine ⟨kilmerMartin_eq_of_isOrthEquiv, fun h ↦ ?_⟩
  exact (isOrthEquiv_kilmerMartin A).trans (h ▸ (isOrthEquiv_kilmerMartin B).symm)

/-- Two orthogonal equivalence classes coincide if and only if their generating tensors are
orthogonally equivalent. -/
theorem orthEquivClass_eq_iff {m n p : ℕ} [NeZero p] {A B : Tensor3 m n p} :
    orthEquivClass A = orthEquivClass B ↔ IsOrthEquiv A B := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmem : A ∈ orthEquivClass B := h ▸ self_mem_orthEquivClass A
    exact hmem
  · ext C
    exact ⟨fun hCA ↦ hCA.trans h, fun hCB ↦ hCB.trans h.symm⟩

/-- The orthogonal equivalence class of `A` is precisely the Kilmer–Martin fiber
`kilmerMartin ⁻¹' {kilmerMartin A}`. -/
theorem orthEquivClass_eq_preimage_kilmerMartin {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) :
    orthEquivClass A = kilmerMartin ⁻¹' {kilmerMartin A} := by
  ext B
  simp [isOrthEquiv_iff_kilmerMartin_eq]

/-- Any two orthogonal equivalence classes in `Tensor3 m n p` are either disjoint or equal. -/
theorem orthEquivClass_disjoint_or_eq {m n p : ℕ} [NeZero p] (A B : Tensor3 m n p) :
    Disjoint (orthEquivClass A) (orthEquivClass B) ∨ orthEquivClass A = orthEquivClass B := by
  rw [Set.disjoint_iff_inter_eq_empty]
  by_cases h : (orthEquivClass A ∩ orthEquivClass B).Nonempty
  · right
    obtain ⟨C, hCA, hCB⟩ := h
    exact orthEquivClass_eq_iff.mpr (hCA.symm.trans hCB)
  · left
    exact Set.not_nonempty_iff_eq_empty.mp h

/-- The orthogonal equivalence classes cover the entire tensor space `Tensor3 m n p`. -/
theorem iUnion_orthEquivClass {m n p : ℕ} [NeZero p] :
    (⋃ A : Tensor3 m n p, orthEquivClass A) = Set.univ := by
  ext A
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨A, self_mem_orthEquivClass A⟩

/-- The family of orthogonal equivalence classes forms a partition of `Tensor3 m n p`. -/
theorem isPartition_range_orthEquivClass (m n p : ℕ) [NeZero p] :
    Setoid.IsPartition (Set.range (orthEquivClass (m := m) (n := n) (p := p))) := by
  refine ⟨?_, fun A ↦ ?_⟩
  · rintro ⟨A, hA⟩
    have hmem : A ∈ orthEquivClass A := self_mem_orthEquivClass A
    rw [hA] at hmem
    exact hmem
  · refine ⟨orthEquivClass A, ⟨⟨A, rfl⟩, self_mem_orthEquivClass A⟩, ?_⟩
    rintro C ⟨⟨B, rfl⟩, hAB⟩
    exact orthEquivClass_eq_iff.mpr hAB.symm

/-- The Kilmer–Martin fibers `G⁻¹({S})` over `S ∈ sDiagonalSet m n p` cover `Tensor3 m n p`. -/
theorem iUnion_preimage_kilmerMartin_sDiagonalSet {m n p : ℕ} [NeZero p] :
    (⋃ S ∈ sDiagonalSet m n p, kilmerMartin ⁻¹' {S}) = Set.univ := by
  ext A
  simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, mem_sDiagonalSet_iff,
    Set.mem_univ, iff_true]
  exact ⟨kilmerMartin A, isSDiagonal_kilmerMartin A, rfl⟩

/-- The orthogonal equivalence class of the zero tensor is the singleton `{0}`. -/
@[simp]
theorem orthEquivClass_zero {m n p : ℕ} [NeZero p] :
    orthEquivClass (0 : Tensor3 m n p) = {0} := by
  ext B
  simp only [mem_orthEquivClass_iff, Set.mem_singleton_iff]
  refine ⟨?_, by rintro rfl; exact IsOrthEquiv.refl 0⟩
  rintro ⟨U, V, -, -, rfl⟩
  simp

/-- Every tensor in the orthogonal equivalence class of a nonzero tensor is nonzero. -/
theorem ne_zero_of_mem_orthEquivClass {m n p : ℕ} [NeZero p] {A B : Tensor3 m n p}
    (hA : A ≠ 0) (hB : B ∈ orthEquivClass A) :
    B ≠ 0 := by
  rintro rfl
  have h0 : A ∈ orthEquivClass (0 : Tensor3 m n p) := hB.symm
  rw [orthEquivClass_zero, Set.mem_singleton_iff] at h0
  exact hA h0

/-! ### 2. Unique s-diagonal representative and quotient equivalence -/

/-- Two s-diagonal tensors are equal if they are orthogonally equivalent. -/
theorem eq_of_isSDiagonal_of_isOrthEquiv {m n p : ℕ} [NeZero p] {S₁ S₂ : Tensor3 m n p}
    (h₁ : IsSDiagonal S₁) (h₂ : IsSDiagonal S₂) (h : IsOrthEquiv S₁ S₂) :
    S₁ = S₂ := by
  rw [← h₁.kilmerMartin_eq, ← h₂.kilmerMartin_eq]
  exact kilmerMartin_eq_of_isOrthEquiv h

/-- Each orthogonal equivalence class contains a unique s-diagonal tensor, namely
`kilmerMartin A`. -/
theorem existsUnique_isSDiagonal_mem_orthEquivClass {m n p : ℕ} [NeZero p]
    (A : Tensor3 m n p) :
    ∃! S : Tensor3 m n p, S ∈ orthEquivClass A ∧ IsSDiagonal S := by
  refine ⟨kilmerMartin A, ⟨(isOrthEquiv_kilmerMartin A).symm, isSDiagonal_kilmerMartin A⟩, ?_⟩
  rintro S ⟨hSA, hS⟩
  exact eq_of_isSDiagonal_of_isOrthEquiv hS (isSDiagonal_kilmerMartin A)
    (hSA.trans (isOrthEquiv_kilmerMartin A))

/-- Canonical bijection between the orthogonal-equivalence quotient of `Tensor3 m n p` and the set
`sDiagonalSet m n p` of s-diagonal tensors, induced by `kilmerMartin` and quotient inclusion. -/
noncomputable def orthQuotientEquivSDiagonal (m n p : ℕ) [NeZero p] :
    Quotient (orthEquivSetoid m n p) ≃ sDiagonalSet m n p where
  toFun := Quotient.lift (fun A ↦ ⟨kilmerMartin A, isSDiagonal_kilmerMartin A⟩)
    (fun _ _ h ↦ Subtype.ext (kilmerMartin_eq_of_isOrthEquiv h))
  invFun S := Quotient.mk (orthEquivSetoid m n p) S.1
  left_inv q := by
    refine Quotient.inductionOn q fun A ↦ ?_
    exact Quotient.sound (isOrthEquiv_kilmerMartin A).symm
  right_inv S := Subtype.ext S.2.kilmerMartin_eq

@[simp]
theorem orthQuotientEquivSDiagonal_mk {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) :
    orthQuotientEquivSDiagonal m n p (Quotient.mk (orthEquivSetoid m n p) A) =
      ⟨kilmerMartin A, isSDiagonal_kilmerMartin A⟩ := rfl

theorem coe_orthQuotientEquivSDiagonal_mk {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) :
    (orthQuotientEquivSDiagonal m n p (Quotient.mk (orthEquivSetoid m n p) A) :
        Tensor3 m n p) = kilmerMartin A := rfl

@[simp]
theorem orthQuotientEquivSDiagonal_symm_apply {m n p : ℕ} [NeZero p]
    (S : sDiagonalSet m n p) :
    (orthQuotientEquivSDiagonal m n p).symm S = Quotient.mk (orthEquivSetoid m n p) S.1 := rfl

/-! ### 3. Invariance and s-diagonal entry formulas for tubal rank and T-singular values -/

/-- Orthogonally equivalent third-order tensors have the same tensor tubal rank. -/
theorem tubalRank_eq_of_isOrthEquiv {m n p : ℕ} [NeZero p] {A B : Tensor3 m n p}
    (h : IsOrthEquiv A B) :
    tubalRank A = tubalRank B := by
  rw [tubalRank_def, tubalRank_def, kilmerMartin_eq_of_isOrthEquiv h]

/-- Orthogonally equivalent third-order tensors have the same T-singular values. -/
theorem tSingularValue_eq_of_isOrthEquiv {m n p : ℕ} [NeZero p] {A B : Tensor3 m n p}
    (h : IsOrthEquiv A B) :
    tSingularValue A = tSingularValue B := by
  funext i
  rw [tSingularValue_def, tSingularValue_def, kilmerMartin_eq_of_isOrthEquiv h]

/-- The `i`-th T-singular value of `A` equals the Euclidean 2-norm of the `i`-th diagonal tube of
the unique s-diagonal tensor `S` in the orthogonal equivalence class of `A`. -/
theorem tSingularValue_eq_of_mem_orthEquivClass_isSDiagonal {m n p : ℕ} [NeZero p]
    {A S : Tensor3 m n p} (hmem : S ∈ orthEquivClass A) (hS : IsSDiagonal S)
    (i : Fin (min m n)) :
    tSingularValue A i = Real.sqrt (∑ k : Fin p, (diagTube S i k) ^ 2) := by
  have hkm : kilmerMartin A = S := by
    rw [← (kilmerMartin_eq_of_isOrthEquiv hmem), hS.kilmerMartin_eq]
  rw [tSingularValue_def, hkm]

/-- The tensor tubal rank of `A` equals the number of nonzero diagonal tubes of the unique
s-diagonal tensor `S` in the orthogonal equivalence class of `A`. -/
theorem tubalRank_eq_of_mem_orthEquivClass_isSDiagonal {m n p : ℕ} [NeZero p]
    {A S : Tensor3 m n p} (hmem : S ∈ orthEquivClass A) (hS : IsSDiagonal S) :
    tubalRank A =
      (Finset.univ.filter fun i : Fin (min m n) ↦ ∃ k : Fin p, diagTube S i k ≠ 0).card := by
  have hkm : kilmerMartin A = S := by
    rw [← (kilmerMartin_eq_of_isOrthEquiv hmem), hS.kilmerMartin_eq]
  rw [tubalRank_def, hkm]

/-! ### 4. Equicardinality of nonzero classes when `2 ≤ m ∨ 2 ≤ n` and `m = n = 1` counterexample -/

private lemma pos_dims_of_tensor3_ne_zero {m n p : ℕ} {A : Tensor3 m n p} (hA : A ≠ 0) :
    0 < m ∧ 0 < n ∧ 0 < p := by
  have hex : ∃ i j k, A i j k ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hA (funext fun i ↦ funext fun j ↦ funext fun k ↦ hall i j k)
  obtain ⟨i, j, k, -⟩ := hex
  exact ⟨Nat.zero_lt_of_lt i.2, Nat.zero_lt_of_lt j.2, Nat.zero_lt_of_lt k.2⟩

private lemma diagTube_zero_zero_pos_of_isSDiagonal_ne_zero {m n p : ℕ} [NeZero p]
    {S : Tensor3 m n p} (hS : IsSDiagonal S) (hS0 : S ≠ 0) (hm : 0 < m) (hn : 0 < n) :
    0 < diagTube S ⟨0, Nat.lt_min.mpr ⟨hm, hn⟩⟩ 0 := by
  let i0 : Fin (min m n) := ⟨0, Nat.lt_min.mpr ⟨hm, hn⟩⟩
  have hform : diagTube S i0 0 = (p : ℝ)⁻¹ * ∑ l : Fin p, svdDiagEntry S i0 l := by
    conv_lhs => rw [← hS.kilmerMartin_eq]
    exact diagTube_kilmerMartin_zero S i0
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hnonneg : 0 ≤ diagTube S i0 0 := by
    rw [hform]
    exact mul_nonneg (inv_nonneg.mpr hpR.le)
      (Finset.sum_nonneg fun l _ ↦ svdDiagEntry_nonneg S i0 l)
  refine lt_of_le_of_ne hnonneg fun hzero ↦ hS0 ?_
  have hsum0 : ∑ l : Fin p, svdDiagEntry S i0 l = 0 := by
    have hmul : (p : ℝ)⁻¹ * ∑ l : Fin p, svdDiagEntry S i0 l = 0 := hform.symm.trans hzero.symm
    exact (mul_eq_zero.mp hmul).resolve_left (inv_ne_zero hpR.ne')
  have hl0 (l : Fin p) : svdDiagEntry S i0 l = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦ svdDiagEntry_nonneg S i0 r)).mp hsum0 l
      (Finset.mem_univ l)
  have hall0 (i : Fin (min m n)) (l : Fin p) : svdDiagEntry S i l = 0 := by
    have hle : svdDiagEntry S i l ≤ svdDiagEntry S i0 l :=
      svdDiagEntry_antitone S l (Nat.zero_le i.1)
    linarith [svdDiagEntry_nonneg S i l, hl0 l]
  rw [← hS.kilmerMartin_eq, dftSlice_ext_iff]
  intro k
  rw [dftSlice_kilmerMartin, dftSlice_zero]
  ext i j
  simp [svdDiagSlice_apply, hall0]

private noncomputable def cayleyCos (t : ℝ) : ℝ := (1 - t ^ 2) / (1 + t ^ 2)

private noncomputable def cayleySin (t : ℝ) : ℝ := 2 * t / (1 + t ^ 2)

private lemma cayleyCos_sq_add_cayleySin_sq (t : ℝ) :
    cayleyCos t ^ 2 + cayleySin t ^ 2 = 1 := by
  have hpos : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
  dsimp [cayleyCos, cayleySin]
  field_simp [hpos]
  ring

private lemma cayleySin_div_one_add_cayleyCos (t : ℝ) :
    cayleySin t / (1 + cayleyCos t) = t := by
  have hpos : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
  have heq : 1 + cayleyCos t = 2 / (1 + t ^ 2) := by
    dsimp [cayleyCos]
    field_simp [hpos]
    ring
  rw [heq]
  dsimp [cayleySin]
  field_simp [hpos]

private noncomputable def planeRotMatrix (m : ℕ) (t : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then cayleyCos t
    else if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then -cayleySin t
    else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then cayleySin t
    else if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then cayleyCos t
    else if i = j then 1 else 0

private lemma planeRotMatrix_mul_transpose {m : ℕ} (hm : 2 ≤ m) (t : ℝ) :
    planeRotMatrix m t * (planeRotMatrix m t)ᵀ = 1 := by
  let e0 : Fin m := ⟨0, by omega⟩
  let e1 : Fin m := ⟨1, by omega⟩
  have he01 : e0 ≠ e1 := fun h ↦ by simpa [e0, e1] using congrArg Fin.val h
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsplit (F : Fin m → ℝ) :
      ∑ k : Fin m, F k = F e0 + F e1 + ∑ k ∈ (Finset.univ.erase e0).erase e1, F k := by
    have hmem0 : e0 ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ e0
    have hmem1 : e1 ∈ (Finset.univ : Finset (Fin m)).erase e0 :=
      Finset.mem_erase.mpr ⟨he01.symm, Finset.mem_univ e1⟩
    rw [← Finset.add_sum_erase _ F hmem0, ← Finset.add_sum_erase _ F hmem1, add_assoc]
  rw [hsplit]
  have hrest_val (k : Fin m) (hk : k ∈ (Finset.univ.erase e0).erase e1) :
      (k : ℕ) ≠ 0 ∧ (k : ℕ) ≠ 1 := by
    have hk1 : k ≠ e1 := (Finset.mem_erase.mp hk).1
    have hk0 : k ≠ e0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    exact ⟨fun h0 ↦ hk0 (Fin.ext h0), fun h1 ↦ hk1 (Fin.ext h1)⟩
  rcases eq_or_ne (i : ℕ) 0 with hi0 | hi0
  · have hi_eq : i = e0 := Fin.ext hi0
    subst hi_eq
    have hsum0 : ∑ k ∈ (Finset.univ.erase e0).erase e1,
        planeRotMatrix m t e0 k * (planeRotMatrix m t)ᵀ k j = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      obtain ⟨hk0, hk1⟩ := hrest_val k hk
      have hke0 : e0 ≠ k := fun h ↦ hk0 (congrArg Fin.val h).symm
      simp [planeRotMatrix, hk0, hk1, hke0]
    rw [hsum0, add_zero]
    rcases eq_or_ne (j : ℕ) 0 with hj0 | hj0
    · have hj_eq : j = e0 := Fin.ext hj0
      subst hj_eq
      simp only [planeRotMatrix, Matrix.of_apply, Matrix.transpose_apply, e0, e1]
      norm_num
      linarith [cayleyCos_sq_add_cayleySin_sq t]
    · rcases eq_or_ne (j : ℕ) 1 with hj1 | hj1
      · have hj_eq : j = e1 := Fin.ext hj1
        subst hj_eq
        simp only [planeRotMatrix, Matrix.of_apply, Matrix.transpose_apply, he01, ↓reduceIte,
          e0, e1]
        norm_num
        ring
      · have hje0 : e0 ≠ j := fun h ↦ hj0 (congrArg Fin.val h).symm
        have hje1 : j ≠ e0 := hje0.symm
        have hje1' : j ≠ e1 := fun h ↦ hj1 (congrArg Fin.val h)
        simp [planeRotMatrix, hj0, hj1, hje0, hje1, hje1', e0, e1]
  · rcases eq_or_ne (i : ℕ) 1 with hi1 | hi1
    · have hi_eq : i = e1 := Fin.ext hi1
      subst hi_eq
      have hsum0 : ∑ k ∈ (Finset.univ.erase e0).erase e1,
          planeRotMatrix m t e1 k * (planeRotMatrix m t)ᵀ k j = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        obtain ⟨hk0, hk1⟩ := hrest_val k hk
        have hke1 : e1 ≠ k := fun h ↦ hk1 (congrArg Fin.val h).symm
        simp [planeRotMatrix, hk0, hk1, hke1, e1]
      rw [hsum0, add_zero]
      rcases eq_or_ne (j : ℕ) 0 with hj0 | hj0
      · have hj_eq : j = e0 := Fin.ext hj0
        subst hj_eq
        simp only [planeRotMatrix, Matrix.of_apply, Matrix.transpose_apply, he01.symm, ↓reduceIte,
          e0, e1]
        norm_num
        ring
      · rcases eq_or_ne (j : ℕ) 1 with hj1 | hj1
        · have hj_eq : j = e1 := Fin.ext hj1
          subst hj_eq
          simp only [planeRotMatrix, Matrix.of_apply, Matrix.transpose_apply, ↓reduceIte, e0, e1]
          norm_num
          linarith [cayleyCos_sq_add_cayleySin_sq t]
        · have hje1 : e1 ≠ j := fun h ↦ hj1 (congrArg Fin.val h).symm
          have hje0' : j ≠ e0 := fun h ↦ hj0 (congrArg Fin.val h)
          have hje1' : j ≠ e1 := hje1.symm
          simp [planeRotMatrix, hj0, hj1, hje1, hje0', hje1', e0, e1]
    · have hie0 : i ≠ e0 := fun h ↦ hi0 (congrArg Fin.val h)
      have hie1 : i ≠ e1 := fun h ↦ hi1 (congrArg Fin.val h)
      have h0_term : planeRotMatrix m t i e0 = 0 := by
        simp [planeRotMatrix, hi0, hi1, hie0, e0]
      have h1_term : planeRotMatrix m t i e1 = 0 := by
        simp [planeRotMatrix, hi0, hi1, hie1, e1]
      rw [h0_term, h1_term, zero_mul, zero_mul, add_zero, zero_add]
      have himem : i ∈ (Finset.univ.erase e0).erase e1 :=
        Finset.mem_erase.mpr ⟨hie1, Finset.mem_erase.mpr ⟨hie0, Finset.mem_univ i⟩⟩
      rw [Finset.sum_eq_single i]
      · rcases eq_or_ne i j with rfl | hij
        · simp [planeRotMatrix, hi0, hi1]
        · rcases eq_or_ne (j : ℕ) 0 with hj0 | hj0
          · simp [planeRotMatrix, hi0, hi1, hj0, hij, hij.symm]
          · rcases eq_or_ne (j : ℕ) 1 with hj1 | hj1
            · simp [planeRotMatrix, hi0, hi1, hj1, hij, hij.symm]
            · simp [planeRotMatrix, hi0, hi1, hj0, hj1, hij, hij.symm]
      · intro k hk hki
        obtain ⟨hk0, hk1⟩ := hrest_val k hk
        have hik : i ≠ k := hki.symm
        simp [planeRotMatrix, hi0, hi1, hk0, hk1, hik]
      · exact fun h ↦ absurd himem h

private noncomputable def planeRotTensor (m p : ℕ) [NeZero p] (t : ℝ) : Tensor3 m m p :=
  fun i j k ↦ if k = 0 then planeRotMatrix m t i j else 0

private lemma frontalSlice_planeRotTensor_zero (m p : ℕ) [NeZero p] (t : ℝ) :
    frontalSlice (planeRotTensor m p t) 0 = planeRotMatrix m t := by
  ext i j; simp [planeRotTensor]

private lemma frontalSlice_planeRotTensor_ne_zero (m p : ℕ) [NeZero p] (t : ℝ) {k : Fin p}
    (hk : k ≠ 0) :
    frontalSlice (planeRotTensor m p t) k = 0 := by
  ext i j; simp [planeRotTensor, hk]

private lemma isOrthogonalTensor_planeRotTensor {m p : ℕ} [NeZero p] (hm : 2 ≤ m) (t : ℝ) :
    IsOrthogonalTensor (planeRotTensor m p t) := by
  have hMMt : planeRotMatrix m t * (planeRotMatrix m t)ᵀ = 1 := planeRotMatrix_mul_transpose hm t
  have hMtM : (planeRotMatrix m t)ᵀ * planeRotMatrix m t = 1 :=
    mul_eq_one_comm.mpr hMMt
  have h_dft (k : Fin p) : dftSlice (planeRotTensor m p t) k =
      (planeRotMatrix m t).map Complex.ofReal := by
    rw [dftSlice_def, Finset.sum_eq_single 0]
    · simp [frontalSlice_planeRotTensor_zero]
    · intro l _ hl
      simp [frontalSlice_planeRotTensor_ne_zero m p t hl]
    · exact fun h ↦ absurd (Finset.mem_univ (0 : Fin p)) h
  have h_conj : ((planeRotMatrix m t).map Complex.ofReal)ᴴ =
      ((planeRotMatrix m t)ᵀ).map Complex.ofReal := by
    ext i j; simp [Matrix.conjTranspose_apply]
  have h_mul (M N : Matrix (Fin m) (Fin m) ℝ) :
      M.map Complex.ofReal * N.map Complex.ofReal = (M * N).map Complex.ofReal := by
    ext i j; simp [Matrix.mul_apply]
  have h_one : (1 : Matrix (Fin m) (Fin m) ℝ).map Complex.ofReal = 1 := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [isOrthogonalTensor_iff]
  refine ⟨dftSlice_ext_iff.mpr fun k ↦ ?_, dftSlice_ext_iff.mpr fun k ↦ ?_⟩
  · rw [dftSlice_tProd, dftSlice_tTranspose, h_dft, dftSlice_identityTensor, h_conj, h_mul, hMMt,
      h_one]
  · rw [dftSlice_tProd, dftSlice_tTranspose, h_dft, dftSlice_identityTensor, h_conj, h_mul, hMtM,
      h_one]

private lemma continuum_le_mk_orthEquivClass_of_two_le_left {m n p : ℕ} [NeZero p]
    (hm : 2 ≤ m) {A : Tensor3 m n p} (hA : A ≠ 0) :
    Cardinal.continuum ≤ Cardinal.mk (orthEquivClass A) := by
  obtain ⟨_, hn, _⟩ := pos_dims_of_tensor3_ne_zero hA
  let S : Tensor3 m n p := kilmerMartin A
  have hS_diag : IsSDiagonal S := isSDiagonal_kilmerMartin A
  have hSA : IsOrthEquiv S A := (isOrthEquiv_kilmerMartin A).symm
  have hS0 : S ≠ 0 := ne_zero_of_mem_orthEquivClass hA hSA
  let i0 : Fin (min m n) := ⟨0, Nat.lt_min.mpr ⟨by omega, hn⟩⟩
  have hd0 : diagTube S i0 0 ≠ 0 :=
    (diagTube_zero_zero_pos_of_isSDiagonal_ne_zero hS_diag hS0 (by omega) hn).ne'
  let f : ℝ → orthEquivClass A := fun t ↦
    ⟨tProd (planeRotTensor m p t) S,
      (IsOrthEquiv.trans
        ⟨planeRotTensor m p t, identityTensor n p, isOrthogonalTensor_planeRotTensor hm t,
          isOrthogonalTensor_identityTensor n p, by simp⟩
        hSA)⟩
  have hf_slice (t : ℝ) :
      frontalSlice (f t).1 0 = planeRotMatrix m t * frontalSlice S 0 := by
    rw [frontalSlice_tProd, Finset.sum_eq_single 0]
    · simp [frontalSlice_planeRotTensor_zero]
    · intro l _ hl
      have hkl : (0 : Fin p) - l ≠ 0 := sub_ne_zero.mpr hl.symm
      rw [frontalSlice_planeRotTensor_ne_zero m p t hkl, Matrix.zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ (0 : Fin p)) h
  let r0 : Fin m := ⟨0, by omega⟩
  let r1 : Fin m := ⟨1, by omega⟩
  let c0 : Fin n := ⟨0, hn⟩
  have heval0 (t : ℝ) : (f t).1 r0 c0 0 = cayleyCos t * diagTube S i0 0 := by
    have h := congrFun (congrFun (hf_slice t) r0) c0
    rw [frontalSlice_apply, hS_diag.isFDiagonal.frontalSlice_eq_rectDiagMatrix 0,
      Matrix.mul_apply, Finset.sum_eq_single r0] at h
    · simpa [planeRotMatrix, Matrix.rectDiagMatrix_apply, r0, c0, i0] using h
    · intro b _ hb
      have hb0 : (b : ℕ) ≠ 0 := fun hval ↦ hb (Fin.ext hval)
      simp [Matrix.rectDiagMatrix_apply, hb0, c0]
    · exact fun h ↦ absurd (Finset.mem_univ r0) h
  have heval1 (t : ℝ) : (f t).1 r1 c0 0 = cayleySin t * diagTube S i0 0 := by
    have h := congrFun (congrFun (hf_slice t) r1) c0
    rw [frontalSlice_apply, hS_diag.isFDiagonal.frontalSlice_eq_rectDiagMatrix 0,
      Matrix.mul_apply, Finset.sum_eq_single r0] at h
    · simpa [planeRotMatrix, Matrix.rectDiagMatrix_apply, r0, r1, c0, i0] using h
    · intro b _ hb
      have hb0 : (b : ℕ) ≠ 0 := fun hval ↦ hb (Fin.ext hval)
      simp [Matrix.rectDiagMatrix_apply, hb0, c0]
    · exact fun h ↦ absurd (Finset.mem_univ r0) h
  have h_inj : Function.Injective f := by
    intro t₁ t₂ hft
    have hval := Subtype.ext_iff.mp hft
    have h0 := congrFun (congrFun (congrFun hval r0) c0) 0
    have h1 := congrFun (congrFun (congrFun hval r1) c0) 0
    rw [heval0, heval0] at h0
    rw [heval1, heval1] at h1
    have hcos : cayleyCos t₁ = cayleyCos t₂ := mul_right_cancel₀ hd0 h0
    have hsin : cayleySin t₁ = cayleySin t₂ := mul_right_cancel₀ hd0 h1
    rw [← cayleySin_div_one_add_cayleyCos t₁, ← cayleySin_div_one_add_cayleyCos t₂, hcos, hsin]
  rw [← Cardinal.mk_real]
  exact Cardinal.mk_le_of_injective h_inj

private lemma isOrthEquiv_tTranspose {m n p : ℕ} [NeZero p] {A B : Tensor3 m n p}
    (h : IsOrthEquiv A B) :
    IsOrthEquiv (tTranspose A) (tTranspose B) := by
  obtain ⟨U, V, hU, hV, rfl⟩ := h
  refine ⟨V, U, hV, hU, ?_⟩
  rw [tTranspose_tProd, tTranspose_tProd, tTranspose_tTranspose, tProd_assoc]

private def orthEquivClassTransposeEquiv {m n p : ℕ} [NeZero p] (A : Tensor3 m n p) :
    orthEquivClass A ≃ orthEquivClass (tTranspose A) where
  toFun B := ⟨tTranspose B.1, isOrthEquiv_tTranspose B.2⟩
  invFun C := ⟨tTranspose C.1, by
    rw [mem_orthEquivClass_iff]
    simpa only [tTranspose_tTranspose] using isOrthEquiv_tTranspose C.2⟩
  left_inv B := Subtype.ext (tTranspose_tTranspose B.1)
  right_inv C := Subtype.ext (tTranspose_tTranspose C.1)

private lemma mk_tensor3_le_continuum (m n p : ℕ) :
    Cardinal.mk (Tensor3 m n p) ≤ Cardinal.continuum := by
  let e : Tensor3 m n p ≃ (Fin m × Fin n × Fin p → ℝ) :=
    { toFun := fun A x ↦ A x.1 x.2.1 x.2.2
      invFun := fun f i j k ↦ f (i, j, k)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Cardinal.mk_congr e, ← Cardinal.power_def, Cardinal.mk_real, Cardinal.mk_fintype]
  exact Cardinal.power_nat_le Cardinal.aleph0_le_continuum

private lemma mk_orthEquivClass_eq_continuum_of_ne_zero {m n p : ℕ} [NeZero p]
    (hmnp : 2 ≤ m ∨ 2 ≤ n) {A : Tensor3 m n p} (hA : A ≠ 0) :
    Cardinal.mk (orthEquivClass A) = Cardinal.continuum := by
  apply le_antisymm
  · exact (Cardinal.mk_set_le (orthEquivClass A)).trans (mk_tensor3_le_continuum m n p)
  · rcases hmnp with hm2 | hn2
    · exact continuum_le_mk_orthEquivClass_of_two_le_left hm2 hA
    · have hAt : tTranspose A ≠ 0 := fun h0 ↦ hA (by rw [← tTranspose_tTranspose A, h0,
        tTranspose_zero])
      rw [Cardinal.mk_congr (orthEquivClassTransposeEquiv A)]
      exact continuum_le_mk_orthEquivClass_of_two_le_left hn2 hAt

/-- Whenever `2 ≤ m ∨ 2 ≤ n`, any two nonzero orthogonal equivalence classes in `Tensor3 m n p`
have the same cardinality (are in bijection). -/
theorem nonempty_equiv_orthEquivClass_of_ne_zero {m n p : ℕ} [NeZero p]
    (hmnp : 2 ≤ m ∨ 2 ≤ n) {A₁ A₂ : Tensor3 m n p} (hA₁ : A₁ ≠ 0) (hA₂ : A₂ ≠ 0) :
    Nonempty (orthEquivClass A₁ ≃ orthEquivClass A₂) := by
  rw [← Cardinal.eq, mk_orthEquivClass_eq_continuum_of_ne_zero hmnp hA₁,
    mk_orthEquivClass_eq_continuum_of_ne_zero hmnp hA₂]

/-- The constant `1 × 1 × p` tensor with every entry equal to `p⁻¹`. -/
noncomputable def constSDiagonal11 (p : ℕ) : Tensor3 1 1 p :=
  fun _ _ _ ↦ (p : ℝ)⁻¹

theorem constSDiagonal11_def (p : ℕ) :
    constSDiagonal11 p = fun _ _ _ ↦ (p : ℝ)⁻¹ := rfl

@[simp, grind =]
theorem constSDiagonal11_apply (p : ℕ) (i j : Fin 1) (k : Fin p) :
    constSDiagonal11 p i j k = (p : ℝ)⁻¹ := rfl

private lemma dftSlice_constSDiagonal11 {p : ℕ} [NeZero p] (k : Fin p) :
    dftSlice (constSDiagonal11 p) k = if k = 0 then 1 else 0 := by
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hsum : (∑ l : Fin p, omegaRoot p ^ ((l : ℕ) * (k : ℕ)) * (constSDiagonal11 p 0 0 l : ℂ)) =
      (p : ℂ)⁻¹ * ∑ l : Fin p,
        omegaRoot p ^ ((k : ℕ) * (l : ℕ)) * star (omegaRoot p) ^ (((0 : Fin p) : ℕ) * (l : ℕ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [mul_comm]
  have hval : dftSlice (constSDiagonal11 p) k 0 0 = if k = 0 then 1 else 0 := by
    rw [dftSlice_apply, hsum, sum_omegaRoot_mul_star k 0]
    split_ifs with hk0
    · simp [hpC]
    · simp
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, hval]
  split_ifs <;> rfl

/-- For every `p ≠ 0`, `constSDiagonal11 p` is an s-diagonal tensor in `Tensor3 1 1 p`. -/
theorem isSDiagonal_constSDiagonal11 {p : ℕ} [NeZero p] :
    IsSDiagonal (constSDiagonal11 p) := by
  rw [isSDiagonal_iff_kilmerMartin_eq, dftSlice_ext_iff]
  intro k
  rw [dftSlice_kilmerMartin, dftSlice_constSDiagonal11]
  by_cases hk0 : k = 0
  · subst hk0
    have hSVD1 : Matrix.IsUnitaryFullSVD (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 (fun _ ↦ 1) 1 := by
      refine (Matrix.isUnitaryFullSVD_def _ _ _ _).mpr ⟨fun _ ↦ zero_le_one, antitone_const, ?_⟩
      ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp
    have hσ1 := Matrix.singularValues_eq_of_isUnitaryFullSVD hSVD1
    have hentry (r : Fin (min 1 1)) : svdDiagEntry (constSDiagonal11 p) r 0 = 1 := by
      rw [svdDiagEntry_def, dftSlice_constSDiagonal11, ite_eq_left rfl, ← hσ1 r]
    simp only [↓reduceIte]
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [svdDiagSlice_apply, hentry]
  · simp only [hk0, ↓reduceIte]
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [svdDiagSlice_apply, svdDiagEntry_def, dftSlice_constSDiagonal11, hk0]

/-- For every `p ≠ 0`, `constSDiagonal11 p` is nonzero. -/
theorem constSDiagonal11_ne_zero {p : ℕ} [NeZero p] :
    constSDiagonal11 p ≠ 0 := by
  intro h
  have h000 := congrFun (congrFun (congrFun h 0) 0) 0
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  simp [hpR] at h000

private lemma dftSlice_zero_one_one_of_isOrthogonalTensor {p : ℕ} [NeZero p]
    {U : Tensor3 1 1 p} (hU : IsOrthogonalTensor U) :
    dftSlice U 0 0 0 = 1 ∨ dftSlice U 0 0 0 = -1 := by
  let x : ℝ := ∑ l : Fin p, U 0 0 l
  have hx : dftSlice U 0 0 0 = (x : ℂ) := by
    rw [dftSlice_apply]
    simp [x]
  have hunit := Matrix.mem_unitaryGroup_iff.mp
    (dftSlice_mem_unitaryGroup_of_isOrthogonalTensor hU 0)
  have h00 := congrFun (congrFun hunit 0) 0
  rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_one,
    Matrix.conjTranspose_apply, Matrix.one_apply_eq, hx,
    RCLike.star_def, Complex.conj_ofReal] at h00
  have hx2 : x ^ 2 = 1 := by
    apply Complex.ofReal_injective
    simpa [sq] using h00
  rcases sq_eq_one_iff.mp hx2 with hx1 | hx1
  · left; rw [hx, hx1]; simp
  · right; rw [hx, hx1]; simp

private lemma isOrthogonalTensor_neg {m p : ℕ} [NeZero p] {U : Tensor3 m m p}
    (hU : IsOrthogonalTensor U) :
    IsOrthogonalTensor (-U) := by
  rw [isOrthogonalTensor_iff] at hU ⊢
  rw [tTranspose_neg, tProd_neg, neg_tProd, neg_neg, neg_tProd, tProd_neg, neg_neg]
  exact hU

/-- For `p ≠ 0`, the orthogonal equivalence class of `constSDiagonal11 p` consists of the two
elements `constSDiagonal11 p` and `-constSDiagonal11 p`. -/
theorem orthEquivClass_constSDiagonal11_eq_pair {p : ℕ} [NeZero p] :
    orthEquivClass (constSDiagonal11 p) = {constSDiagonal11 p, -constSDiagonal11 p} := by
  ext B
  simp only [mem_orthEquivClass_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨U, V, hU, hV, rfl⟩
    let u0 := dftSlice U 0 0 0
    let v0 := dftSlice V 0 0 0
    have hu0 : u0 = 1 ∨ u0 = -1 := dftSlice_zero_one_one_of_isOrthogonalTensor hU
    have hv0 : v0 = 1 ∨ v0 = -1 := dftSlice_zero_one_one_of_isOrthogonalTensor hV
    have hprod : u0 * star v0 = 1 ∨ u0 * star v0 = -1 := by
      rcases hu0 with hu | hu <;> rcases hv0 with hv | hv <;> simp [hu, hv]
    rcases hprod with hpos | hneg
    · left
      rw [dftSlice_ext_iff]
      intro k
      rw [dftSlice_tProd, dftSlice_tProd, dftSlice_tTranspose, dftSlice_constSDiagonal11]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [↓reduceIte, Matrix.mul_one]
        ext i j
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.mul_apply, Fin.sum_univ_one,
          Matrix.conjTranspose_apply, Matrix.one_apply_eq]
        exact hpos
      · simp [hk0]
    · right
      rw [dftSlice_ext_iff]
      intro k
      have hneg_dft : dftSlice (-constSDiagonal11 p) k = -dftSlice (constSDiagonal11 p) k := by
        simpa using dftSlice_smul (-1 : ℝ) (constSDiagonal11 p) k
      rw [dftSlice_tProd, dftSlice_tProd, dftSlice_tTranspose, hneg_dft, dftSlice_constSDiagonal11]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [↓reduceIte, Matrix.mul_one]
        ext i j
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.mul_apply, Fin.sum_univ_one,
          Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.one_apply_eq]
        exact hneg
      · simp [hk0]
  · rintro (rfl | rfl)
    · exact IsOrthEquiv.refl _
    · have hnegI : IsOrthogonalTensor (-identityTensor 1 p) :=
        isOrthogonalTensor_neg (isOrthogonalTensor_identityTensor 1 p)
      refine ⟨-identityTensor 1 p, identityTensor 1 p, hnegI,
        isOrthogonalTensor_identityTensor 1 p, ?_⟩
      simp [neg_tProd]

private lemma mem_orthEquivClass_identityTensor_of_isOrthogonalTensor {n p : ℕ} [NeZero p]
    {U : Tensor3 n n p} (hU : IsOrthogonalTensor U) :
    U ∈ orthEquivClass (identityTensor n p) :=
  ⟨U, identityTensor n p, hU, isOrthogonalTensor_identityTensor n p, by simp⟩

private def unitSliceTensor11 (p : ℕ) (s : Fin p) : Tensor3 1 1 p :=
  fun _ _ k ↦ if k = s then 1 else 0

private lemma isOrthogonalTensor_unitSliceTensor11 {p : ℕ} [NeZero p] (s : Fin p) :
    IsOrthogonalTensor (unitSliceTensor11 p s) := by
  have h_dft (k : Fin p) :
      dftSlice (unitSliceTensor11 p s) k =
        Matrix.of fun _ _ ↦ omegaRoot p ^ ((s : ℕ) * (k : ℕ)) := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, dftSlice_apply, Finset.sum_eq_single s]
    · simp [unitSliceTensor11]
    · intro l _ hl; simp [unitSliceTensor11, hl]
    · exact fun h ↦ absurd (Finset.mem_univ s) h
  have h_prod (k : Fin p) :
      omegaRoot p ^ ((s : ℕ) * (k : ℕ)) * star (omegaRoot p ^ ((s : ℕ) * (k : ℕ))) = 1 := by
    rw [star_pow, star_omegaRoot, inv_pow,
      mul_inv_cancel₀ (pow_ne_zero _ (omegaRoot_ne_zero p))]
  rw [isOrthogonalTensor_iff]
  refine ⟨dftSlice_ext_iff.mpr fun k ↦ ?_, dftSlice_ext_iff.mpr fun k ↦ ?_⟩
  · rw [dftSlice_tProd, dftSlice_tTranspose, h_dft, dftSlice_identityTensor]
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.mul_apply, Fin.sum_univ_one,
      Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply_eq]
    exact h_prod k
  · rw [dftSlice_tProd, dftSlice_tTranspose, h_dft, dftSlice_identityTensor]
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.mul_apply, Fin.sum_univ_one,
      Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply_eq, mul_comm]
    exact h_prod k

/-- When `m = n = 1` and `2 ≤ p`, the nonzero orthogonal equivalence classes of `identityTensor 1 p`
and `constSDiagonal11 p` do not have the same cardinality. -/
theorem not_nonempty_equiv_orthEquivClass_one_one {p : ℕ} [NeZero p] (hp : 2 ≤ p) :
    ¬ Nonempty (orthEquivClass (identityTensor 1 p) ≃ orthEquivClass (constSDiagonal11 p)) := by
  rintro ⟨e⟩
  let k0 : Fin p := ⟨0, by omega⟩
  let k1 : Fin p := ⟨1, by omega⟩
  have hk01 : k0 ≠ k1 := fun h ↦ by simpa [k0, k1] using congrArg Fin.val h
  let u0 : Tensor3 1 1 p := unitSliceTensor11 p k0
  let u1 : Tensor3 1 1 p := -unitSliceTensor11 p k0
  let u2 : Tensor3 1 1 p := unitSliceTensor11 p k1
  let u3 : Tensor3 1 1 p := -unitSliceTensor11 p k1
  have hu0 : u0 ∈ orthEquivClass (identityTensor 1 p) :=
    mem_orthEquivClass_identityTensor_of_isOrthogonalTensor
      (isOrthogonalTensor_unitSliceTensor11 k0)
  have hu1 : u1 ∈ orthEquivClass (identityTensor 1 p) :=
    mem_orthEquivClass_identityTensor_of_isOrthogonalTensor
      (isOrthogonalTensor_neg (isOrthogonalTensor_unitSliceTensor11 k0))
  have hu2 : u2 ∈ orthEquivClass (identityTensor 1 p) :=
    mem_orthEquivClass_identityTensor_of_isOrthogonalTensor
      (isOrthogonalTensor_unitSliceTensor11 k1)
  have hu3 : u3 ∈ orthEquivClass (identityTensor 1 p) :=
    mem_orthEquivClass_identityTensor_of_isOrthogonalTensor
      (isOrthogonalTensor_neg (isOrthogonalTensor_unitSliceTensor11 k1))
  let g : Bool × Bool → orthEquivClass (identityTensor 1 p)
    | (false, false) => ⟨u0, hu0⟩
    | (false, true) => ⟨u1, hu1⟩
    | (true, false) => ⟨u2, hu2⟩
    | (true, true) => ⟨u3, hu3⟩
  have hg_inj : Function.Injective g := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ hab
    have hval := Subtype.ext_iff.mp hab
    have hv0 := congrFun (congrFun (congrFun hval 0) 0) k0
    have hv1 := congrFun (congrFun (congrFun hval 0) 0) k1
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂
    all_goals first
      | rfl
      | (solve |
          exfalso; simp [g, u0, u1, u2, u3, unitSliceTensor11, hk01, hk01.symm] at hv0 hv1)
      | (exfalso; simp [g, u0, u1, u2, u3, unitSliceTensor11, hk01, hk01.symm] at hv0 hv1;
          linarith)
  classical
  have hfin_pair : (orthEquivClass (constSDiagonal11 p)).Finite := by
    rw [orthEquivClass_constSDiagonal11_eq_pair]
    exact (Set.finite_singleton _).insert _
  have : Finite (orthEquivClass (constSDiagonal11 p)) := hfin_pair.to_subtype
  have hcard_pair : Nat.card (orthEquivClass (constSDiagonal11 p)) ≤ 2 := by
    let s : Finset (Tensor3 1 1 p) :=
      insert (constSDiagonal11 p) { -constSDiagonal11 p }
    have hsub : ∀ x : Tensor3 1 1 p, x ∈ s ↔ x ∈ orthEquivClass (constSDiagonal11 p) := by
      intro x
      rw [orthEquivClass_constSDiagonal11_eq_pair]
      simp [s]
    have hcard_eq : Nat.card (orthEquivClass (constSDiagonal11 p)) = s.card :=
      Nat.subtype_card s hsub
    exact hcard_eq.le.trans ((Finset.card_insert_le _ _).trans (by simp))
  have hcard_four : 4 ≤ Nat.card (orthEquivClass (constSDiagonal11 p)) := by
    have hle := Nat.card_le_card_of_injective (e ∘ g) (e.injective.comp hg_inj)
    have hbool : Nat.card (Bool × Bool) = 4 := by simp
    rwa [hbool] at hle
  omega

/-- Concrete `1 × 1 × 2` counterexample showing that `identityTensor 1 2` and `constSDiagonal11 2`
are nonzero s-diagonal tensors whose orthogonal equivalence classes are not in bijection. -/
theorem orthEquivClass_counterexample_112 :
    IsSDiagonal (identityTensor 1 2) ∧
      IsSDiagonal (constSDiagonal11 2) ∧
      identityTensor 1 2 ≠ 0 ∧
      constSDiagonal11 2 ≠ 0 ∧
      ¬ Nonempty (orthEquivClass (identityTensor 1 2) ≃ orthEquivClass (constSDiagonal11 2)) := by
  refine ⟨isSDiagonal_identityTensor, isSDiagonal_constSDiagonal11, ?_, constSDiagonal11_ne_zero,
    not_nonempty_equiv_orthEquivClass_one_one (by decide)⟩
  intro h0
  have h000 := congrFun (congrFun (congrFun h0 0) 0) 0
  simp at h000

/-- Refutation of the unrestricted equicardinality claim across all `m, n ≥ 1` and `p ≥ 2`:
nonzero orthogonal equivalence classes in `Tensor3 m n p` need not be in bijection when
`m = n = 1`. -/
theorem not_forall_nonempty_equiv_orthEquivClass :
    ¬ ∀ (m n p : ℕ) [NeZero p], 0 < m → 0 < n → 2 ≤ p →
      ∀ A₁ A₂ : Tensor3 m n p, A₁ ≠ 0 → A₂ ≠ 0 →
        Nonempty (orthEquivClass A₁ ≃ orthEquivClass A₂) := by
  intro hall
  exact not_nonempty_equiv_orthEquivClass_one_one (p := 2) le_rfl
    (hall 1 1 2 Nat.zero_lt_one Nat.zero_lt_one le_rfl
      (identityTensor 1 2) (constSDiagonal11 2)
      orthEquivClass_counterexample_112.2.2.1 constSDiagonal11_ne_zero)

/-- Non-vacuity witness for the standing hypotheses `0 < m`, `0 < n`, and `2 ≤ p`: there exists a
nonzero s-diagonal tensor `S : Tensor3 m n p` with nonempty orthogonal equivalence class and an
ST-SVD factorization. -/
theorem standing_hypotheses_nonvacuous (m n p : ℕ) [NeZero p]
    (hm : 0 < m) (hn : 0 < n) (hp : 2 ≤ p) :
    ∃ S : Tensor3 m n p, IsSDiagonal S ∧ S ≠ 0 ∧ (orthEquivClass S).Nonempty ∧ HasSTSVD S := by
  let A : Tensor3 m n p := fun i j k ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 0 ∧ (k : ℕ) = 0 then 1 else 0
  let S : Tensor3 m n p := kilmerMartin A
  refine ⟨S, isSDiagonal_kilmerMartin A, ?_, ⟨S, self_mem_orthEquivClass S⟩, exists_isSTSVD S⟩
  intro hS0
  let i0 : Fin (min m n) := ⟨0, Nat.lt_min.mpr ⟨hm, hn⟩⟩
  let k0 : Fin p := ⟨0, by omega⟩
  have hS_eq : kilmerMartin A = 0 := hS0
  have hσ0 : tSingularValue A i0 = 0 := by
    rw [tSingularValue_def, hS_eq]
    simp
  have hbound := sum_pair_sq_le_sum_tSingularValue_sq A (s := 1)
    (Nat.le_min.mpr ⟨hm, hn⟩) (idx := fun _ ↦ (⟨0, hm⟩, ⟨0, hn⟩))
    (fun a b _ ↦ Subsingleton.elim a b)
  rw [Fin.sum_univ_one, Fin.sum_univ_one] at hbound
  have hrhs : (tSingularValue A (Fin.castLE (Nat.le_min.mpr ⟨hm, hn⟩) 0)) ^ 2 = 0 := by
    change (tSingularValue A i0) ^ 2 = 0
    rw [hσ0, sq, zero_mul]
  have hlhs : ∑ k : Fin p, (A ⟨0, hm⟩ ⟨0, hn⟩ k) ^ 2 = 1 := by
    rw [Finset.sum_eq_single k0]
    · simp [A, k0]
    · intro k _ hk
      have hk0 : k ≠ 0 := hk
      simp [A, hk0]
    · exact fun h ↦ absurd (Finset.mem_univ k0) h
  linarith

/-- Under the standing positivity assumptions `0 < m`, `0 < n`, and `2 ≤ p`, every pair of nonzero
orthogonal equivalence classes in `Tensor3 m n p` are in bijection if and only if
`2 ≤ m ∨ 2 ≤ n`. -/
theorem forall_nonempty_equiv_orthEquivClass_iff {m n p : ℕ} [NeZero p]
    (hm : 0 < m) (hn : 0 < n) (hp : 2 ≤ p) :
    (∀ A₁ A₂ : Tensor3 m n p, A₁ ≠ 0 → A₂ ≠ 0 →
        Nonempty (orthEquivClass A₁ ≃ orthEquivClass A₂)) ↔
      2 ≤ m ∨ 2 ≤ n := by
  refine ⟨fun hall ↦ ?_, fun hmnp _ _ hA₁ hA₂ ↦
    nonempty_equiv_orthEquivClass_of_ne_zero hmnp hA₁ hA₂⟩
  by_contra hnot
  have hm1 : m = 1 := by omega
  have hn1 : n = 1 := by omega
  subst hm1 hn1
  have hI0 : identityTensor 1 p ≠ 0 := by
    intro h0
    have h000 := congrFun (congrFun (congrFun h0 0) 0) 0
    simp at h000
  exact not_nonempty_equiv_orthEquivClass_one_one hp
    (hall (identityTensor 1 p) (constSDiagonal11 p) hI0 constSDiagonal11_ne_zero)

end Papers.arxiv_2104_05329
