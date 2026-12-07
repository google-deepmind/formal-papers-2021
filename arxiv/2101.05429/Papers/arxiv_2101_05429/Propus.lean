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

public import Papers.arxiv_2101_05429.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Propus Difference Families, Propus Arrays, and Half-Range Compression

This module formalizes the propus construction and structural reductions from Sections 1, 2, and 4
of Dragomir Ž. Đoković, *"Some new symmetric Hadamard matrices"* (`arXiv:2101.05429v2`):

- `IsPropusParamSet`, `IsNormalizedPropusParamSet`, `IsExceptionalPPS`: propus parameter sets
  (PPSs), normalized PPSs (`k₂ = k₃`, `k₁ ≥ k₄`, `kᵢ ≤ v / 2`), and exceptional PPSs (all `kᵢ`
  equal).
- `IsPropusDiffFamily`, `IsCanonicalPropusDiffFamily`, `propusArray`: propus difference families
  (PDFs) and the `4 × 4` block propus array `PA`, proving that `PA` yields a symmetric Hadamard
  matrix of order `4v` for both `(s**)` and `(**s)` symmetry types.
- `BlockSymmetryType`, `HasSymmetrySymbol`, `IsUnitSubgroupSet`, `orbitUnion`: symmetry symbols
  `(abc)` and multiplier subgroup orbit expansions `H Y` in `ZMod v`.
- `halfRange`, `halfCompression`, `reconstructSkew`, `reconstructSymm`: half-range compression
  `X' = X ∩ {1, …, (v - 1)/2}` for odd `v` and unique reconstruction of skew and symmetric
  blocks.
- `PropusExistenceConjecture`, `PropusExistenceConjectureAt`: Conjecture 1 on existence of `(s**)`
  and `(**s)` PDFs for every normalized non-exceptional PPS, plus a fast array-histogram decision
  procedure for verifying GSDFs over `ZMod v`.
-/

namespace Papers.arxiv_2101_05429

open Finset Matrix

@[expose] public section

section PropusParams

/-- A *propus parameter set* (PPS) is a Goethals–Seidel parameter set `(v; k₁, k₂, k₃, k₄; λ)`
having `kᵢ = kⱼ` for some `i ≠ j` (Section 1). -/
def IsPropusParamSet (v : ℕ) (k : Fin 4 → ℕ) (lam : ℕ) : Prop :=
  IsGoethalsSeidelParamSet v k lam ∧ ∃ i j : Fin 4, i ≠ j ∧ k i = k j

/-- A *normalized* propus parameter set (Section 1 & Section 4 convention) satisfies `k₂ = k₃`,
`k₁ ≥ k₄` (in 0-based indexing: `k 1 = k 2` and `k 3 ≤ k 0`), and `kᵢ ≤ v / 2`. -/
def IsNormalizedPropusParamSet (v : ℕ) (k : Fin 4 → ℕ) (lam : ℕ) : Prop :=
  IsGoethalsSeidelParamSet v k lam ∧ k 1 = k 2 ∧ k 3 ≤ k 0 ∧ ∀ i : Fin 4, k i ≤ v / 2

/-- A PPS is *exceptional* if all four block sizes `kᵢ` are equal (Section 4). -/
def IsExceptionalPPS (v : ℕ) (k : Fin 4 → ℕ) (lam : ℕ) : Prop :=
  IsPropusParamSet v k lam ∧ ∀ i j : Fin 4, k i = k j

/-- Every normalized PPS is a PPS. -/
theorem IsNormalizedPropusParamSet.isPropusParamSet {v : ℕ} {k : Fin 4 → ℕ} {lam : ℕ}
    (h : IsNormalizedPropusParamSet v k lam) : IsPropusParamSet v k lam :=
  ⟨h.1, ⟨1, 2, by decide, h.2.1⟩⟩

/-- Section 1 example: both `(5; 1, 2, 2, 1; 1)` and `(5; 2, 1, 1, 2; 1)` are normalized PPSs. -/
theorem example_normalizedPPS_five :
    IsNormalizedPropusParamSet 5 ![1, 2, 2, 1] 1 ∧
      IsNormalizedPropusParamSet 5 ![2, 1, 1, 2] 1 := by
  refine ⟨⟨⟨by decide, by decide⟩, rfl, by decide, fun i ↦ by fin_cases i <;> decide⟩,
    ⟨⟨by decide, by decide⟩, rfl, by decide, fun i ↦ by fin_cases i <;> decide⟩⟩

end PropusParams

section PropusArray

/-- Swap the outer coordinates `0` and `3` of a 4-tuple (corresponding to `X₁ ↔ X₄` in 1-based
indexing). -/
def swap03 {α : Type*} (f : Fin 4 → α) : Fin 4 → α :=
  ![f 3, f 1, f 2, f 0]

@[simp] lemma swap03_zero {α : Type*} (f : Fin 4 → α) : swap03 f 0 = f 3 := rfl
@[simp] lemma swap03_one {α : Type*} (f : Fin 4 → α) : swap03 f 1 = f 1 := rfl
@[simp] lemma swap03_two {α : Type*} (f : Fin 4 → α) : swap03 f 2 = f 2 := rfl
@[simp] lemma swap03_three {α : Type*} (f : Fin 4 → α) : swap03 f 3 = f 0 := rfl

/-- Swapping `X 0` and `X 3` preserves Goethals–Seidel difference families (with swapped `k 0` and
`k 3`). -/
theorem IsGoethalsSeidelDiffFamily.swap03
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {v : ℕ} {k : Fin 4 → ℕ} {lam : ℕ} {X : Fin 4 → Finset G}
    (hX : IsGoethalsSeidelDiffFamily v k lam X) :
    IsGoethalsSeidelDiffFamily v (Papers.arxiv_2101_05429.swap03 k) lam
      (Papers.arxiv_2101_05429.swap03 X) := by
  refine ⟨⟨hX.1.1, ?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i <;> simp [Papers.arxiv_2101_05429.swap03, hX.1.2.1]
  · intro d hd
    have h0 := hX.1.2.2 d hd
    simp [Fin.sum_univ_four, Papers.arxiv_2101_05429.swap03] at h0 ⊢
    omega
  · have hsum := hX.2
    simp [Fin.sum_univ_four, Papers.arxiv_2101_05429.swap03] at hsum ⊢
    omega

/-- A *propus difference family* (PDF) is a Goethals–Seidel difference family having `Xᵢ = Xⱼ` for
some `i ≠ j` and one of the other two blocks symmetric (Section 1). -/
def IsPropusDiffFamily {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (v : ℕ) (k : Fin 4 → ℕ) (lam : ℕ) (X : Fin 4 → Finset G) : Prop :=
  IsGoethalsSeidelDiffFamily v k lam X ∧
    ∃ i j r : Fin 4, i ≠ j ∧ r ≠ i ∧ r ≠ j ∧ X i = X j ∧ (X r).IsNegClosed

/-- A *canonical* propus difference family has `X₂ = X₃` and `X₁` symmetric (`X 1 = X 2` and
`(X 0).IsNegClosed` in 0-based indexing), ready to plug into the propus array `PA` (Section 1). -/
def IsCanonicalPropusDiffFamily {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (v : ℕ) (k : Fin 4 → ℕ) (lam : ℕ) (X : Fin 4 → Finset G) : Prop :=
  IsGoethalsSeidelDiffFamily v k lam X ∧ X 1 = X 2 ∧ (X 0).IsNegClosed

/-- Every canonical PDF is a PDF. -/
theorem IsCanonicalPropusDiffFamily.isPropusDiffFamily
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {v : ℕ} {k : Fin 4 → ℕ} {lam : ℕ} {X : Fin 4 → Finset G}
    (hX : IsCanonicalPropusDiffFamily v k lam X) :
    IsPropusDiffFamily v k lam X :=
  ⟨hX.1, ⟨1, 2, 0, by decide, by decide, by decide, hX.2.1, hX.2.2⟩⟩

/-- Block `(p, q)` of the propus array `PA` (Section 1). -/
def paBlock {G R : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Ring R]
    (A : Fin 4 → Matrix G G R) (p q : Fin 4) : Matrix G G R :=
  let rev := revIdentityMatrix G R
  match p, q with
  | 0, 0 => -A 0
  | 0, 1 => A 1 * rev
  | 0, 2 => A 2 * rev
  | 0, 3 => A 3 * rev
  | 1, 0 => A 2 * rev
  | 1, 1 => rev * A 3
  | 1, 2 => A 0
  | 1, 3 => -(rev * A 1)
  | 2, 0 => A 1 * rev
  | 2, 1 => A 0
  | 2, 2 => -(rev * A 3)
  | 2, 3 => rev * A 2
  | 3, 0 => A 3 * rev
  | 3, 1 => -(rev * A 2)
  | 3, 2 => rev * A 1
  | 3, 3 => A 0

/-- The *propus array* `PA` of four `G × G` block matrices `A 0, A 1, A 2, A 3` (Section 1). -/
def propusArray {G R : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Ring R]
    (A : Fin 4 → Matrix G G R) : Matrix (Fin 4 × G) (Fin 4 × G) R :=
  Matrix.of fun ⟨p, x⟩ ⟨q, y⟩ ↦ paBlock A p q x y

/-- Row-index transposition swapping row blocks `1` and `2`, relating `PA` to `GSA`. -/
def paRowPerm : Fin 4 → Fin 4 := ![0, 2, 1, 3]

/-- Column sign vector `(-1, 1, 1, 1)`, relating `PA` to `GSA`. -/
def paColSign (R : Type*) [Ring R] : Fin 4 → R := ![-1, 1, 1, 1]

@[simp] lemma paRowPerm_involutive (p : Fin 4) : paRowPerm (paRowPerm p) = p := by
  fin_cases p <;> decide

lemma paRowPerm_injective : Function.Injective paRowPerm := by
  intro p q h
  have := congrArg paRowPerm h
  simpa using this

@[simp] lemma paColSign_sq {R : Type*} [Ring R] (q : Fin 4) :
    paColSign R q * paColSign R q = 1 := by
  fin_cases q <;> simp [paColSign]

/-- Section 1 identity: `PA` is obtained from `GSA` by multiplying the first column by `-1` and
interchanging the second and third block rows. -/
theorem propusArray_apply_eq_gsa {G R : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Ring R] (A : Fin 4 → Matrix G G R) (p q : Fin 4) (x y : G) :
    propusArray A ⟨p, x⟩ ⟨q, y⟩ =
      paColSign R q * goethalsSeidelArray A ⟨paRowPerm p, x⟩ ⟨q, y⟩ := by
  fin_cases p <;> fin_cases q <;>
    simp [propusArray, paBlock, paRowPerm, paColSign]

/-- `PA * PAᵀ` equals `GSA * GSAᵀ` up to the row transposition `paRowPerm`. -/
theorem propusArray_mul_transpose_apply {G R : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [CommRing R] (A : Fin 4 → Matrix G G R) (p q : Fin 4) (x y : G) :
    (propusArray A * (propusArray A)ᵀ) ⟨p, x⟩ ⟨q, y⟩ =
      (goethalsSeidelArray A * (goethalsSeidelArray A)ᵀ) ⟨paRowPerm p, x⟩ ⟨paRowPerm q, y⟩ := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type,
    propusArray_apply_eq_gsa]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  calc
    paColSign R r * goethalsSeidelArray A ⟨paRowPerm p, x⟩ ⟨r, z⟩ *
        (paColSign R r * goethalsSeidelArray A ⟨paRowPerm q, y⟩ ⟨r, z⟩)
      = (paColSign R r * paColSign R r) *
          (goethalsSeidelArray A ⟨paRowPerm p, x⟩ ⟨r, z⟩ *
            goethalsSeidelArray A ⟨paRowPerm q, y⟩ ⟨r, z⟩) := by ring
    _ = goethalsSeidelArray A ⟨paRowPerm p, x⟩ ⟨r, z⟩ *
          goethalsSeidelArray A ⟨paRowPerm q, y⟩ ⟨r, z⟩ := by rw [paColSign_sq, one_mul]

/-- When `A 1 = A 2` and `A 0` is symmetric, the propus array `PA` of `G`-invariant matrices is
symmetric. -/
theorem propusArray_isSymm {G R : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [CommRing R] {A : Fin 4 → Matrix G G R}
    (hA : ∀ i : Fin 4, IsGroupInvariant (A i))
    (h12 : A 1 = A 2) (hsym0 : (A 0).IsSymm) :
    (propusArray A).IsSymm := by
  have h0T : ∀ x y : G, A 0 y x = A 0 x y := fun x y ↦ congrFun (congrFun hsym0.eq x) y
  have hAR : ∀ (i : Fin 4) (x y : G),
      (A i * revIdentityMatrix G R) y x = (A i * revIdentityMatrix G R) x y :=
    fun i x y ↦ congrFun (congrFun (hA i).mul_revIdentityMatrix_isSymm.eq x) y
  have hRA : ∀ (i : Fin 4) (x y : G),
      (revIdentityMatrix G R * A i) y x = (revIdentityMatrix G R * A i) x y :=
    fun i x y ↦ congrFun (congrFun (hA i).revIdentityMatrix_mul_isSymm.eq x) y
  ext ⟨p, x⟩ ⟨q, y⟩
  simp only [Matrix.transpose_apply, propusArray, Matrix.of_apply]
  fin_cases p <;> fin_cases q <;>
    simp [paBlock, h12, h0T, hAR, hRA]

/-- **Main Propus Theorem** (Section 1): if `X` is a canonical propus difference family (`X 1 = X 2`
and `X 0` symmetric) in a finite abelian group `G` of order `v`, then
`propusArray (fun i ↦ pmBlockMatrix (X i) ℤ)` is a symmetric Hadamard matrix of order `4v`. -/
theorem IsCanonicalPropusDiffFamily.isHadamard_and_isSymm_propusArray
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {v : ℕ} {k : Fin 4 → ℕ} {lam : ℕ} {X : Fin 4 → Finset G}
    (hX : IsCanonicalPropusDiffFamily v k lam X) :
    let P := propusArray (fun i ↦ pmBlockMatrix (X i) ℤ)
    P.IsHadamard ∧ P.IsSymm := by
  intro P
  obtain ⟨hGS, h12, hsym0⟩ := hX
  let A : Fin 4 → Matrix G G ℤ := fun i ↦ pmBlockMatrix (X i) ℤ
  have hA : ∀ i : Fin 4, IsGroupInvariant (A i) := fun i ↦ pmBlockMatrix_isGroupInvariant (X i) ℤ
  have hA12 : A 1 = A 2 := by simp [A, h12]
  have hA0sym : (A 0).IsSymm :=
    (pmBlockMatrix_isSymm_iff_isNegClosed (by decide : (-1 : ℤ) ≠ 1)).mpr hsym0
  have hsymP : P.IsSymm := propusArray_isSymm hA hA12 hA0sym
  have hH_gsa : (goethalsSeidelArray A).IsHadamard := hGS.isHadamard_goethalsSeidelArray
  have hmul_gsa :
      goethalsSeidelArray A * (goethalsSeidelArray A)ᵀ =
        (Fintype.card (Fin 4 × G) : ℤ) • (1 : Matrix (Fin 4 × G) (Fin 4 × G) ℤ) := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hH_gsa.mul_conjTranspose
  have hmul :
      P * Pᴴ = (Fintype.card (Fin 4 × G) : ℤ) • (1 : Matrix (Fin 4 × G) (Fin 4 × G) ℤ) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    ext ⟨p, x⟩ ⟨q, y⟩
    rw [propusArray_mul_transpose_apply A p q x y]
    have hent := congrFun (congrFun hmul_gsa ⟨paRowPerm p, x⟩) ⟨paRowPerm q, y⟩
    simpa [Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, paRowPerm_injective.eq_iff]
      using hent
  have hreg : IsRegular (Fintype.card (Fin 4 × G) : ℤ) := by
    have hv := hGS.1.1
    rw [Fintype.card_prod, Fintype.card_fin, hv]
    have hvpos : 0 < v := by rw [← hv]; exact Fintype.card_pos
    exact IsRegular.of_ne_zero (by positivity)
  have hhad : P.IsHadamard := by
    refine Matrix.IsHadamard.of_mul_conjTranspose (fun ⟨p, x⟩ ⟨q, y⟩ ↦ ?_) hmul hreg
    have hent := hH_gsa.apply_mem ⟨paRowPerm p, x⟩ ⟨q, y⟩
    rw [Unitary.mem_iff_eq_one_or_eq_neg_one] at hent ⊢
    have hp_eq : P ⟨p, x⟩ ⟨q, y⟩ =
        paColSign ℤ q * goethalsSeidelArray A ⟨paRowPerm p, x⟩ ⟨q, y⟩ :=
      propusArray_apply_eq_gsa A p q x y
    rw [hp_eq]
    fin_cases q <;>
      simp only [paColSign, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, neg_one_mul, one_mul] at hent ⊢ <;>
      rcases hent with h | h <;> simp [h]
  exact ⟨hhad, hsymP⟩

/-- Dual propus construction (`(**s)`): if `X` is a Goethals–Seidel difference family with
`X 1 = X 2` and `X 3` symmetric, then swapping `X 0 ↔ X 3` gives a canonical PDF whose propus
array is a symmetric Hadamard matrix of order `4v`. -/
theorem IsGoethalsSeidelDiffFamily.isHadamard_and_isSymm_propusArray_swap03
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {v : ℕ} {k : Fin 4 → ℕ} {lam : ℕ} {X : Fin 4 → Finset G}
    (hX : IsGoethalsSeidelDiffFamily v k lam X) (h12 : X 1 = X 2) (hsym3 : (X 3).IsNegClosed) :
    let P :=
      propusArray (fun i ↦ pmBlockMatrix (Papers.arxiv_2101_05429.swap03 X i) ℤ)
    P.IsHadamard ∧ P.IsSymm :=
  IsCanonicalPropusDiffFamily.isHadamard_and_isSymm_propusArray ⟨hX.swap03, h12, hsym3⟩

end PropusArray

section SymmetryAndOrbits

/-- Symmetry requirement for an individual block in a symmetry symbol `(abc)` (Section 2):
`s` (`symm`), `k` (`skew`), or `*` (`any`). -/
inductive BlockSymmetryType
  | symm
  | skew
  | any
  deriving DecidableEq, Repr

/-- Predicate expressing that a subset `X ⊆ G` satisfies symmetry requirement `t`. -/
def BlockSymmetryType.Holds {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] :
    BlockSymmetryType → Finset G → Prop
  | .symm, X => X.IsNegClosed
  | .skew, X => IsSkewSubset X
  | .any, _ => True

instance {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (t : BlockSymmetryType) (X : Finset G) : Decidable (t.Holds X) := by
  cases t with
  | symm => exact decidable_of_iff (∀ x ∈ X, -x ∈ X) Finset.isNegClosed_iff.symm
  | skew => exact decidable_of_iff _ isSkewSubset_iff.symm
  | any => exact inferInstanceAs (Decidable True)

/-- Symmetry symbol `(abc)` on `(X₁, X₂, X₄)` (0-based `X 0, X 1, X 3`) with `X₂ = X₃`
(Section 2). -/
def HasSymmetrySymbol {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (s1 s2 s4 : BlockSymmetryType) (X : Fin 4 → Finset G) : Prop :=
  s1.Holds (X 0) ∧ s2.Holds (X 1) ∧ s4.Holds (X 3)

instance {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (s1 s2 s4 : BlockSymmetryType) (X : Fin 4 → Finset G) :
    Decidable (HasSymmetrySymbol s1 s2 s4 X) := by
  unfold HasSymmetrySymbol
  infer_instance

/-- A finite subset `H ⊆ ZMod v` is a multiplier subgroup of `(ZMod v)ˣ` if it contains `1`,
consists of units, and is closed under multiplication (Section 2). -/
def IsUnitSubgroupSet {v : ℕ} (H : Finset (ZMod v)) : Prop :=
  (1 : ZMod v) ∈ H ∧ (∀ h ∈ H, IsUnit h) ∧ ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H

instance {v : ℕ} [NeZero v] (H : Finset (ZMod v)) : Decidable (IsUnitSubgroupSet H) := by
  unfold IsUnitSubgroupSet
  infer_instance

/-- Union of `H`-orbits `H Y = { h * y | h ∈ H, y ∈ Y }` in `ZMod v` (Section 2). -/
def orbitUnion {v : ℕ} (H Y : Finset (ZMod v)) : Finset (ZMod v) :=
  (H ×ˢ Y).image fun p ↦ p.1 * p.2

/-- Every orbit union `H Y` is invariant under left multiplication by any `h ∈ H`. -/
theorem IsUnitSubgroupSet.mul_mem_orbitUnion {v : ℕ} [NeZero v] {H Y : Finset (ZMod v)}
    (hH : IsUnitSubgroupSet H) {h : ZMod v} (hh : h ∈ H) (x : ZMod v) :
    x ∈ orbitUnion H Y ↔ h * x ∈ orbitUnion H Y := by
  constructor
  · intro hx
    rcases mem_image.mp hx with ⟨⟨a, y⟩, hay, rfl⟩
    rw [mem_product] at hay
    refine mem_image.mpr ⟨(h * a, y), mem_product.mpr ⟨hH.2.2 h hh a hay.1, hay.2⟩, ?_⟩
    dsimp; ring
  · intro hx
    rcases mem_image.mp hx with ⟨⟨a, y⟩, hay, heq⟩
    rw [mem_product] at hay
    dsimp at heq
    obtain ⟨u, rfl⟩ := hH.2.1 h hh
    have hpow_mem : ∀ m : ℕ, ((u ^ m : (ZMod v)ˣ) : ZMod v) ∈ H := by
      intro m
      induction m with
      | zero => simpa using hH.1
      | succ m ih =>
        push_cast [pow_succ']
        exact hH.2.2 _ hh _ ih
    have hn : 0 < orderOf u := orderOf_pos u
    have hun : u ^ orderOf u = 1 := pow_orderOf_eq_one u
    have hinv_mem : ((u ^ (orderOf u - 1) : (ZMod v)ˣ) : ZMod v) ∈ H := hpow_mem (orderOf u - 1)
    refine mem_image.mpr ⟨(((u ^ (orderOf u - 1) : (ZMod v)ˣ) : ZMod v) * a, y),
      mem_product.mpr ⟨hH.2.2 _ hinv_mem _ hay.1, hay.2⟩, ?_⟩
    dsimp
    calc
      ((u ^ (orderOf u - 1) : (ZMod v)ˣ) : ZMod v) * a * y
        = ((u ^ (orderOf u - 1) : (ZMod v)ˣ) : ZMod v) * (a * y) := by ring
      _ = ((u ^ (orderOf u - 1) : (ZMod v)ˣ) : ZMod v) * ((u : ZMod v) * x) := by rw [heq]
      _ = (((u ^ (orderOf u - 1) * u : (ZMod v)ˣ) : ZMod v)) * x := by push_cast; ring
      _ = ((u ^ orderOf u : (ZMod v)ˣ) : ZMod v) * x := by
          cases hord : orderOf u with
          | zero => omega
          | succ m => simp [pow_succ]
      _ = x := by rw [hun]; simp

end SymmetryAndOrbits

section HalfRangeCompression

/-- The half-range `ℤ'_v = {1, 2, …, (v - 1)/2}` inside `ZMod v` for odd `v` (Section 4). -/
def halfRange (v : ℕ) : Finset (ZMod v) :=
  (Finset.Icc 1 (v / 2)).image (Nat.cast : ℕ → ZMod v)

/-- Half-range compression `X' = X ∩ {1, 2, …, (v - 1)/2}` of `X ⊆ ZMod v` (Section 4). -/
def halfCompression (v : ℕ) (X : Finset (ZMod v)) : Finset (ZMod v) :=
  X ∩ halfRange v

/-- Reconstruction `X' ∪ (-(ℤ'_v \ X'))` of a skew subset of `ZMod v` from `X'` (Section 4). -/
def reconstructSkew (v : ℕ) (X' : Finset (ZMod v)) : Finset (ZMod v) :=
  X' ∪ (halfRange v \ X').image Neg.neg

/-- Reconstruction of a symmetric subset of `ZMod v` from `X'` and the parity of `k = |X|`
(Section 4): `X' ∪ (-X')` for even `k`, and `{0} ∪ X' ∪ (-X')` for odd `k`. -/
def reconstructSymm {v : ℕ} (k : ℕ) (X' : Finset (ZMod v)) : Finset (ZMod v) :=
  if Even k then X' ∪ X'.image Neg.neg else insert 0 (X' ∪ X'.image Neg.neg)

/-- For odd `v`, `ZMod v` partitions into `halfRange v`, `-halfRange v`, and `{0}`. -/
theorem halfRange_partition {v : ℕ} [NeZero v] (hv : Odd v) :
    (0 : ZMod v) ∉ halfRange v ∧
      Disjoint (halfRange v) ((halfRange v).image Neg.neg) ∧
      halfRange v ∪ (halfRange v).image Neg.neg ∪ {0} = univ := by
  rcases hv with ⟨m, rfl⟩
  have hval : ∀ {a : ℕ}, a ∈ Finset.Icc 1 ((2 * m + 1) / 2) →
      ((a : ZMod (2 * m + 1)).val = a) := by
    intro a ha
    rw [Finset.mem_Icc] at ha
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    rcases mem_image.mp h0 with ⟨a, ha, ha0⟩
    have h1 := congrArg ZMod.val ha0
    rw [hval ha, ZMod.val_zero] at h1
    rw [Finset.mem_Icc] at ha
    omega
  · rw [disjoint_left]
    intro x hx hnx
    rcases mem_image.mp hx with ⟨a, ha, rfl⟩
    rcases mem_image.mp hnx with ⟨b, hb, hbeq⟩
    rcases mem_image.mp hb with ⟨b', hb', rfl⟩
    rw [Finset.mem_Icc] at ha hb'
    have hsum : ((a + b' : ℕ) : ZMod (2 * m + 1)) = 0 := by
      push_cast
      calc
        (a : ZMod (2 * m + 1)) + (b' : ZMod (2 * m + 1))
          = -(b' : ZMod (2 * m + 1)) + (b' : ZMod (2 * m + 1)) := by rw [← hbeq]
        _ = 0 := neg_add_cancel _
    have hdvd : (2 * m + 1) ∣ a + b' := (ZMod.natCast_eq_zero_iff (a + b') (2 * m + 1)).mp hsum
    have hlt : a + b' < 2 * m + 1 := by omega
    have hpos : 0 < a + b' := by omega
    exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)
  · ext x
    simp only [mem_union, mem_image, mem_singleton, mem_univ, iff_true]
    by_cases hx0 : x = 0
    · exact Or.inr hx0
    · left
      have hxval_pos : 0 < x.val := Nat.pos_of_ne_zero (fun h ↦ hx0 ((ZMod.val_eq_zero x).mp h))
      have hxval_lt : x.val < 2 * m + 1 := ZMod.val_lt x
      by_cases hle : x.val ≤ (2 * m + 1) / 2
      · left
        refine mem_image.mpr ⟨x.val, Finset.mem_Icc.mpr ⟨hxval_pos, hle⟩, ZMod.natCast_zmod_val x⟩
      · right
        refine ⟨-x,
          mem_image.mpr ⟨(-x).val, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ZMod.natCast_zmod_val (-x)⟩,
          neg_neg x⟩
        · have hnx0 : -x ≠ 0 := neg_ne_zero.mpr hx0
          exact Nat.pos_of_ne_zero (fun h ↦ hnx0 ((ZMod.val_eq_zero (-x)).mp h))
        · have : NeZero x := ⟨hx0⟩
          rw [ZMod.val_neg_of_ne_zero]
          omega

/-- Section 4 unique reconstruction for skew subsets: if `X ⊆ ZMod v` (`v` odd) is skew, then
`X = X' ∪ (-(ℤ'_v \ X'))` where `X' = halfCompression v X`. -/
theorem IsSkewSubset.eq_reconstructSkew {v : ℕ} [NeZero v] (hv : Odd v) {X : Finset (ZMod v)}
    (hX : IsSkewSubset X) :
    X = reconstructSkew v (halfCompression v X) := by
  obtain ⟨h0X, hdisjX, hunionX⟩ := hX
  obtain ⟨h0H, hdisjH, hunionH⟩ := halfRange_partition hv
  ext x
  simp only [reconstructSkew, halfCompression, mem_union, mem_inter, mem_image, mem_sdiff]
  constructor
  · intro hx
    by_cases hxH : x ∈ halfRange v
    · exact Or.inl ⟨hx, hxH⟩
    · right
      have hx_univ : x ∈ halfRange v ∪ (halfRange v).image Neg.neg ∪ {0} := by
        rw [hunionH]; exact mem_univ x
      simp only [mem_union, mem_image, mem_singleton] at hx_univ
      rcases hx_univ with (h1 | ⟨y, hyH, hy_eq⟩) | h0
      · exact absurd h1 hxH
      · refine ⟨y, ⟨hyH, fun hyX ↦ ?_⟩, hy_eq⟩
        have hneg : -y ∈ X.image Neg.neg := mem_image_of_mem _ hyX.1
        rw [hy_eq] at hneg
        exact disjoint_left.mp hdisjX hx hneg
      · subst h0; exact absurd hx h0X
  · rintro (⟨hx, _⟩ | ⟨y, ⟨hyH, hy_not⟩, rfl⟩)
    · exact hx
    · have hy_univ : -y ∈ X ∪ X.image Neg.neg ∪ {0} := by
        rw [hunionX]; exact mem_univ (-y)
      simp only [mem_union, mem_image, mem_singleton] at hy_univ
      rcases hy_univ with (h1 | ⟨z, hzX, hz_eq⟩) | h0
      · exact h1
      · have hyz : y = z := neg_injective hz_eq.symm
        exact absurd ⟨hyz ▸ hzX, hyH⟩ hy_not
      · exact absurd (neg_eq_zero.mp h0) (fun h ↦ h0H (h ▸ hyH))

/-- Section 4 unique reconstruction for symmetric subsets: if `X ⊆ ZMod v` (`v` odd) is symmetric
(`-X = X`) with `#X = k`, then `X = reconstructSymm k (halfCompression v X)`. -/
theorem Finset.IsNegClosed.eq_reconstructSymm {v : ℕ} [NeZero v] (hv : Odd v) {X : Finset (ZMod v)}
    (hX : X.IsNegClosed) {k : ℕ} (hk : #X = k) :
    X = reconstructSymm k (halfCompression v X) := by
  obtain ⟨h0H, hdisjH, hunionH⟩ := halfRange_partition hv
  let X' := halfCompression v X
  have hsub : X' ∪ X'.image Neg.neg = X.erase 0 := by
    ext x
    simp only [X', halfCompression, mem_union, mem_inter, mem_image, mem_erase]
    constructor
    · rintro (⟨hx, hxH⟩ | ⟨y, ⟨hy, hyH⟩, rfl⟩)
      · exact ⟨fun h ↦ h0H (h ▸ hxH), hx⟩
      · exact ⟨fun h ↦ h0H (neg_eq_zero.mp h ▸ hyH), hX hy⟩
    · rintro ⟨hx0, hx⟩
      have hx_univ : x ∈ halfRange v ∪ (halfRange v).image Neg.neg ∪ {0} := by
        rw [hunionH]; exact mem_univ x
      simp only [mem_union, mem_image, mem_singleton] at hx_univ
      rcases hx_univ with (hxH | ⟨y, hyH, hy_eq⟩) | h0
      · exact Or.inl ⟨hx, hxH⟩
      · right
        refine ⟨y, ⟨?_, hyH⟩, hy_eq⟩
        have hy : -x ∈ X := hX hx
        rw [← hy_eq, neg_neg] at hy
        exact hy
      · exact absurd h0 hx0
  have hdisj_X' : Disjoint X' (X'.image Neg.neg) :=
    Finset.disjoint_of_subset_left inter_subset_right
      (Finset.disjoint_of_subset_right (image_subset_image inter_subset_right) hdisjH)
  have hcard_even : Even #(X' ∪ X'.image Neg.neg) := by
    rw [card_union_of_disjoint hdisj_X', card_image_of_injective _ neg_injective, ← two_mul]
    exact even_two_mul #X'
  by_cases h0X : (0 : ZMod v) ∈ X
  · have hodd : ¬ Even k := by
      intro ⟨r, hr⟩
      have hc : #X = #(X.erase 0) + 1 := (card_erase_add_one h0X).symm
      rw [← hsub, hk, hr] at hc
      rcases hcard_even with ⟨m, hm⟩
      omega
    simp only [reconstructSymm, hodd, ↓reduceIte, X', hsub, insert_erase h0X]
  · have heven : Even k := by
      have herase : X.erase 0 = X := erase_eq_of_notMem h0X
      rw [herase] at hsub
      rwa [← hk, ← hsub]
    simp only [reconstructSymm, heven, ↓reduceIte, X', hsub, erase_eq_of_notMem h0X]

end HalfRangeCompression

section ConjectureAndFastCheck

/-- **Conjecture 1** (Section 4): for every normalized and non-exceptional PPS
`(v; k₁, k₂, k₃, k₄; λ)`, there exist propus difference families with symmetry symbols `(s**)`
and `(**s)`. -/
def PropusExistenceConjecture : Prop :=
  ∀ (v : ℕ) [NeZero v] (k : Fin 4 → ℕ) (lam : ℕ),
    Odd v → IsNormalizedPropusParamSet v k lam → ¬ IsExceptionalPPS v k lam →
      (∃ X : Fin 4 → Finset (ZMod v),
        IsGoethalsSeidelDiffFamily v k lam X ∧ X 1 = X 2 ∧ (X 0).IsNegClosed) ∧
      (∃ X : Fin 4 → Finset (ZMod v),
        IsGoethalsSeidelDiffFamily v k lam X ∧ X 1 = X 2 ∧ (X 3).IsNegClosed)

/-- Specialization of Conjecture 1 to a fixed odd order `v`. -/
def PropusExistenceConjectureAt (v : ℕ) [NeZero v] : Prop :=
  ∀ (k : Fin 4 → ℕ) (lam : ℕ),
    IsNormalizedPropusParamSet v k lam → ¬ IsExceptionalPPS v k lam →
      (∃ X : Fin 4 → Finset (ZMod v),
        IsGoethalsSeidelDiffFamily v k lam X ∧ X 1 = X 2 ∧ (X 0).IsNegClosed) ∧
      (∃ X : Fin 4 → Finset (ZMod v),
        IsGoethalsSeidelDiffFamily v k lam X ∧ X 1 = X 2 ∧ (X 3).IsNegClosed)

/-- Canonical ordered list of elements of `X ⊆ ZMod v` in `{0, …, v - 1}` for constructive
computation. -/
def zmodElems (v : ℕ) (X : Finset (ZMod v)) : List (ZMod v) :=
  ((List.range v).filter fun a : ℕ ↦ (a : ZMod v) ∈ X).map (Nat.cast : ℕ → ZMod v)

/-- Array histogram of all pairwise differences `a - b` (`a, b ∈ X`) in `ZMod v`, used for fast
kernel decision of difference families. -/
def diffCountsArr (v : ℕ) (X : Finset (ZMod v)) : Array ℕ :=
  let L := zmodElems v X
  L.foldl (fun acc a ↦
    L.foldl (fun acc' b ↦
      let idx := (a - b).val % v
      if h : idx < acc'.size then acc'.set idx (acc'[idx] + 1) else acc') acc)
    (Array.replicate v 0)

private lemma zmodElems_nodup {v : ℕ} (X : Finset (ZMod v)) :
    (zmodElems v X).Nodup := by
  refine List.Nodup.map_on ?_ (List.Nodup.filter _ List.nodup_range)
  intro a ha b hb heq
  rw [List.mem_filter, List.mem_range] at ha hb
  have h1 := congrArg ZMod.val heq
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha.1, ZMod.val_natCast, Nat.mod_eq_of_lt hb.1] at h1
  exact h1

private lemma mem_zmodElems_iff {v : ℕ} [NeZero v] (X : Finset (ZMod v)) (x : ZMod v) :
    x ∈ zmodElems v X ↔ x ∈ X := by
  simp only [zmodElems, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨a, ⟨_, haX⟩, rfl⟩
    exact haX
  · intro hx
    refine ⟨x.val, ⟨ZMod.val_lt x, ?_⟩, ZMod.natCast_zmod_val x⟩
    rwa [ZMod.natCast_zmod_val]

private lemma sum_zmodElems {v : ℕ} [NeZero v] (X : Finset (ZMod v)) (f : ZMod v → ℕ) :
    ((zmodElems v X).map f).sum = ∑ x ∈ X, f x := by
  have htoFinset : (zmodElems v X).toFinset = X := by
    ext x
    rw [List.mem_toFinset, mem_zmodElems_iff]
  conv_rhs => rw [← htoFinset]
  exact (List.sum_toFinset f (zmodElems_nodup X)).symm

private lemma foldl_inc_getElem {v : ℕ} [NeZero v] (L : List (ZMod v)) (a : ZMod v)
    (arr : Array ℕ) (hsize : arr.size = v) (d : ZMod v) :
    (L.foldl (fun acc' b ↦
      let idx := (a - b).val % v
      if h : idx < acc'.size then acc'.set idx (acc'[idx] + 1) else acc') arr)[d.val]! =
      arr[d.val]! + (L.filter fun b ↦ decide (a - b = d)).length := by
  induction L generalizing arr with
  | nil => simp
  | cons b bs ih =>
    have hd_lt : d.val < v := ZMod.val_lt d
    have hmod : (a - b).val % v = (a - b).val := Nat.mod_eq_of_lt (ZMod.val_lt (a - b))
    have hlt : (a - b).val % v < arr.size := by rw [hsize, hmod]; exact ZMod.val_lt (a - b)
    have hsize' : (arr.set ((a - b).val % v) (arr[(a - b).val % v] + 1)).size = v := by
      simp [hsize]
    simp only [List.foldl_cons]
    split_ifs
    · rw [ih _ hsize']
      by_cases hbd : a - b = d
      · have hidx : (a - b).val % v = d.val := by rw [hmod, hbd]
        have harr_d : arr[d.val]! = arr[d.val] := getElem!_pos arr d.val (by omega)
        have hset : (arr.set ((a - b).val % v) (arr[(a - b).val % v] + 1))[d.val]! =
            arr[d.val] + 1 := by
          simp only [hidx]
          rw [getElem!_pos _ d.val (by simp [hsize, hd_lt]), Array.getElem_set_self]
        have hfilt : (List.filter (fun b ↦ decide (a - b = d)) (b :: bs)).length =
            (List.filter (fun b ↦ decide (a - b = d)) bs).length + 1 := by
          simp [hbd]
        rw [hset, harr_d, hfilt]
        omega
      · have hidx : (a - b).val % v ≠ d.val := by
          rw [hmod]
          exact fun h ↦ hbd (ZMod.val_injective v h)
        have hset : (arr.set ((a - b).val % v) (arr[(a - b).val % v] + 1))[d.val]! =
            arr[d.val]! := by
          rw [getElem!_pos _ d.val (by simp [hsize, hd_lt]),
            getElem!_pos arr d.val (by omega), Array.getElem_set_ne _ _ hidx]
        have hfilt : (List.filter (fun b ↦ decide (a - b = d)) (b :: bs)).length =
            (List.filter (fun b ↦ decide (a - b = d)) bs).length := by
          simp [hbd]
        rw [hset, hfilt]

private lemma foldl_outer_getElem {v : ℕ} [NeZero v] (L₁ L₂ : List (ZMod v))
    (arr : Array ℕ) (hsize : arr.size = v) (d : ZMod v) :
    (L₁.foldl (fun acc a ↦
      L₂.foldl (fun acc' b ↦
        let idx := (a - b).val % v
        if h : idx < acc'.size then acc'.set idx (acc'[idx] + 1) else acc') acc) arr)[d.val]! =
      arr[d.val]! + ((L₁.map fun a ↦ (L₂.filter fun b ↦ decide (a - b = d)).length).sum) := by
  induction L₁ generalizing arr with
  | nil => simp
  | cons a as ih =>
    have hsize' : (L₂.foldl (fun acc' b ↦
      let idx := (a - b).val % v
      if h : idx < acc'.size then acc'.set idx (acc'[idx] + 1) else acc') arr).size = v := by
      clear ih
      induction L₂ generalizing arr with
      | nil => exact hsize
      | cons b bs ih2 =>
        simp only [List.foldl_cons]
        split_ifs with hlt
        · exact ih2 _ (by simp [hsize])
        · exact ih2 _ hsize
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih _ hsize', foldl_inc_getElem L₂ a arr hsize d]
    omega

/-- Entry `d.val` of `diffCountsArr v X` equals `Finset.addDiffCount X X d`. -/
theorem diffCountsArr_getElem_eq_addDiffCount {v : ℕ} [NeZero v]
    (X : Finset (ZMod v)) (d : ZMod v) :
    (diffCountsArr v X)[d.val]! = Finset.addDiffCount X X d := by
  have hd_lt : d.val < v := ZMod.val_lt d
  have hrep_size : (Array.replicate v 0).size = v := Array.size_replicate
  unfold diffCountsArr
  rw [foldl_outer_getElem _ _ _ hrep_size d]
  have h0 : (Array.replicate v 0)[d.val]! = 0 := by
    rw [getElem!_pos _ d.val (by simp [hd_lt]), Array.getElem_replicate]
  rw [h0, zero_add, sum_zmodElems, Finset.addDiffCount_eq_card_filter_sub]
  have hcard : #((X ×ˢ X).filter fun p : ZMod v × ZMod v ↦ p.1 - p.2 = d) =
      ∑ a ∈ X, #(X.filter fun b : ZMod v ↦ a - b = d) := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.card_filter]
  rw [hcard]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have htoFinset : ((zmodElems v X).filter fun b ↦ decide (a - b = d)).toFinset =
      X.filter fun b ↦ a - b = d := by
    ext b
    simp [mem_zmodElems_iff]
  rw [← htoFinset, List.toFinset_card_of_nodup ((zmodElems_nodup X).filter _)]

/-- Computational characterization of `IsGoethalsSeidelDiffFamily` on `ZMod v` via `diffCountsArr`,
enabling fast kernel verification by `decide`. -/
theorem isGoethalsSeidelDiffFamily_zmod_iff_arr {v : ℕ} [NeZero v]
    {k : Fin 4 → ℕ} {lam : ℕ} {X : Fin 4 → Finset (ZMod v)} :
    IsGoethalsSeidelDiffFamily v k lam X ↔
      (∀ i : Fin 4, #(X i) = k i) ∧
      (∑ i : Fin 4, k i = lam + v) ∧
      ∀ d ∈ Finset.Ico 1 v,
        (diffCountsArr v (X 0))[d]! + (diffCountsArr v (X 1))[d]! +
          (diffCountsArr v (X 2))[d]! + (diffCountsArr v (X 3))[d]! = lam := by
  rw [isGoethalsSeidelDiffFamily_iff, isDifferenceFamily_iff, ZMod.card v]
  simp only [true_and]
  constructor
  · rintro ⟨⟨hk, hdiff⟩, hsum⟩
    refine ⟨hk, hsum, fun d hd ↦ ?_⟩
    rw [Finset.mem_Ico] at hd
    let dz : ZMod v := (d : ZMod v)
    have hdz_val : dz.val = d := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hd.2]
    have hdz_ne : dz ≠ 0 := by
      intro h0
      have := congrArg ZMod.val h0
      rw [hdz_val, ZMod.val_zero] at this
      omega
    have h1 := hdiff dz hdz_ne
    simp only [Fin.sum_univ_four, ← diffCountsArr_getElem_eq_addDiffCount, hdz_val] at h1
    omega
  · rintro ⟨hk, hsum, harr⟩
    refine ⟨⟨hk, fun d hd ↦ ?_⟩, hsum⟩
    have hd_pos : 1 ≤ d.val := Nat.succ_le_of_lt
      (Nat.pos_of_ne_zero fun h0 ↦ hd ((ZMod.val_eq_zero d).mp h0))
    have h1 := harr d.val (Finset.mem_Ico.mpr ⟨hd_pos, ZMod.val_lt d⟩)
    simp only [Fin.sum_univ_four, ← diffCountsArr_getElem_eq_addDiffCount]
    omega

/-- Single-pass computable boolean checker for `IsGoethalsSeidelDiffFamily` on `ZMod v`,
evaluating each block's difference histogram `diffCountsArr` once. -/
def checkGSDFZMod (v : ℕ) (k : Fin 4 → ℕ) (lam : ℕ) (X : Fin 4 → Finset (ZMod v)) : Bool :=
  decide (#(X 0) = k 0 ∧ #(X 1) = k 1 ∧ #(X 2) = k 2 ∧ #(X 3) = k 3) &&
  decide (k 0 + k 1 + k 2 + k 3 = lam + v) &&
  let h0 := diffCountsArr v (X 0)
  let h1 := diffCountsArr v (X 1)
  let h2 := diffCountsArr v (X 2)
  let h3 := diffCountsArr v (X 3)
  (List.range (v - 1)).all fun i ↦
    let d := i + 1
    h0[d]! + h1[d]! + h2[d]! + h3[d]! == lam

/-- Soundness of `checkGSDFZMod`. -/
theorem isGoethalsSeidelDiffFamily_of_checkGSDFZMod {v : ℕ} [NeZero v]
    {k : Fin 4 → ℕ} {lam : ℕ} {X : Fin 4 → Finset (ZMod v)}
    (h : checkGSDFZMod v k lam X = true) :
    IsGoethalsSeidelDiffFamily v k lam X := by
  rw [isGoethalsSeidelDiffFamily_zmod_iff_arr]
  unfold checkGSDFZMod at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq] at h
  rcases h with ⟨⟨⟨hk0, hk1, hk2, hk3⟩, hsum⟩, harr⟩
  refine ⟨fun i ↦ by fin_cases i <;> assumption, ?_, fun d hd ↦ ?_⟩
  · simp only [Fin.sum_univ_four]
    omega
  · rw [Finset.mem_Ico] at hd
    have h1 := harr (d - 1) (by omega)
    have hd1 : d - 1 + 1 = d := Nat.sub_add_cancel hd.1
    rw [hd1] at h1
    exact h1

end ConjectureAndFastCheck

end

end Papers.arxiv_2101_05429
