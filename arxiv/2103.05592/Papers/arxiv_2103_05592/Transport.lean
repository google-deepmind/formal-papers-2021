module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Virgilio P. Sison, Charles R. Repizo,
   "One-Sided $k$-Orthogonal Matrices Over Finite Semi-Local Rings And Their Codes",
   arXiv:2103.05592 (v2), https://arxiv.org/abs/2103.05592. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2103_05592.Defs
public import TauCeti.Algebra.QuadraticAlgebra.Split

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Transport of $k$-Orthogonality Across Ring Equivalences, Products, and Quadratic Extensions

This module establishes functoriality of one-sided and two-sided $k$-orthogonal matrices and
subsemigroups under ring homomorphisms, ring isomorphisms, arbitrary indexed products, binary
products, and quadratic semi-local extensions $\mathbb{F}_2 + v\mathbb{F}_2$ ($v^2 = v$),
$R + vR$ ($v^2 = v$), and $R + vR$ ($v^2 = 1$).

## Main declarations

* `Papers.arxiv_2103_05592.IsLeftKOrthogonal.map`,
  `Papers.arxiv_2103_05592.IsRightKOrthogonal.map`,
  `Papers.arxiv_2103_05592.IsKOrthogonal.map`: preservation of $k$-orthogonality under ring
  homomorphisms.
* `Papers.arxiv_2103_05592.leftKOrthogonalMulEquiv`,
  `Papers.arxiv_2103_05592.rightKOrthogonalMulEquiv`,
  `Papers.arxiv_2103_05592.twoSidedKOrthogonalMulEquiv`,
  `Papers.arxiv_2103_05592.orthogonalGroupMulEquiv`: semigroup and group isomorphisms induced by
  a ring equivalence `e : R ≃+* S`.
* `Papers.arxiv_2103_05592.leftKOrthogonalPiMulEquiv`,
  `Papers.arxiv_2103_05592.rightKOrthogonalPiMulEquiv`,
  `Papers.arxiv_2103_05592.twoSidedKOrthogonalPiMulEquiv`,
  `Papers.arxiv_2103_05592.orthogonalGroupPiMulEquiv`,
  `Papers.arxiv_2103_05592.glPiMulEquiv`: splitting of $k$-orthogonal subsemigroups,
  orthogonal groups, and general linear groups over an indexed product ring `Π j, B j`.
* `Papers.arxiv_2103_05592.leftKOrthogonalProdMulEquiv`,
  `Papers.arxiv_2103_05592.rightKOrthogonalProdMulEquiv`,
  `Papers.arxiv_2103_05592.twoSidedKOrthogonalProdMulEquiv`,
  `Papers.arxiv_2103_05592.orthogonalGroupProdMulEquiv`,
  `Papers.arxiv_2103_05592.glProdMulEquiv`: binary-product splitting over `R₁ × R₂'`.
* `Papers.arxiv_2103_05592.R2`, `Papers.arxiv_2103_05592.R2.v`,
  `Papers.arxiv_2103_05592.r2EquivZMod2Prod`,
  `Papers.arxiv_2103_05592.splitIdempotentRingEquiv`,
  `Papers.arxiv_2103_05592.splitUnitSquareRingEquiv`: the four-element Boolean ring
  $\mathcal{R}_2 = \mathbb{F}_2 + v\mathbb{F}_2$ and Chinese Remainder splittings of quadratic
  algebras (`main.tex:89-91, 235-257`).

## Source correspondence

* `main.tex` (`arXiv:2103.05592v2`), §§3.1–3.2 (Eq. (5), Eq. (7),
  Examples 3.23, 3.25, 3.26).

## Formalization Notes

None in this transport module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2103_05592

open Matrix

/-! ### 1. Transport under ring homomorphisms and ring equivalences -/

section RingTransport

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Mapping `k • 1` entrywise by a ring homomorphism yields `(f k) • 1`. -/
theorem map_smul_one (f : R →+* S) (k : R) (ι : Type*) [DecidableEq ι] :
    (k • (1 : Matrix ι ι R)).map f = f k • (1 : Matrix ι ι S) := by
  ext i j
  by_cases h : i = j <;> simp [h]

/-- A ring homomorphism preserves left `k`-orthogonality. -/
theorem IsLeftKOrthogonal.map {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : R →+* S) {k : R} {A : Matrix ι ι R}
    (hA : IsLeftKOrthogonal k A) : IsLeftKOrthogonal (f k) (A.map f) := by
  rw [isLeftKOrthogonal_iff] at hA ⊢
  calc (A.map f)ᵀ * A.map f = Aᵀ.map f * A.map f := by rw [← Matrix.transpose_map]
    _ = (Aᵀ * A).map f := (f.mapMatrix.map_mul Aᵀ A).symm
    _ = (k • (1 : Matrix ι ι R)).map f := by rw [hA]
    _ = f k • (1 : Matrix ι ι S) := map_smul_one f k ι

/-- A ring homomorphism preserves right `k`-orthogonality. -/
theorem IsRightKOrthogonal.map {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : R →+* S) {k : R} {A : Matrix ι ι R}
    (hA : IsRightKOrthogonal k A) : IsRightKOrthogonal (f k) (A.map f) := by
  rw [isRightKOrthogonal_iff] at hA ⊢
  calc A.map f * (A.map f)ᵀ = A.map f * Aᵀ.map f := by rw [← Matrix.transpose_map]
    _ = (A * Aᵀ).map f := (f.mapMatrix.map_mul A Aᵀ).symm
    _ = (k • (1 : Matrix ι ι R)).map f := by rw [hA]
    _ = f k • (1 : Matrix ι ι S) := map_smul_one f k ι

/-- A ring homomorphism preserves two-sided `k`-orthogonality. -/
theorem IsKOrthogonal.map {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : R →+* S) {k : R} {A : Matrix ι ι R}
    (hA : IsKOrthogonal k A) : IsKOrthogonal (f k) (A.map f) :=
  isKOrthogonal_iff.mpr ⟨(isKOrthogonal_iff.mp hA).1.map f, (isKOrthogonal_iff.mp hA).2.map f⟩

/-- A ring equivalence reflects and preserves left `k`-orthogonality. -/
@[simp]
theorem isLeftKOrthogonal_map_ringEquiv_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : R ≃+* S) {k : R} {A : Matrix ι ι R} :
    IsLeftKOrthogonal (e k) (A.map e) ↔ IsLeftKOrthogonal k A := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map e.toRingHom⟩
  have hback := h.map e.symm.toRingHom
  rw [Matrix.map_map] at hback
  have hk : e.symm.toRingHom (e k) = k := e.symm_apply_apply k
  have hid : (⇑e.symm.toRingHom ∘ ⇑e) = id := funext e.symm_apply_apply
  rwa [hk, hid, Matrix.map_id] at hback

/-- A ring equivalence reflects and preserves right `k`-orthogonality. -/
@[simp]
theorem isRightKOrthogonal_map_ringEquiv_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : R ≃+* S) {k : R} {A : Matrix ι ι R} :
    IsRightKOrthogonal (e k) (A.map e) ↔ IsRightKOrthogonal k A := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map e.toRingHom⟩
  have hback := h.map e.symm.toRingHom
  rw [Matrix.map_map] at hback
  have hk : e.symm.toRingHom (e k) = k := e.symm_apply_apply k
  have hid : (⇑e.symm.toRingHom ∘ ⇑e) = id := funext e.symm_apply_apply
  rwa [hk, hid, Matrix.map_id] at hback

/-- A ring equivalence reflects and preserves two-sided `k`-orthogonality. -/
@[simp]
theorem isKOrthogonal_map_ringEquiv_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : R ≃+* S) {k : R} {A : Matrix ι ι R} :
    IsKOrthogonal (e k) (A.map e) ↔ IsKOrthogonal k A := by
  simp [isKOrthogonal_iff]

/-- Semigroup isomorphism on `LO_ι(k, R)` induced by a ring equivalence `e : R ≃+* S`. -/
def leftKOrthogonalMulEquiv (e : R ≃+* S) (k : R) (hk : IsIdempotentElem k)
    (ι : Type*) [Fintype ι] [DecidableEq ι] :
    leftKOrthogonalSubsemigroup k hk ι ≃*
      leftKOrthogonalSubsemigroup (e k) (hk.map e) ι where
  toFun A := ⟨A.1.map e, mem_leftKOrthogonalSubsemigroup.mpr
    ((mem_leftKOrthogonalSubsemigroup.mp A.2).map e.toRingHom)⟩
  invFun B := ⟨B.1.map e.symm, mem_leftKOrthogonalSubsemigroup.mpr (by
    simpa [RingEquiv.symm_apply_apply] using
      (mem_leftKOrthogonalSubsemigroup.mp B.2).map e.symm.toRingHom)⟩
  left_inv A := Subtype.ext (by ext i j; simp)
  right_inv B := Subtype.ext (by ext i j; simp)
  map_mul' A B := Subtype.ext (e.toRingHom.mapMatrix.map_mul A.1 B.1)

@[simp]
theorem coe_leftKOrthogonalMulEquiv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : R ≃+* S) (k : R) (hk : IsIdempotentElem k)
    (A : leftKOrthogonalSubsemigroup k hk ι) :
    (leftKOrthogonalMulEquiv e k hk ι A : Matrix ι ι S) = A.1.map e := by
  simp [leftKOrthogonalMulEquiv]

/-- Semigroup isomorphism on `RO_ι(k, R)` induced by a ring equivalence `e : R ≃+* S`. -/
def rightKOrthogonalMulEquiv (e : R ≃+* S) (k : R) (hk : IsIdempotentElem k)
    (ι : Type*) [Fintype ι] [DecidableEq ι] :
    rightKOrthogonalSubsemigroup k hk ι ≃*
      rightKOrthogonalSubsemigroup (e k) (hk.map e) ι where
  toFun A := ⟨A.1.map e, mem_rightKOrthogonalSubsemigroup.mpr
    ((mem_rightKOrthogonalSubsemigroup.mp A.2).map e.toRingHom)⟩
  invFun B := ⟨B.1.map e.symm, mem_rightKOrthogonalSubsemigroup.mpr (by
    simpa [RingEquiv.symm_apply_apply] using
      (mem_rightKOrthogonalSubsemigroup.mp B.2).map e.symm.toRingHom)⟩
  left_inv A := Subtype.ext (by ext i j; simp)
  right_inv B := Subtype.ext (by ext i j; simp)
  map_mul' A B := Subtype.ext (e.toRingHom.mapMatrix.map_mul A.1 B.1)

@[simp]
theorem coe_rightKOrthogonalMulEquiv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : R ≃+* S) (k : R) (hk : IsIdempotentElem k)
    (A : rightKOrthogonalSubsemigroup k hk ι) :
    (rightKOrthogonalMulEquiv e k hk ι A : Matrix ι ι S) = A.1.map e := by
  simp [rightKOrthogonalMulEquiv]

/-- Semigroup isomorphism on `O_ι(k, R)` induced by a ring equivalence `e : R ≃+* S`. -/
def twoSidedKOrthogonalMulEquiv (e : R ≃+* S) (k : R) (hk : IsIdempotentElem k)
    (ι : Type*) [Fintype ι] [DecidableEq ι] :
    twoSidedKOrthogonalSubsemigroup k hk ι ≃*
      twoSidedKOrthogonalSubsemigroup (e k) (hk.map e) ι where
  toFun A := ⟨A.1.map e, mem_twoSidedKOrthogonalSubsemigroup.mpr
    ((mem_twoSidedKOrthogonalSubsemigroup.mp A.2).map e.toRingHom)⟩
  invFun B := ⟨B.1.map e.symm, mem_twoSidedKOrthogonalSubsemigroup.mpr (by
    simpa [RingEquiv.symm_apply_apply] using
      (mem_twoSidedKOrthogonalSubsemigroup.mp B.2).map e.symm.toRingHom)⟩
  left_inv A := Subtype.ext (by ext i j; simp)
  right_inv B := Subtype.ext (by ext i j; simp)
  map_mul' A B := Subtype.ext (e.toRingHom.mapMatrix.map_mul A.1 B.1)

@[simp]
theorem coe_twoSidedKOrthogonalMulEquiv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : R ≃+* S) (k : R) (hk : IsIdempotentElem k)
    (A : twoSidedKOrthogonalSubsemigroup k hk ι) :
    (twoSidedKOrthogonalMulEquiv e k hk ι A : Matrix ι ι S) = A.1.map e := by
  simp [twoSidedKOrthogonalMulEquiv]

/-- Group isomorphism on `Matrix.orthogonalGroup` induced by a ring equivalence `e : R ≃+* S`. -/
def orthogonalGroupMulEquiv (e : R ≃+* S) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix.orthogonalGroup ι R ≃* Matrix.orthogonalGroup ι S where
  toFun A := ⟨A.1.map e,
    (isKOrthogonal_one_iff (A := A.1.map e)).mp (by
      simpa using ((isKOrthogonal_one_iff (A := A.1)).mpr A.2).map e.toRingHom)⟩
  invFun B := ⟨B.1.map e.symm,
    (isKOrthogonal_one_iff (A := B.1.map e.symm)).mp (by
      simpa using ((isKOrthogonal_one_iff (A := B.1)).mpr B.2).map e.symm.toRingHom)⟩
  left_inv A := Subtype.ext (by ext i j; simp)
  right_inv B := Subtype.ext (by ext i j; simp)
  map_mul' A B := Subtype.ext (e.toRingHom.mapMatrix.map_mul A.1 B.1)

@[simp]
theorem coe_orthogonalGroupMulEquiv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : R ≃+* S) (A : Matrix.orthogonalGroup ι R) :
    (orthogonalGroupMulEquiv e ι A : Matrix ι ι S) = A.1.map e := by
  simp [orthogonalGroupMulEquiv]

end RingTransport

/-! ### 2. Splitting across indexed product rings -/

section PiTransport

variable {κ : Type*} {B : κ → Type*} [∀ j, CommRing (B j)]

/-- A matrix over a product ring is left `k`-orthogonal iff each component matrix is. -/
@[simp]
theorem isLeftKOrthogonal_pi_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ∀ j, B j} {A : Matrix ι ι (∀ j, B j)} :
    IsLeftKOrthogonal k A ↔ ∀ j, IsLeftKOrthogonal (k j) (Matrix.piEquiv A j) := by
  rw [isLeftKOrthogonal_iff]
  constructor
  · intro h j
    rw [isLeftKOrthogonal_iff]
    ext r s
    have hrs := congrFun (congrFun (congrFun h r) s) j
    by_cases hrs' : r = s <;>
      simpa [Matrix.mul_apply, Matrix.one_apply, hrs'] using hrs
  · intro h
    ext r s j
    have hrs := congrFun (congrFun (isLeftKOrthogonal_iff.mp (h j)) r) s
    by_cases hrs' : r = s <;>
      simpa [Matrix.mul_apply, Matrix.one_apply, hrs'] using hrs

/-- A matrix over a product ring is right `k`-orthogonal iff each component matrix is. -/
@[simp]
theorem isRightKOrthogonal_pi_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ∀ j, B j} {A : Matrix ι ι (∀ j, B j)} :
    IsRightKOrthogonal k A ↔ ∀ j, IsRightKOrthogonal (k j) (Matrix.piEquiv A j) := by
  rw [isRightKOrthogonal_iff]
  constructor
  · intro h j
    rw [isRightKOrthogonal_iff]
    ext r s
    have hrs := congrFun (congrFun (congrFun h r) s) j
    by_cases hrs' : r = s <;>
      simpa [Matrix.mul_apply, Matrix.one_apply, hrs'] using hrs
  · intro h
    ext r s j
    have hrs := congrFun (congrFun (isRightKOrthogonal_iff.mp (h j)) r) s
    by_cases hrs' : r = s <;>
      simpa [Matrix.mul_apply, Matrix.one_apply, hrs'] using hrs

/-- A matrix over a product ring is two-sided `k`-orthogonal iff each component matrix is. -/
@[simp]
theorem isKOrthogonal_pi_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ∀ j, B j} {A : Matrix ι ι (∀ j, B j)} :
    IsKOrthogonal k A ↔ ∀ j, IsKOrthogonal (k j) (Matrix.piEquiv A j) := by
  simp only [isKOrthogonal_iff, isLeftKOrthogonal_pi_iff, isRightKOrthogonal_pi_iff,
    forall_and]

/-- Semigroup isomorphism splitting `LO_ι(k, Π j, B j)` into `Π j, LO_ι(k j, B j)`. -/
def leftKOrthogonalPiMulEquiv (k : ∀ j, B j)
    (hk : ∀ j, IsIdempotentElem (k j)) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    leftKOrthogonalSubsemigroup k (funext fun j ↦ (hk j).eq) ι ≃*
      ∀ j, leftKOrthogonalSubsemigroup (k j) (hk j) ι where
  toFun A j := ⟨Matrix.piEquiv A.1 j, mem_leftKOrthogonalSubsemigroup.mpr
    ((isLeftKOrthogonal_pi_iff.mp (mem_leftKOrthogonalSubsemigroup.mp A.2)) j)⟩
  invFun f := ⟨Matrix.piEquiv.symm fun j ↦ (f j).1, mem_leftKOrthogonalSubsemigroup.mpr
    (isLeftKOrthogonal_pi_iff.mpr fun j ↦ by
      rw [Matrix.piEquiv.apply_symm_apply]
      exact mem_leftKOrthogonalSubsemigroup.mp (f j).2)⟩
  left_inv A := Subtype.ext (Matrix.piEquiv.symm_apply_apply A.1)
  right_inv f := funext fun j ↦
    Subtype.ext (congrFun (Matrix.piEquiv.apply_symm_apply fun i ↦ (f i).1) j)
  map_mul' A B := funext fun j ↦ Subtype.ext (by
    change Matrix.piRingEquiv (A.1 * B.1) j = Matrix.piRingEquiv A.1 j * Matrix.piRingEquiv B.1 j
    rw [Matrix.piRingEquiv.map_mul, Pi.mul_apply])

/-- Semigroup isomorphism splitting `RO_ι(k, Π j, B j)` into `Π j, RO_ι(k j, B j)`. -/
def rightKOrthogonalPiMulEquiv (k : ∀ j, B j)
    (hk : ∀ j, IsIdempotentElem (k j)) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    rightKOrthogonalSubsemigroup k (funext fun j ↦ (hk j).eq) ι ≃*
      ∀ j, rightKOrthogonalSubsemigroup (k j) (hk j) ι where
  toFun A j := ⟨Matrix.piEquiv A.1 j, mem_rightKOrthogonalSubsemigroup.mpr
    ((isRightKOrthogonal_pi_iff.mp (mem_rightKOrthogonalSubsemigroup.mp A.2)) j)⟩
  invFun f := ⟨Matrix.piEquiv.symm fun j ↦ (f j).1, mem_rightKOrthogonalSubsemigroup.mpr
    (isRightKOrthogonal_pi_iff.mpr fun j ↦ by
      rw [Matrix.piEquiv.apply_symm_apply]
      exact mem_rightKOrthogonalSubsemigroup.mp (f j).2)⟩
  left_inv A := Subtype.ext (Matrix.piEquiv.symm_apply_apply A.1)
  right_inv f := funext fun j ↦
    Subtype.ext (congrFun (Matrix.piEquiv.apply_symm_apply fun i ↦ (f i).1) j)
  map_mul' A B := funext fun j ↦ Subtype.ext (by
    change Matrix.piRingEquiv (A.1 * B.1) j = Matrix.piRingEquiv A.1 j * Matrix.piRingEquiv B.1 j
    rw [Matrix.piRingEquiv.map_mul, Pi.mul_apply])

/-- Semigroup isomorphism splitting `O_ι(k, Π j, B j)` into `Π j, O_ι(k j, B j)`. -/
def twoSidedKOrthogonalPiMulEquiv (k : ∀ j, B j)
    (hk : ∀ j, IsIdempotentElem (k j)) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    twoSidedKOrthogonalSubsemigroup k (funext fun j ↦ (hk j).eq) ι ≃*
      ∀ j, twoSidedKOrthogonalSubsemigroup (k j) (hk j) ι where
  toFun A j := ⟨Matrix.piEquiv A.1 j, mem_twoSidedKOrthogonalSubsemigroup.mpr
    ((isKOrthogonal_pi_iff.mp (mem_twoSidedKOrthogonalSubsemigroup.mp A.2)) j)⟩
  invFun f := ⟨Matrix.piEquiv.symm fun j ↦ (f j).1, mem_twoSidedKOrthogonalSubsemigroup.mpr
    (isKOrthogonal_pi_iff.mpr fun j ↦ by
      rw [Matrix.piEquiv.apply_symm_apply]
      exact mem_twoSidedKOrthogonalSubsemigroup.mp (f j).2)⟩
  left_inv A := Subtype.ext (Matrix.piEquiv.symm_apply_apply A.1)
  right_inv f := funext fun j ↦
    Subtype.ext (congrFun (Matrix.piEquiv.apply_symm_apply fun i ↦ (f i).1) j)
  map_mul' A B := funext fun j ↦ Subtype.ext (by
    change Matrix.piRingEquiv (A.1 * B.1) j = Matrix.piRingEquiv A.1 j * Matrix.piRingEquiv B.1 j
    rw [Matrix.piRingEquiv.map_mul, Pi.mul_apply])

/-- Group isomorphism splitting `Matrix.orthogonalGroup ι (Π j, B j)` into
`Π j, Matrix.orthogonalGroup ι (B j)`. -/
def orthogonalGroupPiMulEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix.orthogonalGroup ι (∀ j, B j) ≃* ∀ j, Matrix.orthogonalGroup ι (B j) where
  toFun A j := ⟨Matrix.piEquiv A.1 j,
    isRightKOrthogonal_one_iff.mp
      ((isRightKOrthogonal_pi_iff.mp (isRightKOrthogonal_one_iff.mpr A.2)) j)⟩
  invFun f := ⟨Matrix.piEquiv.symm fun j ↦ (f j).1,
    isRightKOrthogonal_one_iff.mp
      (isRightKOrthogonal_pi_iff.mpr fun j ↦ by
        rw [Matrix.piEquiv.apply_symm_apply]
        exact isRightKOrthogonal_one_iff.mpr (f j).2)⟩
  left_inv A := Subtype.ext (Matrix.piEquiv.symm_apply_apply A.1)
  right_inv f := funext fun j ↦
    Subtype.ext (congrFun (Matrix.piEquiv.apply_symm_apply fun i ↦ (f i).1) j)
  map_mul' A B := funext fun j ↦ Subtype.ext (by
    change Matrix.piRingEquiv (A.1 * B.1) j = Matrix.piRingEquiv A.1 j * Matrix.piRingEquiv B.1 j
    rw [Matrix.piRingEquiv.map_mul, Pi.mul_apply])

/-- Group isomorphism splitting `GL ι (Π j, B j)` into `Π j, GL ι (B j)`. -/
def glPiMulEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix.GeneralLinearGroup ι (∀ j, B j) ≃* ∀ j, Matrix.GeneralLinearGroup ι (B j) :=
  (Units.mapEquiv (Matrix.piRingEquiv (n := ι) (β := B)).toMulEquiv).trans MulEquiv.piUnits

end PiTransport

/-! ### 3. Splitting across binary product rings -/

section ProdTransport

variable {R₁ R₂' : Type*} [CommRing R₁] [CommRing R₂']

/-- A matrix over `R₁ × R₂'` is left `(k₁, k₂)`-orthogonal iff its two projections are. -/
@[simp]
theorem isLeftKOrthogonal_prod_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k₁ : R₁} {k₂ : R₂'} {A : Matrix ι ι (R₁ × R₂')} :
    IsLeftKOrthogonal (k₁, k₂) A ↔
      IsLeftKOrthogonal k₁ (A.map Prod.fst) ∧ IsLeftKOrthogonal k₂ (A.map Prod.snd) := by
  refine ⟨fun h ↦ ⟨h.map (RingHom.fst R₁ R₂'), h.map (RingHom.snd R₁ R₂')⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  rw [isLeftKOrthogonal_iff] at h₁ h₂ ⊢
  ext i j
  · by_cases hij : i = j <;>
      simpa [Matrix.mul_apply, Matrix.one_apply, Prod.fst_sum, hij] using
        congrFun (congrFun h₁ i) j
  · by_cases hij : i = j <;>
      simpa [Matrix.mul_apply, Matrix.one_apply, Prod.snd_sum, hij] using
        congrFun (congrFun h₂ i) j

/-- A matrix over `R₁ × R₂'` is right `(k₁, k₂)`-orthogonal iff its two projections are. -/
@[simp]
theorem isRightKOrthogonal_prod_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k₁ : R₁} {k₂ : R₂'} {A : Matrix ι ι (R₁ × R₂')} :
    IsRightKOrthogonal (k₁, k₂) A ↔
      IsRightKOrthogonal k₁ (A.map Prod.fst) ∧ IsRightKOrthogonal k₂ (A.map Prod.snd) := by
  refine ⟨fun h ↦ ⟨h.map (RingHom.fst R₁ R₂'), h.map (RingHom.snd R₁ R₂')⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  rw [isRightKOrthogonal_iff] at h₁ h₂ ⊢
  ext i j
  · by_cases hij : i = j <;>
      simpa [Matrix.mul_apply, Matrix.one_apply, Prod.fst_sum, hij] using
        congrFun (congrFun h₁ i) j
  · by_cases hij : i = j <;>
      simpa [Matrix.mul_apply, Matrix.one_apply, Prod.snd_sum, hij] using
        congrFun (congrFun h₂ i) j

/-- A matrix over `R₁ × R₂'` is two-sided `(k₁, k₂)`-orthogonal iff its projections are. -/
@[simp]
theorem isKOrthogonal_prod_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k₁ : R₁} {k₂ : R₂'} {A : Matrix ι ι (R₁ × R₂')} :
    IsKOrthogonal (k₁, k₂) A ↔
      IsKOrthogonal k₁ (A.map Prod.fst) ∧ IsKOrthogonal k₂ (A.map Prod.snd) := by
  simp only [isKOrthogonal_iff, isLeftKOrthogonal_prod_iff, isRightKOrthogonal_prod_iff]
  tauto

/-- Binary-product equivalence for `LO_ι((k₁, k₂), R₁ × R₂')`. -/
def leftKOrthogonalProdMulEquiv (k₁ : R₁) (k₂ : R₂')
    (hk₁ : IsIdempotentElem k₁) (hk₂ : IsIdempotentElem k₂)
    (ι : Type*) [Fintype ι] [DecidableEq ι] :
    leftKOrthogonalSubsemigroup (k₁, k₂)
        (Prod.ext hk₁.eq hk₂.eq : IsIdempotentElem (k₁, k₂)) ι ≃*
      leftKOrthogonalSubsemigroup k₁ hk₁ ι × leftKOrthogonalSubsemigroup k₂ hk₂ ι where
  toFun A :=
    (⟨A.1.map Prod.fst, mem_leftKOrthogonalSubsemigroup.mpr
        (isLeftKOrthogonal_prod_iff.mp (mem_leftKOrthogonalSubsemigroup.mp A.2)).1⟩,
     ⟨A.1.map Prod.snd, mem_leftKOrthogonalSubsemigroup.mpr
        (isLeftKOrthogonal_prod_iff.mp (mem_leftKOrthogonalSubsemigroup.mp A.2)).2⟩)
  invFun p :=
    ⟨Matrix.of fun i j ↦ (p.1.1 i j, p.2.1 i j), mem_leftKOrthogonalSubsemigroup.mpr
      (isLeftKOrthogonal_prod_iff.mpr
        ⟨mem_leftKOrthogonalSubsemigroup.mp p.1.2, mem_leftKOrthogonalSubsemigroup.mp p.2.2⟩)⟩
  left_inv _ := Subtype.ext (Matrix.ext fun _ _ ↦ Prod.mk.eta)
  right_inv _ := Prod.ext
    (Subtype.ext (Matrix.ext fun _ _ ↦ rfl))
    (Subtype.ext (Matrix.ext fun _ _ ↦ rfl))
  map_mul' A B := Prod.ext
    (Subtype.ext ((RingHom.fst R₁ R₂').mapMatrix.map_mul A.1 B.1))
    (Subtype.ext ((RingHom.snd R₁ R₂').mapMatrix.map_mul A.1 B.1))

/-- Binary-product equivalence for `RO_ι((k₁, k₂), R₁ × R₂')`. -/
def rightKOrthogonalProdMulEquiv (k₁ : R₁) (k₂ : R₂')
    (hk₁ : IsIdempotentElem k₁) (hk₂ : IsIdempotentElem k₂)
    (ι : Type*) [Fintype ι] [DecidableEq ι] :
    rightKOrthogonalSubsemigroup (k₁, k₂)
        (Prod.ext hk₁.eq hk₂.eq : IsIdempotentElem (k₁, k₂)) ι ≃*
      rightKOrthogonalSubsemigroup k₁ hk₁ ι × rightKOrthogonalSubsemigroup k₂ hk₂ ι where
  toFun A :=
    (⟨A.1.map Prod.fst, mem_rightKOrthogonalSubsemigroup.mpr
        (isRightKOrthogonal_prod_iff.mp (mem_rightKOrthogonalSubsemigroup.mp A.2)).1⟩,
     ⟨A.1.map Prod.snd, mem_rightKOrthogonalSubsemigroup.mpr
        (isRightKOrthogonal_prod_iff.mp (mem_rightKOrthogonalSubsemigroup.mp A.2)).2⟩)
  invFun p :=
    ⟨Matrix.of fun i j ↦ (p.1.1 i j, p.2.1 i j), mem_rightKOrthogonalSubsemigroup.mpr
      (isRightKOrthogonal_prod_iff.mpr
        ⟨mem_rightKOrthogonalSubsemigroup.mp p.1.2, mem_rightKOrthogonalSubsemigroup.mp p.2.2⟩)⟩
  left_inv _ := Subtype.ext (Matrix.ext fun _ _ ↦ Prod.mk.eta)
  right_inv _ := Prod.ext
    (Subtype.ext (Matrix.ext fun _ _ ↦ rfl))
    (Subtype.ext (Matrix.ext fun _ _ ↦ rfl))
  map_mul' A B := Prod.ext
    (Subtype.ext ((RingHom.fst R₁ R₂').mapMatrix.map_mul A.1 B.1))
    (Subtype.ext ((RingHom.snd R₁ R₂').mapMatrix.map_mul A.1 B.1))

/-- Binary-product equivalence for `O_ι((k₁, k₂), R₁ × R₂')`. -/
def twoSidedKOrthogonalProdMulEquiv (k₁ : R₁) (k₂ : R₂')
    (hk₁ : IsIdempotentElem k₁) (hk₂ : IsIdempotentElem k₂)
    (ι : Type*) [Fintype ι] [DecidableEq ι] :
    twoSidedKOrthogonalSubsemigroup (k₁, k₂)
        (Prod.ext hk₁.eq hk₂.eq : IsIdempotentElem (k₁, k₂)) ι ≃*
      twoSidedKOrthogonalSubsemigroup k₁ hk₁ ι × twoSidedKOrthogonalSubsemigroup k₂ hk₂ ι where
  toFun A :=
    (⟨A.1.map Prod.fst, mem_twoSidedKOrthogonalSubsemigroup.mpr
        (isKOrthogonal_prod_iff.mp (mem_twoSidedKOrthogonalSubsemigroup.mp A.2)).1⟩,
     ⟨A.1.map Prod.snd, mem_twoSidedKOrthogonalSubsemigroup.mpr
        (isKOrthogonal_prod_iff.mp (mem_twoSidedKOrthogonalSubsemigroup.mp A.2)).2⟩)
  invFun p :=
    ⟨Matrix.of fun i j ↦ (p.1.1 i j, p.2.1 i j), mem_twoSidedKOrthogonalSubsemigroup.mpr
      (isKOrthogonal_prod_iff.mpr
        ⟨mem_twoSidedKOrthogonalSubsemigroup.mp p.1.2,
          mem_twoSidedKOrthogonalSubsemigroup.mp p.2.2⟩)⟩
  left_inv _ := Subtype.ext (Matrix.ext fun _ _ ↦ Prod.mk.eta)
  right_inv _ := Prod.ext
    (Subtype.ext (Matrix.ext fun _ _ ↦ rfl))
    (Subtype.ext (Matrix.ext fun _ _ ↦ rfl))
  map_mul' A B := Prod.ext
    (Subtype.ext ((RingHom.fst R₁ R₂').mapMatrix.map_mul A.1 B.1))
    (Subtype.ext ((RingHom.snd R₁ R₂').mapMatrix.map_mul A.1 B.1))

/-- Binary-product group isomorphism for `Matrix.orthogonalGroup ι (R₁ × R₂')`. -/
def orthogonalGroupProdMulEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix.orthogonalGroup ι (R₁ × R₂') ≃*
      Matrix.orthogonalGroup ι R₁ × Matrix.orthogonalGroup ι R₂' where
  toFun A :=
    (⟨A.1.map Prod.fst, isRightKOrthogonal_one_iff.mp
        (isRightKOrthogonal_prod_iff.mp (isRightKOrthogonal_one_iff.mpr A.2)).1⟩,
     ⟨A.1.map Prod.snd, isRightKOrthogonal_one_iff.mp
        (isRightKOrthogonal_prod_iff.mp (isRightKOrthogonal_one_iff.mpr A.2)).2⟩)
  invFun p :=
    ⟨Matrix.of fun i j ↦ (p.1.1 i j, p.2.1 i j),
      isRightKOrthogonal_one_iff.mp
        (isRightKOrthogonal_prod_iff.mpr
          ⟨isRightKOrthogonal_one_iff.mpr p.1.2,
            isRightKOrthogonal_one_iff.mpr p.2.2⟩)⟩
  left_inv _ := Subtype.ext (Matrix.ext fun _ _ ↦ Prod.mk.eta)
  right_inv _ := Prod.ext
    (Subtype.ext (Matrix.ext fun _ _ ↦ rfl))
    (Subtype.ext (Matrix.ext fun _ _ ↦ rfl))
  map_mul' A B := Prod.ext
    (Subtype.ext ((RingHom.fst R₁ R₂').mapMatrix.map_mul A.1 B.1))
    (Subtype.ext ((RingHom.snd R₁ R₂').mapMatrix.map_mul A.1 B.1))

/-- Binary-product group isomorphism for `GL ι (R₁ × R₂')`. -/
def glProdMulEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix.GeneralLinearGroup ι (R₁ × R₂') ≃*
      Matrix.GeneralLinearGroup ι R₁ × Matrix.GeneralLinearGroup ι R₂' where
  toFun g := (Matrix.GeneralLinearGroup.map (RingHom.fst R₁ R₂') g,
    Matrix.GeneralLinearGroup.map (RingHom.snd R₁ R₂') g)
  invFun p :=
    { val := Matrix.of fun i j ↦ (p.1.1 i j, p.2.1 i j)
      inv := Matrix.of fun i j ↦ ((p.1⁻¹).1 i j, (p.2⁻¹).1 i j)
      val_inv := by
        ext i j
        · by_cases hij : i = j <;>
            simpa [Matrix.mul_apply, Matrix.one_apply, Prod.fst_sum, hij] using
              congrFun (congrFun p.1.val_inv i) j
        · by_cases hij : i = j <;>
            simpa [Matrix.mul_apply, Matrix.one_apply, Prod.snd_sum, hij] using
              congrFun (congrFun p.2.val_inv i) j
      inv_val := by
        ext i j
        · by_cases hij : i = j <;>
            simpa [Matrix.mul_apply, Matrix.one_apply, Prod.fst_sum, hij] using
              congrFun (congrFun p.1.inv_val i) j
        · by_cases hij : i = j <;>
            simpa [Matrix.mul_apply, Matrix.one_apply, Prod.snd_sum, hij] using
              congrFun (congrFun p.2.inv_val i) j }
  left_inv _ := Matrix.GeneralLinearGroup.ext fun _ _ ↦ Prod.mk.eta
  right_inv _ := Prod.ext
    (Matrix.GeneralLinearGroup.ext fun _ _ ↦ rfl)
    (Matrix.GeneralLinearGroup.ext fun _ _ ↦ rfl)
  map_mul' g₁ g₂ := Prod.ext (map_mul _ g₁ g₂) (map_mul _ g₁ g₂)

end ProdTransport

/-! ### 4. Quadratic semi-local rings `R₂`, `R + vR` (`v² = v`), and `R + vR` (`v² = 1`) -/

section QuadraticExtensions

/-- The four-element Boolean ring `R₂ = F₂ + v F₂` (`v² = v`), modeled canonically as
`QuadraticAlgebra (ZMod 2) 0 1`. -/
abbrev R2 : Type := QuadraticAlgebra (ZMod 2) 0 1

/-- The distinguished generator `v` of `R2` satisfying `v² = v`. -/
def R2.v : R2 := QuadraticAlgebra.omega

theorem R2.v_eq_omega : R2.v = (QuadraticAlgebra.omega : R2) := by
  simp [R2.v]

@[simp]
theorem R2.v_mul_v : R2.v * R2.v = R2.v := by
  ext <;> simp [R2.v, QuadraticAlgebra.omega_mul_omega_eq_mk]

/-- `R2` is a Boolean ring (`x * x = x` for all `x`). -/
instance instBooleanRingR2 : BooleanRing R2 where
  isIdempotentElem x := by
    rw [IsIdempotentElem]
    rcases x with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> decide

/-- `R2` is finite (has 4 elements). -/
instance instFintypeR2 : Fintype R2 :=
  Fintype.ofEquiv (ZMod 2 × ZMod 2) (QuadraticAlgebra.equivProd 0 1).symm

@[simp]
theorem card_R2 : Fintype.card R2 = 4 := by
  rw [Fintype.card_congr (QuadraticAlgebra.equivProd (0 : ZMod 2) 1)]
  decide

/-- Canonical ring isomorphism `QuadraticAlgebra R 0 1 ≃+* R × R` given by
`a + v b ↦ (a + b, a)`. -/
def splitIdempotentRingEquiv (R : Type*) [CommRing R] :
    QuadraticAlgebra R 0 1 ≃+* R × R :=
  (QuadraticAlgebra.algEquivProdOfIdempotent (R := R)).toRingEquiv

@[simp]
theorem splitIdempotentRingEquiv_apply {R : Type*} [CommRing R] (z : QuadraticAlgebra R 0 1) :
    splitIdempotentRingEquiv R z = (z.re + z.im, z.re) := by
  simp [splitIdempotentRingEquiv]

@[simp]
theorem splitIdempotentRingEquiv_symm_apply {R : Type*} [CommRing R] (p : R × R) :
    (splitIdempotentRingEquiv R).symm p = ⟨p.2, p.1 - p.2⟩ := by
  simp [splitIdempotentRingEquiv]

/-- Canonical ring isomorphism `R2 ≃+* ZMod 2 × ZMod 2` given by `a + v b ↦ (a + b, a)`. -/
def r2EquivZMod2Prod : R2 ≃+* ZMod 2 × ZMod 2 :=
  splitIdempotentRingEquiv (ZMod 2)

@[simp]
theorem r2EquivZMod2Prod_apply (z : R2) :
    r2EquivZMod2Prod z = (z.re + z.im, z.re) :=
  splitIdempotentRingEquiv_apply z

@[simp]
theorem r2EquivZMod2Prod_symm_apply (p : ZMod 2 × ZMod 2) :
    r2EquivZMod2Prod.symm p = ⟨p.2, p.1 - p.2⟩ :=
  splitIdempotentRingEquiv_symm_apply p

/-- Canonical ring isomorphism `QuadraticAlgebra R 1 0 ≃+* R × R` when `2` is invertible, given by
`a + v b ↦ (a - b, a + b)`. -/
noncomputable def splitUnitSquareRingEquiv (R : Type*) [CommRing R] [Invertible (2 : R)] :
    QuadraticAlgebra R 1 0 ≃+* R × R :=
  (QuadraticAlgebra.algEquivProdOfSq (1 : Rˣ) (by simp)).toRingEquiv.trans RingEquiv.prodComm

@[simp]
theorem splitUnitSquareRingEquiv_apply {R : Type*} [CommRing R] [Invertible (2 : R)]
    (z : QuadraticAlgebra R 1 0) :
    splitUnitSquareRingEquiv R z = (z.re - z.im, z.re + z.im) := by
  simp [splitUnitSquareRingEquiv, sub_eq_add_neg]

end QuadraticExtensions

end Papers.arxiv_2103_05592
