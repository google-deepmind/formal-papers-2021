module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohit Agrawal, Kapil Ahuja, Marc C.
   Steinbach, Thomas Wick, "SABMIS: Sparse approximation based blind multi-image steganography
   scheme", arXiv:2110.11418, https://arxiv.org/abs/2110.11418. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Image Transforms, 2D DCT-II, Zig-Zag Scanning, and Linear Measurements for SABMIS

Formalizes the deterministic image-processing transforms of Section 2 of
*SABMIS: Sparse Approximation based Blind Multi-Image Steganography Scheme* (`arXiv:2110.11418`):

- Four-way cover image sub-sampling and inverse sub-sampling (Section 2.1, Equations (1a)–(1d),
  `eq:sampling`–`eq:sampling_eq4`; Sections 2.2–2.3).
- Block partitioning and column-wise block assembly (Sections 2.1–2.3).
- Orthonormal 1D and 2D Discrete Cosine Transform (DCT-II) and Inverse DCT (IDCT) (Equations (2),
  (5), and (6), `eq:propose sparsification SABMIS`, `eq:SABMIS_IDCT`), including exact
  orthogonality, invertibility, and 2D Parseval energy conservation.
- Canonical anti-diagonal zig-zag scanning bijection for $b \times b$ blocks (Section 2.1,
  Figure 2, `fig:zigzag scanning order`).
- Splitting of sparse vectors into large/small frequency groups and linear measurement projection
  $y_i = [s_{i,u}; \Phi s_{i,v}]$ (Equations (3) and (7), `eq: propose measurements SABMIS`).

## Main definitions

- `subsample`, `inverseSubsample`, `subsampleIndexEquiv`, `subsampleLinearEquiv`
- `blockPartition`, `blockAssemble`, `blockIndexEquiv`, `blockLinearEquiv`
- `dctWeight`, `dctMatrix`, `dct2D`, `idct2D`
- `zigZagKey`, `zigZagEquiv`, `zigZagVec`, `invZigZagVec`
- `splitVecLeft`, `splitVecRight`, `concatVec`, `projectMeasurements`, `IsColNormalized`

## Main results

- `inverseSubsample_subsample`, `subsample_inverseSubsample`, `subsample_sum`
- `blockAssemble_blockPartition`, `blockPartition_blockAssemble`, `blockPartition_sum`
- `dctMatrix_mul_transpose`, `transpose_mul_dctMatrix`, `idct2D_dct2D`, `dct2D_idct2D`,
  `dct2D_sum_sq`, `dct2D_sub_sum_sq`
- `zigZagEquiv_strictMono`, `zigZagEquiv_zero`, `invZigZagVec_zigZagVec`,
  `zigZagVec_invZigZagVec`, `zigZagVec_sum_sq`
- `projectMeasurements_injective`
-/

public section

namespace Papers.arxiv_2110_11418

open scoped Matrix

section Subsampling

variable {h : ℕ}

/-- Four-way sub-sampling index bijection between `(sub-image index, row, col)` and pixel
coordinates in a `(2 * h) × (2 * h)` cover image (Section 2.1, Equations (1a)–(1d)). -/
def subsampleIndexEquiv (h : ℕ) : Fin 4 × Fin h × Fin h ≃ Fin (2 * h) × Fin (2 * h) where
  toFun p :=
    (⟨2 * p.2.1.val + p.1.val % 2, by omega⟩, ⟨2 * p.2.2.val + p.1.val / 2, by omega⟩)
  invFun q :=
    (⟨q.1.val % 2 + 2 * (q.2.val % 2), by omega⟩,
      ⟨q.1.val / 2, by omega⟩, ⟨q.2.val / 2, by omega⟩)
  left_inv p := by
    rcases p with ⟨⟨k, hk⟩, ⟨i, hi⟩, ⟨j, hj⟩⟩
    ext <;> dsimp <;> omega
  right_inv q := by
    rcases q with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    ext <;> dsimp <;> omega

/-- Four-way cover image sub-sampling (Section 2.1, Equations (1a)–(1d), `eq:sampling`):
splits a `(2 * h) × (2 * h)` cover image into four `h × h` sub-images `CI^1, CI^2, CI^3, CI^4`
indexed by `Fin 4`. -/
def subsample (I : Matrix (Fin (2 * h)) (Fin (2 * h)) ℝ) :
    Fin 4 → Matrix (Fin h) (Fin h) ℝ :=
  fun k ↦ Matrix.of fun i j ↦
    I ⟨2 * i.val + k.val % 2, by omega⟩ ⟨2 * j.val + k.val / 2, by omega⟩

/-- Inverse four-way sub-sampling (Section 2.2, `Subsec:L1SABMIS_StegoImageConstruction`):
interleaves four `h × h` sub-images back into a `(2 * h) × (2 * h)` image. -/
def inverseSubsample (S : Fin 4 → Matrix (Fin h) (Fin h) ℝ) :
    Matrix (Fin (2 * h)) (Fin (2 * h)) ℝ :=
  Matrix.of fun u v ↦
    S ⟨u.val % 2 + 2 * (v.val % 2), by omega⟩ ⟨u.val / 2, by omega⟩ ⟨v.val / 2, by omega⟩

/-- Equation (1a): `CI^1(n₁, n₂) = CI(2n₁ - 1, 2n₂ - 1)` in 0-based indexing `(2i, 2j)`. -/
@[simp]
theorem subsample_zero (I : Matrix (Fin (2 * h)) (Fin (2 * h)) ℝ) (i j : Fin h) :
    subsample I 0 i j = I ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩ := by
  simp [subsample]

/-- Equation (1b): `CI^2(n₁, n₂) = CI(2n₁, 2n₂ - 1)` in 0-based indexing `(2i + 1, 2j)`. -/
@[simp]
theorem subsample_one (I : Matrix (Fin (2 * h)) (Fin (2 * h)) ℝ) (i j : Fin h) :
    subsample I 1 i j = I ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩ := by
  simp [subsample]

/-- Equation (1c): `CI^3(n₁, n₂) = CI(2n₁ - 1, 2n₂)` in 0-based indexing `(2i, 2j + 1)`. -/
@[simp]
theorem subsample_two (I : Matrix (Fin (2 * h)) (Fin (2 * h)) ℝ) (i j : Fin h) :
    subsample I 2 i j = I ⟨2 * i.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩ := by
  simp [subsample]

/-- Equation (1d): `CI^4(n₁, n₂) = CI(2n₁, 2n₂)` in 0-based indexing `(2i + 1, 2j + 1)`. -/
@[simp]
theorem subsample_three (I : Matrix (Fin (2 * h)) (Fin (2 * h)) ℝ) (i j : Fin h) :
    subsample I 3 i j = I ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val + 1, by omega⟩ := by
  simp [subsample]

/-- Inverse sub-sampling recovers any cover image from its four sub-images. -/
@[simp]
theorem inverseSubsample_subsample (I : Matrix (Fin (2 * h)) (Fin (2 * h)) ℝ) :
    inverseSubsample (subsample I) = I := by
  ext u v
  simp only [inverseSubsample, subsample, Matrix.of_apply]
  congr 1 <;> ext <;> dsimp <;> omega

/-- Sub-sampling recovers any quadruple of sub-images after inverse sub-sampling. -/
@[simp]
theorem subsample_inverseSubsample (S : Fin 4 → Matrix (Fin h) (Fin h) ℝ) :
    subsample (inverseSubsample S) = S := by
  funext k
  ext i j
  simp only [subsample, inverseSubsample, Matrix.of_apply]
  have hk : (2 * i.val + k.val % 2) % 2 + 2 * ((2 * j.val + k.val / 2) % 2) = k.val := by omega
  have hi : (2 * i.val + k.val % 2) / 2 = i.val := by omega
  have hj : (2 * j.val + k.val / 2) / 2 = j.val := by omega
  have hkf : (⟨(2 * i.val + k.val % 2) % 2 + 2 * ((2 * j.val + k.val / 2) % 2), by omega⟩ :
      Fin 4) = k := Fin.ext hk
  have hif : (⟨(2 * i.val + k.val % 2) / 2, by omega⟩ : Fin h) = i := Fin.ext hi
  have hjf : (⟨(2 * j.val + k.val / 2) / 2, by omega⟩ : Fin h) = j := Fin.ext hj
  rw [hkf, hif, hjf]

/-- Four-way sub-sampling is a linear equivalence between `(2 * h) × (2 * h)` images and
quadruples of `h × h` sub-images. -/
def subsampleLinearEquiv (h : ℕ) :
    Matrix (Fin (2 * h)) (Fin (2 * h)) ℝ ≃ₗ[ℝ] (Fin 4 → Matrix (Fin h) (Fin h) ℝ) where
  toFun := subsample
  invFun := inverseSubsample
  left_inv := inverseSubsample_subsample
  right_inv := subsample_inverseSubsample
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Any pixelwise sum over a cover image equals the sum over its four sub-images. -/
theorem subsample_sum (I : Matrix (Fin (2 * h)) (Fin (2 * h)) ℝ) (f : ℝ → ℝ) :
    ∑ k : Fin 4, ∑ i : Fin h, ∑ j : Fin h, f (subsample I k i j) =
      ∑ u : Fin (2 * h), ∑ v : Fin (2 * h), f (I u v) := by
  have h1 :
      ∑ k : Fin 4, ∑ i : Fin h, ∑ j : Fin h, f (subsample I k i j) =
        ∑ p : Fin 4 × Fin h × Fin h,
          f (I (subsampleIndexEquiv h p).1 (subsampleIndexEquiv h p).2) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fintype.sum_prod_type]
    rfl
  rw [h1, Equiv.sum_comp (subsampleIndexEquiv h) (fun q ↦ f (I q.1 q.2)), Fintype.sum_prod_type]

/-- Pixelwise difference-of-squares energy decomposes additively across the four sub-images. -/
theorem subsample_sub_sum_sq (I SI : Matrix (Fin (2 * h)) (Fin (2 * h)) ℝ) :
    ∑ k : Fin 4, ∑ i : Fin h, ∑ j : Fin h, (subsample I k i j - subsample SI k i j) ^ 2 =
      ∑ u : Fin (2 * h), ∑ v : Fin (2 * h), (I u v - SI u v) ^ 2 := by
  simpa [subsample] using subsample_sum (I - SI) (fun x ↦ x ^ 2)

end Subsampling

section BlockPartition

variable {q b : ℕ}

private lemma block_coord_lt {q b : ℕ} (idx : Fin (q * q)) (r : Fin b) :
    (idx.val % q) * b + r.val < q * b := by
  have hq : 0 < q := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt idx.isLt)
  have hmod : idx.val % q + 1 ≤ q := Nat.mod_lt idx.val hq
  calc
    (idx.val % q) * b + r.val < (idx.val % q) * b + b := Nat.add_lt_add_left r.isLt _
    _ = (idx.val % q + 1) * b := by ring
    _ ≤ q * b := Nat.mul_le_mul_right b hmod

private lemma block_col_coord_lt {q b : ℕ} (idx : Fin (q * q)) (c : Fin b) :
    (idx.val / q) * b + c.val < q * b := by
  have hq : 0 < q := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt idx.isLt)
  have hdiv : idx.val / q + 1 ≤ q := (Nat.div_lt_iff_lt_mul hq).mpr idx.isLt
  calc
    (idx.val / q) * b + c.val < (idx.val / q) * b + b := Nat.add_lt_add_left c.isLt _
    _ = (idx.val / q + 1) * b := by ring
    _ ≤ q * b := Nat.mul_le_mul_right b hdiv

private lemma block_idx_lt {q b : ℕ} (u v : Fin (q * b)) :
    u.val / b + q * (v.val / b) < q * q := by
  have hb : 0 < b := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt u.isLt)
  have hu : u.val / b < q := (Nat.div_lt_iff_lt_mul hb).mpr u.isLt
  have hv : v.val / b + 1 ≤ q := (Nat.div_lt_iff_lt_mul hb).mpr v.isLt
  calc
    u.val / b + q * (v.val / b) < q + q * (v.val / b) := Nat.add_lt_add_right hu _
    _ = q * (v.val / b + 1) := by ring
    _ ≤ q * q := Nat.mul_le_mul_left q hv

/-- Bijection between column-wise `(block index, local row, local col)` and global pixel
coordinates in a `(q * b) × (q * b)` image (Sections 2.1–2.3). -/
def blockIndexEquiv (q b : ℕ) : Fin (q * q) × Fin b × Fin b ≃ Fin (q * b) × Fin (q * b) where
  toFun p :=
    (⟨(p.1.val % q) * b + p.2.1.val, block_coord_lt p.1 p.2.1⟩,
      ⟨(p.1.val / q) * b + p.2.2.val, block_col_coord_lt p.1 p.2.2⟩)
  invFun s :=
    (⟨s.1.val / b + q * (s.2.val / b), block_idx_lt s.1 s.2⟩,
      ⟨s.1.val % b, Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt s.1.isLt))⟩,
      ⟨s.2.val % b, Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt s.2.isLt))⟩)
  left_inv p := by
    rcases p with ⟨idx, r, c⟩
    have hb : 0 < b := Nat.zero_lt_of_lt r.isLt
    have hq : 0 < q := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt idx.isLt)
    have hrdiv : ((idx.val % q) * b + r.val) / b = idx.val % q := by
      rw [Nat.mul_comm (idx.val % q) b, Nat.mul_add_div hb, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
    have hcdiv : ((idx.val / q) * b + c.val) / b = idx.val / q := by
      rw [Nat.mul_comm (idx.val / q) b, Nat.mul_add_div hb, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
    have hrmod : ((idx.val % q) * b + r.val) % b = r.val := by
      rw [Nat.mul_comm (idx.val % q) b, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    have hcmod : ((idx.val / q) * b + c.val) % b = c.val := by
      rw [Nat.mul_comm (idx.val / q) b, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
    ext
    · dsimp
      rw [hrdiv, hcdiv, Nat.add_comm, Nat.div_add_mod]
    · exact hrmod
    · exact hcmod
  right_inv s := by
    rcases s with ⟨u, v⟩
    have hb : 0 < b := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt u.isLt)
    have hu : u.val / b < q := (Nat.div_lt_iff_lt_mul hb).mpr u.isLt
    have hq : 0 < q := Nat.zero_lt_of_lt hu
    have hmod : (u.val / b + q * (v.val / b)) % q = u.val / b := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
    have hdiv : (u.val / b + q * (v.val / b)) / q = v.val / b := by
      rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hu, Nat.zero_add]
    ext
    · dsimp
      rw [hmod, Nat.mul_comm, Nat.div_add_mod]
    · dsimp
      rw [hdiv, Nat.mul_comm, Nat.div_add_mod]

/-- Partition a `(q * b) × (q * b)` image into `q * q` column-wise ordered `b × b` blocks
(Sections 2.1 and 2.3). -/
def blockPartition (A : Matrix (Fin (q * b)) (Fin (q * b)) ℝ) :
    Fin (q * q) → Matrix (Fin b) (Fin b) ℝ :=
  fun idx ↦ Matrix.of fun r c ↦
    A (blockIndexEquiv q b (idx, r, c)).1 (blockIndexEquiv q b (idx, r, c)).2

/-- Assemble `q * q` column-wise ordered `b × b` blocks into a `(q * b) × (q * b)` image
(Sections 2.2 and 2.3). -/
def blockAssemble (B : Fin (q * q) → Matrix (Fin b) (Fin b) ℝ) :
    Matrix (Fin (q * b)) (Fin (q * b)) ℝ :=
  Matrix.of fun u v ↦
    let p := (blockIndexEquiv q b).symm (u, v)
    B p.1 p.2.1 p.2.2

/-- Assembling partitioned blocks recovers the original image. -/
@[simp]
theorem blockAssemble_blockPartition (A : Matrix (Fin (q * b)) (Fin (q * b)) ℝ) :
    blockAssemble (blockPartition A) = A := by
  ext u v
  simp [blockAssemble, blockPartition]

/-- Partitioning assembled blocks recovers the original block sequence. -/
@[simp]
theorem blockPartition_blockAssemble (B : Fin (q * q) → Matrix (Fin b) (Fin b) ℝ) :
    blockPartition (blockAssemble B) = B := by
  funext idx
  ext r c
  simp [blockPartition, blockAssemble]

/-- Block partitioning is a linear equivalence between `(q * b) × (q * b)` images and
`q * q`-tuples of `b × b` blocks. -/
def blockLinearEquiv (q b : ℕ) :
    Matrix (Fin (q * b)) (Fin (q * b)) ℝ ≃ₗ[ℝ] (Fin (q * q) → Matrix (Fin b) (Fin b) ℝ) where
  toFun := blockPartition
  invFun := blockAssemble
  left_inv := blockAssemble_blockPartition
  right_inv := blockPartition_blockAssemble
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Any pixelwise sum over a `(q * b) × (q * b)` image equals the sum over its `b × b` blocks. -/
theorem blockPartition_sum (A : Matrix (Fin (q * b)) (Fin (q * b)) ℝ) (f : ℝ → ℝ) :
    ∑ idx : Fin (q * q), ∑ r : Fin b, ∑ c : Fin b, f (blockPartition A idx r c) =
      ∑ u : Fin (q * b), ∑ v : Fin (q * b), f (A u v) := by
  have h1 :
      ∑ idx : Fin (q * q), ∑ r : Fin b, ∑ c : Fin b, f (blockPartition A idx r c) =
        ∑ p : Fin (q * q) × Fin b × Fin b,
          f (A (blockIndexEquiv q b p).1 (blockIndexEquiv q b p).2) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [Fintype.sum_prod_type]
    rfl
  rw [h1, Equiv.sum_comp (blockIndexEquiv q b) (fun s ↦ f (A s.1 s.2)), Fintype.sum_prod_type]

/-- Number of `b × b` blocks in each sub-image of a `(2 * q * b) × (2 * q * b)` cover image:
`r^2 / (4 * b^2) = q^2` (Section 2.1). -/
theorem cover_subimage_block_count {q b : ℕ} (hb : 0 < b) :
    (2 * q * b) ^ 2 / (4 * b ^ 2) = q * q := by
  have hnum : (2 * q * b) ^ 2 = (q * q) * (4 * b ^ 2) := by ring
  rw [hnum, Nat.mul_div_cancel _ (by positivity)]

end BlockPartition

section DCT

/-- Orthonormal 1D DCT-II normalization weight: `√(1 / b)` at `u = 0` and `√(2 / b)` for
`u > 0`. -/
noncomputable def dctWeight (b : ℕ) (u : Fin b) : ℝ :=
  if u.val = 0 then Real.sqrt (1 / (b : ℝ)) else Real.sqrt (2 / (b : ℝ))

/-- Orthonormal 1D DCT-II matrix of size `b × b` (Section 2.1, Equation (2)):
`(C_b)_{u, n} = α_b(u) cos(π (2n + 1) u / (2b))`. -/
noncomputable def dctMatrix (b : ℕ) : Matrix (Fin b) (Fin b) ℝ :=
  Matrix.of fun u n ↦
    dctWeight b u * Real.cos (Real.pi * (2 * (n.val : ℝ) + 1) * (u.val : ℝ) / (2 * (b : ℝ)))

private lemma sum_cos_odd_mul_eq_zero {b : ℕ} (hb : 0 < b) {k : ℤ}
    (hk0 : k ≠ 0) (hklt : |k| < 2 * (b : ℤ)) :
    ∑ n : Fin b, Real.cos (Real.pi * (2 * (n.val : ℝ) + 1) * (k : ℝ) / (2 * (b : ℝ))) = 0 := by
  set θ : ℝ := Real.pi * (k : ℝ) / (2 * (b : ℝ))
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hsin_ne : Real.sin θ ≠ 0 := by
    have hkltR : |(k : ℝ)| < 2 * (b : ℝ) := by exact_mod_cast hklt
    rcases lt_or_gt_of_ne hk0 with hkneg | hkpos
    · have hknegR : (k : ℝ) < 0 := Int.cast_lt_zero.mpr hkneg
      have hpos : 0 < -θ := by
        dsimp only [θ]
        rw [← neg_div, ← mul_neg]
        exact div_pos (mul_pos Real.pi_pos (neg_pos.mpr hknegR)) (by positivity)
      have hlt : -θ < Real.pi := by
        dsimp only [θ]
        rw [← neg_div, ← mul_neg, div_lt_iff₀ (by positivity)]
        have hnk : -(k : ℝ) < 2 * (b : ℝ) := by
          simpa [abs_of_neg hknegR] using hkltR
        nlinarith [Real.pi_pos]
      have hsin_pos : 0 < Real.sin (-θ) := Real.sin_pos_of_pos_of_lt_pi hpos hlt
      rw [Real.sin_neg] at hsin_pos
      linarith
    · have hkposR : 0 < (k : ℝ) := Int.cast_pos.mpr hkpos
      have hpos : 0 < θ := div_pos (mul_pos Real.pi_pos hkposR) (by positivity)
      have hlt : θ < Real.pi := by
        dsimp only [θ]
        rw [div_lt_iff₀ (by positivity)]
        have hpk : (k : ℝ) < 2 * (b : ℝ) := by
          simpa [abs_of_pos hkposR] using hkltR
        nlinarith [Real.pi_pos]
      exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'
  have hmul :
      2 * Real.sin θ *
          ∑ n : Fin b, Real.cos (Real.pi * (2 * (n.val : ℝ) + 1) * (k : ℝ) / (2 * (b : ℝ))) = 0 :=
    by
    rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range
      (f := fun n ↦ 2 * Real.sin θ *
        Real.cos (Real.pi * (2 * (n : ℝ) + 1) * (k : ℝ) / (2 * (b : ℝ))))]
    have hterm : ∀ n : ℕ,
        2 * Real.sin θ * Real.cos (Real.pi * (2 * (n : ℝ) + 1) * (k : ℝ) / (2 * (b : ℝ))) =
          Real.sin (2 * ((n + 1 : ℕ) : ℝ) * θ) - Real.sin (2 * (n : ℝ) * θ) := by
      intro n
      have harg : Real.pi * (2 * (n : ℝ) + 1) * (k : ℝ) / (2 * (b : ℝ)) =
          (2 * (n : ℝ) + 1) * θ := by
        dsimp only [θ]; ring
      have h1 : 2 * ((n + 1 : ℕ) : ℝ) * θ = (2 * (n : ℝ) + 1) * θ + θ := by
        push_cast; ring
      have h2 : 2 * (n : ℝ) * θ = (2 * (n : ℝ) + 1) * θ - θ := by ring
      rw [harg, h1, h2, Real.sin_add, Real.sin_sub]
      ring
    simp_rw [hterm]
    rw [Finset.sum_range_sub (fun n ↦ Real.sin (2 * (n : ℝ) * θ)) b]
    have htop : 2 * (b : ℝ) * θ = (k : ℝ) * Real.pi := by
      dsimp only [θ]
      field_simp [hbR.ne']
    rw [htop, Real.sin_int_mul_pi]
    simp
  rcases mul_eq_zero.mp hmul with h2sin | hsum
  · exfalso
    exact hsin_ne ((mul_eq_zero.mp h2sin).resolve_left two_ne_zero)
  · exact hsum

/-- Orthogonality of the 1D DCT-II matrix: `C_b C_bᵀ = I_b`. -/
theorem dctMatrix_mul_transpose (b : ℕ) : dctMatrix b * (dctMatrix b)ᵀ = 1 := by
  ext u v
  have hb : 0 < b := Nat.zero_lt_of_lt u.isLt
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dctMatrix, Matrix.of_apply,
    Matrix.one_apply]
  have hfactor :
      ∑ n : Fin b,
          dctWeight b u *
              Real.cos (Real.pi * (2 * (n.val : ℝ) + 1) * (u.val : ℝ) / (2 * (b : ℝ))) *
            (dctWeight b v *
              Real.cos (Real.pi * (2 * (n.val : ℝ) + 1) * (v.val : ℝ) / (2 * (b : ℝ)))) =
        (dctWeight b u * dctWeight b v / 2) *
          (∑ n : Fin b,
              Real.cos
                (Real.pi * (2 * (n.val : ℝ) + 1) * (((u.val : ℤ) - (v.val : ℤ) : ℤ) : ℝ) /
                  (2 * (b : ℝ))) +
            ∑ n : Fin b,
              Real.cos
                (Real.pi * (2 * (n.val : ℝ) + 1) * (((u.val : ℤ) + (v.val : ℤ) : ℤ) : ℝ) /
                  (2 * (b : ℝ)))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    set a := Real.pi * (2 * (n.val : ℝ) + 1) * (u.val : ℝ) / (2 * (b : ℝ))
    set c := Real.pi * (2 * (n.val : ℝ) + 1) * (v.val : ℝ) / (2 * (b : ℝ))
    have hsub : Real.pi * (2 * (n.val : ℝ) + 1) * (((u.val : ℤ) - (v.val : ℤ) : ℤ) : ℝ) /
        (2 * (b : ℝ)) = a - c := by
      dsimp only [a, c]; push_cast; ring
    have hadd : Real.pi * (2 * (n.val : ℝ) + 1) * (((u.val : ℤ) + (v.val : ℤ) : ℤ) : ℝ) /
        (2 * (b : ℝ)) = a + c := by
      dsimp only [a, c]; push_cast; ring
    rw [hsub, hadd, Real.cos_sub, Real.cos_add]
    ring
  rw [hfactor]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, sub_self, Int.cast_zero, mul_zero, zero_div, Real.cos_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    by_cases hu0 : u.val = 0
    · simp only [hu0, Nat.cast_zero, add_zero, Int.cast_zero, mul_zero, zero_div, Real.cos_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, dctWeight,
        ↓reduceIte]
      rw [Real.mul_self_sqrt (by positivity)]
      field_simp [hbR.ne']
      ring
    · have hsum_add :
          ∑ n : Fin b,
              Real.cos
                (Real.pi * (2 * (n.val : ℝ) + 1) * (((u.val : ℤ) + (u.val : ℤ) : ℤ) : ℝ) /
                  (2 * (b : ℝ))) = 0 := by
        apply sum_cos_odd_mul_eq_zero hb
        · omega
        · have hu_lt : (u.val : ℤ) < (b : ℤ) := Int.ofNat_lt.mpr u.isLt
          rw [abs_of_nonneg (by omega)]
          omega
      rw [hsum_add, add_zero, dctWeight]
      simp only [hu0, ↓reduceIte]
      rw [Real.mul_self_sqrt (by positivity)]
      field_simp [hbR.ne']
  · simp only [huv, ↓reduceIte]
    have hne_val : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
    have hsum_sub :
        ∑ n : Fin b,
            Real.cos
              (Real.pi * (2 * (n.val : ℝ) + 1) * (((u.val : ℤ) - (v.val : ℤ) : ℤ) : ℝ) /
                (2 * (b : ℝ))) = 0 := by
      apply sum_cos_odd_mul_eq_zero hb
      · omega
      · have hu_lt : (u.val : ℤ) < (b : ℤ) := Int.ofNat_lt.mpr u.isLt
        have hv_lt : (v.val : ℤ) < (b : ℤ) := Int.ofNat_lt.mpr v.isLt
        rw [abs_lt]
        omega
    have hsum_add :
        ∑ n : Fin b,
            Real.cos
              (Real.pi * (2 * (n.val : ℝ) + 1) * (((u.val : ℤ) + (v.val : ℤ) : ℤ) : ℝ) /
                (2 * (b : ℝ))) = 0 := by
      apply sum_cos_odd_mul_eq_zero hb
      · omega
      · have hu_lt : (u.val : ℤ) < (b : ℤ) := Int.ofNat_lt.mpr u.isLt
        have hv_lt : (v.val : ℤ) < (b : ℤ) := Int.ofNat_lt.mpr v.isLt
        rw [abs_of_nonneg (by omega)]
        omega
    rw [hsum_sub, hsum_add, add_zero, mul_zero]

/-- Transpose orthogonality of the 1D DCT-II matrix: `C_bᵀ C_b = I_b`. -/
theorem transpose_mul_dctMatrix (b : ℕ) : (dctMatrix b)ᵀ * dctMatrix b = 1 :=
  mul_eq_one_comm.mp (dctMatrix_mul_transpose b)

/-- Two-dimensional orthonormal Discrete Cosine Transform (Section 2.1, Equation (2);
Section 2.3, Equation (6)): `DCT(X) = C_b X C_bᵀ`. -/
noncomputable def dct2D {b : ℕ} (X : Matrix (Fin b) (Fin b) ℝ) : Matrix (Fin b) (Fin b) ℝ :=
  dctMatrix b * X * (dctMatrix b)ᵀ

/-- Two-dimensional Inverse Discrete Cosine Transform (Section 2.2, Equation (5),
`eq:SABMIS_IDCT`): `IDCT(S) = C_bᵀ S C_b`. -/
noncomputable def idct2D {b : ℕ} (S : Matrix (Fin b) (Fin b) ℝ) : Matrix (Fin b) (Fin b) ℝ :=
  (dctMatrix b)ᵀ * S * dctMatrix b

/-- `idct2D` is a left inverse of `dct2D`. -/
@[simp]
theorem idct2D_dct2D {b : ℕ} (X : Matrix (Fin b) (Fin b) ℝ) : idct2D (dct2D X) = X := by
  simp only [idct2D, dct2D]
  calc
    (dctMatrix b)ᵀ * (dctMatrix b * X * (dctMatrix b)ᵀ) * dctMatrix b
        = ((dctMatrix b)ᵀ * dctMatrix b) * X * ((dctMatrix b)ᵀ * dctMatrix b) := by
          simp only [Matrix.mul_assoc]
    _ = 1 * X * 1 := by rw [transpose_mul_dctMatrix]
    _ = X := by simp

/-- `idct2D` is a right inverse of `dct2D`. -/
@[simp]
theorem dct2D_idct2D {b : ℕ} (S : Matrix (Fin b) (Fin b) ℝ) : dct2D (idct2D S) = S := by
  simp only [dct2D, idct2D]
  calc
    dctMatrix b * ((dctMatrix b)ᵀ * S * dctMatrix b) * (dctMatrix b)ᵀ
        = (dctMatrix b * (dctMatrix b)ᵀ) * S * (dctMatrix b * (dctMatrix b)ᵀ) := by
          simp only [Matrix.mul_assoc]
    _ = 1 * S * 1 := by rw [dctMatrix_mul_transpose]
    _ = S := by simp

/-- Linearity of `dct2D` with respect to subtraction. -/
theorem dct2D_sub {b : ℕ} (X Y : Matrix (Fin b) (Fin b) ℝ) :
    dct2D (X - Y) = dct2D X - dct2D Y := by
  simp only [dct2D, Matrix.mul_sub, Matrix.sub_mul]

/-- Two-dimensional DCT-II maps the zero block to the zero block. -/
@[simp]
theorem dct2D_zero {b : ℕ} : dct2D (0 : Matrix (Fin b) (Fin b) ℝ) = 0 := by
  simp [dct2D]

/-- Two-dimensional DCT-II preserves Frobenius energy (Parseval's theorem). -/
theorem dct2D_sum_sq {b : ℕ} (X : Matrix (Fin b) (Fin b) ℝ) :
    ∑ i : Fin b, ∑ j : Fin b, (dct2D X i j) ^ 2 = ∑ i : Fin b, ∑ j : Fin b, (X i j) ^ 2 := by
  have htrace : ∀ M : Matrix (Fin b) (Fin b) ℝ,
      ∑ i : Fin b, ∑ j : Fin b, (M i j) ^ 2 = Matrix.trace (M * Mᵀ) := by
    intro M
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [htrace (dct2D X), htrace X]
  simp only [dct2D, Matrix.transpose_mul, Matrix.transpose_transpose]
  calc
    Matrix.trace (dctMatrix b * X * (dctMatrix b)ᵀ * (dctMatrix b * (Xᵀ * (dctMatrix b)ᵀ)))
        = Matrix.trace
            (dctMatrix b * (X * ((dctMatrix b)ᵀ * dctMatrix b) * Xᵀ) * (dctMatrix b)ᵀ) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace (dctMatrix b * (X * Xᵀ) * (dctMatrix b)ᵀ) := by
          rw [transpose_mul_dctMatrix, Matrix.mul_one]
    _ = Matrix.trace ((dctMatrix b)ᵀ * dctMatrix b * (X * Xᵀ)) := by
          rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    _ = Matrix.trace (X * Xᵀ) := by
          rw [transpose_mul_dctMatrix, Matrix.one_mul]

/-- Two-dimensional DCT-II preserves squared error between blocks. -/
theorem dct2D_sub_sum_sq {b : ℕ} (X Y : Matrix (Fin b) (Fin b) ℝ) :
    ∑ i : Fin b, ∑ j : Fin b, (dct2D X i j - dct2D Y i j) ^ 2 =
      ∑ i : Fin b, ∑ j : Fin b, (X i j - Y i j) ^ 2 := by
  simpa [dct2D_sub] using dct2D_sum_sq (X - Y)

end DCT

section ZigZag

/-- Lexicographic anti-diagonal sorting key for zig-zag scanning of a `b × b` block
(Section 2.1, Figure 2, `fig:zigzag scanning order`): orders cells by increasing anti-diagonal
`r + c`, ascending in column `c` on even anti-diagonals and ascending in row `r` on odd
anti-diagonals. -/
def zigZagKey {b : ℕ} (p : Fin b × Fin b) : ℕ ×ₗ ℕ :=
  toLex (p.1.val + p.2.val, if (p.1.val + p.2.val) % 2 = 0 then p.2.val else p.1.val)

/-- The zig-zag key is injective on `Fin b × Fin b`. -/
theorem zigZagKey_injective (b : ℕ) : Function.Injective (@zigZagKey b) := by
  intro p q h
  have h1 : p.1.val + p.2.val = q.1.val + q.2.val := congrArg (fun x ↦ (ofLex x).1) h
  have h2 :
      (if (p.1.val + p.2.val) % 2 = 0 then p.2.val else p.1.val) =
        (if (q.1.val + q.2.val) % 2 = 0 then q.2.val else q.1.val) :=
    congrArg (fun x ↦ (ofLex x).2) h
  rw [h1] at h2
  split_ifs at h2
  · exact Prod.ext (Fin.ext (by omega)) (Fin.ext h2)
  · exact Prod.ext (Fin.ext h2) (Fin.ext (by omega))

/-- Canonical anti-diagonal zig-zag scanning bijection `Fin (b * b) ≃ Fin b × Fin b`
(Section 2.1, Figure 2). -/
noncomputable def zigZagEquiv (b : ℕ) : Fin (b * b) ≃ Fin b × Fin b := by
  classical
  let keys : Finset (ℕ ×ₗ ℕ) := Finset.univ.image (@zigZagKey b)
  have hcard : keys.card = b * b := by
    rw [Finset.card_image_of_injective _ (zigZagKey_injective b), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin]
  let e1 : Fin (b * b) ≃ {k // k ∈ keys} := (keys.orderIsoOfFin hcard).toEquiv
  let e2 : Fin b × Fin b ≃ {k // k ∈ keys} :=
    { toFun := fun p ↦ ⟨zigZagKey p, Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩
      invFun := fun k ↦ (Finset.mem_image.mp k.2).choose
      left_inv := fun p ↦
        zigZagKey_injective b
          (Finset.mem_image.mp (Finset.mem_image_of_mem _ (Finset.mem_univ p))).choose_spec.2
      right_inv := fun k ↦ Subtype.ext (Finset.mem_image.mp k.2).choose_spec.2 }
  exact e1.trans e2.symm

/-- `zigZagEquiv b` enumerates block coordinates in strictly increasing anti-diagonal zig-zag
order. -/
theorem zigZagEquiv_strictMono (b : ℕ) : StrictMono (fun i ↦ zigZagKey (zigZagEquiv b i)) := by
  classical
  intro i j hij
  let keys : Finset (ℕ ×ₗ ℕ) := Finset.univ.image (@zigZagKey b)
  have hcard : keys.card = b * b := by
    rw [Finset.card_image_of_injective _ (zigZagKey_injective b), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin]
  have hkey : ∀ idx : Fin (b * b),
      zigZagKey (zigZagEquiv b idx) = (keys.orderIsoOfFin hcard idx).1 := by
    intro idx
    simpa [zigZagEquiv, keys] using
      (Finset.mem_image.mp (keys.orderIsoOfFin hcard idx).2).choose_spec.2
  dsimp only
  rw [hkey i, hkey j]
  exact (keys.orderIsoOfFin hcard).strictMono hij

/-- The first zig-zag index (`0`) always selects the DC coefficient `(0, 0)`. -/
theorem zigZagEquiv_zero {b : ℕ} (hb : 0 < b) :
    zigZagEquiv b ⟨0, Nat.mul_pos hb hb⟩ = (⟨0, hb⟩, ⟨0, hb⟩) := by
  set p0 : Fin b × Fin b := (⟨0, hb⟩, ⟨0, hb⟩)
  set j : Fin (b * b) := (zigZagEquiv b).symm p0
  by_contra hne
  have hjne : j ≠ ⟨0, Nat.mul_pos hb hb⟩ := by
    intro hj
    apply hne
    have : zigZagEquiv b j = p0 := (zigZagEquiv b).apply_symm_apply p0
    rwa [hj] at this
  have hlt : (⟨0, Nat.mul_pos hb hb⟩ : Fin (b * b)) < j :=
    Nat.pos_of_ne_zero (fun h0 ↦ hjne (Fin.ext h0))
  have hklt : zigZagKey (zigZagEquiv b ⟨0, Nat.mul_pos hb hb⟩) < zigZagKey (zigZagEquiv b j) :=
    zigZagEquiv_strictMono b hlt
  rw [(zigZagEquiv b).apply_symm_apply p0] at hklt
  have hbot : zigZagKey p0 = toLex (0, 0) := by simp [zigZagKey, p0]
  rw [hbot] at hklt
  rcases Prod.Lex.lt_iff.mp hklt with hfst | ⟨_, hsnd⟩
  · exact Nat.not_lt_zero _ hfst
  · exact Nat.not_lt_zero _ hsnd

/-- Arrange a `b × b` DCT block into a vector of length `b * b` in zig-zag order
(Section 2.1, L233 and L255). -/
noncomputable def zigZagVec {b : ℕ} (S : Matrix (Fin b) (Fin b) ℝ) : Fin (b * b) → ℝ :=
  fun idx ↦ S (zigZagEquiv b idx).1 (zigZagEquiv b idx).2

/-- Reshape a length-`b * b` vector back into a `b × b` block via the inverse zig-zag order
(Sections 2.2–2.3, L351 and L430). -/
noncomputable def invZigZagVec {b : ℕ} (v : Fin (b * b) → ℝ) : Matrix (Fin b) (Fin b) ℝ :=
  Matrix.of fun i j ↦ v ((zigZagEquiv b).symm (i, j))

/-- Inverse zig-zag scanning recovers any `b × b` block from its zig-zag vector. -/
@[simp]
theorem invZigZagVec_zigZagVec {b : ℕ} (S : Matrix (Fin b) (Fin b) ℝ) :
    invZigZagVec (zigZagVec S) = S := by
  ext i j
  simp [invZigZagVec, zigZagVec]

/-- Zig-zag scanning recovers any length-`b * b` vector from its inverse zig-zag block. -/
@[simp]
theorem zigZagVec_invZigZagVec {b : ℕ} (v : Fin (b * b) → ℝ) :
    zigZagVec (invZigZagVec v) = v := by
  funext idx
  simp [zigZagVec, invZigZagVec]

/-- Zig-zag scanning maps the zero block to the zero vector. -/
@[simp]
theorem zigZagVec_zero {b : ℕ} : zigZagVec (0 : Matrix (Fin b) (Fin b) ℝ) = 0 := by
  funext idx
  simp [zigZagVec]

/-- Zig-zag scanning preserves any entrywise sum, hence $\ell_2$ energy. -/
theorem zigZagVec_sum_sq {b : ℕ} (S : Matrix (Fin b) (Fin b) ℝ) :
    ∑ idx : Fin (b * b), (zigZagVec S idx) ^ 2 = ∑ i : Fin b, ∑ j : Fin b, (S i j) ^ 2 := by
  have h := Equiv.sum_comp (zigZagEquiv b) (fun p : Fin b × Fin b ↦ (S p.1 p.2) ^ 2)
  rw [Fintype.sum_prod_type] at h
  exact h

end ZigZag

section Measurements

variable {p₁ p₂ p₃ : ℕ}

/-- First `p₁` entries of a vector in `ℝ^(p₁ + p₂)` (large DCT coefficients `s_{i,u}`,
Section 2.1). -/
def splitVecLeft (v : Fin (p₁ + p₂) → ℝ) : Fin p₁ → ℝ :=
  fun i ↦ v (Fin.castAdd p₂ i)

/-- Remaining `p₂` entries of a vector in `ℝ^(p₁ + p₂)` (small DCT coefficients `s_{i,v}`,
Section 2.1). -/
def splitVecRight (v : Fin (p₁ + p₂) → ℝ) : Fin p₂ → ℝ :=
  fun j ↦ v (Fin.natAdd p₁ j)

/-- Concatenate a vector in `ℝ^p₁` and a vector in `ℝ^p₃` into `ℝ^(p₁ + p₃)`. -/
def concatVec (u : Fin p₁ → ℝ) (v : Fin p₃ → ℝ) : Fin (p₁ + p₃) → ℝ :=
  Fin.addCases u v

/-- Left projection of a concatenated vector. -/
@[simp]
theorem splitVecLeft_concatVec (u : Fin p₁ → ℝ) (v : Fin p₃ → ℝ) :
    splitVecLeft (concatVec u v) = u := by
  funext i
  simp [splitVecLeft, concatVec]

/-- Right projection of a concatenated vector. -/
@[simp]
theorem splitVecRight_concatVec (u : Fin p₁ → ℝ) (v : Fin p₃ → ℝ) :
    splitVecRight (concatVec u v) = v := by
  funext j
  simp [splitVecRight, concatVec]

/-- Evaluation of `concatVec` on the left block `Fin.castAdd`. -/
@[simp]
theorem concatVec_castAdd (u : Fin p₁ → ℝ) (v : Fin p₃ → ℝ) (i : Fin p₁) :
    concatVec u v (Fin.castAdd p₃ i) = u i := by
  simp [concatVec]

/-- Evaluation of `concatVec` on the right block `Fin.natAdd`. -/
@[simp]
theorem concatVec_natAdd (u : Fin p₁ → ℝ) (v : Fin p₃ → ℝ) (j : Fin p₃) :
    concatVec u v (Fin.natAdd p₁ j) = v j := by
  simp [concatVec]

/-- Entrywise evaluation of `splitVecLeft`. -/
theorem splitVecLeft_eq_castAdd (v : Fin (p₁ + p₂) → ℝ) (i : Fin p₁) :
    splitVecLeft v i = v (Fin.castAdd p₂ i) := by
  rfl

/-- Entrywise evaluation of `splitVecRight`. -/
theorem splitVecRight_eq_natAdd (v : Fin (p₁ + p₂) → ℝ) (j : Fin p₂) :
    splitVecRight v j = v (Fin.natAdd p₁ j) := by
  rfl

/-- Concatenating the left and right splits recovers the original vector. -/
@[simp]
theorem concatVec_splitVec (v : Fin (p₁ + p₂) → ℝ) :
    concatVec (splitVecLeft v) (splitVecRight v) = v := by
  funext idx
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
  · simp [concatVec, splitVecLeft]
  · simp [concatVec, splitVecRight]

/-- Linear measurement projection (Section 2.1, Equation (3), `eq: propose measurements SABMIS`;
Section 2.3, Equation (7)): maps `s = [s_u; s_v] ∈ ℝ^(p₁ + p₂)` to
`y = [s_u; Φ s_v] ∈ ℝ^(p₁ + p₃)`. -/
def projectMeasurements (Φ : Matrix (Fin p₃) (Fin p₂) ℝ) (s : Fin (p₁ + p₂) → ℝ) :
    Fin (p₁ + p₃) → ℝ :=
  concatVec (splitVecLeft s) (Φ *ᵥ splitVecRight s)

/-- Projecting a concatenated vector `[u; v]` yields `[u; Φ v]`. -/
@[simp]
theorem projectMeasurements_concatVec (Φ : Matrix (Fin p₃) (Fin p₂) ℝ)
    (u : Fin p₁ → ℝ) (v : Fin p₂ → ℝ) :
    projectMeasurements Φ (concatVec u v) = concatVec u (Φ *ᵥ v) := by
  simp [projectMeasurements]

/-- Projecting the zero sparse vector yields the zero measurement vector. -/
@[simp]
theorem projectMeasurements_zero (Φ : Matrix (Fin p₃) (Fin p₂) ℝ) :
    projectMeasurements (p₁ := p₁) Φ 0 = 0 := by
  have hsr : splitVecRight (0 : Fin (p₁ + p₂) → ℝ) = 0 := by funext k; rfl
  funext idx
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
  · simp [projectMeasurements, splitVecLeft]
  · simp [projectMeasurements, hsr]

/-- Left (`u`) part of projected linear measurements equals `s_u`. -/
@[simp]
theorem splitVecLeft_projectMeasurements (Φ : Matrix (Fin p₃) (Fin p₂) ℝ)
    (s : Fin (p₁ + p₂) → ℝ) :
    splitVecLeft (projectMeasurements Φ s) = splitVecLeft s :=
  splitVecLeft_concatVec _ _

/-- Right (`v`) part of projected linear measurements equals `Φ s_v`. -/
@[simp]
theorem splitVecRight_projectMeasurements (Φ : Matrix (Fin p₃) (Fin p₂) ℝ)
    (s : Fin (p₁ + p₂) → ℝ) :
    splitVecRight (projectMeasurements Φ s) = Φ *ᵥ splitVecRight s :=
  splitVecRight_concatVec _ _

/-- Predicate asserting that every column of `Φ ∈ ℝ^(p₃ × p₂)` has unit Euclidean norm
(Section 2.1, L244: "column normalised measurement matrix"). -/
def IsColNormalized (Φ : Matrix (Fin p₃) (Fin p₂) ℝ) : Prop :=
  ∀ j : Fin p₂, ∑ i : Fin p₃, (Φ i j) ^ 2 = 1

/-- Characterization of column normalization in terms of column squared Euclidean norms. -/
theorem isColNormalized_iff (Φ : Matrix (Fin p₃) (Fin p₂) ℝ) :
    IsColNormalized Φ ↔ ∀ j : Fin p₂, ∑ i : Fin p₃, (Φ i j) ^ 2 = 1 := by
  rfl

/-- When the oversampled measurement matrix `Φ` has full column rank
(`Function.Injective Φ.mulVec`), the measurement projection `s ↦ [s_u; Φ s_v]` is injective
(no information is lost prior to embedding). -/
theorem projectMeasurements_injective {Φ : Matrix (Fin p₃) (Fin p₂) ℝ}
    (hΦ : Function.Injective Φ.mulVec) :
    Function.Injective (projectMeasurements (p₁ := p₁) Φ) := by
  intro s₁ s₂ h
  have hu : splitVecLeft s₁ = splitVecLeft s₂ := by
    simpa [splitVecLeft_projectMeasurements] using congrArg splitVecLeft h
  have hv : splitVecRight s₁ = splitVecRight s₂ := by
    apply hΦ
    simpa [splitVecRight_projectMeasurements] using congrArg splitVecRight h
  rw [← concatVec_splitVec s₁, ← concatVec_splitVec s₂, hu, hv]

end Measurements

end Papers.arxiv_2110_11418
