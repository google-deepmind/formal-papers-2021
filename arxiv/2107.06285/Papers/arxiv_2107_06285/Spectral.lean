module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih Yu Chang, Yimin Wei, "T product
   Tensors Part I: Inequalities", arXiv:2107.06285 (arXiv:2107.06285v2),
   https://arxiv.org/abs/2107.06285. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.SpectralFunction
public import PaperLib.Analysis.Matrix.UnitarySVD
public import Papers.arxiv_2107_06285.Defs
public import TauCeti.Analysis.Matrix.FunctionalCalculus

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Data.Matrix.Block
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Fourier Diagonalization, T-SVD, and Hermitian Spectral Decomposition

This module formalizes Fourier block-diagonalization and the T-SVD / Hermitian spectral
decomposition results from Section 2.2 of Shih Yu Chang and Yimin Wei,
*T-product Tensors—Part I: Inequalities* (`arXiv:2107.06285v2`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2107.06285».blockDFTUnitary`,
  `Papers.«arxiv-2107.06285».blockDFTUnitary_conj_bcirc`,
  `Papers.«arxiv-2107.06285».fourierSliceEquiv`,
  `Papers.«arxiv-2107.06285».fourierSliceAlgEquiv`,
  `Papers.«arxiv-2107.06285».ofFourierSlice`,
  `Papers.«arxiv-2107.06285».isTPSD_iff_fourierSlice_posSemidef`,
  `Papers.«arxiv-2107.06285».isTPD_iff_fourierSlice_posDef`,
  `Papers.«arxiv-2107.06285».le_iff_fourierSlice_le`,
  `Papers.«arxiv-2107.06285».norm_eq_iSup_norm_fourierSlice`.
- `Papers.«arxiv-2107.06285».exists_tsvd`,
  `Papers.«arxiv-2107.06285».exists_hermitian_spectral_decomp`,
  `Papers.«arxiv-2107.06285».tprod_pow_spectral_decomp`,
  `Papers.«arxiv-2107.06285».tprod_zpow_spectral_decomp`.

## Source correspondence

- Section 2.2 Eq. (19) (`TProd_PI_Inequalities_v1.tex:435-443`):
  `exists_tsvd`, `norm_eq_iSup_norm_fourierSlice`.
- `\label{cor:tensor power expression}` (`TProd_PI_Inequalities_v1.tex:453-461`):
  `exists_hermitian_spectral_decomp`, `tprod_pow_spectral_decomp`, `tprod_zpow_spectral_decomp`.
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator
  MatrixOrder

namespace Papers.arxiv_2107_06285

/-! ### 1. Block DFT Unitary Diagonalization & `fourierSlice` C*-Algebra Equivalence -/

/-- Unitary matrix `(dftMatrix p ⊗ₖ 1)` on `(Fin p × Fin m)` block-diagonalizing `bcirc`. -/
noncomputable def blockDFTUnitary (m p : ℕ) :
    Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ :=
  Matrix.of fun ri sj ↦ if ri.2 = sj.2 then dftMatrix p ri.1 sj.1 else 0

/-- Definitional unfolding of `blockDFTUnitary`. -/
theorem blockDFTUnitary_def (m p : ℕ) :
    blockDFTUnitary m p = Matrix.of fun ri sj ↦
      if ri.2 = sj.2 then dftMatrix p ri.1 sj.1 else 0 := by rfl

@[simp, grind =] theorem blockDFTUnitary_apply (m p : ℕ) (r s : Fin p) (i j : Fin m) :
    blockDFTUnitary m p (r, i) (s, j) = if i = j then dftMatrix p r s else 0 := by rfl

@[simp] theorem conjTranspose_blockDFTUnitary_mul_self (m p : ℕ) [NeZero p] :
    (blockDFTUnitary m p)ᴴ * blockDFTUnitary m p = 1 := by
  ext ⟨r, i⟩ ⟨s, j⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, blockDFTUnitary_apply,
    Matrix.one_apply, Prod.mk.injEq, Fintype.sum_prod_type, apply_ite star, star_zero]
  by_cases hij : i = j
  · subst hij
    have hterm : ∀ t : Fin p, (∑ l : Fin m,
        (if l = i then star (dftMatrix p t r) else 0) *
          (if l = i then dftMatrix p t s else 0)) =
        star (dftMatrix p t r) * dftMatrix p t s := fun t ↦ by
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]
      · intro l _ hl; simp [hl]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [Finset.sum_congr rfl fun t _ ↦ hterm t]
    have hmul := congrFun (congrFun (conjTranspose_dftMatrix_mul_self p) r) s
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hmul
    simpa [ite_true, and_true] using hmul
  · have hzero : ∀ t : Fin p, (∑ l : Fin m,
        (if l = i then star (dftMatrix p t r) else 0) *
          (if l = j then dftMatrix p t s else 0)) = 0 := fun t ↦
      Finset.sum_eq_zero fun l _ ↦ by
        split_ifs with h1 h2
        · exact absurd (h1.symm.trans h2) hij
        · simp
        · simp
        · simp
    rw [Finset.sum_congr rfl fun t _ ↦ hzero t]
    simp [hij]

@[simp] theorem blockDFTUnitary_mul_conjTranspose_self (m p : ℕ) [NeZero p] :
    blockDFTUnitary m p * (blockDFTUnitary m p)ᴴ = 1 := by
  ext ⟨r, i⟩ ⟨s, j⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, blockDFTUnitary_apply,
    Matrix.one_apply, Prod.mk.injEq, Fintype.sum_prod_type, apply_ite star, star_zero]
  by_cases hij : i = j
  · subst hij
    have hterm : ∀ t : Fin p, (∑ l : Fin m,
        (if i = l then dftMatrix p r t else 0) *
          (if i = l then star (dftMatrix p s t) else 0)) =
        dftMatrix p r t * star (dftMatrix p s t) := fun t ↦ by
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]
      · intro l _ hl; simp [hl.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [Finset.sum_congr rfl fun t _ ↦ hterm t]
    have hmul := congrFun (congrFun (dftMatrix_mul_conjTranspose_self p) r) s
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hmul
    simpa [ite_true, and_true] using hmul
  · have hzero : ∀ t : Fin p, (∑ l : Fin m,
        (if i = l then dftMatrix p r t else 0) *
          (if j = l then star (dftMatrix p s t) else 0)) = 0 := fun t ↦
      Finset.sum_eq_zero fun l _ ↦ by
        split_ifs with h1 h2
        · exact absurd (h1.trans h2.symm) hij
        · simp
        · simp
        · simp
    rw [Finset.sum_congr rfl fun t _ ↦ hzero t]
    simp [hij]

/-- `blockDFTUnitary m p` belongs to the unitary group on `Fin p × Fin m`. -/
theorem blockDFTUnitary_mem_unitaryGroup (m p : ℕ) [NeZero p] :
    blockDFTUnitary m p ∈ Matrix.unitaryGroup (Fin p × Fin m) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (blockDFTUnitary_mul_conjTranspose_self m p)

/-- Block-diagonal matrix indexed directly on `(Fin p × Fin m) × (Fin p × Fin n)`. -/
def sliceBlockDiag {m n p : ℕ} (M : Fin p → Matrix (Fin m) (Fin n) ℂ) :
    Matrix (Fin p × Fin m) (Fin p × Fin n) ℂ :=
  Matrix.of fun ri sj ↦ if ri.1 = sj.1 then M ri.1 ri.2 sj.2 else 0

@[simp, grind =] theorem sliceBlockDiag_apply {m n p : ℕ}
    (M : Fin p → Matrix (Fin m) (Fin n) ℂ) (r s : Fin p) (i : Fin m) (j : Fin n) :
    sliceBlockDiag M (r, i) (s, j) = if r = s then M r i j else 0 := by rfl

@[simp] theorem sliceBlockDiag_one {m p : ℕ} :
    sliceBlockDiag (fun _ : Fin p ↦ (1 : Matrix (Fin m) (Fin m) ℂ)) = 1 := by
  ext ⟨r, i⟩ ⟨s, j⟩
  simp only [sliceBlockDiag_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs with h1 h2 <;> simp_all

@[simp] theorem sliceBlockDiag_mul {m n l p : ℕ}
    (M : Fin p → Matrix (Fin m) (Fin n) ℂ) (N : Fin p → Matrix (Fin n) (Fin l) ℂ) :
    sliceBlockDiag M * sliceBlockDiag N = sliceBlockDiag (fun k ↦ M k * N k) := by
  ext ⟨r, i⟩ ⟨s, j⟩
  simp only [Matrix.mul_apply, sliceBlockDiag_apply, Fintype.sum_prod_type]
  by_cases hrs : r = s
  · subst hrs
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single r]
    · simp only [↓reduceIte]
    · intro t _ htr; simp [htr.symm]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  · simp only [hrs, ↓reduceIte]
    refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases hrt : r = t
    · subst hrt; simp [hrs]
    · simp [hrt]

@[simp] theorem sliceBlockDiag_conjTranspose {m n p : ℕ}
    (M : Fin p → Matrix (Fin m) (Fin n) ℂ) :
    (sliceBlockDiag M)ᴴ = sliceBlockDiag (fun k ↦ (M k)ᴴ) := by
  ext ⟨r, i⟩ ⟨s, j⟩
  simp only [Matrix.conjTranspose_apply, sliceBlockDiag_apply]
  by_cases hrs : r = s
  · subst hrs; simp
  · have hsr : s ≠ r := fun h ↦ hrs h.symm
    simp [hrs, hsr]

theorem trace_sliceBlockDiag {m p : ℕ} (M : Fin p → Matrix (Fin m) (Fin m) ℂ) :
    (sliceBlockDiag M).trace = ∑ k : Fin p, (M k).trace := by
  simp [Matrix.trace, Matrix.diag, sliceBlockDiag_apply, Fintype.sum_prod_type]

/-- Unitary block-diagonalization of `bcirc C` into `sliceBlockDiag (fourierSlice C)`. -/
theorem blockDFTUnitary_conj_bcirc {m n p : ℕ} [NeZero p] (C : TTensor m n p) :
    (blockDFTUnitary m p)ᴴ * bcirc C * blockDFTUnitary n p = sliceBlockDiag (fourierSlice C) := by
  ext ⟨k, i⟩ ⟨l, j⟩
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, blockDFTUnitary_apply,
    bcirc_apply, sliceBlockDiag_apply, Fintype.sum_prod_type, apply_ite star, star_zero]
  have hinner : ∀ u : Fin p, (∑ a : Fin m, (if a = i then star (dftMatrix p u k) else 0) *
      ∑ s : Fin p, ∑ b : Fin n, C a b (u - s) * (if b = j then dftMatrix p s l else 0)) =
      star (dftMatrix p u k) * ∑ s : Fin p, C i j (u - s) * dftMatrix p s l := fun u ↦ by
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      refine congrArg (star (dftMatrix p u k) * ·) ?_
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]
      · intro b _ hbj; simp [hbj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro a _ hai; simp [hai]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [Finset.sum_congr rfl fun u _ ↦ hinner u]
  have hcol := congrFun (congrFun (dftMatrix_conj_circ (fun r ↦ C i j r)) k) l
  rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.diagonal_apply] at hcol
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fourierSlice_apply,
    circ_apply] at hcol ⊢
  simpa only [Finset.sum_mul, Finset.mul_sum] using hcol

/-- Reconstruction
`bcirc C = blockDFTUnitary m p * sliceBlockDiag (fourierSlice C) * (blockDFTUnitary n p)ᴴ`. -/
theorem bcirc_eq_blockDFTUnitary_conj {m n p : ℕ} [NeZero p] (C : TTensor m n p) :
    bcirc C = blockDFTUnitary m p * sliceBlockDiag (fourierSlice C) *
      (blockDFTUnitary n p)ᴴ := by
  rw [← blockDFTUnitary_conj_bcirc C]
  calc
    bcirc C
      = (blockDFTUnitary m p * (blockDFTUnitary m p)ᴴ) * bcirc C *
          (blockDFTUnitary n p * (blockDFTUnitary n p)ᴴ) := by
        rw [blockDFTUnitary_mul_conjTranspose_self, blockDFTUnitary_mul_conjTranspose_self,
          Matrix.one_mul, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

@[simp] theorem fourierSlice_zero (m n p : ℕ) (k : Fin p) :
    fourierSlice (0 : TTensor m n p) k = 0 := by
  ext i j
  rw [fourierSlice_apply]
  have hfn : (fun r : Fin p ↦ (0 : TTensor m n p) i j r) = (0 : Fin p → ℂ) := funext fun _ ↦ rfl
  rw [hfn, vecDFT_zero, Pi.zero_apply, Matrix.zero_apply]

@[simp] theorem fourierSlice_add {m n p : ℕ} (C D : TTensor m n p) (k : Fin p) :
    fourierSlice (C + D) k = fourierSlice C k + fourierSlice D k := by
  ext i j
  have hfn : (fun r : Fin p ↦ (C + D) i j r) =
      (fun r ↦ C i j r) + (fun r ↦ D i j r) := funext fun r ↦ add_apply C D i j r
  rw [fourierSlice_apply, hfn, vecDFT_add, Pi.add_apply, Matrix.add_apply,
    fourierSlice_apply, fourierSlice_apply]

@[simp] theorem fourierSlice_sub {m n p : ℕ} (C D : TTensor m n p) (k : Fin p) :
    fourierSlice (C - D) k = fourierSlice C k - fourierSlice D k := by
  ext i j
  have hfn : (fun r : Fin p ↦ (C - D) i j r) =
      (fun r ↦ C i j r) - (fun r ↦ D i j r) := funext fun r ↦ sub_apply C D i j r
  rw [fourierSlice_apply, hfn, vecDFT_sub, Pi.sub_apply, Matrix.sub_apply,
    fourierSlice_apply, fourierSlice_apply]

@[simp] theorem fourierSlice_neg {m n p : ℕ} (C : TTensor m n p) (k : Fin p) :
    fourierSlice (-C) k = -fourierSlice C k := by
  ext i j
  have hfn : (fun r : Fin p ↦ (-C) i j r) =
      (0 : Fin p → ℂ) - (fun r ↦ C i j r) := funext fun r ↦ by simp [neg_apply]
  rw [fourierSlice_apply, hfn, vecDFT_sub, vecDFT_zero, Pi.sub_apply, Pi.zero_apply, zero_sub,
    Matrix.neg_apply, fourierSlice_apply]

@[simp] theorem fourierSlice_smul_complex {m n p : ℕ} (c : ℂ) (C : TTensor m n p) (k : Fin p) :
    fourierSlice (c • C) k = c • fourierSlice C k := by
  ext i j
  have hfn : (fun r : Fin p ↦ (c • C) i j r) = c • (fun r ↦ C i j r) :=
    funext fun r ↦ smul_complex_apply c C i j r
  rw [fourierSlice_apply, hfn, vecDFT_smul, Pi.smul_apply, Matrix.smul_apply, fourierSlice_apply]

@[simp] theorem fourierSlice_smul_real {m n p : ℕ} (c : ℝ) (C : TTensor m n p) (k : Fin p) :
    fourierSlice (c • C) k = c • fourierSlice C k := by
  ext i j
  rw [fourierSlice_apply]
  have h1 : (fun r : Fin p ↦ (c • C) i j r) = (c : ℂ) • (fun r ↦ C i j r) :=
    funext fun r ↦ smul_real_apply c C i j r
  rw [h1, vecDFT_smul, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply,
    RCLike.real_smul_eq_coe_mul, fourierSlice_apply]; rfl

@[simp] theorem fourierSlice_idTensor (m p : ℕ) [NeZero p] (k : Fin p) :
    fourierSlice (idTensor m p) k = 1 := by
  have h := blockDFTUnitary_conj_bcirc (idTensor m p)
  rw [bcirc_idTensor, Matrix.mul_one, conjTranspose_blockDFTUnitary_mul_self] at h
  ext i j
  have hij := congrFun (congrFun h.symm (k, i)) (k, j)
  simpa only [sliceBlockDiag_apply, ↓reduceIte, Matrix.one_apply, Prod.mk.injEq, true_and] using hij

theorem fourierSlice_one (m p : ℕ) [NeZero p] (k : Fin p) :
    fourierSlice (1 : TTensor m m p) k = 1 :=
  fourierSlice_idTensor m p k

@[simp] theorem fourierSlice_tprod {m n l p : ℕ} [NeZero p]
    (C : TTensor m n p) (D : TTensor n l p) (k : Fin p) :
    fourierSlice (tprod C D) k = fourierSlice C k * fourierSlice D k := by
  have hCD := blockDFTUnitary_conj_bcirc (tprod C D)
  have hC := blockDFTUnitary_conj_bcirc C
  have hD := blockDFTUnitary_conj_bcirc D
  have hmul : sliceBlockDiag (fourierSlice (tprod C D)) =
      sliceBlockDiag (fourierSlice C) * sliceBlockDiag (fourierSlice D) := by
    rw [← hCD, ← hC, ← hD, bcirc_tprod]
    calc
      (blockDFTUnitary m p)ᴴ * (bcirc C * bcirc D) * blockDFTUnitary l p
        = (blockDFTUnitary m p)ᴴ * bcirc C *
            (blockDFTUnitary n p * (blockDFTUnitary n p)ᴴ) * bcirc D * blockDFTUnitary l p := by
          rw [blockDFTUnitary_mul_conjTranspose_self, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = ((blockDFTUnitary m p)ᴴ * bcirc C * blockDFTUnitary n p) *
            ((blockDFTUnitary n p)ᴴ * bcirc D * blockDFTUnitary l p) := by
          simp only [Matrix.mul_assoc]
  rw [sliceBlockDiag_mul] at hmul
  ext i j
  have hij := congrFun (congrFun hmul (k, i)) (k, j)
  simpa only [sliceBlockDiag_apply, ↓reduceIte] using hij

@[simp] theorem fourierSlice_mul {m p : ℕ} [NeZero p] (C D : TTensor m m p) (k : Fin p) :
    fourierSlice (C * D) k = fourierSlice C k * fourierSlice D k :=
  fourierSlice_tprod C D k

@[simp] theorem fourierSlice_pow {m p : ℕ} [NeZero p] (C : TTensor m m p) (n : ℕ) (k : Fin p) :
    fourierSlice (C ^ n) k = (fourierSlice C k) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, fourierSlice_mul, ih]

@[simp] theorem fourierSlice_conjTranspose {m n p : ℕ} [NeZero p]
    (C : TTensor m n p) (k : Fin p) :
    fourierSlice C.conjTranspose k = (fourierSlice C k)ᴴ := by
  have h := blockDFTUnitary_conj_bcirc C.conjTranspose
  have hC := congrArg Matrix.conjTranspose (blockDFTUnitary_conj_bcirc C)
  rw [bcirc_conjTranspose] at h
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    sliceBlockDiag_conjTranspose] at hC
  have heq : sliceBlockDiag (fourierSlice C.conjTranspose) =
      sliceBlockDiag (fun l ↦ (fourierSlice C l)ᴴ) := by
    rw [← h, ← hC]; simp only [Matrix.mul_assoc]
  ext i j
  have hij := congrFun (congrFun heq (k, i)) (k, j)
  simpa only [sliceBlockDiag_apply, ↓reduceIte] using hij

@[simp] theorem fourierSlice_star {m p : ℕ} [NeZero p] (C : TTensor m m p) (k : Fin p) :
    fourierSlice (star C) k = (fourierSlice C k)ᴴ :=
  fourierSlice_conjTranspose C k

/-- Inverse Fourier reconstruction of a tensor from its `p` Fourier frontal slices. -/
noncomputable def ofFourierSlice {m n p : ℕ} (M : Fin p → Matrix (Fin m) (Fin n) ℂ) :
    TTensor m n p :=
  ⟨fun i j r ↦ vecIDFT (fun k ↦ M k i j) r⟩

/-- Definitional unfolding of `ofFourierSlice`. -/
theorem ofFourierSlice_def {m n p : ℕ} (M : Fin p → Matrix (Fin m) (Fin n) ℂ) :
    ofFourierSlice M = ⟨fun i j r ↦ vecIDFT (fun k ↦ M k i j) r⟩ := by rfl

@[simp] theorem fourierSlice_ofFourierSlice {m n p : ℕ} [NeZero p]
    (M : Fin p → Matrix (Fin m) (Fin n) ℂ) (k : Fin p) :
    fourierSlice (ofFourierSlice M) k = M k := by
  ext i j
  rw [fourierSlice_apply]
  have hfn : (fun r : Fin p ↦ ofFourierSlice M i j r) = vecIDFT (fun l ↦ M l i j) :=
    funext fun r ↦ by rw [ofFourierSlice_def, TTensor.mk_apply]
  rw [hfn, vecDFT_vecIDFT]

@[simp] theorem ofFourierSlice_fourierSlice {m n p : ℕ} [NeZero p] (C : TTensor m n p) :
    ofFourierSlice (fourierSlice C) = C := by
  apply TTensor.ext_apply; intro i j r
  rw [ofFourierSlice_def, TTensor.mk_apply]
  have heq : (fun k ↦ fourierSlice C k i j) = vecDFT (fun s ↦ C i j s) :=
    funext fun k ↦ fourierSlice_apply C k i j
  rw [heq]; exact congrFun (vecIDFT_vecDFT fun s ↦ C i j s) r

/-- Injectivity of `fourierSlice` when `p ≠ 0`. -/
theorem fourierSlice_injective {m n p : ℕ} [NeZero p] :
    Function.Injective (fourierSlice (m := m) (n := n) (p := p)) := by
  intro C D h
  rw [← ofFourierSlice_fourierSlice C, ← ofFourierSlice_fourierSlice D, h]

/-- Canonical trace equals the sum of traces of all Fourier frontal slices. -/
theorem trace_eq_sum_trace_fourierSlice {m p : ℕ} [NeZero p] (C : TTensor m m p) :
    C.trace = ∑ k : Fin p, (fourierSlice C k).trace := by
  rw [TTensor.trace_def]
  have hconj := congrArg Matrix.trace (bcirc_eq_blockDFTUnitary_conj C)
  rw [Matrix.trace_mul_cycle, conjTranspose_blockDFTUnitary_mul_self, Matrix.one_mul,
    trace_sliceBlockDiag] at hconj
  exact hconj

/-- Complex linear equivalence `TTensor m n p ≃ₗ[ℂ] (Fin p → Matrix (Fin m) (Fin n) ℂ)`. -/
noncomputable def fourierSliceEquiv (m n p : ℕ) [NeZero p] :
    TTensor m n p ≃ₗ[ℂ] (Fin p → Matrix (Fin m) (Fin n) ℂ) where
  toFun := fourierSlice
  invFun := ofFourierSlice
  left_inv := ofFourierSlice_fourierSlice
  right_inv M := funext fun k ↦ fourierSlice_ofFourierSlice M k
  map_add' C D := funext fun k ↦ fourierSlice_add C D k
  map_smul' c C := funext fun k ↦ fourierSlice_smul_complex c C k

@[simp] theorem fourierSliceEquiv_apply {m n p : ℕ} [NeZero p] (C : TTensor m n p) (k : Fin p) :
    fourierSliceEquiv m n p C k = fourierSlice C k := by rfl

@[simp] theorem fourierSliceEquiv_symm_apply {m n p : ℕ} [NeZero p]
    (M : Fin p → Matrix (Fin m) (Fin n) ℂ) :
    (fourierSliceEquiv m n p).symm M = ofFourierSlice M := by rfl

/-- Unital `StarAlgEquiv` `TTensor m m p ≃⋆ₐ[ℂ] (Fin p → Matrix (Fin m) (Fin m) ℂ)`. -/
noncomputable def fourierSliceAlgEquiv (m p : ℕ) [NeZero p] :
    TTensor m m p ≃⋆ₐ[ℂ] (Fin p → Matrix (Fin m) (Fin m) ℂ) where
  toEquiv := (fourierSliceEquiv m m p).toEquiv
  map_mul' C D := funext fun k ↦ fourierSlice_mul C D k
  map_add' C D := funext fun k ↦ fourierSlice_add C D k
  map_smul' c C := funext fun k ↦ fourierSlice_smul_complex c C k
  map_star' C := funext fun k ↦ fourierSlice_star C k

@[simp] theorem fourierSliceAlgEquiv_apply {m p : ℕ} [NeZero p] (C : TTensor m m p) (k : Fin p) :
    fourierSliceAlgEquiv m p C k = fourierSlice C k := by rfl

@[simp] theorem fourierSliceAlgEquiv_symm_apply {m p : ℕ} [NeZero p]
    (M : Fin p → Matrix (Fin m) (Fin m) ℂ) :
    (fourierSliceAlgEquiv m p).symm M = ofFourierSlice M := by rfl

/-- Fourier characterization of Hermitian tensors. -/
theorem isTHermitian_iff_fourierSlice {m p : ℕ} [NeZero p] (C : TTensor m m p) :
    C.IsTHermitian ↔ ∀ k : Fin p, (fourierSlice C k).IsHermitian := by
  rw [TTensor.isTHermitian_def]
  constructor
  · intro h k
    rw [Matrix.IsHermitian, ← fourierSlice_conjTranspose, h]
  · intro h
    apply fourierSlice_injective
    ext k i j
    rw [fourierSlice_conjTranspose]
    exact congrFun (congrFun (h k).eq i) j

/-- Fourier characterization of unitary tensors. -/
theorem isTUnitary_iff_fourierSlice {m p : ℕ} [NeZero p] (U : TTensor m m p) :
    U.IsTUnitary ↔ ∀ k : Fin p, (fourierSlice U k) ∈ Matrix.unitaryGroup (Fin m) ℂ := by
  rw [TTensor.isTUnitary_def]
  simp only [Matrix.mem_unitaryGroup_iff]
  constructor
  · intro ⟨_, hR⟩ k
    have h := congrFun (congrArg fourierSlice hR) k
    rw [fourierSlice_tprod, fourierSlice_conjTranspose, fourierSlice_idTensor] at h
    exact h
  · intro h
    refine ⟨fourierSlice_injective (funext fun k ↦ ?_),
        fourierSlice_injective (funext fun k ↦ ?_)⟩
    · have hu := Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_unitaryGroup_iff.mpr (h k))
      rw [fourierSlice_tprod, fourierSlice_conjTranspose, fourierSlice_idTensor]
      exact hu
    · rw [fourierSlice_tprod, fourierSlice_conjTranspose, fourierSlice_idTensor]
      exact h k

private theorem dotProduct_mulVec_blockDFTUnitary_eq {m p : ℕ} [NeZero p]
    (C : TTensor m m p) (y : Fin p × Fin m → ℂ) :
    star (blockDFTUnitary m p *ᵥ y) ⬝ᵥ bcirc C *ᵥ (blockDFTUnitary m p *ᵥ y) =
      ∑ k : Fin p, star (fun i ↦ y (k, i)) ⬝ᵥ fourierSlice C k *ᵥ (fun i ↦ y (k, i)) := by
  let U := blockDFTUnitary m p
  have hconj := blockDFTUnitary_conj_bcirc C
  calc
    star (U *ᵥ y) ⬝ᵥ bcirc C *ᵥ (U *ᵥ y)
      = (star y ᵥ* Uᴴ) ⬝ᵥ (bcirc C *ᵥ (U *ᵥ y)) := by rw [Matrix.star_mulVec]
    _ = star y ⬝ᵥ (Uᴴ *ᵥ (bcirc C *ᵥ (U *ᵥ y))) := by
          exact (Matrix.dotProduct_mulVec (star y) Uᴴ (bcirc C *ᵥ (U *ᵥ y))).symm
    _ = star y ⬝ᵥ (Uᴴ * bcirc C * U) *ᵥ y := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = star y ⬝ᵥ sliceBlockDiag (fourierSlice C) *ᵥ y := by rw [hconj]
    _ = ∑ k : Fin p, star (fun i ↦ y (k, i)) ⬝ᵥ fourierSlice C k *ᵥ (fun i ↦ y (k, i)) := by
          simp [dotProduct, Matrix.mulVec, sliceBlockDiag_apply, Fintype.sum_prod_type]

/-- Fourier characterization of TPSD tensors. -/
theorem isTPSD_iff_fourierSlice_posSemidef {m p : ℕ} [NeZero p] (C : TTensor m m p) :
    C.IsTPSD ↔ ∀ k : Fin p, (fourierSlice C k).PosSemidef := by
  rw [TTensor.isTPSD_iff_bcirc]
  let U := blockDFTUnitary m p
  have hU_mul : Uᴴ * U = 1 := conjTranspose_blockDFTUnitary_mul_self m p
  have hU_mul' : U * Uᴴ = 1 := blockDFTUnitary_mul_conjTranspose_self m p
  constructor
  · intro hPSD k
    have htherm :=
      (isTHermitian_iff_fourierSlice C).mp ((TTensor.isTHermitian_iff_bcirc C).mpr hPSD.1)
    have hherm : (fourierSlice C k).IsHermitian := htherm k
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hherm, fun x ↦ ?_⟩
    let y : Fin p × Fin m → ℂ := fun ri ↦ if ri.1 = k then x ri.2 else 0
    have hquad := dotProduct_mulVec_blockDFTUnitary_eq C y
    have hsum : ∑ l : Fin p, star (fun i ↦ y (l, i)) ⬝ᵥ fourierSlice C l *ᵥ (fun i ↦ y (l, i)) =
        star x ⬝ᵥ fourierSlice C k *ᵥ x := by
      rw [Finset.sum_eq_single k]
      · simp [y]
      · intro l _ hlk; simp [y, hlk, dotProduct, Matrix.mulVec]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [← hsum, ← hquad]
    exact hPSD.dotProduct_mulVec_nonneg (U *ᵥ y)
  · intro hPSD
    have hherm : (bcirc C).IsHermitian :=
      (TTensor.isTHermitian_iff_bcirc C).mp
        ((isTHermitian_iff_fourierSlice C).mpr fun k ↦ (hPSD k).1)
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hherm, fun z ↦ ?_⟩
    let y : Fin p × Fin m → ℂ := Uᴴ *ᵥ z
    have hzy : U *ᵥ y = z := by
      change U *ᵥ (Uᴴ *ᵥ z) = z
      rw [Matrix.mulVec_mulVec, hU_mul', Matrix.one_mulVec]
    have hquad := dotProduct_mulVec_blockDFTUnitary_eq C y
    rw [hzy] at hquad
    rw [hquad]
    exact Finset.sum_nonneg fun k _ ↦ (hPSD k).dotProduct_mulVec_nonneg _

/-- Fourier characterization of TPD tensors. -/
theorem isTPD_iff_fourierSlice_posDef {m p : ℕ} [NeZero p] (C : TTensor m m p) :
    C.IsTPD ↔ ∀ k : Fin p, (fourierSlice C k).PosDef := by
  rw [TTensor.isTPD_iff_bcirc]
  let U := blockDFTUnitary m p
  have hU_mul : Uᴴ * U = 1 := conjTranspose_blockDFTUnitary_mul_self m p
  have hU_mul' : U * Uᴴ = 1 := blockDFTUnitary_mul_conjTranspose_self m p
  constructor
  · intro hPD k
    have htherm :=
      (isTHermitian_iff_fourierSlice C).mp ((TTensor.isTHermitian_iff_bcirc C).mpr hPD.1)
    have hherm : (fourierSlice C k).IsHermitian := htherm k
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hherm, fun x hx ↦ ?_⟩
    let y : Fin p × Fin m → ℂ := fun ri ↦ if ri.1 = k then x ri.2 else 0
    have hy0 : y ≠ 0 := by
      rcases Function.ne_iff.mp hx with ⟨i, hi⟩
      intro h; exact hi (by simpa [y] using congrFun h (k, i))
    have hz0 : U *ᵥ y ≠ 0 := by
      intro h
      have := congrArg (Uᴴ *ᵥ ·) h
      rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, hU_mul, Matrix.one_mulVec] at this
      exact hy0 this
    have hquad := dotProduct_mulVec_blockDFTUnitary_eq C y
    have hsum : ∑ l : Fin p, star (fun i ↦ y (l, i)) ⬝ᵥ fourierSlice C l *ᵥ (fun i ↦ y (l, i)) =
        star x ⬝ᵥ fourierSlice C k *ᵥ x := by
      rw [Finset.sum_eq_single k]
      · simp [y]
      · intro l _ hlk; simp [y, hlk, dotProduct, Matrix.mulVec]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [← hsum, ← hquad]
    exact hPD.dotProduct_mulVec_pos hz0
  · intro hPD
    have hherm : (bcirc C).IsHermitian :=
      (TTensor.isTHermitian_iff_bcirc C).mp
        ((isTHermitian_iff_fourierSlice C).mpr fun k ↦ (hPD k).1)
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hherm, fun z hz ↦ ?_⟩
    let y : Fin p × Fin m → ℂ := Uᴴ *ᵥ z
    have hzy : U *ᵥ y = z := by
      change U *ᵥ (Uᴴ *ᵥ z) = z
      rw [Matrix.mulVec_mulVec, hU_mul', Matrix.one_mulVec]
    have hy0 : y ≠ 0 := by
      intro h
      rw [h, Matrix.mulVec_zero] at hzy
      exact hz hzy.symm
    rcases Function.ne_iff.mp hy0 with ⟨⟨k₀, i₀⟩, hki⟩
    have hyk0 : (fun i ↦ y (k₀, i)) ≠ 0 := fun h ↦ hki (congrFun h i₀)
    have hquad := dotProduct_mulVec_blockDFTUnitary_eq C y
    rw [hzy] at hquad
    rw [hquad]
    refine Finset.sum_pos' (fun k _ ↦ (hPD k).posSemidef.dotProduct_mulVec_nonneg _)
      ⟨k₀, Finset.mem_univ k₀, (hPD k₀).dotProduct_mulVec_pos hyk0⟩

/-- Fourier characterization of the Loewner partial order `C ≤ D`. -/
theorem le_iff_fourierSlice_le {m p : ℕ} [NeZero p] {C D : TTensor m m p} :
    C ≤ D ↔ ∀ k : Fin p, fourierSlice C k ≤ fourierSlice D k := by
  rw [le_iff_sub_isTPSD, isTPSD_iff_fourierSlice_posSemidef]
  simp [Matrix.le_iff, fourierSlice_sub]

/-- Spectral operator norm invariance under unitary conjugation via Euclidean linear maps. -/
private theorem toEuclideanLin_mul_apply {ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    (A : Matrix ι₁ ι₂ ℂ) (B : Matrix ι₂ ι₃ ℂ) (x : EuclideanSpace ℂ ι₃) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]

private theorem toEuclideanLin_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℂ ι) :
    (1 : Matrix ι ι ℂ).toEuclideanLin x = x := by
  ext i
  simp [Matrix.toEuclideanLin]

private theorem l2_opNorm_unitary_conj {α β γ δ : Type*}
    [Fintype α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    (U : Matrix α β ℂ) (V : Matrix γ δ ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hVV : V * Vᴴ = 1)
    (M : Matrix β γ ℂ) : ‖U * M * V‖ = ‖M‖ := by
  classical
  have hL : ∀ x : EuclideanSpace ℂ β, ‖U.toEuclideanLin x‖ = ‖x‖ := fun x ↦ by
    have h1 : ⟪U.toEuclideanLin x, U.toEuclideanLin x⟫_ℂ = ⟪x, x⟫_ℂ := by
      calc
        ⟪U.toEuclideanLin x, U.toEuclideanLin x⟫_ℂ
          = ⟪x, (Uᴴ * U).toEuclideanLin x⟫_ℂ := by
              rw [toEuclideanLin_mul_apply, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
              exact (LinearMap.adjoint_inner_right _ _ _).symm
        _ = ⟪x, x⟫_ℂ := by rw [hU, toEuclideanLin_one_apply]
    have hsq : ‖U.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
      exact congrArg RCLike.re h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hR : ∀ y : EuclideanSpace ℂ δ, ‖V.toEuclideanLin y‖ = ‖y‖ := fun y ↦ by
    have h1 : ⟪V.toEuclideanLin y, V.toEuclideanLin y⟫_ℂ = ⟪y, y⟫_ℂ := by
      calc
        ⟪V.toEuclideanLin y, V.toEuclideanLin y⟫_ℂ
          = ⟪y, (Vᴴ * V).toEuclideanLin y⟫_ℂ := by
              rw [toEuclideanLin_mul_apply, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
              exact (LinearMap.adjoint_inner_right _ _ _).symm
        _ = ⟪y, y⟫_ℂ := by rw [hV, toEuclideanLin_one_apply]
    have hsq : ‖V.toEuclideanLin y‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
      exact congrArg RCLike.re h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hR_surj : Function.Surjective V.toEuclideanLin := fun z ↦
    ⟨Vᴴ.toEuclideanLin z, by rw [← toEuclideanLin_mul_apply, hVV, toEuclideanLin_one_apply]⟩
  have h_le : ‖U * M * V‖ ≤ ‖M‖ := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun y ↦ ?_
    change ‖(U * M * V).toEuclideanLin y‖ ≤ ‖M‖ * ‖y‖
    rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, hL]
    have hm : ‖M.toEuclideanLin (V.toEuclideanLin y)‖ ≤ ‖M‖ * ‖V.toEuclideanLin y‖ :=
      M.l2_opNorm_mulVec (V.toEuclideanLin y)
    rwa [hR] at hm
  have h_ge : ‖M‖ ≤ ‖U * M * V‖ := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    obtain ⟨y, hy⟩ := hR_surj x
    subst hy
    have hnorm : ‖M.toEuclideanLin (V.toEuclideanLin y)‖ =
        ‖(U * M * V).toEuclideanLin y‖ := by
      rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, hL]
    change ‖M.toEuclideanLin (V.toEuclideanLin y)‖ ≤ ‖U * M * V‖ * ‖V.toEuclideanLin y‖
    rw [hnorm, hR]
    exact (U * M * V).l2_opNorm_mulVec y
  exact le_antisymm h_le h_ge

/-- Operator norm of `sliceBlockDiag M` equals `⨆ k, ‖M k‖`. -/
theorem l2_opNorm_sliceBlockDiag {m n p : ℕ} [NeZero p]
    (M : Fin p → Matrix (Fin m) (Fin n) ℂ) :
    ‖sliceBlockDiag M‖ = ⨆ k : Fin p, ‖M k‖ := by
  have h_le : ‖sliceBlockDiag M‖ ≤ ⨆ k : Fin p, ‖M k‖ := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.iSup_nonneg fun k ↦ norm_nonneg (M k))
      fun y ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.iSup_nonneg fun k ↦ norm_nonneg (M k))
      (norm_nonneg y))]
    let yk : Fin p → EuclideanSpace ℂ (Fin n) := fun k ↦ WithLp.toLp 2 (fun i ↦ y (k, i))
    have hyn : ∑ k : Fin p, ‖yk k‖ ^ 2 = ‖y‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, yk, Fintype.sum_prod_type]
    have hAy : ‖(sliceBlockDiag M).toEuclideanLin y‖ ^ 2 =
        ∑ k : Fin p, ‖(M k).toEuclideanLin (yk k)‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2
      change ((sliceBlockDiag M) *ᵥ y.ofLp) (k, i) = ((M k) *ᵥ (yk k).ofLp) i
      simp [Matrix.mulVec, dotProduct, sliceBlockDiag_apply, Fintype.sum_prod_type, yk]
    change ‖(sliceBlockDiag M).toEuclideanLin y‖ ^ 2 ≤ ((⨆ k : Fin p, ‖M k‖) * ‖y‖) ^ 2
    rw [hAy, mul_pow, ← hyn, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hmk : ‖(M k).toEuclideanLin (yk k)‖ ≤ (⨆ l : Fin p, ‖M l‖) * ‖yk k‖ := by
      have h1 : ‖(M k).toEuclideanLin (yk k)‖ ≤ ‖M k‖ * ‖yk k‖ := (M k).l2_opNorm_mulVec (yk k)
      exact h1.trans (mul_le_mul_of_nonneg_right
        (le_ciSup (f := fun l : Fin p ↦ ‖M l‖) (Set.Finite.bddAbove (Set.finite_range _)) k)
        (norm_nonneg _))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hmk 2
  have h_ge : (⨆ k : Fin p, ‖M k‖) ≤ ‖sliceBlockDiag M‖ := by
    refine ciSup_le fun k ↦ ?_
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    let y : EuclideanSpace ℂ (Fin p × Fin n) :=
      WithLp.toLp 2 (fun lj ↦ if lj.1 = k then x lj.2 else 0)
    have hy : ‖y‖ = ‖x‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single k]
      · simp [y]
      · intro l _ hlk; simp [y, hlk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hAy : ‖(sliceBlockDiag M).toEuclideanLin y‖ = ‖(M k).toEuclideanLin x‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      have hterm : ∀ l : Fin p, ∑ i : Fin m, ‖(sliceBlockDiag M).toEuclideanLin y (l, i)‖ ^ 2 =
          if l = k then ∑ i : Fin m, ‖(M k).toEuclideanLin x i‖ ^ 2 else 0 := fun l ↦ by
        have hcoord : ∀ i : Fin m, (sliceBlockDiag M).toEuclideanLin y (l, i) =
            if l = k then (M k).toEuclideanLin x i else 0 := fun i ↦ by
          change ((sliceBlockDiag M) *ᵥ y.ofLp) (l, i) = if l = k then ((M k) *ᵥ x.ofLp) i else 0
          by_cases hlk : l = k
          · subst hlk
            simp [Matrix.mulVec, dotProduct, sliceBlockDiag_apply, Fintype.sum_prod_type, y]
          · simp [hlk, Matrix.mulVec, dotProduct, sliceBlockDiag_apply, Fintype.sum_prod_type, y]
        simp_rw [hcoord]
        by_cases hlk : l = k
        · subst hlk; simp
        · simp [hlk]
      simp_rw [hterm]
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk; simp [hlk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    change ‖((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (M k)) x‖ ≤
      ‖sliceBlockDiag M‖ * ‖x‖
    change ‖(M k).toEuclideanLin x‖ ≤ ‖sliceBlockDiag M‖ * ‖x‖
    rw [← hAy, ← hy]
    exact (sliceBlockDiag M).l2_opNorm_mulVec y
  exact le_antisymm h_le h_ge

/-- Spectral norm of a T-product tensor equals the maximum of Fourier slice operator norms. -/
theorem norm_eq_iSup_norm_fourierSlice {m n p : ℕ} [NeZero p] (C : TTensor m n p) :
    ‖C‖ = ⨆ k : Fin p, ‖fourierSlice C k‖ := by
  rw [norm_def, bcirc_eq_blockDFTUnitary_conj,
    l2_opNorm_unitary_conj
      (blockDFTUnitary m p) (blockDFTUnitary n p)ᴴ
      (conjTranspose_blockDFTUnitary_mul_self m p)
      (by rw [Matrix.conjTranspose_conjTranspose]; exact blockDFTUnitary_mul_conjTranspose_self n p)
      (by rw [Matrix.conjTranspose_conjTranspose]; exact conjTranspose_blockDFTUnitary_mul_self n p)
      (sliceBlockDiag (fourierSlice C)),
    l2_opNorm_sliceBlockDiag]

/-! ### 2.2 T-SVD, Hermitian Spectral Decomposition, Exponential/Logarithm & Spectral Mapping -/

/-- Matrix-level rectangular SVD: `M = U * S * Vᴴ` with `U ∈ U(m)`, `V ∈ U(n)`,
nonnegative real diagonal `S`, and nonincreasing entries `S i i = (σ_i : ℂ)`. -/
private theorem exists_matrix_svd {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    ∃ (U : Matrix (Fin m) (Fin m) ℂ) (S : Matrix (Fin m) (Fin n) ℂ)
      (V : Matrix (Fin n) (Fin n) ℂ) (σ : Fin (min m n) → ℝ),
      U ∈ Matrix.unitaryGroup (Fin m) ℂ ∧ V ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
      (∀ i, 0 ≤ σ i) ∧ Antitone σ ∧
      (∀ (i : Fin m) (j : Fin n),
        S i j = if h : (i : ℕ) = (j : ℕ) then
          (σ ⟨i.1, lt_min i.2 (h ▸ j.2)⟩ : ℂ) else 0) ∧
      M = U * S * Vᴴ := by
  let bₙ := EuclideanSpace.basisFun (Fin n) ℂ
  let bₘ := EuclideanSpace.basisFun (Fin m) ℂ
  obtain ⟨U₀, V₀, hM⟩ :=
    (M.toEuclideanLin).exists_linearIsometryEquiv_eq_comp_toLin_comp bₙ bₘ
  let σ : Fin (min m n) → ℝ := fun k ↦
    (M.toEuclideanLin).singularValues (k : ℕ)
  let S : Matrix (Fin m) (Fin n) ℂ :=
    Matrix.of fun (j : Fin m) (i : Fin n) ↦
      if (j : ℕ) = (i : ℕ) then ((M.toEuclideanLin).singularValues i : ℂ) else 0
  let U : Matrix (Fin m) (Fin m) ℂ :=
    LinearMap.toMatrix bₘ.toBasis bₘ.toBasis U₀.toLinearEquiv.toLinearMap
  let V₁ : Matrix (Fin n) (Fin n) ℂ :=
    LinearMap.toMatrix bₙ.toBasis bₙ.toBasis V₀.toLinearEquiv.toLinearMap
  have hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ :=
    U₀.toMatrix_mem_unitaryGroup bₘ bₘ
  have hV₁ : V₁ ∈ Matrix.unitaryGroup (Fin n) ℂ :=
    V₀.toMatrix_mem_unitaryGroup bₙ bₙ
  have hV : V₁ᴴ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change V₁ᴴ * (V₁ᴴ)ᴴ = 1
    rw [Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hV₁
  have hS : ∀ (i : Fin m) (j : Fin n),
      S i j = if h : (i : ℕ) = (j : ℕ) then
        (σ ⟨i.1, lt_min i.2 (h ▸ j.2)⟩ : ℂ) else 0 := fun i j ↦ by
    by_cases h : (i : ℕ) = (j : ℕ)
    · simp only [S, Matrix.of_apply, h, ↓reduceIte, ↓reduceDIte, σ]
    · simp only [S, Matrix.of_apply, h, ↓reduceIte, ↓reduceDIte]
  have hσ_nonneg : ∀ i, 0 ≤ σ i := fun i ↦ (M.toEuclideanLin).singularValues_nonneg _
  have hσ_anti : Antitone σ := fun a b hab ↦ by
    have hsq := (M.toEuclideanLin).sq_singularValues_antitone (show (a : ℕ) ≤ b by exact hab)
    have ha := hσ_nonneg a
    have hb := hσ_nonneg b
    nlinarith [sq_nonneg (σ a - σ b)]
  refine ⟨U, S, V₁ᴴ, σ, hU, hV, hσ_nonneg, hσ_anti, hS, ?_⟩
  have hVct : (V₁ᴴ)ᴴ = V₁ := by simp [Matrix.conjTranspose_conjTranspose]
  rw [hVct]
  have hcU : (U₀ : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EuclideanSpace ℂ (Fin m)) =
      U₀.toLinearEquiv.toLinearMap := by ext x; rfl
  have hcV : (V₀ : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) =
      V₀.toLinearEquiv.toLinearMap := by ext x; rfl
  rw [hcU, hcV] at hM
  have hmat := congrArg (LinearMap.toMatrix bₙ.toBasis bₘ.toBasis) hM
  rw [LinearMap.toMatrix_comp bₙ.toBasis bₘ.toBasis bₘ.toBasis,
    LinearMap.toMatrix_comp bₙ.toBasis bₙ.toBasis bₘ.toBasis,
    LinearMap.toMatrix_toLin, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.toMatrix_toLin, ← Matrix.mul_assoc] at hmat
  exact hmat

/-- **T-Singular Value Decomposition (Eq. (19))**: every `C : TTensor m n p` (with `p ≠ 0`)
factors as `C = U ⋆ S ⋆ Vᴴ` with unitary `U : TTensor m m p`, `V : TTensor n n p`, and
f-diagonal `S : TTensor m n p` whose Fourier slice `(i, j)` entries are real nonnegative
singular values sorted in nonincreasing order on every frequency slice. -/
theorem exists_tsvd {m n p : ℕ} [NeZero p] (C : TTensor m n p) :
    ∃ (U : TTensor m m p) (S : TTensor m n p) (V : TTensor n n p),
      U.IsTUnitary ∧ V.IsTUnitary ∧ S.IsFDiagonal ∧
      (∀ (k : Fin p) (i : Fin m) (j : Fin n),
        (i : ℕ) = (j : ℕ) → 0 ≤ (fourierSlice S k i j).re ∧ (fourierSlice S k i j).im = 0) ∧
      (∀ (k : Fin p) (i : Fin (min m n)) (j : Fin (min m n)), i ≤ j →
        (fourierSlice S k
          ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.min_le_left m n)⟩
          ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.min_le_right m n)⟩).re ≤
        (fourierSlice S k
          ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.min_le_left m n)⟩
          ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.min_le_right m n)⟩).re) ∧
      C = tprod (tprod U S) V.conjTranspose := by
  classical
  have hslice := fun k : Fin p ↦ exists_matrix_svd (fourierSlice C k)
  choose Uk Sk Vk σk hUk hVk hσ_nn hσ_anti hSk hCk using hslice
  refine ⟨ofFourierSlice Uk, ofFourierSlice Sk, ofFourierSlice Vk, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isTUnitary_iff_fourierSlice]
    intro k; rw [fourierSlice_ofFourierSlice]; exact hUk k
  · rw [isTUnitary_iff_fourierSlice]
    intro k; rw [fourierSlice_ofFourierSlice]; exact hVk k
  · rw [TTensor.isFDiagonal_iff]
    intro i j r hij
    rw [ofFourierSlice_def, TTensor.mk_apply, vecIDFT_apply]
    have hz : ∑ k : Fin p, Sk k i j *
        Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (k : ℂ) / (p : ℂ)) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [hSk k i j, dite_eq_right hij, zero_mul]
    rw [hz, mul_zero]
  · intro k i j hij
    rw [fourierSlice_ofFourierSlice, hSk k i j, dite_eq_left hij]
    exact ⟨hσ_nn k _, Complex.ofReal_im _⟩
  · intro k i j hij
    simp only [fourierSlice_ofFourierSlice]
    rw [hSk k _ _, dite_eq_left rfl, hSk k _ _, dite_eq_left rfl]
    simp only [Complex.ofReal_re]
    exact hσ_anti k hij
  · apply fourierSlice_injective
    ext k i j
    rw [fourierSlice_tprod, fourierSlice_tprod, fourierSlice_conjTranspose,
      fourierSlice_ofFourierSlice, fourierSlice_ofFourierSlice, fourierSlice_ofFourierSlice,
      ← hCk k]

/-- **Hermitian T-product spectral decomposition**: for every Hermitian tensor `B`, there exist
a unitary `U : TTensor m m p` and real f-diagonal `S : TTensor m m p` (whose Fourier slice
diagonal entries are real eigenvalues sorted descending on each slice) such that
`B = U ⋆ S ⋆ Uᴴ`. -/
theorem exists_hermitian_spectral_decomp {m p : ℕ} [NeZero p] {B : TTensor m m p}
    (hB : B.IsTHermitian) :
    ∃ (U S : TTensor m m p),
      U.IsTUnitary ∧ S.IsFDiagonal ∧ S.IsTHermitian ∧
      (∀ (k : Fin p) (i : Fin m),
        (fourierSlice S k i i).im = 0 ∧
        (fourierSlice S k i i).re =
          ((isTHermitian_iff_fourierSlice B).mp hB k).eigenvalues₀
            ⟨i.1, (Fintype.card_fin m).symm ▸ i.2⟩) ∧
      (∀ (k : Fin p) (i j : Fin m), i ≤ j →
        (fourierSlice S k j j).re ≤ (fourierSlice S k i i).re) ∧
      B = tprod (tprod U S) U.conjTranspose := by
  classical
  have hBk := (isTHermitian_iff_fourierSlice B).mp hB
  let e : Fin (Fintype.card (Fin m)) ≃ Fin m :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  let c : Fin m ≃ Fin (Fintype.card (Fin m)) := finCongr (Fintype.card_fin m).symm
  let π : Equiv.Perm (Fin m) := c.trans e
  let Uk : Fin p → Matrix (Fin m) (Fin m) ℂ := fun k ↦
    ((hBk k).eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ).submatrix id π
  let Sk : Fin p → Matrix (Fin m) (Fin m) ℂ := fun k ↦
    Matrix.diagonal fun i : Fin m ↦ (((hBk k).eigenvalues₀ (c i) : ℝ) : ℂ)
  have hUk_unitary : ∀ k : Fin p, Uk k ∈ Matrix.unitaryGroup (Fin m) ℂ := fun k ↦ by
    rw [Matrix.mem_unitaryGroup_iff]
    change Uk k * (Uk k)ᴴ = 1
    let U₀ : Matrix (Fin m) (Fin m) ℂ := (hBk k).eigenvectorUnitary
    change U₀.submatrix id π * (U₀.submatrix id π)ᴴ = 1
    rw [Matrix.conjTranspose_submatrix]
    rw [← Matrix.submatrix_mul U₀ U₀ᴴ id π id π.bijective]
    have hU : U₀ * U₀ᴴ = 1 := Unitary.coe_mul_star_self (hBk k).eigenvectorUnitary
    rw [hU]
    ext i j; simp [Matrix.one_apply]
  refine ⟨ofFourierSlice Uk, ofFourierSlice Sk, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isTUnitary_iff_fourierSlice]
    intro k; rw [fourierSlice_ofFourierSlice]; exact hUk_unitary k
  · rw [TTensor.isFDiagonal_iff]
    intro i j r hij
    rw [ofFourierSlice_def, TTensor.mk_apply, vecIDFT_apply]
    have hij' : i ≠ j := fun h ↦ hij (congrArg Fin.val h)
    have hz : ∑ k : Fin p, Sk k i j *
        Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (k : ℂ) / (p : ℂ)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [Sk, hij']
    rw [hz, mul_zero]
  · rw [isTHermitian_iff_fourierSlice]
    intro k; rw [fourierSlice_ofFourierSlice]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Sk]
    · simp [Sk, hij, Ne.symm hij]
  · intro k i
    rw [fourierSlice_ofFourierSlice]
    have hci : c i = ⟨i.1, (Fintype.card_fin m).symm ▸ i.2⟩ := Fin.ext rfl
    simp [Sk, hci]
  · intro k i j hij
    simp only [fourierSlice_ofFourierSlice]
    dsimp only [Sk]
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, Complex.ofReal_re, Complex.ofReal_re]
    exact (hBk k).eigenvalues₀_antitone hij
  · apply fourierSlice_injective
    ext k i j
    rw [fourierSlice_tprod, fourierSlice_tprod, fourierSlice_conjTranspose]
    simp only [fourierSlice_ofFourierSlice]
    have hspec := (hBk k).spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    let U₀ : Matrix (Fin m) (Fin m) ℂ := (hBk k).eigenvectorUnitary
    let D₀ : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal (RCLike.ofReal ∘ (hBk k).eigenvalues)
    have hD_eq : Sk k = D₀.submatrix π π := by
      ext a b
      by_cases hab : a = b
      · subst hab
        have hπ : π a = e (c a) := rfl
        simp only [Sk, D₀, Matrix.submatrix_apply, Matrix.diagonal_apply_eq, hπ,
          Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
        rw [(hBk k).eigenvalues_apply_equivOfCardEq (c a)]
      · have hne : π a ≠ π b := fun h ↦ hab (π.injective h)
        simp [Sk, D₀, hab, hne]
    have hmul : Uk k * Sk k * (Uk k)ᴴ = U₀ * D₀ * U₀ᴴ := by
      rw [hD_eq]
      change U₀.submatrix id π * D₀.submatrix π π * (U₀.submatrix id π)ᴴ = U₀ * D₀ * U₀ᴴ
      rw [Matrix.conjTranspose_submatrix]
      rw [← Matrix.submatrix_mul U₀ D₀ id π π π.bijective]
      rw [← Matrix.submatrix_mul (U₀ * D₀) U₀ᴴ id π id π.bijective]
      ext a b; rfl
    rw [hmul]
    exact congrFun (congrFun hspec i) j

/-- **Corollary 1 (positive integer powers)**: for Hermitian `B = U ⋆ S ⋆ Uᴴ` (`U` unitary),
`B ^ n = U ⋆ S ^ n ⋆ Uᴴ` for every `n : ℕ`. -/
theorem tprod_pow_spectral_decomp {m p : ℕ} {B U S : TTensor m m p}
    (hU : U.IsTUnitary) (hB : B = tprod (tprod U S) U.conjTranspose) (k : ℕ) :
    B ^ k = tprod (tprod U (S ^ k)) U.conjTranspose := by
  induction k with
  | zero =>
    have hU' : tprod U U.conjTranspose = idTensor m p := ((TTensor.isTUnitary_def U).mp hU).2
    simpa [pow_zero] using hU'.symm
  | succ k ih =>
    have hU' : tprod U.conjTranspose U = idTensor m p := ((TTensor.isTUnitary_def U).mp hU).1
    rw [pow_succ, pow_succ, ih, hB]
    change tprod (tprod (tprod U (S ^ k)) U.conjTranspose)
        (tprod (tprod U S) U.conjTranspose) =
      tprod (tprod U (tprod (S ^ k) S)) U.conjTranspose
    calc
      tprod (tprod (tprod U (S ^ k)) U.conjTranspose) (tprod (tprod U S) U.conjTranspose)
        = tprod (tprod U (tprod (S ^ k) (tprod U.conjTranspose U))) (tprod S U.conjTranspose) := by
          simp only [tprod_assoc]
      _ = tprod (tprod U (tprod (S ^ k) S)) U.conjTranspose := by
          rw [hU', tprod_idTensor]; simp only [tprod_assoc]

/-- **Corollary 1 (integer powers)**: for `B = U ⋆ S ⋆ Uᴴ` with `U` unitary and two-sided inverse
`Sinv` of `S` (`Sinv ⋆ S = I` and `S ⋆ Sinv = I`), nonnegative integer powers satisfy
`U ⋆ S ^ n ⋆ Uᴴ = B ^ n`, and for negative integers `-(n + 1)` the tensor
`U ⋆ Sinv ^ (n + 1) ⋆ Uᴴ` is the two-sided inverse of `B ^ (n + 1)`. -/
theorem tprod_zpow_spectral_decomp {m p : ℕ} {B U S Sinv : TTensor m m p}
    (hU : U.IsTUnitary) (hB : B = tprod (tprod U S) U.conjTranspose)
    (hSL : tprod Sinv S = idTensor m p) (hSR : tprod S Sinv = idTensor m p) (k : ℤ) :
    let Bk : TTensor m m p :=
      tprod (tprod U (Int.casesOn k (fun n ↦ S ^ n) (fun n ↦ Sinv ^ (n + 1)))) U.conjTranspose
    Int.casesOn k (fun n ↦ Bk = B ^ n)
      (fun n ↦ tprod Bk (B ^ (n + 1)) = idTensor m p ∧
        tprod (B ^ (n + 1)) Bk = idTensor m p) := by
  have hSinv_pow_L : ∀ n : ℕ, tprod (Sinv ^ n) (S ^ n) = idTensor m p := fun n ↦ by
    induction n with
    | zero => simp [pow_zero]
    | succ n ih =>
      rw [pow_succ' Sinv n, pow_succ S n]
      change tprod (tprod Sinv (Sinv ^ n)) (tprod (S ^ n) S) = idTensor m p
      calc
        tprod (tprod Sinv (Sinv ^ n)) (tprod (S ^ n) S)
          = tprod Sinv (tprod (tprod (Sinv ^ n) (S ^ n)) S) := by simp only [tprod_assoc]
        _ = idTensor m p := by rw [ih, idTensor_tprod, hSL]
  have hSinv_pow_R : ∀ n : ℕ, tprod (S ^ n) (Sinv ^ n) = idTensor m p := fun n ↦ by
    induction n with
    | zero => simp [pow_zero]
    | succ n ih =>
      rw [pow_succ' S n, pow_succ Sinv n]
      change tprod (tprod S (S ^ n)) (tprod (Sinv ^ n) Sinv) = idTensor m p
      calc
        tprod (tprod S (S ^ n)) (tprod (Sinv ^ n) Sinv)
          = tprod S (tprod (tprod (S ^ n) (Sinv ^ n)) Sinv) := by simp only [tprod_assoc]
        _ = idTensor m p := by rw [ih, idTensor_tprod, hSR]
  have hU1 : tprod U.conjTranspose U = idTensor m p := ((TTensor.isTUnitary_def U).mp hU).1
  have hU2 : tprod U U.conjTranspose = idTensor m p := ((TTensor.isTUnitary_def U).mp hU).2
  cases k with
  | ofNat n =>
    exact (tprod_pow_spectral_decomp hU hB n).symm
  | negSucc n =>
    dsimp only
    rw [tprod_pow_spectral_decomp hU hB (n + 1)]
    constructor
    · calc
        tprod (tprod (tprod U (Sinv ^ (n + 1))) U.conjTranspose)
            (tprod (tprod U (S ^ (n + 1))) U.conjTranspose)
          = tprod (tprod U (tprod (Sinv ^ (n + 1)) (tprod U.conjTranspose U)))
              (tprod (S ^ (n + 1)) U.conjTranspose) := by
            simp only [tprod_assoc]
        _ = tprod (tprod U (tprod (Sinv ^ (n + 1)) (S ^ (n + 1)))) U.conjTranspose := by
            rw [hU1, tprod_idTensor]; simp only [tprod_assoc]
        _ = idTensor m p := by rw [hSinv_pow_L, tprod_idTensor, hU2]
    · calc
        tprod (tprod (tprod U (S ^ (n + 1))) U.conjTranspose)
            (tprod (tprod U (Sinv ^ (n + 1))) U.conjTranspose)
          = tprod (tprod U (tprod (S ^ (n + 1)) (tprod U.conjTranspose U)))
              (tprod (Sinv ^ (n + 1)) U.conjTranspose) := by
            simp only [tprod_assoc]
        _ = tprod (tprod U (tprod (S ^ (n + 1)) (Sinv ^ (n + 1)))) U.conjTranspose := by
            rw [hU1, tprod_idTensor]; simp only [tprod_assoc]
        _ = idTensor m p := by rw [hSinv_pow_R, tprod_idTensor, hU2]

end Papers.arxiv_2107_06285
