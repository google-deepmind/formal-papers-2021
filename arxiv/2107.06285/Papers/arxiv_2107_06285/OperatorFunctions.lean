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

public import Papers.arxiv_2107_06285.Eigenanalysis

import PaperLib.Analysis.Matrix.LiebConcavity
import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Exponential.Log

/-!
# T-Product Tensor Operator Monotonicity, Convexity, Concavity, and Logarithm

This module formalizes the T-product tensor operator monotonicity, convexity, concavity,
commutativity of spectrum/functional calculus, Chansangiam's equivalence (repaired), and
logarithm monotonicity/concavity from Section 2.4 of Shih Yu Chang and Yimin Wei,
*T-product Tensors—Part I: Inequalities* (`arXiv:2107.06285v2`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2107.06285».IsTTensorMonotoneOn`,
  `Papers.«arxiv-2107.06285».IsTTensorAntitoneOn`,
  `Papers.«arxiv-2107.06285».IsTTensorConvexOn`,
  `Papers.«arxiv-2107.06285».IsTTensorConcaveOn`.
- `Papers.«arxiv-2107.06285».charpoly_bcirc_tprod_comm`,
  `Papers.«arxiv-2107.06285».spectrum_tprod_comm`,
  `Papers.«arxiv-2107.06285».tprod_cfcTensor_conjTranspose_mul_eq`.
- `Papers.«arxiv-2107.06285».isTTensorMonotoneOn_Ioi_tfae`,
  `Papers.«arxiv-2107.06285».IsTTensorConcaveOn.inv_isTTensorConvexOn`.
- `Papers.«arxiv-2107.06285».log_le_log_of_le`,
  `Papers.«arxiv-2107.06285».isTTensorMonotoneOn_log`,
  `Papers.«arxiv-2107.06285».log_concaveOn_tpd`,
  `Papers.«arxiv-2107.06285».isTTensorConcaveOn_log`.

## Source correspondence

- Eqs. (36)–(37) (`TProd_PI_Inequalities_v1.tex:700-713`): `IsTTensorMonotoneOn`,
  `IsTTensorAntitoneOn`, `IsTTensorConvexOn`, `IsTTensorConcaveOn`.
- `\label{lma:1.5.7 Hiai paper 2010}` (`TProd_PI_Inequalities_v1.tex:728-756`):
  `charpoly_bcirc_tprod_comm`, `spectrum_tprod_comm`.
- `\label{lma:2.5.1 Hiai paper 2010}` (`TProd_PI_Inequalities_v1.tex:758-784`):
  `tprod_cfcTensor_conjTranspose_mul_eq`.
- `\label{lma:cor 12 from operator survey}` (`TProd_PI_Inequalities_v1.tex:790-804`, repaired):
  `isTTensorMonotoneOn_Ioi_tfae`, `IsTTensorConcaveOn.inv_isTTensorConvexOn`.
- `\label{lma:log monotone and concave}` (`TProd_PI_Inequalities_v1.tex:809-827`):
  `log_le_log_of_le`, `isTTensorMonotoneOn_log`, `log_concaveOn_tpd`,
  `isTTensorConcaveOn_log`.
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator
  MatrixOrder Topology

namespace Papers.arxiv_2107_06285

/-! ### 1. Operator Monotonicity, Antitonicity, Convexity, and Concavity Definitions -/

/-- A function `f : ℝ → ℝ` is T-product tensor monotone on `I ⊆ ℝ`. -/
def IsTTensorMonotoneOn (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ (m p : ℕ) [NeZero p] (C D : TTensor m m p),
    C.IsTHermitian → D.IsTHermitian →
    spectrum ℝ (bcirc C) ⊆ I → spectrum ℝ (bcirc D) ⊆ I →
    C ≤ D → C.cfcTensor f ≤ D.cfcTensor f

/-- Definitional unfolding of `IsTTensorMonotoneOn`. -/
theorem isTTensorMonotoneOn_def (I : Set ℝ) (f : ℝ → ℝ) :
    IsTTensorMonotoneOn I f ↔
      ∀ (m p : ℕ) [NeZero p] (C D : TTensor m m p),
        C.IsTHermitian → D.IsTHermitian →
        spectrum ℝ (bcirc C) ⊆ I → spectrum ℝ (bcirc D) ⊆ I →
        C ≤ D → C.cfcTensor f ≤ D.cfcTensor f := by rfl

/-- A function `f : ℝ → ℝ` is T-product tensor antitone on `I ⊆ ℝ`. -/
def IsTTensorAntitoneOn (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ (m p : ℕ) [NeZero p] (C D : TTensor m m p),
    C.IsTHermitian → D.IsTHermitian →
    spectrum ℝ (bcirc C) ⊆ I → spectrum ℝ (bcirc D) ⊆ I →
    C ≤ D → D.cfcTensor f ≤ C.cfcTensor f

/-- Definitional unfolding of `IsTTensorAntitoneOn`. -/
theorem isTTensorAntitoneOn_def (I : Set ℝ) (f : ℝ → ℝ) :
    IsTTensorAntitoneOn I f ↔
      ∀ (m p : ℕ) [NeZero p] (C D : TTensor m m p),
        C.IsTHermitian → D.IsTHermitian →
        spectrum ℝ (bcirc C) ⊆ I → spectrum ℝ (bcirc D) ⊆ I →
        C ≤ D → D.cfcTensor f ≤ C.cfcTensor f := by rfl

/-- A function `f : ℝ → ℝ` is T-product tensor convex on `I ⊆ ℝ`. -/
def IsTTensorConvexOn (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ (m p : ℕ) [NeZero p] (C D : TTensor m m p),
    C.IsTHermitian → D.IsTHermitian →
    spectrum ℝ (bcirc C) ⊆ I → spectrum ℝ (bcirc D) ⊆ I →
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (t • C + (1 - t) • D).cfcTensor f ≤ t • C.cfcTensor f + (1 - t) • D.cfcTensor f

/-- Definitional unfolding of `IsTTensorConvexOn`. -/
theorem isTTensorConvexOn_def (I : Set ℝ) (f : ℝ → ℝ) :
    IsTTensorConvexOn I f ↔
      ∀ (m p : ℕ) [NeZero p] (C D : TTensor m m p),
        C.IsTHermitian → D.IsTHermitian →
        spectrum ℝ (bcirc C) ⊆ I → spectrum ℝ (bcirc D) ⊆ I →
        ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
          (t • C + (1 - t) • D).cfcTensor f ≤ t • C.cfcTensor f + (1 - t) • D.cfcTensor f := by
  rfl

/-- A function `f : ℝ → ℝ` is T-product tensor concave on `I ⊆ ℝ` if `-f` is T-product tensor
convex on `I`. -/
def IsTTensorConcaveOn (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  IsTTensorConvexOn I (fun x ↦ -f x)

/-- Definitional unfolding of `IsTTensorConcaveOn`. -/
theorem isTTensorConcaveOn_def (I : Set ℝ) (f : ℝ → ℝ) :
    IsTTensorConcaveOn I f ↔ IsTTensorConvexOn I (fun x ↦ -f x) := by rfl

private lemma isHermitian_smul_real {ι : Type*} {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (r : ℝ) : (r • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]

private lemma isTHermitian_combo {m p : ℕ} {C D : TTensor m m p}
    (hC : C.IsTHermitian) (hD : D.IsTHermitian) (a b : ℝ) :
    (a • C + b • D).IsTHermitian := by
  rw [TTensor.isTHermitian_iff_bcirc, bcirc_add, bcirc_smul_real, bcirc_smul_real]
  exact (isHermitian_smul_real ((TTensor.isTHermitian_iff_bcirc C).mp hC) a).add
    (isHermitian_smul_real ((TTensor.isTHermitian_iff_bcirc D).mp hD) b)

private lemma cfcTensor_neg_fun {m p : ℕ} [NeZero p] {C : TTensor m m p} (hC : C.IsTHermitian)
    (f : ℝ → ℝ) : C.cfcTensor (fun x ↦ -f x) = -(C.cfcTensor f) := by
  have hbC := (TTensor.isTHermitian_iff_bcirc C).mp hC
  apply bcirc_injective
  rw [bcirc_cfcTensor _ hC, bcirc_neg, bcirc_cfcTensor f hC, hbC.cfc_eq, hbC.cfc_eq,
    Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Unitary.conjStarAlgAut_apply, ← Matrix.neg_mul, ← Matrix.mul_neg]
  congr 2; ext i j; by_cases hij : i = j <;> simp [hij]

/-- Direct inequality characterization of `IsTTensorConcaveOn`. -/
theorem isTTensorConcaveOn_iff (I : Set ℝ) (f : ℝ → ℝ) :
    IsTTensorConcaveOn I f ↔
      ∀ (m p : ℕ) [NeZero p] (C D : TTensor m m p),
        C.IsTHermitian → D.IsTHermitian →
        spectrum ℝ (bcirc C) ⊆ I → spectrum ℝ (bcirc D) ⊆ I →
        ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
          t • C.cfcTensor f + (1 - t) • D.cfcTensor f ≤ (t • C + (1 - t) • D).cfcTensor f := by
  rw [isTTensorConcaveOn_def, isTTensorConvexOn_def]
  constructor <;> intro h m p _ C D hC hD hCI hDI t ht0 ht1
  · have hE : (t • C + (1 - t) • D).IsTHermitian := isTHermitian_combo hC hD t (1 - t)
    have hle := h m p C D hC hD hCI hDI t ht0 ht1
    rw [cfcTensor_neg_fun hE, cfcTensor_neg_fun hC, cfcTensor_neg_fun hD, smul_neg, smul_neg,
      ← neg_add] at hle
    exact neg_le_neg_iff.mp hle
  · have hE : (t • C + (1 - t) • D).IsTHermitian := isTHermitian_combo hC hD t (1 - t)
    rw [cfcTensor_neg_fun hE, cfcTensor_neg_fun hC, cfcTensor_neg_fun hD, smul_neg, smul_neg,
      ← neg_add]
    exact neg_le_neg (h m p C D hC hD hCI hDI t ht0 ht1)

/-! ### 2. Hiai Lemmas 1.5.7 and 2.5.1 -/

/-- Characteristic polynomial of `bcirc (tprod C D)` equals that of `bcirc (tprod D C)`. -/
theorem charpoly_bcirc_tprod_comm {m p : ℕ} (C D : TTensor m m p) :
    (bcirc (tprod C D)).charpoly = (bcirc (tprod D C)).charpoly := by
  rw [bcirc_tprod, bcirc_tprod, Matrix.charpoly_mul_comm]

private lemma mul_eq_one_comm_mat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hAB : A * B = 1) : B * A = 1 := by
  have hdet : IsUnit A.det := isUnit_iff_ne_zero.mpr <|
    left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hAB, Matrix.det_one])
  have hB : B = A⁻¹ := (Matrix.inv_eq_right_inv hAB).symm
  rw [hB]; exact Matrix.nonsing_inv_mul A hdet

private lemma isUnit_of_mul_eq_one_mat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hAB : A * B = 1) : IsUnit A :=
  ⟨⟨A, B, hAB, mul_eq_one_comm_mat hAB⟩, rfl⟩

private lemma mulVec_injective_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : IsUnit A) : Function.Injective A.mulVec := by
  rcases hA with ⟨u, rfl⟩
  intro x y hxy
  have h := congrArg (u.inv *ᵥ ·) hxy
  simpa [Matrix.mulVec_mulVec, u.inv_val] using h

private lemma isUnit_sliceBlockDiag_iff {m p : ℕ} (M : Fin p → Matrix (Fin m) (Fin m) ℂ) :
    IsUnit (sliceBlockDiag M) ↔ ∀ k : Fin p, IsUnit (M k) := by
  constructor
  · intro h k
    rcases h with ⟨u, hu⟩
    refine ⟨⟨M k, Matrix.of fun i j ↦ u.inv (k, i) (k, j), ?_, ?_⟩, rfl⟩
    · ext i j
      have hmul := congrFun (congrFun u.val_inv (k, i)) (k, j)
      rw [hu, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single k] at hmul
      · simp only [sliceBlockDiag_apply, ↓reduceIte, Matrix.one_apply, Prod.mk.injEq,
          true_and] at hmul
        simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply] using hmul
      · intro r _ hrk; simp [Ne.symm hrk]
      · intro hk0; exact absurd (Finset.mem_univ k) hk0
    · ext i j
      have hmul := congrFun (congrFun u.inv_val (k, i)) (k, j)
      rw [hu, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single k] at hmul
      · simp only [sliceBlockDiag_apply, ↓reduceIte, Matrix.one_apply, Prod.mk.injEq,
          true_and] at hmul
        simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply] using hmul
      · intro r _ hrk; simp [hrk]
      · intro hk0; exact absurd (Finset.mem_univ k) hk0
  · intro h
    choose u hu using h
    refine ⟨⟨sliceBlockDiag (fun k ↦ (u k).val), sliceBlockDiag (fun k ↦ (u k).inv), ?_, ?_⟩,
      by simp [hu]⟩ <;> simp

private lemma isUnit_iff_isUnit_bcirc {m p : ℕ} [NeZero p] (X : TTensor m m p) :
    IsUnit X ↔ IsUnit (bcirc X) := by
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨⟨bcirc u.val, bcirc u.inv, ?_, ?_⟩, rfl⟩
    · rw [← bcirc_mul, u.val_inv, bcirc_one]
    · rw [← bcirc_mul, u.inv_val, bcirc_one]
  · intro hU
    have hblock : IsUnit (sliceBlockDiag (fourierSlice X)) := by
      rw [← blockDFTUnitary_conj_bcirc X]
      exact ((isUnit_of_mul_eq_one_mat (conjTranspose_blockDFTUnitary_mul_self m p)).mul hU).mul
        (isUnit_of_mul_eq_one_mat (blockDFTUnitary_mul_conjTranspose_self m p))
    choose u hu using (isUnit_sliceBlockDiag_iff (fourierSlice X)).mp hblock
    refine ⟨⟨X, ofFourierSlice fun k ↦ (u k).inv, ?_, ?_⟩, rfl⟩
    · apply fourierSlice_injective; ext k i j
      rw [fourierSlice_mul, fourierSlice_one, fourierSlice_ofFourierSlice, ← hu k, (u k).val_inv]
    · apply fourierSlice_injective; ext k i j
      rw [fourierSlice_mul, fourierSlice_one, fourierSlice_ofFourierSlice, ← hu k, (u k).inv_val]

/-- **Lemma `lma:1.5.7 Hiai paper 2010`**: `spectrum ℂ (tprod C D) = spectrum ℂ (tprod D C)`. -/
theorem spectrum_tprod_comm {m p : ℕ} (C D : TTensor m m p) :
    spectrum ℂ (tprod C D) = spectrum ℂ (tprod D C) := by
  by_cases hp : p = 0
  · subst hp
    have hEq : tprod C D = tprod D C := TTensor.ext_apply fun _ _ k ↦ Fin.elim0 k
    rw [hEq]
  · have : NeZero p := ⟨hp⟩
    ext lam
    by_cases hlam : lam = 0
    · subst hlam
      simp only [spectrum.zero_mem_iff, isUnit_iff_isUnit_bcirc, Matrix.isUnit_iff_isUnit_det,
        bcirc_tprod, Matrix.det_mul, mul_comm]
    · have hne : lam ∉ ({0} : Set ℂ) := by simpa using hlam
      have hset := spectrum.nonzero_mul_comm (𝕜 := ℂ) C D
      have hmem := Set.ext_iff.mp hset lam
      simpa only [Set.mem_sdiff, hne, not_false_eq_true, and_true, mul_eq_tprod] using hmem

/-- **Lemma `lma:2.5.1 Hiai paper 2010`**:
`tprod C ((tprod C.conjTranspose C).cfcTensor f) = tprod ((tprod C C.conjTranspose).cfcTensor f) C`.
-/
theorem tprod_cfcTensor_conjTranspose_mul_eq {m p : ℕ} [NeZero p] (C : TTensor m m p)
    (f : ℝ → ℝ) :
    tprod C ((tprod C.conjTranspose C).cfcTensor f) =
      tprod ((tprod C C.conjTranspose).cfcTensor f) C := by
  have h1 : (tprod C.conjTranspose C).IsTHermitian := by
    rw [TTensor.isTHermitian_iff_bcirc, bcirc_tprod, bcirc_conjTranspose]
    exact Matrix.isHermitian_conjTranspose_mul_self (bcirc C)
  have h2 : (tprod C C.conjTranspose).IsTHermitian := by
    rw [TTensor.isTHermitian_iff_bcirc, bcirc_tprod, bcirc_conjTranspose]
    exact Matrix.isHermitian_mul_conjTranspose_self (bcirc C)
  apply bcirc_injective
  rw [bcirc_tprod, bcirc_tprod, bcirc_cfcTensor f h1, bcirc_cfcTensor f h2,
    bcirc_tprod, bcirc_tprod, bcirc_conjTranspose]
  have hA : (bcirc C * (bcirc C)ᴴ).IsHermitian :=
    Matrix.isHermitian_mul_conjTranspose_self (bcirc C)
  have hB : ((bcirc C)ᴴ * bcirc C).IsHermitian :=
    Matrix.isHermitian_conjTranspose_mul_self (bcirc C)
  exact (hA.cfc_mul_eq_mul_cfc (V := bcirc C) hB (Matrix.mul_assoc _ _ _) f).symm

/-! ### 3. Matrix CFC Helpers and Equivalence for Chansangiam's Lemma -/

private lemma spectrum_subset_Ioi_iff_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    spectrum ℝ A ⊆ Set.Ioi 0 ↔ A.PosDef := by
  rw [hA.spectrum_real_eq_range_eigenvalues, Set.range_subset_iff, hA.posDef_iff_eigenvalues_pos]
  rfl

private lemma cfc_mul_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    cfc f A * cfc g A = cfc (fun x ↦ f x * g x) A := by
  rw [hA.cfc_eq f, hA.cfc_eq g, hA.cfc_eq (fun x ↦ f x * g x),
    Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_apply]
  have hU : star (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
      (hA.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    Unitary.coe_star_mul_self hA.eigenvectorUnitary
  let d₁ : ι → ℂ := RCLike.ofReal ∘ f ∘ hA.eigenvalues
  let d₂ : ι → ℂ := RCLike.ofReal ∘ g ∘ hA.eigenvalues
  calc
    (hA.eigenvectorUnitary : Matrix ι ι ℂ) * Matrix.diagonal d₁ *
        star (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
      ((hA.eigenvectorUnitary : Matrix ι ι ℂ) * Matrix.diagonal d₂ *
        star (hA.eigenvectorUnitary : Matrix ι ι ℂ))
      = (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
          (Matrix.diagonal d₁ * (star (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
            (hA.eigenvectorUnitary : Matrix ι ι ℂ)) * Matrix.diagonal d₂) *
          star (hA.eigenvectorUnitary : Matrix ι ι ℂ) := by simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        congr 2; ext i j; by_cases hij : i = j
        · subst hij; simp [d₁, d₂]
        · simp [hij]

private lemma cfc_add_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    cfc f A + cfc g A = cfc (fun x ↦ f x + g x) A := by
  rw [hA.cfc_eq f, hA.cfc_eq g, hA.cfc_eq (fun x ↦ f x + g x),
    Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_apply,
    ← Matrix.add_mul, ← Matrix.mul_add]
  congr 2; ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma cfc_const_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (c : ℝ) :
    cfc (fun _ : ℝ ↦ c) A = c • (1 : Matrix ι ι ℂ) := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hU' : (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
      star (hA.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hdiag : Matrix.diagonal (RCLike.ofReal ∘ (fun _ : ℝ ↦ c) ∘ hA.eigenvalues) =
      c • (1 : Matrix ι ι ℂ) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [Complex.real_smul]
    · simp [hij]
  rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU']

private lemma cfc_congr_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {f g : ℝ → ℝ}
    (hfg : ∀ i, f (hA.eigenvalues i) = g (hA.eigenvalues i)) :
    cfc f A = cfc g A := by
  rw [hA.cfc_eq f, hA.cfc_eq g, Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_apply]
  congr 2; ext i j; by_cases hij : i = j
  · subst hij; simp [hfg i]
  · simp [hij]

private lemma cfc_comp_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    cfc f (cfc g A) = cfc (fun x ↦ f (g x)) A := by
  have hB : (cfc g A).IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate g A)
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  let dg : ι → ℂ := fun i ↦ (g (hA.eigenvalues i) : ℂ)
  let dfg : ι → ℂ := fun i ↦ (f (g (hA.eigenvalues i)) : ℂ)
  have hD : (Matrix.diagonal dg).IsHermitian := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [dg]
    · simp [hij, Ne.symm hij]
  have hBD : cfc g A * U = U * Matrix.diagonal dg := by
    rw [hA.cfc_eq g, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    calc
      U * Matrix.diagonal dg * Uᴴ * U = U * Matrix.diagonal dg * (Uᴴ * U) := by
        simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal dg := by rw [hUU, Matrix.mul_one]
  have hcfcD : cfc f (Matrix.diagonal dg) = Matrix.diagonal dfg := by
    have hdiag_cfc : ∀ j : ι,
        cfc f (Matrix.diagonal dg) * Matrix.single j (0 : Fin 1) (1 : ℂ) =
          Matrix.single j (0 : Fin 1) (1 : ℂ) *
            Matrix.diagonal (fun _ : Fin 1 ↦ dfg j) := fun j ↦ by
      have hscalar : (Matrix.diagonal (fun _ : Fin 1 ↦ dg j)).IsHermitian := by
        ext a b; simp [Fin.eq_zero a, Fin.eq_zero b, dg]
      have hinter : Matrix.diagonal dg * Matrix.single j (0 : Fin 1) (1 : ℂ) =
          Matrix.single j (0 : Fin 1) (1 : ℂ) * Matrix.diagonal (fun _ : Fin 1 ↦ dg j) := by
        ext i a; rw [Fin.eq_zero a]
        simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.single_apply]
        by_cases hij : i = j
        · subst hij; simp
        · simp [Ne.symm hij]
      have hc := hD.cfc_mul_eq_mul_cfc hscalar hinter f
      have hsc_eq : cfc f (Matrix.diagonal (fun _ : Fin 1 ↦ dg j)) =
          Matrix.diagonal (fun _ : Fin 1 ↦ dfg j) := by
        have htr : (hscalar.eigenvalues 0 : ℂ) = dg j := by
          have ht := hscalar.trace_eq_sum_eigenvalues
          simp [Matrix.trace] at ht
          exact_mod_cast ht.symm
        have heig : hscalar.eigenvalues 0 = g (hA.eigenvalues j) :=
          Complex.ofReal_injective htr
        have hUs : (hscalar.eigenvectorUnitary : Matrix (Fin 1) (Fin 1) ℂ) *
            star (hscalar.eigenvectorUnitary : Matrix (Fin 1) (Fin 1) ℂ) = 1 :=
          Unitary.coe_mul_star_self hscalar.eigenvectorUnitary
        rw [hscalar.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
        have hd : Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ f ∘ hscalar.eigenvalues) =
            (f (g (hA.eigenvalues j))) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
          ext a b; rw [Fin.eq_zero a, Fin.eq_zero b]
          simp [heig, Complex.real_smul]
        rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUs]
        ext a b; rw [Fin.eq_zero a, Fin.eq_zero b]; simp [dfg, Complex.real_smul]
      rwa [hsc_eq] at hc
    ext i j
    have hij := congrFun (congrFun (hdiag_cfc j) i) 0
    simp only [Matrix.mul_apply, Matrix.single_apply] at hij
    rw [Finset.sum_eq_single j] at hij
    · by_cases heq : i = j
      · subst heq; simpa using hij
      · simpa [heq, Ne.symm heq] using hij
    · intro k _ hk; simp [Ne.symm hk]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hc := hB.cfc_mul_eq_mul_cfc hD hBD f
  rw [hcfcD] at hc
  rw [hA.cfc_eq (fun x ↦ f (g x)), Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  calc
    cfc f (cfc g A) = cfc f (cfc g A) * (U * Uᴴ) := by rw [hUU', Matrix.mul_one]
    _ = (cfc f (cfc g A) * U) * Uᴴ := by rw [Matrix.mul_assoc]
    _ = U * Matrix.diagonal dfg * Uᴴ := by rw [hc]

private lemma cfc_posDef_of_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) {f : ℝ → ℝ} (hf : ∀ x > 0, 0 < f x) :
    (cfc f A).PosDef := by
  have hAh := hA.isHermitian
  rw [hAh.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hdiag : (Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ f ∘ hAh.eigenvalues)).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    have hi : 0 < hAh.eigenvalues i := (hAh.posDef_iff_eigenvalues_pos.mp hA) i
    simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    exact_mod_cast hf _ hi
  let U : Matrix ι ι ℂ := hAh.eigenvectorUnitary
  have hU_unit : IsUnit Uᴴ :=
    isUnit_of_mul_eq_one_mat (Unitary.coe_star_mul_self hAh.eigenvectorUnitary)
  have hconj := hdiag.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hU_unit)
  rw [Matrix.conjTranspose_conjTranspose] at hconj
  exact hconj

private lemma posDef_fromBlocks_diag {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) : (Matrix.fromBlocks A 0 0 B).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hA.isHermitian.eq,
    hB.isHermitian.eq, Matrix.conjTranspose_zero], fun v hv ↦ ?_⟩
  let v₁ : Fin m → ℂ := fun i ↦ v (Sum.inl i)
  let v₂ : Fin m → ℂ := fun i ↦ v (Sum.inr i)
  have hquad : star v ⬝ᵥ Matrix.fromBlocks A 0 0 B *ᵥ v =
      star v₁ ⬝ᵥ A *ᵥ v₁ + star v₂ ⬝ᵥ B *ᵥ v₂ := by
    simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, v₁, v₂]
  rw [hquad]
  have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA.posSemidef).2 v₁
  have h2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hB.posSemidef).2 v₂
  by_cases hv1 : v₁ = 0
  · have hv2 : v₂ ≠ 0 := by
      intro h0; apply hv; ext s; cases s with
      | inl i => exact congrFun hv1 i
      | inr i => exact congrFun h0 i
    have hpos2 := (Matrix.posDef_iff_dotProduct_mulVec.mp hB).2 hv2
    simpa [hv1] using hpos2
  · have hpos1 := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hv1
    exact add_pos_of_pos_of_nonneg hpos1 h2

private lemma posDef_convex_combo {ι : Type*}
    {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (t • A + (1 - t) • B).PosDef := by
  rcases ht0.eq_or_lt with rfl | ht0'
  · simpa using hB
  · rcases ht1.eq_or_lt with rfl | ht1'
    · simpa using hA
    · exact (hA.smul ht0').add (hB.smul (sub_pos.mpr ht1'))

private lemma cfc_inv_eq_inv_cfc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) {f : ℝ → ℝ} (hf : ∀ x > 0, 0 < f x) :
    cfc (fun x ↦ (f x)⁻¹) A = (cfc f A)⁻¹ := by
  have hAh := hA.isHermitian
  have hmul : cfc f A * cfc (fun x ↦ (f x)⁻¹) A = 1 := by
    rw [cfc_mul_eq hAh]
    have h1 : cfc (fun x ↦ f x * (f x)⁻¹) A = cfc (fun _ : ℝ ↦ (1 : ℝ)) A :=
      cfc_congr_eigenvalues hAh fun i ↦
        mul_inv_cancel₀ (hf _ ((hAh.posDef_iff_eigenvalues_pos.mp hA) i)).ne'
    rw [h1, cfc_const_eq hAh, one_smul]
  exact (Matrix.inv_eq_right_inv hmul).symm

private lemma cfc_unitary_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A U : Matrix ι ι ℂ} (hA : A.IsHermitian) (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1)
    (f : ℝ → ℝ) :
    cfc f (Uᴴ * A * U) = Uᴴ * cfc f A * U := by
  have hUAU : (Uᴴ * A * U).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]
  have hinter : A * U = U * (Uᴴ * A * U) := by
    calc
      A * U = (U * Uᴴ) * A * U := by rw [hU', Matrix.one_mul]
      _ = U * (Uᴴ * A * U) := by simp only [Matrix.mul_assoc]
  have hcfc := hA.cfc_mul_eq_mul_cfc hUAU hinter f
  calc
    cfc f (Uᴴ * A * U) = (Uᴴ * U) * cfc f (Uᴴ * A * U) := by rw [hU, Matrix.one_mul]
    _ = Uᴴ * (U * cfc f (Uᴴ * A * U)) := by rw [Matrix.mul_assoc]
    _ = Uᴴ * (cfc f A * U) := by rw [hcfc]
    _ = Uᴴ * cfc f A * U := by rw [Matrix.mul_assoc]

private lemma cfc_fromBlocks_diag {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (f : ℝ → ℝ) :
    cfc f (Matrix.fromBlocks A 0 0 B) = Matrix.fromBlocks (cfc f A) 0 0 (cfc f B) := by
  have hM : (Matrix.fromBlocks A 0 0 B).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hA.eq, hB.eq,
      Matrix.conjTranspose_zero]
  let P₁ : Matrix (Fin m ⊕ Fin m) (Fin m) ℂ :=
    Matrix.of fun s j ↦ match s with | Sum.inl i => if i = j then 1 else 0 | Sum.inr _ => 0
  let P₂ : Matrix (Fin m ⊕ Fin m) (Fin m) ℂ :=
    Matrix.of fun s j ↦ match s with | Sum.inl _ => 0 | Sum.inr i => if i = j then 1 else 0
  have h1 : Matrix.fromBlocks A 0 0 B * P₁ = P₁ * A := by
    ext s j; cases s with
    | inl i => simp [P₁, Matrix.mul_apply, Fintype.sum_sum_type]
    | inr i => simp [P₁, Matrix.mul_apply, Fintype.sum_sum_type]
  have h2 : Matrix.fromBlocks A 0 0 B * P₂ = P₂ * B := by
    ext s j; cases s with
    | inl i => simp [P₂, Matrix.mul_apply, Fintype.sum_sum_type]
    | inr i => simp [P₂, Matrix.mul_apply, Fintype.sum_sum_type]
  have hc1 := hM.cfc_mul_eq_mul_cfc hA h1 f
  have hc2 := hM.cfc_mul_eq_mul_cfc hB h2 f
  ext s t
  cases s with
  | inl i =>
    cases t with
    | inl j =>
      have := congrFun (congrFun hc1 (Sum.inl i)) j
      simpa [P₁, Matrix.mul_apply, Fintype.sum_sum_type] using this
    | inr j =>
      have := congrFun (congrFun hc2 (Sum.inl i)) j
      simpa [P₂, Matrix.mul_apply, Fintype.sum_sum_type] using this
  | inr i =>
    cases t with
    | inl j =>
      have := congrFun (congrFun hc1 (Sum.inr i)) j
      simpa [P₁, Matrix.mul_apply, Fintype.sum_sum_type] using this
    | inr j =>
      have := congrFun (congrFun hc2 (Sum.inr i)) j
      simpa [P₂, Matrix.mul_apply, Fintype.sum_sum_type] using this

private lemma cfc_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f (A.reindex e e) = (cfc f A).reindex e e := by
  let P : Matrix κ ι ℂ := Matrix.of fun k i ↦ if k = e i then 1 else 0
  have hPA : A.reindex e e * P = P * A := by
    ext k j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, P, Matrix.of_apply]
    rw [Finset.sum_eq_single (e j), Finset.sum_eq_single (e.symm k)]
    · simp
    · intro i _ hi
      have : k ≠ e i := fun h ↦ hi (by simp [h])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro r _ hr; simp [hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hAe : (A.reindex e e).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_reindex, hA.eq]
  have hc := hAe.cfc_mul_eq_mul_cfc hA hPA f
  ext k l
  have hkl := congrFun (congrFun hc k) (e.symm l)
  simp only [Matrix.mul_apply, P, Matrix.of_apply, Equiv.apply_symm_apply] at hkl
  rw [Finset.sum_eq_single l, Finset.sum_eq_single (e.symm k)] at hkl
  · simpa [Matrix.reindex_apply] using hkl
  · intro i _ hi
    have : k ≠ e i := fun h ↦ hi (by simp [h])
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro r _ hr; simp [hr]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma isClosed_posSemidef (ι : Type*) [Finite ι] :
    IsClosed {A : Matrix ι ι ℂ | A.PosSemidef} := by
  have := Fintype.ofFinite ι
  classical
  have heq : {A : Matrix ι ι ℂ | A.PosSemidef} =
      {A | Aᴴ = A} ∩ ⋂ v : ι → ℂ, {A | 0 ≤ (star v ⬝ᵥ A *ᵥ v).re} := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · rintro ⟨hH, hpos⟩
      refine ⟨hH.eq, fun v ↦ (Complex.le_def.mp (hpos v)).1⟩
    · rintro ⟨hH, hre⟩
      refine ⟨hH, fun v ↦ ?_⟩
      have him : (star v ⬝ᵥ A *ᵥ v).im = 0 := by
        have hconj : star (star v ⬝ᵥ A *ᵥ v) = star v ⬝ᵥ A *ᵥ v := by
          calc
            star (star v ⬝ᵥ A *ᵥ v)
              = ∑ i, star (star (v i) * (A *ᵥ v) i) := by simp [dotProduct]
            _ = ∑ i, star (A *ᵥ v) i * v i := by
                refine Finset.sum_congr rfl fun i _ ↦ by rw [star_mul, star_star]; rfl
            _ = star (A *ᵥ v) ⬝ᵥ v := rfl
            _ = (star v ᵥ* Aᴴ) ⬝ᵥ v := by rw [Matrix.star_mulVec]
            _ = star v ⬝ᵥ A *ᵥ v := by rw [hH, Matrix.dotProduct_mulVec]
        exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hconj)
      rw [Complex.le_def]
      exact ⟨hre v, by simp [him]⟩
  rw [heq]
  refine IsClosed.inter (isClosed_eq ?_ continuous_id) (isClosed_iInter fun v ↦ ?_)
  · exact LinearMap.continuous_of_finiteDimensional
      ({ toFun := Matrix.conjTranspose
         map_add' := Matrix.conjTranspose_add
         map_smul' := fun r M ↦ by simp [Matrix.conjTranspose_smul] } :
        Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ)
  · exact isClosed_le continuous_const <| Complex.continuous_re.comp <|
      LinearMap.continuous_of_finiteDimensional
        ({ toFun := fun A : Matrix ι ι ℂ ↦ star v ⬝ᵥ A *ᵥ v
           map_add' := fun A B ↦ by simp [Matrix.add_mulVec, dotProduct_add]
           map_smul' := fun r A ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] } :
          Matrix ι ι ℂ →ₗ[ℝ] ℂ)

private lemma continuousOn_matrix_cfc_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ioi 0)) :
    ContinuousOn (cfc f : Matrix ι ι ℂ → Matrix ι ι ℂ) {A | A.PosDef} := by
  intro A₀ hA₀
  by_cases hne : IsEmpty ι
  · have : Subsingleton (Matrix ι ι ℂ) := ⟨fun X Y ↦ by ext i; exact hne.elim i⟩
    exact (continuous_of_discreteTopology (f := cfc f)).continuousWithinAt
  · rw [not_isEmpty_iff] at hne
    have hA₀h := hA₀.isHermitian
    have hpos_all : ∀ i : ι, 0 < hA₀h.eigenvalues i := hA₀h.posDef_iff_eigenvalues_pos.mp hA₀
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ hA₀h.eigenvalues Finset.univ_nonempty
    set δ := hA₀h.eigenvalues i₀
    have hδ : 0 < δ := hpos_all i₀
    let g : ℝ → ℝ := fun x ↦ f (max x (δ / 2))
    have hg_cont : Continuous g := hf.comp_continuous (continuous_id.max continuous_const) fun x ↦
      Set.mem_Ioi.mpr (lt_of_lt_of_le (half_pos hδ) (le_max_right x (δ / 2)))
    have hg_at : ContinuousWithinAt (cfc g) {A | A.PosDef} A₀ :=
      (TauCeti.continuousOn_matrix_cfc hg_cont A₀ hA₀h).mono fun _ h ↦ h.isHermitian
    refine hg_at.congr_of_eventuallyEq ?_ ?_
    · have hball : Metric.ball A₀ (δ / 2) ∈ 𝓝 A₀ := Metric.ball_mem_nhds A₀ (half_pos hδ)
      filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with A hdist hAP
      have hAh := hAP.isHermitian
      refine cfc_congr_eigenvalues hAh fun j ↦ ?_
      let k := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm j
      have hjk : hAh.eigenvalues j = hAh.eigenvalues₀ k := by
        rw [← hAh.eigenvalues_apply_equivOfCardEq k, Equiv.apply_symm_apply]
      have hjk0 : hA₀h.eigenvalues (Fintype.equivOfCardEq
          (Fintype.card_fin (Fintype.card ι)) k) = hA₀h.eigenvalues₀ k :=
        hA₀h.eigenvalues_apply_equivOfCardEq k
      have habs : |hAh.eigenvalues₀ k - hA₀h.eigenvalues₀ k| ≤ ‖A - A₀‖ :=
        hAh.abs_eigenvalues₀_sub_le_norm hA₀h k
      have hnorm_lt : ‖A - A₀‖ < δ / 2 := by simpa [dist_eq_norm] using hdist
      have hlow : δ ≤ hA₀h.eigenvalues₀ k := by rw [← hjk0]; exact hi₀ _ (Finset.mem_univ _)
      have hx_ge : δ / 2 ≤ hAh.eigenvalues j := by
        rw [hjk]; linarith [(abs_sub_le_iff.mp habs).2]
      simp [g, max_eq_left hx_ge]
    · refine cfc_congr_eigenvalues hA₀h fun j ↦ ?_
      have hle : δ / 2 ≤ hA₀h.eigenvalues j :=
        le_trans (half_le_self hδ.le) (hi₀ j (Finset.mem_univ j))
      simp [g, max_eq_left hle]

private def IsMatrixMonotoneOn (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ (m : ℕ) (A B : Matrix (Fin m) (Fin m) ℂ),
    A.IsHermitian → B.IsHermitian → spectrum ℝ A ⊆ I → spectrum ℝ B ⊆ I →
    A ≤ B → cfc f A ≤ cfc f B

private def IsMatrixAntitoneOn (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ (m : ℕ) (A B : Matrix (Fin m) (Fin m) ℂ),
    A.IsHermitian → B.IsHermitian → spectrum ℝ A ⊆ I → spectrum ℝ B ⊆ I →
    A ≤ B → cfc f B ≤ cfc f A

private def IsMatrixConcaveOn (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ (m : ℕ) (A B : Matrix (Fin m) (Fin m) ℂ),
    A.IsHermitian → B.IsHermitian → spectrum ℝ A ⊆ I → spectrum ℝ B ⊆ I →
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t • cfc f A + (1 - t) • cfc f B ≤ cfc f (t • A + (1 - t) • B)

private lemma spectrum_bcirc_eq_iUnion_fourierSlice {m p : ℕ} [NeZero p]
    (C : TTensor m m p) :
    spectrum ℝ (bcirc C) = ⋃ k : Fin p, spectrum ℝ (fourierSlice C k) := by
  have hdiag_spec : spectrum ℝ (bcirc C) = spectrum ℝ (sliceBlockDiag (fourierSlice C)) := by
    rw [← blockDFTUnitary_conj_bcirc C]
    have hU := conjTranspose_blockDFTUnitary_mul_self m p
    have hU' := blockDFTUnitary_mul_conjTranspose_self m p
    ext x
    simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    have hconj : x • (1 : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ) -
        (blockDFTUnitary m p)ᴴ * bcirc C * blockDFTUnitary m p =
        (blockDFTUnitary m p)ᴴ * (x • 1 - bcirc C) * blockDFTUnitary m p := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hU]
    rw [hconj]
    have h1 : IsUnit (blockDFTUnitary m p) := isUnit_of_mul_eq_one_mat hU'
    have h2 : IsUnit (blockDFTUnitary m p)ᴴ := isUnit_of_mul_eq_one_mat hU
    constructor <;> intro h hunit
    · apply h
      have hback : (blockDFTUnitary m p) * ((blockDFTUnitary m p)ᴴ * (x • 1 - bcirc C) *
          blockDFTUnitary m p) * (blockDFTUnitary m p)ᴴ = x • 1 - bcirc C := by
        calc
          _ = (blockDFTUnitary m p * (blockDFTUnitary m p)ᴴ) * (x • 1 - bcirc C) *
              (blockDFTUnitary m p * (blockDFTUnitary m p)ᴴ) := by simp only [Matrix.mul_assoc]
          _ = x • 1 - bcirc C := by rw [hU', Matrix.one_mul, Matrix.mul_one]
      rw [← hback]
      exact (h1.mul hunit).mul h2
    · exact h ((h2.mul hunit).mul h1)
  rw [hdiag_spec]
  ext x
  simp only [Set.mem_iUnion, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  have hsub : x • (1 : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ) -
      sliceBlockDiag (fourierSlice C) =
      sliceBlockDiag (fun k ↦ x • 1 - fourierSlice C k) := by
    ext ⟨r, i⟩ ⟨s, j⟩
    by_cases hrs : r = s
    · subst hrs; simp [Matrix.one_apply]
    · simp [hrs]
  rw [hsub, isUnit_sliceBlockDiag_iff]; push Not; rfl

private lemma isTTensorMonotoneOn_iff_matrix (I : Set ℝ) (f : ℝ → ℝ) :
    IsTTensorMonotoneOn I f ↔ IsMatrixMonotoneOn I f := by
  constructor
  · intro h m A B hA hB hAI hBI hAB
    let C : TTensor m m 1 := ofFourierSlice fun _ ↦ A
    let D : TTensor m m 1 := ofFourierSlice fun _ ↦ B
    have hC : C.IsTHermitian := (isTHermitian_iff_fourierSlice C).mpr fun _ ↦ by simpa [C] using hA
    have hD : D.IsTHermitian := (isTHermitian_iff_fourierSlice D).mpr fun _ ↦ by simpa [D] using hB
    have hCI : spectrum ℝ (bcirc C) ⊆ I := by
      rw [spectrum_bcirc_eq_iUnion_fourierSlice C]
      exact Set.iUnion_subset fun _ ↦ by simpa [C] using hAI
    have hDI : spectrum ℝ (bcirc D) ⊆ I := by
      rw [spectrum_bcirc_eq_iUnion_fourierSlice D]
      exact Set.iUnion_subset fun _ ↦ by simpa [D] using hBI
    have hres := le_iff_fourierSlice_le.mp
      (h m 1 C D hC hD hCI hDI (le_iff_fourierSlice_le.mpr fun _ ↦ by simpa [C, D] using hAB)) 0
    rw [fourierSlice_cfcTensor f hC 0, fourierSlice_cfcTensor f hD 0] at hres
    simpa [C, D] using hres
  · intro h m p _ C D hC hD hCI hDI hCD
    rw [le_iff_fourierSlice_le]
    intro k
    rw [fourierSlice_cfcTensor f hC k, fourierSlice_cfcTensor f hD k]
    exact h m _ _ ((isTHermitian_iff_fourierSlice C).mp hC k)
      ((isTHermitian_iff_fourierSlice D).mp hD k)
      ((Set.subset_iUnion _ k).trans (spectrum_bcirc_eq_iUnion_fourierSlice C ▸ hCI))
      ((Set.subset_iUnion _ k).trans (spectrum_bcirc_eq_iUnion_fourierSlice D ▸ hDI))
      (le_iff_fourierSlice_le.mp hCD k)

private lemma isTTensorAntitoneOn_iff_matrix (I : Set ℝ) (f : ℝ → ℝ) :
    IsTTensorAntitoneOn I f ↔ IsMatrixAntitoneOn I f := by
  have h1 : IsTTensorAntitoneOn I f ↔ IsTTensorMonotoneOn I (fun x ↦ -f x) := by
    constructor <;> intro h m p _ C D hC hD hCI hDI hCD
    · rw [cfcTensor_neg_fun hC, cfcTensor_neg_fun hD]
      exact neg_le_neg (h m p C D hC hD hCI hDI hCD)
    · have := h m p C D hC hD hCI hDI hCD
      rw [cfcTensor_neg_fun hC, cfcTensor_neg_fun hD] at this; exact neg_le_neg_iff.mp this
  have h2 : IsMatrixAntitoneOn I f ↔ IsMatrixMonotoneOn I (fun x ↦ -f x) := by
    have hneg : ∀ {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}, A.IsHermitian →
        cfc (fun x ↦ -f x) A = -cfc f A := fun hA ↦ by
      rw [hA.cfc_eq, hA.cfc_eq, Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc,
        Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_apply,
        ← Matrix.neg_mul, ← Matrix.mul_neg]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    constructor <;> intro h m A B hA hB hAI hBI hAB
    · rw [hneg hA, hneg hB]; exact neg_le_neg (h m A B hA hB hAI hBI hAB)
    · have := h m A B hA hB hAI hBI hAB
      rw [hneg hA, hneg hB] at this; exact neg_le_neg_iff.mp this
  rw [h1, h2, isTTensorMonotoneOn_iff_matrix]

private lemma isTTensorConcaveOn_iff_matrix (I : Set ℝ) (f : ℝ → ℝ) :
    IsTTensorConcaveOn I f ↔ IsMatrixConcaveOn I f := by
  rw [isTTensorConcaveOn_iff]
  constructor
  · intro h m A B hA hB hAI hBI t ht0 ht1
    let C : TTensor m m 1 := ofFourierSlice fun _ ↦ A
    let D : TTensor m m 1 := ofFourierSlice fun _ ↦ B
    have hC : C.IsTHermitian := (isTHermitian_iff_fourierSlice C).mpr fun _ ↦ by simpa [C] using hA
    have hD : D.IsTHermitian := (isTHermitian_iff_fourierSlice D).mpr fun _ ↦ by simpa [D] using hB
    have hE : (t • C + (1 - t) • D).IsTHermitian := isTHermitian_combo hC hD t (1 - t)
    have hCI : spectrum ℝ (bcirc C) ⊆ I := by
      rw [spectrum_bcirc_eq_iUnion_fourierSlice C]
      exact Set.iUnion_subset fun _ ↦ by simpa [C] using hAI
    have hDI : spectrum ℝ (bcirc D) ⊆ I := by
      rw [spectrum_bcirc_eq_iUnion_fourierSlice D]
      exact Set.iUnion_subset fun _ ↦ by simpa [D] using hBI
    have hres := le_iff_fourierSlice_le.mp (h m 1 C D hC hD hCI hDI t ht0 ht1) 0
    rw [fourierSlice_add, fourierSlice_smul_real, fourierSlice_smul_real,
      fourierSlice_cfcTensor f hC 0, fourierSlice_cfcTensor f hD 0,
      fourierSlice_cfcTensor f hE 0, fourierSlice_add, fourierSlice_smul_real,
      fourierSlice_smul_real] at hres
    simpa [C, D] using hres
  · intro h m p _ C D hC hD hCI hDI t ht0 ht1
    have hE : (t • C + (1 - t) • D).IsTHermitian := isTHermitian_combo hC hD t (1 - t)
    rw [le_iff_fourierSlice_le]
    intro k
    rw [fourierSlice_add, fourierSlice_smul_real, fourierSlice_smul_real,
      fourierSlice_cfcTensor f hC k, fourierSlice_cfcTensor f hD k,
      fourierSlice_cfcTensor f hE k, fourierSlice_add, fourierSlice_smul_real,
      fourierSlice_smul_real]
    exact h m _ _ ((isTHermitian_iff_fourierSlice C).mp hC k)
      ((isTHermitian_iff_fourierSlice D).mp hD k)
      ((Set.subset_iUnion _ k).trans (spectrum_bcirc_eq_iUnion_fourierSlice C ▸ hCI))
      ((Set.subset_iUnion _ k).trans (spectrum_bcirc_eq_iUnion_fourierSlice D ▸ hDI)) t ht0 ht1

private lemma matrix_mono_on_sum {m : ℕ} {f : ℝ → ℝ} (hf : IsMatrixMonotoneOn (Set.Ioi 0) f)
    {M N : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ} (hM : M.PosDef) (hN : N.PosDef)
    (hMN : M ≤ N) : cfc f M ≤ cfc f N := by
  let e : (Fin m ⊕ Fin m) ≃ Fin (m + m) := finSumFinEquiv
  have hMe : (M.reindex e e).PosDef := hM.submatrix e.symm.injective
  have hNe : (N.reindex e e).PosDef := hN.submatrix e.symm.injective
  have hle : M.reindex e e ≤ N.reindex e e := by
    rw [Matrix.le_iff]
    exact (Matrix.le_iff.mp hMN).submatrix e.symm
  have hres := hf (m + m) (M.reindex e e) (N.reindex e e) hMe.isHermitian hNe.isHermitian
    ((spectrum_subset_Ioi_iff_posDef hMe.isHermitian).mpr hMe)
    ((spectrum_subset_Ioi_iff_posDef hNe.isHermitian).mpr hNe) hle
  rw [cfc_reindex e hM.isHermitian f, cfc_reindex e hN.isHermitian f, Matrix.le_iff] at hres
  rw [Matrix.le_iff]
  have hback := hres.submatrix e
  have hsub : ((cfc f N).reindex e e - (cfc f M).reindex e e).submatrix e e =
      cfc f N - cfc f M := by ext i j; simp
  rwa [hsub] at hback

private lemma matrix_concave_on_sum {m : ℕ} {f : ℝ → ℝ} (hf : IsMatrixConcaveOn (Set.Ioi 0) f)
    {M N : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ} (hM : M.PosDef) (hN : N.PosDef)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t • cfc f M + (1 - t) • cfc f N ≤ cfc f (t • M + (1 - t) • N) := by
  let e : (Fin m ⊕ Fin m) ≃ Fin (m + m) := finSumFinEquiv
  have hMe : (M.reindex e e).PosDef := hM.submatrix e.symm.injective
  have hNe : (N.reindex e e).PosDef := hN.submatrix e.symm.injective
  have hE : (t • M + (1 - t) • N).IsHermitian :=
    (isHermitian_smul_real hM.isHermitian t).add (isHermitian_smul_real hN.isHermitian (1 - t))
  have hres := hf (m + m) (M.reindex e e) (N.reindex e e) hMe.isHermitian hNe.isHermitian
    ((spectrum_subset_Ioi_iff_posDef hMe.isHermitian).mpr hMe)
    ((spectrum_subset_Ioi_iff_posDef hNe.isHermitian).mpr hNe) t ht0 ht1
  have hcomb : t • M.reindex e e + (1 - t) • N.reindex e e = (t • M + (1 - t) • N).reindex e e := by
    ext i j; simp
  rw [hcomb, cfc_reindex e hM.isHermitian f, cfc_reindex e hN.isHermitian f,
    cfc_reindex e hE f, Matrix.le_iff] at hres
  rw [Matrix.le_iff]
  have hback := hres.submatrix e
  have hsub : ((cfc f (t • M + (1 - t) • N)).reindex e e -
      (t • (cfc f M).reindex e e + (1 - t) • (cfc f N).reindex e e)).submatrix e e =
      cfc f (t • M + (1 - t) • N) - (t • cfc f M + (1 - t) • cfc f N) := by
    ext i j; simp
  rwa [hsub] at hback

private lemma fromBlocks_inl_le {m : ℕ} {A B C D A' B' C' D' : Matrix (Fin m) (Fin m) ℂ}
    (h : Matrix.fromBlocks A B C D ≤ Matrix.fromBlocks A' B' C' D') : A ≤ A' := by
  let P₁ : Matrix (Fin m ⊕ Fin m) (Fin m) ℂ :=
    Matrix.of fun s j ↦ match s with | Sum.inl i => if i = j then 1 else 0 | Sum.inr _ => 0
  have hsub : (Matrix.fromBlocks A' B' C' D' - Matrix.fromBlocks A B C D).PosSemidef :=
    Matrix.le_iff.mp h
  have hconj := hsub.conjTranspose_mul_mul_same P₁
  have heq : P₁ᴴ * (Matrix.fromBlocks A' B' C' D' - Matrix.fromBlocks A B C D) * P₁ = A' - A := by
    ext i j
    simp [P₁, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type]
  rw [Matrix.le_iff, ← heq]
  exact hconj

private lemma matrix_mono_imp_concave {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hmono : IsMatrixMonotoneOn (Set.Ioi 0) f) :
    IsMatrixConcaveOn (Set.Ioi 0) f := by
  intro m A B hAh hBh hAI hBI t ht0 ht1
  have hA : A.PosDef := (spectrum_subset_Ioi_iff_posDef hAh).mp hAI
  have hB : B.PosDef := (spectrum_subset_Ioi_iff_posDef hBh).mp hBI
  let U : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
    Matrix.fromBlocks ((Real.sqrt t : ℂ) • 1) ((Real.sqrt (1 - t) : ℂ) • 1)
      ((Real.sqrt (1 - t) : ℂ) • 1) (-(Real.sqrt t : ℂ) • 1)
  have hUH : Uᴴ = U := by
    ext s s'; cases s <;> cases s' <;>
      simp [U, Matrix.one_apply, apply_ite (starRingEnd ℂ), eq_comm]
  have hst : (Real.sqrt t : ℂ) * (Real.sqrt t : ℂ) = (t : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt ht0
  have hs1t : (Real.sqrt (1 - t) : ℂ) * (Real.sqrt (1 - t) : ℂ) = ((1 - t : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (sub_nonneg.mpr ht1)
  have hUU : U * U = 1 := by
    ext s s'
    cases s with
    | inl i =>
      cases s' with
      | inl j =>
        by_cases hij : i = j
        · subst hij
          simp only [U, Matrix.fromBlocks_multiply, Matrix.fromBlocks_apply₁₁, Matrix.add_apply,
            Matrix.mul_smul, smul_smul, hst, hs1t, Matrix.smul_apply, Matrix.one_apply_eq,
            smul_eq_mul, mul_one]
          push_cast; ring
        · simp [U, Matrix.fromBlocks_multiply, hij]
      | inr j =>
        by_cases hij : i = j
        · subst hij; simp [U, Matrix.fromBlocks_multiply]; ring
        · simp [U, Matrix.fromBlocks_multiply, hij]
    | inr i =>
      cases s' with
      | inl j =>
        by_cases hij : i = j
        · subst hij; simp [U, Matrix.fromBlocks_multiply]; ring
        · simp [U, Matrix.fromBlocks_multiply, hij]
      | inr j =>
        by_cases hij : i = j
        · subst hij
          simp only [U, Matrix.fromBlocks_multiply, Matrix.fromBlocks_apply₂₂, Matrix.add_apply,
            Matrix.mul_smul, smul_smul, hst, hs1t, Matrix.smul_apply, Matrix.one_apply_eq,
            smul_eq_mul, mul_one, neg_mul_neg]
          push_cast; ring
        · simp [U, Matrix.fromBlocks_multiply, hij]
  have hU_inj : Function.Injective U.mulVec :=
    mulVec_injective_of_isUnit (isUnit_of_mul_eq_one_mat hUU)
  have hD_pos : (Matrix.fromBlocks A 0 0 B).PosDef := posDef_fromBlocks_diag hA hB
  let M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ := Uᴴ * Matrix.fromBlocks A 0 0 B * U
  have hM_pos : M.PosDef := hD_pos.conjTranspose_mul_mul_same hU_inj
  let M₁₁ : Matrix (Fin m) (Fin m) ℂ := t • A + (1 - t) • B
  let M₂₂ : Matrix (Fin m) (Fin m) ℂ := (1 - t) • A + t • B
  have hM₁₁_pos : M₁₁.PosDef := posDef_convex_combo hA hB ht0 ht1
  have hM₂₂_pos : M₂₂.PosDef := by
    have := posDef_convex_combo hA hB (sub_nonneg.mpr ht1) (by linarith)
    simpa [M₂₂, sub_sub_cancel] using this
  have hM_blocks : ∃ M₁₂ M₂₁, M = Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ := by
    refine ⟨((Real.sqrt t * Real.sqrt (1 - t) : ℝ) : ℂ) • (A - B),
      ((Real.sqrt t * Real.sqrt (1 - t) : ℝ) : ℂ) • (A - B), ?_⟩
    dsimp only [M, M₁₁, M₂₂]
    rw [hUH]
    simp only [U, Matrix.fromBlocks_multiply, Matrix.mul_zero, add_zero, zero_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
      neg_mul_neg, hst, hs1t]
    congr 1 <;> ext i j <;> simp <;> ring
  rcases hM_blocks with ⟨M₁₂, M₂₁, hM_eq⟩
  have hcfcM : (cfc f M).toBlocks₁₁ = t • cfc f A + (1 - t) • cfc f B := by
    have hcfc := cfc_unitary_conj hD_pos.isHermitian (by rw [hUH, hUU]) (by rw [hUH, hUU]) f
    rw [cfc_fromBlocks_diag hAh hBh f] at hcfc
    ext i j
    change cfc f M (Sum.inl i) (Sum.inl j) = (t • cfc f A + (1 - t) • cfc f B) i j
    rw [hcfc, hUH]
    simp only [U, Matrix.fromBlocks_multiply, Matrix.mul_zero, add_zero, zero_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, hst, hs1t,
      Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
      smul_eq_mul]
  have hstep : ∀ ε : ℝ, 0 < ε →
      t • cfc f A + (1 - t) • cfc f B ≤ cfc f ((1 + ε) • M₁₁) := fun ε hε ↦ by
    let N : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
      Matrix.fromBlocks ((1 + ε) • M₁₁) 0 0 ((1 + ε⁻¹) • M₂₂)
    have hN_pos : N.PosDef :=
      posDef_fromBlocks_diag (hM₁₁_pos.smul (by linarith))
        (hM₂₂_pos.smul (by linarith [inv_pos.mpr hε]))
    have hMN : M ≤ N := by
      let S : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
        Matrix.fromBlocks ((Real.sqrt ε : ℂ) • 1) 0 0 (-(Real.sqrt ε⁻¹ : ℂ) • 1)
      have hSH : Sᴴ = S := by
        ext s s'; cases s <;> cases s' <;>
          simp [S, Matrix.one_apply, apply_ite (starRingEnd ℂ), eq_comm]
      have hdiff : N - M = Sᴴ * M * S := by
        have h1 : (Real.sqrt ε : ℂ) * (Real.sqrt ε : ℂ) = (ε : ℂ) := by
          exact_mod_cast Real.mul_self_sqrt hε.le
        have h2 : (Real.sqrt ε⁻¹ : ℂ) * (Real.sqrt ε⁻¹ : ℂ) = ((ε⁻¹ : ℝ) : ℂ) := by
          exact_mod_cast Real.mul_self_sqrt (inv_nonneg.mpr hε.le)
        have h12 : (Real.sqrt ε : ℂ) * (Real.sqrt ε⁻¹ : ℂ) = 1 := by
          exact_mod_cast by rw [← Real.sqrt_mul hε.le, mul_inv_cancel₀ hε.ne', Real.sqrt_one]
        have h21 : (Real.sqrt ε⁻¹ : ℂ) * (Real.sqrt ε : ℂ) = 1 := by rw [mul_comm, h12]
        rw [hSH, hM_eq]
        dsimp only [N, S]
        simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
          neg_mul, mul_neg, neg_neg, h1, h2, h12, h21]
        ext s s'
        cases s <;> cases s' <;> simp [Complex.real_smul] <;> ring
      rw [Matrix.le_iff, hdiff]
      exact hM_pos.posSemidef.conjTranspose_mul_mul_same S
    have hcfc_le := matrix_mono_on_sum hmono hM_pos hN_pos hMN
    rw [cfc_fromBlocks_diag (hM₁₁_pos.smul (by linarith)).isHermitian
      (hM₂₂_pos.smul (by linarith [inv_pos.mpr hε])).isHermitian f] at hcfc_le
    have hblock : cfc f M = Matrix.fromBlocks (cfc f M).toBlocks₁₁ (cfc f M).toBlocks₁₂
        (cfc f M).toBlocks₂₁ (cfc f M).toBlocks₂₂ := (Matrix.fromBlocks_toBlocks _).symm
    rw [hblock, hcfcM] at hcfc_le
    exact fromBlocks_inl_le hcfc_le
  have htend_arg : Filter.Tendsto (fun ε : ℝ ↦ (1 + ε) • M₁₁) (𝓝[>] 0) (𝓝 M₁₁) := by
    have h1 : Filter.Tendsto (fun ε : ℝ ↦ (1 : ℝ) + ε) (𝓝[>] 0) (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add continuousWithinAt_id
    have h2 : Filter.Tendsto (fun ε : ℝ ↦ (1 + ε) • M₁₁) (𝓝[>] 0) (𝓝 ((1 + 0 : ℝ) • M₁₁)) :=
      h1.smul tendsto_const_nhds
    simpa using h2
  have htend_mem : Filter.Tendsto (fun ε : ℝ ↦ (1 + ε) • M₁₁) (𝓝[>] 0)
      (𝓝[{X : Matrix (Fin m) (Fin m) ℂ | X.PosDef}] M₁₁) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_arg ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hM₁₁_pos.smul (by linarith [Set.mem_Ioi.mp hε])
  have htend_cfc : Filter.Tendsto (fun ε : ℝ ↦ cfc f ((1 + ε) • M₁₁) -
      (t • cfc f A + (1 - t) • cfc f B)) (𝓝[>] 0)
      (𝓝 (cfc f M₁₁ - (t • cfc f A + (1 - t) • cfc f B))) :=
    ((continuousOn_matrix_cfc_posDef hf_cont M₁₁ hM₁₁_pos).tendsto.comp htend_mem).sub
      tendsto_const_nhds
  rw [Matrix.le_iff]
  refine (isClosed_posSemidef (Fin m)).mem_of_tendsto htend_cfc ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact Matrix.le_iff.mp (hstep ε (Set.mem_Ioi.mp hε))

private lemma cfc_sqrt_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    cfc Real.sqrt A * cfc Real.sqrt A = A := by
  have hAh := hA.isHermitian
  rw [cfc_mul_eq hAh]
  have hcongr : cfc (fun x ↦ Real.sqrt x * Real.sqrt x) A = cfc id A :=
    cfc_congr_eigenvalues hAh fun i ↦ Real.mul_self_sqrt (hA.eigenvalues_nonneg i)
  rw [hcongr, cfc_id ℝ A (ha := Matrix.isHermitian_iff_isSelfAdjoint.mp hAh)]

private lemma matrix_concave_imp_div_mono {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hf_pos : ∀ x > 0, 0 < f x) (hconc : IsMatrixConcaveOn (Set.Ioi 0) f) :
    IsMatrixMonotoneOn (Set.Ioi 0) (fun x ↦ x / f x) := by
  intro m A B hAh hBh hAI hBI hAB
  have hA : A.PosDef := (spectrum_subset_Ioi_iff_posDef hAh).mp hAI
  have hB : B.PosDef := (spectrum_subset_Ioi_iff_posDef hBh).mp hBI
  let As := cfc Real.sqrt A
  let Asi := cfc (fun x ↦ (Real.sqrt x)⁻¹) A
  let Bs := cfc Real.sqrt B
  let Bsi := cfc (fun x ↦ (Real.sqrt x)⁻¹) B
  have hAs_pos : As.PosDef := cfc_posDef_of_pos hA fun x hx ↦ Real.sqrt_pos.mpr hx
  have hBs_pos : Bs.PosDef := cfc_posDef_of_pos hB fun x hx ↦ Real.sqrt_pos.mpr hx
  have hBsi_pos : Bsi.PosDef :=
    cfc_posDef_of_pos hB fun x hx ↦ inv_pos.mpr (Real.sqrt_pos.mpr hx)
  have hAs_det : IsUnit As.det := (Matrix.isUnit_iff_isUnit_det _).mp hAs_pos.isUnit
  have hBs_det : IsUnit Bs.det := (Matrix.isUnit_iff_isUnit_det _).mp hBs_pos.isUnit
  have hAs_sq : As * As = A := cfc_sqrt_mul_self hA.posSemidef
  have hBs_sq : Bs * Bs = B := cfc_sqrt_mul_self hB.posSemidef
  have hBsi_inv : Bsi = Bs⁻¹ := cfc_inv_eq_inv_cfc hB fun x hx ↦ Real.sqrt_pos.mpr hx
  have hAsi_inv : Asi = As⁻¹ := cfc_inv_eq_inv_cfc hA fun x hx ↦ Real.sqrt_pos.mpr hx
  have hBsi_sq : Bsi * Bsi = B⁻¹ := by
    rw [hBsi_inv, ← Matrix.mul_inv_rev, hBs_sq]
  have hBsi_B_Bsi : Bsi * B * Bsi = 1 := by
    calc
      Bsi * B * Bsi = (Bs⁻¹ * Bs) * (Bs * Bs⁻¹) := by
        rw [hBsi_inv, ← hBs_sq]; simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [Matrix.nonsing_inv_mul _ hBs_det, Matrix.mul_nonsing_inv _ hBs_det, Matrix.one_mul]
  let C : Matrix (Fin m) (Fin m) ℂ := Bsi * As
  have hCH : Cᴴ = As * Bsi := by
    rw [Matrix.conjTranspose_mul, hAs_pos.isHermitian.eq, hBsi_pos.isHermitian.eq]
  have hCC1 : (1 - Cᴴ * C).PosSemidef := by
    have hinv : B⁻¹ ≤ A⁻¹ := hA.inv_le_inv hAB
    have hle : As * B⁻¹ * As ≤ As * A⁻¹ * As := by
      have hsub := (Matrix.le_iff.mp hinv).conjTranspose_mul_mul_same As
      rw [hAs_pos.isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul] at hsub
      exact Matrix.le_iff.mpr hsub
    have hAsAinv : As * A⁻¹ * As = 1 := by
      calc
        As * A⁻¹ * As = (As * As⁻¹) * (As⁻¹ * As) := by
          rw [← hAs_sq, Matrix.mul_inv_rev]; simp only [Matrix.mul_assoc]
        _ = 1 := by
          rw [Matrix.mul_nonsing_inv _ hAs_det, Matrix.nonsing_inv_mul _ hAs_det, Matrix.one_mul]
    rw [hAsAinv] at hle
    have hCHC : Cᴴ * C = As * B⁻¹ * As := by
      rw [hCH]; calc
        As * Bsi * (Bsi * As) = As * (Bsi * Bsi) * As := by simp only [Matrix.mul_assoc]
        _ = As * B⁻¹ * As := by rw [hBsi_sq]
    rw [hCHC]
    exact Matrix.le_iff.mp hle
  have hC1C : (1 - C * Cᴴ).PosSemidef := by
    have hsub := (Matrix.le_iff.mp hAB).conjTranspose_mul_mul_same Bsi
    rw [hBsi_pos.isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul, hBsi_B_Bsi] at hsub
    have hCCH : C * Cᴴ = Bsi * A * Bsi := by
      rw [hCH]; calc
        Bsi * As * (As * Bsi) = Bsi * (As * As) * Bsi := by simp only [Matrix.mul_assoc]
        _ = Bsi * A * Bsi := by rw [hAs_sq]
    rw [hCCH]
    exact hsub
  let D := cfc Real.sqrt (1 - Cᴴ * C)
  let D' := cfc Real.sqrt (1 - C * Cᴴ)
  have hDH : Dᴴ = D := (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _)).eq
  have hD'H : D'ᴴ = D' := (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _)).eq
  have hDD : D * D = 1 - Cᴴ * C := cfc_sqrt_mul_self hCC1
  have hD'D' : D' * D' = 1 - C * Cᴴ := cfc_sqrt_mul_self hC1C
  have hinter : D * Cᴴ = Cᴴ * D' := by
    have hcomm : (1 - Cᴴ * C) * Cᴴ = Cᴴ * (1 - C * Cᴴ) := by
      simp [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    exact hCC1.isHermitian.cfc_mul_eq_mul_cfc hC1C.isHermitian hcomm Real.sqrt
  let U : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ := Matrix.fromBlocks C D' D (-Cᴴ)
  have hUHU : Uᴴ * U = 1 := by
    have h12 : Cᴴ * D' + Dᴴ * (-Cᴴ) = 0 := by rw [hDH, Matrix.mul_neg, hinter, add_neg_cancel]
    have h21 : D'ᴴ * C + (-Cᴴ)ᴴ * D = 0 := by
      have := congrArg Matrix.conjTranspose h12
      simpa [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, hDH, hD'H] using this
    simp only [U, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hDH, hD'H,
      Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose, hDD, hD'D',
      Matrix.neg_mul, Matrix.mul_neg, neg_neg, add_sub_cancel, sub_add_cancel]
    rw [show Cᴴ * D' + -(D * Cᴴ) = 0 by rw [hinter, add_neg_cancel],
      show D' * C + -(C * D) = 0 by simpa [hDH, hD'H] using h21]
    ext s s'; cases s <;> cases s' <;> simp [Matrix.one_apply]
  have hUUH : U * Uᴴ = 1 := mul_eq_one_comm_mat hUHU
  have hU_inj : Function.Injective U.mulVec :=
    mulVec_injective_of_isUnit (isUnit_of_mul_eq_one_mat hUUH)
  have hCBC : Cᴴ * B * C = A := by
    rw [hCH]
    calc
      As * Bsi * B * (Bsi * As) = As * (Bsi * B * Bsi) * As := by simp only [Matrix.mul_assoc]
      _ = As * 1 * As := by rw [hBsi_B_Bsi]
      _ = A := by rw [Matrix.mul_one, hAs_sq]
  have hstep : ∀ ε : ℝ, 0 < ε →
      Cᴴ * cfc f B * C ≤ cfc f (A + ε • (1 - Cᴴ * C)) := fun ε hε ↦ by
    let Dε : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
      Matrix.fromBlocks B 0 0 ((ε : ℂ) • 1)
    have hεI : ((ε : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).PosDef := by
      have : (ε : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) = ε • (1 : Matrix (Fin m) (Fin m) ℂ) := by
        ext i j; simp [Complex.real_smul]
      rw [this]; exact Matrix.PosDef.one.smul hε
    have hDε_pos : Dε.PosDef := posDef_fromBlocks_diag hB hεI
    let Mε : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ := Uᴴ * Dε * U
    have hMε_pos : Mε.PosDef := hDε_pos.conjTranspose_mul_mul_same hU_inj
    let J : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ := Matrix.fromBlocks 1 0 0 (-1)
    have hJH : Jᴴ = J := by
      ext s s'; cases s <;> cases s' <;>
        simp [J, Matrix.one_apply, apply_ite (starRingEnd ℂ), eq_comm]
    have hJJ : J * J = 1 := by
      ext s s'; cases s <;> cases s' <;> simp [J, Matrix.fromBlocks_multiply, Matrix.one_apply]
    have hJ_inj : Function.Injective J.mulVec :=
      mulVec_injective_of_isUnit (isUnit_of_mul_eq_one_mat hJJ)
    have hJM_pos : (Jᴴ * Mε * J).PosDef := hMε_pos.conjTranspose_mul_mul_same hJ_inj
    have havg : ∀ X : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ,
        (1 / 2 : ℝ) • X + (1 - (1 / 2 : ℝ)) • (Jᴴ * X * J) =
          Matrix.fromBlocks X.toBlocks₁₁ 0 0 X.toBlocks₂₂ := fun X ↦ by
      rw [hJH]
      ext s s'
      cases s <;> cases s' <;>
        simp [J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Complex.real_smul,
          Matrix.toBlocks₁₁, Matrix.toBlocks₂₂] <;> ring
    have hconc_app := matrix_concave_on_sum hconc hMε_pos hJM_pos (t := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)
    rw [cfc_unitary_conj hMε_pos.isHermitian (by rw [hJH, hJJ]) (by rw [hJH, hJJ]) f,
      havg (cfc f Mε), havg Mε] at hconc_app
    have hMε11 : Mε.toBlocks₁₁ = A + ε • (1 - Cᴴ * C) := by
      have : Mε.toBlocks₁₁ = Cᴴ * B * C + Dᴴ * ((ε : ℂ) • 1) * D := by
        ext i j
        change (Uᴴ * Dε * U) (Sum.inl i) (Sum.inl j) = _
        simp [U, Dε, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
      rw [this, hCBC, hDH, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hDD]
      ext i j; simp [Complex.real_smul]
    have hMε22_h : Mε.toBlocks₂₂.IsHermitian := by
      have hH := hMε_pos.isHermitian
      ext i j
      have := congrFun (congrFun hH.eq (Sum.inr i)) (Sum.inr j)
      simpa [Matrix.toBlocks₂₂] using this
    have hMε11_h : Mε.toBlocks₁₁.IsHermitian := by
      rw [hMε11]; exact hAh.add (isHermitian_smul_real hCC1.isHermitian ε)
    rw [cfc_fromBlocks_diag hMε11_h hMε22_h f] at hconc_app
    have h11 := fromBlocks_inl_le hconc_app
    rw [hMε11] at h11
    have hcfc_Mε11 : (cfc f Mε).toBlocks₁₁ = Cᴴ * cfc f B * C + f ε • (1 - Cᴴ * C) := by
      have hcfc_Mε : cfc f Mε = Uᴴ * Matrix.fromBlocks (cfc f B) 0 0 (cfc f ((ε : ℂ) • 1)) * U := by
        rw [cfc_unitary_conj hDε_pos.isHermitian hUHU hUUH f,
          cfc_fromBlocks_diag hBh hεI.isHermitian f]
      have hcfc_eps : cfc f ((ε : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) =
          (f ε : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
        have h1 : (ε : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) =
            cfc (fun _ : ℝ ↦ ε) (1 : Matrix (Fin m) (Fin m) ℂ) := by
          rw [cfc_const_eq Matrix.isHermitian_one]
          ext i j; simp [Complex.real_smul]
        rw [h1, cfc_comp_eq Matrix.isHermitian_one, cfc_const_eq Matrix.isHermitian_one]
        ext i j; simp [Complex.real_smul]
      rw [hcfc_eps] at hcfc_Mε
      ext i j
      change cfc f Mε (Sum.inl i) (Sum.inl j) = _
      rw [hcfc_Mε]
      simp only [U, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.mul_zero,
        add_zero, zero_add, Matrix.fromBlocks_apply₁₁, hDH, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hDD, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    rw [hcfc_Mε11] at h11
    have hnonneg : 0 ≤ f ε • (1 - Cᴴ * C) := by
      rw [Matrix.nonneg_iff_posSemidef]
      exact hCC1.smul (hf_pos ε hε).le
    exact le_trans (le_add_of_nonneg_right hnonneg) h11
  have htend_arg : Filter.Tendsto (fun ε : ℝ ↦ A + ε • (1 - Cᴴ * C)) (𝓝[>] 0) (𝓝 A) := by
    have h1 : Filter.Tendsto (fun ε : ℝ ↦ A + ε • (1 - Cᴴ * C)) (𝓝[>] 0)
        (𝓝 (A + (0 : ℝ) • (1 - Cᴴ * C))) :=
      tendsto_const_nhds.add (continuousWithinAt_id.smul tendsto_const_nhds)
    simpa using h1
  have htend_mem : Filter.Tendsto (fun ε : ℝ ↦ A + ε • (1 - Cᴴ * C)) (𝓝[>] 0)
      (𝓝[{X : Matrix (Fin m) (Fin m) ℂ | X.PosDef}] A) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_arg ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hA.add_posSemidef (hCC1.smul (Set.mem_Ioi.mp hε).le)
  have htend_cfc : Filter.Tendsto (fun ε : ℝ ↦ cfc f (A + ε • (1 - Cᴴ * C)) - Cᴴ * cfc f B * C)
      (𝓝[>] 0) (𝓝 (cfc f A - Cᴴ * cfc f B * C)) :=
    ((continuousOn_matrix_cfc_posDef hf_cont A hA).tendsto.comp htend_mem).sub tendsto_const_nhds
  have hlim : Cᴴ * cfc f B * C ≤ cfc f A := by
    rw [Matrix.le_iff]
    refine (isClosed_posSemidef (Fin m)).mem_of_tendsto htend_cfc ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact Matrix.le_iff.mp (hstep ε (Set.mem_Ioi.mp hε))
  have hC_inj : Function.Injective C.mulVec :=
    mulVec_injective_of_isUnit (hBsi_pos.isUnit.mul hAs_pos.isUnit)
  have hCfBC_pos : (Cᴴ * cfc f B * C).PosDef :=
    (cfc_posDef_of_pos hB hf_pos).conjTranspose_mul_mul_same hC_inj
  have hinv_le : (cfc f A)⁻¹ ≤ (Cᴴ * cfc f B * C)⁻¹ := hCfBC_pos.inv_le_inv hlim
  have hconj_le : As * (cfc f A)⁻¹ * As ≤ As * (Cᴴ * cfc f B * C)⁻¹ * As := by
    have hsub := (Matrix.le_iff.mp hinv_le).conjTranspose_mul_mul_same As
    rw [hAs_pos.isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul] at hsub
    exact Matrix.le_iff.mpr hsub
  have hdiv_eq : ∀ {X : Matrix (Fin m) (Fin m) ℂ} (hX : X.PosDef),
      cfc Real.sqrt X * (cfc f X)⁻¹ * cfc Real.sqrt X = cfc (fun x ↦ x / f x) X := fun {X} hX ↦ by
    rw [← cfc_inv_eq_inv_cfc hX hf_pos, cfc_mul_eq hX.isHermitian, cfc_mul_eq hX.isHermitian]
    refine cfc_congr_eigenvalues hX.isHermitian fun i ↦ ?_
    have hpos : 0 < hX.isHermitian.eigenvalues i :=
      (hX.isHermitian.posDef_iff_eigenvalues_pos.mp hX) i
    calc
      Real.sqrt (hX.isHermitian.eigenvalues i) * (f (hX.isHermitian.eigenvalues i))⁻¹ *
          Real.sqrt (hX.isHermitian.eigenvalues i)
        = (Real.sqrt (hX.isHermitian.eigenvalues i) *
            Real.sqrt (hX.isHermitian.eigenvalues i)) * (f (hX.isHermitian.eigenvalues i))⁻¹ := by
          ring
      _ = hX.isHermitian.eigenvalues i / f (hX.isHermitian.eigenvalues i) := by
          rw [Real.mul_self_sqrt hpos.le, div_eq_mul_inv]
  have hrhs_eq : As * (Cᴴ * cfc f B * C)⁻¹ * As = Bs * (cfc f B)⁻¹ * Bs := by
    have hCinv : C⁻¹ = Asi * Bs := by
      dsimp only [C]
      rw [Matrix.mul_inv_rev, hAsi_inv, hBsi_inv, Matrix.nonsing_inv_nonsing_inv _ hBs_det]
    have hCHinv : (Cᴴ)⁻¹ = Bs * Asi := by
      rw [hCH, Matrix.mul_inv_rev, hAsi_inv, hBsi_inv,
        Matrix.nonsing_inv_nonsing_inv _ hBs_det]
    have hAsAsi : As * Asi = 1 := by rw [hAsi_inv]; exact Matrix.mul_nonsing_inv _ hAs_det
    have hAsiAs : Asi * As = 1 := by rw [hAsi_inv]; exact Matrix.nonsing_inv_mul _ hAs_det
    have hinv_prod : (Cᴴ * cfc f B * C)⁻¹ = C⁻¹ * ((cfc f B)⁻¹ * (Cᴴ)⁻¹) := by
      rw [Matrix.mul_inv_rev (Cᴴ * cfc f B) C, Matrix.mul_inv_rev Cᴴ (cfc f B)]
    rw [hinv_prod, hCinv, hCHinv]
    calc
      As * (Asi * Bs * ((cfc f B)⁻¹ * (Bs * Asi))) * As
        = (As * Asi) * (Bs * (cfc f B)⁻¹ * Bs) * (Asi * As) := by simp only [Matrix.mul_assoc]
      _ = Bs * (cfc f B)⁻¹ * Bs := by rw [hAsAsi, hAsiAs, Matrix.one_mul, Matrix.mul_one]
  rw [hrhs_eq, hdiv_eq hA, hdiv_eq hB] at hconj_le
  exact hconj_le

/-- **Repaired Lemma `lma:cor 12 from operator survey`**: for continuous positive `f` on
`(0, ∞)`, T-product tensor monotonicity of `f`, T-product tensor monotonicity of `x ↦ x / f x`,
T-product tensor concavity of `f`, and T-product tensor antitonicity of `x ↦ (f x)⁻¹` are
equivalent. -/
theorem isTTensorMonotoneOn_Ioi_tfae {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hf_pos : ∀ x > 0, 0 < f x) :
    List.TFAE [
      IsTTensorMonotoneOn (Set.Ioi 0) f,
      IsTTensorMonotoneOn (Set.Ioi 0) (fun x ↦ x / f x),
      IsTTensorConcaveOn (Set.Ioi 0) f,
      IsTTensorAntitoneOn (Set.Ioi 0) (fun x ↦ (f x)⁻¹)
    ] := by
  have h13 : IsTTensorMonotoneOn (Set.Ioi 0) f → IsTTensorConcaveOn (Set.Ioi 0) f := fun h ↦
    (isTTensorConcaveOn_iff_matrix _ _).mpr
      (matrix_mono_imp_concave hf_cont ((isTTensorMonotoneOn_iff_matrix _ _).mp h))
  have h32 : IsTTensorConcaveOn (Set.Ioi 0) f →
      IsTTensorMonotoneOn (Set.Ioi 0) (fun x ↦ x / f x) := fun h ↦
    (isTTensorMonotoneOn_iff_matrix _ _).mpr
      (matrix_concave_imp_div_mono hf_cont hf_pos ((isTTensorConcaveOn_iff_matrix _ _).mp h))
  have h21 : IsTTensorMonotoneOn (Set.Ioi 0) (fun x ↦ x / f x) →
      IsTTensorMonotoneOn (Set.Ioi 0) f := fun h ↦ by
    let g : ℝ → ℝ := fun x ↦ x / f x
    have hg_cont : ContinuousOn g (Set.Ioi 0) :=
      continuousOn_id.div hf_cont fun x hx ↦ (hf_pos x (Set.mem_Ioi.mp hx)).ne'
    have hg_pos : ∀ x > 0, 0 < g x := fun x hx ↦ div_pos hx (hf_pos x hx)
    have hg_conc : IsMatrixConcaveOn (Set.Ioi 0) g :=
      matrix_mono_imp_concave hg_cont ((isTTensorMonotoneOn_iff_matrix _ _).mp h)
    have hdiv : IsMatrixMonotoneOn (Set.Ioi 0) (fun x ↦ x / g x) :=
      matrix_concave_imp_div_mono hg_cont hg_pos hg_conc
    rw [isTTensorMonotoneOn_iff_matrix]
    intro m A B hA hB hAI hBI hAB
    have hle := hdiv m A B hA hB hAI hBI hAB
    have hcongrA : cfc (fun x ↦ x / g x) A = cfc f A := cfc_congr_eigenvalues hA fun i ↦ by
      have hx0 : 0 < hA.eigenvalues i :=
        hAI (hA.spectrum_real_eq_range_eigenvalues.symm ▸ Set.mem_range_self i)
      dsimp only [g]
      field_simp [hx0.ne', (hf_pos _ hx0).ne']
    have hcongrB : cfc (fun x ↦ x / g x) B = cfc f B := cfc_congr_eigenvalues hB fun i ↦ by
      have hx0 : 0 < hB.eigenvalues i :=
        hBI (hB.spectrum_real_eq_range_eigenvalues.symm ▸ Set.mem_range_self i)
      dsimp only [g]
      field_simp [hx0.ne', (hf_pos _ hx0).ne']
    rwa [hcongrA, hcongrB] at hle
  have h14 : IsTTensorMonotoneOn (Set.Ioi 0) f →
      IsTTensorAntitoneOn (Set.Ioi 0) (fun x ↦ (f x)⁻¹) := fun h ↦ by
    rw [isTTensorAntitoneOn_iff_matrix]
    intro m A B hAh hBh hAI hBI hAB
    have hA : A.PosDef := (spectrum_subset_Ioi_iff_posDef hAh).mp hAI
    have hB : B.PosDef := (spectrum_subset_Ioi_iff_posDef hBh).mp hBI
    rw [cfc_inv_eq_inv_cfc hA hf_pos, cfc_inv_eq_inv_cfc hB hf_pos]
    exact (cfc_posDef_of_pos hA hf_pos).inv_le_inv
      ((isTTensorMonotoneOn_iff_matrix _ _).mp h m A B hAh hBh hAI hBI hAB)
  have h41 : IsTTensorAntitoneOn (Set.Ioi 0) (fun x ↦ (f x)⁻¹) →
      IsTTensorMonotoneOn (Set.Ioi 0) f := fun h ↦ by
    rw [isTTensorMonotoneOn_iff_matrix]
    intro m A B hAh hBh hAI hBI hAB
    have hA : A.PosDef := (spectrum_subset_Ioi_iff_posDef hAh).mp hAI
    have hB : B.PosDef := (spectrum_subset_Ioi_iff_posDef hBh).mp hBI
    have hle := (isTTensorAntitoneOn_iff_matrix _ _).mp h m A B hAh hBh hAI hBI hAB
    rw [cfc_inv_eq_inv_cfc hA hf_pos, cfc_inv_eq_inv_cfc hB hf_pos] at hle
    have hinv := (cfc_posDef_of_pos hB hf_pos).inv.inv_le_inv hle
    have hAdet : IsUnit (cfc f A).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (cfc_posDef_of_pos hA hf_pos).isUnit
    have hBdet : IsUnit (cfc f B).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (cfc_posDef_of_pos hB hf_pos).isUnit
    rwa [Matrix.nonsing_inv_nonsing_inv _ hAdet, Matrix.nonsing_inv_nonsing_inv _ hBdet] at hinv
  tfae_have 1 → 3 := h13
  tfae_have 3 → 2 := h32
  tfae_have 2 → 1 := h21
  tfae_have 1 → 4 := h14
  tfae_have 4 → 1 := h41
  tfae_finish

/-- One-way implication `(3) ⇒ (4)` of Lemma `lma:cor 12 from operator survey`: if `f > 0` is
T-product tensor concave on `(0, ∞)`, then `1 / f` is T-product tensor convex on `(0, ∞)`. -/
theorem IsTTensorConcaveOn.inv_isTTensorConvexOn {f : ℝ → ℝ} (hf_pos : ∀ x > 0, 0 < f x)
    (hconc : IsTTensorConcaveOn (Set.Ioi 0) f) :
    IsTTensorConvexOn (Set.Ioi 0) (fun x ↦ (f x)⁻¹) := by
  intro m p _ C D hC hD hCI hDI t ht0 ht1
  have hE : (t • C + (1 - t) • D).IsTHermitian := isTHermitian_combo hC hD t (1 - t)
  have hC_pos : (bcirc C).PosDef :=
    (spectrum_subset_Ioi_iff_posDef ((TTensor.isTHermitian_iff_bcirc C).mp hC)).mp hCI
  have hD_pos : (bcirc D).PosDef :=
    (spectrum_subset_Ioi_iff_posDef ((TTensor.isTHermitian_iff_bcirc D).mp hD)).mp hDI
  have hE_pos : (bcirc (t • C + (1 - t) • D)).PosDef := by
    rw [bcirc_add, bcirc_smul_real, bcirc_smul_real]
    exact posDef_convex_combo hC_pos hD_pos ht0 ht1
  have hfC_pos : (cfc f (bcirc C)).PosDef := cfc_posDef_of_pos hC_pos hf_pos
  have hfD_pos : (cfc f (bcirc D)).PosDef := cfc_posDef_of_pos hD_pos hf_pos
  have hcomb_pos : (t • cfc f (bcirc C) + (1 - t) • cfc f (bcirc D)).PosDef :=
    posDef_convex_combo hfC_pos hfD_pos ht0 ht1
  have hle_conc : t • cfc f (bcirc C) + (1 - t) • cfc f (bcirc D) ≤
      cfc f (bcirc (t • C + (1 - t) • D)) := by
    have h := (isTTensorConcaveOn_iff _ _).mp hconc m p C D hC hD hCI hDI t ht0 ht1
    rw [le_iff_bcirc_le, bcirc_add, bcirc_smul_real, bcirc_smul_real,
      bcirc_cfcTensor f hC, bcirc_cfcTensor f hD, bcirc_cfcTensor f hE] at h
    exact h
  have hinv1 := hcomb_pos.inv_le_inv hle_conc
  have hinv2 := Matrix.PosDef.inv_one_sub_smul_add_smul_le hfC_pos hfD_pos
    (t := 1 - t) ⟨sub_nonneg.mpr ht1, by linarith⟩
  rw [sub_sub_cancel] at hinv2
  rw [le_iff_bcirc_le, bcirc_add, bcirc_smul_real, bcirc_smul_real,
    bcirc_cfcTensor _ hE, bcirc_cfcTensor _ hC, bcirc_cfcTensor _ hD,
    cfc_inv_eq_inv_cfc hE_pos hf_pos, cfc_inv_eq_inv_cfc hC_pos hf_pos,
    cfc_inv_eq_inv_cfc hD_pos hf_pos]
  exact hinv1.trans hinv2

/-! ### 4. Logarithm Monotonicity and Concavity -/

/-- **Lemma `lma:log monotone and concave` (monotonicity)**: `C ≤ D → C.log ≤ D.log` for TPD
tensors `C, D`. -/
theorem log_le_log_of_le {m p : ℕ} [NeZero p] {C D : TTensor m m p}
    (hC : C.IsTPD) (hD : D.IsTPD) (hCD : C ≤ D) :
    C.log ≤ D.log := by
  rw [le_iff_bcirc_le, bcirc_log hC.isTHermitian, bcirc_log hD.isTHermitian]
  exact Matrix.cfc_log_le_cfc_log_of_le ((TTensor.isTPD_iff_bcirc C).mp hC)
    (le_iff_bcirc_le.mp hCD)

/-- `Real.log` is T-product tensor monotone on `(0, ∞)`. -/
theorem isTTensorMonotoneOn_log : IsTTensorMonotoneOn (Set.Ioi 0) Real.log := by
  intro m p _ C D hC hD hCI hDI hCD
  have hC_pos : C.IsTPD := (TTensor.isTPD_iff_bcirc C).mpr <|
    (spectrum_subset_Ioi_iff_posDef ((TTensor.isTHermitian_iff_bcirc C).mp hC)).mp hCI
  have hD_pos : D.IsTPD := (TTensor.isTPD_iff_bcirc D).mpr <|
    (spectrum_subset_Ioi_iff_posDef ((TTensor.isTHermitian_iff_bcirc D).mp hD)).mp hDI
  rw [← TTensor.log_eq_cfcTensor, ← TTensor.log_eq_cfcTensor]
  exact log_le_log_of_le hC_pos hD_pos hCD

/-- **Lemma `lma:log monotone and concave` (concavity)**:
`t • C.log + (1 - t) • D.log ≤ (t • C + (1 - t) • D).log` for TPD `C, D` and `t ∈ [0, 1]`. -/
theorem log_concaveOn_tpd {m p : ℕ} [NeZero p] {C D : TTensor m m p}
    (hC : C.IsTPD) (hD : D.IsTPD) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t • C.log + (1 - t) • D.log ≤ (t • C + (1 - t) • D).log := by
  have hf_cont : ContinuousOn (fun x : ℝ ↦ Real.log (1 + x)) (Set.Ioi 0) :=
    ContinuousOn.log (continuousOn_const.add continuousOn_id) fun x hx ↦
      ne_of_gt (by linarith [Set.mem_Ioi.mp hx])
  have hf_pos : ∀ x > 0, 0 < Real.log (1 + x) := fun x hx ↦ Real.log_pos (by linarith)
  have hf_mono : IsTTensorMonotoneOn (Set.Ioi 0) (fun x ↦ Real.log (1 + x)) := by
    rw [isTTensorMonotoneOn_iff_matrix]
    intro k A B hAh hBh hAI hBI hAB
    have hA : A.PosDef := (spectrum_subset_Ioi_iff_posDef hAh).mp hAI
    have hB : B.PosDef := (spectrum_subset_Ioi_iff_posDef hBh).mp hBI
    have hshift : ∀ {X : Matrix (Fin k) (Fin k) ℂ} (hX : X.PosDef),
        cfc (fun x ↦ Real.log (1 + x)) X = cfc Real.log (1 + X) := fun {X} hX ↦ by
      have hXh := hX.isHermitian
      have h1 : (1 + X) = cfc (fun x : ℝ ↦ 1 + x) X := by
        rw [← cfc_add_eq hXh (fun _ ↦ 1) (fun x ↦ x), cfc_const_eq hXh, one_smul]
        congr 1
        exact (cfc_id ℝ X (ha := Matrix.isHermitian_iff_isSelfAdjoint.mp hXh)).symm
      rw [h1, cfc_comp_eq hXh Real.log (fun x : ℝ ↦ 1 + x)]
    rw [hshift hA, hshift hB]
    exact Matrix.cfc_log_le_cfc_log_of_le (Matrix.PosDef.one.add hA)
      (add_le_add (le_refl 1) hAB)
  have hf_conc : IsTTensorConcaveOn (Set.Ioi 0) (fun x ↦ Real.log (1 + x)) :=
    ((isTTensorMonotoneOn_Ioi_tfae hf_cont hf_pos).out 1 3).mp hf_mono
  have hA : (bcirc C).PosDef := (TTensor.isTPD_iff_bcirc C).mp hC
  have hB : (bcirc D).PosDef := (TTensor.isTPD_iff_bcirc D).mp hD
  let M := t • bcirc C + (1 - t) • bcirc D
  have hM : M.PosDef := posDef_convex_combo hA hB ht0 ht1
  have hstep : ∀ ε : ℝ, 0 < ε →
      t • cfc Real.log (ε • 1 + bcirc C) + (1 - t) • cfc Real.log (ε • 1 + bcirc D) ≤
        cfc Real.log (ε • 1 + M) := fun ε hε ↦ by
    have hεC : (ε⁻¹ • C).IsTPD := (TTensor.isTPD_iff_bcirc _).mpr
      (by rw [bcirc_smul_real]; exact hA.smul (inv_pos.mpr hε))
    have hεD : (ε⁻¹ • D).IsTPD := (TTensor.isTPD_iff_bcirc _).mpr
      (by rw [bcirc_smul_real]; exact hB.smul (inv_pos.mpr hε))
    have hEε : (t • (ε⁻¹ • C) + (1 - t) • (ε⁻¹ • D)).IsTHermitian :=
      isTHermitian_combo hεC.isTHermitian hεD.isTHermitian t (1 - t)
    have hconc_app := (isTTensorConcaveOn_iff _ _).mp hf_conc m p (ε⁻¹ • C) (ε⁻¹ • D)
      hεC.isTHermitian hεD.isTHermitian
      ((spectrum_subset_Ioi_iff_posDef ((TTensor.isTHermitian_iff_bcirc _).mp hεC.isTHermitian)).mpr
        ((TTensor.isTPD_iff_bcirc _).mp hεC))
      ((spectrum_subset_Ioi_iff_posDef ((TTensor.isTHermitian_iff_bcirc _).mp hεD.isTHermitian)).mpr
        ((TTensor.isTPD_iff_bcirc _).mp hεD)) t ht0 ht1
    rw [le_iff_bcirc_le, bcirc_add, bcirc_smul_real, bcirc_smul_real,
      bcirc_cfcTensor _ hεC.isTHermitian, bcirc_cfcTensor _ hεD.isTHermitian,
      bcirc_cfcTensor _ hEε] at hconc_app
    simp only [bcirc_add, bcirc_smul_real] at hconc_app
    have hscale : ∀ {X : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ} (hX : X.PosDef),
        Real.log ε • (1 : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ) +
          cfc (fun x ↦ Real.log (1 + x)) (ε⁻¹ • X) = cfc Real.log (ε • 1 + X) := fun {X} hX ↦ by
      have hXh := hX.isHermitian
      have h1 : ε • (1 : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ) + X =
          cfc (fun x : ℝ ↦ ε + x) X := by
        rw [← cfc_add_eq hXh (fun _ ↦ ε) (fun x ↦ x), cfc_const_eq hXh]
        congr 1
        exact (cfc_id ℝ X (ha := Matrix.isHermitian_iff_isSelfAdjoint.mp hXh)).symm
      have h2 : ε⁻¹ • X = cfc (fun x : ℝ ↦ ε⁻¹ * x) X := by
        rw [← cfc_mul_eq hXh (fun _ ↦ ε⁻¹) (fun x ↦ x), cfc_const_eq hXh, Matrix.smul_mul,
          Matrix.one_mul]
        congr 1
        exact (cfc_id ℝ X (ha := Matrix.isHermitian_iff_isSelfAdjoint.mp hXh)).symm
      rw [h1, h2, cfc_comp_eq hXh Real.log (fun x : ℝ ↦ ε + x),
        cfc_comp_eq hXh (fun x ↦ Real.log (1 + x)) (fun x : ℝ ↦ ε⁻¹ * x),
        ← cfc_const_eq hXh (Real.log ε), cfc_add_eq hXh]
      refine cfc_congr_eigenvalues hXh fun i ↦ ?_
      have hx0 : 0 < hXh.eigenvalues i := (hXh.posDef_iff_eigenvalues_pos.mp hX) i
      have hpos : 0 < 1 + ε⁻¹ * hXh.eigenvalues i := by positivity
      rw [← Real.log_mul hε.ne' hpos.ne']
      congr 1; field_simp [hε.ne']
    have hMε_eq : t • (ε⁻¹ • bcirc C) + (1 - t) • (ε⁻¹ • bcirc D) = ε⁻¹ • M := by
      dsimp only [M]; rw [smul_add, smul_comm t ε⁻¹, smul_comm (1 - t) ε⁻¹]
    rw [hMε_eq] at hconc_app
    have hadd := add_le_add
      (le_refl (Real.log ε • (1 : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ))) hconc_app
    rw [hscale hM] at hadd
    have hlhs : Real.log ε • (1 : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ) +
        (t • cfc (fun x ↦ Real.log (1 + x)) (ε⁻¹ • bcirc C) +
          (1 - t) • cfc (fun x ↦ Real.log (1 + x)) (ε⁻¹ • bcirc D)) =
        t • cfc Real.log (ε • 1 + bcirc C) + (1 - t) • cfc Real.log (ε • 1 + bcirc D) := by
      rw [← hscale hA, ← hscale hB, smul_add, smul_add, add_add_add_comm, ← add_smul]
      have h1 : t + (1 - t) = 1 := by ring
      rw [h1, one_smul]
    rwa [hlhs] at hadd
  have htend_log : ∀ {X : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ} (hX : X.PosDef),
      Filter.Tendsto (fun ε : ℝ ↦ cfc Real.log (ε • 1 + X)) (𝓝[>] 0) (𝓝 (cfc Real.log X)) :=
    fun {X} hX ↦ by
      have harg : Filter.Tendsto (fun ε : ℝ ↦ ε • (1 : Matrix _ _ ℂ) + X) (𝓝[>] 0) (𝓝 X) := by
        have h1 : Filter.Tendsto (fun ε : ℝ ↦ ε • (1 : Matrix _ _ ℂ) + X) (𝓝[>] 0)
            (𝓝 ((0 : ℝ) • 1 + X)) :=
          (continuousWithinAt_id.smul tendsto_const_nhds).add tendsto_const_nhds
        simpa using h1
      have hmem : Filter.Tendsto (fun ε : ℝ ↦ ε • (1 : Matrix _ _ ℂ) + X) (𝓝[>] 0)
          (𝓝[{Y : Matrix _ _ ℂ | Y.PosDef}] X) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ harg ?_
        filter_upwards [self_mem_nhdsWithin] with ε hε
        exact (Matrix.PosDef.one.smul (Set.mem_Ioi.mp hε)).add hX
      exact (Matrix.contDiffOn_cfc_log (k := 0)).continuousOn X hX |>.tendsto.comp hmem
  have hE : (t • C + (1 - t) • D).IsTHermitian :=
    isTHermitian_combo hC.isTHermitian hD.isTHermitian t (1 - t)
  rw [le_iff_bcirc_le, bcirc_add, bcirc_smul_real, bcirc_smul_real,
    bcirc_log hC.isTHermitian, bcirc_log hD.isTHermitian, bcirc_log hE,
    bcirc_add, bcirc_smul_real, bcirc_smul_real, Matrix.le_iff]
  have htend_diff : Filter.Tendsto
      (fun ε : ℝ ↦ cfc Real.log (ε • 1 + M) -
        (t • cfc Real.log (ε • 1 + bcirc C) + (1 - t) • cfc Real.log (ε • 1 + bcirc D)))
      (𝓝[>] 0)
      (𝓝 (cfc Real.log M -
        (t • cfc Real.log (bcirc C) + (1 - t) • cfc Real.log (bcirc D)))) :=
    (htend_log hM).sub (((htend_log hA).const_smul t).add ((htend_log hB).const_smul (1 - t)))
  refine (isClosed_posSemidef (Fin p × Fin m)).mem_of_tendsto htend_diff ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact Matrix.le_iff.mp (hstep ε (Set.mem_Ioi.mp hε))

/-- `Real.log` is T-product tensor concave on `(0, ∞)`. -/
theorem isTTensorConcaveOn_log : IsTTensorConcaveOn (Set.Ioi 0) Real.log := by
  rw [isTTensorConcaveOn_iff]
  intro m p _ C D hC hD hCI hDI t ht0 ht1
  have hC_pos : C.IsTPD := (TTensor.isTPD_iff_bcirc C).mpr <|
    (spectrum_subset_Ioi_iff_posDef ((TTensor.isTHermitian_iff_bcirc C).mp hC)).mp hCI
  have hD_pos : D.IsTPD := (TTensor.isTPD_iff_bcirc D).mpr <|
    (spectrum_subset_Ioi_iff_posDef ((TTensor.isTHermitian_iff_bcirc D).mp hD)).mp hDI
  rw [← TTensor.log_eq_cfcTensor, ← TTensor.log_eq_cfcTensor, ← TTensor.log_eq_cfcTensor]
  exact log_concaveOn_tpd hC_pos hD_pos ht0 ht1

end Papers.arxiv_2107_06285
