module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pourya Habib Zadeh, Suvrit Sra,
   "Introducing discrepancy values of matrices with application to bounding norms of
   commutators", arXiv:2111.11855v3, https://arxiv.org/abs/2111.11855v3, DOI:
   https://doi.org/10.1016/j.laa.2022.06.026. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2111_11855.Majorization
public import TauCeti.Analysis.Matrix.Polar

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Block Matrices, Orthogonal Subspaces, Matrix Exponentials, and Polar Bounds

Second half of Section 4.4 (`properties.tex`, lines 443--546) of
*Introducing Discrepancy Values of Matrices and their Application to Bounding Norms of Commutators*
by Pourya Habib Zadeh and Suvrit Sra (`arXiv:2111.11855v3`): $2 \times 2$ off-diagonal block
matrices (Corollary 4.17), orthogonal subspace compressions (Corollary 4.18),
Hermitian and polar matrix exponentials (Lemma 4.19, Corollary 4.20), unitary-polar
majorization (Proposition 4.21), and the discrepancy values of the modulus $|A| = (A^* A)^{1/2}$
(eq. 4.11).

## Main declarations

* `blockMatrix2`, `blockMatrix2_def`, `blockMatrix2_mul`, `blockMatrix2_conjTranspose`,
  `blockMatrix2_one`, `blockMatrix2_diagonal`
* `discrepancyValues_blockMatrix2_offDiag_eq_singularValuesVec` (Corollary 4.17 equality)
* `isWeaklyMajorizedBy_discrepancyValues_blockMatrix2_offDiag` (Corollary 4.17 majorization)
* `kyFanNorm_conjTranspose_mul_mul_le_discrepancyNorm`,
  `isWeaklyMajorizedBy_singularValues_conjTranspose_mul_mul` (Corollary 4.18)
* `isWeaklyMajorizedBy_discrepancyValues_exp_I_smul` (Lemma 4.19)
* `exists_unitary_mul_sqrt_conjTranspose_mul_self`
* `isWeaklyMajorizedBy_discrepancyValues_exp_I_smul_sqrt_conjTranspose_mul_self` (Corollary 4.20)
* `isWeaklyMajorizedBy_discrepancyValues_posSemidef_unitary_mul`,
  `isWeaklyMajorizedBy_discrepancyValues_posSemidef_mul_unitary` (Proposition 4.21)
* `discrepancyValues_sqrt_conjTranspose_mul_self`,
  `isWeaklyMajorizedBy_discrepancyValues_sqrt_conjTranspose_mul_self` (eq. 4.11)
-/

public section
noncomputable section

open scoped Matrix BigOperators ComplexOrder MatrixOrder

namespace Papers.arxiv_2111_11855

open Matrix

section BlockAndPolar
variable {n : ℕ}

private abbrev twoMulEquiv (n : ℕ) : Fin (2 * n) ≃ Fin n ⊕ Fin n :=
  (finSumFinEquiv.trans (finCongr (Nat.two_mul n).symm)).symm

/-- $2 \times 2$ block matrix $\begin{bmatrix} A_{11} & A_{12} \\ A_{21} & A_{22} \end{bmatrix}
\in M_{2n}(\mathbb{C})$ indexed by `Fin (2 * n)`. -/
def blockMatrix2 (A₁₁ A₁₂ A₂₁ A₂₂ : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).submatrix (twoMulEquiv n) (twoMulEquiv n)

theorem blockMatrix2_def (A₁₁ A₁₂ A₂₁ A₂₂ : Matrix (Fin n) (Fin n) ℂ) :
    blockMatrix2 A₁₁ A₁₂ A₂₁ A₂₂ =
      (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).submatrix
        (finSumFinEquiv.trans (finCongr (Nat.two_mul n).symm)).symm
        (finSumFinEquiv.trans (finCongr (Nat.two_mul n).symm)).symm := by rfl

/-- Multiplication of $2 \times 2$ block matrices. -/
theorem blockMatrix2_mul (A₁₁ A₁₂ A₂₁ A₂₂ B₁₁ B₁₂ B₂₁ B₂₂ : Matrix (Fin n) (Fin n) ℂ) :
    blockMatrix2 A₁₁ A₁₂ A₂₁ A₂₂ * blockMatrix2 B₁₁ B₁₂ B₂₁ B₂₂ =
      blockMatrix2 (A₁₁ * B₁₁ + A₁₂ * B₂₁) (A₁₁ * B₁₂ + A₁₂ * B₂₂)
        (A₂₁ * B₁₁ + A₂₂ * B₂₁) (A₂₁ * B₁₂ + A₂₂ * B₂₂) := by
  ext i j
  simp only [blockMatrix2, Matrix.mul_apply, submatrix_apply]
  trans ∑ k : Fin n ⊕ Fin n,
      fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ (twoMulEquiv n i) k *
        fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ k (twoMulEquiv n j)
  · exact (twoMulEquiv n).sum_comp fun k ↦
      fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ (twoMulEquiv n i) k *
        fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ k (twoMulEquiv n j)
  · simp only [← fromBlocks_multiply, Matrix.mul_apply]

/-- Conjugate transpose of a $2 \times 2$ block matrix. -/
theorem blockMatrix2_conjTranspose (A₁₁ A₁₂ A₂₁ A₂₂ : Matrix (Fin n) (Fin n) ℂ) :
    (blockMatrix2 A₁₁ A₁₂ A₂₁ A₂₂)ᴴ = blockMatrix2 A₁₁ᴴ A₂₁ᴴ A₁₂ᴴ A₂₂ᴴ := by
  ext i j
  rw [conjTranspose_apply, blockMatrix2, blockMatrix2, submatrix_apply, submatrix_apply,
    ← conjTranspose_apply, fromBlocks_conjTranspose]

/-- The $2 \times 2$ block matrix with identity diagonal blocks equals $I_{2n}$. -/
@[simp] theorem blockMatrix2_one :
    blockMatrix2 (1 : Matrix (Fin n) (Fin n) ℂ) 0 0 (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  rw [blockMatrix2, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

/-- Block diagonal of two diagonal matrices expressed via `blockMatrix2`. -/
theorem blockMatrix2_diagonal (d₁ d₂ : Fin n → ℂ) :
    blockMatrix2 (diagonal d₁) 0 0 (diagonal d₂) =
      diagonal (Sum.elim d₁ d₂ ∘
        (finSumFinEquiv.trans (finCongr (Nat.two_mul n).symm)).symm) := by
  ext i j; obtain ⟨a, rfl⟩ := (twoMulEquiv n).symm.surjective i
  obtain ⟨b, rfl⟩ := (twoMulEquiv n).symm.surjective j
  change (fromBlocks (diagonal d₁) 0 0 (diagonal d₂)).submatrix (twoMulEquiv n) (twoMulEquiv n)
    ((twoMulEquiv n).symm a) ((twoMulEquiv n).symm b) =
    diagonal (Sum.elim d₁ d₂ ∘ twoMulEquiv n) ((twoMulEquiv n).symm a) ((twoMulEquiv n).symm b)
  simp only [submatrix_apply, diagonal_apply, Function.comp_apply,
    Equiv.apply_symm_apply, (twoMulEquiv n).symm.injective.eq_iff]
  cases a <;> cases b <;> simp [diagonal_apply]

/-- **Corollary 4.17, equality** (`properties.tex`, lines 443--478):
$\boldsymbol{\sigma}\!\begin{pmatrix} 0 & A_2 \\ A_1 & 0 \end{pmatrix} =
\boldsymbol{\delta}\!\begin{pmatrix} 0 & A_2 \\ A_1 & 0 \end{pmatrix}$. -/
theorem discrepancyValues_blockMatrix2_offDiag_eq_singularValuesVec
    (A₁ A₂ : Matrix (Fin n) (Fin n) ℂ) :
    discrepancyValues (blockMatrix2 0 A₂ A₁ 0) = singularValuesVec (blockMatrix2 0 A₂ A₁ 0) := by
  let B₀ := blockMatrix2 0 A₂ A₁ 0
  suffices hnorm : ∀ k ≤ 2 * n, discrepancyNorm B₀ k = kyFanNorm B₀ k by
    ext i; rw [discrepancyValues_apply, hnorm (i + 1) (by omega), hnorm i (by omega),
      kyFanNorm_succ, singularValuesVec_apply, add_sub_cancel_left]
  intro k hk; refine le_antisymm (discrepancyNorm_le_kyFanNorm B₀ k) ?_
  obtain ⟨U₁, V₁, hSVD₁⟩ := exists_unitary_mul_diagonal_mul_unitary A₁
  obtain ⟨U₂, V₂, hSVD₂⟩ := exists_unitary_mul_diagonal_mul_unitary A₂
  let d₁ : Fin n → ℂ := fun i ↦ ((toEuclideanLin A₁).singularValues i : ℂ)
  let d₂ : Fin n → ℂ := fun i ↦ ((toEuclideanLin A₂).singularValues i : ℂ)
  let d : Fin (2 * n) → ℂ := Sum.elim d₁ d₂ ∘ twoMulEquiv n
  let Q := blockMatrix2 (0 : Matrix (Fin n) (Fin n) ℂ) U₂.1 U₁.1 0
  let R := blockMatrix2 V₁.1 0 0 V₂.1
  have hQU : Q ∈ unitaryGroup (Fin (2 * n)) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    have h1 : U₁.1ᴴ * U₁.1 = 1 := by simpa [star_eq_conjTranspose] using U₁.2.1
    have h2 : U₂.1ᴴ * U₂.1 = 1 := by simpa [star_eq_conjTranspose] using U₂.2.1
    simp [Q, blockMatrix2_conjTranspose, blockMatrix2_mul, h1, h2, blockMatrix2_one]
  have hRU : R ∈ unitaryGroup (Fin (2 * n)) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    have h1 : V₁.1ᴴ * V₁.1 = 1 := by simpa [star_eq_conjTranspose] using V₁.2.1
    have h2 : V₂.1ᴴ * V₂.1 = 1 := by simpa [star_eq_conjTranspose] using V₂.2.1
    simp [R, blockMatrix2_conjTranspose, blockMatrix2_mul, h1, h2, blockMatrix2_one]
  have hB₀_eq : B₀ = Q * diagonal d * R := by
    have hA₁ : A₁ = U₁.1 * diagonal d₁ * V₁.1 := hSVD₁
    have hA₂ : A₂ = U₂.1 * diagonal d₂ * V₂.1 := hSVD₂
    rw [← blockMatrix2_diagonal d₁ d₂]; simp only [B₀, Q, R, blockMatrix2_mul, zero_mul, mul_zero,
      add_zero, zero_add]
    rw [← hA₁, ← hA₂]
  have hkf : kyFanNorm B₀ k = kyFanNorm (diagonal d) k := by
    rw [hB₀_eq, show Q * diagonal d * R =
      (⟨Q, hQU⟩ : unitaryGroup _ ℂ) * diagonal d * (⟨R, hRU⟩ : unitaryGroup _ ℂ) from rfl,
      kyFanNorm_mul_unitary, kyFanNorm_unitary_mul]
  obtain ⟨s, hscard_mem, hsval⟩ := (isGreatest_kyFanNorm_diagonal hk (d := d)).1
  have hscard : s.card = k := hscard_mem
  let iso := s.orderIsoOfFin hscard
  let e := EuclideanSpace.basisFun (Fin (2 * n)) ℂ
  let u : Fin k → EuclideanSpace ℂ (Fin (2 * n)) := fun j ↦ toEuclideanLin Q (e (iso j).1)
  let v : Fin k → EuclideanSpace ℂ (Fin (2 * n)) := fun j ↦ toEuclideanLin Rᴴ (e (iso j).1)
  have he_inj : Function.Injective fun j : Fin k ↦ (iso j).1 :=
    Subtype.val_injective.comp iso.injective
  have hQhq : Qᴴ * Q = 1 := by simpa [star_eq_conjTranspose] using hQU.1
  have hRRh : R * Rᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hRU
  have hu : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]; intro a b; dsimp [u]
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
      ← toEuclideanLin_mul_apply, hQhq, toLpLin_one, LinearMap.id_apply,
      orthonormal_iff_ite.mp e.orthonormal]
    simp_rw [he_inj.eq_iff]
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]; intro a b; dsimp [v]
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
      conjTranspose_conjTranspose, ← toEuclideanLin_mul_apply, hRRh, toLpLin_one,
      LinearMap.id_apply, orthonormal_iff_ite.mp e.orthonormal]
    simp_rw [he_inj.eq_iff]
  have hbase_inner (M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) (i : Fin (2 * n)) :
      inner ℂ (e i) (toEuclideanLin M (e i)) = M i i := by
    simp [e, EuclideanSpace.basisFun_apply, toLpLin_apply, PiLp.inner_apply,
      EuclideanSpace.single, PiLp.ofLp_single, Matrix.mulVec_single]
  have htr : ∑ j : Fin k, inner ℂ (u j) (v j) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_; dsimp [u, v]
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
      ← toEuclideanLin_mul_apply, hbase_inner]
    have hQh : Qᴴ = blockMatrix2 0 U₁.1ᴴ U₂.1ᴴ 0 := by
      simpa using blockMatrix2_conjTranspose (0 : Matrix (Fin n) (Fin n) ℂ) U₂.1 U₁.1 0
    have hRh : Rᴴ = blockMatrix2 V₁.1ᴴ 0 0 V₂.1ᴴ := by
      simpa using blockMatrix2_conjTranspose V₁.1 0 0 V₂.1
    rw [hQh, hRh, blockMatrix2_mul]; simp only [zero_mul, mul_zero, add_zero, zero_add,
      blockMatrix2, submatrix_apply]
    cases twoMulEquiv n (iso j).1 <;> simp
  have hval : ∑ j : Fin k, (inner ℂ (u j) (toEuclideanLin B₀ (v j))).re = kyFanNorm B₀ k := by
    have hmid : Qᴴ * B₀ * Rᴴ = diagonal d := by
      rw [hB₀_eq]
      calc Qᴴ * (Q * diagonal d * R) * Rᴴ = (Qᴴ * Q) * diagonal d * (R * Rᴴ) := by
            simp only [Matrix.mul_assoc]
        _ = diagonal d := by rw [hQhq, hRRh, one_mul, mul_one]
    have hterm (j : Fin k) : (inner ℂ (u j) (toEuclideanLin B₀ (v j))).re = ‖d (iso j).1‖ := by
      have hc : inner ℂ (u j) (toEuclideanLin B₀ (v j)) = d (iso j).1 := by
        dsimp [u, v]
        rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
          ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, hmid, hbase_inner,
          diagonal_apply_eq]
      rw [hc]; dsimp only [d, Function.comp_apply]
      cases twoMulEquiv n (iso j).1 with
      | inl a =>
        dsimp only [Sum.elim_inl, d₁]; rw [Complex.ofReal_re, Complex.norm_real,
          Real.norm_of_nonneg ((toEuclideanLin A₁).singularValues_nonneg a)]
      | inr b =>
        dsimp only [Sum.elim_inr, d₂]; rw [Complex.ofReal_re, Complex.norm_real,
          Real.norm_of_nonneg ((toEuclideanLin A₂).singularValues_nonneg b)]
    simp_rw [hterm]; rw [hkf, ← hsval]; dsimp only
    rw [← Finset.sum_attach s]; exact Equiv.sum_comp iso.toEquiv fun x : s ↦ ‖d x.1‖
  linarith [sum_re_inner_le_discrepancyNorm B₀ hu hv htr]

/-- **Corollary 4.17, weak majorization** (`properties.tex`, lines 443--456):
$\boldsymbol{\delta}\!\begin{pmatrix} 0 & A_2 \\ A_1 & 0 \end{pmatrix} \prec_w
\boldsymbol{\delta}\!\begin{pmatrix} A_3 & A_2 \\ A_1 & A_4 \end{pmatrix}$. -/
theorem isWeaklyMajorizedBy_discrepancyValues_blockMatrix2_offDiag
    (A₁ A₂ A₃ A₄ : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy (discrepancyValues (blockMatrix2 0 A₂ A₁ 0))
      (discrepancyValues (blockMatrix2 A₃ A₂ A₁ A₄)) := by
  let b : Fin (2 * n) → Fin 2 :=
    fun i ↦ match twoMulEquiv n i with | Sum.inl _ => 0 | Sum.inr _ => 1
  have hanti : antiPinching b (blockMatrix2 A₃ A₂ A₁ A₄) = blockMatrix2 0 A₂ A₁ 0 := by
    ext i j; obtain ⟨x, rfl⟩ := (twoMulEquiv n).symm.surjective i
    obtain ⟨y, rfl⟩ := (twoMulEquiv n).symm.surjective j
    rw [antiPinching_apply]; simp only [blockMatrix2, submatrix_apply, b, Equiv.apply_symm_apply]
    cases x <;> cases y <;> simp
  rw [← hanti]; exact isWeaklyMajorizedBy_discrepancyValues_antiPinching_two b _

/-- **Corollary 4.18, norm form** (`properties.tex`, lines 481--487):
for orthogonal matrix isometries $S \in M_{n, k}(\mathbb{C})$ and $S_\perp \in M_{n, l}(\mathbb{C})$
($S^* S_\perp = 0$), $\|S^* X S_\perp\|_{(m)} \le \|X\|_{(m)}^\delta$ for all $m : \mathbb{N}$. -/
theorem kyFanNorm_conjTranspose_mul_mul_le_discrepancyNorm {k l : ℕ}
    {S : Matrix (Fin n) (Fin k) ℂ} {S_perp : Matrix (Fin n) (Fin l) ℂ}
    (hS : IsMatrixIsometry S) (hSp : IsMatrixIsometry S_perp) (horth : Sᴴ * S_perp = 0)
    (X : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) :
    kyFanNorm (Sᴴ * X * S_perp) m ≤ discrepancyNorm X m := by
  let B := Sᴴ * X * S_perp
  let r := min m (min k l)
  have hkf_eq : kyFanNorm B m = kyFanNorm B r := by
    rw [kyFanNorm_def, kyFanNorm_def, LinearMap.kyFanSum_def, LinearMap.kyFanSum_def]
    refine (Finset.sum_subset (Finset.range_mono (min_le_left m (min k l))) fun i hi hni ↦ ?_).symm
    rw [Finset.mem_range] at hi hni
    rcases le_or_gt k i with hki | hik
    · exact (toEuclideanLin B).singularValues_of_finrank_le_right (by simpa using hki)
    · exact (toEuclideanLin B).singularValues_of_finrank_le (by simpa using (by omega : l ≤ i))
  obtain ⟨w, u, hw, hu, hsum⟩ := (toEuclideanLin B).exists_orthonormal_sum_inner_eq_kyFanSum
    (k := r) (by rw [finrank_euclideanSpace_fin]; exact min_le_of_right_le (min_le_right k l))
    (by rw [finrank_euclideanSpace_fin]; exact min_le_of_right_le (min_le_left k l))
  let u' : Fin r → EuclideanSpace ℂ (Fin n) := fun j ↦ toEuclideanLin S (w j)
  let v' : Fin r → EuclideanSpace ℂ (Fin n) := fun j ↦ toEuclideanLin S_perp (u j)
  have hu' : Orthonormal ℂ u' := by
    rw [orthonormal_iff_ite]; intro i j; dsimp [u']
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
      ← toEuclideanLin_mul_apply, (isMatrixIsometry_iff S).mp hS, toLpLin_one, LinearMap.id_apply,
      orthonormal_iff_ite.mp hw i j]
  have hv' : Orthonormal ℂ v' := by
    rw [orthonormal_iff_ite]; intro i j; dsimp [v']
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
      ← toEuclideanLin_mul_apply, (isMatrixIsometry_iff S_perp).mp hSp, toLpLin_one,
      LinearMap.id_apply, orthonormal_iff_ite.mp hu i j]
  have htr : ∑ j : Fin r, inner ℂ (u' j) (v' j) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_; dsimp [u', v']
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
      ← toEuclideanLin_mul_apply, horth, map_zero, LinearMap.zero_apply, inner_zero_right]
  have hval : ∑ j : Fin r, (inner ℂ (u' j) (toEuclideanLin X (v' j))).re = kyFanNorm B r := by
    have hterm (j : Fin r) :
        inner ℂ (u' j) (toEuclideanLin X (v' j)) = inner ℂ (w j) (toEuclideanLin B (u j)) := by
      dsimp [u', v', B]
      rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
        ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply]
    simp_rw [hterm]
    rw [← Complex.re_sum, hsum]
    simp [kyFanNorm_def]
  rw [hkf_eq]
  exact (hval ▸ sum_re_inner_le_discrepancyNorm X hu' hv' htr).trans
    (monotone_discrepancyNorm X (min_le_left m (min k l)))

/-- **Corollary 4.18** (`properties.tex`, lines 481--487):
$\boldsymbol{\sigma}(S^* X S_\perp) \prec_w \boldsymbol{\delta}(X)|_{\min(k, n - k)}$. -/
theorem isWeaklyMajorizedBy_singularValues_conjTranspose_mul_mul {k : ℕ}
    {S : Matrix (Fin n) (Fin k) ℂ} {S_perp : Matrix (Fin n) (Fin (n - k)) ℂ}
    (hS : IsMatrixIsometry S) (hSp : IsMatrixIsometry S_perp) (horth : Sᴴ * S_perp = 0)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy
      (fun i : Fin (min k (n - k)) ↦ (toEuclideanLin (Sᴴ * X * S_perp)).singularValues i)
      (fun i : Fin (min k (n - k)) ↦ discrepancyValues X ⟨i, by omega⟩) := by
  refine ⟨fun x y (hxy : (x : ℕ) ≤ (y : ℕ)) ↦
      (toEuclideanLin (Sᴴ * X * S_perp)).singularValues_antitone hxy,
    fun _ _ hxy ↦ antitone_discrepancyValues X (Fin.mk_le_mk.mpr hxy),
    fun i ↦ by rw [Pi.zero_apply]; exact (toEuclideanLin (Sᴴ * X * S_perp)).singularValues_nonneg i,
    fun _ ↦ by rw [Pi.zero_apply]; exact discrepancyValues_nonneg X _, fun m ↦ ?_⟩
  let r := min m (min k (n - k))
  have hL : TauCeti.prefixSum m
      (fun i : Fin (min k (n - k)) ↦ (toEuclideanLin (Sᴴ * X * S_perp)).singularValues i) =
      kyFanNorm (Sᴴ * X * S_perp) r := by
    rw [TauCeti.prefixSum_eq_sum_range m (toEuclideanLin (Sᴴ * X * S_perp)).singularValues,
      kyFanNorm_def, LinearMap.kyFanSum_def]
  have hR : TauCeti.prefixSum m
      (fun i : Fin (min k (n - k)) ↦ discrepancyValues X ⟨i, by omega⟩) =
      discrepancyNorm X r := by
    rw [← prefixSum_discrepancyValues_eq X r, ← TauCeti.prefixSum_min m, TauCeti.prefixSum_def,
      TauCeti.prefixSum_def, filter_lt_eq_map_castLE (min_le_right m (min k (n - k))),
      filter_lt_eq_map_castLE (by omega : r ≤ n), Finset.sum_map, Finset.sum_map]; rfl
  rw [hL, hR]; exact kyFanNorm_conjTranspose_mul_mul_le_discrepancyNorm hS hSp horth X r

private lemma tendsto_add_one_smul_exp_inv_sub_one (A : Matrix (Fin n) (Fin n) ℂ) :
    Filter.Tendsto
      (fun m : ℕ ↦ ((m + 1 : ℝ)) • (NormedSpace.exp (((m + 1 : ℝ))⁻¹ • A) - 1))
      Filter.atTop (nhds A) := by
  have hinv_lim : Filter.Tendsto (fun m : ℕ ↦ ((m + 1 : ℝ))⁻¹)
      Filter.atTop (nhdsWithin 0 {(0 : ℝ)}ᶜ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_inv_atTop_zero.comp
        (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
      (Filter.Eventually.of_forall fun m ↦ inv_ne_zero (by positivity))
  open scoped Matrix.Norms.Operator in
  have hderiv0 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) A 0).tendsto_slope_zero.comp hinv_lim
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at hderiv0
  exact hderiv0.congr fun m ↦ by simp only [Function.comp_apply, inv_inv, zero_add]; rfl

/-- **Lemma 4.19** (`properties.tex`, lines 489--518):
for any Hermitian matrix $X \in M_n(\mathbb{C})$,
$\boldsymbol{\delta}(e^{i X}) \prec_w \boldsymbol{\sigma}(X)$. -/
theorem isWeaklyMajorizedBy_discrepancyValues_exp_I_smul {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X.IsHermitian) :
    TauCeti.IsWeaklyMajorizedBy (discrepancyValues (NormedSpace.exp (Complex.I • X)))
      (singularValuesVec X) := by
  refine ⟨antitone_discrepancyValues _, antitone_singularValuesVec X, discrepancyValues_nonneg _,
    singularValuesVec_nonneg X, fun k ↦ ?_⟩
  rw [prefixSum_discrepancyValues_eq, ← kyFanNorm_eq_prefixSum_singularValuesVec]
  have htele (M : Matrix (Fin n) (Fin n) ℂ) (r : ℕ) :
      M ^ r - 1 = ∑ j ∈ Finset.range r, M ^ j * (M - 1) := by
    induction r with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, ← ih, pow_succ, mul_sub, mul_one]; abel
  have hstep (m : ℕ) : discrepancyNorm (NormedSpace.exp (Complex.I • X)) k ≤
      kyFanNorm (((m + 1 : ℝ)) •
        (NormedSpace.exp (((m + 1 : ℝ))⁻¹ • (Complex.I • X)) - 1)) k := by
    let W := NormedSpace.exp (((m + 1 : ℝ))⁻¹ • (Complex.I • X))
    have hWU : W ∈ unitaryGroup (Fin n) ℂ :=
      exp_mem_unitaryGroup_of_conjTranspose_eq_neg (by
        rw [← smul_one_smul ℂ (((m + 1 : ℝ))⁻¹) (Complex.I • X), Complex.real_smul, mul_one,
          conjTranspose_smul, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
          Complex.conj_I, hX.eq, neg_smul, smul_neg])
    have hpow : W ^ (m + 1) = NormedSpace.exp (Complex.I • X) := by
      rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_add, Nat.cast_one,
        mul_inv_cancel₀ (by positivity), one_smul]
    rw [← discrepancyNorm_sub_smul_one _ 1 k, one_smul, ← hpow, htele W (m + 1)]
    refine (discrepancyNorm_sum_le (Finset.range (m + 1)) _ k).trans ?_
    have hterm (j : ℕ) : discrepancyNorm (W ^ j * (W - 1)) k ≤ kyFanNorm (W - 1) k :=
      (discrepancyNorm_le_kyFanNorm _ k).trans_eq
        (kyFanNorm_unitary_mul ⟨W ^ j, Submonoid.pow_mem _ hWU j⟩ (W - 1) k)
    refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq ?_
    let c : ℝ := m + 1
    have hrhs : kyFanNorm (c • (W - 1)) k = c * kyFanNorm (W - 1) k := by
      rw [← smul_one_smul ℂ c (W - 1), Complex.real_smul, mul_one, kyFanNorm_smul,
        Complex.norm_real, Real.norm_of_nonneg (by dsimp [c]; positivity)]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    exact hrhs.symm
  have hkf_lim := ((continuous_kyFanNorm_rect k).tendsto (Complex.I • X)).comp
    (tendsto_add_one_smul_exp_inv_sub_one (Complex.I • X))
  rw [kyFanNorm_smul, Complex.norm_I, one_mul] at hkf_lim
  exact ge_of_tendsto' hkf_lim hstep

/-- Joint modulus/polar decomposition of $A \in M_n(\mathbb{C})$: $\sqrt{A^* A}$ is PSD, has the
same singular values as $A$, and $A = W \sqrt{A^* A}$ for some $W \in \mathbf{U}(n)$. -/
theorem polar_and_sqrt_conjTranspose_mul_self (A : Matrix (Fin n) (Fin n) ℂ) :
    (CFC.sqrt (Aᴴ * A)).PosSemidef ∧
    singularValuesVec (CFC.sqrt (Aᴴ * A)) = singularValuesVec A ∧
    (∃ W : unitaryGroup (Fin n) ℂ, A = W.1 * CFC.sqrt (Aᴴ * A)) := by
  obtain ⟨U, V, hSVD⟩ := exists_unitary_mul_diagonal_mul_unitary A
  let σ := singularValuesVec A
  let D := diagonal fun i ↦ (σ i : ℂ)
  let S₀ := diagonal (fun i ↦ (Real.sqrt (σ i) : ℂ)) * V.1
  let P := V.1ᴴ * D * V.1
  have hS₀_sq : S₀ᴴ * S₀ = P := by
    dsimp [S₀, P, D]; rw [conjTranspose_mul, diagonal_conjTranspose]
    calc V.1ᴴ * diagonal (star fun i ↦ (Real.sqrt (σ i) : ℂ)) *
          (diagonal (fun i ↦ (Real.sqrt (σ i) : ℂ)) * V.1)
        = V.1ᴴ * (diagonal (star fun i ↦ (Real.sqrt (σ i) : ℂ)) *
            diagonal (fun i ↦ (Real.sqrt (σ i) : ℂ))) * V.1 := by simp only [Matrix.mul_assoc]
      _ = V.1ᴴ * diagonal (fun i ↦ (σ i : ℂ)) * V.1 := by
          rw [diagonal_mul_diagonal]
          refine congrArg (fun M ↦ V.1ᴴ * M * V.1) (congrArg diagonal (funext fun i ↦ ?_))
          change starRingEnd ℂ (Real.sqrt (σ i) : ℂ) * (Real.sqrt (σ i) : ℂ) = (σ i : ℂ)
          rw [Complex.conj_ofReal, ← sq, ← Complex.ofReal_pow,
            Real.sq_sqrt (singularValuesVec_nonneg A i)]
  have hP_psd : P.PosSemidef := hS₀_sq ▸ posSemidef_conjTranspose_mul_self S₀
  have hVVh : V.1 * V.1ᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp V.2
  have hUhu : U.1ᴴ * U.1 = 1 := by simpa [star_eq_conjTranspose] using U.2.1
  have hPP : P * P = Aᴴ * A := by
    have hD_herm : Dᴴ = D := by
      ext i j; simp only [D, conjTranspose_apply, diagonal_apply, RCLike.star_def]
      split_ifs with h1 h2 <;> simp_all
    have h1 : P * P = V.1ᴴ * (D * D) * V.1 := by
      dsimp [P]
      calc V.1ᴴ * D * V.1 * (V.1ᴴ * D * V.1) = V.1ᴴ * D * (V.1 * V.1ᴴ) * D * V.1 := by
            simp only [Matrix.mul_assoc]
        _ = V.1ᴴ * (D * D) * V.1 := by rw [hVVh, mul_one, Matrix.mul_assoc V.1ᴴ]
    have hA_eq : A = U.1 * D * V.1 := by simpa [D, σ, singularValuesVec_apply] using hSVD
    have h2 : Aᴴ * A = V.1ᴴ * (D * D) * V.1 := by
      rw [hA_eq, conjTranspose_mul, conjTranspose_mul, hD_herm]
      calc V.1ᴴ * (D * U.1ᴴ) * (U.1 * D * V.1) = V.1ᴴ * D * (U.1ᴴ * U.1) * D * V.1 := by
            simp only [Matrix.mul_assoc]
        _ = V.1ᴴ * (D * D) * V.1 := by rw [hUhu, mul_one, Matrix.mul_assoc V.1ᴴ]
    exact h1.trans h2.symm
  have hsqrt_eq : CFC.sqrt (Aᴴ * A) = P :=
    CFC.sqrt_unique hPP (Matrix.nonneg_iff_posSemidef.mpr hP_psd)
  refine ⟨hsqrt_eq ▸ hP_psd, ?_, ⟨U * V, ?_⟩⟩
  · rw [hsqrt_eq]; ext i; rw [singularValuesVec_apply]
    exact singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary P σ
      (singularValuesVec_nonneg A) (antitone_singularValuesVec A) (star V) V rfl i
  · rw [hsqrt_eq]; dsimp [P, Submonoid.coe_mul]
    calc A = U.1 * D * V.1 := by simpa [D, σ, singularValuesVec_apply] using hSVD
      _ = U.1 * (V.1 * V.1ᴴ) * D * V.1 := by rw [hVVh, mul_one]
      _ = (U.1 * V.1) * (V.1ᴴ * D * V.1) := by simp only [Matrix.mul_assoc]

/-- Polar decomposition $A = W |A|$ with $W \in \mathbf{U}(n)$ and $|A| = \sqrt{A^* A}$. -/
theorem exists_unitary_mul_sqrt_conjTranspose_mul_self (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ W : unitaryGroup (Fin n) ℂ, A = W.1 * CFC.sqrt (Aᴴ * A) :=
  (polar_and_sqrt_conjTranspose_mul_self A).2.2

/-- **Corollary 4.20** (`properties.tex`, lines 520--526):
$\boldsymbol{\delta}(e^{i |A|}) \prec_w \boldsymbol{\sigma}(A)$ for $|A| = (A^* A)^{1/2}$. -/
theorem isWeaklyMajorizedBy_discrepancyValues_exp_I_smul_sqrt_conjTranspose_mul_self
    (A : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy
      (discrepancyValues (NormedSpace.exp (Complex.I • CFC.sqrt (Aᴴ * A))))
      (singularValuesVec A) := by
  obtain ⟨hpsd, hsv, -⟩ := polar_and_sqrt_conjTranspose_mul_self A
  rw [← hsv]; exact isWeaklyMajorizedBy_discrepancyValues_exp_I_smul hpsd.isHermitian

/-- **Proposition 4.21, left unitary multiplication** (`properties.tex`, lines 533--546):
for positive semidefinite $P \in M_n(\mathbb{C})$ and $Q \in \mathbf{U}(n)$,
$\boldsymbol{\delta}(P) \prec_w \boldsymbol{\delta}(Q P)$. -/
theorem isWeaklyMajorizedBy_discrepancyValues_posSemidef_unitary_mul
    {P : Matrix (Fin n) (Fin n) ℂ} (hP : P.PosSemidef) (Q : unitaryGroup (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy (discrepancyValues P) (discrepancyValues (Q.1 * P)) := by
  refine ⟨antitone_discrepancyValues P, antitone_discrepancyValues _, discrepancyValues_nonneg P,
    discrepancyValues_nonneg _, fun k ↦ ?_⟩
  rw [prefixSum_discrepancyValues_eq, prefixSum_discrepancyValues_eq]
  obtain ⟨⟨α, hα⟩, _⟩ := isLeast_kyFanNorm_sub_smul (k := k) (Q.1 * P)
  rw [← hα]; dsimp only
  have hQQh : Q.1 * Q.1ᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp Q.2
  rw [show Q.1 * P - α • 1 = Q.1 * (P - α • Q.1ᴴ) by rw [mul_sub, mul_smul_comm, hQQh],
    kyFanNorm_unitary_mul]
  refine (discrepancyNorm_le_kyFanNorm_sub_smul P (‖α‖ : ℂ) k).trans ?_
  have h1_herm : (((-‖α‖ : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_one, RCLike.star_def, Complex.conj_ofReal]
  have hshift_eq : P - (‖α‖ : ℂ) • 1 = P + ((-‖α‖ : ℝ) : ℂ) • 1 := by
    rw [Complex.ofReal_neg, neg_smul, sub_eq_add_neg]
  have hPr : (P + ((-‖α‖ : ℝ) : ℂ) • 1).IsHermitian := hP.isHermitian.add h1_herm
  have hsv_P : singularValuesVec P = eigVal hP.isHermitian :=
    funext (singularValuesVec_of_eigenvalues₀_nonneg hP.isHermitian hP.eigenvalues₀_nonneg)
  have hsv_Q (i : Fin n) : singularValuesVec (α • Q.1ᴴ) i = ‖α‖ := by
    have hQh : Q.1ᴴ = ((star Q : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * 1 := by
      simp [star_eq_conjTranspose]
    rw [singularValuesVec_apply, map_smul, LinearMap.singularValues_smul, Finsupp.smul_apply,
      smul_eq_mul, hQh, singularValues_toEuclideanLin_unitary_mul, ← singularValuesVec_apply,
      singularValuesVec_one, Pi.one_apply, mul_one]
  have hsv_shift : singularValuesVec (P - (‖α‖ : ℂ) • 1) =
      TauCeti.decSort fun i ↦ |singularValuesVec P i - singularValuesVec (α • Q.1ᴴ) i| := by
    rw [hshift_eq, singularValuesVec_eq_decSort_abs_eigVal hPr]; congr 1; ext i
    rw [eigVal_add_real_smul_one hP.isHermitian (-‖α‖) hPr i, hsv_P, hsv_Q i, sub_eq_add_neg]
  rw [kyFanNorm_eq_prefixSum_singularValuesVec, kyFanNorm_eq_prefixSum_singularValuesVec, hsv_shift]
  exact (isWeaklyMajorizedBy_decSort_abs_singularValuesVec_sub P (α • Q.1ᴴ)).prefixSum_le k

/-- **Proposition 4.21, right unitary multiplication**:
$\boldsymbol{\delta}(P) \prec_w \boldsymbol{\delta}(P Q)$ for PSD $P$ and $Q \in \mathbf{U}(n)$. -/
theorem isWeaklyMajorizedBy_discrepancyValues_posSemidef_mul_unitary
    {P : Matrix (Fin n) (Fin n) ℂ} (hP : P.PosSemidef) (Q : unitaryGroup (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy (discrepancyValues P) (discrepancyValues (P * Q.1)) := by
  have h := isWeaklyMajorizedBy_discrepancyValues_posSemidef_unitary_mul hP (star Q)
  have hconj : (P * Q.1)ᴴ = (star Q : unitaryGroup (Fin n) ℂ).1 * P := by
    simp [conjTranspose_mul, hP.isHermitian.eq, star_eq_conjTranspose]
  rwa [← hconj, discrepancyValues_conjTranspose] at h

/-- **Equation (4.11), closed form** (`properties.tex`, line 530):
$\boldsymbol{\delta}(|A|) = \frac{1}{2}|\boldsymbol{\sigma}^\downarrow(A) -
\boldsymbol{\sigma}^\uparrow(A)|_\downarrow$, where $|A| = (A^* A)^{1/2}$. -/
theorem discrepancyValues_sqrt_conjTranspose_mul_self (A : Matrix (Fin n) (Fin n) ℂ) :
    discrepancyValues (CFC.sqrt (Aᴴ * A)) =
      TauCeti.decSort
        (fun j : Fin n ↦ |singularValuesVec A j - singularValuesVec A j.rev| / 2) := by
  obtain ⟨hpsd, hsv, -⟩ := polar_and_sqrt_conjTranspose_mul_self A
  have heig (j : Fin n) : eigVal hpsd.isHermitian j = singularValuesVec A j := by
    rw [← hsv, singularValuesVec_of_eigenvalues₀_nonneg hpsd.isHermitian hpsd.eigenvalues₀_nonneg]
  let w : Fin n → ℝ := fun j ↦ |singularValuesVec A j - singularValuesVec A j.rev| / 2
  let toNat (i : ℕ) : ℕ :=
    if i / 2 < n / 2 then if i % 2 = 0 then i / 2 else n - 1 - i / 2 else n / 2
  let invNat (j : ℕ) : ℕ :=
    if j < n / 2 then 2 * j else if n - 1 - j < n / 2 then 2 * (n - 1 - j) + 1 else n - 1
  have hto_lt {i : ℕ} (hi : i < n) : toNat i < n := by dsimp [toNat]; split_ifs <;> omega
  have hinv_lt {j : ℕ} (hj : j < n) : invNat j < n := by dsimp [invNat]; split_ifs <;> omega
  have hleft {i : ℕ} (hi : i < n) : invNat (toNat i) = i := by
    dsimp [toNat, invNat]; split_ifs <;> omega
  have hright {j : ℕ} (hj : j < n) : toNat (invNat j) = j := by
    dsimp [toNat, invNat]; split_ifs <;> omega
  let π : Equiv.Perm (Fin n) :=
    { toFun := fun i ↦ ⟨toNat i, hto_lt i.isLt⟩
      invFun := fun j ↦ ⟨invNat j, hinv_lt j.isLt⟩
      left_inv := fun i ↦ Fin.ext (hleft i.isLt)
      right_inv := fun j ↦ Fin.ext (hright j.isLt) }
  have hcomp : w ∘ π = discrepancyValues (CFC.sqrt (Aᴴ * A)) := by
    ext i; change w (π i) = discrepancyValues (CFC.sqrt (Aᴴ * A)) i
    by_cases hlt : (i : ℕ) / 2 < n / 2
    · let r : Fin (n / 2) := ⟨(i : ℕ) / 2, hlt⟩
      have hspr : spectralSpread hpsd.isHermitian r / 2 =
          (singularValuesVec A ⟨r, by omega⟩ - singularValuesVec A ⟨n - 1 - r, by omega⟩) / 2 := by
        rw [spectralSpread_apply, ← heig ⟨r, by omega⟩, ← heig ⟨n - 1 - r, by omega⟩]
        simp [eigVal_apply]
      have hge : singularValuesVec A ⟨n - 1 - r, by omega⟩ ≤ singularValuesVec A ⟨r, by omega⟩ :=
        antitone_singularValuesVec A (Fin.mk_le_mk.mpr (by omega))
      by_cases hpar : (i : ℕ) % 2 = 0
      · have hπi : π i = ⟨r, by omega⟩ := Fin.ext (by simp [π, toNat, hlt, hpar, r])
        have hi_eq : i = ⟨2 * r, by omega⟩ := Fin.ext (by dsimp [r]; omega)
        have hrev : (⟨(r : ℕ), by omega⟩ : Fin n).rev = ⟨n - 1 - r, by omega⟩ :=
          Fin.ext (by simp [Fin.rev]; omega)
        rw [hπi]; conv_rhs => rw [hi_eq]
        rw [(discrepancyValues_of_isHermitian_pair hpsd.isHermitian r).1, hspr]
        dsimp only [w]; rw [hrev, abs_of_nonneg (sub_nonneg.mpr hge)]
      · have hπi : π i = ⟨n - 1 - r, by omega⟩ := Fin.ext (by simp [π, toNat, hlt, hpar, r])
        have hi_eq : i = ⟨2 * r + 1, by omega⟩ := Fin.ext (by dsimp [r]; omega)
        have hrev : (⟨n - 1 - (r : ℕ), by omega⟩ : Fin n).rev = ⟨r, by omega⟩ :=
          Fin.ext (by simp [Fin.rev]; omega)
        rw [hπi]; conv_rhs => rw [hi_eq]
        rw [(discrepancyValues_of_isHermitian_pair hpsd.isHermitian r).2, hspr]
        dsimp only [w]; rw [hrev, ← abs_neg, neg_sub, abs_of_nonneg (sub_nonneg.mpr hge)]
    · have hodd : n % 2 = 1 := by have := i.isLt; omega
      have hπi : π i = ⟨n / 2, by omega⟩ := Fin.ext (by simp [π, toNat, hlt])
      have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
      have hrev : (⟨n / 2, by omega⟩ : Fin n).rev = ⟨n / 2, by omega⟩ :=
        Fin.ext (by simp [Fin.rev]; omega)
      rw [hπi]; conv_rhs => rw [hi_eq]
      rw [discrepancyValues_of_isHermitian_odd_last hpsd.isHermitian hodd]
      dsimp only [w]; rw [hrev, sub_self, abs_zero, zero_div]
  rw [← TauCeti.decSort_comp_perm w π, hcomp,
    TauCeti.decSort_eq_self_of_antitone (antitone_discrepancyValues _)]

/-- **Equation (4.11), weak majorization** (`properties.tex`, line 530):
$\boldsymbol{\delta}(|A|) \prec_w \boldsymbol{\delta}(A)$ for every $A \in M_n(\mathbb{C})$. -/
theorem isWeaklyMajorizedBy_discrepancyValues_sqrt_conjTranspose_mul_self
    (A : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy (discrepancyValues (CFC.sqrt (Aᴴ * A))) (discrepancyValues A) := by
  obtain ⟨hpsd, -, ⟨W, hA⟩⟩ := polar_and_sqrt_conjTranspose_mul_self A
  conv_rhs => rw [hA]
  exact isWeaklyMajorizedBy_discrepancyValues_posSemidef_unitary_mul hpsd W

end BlockAndPolar

end Papers.arxiv_2111_11855
