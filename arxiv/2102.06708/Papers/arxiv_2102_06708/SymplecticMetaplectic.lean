module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: K. R. Parthasarathy,
"A pedagogical note on the computation of relative entropy of two n-mode gaussian states",
arXiv:2102.06708 (v2), https://arxiv.org/abs/2102.06708. Original paper copyright (c) 2021
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06708.WeylOperators

import PaperLib.Analysis.LinearCanonicalTransform.OneDim
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.arxiv_2102_06708.WeylIrreducibility
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# Williamson Normal Form and the Metaplectic Unitary Representation

This module formalizes Section 3 (*Williamson's theorem applied to $n$-mode gaussian covariance
matrix*) of K. R. Parthasarathy, *"A pedagogical note on the computation of relative entropy of two
$n$-mode gaussian states"*, `arXiv:2102.06708v2`.

## Main declarations

* `Papers.«arxiv-2102.06708».posDef_of_isSymm_of_uncertaintyMatrix_posSemidef`,
  `Papers.«arxiv-2102.06708».IsGaussianCovariance.symplectic_conj`,
  `Papers.«arxiv-2102.06708».isGaussianCovariance_williamsonDiag_iff`,
  `Papers.«arxiv-2102.06708».exists_williamsonNormalForm`,
  `Papers.«arxiv-2102.06708».williamsonNormalForm_unique`:
  Williamson normal form $C = L^T \mathrm{diag}(\nu, \nu) L$ with decreasing symplectic eigenvalues
  $\nu_1 \ge \dots \ge \nu_n \ge 1/2$ and uniqueness (Eq. 3.1).
* `Papers.«arxiv-2102.06708».symplecticAction_fromBlocks`,
  `Papers.«arxiv-2102.06708».symplecticForm_symplecticAction`,
  `Papers.«arxiv-2102.06708».exists_symplectic_eq_3_3_printed_ne`:
  repaired block formula for $L \circ \mathbf{u}$ (Eq. 3.3), symplectic-form invariance, and an
  explicit $n = 1$ counterexample to the subscript misprint on the second line of Eq. (3.3).
* `Papers.«arxiv-2102.06708».lowerShearUnitary`,
  `Papers.«arxiv-2102.06708».diagScaleUnitary`,
  `Papers.«arxiv-2102.06708».fourierUnitary`,
  `Papers.«arxiv-2102.06708».upperShearUnitary`:
  the four elementary metaplectic unitary operators on `BosonFockSpace n` and their Weyl
  conjugation identities.
* `Papers.«arxiv-2102.06708».kerProjMatrix`,
  `Papers.«arxiv-2102.06708».isUnit_det_add_mul_kerProjMatrix`,
  `Papers.«arxiv-2102.06708».symplectic_mul_lowerShear_eq`,
  `Papers.«arxiv-2102.06708».metaplecticUnitary`,
  `Papers.«arxiv-2102.06708».metaplecticUnitary_conj_weylUnitary`,
  `Papers.«arxiv-2102.06708».metaplecticUnitary_unique`:
  generator factorization of $\mathrm{Sp}(2n, \mathbb{R})$ and **Theorem 1** (Eq. 3.2–3.4)
  constructing $\Gamma(L)$ with $\Gamma(L) W(\mathbf{u}) \Gamma(L)^{-1} = W(L \circ \mathbf{u})$
  and proving uniqueness up to a unit-modulus scalar.

## Source correspondence

* Section 3, Eq. (3.1), lines 187–203: `exists_williamsonNormalForm`,
  `williamsonNormalForm_unique`.
* Section 3, Theorem 1, Eq. (3.2)–(3.4), lines 205–230: `symplecticAction_fromBlocks`,
  `lowerShearUnitary`, `diagScaleUnitary`, `fourierUnitary`, `upperShearUnitary`,
  `metaplecticUnitary`, `metaplecticUnitary_conj_weylUnitary`, `metaplecticUnitary_unique`.

## Formalization notes

* Section 3, Theorem 1, line 217, Eq. (3.3) of `arXiv:2102.06708v2`: $A_{12}\mathbf{y}$ is
  misprinted as $A_{22}\mathbf{y}$ in the real part of $L \circ \mathbf{u}$, witnessed by
  `exists_symplectic_eq_3_3_printed_ne` and repaired by `symplecticAction_fromBlocks`. See
  `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Matrix Complex MeasureTheory Filter Topology
open scoped BigOperators ComplexOrder InnerProductSpace MatrixOrder ENNReal

namespace Papers.arxiv_2102_06708

variable {n : ℕ}

/-! ### 1. Symplectic action on complex phase space and repaired Eq. (3.3) -/

@[simp]
theorem symplecticAction_zero (L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    symplecticAction L (0 : Fin n → ℂ) = 0 := by
  simp [symplecticAction_def]

@[simp]
theorem symplecticAction_one (u : Fin n → ℂ) :
    symplecticAction (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) u = u := by
  simp [symplecticAction_def]

theorem symplecticAction_add (L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (u v : Fin n → ℂ) :
    symplecticAction L (u + v) = symplecticAction L u + symplecticAction L v := by
  simp [symplecticAction_def, mulVec_add]

theorem symplecticAction_mul (L₁ L₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (u : Fin n → ℂ) :
    symplecticAction (L₁ * L₂) u = symplecticAction L₁ (symplecticAction L₂ u) := by
  simp [symplecticAction_def, mulVec_mulVec]

/-- Any symplectic matrix $L \in \mathrm{Sp}(2n, \mathbb{R})$ preserves the canonical symplectic
form $\omega(\mathbf{u}, \mathbf{v})$. -/
theorem symplecticForm_symplecticAction {L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hL : L ∈ Matrix.symplecticGroup (Fin n) ℝ) (u v : Fin n → ℂ) :
    symplecticForm (symplecticAction L u) (symplecticAction L v) = symplecticForm u v := by
  have hJ : Lᵀ * Matrix.symplecticJ n * L = Matrix.symplecticJ n :=
    Matrix.mem_symplecticGroup_iff_transpose_mul_symplecticJ_mul.mp hL
  rw [symplecticForm_def, symplecticForm_def, toRealPhase_symplecticAction,
    toRealPhase_symplecticAction]
  calc (L *ᵥ toRealPhase u) ⬝ᵥ (Matrix.symplecticJ n *ᵥ (L *ᵥ toRealPhase v))
      = ((L *ᵥ toRealPhase u) ᵥ* Matrix.symplecticJ n) ⬝ᵥ (L *ᵥ toRealPhase v) :=
          dotProduct_mulVec _ _ _
    _ = (((L *ᵥ toRealPhase u) ᵥ* Matrix.symplecticJ n) ᵥ* L) ⬝ᵥ toRealPhase v :=
          dotProduct_mulVec _ _ _
    _ = ((toRealPhase u ᵥ* Lᵀ) ᵥ* Matrix.symplecticJ n ᵥ* L) ⬝ᵥ toRealPhase v := by
          rw [vecMul_transpose]
    _ = (toRealPhase u ᵥ* (Lᵀ * Matrix.symplecticJ n * L)) ⬝ᵥ toRealPhase v := by
          rw [vecMul_vecMul, vecMul_vecMul, ← Matrix.mul_assoc]
    _ = toRealPhase u ⬝ᵥ (Matrix.symplecticJ n *ᵥ toRealPhase v) := by
          rw [hJ, dotProduct_mulVec]

/-- **Repaired Equation (3.3)**: for $L = \begin{pmatrix} A_{11} & A_{12} \\ A_{21} & A_{22}
\end{pmatrix}$ and $\mathbf{u} = \mathbf{x} + i\mathbf{y}$,
$L \circ \mathbf{u} = (A_{11}\mathbf{x} + A_{12}\mathbf{y}) +
i(A_{21}\mathbf{x} + A_{22}\mathbf{y})$ (correcting the misprinted $A_{22}\mathbf{y}$ in the real
part on line 217 of `arXiv:2102.06708v2`). -/
theorem symplecticAction_fromBlocks (A₁₁ A₁₂ A₂₁ A₂₂ : Matrix (Fin n) (Fin n) ℝ)
    (x y : Fin n → ℝ) :
    symplecticAction (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) (ofRealPhase (Sum.elim x y)) =
      ofRealPhase
        (Sum.elim (A₁₁.mulVec x + A₁₂.mulVec y) (A₂₁.mulVec x + A₂₂.mulVec y)) := by
  rw [symplecticAction_def, toRealPhase_ofRealPhase, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]

/-- **Section 3 Equation (3.3) misprint witness (`README.md`)**: for $n = 1$,
$L = J_2 = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix} \in \mathrm{Sp}(2, \mathbb{R})$,
$\mathbf{x} = 0$, and $\mathbf{y} = 1$ ($\mathbf{u} = i$), `symplecticAction L u` equals $1$,
whereas the printed formula $(A_{11}\mathbf{x} + A_{22}\mathbf{y}) +
i(A_{21}\mathbf{x} + A_{22}\mathbf{y})$ evaluates to $0$. -/
theorem exists_symplectic_eq_3_3_printed_ne :
    ∃ (A₁₁ A₁₂ A₂₁ A₂₂ : Matrix (Fin 1) (Fin 1) ℝ) (x y : Fin 1 → ℝ),
      Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ ∈ Matrix.symplecticGroup (Fin 1) ℝ ∧
        symplecticAction (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) (ofRealPhase (Sum.elim x y)) ≠
          ofRealPhase
            (Sum.elim (A₁₁.mulVec x + A₂₂.mulVec y) (A₂₁.mulVec x + A₂₂.mulVec y)) := by
  refine ⟨0, 1, -1, 0, 0, fun _ ↦ 1, ?_, ?_⟩
  · simpa [Matrix.symplecticJ_def] using Matrix.symplecticJ_mem_symplecticGroup 1
  · intro heq
    have h0 := congrArg (fun f : Fin 1 → ℂ ↦ (f 0).re) heq
    rw [symplecticAction_fromBlocks] at h0
    simp at h0

/-! ### 2. Williamson normal form for $n$-mode Gaussian covariance matrices (Eq. 3.1) -/

private theorem dotProduct_transpose_mulVec {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (a b : ι → ℝ) :
    dotProduct a (M.mulVec b) = dotProduct (Mᵀ.mulVec a) b := by
  rw [dotProduct_mulVec, mulVec_transpose]

/-- The Robertson–Schrödinger uncertainty condition $C + \frac{i}{2}J \ge 0$ for a real symmetric
matrix $C$ implies that $C$ is strictly positive definite. -/
theorem posDef_of_isSymm_of_uncertaintyMatrix_posSemidef
    {C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hSymm : C.IsSymm) (hUnc : (uncertaintyMatrix C).PosSemidef) :
    C.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hSymm, fun v hv ↦ ?_⟩
  have hvv_pos : 0 < dotProduct v v := by
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun q _ ↦ mul_self_nonneg (v q))
      ⟨p, Finset.mem_univ p, mul_self_pos.mpr hp⟩
  let u : Fin n ⊕ Fin n → ℝ := (Matrix.symplecticJ n).mulVec v
  have hvJu : dotProduct v ((Matrix.symplecticJ n).mulVec u) = -dotProduct v v := by
    dsimp only [u]
    rw [mulVec_mulVec, Matrix.symplecticJ_mul_symplecticJ, neg_mulVec, one_mulVec, dotProduct_neg]
  have hskew (a : Fin n ⊕ Fin n → ℝ) : dotProduct a ((Matrix.symplecticJ n).mulVec a) = 0 := by
    have h1 := dotProduct_transpose_mulVec (Matrix.symplecticJ n) a a
    rw [Matrix.symplecticJ_transpose, neg_mulVec, neg_dotProduct,
      dotProduct_comm (Matrix.symplecticJ n *ᵥ a) a] at h1
    linarith
  have huJv : dotProduct u ((Matrix.symplecticJ n).mulVec v) = dotProduct v v := by
    rw [dotProduct_transpose_mulVec, Matrix.symplecticJ_transpose, neg_mulVec, neg_dotProduct,
      dotProduct_comm, hvJu, neg_neg]
  have hreal_mv (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (a : Fin n ⊕ Fin n → ℝ) :
      (M.map Complex.ofReal).mulVec (fun p ↦ (a p : ℂ)) = fun p ↦ ((M.mulVec a p : ℝ) : ℂ) := by
    ext p; simp [mulVec, dotProduct]
  have hreal_dp (a b : Fin n ⊕ Fin n → ℝ) :
      dotProduct (fun p ↦ (a p : ℂ)) (fun p ↦ (b p : ℂ)) = ((dotProduct a b : ℝ) : ℂ) := by
    simp [dotProduct]
  have hquad (a b : Fin n ⊕ Fin n → ℝ) :
      0 ≤ dotProduct a (C.mulVec a) + dotProduct b (C.mulVec b) +
        dotProduct b ((Matrix.symplecticJ n).mulVec a) := by
    let w : Fin n ⊕ Fin n → ℂ := (fun p ↦ (a p : ℂ)) + Complex.I • (fun p ↦ (b p : ℂ))
    have hw0 := (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hUnc).2 w)).1
    have hsw : star w = (fun p ↦ (a p : ℂ)) - Complex.I • (fun p ↦ (b p : ℂ)) := by
      ext p; simp [w, sub_eq_add_neg]
    have habC : dotProduct b (C.mulVec a) = dotProduct a (C.mulVec b) := by
      rw [dotProduct_transpose_mulVec, hSymm.eq, dotProduct_comm]
    have habJ : dotProduct a ((Matrix.symplecticJ n).mulVec b) =
        -dotProduct b ((Matrix.symplecticJ n).mulVec a) := by
      rw [dotProduct_transpose_mulVec, Matrix.symplecticJ_transpose, neg_mulVec, neg_dotProduct,
        dotProduct_comm]
    have hexp : dotProduct (star w) ((uncertaintyMatrix C).mulVec w) =
        ((dotProduct a (C.mulVec a) + dotProduct b (C.mulVec b) +
            dotProduct b ((Matrix.symplecticJ n).mulVec a) : ℝ) : ℂ) := by
      rw [hsw]
      dsimp only [w]
      rw [uncertaintyMatrix_def, add_mulVec, smul_mulVec, mulVec_add, mulVec_smul,
        mulVec_add, mulVec_smul, hreal_mv, hreal_mv, hreal_mv, hreal_mv]
      simp only [dotProduct_add, dotProduct_smul, sub_dotProduct, smul_dotProduct, hreal_dp,
        hskew a, hskew b, habC, habJ, smul_eq_mul]
      push_cast
      ring_nf
      simp [Complex.I_sq]
    rw [hexp, Complex.ofReal_re] at hw0
    exact hw0
  have hCv_nonneg : 0 ≤ dotProduct v (C.mulVec v) := by simpa using hquad v 0
  have hCu_nonneg : 0 ≤ dotProduct u (C.mulVec u) := by simpa using hquad u 0
  by_contra! hle
  have hCv_zero : dotProduct v (C.mulVec v) = 0 := le_antisymm hle hCv_nonneg
  let q := dotProduct u (C.mulVec u)
  let s := dotProduct v v
  have hden : 0 < 2 * q + 1 := by linarith
  have ht := hquad v ((-s / (2 * q + 1)) • u)
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, hCv_zero, huJv,
    zero_add] at ht
  have hmul : 0 ≤ ((-s / (2 * q + 1)) * ((-s / (2 * q + 1)) * q) + (-s / (2 * q + 1)) * s) *
      (2 * q + 1) ^ 2 := mul_nonneg ht (sq_nonneg _)
  have hid : ((-s / (2 * q + 1)) * ((-s / (2 * q + 1)) * q) + (-s / (2 * q + 1)) * s) *
      (2 * q + 1) ^ 2 = -(s ^ 2 * (q + 1)) := by field_simp [hden.ne']; ring
  rw [hid] at hmul
  have hpos : 0 < s ^ 2 * (q + 1) := mul_pos (sq_pos_of_pos hvv_pos) (by linarith)
  linarith

/-- Symplectic congruence preserves `IsGaussianCovariance`. -/
theorem IsGaussianCovariance.symplectic_conj
    {C M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hC : IsGaussianCovariance C) (hM : M ∈ Matrix.symplecticGroup (Fin n) ℝ) :
    IsGaussianCovariance (Mᵀ * C * M) where
  posDef := hC.posDef.transpose_mul_mul_of_mem_symplecticGroup hM
  uncertainty_posSemidef := by
    have hJ : Mᵀ * Matrix.symplecticJ n * M = Matrix.symplecticJ n :=
      Matrix.mem_symplecticGroup_iff_transpose_mul_symplecticJ_mul.mp hM
    have hmul (X Y : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
        X.map Complex.ofReal * Y.map Complex.ofReal = (X * Y).map Complex.ofReal := by
      ext p q; simp [Matrix.mul_apply]
    have hconj : uncertaintyMatrix (Mᵀ * C * M) =
        (M.map Complex.ofReal)ᴴ * uncertaintyMatrix C * M.map Complex.ofReal := by
      have hM_ct : (M.map Complex.ofReal)ᴴ = Mᵀ.map Complex.ofReal := by ext p q; simp
      rw [hM_ct, uncertaintyMatrix_def, uncertaintyMatrix_def, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, hmul, hmul, hmul, hmul, hJ]
    rw [hconj]
    exact hC.uncertainty_posSemidef.conjTranspose_mul_mul_same (M.map Complex.ofReal)

/-- Characterization of `IsGaussianCovariance` on doubled diagonal Williamson matrices:
$\mathrm{diag}(\nu, \nu)$ is a quantum Gaussian covariance matrix iff $\nu_k \ge 1/2$ for all
$k$. -/
theorem isGaussianCovariance_williamsonDiag_iff {ν : Fin n → ℝ} :
    IsGaussianCovariance (Matrix.williamsonDiag ν) ↔ ∀ k : Fin n, 1 / 2 ≤ ν k := by
  have hmv_inl (w : Fin n ⊕ Fin n → ℂ) (k : Fin n) :
      (uncertaintyMatrix (Matrix.williamsonDiag ν)).mulVec w (Sum.inl k) =
        (ν k : ℂ) * w (Sum.inl k) + (Complex.I / 2) * w (Sum.inr k) := by
    rw [uncertaintyMatrix_def, add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.williamsonDiag_def, Matrix.symplecticJ_def]
    have h1 : ((Matrix.fromBlocks (Matrix.diagonal ν) 0 0 (Matrix.diagonal ν)).map
        Complex.ofReal).mulVec w (Sum.inl k) = (ν k : ℂ) * w (Sum.inl k) := by
      simp only [mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
        Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm])
        (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
      simp
    have h2 : ((Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ)
        (1 : Matrix (Fin n) (Fin n) ℝ) (-1 : Matrix (Fin n) (Fin n) ℝ) 0).map
        Complex.ofReal).mulVec w (Sum.inl k) = w (Sum.inr k) := by
      simp only [mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
        Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm])
        (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
      simp
    rw [h1, h2]
  have hmv_inr (w : Fin n ⊕ Fin n → ℂ) (k : Fin n) :
      (uncertaintyMatrix (Matrix.williamsonDiag ν)).mulVec w (Sum.inr k) =
        (ν k : ℂ) * w (Sum.inr k) - (Complex.I / 2) * w (Sum.inl k) := by
    rw [uncertaintyMatrix_def, add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.williamsonDiag_def, Matrix.symplecticJ_def]
    have h1 : ((Matrix.fromBlocks (Matrix.diagonal ν) 0 0 (Matrix.diagonal ν)).map
        Complex.ofReal).mulVec w (Sum.inr k) = (ν k : ℂ) * w (Sum.inr k) := by
      simp only [mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm])
        (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
      simp
    have h2 : ((Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ)
        (1 : Matrix (Fin n) (Fin n) ℝ) (-1) 0).map
        Complex.ofReal).mulVec w (Sum.inr k) = -w (Sum.inl k) := by
      simp only [mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm])
        (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
      simp
    rw [h1, h2]; ring
  constructor
  · intro hC k
    let w : Fin n ⊕ Fin n → ℂ := Sum.elim (Pi.single k 1) (Pi.single k Complex.I)
    have hw := (Complex.nonneg_iff.mp
      ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hC.uncertainty_posSemidef).2 w)).1
    have hdot : (dotProduct (star w)
        ((uncertaintyMatrix (Matrix.williamsonDiag ν)).mulVec w)).re = 2 * ν k - 1 := by
      simp only [dotProduct, Fintype.sum_sum_type, Pi.star_apply, hmv_inl, hmv_inr, w,
        Sum.elim_inl, Sum.elim_inr]
      rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk])
          (fun hk ↦ (hk (Finset.mem_univ k)).elim),
        Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk])
          (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
      simp; ring
    linarith
  · intro hν
    refine ⟨Matrix.posDef_williamsonDiag_iff.mpr fun k ↦ by linarith [hν k], ?_⟩
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    have hsym : (Matrix.williamsonDiag ν).IsSymm := by
      rw [Matrix.williamsonDiag_eq_diagonal_sumElim]
      exact Matrix.isSymm_diagonal _
    refine ⟨isHermitian_uncertaintyMatrix hsym, fun w ↦ ?_⟩
    have hsum :
        dotProduct (star w) ((uncertaintyMatrix (Matrix.williamsonDiag ν)).mulVec w) =
          ∑ k : Fin n,
            (((ν k - 1 / 2 : ℝ) : ℂ) *
                (star (w (Sum.inl k)) * w (Sum.inl k) + star (w (Sum.inr k)) * w (Sum.inr k)) +
              ((1 / 2 : ℝ) : ℂ) *
                (star (w (Sum.inl k) + Complex.I * w (Sum.inr k)) *
                  (w (Sum.inl k) + Complex.I * w (Sum.inr k)))) := by
      simp only [dotProduct, Fintype.sum_sum_type, Pi.star_apply, hmv_inl, hmv_inr,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      apply Complex.ext <;> simp <;> ring
    rw [hsum]
    refine Finset.sum_nonneg fun k _ ↦ add_nonneg ?_ ?_
    · refine mul_nonneg ?_ (add_nonneg (star_mul_self_nonneg _) (star_mul_self_nonneg _))
      rw [Complex.zero_le_real]; linarith [hν k]
    · refine mul_nonneg ?_ (star_mul_self_nonneg _)
      rw [Complex.zero_le_real]; norm_num

private def revPermBlock (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks
    (Matrix.submatrix (1 : Matrix (Fin n) (Fin n) ℝ) Fin.rev id) 0 0
    (Matrix.submatrix (1 : Matrix (Fin n) (Fin n) ℝ) Fin.rev id)

private theorem revPerm_eq_comm {i j : Fin n} : (i.rev = j) ↔ (j.rev = i) :=
  ⟨fun h ↦ by rw [← h, Fin.rev_rev], fun h ↦ by rw [← h, Fin.rev_rev]⟩

private theorem revPermBlock_transpose (n : ℕ) : (revPermBlock n)ᵀ = revPermBlock n := by
  ext (i | i) (j | j)
  · simp only [revPermBlock, Matrix.fromBlocks_apply₁₁, Matrix.transpose_apply,
      Matrix.submatrix_apply, id_eq, Matrix.one_apply, revPerm_eq_comm]
  · simp [revPermBlock]
  · simp [revPermBlock]
  · simp only [revPermBlock, Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply,
      Matrix.submatrix_apply, id_eq, Matrix.one_apply, revPerm_eq_comm]

private theorem revPerm_submatrix_mul_self (n : ℕ) :
    Matrix.submatrix (1 : Matrix (Fin n) (Fin n) ℝ) Fin.rev id *
      Matrix.submatrix (1 : Matrix (Fin n) (Fin n) ℝ) Fin.rev id = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
  rw [Finset.sum_eq_single i.rev (fun b _ hb ↦ by simp [hb.symm])
    (fun hi ↦ (hi (Finset.mem_univ _)).elim)]
  simp

private theorem revPermBlock_mem_symplecticGroup (n : ℕ) :
    revPermBlock n ∈ Matrix.symplecticGroup (Fin n) ℝ := by
  rw [Matrix.mem_symplecticGroup_iff_transpose_mul_symplecticJ_mul, revPermBlock_transpose]
  simp [revPermBlock, Matrix.symplecticJ_def, Matrix.fromBlocks_multiply,
    revPerm_submatrix_mul_self]

private theorem revPermBlock_conj_williamsonDiag (d : Fin n → ℝ) :
    (revPermBlock n)ᵀ * Matrix.williamsonDiag d * revPermBlock n =
      Matrix.williamsonDiag (d ∘ Fin.rev) := by
  rw [revPermBlock_transpose]
  have hdiag :
      Matrix.submatrix (1 : Matrix (Fin n) (Fin n) ℝ) Fin.rev id * Matrix.diagonal d *
        Matrix.submatrix (1 : Matrix (Fin n) (Fin n) ℝ) Fin.rev id =
          Matrix.diagonal (d ∘ Fin.rev) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply,
      Matrix.diagonal_apply]
    rw [Finset.sum_eq_single j.rev
      (fun b _ hb ↦ by
        have hbj : b.rev ≠ j := fun h ↦ hb (by rw [← h, Fin.rev_rev])
        simp [hbj])
      (fun hj ↦ (hj (Finset.mem_univ _)).elim)]
    rw [Finset.sum_eq_single i.rev (fun a _ ha ↦ by simp [ha.symm])
      (fun hi ↦ (hi (Finset.mem_univ _)).elim)]
    by_cases hij : i = j
    · subst hij; simp
    · have hrev : i.rev ≠ j.rev := fun h ↦ hij (Fin.rev_injective h)
      simp [hij, hrev]
  rw [revPermBlock, Matrix.williamsonDiag_def, Matrix.williamsonDiag_def,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [hdiag]

/-- **Williamson Normal Form for $n$-Mode Gaussian Covariance Matrices** (Section 3,
Eq. 3.1): for every quantum Gaussian covariance matrix $C$, there exist decreasing symplectic
eigenvalues $\nu_1 \ge \nu_2 \ge \dots \ge \nu_n \ge 1/2$ and a symplectic matrix
$L \in \mathrm{Sp}(2n, \mathbb{R})$ such that
$C = L^T \begin{pmatrix} \mathrm{diag}(\nu) & 0 \\ 0 & \mathrm{diag}(\nu) \end{pmatrix} L$. -/
theorem exists_williamsonNormalForm {C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hC : IsGaussianCovariance C) :
    ∃ (ν : Fin n → ℝ) (L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
      Antitone ν ∧ (∀ k, 1 / 2 ≤ ν k) ∧ L ∈ Matrix.symplecticGroup (Fin n) ℝ ∧
        C = Lᵀ * Matrix.fromBlocks (Matrix.diagonal ν) 0 0 (Matrix.diagonal ν) * L := by
  obtain ⟨M, hM, d, _, hd_mono, hMCM⟩ := hC.posDef.exists_williamsonDiag
  let ν : Fin n → ℝ := d ∘ Fin.rev
  let M' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := M * revPermBlock n
  have hM' : M' ∈ Matrix.symplecticGroup (Fin n) ℝ :=
    Submonoid.mul_mem _ hM (revPermBlock_mem_symplecticGroup n)
  have hM'CM' : M'ᵀ * C * M' = Matrix.williamsonDiag ν := by
    calc M'ᵀ * C * M'
        = (revPermBlock n)ᵀ * (Mᵀ * C * M) * revPermBlock n := by
            simp [M', Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (revPermBlock n)ᵀ * Matrix.williamsonDiag d * revPermBlock n := by rw [hMCM]
      _ = Matrix.williamsonDiag ν := revPermBlock_conj_williamsonDiag d
  have hν_anti : Antitone ν := fun i j hij ↦ hd_mono (Fin.rev_le_rev.mpr hij)
  have hν_half : ∀ k, 1 / 2 ≤ ν k := by
    have hgauss := hC.symplectic_conj hM'
    rwa [hM'CM', isGaussianCovariance_williamsonDiag_iff] at hgauss
  let L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := M'⁻¹
  have hL : L ∈ Matrix.symplecticGroup (Fin n) ℝ := by
    rw [show L = ((⟨M', hM'⟩ : Matrix.symplecticGroup (Fin n) ℝ)⁻¹ :
      Matrix.symplecticGroup (Fin n) ℝ).1 from (SymplecticGroup.coe_inv' ⟨M', hM'⟩).symm]
    exact ((⟨M', hM'⟩ : Matrix.symplecticGroup (Fin n) ℝ)⁻¹).2
  have hM'L : M' * L = 1 := Matrix.mul_nonsing_inv M' (SymplecticGroup.symplectic_det hM')
  refine ⟨ν, L, hν_anti, hν_half, hL, ?_⟩
  rw [← Matrix.williamsonDiag_def, ← hM'CM']
  calc C = 1ᵀ * C * 1 := by simp
    _ = (M' * L)ᵀ * C * (M' * L) := by rw [hM'L]
    _ = Lᵀ * (M'ᵀ * C * M') * L := by simp [Matrix.transpose_mul, Matrix.mul_assoc]

/-- **Uniqueness of the Williamson Normal Form Symplectic Eigenvalues** (Section 3, Eq. 3.1): the
decreasing positive tuple $\nu_1 \ge \dots \ge \nu_n > 0$ in
$C = L^T \mathrm{diag}(\nu, \nu) L$ is uniquely determined by $C$. -/
theorem williamsonNormalForm_unique
    {C L₁ L₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} {ν₁ ν₂ : Fin n → ℝ}
    (hL₁ : L₁ ∈ Matrix.symplecticGroup (Fin n) ℝ)
    (hL₂ : L₂ ∈ Matrix.symplecticGroup (Fin n) ℝ)
    (hν₁ : ∀ k, 0 < ν₁ k) (hν₂ : ∀ k, 0 < ν₂ k)
    (hanti₁ : Antitone ν₁) (hanti₂ : Antitone ν₂)
    (heq₁ : C = L₁ᵀ * Matrix.fromBlocks (Matrix.diagonal ν₁) 0 0 (Matrix.diagonal ν₁) * L₁)
    (heq₂ : C = L₂ᵀ * Matrix.fromBlocks (Matrix.diagonal ν₂) 0 0 (Matrix.diagonal ν₂) * L₂) :
    ν₁ = ν₂ := by
  have hinv_mem : ∀ {L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
      (hL : L ∈ Matrix.symplecticGroup (Fin n) ℝ),
      L⁻¹ * revPermBlock n ∈ Matrix.symplecticGroup (Fin n) ℝ := fun {L} hL ↦ by
    have hLinv : L⁻¹ ∈ Matrix.symplecticGroup (Fin n) ℝ := by
      rw [show L⁻¹ = ((⟨L, hL⟩ : Matrix.symplecticGroup (Fin n) ℝ)⁻¹ :
        Matrix.symplecticGroup (Fin n) ℝ).1 from (SymplecticGroup.coe_inv' ⟨L, hL⟩).symm]
      exact ((⟨L, hL⟩ : Matrix.symplecticGroup (Fin n) ℝ)⁻¹).2
    exact Submonoid.mul_mem _ hLinv (revPermBlock_mem_symplecticGroup n)
  have hred : ∀ {L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} {ν : Fin n → ℝ}
      (hL : L ∈ Matrix.symplecticGroup (Fin n) ℝ)
      (_ : C = Lᵀ * Matrix.fromBlocks (Matrix.diagonal ν) 0 0 (Matrix.diagonal ν) * L),
      (L⁻¹ * revPermBlock n)ᵀ * C * (L⁻¹ * revPermBlock n) =
        Matrix.williamsonDiag (ν ∘ Fin.rev) := fun {L ν} hL heq ↦ by
    have hLL : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L (SymplecticGroup.symplectic_det hL)
    have hmid : (L⁻¹)ᵀ * C * L⁻¹ = Matrix.williamsonDiag ν := by
      rw [heq, ← Matrix.williamsonDiag_def]
      calc (L⁻¹)ᵀ * (Lᵀ * Matrix.williamsonDiag ν * L) * L⁻¹
          = (L * L⁻¹)ᵀ * Matrix.williamsonDiag ν * (L * L⁻¹) := by
              simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Matrix.williamsonDiag ν := by rw [hLL]; simp
    calc (L⁻¹ * revPermBlock n)ᵀ * C * (L⁻¹ * revPermBlock n)
        = (revPermBlock n)ᵀ * ((L⁻¹)ᵀ * C * L⁻¹) * revPermBlock n := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Matrix.williamsonDiag (ν ∘ Fin.rev) := by
            rw [hmid, revPermBlock_conj_williamsonDiag]
  have hrev_eq : ν₁ ∘ Fin.rev = ν₂ ∘ Fin.rev :=
    Matrix.williamsonDiag_unique (hinv_mem hL₁) (hinv_mem hL₂)
      (fun k ↦ hν₁ k.rev) (fun k ↦ hν₂ k.rev)
      (fun i j hij ↦ hanti₁ (Fin.rev_le_rev.mpr hij))
      (fun i j hij ↦ hanti₂ (Fin.rev_le_rev.mpr hij))
      (hred hL₁ heq₁) (hred hL₂ heq₂)
  ext k
  simpa using congrFun hrev_eq k.rev

/-! ### 3. Elementary metaplectic unitaries on `BosonFockSpace n` -/

private def IsMetaplecticFor (U : BosonFockSpace n ≃ₗᵢ[ℂ] BosonFockSpace n)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) : Prop :=
  ∀ (u : Fin n → ℂ) (ψ : BosonFockSpace n),
    U (weylUnitary u (U.symm ψ)) = weylUnitary (symplecticAction M u) ψ

private theorem IsMetaplecticFor.trans
    {U₁ U₂ : BosonFockSpace n ≃ₗᵢ[ℂ] BosonFockSpace n}
    {M₁ M₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (h₁ : IsMetaplecticFor U₁ M₁) (h₂ : IsMetaplecticFor U₂ M₂) :
    IsMetaplecticFor (U₁.trans U₂) (M₂ * M₁) := by
  intro u ψ
  change U₂ (U₁ (weylUnitary u (U₁.symm (U₂.symm ψ)))) = _
  rw [h₁, h₂, ← symplecticAction_mul]

private theorem IsMetaplecticFor.symm
    {U : BosonFockSpace n ≃ₗᵢ[ℂ] BosonFockSpace n}
    {M Minv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (h : IsMetaplecticFor U M) (hinv : M * Minv = 1) :
    IsMetaplecticFor U.symm Minv := by
  intro u ψ
  apply U.injective
  have h1 := h (symplecticAction Minv u) (U ψ)
  rw [U.symm_apply_apply, ← symplecticAction_mul, hinv, symplecticAction_one] at h1
  rw [U.apply_symm_apply, LinearIsometryEquiv.symm_symm]
  exact h1.symm

private theorem measurePreserving_shiftReal (u : Fin n → ℂ) :
    MeasurePreserving (fun ξ : Fin n → ℝ ↦ fun k ↦ ξ k - Real.sqrt 2 * (u k).re)
      (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ))
      (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) :=
  MeasureTheory.measurePreserving_pi (fun _ : Fin n ↦ (volume : Measure ℝ))
    (fun _ : Fin n ↦ (volume : Measure ℝ)) (f := fun k r ↦ r - Real.sqrt 2 * (u k).re)
    fun k ↦ MeasureTheory.measurePreserving_sub_right volume (Real.sqrt 2 * (u k).re)

/-! #### 3.1 Lower-triangular quadratic chirp unitary `lowerShearUnitary` -/

private def lowerShearOp (Q : Matrix (Fin n) (Fin n) ℝ) (ψ : (Fin n → ℝ) → ℂ)
    (ξ : Fin n → ℝ) : ℂ :=
  Complex.exp (Complex.I * ((dotProduct ξ (Q.mulVec ξ) / 2 : ℝ) : ℂ)) * ψ ξ

private theorem lowerShearOp_neg_comp (Q : Matrix (Fin n) (Fin n) ℝ) (ψ : (Fin n → ℝ) → ℂ)
    (ξ : Fin n → ℝ) :
    lowerShearOp (-Q) (lowerShearOp Q ψ) ξ = ψ ξ := by
  simp only [lowerShearOp, neg_mulVec, dotProduct_neg, ← mul_assoc, ← Complex.exp_add]
  have h0 : Complex.I * ((-dotProduct ξ (Q.mulVec ξ) / 2 : ℝ) : ℂ) +
      Complex.I * ((dotProduct ξ (Q.mulVec ξ) / 2 : ℝ) : ℂ) = 0 := by push_cast; ring
  rw [h0, Complex.exp_zero, one_mul]

private theorem memLp_lowerShearOp (Q : Matrix (Fin n) (Fin n) ℝ) (ψ : BosonFockSpace n) :
    MemLp (lowerShearOp Q ψ) 2 (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) := by
  have hcont : Continuous (fun ξ : Fin n → ℝ ↦
      Complex.exp (Complex.I * ((dotProduct ξ (Q.mulVec ξ) / 2 : ℝ) : ℂ))) := by
    simp_rw [dotProduct, mulVec, dotProduct]; fun_prop
  refine (Lp.memLp ψ).mono (hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable ψ))
    (.of_forall fun ξ ↦ ?_)
  rw [lowerShearOp, norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, one_mul]

private def lowerShearLinearIsometry (Q : Matrix (Fin n) (Fin n) ℝ) :
    BosonFockSpace n →ₗᵢ[ℂ] BosonFockSpace n where
  toFun ψ := (memLp_lowerShearOp Q ψ).toLp (lowerShearOp Q ψ)
  map_add' ψ₁ ψ₂ := by
    rw [Lp.ext_iff]
    filter_upwards [(memLp_lowerShearOp Q (ψ₁ + ψ₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_lowerShearOp Q ψ₁).toLp (lowerShearOp Q ψ₁))
        ((memLp_lowerShearOp Q ψ₂).toLp (lowerShearOp Q ψ₂)),
      (memLp_lowerShearOp Q ψ₁).coeFn_toLp, (memLp_lowerShearOp Q ψ₂).coeFn_toLp,
      Lp.coeFn_add ψ₁ ψ₂] with ξ h12 hadd h1 h2 hψ
    rw [h12, hadd, Pi.add_apply, h1, h2]
    simp only [lowerShearOp] at hψ ⊢
    rw [hψ, Pi.add_apply, mul_add]
  map_smul' c ψ := by
    rw [Lp.ext_iff]
    filter_upwards [(memLp_lowerShearOp Q (c • ψ)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_lowerShearOp Q ψ).toLp (lowerShearOp Q ψ)),
      (memLp_lowerShearOp Q ψ).coeFn_toLp, Lp.coeFn_smul c ψ] with ξ hcs hsmul h1 hψ
    rw [RingHom.id_apply, hcs, hsmul, Pi.smul_apply, h1, smul_eq_mul]
    simp only [lowerShearOp] at hψ ⊢
    rw [hψ, Pi.smul_apply, smul_eq_mul]; ring
  norm_map' ψ := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (memLp_lowerShearOp Q ψ).coeFn_toLp]
    congr 1
    refine eLpNorm_congr_norm_ae (memLp_lowerShearOp Q ψ).aestronglyMeasurable
      (Lp.aestronglyMeasurable ψ) (.of_forall fun ξ ↦ ?_)
    rw [lowerShearOp, norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The lower-triangular quadratic-phase multiplication unitary
$(V_Q\psi)(\xi) = \exp\left(\frac{i}{2}\xi^T Q \xi\right)\psi(\xi)$ on `BosonFockSpace n` for a
real symmetric $n \times n$ matrix $Q$. -/
def lowerShearUnitary (Q : Matrix (Fin n) (Fin n) ℝ) (_hQ : Q.IsSymm) :
    BosonFockSpace n ≃ₗᵢ[ℂ] BosonFockSpace n :=
  LinearIsometryEquiv.ofLinearIsometry (lowerShearLinearIsometry Q)
    (lowerShearLinearIsometry (-Q)).toLinearMap
    (LinearMap.ext fun ψ ↦ by
      rw [Lp.ext_iff]
      filter_upwards [(memLp_lowerShearOp Q (lowerShearLinearIsometry (-Q) ψ)).coeFn_toLp,
        (memLp_lowerShearOp (-Q) ψ).coeFn_toLp] with ξ h1 h2
      change ⇑((memLp_lowerShearOp Q (lowerShearLinearIsometry (-Q) ψ)).toLp _) ξ = ⇑ψ ξ
      rw [h1]
      dsimp only [lowerShearLinearIsometry, LinearIsometry.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk] at h2 ⊢
      rw [lowerShearOp, h2, ← lowerShearOp]
      simpa using lowerShearOp_neg_comp (-Q) ψ ξ)
    (LinearMap.ext fun ψ ↦ by
      rw [Lp.ext_iff]
      filter_upwards [(memLp_lowerShearOp (-Q) (lowerShearLinearIsometry Q ψ)).coeFn_toLp,
        (memLp_lowerShearOp Q ψ).coeFn_toLp] with ξ h1 h2
      change ⇑((memLp_lowerShearOp (-Q) (lowerShearLinearIsometry Q ψ)).toLp _) ξ = ⇑ψ ξ
      rw [h1]
      dsimp only [lowerShearLinearIsometry, LinearIsometry.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk] at h2 ⊢
      rw [lowerShearOp, h2, ← lowerShearOp]
      exact lowerShearOp_neg_comp Q ψ ξ)

theorem coeFn_lowerShearUnitary (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.IsSymm)
    (ψ : BosonFockSpace n) :
    ⇑(lowerShearUnitary Q hQ ψ) =ᵐ[Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)]
      fun ξ ↦ Complex.exp (Complex.I * ((dotProduct ξ (Q.mulVec ξ) / 2 : ℝ) : ℂ)) * ψ ξ :=
  (memLp_lowerShearOp Q ψ).coeFn_toLp

@[simp]
theorem lowerShearUnitary_symm (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.IsSymm) :
    (lowerShearUnitary Q hQ).symm = lowerShearUnitary (-Q) hQ.neg := by
  ext ψ; rfl

theorem lowerShear_mem_symplecticGroup {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) :
    Matrix.fromBlocks 1 0 Q 1 ∈ Matrix.symplecticGroup (Fin n) ℝ := by
  rw [Matrix.mem_symplecticGroup_iff_transpose_mul_symplecticJ_mul]
  simp [Matrix.symplecticJ_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hQ.eq]

/-- Conjugation of `weylUnitary u` by `lowerShearUnitary Q hQ` implements the symplectic action of
$\begin{pmatrix} I & 0 \\ Q & I \end{pmatrix}$. -/
theorem lowerShearUnitary_conj_weylUnitary (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.IsSymm)
    (u : Fin n → ℂ) (ψ : BosonFockSpace n) :
    lowerShearUnitary Q hQ (weylUnitary u ((lowerShearUnitary Q hQ).symm ψ)) =
      weylUnitary (symplecticAction (Matrix.fromBlocks 1 0 Q 1) u) ψ := by
  rw [lowerShearUnitary_symm, Lp.ext_iff]
  have hT := (measurePreserving_shiftReal u).quasiMeasurePreserving.tendsto_ae.eventually
    (coeFn_lowerShearUnitary (-Q) hQ.neg ψ)
  filter_upwards [coeFn_lowerShearUnitary Q hQ (weylUnitary u (lowerShearUnitary (-Q) hQ.neg ψ)),
    coeFn_weylUnitary u (lowerShearUnitary (-Q) hQ.neg ψ),
    coeFn_weylUnitary (symplecticAction (Matrix.fromBlocks 1 0 Q 1) u) ψ, hT]
    with ξ h1 h2 h3 h4
  rw [h1, h2, h3, weylOp_def, weylOp_def, h4]
  let x : Fin n → ℝ := fun k ↦ (u k).re
  let y : Fin n → ℝ := fun k ↦ (u k).im
  have hu_re (k : Fin n) : (symplecticAction (Matrix.fromBlocks 1 0 Q 1) u k).re = x k := by
    have := congrArg (fun f : Fin n → ℂ ↦ (f k).re)
      (symplecticAction_fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 Q 1 x y)
    simpa [ofRealPhase_def, toRealPhase_def, x, y] using this
  have hu_im (k : Fin n) :
      (symplecticAction (Matrix.fromBlocks 1 0 Q 1) u k).im = Q.mulVec x k + y k := by
    have := congrArg (fun f : Fin n → ℂ ↦ (f k).im)
      (symplecticAction_fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 Q 1 x y)
    simpa [ofRealPhase_def, toRealPhase_def, x, y] using this
  simp_rw [hu_re, hu_im]
  have harg : (fun k ↦ ξ k - Real.sqrt 2 * (u k).re) = ξ - Real.sqrt 2 • x := by ext k; simp [x]
  rw [harg]
  have hQ_symm : dotProduct ξ (Q.mulVec x) = dotProduct (Q.mulVec x) ξ := by
    rw [dotProduct_transpose_mulVec, hQ.eq, dotProduct_comm (Q.mulVec ξ) x,
      dotProduct_transpose_mulVec, hQ.eq]
  have hQ_symm' : dotProduct x (Q.mulVec ξ) = dotProduct (Q.mulVec x) ξ := by
    rw [dotProduct_transpose_mulVec, hQ.eq]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hquad :
      dotProduct ξ (Q.mulVec ξ) / 2 +
          (Real.sqrt 2 * ∑ k : Fin n, y k * ξ k - ∑ k : Fin n, x k * y k) +
          dotProduct (ξ - Real.sqrt 2 • x) ((-Q).mulVec (ξ - Real.sqrt 2 • x)) / 2 =
        Real.sqrt 2 * ∑ k : Fin n, (Q.mulVec x k + y k) * ξ k -
          ∑ k : Fin n, x k * (Q.mulVec x k + y k) := by
    have h1' : dotProduct (ξ - Real.sqrt 2 • x) ((-Q).mulVec (ξ - Real.sqrt 2 • x)) =
        -(dotProduct ξ (Q.mulVec ξ) - 2 * Real.sqrt 2 * dotProduct (Q.mulVec x) ξ +
          2 * dotProduct x (Q.mulVec x)) := by
      simp only [neg_mulVec, mulVec_sub, mulVec_smul, sub_dotProduct, smul_dotProduct,
        dotProduct_neg, dotProduct_sub, dotProduct_smul, smul_eq_mul, hQ_symm, hQ_symm']
      linear_combination -(hsq * dotProduct x (Q.mulVec x))
    rw [h1']
    have h2' : (∑ k : Fin n, (Q.mulVec x k + y k) * ξ k) =
        dotProduct (Q.mulVec x) ξ + ∑ k : Fin n, y k * ξ k := by
      simp [dotProduct, add_mul, Finset.sum_add_distrib]
    have h3' : (∑ k : Fin n, x k * (Q.mulVec x k + y k)) =
        dotProduct x (Q.mulVec x) + ∑ k : Fin n, x k * y k := by
      simp [dotProduct, mul_add, Finset.sum_add_distrib]
    rw [h2', h3']; ring
  simp only [← mul_assoc, ← Complex.exp_add]
  congr 2
  have hcast := congrArg (fun r : ℝ ↦ Complex.I * (r : ℂ)) hquad
  simpa [mul_add, add_assoc, x, y] using hcast

/-! #### 3.2 Block-diagonal GL$(n, \mathbb{R})$ dilation unitary `diagScaleUnitary` -/

private def diagScaleOp (G : Matrix (Fin n) (Fin n) ℝ) (ψ : (Fin n → ℝ) → ℂ)
    (ξ : Fin n → ℝ) : ℂ :=
  (((Real.sqrt |G.det|)⁻¹ : ℝ) : ℂ) * ψ (G⁻¹.mulVec ξ)

private theorem isUnit_det_inv {G : Matrix (Fin n) (Fin n) ℝ} (hG : IsUnit G.det) :
    IsUnit (G⁻¹).det := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  exact hG.inv

private theorem det_inv_eq {G : Matrix (Fin n) (Fin n) ℝ} : (G⁻¹).det = (G.det)⁻¹ := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']

private theorem quasiMeasurePreserving_mulVec {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M.det) :
    QuasiMeasurePreserving M.mulVec
      (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ))
      (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) := by
  change QuasiMeasurePreserving (Matrix.toLin' M) volume volume
  refine ⟨(Matrix.toLin' M).continuous_on_pi.measurable.aemeasurable, ?_⟩
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hM.ne_zero]
  exact Measure.smul_absolutelyContinuous

private theorem eLpNorm_diagScaleOp {G : Matrix (Fin n) (Fin n) ℝ} (hG : IsUnit G.det)
    (ψ : BosonFockSpace n) :
    eLpNorm (diagScaleOp G ψ) 2 (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) =
      eLpNorm ψ 2 (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) := by
  let fn : (Fin n → ℝ) → ℂ := ⇑ψ
  have hψ_meas : AEStronglyMeasurable fn (volume : Measure (Fin n → ℝ)) :=
    Lp.aestronglyMeasurable ψ
  change eLpNorm ((((Real.sqrt |G.det|)⁻¹ : ℝ) : ℂ) • fun ξ : Fin n → ℝ ↦ fn (Matrix.toLin' G⁻¹ ξ))
    2 (volume : Measure (Fin n → ℝ)) = eLpNorm fn 2 (volume : Measure (Fin n → ℝ))
  have hGinv_ne : (G⁻¹).det ≠ 0 := (isUnit_det_inv hG).ne_zero
  have hqmp : QuasiMeasurePreserving (Matrix.toLin' G⁻¹) volume volume :=
    quasiMeasurePreserving_mulVec (isUnit_det_inv hG)
  have hcomp_meas : AEStronglyMeasurable (fun ξ : Fin n → ℝ ↦ fn (Matrix.toLin' G⁻¹ ξ)) volume :=
    hψ_meas.comp_quasiMeasurePreserving hqmp
  rw [eLpNorm_const_smul,
    eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hcomp_meas,
    eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hψ_meas,
    eLpNorm', eLpNorm']
  simp only [ENNReal.toReal_ofNat]
  have hlint : ∫⁻ ξ : Fin n → ℝ, ‖fn (Matrix.toLin' G⁻¹ ξ)‖ₑ ^ (2 : ℝ) ∂volume =
      ENNReal.ofReal |G.det| * ∫⁻ η : Fin n → ℝ, ‖fn η‖ₑ ^ (2 : ℝ) ∂volume := by
    have hmap : ∫⁻ η : Fin n → ℝ, ‖fn η‖ₑ ^ (2 : ℝ) ∂(Measure.map (Matrix.toLin' G⁻¹) volume) =
        ∫⁻ ξ : Fin n → ℝ, ‖fn (Matrix.toLin' G⁻¹ ξ)‖ₑ ^ (2 : ℝ) ∂volume := by
      refine lintegral_map' ?_ (Matrix.toLin' G⁻¹).continuous_on_pi.measurable.aemeasurable
      exact (hψ_meas.eNorm.pow_const (2 : ℝ)).mono_ac hqmp.absolutelyContinuous
    rw [← hmap, Real.map_matrix_volume_pi_eq_smul_volume_pi hGinv_ne, lintegral_smul_measure,
      smul_eq_mul, det_inv_eq, inv_inv]
  have habs_pos : 0 < |G.det| := abs_pos.mpr hG.ne_zero
  have hsqrt_pos : 0 < Real.sqrt |G.det| := Real.sqrt_pos.mpr habs_pos
  have hen : ‖(((Real.sqrt |G.det|)⁻¹ : ℝ) : ℂ)‖ₑ = ENNReal.ofReal ((Real.sqrt |G.det|)⁻¹) := by
    rw [← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)]
  rw [hlint, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← mul_assoc, hen,
    ENNReal.ofReal_rpow_of_nonneg habs_pos.le (by positivity),
    ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (inv_nonneg.mpr hsqrt_pos.le),
    inv_mul_cancel₀ hsqrt_pos.ne', ENNReal.ofReal_one, one_mul]

private theorem memLp_diagScaleOp {G : Matrix (Fin n) (Fin n) ℝ} (hG : IsUnit G.det)
    (ψ : BosonFockSpace n) :
    MemLp (diagScaleOp G ψ) 2 (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) := by
  rw [memLp_iff, eLpNorm_diagScaleOp hG ψ]
  exact (Lp.memLp ψ).eLpNorm_lt_top

private def diagScaleLinearIsometry (G : Matrix (Fin n) (Fin n) ℝ) (hG : IsUnit G.det) :
    BosonFockSpace n →ₗᵢ[ℂ] BosonFockSpace n where
  toFun ψ := (memLp_diagScaleOp hG ψ).toLp (diagScaleOp G ψ)
  map_add' ψ₁ ψ₂ := by
    rw [Lp.ext_iff]
    have hT := (quasiMeasurePreserving_mulVec (isUnit_det_inv hG)).tendsto_ae.eventually
      (Lp.coeFn_add ψ₁ ψ₂)
    filter_upwards [(memLp_diagScaleOp hG (ψ₁ + ψ₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_diagScaleOp hG ψ₁).toLp (diagScaleOp G ψ₁))
        ((memLp_diagScaleOp hG ψ₂).toLp (diagScaleOp G ψ₂)),
      (memLp_diagScaleOp hG ψ₁).coeFn_toLp, (memLp_diagScaleOp hG ψ₂).coeFn_toLp, hT]
      with ξ h12 hadd h1 h2 hψ
    rw [h12, hadd, Pi.add_apply, h1, h2]
    simp only [diagScaleOp] at hψ ⊢
    rw [hψ, Pi.add_apply, mul_add]
  map_smul' c ψ := by
    rw [Lp.ext_iff]
    have hT := (quasiMeasurePreserving_mulVec (isUnit_det_inv hG)).tendsto_ae.eventually
      (Lp.coeFn_smul c ψ)
    filter_upwards [(memLp_diagScaleOp hG (c • ψ)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_diagScaleOp hG ψ).toLp (diagScaleOp G ψ)),
      (memLp_diagScaleOp hG ψ).coeFn_toLp, hT] with ξ hcs hsmul h1 hψ
    rw [RingHom.id_apply, hcs, hsmul, Pi.smul_apply, h1, smul_eq_mul]
    simp only [diagScaleOp] at hψ ⊢
    rw [hψ, Pi.smul_apply, smul_eq_mul]; ring
  norm_map' ψ := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (memLp_diagScaleOp hG ψ).coeFn_toLp,
      eLpNorm_diagScaleOp hG ψ]

private theorem diagScaleLinearIsometry_inv_comp {G : Matrix (Fin n) (Fin n) ℝ} (hG : IsUnit G.det)
    (ψ : BosonFockSpace n) :
    diagScaleLinearIsometry G⁻¹ (isUnit_det_inv hG) (diagScaleLinearIsometry G hG ψ) = ψ := by
  have hGinv_det : IsUnit (G⁻¹).det := isUnit_det_inv hG
  have hGinv2 : (G⁻¹)⁻¹ = G := Matrix.nonsing_inv_nonsing_inv G hG
  have hGinv2_det : IsUnit ((G⁻¹)⁻¹).det := by rwa [hGinv2]
  rw [Lp.ext_iff]
  have hT := (quasiMeasurePreserving_mulVec hGinv2_det).tendsto_ae.eventually
    (memLp_diagScaleOp hG ψ).coeFn_toLp
  filter_upwards [(memLp_diagScaleOp hGinv_det (diagScaleLinearIsometry G hG ψ)).coeFn_toLp, hT]
    with ξ h1 h2
  change ⇑((memLp_diagScaleOp hGinv_det (diagScaleLinearIsometry G hG ψ)).toLp _) ξ = ⇑ψ ξ
  rw [h1]
  dsimp only [diagScaleLinearIsometry, LinearIsometry.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk] at h2 ⊢
  rw [diagScaleOp, h2, diagScaleOp, hGinv2, mulVec_mulVec, Matrix.nonsing_inv_mul G hG,
    one_mulVec, ← mul_assoc]
  have habs : 0 < |G.det| := abs_pos.mpr hG.ne_zero
  have hc : (((Real.sqrt |(G⁻¹).det|)⁻¹ : ℝ) : ℂ) * (((Real.sqrt |G.det|)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← mul_inv, ← Real.sqrt_mul (abs_nonneg _), det_inv_eq,
      abs_inv, inv_mul_cancel₀ habs.ne', Real.sqrt_one, inv_one, Complex.ofReal_one]
  rw [hc, one_mul]

/-- The $L^2$-normalized linear dilation unitary
$(S_G\psi)(\xi) = |\det G|^{-1/2} \psi(G^{-1}\xi)$ on `BosonFockSpace n` for an invertible real
$n \times n$ matrix $G$. -/
def diagScaleUnitary (G : Matrix (Fin n) (Fin n) ℝ) (hG : IsUnit G.det) :
    BosonFockSpace n ≃ₗᵢ[ℂ] BosonFockSpace n :=
  LinearIsometryEquiv.ofLinearIsometry (diagScaleLinearIsometry G hG)
    (diagScaleLinearIsometry G⁻¹ (isUnit_det_inv hG)).toLinearMap
    (LinearMap.ext fun ψ ↦ by
      have h := diagScaleLinearIsometry_inv_comp (isUnit_det_inv hG) ψ
      have h2 : (G⁻¹)⁻¹ = G := Matrix.nonsing_inv_nonsing_inv G hG
      convert h using 1
      rw [Lp.ext_iff]
      let φ := diagScaleLinearIsometry G⁻¹ (isUnit_det_inv hG) ψ
      filter_upwards [(memLp_diagScaleOp hG φ).coeFn_toLp,
        (memLp_diagScaleOp (isUnit_det_inv (isUnit_det_inv hG)) φ).coeFn_toLp] with ξ hL hR
      change ⇑((memLp_diagScaleOp hG φ).toLp _) ξ =
        ⇑((memLp_diagScaleOp (isUnit_det_inv (isUnit_det_inv hG)) φ).toLp _) ξ
      rw [hL, hR, diagScaleOp, diagScaleOp, h2])
    (LinearMap.ext (diagScaleLinearIsometry_inv_comp hG))

theorem coeFn_diagScaleUnitary (G : Matrix (Fin n) (Fin n) ℝ) (hG : IsUnit G.det)
    (ψ : BosonFockSpace n) :
    ⇑(diagScaleUnitary G hG ψ) =ᵐ[Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)]
      fun ξ ↦ (((Real.sqrt |G.det|)⁻¹ : ℝ) : ℂ) * ψ (G⁻¹.mulVec ξ) :=
  (memLp_diagScaleOp hG ψ).coeFn_toLp

theorem coeFn_diagScaleUnitary_symm (G : Matrix (Fin n) (Fin n) ℝ) (hG : IsUnit G.det)
    (ψ : BosonFockSpace n) :
    ⇑((diagScaleUnitary G hG).symm ψ) =ᵐ[Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)]
      fun ξ ↦ ((Real.sqrt |G.det| : ℝ) : ℂ) * ψ (G.mulVec ξ) := by
  have hGinv : IsUnit (G⁻¹).det := isUnit_det_inv hG
  filter_upwards [(memLp_diagScaleOp hGinv ψ).coeFn_toLp] with ξ hξ
  change ⇑((memLp_diagScaleOp hGinv ψ).toLp _) ξ = _
  rw [hξ, diagScaleOp, Matrix.nonsing_inv_nonsing_inv G hG, det_inv_eq, abs_inv,
    Real.sqrt_inv, inv_inv]

theorem diagScale_mem_symplecticGroup {G : Matrix (Fin n) (Fin n) ℝ} (hG : IsUnit G.det) :
    Matrix.fromBlocks G 0 0 (Gᵀ)⁻¹ ∈ Matrix.symplecticGroup (Fin n) ℝ := by
  rw [Matrix.mem_symplecticGroup_iff_transpose_mul_symplecticJ_mul]
  have hGt : IsUnit Gᵀ.det := by rwa [Matrix.det_transpose]
  have ht : ((Gᵀ)⁻¹)ᵀ = G⁻¹ := by rw [← Matrix.transpose_nonsing_inv, transpose_transpose]
  simp [Matrix.symplecticJ_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, ht,
    Matrix.mul_nonsing_inv Gᵀ hGt, Matrix.nonsing_inv_mul G hG]

/-- Conjugation of `weylUnitary u` by `diagScaleUnitary G hG` implements the symplectic action of
$\begin{pmatrix} G & 0 \\ 0 & (G^T)^{-1} \end{pmatrix}$. -/
theorem diagScaleUnitary_conj_weylUnitary (G : Matrix (Fin n) (Fin n) ℝ) (hG : IsUnit G.det)
    (u : Fin n → ℂ) (ψ : BosonFockSpace n) :
    diagScaleUnitary G hG (weylUnitary u ((diagScaleUnitary G hG).symm ψ)) =
      weylUnitary (symplecticAction (Matrix.fromBlocks G 0 0 (Gᵀ)⁻¹) u) ψ := by
  have hGinv : IsUnit (G⁻¹).det := isUnit_det_inv hG
  rw [Lp.ext_iff]
  have hT1 := (quasiMeasurePreserving_mulVec hGinv).tendsto_ae.eventually
    (coeFn_weylUnitary u ((diagScaleUnitary G hG).symm ψ))
  have hT2 := (quasiMeasurePreserving_mulVec hGinv).tendsto_ae.eventually
    ((measurePreserving_shiftReal u).quasiMeasurePreserving.tendsto_ae.eventually
      (coeFn_diagScaleUnitary_symm G hG ψ))
  filter_upwards [coeFn_diagScaleUnitary G hG (weylUnitary u ((diagScaleUnitary G hG).symm ψ)),
    coeFn_weylUnitary (symplecticAction (Matrix.fromBlocks G 0 0 (Gᵀ)⁻¹) u) ψ, hT1, hT2]
    with ξ h1 h2 h3 h4
  rw [h1, h3, weylOp_def, h4, h2, weylOp_def]
  let x : Fin n → ℝ := fun k ↦ (u k).re
  let y : Fin n → ℝ := fun k ↦ (u k).im
  have hu_re (k : Fin n) :
      (symplecticAction (Matrix.fromBlocks G 0 0 (Gᵀ)⁻¹) u k).re = G.mulVec x k := by
    have := congrArg (fun f : Fin n → ℂ ↦ (f k).re)
      (symplecticAction_fromBlocks G 0 0 (Gᵀ)⁻¹ x y)
    simpa [ofRealPhase_def, toRealPhase_def, x, y] using this
  have hu_im (k : Fin n) :
      (symplecticAction (Matrix.fromBlocks G 0 0 (Gᵀ)⁻¹) u k).im = (Gᵀ)⁻¹.mulVec y k := by
    have := congrArg (fun f : Fin n → ℂ ↦ (f k).im)
      (symplecticAction_fromBlocks G 0 0 (Gᵀ)⁻¹ x y)
    simpa [ofRealPhase_def, toRealPhase_def, x, y] using this
  simp_rw [hu_re, hu_im]
  have harg : G.mulVec (fun k ↦ G⁻¹.mulVec ξ k - Real.sqrt 2 * (u k).re) =
      fun k ↦ ξ k - Real.sqrt 2 * G.mulVec x k := by
    have hsub : (fun k ↦ G⁻¹.mulVec ξ k - Real.sqrt 2 * (u k).re) =
        G⁻¹.mulVec ξ - Real.sqrt 2 • x := by ext k; simp [x]
    rw [hsub, mulVec_sub, mulVec_mulVec, Matrix.mul_nonsing_inv G hG, one_mulVec, mulVec_smul]
    ext k; simp
  rw [harg]
  have hsqrt_ne : ((Real.sqrt |G.det| : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (abs_pos.mpr hG.ne_zero)).ne'
  have hyξ : (∑ k : Fin n, (u k).im * G⁻¹.mulVec ξ k) =
      ∑ k : Fin n, (Gᵀ)⁻¹.mulVec y k * ξ k := by
    change dotProduct y (G⁻¹.mulVec ξ) = dotProduct ((Gᵀ)⁻¹.mulVec y) ξ
    rw [dotProduct_transpose_mulVec, Matrix.transpose_nonsing_inv]
  have hxy : (∑ k : Fin n, (u k).re * (u k).im) =
      ∑ k : Fin n, G.mulVec x k * (Gᵀ)⁻¹.mulVec y k := by
    change dotProduct x y = dotProduct (G.mulVec x) ((Gᵀ)⁻¹.mulVec y)
    rw [dotProduct_transpose_mulVec (Gᵀ)⁻¹, ← Matrix.transpose_nonsing_inv, transpose_transpose,
      mulVec_mulVec, Matrix.nonsing_inv_mul G hG, one_mulVec]
  rw [hyξ, hxy]
  calc (((Real.sqrt |G.det|)⁻¹ : ℝ) : ℂ) *
        (Complex.exp (Complex.I * ((Real.sqrt 2 * ∑ k, (Gᵀ)⁻¹.mulVec y k * ξ k -
            ∑ k, G.mulVec x k * (Gᵀ)⁻¹.mulVec y k : ℝ) : ℂ)) *
          (((Real.sqrt |G.det| : ℝ) : ℂ) * ψ (fun k ↦ ξ k - Real.sqrt 2 * G.mulVec x k)))
      = ((((Real.sqrt |G.det|)⁻¹ : ℝ) : ℂ) * ((Real.sqrt |G.det| : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((Real.sqrt 2 * ∑ k, (Gᵀ)⁻¹.mulVec y k * ξ k -
              ∑ k, G.mulVec x k * (Gᵀ)⁻¹.mulVec y k : ℝ) : ℂ)) *
            ψ (fun k ↦ ξ k - Real.sqrt 2 * G.mulVec x k)) := by ring
    _ = _ := by rw [Complex.ofReal_inv, inv_mul_cancel₀ hsqrt_ne, one_mul]

/-! #### 3.3 Multidimensional angular Fourier unitary `fourierUnitary` -/

private def bosonToEuclideanL2 (n : ℕ) :
    BosonFockSpace n ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  LinearIsometryEquiv.ofLinearIsometry
    (MeasureTheory.Lp.compMeasurePreservingₗᵢ ℂ (@WithLp.ofLp 2 (Fin n → ℝ))
      (PiLp.volume_preserving_ofLp (Fin n)))
    (MeasureTheory.Lp.compMeasurePreservingₗᵢ ℂ (@WithLp.toLp 2 (Fin n → ℝ))
      (PiLp.volume_preserving_toLp (Fin n))).toLinearMap
    (LinearMap.ext fun g ↦ by
      change MeasureTheory.Lp.compMeasurePreserving (@WithLp.ofLp 2 (Fin n → ℝ))
        (PiLp.volume_preserving_ofLp (Fin n))
          (MeasureTheory.Lp.compMeasurePreserving (@WithLp.toLp 2 (Fin n → ℝ))
            (PiLp.volume_preserving_toLp (Fin n)) g) = g
      rw [← MeasureTheory.Lp.compMeasurePreserving_comp_apply]
      exact MeasureTheory.Lp.compMeasurePreserving_id_apply g)
    (LinearMap.ext fun f ↦ by
      change MeasureTheory.Lp.compMeasurePreserving (@WithLp.toLp 2 (Fin n → ℝ))
        (PiLp.volume_preserving_toLp (Fin n))
          (MeasureTheory.Lp.compMeasurePreserving (@WithLp.ofLp 2 (Fin n → ℝ))
            (PiLp.volume_preserving_ofLp (Fin n)) f) = f
      rw [← MeasureTheory.Lp.compMeasurePreserving_comp_apply]
      exact MeasureTheory.Lp.compMeasurePreserving_id_apply f)

private theorem coeFn_euclidWeyl (v : Fin n → ℂ)
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    {fn : EuclideanSpace ℝ (Fin n) → ℂ} (hg : ⇑g =ᵐ[volume] fn) :
    ⇑(bosonToEuclideanL2 n (weylUnitary v ((bosonToEuclideanL2 n).symm g))) =ᵐ[volume]
      fun z : EuclideanSpace ℝ (Fin n) ↦
        Complex.exp (Complex.I *
          ((Real.sqrt 2 * ⟪WithLp.toLp 2 (fun k ↦ (v k).im), z⟫_ℝ -
            ⟪WithLp.toLp 2 (fun k ↦ (v k).re), WithLp.toLp 2 (fun k ↦ (v k).im)⟫_ℝ : ℝ) : ℂ)) *
          fn (z - Real.sqrt 2 • WithLp.toLp 2 (fun k ↦ (v k).re)) := by
  have hsymm : ⇑((bosonToEuclideanL2 n).symm g) =ᵐ[Measure.pi fun _ : Fin n ↦ volume]
      fun ξ : Fin n → ℝ ↦ fn (WithLp.toLp 2 ξ) := by
    filter_upwards [MeasureTheory.Lp.coeFn_compMeasurePreserving g
        (PiLp.volume_preserving_toLp (Fin n)),
      (PiLp.volume_preserving_toLp (Fin n)).quasiMeasurePreserving.tendsto_ae.eventually hg]
      with ξ h1 h2
    exact h1.trans h2
  have hweyl : ⇑(weylUnitary v ((bosonToEuclideanL2 n).symm g)) =ᵐ[volume]
      fun ξ : Fin n → ℝ ↦ weylOp v (fun η ↦ fn (WithLp.toLp 2 η)) ξ := by
    filter_upwards [coeFn_weylUnitary v ((bosonToEuclideanL2 n).symm g),
      (measurePreserving_shiftReal v).quasiMeasurePreserving.tendsto_ae.eventually hsymm]
      with ξ h1 h2
    rw [h1, weylOp_def, weylOp_def, h2]
  filter_upwards [MeasureTheory.Lp.coeFn_compMeasurePreserving
      (weylUnitary v ((bosonToEuclideanL2 n).symm g)) (PiLp.volume_preserving_ofLp (Fin n)),
    (PiLp.volume_preserving_ofLp (Fin n)).quasiMeasurePreserving.tendsto_ae.eventually hweyl]
    with z hz1 hz2
  change ⇑(MeasureTheory.Lp.compMeasurePreserving (@WithLp.ofLp 2 (Fin n → ℝ))
    (PiLp.volume_preserving_ofLp (Fin n)) (weylUnitary v ((bosonToEuclideanL2 n).symm g))) z = _
  rw [hz1, Function.comp_apply, hz2, weylOp_def]
  have hi1 : ⟪WithLp.toLp 2 (fun k ↦ (v k).im), z⟫_ℝ =
      ∑ k : Fin n, (v k).im * (WithLp.ofLp z) k := by
    simp [PiLp.inner_apply, mul_comm]
  have hi2 : ⟪WithLp.toLp 2 (fun k ↦ (v k).re), WithLp.toLp 2 (fun k ↦ (v k).im)⟫_ℝ =
      ∑ k : Fin n, (v k).re * (v k).im := by
    simp [PiLp.inner_apply, mul_comm]
  have hsub : WithLp.toLp 2 (fun k ↦ (WithLp.ofLp z) k - Real.sqrt 2 * (v k).re) =
      z - Real.sqrt 2 • WithLp.toLp 2 (fun k ↦ (v k).re) := by
    ext k; rfl
  rw [hi1, hi2, hsub]

/-- The $n$-mode unitary angular Fourier transform on `BosonFockSpace n`, obtained by transferring
`MeasureTheory.angularFourierLIE` from `EuclideanSpace ℝ (Fin n)` via `WithLp 2`. -/
def fourierUnitary (n : ℕ) : BosonFockSpace n ≃ₗᵢ[ℂ] BosonFockSpace n :=
  (bosonToEuclideanL2 n).trans
    (MeasureTheory.angularFourierLIE.trans (bosonToEuclideanL2 n).symm)

/-- Conjugation of `weylUnitary u` by `fourierUnitary n` implements the symplectic action of
`Matrix.symplecticJ n`. -/
theorem fourierUnitary_conj_weylUnitary (u : Fin n → ℂ) (ψ : BosonFockSpace n) :
    fourierUnitary n (weylUnitary u ((fourierUnitary n).symm ψ)) =
      weylUnitary (symplecticAction (Matrix.symplecticJ n) u) ψ := by
  let E := EuclideanSpace ℝ (Fin n)
  let W_E (v : Fin n → ℂ) : Lp ℂ 2 (volume : Measure E) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure E) :=
    (bosonToEuclideanL2 n).symm.trans ((weylUnitary v).trans (bosonToEuclideanL2 n))
  suffices hinter : ∀ g : Lp ℂ 2 (volume : Measure E),
      Lp.bochnerPlancherelEquiv E ℂ (W_E u g) =
        W_E (symplecticAction (Matrix.symplecticJ n) u) (Lp.bochnerPlancherelEquiv E ℂ g) by
    have hF : MeasureTheory.angularFourierLIE (E := E) = Lp.bochnerPlancherelEquiv E ℂ :=
      MeasureTheory.angularFourierLIE_eq_bochnerPlancherelEquiv
    let f : BosonFockSpace n := (fourierUnitary n).symm ψ
    have hψ : ψ = fourierUnitary n f := ((fourierUnitary n).apply_symm_apply ψ).symm
    rw [show (fourierUnitary n).symm ψ = f from rfl, hψ]
    apply (bosonToEuclideanL2 n).injective
    simpa [fourierUnitary, W_E, hF] using hinter (bosonToEuclideanL2 n f)
  intro g
  refine DenseRange.induction_on
    (p := fun h ↦ Lp.bochnerPlancherelEquiv E ℂ (W_E u h) =
      W_E (symplecticAction (Matrix.symplecticJ n) u) (Lp.bochnerPlancherelEquiv E ℂ h))
    (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (μ := volume) (p := 2) ENNReal.ofNat_ne_top)
    g
    (isClosed_eq
      ((Lp.bochnerPlancherelEquiv E ℂ).continuous.comp (W_E u).continuous)
      ((W_E (symplecticAction (Matrix.symplecticJ n) u)).continuous.comp
        (Lp.bochnerPlancherelEquiv E ℂ).continuous))
    ?_
  intro φ
  change Lp.bochnerPlancherelEquiv E ℂ (W_E u (φ.toLp 2 volume)) =
    W_E (symplecticAction (Matrix.symplecticJ n) u)
      (Lp.bochnerPlancherelEquiv E ℂ (φ.toLp 2 volume))
  let xE : E := WithLp.toLp 2 (fun k ↦ (u k).re)
  let yE : E := WithLp.toLp 2 (fun k ↦ (u k).im)
  let wφ : E → ℂ := fun z ↦
    Complex.exp (Complex.I * ((Real.sqrt 2 * ⟪yE, z⟫_ℝ - ⟪xE, yE⟫_ℝ : ℝ) : ℂ)) *
      φ (z - Real.sqrt 2 • xE)
  have hwφ_cont : Continuous wφ := by dsimp only [wφ]; fun_prop
  have hwφ_norm (z : E) : ‖wφ z‖ = ‖φ (z - Real.sqrt 2 • xE)‖ := by
    dsimp only [wφ]; rw [norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hwφ_int : Integrable wφ volume :=
    (φ.integrable.comp_sub_right (Real.sqrt 2 • xE)).mono hwφ_cont.aestronglyMeasurable
      (.of_forall fun z ↦ by rw [hwφ_norm])
  have hwφ_lp : MemLp wφ 2 volume :=
    ((φ.memLp 2 volume).comp_measurePreserving
      (MeasureTheory.measurePreserving_sub_right volume (Real.sqrt 2 • xE))).mono
      hwφ_cont.aestronglyMeasurable (.of_forall fun z ↦ by rw [hwφ_norm]; rfl)
  have hWE_u : W_E u (φ.toLp 2 volume) = hwφ_lp.toLp wφ :=
    Lp.ext_iff.mpr ((coeFn_euclidWeyl u (φ.coeFn_toLp 2 volume)).trans hwφ_lp.coeFn_toLp.symm)
  have hpt (ω : E) :
      MeasureTheory.bochnerFourier wφ ω =
        Complex.exp (Complex.I * ((Real.sqrt 2 * ⟪-xE, ω⟫_ℝ - ⟪yE, -xE⟫_ℝ : ℝ) : ℂ)) *
          MeasureTheory.bochnerFourier (φ : E → ℂ) (ω - Real.sqrt 2 • yE) := by
    rw [MeasureTheory.bochnerFourier_def, MeasureTheory.bochnerFourier_def, Complex.real_smul,
      Complex.real_smul, ← mul_left_comm]
    congr 1
    have hchg := integral_add_right_eq_self (μ := (volume : Measure E))
      (fun η : E ↦ Complex.exp (-(⟪η + Real.sqrt 2 • xE, ω⟫_ℝ : ℂ) * Complex.I) •
        wφ (η + Real.sqrt 2 • xE))
      (-(Real.sqrt 2 • xE))
    have hsimp_chg :
        (∫ z : E, Complex.exp (-(⟪z, ω⟫_ℝ : ℂ) * Complex.I) • wφ z) =
          ∫ η : E, Complex.exp (-(⟪η + Real.sqrt 2 • xE, ω⟫_ℝ : ℂ) * Complex.I) •
            wφ (η + Real.sqrt 2 • xE) :=
      (integral_congr_ae (.of_forall fun z ↦ by simp)).trans hchg
    rw [hsimp_chg, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun η ↦ ?_)
    dsimp only [wφ]
    rw [add_sub_cancel_right, smul_eq_mul, smul_eq_mul]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hexp_eq :
        -(⟪η + Real.sqrt 2 • xE, ω⟫_ℝ : ℂ) * Complex.I +
            Complex.I * ((Real.sqrt 2 * ⟪yE, η + Real.sqrt 2 • xE⟫_ℝ - ⟪xE, yE⟫_ℝ : ℝ) : ℂ) =
          Complex.I * ((Real.sqrt 2 * ⟪-xE, ω⟫_ℝ - ⟪yE, -xE⟫_ℝ : ℝ) : ℂ) +
            (-(⟪η, ω - Real.sqrt 2 • yE⟫_ℝ : ℂ) * Complex.I) := by
      have h1 : ⟪η + Real.sqrt 2 • xE, ω⟫_ℝ = ⟪η, ω⟫_ℝ + Real.sqrt 2 * ⟪xE, ω⟫_ℝ := by
        rw [inner_add_left, real_inner_smul_left]
      have h2 : Real.sqrt 2 * ⟪yE, η + Real.sqrt 2 • xE⟫_ℝ =
          Real.sqrt 2 * ⟪η, yE⟫_ℝ + 2 * ⟪xE, yE⟫_ℝ := by
        calc Real.sqrt 2 * ⟪yE, η + Real.sqrt 2 • xE⟫_ℝ
            = Real.sqrt 2 * ⟪η, yE⟫_ℝ + (Real.sqrt 2 * Real.sqrt 2) * ⟪xE, yE⟫_ℝ := by
                rw [inner_add_right, real_inner_smul_right, real_inner_comm yE η,
                  real_inner_comm yE xE]; ring
          _ = Real.sqrt 2 * ⟪η, yE⟫_ℝ + 2 * ⟪xE, yE⟫_ℝ := by rw [hsq]
      have h3 : ⟪η, ω - Real.sqrt 2 • yE⟫_ℝ = ⟪η, ω⟫_ℝ - Real.sqrt 2 * ⟪η, yE⟫_ℝ := by
        rw [inner_sub_right, real_inner_smul_right]
      have h4 : ⟪-xE, ω⟫_ℝ = -⟪xE, ω⟫_ℝ := inner_neg_left xE ω
      have h5 : ⟪yE, -xE⟫_ℝ = -⟪xE, yE⟫_ℝ := by rw [inner_neg_right, real_inner_comm]
      rw [h1, h2, h3, h4, h5]; push_cast; ring
    rw [← mul_assoc, ← Complex.exp_add, hexp_eq, Complex.exp_add]; ring
  have htoLp_φ : φ.toLp 2 volume = (φ.memLp 2 volume).toLp (φ : E → ℂ) :=
    Lp.ext_iff.mpr ((φ.coeFn_toLp 2 volume).trans (φ.memLp 2 volume).coeFn_toLp.symm)
  have hBF_ae : ⇑(Lp.bochnerPlancherelEquiv E ℂ (φ.toLp 2 volume)) =ᵐ[volume]
      MeasureTheory.bochnerFourier (φ : E → ℂ) := by
    rw [htoLp_φ]; exact φ.integrable.coeFn_bochnerPlancherelEquiv_toLp (φ.memLp 2 volume)
  let uJ := symplecticAction (Matrix.symplecticJ n) u
  have huJ_re : WithLp.toLp 2 (fun k ↦ (uJ k).re) = yE := by
    ext k
    have := congrArg (fun f : Fin n → ℂ ↦ (f k).re)
      (symplecticAction_fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) 1 (-1) 0
        (fun j ↦ (u j).re) (fun j ↦ (u j).im))
    simpa [uJ, Matrix.symplecticJ_def, ofRealPhase_def, toRealPhase_def, yE] using this
  have huJ_im : WithLp.toLp 2 (fun k ↦ (uJ k).im) = -xE := by
    ext k
    have h0 := congrArg (fun f : Fin n → ℂ ↦ (f k).im)
      (symplecticAction_fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) 1 (-1) 0
        (fun j ↦ (u j).re) (fun j ↦ (u j).im))
    change (uJ k).im = -(u k).re
    simpa [uJ, Matrix.symplecticJ_def, ofRealPhase_def, toRealPhase_def, neg_mulVec] using h0
  rw [hWE_u, Lp.ext_iff]
  filter_upwards [hwφ_int.coeFn_bochnerPlancherelEquiv_toLp hwφ_lp,
    coeFn_euclidWeyl uJ hBF_ae] with ω hL hR
  change ⇑(Lp.bochnerPlancherelEquiv E ℂ (hwφ_lp.toLp wφ)) ω =
    ⇑(bosonToEuclideanL2 n
      (weylUnitary uJ ((bosonToEuclideanL2 n).symm
        (Lp.bochnerPlancherelEquiv E ℂ (φ.toLp 2 volume))))) ω
  rw [hL, hpt ω, hR, huJ_re, huJ_im]

/-! #### 3.4 Upper-triangular shear unitary `upperShearUnitary` -/

/-- The upper-triangular symplectic shear unitary on `BosonFockSpace n` associated to
$\begin{pmatrix} I & S \\ 0 & I \end{pmatrix}$ for a symmetric matrix $S$, defined by Fourier
conjugation of `lowerShearUnitary (-S)`. -/
def upperShearUnitary (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.IsSymm) :
    BosonFockSpace n ≃ₗᵢ[ℂ] BosonFockSpace n :=
  (fourierUnitary n).symm.trans ((lowerShearUnitary (-S) hS.neg).trans (fourierUnitary n))

theorem upperShearUnitary_def (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.IsSymm) :
    upperShearUnitary S hS =
      (fourierUnitary n).symm.trans ((lowerShearUnitary (-S) hS.neg).trans (fourierUnitary n)) :=
  by rw [upperShearUnitary]

theorem upperShear_mem_symplecticGroup {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) :
    Matrix.fromBlocks 1 S 0 1 ∈ Matrix.symplecticGroup (Fin n) ℝ := by
  rw [Matrix.mem_symplecticGroup_iff_transpose_mul_symplecticJ_mul]
  simp [Matrix.symplecticJ_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hS.eq]

/-- Conjugation of `weylUnitary u` by `upperShearUnitary S hS` implements the symplectic action of
$\begin{pmatrix} I & S \\ 0 & I \end{pmatrix}$. -/
theorem upperShearUnitary_conj_weylUnitary (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.IsSymm)
    (u : Fin n → ℂ) (ψ : BosonFockSpace n) :
    upperShearUnitary S hS (weylUnitary u ((upperShearUnitary S hS).symm ψ)) =
      weylUnitary (symplecticAction (Matrix.fromBlocks 1 S 0 1) u) ψ := by
  have hF : IsMetaplecticFor (fourierUnitary n) (Matrix.symplecticJ n) :=
    fourierUnitary_conj_weylUnitary
  have hF_inv : IsMetaplecticFor (fourierUnitary n).symm (-Matrix.symplecticJ n) :=
    hF.symm (by rw [Matrix.mul_neg, Matrix.symplecticJ_mul_symplecticJ, neg_neg])
  have hL : IsMetaplecticFor (lowerShearUnitary (-S) hS.neg) (Matrix.fromBlocks 1 0 (-S) 1) :=
    lowerShearUnitary_conj_weylUnitary (-S) hS.neg
  have hcomp := hF_inv.trans (hL.trans hF)
  have hmat :
      Matrix.symplecticJ n * Matrix.fromBlocks 1 0 (-S) 1 * (-Matrix.symplecticJ n) =
        Matrix.fromBlocks 1 S 0 1 := by
    simp [Matrix.symplecticJ_def, Matrix.fromBlocks_neg, Matrix.fromBlocks_multiply]
  rw [hmat] at hcomp
  exact hcomp u ψ

/-! ### 4. Symplectic generator factorization and Theorem 1 (`metaplecticUnitary`) -/

/-- The real $n \times n$ matrix of the Euclidean orthogonal projection onto
$\ker A = \ker A.\mathrm{mulVecLin}$ (`Submodule.starProjection`). -/
def kerProjMatrix (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.toEuclideanLin.symm
    ((LinearMap.ker A.toEuclideanLin).starProjection :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))

theorem kerProjMatrix_def (A : Matrix (Fin n) (Fin n) ℝ) :
    kerProjMatrix A =
      Matrix.toEuclideanLin.symm
        ((LinearMap.ker A.toEuclideanLin).starProjection :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by rw [kerProjMatrix]

@[simp]
theorem toEuclideanLin_kerProjMatrix (A : Matrix (Fin n) (Fin n) ℝ) :
    (kerProjMatrix A).toEuclideanLin =
      ((LinearMap.ker A.toEuclideanLin).starProjection :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :=
  Matrix.toEuclideanLin.apply_symm_apply _

theorem isSymm_kerProjMatrix (A : Matrix (Fin n) (Fin n) ℝ) :
    (kerProjMatrix A).IsSymm := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.ker A.toEuclideanLin
  rw [Matrix.IsSymm]
  apply Matrix.toEuclideanLin.injective
  rw [← conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    toEuclideanLin_kerProjMatrix]
  refine LinearMap.ext fun y ↦ ext_inner_left ℝ fun x ↦ ?_
  rw [LinearMap.adjoint_inner_right]
  change ⟪K.starProjection x, y⟫_ℝ = ⟪x, K.starProjection y⟫_ℝ
  have hx : ⟪K.starProjection x, y - K.starProjection y⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal K (y - K.starProjection y)).mp
      (Submodule.sub_starProjection_mem_orthogonal y) _ (Submodule.starProjection_apply_mem K x)
  have hy : ⟪x - K.starProjection x, K.starProjection y⟫_ℝ = 0 :=
    Submodule.starProjection_inner_eq_zero x (K.starProjection y)
      (Submodule.starProjection_apply_mem K y)
  have h1 : ⟪K.starProjection x, y⟫_ℝ = ⟪K.starProjection x, K.starProjection y⟫_ℝ := by
    have := inner_sub_right (𝕜 := ℝ) (K.starProjection x) y (K.starProjection y); linarith
  have h2 : ⟪x, K.starProjection y⟫_ℝ = ⟪K.starProjection x, K.starProjection y⟫_ℝ := by
    have := inner_sub_left (𝕜 := ℝ) x (K.starProjection x) (K.starProjection y); linarith
  exact h1.trans h2.symm

@[simp]
theorem mul_kerProjMatrix (A : Matrix (Fin n) (Fin n) ℝ) :
    A * kerProjMatrix A = 0 := by
  apply Matrix.toEuclideanLin.injective
  refine LinearMap.ext fun v ↦ ?_
  rw [show (A * kerProjMatrix A).toEuclideanLin =
    A.toEuclideanLin.comp (kerProjMatrix A).toEuclideanLin from
      Matrix.toLpLin_mul_same 2 A (kerProjMatrix A),
    LinearMap.comp_apply, map_zero, LinearMap.zero_apply, toEuclideanLin_kerProjMatrix]
  exact Submodule.starProjection_apply_mem (LinearMap.ker A.toEuclideanLin) v

@[simp]
theorem kerProjMatrix_mul_self (A : Matrix (Fin n) (Fin n) ℝ) :
    kerProjMatrix A * kerProjMatrix A = kerProjMatrix A := by
  apply Matrix.toEuclideanLin.injective
  refine LinearMap.ext fun v ↦ ?_
  rw [show (kerProjMatrix A * kerProjMatrix A).toEuclideanLin =
    (kerProjMatrix A).toEuclideanLin.comp (kerProjMatrix A).toEuclideanLin from
      Matrix.toLpLin_mul_same 2 (kerProjMatrix A) (kerProjMatrix A),
    LinearMap.comp_apply, toEuclideanLin_kerProjMatrix]
  exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ v)

/-- For any symplectic block matrix $L = \begin{pmatrix} A & B \\ C & D \end{pmatrix} \in
\mathrm{Sp}(2n, \mathbb{R})$, perturbing $A$ along $\ker A$ via $A + B P$ (`P = kerProjMatrix A`)
yields an invertible $n \times n$ matrix. -/
theorem isUnit_det_add_mul_kerProjMatrix {A B C D : Matrix (Fin n) (Fin n) ℝ}
    (hL : Matrix.fromBlocks A B C D ∈ Matrix.symplecticGroup (Fin n) ℝ) :
    IsUnit (A + B * kerProjMatrix A).det := by
  let P := kerProjMatrix A
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.ker A.toEuclideanLin
  have hP_symm : Pᵀ = P := isSymm_kerProjMatrix A
  have hPA : P * Aᵀ = 0 := by
    rw [← hP_symm, ← Matrix.transpose_mul, mul_kerProjMatrix, transpose_zero]
  have hLJLt := Matrix.mem_symplecticGroup_iff_mul_symplecticJ_mul_transpose.mp hL
  simp only [Matrix.symplecticJ_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one, Matrix.mul_neg,
    Matrix.fromBlocks_inj] at hLJLt
  have hAB : A * Bᵀ = B * Aᵀ := by
    ext i j
    have h := congrFun (congrFun hLJLt.1 i) j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.neg_mul, Matrix.zero_apply] at h
    linarith
  have hADBC : D * Aᵀ - C * Bᵀ = 1 := by
    ext i j
    have h := congrFun (congrFun (congrArg Matrix.transpose hLJLt.2.1) i) j
    simp only [Matrix.transpose_add, Matrix.transpose_neg, Matrix.transpose_mul,
      transpose_transpose, Matrix.transpose_one, Matrix.add_apply, Matrix.sub_apply,
      Matrix.neg_apply, Matrix.neg_mul] at h ⊢
    linarith
  rw [← Matrix.det_transpose, Matrix.transpose_add, Matrix.transpose_mul, hP_symm]
  suffices hinj : Function.Injective (Aᵀ + P * Bᵀ).toEuclideanLin by
    have hbij : Function.Bijective (Aᵀ + P * Bᵀ).toEuclideanLin :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    have hisu : IsUnit (LinearMap.det (Aᵀ + P * Bᵀ).toEuclideanLin) :=
      (LinearEquiv.ofBijective _ hbij).isUnit_det'
    rwa [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin] at hisu
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker] at hv
  have hPBv : K.starProjection (Bᵀ.toEuclideanLin v) = 0 := by
    have hmul : P.toEuclideanLin ((Aᵀ + P * Bᵀ).toEuclideanLin v) = 0 := by rw [hv, map_zero]
    have hexp : P.toEuclideanLin ((Aᵀ + P * Bᵀ).toEuclideanLin v) =
        (P * Aᵀ + P * P * Bᵀ).toEuclideanLin v := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.mul_assoc]
    rw [hexp, hPA, zero_add, kerProjMatrix_mul_self] at hmul
    simpa [P, K, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using hmul
  have hAtv : Aᵀ.toEuclideanLin v = 0 := by
    have hexp : (Aᵀ + P * Bᵀ).toEuclideanLin v =
        Aᵀ.toEuclideanLin v + K.starProjection (Bᵀ.toEuclideanLin v) := by
      rw [map_add, LinearMap.add_apply]
      congr 1
      rw [show (P * Bᵀ).toEuclideanLin = P.toEuclideanLin.comp Bᵀ.toEuclideanLin from
        Matrix.toLpLin_mul_same 2 P Bᵀ, LinearMap.comp_apply, toEuclideanLin_kerProjMatrix]
      rfl
    rw [hexp, hPBv, add_zero] at hv
    exact hv
  have hBv_orth : Bᵀ.toEuclideanLin v ∈ Kᗮ := by
    simpa [hPBv] using Submodule.sub_starProjection_mem_orthogonal (K := K) (Bᵀ.toEuclideanLin v)
  have hrange_orth : (LinearMap.range Aᵀ.toEuclideanLin)ᗮ = K := by
    ext w
    rw [Submodule.mem_orthogonal, LinearMap.mem_ker]
    refine ⟨fun hw ↦ ext_inner_left ℝ fun z ↦ ?_, ?_⟩
    · rw [inner_zero_right]
      have hz := hw (Aᵀ.toEuclideanLin z) ⟨z, rfl⟩
      rwa [← conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        LinearMap.adjoint_inner_left] at hz
    · rintro hw _ ⟨z, rfl⟩
      rw [← conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        LinearMap.adjoint_inner_left, hw, inner_zero_right]
  have hBv_range : Bᵀ.toEuclideanLin v ∈ LinearMap.range Aᵀ.toEuclideanLin := by
    rwa [← hrange_orth, Submodule.orthogonal_orthogonal] at hBv_orth
  obtain ⟨z, hz⟩ := hBv_range
  have hBtv_norm : ⟪Bᵀ.toEuclideanLin v, Bᵀ.toEuclideanLin v⟫_ℝ = 0 := by
    calc ⟪Bᵀ.toEuclideanLin v, Bᵀ.toEuclideanLin v⟫_ℝ
        = ⟪Bᵀ.toEuclideanLin v, Aᵀ.toEuclideanLin z⟫_ℝ := by rw [← hz]
      _ = ⟪(A * Bᵀ).toEuclideanLin v, z⟫_ℝ := by
          rw [← conjTranspose_eq_transpose_of_trivial A,
            Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      _ = ⟪B.toEuclideanLin (Aᵀ.toEuclideanLin v), z⟫_ℝ := by
          rw [hAB]; simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      _ = 0 := by rw [hAtv, map_zero, inner_zero_left]
  have hBtv : Bᵀ.toEuclideanLin v = 0 := inner_self_eq_zero.mp hBtv_norm
  calc v = (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v := by simp
    _ = (D * Aᵀ - C * Bᵀ).toEuclideanLin v := by rw [hADBC]
    _ = D.toEuclideanLin (Aᵀ.toEuclideanLin v) - C.toEuclideanLin (Bᵀ.toEuclideanLin v) := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    _ = 0 := by rw [hAtv, hBtv, map_zero, map_zero, sub_self]

/-- **Symplectic Generator Factorization**: for any $L = \begin{pmatrix} A & B \\ C & D
\end{pmatrix} \in \mathrm{Sp}(2n, \mathbb{R})$ and $P = \mathrm{kerProjMatrix}\,A$, setting
$G = A + B P$, $Q_1 = (C + D P) G^{-1}$, and $S = G^{-1} B$ gives symmetric matrices $Q_1, S$ and
factors $L \begin{pmatrix} I & 0 \\ P & I \end{pmatrix}$ as
$\begin{pmatrix} I & 0 \\ Q_1 & I \end{pmatrix}
\begin{pmatrix} G & 0 \\ 0 & (G^T)^{-1} \end{pmatrix}
\begin{pmatrix} I & S \\ 0 & I \end{pmatrix}$. -/
theorem symplectic_mul_lowerShear_eq {A B C D : Matrix (Fin n) (Fin n) ℝ}
    (hL : Matrix.fromBlocks A B C D ∈ Matrix.symplecticGroup (Fin n) ℝ) :
    let P := kerProjMatrix A
    let G := A + B * P
    let Q₁ := (C + D * P) * G⁻¹
    let S := G⁻¹ * B
    Q₁.IsSymm ∧ S.IsSymm ∧
      Matrix.fromBlocks A B C D * Matrix.fromBlocks 1 0 P 1 =
        Matrix.fromBlocks 1 0 Q₁ 1 * Matrix.fromBlocks G 0 0 (Gᵀ)⁻¹ *
          Matrix.fromBlocks 1 S 0 1 := by
  intro P G Q₁ S
  have hP : P.IsSymm := isSymm_kerProjMatrix A
  have hG : IsUnit G.det := isUnit_det_add_mul_kerProjMatrix hL
  have hGt : IsUnit Gᵀ.det := by rwa [Matrix.det_transpose]
  let C' := C + D * P
  have hL'_mem : Matrix.fromBlocks G B C' D ∈ Matrix.symplecticGroup (Fin n) ℝ := by
    have hmul : Matrix.fromBlocks A B C D * Matrix.fromBlocks 1 0 P 1 =
        Matrix.fromBlocks G B C' D := by simp [Matrix.fromBlocks_multiply, G, C']
    rw [← hmul]
    exact Submonoid.mul_mem _ hL (lowerShear_mem_symplecticGroup hP)
  have hLtJL := Matrix.mem_symplecticGroup_iff_transpose_mul_symplecticJ_mul.mp hL'_mem
  simp only [Matrix.symplecticJ_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one, Matrix.mul_neg,
    Matrix.fromBlocks_inj] at hLtJL
  have hGtC' : Gᵀ * C' = C'ᵀ * G := by
    ext i j
    have h := congrFun (congrFun hLtJL.1 i) j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.neg_mul, Matrix.zero_apply] at h
    linarith
  have hGtD : Gᵀ * D = 1 + C'ᵀ * B := by
    ext i j
    have h := congrFun (congrFun hLtJL.2.1 i) j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.neg_mul] at h ⊢
    linarith
  have hLJLt := Matrix.mem_symplecticGroup_iff_mul_symplecticJ_mul_transpose.mp hL'_mem
  simp only [Matrix.symplecticJ_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one, Matrix.mul_neg,
    Matrix.fromBlocks_inj] at hLJLt
  have hGBt : G * Bᵀ = B * Gᵀ := by
    ext i j
    have h := congrFun (congrFun hLJLt.1 i) j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.neg_mul, Matrix.zero_apply] at h
    linarith
  have hQ₁ : Q₁.IsSymm := by
    rw [Matrix.IsSymm]
    calc Q₁ᵀ = (G⁻¹)ᵀ * C'ᵀ := Matrix.transpose_mul C' G⁻¹
      _ = (Gᵀ)⁻¹ * (C'ᵀ * (G * G⁻¹)) := by
            rw [Matrix.transpose_nonsing_inv, Matrix.mul_nonsing_inv G hG, Matrix.mul_one]
      _ = ((Gᵀ)⁻¹ * Gᵀ) * (C' * G⁻¹) := by
            rw [← Matrix.mul_assoc C'ᵀ G G⁻¹, ← hGtC']; simp [Matrix.mul_assoc]
      _ = Q₁ := by rw [Matrix.nonsing_inv_mul Gᵀ hGt, Matrix.one_mul]
  have hS : S.IsSymm := by
    rw [Matrix.IsSymm]
    calc Sᵀ = Bᵀ * (G⁻¹)ᵀ := Matrix.transpose_mul G⁻¹ B
      _ = (G⁻¹ * G) * Bᵀ * (Gᵀ)⁻¹ := by
            rw [Matrix.nonsing_inv_mul G hG, Matrix.one_mul, Matrix.transpose_nonsing_inv]
      _ = G⁻¹ * B * (Gᵀ * (Gᵀ)⁻¹) := by
            rw [Matrix.mul_assoc G⁻¹ G Bᵀ, hGBt]; simp [Matrix.mul_assoc]
      _ = S := by rw [Matrix.mul_nonsing_inv Gᵀ hGt, Matrix.mul_one]
  have hQG : Q₁ * G = C' := by
    dsimp only [Q₁]; rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul G hG, Matrix.mul_one]
  have hGS : G * S = B := by
    dsimp only [S]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv G hG, Matrix.one_mul]
  have hD_eq : Q₁ * G * S + (Gᵀ)⁻¹ = D := by
    have hQ₁_alt : Q₁ = (Gᵀ)⁻¹ * C'ᵀ := by
      rw [← hQ₁.eq, Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
    calc Q₁ * G * S + (Gᵀ)⁻¹
        = (Gᵀ)⁻¹ * C'ᵀ * B + (Gᵀ)⁻¹ := by rw [Matrix.mul_assoc, hGS, hQ₁_alt]
      _ = (Gᵀ)⁻¹ * (1 + C'ᵀ * B) := by simp [Matrix.mul_add, Matrix.mul_assoc, add_comm]
      _ = D := by rw [← hGtD, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul Gᵀ hGt, Matrix.one_mul]
  refine ⟨hQ₁, hS, ?_⟩
  simp only [Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add]
  rw [hD_eq, hGS, hQG]

private def metaplecticImpl (L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hL : L ∈ Matrix.symplecticGroup (Fin n) ℝ) :
    BosonFockSpace n ≃ₗᵢ[ℂ] BosonFockSpace n :=
  let hL_blk : Matrix.fromBlocks L.toBlocks₁₁ L.toBlocks₁₂ L.toBlocks₂₁ L.toBlocks₂₂ ∈
      Matrix.symplecticGroup (Fin n) ℝ := by rwa [Matrix.fromBlocks_toBlocks]
  let P := kerProjMatrix L.toBlocks₁₁
  let G := L.toBlocks₁₁ + L.toBlocks₁₂ * P
  let Q₁ := (L.toBlocks₂₁ + L.toBlocks₂₂ * P) * G⁻¹
  let S := G⁻¹ * L.toBlocks₁₂
  let hfact := symplectic_mul_lowerShear_eq hL_blk
  (lowerShearUnitary (-P) (isSymm_kerProjMatrix L.toBlocks₁₁).neg).trans
    ((upperShearUnitary S hfact.2.1).trans
      ((diagScaleUnitary G (isUnit_det_add_mul_kerProjMatrix hL_blk)).trans
        (lowerShearUnitary Q₁ hfact.1)))

/-- **Theorem 1 Metaplectic Unitary Operator $\Gamma(L)$** (Section 3, Eq. 3.2): for
$L \in \mathrm{Sp}(2n, \mathbb{R})$, `metaplecticUnitary L` is the composition of the four
elementary metaplectic unitaries associated to the generator factorization of $L$ (defaulting to the
identity isometry when $L \notin \mathrm{Sp}(2n, \mathbb{R})$). -/
def metaplecticUnitary (L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    BosonFockSpace n ≃ₗᵢ[ℂ] BosonFockSpace n := by
  classical
  exact if hL : L ∈ Matrix.symplecticGroup (Fin n) ℝ then metaplecticImpl L hL
    else LinearIsometryEquiv.refl ℂ (BosonFockSpace n)

/-- **Theorem 1** (Section 3, Eq. 3.2–3.4): for every symplectic matrix
$L \in \mathrm{Sp}(2n, \mathbb{R})$, $\mathbf{u} \in \mathbb{C}^n$, and
$\psi \in \mathrm{BosonFockSpace}\,n$,
$\Gamma(L) W(\mathbf{u}) \Gamma(L)^{-1} \psi = W(L \circ \mathbf{u}) \psi$. -/
theorem metaplecticUnitary_conj_weylUnitary {L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hL : L ∈ Matrix.symplecticGroup (Fin n) ℝ) (u : Fin n → ℂ) (ψ : BosonFockSpace n) :
    metaplecticUnitary L (weylUnitary u ((metaplecticUnitary L).symm ψ)) =
      weylUnitary (symplecticAction L u) ψ := by
  have hdef : metaplecticUnitary L = metaplecticImpl L hL := by
    unfold metaplecticUnitary
    simp [hL]
  rw [hdef]
  dsimp only [metaplecticImpl]
  have hL_blk : Matrix.fromBlocks L.toBlocks₁₁ L.toBlocks₁₂ L.toBlocks₂₁ L.toBlocks₂₂ ∈
      Matrix.symplecticGroup (Fin n) ℝ := by rwa [Matrix.fromBlocks_toBlocks]
  let P := kerProjMatrix L.toBlocks₁₁
  let G := L.toBlocks₁₁ + L.toBlocks₁₂ * P
  let Q₁ := (L.toBlocks₂₁ + L.toBlocks₂₂ * P) * G⁻¹
  let S := G⁻¹ * L.toBlocks₁₂
  have hfact := symplectic_mul_lowerShear_eq hL_blk
  have hcomp :=
    (IsMetaplecticFor.trans (lowerShearUnitary_conj_weylUnitary (-P) (isSymm_kerProjMatrix _).neg)
      (IsMetaplecticFor.trans (upperShearUnitary_conj_weylUnitary S hfact.2.1)
        (IsMetaplecticFor.trans
          (diagScaleUnitary_conj_weylUnitary G (isUnit_det_add_mul_kerProjMatrix hL_blk))
          (lowerShearUnitary_conj_weylUnitary Q₁ hfact.1))))
  have hP_cancel :
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) (0 : Matrix (Fin n) (Fin n) ℝ) P 1 *
        Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) (0 : Matrix (Fin n) (Fin n) ℝ) (-P) 1 =
        1 := by simp [Matrix.fromBlocks_multiply]
  have hmat :
      Matrix.fromBlocks 1 0 Q₁ 1 * Matrix.fromBlocks G 0 0 (Gᵀ)⁻¹ * Matrix.fromBlocks 1 S 0 1 *
          Matrix.fromBlocks 1 0 (-P) 1 = L := by
    rw [← hfact.2.2, Matrix.mul_assoc, hP_cancel, Matrix.mul_one, Matrix.fromBlocks_toBlocks]
  rw [hmat] at hcomp
  exact hcomp u ψ

/-- Inverse conjugation formula $\Gamma(L)^{-1} W(\mathbf{u}) \Gamma(L)\psi =
W(L^{-1} \circ \mathbf{u})\psi$ for $L \in \mathrm{Sp}(2n, \mathbb{R})$. -/
theorem metaplecticUnitary_symm_conj_weylUnitary {L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hL : L ∈ Matrix.symplecticGroup (Fin n) ℝ) (u : Fin n → ℂ) (ψ : BosonFockSpace n) :
    (metaplecticUnitary L).symm (weylUnitary u (metaplecticUnitary L ψ)) =
      weylUnitary (symplecticAction L⁻¹ u) ψ :=
  (IsMetaplecticFor.symm (metaplecticUnitary_conj_weylUnitary hL)
    (Matrix.mul_nonsing_inv L (SymplecticGroup.symplectic_det hL))) u ψ

/-- **Theorem 1 uniqueness** (Section 3, line 226): any unitary operator $U$ on `BosonFockSpace n`
satisfying $U W(\mathbf{u}) U^{-1} = W(L \circ \mathbf{u})$ for all $\mathbf{u} \in \mathbb{C}^n$
equals `metaplecticUnitary L` up to a scalar multiple $c \in \mathbb{C}$ of modulus unity. -/
theorem metaplecticUnitary_unique {L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hL : L ∈ Matrix.symplecticGroup (Fin n) ℝ)
    (U : BosonFockSpace n ≃ₗᵢ[ℂ] BosonFockSpace n)
    (hU : ∀ (u : Fin n → ℂ) (ψ : BosonFockSpace n),
      U (weylUnitary u (U.symm ψ)) = weylUnitary (symplecticAction L u) ψ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ ψ : BosonFockSpace n, U ψ = c • metaplecticUnitary L ψ :=
  weylUnitary_conj_unique U (metaplecticUnitary L) fun u ψ ↦ by
    rw [hU u ψ, metaplecticUnitary_conj_weylUnitary hL u ψ]

end Papers.arxiv_2102_06708
