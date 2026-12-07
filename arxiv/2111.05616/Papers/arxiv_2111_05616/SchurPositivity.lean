module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Candan Güdücü, Jörg Liesen, Volker
   Mehrmann, Daniel B. Szyld, "On Non-Hermitian Positive (Semi)Definite Linear Algebraic Systems
   Arising from Dissipative Hamiltonian DAEs", arXiv:2111.05616,
   https://arxiv.org/abs/2111.05616, DOI: https://doi.org/10.1137/21m1458594. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchurLoewner
public import Papers.arxiv_2111_05616.SchurReduction

import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Schur Complement Positivity, Unstabilized Stokes Staircase, and Linearized Navier--Stokes

Section 4 (Example 4.1 and Corollary 1) and Section 6.3 (linearized Navier--Stokes system
without stabilization), together with a concrete `Fin 4` three-block singular staircase witness,
for Candan Güdücü, Jörg Liesen, Volker Mehrmann, and Daniel B. Szyld, *On Non-Hermitian Positive
(Semi)Definite Linear Algebraic Systems Arising from Dissipative Hamiltonian DAEs*
(`arXiv:2111.05616v3`), proved under standard Lean axioms:

1. **Example 4.1**:
   - `stokesStaircaseDHDAE`, `stokesStaircaseDHDAE_E`, `stokesStaircaseDHDAE_J`,
     `stokesStaircaseDHDAE_R`: linear dHDAE system on `(I₁ ⊕ I₂) ⊕ I₁` with mass matrix
     $M = \begin{bmatrix} M_{11} & M_{12} \\ M_{21} & M_{22} \end{bmatrix} > 0$, dissipation
     $-A \ge 0$, and Hermitian coupling $\Sigma$.
   - `stokesH₁₁`, `stokesH₁₁_def`, `posDef_stokesH₁₁`, `stokesStaircase_midpointHermPart`,
     `stokesStaircase_midpointSkewPart`: midpoint splitting $A_\tau = H_\tau + S_\tau$ with
     $H_{11}(\tau) = M + \frac{\tau}{2}(-A) > 0$.
   - `stokesSchurComplement`, `stokesSchurComplement_def`, `stokesSchurComplement_eq_blockSchur`,
     `posDef_stokesSchurComplement`, `stokesStaircase_midpointMatrix_ldu`, `stokesTotalEquiv`,
     `stokesSplitStaircaseForm`, `stokesSplitStaircaseForm_r`, `stokesSplitStaircaseForm_dims`,
     and `stokesSplitStaircaseForm_schurComplement_one`: positive definiteness of
     $\mathcal{S}_1 = \frac{\tau^2}{4}[\Sigma\; 0] H_{11}^{-1} \begin{bmatrix} \Sigma \\ 0
     \end{bmatrix}$, explicit block Gaussian elimination, and realization as a three-block
     `SplitStaircaseForm` ($r = 3$, $n_1 \ge n_2 > 0 = n_3$).
2. **Corollary 1**:
   - `posSemidef_hermPart_schurComplement₂₂`, `posSemidef_hermPart_schurComplement₁₁`,
     `posSemidef_hermPart_schurComplement_reindex`: every Schur complement (in either orientation
     and over any block partition) of a matrix with positive semidefinite Hermitian part again has
     positive semidefinite Hermitian part.
   - `posDef_hermPart_schurComplement_blocks`,
     `skew_schurComplement₂₂_of_skew`, `skew_schurComplement₁₁_of_skew`, and
     `posSemidef_hermPart_schurComplement_of_staircase`.
3. **Section 6.3 (equation (6.1))**:
   - `navierStokesMatrix`, `navierStokesMatrix_def`, `navierStokesSchur`,
     `navierStokesSchur_def`, `posSemidef_hermPart_navierStokesMatrix`,
     `posDef_hermPart_navierStokesSchur`, `navierStokesMatrix_eq_ldu`,
     `isUnit_navierStokesMatrix`, `navierStokes_schur_solve_iff`, and
     `existsUnique_navierStokes_solve`: Schur complement reduction for $T =
     \begin{bmatrix} A & B \\ -B^* & 0 \end{bmatrix}$ with $\mathrm{hermPart}(A) > 0$ and
     full-column-rank $B$.
4. **Concrete `Fin 4` three-block singular staircase witness**:
   - `exists_singular_staircase_fin_four`: explicit rank-2 positive semidefinite $H \in
     \mathbb{R}^{4 \times 4}$ and skew-symmetric $S \in \mathbb{R}^{4 \times 4}$ with $r = 3$,
     `dims = ![2, 1, 1]`, validating `SplitStaircaseForm`, positive definiteness of
     $\mathcal{S}_0$ and $\mathcal{S}_1$, singular $H + S$ with $\mathrm{nullity}(H + S) = 1$,
     and $\mathrm{rank}(H + S) = 3$.

## Source correspondence

- `glms.tex`:
  - Section 4: Example 4.1 (lines 648--669) and Corollary 1 (lines 675--678).
  - Section 6.3: linearized Navier--Stokes system without stabilization, equation (6.1)
    (lines 1093--1108).

## Formalization Notes

None.
-/

public section

open Matrix
open scoped Matrix InnerProductSpace MatrixOrder ComplexOrder

namespace Papers.arxiv_2111_05616

section PrivateHelpers

private lemma isHermitian_fromBlocks {I₁ I₂ 𝕜 : Type*} [Ring 𝕜] [StarRing 𝕜]
    {A₁₁ : Matrix I₁ I₁ 𝕜} {A₁₂ : Matrix I₁ I₂ 𝕜} {A₂₁ : Matrix I₂ I₁ 𝕜}
    {A₂₂ : Matrix I₂ I₂ 𝕜} (h₁₁ : A₁₁.IsHermitian) (h₂₁ : A₂₁ = A₁₂ᴴ)
    (h₂₂ : A₂₂.IsHermitian) :
    (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).IsHermitian := by
  rw [Matrix.IsHermitian, fromBlocks_conjTranspose, h₁₁.eq, h₂₂.eq, h₂₁,
    conjTranspose_conjTranspose]

private lemma posSemidef_fromBlocks_diag {I₁ I₂ 𝕜 : Type*} [Finite I₁] [Finite I₂] [RCLike 𝕜]
    {A₁ : Matrix I₁ I₁ 𝕜} {A₂ : Matrix I₂ I₂ 𝕜} (h₁ : A₁.PosSemidef) (h₂ : A₂.PosSemidef) :
    (fromBlocks A₁ 0 0 A₂).PosSemidef := by
  cases nonempty_fintype I₁
  cases nonempty_fintype I₂
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_fromBlocks h₁.isHermitian (by simp) h₂.isHermitian) fun x ↦ ?_
  rw [← Sum.elim_comp_inl_inr x, fromBlocks_mulVec, Function.star_sumElim,
    sumElim_dotProduct_sumElim]
  simp only [zero_mulVec, add_zero, zero_add]
  exact add_nonneg (h₁.dotProduct_mulVec_nonneg _) (h₂.dotProduct_mulVec_nonneg _)

private lemma mulVec_injective_of_isUnit {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [Field 𝕜]
    {M : Matrix I I 𝕜} (hM : IsUnit M) : Function.Injective M.mulVec := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp hM
  intro x y hxy
  have h := congr_arg (M⁻¹ *ᵥ ·) hxy
  simpa only [mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec] using h

private lemma fromRows_zero_mulVec_injective {I₁ I₂ 𝕜 : Type*} [Fintype I₁] [DecidableEq I₁]
    [Field 𝕜] {Sigma_mat : Matrix I₁ I₁ 𝕜} (hSigma : IsUnit Sigma_mat) :
    Function.Injective (fromRows Sigma_mat (0 : Matrix I₂ I₁ 𝕜)).mulVec := by
  have hinj := mulVec_injective_of_isUnit hSigma
  intro x y hxy
  apply hinj
  ext i
  simpa using congr_fun hxy (Sum.inl i)

private lemma hermPart_fromBlocks {I₁ I₂ 𝕜 : Type*} [RCLike 𝕜]
    (A₁₁ : Matrix I₁ I₁ 𝕜) (A₁₂ : Matrix I₁ I₂ 𝕜)
    (A₂₁ : Matrix I₂ I₁ 𝕜) (A₂₂ : Matrix I₂ I₂ 𝕜) :
    hermPart (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) =
      fromBlocks (hermPart A₁₁) ((2 : 𝕜)⁻¹ • (A₁₂ + A₂₁ᴴ))
        ((2 : 𝕜)⁻¹ • (A₂₁ + A₁₂ᴴ)) (hermPart A₂₂) := by
  rw [hermPart_def, fromBlocks_conjTranspose, fromBlocks_add, fromBlocks_smul,
    ← hermPart_def, ← hermPart_def]

end PrivateHelpers

/-! ### 1. Example 4.1: Unstabilized Stokes Staircase Form and Midpoint Schur Complement -/

section Example43StokesH11

variable {I₁ I₂ 𝕜 : Type*} [RCLike 𝕜]

/-- Top-left positive-definite Hermitian block $H_{11}(\tau) = M + \frac{\tau}{2}(-A)$ of the
implicit midpoint discretization of `stokesStaircaseDHDAE`. -/
noncomputable def stokesH₁₁
    (M₁₁ : Matrix I₁ I₁ 𝕜) (M₁₂ : Matrix I₁ I₂ 𝕜)
    (M₂₁ : Matrix I₂ I₁ 𝕜) (M₂₂ : Matrix I₂ I₂ 𝕜)
    (A : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) 𝕜) (τ : ℝ) : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) 𝕜 :=
  fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ + ((τ / 2 : ℝ) : 𝕜) • (-A)

/-- Definitional expansion of `stokesH₁₁`. -/
theorem stokesH₁₁_def
    (M₁₁ : Matrix I₁ I₁ 𝕜) (M₁₂ : Matrix I₁ I₂ 𝕜)
    (M₂₁ : Matrix I₂ I₁ 𝕜) (M₂₂ : Matrix I₂ I₂ 𝕜)
    (A : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) 𝕜) (τ : ℝ) :
    stokesH₁₁ M₁₁ M₁₂ M₂₁ M₂₂ A τ =
      fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ + ((τ / 2 : ℝ) : 𝕜) • (-A) := by
  rfl

/-- For $\tau \ge 0$, $H_{11}(\tau)$ is Hermitian positive definite. -/
theorem posDef_stokesH₁₁
    {M₁₁ : Matrix I₁ I₁ 𝕜} {M₁₂ : Matrix I₁ I₂ 𝕜}
    {M₂₁ : Matrix I₂ I₁ 𝕜} {M₂₂ : Matrix I₂ I₂ 𝕜}
    (hM : (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).PosDef)
    {A : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) 𝕜} (hA : (-A).PosSemidef)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    (stokesH₁₁ M₁₁ M₁₂ M₂₁ M₂₂ A τ).PosDef := by
  rw [stokesH₁₁_def, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  exact hM.add_posSemidef (hA.smul (by positivity))

end Example43StokesH11

section Example43Stokes

variable {I₁ I₂ 𝕜 : Type*} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] [RCLike 𝕜]

/-- **Example 4.1**: linear dHDAE system of the unstabilized Stokes
staircase discretization on `(I₁ ⊕ I₂) ⊕ I₁` with mass matrix `fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ > 0`,
dissipation `-A ≥ 0`, and Hermitian coupling block `Sigma_mat`. -/
def stokesStaircaseDHDAE
    {M₁₁ : Matrix I₁ I₁ 𝕜} {M₁₂ : Matrix I₁ I₂ 𝕜}
    {M₂₁ : Matrix I₂ I₁ 𝕜} {M₂₂ : Matrix I₂ I₂ 𝕜}
    (hM : (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).PosDef)
    {A : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) 𝕜} (hA : (-A).PosSemidef)
    {Sigma_mat : Matrix I₁ I₁ 𝕜} (hSigma_herm : Sigma_mat.IsHermitian) :
    DHDAESystem ((I₁ ⊕ I₂) ⊕ I₁) 𝕜 where
  E := fromBlocks3 M₁₁ M₁₂ 0 M₂₁ M₂₂ 0 0 0 0
  J := fromBlocks3 0 0 Sigma_mat 0 0 0 (-Sigma_mat) 0 0
  R := fromBlocks (-A) 0 0 0
  posSemidef_E := by
    rw [fromBlocks3_def, fromRows_zero, fromCols_zero]
    exact posSemidef_fromBlocks_diag hM.posSemidef PosSemidef.zero
  conjTranspose_J := by
    rw [fromBlocks3_conjTranspose, fromBlocks3_neg]
    simp only [conjTranspose_zero, neg_zero, conjTranspose_neg, hSigma_herm.eq, neg_neg]
  posSemidef_R := posSemidef_fromBlocks_diag hA PosSemidef.zero

/-- Flow matrix `E` of `stokesStaircaseDHDAE`. -/
theorem stokesStaircaseDHDAE_E
    {M₁₁ : Matrix I₁ I₁ 𝕜} {M₁₂ : Matrix I₁ I₂ 𝕜}
    {M₂₁ : Matrix I₂ I₁ 𝕜} {M₂₂ : Matrix I₂ I₂ 𝕜}
    (hM : (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).PosDef)
    {A : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) 𝕜} (hA : (-A).PosSemidef)
    {Sigma_mat : Matrix I₁ I₁ 𝕜} (hSigma_herm : Sigma_mat.IsHermitian) :
    (stokesStaircaseDHDAE hM hA hSigma_herm).E =
      fromBlocks3 M₁₁ M₁₂ 0 M₂₁ M₂₂ 0 0 0 0 := by rfl

/-- Structure matrix `J` of `stokesStaircaseDHDAE`. -/
theorem stokesStaircaseDHDAE_J
    {M₁₁ : Matrix I₁ I₁ 𝕜} {M₁₂ : Matrix I₁ I₂ 𝕜}
    {M₂₁ : Matrix I₂ I₁ 𝕜} {M₂₂ : Matrix I₂ I₂ 𝕜}
    (hM : (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).PosDef)
    {A : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) 𝕜} (hA : (-A).PosSemidef)
    {Sigma_mat : Matrix I₁ I₁ 𝕜} (hSigma_herm : Sigma_mat.IsHermitian) :
    (stokesStaircaseDHDAE hM hA hSigma_herm).J =
      fromBlocks3 0 0 Sigma_mat 0 0 0 (-Sigma_mat) 0 0 := by rfl

/-- Dissipation matrix `R` of `stokesStaircaseDHDAE`. -/
theorem stokesStaircaseDHDAE_R
    {M₁₁ : Matrix I₁ I₁ 𝕜} {M₁₂ : Matrix I₁ I₂ 𝕜}
    {M₂₁ : Matrix I₂ I₁ 𝕜} {M₂₂ : Matrix I₂ I₂ 𝕜}
    (hM : (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).PosDef)
    {A : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) 𝕜} (hA : (-A).PosSemidef)
    {Sigma_mat : Matrix I₁ I₁ 𝕜} (hSigma_herm : Sigma_mat.IsHermitian) :
    (stokesStaircaseDHDAE hM hA hSigma_herm).R = fromBlocks (-A) 0 0 0 := by rfl

/-- 3×3 block expansion of the dissipation matrix `R` of `stokesStaircaseDHDAE`. -/
theorem stokesStaircaseDHDAE_R_eq_fromBlocks3
    {M₁₁ : Matrix I₁ I₁ 𝕜} {M₁₂ : Matrix I₁ I₂ 𝕜}
    {M₂₁ : Matrix I₂ I₁ 𝕜} {M₂₂ : Matrix I₂ I₂ 𝕜}
    (hM : (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).PosDef)
    {A : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) 𝕜} (hA : (-A).PosSemidef)
    {Sigma_mat : Matrix I₁ I₁ 𝕜} (hSigma_herm : Sigma_mat.IsHermitian) :
    (stokesStaircaseDHDAE hM hA hSigma_herm).R =
      fromBlocks3 (-A.toBlocks₁₁) (-A.toBlocks₁₂) 0
        (-A.toBlocks₂₁) (-A.toBlocks₂₂) 0 0 0 0 := by
  rw [stokesStaircaseDHDAE_R, fromBlocks3_def, fromRows_zero, fromCols_zero, ← fromBlocks_neg,
    fromBlocks_toBlocks]

/-- Midpoint Hermitian part $H_\tau = \mathrm{diag}(H_{11}(\tau), 0)$ of
`stokesStaircaseDHDAE`. -/
theorem stokesStaircase_midpointHermPart
    {M₁₁ : Matrix I₁ I₁ 𝕜} {M₁₂ : Matrix I₁ I₂ 𝕜}
    {M₂₁ : Matrix I₂ I₁ 𝕜} {M₂₂ : Matrix I₂ I₂ 𝕜}
    (hM : (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).PosDef)
    {A : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) 𝕜} (hA : (-A).PosSemidef)
    {Sigma_mat : Matrix I₁ I₁ 𝕜} (hSigma_herm : Sigma_mat.IsHermitian) (τ : ℝ) :
    (stokesStaircaseDHDAE hM hA hSigma_herm).midpointHermPart τ =
      fromBlocks (stokesH₁₁ M₁₁ M₁₂ M₂₁ M₂₂ A τ) 0 0 0 := by
  rw [DHDAESystem.midpointHermPart_def, stokesStaircaseDHDAE_E, stokesStaircaseDHDAE_R,
    fromBlocks3_def, fromRows_zero, fromCols_zero, fromBlocks_smul, fromBlocks_add, stokesH₁₁_def]
  simp only [smul_zero, add_zero]

/-- Midpoint skew-Hermitian part $S_\tau = -\frac{\tau}{2} J$ of `stokesStaircaseDHDAE`. -/
theorem stokesStaircase_midpointSkewPart
    {M₁₁ : Matrix I₁ I₁ 𝕜} {M₁₂ : Matrix I₁ I₂ 𝕜}
    {M₂₁ : Matrix I₂ I₁ 𝕜} {M₂₂ : Matrix I₂ I₂ 𝕜}
    (hM : (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).PosDef)
    {A : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) 𝕜} (hA : (-A).PosSemidef)
    {Sigma_mat : Matrix I₁ I₁ 𝕜} (hSigma_herm : Sigma_mat.IsHermitian) (τ : ℝ) :
    (stokesStaircaseDHDAE hM hA hSigma_herm).midpointSkewPart τ =
      fromBlocks3 0 0 (-(((τ / 2 : ℝ) : 𝕜) • Sigma_mat))
        0 0 0 (((τ / 2 : ℝ) : 𝕜) • Sigma_mat) 0 0 := by
  rw [DHDAESystem.midpointSkewPart_def, stokesStaircaseDHDAE_J, fromBlocks3_smul,
    fromBlocks3_neg]
  simp only [smul_zero, neg_zero, smul_neg, neg_neg]

/-- 2×2 block form of `midpointSkewPart` for `stokesStaircaseDHDAE` separating the active
$(I_1 \oplus I_2)$ and constraint $I_1$ blocks. -/
theorem stokesStaircase_midpointSkewPart_fromBlocks
    {M₁₁ : Matrix I₁ I₁ 𝕜} {M₁₂ : Matrix I₁ I₂ 𝕜}
    {M₂₁ : Matrix I₂ I₁ 𝕜} {M₂₂ : Matrix I₂ I₂ 𝕜}
    (hM : (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).PosDef)
    {A : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) 𝕜} (hA : (-A).PosSemidef)
    {Sigma_mat : Matrix I₁ I₁ 𝕜} (hSigma_herm : Sigma_mat.IsHermitian) (τ : ℝ) :
    (stokesStaircaseDHDAE hM hA hSigma_herm).midpointSkewPart τ =
      fromBlocks 0 (-(((τ / 2 : ℝ) : 𝕜) • fromRows Sigma_mat 0))
        (((τ / 2 : ℝ) : 𝕜) • fromCols Sigma_mat 0) 0 := by
  rw [stokesStaircase_midpointSkewPart, fromBlocks3_def, fromBlocks_zero]
  congr 1
  · ext (i | j) k <;> simp
  · ext i (j | k) <;> simp

/-- Explicit Schur complement $\mathcal{S}_1 = \frac{\tau^2}{4}[\Sigma\; 0] H_{11}(\tau)^{-1}
\begin{bmatrix} \Sigma \\ 0 \end{bmatrix}$ from Example 4.1. -/
noncomputable def stokesSchurComplement
    (M₁₁ : Matrix I₁ I₁ 𝕜) (M₁₂ : Matrix I₁ I₂ 𝕜)
    (M₂₁ : Matrix I₂ I₁ 𝕜) (M₂₂ : Matrix I₂ I₂ 𝕜)
    (A : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) 𝕜) (Sigma_mat : Matrix I₁ I₁ 𝕜) (τ : ℝ) :
    Matrix I₁ I₁ 𝕜 :=
  ((τ ^ 2 / 4 : ℝ) : 𝕜) •
    (fromCols Sigma_mat 0 * (stokesH₁₁ M₁₁ M₁₂ M₂₁ M₂₂ A τ)⁻¹ * fromRows Sigma_mat 0)

/-- Definitional formula for `stokesSchurComplement`. -/
theorem stokesSchurComplement_def
    (M₁₁ : Matrix I₁ I₁ 𝕜) (M₁₂ : Matrix I₁ I₂ 𝕜)
    (M₂₁ : Matrix I₂ I₁ 𝕜) (M₂₂ : Matrix I₂ I₂ 𝕜)
    (A : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) 𝕜) (Sigma_mat : Matrix I₁ I₁ 𝕜) (τ : ℝ) :
    stokesSchurComplement M₁₁ M₁₂ M₂₁ M₂₂ A Sigma_mat τ =
      ((τ ^ 2 / 4 : ℝ) : 𝕜) •
        (fromCols Sigma_mat 0 * (stokesH₁₁ M₁₁ M₁₂ M₂₁ M₂₂ A τ)⁻¹ *
          fromRows Sigma_mat 0) := by
  rfl

/-- Agreement of the algebraic 2×2 Schur complement $0 - S_{21} H_{11}^{-1} S_{12}$ with
`stokesSchurComplement`. -/
theorem stokesSchurComplement_eq_blockSchur
    (M₁₁ : Matrix I₁ I₁ 𝕜) (M₁₂ : Matrix I₁ I₂ 𝕜)
    (M₂₁ : Matrix I₂ I₁ 𝕜) (M₂₂ : Matrix I₂ I₂ 𝕜)
    (A : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) 𝕜) (Sigma_mat : Matrix I₁ I₁ 𝕜) (τ : ℝ) :
    (0 : Matrix I₁ I₁ 𝕜) -
        (((τ / 2 : ℝ) : 𝕜) • fromCols Sigma_mat 0) * (stokesH₁₁ M₁₁ M₁₂ M₂₁ M₂₂ A τ)⁻¹ *
          (-(((τ / 2 : ℝ) : 𝕜) • fromRows Sigma_mat 0)) =
      stokesSchurComplement M₁₁ M₁₂ M₂₁ M₂₂ A Sigma_mat τ := by
  have hsq : ((τ / 2 : ℝ) : 𝕜) * ((τ / 2 : ℝ) : 𝕜) = ((τ ^ 2 / 4 : ℝ) : 𝕜) := by
    push_cast; ring
  rw [Matrix.mul_neg, sub_neg_eq_add, zero_add, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hsq, stokesSchurComplement_def]

/-- Positive definiteness of the Stokes Schur complement $\mathcal{S}_1$ for $\tau > 0$ when
$\Sigma$ is Hermitian and nonsingular. -/
theorem posDef_stokesSchurComplement
    {M₁₁ : Matrix I₁ I₁ 𝕜} {M₁₂ : Matrix I₁ I₂ 𝕜}
    {M₂₁ : Matrix I₂ I₁ 𝕜} {M₂₂ : Matrix I₂ I₂ 𝕜}
    (hM : (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).PosDef)
    {A : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) 𝕜} (hA : (-A).PosSemidef)
    {Sigma_mat : Matrix I₁ I₁ 𝕜} (hSigma_herm : Sigma_mat.IsHermitian)
    (hSigma_unit : IsUnit Sigma_mat) {τ : ℝ} (hτ : 0 < τ) :
    (stokesSchurComplement M₁₁ M₁₂ M₂₁ M₂₂ A Sigma_mat τ).PosDef := by
  have hH_inv : (stokesH₁₁ M₁₁ M₁₂ M₂₁ M₂₂ A τ)⁻¹.PosDef :=
    (posDef_stokesH₁₁ hM hA (le_of_lt hτ)).inv
  have hadj : (fromRows Sigma_mat (0 : Matrix I₂ I₁ 𝕜))ᴴ = fromCols Sigma_mat 0 := by
    ext i (j | k)
    · simp only [conjTranspose_apply, fromRows_apply_inl, fromCols_apply_inl]
      exact congr_fun (congr_fun hSigma_herm.eq i) j
    · simp
  have hinj := fromRows_zero_mulVec_injective (I₂ := I₂) hSigma_unit
  have hcong : (fromCols Sigma_mat 0 * (stokesH₁₁ M₁₁ M₁₂ M₂₁ M₂₂ A τ)⁻¹ *
      fromRows Sigma_mat 0).PosDef := by
    simpa only [hadj] using hH_inv.conjTranspose_mul_mul_same hinj
  rw [stokesSchurComplement_def, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  exact hcong.smul (by positivity)

/-- Nonsingularity of `stokesSchurComplement` for $\tau > 0$. -/
theorem isUnit_stokesSchurComplement
    {M₁₁ : Matrix I₁ I₁ 𝕜} {M₁₂ : Matrix I₁ I₂ 𝕜}
    {M₂₁ : Matrix I₂ I₁ 𝕜} {M₂₂ : Matrix I₂ I₂ 𝕜}
    (hM : (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).PosDef)
    {A : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) 𝕜} (hA : (-A).PosSemidef)
    {Sigma_mat : Matrix I₁ I₁ 𝕜} (hSigma_herm : Sigma_mat.IsHermitian)
    (hSigma_unit : IsUnit Sigma_mat) {τ : ℝ} (hτ : 0 < τ) :
    IsUnit (stokesSchurComplement M₁₁ M₁₂ M₂₁ M₂₂ A Sigma_mat τ) :=
  (posDef_stokesSchurComplement hM hA hSigma_herm hSigma_unit hτ).isUnit

/-- Explicit block Gaussian elimination LDU factorization of `midpointMatrix τ` for
`stokesStaircaseDHDAE` when $\tau \ge 0$. -/
theorem stokesStaircase_midpointMatrix_ldu
    {M₁₁ : Matrix I₁ I₁ 𝕜} {M₁₂ : Matrix I₁ I₂ 𝕜}
    {M₂₁ : Matrix I₂ I₁ 𝕜} {M₂₂ : Matrix I₂ I₂ 𝕜}
    (hM : (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).PosDef)
    {A : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) 𝕜} (hA : (-A).PosSemidef)
    {Sigma_mat : Matrix I₁ I₁ 𝕜} (hSigma_herm : Sigma_mat.IsHermitian)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    let H₁₁ := stokesH₁₁ M₁₁ M₁₂ M₂₁ M₂₂ A τ
    let S₂₁ := ((τ / 2 : ℝ) : 𝕜) • fromCols Sigma_mat (0 : Matrix I₁ I₂ 𝕜)
    let S₁₂ := -(((τ / 2 : ℝ) : 𝕜) • fromRows Sigma_mat (0 : Matrix I₂ I₁ 𝕜))
    let S₁ := stokesSchurComplement M₁₁ M₁₂ M₂₁ M₂₂ A Sigma_mat τ
    (stokesStaircaseDHDAE hM hA hSigma_herm).midpointMatrix τ =
      fromBlocks 1 0 (S₂₁ * H₁₁⁻¹) 1 * fromBlocks H₁₁ 0 0 S₁ *
        fromBlocks 1 (H₁₁⁻¹ * S₁₂) 0 1 := by
  intro H₁₁ S₂₁ S₁₂ S₁
  have hH_det : IsUnit H₁₁.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_stokesH₁₁ hM hA hτ).isUnit
  have hHH : H₁₁ * H₁₁⁻¹ = 1 := Matrix.mul_nonsing_inv H₁₁ hH_det
  have hHH' : H₁₁⁻¹ * H₁₁ = 1 := Matrix.nonsing_inv_mul H₁₁ hH_det
  rw [DHDAESystem.midpointMatrix_eq_add, stokesStaircase_midpointHermPart,
    stokesStaircase_midpointSkewPart_fromBlocks, fromBlocks_add, add_zero, zero_add, add_zero,
    fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  congr 1
  · rw [← Matrix.mul_assoc, hHH, Matrix.one_mul]
  · rw [Matrix.mul_assoc, hHH', Matrix.mul_one]
  · dsimp only [S₁]
    rw [Matrix.mul_assoc S₂₁ H₁₁⁻¹ H₁₁, hHH', Matrix.mul_one, ← Matrix.mul_assoc S₂₁ H₁₁⁻¹ S₁₂,
      ← stokesSchurComplement_eq_blockSchur M₁₁ M₁₂ M₂₁ M₂₂ A Sigma_mat τ]
    abel

end Example43Stokes

section Example43Equivs

variable {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]

/-- Coordinate equivalence identifying `(I₁ ⊕ I₂) ⊕ I₁` with `Fin ((|I₁| + |I₂|) + |I₁|)`
from coordinate equivalences `e₁` and `e₂`. -/
def stokesTotalEquiv (e₁ : Fin (Fintype.card I₁) ≃ I₁) (e₂ : Fin (Fintype.card I₂) ≃ I₂) :
    ((I₁ ⊕ I₂) ⊕ I₁) ≃ Fin ((Fintype.card I₁ + Fintype.card I₂) + Fintype.card I₁) :=
  ((Equiv.sumCongr (Equiv.sumCongr e₁.symm e₂.symm) e₁.symm).trans
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl _))).trans finSumFinEquiv

private abbrev stokesDims (n₁ n₂ : ℕ) : Fin 3 → ℕ
  | ⟨0, _⟩ => n₁ + n₂
  | ⟨1, _⟩ => n₁
  | ⟨2, _⟩ => 0

private def stokesStaircaseEquiv (n₁ n₂ : ℕ) :
    SigmaBlockIdx (stokesDims n₁ n₂) ≃ Fin ((n₁ + n₂) + n₁) where
  toFun := fun ⟨i, a⟩ ↦
    match i, a with
    | ⟨0, _⟩, a => finSumFinEquiv (Sum.inl a)
    | ⟨1, _⟩, a => finSumFinEquiv (Sum.inr a)
    | ⟨2, _⟩, a => Fin.elim0 a
  invFun := fun k ↦
    match finSumFinEquiv.symm k with
    | Sum.inl a => ⟨0, a⟩
    | Sum.inr b => ⟨1, b⟩
  left_inv := fun ⟨⟨i, hi⟩, a⟩ ↦ by
    match i with
    | 0 => dsimp only; rw [Equiv.symm_apply_apply]; rfl
    | 1 => dsimp only; rw [Equiv.symm_apply_apply]; rfl
    | 2 => exact Fin.elim0 a
    | _ + 3 => omega
  right_inv := fun k ↦ by
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
    rcases s with a | b <;> dsimp only <;> rw [Equiv.symm_apply_apply]

private lemma stokesStaircaseEquiv_zero (n₁ n₂ : ℕ) (h0 : 0 < 3) (a : Fin (n₁ + n₂)) :
    stokesStaircaseEquiv n₁ n₂ ⟨⟨0, h0⟩, a⟩ = finSumFinEquiv (Sum.inl a) := rfl

private lemma stokesStaircaseEquiv_one (n₁ n₂ : ℕ) (h1 : 1 < 3) (b : Fin n₁) :
    stokesStaircaseEquiv n₁ n₂ ⟨⟨1, h1⟩, b⟩ = finSumFinEquiv (Sum.inr b) := rfl

private lemma stokesTotalEquiv_symm_inl
    (e₁ : Fin (Fintype.card I₁) ≃ I₁) (e₂ : Fin (Fintype.card I₂) ≃ I₂)
    (a : Fin (Fintype.card I₁ + Fintype.card I₂)) :
    (stokesTotalEquiv e₁ e₂).symm (finSumFinEquiv (Sum.inl a)) =
      Sum.inl ((Equiv.sumCongr e₁ e₂) (finSumFinEquiv.symm a)) := by
  dsimp only [stokesTotalEquiv]
  rw [Equiv.symm_trans_apply, Equiv.symm_apply_apply, Equiv.symm_trans_apply]
  simp [Equiv.sumCongr_symm]

private lemma stokesTotalEquiv_symm_inr
    (e₁ : Fin (Fintype.card I₁) ≃ I₁) (e₂ : Fin (Fintype.card I₂) ≃ I₂)
    (b : Fin (Fintype.card I₁)) :
    (stokesTotalEquiv e₁ e₂).symm (finSumFinEquiv (Sum.inr b)) = Sum.inr (e₁ b) := by
  dsimp only [stokesTotalEquiv]
  rw [Equiv.symm_trans_apply, Equiv.symm_apply_apply, Equiv.symm_trans_apply]
  simp [Equiv.sumCongr_symm]

end Example43Equivs

section Example43Split

variable {I₁ I₂ 𝕜 : Type*} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] [RCLike 𝕜]

/-- Realization of `stokesStaircaseDHDAE` (Example 4.1) as a three-block
`SplitStaircaseForm` ($r = 3$, $n_1 = |I_1| + |I_2| \ge n_2 = |I_1| > 0 = n_3$) with $U = I$ when
`Nonempty I₁`, `IsUnit Sigma_mat`, and `0 < τ`. -/
noncomputable def stokesSplitStaircaseForm [Nonempty I₁]
    {M₁₁ : Matrix I₁ I₁ 𝕜} {M₁₂ : Matrix I₁ I₂ 𝕜}
    {M₂₁ : Matrix I₂ I₁ 𝕜} {M₂₂ : Matrix I₂ I₂ 𝕜}
    (hM : (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).PosDef)
    {A : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) 𝕜} (hA : (-A).PosSemidef)
    {Sigma_mat : Matrix I₁ I₁ 𝕜} (hSigma_herm : Sigma_mat.IsHermitian)
    (hSigma_unit : IsUnit Sigma_mat) {τ : ℝ} (hτ : 0 < τ)
    (e₁ : Fin (Fintype.card I₁) ≃ I₁) (e₂ : Fin (Fintype.card I₂) ≃ I₂) :
    let sys := stokesStaircaseDHDAE hM hA hSigma_herm
    let e := stokesTotalEquiv e₁ e₂
    SplitStaircaseForm ((sys.midpointHermPart τ).reindex e e)
      ((sys.midpointSkewPart τ).reindex e e) := by
  classical
  let n₁ := Fintype.card I₁
  let n₂ := Fintype.card I₂
  let sys := stokesStaircaseDHDAE hM hA hSigma_herm
  let e := stokesTotalEquiv e₁ e₂
  let H_fin := (sys.midpointHermPart τ).reindex e e
  let S_fin := (sys.midpointSkewPart τ).reindex e e
  let H₀ := stokesH₁₁ M₁₁ M₁₂ M₂₁ M₂₂ A τ
  have hH₀_pd : H₀.PosDef := posDef_stokesH₁₁ hM hA (le_of_lt hτ)
  let e₁₂ : Fin (n₁ + n₂) ≃ I₁ ⊕ I₂ := finSumFinEquiv.symm.trans (Equiv.sumCongr e₁ e₂)
  have he_zero : ∀ (h0 : 0 < 3) (a : Fin (n₁ + n₂)),
      e.symm (stokesStaircaseEquiv n₁ n₂ ⟨⟨0, h0⟩, a⟩) = Sum.inl (e₁₂ a) := fun h0 a ↦ by
    rw [stokesStaircaseEquiv_zero, stokesTotalEquiv_symm_inl]
    rfl
  have he_one : ∀ (h1 : 1 < 3) (b : Fin n₁),
      e.symm (stokesStaircaseEquiv n₁ n₂ ⟨⟨1, h1⟩, b⟩) = Sum.inr (e₁ b) := fun h1 b ↦ by
    rw [stokesStaircaseEquiv_one, stokesTotalEquiv_symm_inr]
  have hH_eq : sys.midpointHermPart τ = fromBlocks H₀ 0 0 0 :=
    stokesStaircase_midpointHermPart hM hA hSigma_herm τ
  have hS_eq : sys.midpointSkewPart τ =
      fromBlocks 0 (-(((τ / 2 : ℝ) : 𝕜) • fromRows Sigma_mat 0))
        (((τ / 2 : ℝ) : 𝕜) • fromCols Sigma_mat 0) 0 :=
    stokesStaircase_midpointSkewPart_fromBlocks hM hA hSigma_herm τ
  have hS_skew : S_fin = -S_finᴴ := by
    have hs := sys.skew_midpointSkewPart τ
    ext i j
    simp only [S_fin, reindex_apply, submatrix_apply]
    simpa using congr_fun (congr_fun hs (e.symm i)) (e.symm j)
  refine
    { r := 3
      two_le_r := by omega
      dims := stokesDims n₁ n₂
      sum_dims := by
        dsimp only [n₁, n₂]
        simp [Fin.sum_univ_three, stokesDims]
      dims_pos := fun ⟨i, hi⟩ hne ↦ by
        match i with
        | 0 => exact Nat.add_pos_left Fintype.card_pos _
        | 1 => exact Fintype.card_pos
        | 2 => simp at hne
        | _ + 3 => omega
      dims_antitone := fun ⟨i, hi⟩ ⟨j, hj⟩ hij hne ↦ by
        match i, j with
        | 0, 0 | 1, 1 => exact le_rfl
        | 0, 1 => exact Nat.le_add_right _ _
        | _, 2 => simp at hne
        | 2, 0 | 2, 1 => exact absurd hij (by simp [Fin.le_def])
        | 1, 0 => exact absurd hij (Nat.not_succ_le_zero 0)
        | _ + 3, _ | _, _ + 3 => omega
      U := 1
      equiv := stokesStaircaseEquiv n₁ n₂
      posDef_H₀₀ := by
        have hblk : sigmaBlock ((((1 : unitaryGroup (Fin (n₁ + n₂ + n₁)) 𝕜) :
            Matrix (Fin (n₁ + n₂ + n₁)) (Fin (n₁ + n₂ + n₁)) 𝕜)ᴴ * H_fin *
            ((1 : unitaryGroup (Fin (n₁ + n₂ + n₁)) 𝕜) :
              Matrix (Fin (n₁ + n₂ + n₁)) (Fin (n₁ + n₂ + n₁)) 𝕜)).reindex
            (stokesStaircaseEquiv n₁ n₂).symm (stokesStaircaseEquiv n₁ n₂).symm)
            (0 : Fin 3) (0 : Fin 3) = H₀.reindex e₁₂.symm e₁₂.symm := by
          ext a b
          simp only [sigmaBlock_apply, reindex_apply, submatrix_apply, OneMemClass.coe_one,
            conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Equiv.symm_symm, H_fin]
          change (sys.midpointHermPart τ) (e.symm (stokesStaircaseEquiv n₁ n₂ ⟨⟨0, _⟩, a⟩))
            (e.symm (stokesStaircaseEquiv n₁ n₂ ⟨⟨0, _⟩, b⟩)) = H₀ (e₁₂ a) (e₁₂ b)
          rw [he_zero _ a, he_zero _ b, hH_eq]
          rfl
        change (sigmaBlock _ (0 : Fin 3) (0 : Fin 3)).PosDef
        rw [hblk]
        exact hH₀_pd.submatrix e₁₂.injective
      H_blk_eq_zero := fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ by
        match i, j with
        | 0, 0 => simp at hij
        | 0, 1 =>
          ext a b
          simp only [sigmaBlock_apply, reindex_apply, submatrix_apply, OneMemClass.coe_one,
            conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Equiv.symm_symm]
          change (sys.midpointHermPart τ) (e.symm (stokesStaircaseEquiv n₁ n₂ ⟨⟨0, hi⟩, a⟩))
            (e.symm (stokesStaircaseEquiv n₁ n₂ ⟨⟨1, hj⟩, b⟩)) = 0
          rw [he_zero hi a, he_one hj b, hH_eq]; rfl
        | 1, 0 =>
          ext a b
          simp only [sigmaBlock_apply, reindex_apply, submatrix_apply, OneMemClass.coe_one,
            conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Equiv.symm_symm]
          change (sys.midpointHermPart τ) (e.symm (stokesStaircaseEquiv n₁ n₂ ⟨⟨1, hi⟩, a⟩))
            (e.symm (stokesStaircaseEquiv n₁ n₂ ⟨⟨0, hj⟩, b⟩)) = 0
          rw [he_one hi a, he_zero hj b, hH_eq]; rfl
        | 1, 1 =>
          ext a b
          simp only [sigmaBlock_apply, reindex_apply, submatrix_apply, OneMemClass.coe_one,
            conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Equiv.symm_symm]
          change (sys.midpointHermPart τ) (e.symm (stokesStaircaseEquiv n₁ n₂ ⟨⟨1, hi⟩, a⟩))
            (e.symm (stokesStaircaseEquiv n₁ n₂ ⟨⟨1, hj⟩, b⟩)) = 0
          rw [he_one hi a, he_one hj b, hH_eq]; rfl
        | 0, 2 | 1, 2 => ext _ b; exact Fin.elim0 b
        | 2, _ => ext a; exact Fin.elim0 a
        | _ + 3, _ | _, _ + 3 => omega
      skew_S_diag := fun i ↦ by
        obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
        · ext a b
          simp only [Matrix.neg_apply, conjTranspose_apply, sigmaBlock_apply, reindex_apply,
            submatrix_apply, OneMemClass.coe_one, conjTranspose_one, Matrix.one_mul,
            Matrix.mul_one, Equiv.symm_symm]
          have ha : (stokesTotalEquiv e₁ e₂).symm (stokesStaircaseEquiv n₁ n₂ ⟨0, a⟩) =
              Sum.inl (e₁₂ a) := he_zero (by omega) a
          have hb : (stokesTotalEquiv e₁ e₂).symm (stokesStaircaseEquiv n₁ n₂ ⟨0, b⟩) =
              Sum.inl (e₁₂ b) := he_zero (by omega) b
          rw [ha, hb, hS_eq]
          simp
        · ext a b
          simp only [Matrix.neg_apply, conjTranspose_apply, sigmaBlock_apply, reindex_apply,
            submatrix_apply, OneMemClass.coe_one, conjTranspose_one, Matrix.one_mul,
            Matrix.mul_one, Equiv.symm_symm]
          have ha : (stokesTotalEquiv e₁ e₂).symm (stokesStaircaseEquiv n₁ n₂ ⟨1, a⟩) =
              Sum.inr (e₁ a) := he_one (by omega) a
          have hb : (stokesTotalEquiv e₁ e₂).symm (stokesStaircaseEquiv n₁ n₂ ⟨1, b⟩) =
              Sum.inr (e₁ b) := he_one (by omega) b
          rw [ha, hb, hS_eq]
          simp
        · ext a; exact Fin.elim0 a
      S_blk_last_row := fun j _ ↦ by
        change sigmaBlock _ (2 : Fin 3) _ = 0
        ext a; exact Fin.elim0 a
      S_blk_last_col := fun i _ ↦ by
        change sigmaBlock _ _ (2 : Fin 3) = 0
        ext _ b; exact Fin.elim0 b
      S_blk_tridiag := fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ by
        match i, j with
        | 0, 2 | 1, 2 => ext _ b; exact Fin.elim0 b
        | 2, _ => ext a; exact Fin.elim0 a
        | 0, 0 | 0, 1 | 1, 0 | 1, 1 => simp at hij
        | _ + 3, _ | _, _ + 3 => omega
      S_blk_skew := fun i j ↦ by
        ext a b
        have h1 := congr_fun (congr_fun hS_skew (stokesStaircaseEquiv n₁ n₂ ⟨j, a⟩))
          (stokesStaircaseEquiv n₁ n₂ ⟨i, b⟩)
        dsimp only [S_fin, reindex_apply, submatrix_apply] at h1
        simpa [sigmaBlock_apply, reindex_apply, submatrix_apply, conjTranspose_apply] using h1
      subdiag_sigma := fun k hk ↦ by
        have hk0 : k = 0 := by omega
        subst hk0
        let Sigma_scaled : Matrix (Fin n₁) (Fin n₁) 𝕜 :=
          ((τ / 2 : ℝ) : 𝕜) • (Sigma_mat.reindex e₁.symm e₁.symm)
        have hτ_ne : ((τ / 2 : ℝ) : 𝕜) ≠ 0 := by
          rw [RCLike.ofReal_ne_zero]; exact div_ne_zero hτ.ne' two_ne_zero
        have hS_unit : IsUnit Sigma_scaled := by
          rw [Matrix.isUnit_iff_isUnit_det]
          change IsUnit (((τ / 2 : ℝ) : 𝕜) • (Sigma_mat.reindex e₁.symm e₁.symm)).det
          rw [det_smul, Fintype.card_fin, det_reindex_self]
          exact (hτ_ne.isUnit.pow n₁).mul ((Matrix.isUnit_iff_isUnit_det _).mp hSigma_unit)
        refine ⟨Sigma_scaled, hS_unit, ?_⟩
        ext a b
        simp only [sigmaBlock_apply, reindex_apply, submatrix_apply, OneMemClass.coe_one,
          conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Equiv.symm_symm, of_apply]
        have he1 : e.symm (stokesStaircaseEquiv n₁ n₂ ⟨⟨0 + 1, by omega⟩, a⟩) =
            Sum.inr (e₁ a) := by
          change e.symm (stokesStaircaseEquiv n₁ n₂ ⟨⟨1, by omega⟩, a⟩) = _
          exact he_one (by omega) a
        have he0 : e.symm (stokesStaircaseEquiv n₁ n₂ ⟨⟨0, by omega⟩, b⟩) =
            Sum.inl (e₁₂ b) := he_zero (by omega) b
        rw [he1, he0, hS_eq]
        let a' : Fin n₁ := a
        let b' : Fin (n₁ + n₂) := b
        change ((((τ / 2 : ℝ) : 𝕜) • fromCols Sigma_mat (0 : Matrix I₁ I₂ 𝕜))
          (e₁ a') (e₁₂ b')) =
          if hb : (b' : ℕ) < n₁ then Sigma_scaled a' ⟨(b' : ℕ), hb⟩ else 0
        cases hs : finSumFinEquiv.symm b' with
        | inl j =>
          have hbj : b' = finSumFinEquiv (Sum.inl j) := (Equiv.symm_apply_eq finSumFinEquiv).mp hs
          have hb_val : (b' : ℕ) = j.1 := by
            rw [hbj, finSumFinEquiv_apply_left]; rfl
          have he12 : e₁₂ b' = Sum.inl (e₁ j) := by
            dsimp only [e₁₂]; rw [Equiv.trans_apply, hs, Equiv.sumCongr_apply, Sum.map_inl]
          split_ifs with h_lt
          · have hj_eq : (⟨(b' : ℕ), h_lt⟩ : Fin n₁) = j := Fin.ext hb_val
            rw [hj_eq, he12]
            simp only [Sigma_scaled, Matrix.smul_apply, smul_eq_mul, fromCols_apply_inl,
              reindex_apply, submatrix_apply, Equiv.symm_symm]
          · exact absurd (hb_val ▸ j.isLt) h_lt
        | inr j =>
          have hbj : b' = finSumFinEquiv (Sum.inr j) := (Equiv.symm_apply_eq finSumFinEquiv).mp hs
          have hb_val : (b' : ℕ) = n₁ + j.1 := by
            rw [hbj, finSumFinEquiv_apply_right]; rfl
          have he12 : e₁₂ b' = Sum.inr (e₂ j) := by
            dsimp only [e₁₂]; rw [Equiv.trans_apply, hs, Equiv.sumCongr_apply, Sum.map_inr]
          split_ifs with h_lt
          · omega
          · rw [he12]; simp }

/-- Number of staircase blocks (`r = 3`) in `stokesSplitStaircaseForm`. -/
theorem stokesSplitStaircaseForm_r [Nonempty I₁]
    {M₁₁ : Matrix I₁ I₁ 𝕜} {M₁₂ : Matrix I₁ I₂ 𝕜}
    {M₂₁ : Matrix I₂ I₁ 𝕜} {M₂₂ : Matrix I₂ I₂ 𝕜}
    (hM : (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).PosDef)
    {A : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) 𝕜} (hA : (-A).PosSemidef)
    {Sigma_mat : Matrix I₁ I₁ 𝕜} (hSigma_herm : Sigma_mat.IsHermitian)
    (hSigma_unit : IsUnit Sigma_mat) {τ : ℝ} (hτ : 0 < τ)
    (e₁ : Fin (Fintype.card I₁) ≃ I₁) (e₂ : Fin (Fintype.card I₂) ≃ I₂) :
    (stokesSplitStaircaseForm hM hA hSigma_herm hSigma_unit hτ e₁ e₂).r = 3 := by
  rfl

/-- Dimensions `(n₁, n₂, n₃) = (|I₁| + |I₂|, |I₁|, 0)` of `stokesSplitStaircaseForm` satisfy
`r = 3` and `n₁ ≥ n₂ > 0 = n₃`. -/
theorem stokesSplitStaircaseForm_dims [Nonempty I₁]
    {M₁₁ : Matrix I₁ I₁ 𝕜} {M₁₂ : Matrix I₁ I₂ 𝕜}
    {M₂₁ : Matrix I₂ I₁ 𝕜} {M₂₂ : Matrix I₂ I₂ 𝕜}
    (hM : (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).PosDef)
    {A : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) 𝕜} (hA : (-A).PosSemidef)
    {Sigma_mat : Matrix I₁ I₁ 𝕜} (hSigma_herm : Sigma_mat.IsHermitian)
    (hSigma_unit : IsUnit Sigma_mat) {τ : ℝ} (hτ : 0 < τ)
    (e₁ : Fin (Fintype.card I₁) ≃ I₁) (e₂ : Fin (Fintype.card I₂) ≃ I₂) :
    let st := stokesSplitStaircaseForm hM hA hSigma_herm hSigma_unit hτ e₁ e₂
    ∃ hr : st.r = 3,
      (∀ i : Fin 3, st.dims (i.cast hr.symm) =
        ![Fintype.card I₁ + Fintype.card I₂, Fintype.card I₁, 0] i) ∧
      st.dims ⟨1, hr ▸ (by decide : 1 < 3)⟩ ≤ st.dims ⟨0, hr ▸ (by decide : 0 < 3)⟩ ∧
      0 < st.dims ⟨1, hr ▸ (by decide : 1 < 3)⟩ ∧
      st.dims ⟨2, hr ▸ (by decide : 2 < 3)⟩ = 0 := by
  refine ⟨rfl, fun ⟨i, hi⟩ ↦ ?_, ?_, Fintype.card_pos, rfl⟩
  · match i with | 0 | 1 | 2 => rfl | _ + 3 => omega
  · change Fintype.card I₁ ≤ Fintype.card I₁ + Fintype.card I₂
    omega

/-- The Schur complement `st.schurComplement 1 _` of `stokesSplitStaircaseForm` recovers
`stokesSchurComplement` under the coordinate equivalence `e₁`. -/
theorem stokesSplitStaircaseForm_schurComplement_one [Nonempty I₁]
    {M₁₁ : Matrix I₁ I₁ 𝕜} {M₁₂ : Matrix I₁ I₂ 𝕜}
    {M₂₁ : Matrix I₂ I₁ 𝕜} {M₂₂ : Matrix I₂ I₂ 𝕜}
    (hM : (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).PosDef)
    {A : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) 𝕜} (hA : (-A).PosSemidef)
    {Sigma_mat : Matrix I₁ I₁ 𝕜} (hSigma_herm : Sigma_mat.IsHermitian)
    (hSigma_unit : IsUnit Sigma_mat) {τ : ℝ} (hτ : 0 < τ)
    (e₁ : Fin (Fintype.card I₁) ≃ I₁) (e₂ : Fin (Fintype.card I₂) ≃ I₂) :
    let st := stokesSplitStaircaseForm hM hA hSigma_herm hSigma_unit hτ e₁ e₂
    ∃ (hk : 1 + 1 < st.r) (hdim1 : st.dims ⟨1, by omega⟩ = Fintype.card I₁),
      (st.schurComplement 1 hk).reindex (finCongr hdim1) (finCongr hdim1) =
        (stokesSchurComplement M₁₁ M₁₂ M₂₁ M₂₂ A Sigma_mat τ).reindex e₁.symm e₁.symm := by
  intro st
  let n₁ := Fintype.card I₁
  let n₂ := Fintype.card I₂
  let e := stokesTotalEquiv e₁ e₂
  let e₁₂ : Fin (n₁ + n₂) ≃ I₁ ⊕ I₂ := finSumFinEquiv.symm.trans (Equiv.sumCongr e₁ e₂)
  let H₀ := stokesH₁₁ M₁₁ M₁₂ M₂₁ M₂₂ A τ
  have hr : st.r = 3 := stokesSplitStaircaseForm_r hM hA hSigma_herm hSigma_unit hτ e₁ e₂
  have hk0 : 0 + 1 < st.r := by rw [hr]; omega
  have hk1 : 1 + 1 < st.r := by rw [hr]; omega
  have hdim0 : st.dims ⟨0, by omega⟩ = n₁ + n₂ := rfl
  have hdim1 : st.dims ⟨1, by omega⟩ = n₁ := rfl
  have hdim01 : st.dims ⟨0 + 1, by omega⟩ = n₁ := rfl
  let e₀ : Fin (st.dims ⟨0, by omega⟩) ≃ I₁ ⊕ I₂ := (finCongr hdim0).trans e₁₂
  let e₁' : Fin (st.dims ⟨0 + 1, by omega⟩) ≃ I₁ := (finCongr hdim01).trans e₁
  have hU : (st.U : Matrix (Fin (n₁ + n₂ + n₁)) (Fin (n₁ + n₂ + n₁)) 𝕜) = 1 := rfl
  have he₀ : ∀ (h0 : 0 < st.r) (a : Fin (st.dims ⟨0, h0⟩)),
      e.symm (st.equiv ⟨⟨0, h0⟩, a⟩) = Sum.inl (e₀ a) := fun h0 a ↦ by
    have hst : st.equiv ⟨⟨0, h0⟩, a⟩ =
        stokesStaircaseEquiv n₁ n₂ ⟨⟨0, by rw [← hr]; exact h0⟩, finCongr hdim0 a⟩ := rfl
    rw [hst, stokesStaircaseEquiv_zero, stokesTotalEquiv_symm_inl]
    rfl
  have he₁' : ∀ (h1 : 0 + 1 < st.r) (b : Fin (st.dims ⟨0 + 1, h1⟩)),
      e.symm (st.equiv ⟨⟨0 + 1, h1⟩, b⟩) = Sum.inr (e₁' b) := fun h1 b ↦ by
    have hst : st.equiv ⟨⟨0 + 1, h1⟩, b⟩ =
        stokesStaircaseEquiv n₁ n₂ ⟨⟨1, by rw [← hr]; exact h1⟩, finCongr hdim01 b⟩ := rfl
    rw [hst, stokesStaircaseEquiv_one, stokesTotalEquiv_symm_inr]
    rfl
  have hH_entry : ∀ x y,
      (stokesStaircaseDHDAE hM hA hSigma_herm).midpointHermPart τ x y =
        (fromBlocks H₀ (0 : Matrix (I₁ ⊕ I₂) I₁ 𝕜) 0 0) x y :=
    fun x y ↦ congr_fun (congr_fun (stokesStaircase_midpointHermPart hM hA hSigma_herm τ) x) y
  have hS_entry : ∀ x y,
      (stokesStaircaseDHDAE hM hA hSigma_herm).midpointSkewPart τ x y =
        (fromBlocks (0 : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) 𝕜)
          (-(((τ / 2 : ℝ) : 𝕜) • fromRows Sigma_mat 0))
          (((τ / 2 : ℝ) : 𝕜) • fromCols Sigma_mat 0) 0) x y :=
    fun x y ↦ congr_fun
      (congr_fun (stokesStaircase_midpointSkewPart_fromBlocks hM hA hSigma_herm τ) x) y
  have hS₀ : st.schurComplement 0 hk0 = H₀.reindex e₀.symm e₀.symm := by
    rw [SplitStaircaseForm.schurComplement_zero, SplitStaircaseForm.H_blk_def,
      SplitStaircaseForm.S_blk_def]
    ext a b
    simp only [Matrix.add_apply, sigmaBlock_apply, reindex_apply, submatrix_apply, hU,
      conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Equiv.symm_symm]
    rw [he₀ _ a, he₀ _ b, hH_entry, hS_entry]
    simp
  have hS₀_inv : (st.schurComplement 0 hk0)⁻¹ = (H₀⁻¹).reindex e₀.symm e₀.symm := by
    rw [hS₀]
    exact Matrix.inv_reindex e₀.symm e₀.symm H₀
  have hS₁₁ :
      sigmaBlock st.sBlk ⟨0 + 1, by omega⟩ ⟨0 + 1, by omega⟩ = 0 := by
    rw [SplitStaircaseForm.S_blk_def]
    ext a b
    simp only [sigmaBlock_apply, reindex_apply, submatrix_apply, hU, conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one, Equiv.symm_symm, Matrix.zero_apply]
    rw [he₁' _ a, he₁' _ b, hS_entry]
    simp
  have hS₁₀ : sigmaBlock st.sBlk ⟨0 + 1, by omega⟩ ⟨0, by omega⟩ =
      (((τ / 2 : ℝ) : 𝕜) • fromCols Sigma_mat 0).reindex e₁'.symm e₀.symm := by
    rw [SplitStaircaseForm.S_blk_def]
    ext a b
    simp only [sigmaBlock_apply, reindex_apply, submatrix_apply, hU, conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one, Equiv.symm_symm]
    rw [he₁' _ a, he₀ _ b, hS_entry]
    rfl
  have hS₀₁ : sigmaBlock st.sBlk ⟨0, by omega⟩ ⟨0 + 1, by omega⟩ =
      (-(((τ / 2 : ℝ) : 𝕜) • fromRows Sigma_mat 0)).reindex e₀.symm e₁'.symm := by
    rw [SplitStaircaseForm.S_blk_def]
    ext a b
    simp only [sigmaBlock_apply, reindex_apply, submatrix_apply, hU, conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one, Equiv.symm_symm]
    rw [he₀ _ a, he₁' _ b, hS_entry]
    rfl
  refine ⟨hk1, hdim1, ?_⟩
  ext a b
  rw [reindex_apply, submatrix_apply, SplitStaircaseForm.schurComplement_succ,
    hS₁₁, hS₁₀, hS₀₁, hS₀_inv,
    ← stokesSchurComplement_eq_blockSchur M₁₁ M₁₂ M₂₁ M₂₂ A Sigma_mat τ]
  simp only [Matrix.sub_apply, Matrix.zero_apply, zero_sub, reindex_apply, submatrix_apply,
    Equiv.symm_symm]
  congr 1
  simp only [Matrix.mul_apply, submatrix_apply]
  have he1_eq : e₁' ((finCongr hdim1).symm a) = e₁ a := rfl
  have he1_eq' : e₁' ((finCongr hdim1).symm b) = e₁ b := rfl
  rw [he1_eq, he1_eq']
  have hsum1 : ∀ x : Fin (st.dims ⟨0, by omega⟩),
      (∑ c : Fin (st.dims ⟨0, by omega⟩),
        (((τ / 2 : ℝ) : 𝕜) • fromCols Sigma_mat 0) (e₁ a) (e₀ c) * H₀⁻¹ (e₀ c) (e₀ x)) =
      ∑ c : I₁ ⊕ I₂,
        (((τ / 2 : ℝ) : 𝕜) • fromCols Sigma_mat 0) (e₁ a) c * H₀⁻¹ c (e₀ x) := fun x ↦
    Equiv.sum_comp e₀ (fun c ↦ (((τ / 2 : ℝ) : 𝕜) • fromCols Sigma_mat 0) (e₁ a) c *
      H₀⁻¹ c (e₀ x))
  simp_rw [hsum1]
  exact Equiv.sum_comp e₀ (fun x ↦
    (∑ c : I₁ ⊕ I₂, (((τ / 2 : ℝ) : 𝕜) • fromCols Sigma_mat 0) (e₁ a) c * H₀⁻¹ c x) *
      (-(((τ / 2 : ℝ) : 𝕜) • fromRows Sigma_mat 0)) x (e₁ b))

end Example43Split

/-! ### 2. Corollary 1: Schur Complements Preserve Positive Semidefinite Hermitian Part -/

section Corollary44SchurPosSemidef

variable {I₁ I₂ 𝕜 : Type*} [RCLike 𝕜]

/-- **Corollary 1 (bottom-right orientation)**: if `fromBlocks A₁₁ A₁₂
A₂₁ A₂₂` has positive semidefinite Hermitian part and `A₁₁` is nonsingular, then `hermPart
(A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂)` is positive semidefinite. -/
theorem posSemidef_hermPart_schurComplement₂₂ [Fintype I₁] [DecidableEq I₁] [Finite I₂]
    {A₁₁ : Matrix I₁ I₁ 𝕜} {A₁₂ : Matrix I₁ I₂ 𝕜}
    {A₂₁ : Matrix I₂ I₁ 𝕜} {A₂₂ : Matrix I₂ I₂ 𝕜}
    (hM : (hermPart (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)).PosSemidef) (h₁₁ : IsUnit A₁₁) :
    (hermPart (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂)).PosSemidef := by
  cases nonempty_fintype I₂
  classical
  have hAcc := (posSemidef_hermPart_iff_isAccretive _).mp hM
  rw [posSemidef_hermPart_iff_isAccretive, Matrix.isAccretive_iff_dotProduct]
  intro y
  have hdet : IsUnit A₁₁.det := (Matrix.isUnit_iff_isUnit_det _).mp h₁₁
  let x : I₁ → 𝕜 := -(A₁₁⁻¹ *ᵥ (A₁₂ *ᵥ y))
  let z : I₁ ⊕ I₂ → 𝕜 := Sum.elim x y
  have hMz1 : A₁₁ *ᵥ x + A₁₂ *ᵥ y = 0 := by
    dsimp only [x]
    rw [mulVec_neg, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec, neg_add_cancel]
  have hMz2 : A₂₁ *ᵥ x + A₂₂ *ᵥ y = (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂) *ᵥ y := by
    simp only [x, mulVec_neg, mulVec_mulVec, sub_mulVec, Matrix.mul_assoc]
    abel
  have h1 : Sum.elim x y ∘ Sum.inl = x := rfl
  have h2 : Sum.elim x y ∘ Sum.inr = y := rfl
  have hdot : star z ⬝ᵥ (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ *ᵥ z) =
      star y ⬝ᵥ ((A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂) *ᵥ y) := by
    dsimp only [z]
    rw [fromBlocks_mulVec, Function.star_sumElim, sumElim_dotProduct_sumElim, h1, h2, hMz1, hMz2,
      dotProduct_zero, zero_add]
  rw [← hdot]
  exact Matrix.isAccretive_iff_dotProduct.mp hAcc z

/-- **Corollary 1 (top-left orientation)**: if `fromBlocks A₁₁ A₁₂ A₂₁
A₂₂` has positive semidefinite Hermitian part and `A₂₂` is nonsingular, then `hermPart
(A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁)` is positive semidefinite. -/
theorem posSemidef_hermPart_schurComplement₁₁ [Finite I₁] [Fintype I₂] [DecidableEq I₂]
    {A₁₁ : Matrix I₁ I₁ 𝕜} {A₁₂ : Matrix I₁ I₂ 𝕜}
    {A₂₁ : Matrix I₂ I₁ 𝕜} {A₂₂ : Matrix I₂ I₂ 𝕜}
    (hM : (hermPart (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)).PosSemidef) (h₂₂ : IsUnit A₂₂) :
    (hermPart (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁)).PosSemidef := by
  cases nonempty_fintype I₁
  classical
  have hAcc := (posSemidef_hermPart_iff_isAccretive _).mp hM
  rw [posSemidef_hermPart_iff_isAccretive, Matrix.isAccretive_iff_dotProduct]
  intro x
  have hdet : IsUnit A₂₂.det := (Matrix.isUnit_iff_isUnit_det _).mp h₂₂
  let y : I₂ → 𝕜 := -(A₂₂⁻¹ *ᵥ (A₂₁ *ᵥ x))
  let z : I₁ ⊕ I₂ → 𝕜 := Sum.elim x y
  have hMz1 : A₁₁ *ᵥ x + A₁₂ *ᵥ y = (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁) *ᵥ x := by
    simp only [y, mulVec_neg, mulVec_mulVec, sub_mulVec, Matrix.mul_assoc]
    abel
  have hMz2 : A₂₁ *ᵥ x + A₂₂ *ᵥ y = 0 := by
    dsimp only [y]
    rw [mulVec_neg, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec, add_neg_cancel]
  have h1 : Sum.elim x y ∘ Sum.inl = x := rfl
  have h2 : Sum.elim x y ∘ Sum.inr = y := rfl
  have hdot : star z ⬝ᵥ (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ *ᵥ z) =
      star x ⬝ᵥ ((A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁) *ᵥ x) := by
    dsimp only [z]
    rw [fromBlocks_mulVec, Function.star_sumElim, sumElim_dotProduct_sumElim, h1, h2, hMz1, hMz2,
      dotProduct_zero, add_zero]
  rw [← hdot]
  exact Matrix.isAccretive_iff_dotProduct.mp hAcc z

/-- **Corollary 1 (arbitrary principal block partition)**: for any
matrix `M` with `(hermPart M).PosSemidef` and any partition `e : I₁ ⊕ I₂ ≃ I`, both Schur
complements of `M.reindex e.symm e.symm` have positive semidefinite Hermitian part. -/
theorem posSemidef_hermPart_schurComplement_reindex {I : Type*}
    [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
    {M : Matrix I I 𝕜} (hM : (hermPart M).PosSemidef) (e : I₁ ⊕ I₂ ≃ I) :
    let B := M.reindex e.symm e.symm
    (IsUnit B.toBlocks₁₁ →
      (hermPart (B.toBlocks₂₂ - B.toBlocks₂₁ * B.toBlocks₁₁⁻¹ * B.toBlocks₁₂)).PosSemidef) ∧
    (IsUnit B.toBlocks₂₂ →
      (hermPart (B.toBlocks₁₁ - B.toBlocks₁₂ * B.toBlocks₂₂⁻¹ * B.toBlocks₂₁)).PosSemidef) := by
  intro B
  have hHerm : (hermPart B).PosSemidef := by
    have heq : hermPart B = (hermPart M).submatrix e e := by
      ext i j; simp [B, hermPart_apply]
    rw [heq]
    exact hM.submatrix ⇑e
  have hB : B = fromBlocks B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂ :=
    (fromBlocks_toBlocks B).symm
  rw [hB] at hHerm
  exact ⟨posSemidef_hermPart_schurComplement₂₂ hHerm, posSemidef_hermPart_schurComplement₁₁ hHerm⟩

/-- Strict positive-definite Hermitian-part preservation: if `(hermPart (fromBlocks A₁₁ A₁₂ A₂₁
A₂₂)).PosDef`, then both `A₁₁` and `A₂₂` are nonsingular and both Schur complements have positive
definite Hermitian part. -/
theorem posDef_hermPart_schurComplement_blocks
    [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
    {A₁₁ : Matrix I₁ I₁ 𝕜} {A₁₂ : Matrix I₁ I₂ 𝕜}
    {A₂₁ : Matrix I₂ I₁ 𝕜} {A₂₂ : Matrix I₂ I₂ 𝕜}
    (hM : (hermPart (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)).PosDef) :
    IsUnit A₁₁ ∧ IsUnit A₂₂ ∧
      (hermPart (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂)).PosDef ∧
      (hermPart (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁)).PosDef := by
  have hH₁₁ : (hermPart A₁₁).PosDef := by
    have hsub : (hermPart (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)).submatrix Sum.inl Sum.inl =
        hermPart A₁₁ := by
      rw [hermPart_fromBlocks]; rfl
    exact hsub ▸ hM.submatrix Sum.inl_injective
  have hH₂₂ : (hermPart A₂₂).PosDef := by
    have hsub : (hermPart (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)).submatrix Sum.inr Sum.inr =
        hermPart A₂₂ := by
      rw [hermPart_fromBlocks]; rfl
    exact hsub ▸ hM.submatrix Sum.inr_injective
  have h₁₁ : IsUnit A₁₁ := isUnit_of_posDef_hermPart hH₁₁
  have h₂₂ : IsUnit A₂₂ := isUnit_of_posDef_hermPart hH₂₂
  have hSA := (posDef_hermPart_iff_isStrictlyAccretive _).mp hM
  refine ⟨h₁₁, h₂₂, ?_, ?_⟩
  · rw [posDef_hermPart_iff_isStrictlyAccretive, Matrix.isStrictlyAccretive_iff_dotProduct]
    intro y hy
    have hdet : IsUnit A₁₁.det := (Matrix.isUnit_iff_isUnit_det _).mp h₁₁
    let x : I₁ → 𝕜 := -(A₁₁⁻¹ *ᵥ (A₁₂ *ᵥ y))
    let z : I₁ ⊕ I₂ → 𝕜 := Sum.elim x y
    have hz : z ≠ 0 := fun h ↦ hy (by ext i; simpa [z] using congr_fun h (Sum.inr i))
    have hMz1 : A₁₁ *ᵥ x + A₁₂ *ᵥ y = 0 := by
      dsimp only [x]
      rw [mulVec_neg, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec, neg_add_cancel]
    have hMz2 : A₂₁ *ᵥ x + A₂₂ *ᵥ y = (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂) *ᵥ y := by
      simp only [x, mulVec_neg, mulVec_mulVec, sub_mulVec, Matrix.mul_assoc]; abel
    have h1 : Sum.elim x y ∘ Sum.inl = x := rfl
    have h2 : Sum.elim x y ∘ Sum.inr = y := rfl
    have hdot : star z ⬝ᵥ (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ *ᵥ z) =
        star y ⬝ᵥ ((A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂) *ᵥ y) := by
      dsimp only [z]
      rw [fromBlocks_mulVec, Function.star_sumElim, sumElim_dotProduct_sumElim, h1, h2, hMz1,
        hMz2, dotProduct_zero, zero_add]
    rw [← hdot]
    exact Matrix.isStrictlyAccretive_iff_dotProduct.mp hSA z hz
  · rw [posDef_hermPart_iff_isStrictlyAccretive, Matrix.isStrictlyAccretive_iff_dotProduct]
    intro x hx
    have hdet : IsUnit A₂₂.det := (Matrix.isUnit_iff_isUnit_det _).mp h₂₂
    let y : I₂ → 𝕜 := -(A₂₂⁻¹ *ᵥ (A₂₁ *ᵥ x))
    let z : I₁ ⊕ I₂ → 𝕜 := Sum.elim x y
    have hz : z ≠ 0 := fun h ↦ hx (by ext i; simpa [z] using congr_fun h (Sum.inl i))
    have hMz1 : A₁₁ *ᵥ x + A₁₂ *ᵥ y = (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁) *ᵥ x := by
      simp only [y, mulVec_neg, mulVec_mulVec, sub_mulVec, Matrix.mul_assoc]; abel
    have hMz2 : A₂₁ *ᵥ x + A₂₂ *ᵥ y = 0 := by
      dsimp only [y]
      rw [mulVec_neg, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec, add_neg_cancel]
    have h1 : Sum.elim x y ∘ Sum.inl = x := rfl
    have h2 : Sum.elim x y ∘ Sum.inr = y := rfl
    have hdot : star z ⬝ᵥ (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ *ᵥ z) =
        star x ⬝ᵥ ((A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁) *ᵥ x) := by
      dsimp only [z]
      rw [fromBlocks_mulVec, Function.star_sumElim, sumElim_dotProduct_sumElim, h1, h2, hMz1,
        hMz2, dotProduct_zero, add_zero]
    rw [← hdot]
    exact Matrix.isStrictlyAccretive_iff_dotProduct.mp hSA z hz

/-- Skew-Hermiticity of the bottom-right Schur complement of a skew-Hermitian block matrix
(`glms.tex`, remark preceding Corollary 1, line 672). -/
theorem skew_schurComplement₂₂_of_skew [Fintype I₁] [DecidableEq I₁]
    {A₁₁ : Matrix I₁ I₁ 𝕜} {A₁₂ : Matrix I₁ I₂ 𝕜}
    {A₂₁ : Matrix I₂ I₁ 𝕜} {A₂₂ : Matrix I₂ I₂ 𝕜}
    (hskew : fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ = -(fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)ᴴ)
    (h₁₁ : IsUnit A₁₁) :
    A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂ = -(A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂)ᴴ := by
  rw [fromBlocks_conjTranspose, fromBlocks_neg, fromBlocks_inj] at hskew
  rcases hskew with ⟨h11s, h12s, h21s, h22s⟩
  have h11h : A₁₁ᴴ = -A₁₁ := by rw [← neg_neg A₁₁ᴴ, ← h11s]
  have h22h : A₂₂ᴴ = -A₂₂ := by rw [← neg_neg A₂₂ᴴ, ← h22s]
  have h12h : A₁₂ᴴ = -A₂₁ := by rw [← neg_neg A₁₂ᴴ, ← h21s]
  have h21h : A₂₁ᴴ = -A₁₂ := by rw [← neg_neg A₂₁ᴴ, ← h12s]
  have h11_det : IsUnit A₁₁.det := (Matrix.isUnit_iff_isUnit_det _).mp h₁₁
  have hinv_skew : (A₁₁⁻¹)ᴴ = -A₁₁⁻¹ := by
    rw [conjTranspose_nonsing_inv, h11h]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_nonsing_inv _ h11_det]
  rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hinv_skew, h12h, h21h, h22h]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc, neg_sub]
  abel

/-- Skew-Hermiticity of the top-left Schur complement of a skew-Hermitian block matrix
(`glms.tex`, remark preceding Corollary 1, line 672). -/
theorem skew_schurComplement₁₁_of_skew [Fintype I₂] [DecidableEq I₂]
    {A₁₁ : Matrix I₁ I₁ 𝕜} {A₁₂ : Matrix I₁ I₂ 𝕜}
    {A₂₁ : Matrix I₂ I₁ 𝕜} {A₂₂ : Matrix I₂ I₂ 𝕜}
    (hskew : fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ = -(fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)ᴴ)
    (h₂₂ : IsUnit A₂₂) :
    A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁ = -(A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁)ᴴ := by
  rw [fromBlocks_conjTranspose, fromBlocks_neg, fromBlocks_inj] at hskew
  rcases hskew with ⟨h11s, h12s, h21s, h22s⟩
  have h11h : A₁₁ᴴ = -A₁₁ := by rw [← neg_neg A₁₁ᴴ, ← h11s]
  have h22h : A₂₂ᴴ = -A₂₂ := by rw [← neg_neg A₂₂ᴴ, ← h22s]
  have h12h : A₁₂ᴴ = -A₂₁ := by rw [← neg_neg A₁₂ᴴ, ← h21s]
  have h21h : A₂₁ᴴ = -A₁₂ := by rw [← neg_neg A₂₁ᴴ, ← h12s]
  have h22_det : IsUnit A₂₂.det := (Matrix.isUnit_iff_isUnit_det _).mp h₂₂
  have hinv_skew : (A₂₂⁻¹)ᴴ = -A₂₂⁻¹ := by
    rw [conjTranspose_nonsing_inv, h22h]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_nonsing_inv _ h22_det]
  rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hinv_skew, h12h, h21h, h11h]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc, neg_sub]
  abel

/-- Connection to Lemma 3: every successive Schur complement `st.schurComplement k hk` has
positive semidefinite Hermitian part. -/
theorem posSemidef_hermPart_schurComplement_of_staircase {n : ℕ} {H S : Matrix (Fin n) (Fin n) 𝕜}
    (st : SplitStaircaseForm H S) (k : ℕ) (hk : k + 1 < st.r) :
    (hermPart (st.schurComplement k hk)).PosSemidef :=
  (st.posDef_hermPart_schurComplement k hk).posSemidef

end Corollary44SchurPosSemidef

/-! ### 3. Section 6.3: Linearized Navier--Stokes System without Stabilization -/

section Section63NavierStokes

variable {I_v I_p 𝕜 : Type*} [RCLike 𝕜]

/-- Coefficient matrix $T = \begin{bmatrix} A & B \\ -B^* & 0 \end{bmatrix}$ of the linearized
Navier--Stokes system without stabilization (Section 6.3, equation (6.1)). -/
def navierStokesMatrix (A : Matrix I_v I_v 𝕜) (B : Matrix I_v I_p 𝕜) :
    Matrix (I_v ⊕ I_p) (I_v ⊕ I_p) 𝕜 :=
  fromBlocks A B (-Bᴴ) 0

/-- Definitional formula for `navierStokesMatrix`. -/
theorem navierStokesMatrix_def (A : Matrix I_v I_v 𝕜) (B : Matrix I_v I_p 𝕜) :
    navierStokesMatrix A B = fromBlocks A B (-Bᴴ) 0 := by rfl

/-- Schur complement $\mathcal{S}_1 = B^* A^{-1} B$ of $A$ in `navierStokesMatrix A B`. -/
noncomputable def navierStokesSchur [Fintype I_v] [DecidableEq I_v]
    (A : Matrix I_v I_v 𝕜) (B : Matrix I_v I_p 𝕜) : Matrix I_p I_p 𝕜 :=
  Bᴴ * A⁻¹ * B

/-- Definitional formula for `navierStokesSchur`. -/
theorem navierStokesSchur_def [Fintype I_v] [DecidableEq I_v]
    (A : Matrix I_v I_v 𝕜) (B : Matrix I_v I_p 𝕜) :
    navierStokesSchur A B = Bᴴ * A⁻¹ * B := by rfl

/-- Agreement of `navierStokesSchur A B` with the bottom-right Schur complement $0 - (-B^*) A^{-1}
B$ of `navierStokesMatrix A B`. -/
theorem navierStokesSchur_eq_sub [Fintype I_v] [DecidableEq I_v]
    (A : Matrix I_v I_v 𝕜) (B : Matrix I_v I_p 𝕜) :
    (0 : Matrix I_p I_p 𝕜) - (-Bᴴ) * A⁻¹ * B = navierStokesSchur A B := by
  rw [Matrix.neg_mul, Matrix.neg_mul, sub_neg_eq_add, zero_add, navierStokesSchur_def]

/-- Explicit Hermitian part $\mathrm{hermPart}(T) = \mathrm{diag}(\mathrm{hermPart}(A), 0)$. -/
theorem hermPart_navierStokesMatrix (A : Matrix I_v I_v 𝕜) (B : Matrix I_v I_p 𝕜) :
    hermPart (navierStokesMatrix A B) = fromBlocks (hermPart A) 0 0 0 := by
  rw [navierStokesMatrix_def, hermPart_fromBlocks, conjTranspose_neg, conjTranspose_conjTranspose,
    add_neg_cancel, neg_add_cancel, hermPart_zero]
  simp only [smul_zero]

/-- If `hermPart A` is positive semidefinite (in particular if `A` is non-Hermitian positive
definite), then `hermPart (navierStokesMatrix A B)` is positive semidefinite. -/
theorem posSemidef_hermPart_navierStokesMatrix [Finite I_v] [Finite I_p]
    {A : Matrix I_v I_v 𝕜} (hA : (hermPart A).PosSemidef) (B : Matrix I_v I_p 𝕜) :
    (hermPart (navierStokesMatrix A B)).PosSemidef := by
  rw [hermPart_navierStokesMatrix]
  exact posSemidef_fromBlocks_diag hA PosSemidef.zero

/-- Explicit Hermitian part of the Navier--Stokes Schur complement:
$\mathrm{hermPart}(B^* A^{-1} B) = B^* \mathrm{hermPart}(A^{-1}) B$. -/
theorem hermPart_navierStokesSchur [Fintype I_v] [DecidableEq I_v]
    (A : Matrix I_v I_v 𝕜) (B : Matrix I_v I_p 𝕜) :
    hermPart (navierStokesSchur A B) = Bᴴ * hermPart A⁻¹ * B := by
  rw [navierStokesSchur_def, hermPart_def, hermPart_def, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_add, ← Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc]

/-- Positive definiteness of $\mathcal{S}_1 = B^* A^{-1} B$: when
`(hermPart A).PosDef` and `B` has full column rank (`Function.Injective B.mulVec`),
`(hermPart (Bᴴ * A⁻¹ * B)).PosDef` and `Bᴴ * A⁻¹ * B` is nonsingular. -/
theorem posDef_hermPart_navierStokesSchur [Fintype I_v] [DecidableEq I_v] [Fintype I_p]
    {A : Matrix I_v I_v 𝕜} (hA : (hermPart A).PosDef)
    {B : Matrix I_v I_p 𝕜} (hB : Function.Injective B.mulVec) :
    (hermPart (navierStokesSchur A B)).PosDef := by
  rw [hermPart_navierStokesSchur]
  exact (posDef_hermPart_inv hA).conjTranspose_mul_mul_same hB

/-- Nonsingularity of the Navier--Stokes Schur complement $\mathcal{S}_1 = B^* A^{-1} B$. -/
theorem isUnit_navierStokesSchur [Fintype I_v] [DecidableEq I_v]
    [Fintype I_p] [DecidableEq I_p]
    {A : Matrix I_v I_v 𝕜} (hA : (hermPart A).PosDef)
    {B : Matrix I_v I_p 𝕜} (hB : Function.Injective B.mulVec) :
    IsUnit (navierStokesSchur A B) :=
  isUnit_of_posDef_hermPart (posDef_hermPart_navierStokesSchur hA hB)

/-- Block LDU factorization of `navierStokesMatrix A B` when `IsUnit A`. -/
theorem navierStokesMatrix_eq_ldu [Fintype I_v] [DecidableEq I_v]
    [Fintype I_p] [DecidableEq I_p]
    {A : Matrix I_v I_v 𝕜} (hA : IsUnit A) (B : Matrix I_v I_p 𝕜) :
    navierStokesMatrix A B =
      fromBlocks 1 0 (-Bᴴ * A⁻¹) 1 *
        fromBlocks A 0 0 (navierStokesSchur A B) *
        fromBlocks 1 (A⁻¹ * B) 0 1 := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  have hA'A : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  rw [navierStokesMatrix_def, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  congr 1
  · rw [← Matrix.mul_assoc, hAA, Matrix.one_mul]
  · rw [Matrix.mul_assoc, hA'A, Matrix.mul_one]
  · rw [Matrix.mul_assoc (-Bᴴ) A⁻¹ A, hA'A, Matrix.mul_one, Matrix.neg_mul,
      ← Matrix.mul_assoc Bᴴ A⁻¹ B, ← navierStokesSchur_def, neg_add_cancel]

/-- Invertibility of the saddle-point matrix `T = fromBlocks A B (-Bᴴ) 0` when `(hermPart
A).PosDef` and `B` has full column rank (equation (6.1)). -/
theorem isUnit_navierStokesMatrix [Fintype I_v] [DecidableEq I_v]
    [Fintype I_p] [DecidableEq I_p]
    {A : Matrix I_v I_v 𝕜} (hA : (hermPart A).PosDef)
    {B : Matrix I_v I_p 𝕜} (hB : Function.Injective B.mulVec) :
    IsUnit (navierStokesMatrix A B) := by
  have hAu : IsUnit A := isUnit_of_posDef_hermPart hA
  have hSu : IsUnit (navierStokesSchur A B) := isUnit_navierStokesSchur hA hB
  rw [navierStokesMatrix_eq_ldu hAu B]
  refine IsUnit.mul (IsUnit.mul ?_ ?_) ?_
  · rw [isUnit_fromBlocks_zero₁₂]; exact ⟨isUnit_one, isUnit_one⟩
  · rw [isUnit_fromBlocks_zero₂₁]; exact ⟨hAu, hSu⟩
  · rw [isUnit_fromBlocks_zero₂₁]; exact ⟨isUnit_one, isUnit_one⟩

/-- Exact two-stage Schur complement solve equivalence for equation (6.1): solving
$T \begin{bmatrix} v \\ p \end{bmatrix} = \begin{bmatrix} f \\ 0 \end{bmatrix}$ is equivalent to
solving $\mathcal{S}_1 p = B^* A^{-1} f$ followed by $A v = f - B p$. -/
theorem navierStokes_schur_solve_iff [Fintype I_v] [DecidableEq I_v] [Fintype I_p]
    {A : Matrix I_v I_v 𝕜} (hA : IsUnit A)
    (B : Matrix I_v I_p 𝕜) (v f : I_v → 𝕜) (p : I_p → 𝕜) :
    navierStokesMatrix A B *ᵥ Sum.elim v p = Sum.elim f 0 ↔
      navierStokesSchur A B *ᵥ p = Bᴴ *ᵥ (A⁻¹ *ᵥ f) ∧ A *ᵥ v = f - B *ᵥ p := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA
  have hA_inv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  have h_inl : Sum.elim v p ∘ Sum.inl = v := rfl
  have h_inr : Sum.elim v p ∘ Sum.inr = p := rfl
  rw [navierStokesMatrix_def, fromBlocks_mulVec, h_inl, h_inr, zero_mulVec, add_zero]
  have h_sum : ∀ (u₁ : I_v → 𝕜) (u₂ : I_p → 𝕜),
      Sum.elim u₁ u₂ = Sum.elim f 0 ↔ u₁ = f ∧ u₂ = 0 := fun u₁ u₂ ↦ by
    refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
    · ext i; exact congr_fun h (Sum.inl i)
    · ext j; exact congr_fun h (Sum.inr j)
  rw [h_sum]
  constructor
  · rintro ⟨hv, hp⟩
    have hv' : A *ᵥ v = f - B *ᵥ p := eq_sub_of_add_eq hv
    have hv_sol : v = A⁻¹ *ᵥ (f - B *ᵥ p) := by
      have h1 := congr_arg (A⁻¹ *ᵥ ·) hv'
      rwa [mulVec_mulVec, hA_inv, one_mulVec] at h1
    refine ⟨?_, hv'⟩
    have hmul : Bᴴ *ᵥ (A⁻¹ *ᵥ (B *ᵥ p)) = navierStokesSchur A B *ᵥ p := by
      rw [navierStokesSchur_def, mulVec_mulVec, mulVec_mulVec]
    rw [hv_sol, mulVec_sub, neg_mulVec, neg_eq_zero, mulVec_sub, hmul, sub_eq_zero] at hp
    exact hp.symm
  · rintro ⟨hp, hv'⟩
    refine ⟨add_eq_of_eq_sub hv', ?_⟩
    have hv_sol : v = A⁻¹ *ᵥ (f - B *ᵥ p) := by
      have h1 := congr_arg (A⁻¹ *ᵥ ·) hv'
      rwa [mulVec_mulVec, hA_inv, one_mulVec] at h1
    have hmul : Bᴴ *ᵥ (A⁻¹ *ᵥ (B *ᵥ p)) = navierStokesSchur A B *ᵥ p := by
      rw [navierStokesSchur_def, mulVec_mulVec, mulVec_mulVec]
    rw [neg_mulVec, hv_sol, mulVec_sub, mulVec_sub, hmul, hp, sub_self, neg_zero]

/-- Unique solvability of the linearized Navier--Stokes system (6.1) via Schur
complement reduction. -/
theorem existsUnique_navierStokes_solve [Fintype I_v] [Fintype I_p]
    {A : Matrix I_v I_v 𝕜} (hA : (hermPart A).PosDef)
    {B : Matrix I_v I_p 𝕜} (hB : Function.Injective B.mulVec) (f : I_v → 𝕜) :
    ∃! x : I_v ⊕ I_p → 𝕜, navierStokesMatrix A B *ᵥ x = Sum.elim f 0 := by
  classical
  have hAu : IsUnit A := isUnit_of_posDef_hermPart hA
  have hSu : IsUnit (navierStokesSchur A B) := isUnit_navierStokesSchur hA hB
  have hS_det : IsUnit (navierStokesSchur A B).det := (Matrix.isUnit_iff_isUnit_det _).mp hSu
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hAu
  let p : I_p → 𝕜 := (navierStokesSchur A B)⁻¹ *ᵥ (Bᴴ *ᵥ (A⁻¹ *ᵥ f))
  let v : I_v → 𝕜 := A⁻¹ *ᵥ (f - B *ᵥ p)
  have hp_sol : navierStokesSchur A B *ᵥ p = Bᴴ *ᵥ (A⁻¹ *ᵥ f) := by
    dsimp only [p]
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hS_det, one_mulVec]
  have hv_sol : A *ᵥ v = f - B *ᵥ p := by
    dsimp only [v]
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hA_det, one_mulVec]
  refine ⟨Sum.elim v p, ?_, ?_⟩
  · dsimp only
    exact (navierStokes_schur_solve_iff hAu B v f p).mpr ⟨hp_sol, hv_sol⟩
  · intro x hx
    have hT_det : IsUnit (navierStokesMatrix A B).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_navierStokesMatrix hA hB)
    have hsol : navierStokesMatrix A B *ᵥ Sum.elim v p = Sum.elim f 0 :=
      (navierStokes_schur_solve_iff hAu B v f p).mpr ⟨hp_sol, hv_sol⟩
    exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hT_det.ne_zero
      (by rw [mulVec_sub, hx, hsol, sub_self]))

end Section63NavierStokes

/-! ### 4. Concrete Four-Dimensional Three-Block Singular Staircase Witness -/

section ConcreteWitnessFinFour

private abbrev witnessDims : Fin 3 → ℕ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1

private def witnessEquivFin4 : SigmaBlockIdx witnessDims ≃ Fin 4 where
  toFun := fun ⟨i, a⟩ ↦
    match i.1, a.1 with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, _ => 2
    | _, _ => 3
  invFun := fun k ↦
    match k.1 with
    | 0 => ⟨0, 0⟩
    | 1 => ⟨0, 1⟩
    | 2 => ⟨1, 0⟩
    | _ => ⟨2, 0⟩
  left_inv := fun ⟨i, a⟩ ↦ by fin_cases i <;> fin_cases a <;> rfl
  right_inv := fun k ↦ by fin_cases k <;> rfl

private def witnessH : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 2 | _, _ => 0

private def witnessS : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 1 => 1 | 0, 2 => -2 | 1, 0 => -1 | 2, 0 => 2 | _, _ => 0

private def witnessH₀₀ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 1

private lemma witness_sigmaBlock_apply (M : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 3)
    (a : Fin (witnessDims i)) (b : Fin (witnessDims j)) :
    sigmaBlock ((((1 : unitaryGroup (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ)ᴴ * M *
      ((1 : unitaryGroup (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ)).reindex
      witnessEquivFin4.symm witnessEquivFin4.symm) i j a b =
      M (witnessEquivFin4 ⟨i, a⟩) (witnessEquivFin4 ⟨j, b⟩) := by
  simp [sigmaBlock_apply]

private lemma witnessH_herm : witnessH.IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, star_trivial]
  fin_cases i <;> fin_cases j <;> rfl

private lemma witnessS_skew : witnessS = -witnessSᴴ := by
  ext i j
  rw [Matrix.neg_apply, Matrix.conjTranspose_apply, star_trivial]
  fin_cases i <;> fin_cases j <;> norm_num [witnessS]

private lemma witnessH₀₀_posDef : witnessH₀₀.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    rw [Matrix.conjTranspose_apply, star_trivial]
    fin_cases i <;> fin_cases j <;> rfl
  · have hq : star x ⬝ᵥ witnessH₀₀ *ᵥ x = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
      simp [witnessH₀₀, dotProduct, mulVec, Fin.sum_univ_two]
      ring
    rw [hq]
    by_cases hx0 : x 0 = 0
    · have hx1 : x 1 ≠ 0 := fun h ↦ hx (by ext i; fin_cases i <;> assumption)
      have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hx1
      linarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]
    · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hx0
      linarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]

private noncomputable def witnessSt : SplitStaircaseForm witnessH witnessS :=
  { r := 3
    two_le_r := by omega
    dims := witnessDims
    sum_dims := by simp [Fin.sum_univ_three, witnessDims]
    dims_pos := fun i _ ↦ by fin_cases i <;> decide
    dims_antitone := fun i j hij _ ↦ by
      fin_cases i <;> fin_cases j <;> (try (exfalso; simp at hij; done)) <;> decide
    U := 1
    equiv := witnessEquivFin4
    posDef_H₀₀ := by
      have heq : sigmaBlock ((((1 : unitaryGroup (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ)ᴴ *
          witnessH * ((1 : unitaryGroup (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ)).reindex
          witnessEquivFin4.symm witnessEquivFin4.symm) (0 : Fin 3) (0 : Fin 3) = witnessH₀₀ := by
        ext a b; rw [witness_sigmaBlock_apply]; fin_cases a <;> fin_cases b <;> rfl
      change (sigmaBlock _ (0 : Fin 3) (0 : Fin 3)).PosDef
      rw [heq]
      exact witnessH₀₀_posDef
    H_blk_eq_zero := fun i j hij ↦ by
      ext a b; rw [witness_sigmaBlock_apply]
      change witnessH (witnessEquivFin4 ⟨i, a⟩) (witnessEquivFin4 ⟨j, b⟩) = 0
      fin_cases i <;> fin_cases j <;> (try (simp at hij; done)) <;>
        fin_cases a <;> fin_cases b <;> rfl
    skew_S_diag := fun i ↦ by
      ext a b
      rw [Matrix.neg_apply, Matrix.conjTranspose_apply, star_trivial,
        witness_sigmaBlock_apply, witness_sigmaBlock_apply]
      simpa [Matrix.neg_apply, Matrix.conjTranspose_apply, star_trivial] using
        congr_fun (congr_fun witnessS_skew (witnessEquivFin4 ⟨i, a⟩)) (witnessEquivFin4 ⟨i, b⟩)
    S_blk_last_row := fun j hj ↦ by
      ext a b; rw [witness_sigmaBlock_apply]
      change witnessS (witnessEquivFin4 ⟨(2 : Fin 3), a⟩) (witnessEquivFin4 ⟨j, b⟩) = 0
      fin_cases j <;> (try (exfalso; simp at hj; done)) <;> fin_cases a <;> fin_cases b <;> rfl
    S_blk_last_col := fun i hi ↦ by
      ext a b; rw [witness_sigmaBlock_apply]
      change witnessS (witnessEquivFin4 ⟨i, a⟩) (witnessEquivFin4 ⟨(2 : Fin 3), b⟩) = 0
      fin_cases i <;> (try (exfalso; simp at hi; done)) <;> fin_cases a <;> fin_cases b <;> rfl
    S_blk_tridiag := fun i j hij ↦ by
      ext a b; rw [witness_sigmaBlock_apply]
      change witnessS (witnessEquivFin4 ⟨i, a⟩) (witnessEquivFin4 ⟨j, b⟩) = 0
      fin_cases i <;> fin_cases j <;> (try (exfalso; simp at hij; done)) <;>
        fin_cases a <;> fin_cases b <;> rfl
    S_blk_skew := fun i j ↦ by
      ext a b
      rw [Matrix.neg_apply, Matrix.conjTranspose_apply, star_trivial,
        witness_sigmaBlock_apply, witness_sigmaBlock_apply]
      simpa [Matrix.neg_apply, Matrix.conjTranspose_apply, star_trivial] using
        congr_fun (congr_fun witnessS_skew (witnessEquivFin4 ⟨j, a⟩)) (witnessEquivFin4 ⟨i, b⟩)
    subdiag_sigma := fun k hk ↦ by
      have hk0 : k = 0 := by omega
      subst hk0
      let Sigma_ex : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
      have hSigma_unit : IsUnit Sigma_ex := by
        rw [Matrix.isUnit_iff_isUnit_det]
        have hdet : Sigma_ex.det = 2 := by simp [Sigma_ex]
        rw [hdet]; exact Ne.isUnit (by norm_num)
      refine ⟨Sigma_ex, hSigma_unit, ?_⟩
      ext a b; rw [witness_sigmaBlock_apply, of_apply]
      fin_cases a; fin_cases b <;> simp [Sigma_ex, witnessS, witnessEquivFin4] }

private lemma witnessSt_r : witnessSt.r = 3 := rfl
private lemma witnessSt_U : (witnessSt.U : Matrix (Fin 4) (Fin 4) ℝ) = 1 := rfl
private lemma witnessSt_dim0 : witnessSt.dims ⟨0, by rw [witnessSt_r]; omega⟩ = 2 := rfl
private lemma witnessSt_dim1 : witnessSt.dims ⟨1, by rw [witnessSt_r]; omega⟩ = 1 := rfl
private lemma witnessSt_dim2 :
    witnessSt.dims ⟨witnessSt.r - 1, by rw [witnessSt_r]; omega⟩ = 1 := rfl

private lemma witnessSt_equiv_0 (h0 : 0 < witnessSt.r) (x : Fin 2) :
    witnessSt.equiv ⟨⟨0, h0⟩, (finCongr witnessSt_dim0).symm x⟩ = Fin.castAdd 2 x := by
  fin_cases x <;> rfl

private lemma witnessSt_equiv_1 (h1 : 0 + 1 < witnessSt.r) :
    witnessSt.equiv ⟨⟨0 + 1, h1⟩, (finCongr witnessSt_dim1).symm 0⟩ = 2 := rfl

private lemma witnessSt_equiv_2 (h2 : witnessSt.r - 1 < witnessSt.r) :
    witnessSt.equiv ⟨⟨witnessSt.r - 1, h2⟩, (finCongr witnessSt_dim2).symm 0⟩ = 3 := rfl

private lemma witnessSt_schur₀ :
    (witnessSt.schurComplement 0 (by rw [witnessSt_r]; omega)).reindex
      (finCongr witnessSt_dim0) (finCongr witnessSt_dim0) =
      Matrix.of fun (i j : Fin 2) ↦ match i.1, j.1 with
        | 0, 0 => 2 | 0, 1 => 2 | 1, 1 => 2 | _, _ => 0 := by
  ext a b
  rw [reindex_apply, submatrix_apply, SplitStaircaseForm.schurComplement_zero,
    Matrix.add_apply, SplitStaircaseForm.H_blk_def, SplitStaircaseForm.S_blk_def]
  simp only [sigmaBlock_apply, reindex_apply, submatrix_apply, witnessSt_U, conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one, Equiv.symm_symm]
  rw [witnessSt_equiv_0 _ a, witnessSt_equiv_0 _ b]
  fin_cases a <;> fin_cases b <;> norm_num [witnessH, witnessS]

private lemma witnessSt_schur₀_inv :
    ((witnessSt.schurComplement 0 (by rw [witnessSt_r]; omega))⁻¹).reindex
      (finCongr witnessSt_dim0) (finCongr witnessSt_dim0) =
      Matrix.of fun (i j : Fin 2) ↦ match i.1, j.1 with
        | 0, 0 => 1 / 2 | 0, 1 => -1 / 2 | 1, 1 => 1 / 2 | _, _ => 0 := by
  rw [← Matrix.inv_reindex, witnessSt_schur₀]
  refine Matrix.inv_eq_right_inv ?_
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> norm_num [Matrix.one_apply]

private lemma witnessSt_schur₁ :
    (witnessSt.schurComplement 1 (by rw [witnessSt_r]; omega)).reindex
      (finCongr witnessSt_dim1) (finCongr witnessSt_dim1) = Matrix.of ![![(2 : ℝ)]] := by
  have hS₀_inv : (witnessSt.schurComplement 0 (by rw [witnessSt_r]; omega))⁻¹ =
      (Matrix.of fun (i j : Fin 2) ↦ match i.1, j.1 with
        | 0, 0 => 1 / 2 | 0, 1 => -1 / 2 | 1, 1 => 1 / 2 | _, _ => 0).reindex
        (finCongr witnessSt_dim0).symm (finCongr witnessSt_dim0).symm := by
    rw [← witnessSt_schur₀_inv]; ext a b; simp
  ext a b
  rw [reindex_apply, submatrix_apply, SplitStaircaseForm.schurComplement_succ, hS₀_inv]
  have ha : a = 0 := Fin.eq_zero a
  have hb : b = 0 := Fin.eq_zero b
  subst ha; subst hb
  rw [Matrix.sub_apply, Matrix.mul_apply]
  simp only [Matrix.mul_apply, reindex_apply, submatrix_apply, Equiv.symm_symm]
  have hsum : ∀ (f : Fin (witnessSt.dims ⟨0, by rw [witnessSt_r]; omega⟩) → ℝ),
      (∑ x, f x) = ∑ x : Fin 2, f ((finCongr witnessSt_dim0).symm x) := fun f ↦
    (Equiv.sum_comp (finCongr witnessSt_dim0).symm f).symm
  simp_rw [hsum, Fin.sum_univ_two]
  rw [SplitStaircaseForm.S_blk_def]
  simp only [sigmaBlock_apply, reindex_apply, submatrix_apply, witnessSt_U, conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one, Equiv.symm_symm, of_apply]
  rw [witnessSt_equiv_1 _, witnessSt_equiv_0 _ 0, witnessSt_equiv_0 _ 1]
  norm_num [witnessS]

private lemma witnessSt_last_zero :
    sigmaBlock witnessSt.sBlk ⟨witnessSt.r - 1, by rw [witnessSt_r]; omega⟩
      ⟨witnessSt.r - 1, by rw [witnessSt_r]; omega⟩ = 0 := by
  ext a b
  have ha : a = (finCongr witnessSt_dim2).symm 0 :=
    (finCongr witnessSt_dim2).injective (Subsingleton.elim _ _)
  have hb : b = (finCongr witnessSt_dim2).symm 0 :=
    (finCongr witnessSt_dim2).injective (Subsingleton.elim _ _)
  rw [ha, hb, SplitStaircaseForm.S_blk_def]
  simp only [sigmaBlock_apply, reindex_apply, submatrix_apply, witnessSt_U, conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one, Equiv.symm_symm, Matrix.zero_apply]
  rw [witnessSt_equiv_2 _]
  rfl

/-- **Concrete `Fin 4` three-block singular staircase witness**: constructs a singular rank-2
positive semidefinite $H \in \mathbb{R}^{4 \times 4}$ and a nonzero skew-symmetric
$S \in \mathbb{R}^{4 \times 4}$ in three-block split staircase form ($r = 3$, `dims = ![2, 1, 1]`,
singular terminal block $S_{3,3} = 0$), verifying `SplitStaircaseForm`, positive definiteness of
`hermPart (st.schurComplement 0 _)` and `hermPart (st.schurComplement 1 _)`, singular $H + S$,
nullity $1$, and rank $3$ matching `nullity_add_eq_nullity_lastBlock` and
`rank_add_eq_lastBlock`. -/
theorem exists_singular_staircase_fin_four :
    ∃ (H S : Matrix (Fin 4) (Fin 4) ℝ) (st : SplitStaircaseForm H S) (hr : st.r = 3),
      H ≠ 0 ∧ H.PosSemidef ∧ ¬ IsUnit H ∧ S ≠ 0 ∧ S = -Sᴴ ∧
      (∀ i : Fin 3, st.dims (i.cast hr.symm) = ![2, 1, 1] i) ∧
      (hermPart (st.schurComplement 0 (by omega))).PosDef ∧
      (hermPart (st.schurComplement 1 (by omega))).PosDef ∧
      (∃ h1 : st.dims ⟨1, by omega⟩ = 1,
        (st.schurComplement 1 (by omega)).reindex (finCongr h1) (finCongr h1) =
          Matrix.of ![![2]]) ∧
      ¬ IsUnit (H + S) ∧
      Module.finrank ℝ (LinearMap.ker (H + S).mulVecLin) = 1 ∧
      (H + S).rank = 3 := by
  have hH_ne : witnessH ≠ 0 := by
    intro h
    have h0 : witnessH 0 0 = (0 : ℝ) := congr_fun (congr_fun h (0 : Fin 4)) (0 : Fin 4)
    norm_num [witnessH] at h0
  have hS_ne : witnessS ≠ 0 := by
    intro h
    have h0 : witnessS 0 1 = (0 : ℝ) := congr_fun (congr_fun h (0 : Fin 4)) (1 : Fin 4)
    norm_num [witnessS] at h0
  have hH_psd : witnessH.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg witnessH_herm fun x ↦ ?_
    have hq : star x ⬝ᵥ witnessH *ᵥ x = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
      simp [witnessH, dotProduct, mulVec, Fin.sum_univ_four]
      ring
    rw [hq]
    positivity
  have hH_not_unit : ¬ IsUnit witnessH := by
    intro hu
    have hdet : IsUnit witnessH.det := (Matrix.isUnit_iff_isUnit_det _).mp hu
    have hcol : witnessH *ᵥ ![0, 0, 0, (1 : ℝ)] = 0 := by
      ext i; fin_cases i <;> simp [witnessH, mulVec, dotProduct, Fin.sum_univ_four]
    have hz := Matrix.eq_zero_of_mulVec_eq_zero hdet.ne_zero hcol
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (congr_fun hz (3 : Fin 4))
  have hS₀_pd := witnessSt.posDef_hermPart_schurComplement 0 (by rw [witnessSt_r]; omega)
  have hS₁_pd := witnessSt.posDef_hermPart_schurComplement 1 (by rw [witnessSt_r]; omega)
  have hHS_not_unit : ¬ IsUnit (witnessH + witnessS) := by
    rw [witnessSt.isUnit_add_iff_isUnit_lastBlock, witnessSt_last_zero,
      Matrix.isUnit_iff_isUnit_det]
    have hne : Nonempty (Fin (witnessSt.dims ⟨witnessSt.r - 1, by rw [witnessSt_r]; omega⟩)) :=
      ⟨⟨0, by rw [witnessSt_dim2]; omega⟩⟩
    rw [@Matrix.det_zero _ _ _ _ _ hne]
    simp
  have hnull : Module.finrank ℝ (LinearMap.ker (witnessH + witnessS).mulVecLin) = 1 := by
    rw [witnessSt.nullity_add_eq_nullity_lastBlock, witnessSt_last_zero]
    have hker : LinearMap.ker (0 : Matrix (Fin (witnessSt.dims ⟨witnessSt.r - 1, by
        rw [witnessSt_r]; omega⟩)) (Fin (witnessSt.dims ⟨witnessSt.r - 1, by
        rw [witnessSt_r]; omega⟩)) ℝ).mulVecLin = ⊤ := by
      ext x; simp
    rw [hker, finrank_top, Module.finrank_fin_fun]
    exact witnessSt_dim2
  have hrank : (witnessH + witnessS).rank = 3 := by
    have hr := witnessSt.rank_add_eq_lastBlock
    rw [witnessSt_last_zero, rank_zero, witnessSt_dim2] at hr
    omega
  refine ⟨witnessH, witnessS, witnessSt, witnessSt_r, hH_ne, hH_psd, hH_not_unit, hS_ne,
    witnessS_skew, ?_, hS₀_pd, hS₁_pd, ⟨witnessSt_dim1, witnessSt_schur₁⟩, hHS_not_unit,
    hnull, hrank⟩
  intro i; fin_cases i <;> rfl

end ConcreteWitnessFinFour

end Papers.arxiv_2111_05616
