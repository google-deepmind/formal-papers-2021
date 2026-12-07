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

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Papers.arxiv_2111_05616.Defs
public import Papers.arxiv_2111_05616.SplitStaircase

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Cauchy Interlacing and Successive Schur Complement Reduction

Section 4.1--4.2 Cauchy eigenvalue interlacing and successive Schur complement reduction (Lemma 3)
for Candan Güdücü, Jörg Liesen, Volker Mehrmann, and Daniel B. Szyld,
*On Non-Hermitian Positive (Semi)Definite Linear Algebraic Systems Arising from Dissipative
Hamiltonian DAEs* (`arXiv:2111.05616v3`), proved under standard Lean axioms on top of
`SplitStaircaseForm`:

1. **Cauchy interlacing step**: isometric row projection `projLeft` ($[I\; 0]$), eigenvalue
   interlacing `interlaces_projLeft_compression`, and positive definiteness
   `posDef_projLeft_compression` of compressed Hermitian positive definite matrices.
2. **Block elimination shears and single-step Schur positivity**: `hermPart_schurStep_eq`,
   `posDef_hermPart_schurStep`, `sigmaBlockTransvection`, `IsUnitBlockLowerTriangular`, and
   `IsUnitBlockUpperTriangular`.
3. **Successive Schur complement reduction (Lemma 3)**:
   `SplitStaircaseForm.schurComplement`, `SplitStaircaseForm.posDef_hermPart_schurComplement`,
   `SplitStaircaseForm.isUnit_schurComplement`, `SplitStaircaseForm.schurBlockDiag`,
   `SplitStaircaseForm.exists_blockDiag_schurReduction`,
   `SplitStaircaseForm.isUnit_add_iff_isUnit_lastBlock`, `SplitStaircaseForm.kerEquivLastBlock`,
   `SplitStaircaseForm.nullity_add_eq_nullity_lastBlock`, and
   `SplitStaircaseForm.rank_add_eq_lastBlock`.

## Source correspondence

- `glms.tex`:
  - Section 4, Cauchy interlacing step and Lemma 3, lines 580--644.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped Matrix InnerProductSpace MatrixOrder ComplexOrder

namespace Papers.arxiv_2111_05616

/-! ### 1. Cauchy interlacing step and successive Schur complement reduction -/

section CauchyAndSchur
variable {𝕜 : Type*} [RCLike 𝕜]

private lemma unitary_conjTranspose_mul_self {k : ℕ} (U : unitaryGroup (Fin k) 𝕜) :
    (U : Matrix (Fin k) (Fin k) 𝕜)ᴴ * (U : Matrix (Fin k) (Fin k) 𝕜) = 1 := by
  simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self U

private lemma unitary_mul_conjTranspose_self {k : ℕ} (U : unitaryGroup (Fin k) 𝕜) :
    (U : Matrix (Fin k) (Fin k) 𝕜) * (U : Matrix (Fin k) (Fin k) 𝕜)ᴴ = 1 := by
  simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self U

/-- Isometric row projection $[I_{m_1}\; 0] \in \mathbb{K}^{m_1 \times m_0}$ for $m_1 \le m_0$. -/
def projLeft {m₁ m₀ : ℕ} (hle : m₁ ≤ m₀) : Matrix (Fin m₁) (Fin m₀) 𝕜 :=
  Matrix.of fun a b ↦ if Fin.castLE hle a = b then 1 else 0

/-- Definitional formula for `projLeft`. -/
theorem projLeft_def {m₁ m₀ : ℕ} (hle : m₁ ≤ m₀) :
    projLeft (𝕜 := 𝕜) hle = Matrix.of fun a b ↦ if Fin.castLE hle a = b then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `projLeft`. -/
@[simp, grind =]
theorem projLeft_apply {m₁ m₀ : ℕ} (hle : m₁ ≤ m₀) (a : Fin m₁) (b : Fin m₀) :
    projLeft (𝕜 := 𝕜) hle a b = if a.1 = b.1 then 1 else 0 := by
  simp [projLeft_def, Fin.ext_iff]

/-- Row-orthonormality $[I\; 0][I\; 0]^* = I_{m_1}$ of `projLeft`. -/
theorem projLeft_mul_conjTranspose {m₁ m₀ : ℕ} (hle : m₁ ≤ m₀) :
    projLeft (𝕜 := 𝕜) hle * (projLeft (𝕜 := 𝕜) hle)ᴴ = 1 := by
  ext a c; rw [Matrix.mul_apply]; simp only [projLeft_def, conjTranspose_apply, of_apply]
  have hsum : ∑ b : Fin m₀,
      (if Fin.castLE hle a = b then (1 : 𝕜) else 0) *
        star (if Fin.castLE hle c = b then (1 : 𝕜) else 0) =
      star (if Fin.castLE hle c = Fin.castLE hle a then (1 : 𝕜) else 0) := by
    rw [Finset.sum_eq_single (Fin.castLE hle a)]
    · simp
    · intro b _ hba; simp [Ne.symm hba]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hsum]
  by_cases hac : a = c
  · subst hac; simp
  · have hne : Fin.castLE hle c ≠ Fin.castLE hle a :=
      fun h ↦ hac ((Fin.castLE_injective hle h).symm)
    simp [hne, hac]

/-- Left multiplication of `projLeft hle` by `Sigma_mat` realizes $[\Sigma\; 0]$. -/
theorem mul_projLeft_eq_of {m₁ m₀ : ℕ} (hle : m₁ ≤ m₀) (Sigma_mat : Matrix (Fin m₁) (Fin m₁) 𝕜) :
    Sigma_mat * projLeft (𝕜 := 𝕜) hle =
      Matrix.of fun a b ↦ if hb : b.1 < m₁ then Sigma_mat a ⟨b.1, hb⟩ else 0 := by
  ext a b; rw [Matrix.mul_apply]; simp only [projLeft_apply, of_apply]
  by_cases hb : b.1 < m₁
  · simp only [hb, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨b.1, hb⟩]
    · simp
    · intro c _ hcb; simp [show c.1 ≠ b.1 from fun h ↦ hcb (Fin.ext h)]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [hb, ↓reduceDIte]
    exact Finset.sum_eq_zero fun c _ ↦ by simp [show c.1 ≠ b.1 by omega]

/-- Hermiticity of the principal compression $[I\; 0] \widehat{H} [I\; 0]^*$. -/
theorem isHermitian_projLeft_compression {m₁ m₀ : ℕ} (hle : m₁ ≤ m₀)
    {H_hat : Matrix (Fin m₀) (Fin m₀) 𝕜} (hH : H_hat.IsHermitian) :
    (projLeft (𝕜 := 𝕜) hle * H_hat * (projLeft (𝕜 := 𝕜) hle)ᴴ).IsHermitian := by
  simpa [conjTranspose_conjTranspose] using
    isHermitian_conjTranspose_mul_mul (projLeft (𝕜 := 𝕜) hle)ᴴ hH

/-- **Cauchy eigenvalue interlacing** for $[I\; 0] \widehat{H} [I\; 0]^*$. -/
theorem interlaces_projLeft_compression {m₁ m₀ : ℕ} (hle : m₁ ≤ m₀)
    {H_hat : Matrix (Fin m₀) (Fin m₀) 𝕜} (hH : H_hat.IsHermitian) :
    Matrix.Interlaces (isHermitian_projLeft_compression hle hH) hH := by
  have hiso : ((projLeft (𝕜 := 𝕜) hle)ᴴ)ᴴ * (projLeft (𝕜 := 𝕜) hle)ᴴ = 1 := by
    rw [conjTranspose_conjTranspose]; exact projLeft_mul_conjTranspose hle
  have h1 := Matrix.Interlaces.conjTranspose_mul_mul hH hiso
  have heq : (projLeft (𝕜 := 𝕜) hle)ᴴᴴ * H_hat * (projLeft (𝕜 := 𝕜) hle)ᴴ =
      projLeft (𝕜 := 𝕜) hle * H_hat * (projLeft (𝕜 := 𝕜) hle)ᴴ := by
    rw [conjTranspose_conjTranspose]
  rcases h1 with ⟨hcard, hbound⟩
  refine ⟨hcard, fun i ↦ ?_⟩
  have heig : (isHermitian_conjTranspose_mul_mul (projLeft (𝕜 := 𝕜) hle)ᴴ hH).eigenvaluesInc =
      (isHermitian_projLeft_compression hle hH).eigenvaluesInc :=
    Matrix.IsHermitian.eigenvaluesInc_congr heq _ _
  simpa only [heig] using hbound i

/-- Positive definiteness of $[I\; 0] \widehat{H} [I\; 0]^*$ deduced from Cauchy interlacing. -/
theorem posDef_projLeft_compression {m₁ m₀ : ℕ} (hle : m₁ ≤ m₀)
    {H_hat : Matrix (Fin m₀) (Fin m₀) 𝕜} (hH : H_hat.PosDef) :
    (projLeft (𝕜 := 𝕜) hle * H_hat * (projLeft (𝕜 := 𝕜) hle)ᴴ).PosDef := by
  have hB : (projLeft (𝕜 := 𝕜) hle * H_hat * (projLeft (𝕜 := 𝕜) hle)ᴴ).IsHermitian :=
    isHermitian_projLeft_compression hle hH.isHermitian
  have hint := interlaces_projLeft_compression hle hH.isHermitian
  rw [hB.posDef_iff_eigenvalues_pos]; intro i
  let eqv : Fin (Fintype.card (Fin m₁)) ≃ Fin m₁ :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m₁)))
  let j : Fin (Fintype.card (Fin m₁)) := (eqv.symm i).rev
  have hj_eq : hB.eigenvaluesInc j = hB.eigenvalues i := by
    rw [IsHermitian.eigenvaluesInc_def, Fin.rev_rev,
      ← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hB, Equiv.apply_symm_apply]
  have hlow := hint.le_eigenvaluesInc j
  have hH_pos : 0 < hH.isHermitian.eigenvaluesInc (Fin.castLE hint.card_le j) := by
    rw [IsHermitian.eigenvaluesInc_def,
      ← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hH.isHermitian]
    exact hH.eigenvalues_pos _
  linarith

/-- Explicit Hermitian-part formula for a single staircase Schur complement step
$S_{\mathrm{diag}} - B_{21} A_k^{-1} B_{12}$ when $S_{\mathrm{diag}} = -S_{\mathrm{diag}}^*$,
$B_{21} = \Sigma [I\; 0]$, and $B_{12} = -B_{21}^*$. -/
theorem hermPart_schurStep_eq {m₁ m₀ : ℕ} (hle : m₁ ≤ m₀) (A_k : Matrix (Fin m₀) (Fin m₀) 𝕜)
    {S_diag Sigma_mat : Matrix (Fin m₁) (Fin m₁) 𝕜} (hS_diag : S_diag = -S_diagᴴ)
    {B₂₁ : Matrix (Fin m₁) (Fin m₀) 𝕜} {B₁₂ : Matrix (Fin m₀) (Fin m₁) 𝕜}
    (hB₂₁ : B₂₁ = Sigma_mat * projLeft (𝕜 := 𝕜) hle) (hB₁₂ : B₁₂ = -B₂₁ᴴ) :
    hermPart (S_diag - B₂₁ * A_k⁻¹ * B₁₂) =
      Sigma_mat * (projLeft (𝕜 := 𝕜) hle * hermPart A_k⁻¹ * (projLeft (𝕜 := 𝕜) hle)ᴴ) *
        Sigma_matᴴ := by
  let H_hat := hermPart A_k⁻¹; let S_hat := skewPart A_k⁻¹
  have hinv_split : A_k⁻¹ = H_hat + S_hat := (hermPart_add_skewPart A_k⁻¹).symm
  have hdecomp : S_diag - B₂₁ * A_k⁻¹ * B₁₂ =
      (B₂₁ * H_hat * B₂₁ᴴ) + (S_diag + B₂₁ * S_hat * B₂₁ᴴ) := by
    rw [hB₁₂, hinv_split, Matrix.mul_neg, sub_neg_eq_add, Matrix.mul_add, Matrix.add_mul]; abel
  have hHerm : (B₂₁ * H_hat * B₂₁ᴴ).IsHermitian := by
    simpa [conjTranspose_conjTranspose] using
      isHermitian_conjTranspose_mul_mul B₂₁ᴴ (isHermitian_hermPart A_k⁻¹)
  have hSkew : S_diag + B₂₁ * S_hat * B₂₁ᴴ = -(S_diag + B₂₁ * S_hat * B₂₁ᴴ)ᴴ := by
    have hS_hat : S_hat = -S_hatᴴ := skewPart_eq_neg_conjTranspose A_k⁻¹
    rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      neg_add]
    conv_lhs => rw [hS_diag, hS_hat]
    simp [Matrix.mul_assoc]
  rw [hdecomp, hermPart_add_of_isHermitian_of_skew hHerm hSkew, hB₂₁]
  simp [H_hat, conjTranspose_mul, Matrix.mul_assoc]

/-- Single-step staircase Schur positivity: if $\mathrm{hermPart}(A_k) > 0$,
$S_{\mathrm{diag}} = -S_{\mathrm{diag}}^*$, $\Sigma$ is nonsingular, $B_{21} = \Sigma [I\; 0]$,
and $B_{12} = -B_{21}^*$, then $A_k$ is nonsingular, $\mathrm{hermPart}(A_k^{-1}) > 0$, and
$\mathrm{hermPart}(S_{\mathrm{diag}} - B_{21} A_k^{-1} B_{12}) > 0$. -/
theorem posDef_hermPart_schurStep {m₁ m₀ : ℕ} (hle : m₁ ≤ m₀)
    {A_k : Matrix (Fin m₀) (Fin m₀) 𝕜} (hA_k : (hermPart A_k).PosDef)
    {S_diag Sigma_mat : Matrix (Fin m₁) (Fin m₁) 𝕜} (hS_diag : S_diag = -S_diagᴴ)
    (hSigma : IsUnit Sigma_mat)
    {B₂₁ : Matrix (Fin m₁) (Fin m₀) 𝕜} {B₁₂ : Matrix (Fin m₀) (Fin m₁) 𝕜}
    (hB₂₁ : B₂₁ = Sigma_mat * projLeft (𝕜 := 𝕜) hle) (hB₁₂ : B₁₂ = -B₂₁ᴴ) :
    IsUnit A_k ∧ (hermPart A_k⁻¹).PosDef ∧
      (hermPart (S_diag - B₂₁ * A_k⁻¹ * B₁₂)).PosDef := by
  have hA_unit : IsUnit A_k := isUnit_of_posDef_hermPart hA_k
  have hA_inv_pd : (hermPart A_k⁻¹).PosDef := posDef_hermPart_inv hA_k
  refine ⟨hA_unit, hA_inv_pd, ?_⟩
  rw [hermPart_schurStep_eq hle A_k hS_diag hB₂₁ hB₁₂]
  have hmid := posDef_projLeft_compression hle hA_inv_pd
  have hSigma_adj_unit : IsUnit Sigma_matᴴ := by
    rw [Matrix.isUnit_iff_isUnit_det, det_conjTranspose]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hSigma).star
  have hSigma_inj : Function.Injective Sigma_matᴴ.mulVec := by
    rcases isUnit_iff_exists.mp hSigma_adj_unit with ⟨G, _, hGS⟩
    intro x y hxy; simpa [mulVec_mulVec, hGS] using congr_arg (G *ᵥ ·) hxy
  simpa [conjTranspose_conjTranspose] using hmid.conjTranspose_mul_mul_same hSigma_inj

private def singleBlock {r : ℕ} {dims : Fin r → ℕ}
    (i₀ j₀ : Fin r) (X : Matrix (Fin (dims i₀)) (Fin (dims j₀)) 𝕜) :
    Matrix (SigmaBlockIdx dims) (SigmaBlockIdx dims) 𝕜 :=
  Matrix.of fun ⟨i, a⟩ ⟨j, b⟩ ↦
    if hi : i = i₀ then if hj : j = j₀ then X (hi ▸ a) (hj ▸ b) else 0 else 0

private lemma sigmaBlock_singleBlock_same {r : ℕ} {dims : Fin r → ℕ}
    (i₀ j₀ : Fin r) (X : Matrix (Fin (dims i₀)) (Fin (dims j₀)) 𝕜) :
    sigmaBlock (singleBlock i₀ j₀ X) i₀ j₀ = X := by
  ext a b; simp [singleBlock]

private lemma sigmaBlock_singleBlock_of_ne {r : ℕ} {dims : Fin r → ℕ}
    {i₀ j₀ i j : Fin r} (hor : i ≠ i₀ ∨ j ≠ j₀) (X : Matrix (Fin (dims i₀)) (Fin (dims j₀)) 𝕜) :
    sigmaBlock (singleBlock i₀ j₀ X) i j = 0 := by
  ext a b
  rcases hor with hi | hj
  · simp [singleBlock, hi]
  · simp [singleBlock, hj]

private lemma singleBlock_add {r : ℕ} {dims : Fin r → ℕ} (i₀ j₀ : Fin r)
    (X Y : Matrix (Fin (dims i₀)) (Fin (dims j₀)) 𝕜) :
    singleBlock i₀ j₀ (X + Y) = singleBlock i₀ j₀ X + singleBlock i₀ j₀ Y := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hi : i = i₀
  · subst hi; by_cases hj : j = j₀
    · subst hj; simp [singleBlock]
    · simp [singleBlock, hj]
  · simp [singleBlock, hi]

private lemma singleBlock_zero {r : ℕ} {dims : Fin r → ℕ} (i₀ j₀ : Fin r) :
    singleBlock i₀ j₀ (0 : Matrix (Fin (dims i₀)) (Fin (dims j₀)) 𝕜) = 0 := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp [singleBlock]

private lemma singleBlock_mul_singleBlock_same {r : ℕ} {dims : Fin r → ℕ}
    (i₀ k₀ j₀ : Fin r) (X : Matrix (Fin (dims i₀)) (Fin (dims k₀)) 𝕜)
    (Y : Matrix (Fin (dims k₀)) (Fin (dims j₀)) 𝕜) :
    singleBlock i₀ k₀ X * singleBlock k₀ j₀ Y = singleBlock i₀ j₀ (X * Y) := by
  apply sigmaBlock_ext; intro i j; rw [sigmaBlock_mul]
  by_cases hi : i = i₀
  · subst hi; by_cases hj : j = j₀
    · subst hj
      rw [sigmaBlock_singleBlock_same, Finset.sum_eq_single k₀]
      · rw [sigmaBlock_singleBlock_same, sigmaBlock_singleBlock_same]
      · intro l _ hlk; rw [sigmaBlock_singleBlock_of_ne (Or.inr hlk) X, Matrix.zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [sigmaBlock_singleBlock_of_ne (Or.inr hj)]
      exact Finset.sum_eq_zero fun l _ ↦ by
        rw [sigmaBlock_singleBlock_of_ne (Or.inr hj) Y, Matrix.mul_zero]
  · rw [sigmaBlock_singleBlock_of_ne (Or.inl hi)]
    exact Finset.sum_eq_zero fun l _ ↦ by
      rw [sigmaBlock_singleBlock_of_ne (Or.inl hi) X, Matrix.zero_mul]

private lemma singleBlock_mul_singleBlock_of_ne {r : ℕ} {dims : Fin r → ℕ}
    {i₀ k₀ k₁ j₀ : Fin r} (hk : k₀ ≠ k₁) (X : Matrix (Fin (dims i₀)) (Fin (dims k₀)) 𝕜)
    (Y : Matrix (Fin (dims k₁)) (Fin (dims j₀)) 𝕜) :
    singleBlock i₀ k₀ X * singleBlock k₁ j₀ Y = 0 := by
  apply sigmaBlock_ext; intro i j; rw [sigmaBlock_mul, sigmaBlock_zero]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hlk : l = k₀
  · subst hlk; rw [sigmaBlock_singleBlock_of_ne (Or.inl hk) Y, Matrix.mul_zero]
  · rw [sigmaBlock_singleBlock_of_ne (Or.inr hlk) X, Matrix.zero_mul]

private lemma singleBlock_mul_of_row_isolated {r : ℕ} {dims : Fin r → ℕ}
    {k i₀ : Fin r} (X : Matrix (Fin (dims k)) (Fin (dims i₀)) 𝕜)
    {M : Matrix (SigmaBlockIdx dims) (SigmaBlockIdx dims) 𝕜}
    (hrow : ∀ j : Fin r, j ≠ i₀ → sigmaBlock M i₀ j = 0) :
    singleBlock k i₀ X * M = singleBlock k i₀ (X * sigmaBlock M i₀ i₀) := by
  apply sigmaBlock_ext; intro i j; rw [sigmaBlock_mul]
  by_cases hik : i = k
  · subst hik
    rw [Finset.sum_eq_single i₀]
    · rw [sigmaBlock_singleBlock_same]
      by_cases hj : j = i₀
      · subst hj; rw [sigmaBlock_singleBlock_same]
      · rw [hrow j hj, Matrix.mul_zero, sigmaBlock_singleBlock_of_ne (Or.inr hj)]
    · intro l _ hl; rw [sigmaBlock_singleBlock_of_ne (Or.inr hl) X, Matrix.zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [sigmaBlock_singleBlock_of_ne (Or.inl hik)]
    exact Finset.sum_eq_zero fun l _ ↦ by
      rw [sigmaBlock_singleBlock_of_ne (Or.inl hik) X, Matrix.zero_mul]

private lemma mul_singleBlock_of_col_isolated {r : ℕ} {dims : Fin r → ℕ}
    {i₀ k : Fin r} (Y : Matrix (Fin (dims i₀)) (Fin (dims k)) 𝕜)
    {M : Matrix (SigmaBlockIdx dims) (SigmaBlockIdx dims) 𝕜}
    (hcol : ∀ i : Fin r, i ≠ i₀ → sigmaBlock M i i₀ = 0) :
    M * singleBlock i₀ k Y = singleBlock i₀ k (sigmaBlock M i₀ i₀ * Y) := by
  apply sigmaBlock_ext; intro i j; rw [sigmaBlock_mul]
  by_cases hjk : j = k
  · subst hjk
    rw [Finset.sum_eq_single i₀]
    · rw [sigmaBlock_singleBlock_same]
      by_cases hi : i = i₀
      · subst hi; rw [sigmaBlock_singleBlock_same]
      · rw [hcol i hi, Matrix.zero_mul, sigmaBlock_singleBlock_of_ne (Or.inl hi)]
    · intro l _ hl; rw [sigmaBlock_singleBlock_of_ne (Or.inl hl) Y, Matrix.mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [sigmaBlock_singleBlock_of_ne (Or.inr hjk)]
    exact Finset.sum_eq_zero fun l _ ↦ by
      rw [sigmaBlock_singleBlock_of_ne (Or.inr hjk) Y, Matrix.mul_zero]

/-- Elementary block transvection $I + E_{i_0, j_0}(X)$ on `SigmaBlockIdx dims`. -/
def sigmaBlockTransvection {r : ℕ} {dims : Fin r → ℕ}
    (i₀ j₀ : Fin r) (X : Matrix (Fin (dims i₀)) (Fin (dims j₀)) 𝕜) :
    Matrix (SigmaBlockIdx dims) (SigmaBlockIdx dims) 𝕜 :=
  1 + Matrix.of fun ⟨i, a⟩ ⟨j, b⟩ ↦
    if hi : i = i₀ then if hj : j = j₀ then X (hi ▸ a) (hj ▸ b) else 0 else 0

/-- Definitional formula for `sigmaBlockTransvection`. -/
theorem sigmaBlockTransvection_def {r : ℕ} {dims : Fin r → ℕ}
    (i₀ j₀ : Fin r) (X : Matrix (Fin (dims i₀)) (Fin (dims j₀)) 𝕜) :
    sigmaBlockTransvection i₀ j₀ X =
      1 + Matrix.of fun ⟨i, a⟩ ⟨j, b⟩ ↦
        if hi : i = i₀ then if hj : j = j₀ then X (hi ▸ a) (hj ▸ b) else 0 else 0 := by
  rfl

private lemma sigmaBlockTransvection_eq_one_add {r : ℕ} {dims : Fin r → ℕ}
    (i₀ j₀ : Fin r) (X : Matrix (Fin (dims i₀)) (Fin (dims j₀)) 𝕜) :
    sigmaBlockTransvection i₀ j₀ X = 1 + singleBlock i₀ j₀ X := rfl

/-- Product of two elementary block transvections at `(i₀, j₀)` (`i₀ ≠ j₀`) adds their blocks. -/
theorem sigmaBlockTransvection_mul_same {r : ℕ} {dims : Fin r → ℕ}
    {i₀ j₀ : Fin r} (hne : i₀ ≠ j₀) (X Y : Matrix (Fin (dims i₀)) (Fin (dims j₀)) 𝕜) :
    sigmaBlockTransvection i₀ j₀ X * sigmaBlockTransvection i₀ j₀ Y =
      sigmaBlockTransvection i₀ j₀ (X + Y) := by
  simp only [sigmaBlockTransvection_eq_one_add, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, Matrix.one_mul, singleBlock_mul_singleBlock_of_ne hne.symm, add_zero,
    add_assoc, singleBlock_add]

/-- The inverse of an elementary block transvection `sigmaBlockTransvection i₀ j₀ X` (`i₀ ≠ j₀`)
is obtained by negating the off-diagonal block `X`. -/
theorem sigmaBlockTransvection_mul_neg {r : ℕ} {dims : Fin r → ℕ}
    {i₀ j₀ : Fin r} (hne : i₀ ≠ j₀) (X : Matrix (Fin (dims i₀)) (Fin (dims j₀)) 𝕜) :
    sigmaBlockTransvection i₀ j₀ X * sigmaBlockTransvection i₀ j₀ (-X) = 1 ∧
      sigmaBlockTransvection i₀ j₀ (-X) * sigmaBlockTransvection i₀ j₀ X = 1 := by
  have hz : sigmaBlockTransvection i₀ j₀ (0 : Matrix (Fin (dims i₀)) (Fin (dims j₀)) 𝕜) = 1 := by
    rw [sigmaBlockTransvection_eq_one_add, singleBlock_zero, add_zero]
  rw [sigmaBlockTransvection_mul_same hne, sigmaBlockTransvection_mul_same hne,
    add_neg_cancel, neg_add_cancel, hz]
  exact ⟨rfl, rfl⟩

/-- Every elementary block transvection `sigmaBlockTransvection i₀ j₀ X` (`i₀ ≠ j₀`) is a unit. -/
theorem isUnit_sigmaBlockTransvection {r : ℕ} {dims : Fin r → ℕ}
    {i₀ j₀ : Fin r} (hne : i₀ ≠ j₀) (X : Matrix (Fin (dims i₀)) (Fin (dims j₀)) 𝕜) :
    IsUnit (sigmaBlockTransvection i₀ j₀ X) :=
  isUnit_iff_exists.mpr ⟨sigmaBlockTransvection i₀ j₀ (-X), sigmaBlockTransvection_mul_neg hne X⟩

/-- Predicate for unit-block-lower-triangular matrices on `SigmaBlockIdx dims`. -/
def IsUnitBlockLowerTriangular {r : ℕ} {dims : Fin r → ℕ}
    (L : Matrix (SigmaBlockIdx dims) (SigmaBlockIdx dims) 𝕜) : Prop :=
  (∀ i : Fin r, sigmaBlock L i i = 1) ∧ (∀ i j : Fin r, i < j → sigmaBlock L i j = 0)

/-- Definitional formula for `IsUnitBlockLowerTriangular`. -/
theorem isUnitBlockLowerTriangular_def {r : ℕ} {dims : Fin r → ℕ}
    (L : Matrix (SigmaBlockIdx dims) (SigmaBlockIdx dims) 𝕜) :
    IsUnitBlockLowerTriangular L ↔
      (∀ i : Fin r, sigmaBlock L i i = 1) ∧ (∀ i j : Fin r, i < j → sigmaBlock L i j = 0) := by
  rfl

/-- Simplification characterization of `IsUnitBlockLowerTriangular`. -/
@[simp, grind =]
theorem isUnitBlockLowerTriangular_iff {r : ℕ} {dims : Fin r → ℕ}
    (L : Matrix (SigmaBlockIdx dims) (SigmaBlockIdx dims) 𝕜) :
    IsUnitBlockLowerTriangular L ↔
      (∀ i : Fin r, sigmaBlock L i i = 1) ∧ (∀ i j : Fin r, i < j → sigmaBlock L i j = 0) := by
  rfl

/-- Predicate for unit-block-upper-triangular matrices on `SigmaBlockIdx dims`. -/
def IsUnitBlockUpperTriangular {r : ℕ} {dims : Fin r → ℕ}
    (R : Matrix (SigmaBlockIdx dims) (SigmaBlockIdx dims) 𝕜) : Prop :=
  (∀ i : Fin r, sigmaBlock R i i = 1) ∧ (∀ i j : Fin r, j < i → sigmaBlock R i j = 0)

/-- Definitional formula for `IsUnitBlockUpperTriangular`. -/
theorem isUnitBlockUpperTriangular_def {r : ℕ} {dims : Fin r → ℕ}
    (R : Matrix (SigmaBlockIdx dims) (SigmaBlockIdx dims) 𝕜) :
    IsUnitBlockUpperTriangular R ↔
      (∀ i : Fin r, sigmaBlock R i i = 1) ∧ (∀ i j : Fin r, j < i → sigmaBlock R i j = 0) := by
  rfl

/-- Simplification characterization of `IsUnitBlockUpperTriangular`. -/
@[simp, grind =]
theorem isUnitBlockUpperTriangular_iff {r : ℕ} {dims : Fin r → ℕ}
    (R : Matrix (SigmaBlockIdx dims) (SigmaBlockIdx dims) 𝕜) :
    IsUnitBlockUpperTriangular R ↔
      (∀ i : Fin r, sigmaBlock R i i = 1) ∧ (∀ i j : Fin r, j < i → sigmaBlock R i j = 0) := by
  rfl

private lemma isUnitBlockLowerTriangular_one {r : ℕ} {dims : Fin r → ℕ} :
    IsUnitBlockLowerTriangular (1 : Matrix (SigmaBlockIdx dims) (SigmaBlockIdx dims) 𝕜) := by
  rw [← sigmaBlockDiag_one]
  exact ⟨fun i ↦ sigmaBlock_sigmaBlockDiag_same _ i,
    fun i j hij ↦ sigmaBlock_sigmaBlockDiag_of_ne _ (ne_of_lt hij)⟩

private lemma isUnitBlockUpperTriangular_one {r : ℕ} {dims : Fin r → ℕ} :
    IsUnitBlockUpperTriangular (1 : Matrix (SigmaBlockIdx dims) (SigmaBlockIdx dims) 𝕜) := by
  rw [← sigmaBlockDiag_one]
  exact ⟨fun i ↦ sigmaBlock_sigmaBlockDiag_same _ i,
    fun i j hij ↦ sigmaBlock_sigmaBlockDiag_of_ne _ (ne_of_gt hij)⟩

private lemma isUnitBlockLowerTriangular_transvection {r : ℕ} {dims : Fin r → ℕ}
    {i₀ j₀ : Fin r} (hlt : j₀ < i₀) (X : Matrix (Fin (dims i₀)) (Fin (dims j₀)) 𝕜) :
    IsUnitBlockLowerTriangular (sigmaBlockTransvection i₀ j₀ X) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [sigmaBlockTransvection_eq_one_add, sigmaBlock_add, ← sigmaBlockDiag_one,
      sigmaBlock_sigmaBlockDiag_same,
      sigmaBlock_singleBlock_of_ne (if h : i = i₀ then Or.inr (h ▸ ne_of_gt hlt) else Or.inl h),
      add_zero]
  · rw [sigmaBlockTransvection_eq_one_add, sigmaBlock_add, ← sigmaBlockDiag_one,
      sigmaBlock_sigmaBlockDiag_of_ne _ (ne_of_lt hij),
      sigmaBlock_singleBlock_of_ne
        (if h : i = i₀ then Or.inr (ne_of_gt (lt_trans hlt (h ▸ hij))) else Or.inl h),
      add_zero]

private lemma isUnitBlockUpperTriangular_transvection {r : ℕ} {dims : Fin r → ℕ}
    {i₀ j₀ : Fin r} (hlt : i₀ < j₀) (X : Matrix (Fin (dims i₀)) (Fin (dims j₀)) 𝕜) :
    IsUnitBlockUpperTriangular (sigmaBlockTransvection i₀ j₀ X) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [sigmaBlockTransvection_eq_one_add, sigmaBlock_add, ← sigmaBlockDiag_one,
      sigmaBlock_sigmaBlockDiag_same,
      sigmaBlock_singleBlock_of_ne (if h : i = i₀ then Or.inr (h ▸ ne_of_lt hlt) else Or.inl h),
      add_zero]
  · rw [sigmaBlockTransvection_eq_one_add, sigmaBlock_add, ← sigmaBlockDiag_one,
      sigmaBlock_sigmaBlockDiag_of_ne _ (ne_of_gt hij),
      sigmaBlock_singleBlock_of_ne
        (if h : i = i₀ then Or.inr (ne_of_lt (lt_trans (h ▸ hij) hlt)) else Or.inl h),
      add_zero]

private lemma isUnitBlockLowerTriangular_mul {r : ℕ} {dims : Fin r → ℕ}
    {L₁ L₂ : Matrix (SigmaBlockIdx dims) (SigmaBlockIdx dims) 𝕜}
    (h₁ : IsUnitBlockLowerTriangular L₁) (h₂ : IsUnitBlockLowerTriangular L₂) :
    IsUnitBlockLowerTriangular (L₁ * L₂) := by
  rcases h₁ with ⟨hd₁, ho₁⟩; rcases h₂ with ⟨hd₂, ho₂⟩
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [sigmaBlock_mul, Finset.sum_eq_single i]
    · rw [hd₁ i, hd₂ i, Matrix.mul_one]
    · intro l _ hli
      rcases lt_or_gt_of_ne hli with hlt | hgt
      · rw [ho₂ l i hlt, Matrix.mul_zero]
      · rw [ho₁ i l hgt, Matrix.zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  · rw [sigmaBlock_mul]; refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hil : i < l
    · rw [ho₁ i l hil, Matrix.zero_mul]
    · rw [ho₂ l j (lt_of_le_of_lt (not_lt.mp hil) hij), Matrix.mul_zero]

private lemma isUnitBlockUpperTriangular_mul {r : ℕ} {dims : Fin r → ℕ}
    {R₁ R₂ : Matrix (SigmaBlockIdx dims) (SigmaBlockIdx dims) 𝕜}
    (h₁ : IsUnitBlockUpperTriangular R₁) (h₂ : IsUnitBlockUpperTriangular R₂) :
    IsUnitBlockUpperTriangular (R₁ * R₂) := by
  rcases h₁ with ⟨hd₁, ho₁⟩; rcases h₂ with ⟨hd₂, ho₂⟩
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [sigmaBlock_mul, Finset.sum_eq_single i]
    · rw [hd₁ i, hd₂ i, Matrix.mul_one]
    · intro l _ hli
      rcases lt_or_gt_of_ne hli with hlt | hgt
      · rw [ho₁ i l hlt, Matrix.zero_mul]
      · rw [ho₂ l i hgt, Matrix.mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  · rw [sigmaBlock_mul]; refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hli : l < i
    · rw [ho₁ i l hli, Matrix.zero_mul]
    · rw [ho₂ l j (lt_of_lt_of_le hij (not_lt.mp hli)), Matrix.mul_zero]

end CauchyAndSchur

namespace SplitStaircaseForm
variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] {H S : Matrix (Fin n) (Fin n) 𝕜}

/-- Successive Schur complement sequence $\mathcal{S}_0 = H_{11} + S_{11}$ (`\widehat{A}_{11}`)
and $\mathcal{S}_{k+1} = S_{k+2, k+2} - S_{k+2, k+1} \mathcal{S}_k^{-1} S_{k+1, k+2}$ for
$k + 1 < r$. -/
noncomputable def schurComplement (st : SplitStaircaseForm H S) :
    (k : ℕ) → (hk : k + 1 < st.r) →
      Matrix (Fin (st.dims ⟨k, Nat.lt_of_succ_lt hk⟩))
        (Fin (st.dims ⟨k, Nat.lt_of_succ_lt hk⟩)) 𝕜
  | 0, hk =>
    sigmaBlock st.hBlk ⟨0, Nat.lt_of_succ_lt hk⟩ ⟨0, Nat.lt_of_succ_lt hk⟩ +
      sigmaBlock st.sBlk ⟨0, Nat.lt_of_succ_lt hk⟩ ⟨0, Nat.lt_of_succ_lt hk⟩
  | k + 1, hk =>
    let hk0 : k + 1 < st.r := Nat.lt_trans (Nat.lt_succ_self _) hk
    let hk1 : k < st.r := Nat.lt_of_succ_lt hk0
    sigmaBlock st.sBlk ⟨k + 1, hk0⟩ ⟨k + 1, hk0⟩ -
      sigmaBlock st.sBlk ⟨k + 1, hk0⟩ ⟨k, hk1⟩ *
        (st.schurComplement k hk0)⁻¹ *
        sigmaBlock st.sBlk ⟨k, hk1⟩ ⟨k + 1, hk0⟩

/-- Initial Schur block `st.schurComplement 0` equals $H_{11} + S_{11}$. -/
@[simp, grind =]
theorem schurComplement_zero (st : SplitStaircaseForm H S) (hk : 0 + 1 < st.r) :
    st.schurComplement 0 hk =
      sigmaBlock st.hBlk ⟨0, by omega⟩ ⟨0, by omega⟩ +
        sigmaBlock st.sBlk ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  rfl

/-- Recursive Schur complement formula at step `k + 1`. -/
@[simp, grind =]
theorem schurComplement_succ (st : SplitStaircaseForm H S) (k : ℕ) (hk : k + 1 + 1 < st.r) :
    st.schurComplement (k + 1) hk =
      sigmaBlock st.sBlk ⟨k + 1, by omega⟩ ⟨k + 1, by omega⟩ -
        sigmaBlock st.sBlk ⟨k + 1, by omega⟩ ⟨k, by omega⟩ *
          (st.schurComplement k (by omega))⁻¹ *
          sigmaBlock st.sBlk ⟨k, by omega⟩ ⟨k + 1, by omega⟩ := by
  rfl

/-- Every successive Schur complement $\mathcal{S}_k$ ($k + 1 < r$) has positive definite
Hermitian part. -/
theorem posDef_hermPart_schurComplement (st : SplitStaircaseForm H S) :
    ∀ (k : ℕ) (hk : k + 1 < st.r), (hermPart (st.schurComplement k hk)).PosDef
  | 0, _ => by
    rw [schurComplement_zero]
    have hH₀₀ : (sigmaBlock st.hBlk ⟨0, by omega⟩ ⟨0, by omega⟩).PosDef := st.posDef_H₀₀
    have hS₀₀ := st.skew_S_diag ⟨0, by omega⟩
    rw [← SplitStaircaseForm.S_blk_def] at hS₀₀
    rw [hermPart_add_of_isHermitian_of_skew hH₀₀.isHermitian hS₀₀]; exact hH₀₀
  | k + 1, hk => by
    rw [schurComplement_succ]
    have ih := st.posDef_hermPart_schurComplement k (by omega)
    have hle : st.dims ⟨k + 1, by omega⟩ ≤ st.dims ⟨k, by omega⟩ :=
      st.dims_antitone ⟨k, by omega⟩ ⟨k + 1, by omega⟩ (by simp [Fin.le_def]) hk
    obtain ⟨Sigma_mat, hSigma_unit, hSub⟩ := st.subdiag_sigma k hk
    have hB₂₁ : sigmaBlock st.sBlk ⟨k + 1, by omega⟩ ⟨k, by omega⟩ =
        Sigma_mat * projLeft (𝕜 := 𝕜) hle := by rw [mul_projLeft_eq_of]; exact hSub
    exact (posDef_hermPart_schurStep hle ih (st.skew_S_diag ⟨k + 1, by omega⟩) hSigma_unit hB₂₁
      (st.S_blk_skew ⟨k + 1, by omega⟩ ⟨k, by omega⟩)).2.2

/-- Every successive Schur complement $\mathcal{S}_k$ ($k + 1 < r$) is nonsingular. -/
theorem isUnit_schurComplement (st : SplitStaircaseForm H S) (k : ℕ) (hk : k + 1 < st.r) :
    IsUnit (st.schurComplement k hk) :=
  isUnit_of_posDef_hermPart (st.posDef_hermPart_schurComplement k hk)

/-- Block-diagonal matrix $\mathrm{diag}(\widehat{A}_{11}, \mathcal{S}_1, \dots,
\mathcal{S}_{r-2}, S_{r,r})$ produced by Schur complement reduction. -/
noncomputable def schurBlockDiag (st : SplitStaircaseForm H S) :
    Matrix (SigmaBlockIdx st.dims) (SigmaBlockIdx st.dims) 𝕜 :=
  sigmaBlockDiag fun i ↦
    if hi : i.1 + 1 < st.r then st.schurComplement i.1 hi else sigmaBlock st.sBlk i i

/-- Definitional formula for `SplitStaircaseForm.schurBlockDiag`. -/
theorem schurBlockDiag_def (st : SplitStaircaseForm H S) :
    st.schurBlockDiag = sigmaBlockDiag fun i ↦
      if hi : i.1 + 1 < st.r then st.schurComplement i.1 hi else sigmaBlock st.sBlk i i := by
  rfl

private noncomputable def eliminationStage (st : SplitStaircaseForm H S) (m : ℕ)
    (hm : m + 2 ≤ st.r) : Matrix (SigmaBlockIdx st.dims) (SigmaBlockIdx st.dims) 𝕜 :=
  Matrix.of fun ⟨i, a⟩ ⟨j, b⟩ ↦
    if h : i = j then
      if hi : i.1 ≤ m then st.schurComplement i.1 (by omega) a (h ▸ b)
      else sigmaBlock st.sBlk i i a (h ▸ b)
    else if m ≤ i.1 ∧ m ≤ j.1 then st.sBlk ⟨i, a⟩ ⟨j, b⟩ else 0

private lemma sigmaBlock_eliminationStage_diag_le (st : SplitStaircaseForm H S) (m : ℕ)
    (hm : m + 2 ≤ st.r) {i : Fin st.r} (hi : i.1 ≤ m) :
    sigmaBlock (st.eliminationStage m hm) i i = st.schurComplement i.1 (by omega) := by
  ext a b; simp [eliminationStage, hi]

private lemma sigmaBlock_eliminationStage_diag_gt (st : SplitStaircaseForm H S) (m : ℕ)
    (hm : m + 2 ≤ st.r) {i : Fin st.r} (hi : ¬ i.1 ≤ m) :
    sigmaBlock (st.eliminationStage m hm) i i = sigmaBlock st.sBlk i i := by
  ext a b; simp [eliminationStage, hi]

private lemma sigmaBlock_eliminationStage_off_ge (st : SplitStaircaseForm H S) (m : ℕ)
    (hm : m + 2 ≤ st.r) {i j : Fin st.r} (hij : i ≠ j) (hi : m ≤ i.1) (hj : m ≤ j.1) :
    sigmaBlock (st.eliminationStage m hm) i j = sigmaBlock st.sBlk i j := by
  ext a b; simp [eliminationStage, hij, hi, hj]

private lemma sigmaBlock_eliminationStage_off_lt (st : SplitStaircaseForm H S) (m : ℕ)
    (hm : m + 2 ≤ st.r) {i j : Fin st.r} (hij : i ≠ j) (hor : i.1 < m ∨ j.1 < m) :
    sigmaBlock (st.eliminationStage m hm) i j = 0 := by
  ext a b; simp [eliminationStage, hij, show ¬ (m ≤ i.1 ∧ m ≤ j.1) by omega]

private lemma eliminationStage_zero_eq (st : SplitStaircaseForm H S) :
    st.eliminationStage 0 st.two_le_r = st.hBlk + st.sBlk := by
  apply sigmaBlock_ext; intro i j
  rw [sigmaBlock_add]
  by_cases hij : i = j
  · subst hij
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = ⟨0, by have := st.two_le_r; omega⟩ := Fin.ext hi0
      rw [hi_eq, sigmaBlock_eliminationStage_diag_le st 0 st.two_le_r (le_refl 0),
        schurComplement_zero]
    · rw [sigmaBlock_eliminationStage_diag_gt st 0 st.two_le_r (by omega),
        SplitStaircaseForm.H_blk_def, st.H_blk_eq_zero i i (Or.inl hi0), zero_add]
  · rw [sigmaBlock_eliminationStage_off_ge st 0 st.two_le_r hij (Nat.zero_le _) (Nat.zero_le _),
      SplitStaircaseForm.H_blk_def, st.H_blk_eq_zero i j
        (by by_contra h; push Not at h; exact hij (Fin.ext (h.1.trans h.2.symm))),
      zero_add]

private lemma eliminationStage_end_eq (st : SplitStaircaseForm H S) :
    st.eliminationStage (st.r - 2) (by have := st.two_le_r; omega) = st.schurBlockDiag := by
  have h2 := st.two_le_r
  apply sigmaBlock_ext; intro i j; rw [schurBlockDiag_def]
  by_cases hij : i = j
  · subst hij; rw [sigmaBlock_sigmaBlockDiag_same]
    by_cases hi : i.1 + 1 < st.r
    · simp only [hi, ↓reduceDIte]
      exact sigmaBlock_eliminationStage_diag_le st (st.r - 2) (by omega) (by omega)
    · simp only [hi, ↓reduceDIte]
      exact sigmaBlock_eliminationStage_diag_gt st (st.r - 2) (by omega) (by omega)
  · rw [sigmaBlock_sigmaBlockDiag_of_ne _ hij]
    by_cases hge : st.r - 2 ≤ i.1 ∧ st.r - 2 ≤ j.1
    · rw [sigmaBlock_eliminationStage_off_ge st (st.r - 2) (by omega) hij hge.1 hge.2]
      have hij_val : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
      have hi_lt := i.2; have hj_lt := j.2
      by_cases hi_last : i.1 = st.r - 1
      · have hi_eq : i = ⟨st.r - 1, by omega⟩ := Fin.ext hi_last
        rw [hi_eq]; exact st.S_blk_last_row j (by omega)
      · have hj_eq : j = ⟨st.r - 1, by omega⟩ := Fin.ext (by change j.1 = st.r - 1; omega)
        rw [hj_eq]; exact st.S_blk_last_col i (by omega)
    · exact sigmaBlock_eliminationStage_off_lt st (st.r - 2) (by omega) hij (by omega)

private lemma eliminationStage_step (st : SplitStaircaseForm H S) (m : ℕ) (hm : m + 2 < st.r) :
    let i_m : Fin st.r := ⟨m, by omega⟩
    let i_m1 : Fin st.r := ⟨m + 1, by omega⟩
    let D_m : Matrix (Fin (st.dims i_m)) (Fin (st.dims i_m)) 𝕜 := st.schurComplement m (by omega)
    sigmaBlockTransvection i_m1 i_m (sigmaBlock st.sBlk i_m1 i_m * D_m⁻¹) *
      st.eliminationStage (m + 1) (by omega) *
      sigmaBlockTransvection i_m i_m1 (D_m⁻¹ * sigmaBlock st.sBlk i_m i_m1) =
    st.eliminationStage m (by omega) := by
  intro i_m i_m1 D_m
  have hne : i_m ≠ i_m1 := fun h ↦ by have := congr_arg Fin.val h; simp [i_m, i_m1] at this
  have hDm_det := (Matrix.isUnit_iff_isUnit_det _).mp (st.isUnit_schurComplement m (by omega))
  have hDm_mul_inv : D_m * D_m⁻¹ = 1 := Matrix.mul_nonsing_inv D_m hDm_det
  have hDm_inv_mul : D_m⁻¹ * D_m = 1 := Matrix.nonsing_inv_mul D_m hDm_det
  let M_next := st.eliminationStage (m + 1) (by omega)
  have hdiag_m : sigmaBlock M_next i_m i_m = D_m :=
    sigmaBlock_eliminationStage_diag_le st (m + 1) (by omega) (by simp [i_m])
  have hrow_m : ∀ j : Fin st.r, j ≠ i_m → sigmaBlock M_next i_m j = 0 := fun j hj ↦
    sigmaBlock_eliminationStage_off_lt st (m + 1) (by omega) hj.symm (Or.inl (by simp [i_m]))
  have hcol_m : ∀ i : Fin st.r, i ≠ i_m → sigmaBlock M_next i i_m = 0 := fun i hi ↦
    sigmaBlock_eliminationStage_off_lt st (m + 1) (by omega) hi (Or.inr (by simp [i_m]))
  have hR : M_next * sigmaBlockTransvection i_m i_m1 (D_m⁻¹ * sigmaBlock st.sBlk i_m i_m1) =
      M_next + singleBlock i_m i_m1 (sigmaBlock st.sBlk i_m i_m1) := by
    rw [sigmaBlockTransvection_eq_one_add, Matrix.mul_add, Matrix.mul_one,
      mul_singleBlock_of_col_isolated _ hcol_m, hdiag_m, ← Matrix.mul_assoc, hDm_mul_inv,
      Matrix.one_mul]
  have hL : sigmaBlockTransvection i_m1 i_m (sigmaBlock st.sBlk i_m1 i_m * D_m⁻¹) *
      (M_next + singleBlock i_m i_m1 (sigmaBlock st.sBlk i_m i_m1)) =
      M_next + singleBlock i_m i_m1 (sigmaBlock st.sBlk i_m i_m1) +
        singleBlock i_m1 i_m (sigmaBlock st.sBlk i_m1 i_m) +
        singleBlock i_m1 i_m1
          (sigmaBlock st.sBlk i_m1 i_m * D_m⁻¹ * sigmaBlock st.sBlk i_m i_m1) := by
    rw [sigmaBlockTransvection_eq_one_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add,
      singleBlock_mul_of_row_isolated _ hrow_m, hdiag_m, Matrix.mul_assoc, hDm_inv_mul,
      Matrix.mul_one, singleBlock_mul_singleBlock_same]
    simp only [add_assoc]
  rw [Matrix.mul_assoc, hR, hL]
  apply sigmaBlock_ext; intro i j
  rw [sigmaBlock_add, sigmaBlock_add, sigmaBlock_add]
  by_cases hij : i = j
  · subst hij
    rw [sigmaBlock_singleBlock_of_ne (if h : i = i_m then Or.inr (h ▸ hne) else Or.inl h),
      sigmaBlock_singleBlock_of_ne (if h : i = i_m1 then Or.inr (h ▸ hne.symm) else Or.inl h),
      add_zero, add_zero]
    by_cases hi1 : i = i_m1
    · subst hi1
      rw [sigmaBlock_singleBlock_same,
        sigmaBlock_eliminationStage_diag_le st (m + 1) (by omega) (by simp [i_m1]),
        sigmaBlock_eliminationStage_diag_gt st m (by omega) (by simp [i_m1])]
      change st.schurComplement (m + 1) hm + _ = _
      rw [schurComplement_succ]; exact sub_add_cancel _ _
    · rw [sigmaBlock_singleBlock_of_ne (Or.inl hi1), add_zero]
      have hi_ne : i.1 ≠ m + 1 := fun h ↦ hi1 (Fin.ext h)
      by_cases hle : i.1 ≤ m
      · rw [sigmaBlock_eliminationStage_diag_le st (m + 1) (by omega) (by omega),
          sigmaBlock_eliminationStage_diag_le st m (by omega) hle]
      · rw [sigmaBlock_eliminationStage_diag_gt st (m + 1) (by omega) (by omega),
          sigmaBlock_eliminationStage_diag_gt st m (by omega) hle]
  · rw [sigmaBlock_singleBlock_of_ne
        (if h : i = i_m1 then Or.inr (fun hj ↦ hij (h.trans hj.symm)) else Or.inl h), add_zero]
    by_cases hp1 : i = i_m ∧ j = i_m1
    · rcases hp1 with ⟨rfl, rfl⟩
      rw [hrow_m i_m1 hne.symm, zero_add, sigmaBlock_singleBlock_same,
        sigmaBlock_singleBlock_of_ne (Or.inl hne), add_zero,
        sigmaBlock_eliminationStage_off_ge st m (by omega) hne (by simp [i_m]) (by simp [i_m1])]
    · by_cases hp2 : i = i_m1 ∧ j = i_m
      · rcases hp2 with ⟨rfl, rfl⟩
        rw [hcol_m i_m1 hne.symm, sigmaBlock_singleBlock_of_ne (Or.inl hne.symm), add_zero,
          zero_add, sigmaBlock_singleBlock_same,
          sigmaBlock_eliminationStage_off_ge st m (by omega) hne.symm (by simp [i_m1])
            (by simp [i_m])]
      · rw [sigmaBlock_singleBlock_of_ne (by tauto), sigmaBlock_singleBlock_of_ne (by tauto),
          add_zero, add_zero]
        by_cases him : i = i_m
        · subst him; rw [hrow_m j (Ne.symm hij)]
          by_cases hjm : m ≤ j.1
          · have hj_gt : m + 1 < j.1 := by
              have : j.1 ≠ m := fun h ↦ hij (Fin.ext h.symm)
              have : j.1 ≠ m + 1 := fun h ↦ hp1 ⟨rfl, Fin.ext h⟩
              omega
            rw [sigmaBlock_eliminationStage_off_ge st m (by omega) hij (by simp [i_m]) hjm,
              SplitStaircaseForm.S_blk_def,
              st.S_blk_tridiag i_m j (Or.inl (show i_m.1 + 1 < j.1 from hj_gt))]
          · rw [sigmaBlock_eliminationStage_off_lt st m (by omega) hij (Or.inr (by omega))]
        · by_cases hjm : j = i_m
          · subst hjm; rw [hcol_m i hij]
            by_cases him' : m ≤ i.1
            · have hi_gt : m + 1 < i.1 := by
                have : i.1 ≠ m := fun h ↦ hij (Fin.ext h)
                have : i.1 ≠ m + 1 := fun h ↦ hp2 ⟨Fin.ext h, rfl⟩
                omega
              rw [sigmaBlock_eliminationStage_off_ge st m (by omega) hij him' (by simp [i_m]),
                SplitStaircaseForm.S_blk_def,
                st.S_blk_tridiag i i_m (Or.inr (show i_m.1 + 1 < i.1 from hi_gt))]
            · rw [sigmaBlock_eliminationStage_off_lt st m (by omega) hij (Or.inl (by omega))]
          · have hi_ne : i.1 ≠ m := fun h ↦ him (Fin.ext h)
            have hj_ne : j.1 ≠ m := fun h ↦ hjm (Fin.ext h)
            by_cases hge : m ≤ i.1 ∧ m ≤ j.1
            · rw [sigmaBlock_eliminationStage_off_ge st (m + 1) (by omega) hij (by omega)
                (by omega), sigmaBlock_eliminationStage_off_ge st m (by omega) hij hge.1 hge.2]
            · rw [sigmaBlock_eliminationStage_off_lt st (m + 1) (by omega) hij (by omega),
                sigmaBlock_eliminationStage_off_lt st m (by omega) hij (by omega)]

private lemma exists_eliminationStage_reduction (st : SplitStaircaseForm H S) :
    ∀ (k : ℕ) (_hk : k ≤ st.r - 2),
      ∃ L R : Matrix (SigmaBlockIdx st.dims) (SigmaBlockIdx st.dims) 𝕜,
        IsUnit L ∧ IsUnit R ∧ IsUnitBlockLowerTriangular L ∧ IsUnitBlockUpperTriangular R ∧
        L * st.schurBlockDiag * R =
          st.eliminationStage (st.r - 2 - k) (by have := st.two_le_r; omega)
  | 0, _ =>
    ⟨1, 1, isUnit_one, isUnit_one, isUnitBlockLowerTriangular_one, isUnitBlockUpperTriangular_one,
      by rw [Matrix.one_mul, Matrix.mul_one]
         change _ = st.eliminationStage (st.r - 2) (by have := st.two_le_r; omega)
         exact (eliminationStage_end_eq st).symm⟩
  | k + 1, hk => by
    have h2 := st.two_le_r
    obtain ⟨L₀, R₀, hL₀_u, hR₀_u, hL₀_lt, hR₀_ut, hIH⟩ :=
      st.exists_eliminationStage_reduction k (by omega)
    let m := st.r - 2 - (k + 1)
    have hm : m + 2 < st.r := by omega
    have hm_succ : st.r - 2 - k = m + 1 := by omega
    let i_m : Fin st.r := ⟨m, by omega⟩
    let i_m1 : Fin st.r := ⟨m + 1, by omega⟩
    have hlt : i_m < i_m1 := by simp [Fin.lt_def, i_m, i_m1]
    let D_m : Matrix (Fin (st.dims i_m)) (Fin (st.dims i_m)) 𝕜 := st.schurComplement m (by omega)
    let L_m := sigmaBlockTransvection i_m1 i_m (sigmaBlock st.sBlk i_m1 i_m * D_m⁻¹)
    let R_m := sigmaBlockTransvection i_m i_m1 (D_m⁻¹ * sigmaBlock st.sBlk i_m i_m1)
    refine ⟨L_m * L₀, R₀ * R_m,
      (isUnit_sigmaBlockTransvection (ne_of_gt hlt) _).mul hL₀_u,
      hR₀_u.mul (isUnit_sigmaBlockTransvection (ne_of_lt hlt) _),
      isUnitBlockLowerTriangular_mul (isUnitBlockLowerTriangular_transvection hlt _) hL₀_lt,
      isUnitBlockUpperTriangular_mul hR₀_ut (isUnitBlockUpperTriangular_transvection hlt _), ?_⟩
    have hstage_eq :
        st.eliminationStage (st.r - 2 - k) (by omega) =
          st.eliminationStage (m + 1) (by omega) := by
      congr 1
    have hIH' : L₀ * st.schurBlockDiag * R₀ = st.eliminationStage (m + 1) (by omega) :=
      hIH.trans hstage_eq
    calc (L_m * L₀) * st.schurBlockDiag * (R₀ * R_m)
        = L_m * (L₀ * st.schurBlockDiag * R₀) * R_m := by simp only [Matrix.mul_assoc]
      _ = L_m * st.eliminationStage (m + 1) (by omega) * R_m := by rw [hIH']
      _ = st.eliminationStage m (by omega) := st.eliminationStage_step m hm

/-- **Block Gaussian elimination / Schur complement reduction**: there exist nonsingular
unit-block-lower-triangular `L` and unit-block-upper-triangular `R` factoring $U^* (H + S) U$ into
the block-diagonal form $\mathrm{diag}(\widehat{A}_{11}, \mathcal{S}_1, \dots, \mathcal{S}_{r-2},
S_{r,r})$. -/
theorem exists_blockDiag_schurReduction (st : SplitStaircaseForm H S) :
    ∃ L R : Matrix (SigmaBlockIdx st.dims) (SigmaBlockIdx st.dims) 𝕜,
      IsUnit L ∧ IsUnit R ∧ IsUnitBlockLowerTriangular L ∧ IsUnitBlockUpperTriangular R ∧
      L * sigmaBlockDiag (fun i ↦
        if hi : i.1 + 1 < st.r then st.schurComplement i.1 hi else sigmaBlock st.sBlk i i) * R =
      (((st.U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (H + S) *
        (st.U : Matrix (Fin n) (Fin n) 𝕜)).reindex st.equiv.symm st.equiv.symm) := by
  obtain ⟨L, R, hLu, hRu, hLlt, hRut, hEq⟩ :=
    st.exists_eliminationStage_reduction (st.r - 2) (le_refl _)
  refine ⟨L, R, hLu, hRu, hLlt, hRut, ?_⟩
  rw [← schurBlockDiag_def, hEq]
  have hstage0 : st.eliminationStage (st.r - 2 - (st.r - 2)) (by have := st.two_le_r; omega) =
      st.eliminationStage 0 st.two_le_r := by congr 1; exact Nat.sub_self _
  rw [hstage0, eliminationStage_zero_eq, st.reindex_conj_add_eq]

/-- $H + S$ is nonsingular if and only if the terminal skew-Hermitian block $S_{r,r}$ is
nonsingular. -/
theorem isUnit_add_iff_isUnit_lastBlock (st : SplitStaircaseForm H S) :
    IsUnit (H + S) ↔
      IsUnit (sigmaBlock st.sBlk ⟨st.r - 1, by have := st.two_le_r; omega⟩
        ⟨st.r - 1, by have := st.two_le_r; omega⟩) := by
  have h2 := st.two_le_r
  obtain ⟨L, R, hLu, hRu, -, -, hFact⟩ := st.exists_blockDiag_schurReduction
  have hU_unit : IsUnit (st.U : Matrix (Fin n) (Fin n) 𝕜) :=
    isUnit_iff_exists.mpr ⟨(st.U : Matrix (Fin n) (Fin n) 𝕜)ᴴ,
      unitary_mul_conjTranspose_self st.U, unitary_conjTranspose_mul_self st.U⟩
  have hUh_unit : IsUnit ((st.U : Matrix (Fin n) (Fin n) 𝕜)ᴴ) :=
    isUnit_iff_exists.mpr ⟨(st.U : Matrix (Fin n) (Fin n) 𝕜),
      unitary_conjTranspose_mul_self st.U, unitary_mul_conjTranspose_self st.U⟩
  have hConj_iff : IsUnit (H + S) ↔
      IsUnit (((st.U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (H + S) *
        (st.U : Matrix (Fin n) (Fin n) 𝕜)).reindex st.equiv.symm st.equiv.symm) := by
    have hdU := (Matrix.isUnit_iff_isUnit_det _).mp hU_unit
    have hdUh := (Matrix.isUnit_iff_isUnit_det _).mp hUh_unit
    simp only [Matrix.isUnit_iff_isUnit_det, det_reindex_self, det_mul, IsUnit.mul_iff, hdU, hdUh,
      true_and, and_true]
  have hLR_iff :
      IsUnit (L * sigmaBlockDiag (fun i ↦
        if hi : i.1 + 1 < st.r then st.schurComplement i.1 hi else sigmaBlock st.sBlk i i) * R) ↔
      IsUnit (sigmaBlockDiag (fun i ↦
        if hi : i.1 + 1 < st.r then st.schurComplement i.1 hi else sigmaBlock st.sBlk i i)) := by
    have hdL := (Matrix.isUnit_iff_isUnit_det _).mp hLu
    have hdR := (Matrix.isUnit_iff_isUnit_det _).mp hRu
    simp only [Matrix.isUnit_iff_isUnit_det, IsUnit.mul_iff, hdL, hdR, true_and, and_true]
  rw [hConj_iff, ← hFact, hLR_iff, isUnit_sigmaBlockDiag_iff]
  constructor
  · intro h
    have hlast := h ⟨st.r - 1, by omega⟩
    have hnot : ¬ (⟨st.r - 1, by omega⟩ : Fin st.r).1 + 1 < st.r := by simp; omega
    simpa [hnot] using hlast
  · intro hlast i
    by_cases hi : i.1 + 1 < st.r
    · simp only [hi, ↓reduceDIte]; exact st.isUnit_schurComplement i.1 hi
    · simp only [hi, ↓reduceDIte]
      have hi_eq : i = ⟨st.r - 1, by omega⟩ := Fin.ext (by simp; have := i.2; omega)
      rw [hi_eq]; exact hlast

private noncomputable def kerMulEquiv {I : Type*} [Fintype I] [DecidableEq I]
    {P D Q : Matrix I I 𝕜} (hP : IsUnit P) (hQ : IsUnit Q) :
    LinearMap.ker D.mulVecLin ≃ₗ[𝕜] LinearMap.ker (P * D * Q).mulVecLin := by
  have hPdet := (Matrix.isUnit_iff_isUnit_det _).mp hP
  have hQdet := (Matrix.isUnit_iff_isUnit_det _).mp hQ
  have hP_inv_mul : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hPdet
  have hQ_mul_inv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQdet
  have hQ_inv_mul : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hQdet
  refine {
    toFun := fun x ↦ ⟨Q⁻¹ *ᵥ x.1, by
      change (P * D * Q) *ᵥ (Q⁻¹ *ᵥ x.1) = 0
      have hx : D *ᵥ x.1 = 0 := x.2
      calc (P * D * Q) *ᵥ (Q⁻¹ *ᵥ x.1)
          = ((P * D) * (Q * Q⁻¹)) *ᵥ x.1 := by rw [mulVec_mulVec, Matrix.mul_assoc (P * D) Q Q⁻¹]
        _ = (P * D) *ᵥ x.1 := by rw [hQ_mul_inv, Matrix.mul_one]
        _ = P *ᵥ (D *ᵥ x.1) := by rw [mulVec_mulVec]
        _ = 0 := by rw [hx, mulVec_zero]⟩
    invFun := fun y ↦ ⟨Q *ᵥ y.1, by
      have hy : (P * D * Q) *ᵥ y.1 = 0 := y.2
      have h1 := congr_arg (P⁻¹ *ᵥ ·) hy
      rw [mulVec_zero, mulVec_mulVec] at h1
      have hassoc : P⁻¹ * (P * D * Q) = D * Q := by
        calc P⁻¹ * (P * D * Q) = (P⁻¹ * P) * (D * Q) := by simp [Matrix.mul_assoc]
          _ = D * Q := by rw [hP_inv_mul, Matrix.one_mul]
      rw [hassoc, ← mulVec_mulVec] at h1
      exact h1⟩
    map_add' := fun x y ↦ Subtype.ext (mulVec_add Q⁻¹ x.1 y.1)
    map_smul' := fun c x ↦ Subtype.ext (mulVec_smul Q⁻¹ c x.1)
    left_inv := fun x ↦ Subtype.ext (show Q *ᵥ (Q⁻¹ *ᵥ x.1) = x.1 by
      rw [mulVec_mulVec, hQ_mul_inv, one_mulVec])
    right_inv := fun y ↦ Subtype.ext (show Q⁻¹ *ᵥ (Q *ᵥ y.1) = y.1 by
      rw [mulVec_mulVec, hQ_inv_mul, one_mulVec]) }

/-- Linear isomorphism identifying the nullspace of the last skew-Hermitian block $S_{r,r}$ with
the nullspace of $H + S$. -/
noncomputable def kerEquivLastBlock (st : SplitStaircaseForm H S) :
    LinearMap.ker (sigmaBlock st.sBlk ⟨st.r - 1, by have := st.two_le_r; omega⟩
      ⟨st.r - 1, by have := st.two_le_r; omega⟩).mulVecLin ≃ₗ[𝕜]
    LinearMap.ker (H + S).mulVecLin := by
  classical
  have h2 := st.two_le_r
  let i_last : Fin st.r := ⟨st.r - 1, by omega⟩
  let D_fn : ∀ i : Fin st.r, Matrix (Fin (st.dims i)) (Fin (st.dims i)) 𝕜 :=
    fun i ↦ if hi : i.1 + 1 < st.r then st.schurComplement i.1 hi else sigmaBlock st.sBlk i i
  have hmulVec_diag : ∀ (x : SigmaBlockIdx st.dims → 𝕜) (i : Fin st.r) (a : Fin (st.dims i)),
      (sigmaBlockDiag D_fn *ᵥ x) ⟨i, a⟩ = (D_fn i *ᵥ fun b ↦ x ⟨i, b⟩) a := fun x i a ↦ by
    simp only [mulVec, dotProduct, Fintype.sum_sigma]
    rw [Finset.sum_eq_single i]
    · simp only [sigmaBlockDiag_apply_same]
    · intro j _ hji
      exact Finset.sum_eq_zero fun b _ ↦ by simp [sigmaBlockDiag_apply_of_ne _ (Ne.symm hji)]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hnot_last : ¬ i_last.1 + 1 < st.r := by simp [i_last]; omega
  let e_diag : LinearMap.ker (sigmaBlock st.sBlk i_last i_last).mulVecLin ≃ₗ[𝕜]
      LinearMap.ker (sigmaBlockDiag D_fn).mulVecLin := {
    toFun := fun y ↦ ⟨fun ⟨i, a⟩ ↦ if h : i = i_last then y.1 (h ▸ a) else 0, by
      ext ⟨i, a⟩
      rw [mulVecLin_apply, Pi.zero_apply, hmulVec_diag]
      by_cases hi : i = i_last
      · subst hi; simp only [↓reduceDIte, D_fn, hnot_last]
        exact congr_fun y.2 a
      · have hzero : (fun b : Fin (st.dims i) ↦
            if h : i = i_last then y.1 (h ▸ b) else 0) = 0 :=
          funext fun _ ↦ dite_eq_right_iff.mpr fun h ↦ absurd h hi
        rw [hzero, mulVec_zero, Pi.zero_apply]⟩
    invFun := fun x ↦ ⟨fun b ↦ x.1 ⟨i_last, b⟩, by
      ext a
      have hx := congr_fun x.2 ⟨i_last, a⟩
      rw [mulVecLin_apply, Pi.zero_apply, hmulVec_diag] at hx
      simpa [D_fn, hnot_last] using hx⟩
    map_add' := fun x y ↦ Subtype.ext (funext fun ⟨i, a⟩ ↦ by
      by_cases h : i = i_last
      · subst h; simp
      · simp [h])
    map_smul' := fun c x ↦ Subtype.ext (funext fun ⟨i, a⟩ ↦ by
      by_cases h : i = i_last
      · subst h; simp
      · simp [h])
    left_inv := fun y ↦ Subtype.ext (funext fun b ↦ by simp)
    right_inv := fun x ↦ Subtype.ext (funext fun ⟨i, a⟩ ↦ by
      by_cases hi : i = i_last
      · subst hi; simp
      · simp only [hi, ↓reduceDIte]
        have hi_lt : i.1 + 1 < st.r := by
          have : i.1 ≠ st.r - 1 := fun h ↦ hi (Fin.ext h)
          have := i.2; omega
        have hx_block : D_fn i *ᵥ (fun b ↦ x.1 ⟨i, b⟩) = 0 := by
          ext c; have hc := congr_fun x.2 ⟨i, c⟩
          rwa [mulVecLin_apply, Pi.zero_apply, hmulVec_diag] at hc
        simp only [D_fn, hi_lt, ↓reduceDIte] at hx_block
        have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (st.isUnit_schurComplement i.1 hi_lt)
        have hinv := congr_arg ((st.schurComplement i.1 hi_lt)⁻¹ *ᵥ ·) hx_block
        rw [mulVec_zero, mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec] at hinv
        exact (congr_fun hinv a).symm) }
  let L := Classical.choose st.exists_blockDiag_schurReduction
  have hSpec := Classical.choose_spec st.exists_blockDiag_schurReduction
  let R := Classical.choose hSpec
  obtain ⟨hLu, hRu, -, -, hFact⟩ := Classical.choose_spec hSpec
  let e_LR := kerMulEquiv hLu hRu (D := sigmaBlockDiag D_fn)
  let A_conj := (st.U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (H + S) * (st.U : Matrix (Fin n) (Fin n) 𝕜)
  let e_reidx : LinearMap.ker (L * sigmaBlockDiag D_fn * R).mulVecLin ≃ₗ[𝕜]
      LinearMap.ker A_conj.mulVecLin := {
    toFun := fun x ↦ ⟨x.1 ∘ st.equiv.symm, by
      ext j
      have hx : ((L * sigmaBlockDiag D_fn * R) *ᵥ x.1) (st.equiv.symm j) = 0 :=
        congr_fun x.2 (st.equiv.symm j)
      have hsub := congr_fun (congr_arg (fun M ↦ M *ᵥ x.1) hFact) (st.equiv.symm j)
      have hx' : ((A_conj.reindex st.equiv.symm st.equiv.symm) *ᵥ x.1) (st.equiv.symm j) = 0 :=
        hsub.symm.trans hx
      simp only [mulVecLin_apply, Pi.zero_apply, mulVec, dotProduct, reindex_apply,
        Equiv.symm_symm, submatrix_apply] at hx' ⊢
      rw [← st.equiv.sum_comp]; simpa [A_conj, Function.comp_apply] using hx'⟩
    invFun := fun y ↦ ⟨y.1 ∘ st.equiv, by
      ext s
      have hy := congr_fun y.2 (st.equiv s)
      change ((L * sigmaBlockDiag (fun i ↦
        if hi : i.1 + 1 < st.r then st.schurComplement i.1 hi else sigmaBlock st.sBlk i i) *
        R) *ᵥ (y.1 ∘ st.equiv)) s = 0
      rw [hFact]
      simp only [mulVecLin_apply, Pi.zero_apply, mulVec, dotProduct, reindex_apply,
        Equiv.symm_symm, submatrix_apply] at hy ⊢
      rw [← st.equiv.sum_comp] at hy; exact hy⟩
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    left_inv := fun x ↦ Subtype.ext (funext fun s ↦ by simp)
    right_inv := fun y ↦ Subtype.ext (funext fun j ↦ by simp) }
  have hU_unit : IsUnit (st.U : Matrix (Fin n) (Fin n) 𝕜) :=
    isUnit_iff_exists.mpr ⟨(st.U : Matrix (Fin n) (Fin n) 𝕜)ᴴ,
      unitary_mul_conjTranspose_self st.U, unitary_conjTranspose_mul_self st.U⟩
  have hUh_unit : IsUnit ((st.U : Matrix (Fin n) (Fin n) 𝕜)ᴴ) :=
    isUnit_iff_exists.mpr ⟨(st.U : Matrix (Fin n) (Fin n) 𝕜),
      unitary_conjTranspose_mul_self st.U, unitary_mul_conjTranspose_self st.U⟩
  let e_U := (kerMulEquiv hUh_unit hU_unit (D := H + S)).symm
  exact ((e_diag.trans e_LR).trans e_reidx).trans e_U

/-- Nullity equality: the dimension of $\ker(H + S)$ equals the dimension of $\ker(S_{r,r})$. -/
theorem nullity_add_eq_nullity_lastBlock (st : SplitStaircaseForm H S) :
    Module.finrank 𝕜 (LinearMap.ker (H + S).mulVecLin) =
      Module.finrank 𝕜 (LinearMap.ker
        (sigmaBlock st.sBlk ⟨st.r - 1, by have := st.two_le_r; omega⟩
          ⟨st.r - 1, by have := st.two_le_r; omega⟩).mulVecLin) :=
  st.kerEquivLastBlock.symm.finrank_eq

/-- Rank identity: $\mathrm{rank}(H + S) + n_r = n + \mathrm{rank}(S_{r,r})$. -/
theorem rank_add_eq_lastBlock (st : SplitStaircaseForm H S) :
    (H + S).rank + st.dims ⟨st.r - 1, by have := st.two_le_r; omega⟩ =
      n + (sigmaBlock st.sBlk ⟨st.r - 1, by have := st.two_le_r; omega⟩
        ⟨st.r - 1, by have := st.two_le_r; omega⟩).rank := by
  let S_last := sigmaBlock st.sBlk ⟨st.r - 1, by have := st.two_le_r; omega⟩
    ⟨st.r - 1, by have := st.two_le_r; omega⟩
  have hrn1 := LinearMap.finrank_range_add_finrank_ker (H + S).mulVecLin
  have hrn2 := LinearMap.finrank_range_add_finrank_ker S_last.mulVecLin
  simp only [Module.finrank_fin_fun] at hrn1 hrn2
  have hnull := st.nullity_add_eq_nullity_lastBlock
  change (H + S).rank + Module.finrank 𝕜 (LinearMap.ker (H + S).mulVecLin) = n at hrn1
  change S_last.rank + Module.finrank 𝕜 (LinearMap.ker S_last.mulVecLin) =
    st.dims ⟨st.r - 1, by have := st.two_le_r; omega⟩ at hrn2
  dsimp only [S_last] at hrn2
  rw [hnull] at hrn1
  omega

end SplitStaircaseForm

end Papers.arxiv_2111_05616
