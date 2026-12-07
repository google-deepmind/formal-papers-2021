module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Bendokat, Ralf Zimmermann,
   "Efficient Quasi-Geodesics on the Stiefel Manifold", arXiv:2105.07017,
   https://arxiv.org/abs/2105.07017, DOI: https://doi.org/10.1007/978-3-030-80209-7_82. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07017.ShortQuasiGeodesics
public import PaperLib.RepresentationTheory.Lie.Lorentz.PrincipalLog
import Papers.arxiv_2105_07017.BCHBound

/-!
# End-to-End Integration of Algorithm 2 with the Fifth-Order BCH Bound

This module combines `ShortQuasiGeodesics` (Algorithm 2 and Proposition 3) with `BCHBound`
(the fifth-order Baker–Campbell–Hausdorff estimate for the $C$-block) from Section 3.2 of
Thomas Bendokat and Ralf Zimmermann, *Efficient Quasi-Geodesics on the Stiefel Manifold*
(`arXiv:2105.07017`, `quasigeodesics_arxiv.tex`).

## Main results

* `algShortQuasiGeodesic_bch_spec`: under $\delta = \max(\|a\|_2, \|b\|_2) \le \ln\sqrt{2}$, the
  principal real matrix logarithm of the $2p \times 2p$ matrix in Step 8 of Algorithm 2 yields a
  skew-symmetric block matrix $\begin{pmatrix} A & -B^T \\ B & C \end{pmatrix} \in
  \mathfrak{so}(2p)$ whose curve $\rho(t)$ from Step 9 is a quasi-geodesic connecting $U$ to
  $\tilde{U}$ with $\|C\|_2 \le \left(\frac{7}{216} + \frac{1}{1 - \delta}\right) \delta^5$.
-/

public section

namespace Papers.arxiv_2105_07017

open Matrix PaperLib
open scoped Matrix.Norms.L2Operator

/-- End-to-end correctness and fifth-order $C$-block bound for Algorithm 2
(`alg:short_quasigeodesic`, lines 351–402 of `quasigeodesics_arxiv.tex`):
when $\delta = \max(\|a\|_2, \|b\|_2) \le \ln\sqrt{2}$, Step 8 via
`LieAlgebra.principalRealMatrixLog` automatically yields skew-symmetric $A, C \in \mathfrak{so}(p)$
and $B \in \mathbb{R}^{p \times p}$ such that Step 9 returns a quasi-geodesic $\rho$ connecting $U$
to $\tilde{U}$ with initial velocity $U A + Q B$, exact length
$(\frac{1}{2}\mathrm{tr}(A^T A) + \mathrm{tr}(B^T B))^{1/2}$, constant covariant acceleration norm
$\|C B\|_F$, and $\|C\|_2 \le \left(\frac{7}{216} + \frac{1}{1 - \delta}\right) \delta^5$. -/
theorem algShortQuasiGeodesic_bch_spec {n p : ℕ}
    {U U_tilde : Matrix (Fin n) (Fin p) ℝ}
    (hU : U ∈ Stiefel n p) (hU_tilde : U_tilde ∈ Stiefel n p)
    (D₁ : Matrix.FullSVD p p) (hD₁ : D₁.IsFullSVD (U_tildeᵀ * U))
    {a : Matrix (Fin p) (Fin p) ℝ} (ha : a ∈ skewAdjoint (Matrix (Fin p) (Fin p) ℝ))
    (hexpa : NormedSpace.exp a = (D₁.U * D₁.Vᵀ)ᵀ)
    (D₂ : Matrix.CompactSVD n p p)
    (hD₂ : D₂.IsCompactSVD ((1 - U * Uᵀ) * (U_tilde * (D₁.U * D₁.Vᵀ))))
    (hUD₂ : Uᵀ * D₂.U = 0)
    (hδ : max ‖a‖ ‖Matrix.diagonal (fun i ↦ Real.arcsin (D₂.s i)) * D₂.Vᵀ‖ ≤
      Real.log (Real.sqrt 2)) :
    let R := D₁.U * D₁.Vᵀ
    let σ := fun i ↦ Real.arcsin (D₂.s i)
    let b := Matrix.diagonal σ * D₂.Vᵀ
    let c := c1Choice a b
    let Z := LieAlgebra.principalRealMatrixLog (algShortMatrix D₂.V σ R c)
    let A := Z.toBlocks₁₁
    let B := Z.toBlocks₂₁
    let C := Z.toBlocks₂₂
    let ρ := shortQuasiGeodesic U D₂.U A B C
    Z = Matrix.fromBlocks A (-Bᵀ) B C ∧
    A ∈ skewAdjoint (Matrix (Fin p) (Fin p) ℝ) ∧
    C ∈ skewAdjoint (Matrix (Fin p) (Fin p) ℝ) ∧
    IsQuasiGeodesic ρ ∧ ρ 0 = U ∧ ρ 1 = U_tilde ∧
    deriv ρ 0 = U * A + D₂.U * B ∧ deriv ρ 0 ∈ StiefelTangent U ∧
    curveLength ρ = Real.sqrt ((1 / 2 : ℝ) * (Aᵀ * A).trace + (Bᵀ * B).trace) ∧
    (∀ t, canonicalNormSq (ρ t) (covariantAccel ρ t) = frobeniusNormSq (C * B)) ∧
    ‖C‖ ≤ (7 / 216 + 1 / (1 - max ‖a‖ ‖b‖)) * (max ‖a‖ ‖b‖) ^ 5 := by
  intro R σ b c Z A B C ρ
  have hV_orth : D₂.V ∈ Matrix.orthogonalGroup (Fin p) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).2
      ((Matrix.CompactSVD.isCompactSVD_iff D₂ _).1 hD₂).2.1
  have hM : algShortMatrix D₂.V σ R c =
      NormedSpace.exp (Matrix.fromBlocks 0 (-bᵀ) b 0) *
      NormedSpace.exp (Matrix.fromBlocks a 0 0 c) :=
    algShortMatrix_eq_exp_mul_exp hV_orth rfl hexpa
  have hbch := norm_shortQG_C_block_le ha b hδ
  have hc_eq : c = -((1 : ℝ) / 6) • (b * a * bᵀ) := c1Choice_def a b
  have hZ_eq : Z = LieAlgebra.principalRealMatrixLog
      (NormedSpace.exp (Matrix.fromBlocks 0 (-bᵀ) b 0) *
       NormedSpace.exp (Matrix.fromBlocks a 0 0 (-((1 : ℝ) / 6) • (b * a * bᵀ)))) := by
    dsimp only [Z]
    rw [hM, hc_eq]
  have hZ_exp : NormedSpace.exp Z = algShortMatrix D₂.V σ R c := by
    rw [hZ_eq, hbch.1, ← hc_eq, ← hM]
  have hZ_skew : Z ∈ skewAdjoint (Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℝ) := by
    rw [hZ_eq]; exact hbch.2.1
  have hZt : Zᵀ = -Z := mem_skewAdjoint_real_iff.1 hZ_skew
  have hA_skew : A ∈ skewAdjoint (Matrix (Fin p) (Fin p) ℝ) := by
    rw [mem_skewAdjoint_real_iff]
    ext i j
    have h := congr_fun (congr_fun hZt (Sum.inl i)) (Sum.inl j)
    simpa [A, Matrix.toBlocks₁₁, Matrix.transpose_apply] using h
  have hC_skew : C ∈ skewAdjoint (Matrix (Fin p) (Fin p) ℝ) := by
    rw [mem_skewAdjoint_real_iff]
    ext i j
    have h := congr_fun (congr_fun hZt (Sum.inr i)) (Sum.inr j)
    simpa [C, Matrix.toBlocks₂₂, Matrix.transpose_apply] using h
  have hZ_blocks : Z = Matrix.fromBlocks A (-Bᵀ) B C := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => rfl
      | inr j =>
        have h := congr_fun (congr_fun hZt (Sum.inr j)) (Sum.inl i)
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
        have h' : Z (Sum.inl i) (Sum.inr j) = -Z (Sum.inr j) (Sum.inl i) := h
        simpa [B, Matrix.toBlocks₂₁, Matrix.transpose_apply] using h'
    | inr i =>
      cases j with
      | inl j => rfl
      | inr j => rfl
  have hlog : NormedSpace.exp (Matrix.fromBlocks A (-Bᵀ) B C) = algShortMatrix D₂.V σ R c := by
    rw [← hZ_blocks, hZ_exp]
  have hspec := algShortQuasiGeodesic_spec hU hU_tilde hD₁ ha hexpa hD₂ hUD₂
    hA_skew hC_skew hlog
  have hQ : D₂.U ∈ Stiefel n p :=
    mem_stiefel_iff.2 ((Matrix.CompactSVD.isCompactSVD_iff D₂ _).1 hD₂).1
  have hC_norm : ‖C‖ ≤ (7 / 216 + 1 / (1 - max ‖a‖ ‖b‖)) * (max ‖a‖ ‖b‖) ^ 5 := by
    dsimp only [C]
    rw [hZ_eq]
    exact hbch.2.2
  exact ⟨hZ_blocks, hA_skew, hC_skew, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1,
    hspec.2.2.2.2.1, hspec.2.2.2.2.2.1,
    canonicalNormSq_covariantAccel_shortQuasiGeodesic hU hQ hUD₂ hA_skew hC_skew, hC_norm⟩

end Papers.arxiv_2105_07017
