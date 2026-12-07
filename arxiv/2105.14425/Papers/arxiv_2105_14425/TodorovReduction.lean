module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Erich Cavalcanti, "Feynman Amplitudes in Periodically Compactified Spaces -- Spin 0",
arXiv:2105.14425 (v2), https://arxiv.org/abs/2105.14425, DOI: 10.1103/PhysRevD.104.085019.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2105_14425.SymanzikUnimodularity

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Todorov Loop-Elimination Identities and Sectorized Barred Forms

Woodbury / Sylvester determinant and Schur-complement identities eliminating trailing tree modes in
the compactified Feynman amplitude, together with their sectorized `barred*` specializations
(`arXiv:2105.14425v2`, Sections 2–4).

## Main declarations

- `Papers.arxiv_2105_14425.symanzikU_eq_det_loopMatrix`
- `Papers.arxiv_2105_14425.adjugateLoopMatrix_eq_symanzikU_smul_inv_of_det_ne_zero`
- `Papers.arxiv_2105_14425.adjugateLoopMatrix_eq_symanzikU_smul_inv`
- `Papers.arxiv_2105_14425.symanzikV_div_symanzikU_eq_schur`
- `Papers.arxiv_2105_14425.symanzikV_eq_symanzikU_mul_treeQuadForm_sub`
- `Papers.arxiv_2105_14425.quadForm_loopMatrix_sub_eq_of_det_ne_zero`
- `Papers.arxiv_2105_14425.quadForm_loopMatrix_sub_eq`
- `Papers.arxiv_2105_14425.nearRedDimObjective_eq`
- `Papers.arxiv_2105_14425.castEdges`, `Papers.arxiv_2105_14425.symanzikU_castEdges`,
  `Papers.arxiv_2105_14425.symanzikV_castEdges`,
  `Papers.arxiv_2105_14425.spanningTreeFinset_castEdges_nonempty`
- `Papers.arxiv_2105_14425.barredU_pos`, `Papers.arxiv_2105_14425.barredU_castEdges_pos`,
  `Papers.arxiv_2105_14425.posDef_barredM`, `Papers.arxiv_2105_14425.det_barredM_eq_barredU`,
  `Papers.arxiv_2105_14425.barredA_eq_barredU_smul_inv`,
  `Papers.arxiv_2105_14425.barredV_div_barredU_eq_schur`,
  `Papers.arxiv_2105_14425.barredV_div_barredU_eq_schur_int`,
  `Papers.arxiv_2105_14425.barredV_eq_barredU_mul_treeQuadForm_sub`,
  `Papers.arxiv_2105_14425.barredV_eq_barredU_mul_treeQuadForm_sub_int`

## Source correspondence

`CompactifiedParametricRepresentation.tex` (`arXiv:2105.14425v2`):
- Section 2 (``): loop elimination (`Eqs. 328-367`, ``,
  ``).
- Section 3 (``): quadratic exponent `G_α` (`nearRedDimObjective_eq`).
- Section 4 (``, `Eqs. 607-655`): sectorized `barred*` identities.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped BigOperators

namespace Papers.arxiv_2105_14425

/-! ### Todorov / Woodbury Loop-Elimination Identities -/

section TodorovWoodbury

variable {n L : ℕ}

private lemma treeIncidenceReal_mul_inv {n L : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G) :
    treeIncidenceReal G * (treeIncidenceReal G)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (Ne.isUnit (treeIncidenceReal_det_ne_zero G hT))

private lemma inv_mul_treeIncidenceReal {n L : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G) :
    (treeIncidenceReal G)⁻¹ * treeIncidenceReal G = 1 :=
  Matrix.nonsing_inv_mul _ (Ne.isUnit (treeIncidenceReal_det_ne_zero G hT))

private lemma treeIncidenceReal_mul_loopCycleMatrix {n L : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G) :
    treeIncidenceReal G * loopCycleMatrix G = loopIncidenceReal G := by
  rw [loopCycleMatrix_def, ← Matrix.mul_assoc, treeIncidenceReal_mul_inv G hT, Matrix.one_mul]

private lemma reducedLaplacian_eq_treeIncidence_mul {n L : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    (u : Fin (L + n) → ℝ) :
    reducedLaplacian G u =
      treeIncidenceReal G *
        (Matrix.diagonal (fun v₀ : Fin n ↦ (u (Fin.natAdd L v₀))⁻¹) +
          loopCycleMatrix G * Matrix.diagonal (fun ℓ : Fin L ↦ (u (Fin.castAdd n ℓ))⁻¹) *
            (loopCycleMatrix G)ᵀ) *
        (treeIncidenceReal G)ᵀ := by
  have hloop_eq : loopIncidenceReal G = treeIncidenceReal G * loopCycleMatrix G :=
    (treeIncidenceReal_mul_loopCycleMatrix G hT).symm
  have hsplit :
      reducedLaplacian G u =
        loopIncidenceReal G * Matrix.diagonal (fun ℓ : Fin L ↦ (u (Fin.castAdd n ℓ))⁻¹) *
            (loopIncidenceReal G)ᵀ +
          treeIncidenceReal G * Matrix.diagonal (fun v₀ : Fin n ↦ (u (Fin.natAdd L v₀))⁻¹) *
            (treeIncidenceReal G)ᵀ := by
    ext v₁ v₂
    simp only [reducedLaplacian_apply, Fin.sum_univ_add, Matrix.add_apply, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, loopIncidenceReal_apply, treeIncidenceReal_apply,
      treeIncidence_apply, reducedIncidence_apply]
    congr 1
    · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [div_eq_mul_inv]
      ring
    · refine Finset.sum_congr rfl fun v₀ _ ↦ ?_
      rw [div_eq_mul_inv]
      ring
  rw [hsplit, hloop_eq, Matrix.transpose_mul]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  rw [add_comm]

/-- **First Todorov Identity (``)**: when the trailing `n` edges form a
spanning tree and all Schwinger parameters `u_i` are nonzero,
`symanzikU G u = (loopMatrix G u).det`. -/
theorem symanzikU_eq_det_loopMatrix (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (hT : IsTrailingSpanningTree G) {u : Fin (L + n) → ℝ} (hu : ∀ i, u i ≠ 0) :
    symanzikU G u = (loopMatrix G u).det := by
  let uL : Fin L → ℝ := fun ℓ ↦ u (Fin.castAdd n ℓ)
  let uT : Fin n → ℝ := fun v₀ ↦ u (Fin.natAdd L v₀)
  let C : Matrix (Fin n) (Fin L) ℝ := loopCycleMatrix G
  have huL_inv : Matrix.diagonal uL * Matrix.diagonal (fun ℓ ↦ (uL ℓ)⁻¹) = 1 := by
    ext ℓ₁ ℓ₂
    by_cases h : ℓ₁ = ℓ₂
    · subst h; simp [uL, hu _]
    · simp [h]
  have huT_inv : Matrix.diagonal uT * Matrix.diagonal (fun v₀ ↦ (uT v₀)⁻¹) = 1 := by
    ext v₁ v₂
    by_cases h : v₁ = v₂
    · subst h; simp [uT, hu _]
    · simp [h]
  have hprod :
      (∏ i : Fin (L + n), u i) =
        (Matrix.diagonal uL).det * (Matrix.diagonal uT).det := by
    rw [Fin.prod_univ_add, Matrix.det_diagonal, Matrix.det_diagonal]
  have hdet_red :
      (reducedLaplacian G u).det =
        (Matrix.diagonal (fun v₀ ↦ (uT v₀)⁻¹) +
          C * Matrix.diagonal (fun ℓ ↦ (uL ℓ)⁻¹) * Cᵀ).det := by
    rw [reducedLaplacian_eq_treeIncidence_mul G hT, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose]
    have h1 : (treeIncidenceReal G).det *
        (Matrix.diagonal (fun v₀ ↦ (uT v₀)⁻¹) +
          C * Matrix.diagonal (fun ℓ ↦ (uL ℓ)⁻¹) * Cᵀ).det *
        (treeIncidenceReal G).det =
        (treeIncidenceReal G).det ^ 2 *
          (Matrix.diagonal (fun v₀ ↦ (uT v₀)⁻¹) +
            C * Matrix.diagonal (fun ℓ ↦ (uL ℓ)⁻¹) * Cᵀ).det := by ring
    rw [h1, det_treeIncidenceReal_sq_eq_one G hT, one_mul]
  rw [symanzikU_def, hprod, hdet_red, mul_assoc, ← Matrix.det_mul, Matrix.mul_add, huT_inv]
  have hcomm :
      (1 + Matrix.diagonal uT * (C * Matrix.diagonal (fun ℓ ↦ (uL ℓ)⁻¹) * Cᵀ)).det =
        (1 + (Matrix.diagonal (fun ℓ ↦ (uL ℓ)⁻¹) * Cᵀ) * (Matrix.diagonal uT * C)).det := by
    have hassoc :
        Matrix.diagonal uT * (C * Matrix.diagonal (fun ℓ ↦ (uL ℓ)⁻¹) * Cᵀ) =
          (Matrix.diagonal uT * C) * (Matrix.diagonal (fun ℓ ↦ (uL ℓ)⁻¹) * Cᵀ) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, Matrix.det_one_add_mul_comm]
  rw [hcomm, ← Matrix.det_mul, Matrix.mul_add, Matrix.mul_one]
  congr 1
  rw [loopMatrix_def]
  simp only [← Matrix.mul_assoc, huL_inv, Matrix.one_mul, uL, uT, C]

/-- Adjugate-inverse relation for `loopMatrix G u` whenever `(loopMatrix G u).det ≠ 0`. -/
theorem adjugateLoopMatrix_eq_symanzikU_smul_inv_of_det_ne_zero
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    {u : Fin (L + n) → ℝ} (hu : ∀ i, u i ≠ 0) (hdet : (loopMatrix G u).det ≠ 0) :
    adjugateLoopMatrix G u = symanzikU G u • (loopMatrix G u)⁻¹ := by
  rw [adjugateLoopMatrix_def, symanzikU_eq_det_loopMatrix G hT hu, Matrix.inv_def]
  simp [Ring.inverse, hdet]

/-- Adjugate-inverse relation `A(u) = U(u) • M(u)⁻¹` whenever `IsTrailingSpanningTree G` and
`∀ i, 0 < u i`. -/
theorem adjugateLoopMatrix_eq_symanzikU_smul_inv
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    {u : Fin (L + n) → ℝ} (hu : ∀ i, 0 < u i) :
    adjugateLoopMatrix G u = symanzikU G u • (loopMatrix G u)⁻¹ :=
  adjugateLoopMatrix_eq_symanzikU_smul_inv_of_det_ne_zero G hT
    (fun i ↦ (hu i).ne') (loopMatrix_det_pos G hu).ne'

private lemma reducedLaplacian_inv_eq_woodbury
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    {u : Fin (L + n) → ℝ} (hu : ∀ i, u i ≠ 0) (hM : (loopMatrix G u).det ≠ 0) :
    (reducedLaplacian G u)⁻¹ =
      ((treeIncidenceReal G)⁻¹)ᵀ *
        (Matrix.diagonal (fun v₀ ↦ u (Fin.natAdd L v₀)) -
          Matrix.diagonal (fun v₀ ↦ u (Fin.natAdd L v₀)) * loopCycleMatrix G *
            (loopMatrix G u)⁻¹ * (loopCycleMatrix G)ᵀ *
            Matrix.diagonal (fun v₀ ↦ u (Fin.natAdd L v₀))) *
        (treeIncidenceReal G)⁻¹ := by
  let uL : Fin L → ℝ := fun ℓ ↦ u (Fin.castAdd n ℓ)
  let uT : Fin n → ℝ := fun v₀ ↦ u (Fin.natAdd L v₀)
  let C : Matrix (Fin n) (Fin L) ℝ := loopCycleMatrix G
  let M : Matrix (Fin L) (Fin L) ℝ := loopMatrix G u
  let Einv : Matrix (Fin n) (Fin n) ℝ := (treeIncidenceReal G)⁻¹
  have huL_inv : Matrix.diagonal (fun ℓ ↦ (uL ℓ)⁻¹) * Matrix.diagonal uL = 1 := by
    ext ℓ₁ ℓ₂
    by_cases h : ℓ₁ = ℓ₂
    · subst h; simp [uL, hu _]
    · simp [h]
  have huT_inv : Matrix.diagonal (fun v₀ ↦ (uT v₀)⁻¹) * Matrix.diagonal uT = 1 := by
    ext v₁ v₂
    by_cases h : v₁ = v₂
    · subst h; simp [uT, hu _]
    · simp [h]
  have hM_inv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (Ne.isUnit hM)
  have hinner :
      (Matrix.diagonal (fun v₀ ↦ (uT v₀)⁻¹) + C * Matrix.diagonal (fun ℓ ↦ (uL ℓ)⁻¹) * Cᵀ) *
        (Matrix.diagonal uT -
          Matrix.diagonal uT * C * M⁻¹ * Cᵀ * Matrix.diagonal uT) = 1 := by
    have hC_sub :
        Cᵀ * (Matrix.diagonal uT * (C * M⁻¹)) = 1 - Matrix.diagonal uL * M⁻¹ := by
      have hM_eq : Matrix.diagonal uL + Cᵀ * Matrix.diagonal uT * C = M := (loopMatrix_def G u).symm
      calc Cᵀ * (Matrix.diagonal uT * (C * M⁻¹))
          = (Cᵀ * Matrix.diagonal uT * C) * M⁻¹ := by simp only [Matrix.mul_assoc]
        _ = ((Matrix.diagonal uL + Cᵀ * Matrix.diagonal uT * C) - Matrix.diagonal uL) * M⁻¹ := by
            congr 1; abel
        _ = (M - Matrix.diagonal uL) * M⁻¹ := by rw [hM_eq]
        _ = M * M⁻¹ - Matrix.diagonal uL * M⁻¹ := Matrix.sub_mul _ _ _
        _ = 1 - Matrix.diagonal uL * M⁻¹ := by rw [hM_inv]
    calc (Matrix.diagonal (fun v₀ ↦ (uT v₀)⁻¹) + C * Matrix.diagonal (fun ℓ ↦ (uL ℓ)⁻¹) * Cᵀ) *
          (Matrix.diagonal uT - Matrix.diagonal uT * C * M⁻¹ * Cᵀ * Matrix.diagonal uT)
        = (Matrix.diagonal (fun v₀ ↦ (uT v₀)⁻¹) * Matrix.diagonal uT -
            (Matrix.diagonal (fun v₀ ↦ (uT v₀)⁻¹) * Matrix.diagonal uT) *
              (C * (M⁻¹ * (Cᵀ * Matrix.diagonal uT)))) +
          (C * (Matrix.diagonal (fun ℓ ↦ (uL ℓ)⁻¹) * (Cᵀ * Matrix.diagonal uT)) -
            C * (Matrix.diagonal (fun ℓ ↦ (uL ℓ)⁻¹) *
              ((Cᵀ * (Matrix.diagonal uT * (C * M⁻¹))) * (Cᵀ * Matrix.diagonal uT)))) := by
          simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc]
          exact (sub_add_sub_comm _ _ _ _).symm
      _ = (1 - C * (M⁻¹ * (Cᵀ * Matrix.diagonal uT))) +
          (C * (Matrix.diagonal (fun ℓ ↦ (uL ℓ)⁻¹) * (Cᵀ * Matrix.diagonal uT)) -
            C * (Matrix.diagonal (fun ℓ ↦ (uL ℓ)⁻¹) *
              ((1 - Matrix.diagonal uL * M⁻¹) * (Cᵀ * Matrix.diagonal uT)))) := by
          rw [huT_inv, Matrix.one_mul, hC_sub]
      _ = (1 - C * (M⁻¹ * (Cᵀ * Matrix.diagonal uT))) +
          C * ((Matrix.diagonal (fun ℓ ↦ (uL ℓ)⁻¹) * Matrix.diagonal uL) *
            (M⁻¹ * (Cᵀ * Matrix.diagonal uT))) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
          rw [sub_sub_cancel]
      _ = 1 := by
          rw [huL_inv, Matrix.one_mul, sub_add_cancel]
  refine Matrix.inv_eq_right_inv (A := reducedLaplacian G u) ?_
  rw [reducedLaplacian_eq_treeIncidence_mul G hT]
  have hET : (treeIncidenceReal G)ᵀ * Einvᵀ = 1 := by
    rw [← Matrix.transpose_mul, inv_mul_treeIncidenceReal G hT, Matrix.transpose_one]
  calc (treeIncidenceReal G *
          (Matrix.diagonal (fun v₀ ↦ (uT v₀)⁻¹) + C * Matrix.diagonal (fun ℓ ↦ (uL ℓ)⁻¹) * Cᵀ) *
          (treeIncidenceReal G)ᵀ) *
        (Einvᵀ *
          (Matrix.diagonal uT - Matrix.diagonal uT * C * M⁻¹ * Cᵀ * Matrix.diagonal uT) * Einv)
      = treeIncidenceReal G *
          ((Matrix.diagonal (fun v₀ ↦ (uT v₀)⁻¹) + C * Matrix.diagonal (fun ℓ ↦ (uL ℓ)⁻¹) * Cᵀ) *
            (((treeIncidenceReal G)ᵀ * Einvᵀ) *
              (Matrix.diagonal uT - Matrix.diagonal uT * C * M⁻¹ * Cᵀ * Matrix.diagonal uT))) *
          Einv := by
        simp only [Matrix.mul_assoc]
    _ = treeIncidenceReal G * 1 * Einv := by rw [hET, Matrix.one_mul, hinner]
    _ = 1 := by rw [Matrix.mul_one, treeIncidenceReal_mul_inv G hT]

/-- **Second Todorov / Schur-Complement Identity (``)**:
when `IsTrailingSpanningTree G` and `∀ i, 0 < u i`,
`V(q; u) / U(u) = F(u, q) - B(u, q)ᵀ M(u)⁻¹ B(u, q)`. -/
theorem symanzikV_div_symanzikU_eq_schur
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    {u : Fin (L + n) → ℝ} (hu : ∀ i, 0 < u i) (q : Fin n → ℝ) :
    symanzikV G u q / symanzikU G u =
      treeQuadForm G u q -
        dotProduct (loopLinearVec G u q) ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u q) := by
  have hconn : (spanningTreeFinset G).Nonempty :=
    ⟨trailingTreeEdges n L, (isTrailingSpanningTree_iff G).mp hT⟩
  have hU_ne : symanzikU G u ≠ 0 := (symanzikU_pos G hconn hu).ne'
  have hM_ne : (loopMatrix G u).det ≠ 0 := (loopMatrix_det_pos G hu).ne'
  have hV_dot : symanzikV G u q = symanzikU G u * dotProduct q ((reducedLaplacian G u)⁻¹ *ᵥ q) := by
    rw [symanzikV_real]
    congr 1
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ by ring
  rw [hV_dot, mul_div_cancel_left₀ _ hU_ne,
    reducedLaplacian_inv_eq_woodbury G hT (fun i ↦ (hu i).ne') hM_ne]
  let y : Fin n → ℝ := (treeIncidenceReal G)⁻¹ *ᵥ q
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun v₀ ↦ u (Fin.natAdd L v₀))
  let C : Matrix (Fin n) (Fin L) ℝ := loopCycleMatrix G
  let M : Matrix (Fin L) (Fin L) ℝ := loopMatrix G u
  have h_sub :
      (((treeIncidenceReal G)⁻¹)ᵀ * (D - D * C * M⁻¹ * Cᵀ * D) * (treeIncidenceReal G)⁻¹) *ᵥ q =
        ((treeIncidenceReal G)⁻¹)ᵀ *ᵥ (D *ᵥ y - (D * C * M⁻¹ * Cᵀ * D) *ᵥ y) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    simp only [y, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
  have h1 : dotProduct q (((treeIncidenceReal G)⁻¹)ᵀ *ᵥ (D *ᵥ y)) = treeQuadForm G u q := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, treeQuadForm_def]
  have h2 :
      dotProduct q (((treeIncidenceReal G)⁻¹)ᵀ *ᵥ ((D * C * M⁻¹ * Cᵀ * D) *ᵥ y)) =
        dotProduct (loopLinearVec G u q) (M⁻¹ *ᵥ loopLinearVec G u q) := by
    have hB : loopLinearVec G u q = (Cᵀ * D) *ᵥ y := rfl
    have hDT : Dᵀ = D := Matrix.isSymm_diagonal _
    have hCTD : (Cᵀ * D)ᵀ = D * C := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, hDT]
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    change dotProduct y ((D * C * M⁻¹ * Cᵀ * D) *ᵥ y) =
      dotProduct (loopLinearVec G u q) (M⁻¹ *ᵥ loopLinearVec G u q)
    calc dotProduct y ((D * C * M⁻¹ * Cᵀ * D) *ᵥ y)
        = dotProduct y ((D * C) *ᵥ (M⁻¹ *ᵥ ((Cᵀ * D) *ᵥ y))) := by
          simp only [← Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = dotProduct (y ᵥ* (D * C)) (M⁻¹ *ᵥ loopLinearVec G u q) := by
          rw [Matrix.dotProduct_mulVec, hB]
      _ = dotProduct (loopLinearVec G u q) (M⁻¹ *ᵥ loopLinearVec G u q) := by
          rw [← Matrix.mulVec_transpose, ← hCTD, Matrix.transpose_transpose, ← hB]
  rw [h_sub, Matrix.mulVec_sub, dotProduct_sub, h1, h2]

/-- Cleared-denominator Todorov identity `V(q; u) = U(u) F(u, q) - B(u, q)ᵀ A(u) B(u, q)`
whenever `IsTrailingSpanningTree G` and `∀ i, 0 < u i`. -/
theorem symanzikV_eq_symanzikU_mul_treeQuadForm_sub
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    {u : Fin (L + n) → ℝ} (hu : ∀ i, 0 < u i) (q : Fin n → ℝ) :
    symanzikV G u q =
      symanzikU G u * treeQuadForm G u q -
        dotProduct (loopLinearVec G u q) (adjugateLoopMatrix G u *ᵥ loopLinearVec G u q) := by
  have hconn : (spanningTreeFinset G).Nonempty :=
    ⟨trailingTreeEdges n L, (isTrailingSpanningTree_iff G).mp hT⟩
  have hU_ne : symanzikU G u ≠ 0 := (symanzikU_pos G hconn hu).ne'
  have hdiv := symanzikV_div_symanzikU_eq_schur G hT hu q
  have hmul :
      symanzikV G u q =
        symanzikU G u *
          (treeQuadForm G u q -
            dotProduct (loopLinearVec G u q) ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u q)) := by
    field_simp [hU_ne] at hdiv ⊢
    exact hdiv
  rw [hmul, mul_sub, adjugateLoopMatrix_eq_symanzikU_smul_inv G hT hu, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul]

/-- Quadratic completion identity (``) for the loop-eliminated exponent when
`(loopMatrix G u).det ≠ 0`. -/
theorem quadForm_loopMatrix_sub_eq_of_det_ne_zero
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (u : Fin (L + n) → ℝ)
    (hM : (loopMatrix G u).det ≠ 0) (q : Fin n → ℝ) (w : Fin L → ℝ) :
    - ((∑ ℓ : Fin L, u (Fin.castAdd n ℓ) * w ℓ ^ 2) +
        ∑ v₀ : Fin n, u (Fin.natAdd L v₀) *
          ((treeIncidenceReal G)⁻¹ *ᵥ (q - loopIncidenceReal G *ᵥ w)) v₀ ^ 2) =
      - dotProduct (w - (loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u q)
          (loopMatrix G u *ᵥ (w - (loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u q)) +
        (- treeQuadForm G u q +
          dotProduct (loopLinearVec G u q) ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u q)) := by
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun v₀ ↦ u (Fin.natAdd L v₀))
  let C : Matrix (Fin n) (Fin L) ℝ := loopCycleMatrix G
  let M : Matrix (Fin L) (Fin L) ℝ := loopMatrix G u
  let y : Fin n → ℝ := (treeIncidenceReal G)⁻¹ *ᵥ q
  let B : Fin L → ℝ := loopLinearVec G u q
  let x : Fin L → ℝ := M⁻¹ *ᵥ B
  have hDT : Dᵀ = D := Matrix.isSymm_diagonal _
  have hMT : Mᵀ = M := (isSymm_loopMatrix G u).eq
  have hMx : M *ᵥ x = B := by
    dsimp [x]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (Ne.isUnit hM), Matrix.one_mulVec]
  have hy_sub : (treeIncidenceReal G)⁻¹ *ᵥ (q - loopIncidenceReal G *ᵥ w) = y - C *ᵥ w := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← loopCycleMatrix_def]
  have htree_sum :
      (∑ v₀ : Fin n, u (Fin.natAdd L v₀) *
          ((treeIncidenceReal G)⁻¹ *ᵥ (q - loopIncidenceReal G *ᵥ w)) v₀ ^ 2) =
        treeQuadForm G u q - 2 * dotProduct B w + dotProduct w ((Cᵀ * D * C) *ᵥ w) := by
    rw [hy_sub]
    have hdot :
        (∑ v₀ : Fin n, u (Fin.natAdd L v₀) * (y - C *ᵥ w) v₀ ^ 2) =
          dotProduct (y - C *ᵥ w) (D *ᵥ (y - C *ᵥ w)) := by
      simp only [dotProduct, Matrix.mulVec_diagonal, D]
      refine Finset.sum_congr rfl fun v₀ _ ↦ by ring
    rw [hdot, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct]
    have h1 : dotProduct y (D *ᵥ y) = treeQuadForm G u q := rfl
    have h3 : dotProduct (C *ᵥ w) (D *ᵥ y) = dotProduct B w := by
      calc dotProduct (C *ᵥ w) (D *ᵥ y)
          = dotProduct (w ᵥ* Cᵀ) (D *ᵥ y) := by rw [Matrix.vecMul_transpose]
        _ = dotProduct w (Cᵀ *ᵥ (D *ᵥ y)) := by rw [← Matrix.dotProduct_mulVec]
        _ = dotProduct w B := by rw [Matrix.mulVec_mulVec, ← loopLinearVec_def]
        _ = dotProduct B w := dotProduct_comm w B
    have h2 : dotProduct y (D *ᵥ (C *ᵥ w)) = dotProduct B w := by
      have hDC : D *ᵥ (C *ᵥ w) = (D * C) *ᵥ w := Matrix.mulVec_mulVec w D C
      rw [hDC, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_mul, hDT, ← loopLinearVec_def, dotProduct_comm]
    have h4 : dotProduct (C *ᵥ w) (D *ᵥ (C *ᵥ w)) = dotProduct w ((Cᵀ * D * C) *ᵥ w) := by
      calc dotProduct (C *ᵥ w) (D *ᵥ (C *ᵥ w))
          = dotProduct (w ᵥ* Cᵀ) (D *ᵥ (C *ᵥ w)) := by rw [Matrix.vecMul_transpose]
        _ = dotProduct w (Cᵀ *ᵥ (D *ᵥ (C *ᵥ w))) := by rw [← Matrix.dotProduct_mulVec]
        _ = dotProduct w ((Cᵀ * D * C) *ᵥ w) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1, h2, h3, h4]
    ring
  have hloop_sum :
      (∑ ℓ : Fin L, u (Fin.castAdd n ℓ) * w ℓ ^ 2) =
        dotProduct w (Matrix.diagonal (fun ℓ ↦ u (Fin.castAdd n ℓ)) *ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
  have hquad_w :
      dotProduct w (M *ᵥ w) =
        dotProduct w (Matrix.diagonal (fun ℓ ↦ u (Fin.castAdd n ℓ)) *ᵥ w) +
          dotProduct w ((Cᵀ * D * C) *ᵥ w) := by
    simp only [M, loopMatrix_def, Matrix.add_mulVec, dotProduct_add, C, D]
  have hcomp :
      dotProduct (w - x) (M *ᵥ (w - x)) =
        dotProduct w (M *ᵥ w) - 2 * dotProduct B w + dotProduct B x := by
    rw [Matrix.mulVec_sub, hMx, dotProduct_sub, sub_dotProduct, sub_dotProduct]
    have hxw : dotProduct x (M *ᵥ w) = dotProduct B w := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMT, hMx]
    have hxb : dotProduct x B = dotProduct B x := dotProduct_comm x B
    have hwb : dotProduct w B = dotProduct B w := dotProduct_comm w B
    rw [hxw, hxb, hwb]
    ring
  rw [htree_sum, hloop_sum]
  change - (dotProduct w (Matrix.diagonal (fun ℓ ↦ u (Fin.castAdd n ℓ)) *ᵥ w) +
      (treeQuadForm G u q - 2 * dotProduct B w + dotProduct w ((Cᵀ * D * C) *ᵥ w))) =
    - dotProduct (w - x) (M *ᵥ (w - x)) + (- treeQuadForm G u q + dotProduct B x)
  rw [hcomp, hquad_w]
  ring

/-- Quadratic completion identity (``) for the loop-eliminated exponent when
`∀ i, 0 < u i`. -/
theorem quadForm_loopMatrix_sub_eq
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    {u : Fin (L + n) → ℝ} (hu : ∀ i, 0 < u i) (q : Fin n → ℝ) (w : Fin L → ℝ) :
    - ((∑ ℓ : Fin L, u (Fin.castAdd n ℓ) * w ℓ ^ 2) +
        ∑ v₀ : Fin n, u (Fin.natAdd L v₀) *
          ((treeIncidenceReal G)⁻¹ *ᵥ (q - loopIncidenceReal G *ᵥ w)) v₀ ^ 2) =
      - dotProduct (w - (loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u q)
          (loopMatrix G u *ᵥ (w - (loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u q)) +
        (- treeQuadForm G u q +
          dotProduct (loopLinearVec G u q) ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u q)) :=
  quadForm_loopMatrix_sub_eq_of_det_ne_zero G u (loopMatrix_det_pos G hu).ne' q w

/-- Expresses `nearRedDimObjective G u np w` via `symanzikV G u np / symanzikU G u` and the
shifted loop quadratic form (`Sec:NearRedDim`). -/
theorem nearRedDimObjective_eq
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    {u : Fin (L + n) → ℝ} (hu : ∀ i, 0 < u i) (np : Fin n → ℤ) (w : Fin L → ℤ) :
    nearRedDimObjective G u np w =
      symanzikV G u (fun v ↦ (np v : ℝ)) / symanzikU G u +
        dotProduct
          (fun ℓ ↦ (w ℓ : ℝ) -
            ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (np v : ℝ))) ℓ)
          (loopMatrix G u *ᵥ
            fun ℓ ↦ (w ℓ : ℝ) -
              ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (np v : ℝ))) ℓ) := by
  rw [nearRedDimObjective_def, ← symanzikV_div_symanzikU_eq_schur G hT hu (fun v ↦ (np v : ℝ))]

end TodorovWoodbury

/-! ### Sectorized Barred Identities -/

section SectorizedBarred

/-- Reindexes the edge set of a directed multigraph along an equality of edge counts. -/
def castEdges {V : Type*} {I₁ I₂ : ℕ} (h : I₁ = I₂) (G : DirectedMultigraph V (Fin I₁)) :
    DirectedMultigraph V (Fin I₂) where
  src i := G.src (Fin.cast h.symm i)
  tgt i := G.tgt (Fin.cast h.symm i)

/-- Definitional expansion of `Papers.arxiv_2105_14425.castEdges`. -/
theorem castEdges_def {V : Type*} {I₁ I₂ : ℕ} (h : I₁ = I₂)
    (G : DirectedMultigraph V (Fin I₁)) :
    castEdges h G =
      ⟨fun i ↦ G.src (Fin.cast h.symm i), fun i ↦ G.tgt (Fin.cast h.symm i)⟩ := by rfl

@[simp]
theorem castEdges_rfl {V : Type*} {I : ℕ} (G : DirectedMultigraph V (Fin I)) :
    castEdges rfl G = G := by rfl

@[simp]
theorem castEdges_src {V : Type*} {I₁ I₂ : ℕ} (h : I₁ = I₂)
    (G : DirectedMultigraph V (Fin I₁)) (i : Fin I₂) :
    (castEdges h G).src i = G.src (Fin.cast h.symm i) := by rfl

@[simp]
theorem castEdges_tgt {V : Type*} {I₁ I₂ : ℕ} (h : I₁ = I₂)
    (G : DirectedMultigraph V (Fin I₁)) (i : Fin I₂) :
    (castEdges h G).tgt i = G.tgt (Fin.cast h.symm i) := by rfl

/-- Transport of `symanzikU` along `Papers.arxiv_2105_14425.castEdges`. -/
theorem symanzikU_castEdges {n I₁ I₂ : ℕ} (h : I₁ = I₂)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin I₁)) (u : Fin I₂ → ℝ) :
    symanzikU (castEdges h G) u = symanzikU G (fun i ↦ u (Fin.cast h i)) := by
  subst h
  rfl

/-- Transport of `symanzikV` along `Papers.arxiv_2105_14425.castEdges`. -/
theorem symanzikV_castEdges {n I₁ I₂ : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (h : I₁ = I₂) (G : DirectedMultigraph (Fin (n + 1)) (Fin I₁))
    (u : Fin I₂ → ℝ) (q : Fin n → E) :
    symanzikV (castEdges h G) u q = symanzikV G (fun i ↦ u (Fin.cast h i)) q := by
  subst h
  rfl

/-- Nonemptiness of `spanningTreeFinset` is preserved under
`Papers.arxiv_2105_14425.castEdges`. -/
theorem spanningTreeFinset_castEdges_nonempty {n I₁ I₂ : ℕ} (h : I₁ = I₂)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin I₁))
    (hconn : (spanningTreeFinset G).Nonempty) :
    (spanningTreeFinset (castEdges h G)).Nonempty := by
  subst h
  exact hconn

/-- Strict positivity of `barredU G t` on `(0, 1)^m` whenever `G` admits a spanning 1-tree. -/
theorem barredU_pos {n m : ℕ} (G : DirectedMultigraph (Fin (n + 1)) (Fin (m + 1)))
    (hconn : (spanningTreeFinset G).Nonempty) {t : Fin m → ℝ}
    (ht : ∀ j : Fin m, t j ∈ Set.Ioo (0 : ℝ) 1) :
    0 < barredU G t := by
  rw [barredU_def]
  exact symanzikU_pos G hconn (unitSectorCoord_pos m ht)

/-- Strict positivity of `barredU (castEdges hI G) t` on `(0, 1)^m` when
`IsTrailingSpanningTree G`. -/
theorem barredU_castEdges_pos {n L m : ℕ} (hI : L + n = m + 1)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    {t : Fin m → ℝ} (ht : ∀ j : Fin m, t j ∈ Set.Ioo (0 : ℝ) 1) :
    0 < barredU (castEdges hI G) t :=
  barredU_pos (castEdges hI G)
    (spanningTreeFinset_castEdges_nonempty hI G
      ⟨trailingTreeEdges n L, (isTrailingSpanningTree_iff G).mp hT⟩)
    ht

/-- Positive definiteness of the barred loop matrix `barredM hI G t` on `(0, 1)^m`. -/
theorem posDef_barredM {n L m : ℕ} (hI : L + n = m + 1)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) {t : Fin m → ℝ}
    (ht : ∀ j : Fin m, t j ∈ Set.Ioo (0 : ℝ) 1) :
    (barredM hI G t).PosDef := by
  rw [barredM_def]
  exact posDef_loopMatrix G fun i ↦ unitSectorCoord_pos m ht (Fin.cast hI i)

/-- Determinant identity `det M̄(t) = Ū(t)` on `(0, 1)^m` when `IsTrailingSpanningTree G`. -/
theorem det_barredM_eq_barredU {n L m : ℕ} (hI : L + n = m + 1)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    {t : Fin m → ℝ} (ht : ∀ j : Fin m, t j ∈ Set.Ioo (0 : ℝ) 1) :
    (barredM hI G t).det = barredU (castEdges hI G) t := by
  rw [barredM_def, barredU_def, symanzikU_castEdges]
  exact (symanzikU_eq_det_loopMatrix G hT
    fun i ↦ (unitSectorCoord_pos m ht (Fin.cast hI i)).ne').symm

/-- Adjugate-inverse relation `Ā(t) = Ū(t) • M̄(t)⁻¹` on `(0, 1)^m` when
`IsTrailingSpanningTree G`. -/
theorem barredA_eq_barredU_smul_inv {n L m : ℕ} (hI : L + n = m + 1)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    {t : Fin m → ℝ} (ht : ∀ j : Fin m, t j ∈ Set.Ioo (0 : ℝ) 1) :
    barredA hI G t = barredU (castEdges hI G) t • (barredM hI G t)⁻¹ := by
  rw [barredA_def, barredM_def, barredU_def, symanzikU_castEdges]
  exact adjugateLoopMatrix_eq_symanzikU_smul_inv G hT
    fun i ↦ unitSectorCoord_pos m ht (Fin.cast hI i)

/-- Sectorized Schur-complement identity
`V̄(q; t) / Ū(t) = F(ū(t), q) - B(ū(t), q)ᵀ M̄(t)⁻¹ B(ū(t), q)` on `(0, 1)^m` when
`IsTrailingSpanningTree G`. -/
theorem barredV_div_barredU_eq_schur {n L m : ℕ} (hI : L + n = m + 1)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    (q : Fin n → ℝ) {t : Fin m → ℝ} (ht : ∀ j : Fin m, t j ∈ Set.Ioo (0 : ℝ) 1) :
    barredV (castEdges hI G) q t / barredU (castEdges hI G) t =
      treeQuadForm G (fun i ↦ unitSectorCoord m t (Fin.cast hI i)) q -
        dotProduct (loopLinearVec G (fun i ↦ unitSectorCoord m t (Fin.cast hI i)) q)
          ((barredM hI G t)⁻¹ *ᵥ
            loopLinearVec G (fun i ↦ unitSectorCoord m t (Fin.cast hI i)) q) := by
  rw [barredV_def, barredU_def, barredM_def, symanzikV_castEdges, symanzikU_castEdges]
  exact symanzikV_div_symanzikU_eq_schur G hT
    (fun i ↦ unitSectorCoord_pos m ht (Fin.cast hI i)) q

/-- Sectorized Schur-complement identity for integer modes `np : Fin n → ℤ` in terms of
`barredBtilde hI G np t`. -/
theorem barredV_div_barredU_eq_schur_int {n L m : ℕ} (hI : L + n = m + 1)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    (np : Fin n → ℤ) {t : Fin m → ℝ} (ht : ∀ j : Fin m, t j ∈ Set.Ioo (0 : ℝ) 1) :
    barredV (castEdges hI G) (fun v ↦ (np v : ℝ)) t / barredU (castEdges hI G) t =
      treeQuadForm G (fun i ↦ unitSectorCoord m t (Fin.cast hI i)) (fun v ↦ (np v : ℝ)) -
        dotProduct (barredBtilde hI G np t) ((barredM hI G t)⁻¹ *ᵥ barredBtilde hI G np t) := by
  rw [barredBtilde_def]
  exact barredV_div_barredU_eq_schur hI G hT (fun v ↦ (np v : ℝ)) ht

/-- Cleared-denominator sectorized Todorov identity
`V̄(q; t) = Ū(t) F(ū(t), q) - B(ū(t), q)ᵀ Ā(t) B(ū(t), q)`. -/
theorem barredV_eq_barredU_mul_treeQuadForm_sub {n L m : ℕ} (hI : L + n = m + 1)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    (q : Fin n → ℝ) {t : Fin m → ℝ} (ht : ∀ j : Fin m, t j ∈ Set.Ioo (0 : ℝ) 1) :
    barredV (castEdges hI G) q t =
      barredU (castEdges hI G) t *
          treeQuadForm G (fun i ↦ unitSectorCoord m t (Fin.cast hI i)) q -
        dotProduct (loopLinearVec G (fun i ↦ unitSectorCoord m t (Fin.cast hI i)) q)
          (barredA hI G t *ᵥ
            loopLinearVec G (fun i ↦ unitSectorCoord m t (Fin.cast hI i)) q) := by
  rw [barredV_def, barredU_def, barredA_def, symanzikV_castEdges, symanzikU_castEdges]
  exact symanzikV_eq_symanzikU_mul_treeQuadForm_sub G hT
    (fun i ↦ unitSectorCoord_pos m ht (Fin.cast hI i)) q

/-- Cleared-denominator sectorized Todorov identity for integer modes `np : Fin n → ℤ` in terms of
`barredBtilde hI G np t` and `barredA hI G t`. -/
theorem barredV_eq_barredU_mul_treeQuadForm_sub_int {n L m : ℕ} (hI : L + n = m + 1)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    (np : Fin n → ℤ) {t : Fin m → ℝ} (ht : ∀ j : Fin m, t j ∈ Set.Ioo (0 : ℝ) 1) :
    barredV (castEdges hI G) (fun v ↦ (np v : ℝ)) t =
      barredU (castEdges hI G) t *
          treeQuadForm G (fun i ↦ unitSectorCoord m t (Fin.cast hI i)) (fun v ↦ (np v : ℝ)) -
        dotProduct (barredBtilde hI G np t) (barredA hI G t *ᵥ barredBtilde hI G np t) := by
  rw [barredBtilde_def]
  exact barredV_eq_barredU_mul_treeQuadForm_sub hI G hT (fun v ↦ (np v : ℝ)) ht

end SectorizedBarred

end Papers.arxiv_2105_14425
