module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Gondzio, Spyridon Pougkakiotis, John
   W. Pearson, "General-purpose preconditioning for regularized interior point methods",
   arXiv:2107.06822v1, https://arxiv.org/abs/2107.06822. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_06822.IPMApplications

/-!
# Convex Quadratic Programming, PDE Control, and Joint Witnesses (Section 4.2)

This module formalizes Section 4.2 of Jacek Gondzio, Spyridon Pougkakiotis, and John W. Pearson,
*"General-purpose preconditioning for regularized interior point methods"* (`arXiv:2107.06822v2`),
together with intended-domain joint non-vacuity witnesses for the general saddle-point and
PDE-control quadratic programming regimes, under standard Lean axioms.

## Main declarations

- **Section 4.2 (Convex QP & PDE-control block Hessian)**: `qpBarrierHessian`,
  `posDef_qp_choleskySaddlePrecond`, `posDef_qp_ldlSaddlePrecond`,
  `qp_sparsifiedSaddleMatrix_factorization`, `qp_spectral_analysis_saddleBlockPrecond`,
  `pdeBlockHessian3`, `pdeControlFinEquiv`, `pdeControlHessian`, `isSymm_pdeBlockHessian3`,
  `dotProduct_mulVec_pdeBlockHessian3`, `posSemidef_pdeBlockHessian3`, `isSymm_pdeControlHessian`,
  `posSemidef_pdeControlHessian`, `pdeDiagMassHessian`, `isSymm_pdeDiagMassHessian`,
  `posSemidef_pdeDiagMassHessian`, `posDef_pdeDiagMass_ldlSaddlePrecond`,
  `pdeDiagMass_ldlPrecondSaddle_factorization`, `pdeDiagMass_spectral_analysis_ldlSaddlePrecond`.
- **Intended-domain witnesses**: `exists_joint_saddle_and_normal_witness`,
  `exists_pde_control_qp_witness`.

## Source correspondence

- ``, `` (Section 4.2): `qpBarrierHessian`,
  `posDef_qp_choleskySaddlePrecond`, `posDef_qp_ldlSaddlePrecond`,
  `qp_sparsifiedSaddleMatrix_factorization`, `qp_spectral_analysis_saddleBlockPrecond`,
  `pdeBlockHessian3`, `pdeControlHessian`, `pdeDiagMassHessian`,
  `posDef_pdeDiagMass_ldlSaddlePrecond`, `pdeDiagMass_ldlPrecondSaddle_factorization`,
  `pdeDiagMass_spectral_analysis_ldlSaddlePrecond`.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped MatrixOrder

namespace Papers.arxiv_2107_06822

/-! ### 1. Convex Quadratic Programming and PDE-Control Block Hessian (Section 4.2) -/

/-- Augmented QP barrier Hessian $Q = H + \mathrm{diag}(z^{\mathcal{I}} / x^{\mathcal{I}},
0_{\mathcal{F}})$. -/
noncomputable def qpBarrierHessian {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (inI : Finset (Fin n))
    (x z : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  H + lpHessian inI x z

/-- Definitional unfolding of `qpBarrierHessian`. -/
theorem qpBarrierHessian_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (inI : Finset (Fin n))
    (x z : Fin n → ℝ) : qpBarrierHessian H inI x z = H + lpHessian inI x z := by rfl

/-- Reduction of `qpBarrierHessian` to `lpHessian` when `H = 0`. -/
@[simp]
theorem qpBarrierHessian_zero {n : ℕ} (inI : Finset (Fin n)) (x z : Fin n → ℝ) :
    qpBarrierHessian (0 : Matrix (Fin n) (Fin n) ℝ) inI x z = lpHessian inI x z := by
  rw [qpBarrierHessian_def, zero_add]

/-- Symmetry of `qpBarrierHessian` when `H` is symmetric. -/
theorem isSymm_qpBarrierHessian {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (inI : Finset (Fin n)) (x z : Fin n → ℝ) : (qpBarrierHessian H inI x z).IsSymm := by
  rw [qpBarrierHessian_def]; exact hH.add (isSymm_lpHessian inI x z)

/-- Positive semidefiniteness of `qpBarrierHessian` for positive semidefinite `H` and valid
barrier iterates. -/
theorem posSemidef_qpBarrierHessian {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosSemidef)
    {inI : Finset (Fin n)} {x z : Fin n → ℝ} (hx : ∀ i ∈ inI, 0 < x i ∧ 0 ≤ z i) :
    (qpBarrierHessian H inI x z).PosSemidef := by
  rw [qpBarrierHessian_def]; exact hH.add (posSemidef_lpHessian hx)

/-- Positive definiteness of $P_{AS,(k_c,k_r)}^C$ for convex QP. -/
theorem posDef_qp_choleskySaddlePrecond {n m kc kr : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) {inI : Finset (Fin n)} {x z : Fin n → ℝ}
    (hx : ∀ i ∈ inI, 0 < x i ∧ 0 ≤ z i) (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (Pr : Equiv.Perm (Fin m)) (hkc : kc ≤ n) (hkr : kr ≤ m) {ρ δ : ℝ} (hρ : 0 < ρ)
    (hδ : 0 < δ) :
    (choleskySaddlePrecond (qpBarrierHessian H inI x z) A Pc Pr hkc hkr ρ δ).PosDef :=
  posDef_choleskySaddlePrecond (posSemidef_qpBarrierHessian hH hx) A Pc Pr hkc hkr hρ hδ

/-- Positive definiteness of $P_{AS,(|\mathcal{N}|,0)}^L$ for convex QP. -/
theorem posDef_qp_ldlSaddlePrecond {n m kc : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosSemidef)
    {inI : Finset (Fin n)} {x z : Fin n → ℝ} (hx : ∀ i ∈ inI, 0 < x i ∧ 0 ≤ z i)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) {ρ δ : ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) :
    (ldlSaddlePrecond (qpBarrierHessian H inI x z) A Pc hkc ρ δ).PosDef :=
  posDef_ldlSaddlePrecond (posSemidef_qpBarrierHessian hH hx) A Pc hkc hρ hδ

/-- Quasi-definite $L D L^\top$ factorization and $\{-1, 1\}$ spectrum for $\widehat{P}_K$ applied
to convex QP. -/
theorem qp_sparsifiedSaddleMatrix_factorization {n m kc : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) {inI : Finset (Fin n)} {x z : Fin n → ℝ}
    (hx : ∀ i ∈ inI, 0 < x i ∧ 0 ≤ z i) (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (hkc : kc ≤ n) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    ∃ (L : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) (d : Fin n ⊕ Fin m → ℝ),
      (L.submatrix ofLex ofLex).IsLowerTriangular ∧
      (∀ i, L i i = 1) ∧
      (∀ i, (∃ a, i = Sum.inl a ∧ d i < 0) ∨ (∃ b, i = Sum.inr b ∧ 0 < d i)) ∧
      L * Matrix.diagonal d * Lᵀ = sparsifiedSaddleMatrix (qpBarrierHessian H inI x z) A Pc hkc
        ρ δ ∧
      (∀ lam ∈ spectrum ℝ
          ((factorPrecond L d)⁻¹ * sparsifiedSaddleMatrix (qpBarrierHessian H inI x z) A Pc
            hkc ρ δ * ((factorPrecond L d)⁻¹)ᵀ),
        lam = -1 ∨ lam = 1) := by
  obtain ⟨L, d, hL, hdiag, hd, hfac⟩ :=
    sparsifiedSaddleMatrix_factorization (posSemidef_qpBarrierHessian hH hx) A Pc hkc hρ hδ
  exact ⟨L, d, hL, hdiag, hd, hfac,
    (spectrum_sparsifiedFactorPrecond A Pc hkc ρ δ hL hdiag hd hfac).1⟩

/-- Spectral enclosure for $P_{AS}$ applied to convex quadratic programming. -/
theorem qp_spectral_analysis_saddleBlockPrecond {n m kc kr : ℕ} (hn : 0 < n) (hm : 0 < m)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosSemidef) {inI : Finset (Fin n)}
    {x z : Fin n → ℝ} (hx : ∀ i ∈ inI, 0 < x i ∧ 0 ≤ z i) (A : Matrix (Fin m) (Fin n) ℝ)
    (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m)) (hkc : kc ≤ n) (hkr : kr ≤ m)
    (diag1 diag2 : Bool) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    let Q := qpBarrierHessian H inI x z
    let hQ := posSemidef_qpBarrierHessian hH hx
    let hF := (posDef_symmRegHessian hQ Pc hkc diag1 diag2 hρ).isHermitian
    let hM := (posDef_symmNormalPrecondOrig hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ).isHermitian
    let α_F := hF.isSymm.minEigenvalue
    let β_F := hF.isSymm.maxEigenvalue
    let α_NE := hM.isSymm.minEigenvalue
    let β_NE := hM.isSymm.maxEigenvalue
    let I_minus := Set.Icc (-β_F - Real.sqrt β_NE) (-α_F)
    let I_plus :=
      Set.Icc ((1 / 2 : ℝ) * (-β_F + Real.sqrt (β_F ^ 2 + 4 * α_NE))) (1 + Real.sqrt (β_NE - 1))
    (0 < α_F ∧ α_F ≤ 1 ∧ 1 ≤ β_F ∧ 0 < α_NE ∧ α_NE ≤ β_NE ∧ 1 ≤ β_NE) ∧
      (∀ lam ∈ spectrum ℝ ((saddleBlockPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ)⁻¹ *
          saddleMatrix Q A ρ δ), lam ∈ I_minus ∪ I_plus) := by
  intro Q hQ hF hM α_F β_F α_NE β_NE I_minus I_plus
  have h31 := spectral_analysis_saddleBlockPrecond hn hm hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ
  exact ⟨h31.1, h31.2.2.2.1⟩

/-- $3 \times 3$ block Hessian of an $L^1/L^2$-regularized PDE optimal control QP. -/
def pdeBlockHessian3 {d : ℕ} (JM : Matrix (Fin d) (Fin d) ℝ) (α₂ : ℝ) :
    Matrix ((Fin d ⊕ Fin d) ⊕ Fin d) ((Fin d ⊕ Fin d) ⊕ Fin d) ℝ :=
  Matrix.fromBlocks3 JM 0 0 0 (α₂ • JM) (-(α₂ • JM)) 0 (-(α₂ • JM)) (α₂ • JM)

/-- Definitional unfolding of `pdeBlockHessian3`. -/
theorem pdeBlockHessian3_def {d : ℕ} (JM : Matrix (Fin d) (Fin d) ℝ) (α₂ : ℝ) :
    pdeBlockHessian3 JM α₂ =
      Matrix.fromBlocks3 JM 0 0 0 (α₂ • JM) (-(α₂ • JM)) 0 (-(α₂ • JM)) (α₂ • JM) := by rfl

/-- Canonical equivalence `(Fin d ⊕ Fin d) ⊕ Fin d ≃ Fin (3 * d)`. -/
def pdeControlFinEquiv (d : ℕ) : (Fin d ⊕ Fin d) ⊕ Fin d ≃ Fin (3 * d) :=
  ((finSumFinEquiv.sumCongr (Equiv.refl (Fin d))).trans finSumFinEquiv).trans
    (finCongr (by omega))

/-- Definitional unfolding of `pdeControlFinEquiv`. -/
theorem pdeControlFinEquiv_def (d : ℕ) :
    pdeControlFinEquiv d =
      ((finSumFinEquiv.sumCongr (Equiv.refl (Fin d))).trans finSumFinEquiv).trans
        (finCongr (by omega)) := by rfl

/-- Flattened $3d \times 3d$ PDE-control Hessian `pdeControlHessian JM α₂` on `Fin (3 * d)`. -/
def pdeControlHessian {d : ℕ} (JM : Matrix (Fin d) (Fin d) ℝ) (α₂ : ℝ) :
    Matrix (Fin (3 * d)) (Fin (3 * d)) ℝ :=
  (pdeBlockHessian3 JM α₂).submatrix (pdeControlFinEquiv d).symm (pdeControlFinEquiv d).symm

/-- Definitional unfolding of `pdeControlHessian`. -/
theorem pdeControlHessian_def {d : ℕ} (JM : Matrix (Fin d) (Fin d) ℝ) (α₂ : ℝ) :
    pdeControlHessian JM α₂ =
      (pdeBlockHessian3 JM α₂).submatrix (pdeControlFinEquiv d).symm
        (pdeControlFinEquiv d).symm := by rfl

/-- Symmetry of `pdeBlockHessian3` when `JM` is symmetric. -/
theorem isSymm_pdeBlockHessian3 {d : ℕ} {JM : Matrix (Fin d) (Fin d) ℝ} (hJM : JM.IsSymm)
    (α₂ : ℝ) : (pdeBlockHessian3 JM α₂).IsSymm := by
  rw [pdeBlockHessian3_def, IsSymm, fromBlocks3_transpose, transpose_zero, transpose_neg,
    transpose_smul, hJM.eq]

/-- Quadratic-form identity for the $3 \times 3$ PDE-control Hessian:
$u^\top H u = u_1^\top J_M u_1 + \alpha_2 (u_2 - u_3)^\top J_M (u_2 - u_3)$. -/
theorem dotProduct_mulVec_pdeBlockHessian3 {d : ℕ} (JM : Matrix (Fin d) (Fin d) ℝ) (α₂ : ℝ)
    (u₁ u₂ u₃ : Fin d → ℝ) :
    Matrix.vec3 u₁ u₂ u₃ ⬝ᵥ (pdeBlockHessian3 JM α₂ *ᵥ Matrix.vec3 u₁ u₂ u₃) =
      u₁ ⬝ᵥ (JM *ᵥ u₁) + α₂ * ((u₂ - u₃) ⬝ᵥ (JM *ᵥ (u₂ - u₃))) := by
  rw [pdeBlockHessian3_def, fromBlocks3_mulVec_vec3, dotProduct_vec3]
  simp only [zero_mulVec, add_zero, zero_add, neg_mulVec, smul_mulVec, dotProduct_add,
    dotProduct_neg, dotProduct_smul, smul_eq_mul, dotProduct_sub, mulVec_sub, sub_dotProduct]
  ring

/-- Positive semidefiniteness of `pdeBlockHessian3` for positive semidefinite `JM` and `0 ≤ α₂`. -/
theorem posSemidef_pdeBlockHessian3 {d : ℕ} {JM : Matrix (Fin d) (Fin d) ℝ} (hJM : JM.PosSemidef)
    {α₂ : ℝ} (hα : 0 ≤ α₂) : (pdeBlockHessian3 JM α₂).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (isSymm_pdeBlockHessian3 hJM.isHermitian.isSymm α₂)) fun u ↦ ?_
  rw [star_trivial]
  let u₁ : Fin d → ℝ := fun i ↦ u (Sum.inl (Sum.inl i))
  let u₂ : Fin d → ℝ := fun j ↦ u (Sum.inl (Sum.inr j))
  let u₃ : Fin d → ℝ := fun k ↦ u (Sum.inr k)
  rw [← Matrix.vec3_surjective u, dotProduct_mulVec_pdeBlockHessian3]
  exact add_nonneg (by simpa [star_trivial] using hJM.dotProduct_mulVec_nonneg u₁)
    (mul_nonneg hα (by simpa [star_trivial] using hJM.dotProduct_mulVec_nonneg (u₂ - u₃)))

/-- Symmetry of `pdeControlHessian` when `JM` is symmetric. -/
theorem isSymm_pdeControlHessian {d : ℕ} {JM : Matrix (Fin d) (Fin d) ℝ} (hJM : JM.IsSymm)
    (α₂ : ℝ) : (pdeControlHessian JM α₂).IsSymm := by
  rw [pdeControlHessian_def]; exact (isSymm_pdeBlockHessian3 hJM α₂).submatrix _

/-- Positive semidefiniteness of `pdeControlHessian` for positive semidefinite `JM` and `0 ≤ α₂`.
-/
theorem posSemidef_pdeControlHessian {d : ℕ} {JM : Matrix (Fin d) (Fin d) ℝ} (hJM : JM.PosSemidef)
    {α₂ : ℝ} (hα : 0 ≤ α₂) : (pdeControlHessian JM α₂).PosSemidef := by
  rw [pdeControlHessian_def]
  exact (posSemidef_pdeBlockHessian3 hJM hα).submatrix (pdeControlFinEquiv d).symm

/-- Diagonal mass-matrix approximation $\widetilde{H}$ of the PDE-control Hessian using
$\widetilde{J}_M = \mathrm{Diag}(J_M)$. -/
def pdeDiagMassHessian {d : ℕ} (JM : Matrix (Fin d) (Fin d) ℝ) (α₂ : ℝ) :
    Matrix (Fin (3 * d)) (Fin (3 * d)) ℝ :=
  pdeControlHessian (Matrix.diagonal JM.diag) α₂

/-- Definitional unfolding of `pdeDiagMassHessian`. -/
theorem pdeDiagMassHessian_def {d : ℕ} (JM : Matrix (Fin d) (Fin d) ℝ) (α₂ : ℝ) :
    pdeDiagMassHessian JM α₂ = pdeControlHessian (Matrix.diagonal JM.diag) α₂ := by rfl

/-- Symmetry of `pdeDiagMassHessian`. -/
theorem isSymm_pdeDiagMassHessian {d : ℕ} (JM : Matrix (Fin d) (Fin d) ℝ) (α₂ : ℝ) :
    (pdeDiagMassHessian JM α₂).IsSymm := by
  rw [pdeDiagMassHessian_def]; exact isSymm_pdeControlHessian (isSymm_diagonal JM.diag) α₂

/-- Positive semidefiniteness of `pdeDiagMassHessian` for positive semidefinite `JM` and `0 ≤ α₂`.
-/
theorem posSemidef_pdeDiagMassHessian {d : ℕ} {JM : Matrix (Fin d) (Fin d) ℝ} (hJM : JM.PosSemidef)
    {α₂ : ℝ} (hα : 0 ≤ α₂) : (pdeDiagMassHessian JM α₂).PosSemidef := by
  rw [pdeDiagMassHessian_def]
  refine posSemidef_pdeControlHessian (PosSemidef.diagonal fun i ↦ ?_) hα
  simpa [mulVec, dotProduct, Pi.single_apply] using hJM.dotProduct_mulVec_nonneg (Pi.single i 1)

/-- Positive definiteness of $\widehat{P}_{AS,(|\mathcal{N}|,0)}^L$ formed from
`pdeDiagMassHessian`. -/
theorem posDef_pdeDiagMass_ldlSaddlePrecond {d m kc : ℕ} {JM : Matrix (Fin d) (Fin d) ℝ}
    (hJM : JM.PosSemidef) {α₂ : ℝ} (hα : 0 ≤ α₂) {inI : Finset (Fin (3 * d))}
    {x z : Fin (3 * d) → ℝ} (hx : ∀ i ∈ inI, 0 < x i ∧ 0 ≤ z i) (A : Matrix (Fin m) (Fin (3 * d)) ℝ)
    (Pc : Equiv.Perm (Fin (3 * d))) (hkc : kc ≤ 3 * d) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    (ldlSaddlePrecond (qpBarrierHessian (pdeDiagMassHessian JM α₂) inI x z) A Pc hkc ρ δ).PosDef :=
  posDef_qp_ldlSaddlePrecond (posSemidef_pdeDiagMassHessian hJM hα) hx A Pc hkc hρ hδ

/-- Implicit $L D L^\top$ factorization of $\widetilde{P}_{NE}$ for `pdeDiagMassHessian`. -/
theorem pdeDiagMass_ldlPrecondSaddle_factorization {d m kc : ℕ} {JM : Matrix (Fin d) (Fin d) ℝ}
    (hJM : JM.PosSemidef) {α₂ : ℝ} (hα : 0 ≤ α₂) {inI : Finset (Fin (3 * d))}
    {x z : Fin (3 * d) → ℝ} (hx : ∀ i ∈ inI, 0 < x i ∧ 0 ≤ z i) (A : Matrix (Fin m) (Fin (3 * d)) ℝ)
    (Pc : Equiv.Perm (Fin (3 * d))) (hkc : kc ≤ 3 * d) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    ∃ (L : Matrix (Fin (3 * d - kc) ⊕ Fin m) (Fin (3 * d - kc) ⊕ Fin m) ℝ)
      (diag : Fin (3 * d - kc) ⊕ Fin m → ℝ),
      (L.submatrix ofLex ofLex).IsLowerTriangular ∧
      (∀ i, L i i = 1) ∧
      (∀ i, (∃ a, i = Sum.inl a ∧ diag i < 0) ∨ (∃ b, i = Sum.inr b ∧ 0 < diag i)) ∧
      L * Matrix.diagonal diag * Lᵀ =
        ldlPrecondSaddle (qpBarrierHessian (pdeDiagMassHessian JM α₂) inI x z) A Pc hkc false ρ δ :=
  ldlPrecondSaddle_factorization
    (posSemidef_qpBarrierHessian (posSemidef_pdeDiagMassHessian hJM hα) hx) A Pc hkc false hρ hδ

/-- Spectral enclosure for $\widehat{P}_{AS,(|\mathcal{N}|,0)}^L$ using
`pdeDiagMassHessian`. -/
theorem pdeDiagMass_spectral_analysis_ldlSaddlePrecond {d m kc : ℕ} (hd : 0 < d) (hm : 0 < m)
    {JM : Matrix (Fin d) (Fin d) ℝ} (hJM : JM.PosSemidef) {α₂ : ℝ} (hα : 0 ≤ α₂)
    {inI : Finset (Fin (3 * d))} {x z : Fin (3 * d) → ℝ} (hx : ∀ i ∈ inI, 0 < x i ∧ 0 ≤ z i)
    (A : Matrix (Fin m) (Fin (3 * d)) ℝ) (Pc : Equiv.Perm (Fin (3 * d))) (hkc : kc ≤ 3 * d)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    let Q := qpBarrierHessian (pdeDiagMassHessian JM α₂) inI x z
    let hQ := posSemidef_qpBarrierHessian (posSemidef_pdeDiagMassHessian hJM hα) hx
    let hF := (posDef_symmRegHessian hQ Pc hkc true false hρ).isHermitian
    let hM :=
      (posDef_symmNormalPrecondOrig hQ A Pc 1 hkc (Nat.zero_le m) true false hρ hδ).isHermitian
    let α_F := hF.isSymm.minEigenvalue
    let β_F := hF.isSymm.maxEigenvalue
    let α_NE := hM.isSymm.minEigenvalue
    let β_NE := hM.isSymm.maxEigenvalue
    let I_minus := Set.Icc (-β_F - Real.sqrt β_NE) (-α_F)
    let I_plus :=
      Set.Icc ((1 / 2 : ℝ) * (-β_F + Real.sqrt (β_F ^ 2 + 4 * α_NE))) (1 + Real.sqrt (β_NE - 1))
    (0 < α_F ∧ α_F ≤ 1 ∧ 1 ≤ β_F ∧ 0 < α_NE ∧ α_NE ≤ β_NE ∧ 1 ≤ β_NE) ∧
      (∀ lam ∈ spectrum ℝ ((ldlSaddlePrecond Q A Pc hkc ρ δ)⁻¹ * saddleMatrix Q A ρ δ),
        lam ∈ I_minus ∪ I_plus) := by
  intro Q hQ hF hM α_F β_F α_NE β_NE I_minus I_plus
  simpa only [ldlSaddlePrecond_def] using
    qp_spectral_analysis_saddleBlockPrecond (by omega : 0 < 3 * d) hm
      (posSemidef_pdeDiagMassHessian hJM hα) hx A Pc 1 hkc (Nat.zero_le m) true false hρ hδ

/-! ### 2. Intended-Domain Joint Non-Vacuity Witnesses (General Saddle & PDE-Control QP) -/

/-- Joint intended-domain witness: non-diagonal SPD $3 \times 3$ matrix `Q`, full-row-rank
$2 \times 3$ matrix `A`, non-identity `Pc ≠ 1`, `Pr ≠ 1`, `kc = 1`, `kr = 1`, `ρ = 1`, `δ = 1`,
jointly satisfying `PosDef`, `PosSemidef`, non-diagonality, `HasFullRowRank`, positive definiteness
of `saddleBlockPrecond` and `ldlSaddlePrecond`, `IsUnit` of `ldlPrecondSaddle` and
`sparsifiedSaddleMatrix`, the normal-equation and saddle spectral bounds, and factorization. -/
theorem exists_joint_saddle_and_normal_witness :
    ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (A : Matrix (Fin 2) (Fin 3) ℝ)
      (Pc : Equiv.Perm (Fin 3)) (Pr : Equiv.Perm (Fin 2))
      (hQ : Q.PosSemidef) (hkc : 1 ≤ 3) (hkr : 1 ≤ 2),
      Q.PosDef ∧
      (∀ d : Fin 3 → ℝ, Q ≠ Matrix.diagonal d) ∧
      A.HasFullRowRank ∧
      Pc ≠ 1 ∧
      Pr ≠ 1 ∧
      (saddleBlockPrecond Q A Pc Pr hkc hkr true true 1 1).PosDef ∧
      (ldlSaddlePrecond Q A Pc hkc 1 1).PosDef ∧
      IsUnit (ldlPrecondSaddle Q A Pc hkc false 1 1) ∧
      IsUnit (sparsifiedSaddleMatrix Q A Pc hkc 1 1) ∧
      (2 - (2 * 1 + 1) ≤ Multiset.count (1 : ℝ)
        ((permNormalPrecond Q A Pc Pr hkc hkr true true 1 1)⁻¹ *
          (Pr.permMatrix ℝ * approxNormalMatrix Q A Pc hkc true true 1 1 *
            (Pr.permMatrix ℝ)ᵀ)).charpoly.roots) ∧
      (∀ lam ∈ spectrum ℝ
          ((saddleBlockPrecond Q A Pc Pr hkc hkr true true 1 1)⁻¹ * saddleMatrix Q A 1 1),
        let hF := (posDef_symmRegHessian hQ Pc hkc true true zero_lt_one).isHermitian
        let hM :=
          (posDef_symmNormalPrecondOrig hQ A Pc Pr hkc hkr true true zero_lt_one
            zero_lt_one).isHermitian
        let α_F := hF.isSymm.minEigenvalue
        let β_F := hF.isSymm.maxEigenvalue
        let α_NE := hM.isSymm.minEigenvalue
        let β_NE := hM.isSymm.maxEigenvalue
        lam ∈ Set.Icc (-β_F - Real.sqrt β_NE) (-α_F) ∪
          Set.Icc ((1 / 2 : ℝ) * (-β_F + Real.sqrt (β_F ^ 2 + 4 * α_NE)))
            (1 + Real.sqrt (β_NE - 1))) ∧
      (∃ (L : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ) (d : Fin 3 ⊕ Fin 2 → ℝ),
        (L.submatrix ofLex ofLex).IsLowerTriangular ∧ (∀ i, L i i = 1) ∧
        (∀ i, (∃ a, i = Sum.inl a ∧ d i < 0) ∨ (∃ b, i = Sum.inr b ∧ 0 < d i)) ∧
        L * Matrix.diagonal d * Lᵀ = sparsifiedSaddleMatrix Q A Pc hkc 1 1 ∧
        (∀ lam ∈ spectrum ℝ ((factorPrecond L d)⁻¹ * sparsifiedSaddleMatrix Q A Pc hkc 1 1 *
            ((factorPrecond L d)⁻¹)ᵀ),
          lam = -1 ∨ lam = 1)) := by
  let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = j then (3 : ℝ) else 1
  let A : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if j.val = i.val then (1 : ℝ) else if j.val = 2 then 1 else 0
  let Pc : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let Pr : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hQ_pd : Q.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr ?_) fun v hv ↦ ?_
    · ext i j; simp [Q, eq_comm]
    · rw [star_trivial]
      have hid : v ⬝ᵥ (Q *ᵥ v) =
          2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + (v 0 + v 1 + v 2) ^ 2 := by
        simp [Q, dotProduct, mulVec, Fin.sum_univ_three]; ring
      have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
        by_contra h0; push Not at h0; exact hv (by ext i; fin_cases i <;> simp [h0])
      rw [hid]
      rcases hne with h | h | h <;>
        nlinarith [sq_pos_of_ne_zero h, sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2),
          sq_nonneg (v 0 + v 1 + v 2)]
  have hQ : Q.PosSemidef := hQ_pd.posSemidef
  have hA_full : A.HasFullRowRank :=
    hasFullRowRank_iff_transpose_mulVec_injective.mpr fun y₁ y₂ hy ↦ by
      have h0 := congrFun hy 0; have h1 := congrFun hy 1
      simp only [Matrix.mulVec, dotProduct, transpose_apply, Fin.sum_univ_two, A, Matrix.of_apply]
        at h0 h1
      norm_num at h0 h1; ext i; fin_cases i <;> [exact h0; exact h1]
  have hkc : (1 : ℕ) ≤ 3 := by decide
  have hkr : (1 : ℕ) ≤ 2 := by decide
  have h21 := spectral_analysis_normalPrecond hQ A Pc Pr hkc hkr true true zero_lt_one zero_lt_one
  have h31 := spectral_analysis_saddleBlockPrecond (by decide : 0 < 3) (by decide : 0 < 2) hQ A Pc
    Pr hkc hkr true true zero_lt_one zero_lt_one
  obtain ⟨L, d, hL, hdiag, hd, hfac⟩ :=
    sparsifiedSaddleMatrix_factorization hQ A Pc hkc zero_lt_one zero_lt_one
  exact ⟨Q, A, Pc, Pr, hQ, hkc, hkr, hQ_pd,
    fun d h ↦ by have h01 := congrFun (congrFun h 0) 1; simp [Q] at h01,
    hA_full,
    fun h ↦ by have := congrArg (fun p : Equiv.Perm (Fin 3) ↦ p 0) h; simp [Pc] at this,
    fun h ↦ by have := congrArg (fun p : Equiv.Perm (Fin 2) ↦ p 0) h; simp [Pr] at this,
    posDef_saddleBlockPrecond hQ A Pc Pr hkc hkr true true zero_lt_one zero_lt_one,
    posDef_ldlSaddlePrecond hQ A Pc hkc zero_lt_one zero_lt_one,
    isUnit_ldlPrecondSaddle hQ A Pc hkc false zero_lt_one zero_lt_one,
    isUnit_sparsifiedSaddleMatrix hQ A Pc hkc zero_lt_one zero_lt_one,
    h21.1, h31.2.2.2.1,
    ⟨L, d, hL, hdiag, hd, hfac,
      (spectrum_sparsifiedFactorPrecond A Pc hkc 1 1 hL hdiag hd hfac).1⟩⟩

/-- Concrete $d = 2$ PDE-control QP witness with non-diagonal SPD mass matrix $J_M$, showing
`pdeControlHessian JM 1` is positive semidefinite, non-diagonal, and singular,
`pdeDiagMassHessian JM 1` is positive semidefinite and non-diagonal, and their augmented
`qpBarrierHessian` admits `choleskySaddlePrecond`, `ldlSaddlePrecond`, and
`sparsifiedSaddleMatrix_factorization`. -/
theorem exists_pde_control_qp_witness :
    ∃ (JM : Matrix (Fin 2) (Fin 2) ℝ) (inI : Finset (Fin 6)) (x z : Fin 6 → ℝ)
      (A : Matrix (Fin 2) (Fin 6) ℝ) (Pc : Equiv.Perm (Fin 6)) (Pr : Equiv.Perm (Fin 2)),
      JM.PosDef ∧
      (∀ d : Fin 2 → ℝ, JM ≠ Matrix.diagonal d) ∧
      (pdeControlHessian JM 1).PosSemidef ∧
      (∀ d : Fin 6 → ℝ, pdeControlHessian JM 1 ≠ Matrix.diagonal d) ∧
      ¬ IsUnit (pdeControlHessian JM 1) ∧
      (pdeDiagMassHessian JM 1).PosSemidef ∧
      (∀ d : Fin 6 → ℝ, pdeDiagMassHessian JM 1 ≠ Matrix.diagonal d) ∧
      (choleskySaddlePrecond (qpBarrierHessian (pdeControlHessian JM 1) inI x z)
        A Pc Pr (by decide : 2 ≤ 6) (by decide : 0 ≤ 2) 1 1).PosDef ∧
      (ldlSaddlePrecond (qpBarrierHessian (pdeControlHessian JM 1) inI x z)
        A Pc (by decide : 2 ≤ 6) 1 1).PosDef ∧
      (ldlSaddlePrecond (qpBarrierHessian (pdeDiagMassHessian JM 1) inI x z)
        A Pc (by decide : 2 ≤ 6) 1 1).PosDef ∧
      (∃ (L : Matrix (Fin 6 ⊕ Fin 2) (Fin 6 ⊕ Fin 2) ℝ) (d : Fin 6 ⊕ Fin 2 → ℝ),
        (L.submatrix ofLex ofLex).IsLowerTriangular ∧ (∀ i, L i i = 1) ∧
        (∀ i, (∃ a, i = Sum.inl a ∧ d i < 0) ∨ (∃ b, i = Sum.inr b ∧ 0 < d i)) ∧
        L * Matrix.diagonal d * Lᵀ = sparsifiedSaddleMatrix
          (qpBarrierHessian (pdeControlHessian JM 1) inI x z) A Pc (by decide : 2 ≤ 6) 1 1) ∧
      (∃ (L : Matrix (Fin 6 ⊕ Fin 2) (Fin 6 ⊕ Fin 2) ℝ) (d : Fin 6 ⊕ Fin 2 → ℝ),
        (L.submatrix ofLex ofLex).IsLowerTriangular ∧ (∀ i, L i i = 1) ∧
        (∀ i, (∃ a, i = Sum.inl a ∧ d i < 0) ∨ (∃ b, i = Sum.inr b ∧ 0 < d i)) ∧
        L * Matrix.diagonal d * Lᵀ = sparsifiedSaddleMatrix
          (qpBarrierHessian (pdeDiagMassHessian JM 1) inI x z) A Pc
          (by decide : 2 ≤ 6) 1 1) := by
  let JM : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (2 : ℝ) else 1
  let inI : Finset (Fin 6) := {0, 1, 2, 3}
  let x : Fin 6 → ℝ := fun _ ↦ 1
  let z : Fin 6 → ℝ := fun i ↦ if i ∈ inI then 1 else 0
  let A : Matrix (Fin 2) (Fin 6) ℝ := Matrix.of fun i j ↦ if j.val = i.val then (1 : ℝ) else 0
  let Pc : Equiv.Perm (Fin 6) := Equiv.swap 0 4
  let Pr : Equiv.Perm (Fin 2) := 1
  have hJM_pd : JM.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr ?_) fun v hv ↦ ?_
    · ext i j; simp [JM, eq_comm]
    · rw [star_trivial]
      have hid : v ⬝ᵥ (JM *ᵥ v) = v 0 ^ 2 + v 1 ^ 2 + (v 0 + v 1) ^ 2 := by
        simp [JM, dotProduct, mulVec, Fin.sum_univ_two]; ring
      have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra h0; push Not at h0; exact hv (by ext i; fin_cases i <;> simp [h0])
      rw [hid]
      rcases hne with h | h <;>
        nlinarith [sq_pos_of_ne_zero h, sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 0 + v 1)]
  have hJM_psd : JM.PosSemidef := hJM_pd.posSemidef
  have hH_psd := posSemidef_pdeControlHessian hJM_psd zero_le_one
  have hHtilde_psd := posSemidef_pdeDiagMassHessian hJM_psd zero_le_one
  have hnondiag : ∀ {M : Matrix (Fin 2) (Fin 2) ℝ}, M 0 0 ≠ 0 →
      ∀ d : Fin 6 → ℝ, pdeControlHessian M 1 ≠ Matrix.diagonal d := fun {M} hM00 d heq ↦ by
    have hidx_ne : pdeControlFinEquiv 2 (Sum.inl (Sum.inr 0)) ≠ pdeControlFinEquiv 2 (Sum.inr 0) :=
      fun h ↦ by cases (pdeControlFinEquiv 2).injective h
    have hpt := congrFun (congrFun heq (pdeControlFinEquiv 2 (Sum.inl (Sum.inr 0))))
      (pdeControlFinEquiv 2 (Sum.inr 0))
    rw [pdeControlHessian_def, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, pdeBlockHessian3_def, fromBlocks3_apply₂₃] at hpt
    simp [hidx_ne, hM00] at hpt
  have hH_sing : ¬ IsUnit (pdeControlHessian JM 1) := fun hunit ↦ by
    let u0 : (Fin 2 ⊕ Fin 2) ⊕ Fin 2 → ℝ := Matrix.vec3 0 (fun _ ↦ 1) (fun _ ↦ 1)
    let u : Fin 6 → ℝ := u0 ∘ (pdeControlFinEquiv 2).symm
    have hu0 : u ≠ 0 := fun h ↦ by
      have hpt := congrFun h (pdeControlFinEquiv 2 (Sum.inr 0)); simp [u, u0] at hpt
    have hHu : pdeControlHessian JM 1 *ᵥ u = 0 := by
      rw [pdeControlHessian_def, submatrix_mulVec_equiv,
        show u ∘ (pdeControlFinEquiv 2).symm.symm = u0 from by ext p; simp [u]]
      have hm0 : pdeBlockHessian3 JM 1 *ᵥ u0 = 0 := by
        dsimp [u0]; rw [pdeBlockHessian3_def, fromBlocks3_mulVec_vec3]; simp [neg_mulVec]
      rw [hm0]; rfl
    exact hu0 ((mulVec_injective_iff_isUnit.mpr hunit) (by simpa using hHu))
  have hx : ∀ i ∈ inI, 0 < x i ∧ 0 ≤ z i := fun i hi ↦ by simp [x, z, hi]
  obtain ⟨L₁, d₁, hL₁, hd₁, hsign₁, hM₁, _⟩ :=
    qp_sparsifiedSaddleMatrix_factorization hH_psd hx A Pc (by decide : 2 ≤ 6)
      zero_lt_one zero_lt_one
  obtain ⟨L₂, d₂, hL₂, hd₂, hsign₂, hM₂, _⟩ :=
    qp_sparsifiedSaddleMatrix_factorization hHtilde_psd hx A Pc (by decide : 2 ≤ 6)
      zero_lt_one zero_lt_one
  exact ⟨JM, inI, x, z, A, Pc, Pr, hJM_pd,
    fun d heq ↦ by have h01 := congrFun (congrFun heq 0) 1; simp [JM] at h01,
    hH_psd, hnondiag (by simp [JM]), hH_sing, hHtilde_psd,
    fun d ↦ by
      rw [pdeDiagMassHessian_def]
      exact @hnondiag (Matrix.diagonal JM.diag) (by simp [JM]) d,
    posDef_qp_choleskySaddlePrecond hH_psd hx A Pc Pr (by decide : 2 ≤ 6) (by decide : 0 ≤ 2)
      zero_lt_one zero_lt_one,
    posDef_qp_ldlSaddlePrecond hH_psd hx A Pc (by decide : 2 ≤ 6) zero_lt_one zero_lt_one,
    posDef_pdeDiagMass_ldlSaddlePrecond hJM_psd zero_le_one hx A Pc (by decide : 2 ≤ 6)
      zero_lt_one zero_lt_one,
    ⟨L₁, d₁, hL₁, hd₁, hsign₁, hM₁⟩, ⟨L₂, d₂, hL₂, hd₂, hsign₂, hM₂⟩⟩

end Papers.arxiv_2107_06822
