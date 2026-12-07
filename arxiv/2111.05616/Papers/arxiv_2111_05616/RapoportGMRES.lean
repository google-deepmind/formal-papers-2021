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

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.WeightedGMRES
public import Papers.arxiv_2111_05616.Defs
public import Papers.arxiv_2111_05616.FreundRuscheweyh

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Comparison with GMRES, Left-Preconditioned GMRES (`L-GMRES`), and Table 1 Four-Solver Witness

Formalizes Section 5.3 (lines 823--871) and Table 1 (lines 875--892) of
Candan Güdücü, Jörg Liesen, Volker Mehrmann, and Daniel B. Szyld, *On Non-Hermitian Positive
(Semi)Definite Linear Algebraic Systems Arising from Dissipative Hamiltonian DAEs*
(`arXiv:2111.05616v3`), proved completely under standard Lean axioms:

1. **Left-preconditioned GMRES (`lgmresIterate`)**:
   Well-posedness under nonsingularity of $H$ and $H + S$ without definiteness, Krylov
   search-space coincidence $\mathcal{K}_k(H^{-1} A, \hat{b}) = \mathcal{K}_k(K, \hat{b})$,
   Petrov--Galerkin orthogonality and uniqueness, unpreconditioned $H^{-2}$-residual norm identity
   for Hermitian $H$, the full six-step optimality chain (5.7), and finite
   termination in at most $|I|$ steps.
2. **Convergence bounds (5.8) and GMRES comparison**:
   Diagonalizable Bauer--Fike residual bound involving $\kappa_2(Y)$, explicit
   Freund--Ruscheweyh specialization on $1 + i[-\lambda, \lambda]$ (general nonsingular $H$ and
   $H$-unitary diagonalization for $H > 0$), and Table 1 summary for unpreconditioned GMRES on
   $A = H + S$.
3. **Joint four-solver dHDAE implicit-midpoint witness on `Fin 2`**:
   `exists_dhdae_four_solvers_witness_fin_two` jointly instantiating Widlund, Rapoport, L-GMRES,
   and GMRES on the implicit midpoint system of a concrete `DHDAESystem (Fin 2) ℝ`.

## Main declarations

- **L-GMRES & GMRES**: `lgmresIterate`, `lgmresIterate_def`, `lgmresIterate_zero`,
  `lgmresIterate_zero_rhs`, `lgmresIterate_one_left`, `lgmresIterate_mem_krylovSubspace`,
  `lgmresIterate_orthog`, `existsUnique_lgmresIterate_orthog`,
  `norm_precondResidual_eq_energyNorm`, `norm_precondResidual_eq_inv_sq_energyNorm`,
  `isLeast_norm_sub_lgmresIterate`, `isLeast_inv_sq_energyNorm_lgmresIterate`,
  `lgmresIterate_optimality_chain`, `lgmresIterate_eq_of_card_le`,
  `norm_sub_lgmresIterate_le_l2CondNumber`, `norm_sub_lgmresIterate_le_freund_ruscheweyh`,
  `norm_sub_lgmresIterate_posDef_le_freund_ruscheweyh`, `gmresIterate_add_table_summary`.
- **Joint four-solver witness**: `exists_dhdae_four_solvers_witness_fin_two`.

## Source correspondence

- `glms.tex`:
  - Section 5.3, lines 823--871 (equation (5.7) and unpreconditioned $H^{-2}$-residual identity).
  - Table 1, lines 875--892 (summary of Widlund, Rapoport, L-GMRES, and GMRES).

## Formalization Notes

None for Section 5.3 (for the real-vs.-complex Widlund discrepancy in Table 1 line 884, see
`WidlundSolver.lean` and `README.md#formalization-notes`).
-/

public section

open Matrix Polynomial
open scoped Matrix InnerProductSpace MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2111_05616

section LocalHelpers
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

private lemma inv_toEuclideanLin_cancel {M : Matrix I I 𝕜} (hM : IsUnit M)
    (v : EuclideanSpace 𝕜 I) :
    M⁻¹.toEuclideanLin (M.toEuclideanLin v) = v ∧
      M.toEuclideanLin (M⁻¹.toEuclideanLin v) = v := by
  have hd : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM
  exact ⟨by simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      nonsing_inv_mul M hd, toLpLin_one, LinearMap.id_apply],
    by simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      mul_nonsing_inv M hd, toLpLin_one, LinearMap.id_apply]⟩

private lemma krylovResidual_eq_image_residualPolySet (M : Matrix I I 𝕜)
    (v : EuclideanSpace 𝕜 I) (k : ℕ) :
    {r : EuclideanSpace 𝕜 I | ∃ z ∈ Module.End.krylovSubspace M.toEuclideanLin v k,
      r = v - M.toEuclideanLin z} =
      (fun p : 𝕜[X] ↦ (aeval M.toEuclideanLin p) v) '' Polynomial.residualPolySet 𝕜 k := by
  let fM : Module.End 𝕜 (EuclideanSpace 𝕜 I) := M.toEuclideanLin
  have hexp : ∀ q : 𝕜[X], (aeval fM (1 - X * q)) v = v - fM ((aeval fM q) v) := fun q ↦ by
    rw [show aeval fM (1 - X * q) = 1 - fM * aeval fM q by rw [map_sub, map_one, map_mul, aeval_X],
      LinearMap.sub_apply, one_apply_eq_self, mul_apply_eq_comp]
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_image, Polynomial.mem_residualPolySet_iff_exists_degreeLT]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨q, hq, rfl⟩ := Module.End.mem_krylovSubspace_iff_exists_degreeLT.mp hz
    exact ⟨1 - X * q, ⟨q, hq, rfl⟩, hexp q⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨(aeval fM q) v, Module.End.mem_krylovSubspace_iff_exists_degreeLT.mpr ⟨q, hq, rfl⟩,
      hexp q⟩

private lemma aeval_inv_mul_mul_inv (H A : Matrix I I 𝕜) (p : 𝕜[X]) :
    aeval (H⁻¹ * A) p * H⁻¹ = H⁻¹ * aeval (A * H⁻¹) p := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, Matrix.add_mul, Matrix.mul_add, ih₁, ih₂]
  | monomial n c =>
    have hpow : ∀ m : ℕ, (H⁻¹ * A) ^ m * H⁻¹ = H⁻¹ * (A * H⁻¹) ^ m := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ihm =>
        calc (H⁻¹ * A) ^ (m + 1) * H⁻¹
            = ((H⁻¹ * A) ^ m * H⁻¹) * (A * H⁻¹) := by
              rw [pow_succ]; simp only [Matrix.mul_assoc]
          _ = H⁻¹ * (A * H⁻¹) ^ (m + 1) := by rw [ihm, Matrix.mul_assoc, ← pow_succ]
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, hpow n]

private lemma aeval_inv_mul_add_precondRhs_eq (H S : Matrix I I 𝕜)
    (b : EuclideanSpace 𝕜 I) (p : 𝕜[X]) :
    (aeval (H⁻¹ * (H + S)).toEuclideanLin p) (precondRhs H b) =
      H⁻¹.toEuclideanLin ((aeval ((H + S) * H⁻¹).toEuclideanLin p) b) := by
  rw [Matrix.aeval_toEuclideanLin_eq, Matrix.aeval_toEuclideanLin_eq, precondRhs_def]
  simpa only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply] using
    congr_arg (fun M : Matrix I I 𝕜 ↦ M.toEuclideanLin b) (aeval_inv_mul_mul_inv H (H + S) p)

private lemma diag_mem_spectrum_conj {Y : Matrix I I ℂ} (hY : IsUnit Y) (d : I → ℂ) (i : I) :
    d i ∈ spectrum ℂ (Y * Matrix.diagonal d * Y⁻¹) := by
  have hdetY : IsUnit Y.det := Y.isUnit_iff_isUnit_det.mp hY
  have hYYinv : Y * Y⁻¹ = 1 := Matrix.mul_nonsing_inv Y hdetY
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det]
  have hsub : algebraMap ℂ (Matrix I I ℂ) (d i) - Y * Matrix.diagonal d * Y⁻¹ =
      Y * (algebraMap ℂ (Matrix I I ℂ) (d i) - Matrix.diagonal d) * Y⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hYYinv]
  have hdiag : (algebraMap ℂ (Matrix I I ℂ) (d i) - Matrix.diagonal d).det = 0 := by
    have hmat : algebraMap ℂ (Matrix I I ℂ) (d i) - Matrix.diagonal d =
        Matrix.diagonal (fun j ↦ d i - d j) := by
      ext a b; by_cases hab : a = b <;> simp [Algebra.algebraMap_eq_smul_one, hab]
    rw [hmat, det_diagonal]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  rw [hsub, det_mul, det_mul, hdiag, mul_zero, zero_mul]
  exact not_isUnit_zero

end LocalHelpers

/-! ### 1. Comparison with GMRES and L-GMRES (equations (5.7), (5.8)) -/

section ComparisonWithGMRES
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- The $k$-th left-preconditioned GMRES (L-GMRES) iterate $x_k^{LG}$ for $(H + S) x = b$,
defined by applying GMRES with $x_0 = 0$ to $H^{-1} (H + S) x = \hat{b}$. Well-defined whenever
$H$ and $H + S$ are nonsingular without requiring $H$ to be definite. -/
noncomputable def lgmresIterate (H S : Matrix I I 𝕜) (b : EuclideanSpace 𝕜 I) (k : ℕ) :
    EuclideanSpace 𝕜 I :=
  (H⁻¹ * (H + S)).gmresIterate (precondRhs H b) 0 k

/-- Definitional formula for `lgmresIterate`. -/
theorem lgmresIterate_def (H S : Matrix I I 𝕜) (b : EuclideanSpace 𝕜 I) (k : ℕ) :
    lgmresIterate H S b k = (H⁻¹ * (H + S)).gmresIterate (precondRhs H b) 0 k := by rfl

/-- At step `k = 0`, `lgmresIterate H S b 0 = 0`. -/
@[simp, grind =] theorem lgmresIterate_zero (H S : Matrix I I 𝕜) (b : EuclideanSpace 𝕜 I) :
    lgmresIterate H S b 0 = 0 := by
  simp [lgmresIterate_def]

/-- For zero right-hand side `b = 0`, `lgmresIterate H S 0 k = 0`. -/
@[simp, grind =] theorem lgmresIterate_zero_rhs (H S : Matrix I I 𝕜) (k : ℕ) :
    lgmresIterate H S 0 k = 0 := by
  simp [lgmresIterate_def, Matrix.gmresIterate_def]

/-- With identity preconditioner `H = 1`, `lgmresIterate 1 S b k` reduces to standard GMRES on
`1 + S`. -/
@[simp, grind =] theorem lgmresIterate_one_left (S : Matrix I I 𝕜) (b : EuclideanSpace 𝕜 I)
    (k : ℕ) : lgmresIterate 1 S b k = (1 + S).gmresIterate b 0 k := by
  simp [lgmresIterate_def]

private lemma isUnit_inv_mul_add {H S : Matrix I I 𝕜} (hH : IsUnit H) (hHS : IsUnit (H + S)) :
    IsUnit (H⁻¹ * (H + S)) :=
  (Matrix.isUnit_nonsing_inv_iff.mpr hH).mul hHS

private lemma gmresIterate_orthog_zero {A : Matrix I I 𝕜} (hA : IsUnit A)
    (b : EuclideanSpace 𝕜 I) (k : ℕ) {w : EuclideanSpace 𝕜 I}
    (hw : w ∈ (Module.End.krylovSubspace A.toEuclideanLin b k).map A.toEuclideanLin) :
    ⟪w, b - A.toEuclideanLin (A.gmresIterate b 0 k)⟫_𝕜 = 0 := by
  have horth := (1 : Matrix I I 𝕜).isWeightedOrthogonal_residual_weightedGmresIterate
    Matrix.PosDef.one hA b 0 k (y := w) (by simpa using hw)
  simpa using horth

private lemma eq_gmresIterate_zero_iff {A : Matrix I I 𝕜} (hA : IsUnit A)
    (b : EuclideanSpace 𝕜 I) (k : ℕ) {z : EuclideanSpace 𝕜 I} :
    z = A.gmresIterate b 0 k ↔
      z ∈ Module.End.krylovSubspace A.toEuclideanLin b k ∧
        ∀ w ∈ (Module.End.krylovSubspace A.toEuclideanLin b k).map A.toEuclideanLin,
          ⟪w, b - A.toEuclideanLin z⟫_𝕜 = 0 := by
  refine ⟨?_, fun ⟨hz_mem, hz_orth⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨by simpa using A.gmresIterate_sub_mem_krylovSubspace hA b 0 k,
      fun _ hw ↦ gmresIterate_orthog_zero hA b k hw⟩
  · let d := z - A.gmresIterate b 0 k
    have hd_mem : d ∈ Module.End.krylovSubspace A.toEuclideanLin b k :=
      Submodule.sub_mem _ hz_mem (by simpa using A.gmresIterate_sub_mem_krylovSubspace hA b 0 k)
    let w := A.toEuclideanLin d
    have hw_mem : w ∈ (Module.End.krylovSubspace A.toEuclideanLin b k).map A.toEuclideanLin :=
      Submodule.mem_map_of_mem hd_mem
    have h0 : ⟪w, w⟫_𝕜 = 0 := by
      have h1 := gmresIterate_orthog_zero hA b k hw_mem
      have h2 := hz_orth w hw_mem
      have hsub : (b - A.toEuclideanLin (A.gmresIterate b 0 k)) - (b - A.toEuclideanLin z) = w := by
        dsimp only [w, d]; rw [map_sub]; abel
      calc ⟪w, w⟫_𝕜
          = ⟪w, (b - A.toEuclideanLin (A.gmresIterate b 0 k)) - (b - A.toEuclideanLin z)⟫_𝕜 := by
            rw [hsub]
        _ = ⟪w, b - A.toEuclideanLin (A.gmresIterate b 0 k)⟫_𝕜 -
            ⟪w, b - A.toEuclideanLin z⟫_𝕜 := inner_sub_right _ _ _
        _ = 0 := by rw [h1, h2, sub_self]
    have hw0 : w = 0 := inner_self_eq_zero.mp h0
    have hd0 : d = 0 := by
      simpa [w] using (inv_toEuclideanLin_cancel hA d).1.symm.trans
        (by rw [show A.toEuclideanLin d = w from rfl, hw0, map_zero])
    exact sub_eq_zero.mp hd0

/-- **Krylov search-space coincidence of L-GMRES**: when $H$ and $H + S$ are nonsingular,
$x_k^{LG} \in \mathcal{K}_k(K, \hat{b})$ (the same Krylov search space as Widlund and Rapoport). -/
theorem lgmresIterate_mem_krylovSubspace {H S : Matrix I I 𝕜} (hH : IsUnit H)
    (hHS : IsUnit (H + S)) (b : EuclideanSpace 𝕜 I) (k : ℕ) :
    lgmresIterate H S b k ∈
      Module.End.krylovSubspace (precondSkew H S).toEuclideanLin (precondRhs H b) k := by
  rw [← krylovSubspace_inv_mul_add_eq_precondSkew hH S, lgmresIterate_def]
  simpa using (H⁻¹ * (H + S)).gmresIterate_sub_mem_krylovSubspace
    (isUnit_inv_mul_add hH hHS) (precondRhs H b) 0 k

/-- **Petrov--Galerkin orthogonality of L-GMRES** (Table 1):
$\hat{b} - H^{-1}(H + S) x_k^{LG} \perp H^{-1}(H + S)\mathcal{K}_k(K, \hat{b})$. -/
theorem lgmresIterate_orthog {H S : Matrix I I 𝕜} (hH : IsUnit H) (hHS : IsUnit (H + S))
    (b : EuclideanSpace 𝕜 I) (k : ℕ) {w : EuclideanSpace 𝕜 I}
    (hw : w ∈ (Module.End.krylovSubspace (precondSkew H S).toEuclideanLin (precondRhs H b) k).map
      (H⁻¹ * (H + S)).toEuclideanLin) :
    ⟪w, precondRhs H b - (H⁻¹ * (H + S)).toEuclideanLin (lgmresIterate H S b k)⟫_𝕜 = 0 := by
  rw [← krylovSubspace_inv_mul_add_eq_precondSkew hH S] at hw
  exact gmresIterate_orthog_zero (isUnit_inv_mul_add hH hHS) (precondRhs H b) k hw

/-- **Existence and uniqueness of the Petrov--Galerkin L-GMRES iterate**. -/
theorem existsUnique_lgmresIterate_orthog {H S : Matrix I I 𝕜} (hH : IsUnit H)
    (hHS : IsUnit (H + S)) (b : EuclideanSpace 𝕜 I) (k : ℕ) :
    ∃! z : EuclideanSpace 𝕜 I,
      z ∈ Module.End.krylovSubspace (precondSkew H S).toEuclideanLin (precondRhs H b) k ∧
        ∀ w ∈ (Module.End.krylovSubspace (precondSkew H S).toEuclideanLin (precondRhs H b) k).map
          (H⁻¹ * (H + S)).toEuclideanLin,
          ⟪w, precondRhs H b - (H⁻¹ * (H + S)).toEuclideanLin z⟫_𝕜 = 0 := by
  refine ⟨lgmresIterate H S b k,
    ⟨lgmresIterate_mem_krylovSubspace hH hHS b k, fun _ hw ↦ lgmresIterate_orthog hH hHS b k hw⟩,
    fun z hz ↦ ?_⟩
  rw [lgmresIterate_def]
  refine (eq_gmresIterate_zero_iff (isUnit_inv_mul_add hH hHS) (precondRhs H b) k).mpr ?_
  rwa [krylovSubspace_inv_mul_add_eq_precondSkew hH S]

/-- **Unpreconditioned residual norm identity for L-GMRES** (general nonsingular $H$):
$\|\hat{b} - H^{-1}(H + S) x\|_2 = \|H^{-1}(b - (H + S) x)\|_2 =
\|b - (H + S) x\|_{(H^{-1})^* H^{-1}}$. -/
theorem norm_precondResidual_eq_energyNorm (H S : Matrix I I 𝕜) (b x : EuclideanSpace 𝕜 I) :
    ‖precondRhs H b - (H⁻¹ * (H + S)).toEuclideanLin x‖ =
        ‖H⁻¹.toEuclideanLin (b - (H + S).toEuclideanLin x)‖ ∧
      ‖H⁻¹.toEuclideanLin (b - (H + S).toEuclideanLin x)‖ =
        ((H⁻¹)ᴴ * H⁻¹).energyNorm (b - (H + S).toEuclideanLin x) := by
  have h1 : precondRhs H b - (H⁻¹ * (H + S)).toEuclideanLin x =
      H⁻¹.toEuclideanLin (b - (H + S).toEuclideanLin x) := by
    rw [precondRhs_def, map_sub]; congr 1
    simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  exact ⟨congr_arg norm h1, (Matrix.energyNorm_conjTranspose_mul_self rfl _).symm⟩

/-- **Hermitian $H^{-2}$ unpreconditioned residual norm identity** (Table 1): when $H = H^*$,
$\|\hat{b} - H^{-1}(H + S) x\|_2 = \|b - (H + S) x\|_{H^{-2}}$. -/
theorem norm_precondResidual_eq_inv_sq_energyNorm {H : Matrix I I 𝕜} (hHh : H.IsHermitian)
    (S : Matrix I I 𝕜) (b x : EuclideanSpace 𝕜 I) :
    ‖precondRhs H b - (H⁻¹ * (H + S)).toEuclideanLin x‖ =
      (H⁻¹ ^ 2).energyNorm (b - (H + S).toEuclideanLin x) := by
  have hgram : (H⁻¹)ᴴ * H⁻¹ = H⁻¹ ^ 2 := by
    rw [conjTranspose_nonsing_inv, hHh.eq, sq]
  exact (norm_precondResidual_eq_energyNorm H S b x).1.trans
    ((norm_precondResidual_eq_energyNorm H S b x).2.trans (by rw [hgram]))

/-- **Preconditioned 2-norm minimization of L-GMRES** over $\mathcal{K}_k(K, \hat{b})$. -/
theorem isLeast_norm_sub_lgmresIterate {H S : Matrix I I 𝕜} (hH : IsUnit H)
    (hHS : IsUnit (H + S)) (b : EuclideanSpace 𝕜 I) (k : ℕ) :
    IsLeast
      { t : ℝ | ∃ z ∈ Module.End.krylovSubspace (precondSkew H S).toEuclideanLin (precondRhs H b) k,
        t = ‖precondRhs H b - (H⁻¹ * (H + S)).toEuclideanLin z‖ }
      ‖precondRhs H b - (H⁻¹ * (H + S)).toEuclideanLin (lgmresIterate H S b k)‖ := by
  have hleast := (H⁻¹ * (H + S)).isLeast_norm_sub_gmresIterate (isUnit_inv_mul_add hH hHS)
    (precondRhs H b) 0 k
  dsimp only at hleast
  have hset :
      { t : ℝ | ∃ z ∈ Module.End.krylovSubspace (precondSkew H S).toEuclideanLin (precondRhs H b) k,
        t = ‖precondRhs H b - (H⁻¹ * (H + S)).toEuclideanLin z‖ } =
      { t : ℝ | ∃ x : EuclideanSpace 𝕜 I,
        x - 0 ∈ Module.End.krylovSubspace (H⁻¹ * (H + S)).toEuclideanLin
          (precondRhs H b - (H⁻¹ * (H + S)).toEuclideanLin 0) k ∧
        t = ‖precondRhs H b - (H⁻¹ * (H + S)).toEuclideanLin x‖ } := by
    ext t; simp only [Set.mem_ofPred_eq, sub_zero, map_zero,
      krylovSubspace_inv_mul_add_eq_precondSkew hH S]
  rw [hset, lgmresIterate_def]
  exact hleast

/-- **Table 1 $H^{-2}$-residual minimization of L-GMRES**: when $H = H^*$ is nonsingular and
$H + S$ is nonsingular, $x_k^{LG}$ minimizes $\|b - (H + S) z\|_{H^{-2}}$ over
$z \in \mathcal{K}_k(K, \hat{b})$. -/
theorem isLeast_inv_sq_energyNorm_lgmresIterate {H S : Matrix I I 𝕜} (hHh : H.IsHermitian)
    (hH : IsUnit H) (hHS : IsUnit (H + S)) (b : EuclideanSpace 𝕜 I) (k : ℕ) :
    IsLeast
      { t : ℝ | ∃ z ∈ Module.End.krylovSubspace (precondSkew H S).toEuclideanLin (precondRhs H b) k,
        t = (H⁻¹ ^ 2).energyNorm (b - (H + S).toEuclideanLin z) }
      ((H⁻¹ ^ 2).energyNorm (b - (H + S).toEuclideanLin (lgmresIterate H S b k))) := by
  have hleast := isLeast_norm_sub_lgmresIterate hH hHS b k
  have hset :
      { t : ℝ | ∃ z ∈ Module.End.krylovSubspace (precondSkew H S).toEuclideanLin (precondRhs H b) k,
        t = (H⁻¹ ^ 2).energyNorm (b - (H + S).toEuclideanLin z) } =
      { t : ℝ | ∃ z ∈ Module.End.krylovSubspace (precondSkew H S).toEuclideanLin (precondRhs H b) k,
        t = ‖precondRhs H b - (H⁻¹ * (H + S)).toEuclideanLin z‖ } := by
    ext t; simp only [Set.mem_ofPred_eq, norm_precondResidual_eq_inv_sq_energyNorm hHh]
  rw [hset, ← norm_precondResidual_eq_inv_sq_energyNorm hHh]
  exact hleast

/-- **Complete L-GMRES optimality chain (5.7)** (and Table 1, lines 886--887). -/
theorem lgmresIterate_optimality_chain {H S : Matrix I I 𝕜} (hH : IsUnit H)
    (hHS : IsUnit (H + S)) (b : EuclideanSpace 𝕜 I) (k : ℕ) :
    let A := H + S
    let K := precondSkew H S
    let b_hat := precondRhs H b
    let x_LG := lgmresIterate H S b k
    ‖b_hat - (H⁻¹ * A).toEuclideanLin x_LG‖ =
        ((H⁻¹)ᴴ * H⁻¹).energyNorm (b - A.toEuclideanLin x_LG) ∧
      ‖b_hat - (H⁻¹ * A).toEuclideanLin x_LG‖ =
        sInf { t : ℝ | ∃ z ∈ Module.End.krylovSubspace (H⁻¹ * A).toEuclideanLin b_hat k,
          t = ‖b_hat - (H⁻¹ * A).toEuclideanLin z‖ } ∧
      sInf { t : ℝ | ∃ z ∈ Module.End.krylovSubspace (H⁻¹ * A).toEuclideanLin b_hat k,
          t = ‖b_hat - (H⁻¹ * A).toEuclideanLin z‖ } =
        sInf { t : ℝ | ∃ z ∈ Module.End.krylovSubspace K.toEuclideanLin b_hat k,
          t = ‖b_hat - (H⁻¹ * A).toEuclideanLin z‖ } ∧
      sInf { t : ℝ | ∃ z ∈ Module.End.krylovSubspace K.toEuclideanLin b_hat k,
          t = ‖b_hat - (H⁻¹ * A).toEuclideanLin z‖ } =
        sInf { t : ℝ | ∃ p ∈ Polynomial.residualPolySet 𝕜 k,
          t = ‖(aeval (H⁻¹ * A).toEuclideanLin p) b_hat‖ } ∧
      sInf { t : ℝ | ∃ p ∈ Polynomial.residualPolySet 𝕜 k,
          t = ‖(aeval (H⁻¹ * A).toEuclideanLin p) b_hat‖ } =
        sInf { t : ℝ | ∃ p ∈ Polynomial.residualPolySet 𝕜 k,
          t = ‖H⁻¹.toEuclideanLin ((aeval (A * H⁻¹).toEuclideanLin p) b)‖ } ∧
      sInf { t : ℝ | ∃ p ∈ Polynomial.residualPolySet 𝕜 k,
          t = ‖H⁻¹.toEuclideanLin ((aeval (A * H⁻¹).toEuclideanLin p) b)‖ } =
        sInf { t : ℝ | ∃ p ∈ Polynomial.residualPolySet 𝕜 k,
          t = ((H⁻¹)ᴴ * H⁻¹).energyNorm ((aeval (A * H⁻¹).toEuclideanLin p) b) } := by
  intro A K b_hat x_LG
  have h0 : ‖b_hat - (H⁻¹ * A).toEuclideanLin x_LG‖ =
      ((H⁻¹)ᴴ * H⁻¹).energyNorm (b - A.toEuclideanLin x_LG) :=
    (norm_precondResidual_eq_energyNorm H S b x_LG).1.trans
      (norm_precondResidual_eq_energyNorm H S b x_LG).2
  have h2 : { t : ℝ | ∃ z ∈ Module.End.krylovSubspace (H⁻¹ * A).toEuclideanLin b_hat k,
        t = ‖b_hat - (H⁻¹ * A).toEuclideanLin z‖ } =
      { t : ℝ | ∃ z ∈ Module.End.krylovSubspace K.toEuclideanLin b_hat k,
        t = ‖b_hat - (H⁻¹ * A).toEuclideanLin z‖ } := by
    simp only [A, K, krylovSubspace_inv_mul_add_eq_precondSkew hH S]
  have h1 : ‖b_hat - (H⁻¹ * A).toEuclideanLin x_LG‖ =
      sInf { t : ℝ | ∃ z ∈ Module.End.krylovSubspace (H⁻¹ * A).toEuclideanLin b_hat k,
        t = ‖b_hat - (H⁻¹ * A).toEuclideanLin z‖ } := by
    rw [h2]; exact (isLeast_norm_sub_lgmresIterate hH hHS b k).csInf_eq.symm
  have h3 : { t : ℝ | ∃ z ∈ Module.End.krylovSubspace K.toEuclideanLin b_hat k,
        t = ‖b_hat - (H⁻¹ * A).toEuclideanLin z‖ } =
      { t : ℝ | ∃ p ∈ Polynomial.residualPolySet 𝕜 k,
        t = ‖(aeval (H⁻¹ * A).toEuclideanLin p) b_hat‖ } := by
    rw [← h2]
    have hres := krylovResidual_eq_image_residualPolySet (H⁻¹ * A) b_hat k
    ext t; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hm : b_hat - (H⁻¹ * A).toEuclideanLin z ∈
          (fun p : 𝕜[X] ↦ (aeval (H⁻¹ * A).toEuclideanLin p) b_hat) ''
            Polynomial.residualPolySet 𝕜 k := by
        rw [← hres]; exact ⟨z, hz, rfl⟩
      rcases hm with ⟨p, hp, hp_eq⟩; exact ⟨p, hp, congr_arg norm hp_eq.symm⟩
    · rintro ⟨p, hp, rfl⟩
      have hm : (aeval (H⁻¹ * A).toEuclideanLin p) b_hat ∈
          {r | ∃ z ∈ Module.End.krylovSubspace (H⁻¹ * A).toEuclideanLin b_hat k,
            r = b_hat - (H⁻¹ * A).toEuclideanLin z} := by
        rw [hres]; exact ⟨p, hp, rfl⟩
      rcases hm with ⟨z, hz, hz_eq⟩; exact ⟨z, hz, congr_arg norm hz_eq⟩
  have h4 : { t : ℝ | ∃ p ∈ Polynomial.residualPolySet 𝕜 k,
        t = ‖(aeval (H⁻¹ * A).toEuclideanLin p) b_hat‖ } =
      { t : ℝ | ∃ p ∈ Polynomial.residualPolySet 𝕜 k,
        t = ‖H⁻¹.toEuclideanLin ((aeval (A * H⁻¹).toEuclideanLin p) b)‖ } := by
    ext t; simp only [Set.mem_ofPred_eq, A, b_hat, aeval_inv_mul_add_precondRhs_eq]
  have h5 : { t : ℝ | ∃ p ∈ Polynomial.residualPolySet 𝕜 k,
        t = ‖H⁻¹.toEuclideanLin ((aeval (A * H⁻¹).toEuclideanLin p) b)‖ } =
      { t : ℝ | ∃ p ∈ Polynomial.residualPolySet 𝕜 k,
        t = ((H⁻¹)ᴴ * H⁻¹).energyNorm ((aeval (A * H⁻¹).toEuclideanLin p) b) } := by
    ext t; simp only [Set.mem_ofPred_eq, Matrix.energyNorm_conjTranspose_mul_self rfl]
  exact ⟨h0, h1, congr_arg sInf h2, congr_arg sInf h3, congr_arg sInf h4, congr_arg sInf h5⟩

/-- Finite termination of `lgmresIterate` in at most $|I|$ steps. -/
theorem lgmresIterate_eq_of_card_le {H S : Matrix I I 𝕜} (hH : IsUnit H) (hHS : IsUnit (H + S))
    (b : EuclideanSpace 𝕜 I) {k : ℕ} (hk : Fintype.card I ≤ k) :
    lgmresIterate H S b k = (H + S)⁻¹.toEuclideanLin b := by
  have hzero := (H⁻¹ * (H + S)).sub_toEuclideanLin_gmresIterate_eq_zero_of_card_le
    (isUnit_inv_mul_add hH hHS) (precondRhs H b) 0 hk
  rw [← lgmresIterate_def, inv_mul_add_eq_one_add_precondSkew hH S] at hzero
  have heq : (H + S).toEuclideanLin (lgmresIterate H S b k) = b :=
    (toEuclideanLin_add_eq_iff_one_add_precondSkew hH S _ b).mpr (sub_eq_zero.mp hzero).symm
  exact (inv_toEuclideanLin_cancel hHS _).1.symm.trans (congr_arg (H + S)⁻¹.toEuclideanLin heq)

/-- **Diagonalizable L-GMRES convergence bound (5.8)**: when
$I + K = Y \mathrm{diag}(d) Y^{-1}$ with nonsingular $Y$, for every $p \in \mathcal{P}_k$ with
$p(0) = 1$,
$$\|\hat{b} - H^{-1}(H + S) x_k^{LG}\|_2 \le
\kappa_2(Y) \Bigl(\sup_{i \in I} |p(d_i)|\Bigr) \|\hat{b}\|_2.$$ -/
theorem norm_sub_lgmresIterate_le_l2CondNumber [Nonempty I] {H S Y : Matrix I I 𝕜} {d : I → 𝕜}
    (hH : IsUnit H) (hHS : IsUnit (H + S)) (hY : IsUnit Y)
    (hdiag : 1 + precondSkew H S = Y * diagonal d * Y⁻¹)
    (b : EuclideanSpace 𝕜 I) (k : ℕ) {p : 𝕜[X]} (hp : p ∈ Polynomial.residualPolySet 𝕜 k) :
    ‖precondRhs H b - (H⁻¹ * (H + S)).toEuclideanLin (lgmresIterate H S b k)‖ ≤
      Y.l2CondNumber * (⨆ i : I, ‖Polynomial.eval (d i) p‖) * ‖precondRhs H b‖ := by
  have hA_eq : H⁻¹ * (H + S) = 1 + precondSkew H S := inv_mul_add_eq_one_add_precondSkew hH S
  have hbd := (H⁻¹ * (H + S)).norm_sub_gmresIterate_le_l2CondNumber_mul_sSup
    (isUnit_inv_mul_add hH hHS) hY (hA_eq.trans hdiag) (precondRhs H b) 0 k hp
  dsimp only at hbd
  rw [map_zero, sub_zero, ← lgmresIterate_def] at hbd
  exact hbd

/-- **Explicit Freund--Ruscheweyh specialization of (5.8)** for general
nonsingular $H$ when $I + K = Y \mathrm{diag}(1 + i \omega_j) Y^{-1}$ with $|\omega_j| \le \lambda$:
$$\|\hat{b} - H^{-1}(H + S) x_k^{LG}\|_2 \le
2 \kappa_2(Y) \left(\frac{\lambda}{\sqrt{1 + \lambda^2} + 1}\right)^k \|\hat{b}\|_2.$$ -/
theorem norm_sub_lgmresIterate_le_freund_ruscheweyh [Nonempty I] {H S Y : Matrix I I ℂ}
    {ω : I → ℝ} (hH : IsUnit H) (hHS : IsUnit (H + S)) (hY : IsUnit Y)
    (hdiag : 1 + precondSkew H S = Y * diagonal (fun i ↦ 1 + Complex.I * (ω i : ℂ)) * Y⁻¹)
    {lam : ℝ} (hlam : 0 < lam) (hω : ∀ i : I, |ω i| ≤ lam)
    (b : EuclideanSpace ℂ I) (k : ℕ) :
    ‖precondRhs H b - (H⁻¹ * (H + S)).toEuclideanLin (lgmresIterate H S b k)‖ ≤
      2 * Y.l2CondNumber * (lam / (Real.sqrt (1 + lam ^ 2) + 1)) ^ k * ‖precondRhs H b‖ := by
  obtain ⟨p, hp, hp_bd⟩ := exists_freund_ruscheweyh_poly_rcLike ℂ hlam k
  have h1 := norm_sub_lgmresIterate_le_l2CondNumber hH hHS hY hdiag b k hp
  have hsup : (⨆ i : I, ‖Polynomial.eval (1 + Complex.I * (ω i : ℂ))
      (p.map (algebraMap ℝ ℂ))‖) ≤ 2 * (lam / (Real.sqrt (1 + lam ^ 2) + 1)) ^ k :=
    ciSup_le fun i ↦ hp_bd (ω i) (abs_le.mp (hω i))
  refine h1.trans ?_
  have hcond_nn : 0 ≤ Y.l2CondNumber := Y.l2CondNumber_nonneg
  calc Y.l2CondNumber * (⨆ i : I, ‖Polynomial.eval (1 + Complex.I * (ω i : ℂ))
        (p.map (algebraMap ℝ ℂ))‖) * ‖precondRhs H b‖
      ≤ Y.l2CondNumber * (2 * (lam / (Real.sqrt (1 + lam ^ 2) + 1)) ^ k) * ‖precondRhs H b‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsup hcond_nn) (norm_nonneg _)
    _ = 2 * Y.l2CondNumber * (lam / (Real.sqrt (1 + lam ^ 2) + 1)) ^ k * ‖precondRhs H b‖ := by
        ring

/-- **$H$-unitary Freund--Ruscheweyh L-GMRES bound** when $H > 0$ and $S = -S^*$: there exists an
$H$-orthonormal eigenvector matrix $Y$ of $I + K$ satisfying the bound of
`norm_sub_lgmresIterate_le_freund_ruscheweyh` for all $b$ and $k$. -/
theorem norm_sub_lgmresIterate_posDef_le_freund_ruscheweyh [Nonempty I] {H S : Matrix I I ℂ}
    (hH : H.PosDef) (hS : S = -Sᴴ) {lam : ℝ} (hlam : 0 < lam)
    (hspec : ∀ μ ∈ spectrum ℂ (precondSkew H S), |μ.im| ≤ lam) :
    ∃ Y : Matrix I I ℂ, IsUnit Y ∧ H.IsWeightedOrthonormalCols Y ∧
      ∀ (b : EuclideanSpace ℂ I) (k : ℕ),
        ‖precondRhs H b - (H⁻¹ * (H + S)).toEuclideanLin (lgmresIterate H S b k)‖ ≤
          2 * Y.l2CondNumber * (lam / (Real.sqrt (1 + lam ^ 2) + 1)) ^ k * ‖precondRhs H b‖ := by
  obtain ⟨Y, ω, hY_unit, hY_ortho, -, hK_diag, h1K_diag, -, -⟩ :=
    exists_hUnitary_diagonalization_precondSkew hH hS
  have hω : ∀ i : I, |ω i| ≤ lam := fun i ↦ by
    have hmem := hK_diag ▸ diag_mem_spectrum_conj hY_unit (fun j ↦ Complex.I * (ω j : ℂ)) i
    simpa using hspec _ hmem
  exact ⟨Y, hY_unit, hY_ortho, fun b k ↦
    norm_sub_lgmresIterate_le_freund_ruscheweyh hH.isUnit
      (isUnit_add_of_posDef_of_eq_neg_conjTranspose hH hS) hY_unit h1K_diag hlam hω b k⟩

/-- **Table 1 standard GMRES summary theorem** on $A = H + S$ ($H > 0$, $S = -S^*$): well-defined
by `isUnit_of_posDef_hermPart`, satisfying $x_k^G \in \mathcal{K}_k(A, b)$,
$b - A x_k^G \perp A \mathcal{K}_k(A, b)$, and
$\|b - A x_k^G\|_2 = \min_{z \in \mathcal{K}_k(A, b)} \|b - A z\|_2 =
\min_{p(0) = 1, \deg p \le k} \|p(A) b\|_2$. -/
theorem gmresIterate_add_table_summary {H S : Matrix I I 𝕜} (hH : H.PosDef) (hS : S = -Sᴴ)
    (b : EuclideanSpace 𝕜 I) (k : ℕ) :
    let A := H + S
    let x_G := A.gmresIterate b 0 k
    IsUnit A ∧
      x_G ∈ Module.End.krylovSubspace A.toEuclideanLin b k ∧
      (∀ w ∈ (Module.End.krylovSubspace A.toEuclideanLin b k).map A.toEuclideanLin,
        ⟪w, b - A.toEuclideanLin x_G⟫_𝕜 = 0) ∧
      IsLeast
        { t : ℝ | ∃ z ∈ Module.End.krylovSubspace A.toEuclideanLin b k,
          t = ‖b - A.toEuclideanLin z‖ }
        ‖b - A.toEuclideanLin x_G‖ ∧
      ‖b - A.toEuclideanLin x_G‖ =
        sInf ((fun p : 𝕜[X] ↦ ‖(aeval A.toEuclideanLin p) b‖) ''
          Polynomial.residualPolySet 𝕜 k) := by
  intro A x_G
  have hA : IsUnit A := isUnit_of_posDef_hermPart
    (by dsimp only [A]; rwa [hermPart_add_of_isHermitian_of_skew hH.isHermitian hS])
  refine ⟨hA, by simpa using A.gmresIterate_sub_mem_krylovSubspace hA b 0 k,
    fun _ hw ↦ gmresIterate_orthog_zero hA b k hw, ?_,
    by simpa using A.norm_sub_gmresIterate_eq_sInf_residualPolySet hA b 0 k⟩
  have hleast := A.isLeast_norm_sub_gmresIterate hA b 0 k
  dsimp only at hleast
  have hset :
      { t : ℝ | ∃ z ∈ Module.End.krylovSubspace A.toEuclideanLin b k,
        t = ‖b - A.toEuclideanLin z‖ } =
      { t : ℝ | ∃ x : EuclideanSpace 𝕜 I,
        x - 0 ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin 0) k ∧
        t = ‖b - A.toEuclideanLin x‖ } := by
    ext t; simp only [Set.mem_ofPred_eq, sub_zero, map_zero]
  rwa [hset]

end ComparisonWithGMRES

/-! ### 2. Joint four-solver dHDAE implicit-midpoint witness on `Fin 2` (Table 1) -/

section FourSolversWitness

/-- **Joint four-solver `DHDAESystem` implicit-midpoint witness on `Fin 2`** (Table 1): there
exist a linear dissipative Hamiltonian DAE system `sys : DHDAESystem (Fin 2) ℝ`, positive step size
$\tau > 0$, right-hand side $b = \mathrm{midpointRhs}(\tau, x_{\mathrm{prev}}, f_{\mathrm{mid}})$,
and spectral bound $\lambda > 0$ such that for $A_\tau = H_\tau + S_\tau$ with $H_\tau > 0$,
$H_\tau \ne I_2$, and $S_\tau = -S_\tau^T \ne 0$:
1. All four methods (`widlundIterate`, `rapoportIterate`, `lgmresIterate`, `gmresIterate`) start at
   $0 \ne x_* = A_\tau^{-1} b$,
2. All four satisfy their Table 1 Petrov--Galerkin and minimization properties at every step $k$,
3. All four terminate at the exact implicit-midpoint state $x_*$ at step $k = 2$. -/
theorem exists_dhdae_four_solvers_witness_fin_two :
    ∃ (sys : DHDAESystem (Fin 2) ℝ) (τ : ℝ) (x_prev f_mid : EuclideanSpace ℝ (Fin 2)) (lam : ℝ),
      0 < τ ∧ 0 < lam ∧
      let H := sys.midpointHermPart τ
      let S := sys.midpointSkewPart τ
      let A := sys.midpointMatrix τ
      let b := sys.midpointRhs τ x_prev f_mid
      let x_star := A⁻¹.toEuclideanLin b
      A = H + S ∧ H.PosDef ∧ H ≠ 1 ∧ S = -Sᵀ ∧ S ≠ 0 ∧
        (∀ μ ∈ spectrum ℂ ((precondSkew H S).map (algebraMap ℝ ℂ)), |μ.im| ≤ lam) ∧
        x_star ≠ 0 ∧
        sys.E.toEuclideanLin ((τ⁻¹ : ℝ) • (x_star - x_prev)) =
          (sys.J - sys.R).toEuclideanLin (((2 : ℝ)⁻¹) • (x_star + x_prev)) + f_mid ∧
        (∀ k : ℕ,
          IsLeast
            { t : ℝ | ∃ z ∈ (Module.End.krylovSubspace (precondSkew H S).toEuclideanLin
                (precondRhs H b) (2 * k)).map (1 - precondSkew H S).toEuclideanLin,
              t = H.energyNorm (x_star - z) }
            (H.energyNorm (x_star - widlundIterate H S b (2 * k))) ∧
          IsLeast
            { t : ℝ | ∃ z ∈ Module.End.krylovSubspace (precondSkew H S).toEuclideanLin
                (precondRhs H b) k,
              t = H⁻¹.energyNorm (b - A.toEuclideanLin z) }
            (H⁻¹.energyNorm (b - A.toEuclideanLin (rapoportIterate H S b k))) ∧
          IsLeast
            { t : ℝ | ∃ z ∈ Module.End.krylovSubspace (precondSkew H S).toEuclideanLin
                (precondRhs H b) k,
              t = (H⁻¹ ^ 2).energyNorm (b - A.toEuclideanLin z) }
            ((H⁻¹ ^ 2).energyNorm (b - A.toEuclideanLin (lgmresIterate H S b k))) ∧
          IsLeast
            { t : ℝ | ∃ z ∈ Module.End.krylovSubspace A.toEuclideanLin b k,
              t = ‖b - A.toEuclideanLin z‖ }
            ‖b - A.toEuclideanLin (A.gmresIterate b 0 k)‖) ∧
        widlundIterate H S b 2 = x_star ∧
        rapoportIterate H S b 2 = x_star ∧
        lgmresIterate H S b 2 = x_star ∧
        A.gmresIterate b 0 2 = x_star := by
  let E_mat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 1]
  let J_mat : Matrix (Fin 2) (Fin 2) ℝ := !![0, -2; 2, 0]
  let R_mat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  have hE_pd : E_mat.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hR_psd : R_mat.PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hJ_conj : J_matᴴ = -J_mat := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; fin_cases i <;> fin_cases j <;> simp [J_mat]
  let sys : DHDAESystem (Fin 2) ℝ :=
    { E := E_mat, J := J_mat, R := R_mat,
      posSemidef_E := hE_pd.posSemidef, conjTranspose_J := hJ_conj, posSemidef_R := hR_psd }
  let τ : ℝ := 2
  let x_prev : EuclideanSpace ℝ (Fin 2) := 0
  let f_mid : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • EuclideanSpace.single 0 1
  let H := sys.midpointHermPart τ
  let S := sys.midpointSkewPart τ
  let A := sys.midpointMatrix τ
  let b := sys.midpointRhs τ x_prev f_mid
  have hA_eq : A = H + S := sys.midpointMatrix_eq_add τ
  have hH_pd : H.PosDef := sys.posDef_midpointHermPart_of_posDef_E hE_pd (by norm_num [τ])
  have hH_ne : H ≠ 1 := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0
    simp [H, sys, DHDAESystem.midpointHermPart_def, E_mat, R_mat, τ] at h00
  have hS_skew' : S = -Sᴴ := sys.skew_midpointSkewPart τ
  have hS_skew : S = -Sᵀ := by rwa [← Matrix.conjTranspose_eq_transpose_of_trivial]
  have hS_ne : S ≠ 0 := fun h ↦ by
    have h01 := congr_fun (congr_fun h 0) 1
    simp [S, sys, DHDAESystem.midpointSkewPart_def, J_mat, τ] at h01
  have hHS_unit : IsUnit (H + S) := isUnit_add_of_posDef_of_eq_neg_conjTranspose hH_pd hS_skew'
  have hA_unit : IsUnit A := hA_eq ▸ hHS_unit
  let lam : ℝ := ‖symmetrizedSkew H S‖ + 1
  have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
  have hspec : ∀ μ ∈ spectrum ℂ ((precondSkew H S).map (algebraMap ℝ ℂ)), |μ.im| ≤ lam := fun μ hμ ↦
    (((spectrum_complexify_precondSkew_mem_iff hH_pd hS_skew hlam_pos.le).mpr
      (by dsimp only [lam]; linarith)) μ hμ).2
  have hb_eq : b = EuclideanSpace.single 0 1 := by
    apply WithLp.ofLp_injective 2; ext i
    simp [b, DHDAESystem.midpointRhs_def, x_prev, f_mid, τ]
  let x_star := A⁻¹.toEuclideanLin b
  have hx_star_ne : x_star ≠ 0 := fun h0 ↦ by
    have hb0 : b = 0 := by
      have h1 := congr_arg A.toEuclideanLin h0
      rwa [map_zero, (inv_toEuclideanLin_cancel hA_unit b).2] at h1
    rw [hb_eq] at hb0
    have h00 := congr_fun (congr_arg WithLp.ofLp hb0) 0
    simp [EuclideanSpace.single] at h00
  have hstep : sys.E.toEuclideanLin ((τ⁻¹ : ℝ) • (x_star - x_prev)) =
      (sys.J - sys.R).toEuclideanLin (((2 : ℝ)⁻¹) • (x_star + x_prev)) + f_mid :=
    (sys.implicit_midpoint_step_iff (by norm_num [τ]) x_star x_prev f_mid).mpr
      (inv_toEuclideanLin_cancel hA_unit b).2
  have hcard : Fintype.card (Fin 2) ≤ 2 := by simp
  have hgmres2 : A.gmresIterate b 0 2 = x_star := by
    have hz := A.sub_toEuclideanLin_gmresIterate_eq_zero_of_card_le hA_unit b 0 hcard
    have heq := (sub_eq_zero.mp hz).symm
    exact (inv_toEuclideanLin_cancel hA_unit _).1.symm.trans (congr_arg A⁻¹.toEuclideanLin heq)
  refine ⟨sys, τ, x_prev, f_mid, lam, by norm_num [τ], hlam_pos, hA_eq, hH_pd, hH_ne,
    hS_skew, hS_ne, hspec, hx_star_ne, hstep, fun k ↦ ?_,
    by simpa only [← hA_eq] using widlundIterate_eq_of_card_le hH_pd hS_skew' b hcard,
    by simpa only [← hA_eq] using rapoportIterate_eq_of_card_le hH_pd hS_skew' b hcard,
    by simpa only [← hA_eq] using lgmresIterate_eq_of_card_le hH_pd.isUnit hHS_unit b hcard,
    hgmres2⟩
  refine ⟨?_, ?_, ?_,
    by simpa only [← hA_eq] using (gmresIterate_add_table_summary hH_pd hS_skew' b k).2.2.2.1⟩
  · simpa only [← hA_eq] using isLeast_energyNorm_widlundIterate_two_mul hH_pd hS_skew b k
  · simpa only [← hA_eq] using isLeast_inv_energyNorm_rapoportIterate hH_pd hS_skew' b k
  · simpa only [← hA_eq] using
      isLeast_inv_sq_energyNorm_lgmresIterate hH_pd.isHermitian hH_pd.isUnit hHS_unit b k

end FourSolversWitness

end Papers.arxiv_2111_05616
