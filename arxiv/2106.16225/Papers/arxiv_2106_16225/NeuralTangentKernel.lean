module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidak Pal Singh, Gregor Bachmann, Thomas
   Hofmann, "Analytic Insights into Structure and Rank of Neural Network Hessian Maps",
   arXiv:2106.16225 (v2), https://arxiv.org/abs/2106.16225. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_16225.OuterHessianRank
public import Papers.arxiv_2106_16225.FunctionalHessianRank
public import Papers.arxiv_2106_16225.TrainingDynamics
public import Papers.arxiv_2106_16225.NonlinearRank
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Neural Tangent Kernel Rank, Positive-Semidefinite Reduction, and Bias Extensions

Formalizes the positive-semidefinite spectral rank-$r$ reduction, exact congruence and rank
equality for the zero-mean affine outer-product Hessian, homogeneous-coordinate two-layer bias
functional Hessian reduction and algebraic reconciliations, empirical Neural Tangent Kernel (NTK)
and empirical Fisher rank theory, and concrete intended-domain joint satisfiability witnesses from
Sections 4.2, 7.1, 7.2 and Appendices S3, S7.1–S7.3, S9.4 of S. P. Singh, G. Bachmann, and
T. Hofmann, *Analytic Insights into Structure and Rank of Neural Network Hessian Maps*
(`arXiv:2106.16225v2`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_16225.posSemidef_exists_mul_posDef_mul_transpose`,
  `Papers.arxiv_2106_16225.DeepLinearNet.rank_outerHessian_le_of_posSemidef`,
  `Papers.arxiv_2106_16225.AffineDeepLinearNet.rank_affineOuterHessian_zero_le_of_posSemidef`:
  spectral rank-$r$ factorization $\Sigma_{xx} = C \widetilde{\Sigma}_{xx} C^\top$ with
  $C^\top C = I_r$ and $\widetilde{\Sigma}_{xx} \succ 0$, together with binder-free outer-product
  Hessian rank upper bounds for positive-semidefinite input covariances.
* `Papers.arxiv_2106_16225.AffineDeepLinearNet.rank_affineOuterHessian_zero_eq_add`,
  `Papers.arxiv_2106_16225.AffineDeepLinearNet.rank_affineOuterHessian_zero_posDef_eq`,
  `Papers.arxiv_2106_16225.AffineDeepLinearNet.rank_affineOuterHessian_zero_preprocess_eq`:
  exact congruence reduction $\mathrm{rank}(H_o^{\mathrm{aff}}(0, \Sigma_{xx})) =
  \mathrm{rank}(H_o^{\mathrm{lin}}(\Sigma_{xx})) + M_L$ and exact bias outer-product Hessian rank
  formulas.
* `Papers.arxiv_2106_16225.homogVec`, `Papers.arxiv_2106_16225.augResidual`,
  `Papers.arxiv_2106_16225.twoLayerAffineParamEquiv`,
  `Papers.arxiv_2106_16225.AffineDeepLinearNet.toHomogTwoLayerNet`,
  `Papers.arxiv_2106_16225.AffineDeepLinearNet.twoLayerFunctionalHessian`,
  `Papers.arxiv_2106_16225.AffineDeepLinearNet.hasFDerivAt_transpose_fullAffineJacobian_mulVec`,
  `Papers.arxiv_2106_16225.AffineDeepLinearNet.rank_twoLayerFunctionalHessian`,
  `Papers.arxiv_2106_16225.two_layer_bias_functional_rank_eq`,
  `Papers.arxiv_2106_16225.two_layer_bias_loss_rank_reconciliation`:
  homogeneous-coordinate reduction of the $2$-layer affine functional Hessian and reconciliation
  of the two-layer and $L$-layer bias formulas.
* `Papers.arxiv_2106_16225.datasetJacobian`, `Papers.arxiv_2106_16225.empiricalNTK`,
  `Papers.arxiv_2106_16225.scalarEmpiricalNTK`, `Papers.arxiv_2106_16225.empiricalFisher`,
  `Papers.arxiv_2106_16225.rank_empiricalNTK_eq_rank_empiricalFisher`,
  `Papers.arxiv_2106_16225.DeepLinearNet.linearEmpiricalNTK`,
  `Papers.arxiv_2106_16225.DeepLinearNet.empiricalFisher_fullJacobian_eq_outerHessian`,
  `Papers.arxiv_2106_16225.DeepLinearNet.rank_linearEmpiricalNTK_le`,
  `Papers.arxiv_2106_16225.DeepLinearNet.HasMaximalChainRank.rank_linearEmpiricalNTK`,
  `Papers.arxiv_2106_16225.DeepLinearNet.rank_linearEmpiricalNTK_preprocess_eq`:
  dataset Jacobian, empirical NTK Gram matrix, empirical Fisher matrix, and unconditional and
  exact NTK rank formulas for deep linear and homogeneous nonlinear networks.
* `Papers.arxiv_2106_16225.exists_joint_deepLinearNet_hessian_ntk_witness`,
  `Papers.arxiv_2106_16225.exists_joint_relu_twoLayer_hessian_witness`:
  concrete non-degenerate intended-domain joint satisfiability witnesses for multi-layer deep
  linear networks ($L = 3, M = (3, 2, 2, 3)$) and one-hidden-layer ReLU networks
  ($d = 2, M = 3, K = 2, N = 4$).

## Source correspondence

Corresponds to `main.tex` and
`supplementary.tex` (`arXiv:2106.16225v2`):
* Section 4.2 (`main.tex:284-290`), Appendix S3 (`supplementary.tex:458-480`, Remark
  `\label{remark:cov}`), Section 7.2 Theorem 12 (`\label{theorem:bias}`, `main.tex:553-558`),
  and Appendix S7.1 (`supplementary.tex:1299-1381`):
  `posSemidef_exists_mul_posDef_mul_transpose`,
  `DeepLinearNet.rank_outerHessian_le_of_posSemidef`,
  `AffineDeepLinearNet.rank_affineOuterHessian_zero_le_of_posSemidef`,
  `AffineDeepLinearNet.rank_affineOuterHessian_zero_eq_add`,
  `AffineDeepLinearNet.rank_affineOuterHessian_zero_posDef_eq`,
  `AffineDeepLinearNet.rank_affineOuterHessian_zero_preprocess_eq`.
* Appendix S7.2–S7.3 (`\label{formulas_bias}`, `supplementary.tex:1382-1419`):
  `homogVec`, `augResidual`, `twoLayerAffineParamEquiv`,
  `AffineDeepLinearNet.toHomogTwoLayerNet`,
  `AffineDeepLinearNet.twoLayerFunctionalHessian`,
  `AffineDeepLinearNet.hasFDerivAt_transpose_fullAffineJacobian_mulVec`,
  `AffineDeepLinearNet.rank_twoLayerFunctionalHessian`,
  `two_layer_bias_functional_rank_eq`, `two_layer_bias_loss_rank_reconciliation`.
* Section 4.2 Remark (`main.tex:288-289`) & Appendix S9.4 (`\label{supp:ntk}`,
  `supplementary.tex:1975-1989`):
  `datasetJacobian`, `empiricalNTK`, `scalarEmpiricalNTK`, `empiricalFisher`,
  `rank_empiricalNTK`, `rank_empiricalFisher`, `rank_empiricalNTK_eq_rank_empiricalFisher`,
  `posSemidef_empiricalInputCov`, `rank_empiricalInputCov`,
  `DeepLinearNet.linearEmpiricalNTK`,
  `DeepLinearNet.empiricalFisher_fullJacobian_eq_outerHessian`,
  `DeepLinearNet.rank_linearEmpiricalNTK_le`,
  `DeepLinearNet.HasMaximalChainRank.rank_linearEmpiricalNTK`,
  `DeepLinearNet.rank_linearEmpiricalNTK_preprocess_eq`,
  `rank_nonlinearEmpiricalNTK_le`.
-/

public section

namespace Papers.arxiv_2106_16225

open Matrix Unitary
open scoped Kronecker

/-! ### 1. Positive-semidefinite spectral factorization and exact affine outer-Hessian rank -/

private lemma posDef_diagonal_of_pos {n : Type*} [Finite n] [DecidableEq n]
    {d : n → ℝ} (hd : ∀ i : n, 0 < d i) : (Matrix.diagonal d).PosDef := by
  have := Fintype.ofFinite n
  have hH : (Matrix.diagonal d).IsHermitian :=
    isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ IsSelfAdjoint.of_nonneg (hd i).le)
  refine PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ ?_
  obtain ⟨i₀, hi₀⟩ : ∃ i : n, x i ≠ 0 := by by_contra! h; exact hx (funext h)
  have hquad : star x ⬝ᵥ (Matrix.diagonal d *ᵥ x) = ∑ i : n, d i * (x i * x i) := by
    rw [star_trivial]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hquad]
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hd i).le (mul_self_nonneg (x i)))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hd i₀) (mul_self_pos.mpr hi₀)⟩

/-- **Spectral rank-`r` factorization of a real positive-semidefinite matrix**: every real
positive-semidefinite matrix $S$ admits an orthonormal-column factor
$C \in \mathbb{R}^{n \times \mathrm{rank}(S)}$ ($C^\top C = I$) and a positive-definite core
$S_r \in \mathbb{R}^{\mathrm{rank}(S) \times \mathrm{rank}(S)}$ such that $S = C S_r C^\top$. -/
theorem posSemidef_exists_mul_posDef_mul_transpose {ι : Type*} [Fintype ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    ∃ (C : Matrix ι (Fin S.rank) ℝ) (Sr : Matrix (Fin S.rank) (Fin S.rank) ℝ),
      Cᵀ * C = 1 ∧ Sr.PosDef ∧ S = C * Sr * Cᵀ := by
  classical
  let hH := hS.isHermitian
  let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
  let ev : ι → ℝ := hH.eigenvalues
  let e : Fin S.rank ≃ {i : ι // ev i ≠ 0} :=
    (Fintype.equivFinOfCardEq hH.rank_eq_card_non_zero_eigs.symm).symm
  let C : Matrix ι (Fin S.rank) ℝ := Matrix.of fun i k ↦ U i (e k).1
  let Sr : Matrix (Fin S.rank) (Fin S.rank) ℝ := Matrix.diagonal fun k ↦ ev (e k).1
  have hU_orth : Uᵀ * U = 1 := by
    have h1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa only [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      U] using h1
  have hC_orth : Cᵀ * C = 1 := by
    ext k₁ k₂
    have hentry : (Cᵀ * C) k₁ k₂ = (Uᵀ * U) (e k₁).1 (e k₂).1 := by simp [C, Matrix.mul_apply]
    have hinj : (e k₁).1 = (e k₂).1 ↔ k₁ = k₂ :=
      Subtype.val_injective.eq_iff.trans e.injective.eq_iff
    rw [hentry, hU_orth]
    simp [Matrix.one_apply, hinj]
  have hSr_pos : Sr.PosDef :=
    posDef_diagonal_of_pos fun k ↦ lt_of_le_of_ne (hS.eigenvalues_nonneg (e k).1) (e k).2.symm
  have hS_eq : S = C * Sr * Cᵀ := by
    have hsp : S = U * Matrix.diagonal ev * Uᵀ := by
      have h0 := hH.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at h0
      simpa only [RCLike.ofReal_real_eq_id, Function.id_comp, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial, U, ev] using h0
    rw [← Matrix.ext_iff]
    intro i j
    have hlhs : S i j = ∑ a : ι, U i a * ev a * U j a :=
      (congr_fun (congr_fun hsp i) j).trans
        (Finset.sum_congr (rfl : Finset.univ = Finset.univ) fun a _ ↦
          congrArg (· * U j a) (Matrix.mul_diagonal ev U i a))
    have hrhs : (C * Sr * Cᵀ) i j =
        ∑ k : Fin S.rank, U i (e k).1 * ev (e k).1 * U j (e k).1 :=
      Finset.sum_congr (rfl : Finset.univ = Finset.univ) fun k _ ↦
        congrArg (· * U j (e k).1) (Matrix.mul_diagonal (fun k ↦ ev (e k).1) C i k)
    have hcomp : (∑ k : Fin S.rank, U i (e k).1 * ev (e k).1 * U j (e k).1) =
        ∑ x : {a : ι // ev a ≠ 0}, U i x.1 * ev x.1 * U j x.1 :=
      e.sum_comp fun x : {a : ι // ev a ≠ 0} ↦ U i x.1 * ev x.1 * U j x.1
    have hsub : (∑ x : {a : ι // ev a ≠ 0}, U i x.1 * ev x.1 * U j x.1) =
        ∑ a ∈ Finset.univ.filter (fun a : ι ↦ ev a ≠ 0), U i a * ev a * U j a :=
      (Finset.sum_subtype (Finset.univ.filter fun a : ι ↦ ev a ≠ 0) (fun _ ↦ by simp)
        (fun a ↦ U i a * ev a * U j a)).symm
    refine hlhs.trans (Eq.symm (hrhs.trans (hcomp.trans (hsub.trans ?_))))
    refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at ha
    simp [ha]
  exact ⟨C, Sr, hC_orth, hSr_pos, hS_eq⟩

namespace DeepLinearNet

variable {L : ℕ} {M : Fin (L + 1) → ℕ}

/-- **Binder-free positive-semidefinite outer-product Hessian rank bound**: for $1 \le L$ and any
positive-semidefinite input second-moment matrix $\Sigma_{xx}$,
$\mathrm{rank}(H_o(\Sigma_{xx})) \le q (r + M_L - q)$ where $r = \mathrm{rank}(\Sigma_{xx})$ and
$q = \min(r, M_1, \dots, M_L)$. -/
theorem rank_outerHessian_le_of_posSemidef (W : DeepLinearNet L M) (hL : 1 ≤ L)
    {Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ} (hSxx : Sxx.PosSemidef) :
    (W.outerHessian Sxx).rank ≤ minLayerDim L (preprocessWidths L M Sxx.rank) *
      (Sxx.rank + M (Fin.last L) - minLayerDim L (preprocessWidths L M Sxx.rank)) := by
  obtain ⟨C, Sr, _, _, hEq⟩ := posSemidef_exists_mul_posDef_mul_transpose hSxx
  conv_lhs => rw [hEq]
  exact W.rank_outerHessian_preprocess_le hL C Sr

end DeepLinearNet

private lemma rank_mul_eq_of_mul_eq_one_left {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {E E_inv : Matrix m m ℝ} (hE : E_inv * E = 1) (A : Matrix m n ℝ) :
    (E * A).rank = A.rank := by
  refine le_antisymm (Matrix.rank_mul_le_right E A) ?_
  calc A.rank = ((E_inv * E) * A).rank := by rw [hE, Matrix.one_mul]
    _ = (E_inv * (E * A)).rank := by rw [Matrix.mul_assoc]
    _ ≤ (E * A).rank := Matrix.rank_mul_le_right E_inv (E * A)

private lemma rank_mul_eq_of_mul_eq_one_right {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {F F_inv : Matrix n n ℝ} (hF : F * F_inv = 1) :
    (A * F).rank = A.rank := by
  have := Fintype.ofFinite m
  rw [← Matrix.rank_transpose (A * F), Matrix.transpose_mul,
    rank_mul_eq_of_mul_eq_one_left (E_inv := F_invᵀ)
      (by rw [← Matrix.transpose_mul, hF, Matrix.transpose_one]),
    Matrix.rank_transpose]

private lemma rank_fromBlocks_diag {m₁ n₁ m₂ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A : Matrix m₁ n₁ ℝ) (B : Matrix m₂ n₂ ℝ) :
    (Matrix.fromBlocks A (0 : Matrix m₁ n₂ ℝ) (0 : Matrix m₂ n₁ ℝ) B).rank =
      A.rank + B.rank := by
  let Φ : (m₁ ⊕ m₂ → ℝ) ≃ₗ[ℝ] (m₁ → ℝ) × (m₂ → ℝ) :=
    { toFun := fun w ↦ (w ∘ Sum.inl, w ∘ Sum.inr), invFun := fun uv ↦ Sum.elim uv.1 uv.2
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun w ↦ by ext (i | j) <;> rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hΦ : ∀ x, Φ ((Matrix.fromBlocks A 0 0 B).mulVecLin x) =
      (A.mulVecLin (x ∘ Sum.inl), B.mulVecLin (x ∘ Sum.inr)) := fun x ↦ by
    ext i <;> simp [Φ, Matrix.fromBlocks_mulVec]
  have hrange : LinearMap.range
      (Φ.toLinearMap.comp (Matrix.fromBlocks A 0 0 B).mulVecLin) =
      (LinearMap.range A.mulVecLin).prod (LinearMap.range B.mulVecLin) := by
    ext ⟨u, v⟩
    simp only [LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_coe, hΦ,
      Submodule.mem_prod, Prod.mk.injEq]
    refine ⟨fun ⟨x, hu, hv⟩ ↦ ⟨⟨x ∘ Sum.inl, hu⟩, ⟨x ∘ Sum.inr, hv⟩⟩, ?_⟩
    rintro ⟨⟨x₁, rfl⟩, ⟨x₂, rfl⟩⟩
    exact ⟨Sum.elim x₁ x₂, rfl, rfl⟩
  have hfin : (Matrix.fromBlocks A 0 0 B).rank =
      Module.finrank ℝ
        (LinearMap.range (Φ.toLinearMap.comp (Matrix.fromBlocks A 0 0 B).mulVecLin)) := by
    rw [Matrix.rank, LinearMap.range_comp]
    exact (Φ.submoduleMap (LinearMap.range (Matrix.fromBlocks A 0 0 B).mulVecLin)).finrank_eq
  rw [hfin, hrange, (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod,
    Matrix.rank, Matrix.rank]

private lemma rank_fromBlocks_add_fromRows_one_mul_transpose
    {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    (H₁ : Matrix m m ℝ) (U : Matrix m k ℝ) :
    (Matrix.fromBlocks H₁ (0 : Matrix m k ℝ) (0 : Matrix k m ℝ) (0 : Matrix k k ℝ) +
      Matrix.fromRows U (1 : Matrix k k ℝ) * (Matrix.fromRows U (1 : Matrix k k ℝ))ᵀ).rank =
      H₁.rank + Fintype.card k := by
  classical
  let M₀ := Matrix.fromBlocks (H₁ + U * Uᵀ) U Uᵀ (1 : Matrix k k ℝ)
  have hM : Matrix.fromBlocks H₁ (0 : Matrix m k ℝ) (0 : Matrix k m ℝ) (0 : Matrix k k ℝ) +
      Matrix.fromRows U (1 : Matrix k k ℝ) * (Matrix.fromRows U (1 : Matrix k k ℝ))ᵀ = M₀ := by
    rw [Matrix.transpose_fromRows, Matrix.transpose_one, Matrix.fromRows_mul_fromCols,
      Matrix.mul_one, Matrix.one_mul, Matrix.fromBlocks_add]
    simp [M₀]
  let E : Matrix (m ⊕ k) (m ⊕ k) ℝ :=
    Matrix.fromBlocks (1 : Matrix m m ℝ) (-U) (0 : Matrix k m ℝ) (1 : Matrix k k ℝ)
  let E_inv : Matrix (m ⊕ k) (m ⊕ k) ℝ :=
    Matrix.fromBlocks (1 : Matrix m m ℝ) U (0 : Matrix k m ℝ) (1 : Matrix k k ℝ)
  have hE_left : E_inv * E = 1 := by
    dsimp [E, E_inv]; rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
  have hE_right : Eᵀ * E_invᵀ = 1 := by
    rw [← Matrix.transpose_mul, hE_left, Matrix.transpose_one]
  have hcongr : E * M₀ * Eᵀ =
      Matrix.fromBlocks H₁ (0 : Matrix m k ℝ) (0 : Matrix k m ℝ) (1 : Matrix k k ℝ) := by
    dsimp [E, M₀]
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_neg,
      Matrix.transpose_zero, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp
  rw [hM, ← rank_mul_eq_of_mul_eq_one_left hE_left M₀,
    ← rank_mul_eq_of_mul_eq_one_right (E * M₀) hE_right, hcongr,
    rank_fromBlocks_diag, Matrix.rank_one]

private def affineParamSplitLastBiasEquiv (L' : ℕ) (M : Fin (L' + 2) → ℕ) :
    AffineParamIdx (L' + 1) M ≃
      (ParamIdx (L' + 1) M ⊕ Σ l₀ : Fin L', Fin (M l₀.castSucc.succ)) ⊕
        Fin (M (Fin.last (L' + 1))) where
  toFun
    | Sum.inl p => Sum.inl (Sum.inl p)
    | Sum.inr ⟨l, i⟩ =>
        Fin.lastCases (fun i ↦ Sum.inr i) (fun l₀ i ↦ Sum.inl (Sum.inr ⟨l₀, i⟩)) l i
  invFun
    | Sum.inl (Sum.inl p) => Sum.inl p
    | Sum.inl (Sum.inr ⟨l₀, i⟩) => Sum.inr ⟨l₀.castSucc, i⟩
    | Sum.inr i => Sum.inr ⟨Fin.last L', i⟩
  left_inv
    | Sum.inl _ => rfl
    | Sum.inr ⟨l, i⟩ => by refine Fin.lastCases ?_ (fun _ _ ↦ ?_) l i <;> simp
  right_inv
    | Sum.inl (Sum.inl _) => rfl
    | Sum.inl (Sum.inr ⟨l₀, i⟩) => by simp [Fin.lastCases_castSucc]
    | Sum.inr i => by simp [Fin.lastCases_last]

namespace AffineDeepLinearNet

variable {L : ℕ} {M : Fin (L + 1) → ℕ}

/-- **Binder-free positive-semidefinite outer-product Hessian rank bound with bias**: under
zero-mean inputs ($\mu_x = 0$), $1 \le L$, and positive-semidefinite covariance $\Sigma_{xx}$
of rank $r = \mathrm{rank}(\Sigma_{xx})$,
$\mathrm{rank}(H_o^{\mathrm{aff}}(0, \Sigma_{xx})) \le q (r + M_L - q) + M_L$. -/
theorem rank_affineOuterHessian_zero_le_of_posSemidef (A : AffineDeepLinearNet L M) (hL : 1 ≤ L)
    {Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ} (hSxx : Sxx.PosSemidef) :
    (A.affineOuterHessian 0 Sxx).rank ≤
      minLayerDim L (preprocessWidths L M Sxx.rank) *
        (Sxx.rank + M (Fin.last L) - minLayerDim L (preprocessWidths L M Sxx.rank)) +
        M (Fin.last L) :=
  (A.rank_affineOuterHessian_zero_le_add hL Sxx).trans
    (Nat.add_le_add_right (A.lin.rank_outerHessian_le_of_posSemidef hL hSxx) _)

/-- **Exact rank equality for the zero-mean affine outer-product Hessian**: for $1 \le L$ and any
second-moment matrix $\Sigma_{xx}$, eliminating the non-last blocks against the identity block on
the final-layer bias $b^L$ yields
$\mathrm{rank}(H_o^{\mathrm{aff}}(0, \Sigma_{xx})) =
\mathrm{rank}(H_o^{\mathrm{lin}}(\Sigma_{xx})) + M_L$. -/
theorem rank_affineOuterHessian_zero_eq_add (A : AffineDeepLinearNet L M) (hL : 1 ≤ L)
    (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ) :
    (A.affineOuterHessian 0 Sxx).rank = (A.lin.outerHessian Sxx).rank + M (Fin.last L) := by
  rcases L with _ | L'; · omega
  let e := affineParamSplitLastBiasEquiv L' M
  let Early := ParamIdx (L' + 1) M ⊕ Σ l₀ : Fin L', Fin (M l₀.castSucc.succ)
  let K_ty := Fin (M (Fin.last (L' + 1)))
  let H₁ : Matrix Early Early ℝ := Matrix.fromBlocks (A.lin.outerHessian Sxx) 0 0 0
  let U : Matrix Early K_ty ℝ := Matrix.of fun p c ↦ A.biasOuterFactor (e.symm (Sum.inl p)) c
  have hB_last : A.lin.suffixChainBwd (Fin.last L') = (1 : Matrix K_ty K_ty ℝ) := by
    rw [← DeepLinearNet.transpose_suffixChain, DeepLinearNet.suffixChain_def]
    change (A.lin.weightChainFwd (Fin.last (L' + 1)) (Fin.last (L' + 1)) le_rfl)ᵀ = 1
    rw [DeepLinearNet.weightChainFwd_self, Matrix.transpose_one]
  have hsub_B : A.biasOuterFactor.submatrix e.symm id =
      Matrix.fromRows U (1 : Matrix K_ty K_ty ℝ) := by
    ext (p | i) c
    · rfl
    · simp only [Matrix.submatrix_apply, id_eq, Matrix.fromRows_apply_inr]
      change A.biasOuterFactor (Sum.inr ⟨Fin.last L', i⟩) c = (1 : Matrix K_ty K_ty ℝ) i c
      rw [A.biasOuterFactor_inr, hB_last]
  have hsub_H : (Matrix.fromBlocks (A.lin.outerHessian Sxx)
        (0 : Matrix _ (Σ l : Fin (L' + 1), Fin (M l.succ)) ℝ)
        (0 : Matrix (Σ l : Fin (L' + 1), Fin (M l.succ)) _ ℝ) 0).submatrix e.symm e.symm =
      Matrix.fromBlocks H₁ (0 : Matrix Early K_ty ℝ) (0 : Matrix K_ty Early ℝ)
        (0 : Matrix K_ty K_ty ℝ) := by
    ext ((p₁ | ⟨l₁, i₁⟩) | i₁) ((p₂ | ⟨l₂, i₂⟩) | i₂) <;>
      simp [e, affineParamSplitLastBiasEquiv, H₁]
  have hsub_tot : (A.affineOuterHessian 0 Sxx).submatrix e.symm e.symm =
      Matrix.fromBlocks H₁ (0 : Matrix Early K_ty ℝ) (0 : Matrix K_ty Early ℝ)
        (0 : Matrix K_ty K_ty ℝ) +
        Matrix.fromRows U (1 : Matrix K_ty K_ty ℝ) *
          (Matrix.fromRows U (1 : Matrix K_ty K_ty ℝ))ᵀ := by
    rw [A.affineOuterHessian_zero_mean Sxx, ← hsub_H, ← hsub_B, ← Matrix.ext_iff]
    intro x y
    simp [Matrix.mul_apply]
  rw [← Matrix.rank_submatrix (A.affineOuterHessian 0 Sxx) e.symm e.symm, hsub_tot,
    rank_fromBlocks_add_fromRows_one_mul_transpose H₁ U]
  have hH₁ : H₁.rank = (A.lin.outerHessian Sxx).rank := by
    simpa [H₁] using rank_fromBlocks_diag (A.lin.outerHessian Sxx)
      (0 : Matrix (Σ l₀ : Fin L', Fin (M l₀.castSucc.succ))
        (Σ l₀ : Fin L', Fin (M l₀.castSucc.succ)) ℝ)
  rw [hH₁, Fintype.card_fin]

/-- **Exact bias outer-product Hessian rank under positive-definite input covariance**: for
$1 \le L$, positive-definite $\Sigma_{xx}$, and maximal contiguous chain rank on `A.lin`,
$\mathrm{rank}(H_o^{\mathrm{aff}}(0, \Sigma_{xx})) = q (M_0 + M_L - q) + M_L$. -/
theorem rank_affineOuterHessian_zero_posDef_eq (A : AffineDeepLinearNet L M) (hL : 1 ≤ L)
    (hW : A.lin.HasMaximalChainRank) {Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ}
    (hSxx : Sxx.PosDef) :
    (A.affineOuterHessian 0 Sxx).rank =
      minLayerDim L M * (M 0 + M (Fin.last L) - minLayerDim L M) + M (Fin.last L) := by
  rw [A.rank_affineOuterHessian_zero_eq_add hL Sxx, hW.rank_outerHessian hL hSxx]

/-- **Exact bias outer-product Hessian rank under rank-`r` input covariance**: for $1 \le L$,
$\Sigma_{xx} = C S_r C^\top$ with $\mathrm{rank}(C) = r$ and $S_r \succ 0$, and maximal contiguous
chain rank on `A.lin.preprocessInput C`,
$\mathrm{rank}(H_o^{\mathrm{aff}}(0, C S_r C^\top)) = q (r + M_L - q) + M_L$. -/
theorem rank_affineOuterHessian_zero_preprocess_eq (A : AffineDeepLinearNet L M) (hL : 1 ≤ L)
    {r : ℕ} {C : Matrix (Fin (M 0)) (Fin r) ℝ} (hC : C.rank = r)
    {Sr : Matrix (Fin r) (Fin r) ℝ} (hSr : Sr.PosDef)
    (hW : (A.lin.preprocessInput C).HasMaximalChainRank) :
    (A.affineOuterHessian 0 (C * Sr * Cᵀ)).rank =
      minLayerDim L (preprocessWidths L M r) *
        (r + M (Fin.last L) - minLayerDim L (preprocessWidths L M r)) + M (Fin.last L) := by
  rw [A.rank_affineOuterHessian_zero_eq_add hL _,
    A.lin.rank_outerHessian_preprocess_eq hL hC hSr hW]

end AffineDeepLinearNet

/-! ### 2. Two-layer bias formulas and homogeneous input coordinate reduction -/

/-- Homogeneous input vector $[x^\top, 1]^\top \in \mathbb{R}^{d + 1}$ appending unit coordinate
$1$ at `Fin.last d`. -/
def homogVec {d : ℕ} (x : Fin d → ℝ) : Fin (d + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) x 1

/-- Definitional expansion of `homogVec`. -/
theorem homogVec_def {d : ℕ} (x : Fin d → ℝ) :
    homogVec x = Fin.snoc (α := fun _ ↦ ℝ) x 1 := by rfl

@[simp, grind =] theorem homogVec_castSucc {d : ℕ} (x : Fin d → ℝ) (j : Fin d) :
    homogVec x j.castSucc = x j := by simp [homogVec]

@[simp, grind =] theorem homogVec_last {d : ℕ} (x : Fin d → ℝ) :
    homogVec x (Fin.last d) = 1 := by simp [homogVec]

/-- Augmented residual-input covariance $\Omega_{\mathrm{aug}} = [\Omega \mid \mu_\delta] \in
\mathbb{R}^{K \times (d + 1)}$ combining $\Omega = \mathbb{E}[\delta x^\top]$ and mean residual
$\mu_\delta = \mathbb{E}[\delta]$. -/
def augResidual {K d : ℕ} (Ω : Matrix (Fin K) (Fin d) ℝ) (μδ : Fin K → ℝ) :
    Matrix (Fin K) (Fin (d + 1)) ℝ :=
  Matrix.of fun c j ↦ Fin.snoc (α := fun _ ↦ ℝ) (Ω c) (μδ c) j

/-- Definitional expansion of `augResidual`. -/
theorem augResidual_def {K d : ℕ} (Ω : Matrix (Fin K) (Fin d) ℝ) (μδ : Fin K → ℝ) :
    augResidual Ω μδ = Matrix.of fun c j ↦ Fin.snoc (α := fun _ ↦ ℝ) (Ω c) (μδ c) j := by rfl

@[simp, grind =] theorem augResidual_castSucc {K d : ℕ} (Ω : Matrix (Fin K) (Fin d) ℝ)
    (μδ : Fin K → ℝ) (c : Fin K) (j : Fin d) :
    augResidual Ω μδ c j.castSucc = Ω c j := by simp [augResidual]

@[simp, grind =] theorem augResidual_last {K d : ℕ} (Ω : Matrix (Fin K) (Fin d) ℝ)
    (μδ : Fin K → ℝ) (c : Fin K) :
    augResidual Ω μδ c (Fin.last d) = μδ c := by simp [augResidual]

/-- At a single sample `(x, δ)`, the outer product $\delta [x^\top, 1]$ equals
`augResidual (Matrix.vecMulVec δ x) δ`. -/
theorem vecMulVec_homogVec {K d : ℕ} (δ : Fin K → ℝ) (x : Fin d → ℝ) :
    Matrix.vecMulVec δ (homogVec x) = augResidual (Matrix.vecMulVec δ x) δ := by
  ext c j; refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j <;> simp [Matrix.vecMulVec_apply]

/-- Canonical parameter equivalence identifying the parameters $(W^1, W^2, b^1, b^2)$ of a
$2$-layer affine network on widths `![d, M₁, K]` with linear parameters $([W^1 \mid b^1], W^2)$
on homogeneous widths `![d + 1, M₁, K]` together with the output bias $b^2 \in \mathbb{R}^K$. -/
def twoLayerAffineParamEquiv (d M₁ K : ℕ) :
    AffineParamIdx 2 ![d, M₁, K] ≃ ParamIdx 2 ![d + 1, M₁, K] ⊕ Fin K where
  toFun
    | Sum.inl ⟨⟨0, _⟩, (i, j)⟩ => Sum.inl ⟨0, (i, j.castSucc)⟩
    | Sum.inl ⟨⟨1, _⟩, (c, i)⟩ => Sum.inl ⟨1, (c, i)⟩
    | Sum.inr ⟨⟨0, _⟩, i⟩ => Sum.inl ⟨0, (i, Fin.last d)⟩
    | Sum.inr ⟨⟨1, _⟩, c⟩ => Sum.inr c
  invFun
    | Sum.inl ⟨⟨0, _⟩, (i, j)⟩ =>
        Fin.lastCases (motive := fun _ ↦ AffineParamIdx 2 ![d, M₁, K])
          (Sum.inr ⟨0, i⟩) (fun j₀ ↦ Sum.inl ⟨0, (i, j₀)⟩) j
    | Sum.inl ⟨⟨1, _⟩, (c, i)⟩ => Sum.inl ⟨1, (c, i)⟩
    | Sum.inr c => Sum.inr ⟨1, c⟩
  left_inv
    | Sum.inl ⟨⟨0, _⟩, (_, j)⟩ =>
        Fin.lastCases_castSucc (motive := fun _ ↦ AffineParamIdx 2 ![d, M₁, K]) (j : Fin d)
    | Sum.inl ⟨⟨1, _⟩, (_, _)⟩ => rfl
    | Sum.inr ⟨⟨0, _⟩, _⟩ => Fin.lastCases_last
    | Sum.inr ⟨⟨1, _⟩, _⟩ => rfl
  right_inv
    | Sum.inl ⟨⟨0, _⟩, (i, j)⟩ => by
        let f : AffineParamIdx 2 ![d, M₁, K] → ParamIdx 2 ![d + 1, M₁, K] ⊕ Fin K
          | Sum.inl ⟨⟨0, _⟩, (i₁, j₁)⟩ => Sum.inl ⟨0, (i₁, j₁.castSucc)⟩
          | Sum.inl ⟨⟨1, _⟩, (c₁, i₁)⟩ => Sum.inl ⟨1, (c₁, i₁)⟩
          | Sum.inr ⟨⟨0, _⟩, i₁⟩ => Sum.inl ⟨0, (i₁, Fin.last d)⟩
          | Sum.inr ⟨⟨1, _⟩, c₁⟩ => Sum.inr c₁
        exact Fin.lastCases
          (motive := fun j' : Fin (d + 1) ↦
            f (Fin.lastCases (motive := fun _ ↦ AffineParamIdx 2 ![d, M₁, K])
                (Sum.inr ⟨0, i⟩) (fun j₀ ↦ Sum.inl ⟨0, (i, j₀)⟩) j') =
              Sum.inl ⟨0, (i, j')⟩)
          (congrArg f (Fin.lastCases_last (motive := fun _ ↦ AffineParamIdx 2 ![d, M₁, K])))
          (fun j₀ ↦ congrArg f
            (Fin.lastCases_castSucc (motive := fun _ ↦ AffineParamIdx 2 ![d, M₁, K]) j₀))
          (j : Fin (d + 1))
    | Sum.inl ⟨⟨1, _⟩, (_, _)⟩ => rfl
    | Sum.inr _ => rfl

@[simp, grind =] theorem twoLayerAffineParamEquiv_inl_zero {d M₁ K : ℕ} (ij : Fin M₁ × Fin d) :
    twoLayerAffineParamEquiv d M₁ K (Sum.inl ⟨0, ij⟩) =
      Sum.inl ⟨0, (ij.1, ij.2.castSucc)⟩ := by rfl

@[simp, grind =] theorem twoLayerAffineParamEquiv_inl_one {d M₁ K : ℕ} (ci : Fin K × Fin M₁) :
    twoLayerAffineParamEquiv d M₁ K (Sum.inl ⟨1, ci⟩) = Sum.inl ⟨1, ci⟩ := by rfl

@[simp, grind =] theorem twoLayerAffineParamEquiv_inr_zero {d M₁ K : ℕ} (i : Fin M₁) :
    twoLayerAffineParamEquiv d M₁ K (Sum.inr ⟨0, i⟩) = Sum.inl ⟨0, (i, Fin.last d)⟩ := by rfl

@[simp, grind =] theorem twoLayerAffineParamEquiv_inr_one {d M₁ K : ℕ} (c : Fin K) :
    twoLayerAffineParamEquiv d M₁ K (Sum.inr ⟨1, c⟩) = Sum.inr c := by rfl

namespace AffineDeepLinearNet

/-- Homogeneous $2$-layer linear network $([W^1 \mid b^1], W^2)$ on widths `![d + 1, M₁, K]`
associated with `A : AffineDeepLinearNet 2 ![d, M₁, K]`. -/
def toHomogTwoLayerNet {d M₁ K : ℕ} (A : AffineDeepLinearNet 2 ![d, M₁, K]) :
    DeepLinearNet 2 ![d + 1, M₁, K] where
  weights
    | ⟨0, _⟩ => Matrix.of fun (i : Fin M₁) (j : Fin (d + 1)) ↦
        Fin.snoc (α := fun _ ↦ ℝ) (fun j₀ : Fin d ↦ A.lin.weights 0 i j₀) (A.bias 0 i) j
    | ⟨1, _⟩ => A.lin.weights 1

/-- Homogeneous evaluation identity $F(x) = W^2 ([W^1 \mid b^1] [x^\top, 1]^\top) + b^2$
for a $2$-layer affine network. -/
theorem eval_eq_toHomogTwoLayerNet_add_bias {d M₁ K : ℕ} (A : AffineDeepLinearNet 2 ![d, M₁, K])
    (x : Fin d → ℝ) :
    (show Fin K → ℝ from A.eval x) =
      (show Fin K → ℝ from A.toHomogTwoLayerNet.eval (homogVec x)) +
        (show Fin K → ℝ from A.bias 1) := by
  ext c
  have hfirst : ∀ i : Fin M₁, (A.toHomogTwoLayerNet.weights 0 *ᵥ homogVec x) i =
      (A.lin.weights 0 *ᵥ x + A.bias 0) i := fun i ↦ by
    change (∑ j : Fin (d + 1),
      Fin.snoc (α := fun _ ↦ ℝ) (fun j₀ : Fin d ↦ A.lin.weights 0 i j₀) (A.bias 0 i) j *
        homogVec x j) = (∑ j : Fin d, A.lin.weights 0 i j * x j) + A.bias 0 i
    rw [Fin.sum_univ_castSucc]; simp
  have hend : ∀ j : Fin (d + 1), A.toHomogTwoLayerNet.endToEndMatrix c j =
      ∑ i : Fin M₁, A.lin.weights 1 c i * A.toHomogTwoLayerNet.weights 0 i j := fun j ↦ by
    have h1 := congr_fun (congr_fun
      (A.toHomogTwoLayerNet.weightChainFwd_succ_left 1 (Fin.zero_le _)) c) j
    have h0 := A.toHomogTwoLayerNet.weightChainFwd_single 0
    refine h1.trans ?_
    change (∑ i : Fin M₁, A.lin.weights 1 c i *
      A.toHomogTwoLayerNet.weightChainFwd (0 : Fin 2).succ (0 : Fin 2).castSucc
        (Fin.zero_le _) i j) = _
    exact Finset.sum_congr rfl fun i _ ↦
      congrArg (A.lin.weights 1 c i * ·) (congr_fun (congr_fun h0 i) j)
  have hlhs : A.eval x c =
      (∑ i : Fin M₁, A.lin.weights 1 c i * (A.lin.weights 0 *ᵥ x + A.bias 0) i) + A.bias 1 c := by
    have he := congr_fun (A.eval_def x) c
    have h1 := congr_fun (A.forwardAffine_succ 1 x) c
    have h0 := A.forwardAffine_succ 0 x
    have hz := A.forwardAffine_zero x
    refine he.trans (h1.trans (congrArg (· + A.bias 1 c) ?_))
    exact Finset.sum_congr (rfl : Finset.univ = Finset.univ) fun i _ ↦
      congrArg (A.lin.weights 1 c i * ·)
        ((congr_fun h0 i).trans (congr_fun (congrArg (A.lin.weights 0 *ᵥ · + A.bias 0) hz) i))
  have hrhs : A.toHomogTwoLayerNet.eval (homogVec x) c =
      ∑ i : Fin M₁, A.lin.weights 1 c i * (A.lin.weights 0 *ᵥ x + A.bias 0) i := by
    change (∑ j : Fin (d + 1), A.toHomogTwoLayerNet.endToEndMatrix c j * homogVec x j) = _
    simp only [hend, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hfirst i]
    change (∑ j : Fin (d + 1), A.lin.weights 1 c i * A.toHomogTwoLayerNet.weights 0 i j *
      homogVec x j) = A.lin.weights 1 c i * ∑ j : Fin (d + 1),
        A.toHomogTwoLayerNet.weights 0 i j * homogVec x j
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  change A.eval x c = A.toHomogTwoLayerNet.eval (homogVec x) c + A.bias 1 c
  rw [hlhs, hrhs]

/-- Second-derivative functional Hessian $H_f^{\mathrm{aff}}(\Omega, \mu_\delta)$ of a $2$-layer
affine network `A : AffineDeepLinearNet 2 ![d, M₁, K]` with residual-input covariance
$\Omega = \mathbb{E}[\delta x^\top]$ and expected residual $\mu_\delta = \mathbb{E}[\delta]$. -/
def twoLayerFunctionalHessian {d M₁ K : ℕ} (A : AffineDeepLinearNet 2 ![d, M₁, K])
    (Ω : Matrix (Fin K) (Fin d) ℝ) (μδ : Fin K → ℝ) :
    Matrix (AffineParamIdx 2 ![d, M₁, K]) (AffineParamIdx 2 ![d, M₁, K]) ℝ :=
  (Matrix.fromBlocks (A.toHomogTwoLayerNet.functionalHessian (augResidual Ω μδ))
    (0 : Matrix (ParamIdx 2 ![d + 1, M₁, K]) (Fin K) ℝ)
    (0 : Matrix (Fin K) (ParamIdx 2 ![d + 1, M₁, K]) ℝ)
    (0 : Matrix (Fin K) (Fin K) ℝ)).submatrix
    (twoLayerAffineParamEquiv d M₁ K) (twoLayerAffineParamEquiv d M₁ K)

/-- Definitional expansion of `AffineDeepLinearNet.twoLayerFunctionalHessian`. -/
theorem twoLayerFunctionalHessian_def {d M₁ K : ℕ} (A : AffineDeepLinearNet 2 ![d, M₁, K])
    (Ω : Matrix (Fin K) (Fin d) ℝ) (μδ : Fin K → ℝ) :
    A.twoLayerFunctionalHessian Ω μδ =
      (Matrix.fromBlocks (A.toHomogTwoLayerNet.functionalHessian (augResidual Ω μδ))
        (0 : Matrix (ParamIdx 2 ![d + 1, M₁, K]) (Fin K) ℝ)
        (0 : Matrix (Fin K) (ParamIdx 2 ![d + 1, M₁, K]) ℝ)
        (0 : Matrix (Fin K) (Fin K) ℝ)).submatrix
        (twoLayerAffineParamEquiv d M₁ K) (twoLayerAffineParamEquiv d M₁ K) := by rfl

/-- Reindexing `A.twoLayerFunctionalHessian Ω μδ` by `twoLayerAffineParamEquiv` yields the block
matrix `Matrix.fromBlocks` of the homogeneous $2$-layer linear `functionalHessian` on widths
`![d + 1, M₁, K]` with `augResidual Ω μδ` and zero on the output-bias $b^2$ coordinates. -/
theorem twoLayerFunctionalHessian_submatrix_eq_fromBlocks {d M₁ K : ℕ}
    (A : AffineDeepLinearNet 2 ![d, M₁, K]) (Ω : Matrix (Fin K) (Fin d) ℝ) (μδ : Fin K → ℝ) :
    (A.twoLayerFunctionalHessian Ω μδ).submatrix
        (twoLayerAffineParamEquiv d M₁ K).symm (twoLayerAffineParamEquiv d M₁ K).symm =
      Matrix.fromBlocks (A.toHomogTwoLayerNet.functionalHessian (augResidual Ω μδ))
        (0 : Matrix (ParamIdx 2 ![d + 1, M₁, K]) (Fin K) ℝ)
        (0 : Matrix (Fin K) (ParamIdx 2 ![d + 1, M₁, K]) ℝ)
        (0 : Matrix (Fin K) (Fin K) ℝ) := by
  ext p q; simp [twoLayerFunctionalHessian_def]

private lemma rank_eq_of_submatrix_eq {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (B : Matrix (Fin m₂) (Fin n₂) ℝ)
    (hm : m₁ = m₂) (hn : n₁ = n₂)
    (h : ∀ (i : Fin m₂) (j : Fin n₂), A (finCongr hm.symm i) (finCongr hn.symm j) = B i j) :
    A.rank = B.rank := by
  have hsub : A.submatrix (finCongr hm.symm) (finCongr hn.symm) = B := by ext i j; exact h i j
  rw [← hsub, Matrix.rank_submatrix]

private lemma ofParamVec_weights_apply {L : ℕ} {M : Fin (L + 1) → ℕ}
    (θ : AffineParamIdx L M → ℝ) (l : Fin L) (i : Fin (M l.succ)) (j : Fin (M l.castSucc)) :
    (ofParamVec θ).lin.weights l i j = θ (Sum.inl ⟨l, (i, j)⟩) := by rfl

private lemma ofParamVec_bias_apply {L : ℕ} {M : Fin (L + 1) → ℕ}
    (θ : AffineParamIdx L M → ℝ) (l : Fin L) (i : Fin (M l.succ)) :
    (ofParamVec θ).bias l i = θ (Sum.inr ⟨l, i⟩) := by rfl

/-- **Second-derivative Fréchet verification of `twoLayerFunctionalHessian`**: at input `x` and
fixed residual vector `δ`, differentiating the sample functional gradient
`θ ↦ ((ofParamVec θ).fullAffineJacobian x)ᵀ *ᵥ δ` at `A.toParamVec` yields
`A.twoLayerFunctionalHessian (Matrix.vecMulVec δ x) δ`. -/
theorem hasFDerivAt_transpose_fullAffineJacobian_mulVec {d M₁ K : ℕ}
    (A : AffineDeepLinearNet 2 ![d, M₁, K]) (x : Fin d → ℝ) (δ : Fin K → ℝ) :
    HasFDerivAt
      (fun θ : AffineParamIdx 2 ![d, M₁, K] → ℝ ↦
        ((ofParamVec θ).fullAffineJacobian x)ᵀ *ᵥ δ)
      ((A.twoLayerFunctionalHessian (Matrix.vecMulVec δ x) δ).mulVecLin).toContinuousLinearMap
      A.toParamVec := by
  let Ω_s : Matrix (Fin (![d + 1, M₁, K] (Fin.last 2))) (Fin (![d + 1, M₁, K] 0)) ℝ :=
    augResidual (Matrix.vecMulVec δ x) δ
  let H := A.twoLayerFunctionalHessian (Matrix.vecMulVec δ x) δ
  let c₀ : AffineParamIdx 2 ![d, M₁, K] → ℝ := fun p ↦ match p with
    | Sum.inl ⟨⟨0, _⟩, _⟩ => 0
    | Sum.inl ⟨⟨1, _⟩, _⟩ => 0
    | Sum.inr ⟨⟨0, _⟩, _⟩ => 0
    | Sum.inr ⟨⟨1, _⟩, c⟩ => δ c
  have hblk01 : ∀ (i : Fin M₁) (j : Fin (d + 1)) (c : Fin K) (i' : Fin M₁),
      A.toHomogTwoLayerNet.functionalHessianBlock Ω_s 0 1 (i, j) (c, i') =
        (if i = i' then 1 else 0) * (augResidual (Matrix.vecMulVec δ x) δ) c j :=
    fun i j c i' ↦ by
      have hM : A.toHomogTwoLayerNet.transFunctionalHessianBlock Ω_s 0 1 (i, j) (i', c) =
          (if i = i' then 1 else 0) * (augResidual (Matrix.vecMulVec δ x) δ) c j := by
        rw [DeepLinearNet.transFunctionalHessianBlock_of_lt _ _ (by decide : (0 : Fin 2) < 1),
          Matrix.kroneckerMap_apply]
        have h1 := congr_fun (congr_fun (A.toHomogTwoLayerNet.weightChainBwd_self 1) i) i'
        have h2 : (A.toHomogTwoLayerNet.prefixChain 0 * Ω_sᵀ *
            A.toHomogTwoLayerNet.suffixChain 1) j c =
            (augResidual (Matrix.vecMulVec δ x) δ) c j := by
          rw [DeepLinearNet.prefixChain_def, DeepLinearNet.suffixChain_def]
          change (A.toHomogTwoLayerNet.weightChainFwd 0 0 le_rfl * Ω_sᵀ *
            A.toHomogTwoLayerNet.weightChainFwd (Fin.last 2) (Fin.last 2) le_rfl) j c = _
          rw [A.toHomogTwoLayerNet.weightChainFwd_self, A.toHomogTwoLayerNet.weightChainFwd_self,
            Matrix.one_mul, Matrix.mul_one]
          rfl
        exact congrArg₂ (· * ·) (h1.trans Matrix.one_apply) h2
      have hcomm := congr_fun (congr_fun (Matrix.mul_kroneckerComm
        (A.toHomogTwoLayerNet.transFunctionalHessianBlock Ω_s 0 1)) (i, j)) (c, i')
      rw [DeepLinearNet.functionalHessianBlock_def]
      exact hcomm.trans hM
  have hblk10 : ∀ (c : Fin K) (i i' : Fin M₁) (j : Fin (d + 1)),
      A.toHomogTwoLayerNet.functionalHessianBlock Ω_s 1 0 (c, i) (i', j) =
        (augResidual (Matrix.vecMulVec δ x) δ) c j * (if i = i' then 1 else 0) :=
    fun c i i' j ↦ by
      have hM : A.toHomogTwoLayerNet.transFunctionalHessianBlock Ω_s 1 0 (c, i) (j, i') =
          (augResidual (Matrix.vecMulVec δ x) δ) c j * (if i = i' then 1 else 0) := by
        rw [DeepLinearNet.transFunctionalHessianBlock_of_gt _ _ (by decide : (0 : Fin 2) < 1),
          Matrix.kroneckerMap_apply]
        have h1 : (A.toHomogTwoLayerNet.suffixChainBwd 1 * Ω_s *
            A.toHomogTwoLayerNet.prefixChainBwd 0) c j =
            (augResidual (Matrix.vecMulVec δ x) δ) c j := by
          rw [DeepLinearNet.suffixChainBwd_def, DeepLinearNet.prefixChainBwd_def]
          change (A.toHomogTwoLayerNet.weightChainBwd (Fin.last 2) (Fin.last 2) le_rfl * Ω_s *
            A.toHomogTwoLayerNet.weightChainBwd 0 0 le_rfl) c j = _
          rw [A.toHomogTwoLayerNet.weightChainBwd_self, A.toHomogTwoLayerNet.weightChainBwd_self,
            Matrix.one_mul, Matrix.mul_one]
          rfl
        have h2 := congr_fun (congr_fun (A.toHomogTwoLayerNet.weightChainFwd_self 1) i) i'
        exact congrArg₂ (· * ·) h1 (h2.trans Matrix.one_apply)
      have hcomm := congr_fun (congr_fun (Matrix.mul_kroneckerComm
        (A.toHomogTwoLayerNet.transFunctionalHessianBlock Ω_s 1 0)) (c, i)) (i', j)
      rw [DeepLinearNet.functionalHessianBlock_def]
      exact hcomm.trans hM
  have hsuf0 : ∀ (θ' : AffineParamIdx 2 ![d, M₁, K] → ℝ) (c : Fin K) (i : Fin M₁),
      (ofParamVec θ').lin.suffixChain 0 c i = θ' (Sum.inl ⟨1, (c, i)⟩) := fun θ' c i ↦ by
    rw [DeepLinearNet.suffixChain_def]
    exact (congr_fun (congr_fun ((ofParamVec θ').lin.weightChainFwd_single 1) c) i).trans
      (ofParamVec_weights_apply θ' 1 c i)
  have hsuf1 : ∀ (θ' : AffineParamIdx 2 ![d, M₁, K] → ℝ) (c c' : Fin K),
      (ofParamVec θ').lin.suffixChain 1 c c' = (1 : Matrix (Fin K) (Fin K) ℝ) c c' :=
    fun θ' c c' ↦ by
      rw [DeepLinearNet.suffixChain_def]
      exact congr_fun (congr_fun ((ofParamVec θ').lin.weightChainFwd_self (Fin.last 2)) c) c'
  have hH_sum : ∀ (θ : AffineParamIdx 2 ![d, M₁, K] → ℝ) (p : AffineParamIdx 2 ![d, M₁, K]),
      (H *ᵥ θ) p =
        (∑ i' : Fin M₁, ∑ j' : Fin d, H p (Sum.inl ⟨0, (i', j')⟩) * θ (Sum.inl ⟨0, (i', j')⟩)) +
        (∑ c' : Fin K, ∑ i' : Fin M₁, H p (Sum.inl ⟨1, (c', i')⟩) * θ (Sum.inl ⟨1, (c', i')⟩)) +
        ((∑ i' : Fin M₁, H p (Sum.inr ⟨0, i'⟩) * θ (Sum.inr ⟨0, i'⟩)) +
         (∑ c' : Fin K, H p (Sum.inr ⟨1, c'⟩) * θ (Sum.inr ⟨1, c'⟩))) := fun θ p ↦ by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma,
      Fin.sum_univ_two, Fintype.sum_prod_type]
    rfl
  have hcases : ∀ P : AffineParamIdx 2 ![d, M₁, K] → Prop,
      (∀ (i : Fin M₁) (j : Fin d), P (Sum.inl ⟨0, (i, j)⟩)) →
      (∀ (c : Fin K) (i : Fin M₁), P (Sum.inl ⟨1, (c, i)⟩)) →
      (∀ i : Fin M₁, P (Sum.inr ⟨0, i⟩)) →
      (∀ c : Fin K, P (Sum.inr ⟨1, c⟩)) →
      ∀ p, P p := by
    rintro P h0 h1 hb0 hb1 (⟨⟨_ | ⟨_ | _, _⟩, _⟩, ij⟩ | ⟨⟨_ | ⟨_ | _, _⟩, _⟩, i⟩)
    · exact h0 ij.1 ij.2
    · exact h1 ij.1 ij.2
    · omega
    · exact hb0 i
    · exact hb1 i
    · omega
  have hfn : (fun θ : AffineParamIdx 2 ![d, M₁, K] → ℝ ↦
      ((ofParamVec θ).fullAffineJacobian x)ᵀ *ᵥ δ) = fun θ ↦ H.mulVecLin θ + c₀ := by
    ext θ p
    refine hcases (fun p ↦ (∑ c : Fin K, (ofParamVec θ).fullAffineJacobian x c p * δ c) =
      (H *ᵥ θ) p + c₀ p) (fun i j ↦ ?_) (fun c i ↦ ?_) (fun i ↦ ?_) (fun c ↦ ?_) p
    · have h00 : ∀ (i' : Fin M₁) (j' : Fin d),
          H (Sum.inl ⟨0, (i, j)⟩) (Sum.inl ⟨0, (i', j')⟩) = 0 := fun i' j' ↦ by
        change A.toHomogTwoLayerNet.functionalHessianBlock Ω_s 0 0
          (i, j.castSucc) (i', j'.castSucc) = 0
        rw [DeepLinearNet.functionalHessianBlock_self]; rfl
      have h01 : ∀ (c' : Fin K) (i' : Fin M₁),
          H (Sum.inl ⟨0, (i, j)⟩) (Sum.inl ⟨1, (c', i')⟩) =
            (if i = i' then 1 else 0) * (δ c' * x j) := fun c' i' ↦ by
        change A.toHomogTwoLayerNet.functionalHessianBlock Ω_s 0 1
          (i, j.castSucc) (c', i') = _
        rw [hblk01, augResidual_castSucc, Matrix.vecMulVec_apply]
      have h0b0 : ∀ i' : Fin M₁, H (Sum.inl ⟨0, (i, j)⟩) (Sum.inr ⟨0, i'⟩) = 0 := fun i' ↦ by
        change A.toHomogTwoLayerNet.functionalHessianBlock Ω_s 0 0
          (i, j.castSucc) (i', Fin.last d) = 0
        rw [DeepLinearNet.functionalHessianBlock_self]; rfl
      have h0b1 : ∀ c' : Fin K, H (Sum.inl ⟨0, (i, j)⟩) (Sum.inr ⟨1, c'⟩) = 0 := fun _ ↦ rfl
      have hl : ∀ c : Fin K, (ofParamVec θ).fullAffineJacobian x c (Sum.inl ⟨0, (i, j)⟩) =
          θ (Sum.inl ⟨1, (c, i)⟩) * x j := fun c ↦
        (fullAffineJacobian_inl (ofParamVec θ) x c 0 (i, j)).trans
          (congrArg₂ (· * ·) (hsuf0 θ c i) (congr_fun (forwardAffine_zero (ofParamVec θ) x) j))
      change (∑ c : Fin K, (ofParamVec θ).fullAffineJacobian x c (Sum.inl ⟨0, (i, j)⟩) * δ c) =
        (H *ᵥ θ) (Sum.inl ⟨0, (i, j)⟩) + 0
      rw [add_zero, hH_sum]
      simp_rw [hl, h00, h01, h0b0, h0b1, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp; ring
      · intro i' _ hi'; simp [hi'.symm]
      · simp
    · have h10 : ∀ (i' : Fin M₁) (j' : Fin d),
          H (Sum.inl ⟨1, (c, i)⟩) (Sum.inl ⟨0, (i', j')⟩) =
            (δ c * x j') * (if i = i' then 1 else 0) := fun i' j' ↦ by
        change A.toHomogTwoLayerNet.functionalHessianBlock Ω_s 1 0 (c, i) (i', j'.castSucc) = _
        rw [hblk10, augResidual_castSucc, Matrix.vecMulVec_apply]
      have h11 : ∀ (c' : Fin K) (i' : Fin M₁),
          H (Sum.inl ⟨1, (c, i)⟩) (Sum.inl ⟨1, (c', i')⟩) = 0 := fun c' i' ↦ by
        change A.toHomogTwoLayerNet.functionalHessianBlock Ω_s 1 1 (c, i) (c', i') = 0
        rw [DeepLinearNet.functionalHessianBlock_self]; rfl
      have h1b0 : ∀ i' : Fin M₁,
          H (Sum.inl ⟨1, (c, i)⟩) (Sum.inr ⟨0, i'⟩) = δ c * (if i = i' then 1 else 0) :=
        fun i' ↦ by
          change A.toHomogTwoLayerNet.functionalHessianBlock Ω_s 1 0 (c, i) (i', Fin.last d) = _
          rw [hblk10, augResidual_last]
      have h1b1 : ∀ c' : Fin K, H (Sum.inl ⟨1, (c, i)⟩) (Sum.inr ⟨1, c'⟩) = 0 := fun _ ↦ rfl
      have hact : (ofParamVec θ).forwardAffine (1 : Fin 2).castSucc x i =
          (∑ j : Fin d, θ (Sum.inl ⟨0, (i, j)⟩) * x j) + θ (Sum.inr ⟨0, i⟩) := by
        have h0 := congr_fun (forwardAffine_succ (ofParamVec θ) 0 x) i
        have hz := forwardAffine_zero (ofParamVec θ) x
        have hz' := congr_fun (congrArg
          ((ofParamVec θ).lin.weights 0 *ᵥ · + (ofParamVec θ).bias 0) hz) i
        exact h0.trans (hz'.trans (congrArg₂ (· + ·)
          (Finset.sum_congr (rfl : Finset.univ = Finset.univ) fun j _ ↦
            congrArg (· * x j) (ofParamVec_weights_apply θ 0 i j))
          (ofParamVec_bias_apply θ 0 i)))
      have hl : ∀ c' : Fin K, (ofParamVec θ).fullAffineJacobian x c' (Sum.inl ⟨1, (c, i)⟩) =
          (if c' = c then 1 else 0) *
            ((∑ j : Fin d, θ (Sum.inl ⟨0, (i, j)⟩) * x j) + θ (Sum.inr ⟨0, i⟩)) := fun c' ↦
        (fullAffineJacobian_inl (ofParamVec θ) x c' 1 (c, i)).trans
          (congrArg₂ (· * ·) ((hsuf1 θ c' c).trans Matrix.one_apply) hact)
      change (∑ c' : Fin K, (ofParamVec θ).fullAffineJacobian x c' (Sum.inl ⟨1, (c, i)⟩) * δ c') =
        (H *ᵥ θ) (Sum.inl ⟨1, (c, i)⟩) + 0
      rw [add_zero, hH_sum]
      simp_rw [hl, h10, h11, h1b0, h1b1, zero_mul, Finset.sum_const_zero, add_zero]
      have hlhs : (∑ c' : Fin K, ((if c' = c then 1 else 0) *
            ((∑ j : Fin d, θ (Sum.inl ⟨0, (i, j)⟩) * x j) + θ (Sum.inr ⟨0, i⟩))) * δ c') =
          ((∑ j : Fin d, θ (Sum.inl ⟨0, (i, j)⟩) * x j) + θ (Sum.inr ⟨0, i⟩)) * δ c := by
        rw [Finset.sum_eq_single c]; · simp
        · intro c' _ hc'; simp [hc']
        · simp
      have hr1 : (∑ i' : Fin M₁, ∑ j' : Fin d,
            ((δ c * x j') * (if i = i' then 1 else 0)) * θ (Sum.inl ⟨0, (i', j')⟩)) =
          ∑ j' : Fin d, (δ c * x j') * θ (Sum.inl ⟨0, (i, j')⟩) := by
        rw [Finset.sum_eq_single i]; · simp
        · intro i' _ hi'; simp [hi'.symm]
        · simp
      have hr2 : (∑ i' : Fin M₁, (δ c * (if i = i' then 1 else 0)) * θ (Sum.inr ⟨0, i'⟩)) =
          δ c * θ (Sum.inr ⟨0, i⟩) := by
        rw [Finset.sum_eq_single i]; · simp
        · intro i' _ hi'; simp [hi'.symm]
        · simp
      rw [hlhs, hr1, hr2, add_mul, Finset.sum_mul]
      congr 1
      · exact Finset.sum_congr rfl fun j' _ ↦ by ring
      · ring
    · have hb00 : ∀ (i' : Fin M₁) (j' : Fin d),
          H (Sum.inr ⟨0, i⟩) (Sum.inl ⟨0, (i', j')⟩) = 0 := fun i' j' ↦ by
        change A.toHomogTwoLayerNet.functionalHessianBlock Ω_s 0 0
          (i, Fin.last d) (i', j'.castSucc) = 0
        rw [DeepLinearNet.functionalHessianBlock_self]; rfl
      have hb01 : ∀ (c' : Fin K) (i' : Fin M₁),
          H (Sum.inr ⟨0, i⟩) (Sum.inl ⟨1, (c', i')⟩) =
            (if i = i' then 1 else 0) * δ c' := fun c' i' ↦ by
        change A.toHomogTwoLayerNet.functionalHessianBlock Ω_s 0 1 (i, Fin.last d) (c', i') = _
        rw [hblk01, augResidual_last]
      have hb0b0 : ∀ i' : Fin M₁, H (Sum.inr ⟨0, i⟩) (Sum.inr ⟨0, i'⟩) = 0 := fun i' ↦ by
        change A.toHomogTwoLayerNet.functionalHessianBlock Ω_s 0 0
          (i, Fin.last d) (i', Fin.last d) = 0
        rw [DeepLinearNet.functionalHessianBlock_self]; rfl
      have hb0b1 : ∀ c' : Fin K, H (Sum.inr ⟨0, i⟩) (Sum.inr ⟨1, c'⟩) = 0 := fun _ ↦ rfl
      have hl : ∀ c' : Fin K, (ofParamVec θ).fullAffineJacobian x c' (Sum.inr ⟨0, i⟩) =
          θ (Sum.inl ⟨1, (c', i)⟩) := fun c' ↦
        (fullAffineJacobian_inr (ofParamVec θ) x c' 0 i).trans (hsuf0 θ c' i)
      change (∑ c' : Fin K, (ofParamVec θ).fullAffineJacobian x c' (Sum.inr ⟨0, i⟩) * δ c') =
        (H *ᵥ θ) (Sum.inr ⟨0, i⟩) + 0
      rw [add_zero, hH_sum]
      simp_rw [hl, hb00, hb01, hb0b0, hb0b1, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
      refine Finset.sum_congr rfl fun c' _ ↦ ?_
      rw [Finset.sum_eq_single i]; · simp; ring
      · intro i' _ hi'; simp [hi'.symm]
      · simp
    · have hl : ∀ c' : Fin K, (ofParamVec θ).fullAffineJacobian x c' (Sum.inr ⟨1, c⟩) =
          if c' = c then 1 else 0 := fun c' ↦
        (fullAffineJacobian_inr (ofParamVec θ) x c' 1 c).trans
          ((hsuf1 θ c' c).trans Matrix.one_apply)
      have hr0 : ∀ q : AffineParamIdx 2 ![d, M₁, K], H (Sum.inr ⟨1, c⟩) q = 0 := by
        rintro (⟨⟨_ | ⟨_ | _, _⟩, _⟩, _⟩ | ⟨⟨_ | ⟨_ | _, _⟩, _⟩, _⟩) <;> first | rfl | omega
      have hHz : (H *ᵥ θ) (Sum.inr ⟨1, c⟩) = 0 := by simp [Matrix.mulVec, dotProduct, hr0]
      change (∑ c' : Fin K, (ofParamVec θ).fullAffineJacobian x c' (Sum.inr ⟨1, c⟩) * δ c') =
        (H *ᵥ θ) (Sum.inr ⟨1, c⟩) + δ c
      rw [hHz, zero_add]; simp_rw [hl]
      rw [Finset.sum_eq_single c]; · simp
      · intro c' _ hc'; simp [hc']
      · simp
  rw [hfn]
  exact (H.mulVecLin.toContinuousLinearMap).hasFDerivAt.add_const c₀

/-- **Exact functional Hessian rank for $2$-layer affine networks with bias**: the functional
Hessian has rank $2 M_1 \mathrm{rank}(\Omega_{\mathrm{aug}}) =
2 q_f M_1 + 2 q_f \mathrm{rank}(\Omega_{\mathrm{aug}}) - 2 q_f^2$, where
$q_f = \mathrm{minFuncDim}(2, (d + 1, M_1, K), \mathrm{rank}(\Omega_{\mathrm{aug}}))$. -/
theorem rank_twoLayerFunctionalHessian {d M₁ K : ℕ} (A : AffineDeepLinearNet 2 ![d, M₁, K])
    (Ω : Matrix (Fin K) (Fin d) ℝ) (μδ : Fin K → ℝ) :
    (A.twoLayerFunctionalHessian Ω μδ).rank = 2 * M₁ * (augResidual Ω μδ).rank ∧
      (A.twoLayerFunctionalHessian Ω μδ).rank =
        2 * minFuncDim 2 ![d + 1, M₁, K] (augResidual Ω μδ).rank * M₁ +
          2 * minFuncDim 2 ![d + 1, M₁, K] (augResidual Ω μδ).rank * (augResidual Ω μδ).rank -
          2 * minFuncDim 2 ![d + 1, M₁, K] (augResidual Ω μδ).rank ^ 2 := by
  have hrk : (A.twoLayerFunctionalHessian Ω μδ).rank =
      (A.toHomogTwoLayerNet.functionalHessian (augResidual Ω μδ)).rank := by
    rw [← Matrix.rank_submatrix (A.twoLayerFunctionalHessian Ω μδ)
      (twoLayerAffineParamEquiv d M₁ K).symm (twoLayerAffineParamEquiv d M₁ K).symm,
      A.twoLayerFunctionalHessian_submatrix_eq_fromBlocks, rank_fromBlocks_diag,
      Matrix.rank_zero, add_zero]
  let Ω_h : Matrix (Fin (![d + 1, M₁, K] (Fin.last 2))) (Fin (![d + 1, M₁, K] 0)) ℝ :=
    augResidual Ω μδ
  have hΩ_rk : Ω_h.rank = (augResidual Ω μδ).rank :=
    rank_eq_of_submatrix_eq Ω_h (augResidual Ω μδ) rfl rfl (fun _ _ ↦ rfl)
  have htwo := A.toHomogTwoLayerNet.rank_functionalHessian_two Ω_h
  have hhid : totalHiddenNeurons 2 ![d + 1, M₁, K] = M₁ := by simp [totalHiddenNeurons_def]
  have h1 : (A.toHomogTwoLayerNet.functionalHessian Ω_h).rank =
      2 * M₁ * (augResidual Ω μδ).rank := htwo.1.trans (by rw [hΩ_rk]; rfl)
  have h2 : (A.toHomogTwoLayerNet.functionalHessian Ω_h).rank =
      2 * minFuncDim 2 ![d + 1, M₁, K] (augResidual Ω μδ).rank * M₁ +
        2 * minFuncDim 2 ![d + 1, M₁, K] (augResidual Ω μδ).rank * (augResidual Ω μδ).rank -
        2 * minFuncDim 2 ![d + 1, M₁, K] (augResidual Ω μδ).rank ^ 2 := by
    have h2' := htwo.2; rw [hhid, hΩ_rk] at h2'; exact h2'
  exact ⟨hrk.trans h1, hrk.trans h2⟩

/-- In the non-bottleneck regime $\mathrm{rank}(\Omega_{\mathrm{aug}}) = s' \le M_1$,
`(A.twoLayerFunctionalHessian Ω μδ).rank = 2 * s' * M₁`. -/
theorem rank_twoLayerFunctionalHessian_of_le {d M₁ K s' : ℕ}
    (A : AffineDeepLinearNet 2 ![d, M₁, K]) (Ω : Matrix (Fin K) (Fin d) ℝ) (μδ : Fin K → ℝ)
    (hs' : (augResidual Ω μδ).rank = s') :
    (A.twoLayerFunctionalHessian Ω μδ).rank = 2 * s' * M₁ := by
  rw [(A.rank_twoLayerFunctionalHessian Ω μδ).1, hs', Nat.mul_right_comm]

end AffineDeepLinearNet

/-- Two-layer bias functional-Hessian rank formula identity:
$2 \min(r, K) M_1 + \mathbf{1}\{r < K\} \cdot 2 M_1 = 2 \min(K, r + 1) M_1$. -/
theorem two_layer_bias_functional_rank_eq (r M₁ K : ℕ) :
    2 * min r K * M₁ + (if r < K then 2 * M₁ else 0) = 2 * min K (r + 1) * M₁ := by
  rcases lt_or_ge r K with h | h
  · have h1 : min r K = r := min_eq_left h.le
    have h2 : min K (r + 1) = r + 1 := min_eq_right h
    simp only [h, ↓reduceIte, h1, h2]; ring
  · have hnot : ¬ r < K := not_lt.mpr h
    have h1 : min r K = K := min_eq_right h
    have h2 : min K (r + 1) = K := min_eq_left (by omega)
    simp [hnot, h1, h2]

/-- Exact algebraic reconciliation between the two-layer bias loss-Hessian rank formula
$2 q' (M_1 - q) + q (K + r + 1) + K$ ($q = \min(r, K)$, $q' = \min(r + 1, K)$) and the general
$L$-layer non-bottleneck bias loss-Hessian rank formula $2 q' M_1 + q' (r + K) - 2 q'^2 + 2 q'$ at
$L = 2$ whenever $\min(r + 1, K) \le M_1$. -/
theorem two_layer_bias_loss_rank_reconciliation {r M₁ K : ℕ} (hM₁ : min (r + 1) K ≤ M₁) :
    let q := min r K
    let q' := min (r + 1) K
    2 * q' * (M₁ - q) + q * (K + r + 1) + K =
      2 * q' * M₁ + q' * (r + K) - 2 * q' ^ 2 + 2 * q' := by
  dsimp only
  rcases lt_or_ge r K with h | h
  · have hq : min r K = r := min_eq_left h.le
    have hq' : min (r + 1) K = r + 1 := min_eq_left h
    rw [hq'] at hM₁; rw [hq, hq']
    have hrM : r ≤ M₁ := by omega
    have hsub : 2 * (r + 1) ^ 2 ≤ 2 * (r + 1) * M₁ + (r + 1) * (r + K) := by
      have h1 : 2 * (r + 1) ^ 2 ≤ 2 * (r + 1) * M₁ := by
        rw [sq, ← Nat.mul_assoc]; exact Nat.mul_le_mul_left (2 * (r + 1)) hM₁
      omega
    zify [hrM, hsub]; ring
  · have hq : min r K = K := min_eq_right h
    have hq' : min (r + 1) K = K := min_eq_right (by omega)
    rw [hq'] at hM₁; rw [hq, hq']
    have hsub : 2 * K ^ 2 ≤ 2 * K * M₁ + K * (r + K) := by
      have h1 : 2 * K ^ 2 ≤ 2 * K * M₁ := by
        rw [sq, ← Nat.mul_assoc]; exact Nat.mul_le_mul_left (2 * K) hM₁
      omega
    zify [hM₁, hsub]; ring

/-! ### 3. Empirical Neural Tangent Kernel, network Jacobian, and Fisher rank -/

/-- Stacked dataset Jacobian matrix $J_{\mathcal{D}} \in \mathbb{R}^{(N \times K) \times \Theta}$
assembled from per-sample Jacobians `J : Fin N → Matrix (Fin K) Θ ℝ`. -/
def datasetJacobian {N K : ℕ} {Θ : Type*} (J : Fin N → Matrix (Fin K) Θ ℝ) :
    Matrix (Fin N × Fin K) Θ ℝ :=
  Matrix.of fun ic θ ↦ J ic.1 ic.2 θ

/-- Definitional expansion of `datasetJacobian`. -/
theorem datasetJacobian_def {N K : ℕ} {Θ : Type*} (J : Fin N → Matrix (Fin K) Θ ℝ) :
    datasetJacobian J = Matrix.of fun ic θ ↦ J ic.1 ic.2 θ := by rfl

@[simp, grind =] theorem datasetJacobian_apply {N K : ℕ} {Θ : Type*}
    (J : Fin N → Matrix (Fin K) Θ ℝ) (ic : Fin N × Fin K) (θ : Θ) :
    datasetJacobian J ic θ = J ic.1 ic.2 θ := by rfl

/-- Empirical Neural Tangent Kernel (NTK) Gram matrix
$\widehat{\Sigma}_{\mathrm{NTK}} = J_{\mathcal{D}} J_{\mathcal{D}}^\top \in
\mathbb{R}^{(N \times K) \times (N \times K)}$. -/
def empiricalNTK {N K : ℕ} {Θ : Type*} [Fintype Θ] (J : Fin N → Matrix (Fin K) Θ ℝ) :
    Matrix (Fin N × Fin K) (Fin N × Fin K) ℝ :=
  datasetJacobian J * (datasetJacobian J)ᵀ

/-- Definitional expansion of `empiricalNTK`. -/
theorem empiricalNTK_def {N K : ℕ} {Θ : Type*} [Fintype Θ] (J : Fin N → Matrix (Fin K) Θ ℝ) :
    empiricalNTK J = datasetJacobian J * (datasetJacobian J)ᵀ := by rfl

@[simp, grind =] theorem empiricalNTK_apply {N K : ℕ} {Θ : Type*} [Fintype Θ]
    (J : Fin N → Matrix (Fin K) Θ ℝ) (ic jc : Fin N × Fin K) :
    empiricalNTK J ic jc = (J ic.1 * (J jc.1)ᵀ) ic.2 jc.2 := by
  simp [empiricalNTK_def, Matrix.mul_apply]

/-- Sample-pair `(i, j)` block identity: `(J i * (J j)ᵀ) c c' = empiricalNTK J (i, c) (j, c')`. -/
theorem mul_transpose_apply_eq_empiricalNTK {N K : ℕ} {Θ : Type*} [Fintype Θ]
    (J : Fin N → Matrix (Fin K) Θ ℝ) (i j : Fin N) (c c' : Fin K) :
    (J i * (J j)ᵀ) c c' = empiricalNTK J (i, c) (j, c') :=
  (empiricalNTK_apply J (i, c) (j, c')).symm

/-- `empiricalNTK J` is symmetric. -/
theorem isSymm_empiricalNTK {N K : ℕ} {Θ : Type*} [Fintype Θ]
    (J : Fin N → Matrix (Fin K) Θ ℝ) : (empiricalNTK J).IsSymm := by
  rw [Matrix.IsSymm, empiricalNTK_def, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- `empiricalNTK J` is positive-semidefinite. -/
theorem posSemidef_empiricalNTK {N K : ℕ} {Θ : Type*} [Fintype Θ]
    (J : Fin N → Matrix (Fin K) Θ ℝ) : (empiricalNTK J).PosSemidef := by
  simpa only [empiricalNTK_def, conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (datasetJacobian J)

/-- Scalar-output ($K = 1$) empirical NTK Gram matrix
$\widehat{\Sigma}_{ij} = (\nabla_\theta F_\theta(x_i))^\top \nabla_\theta F_\theta(x_j)$. -/
def scalarEmpiricalNTK {N : ℕ} {Θ : Type*} [Fintype Θ] (g : Fin N → Θ → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ g i ⬝ᵥ g j

/-- Definitional expansion of `scalarEmpiricalNTK`. -/
theorem scalarEmpiricalNTK_def {N : ℕ} {Θ : Type*} [Fintype Θ] (g : Fin N → Θ → ℝ) :
    scalarEmpiricalNTK g = Matrix.of fun i j ↦ g i ⬝ᵥ g j := by rfl

@[simp, grind =] theorem scalarEmpiricalNTK_apply {N : ℕ} {Θ : Type*} [Fintype Θ]
    (g : Fin N → Θ → ℝ) (i j : Fin N) :
    scalarEmpiricalNTK g i j = g i ⬝ᵥ g j := by rfl

/-- For scalar outputs ($K = 1$), `scalarEmpiricalNTK g` is the `(i, 0) × (j, 0)` reindexing of
`empiricalNTK (fun i ↦ Matrix.replicateRow (Fin 1) (g i))`, and its rank equals
`(Matrix.of g).rank`. -/
theorem rank_scalarEmpiricalNTK {N : ℕ} {Θ : Type*} [Fintype Θ] (g : Fin N → Θ → ℝ) :
    (empiricalNTK (fun i ↦ Matrix.replicateRow (Fin 1) (g i))).submatrix
        (fun i : Fin N ↦ (i, (0 : Fin 1))) (fun j : Fin N ↦ (j, (0 : Fin 1))) =
      scalarEmpiricalNTK g ∧
      (scalarEmpiricalNTK g).rank = (Matrix.of g).rank := by
  have hEq : scalarEmpiricalNTK g = Matrix.of g * (Matrix.of g)ᵀ := by
    ext i j; simp [scalarEmpiricalNTK_apply, dotProduct, Matrix.mul_apply]
  refine ⟨?_, ?_⟩
  · ext i j; simp [empiricalNTK_apply, scalarEmpiricalNTK_apply, dotProduct, Matrix.mul_apply]
  · rw [hEq, rank_mul_transpose_self]

/-- Sample-averaged empirical Fisher (outer-product Gauss–Newton) matrix
$F_{\mathcal{D}} = \frac{1}{N} J_{\mathcal{D}}^\top J_{\mathcal{D}} \in
\mathbb{R}^{\Theta \times \Theta}$. -/
noncomputable def empiricalFisher {N K : ℕ} {Θ : Type*}
    (J : Fin N → Matrix (Fin K) Θ ℝ) : Matrix Θ Θ ℝ :=
  (1 / (N : ℝ)) • ((datasetJacobian J)ᵀ * datasetJacobian J)

/-- Definitional expansion of `empiricalFisher`. -/
theorem empiricalFisher_def {N K : ℕ} {Θ : Type*} (J : Fin N → Matrix (Fin K) Θ ℝ) :
    empiricalFisher J = (1 / (N : ℝ)) • ((datasetJacobian J)ᵀ * datasetJacobian J) := by rfl

/-- Sample-average decomposition $F_{\mathcal{D}} = \frac{1}{N} \sum_{i=1}^N J_i^\top J_i$. -/
theorem empiricalFisher_eq_sum {N K : ℕ} {Θ : Type*} (J : Fin N → Matrix (Fin K) Θ ℝ) :
    empiricalFisher J = (1 / (N : ℝ)) • ∑ i : Fin N, (J i)ᵀ * J i := by
  rw [empiricalFisher_def]; congr 1; ext θ₁ θ₂
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

/-- `empiricalFisher J` is positive-semidefinite. -/
theorem posSemidef_empiricalFisher {N K : ℕ} {Θ : Type*} [Finite Θ]
    (J : Fin N → Matrix (Fin K) Θ ℝ) : (empiricalFisher J).PosSemidef := by
  rw [empiricalFisher_def, ← conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.posSemidef_conjTranspose_mul_self (datasetJacobian J)).smul (by positivity)

private lemma rank_smul_ne_zero {m n : Type*} [Fintype n] {c : ℝ} (hc : c ≠ 0)
    (A : Matrix m n ℝ) : (c • A).rank = A.rank := by
  have hrange : LinearMap.range (c • A).mulVecLin = LinearMap.range A.mulVecLin := by
    ext y; simp only [LinearMap.mem_range, mulVecLin_apply]
    refine ⟨fun ⟨v, hv⟩ ↦ ⟨c • v, ?_⟩, fun ⟨v, hv⟩ ↦ ⟨c⁻¹ • v, ?_⟩⟩
    · rw [Matrix.mulVec_smul, ← Matrix.smul_mulVec, hv]
    · rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, hv]
  rw [Matrix.rank, Matrix.rank, hrange]

/-- The empirical NTK Gram matrix has the same rank as `datasetJacobian J`. -/
theorem rank_empiricalNTK {N K : ℕ} {Θ : Type*} [Fintype Θ] (J : Fin N → Matrix (Fin K) Θ ℝ) :
    (empiricalNTK J).rank = (datasetJacobian J).rank := by
  rw [empiricalNTK_def, rank_mul_transpose_self]

/-- For $0 < N$, the empirical Fisher matrix has the same rank as `datasetJacobian J`. -/
theorem rank_empiricalFisher {N K : ℕ} {Θ : Type*} [Fintype Θ] (hN : 0 < N)
    (J : Fin N → Matrix (Fin K) Θ ℝ) :
    (empiricalFisher J).rank = (datasetJacobian J).rank := by
  rw [empiricalFisher_def, rank_smul_ne_zero (one_div_ne_zero (Nat.cast_ne_zero.mpr hN.ne')),
    rank_transpose_mul_self]

/-- **Rank equality of empirical NTK and empirical Fisher**: for $0 < N$,
$\mathrm{rank}(\widehat{\Sigma}_{\mathrm{NTK}}) = \mathrm{rank}(F_{\mathcal{D}})$. -/
theorem rank_empiricalNTK_eq_rank_empiricalFisher {N K : ℕ} {Θ : Type*} [Fintype Θ]
    (hN : 0 < N) (J : Fin N → Matrix (Fin K) Θ ℝ) :
    (empiricalNTK J).rank = (empiricalFisher J).rank := by
  rw [rank_empiricalNTK, rank_empiricalFisher hN]

/-- Gram factorization $\Sigma_{xx} = \frac{1}{N} X^\top X$ of `empiricalInputCov` in terms of the
row-sample data matrix `Matrix.of x : Matrix (Fin N) (Fin d) ℝ`. -/
theorem empiricalInputCov_eq_transpose_mul_self {N d : ℕ} (x : Fin N → Fin d → ℝ) :
    empiricalInputCov x = (1 / (N : ℝ)) • ((Matrix.of x)ᵀ * Matrix.of x) := by
  ext a b; simp [empiricalInputCov_apply, Matrix.mul_apply]

/-- The empirical input second-moment matrix `empiricalInputCov x` is positive-semidefinite. -/
theorem posSemidef_empiricalInputCov {N d : ℕ} (x : Fin N → Fin d → ℝ) :
    (empiricalInputCov x).PosSemidef := by
  rw [empiricalInputCov_eq_transpose_mul_self, ← conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.posSemidef_conjTranspose_mul_self (Matrix.of x)).smul (by positivity)

/-- For $0 < N$, the rank of `empiricalInputCov x` equals `(Matrix.of x).rank`. -/
theorem rank_empiricalInputCov {N d : ℕ} (hN : 0 < N) (x : Fin N → Fin d → ℝ) :
    (empiricalInputCov x).rank = (Matrix.of x).rank := by
  rw [empiricalInputCov_eq_transpose_mul_self,
    rank_smul_ne_zero (one_div_ne_zero (Nat.cast_ne_zero.mpr hN.ne')), rank_transpose_mul_self]

/-- When $0 < N$ and the dataset `Matrix.of x` has full input rank $d$, `empiricalInputCov x` is
positive-definite. -/
theorem posDef_empiricalInputCov_of_rank_eq {N d : ℕ} (hN : 0 < N)
    {x : Fin N → Fin d → ℝ} (hx : (Matrix.of x).rank = d) :
    (empiricalInputCov x).PosDef := by
  have hinj : Function.Injective (Matrix.of x).mulVec :=
    ((Matrix.of x).rank_eq_card_iff_mulVec_injective).mp (by simpa using hx)
  have hH : (empiricalInputCov x).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact isSymm_empiricalInputCov x
  refine PosDef.of_dotProduct_mulVec_pos hH fun v hv ↦ ?_
  have hXv : Matrix.of x *ᵥ v ≠ 0 := fun h0 ↦ hv (hinj (by rwa [Matrix.mulVec_zero]))
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin N, (Matrix.of x *ᵥ v) i ≠ 0 := by
    by_contra! h; exact hXv (funext h)
  have hquad : star v ⬝ᵥ (empiricalInputCov x *ᵥ v) =
      (1 / (N : ℝ)) * ((Matrix.of x *ᵥ v) ⬝ᵥ (Matrix.of x *ᵥ v)) := by
    rw [star_trivial, empiricalInputCov_eq_transpose_mul_self, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
      Matrix.vecMul_transpose]
  rw [hquad]
  refine mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr hN)) ?_
  exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg _)
    ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩

namespace DeepLinearNet

variable {L : ℕ} {M : Fin (L + 1) → ℕ}

/-- Empirical Neural Tangent Kernel Gram matrix of a deep linear network `W` on dataset
`x : Fin N → Fin (M 0) → ℝ`. -/
def linearEmpiricalNTK (W : DeepLinearNet L M) {N : ℕ} (x : Fin N → Fin (M 0) → ℝ) :
    Matrix (Fin N × Fin (M (Fin.last L))) (Fin N × Fin (M (Fin.last L))) ℝ :=
  empiricalNTK fun i ↦ W.fullJacobian (x i)

/-- Definitional expansion of `DeepLinearNet.linearEmpiricalNTK`. -/
theorem linearEmpiricalNTK_def (W : DeepLinearNet L M) {N : ℕ} (x : Fin N → Fin (M 0) → ℝ) :
    W.linearEmpiricalNTK x = empiricalNTK fun i ↦ W.fullJacobian (x i) := by rfl

@[simp, grind =] theorem linearEmpiricalNTK_apply (W : DeepLinearNet L M) {N : ℕ}
    (x : Fin N → Fin (M 0) → ℝ) (ic jc : Fin N × Fin (M (Fin.last L))) :
    W.linearEmpiricalNTK x ic jc =
      (W.fullJacobian (x ic.1) * (W.fullJacobian (x jc.1))ᵀ) ic.2 jc.2 :=
  empiricalNTK_apply _ ic jc

/-- For any deep linear network `W` and dataset `x`, the empirical Fisher matrix of sample
Jacobians `i ↦ W.fullJacobian (x i)` equals `W.outerHessian (empiricalInputCov x)`. -/
theorem empiricalFisher_fullJacobian_eq_outerHessian (W : DeepLinearNet L M) {N : ℕ}
    (x : Fin N → Fin (M 0) → ℝ) :
    empiricalFisher (fun i ↦ W.fullJacobian (x i)) = W.outerHessian (empiricalInputCov x) := by
  have hkron : ((1 : Matrix (Fin (M (Fin.last L))) (Fin (M (Fin.last L))) ℝ) ⊗ₖ
      empiricalInputCov x) =
      (1 / (N : ℝ)) • ∑ i : Fin N,
        ((1 : Matrix (Fin (M (Fin.last L))) (Fin (M (Fin.last L))) ℝ) ⊗ₖ
          Matrix.vecMulVec (x i) (x i)) := by
    ext ⟨c₁, a⟩ ⟨c₂, b⟩
    simp [empiricalInputCov_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Finset.mul_sum,
      mul_left_comm]
  rw [empiricalFisher_eq_sum, W.outerHessian_eq_outerFactorMatrix_mul, hkron,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [W.transpose_fullJacobian_mul_fullJacobian, W.outerHessian_eq_outerFactorMatrix_mul]

/-- For $0 < N$, `(W.linearEmpiricalNTK x).rank = (W.outerHessian (empiricalInputCov x)).rank`. -/
theorem rank_linearEmpiricalNTK_eq_rank_outerHessian (W : DeepLinearNet L M) {N : ℕ}
    (hN : 0 < N) (x : Fin N → Fin (M 0) → ℝ) :
    (W.linearEmpiricalNTK x).rank = (W.outerHessian (empiricalInputCov x)).rank := by
  rw [linearEmpiricalNTK_def, rank_empiricalNTK_eq_rank_empiricalFisher hN,
    W.empiricalFisher_fullJacobian_eq_outerHessian]

/-- **Unconditional empirical NTK rank bound for deep linear networks**: for $1 \le L$, $0 < N$,
$\mathrm{rank}(\widehat{\Sigma}_{\mathrm{NTK}}) \le q (r + M_L - q)$ where
$r = \mathrm{rank}(X)$ and $q = \min(r, M_1, \dots, M_L)$. -/
theorem rank_linearEmpiricalNTK_le (W : DeepLinearNet L M) (hL : 1 ≤ L) {N : ℕ} (hN : 0 < N)
    (x : Fin N → Fin (M 0) → ℝ) :
    (W.linearEmpiricalNTK x).rank ≤
      minLayerDim L (preprocessWidths L M (Matrix.of x).rank) *
        ((Matrix.of x).rank + M (Fin.last L) -
          minLayerDim L (preprocessWidths L M (Matrix.of x).rank)) := by
  rw [W.rank_linearEmpiricalNTK_eq_rank_outerHessian hN]
  have h := W.rank_outerHessian_le_of_posSemidef hL (posSemidef_empiricalInputCov x)
  rwa [rank_empiricalInputCov hN x] at h

/-- **Exact empirical NTK rank for full-rank datasets**: when $1 \le L$, $0 < N$,
$\mathrm{rank}(X) = M_0$, and `W` has maximal contiguous chain rank,
$\mathrm{rank}(\widehat{\Sigma}_{\mathrm{NTK}}) = q (M_0 + M_L - q)$. -/
theorem HasMaximalChainRank.rank_linearEmpiricalNTK {W : DeepLinearNet L M} (hL : 1 ≤ L)
    (hW : W.HasMaximalChainRank) {N : ℕ} (hN : 0 < N) {x : Fin N → Fin (M 0) → ℝ}
    (hx : (Matrix.of x).rank = M 0) :
    (W.linearEmpiricalNTK x).rank =
      minLayerDim L M * (M 0 + M (Fin.last L) - minLayerDim L M) := by
  rw [W.rank_linearEmpiricalNTK_eq_rank_outerHessian hN,
    hW.rank_outerHessian hL (posDef_empiricalInputCov_of_rank_eq hN hx)]

/-- **Exact empirical NTK rank for general rank-`r` datasets**: for $1 \le L$, $0 < N$, and
$r = \mathrm{rank}(X)$, if $\Sigma_{xx} = C S_r C^\top$ with $S_r \succ 0$ and
`W.preprocessInput C` has maximal contiguous chain rank, then
$\mathrm{rank}(\widehat{\Sigma}_{\mathrm{NTK}}) = q (r + M_L - q)$. -/
theorem rank_linearEmpiricalNTK_preprocess_eq (W : DeepLinearNet L M) (hL : 1 ≤ L) {N : ℕ}
    (hN : 0 < N) (x : Fin N → Fin (M 0) → ℝ)
    (C : Matrix (Fin (M 0)) (Fin (Matrix.of x).rank) ℝ)
    (Sr : Matrix (Fin (Matrix.of x).rank) (Fin (Matrix.of x).rank) ℝ)
    (hcov : empiricalInputCov x = C * Sr * Cᵀ) (hSr : Sr.PosDef)
    (hW : (W.preprocessInput C).HasMaximalChainRank) :
    (W.linearEmpiricalNTK x).rank =
      minLayerDim L (preprocessWidths L M (Matrix.of x).rank) *
        ((Matrix.of x).rank + M (Fin.last L) -
          minLayerDim L (preprocessWidths L M (Matrix.of x).rank)) := by
  have hC : C.rank = (Matrix.of x).rank := by
    rw [← rank_mul_posDef_mul_transpose C hSr, ← hcov, rank_empiricalInputCov hN x]
  rw [W.rank_linearEmpiricalNTK_eq_rank_outerHessian hN, hcov,
    W.rank_outerHessian_preprocess_eq hL hC hSr hW]

/-- Variant of `rank_linearEmpiricalNTK_preprocess_eq` parameterized by an explicit rank index `r`
with `C.rank = r`. -/
theorem rank_linearEmpiricalNTK_of_cov_eq (W : DeepLinearNet L M) (hL : 1 ≤ L) {N r : ℕ}
    (hN : 0 < N) {x : Fin N → Fin (M 0) → ℝ} {C : Matrix (Fin (M 0)) (Fin r) ℝ} (hC : C.rank = r)
    {Sr : Matrix (Fin r) (Fin r) ℝ} (hcov : empiricalInputCov x = C * Sr * Cᵀ) (hSr : Sr.PosDef)
    (hW : (W.preprocessInput C).HasMaximalChainRank) :
    (W.linearEmpiricalNTK x).rank =
      minLayerDim L (preprocessWidths L M r) *
        (r + M (Fin.last L) - minLayerDim L (preprocessWidths L M r)) := by
  rw [W.rank_linearEmpiricalNTK_eq_rank_outerHessian hN, hcov,
    W.rank_outerHessian_preprocess_eq hL hC hSr hW]

end DeepLinearNet

/-- For a $1$-hidden-layer homogeneous nonlinear network with ambient input dimension `d` and
effective data rank `X.rank ≤ d`, `empiricalNonlinearOuterHessian` equals `empiricalFisher` on
per-sample nonlinear Jacobians, and the empirical NTK Gram matrix has rank at most
$|A|(\mathrm{rank}(X) + K - 1)$ on any active neuron superset `A`. -/
theorem rank_nonlinearEmpiricalNTK_le {d m K N : ℕ} (hK : 1 ≤ K)
    (V : Matrix (Fin m) (Fin d) ℝ) (W : Matrix (Fin K) (Fin m) ℝ) {σ σ' : ℝ → ℝ}
    (hσ : IsHomogeneousActivation σ σ') (X : Matrix (Fin d) (Fin N) ℝ)
    (activeSet : Finset (Fin m))
    (hact : ∀ i : Fin m, i ∉ activeSet → sampleActDerivDiag V σ' X i = 0) :
    empiricalNonlinearOuterHessian V W σ σ' X =
      empiricalFisher (fun s ↦ (toNonlinearDNN V W σ σ').nonlinearFullJacobian (fun j ↦ X j s)) ∧
    (empiricalNTK (fun s ↦
      (toNonlinearDNN V W σ σ').nonlinearFullJacobian (fun j ↦ X j s))).rank ≤
      activeSet.card * X.rank + activeSet.card * K - activeSet.card := by
  have hJ : datasetJacobian
      (fun s : Fin N ↦ (toNonlinearDNN V W σ σ').nonlinearFullJacobian (fun j ↦ X j s)) =
      (toNonlinearDNN V W σ σ').datasetJacobian X := by rfl
  refine ⟨?_, ?_⟩
  · rw [empiricalNonlinearOuterHessian_def, empiricalFisher_def, hJ]
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · have h0 : empiricalNTK
          (fun s : Fin 0 ↦ (toNonlinearDNN V W σ σ').nonlinearFullJacobian (fun j ↦ X j s)) = 0 :=
        Subsingleton.elim _ _
      rw [h0, Matrix.rank_zero]; exact Nat.zero_le _
    · rw [rank_empiricalNTK, hJ,
        ← rank_empiricalNonlinearOuterHessian_eq_rank_datasetJacobian hN]
      exact rank_empiricalNonlinearOuterHessian_le hK V W hσ X activeSet hact

/-! ### 4. Concrete non-degenerate intended-domain joint satisfiability witnesses -/

/-- **Multi-layer deep linear network joint satisfiability witness** ($L = 3$,
$M = (3, 2, 2, 3)$, $N = 3$): there exist an explicit $3$-layer bottleneck network `W`, input
dataset `x`, and target dataset `y` simultaneously satisfying `HasMaximalLayerRank`,
`HasMaximalChainRank`, positive-definite input covariance of rank $3$, exact outer-Hessian and
empirical NTK rank $8 = 2 (3 + 3 - 2)$, residual covariance rank $3$, non-aligned endpoint chains,
and positive exact target rank on every transposed functional Hessian column block. -/
theorem exists_joint_deepLinearNet_hessian_ntk_witness :
    ∃ (W : DeepLinearNet 3 ![3, 2, 2, 3]) (x y : Fin 3 → Fin 3 → ℝ),
      let Sxx := empiricalInputCov x
      let Ω := W.residualCovariance Sxx (empiricalCrossCov x y)
      W.HasMaximalLayerRank ∧
      W.HasMaximalChainRank ∧
      Sxx.PosDef ∧
      (Matrix.of x).rank = 3 ∧
      (W.outerHessian Sxx).rank = 8 ∧
      (W.linearEmpiricalNTK x).rank = 8 ∧
      Ω.rank = 3 ∧
      (W.weightChainBwd 1 (Fin.last 3) (Fin.le_last 1) * Ω * W.prefixChainBwd 2).rank = 2 ∧
      (W.weightChainBwd 1 (Fin.last 3) (Fin.le_last 1) * Ω *
        W.weightChainBwd 0 1 (Fin.zero_le 1)).rank = 2 ∧
      ∀ l : Fin 3,
        0 < (W.transFunctionalHessianColBlock Ω l).rank ∧
        (W.transFunctionalHessianColBlock Ω l).rank =
          funcColTargetRank 3 ![3, 2, 2, 3] Ω.rank l := by
  let W₀ : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  let W₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let W₂ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  let W : DeepLinearNet 3 ![3, 2, 2, 3] :=
    { weights := fun l ↦ match l with | ⟨0, _⟩ => W₀ | ⟨1, _⟩ => W₁ | ⟨2, _⟩ => W₂ }
  let x : Fin 3 → Fin 3 → ℝ := fun i j ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
  let y : Fin 3 → Fin 3 → ℝ :=
    fun i c ↦ W.endToEndMatrix c i - 3 * (1 : Matrix (Fin 3) (Fin 3) ℝ) c i
  have hW₀₂ : W₀ * W₂ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i k; fin_cases i <;> fin_cases k <;> simp [W₀, W₂, Matrix.mul_apply, Fin.sum_univ_three]
  have hrkW₀ : W₀.rank = 2 := by
    refine le_antisymm (W₀.rank_le_card_height.trans (by simp)) ?_
    have h := Matrix.rank_mul_le_left W₀ W₂; rwa [hW₀₂, Matrix.rank_one, Fintype.card_fin] at h
  have hrkW₂ : W₂.rank = 2 := by
    refine le_antisymm (W₂.rank_le_card_width.trans (by simp)) ?_
    have h := Matrix.rank_mul_le_right W₀ W₂; rwa [hW₀₂, Matrix.rank_one, Fintype.card_fin] at h
  have hrkW₂₀ : (W₂ * W₀).rank = 2 := by
    refine le_antisymm ((Matrix.rank_mul_le_left W₂ W₀).trans hrkW₂.le) ?_
    have h1 : W₀ * (W₂ * W₀) * W₂ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      calc W₀ * (W₂ * W₀) * W₂ = (W₀ * W₂) * (W₀ * W₂) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hW₀₂, Matrix.mul_one]
    have hle : (W₀ * (W₂ * W₀) * W₂).rank ≤ (W₂ * W₀).rank :=
      (Matrix.rank_mul_le_left _ W₂).trans (Matrix.rank_mul_le_right W₀ _)
    rwa [h1, Matrix.rank_one, Fintype.card_fin] at hle
  have h01 : ∀ (a : Fin 2) (b : Fin 3), W.weightChainFwd 1 0 (by decide) a b = W₀ a b :=
    fun a b ↦ congr_fun (congr_fun (W.weightChainFwd_single 0) a) b
  have h12 : ∀ (a b : Fin 2), W.weightChainFwd 2 1 (by decide) a b = W₁ a b :=
    fun a b ↦ congr_fun (congr_fun (W.weightChainFwd_single 1) a) b
  have h23 : ∀ (a : Fin 3) (b : Fin 2), W.weightChainFwd 3 2 (by decide) a b = W₂ a b :=
    fun a b ↦ congr_fun (congr_fun (W.weightChainFwd_single 2) a) b
  have h02 : ∀ (a : Fin 2) (b : Fin 3), W.weightChainFwd 2 0 (by decide) a b = W₀ a b := fun a b ↦
    (congr_fun (congr_fun (W.weightChainFwd_succ_left 1 (i := 0) (by decide)) a) b).trans
      (by change (∑ k : Fin 2, W₁ a k * W.weightChainFwd 1 0 (by decide) k b) = W₀ a b
          simp only [h01, W₁, Matrix.one_apply, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte])
  have h13 : ∀ (a : Fin 3) (b : Fin 2), W.weightChainFwd 3 1 (by decide) a b = W₂ a b := fun a b ↦
    (congr_fun (congr_fun (W.weightChainFwd_succ_left 2 (i := 1) (by decide)) a) b).trans
      (by change (∑ k : Fin 2, W₂ a k * W.weightChainFwd 2 1 (by decide) k b) = W₂ a b
          simp only [h12, W₁, Matrix.one_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte])
  have h03 : ∀ (a b : Fin 3), W.weightChainFwd 3 0 (by decide) a b = (W₂ * W₀) a b := fun a b ↦
    (congr_fun (congr_fun (W.weightChainFwd_succ_left 2 (i := 0) (by decide)) a) b).trans
      (by change (∑ k : Fin 2, W₂ a k * W.weightChainFwd 2 0 (by decide) k b) =
            ∑ k : Fin 2, W₂ a k * W₀ k b; simp only [h02])
  have hrk_diag : ∀ u : Fin 4, (W.weightChainFwd u u le_rfl).rank = ![3, 2, 2, 3] u := fun u ↦ by
    rw [DeepLinearNet.weightChainFwd_self, Matrix.rank_one, Fintype.card_fin]
  have hW_chain : W.HasMaximalChainRank := by
    rw [DeepLinearNet.hasMaximalChainRank_iff]
    intro j i hij; fin_cases i <;> fin_cases j
    · exact (hrk_diag 0).trans (by decide +revert)
    · exact (AffineDeepLinearNet.rank_eq_of_submatrix_eq _ W₀ rfl rfl h01).trans
        (hrkW₀.trans (by decide +revert))
    · exact (AffineDeepLinearNet.rank_eq_of_submatrix_eq _ W₀ rfl rfl h02).trans
        (hrkW₀.trans (by decide +revert))
    · exact (AffineDeepLinearNet.rank_eq_of_submatrix_eq _ (W₂ * W₀) rfl rfl h03).trans
        (hrkW₂₀.trans (by decide +revert))
    · exact absurd hij (by decide)
    · exact (hrk_diag 1).trans (by decide +revert)
    · exact (AffineDeepLinearNet.rank_eq_of_submatrix_eq _ (1 : Matrix (Fin 2) (Fin 2) ℝ) rfl rfl
        h12).trans (by rw [Matrix.rank_one, Fintype.card_fin]; decide +revert)
    · exact (AffineDeepLinearNet.rank_eq_of_submatrix_eq _ W₂ rfl rfl h13).trans
        (hrkW₂.trans (by decide +revert))
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact (hrk_diag 2).trans (by decide +revert)
    · exact (AffineDeepLinearNet.rank_eq_of_submatrix_eq _ W₂ rfl rfl h23).trans
        (hrkW₂.trans (by decide +revert))
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact (hrk_diag 3).trans (by decide +revert)
  have hx_rk : (Matrix.of x).rank = 3 := by
    change (1 : Matrix (Fin 3) (Fin 3) ℝ).rank = 3; rw [Matrix.rank_one, Fintype.card_fin]
  have hSxx_pos : (empiricalInputCov x).PosDef :=
    posDef_empiricalInputCov_of_rank_eq (by decide) hx_rk
  let Sxx : Matrix (Fin (![3, 2, 2, 3] 0)) (Fin (![3, 2, 2, 3] 0)) ℝ := empiricalInputCov x
  let x' : Fin 3 → Fin (![3, 2, 2, 3] 0) → ℝ := x
  have houter_rk : (W.outerHessian Sxx).rank = 8 :=
    (hW_chain.rank_outerHessian (by decide) (show Sxx.PosDef from hSxx_pos)).trans (by decide)
  have hntk_rk : (W.linearEmpiricalNTK x').rank = 8 :=
    (W.rank_linearEmpiricalNTK_eq_rank_outerHessian (N := 3) (by decide) x').trans houter_rk
  let Syx : Matrix (Fin (![3, 2, 2, 3] (Fin.last 3))) (Fin (![3, 2, 2, 3] 0)) ℝ :=
    empiricalCrossCov x y
  let Ω := W.residualCovariance Sxx Syx
  have hΩ_entry : ∀ c j : Fin 3, Ω c j = (1 : Matrix (Fin 3) (Fin 3) ℝ) c j := fun c j ↦ by
    have hcov : ∀ a b : Fin 3, Sxx a b = (1 / 3 : ℝ) * (1 : Matrix (Fin 3) (Fin 3) ℝ) a b :=
      fun a b ↦ by
        change empiricalInputCov x a b = _
        fin_cases a <;> fin_cases b <;> simp [empiricalInputCov_apply, x, Fin.sum_univ_three]
    have hcross : Syx c j =
        (1 / 3 : ℝ) * W.endToEndMatrix c j - (1 : Matrix (Fin 3) (Fin 3) ℝ) c j := by
      change empiricalCrossCov x y c j = _
      rw [empiricalCrossCov_apply]
      fin_cases c <;> fin_cases j <;> simp [x, y, Matrix.one_apply]
      all_goals ring
    have hmul : (W.endToEndMatrix * Sxx) c j = (1 / 3 : ℝ) * W.endToEndMatrix c j := by
      change (∑ a : Fin 3, W.endToEndMatrix c a * Sxx a j) = _
      simp only [hcov, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]; ring
    change (W.endToEndMatrix * Sxx) c j - Syx c j = (1 : Matrix (Fin 3) (Fin 3) ℝ) c j
    rw [hmul, hcross]; ring
  have hΩ_rk : Ω.rank = 3 :=
    (AffineDeepLinearNet.rank_eq_of_submatrix_eq Ω (1 : Matrix (Fin 3) (Fin 3) ℝ) rfl rfl
      hΩ_entry).trans (by rw [Matrix.rank_one, Fintype.card_fin])
  have hW₂₀_tr : ∀ (a : Fin 2) (c : Fin 3), W₂ c a = W₀ a c := fun a c ↦ by
    fin_cases a <;> fin_cases c <;> simp [W₀, W₂]
  have hbwd13 : ∀ (a : Fin 2) (c : Fin 3),
      W.weightChainBwd 1 (Fin.last 3) (Fin.le_last 1) a c = W₀ a c := fun a c ↦
    (congr_fun (congr_fun (W.transpose_weightChainFwd 3 1 (by decide)).symm a) c).trans
      ((h13 c a).trans (hW₂₀_tr a c))
  have hpre2 : ∀ (c : Fin 3) (b : Fin 2), W.prefixChainBwd 2 c b = W₂ c b := fun c b ↦ by
    rw [DeepLinearNet.prefixChainBwd_def]
    exact (congr_fun (congr_fun (W.transpose_weightChainFwd 2 0 (by decide)).symm c) b).trans
      ((h02 b c).trans (hW₂₀_tr b c).symm)
  have hbwd01 : ∀ (c : Fin 3) (b : Fin 2),
      W.weightChainBwd 0 1 (Fin.zero_le 1) c b = W₂ c b := fun c b ↦
    (congr_fun (congr_fun (W.transpose_weightChainFwd 1 0 (by decide)).symm c) b).trans
      ((h01 b c).trans (hW₂₀_tr b c).symm)
  have hend1 : (W.weightChainBwd 1 (Fin.last 3) (Fin.le_last 1) * Ω * W.prefixChainBwd 2).rank =
      2 :=
    (AffineDeepLinearNet.rank_eq_of_submatrix_eq _ (1 : Matrix (Fin 2) (Fin 2) ℝ) rfl rfl
      (fun a b ↦ by
        have h1 : (W.weightChainBwd 1 (Fin.last 3) (Fin.le_last 1) * Ω * W.prefixChainBwd 2) a b =
            (W₀ * (1 : Matrix (Fin 3) (Fin 3) ℝ) * W₂) a b :=
          Finset.sum_congr (rfl : Finset.univ = Finset.univ) fun c₂ _ ↦ congrArg₂ (· * ·)
            (Finset.sum_congr (rfl : Finset.univ = Finset.univ) fun c₁ _ ↦
              congrArg₂ (· * ·) (hbwd13 a c₁) (hΩ_entry c₁ c₂))
            (hpre2 c₂ b)
        exact h1.trans (by rw [Matrix.mul_one, hW₀₂]))).trans
      (by rw [Matrix.rank_one, Fintype.card_fin])
  have hend2 : (W.weightChainBwd 1 (Fin.last 3) (Fin.le_last 1) * Ω *
      W.weightChainBwd 0 1 (Fin.zero_le 1)).rank = 2 :=
    (AffineDeepLinearNet.rank_eq_of_submatrix_eq _ (1 : Matrix (Fin 2) (Fin 2) ℝ) rfl rfl
      (fun a b ↦ by
        have h1 : (W.weightChainBwd 1 (Fin.last 3) (Fin.le_last 1) * Ω *
            W.weightChainBwd 0 1 (Fin.zero_le 1)) a b =
            (W₀ * (1 : Matrix (Fin 3) (Fin 3) ℝ) * W₂) a b :=
          Finset.sum_congr (rfl : Finset.univ = Finset.univ) fun c₂ _ ↦ congrArg₂ (· * ·)
            (Finset.sum_congr (rfl : Finset.univ = Finset.univ) fun c₁ _ ↦
              congrArg₂ (· * ·) (hbwd13 a c₁) (hΩ_entry c₁ c₂))
            (hbwd01 c₂ b)
        exact h1.trans (by rw [Matrix.mul_one, hW₀₂]))).trans
      (by rw [Matrix.rank_one, Fintype.card_fin])
  refine ⟨W, x, y, hW_chain.hasMaximalLayerRank, hW_chain, hSxx_pos, hx_rk, houter_rk, hntk_rk,
    hΩ_rk, hend1, hend2, fun l ↦ ?_⟩
  have hq : (![3, 2, 2, 3] : Fin 4 → ℕ) 1 = minFuncDim 3 ![3, 2, 2, 3] Ω.rank := by
    rw [hΩ_rk, minFuncDim_def]; decide
  have hcol : (W.transFunctionalHessianColBlock Ω l).rank =
      funcColTargetRank 3 ![3, 2, 2, 3] Ω.rank l :=
    W.rank_transFunctionalHessianColBlock_eq_of_bottleneck (by decide) Ω
      (m := (1 : Fin 4)) (by decide) (by decide) hq
      (fun i j hij ↦ by simpa [chainMinWidth_def] using hW_chain j i hij)
      hend1 hend2 l
  refine ⟨?_, hcol⟩
  change 0 < (W.transFunctionalHessianColBlock Ω l).rank
  rw [hcol, hΩ_rk]
  fin_cases l <;> (rw [funcColTargetRank_def, minFuncDim_def]; decide)

/-- **One-hidden-layer ReLU network joint satisfiability witness** ($d = 2, M = 3, K = 2, N = 4$):
there exist explicit weight matrices `W₁ : Matrix (Fin 3) (Fin 2) ℝ`,
`W₂ : Matrix (Fin 2) (Fin 3) ℝ`, and dataset `X : Matrix (Fin 2) (Fin 4) ℝ` with genuine ReLU
on/off gating across samples such that `W₁.rank = 2`, `W₂.rank = 2`, every hidden unit has
non-zero incoming and outgoing weights, `X.rank = 2`, every hidden unit is active with gated
dataset rank $2$, every unit Jacobian has exact rank $2 + 2 - 1 = 3$, and the empirical nonlinear
outer-product Hessian satisfies strict degeneracy $\mathrm{rank}(H_o) \le 9 < 12 = p$. -/
theorem exists_joint_relu_twoLayer_hessian_witness :
    ∃ (W₁ : Matrix (Fin 3) (Fin 2) ℝ) (W₂ : Matrix (Fin 2) (Fin 3) ℝ)
      (X : Matrix (Fin 2) (Fin 4) ℝ),
      W₁.rank = 2 ∧
      W₂.rank = 2 ∧
      (∀ i : Fin 3, W₁ i ≠ 0 ∧ (fun c : Fin 2 ↦ W₂ c i) ≠ 0) ∧
      X.rank = 2 ∧
      (∀ i : Fin 3, sampleActDerivDiag W₁ reluDeriv X i ≠ 0 ∧
        (X * sampleActDerivDiag W₁ reluDeriv X i).rank = 2) ∧
      (∀ i : Fin 3, (unitDatasetJacobianTranspose W₁ W₂ reluDeriv X i).rank = 3) ∧
      (empiricalNonlinearOuterHessian W₁ W₂ relu reluDeriv X).rank ≤ 9 ∧
      9 < totalParams 2 ![2, 3, 2] ∧
      totalParams 2 ![2, 3, 2] = 12 := by
  let W₁ : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 1, 1]
  let W₂ : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, 1; 0, 1, 1]
  let X : Matrix (Fin 2) (Fin 4) ℝ := !![2, 1, -1, 2; 1, 1, 2, -1]
  let R : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]
  let B : Matrix (Fin 4) (Fin 2) ℝ := !![1, -1; -1, 2; 0, 0; 0, 0]
  have hW₂R : W₂ * R = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext c j; fin_cases c <;> fin_cases j <;> simp [W₂, R, Matrix.mul_apply, Fin.sum_univ_three]
  have hRtW₁ : Rᵀ * W₁ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext c j; fin_cases c <;> fin_cases j <;> simp [W₁, R, Matrix.mul_apply, Fin.sum_univ_three]
  have hrkW₁ : W₁.rank = 2 := by
    refine le_antisymm (W₁.rank_le_card_width.trans (by simp)) ?_
    have h := Matrix.rank_mul_le_right Rᵀ W₁
    rwa [hRtW₁, Matrix.rank_one, Fintype.card_fin] at h
  have hrkW₂ : W₂.rank = 2 := by
    refine le_antisymm (W₂.rank_le_card_height.trans (by simp)) ?_
    have h := Matrix.rank_mul_le_left W₂ R
    rwa [hW₂R, Matrix.rank_one, Fintype.card_fin] at h
  have hnz : ∀ i : Fin 3, W₁ i ≠ 0 ∧ (fun c : Fin 2 ↦ W₂ c i) ≠ 0 := by
    intro i; fin_cases i
    · exact ⟨fun h ↦ by simpa [W₁] using congr_fun h 0,
        fun h ↦ by simpa [W₂] using congr_fun h 0⟩
    · exact ⟨fun h ↦ by simpa [W₁] using congr_fun h 1,
        fun h ↦ by simpa [W₂] using congr_fun h 1⟩
    · exact ⟨fun h ↦ by simpa [W₁] using congr_fun h 0,
        fun h ↦ by simpa [W₂] using congr_fun h 0⟩
  have hXB : X * B = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [X, B, Matrix.mul_apply, Fin.sum_univ_four]
    all_goals norm_num
  have hrkX : X.rank = 2 := by
    refine le_antisymm (X.rank_le_card_height.trans (by simp)) ?_
    have h := Matrix.rank_mul_le_left X B
    rwa [hXB, Matrix.rank_one, Fintype.card_fin] at h
  have hdiag0 : ∀ i : Fin 3, sampleActDerivDiag W₁ reluDeriv X i 0 0 = 1 := by
    intro i
    fin_cases i <;>
      (rw [sampleActDerivDiag_def, Matrix.diagonal_apply_eq, reluDeriv_def]
       simp [W₁, X, dotProduct, Fin.sum_univ_two])
    norm_num
  have hDB : ∀ i : Fin 3, sampleActDerivDiag W₁ reluDeriv X i * B = B := fun i ↦ by
    rw [← Matrix.ext_iff]
    intro s b
    refine (congr_fun (congr_fun (congrArg (· * B)
      (sampleActDerivDiag_def W₁ reluDeriv X i)) s) b).trans
        ((Matrix.diagonal_mul _ B s b).trans ?_)
    fin_cases i <;> fin_cases s <;> fin_cases b <;>
      (dsimp only; rw [reluDeriv_def]; simp [W₁, X, B, dotProduct, Fin.sum_univ_two])
    all_goals norm_num
  have hgated : ∀ i : Fin 3, sampleActDerivDiag W₁ reluDeriv X i ≠ 0 ∧
      (X * sampleActDerivDiag W₁ reluDeriv X i).rank = 2 := by
    intro i
    refine ⟨fun h ↦ by simpa [hdiag0 i] using congr_fun (congr_fun h 0) 0, ?_⟩
    refine le_antisymm ((X * _).rank_le_card_height.trans (by simp)) ?_
    have h := Matrix.rank_mul_le_left (X * sampleActDerivDiag W₁ reluDeriv X i) B
    rwa [Matrix.mul_assoc, hDB i, hXB, Matrix.rank_one, Fintype.card_fin] at h
  have hunit : ∀ i : Fin 3, (unitDatasetJacobianTranspose W₁ W₂ reluDeriv X i).rank = 3 :=
    fun i ↦ rank_unitDatasetJacobianTranspose_of_ne_zero (hgated i).2 (hnz i).1 (hnz i).2
  have houter : (empiricalNonlinearOuterHessian W₁ W₂ relu reluDeriv X).rank ≤ 9 := by
    have h := rank_empiricalNonlinearOuterHessian_le (by decide) W₁ W₂
      isHomogeneousActivation_relu X Finset.univ (fun i hi ↦ absurd (Finset.mem_univ i) hi)
    simpa [hrkX] using h
  have htot : totalParams 2 ![2, 3, 2] = 12 := by
    simp [totalParams_def, Fin.sum_univ_two]
  exact ⟨W₁, W₂, X, hrkW₁, hrkW₂, hnz, hrkX, hgated, hunit, houter, by omega, htot⟩

end Papers.arxiv_2106_16225
