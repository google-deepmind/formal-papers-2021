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

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2106_16225.NeuralTangentKernel
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Softmax Cross-Entropy Rank Reduction and Zero-Mean Empirical Bias Expectation

This module formalizes the softmax and multiclass cross-entropy loss rank reduction
($K \mapsto K - 1$) from Appendix S9.1.2 (`supplementary.tex:1613-1618`) and the zero-mean
empirical expectation bridge for affine deep linear networks from Section 7.2 / Appendix S7.1
(`main.tex:538-557`, `supplementary.tex:1335-1352`) of S. P. Singh, G. Bachmann, and T. Hofmann,
*Analytic Insights into Structure and Rank of Neural Network Hessian Maps* (`arXiv:2106.16225v2`)
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_16225.softmax`, `Papers.arxiv_2106_16225.crossEntropyLoss`,
  `Papers.arxiv_2106_16225.crossEntropyLogitHessian`,
  `Papers.arxiv_2106_16225.hasFDerivAt_crossEntropyLoss`,
  `Papers.arxiv_2106_16225.hasFDerivAt_softmax`,
  `Papers.arxiv_2106_16225.posSemidef_crossEntropyLogitHessian`,
  `Papers.arxiv_2106_16225.rank_crossEntropyLogitHessian`.
- `Papers.arxiv_2106_16225.DeepLinearNet.linearCrossEntropyOuterHessian`,
  `Papers.arxiv_2106_16225.DeepLinearNet.rank_linearCrossEntropyOuterHessian_le`,
  `Papers.arxiv_2106_16225.DeepLinearNet.hasFDerivAt_eval_ofParamVec`,
  `Papers.arxiv_2106_16225.DeepLinearNet.hasFDerivAt_linearCrossEntropySampleGrad`,
  `Papers.arxiv_2106_16225.DeepLinearNet.hasFDerivAt_linearCrossEntropyEmpiricalGrad`.
- `Papers.arxiv_2106_16225.AffineDeepLinearNet.empiricalOuterHessian_eq_of_sum_eq_zero`,
  `Papers.arxiv_2106_16225.exists_joint_crossEntropy_outerHessian_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2106_16225

open Matrix MeasureTheory
open scoped Kronecker Matrix.Norms.Elementwise

/-! ### 1. Softmax and cross-entropy logit Hessian rank K - 1 -/

/-- Standard softmax probability vector $\mathrm{softmax}_k(z) = e^{z_k} / \sum_{l=1}^K e^{z_l}$. -/
noncomputable def softmax {K : ℕ} (z : Fin K → ℝ) (k : Fin K) : ℝ :=
  Real.exp (z k) / ∑ l : Fin K, Real.exp (z l)

/-- Definitional expansion of `softmax`. -/
theorem softmax_def {K : ℕ} (z : Fin K → ℝ) (k : Fin K) :
    softmax z k = Real.exp (z k) / ∑ l : Fin K, Real.exp (z l) := rfl

/-- Every coordinate of `softmax z` is strictly positive. -/
theorem softmax_pos {K : ℕ} (z : Fin K → ℝ) (k : Fin K) : 0 < softmax z k := by
  rw [softmax_def]
  exact div_pos (Real.exp_pos (z k))
    (Finset.sum_pos (fun l _ ↦ Real.exp_pos (z l)) ⟨k, Finset.mem_univ k⟩)

/-- For $0 < K$, the coordinates of `softmax z` sum to $1$. -/
theorem sum_softmax_eq_one {K : ℕ} (hK : 0 < K) (z : Fin K → ℝ) :
    ∑ k : Fin K, softmax z k = 1 := by
  have hden : ∑ k : Fin K, Real.exp (z k) ≠ 0 :=
    (Finset.sum_pos (fun k _ ↦ Real.exp_pos (z k)) ⟨⟨0, hK⟩, Finset.mem_univ _⟩).ne'
  simp_rw [softmax_def]
  rw [← Finset.sum_div]
  exact div_self hden

/-- Multiclass cross-entropy loss
$\ell_{\mathrm{ce}}(z, y) = -\sum_{k=1}^K y_k \log \mathrm{softmax}_k(z)$. -/
noncomputable def crossEntropyLoss {K : ℕ} (z y : Fin K → ℝ) : ℝ :=
  - ∑ k : Fin K, y k * Real.log (softmax z k)

/-- Definitional expansion of `crossEntropyLoss`. -/
theorem crossEntropyLoss_def {K : ℕ} (z y : Fin K → ℝ) :
    crossEntropyLoss z y = - ∑ k : Fin K, y k * Real.log (softmax z k) := rfl

/-- Logit-space Hessian $\mathrm{diag}(p) - p p^\top$ of multiclass cross-entropy loss at
$p = \mathrm{softmax}(z)$. -/
def crossEntropyLogitHessian {K : ℕ} (p : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.diagonal p - Matrix.vecMulVec p p

/-- Definitional expansion of `crossEntropyLogitHessian`. -/
theorem crossEntropyLogitHessian_def {K : ℕ} (p : Fin K → ℝ) :
    crossEntropyLogitHessian p = Matrix.diagonal p - Matrix.vecMulVec p p := rfl

@[simp, grind =] theorem crossEntropyLogitHessian_apply {K : ℕ} (p : Fin K → ℝ) (i j : Fin K) :
    crossEntropyLogitHessian p i j = (if i = j then p i else 0) - p i * p j := by
  simp [crossEntropyLogitHessian_def, Matrix.diagonal_apply, Matrix.vecMulVec_apply]

private noncomputable def coordProj (K : ℕ) (k : Fin K) : (Fin K → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k

private lemma hasFDerivAt_exp_coordProj {K : ℕ} (z : Fin K → ℝ) (k : Fin K) :
    HasFDerivAt (fun w : Fin K → ℝ ↦ Real.exp (w k)) (Real.exp (z k) • coordProj K k) z := by
  refine ((Real.hasDerivAt_exp (z k)).hasFDerivAt.comp z (coordProj K k).hasFDerivAt).congr_fderiv
    ?_
  ext dz; simp [coordProj, mul_comm]

/-- First-order Fréchet derivative $\nabla_z \ell_{\mathrm{ce}}(z, y) = \mathrm{softmax}(z) - y$
whenever $\sum_{k=1}^K y_k = 1$. -/
theorem hasFDerivAt_crossEntropyLoss {K : ℕ} (hK : 0 < K) (z y : Fin K → ℝ)
    (hy : ∑ k : Fin K, y k = 1) :
    HasFDerivAt (fun w : Fin K → ℝ ↦ crossEntropyLoss w y)
      (∑ k : Fin K, (softmax z k - y k) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k) z := by
  let S : (Fin K → ℝ) → ℝ := fun w ↦ ∑ l : Fin K, Real.exp (w l)
  have hS_pos : ∀ w : Fin K → ℝ, 0 < S w := fun w ↦
    Finset.sum_pos (fun l _ ↦ Real.exp_pos (w l)) ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  have hlog : HasFDerivAt (fun w : Fin K → ℝ ↦ Real.log (S w))
      (∑ k : Fin K, softmax z k • coordProj K k) z := by
    refine ((HasFDerivAt.fun_sum fun k _ ↦ hasFDerivAt_exp_coordProj z k).log
      (hS_pos z).ne').congr_fderiv ?_
    ext dz
    simp only [smul_apply, sum_apply, coordProj, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Finset.mul_sum, softmax_def]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hlin : HasFDerivAt (fun w : Fin K → ℝ ↦ ∑ k : Fin K, y k * w k)
      (∑ k : Fin K, y k • coordProj K k) z :=
    HasFDerivAt.fun_sum fun k _ ↦ (coordProj K k).hasFDerivAt.const_mul (y k)
  rw [show (fun w : Fin K → ℝ ↦ crossEntropyLoss w y) =
      fun w ↦ Real.log (S w) - ∑ k : Fin K, y k * w k from by
    ext w
    have hlog_eq : ∀ k : Fin K, Real.log (softmax w k) = w k - Real.log (S w) := fun k ↦ by
      rw [softmax_def, Real.log_div (Real.exp_ne_zero _) (hS_pos w).ne', Real.log_exp]
    simp_rw [crossEntropyLoss_def, hlog_eq, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hy, one_mul, neg_sub]]
  refine (hlog.sub hlin).congr_fderiv ?_
  ext dz
  simp only [sub_apply, sum_apply, smul_apply, coordProj, ContinuousLinearMap.proj_apply,
    smul_eq_mul, ← Finset.sum_sub_distrib, sub_mul]

/-- Second-order Fréchet derivative / Jacobian of `softmax`:
$\nabla_z \mathrm{softmax}(z) =
  \mathrm{diag}(\mathrm{softmax}(z)) - \mathrm{softmax}(z)\mathrm{softmax}(z)^\top$. -/
theorem hasFDerivAt_softmax {K : ℕ} (z : Fin K → ℝ) :
    HasFDerivAt softmax
      (crossEntropyLogitHessian (softmax z)).mulVecLin.toContinuousLinearMap z := by
  let S : (Fin K → ℝ) → ℝ := fun w ↦ ∑ l : Fin K, Real.exp (w l)
  have hS_deriv : HasFDerivAt S (∑ l : Fin K, Real.exp (z l) • coordProj K l) z :=
    HasFDerivAt.fun_sum fun l _ ↦ hasFDerivAt_exp_coordProj z l
  let D : Fin K → (Fin K → ℝ) →L[ℝ] ℝ := fun k ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k).comp
      (crossEntropyLogitHessian (softmax z)).mulVecLin.toContinuousLinearMap
  have hcoord : ∀ k : Fin K, HasFDerivAt (fun w : Fin K → ℝ ↦ softmax w k) (D k) z := fun k ↦ by
    have hS_pos : 0 < S z := Finset.sum_pos (fun l _ ↦ Real.exp_pos (z l)) ⟨k, Finset.mem_univ k⟩
    have hinv : HasFDerivAt (fun w : Fin K → ℝ ↦ (S w)⁻¹) _ z :=
      (hasDerivAt_inv hS_pos.ne').hasFDerivAt.comp z hS_deriv
    refine (((hasFDerivAt_exp_coordProj z k).mul hinv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by
        rw [softmax_def, div_eq_mul_inv]; rfl)).congr_fderiv ?_
    ext dz
    simp only [D, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      crossEntropyLogitHessian_apply, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ContinuousLinearMap.toSpanSingleton_apply,
      add_apply, smul_apply, sum_apply, coordProj, smul_eq_mul, softmax_def, S]
    have hsum : (∑ x : Fin K, Real.exp (z k) / (∑ l : Fin K, Real.exp (z l)) *
        (Real.exp (z x) / (∑ l : Fin K, Real.exp (z l))) * dz x) =
        Real.exp (z k) * (∑ x : Fin K, Real.exp (z x) * dz x) /
          (∑ l : Fin K, Real.exp (z l)) ^ 2 := by
      rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsum]; field_simp [hS_pos.ne']; ring
  exact (hasFDerivAt_pi.mpr hcoord).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)

private def contrastProj (K' : ℕ) : Matrix (Fin K') (Fin (K' + 1)) ℝ :=
  Matrix.of fun c k ↦ if k = c.succ then 1 else if k = 0 then -1 else 0

private def contrastEmbed (K' : ℕ) : Matrix (Fin (K' + 1)) (Fin K') ℝ :=
  Matrix.of fun k c ↦ if k = c.succ then 1 else 0

private lemma contrastProj_mul_contrastEmbed (K' : ℕ) :
    contrastProj K' * contrastEmbed K' = (1 : Matrix (Fin K') (Fin K') ℝ) := by
  ext c₁ c₂
  rw [Matrix.mul_apply, Finset.sum_eq_single c₂.succ]
  · simp [contrastProj, contrastEmbed, Matrix.one_apply, Fin.succ_inj, eq_comm]
  · intro k _ hk; simp [contrastEmbed, hk]
  · intro hk; exact absurd (Finset.mem_univ c₂.succ) hk

private lemma contrastEmbed_mul_contrastProj_mulVec (K' : ℕ) (v : Fin (K' + 1) → ℝ) :
    (contrastEmbed K' * contrastProj K') *ᵥ v = v - v 0 • (fun _ ↦ 1) := by
  ext k
  rw [← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, contrastEmbed, contrastProj, Matrix.of_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, mul_one]
  induction k using Fin.cases with
  | zero => simp [Fin.succ_ne_zero, eq_comm]
  | succ c =>
    rw [Finset.sum_eq_single c]
    · simp only [↓reduceIte, one_mul]; rw [Fin.sum_univ_succ]; simp only [Fin.succ_ne_zero,
      ↓reduceIte]
      rw [Finset.sum_eq_single c]
      · simp [(Fin.succ_ne_zero c).symm]; ring
      · intro c' _ hc'; simp [Fin.succ_inj, hc']
      · intro hc; exact absurd (Finset.mem_univ c) hc
    · intro c' _ hc'; simp [Fin.succ_inj, hc'.symm]
    · intro hc; exact absurd (Finset.mem_univ c) hc

private lemma crossEntropyLogitHessian_mulVec_ones {K : ℕ} {p : Fin K → ℝ}
    (hp : ∑ k : Fin K, p k = 1) : crossEntropyLogitHessian p *ᵥ (fun _ ↦ 1) = 0 := by
  ext i; simp [Matrix.mulVec, dotProduct, crossEntropyLogitHessian_apply, ← Finset.mul_sum, hp]

private lemma isSymm_crossEntropyLogitHessian {K : ℕ} (p : Fin K → ℝ) :
    (crossEntropyLogitHessian p).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, crossEntropyLogitHessian_apply, mul_comm (p j) (p i)]
  rcases eq_or_ne i j with rfl | hij <;> simp [*, eq_comm]

private lemma crossEntropyLogitHessian_quadForm {K : ℕ} {p : Fin K → ℝ}
    (hp : ∑ k : Fin K, p k = 1) (v : Fin K → ℝ) :
    v ⬝ᵥ (crossEntropyLogitHessian p *ᵥ v) =
      ∑ k : Fin K, p k * (v k - ∑ j : Fin K, p j * v j) ^ 2 := by
  set μ := ∑ j : Fin K, p j * v j
  have hμ : (∑ i : Fin K, p i * v i) = μ := rfl
  have hmul : ∀ k : Fin K, (crossEntropyLogitHessian p *ᵥ v) k = p k * v k - p k * μ := fun k ↦ by
    simp only [Matrix.mulVec, dotProduct, crossEntropyLogitHessian_apply, sub_mul, ite_mul,
      zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    congr 1; simp_rw [mul_assoc, ← Finset.mul_sum, hμ]
  have h1 : v ⬝ᵥ (crossEntropyLogitHessian p *ᵥ v) = (∑ k : Fin K, p k * v k ^ 2) - μ ^ 2 := by
    simp only [dotProduct, hmul, mul_sub, Finset.sum_sub_distrib]; congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by ring
    · simp_rw [show ∀ k : Fin K, v k * (p k * μ) = (p k * v k) * μ from fun k ↦ by ring,
        ← Finset.sum_mul, hμ, sq]
  have h2 : (∑ k : Fin K, p k * (v k - μ) ^ 2) = (∑ k : Fin K, p k * v k ^ 2) - μ ^ 2 := by
    have hexp : ∀ k : Fin K, p k * (v k - μ) ^ 2 =
        p k * v k ^ 2 - 2 * μ * (p k * v k) + μ ^ 2 * p k := fun k ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp, mul_one]
    ring
  exact h1.trans h2.symm

/-- For any probability vector `p : Fin K → ℝ` ($\sum_k p_k = 1$) with nonnegative entries,
`crossEntropyLogitHessian p` is positive semidefinite. -/
theorem posSemidef_crossEntropyLogitHessian {K : ℕ} {p : Fin K → ℝ}
    (hp_nonneg : ∀ k : Fin K, 0 ≤ p k) (hp_sum : ∑ k : Fin K, p k = 1) :
    (crossEntropyLogitHessian p).PosSemidef := by
  have hH : (crossEntropyLogitHessian p).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact isSymm_crossEntropyLogitHessian p
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦ ?_
  rw [star_trivial, crossEntropyLogitHessian_quadForm hp_sum]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hp_nonneg k) (sq_nonneg _)

private lemma crossEntropyLogitHessian_eq_conj_contrastProj {K' : ℕ} {p : Fin (K' + 1) → ℝ}
    (hp_sum : ∑ k : Fin (K' + 1), p k = 1) :
    crossEntropyLogitHessian p =
      (contrastProj K')ᵀ * ((contrastEmbed K')ᵀ * crossEntropyLogitHessian p * contrastEmbed K') *
        contrastProj K' := by
  let P := contrastEmbed K' * contrastProj K'
  have hP_mulVec : ∀ v : Fin (K' + 1) → ℝ,
      crossEntropyLogitHessian p *ᵥ (P *ᵥ v) = crossEntropyLogitHessian p *ᵥ v := fun v ↦ by
    rw [contrastEmbed_mul_contrastProj_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul,
      crossEntropyLogitHessian_mulVec_ones hp_sum, smul_zero, sub_zero]
  have hcol : ∀ j : Fin (K' + 1), (P *ᵥ Pi.single j 1) = fun k ↦ P k j := fun j ↦ by
    ext k; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hHP : crossEntropyLogitHessian p * P = crossEntropyLogitHessian p := by
    ext i j
    have h := congr_fun (hP_mulVec (Pi.single j 1)) i
    rw [hcol j] at h; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using h
  have hPH : Pᵀ * crossEntropyLogitHessian p = crossEntropyLogitHessian p := by
    calc Pᵀ * crossEntropyLogitHessian p
        = Pᵀ * (crossEntropyLogitHessian p)ᵀ := by rw [(isSymm_crossEntropyLogitHessian p).eq]
      _ = (crossEntropyLogitHessian p * P)ᵀ := (Matrix.transpose_mul _ _).symm
      _ = (crossEntropyLogitHessian p)ᵀ := by rw [hHP]
      _ = crossEntropyLogitHessian p := (isSymm_crossEntropyLogitHessian p).eq
  calc crossEntropyLogitHessian p = Pᵀ * (crossEntropyLogitHessian p * P) := by rw [hHP, hPH]
    _ = (contrastProj K')ᵀ * ((contrastEmbed K')ᵀ * crossEntropyLogitHessian p * contrastEmbed K') *
          contrastProj K' := by simp [P, Matrix.transpose_mul, Matrix.mul_assoc]

private lemma posDef_reducedCrossEntropyLogitHessian {K' : ℕ} {p : Fin (K' + 1) → ℝ}
    (hp_pos : ∀ k : Fin (K' + 1), 0 < p k) (hp_sum : ∑ k : Fin (K' + 1), p k = 1) :
    ((contrastEmbed K')ᵀ * crossEntropyLogitHessian p * contrastEmbed K').PosDef := by
  let M_p := (contrastEmbed K')ᵀ * crossEntropyLogitHessian p * contrastEmbed K'
  have hH : M_p.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    dsimp [M_p]; rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (isSymm_crossEntropyLogitHessian p).eq, Matrix.mul_assoc]
  refine PosDef.of_dotProduct_mulVec_pos hH fun w hw ↦ ?_
  let v : Fin (K' + 1) → ℝ := contrastEmbed K' *ᵥ w
  have hv0 : v 0 = 0 := by
    simp [v, contrastEmbed, Matrix.mulVec, dotProduct, (Fin.succ_ne_zero _).symm]
  have hquad : star w ⬝ᵥ (M_p *ᵥ w) = v ⬝ᵥ (crossEntropyLogitHessian p *ᵥ v) := by
    rw [star_trivial]; simp only [M_p, v, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
      Matrix.vecMul_transpose]
  rw [hquad, crossEntropyLogitHessian_quadForm hp_sum v]
  set μ := ∑ j : Fin (K' + 1), p j * v j
  have hv_ne : ∃ k : Fin (K' + 1), v k - μ ≠ 0 := by
    by_contra! h
    have hμ0 : μ = 0 := by have h0 := h 0; rwa [hv0, zero_sub, neg_eq_zero] at h0
    apply hw; ext c
    have hc := h c.succ
    have hvc : v c.succ = w c := by
      simp only [v, contrastEmbed, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.succ_inj,
        ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single c]
      · simp
      · intro c' _ hc'; simp [hc'.symm]
      · intro hc'; exact absurd (Finset.mem_univ c) hc'
    change w c = 0; linarith
  obtain ⟨k₀, hk₀⟩ := hv_ne
  exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (hp_pos k).le (sq_nonneg _))
    ⟨k₀, Finset.mem_univ k₀, mul_pos (hp_pos k₀) (sq_pos_of_ne_zero hk₀)⟩

/-- **Exact rank $K - 1$ of the cross-entropy logit Hessian** for $1 \le K$ whenever $p > 0$ and
$\sum_{k=1}^K p_k = 1$ (`supplementary.tex:1617`). -/
theorem rank_crossEntropyLogitHessian {K : ℕ} (hK : 1 ≤ K) {p : Fin K → ℝ}
    (hp_pos : ∀ k : Fin K, 0 < p k) (hp_sum : ∑ k : Fin K, p k = 1) :
    (crossEntropyLogitHessian p).rank = K - 1 := by
  rcases K with _ | K'; · omega
  rw [crossEntropyLogitHessian_eq_conj_contrastProj hp_sum]
  have hpos := posDef_reducedCrossEntropyLogitHessian hp_pos hp_sum
  have hrk_proj : ((contrastProj K')ᵀ).rank = K' := by
    rw [Matrix.rank_transpose]
    refine le_antisymm ((contrastProj K').rank_le_height.trans (by simp)) ?_
    have h := Matrix.rank_mul_le_left (contrastProj K') (contrastEmbed K')
    rwa [contrastProj_mul_contrastEmbed, Matrix.rank_one, Fintype.card_fin] at h
  have hmul := rank_mul_posDef_mul_transpose (contrastProj K')ᵀ hpos
  rw [Matrix.transpose_transpose] at hmul
  simpa using hmul.trans hrk_proj

/-! ### 2. Cross-entropy outer-product Hessian rank reduction (K ↦ K - 1) -/

namespace DeepLinearNet

/-- Empirical outer-product Hessian of a deep linear network under multiclass cross-entropy loss:
$H_o^{\mathrm{ce}}(W, x) = \frac{1}{N} \sum_{i=1}^N J(x_i)^\top (\mathrm{diag}(p_i) - p_i p_i^\top)
J(x_i)$
with $p_i = \mathrm{softmax}(W x_i)$. -/
noncomputable def linearCrossEntropyOuterHessian {L N : ℕ} {M : Fin (L + 1) → ℕ}
    (W : DeepLinearNet L M) (x : Fin N → Fin (M 0) → ℝ) :
    Matrix (ParamIdx L M) (ParamIdx L M) ℝ :=
  (1 / (N : ℝ)) • ∑ i : Fin N,
    (W.fullJacobian (x i))ᵀ * crossEntropyLogitHessian (softmax (W.eval (x i))) *
      W.fullJacobian (x i)

/-- Definitional expansion of `DeepLinearNet.linearCrossEntropyOuterHessian`. -/
theorem linearCrossEntropyOuterHessian_def {L N : ℕ} {M : Fin (L + 1) → ℕ}
    (W : DeepLinearNet L M) (x : Fin N → Fin (M 0) → ℝ) :
    W.linearCrossEntropyOuterHessian x =
      (1 / (N : ℝ)) • ∑ i : Fin N,
        (W.fullJacobian (x i))ᵀ * crossEntropyLogitHessian (softmax (W.eval (x i))) *
          W.fullJacobian (x i) := rfl

/-- `W.linearCrossEntropyOuterHessian x` is positive semidefinite. -/
theorem posSemidef_linearCrossEntropyOuterHessian {L N : ℕ} {M : Fin (L + 1) → ℕ}
    (W : DeepLinearNet L M) (x : Fin N → Fin (M 0) → ℝ) :
    (W.linearCrossEntropyOuterHessian x).PosSemidef := by
  rw [linearCrossEntropyOuterHessian_def]
  refine Matrix.PosSemidef.smul (Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_) (by positivity)
  rcases Nat.eq_zero_or_pos (M (Fin.last L)) with hK0 | hKpos
  · rw [show crossEntropyLogitHessian (softmax (W.eval (x i))) = 0 from by
      ext a _; exact Fin.elim0 (hK0 ▸ a), Matrix.mul_zero, Matrix.zero_mul]
    exact Matrix.PosSemidef.zero
  · have hpos := posSemidef_crossEntropyLogitHessian (fun k ↦ (softmax_pos _ k).le)
      (sum_softmax_eq_one hKpos (W.eval (x i)))
    simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      hpos.mul_mul_conjTranspose_same (W.fullJacobian (x i))ᵀ

/-- **Cross-entropy outer-product Hessian rank reduction ($K \mapsto K - 1$,
`supplementary.tex:1617`)**: for any $1 \le L$ and $1 \le K = M_L$,
$$\mathrm{rank}(H_o^{\mathrm{ce}}(W, x)) \le q_{\mathrm{ce}} (r + (K - 1) - q_{\mathrm{ce}}),$$
where $r = \mathrm{rank}(X)$ and $q_{\mathrm{ce}} = \min(r, M_1, \dots, M_{L-1}, K - 1)$. -/
theorem rank_linearCrossEntropyOuterHessian_le {L N : ℕ} (hL : 1 ≤ L) {M : Fin (L + 1) → ℕ}
    (hK : 1 ≤ M (Fin.last L)) (W : DeepLinearNet L M) (x : Fin N → Fin (M 0) → ℝ) :
    let r := (Matrix.of x).rank
    let M_ce : Fin (L + 1) → ℕ := Fin.snoc (Fin.init M) (M (Fin.last L) - 1)
    let q_ce := minLayerDim L (preprocessWidths L M_ce r)
    (W.linearCrossEntropyOuterHessian x).rank ≤
      q_ce * (r + (M (Fin.last L) - 1) - q_ce) := by
  rcases L with _ | L'; · omega
  obtain ⟨K', hK'⟩ : ∃ K', M (Fin.last (L' + 1)) = K' + 1 :=
    ⟨M (Fin.last (L' + 1)) - 1, (Nat.sub_add_cancel hK).symm⟩
  dsimp only; rw [show M (Fin.last (L' + 1)) - 1 = K' by omega]
  let P : Matrix (Fin K') (Fin (M (Fin.last (L' + 1)))) ℝ :=
    Matrix.of fun c k ↦ contrastProj K' c (Fin.cast hK' k)
  obtain ⟨C, Xr, hCX, _, _⟩ := exists_fullColRank_factorization (Matrix.of x)ᵀ
  let r := (Matrix.of x)ᵀ.rank
  rw [(Matrix.rank_transpose (Matrix.of x)).symm]
  have hX_eq : Matrix.of x = Xrᵀ * Cᵀ := by
    rw [← Matrix.transpose_mul, ← hCX, Matrix.transpose_transpose]
  have hx_row : ∀ i : Fin N, x i = C *ᵥ fun k : Fin r ↦ Xr k i := fun i ↦ by
    ext j; have hji := congr_fun (congr_fun hX_eq i) j
    rw [Matrix.of_apply, Matrix.mul_apply] at hji; rw [Matrix.mulVec, dotProduct, hji]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Matrix.transpose_apply, Matrix.transpose_apply, mul_comm]
  let Q : Fin N → Matrix (Fin K') (Fin K' × Fin r) ℝ := fun i ↦
    ((1 : Matrix (Fin K') (Fin K') ℝ) ⊗ₖ
      Matrix.replicateRow (Fin 1) (fun k : Fin r ↦ Xr k i)).submatrix (fun c ↦ (c, 0)) id
  let A_mat : Matrix (ParamIdx (L' + 1) M) (Fin K' × Fin r) ℝ := W.outerFactorMatrix * (Pᵀ ⊗ₖ C)
  have hPJ : ∀ i : Fin N, P * W.fullJacobian (x i) = Q i * A_matᵀ := fun i ↦ by
    ext c ⟨l, ik, jk⟩
    have hA_entry : ∀ (c' : Fin K') (k : Fin r),
        (W.outerFactorMatrix * (Pᵀ ⊗ₖ C)) ⟨l, (ik, jk)⟩ (c', k) =
          ∑ c₀ : Fin (M (Fin.last (L' + 1))), ∑ m : Fin (M 0),
            W.outerFactorMatrix ⟨l, (ik, jk)⟩ (c₀, m) * (P c' c₀ * C m k) := fun c' k ↦ by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c₀ _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      refine congrArg (W.outerFactorMatrix ⟨l, (ik, jk)⟩ (c₀, m) * ·) ?_
      have hk_eq : ∀ k' : Fin (Matrix.of x)ᵀ.rank,
          (Pᵀ ⊗ₖ C) (c₀, m) (c', k') = P c' c₀ * C m k' := fun k' ↦ by
        rw [Matrix.kroneckerMap_apply, Matrix.transpose_apply]
      exact hk_eq k
    change (∑ c₀ : Fin (M (Fin.last (L' + 1))), P c c₀ * W.layerJacobian l (x i) c₀ (ik, jk)) =
      ∑ ck : Fin K' × Fin r, Q i c ck * (W.outerFactorMatrix * (Pᵀ ⊗ₖ C)) ⟨l, (ik, jk)⟩ ck
    rw [Fintype.sum_prod_type]
    simp only [Q, Matrix.submatrix_apply, id_eq, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.replicateRow_apply, W.layerJacobian_apply, hx_row i, Matrix.mulVec_mulVec]
    rw [Finset.sum_eq_single c]
    · simp only [↓reduceIte, one_mul, hA_entry, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c₀ _ ↦ ?_
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by
        simp only [W.outerFactorMatrix_apply, W.outerFactorBlock_def, Matrix.kroneckerMap_apply,
          ← W.transpose_suffixChain, Matrix.transpose_apply]
        ring
    · intro c' _ hc'; simp [hc'.symm]
    · intro hc; exact absurd (Finset.mem_univ c) hc
  have hterm : ∀ i : Fin N,
      (W.fullJacobian (x i))ᵀ * crossEntropyLogitHessian (softmax (W.eval (x i))) *
        W.fullJacobian (x i) = (P * W.fullJacobian (x i))ᵀ *
          ((contrastEmbed K')ᵀ *
            crossEntropyLogitHessian (fun c ↦ softmax (W.eval (x i)) (Fin.cast hK'.symm c)) *
            contrastEmbed K') * (P * W.fullJacobian (x i)) := fun i ↦ by
    have hsum1 : ∑ c : Fin (K' + 1), softmax (W.eval (x i)) (Fin.cast hK'.symm c) = 1 := by
      have h := sum_softmax_eq_one (by omega : 0 < M (Fin.last (L' + 1))) (W.eval (x i))
      rwa [← (Fin.castOrderIso hK'.symm).toEquiv.sum_comp] at h
    rw [show crossEntropyLogitHessian (softmax (W.eval (x i))) = Pᵀ * ((contrastEmbed K')ᵀ *
          crossEntropyLogitHessian (fun c ↦ softmax (W.eval (x i)) (Fin.cast hK'.symm c)) *
          contrastEmbed K') * P from by
      ext b a
      rw [show crossEntropyLogitHessian (softmax (W.eval (x i))) b a =
          crossEntropyLogitHessian (fun c ↦ softmax (W.eval (x i)) (Fin.cast hK'.symm c))
            (Fin.cast hK' b) (Fin.cast hK' a) by simp [crossEntropyLogitHessian_apply, Fin.ext_iff]]
      nth_rw 1 [crossEntropyLogitHessian_eq_conj_contrastProj hsum1]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, P, Matrix.of_apply]]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have hrk_le : (W.linearCrossEntropyOuterHessian x).rank ≤ A_mat.rank := by
    let M_ce : Fin N → Matrix (Fin K') (Fin K') ℝ := fun i ↦ (contrastEmbed K')ᵀ *
      crossEntropyLogitHessian (fun c ↦ softmax (W.eval (x i)) (Fin.cast hK'.symm c)) *
      contrastEmbed K'
    let B : Matrix (Fin K' × Fin r) (Fin K' × Fin r) ℝ := (1 / (N : ℝ)) • ∑ i : Fin N,
      (Q i)ᵀ * M_ce i * Q i
    rw [show W.linearCrossEntropyOuterHessian x = A_mat * B * A_matᵀ from by
      rw [linearCrossEntropyOuterHessian_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum,
        Matrix.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [hterm i, hPJ i, Matrix.transpose_mul, Matrix.transpose_transpose]
        simp only [A_mat, Q, M_ce, Matrix.mul_assoc]]
    exact (Matrix.rank_mul_le_left (A_mat * B) A_matᵀ).trans (Matrix.rank_mul_le_left A_mat B)
  refine hrk_le.trans ?_
  let M_ce : Fin (L' + 2) → ℕ := Fin.snoc (Fin.init M) K'
  let W_ce : Fin (L' + 2) → ℕ := preprocessWidths (L' + 1) M_ce r
  let q_ce := minLayerDim (L' + 1) W_ce
  have hq_r : q_ce ≤ r := (minLayerDim_le 0).trans_eq (preprocessWidths_zero (L' + 1) M_ce r)
  have hq_K : q_ce ≤ K' := by
    refine (minLayerDim_le (Fin.last (L' + 1))).trans_eq ?_
    dsimp only [W_ce, M_ce]; rw [preprocessWidths_last, Fin.snoc_last]
  by_cases hq_eq : q_ce = r ∨ q_ce = K'
  · have hprod : q_ce * (r + K' - q_ce) = K' * r := by
      rcases hq_eq with hq | hq <;> rw [hq]
      · rw [Nat.add_sub_cancel_left, mul_comm]
      · rw [Nat.add_sub_cancel, mul_comm]
    rw [hprod]; exact A_mat.rank_le_card_width.trans_eq (by simp)
  · have hq_lt_r : q_ce < r := lt_of_le_of_ne hq_r (fun h ↦ hq_eq (Or.inl h))
    have hq_lt_K : q_ce < K' := lt_of_le_of_ne hq_K (fun h ↦ hq_eq (Or.inr h))
    obtain ⟨m, hm⟩ := exists_eq_minLayerDim (L' + 1) W_ce
    have hm_ne0 : m.1 ≠ 0 := fun h0 ↦ by
      have hm0 : m = 0 := Fin.ext h0
      rw [hm0, show W_ce 0 = r from preprocessWidths_zero (L' + 1) M_ce r] at hm; omega
    have hm_ne_last : m.1 ≠ L' + 1 := fun hlast ↦ by
      have hm_last : m = Fin.last (L' + 1) := Fin.ext hlast
      have hLeq : W_ce (Fin.last (L' + 1)) = K' := by
        dsimp only [W_ce, M_ce]; rw [preprocessWidths_last, Fin.snoc_last]
      rw [hm_last, hLeq] at hm; omega
    have hm_lt : m.1 < L' + 1 := lt_of_le_of_ne (Fin.is_le m) hm_ne_last
    have hMm : M m = q_ce := by
      let l₁ : Fin (L' + 1) := ⟨m.1, hm_lt⟩
      have hm_cast : m = l₁.castSucc := Fin.ext rfl
      let k₀ : Fin (L' + 1) := ⟨m.1 - 1, by omega⟩
      have hm_succ : m = k₀.succ := Fin.ext (by simp [k₀]; omega)
      have hW_eq : W_ce m = M m := by
        rw [hm_succ]; dsimp only [W_ce]; rw [preprocessWidths_succ]; dsimp only [M_ce]
        rw [← hm_succ, hm_cast, Fin.snoc_castSucc, Fin.init_def]
      exact hW_eq.symm.trans hm
    let C_m : Matrix (Fin (M m)) (Fin r) ℝ := W.weightChainFwd m 0 (Fin.zero_le m) * C
    let D_m : Matrix (Fin (M m)) (Fin K') ℝ :=
      W.weightChainBwd m (Fin.last (L' + 1)) (Fin.le_last m) * Pᵀ
    let Z : Matrix ((Fin K' × Fin (M m)) ⊕ (Fin (M m) × Fin r)) (Fin K' × Fin r) ℝ :=
      Matrix.fromRows ((1 : Matrix (Fin K') (Fin K') ℝ) ⊗ₖ C_m)
        (D_m ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ))
    have hker : LinearMap.ker Z.mulVecLin ≤ LinearMap.ker A_mat.mulVecLin := by
      intro v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.fromRows_mulVec] at hv
      have hv1 : ((1 : Matrix (Fin K') (Fin K') ℝ) ⊗ₖ C_m) *ᵥ v = 0 :=
        funext fun ij ↦ congr_fun hv (Sum.inl ij)
      have hv2 : (D_m ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ)) *ᵥ v = 0 :=
        funext fun ij ↦ congr_fun hv (Sum.inr ij)
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext ⟨l, ij⟩
      change ((W.outerFactorBlock l * (Pᵀ ⊗ₖ C)) *ᵥ v) ij = 0
      rw [W.outerFactorBlock_def, ← Matrix.mul_kronecker_mul]
      rcases le_or_gt l.succ m with hlm | hml
      · have hD : W.suffixChainBwd l * Pᵀ = W.weightChainBwd l.succ m hlm * D_m := by
          rw [DeepLinearNet.suffixChainBwd_def, ← Matrix.mul_assoc,
            W.weightChainBwd_mul hlm (Fin.le_last m)]
        rw [hD, show (W.weightChainBwd l.succ m hlm * D_m) ⊗ₖ (W.prefixChain l * C) =
            (W.weightChainBwd l.succ m hlm ⊗ₖ (W.prefixChain l * C)) *
              (D_m ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ)) by
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one], ← Matrix.mulVec_mulVec, hv2,
          Matrix.mulVec_zero, Pi.zero_apply]
      · have hml' : m ≤ l.castSucc := Nat.le_of_lt_succ hml
        have hC : W.prefixChain l * C = W.weightChainFwd l.castSucc m hml' * C_m := by
          rw [DeepLinearNet.prefixChain_def, ← Matrix.mul_assoc,
            W.weightChainFwd_mul (Fin.zero_le m) hml']
        rw [hC, show (W.suffixChainBwd l * Pᵀ) ⊗ₖ (W.weightChainFwd l.castSucc m hml' * C_m) =
            ((W.suffixChainBwd l * Pᵀ) ⊗ₖ W.weightChainFwd l.castSucc m hml') *
              ((1 : Matrix (Fin K') (Fin K') ℝ) ⊗ₖ C_m) by
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one], ← Matrix.mulVec_mulVec, hv1,
          Matrix.mulVec_zero, Pi.zero_apply]
    have h1 := A_mat.mulVecLin.finrank_range_add_finrank_ker
    have h2 := Z.mulVecLin.finrank_range_add_finrank_ker
    have hmono := Submodule.finrank_mono hker
    rw [← Matrix.rank] at h1 h2
    have hrk_Z : Z.rank = K' * C_m.rank + r * D_m.rank - C_m.rank * D_m.rank := by
      simpa [Z] using rank_fromRows_one_kronecker_kronecker_one C_m D_m
    have hCm_le : C_m.rank ≤ q_ce := C_m.rank_le_card_height.trans_eq (by simp [hMm])
    have hDm_le : D_m.rank ≤ q_ce := D_m.rank_le_card_height.trans_eq (by simp [hMm])
    have hca : C_m.rank * D_m.rank ≤ K' * C_m.rank + r * D_m.rank :=
      le_add_of_le_right (Nat.mul_le_mul_right _ (hCm_le.trans hq_r))
    have hbound : K' * C_m.rank + r * D_m.rank - C_m.rank * D_m.rank ≤ q_ce * (r + K' - q_ce) := by
      zify [hca, show q_ce ≤ r + K' by omega]; nlinarith
    exact (by omega : A_mat.rank ≤ Z.rank).trans (hrk_Z.symm ▸ hbound)

/-- Empirical cross-entropy residual-input covariance matrix
$\Omega_{\mathrm{ce}}(W, x, y) = \frac{1}{N} \sum_{i=1}^N (\mathrm{softmax}(W x_i) - y_i) x_i^\top
\in \mathbb{R}^{K \times d}$. -/
noncomputable def linearCrossEntropyResidualCov {L N : ℕ} {M : Fin (L + 1) → ℕ}
    (W : DeepLinearNet L M) (x : Fin N → Fin (M 0) → ℝ)
    (y : Fin N → Fin (M (Fin.last L)) → ℝ) :
    Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ :=
  (1 / (N : ℝ)) • ∑ i : Fin N,
    Matrix.vecMulVec (fun k ↦ softmax (W.eval (x i)) k - y i k) (x i)

/-- Definitional expansion of `DeepLinearNet.linearCrossEntropyResidualCov`. -/
theorem linearCrossEntropyResidualCov_def {L N : ℕ} {M : Fin (L + 1) → ℕ}
    (W : DeepLinearNet L M) (x : Fin N → Fin (M 0) → ℝ)
    (y : Fin N → Fin (M (Fin.last L)) → ℝ) :
    W.linearCrossEntropyResidualCov x y =
      (1 / (N : ℝ)) • ∑ i : Fin N,
        Matrix.vecMulVec (fun k ↦ softmax (W.eval (x i)) k - y i k) (x i) := rfl

/-- **Cross-entropy residual covariance rank reduction ($K \mapsto K - 1$,
`supplementary.tex:1617`)**: whenever $\sum_{k=1}^K y_{i,k} = 1$ for every sample $i$,
$\mathbf{1}_K^\top \Omega_{\mathrm{ce}} = 0$ and hence
$$\mathrm{rank}(\Omega_{\mathrm{ce}}(W, x, y)) \le \min(\mathrm{rank}(X), K - 1).$$ -/
theorem rank_linearCrossEntropyResidualCov_le {L N : ℕ} {M : Fin (L + 1) → ℕ}
    (hK : 1 ≤ M (Fin.last L)) (W : DeepLinearNet L M) (x : Fin N → Fin (M 0) → ℝ)
    (y : Fin N → Fin (M (Fin.last L)) → ℝ)
    (hy : ∀ i : Fin N, ∑ k : Fin (M (Fin.last L)), y i k = 1) :
    (W.linearCrossEntropyResidualCov x y).rank ≤
      min (Matrix.of x).rank (M (Fin.last L) - 1) := by
  refine le_min ?_ ?_
  · obtain ⟨C, Xr, hCX, _, _⟩ := exists_fullColRank_factorization (Matrix.of x)ᵀ
    let r := (Matrix.of x)ᵀ.rank
    rw [(Matrix.rank_transpose (Matrix.of x)).symm]
    have hX_eq : Matrix.of x = Xrᵀ * Cᵀ := by
      rw [← Matrix.transpose_mul, ← hCX, Matrix.transpose_transpose]
    have hx_row : ∀ i : Fin N, x i = C *ᵥ fun k : Fin r ↦ Xr k i := fun i ↦ by
      ext j
      have hji := congr_fun (congr_fun hX_eq i) j
      rw [Matrix.of_apply, Matrix.mul_apply] at hji
      rw [Matrix.mulVec, dotProduct, hji]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.transpose_apply, Matrix.transpose_apply,
        mul_comm]
    let Ω_r : Matrix (Fin (M (Fin.last L))) (Fin r) ℝ :=
      (1 / (N : ℝ)) • ∑ i : Fin N,
        Matrix.vecMulVec (fun k ↦ softmax (W.eval (x i)) k - y i k) (fun m : Fin r ↦ Xr m i)
    have hfac : W.linearCrossEntropyResidualCov x y = Ω_r * Cᵀ := by
      ext k j
      simp only [linearCrossEntropyResidualCov_def, Ω_r, Matrix.smul_apply, smul_eq_mul,
        Matrix.sum_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hxj : x i j = ∑ m : Fin r, Xr m i * C j m := by
        have h := congr_fun (hx_row i) j
        simp only [Matrix.mulVec, dotProduct] at h
        rw [h]
        exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
      rw [hxj, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hfac]; exact (Matrix.rank_mul_le_right Ω_r Cᵀ).trans
      (Cᵀ.rank_le_card_height.trans_eq (Fintype.card_fin _))
  · obtain ⟨K', hK'⟩ : ∃ K', M (Fin.last L) = K' + 1 :=
      ⟨M (Fin.last L) - 1, (Nat.sub_add_cancel hK).symm⟩
    have hK_sub : M (Fin.last L) - 1 = K' := by omega
    rw [hK_sub]
    let E : Matrix (Fin (M (Fin.last L))) (Fin K') ℝ := Matrix.of fun k c ↦
      if Fin.cast hK' k = 0 then -1 else if Fin.cast hK' k = c.succ then 1 else 0
    let R : Matrix (Fin K') (Fin (M 0)) ℝ :=
      Matrix.of fun c j ↦ W.linearCrossEntropyResidualCov x y (Fin.cast hK'.symm c.succ) j
    have hcol_sum : ∀ j : Fin (M 0),
        ∑ k : Fin (M (Fin.last L)), W.linearCrossEntropyResidualCov x y k j = 0 := fun j ↦ by
      simp only [linearCrossEntropyResidualCov_def, Matrix.smul_apply, smul_eq_mul,
        Matrix.sum_apply, Matrix.vecMulVec_apply, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have h0 : (∑ i : Fin N, ∑ k : Fin (M (Fin.last L)),
          (softmax (W.eval (x i)) k - y i k) * x i j) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [← Finset.sum_mul, Finset.sum_sub_distrib,
            sum_softmax_eq_one hK (W.eval (x i)), hy i, sub_self, zero_mul]
      rw [h0, mul_zero]
    have hfac : W.linearCrossEntropyResidualCov x y = E * R := by
      ext k j
      rw [Matrix.mul_apply]; simp only [E, R, Matrix.of_apply]
      induction hk : Fin.cast hK' k using Fin.cases with
      | zero =>
        have hk' : k = Fin.cast hK'.symm 0 := by ext; simpa using congrArg Fin.val hk
        simp only [↓reduceIte, neg_mul, Finset.sum_neg_distrib]
        have hsum0 := hcol_sum j
        rw [← (Fin.castOrderIso hK'.symm).toEquiv.sum_comp, Fin.sum_univ_succ] at hsum0
        simp_rw [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply] at hsum0
        rw [← hk'] at hsum0; simp only [one_mul] at *; linarith
      | succ c₀ =>
        have hk' : k = Fin.cast hK'.symm c₀.succ := by ext; simpa using congrArg Fin.val hk
        simp only [Fin.succ_ne_zero, ↓reduceIte, Fin.succ_inj]
        rw [Finset.sum_eq_single c₀]
        · simp [hk']
        · intro c _ hc; simp [hc.symm]
        · intro hc; exact absurd (Finset.mem_univ c₀) hc
    rw [hfac]; exact (Matrix.rank_mul_le_right E R).trans R.rank_le_height

private lemma funcRankBound_mono {L H q₁ q₂ s₁ s₂ : ℕ} (hL : 2 ≤ L)
    (hq : q₁ ≤ q₂) (hs : s₁ ≤ s₂) (hq₁s₁ : q₁ ≤ s₁) (hH : (L - 1) * q₂ ≤ H) :
    2 * q₁ * H + 2 * q₁ * s₁ - L * q₁ ^ 2 ≤ 2 * q₂ * H + 2 * q₂ * s₂ - L * q₂ ^ 2 := by
  have h1 : L * q₁ ^ 2 ≤ 2 * q₁ * H := calc
    L * q₁ ^ 2 ≤ 2 * (L - 1) * q₁ ^ 2 := Nat.mul_le_mul_right _ (by omega)
    _ = 2 * q₁ * ((L - 1) * q₁) := by ring
    _ ≤ 2 * q₁ * H := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left (L - 1) hq).trans hH)
  have h2 : L * q₂ ^ 2 ≤ 2 * q₂ * H := calc
    L * q₂ ^ 2 ≤ 2 * (L - 1) * q₂ ^ 2 := Nat.mul_le_mul_right _ (by omega)
    _ = 2 * q₂ * ((L - 1) * q₂) := by ring
    _ ≤ 2 * q₂ * H := Nat.mul_le_mul_left _ hH
  zify [h1.trans (Nat.le_add_right _ _), h2.trans (Nat.le_add_right _ _)]
  have hs_le : (2 : ℤ) * (q₂ : ℤ) * (s₁ : ℤ) ≤ 2 * (q₂ : ℤ) * (s₂ : ℤ) := by nlinarith
  have hfactor : (2 : ℤ) * (q₂ : ℤ) * (H : ℤ) + 2 * (q₂ : ℤ) * (s₁ : ℤ) - (L : ℤ) * (q₂ : ℤ) ^ 2 -
      (2 * (q₁ : ℤ) * (H : ℤ) + 2 * (q₁ : ℤ) * (s₁ : ℤ) - (L : ℤ) * (q₁ : ℤ) ^ 2) =
      ((q₂ : ℤ) - (q₁ : ℤ)) * (2 * (H : ℤ) +
        2 * (s₁ : ℤ) - (L : ℤ) * (q₂ : ℤ) - (L : ℤ) * (q₁ : ℤ)) := by ring
  have hnonneg : (0 : ℤ) ≤
    2 * (H : ℤ) + 2 * (s₁ : ℤ) - (L : ℤ) * (q₂ : ℤ) - (L : ℤ) * (q₁ : ℤ) := by
    have hH_z : ((L : ℤ) - 1) * (q₂ : ℤ) ≤ (H : ℤ) := by
      have hcast := Int.ofNat_le.mpr hH
      rwa [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at hcast
    rcases le_or_gt q₂ s₁ with hqs | hsq
    · have hLq : (L : ℤ) * (q₁ : ℤ) ≤ (L : ℤ) * (q₂ : ℤ) := by nlinarith
      linarith
    · have hLs : (L : ℤ) * (q₁ : ℤ) ≤ (L : ℤ) * (s₁ : ℤ) := by nlinarith
      have hL2 : (0 : ℤ) ≤ ((L : ℤ) - 2) * ((q₂ : ℤ) - (s₁ : ℤ)) := by nlinarith
      linarith
  have hprod : (0 : ℤ) ≤ ((q₂ : ℤ) - (q₁ : ℤ)) *
      (2 * (H : ℤ) + 2 * (s₁ : ℤ) - (L : ℤ) * (q₂ : ℤ) - (L : ℤ) * (q₁ : ℤ)) :=
    mul_nonneg (by omega) hnonneg
  linarith

/-- Empirical total loss Hessian $H_{\mathcal{L}}^{\mathrm{ce}}(W, x, y) =
H_o^{\mathrm{ce}}(W, x) + H_f(W, \Omega_{\mathrm{ce}}(W, x, y))$ of a deep linear network
under multiclass cross-entropy loss. -/
noncomputable def linearCrossEntropyLossHessian {L N : ℕ} {M : Fin (L + 1) → ℕ}
    (W : DeepLinearNet L M) (x : Fin N → Fin (M 0) → ℝ)
    (y : Fin N → Fin (M (Fin.last L)) → ℝ) :
    Matrix (ParamIdx L M) (ParamIdx L M) ℝ :=
  W.linearCrossEntropyOuterHessian x + W.functionalHessian (W.linearCrossEntropyResidualCov x y)

/-- Definitional expansion of `DeepLinearNet.linearCrossEntropyLossHessian`. -/
theorem linearCrossEntropyLossHessian_def {L N : ℕ} {M : Fin (L + 1) → ℕ}
    (W : DeepLinearNet L M) (x : Fin N → Fin (M 0) → ℝ)
    (y : Fin N → Fin (M (Fin.last L)) → ℝ) :
    W.linearCrossEntropyLossHessian x y =
      W.linearCrossEntropyOuterHessian x +
        W.functionalHessian (W.linearCrossEntropyResidualCov x y) := rfl

/-- **Cross-entropy total loss Hessian rank reduction ($K \mapsto K - 1$,
`supplementary.tex:1617`)**: for any $2 \le L$, $1 \le K = M_L$, and probability labels
$\sum_{k=1}^K y_{i,k} = 1$,
$$\mathrm{rank}(H_{\mathcal{L}}^{\mathrm{ce}}(W, x, y)) \le
  q_{\mathrm{ce}} (r + (K - 1) - q_{\mathrm{ce}}) +
  (2 q_{\mathrm{ce}} M + 2 q_{\mathrm{ce}} s_{\mathrm{ce}} - L q_{\mathrm{ce}}^2),$$
where $r = \mathrm{rank}(X)$, $s_{\mathrm{ce}} = \min(r, K - 1)$, and
$q_{\mathrm{ce}} = \min(r, M_1, \dots, M_{L-1}, K - 1)$. -/
theorem rank_linearCrossEntropyLossHessian_le {L N : ℕ} (hL : 2 ≤ L) {M : Fin (L + 1) → ℕ}
    (hK : 1 ≤ M (Fin.last L)) (W : DeepLinearNet L M) (x : Fin N → Fin (M 0) → ℝ)
    (y : Fin N → Fin (M (Fin.last L)) → ℝ)
    (hy : ∀ i : Fin N, ∑ k : Fin (M (Fin.last L)), y i k = 1) :
    let r := (Matrix.of x).rank
    let M_ce : Fin (L + 1) → ℕ := Fin.snoc (Fin.init M) (M (Fin.last L) - 1)
    let q_ce := minLayerDim L (preprocessWidths L M_ce r)
    let s_ce := min r (M (Fin.last L) - 1)
    (W.linearCrossEntropyLossHessian x y).rank ≤
        (W.linearCrossEntropyOuterHessian x).rank +
          (W.functionalHessian (W.linearCrossEntropyResidualCov x y)).rank ∧
      (W.linearCrossEntropyLossHessian x y).rank ≤
        q_ce * (r + (M (Fin.last L) - 1) - q_ce) +
          (2 * q_ce * totalHiddenNeurons L M + 2 * q_ce * s_ce - L * q_ce ^ 2) := by
  dsimp only
  have hadd : (W.linearCrossEntropyLossHessian x y).rank ≤
      (W.linearCrossEntropyOuterHessian x).rank +
        (W.functionalHessian (W.linearCrossEntropyResidualCov x y)).rank := by
    rw [linearCrossEntropyLossHessian_def]; exact Matrix.rank_add_le _ _
  refine ⟨hadd, hadd.trans (Nat.add_le_add
    (W.rank_linearCrossEntropyOuterHessian_le (by omega) hK x) ?_)⟩
  rcases L with _ | L'; · omega
  let r := (Matrix.of x).rank
  let M_ce : Fin (L' + 2) → ℕ := Fin.snoc (Fin.init M) (M (Fin.last (L' + 1)) - 1)
  let q_ce := minLayerDim (L' + 1) (preprocessWidths (L' + 1) M_ce r)
  let s₁ := (W.linearCrossEntropyResidualCov x y).rank
  have hs_le : s₁ ≤ min r (M (Fin.last (L' + 1)) - 1) :=
    W.rank_linearCrossEntropyResidualCov_le hK x y hy
  have hM_ce_cast : ∀ j : Fin (L' + 1), M_ce j.castSucc = M j.castSucc := fun j ↦ by
    dsimp only [M_ce]; rw [Fin.snoc_castSucc, Fin.init_def]
  have hq₁_le : minFuncDim (L' + 1) M s₁ ≤ q_ce := by
    rw [le_minLayerDim_iff]
    intro i
    induction i using Fin.lastCases with
    | last =>
      rw [preprocessWidths_last]; dsimp only [M_ce]; rw [Fin.snoc_last]
      exact (minFuncDim_le_s (L' + 1) M s₁).trans (hs_le.trans (min_le_right _ _))
    | cast j =>
      induction j using Fin.cases with
      | zero =>
        rw [Fin.castSucc_zero, preprocessWidths_zero]
        exact (minFuncDim_le_s (L' + 1) M s₁).trans (hs_le.trans (min_le_left _ _))
      | succ l =>
        have hcast : l.succ.castSucc = (⟨l.1, by omega⟩ : Fin (L' + 1)).succ := Fin.ext rfl
        rw [hcast, preprocessWidths_succ, ← hcast, hM_ce_cast]; exact minFuncDim_le_layer _
  have hH : ((L' + 1) - 1) * q_ce ≤ totalHiddenNeurons (L' + 1) M := by
    rw [totalHiddenNeurons_def]
    calc ((L' + 1) - 1) * q_ce = ∑ _ : Fin ((L' + 1) - 1), q_ce := by simp
      _ ≤ ∑ l : Fin ((L' + 1) - 1), M ⟨l.1 + 1, by omega⟩ := Finset.sum_le_sum fun l _ ↦ by
          let l' : Fin (L' + 1) := ⟨l.1, by omega⟩
          have hcast : (⟨l.1 + 1, by omega⟩ : Fin (L' + 1)).castSucc = l'.succ := Fin.ext rfl
          have hle := minLayerDim_le (M := preprocessWidths (L' + 1) M_ce r) l'.succ
          rw [preprocessWidths_succ, ← hcast, hM_ce_cast] at hle; exact hle
  exact (W.rank_functionalHessian_le hL (W.linearCrossEntropyResidualCov x y)).trans
    (funcRankBound_mono hL hq₁_le hs_le (minFuncDim_le_s (L' + 1) M s₁) hH)

/-- **Unconditional overall loss Hessian rank upper bound** (`main.tex:336`) in terms of
$q = \min_i M_i$ and $s = \mathrm{rank}(\Omega)$: for any $2 \le L$,
$$\mathrm{rank}(H_{\mathcal{L}}) \le 2 q M - L q^2 + 2 q s + q (M_0 + M_L - q),$$
holding unconditionally without assuming $q \le s$ since $(L - 2)(q - s) \ge 0$ whenever $s < q$. -/
theorem rank_lossHessian_le_of_minLayerDim {L : ℕ} (hL : 2 ≤ L) {M : Fin (L + 1) → ℕ}
    (W : DeepLinearNet L M) (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ)
    (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) :
    let q := minLayerDim L M
    (W.lossHessian Sxx Ω).rank ≤
      2 * q * totalHiddenNeurons L M - L * q ^ 2 + 2 * q * Ω.rank +
        q * (M 0 + M (Fin.last L) - q) := by
  intro q
  have hbd := (W.rank_lossHessian_le hL Sxx Ω).2
  have hqo : Finset.univ.inf' Finset.univ_nonempty M = q := rfl
  rw [hqo] at hbd
  have hqf_le : minFuncDim L M Ω.rank ≤ q := by rw [minFuncDim_def, hqo]; exact min_le_left _ _
  have hH : (L - 1) * q ≤ totalHiddenNeurons L M := by
    rw [totalHiddenNeurons_def]
    calc (L - 1) * q = ∑ _ : Fin (L - 1), q := by simp
      _ ≤ ∑ l : Fin (L - 1), M ⟨l.1 + 1, by omega⟩ := Finset.sum_le_sum fun _ _ ↦ minLayerDim_le _
  have hfunc := funcRankBound_mono hL hqf_le le_rfl (minFuncDim_le_s L M Ω.rank) hH
  have hsq : L * q ^ 2 ≤ 2 * q * totalHiddenNeurons L M := by
    calc L * q ^ 2 ≤ 2 * (L - 1) * q ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * q * ((L - 1) * q) := by ring
      _ ≤ 2 * q * totalHiddenNeurons L M := Nat.mul_le_mul_left _ hH
  omega

/-- Flattened row-wise parameter vector of `W : DeepLinearNet L M`. -/
def toParamVec {L : ℕ} {M : Fin (L + 1) → ℕ} (W : DeepLinearNet L M) : ParamIdx L M → ℝ :=
  paramVecRow W.weights

/-- Reconstruction of a `DeepLinearNet L M` from `θ : ParamIdx L M → ℝ`. -/
def ofParamVec {L : ℕ} {M : Fin (L + 1) → ℕ} (θ : ParamIdx L M → ℝ) : DeepLinearNet L M where
  weights l := Matrix.of fun i j ↦ θ ⟨l, (i, j)⟩

@[simp, grind =] theorem ofParamVec_toParamVec {L : ℕ} {M : Fin (L + 1) → ℕ}
    (W : DeepLinearNet L M) : ofParamVec W.toParamVec = W := by
  ext l i j; rfl

@[simp, grind =] theorem paramVecRow_ofParamVec_weights {L : ℕ} {M : Fin (L + 1) → ℕ}
    (θ : ParamIdx L M → ℝ) : paramVecRow (ofParamVec θ).weights = θ := by
  ext ⟨l, i, j⟩; rfl

/-- Sample cross-entropy loss gradient $\nabla_\theta \ell_{\mathrm{ce}}(W x, y) =
J(x)^\top (\mathrm{softmax}(W x) - y)$ with respect to `ParamIdx L M`. -/
noncomputable def linearCrossEntropySampleGrad {L : ℕ} {M : Fin (L + 1) → ℕ}
    (W : DeepLinearNet L M) (x : Fin (M 0) → ℝ) (y : Fin (M (Fin.last L)) → ℝ) :
    ParamIdx L M → ℝ :=
  (W.fullJacobian x)ᵀ *ᵥ (fun k ↦ softmax (W.eval x) k - y k)

/-- Definitional expansion of `DeepLinearNet.linearCrossEntropySampleGrad`. -/
theorem linearCrossEntropySampleGrad_def {L : ℕ} {M : Fin (L + 1) → ℕ}
    (W : DeepLinearNet L M) (x : Fin (M 0) → ℝ) (y : Fin (M (Fin.last L)) → ℝ) :
    W.linearCrossEntropySampleGrad x y =
      (W.fullJacobian x)ᵀ *ᵥ (fun k ↦ softmax (W.eval x) k - y k) := rfl

/-- Empirical cross-entropy loss gradient $\nabla_\theta \mathcal{L}_{\mathrm{ce}}(W, x, y) =
\frac{1}{N} \sum_{i=1}^N J(x_i)^\top (\mathrm{softmax}(W x_i) - y_i)$. -/
noncomputable def linearCrossEntropyEmpiricalGrad {L N : ℕ} {M : Fin (L + 1) → ℕ}
    (W : DeepLinearNet L M) (x : Fin N → Fin (M 0) → ℝ)
    (y : Fin N → Fin (M (Fin.last L)) → ℝ) : ParamIdx L M → ℝ :=
  (1 / (N : ℝ)) • ∑ i : Fin N, W.linearCrossEntropySampleGrad (x i) (y i)

/-- Definitional expansion of `DeepLinearNet.linearCrossEntropyEmpiricalGrad`. -/
theorem linearCrossEntropyEmpiricalGrad_def {L N : ℕ} {M : Fin (L + 1) → ℕ}
    (W : DeepLinearNet L M) (x : Fin N → Fin (M 0) → ℝ)
    (y : Fin N → Fin (M (Fin.last L)) → ℝ) :
    W.linearCrossEntropyEmpiricalGrad x y =
      (1 / (N : ℝ)) • ∑ i : Fin N, W.linearCrossEntropySampleGrad (x i) (y i) := rfl

private def weightChainDeriv {L : ℕ} {M : Fin (L + 1) → ℕ} (W : DeepLinearNet L M)
    (j i : Fin (L + 1)) (dθ : ParamIdx L M → ℝ) : Matrix (Fin (M j)) (Fin (M i)) ℝ :=
  ∑ l : Fin L, if h : i ≤ l.castSucc ∧ l.succ ≤ j then
    W.weightChainFwd j l.succ h.2 * (ofParamVec dθ).weights l * W.weightChainFwd l.castSucc i h.1
  else 0

private noncomputable def weightChainDerivEntryCLM {L : ℕ} {M : Fin (L + 1) → ℕ}
    (W : DeepLinearNet L M) (j i : Fin (L + 1)) (a : Fin (M j)) (b : Fin (M i)) :
    (ParamIdx L M → ℝ) →L[ℝ] ℝ :=
  ({ toFun := fun dθ ↦ weightChainDeriv W j i dθ a b
     map_add' := fun u v ↦ by
       simp only [weightChainDeriv, Matrix.sum_apply, ← Finset.sum_add_distrib]
       refine Finset.sum_congr rfl fun l _ ↦ ?_
       by_cases h : i ≤ l.castSucc ∧ l.succ ≤ j
       · split_ifs
         have hadd : (ofParamVec (u + v)).weights l =
             (ofParamVec u).weights l + (ofParamVec v).weights l := rfl
         rw [hadd, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
       · split_ifs; simp
     map_smul' := fun c u ↦ by
       simp only [weightChainDeriv, Matrix.sum_apply, RingHom.id_apply, Finset.smul_sum]
       refine Finset.sum_congr rfl fun l _ ↦ ?_
       by_cases h : i ≤ l.castSucc ∧ l.succ ≤ j
       · split_ifs
         have hsmul : (ofParamVec (c • u)).weights l = c • (ofParamVec u).weights l := rfl
         rw [hsmul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
       · split_ifs; simp } : (ParamIdx L M → ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap

private lemma weightChainDeriv_ite_pos {L : ℕ} {M : Fin (L + 1) → ℕ} (W : DeepLinearNet L M)
    {j i : Fin (L + 1)} {l : Fin L} (dθ : ParamIdx L M → ℝ) (h : i ≤ l.castSucc ∧ l.succ ≤ j) :
    (if h' : i ≤ l.castSucc ∧ l.succ ≤ j then
      W.weightChainFwd j l.succ h'.2 * (ofParamVec dθ).weights l *
        W.weightChainFwd l.castSucc i h'.1 else 0) =
      W.weightChainFwd j l.succ h.2 * (ofParamVec dθ).weights l *
        W.weightChainFwd l.castSucc i h.1 := by split_ifs; rfl

private lemma weightChainDeriv_ite_neg {L : ℕ} {M : Fin (L + 1) → ℕ} (W : DeepLinearNet L M)
    {j i : Fin (L + 1)} {l : Fin L} (dθ : ParamIdx L M → ℝ)
    (hn : ¬ (i ≤ l.castSucc ∧ l.succ ≤ j)) :
    (if h' : i ≤ l.castSucc ∧ l.succ ≤ j then
      W.weightChainFwd j l.succ h'.2 * (ofParamVec dθ).weights l *
        W.weightChainFwd l.castSucc i h'.1 else 0) = 0 := by split_ifs; rfl

private lemma hasFDerivAt_weightChainFwd_entry {L : ℕ} {M : Fin (L + 1) → ℕ}
    (W : DeepLinearNet L M) : ∀ (b : ℕ) (hb : b < L + 1) (i : Fin (L + 1))
    (hij : i ≤ ⟨b, hb⟩) (a : Fin (M ⟨b, hb⟩)) (c : Fin (M i)),
    HasFDerivAt (fun θ : ParamIdx L M → ℝ ↦ (ofParamVec θ).weightChainFwd ⟨b, hb⟩ i hij a c)
      (weightChainDerivEntryCLM W ⟨b, hb⟩ i a c) W.toParamVec
  | b, hb, i, hij, a, c => by
    rcases eq_or_lt_of_le hij with hi | hilt
    · subst hi
      have hfun : (fun θ : ParamIdx L M → ℝ ↦
          (ofParamVec θ).weightChainFwd ⟨b, hb⟩ ⟨b, hb⟩ hij a c) =
          fun _ ↦ (1 : Matrix (Fin (M ⟨b, hb⟩)) (Fin (M ⟨b, hb⟩)) ℝ) a c :=
        funext fun θ ↦ congr_fun (congr_fun ((ofParamVec θ).weightChainFwd_self ⟨b, hb⟩ hij) a) c
      have hz : weightChainDerivEntryCLM W ⟨b, hb⟩ ⟨b, hb⟩ a c = 0 := by
        ext dθ
        simp only [weightChainDerivEntryCLM, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk, weightChainDeriv, zero_apply, Matrix.sum_apply]
        exact Finset.sum_eq_zero fun l _ ↦ by
          rw [weightChainDeriv_ite_neg W dθ fun h ↦ not_le_of_gt l.castSucc_lt_succ (h.2.trans h.1),
            Matrix.zero_apply]
      rw [hfun, hz]; exact hasFDerivAt_const _ _
    · cases b with
      | zero => exact absurd hilt (not_lt_of_ge (Fin.zero_le _))
      | succ b =>
        let k : Fin L := ⟨b, Nat.lt_of_succ_lt_succ hb⟩
        have hik : i ≤ k.castSucc := Nat.le_of_lt_succ hilt
        have hk_eq : k.succ = ⟨b + 1, hb⟩ := Fin.ext rfl
        have hfun : (fun θ : ParamIdx L M → ℝ ↦
            (ofParamVec θ).weightChainFwd ⟨b + 1, hb⟩ i hij a c) =
            fun θ ↦ ∑ s : Fin (M k.castSucc),
              θ ⟨k, (a, s)⟩ * (ofParamVec θ).weightChainFwd k.castSucc i hik s c := by
          ext θ
          change (ofParamVec θ).weightChainFwd k.succ i (hik.trans (Fin.castSucc_le_succ k)) a c = _
          rw [(ofParamVec θ).weightChainFwd_succ_left k hik, Matrix.mul_apply]; rfl
        rw [hfun]
        have hsum : HasFDerivAt
            (fun θ : ParamIdx L M → ℝ ↦ ∑ s : Fin (M k.castSucc),
              θ ⟨k, (a, s)⟩ * (ofParamVec θ).weightChainFwd k.castSucc i hik s c)
            (∑ s : Fin (M k.castSucc),
              (W.weights k a s • weightChainDerivEntryCLM W k.castSucc i s c +
                W.weightChainFwd k.castSucc i hik s c •
                  ContinuousLinearMap.proj (R := ℝ) (⟨k, (a, s)⟩ : ParamIdx L M)))
            W.toParamVec := by
          refine HasFDerivAt.fun_sum fun s _ ↦ ?_
          have hp := (ContinuousLinearMap.proj (R := ℝ)
            (⟨k, (a, s)⟩ : ParamIdx L M)).hasFDerivAt (x := W.toParamVec)
          have hc := hasFDerivAt_weightChainFwd_entry W b k.castSucc.2 i hik s c
          refine (hp.mul hc).congr_fderiv ?_
          ext dθ
          simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, ofParamVec_toParamVec]
          rfl
        refine hsum.congr_fderiv ?_
        ext dθ
        simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
          weightChainDerivEntryCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, weightChainDeriv, Matrix.sum_apply]
        have hk_term : (if h : i ≤ k.castSucc ∧ k.succ ≤ ⟨b + 1, hb⟩ then
            W.weightChainFwd ⟨b + 1, hb⟩ k.succ h.2 * (ofParamVec dθ).weights k *
              W.weightChainFwd k.castSucc i h.1 else 0) a c =
            ∑ s : Fin (M k.castSucc),
              W.weightChainFwd k.castSucc i hik s c * dθ ⟨k, (a, s)⟩ := by
          have hk_cond : i ≤ k.castSucc ∧ k.succ ≤ ⟨b + 1, hb⟩ := ⟨hik, hk_eq.le⟩
          rw [weightChainDeriv_ite_pos W dθ hk_cond]
          have h1 : W.weightChainFwd ⟨b + 1, hb⟩ k.succ hk_cond.2 =
              (1 : Matrix (Fin (M k.succ)) (Fin (M k.succ)) ℝ) := W.weightChainFwd_self k.succ _
          rw [show (W.weightChainFwd ⟨b + 1, hb⟩ k.succ hk_cond.2 * (ofParamVec dθ).weights k *
              W.weightChainFwd k.castSucc i hk_cond.1) a c =
              ((ofParamVec dθ).weights k * W.weightChainFwd k.castSucc i hik) a c from by
            rw [h1, Matrix.one_mul], Matrix.mul_apply]
          exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
        have hstep_l : ∀ l ∈ Finset.univ.erase k,
            (if h : i ≤ l.castSucc ∧ l.succ ≤ ⟨b + 1, hb⟩ then
              W.weightChainFwd ⟨b + 1, hb⟩ l.succ h.2 * (ofParamVec dθ).weights l *
                W.weightChainFwd l.castSucc i h.1 else 0) a c =
            ∑ s : Fin (M k.castSucc), W.weights k a s *
              (if h : i ≤ l.castSucc ∧ l.succ ≤ k.castSucc then
                W.weightChainFwd k.castSucc l.succ h.2 * (ofParamVec dθ).weights l *
                  W.weightChainFwd l.castSucc i h.1 else 0) s c := fun l hl ↦ by
          rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hl) with hlk | hkl
          · have hc1 : (i ≤ l.castSucc ∧ l.succ ≤ ⟨b + 1, hb⟩) ↔
                (i ≤ l.castSucc ∧ l.succ ≤ k.castSucc) :=
              ⟨fun h ↦ ⟨h.1, hlk⟩,
                fun h ↦ ⟨h.1, le_trans hlk (le_trans (Fin.castSucc_le_succ k) hk_eq.le)⟩⟩
            by_cases h1 : i ≤ l.castSucc ∧ l.succ ≤ k.castSucc
            · have h2 := hc1.mpr h1
              have hfac : W.weightChainFwd ⟨b + 1, hb⟩ l.succ h2.2 =
                  W.weights k * W.weightChainFwd k.castSucc l.succ h1.2 := by
                change W.weightChainFwd k.succ l.succ _ = _; exact W.weightChainFwd_succ_left k h1.2
              rw [weightChainDeriv_ite_pos W dθ h2, weightChainDeriv_ite_pos W dθ h1, hfac]
              simp_rw [Matrix.mul_assoc]
              rw [Matrix.mul_apply]
            · rw [weightChainDeriv_ite_neg W dθ (fun h ↦ h1 (hc1.mp h)),
                weightChainDeriv_ite_neg W dθ h1]
              simp
          · rw [weightChainDeriv_ite_neg W dθ fun h ↦ Nat.not_lt_of_ge h.2 (Nat.succ_lt_succ hkl),
              weightChainDeriv_ite_neg W dθ fun h ↦
                Nat.not_lt_of_ge h.2 (Nat.lt_trans k.castSucc_lt_succ (Nat.succ_lt_succ hkl))]
            simp
        conv_rhs =>
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), hk_term,
            Finset.sum_congr rfl hstep_l, Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
          weightChainDeriv_ite_neg W dθ fun h ↦ not_le_of_gt k.castSucc_lt_succ h.2,
          Matrix.zero_apply, zero_add]
        ring

private lemma weightChainDeriv_last_zero {L : ℕ} {M : Fin (L + 1) → ℕ} (W : DeepLinearNet L M)
    (dθ : ParamIdx L M → ℝ) :
    weightChainDeriv W (Fin.last L) 0 dθ = W.netForwardPerturbation (ofParamVec dθ).weights := by
  rw [weightChainDeriv, netForwardPerturbation_def]
  exact Finset.sum_congr rfl fun l _ ↦ by
    simp [Fin.zero_le l.castSucc, Fin.le_last l.succ, suffixChain_def, prefixChain_def]

private lemma weightChainDeriv_castSucc_zero {L : ℕ} {M : Fin (L + 1) → ℕ}
    (W : DeepLinearNet L M) (k : Fin L) (dθ : ParamIdx L M → ℝ) :
    weightChainDeriv W k.castSucc 0 dθ = W.upstreamPerturbation (ofParamVec dθ).weights k := by
  rw [weightChainDeriv, show W.upstreamPerturbation (ofParamVec dθ).weights k = ∑ l : Fin L,
      if h : l < k then W.weightChainFwd k.castSucc l.succ h * (ofParamVec dθ).weights l *
        W.prefixChain l else 0 from rfl]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hlk : l < k <;> simp [Fin.zero_le l.castSucc, hlk, prefixChain_def]

private lemma weightChainDeriv_last_succ {L : ℕ} {M : Fin (L + 1) → ℕ}
    (W : DeepLinearNet L M) (k : Fin L) (dθ : ParamIdx L M → ℝ) :
    weightChainDeriv W (Fin.last L) k.succ dθ =
      W.downstreamPerturbation (ofParamVec dθ).weights k := by
  rw [weightChainDeriv, show W.downstreamPerturbation (ofParamVec dθ).weights k = ∑ l : Fin L,
      if h : k < l then W.suffixChain l * (ofParamVec dθ).weights l *
        W.weightChainFwd l.castSucc k.succ h else 0 from rfl]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hkl : k < l <;> simp [Fin.le_last l.succ, hkl, suffixChain_def]

private lemma fullJacobian_entry {L : ℕ} {M : Fin (L + 1) → ℕ} (W : DeepLinearNet L M)
    (x : Fin (M 0) → ℝ) (c : Fin (M (Fin.last L))) (p : ParamIdx L M) :
    W.fullJacobian x c p = W.layerJacobian p.1 x c p.2 := rfl

private lemma paramBlock_entry {L : ℕ} {M : Fin (L + 1) → ℕ} (v : ParamIdx L M → ℝ) (k : Fin L)
    (ij : Fin (M k.succ) × Fin (M k.castSucc)) : paramBlock v k ij = v ⟨k, ij⟩ := rfl

/-- **Full-parameter Fréchet derivative of linear network evaluation**: differentiating
`θ ↦ (ofParamVec θ).eval x` at `W.toParamVec` yields `(W.fullJacobian x).mulVecLin`. -/
theorem hasFDerivAt_eval_ofParamVec {L : ℕ} {M : Fin (L + 1) → ℕ} (W : DeepLinearNet L M)
    (x : Fin (M 0) → ℝ) :
    HasFDerivAt (fun θ : ParamIdx L M → ℝ ↦ (ofParamVec θ).eval x)
      ((W.fullJacobian x).mulVecLin.toContinuousLinearMap) W.toParamVec := by
  have hcoord : ∀ c : Fin (M (Fin.last L)),
      HasFDerivAt (fun θ : ParamIdx L M → ℝ ↦ (ofParamVec θ).eval x c)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (M (Fin.last L)) ↦ ℝ) c).comp
          ((W.fullJacobian x).mulVecLin.toContinuousLinearMap)) W.toParamVec := fun c ↦ by
    change HasFDerivAt (fun θ ↦ ∑ j : Fin (M 0),
        (ofParamVec θ).weightChainFwd (Fin.last L) 0 (Fin.zero_le _) c j * x j) _ W.toParamVec
    refine (HasFDerivAt.fun_sum fun j _ ↦ (hasFDerivAt_weightChainFwd_entry W L (Nat.lt_succ_self L)
      0 (Fin.zero_le (Fin.last L)) c j).mul_const (x j)).congr_fderiv ?_
    ext dθ
    have hmul := congr_fun (W.fullJacobian_mulVec_paramVecRow (ofParamVec dθ).weights x) c
    rw [paramVecRow_ofParamVec_weights, Matrix.mulVec, dotProduct] at hmul
    have hwd : weightChainDeriv W ⟨L, Nat.lt_succ_self L⟩ 0 dθ =
        W.netForwardPerturbation (ofParamVec dθ).weights := weightChainDeriv_last_zero W dθ
    simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
      smul_eq_mul, weightChainDerivEntryCLM, LinearMap.coe_mk, AddHom.coe_mk, hwd, hmul,
      Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  exact (hasFDerivAt_pi.mpr hcoord).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)

/-- **Second-order sample Fréchet derivative verification for cross-entropy loss**:
differentiating `θ ↦ (ofParamVec θ).linearCrossEntropySampleGrad x y` at `W.toParamVec` yields the
sample Gauss–Newton outer Hessian plus the sample functional Hessian
`J(x)ᵀ H_ce(softmax(W x)) J(x) + H_f(W, (softmax(W x) - y) xᵀ)`. -/
theorem hasFDerivAt_linearCrossEntropySampleGrad {L : ℕ} {M : Fin (L + 1) → ℕ}
    (W : DeepLinearNet L M) (x : Fin (M 0) → ℝ) (y : Fin (M (Fin.last L)) → ℝ) :
    HasFDerivAt (fun θ : ParamIdx L M → ℝ ↦ (ofParamVec θ).linearCrossEntropySampleGrad x y)
      (((W.fullJacobian x)ᵀ * crossEntropyLogitHessian (softmax (W.eval x)) * W.fullJacobian x +
        W.functionalHessian (Matrix.vecMulVec (fun k ↦ softmax (W.eval x) k - y k)
          x)).mulVecLin.toContinuousLinearMap) W.toParamVec := by
  let r₀ : Fin (M (Fin.last L)) → ℝ := fun k ↦ softmax (W.eval x) k - y k
  let H_ce := crossEntropyLogitHessian (softmax (W.eval x))
  let Ω_s := Matrix.vecMulVec r₀ x
  let H_s := (W.fullJacobian x)ᵀ * H_ce * W.fullJacobian x + W.functionalHessian Ω_s
  have heval_sm : HasFDerivAt (fun θ : ParamIdx L M → ℝ ↦ softmax ((ofParamVec θ).eval x))
      (H_ce.mulVecLin.toContinuousLinearMap.comp (W.fullJacobian x).mulVecLin.toContinuousLinearMap)
      W.toParamVec := by
    have hs := hasFDerivAt_softmax ((ofParamVec W.toParamVec).eval x)
    rw [ofParamVec_toParamVec] at hs
    exact hs.comp W.toParamVec (W.hasFDerivAt_eval_ofParamVec x)
  have hcoord : ∀ p : ParamIdx L M,
      HasFDerivAt (fun θ : ParamIdx L M → ℝ ↦ (ofParamVec θ).linearCrossEntropySampleGrad x y p)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ParamIdx L M ↦ ℝ) p).comp
          H_s.mulVecLin.toContinuousLinearMap) W.toParamVec := by
    rintro ⟨k, a, b⟩
    let f₁ : (ParamIdx L M → ℝ) → ℝ := fun θ ↦ ∑ c : Fin (M (Fin.last L)),
      (ofParamVec θ).weightChainFwd (Fin.last L) k.succ (Fin.le_last _) c a *
        (softmax ((ofParamVec θ).eval x) c - y c)
    let f₂ : (ParamIdx L M → ℝ) → ℝ := fun θ ↦
      ∑ j : Fin (M 0), (ofParamVec θ).weightChainFwd k.castSucc 0 (Fin.zero_le _) b j * x j
    have hfun : (fun θ : ParamIdx L M → ℝ ↦
        (ofParamVec θ).linearCrossEntropySampleGrad x y ⟨k, (a, b)⟩) = fun θ ↦ f₁ θ * f₂ θ := by
      ext θ
      simp only [linearCrossEntropySampleGrad_def, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, fullJacobian_entry, layerJacobian_apply, suffixChain_def,
        prefixChain_def, f₁, f₂, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hf₁ : HasFDerivAt f₁ (∑ c : Fin (M (Fin.last L)), (W.suffixChain k c a •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (M (Fin.last L)) ↦ ℝ) c).comp
            (H_ce.mulVecLin.toContinuousLinearMap.comp
              (W.fullJacobian x).mulVecLin.toContinuousLinearMap)) +
          r₀ c • weightChainDerivEntryCLM W (Fin.last L) k.succ c a)) W.toParamVec := by
      refine HasFDerivAt.fun_sum fun c _ ↦ ?_
      have hc1 : HasFDerivAt (fun θ ↦ (ofParamVec θ).weightChainFwd (Fin.last L) k.succ
          (Fin.le_last _) c a) (weightChainDerivEntryCLM W (Fin.last L) k.succ c a) W.toParamVec :=
        hasFDerivAt_weightChainFwd_entry W L (Nat.lt_succ_self L) k.succ (Fin.le_last _) c a
      have hc2 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (M (Fin.last L)) ↦ ℝ)
        c).hasFDerivAt.comp W.toParamVec heval_sm).sub_const (y c)
      refine (hc1.mul hc2).congr_fderiv ?_
      ext dθ; simp [ofParamVec_toParamVec, suffixChain_def, r₀]
    have hf₂ : HasFDerivAt f₂
        (∑ j : Fin (M 0), x j • weightChainDerivEntryCLM W k.castSucc 0 b j) W.toParamVec :=
      HasFDerivAt.fun_sum fun j _ ↦
        (hasFDerivAt_weightChainFwd_entry W k.1 (Nat.lt_trans k.2 (Nat.lt_succ_self L)) 0
          (Fin.zero_le k.castSucc) b j).mul_const (x j)
    rw [hfun]
    refine (hf₁.mul hf₂).congr_fderiv ?_
    ext dθ
    have hblk := congr_fun (W.functionalHessian_mulVec_block Ω_s (ofParamVec dθ).weights k) (a, b)
    rw [paramBlock_entry, paramVecRow_ofParamVec_weights] at hblk
    have hup : f₂ W.toParamVec = (W.prefixChain k *ᵥ x) b := by
      simp [f₂, ofParamVec_toParamVec, prefixChain_def, Matrix.mulVec, dotProduct]
    have hdn : f₁ W.toParamVec = ∑ c : Fin (M (Fin.last L)), W.suffixChain k c a * r₀ c := by
      simp [f₁, ofParamVec_toParamVec, suffixChain_def, r₀]
    have hdsuf : (∑ c : Fin (M (Fin.last L)),
        r₀ c * weightChainDeriv W (Fin.last L) k.succ dθ c a) =
        ∑ c : Fin (M (Fin.last L)), W.downstreamPerturbation (ofParamVec dθ).weights k c a * r₀ c :=
      Finset.sum_congr rfl fun c _ ↦ by rw [weightChainDeriv_last_succ, mul_comm]
    have hdpre : (∑ j : Fin (M 0), x j * weightChainDeriv W k.castSucc 0 dθ b j) =
        (W.upstreamPerturbation (ofParamVec dθ).weights k *ᵥ x) b := by
      simp only [Matrix.mulVec, dotProduct, weightChainDeriv_castSucc_zero]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hgn : (((W.fullJacobian x)ᵀ * H_ce * W.fullJacobian x) *ᵥ dθ) ⟨k, (a, b)⟩ =
        (∑ c : Fin (M (Fin.last L)), W.suffixChain k c a * (H_ce *ᵥ (W.fullJacobian x *ᵥ dθ)) c) *
          (W.prefixChain k *ᵥ x) b := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, fullJacobian_entry,
        layerJacobian_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ ↦ by ring
    have hfh : (W.functionalHessian Ω_s *ᵥ dθ) ⟨k, (a, b)⟩ = (∑ c : Fin (M (Fin.last L)),
          W.downstreamPerturbation (ofParamVec dθ).weights k c a * r₀ c) *
          (W.prefixChain k *ᵥ x) b +
        (∑ c : Fin (M (Fin.last L)), W.suffixChain k c a * r₀ c) *
          (W.upstreamPerturbation (ofParamVec dθ).weights k *ᵥ x) b := by
      rw [hblk, vecRow_apply, Matrix.add_apply, add_comm]; congr 1
      · rw [← W.transpose_prefixChain k]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Ω_s, Matrix.vecMulVec_apply,
          Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
      · rw [← W.transpose_suffixChain k]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Ω_s, Matrix.vecMulVec_apply,
          Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
    simp only [H_s, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.add_mulVec, Pi.add_apply,
      hgn, hfh, add_apply, smul_apply, sum_apply, smul_eq_mul, weightChainDerivEntryCLM,
      LinearMap.coe_mk, AddHom.coe_mk, hup, hdn]
    rw [hdpre, Finset.sum_add_distrib, mul_add, hdsuf]; ring
  exact (hasFDerivAt_pi.mpr hcoord).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)

private lemma functionalHessian_smul_sum {L N : ℕ} {M : Fin (L + 1) → ℕ} (W : DeepLinearNet L M)
    (c : ℝ) (Ω : Fin N → Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) :
    c • ∑ i : Fin N, W.functionalHessian (Ω i) = W.functionalHessian (c • ∑ i : Fin N, Ω i) := by
  refine matrix_eq_of_mulVec_eq fun dθ ↦ ?_; ext ⟨k, a, b⟩
  rw [Matrix.smul_mulVec, Matrix.sum_mulVec, Pi.smul_apply, Finset.sum_apply]
  have hterm : ∀ i : Fin N, (W.functionalHessian (Ω i) *ᵥ dθ) ⟨k, (a, b)⟩ =
      (W.suffixChainBwd k * Ω i * (W.upstreamPerturbation (ofParamVec dθ).weights k)ᵀ +
        (W.downstreamPerturbation (ofParamVec dθ).weights k)ᵀ * Ω i * W.prefixChainBwd k) a b :=
    fun i ↦ by simpa [paramBlock_entry, paramVecRow_ofParamVec_weights] using
      congr_fun (W.functionalHessian_mulVec_block (Ω i) (ofParamVec dθ).weights k) (a, b)
  have htot := congr_fun (W.functionalHessian_mulVec_block
    (c • ∑ i : Fin N, Ω i) (ofParamVec dθ).weights k) (a, b)
  rw [paramBlock_entry, paramVecRow_ofParamVec_weights] at htot
  simp_rw [hterm, htot, vecRow_apply, Matrix.add_apply, Finset.sum_add_distrib, smul_add,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.smul_apply,
    Matrix.sum_apply]

/-- **Second-order empirical Fréchet derivative verification of `linearCrossEntropyLossHessian`**:
differentiating the vectorized empirical cross-entropy gradient
`θ ↦ (ofParamVec θ).linearCrossEntropyEmpiricalGrad x y` at `W.toParamVec` yields
`(W.linearCrossEntropyLossHessian x y).mulVecLin.toContinuousLinearMap`. -/
theorem hasFDerivAt_linearCrossEntropyEmpiricalGrad {L N : ℕ} {M : Fin (L + 1) → ℕ}
    (W : DeepLinearNet L M) (x : Fin N → Fin (M 0) → ℝ) (y : Fin N → Fin (M (Fin.last L)) → ℝ) :
    HasFDerivAt (fun θ : ParamIdx L M → ℝ ↦ (ofParamVec θ).linearCrossEntropyEmpiricalGrad x y)
      ((W.linearCrossEntropyLossHessian x y).mulVecLin.toContinuousLinearMap) W.toParamVec := by
  have hsum := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    W.hasFDerivAt_linearCrossEntropySampleGrad (x i) (y i)
  refine (hsum.const_smul (1 / (N : ℝ))).congr_fderiv ?_
  ext dθ p
  simp only [smul_apply, sum_apply, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
    Pi.smul_apply, linearCrossEntropyLossHessian_def, linearCrossEntropyOuterHessian_def,
    linearCrossEntropyResidualCov_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec,
    smul_eq_mul]
  rw [← functionalHessian_smul_sum W (1 / (N : ℝ))
    (fun i ↦ Matrix.vecMulVec (fun k ↦ softmax (W.eval (x i)) k - y i k) (x i))]
  simp only [Matrix.smul_mulVec, Matrix.sum_mulVec, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum]

end DeepLinearNet

/-! ### 3. Zero-mean empirical and population expectation bridges for affine deep linear networks -/

namespace AffineDeepLinearNet

/-- For $0 < N$ and any zero-mean dataset $\sum_{i=1}^N x_i = 0$ (Assumption A3), the empirical
affine outer-product Hessian equals `A.affineOuterHessian 0 Sxx`. -/
theorem empiricalOuterHessian_eq_of_sum_eq_zero {L N : ℕ} (hN : 0 < N)
    {M : Fin (L + 1) → ℕ} (A : AffineDeepLinearNet L M) (x : Fin N → Fin (M 0) → ℝ)
    (hmean : ∑ i : Fin N, x i = 0) :
    ((1 / (N : ℝ)) • ∑ i : Fin N, (A.fullAffineJacobian (x i))ᵀ * A.fullAffineJacobian (x i)) =
      A.affineOuterHessian 0 ((1 / (N : ℝ)) • ∑ i : Fin N, Matrix.vecMulVec (x i) (x i)) := by
  have hsum_J : ∑ i : Fin N, A.lin.fullJacobian (x i) = 0 := by
    ext c ⟨l, a, b⟩; rw [Matrix.sum_apply, Matrix.zero_apply]
    change (∑ i : Fin N, A.lin.layerJacobian l (x i) c (a, b)) = 0
    simp only [DeepLinearNet.layerJacobian_apply, ← Finset.mul_sum]
    have hpre : (∑ i : Fin N, (A.lin.prefixChain l *ᵥ x i) b) = 0 := by
      change (∑ i : Fin N, ∑ j : Fin (M 0), A.lin.prefixChain l b j * x i j) = 0
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [← Finset.mul_sum, show (∑ i : Fin N, x i j) = 0 from by
          simpa [Finset.sum_apply] using congr_fun hmean j, mul_zero]
    rw [hpre, mul_zero]
  have hsum_cols : ∑ i : Fin N, Matrix.fromCols (A.lin.fullJacobian (x i))
      (0 : Matrix (Fin (M (Fin.last L))) (Σ l : Fin L, Fin (M l.succ)) ℝ) = 0 := by
    ext c (p | p) <;> rw [Matrix.sum_apply, Matrix.zero_apply]
    · simp only [Matrix.fromCols_apply_inl]; rw [← Matrix.sum_apply, hsum_J, Matrix.zero_apply]
    · simp
  have h_outer_sum : ∑ i : Fin N, A.lin.outerHessian (Matrix.vecMulVec (x i) (x i)) =
      A.lin.outerHessian (∑ i : Fin N, Matrix.vecMulVec (x i) (x i)) := by
    simp_rw [DeepLinearNet.outerHessian_eq_outerFactorMatrix_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_sum]; congr 1; rw [← Matrix.sum_mul]; congr 1
    ext ⟨c₁, a⟩ ⟨c₂, b⟩
    simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Finset.mul_sum]
  have h_outer_smul : (1 / (N : ℝ)) •
      A.lin.outerHessian (∑ i : Fin N, Matrix.vecMulVec (x i) (x i)) =
      A.lin.outerHessian ((1 / (N : ℝ)) • ∑ i : Fin N, Matrix.vecMulVec (x i) (x i)) := by
    simp_rw [DeepLinearNet.outerHessian_eq_outerFactorMatrix_mul]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]; congr 2
    ext ⟨c₁, a⟩ ⟨c₂, b⟩; simp [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_left_comm]
  have hsum_eq : ∑ i : Fin N, (A.fullAffineJacobian (x i))ᵀ * A.fullAffineJacobian (x i) =
      Matrix.fromBlocks (A.lin.outerHessian (∑ i : Fin N, Matrix.vecMulVec (x i) (x i))) 0 0 0 +
        (N : ℝ) • (A.biasOuterFactor * (A.biasOuterFactor)ᵀ) := by
    simp_rw [A.transpose_fullAffineJacobian_mul_self, A.affineOuterHessian_def,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_smul_eq_nsmul]
    rw [← Matrix.sum_mul, ← Matrix.transpose_sum, ← Matrix.mul_sum, hsum_cols,
      Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, show (∑ i : Fin N, Matrix.fromBlocks
        (A.lin.outerHessian (Matrix.vecMulVec (x i) (x i)))
        (0 : Matrix (ParamIdx L M) (Σ l : Fin L, Fin (M l.succ)) ℝ)
        (0 : Matrix (Σ l : Fin L, Fin (M l.succ)) (ParamIdx L M) ℝ)
        (0 : Matrix (Σ l : Fin L, Fin (M l.succ)) (Σ l : Fin L, Fin (M l.succ)) ℝ)) =
        Matrix.fromBlocks (A.lin.outerHessian (∑ i : Fin N, Matrix.vecMulVec (x i) (x i)))
          0 0 0 from by
        ext (p | p) (q | q) <;> rw [Matrix.sum_apply]
        · simp only [Matrix.fromBlocks_apply₁₁]; rw [← Matrix.sum_apply, h_outer_sum]
        all_goals simp, add_zero, add_zero]
  rw [hsum_eq, smul_add, smul_smul, one_div_mul_cancel (Nat.cast_ne_zero.mpr hN.ne'), one_smul,
    A.affineOuterHessian_zero_mean]
  congr 1; ext (p | p) (q | q)
  · simp only [Matrix.smul_apply, Matrix.fromBlocks_apply₁₁]
    exact congr_fun (congr_fun h_outer_smul p) q
  all_goals simp

private lemma matrix_integral_eq_of_pi_ce {α m n : Type*} [MeasurableSpace α] [Fintype m]
    [Fintype n] (μ : Measure α) (A : α → Matrix m n ℝ) :
    ∫ x, A x ∂μ = Matrix.of (∫ x, (fun i j ↦ A x i j) ∂μ) := by
  ext i j
  exact (congr_fun (congr_fun (((Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv :
    (m → n → ℝ) ≃L[ℝ] Matrix m n ℝ).integral_comp_comm (fun x i' j' ↦ A x i' j')) i) j).symm

/-- For any probability distribution $\mu$ with zero mean $\mathbb{E}_{x \sim \mu}[x] = 0$
(Assumption A3), the population affine outer-product Hessian equals
`A.affineOuterHessian 0 (populationInputCov μ)`. -/
theorem populationOuterHessian_eq_of_integral_eq_zero {L : ℕ} {M : Fin (L + 1) → ℕ}
    (A : AffineDeepLinearNet L M) (μ : Measure (Fin (M 0) → ℝ)) [IsProbabilityMeasure μ]
    (hx_int : Integrable (fun x : Fin (M 0) → ℝ ↦ x) μ)
    (hSxx : ∀ i j : Fin (M 0), Integrable (fun x : Fin (M 0) → ℝ ↦ Matrix.vecMulVec x x i j) μ)
    (hmean : (∫ x : Fin (M 0) → ℝ, x ∂μ) = 0) :
    (∫ x : Fin (M 0) → ℝ, (A.fullAffineJacobian x)ᵀ * A.fullAffineJacobian x ∂μ) =
      A.affineOuterHessian 0 (populationInputCov μ) := by
  have hx_coord : ∀ j : Fin (M 0),
      Integrable (fun x : Fin (M 0) → ℝ ↦ x j) μ ∧ (∫ x : Fin (M 0) → ℝ, x j ∂μ) = 0 := fun j ↦ by
    let pJ : (Fin (M 0) → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (M 0) ↦ ℝ) j
    refine ⟨pJ.integrable_comp hx_int, ?_⟩
    change (∫ x : Fin (M 0) → ℝ, pJ x ∂μ) = 0; rw [pJ.integral_comp_comm hx_int, hmean]; rfl
  have hlin_zero : ∀ w : Fin (M 0) → ℝ,
      Integrable (fun x : Fin (M 0) → ℝ ↦ ∑ j : Fin (M 0), w j * x j) μ ∧
        (∫ x : Fin (M 0) → ℝ, ∑ j : Fin (M 0), w j * x j ∂μ) = 0 := fun w ↦
    ⟨integrable_finsetSum Finset.univ fun j _ ↦ (hx_coord j).1.const_mul (w j), by
      rw [integral_finsetSum Finset.univ fun j _ ↦ (hx_coord j).1.const_mul (w j)]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [integral_const_mul, (hx_coord j).2, mul_zero]⟩
  have hjac_lin : ∀ (c : Fin (M (Fin.last L))) (q : AffineParamIdx L M),
      ∃ w : Fin (M 0) → ℝ, ∀ x : Fin (M 0) → ℝ,
        Matrix.fromCols (A.lin.fullJacobian x)
          (0 : Matrix (Fin (M (Fin.last L))) (Σ l : Fin L, Fin (M l.succ)) ℝ) c q =
          ∑ j : Fin (M 0), w j * x j := fun c q ↦ by
    rcases q with ⟨l, a, b⟩ | ⟨l, a⟩
    · refine ⟨fun j ↦ A.lin.suffixChain l c a * A.lin.prefixChain l b j, fun x ↦ ?_⟩
      simp only [Matrix.fromCols_apply_inl, DeepLinearNet.fullJacobian_entry,
        DeepLinearNet.layerJacobian_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    · exact ⟨0, fun _ ↦ by simp⟩
  have hSxx_entry : ∀ i j : Fin (M 0),
      (∫ x : Fin (M 0) → ℝ, Matrix.vecMulVec x x i j ∂μ) = populationInputCov μ i j := fun i j ↦ by
    rw [populationInputCov_def, matrix_integral_eq_of_pi_ce]
    let evalIJ : (Fin (M 0) → Fin (M 0) → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ Fin (M 0) → ℝ) i)
    exact evalIJ.integral_comp_comm (Integrable.of_eval fun i' ↦ Integrable.of_eval (hSxx i'))
  have h_outer_entry : ∀ p q : ParamIdx L M,
      Integrable (fun x : Fin (M 0) → ℝ ↦ A.lin.outerHessian (Matrix.vecMulVec x x) p q) μ ∧
        (∫ x : Fin (M 0) → ℝ, A.lin.outerHessian (Matrix.vecMulVec x x) p q ∂μ) =
          A.lin.outerHessian (populationInputCov μ) p q := by
    intro p q
    have hform : ∀ Sxx, A.lin.outerHessian Sxx p q =
        ∑ ca : Fin (M (Fin.last L)) × Fin (M 0), ∑ db : Fin (M (Fin.last L)) × Fin (M 0),
          (A.lin.outerFactorMatrix p ca * (if ca.1 = db.1 then 1 else 0) *
            A.lin.outerFactorMatrix q db) * Sxx ca.2 db.2 := fun Sxx ↦ by
      rw [A.lin.outerHessian_eq_outerFactorMatrix_mul]
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ca _ ↦ Finset.sum_congr rfl fun db _ ↦ by ring
    simp_rw [hform]
    refine ⟨integrable_finsetSum Finset.univ fun ca _ ↦
        integrable_finsetSum Finset.univ fun db _ ↦ (hSxx ca.2 db.2).const_mul _, ?_⟩
    rw [integral_finsetSum Finset.univ fun ca _ ↦
        integrable_finsetSum Finset.univ fun db _ ↦ (hSxx ca.2 db.2).const_mul _]
    refine Finset.sum_congr rfl fun ca _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun db _ ↦ (hSxx ca.2 db.2).const_mul _]
    exact Finset.sum_congr rfl fun db _ ↦ by rw [integral_const_mul, hSxx_entry ca.2 db.2]
  let F : (Fin (M 0) → ℝ) → Matrix (AffineParamIdx L M) (AffineParamIdx L M) ℝ :=
    fun x ↦ (A.fullAffineJacobian x)ᵀ * A.fullAffineJacobian x
  have hF_entry : ∀ u v : AffineParamIdx L M,
      Integrable (fun x : Fin (M 0) → ℝ ↦ F x u v) μ ∧
        (∫ x : Fin (M 0) → ℝ, F x u v ∂μ) = A.affineOuterHessian 0 (populationInputCov μ) u v := by
    intro u v
    let f1 : (Fin (M 0) → ℝ) → ℝ := fun x ↦
      Matrix.fromBlocks (A.lin.outerHessian (Matrix.vecMulVec x x))
        (0 : Matrix (ParamIdx L M) (Σ l : Fin L, Fin (M l.succ)) ℝ)
        (0 : Matrix (Σ l : Fin L, Fin (M l.succ)) (ParamIdx L M) ℝ)
        (0 : Matrix (Σ l : Fin L, Fin (M l.succ)) (Σ l : Fin L, Fin (M l.succ)) ℝ) u v
    let f2 : (Fin (M 0) → ℝ) → ℝ := fun x ↦
      ((Matrix.fromCols (A.lin.fullJacobian x)
        (0 : Matrix (Fin (M (Fin.last L))) (Σ l : Fin L, Fin (M l.succ)) ℝ))ᵀ *
        (A.biasOuterFactor)ᵀ) u v
    let f3 : (Fin (M 0) → ℝ) → ℝ := fun x ↦
      (A.biasOuterFactor * Matrix.fromCols (A.lin.fullJacobian x)
        (0 : Matrix (Fin (M (Fin.last L))) (Σ l : Fin L, Fin (M l.succ)) ℝ)) u v
    let f4 : (Fin (M 0) → ℝ) → ℝ := fun _ ↦ (A.biasOuterFactor * (A.biasOuterFactor)ᵀ) u v
    have hF_eq : ∀ x, F x u v = f1 x + f2 x + f3 x + f4 x := fun x ↦ by
      dsimp [F, f1, f2, f3, f4]
      rw [A.transpose_fullAffineJacobian_mul_self, A.affineOuterHessian_def]; rfl
    have hf1 : Integrable f1 μ ∧ (∫ x, f1 x ∂μ) =
        Matrix.fromBlocks (A.lin.outerHessian (populationInputCov μ))
          (0 : Matrix (ParamIdx L M) (Σ l : Fin L, Fin (M l.succ)) ℝ)
          (0 : Matrix (Σ l : Fin L, Fin (M l.succ)) (ParamIdx L M) ℝ)
          (0 : Matrix (Σ l : Fin L, Fin (M l.succ)) (Σ l : Fin L, Fin (M l.succ)) ℝ) u v := by
      rcases u with p | p <;> rcases v with q | q
      · simpa [f1] using h_outer_entry p q
      all_goals exact ⟨integrable_zero _ _ μ, by simp [f1]⟩
    have hf2 : Integrable f2 μ ∧ (∫ x, f2 x ∂μ) = 0 := by
      choose w hw using fun c : Fin (M (Fin.last L)) ↦ hjac_lin c u
      rw [show f2 = fun x ↦ ∑ j : Fin (M 0),
          (∑ c : Fin (M (Fin.last L)), A.biasOuterFactor v c * w c j) * x j from by
        ext x; simp only [f2, Matrix.mul_apply, Matrix.transpose_apply, hw, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring]
      exact hlin_zero _
    have hf3 : Integrable f3 μ ∧ (∫ x, f3 x ∂μ) = 0 := by
      choose w hw using fun c : Fin (M (Fin.last L)) ↦ hjac_lin c v
      rw [show f3 = fun x ↦ ∑ j : Fin (M 0),
          (∑ c : Fin (M (Fin.last L)), A.biasOuterFactor u c * w c j) * x j from by
        ext x; simp only [f3, Matrix.mul_apply, hw, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring]
      exact hlin_zero _
    have hf4 : Integrable f4 μ ∧ (∫ x, f4 x ∂μ) = (A.biasOuterFactor * (A.biasOuterFactor)ᵀ) u v :=
      ⟨integrable_const _, by simp [f4]⟩
    simp_rw [hF_eq]
    refine ⟨((hf1.1.add hf2.1).add hf3.1).add hf4.1, ?_⟩
    rw [integral_add (f := fun x ↦ f1 x + f2 x + f3 x) ((hf1.1.add hf2.1).add hf3.1) hf4.1,
      integral_add (f := fun x ↦ f1 x + f2 x) (hf1.1.add hf2.1) hf3.1,
      integral_add hf1.1 hf2.1, hf1.2, hf2.2, hf3.2, hf4.2, add_zero, add_zero,
      A.affineOuterHessian_zero_mean]
    rfl
  rw [matrix_integral_eq_of_pi_ce]; ext u v
  let evalUV : (AffineParamIdx L M → AffineParamIdx L M → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) v).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ AffineParamIdx L M → ℝ) u)
  exact (evalUV.integral_comp_comm
    (Integrable.of_eval fun u' ↦ Integrable.of_eval fun v' ↦ (hF_entry u' v').1)).symm.trans
      (hF_entry u v).2

end AffineDeepLinearNet

/-- **Cross-entropy outer-product and residual Hessian rank reduction witness**: on a $2$-layer
network $M = (3, 3, 2)$ ($K = 2$ classes, $K - 1 = 1$, input rank $r = 3$), the cross-entropy
logit Hessian has exact rank $K - 1 = 1$, `rank_linearCrossEntropyOuterHessian_le` bounds
`rank(H_o^{ce})` by $1 \cdot (3 + 1 - 1) = 3 < 6 = q_{\mathrm{MSE}}(r + K - q_{\mathrm{MSE}})$
with `0 < rank(H_o^{ce})`, and `rank_linearCrossEntropyResidualCov_le` bounds
`rank(Ω_{ce})` by $\min(3, 1) = 1$. -/
theorem exists_joint_crossEntropy_outerHessian_witness :
    ∃ (W : DeepLinearNet 2 ![3, 3, 2]) (x : Fin 3 → Fin 3 → ℝ) (y : Fin 3 → Fin 2 → ℝ),
      (∀ i : Fin 3, ∑ k : Fin 2, y i k = 1) ∧
      (crossEntropyLogitHessian (softmax (W.eval (x 0)))).rank = 1 ∧
      0 < (W.linearCrossEntropyOuterHessian x).rank ∧
      (W.linearCrossEntropyOuterHessian x).rank ≤ 3 ∧
      (W.linearCrossEntropyResidualCov x y).rank ≤ 1 := by
  let W : DeepLinearNet 2 ![3, 3, 2] :=
    { weights := fun l ↦ match l with
        | ⟨0, _⟩ => (1 : Matrix (Fin 3) (Fin 3) ℝ) | ⟨1, _⟩ => !![1, 0, 0; 0, 1, 0] }
  let x : Fin 3 → Fin (![3, 3, 2] 0) → ℝ := fun i j ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
  let y : Fin 3 → Fin (![3, 3, 2] (Fin.last 2)) → ℝ := fun _ ↦ ![1, 0]
  have hy : ∀ i : Fin 3, ∑ k : Fin 2, y i k = 1 := fun _ ↦ by simp [y, Fin.sum_univ_two]
  have hrk_ce : (crossEntropyLogitHessian (softmax (W.eval (x 0)))).rank = 1 :=
    rank_crossEntropyLogitHessian (by decide) (softmax_pos _) (sum_softmax_eq_one (by decide) _)
  have hle : (W.linearCrossEntropyOuterHessian x).rank ≤ 3 := by
    have h := W.rank_linearCrossEntropyOuterHessian_le (by decide : 1 ≤ 2) (by decide) x
    dsimp only at h
    have hx_rk : (Matrix.of x).rank = 3 := by
      change (1 : Matrix (Fin 3) (Fin 3) ℝ).rank = 3; rw [Matrix.rank_one, Fintype.card_fin]
    have hmin : minLayerDim 2 (preprocessWidths 2
        (Fin.snoc (Fin.init ![3, 3, 2]) (![3, 3, 2] (Fin.last 2) - 1)) 3) = 1 := by
      rw [minLayerDim_def]; decide
    refine h.trans_eq ?_; rw [hx_rk, hmin]; rfl
  have hres : (W.linearCrossEntropyResidualCov x y).rank ≤ 1 :=
    (W.rank_linearCrossEntropyResidualCov_le (by decide) x y hy).trans (by simp)
  have hpos : 0 < (W.linearCrossEntropyOuterHessian x).rank := by
    by_contra h0
    have hrk0 : (W.linearCrossEntropyOuterHessian x).rank = 0 := Nat.eq_zero_of_not_pos h0
    let l1 : Fin 2 := 1
    let p : ParamIdx 2 ![3, 3, 2] := ⟨l1, (⟨0, by decide⟩, ⟨0, by decide⟩)⟩
    have hp0 : W.linearCrossEntropyOuterHessian x p p = 0 := by
      have hmul0 : W.linearCrossEntropyOuterHessian x *ᵥ Pi.single p 1 = 0 := by
        have hmem : W.linearCrossEntropyOuterHessian x *ᵥ Pi.single p 1 ∈
            LinearMap.range (W.linearCrossEntropyOuterHessian x).mulVecLin := ⟨Pi.single p 1, rfl⟩
        rwa [Submodule.finrank_eq_zero.mp hrk0, Submodule.mem_bot ℝ] at hmem
      simpa [Matrix.mulVec_single] using congr_fun hmul0 p
    have hpsd : ∀ i : Fin 3,
        0 ≤ ((W.fullJacobian (x i))ᵀ * crossEntropyLogitHessian (softmax (W.eval (x i))) *
          W.fullJacobian (x i)) p p := fun i ↦ Matrix.PosSemidef.diag_nonneg (i := p) (by
      simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
        (posSemidef_crossEntropyLogitHessian (fun k ↦ (softmax_pos _ k).le)
          (sum_softmax_eq_one (by decide) (W.eval (x i)))).mul_mul_conjTranspose_same
          (W.fullJacobian (x i))ᵀ)
    have hterm0 : ((W.fullJacobian (x 0))ᵀ * crossEntropyLogitHessian (softmax (W.eval (x 0))) *
        W.fullJacobian (x 0)) p p = 0 := by
      rw [DeepLinearNet.linearCrossEntropyOuterHessian_def, Matrix.smul_apply, smul_eq_mul,
        Matrix.sum_apply, Fin.sum_univ_three] at hp0
      have h0' := hpsd 0; have h1' := hpsd 1; have h2' := hpsd 2; linarith
    have hjac0 : ∀ c : Fin 2, W.fullJacobian (x 0) c p = if c = 0 then 1 else 0 := fun c ↦ by
      have hpre : W.prefixChain l1 = W.weights 0 := W.weightChainFwd_single 0
      have hx0 : (W.prefixChain l1 *ᵥ x 0) ⟨0, by decide⟩ = 1 := by
        rw [Matrix.mulVec, dotProduct, hpre]
        change (∑ i : Fin 3, W.weights 0 (0 : Fin 3) i * x 0 i) = 1
        rw [Fin.sum_univ_three]; simp [W, x]
      change W.suffixChain l1 c ⟨0, by decide⟩ * (W.prefixChain l1 *ᵥ x 0) ⟨0, by decide⟩ =
        if c = 0 then 1 else 0
      rw [hx0, mul_one, DeepLinearNet.suffixChain_def]
      exact (congr_fun (congr_fun (W.weightChainFwd_self (Fin.last 2) le_rfl) c)
        ⟨0, by decide⟩).trans Matrix.one_apply
    let p₀ := softmax (W.eval (x 0)); let q₀ : Fin 2 → ℝ := fun k ↦ p₀ ⟨k.1, k.2⟩
    have hce_q : ∀ c₁ c₂ : Fin 2, crossEntropyLogitHessian p₀ ⟨c₁.1, c₁.2⟩ ⟨c₂.1, c₂.2⟩ =
        (if c₁ = c₂ then q₀ c₁ else 0) - q₀ c₁ * q₀ c₂ := fun c₁ c₂ ↦ by
      rw [crossEntropyLogitHessian_apply]; simp only [q₀, Fin.ext_iff]
    rw [show ((W.fullJacobian (x 0))ᵀ * crossEntropyLogitHessian p₀ *
        W.fullJacobian (x 0)) p p = q₀ 0 * (1 - q₀ 0) from by
      change (∑ c₂ : Fin 2, (∑ c₁ : Fin 2, W.fullJacobian (x 0) c₁ p *
        crossEntropyLogitHessian p₀ ⟨c₁.1, c₁.2⟩ ⟨c₂.1, c₂.2⟩) *
        W.fullJacobian (x 0) c₂ p) = q₀ 0 * (1 - q₀ 0)
      simp only [hjac0, hce_q, Fin.sum_univ_two]; norm_num; ring] at hterm0
    have hp0_pos : 0 < q₀ 0 := softmax_pos (W.eval (x 0)) ⟨0, by decide⟩
    have hp1_pos : 0 < q₀ 1 := softmax_pos (W.eval (x 0)) ⟨1, by decide⟩
    have hp_sum : ∑ k : Fin 2, q₀ k = 1 :=
      sum_softmax_eq_one (by decide : 0 < ![3, 3, 2] (Fin.last 2)) (W.eval (x 0))
    rw [Fin.sum_univ_two] at hp_sum
    rcases mul_eq_zero.mp hterm0 with h | h <;> linarith
  exact ⟨W, x, y, hy, hrk_ce, hpos, hle, hres⟩

end Papers.arxiv_2106_16225
