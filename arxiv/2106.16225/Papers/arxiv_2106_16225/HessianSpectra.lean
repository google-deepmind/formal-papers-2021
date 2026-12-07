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

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Papers.arxiv_2106_16225.NonlinearRank
public import Papers.arxiv_2106_16225.OuterHessianRank
import PaperLib.Algebra.CentralSimple.ReducedCharpoly
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Properties of the Hessian Spectrum

Formalizes the spectral identities, reduced outer-product Hessian matrix, repeated-eigenvalue
plateaus for linear and nonlinear networks with linear output layers, and the exact
Schur-complement characteristic polynomial and signed singular-value plateaus of the
$1$-hidden-layer functional Hessian from Section 1 (Fig. 2) and Appendix S8 of S. P. Singh,
G. Bachmann, and T. Hofmann, *Analytic Insights into Structure and Rank of Neural Network Hessian
Maps* (`arXiv:2106.16225v2`) under standard Lean axioms.

## Main declarations and source correspondence

Corresponds to `{main,supplementary}.tex` (`arXiv:2106.16225v2`):
* **Spectral and characteristic-polynomial preliminaries**:
  `mem_spectrum_matrix_iff_isRoot_charpoly`, `mem_spectrum_matrix_iff_pos_rootMultiplicity`,
  `charpoly_dvd_of_mul_eq_mul_of_injective`.
* **Section 1 (`main.tex:101, 105-111`, Fig. 2) & Appendix S8.1 (`supplementary.tex:1425-1477`,
  Figs. S2–S3)**: `DeepLinearNet.{reducedOuterHessian, transpose_outerFactorMatrix_mul_self,
  reducedOuterHessian_eq_sum, charpoly_outerHessian_mul_X_pow,
  rootMultiplicity_outerHessian_eq_reducedOuterHessian,
  mem_spectrum_outerHessian_iff_reducedOuterHessian}`, `lastLayerRankOneParam`,
  `charpoly_pow_dvd_of_lastLayer_invariant`, `DeepLinearNet.{penultimateCov,
  charpoly_penultimateCov_pow_dvd_outerHessian, charpoly_lastTerm_pow_dvd_reducedOuterHessian,
  rootMultiplicity_outerHessian_ge_penultimateCov}`,
  `NonlinearDNN.{empiricalOuterHessian, empiricalPenultimateCov,
  charpoly_empiricalPenultimateCov_pow_dvd, populationOuterHessian, populationPenultimateCov,
  charpoly_populationPenultimateCov_pow_dvd}`.
* **Appendix S8.2 (`supplementary.tex:1480-1528`, Figs. S4–S5)**: `twoLayerFuncModel`,
  `twoLayerFuncParamEquiv`, `DeepLinearNet.{functionalHessian_two_submatrix_eq,
  mul_det_functionalHessian_two_sub_smul, charpoly_functionalHessian_two_mul_X_pow,
  charpoly_functionalHessian_two_of_le, charpoly_functionalHessian_two_of_ge,
  rootMultiplicity_functionalHessian_two, mem_spectrum_functionalHessian_two_sqrt_iff}`,
  `exists_counterexample_func_charpoly_missing_power`.
-/

public section

namespace Papers.arxiv_2106_16225

open Matrix Polynomial MeasureTheory
open scoped Kronecker Matrix.Norms.Elementwise

/-! ### 1. Characteristic-polynomial roots, multiplicities, and invariant subspaces -/

/-- A scalar `μ : ℝ` lies in `spectrum ℝ A` of a square real matrix `A` iff `μ` is a root of
`A.charpoly`. -/
theorem mem_spectrum_matrix_iff_isRoot_charpoly {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (μ : ℝ) : μ ∈ spectrum ℝ A ↔ A.charpoly.IsRoot μ := by
  have hmap : algebraMap ℝ (Matrix n n ℝ) μ - A = Matrix.scalar n μ - A := rfl
  rw [spectrum.mem_iff, hmap, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Polynomial.IsRoot.def, Matrix.eval_charpoly]

/-- A scalar `μ : ℝ` lies in `spectrum ℝ A` iff its algebraic multiplicity in `A.charpoly` is
strictly positive. -/
theorem mem_spectrum_matrix_iff_pos_rootMultiplicity {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (μ : ℝ) : μ ∈ spectrum ℝ A ↔ 0 < A.charpoly.rootMultiplicity μ := by
  rw [mem_spectrum_matrix_iff_isRoot_charpoly,
    Polynomial.rootMultiplicity_pos A.charpoly_monic.ne_zero]

/-- Root multiplicity of a power `p ^ k` in `ℝ[X]` equals `k * p.rootMultiplicity μ`. -/
theorem rootMultiplicity_pow (p : ℝ[X]) (k : ℕ) (μ : ℝ) :
    (p ^ k).rootMultiplicity μ = k * p.rootMultiplicity μ := by
  rcases eq_or_ne p 0 with rfl | hp
  · rcases k with _ | k <;> simp
  · induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k hp) hp),
        ih, Nat.succ_mul]

/-- Multiplying by `X ^ k` leaves the root multiplicity at any nonzero `μ ≠ 0` unchanged. -/
theorem rootMultiplicity_X_pow_mul_of_ne_zero (p : ℝ[X]) (k : ℕ) {μ : ℝ} (hμ : μ ≠ 0) :
    (X ^ k * p).rootMultiplicity μ = p.rootMultiplicity μ := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · have hX : (X : ℝ[X]).rootMultiplicity μ = 0 :=
      Polynomial.rootMultiplicity_eq_zero (by simpa [Polynomial.IsRoot] using hμ)
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k Polynomial.X_ne_zero) hp),
      rootMultiplicity_pow, hX, mul_zero, zero_add]

/-- If `p ^ k ∣ q` and `q ≠ 0`, then `k * p.rootMultiplicity μ ≤ q.rootMultiplicity μ`. -/
theorem rootMultiplicity_pow_le_of_dvd {p q : ℝ[X]} {k : ℕ} (hdvd : p ^ k ∣ q) (hq : q ≠ 0)
    (μ : ℝ) : k * p.rootMultiplicity μ ≤ q.rootMultiplicity μ := by
  obtain ⟨c, rfl⟩ := hdvd
  rw [Polynomial.rootMultiplicity_mul hq, rootMultiplicity_pow]
  exact Nat.le_add_right _ _

/-- **Invariant-subspace characteristic-polynomial divisibility**: if `E : Matrix p q ℝ` has
linearly independent columns (`Function.Injective E.mulVec`) and intertwines `B` with `H` via
`H * E = E * B`, then `B.charpoly ∣ H.charpoly`. -/
theorem charpoly_dvd_of_mul_eq_mul_of_injective {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] {H : Matrix p p ℝ} {B : Matrix q q ℝ} {E : Matrix p q ℝ}
    (hE : Function.Injective E.mulVec) (hHE : H * E = E * B) :
    B.charpoly ∣ H.charpoly := by
  let U : Submodule ℝ (p → ℝ) := LinearMap.range E.mulVecLin
  obtain ⟨V, hUV⟩ := U.exists_isCompl
  let r := Module.finrank ℝ V
  let bV : Module.Basis (Fin r) ℝ V := Module.finBasis ℝ V
  let F : Matrix p (Fin r) ℝ := Matrix.of fun i k ↦ (bV k : p → ℝ) i
  have hcard : Fintype.card (q ⊕ Fin r) = Fintype.card p := by
    have hU : Module.finrank ℝ U = Fintype.card q := by
      rw [LinearMap.finrank_range_of_inj hE, Module.finrank_pi]
    have hsum := Submodule.finrank_add_eq_of_isCompl hUV
    rw [hU, Module.finrank_pi] at hsum; simpa [Fintype.card_sum, r] using hsum
  let e : (q ⊕ Fin r) ≃ p := Fintype.equivOfCardEq hcard
  let E' : Matrix (q ⊕ Fin r) q ℝ := E.submatrix e id
  let P : Matrix (q ⊕ Fin r) (q ⊕ Fin r) ℝ := Matrix.fromCols E' (F.submatrix e id)
  have hPinj : Function.Injective P.mulVec := by
    intro z₁ z₂ hz
    let w := z₁ - z₂
    have hw : P *ᵥ w = 0 := by change P *ᵥ (z₁ - z₂) = 0; rw [Matrix.mulVec_sub, hz, sub_self]
    let w₁ : q → ℝ := fun j ↦ w (Sum.inl j)
    let w₂ : Fin r → ℝ := fun k ↦ w (Sum.inr k)
    have hsum_zero : E *ᵥ w₁ + F *ᵥ w₂ = 0 := by
      ext i; simpa [P, E', w₁, w₂, Matrix.mulVec, dotProduct] using congr_fun hw (e.symm i)
    have hFw₂ : F *ᵥ w₂ = ∑ k : Fin r, w₂ k • (bV k : p → ℝ) := by
      ext i; simp [F, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    have hmemV : E *ᵥ w₁ ∈ V := by
      rw [eq_neg_of_add_eq_zero_left hsum_zero, hFw₂]
      exact V.neg_mem (Submodule.sum_mem V fun k _ ↦ V.smul_mem (w₂ k) (bV k).2)
    have hw₁ : w₁ = 0 := hE (by
      simpa using Submodule.disjoint_def.mp hUV.disjoint _ ⟨w₁, rfl⟩ hmemV)
    have hFw₂_zero : ∑ k : Fin r, w₂ k • bV k = 0 := by
      apply Subtype.ext
      have h0 : F *ᵥ w₂ = 0 := by simpa [hw₁] using hsum_zero
      simpa [hFw₂] using h0
    have hw₂ : w₂ = 0 :=
      funext (Fintype.linearIndependent_iff.mp bV.linearIndependent w₂ hFw₂_zero)
    exact sub_eq_zero.mp (by ext (j | k); exacts [congr_fun hw₁ j, congr_fun hw₂ k])
  obtain ⟨u, hu⟩ := Matrix.mulVec_injective_iff_isUnit.mp hPinj
  let Q : Matrix (q ⊕ Fin r) (q ⊕ Fin r) ℝ := ↑u⁻¹
  have hQP : Q * P = 1 := by simp [Q, ← hu]
  have hPQ : P * Q = 1 := by simp [Q, ← hu]
  let H' : Matrix (q ⊕ Fin r) (q ⊕ Fin r) ℝ := H.submatrix e e
  have hH'E' : H' * E' = E' * B := by
    ext a j
    calc (H' * E') a j = ∑ b, H (e a) (e b) * E (e b) j := rfl
      _ = ∑ i : p, H (e a) i * E i j := Equiv.sum_comp e fun i ↦ H (e a) i * E i j
      _ = (E' * B) a j := by change (H * E) (e a) j = _; rw [hHE]; rfl
  have hQE' : Q * E' = Matrix.fromRows 1 0 := by
    ext (j₁ | k₁) j₂
    · simpa [P, Matrix.mul_apply, Matrix.one_apply] using
        congr_fun (congr_fun hQP (Sum.inl j₁)) (Sum.inl j₂)
    · simpa [P, Matrix.mul_apply, Matrix.one_apply] using
        congr_fun (congr_fun hQP (Sum.inr k₁)) (Sum.inl j₂)
  let S := Q * H' * P
  have hS_left : S.submatrix id Sum.inl = Matrix.fromRows B 0 := by
    have hcol : P.submatrix id Sum.inl = E' := by ext a j; rfl
    have hmul : S.submatrix id Sum.inl = Q * (H' * E') := by
      ext a j; simp [S, Matrix.mul_assoc, Matrix.mul_apply, ← hcol]
    rw [hmul, hH'E', ← Matrix.mul_assoc, hQE']
    ext (j₁ | k₁) j₂ <;> simp [Matrix.mul_apply, Matrix.one_apply]
  have hS_blocks : S = Matrix.fromBlocks B (S.submatrix Sum.inl Sum.inr) 0
      (S.submatrix Sum.inr Sum.inr) := by
    ext (j₁ | k₁) (j₂ | k₂)
    · exact congr_fun (congr_fun hS_left (Sum.inl j₁)) j₂
    · rfl
    · exact congr_fun (congr_fun hS_left (Sum.inr k₁)) j₂
    · rfl
  have hcharS : S.charpoly = H.charpoly := by
    calc (Q * H' * P).charpoly = (P * (Q * H')).charpoly := Matrix.charpoly_mul_comm _ _
      _ = H'.charpoly := by rw [← Matrix.mul_assoc, hPQ, Matrix.one_mul]
      _ = H.charpoly := Matrix.charpoly_reindex e.symm H
  rw [← hcharS, hS_blocks, Matrix.charpoly_fromBlocks_zero₂₁]
  exact dvd_mul_right _ _

private lemma exists_ker_transpose_factor {K m : ℕ} (A : Matrix (Fin K) (Fin m) ℝ) :
    ∃ U : Matrix (Fin K) (Fin (K - A.rank)) ℝ, Aᵀ * U = 0 ∧ Function.Injective U.mulVec := by
  have hker_dim : Module.finrank ℝ (LinearMap.ker Aᵀ.mulVecLin) = K - A.rank := by
    have hsum := LinearMap.finrank_range_add_finrank_ker Aᵀ.mulVecLin
    have hrng : Module.finrank ℝ (LinearMap.range Aᵀ.mulVecLin) = A.rank :=
      Matrix.rank_transpose A
    rw [hrng, Module.finrank_pi, Fintype.card_fin] at hsum; omega
  let bKer : Module.Basis (Fin (K - A.rank)) ℝ (LinearMap.ker Aᵀ.mulVecLin) :=
    (Module.finBasis ℝ (LinearMap.ker Aᵀ.mulVecLin)).reindex (finCongr hker_dim)
  let U : Matrix (Fin K) (Fin (K - A.rank)) ℝ := Matrix.of fun c a ↦ (bKer a : Fin K → ℝ) c
  refine ⟨U, ?_, ?_⟩
  · ext j a
    have ha : Aᵀ *ᵥ (bKer a : Fin K → ℝ) = 0 := (bKer a).2
    simpa [U, Matrix.mul_apply, Matrix.mulVec, dotProduct] using congr_fun ha j
  · intro z₁ z₂ hz
    have hdiff : U *ᵥ (z₁ - z₂) = 0 := by rw [Matrix.mulVec_sub, hz, sub_self]
    have hcomb : ∑ a : Fin (K - A.rank), (z₁ - z₂) a • bKer a = 0 := by
      apply Subtype.ext; ext c
      simpa [U, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using congr_fun hdiff c
    exact sub_eq_zero.mp
      (funext (Fintype.linearIndependent_iff.mp bKer.linearIndependent _ hcomb))

/-! ### 2. Outer-product Hessian spectrum and the reduced $(Kd) \times (Kd)$ matrix -/

namespace DeepLinearNet

variable {L : ℕ} {M : Fin (L + 1) → ℕ}

/-- When `Sxx` is symmetric, the outer-product Hessian `W.outerHessian Sxx` is symmetric. -/
theorem isSymm_outerHessian (W : DeepLinearNet L M) {Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ}
    (hS : Sxx.IsSymm) : (W.outerHessian Sxx).IsSymm := by
  rw [W.outerHessian_eq_outerFactorMatrix_mul Sxx]
  have hK : ((1 : Matrix (Fin (M (Fin.last L))) (Fin (M (Fin.last L))) ℝ) ⊗ₖ Sxx)ᵀ =
      (1 : Matrix (Fin (M (Fin.last L))) (Fin (M (Fin.last L))) ℝ) ⊗ₖ Sxx := by
    rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one, hS.eq]
  change (W.outerFactorMatrix * _ * (W.outerFactorMatrix)ᵀ)ᵀ = _
  simp [Matrix.transpose_mul, hK, Matrix.mul_assoc]

/-- Reduced $(K d) \times (K d)$ outer-product Hessian matrix
$\widetilde{H}_o(\Sigma_{xx}) = A_o^\top A_o (I_K \otimes \Sigma_{xx})$. -/
def reducedOuterHessian (W : DeepLinearNet L M) (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ) :
    Matrix (Fin (M (Fin.last L)) × Fin (M 0)) (Fin (M (Fin.last L)) × Fin (M 0)) ℝ :=
  (W.outerFactorMatrix)ᵀ * W.outerFactorMatrix *
    ((1 : Matrix (Fin (M (Fin.last L))) (Fin (M (Fin.last L))) ℝ) ⊗ₖ Sxx)

/-- Definitional expansion of `DeepLinearNet.reducedOuterHessian`. -/
theorem reducedOuterHessian_def (W : DeepLinearNet L M) (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ) :
    W.reducedOuterHessian Sxx = (W.outerFactorMatrix)ᵀ * W.outerFactorMatrix *
      ((1 : Matrix (Fin (M (Fin.last L))) (Fin (M (Fin.last L))) ℝ) ⊗ₖ Sxx) := by rfl

@[simp, grind =]
theorem reducedOuterHessian_apply (W : DeepLinearNet L M) (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ)
    (cd pq : Fin (M (Fin.last L)) × Fin (M 0)) :
    W.reducedOuterHessian Sxx cd pq =
      ((W.outerFactorMatrix)ᵀ * W.outerFactorMatrix *
        ((1 : Matrix (Fin (M (Fin.last L))) (Fin (M (Fin.last L))) ℝ) ⊗ₖ Sxx)) cd pq := by rfl

/-- **Gram identity for the outer-product factor matrix $A_o$**:
$A_o^\top A_o = \sum_{\ell=1}^L (W^{L:\ell+1} W^{\ell+1:L}) \otimes
(W^{1:\ell-1} W^{\ell-1:1})$. -/
theorem transpose_outerFactorMatrix_mul_self (W : DeepLinearNet L M) :
    (W.outerFactorMatrix)ᵀ * W.outerFactorMatrix =
      ∑ l : Fin L, (W.suffixChain l * W.suffixChainBwd l) ⊗ₖ
        (W.prefixChainBwd l * W.prefixChain l) := by
  have hsum : (W.outerFactorMatrix)ᵀ * W.outerFactorMatrix =
      ∑ l : Fin L, (W.outerFactorBlock l)ᵀ * W.outerFactorBlock l := by
    ext cd pq
    simp only [Matrix.mul_apply, Fintype.sum_sigma, Matrix.transpose_apply,
      outerFactorMatrix_apply, Matrix.sum_apply]
  rw [hsum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [W.transpose_outerFactorBlock l, W.outerFactorBlock_def l, ← Matrix.mul_kronecker_mul]

/-- **Summed Kronecker formula for the reduced outer-product matrix $\widetilde{H}_o$**:
$\widetilde{H}_o(\Sigma_{xx}) = \sum_{\ell=1}^L (W^{L:\ell+1} W^{\ell+1:L}) \otimes
(W^{1:\ell-1} W^{\ell-1:1} \Sigma_{xx})$. -/
theorem reducedOuterHessian_eq_sum (W : DeepLinearNet L M)
    (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ) :
    W.reducedOuterHessian Sxx =
      ∑ l : Fin L, (W.suffixChain l * W.suffixChainBwd l) ⊗ₖ
        (W.prefixChainBwd l * W.prefixChain l * Sxx) := by
  rw [W.reducedOuterHessian_def Sxx, W.transpose_outerFactorMatrix_mul_self, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- **Characteristic-polynomial relation between $H_o$ and $\widetilde{H}_o$**:
$X^{K d} \chi_{H_o}(X) = X^p \chi_{\widetilde{H}_o}(X)$. -/
theorem charpoly_outerHessian_mul_X_pow (W : DeepLinearNet L M)
    (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ) :
    X ^ (M (Fin.last L) * M 0) * (W.outerHessian Sxx).charpoly =
      X ^ totalParams L M * (W.reducedOuterHessian Sxx).charpoly := by
  let A := W.outerFactorMatrix *
    ((1 : Matrix (Fin (M (Fin.last L))) (Fin (M (Fin.last L))) ℝ) ⊗ₖ Sxx)
  let B := (W.outerFactorMatrix)ᵀ
  have hAB : A * B = W.outerHessian Sxx := (W.outerHessian_eq_outerFactorMatrix_mul Sxx).symm
  have hBA : B * A = W.reducedOuterHessian Sxx := by
    simp [A, B, W.reducedOuterHessian_def, Matrix.mul_assoc]
  simpa [hAB, hBA, card_paramIdx, totalParams_def] using Matrix.charpoly_mul_comm' A B

/-- Closed-form characteristic polynomial of $H_o$ in terms of $\widetilde{H}_o$
when $K d \le p$. -/
theorem charpoly_outerHessian_eq_of_le (W : DeepLinearNet L M)
    (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ) (hle : M (Fin.last L) * M 0 ≤ totalParams L M) :
    (W.outerHessian Sxx).charpoly =
      X ^ (totalParams L M - M (Fin.last L) * M 0) * (W.reducedOuterHessian Sxx).charpoly := by
  have hpow : totalParams L M = M (Fin.last L) * M 0 + (totalParams L M - M (Fin.last L) * M 0) :=
    (Nat.add_sub_of_le hle).symm
  have h := W.charpoly_outerHessian_mul_X_pow Sxx
  rw [hpow, pow_add, mul_assoc] at h
  exact mul_left_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) h

/-- Every nonzero scalar $\mu \ne 0$ has the same algebraic multiplicity in $H_o$ and
$\widetilde{H}_o$. -/
theorem rootMultiplicity_outerHessian_eq_reducedOuterHessian (W : DeepLinearNet L M)
    (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ) {μ : ℝ} (hμ : μ ≠ 0) :
    ((W.outerHessian Sxx).charpoly).rootMultiplicity μ =
      ((W.reducedOuterHessian Sxx).charpoly).rootMultiplicity μ := by
  have h := congrArg (fun p : ℝ[X] ↦ p.rootMultiplicity μ) (W.charpoly_outerHessian_mul_X_pow Sxx)
  simpa [rootMultiplicity_X_pow_mul_of_ne_zero _ _ hμ] using h

/-- **Nonzero eigenvalue equivalence between $H_o$ and $\widetilde{H}_o$**: for every $\mu \ne 0$,
$\mu \in \mathrm{spectrum}_{\mathbb{R}}(H_o) \iff
\mu \in \mathrm{spectrum}_{\mathbb{R}}(\widetilde{H}_o)$. -/
theorem mem_spectrum_outerHessian_iff_reducedOuterHessian (W : DeepLinearNet L M)
    (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ) {μ : ℝ} (hμ : μ ≠ 0) :
    μ ∈ spectrum ℝ (W.outerHessian Sxx) ↔ μ ∈ spectrum ℝ (W.reducedOuterHessian Sxx) := by
  rw [mem_spectrum_matrix_iff_pos_rootMultiplicity, mem_spectrum_matrix_iff_pos_rootMultiplicity,
    W.rootMultiplicity_outerHessian_eq_reducedOuterHessian Sxx hμ]

end DeepLinearNet

/-! ### 3. Repeated-eigenvalue plateaus for linear and nonlinear outer-product Hessians -/

/-- Parameter perturbation supported solely on the final layer `Fin.last L'` with rank-one weight
perturbation $\Delta W^L = u v^\top$. -/
def lastLayerRankOneParam {L' : ℕ} {M : Fin (L' + 2) → ℕ}
    (u : Fin (M (Fin.last (L' + 1))) → ℝ) (v : Fin (M (Fin.castSucc (Fin.last L'))) → ℝ) :
    ParamIdx (L' + 1) M → ℝ :=
  let uv : Matrix (Fin (M (Fin.last L').succ)) (Fin (M (Fin.castSucc (Fin.last L')))) ℝ :=
    Matrix.vecMulVec u v
  fun p ↦ if h : p.1 = Fin.last L' then vecRow uv (h ▸ p.2) else 0

/-- Definitional expansion of `lastLayerRankOneParam`. -/
theorem lastLayerRankOneParam_def {L' : ℕ} {M : Fin (L' + 2) → ℕ}
    (u : Fin (M (Fin.last (L' + 1))) → ℝ) (v : Fin (M (Fin.castSucc (Fin.last L'))) → ℝ) :
    lastLayerRankOneParam (M := M) u v =
      let uv : Matrix (Fin (M (Fin.last L').succ)) (Fin (M (Fin.castSucc (Fin.last L')))) ℝ :=
        Matrix.vecMulVec u v
      fun p ↦ if h : p.1 = Fin.last L' then vecRow uv (h ▸ p.2) else 0 := by rfl

@[simp, grind =]
theorem lastLayerRankOneParam_apply_last {L' : ℕ} {M : Fin (L' + 2) → ℕ}
    (u : Fin (M (Fin.last (L' + 1))) → ℝ) (v : Fin (M (Fin.castSucc (Fin.last L'))) → ℝ)
    (ci : Fin (M (Fin.last L').succ) × Fin (M (Fin.castSucc (Fin.last L')))) :
    lastLayerRankOneParam (M := M) u v ⟨Fin.last L', ci⟩ = u ci.1 * v ci.2 := by
  simp [lastLayerRankOneParam, Matrix.vecMulVec_apply]

@[simp, grind =]
theorem lastLayerRankOneParam_apply_of_ne {L' : ℕ} {M : Fin (L' + 2) → ℕ}
    (u : Fin (M (Fin.last (L' + 1))) → ℝ) (v : Fin (M (Fin.castSucc (Fin.last L'))) → ℝ)
    {k : Fin (L' + 1)} (hk : k ≠ Fin.last L')
    (ij : Fin (M k.succ) × Fin (M k.castSucc)) :
    lastLayerRankOneParam (M := M) u v ⟨k, ij⟩ = 0 := by
  simp [lastLayerRankOneParam, hk]

/-- **Master linear-output-layer plateau theorem**: if a parameter-space matrix `H` maps every
last-layer perturbation `lastLayerRankOneParam u v` with `(W_L)ᵀ *ᵥ u = 0` to
`lastLayerRankOneParam u (SigmaH *ᵥ v)`, then
`(SigmaH.charpoly) ^ (K - W_L.rank) ∣ H.charpoly`. -/
theorem charpoly_pow_dvd_of_lastLayer_invariant {L' : ℕ} {M : Fin (L' + 2) → ℕ}
    (H : Matrix (ParamIdx (L' + 1) M) (ParamIdx (L' + 1) M) ℝ)
    (W_L : Matrix (Fin (M (Fin.last L').succ)) (Fin (M (Fin.castSucc (Fin.last L')))) ℝ)
    (SigmaH : Matrix (Fin (M (Fin.castSucc (Fin.last L'))))
      (Fin (M (Fin.castSucc (Fin.last L')))) ℝ)
    (hH : ∀ (u : Fin (M (Fin.last (L' + 1))) → ℝ) (v : Fin (M (Fin.castSucc (Fin.last L'))) → ℝ),
      W_Lᵀ *ᵥ u = 0 → H *ᵥ lastLayerRankOneParam (M := M) u v =
        lastLayerRankOneParam (M := M) u (SigmaH *ᵥ v)) :
    SigmaH.charpoly ^ (M (Fin.last (L' + 1)) - W_L.rank) ∣ H.charpoly := by
  let W_L' : Matrix (Fin (M (Fin.last (L' + 1)))) (Fin (M (Fin.castSucc (Fin.last L')))) ℝ := W_L
  obtain ⟨U, hWU, hUinj⟩ := exists_ker_transpose_factor W_L'
  let E : Matrix (ParamIdx (L' + 1) M)
      (Fin (M (Fin.last (L' + 1)) - W_L'.rank) × Fin (M (Fin.castSucc (Fin.last L')))) ℝ :=
    Matrix.of fun p aj ↦ lastLayerRankOneParam (M := M) (fun c ↦ U c aj.1) (Pi.single aj.2 1) p
  have hEinj : Function.Injective E.mulVec := by
    intro z₁ z₂ hz
    ext ⟨a, j⟩
    have hj : (fun a' ↦ z₁ (a', j)) = fun a' ↦ z₂ (a', j) := hUinj (by
      ext c; let c' : Fin (M (Fin.last L').succ) := c
      simpa [E, c', Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.single_apply] using
        congr_fun hz ⟨Fin.last L', (c', j)⟩)
    exact congr_fun hj a
  have hHE : H * E = E *
      ((1 : Matrix (Fin (M (Fin.last (L' + 1)) - W_L'.rank))
        (Fin (M (Fin.last (L' + 1)) - W_L'.rank)) ℝ) ⊗ₖ SigmaH) := by
    ext p ⟨a, j⟩
    have hu : W_Lᵀ *ᵥ (fun c ↦ U c a) = 0 := by
      ext i; simpa [W_L', Matrix.mul_apply, Matrix.mulVec, dotProduct] using
        congr_fun (congr_fun hWU i) a
    have hcol : (H * E) p (a, j) =
        lastLayerRankOneParam (M := M) (fun c ↦ U c a) (SigmaH *ᵥ Pi.single j 1) p := by
      simpa [E, Matrix.mul_apply, Matrix.mulVec, dotProduct] using
        congr_fun (hH (fun c ↦ U c a) (Pi.single j 1) hu) p
    rw [hcol]
    rcases p with ⟨k, ij⟩
    rcases eq_or_ne k (Fin.last L') with rfl | hk
    · simp [E, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Pi.single_apply]
    · simp [E, hk, Matrix.mul_apply]
  have hdvd := charpoly_dvd_of_mul_eq_mul_of_injective hEinj hHE
  rwa [Matrix.charpoly_one_kronecker, Fintype.card_fin] at hdvd

namespace DeepLinearNet

variable {L' : ℕ} {M : Fin (L' + 2) → ℕ}

/-- Penultimate feature covariance matrix
$\Sigma_h = \mathbb{E}[F^{L-1:1}(x) F^{1:L-1}(x)] = W^{L-1:1} \Sigma_{xx} W^{1:L-1}$ of a deep
linear network of depth `L' + 1`. -/
def penultimateCov (W : DeepLinearNet (L' + 1) M) (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ) :
    Matrix (Fin (M (Fin.castSucc (Fin.last L')))) (Fin (M (Fin.castSucc (Fin.last L')))) ℝ :=
  W.prefixChain (Fin.last L') * Sxx * W.prefixChainBwd (Fin.last L')

/-- Definitional expansion of `DeepLinearNet.penultimateCov`. -/
theorem penultimateCov_def (W : DeepLinearNet (L' + 1) M)
    (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ) :
    W.penultimateCov Sxx =
      W.prefixChain (Fin.last L') * Sxx * W.prefixChainBwd (Fin.last L') := by rfl

@[simp, grind =]
theorem penultimateCov_apply (W : DeepLinearNet (L' + 1) M)
    (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ) (i j : Fin (M (Fin.castSucc (Fin.last L')))) :
    W.penultimateCov Sxx i j =
      (W.prefixChain (Fin.last L') * Sxx * W.prefixChainBwd (Fin.last L')) i j := by rfl

/-- Characteristic-polynomial identity relating the penultimate feature covariance
$W^{L-1:1} \Sigma_{xx} W^{1:L-1}$ and the final $\widetilde{H}_o$ summand factor
$W^{1:L-1} W^{L-1:1} \Sigma_{xx}$. -/
theorem charpoly_penultimateCov_mul_X_pow (W : DeepLinearNet (L' + 1) M)
    (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ) :
    X ^ M (Fin.castSucc (Fin.last L')) *
        (W.prefixChainBwd (Fin.last L') * W.prefixChain (Fin.last L') * Sxx).charpoly =
      X ^ M 0 * (W.penultimateCov Sxx).charpoly := by
  simpa [W.penultimateCov_def, Matrix.mul_assoc] using
    Matrix.charpoly_mul_comm' (W.prefixChainBwd (Fin.last L'))
      (W.prefixChain (Fin.last L') * Sxx)

private lemma suffixChain_last_apply (W : DeepLinearNet (L' + 1) M)
    (c : Fin (M (Fin.last (L' + 1)))) (c' : Fin (M (Fin.last L').succ)) :
    W.suffixChain (Fin.last L') c c' = if c.1 = c'.1 then 1 else 0 := by
  have hs : W.suffixChain (Fin.last L') =
      (1 : Matrix (Fin (M (Fin.last (L' + 1)))) (Fin (M (Fin.last (L' + 1)))) ℝ) :=
    W.weightChainFwd_self (Fin.last (L' + 1))
  simpa [Matrix.one_apply, Fin.ext_iff] using congr_fun (congr_fun hs c) ⟨c'.1, c'.2⟩

private lemma suffixChainBwd_last_apply (W : DeepLinearNet (L' + 1) M)
    (c' : Fin (M (Fin.last L').succ)) (c : Fin (M (Fin.last (L' + 1)))) :
    W.suffixChainBwd (Fin.last L') c' c = if c'.1 = c.1 then 1 else 0 := by
  rw [← W.transpose_suffixChain, Matrix.transpose_apply, W.suffixChain_last_apply]
  by_cases h : c'.1 = c.1 <;> simp [h, eq_comm]

private lemma suffixChainBwd_last_mulVec (W : DeepLinearNet (L' + 1) M)
    (u : Fin (M (Fin.last (L' + 1))) → ℝ) :
    W.suffixChainBwd (Fin.last L') *ᵥ u = fun c' ↦ u ⟨c'.1, c'.2⟩ := by
  ext c'
  simp only [Matrix.mulVec, dotProduct, W.suffixChainBwd_last_apply]
  rw [Finset.sum_eq_single ⟨c'.1, c'.2⟩]
  · simp
  · intro c _ hc; simp [Fin.ext_iff.not.mp hc.symm]
  · simp

private lemma suffixChainBwd_mulVec_eq_zero_of_lt (W : DeepLinearNet (L' + 1) M)
    {k : Fin (L' + 1)} (hk : k < Fin.last L')
    {u : Fin (M (Fin.last (L' + 1))) → ℝ}
    (hu : (W.weights (Fin.last L'))ᵀ *ᵥ u = 0) :
    W.suffixChainBwd k *ᵥ u = 0 := by
  have hsuf := W.suffixChain_eq_mul_of_lt hk
  have hbwd : W.suffixChainBwd k =
      (W.weightChainFwd (Fin.last L').castSucc k.succ hk)ᵀ *
        (W.weights (Fin.last L'))ᵀ * W.suffixChainBwd (Fin.last L') := by
    rw [← W.transpose_suffixChain, hsuf, Matrix.transpose_mul, Matrix.transpose_mul,
      W.transpose_suffixChain, Matrix.mul_assoc]
  rw [hbwd, ← Matrix.mulVec_mulVec, W.suffixChainBwd_last_mulVec, ← Matrix.mulVec_mulVec,
    show (fun c' : Fin (M (Fin.last L').succ) ↦ u ⟨c'.1, c'.2⟩) = u from rfl,
    hu, Matrix.mulVec_zero]

private lemma kronecker_mulVec_vecRow_vecMulVec {m₁ m₂ n₁ n₂ : Type*} [Fintype m₂] [Fintype n₂]
    (A : Matrix m₁ m₂ ℝ) (B : Matrix n₁ n₂ ℝ) (x : m₂ → ℝ) (y : n₂ → ℝ) :
    (A ⊗ₖ B) *ᵥ vecRow (Matrix.vecMulVec x y) = vecRow (Matrix.vecMulVec (A *ᵥ x) (B *ᵥ y)) := by
  have hmul : A * Matrix.vecMulVec x y * Bᵀ = Matrix.vecMulVec (A *ᵥ x) (B *ᵥ y) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [← hmul]
  simpa [Matrix.transpose_transpose] using (vecRow_mul_mul A (Matrix.vecMulVec x y) Bᵀ).symm

/-- **Action of $H_o$ on final-layer kernel perturbations**: for `(W^L)ᵀ u = 0`,
`W.outerHessian Sxx` preserves the support on layer `L` and acts on `v` by
`W.penultimateCov Sxx`. -/
theorem outerHessian_mulVec_lastLayerRankOneParam (W : DeepLinearNet (L' + 1) M)
    (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ)
    {u : Fin (M (Fin.last (L' + 1))) → ℝ} (hu : (W.weights (Fin.last L'))ᵀ *ᵥ u = 0)
    (v : Fin (M (Fin.castSucc (Fin.last L'))) → ℝ) :
    W.outerHessian Sxx *ᵥ lastLayerRankOneParam (M := M) u v =
      lastLayerRankOneParam (M := M) u (W.penultimateCov Sxx *ᵥ v) := by
  let u' : Fin (M (Fin.last L').succ) → ℝ := u
  ext ⟨k, ij⟩
  have hblk : (W.outerHessian Sxx *ᵥ lastLayerRankOneParam (M := M) u v) ⟨k, ij⟩ =
      (W.outerHessianBlock Sxx k (Fin.last L') *ᵥ vecRow (Matrix.vecMulVec u' v)) ij := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, outerHessian_apply]
    rw [Finset.sum_eq_single (Fin.last L')]
    · exact Finset.sum_congr rfl fun pq _ ↦ by
        simp [lastLayerRankOneParam_apply_last, u', Matrix.vecMulVec_apply]
    · intro l _ hl
      exact Finset.sum_eq_zero fun pq _ ↦ by simp [lastLayerRankOneParam_apply_of_ne u v hl]
    · simp
  have hsuf_mul : (W.suffixChainBwd k * W.suffixChain (Fin.last L')) *ᵥ u' =
      W.suffixChainBwd k *ᵥ u := by
    rw [← Matrix.mulVec_mulVec]; congr 1; ext c
    simp only [Matrix.mulVec, dotProduct, W.suffixChain_last_apply]
    rw [Finset.sum_eq_single ⟨c.1, c.2⟩]
    · simp [u']
    · intro c' _ hc'; simp [Fin.ext_iff.not.mp hc'.symm]
    · simp
  rw [hblk, W.outerHessianBlock_def, kronecker_mulVec_vecRow_vecMulVec, hsuf_mul]
  rcases eq_or_lt_of_le (Fin.le_last k) with rfl | hk
  · rw [W.suffixChainBwd_last_mulVec, ← W.penultimateCov_def]; simp [Matrix.vecMulVec_apply]
  · rw [W.suffixChainBwd_mulVec_eq_zero_of_lt hk hu, lastLayerRankOneParam_apply_of_ne u _ hk.ne]
    simp

/-- **Action of $\widetilde{H}_o$ on $\ker((W^L)^\top) \otimes \mathbb{R}^d$**: for
`(W^L)ᵀ u = 0`, all upstream summands $\ell < L$ vanish and $\widetilde{H}_o$ acts as
$I_K \otimes (W^{1:L-1} W^{L-1:1} \Sigma_{xx})$. -/
theorem reducedOuterHessian_mulVec_vecRow_vecMulVec (W : DeepLinearNet (L' + 1) M)
    (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ)
    {u : Fin (M (Fin.last (L' + 1))) → ℝ} (hu : (W.weights (Fin.last L'))ᵀ *ᵥ u = 0)
    (x : Fin (M 0) → ℝ) :
    W.reducedOuterHessian Sxx *ᵥ vecRow (Matrix.vecMulVec u x) =
      vecRow (Matrix.vecMulVec u
        ((W.prefixChainBwd (Fin.last L') * W.prefixChain (Fin.last L') * Sxx) *ᵥ x)) := by
  rw [W.reducedOuterHessian_eq_sum Sxx, Matrix.sum_mulVec, Finset.sum_eq_single (Fin.last L')]
  · have h1 : (W.suffixChain (Fin.last L') * W.suffixChainBwd (Fin.last L')) *ᵥ u = u := by
      rw [← Matrix.mulVec_mulVec, W.suffixChainBwd_last_mulVec]; ext c
      simp only [Matrix.mulVec, dotProduct, W.suffixChain_last_apply]
      rw [Finset.sum_eq_single ⟨c.1, c.2⟩]
      · simp
      · intro c' _ hc'; simp [Fin.ext_iff.not.mp hc'.symm]
      · simp
    rw [kronecker_mulVec_vecRow_vecMulVec, h1]
  · intro l _ hl
    have hlt : l < Fin.last L' := lt_of_le_of_ne (Fin.le_last l) hl
    rw [kronecker_mulVec_vecRow_vecMulVec, ← Matrix.mulVec_mulVec,
      W.suffixChainBwd_mulVec_eq_zero_of_lt hlt hu, Matrix.mulVec_zero]
    ext ⟨c, j⟩; simp
  · simp

/-- **Outer-product Hessian plateau divisibility**:
$\chi_{\Sigma_h}(X)^{K - \mathrm{rank}(W^L)} \mid \chi_{H_o}(X)$. -/
theorem charpoly_penultimateCov_pow_dvd_outerHessian (W : DeepLinearNet (L' + 1) M)
    (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ) :
    (W.penultimateCov Sxx).charpoly ^
        (M (Fin.last (L' + 1)) - (W.weights (Fin.last L')).rank) ∣
      (W.outerHessian Sxx).charpoly :=
  charpoly_pow_dvd_of_lastLayer_invariant (W.outerHessian Sxx) (W.weights (Fin.last L'))
    (W.penultimateCov Sxx) fun _ v hu ↦ W.outerHessian_mulVec_lastLayerRankOneParam Sxx hu v

/-- **Reduced outer-product Hessian plateau divisibility**:
$\chi_{W^{1:L-1} W^{L-1:1} \Sigma_{xx}}(X)^{K - \mathrm{rank}(W^L)} \mid
\chi_{\widetilde{H}_o}(X)$. -/
theorem charpoly_lastTerm_pow_dvd_reducedOuterHessian (W : DeepLinearNet (L' + 1) M)
    (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ) :
    (W.prefixChainBwd (Fin.last L') * W.prefixChain (Fin.last L') * Sxx).charpoly ^
        (M (Fin.last (L' + 1)) - (W.weights (Fin.last L')).rank) ∣
      (W.reducedOuterHessian Sxx).charpoly := by
  let B := W.prefixChainBwd (Fin.last L') * W.prefixChain (Fin.last L') * Sxx
  let W_L' : Matrix (Fin (M (Fin.last (L' + 1)))) (Fin (M (Fin.castSucc (Fin.last L')))) ℝ :=
    W.weights (Fin.last L')
  obtain ⟨U, hWU, hUinj⟩ := exists_ker_transpose_factor W_L'
  let E : Matrix (Fin (M (Fin.last (L' + 1))) × Fin (M 0))
      (Fin (M (Fin.last (L' + 1)) - W_L'.rank) × Fin (M 0)) ℝ :=
    U ⊗ₖ (1 : Matrix (Fin (M 0)) (Fin (M 0)) ℝ)
  have hEinj : Function.Injective E.mulVec := by
    intro z₁ z₂ hz; ext ⟨a, j⟩
    have hj : (fun a' ↦ z₁ (a', j)) = fun a' ↦ z₂ (a', j) := hUinj (by
      ext c
      simpa [E, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply] using
        congr_fun hz (c, j))
    exact congr_fun hj a
  have hHE : W.reducedOuterHessian Sxx * E = E *
      ((1 : Matrix (Fin (M (Fin.last (L' + 1)) - W_L'.rank))
        (Fin (M (Fin.last (L' + 1)) - W_L'.rank)) ℝ) ⊗ₖ B) := by
    ext ⟨c, j₁⟩ ⟨a, j₂⟩
    let ua : Fin (M (Fin.last (L' + 1))) → ℝ := fun c' ↦ U c' a
    have hu : (W.weights (Fin.last L'))ᵀ *ᵥ ua = 0 := by
      ext i; simpa [ua, W_L', Matrix.mul_apply, Matrix.mulVec, dotProduct] using
        congr_fun (congr_fun hWU i) a
    have hEcol : (fun cj ↦ E cj (a, j₂)) = vecRow (Matrix.vecMulVec ua (Pi.single j₂ 1)) := by
      ext ⟨c', j'⟩
      simp [ua, E, Matrix.vecMulVec_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
    calc (W.reducedOuterHessian Sxx * E) (c, j₁) (a, j₂)
        = (W.reducedOuterHessian Sxx *ᵥ fun cj ↦ E cj (a, j₂)) (c, j₁) := rfl
      _ = (W.reducedOuterHessian Sxx *ᵥ
            vecRow (Matrix.vecMulVec ua (Pi.single j₂ 1))) (c, j₁) := by rw [hEcol]
      _ = _ := by
          rw [W.reducedOuterHessian_mulVec_vecRow_vecMulVec Sxx hu]
          simp [ua, E, B, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.vecMulVec_apply,
            Matrix.one_apply]
  have hdvd := charpoly_dvd_of_mul_eq_mul_of_injective hEinj hHE
  rwa [Matrix.charpoly_one_kronecker, Fintype.card_fin] at hdvd

/-- **Repeated-eigenvalue multiplicity lower bound for $H_o$**: every root $\mu$ of
$\chi_{\Sigma_h}$ appears in $\chi_{H_o}$ with multiplicity at least
$(K - \mathrm{rank}(W^L)) \cdot \mathrm{mult}(\mu, \chi_{\Sigma_h})$. -/
theorem rootMultiplicity_outerHessian_ge_penultimateCov (W : DeepLinearNet (L' + 1) M)
    (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ) (μ : ℝ) :
    (M (Fin.last (L' + 1)) - (W.weights (Fin.last L')).rank) *
        ((W.penultimateCov Sxx).charpoly).rootMultiplicity μ ≤
      ((W.outerHessian Sxx).charpoly).rootMultiplicity μ :=
  rootMultiplicity_pow_le_of_dvd (W.charpoly_penultimateCov_pow_dvd_outerHessian Sxx)
    (W.outerHessian Sxx).charpoly_monic.ne_zero μ

/-- Dimension-only lower bound $(K - M_{L-1}) \cdot \mathrm{mult}(\mu, \chi_{\Sigma_h}) \le
\mathrm{mult}(\mu, \chi_{H_o})$. -/
theorem rootMultiplicity_outerHessian_ge_width_diff (W : DeepLinearNet (L' + 1) M)
    (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ) (μ : ℝ) :
    (M (Fin.last (L' + 1)) - M (Fin.castSucc (Fin.last L'))) *
        ((W.penultimateCov Sxx).charpoly).rootMultiplicity μ ≤
      ((W.outerHessian Sxx).charpoly).rootMultiplicity μ := by
  have hrk : (W.weights (Fin.last L')).rank ≤ M (Fin.castSucc (Fin.last L')) :=
    (W.weights (Fin.last L')).rank_le_width
  exact (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hrk _)).trans
    (W.rootMultiplicity_outerHessian_ge_penultimateCov Sxx μ)

/-- Under `W.HasMaximalLayerRank` and $M_{L-1} \le K$, $\chi_{\Sigma_h}(X)^{K - M_{L-1}}$
divides $\chi_{H_o}(X)$. -/
theorem HasMaximalLayerRank.charpoly_penultimateCov_pow_dvd_outerHessian
    {W : DeepLinearNet (L' + 1) M} (hW : W.HasMaximalLayerRank)
    (hMK : M (Fin.castSucc (Fin.last L')) ≤ M (Fin.last (L' + 1)))
    (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ) :
    (W.penultimateCov Sxx).charpoly ^
        (M (Fin.last (L' + 1)) - M (Fin.castSucc (Fin.last L'))) ∣
      (W.outerHessian Sxx).charpoly := by
  have hlast : M ((Fin.last L').succ) = M (Fin.last (L' + 1)) := rfl
  have hrk : (W.weights (Fin.last L')).rank = M (Fin.castSucc (Fin.last L')) := by
    rw [hW (Fin.last L'), hlast, min_eq_right hMK]
  simpa [hrk] using W.charpoly_penultimateCov_pow_dvd_outerHessian Sxx

/-- Whenever $K > M_{L-1}$, every eigenvalue of the penultimate feature covariance $\Sigma_h$
belongs to `spectrum ℝ (W.outerHessian Sxx)`. -/
theorem mem_spectrum_outerHessian_of_mem_spectrum_penultimateCov (W : DeepLinearNet (L' + 1) M)
    (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ)
    (hMK : M (Fin.castSucc (Fin.last L')) < M (Fin.last (L' + 1)))
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ (W.penultimateCov Sxx)) :
    μ ∈ spectrum ℝ (W.outerHessian Sxx) := by
  rw [mem_spectrum_matrix_iff_pos_rootMultiplicity] at hμ ⊢
  exact lt_of_lt_of_le (Nat.mul_pos (Nat.sub_pos_of_lt hMK) hμ)
    (W.rootMultiplicity_outerHessian_ge_width_diff Sxx μ)

end DeepLinearNet

namespace NonlinearDNN

/-- Empirical outer-product Hessian $H_o = \frac{1}{S} \sum_{s=1}^S J(x_s)^\top J(x_s)$ of a
general depth-`L` `NonlinearDNN` over dataset `X`. -/
noncomputable def empiricalOuterHessian {L S : ℕ} {M : Fin (L + 1) → ℕ}
    (N : NonlinearDNN L M) (X : Matrix (Fin (M 0)) (Fin S) ℝ) :
    Matrix (ParamIdx L M) (ParamIdx L M) ℝ :=
  (1 / (S : ℝ)) • ∑ s : Fin S,
    (N.nonlinearFullJacobian (fun j ↦ X j s))ᵀ * N.nonlinearFullJacobian (fun j ↦ X j s)

/-- Definitional expansion of `NonlinearDNN.empiricalOuterHessian`. -/
theorem empiricalOuterHessian_def {L S : ℕ} {M : Fin (L + 1) → ℕ}
    (N : NonlinearDNN L M) (X : Matrix (Fin (M 0)) (Fin S) ℝ) :
    N.empiricalOuterHessian X = (1 / (S : ℝ)) • ∑ s : Fin S,
      (N.nonlinearFullJacobian (fun j ↦ X j s))ᵀ *
        N.nonlinearFullJacobian (fun j ↦ X j s) := by rfl

@[simp, grind =]
theorem empiricalOuterHessian_apply {L S : ℕ} {M : Fin (L + 1) → ℕ}
    (N : NonlinearDNN L M) (X : Matrix (Fin (M 0)) (Fin S) ℝ) (p q : ParamIdx L M) :
    N.empiricalOuterHessian X p q = ((1 / (S : ℝ)) • ∑ s : Fin S,
      (N.nonlinearFullJacobian (fun j ↦ X j s))ᵀ *
        N.nonlinearFullJacobian (fun j ↦ X j s)) p q := by rfl

/-- Empirical penultimate post-activation covariance
$\Sigma_h = \frac{1}{S} \sum_{s=1}^S F^{L-1:1}(x_s) F^{L-1:1}(x_s)^\top$ of a depth-`L' + 1`
nonlinear network. -/
noncomputable def empiricalPenultimateCov {L' S : ℕ} {M : Fin (L' + 2) → ℕ}
    (N : NonlinearDNN (L' + 1) M) (X : Matrix (Fin (M 0)) (Fin S) ℝ) :
    Matrix (Fin (M (Fin.castSucc (Fin.last L')))) (Fin (M (Fin.castSucc (Fin.last L')))) ℝ :=
  (1 / (S : ℝ)) • ∑ s : Fin S,
    Matrix.vecMulVec (N.forwardAct (Fin.castSucc (Fin.last L')) (fun j ↦ X j s))
      (N.forwardAct (Fin.castSucc (Fin.last L')) (fun j ↦ X j s))

/-- Definitional expansion of `NonlinearDNN.empiricalPenultimateCov`. -/
theorem empiricalPenultimateCov_def {L' S : ℕ} {M : Fin (L' + 2) → ℕ}
    (N : NonlinearDNN (L' + 1) M) (X : Matrix (Fin (M 0)) (Fin S) ℝ) :
    N.empiricalPenultimateCov X = (1 / (S : ℝ)) • ∑ s : Fin S,
      Matrix.vecMulVec (N.forwardAct (Fin.castSucc (Fin.last L')) (fun j ↦ X j s))
        (N.forwardAct (Fin.castSucc (Fin.last L')) (fun j ↦ X j s)) := by rfl

@[simp, grind =]
theorem empiricalPenultimateCov_apply {L' S : ℕ} {M : Fin (L' + 2) → ℕ}
    (N : NonlinearDNN (L' + 1) M) (X : Matrix (Fin (M 0)) (Fin S) ℝ)
    (i j : Fin (M (Fin.castSucc (Fin.last L')))) :
    N.empiricalPenultimateCov X i j = ((1 / (S : ℝ)) • ∑ s : Fin S,
      Matrix.vecMulVec (N.forwardAct (Fin.castSucc (Fin.last L')) (fun j' ↦ X j' s))
        (N.forwardAct (Fin.castSucc (Fin.last L')) (fun j' ↦ X j' s))) i j := by rfl

/-- Population outer-product Hessian $H_o = \int J(x)^\top J(x)\,d\mu(x)$ of a general depth-`L`
`NonlinearDNN`. -/
noncomputable def populationOuterHessian {L : ℕ} {M : Fin (L + 1) → ℕ}
    (N : NonlinearDNN L M) (μ : Measure (Fin (M 0) → ℝ)) :
    Matrix (ParamIdx L M) (ParamIdx L M) ℝ :=
  ∫ x, (N.nonlinearFullJacobian x)ᵀ * N.nonlinearFullJacobian x ∂μ

/-- Definitional expansion of `NonlinearDNN.populationOuterHessian`. -/
theorem populationOuterHessian_def {L : ℕ} {M : Fin (L + 1) → ℕ}
    (N : NonlinearDNN L M) (μ : Measure (Fin (M 0) → ℝ)) :
    N.populationOuterHessian μ =
      ∫ x, (N.nonlinearFullJacobian x)ᵀ * N.nonlinearFullJacobian x ∂μ := by rfl

@[simp, grind =]
theorem populationOuterHessian_apply {L : ℕ} {M : Fin (L + 1) → ℕ}
    (N : NonlinearDNN L M) (μ : Measure (Fin (M 0) → ℝ)) (p q : ParamIdx L M) :
    N.populationOuterHessian μ p q =
      (∫ x, (N.nonlinearFullJacobian x)ᵀ * N.nonlinearFullJacobian x ∂μ) p q := by rfl

/-- Population penultimate post-activation covariance
$\Sigma_h = \int F^{L-1:1}(x) F^{L-1:1}(x)^\top\,d\mu(x)$. -/
noncomputable def populationPenultimateCov {L' : ℕ} {M : Fin (L' + 2) → ℕ}
    (N : NonlinearDNN (L' + 1) M) (μ : Measure (Fin (M 0) → ℝ)) :
    Matrix (Fin (M (Fin.castSucc (Fin.last L')))) (Fin (M (Fin.castSucc (Fin.last L')))) ℝ :=
  ∫ x, Matrix.vecMulVec (N.forwardAct (Fin.castSucc (Fin.last L')) x)
    (N.forwardAct (Fin.castSucc (Fin.last L')) x) ∂μ

/-- Definitional expansion of `NonlinearDNN.populationPenultimateCov`. -/
theorem populationPenultimateCov_def {L' : ℕ} {M : Fin (L' + 2) → ℕ}
    (N : NonlinearDNN (L' + 1) M) (μ : Measure (Fin (M 0) → ℝ)) :
    N.populationPenultimateCov μ =
      ∫ x, Matrix.vecMulVec (N.forwardAct (Fin.castSucc (Fin.last L')) x)
        (N.forwardAct (Fin.castSucc (Fin.last L')) x) ∂μ := by rfl

@[simp, grind =]
theorem populationPenultimateCov_apply {L' : ℕ} {M : Fin (L' + 2) → ℕ}
    (N : NonlinearDNN (L' + 1) M) (μ : Measure (Fin (M 0) → ℝ))
    (i j : Fin (M (Fin.castSucc (Fin.last L')))) :
    N.populationPenultimateCov μ i j =
      (∫ x, Matrix.vecMulVec (N.forwardAct (Fin.castSucc (Fin.last L')) x)
        (N.forwardAct (Fin.castSucc (Fin.last L')) x) ∂μ) i j := by rfl

/-- Identity output activation `N.act (Fin.last L') = id` with exact derivative implies
`N.actDeriv (Fin.last L') = fun _ ↦ 1`. -/
theorem actDeriv_last_eq_one_of_id {L' : ℕ} {M : Fin (L' + 2) → ℕ}
    (N : NonlinearDNN (L' + 1) M) (hid : N.act (Fin.last L') = id)
    (hderiv : ∀ z : ℝ, HasDerivAt (N.act (Fin.last L')) (N.actDeriv (Fin.last L') z) z) :
    N.actDeriv (Fin.last L') = fun _ ↦ 1 := by
  ext z; exact (hid ▸ hderiv z).unique (hasDerivAt_id z)

private lemma nonlinearFullJacobian_entry {L : ℕ} {M : Fin (L + 1) → ℕ}
    (N : NonlinearDNN L M) (x : Fin (M 0) → ℝ) (c : Fin (M (Fin.last L))) (p : ParamIdx L M) :
    N.nonlinearFullJacobian x c p = N.nonlinearLayerJacobian p.1 x c p.2 := rfl

private lemma actDerivDiag_last_eq_one {L' : ℕ} {M : Fin (L' + 2) → ℕ}
    (N : NonlinearDNN (L' + 1) M) (hlast : N.actDeriv (Fin.last L') = fun _ ↦ 1)
    (x : Fin (M 0) → ℝ) : N.actDerivDiag (Fin.last L') x = 1 := by
  have h : (fun i : Fin (M (Fin.last L').succ) ↦
      N.actDeriv (Fin.last L')
        ((N.weights (Fin.last L') *ᵥ N.forwardAct (Fin.last L').castSucc x) i)) = fun _ ↦ 1 := by
    rw [hlast]
  change Matrix.diagonal _ = 1; rw [h, Matrix.diagonal_one]

private lemma nonlinearLayerJacobian_last_apply {L' : ℕ} {M : Fin (L' + 2) → ℕ}
    (N : NonlinearDNN (L' + 1) M) (hlast : N.actDeriv (Fin.last L') = fun _ ↦ 1)
    (x : Fin (M 0) → ℝ) (c : Fin (M (Fin.last (L' + 1)))) (c' : Fin (M (Fin.last L').succ))
    (i : Fin (M (Fin.last L').castSucc)) :
    N.nonlinearLayerJacobian (Fin.last L') x c (c', i) =
      (if c.1 = c'.1 then 1 else 0) * N.forwardAct (Fin.last L').castSucc x i := by
  have hmul : ((N.jacobianLinearNet x).suffixChain (Fin.last L') * N.actDerivDiag (Fin.last L') x)
      c c' = if c.1 = c'.1 then 1 else 0 := by
    rw [N.actDerivDiag_last_eq_one hlast x, Matrix.mul_one,
      (N.jacobianLinearNet x).suffixChain_last_apply]
  exact congrArg (· * N.forwardAct (Fin.last L').castSucc x i) hmul

private lemma transpose_nonlinearLayerJacobian_mulVec_eq_zero_of_lt {L' : ℕ}
    {M : Fin (L' + 2) → ℕ} (N : NonlinearDNN (L' + 1) M)
    (hlast : N.actDeriv (Fin.last L') = fun _ ↦ 1) (x : Fin (M 0) → ℝ)
    {k : Fin (L' + 1)} (hk : k < Fin.last L') {u : Fin (M (Fin.last (L' + 1))) → ℝ}
    (hu : (N.weights (Fin.last L'))ᵀ *ᵥ u = 0) :
    (N.nonlinearLayerJacobian k x)ᵀ *ᵥ u = 0 := by
  have hwlast : (N.jacobianLinearNet x).weights (Fin.last L') = N.weights (Fin.last L') := by
    change N.actDerivDiag (Fin.last L') x * N.weights (Fin.last L') = N.weights (Fin.last L')
    rw [N.actDerivDiag_last_eq_one hlast x, Matrix.one_mul]
  have hbwd : (N.jacobianLinearNet x).suffixChainBwd k *ᵥ u = 0 :=
    (N.jacobianLinearNet x).suffixChainBwd_mulVec_eq_zero_of_lt hk (hwlast.symm ▸ hu)
  have hdot : ∀ w : Fin (M k.succ) × Fin (M k.castSucc) → ℝ,
      w ⬝ᵥ ((N.nonlinearLayerJacobian k x)ᵀ *ᵥ u) = 0 := by
    intro w
    let ΔWk := (vecRowLinearEquiv ℝ (Fin (M k.succ)) (Fin (M k.castSucc))).symm w
    have hw_eq : w = vecRow ΔWk := (vecRow_vecRowLinearEquiv_symm w).symm
    let y := N.actDerivDiag k x *ᵥ (ΔWk *ᵥ N.forwardAct k.castSucc x)
    calc w ⬝ᵥ ((N.nonlinearLayerJacobian k x)ᵀ *ᵥ u)
        = ((N.jacobianLinearNet x).suffixChain k *ᵥ y) ⬝ᵥ u := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hw_eq,
            N.nonlinearLayerJacobian_mulVec_vecRow, ← Matrix.mulVec_mulVec]
      _ = y ⬝ᵥ ((N.jacobianLinearNet x).suffixChainBwd k *ᵥ u) := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            DeepLinearNet.transpose_suffixChain, dotProduct_comm]
      _ = 0 := by rw [hbwd, dotProduct_zero]
  ext ij; simpa [dotProduct, Pi.single_apply] using hdot (Pi.single ij 1)

/-- **Single-sample nonlinear outer-product action on final-layer kernel perturbations**: when the
output layer has unit derivative (`hlast`), for any `(W^L)ᵀ u = 0` all upstream blocks vanish and
`J(x)ᵀ J(x)` acts on `v` by $F^{L-1:1}(x) F^{L-1:1}(x)^\top$. -/
theorem sampleOuter_mulVec_lastLayerRankOneParam {L' : ℕ} {M : Fin (L' + 2) → ℕ}
    (N : NonlinearDNN (L' + 1) M) (hlast : N.actDeriv (Fin.last L') = fun _ ↦ 1)
    (x : Fin (M 0) → ℝ)
    {u : Fin (M (Fin.last (L' + 1))) → ℝ} (hu : (N.weights (Fin.last L'))ᵀ *ᵥ u = 0)
    (v : Fin (M (Fin.castSucc (Fin.last L'))) → ℝ) :
    ((N.nonlinearFullJacobian x)ᵀ * N.nonlinearFullJacobian x) *ᵥ
        lastLayerRankOneParam (M := M) u v =
      lastLayerRankOneParam (M := M) u
        (Matrix.vecMulVec (N.forwardAct (Fin.castSucc (Fin.last L')) x)
          (N.forwardAct (Fin.castSucc (Fin.last L')) x) *ᵥ v) := by
  let h := N.forwardAct (Fin.castSucc (Fin.last L')) x
  let u' : Fin (M (Fin.last L').succ) → ℝ := u
  have hJ : N.nonlinearFullJacobian x *ᵥ lastLayerRankOneParam (M := M) u v = (v ⬝ᵥ h) • u := by
    ext c
    have hsum : (N.nonlinearFullJacobian x *ᵥ lastLayerRankOneParam (M := M) u v) c =
        (N.nonlinearLayerJacobian (Fin.last L') x *ᵥ vecRow (Matrix.vecMulVec u' v)) c := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, nonlinearFullJacobian_entry]
      rw [Finset.sum_eq_single (Fin.last L')]
      · exact Finset.sum_congr rfl fun pq _ ↦ by
          simp [lastLayerRankOneParam_apply_last, u', Matrix.vecMulVec_apply]
      · intro k _ hk
        exact Finset.sum_eq_zero fun pq _ ↦ by simp [lastLayerRankOneParam_apply_of_ne u v hk]
      · simp
    rw [hsum, N.nonlinearLayerJacobian_mulVec_vecRow, N.actDerivDiag_last_eq_one hlast x,
      Matrix.mul_one]
    simp only [Matrix.mulVec, dotProduct, (N.jacobianLinearNet x).suffixChain_last_apply,
      Matrix.vecMulVec_apply, h, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single ⟨c.1, c.2⟩, Finset.sum_mul]
    · simp only [↓reduceIte, one_mul, u']
      exact Finset.sum_congr rfl fun i _ ↦ by
        change u c * v i * h i = v i * h i * u c; ring
    · intro c' _ hc'; simp [Fin.ext_iff.not.mp hc'.symm]
    · simp
  rw [← Matrix.mulVec_mulVec, hJ, Matrix.mulVec_smul]
  ext ⟨k, ij⟩
  have hrow : ((N.nonlinearFullJacobian x)ᵀ *ᵥ u) ⟨k, ij⟩ =
      ((N.nonlinearLayerJacobian k x)ᵀ *ᵥ u) ij := rfl
  rcases eq_or_lt_of_le (Fin.le_last k) with rfl | hk
  · simp only [Pi.smul_apply, hrow, smul_eq_mul, lastLayerRankOneParam_apply_last]
    have hlast_tr : ((N.nonlinearLayerJacobian (Fin.last L') x)ᵀ *ᵥ u) ij = u ij.1 * h ij.2 := by
      change ∑ c : Fin (M (Fin.last (L' + 1))),
          N.nonlinearLayerJacobian (Fin.last L') x c ij * u c = u ij.1 * h ij.2
      rw [Finset.sum_eq_single ⟨ij.1.1, ij.1.2⟩]
      · rw [N.nonlinearLayerJacobian_last_apply hlast x ⟨ij.1.1, ij.1.2⟩ ij.1 ij.2]
        simp [h, mul_comm]
      · intro c _ hc
        rw [N.nonlinearLayerJacobian_last_apply hlast x c ij.1 ij.2]
        simp [Fin.ext_iff.not.mp hc]
      · simp
    rw [hlast_tr]
    simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, h, Finset.mul_sum, mul_assoc,
      mul_left_comm, mul_comm]
  · simp only [Pi.smul_apply, hrow, smul_eq_mul,
      N.transpose_nonlinearLayerJacobian_mulVec_eq_zero_of_lt hlast x hk hu, Pi.zero_apply,
      mul_zero, lastLayerRankOneParam_apply_of_ne u _ hk.ne]

/-- **Empirical plateau divisibility for general nonlinear networks with linear output layer**:
$\chi_{\Sigma_h}(X)^{K - \mathrm{rank}(W^L)} \mid \chi_{H_o}(X)$. -/
theorem charpoly_empiricalPenultimateCov_pow_dvd {L' S : ℕ} {M : Fin (L' + 2) → ℕ}
    (N : NonlinearDNN (L' + 1) M) (hlast : N.actDeriv (Fin.last L') = fun _ ↦ 1)
    (X : Matrix (Fin (M 0)) (Fin S) ℝ) :
    (N.empiricalPenultimateCov X).charpoly ^
        (M (Fin.last (L' + 1)) - (N.weights (Fin.last L')).rank) ∣
      (N.empiricalOuterHessian X).charpoly := by
  refine charpoly_pow_dvd_of_lastLayer_invariant
    (N.empiricalOuterHessian X) (N.weights (Fin.last L')) (N.empiricalPenultimateCov X)
    fun u v hu ↦ ?_
  rw [N.empiricalOuterHessian_def, N.empiricalPenultimateCov_def, Matrix.smul_mulVec,
    Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec]
  simp_rw [N.sampleOuter_mulVec_lastLayerRankOneParam hlast _ hu v]
  ext ⟨k, ij⟩
  rcases eq_or_ne k (Fin.last L') with rfl | hk
  · simp [Finset.sum_apply, Finset.mul_sum, mul_left_comm]
  · simp [hk, Finset.sum_apply]

/-- **Empirical eigenvalue multiplicity lower bound for `NonlinearDNN`**. -/
theorem rootMultiplicity_empiricalOuterHessian_ge {L' S : ℕ} {M : Fin (L' + 2) → ℕ}
    (N : NonlinearDNN (L' + 1) M) (hlast : N.actDeriv (Fin.last L') = fun _ ↦ 1)
    (X : Matrix (Fin (M 0)) (Fin S) ℝ) (t : ℝ) :
    (M (Fin.last (L' + 1)) - (N.weights (Fin.last L')).rank) *
        ((N.empiricalPenultimateCov X).charpoly).rootMultiplicity t ≤
      ((N.empiricalOuterHessian X).charpoly).rootMultiplicity t :=
  rootMultiplicity_pow_le_of_dvd (N.charpoly_empiricalPenultimateCov_pow_dvd hlast X)
    (N.empiricalOuterHessian X).charpoly_monic.ne_zero t

private lemma matrix_integral_eq_of_pi {α m n : Type*} [MeasurableSpace α] [Fintype m] [Fintype n]
    (μ : Measure α) (A : α → Matrix m n ℝ) :
    ∫ x, A x ∂μ = Matrix.of (∫ x, (fun i j ↦ A x i j) ∂μ) := by
  ext i j
  exact (congr_fun (congr_fun (((Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv :
    (m → n → ℝ) ≃L[ℝ] Matrix m n ℝ).integral_comp_comm (fun x i' j' ↦ A x i' j')) i) j).symm

/-- **Population plateau divisibility for general nonlinear networks with linear output layer**:
under entrywise integrability of $x \mapsto J(x)^\top J(x)$,
$\chi_{\Sigma_h}(X)^{K - \mathrm{rank}(W^L)} \mid \chi_{H_o}(X)$. -/
theorem charpoly_populationPenultimateCov_pow_dvd {L' : ℕ} {M : Fin (L' + 2) → ℕ}
    (N : NonlinearDNN (L' + 1) M) (hlast : N.actDeriv (Fin.last L') = fun _ ↦ 1)
    (μ : Measure (Fin (M 0) → ℝ))
    (hInt : ∀ p q, Integrable (fun x ↦
      ((N.nonlinearFullJacobian x)ᵀ * N.nonlinearFullJacobian x) p q) μ) :
    (N.populationPenultimateCov μ).charpoly ^
        (M (Fin.last (L' + 1)) - (N.weights (Fin.last L')).rank) ∣
      (N.populationOuterHessian μ).charpoly := by
  classical
  rcases Nat.eq_zero_or_pos (M (Fin.last (L' + 1))) with hK0 | hKpos
  · simp [hK0]
  let P := ParamIdx (L' + 1) M
  let m := M (Fin.castSucc (Fin.last L'))
  let A : (Fin (M 0) → ℝ) → P → P → ℝ :=
    fun x p q ↦ ((N.nonlinearFullJacobian x)ᵀ * N.nonlinearFullJacobian x) p q
  let C : (Fin (M 0) → ℝ) → Fin m → Fin m → ℝ :=
    fun x i j ↦ Matrix.vecMulVec (N.forwardAct (Fin.castSucc (Fin.last L')) x)
      (N.forwardAct (Fin.castSucc (Fin.last L')) x) i j
  have hIntA : Integrable A μ := Integrable.of_eval fun p ↦ Integrable.of_eval (hInt p)
  have hCA : ∀ i j : Fin m, (fun x ↦ C x i j) =
      fun x ↦ A x ⟨Fin.last L', (⟨0, hKpos⟩, i)⟩ ⟨Fin.last L', (⟨0, hKpos⟩, j)⟩ := by
    intro i j; ext x
    let c₀ : Fin (M (Fin.last L').succ) := ⟨0, hKpos⟩
    change C x i j = ∑ c : Fin (M (Fin.last (L' + 1))),
      N.nonlinearLayerJacobian (Fin.last L') x c (c₀, i) *
        N.nonlinearLayerJacobian (Fin.last L') x c (c₀, j)
    rw [Finset.sum_eq_single ⟨0, hKpos⟩]
    · rw [N.nonlinearLayerJacobian_last_apply hlast x ⟨0, hKpos⟩ c₀ i,
        N.nonlinearLayerJacobian_last_apply hlast x ⟨0, hKpos⟩ c₀ j]
      simp [C, c₀, Matrix.vecMulVec_apply]
    · intro c _ hc
      rw [N.nonlinearLayerJacobian_last_apply hlast x c c₀ i]; simp [c₀, Fin.ext_iff.not.mp hc]
    · simp
  have hIntC : Integrable C μ :=
    Integrable.of_eval fun i ↦ Integrable.of_eval fun j ↦ by rw [hCA i j]; exact hInt _ _
  refine charpoly_pow_dvd_of_lastLayer_invariant
    (N.populationOuterHessian μ) (N.weights (Fin.last L')) (N.populationPenultimateCov μ)
    fun u v hu ↦ ?_
  let z := lastLayerRankOneParam (M := M) u v
  let L_H : (P → P → ℝ) →L[ℝ] (P → ℝ) :=
    ({ toFun := fun B ↦ Matrix.of B *ᵥ z
       map_add' := fun B₁ B₂ ↦ Matrix.add_mulVec _ _ z
       map_smul' := fun c B ↦ Matrix.smul_mulVec c _ z } :
      (P → P → ℝ) →ₗ[ℝ] (P → ℝ)).toContinuousLinearMap
  let L_emb : (Fin m → Fin m → ℝ) →L[ℝ] (P → ℝ) :=
    ({ toFun := fun D ↦ lastLayerRankOneParam (M := M) u (Matrix.of D *ᵥ v)
       map_add' := fun D₁ D₂ ↦ by
         ext ⟨k, ij⟩; rcases eq_or_ne k (Fin.last L') with rfl | hk
         · simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib, add_mul, mul_add]
         · simp [hk]
       map_smul' := fun c D ↦ by
         ext ⟨k, ij⟩; rcases eq_or_ne k (Fin.last L') with rfl | hk
         · simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc, mul_left_comm]
         · simp [hk] } :
      (Fin m → Fin m → ℝ) →ₗ[ℝ] (P → ℝ)).toContinuousLinearMap
  rw [N.populationOuterHessian_def, matrix_integral_eq_of_pi, N.populationPenultimateCov_def,
    matrix_integral_eq_of_pi]
  change L_H (∫ x, A x ∂μ) = L_emb (∫ x, C x ∂μ)
  rw [← L_H.integral_comp_comm hIntA, ← L_emb.integral_comp_comm hIntC]
  exact congrArg (fun f ↦ ∫ x, f x ∂μ)
    (funext fun x ↦ N.sampleOuter_mulVec_lastLayerRankOneParam hlast x hu v)

/-- **Population eigenvalue multiplicity lower bound for `NonlinearDNN`**. -/
theorem rootMultiplicity_populationOuterHessian_ge {L' : ℕ} {M : Fin (L' + 2) → ℕ}
    (N : NonlinearDNN (L' + 1) M) (hlast : N.actDeriv (Fin.last L') = fun _ ↦ 1)
    (μ : Measure (Fin (M 0) → ℝ))
    (hInt : ∀ p q, Integrable (fun x ↦
      ((N.nonlinearFullJacobian x)ᵀ * N.nonlinearFullJacobian x) p q) μ) (t : ℝ) :
    (M (Fin.last (L' + 1)) - (N.weights (Fin.last L')).rank) *
        ((N.populationPenultimateCov μ).charpoly).rootMultiplicity t ≤
      ((N.populationOuterHessian μ).charpoly).rootMultiplicity t :=
  rootMultiplicity_pow_le_of_dvd (N.charpoly_populationPenultimateCov_pow_dvd hlast μ hInt)
    (N.populationOuterHessian μ).charpoly_monic.ne_zero t

end NonlinearDNN

/-! ### 4. Spectrum of the functional Hessian for $1$-hidden-layer linear networks -/

namespace DeepLinearNet

/-- For any depth `L`, the non-transposed functional Hessian `W.functionalHessian Ω` is
symmetric. -/
theorem isSymm_functionalHessian {L : ℕ} {M : Fin (L + 1) → ℕ} (W : DeepLinearNet L M)
    (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) : (W.functionalHessian Ω).IsSymm := by
  rw [W.functionalHessian_eq_submatrix_transFunctionalHessian Ω]
  ext ⟨k, i, j⟩ ⟨l, p, q⟩
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Equiv.refl_apply,
    paramToTransParamEquiv_apply]
  change W.transFunctionalHessianBlock Ω l k (p, q) (j, i) =
    W.transFunctionalHessianBlock Ω k l (i, j) (q, p)
  rcases lt_trichotomy k l with hkl | rfl | hlk
  · rw [W.transFunctionalHessianBlock_of_gt Ω hkl, W.transFunctionalHessianBlock_of_lt Ω hkl]
    have h : (W.suffixChainBwd l * Ω * W.prefixChainBwd k)ᵀ =
        W.prefixChain k * Ωᵀ * W.suffixChain l := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, ← W.transpose_prefixChain,
        ← W.transpose_suffixChain, Matrix.transpose_transpose, Matrix.transpose_transpose,
        Matrix.mul_assoc]
    simp only [Matrix.kroneckerMap_apply, ← W.transpose_weightChainFwd, Matrix.transpose_apply]
    rw [show (W.suffixChainBwd l * Ω * W.prefixChainBwd k) p j = _ from
      congr_fun (congr_fun h j) p, mul_comm]
  · simp
  · rw [W.transFunctionalHessianBlock_of_lt Ω hlk, W.transFunctionalHessianBlock_of_gt Ω hlk]
    have h : (W.suffixChainBwd k * Ω * W.prefixChainBwd l)ᵀ =
        W.prefixChain l * Ωᵀ * W.suffixChain k := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, ← W.transpose_prefixChain,
        ← W.transpose_suffixChain, Matrix.transpose_transpose, Matrix.transpose_transpose,
        Matrix.mul_assoc]
    simp only [Matrix.kroneckerMap_apply, ← W.transpose_weightChainFwd, Matrix.transpose_apply]
    rw [show (W.suffixChainBwd k * Ω * W.prefixChainBwd l) i q = _ from
      congr_fun (congr_fun h q) i, mul_comm]

/-- When `Sxx` is symmetric, the full loss Hessian `W.lossHessian Sxx Ω` is symmetric. -/
theorem isSymm_lossHessian {L : ℕ} {M : Fin (L + 1) → ℕ} (W : DeepLinearNet L M)
    {Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ} (hS : Sxx.IsSymm)
    (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) : (W.lossHessian Sxx Ω).IsSymm := by
  rw [W.lossHessian_def]
  exact (W.isSymm_outerHessian hS).add (W.isSymm_functionalHessian Ω)

end DeepLinearNet

/-- Canonical block anti-diagonal model
$\begin{pmatrix} 0 & \Omega \otimes I_M \\ \Omega^\top \otimes I_M & 0 \end{pmatrix}$ of the
$1$-hidden-layer functional Hessian. -/
def twoLayerFuncModel {d M K : ℕ} (Ω : Matrix (Fin K) (Fin d) ℝ) :
    Matrix ((Fin K × Fin M) ⊕ (Fin d × Fin M)) ((Fin K × Fin M) ⊕ (Fin d × Fin M)) ℝ :=
  Matrix.fromBlocks 0 (Ω ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ))
    (Ωᵀ ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ)) 0

/-- Definitional expansion of `twoLayerFuncModel`. -/
theorem twoLayerFuncModel_def {d M K : ℕ} (Ω : Matrix (Fin K) (Fin d) ℝ) :
    twoLayerFuncModel (M := M) Ω =
      Matrix.fromBlocks 0 (Ω ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ))
        (Ωᵀ ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ)) 0 := by rfl

@[simp, grind =]
theorem twoLayerFuncModel_apply_inl_inl {d M K : ℕ} (Ω : Matrix (Fin K) (Fin d) ℝ)
    (ci₁ ci₂ : Fin K × Fin M) :
    twoLayerFuncModel (M := M) Ω (Sum.inl ci₁) (Sum.inl ci₂) = 0 := by rfl

@[simp, grind =]
theorem twoLayerFuncModel_apply_inl_inr {d M K : ℕ} (Ω : Matrix (Fin K) (Fin d) ℝ)
    (ci : Fin K × Fin M) (ji : Fin d × Fin M) :
    twoLayerFuncModel (M := M) Ω (Sum.inl ci) (Sum.inr ji) =
      (Ω ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ)) ci ji := by rfl

@[simp, grind =]
theorem twoLayerFuncModel_apply_inr_inl {d M K : ℕ} (Ω : Matrix (Fin K) (Fin d) ℝ)
    (ji : Fin d × Fin M) (ci : Fin K × Fin M) :
    twoLayerFuncModel (M := M) Ω (Sum.inr ji) (Sum.inl ci) =
      (Ωᵀ ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ)) ji ci := by rfl

@[simp, grind =]
theorem twoLayerFuncModel_apply_inr_inr {d M K : ℕ} (Ω : Matrix (Fin K) (Fin d) ℝ)
    (ji₁ ji₂ : Fin d × Fin M) :
    twoLayerFuncModel (M := M) Ω (Sum.inr ji₁) (Sum.inr ji₂) = 0 := by rfl

/-- Parameter index permutation `((Fin K × Fin M) ⊕ (Fin d × Fin M)) ≃ ParamIdx 2 ![d, M, K]`
placing layer-$2$ row-wise coordinates before column-wise layer-$1$ coordinates. -/
def twoLayerFuncParamEquiv (d M K : ℕ) :
    ((Fin K × Fin M) ⊕ (Fin d × Fin M)) ≃ ParamIdx 2 ![d, M, K] where
  toFun | Sum.inl ci => ⟨1, ci⟩ | Sum.inr ji => ⟨0, ji.swap⟩
  invFun | ⟨⟨0, _⟩, ij⟩ => Sum.inr ij.swap | ⟨⟨1, _⟩, ci⟩ => Sum.inl ci
  left_inv | Sum.inl _ => rfl | Sum.inr _ => rfl
  right_inv | ⟨⟨0, _⟩, _⟩ => rfl | ⟨⟨1, _⟩, _⟩ => rfl

@[simp, grind =]
theorem twoLayerFuncParamEquiv_apply_inl (d M K : ℕ) (ci : Fin K × Fin M) :
    twoLayerFuncParamEquiv d M K (Sum.inl ci) = ⟨1, ci⟩ := by rfl

@[simp, grind =]
theorem twoLayerFuncParamEquiv_apply_inr (d M K : ℕ) (ji : Fin d × Fin M) :
    twoLayerFuncParamEquiv d M K (Sum.inr ji) = ⟨0, ji.swap⟩ := by rfl

@[simp, grind =]
theorem twoLayerFuncParamEquiv_symm_zero (d M K : ℕ) (ij : Fin M × Fin d) :
    (twoLayerFuncParamEquiv d M K).symm ⟨0, ij⟩ = Sum.inr ij.swap := by rfl

@[simp, grind =]
theorem twoLayerFuncParamEquiv_symm_one (d M K : ℕ) (ci : Fin K × Fin M) :
    (twoLayerFuncParamEquiv d M K).symm ⟨1, ci⟩ = Sum.inl ci := by rfl

private lemma rootMultiplicity_comp_X_sq (p : ℝ[X]) {t : ℝ} (ht : t ≠ 0) :
    (p.comp (X ^ 2)).rootMultiplicity t = p.rootMultiplicity (t ^ 2) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  obtain ⟨q, hpq, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp (t ^ 2)
  set k := p.rootMultiplicity (t ^ 2)
  have hq_eval : q.eval (t ^ 2) ≠ 0 := fun h0 ↦ hndvd (Polynomial.dvd_iff_isRoot.mpr h0)
  have hcomp : p.comp (X ^ 2) = (X - C t) ^ k * ((X + C t) ^ k * q.comp (X ^ 2)) := by
    have hsq : (X : ℝ[X]) ^ 2 - C (t ^ 2) = (X - C t) * (X + C t) := by rw [map_pow]; ring
    calc p.comp (X ^ 2)
        = ((X ^ 2 - C (t ^ 2)) ^ k) * q.comp (X ^ 2) := by
          rw [hpq]; simp [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp]
      _ = (X - C t) ^ k * ((X + C t) ^ k * q.comp (X ^ 2)) := by rw [hsq, mul_pow, mul_assoc]
  set r := (X + C t) ^ k * q.comp (X ^ 2)
  have hr_eval : r.eval t ≠ 0 := by
    have h2t : t + t ≠ 0 := fun h0 ↦ ht (by linarith)
    simpa [r, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_comp] using
      mul_ne_zero (pow_ne_zero k h2t) hq_eval
  have hr_ne : r ≠ 0 := fun h0 ↦ hr_eval (by simp [h0])
  rw [hcomp, mul_comm, Polynomial.rootMultiplicity_mul_X_sub_C_pow hr_ne,
    Polynomial.rootMultiplicity_eq_zero hr_eval, zero_add]

namespace DeepLinearNet

/-- **Permutation similarity of the $2$-layer functional Hessian to `twoLayerFuncModel Ω`**. -/
theorem functionalHessian_two_submatrix_eq {d M K : ℕ} (W : DeepLinearNet 2 ![d, M, K])
    (Ω : Matrix (Fin K) (Fin d) ℝ) :
    (W.functionalHessian Ω).submatrix (twoLayerFuncParamEquiv d M K)
        (twoLayerFuncParamEquiv d M K) =
      twoLayerFuncModel (M := M) Ω := by
  let Ω' : Matrix (Fin (![d, M, K] (Fin.last 2))) (Fin (![d, M, K] 0)) ℝ := Ω
  have hpre0 : ∀ a (b : Fin (![d, M, K] 0)),
      W.prefixChain 0 a b = if a.1 = b.1 then 1 else 0 := by
    intro a b
    have h1 := congr_fun (congr_fun (W.weightChainFwd_self 0) ⟨a.1, a.2⟩) b
    change W.weightChainFwd 0 0 le_rfl ⟨a.1, a.2⟩ b = _
    rw [h1, Matrix.one_apply]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd (congrArg Fin.val h₁) h₂
    · exact absurd (Fin.ext h₂) h₁
    · rfl
  have hpreB0 : ∀ (a : Fin (![d, M, K] 0)) b, W.prefixChainBwd 0 a b =
      if a.1 = b.1 then 1 else 0 := by
    intro a b; rw [← W.transpose_prefixChain, Matrix.transpose_apply, hpre0]
    by_cases h : a.1 = b.1 <;> simp [h, eq_comm]
  rw [W.functionalHessian_eq_submatrix_transFunctionalHessian Ω]
  ext (⟨c₁, i₁⟩ | ⟨j₁, i₁⟩) (⟨c₂, i₂⟩ | ⟨j₂, i₂⟩)
  · exact congr_fun (congr_fun (W.transFunctionalHessianBlock_self Ω' 1) (c₁, i₁)) (i₂, c₂)
  · let c₁' : Fin (![d, M, K] (Fin.last 1).succ) := c₁
    let j₂' : Fin (![d, M, K] (0 : Fin 2).castSucc) := j₂
    change W.transFunctionalHessianBlock Ω' (Fin.last 1) 0 (c₁', i₁) (j₂', i₂) =
      (Ω ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ)) (c₁, i₁) (j₂, i₂)
    rw [W.transFunctionalHessianBlock_of_gt Ω' (by decide : (0 : Fin 2) < Fin.last 1)]
    have hmid : W.weightChainFwd (Fin.last 1).castSucc (0 : Fin 2).succ (by decide) i₁ i₂ =
        (1 : Matrix (Fin M) (Fin M) ℝ) i₁ i₂ :=
      congr_fun (congr_fun (W.weightChainFwd_self 1) i₁) i₂
    have hentry :
        (W.suffixChainBwd (Fin.last 1) * Ω' * W.prefixChainBwd 0) c₁' j₂' = Ω c₁ j₂ := by
      simp only [Matrix.mul_apply, W.suffixChainBwd_last_apply, hpreB0]
      rw [Finset.sum_eq_single ⟨j₂'.1, j₂'.2⟩]
      · rw [Finset.sum_eq_single ⟨c₁'.1, c₁'.2⟩]
        · simp [Ω', c₁', j₂']
        · intro c _ hc; have hne : c₁'.1 ≠ c.1 := fun h ↦ hc (Fin.ext h.symm); simp [hne]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      · intro j _ hj; have hne : j.1 ≠ j₂'.1 := fun h ↦ hj (Fin.ext h); simp [hne]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    simp only [Matrix.kroneckerMap_apply]; rw [hentry, hmid]
  · let j₁' : Fin (![d, M, K] (0 : Fin 2).castSucc) := j₁
    let c₂' : Fin (![d, M, K] (Fin.last 1).succ) := c₂
    change W.transFunctionalHessianBlock Ω' 0 (Fin.last 1) (i₁, j₁') (i₂, c₂') =
      (Ωᵀ ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ)) (j₁, i₁) (c₂, i₂)
    rw [W.transFunctionalHessianBlock_of_lt Ω' (by decide : (0 : Fin 2) < Fin.last 1)]
    have hmid : W.weightChainBwd (0 : Fin 2).succ (Fin.last 1).castSucc (by decide) i₁ i₂ =
        (1 : Matrix (Fin M) (Fin M) ℝ) i₁ i₂ :=
      congr_fun (congr_fun (W.weightChainBwd_self 1) i₁) i₂
    have hentry : (W.prefixChain 0 * Ω'ᵀ * W.suffixChain (Fin.last 1)) j₁' c₂' = Ω c₂ j₁ := by
      simp only [Matrix.mul_apply, hpre0, W.suffixChain_last_apply, Matrix.transpose_apply]
      rw [Finset.sum_eq_single ⟨c₂'.1, c₂'.2⟩]
      · rw [Finset.sum_eq_single ⟨j₁'.1, j₁'.2⟩]
        · simp [Ω', j₁', c₂']
        · intro j _ hj; have hne : j₁'.1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm); simp [hne]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      · intro c _ hc; have hne : c.1 ≠ c₂'.1 := fun h ↦ hc (Fin.ext h); simp [hne]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    simp only [Matrix.kroneckerMap_apply, Matrix.transpose_apply]
    rw [hmid, hentry, mul_comm]
  · exact congr_fun (congr_fun (W.transFunctionalHessianBlock_self Ω' 0) (i₁, j₁)) (j₂, i₂)

/-- The characteristic polynomial of `W.functionalHessian Ω` equals
`(twoLayerFuncModel Ω).charpoly`. -/
theorem charpoly_functionalHessian_two_eq {d M K : ℕ} (W : DeepLinearNet 2 ![d, M, K])
    (Ω : Matrix (Fin K) (Fin d) ℝ) :
    (W.functionalHessian Ω).charpoly = (twoLayerFuncModel (M := M) Ω).charpoly := by
  rw [← W.functionalHessian_two_submatrix_eq Ω]
  exact (Matrix.charpoly_reindex (twoLayerFuncParamEquiv d M K).symm (W.functionalHessian Ω)).symm

private lemma mul_det_scalar_sub_twoLayerFuncModel {d M K : ℕ} (Ω : Matrix (Fin K) (Fin d) ℝ)
    {t : ℝ} (ht : t ≠ 0) :
    t ^ (d * M) * (Matrix.scalar _ t - twoLayerFuncModel (M := M) Ω).det =
      t ^ (K * M) *
        (Matrix.scalar _ (t ^ 2) - (Ωᵀ * Ω) ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ)).det := by
  let A : Matrix (Fin K × Fin M) (Fin K × Fin M) ℝ := t • 1
  let B : Matrix (Fin K × Fin M) (Fin d × Fin M) ℝ := -(Ω ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ))
  let C : Matrix (Fin d × Fin M) (Fin K × Fin M) ℝ := -(Ωᵀ ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ))
  let D : Matrix (Fin d × Fin M) (Fin d × Fin M) ℝ := t • 1
  have hblk : Matrix.scalar _ t - twoLayerFuncModel (M := M) Ω = Matrix.fromBlocks A B C D := by
    ext (ci₁ | ji₁) (ci₂ | ji₂) <;>
      simp [A, B, C, D, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  let invA : Invertible A :=
    ⟨t⁻¹ • 1, by simp [A, smul_smul, mul_inv_cancel₀ ht],
      by simp [A, smul_smul, inv_mul_cancel₀ ht]⟩
  have hdet := Matrix.det_fromBlocks₁₁ A B C D
  have hinvA : ⅟A = t⁻¹ • 1 := rfl
  have hschur : D - C * ⅟A * B =
      t⁻¹ • (Matrix.scalar _ (t ^ 2) - (Ωᵀ * Ω) ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ)) := by
    rw [hinvA]
    have hCB : (Ωᵀ ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ)) * (Ω ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ)) =
        (Ωᵀ * Ω) ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ) := by rw [← Matrix.mul_kronecker_mul, mul_one]
    have ht1 : t⁻¹ * t ^ 2 = t := by rw [sq, ← mul_assoc, inv_mul_cancel₀ ht, one_mul]
    ext ji₁ ji₂
    simp only [B, C, D, Matrix.sub_apply, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hCB, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Matrix.scalar_apply, Matrix.diagonal_apply]
    by_cases h : ji₁ = ji₂ <;> simp [h, mul_sub, ht1]
  rw [hblk, hdet, hschur, Matrix.det_smul, Matrix.det_smul, Matrix.det_one]
  simp only [Fintype.card_prod, Fintype.card_fin, mul_one]
  calc t ^ (d * M) * (t ^ (K * M) * (t⁻¹ ^ (d * M) *
        (Matrix.scalar (Fin d × Fin M) (t ^ 2) - (Ωᵀ * Ω) ⊗ₖ 1).det))
      = t ^ (K * M) * ((t * t⁻¹) ^ (d * M) *
          (Matrix.scalar (Fin d × Fin M) (t ^ 2) - (Ωᵀ * Ω) ⊗ₖ 1).det) := by rw [mul_pow]; ring
    _ = t ^ (K * M) *
          (Matrix.scalar (Fin d × Fin M) (t ^ 2) - (Ωᵀ * Ω) ⊗ₖ 1).det := by
          rw [mul_inv_cancel₀ ht, one_pow, one_mul]

/-- **Repaired Schur-complement determinant formula for $\det(H_f - t I_p)$** ($t \ne 0$):
$t^{d M} \det(H_f - t I_p) = (-t)^{K M} \det(-t^2 I_{d M} + (\Omega^\top \Omega) \otimes I_M)$. -/
theorem mul_det_functionalHessian_two_sub_smul {d M K : ℕ} (W : DeepLinearNet 2 ![d, M, K])
    (Ω : Matrix (Fin K) (Fin d) ℝ) {t : ℝ} (ht : t ≠ 0) :
    t ^ (d * M) * (W.functionalHessian Ω - t • 1).det =
      (-t) ^ (K * M) *
        (-(t ^ 2) • 1 + (Ωᵀ * Ω) ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ)).det := by
  have hchar := congrArg (Polynomial.eval t) (W.charpoly_functionalHessian_two_eq Ω)
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly] at hchar
  have hneg1 : (W.functionalHessian Ω - t • 1).det =
      (-1 : ℝ) ^ (d * M + K * M) * (Matrix.scalar _ t - W.functionalHessian Ω).det := by
    have hsub : W.functionalHessian Ω - t • 1 =
        (-1 : ℝ) • (Matrix.scalar _ t - W.functionalHessian Ω) := by
      ext p q; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
    have hcard : Fintype.card (ParamIdx 2 ![d, M, K]) = d * M + K * M := by
      rw [card_paramIdx, totalParams_def, Fin.sum_univ_two]; simp [Nat.mul_comm]
    rw [hsub, Matrix.det_smul, hcard]
  have hneg2 : (-(t ^ 2) • 1 + (Ωᵀ * Ω) ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ)).det =
      (-1 : ℝ) ^ (d * M) *
        (Matrix.scalar _ (t ^ 2) - (Ωᵀ * Ω) ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ)).det := by
    have hsub : -(t ^ 2) • (1 : Matrix (Fin d × Fin M) (Fin d × Fin M) ℝ) +
        (Ωᵀ * Ω) ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ) =
        (-1 : ℝ) • (Matrix.scalar _ (t ^ 2) - (Ωᵀ * Ω) ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ)) := by
      ext ji₁ ji₂
      simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, sub_eq_add_neg,
        add_comm]
    rw [hsub, Matrix.det_smul]; simp [Fintype.card_prod, Fintype.card_fin]
  have hmain := mul_det_scalar_sub_twoLayerFuncModel (M := M) Ω ht
  have hsign : (-1 : ℝ) ^ (d * M + K * M) = (-1 : ℝ) ^ (d * M) * (-1 : ℝ) ^ (K * M) :=
    pow_add _ _ _
  have hnt : (-t) ^ (K * M) = (-1 : ℝ) ^ (K * M) * t ^ (K * M) := by
    rw [← mul_pow]; congr 1; ring
  rw [hneg1, hchar, hneg2]
  calc t ^ (d * M) * ((-1 : ℝ) ^ (d * M + K * M) *
        (Matrix.scalar _ t - twoLayerFuncModel (M := M) Ω).det)
      = (-1 : ℝ) ^ (d * M + K * M) *
          (t ^ (d * M) * (Matrix.scalar _ t - twoLayerFuncModel (M := M) Ω).det) := by ring
    _ = (-t) ^ (K * M) * ((-1 : ℝ) ^ (d * M) *
          (Matrix.scalar _ (t ^ 2) - (Ωᵀ * Ω) ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ)).det) := by
          rw [hmain, hsign, hnt]; ring

/-- Divided Schur-complement determinant formula for $t \ne 0$:
$\det(H_f - t I_p) = \frac{(-t)^{K M}}{t^{d M}}
\det(-t^2 I_{d M} + (\Omega^\top \Omega) \otimes I_M)$. -/
theorem det_functionalHessian_two_sub_smul {d M K : ℕ} (W : DeepLinearNet 2 ![d, M, K])
    (Ω : Matrix (Fin K) (Fin d) ℝ) {t : ℝ} (ht : t ≠ 0) :
    (W.functionalHessian Ω - t • 1).det =
      (-t) ^ (K * M) / t ^ (d * M) *
        (-(t ^ 2) • 1 + (Ωᵀ * Ω) ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ)).det := by
  rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ ht), mul_comm,
    W.mul_det_functionalHessian_two_sub_smul Ω ht]

/-- **Universal polynomial identity for the $1$-hidden-layer functional Hessian**:
$X^{d M} \chi_{H_f}(X) = X^{K M} \chi_{(\Omega^\top \Omega) \otimes I_M}(X^2)$. -/
theorem charpoly_functionalHessian_two_mul_X_pow {d M K : ℕ} (W : DeepLinearNet 2 ![d, M, K])
    (Ω : Matrix (Fin K) (Fin d) ℝ) :
    X ^ (d * M) * (W.functionalHessian Ω).charpoly =
      X ^ (K * M) * ((Ωᵀ * Ω) ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ)).charpoly.comp (X ^ 2) := by
  rw [W.charpoly_functionalHessian_two_eq Ω]
  refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
  have hinf : ((fun n : ℕ ↦ (n : ℝ) + 1) '' Set.univ).Infinite :=
    Set.infinite_univ.image (fun a _ b _ hab ↦ Nat.cast_injective (by linarith : (a : ℝ) = b))
  refine hinf.mono ?_
  rintro t ⟨n, -, rfl⟩
  have h := mul_det_scalar_sub_twoLayerFuncModel (M := M) Ω (by positivity : ((n : ℝ) + 1) ≠ 0)
  rw [← Matrix.eval_charpoly (twoLayerFuncModel (M := M) Ω) ((n : ℝ) + 1),
    ← Matrix.eval_charpoly ((Ωᵀ * Ω) ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ)) (((n : ℝ) + 1) ^ 2)] at h
  simpa [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_comp] using h

/-- Factored universal polynomial identity:
$X^{d M} \chi_{H_f}(X) = X^{K M} \left(\chi_{\Omega^\top \Omega}(X^2)\right)^M$. -/
theorem charpoly_functionalHessian_two_mul_X_pow' {d M K : ℕ} (W : DeepLinearNet 2 ![d, M, K])
    (Ω : Matrix (Fin K) (Fin d) ℝ) :
    X ^ (d * M) * (W.functionalHessian Ω).charpoly =
      X ^ (K * M) * ((Ωᵀ * Ω).charpoly.comp (X ^ 2)) ^ M := by
  rw [W.charpoly_functionalHessian_two_mul_X_pow Ω, Matrix.charpoly_kronecker_one,
    Fintype.card_fin, Polynomial.pow_comp]

/-- **Closed-form characteristic polynomial of $H_f$ when $d \le K$**:
$\chi_{H_f}(X) = X^{(K - d) M} \left(\chi_{\Omega^\top \Omega}(X^2)\right)^M$. -/
theorem charpoly_functionalHessian_two_of_le {d M K : ℕ} (W : DeepLinearNet 2 ![d, M, K])
    (Ω : Matrix (Fin K) (Fin d) ℝ) (hdK : d ≤ K) :
    (W.functionalHessian Ω).charpoly =
      X ^ ((K - d) * M) * ((Ωᵀ * Ω).charpoly.comp (X ^ 2)) ^ M := by
  have hpow : K * M = d * M + (K - d) * M := by rw [← Nat.add_mul, Nat.add_sub_of_le hdK]
  have h := W.charpoly_functionalHessian_two_mul_X_pow' Ω
  rw [hpow, pow_add, mul_assoc] at h
  exact mul_left_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) h

/-- **Closed-form characteristic polynomial of $H_f$ when $K \le d$** (explaining the $2K$
plateaus of width $M$ in Figs. S4–S5):
$\chi_{H_f}(X) = X^{(d - K) M} \left(\chi_{\Omega \Omega^\top}(X^2)\right)^M$. -/
theorem charpoly_functionalHessian_two_of_ge {d M K : ℕ} (W : DeepLinearNet 2 ![d, M, K])
    (Ω : Matrix (Fin K) (Fin d) ℝ) (hKd : K ≤ d) :
    (W.functionalHessian Ω).charpoly =
      X ^ ((d - K) * M) * ((Ω * Ωᵀ).charpoly.comp (X ^ 2)) ^ M := by
  have hcomm := congrArg (fun p : ℝ[X] ↦ (p.comp (X ^ 2)) ^ M) (Matrix.charpoly_mul_comm' Ωᵀ Ω)
  simp only [Fintype.card_fin, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp,
    mul_pow, ← pow_mul] at hcomm
  have hmul : X ^ ((d + K) * M) * (W.functionalHessian Ω).charpoly =
      X ^ (2 * K * M) * ((Ωᵀ * Ω).charpoly.comp (X ^ 2)) ^ M := by
    calc X ^ ((d + K) * M) * (W.functionalHessian Ω).charpoly
        = X ^ (K * M) * (X ^ (d * M) * (W.functionalHessian Ω).charpoly) := by
          rw [← mul_assoc, ← pow_add, show K * M + d * M = (d + K) * M by ring]
      _ = X ^ (2 * K * M) * ((Ωᵀ * Ω).charpoly.comp (X ^ 2)) ^ M := by
          rw [W.charpoly_functionalHessian_two_mul_X_pow' Ω, ← mul_assoc, ← pow_add,
            show K * M + K * M = 2 * K * M by ring]
  rw [hcomm] at hmul
  have hexp : 2 * (d * M) = (d + K) * M + (d - K) * M := by
    have hd : d * M = K * M + (d - K) * M := by rw [← Nat.add_mul, Nat.add_sub_of_le hKd]
    nlinarith
  rw [show 2 * d * M = 2 * (d * M) by ring, hexp, pow_add, mul_assoc] at hmul
  exact mul_left_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) hmul

/-- **Signed plateau multiplicity formula**: for every $t \ne 0$, the algebraic multiplicity of
$t$ in $\chi_{H_f}$ equals $M \cdot \mathrm{mult}(t^2, \chi_{\Omega^\top \Omega})$. -/
theorem rootMultiplicity_functionalHessian_two {d M K : ℕ} (W : DeepLinearNet 2 ![d, M, K])
    (Ω : Matrix (Fin K) (Fin d) ℝ) {t : ℝ} (ht : t ≠ 0) :
    ((W.functionalHessian Ω).charpoly).rootMultiplicity t =
      M * ((Ωᵀ * Ω).charpoly).rootMultiplicity (t ^ 2) := by
  have h := congrArg (fun p : ℝ[X] ↦ p.rootMultiplicity t)
    (W.charpoly_functionalHessian_two_mul_X_pow' Ω)
  rwa [rootMultiplicity_X_pow_mul_of_ne_zero _ _ ht,
    rootMultiplicity_X_pow_mul_of_ne_zero _ _ ht, rootMultiplicity_pow,
    rootMultiplicity_comp_X_sq _ ht] at h

/-- Dual form of the nonzero multiplicity formula in terms of $\Omega \Omega^\top$. -/
theorem rootMultiplicity_functionalHessian_two_eq_mul_comm {d M K : ℕ}
    (W : DeepLinearNet 2 ![d, M, K]) (Ω : Matrix (Fin K) (Fin d) ℝ) {t : ℝ} (ht : t ≠ 0) :
    ((W.functionalHessian Ω).charpoly).rootMultiplicity t =
      M * ((Ω * Ωᵀ).charpoly).rootMultiplicity (t ^ 2) := by
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  have hcomm := congrArg (fun p : ℝ[X] ↦ p.rootMultiplicity (t ^ 2))
    (Matrix.charpoly_mul_comm' Ωᵀ Ω)
  simp only [Fintype.card_fin, rootMultiplicity_X_pow_mul_of_ne_zero _ _ ht2] at hcomm
  rw [W.rootMultiplicity_functionalHessian_two Ω ht, hcomm]

/-- Symmetric `±` multiplicity pairing of $\chi_{H_f}$ at all scalars `t : ℝ`. -/
theorem rootMultiplicity_functionalHessian_two_neg {d M K : ℕ} (W : DeepLinearNet 2 ![d, M, K])
    (Ω : Matrix (Fin K) (Fin d) ℝ) (t : ℝ) :
    ((W.functionalHessian Ω).charpoly).rootMultiplicity (-t) =
      ((W.functionalHessian Ω).charpoly).rootMultiplicity t := by
  by_cases ht : t = 0
  · simp [ht]
  · rw [W.rootMultiplicity_functionalHessian_two Ω (neg_ne_zero.mpr ht),
      W.rootMultiplicity_functionalHessian_two Ω ht, neg_sq]

/-- Spectrum symmetry `-t ∈ spectrum ℝ (W.functionalHessian Ω) ↔
t ∈ spectrum ℝ (W.functionalHessian Ω)`. -/
theorem mem_spectrum_functionalHessian_two_neg_iff {d M K : ℕ} (W : DeepLinearNet 2 ![d, M, K])
    (Ω : Matrix (Fin K) (Fin d) ℝ) (t : ℝ) :
    -t ∈ spectrum ℝ (W.functionalHessian Ω) ↔ t ∈ spectrum ℝ (W.functionalHessian Ω) := by
  rw [mem_spectrum_matrix_iff_pos_rootMultiplicity, mem_spectrum_matrix_iff_pos_rootMultiplicity,
    W.rootMultiplicity_functionalHessian_two_neg Ω t]

/-- Algebraic multiplicity of $+\sqrt{\mu}$ in $\chi_{H_f}$ for any $\mu > 0$. -/
theorem rootMultiplicity_functionalHessian_two_sqrt {d M K : ℕ} (W : DeepLinearNet 2 ![d, M, K])
    (Ω : Matrix (Fin K) (Fin d) ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ((W.functionalHessian Ω).charpoly).rootMultiplicity (Real.sqrt μ) =
      M * ((Ωᵀ * Ω).charpoly).rootMultiplicity μ := by
  rw [W.rootMultiplicity_functionalHessian_two Ω (Real.sqrt_pos.mpr hμ).ne', Real.sq_sqrt hμ.le]

/-- Algebraic multiplicity of $-\sqrt{\mu}$ in $\chi_{H_f}$ for any $\mu > 0$. -/
theorem rootMultiplicity_functionalHessian_two_neg_sqrt {d M K : ℕ}
    (W : DeepLinearNet 2 ![d, M, K]) (Ω : Matrix (Fin K) (Fin d) ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ((W.functionalHessian Ω).charpoly).rootMultiplicity (-Real.sqrt μ) =
      M * ((Ωᵀ * Ω).charpoly).rootMultiplicity μ := by
  rw [W.rootMultiplicity_functionalHessian_two_neg Ω,
    W.rootMultiplicity_functionalHessian_two_sqrt Ω hμ]

/-- **Positive signed singular-value plateau criterion**: for $\mu > 0$, $\sqrt{\mu}$ belongs to
`spectrum ℝ (W.functionalHessian Ω)` iff $M > 0$ and
$\mu \in \mathrm{spectrum}_{\mathbb{R}}(\Omega^\top \Omega)$. -/
theorem mem_spectrum_functionalHessian_two_sqrt_iff {d M K : ℕ} (W : DeepLinearNet 2 ![d, M, K])
    (Ω : Matrix (Fin K) (Fin d) ℝ) {μ : ℝ} (hμ : 0 < μ) :
    Real.sqrt μ ∈ spectrum ℝ (W.functionalHessian Ω) ↔
      0 < M ∧ μ ∈ spectrum ℝ (Ωᵀ * Ω) := by
  rw [mem_spectrum_matrix_iff_pos_rootMultiplicity, mem_spectrum_matrix_iff_pos_rootMultiplicity,
    W.rootMultiplicity_functionalHessian_two_sqrt Ω hμ]
  exact ⟨fun h ↦ ⟨Nat.pos_of_mul_pos_right h, Nat.pos_of_mul_pos_left h⟩,
    fun ⟨hM, hm⟩ ↦ Nat.mul_pos hM hm⟩

/-- **Negative signed singular-value plateau criterion**: for $\mu > 0$, $-\sqrt{\mu}$ belongs to
`spectrum ℝ (W.functionalHessian Ω)` iff $M > 0$ and
$\mu \in \mathrm{spectrum}_{\mathbb{R}}(\Omega^\top \Omega)$. -/
theorem mem_spectrum_functionalHessian_two_neg_sqrt_iff {d M K : ℕ}
    (W : DeepLinearNet 2 ![d, M, K]) (Ω : Matrix (Fin K) (Fin d) ℝ) {μ : ℝ} (hμ : 0 < μ) :
    -Real.sqrt μ ∈ spectrum ℝ (W.functionalHessian Ω) ↔
      0 < M ∧ μ ∈ spectrum ℝ (Ωᵀ * Ω) := by
  rw [W.mem_spectrum_functionalHessian_two_neg_iff Ω,
    W.mem_spectrum_functionalHessian_two_sqrt_iff Ω hμ]

end DeepLinearNet

/-- **Sharpness of the $\lambda^{-(d M)}$ Schur-complement scaling and square-root singular-value
relationship for the $1$-hidden-layer functional Hessian**: on $d = M = K = 1$ with full-rank
weights $W^1 = [1], W^2 = [1]$ (`W.HasMaximalLayerRank`) and $\Omega = [2]$, at $\lambda = 3$ the
functional Hessian characteristic determinant is $\det(H_f - 3 I_2) = 5$, whereas
$(-\lambda)^{K M} \det(-\lambda^2 I_{d M} + (\Omega^\top \Omega) \otimes I_M) = 15 \ne 5$;
furthermore, $Z = (\Omega^\top \Omega) \otimes I_1$ has eigenvalue $4$, while $H_f$ has eigenvalues
$\pm 2 = \pm\sqrt{4}$ and neither $+4$ nor $-4$ lies in `spectrum ℝ (W.functionalHessian Ω)`. -/
theorem exists_counterexample_func_charpoly_missing_power :
    ∃ (W : DeepLinearNet 2 ![1, 1, 1]) (Ω : Matrix (Fin 1) (Fin 1) ℝ),
      W.HasMaximalLayerRank ∧
      (W.functionalHessian Ω - (3 : ℝ) • 1).det = 5 ∧
      (-(3 : ℝ)) ^ (1 * 1) *
          (-((3 : ℝ) ^ 2) • (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) +
            (Ωᵀ * Ω) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ)).det = 15 ∧
      (4 : ℝ) ∈ spectrum ℝ ((Ωᵀ * Ω) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      (2 : ℝ) ∈ spectrum ℝ (W.functionalHessian Ω) ∧
      (-2 : ℝ) ∈ spectrum ℝ (W.functionalHessian Ω) ∧
      (4 : ℝ) ∉ spectrum ℝ (W.functionalHessian Ω) ∧
      (-4 : ℝ) ∉ spectrum ℝ (W.functionalHessian Ω) := by
  let W : DeepLinearNet 2 ![1, 1, 1] := ⟨fun _ ↦ Matrix.of fun _ _ ↦ 1⟩
  let Ω : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
  have hW_rk : W.HasMaximalLayerRank := fun l ↦ by
    have h1 : (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ)) = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp
    fin_cases l <;> (change (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ)).rank = 1; simp [h1])
  have hΩ2 : Ωᵀ * Ω = Matrix.of (fun _ _ : Fin 1 ↦ (4 : ℝ)) := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [Ω, Matrix.mul_apply, Function.swap]; norm_num
  have hZ : (Ωᵀ * Ω) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      Matrix.of (fun _ _ : Fin 1 × Fin 1 ↦ (4 : ℝ)) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Subsingleton.elim a 0, Subsingleton.elim b 0]
    simp [hΩ2]
  have hdetZ : (-((3 : ℝ) ^ 2) • (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) +
      (Ωᵀ * Ω) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ)).det = -5 := by
    have hm : -((3 : ℝ) ^ 2) • (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) +
        (Ωᵀ * Ω) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        Matrix.of (fun _ _ : Fin 1 × Fin 1 ↦ (-5 : ℝ)) := by
      ext ⟨i, a⟩ ⟨j, b⟩
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Subsingleton.elim a 0,
        Subsingleton.elim b 0]
      simp [hZ]; norm_num
    rw [hm, ← Matrix.det_reindex_self (Equiv.prodUnique (Fin 1) (Fin 1))]; simp
  have hdetHf : (W.functionalHessian Ω - (3 : ℝ) • 1).det = 5 := by
    rw [W.det_functionalHessian_two_sub_smul Ω (by norm_num : (3 : ℝ) ≠ 0), hdetZ]; norm_num
  have hcharΩ : (Ωᵀ * Ω).charpoly = X - C 4 := by
    rw [hΩ2]
    change (Matrix.charmatrix (Matrix.of (fun _ _ : Fin 1 ↦ (4 : ℝ)))).det = X - C 4
    rw [Matrix.det_fin_one]; simp [Matrix.charmatrix]
  have hspecΩ : ∀ r : ℝ, r ∈ spectrum ℝ (Ωᵀ * Ω) ↔ r = 4 := fun r ↦ by
    rw [mem_spectrum_matrix_iff_isRoot_charpoly, hcharΩ, Polynomial.IsRoot.def]; simp [sub_eq_zero]
  have h4Z : (4 : ℝ) ∈ spectrum ℝ ((Ωᵀ * Ω) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    rw [mem_spectrum_matrix_iff_isRoot_charpoly, Matrix.charpoly_kronecker_one, Fintype.card_fin,
      pow_one, hcharΩ, Polynomial.IsRoot.def]; simp
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2 : (2 : ℝ) ∈ spectrum ℝ (W.functionalHessian Ω) := by
    rw [← hsqrt4, W.mem_spectrum_functionalHessian_two_sqrt_iff Ω (by norm_num : (0 : ℝ) < 4)]
    exact ⟨Nat.one_pos, (hspecΩ 4).mpr rfl⟩
  have hn4 : (4 : ℝ) ∉ spectrum ℝ (W.functionalHessian Ω) := by
    have hsqrt16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← hsqrt16, W.mem_spectrum_functionalHessian_two_sqrt_iff Ω (by norm_num : (0 : ℝ) < 16),
      hspecΩ]; norm_num
  refine ⟨W, Ω, hW_rk, hdetHf, by rw [hdetZ]; norm_num, h4Z, h2,
    (W.mem_spectrum_functionalHessian_two_neg_iff Ω 2).mpr h2, hn4, ?_⟩
  rwa [W.mem_spectrum_functionalHessian_two_neg_iff Ω 4]

end Papers.arxiv_2106_16225
