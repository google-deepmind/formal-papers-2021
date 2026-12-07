module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kangda Zhi, Cunhua Pan, Hong Ren, Kezhi
   Wang, "Ergodic Rate Analysis of Reconfigurable Intelligent Surface-Aided Massive MIMO Systems
   with ZF Detectors", arXiv:2107.07925 (v2), https://arxiv.org/abs/2107.07925. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2107_07925.SystemModel

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Closed-Form Ergodic Rate Lower Bound and Asymptotic Scaling Analysis

Formalization of the closed-form zero-forcing (ZF) ergodic achievable rate lower bound, Loewner
anti-monotonicity and parameter monotonicity, power-scaling law, comparison against maximum-ratio
combining (MRC), RIS-free reduction, Sherman-Morrison rank-one bound, large-RIS uniform squared
planar array (USPA) channel Gram matrix asymptotic diagonalization, joint `log₂(M N)` rate scaling,
and Rician factor limits from Zhi, Pan, Ren, and Wang (`arXiv:2107.07925v2`, Section III).

## Main declarations

* `Papers.arxiv_2107_07925.closedFormRateLowerBound`,
  `Papers.arxiv_2107_07925.closedFormRateLowerBound_eq_effectiveWishartScale`: closed-form ZF
  ergodic rate lower bound and its equivalence with the effective Wishart scale formulation.
* `Papers.arxiv_2107_07925.posDef_inv_sub_inv_posSemidef`,
  `Papers.arxiv_2107_07925.posDef_inv_diag_re_le_of_le`,
  `Papers.arxiv_2107_07925.closedFormRateLowerBound_mono_p`,
  `Papers.arxiv_2107_07925.closedFormRateLowerBound_anti_sigmaSq`,
  `Papers.arxiv_2107_07925.closedFormRateLowerBound_mono_beta`: Loewner anti-monotonicity of
  positive-definite Hermitian matrix inverses and parameter monotonicity of the rate lower bound.
* `Papers.arxiv_2107_07925.tendsto_closedFormRateLowerBound_powerScaling`,
  `Papers.arxiv_2107_07925.corollary1_powerScaling`: `p = c / M` power-scaling convergence to a
  strictly positive asymptotic rate as `M → ∞`.
* `Papers.arxiv_2107_07925.corollary2_zf_diverges_atTop_M`,
  `Papers.arxiv_2107_07925.corollary2_zf_diverges_atTop_p`,
  `Papers.arxiv_2107_07925.mrcSINR`, `Papers.arxiv_2107_07925.mrcSINR_le_interference_ratio`,
  `Papers.arxiv_2107_07925.mrc_rate_bounded_vs_zf_diverges`: divergence of the ZF rate lower
  bound as `M → ∞` or `p → ∞` versus uniform boundedness of interference-limited MRC rates.
* `Papers.arxiv_2107_07925.corollary3_risFree_eq`,
  `Papers.arxiv_2107_07925.corollary3_risFree_isTheta_logb`: RIS-free (`β = 0`) reduction and
  `Θ(log₂ M)` scaling.
* `Papers.arxiv_2107_07925.shermanMorrison_rankOne_inv`,
  `Papers.arxiv_2107_07925.shermanMorrison_rankOne_inv_diag_re`,
  `Papers.arxiv_2107_07925.lambdaRateLowerBound`,
  `Papers.arxiv_2107_07925.closedFormRateLowerBound_ge_lambdaRateLowerBound`,
  `Papers.arxiv_2107_07925.uspaApproxRate`,
  `Papers.arxiv_2107_07925.tendsto_inv_sq_mul_uspaChannelH1_conjTranspose_mul`,
  `Papers.arxiv_2107_07925.tendsto_lambdaRateLowerBound_sub_uspaApproxRate`,
  `Papers.arxiv_2107_07925.uspaApproxRate_isTheta_logb_mul`,
  `Papers.arxiv_2107_07925.uspaApproxRate_isBigO_logb_mul`,
  `Papers.arxiv_2107_07925.uspaApproxRate_gt_risFree`,
  `Papers.arxiv_2107_07925.tendsto_uspaApproxRate_rician_zero`,
  `Papers.arxiv_2107_07925.tendsto_uspaApproxRate_rician_atTop`: Sherman-Morrison rank-one
  inequality, `Λ`-based lower bound, large-`N` USPA Gram matrix diagonalization, asymptotic rate
  equivalence, joint `Θ(log₂(M N))` scaling, RIS superiority, and Rician `δ → 0` and `δ → ∞`
  limits.

## Source correspondence

* `IRS_ZF.tex` (`arXiv:2107.07925v2`), Section III:
  * Eq. (22): `closedFormRateLowerBound`,
    `closedFormRateLowerBound_eq_effectiveWishartScale`, `closedFormRateLowerBound_mono_p`,
    `closedFormRateLowerBound_anti_sigmaSq`, `closedFormRateLowerBound_mono_beta`.
  * Corollary 1: `tendsto_closedFormRateLowerBound_powerScaling`,
    `corollary1_powerScaling`.
  * Corollary 2: `corollary2_zf_diverges_atTop_M`,
    `corollary2_zf_diverges_atTop_p`, `mrcSINR`, `mrcSINR_le_interference_ratio`,
    `mrc_rate_bounded_vs_zf_diverges`.
  * Corollary 3: `corollary3_risFree_eq`,
    `corollary3_risFree_isTheta_logb`.
  * Corollary 4: `shermanMorrison_rankOne_inv`,
    `shermanMorrison_rankOne_inv_diag_re`, `lambdaRateLowerBound`,
    `closedFormRateLowerBound_ge_lambdaRateLowerBound`, `uspaApproxRate`,
    `tendsto_inv_sq_mul_uspaChannelH1_conjTranspose_mul`,
    `tendsto_lambdaRateLowerBound_sub_uspaApproxRate`, `uspaApproxRate_isTheta_logb_mul`,
    `uspaApproxRate_isBigO_logb_mul`, `uspaApproxRate_gt_risFree`,
    `tendsto_uspaApproxRate_rician_zero`, `tendsto_uspaApproxRate_rician_atTop`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter
open scoped BigOperators ComplexOrder Matrix Topology

namespace Papers.arxiv_2107_07925

/-! ### Closed-Form ZF Ergodic Rate Lower Bound and Matrix Monotonicity -/

/-- Closed-form ergodic achievable rate lower bound for user `k` in an RIS-aided massive MIMO
system with a zero-forcing (ZF) detector and Rician RIS-to-BS channel. -/
def closedFormRateLowerBound {N K : ℕ} (M : ℕ) (p σSq β δ : ℝ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (aN : Fin N → ℂ) (γ : Fin K → ℝ) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + p * ((M : ℝ) - K) / (σSq * (δ + 1) *
    ((lambdaMatrix β δ H1 γ +
      ((β * δ : ℝ) : ℂ) • (H1ᴴ * Φᴴ * Matrix.vecMulVec aN (star aN) * Φ * H1))⁻¹ k k).re))

private lemma rankOne_conjTranspose_posSemidef {N K : ℕ} (H1 : Matrix (Fin N) (Fin K) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (aN : Fin N → ℂ) :
    (H1ᴴ * Φᴴ * Matrix.vecMulVec aN (star aN) * Φ * H1).PosSemidef := by
  rw [show H1ᴴ * Φᴴ * Matrix.vecMulVec aN (star aN) * Φ * H1 =
    (Φ * H1)ᴴ * Matrix.vecMulVec aN (star aN) * (Φ * H1) by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]]
  exact (Matrix.posSemidef_vecMulVec_self_star aN).conjTranspose_mul_mul_same (Φ * H1)

private lemma posDef_lambdaPlusRankOne {N K : ℕ} {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (aN : Fin N → ℂ) {γ : Fin K → ℝ} (hγ : ∀ j, 0 < γ j) :
    (lambdaMatrix β δ H1 γ +
      ((β * δ : ℝ) : ℂ) • (H1ᴴ * Φᴴ * Matrix.vecMulVec aN (star aN) * Φ * H1)).PosDef :=
  Matrix.PosDef.add_posSemidef (posDef_lambdaMatrix hβ hδ H1 hγ)
    ((rankOne_conjTranspose_posSemidef H1 Φ aN).smul
      (Complex.zero_le_real.mpr (mul_nonneg hβ hδ)))

private lemma matrix_inv_smul_of_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {c : ℂ} (hc : c ≠ 0) (A : Matrix n n ℂ) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hdet : A.det = 0
  · have hdet' : (c • A).det = 0 := by simp [hdet]
    rw [Matrix.inv_def, Matrix.inv_def, hdet, hdet']
    simp
  · let _ := Matrix.invertibleOfIsUnitDet A (Ne.isUnit hdet)
    have hmul : (c • A) * (c⁻¹ • A⁻¹) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc,
        Matrix.mul_inv_of_invertible, one_smul]
    exact Matrix.inv_eq_right_inv hmul

/-- Equivalence between `closedFormRateLowerBound` and the formulation written directly in terms
of the inverse of `effectiveWishartScale`. -/
theorem closedFormRateLowerBound_eq_effectiveWishartScale {N K : ℕ} (M : ℕ) (p σSq β : ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (H1 : Matrix (Fin N) (Fin K) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (aN : Fin N → ℂ) (γ : Fin K → ℝ) (k : Fin K) :
    closedFormRateLowerBound M p σSq β δ H1 Φ aN γ k =
      Real.logb 2 (1 + p * ((M : ℝ) - K) /
        (σSq * ((effectiveWishartScale β δ H1 Φ aN γ)⁻¹ k k).re)) := by
  rw [closedFormRateLowerBound, effectiveWishartScale_eq_inv_smul_lambdaMatrix β hδ H1 Φ aN γ]
  set W := lambdaMatrix β δ H1 γ +
    ((β * δ : ℝ) : ℂ) • (H1ᴴ * Φᴴ * Matrix.vecMulVec aN (star aN) * Φ * H1)
  have hne_real : δ + 1 ≠ 0 := by linarith
  have hne : (((δ + 1)⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast inv_ne_zero hne_real
  rw [matrix_inv_smul_of_ne_zero hne W]
  simp only [Matrix.smul_apply, smul_eq_mul, ← Complex.ofReal_inv, inv_inv, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [mul_assoc σSq (δ + 1) ((W⁻¹ k k).re)]

private lemma posDef_inv_sub_inv_posSemidef_aux {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef) (hAB : (B - A).PosSemidef) :
    (A⁻¹ - B⁻¹).PosSemidef := by
  let hAh := hA.isHermitian
  let U : Matrix n n ℂ := hAh.eigenvectorUnitary
  let lam : n → ℝ := hAh.eigenvalues
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self hAh.eigenvectorUnitary
  have hU2 : U * star U = 1 := Unitary.coe_mul_star_self hAh.eigenvectorUnitary
  have hlam : ∀ i, 0 < lam i := fun i ↦ hA.eigenvalues_pos i
  have hA_spec : A = U * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * star U := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Function.comp_def] using hAh.spectral_theorem
  let AinvSqrt : Matrix n n ℂ :=
    U * Matrix.diagonal (fun i ↦ (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ)) * star U
  let Asqrt : Matrix n n ℂ :=
    U * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i) : ℂ)) * star U
  have conjU_mul : ∀ f g : n → ℝ,
      (U * Matrix.diagonal (fun i ↦ (f i : ℂ)) * star U) *
        (U * Matrix.diagonal (fun i ↦ (g i : ℂ)) * star U) =
        U * Matrix.diagonal (fun i ↦ ((f i * g i : ℝ) : ℂ)) * star U := by
    intro f g
    calc
      (U * Matrix.diagonal (fun i ↦ (f i : ℂ)) * star U) *
          (U * Matrix.diagonal (fun i ↦ (g i : ℂ)) * star U)
        = U * (Matrix.diagonal (fun i ↦ (f i : ℂ)) * (star U * U) *
            Matrix.diagonal (fun i ↦ (g i : ℂ))) * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i ↦ (f i : ℂ)) *
            Matrix.diagonal (fun i ↦ (g i : ℂ))) * star U := by
          rw [hU1, Matrix.mul_one]
      _ = U * Matrix.diagonal (fun i ↦ ((f i * g i : ℝ) : ℂ)) * star U := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2; ext i; push_cast; rfl
  have conjU_one : U * Matrix.diagonal (fun _ : n ↦ ((1 : ℝ) : ℂ)) * star U = 1 := by
    simp only [Complex.ofReal_one, Matrix.diagonal_one, Matrix.mul_one, hU2]
  have hAinvSqrt_herm : AinvSqrt.IsHermitian := by
    have hstar :
        (star fun i : n ↦ (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ)) =
          fun i ↦ (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ) := by
      ext i; simp
    simp only [AinvSqrt, Matrix.IsHermitian, Matrix.conjTranspose_mul,
      Matrix.diagonal_conjTranspose, hstar, Matrix.mul_assoc]
    have hUstar : (star U : Matrix n n ℂ)ᴴ = U := Matrix.conjTranspose_conjTranspose U
    rw [hUstar]
    rfl
  have diag_eq_one : ∀ f : n → ℝ, (∀ i, f i = 1) →
      Matrix.diagonal (fun i ↦ (f i : ℂ)) = Matrix.diagonal (fun _ : n ↦ ((1 : ℝ) : ℂ)) := by
    intro f hf; congr 1; ext i; rw [hf i]
  have hAinvSqrt_A : AinvSqrt * A * AinvSqrt = 1 := by
    dsimp only [AinvSqrt]
    rw [hA_spec, conjU_mul, conjU_mul, ← conjU_one]
    congr 2; refine diag_eq_one _ fun i ↦ ?_
    have hpos : Real.sqrt (lam i) ≠ 0 := (Real.sqrt_pos.mpr (hlam i)).ne'
    have hsq : Real.sqrt (lam i) * Real.sqrt (lam i) = lam i := Real.mul_self_sqrt (hlam i).le
    calc
      (Real.sqrt (lam i))⁻¹ * lam i * (Real.sqrt (lam i))⁻¹
        = (Real.sqrt (lam i))⁻¹ * (Real.sqrt (lam i) * Real.sqrt (lam i)) *
            (Real.sqrt (lam i))⁻¹ := by nth_rw 2 [← hsq]
      _ = ((Real.sqrt (lam i))⁻¹ * Real.sqrt (lam i)) *
            (Real.sqrt (lam i) * (Real.sqrt (lam i))⁻¹) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ hpos, mul_inv_cancel₀ hpos, mul_one]
  have hAinvSqrt_sq : AinvSqrt * AinvSqrt = A⁻¹ := by
    have hmul : A * (AinvSqrt * AinvSqrt) = 1 := by
      dsimp only [AinvSqrt]
      rw [hA_spec, conjU_mul, conjU_mul, ← conjU_one]
      congr 2; refine diag_eq_one _ fun i ↦ ?_
      have hpos : Real.sqrt (lam i) ≠ 0 := (Real.sqrt_pos.mpr (hlam i)).ne'
      have hsq : Real.sqrt (lam i) * Real.sqrt (lam i) = lam i := Real.mul_self_sqrt (hlam i).le
      calc
        lam i * ((Real.sqrt (lam i))⁻¹ * (Real.sqrt (lam i))⁻¹)
          = (Real.sqrt (lam i) * Real.sqrt (lam i)) *
              ((Real.sqrt (lam i))⁻¹ * (Real.sqrt (lam i))⁻¹) := by nth_rw 1 [← hsq]
        _ = (Real.sqrt (lam i) * (Real.sqrt (lam i))⁻¹) *
              (Real.sqrt (lam i) * (Real.sqrt (lam i))⁻¹) := by ring
        _ = 1 := by rw [mul_inv_cancel₀ hpos, mul_one]
    exact (Matrix.inv_eq_right_inv hmul).symm
  have hAinvSqrt_Asqrt : AinvSqrt * Asqrt = 1 := by
    dsimp only [AinvSqrt, Asqrt]
    rw [conjU_mul, ← conjU_one]
    congr 2; exact diag_eq_one _ fun i ↦ inv_mul_cancel₀ (Real.sqrt_pos.mpr (hlam i)).ne'
  have hAsqrt_AinvSqrt : Asqrt * AinvSqrt = 1 := by
    dsimp only [AinvSqrt, Asqrt]
    rw [conjU_mul, ← conjU_one]
    congr 2; exact diag_eq_one _ fun i ↦ mul_inv_cancel₀ (Real.sqrt_pos.mpr (hlam i)).ne'
  let C : Matrix n n ℂ := AinvSqrt * B * AinvSqrt
  have hC_sub_one : (C - 1).PosSemidef := by
    have heq : C - 1 = AinvSqrtᴴ * (B - A) * AinvSqrt := by
      rw [hAinvSqrt_herm.eq, Matrix.mul_sub, Matrix.sub_mul, hAinvSqrt_A]
    rw [heq]; exact hAB.conjTranspose_mul_mul_same AinvSqrt
  have hC_herm : C.IsHermitian := by
    simp only [C, Matrix.IsHermitian, Matrix.conjTranspose_mul, hAinvSqrt_herm.eq,
      hB.isHermitian.eq, Matrix.mul_assoc]
  let V : Matrix n n ℂ := hC_herm.eigenvectorUnitary
  let mu : n → ℝ := hC_herm.eigenvalues
  have hV1 : star V * V = 1 := Unitary.coe_star_mul_self hC_herm.eigenvectorUnitary
  have hV2 : V * star V = 1 := Unitary.coe_mul_star_self hC_herm.eigenvectorUnitary
  have hC_spec : C = V * Matrix.diagonal (fun i ↦ (mu i : ℂ)) * star V := by
    simpa [V, mu, Unitary.conjStarAlgAut_apply, Function.comp_def] using hC_herm.spectral_theorem
  have conjV_mul : ∀ f g : n → ℝ,
      (V * Matrix.diagonal (fun i ↦ (f i : ℂ)) * star V) *
        (V * Matrix.diagonal (fun i ↦ (g i : ℂ)) * star V) =
        V * Matrix.diagonal (fun i ↦ ((f i * g i : ℝ) : ℂ)) * star V := by
    intro f g
    calc
      (V * Matrix.diagonal (fun i ↦ (f i : ℂ)) * star V) *
          (V * Matrix.diagonal (fun i ↦ (g i : ℂ)) * star V)
        = V * (Matrix.diagonal (fun i ↦ (f i : ℂ)) * (star V * V) *
            Matrix.diagonal (fun i ↦ (g i : ℂ))) * star V := by simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun i ↦ ((f i * g i : ℝ) : ℂ)) * star V := by
          rw [hV1, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 2; ext i; push_cast; rfl
  have conjV_one : V * Matrix.diagonal (fun _ : n ↦ ((1 : ℝ) : ℂ)) * star V = 1 := by
    simp only [Complex.ofReal_one, Matrix.diagonal_one, Matrix.mul_one, hV2]
  have hmu : ∀ i, 1 ≤ mu i := by
    have hdiag_psd : (Matrix.diagonal (fun i ↦ ((mu i - 1 : ℝ) : ℂ))).PosSemidef := by
      have heq : Matrix.diagonal (fun i ↦ ((mu i - 1 : ℝ) : ℂ)) =
          (V : Matrix n n ℂ)ᴴ * (C - 1) * (V : Matrix n n ℂ) := by
        have hstarV : (V : Matrix n n ℂ)ᴴ = star V := rfl
        rw [hstarV, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hV1, hC_spec]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (star V) V, hV1, Matrix.one_mul, Matrix.mul_one,
          ← Matrix.diagonal_one]
        ext i j; by_cases hij : i = j
        · subst hij
          simp only [Matrix.diagonal_apply_eq, Matrix.sub_apply, Complex.ofReal_sub,
            Complex.ofReal_one]
        · simp only [Matrix.diagonal_apply_ne _ hij, Matrix.sub_apply, sub_zero]
      rw [heq]; exact hC_sub_one.conjTranspose_mul_mul_same V
    rw [Matrix.posSemidef_diagonal_iff] at hdiag_psd
    intro i
    have hi := (Complex.nonneg_iff.mp (hdiag_psd i)).1
    simp only [Complex.ofReal_re] at hi; linarith
  have hC_inv : C⁻¹ = V * Matrix.diagonal (fun i ↦ (((mu i)⁻¹ : ℝ) : ℂ)) * star V := by
    have hmul : C * (V * Matrix.diagonal (fun i ↦ (((mu i)⁻¹ : ℝ) : ℂ)) * star V) = 1 := by
      rw [hC_spec, conjV_mul, ← conjV_one]
      congr 2; exact diag_eq_one _ fun i ↦ mul_inv_cancel₀ (by linarith [hmu i] : mu i ≠ 0)
    exact Matrix.inv_eq_right_inv hmul
  have hone_sub_Cinv : (1 - C⁻¹).PosSemidef := by
    have hdiag_psd : (Matrix.diagonal (fun i ↦ ((1 - (mu i)⁻¹ : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i; rw [Complex.zero_le_real, sub_nonneg]; exact inv_le_one_of_one_le₀ (hmu i)
    have heq : 1 - C⁻¹ = (star V)ᴴ * Matrix.diagonal (fun i ↦ ((1 - (mu i)⁻¹ : ℝ) : ℂ)) *
        star V := by
      have hstarVH : (star V : Matrix n n ℂ)ᴴ = V := Matrix.conjTranspose_conjTranspose V
      rw [hstarVH, hC_inv, ← conjV_one, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.sub_apply, Complex.ofReal_sub]
      · simp only [Matrix.diagonal_apply_ne _ hij, Matrix.sub_apply, sub_zero]
    rw [heq]; exact hdiag_psd.conjTranspose_mul_mul_same (star V)
  have hC_inv_B : C⁻¹ = Asqrt * B⁻¹ * Asqrt := by
    let _ := hB.isUnit.invertible
    have hmul : C * (Asqrt * B⁻¹ * Asqrt) = 1 := by
      calc
        C * (Asqrt * B⁻¹ * Asqrt)
          = AinvSqrt * B * (AinvSqrt * Asqrt) * (B⁻¹ * Asqrt) := by
            simp only [C, Matrix.mul_assoc]
        _ = AinvSqrt * (B * B⁻¹) * Asqrt := by
            rw [hAinvSqrt_Asqrt, Matrix.mul_one, ← Matrix.mul_assoc (AinvSqrt * B) B⁻¹ Asqrt,
              Matrix.mul_assoc AinvSqrt B B⁻¹]
        _ = 1 := by
            rw [Matrix.mul_inv_of_invertible, Matrix.mul_one, hAinvSqrt_Asqrt]
    exact Matrix.inv_eq_right_inv hmul
  have hAinv_sub_Binv : A⁻¹ - B⁻¹ = AinvSqrtᴴ * (1 - C⁻¹) * AinvSqrt := by
    rw [hAinvSqrt_herm.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hAinvSqrt_sq]
    have hterm : B⁻¹ = AinvSqrt * C⁻¹ * AinvSqrt := by
      calc
        B⁻¹ = 1 * B⁻¹ * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = (AinvSqrt * Asqrt) * B⁻¹ * (Asqrt * AinvSqrt) := by
            rw [hAinvSqrt_Asqrt, hAsqrt_AinvSqrt]
        _ = AinvSqrt * C⁻¹ * AinvSqrt := by
            simp only [hC_inv_B, Matrix.mul_assoc]
    rw [hterm]
  rw [hAinv_sub_Binv]
  exact hone_sub_Cinv.conjTranspose_mul_mul_same AinvSqrt

/-- Loewner anti-monotonicity for positive-definite matrices: if `0 ≺ A`, `0 ≺ B`, and
`0 ≼ B - A`, then `0 ≼ A⁻¹ - B⁻¹`. -/
theorem posDef_inv_sub_inv_posSemidef {K : ℕ} {A B : Matrix (Fin K) (Fin K) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : (B - A).PosSemidef) :
    (A⁻¹ - B⁻¹).PosSemidef :=
  posDef_inv_sub_inv_posSemidef_aux hA hB hAB

/-- Loewner anti-monotonicity of diagonal entries of matrix inverses: if `0 ≺ A`, `0 ≺ B`, and
`0 ≼ B - A`, then `(B⁻¹ k k).re ≤ (A⁻¹ k k).re` for every index `k`. -/
theorem posDef_inv_diag_re_le_of_le {K : ℕ} {A B : Matrix (Fin K) (Fin K) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : (B - A).PosSemidef) (k : Fin K) :
    (B⁻¹ k k).re ≤ (A⁻¹ k k).re := by
  have hdiag := (posDef_inv_sub_inv_posSemidef hA hB hAB).diag_nonneg (i := k)
  have hre := (Complex.nonneg_iff.mp hdiag).1
  simp only [Matrix.sub_apply, Complex.sub_re] at hre
  linarith

private lemma logb_one_add_le_of_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.logb 2 (1 + x) ≤ Real.logb 2 (1 + y) :=
  Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)

private lemma inv_lambdaPlusRankOne_diag_re_pos {N K : ℕ} {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (aN : Fin N → ℂ) {γ : Fin K → ℝ} (hγ : ∀ j, 0 < γ j) (k : Fin K) :
    0 < ((lambdaMatrix β δ H1 γ +
      ((β * δ : ℝ) : ℂ) • (H1ᴴ * Φᴴ * Matrix.vecMulVec aN (star aN) * Φ * H1))⁻¹ k k).re :=
  (Complex.pos_iff.mp (posDef_lambdaPlusRankOne hβ hδ H1 Φ aN hγ).inv.diag_pos).1

/-- Monotonicity of `closedFormRateLowerBound` with respect to transmit power `p`. -/
theorem closedFormRateLowerBound_mono_p {N K : ℕ} {M : ℕ} (hMK : K < M)
    {p₁ p₂ σSq β δ : ℝ} (hp₁ : 0 ≤ p₁) (hp : p₁ ≤ p₂) (hσ : 0 < σSq) (hβ : 0 ≤ β)
    (hδ : 0 ≤ δ) (H1 : Matrix (Fin N) (Fin K) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (aN : Fin N → ℂ) {γ : Fin K → ℝ} (hγ : ∀ j, 0 < γ j) (k : Fin K) :
    closedFormRateLowerBound M p₁ σSq β δ H1 Φ aN γ k ≤
      closedFormRateLowerBound M p₂ σSq β δ H1 Φ aN γ k := by
  have hdiag : 0 < ((lambdaMatrix β δ H1 γ +
      ((β * δ : ℝ) : ℂ) • (H1ᴴ * Φᴴ * Matrix.vecMulVec aN (star aN) * Φ * H1))⁻¹ k k).re :=
    inv_lambdaPlusRankOne_diag_re_pos hβ hδ H1 Φ aN hγ k
  have hden : 0 < σSq * (δ + 1) * ((lambdaMatrix β δ H1 γ +
      ((β * δ : ℝ) : ℂ) • (H1ᴴ * Φᴴ * Matrix.vecMulVec aN (star aN) * Φ * H1))⁻¹ k k).re := by
    positivity
  have hMK_pos : (0 : ℝ) < (M : ℝ) - K := sub_pos.mpr (Nat.cast_lt.mpr hMK)
  refine logb_one_add_le_of_le (by positivity) ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hp hMK_pos.le) hden.le

/-- Antitonicity of `closedFormRateLowerBound` with respect to noise variance `σ²`. -/
theorem closedFormRateLowerBound_anti_sigmaSq {N K : ℕ} {M : ℕ} (hMK : K < M)
    {p σ₁ σ₂ β δ : ℝ} (hp : 0 ≤ p) (hσ₁ : 0 < σ₁) (hσ : σ₁ ≤ σ₂) (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (aN : Fin N → ℂ) {γ : Fin K → ℝ} (hγ : ∀ j, 0 < γ j) (k : Fin K) :
    closedFormRateLowerBound M p σ₂ β δ H1 Φ aN γ k ≤
      closedFormRateLowerBound M p σ₁ β δ H1 Φ aN γ k := by
  have hdiag := inv_lambdaPlusRankOne_diag_re_pos hβ hδ H1 Φ aN hγ k
  have hσ₂ : 0 < σ₂ := lt_of_lt_of_le hσ₁ hσ
  have hden₁ : 0 < σ₁ * (δ + 1) * ((lambdaMatrix β δ H1 γ +
      ((β * δ : ℝ) : ℂ) • (H1ᴴ * Φᴴ * Matrix.vecMulVec aN (star aN) * Φ * H1))⁻¹ k k).re := by
    positivity
  have hMK_pos : (0 : ℝ) < (M : ℝ) - K := sub_pos.mpr (Nat.cast_lt.mpr hMK)
  refine logb_one_add_le_of_le (by positivity) ?_
  refine div_le_div_of_nonneg_left (mul_nonneg hp hMK_pos.le) hden₁ ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hσ (by linarith)) hdiag.le

/-- Monotonicity of `closedFormRateLowerBound` with respect to RIS-BS path-loss `β`. -/
theorem closedFormRateLowerBound_mono_beta {N K : ℕ} {M : ℕ} (hMK : K < M)
    {p σSq β₁ β₂ δ : ℝ} (hp : 0 ≤ p) (hσ : 0 < σSq) (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂)
    (hδ : 0 ≤ δ) (H1 : Matrix (Fin N) (Fin K) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (aN : Fin N → ℂ) {γ : Fin K → ℝ} (hγ : ∀ j, 0 < γ j) (k : Fin K) :
    closedFormRateLowerBound M p σSq β₁ δ H1 Φ aN γ k ≤
      closedFormRateLowerBound M p σSq β₂ δ H1 Φ aN γ k := by
  set R := H1ᴴ * Φᴴ * Matrix.vecMulVec aN (star aN) * Φ * H1
  set W₁ := lambdaMatrix β₁ δ H1 γ + ((β₁ * δ : ℝ) : ℂ) • R
  set W₂ := lambdaMatrix β₂ δ H1 γ + ((β₂ * δ : ℝ) : ℂ) • R
  have hW₁ : W₁.PosDef := posDef_lambdaPlusRankOne hβ₁ hδ H1 Φ aN hγ
  have hW₂ : W₂.PosDef := posDef_lambdaPlusRankOne (hβ₁.trans hβ) hδ H1 Φ aN hγ
  have hsub : W₂ - W₁ =
      ((β₂ - β₁ : ℝ) : ℂ) • (H1ᴴ * H1) + (((β₂ - β₁) * δ : ℝ) : ℂ) • R := by
    simp only [W₁, W₂, lambdaMatrix_def, Complex.ofReal_sub, Complex.ofReal_mul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hW₁₂ : (W₂ - W₁).PosSemidef := by
    rw [hsub]
    exact ((Matrix.posSemidef_conjTranspose_mul_self H1).smul
      (Complex.zero_le_real.mpr (sub_nonneg.mpr hβ))).add
      ((rankOne_conjTranspose_posSemidef H1 Φ aN).smul
        (Complex.zero_le_real.mpr (mul_nonneg (sub_nonneg.mpr hβ) hδ)))
  have hinv_le : (W₂⁻¹ k k).re ≤ (W₁⁻¹ k k).re := posDef_inv_diag_re_le_of_le hW₁ hW₂ hW₁₂ k
  have hdiag₁ : 0 < (W₁⁻¹ k k).re := (Complex.pos_iff.mp hW₁.inv.diag_pos).1
  have hdiag₂ : 0 < (W₂⁻¹ k k).re := (Complex.pos_iff.mp hW₂.inv.diag_pos).1
  have hσδ : 0 < σSq * (δ + 1) := mul_pos hσ (by linarith)
  have hden₂ : 0 < σSq * (δ + 1) * (W₂⁻¹ k k).re := mul_pos hσδ hdiag₂
  have hMK_pos : (0 : ℝ) < (M : ℝ) - K := sub_pos.mpr (Nat.cast_lt.mpr hMK)
  refine logb_one_add_le_of_le (by positivity) ?_
  refine div_le_div_of_nonneg_left (mul_nonneg hp hMK_pos.le) hden₂ ?_
  exact mul_le_mul_of_nonneg_left hinv_le hσδ.le

/-! ### Power-Scaling Law, Comparison with MRC, and RIS-Free Reduction -/

private lemma tendsto_logb_atTop_of_tendsto_atTop {ι : Type*} {l : Filter ι} {g : ι → ℝ}
    (hg : Tendsto g l atTop) : Tendsto (fun x ↦ Real.logb 2 (g x)) l atTop := by
  simpa only [Real.logb, Function.comp_def] using
    (Real.tendsto_log_atTop.comp hg).atTop_div_const (Real.log_pos (by norm_num))

private lemma logb_isTheta_of_tendsto_div {ι : Type*} {l : Filter ι} {f g : ι → ℝ} {L : ℝ}
    (hg : Tendsto g l atTop) (hdiv : Tendsto (fun x ↦ f x / g x) l (nhds L)) (hL : 0 < L) :
    (fun x ↦ Real.logb 2 (f x)) =Θ[l] (fun x ↦ Real.logb 2 (g x)) := by
  have hg1 : ∀ᶠ x in l, 1 < g x := hg.eventually (eventually_gt_atTop 1)
  have hdiv_pos : ∀ᶠ x in l, 0 < f x / g x := hdiv.eventually (eventually_gt_nhds hL)
  have hlogg : Tendsto (fun x ↦ Real.logb 2 (g x)) l atTop :=
    tendsto_logb_atTop_of_tendsto_atTop hg
  have hlog_div : Tendsto (fun x ↦ Real.logb 2 (f x / g x)) l (nhds (Real.logb 2 L)) :=
    ((Real.continuousAt_log hL.ne').div_const (Real.log 2)).tendsto.comp hdiv
  have hratio : Tendsto (fun x ↦ Real.logb 2 (f x) / Real.logb 2 (g x)) l (nhds 1) := by
    have hconst : Tendsto (fun x ↦ 1 + Real.logb 2 (f x / g x) / Real.logb 2 (g x)) l
        (nhds (1 + 0)) :=
      tendsto_const_nhds.add (hlog_div.div_atTop hlogg)
    rw [add_zero] at hconst
    refine hconst.congr' ?_
    filter_upwards [hg1, hdiv_pos] with x hxg hxq
    have hxg_pos : 0 < g x := by linarith
    have hxf_pos : 0 < f x := by
      have := mul_pos hxq hxg_pos
      rwa [div_mul_cancel₀ _ hxg_pos.ne'] at this
    have hlogg_pos : 0 < Real.logb 2 (g x) := Real.logb_pos (by norm_num) hxg
    have hmul : Real.logb 2 (f x) = Real.logb 2 (g x) + Real.logb 2 (f x / g x) := by
      rw [← Real.logb_mul hxg_pos.ne' hxq.ne', mul_div_cancel₀ _ hxg_pos.ne']
    rw [hmul, add_div, div_self hlogg_pos.ne']
  have hlogg_pos : ∀ᶠ x in l, 0 < Real.logb 2 (g x) :=
    hg1.mono fun x hx ↦ Real.logb_pos (by norm_num) hx
  have hlo : ∀ᶠ x in l, (1 / 2 : ℝ) ≤ Real.logb 2 (f x) / Real.logb 2 (g x) :=
    hratio.eventually (eventually_ge_nhds (by norm_num))
  have hhi : ∀ᶠ x in l, Real.logb 2 (f x) / Real.logb 2 (g x) ≤ (3 / 2 : ℝ) :=
    hratio.eventually (eventually_le_nhds (by norm_num))
  refine ⟨?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound (3 / 2 : ℝ) ?_
    filter_upwards [hlogg_pos, hlo, hhi] with x hgp h1 h2
    have hfp : 0 ≤ Real.logb 2 (f x) := by
      have := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hgp.le
      have h3 := (le_div_iff₀ hgp).mp h1
      linarith
    rw [Real.norm_of_nonneg hfp, Real.norm_of_nonneg hgp.le]
    exact (div_le_iff₀ hgp).mp h2
  · refine Asymptotics.IsBigO.of_bound (2 : ℝ) ?_
    filter_upwards [hlogg_pos, hlo] with x hgp h1
    have hfp : 0 ≤ Real.logb 2 (f x) := by
      have := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hgp.le
      have h3 := (le_div_iff₀ hgp).mp h1
      linarith
    rw [Real.norm_of_nonneg hgp.le, Real.norm_of_nonneg hfp]
    have h3 := (le_div_iff₀ hgp).mp h1
    linarith

/-- Power-scaling convergence for general scaling constant `c > 0`: as `M → ∞` with `p = c / M`,
`closedFormRateLowerBound` converges to a strictly positive finite limit. -/
theorem tendsto_closedFormRateLowerBound_powerScaling {N K : ℕ} {c σSq β δ : ℝ}
    (hc : 0 < c) (hσ : 0 < σSq) (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (aN : Fin N → ℂ) {γ : Fin K → ℝ} (hγ : ∀ j, 0 < γ j) (k : Fin K) :
    let d := ((lambdaMatrix β δ H1 γ +
      ((β * δ : ℝ) : ℂ) • (H1ᴴ * Φᴴ * Matrix.vecMulVec aN (star aN) * Φ * H1))⁻¹ k k).re
    let L := Real.logb 2 (1 + c / (σSq * (δ + 1) * d))
    Tendsto (fun M : ℕ ↦ closedFormRateLowerBound M (c / M) σSq β δ H1 Φ aN γ k)
      atTop (nhds L) ∧ 0 < L := by
  intro d L
  have hd : 0 < d := inv_lambdaPlusRankOne_diag_re_pos hβ hδ H1 Φ aN hγ k
  have hden : 0 < σSq * (δ + 1) * d := by positivity
  have hL_pos : 0 < L := Real.logb_pos (by norm_num) (by linarith [div_pos hc hden])
  refine ⟨?_, hL_pos⟩
  have hnum : Tendsto (fun M : ℕ ↦ (c / (M : ℝ)) * ((M : ℝ) - K)) atTop (nhds c) := by
    have hlim : Tendsto (fun M : ℕ ↦ c - c * (K : ℝ) / (M : ℝ)) atTop (nhds (c - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with M hM
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    field_simp
  have harg : Tendsto
      (fun M : ℕ ↦ 1 + (c / (M : ℝ)) * ((M : ℝ) - K) / (σSq * (δ + 1) * d))
      atTop (nhds (1 + c / (σSq * (δ + 1) * d))) :=
    tendsto_const_nhds.add (hnum.div_const (σSq * (δ + 1) * d))
  have harg_pos : 0 < 1 + c / (σSq * (δ + 1) * d) := by positivity
  have hlog : ContinuousAt (fun x : ℝ ↦ Real.logb 2 x) (1 + c / (σSq * (δ + 1) * d)) :=
    (Real.continuousAt_log harg_pos.ne').div_const (Real.log 2)
  exact hlog.tendsto.comp harg

/-- Power-scaling law for `p = 1 / M`: as `M → ∞`, `closedFormRateLowerBound` converges to a
strictly positive constant. -/
theorem corollary1_powerScaling {N K : ℕ} {σSq β δ : ℝ}
    (hσ : 0 < σSq) (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (aN : Fin N → ℂ) {γ : Fin K → ℝ} (hγ : ∀ j, 0 < γ j) (k : Fin K) :
    let d := ((lambdaMatrix β δ H1 γ +
      ((β * δ : ℝ) : ℂ) • (H1ᴴ * Φᴴ * Matrix.vecMulVec aN (star aN) * Φ * H1))⁻¹ k k).re
    let L := Real.logb 2 (1 + 1 / (σSq * (δ + 1) * d))
    Tendsto (fun M : ℕ ↦ closedFormRateLowerBound M (1 / M) σSq β δ H1 Φ aN γ k)
      atTop (nhds L) ∧ 0 < L :=
  tendsto_closedFormRateLowerBound_powerScaling zero_lt_one hσ hβ hδ H1 Φ aN hγ k

/-- Divergence of `closedFormRateLowerBound` to `+∞` as the number of BS antennas `M → ∞`
with fixed transmit power `p > 0`. -/
theorem corollary2_zf_diverges_atTop_M {N K : ℕ} {p σSq β δ : ℝ}
    (hp : 0 < p) (hσ : 0 < σSq) (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (aN : Fin N → ℂ) {γ : Fin K → ℝ} (hγ : ∀ j, 0 < γ j) (k : Fin K) :
    Tendsto (fun M : ℕ ↦ closedFormRateLowerBound M p σSq β δ H1 Φ aN γ k) atTop atTop := by
  have hd := inv_lambdaPlusRankOne_diag_re_pos hβ hδ H1 Φ aN hγ k
  have hden : 0 < σSq * (δ + 1) * ((lambdaMatrix β δ H1 γ +
      ((β * δ : ℝ) : ℂ) • (H1ᴴ * Φᴴ * Matrix.vecMulVec aN (star aN) * Φ * H1))⁻¹ k k).re := by
    positivity
  have hsub : Tendsto (fun M : ℕ ↦ (M : ℝ) - (K : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have harg : Tendsto
      (fun M : ℕ ↦ 1 + p * ((M : ℝ) - K) / (σSq * (δ + 1) * ((lambdaMatrix β δ H1 γ +
        ((β * δ : ℝ) : ℂ) • (H1ᴴ * Φᴴ * Matrix.vecMulVec aN (star aN) * Φ * H1))⁻¹ k k).re))
      atTop atTop := by
    have hmul : Tendsto (fun M : ℕ ↦ ((M : ℝ) - K) * (p / (σSq * (δ + 1) * ((lambdaMatrix β δ H1 γ +
        ((β * δ : ℝ) : ℂ) • (H1ᴴ * Φᴴ * Matrix.vecMulVec aN (star aN) * Φ * H1))⁻¹ k k).re)))
        atTop atTop :=
      hsub.atTop_mul_const (div_pos hp hden)
    refine tendsto_const_nhds.add_atTop (hmul.congr fun M ↦ ?_)
    ring
  exact tendsto_logb_atTop_of_tendsto_atTop harg

/-- Divergence of `closedFormRateLowerBound` to `+∞` as the transmit power `p → ∞` with fixed
BS antenna count `M > K`. -/
theorem corollary2_zf_diverges_atTop_p {N K : ℕ} {M : ℕ} (hMK : K < M)
    {σSq β δ : ℝ} (hσ : 0 < σSq) (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (aN : Fin N → ℂ) {γ : Fin K → ℝ} (hγ : ∀ j, 0 < γ j) (k : Fin K) :
    Tendsto (fun p : ℝ ↦ closedFormRateLowerBound M p σSq β δ H1 Φ aN γ k) atTop atTop := by
  have hd := inv_lambdaPlusRankOne_diag_re_pos hβ hδ H1 Φ aN hγ k
  have hden : 0 < σSq * (δ + 1) * ((lambdaMatrix β δ H1 γ +
      ((β * δ : ℝ) : ℂ) • (H1ᴴ * Φᴴ * Matrix.vecMulVec aN (star aN) * Φ * H1))⁻¹ k k).re := by
    positivity
  have hMK_pos : (0 : ℝ) < (M : ℝ) - K := sub_pos.mpr (Nat.cast_lt.mpr hMK)
  have harg : Tendsto
      (fun p : ℝ ↦ 1 + p * ((M : ℝ) - K) / (σSq * (δ + 1) * ((lambdaMatrix β δ H1 γ +
        ((β * δ : ℝ) : ℂ) • (H1ᴴ * Φᴴ * Matrix.vecMulVec aN (star aN) * Φ * H1))⁻¹ k k).re))
      atTop atTop := by
    have hmul : Tendsto (fun p : ℝ ↦ p * (((M : ℝ) - K) / (σSq * (δ + 1) * ((lambdaMatrix β δ H1 γ +
        ((β * δ : ℝ) : ℂ) • (H1ᴴ * Φᴴ * Matrix.vecMulVec aN (star aN) * Φ * H1))⁻¹ k k).re)))
        atTop atTop :=
      tendsto_id.atTop_mul_const (div_pos hMK_pos hden)
    refine tendsto_const_nhds.add_atTop (hmul.congr fun p ↦ ?_)
    ring
  exact tendsto_logb_atTop_of_tendsto_atTop harg

/-- Instantaneous signal-to-interference-plus-noise ratio (SINR) of user `k` under a maximum-ratio
combining (MRC) linear detector `A = Q`. -/
def mrcSINR {M K : ℕ} (p σSq : ℝ) (Q : Matrix (Fin M) (Fin K) ℂ) (k : Fin K) : ℝ :=
  p * ((Qᴴ * Q) k k).re ^ 2 /
    (p * ∑ j ∈ Finset.univ.erase k, ‖(Qᴴ * Q) k j‖ ^ 2 + σSq * ((Qᴴ * Q) k k).re)

/-- Uniform upper bound on `mrcSINR` by the signal-to-multi-user-interference ratio whenever
multi-user interference is strictly positive. -/
theorem mrcSINR_le_interference_ratio {M K : ℕ} {p σSq : ℝ} (hp : 0 ≤ p) (hσ : 0 ≤ σSq)
    (Q : Matrix (Fin M) (Fin K) ℂ) (k : Fin K)
    (hI : 0 < ∑ j ∈ Finset.univ.erase k, ‖(Qᴴ * Q) k j‖ ^ 2) :
    mrcSINR p σSq Q k ≤
      ((Qᴴ * Q) k k).re ^ 2 / ∑ j ∈ Finset.univ.erase k, ‖(Qᴴ * Q) k j‖ ^ 2 := by
  rw [mrcSINR]
  set S := ((Qᴴ * Q) k k).re
  set I := ∑ j ∈ Finset.univ.erase k, ‖(Qᴴ * Q) k j‖ ^ 2
  have hS : 0 ≤ S :=
    (Complex.nonneg_iff.mp ((Matrix.posSemidef_conjTranspose_mul_self Q).diag_nonneg (i := k))).1
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp only [zero_mul, zero_add, zero_div]
    positivity
  · have hpI : 0 < p * I := mul_pos hp_pos hI
    have hden : p * I ≤ p * I + σSq * S := le_add_of_nonneg_right (mul_nonneg hσ hS)
    calc
      p * S ^ 2 / (p * I + σSq * S)
        ≤ p * S ^ 2 / (p * I) := div_le_div_of_nonneg_left (by positivity) hpI hden
      _ = S ^ 2 / I := by
        rw [mul_div_mul_left _ _ hp_pos.ne']

/-- Uniform boundedness of the MRC rate in `p` under positive multi-user interference versus
eventual strict dominance of the ZF rate lower bound for all sufficiently large `p`. -/
theorem mrc_rate_bounded_vs_zf_diverges {N K M : ℕ} (hMK : K < M)
    {σSq β δ : ℝ} (hσ : 0 < σSq) (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (aN : Fin N → ℂ) {γ : Fin K → ℝ} (hγ : ∀ j, 0 < γ j)
    (Q : Matrix (Fin M) (Fin K) ℂ) (k : Fin K)
    (hI : 0 < ∑ j ∈ Finset.univ.erase k, ‖(Qᴴ * Q) k j‖ ^ 2) :
    let B := Real.logb 2 (1 + ((Qᴴ * Q) k k).re ^ 2 /
      ∑ j ∈ Finset.univ.erase k, ‖(Qᴴ * Q) k j‖ ^ 2)
    (∀ p : ℝ, 0 ≤ p → Real.logb 2 (1 + mrcSINR p σSq Q k) ≤ B) ∧
    (∀ᶠ p : ℝ in atTop,
      Real.logb 2 (1 + mrcSINR p σSq Q k) <
        closedFormRateLowerBound M p σSq β δ H1 Φ aN γ k) := by
  intro B
  have hbound : ∀ p : ℝ, 0 ≤ p → Real.logb 2 (1 + mrcSINR p σSq Q k) ≤ B := by
    intro p hp
    have hS : 0 ≤ ((Qᴴ * Q) k k).re :=
      (Complex.nonneg_iff.mp
        ((Matrix.posSemidef_conjTranspose_mul_self Q).diag_nonneg (i := k))).1
    have hsinr_nonneg : 0 ≤ mrcSINR p σSq Q k := by
      rw [mrcSINR]
      positivity
    exact logb_one_add_le_of_le hsinr_nonneg
      (mrcSINR_le_interference_ratio hp hσ.le Q k hI)
  refine ⟨hbound, ?_⟩
  have hdiv := (corollary2_zf_diverges_atTop_p hMK hσ hβ hδ H1 Φ aN hγ k).eventually
    (eventually_gt_atTop B)
  filter_upwards [eventually_ge_atTop (0 : ℝ), hdiv] with p hp hzf
  exact lt_of_le_of_lt (hbound p hp) hzf

/-- Uniform boundedness of an interference-limited MRC rate sequence in `M` versus eventual
strict dominance of the ZF rate lower bound for all sufficiently large `M`. -/
theorem mrc_rate_bounded_vs_zf_diverges_atTop_M {N K : ℕ}
    {p σSq β δ C : ℝ} (hp : 0 < p) (hσ : 0 < σSq) (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (aN : Fin N → ℂ) {γ : Fin K → ℝ} (hγ : ∀ j, 0 < γ j)
    (Q : (M : ℕ) → Matrix (Fin M) (Fin K) ℂ) (k : Fin K)
    (hMRC : ∀ M : ℕ, mrcSINR p σSq (Q M) k ≤ C) :
    (∀ M : ℕ, Real.logb 2 (1 + mrcSINR p σSq (Q M) k) ≤ Real.logb 2 (1 + C)) ∧
    (∀ᶠ M : ℕ in atTop,
      Real.logb 2 (1 + mrcSINR p σSq (Q M) k) <
        closedFormRateLowerBound M p σSq β δ H1 Φ aN γ k) := by
  have hbound : ∀ M : ℕ,
      Real.logb 2 (1 + mrcSINR p σSq (Q M) k) ≤ Real.logb 2 (1 + C) := by
    intro M
    have hS : 0 ≤ (((Q M)ᴴ * Q M) k k).re :=
      (Complex.nonneg_iff.mp
        ((Matrix.posSemidef_conjTranspose_mul_self (Q M)).diag_nonneg (i := k))).1
    have hsinr_nonneg : 0 ≤ mrcSINR p σSq (Q M) k := by
      rw [mrcSINR]
      positivity
    exact logb_one_add_le_of_le hsinr_nonneg (hMRC M)
  refine ⟨hbound, ?_⟩
  have hdiv := (corollary2_zf_diverges_atTop_M hp hσ hβ hδ H1 Φ aN hγ k).eventually
    (eventually_gt_atTop (Real.logb 2 (1 + C)))
  filter_upwards [hdiv] with M hzf
  exact lt_of_le_of_lt (hbound M) hzf

/-- Reduction of `closedFormRateLowerBound` to the conventional RIS-free ZF rate lower bound
when `β = 0`. -/
theorem corollary3_risFree_eq {N K : ℕ} (M : ℕ) (p σSq : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (aN : Fin N → ℂ) {γ : Fin K → ℝ} (hγ : ∀ j, 0 < γ j) (k : Fin K) :
    closedFormRateLowerBound M p σSq 0 δ H1 Φ aN γ k =
      Real.logb 2 (1 + p * ((M : ℝ) - K) * γ k / σSq) := by
  rw [closedFormRateLowerBound]
  have hW : lambdaMatrix 0 δ H1 γ +
      ((0 * δ : ℝ) : ℂ) • (H1ᴴ * Φᴴ * Matrix.vecMulVec aN (star aN) * Φ * H1) =
      Matrix.diagonal (fun j ↦ (((δ + 1) * γ j : ℝ) : ℂ)) := by
    simp only [lambdaMatrix_def, directPathLossCov_def, zero_mul, Complex.ofReal_zero, zero_smul,
      zero_add, add_zero]
    ext i j
    by_cases hij : i = j <;> simp [hij, Complex.ofReal_mul]
  have hmul : Matrix.diagonal (fun j ↦ (((δ + 1) * γ j : ℝ) : ℂ)) *
      Matrix.diagonal (fun j ↦ ((((δ + 1) * γ j)⁻¹ : ℝ) : ℂ)) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext j
    have hne : (δ + 1) * γ j ≠ 0 := mul_ne_zero (by linarith) (hγ j).ne'
    exact_mod_cast mul_inv_cancel₀ hne
  have hinv : (lambdaMatrix 0 δ H1 γ +
      ((0 * δ : ℝ) : ℂ) • (H1ᴴ * Φᴴ * Matrix.vecMulVec aN (star aN) * Φ * H1))⁻¹ =
      Matrix.diagonal (fun j ↦ ((((δ + 1) * γ j)⁻¹ : ℝ) : ℂ)) := by
    rw [hW]
    exact Matrix.inv_eq_right_inv hmul
  rw [hinv]
  simp only [Matrix.diagonal_apply_eq, Complex.ofReal_re]
  have hδ1 : δ + 1 ≠ 0 := by linarith
  have hγk : γ k ≠ 0 := (hγ k).ne'
  congr 1
  field_simp

/-- Asymptotic `Θ(log₂ M)` rate scaling in the RIS-free case `β = 0` as `M → ∞`. -/
theorem corollary3_risFree_isTheta_logb {N K : ℕ} {p σSq δ : ℝ}
    (hp : 0 < p) (hσ : 0 < σSq) (hδ : 0 ≤ δ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (aN : Fin N → ℂ) {γ : Fin K → ℝ} (hγ : ∀ j, 0 < γ j) (k : Fin K) :
    (fun M : ℕ ↦ closedFormRateLowerBound M p σSq 0 δ H1 Φ aN γ k) =Θ[atTop]
      (fun M : ℕ ↦ Real.logb 2 (M : ℝ)) := by
  simp_rw [corollary3_risFree_eq _ p σSq hδ H1 Φ aN hγ k]
  have hγk : 0 < γ k := hγ k
  refine logb_isTheta_of_tendsto_div tendsto_natCast_atTop_atTop
    (L := p * γ k / σSq) ?_ (by positivity)
  have hlim : Tendsto
      (fun M : ℕ ↦ (1 - (K : ℝ) / (M : ℝ)) * (p * γ k / σSq) + 1 / (M : ℝ))
      atTop (nhds ((1 - 0) * (p * γ k / σSq) + 0)) :=
    ((tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).mul_const
      _).add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [sub_zero, one_mul, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  field_simp
  ring

/-- Asymptotic `O(log₂ M)` rate scaling in the RIS-free case `β = 0` as `M → ∞`. -/
theorem corollary3_risFree_isBigO_logb {N K : ℕ} {p σSq δ : ℝ}
    (hp : 0 < p) (hσ : 0 < σSq) (hδ : 0 ≤ δ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (aN : Fin N → ℂ) {γ : Fin K → ℝ} (hγ : ∀ j, 0 < γ j) (k : Fin K) :
    (fun M : ℕ ↦ closedFormRateLowerBound M p σSq 0 δ H1 Φ aN γ k) =O[atTop]
      (fun M : ℕ ↦ Real.logb 2 (M : ℝ)) :=
  (corollary3_risFree_isTheta_logb hp hσ hδ H1 Φ aN hγ k).isBigO

/-! ### Sherman-Morrison Rank-One Bound, Large-RIS USPA Scaling, and Rician Limits -/

private lemma mul_vecMulVec {m n k : Type*} [Fintype n]
    (M : Matrix m n ℂ) (u : n → ℂ) (v : k → ℂ) :
    M * Matrix.vecMulVec u v = Matrix.vecMulVec (M *ᵥ u) v := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
    mul_assoc]

private lemma vecMulVec_mul_matrix {m n k : Type*} [Fintype n]
    (u : m → ℂ) (v : n → ℂ) (M : Matrix n k ℂ) :
    Matrix.vecMulVec u v * M = Matrix.vecMulVec u (v ᵥ* M) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.vecMul, dotProduct, Finset.mul_sum,
    mul_left_comm, mul_comm]

private lemma vecMulVec_mul_vecMulVec {n : Type*} [Fintype n] (u₁ v₁ u₂ v₂ : n → ℂ) :
    Matrix.vecMulVec u₁ v₁ * Matrix.vecMulVec u₂ v₂ =
      (v₁ ⬝ᵥ u₂) • Matrix.vecMulVec u₁ v₂ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma posDef_inv_quadForm_im_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) (w : n → ℂ) :
    (star w ⬝ᵥ (A⁻¹ *ᵥ w)).im = 0 := by
  have hherm : A⁻¹.IsHermitian := hA.inv.isHermitian
  have hconj : star (star w ⬝ᵥ (A⁻¹ *ᵥ w)) = star w ⬝ᵥ (A⁻¹ *ᵥ w) := by
    conv_lhs =>
      rw [Matrix.star_dotProduct, star_star, Matrix.star_mulVec, hherm.eq,
        ← Matrix.dotProduct_mulVec]
  exact Complex.conj_eq_iff_im.mp hconj

/-- Exact Sherman-Morrison rank-one matrix inverse update for a positive-definite Hermitian matrix
`A` and a nonnegative rank-one perturbation `c • (w * wᴴ)`. -/
theorem shermanMorrison_rankOne_inv {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) (w : n → ℂ) {c : ℝ} (hc : 0 ≤ c) :
    (A + (c : ℂ) • Matrix.vecMulVec w (star w))⁻¹ =
      A⁻¹ - ((c : ℂ) / (1 + (c : ℂ) * (star w ⬝ᵥ (A⁻¹ *ᵥ w)))) •
        Matrix.vecMulVec (A⁻¹ *ᵥ w) (star (A⁻¹ *ᵥ w)) := by
  set s : ℂ := star w ⬝ᵥ (A⁻¹ *ᵥ w)
  have hs_re : 0 ≤ s.re :=
    (Complex.nonneg_iff.mp (hA.inv.posSemidef.dotProduct_mulVec_nonneg w)).1
  have hs_im : s.im = 0 := posDef_inv_quadForm_im_zero hA w
  have hden_re : (1 + (c : ℂ) * s).re = 1 + c * s.re := by
    simp [Complex.add_re, Complex.mul_re, hs_im]
  have hden_ne : (1 : ℂ) + (c : ℂ) * s ≠ 0 := by
    intro hzero
    have hre : (1 + (c : ℂ) * s).re = 0 := by rw [hzero, Complex.zero_re]
    rw [hden_re] at hre
    linarith [mul_nonneg hc hs_re]
  set α : ℂ := (c : ℂ) / (1 + (c : ℂ) * s)
  let _ := hA.isUnit.invertible
  have hstar_Aw : star (A⁻¹ *ᵥ w) = star w ᵥ* A⁻¹ := by
    rw [Matrix.star_mulVec, hA.inv.isHermitian.eq]
  have hAw : A *ᵥ (A⁻¹ *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
  have hmul :
      (A + (c : ℂ) • Matrix.vecMulVec w (star w)) *
        (A⁻¹ - α • Matrix.vecMulVec (A⁻¹ *ᵥ w) (star (A⁻¹ *ᵥ w))) = 1 := by
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, mul_vecMulVec, hAw,
      Matrix.smul_mul, vecMulVec_mul_matrix, ← hstar_Aw, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, vecMulVec_mul_vecMulVec, smul_smul, Matrix.mul_inv_of_invertible]
    have hcoeff : -α + (c : ℂ) - ((c : ℂ) * α) * s = 0 := by
      dsimp [α]; field_simp; ring
    set V := Matrix.vecMulVec w (star (A⁻¹ *ᵥ w))
    calc
      1 - α • V + ((c : ℂ) • V - (((c : ℂ) * α) * s) • V)
        = 1 + (-α + (c : ℂ) - ((c : ℂ) * α) * s) • V := by
          ext i j
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          ring
      _ = 1 := by rw [hcoeff, zero_smul, add_zero]
  exact Matrix.inv_eq_right_inv hmul

/-- Sherman-Morrison diagonal inverse identity and inequality for `A + β δ w wᴴ` when `A` is
positive definite and `0 ≤ β`, `0 ≤ δ`. -/
theorem shermanMorrison_rankOne_inv_diag_re {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) (w : n → ℂ) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (k : n) :
    ((A + ((β * δ : ℝ) : ℂ) • Matrix.vecMulVec w (star w))⁻¹ k k).re =
      (A⁻¹ k k).re -
        β * δ * ‖(A⁻¹ *ᵥ w) k‖ ^ 2 / (1 + β * δ * (star w ⬝ᵥ (A⁻¹ *ᵥ w)).re) ∧
    ((A + ((β * δ : ℝ) : ℂ) • Matrix.vecMulVec w (star w))⁻¹ k k).re ≤ (A⁻¹ k k).re := by
  have hβδ : 0 ≤ β * δ := mul_nonneg hβ hδ
  rw [shermanMorrison_rankOne_inv hA w hβδ]
  set s : ℂ := star w ⬝ᵥ (A⁻¹ *ᵥ w)
  have hs_re : 0 ≤ s.re :=
    (Complex.nonneg_iff.mp (hA.inv.posSemidef.dotProduct_mulVec_nonneg w)).1
  have hs_im : s.im = 0 := posDef_inv_quadForm_im_zero hA w
  have hs_eq : s = (s.re : ℂ) := Complex.ext rfl hs_im
  have hnorm_sq : (A⁻¹ *ᵥ w) k * star ((A⁻¹ *ᵥ w) k) = ((‖(A⁻¹ *ᵥ w) k‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    apply Complex.ext <;> simp
    ring
  have hterm :
      (((β * δ : ℝ) : ℂ) / (1 + ((β * δ : ℝ) : ℂ) * s) *
          ((A⁻¹ *ᵥ w) k * star ((A⁻¹ *ᵥ w) k))).re =
        β * δ * ‖(A⁻¹ *ᵥ w) k‖ ^ 2 / (1 + β * δ * s.re) := by
    rw [hs_eq, hnorm_sq]
    have hcast :
        (((β * δ : ℝ) : ℂ) / (1 + ((β * δ : ℝ) : ℂ) * (s.re : ℂ)) *
          ((‖(A⁻¹ *ᵥ w) k‖ ^ 2 : ℝ) : ℂ)) =
          ((β * δ * ‖(A⁻¹ *ᵥ w) k‖ ^ 2 / (1 + β * δ * s.re) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.ofReal_re, Complex.ofReal_re]
  rw [Matrix.sub_apply, Complex.sub_re, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    smul_eq_mul, hterm]
  refine ⟨rfl, ?_⟩
  have hden : 0 < 1 + β * δ * s.re := by linarith [mul_nonneg hβδ hs_re]
  have hnonneg : 0 ≤ β * δ * ‖(A⁻¹ *ᵥ w) k‖ ^ 2 / (1 + β * δ * s.re) := by positivity
  linarith

/-- Ergodic achievable rate lower bound formulated in terms of `lambdaMatrix` alone. -/
def lambdaRateLowerBound {N K : ℕ} (M : ℕ) (p σSq β δ : ℝ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (γ : Fin K → ℝ) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + p * ((M : ℝ) - K) /
    (σSq * (δ + 1) * ((lambdaMatrix β δ H1 γ)⁻¹ k k).re))

/-- The closed-form ZF rate lower bound dominates `lambdaRateLowerBound` for all parameter
values with `K < M`, `0 ≤ p`, `0 < σSq`, `0 ≤ β`, `0 ≤ δ`, and `∀ j, 0 < γ j`. -/
theorem closedFormRateLowerBound_ge_lambdaRateLowerBound {N K M : ℕ} (hMK : K < M)
    {p σSq β δ : ℝ} (hp : 0 ≤ p) (hσ : 0 < σSq) (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (aN : Fin N → ℂ) {γ : Fin K → ℝ} (hγ : ∀ j, 0 < γ j) (k : Fin K) :
    lambdaRateLowerBound M p σSq β δ H1 γ k ≤
      closedFormRateLowerBound M p σSq β δ H1 Φ aN γ k := by
  rw [lambdaRateLowerBound, closedFormRateLowerBound]
  set w : Fin K → ℂ := (Φ * H1)ᴴ *ᵥ aN
  have hrank :
      H1ᴴ * Φᴴ * Matrix.vecMulVec aN (star aN) * Φ * H1 = Matrix.vecMulVec w (star w) := by
    rw [show H1ᴴ * Φᴴ * Matrix.vecMulVec aN (star aN) * Φ * H1 =
      (Φ * H1)ᴴ * (Matrix.vecMulVec aN (star aN) * (Φ * H1)) by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]]
    rw [vecMulVec_mul_matrix, mul_vecMulVec]
    congr 1
    simp only [w, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  rw [hrank]
  have hΛ : (lambdaMatrix β δ H1 γ).PosDef := posDef_lambdaMatrix hβ hδ H1 hγ
  have hW : (lambdaMatrix β δ H1 γ +
      ((β * δ : ℝ) : ℂ) • Matrix.vecMulVec w (star w)).PosDef :=
    Matrix.PosDef.add_posSemidef hΛ
      ((Matrix.posSemidef_vecMulVec_self_star w).smul
        (Complex.zero_le_real.mpr (mul_nonneg hβ hδ)))
  have hdiag_le :
      ((lambdaMatrix β δ H1 γ + ((β * δ : ℝ) : ℂ) • Matrix.vecMulVec w (star w))⁻¹ k k).re ≤
        ((lambdaMatrix β δ H1 γ)⁻¹ k k).re :=
    (shermanMorrison_rankOne_inv_diag_re hΛ w hβ hδ k).2
  have hdiagΛ : 0 < ((lambdaMatrix β δ H1 γ)⁻¹ k k).re :=
    (Complex.pos_iff.mp hΛ.inv.diag_pos).1
  have hdiagW : 0 < ((lambdaMatrix β δ H1 γ +
      ((β * δ : ℝ) : ℂ) • Matrix.vecMulVec w (star w))⁻¹ k k).re :=
    (Complex.pos_iff.mp hW.inv.diag_pos).1
  have hσδ : 0 < σSq * (δ + 1) := mul_pos hσ (by linarith)
  have hdenΛ : 0 < σSq * (δ + 1) * ((lambdaMatrix β δ H1 γ)⁻¹ k k).re := mul_pos hσδ hdiagΛ
  have hdenW : 0 < σSq * (δ + 1) * ((lambdaMatrix β δ H1 γ +
      ((β * δ : ℝ) : ℂ) • Matrix.vecMulVec w (star w))⁻¹ k k).re := mul_pos hσδ hdiagW
  have hMK_pos : (0 : ℝ) < (M : ℝ) - K := sub_pos.mpr (Nat.cast_lt.mpr hMK)
  have hpMK : 0 ≤ p * ((M : ℝ) - K) := mul_nonneg hp hMK_pos.le
  refine logb_one_add_le_of_le (div_nonneg hpMK hdenΛ.le) ?_
  refine div_le_div_of_nonneg_left hpMK hdenW ?_
  exact mul_le_mul_of_nonneg_left hdiag_le hσδ.le

/-- Large-RIS asymptotic approximation of the ZF ergodic rate lower bound under a uniform
squared planar array (USPA) user-RIS channel. -/
def uspaApproxRate (M N K : ℕ) (p σSq β δ αk γk : ℝ) : ℝ :=
  Real.logb 2 (1 + (p * ((M : ℝ) - K) / σSq) * ((N : ℝ) * αk * β / (δ + 1) + γk))

private lemma norm_sum_pow_le_of_norm_eq_one {z : ℂ} (hz1 : ‖z‖ = 1) (hz : z ≠ 1) (n : ℕ) :
    ‖∑ x : Fin n, z ^ (x : ℕ)‖ ≤ 2 / ‖z - 1‖ := by
  rw [Fin.sum_univ_eq_sum_range]
  have hmul : (∑ x ∈ Finset.range n, z ^ x) * (z - 1) = z ^ n - 1 := geom_sum_mul z n
  have hnorm_mul : ‖∑ x ∈ Finset.range n, z ^ x‖ * ‖z - 1‖ = ‖z ^ n - 1‖ := by
    rw [← norm_mul, hmul]
  have htri : ‖z ^ n - 1‖ ≤ 2 := by
    calc
      ‖z ^ n - 1‖ ≤ ‖z ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖z‖ ^ n + 1 := by rw [norm_pow, norm_one]
      _ = 2 := by rw [hz1, one_pow]; norm_num
  have hpos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  exact (le_div_iff₀ hpos).mpr (by linarith)

private lemma norm_sum_pow_le_nat_of_norm_eq_one {z : ℂ} (hz1 : ‖z‖ = 1) (n : ℕ) :
    ‖∑ x : Fin n, z ^ (x : ℕ)‖ ≤ (n : ℝ) := by
  calc
    ‖∑ x : Fin n, z ^ (x : ℕ)‖ ≤ ∑ x : Fin n, ‖z ^ (x : ℕ)‖ := norm_sum_le _ _
    _ = ∑ _x : Fin n, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [norm_pow, hz1, one_pow]
    _ = (n : ℝ) := by simp

private lemma conjTranspose_mul_uspaChannelH1_offDiag (sN K : ℕ) (d lam : ℝ)
    (α φa φe : Fin K → ℝ) (i j : Fin K) :
    ((uspaChannelH1 sN K d lam α φa φe)ᴴ * uspaChannelH1 sN K d lam α φa φe) i j =
      (√(α i) : ℂ) * (√(α j) : ℂ) *
        (∑ x : Fin sN,
          (Complex.exp (Complex.I * (2 * Real.pi * (d / lam) *
            (Real.sin (φe j) * Real.sin (φa j) -
              Real.sin (φe i) * Real.sin (φa i))))) ^ (x : ℕ)) *
        (∑ y : Fin sN,
          (Complex.exp (Complex.I * (2 * Real.pi * (d / lam) *
            (Real.cos (φe j) - Real.cos (φe i))))) ^ (y : ℕ)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, uspaChannelH1_apply, star_mul,
    Complex.star_def, Complex.conj_ofReal, uspaArrayResponseVec_apply]
  have hreindex :
      (∑ n : Fin (sN * sN),
        ((starRingEnd ℂ) (uspaArrayResponse sN d lam (φa i) (φe i) (finProdFinEquiv.symm n)) *
          (√(α i) : ℂ)) *
        ((√(α j) : ℂ) * uspaArrayResponse sN d lam (φa j) (φe j) (finProdFinEquiv.symm n))) =
      (√(α i) : ℂ) * (√(α j) : ℂ) *
        (∑ x : Fin sN, ∑ y : Fin sN,
          star (uspaArrayResponse sN d lam (φa i) (φe i) (x, y)) *
            uspaArrayResponse sN d lam (φa j) (φe j) (x, y)) := by
    rw [Fintype.sum_equiv finProdFinEquiv.symm _
      (fun xy : Fin sN × Fin sN ↦
        ((starRingEnd ℂ) (uspaArrayResponse sN d lam (φa i) (φe i) xy) * (√(α i) : ℂ)) *
        ((√(α j) : ℂ) * uspaArrayResponse sN d lam (φa j) (φe j) xy)) (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp only [Complex.star_def]
    ring
  rw [hreindex]
  set zx := Complex.exp (Complex.I * (2 * Real.pi * (d / lam) *
    (Real.sin (φe j) * Real.sin (φa j) - Real.sin (φe i) * Real.sin (φa i))))
  set zy := Complex.exp (Complex.I * (2 * Real.pi * (d / lam) *
    (Real.cos (φe j) - Real.cos (φe i))))
  have hterm : ∀ x y : Fin sN,
      star (uspaArrayResponse sN d lam (φa i) (φe i) (x, y)) *
        uspaArrayResponse sN d lam (φa j) (φe j) (x, y) =
        zx ^ (x : ℕ) * zy ^ (y : ℕ) := by
    intro x y
    rw [uspaArrayResponse_apply, uspaArrayResponse_apply, Complex.star_def, ← Complex.exp_conj]
    have hconj :
        (starRingEnd ℂ) (Complex.I * (2 * Real.pi * (d / lam) *
          ((x : ℝ) * Real.sin (φe i) * Real.sin (φa i) + (y : ℝ) * Real.cos (φe i)))) =
          -(Complex.I * (2 * Real.pi * (d / lam) *
            ((x : ℝ) * Real.sin (φe i) * Real.sin (φa i) + (y : ℝ) * Real.cos (φe i)))) := by
      have hreal :
          Complex.I * (2 * Real.pi * (d / lam) *
            ((x : ℝ) * Real.sin (φe i) * Real.sin (φa i) + (y : ℝ) * Real.cos (φe i))) =
            Complex.I * ((2 * Real.pi * (d / lam) *
              ((x : ℝ) * Real.sin (φe i) * Real.sin (φa i) +
                (y : ℝ) * Real.cos (φe i)) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hreal, map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    have hx_eq :
        Complex.I * (2 * Real.pi * (d / lam) *
          ((x : ℝ) * Real.sin (φe j) * Real.sin (φa j) -
            (x : ℝ) * Real.sin (φe i) * Real.sin (φa i))) =
          ((x : ℕ) : ℂ) * (Complex.I * (2 * Real.pi * (d / lam) *
            (Real.sin (φe j) * Real.sin (φa j) - Real.sin (φe i) * Real.sin (φa i)))) := by
      push_cast; ring
    have hy_eq :
        Complex.I * (2 * Real.pi * (d / lam) *
          ((y : ℝ) * Real.cos (φe j) - (y : ℝ) * Real.cos (φe i))) =
          ((y : ℕ) : ℂ) * (Complex.I * (2 * Real.pi * (d / lam) *
            (Real.cos (φe j) - Real.cos (φe i)))) := by
      push_cast; ring
    rw [hconj, ← Complex.exp_add]
    have hsum_exp :
        -(Complex.I * (2 * Real.pi * (d / lam) *
          ((x : ℝ) * Real.sin (φe i) * Real.sin (φa i) + (y : ℝ) * Real.cos (φe i)))) +
        Complex.I * (2 * Real.pi * (d / lam) *
          ((x : ℝ) * Real.sin (φe j) * Real.sin (φa j) + (y : ℝ) * Real.cos (φe j))) =
        Complex.I * (2 * Real.pi * (d / lam) *
          ((x : ℝ) * Real.sin (φe j) * Real.sin (φa j) -
            (x : ℝ) * Real.sin (φe i) * Real.sin (φa i))) +
        Complex.I * (2 * Real.pi * (d / lam) *
          ((y : ℝ) * Real.cos (φe j) - (y : ℝ) * Real.cos (φe i))) := by
      push_cast; ring
    rw [hsum_exp, Complex.exp_add, hx_eq, hy_eq, Complex.exp_nat_mul, Complex.exp_nat_mul]
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]

private lemma exp_I_mul_sub_ne_one {a b : ℂ}
    (h : Complex.exp (Complex.I * a) ≠ Complex.exp (Complex.I * b)) :
    Complex.exp (Complex.I * (b - a)) ≠ 1 := by
  intro heq
  apply h
  rw [mul_sub, Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)] at heq
  exact heq.symm

/-- Asymptotic diagonalization of the normalized USPA Gram matrix `(1 / sN²) • (H₁ᴴ * H₁)` to
`diag(α₁, ..., α_K)` as `sN → ∞` when distinct users have distinct USPA spatial phase factors. -/
theorem tendsto_inv_sq_mul_uspaChannelH1_conjTranspose_mul {K : ℕ} (d lam : ℝ)
    {α : Fin K → ℝ} (hα : ∀ j, 0 ≤ α j) (φa φe : Fin K → ℝ)
    (hAngles : ∀ i j : Fin K, i ≠ j →
      Complex.exp (Complex.I * (2 * Real.pi * (d / lam) *
        (Real.sin (φe i) * Real.sin (φa i)))) ≠
      Complex.exp (Complex.I * (2 * Real.pi * (d / lam) *
        (Real.sin (φe j) * Real.sin (φa j)))) ∨
      Complex.exp (Complex.I * (2 * Real.pi * (d / lam) * Real.cos (φe i))) ≠
      Complex.exp (Complex.I * (2 * Real.pi * (d / lam) * Real.cos (φe j))))
    (i j : Fin K) :
    Tendsto (fun sN : ℕ ↦ (((1 : ℂ) / (sN : ℂ) ^ 2) •
      ((uspaChannelH1 sN K d lam α φa φe)ᴴ * uspaChannelH1 sN K d lam α φa φe)) i j)
      atTop (nhds ((Matrix.diagonal fun m ↦ (α m : ℂ)) i j)) := by
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with sN hsN
    rw [Matrix.smul_apply, smul_eq_mul,
      conjTranspose_mul_uspaChannelH1_diag sN K d lam α φa φe i (hα i)]
    have hsN0 : (sN : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hsN.ne'
    push_cast; field_simp
  · simp only [Matrix.diagonal_apply_ne _ hij]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set θx : ℝ := 2 * Real.pi * (d / lam) *
      (Real.sin (φe j) * Real.sin (φa j) - Real.sin (φe i) * Real.sin (φa i))
    set θy : ℝ := 2 * Real.pi * (d / lam) * (Real.cos (φe j) - Real.cos (φe i))
    set zx : ℂ := Complex.exp (Complex.I * (2 * Real.pi * (d / lam) *
      (Real.sin (φe j) * Real.sin (φa j) - Real.sin (φe i) * Real.sin (φa i))))
    set zy : ℂ := Complex.exp (Complex.I * (2 * Real.pi * (d / lam) *
      (Real.cos (φe j) - Real.cos (φe i))))
    have hzx1 : ‖zx‖ = 1 := by
      have hzx_eq : zx = Complex.exp ((θx : ℂ) * Complex.I) := by
        dsimp only [zx, θx]; congr 1; push_cast; ring
      rw [hzx_eq]
      exact Complex.norm_exp_ofReal_mul_I θx
    have hzy1 : ‖zy‖ = 1 := by
      have hzy_eq : zy = Complex.exp ((θy : ℂ) * Complex.I) := by
        dsimp only [zy, θy]; congr 1; push_cast; ring
      rw [hzy_eq]
      exact Complex.norm_exp_ofReal_mul_I θy
    have hne : zx ≠ 1 ∨ zy ≠ 1 := by
      rcases hAngles i j hij with hx | hy
      · left; dsimp only [zx]
        convert exp_I_mul_sub_ne_one hx using 2; ring
      · right; dsimp only [zy]
        convert exp_I_mul_sub_ne_one hy using 2; ring
    obtain ⟨C, hC_nonneg, hC_bound⟩ :
        ∃ C : ℝ, 0 ≤ C ∧ ∀ sN : ℕ,
          ‖(∑ x : Fin sN, zx ^ (x : ℕ)) * (∑ y : Fin sN, zy ^ (y : ℕ))‖ ≤ C * (sN : ℝ) := by
      rcases hne with hzx | hzy
      · refine ⟨2 / ‖zx - 1‖, by positivity, fun sN ↦ ?_⟩
        rw [norm_mul]
        exact mul_le_mul (norm_sum_pow_le_of_norm_eq_one hzx1 hzx sN)
          (norm_sum_pow_le_nat_of_norm_eq_one hzy1 sN) (norm_nonneg _) (by positivity)
      · refine ⟨2 / ‖zy - 1‖, by positivity, fun sN ↦ ?_⟩
        rw [norm_mul, mul_comm (2 / ‖zy - 1‖) (sN : ℝ)]
        exact mul_le_mul (norm_sum_pow_le_nat_of_norm_eq_one hzx1 sN)
          (norm_sum_pow_le_of_norm_eq_one hzy1 hzy sN) (norm_nonneg _) (by positivity)
    have hlim : Tendsto (fun sN : ℕ ↦ (√(α i) * √(α j) * C) / (sN : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with sN hsN
    rw [Matrix.smul_apply, smul_eq_mul, conjTranspose_mul_uspaChannelH1_offDiag]
    have hsN_pos : (0 : ℝ) < (sN : ℝ) := Nat.cast_pos.mpr hsN
    have hnorm_eq :
        ‖((1 : ℂ) / (sN : ℂ) ^ 2) * ((√(α i) : ℂ) * (√(α j) : ℂ) *
          (∑ x : Fin sN, zx ^ (x : ℕ)) * (∑ y : Fin sN, zy ^ (y : ℕ)))‖ =
          (√(α i) * √(α j) *
            ‖(∑ x : Fin sN, zx ^ (x : ℕ)) * (∑ y : Fin sN, zy ^ (y : ℕ))‖) / (sN : ℝ) ^ 2 := by
      rw [mul_assoc ((√(α i) : ℂ) * (√(α j) : ℂ)), norm_mul,
        norm_mul ((√(α i) : ℂ) * (√(α j) : ℂ)), norm_mul (√(α i) : ℂ) (√(α j) : ℂ),
        norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      ring
    rw [hnorm_eq]
    calc
      (√(α i) * √(α j) * ‖(∑ x : Fin sN, zx ^ (x : ℕ)) * (∑ y : Fin sN, zy ^ (y : ℕ))‖) /
          (sN : ℝ) ^ 2
        ≤ (√(α i) * √(α j) * (C * (sN : ℝ))) / (sN : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hC_bound sN) (by positivity))
            (by positivity)
      _ = (√(α i) * √(α j) * C) / (sN : ℝ) := by
          have hsN0 : (sN : ℝ) ≠ 0 := hsN_pos.ne'; field_simp

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ) (L : ι → ℂ)
    (hf : ∀ x ∈ s, Tendsto (f x) atTop (nhds (L x))) :
    Tendsto (fun n ↦ ∑ x ∈ s, f x n) atTop (nhds (∑ x ∈ s, L x)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma tendsto_prod_finset {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ) (L : ι → ℂ)
    (hf : ∀ x ∈ s, Tendsto (f x) atTop (nhds (L x))) :
    Tendsto (fun n ↦ ∏ x ∈ s, f x n) atTop (nhds (∏ x ∈ s, L x)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma tendsto_natCast_sq_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2) atTop atTop :=
  (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop).congr
    fun n ↦ (sq (n : ℝ)).symm

private lemma tendsto_matrix_det {K : ℕ} {M : ℕ → Matrix (Fin K) (Fin K) ℂ}
    {L : Matrix (Fin K) (Fin K) ℂ}
    (hM : ∀ i j : Fin K, Tendsto (fun n ↦ M n i j) atTop (nhds (L i j))) :
    Tendsto (fun n ↦ (M n).det) atTop (nhds L.det) := by
  simp_rw [Matrix.det_apply']
  refine tendsto_sum_finset (Finset.univ : Finset (Equiv.Perm (Fin K))) _ _ fun σ _ ↦ ?_
  exact tendsto_const_nhds.mul (tendsto_prod_finset Finset.univ _ _ fun i _ ↦ hM (σ i) i)

private lemma tendsto_matrix_adjugate {K : ℕ} {M : ℕ → Matrix (Fin K) (Fin K) ℂ}
    {L : Matrix (Fin K) (Fin K) ℂ}
    (hM : ∀ i j : Fin K, Tendsto (fun n ↦ M n i j) atTop (nhds (L i j))) (i j : Fin K) :
    Tendsto (fun n ↦ (M n).adjugate i j) atTop (nhds (L.adjugate i j)) := by
  simp_rw [Matrix.adjugate_apply]
  refine tendsto_matrix_det fun r c ↦ ?_
  simp only [Matrix.updateRow_apply]
  split_ifs <;> [exact tendsto_const_nhds; exact hM r c]

private lemma tendsto_matrix_inv_entry {K : ℕ} {M : ℕ → Matrix (Fin K) (Fin K) ℂ}
    {L : Matrix (Fin K) (Fin K) ℂ}
    (hM : ∀ i j : Fin K, Tendsto (fun n ↦ M n i j) atTop (nhds (L i j)))
    (hdet : L.det ≠ 0) (i j : Fin K) :
    Tendsto (fun n ↦ (M n)⁻¹ i j) atTop (nhds (L⁻¹ i j)) := by
  simp_rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  exact ((continuousAt_inv₀ hdet).tendsto.comp (tendsto_matrix_det hM)).mul
    (tendsto_matrix_adjugate hM i j)

/-- Asymptotic rate equivalence between `lambdaRateLowerBound` (with `N = sN²` USPA elements)
and `uspaApproxRate` as `sN → ∞`. -/
theorem tendsto_lambdaRateLowerBound_sub_uspaApproxRate {K M : ℕ} (hMK : K < M)
    {p σSq β δ : ℝ} (d lam : ℝ) (hp : 0 ≤ p) (hσ : 0 < σSq) (hβ : 0 < β) (hδ : 0 ≤ δ)
    {α φa φe γ : Fin K → ℝ} (hα : ∀ j, 0 < α j) (hγ : ∀ j, 0 < γ j)
    (hAngles : ∀ i j : Fin K, i ≠ j →
      Complex.exp (Complex.I * (2 * Real.pi * (d / lam) *
        (Real.sin (φe i) * Real.sin (φa i)))) ≠
      Complex.exp (Complex.I * (2 * Real.pi * (d / lam) *
        (Real.sin (φe j) * Real.sin (φa j)))) ∨
      Complex.exp (Complex.I * (2 * Real.pi * (d / lam) * Real.cos (φe i))) ≠
      Complex.exp (Complex.I * (2 * Real.pi * (d / lam) * Real.cos (φe j))))
    (k : Fin K) :
    Tendsto (fun sN : ℕ ↦
      |lambdaRateLowerBound M p σSq β δ (uspaChannelH1 sN K d lam α φa φe) γ k -
        uspaApproxRate M (sN * sN) K p σSq β δ (α k) (γ k)|) atTop (nhds 0) := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp [lambdaRateLowerBound, uspaApproxRate]
  let H1 : (sN : ℕ) → Matrix (Fin (sN * sN)) (Fin K) ℂ :=
    fun sN ↦ uspaChannelH1 sN K d lam α φa φe
  let Mmat : ℕ → Matrix (Fin K) (Fin K) ℂ :=
    fun sN ↦ ((1 : ℂ) / (sN : ℂ) ^ 2) • lambdaMatrix β δ (H1 sN) γ
  let Dlim : Matrix (Fin K) (Fin K) ℂ := Matrix.diagonal fun j ↦ ((β * α j : ℝ) : ℂ)
  have hMmat_lim : ∀ i j : Fin K, Tendsto (fun sN ↦ Mmat sN i j) atTop (nhds (Dlim i j)) := by
    intro i j
    have hgram := tendsto_inv_sq_mul_uspaChannelH1_conjTranspose_mul d lam
      (fun m ↦ (hα m).le) φa φe hAngles i j
    have hdiag_lim : Tendsto
        (fun sN : ℕ ↦ (((δ + 1 : ℝ) : ℂ) / (sN : ℂ) ^ 2) * directPathLossCov γ i j)
        atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hdom := (tendsto_const_nhds (x := (δ + 1) * ‖directPathLossCov γ i j‖)).div_atTop
        tendsto_natCast_sq_atTop
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom
      filter_upwards [eventually_gt_atTop 0] with sN hsN
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_pow,
        Complex.norm_natCast, div_mul_eq_mul_div]
    have hsum := ((tendsto_const_nhds (x := (β : ℂ))).mul hgram).add hdiag_lim
    rw [show (β : ℂ) * (Matrix.diagonal fun m ↦ (α m : ℂ)) i j + 0 = Dlim i j by
      by_cases hij : i = j <;> simp [Dlim, hij, Complex.ofReal_mul]] at hsum
    refine hsum.congr fun sN ↦ ?_
    simp only [Mmat, lambdaMatrix_def, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  have hD_det : Dlim.det ≠ 0 := by
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    intro j _; exact_mod_cast (mul_pos hβ (hα j)).ne'
  have hD_inv : Dlim⁻¹ k k = (((β * α k)⁻¹ : ℝ) : ℂ) := by
    have hmul : Dlim * Matrix.diagonal (fun j ↦ (((β * α j)⁻¹ : ℝ) : ℂ)) = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext j; exact_mod_cast mul_inv_cancel₀ (mul_pos hβ (hα j)).ne'
    rw [Matrix.inv_eq_right_inv hmul, Matrix.diagonal_apply_eq]
  have hMinv : Tendsto (fun sN ↦ (Mmat sN)⁻¹ k k) atTop (nhds (((β * α k)⁻¹ : ℝ) : ℂ)) := by
    simpa only [hD_inv] using tendsto_matrix_inv_entry hMmat_lim hD_det k k
  let u : ℕ → ℝ := fun sN ↦ (sN : ℝ) ^ 2 * ((lambdaMatrix β δ (H1 sN) γ)⁻¹ k k).re
  have hu_lim : Tendsto u atTop (nhds ((β * α k)⁻¹)) := by
    have hre : Tendsto (fun sN ↦ ((Mmat sN)⁻¹ k k).re) atTop (nhds ((β * α k)⁻¹)) := by
      simpa only [Complex.ofReal_re, Function.comp_def] using
        Complex.continuous_re.continuousAt.tendsto.comp hMinv
    refine hre.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with sN hsN
    have hsN0 : ((1 : ℂ) / (sN : ℂ) ^ 2) ≠ 0 := by
      have : (sN : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hsN.ne'; positivity
    dsimp [Mmat]; rw [matrix_inv_smul_of_ne_zero hsN0]
    simp only [one_div, inv_inv, Matrix.smul_apply, smul_eq_mul, u]
    rw [show (sN : ℂ) ^ 2 = (((sN : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  set cr : ℝ := p * ((M : ℝ) - K) / σSq
  have hMK_pos : (0 : ℝ) < (M : ℝ) - K := sub_pos.mpr (Nat.cast_lt.mpr hMK)
  have hcr : 0 < cr := by positivity
  have hαk : 0 < α k := hα k
  have hγk : 0 < γ k := hγ k
  set Llim : ℝ := cr * α k * β / (δ + 1)
  have hLlim : 0 < Llim := by positivity
  let A : ℕ → ℝ := fun sN ↦ 1 + cr * (sN : ℝ) ^ 2 / ((δ + 1) * u sN)
  let B : ℕ → ℝ := fun sN ↦ 1 + cr * ((sN : ℝ) ^ 2 * α k * β / (δ + 1) + γ k)
  have hA_div : Tendsto (fun sN : ℕ ↦ A sN / (sN : ℝ) ^ 2) atTop (nhds Llim) := by
    have hden_lim := (tendsto_const_nhds (x := δ + 1)).mul hu_lim
    have hden_ne : (δ + 1) * (β * α k)⁻¹ ≠ 0 := by positivity
    have hq_lim : Tendsto (fun sN : ℕ ↦ cr / ((δ + 1) * u sN)) atTop (nhds Llim) := by
      have h := (tendsto_const_nhds (x := cr)).div hden_lim hden_ne
      rwa [show cr / ((δ + 1) * (β * α k)⁻¹) = Llim by dsimp [Llim]; field_simp] at h
    have hsum := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_sq_atTop).add hq_lim
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with sN hsN
    have hsN0 : (sN : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hsN.ne'; dsimp [A]; field_simp
  have hB_div : Tendsto (fun sN : ℕ ↦ B sN / (sN : ℝ) ^ 2) atTop (nhds Llim) := by
    have hsum := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_sq_atTop).add
      ((tendsto_const_nhds (x := cr)).mul ((tendsto_const_nhds (x := α k * β / (δ + 1))).add
        ((tendsto_const_nhds (x := γ k)).div_atTop tendsto_natCast_sq_atTop)))
    rw [show 0 + cr * (α k * β / (δ + 1) + 0) = Llim by dsimp [Llim]; ring] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with sN hsN
    have hsN0 : (sN : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hsN.ne'; dsimp [B]; field_simp
  have hAB_ratio : Tendsto (fun sN : ℕ ↦ A sN / B sN) atTop (nhds 1) := by
    have hdiv := hA_div.div hB_div hLlim.ne'
    rw [div_self hLlim.ne'] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with sN hsN
    have hsN0 : (sN : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hsN.ne'
    dsimp only [Pi.div_apply]; field_simp
  have hlog_sub : Tendsto (fun sN : ℕ ↦ Real.logb 2 (A sN) - Real.logb 2 (B sN))
      atTop (nhds 0) := by
    have hlog1 : Tendsto (fun sN : ℕ ↦ Real.logb 2 (A sN / B sN)) atTop (nhds (Real.logb 2 1)) :=
      ((Real.continuousAt_log one_ne_zero).div_const (Real.log 2)).tendsto.comp hAB_ratio
    rw [Real.logb_one] at hlog1
    refine hlog1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with sN hsN
    have hΛ : (lambdaMatrix β δ (H1 sN) γ).PosDef := posDef_lambdaMatrix hβ.le hδ (H1 sN) hγ
    have hdiag : 0 < ((lambdaMatrix β δ (H1 sN) γ)⁻¹ k k).re :=
      (Complex.pos_iff.mp hΛ.inv.diag_pos).1
    have hu_pos : 0 < u sN := by dsimp [u]; positivity
    have hA_pos : 0 < A sN := by dsimp [A]; positivity
    have hB_pos : 0 < B sN := by dsimp [B]; positivity
    exact @Real.logb_div 2 (A sN) (B sN) hA_pos.ne' hB_pos.ne'
  have habs : Tendsto (fun sN : ℕ ↦ |Real.logb 2 (A sN) - Real.logb 2 (B sN)|)
      atTop (nhds |0|) :=
    continuous_abs.continuousAt.tendsto.comp hlog_sub
  rw [abs_zero] at habs
  refine habs.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with sN hsN
  have hsN0 : (sN : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hsN.ne'
  have hlam_eq : lambdaRateLowerBound M p σSq β δ (H1 sN) γ k = Real.logb 2 (A sN) := by
    rw [lambdaRateLowerBound]; dsimp [A, u, cr]; congr 1; field_simp
  have huspa_eq : uspaApproxRate M (sN * sN) K p σSq β δ (α k) (γ k) = Real.logb 2 (B sN) := by
    rw [uspaApproxRate]; dsimp [B, cr]; push_cast; ring_nf
  rw [hlam_eq, huspa_eq]

/-- Positivity of `uspaApproxRate` when `K < M`, `0 < N`, `0 < p`, `0 < σSq`, `0 < β`, `0 ≤ δ`,
`0 < αk`, and `0 ≤ γk`. -/
theorem uspaApproxRate_pos {M N K : ℕ} (hMK : K < M) (hN : 0 < N)
    {p σSq β δ αk γk : ℝ} (hp : 0 < p) (hσ : 0 < σSq) (hβ : 0 < β) (hδ : 0 ≤ δ)
    (hα : 0 < αk) (hγ : 0 ≤ γk) :
    0 < uspaApproxRate M N K p σSq β δ αk γk := by
  rw [uspaApproxRate]
  have hMK_pos : (0 : ℝ) < (M : ℝ) - K := sub_pos.mpr (Nat.cast_lt.mpr hMK)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hterm : 0 < (p * ((M : ℝ) - K) / σSq) * ((N : ℝ) * αk * β / (δ + 1) + γk) := by positivity
  exact Real.logb_pos (by norm_num) (by linarith)

/-- Joint `Θ(log₂(M N))` scaling of `uspaApproxRate` as `(M, N) → (∞, ∞)`. -/
theorem uspaApproxRate_isTheta_logb_mul (K : ℕ) {p σSq β δ αk : ℝ} (γk : ℝ)
    (hp : 0 < p) (hσ : 0 < σSq) (hβ : 0 < β) (hδ : 0 ≤ δ) (hα : 0 < αk) :
    (fun mn : ℕ × ℕ ↦ uspaApproxRate mn.1 mn.2 K p σSq β δ αk γk) =Θ[atTop ×ˢ atTop]
      (fun mn : ℕ × ℕ ↦ Real.logb 2 ((mn.1 : ℝ) * (mn.2 : ℝ))) := by
  simp_rw [uspaApproxRate]
  have hM : Tendsto (fun mn : ℕ × ℕ ↦ (mn.1 : ℝ)) (atTop ×ˢ atTop) atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_fst
  have hN : Tendsto (fun mn : ℕ × ℕ ↦ (mn.2 : ℝ)) (atTop ×ˢ atTop) atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_snd
  have hMN := hM.atTop_mul_atTop₀ hN
  refine logb_isTheta_of_tendsto_div hMN (L := p * αk * β / (σSq * (δ + 1))) ?_ (by positivity)
  have h1 : Tendsto (fun mn : ℕ × ℕ ↦ (1 : ℝ) / ((mn.1 : ℝ) * (mn.2 : ℝ)))
      (atTop ×ˢ atTop) (nhds 0) := tendsto_const_nhds.div_atTop hMN
  have h2 : Tendsto
      (fun mn : ℕ × ℕ ↦ (p / σSq) * (1 - (K : ℝ) / (mn.1 : ℝ)) *
        (αk * β / (δ + 1) + γk / (mn.2 : ℝ)))
      (atTop ×ˢ atTop) (nhds ((p / σSq) * (1 - 0) * (αk * β / (δ + 1) + 0))) :=
    (tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hM))).mul
      (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hN))
  have hsum := h1.add h2
  have hδ1 : δ + 1 ≠ 0 := by linarith
  rw [show 0 + (p / σSq) * (1 - 0) * (αk * β / (δ + 1) + 0) =
    p * αk * β / (σSq * (δ + 1)) by field_simp; ring] at hsum
  refine hsum.congr' ?_
  filter_upwards [hM.eventually (eventually_gt_atTop 0),
    hN.eventually (eventually_gt_atTop 0)] with mn hm hn
  have hm0 : (mn.1 : ℝ) ≠ 0 := hm.ne'; have hn0 : (mn.2 : ℝ) ≠ 0 := hn.ne'; field_simp

/-- Joint `O(log₂(M N))` scaling of `uspaApproxRate` as `(M, N) → (∞, ∞)`. -/
theorem uspaApproxRate_isBigO_logb_mul (K : ℕ) {p σSq β δ αk : ℝ} (γk : ℝ)
    (hp : 0 < p) (hσ : 0 < σSq) (hβ : 0 < β) (hδ : 0 ≤ δ) (hα : 0 < αk) :
    (fun mn : ℕ × ℕ ↦ uspaApproxRate mn.1 mn.2 K p σSq β δ αk γk) =O[atTop ×ˢ atTop]
      (fun mn : ℕ × ℕ ↦ Real.logb 2 ((mn.1 : ℝ) * (mn.2 : ℝ))) :=
  (uspaApproxRate_isTheta_logb_mul K γk hp hσ hβ hδ hα).isBigO

/-- `Θ(log₂(M N))` scaling of `uspaApproxRate` as `M → ∞` for fixed `N > 0`. -/
theorem uspaApproxRate_isTheta_logb_mul_M {N K : ℕ} (hN : 0 < N) {p σSq β δ αk γk : ℝ}
    (hp : 0 < p) (hσ : 0 < σSq) (hβ : 0 < β) (hδ : 0 ≤ δ) (hα : 0 < αk) (hγ : 0 ≤ γk) :
    (fun M : ℕ ↦ uspaApproxRate M N K p σSq β δ αk γk) =Θ[atTop]
      (fun M : ℕ ↦ Real.logb 2 ((M : ℝ) * (N : ℝ))) := by
  simp_rw [uspaApproxRate]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hMN := tendsto_natCast_atTop_atTop.atTop_mul_const hN_pos
  set C := (N : ℝ) * αk * β / (δ + 1) + γk
  refine logb_isTheta_of_tendsto_div hMN (L := p * C / (σSq * (N : ℝ))) ?_ (by positivity)
  have hsum : Tendsto (fun M : ℕ ↦ (1 - (K : ℝ) / (M : ℝ)) * (p * C / (σSq * (N : ℝ))) +
      1 / ((M : ℝ) * (N : ℝ))) atTop (nhds ((1 - 0) * (p * C / (σSq * (N : ℝ))) + 0)) :=
    ((tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).mul_const
      _).add (tendsto_const_nhds.div_atTop hMN)
  rw [sub_zero, one_mul, add_zero] at hsum; refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hN0 : (N : ℝ) ≠ 0 := hN_pos.ne'; field_simp; ring

/-- `Θ(log₂(M N))` scaling of `uspaApproxRate` as `N → ∞` for fixed `M > K`. -/
theorem uspaApproxRate_isTheta_logb_mul_N {M K : ℕ} (hMK : K < M) {p σSq β δ αk : ℝ} (γk : ℝ)
    (hp : 0 < p) (hσ : 0 < σSq) (hβ : 0 < β) (hδ : 0 ≤ δ) (hα : 0 < αk) :
    (fun N : ℕ ↦ uspaApproxRate M N K p σSq β δ αk γk) =Θ[atTop]
      (fun N : ℕ ↦ Real.logb 2 ((M : ℝ) * (N : ℝ))) := by
  simp_rw [uspaApproxRate]
  have hMK_pos : (0 : ℝ) < (M : ℝ) - K := sub_pos.mpr (Nat.cast_lt.mpr hMK)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le K) hMK)
  have hMN := tendsto_natCast_atTop_atTop.const_mul_atTop hM_pos
  set L := p * ((M : ℝ) - K) * αk * β / (σSq * (δ + 1) * (M : ℝ))
  refine logb_isTheta_of_tendsto_div hMN (L := L) ?_ (by positivity)
  have hsum : Tendsto
      (fun N : ℕ ↦ L + (1 + p * ((M : ℝ) - K) * γk / σSq) / ((M : ℝ) * (N : ℝ)))
      atTop (nhds (L + 0)) := tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hMN)
  rw [add_zero] at hsum; refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hM0 : (M : ℝ) ≠ 0 := hM_pos.ne'; have hδ1 : δ + 1 ≠ 0 := by linarith
  dsimp [L]; field_simp; ring

/-- Strict superiority of the RIS-aided USPA asymptotic rate over the RIS-free rate when
`0 < N * α_k * β`. -/
theorem uspaApproxRate_gt_risFree {M N K : ℕ} (hMK : K < M) (hN : 0 < N)
    {p σSq β δ αk γk : ℝ} (hp : 0 < p) (hσ : 0 < σSq) (hβ : 0 < β) (hδ : 0 ≤ δ)
    (hα : 0 < αk) (hγ : 0 ≤ γk) :
    Real.logb 2 (1 + p * ((M : ℝ) - K) * γk / σSq) <
      uspaApproxRate M N K p σSq β δ αk γk := by
  rw [uspaApproxRate]
  have hMK_pos : (0 : ℝ) < (M : ℝ) - K := sub_pos.mpr (Nat.cast_lt.mpr hMK)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hgain : 0 < (N : ℝ) * αk * β / (δ + 1) := by positivity
  have hcr : 0 < p * ((M : ℝ) - K) / σSq := by positivity
  refine Real.logb_lt_logb (by norm_num) (by positivity) ?_
  have hmul : p * ((M : ℝ) - K) * γk / σSq <
      (p * ((M : ℝ) - K) / σSq) * ((N : ℝ) * αk * β / (δ + 1) + γk) := by
    calc p * ((M : ℝ) - K) * γk / σSq = (p * ((M : ℝ) - K) / σSq) * γk := by ring
      _ < (p * ((M : ℝ) - K) / σSq) * ((N : ℝ) * αk * β / (δ + 1) + γk) :=
          mul_lt_mul_of_pos_left (lt_add_of_pos_left γk hgain) hcr
  linarith

/-- Limit of `uspaApproxRate` as the Rician factor `δ → 0` (pure NLoS RIS-BS channel). -/
theorem tendsto_uspaApproxRate_rician_zero (M N K : ℕ) (hMK : K ≤ M)
    {p σSq β αk γk : ℝ} (hp : 0 ≤ p) (hσ : 0 < σSq) (hβ : 0 ≤ β) (hα : 0 ≤ αk) (hγ : 0 ≤ γk) :
    Tendsto (fun δ : ℝ ↦ uspaApproxRate M N K p σSq β δ αk γk) (nhds 0)
      (nhds (Real.logb 2 (1 + (p * ((M : ℝ) - K) / σSq) * ((N : ℝ) * αk * β + γk)))) := by
  simp_rw [uspaApproxRate]
  have hMK_nonneg : (0 : ℝ) ≤ (M : ℝ) - K := sub_nonneg.mpr (Nat.cast_le.mpr hMK)
  have harg_pos : 0 < 1 + (p * ((M : ℝ) - K) / σSq) * ((N : ℝ) * αk * β + γk) := by positivity
  have harg : ContinuousAt
      (fun δ : ℝ ↦ 1 + (p * ((M : ℝ) - K) / σSq) * ((N : ℝ) * αk * β / (δ + 1) + γk)) 0 :=
    continuousAt_const.add (continuousAt_const.mul ((continuousAt_const.div
      (continuousAt_id.add continuousAt_const) (by norm_num)).add continuousAt_const))
  have harg_t : Tendsto
      (fun δ : ℝ ↦ 1 + (p * ((M : ℝ) - K) / σSq) * ((N : ℝ) * αk * β / (δ + 1) + γk))
      (nhds 0) (nhds (1 + (p * ((M : ℝ) - K) / σSq) * ((N : ℝ) * αk * β + γk))) := by
    simpa using harg.tendsto
  exact (((Real.continuousAt_log harg_pos.ne').div_const (Real.log 2)).tendsto).comp harg_t

/-- Limit of `uspaApproxRate` as the Rician factor `δ → ∞` (convergence to the RIS-free rate). -/
theorem tendsto_uspaApproxRate_rician_atTop (M N K : ℕ) (hMK : K ≤ M)
    {p σSq β αk γk : ℝ} (hp : 0 ≤ p) (hσ : 0 < σSq) (hγ : 0 ≤ γk) :
    Tendsto (fun δ : ℝ ↦ uspaApproxRate M N K p σSq β δ αk γk) atTop
      (nhds (Real.logb 2 (1 + p * ((M : ℝ) - K) * γk / σSq))) := by
  simp_rw [uspaApproxRate]
  have hMK_nonneg : (0 : ℝ) ≤ (M : ℝ) - K := sub_nonneg.mpr (Nat.cast_le.mpr hMK)
  have harg_pos : 0 < 1 + p * ((M : ℝ) - K) * γk / σSq := by positivity
  have hdiv : Tendsto (fun δ : ℝ ↦ ((N : ℝ) * αk * β) / (δ + 1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
  have harg : Tendsto
      (fun δ : ℝ ↦ 1 + (p * ((M : ℝ) - K) / σSq) * (((N : ℝ) * αk * β) / (δ + 1) + γk))
      atTop (nhds (1 + (p * ((M : ℝ) - K) / σSq) * ((0 : ℝ) + γk))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (hdiv.add tendsto_const_nhds))
  rw [show 1 + (p * ((M : ℝ) - K) / σSq) * ((0 : ℝ) + γk) =
    1 + p * ((M : ℝ) - K) * γk / σSq by ring] at harg
  exact (((Real.continuousAt_log harg_pos.ne').div_const (Real.log 2)).tendsto).comp harg

/-! ### Non-Vacuity Benchmark Checks -/

/-- Non-vacuity benchmark: on a concrete 4-antenna BS, 4-element (`2 × 2`) USPA RIS, 2-user
system with distinct spatial angles, the closed-form lower bound dominates `lambdaRateLowerBound`,
reduces to `log₂ 3` at `β = 0`, strictly exceeds `log₂ 3` in the USPA asymptotic approximation,
satisfies the MRC interference bound, and satisfies the large-RIS asymptotic convergence. -/
theorem benchmark_asymptoticScaling_nonvacuous :
    let γ : Fin 2 → ℝ := ![1, 2]
    let α : Fin 2 → ℝ := ![1, 1]
    let φa : Fin 2 → ℝ := ![0, Real.pi / 2]
    let φe : Fin 2 → ℝ := ![0, Real.pi / 2]
    let H1 := uspaChannelH1 2 2 (1 / 2) 1 α φa φe
    let Φ := phaseShiftMatrix ![0, Real.pi / 2, Real.pi, 0]
    let aN := uspaArrayResponseVec 2 (1 / 2) 1 0 (Real.pi / 4)
    let Q : Matrix (Fin 4) (Fin 2) ℂ := !![1, 1; 1, 0; 0, 1; 0, 0]
    lambdaRateLowerBound 4 1 1 1 1 H1 γ 0 ≤ closedFormRateLowerBound 4 1 1 1 1 H1 Φ aN γ 0 ∧
    closedFormRateLowerBound 4 1 1 0 1 H1 Φ aN γ 0 = Real.logb 2 3 ∧
    Real.logb 2 3 < uspaApproxRate 4 4 2 1 1 1 1 1 1 ∧
    mrcSINR 1 1 Q 0 ≤ ((Qᴴ * Q) 0 0).re ^ 2 /
      ∑ j ∈ Finset.univ.erase (0 : Fin 2), ‖(Qᴴ * Q) 0 j‖ ^ 2 ∧
    Tendsto (fun sN : ℕ ↦
      |lambdaRateLowerBound 4 1 1 1 1 (uspaChannelH1 sN 2 (1 / 2) 1 α φa φe) γ 0 -
        uspaApproxRate 4 (sN * sN) 2 1 1 1 1 (α 0) (γ 0)|) atTop (nhds 0) := by
  intro γ α φa φe H1 Φ aN Q
  have hγ : ∀ j : Fin 2, 0 < γ j := fun j ↦ by fin_cases j <;> norm_num [γ]
  have hα : ∀ j : Fin 2, 0 < α j := fun j ↦ by fin_cases j <;> norm_num [α]
  have hAngles : ∀ i j : Fin 2, i ≠ j →
      Complex.exp (Complex.I * (2 * Real.pi * ((1 / 2 : ℝ) / 1) *
        (Real.sin (φe i) * Real.sin (φa i)))) ≠
      Complex.exp (Complex.I * (2 * Real.pi * ((1 / 2 : ℝ) / 1) *
        (Real.sin (φe j) * Real.sin (φa j)))) ∨
      Complex.exp (Complex.I * (2 * Real.pi * ((1 / 2 : ℝ) / 1) * Real.cos (φe i))) ≠
      Complex.exp (Complex.I * (2 * Real.pi * ((1 / 2 : ℝ) / 1) * Real.cos (φe j))) := by
    intro i j hij; right
    have he0 : Complex.exp (Complex.I * (2 * Real.pi * ((1 / 2 : ℝ) / 1) * Real.cos (φe 0))) =
        -1 := by
      rw [show Complex.I * (2 * Real.pi * ((1 / 2 : ℝ) / 1) * Real.cos (φe 0)) =
        Real.pi * Complex.I by simp [φe]; ring, Complex.exp_pi_mul_I]
    have he1 : Complex.exp (Complex.I * (2 * Real.pi * ((1 / 2 : ℝ) / 1) * Real.cos (φe 1))) =
        1 := by
      rw [show Complex.I * (2 * Real.pi * ((1 / 2 : ℝ) / 1) * Real.cos (φe 1)) = 0 by simp [φe],
        Complex.exp_zero]
    have hij' : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by fin_cases i <;> fin_cases j <;> simp_all
    rcases hij' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [he0, he1] <;> norm_num
  have hI : 0 < ∑ j ∈ Finset.univ.erase (0 : Fin 2), ‖(Qᴴ * Q) 0 j‖ ^ 2 := by
    have h01 : (Qᴴ * Q) 0 1 = 1 := by simp [Q, Matrix.mul_apply, Fin.sum_univ_four]
    rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.sum_singleton, h01]; norm_num
  refine ⟨closedFormRateLowerBound_ge_lambdaRateLowerBound (by norm_num) zero_le_one zero_lt_one
    zero_le_one zero_le_one H1 Φ aN hγ 0, ?_, ?_,
    mrcSINR_le_interference_ratio zero_le_one zero_le_one Q 0 hI,
    tendsto_lambdaRateLowerBound_sub_uspaApproxRate (by norm_num) (1 / 2) 1 zero_le_one
      zero_lt_one zero_lt_one zero_le_one hα hγ hAngles 0⟩
  · rw [corollary3_risFree_eq 4 1 1 zero_le_one H1 Φ aN hγ 0]; norm_num [γ]
  · have hgt := uspaApproxRate_gt_risFree (M := 4) (N := 4) (K := 2) (by norm_num) (by norm_num)
      zero_lt_one zero_lt_one zero_lt_one zero_le_one zero_lt_one zero_le_one
    norm_num at hgt; exact hgt

end Papers.arxiv_2107_07925
