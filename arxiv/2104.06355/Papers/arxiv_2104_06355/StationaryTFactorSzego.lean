module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. V. Burnashev, "On Minimax Detection of
   Gaussian Stochastic Sequences and Gaussian Stationary Signals", arXiv:2104.06355 (v1),
   https://arxiv.org/abs/2104.06355. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ToeplitzSymbol
public import Papers.arxiv_2104_06355.ToeplitzInvApprox
public import Papers.arxiv_2104_06355.ToeplitzSzegoBridge

import PaperLib.Analysis.Matrix.LogDet
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Matrix.Sqrt
import Papers.arxiv_2104_06355.StationaryTFactorSzegoHelpers

/-!
# Unconditional `tFactor` Szegő Limit and `L¹`-Lipschitz Stability for `arXiv:2104.06355v1`

This module establishes:

* **Unconditional `tFactor` Szegő asymptotics** (`tendsto_log_tFactor_realToeplitzSymbol_div_n`):
  for nonnegative even integrable power spectral densities `f_S, f_K` on `[-π, π]`,
  `n⁻¹ ln tFactor (T_n(f_S)) (T_n(f_K)) → (2 * π)⁻¹ * stationaryFFactor f_S f_K`
  without assuming Toeplitz commutativity or upper/positive-lower spectral bounds.
* **Parseval-trace identity and `L¹`-Lipschitz bounds**:
  `abs_log_det_realToeplitzSymbol_sub_le`,
  `abs_log_tFactor_realToeplitzSymbol_sub_le_right`,
  `abs_log_tFactor_realToeplitzSymbol_sub_le_left`,
  `abs_log_tFactor_realToeplitzSymbol_sub_le`,
  `abs_two_mul_klDivOne_realToeplitzSymbol_sub_le`, `abs_stationaryFFactor_sub_le`, and
  `abs_integral_klScalarDiv_sub_le`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2104_06355

/-! ### 1. `L¹`-Lipschitz bounds -/

/-- `L¹`-Lipschitz bound on normalized log-determinants of `Matrix.realToeplitzSymbol`. -/
theorem abs_log_det_realToeplitzSymbol_sub_le (n : ℕ) {f₁ f₂ : ℝ → ℝ} {m M : ℝ} (hm : 0 < m)
    (hf₁ : IntegrableOn f₁ (Set.Icc (-Real.pi) Real.pi) volume)
    (hbnd₁ : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, f₁ ω ∈ Set.Icc m M)
    (hf₂ : IntegrableOn f₂ (Set.Icc (-Real.pi) Real.pi) volume)
    (hbnd₂ : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, f₂ ω ∈ Set.Icc m M) :
    |(n : ℝ)⁻¹ * Real.log (Matrix.realToeplitzSymbol n f₁).det -
        (n : ℝ)⁻¹ * Real.log (Matrix.realToeplitzSymbol n f₂).det| ≤
      (2 * Real.pi * m)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω| :=
  log_det_realToeplitzSymbol_sub_le_aux hm hf₁ hbnd₁ hf₂ hbnd₂

private lemma eigenvalues_one_add_posSemidef_ge_one {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (i : Fin n) :
    1 ≤ (posDef_one_add_of_posSemidef hS).1.eigenvalues i := by
  let hM := posDef_one_add_of_posSemidef hS
  let v := hM.1.eigenvectorBasis i
  have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    have hv : ⟪v, v⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, hM.1.eigenvectorBasis.orthonormal.1 i, one_pow]
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] using hv
  have heig : v.ofLp ⬝ᵥ ((1 + S) *ᵥ v.ofLp) = hM.1.eigenvalues i := by
    simpa only [v, star_trivial, RCLike.re_to_real] using (hM.1.eigenvalues_eq i).symm
  have hsplit : v.ofLp ⬝ᵥ ((1 + S) *ᵥ v.ofLp) =
      v.ofLp ⬝ᵥ v.ofLp + v.ofLp ⬝ᵥ (S *ᵥ v.ofLp) := by
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
  have hSnn : 0 ≤ v.ofLp ⬝ᵥ (S *ᵥ v.ofLp) := by
    simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v.ofLp
  linarith

private lemma inv_mulVec_dot_le_one_add_posSemidef {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (x : Fin n → ℝ) :
    ((1 + S)⁻¹ *ᵥ x) ⬝ᵥ ((1 + S)⁻¹ *ᵥ x) ≤ 1 ^ 2 * (x ⬝ᵥ x) := by
  simpa only [inv_one] using
    inv_mulVec_dot_le_of_eigenvalues_ge (posDef_one_add_of_posSemidef hS) one_pos
      (eigenvalues_one_add_posSemidef_ge_one hS) x

private lemma cfcSqrt_mulVec_dot {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (x : Fin n → ℝ) :
    (CFC.sqrt M *ᵥ x) ⬝ᵥ (CFC.sqrt M *ᵥ x) = x ⬝ᵥ (M *ᵥ x) := by
  have hH : (CFC.sqrt M).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg M)).isHermitian
  have hT : (CFC.sqrt M)ᵀ = CFC.sqrt M := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hH.eq]
  calc (CFC.sqrt M *ᵥ x) ⬝ᵥ (CFC.sqrt M *ᵥ x)
      = (x ᵥ* (CFC.sqrt M)ᵀ) ⬝ᵥ (CFC.sqrt M *ᵥ x) := by rw [Matrix.vecMul_transpose]
    _ = x ⬝ᵥ ((CFC.sqrt M)ᵀ *ᵥ (CFC.sqrt M *ᵥ x)) :=
        (Matrix.dotProduct_mulVec x (CFC.sqrt M)ᵀ (CFC.sqrt M *ᵥ x)).symm
    _ = x ⬝ᵥ ((CFC.sqrt M * CFC.sqrt M) *ᵥ x) := by rw [← Matrix.mulVec_mulVec, hT]
    _ = x ⬝ᵥ (M *ᵥ x) := by rw [CFC.sqrt_mul_sqrt_self M hM.nonneg]

private lemma posSemidef_sandwich_cfcSqrt {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (_hA : A.PosSemidef) (hB : B.PosSemidef) :
    (CFC.sqrt A * B * CFC.sqrt A).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_sqrt_mul_mul_sqrt A hB.1) fun x ↦ ?_
  have hH : (CFC.sqrt A).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).isHermitian
  have hT : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hH.eq]
  have hquad : x ⬝ᵥ ((CFC.sqrt A * B * CFC.sqrt A) *ᵥ x) =
      (CFC.sqrt A *ᵥ x) ⬝ᵥ (B *ᵥ (CFC.sqrt A *ᵥ x)) := by
    calc x ⬝ᵥ ((CFC.sqrt A * B * CFC.sqrt A) *ᵥ x)
        = x ⬝ᵥ (CFC.sqrt A *ᵥ (B *ᵥ (CFC.sqrt A *ᵥ x))) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = (x ᵥ* CFC.sqrt A) ⬝ᵥ (B *ᵥ (CFC.sqrt A *ᵥ x)) := Matrix.dotProduct_mulVec _ _ _
      _ = (CFC.sqrt A *ᵥ x) ⬝ᵥ (B *ᵥ (CFC.sqrt A *ᵥ x)) := by
          rw [← Matrix.mulVec_transpose, hT]
  rw [star_trivial, hquad]
  simpa only [star_trivial] using hB.dotProduct_mulVec_nonneg (CFC.sqrt A *ᵥ x)

private lemma det_one_add_mul_comm_real {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (1 + A * B).det = (1 + B * A).det := by
  have h := Matrix.det_one_sub_mul_comm (-A) B
  simpa only [Matrix.neg_mul, Matrix.mul_neg, sub_neg_eq_add] using h

private lemma tFactor_mul_det_eq_sandwich {n : ℕ} {S V : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hV : V.PosSemidef) :
    let A2S : Matrix (Fin n) (Fin n) ℝ := 1 + (2 : ℝ) • S
    let T : Matrix (Fin n) (Fin n) ℝ := (2 : ℝ)⁻¹ • (1 - A2S⁻¹)
    tFactor S V * (1 + S).det ^ 2 = (1 + CFC.sqrt T * V * CFC.sqrt T).det * A2S.det ∧
      tFactor S V * (1 + S).det ^ 2 = (1 + CFC.sqrt V * T * CFC.sqrt V).det * A2S.det := by
  intro A2S T
  have hS1 := posDef_one_add_of_posSemidef hS
  have hS2 : ((2 : ℝ) • S).PosSemidef := hS.smul (by norm_num)
  have hA2S := posDef_one_add_of_posSemidef hS2
  have hT : T.PosSemidef := (posSemidef_one_sub_one_add_inv hS2).smul (by norm_num)
  have hS1_inv : (1 + S)⁻¹ * (1 + S) = 1 :=
    Matrix.nonsing_inv_mul (1 + S) (isUnit_iff_ne_zero.mpr hS1.det_pos.ne')
  have hA2S_inv : A2S⁻¹ * A2S = 1 :=
    Matrix.nonsing_inv_mul A2S (isUnit_iff_ne_zero.mpr hA2S.det_pos.ne')
  have hTA2S : T * A2S = S := by
    dsimp only [T, A2S]
    rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, hA2S_inv,
      show (1 + (2 : ℝ) • S) - (1 : Matrix (Fin n) (Fin n) ℝ) = (2 : ℝ) • S by abel,
      smul_smul]
    norm_num
  have hmat : (1 + S + (V - S) * S * (1 + S)⁻¹) * (1 + S) = (1 + V * T) * A2S := by
    calc (1 + S + (V - S) * S * (1 + S)⁻¹) * (1 + S)
        = (1 + S) * (1 + S) + (V - S) * S * ((1 + S)⁻¹ * (1 + S)) := by
          rw [add_mul, Matrix.mul_assoc]
      _ = (1 + S) * (1 + S) + (V - S) * S := by rw [hS1_inv, Matrix.mul_one]
      _ = 1 + (2 : ℝ) • S + V * S := by
          simp only [add_mul, mul_add, sub_mul, Matrix.mul_one, Matrix.one_mul, two_smul]; abel
      _ = A2S + V * (T * A2S) := by rw [hTA2S]
      _ = (1 + V * T) * A2S := by rw [add_mul, Matrix.one_mul, Matrix.mul_assoc]
  have hdet0 : (1 + S + (V - S) * S * (1 + S)⁻¹).det * (1 + S).det =
      (1 + V * T).det * A2S.det := by
    rw [← Matrix.det_mul, ← Matrix.det_mul, hmat]
  have hdet_base : tFactor S V * (1 + S).det ^ 2 = (1 + V * T).det * A2S.det := by
    rw [tFactor_def, sq, ← mul_assoc, div_mul_cancel₀ _ hS1.det_pos.ne', hdet0]
  have hsqrtT : (1 + CFC.sqrt T * V * CFC.sqrt T).det = (1 + V * T).det := by
    have h := hT.det_one_sub_smul_sqrt_mul_mul_sqrt_eq_det_one_sub_smul_mul V (-1 : ℝ)
    simpa only [neg_one_smul, sub_neg_eq_add] using h
  have hsqrtV : (1 + CFC.sqrt V * T * CFC.sqrt V).det = (1 + V * T).det := by
    have h := hV.det_one_sub_smul_sqrt_mul_mul_sqrt_eq_det_one_sub_smul_mul T (-1 : ℝ)
    simp only [neg_one_smul, sub_neg_eq_add] at h
    rw [h, det_one_add_mul_comm_real]
  exact ⟨hdet_base.trans (by rw [hsqrtT]), hdet_base.trans (by rw [hsqrtV])⟩

/-- Bound-free `L¹`-Lipschitz stability of `n⁻¹ ln tFactor (T_n(f_S)) (T_n(f_K))` in `f_K`
with universal constant `(4π)⁻¹`. -/
theorem abs_log_tFactor_realToeplitzSymbol_sub_le_right (n : ℕ) {fS fK₁ fK₂ : ℝ → ℝ}
    (hfS : IntegrableOn fS (Set.Icc (-Real.pi) Real.pi) volume)
    (hfS_nn : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ fS ω)
    (hfK₁ : IntegrableOn fK₁ (Set.Icc (-Real.pi) Real.pi) volume)
    (hfK₁_nn : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ fK₁ ω)
    (hfK₂ : IntegrableOn fK₂ (Set.Icc (-Real.pi) Real.pi) volume)
    (hfK₂_nn : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ fK₂ ω) :
    |(n : ℝ)⁻¹ * Real.log (tFactor (Matrix.realToeplitzSymbol n fS)
          (Matrix.realToeplitzSymbol n fK₁)) -
        (n : ℝ)⁻¹ * Real.log (tFactor (Matrix.realToeplitzSymbol n fS)
          (Matrix.realToeplitzSymbol n fK₂))| ≤
      (4 * Real.pi)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, |fK₁ ω - fK₂ ω| := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [CharP.cast_eq_zero, inv_zero, zero_mul, sub_self, abs_zero]
    exact mul_nonneg (inv_nonneg.mpr (by positivity)) (integral_nonneg fun _ ↦ abs_nonneg _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let S := Matrix.realToeplitzSymbol n fS
  let V₁ := Matrix.realToeplitzSymbol n fK₁
  let V₂ := Matrix.realToeplitzSymbol n fK₂
  have hS : S.PosSemidef := Matrix.posSemidef_realToeplitzSymbol_of_nonneg
    (intervalIntegrable_of_integrableOn_Icc hfS) hfS_nn
  have hV₁ : V₁.PosSemidef := Matrix.posSemidef_realToeplitzSymbol_of_nonneg
    (intervalIntegrable_of_integrableOn_Icc hfK₁) hfK₁_nn
  have hV₂ : V₂.PosSemidef := Matrix.posSemidef_realToeplitzSymbol_of_nonneg
    (intervalIntegrable_of_integrableOn_Icc hfK₂) hfK₂_nn
  let A2S : Matrix (Fin n) (Fin n) ℝ := 1 + (2 : ℝ) • S
  let T : Matrix (Fin n) (Fin n) ℝ := (2 : ℝ)⁻¹ • (1 - A2S⁻¹)
  have hS2 : ((2 : ℝ) • S).PosSemidef := hS.smul (by norm_num)
  have hA2S := posDef_one_add_of_posSemidef hS2
  have hS1 := posDef_one_add_of_posSemidef hS
  have hT : T.PosSemidef := (posSemidef_one_sub_one_add_inv hS2).smul (by norm_num)
  let Q₁ := CFC.sqrt T * V₁ * CFC.sqrt T
  let Q₂ := CFC.sqrt T * V₂ * CFC.sqrt T
  have hQ₁ : Q₁.PosSemidef := posSemidef_sandwich_cfcSqrt hT hV₁
  have hQ₂ : Q₂.PosSemidef := posSemidef_sandwich_cfcSqrt hT hV₂
  have hM₁ := posDef_one_add_of_posSemidef hQ₁
  have hM₂ := posDef_one_add_of_posSemidef hQ₂
  have hlog_sub_eq : Real.log (tFactor S V₁) - Real.log (tFactor S V₂) =
      Real.log (1 + Q₁).det - Real.log (1 + Q₂).det := by
    have hfac₁ := (tFactor_mul_det_eq_sandwich hS hV₁).1
    have hfac₂ := (tFactor_mul_det_eq_sandwich hS hV₂).1
    have ht₁ := tFactor_pos hS hV₁
    have ht₂ := tFactor_pos hS hV₂
    have hlog₁ : Real.log (tFactor S V₁) + 2 * Real.log (1 + S).det =
        Real.log (1 + Q₁).det + Real.log A2S.det := by
      have h1 := congrArg Real.log hfac₁
      rwa [Real.log_mul ht₁.ne' (pow_ne_zero 2 hS1.det_pos.ne'), Real.log_pow,
        Real.log_mul hM₁.det_pos.ne' hA2S.det_pos.ne', Nat.cast_ofNat] at h1
    have hlog₂ : Real.log (tFactor S V₂) + 2 * Real.log (1 + S).det =
        Real.log (1 + Q₂).det + Real.log A2S.det := by
      have h2 := congrArg Real.log hfac₂
      rwa [Real.log_mul ht₂.ne' (pow_ne_zero 2 hS1.det_pos.ne'), Real.log_pow,
        Real.log_mul hM₂.det_pos.ne' hA2S.det_pos.ne', Nat.cast_ofNat] at h2
    linarith
  have hT_quad (x : Fin n → ℝ) : x ⬝ᵥ (T *ᵥ x) ≤ (2 : ℝ)⁻¹ * (x ⬝ᵥ x) := by
    have hA2S_inv_nn : 0 ≤ x ⬝ᵥ (A2S⁻¹ *ᵥ x) := by
      simpa only [star_trivial] using hA2S.inv.posSemidef.dotProduct_mulVec_nonneg x
    have hmul : T *ᵥ x = (2 : ℝ)⁻¹ • (x - A2S⁻¹ *ᵥ x) := by
      dsimp only [T]
      rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [hmul, dotProduct_smul, smul_eq_mul, dotProduct_sub]
    linarith
  have hstep {X Y : Matrix (Fin n) (Fin n) ℝ} {fX fY : ℝ → ℝ}
      (hX : X.PosSemidef) (hY : Y.PosSemidef)
      (hfX : IntegrableOn fX (Set.Icc (-Real.pi) Real.pi) volume)
      (hfY : IntegrableOn fY (Set.Icc (-Real.pi) Real.pi) volume)
      (hX_eq : X = Matrix.realToeplitzSymbol n fX)
      (hY_eq : Y = Matrix.realToeplitzSymbol n fY) :
      Real.log (1 + CFC.sqrt T * X * CFC.sqrt T).det -
          Real.log (1 + CFC.sqrt T * Y * CFC.sqrt T).det ≤
        (n : ℝ) * ((4 * Real.pi)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, |fX ω - fY ω|) := by
    let QX := CFC.sqrt T * X * CFC.sqrt T
    let QY := CFC.sqrt T * Y * CFC.sqrt T
    have hQX : QX.PosSemidef := posSemidef_sandwich_cfcSqrt hT hX
    have hQY : QY.PosSemidef := posSemidef_sandwich_cfcSqrt hT hY
    have hMX := posDef_one_add_of_posSemidef hQX
    have hMY := posDef_one_add_of_posSemidef hQY
    have hlog := Matrix.log_det_le_add_trace_mul_sub hMY hMX
    let W : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt T * (1 + QY)⁻¹ * CFC.sqrt T
    have hsub_eq : (1 + QX) - (1 + QY) = CFC.sqrt T * Matrix.realToeplitzSymbol n (fX - fY) *
        CFC.sqrt T := by
      rw [add_sub_add_left_eq_sub, show QX - QY = CFC.sqrt T * (X - Y) * CFC.sqrt T by
        dsimp only [QX, QY]; rw [Matrix.mul_sub, Matrix.sub_mul], hX_eq, hY_eq,
        ← Matrix.realToeplitzSymbol_sub n (intervalIntegrable_of_integrableOn_Icc hfX)
          (intervalIntegrable_of_integrableOn_Icc hfY)]
    have htr_eq : ((1 + QY)⁻¹ * ((1 + QX) - (1 + QY))).trace =
        (W * Matrix.realToeplitzSymbol n (fX - fY)).trace := by
      rw [hsub_eq]
      calc ((1 + QY)⁻¹ * (CFC.sqrt T * Matrix.realToeplitzSymbol n (fX - fY) *
              CFC.sqrt T)).trace
          = (((1 + QY)⁻¹ * CFC.sqrt T * Matrix.realToeplitzSymbol n (fX - fY)) *
              CFC.sqrt T).trace := by simp only [Matrix.mul_assoc]
        _ = (CFC.sqrt T * ((1 + QY)⁻¹ * CFC.sqrt T *
              Matrix.realToeplitzSymbol n (fX - fY))).trace := Matrix.trace_mul_comm _ _
        _ = (W * Matrix.realToeplitzSymbol n (fX - fY)).trace := by
            simp only [W, Matrix.mul_assoc]
    have hW_bound (x : Fin n → ℝ) : (W *ᵥ x) ⬝ᵥ (W *ᵥ x) ≤ (2 : ℝ)⁻¹ ^ 2 * (x ⬝ᵥ x) := by
      have hW_mul : W *ᵥ x = CFC.sqrt T *ᵥ ((1 + QY)⁻¹ *ᵥ (CFC.sqrt T *ᵥ x)) := by
        dsimp only [W]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [hW_mul, cfcSqrt_mulVec_dot hT]
      have h1 := hT_quad ((1 + QY)⁻¹ *ᵥ (CFC.sqrt T *ᵥ x))
      have h2 := inv_mulVec_dot_le_one_add_posSemidef hQY (CFC.sqrt T *ᵥ x)
      rw [one_pow, one_mul, cfcSqrt_mulVec_dot hT] at h2
      have h3 := hT_quad x
      calc ((1 + QY)⁻¹ *ᵥ (CFC.sqrt T *ᵥ x)) ⬝ᵥ (T *ᵥ ((1 + QY)⁻¹ *ᵥ (CFC.sqrt T *ᵥ x)))
          ≤ (2 : ℝ)⁻¹ * (((1 + QY)⁻¹ *ᵥ (CFC.sqrt T *ᵥ x)) ⬝ᵥ
              ((1 + QY)⁻¹ *ᵥ (CFC.sqrt T *ᵥ x))) := h1
        _ ≤ (2 : ℝ)⁻¹ * (x ⬝ᵥ (T *ᵥ x)) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (2 : ℝ)⁻¹ ^ 2 * (x ⬝ᵥ x) := by ring
    have htr_le := abs_trace_mul_realToeplitzSymbol_le (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
      hW_bound (hfX.sub hfY)
    rw [← htr_eq] at htr_le
    have htr_le' := (le_abs_self _).trans htr_le
    rw [show (2 * Real.pi)⁻¹ * (2 : ℝ)⁻¹ = (4 * Real.pi)⁻¹ by ring] at htr_le'
    exact (sub_le_iff_le_add'.mpr hlog).trans htr_le'
  have h12 := hstep hV₁ hV₂ hfK₁ hfK₂ rfl rfl
  have h21 := hstep hV₂ hV₁ hfK₂ hfK₁ rfl rfl
  have habs_sym : ∫ ω in Set.Icc (-Real.pi) Real.pi, |fK₂ ω - fK₁ ω| =
      ∫ ω in Set.Icc (-Real.pi) Real.pi, |fK₁ ω - fK₂ ω| :=
    setIntegral_congr_fun measurableSet_Icc fun ω _ ↦ abs_sub_comm _ _
  rw [habs_sym] at h21
  have hdiff_abs : |Real.log (tFactor S V₁) - Real.log (tFactor S V₂)| ≤
      (n : ℝ) * ((4 * Real.pi)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, |fK₁ ω - fK₂ ω|) := by
    rw [hlog_sub_eq, abs_le]
    exact ⟨by linarith, h12⟩
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
  calc (n : ℝ)⁻¹ * |Real.log (tFactor S V₁) - Real.log (tFactor S V₂)|
      ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ((4 * Real.pi)⁻¹ *
          ∫ ω in Set.Icc (-Real.pi) Real.pi, |fK₁ ω - fK₂ ω|)) :=
        mul_le_mul_of_nonneg_left hdiff_abs (inv_nonneg.mpr hn_pos.le)
    _ = (4 * Real.pi)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, |fK₁ ω - fK₂ ω| := by
        rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]

/-- One-sided `L¹`-Lipschitz bound for `n⁻¹ ln tFactor (T_n(f_S)) (T_n(f_K))` in `f_S` when
`0 ≤ f_K ≤ K` on `[-π, π]`, without lower/upper bounds on `f_S`. -/
theorem abs_log_tFactor_realToeplitzSymbol_sub_le_left (n : ℕ) {fS₁ fS₂ fK : ℝ → ℝ} {K : ℝ}
    (hK : 0 ≤ K)
    (hfS₁ : IntegrableOn fS₁ (Set.Icc (-Real.pi) Real.pi) volume)
    (hfS₁_nn : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ fS₁ ω)
    (hfS₂ : IntegrableOn fS₂ (Set.Icc (-Real.pi) Real.pi) volume)
    (hfS₂_nn : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ fS₂ ω)
    (hfK : IntegrableOn fK (Set.Icc (-Real.pi) Real.pi) volume)
    (hbndK : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fK ω ∈ Set.Icc 0 K) :
    |(n : ℝ)⁻¹ * Real.log (tFactor (Matrix.realToeplitzSymbol n fS₁)
          (Matrix.realToeplitzSymbol n fK)) -
        (n : ℝ)⁻¹ * Real.log (tFactor (Matrix.realToeplitzSymbol n fS₂)
          (Matrix.realToeplitzSymbol n fK))| ≤
      (2 * Real.pi)⁻¹ * (K + 4) * ∫ ω in Set.Icc (-Real.pi) Real.pi, |fS₁ ω - fS₂ ω| := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [CharP.cast_eq_zero, inv_zero, zero_mul, sub_self, abs_zero]
    exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ abs_nonneg _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let S₁ := Matrix.realToeplitzSymbol n fS₁
  let S₂ := Matrix.realToeplitzSymbol n fS₂
  let V := Matrix.realToeplitzSymbol n fK
  have hS₁ : S₁.PosSemidef := Matrix.posSemidef_realToeplitzSymbol_of_nonneg
    (intervalIntegrable_of_integrableOn_Icc hfS₁) hfS₁_nn
  have hS₂ : S₂.PosSemidef := Matrix.posSemidef_realToeplitzSymbol_of_nonneg
    (intervalIntegrable_of_integrableOn_Icc hfS₂) hfS₂_nn
  have hV : V.PosSemidef := Matrix.posSemidef_realToeplitzSymbol_of_nonneg
    (intervalIntegrable_of_integrableOn_Icc hfK) fun ω hω ↦ (hbndK ω hω).1
  have hV_ray (x : Fin n → ℝ) : x ⬝ᵥ (V *ᵥ x) ≤ K * (x ⬝ᵥ x) :=
    (rayleigh_realToeplitzSymbol_bounds (intervalIntegrable_of_integrableOn_Icc hfK) hbndK x).2
  let A2 (S : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ := 1 + (2 : ℝ) • S
  let T (S : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ := (2 : ℝ)⁻¹ • (1 - (A2 S)⁻¹)
  have hN_step {X Y : Matrix (Fin n) (Fin n) ℝ} {fX fY : ℝ → ℝ}
      (hX : X.PosSemidef) (hY : Y.PosSemidef)
      (hfX : IntegrableOn fX (Set.Icc (-Real.pi) Real.pi) volume)
      (hfY : IntegrableOn fY (Set.Icc (-Real.pi) Real.pi) volume)
      (hX_eq : X = Matrix.realToeplitzSymbol n fX)
      (hY_eq : Y = Matrix.realToeplitzSymbol n fY) :
      Real.log (1 + CFC.sqrt V * T X * CFC.sqrt V).det -
          Real.log (1 + CFC.sqrt V * T Y * CFC.sqrt V).det ≤
        (n : ℝ) * ((2 * Real.pi)⁻¹ * K * ∫ ω in Set.Icc (-Real.pi) Real.pi, |fX ω - fY ω|) ∧
      Real.log (A2 X).det - Real.log (A2 Y).det ≤
        (n : ℝ) * ((2 * Real.pi)⁻¹ * 2 * ∫ ω in Set.Icc (-Real.pi) Real.pi, |fX ω - fY ω|) ∧
      Real.log (1 + Y).det - Real.log (1 + X).det ≤
        (n : ℝ) * ((2 * Real.pi)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, |fY ω - fX ω|) := by
    have hX2 : ((2 : ℝ) • X).PosSemidef := hX.smul (by norm_num)
    have hY2 : ((2 : ℝ) • Y).PosSemidef := hY.smul (by norm_num)
    have hTX : (T X).PosSemidef := (posSemidef_one_sub_one_add_inv hX2).smul (by norm_num)
    have hTY : (T Y).PosSemidef := (posSemidef_one_sub_one_add_inv hY2).smul (by norm_num)
    have hQX : (CFC.sqrt V * T X * CFC.sqrt V).PosSemidef := posSemidef_sandwich_cfcSqrt hV hTX
    have hQY : (CFC.sqrt V * T Y * CFC.sqrt V).PosSemidef := posSemidef_sandwich_cfcSqrt hV hTY
    have hNX := posDef_one_add_of_posSemidef hQX
    have hNY := posDef_one_add_of_posSemidef hQY
    have hA2X := posDef_one_add_of_posSemidef hX2
    have hA2Y := posDef_one_add_of_posSemidef hY2
    have h1X := posDef_one_add_of_posSemidef hX
    have h1Y := posDef_one_add_of_posSemidef hY
    have hT_diff : T X - T Y = (A2 Y)⁻¹ * (X - Y) * (A2 X)⁻¹ := by
      have hinvY : (A2 Y)⁻¹ * A2 Y = 1 :=
        Matrix.nonsing_inv_mul (A2 Y) (isUnit_iff_ne_zero.mpr hA2Y.det_pos.ne')
      have hmulX : A2 X * (A2 X)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv (A2 X) (isUnit_iff_ne_zero.mpr hA2X.det_pos.ne')
      have hA_diff : A2 X - A2 Y = (2 : ℝ) • (X - Y) := by dsimp [A2]; rw [smul_sub]; abel
      have hinv_sub : (A2 Y)⁻¹ - (A2 X)⁻¹ = (A2 Y)⁻¹ * (A2 X - A2 Y) * (A2 X)⁻¹ := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hmulX, Matrix.mul_one, hinvY,
          Matrix.one_mul]
      calc T X - T Y
          = (2 : ℝ)⁻¹ • ((A2 Y)⁻¹ - (A2 X)⁻¹) := by
            dsimp only [T]; rw [← smul_sub]; congr 1; abel
        _ = (2 : ℝ)⁻¹ • ((A2 Y)⁻¹ * ((2 : ℝ) • (X - Y)) * (A2 X)⁻¹) := by
            rw [hinv_sub, hA_diff]
        _ = (A2 Y)⁻¹ * (X - Y) * (A2 X)⁻¹ := by
            rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul]; norm_num
    let M := (A2 X)⁻¹ * CFC.sqrt V * (1 + CFC.sqrt V * T Y * CFC.sqrt V)⁻¹ * CFC.sqrt V *
      (A2 Y)⁻¹
    have hN_log : Real.log (1 + CFC.sqrt V * T X * CFC.sqrt V).det -
        Real.log (1 + CFC.sqrt V * T Y * CFC.sqrt V).det ≤
        (M * Matrix.realToeplitzSymbol n (fX - fY)).trace := by
      have h1 := Matrix.log_det_le_add_trace_mul_sub hNY hNX
      have hsub : (1 + CFC.sqrt V * T X * CFC.sqrt V) - (1 + CFC.sqrt V * T Y * CFC.sqrt V) =
          CFC.sqrt V * (A2 Y)⁻¹ * Matrix.realToeplitzSymbol n (fX - fY) *
            (A2 X)⁻¹ * CFC.sqrt V := by
        rw [add_sub_add_left_eq_sub,
          show CFC.sqrt V * T X * CFC.sqrt V - CFC.sqrt V * T Y * CFC.sqrt V =
            CFC.sqrt V * (T X - T Y) * CFC.sqrt V by rw [Matrix.mul_sub, Matrix.sub_mul],
          hT_diff, hX_eq, hY_eq,
          ← Matrix.realToeplitzSymbol_sub n (intervalIntegrable_of_integrableOn_Icc hfX)
            (intervalIntegrable_of_integrableOn_Icc hfY)]
        simp only [Matrix.mul_assoc]
      have htr : ((1 + CFC.sqrt V * T Y * CFC.sqrt V)⁻¹ *
            ((1 + CFC.sqrt V * T X * CFC.sqrt V) - (1 + CFC.sqrt V * T Y * CFC.sqrt V))).trace =
          (M * Matrix.realToeplitzSymbol n (fX - fY)).trace := by
        rw [hsub]
        calc ((1 + CFC.sqrt V * T Y * CFC.sqrt V)⁻¹ *
              (CFC.sqrt V * (A2 Y)⁻¹ * Matrix.realToeplitzSymbol n (fX - fY) *
                (A2 X)⁻¹ * CFC.sqrt V)).trace
            = (((1 + CFC.sqrt V * T Y * CFC.sqrt V)⁻¹ *
                CFC.sqrt V * (A2 Y)⁻¹ * Matrix.realToeplitzSymbol n (fX - fY) *
                (A2 X)⁻¹) * CFC.sqrt V).trace := by simp only [Matrix.mul_assoc]
          _ = (CFC.sqrt V * ((1 + CFC.sqrt V * T Y * CFC.sqrt V)⁻¹ *
                CFC.sqrt V * (A2 Y)⁻¹ * Matrix.realToeplitzSymbol n (fX - fY) *
                (A2 X)⁻¹)).trace := Matrix.trace_mul_comm _ _
          _ = ((CFC.sqrt V * (1 + CFC.sqrt V * T Y * CFC.sqrt V)⁻¹ *
                CFC.sqrt V * (A2 Y)⁻¹ * Matrix.realToeplitzSymbol n (fX - fY)) *
                (A2 X)⁻¹).trace := by simp only [Matrix.mul_assoc]
          _ = ((A2 X)⁻¹ * (CFC.sqrt V * (1 + CFC.sqrt V * T Y * CFC.sqrt V)⁻¹ *
                CFC.sqrt V * (A2 Y)⁻¹ * Matrix.realToeplitzSymbol n (fX - fY))).trace :=
              Matrix.trace_mul_comm _ _
          _ = (M * Matrix.realToeplitzSymbol n (fX - fY)).trace := by
              simp only [M, Matrix.mul_assoc]
      linarith
    have hM_bound (x : Fin n → ℝ) : (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ K ^ 2 * (x ⬝ᵥ x) := by
      let y₁ := (A2 Y)⁻¹ *ᵥ x
      let y₂ := CFC.sqrt V *ᵥ y₁
      let y₃ := (1 + CFC.sqrt V * T Y * CFC.sqrt V)⁻¹ *ᵥ y₂
      let y₄ := CFC.sqrt V *ᵥ y₃
      have hMy : M *ᵥ x = (A2 X)⁻¹ *ᵥ y₄ := by
        dsimp only [M, y₄, y₃, y₂, y₁]
        simp only [← Matrix.mulVec_mulVec]
      have h1 : y₁ ⬝ᵥ y₁ ≤ x ⬝ᵥ x := by
        simpa only [one_pow, one_mul] using inv_mulVec_dot_le_one_add_posSemidef hY2 x
      have h2 : y₂ ⬝ᵥ y₂ ≤ K * (y₁ ⬝ᵥ y₁) := by
        dsimp only [y₂]; rw [cfcSqrt_mulVec_dot hV]; exact hV_ray y₁
      have h3 : y₃ ⬝ᵥ y₃ ≤ y₂ ⬝ᵥ y₂ := by
        simpa only [one_pow, one_mul] using inv_mulVec_dot_le_one_add_posSemidef hQY y₂
      have h4 : y₄ ⬝ᵥ y₄ ≤ K * (y₃ ⬝ᵥ y₃) := by
        dsimp only [y₄]; rw [cfcSqrt_mulVec_dot hV]; exact hV_ray y₃
      have h5 : ((A2 X)⁻¹ *ᵥ y₄) ⬝ᵥ ((A2 X)⁻¹ *ᵥ y₄) ≤ y₄ ⬝ᵥ y₄ := by
        simpa only [one_pow, one_mul] using inv_mulVec_dot_le_one_add_posSemidef hX2 y₄
      rw [hMy]
      calc ((A2 X)⁻¹ *ᵥ y₄) ⬝ᵥ ((A2 X)⁻¹ *ᵥ y₄)
          ≤ y₄ ⬝ᵥ y₄ := h5
        _ ≤ K * (y₃ ⬝ᵥ y₃) := h4
        _ ≤ K * (y₂ ⬝ᵥ y₂) := mul_le_mul_of_nonneg_left h3 hK
        _ ≤ K * (K * (y₁ ⬝ᵥ y₁)) := mul_le_mul_of_nonneg_left h2 hK
        _ ≤ K * (K * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hK) hK
        _ = K ^ 2 * (x ⬝ᵥ x) := by ring
    have hN_res := hN_log.trans ((le_abs_self _).trans
      (abs_trace_mul_realToeplitzSymbol_le hK hM_bound (hfX.sub hfY)))
    have hA2_log : Real.log (A2 X).det - Real.log (A2 Y).det ≤
        (n : ℝ) * ((2 * Real.pi)⁻¹ * 2 * ∫ ω in Set.Icc (-Real.pi) Real.pi, |fX ω - fY ω|) := by
      have h1 := Matrix.log_det_le_add_trace_mul_sub hA2Y hA2X
      have hsub : A2 X - A2 Y = (2 : ℝ) • Matrix.realToeplitzSymbol n (fX - fY) := by
        dsimp only [A2]; rw [add_sub_add_left_eq_sub, ← smul_sub, hX_eq, hY_eq,
          ← Matrix.realToeplitzSymbol_sub n (intervalIntegrable_of_integrableOn_Icc hfX)
            (intervalIntegrable_of_integrableOn_Icc hfY)]
      have htr : ((A2 Y)⁻¹ * (A2 X - A2 Y)).trace =
          (((2 : ℝ) • (A2 Y)⁻¹) * Matrix.realToeplitzSymbol n (fX - fY)).trace := by
        rw [hsub, Matrix.mul_smul, Matrix.smul_mul]
      have hB (x : Fin n → ℝ) :
          (((2 : ℝ) • (A2 Y)⁻¹) *ᵥ x) ⬝ᵥ (((2 : ℝ) • (A2 Y)⁻¹) *ᵥ x) ≤ 2 ^ 2 * (x ⬝ᵥ x) := by
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        have hi := inv_mulVec_dot_le_one_add_posSemidef hY2 x
        rw [one_pow, one_mul] at hi
        calc 2 * (2 * (((A2 Y)⁻¹ *ᵥ x) ⬝ᵥ ((A2 Y)⁻¹ *ᵥ x)))
            ≤ 2 * (2 * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hi (by norm_num)) (by norm_num)
          _ = 2 ^ 2 * (x ⬝ᵥ x) := by ring
      have htr_le := abs_trace_mul_realToeplitzSymbol_le (by norm_num : (0 : ℝ) ≤ 2) hB
        (hfX.sub hfY)
      rw [← htr] at htr_le
      exact (sub_le_iff_le_add'.mpr h1).trans ((le_abs_self _).trans htr_le)
    have h1_log : Real.log (1 + Y).det - Real.log (1 + X).det ≤
        (n : ℝ) * ((2 * Real.pi)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, |fY ω - fX ω|) := by
      have h1 := Matrix.log_det_le_add_trace_mul_sub h1X h1Y
      have hsub : (1 + Y) - (1 + X) = Matrix.realToeplitzSymbol n (fY - fX) := by
        rw [add_sub_add_left_eq_sub, hX_eq, hY_eq,
          ← Matrix.realToeplitzSymbol_sub n (intervalIntegrable_of_integrableOn_Icc hfY)
            (intervalIntegrable_of_integrableOn_Icc hfX)]
      have htr_le := abs_trace_mul_realToeplitzSymbol_le zero_le_one
        (inv_mulVec_dot_le_one_add_posSemidef hX) (hfY.sub hfX)
      rw [← hsub, mul_one] at htr_le
      exact (sub_le_iff_le_add'.mpr h1).trans ((le_abs_self _).trans htr_le)
    exact ⟨hN_res, hA2_log, h1_log⟩
  have hlog_eq (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef) :
      Real.log (tFactor S V) =
        Real.log (1 + CFC.sqrt V * T S * CFC.sqrt V).det +
          Real.log (A2 S).det - 2 * Real.log (1 + S).det := by
    have hfac := (tFactor_mul_det_eq_sandwich hS hV).2
    have hS1 := posDef_one_add_of_posSemidef hS
    have hA2 := posDef_one_add_of_posSemidef (hS.smul (by norm_num : (0 : ℝ) ≤ 2))
    have hN := posDef_one_add_of_posSemidef
      (posSemidef_sandwich_cfcSqrt hV ((posSemidef_one_sub_one_add_inv
        (hS.smul (by norm_num : (0 : ℝ) ≤ 2))).smul (by norm_num : (0 : ℝ) ≤ 2⁻¹)))
    have h := congrArg Real.log hfac
    rw [Real.log_mul (tFactor_pos hS hV).ne' (pow_ne_zero 2 hS1.det_pos.ne'), Real.log_pow,
      Real.log_mul hN.det_pos.ne' hA2.det_pos.ne', Nat.cast_ofNat] at h
    dsimp only [A2, T]
    linarith
  obtain ⟨hN12, hA12, h1_12⟩ := hN_step hS₁ hS₂ hfS₁ hfS₂ rfl rfl
  obtain ⟨hN21, hA21, h1_21⟩ := hN_step hS₂ hS₁ hfS₂ hfS₁ rfl rfl
  have habs_sym : ∫ ω in Set.Icc (-Real.pi) Real.pi, |fS₂ ω - fS₁ ω| =
      ∫ ω in Set.Icc (-Real.pi) Real.pi, |fS₁ ω - fS₂ ω| :=
    setIntegral_congr_fun measurableSet_Icc fun ω _ ↦ abs_sub_comm _ _
  rw [habs_sym] at hN21 hA21 h1_12
  have hupper : Real.log (tFactor S₁ V) - Real.log (tFactor S₂ V) ≤
      (n : ℝ) * ((2 * Real.pi)⁻¹ * (K + 4) *
        ∫ ω in Set.Icc (-Real.pi) Real.pi, |fS₁ ω - fS₂ ω|) := by
    rw [hlog_eq S₁ hS₁, hlog_eq S₂ hS₂]
    linarith
  have hlower : Real.log (tFactor S₂ V) - Real.log (tFactor S₁ V) ≤
      (n : ℝ) * ((2 * Real.pi)⁻¹ * (K + 4) *
        ∫ ω in Set.Icc (-Real.pi) Real.pi, |fS₁ ω - fS₂ ω|) := by
    rw [hlog_eq S₁ hS₁, hlog_eq S₂ hS₂]
    linarith
  have hdiff_abs : |Real.log (tFactor S₁ V) - Real.log (tFactor S₂ V)| ≤
      (n : ℝ) * ((2 * Real.pi)⁻¹ * (K + 4) * ∫ ω in Set.Icc (-Real.pi) Real.pi, |fS₁ ω - fS₂ ω|) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
  calc (n : ℝ)⁻¹ * |Real.log (tFactor S₁ V) - Real.log (tFactor S₂ V)|
      ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ((2 * Real.pi)⁻¹ * (K + 4) *
          ∫ ω in Set.Icc (-Real.pi) Real.pi, |fS₁ ω - fS₂ ω|)) :=
        mul_le_mul_of_nonneg_left hdiff_abs (inv_nonneg.mpr hn_pos.le)
    _ = (2 * Real.pi)⁻¹ * (K + 4) * ∫ ω in Set.Icc (-Real.pi) Real.pi, |fS₁ ω - fS₂ ω| := by
        rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]

private lemma abs_log_det_B_sub_fS_le (n : ℕ) {fS₁ fS₂ fK : ℝ → ℝ} {mS MS mK MK : ℝ}
    (hmS : 0 < mS) (hmSK : mS ≤ MS) (hmK : 0 ≤ mK)
    (hfS₁ : IntegrableOn fS₁ (Set.Icc (-Real.pi) Real.pi) volume)
    (hbndS₁ : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fS₁ ω ∈ Set.Icc mS MS)
    (hfS₂ : IntegrableOn fS₂ (Set.Icc (-Real.pi) Real.pi) volume)
    (hbndS₂ : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fS₂ ω ∈ Set.Icc mS MS)
    (hfK : IntegrableOn fK (Set.Icc (-Real.pi) Real.pi) volume)
    (hbndK : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fK ω ∈ Set.Icc mK MK) :
    let B : (ℝ → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
      fun fS ↦ (Matrix.realToeplitzSymbol n fS)⁻¹ + (2 : ℝ) • 1 + Matrix.realToeplitzSymbol n fK
    |(n : ℝ)⁻¹ * Real.log (B fS₁).det - (n : ℝ)⁻¹ * Real.log (B fS₂).det| ≤
      (2 * Real.pi)⁻¹ * (2⁻¹ * mS⁻¹ ^ 2) * ∫ ω in Set.Icc (-Real.pi) Real.pi, |fS₁ ω - fS₂ ω| := by
  intro B
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [CharP.cast_eq_zero, inv_zero, zero_mul, sub_self, abs_zero]
    exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ abs_nonneg _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let S₁ := Matrix.realToeplitzSymbol n fS₁
  let S₂ := Matrix.realToeplitzSymbol n fS₂
  have hS₁ := posDef_realToeplitzSymbol_of_bounds hmS hfS₁ hbndS₁ (n := n)
  have hS₂ := posDef_realToeplitzSymbol_of_bounds hmS hfS₂ hbndS₂ (n := n)
  have hB₁_herm := isHermitian_inv_add_two_add_realToeplitzSymbol n fK hmS hfS₁ hbndS₁
  have hB₂_herm := isHermitian_inv_add_two_add_realToeplitzSymbol n fK hmS hfS₂ hbndS₂
  have hB₁_eig (i : Fin n) :=
    eigenvalues_inv_add_two_add_realToeplitzSymbol_mem_Icc hmS hmSK hmK hfS₁ hbndS₁ hfK hbndK i
  have hB₂_eig (i : Fin n) :=
    eigenvalues_inv_add_two_add_realToeplitzSymbol_mem_Icc hmS hmSK hmK hfS₂ hbndS₂ hfK hbndK i
  have hB₁_pd : (B fS₁).PosDef :=
    hB₁_herm.posDef_iff_eigenvalues_pos.mpr fun i ↦ by linarith [(hB₁_eig i).1]
  have hB₂_pd : (B fS₂).PosDef :=
    hB₂_herm.posDef_iff_eigenvalues_pos.mpr fun i ↦ by linarith [(hB₂_eig i).1]
  have hstep {X Y : ℝ → ℝ} {BX BY : Matrix (Fin n) (Fin n) ℝ}
      (hSX : (Matrix.realToeplitzSymbol n X).PosDef)
      (hSY : (Matrix.realToeplitzSymbol n Y).PosDef)
      (hBX : BX.PosDef) (hBY : BY.PosDef)
      (heigX : ∀ i, mS ≤ hSX.1.eigenvalues i) (heigY : ∀ i, mS ≤ hSY.1.eigenvalues i)
      (heigBY : ∀ i, (2 : ℝ) ≤ hBY.1.eigenvalues i)
      (hXint : IntegrableOn X (Set.Icc (-Real.pi) Real.pi) volume)
      (hYint : IntegrableOn Y (Set.Icc (-Real.pi) Real.pi) volume)
      (hdiff : BX - BY = (Matrix.realToeplitzSymbol n X)⁻¹ - (Matrix.realToeplitzSymbol n Y)⁻¹) :
      Real.log BX.det - Real.log BY.det ≤
        (n : ℝ) * ((2 * Real.pi)⁻¹ * (2⁻¹ * mS⁻¹ ^ 2) *
          ∫ ω in Set.Icc (-Real.pi) Real.pi, |Y ω - X ω|) := by
    let SX := Matrix.realToeplitzSymbol n X
    let SY := Matrix.realToeplitzSymbol n Y
    have hSX_inv : SX⁻¹ * SX = 1 :=
      Matrix.nonsing_inv_mul SX (isUnit_iff_ne_zero.mpr hSX.det_pos.ne')
    have hSY_mul : SY * SY⁻¹ = 1 :=
      Matrix.mul_nonsing_inv SY (isUnit_iff_ne_zero.mpr hSY.det_pos.ne')
    have hinv_sub : SX⁻¹ - SY⁻¹ = SX⁻¹ * (SY - SX) * SY⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hSY_mul, Matrix.mul_one,
        hSX_inv, Matrix.one_mul]
    have hT_sub : SY - SX = Matrix.realToeplitzSymbol n (Y - X) :=
      (Matrix.realToeplitzSymbol_sub n (intervalIntegrable_of_integrableOn_Icc hYint)
        (intervalIntegrable_of_integrableOn_Icc hXint)).symm
    let M : Matrix (Fin n) (Fin n) ℝ := SY⁻¹ * BY⁻¹ * SX⁻¹
    have htr_eq : (BY⁻¹ * (BX - BY)).trace = (M * Matrix.realToeplitzSymbol n (Y - X)).trace := by
      rw [hdiff, hinv_sub, hT_sub]
      calc (BY⁻¹ * (SX⁻¹ * Matrix.realToeplitzSymbol n (Y - X) * SY⁻¹)).trace
          = ((BY⁻¹ * SX⁻¹ * Matrix.realToeplitzSymbol n (Y - X)) * SY⁻¹).trace := by
            simp only [Matrix.mul_assoc]
        _ = (SY⁻¹ * (BY⁻¹ * SX⁻¹ * Matrix.realToeplitzSymbol n (Y - X))).trace :=
            Matrix.trace_mul_comm _ _
        _ = (M * Matrix.realToeplitzSymbol n (Y - X)).trace := by
            simp only [M, Matrix.mul_assoc]
    have hM_bound (x : Fin n → ℝ) : (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ (2⁻¹ * mS⁻¹ ^ 2) ^ 2 * (x ⬝ᵥ x) := by
      have h1 := inv_mulVec_dot_le_of_eigenvalues_ge hSX hmS heigX x
      have h2 := inv_mulVec_dot_le_of_eigenvalues_ge hBY (by norm_num : (0 : ℝ) < 2) heigBY
        (SX⁻¹ *ᵥ x)
      have h3 := inv_mulVec_dot_le_of_eigenvalues_ge hSY hmS heigY (BY⁻¹ *ᵥ (SX⁻¹ *ᵥ x))
      have hM_mul : M *ᵥ x = SY⁻¹ *ᵥ (BY⁻¹ *ᵥ (SX⁻¹ *ᵥ x)) := by
        dsimp only [M]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [hM_mul]
      calc (SY⁻¹ *ᵥ (BY⁻¹ *ᵥ (SX⁻¹ *ᵥ x))) ⬝ᵥ (SY⁻¹ *ᵥ (BY⁻¹ *ᵥ (SX⁻¹ *ᵥ x)))
          ≤ mS⁻¹ ^ 2 * ((BY⁻¹ *ᵥ (SX⁻¹ *ᵥ x)) ⬝ᵥ (BY⁻¹ *ᵥ (SX⁻¹ *ᵥ x))) := h3
        _ ≤ mS⁻¹ ^ 2 * ((2 : ℝ)⁻¹ ^ 2 * ((SX⁻¹ *ᵥ x) ⬝ᵥ (SX⁻¹ *ᵥ x))) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ mS⁻¹ ^ 2 * ((2 : ℝ)⁻¹ ^ 2 * (mS⁻¹ ^ 2 * (x ⬝ᵥ x))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
        _ = (2⁻¹ * mS⁻¹ ^ 2) ^ 2 * (x ⬝ᵥ x) := by ring
    have htr_le := abs_trace_mul_realToeplitzSymbol_le (by positivity : 0 ≤ 2⁻¹ * mS⁻¹ ^ 2)
      hM_bound (hYint.sub hXint)
    rw [← htr_eq] at htr_le
    have hlog := Matrix.log_det_le_add_trace_mul_sub hBY hBX
    dsimp only [Pi.sub_apply] at htr_le
    have htr_le' : (BY⁻¹ * (BX - BY)).trace ≤
        (n : ℝ) * ((2 * Real.pi)⁻¹ * (2⁻¹ * mS⁻¹ ^ 2) *
          ∫ ω in Set.Icc (-Real.pi) Real.pi, |Y ω - X ω|) :=
      (le_abs_self _).trans htr_le
    linarith [hlog, htr_le']
  have h12 := hstep hS₁ hS₂ hB₁_pd hB₂_pd
    (fun i ↦ (eigenvalues_realToeplitzSymbol_mem_Icc hfS₁ hbndS₁ i).1)
    (fun i ↦ (eigenvalues_realToeplitzSymbol_mem_Icc hfS₂ hbndS₂ i).1)
    (fun i ↦ (hB₂_eig i).1) hfS₁ hfS₂ (by dsimp only [B]; abel)
  have h21 := hstep hS₂ hS₁ hB₂_pd hB₁_pd
    (fun i ↦ (eigenvalues_realToeplitzSymbol_mem_Icc hfS₂ hbndS₂ i).1)
    (fun i ↦ (eigenvalues_realToeplitzSymbol_mem_Icc hfS₁ hbndS₁ i).1)
    (fun i ↦ (hB₁_eig i).1) hfS₂ hfS₁ (by dsimp only [B]; abel)
  have habs_sym :
      ∫ ω in Set.Icc (-Real.pi) Real.pi, |fS₂ ω - fS₁ ω| =
        ∫ ω in Set.Icc (-Real.pi) Real.pi, |fS₁ ω - fS₂ ω| :=
    setIntegral_congr_fun measurableSet_Icc fun ω _ ↦ abs_sub_comm (fS₂ ω) (fS₁ ω)
  rw [habs_sym] at h12
  have hdiff_abs : |Real.log (B fS₁).det - Real.log (B fS₂).det| ≤
      (n : ℝ) * ((2 * Real.pi)⁻¹ * (2⁻¹ * mS⁻¹ ^ 2) *
        ∫ ω in Set.Icc (-Real.pi) Real.pi, |fS₁ ω - fS₂ ω|) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
  calc (n : ℝ)⁻¹ * |Real.log (B fS₁).det - Real.log (B fS₂).det|
      ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ((2 * Real.pi)⁻¹ * (2⁻¹ * mS⁻¹ ^ 2) *
          ∫ ω in Set.Icc (-Real.pi) Real.pi, |fS₁ ω - fS₂ ω|)) :=
        mul_le_mul_of_nonneg_left hdiff_abs (inv_nonneg.mpr hn_pos.le)
    _ = (2 * Real.pi)⁻¹ * (2⁻¹ * mS⁻¹ ^ 2) *
          ∫ ω in Set.Icc (-Real.pi) Real.pi, |fS₁ ω - fS₂ ω| := by
        rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]

/-- `L¹`-Lipschitz stability of `n⁻¹ ln tFactor (T_n(f_S)) (T_n(f_K))` in both `f_S` and `f_K`.
When `f_S₁ = f_S₂`, the first term vanishes and only the `(4π)⁻¹ ∫ |f_K₁ - f_K₂|` term remains. -/
theorem abs_log_tFactor_realToeplitzSymbol_sub_le (n : ℕ) {fS₁ fS₂ fK₁ fK₂ : ℝ → ℝ}
    {mS MS mK MK : ℝ} (hmS : 0 < mS) (hmSK : mS ≤ MS) (hmK : 0 ≤ mK)
    (hfS₁ : IntegrableOn fS₁ (Set.Icc (-Real.pi) Real.pi) volume)
    (hbndS₁ : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fS₁ ω ∈ Set.Icc mS MS)
    (hfS₂ : IntegrableOn fS₂ (Set.Icc (-Real.pi) Real.pi) volume)
    (hbndS₂ : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fS₂ ω ∈ Set.Icc mS MS)
    (hfK₁ : IntegrableOn fK₁ (Set.Icc (-Real.pi) Real.pi) volume)
    (hbndK₁ : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fK₁ ω ∈ Set.Icc mK MK)
    (hfK₂ : IntegrableOn fK₂ (Set.Icc (-Real.pi) Real.pi) volume)
    (hbndK₂ : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fK₂ ω ∈ Set.Icc mK MK) :
    |(n : ℝ)⁻¹ * Real.log (tFactor (Matrix.realToeplitzSymbol n fS₁)
          (Matrix.realToeplitzSymbol n fK₁)) -
        (n : ℝ)⁻¹ * Real.log (tFactor (Matrix.realToeplitzSymbol n fS₂)
          (Matrix.realToeplitzSymbol n fK₂))| ≤
      (2 * Real.pi)⁻¹ * (mS⁻¹ + 2⁻¹ * mS⁻¹ ^ 2 + 2 * (1 + mS)⁻¹) *
          (∫ ω in Set.Icc (-Real.pi) Real.pi, |fS₁ ω - fS₂ ω|) +
        (4 * Real.pi)⁻¹ * (∫ ω in Set.Icc (-Real.pi) Real.pi, |fK₁ ω - fK₂ ω|) := by
  let S₁ := Matrix.realToeplitzSymbol n fS₁
  let S₂ := Matrix.realToeplitzSymbol n fS₂
  have hS₁ := posDef_realToeplitzSymbol_of_bounds hmS hfS₁ hbndS₁ (n := n)
  have hS₂ := posDef_realToeplitzSymbol_of_bounds hmS hfS₂ hbndS₂ (n := n)
  have h1S₁ := posDef_one_add_of_posSemidef hS₁.posSemidef
  have h1S₂ := posDef_one_add_of_posSemidef hS₂.posSemidef
  let B : (ℝ → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
    fun fS ↦ (Matrix.realToeplitzSymbol n fS)⁻¹ + (2 : ℝ) • 1 + Matrix.realToeplitzSymbol n fK₂
  have hB_pd (fS : ℝ → ℝ) (hfS : IntegrableOn fS (Set.Icc (-Real.pi) Real.pi) volume)
      (hbS : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fS ω ∈ Set.Icc mS MS) :
      (B fS).PosDef :=
    (isHermitian_inv_add_two_add_realToeplitzSymbol n fK₂ hmS hfS
        hbS).posDef_iff_eigenvalues_pos.mpr fun i ↦ by
      linarith [(eigenvalues_inv_add_two_add_realToeplitzSymbol_mem_Icc hmS hmSK hmK hfS hbS
        hfK₂ hbndK₂ i).1]
  have hB₁ := hB_pd fS₁ hfS₁ hbndS₁
  have hB₂ := hB_pd fS₂ hfS₂ hbndS₂
  have hlog_eq (fS : ℝ → ℝ) (hS : (Matrix.realToeplitzSymbol n fS).PosDef)
      (h1S : (1 + Matrix.realToeplitzSymbol n fS).PosDef) (hB : (B fS).PosDef) :
      (n : ℝ)⁻¹ * Real.log (tFactor (Matrix.realToeplitzSymbol n fS)
          (Matrix.realToeplitzSymbol n fK₂)) =
        (n : ℝ)⁻¹ * Real.log (Matrix.realToeplitzSymbol n fS).det +
        (n : ℝ)⁻¹ * Real.log (B fS).det -
        2 * ((n : ℝ)⁻¹ * Real.log (1 + Matrix.realToeplitzSymbol n fS).det) := by
    rw [tFactor_eq_mul_det_inv_add_two_add hS]
    change (n : ℝ)⁻¹ * Real.log ((Matrix.realToeplitzSymbol n fS).det * (B fS).det /
        (1 + Matrix.realToeplitzSymbol n fS).det ^ 2) = _
    rw [Real.log_div (mul_ne_zero hS.det_pos.ne' hB.det_pos.ne') (pow_ne_zero 2 h1S.det_pos.ne'),
      Real.log_mul hS.det_pos.ne' hB.det_pos.ne', Real.log_pow]
    push_cast; ring
  have hS_term := abs_log_det_realToeplitzSymbol_sub_le n hmS hfS₁ hbndS₁ hfS₂ hbndS₂
  have hf1S_int₁ : IntegrableOn (fun ω ↦ 1 + fS₁ ω) (Set.Icc (-Real.pi) Real.pi) volume :=
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).add hfS₁
  have hf1S_int₂ : IntegrableOn (fun ω ↦ 1 + fS₂ ω) (Set.Icc (-Real.pi) Real.pi) volume :=
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).add hfS₂
  have hbnd1S₁ : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 1 + fS₁ ω ∈ Set.Icc (1 + mS) (1 + MS) :=
    fun ω hω ↦ ⟨by linarith [(hbndS₁ ω hω).1], by linarith [(hbndS₁ ω hω).2]⟩
  have hbnd1S₂ : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 1 + fS₂ ω ∈ Set.Icc (1 + mS) (1 + MS) :=
    fun ω hω ↦ ⟨by linarith [(hbndS₂ ω hω).1], by linarith [(hbndS₂ ω hω).2]⟩
  have h1S_term := abs_log_det_realToeplitzSymbol_sub_le n (by linarith : 0 < 1 + mS)
    hf1S_int₁ hbnd1S₁ hf1S_int₂ hbnd1S₂
  rw [← realToeplitzSymbol_one_add n hfS₁, ← realToeplitzSymbol_one_add n hfS₂] at h1S_term
  have h1S_int_eq :
      ∫ ω in Set.Icc (-Real.pi) Real.pi, |(1 + fS₁ ω) - (1 + fS₂ ω)| =
        ∫ ω in Set.Icc (-Real.pi) Real.pi, |fS₁ ω - fS₂ ω| :=
    setIntegral_congr_fun measurableSet_Icc fun ω _ ↦ by ring_nf
  rw [h1S_int_eq] at h1S_term
  have hBS_term := abs_log_det_B_sub_fS_le n hmS hmSK hmK hfS₁ hbndS₁ hfS₂ hbndS₂ hfK₂ hbndK₂
  dsimp only at hBS_term
  have hK_term := abs_log_tFactor_realToeplitzSymbol_sub_le_right n hfS₁
    (fun ω hω ↦ hmS.le.trans (hbndS₁ ω hω).1) hfK₁ (fun ω hω ↦ hmK.trans (hbndK₁ ω hω).1)
    hfK₂ (fun ω hω ↦ hmK.trans (hbndK₂ ω hω).1)
  have hS_var :
      |(n : ℝ)⁻¹ * Real.log (tFactor S₁ (Matrix.realToeplitzSymbol n fK₂)) -
          (n : ℝ)⁻¹ * Real.log (tFactor S₂ (Matrix.realToeplitzSymbol n fK₂))| ≤
        (2 * Real.pi)⁻¹ * (mS⁻¹ + 2⁻¹ * mS⁻¹ ^ 2 + 2 * (1 + mS)⁻¹) *
          ∫ ω in Set.Icc (-Real.pi) Real.pi, |fS₁ ω - fS₂ ω| := by
    rw [hlog_eq fS₁ hS₁ h1S₁ hB₁, hlog_eq fS₂ hS₂ h1S₂ hB₂]
    have hdiff_split :
        ((n : ℝ)⁻¹ * Real.log S₁.det + (n : ℝ)⁻¹ * Real.log (B fS₁).det -
            2 * ((n : ℝ)⁻¹ * Real.log (1 + S₁).det)) -
          ((n : ℝ)⁻¹ * Real.log S₂.det + (n : ℝ)⁻¹ * Real.log (B fS₂).det -
            2 * ((n : ℝ)⁻¹ * Real.log (1 + S₂).det)) =
        ((n : ℝ)⁻¹ * Real.log S₁.det - (n : ℝ)⁻¹ * Real.log S₂.det) +
          ((n : ℝ)⁻¹ * Real.log (B fS₁).det - (n : ℝ)⁻¹ * Real.log (B fS₂).det) +
          -(2 * ((n : ℝ)⁻¹ * Real.log (1 + S₁).det - (n : ℝ)⁻¹ * Real.log (1 + S₂).det)) := by
      ring
    rw [hdiff_split]
    have htri1 : |((n : ℝ)⁻¹ * Real.log S₁.det - (n : ℝ)⁻¹ * Real.log S₂.det) +
          ((n : ℝ)⁻¹ * Real.log (B fS₁).det - (n : ℝ)⁻¹ * Real.log (B fS₂).det) +
          -(2 * ((n : ℝ)⁻¹ * Real.log (1 + S₁).det - (n : ℝ)⁻¹ * Real.log (1 + S₂).det))| ≤
        |(n : ℝ)⁻¹ * Real.log S₁.det - (n : ℝ)⁻¹ * Real.log S₂.det| +
          |(n : ℝ)⁻¹ * Real.log (B fS₁).det - (n : ℝ)⁻¹ * Real.log (B fS₂).det| +
          2 * |(n : ℝ)⁻¹ * Real.log (1 + S₁).det - (n : ℝ)⁻¹ * Real.log (1 + S₂).det| := by
      have h1 := abs_add_le
        (((n : ℝ)⁻¹ * Real.log S₁.det - (n : ℝ)⁻¹ * Real.log S₂.det) +
          ((n : ℝ)⁻¹ * Real.log (B fS₁).det - (n : ℝ)⁻¹ * Real.log (B fS₂).det))
        (-(2 * ((n : ℝ)⁻¹ * Real.log (1 + S₁).det - (n : ℝ)⁻¹ * Real.log (1 + S₂).det)))
      have h2 := abs_add_le ((n : ℝ)⁻¹ * Real.log S₁.det - (n : ℝ)⁻¹ * Real.log S₂.det)
        ((n : ℝ)⁻¹ * Real.log (B fS₁).det - (n : ℝ)⁻¹ * Real.log (B fS₂).det)
      rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
      linarith
    have hcomb_eq :
        (2 * Real.pi * mS)⁻¹ * (∫ ω in Set.Icc (-Real.pi) Real.pi, |fS₁ ω - fS₂ ω|) +
          (2 * Real.pi)⁻¹ * (2⁻¹ * mS⁻¹ ^ 2) *
            (∫ ω in Set.Icc (-Real.pi) Real.pi, |fS₁ ω - fS₂ ω|) +
          2 * ((2 * Real.pi * (1 + mS))⁻¹ *
            (∫ ω in Set.Icc (-Real.pi) Real.pi, |fS₁ ω - fS₂ ω|)) =
        (2 * Real.pi)⁻¹ * (mS⁻¹ + 2⁻¹ * mS⁻¹ ^ 2 + 2 * (1 + mS)⁻¹) *
          (∫ ω in Set.Icc (-Real.pi) Real.pi, |fS₁ ω - fS₂ ω|) := by
      have ha : (2 * Real.pi * mS)⁻¹ = (2 * Real.pi)⁻¹ * mS⁻¹ := by rw [mul_inv_rev, mul_comm]
      have hb : (2 * Real.pi * (1 + mS))⁻¹ = (2 * Real.pi)⁻¹ * (1 + mS)⁻¹ := by
        rw [mul_inv_rev, mul_comm]
      rw [ha, hb]; ring
    linarith [htri1, hS_term, hBS_term, h1S_term, hcomb_eq]
  have htri := abs_sub_le
    ((n : ℝ)⁻¹ * Real.log (tFactor S₁ (Matrix.realToeplitzSymbol n fK₁)))
    ((n : ℝ)⁻¹ * Real.log (tFactor S₁ (Matrix.realToeplitzSymbol n fK₂)))
    ((n : ℝ)⁻¹ * Real.log (tFactor S₂ (Matrix.realToeplitzSymbol n fK₂)))
  linarith [htri, hK_term, hS_var]

/-- `L¹`-Lipschitz bound for normalized `2 * klDivOne (1 + T_n(f))` with constant `π⁻¹`
for arbitrary nonnegative integrable symbols on `[-π, π]`. -/
theorem abs_two_mul_klDivOne_realToeplitzSymbol_sub_le (n : ℕ) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : IntegrableOn f₁ (Set.Icc (-Real.pi) Real.pi) volume)
    (hf₁_nn : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ f₁ ω)
    (hf₂ : IntegrableOn f₂ (Set.Icc (-Real.pi) Real.pi) volume)
    (hf₂_nn : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ f₂ ω) :
    |(n : ℝ)⁻¹ * (2 * klDivOne (1 + Matrix.realToeplitzSymbol n f₁)) -
        (n : ℝ)⁻¹ * (2 * klDivOne (1 + Matrix.realToeplitzSymbol n f₂))| ≤
      Real.pi⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω| := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [CharP.cast_eq_zero, inv_zero, zero_mul, sub_self, abs_zero]
    exact mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (integral_nonneg fun _ ↦ abs_nonneg _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let S₁ := Matrix.realToeplitzSymbol n f₁
  let S₂ := Matrix.realToeplitzSymbol n f₂
  have hS₁ : S₁.PosSemidef := Matrix.posSemidef_realToeplitzSymbol_of_nonneg
    (intervalIntegrable_of_integrableOn_Icc hf₁) hf₁_nn
  have hS₂ : S₂.PosSemidef := Matrix.posSemidef_realToeplitzSymbol_of_nonneg
    (intervalIntegrable_of_integrableOn_Icc hf₂) hf₂_nn
  let A₁ := 1 + S₁
  let A₂ := 1 + S₂
  have hA₁ : A₁.PosDef := posDef_one_add_of_posSemidef hS₁
  have hA₂ : A₂.PosDef := posDef_one_add_of_posSemidef hS₂
  have hlog12 : Real.log A₁.det - Real.log A₂.det ≤
      (n : ℝ) * ((2 * Real.pi)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω|) := by
    have h1 := Matrix.log_det_le_add_trace_mul_sub hA₂ hA₁
    have hsub : A₁ - A₂ = Matrix.realToeplitzSymbol n (f₁ - f₂) := by
      dsimp only [A₁, A₂, S₁, S₂]
      rw [add_sub_add_left_eq_sub, Matrix.realToeplitzSymbol_sub n
        (intervalIntegrable_of_integrableOn_Icc hf₁)
        (intervalIntegrable_of_integrableOn_Icc hf₂)]
    have htr := abs_trace_mul_realToeplitzSymbol_le zero_le_one
      (inv_mulVec_dot_le_one_add_posSemidef hS₂) (hf₁.sub hf₂)
    rw [← hsub, mul_one] at htr
    exact (sub_le_iff_le_add'.mpr h1).trans ((le_abs_self _).trans htr)
  have hlog21 : Real.log A₂.det - Real.log A₁.det ≤
      (n : ℝ) * ((2 * Real.pi)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω|) := by
    have h1 := Matrix.log_det_le_add_trace_mul_sub hA₁ hA₂
    have hsub : A₂ - A₁ = Matrix.realToeplitzSymbol n (f₂ - f₁) := by
      dsimp only [A₁, A₂, S₁, S₂]
      rw [add_sub_add_left_eq_sub, Matrix.realToeplitzSymbol_sub n
        (intervalIntegrable_of_integrableOn_Icc hf₂)
        (intervalIntegrable_of_integrableOn_Icc hf₁)]
    have htr := abs_trace_mul_realToeplitzSymbol_le zero_le_one
      (inv_mulVec_dot_le_one_add_posSemidef hS₁) (hf₂.sub hf₁)
    have habs_sym : ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₂ ω - f₁ ω| =
        ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω| :=
      setIntegral_congr_fun measurableSet_Icc fun ω _ ↦ abs_sub_comm _ _
    rw [← hsub, mul_one] at htr
    dsimp only [Pi.sub_apply] at htr
    rw [habs_sym] at htr
    exact (sub_le_iff_le_add'.mpr h1).trans ((le_abs_self _).trans htr)
  have hlog_le : |(n : ℝ)⁻¹ * Real.log A₁.det - (n : ℝ)⁻¹ * Real.log A₂.det| ≤
      (2 * Real.pi)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω| := by
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
    have hdiff : |Real.log A₁.det - Real.log A₂.det| ≤
        (n : ℝ) * ((2 * Real.pi)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω|) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    calc (n : ℝ)⁻¹ * |Real.log A₁.det - Real.log A₂.det|
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ((2 * Real.pi)⁻¹ *
            ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω|)) :=
          mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hn_pos.le)
      _ = (2 * Real.pi)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω| := by
          rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  have hinv_sub : A₁⁻¹ - A₂⁻¹ = A₁⁻¹ * (A₂ - A₁) * A₂⁻¹ := by
    have h1 : A₁⁻¹ * A₁ = 1 := Matrix.nonsing_inv_mul A₁ (isUnit_iff_ne_zero.mpr hA₁.det_pos.ne')
    have h2 : A₂ * A₂⁻¹ = 1 := Matrix.mul_nonsing_inv A₂ (isUnit_iff_ne_zero.mpr hA₂.det_pos.ne')
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, h2, Matrix.mul_one, h1, Matrix.one_mul]
  have hA_sub : A₂ - A₁ = Matrix.realToeplitzSymbol n (f₂ - f₁) := by
    dsimp only [A₁, A₂, S₁, S₂]
    rw [add_sub_add_left_eq_sub, Matrix.realToeplitzSymbol_sub n
      (intervalIntegrable_of_integrableOn_Icc hf₂) (intervalIntegrable_of_integrableOn_Icc hf₁)]
  have htr_eq : A₁⁻¹.trace - A₂⁻¹.trace =
      ((A₂⁻¹ * A₁⁻¹) * Matrix.realToeplitzSymbol n (f₂ - f₁)).trace := by
    rw [← Matrix.trace_sub, hinv_sub, hA_sub]
    calc (A₁⁻¹ * Matrix.realToeplitzSymbol n (f₂ - f₁) * A₂⁻¹).trace
        = (A₂⁻¹ * (A₁⁻¹ * Matrix.realToeplitzSymbol n (f₂ - f₁))).trace :=
          Matrix.trace_mul_comm _ _
      _ = ((A₂⁻¹ * A₁⁻¹) * Matrix.realToeplitzSymbol n (f₂ - f₁)).trace := by
          simp only [Matrix.mul_assoc]
  have hM_bound (x : Fin n → ℝ) :
      ((A₂⁻¹ * A₁⁻¹) *ᵥ x) ⬝ᵥ ((A₂⁻¹ * A₁⁻¹) *ᵥ x) ≤ 1 ^ 2 * (x ⬝ᵥ x) := by
    have h1 : (A₁⁻¹ *ᵥ x) ⬝ᵥ (A₁⁻¹ *ᵥ x) ≤ x ⬝ᵥ x := by
      simpa only [one_pow, one_mul] using inv_mulVec_dot_le_one_add_posSemidef hS₁ x
    have h2 : (A₂⁻¹ *ᵥ (A₁⁻¹ *ᵥ x)) ⬝ᵥ (A₂⁻¹ *ᵥ (A₁⁻¹ *ᵥ x)) ≤ (A₁⁻¹ *ᵥ x) ⬝ᵥ (A₁⁻¹ *ᵥ x) := by
      simpa only [one_pow, one_mul] using inv_mulVec_dot_le_one_add_posSemidef hS₂ (A₁⁻¹ *ᵥ x)
    rw [← Matrix.mulVec_mulVec, one_pow, one_mul]
    exact h2.trans h1
  have htr_le := abs_trace_mul_realToeplitzSymbol_le zero_le_one hM_bound (hf₂.sub hf₁)
  have habs_sym : ∫ ω in Set.Icc (-Real.pi) Real.pi, |(f₂ - f₁) ω| =
      ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω| :=
    setIntegral_congr_fun measurableSet_Icc fun ω _ ↦ abs_sub_comm (f₂ ω) (f₁ ω)
  rw [← htr_eq, habs_sym, mul_one] at htr_le
  have htr_scaled : |(n : ℝ)⁻¹ * (A₁⁻¹.trace - A₂⁻¹.trace)| ≤
      (2 * Real.pi)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω| := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
    calc (n : ℝ)⁻¹ * |A₁⁻¹.trace - A₂⁻¹.trace|
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ((2 * Real.pi)⁻¹ *
            ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω|)) :=
          mul_le_mul_of_nonneg_left htr_le (inv_nonneg.mpr hn_pos.le)
      _ = (2 * Real.pi)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω| := by
          rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  have hkl_eq (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) :
      2 * klDivOne A = Real.log A.det + A⁻¹.trace - (n : ℝ) := by
    rw [klDivOne_eq_closed_form hA]; ring
  rw [show 1 + Matrix.realToeplitzSymbol n f₁ = A₁ from rfl,
    show 1 + Matrix.realToeplitzSymbol n f₂ = A₂ from rfl, hkl_eq A₁ hA₁, hkl_eq A₂ hA₂]
  have hdiff_kl :
      (n : ℝ)⁻¹ * (Real.log A₁.det + A₁⁻¹.trace - (n : ℝ)) -
        (n : ℝ)⁻¹ * (Real.log A₂.det + A₂⁻¹.trace - (n : ℝ)) =
      ((n : ℝ)⁻¹ * Real.log A₁.det - (n : ℝ)⁻¹ * Real.log A₂.det) +
        ((n : ℝ)⁻¹ * (A₁⁻¹.trace - A₂⁻¹.trace)) := by ring
  rw [hdiff_kl]
  have htri := abs_add_le ((n : ℝ)⁻¹ * Real.log A₁.det - (n : ℝ)⁻¹ * Real.log A₂.det)
    ((n : ℝ)⁻¹ * (A₁⁻¹.trace - A₂⁻¹.trace))
  have hpi_sum : (2 * Real.pi)⁻¹ + (2 * Real.pi)⁻¹ = Real.pi⁻¹ := by field_simp; ring
  calc |(n : ℝ)⁻¹ * Real.log A₁.det - (n : ℝ)⁻¹ * Real.log A₂.det +
          (n : ℝ)⁻¹ * (A₁⁻¹.trace - A₂⁻¹.trace)|
      ≤ |(n : ℝ)⁻¹ * Real.log A₁.det - (n : ℝ)⁻¹ * Real.log A₂.det| +
          |(n : ℝ)⁻¹ * (A₁⁻¹.trace - A₂⁻¹.trace)| := htri
    _ ≤ (2 * Real.pi)⁻¹ * (∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω|) +
          (2 * Real.pi)⁻¹ * (∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω|) :=
        add_le_add hlog_le htr_scaled
    _ = ((2 * Real.pi)⁻¹ + (2 * Real.pi)⁻¹) *
          (∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω|) := by rw [add_mul]
    _ = Real.pi⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω| := by rw [hpi_sum]

private lemma abs_log_stationary_arg_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.log (1 + x * (y - x) / (1 + x) ^ 2)| ≤ 2 * x + y := by
  have h1x : (0 : ℝ) < 1 + x := by linarith
  have hid : 1 + x * (y - x) / (1 + x) ^ 2 = (1 + 2 * x + x * y) / (1 + x) ^ 2 := by
    field_simp [h1x.ne']; ring
  rw [hid]
  have hnum_ge : 1 ≤ 1 + 2 * x + x * y := by nlinarith
  have harg_ge : ((1 + x) ^ 2)⁻¹ ≤ (1 + 2 * x + x * y) / (1 + x) ^ 2 := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right hnum_ge (sq_nonneg _)
  have hlow : -(2 * x) ≤ Real.log ((1 + 2 * x + x * y) / (1 + x) ^ 2) := by
    have hlog1 := Real.log_le_sub_one_of_pos h1x
    have h1 : Real.log (((1 + x) ^ 2)⁻¹) = -2 * Real.log (1 + x) := by
      rw [Real.log_inv, Real.log_pow, Nat.cast_ofNat]; ring
    have h2 : Real.log (((1 + x) ^ 2)⁻¹) ≤ Real.log ((1 + 2 * x + x * y) / (1 + x) ^ 2) :=
      Real.log_le_log (by positivity) harg_ge
    linarith
  have harg_le : (1 + 2 * x + x * y) / (1 + x) ^ 2 ≤ 1 + y := by
    rw [div_le_iff₀ (sq_pos_of_pos h1x)]
    nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) hy]
  have hupp : Real.log ((1 + 2 * x + x * y) / (1 + x) ^ 2) ≤ y := by
    have h1 := Real.log_le_log (div_pos (by linarith) (sq_pos_of_pos h1x)) harg_le
    have h2 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + y)
    linarith
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Integrability of the `stationaryFFactor` integrand on `[-π, π]` for any nonnegative
integrable symbols `fS, fK` (with no upper or positive-lower spectral bounds). -/
theorem integrableOn_log_stationary_arg {fS fK : ℝ → ℝ}
    (hfS : IntegrableOn fS (Set.Icc (-Real.pi) Real.pi) volume)
    (hfS_nn : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ fS ω)
    (hfK : IntegrableOn fK (Set.Icc (-Real.pi) Real.pi) volume)
    (hfK_nn : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ fK ω) :
    IntegrableOn (fun ω ↦ Real.log (1 + fS ω * (fK ω - fS ω) / (1 + fS ω) ^ 2))
      (Set.Icc (-Real.pi) Real.pi) volume := by
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ Real.log (1 + fS ω * (fK ω - fS ω) / (1 + fS ω) ^ 2))
      (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
    AEMeasurable.aestronglyMeasurable
      (Real.measurable_log.comp_aemeasurable
        (aemeasurable_const.add ((hfS.aemeasurable.mul (hfK.aemeasurable.sub
          hfS.aemeasurable)).div ((aemeasurable_const.add hfS.aemeasurable).pow_const 2))))
  refine ((hfS.const_mul 2).add hfK).mono' hmeas ?_
  refine ae_restrict_of_forall_mem measurableSet_Icc fun ω hω ↦ ?_
  simpa only [Real.norm_eq_abs, Pi.add_apply] using
    abs_log_stationary_arg_le (hfS_nn ω hω) (hfK_nn ω hω)

/-- Bound-free `L¹`-Lipschitz bound on `(2π)⁻¹ stationaryFFactor fS fK` with respect to `fK`. -/
theorem abs_stationaryFFactor_sub_le {fS fK₁ fK₂ : ℝ → ℝ}
    (hfS : IntegrableOn fS (Set.Icc (-Real.pi) Real.pi) volume)
    (hfS_nn : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ fS ω)
    (hfK₁ : IntegrableOn fK₁ (Set.Icc (-Real.pi) Real.pi) volume)
    (hfK₁_nn : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ fK₁ ω)
    (hfK₂ : IntegrableOn fK₂ (Set.Icc (-Real.pi) Real.pi) volume)
    (hfK₂_nn : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ fK₂ ω) :
    |(2 * Real.pi)⁻¹ * stationaryFFactor fS fK₁ -
        (2 * Real.pi)⁻¹ * stationaryFFactor fS fK₂| ≤
      (4 * Real.pi)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, |fK₁ ω - fK₂ ω| := by
  have hint₁ := integrableOn_log_stationary_arg hfS hfS_nn hfK₁ hfK₁_nn
  have hint₂ := integrableOn_log_stationary_arg hfS hfS_nn hfK₂ hfK₂_nn
  rw [stationaryFFactor_def, stationaryFFactor_def, ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.mpr Real.two_pi_pos), ← integral_sub hint₁ hint₂]
  have hpt : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi,
      |Real.log (1 + fS ω * (fK₁ ω - fS ω) / (1 + fS ω) ^ 2) -
        Real.log (1 + fS ω * (fK₂ ω - fS ω) / (1 + fS ω) ^ 2)| ≤ (2 : ℝ)⁻¹ * |fK₁ ω - fK₂ ω| := by
    intro ω hω
    rcases eq_or_lt_of_le (hfS_nn ω hω) with hS0_eq | hS0
    · simp only [← hS0_eq, zero_mul, zero_div, add_zero, sub_self, abs_zero]
      exact mul_nonneg (by positivity) (abs_nonneg _)
    have hK₁0 : 0 ≤ fK₁ ω := hfK₁_nn ω hω
    have hK₂0 : 0 ≤ fK₂ ω := hfK₂_nn ω hω
    have harg_pos (v : ℝ) (hv : 0 ≤ v) :
        0 < 1 + fS ω * (v - fS ω) / (1 + fS ω) ^ 2 := by
      have hid : 1 + fS ω * (v - fS ω) / (1 + fS ω) ^ 2 =
          (1 + 2 * fS ω + fS ω * v) / (1 + fS ω) ^ 2 := by
        field_simp [(by linarith : 1 + fS ω ≠ 0)]; ring
      rw [hid]; positivity
    have hdiff_step (v₁ v₂ : ℝ) (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) :
        Real.log (1 + fS ω * (v₁ - fS ω) / (1 + fS ω) ^ 2) -
          Real.log (1 + fS ω * (v₂ - fS ω) / (1 + fS ω) ^ 2) ≤ (2 : ℝ)⁻¹ * |v₁ - v₂| := by
      let a₁ := 1 + fS ω * (v₁ - fS ω) / (1 + fS ω) ^ 2
      let a₂ := 1 + fS ω * (v₂ - fS ω) / (1 + fS ω) ^ 2
      have ha₁ : 0 < a₁ := harg_pos v₁ hv₁
      have ha₂ : 0 < a₂ := harg_pos v₂ hv₂
      have hlog : Real.log a₁ - Real.log a₂ ≤ (a₁ - a₂) / a₂ := by
        rw [← Real.log_div ha₁.ne' ha₂.ne']
        have hl := Real.log_le_sub_one_of_pos (div_pos ha₁ ha₂)
        rwa [show a₁ / a₂ - 1 = (a₁ - a₂) / a₂ from by field_simp [ha₂.ne']] at hl
      have hratio : (a₁ - a₂) / a₂ = fS ω * (v₁ - v₂) / (1 + 2 * fS ω + fS ω * v₂) := by
        have ha₂_eq : a₂ = (1 + 2 * fS ω + fS ω * v₂) / (1 + fS ω) ^ 2 := by
          dsimp only [a₂]; field_simp [(by linarith : 1 + fS ω ≠ 0)]; ring
        have hdiff_eq : a₁ - a₂ = fS ω * (v₁ - v₂) / (1 + fS ω) ^ 2 := by
          dsimp only [a₁, a₂]; ring
        rw [hdiff_eq, ha₂_eq,
          div_div_div_cancel_right₀ (pow_ne_zero 2 (by linarith : 1 + fS ω ≠ 0))]
      have hden : 2 * fS ω ≤ 1 + 2 * fS ω + fS ω * v₂ := by nlinarith
      have hbound : fS ω * (v₁ - v₂) / (1 + 2 * fS ω + fS ω * v₂) ≤ (2 : ℝ)⁻¹ * |v₁ - v₂| := by
        calc fS ω * (v₁ - v₂) / (1 + 2 * fS ω + fS ω * v₂)
            ≤ fS ω * |v₁ - v₂| / (1 + 2 * fS ω + fS ω * v₂) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (le_abs_self _) hS0.le) (by positivity)
          _ ≤ fS ω * |v₁ - v₂| / (2 * fS ω) :=
              div_le_div_of_nonneg_left (mul_nonneg hS0.le (abs_nonneg _)) (by positivity) hden
          _ = (2 : ℝ)⁻¹ * |v₁ - v₂| := by field_simp [hS0.ne']
      exact hlog.trans (by rw [hratio]; exact hbound)
    rw [abs_le]
    have h1 := hdiff_step (fK₁ ω) (fK₂ ω) hK₁0 hK₂0
    have h2 := hdiff_step (fK₂ ω) (fK₁ ω) hK₂0 hK₁0
    rw [abs_sub_comm (fK₂ ω) (fK₁ ω)] at h2
    exact ⟨by linarith, h1⟩
  have hmono_int :
      |∫ ω in Set.Icc (-Real.pi) Real.pi,
          (Real.log (1 + fS ω * (fK₁ ω - fS ω) / (1 + fS ω) ^ 2) -
            Real.log (1 + fS ω * (fK₂ ω - fS ω) / (1 + fS ω) ^ 2))| ≤
        ∫ ω in Set.Icc (-Real.pi) Real.pi, (2 : ℝ)⁻¹ * |fK₁ ω - fK₂ ω| := by
    have h1 : |∫ ω in Set.Icc (-Real.pi) Real.pi,
          (Real.log (1 + fS ω * (fK₁ ω - fS ω) / (1 + fS ω) ^ 2) -
            Real.log (1 + fS ω * (fK₂ ω - fS ω) / (1 + fS ω) ^ 2))| ≤
        ∫ ω in Set.Icc (-Real.pi) Real.pi,
          |Real.log (1 + fS ω * (fK₁ ω - fS ω) / (1 + fS ω) ^ 2) -
            Real.log (1 + fS ω * (fK₂ ω - fS ω) / (1 + fS ω) ^ 2)| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun ω ↦ Real.log (1 + fS ω * (fK₁ ω - fS ω) / (1 + fS ω) ^ 2) -
          Real.log (1 + fS ω * (fK₂ ω - fS ω) / (1 + fS ω) ^ 2))
    have h2 := setIntegral_mono_on (hint₁.sub hint₂).abs
      ((hfK₁.sub hfK₂).abs.const_mul (2 : ℝ)⁻¹) measurableSet_Icc hpt
    exact h1.trans h2
  rw [integral_const_mul] at hmono_int
  have hstep := mul_le_mul_of_nonneg_left hmono_int (inv_pos.mpr Real.two_pi_pos).le
  exact hstep.trans_eq (by ring)

/-- `L¹` convergence of nonnegative symbol truncations `min (f ω) M → f ω` on `[-π, π]`. -/
theorem tendsto_integral_sub_min_nat {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (-Real.pi) Real.pi) volume)
    (hf_nn : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ f ω) :
    Tendsto (fun M : ℕ ↦ ∫ ω in Set.Icc (-Real.pi) Real.pi, |f ω - min (f ω) (M : ℝ)|)
      atTop (𝓝 0) := by
  have h_meas (M : ℕ) : AEStronglyMeasurable (fun ω ↦ |f ω - min (f ω) (M : ℝ)|)
      (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
    continuous_abs.comp_aestronglyMeasurable
      (hf.aemeasurable.sub (hf.aemeasurable.min aemeasurable_const)).aestronglyMeasurable
  have h_le (M : ℕ) : ∀ᵐ ω ∂(volume.restrict (Set.Icc (-Real.pi) Real.pi)),
      ‖|f ω - min (f ω) (M : ℝ)|‖ ≤ f ω := by
    refine ae_restrict_of_forall_mem measurableSet_Icc fun ω hω ↦ ?_
    have h0 := hf_nn ω hω
    have hmin_nn : 0 ≤ min (f ω) (M : ℝ) := le_min h0 (Nat.cast_nonneg M)
    have hmin_le : min (f ω) (M : ℝ) ≤ f ω := min_le_left _ _
    rw [Real.norm_eq_abs, abs_abs, abs_of_nonneg (sub_nonneg.mpr hmin_le)]
    linarith
  have h_lim : ∀ᵐ ω ∂(volume.restrict (Set.Icc (-Real.pi) Real.pi)),
      Tendsto (fun M : ℕ ↦ |f ω - min (f ω) (M : ℝ)|) atTop (𝓝 (0 : ℝ)) := by
    refine Eventually.of_forall fun ω ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (f ω)
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun M hM ↦ ?_⟩)
    dsimp only
    rw [min_eq_left (hN.trans (Nat.cast_le.mpr hM)), sub_self, abs_zero]
  simpa using MeasureTheory.tendsto_integral_of_dominated_convergence f h_meas hf h_le h_lim

/-- **Unconditional `tFactor` Szegő limit (bound-free)**: without Toeplitz commutativity or
upper/positive-lower spectral bounds, for any nonnegative even integrable symbols `f_S, f_K` on
`[-π, π]`,
`n⁻¹ ln tFactor (T_n(f_S)) (T_n(f_K)) → (2 * π)⁻¹ * stationaryFFactor f_S f_K`. -/
theorem tendsto_log_tFactor_realToeplitzSymbol_div_n {fS fK : ℝ → ℝ}
    (hfS : IntegrableOn fS (Set.Icc (-Real.pi) Real.pi) volume)
    (hevenS : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fS (-ω) = fS ω)
    (hfS_nn : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ fS ω)
    (hfK : IntegrableOn fK (Set.Icc (-Real.pi) Real.pi) volume)
    (hevenK : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fK (-ω) = fK ω)
    (hfK_nn : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ fK ω) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        Real.log (tFactor (Matrix.realToeplitzSymbol n fS) (Matrix.realToeplitzSymbol n fK)))
      atTop (𝓝 ((2 * Real.pi)⁻¹ * stationaryFFactor fS fK)) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  let fKt : ℕ → ℝ → ℝ := fun K ω ↦ min (fK ω) (K : ℝ)
  have hfKt_int (K : ℕ) : IntegrableOn (fKt K) (Set.Icc (-Real.pi) Real.pi) volume := by
    have : IsFiniteMeasure (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := ⟨by simp⟩
    refine Integrable.of_bound
      (AEMeasurable.aestronglyMeasurable (hfK.aemeasurable.min aemeasurable_const)) (K : ℝ) ?_
    refine ae_restrict_of_forall_mem measurableSet_Icc fun ω hω ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hfK_nn ω hω) (Nat.cast_nonneg K))]
    exact min_le_right _ _
  have hfKt_even (K : ℕ) : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fKt K (-ω) = fKt K ω := by
    intro ω hω; dsimp only [fKt]; rw [hevenK ω hω]
  have hfKt_bnd (K : ℕ) : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fKt K ω ∈ Set.Icc 0 (K : ℝ) :=
    fun ω hω ↦ ⟨le_min (hfK_nn ω hω) (Nat.cast_nonneg K), min_le_right _ _⟩
  have hlim_K : Tendsto (fun K : ℕ ↦ (4 * Real.pi)⁻¹ *
      ∫ ω in Set.Icc (-Real.pi) Real.pi, |fK ω - fKt K ω|) atTop (𝓝 0) := by
    simpa using (tendsto_integral_sub_min_nat hfK hfK_nn).const_mul (4 * Real.pi)⁻¹
  obtain ⟨K, hK_lt⟩ := eventually_atTop.mp
    (hlim_K.eventually (gt_mem_nhds (by linarith : 0 < ε / 4)))
  let g : ℕ → ℝ → ℝ := fun M ω ↦ min (fS ω) (M : ℝ) + ((M : ℝ) + 1)⁻¹
  have hg_int (M : ℕ) : IntegrableOn (g M) (Set.Icc (-Real.pi) Real.pi) volume := by
    have hmin_int : IntegrableOn (fun ω ↦ min (fS ω) (M : ℝ))
        (Set.Icc (-Real.pi) Real.pi) volume := by
      have : IsFiniteMeasure (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := ⟨by simp⟩
      refine Integrable.of_bound
        (AEMeasurable.aestronglyMeasurable (hfS.aemeasurable.min aemeasurable_const)) (M : ℝ) ?_
      refine ae_restrict_of_forall_mem measurableSet_Icc fun ω hω ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hfS_nn ω hω) (Nat.cast_nonneg M))]
      exact min_le_right _ _
    exact hmin_int.add (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hg_even (M : ℕ) : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, g M (-ω) = g M ω := fun ω hω ↦ by
    dsimp only [g]; rw [hevenS ω hω]
  have hg_bnd (M : ℕ) : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi,
      g M ω ∈ Set.Icc (((M : ℝ) + 1)⁻¹) ((M : ℝ) + ((M : ℝ) + 1)⁻¹) := fun ω hω ↦ by
    have h1 := le_min (hfS_nn ω hω) (Nat.cast_nonneg M)
    have h2 : min (fS ω) (M : ℝ) ≤ (M : ℝ) := min_le_right _ _
    exact ⟨by dsimp [g]; linarith, by dsimp [g]; linarith⟩
  have hS_L1_lim : Tendsto (fun M : ℕ ↦ (2 * Real.pi)⁻¹ * ((K : ℝ) + 4) *
      ∫ ω in Set.Icc (-Real.pi) Real.pi, |fS ω - g M ω|) atTop (𝓝 0) := by
    have hadd_lim : Tendsto (fun M : ℕ ↦
        (∫ ω in Set.Icc (-Real.pi) Real.pi, |fS ω - min (fS ω) (M : ℝ)|) +
          2 * Real.pi * ((M : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      have h0 : Tendsto (fun M : ℕ ↦ 2 * Real.pi * ((M : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        have ht := tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
        simpa using ht.const_mul (2 * Real.pi)
      simpa using (tendsto_integral_sub_min_nat hfS hfS_nn).add h0
    have hle (M : ℕ) : ∫ ω in Set.Icc (-Real.pi) Real.pi, |fS ω - g M ω| ≤
        (∫ ω in Set.Icc (-Real.pi) Real.pi, |fS ω - min (fS ω) (M : ℝ)|) +
          2 * Real.pi * ((M : ℝ) + 1)⁻¹ := by
      have hint1 : IntegrableOn (fun ω ↦ |fS ω - min (fS ω) (M : ℝ)|)
          (Set.Icc (-Real.pi) Real.pi) volume :=
        (hfS.sub (Integrable.of_bound (AEMeasurable.aestronglyMeasurable
          (hfS.aemeasurable.min aemeasurable_const)) (M : ℝ) (by
            have : IsFiniteMeasure (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := ⟨by simp⟩
            refine ae_restrict_of_forall_mem measurableSet_Icc fun ω hω ↦ ?_
            rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hfS_nn ω hω) (Nat.cast_nonneg M))]
            exact min_le_right _ _))).abs
      have hint2 : IntegrableOn (fun _ : ℝ ↦ ((M : ℝ) + 1)⁻¹)
          (Set.Icc (-Real.pi) Real.pi) volume := integrableOn_const (hs := measure_Icc_lt_top.ne)
      have hmono := setIntegral_mono_on (hfS.sub (hg_int M)).abs (hint1.add hint2)
        measurableSet_Icc fun ω _ ↦ by
          have hinv_nn : 0 ≤ ((M : ℝ) + 1)⁻¹ := by positivity
          have htri2 := abs_sub_le (fS ω) (min (fS ω) (M : ℝ)) (g M ω)
          rw [show min (fS ω) (M : ℝ) - g M ω = -((M : ℝ) + 1)⁻¹ by dsimp [g]; ring,
            abs_neg, abs_of_nonneg hinv_nn] at htri2
          exact htri2
      have hadd := integral_add hint1 hint2
      have hconst : ∫ _ω in Set.Icc (-Real.pi) Real.pi, ((M : ℝ) + 1)⁻¹ =
          2 * Real.pi * ((M : ℝ) + 1)⁻¹ := by
        rw [setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
        ring
      dsimp only [Pi.sub_apply, Pi.add_apply] at hmono
      linarith
    have hlow_zero (M : ℕ) : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ * ((K : ℝ) + 4) *
        ∫ ω in Set.Icc (-Real.pi) Real.pi, |fS ω - g M ω| :=
      mul_nonneg (by positivity) (integral_nonneg fun _ ↦ abs_nonneg _)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hadd_lim.const_mul ((2 * Real.pi)⁻¹ * ((K : ℝ) + 4)))
      (Eventually.of_forall hlow_zero)
      (Eventually.of_forall fun M ↦ mul_le_mul_of_nonneg_left (hle M) (by positivity))
  have hstat_M_lim : Tendsto (fun M : ℕ ↦ (2 * Real.pi)⁻¹ * stationaryFFactor (g M) (fKt K))
      atTop (𝓝 ((2 * Real.pi)⁻¹ * stationaryFFactor fS (fKt K))) := by
    refine Tendsto.const_mul (2 * Real.pi)⁻¹ ?_
    simp_rw [stationaryFFactor_def]
    let bound : ℝ → ℝ := fun ω ↦ 2 * (fS ω + 1) + (K : ℝ)
    have hbound_int : IntegrableOn bound (Set.Icc (-Real.pi) Real.pi) volume :=
      ((hfS.add (integrableOn_const (hs := measure_Icc_lt_top.ne))).const_mul 2).add
        (integrableOn_const (hs := measure_Icc_lt_top.ne))
    have hmeas (M : ℕ) : AEStronglyMeasurable
        (fun ω ↦ Real.log (1 + g M ω * (fKt K ω - g M ω) / (1 + g M ω) ^ 2))
        (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
      (integrableOn_log_stationary_arg (hg_int M)
        (fun ω hω ↦ (by positivity : (0 : ℝ) ≤ ((M : ℝ) + 1)⁻¹).trans (hg_bnd M ω hω).1)
        (hfKt_int K) (fun ω hω ↦ (hfKt_bnd K ω hω).1)).aestronglyMeasurable
    have hle (M : ℕ) : ∀ᵐ ω ∂(volume.restrict (Set.Icc (-Real.pi) Real.pi)),
        ‖Real.log (1 + g M ω * (fKt K ω - g M ω) / (1 + g M ω) ^ 2)‖ ≤ bound ω := by
      refine ae_restrict_of_forall_mem measurableSet_Icc fun ω hω ↦ ?_
      have hg_nn : 0 ≤ g M ω :=
        (by positivity : (0 : ℝ) ≤ ((M : ℝ) + 1)⁻¹).trans (hg_bnd M ω hω).1
      have hg_le : g M ω ≤ fS ω + 1 := by
        dsimp only [g]
        have hmin := min_le_left (fS ω) (M : ℝ)
        have hinv : ((M : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        linarith
      have hkt_bnd := hfKt_bnd K ω hω
      rw [Real.norm_eq_abs]
      exact (abs_log_stationary_arg_le hg_nn hkt_bnd.1).trans
        (by dsimp only [bound]; linarith [hkt_bnd.2])
    have hpt_lim : ∀ᵐ ω ∂(volume.restrict (Set.Icc (-Real.pi) Real.pi)),
        Tendsto (fun M : ℕ ↦ Real.log (1 + g M ω * (fKt K ω - g M ω) / (1 + g M ω) ^ 2))
          atTop (𝓝 (Real.log (1 + fS ω * (fKt K ω - fS ω) / (1 + fS ω) ^ 2))) := by
      refine ae_restrict_of_forall_mem measurableSet_Icc fun ω hω ↦ ?_
      have hg_lim : Tendsto (fun M : ℕ ↦ g M ω) atTop (𝓝 (fS ω)) := by
        obtain ⟨N, hN⟩ := exists_nat_ge (fS ω)
        have hmin_lim : Tendsto (fun M : ℕ ↦ min (fS ω) (M : ℝ)) atTop (𝓝 (fS ω)) :=
          tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun M hM ↦
            (min_eq_left (hN.trans (Nat.cast_le.mpr hM))).symm⟩)
        have hinv_lim : Tendsto (fun M : ℕ ↦ ((M : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
        simpa using hmin_lim.add hinv_lim
      have h1S : 1 + fS ω ≠ 0 := by linarith [hfS_nn ω hω]
      have harg_pos : 0 < 1 + fS ω * (fKt K ω - fS ω) / (1 + fS ω) ^ 2 := by
        have hid : 1 + fS ω * (fKt K ω - fS ω) / (1 + fS ω) ^ 2 =
            (1 + 2 * fS ω + fS ω * fKt K ω) / (1 + fS ω) ^ 2 := by
          field_simp [h1S]; ring
        rw [hid]
        exact div_pos (by nlinarith [hfS_nn ω hω, (hfKt_bnd K ω hω).1])
          (sq_pos_of_pos (by linarith [hfS_nn ω hω]))
      have harg_cont : ContinuousAt
          (fun x : ℝ ↦ 1 + x * (fKt K ω - x) / (1 + x) ^ 2) (fS ω) := by
        refine continuousAt_const.add ((continuousAt_id.mul
          (continuousAt_const.sub continuousAt_id)).div
            ((continuousAt_const.add continuousAt_id).pow 2) (pow_ne_zero 2 h1S))
      exact (Real.continuousAt_log harg_pos.ne').tendsto.comp (harg_cont.tendsto.comp hg_lim)
    exact MeasureTheory.tendsto_integral_of_dominated_convergence bound hmeas hbound_int hle
      hpt_lim
  obtain ⟨M1, hM1⟩ := eventually_atTop.mp
    (hS_L1_lim.eventually (gt_mem_nhds (by linarith : 0 < ε / 6)))
  obtain ⟨M2, hM2⟩ := Metric.tendsto_atTop.mp hstat_M_lim (ε / 6) (by linarith)
  let M := max M1 M2
  have hM_t : (2 * Real.pi)⁻¹ * ((K : ℝ) + 4) *
      ∫ ω in Set.Icc (-Real.pi) Real.pi, |fS ω - g M ω| < ε / 6 := hM1 M (le_max_left _ _)
  have hM_st : |(2 * Real.pi)⁻¹ * stationaryFFactor (g M) (fKt K) -
      (2 * Real.pi)⁻¹ * stationaryFFactor fS (fKt K)| < ε / 6 := by
    simpa [Real.dist_eq] using hM2 M (le_max_right _ _)
  have hM_m : (0 : ℝ) < ((M : ℝ) + 1)⁻¹ := by positivity
  have hM_mm : ((M : ℝ) + 1)⁻¹ ≤ (M : ℝ) + ((M : ℝ) + 1)⁻¹ := by
    linarith [Nat.cast_nonneg (α := ℝ) M]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (tendsto_log_tFactor_realToeplitzSymbol_div_n_of_bounds hM_m hM_mm le_rfl
      (hg_int M) (hg_even M) (hg_bnd M) (hfKt_int K) (hfKt_even K) (hfKt_bnd K))
    (ε / 6) (by linarith)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 := abs_log_tFactor_realToeplitzSymbol_sub_le_right n hfS hfS_nn hfK hfK_nn
    (hfKt_int K) (fun ω hω ↦ (hfKt_bnd K ω hω).1)
  have h2 := abs_log_tFactor_realToeplitzSymbol_sub_le_left n (Nat.cast_nonneg K)
    hfS hfS_nn (hg_int M) (fun ω hω ↦ hM_m.le.trans (hg_bnd M ω hω).1)
    (hfKt_int K) (hfKt_bnd K)
  have h3 := hN n hn
  rw [Real.dist_eq] at h3
  have h4 := hM_st
  have h5 := abs_stationaryFFactor_sub_le hfS hfS_nn (hfKt_int K) (fun ω hω ↦ (hfKt_bnd K ω hω).1)
    hfK hfK_nn
  have hK_sym : ∫ ω in Set.Icc (-Real.pi) Real.pi, |fKt K ω - fK ω| =
      ∫ ω in Set.Icc (-Real.pi) Real.pi, |fK ω - fKt K ω| :=
    setIntegral_congr_fun measurableSet_Icc fun ω _ ↦ abs_sub_comm _ _
  rw [hK_sym] at h5
  have htri1 := abs_sub_le
    ((n : ℝ)⁻¹ * Real.log (tFactor (Matrix.realToeplitzSymbol n fS)
      (Matrix.realToeplitzSymbol n fK)))
    ((n : ℝ)⁻¹ * Real.log (tFactor (Matrix.realToeplitzSymbol n fS)
      (Matrix.realToeplitzSymbol n (fKt K))))
    ((2 * Real.pi)⁻¹ * stationaryFFactor fS fK)
  have htri2 := abs_sub_le
    ((n : ℝ)⁻¹ * Real.log (tFactor (Matrix.realToeplitzSymbol n fS)
      (Matrix.realToeplitzSymbol n (fKt K))))
    ((n : ℝ)⁻¹ * Real.log (tFactor (Matrix.realToeplitzSymbol n (g M))
      (Matrix.realToeplitzSymbol n (fKt K))))
    ((2 * Real.pi)⁻¹ * stationaryFFactor fS fK)
  have htri3 := abs_sub_le
    ((n : ℝ)⁻¹ * Real.log (tFactor (Matrix.realToeplitzSymbol n (g M))
      (Matrix.realToeplitzSymbol n (fKt K))))
    ((2 * Real.pi)⁻¹ * stationaryFFactor (g M) (fKt K))
    ((2 * Real.pi)⁻¹ * stationaryFFactor fS fK)
  have htri4 := abs_sub_le
    ((2 * Real.pi)⁻¹ * stationaryFFactor (g M) (fKt K))
    ((2 * Real.pi)⁻¹ * stationaryFFactor fS (fKt K))
    ((2 * Real.pi)⁻¹ * stationaryFFactor fS fK)
  have hK_lt' := hK_lt K le_rfl
  linarith [htri1, htri2, htri3, htri4, h1, hK_lt', h2, hM_t, h3, h4, h5]

private lemma klScalarDiv_one_add_lipschitz {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |klScalarDiv (1 + x) - klScalarDiv (1 + y)| ≤ (1 / 4 : ℝ) * |x - y| := by
  let φ : ℝ → ℝ := fun t ↦ Real.log (1 + t) + (1 + t)⁻¹ - 1
  let ψ : ℝ → ℝ := fun t ↦ t / 4 - φ t
  have hderiv (t : ℝ) (ht : -1 < t) : HasDerivAt φ (t / (1 + t) ^ 2) t := by
    have h1t : 1 + t ≠ 0 := by linarith
    have hlog := ((hasDerivAt_id' t).const_add 1).log h1t
    have hinv := ((hasDerivAt_id' t).const_add 1).inv h1t
    have hcomb := (hlog.add hinv).sub_const 1
    convert hcomb using 1
    field_simp [h1t]; ring
  have hφ_cont : ContinuousOn φ (Set.Ici 0) := fun t ht ↦
    (hderiv t (by linarith [Set.mem_Ici.mp ht])).continuousAt.continuousWithinAt
  have hφ_diff : DifferentiableOn ℝ φ (interior (Set.Ici 0)) := fun t ht ↦ by
    have ht0 : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
    exact (hderiv t (by linarith)).differentiableAt.differentiableWithinAt
  have hφ_nonneg : ∀ t ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ deriv φ t := fun t ht ↦ by
    have ht0 : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
    rw [(hderiv t (by linarith)).deriv]
    exact div_nonneg ht0 (sq_nonneg _)
  have hφ_mono : MonotoneOn φ (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hφ_cont hφ_diff hφ_nonneg
  have hψ_deriv (t : ℝ) (ht : -1 < t) : HasDerivAt ψ ((1 - t) ^ 2 / (4 * (1 + t) ^ 2)) t := by
    have hlin := (hasDerivAt_id' t).div_const (4 : ℝ)
    convert hlin.sub (hderiv t ht) using 1
    field_simp [(by linarith : 1 + t ≠ 0)]; ring
  have hψ_cont : ContinuousOn ψ (Set.Ici 0) := fun t ht ↦
    (hψ_deriv t (by linarith [Set.mem_Ici.mp ht])).continuousAt.continuousWithinAt
  have hψ_diff : DifferentiableOn ℝ ψ (interior (Set.Ici 0)) := fun t ht ↦ by
    have ht0 : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
    exact (hψ_deriv t (by linarith)).differentiableAt.differentiableWithinAt
  have hψ_nonneg : ∀ t ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ deriv ψ t := fun t ht ↦ by
    have ht0 : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
    rw [(hψ_deriv t (by linarith)).deriv]
    positivity
  have hψ_mono : MonotoneOn ψ (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hψ_cont hψ_diff hψ_nonneg
  have horder {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b) :
      |φ b - φ a| ≤ (1 / 4 : ℝ) * |b - a| := by
    have h1 : φ a ≤ φ b := hφ_mono ha hb hab
    have h2 : ψ a ≤ ψ b := hψ_mono ha hb hab
    rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr hab)]
    dsimp only [ψ] at h2
    linarith
  rw [klScalarDiv_def, klScalarDiv_def]
  change |φ x - φ y| ≤ (1 / 4 : ℝ) * |x - y|
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm (φ x) (φ y), abs_sub_comm x y]
    exact horder hx hy hxy
  · exact horder hy hx hyx

/-- `L¹`-Lipschitz bound on `∫_{-π}^π klScalarDiv (f ω + 1) dω` with constant `1 / 4`
(and `(8π)⁻¹` after multiplying by `(2π)⁻¹`). -/
theorem abs_integral_klScalarDiv_sub_le {f₁ f₂ : ℝ → ℝ}
    (hf₁ : IntegrableOn f₁ (Set.Icc (-Real.pi) Real.pi) volume)
    (hf₁_nn : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ f₁ ω)
    (hf₁_kl : IntegrableOn (fun ω ↦ klScalarDiv (f₁ ω + 1)) (Set.Icc (-Real.pi) Real.pi) volume)
    (hf₂ : IntegrableOn f₂ (Set.Icc (-Real.pi) Real.pi) volume)
    (hf₂_nn : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ f₂ ω)
    (hf₂_kl : IntegrableOn (fun ω ↦ klScalarDiv (f₂ ω + 1)) (Set.Icc (-Real.pi) Real.pi) volume) :
    |(∫ ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv (f₁ ω + 1)) -
        (∫ ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv (f₂ ω + 1))| ≤
      (1 / 4 : ℝ) * ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω| := by
  rw [← integral_sub hf₁_kl hf₂_kl]
  have h1 : |∫ ω in Set.Icc (-Real.pi) Real.pi,
        (klScalarDiv (f₁ ω + 1) - klScalarDiv (f₂ ω + 1))| ≤
      ∫ ω in Set.Icc (-Real.pi) Real.pi, |klScalarDiv (f₁ ω + 1) - klScalarDiv (f₂ ω + 1)| := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun ω ↦ klScalarDiv (f₁ ω + 1) - klScalarDiv (f₂ ω + 1))
  have h2 := setIntegral_mono_on (hf₁_kl.sub hf₂_kl).abs
    ((hf₁.sub hf₂).abs.const_mul (1 / 4 : ℝ)) measurableSet_Icc fun ω hω ↦ by
      change |klScalarDiv (f₁ ω + 1) - klScalarDiv (f₂ ω + 1)| ≤ (1 / 4 : ℝ) * |f₁ ω - f₂ ω|
      rw [add_comm (f₁ ω) 1, add_comm (f₂ ω) 1]
      exact klScalarDiv_one_add_lipschitz (hf₁_nn ω hω) (hf₂_nn ω hω)
  rw [integral_const_mul] at h2
  exact h1.trans h2

end Papers.arxiv_2104_06355

end
