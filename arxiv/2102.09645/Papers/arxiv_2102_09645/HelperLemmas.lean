/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Dubois-Taine, Sharan Vaswani, Reza
   Babanezhad, Mark Schmidt, Simon Lacoste-Julien, "SVRG Meets AdaGrad: Painless Variance
   Reduction", arXiv:2102.09645 (v2), https://arxiv.org/abs/2102.09645. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09645.Defs
public import PaperLib.Analysis.Matrix.WeightedGeometricMean
public import TauCeti.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Matrix.FunctionalCalculus
public import TauCeti.Analysis.Matrix.Sqrt

/-!
# Helper Lemmas for AdaSVRG and Pure AdaGrad

Formalization of the analytical helper lemmas from Appendix J (`Proofs-Helper-lemmas.tex`),
Duchi–Hazan–Singer (2011) Lemma 8, Kovalev–Horváth–Richtárik (2020) SVRG variance reduction, and
generic finite-horizon AdaGrad trajectory bounds for *SVRG Meets AdaGrad: Painless Variance
Reduction* (`arXiv:2102.09645v2`).

## Main declarations

* `Papers.arxiv_2102_09645.lem_quad_ineq`, `lem_quad_ineq_le`: quadratic root bound
  (`lem:quad_ineq`).
* `Papers.arxiv_2102_09645.trace_transpose_mul_self_nonneg`, `duchi_lemma_8`,
  `posSemidef_sqrt_sub_sqrt_of_le`, `weightedNormSq_posSemidef_le_trace_mul`,
  `isHermitian_adaOuterProd`, `posSemidef_adaOuterProd`, `trace_adaOuterProd`, `trace_cfc_sqrt_le`:
  matrix trace, Loewner square-root monotonicity, and Duchi–Hazan–Singer (2011) Lemma 8.
* `Papers.arxiv_2102_09645.lem_telescoping_scalar`, `lem_telescoping_matrix`: telescoping
  weighted-norm bounds (`lem:telescoping`).
* `Papers.arxiv_2102_09645.lem_trace_ineq_scalar`, `lem_trace_ineq_matrix`: cumulative
  preconditioned gradient-norm bounds (`lem:trace-ineq`).
* `Papers.arxiv_2102_09645.svrgGrad_expected_norm_sq_le`: Kovalev et al. (2020) SVRG expected
  squared-norm variance bound.
* `Papers.arxiv_2102_09645.scalarAdaTrajectory_inner_sum_le`,
  `matrixAdaTrajectory_inner_sum_le`: generic `m`-step AdaGrad trajectory bounds.
-/

public section

noncomputable section

open MeasureTheory Matrix Set PaperLib
open scoped RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2102_09645

/-! ### Quadratic Inequality (`lem:quad_ineq`) -/

/-- **Lemma `lem:quad_ineq` (full form)** (`Proofs-Helper-lemmas.tex:158-164`): if `0 ≤ a`,
`0 ≤ b`, and `x ^ 2 ≤ a * (x + b)`, then
`x ≤ (√(a ^ 2 + 4 * a * b) + a) / 2 ≤ a + √(a * b)`. -/
theorem lem_quad_ineq {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : x ^ 2 ≤ a * (x + b)) :
    x ≤ (Real.sqrt (a ^ 2 + 4 * a * b) + a) / 2 ∧
      (Real.sqrt (a ^ 2 + 4 * a * b) + a) / 2 ≤ a + Real.sqrt (a * b) := by
  have hdisc : 0 ≤ a ^ 2 + 4 * a * b := by positivity
  set s : ℝ := Real.sqrt (a ^ 2 + 4 * a * b)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = a ^ 2 + 4 * a * b := Real.sq_sqrt hdisc
  have hsq : (2 * x - a) ^ 2 ≤ s ^ 2 := by
    calc (2 * x - a) ^ 2 = 4 * x ^ 2 - 4 * a * x + a ^ 2 := by ring
      _ ≤ 4 * (a * (x + b)) - 4 * a * x + a ^ 2 := by linarith
      _ = a ^ 2 + 4 * a * b := by ring
      _ = s ^ 2 := hs_sq.symm
  have hlin : 2 * x - a ≤ s := by
    rcases le_or_gt (2 * x - a) 0 with hle | hgt
    · exact hle.trans hs_nonneg
    · by_contra! hlt
      nlinarith
  have hupper : s ≤ a + 2 * Real.sqrt (a * b) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have hprod : 0 ≤ 4 * a * Real.sqrt (a * b) := by positivity
    calc a ^ 2 + 4 * a * b
        = a ^ 2 + 4 * (a * b) := by ring
      _ = a ^ 2 + 4 * (Real.sqrt (a * b)) ^ 2 := by rw [Real.sq_sqrt (mul_nonneg ha hb)]
      _ ≤ a ^ 2 + 4 * a * Real.sqrt (a * b) + 4 * (Real.sqrt (a * b)) ^ 2 := by linarith
      _ = (a + 2 * Real.sqrt (a * b)) ^ 2 := by ring
  exact ⟨by linarith, by linarith⟩

/-- **Lemma `lem:quad_ineq` (simplified bound)**: if `0 ≤ a`, `0 ≤ b`, and `x ^ 2 ≤ a * (x + b)`,
then `x ≤ a + √(a * b)`. -/
theorem lem_quad_ineq_le {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : x ^ 2 ≤ a * (x + b)) :
    x ≤ a + Real.sqrt (a * b) :=
  (lem_quad_ineq ha hb hx).1.trans (lem_quad_ineq ha hb hx).2

/-! ### Matrix Helpers, `adaOuterProd`, and Duchi–Hazan–Singer (2011) Lemma 8 -/

/-- Nonnegativity of `Tr(Mᵀ M)` for any square real matrix `M`. -/
theorem trace_transpose_mul_self_nonneg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ (Mᵀ * M).trace := by
  rw [Matrix.trace]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _

private lemma trace_nonneg_of_posSemidef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) : 0 ≤ M.trace := by
  have htr := hM.isHermitian.trace_pow_eq_sum_eigenvalues_pow 1
  simp only [pow_one] at htr
  rw [htr]
  exact Finset.sum_nonneg fun i _ ↦ hM.eigenvalues_nonneg i

private lemma cfc_sqrt_posDef {d : ℕ} {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.PosDef) :
    (CFC.sqrt X).PosDef := by
  rw [CFC.sqrt_eq_rpow]
  exact hX.rpow_posDef _

/-- **Duchi–Hazan–Singer (2011) Lemma 8** (`Proofs-Helper-lemmas.tex:95-98`): for real matrices
`X ≻ 0` and `X - Y ⪰ 0`,
`2 * Tr((X - Y)^{1/2}) + Tr(X^{-1/2} Y) ≤ 2 * Tr(X^{1/2})`. -/
theorem duchi_lemma_8 {d : ℕ} {X Y : Matrix (Fin d) (Fin d) ℝ} (hX : X.PosDef)
    (hXY : (X - Y).PosSemidef) :
    2 * (CFC.sqrt (X - Y)).trace + ((CFC.sqrt X)⁻¹ * Y).trace ≤ 2 * (CFC.sqrt X).trace := by
  set A : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt X
  set B : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt (X - Y)
  set S : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt A
  set M : Matrix (Fin d) (Fin d) ℝ := S - S⁻¹ * B
  have hA_pd : A.PosDef := cfc_sqrt_posDef hX
  have hS_pd : S.PosDef := cfc_sqrt_posDef hA_pd
  have hB_psd : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (X - Y))
  have hA_sq : A * A = X := CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg
  have hS_sq : S * S = A := CFC.sqrt_mul_sqrt_self A hA_pd.posSemidef.nonneg
  have hB_sq : B * B = X - Y := CFC.sqrt_mul_sqrt_self (X - Y) hXY.nonneg
  have hS_unit : IsUnit S.det := IsUnit.mk0 S.det hS_pd.det_pos.ne'
  have hA_unit : IsUnit A.det := IsUnit.mk0 A.det hA_pd.det_pos.ne'
  have hS_trans : Sᵀ = S := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS_pd.isHermitian.eq
  have hB_trans : Bᵀ = B := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hB_psd.isHermitian.eq
  have hSinv_trans : (S⁻¹)ᵀ = S⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hS_trans]
  have hS_mul_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_unit
  have hS_inv_mul : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_unit
  have hA_inv_mul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA_unit
  have hSinv_sq : S⁻¹ * S⁻¹ = A⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    calc A * (S⁻¹ * S⁻¹) = (S * S) * (S⁻¹ * S⁻¹) := by rw [hS_sq]
      _ = S * (S * S⁻¹) * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hS_mul_inv, Matrix.mul_one, hS_mul_inv]
  have hMt : Mᵀ = S - B * S⁻¹ := by
    simp only [M, Matrix.transpose_sub, Matrix.transpose_mul, hS_trans, hB_trans, hSinv_trans]
  have hMtM : Mᵀ * M = A - B - B + B * A⁻¹ * B := by
    rw [hMt, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    have h1 : S * (S⁻¹ * B) = B := by rw [← Matrix.mul_assoc, hS_mul_inv, Matrix.one_mul]
    have h2 : B * S⁻¹ * S = B := by rw [Matrix.mul_assoc, hS_inv_mul, Matrix.mul_one]
    have h3 : B * S⁻¹ * (S⁻¹ * B) = B * A⁻¹ * B := by
      calc B * S⁻¹ * (S⁻¹ * B) = B * (S⁻¹ * S⁻¹) * B := by simp only [Matrix.mul_assoc]
        _ = B * A⁻¹ * B := by rw [hSinv_sq]
    rw [hS_sq, h1, h2, h3]
    abel
  have hBAinvB : (B * A⁻¹ * B).trace = A.trace - (A⁻¹ * Y).trace := by
    rw [Matrix.trace_mul_cycle, hB_sq, Matrix.trace_mul_comm, Matrix.mul_sub, Matrix.trace_sub]
    have hAX : A⁻¹ * X = A := by
      rw [← hA_sq, ← Matrix.mul_assoc, hA_inv_mul, Matrix.one_mul]
    rw [hAX]
  have htr : (Mᵀ * M).trace = 2 * A.trace - 2 * B.trace - (A⁻¹ * Y).trace := by
    rw [hMtM, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, hBAinvB]
    ring
  have hnn : 0 ≤ (Mᵀ * M).trace := trace_transpose_mul_self_nonneg M
  linarith

/-- Loewner monotonicity of the matrix square root: if `0 ⪯ G₁ ⪯ G₂`, then
`CFC.sqrt G₂ - CFC.sqrt G₁ ⪰ 0`. -/
theorem posSemidef_sqrt_sub_sqrt_of_le {d : ℕ} {G₁ G₂ : Matrix (Fin d) (Fin d) ℝ}
    (hG₁ : G₁.PosSemidef) (hle : G₁ ≤ G₂) : (CFC.sqrt G₂ - CFC.sqrt G₁).PosSemidef := by
  have hq : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hrpow : G₁ ^ (1 / 2 : ℝ) ≤ G₂ ^ (1 / 2 : ℝ) :=
    hG₁.rpow_le_rpow_of_mem_Icc_zero_one hq hle
  rw [CFC.sqrt_eq_rpow, CFC.sqrt_eq_rpow, one_div]
  exact Matrix.LE.le.posSemidef (sub_nonneg.mpr (by simpa [one_div] using hrpow))

/-- Spectral upper bound `‖v‖_M^2 ≤ Tr(M) * ‖v‖^2` for any positive semidefinite matrix `M`. -/
theorem weightedNormSq_posSemidef_le_trace_mul {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (v : EuclideanSpace ℝ (Fin d)) :
    Optimization.weightedNormSq M v ≤ M.trace * ‖v‖ ^ 2 := by
  set b := hM.isHermitian.eigenvectorBasis
  let c : Fin d → ℝ := fun j ↦ ⟪b j, v⟫
  have hv_repr : ∑ j : Fin d, c j • b j = v := b.sum_repr' v
  have hquad : Optimization.weightedNormSq M v =
      ∑ j : Fin d, hM.isHermitian.eigenvalues j * c j ^ 2 := by
    rw [Optimization.weightedNormSq_def]
    conv_lhs => rw [← hv_repr]
    rw [hM.isHermitian.inner_toEuclideanLin_sum_smul_eigenvectorBasis]
    simp only [RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs, sq_abs]
  have hnorm_sq : ‖v‖ ^ 2 = ∑ j : Fin d, c j ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [← hv_repr]
    rw [b.orthonormal.inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [c, sq]
  have htr : M.trace = ∑ j : Fin d, hM.isHermitian.eigenvalues j := by
    have h1 := hM.isHermitian.trace_pow_eq_sum_eigenvalues_pow 1
    simpa only [pow_one, RCLike.ofReal_real_eq_id, id_eq] using h1
  rw [hquad, hnorm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have heig_le : hM.isHermitian.eigenvalues j ≤ M.trace := by
    rw [htr]
    exact Finset.single_le_sum (fun i _ ↦ hM.eigenvalues_nonneg i) (Finset.mem_univ j)
  exact mul_le_mul_of_nonneg_right heig_le (sq_nonneg _)

/-- Symmetry (Hermitianness) of `adaOuterProd full g`. -/
theorem isHermitian_adaOuterProd {d : ℕ} (full : Bool) (g : EuclideanSpace ℝ (Fin d)) :
    (adaOuterProd full g).IsHermitian := by
  cases full
  · rw [adaOuterProd_false]
    ext i j
    simp [Matrix.diagonal_apply]
    split_ifs <;> simp_all
  · rw [adaOuterProd_true]
    ext i j
    simp [Matrix.vecMulVec_apply, mul_comm]

/-- Positive semidefiniteness of `adaOuterProd full g`. -/
theorem posSemidef_adaOuterProd {d : ℕ} (full : Bool) (g : EuclideanSpace ℝ (Fin d)) :
    (adaOuterProd full g).PosSemidef := by
  cases full
  · rw [adaOuterProd_false]
    exact Matrix.PosSemidef.diagonal fun i ↦ sq_nonneg (g i)
  · rw [adaOuterProd_true, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by simpa [adaOuterProd_true] using isHermitian_adaOuterProd true g, fun x ↦ ?_⟩
    have hsum : star x ⬝ᵥ (Matrix.vecMulVec (fun i ↦ g i) (fun i ↦ g i) *ᵥ x) =
        (∑ i : Fin d, x i * g i) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum]
    exact sq_nonneg _

/-- Trace identity `Tr(adaOuterProd full g) = ‖g‖^2` for both full-matrix and diagonal modes. -/
@[simp]
theorem trace_adaOuterProd {d : ℕ} (full : Bool) (g : EuclideanSpace ℝ (Fin d)) :
    (adaOuterProd full g).trace = ‖g‖ ^ 2 := by
  have hnorm : ‖g‖ ^ 2 = ∑ i : Fin d, g i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [sq]
  rw [hnorm]
  cases full
  · simp [adaOuterProd_false, Matrix.trace_diagonal]
  · simp [adaOuterProd_true, Matrix.trace, Matrix.vecMulVec_apply, sq]

/-- Trace inequality `Tr(G^{1/2}) ≤ √(d * Tr(G))` for positive semidefinite `G` via
Cauchy–Schwarz on the eigenvalues of `G`. -/
theorem trace_cfc_sqrt_le {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosSemidef) :
    (CFC.sqrt G).trace ≤ Real.sqrt ((d : ℝ) * G.trace) := by
  have htr_sqrt : (CFC.sqrt G).trace = ∑ i : Fin d, Real.sqrt (hG.isHermitian.eigenvalues i) := by
    rw [CFC.sqrt_eq_rpow, CFC.rpow_eq_cfc_real hG.nonneg, hG.isHermitian.trace_cfc]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Real.sqrt_eq_rpow]
  have htr_G : G.trace = ∑ i : Fin d, hG.isHermitian.eigenvalues i := by
    have h1 := hG.isHermitian.trace_pow_eq_sum_eigenvalues_pow 1
    simpa only [pow_one, RCLike.ofReal_real_eq_id, id_eq] using h1
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ Real.sqrt (hG.isHermitian.eigenvalues i))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  have hsq : ∑ i : Fin d, Real.sqrt (hG.isHermitian.eigenvalues i) ^ 2 = G.trace := by
    rw [htr_G]
    exact Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hG.eigenvalues_nonneg i)
  rw [hsq] at hcs
  rw [htr_sqrt]
  exact Real.le_sqrt_of_sq_le hcs

/-! ### Telescoping Lemma (`lem:telescoping`) -/

/-- **Lemma `lem:telescoping` (scalar variant)** (`Proofs-Helper-lemmas.tex:4-10`): for `0 ≤ D`,
nonnegative monotone `a : ℕ → ℝ`, and `∀ t < m, ‖x t - wStar‖ ≤ D`,
`∑ t ∈ range m, (a (t + 1) - a t) * ‖x t - wStar‖^2 ≤ D^2 * a m`. -/
theorem lem_telescoping_scalar {d m : ℕ} {D : ℝ} (hD : 0 ≤ D)
    {a : ℕ → ℝ} (ha0 : 0 ≤ a 0) (ha_mono : ∀ t < m, a t ≤ a (t + 1))
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {wStar : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ t < m, ‖x t - wStar‖ ≤ D) :
    ∑ t ∈ Finset.range m, (a (t + 1) - a t) * ‖x t - wStar‖ ^ 2 ≤ D ^ 2 * a m := by
  have hterm : ∀ t ∈ Finset.range m,
      (a (t + 1) - a t) * ‖x t - wStar‖ ^ 2 ≤ (a (t + 1) - a t) * D ^ 2 := by
    intro t ht
    have htm : t < m := Finset.mem_range.mp ht
    have hdiff : 0 ≤ a (t + 1) - a t := sub_nonneg.mpr (ha_mono t htm)
    have hsq : ‖x t - wStar‖ ^ 2 ≤ D ^ 2 := by
      refine sq_le_sq.mpr ?_
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hD]
      exact hx t htm
    exact mul_le_mul_of_nonneg_left hsq hdiff
  calc ∑ t ∈ Finset.range m, (a (t + 1) - a t) * ‖x t - wStar‖ ^ 2
      ≤ ∑ t ∈ Finset.range m, (a (t + 1) - a t) * D ^ 2 := Finset.sum_le_sum hterm
    _ = (∑ t ∈ Finset.range m, (a (t + 1) - a t)) * D ^ 2 := (Finset.sum_mul ..).symm
    _ = (a m - a 0) * D ^ 2 := by rw [Finset.sum_range_sub a m]
    _ ≤ D ^ 2 * a m := by nlinarith [sq_nonneg D]

private lemma lem_telescoping_matrix_sub_trace {d m : ℕ} {D : ℝ} (hD : 0 ≤ D)
    {A : ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hA_mono : ∀ t < m, (A (t + 1) - A t).PosSemidef)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {wStar : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ t < m, ‖x t - wStar‖ ≤ D) :
    ∑ t ∈ Finset.range m, Optimization.weightedNormSq (A (t + 1) - A t) (x t - wStar) ≤
      D ^ 2 * ((A m).trace - (A 0).trace) := by
  have hterm : ∀ t ∈ Finset.range m,
      Optimization.weightedNormSq (A (t + 1) - A t) (x t - wStar) ≤
        ((A (t + 1)).trace - (A t).trace) * D ^ 2 := by
    intro t ht
    have htm : t < m := Finset.mem_range.mp ht
    have hpsd := hA_mono t htm
    have hle := weightedNormSq_posSemidef_le_trace_mul hpsd (x t - wStar)
    have htr_nn : 0 ≤ (A (t + 1) - A t).trace := trace_nonneg_of_posSemidef hpsd
    have hsq : ‖x t - wStar‖ ^ 2 ≤ D ^ 2 := by
      refine sq_le_sq.mpr ?_
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hD]
      exact hx t htm
    calc Optimization.weightedNormSq (A (t + 1) - A t) (x t - wStar)
        ≤ (A (t + 1) - A t).trace * ‖x t - wStar‖ ^ 2 := hle
      _ ≤ (A (t + 1) - A t).trace * D ^ 2 := mul_le_mul_of_nonneg_left hsq htr_nn
      _ = ((A (t + 1)).trace - (A t).trace) * D ^ 2 := by rw [Matrix.trace_sub]
  calc ∑ t ∈ Finset.range m, Optimization.weightedNormSq (A (t + 1) - A t) (x t - wStar)
      ≤ ∑ t ∈ Finset.range m, ((A (t + 1)).trace - (A t).trace) * D ^ 2 :=
        Finset.sum_le_sum hterm
    _ = (∑ t ∈ Finset.range m, ((A (t + 1)).trace - (A t).trace)) * D ^ 2 :=
        (Finset.sum_mul ..).symm
    _ = ((A m).trace - (A 0).trace) * D ^ 2 := by
        rw [Finset.sum_range_sub (fun t ↦ (A t).trace) m]
    _ = D ^ 2 * ((A m).trace - (A 0).trace) := mul_comm _ _

/-- **Lemma `lem:telescoping` (matrix/diagonal variant)** (`Proofs-Helper-lemmas.tex:4-10`): for
`0 ≤ D`, `A 0 ⪰ 0`, `∀ t < m, A (t + 1) - A t ⪰ 0`, and `∀ t < m, ‖x t - wStar‖ ≤ D`,
`∑ t ∈ range m, ‖x t - wStar‖_{A (t + 1) - A t}^2 ≤ D^2 * Tr(A m)`. -/
theorem lem_telescoping_matrix {d m : ℕ} {D : ℝ} (hD : 0 ≤ D)
    {A : ℕ → Matrix (Fin d) (Fin d) ℝ} (hA0 : (A 0).PosSemidef)
    (hA_mono : ∀ t < m, (A (t + 1) - A t).PosSemidef)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {wStar : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ t < m, ‖x t - wStar‖ ≤ D) :
    ∑ t ∈ Finset.range m, Optimization.weightedNormSq (A (t + 1) - A t) (x t - wStar) ≤
      D ^ 2 * (A m).trace := by
  have h1 := lem_telescoping_matrix_sub_trace hD hA_mono hx
  have htr0 : 0 ≤ (A 0).trace := trace_nonneg_of_posSemidef hA0
  nlinarith [sq_nonneg D]

/-! ### Trace Inequality Lemma (`lem:trace-ineq`) -/

/-- **Lemma `lem:trace-ineq` (scalar variant)** (`Proofs-Helper-lemmas.tex:39-52`): if `G 0 = 0`
and `G (t + 1) = G t + ‖gVec t‖^2` for `t < m`, then
`∑ t ∈ range m, (√(G (t + 1)))⁻¹ * ‖gVec t‖^2 ≤ 2 * √(G m)` and
`√(G m) = √(∑ t ∈ range m, ‖gVec t‖^2)`. -/
theorem lem_trace_ineq_scalar {d m : ℕ} (gVec : ℕ → EuclideanSpace ℝ (Fin d)) (G : ℕ → ℝ)
    (hG0 : G 0 = 0) (hGstep : ∀ t < m, G (t + 1) = G t + ‖gVec t‖ ^ 2) :
    ∑ t ∈ Finset.range m, (Real.sqrt (G (t + 1)))⁻¹ * ‖gVec t‖ ^ 2 ≤ 2 * Real.sqrt (G m) ∧
      Real.sqrt (G m) = Real.sqrt (∑ t ∈ Finset.range m, ‖gVec t‖ ^ 2) := by
  have hG_eq : ∀ k ≤ m, G k = ∑ t ∈ Finset.range k, ‖gVec t‖ ^ 2 := by
    intro k hk
    induction k with
    | zero => simp [hG0]
    | succ k ih =>
      have hkm : k < m := hk
      rw [hGstep k hkm, ih hkm.le, Finset.sum_range_succ]
  have hG_nn : ∀ k ≤ m, 0 ≤ G k := fun k hk ↦ by
    rw [hG_eq k hk]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum : ∀ k ≤ m,
      ∑ t ∈ Finset.range k, (Real.sqrt (G (t + 1)))⁻¹ * ‖gVec t‖ ^ 2 ≤ 2 * Real.sqrt (G k) := by
    intro k hk
    induction k with
    | zero => simp [hG0]
    | succ k ih =>
      have hkm : k < m := hk
      rw [Finset.sum_range_succ]
      have hih := ih hkm.le
      have hGk_nn : 0 ≤ G k := hG_nn k hkm.le
      have hGk1_nn : 0 ≤ G (k + 1) := hG_nn (k + 1) hk
      have hstep_k : G (k + 1) = G k + ‖gVec k‖ ^ 2 := hGstep k hkm
      by_cases hb0 : Real.sqrt (G (k + 1)) = 0
      · have hGk1_0 : G (k + 1) = 0 := by
          have hsq := Real.sq_sqrt hGk1_nn
          rw [hb0, sq, mul_zero] at hsq
          exact hsq.symm
        have hgn0 : ‖gVec k‖ ^ 2 = 0 := by linarith [sq_nonneg ‖gVec k‖]
        rw [hb0, hgn0, mul_zero, add_zero]
        have hGk0 : G k = 0 := by linarith
        simpa [hGk0, hb0] using hih
      · have hb_pos : 0 < Real.sqrt (G (k + 1)) :=
          lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hb0)
        set a : ℝ := Real.sqrt (G k)
        set b : ℝ := Real.sqrt (G (k + 1))
        have ha_sq : a ^ 2 = G k := Real.sq_sqrt hGk_nn
        have hb_sq : b ^ 2 = G (k + 1) := Real.sq_sqrt hGk1_nn
        have hgn : ‖gVec k‖ ^ 2 = b ^ 2 - a ^ 2 := by linarith
        have hid : 2 * b - (2 * a + b⁻¹ * (b ^ 2 - a ^ 2)) = b⁻¹ * (b - a) ^ 2 := by
          field_simp [hb_pos.ne']
          ring
        have hnn : 0 ≤ b⁻¹ * (b - a) ^ 2 := by positivity
        rw [hgn]
        change _ + b⁻¹ * (b ^ 2 - a ^ 2) ≤ 2 * b
        linarith
  exact ⟨hsum m le_rfl, congrArg Real.sqrt (hG_eq m le_rfl)⟩

private lemma trace_mul_vecMulVec {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) :
    (M * Matrix.vecMulVec (fun i ↦ g i) (fun i ↦ g i)).trace = ⟪g, M.toEuclideanLin g⟫ := by
  rw [Matrix.trace, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  simp only [Matrix.vecMulVec_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact (mul_assoc _ _ _).symm

private lemma trace_diagonal_mul_diagonal {d : ℕ} (mDiag : Fin d → ℝ)
    (g : EuclideanSpace ℝ (Fin d)) :
    (Matrix.diagonal mDiag * Matrix.diagonal (fun i ↦ g i ^ 2)).trace =
      ⟪g, (Matrix.diagonal mDiag).toEuclideanLin g⟫ := by
  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, RCLike.inner_apply, conj_trivial]
  ring

private lemma inv_cfc_sqrt_diagonal_of_pos {d : ℕ} (diagG : Fin d → ℝ)
    (hdiag : ∀ i, 0 < diagG i) :
    (CFC.sqrt (Matrix.diagonal diagG))⁻¹ =
      Matrix.diagonal (fun i ↦ (Real.sqrt (diagG i))⁻¹) := by
  have hsqrt_diag : CFC.sqrt (Matrix.diagonal diagG) =
      Matrix.diagonal (fun i ↦ Real.sqrt (diagG i)) := by
    rw [CFC.sqrt_eq_rpow]
    have h := Matrix.rpow_diagonal_ofReal (𝕜 := ℝ) (fun i ↦ (hdiag i).le) (1 / 2 : ℝ)
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h
    rw [h]
    congr 1
    ext i
    rw [← Real.sqrt_eq_rpow]
  rw [hsqrt_diag]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hij
  · exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hdiag i)).ne'
  · rfl

/-- **Lemma `lem:trace-ineq` (full-matrix and diagonal variants)**
(`Proofs-Helper-lemmas.tex:39-52`): for `0 < δ`, `G 0 = δ • 1`, and
`G (t + 1) = G t + adaOuterProd full (gVec t)` for `t < m`,
`∑ t ∈ range m, ⟪gVec t, (CFC.sqrt (G (t + 1)))⁻¹ gVec t⟫ ≤ 2 * Tr((G m)^{1/2})` and
`Tr((G m)^{1/2}) ≤ √(d * ∑ t ∈ range m, ‖gVec t‖^2 + d^2 * δ)`. -/
theorem lem_trace_ineq_matrix {d m : ℕ} (full : Bool) {δ : ℝ} (hδ : 0 < δ)
    (gVec : ℕ → EuclideanSpace ℝ (Fin d)) (G : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hG0 : G 0 = δ • 1) (hGstep : ∀ t < m, G (t + 1) = G t + adaOuterProd full (gVec t)) :
    ∑ t ∈ Finset.range m, ⟪gVec t, (CFC.sqrt (G (t + 1)))⁻¹.toEuclideanLin (gVec t)⟫ ≤
        2 * (CFC.sqrt (G m)).trace ∧
      (CFC.sqrt (G m)).trace ≤
        Real.sqrt ((d : ℝ) * ∑ t ∈ Finset.range m, ‖gVec t‖ ^ 2 + (d : ℝ) ^ 2 * δ) := by
  have hG_pd : ∀ k ≤ m, (G k).PosDef := by
    intro k hk
    induction k with
    | zero =>
      rw [hG0]
      exact (Matrix.PosDef.one).smul hδ
    | succ k ih =>
      have hkm : k < m := hk
      rw [hGstep k hkm, add_comm]
      exact Matrix.PosDef.posSemidef_add (posSemidef_adaOuterProd full (gVec k)) (ih hkm.le)
  have hG_eq : ∀ k ≤ m, G k = δ • 1 + ∑ t ∈ Finset.range k, adaOuterProd full (gVec t) := by
    intro k hk
    induction k with
    | zero => simp [hG0]
    | succ k ih =>
      have hkm : k < m := hk
      rw [hGstep k hkm, ih hkm.le, Finset.sum_range_succ, add_assoc]
  have hG_diag : full = false →
      ∀ k ≤ m, ∃ diagG : Fin d → ℝ, (∀ i, 0 < diagG i) ∧ G k = Matrix.diagonal diagG := by
    intro hfalse k hk
    induction k with
    | zero =>
      refine ⟨fun _ ↦ δ, fun _ ↦ hδ, ?_⟩
      rw [hG0]
      ext i j
      simp [Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply]
    | succ k ih =>
      have hkm : k < m := hk
      obtain ⟨diagG, hpos, hEq⟩ := ih hkm.le
      refine ⟨fun i ↦ diagG i + gVec k i ^ 2, fun i ↦ by positivity [hpos i], ?_⟩
      rw [hGstep k hkm, hEq, hfalse, adaOuterProd_false, Matrix.diagonal_add]
  have hinner_eq : ∀ t < m,
      ⟪gVec t, (CFC.sqrt (G (t + 1)))⁻¹.toEuclideanLin (gVec t)⟫ =
        ((CFC.sqrt (G (t + 1)))⁻¹ * adaOuterProd full (gVec t)).trace := by
    intro t htm
    cases hfull : full
    · obtain ⟨diagG, hpos, hEq⟩ := hG_diag hfull (t + 1) htm
      rw [hEq, inv_cfc_sqrt_diagonal_of_pos diagG hpos, adaOuterProd_false,
        trace_diagonal_mul_diagonal]
    · rw [adaOuterProd_true, trace_mul_vecMulVec]
  have hsum : ∀ k ≤ m,
      ∑ t ∈ Finset.range k, ⟪gVec t, (CFC.sqrt (G (t + 1)))⁻¹.toEuclideanLin (gVec t)⟫ ≤
        2 * (CFC.sqrt (G k)).trace := by
    intro k hk
    induction k with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      have hnn := trace_nonneg_of_posSemidef
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (G 0)))
      linarith
    | succ k ih =>
      have hkm : k < m := hk
      rw [Finset.sum_range_succ, hinner_eq k hkm]
      have hih := ih hkm.le
      have hX : (G (k + 1)).PosDef := hG_pd (k + 1) hk
      have hXY_eq : G (k + 1) - adaOuterProd full (gVec k) = G k := by
        rw [hGstep k hkm, add_sub_cancel_right]
      have hXY : (G (k + 1) - adaOuterProd full (gVec k)).PosSemidef := by
        rw [hXY_eq]
        exact (hG_pd k hkm.le).posSemidef
      have hd8 := duchi_lemma_8 hX hXY
      rw [hXY_eq] at hd8
      linarith
  have htr_m : (G m).trace = (d : ℝ) * δ + ∑ t ∈ Finset.range m, ‖gVec t‖ ^ 2 := by
    rw [hG_eq m le_rfl, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul, mul_comm δ (d : ℝ), Matrix.trace_sum]
    congr 1
    exact Finset.sum_congr rfl fun t _ ↦ trace_adaOuterProd full (gVec t)
  have hsqrt_le : (CFC.sqrt (G m)).trace ≤
      Real.sqrt ((d : ℝ) * ∑ t ∈ Finset.range m, ‖gVec t‖ ^ 2 + (d : ℝ) ^ 2 * δ) := by
    have h1 := trace_cfc_sqrt_le (hG_pd m le_rfl).posSemidef
    rw [htr_m] at h1
    refine h1.trans_eq (congrArg Real.sqrt ?_)
    ring
  exact ⟨hsum m le_rfl, hsqrt_le⟩

/-! ### Kovalev et al. (2020) SVRG Variance Bound (`Proofs-AdaSVRG.tex:94-97`) -/

/-- **Kovalev et al. (2020) SVRG variance bound** (`Proofs-AdaSVRG.tex:94-97`): when each
component `f i` is convex and `Lmax`-smooth and `wStar` is an unconstrained global minimizer of
`F = finiteSumObj f`,
`n⁻¹ ∑ i, ‖svrgGrad g w x i‖^2 ≤ 4 * Lmax * (F w - F wStar) + 4 * Lmax * (F x - F wStar)`. -/
theorem svrgGrad_expected_norm_sq_le {d n : ℕ} (hn : 0 < n) {Lmax : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lmax (f i) (g i))
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (TauCeti.finiteSumObj f) univ wStar)
    (w x : EuclideanSpace ℝ (Fin d)) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖svrgGrad g w x i‖ ^ 2 ≤
      4 * Lmax * (TauCeti.finiteSumObj f w - TauCeti.finiteSumObj f wStar) +
        4 * Lmax * (TauCeti.finiteSumObj f x - TauCeti.finiteSumObj f wStar) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hF_smooth :
      TauCeti.HasLipschitzGrad Lmax (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g) :=
    TauCeti.hasLipschitzGrad_finiteSumObj hn hsmooth
  have hgrad_wStar : TauCeti.finiteSumGrad g wStar = 0 :=
    hF_smooth.grad_eq_zero_of_isMin hmin
  have hsum_wStar : ∑ i : Fin n, g i wStar = 0 := by
    rw [TauCeti.finiteSumGrad_def] at hgrad_wStar
    exact (smul_eq_zero.mp hgrad_wStar).resolve_left (inv_ne_zero hn_ne)
  have hpoint : ∀ u : EuclideanSpace ℝ (Fin d),
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i u - g i wStar‖ ^ 2 ≤
        2 * Lmax * (TauCeti.finiteSumObj f u - TauCeti.finiteSumObj f wStar) := by
    intro u
    have hcomp : ∀ i : Fin n,
        ‖g i u - g i wStar‖ ^ 2 ≤
          2 * Lmax * (f i u - f i wStar - ⟪g i wStar, u - wStar⟫) := fun i ↦ by
      let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ f i z - f i wStar - ⟪g i wStar, z - wStar⟫
      let dφ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z ↦ g i z - g i wStar
      have hφ_smooth : TauCeti.HasLipschitzGrad Lmax φ dφ := by
        refine ⟨(hsmooth i).nonneg, fun z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
        · have hlin :
              HasFDerivAt (fun s : EuclideanSpace ℝ (Fin d) ↦ ⟪g i wStar, s - wStar⟫)
                (innerSL ℝ (g i wStar)) z := by
            simpa [Function.comp_def] using
              (innerSL ℝ (g i wStar)).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const wStar)
          refine ((((hsmooth i).hasFDerivAt z).sub_const (f i wStar)).sub hlin).congr_fderiv ?_
          ext y; simp [dφ]
        · dsimp only [dφ]; rw [sub_sub_sub_cancel_right]; exact (hsmooth i).lipschitz z₁ z₂
      have hφ_min : IsMinOn φ univ wStar := fun z _ ↦ by
        change φ wStar ≤ φ z
        have htan := (hconv i).add_inner_le_of_hasFDerivAt ((hsmooth i).hasFDerivAt wStar) z
        dsimp only [φ]; rw [sub_self, sub_self, inner_zero_right, sub_zero]; linarith
      simpa [φ, dφ] using hφ_smooth.norm_grad_sq_le_two_mul_sub_of_isMin hφ_min u
    have hsum_inner : ∑ i : Fin n, ⟪g i wStar, u - wStar⟫ = 0 := by
      rw [← sum_inner, hsum_wStar, inner_zero_left]
    have hsum_le : ∑ i : Fin n, ‖g i u - g i wStar‖ ^ 2 ≤
        2 * Lmax * ∑ i : Fin n, (f i u - f i wStar) := by
      have h1 := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcomp i).trans_eq
        (Finset.mul_sum ..).symm
      rwa [Finset.sum_sub_distrib, hsum_inner, sub_zero] at h1
    refine (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 hn_pos.le)).trans_eq ?_
    rw [Finset.sum_sub_distrib, TauCeti.finiteSumObj_def, TauCeti.finiteSumObj_def]; ring
  let v : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ g i w - g i wStar
  let vbar : EuclideanSpace ℝ (Fin d) := TauCeti.finiteSumGrad g w
  have hvbar : ∑ i : Fin n, v i = (n : ℝ) • vbar := by
    have hsub : ∑ i : Fin n, v i = ∑ i : Fin n, g i w := by
      simp [v, Finset.sum_sub_distrib, hsum_wStar]
    rw [hsub]; dsimp only [vbar]
    rw [TauCeti.finiteSumGrad_def, smul_smul, mul_inv_cancel₀ hn_ne, one_smul]
  have hvar : ∑ i : Fin n, ‖v i - vbar‖ ^ 2 ≤ ∑ i : Fin n, ‖v i‖ ^ 2 := by
    have hexp : ∑ i : Fin n, ‖v i - vbar‖ ^ 2 =
        (∑ i : Fin n, ‖v i‖ ^ 2) - 2 * ⟪∑ i : Fin n, v i, vbar⟫ + (n : ℝ) * ‖vbar‖ ^ 2 := by
      simp_rw [norm_sub_sq_real]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← sum_inner]
    rw [hexp, hvbar, real_inner_smul_left, real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖vbar‖]
  have hsplit : ∀ i : Fin n, ‖svrgGrad g w x i‖ ^ 2 ≤
      2 * ‖g i x - g i wStar‖ ^ 2 + 2 * ‖v i - vbar‖ ^ 2 := fun i ↦ by
    have heq : svrgGrad g w x i = (g i x - g i wStar) - (v i - vbar) := by
      rw [svrgGrad_eq]; dsimp only [v, vbar]; abel
    rw [heq]
    have hnn : 0 ≤ ‖(g i x - g i wStar) + (v i - vbar)‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real]; rw [norm_add_sq_real] at hnn; linarith
  have htot : ∑ i : Fin n, ‖svrgGrad g w x i‖ ^ 2 ≤
      2 * ∑ i : Fin n, ‖g i x - g i wStar‖ ^ 2 + 2 * ∑ i : Fin n, ‖v i‖ ^ 2 := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hsplit i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    linarith
  have hmul := mul_le_mul_of_nonneg_left htot (inv_nonneg.2 hn_pos.le)
  have h1 : (n : ℝ)⁻¹ * (2 * ∑ i : Fin n, ‖g i x - g i wStar‖ ^ 2 + 2 * ∑ i : Fin n, ‖v i‖ ^ 2) =
      2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x - g i wStar‖ ^ 2) +
        2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i w - g i wStar‖ ^ 2) := by dsimp only [v]; ring
  rw [h1] at hmul
  linarith [hpoint x, hpoint w]

/-! ### Generic `m`-Step AdaGrad Trajectory Bounds -/

/-- **Generic `m`-step scalar AdaGrad trajectory bound**: for a closed convex set `X` of diameter
`D`, `wStar ∈ X`, step size `η > 0`, and any sequence following `scalarAdaStep` from `X × {0}`,
all iterates remain in `X`, the final accumulator equals `∑ t < m, ‖gVec t‖^2`, and
`∑ t < m, ⟪gVec t, x_t - wStar⟫ ≤ (1 / 2) * (D^2 / η + 2 * η) * √(∑ t < m, ‖gVec t‖^2)`. -/
theorem scalarAdaTrajectory_inner_sum_le {d m : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hXcl : IsClosed X) (hXconv : Convex ℝ X) {D : ℝ}
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ X) {η : ℝ} (hη : 0 < η)
    (gVec : ℕ → EuclideanSpace ℝ (Fin d))
    (xSeq : ℕ → EuclideanSpace ℝ (Fin d) × ℝ)
    (hx0 : (xSeq 0).1 ∈ X) (hG0 : (xSeq 0).2 = 0)
    (hstep : ∀ t < m, xSeq (t + 1) = scalarAdaStep X η (xSeq t) (gVec t)) :
    (∀ t ≤ m, (xSeq t).1 ∈ X) ∧ 0 ≤ (xSeq m).2 ∧
      (xSeq m).2 = ∑ t ∈ Finset.range m, ‖gVec t‖ ^ 2 ∧
      ∑ t ∈ Finset.range m, ⟪gVec t, (xSeq t).1 - wStar⟫ ≤
        (1 / 2 : ℝ) * (D ^ 2 / η + 2 * η) *
          Real.sqrt (∑ t ∈ Finset.range m, ‖gVec t‖ ^ 2) := by
  have hXne : X.Nonempty := ⟨wStar, hwStar⟩
  have hD : 0 ≤ D := (norm_nonneg (wStar - wStar)).trans (hdiam wStar hwStar wStar hwStar)
  have hmem : ∀ t ≤ m, (xSeq t).1 ∈ X := by
    intro t ht
    induction t with
    | zero => exact hx0
    | succ t _ =>
      have htm : t < m := ht
      rw [hstep t htm, scalarAdaStep_def]
      exact Optimization.convexProj_mem hXne hXcl hXconv _
  have hGstep : ∀ t < m, (xSeq (t + 1)).2 = (xSeq t).2 + ‖gVec t‖ ^ 2 := by
    intro t ht
    rw [hstep t ht, scalarAdaStep_def]
  have hG_eq : ∀ t ≤ m, (xSeq t).2 = ∑ s ∈ Finset.range t, ‖gVec s‖ ^ 2 := by
    intro t ht
    induction t with
    | zero => simp [hG0]
    | succ t ih =>
      have htm : t < m := ht
      rw [hGstep t htm, ih htm.le, Finset.sum_range_succ]
  have hGm_nn : 0 ≤ (xSeq m).2 := by
    rw [hG_eq m le_rfl]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let x : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦ (xSeq t).1
  let G : ℕ → ℝ := fun t ↦ (xSeq t).2
  let a : ℕ → ℝ := fun t ↦ Real.sqrt (G t)
  have ha0 : 0 ≤ a 0 := Real.sqrt_nonneg _
  have ha0_eq : a 0 = 0 := by simp [a, G, hG0]
  have ha_mono : ∀ t < m, a t ≤ a (t + 1) := by
    intro t ht
    refine Real.sqrt_le_sqrt ?_
    rw [show G (t + 1) = G t + ‖gVec t‖ ^ 2 from hGstep t ht]
    linarith [sq_nonneg ‖gVec t‖]
  have hx_bdd : ∀ t < m, ‖x t - wStar‖ ≤ D :=
    fun t ht ↦ hdiam (x t) (hmem t ht.le) wStar hwStar
  have hstep_ineq : ∀ t < m,
      ⟪gVec t, x t - wStar⟫ ≤
        (a (t + 1) * ‖x t - wStar‖ ^ 2 - a (t + 1) * ‖x (t + 1) - wStar‖ ^ 2) / (2 * η) +
          (η / 2) * ((a (t + 1))⁻¹ * ‖gVec t‖ ^ 2) := by
    intro t ht
    have haNext_nn : 0 ≤ a (t + 1) := Real.sqrt_nonneg _
    have hGt_nn : 0 ≤ G t := by
      dsimp only [G]
      rw [hG_eq t ht.le]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hGt1_nn : 0 ≤ G (t + 1) := by
      dsimp only [G]
      rw [hG_eq (t + 1) ht]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    by_cases ha_zero : a (t + 1) = 0
    · have hGt1_0 : G (t + 1) = 0 := by
        have hsq := Real.sq_sqrt hGt1_nn
        rw [show Real.sqrt (G (t + 1)) = a (t + 1) from rfl, ha_zero, sq, mul_zero] at hsq
        exact hsq.symm
      have hGt1_eq : G (t + 1) = G t + ‖gVec t‖ ^ 2 := hGstep t ht
      have hgn0 : ‖gVec t‖ ^ 2 = 0 := by linarith [sq_nonneg ‖gVec t‖]
      have hg0 : gVec t = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hgn0)
      simp [ha_zero, hg0]
    · have ha_pos : 0 < a (t + 1) := lt_of_le_of_ne haNext_nn (Ne.symm ha_zero)
      have hx_next : x (t + 1) =
          Optimization.convexProj X (x t - (η / a (t + 1)) • gVec t) := by
        dsimp only [x, a, G]
        rw [hstep t ht, scalarAdaStep_def]
      have hproj := Optimization.norm_convexProj_sub_sq_add_norm_sq_le hXne hXcl hXconv
        (x t - (η / a (t + 1)) • gVec t) hwStar
      rw [← hx_next] at hproj
      have hnonexp : ‖x (t + 1) - wStar‖ ^ 2 ≤
          ‖(x t - wStar) - (η / a (t + 1)) • gVec t‖ ^ 2 := by
        have hsub : x t - (η / a (t + 1)) • gVec t - wStar =
            (x t - wStar) - (η / a (t + 1)) • gVec t := by abel
        rw [← hsub]
        linarith [sq_nonneg ‖x (t + 1) - (x t - (η / a (t + 1)) • gVec t)‖]
      conv_rhs at hnonexp =>
        rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (div_nonneg hη.le ha_pos.le),
          mul_pow, real_inner_smul_right, real_inner_comm]
      have hmul := mul_le_mul_of_nonneg_left hnonexp (by positivity : 0 ≤ a (t + 1) / (2 * η))
      have hc1 : a (t + 1) / (2 * η) * (2 * (η / a (t + 1)) * ⟪gVec t, x t - wStar⟫) =
          ⟪gVec t, x t - wStar⟫ := by
        field_simp [ha_pos.ne', hη.ne']
      have hc2 : a (t + 1) / (2 * η) * ((η / a (t + 1)) ^ 2 * ‖gVec t‖ ^ 2) =
          η / 2 * ((a (t + 1))⁻¹ * ‖gVec t‖ ^ 2) := by
        field_simp [ha_pos.ne', hη.ne']
      have hc3 : a (t + 1) / (2 * η) * (‖x t - wStar‖ ^ 2 - ‖x (t + 1) - wStar‖ ^ 2) =
          (a (t + 1) * ‖x t - wStar‖ ^ 2 - a (t + 1) * ‖x (t + 1) - wStar‖ ^ 2) / (2 * η) := by
        ring
      nlinarith
  have hsum_le : ∑ t ∈ Finset.range m, ⟪gVec t, x t - wStar⟫ ≤
      (∑ t ∈ Finset.range m,
          (a (t + 1) * ‖x t - wStar‖ ^ 2 - a (t + 1) * ‖x (t + 1) - wStar‖ ^ 2)) / (2 * η) +
        (η / 2) * ∑ t ∈ Finset.range m, (a (t + 1))⁻¹ * ‖gVec t‖ ^ 2 := by
    refine (Finset.sum_le_sum fun t ht ↦ hstep_ineq t (Finset.mem_range.mp ht)).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  have htel_bdd : ∑ t ∈ Finset.range m,
      (a (t + 1) * ‖x t - wStar‖ ^ 2 - a (t + 1) * ‖x (t + 1) - wStar‖ ^ 2) ≤ D ^ 2 * a m := by
    have hpt : ∀ t : ℕ,
        a (t + 1) * ‖x t - wStar‖ ^ 2 - a (t + 1) * ‖x (t + 1) - wStar‖ ^ 2 =
          (a (t + 1) - a t) * ‖x t - wStar‖ ^ 2 +
            (a t * ‖x t - wStar‖ ^ 2 - a (t + 1) * ‖x (t + 1) - wStar‖ ^ 2) := fun t ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib]
    rw [Finset.sum_range_sub' (fun t ↦ a t * ‖x t - wStar‖ ^ 2) m, ha0_eq, zero_mul, zero_sub]
    have h1 := lem_telescoping_scalar hD ha0 ha_mono hx_bdd
    have h2 : 0 ≤ a m * ‖x m - wStar‖ ^ 2 := mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
    linarith
  obtain ⟨htr_ineq, htr_eq⟩ := lem_trace_ineq_scalar gVec G hG0 hGstep
  have hfinal : ∑ t ∈ Finset.range m, ⟪gVec t, x t - wStar⟫ ≤
      (1 / 2 : ℝ) * (D ^ 2 / η + 2 * η) * Real.sqrt (∑ t ∈ Finset.range m, ‖gVec t‖ ^ 2) := by
    have halg : (D ^ 2 * a m) / (2 * η) + (η / 2) * (2 * a m) =
        (1 / 2 : ℝ) * (D ^ 2 / η + 2 * η) * a m := by field_simp [hη.ne']
    rw [← htr_eq]; change _ ≤ (1 / 2 : ℝ) * (D ^ 2 / η + 2 * η) * a m
    linarith [div_le_div_of_nonneg_right htel_bdd (by positivity : 0 ≤ 2 * η),
      mul_le_mul_of_nonneg_left htr_ineq (by positivity : 0 ≤ η / 2)]
  exact ⟨hmem, hGm_nn, hG_eq m le_rfl, hfinal⟩

/-- **Generic `m`-step matrix/diagonal AdaGrad trajectory bound**: for a closed convex set `X` of
diameter `D`, `wStar ∈ X`, `η > 0`, `δ > 0`, and any sequence following `matrixAdaStep` from
`X × {δ • 1}`, all iterates remain in `X`, `(xSeq m).2` is positive definite with trace
`∑ t < m, ‖gVec t‖^2 + d * δ`, and
`∑ t < m, ⟪gVec t, x_t - wStar⟫ ≤`
`(1 / 2) * (D^2 / η + 2 * η) * √d * √(∑ t < m, ‖gVec t‖^2 + d * δ)`. -/
theorem matrixAdaTrajectory_inner_sum_le {d m : ℕ} (full : Bool)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {D : ℝ} (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ X)
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (gVec : ℕ → EuclideanSpace ℝ (Fin d))
    (xSeq : ℕ → EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ)
    (hx0 : (xSeq 0).1 ∈ X) (hG0 : (xSeq 0).2 = δ • 1)
    (hstep : ∀ t < m, xSeq (t + 1) = matrixAdaStep full X η (xSeq t) (gVec t)) :
    (∀ t ≤ m, (xSeq t).1 ∈ X) ∧ (xSeq m).2.PosDef ∧
      (xSeq m).2.trace = ∑ t ∈ Finset.range m, ‖gVec t‖ ^ 2 + (d : ℝ) * δ ∧
      ∑ t ∈ Finset.range m, ⟪gVec t, (xSeq t).1 - wStar⟫ ≤
        (1 / 2 : ℝ) * (D ^ 2 / η + 2 * η) * Real.sqrt (d : ℝ) *
          Real.sqrt (∑ t ∈ Finset.range m, ‖gVec t‖ ^ 2 + (d : ℝ) * δ) := by
  have hXne : X.Nonempty := ⟨wStar, hwStar⟩
  have hD : 0 ≤ D := (norm_nonneg (wStar - wStar)).trans (hdiam wStar hwStar wStar hwStar)
  have hGstep : ∀ t < m, (xSeq (t + 1)).2 = (xSeq t).2 + adaOuterProd full (gVec t) := by
    intro t ht; rw [hstep t ht, matrixAdaStep_def]
  have hG_pd : ∀ t ≤ m, (xSeq t).2.PosDef := by
    intro t ht
    induction t with
    | zero => rw [hG0]; exact (Matrix.PosDef.one).smul hδ
    | succ t ih =>
      have htm : t < m := ht
      rw [hGstep t htm, add_comm]
      exact Matrix.PosDef.posSemidef_add (posSemidef_adaOuterProd full (gVec t)) (ih htm.le)
  have hmem : ∀ t ≤ m, (xSeq t).1 ∈ X := by
    intro t ht
    induction t with
    | zero => exact hx0
    | succ t _ =>
      have htm : t < m := ht
      rw [hstep t htm, matrixAdaStep_def]; dsimp only; rw [← hGstep t htm]
      exact Optimization.weightedProj_mem hXne hXcl hXconv (cfc_sqrt_posDef (hG_pd (t + 1) ht)) _
  have hG_tr : (xSeq m).2.trace = ∑ t ∈ Finset.range m, ‖gVec t‖ ^ 2 + (d : ℝ) * δ := by
    have hG_eq : ∀ t ≤ m, (xSeq t).2 = δ • 1 + ∑ s ∈ Finset.range t, adaOuterProd full (gVec s) :=
      fun t ht ↦ by
        induction t with
        | zero => simp [hG0]
        | succ t ih =>
          have htm : t < m := ht
          rw [hGstep t htm, ih htm.le, Finset.sum_range_succ, add_assoc]
    rw [hG_eq m le_rfl, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul, mul_comm δ (d : ℝ), Matrix.trace_sum, add_comm]
    congr 1; exact Finset.sum_congr rfl fun t _ ↦ trace_adaOuterProd full (gVec t)
  let x : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦ (xSeq t).1
  let G : ℕ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ (xSeq t).2
  let A : ℕ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ CFC.sqrt (G t)
  have hA_pd : ∀ t ≤ m, (A t).PosDef := fun t ht ↦ cfc_sqrt_posDef (hG_pd t ht)
  have hA_mono : ∀ t < m, (A (t + 1) - A t).PosSemidef := fun t ht ↦ by
    have hGt_le : G t ≤ G (t + 1) := by
      rw [Matrix.le_iff, show G (t + 1) - G t = adaOuterProd full (gVec t) by
        dsimp only [G]; rw [hGstep t ht, add_sub_cancel_left]]
      exact posSemidef_adaOuterProd full (gVec t)
    exact posSemidef_sqrt_sub_sqrt_of_le (hG_pd t ht.le).posSemidef hGt_le
  have hstep_ineq : ∀ t < m,
      ⟪gVec t, x t - wStar⟫ ≤
        (Optimization.weightedNormSq (A (t + 1)) (x t - wStar) -
            Optimization.weightedNormSq (A (t + 1)) (x (t + 1) - wStar)) / (2 * η) +
          (η / 2) * ⟪gVec t, (A (t + 1))⁻¹.toEuclideanLin (gVec t)⟫ := fun t ht ↦ by
    have hx_next : x (t + 1) = Optimization.weightedProj X (A (t + 1))
        (x t - η • (A (t + 1))⁻¹.toEuclideanLin (gVec t)) := by
      dsimp only [x, A, G]; rw [hstep t ht, matrixAdaStep_def]
    have hineq := Optimization.weightedProj_preconditioned_grad_step_ineq hXne hXcl hXconv
      (hA_pd (t + 1) ht) hη (x := x t) hwStar (gVec t)
    dsimp only at hineq; rw [← hx_next, real_inner_comm] at hineq; exact hineq
  have hsum_le : ∑ t ∈ Finset.range m, ⟪gVec t, x t - wStar⟫ ≤
      (∑ t ∈ Finset.range m,
          (Optimization.weightedNormSq (A (t + 1)) (x t - wStar) -
            Optimization.weightedNormSq (A (t + 1)) (x (t + 1) - wStar))) / (2 * η) +
        (η / 2) * ∑ t ∈ Finset.range m, ⟪gVec t, (A (t + 1))⁻¹.toEuclideanLin (gVec t)⟫ := by
    refine (Finset.sum_le_sum fun t ht ↦ hstep_ineq t (Finset.mem_range.mp ht)).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  have hx_bdd : ∀ t < m, ‖x t - wStar‖ ≤ D :=
    fun t ht ↦ hdiam (x t) (hmem t ht.le) wStar hwStar
  have htel_bdd :
      ∑ t ∈ Finset.range m,
          (Optimization.weightedNormSq (A (t + 1)) (x t - wStar) -
            Optimization.weightedNormSq (A (t + 1)) (x (t + 1) - wStar)) ≤
        D ^ 2 * (A m).trace := by
    have hpt : ∀ t : ℕ,
        Optimization.weightedNormSq (A (t + 1)) (x t - wStar) -
            Optimization.weightedNormSq (A (t + 1)) (x (t + 1) - wStar) =
          Optimization.weightedNormSq (A (t + 1) - A t) (x t - wStar) +
            (Optimization.weightedNormSq (A t) (x t - wStar) -
              Optimization.weightedNormSq (A (t + 1)) (x (t + 1) - wStar)) := fun t ↦ by
      rw [Optimization.weightedNormSq_sub_matrix]; ring
    simp_rw [hpt, Finset.sum_add_distrib]
    rw [Finset.sum_range_sub' (fun t ↦ Optimization.weightedNormSq (A t) (x t - wStar)) m]
    have h1 := lem_telescoping_matrix_sub_trace hD hA_mono hx_bdd
    have hA0_bound : Optimization.weightedNormSq (A 0) (x 0 - wStar) ≤ D ^ 2 * (A 0).trace := by
      have hspec := weightedNormSq_posSemidef_le_trace_mul (hA_pd 0 (Nat.zero_le m)).posSemidef
        (x 0 - wStar)
      have htr0 : 0 ≤ (A 0).trace :=
        trace_nonneg_of_posSemidef (hA_pd 0 (Nat.zero_le m)).posSemidef
      have hx0_bdd : ‖x 0 - wStar‖ ^ 2 ≤ D ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hdiam (x 0) hx0 wStar hwStar) 2
      linarith [mul_le_mul_of_nonneg_left hx0_bdd htr0]
    have hAm_nn : 0 ≤ Optimization.weightedNormSq (A m) (x m - wStar) :=
      Optimization.weightedNormSq_nonneg (hA_pd m le_rfl).posSemidef _
    linarith
  obtain ⟨htr_ineq, htr_le⟩ := lem_trace_ineq_matrix full hδ gVec G hG0 hGstep
  have hsqrt_split :
      Real.sqrt ((d : ℝ) * ∑ t ∈ Finset.range m, ‖gVec t‖ ^ 2 + (d : ℝ) ^ 2 * δ) =
        Real.sqrt (d : ℝ) * Real.sqrt (∑ t ∈ Finset.range m, ‖gVec t‖ ^ 2 + (d : ℝ) * δ) := by
    have heq : (d : ℝ) * ∑ t ∈ Finset.range m, ‖gVec t‖ ^ 2 + (d : ℝ) ^ 2 * δ =
        (d : ℝ) * (∑ t ∈ Finset.range m, ‖gVec t‖ ^ 2 + (d : ℝ) * δ) := by ring
    rw [heq, Real.sqrt_mul (Nat.cast_nonneg d)]
  have hfinal : ∑ t ∈ Finset.range m, ⟪gVec t, x t - wStar⟫ ≤
      (1 / 2 : ℝ) * (D ^ 2 / η + 2 * η) * Real.sqrt (d : ℝ) *
        Real.sqrt (∑ t ∈ Finset.range m, ‖gVec t‖ ^ 2 + (d : ℝ) * δ) := by
    have halg : (D ^ 2 * (A m).trace) / (2 * η) + (η / 2) * (2 * (A m).trace) =
        (1 / 2 : ℝ) * (D ^ 2 / η + 2 * η) * (A m).trace := by field_simp [hη.ne']
    have hbound := mul_le_mul_of_nonneg_left (htr_le.trans_eq hsqrt_split)
      (by positivity : 0 ≤ (1 / 2 : ℝ) * (D ^ 2 / η + 2 * η))
    rw [← mul_assoc] at hbound
    linarith [div_le_div_of_nonneg_right htel_bdd (by positivity : 0 ≤ 2 * η),
      mul_le_mul_of_nonneg_left htr_ineq (by positivity : 0 ≤ η / 2)]
  exact ⟨hmem, hG_pd m le_rfl, hG_tr, hfinal⟩

end Papers.arxiv_2102_09645
