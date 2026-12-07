module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Breiten, Benjamin Unger, "Passivity
   preserving model reduction via spectral factorization", arXiv:2103.13194,
   https://arxiv.org/abs/2103.13194. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_13194.Defs

import PaperLib.Optimization.Control.Controllability.Hautus
import PaperLib.Optimization.Control.Riccati.ContinuousExistence
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2103_13194.HardyErrorBound
import Papers.arxiv_2103_13194.MimoKYP
import Papers.arxiv_2103_13194.PassivityKYP
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# General MIMO Bounded Real Lemma via Cayley/Möbius Transformation

This module proves the general multi-input multi-output (MIMO) Bounded Real Lemma
(`exists_isBoundedRealLureSolution`) for minimal, Hurwitz-stable, bounded-real LTI systems
`(A, B, C, D)` from Section 3 (*Contractivity preserving model reduction*) of Tobias Breiten and
Benjamin Unger, *Passivity preserving model reduction via spectral factorization*
(`arXiv:2103.13194v3`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

open Complex Filter Matrix MeasureTheory Metric Set Topology
open scoped Matrix ComplexOrder

public section

noncomputable section

namespace Papers.arxiv_2103_13194

/-! ### 1. Spectral Norm Inequalities and Möbius Popov Positivity -/

section OperatorNormAndMoebius

private lemma re_star_dotProduct_self {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (star v ⬝ᵥ v).re = ‖(EuclideanSpace.equiv ι ℂ).symm v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := Complex.normSq_eq_norm_sq (v i)
  rw [Complex.normSq_apply] at h
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
  exact h.trans rfl

private lemma re_dotProduct_one_sub_conjTranspose_mul {p m : Type*}
    [Fintype p] [Fintype m] [DecidableEq m] (A : Matrix p m ℂ) (v : m → ℂ) :
    (star v ⬝ᵥ (((1 : Matrix m m ℂ) - Aᴴ * A) *ᵥ v)).re =
      ‖(EuclideanSpace.equiv m ℂ).symm v‖ ^ 2 -
        ‖(EuclideanSpace.equiv p ℂ).symm (A *ᵥ v)‖ ^ 2 := by
  have h1 : (star v ⬝ᵥ ((1 : Matrix m m ℂ) *ᵥ v)).re =
      ‖(EuclideanSpace.equiv m ℂ).symm v‖ ^ 2 := by
    rw [Matrix.one_mulVec]; exact re_star_dotProduct_self v
  have h2 : (star v ⬝ᵥ ((Aᴴ * A) *ᵥ v)).re =
      ‖(EuclideanSpace.equiv p ℂ).symm (A *ᵥ v)‖ ^ 2 := by
    rw [show star v ⬝ᵥ ((Aᴴ * A) *ᵥ v) = star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) by
      symm; rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]]
    exact re_star_dotProduct_self (A *ᵥ v)
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, h1, h2]

/-- If `I_m - Aᴴ * A` is positive semidefinite, then the spectral norm `‖A‖₂` is at most `1`. -/
theorem l2OpNorm_le_one_of_one_sub_conjTranspose_mul_posSemidef {p m : Type*}
    [Fintype p] [Fintype m] [DecidableEq m] {A : Matrix p m ℂ}
    (hA : ((1 : Matrix m m ℂ) - Aᴴ * A).PosSemidef) :
    l2OpNorm A ≤ 1 := by
  let _ := Matrix.instL2OpNormedAddCommGroup (𝕜 := ℂ) (m := p) (n := m)
  rw [l2OpNorm_def, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hnn : 0 ≤ (star x.ofLp ⬝ᵥ (((1 : Matrix m m ℂ) - Aᴴ * A) *ᵥ x.ofLp)).re :=
    hA.re_dotProduct_nonneg x.ofLp
  have hx : ‖(EuclideanSpace.equiv m ℂ).symm x.ofLp‖ = ‖x‖ := rfl
  have hAx : ‖(EuclideanSpace.equiv p ℂ).symm (A *ᵥ x.ofLp)‖ =
      ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A x‖ := rfl
  rw [re_dotProduct_one_sub_conjTranspose_mul, hx, hAx] at hnn
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

/-- If the spectral norm `‖A‖₂` is at most `1`, then `I_m - Aᴴ * A` is positive semidefinite. -/
theorem posSemidef_one_sub_conjTranspose_mul_of_l2OpNorm_le {p m : Type*}
    [Fintype p] [Fintype m] [DecidableEq m] {A : Matrix p m ℂ} (hA : l2OpNorm A ≤ 1) :
    ((1 : Matrix m m ℂ) - Aᴴ * A).PosSemidef := by
  have hh : ((1 : Matrix m m ℂ) - Aᴴ * A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hh, fun v ↦ ?_⟩
  let w : EuclideanSpace ℂ m := (EuclideanSpace.equiv m ℂ).symm v
  have hnorm_le : ‖(EuclideanSpace.equiv p ℂ).symm (A *ᵥ w.ofLp)‖ ≤ ‖w‖ := by
    let _ := Matrix.instL2OpNormedAddCommGroup (𝕜 := ℂ) (m := p) (n := m)
    have hmul := A.l2_opNorm_mulVec w
    rw [← l2OpNorm_def] at hmul
    exact hmul.trans (mul_le_of_le_one_left (norm_nonneg w) hA)
  have hsq_le := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hw : ‖(EuclideanSpace.equiv m ℂ).symm v‖ = ‖w‖ := rfl
  have hv : w.ofLp = v := rfl
  rw [hv] at hsq_le
  rw [Complex.nonneg_iff, re_dotProduct_one_sub_conjTranspose_mul, hw]
  refine ⟨by linarith, ?_⟩
  have hconj : star (star v ⬝ᵥ (((1 : Matrix m m ℂ) - Aᴴ * A) *ᵥ v)) =
      star v ⬝ᵥ (((1 : Matrix m m ℂ) - Aᴴ * A) *ᵥ v) := by
    have hstar : star (star v ⬝ᵥ (((1 : Matrix m m ℂ) - Aᴴ * A) *ᵥ v)) =
        star v ⬝ᵥ (((1 : Matrix m m ℂ) - Aᴴ * A)ᴴ *ᵥ v) := by
      simp only [dotProduct, mulVec, Pi.star_apply, Matrix.conjTranspose_apply, star_sum,
        star_mul', star_star, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hstar, hh.eq]
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- If `I_m - Aᴴ * A` is positive semidefinite, then `I_p - A * Aᴴ` is positive semidefinite. -/
theorem posSemidef_one_sub_mul_conjTranspose_of_conjTranspose_mul {p m : Type*}
    [Fintype p] [DecidableEq p] [Fintype m] [DecidableEq m] {A : Matrix p m ℂ}
    (hA : ((1 : Matrix m m ℂ) - Aᴴ * A).PosSemidef) :
    ((1 : Matrix p p ℂ) - A * Aᴴ).PosSemidef := by
  have hopH : l2OpNorm Aᴴ ≤ 1 := by
    let _ := Matrix.instL2OpNormedAddCommGroup (𝕜 := ℂ) (m := p) (n := m)
    let _ := Matrix.instL2OpNormedAddCommGroup (𝕜 := ℂ) (m := m) (n := p)
    simpa [l2OpNorm_def, Matrix.l2_opNorm_conjTranspose] using
      l2OpNorm_le_one_of_one_sub_conjTranspose_mul_posSemidef hA
  simpa [Matrix.conjTranspose_conjTranspose] using
    posSemidef_one_sub_conjTranspose_mul_of_l2OpNorm_le hopH

/-- **Möbius transformation maps bounded-real systems to positive-real Popov matrices** (Section 3,
line 854): if `Ğ(iω)` satisfies `Ğ(-iω)ᵀ = Ğ(iω)ᴴ`, `I_m - Ğ(iω)` is invertible, and
`I_m - Ğ(iω)ᴴ Ğ(iω) ≥ 0`, then `G(iω) + G(-iω)ᵀ ≥ 0` for `G = M(Ğ)`. -/
theorem posSemidef_moebius_popov_of_boundedReal {m : Type*} [Fintype m] [DecidableEq m]
    (Gbreve : ℂ → Matrix m m ℂ) {ω : ℝ}
    (hsym : (Gbreve (-(I * (ω : ℂ))))ᵀ = (Gbreve (I * (ω : ℂ)))ᴴ)
    (hu : IsUnit ((1 : Matrix m m ℂ) - Gbreve (I * (ω : ℂ))))
    (hbr : ((1 : Matrix m m ℂ) - (Gbreve (-(I * (ω : ℂ))))ᵀ * Gbreve (I * (ω : ℂ))).PosSemidef) :
    (moebiusTransform Gbreve (I * (ω : ℂ)) +
      (moebiusTransform Gbreve (-(I * (ω : ℂ))))ᵀ).PosSemidef := by
  set A := Gbreve (I * (ω : ℂ)); set M := (1 : Matrix m m ℂ) - A
  have hM_mul' : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hu)
  have hMH_mul : Mᴴ * (M⁻¹)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hM_mul', Matrix.conjTranspose_one]
  have hMH_eq : Mᴴ = (1 : Matrix m m ℂ) - Aᴴ := by
    simp [M, Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
  have hnegT : (moebiusTransform Gbreve (-(I * (ω : ℂ))))ᵀ = (1 + Aᴴ) * (M⁻¹)ᴴ := by
    rw [moebiusTransform_def, Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_one,
      Matrix.transpose_nonsing_inv, Matrix.transpose_sub, Matrix.transpose_one, hsym, ← hMH_eq,
      Matrix.inv_eq_right_inv hMH_mul]
  have hid : moebiusTransform Gbreve (I * (ω : ℂ)) +
      (moebiusTransform Gbreve (-(I * (ω : ℂ))))ᵀ =
      (2 : ℝ) • (M⁻¹ * ((1 : Matrix m m ℂ) - A * Aᴴ) * (M⁻¹)ᴴ) := by
    rw [hnegT, moebiusTransform_def]
    change M⁻¹ * (1 + A) + (1 + Aᴴ) * (M⁻¹)ᴴ = (2 : ℝ) • (M⁻¹ * (1 - A * Aᴴ) * (M⁻¹)ᴴ)
    have hL : M⁻¹ * (1 + A) = M⁻¹ * ((1 + A) * Mᴴ) * (M⁻¹)ᴴ := by
      simp only [Matrix.mul_assoc, hMH_mul, Matrix.mul_one]
    have hR : (1 + Aᴴ) * (M⁻¹)ᴴ = M⁻¹ * (M * (1 + Aᴴ)) * (M⁻¹)ᴴ := by
      rw [← Matrix.mul_assoc M⁻¹ M (1 + Aᴴ), hM_mul', Matrix.one_mul]
    rw [hL, hR, ← Matrix.add_mul, ← Matrix.mul_add]
    have hmid : (1 + A) * Mᴴ + M * (1 + Aᴴ) = (2 : ℝ) • ((1 : Matrix m m ℂ) - A * Aᴴ) := by
      rw [hMH_eq]
      simp only [M, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one, two_smul]
      abel
    rw [hmid, Matrix.mul_smul, Matrix.smul_mul]
  rw [hid]
  have hbr' : ((1 : Matrix m m ℂ) - Aᴴ * A).PosSemidef := by rwa [hsym] at hbr
  exact ((posSemidef_one_sub_mul_conjTranspose_of_conjTranspose_mul
    hbr').mul_mul_conjTranspose_same M⁻¹).smul (by norm_num)

end OperatorNormAndMoebius

/-! ### 2. Right Half-Plane `H∞` Maximum-Modulus Principle -/

section RightHalfPlaneMaxModulus

open scoped Matrix.Norms.Frobenius in
private lemma exists_frobNorm_transferFun_zero_le {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix n m ℝ) (C : Matrix p n ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ, 0 ≤ s.re → frobNorm (transferFun A B C 0 s) ≤ K / (1 + ‖s‖) := by
  obtain ⟨K₀, _, hinv⟩ := (isHurwitzPencil_of_isHurwitzStable hA).exists_norm_inv_le
  refine ⟨‖C.map Complex.ofReal‖ * K₀ * ‖B.map Complex.ofReal‖, by positivity, fun s hs ↦ ?_⟩
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := p) (n := m) (α := ℂ)
  have hfrob : frobNorm (transferFun A B C 0 s) =
      @Norm.norm (Matrix p m ℂ) Matrix.frobeniusSeminormedAddCommGroup.toNorm
        (transferFun A B C 0 s) := by
    rw [frobNorm_def, frobNormSq_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp only [Real.rpow_two]
  rw [hfrob, transferFun_eq, Matrix.map_zero _ Complex.ofReal_zero, add_zero]
  refine (Matrix.frobenius_norm_mul _ _).trans ?_
  calc ‖C.map Complex.ofReal * (s • (1 : Matrix n n ℂ) - A.map Complex.ofReal)⁻¹‖ *
        ‖B.map Complex.ofReal‖
      ≤ (‖C.map Complex.ofReal‖ * ‖(s • (1 : Matrix n n ℂ) - A.map Complex.ofReal)⁻¹‖) *
          ‖B.map Complex.ofReal‖ := by gcongr; exact Matrix.frobenius_norm_mul _ _
    _ ≤ (‖C.map Complex.ofReal‖ * (K₀ / (1 + ‖s‖))) * ‖B.map Complex.ofReal‖ := by
          gcongr; exact hinv s hs
    _ = ‖C.map Complex.ofReal‖ * K₀ * ‖B.map Complex.ofReal‖ / (1 + ‖s‖) := by ring

open scoped Matrix.Norms.Frobenius in
private lemma differentiableAt_transferFun {n m p : Type*} [Fintype n] [DecidableEq n]
    [Finite m] [Finite p] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ) {s : ℂ} (hs : 0 ≤ s.re) :
    DifferentiableAt ℂ (transferFun A B C D) s := by
  have _ : Fintype m := Fintype.ofFinite m; have _ : Fintype p := Fintype.ofFinite p
  have h0 : DifferentiableAt ℂ (transferFun A B C 0) s := by
    rw [show transferFun A B C 0 = Matrix.pencilTransfer (1 : Matrix n n ℂ)
        (A.map Complex.ofReal) (B.map Complex.ofReal) (C.map Complex.ofReal) by
      ext z i j; rw [transferFun_eq, Matrix.pencilTransfer_def,
        Matrix.map_zero _ Complex.ofReal_zero, add_zero]]
    exact (Matrix.hasDerivAt_pencilTransfer (1 : Matrix n n ℂ) (A.map Complex.ofReal)
      (B.map Complex.ofReal) (C.map Complex.ofReal)
      (isUnit_resolvent_of_isHurwitzStable hA hs)).differentiableAt
  rw [show transferFun A B C D = fun z ↦ transferFun A B C 0 z + D.map Complex.ofReal by
    ext z i j; simp [transferFun_eq]]
  exact h0.add_const _

private lemma l2OpNorm_map_ofReal_le_of_forall_imag_le {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype p] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ) {r : ℝ}
    (himag : ∀ ω : ℝ, l2OpNorm (transferFun A B C D (I * (ω : ℂ))) ≤ r) :
    l2OpNorm (D.map Complex.ofReal) ≤ r := by
  obtain ⟨K₀, _, hbd⟩ := exists_frobNorm_transferFun_zero_le hA B C
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set ω : ℝ := max 0 (K₀ / δ)
  have hnorm_iω : ‖I * (ω : ℂ)‖ = ω := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (le_max_left 0 (K₀ / δ))]
  have hK_lt : K₀ / (1 + ω) ≤ δ := by
    rw [div_le_iff₀ (by linarith [le_max_left 0 (K₀ / δ)])]
    nlinarith [(div_le_iff₀ hδ).mp (le_max_right 0 (K₀ / δ))]
  have hsub : D.map Complex.ofReal =
      transferFun A B C D (I * (ω : ℂ)) - transferFun A B C 0 (I * (ω : ℂ)) := by
    ext i j; simp [transferFun_eq]
  open scoped Matrix.Norms.L2Operator in
  have h1 : ‖transferFun A B C D (I * (ω : ℂ))‖ ≤ r := by rw [← l2OpNorm_def]; exact himag ω
  open scoped Matrix.Norms.L2Operator in
  have h2 : ‖transferFun A B C 0 (I * (ω : ℂ))‖ ≤ frobNorm (transferFun A B C 0 (I * (ω : ℂ))) := by
    rw [← l2OpNorm_def]; exact l2OpNorm_le_frobNorm _
  open scoped Matrix.Norms.L2Operator in
  calc l2OpNorm (D.map Complex.ofReal)
      = ‖transferFun A B C D (I * (ω : ℂ)) - transferFun A B C 0 (I * (ω : ℂ))‖ := by
          rw [l2OpNorm_def, hsub]
    _ ≤ ‖transferFun A B C D (I * (ω : ℂ))‖ + ‖transferFun A B C 0 (I * (ω : ℂ))‖ :=
          norm_sub_le _ _
    _ ≤ r + frobNorm (transferFun A B C 0 (I * (ω : ℂ))) := add_le_add h1 h2
    _ ≤ r + K₀ / (1 + ‖I * (ω : ℂ)‖) := by gcongr; exact hbd (I * (ω : ℂ)) (by simp)
    _ ≤ r + δ := by rw [hnorm_iω]; linarith

/-- **Right half-plane `H∞` maximum-modulus bound**: for a Hurwitz-stable LTI system
`(A, B, C, D)`, if `‖G(iω)‖₂ ≤ r` for all `ω : ℝ`, then `‖G(s)‖₂ ≤ r` for all `s : ℂ` in the
closed right half-plane `0 ≤ Re s`. -/
theorem l2OpNorm_transferFun_le_of_forall_imag_le {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype p] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ) {r : ℝ}
    (himag : ∀ ω : ℝ, l2OpNorm (transferFun A B C D (I * (ω : ℂ))) ≤ r) :
    ∀ s : ℂ, 0 ≤ s.re → l2OpNorm (transferFun A B C D s) ≤ r := by
  intro s hs
  rcases eq_or_lt_of_le hs with hs0 | hs_pos
  · rw [show s = I * (s.im : ℂ) by apply Complex.ext <;> simp [← hs0]]; exact himag s.im
  · obtain ⟨K₀, _, hbd⟩ := exists_frobNorm_transferFun_zero_le hA B C
    have hD_le := l2OpNorm_map_ofReal_le_of_forall_imag_le hA B C D himag
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set R : ℝ := max (‖s‖ + 1) (K₀ / ε)
    have hR_pos : 0 < R := by linarith [norm_nonneg s, le_max_left (‖s‖ + 1) (K₀ / ε)]
    let U : Set ℂ := Complex.openRightHalfPlane ∩ Metric.ball (0 : ℂ) R
    have hclosure_sub : closure U ⊆ Complex.closedRightHalfPlane :=
      closure_minimal
        (Set.inter_subset_left.trans Complex.openRightHalfPlane_subset_closedRightHalfPlane)
        Complex.isClosed_closedRightHalfPlane
    open scoped Matrix.Norms.L2Operator in
    have hdiff : DiffContOnCl ℂ (transferFun A B C D) U :=
      ⟨fun z hz ↦ (differentiableAt_transferFun hA B C D (Complex.mem_closedRightHalfPlane_iff.mp
          (hclosure_sub (subset_closure hz)))).differentiableWithinAt,
        fun z hz ↦ (differentiableAt_transferFun hA B C D (Complex.mem_closedRightHalfPlane_iff.mp
          (hclosure_sub hz))).continuousAt.continuousWithinAt⟩
    open scoped Matrix.Norms.L2Operator in
    have hfrontier : ∀ z ∈ frontier U, ‖transferFun A B C D z‖ ≤ r + ε := by
      intro z hz
      have hz_cl : 0 ≤ z.re :=
        Complex.mem_closedRightHalfPlane_iff.mp (hclosure_sub (frontier_subset_closure hz))
      rcases frontier_inter_subset Complex.openRightHalfPlane (Metric.ball (0 : ℂ) R) hz with
        ⟨hz1, _⟩ | ⟨_, hz2⟩
      · rw [Complex.isOpen_openRightHalfPlane.frontier_eq, Set.mem_sdiff] at hz1
        have hz_re0 : z.re = 0 := le_antisymm (not_lt.mp (by simpa using hz1.2)) hz_cl
        rw [show z = I * (z.im : ℂ) by apply Complex.ext <;> simp [hz_re0], ← l2OpNorm_def]
        exact (himag z.im).trans (by linarith)
      · rw [frontier_ball (0 : ℂ) hR_pos.ne', Metric.mem_sphere, dist_zero_right] at hz2
        have hK_le : K₀ / (1 + R) ≤ ε := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith [(div_le_iff₀ hε).mp (le_max_right (‖s‖ + 1) (K₀ / ε))]
        have h1 : ‖transferFun A B C 0 z‖ ≤ frobNorm (transferFun A B C 0 z) := by
          rw [← l2OpNorm_def]; exact l2OpNorm_le_frobNorm _
        have h2 : ‖D.map Complex.ofReal‖ ≤ r := by rw [← l2OpNorm_def]; exact hD_le
        calc ‖transferFun A B C D z‖
            = ‖transferFun A B C 0 z + D.map Complex.ofReal‖ := by
                rw [show transferFun A B C D z = transferFun A B C 0 z + D.map Complex.ofReal by
                  ext i j; simp [transferFun_eq]]
          _ ≤ ‖transferFun A B C 0 z‖ + ‖D.map Complex.ofReal‖ := norm_add_le _ _
          _ ≤ frobNorm (transferFun A B C 0 z) + r := add_le_add h1 h2
          _ ≤ K₀ / (1 + ‖z‖) + r := by gcongr; exact hbd z hz_cl
          _ ≤ ε + r := by rw [hz2]; linarith
          _ = r + ε := add_comm ε r
    have hs_mem : s ∈ U :=
      ⟨Complex.mem_openRightHalfPlane_iff.mpr hs_pos,
        mem_ball_zero_iff.mpr (by linarith [le_max_left (‖s‖ + 1) (K₀ / ε)])⟩
    open scoped Matrix.Norms.L2Operator in
    rw [l2OpNorm_def]
    open scoped Matrix.Norms.L2Operator in
    exact Complex.norm_le_of_forall_mem_frontier_norm_le
      (Metric.isBounded_ball.subset Set.inter_subset_right) hdiff hfrontier (subset_closure hs_mem)

end RightHalfPlaneMaxModulus

/-! ### 3. Cayley/Möbius State-Space Realization and Lur'e Transformation -/

section CayleyStateSpaceRealization

private lemma map_ofReal_mul {p q r : Type*} [Fintype q]
    (M : Matrix p q ℝ) (N : Matrix q r ℝ) :
    (M * N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

/-- If `‖M‖₂ < 1` for a square complex matrix `M`, then `I_m - M` is invertible. -/
theorem isUnit_one_sub_of_l2OpNorm_lt_one {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : l2OpNorm M < 1) :
    IsUnit ((1 : Matrix m m ℂ) - M) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hMv : M *ᵥ v = v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv_eq; exact hv_eq.symm
  let w : EuclideanSpace ℂ m := (EuclideanSpace.equiv m ℂ).symm v
  have hnorm : ‖w‖ ≤ l2OpNorm M * ‖w‖ := by
    let _ := Matrix.instL2OpNormedAddCommGroup (𝕜 := ℂ) (m := m) (n := m)
    have h1 : (EuclideanSpace.equiv m ℂ).symm (M *ᵥ w.ofLp) = w := by
      change (EuclideanSpace.equiv m ℂ).symm (M *ᵥ v) = w; rw [hMv]
    have h2 := M.l2_opNorm_mulVec w
    rwa [h1, ← l2OpNorm_def] at h2
  have hw_pos : 0 < ‖w‖ := by
    rw [norm_pos_iff]; intro hw0; apply hv_ne
    simpa [w] using congrArg (EuclideanSpace.equiv m ℂ) hw0
  nlinarith

/-- If `‖D_c‖₂ < 1` for a square real matrix `D`, then `I_m - D` is invertible over `ℝ`. -/
theorem isUnit_one_sub_of_l2OpNorm_map_lt_one {m : Type*} [Fintype m] [DecidableEq m]
    {D : Matrix m m ℝ} (hD : l2OpNorm (D.map Complex.ofReal) < 1) :
    IsUnit ((1 : Matrix m m ℝ) - D) := by
  have huC := isUnit_one_sub_of_l2OpNorm_lt_one hD
  have hmap : Complex.ofRealHom.mapMatrix ((1 : Matrix m m ℝ) - D) =
      (1 : Matrix m m ℂ) - D.map Complex.ofReal := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hdetC : (((1 : Matrix m m ℝ) - D).det : ℂ) ≠ 0 := by
    change Complex.ofRealHom ((1 : Matrix m m ℝ) - D).det ≠ 0
    rw [Complex.ofRealHom.map_det, hmap]
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp huC)
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact fun h0 ↦ hdetC (by simp [h0])

/-- Minimality is preserved by the Cayley/Möbius state-space transformation
`(Abreve, Bbreve, Cbreve, Dbreve) ↦ (Abreve + Bbreve K⁻¹ Cbreve, Bbreve K⁻¹, 2 K⁻¹ Cbreve)`. -/
theorem isMinimal_cayleyTransform {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] {Abreve : Matrix n n ℝ} {Bbreve : Matrix n m ℝ} {Cbreve : Matrix m n ℝ}
    {Dbreve : Matrix m m ℝ} (hmin : IsMinimal Abreve Bbreve Cbreve)
    (hK : IsUnit ((1 : Matrix m m ℝ) - Dbreve)) :
    let K := (1 : Matrix m m ℝ) - Dbreve
    IsMinimal (Abreve + Bbreve * K⁻¹ * Cbreve) (Bbreve * K⁻¹) ((2 : ℝ) • (K⁻¹ * Cbreve)) := by
  intro K
  have hK_det : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK
  have hKKi : K * K⁻¹ = 1 := Matrix.mul_nonsing_inv K hK_det
  have hKiK : K⁻¹ * K = 1 := Matrix.nonsing_inv_mul K hK_det
  have hctrl : (Abreve + Bbreve * K⁻¹ * Cbreve).IsControllable (Bbreve * K⁻¹) := by
    have hfb := (Matrix.isControllable_add_mul_mul_iff (1 : Matrix m m ℝ) Cbreve
      (A := Abreve) (B := Bbreve * K⁻¹)).mpr
    rw [Matrix.mul_one] at hfb
    apply hfb; rw [Matrix.isControllable_iff, eq_top_iff,
      ← Matrix.isControllable_iff.mp (isMinimal_iff.mp hmin).1, Matrix.reachableSubmodule_def]
    refine iSup_le fun k ↦ ?_; rintro _ ⟨v, rfl⟩
    change (Abreve ^ k * Bbreve) *ᵥ v ∈ Matrix.reachableSubmodule Abreve (Bbreve * K⁻¹)
    have hv : (Abreve ^ k * Bbreve) *ᵥ v = (Abreve ^ k * (Bbreve * K⁻¹)) *ᵥ (K *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (Abreve ^ k), Matrix.mul_assoc Bbreve K⁻¹ K,
        hKiK, Matrix.mul_one]
    rw [hv]
    exact Matrix.pow_mul_mulVec_mem_reachableSubmodule Abreve (Bbreve * K⁻¹) k (K *ᵥ v)
  have hobs : (Abreve + Bbreve * K⁻¹ * Cbreve).IsObservable ((2 : ℝ) • (K⁻¹ * Cbreve)) := by
    have hA_eq : Abreve + Bbreve * K⁻¹ * Cbreve =
        Abreve + Bbreve * ((1 / 2 : ℝ) • (1 : Matrix m m ℝ)) * ((2 : ℝ) • (K⁻¹ * Cbreve)) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, Matrix.mul_assoc]
      norm_num
    rw [hA_eq, Matrix.isObservable_add_mul_mul_iff Bbreve ((1 / 2 : ℝ) • (1 : Matrix m m ℝ)),
      Matrix.isObservable_iff_forall_eq_zero]
    intro v hv
    refine Matrix.isObservable_iff_forall_eq_zero.mp (isMinimal_iff.mp hmin).2 v fun k ↦ ?_
    have h1 : (Cbreve * Abreve ^ k) *ᵥ v =
        ((1 / 2 : ℝ) • K) *ᵥ ((((2 : ℝ) • (K⁻¹ * Cbreve)) * Abreve ^ k) *ᵥ v) := by
      simp only [Matrix.mulVec_mulVec, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      norm_num
      rw [← Matrix.mul_assoc K, ← Matrix.mul_assoc K, hKKi, Matrix.one_mul]
    rw [h1, hv k, Matrix.mulVec_zero]
  exact isMinimal_iff.mpr ⟨hctrl, hobs⟩

/-- State-space realization of the Möbius transform on the closed right half-plane `0 ≤ Re s`. -/
theorem transferFun_cayleyTransform_eq {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {Abreve : Matrix n n ℝ} (hAbreve : Abreve.IsHurwitzStable)
    (Bbreve : Matrix n m ℝ) (Cbreve : Matrix m n ℝ) (Dbreve : Matrix m m ℝ)
    (hK : IsUnit ((1 : Matrix m m ℝ) - Dbreve)) {s : ℂ} (hs : 0 ≤ s.re)
    (huG : IsUnit ((1 : Matrix m m ℂ) - transferFun Abreve Bbreve Cbreve Dbreve s)) :
    let K := (1 : Matrix m m ℝ) - Dbreve
    let A := Abreve + Bbreve * K⁻¹ * Cbreve
    let B := Bbreve * K⁻¹
    let C := (2 : ℝ) • (K⁻¹ * Cbreve)
    let D := K⁻¹ * (1 + Dbreve)
    IsUnit (s • (1 : Matrix n n ℂ) - A.map Complex.ofReal) ∧
      transferFun A B C D s = moebiusTransform (transferFun Abreve Bbreve Cbreve Dbreve) s := by
  intro K A B C D
  set Abc := Abreve.map Complex.ofReal; set Bbc := Bbreve.map Complex.ofReal
  set Cbc := Cbreve.map Complex.ofReal; set Dbc := Dbreve.map Complex.ofReal
  set Kc : Matrix m m ℂ := (1 : Matrix m m ℂ) - Dbc
  have hK_map : K.map Complex.ofReal = Kc := by
    ext i j; by_cases hij : i = j <;> simp [K, Kc, Dbc, hij]
  have hK_det : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK
  have hKc1 : Kc * (K⁻¹).map Complex.ofReal = 1 := by
    rw [← hK_map, ← map_ofReal_mul, Matrix.mul_nonsing_inv K hK_det,
      Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one]
  have hKc2 : (K⁻¹).map Complex.ofReal * Kc = 1 := by
    rw [← hK_map, ← map_ofReal_mul, Matrix.nonsing_inv_mul K hK_det,
      Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one]
  have hAc : A.map Complex.ofReal = Abc + Bbc * (K⁻¹).map Complex.ofReal * Cbc := by
    rw [show A = Abreve + Bbreve * K⁻¹ * Cbreve from rfl,
      Matrix.map_add Complex.ofReal Complex.ofReal_add, map_ofReal_mul, map_ofReal_mul]
  have hBc : B.map Complex.ofReal = Bbc * (K⁻¹).map Complex.ofReal := by
    rw [show B = Bbreve * K⁻¹ from rfl, map_ofReal_mul]
  have hCc : C.map Complex.ofReal = (2 : ℂ) • ((K⁻¹).map Complex.ofReal * Cbc) := by
    rw [show C = (2 : ℝ) • (K⁻¹ * Cbreve) from rfl]; ext i j; simp [Cbc, Matrix.mul_apply]
  have hDc : D.map Complex.ofReal = (2 : ℂ) • (K⁻¹).map Complex.ofReal - (1 : Matrix m m ℂ) := by
    have h1D : (1 + Dbreve).map Complex.ofReal = (2 : ℂ) • (1 : Matrix m m ℂ) - Kc := by
      ext i j; by_cases hij : i = j <;> simp [Kc, Dbc, hij]; ring
    rw [show D = K⁻¹ * (1 + Dbreve) from rfl, map_ofReal_mul, h1D, Matrix.mul_sub,
      Matrix.mul_smul, Matrix.mul_one, hKc2]
  set Rbreve : Matrix n n ℂ := s • (1 : Matrix n n ℂ) - Abc
  have hRb1 : Rbreve * Rbreve⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Rbreve
      ((Matrix.isUnit_iff_isUnit_det Rbreve).mp (isUnit_resolvent_of_isHurwitzStable hAbreve hs))
  set Gbs : Matrix m m ℂ := transferFun Abreve Bbreve Cbreve Dbreve s
  set Ms : Matrix m m ℂ := (1 : Matrix m m ℂ) - Gbs
  have hMs_det : IsUnit Ms.det := (Matrix.isUnit_iff_isUnit_det Ms).mp huG
  have hMs1 : Ms * Ms⁻¹ = 1 := Matrix.mul_nonsing_inv Ms hMs_det
  have hMs2 : Ms⁻¹ * Ms = 1 := Matrix.nonsing_inv_mul Ms hMs_det
  have hCRB : Cbc * Rbreve⁻¹ * Bbc = Kc - Ms := by
    have hG : Gbs = Cbc * Rbreve⁻¹ * Bbc + Dbc := transferFun_eq Abreve Bbreve Cbreve Dbreve s
    simp only [Ms, Kc, hG]; abel
  set Rs : Matrix n n ℂ := s • (1 : Matrix n n ℂ) - A.map Complex.ofReal
  set W : Matrix n n ℂ := Rbreve⁻¹ + Rbreve⁻¹ * Bbc * Ms⁻¹ * Cbc * Rbreve⁻¹
  have hRsW : Rs * W = 1 := by
    have hRs_eq : Rs = Rbreve - Bbc * (K⁻¹).map Complex.ofReal * Cbc := by
      rw [show Rs = s • (1 : Matrix n n ℂ) - A.map Complex.ofReal from rfl, hAc]
      simp only [Rbreve]; abel
    have hmid : Ms⁻¹ - (K⁻¹).map Complex.ofReal -
        (K⁻¹).map Complex.ofReal * (Kc - Ms) * Ms⁻¹ = 0 := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hKc2, Matrix.one_mul, Matrix.mul_assoc, hMs1,
        Matrix.mul_one]; abel
    calc Rs * W
        = (Rbreve - Bbc * (K⁻¹).map Complex.ofReal * Cbc) *
            (Rbreve⁻¹ + Rbreve⁻¹ * Bbc * Ms⁻¹ * Cbc * Rbreve⁻¹) := by rw [hRs_eq]
      _ = Rbreve * Rbreve⁻¹ + (Rbreve * Rbreve⁻¹) * Bbc * Ms⁻¹ * Cbc * Rbreve⁻¹ -
            Bbc * (K⁻¹).map Complex.ofReal * Cbc * Rbreve⁻¹ -
            Bbc * (K⁻¹).map Complex.ofReal * (Cbc * Rbreve⁻¹ * Bbc) * Ms⁻¹ * Cbc * Rbreve⁻¹ := by
            simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
      _ = 1 + Bbc * (Ms⁻¹ - (K⁻¹).map Complex.ofReal -
            (K⁻¹).map Complex.ofReal * (Kc - Ms) * Ms⁻¹) * Cbc * Rbreve⁻¹ := by
            rw [hRb1, Matrix.one_mul, hCRB]
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
      _ = 1 := by rw [hmid, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, add_zero]
  have hWB : W * B.map Complex.ofReal = Rbreve⁻¹ * Bbc * Ms⁻¹ := by
    rw [hBc]
    calc (Rbreve⁻¹ + Rbreve⁻¹ * Bbc * Ms⁻¹ * Cbc * Rbreve⁻¹) * (Bbc * (K⁻¹).map Complex.ofReal)
        = Rbreve⁻¹ * Bbc * (1 + Ms⁻¹ * (Cbc * Rbreve⁻¹ * Bbc)) * (K⁻¹).map Complex.ofReal := by
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_assoc]
      _ = Rbreve⁻¹ * Bbc * (Ms⁻¹ * Kc) * (K⁻¹).map Complex.ofReal := by
            rw [hCRB, show (1 : Matrix m m ℂ) + Ms⁻¹ * (Kc - Ms) = Ms⁻¹ * Kc by
              rw [Matrix.mul_sub, hMs2]; abel]
      _ = Rbreve⁻¹ * Bbc * Ms⁻¹ := by
            rw [Matrix.mul_assoc (Rbreve⁻¹ * Bbc) (Ms⁻¹ * Kc), Matrix.mul_assoc Ms⁻¹ Kc,
              hKc1, Matrix.mul_one]
  have hCWB : C.map Complex.ofReal * (W * B.map Complex.ofReal) =
      (2 : ℂ) • Ms⁻¹ - (2 : ℂ) • (K⁻¹).map Complex.ofReal := by
    rw [hCc, hWB, Matrix.smul_mul]
    rw [show (K⁻¹).map Complex.ofReal * Cbc * (Rbreve⁻¹ * Bbc * Ms⁻¹) =
        Ms⁻¹ - (K⁻¹).map Complex.ofReal by
      rw [show (K⁻¹).map Complex.ofReal * Cbc * (Rbreve⁻¹ * Bbc * Ms⁻¹) =
          (K⁻¹).map Complex.ofReal * (Cbc * Rbreve⁻¹ * Bbc) * Ms⁻¹ by
        simp only [Matrix.mul_assoc], hCRB, Matrix.mul_sub, Matrix.sub_mul, hKc2,
        Matrix.one_mul, Matrix.mul_assoc, hMs1, Matrix.mul_one], smul_sub]
  refine ⟨(Matrix.isUnit_iff_isUnit_det Rs).mpr
    (isUnit_iff_exists_inv.mpr ⟨W.det, by rw [← Matrix.det_mul, hRsW, Matrix.det_one]⟩), ?_⟩
  rw [transferFun_eq, Matrix.mul_assoc]
  change C.map Complex.ofReal * (Rs⁻¹ * B.map Complex.ofReal) + D.map Complex.ofReal = _
  rw [Matrix.inv_eq_right_inv hRsW, hCWB, hDc]
  have hmoeb : moebiusTransform (transferFun Abreve Bbreve Cbreve Dbreve) s =
      (2 : ℂ) • Ms⁻¹ - (1 : Matrix m m ℂ) := by
    rw [moebiusTransform_def]; change Ms⁻¹ * (1 + Gbs) = (2 : ℂ) • Ms⁻¹ - 1
    rw [show (1 : Matrix m m ℂ) + Gbs = (2 : ℂ) • (1 : Matrix m m ℂ) - Ms by
      ext i j; simp [Ms]; ring, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, hMs2]
  rw [hmoeb]; abel

/-- Hurwitz stability is preserved by the Cayley/Möbius state-space transformation when
`‖Ğ(s)‖₂ ≤ r < 1` on `0 ≤ Re s`. -/
theorem isHurwitzStable_cayleyTransform {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {Abreve : Matrix n n ℝ} (hAbreve : Abreve.IsHurwitzStable)
    (Bbreve : Matrix n m ℝ) (Cbreve : Matrix m n ℝ) (Dbreve : Matrix m m ℝ)
    {r : ℝ} (hr : r < 1)
    (hbd : ∀ s : ℂ, 0 ≤ s.re → l2OpNorm (transferFun Abreve Bbreve Cbreve Dbreve s) ≤ r) :
    let K := (1 : Matrix m m ℝ) - Dbreve
    (Abreve + Bbreve * K⁻¹ * Cbreve).IsHurwitzStable := by
  intro K
  have hK := isUnit_one_sub_of_l2OpNorm_map_lt_one
    ((l2OpNorm_map_ofReal_le_of_forall_imag_le hAbreve Bbreve Cbreve Dbreve
      (fun ω ↦ hbd (I * (ω : ℂ)) (by simp))).trans_lt hr)
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hAv
  by_contra hz_not; push Not at hz_not
  have hunit := (transferFun_cayleyTransform_eq hAbreve Bbreve Cbreve Dbreve hK hz_not
    (isUnit_one_sub_of_l2OpNorm_lt_one ((hbd z hz_not).trans_lt hr))).1
  apply hv
  refine Matrix.eq_zero_of_mulVec_eq_zero ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero ?_
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  simpa [Complex.coe_algebraMap] using sub_eq_zero.mpr hAv.symm

private lemma transferFun_transpose_neg_imag_eq_conjTranspose {n m p : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (ω : ℝ) :
    (transferFun A B C D (-(I * (ω : ℂ))))ᵀ = (transferFun A B C D (I * (ω : ℂ)))ᴴ := by
  rw [transferFun_eq, transferFun_eq, Matrix.transpose_add, Matrix.conjTranspose_add,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.transpose_nonsing_inv, Matrix.conjTranspose_nonsing_inv,
    Matrix.transpose_sub, Matrix.conjTranspose_sub,
    Matrix.transpose_smul, Matrix.conjTranspose_smul,
    Matrix.transpose_one, Matrix.conjTranspose_one]
  have hstar_s : star (I * (ω : ℂ)) = -(I * (ω : ℂ)) := by simp [mul_comm]
  have hA : (A.map Complex.ofReal)ᴴ = (A.map Complex.ofReal)ᵀ := by ext i j; simp
  have hB : (B.map Complex.ofReal)ᴴ = (B.map Complex.ofReal)ᵀ := by ext i j; simp
  have hC : (C.map Complex.ofReal)ᴴ = (C.map Complex.ofReal)ᵀ := by ext i j; simp
  have hD : (D.map Complex.ofReal)ᴴ = (D.map Complex.ofReal)ᵀ := by ext i j; simp
  rw [hstar_s, hA, hB, hC, hD]

/-- The Cayley/Möbius state-space realization of a strict contraction (`‖Ğ(s)‖₂ ≤ r < 1` on
`0 ≤ Re s`) is positive real. -/
theorem isPositiveReal_cayleyTransform {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {Abreve : Matrix n n ℝ} (hAbreve : Abreve.IsHurwitzStable)
    (Bbreve : Matrix n m ℝ) (Cbreve : Matrix m n ℝ) (Dbreve : Matrix m m ℝ)
    {r : ℝ} (hr : r < 1)
    (hbd : ∀ s : ℂ, 0 ≤ s.re → l2OpNorm (transferFun Abreve Bbreve Cbreve Dbreve s) ≤ r) :
    let K := (1 : Matrix m m ℝ) - Dbreve
    IsPositiveReal (Abreve + Bbreve * K⁻¹ * Cbreve) (Bbreve * K⁻¹)
      ((2 : ℝ) • (K⁻¹ * Cbreve)) (K⁻¹ * (1 + Dbreve)) := by
  intro K
  have hK := isUnit_one_sub_of_l2OpNorm_map_lt_one
    ((l2OpNorm_map_ofReal_le_of_forall_imag_le hAbreve Bbreve Cbreve Dbreve
      (fun ω ↦ hbd (I * (ω : ℂ)) (by simp))).trans_lt hr)
  rw [isPositiveReal_iff]
  intro ω
  have hu_pos := isUnit_one_sub_of_l2OpNorm_lt_one ((hbd (I * (ω : ℂ)) (by simp)).trans_lt hr)
  have hu_neg := isUnit_one_sub_of_l2OpNorm_lt_one
    ((hbd (-(I * (ω : ℂ))) (by simp)).trans_lt hr)
  rw [popovFun_def,
    (transferFun_cayleyTransform_eq hAbreve Bbreve Cbreve Dbreve hK (by simp) hu_pos).2,
    (transferFun_cayleyTransform_eq hAbreve Bbreve Cbreve Dbreve hK (by simp) hu_neg).2]
  have hsym := transferFun_transpose_neg_imag_eq_conjTranspose Abreve Bbreve Cbreve Dbreve ω
  have hpsd : ((1 : Matrix m m ℂ) -
      (transferFun Abreve Bbreve Cbreve Dbreve (-(I * (ω : ℂ))))ᵀ *
        transferFun Abreve Bbreve Cbreve Dbreve (I * (ω : ℂ))).PosSemidef := by
    rw [hsym]
    exact posSemidef_one_sub_conjTranspose_mul_of_l2OpNorm_le
      ((hbd (I * (ω : ℂ)) (by simp)).trans hr.le)
  exact posSemidef_moebius_popov_of_boundedReal (transferFun Abreve Bbreve Cbreve Dbreve)
    hsym hu_pos hpsd

private lemma half_transpose_mul {p q r : Type*} [Fintype p]
    (P : Matrix p q ℝ) (Q : Matrix p r ℝ) :
    ((1 / Real.sqrt 2 : ℝ) • P)ᵀ * ((1 / Real.sqrt 2 : ℝ) • Q) = (1 / 2 : ℝ) • (Pᵀ * Q) := by
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]

/-- **Cayley Lur'e pullback**: any positive-real Lur'e solution `(X, L, M)` of the
Cayley-transformed system `(A, B, C, D)` yields a bounded-real Lur'e solution
`((1/2) X, (1/√2)(L - M Cbreve), (1/√2) M K)` of `(Abreve, Bbreve, Cbreve, Dbreve)`. -/
theorem isBoundedRealLureSolution_of_isLureSolution_cayleyTransform
    {n m k : Type*} [Fintype n] [Fintype m] [DecidableEq m] [Fintype k]
    {Abreve : Matrix n n ℝ} {Bbreve : Matrix n m ℝ} {Cbreve : Matrix m n ℝ}
    {Dbreve : Matrix m m ℝ} (hK : IsUnit ((1 : Matrix m m ℝ) - Dbreve))
    {X : Matrix n n ℝ} {L : Matrix k n ℝ} {M : Matrix k m ℝ}
    (hlure : IsLureSolution
      (Abreve + Bbreve * ((1 : Matrix m m ℝ) - Dbreve)⁻¹ * Cbreve)
      (Bbreve * ((1 : Matrix m m ℝ) - Dbreve)⁻¹)
      ((2 : ℝ) • (((1 : Matrix m m ℝ) - Dbreve)⁻¹ * Cbreve))
      (((1 : Matrix m m ℝ) - Dbreve)⁻¹ * (1 + Dbreve)) X L M) :
    IsBoundedRealLureSolution Abreve Bbreve Cbreve Dbreve
      ((1 / 2 : ℝ) • X)
      ((1 / Real.sqrt 2) • (L - M * Cbreve))
      ((1 / Real.sqrt 2) • (M * ((1 : Matrix m m ℝ) - Dbreve))) := by
  set K : Matrix m m ℝ := (1 : Matrix m m ℝ) - Dbreve
  set A : Matrix n n ℝ := Abreve + Bbreve * K⁻¹ * Cbreve
  set B : Matrix n m ℝ := Bbreve * K⁻¹
  set C : Matrix m n ℝ := (2 : ℝ) • (K⁻¹ * Cbreve)
  set D : Matrix m m ℝ := K⁻¹ * (1 + Dbreve)
  rcases isLureSolution_iff.mp hlure with ⟨hX, h11, h12, h22⟩
  have hX_symm : Xᵀ = X := hX.isHermitian.isSymm.eq
  have hK_det : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK
  have hKiK : K⁻¹ * K = 1 := Matrix.nonsing_inv_mul K hK_det
  have hKiK_T : Kᵀ * (K⁻¹)ᵀ = 1 := by rw [← Matrix.transpose_mul, hKiK, Matrix.transpose_one]
  have hBK : B * K = Bbreve := by
    rw [show B = Bbreve * K⁻¹ from rfl, Matrix.mul_assoc, hKiK, Matrix.mul_one]
  have hDD : D + Dᵀ = (2 : ℝ) • K⁻¹ + (2 : ℝ) • (K⁻¹)ᵀ - (2 : ℝ) • (1 : Matrix m m ℝ) := by
    have hD : D = (2 : ℝ) • K⁻¹ - 1 := by
      have h1D : (1 : Matrix m m ℝ) + Dbreve = (2 : ℝ) • (1 : Matrix m m ℝ) - K := by
        ext i j; simp [K]; ring
      rw [show D = K⁻¹ * (1 + Dbreve) from rfl, h1D, Matrix.mul_sub, Matrix.mul_smul,
        Matrix.mul_one, hKiK]
    rw [hD, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      two_smul ℝ (1 : Matrix m m ℝ)]; abel
  have hCT : Cᵀ = (2 : ℝ) • (Cbreveᵀ * (K⁻¹)ᵀ) := by
    rw [show C = (2 : ℝ) • (K⁻¹ * Cbreve) from rfl, Matrix.transpose_smul, Matrix.transpose_mul]
  rw [isBoundedRealLureSolution_iff]
  refine ⟨(hX.smul (by norm_num : (0 : ℝ) < 1 / 2)).posSemidef, ?_, ?_, ?_⟩
  · have hML : Mᵀ * L = C - Bᵀ * X := by
      simpa [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
        hX_symm] using (congrArg Matrix.transpose h12).symm
    have hXA : X * A = X * Abreve + X * B * Cbreve := by
      rw [show A = Abreve + Bbreve * K⁻¹ * Cbreve from rfl, Matrix.mul_add,
        ← Matrix.mul_assoc X (Bbreve * K⁻¹) Cbreve, show Bbreve * K⁻¹ = B from rfl]
    have hAX : Aᵀ * X = Abreveᵀ * X + Cbreveᵀ * Bᵀ * X := by
      simpa [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, hX_symm,
        Matrix.mul_assoc] using congrArg Matrix.transpose hXA
    have hC_mid : Cᵀ * Cbreve + Cbreveᵀ * C - Cbreveᵀ * (D + Dᵀ) * Cbreve =
        (2 : ℝ) • (Cbreveᵀ * Cbreve) := by
      rw [hCT, hDD]
      simp only [C, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_assoc]; abel
    have hLL : (L - M * Cbreve)ᵀ * (L - M * Cbreve) =
        Lᵀ * L - Lᵀ * M * Cbreve - Cbreveᵀ * (Mᵀ * L) + Cbreveᵀ * (Mᵀ * M) * Cbreve := by
      simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_assoc]; abel
    rw [half_transpose_mul, hLL, ← h11, ← h12, hML, ← h22]
    have hinner : (-Aᵀ * X - X * A - (Cᵀ - X * B) * Cbreve - Cbreveᵀ * (C - Bᵀ * X) +
        Cbreveᵀ * (D + Dᵀ) * Cbreve) =
        -(Abreveᵀ * X + X * Abreve + (2 : ℝ) • (Cbreveᵀ * Cbreve)) := by
      calc -Aᵀ * X - X * A - (Cᵀ - X * B) * Cbreve - Cbreveᵀ * (C - Bᵀ * X) +
            Cbreveᵀ * (D + Dᵀ) * Cbreve
          = -(Aᵀ * X) - X * A - Cᵀ * Cbreve + X * B * Cbreve - Cbreveᵀ * C + Cbreveᵀ * Bᵀ * X +
              Cbreveᵀ * (D + Dᵀ) * Cbreve := by
              simp only [Matrix.neg_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
        _ = -(Abreveᵀ * X + X * Abreve) -
              (Cᵀ * Cbreve + Cbreveᵀ * C - Cbreveᵀ * (D + Dᵀ) * Cbreve) := by
              rw [hAX, hXA]; abel
        _ = -(Abreveᵀ * X + X * Abreve + (2 : ℝ) • (Cbreveᵀ * Cbreve)) := by
              rw [hC_mid]; abel
    rw [hinner, smul_neg, neg_neg, smul_add, smul_add, smul_smul]
    simp only [Matrix.mul_smul, Matrix.smul_mul]; norm_num
  · have hCD_mid : Cbreveᵀ * (D + Dᵀ) * K - Cᵀ * K = (2 : ℝ) • (Cbreveᵀ * Dbreve) := by
      rw [hCT, hDD]
      calc Cbreveᵀ * ((2 : ℝ) • K⁻¹ + (2 : ℝ) • (K⁻¹)ᵀ - (2 : ℝ) • (1 : Matrix m m ℝ)) * K -
            (2 : ℝ) • (Cbreveᵀ * (K⁻¹)ᵀ) * K
          = (2 : ℝ) • (Cbreveᵀ * (K⁻¹ * K)) - (2 : ℝ) • (Cbreveᵀ * K) := by
              simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
                Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_assoc]; abel
        _ = (2 : ℝ) • (Cbreveᵀ * Dbreve) := by
              rw [hKiK, Matrix.mul_one, ← smul_sub,
                show Cbreveᵀ - Cbreveᵀ * K = Cbreveᵀ * Dbreve by
                  rw [show K = 1 - Dbreve from rfl, Matrix.mul_sub, Matrix.mul_one,
                    sub_sub_cancel]]
    have hLM : (L - M * Cbreve)ᵀ * (M * K) = Lᵀ * M * K - Cbreveᵀ * (Mᵀ * M) * K := by
      simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.sub_mul, Matrix.mul_assoc]
    rw [half_transpose_mul, hLM, ← h12, ← h22]
    have hinner : (Cᵀ - X * B) * K - Cbreveᵀ * (D + Dᵀ) * K =
        -(X * Bbreve + (2 : ℝ) • (Cbreveᵀ * Dbreve)) := by
      calc (Cᵀ - X * B) * K - Cbreveᵀ * (D + Dᵀ) * K
          = -(X * (B * K)) - (Cbreveᵀ * (D + Dᵀ) * K - Cᵀ * K) := by
              rw [Matrix.sub_mul, Matrix.mul_assoc X B K]; abel
        _ = -(X * Bbreve + (2 : ℝ) • (Cbreveᵀ * Dbreve)) := by rw [hBK, hCD_mid]; abel
    rw [hinner, smul_neg, neg_neg, smul_add, smul_smul]; norm_num
  · have hKDK : Kᵀ * (D + Dᵀ) * K = (2 : ℝ) • ((1 : Matrix m m ℝ) - Dbreveᵀ * Dbreve) := by
      rw [hDD]
      calc Kᵀ * ((2 : ℝ) • K⁻¹ + (2 : ℝ) • (K⁻¹)ᵀ - (2 : ℝ) • (1 : Matrix m m ℝ)) * K
          = (2 : ℝ) • ((Kᵀ * K⁻¹) * K) + (2 : ℝ) • ((Kᵀ * (K⁻¹)ᵀ) * K) -
              (2 : ℝ) • (Kᵀ * K) := by
              simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
                Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_assoc]
        _ = (2 : ℝ) • Kᵀ + (2 : ℝ) • K - (2 : ℝ) • (Kᵀ * K) := by
              rw [hKiK_T, Matrix.one_mul, Matrix.mul_assoc Kᵀ K⁻¹ K, hKiK, Matrix.mul_one]
        _ = (2 : ℝ) • ((1 : Matrix m m ℝ) - Dbreveᵀ * Dbreve) := by
              rw [show Kᵀ = (1 : Matrix m m ℝ) - Dbreveᵀ by
                rw [Matrix.transpose_sub, Matrix.transpose_one],
                show K = (1 : Matrix m m ℝ) - Dbreve from rfl]
              simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, smul_sub]
              abel
    have hMM : (M * K)ᵀ * (M * K) = Kᵀ * (Mᵀ * M) * K := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [half_transpose_mul, hMM, ← h22, hKDK, smul_smul]; norm_num

/-- Hurwitz stability is preserved by the Cayley/Möbius state-space transformation whenever
`I_m - Dbreve` and `I_m - Ğ(s)` on `0 ≤ Re s` are invertible. -/
theorem isHurwitzStable_cayleyTransform_of_isUnit {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {Abreve : Matrix n n ℝ} (hAbreve : Abreve.IsHurwitzStable)
    {Bbreve : Matrix n m ℝ} {Cbreve : Matrix m n ℝ} {Dbreve : Matrix m m ℝ}
    (hK : IsUnit ((1 : Matrix m m ℝ) - Dbreve))
    (hu : ∀ s : ℂ, 0 ≤ s.re →
      IsUnit ((1 : Matrix m m ℂ) - transferFun Abreve Bbreve Cbreve Dbreve s)) :
    (Abreve + Bbreve * ((1 : Matrix m m ℝ) - Dbreve)⁻¹ * Cbreve).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hAv
  by_contra hz_not; push Not at hz_not
  have hunit :=
    (transferFun_cayleyTransform_eq hAbreve Bbreve Cbreve Dbreve hK hz_not (hu z hz_not)).1
  apply hv
  refine Matrix.eq_zero_of_mulVec_eq_zero ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero ?_
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  simpa [Complex.coe_algebraMap] using sub_eq_zero.mpr hAv.symm

/-- The Cayley/Möbius state-space realization of a bounded-real system with `I_m - Dbreve` and
`I_m - Ğ(s)` invertible on `0 ≤ Re s` is positive real. -/
theorem isPositiveReal_cayleyTransform_of_isUnit {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {Abreve : Matrix n n ℝ} (hAbreve : Abreve.IsHurwitzStable)
    {Bbreve : Matrix n m ℝ} {Cbreve : Matrix m n ℝ} {Dbreve : Matrix m m ℝ}
    (hK : IsUnit ((1 : Matrix m m ℝ) - Dbreve))
    (hbr : IsBoundedReal Abreve Bbreve Cbreve Dbreve)
    (hu : ∀ s : ℂ, 0 ≤ s.re →
      IsUnit ((1 : Matrix m m ℂ) - transferFun Abreve Bbreve Cbreve Dbreve s)) :
    let K := (1 : Matrix m m ℝ) - Dbreve
    IsPositiveReal (Abreve + Bbreve * K⁻¹ * Cbreve) (Bbreve * K⁻¹)
      ((2 : ℝ) • (K⁻¹ * Cbreve)) (K⁻¹ * (1 + Dbreve)) := by
  intro K
  rw [isPositiveReal_iff]
  intro ω
  have hu_pos := hu (I * (ω : ℂ)) (by simp)
  have hu_neg := hu (-(I * (ω : ℂ))) (by simp)
  rw [popovFun_def,
    (transferFun_cayleyTransform_eq hAbreve Bbreve Cbreve Dbreve hK (by simp) hu_pos).2,
    (transferFun_cayleyTransform_eq hAbreve Bbreve Cbreve Dbreve hK (by simp) hu_neg).2]
  have hsym := transferFun_transpose_neg_imag_eq_conjTranspose Abreve Bbreve Cbreve Dbreve ω
  have hpsd : ((1 : Matrix m m ℂ) -
      (transferFun Abreve Bbreve Cbreve Dbreve (-(I * (ω : ℂ))))ᵀ *
        transferFun Abreve Bbreve Cbreve Dbreve (I * (ω : ℂ))).PosSemidef := by
    have h := (isBoundedReal_def Abreve Bbreve Cbreve Dbreve ▸ hbr) ω
    rwa [boundedRealFun_def] at h
  exact posSemidef_moebius_popov_of_boundedReal (transferFun Abreve Bbreve Cbreve Dbreve)
    hsym hu_pos hpsd

end CayleyStateSpaceRealization

/-! ### 4. Contraction Scaling Limit and General MIMO Bounded Real Lemma -/

section BoundedRealKYPTheorem

private lemma continuous_exp_smul_real {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  open scoped Matrix.Norms.L2Operator in
  have hcont : Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  open scoped Matrix.Norms.L2Operator in
  exact ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap).continuous.comp hcont

private lemma exists_steering_trajectory {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hctrl : A.IsControllable B) (x₀ : n → ℝ) :
    ∃ (x : ℝ → n → ℝ) (u : ℝ → m → ℝ),
      Continuous u ∧ (∀ t : ℝ, HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t) ∧
      x 0 = 0 ∧ x 1 = x₀ := by
  set Wc : Matrix n n ℝ := Matrix.continuousControllabilityGramian A B 1
  have hWc_det : IsUnit Wc.det :=
    isUnit_iff_ne_zero.mpr (hctrl.posDef_continuousControllabilityGramian zero_lt_one).det_pos.ne'
  set w₀ : n → ℝ := Wc⁻¹ *ᵥ x₀
  let u : ℝ → m → ℝ := fun s ↦ Bᵀ *ᵥ (NormedSpace.exp ((1 - s) • Aᵀ) *ᵥ w₀)
  have hu_cont : Continuous u :=
    continuous_const.matrix_mulVec
      (((continuous_exp_smul_real Aᵀ).comp (continuous_const.sub continuous_id)).matrix_mulVec
        continuous_const)
  rcases isLTITrajectory_iff.mp
    (duhamelState_isLTITrajectory A B (0 : Matrix m n ℝ) (0 : Matrix m m ℝ) 0 hu_cont) with
    ⟨_, hx_deriv, _⟩
  refine ⟨duhamelState A B 0 u, u, hu_cont, hx_deriv, duhamelState_zero A B 0 u, ?_⟩
  let g : ℝ → n → ℝ := fun s ↦ NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u s)
  have hg_cont : Continuous g :=
    ((continuous_exp_smul_real A).comp continuous_neg).matrix_mulVec
      (continuous_const.matrix_mulVec hu_cont)
  have hcomm : NormedSpace.exp ((1 : ℝ) • A) *ᵥ ∫ s in (0 : ℝ)..1, g s =
      ∫ s in (0 : ℝ)..1, NormedSpace.exp ((1 : ℝ) • A) *ᵥ g s :=
    ((NormedSpace.exp ((1 : ℝ) • A)).mulVecLin.toContinuousLinearMap.intervalIntegral_comp_comm
      (hg_cont.intervalIntegrable 0 1)).symm
  have hint_eq : (∫ s in (0 : ℝ)..1, NormedSpace.exp ((1 : ℝ) • A) *ᵥ g s) =
      ∫ v in (0 : ℝ)..1,
        (NormedSpace.exp (v • A) * (B * Bᵀ) * NormedSpace.exp (v • Aᵀ)) *ᵥ w₀ := by
    have hcongr : (∫ s in (0 : ℝ)..1, NormedSpace.exp ((1 : ℝ) • A) *ᵥ g s) =
        ∫ s in (0 : ℝ)..1,
          (NormedSpace.exp ((1 - s) • A) * (B * Bᵀ) * NormedSpace.exp ((1 - s) • Aᵀ)) *ᵥ w₀ := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have hexp : NormedSpace.exp ((1 : ℝ) • A) * NormedSpace.exp ((-s) • A) =
          NormedSpace.exp ((1 - s) • A) := by
        open scoped Matrix.Norms.L2Operator in
        rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left 1).smul_right (-s)),
          ← add_smul, ← sub_eq_add_neg]
      dsimp only [g, u]
      rw [Matrix.mulVec_mulVec, hexp, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
    rw [hcongr]
    simpa using intervalIntegral.integral_comp_sub_left
      (fun v : ℝ ↦ (NormedSpace.exp (v • A) * (B * Bᵀ) * NormedSpace.exp (v • Aᵀ)) *ᵥ w₀)
      (1 : ℝ) (a := 0) (b := 1)
  have hWc_mul : (∫ v in (0 : ℝ)..1,
      (NormedSpace.exp (v • A) * (B * Bᵀ) * NormedSpace.exp (v • Aᵀ)) *ᵥ w₀) = Wc *ᵥ w₀ := by
    open scoped Matrix.Norms.L2Operator in
    let L : Matrix n n ℝ →L[ℝ] (n → ℝ) :=
      { toFun := fun M ↦ M *ᵥ w₀
        map_add' := fun M N ↦ Matrix.add_mulVec M N w₀
        map_smul' := fun c M ↦ Matrix.smul_mulVec c M w₀
        cont := continuous_id.matrix_mulVec continuous_const }
    open scoped Matrix.Norms.L2Operator in
    have hcont_mat : Continuous fun v : ℝ ↦
        NormedSpace.exp (v • A) * (B * Bᵀ) * NormedSpace.exp (v • Aᵀ) :=
      ((continuous_exp_smul_real A).mul continuous_const).mul (continuous_exp_smul_real Aᵀ)
    open scoped Matrix.Norms.L2Operator in
    simpa [Wc, Matrix.continuousControllabilityGramian_def, L] using
      L.intervalIntegral_comp_comm (hcont_mat.intervalIntegrable 0 1)
  rw [duhamelState_def, zero_add, hcomm, hint_eq, hWc_mul]
  dsimp only [w₀]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Wc hWc_det, Matrix.one_mulVec]

private lemma mulVec_dotProduct_mulVec {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    (P : Matrix p q ℝ) (Q : Matrix p r ℝ) (x : q → ℝ) (y : r → ℝ) :
    (P *ᵥ x) ⬝ᵥ (Q *ᵥ y) = x ⬝ᵥ ((Pᵀ * Q) *ᵥ y) := by
  symm; rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private lemma diag_le_of_isBoundedRealLureSolution {n m k : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype k] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {C : Matrix m n ℝ} {D : Matrix m m ℝ} {X : Matrix n n ℝ} {L : Matrix k n ℝ}
    {M : Matrix k m ℝ} (hBR : IsBoundedRealLureSolution A B C D X L M)
    {x : ℝ → n → ℝ} {u : ℝ → m → ℝ} (hu_cont : Continuous u)
    (hx_deriv : ∀ t : ℝ, HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t)
    (hx0 : x 0 = 0) {i : n} (hx1 : x 1 = Pi.single i (1 : ℝ)) :
    X i i ≤ ∫ τ in (0 : ℝ)..1, u τ ⬝ᵥ u τ := by
  rcases isBoundedRealLureSolution_iff.mp hBR with ⟨hX_psd, h11, h12, h22⟩
  have hX_symm : X.IsSymm := hX_psd.isHermitian.isSymm
  have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun t ↦ (hx_deriv t).continuousAt
  have hf'_cont : Continuous fun τ ↦ x τ ⬝ᵥ (X *ᵥ (A *ᵥ x τ + B *ᵥ u τ)) :=
    hx_cont.dotProduct (continuous_const.matrix_mulVec
      ((continuous_const.matrix_mulVec hx_cont).add (continuous_const.matrix_mulVec hu_cont)))
  have hle_int : (1 / 2 : ℝ) * (x 1 ⬝ᵥ (X *ᵥ x 1)) - (1 / 2 : ℝ) * (x 0 ⬝ᵥ (X *ᵥ x 0)) ≤
      ∫ τ in (0 : ℝ)..1, (1 / 2 : ℝ) * (u τ ⬝ᵥ u τ) := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ Matrix.hasDerivAt_half_dotProduct_mulVec
        (Matrix.isHermitian_iff_isSymm.mpr hX_symm) (hx_deriv τ))
      (hf'_cont.intervalIntegrable 0 1)]
    refine intervalIntegral.integral_mono_on zero_le_one (hf'_cont.intervalIntegrable 0 1)
      (((hu_cont.dotProduct hu_cont).const_mul (1 / 2 : ℝ)).intervalIntegrable 0 1) fun τ _ ↦ ?_
    set xτ := x τ; set uτ := u τ
    have hAx : xτ ⬝ᵥ ((Aᵀ * X) *ᵥ xτ) = xτ ⬝ᵥ (X *ᵥ (A *ᵥ xτ)) := by
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct_mulVec,
        ← mulVec_transpose, hX_symm.eq, dotProduct_comm]
    have hXAx : xτ ⬝ᵥ ((X * A) *ᵥ xτ) = xτ ⬝ᵥ (X *ᵥ (A *ᵥ xτ)) := by rw [Matrix.mulVec_mulVec]
    have hXBu : xτ ⬝ᵥ ((X * B) *ᵥ uτ) = xτ ⬝ᵥ (X *ᵥ (B *ᵥ uτ)) := by rw [Matrix.mulVec_mulVec]
    have hDC : (D *ᵥ uτ) ⬝ᵥ (C *ᵥ xτ) = xτ ⬝ᵥ ((Cᵀ * D) *ᵥ uτ) := by
      rw [dotProduct_comm, mulVec_dotProduct_mulVec]
    have hML : (M *ᵥ uτ) ⬝ᵥ (L *ᵥ xτ) = xτ ⬝ᵥ ((Lᵀ * M) *ᵥ uτ) := by
      rw [dotProduct_comm, mulVec_dotProduct_mulVec]
    have heq11 : xτ ⬝ᵥ ((Lᵀ * L) *ᵥ xτ) =
        -(2 * (xτ ⬝ᵥ (X *ᵥ (A *ᵥ xτ))) + xτ ⬝ᵥ ((Cᵀ * C) *ᵥ xτ)) := by
      have h := congrArg (fun N ↦ xτ ⬝ᵥ (N *ᵥ xτ)) h11
      simp only [Matrix.add_mulVec, Matrix.neg_mulVec, dotProduct_add, dotProduct_neg,
        hAx, hXAx] at h; linarith
    have heq12 : xτ ⬝ᵥ ((Lᵀ * M) *ᵥ uτ) =
        -(xτ ⬝ᵥ (X *ᵥ (B *ᵥ uτ)) + xτ ⬝ᵥ ((Cᵀ * D) *ᵥ uτ)) := by
      have h := congrArg (fun N ↦ xτ ⬝ᵥ (N *ᵥ uτ)) h12
      simp only [Matrix.add_mulVec, Matrix.neg_mulVec, dotProduct_add, dotProduct_neg, hXBu] at h
      linarith
    have heq22 : uτ ⬝ᵥ ((Mᵀ * M) *ᵥ uτ) = uτ ⬝ᵥ uτ - uτ ⬝ᵥ ((Dᵀ * D) *ᵥ uτ) := by
      have h := congrArg (fun N ↦ uτ ⬝ᵥ (N *ᵥ uτ)) h22
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at h; exact h.symm
    have hid : 2 * (xτ ⬝ᵥ (X *ᵥ (A *ᵥ xτ + B *ᵥ uτ))) =
        uτ ⬝ᵥ uτ - (C *ᵥ xτ + D *ᵥ uτ) ⬝ᵥ (C *ᵥ xτ + D *ᵥ uτ) -
          (L *ᵥ xτ + M *ᵥ uτ) ⬝ᵥ (L *ᵥ xτ + M *ᵥ uτ) := by
      rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, dotProduct_add, dotProduct_add,
        add_dotProduct, dotProduct_add, dotProduct_add, mulVec_dotProduct_mulVec C C,
        mulVec_dotProduct_mulVec C D, hDC, mulVec_dotProduct_mulVec D D,
        mulVec_dotProduct_mulVec L L, mulVec_dotProduct_mulVec L M, hML,
        mulVec_dotProduct_mulVec M M, heq11, heq12, heq22]; ring
    have hnn1 : 0 ≤ (C *ᵥ xτ + D *ᵥ uτ) ⬝ᵥ (C *ᵥ xτ + D *ᵥ uτ) :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hnn2 : 0 ≤ (L *ᵥ xτ + M *ᵥ uτ) ⬝ᵥ (L *ᵥ xτ + M *ᵥ uτ) :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    linarith
  have hsing : Pi.single i (1 : ℝ) ⬝ᵥ (X *ᵥ Pi.single i (1 : ℝ)) = X i i := by
    simp [dotProduct, mulVec, Pi.single_apply]
  rw [hx0, hx1, Matrix.mulVec_zero, dotProduct_zero, mul_zero, sub_zero, hsing,
    intervalIntegral.integral_const_mul] at hle_int
  linarith

private lemma abs_entry_le_of_posSemidef {n : Type*} [Finite n]
    {P : Matrix n n ℝ} (hP : P.PosSemidef) (i j : n) : |P i j| ≤ (P i i + P j j) / 2 := by
  classical
  cases nonempty_fintype n
  have hsym : P j i = P i j := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hP.isHermitian.isSymm.eq i) j
  have hquad : ∀ a b : ℝ,
      (a • Pi.single i (1 : ℝ) + b • Pi.single j (1 : ℝ)) ⬝ᵥ
        (P *ᵥ (a • Pi.single i (1 : ℝ) + b • Pi.single j (1 : ℝ))) =
      a ^ 2 * P i i + 2 * a * b * P i j + b ^ 2 * P j j := fun a b ↦ by
    have hsing : ∀ r s : n, Pi.single r (1 : ℝ) ⬝ᵥ (P *ᵥ Pi.single s (1 : ℝ)) = P r s :=
      fun _ _ ↦ by simp [dotProduct, mulVec, Pi.single_apply]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hsing, hsym]; ring
  have hp1 : 0 ≤ P i i + 2 * P i j + P j j := by
    have h := hP.dotProduct_mulVec_nonneg ((1 : ℝ) • Pi.single i (1 : ℝ) +
      (1 : ℝ) • Pi.single j (1 : ℝ))
    rw [star_trivial, hquad 1 1] at h; linarith
  have hm1 : 0 ≤ P i i - 2 * P i j + P j j := by
    have h := hP.dotProduct_mulVec_nonneg ((1 : ℝ) • Pi.single i (1 : ℝ) +
      (-1 : ℝ) • Pi.single j (1 : ℝ))
    rw [star_trivial, hquad 1 (-1)] at h; linarith
  rw [abs_le]; constructor <;> linarith

private lemma boundedRealKypMatrix_isSymm {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ)
    {X : Matrix n n ℝ} (hX : X.IsSymm) :
    (boundedRealKypMatrix A B C D X).IsSymm := by
  rw [boundedRealKypMatrix_def, Matrix.IsSymm, Matrix.fromBlocks_transpose]
  congr 1
  · rw [Matrix.transpose_sub, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_neg, Matrix.transpose_transpose, Matrix.transpose_mul,
      Matrix.transpose_transpose, hX.eq, Matrix.mul_neg, Matrix.neg_mul]; abel
  · rw [Matrix.transpose_sub, Matrix.neg_mul, Matrix.transpose_neg, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose, hX.eq,
      Matrix.neg_mul]
  · rw [Matrix.transpose_sub, Matrix.neg_mul, Matrix.transpose_neg, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hX.eq, Matrix.neg_mul]
  · rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose]

private lemma boundedRealKypMatrix_posSemidef_of_isBoundedRealLureSolution {n m k : Type*}
    [Fintype n] [Fintype m] [DecidableEq m] [Fintype k]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {X : Matrix n n ℝ} {L : Matrix k n ℝ} {M : Matrix k m ℝ}
    (hBR : IsBoundedRealLureSolution A B C D X L M) :
    (boundedRealKypMatrix A B C D X).PosSemidef := by
  rcases isBoundedRealLureSolution_iff.mp hBR with ⟨hX, h11, h12, h22⟩
  set F : Matrix k (n ⊕ m) ℝ := Matrix.fromCols L M
  have h21 : Bᵀ * X + Dᵀ * C = -(Mᵀ * L) := by
    simpa [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_neg,
      hX.isHermitian.isSymm.eq] using congrArg Matrix.transpose h12
  have hW_eq : boundedRealKypMatrix A B C D X = Fᴴ * F := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, boundedRealKypMatrix_def]
    have hFF : Fᵀ * F = Matrix.fromBlocks (Lᵀ * L) (Lᵀ * M) (Mᵀ * L) (Mᵀ * M) := by
      ext (a | a) (b | b) <;> simp [F, Matrix.mul_apply]
    rw [hFF]
    congr 1
    · rw [show -Aᵀ * X - X * A - Cᵀ * C = -(Aᵀ * X + X * A + Cᵀ * C) from by
        rw [Matrix.neg_mul]; abel, h11, neg_neg]
    · rw [show -X * B - Cᵀ * D = -(X * B + Cᵀ * D) from by
        rw [Matrix.neg_mul]; abel, h12, neg_neg]
    · rw [show -Bᵀ * X - Dᵀ * C = -(Bᵀ * X + Dᵀ * C) from by
        rw [Matrix.neg_mul]; abel, h21, neg_neg]
  rw [hW_eq]; exact Matrix.posSemidef_conjTranspose_mul_self F

private lemma continuous_boundedRealKypMatrix_quad {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ)
    (v : n ⊕ m → ℝ) :
    Continuous fun p : ℝ × Matrix n n ℝ ↦
      v ⬝ᵥ (boundedRealKypMatrix A B (p.1 • C) (p.1 • D) p.2 *ᵥ v) := by
  have hW_cont : Continuous fun p : ℝ × Matrix n n ℝ ↦
      boundedRealKypMatrix A B (p.1 • C) (p.1 • D) p.2 := by
    refine continuous_matrix ?_
    rintro (a | a) (b | b)
    · simp only [boundedRealKypMatrix_def, Matrix.fromBlocks_apply₁₁]
      exact (((continuous_const.matrix_mul continuous_snd).sub
        (continuous_snd.matrix_mul continuous_const)).sub
        ((continuous_fst.smul continuous_const).matrix_transpose.matrix_mul
          (continuous_fst.smul continuous_const))).matrix_elem a b
    · simp only [boundedRealKypMatrix_def, Matrix.fromBlocks_apply₁₂]
      exact ((continuous_snd.neg.matrix_mul continuous_const).sub
        ((continuous_fst.smul continuous_const).matrix_transpose.matrix_mul
          (continuous_fst.smul continuous_const))).matrix_elem a b
    · simp only [boundedRealKypMatrix_def, Matrix.fromBlocks_apply₂₁]
      exact ((continuous_const.matrix_mul continuous_snd).sub
        ((continuous_fst.smul continuous_const).matrix_transpose.matrix_mul
          (continuous_fst.smul continuous_const))).matrix_elem a b
    · simp only [boundedRealKypMatrix_def, Matrix.fromBlocks_apply₂₂]
      exact (continuous_const.sub
        ((continuous_fst.smul continuous_const).matrix_transpose.matrix_mul
          (continuous_fst.smul continuous_const))).matrix_elem a b
  exact continuous_const.dotProduct (hW_cont.matrix_mulVec continuous_const)

/-- **General MIMO Bounded Real Lemma** (Section 3): for any minimal, Hurwitz-stable,
bounded-real LTI system `(A, B, C, D)`, there exist `X ≥ 0`, `L`, and `M` solving the
bounded-real Lur'e equations. -/
theorem exists_isBoundedRealLureSolution {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) {B : Matrix n m ℝ} {C : Matrix m n ℝ}
    (hmin : IsMinimal A B C) (D : Matrix m m ℝ) (hbr : IsBoundedReal A B C D) :
    ∃ (X : Matrix n n ℝ) (L : Matrix (n ⊕ m) n ℝ) (M : Matrix (n ⊕ m) m ℝ),
      IsBoundedRealLureSolution A B C D X L M := by
  by_cases hm : Nonempty m
  · have himag_le1 : ∀ ω : ℝ, l2OpNorm (transferFun A B C D (I * (ω : ℂ))) ≤ 1 := fun ω ↦ by
      have hpsd := (isBoundedReal_def A B C D ▸ hbr) ω
      rw [boundedRealFun_def, transferFun_transpose_neg_imag_eq_conjTranspose] at hpsd
      exact l2OpNorm_le_one_of_one_sub_conjTranspose_mul_posSemidef hpsd
    have hrhp_le1 := l2OpNorm_transferFun_le_of_forall_imag_le hA B C D himag_le1
    let r : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) / ((k : ℝ) + 2)
    have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ by dsimp only [r]; positivity
    have hr_lt1 : ∀ k : ℕ, r k < 1 := fun k ↦ (div_lt_one (by positivity)).mpr (by linarith)
    have hex_k : ∀ k : ℕ, ∃ (Xk : Matrix n n ℝ) (Lk : Matrix (n ⊕ m) n ℝ)
        (Mk : Matrix (n ⊕ m) m ℝ),
        IsBoundedRealLureSolution A B (r k • C) (r k • D) Xk Lk Mk := fun k ↦ by
      set Ck := r k • C; set Dk := r k • D
      have hobs_k : A.IsObservable Ck := by
        rw [Matrix.isObservable_iff_forall_eq_zero]
        intro x hx
        refine Matrix.isObservable_iff_forall_eq_zero.mp (isMinimal_iff.mp hmin).2 x fun j ↦ ?_
        have hj := hx j; dsimp only [Ck] at hj
        rw [Matrix.smul_mul, Matrix.smul_mulVec, smul_eq_zero] at hj
        exact hj.resolve_left (hr_pos k).ne'
      have hbd_k : ∀ s : ℂ, 0 ≤ s.re → l2OpNorm (transferFun A B Ck Dk s) ≤ r k := by
        intro s hs
        have htf : transferFun A B Ck Dk s = (r k : ℂ) • transferFun A B C D s := by
          rw [transferFun_eq, transferFun_eq, show Ck.map Complex.ofReal = (r k : ℂ) •
            C.map Complex.ofReal by ext i j; simp [Ck],
            show Dk.map Complex.ofReal = (r k : ℂ) • D.map Complex.ofReal by ext i j; simp [Dk],
            Matrix.smul_mul, Matrix.smul_mul, smul_add]
        open scoped Matrix.Norms.L2Operator in
        calc l2OpNorm (transferFun A B Ck Dk s)
            = ‖(r k : ℂ) • transferFun A B C D s‖ := by rw [l2OpNorm_def, htf]
          _ = r k * l2OpNorm (transferFun A B C D s) := by
                rw [norm_smul, l2OpNorm_def, Complex.norm_real,
                  Real.norm_of_nonneg (hr_pos k).le]
          _ ≤ r k * 1 := mul_le_mul_of_nonneg_left (hrhp_le1 s hs) (hr_pos k).le
          _ = r k := mul_one _
      have hK := isUnit_one_sub_of_l2OpNorm_map_lt_one
        ((l2OpNorm_map_ofReal_le_of_forall_imag_le hA B Ck Dk
          (fun ω ↦ hbd_k (I * (ω : ℂ)) (by simp))).trans_lt (hr_lt1 k))
      obtain ⟨Xhat, hXhat_pd, hkyp_hat⟩ := exists_posDef_kypMatrix_posSemidef_of_isPositiveReal
        (isHurwitzStable_cayleyTransform hA B Ck Dk (hr_lt1 k) hbd_k)
        (isMinimal_cayleyTransform (isMinimal_iff.mpr ⟨(isMinimal_iff.mp hmin).1, hobs_k⟩) hK) _
        (isPositiveReal_cayleyTransform hA B Ck Dk (hr_lt1 k) hbd_k)
      obtain ⟨Lhat, Mhat, hlure_hat⟩ :=
        (exists_isLureSolution_iff_kypMatrix_posSemidef hXhat_pd).mpr hkyp_hat
      exact ⟨_, _, _, isBoundedRealLureSolution_of_isLureSolution_cayleyTransform hK hlure_hat⟩
    choose Xk Lk Mk hBRk using hex_k
    have hdiag_bound : ∀ i : n, ∃ Bnd : ℝ, ∀ k : ℕ, Xk k i i ≤ Bnd := fun i ↦ by
      obtain ⟨x, u, hu_cont, hx_deriv, hx0, hx1⟩ :=
        exists_steering_trajectory (isMinimal_iff.mp hmin).1 (Pi.single i (1 : ℝ))
      exact ⟨∫ τ in (0 : ℝ)..1, u τ ⬝ᵥ u τ, fun k ↦
        diag_le_of_isBoundedRealLureSolution (hBRk k) hu_cont hx_deriv hx0 hx1⟩
    choose Bnd hBnd using hdiag_bound
    set R : ℝ := ∑ i : n, max (Bnd i) 0
    have hBnd_le_R : ∀ i : n, Bnd i ≤ R := fun i ↦
      (le_max_left (Bnd i) 0).trans (Finset.single_le_sum (fun j _ ↦ le_max_right (Bnd j) 0)
        (Finset.mem_univ i))
    let K₀ : Set (n → n → ℝ) := Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc (-R) R
    have hXk_mem : ∀ k : ℕ, (fun i j ↦ Xk k i j) ∈ K₀ := fun k i _ j _ ↦ by
      rw [Set.mem_Icc, ← abs_le]
      have habs := abs_entry_le_of_posSemidef (isBoundedRealLureSolution_iff.mp (hBRk k)).1 i j
      linarith [(hBnd i k).trans (hBnd_le_R i), (hBnd j k).trans (hBnd_le_R j)]
    obtain ⟨X₀, _, φ, hφ_mono, hφ_lim₀⟩ :=
      (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).tendsto_subseq hXk_mem
    let X : Matrix n n ℝ := Matrix.of X₀
    have hφ_lim : Tendsto (Xk ∘ φ) atTop (𝓝 X) :=
      (continuous_id.matrixOf).continuousAt.tendsto.comp hφ_lim₀
    have hX_symm : X.IsSymm := by
      ext i j
      have h1 : Tendsto (fun k ↦ Xk (φ k) j i) atTop (𝓝 (X j i)) :=
        (continuous_id.matrix_elem j i).continuousAt.tendsto.comp hφ_lim
      have h2 : Tendsto (fun k ↦ Xk (φ k) i j) atTop (𝓝 (X i j)) :=
        (continuous_id.matrix_elem i j).continuousAt.tendsto.comp hφ_lim
      rw [show (fun k ↦ Xk (φ k) j i) = (fun k ↦ Xk (φ k) i j) from
        funext fun k ↦ (isBoundedRealLureSolution_iff.mp (hBRk (φ k))).1.isHermitian.isSymm.apply
          i j] at h1
      exact tendsto_nhds_unique h1 h2
    have hX_psd : X.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨Matrix.isHermitian_iff_isSymm.mpr hX_symm, fun v ↦ ?_⟩
      rw [star_trivial]
      exact ge_of_tendsto ((continuous_const.dotProduct
        (continuous_id.matrix_mulVec continuous_const)).continuousAt.tendsto.comp hφ_lim)
        (Eventually.of_forall fun k ↦ by
          simpa [star_trivial] using
            (isBoundedRealLureSolution_iff.mp (hBRk (φ k))).1.dotProduct_mulVec_nonneg v)
    have hr_lim : Tendsto (fun k ↦ r (φ k)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun k ↦ (1 : ℝ) / ((φ k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 2
          (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop))
      rw [show (fun k ↦ r (φ k)) = fun k ↦ 1 - (1 : ℝ) / ((φ k : ℝ) + 2) from funext fun k ↦ by
        dsimp only [r]; have hne : (φ k : ℝ) + 2 ≠ 0 := by positivity
        field_simp [hne]; ring]
      simpa using tendsto_const_nhds.sub hinv
    have hW_psd : (boundedRealKypMatrix A B C D X).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨Matrix.isHermitian_iff_isSymm.mpr
        (boundedRealKypMatrix_isSymm A B C D hX_symm), fun v ↦ ?_⟩
      rw [star_trivial]
      have hlim0 := (continuous_boundedRealKypMatrix_quad A B C D v).continuousAt.tendsto.comp
        (hr_lim.prodMk_nhds hφ_lim)
      have hlim : Tendsto (fun k ↦ v ⬝ᵥ
          (boundedRealKypMatrix A B (r (φ k) • C) (r (φ k) • D) (Xk (φ k)) *ᵥ v))
          atTop (𝓝 (v ⬝ᵥ (boundedRealKypMatrix A B C D X *ᵥ v))) := by
        simpa only [Function.comp_def, one_smul] using hlim0
      exact ge_of_tendsto hlim (Eventually.of_forall fun k ↦ by
        simpa [star_trivial] using
          (boundedRealKypMatrix_posSemidef_of_isBoundedRealLureSolution
            (hBRk (φ k))).dotProduct_mulVec_nonneg v)
    obtain ⟨F, hF⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hW_psd
    let L : Matrix (n ⊕ m) n ℝ := Matrix.of fun a i ↦ F a (Sum.inl i)
    let M : Matrix (n ⊕ m) m ℝ := Matrix.of fun a j ↦ F a (Sum.inr j)
    refine ⟨X, L, M, isBoundedRealLureSolution_iff.mpr ⟨hX_psd, ?_, ?_, ?_⟩⟩
    · ext i j
      have hLL : (Lᵀ * L) i j = (Fᴴ * F) (Sum.inl i) (Sum.inl j) := by simp [L, Matrix.mul_apply]
      rw [Matrix.neg_apply, hLL, ← hF]; simp [boundedRealKypMatrix_def]; ring
    · ext i j
      have hLM : (Lᵀ * M) i j = (Fᴴ * F) (Sum.inl i) (Sum.inr j) := by
        simp [L, M, Matrix.mul_apply]
      rw [Matrix.neg_apply, hLM, ← hF]; simp [boundedRealKypMatrix_def]; ring
    · ext i j
      have hMM : (Mᵀ * M) i j = (Fᴴ * F) (Sum.inr i) (Sum.inr j) := by simp [M, Matrix.mul_apply]
      rw [hMM, ← hF]; simp [boundedRealKypMatrix_def]
  · have : IsEmpty m := not_nonempty_iff.mp hm
    refine ⟨0, 0, 0, isBoundedRealLureSolution_iff.mpr ⟨Matrix.PosSemidef.zero, ?_, ?_, ?_⟩⟩
    · ext i j; simp [Matrix.mul_apply]
    · ext i j; exact absurd ⟨j⟩ hm
    · ext i j; exact absurd ⟨i⟩ hm

/-- **Observability forces positive definiteness of bounded-real Lur'e solutions**: if `A` is
Hurwitz stable, `(A, C)` is observable, and `(X, L, M)` solves the bounded-real Lur'e equations,
then `X` is positive definite. -/
theorem posDef_of_isBoundedRealLureSolution_of_isObservable {n m k : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype k]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) {B : Matrix n m ℝ} {C : Matrix m n ℝ}
    (hobs : A.IsObservable C) {D : Matrix m m ℝ} {X : Matrix n n ℝ}
    {L : Matrix k n ℝ} {M : Matrix k m ℝ}
    (hBR : IsBoundedRealLureSolution A B C D X L M) :
    X.PosDef := by
  rcases isBoundedRealLureSolution_iff.mp hBR with ⟨hX_psd, h11, _, _⟩
  have hlyap : -(Aᵀ * X + X * A) - Cᵀ * C = Lᵀ * L := by
    rw [show -(Aᵀ * X + X * A) - Cᵀ * C = -(Aᵀ * X + X * A + Cᵀ * C) by abel, h11, neg_neg]
  have hlyap_psd : (-(Aᵀ * X + X * A) - Cᵀ * C).PosSemidef := by
    rw [hlyap]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self L
  exact Matrix.posDef_of_isHurwitzStable_of_posSemidef_lyapunov_of_isObservable
    hA hX_psd hlyap_psd hobs

/-- **General MIMO Bounded Real Lemma (positive definite storage)**: for any minimal,
Hurwitz-stable, bounded-real LTI system `(A, B, C, D)`, there exist `X > 0`, `L`, and `M` solving
the bounded-real Lur'e equations. -/
theorem exists_posDef_isBoundedRealLureSolution {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) {B : Matrix n m ℝ} {C : Matrix m n ℝ}
    (hmin : IsMinimal A B C) (D : Matrix m m ℝ) (hbr : IsBoundedReal A B C D) :
    ∃ (X : Matrix n n ℝ) (L : Matrix (n ⊕ m) n ℝ) (M : Matrix (n ⊕ m) m ℝ),
      X.PosDef ∧ IsBoundedRealLureSolution A B C D X L M := by
  obtain ⟨X, L, M, hBR⟩ := exists_isBoundedRealLureSolution hA hmin D hbr
  exact ⟨X, L, M,
    posDef_of_isBoundedRealLureSolution_of_isObservable hA (isMinimal_iff.mp hmin).2 hBR, hBR⟩

end BoundedRealKYPTheorem

end Papers.arxiv_2103_13194
