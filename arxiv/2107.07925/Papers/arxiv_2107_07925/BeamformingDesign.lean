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

public import PaperLib.Analysis.Complex.WirtingerGradient
public import Papers.arxiv_2107_07925.AsymptoticScaling

import Mathlib.Analysis.Calculus.FDeriv.Add
import TauCeti.Analysis.Calculus.FDeriv.OfReal

/-!
# Statistical-CSI RIS Phase-Shift Beamforming Design via Projected Gradient Ascent

Formalization of the statistical-CSI sum-rate maximization problem, Rayleigh-quotient
reformulation, exact conjugate Wirtinger gradient (Lemma 1), and unit-circle projected gradient
ascent update with strict local ascent from Zhi, Pan, Ren, and Wang (`arXiv:2107.07925v2`,
Section III).

## Main declarations

* `Papers.arxiv_2107_07925.IsUnitModulusPhaseVec`,
  `Papers.arxiv_2107_07925.isUnitModulusPhaseVec_iff_phaseShiftMatrixOfVec`,
  `Papers.arxiv_2107_07925.dotProduct_star_self_of_isUnitModulusPhaseVec`,
  `Papers.arxiv_2107_07925.sumRateObjective`: unit-modulus RIS phase-shift constraint and
  statistical-CSI multi-user sum-rate objective (Problem (28)).
* `Papers.arxiv_2107_07925.beamformingMatrixB`,
  `Papers.arxiv_2107_07925.beamformingVecS`,
  `Papers.arxiv_2107_07925.beamformingMatrixA`,
  `Papers.arxiv_2107_07925.posSemidef_beamformingMatrixB`,
  `Papers.arxiv_2107_07925.posDef_beamformingMatrixB`,
  `Papers.arxiv_2107_07925.posDef_beamformingMatrixA`: auxiliary Hermitian matrices `B`, `A_k`,
  and row vectors `s_k` from Eqs. (30)–(31), together with their global positive definiteness on
  `ℂ^N`.
* `Papers.arxiv_2107_07925.inv_lambdaPlusRankOne_diag_eq_rayleigh`,
  `Papers.arxiv_2107_07925.sumRateRayleigh`,
  `Papers.arxiv_2107_07925.sumRateObjective_eq_sumRateRayleigh`: Rayleigh-quotient rewriting of
  `[(Λ + β δ H₁ᴴ Φᴴ a_N a_Nᴴ Φ H₁)⁻¹]_{k, k}` (Eq. (32)) and equivalence of `sumRateObjective`
  with `sumRateRayleigh` on the unit-modulus torus.
* `Papers.arxiv_2107_07925.sumRateGradient`,
  `Papers.arxiv_2107_07925.conjWirtingerGrad_rayleigh_quotient`,
  `Papers.arxiv_2107_07925.conjWirtingerGrad_sumRateRayleigh_eq_sum_chainRule`,
  `Papers.arxiv_2107_07925.conjWirtingerGrad_sumRateRayleigh`,
  `Papers.arxiv_2107_07925.conjWirtingerGrad_sumRateRayleigh_of_isUnitModulusPhaseVec`:
  closed-form conjugate Wirtinger gradient of the sum rate (Lemma 1, Eqs. (29), (33), (34)).
* `Papers.arxiv_2107_07925.gradientAscentUnprojectedStep`,
  `Papers.arxiv_2107_07925.gradientAscentStep`,
  `Papers.arxiv_2107_07925.isUnitModulusPhaseVec_gradientAscentStep`,
  `Papers.arxiv_2107_07925.hasDerivAt_sumRateObjective_gradientAscentStep`,
  `Papers.arxiv_2107_07925.exists_pos_lt_sumRateObjective_gradientAscentStep`: projected gradient
  ascent iteration (Eqs. (35)–(36)), unit-modulus feasibility, directional derivative at `μ = 0`,
  and existence of a positive step size achieving strict sum-rate ascent.

## Source correspondence

* `IRS_ZF.tex` (`arXiv:2107.07925v2`), Section III:
  * Problem (28):
    `IsUnitModulusPhaseVec`, `isUnitModulusPhaseVec_iff_phaseShiftMatrixOfVec`,
    `dotProduct_star_self_of_isUnitModulusPhaseVec`, `sumRateObjective`.
  * Lemma 1:
    `beamformingMatrixB`, `beamformingVecS`, `beamformingMatrixA`, `posSemidef_beamformingMatrixB`,
    `posDef_beamformingMatrixB`, `posDef_beamformingMatrixA`,
    `inv_lambdaPlusRankOne_diag_eq_rayleigh`, `sumRateRayleigh`,
    `sumRateObjective_eq_sumRateRayleigh`, `sumRateGradient`,
    `conjWirtingerGrad_rayleigh_quotient`,
    `conjWirtingerGrad_sumRateRayleigh_eq_sum_chainRule`, `conjWirtingerGrad_sumRateRayleigh`,
    `conjWirtingerGrad_sumRateRayleigh_of_isUnitModulusPhaseVec`.
  * Projected gradient ascent: `gradientAscentUnprojectedStep`,
    `gradientAscentStep`, `isUnitModulusPhaseVec_gradientAscentStep`,
    `hasDerivAt_sumRateObjective_gradientAscentStep`,
    `exists_pos_lt_sumRateObjective_gradientAscentStep`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Matrix TauCeti
open scoped BigOperators ComplexOrder Matrix

namespace Papers.arxiv_2107_07925

/-! ### 1. Sum-Rate Objective and Unit-Modulus Constraint (Problem (28)) -/

/-- Unit-modulus constraint `|v_n| = 1` for all `1 ≤ n ≤ N` on the RIS phase-shift vector
`v = [e^{j θ₁}, ..., e^{j θ_N}]ᴴ`. -/
def IsUnitModulusPhaseVec {N : ℕ} (v : Fin N → ℂ) : Prop :=
  ∀ n : Fin N, ‖v n‖ = 1

theorem isUnitModulusPhaseVec_def {N : ℕ} (v : Fin N → ℂ) :
    IsUnitModulusPhaseVec v ↔ ∀ n : Fin N, ‖v n‖ = 1 := Iff.rfl

/-- Equivalence between `IsUnitModulusPhaseVec v` and the diagonal unit-modulus constraint
`|[Φ]_{n, n}| = 1` for `Φ = diag(vᴴ)` (Eq. (28b)). -/
theorem isUnitModulusPhaseVec_iff_phaseShiftMatrixOfVec {N : ℕ} (v : Fin N → ℂ) :
    IsUnitModulusPhaseVec v ↔ ∀ n : Fin N, ‖phaseShiftMatrixOfVec v n n‖ = 1 := by
  refine forall_congr' fun n ↦ ?_
  simp [phaseShiftMatrixOfVec_apply]

/-- A unit-modulus phase-shift vector on a nonempty RIS (`0 < N`) is nonzero. -/
theorem IsUnitModulusPhaseVec.ne_zero {N : ℕ} (hN : 0 < N) {v : Fin N → ℂ}
    (hv : IsUnitModulusPhaseVec v) : v ≠ 0 := by
  intro hzero
  have h1 := hv ⟨0, hN⟩
  rw [hzero, Pi.zero_apply, norm_zero] at h1
  exact zero_ne_one h1

private lemma star_mul_self_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [Complex.star_def]; simpa [hz] using Complex.conj_mul' z

/-- For any unit-modulus RIS phase vector `v : Fin N → ℂ`, `vᴴ v = N`. -/
theorem dotProduct_star_self_of_isUnitModulusPhaseVec {N : ℕ} {v : Fin N → ℂ}
    (hv : IsUnitModulusPhaseVec v) : star v ⬝ᵥ v = (N : ℂ) := by
  have hterm : ∀ n : Fin N, star (v n) * v n = 1 :=
    fun n ↦ star_mul_self_of_norm_one (hv n)
  simp_rw [dotProduct, Pi.star_apply, hterm]
  simp

/-- Multi-user statistical-CSI sum-rate objective `R^s(v) = ∑_{k=1}^K R_k(diag(vᴴ))`
(Eq. (28a)). -/
def sumRateObjective {N K : ℕ} (M : ℕ) (p σSq β δ : ℝ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (aN : Fin N → ℂ) (γ : Fin K → ℝ)
    (v : Fin N → ℂ) : ℝ :=
  ∑ k : Fin K, closedFormRateLowerBound M p σSq β δ H1 (phaseShiftMatrixOfVec v) aN γ k

theorem sumRateObjective_def {N K : ℕ} (M : ℕ) (p σSq β δ : ℝ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (aN : Fin N → ℂ) (γ : Fin K → ℝ)
    (v : Fin N → ℂ) :
    sumRateObjective M p σSq β δ H1 aN γ v =
      ∑ k : Fin K, closedFormRateLowerBound M p σSq β δ H1 (phaseShiftMatrixOfVec v) aN γ k :=
  rfl

/-! ### 2. Auxiliary Matrices `B`, `s_k`, and `A_k` and Global Positive Definiteness -/

/-- Auxiliary matrix `B = (1 / N) I_N + β δ diag(a_Nᴴ) H₁ Λ⁻¹ H₁ᴴ diag(a_N)` from Lemma 1,
Eq. (31). -/
def beamformingMatrixB {N K : ℕ} (β δ : ℝ) (H1 : Matrix (Fin N) (Fin K) ℂ)
    (aN : Fin N → ℂ) (γ : Fin K → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  ((1 / (N : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) +
    ((β * δ : ℝ) : ℂ) •
      (Matrix.diagonal (star aN) * H1 * (lambdaMatrix β δ H1 γ)⁻¹ * H1ᴴ * Matrix.diagonal aN)

theorem beamformingMatrixB_def {N K : ℕ} (β δ : ℝ) (H1 : Matrix (Fin N) (Fin K) ℂ)
    (aN : Fin N → ℂ) (γ : Fin K → ℝ) :
    beamformingMatrixB β δ H1 aN γ =
      ((1 / (N : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) +
        ((β * δ : ℝ) : ℂ) •
          (Matrix.diagonal (star aN) * H1 * (lambdaMatrix β δ H1 γ)⁻¹ *
            H1ᴴ * Matrix.diagonal aN) := rfl

/-- Vector `s_k ∈ ℂ^N` defined so that `s_kᴴ = [Λ⁻¹ H₁ᴴ diag(a_N)]_{(k, :)}` is the `k`-th row
of `Λ⁻¹ H₁ᴴ diag(a_N)` (Lemma 1, Eq. (30)). -/
def beamformingVecS {N K : ℕ} (β δ : ℝ) (H1 : Matrix (Fin N) (Fin K) ℂ)
    (aN : Fin N → ℂ) (γ : Fin K → ℝ) (k : Fin K) : Fin N → ℂ :=
  fun n ↦ star (((lambdaMatrix β δ H1 γ)⁻¹ * H1ᴴ * Matrix.diagonal aN) k n)

@[simp, grind =]
theorem beamformingVecS_apply {N K : ℕ} (β δ : ℝ) (H1 : Matrix (Fin N) (Fin K) ℂ)
    (aN : Fin N → ℂ) (γ : Fin K → ℝ) (k : Fin K) (n : Fin N) :
    beamformingVecS β δ H1 aN γ k n =
      star (((lambdaMatrix β δ H1 γ)⁻¹ * H1ᴴ * Matrix.diagonal aN) k n) := rfl

/-- User-`k` denominator matrix
`A_k = (σ² (δ + 1) / (p (M - K))) • ([Λ⁻¹]_{k, k} • B - β δ • s_k s_kᴴ)` from Lemma 1,
Eq. (30). -/
def beamformingMatrixA {N K : ℕ} (M : ℕ) (p σSq β δ : ℝ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (aN : Fin N → ℂ) (γ : Fin K → ℝ)
    (k : Fin K) : Matrix (Fin N) (Fin N) ℂ :=
  ((σSq * (δ + 1) / (p * ((M : ℝ) - K)) : ℝ) : ℂ) •
    (((lambdaMatrix β δ H1 γ)⁻¹ k k) • beamformingMatrixB β δ H1 aN γ -
      ((β * δ : ℝ) : ℂ) •
        Matrix.vecMulVec (beamformingVecS β δ H1 aN γ k)
          (star (beamformingVecS β δ H1 aN γ k)))

theorem beamformingMatrixA_def {N K : ℕ} (M : ℕ) (p σSq β δ : ℝ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (aN : Fin N → ℂ) (γ : Fin K → ℝ)
    (k : Fin K) :
    beamformingMatrixA M p σSq β δ H1 aN γ k =
      ((σSq * (δ + 1) / (p * ((M : ℝ) - K)) : ℝ) : ℂ) •
        (((lambdaMatrix β δ H1 γ)⁻¹ k k) • beamformingMatrixB β δ H1 aN γ -
          ((β * δ : ℝ) : ℂ) •
            Matrix.vecMulVec (beamformingVecS β δ H1 aN γ k)
              (star (beamformingVecS β δ H1 aN γ k))) := rfl

private lemma diag_star_mul_inv_mul_diag_eq_conjTranspose_mul_mul {N K : ℕ}
    (β δ : ℝ) (H1 : Matrix (Fin N) (Fin K) ℂ) (aN : Fin N → ℂ) (γ : Fin K → ℝ) :
    Matrix.diagonal (star aN) * H1 * (lambdaMatrix β δ H1 γ)⁻¹ * H1ᴴ * Matrix.diagonal aN =
      (H1ᴴ * Matrix.diagonal aN)ᴴ * (lambdaMatrix β δ H1 γ)⁻¹ * (H1ᴴ * Matrix.diagonal aN) := by
  simp only [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- `beamformingMatrixB β δ H1 aN γ` is positive semidefinite whenever `0 ≤ β`, `0 ≤ δ`, and
`∀ j, 0 < γ j`. -/
theorem posSemidef_beamformingMatrixB {N K : ℕ} {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (aN : Fin N → ℂ) {γ : Fin K → ℝ}
    (hγ : ∀ j, 0 < γ j) :
    (beamformingMatrixB β δ H1 aN γ).PosSemidef := by
  rw [beamformingMatrixB_def, diag_star_mul_inv_mul_diag_eq_conjTranspose_mul_mul]
  have h1 : (((1 / (N : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (by positivity))
  have h2 :
      (((H1ᴴ * Matrix.diagonal aN)ᴴ * (lambdaMatrix β δ H1 γ)⁻¹ *
        (H1ᴴ * Matrix.diagonal aN))).PosSemidef :=
    (posDef_lambdaMatrix hβ hδ H1 hγ).inv.posSemidef.conjTranspose_mul_mul_same
      (H1ᴴ * Matrix.diagonal aN)
  exact h1.add (h2.smul (Complex.zero_le_real.mpr (mul_nonneg hβ hδ)))

/-- `beamformingMatrixB β δ H1 aN γ` is Hermitian whenever `0 ≤ β`, `0 ≤ δ`, and
`∀ j, 0 < γ j`. -/
theorem isHermitian_beamformingMatrixB {N K : ℕ} {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (aN : Fin N → ℂ) {γ : Fin K → ℝ}
    (hγ : ∀ j, 0 < γ j) :
    (beamformingMatrixB β δ H1 aN γ).IsHermitian :=
  (posSemidef_beamformingMatrixB hβ hδ H1 aN hγ).isHermitian

/-- `beamformingMatrixB β δ H1 aN γ` is positive definite when `0 < N`, `0 ≤ β`, `0 ≤ δ`, and
`∀ j, 0 < γ j`. -/
theorem posDef_beamformingMatrixB {N K : ℕ} (hN : 0 < N) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (aN : Fin N → ℂ) {γ : Fin K → ℝ}
    (hγ : ∀ j, 0 < γ j) :
    (beamformingMatrixB β δ H1 aN γ).PosDef := by
  rw [beamformingMatrixB_def, diag_star_mul_inv_mul_diag_eq_conjTranspose_mul_mul]
  have h1 : (((1 / (N : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosDef :=
    Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr (by positivity))
  have h2 :
      (((H1ᴴ * Matrix.diagonal aN)ᴴ * (lambdaMatrix β δ H1 γ)⁻¹ *
        (H1ᴴ * Matrix.diagonal aN))).PosSemidef :=
    (posDef_lambdaMatrix hβ hδ H1 hγ).inv.posSemidef.conjTranspose_mul_mul_same
      (H1ᴴ * Matrix.diagonal aN)
  exact Matrix.PosDef.add_posSemidef h1 (h2.smul (Complex.zero_le_real.mpr (mul_nonneg hβ hδ)))

private lemma star_beamformingVecS_dotProduct {N K : ℕ} (β δ : ℝ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (aN : Fin N → ℂ) (γ : Fin K → ℝ)
    (k : Fin K) (v : Fin N → ℂ) :
    star (beamformingVecS β δ H1 aN γ k) ⬝ᵥ v =
      ((lambdaMatrix β δ H1 γ)⁻¹ *ᵥ ((H1ᴴ * Matrix.diagonal aN) *ᵥ v)) k := by
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
  simp [dotProduct, Matrix.mulVec, beamformingVecS_apply]

private lemma dotProduct_vecMulVec_self_star {N : ℕ} (s v : Fin N → ℂ) :
    star v ⬝ᵥ (Matrix.vecMulVec s (star s) *ᵥ v) = ((‖star s ⬝ᵥ v‖ ^ 2 : ℝ) : ℂ) := by
  have hmv : Matrix.vecMulVec s (star s) *ᵥ v = (star s ⬝ᵥ v) • s := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hstar_dot : star (star s ⬝ᵥ v) = star v ⬝ᵥ s := by
    rw [Matrix.star_dotProduct, star_star]
  rw [hmv, dotProduct_smul, smul_eq_mul, ← hstar_dot, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

private lemma dotProduct_conjTranspose_mul_mul {N K : ℕ}
    (P : Matrix (Fin K) (Fin K) ℂ) (C : Matrix (Fin K) (Fin N) ℂ) (v : Fin N → ℂ) :
    star v ⬝ᵥ ((Cᴴ * P * C) *ᵥ v) = star (C *ᵥ v) ⬝ᵥ (P *ᵥ (C *ᵥ v)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_conjTranspose, star_star, ← Matrix.mulVec_mulVec]

private lemma isHermitian_diag_im_zero {K : ℕ} {P : Matrix (Fin K) (Fin K) ℂ}
    (hP : P.IsHermitian) (k : Fin K) : (P k k).im = 0 := by
  have hk : star (P k k) = P k k := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hP.eq k) k
  exact Complex.conj_eq_iff_im.mp hk

private lemma isHermitian_diag_eq_ofReal_re {K : ℕ} {P : Matrix (Fin K) (Fin K) ℂ}
    (hP : P.IsHermitian) (k : Fin K) : P k k = ((P k k).re : ℂ) :=
  Complex.ext rfl (isHermitian_diag_im_zero hP k)

private lemma posDef_mulVec_entry_norm_sq_le {K : ℕ} {P : Matrix (Fin K) (Fin K) ℂ}
    (hP : P.PosDef) (u : Fin K → ℂ) (k : Fin K) :
    ‖(P *ᵥ u) k‖ ^ 2 ≤ (P k k).re * (star u ⬝ᵥ (P *ᵥ u)).re := by
  let e : Fin K → ℂ := Pi.single k 1
  have hstar_e : star e = e := by
    ext i; simp [e, Pi.single_apply, apply_ite (starRingEnd ℂ)]
  have he_dot : ∀ x : Fin K → ℂ, star e ⬝ᵥ x = x k := by
    intro x; rw [hstar_e]; simp [e, dotProduct, Pi.single_apply]
  have hu_Pe : star u ⬝ᵥ (P *ᵥ e) = star ((P *ᵥ u) k) := by
    have hcomm := hP.isHermitian.star_dotProduct_mulVec_comm u e
    have h1 := congrArg star hcomm
    rw [star_star, he_dot] at h1
    exact h1
  have he_Pe : (P *ᵥ e) k = P k k := by
    simp [e, Matrix.mulVec, dotProduct, Pi.single_apply]
  set d : ℂ := P k k
  set z : ℂ := (P *ᵥ u) k
  have hd_eq : d = (d.re : ℂ) := isHermitian_diag_eq_ofReal_re hP.isHermitian k
  have hstar_d : star d = d := by
    rw [hd_eq, Complex.star_def, Complex.conj_ofReal]
  let w : Fin K → ℂ := d • u - z • e
  have hw_expand :
      star w ⬝ᵥ (P *ᵥ w) = d * (d * (star u ⬝ᵥ (P *ᵥ u)) - z * star z) := by
    dsimp [w]
    simp only [star_sub, star_smul, hstar_d, Matrix.mulVec_sub, Matrix.mulVec_smul,
      sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, hu_Pe, he_dot,
      he_Pe, smul_eq_mul]
    dsimp only [z, Complex.star_def]
    ring
  have hquad_eq : star u ⬝ᵥ (P *ᵥ u) = ((star u ⬝ᵥ (P *ᵥ u)).re : ℂ) :=
    (Complex.ofReal_re_dotProduct_mulVec hP.isHermitian u).symm
  have hz_eq : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hw_re :
      (star w ⬝ᵥ (P *ᵥ w)).re = d.re * (d.re * (star u ⬝ᵥ (P *ᵥ u)).re - ‖z‖ ^ 2) := by
    have hcast :
        star w ⬝ᵥ (P *ᵥ w) =
          ((d.re * (d.re * (star u ⬝ᵥ (P *ᵥ u)).re - ‖z‖ ^ 2) : ℝ) : ℂ) := by
      conv_lhs => rw [hw_expand, hd_eq, hquad_eq, hz_eq]
      push_cast; ring
    rw [hcast, Complex.ofReal_re]
  have hw_nonneg : 0 ≤ (star w ⬝ᵥ (P *ᵥ w)).re :=
    (Complex.nonneg_iff.mp (hP.posSemidef.dotProduct_mulVec_nonneg w)).1
  have hd_pos : 0 < d.re := (Complex.pos_iff.mp hP.diag_pos).1
  rw [hw_re] at hw_nonneg
  have hsub_nonneg : 0 ≤ d.re * (star u ⬝ᵥ (P *ᵥ u)).re - ‖z‖ ^ 2 :=
    nonneg_of_mul_nonneg_right hw_nonneg hd_pos
  linarith

private lemma posDef_innerMatrixA {N K : ℕ} (hN : 0 < N) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (aN : Fin N → ℂ) {γ : Fin K → ℝ}
    (hγ : ∀ j, 0 < γ j) (k : Fin K) :
    ((((lambdaMatrix β δ H1 γ)⁻¹ k k) • beamformingMatrixB β δ H1 aN γ -
      ((β * δ : ℝ) : ℂ) •
        Matrix.vecMulVec (beamformingVecS β δ H1 aN γ k)
          (star (beamformingVecS β δ H1 aN γ k)))).PosDef := by
  set P := (lambdaMatrix β δ H1 γ)⁻¹
  set B := beamformingMatrixB β δ H1 aN γ
  set sk := beamformingVecS β δ H1 aN γ k
  set C := H1ᴴ * Matrix.diagonal aN
  have hP : P.PosDef := (posDef_lambdaMatrix hβ hδ H1 hγ).inv
  have hB_herm : B.IsHermitian := isHermitian_beamformingMatrixB hβ hδ H1 aN hγ
  have hPkk_eq : P k k = ((P k k).re : ℂ) := isHermitian_diag_eq_ofReal_re hP.isHermitian k
  have hPkk_pos : 0 < (P k k).re := (Complex.pos_iff.mp hP.diag_pos).1
  have hsk_herm : (Matrix.vecMulVec sk (star sk)).IsHermitian :=
    (Matrix.posSemidef_vecMulVec_self_star sk).isHermitian
  have hM_herm :
      ((P k k) • B - ((β * δ : ℝ) : ℂ) • Matrix.vecMulVec sk (star sk)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, hB_herm.eq, hsk_herm.eq, hPkk_eq, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_ofReal]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hM_herm fun v hv ↦ ?_
  rw [Complex.pos_iff]
  refine ⟨?_, (Complex.im_dotProduct_mulVec_eq_zero hM_herm v).symm⟩
  have hB_quad :
      (star v ⬝ᵥ (B *ᵥ v)).re =
        (1 / (N : ℝ)) * (star v ⬝ᵥ v).re +
          β * δ * (star (C *ᵥ v) ⬝ᵥ (P *ᵥ (C *ᵥ v))).re := by
    have hB_eq : B = ((1 / (N : ℝ) : ℝ) : ℂ) • 1 + ((β * δ : ℝ) : ℂ) • (Cᴴ * P * C) := by
      dsimp only [B, C, P]
      rw [beamformingMatrixB_def, diag_star_mul_inv_mul_diag_eq_conjTranspose_mul_mul]
    rw [hB_eq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_conjTranspose_mul_mul]
    simp [Complex.add_re, Complex.mul_re]
  have hsk_quad :
      (star v ⬝ᵥ (Matrix.vecMulVec sk (star sk) *ᵥ v)).re =
        ‖(P *ᵥ (C *ᵥ v)) k‖ ^ 2 := by
    rw [dotProduct_vecMulVec_self_star, Complex.ofReal_re, star_beamformingVecS_dotProduct]
  have hM_quad :
      (star v ⬝ᵥ (((P k k) • B - ((β * δ : ℝ) : ℂ) • Matrix.vecMulVec sk (star sk)) *ᵥ v)).re =
        (P k k).re * ((1 / (N : ℝ)) * (star v ⬝ᵥ v).re) +
          β * δ * ((P k k).re * (star (C *ᵥ v) ⬝ᵥ (P *ᵥ (C *ᵥ v))).re -
            ‖(P *ᵥ (C *ᵥ v)) k‖ ^ 2) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, dotProduct_smul, hPkk_eq]
    simp only [smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, hB_quad, hsk_quad]
    ring
  rw [hM_quad]
  have hv_pos : 0 < (star v ⬝ᵥ v).re := by
    simpa using (Complex.pos_iff.mp (Matrix.PosDef.one.dotProduct_mulVec_pos hv)).1
  have hcs := posDef_mulVec_entry_norm_sq_le hP (C *ᵥ v) k
  have hterm1 : 0 < (P k k).re * ((1 / (N : ℝ)) * (star v ⬝ᵥ v).re) := by positivity
  have hterm2 :
      0 ≤ β * δ * ((P k k).re * (star (C *ᵥ v) ⬝ᵥ (P *ᵥ (C *ᵥ v))).re -
        ‖(P *ᵥ (C *ᵥ v)) k‖ ^ 2) :=
    mul_nonneg (mul_nonneg hβ hδ) (sub_nonneg.mpr hcs)
  linarith

/-- `beamformingMatrixA M p σSq β δ H1 aN γ k` is positive definite on all of `ℂ^N` whenever
`0 < N`, `K < M`, `0 < p`, `0 < σSq`, `0 ≤ β`, `0 ≤ δ`, and `∀ j, 0 < γ j`. -/
theorem posDef_beamformingMatrixA {N K M : ℕ} (hN : 0 < N) (hMK : K < M)
    {p σSq β δ : ℝ} (hp : 0 < p) (hσ : 0 < σSq) (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (aN : Fin N → ℂ) {γ : Fin K → ℝ}
    (hγ : ∀ j, 0 < γ j) (k : Fin K) :
    (beamformingMatrixA M p σSq β δ H1 aN γ k).PosDef := by
  rw [beamformingMatrixA_def]
  have hMK_pos : (0 : ℝ) < (M : ℝ) - K := sub_pos.mpr (Nat.cast_lt.mpr hMK)
  have hcoeff_pos : 0 < σSq * (δ + 1) / (p * ((M : ℝ) - K)) := by positivity
  exact (posDef_innerMatrixA hN hβ hδ H1 aN hγ k).smul (Complex.zero_lt_real.mpr hcoeff_pos)

/-- `beamformingMatrixA M p σSq β δ H1 aN γ k` is Hermitian whenever `0 < N`, `K < M`, `0 < p`,
`0 < σSq`, `0 ≤ β`, `0 ≤ δ`, and `∀ j, 0 < γ j`. -/
theorem isHermitian_beamformingMatrixA {N K M : ℕ} (hN : 0 < N) (hMK : K < M)
    {p σSq β δ : ℝ} (hp : 0 < p) (hσ : 0 < σSq) (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (aN : Fin N → ℂ) {γ : Fin K → ℝ}
    (hγ : ∀ j, 0 < γ j) (k : Fin K) :
    (beamformingMatrixA M p σSq β δ H1 aN γ k).IsHermitian :=
  (posDef_beamformingMatrixA hN hMK hp hσ hβ hδ H1 aN hγ k).isHermitian

/-! ### 3. Rayleigh-Quotient Rewriting of the Inverse Diagonal Entry and Sum Rate (Eq. (32)) -/

private lemma mul_vecMulVec_mul_conjTranspose {N K : ℕ}
    (C : Matrix (Fin K) (Fin N) ℂ) (aN : Fin N → ℂ) :
    C * Matrix.vecMulVec aN (star aN) * Cᴴ =
      Matrix.vecMulVec (C *ᵥ aN) (star (C *ᵥ aN)) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
    Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  refine Finset.sum_congr rfl fun m _ ↦ by ring

private lemma rankOne_phaseShift_eq_vecMulVec {N K : ℕ}
    (H1 : Matrix (Fin N) (Fin K) ℂ) (aN v : Fin N → ℂ) :
    H1ᴴ * (phaseShiftMatrixOfVec v)ᴴ * Matrix.vecMulVec aN (star aN) *
      phaseShiftMatrixOfVec v * H1 =
      Matrix.vecMulVec ((H1ᴴ * Matrix.diagonal aN) *ᵥ v)
        (star ((H1ᴴ * Matrix.diagonal aN) *ᵥ v)) := by
  have hassoc :
      H1ᴴ * (phaseShiftMatrixOfVec v)ᴴ * Matrix.vecMulVec aN (star aN) *
        phaseShiftMatrixOfVec v * H1 =
        (H1ᴴ * (phaseShiftMatrixOfVec v)ᴴ) * Matrix.vecMulVec aN (star aN) *
          (H1ᴴ * (phaseShiftMatrixOfVec v)ᴴ)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hvec :
      (H1ᴴ * (phaseShiftMatrixOfVec v)ᴴ) *ᵥ aN = (H1ᴴ * Matrix.diagonal aN) *ᵥ v := by
    rw [← Matrix.mulVec_mulVec, phaseShiftMatrixOfVec_conjTranspose_mulVec, Matrix.mulVec_mulVec]
  rw [hassoc, mul_vecMulVec_mul_conjTranspose, hvec]

private lemma dotProduct_beamformingMatrixB_re_of_isUnitModulusPhaseVec {N K : ℕ}
    (hN : 0 < N) (β δ : ℝ) (H1 : Matrix (Fin N) (Fin K) ℂ) (aN : Fin N → ℂ)
    (γ : Fin K → ℝ) {v : Fin N → ℂ} (hv : IsUnitModulusPhaseVec v) :
    (star v ⬝ᵥ (beamformingMatrixB β δ H1 aN γ *ᵥ v)).re =
      1 + β * δ *
        (star ((H1ᴴ * Matrix.diagonal aN) *ᵥ v) ⬝ᵥ
          ((lambdaMatrix β δ H1 γ)⁻¹ *ᵥ ((H1ᴴ * Matrix.diagonal aN) *ᵥ v))).re := by
  rw [beamformingMatrixB_def, diag_star_mul_inv_mul_diag_eq_conjTranspose_mul_mul,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul,
    dotProduct_conjTranspose_mul_mul, dotProduct_star_self_of_isUnitModulusPhaseVec hv]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    one_div, inv_mul_cancel₀ hN0]

/-- Rayleigh-quotient rewriting of the `(k, k)` diagonal entry of
`(Λ + β δ H₁ᴴ Φᴴ a_N a_Nᴴ Φ H₁)⁻¹` when `Φ = diag(vᴴ)` and `v` has unit-modulus entries
(Lemma 1 proof, Eq. (32)). -/
theorem inv_lambdaPlusRankOne_diag_eq_rayleigh {N K : ℕ} (hN : 0 < N)
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (H1 : Matrix (Fin N) (Fin K) ℂ)
    (aN : Fin N → ℂ) {γ : Fin K → ℝ} (hγ : ∀ j, 0 < γ j)
    {v : Fin N → ℂ} (hv : IsUnitModulusPhaseVec v) (k : Fin K) :
    ((lambdaMatrix β δ H1 γ +
      ((β * δ : ℝ) : ℂ) •
        (H1ᴴ * (phaseShiftMatrixOfVec v)ᴴ * Matrix.vecMulVec aN (star aN) *
          phaseShiftMatrixOfVec v * H1))⁻¹ k k).re =
      (star v ⬝ᵥ
        ((((lambdaMatrix β δ H1 γ)⁻¹ k k) • beamformingMatrixB β δ H1 aN γ -
          ((β * δ : ℝ) : ℂ) •
            Matrix.vecMulVec (beamformingVecS β δ H1 aN γ k)
              (star (beamformingVecS β δ H1 aN γ k))) *ᵥ v)).re /
        (star v ⬝ᵥ (beamformingMatrixB β δ H1 aN γ *ᵥ v)).re := by
  set Λ := lambdaMatrix β δ H1 γ
  set B := beamformingMatrixB β δ H1 aN γ
  set sk := beamformingVecS β δ H1 aN γ k
  set u := (H1ᴴ * Matrix.diagonal aN) *ᵥ v
  have hΛ : Λ.PosDef := posDef_lambdaMatrix hβ hδ H1 hγ
  rw [rankOne_phaseShift_eq_vecMulVec,
    (shermanMorrison_rankOne_inv_diag_re hΛ u hβ hδ k).1]
  have hB_re :
      (star v ⬝ᵥ (B *ᵥ v)).re = 1 + β * δ * (star u ⬝ᵥ (Λ⁻¹ *ᵥ u)).re :=
    dotProduct_beamformingMatrixB_re_of_isUnitModulusPhaseVec hN β δ H1 aN γ hv
  have hB_pos : 0 < (star v ⬝ᵥ (B *ᵥ v)).re :=
    (Complex.pos_iff.mp
      ((posDef_beamformingMatrixB hN hβ hδ H1 aN hγ).dotProduct_mulVec_pos (hv.ne_zero hN))).1
  have hsk_re :
      (star v ⬝ᵥ (Matrix.vecMulVec sk (star sk) *ᵥ v)).re = ‖(Λ⁻¹ *ᵥ u) k‖ ^ 2 := by
    rw [dotProduct_vecMulVec_self_star, Complex.ofReal_re, star_beamformingVecS_dotProduct]
  have hΛkk_eq : Λ⁻¹ k k = ((Λ⁻¹ k k).re : ℂ) :=
    isHermitian_diag_eq_ofReal_re hΛ.inv.isHermitian k
  have hnum_re :
      (star v ⬝ᵥ ((((Λ⁻¹ k k) • B - ((β * δ : ℝ) : ℂ) • Matrix.vecMulVec sk (star sk)) *ᵥ v))).re =
        (Λ⁻¹ k k).re * (star v ⬝ᵥ (B *ᵥ v)).re - β * δ * ‖(Λ⁻¹ *ᵥ u) k‖ ^ 2 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, dotProduct_smul, hΛkk_eq]
    simp only [smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, hsk_re]
  rw [← hB_re, hnum_re, sub_div, mul_div_cancel_right₀ _ hB_pos.ne']

/-- Global Rayleigh-quotient representation of the multi-user sum-rate function on `ℂ^N`:
`R^s(v) = ∑_{k=1}^K log₂(1 + Re(vᴴ B v) / Re(vᴴ A_k v))` (Lemma 1 proof, line 379). -/
def sumRateRayleigh {N K : ℕ} (M : ℕ) (p σSq β δ : ℝ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (aN : Fin N → ℂ) (γ : Fin K → ℝ)
    (v : Fin N → ℂ) : ℝ :=
  ∑ k : Fin K,
    Real.logb 2
      (1 + (star v ⬝ᵥ (beamformingMatrixB β δ H1 aN γ *ᵥ v)).re /
        (star v ⬝ᵥ (beamformingMatrixA M p σSq β δ H1 aN γ k *ᵥ v)).re)

theorem sumRateRayleigh_def {N K : ℕ} (M : ℕ) (p σSq β δ : ℝ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (aN : Fin N → ℂ) (γ : Fin K → ℝ)
    (v : Fin N → ℂ) :
    sumRateRayleigh M p σSq β δ H1 aN γ v =
      ∑ k : Fin K,
        Real.logb 2
          (1 + (star v ⬝ᵥ (beamformingMatrixB β δ H1 aN γ *ᵥ v)).re /
            (star v ⬝ᵥ (beamformingMatrixA M p σSq β δ H1 aN γ k *ᵥ v)).re) := rfl

private lemma closedFormRateLowerBound_def' {N K : ℕ} (M : ℕ) (p σSq β δ : ℝ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (aN : Fin N → ℂ) (γ : Fin K → ℝ) (k : Fin K) :
    closedFormRateLowerBound M p σSq β δ H1 Φ aN γ k =
      Real.logb 2 (1 + p * ((M : ℝ) - K) / (σSq * (δ + 1) *
        ((lambdaMatrix β δ H1 γ +
          ((β * δ : ℝ) : ℂ) • (H1ᴴ * Φᴴ * Matrix.vecMulVec aN (star aN) * Φ * H1))⁻¹ k k).re)) :=
  rfl

/-- For every unit-modulus RIS phase vector `v`, `sumRateObjective` coincides with the
Rayleigh-quotient sum-rate representation `sumRateRayleigh` (Lemma 1 proof, line 379). -/
theorem sumRateObjective_eq_sumRateRayleigh {N K M : ℕ} (hN : 0 < N) (hMK : K < M)
    {p σSq β δ : ℝ} (hp : 0 < p) (hσ : 0 < σSq) (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (aN : Fin N → ℂ) {γ : Fin K → ℝ}
    (hγ : ∀ j, 0 < γ j) {v : Fin N → ℂ} (hv : IsUnitModulusPhaseVec v) :
    sumRateObjective M p σSq β δ H1 aN γ v =
      sumRateRayleigh M p σSq β δ H1 aN γ v := by
  rw [sumRateObjective_def, sumRateRayleigh_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [closedFormRateLowerBound_def', inv_lambdaPlusRankOne_diag_eq_rayleigh hN hβ hδ H1 aN hγ hv k]
  set B := beamformingMatrixB β δ H1 aN γ
  set Mk := ((lambdaMatrix β δ H1 γ)⁻¹ k k) • B -
    ((β * δ : ℝ) : ℂ) •
      Matrix.vecMulVec (beamformingVecS β δ H1 aN γ k)
        (star (beamformingVecS β δ H1 aN γ k))
  have hAk_re :
      (star v ⬝ᵥ (beamformingMatrixA M p σSq β δ H1 aN γ k *ᵥ v)).re =
        (σSq * (δ + 1) / (p * ((M : ℝ) - K))) * (star v ⬝ᵥ (Mk *ᵥ v)).re := by
    rw [beamformingMatrixA_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.re_ofReal_mul]
  have hB_pos : 0 < (star v ⬝ᵥ (B *ᵥ v)).re :=
    (Complex.pos_iff.mp
      ((posDef_beamformingMatrixB hN hβ hδ H1 aN hγ).dotProduct_mulVec_pos (hv.ne_zero hN))).1
  have hMk_pos : 0 < (star v ⬝ᵥ (Mk *ᵥ v)).re :=
    (Complex.pos_iff.mp
      ((posDef_innerMatrixA hN hβ hδ H1 aN hγ k).dotProduct_mulVec_pos (hv.ne_zero hN))).1
  have hMK_pos : (0 : ℝ) < (M : ℝ) - K := sub_pos.mpr (Nat.cast_lt.mpr hMK)
  have hpMK_ne : p * ((M : ℝ) - K) ≠ 0 := (mul_pos hp hMK_pos).ne'
  have hσδ_ne : σSq * (δ + 1) ≠ 0 := (mul_pos hσ (by linarith)).ne'
  rw [hAk_re]
  congr 2
  field_simp [hB_pos.ne', hMk_pos.ne', hpMK_ne, hσδ_ne]

/-! ### 4. Lemma 1: Exact Conjugate Wirtinger Gradient of the Sum Rate (Eqs. (29), (33), (34)) -/

/-- Closed-form conjugate Wirtinger gradient vector `∂R^s(v) / ∂v*` from Lemma 1, Eq. (29). -/
def sumRateGradient {N K : ℕ} (M : ℕ) (p σSq β δ : ℝ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (aN : Fin N → ℂ) (γ : Fin K → ℝ)
    (v : Fin N → ℂ) : Fin N → ℂ :=
  let B := beamformingMatrixB β δ H1 aN γ
  ∑ k : Fin K,
    let Ak := beamformingMatrixA M p σSq β δ H1 aN γ k
    ((Real.log 2 * (1 + (star v ⬝ᵥ (B *ᵥ v)).re / (star v ⬝ᵥ (Ak *ᵥ v)).re) : ℝ) : ℂ)⁻¹ •
      ((((star v ⬝ᵥ (Ak *ᵥ v)).re : ℂ)⁻¹ • (B *ᵥ v)) -
        (((star v ⬝ᵥ (B *ᵥ v)).re / ((star v ⬝ᵥ (Ak *ᵥ v)).re) ^ 2 : ℝ) : ℂ) • (Ak *ᵥ v))

theorem sumRateGradient_def {N K : ℕ} (M : ℕ) (p σSq β δ : ℝ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (aN : Fin N → ℂ) (γ : Fin K → ℝ)
    (v : Fin N → ℂ) :
    sumRateGradient M p σSq β δ H1 aN γ v =
      let B := beamformingMatrixB β δ H1 aN γ
      ∑ k : Fin K,
        let Ak := beamformingMatrixA M p σSq β δ H1 aN γ k
        ((Real.log 2 * (1 + (star v ⬝ᵥ (B *ᵥ v)).re / (star v ⬝ᵥ (Ak *ᵥ v)).re) : ℝ) : ℂ)⁻¹ •
          ((((star v ⬝ᵥ (Ak *ᵥ v)).re : ℂ)⁻¹ • (B *ᵥ v)) -
            (((star v ⬝ᵥ (B *ᵥ v)).re / ((star v ⬝ᵥ (Ak *ᵥ v)).re) ^ 2 : ℝ) : ℂ) •
              (Ak *ᵥ v)) := rfl

/-- Intermediate Rayleigh-quotient gradient identity
`∂(vᴴ B v / vᴴ A v) / ∂v* = (vᴴ A v)⁻¹ B v - (vᴴ B v / (vᴴ A v)²) A v`
for Hermitian `B`, positive-definite `A`, and `v ≠ 0` (Lemma 1 proof, Eq. (34)). -/
theorem conjWirtingerGrad_rayleigh_quotient {N : ℕ}
    {B A : Matrix (Fin N) (Fin N) ℂ} (hB : B.IsHermitian) (hA : A.PosDef)
    {v : Fin N → ℂ} (hv : v ≠ 0) :
    Complex.conjWirtingerGrad
      (fun w : Fin N → ℂ ↦ (((star w ⬝ᵥ (B *ᵥ w)).re / (star w ⬝ᵥ (A *ᵥ w)).re : ℝ) : ℂ)) v =
      (((star v ⬝ᵥ (A *ᵥ v)).re : ℂ)⁻¹ • (B *ᵥ v)) -
        (((star v ⬝ᵥ (B *ᵥ v)).re / ((star v ⬝ᵥ (A *ᵥ v)).re) ^ 2 : ℝ) : ℂ) • (A *ᵥ v) := by
  ext i
  let u : (Fin N → ℂ) → ℂ := fun w ↦ ((star w ⬝ᵥ (B *ᵥ w)).re : ℂ)
  let d : (Fin N → ℂ) → ℂ := fun w ↦ ((star w ⬝ᵥ (A *ᵥ w)).re : ℂ)
  have hu_diff : DifferentiableAt ℝ u v :=
    (Complex.differentiable_re_dotProduct_mulVec B v).ofReal_comp
  have hd_diff : DifferentiableAt ℝ d v :=
    (Complex.differentiable_re_dotProduct_mulVec A v).ofReal_comp
  have hd_pos : 0 < (star v ⬝ᵥ (A *ᵥ v)).re :=
    (Complex.pos_iff.mp (hA.dotProduct_mulVec_pos hv)).1
  have hd_ne : d v ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
  have hfun :
      (fun w : Fin N → ℂ ↦ (((star w ⬝ᵥ (B *ᵥ w)).re / (star w ⬝ᵥ (A *ᵥ w)).re : ℝ) : ℂ)) =
        fun w ↦ u w / d w := by
    ext w; simp [u, d]
  rw [Complex.conjWirtingerGrad_apply, hfun,
    Complex.coordConjWirtingerDeriv_div hu_diff hd_diff hd_ne i]
  have hu_grad : Complex.coordConjWirtingerDeriv u v i = (B *ᵥ v) i := by
    simpa [u] using congrFun (Complex.conjWirtingerGrad_ofReal_re_dotProduct_mulVec hB v) i
  have hd_grad : Complex.coordConjWirtingerDeriv d v i = (A *ᵥ v) i := by
    simpa [d] using
      congrFun (Complex.conjWirtingerGrad_ofReal_re_dotProduct_mulVec hA.isHermitian v) i
  rw [hu_grad, hd_grad]
  simp only [u, d, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_div,
    Complex.ofReal_pow]
  field_simp [hd_ne]

private lemma differentiableAt_sum_finset_real {ι : Type*} {N : ℕ}
    (s : Finset ι) (f : ι → ((Fin N → ℂ) → ℝ)) (z : Fin N → ℂ)
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) z) :
    DifferentiableAt ℝ (fun w ↦ ∑ k ∈ s, f k w) z := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma differentiableAt_sum_finset_complex {ι : Type*} {N : ℕ}
    (s : Finset ι) (f : ι → ((Fin N → ℂ) → ℂ)) (z : Fin N → ℂ)
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) z) :
    DifferentiableAt ℝ (fun w ↦ ∑ k ∈ s, f k w) z := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma conjWirtingerGrad_sum_finset {ι : Type*} {N : ℕ}
    (s : Finset ι) (f : ι → ((Fin N → ℂ) → ℂ)) (z : Fin N → ℂ)
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) z) :
    Complex.conjWirtingerGrad (fun w ↦ ∑ k ∈ s, f k w) z =
      ∑ k ∈ s, Complex.conjWirtingerGrad (f k) z := by
  classical
  induction s using Finset.induction with
  | empty =>
    ext i; simp
  | insert a s ha ih =>
    have hfa : DifferentiableAt ℝ (f a) z := hf a (Finset.mem_insert_self a s)
    have hfs : DifferentiableAt ℝ (fun w ↦ ∑ k ∈ s, f k w) z :=
      differentiableAt_sum_finset_complex s f z fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    have hfun :
        (fun w ↦ ∑ k ∈ insert a s, f k w) = f a + (fun w ↦ ∑ k ∈ s, f k w) := by
      ext w; simp [Finset.sum_insert ha]
    rw [hfun, Finset.sum_insert ha, Complex.conjWirtingerGrad_add hfa hfs,
      ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)]

private lemma differentiableAt_rayleighTerm {N K M : ℕ} (hN : 0 < N) (hMK : K < M)
    {p σSq β δ : ℝ} (hp : 0 < p) (hσ : 0 < σSq) (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (aN : Fin N → ℂ) {γ : Fin K → ℝ}
    (hγ : ∀ j, 0 < γ j) {v : Fin N → ℂ} (hv : v ≠ 0) (k : Fin K) :
    DifferentiableAt ℝ
      (fun w : Fin N → ℂ ↦
        Real.logb 2
          (1 + (star w ⬝ᵥ (beamformingMatrixB β δ H1 aN γ *ᵥ w)).re /
            (star w ⬝ᵥ (beamformingMatrixA M p σSq β δ H1 aN γ k *ᵥ w)).re)) v := by
  have hAk : (beamformingMatrixA M p σSq β δ H1 aN γ k).PosDef :=
    posDef_beamformingMatrixA hN hMK hp hσ hβ hδ H1 aN hγ k
  have hBv : 0 ≤ (star v ⬝ᵥ (beamformingMatrixB β δ H1 aN γ *ᵥ v)).re :=
    (Complex.nonneg_iff.mp
      ((posSemidef_beamformingMatrixB hβ hδ H1 aN hγ).dotProduct_mulVec_nonneg v)).1
  simpa only [Real.logb] using Complex.differentiableAt_log_one_add_rayleigh hAk hv hBv

/-- `sumRateRayleigh M p σSq β δ H1 aN γ` is real-differentiable at every nonzero `v ∈ ℂ^N`. -/
theorem differentiableAt_sumRateRayleigh {N K M : ℕ} (hN : 0 < N) (hMK : K < M)
    {p σSq β δ : ℝ} (hp : 0 < p) (hσ : 0 < σSq) (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (aN : Fin N → ℂ) {γ : Fin K → ℝ}
    (hγ : ∀ j, 0 < γ j) {v : Fin N → ℂ} (hv : v ≠ 0) :
    DifferentiableAt ℝ (sumRateRayleigh M p σSq β δ H1 aN γ) v :=
  differentiableAt_sum_finset_real (Finset.univ : Finset (Fin K))
    (fun k (w : Fin N → ℂ) ↦
      Real.logb 2
        (1 + (star w ⬝ᵥ (beamformingMatrixB β δ H1 aN γ *ᵥ w)).re /
          (star w ⬝ᵥ (beamformingMatrixA M p σSq β δ H1 aN γ k *ᵥ w)).re))
    v (fun k _ ↦ differentiableAt_rayleighTerm hN hMK hp hσ hβ hδ H1 aN hγ hv k)

/-- Chain-rule decomposition of the conjugate Wirtinger gradient of `sumRateRayleigh`
(Lemma 1 proof, Eq. (33)). -/
theorem conjWirtingerGrad_sumRateRayleigh_eq_sum_chainRule {N K M : ℕ}
    (hN : 0 < N) (hMK : K < M) {p σSq β δ : ℝ} (hp : 0 < p) (hσ : 0 < σSq)
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (H1 : Matrix (Fin N) (Fin K) ℂ) (aN : Fin N → ℂ)
    {γ : Fin K → ℝ} (hγ : ∀ j, 0 < γ j) {v : Fin N → ℂ} (hv : v ≠ 0) :
    Complex.conjWirtingerGrad
      (fun w ↦ (sumRateRayleigh M p σSq β δ H1 aN γ w : ℂ)) v =
      let B := beamformingMatrixB β δ H1 aN γ
      ∑ k : Fin K,
        let Ak := beamformingMatrixA M p σSq β δ H1 aN γ k
        ((Real.log 2 * (1 + (star v ⬝ᵥ (B *ᵥ v)).re / (star v ⬝ᵥ (Ak *ᵥ v)).re) : ℝ) : ℂ)⁻¹ •
          Complex.conjWirtingerGrad
            (fun w : Fin N → ℂ ↦
              (((star w ⬝ᵥ (B *ᵥ w)).re / (star w ⬝ᵥ (Ak *ᵥ w)).re : ℝ) : ℂ)) v := by
  set B := beamformingMatrixB β δ H1 aN γ
  have hB : B.IsHermitian := isHermitian_beamformingMatrixB hβ hδ H1 aN hγ
  have hBv : 0 ≤ (star v ⬝ᵥ (B *ᵥ v)).re :=
    (Complex.nonneg_iff.mp
      ((posSemidef_beamformingMatrixB hβ hδ H1 aN hγ).dotProduct_mulVec_nonneg v)).1
  have hcast :
      (fun w ↦ (sumRateRayleigh M p σSq β δ H1 aN γ w : ℂ)) =
        fun w ↦
          ∑ k : Fin K,
            (Real.logb 2
              (1 + (star w ⬝ᵥ (B *ᵥ w)).re /
                (star w ⬝ᵥ (beamformingMatrixA M p σSq β δ H1 aN γ k *ᵥ w)).re) : ℂ) := by
    ext w; simp [sumRateRayleigh_def, B]
  rw [hcast,
    conjWirtingerGrad_sum_finset Finset.univ _ v fun k _ ↦
      (differentiableAt_rayleighTerm hN hMK hp hσ hβ hδ H1 aN hγ hv k).ofReal_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set Ak := beamformingMatrixA M p σSq β δ H1 aN γ k
  have hAk : Ak.PosDef := posDef_beamformingMatrixA hN hMK hp hσ hβ hδ H1 aN hγ k
  dsimp only
  rw [conjWirtingerGrad_rayleigh_quotient hB hAk hv]
  ext i
  have hlog := Complex.conjWirtingerGrad_log_one_add_rayleigh hB hAk hv hBv i
  have hfun :
      (fun w : Fin N → ℂ ↦
        (Real.logb 2 (1 + (star w ⬝ᵥ (B *ᵥ w)).re / (star w ⬝ᵥ (Ak *ᵥ w)).re) : ℂ)) =
        fun w ↦
          (Real.log (1 + (star w ⬝ᵥ (B *ᵥ w)).re / (star w ⬝ᵥ (Ak *ᵥ w)).re) /
            Real.log 2 : ℂ) := by
    ext w; simp [Real.logb]
  rw [hfun, hlog]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_re_dotProduct_mulVec hB v,
    Complex.ofReal_re_dotProduct_mulVec hAk.isHermitian v]
  ring

/-- **Lemma 1** (`arXiv:2107.07925v2`, Eq. (29)): the conjugate Wirtinger gradient
`∂R^s(v) / ∂v*` of the Rayleigh-quotient sum-rate function at any nonzero `v ∈ ℂ^N` is given in
closed form by `sumRateGradient`. -/
theorem conjWirtingerGrad_sumRateRayleigh {N K M : ℕ} (hN : 0 < N) (hMK : K < M)
    {p σSq β δ : ℝ} (hp : 0 < p) (hσ : 0 < σSq) (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (aN : Fin N → ℂ) {γ : Fin K → ℝ}
    (hγ : ∀ j, 0 < γ j) {v : Fin N → ℂ} (hv : v ≠ 0) :
    Complex.conjWirtingerGrad
      (fun w ↦ (sumRateRayleigh M p σSq β δ H1 aN γ w : ℂ)) v =
      sumRateGradient M p σSq β δ H1 aN γ v := by
  rw [conjWirtingerGrad_sumRateRayleigh_eq_sum_chainRule hN hMK hp hσ hβ hδ H1 aN hγ hv,
    sumRateGradient_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only
  rw [conjWirtingerGrad_rayleigh_quotient
    (isHermitian_beamformingMatrixB hβ hδ H1 aN hγ)
    (posDef_beamformingMatrixA hN hMK hp hσ hβ hδ H1 aN hγ k) hv]

/-- **Lemma 1 on the unit-modulus torus**: at every unit-modulus RIS phase vector `v`,
`Complex.conjWirtingerGrad (fun w ↦ (sumRateRayleigh M p σSq β δ H1 aN γ w : ℂ)) v` equals
`sumRateGradient M p σSq β δ H1 aN γ v`. -/
theorem conjWirtingerGrad_sumRateRayleigh_of_isUnitModulusPhaseVec {N K M : ℕ}
    (hN : 0 < N) (hMK : K < M) {p σSq β δ : ℝ} (hp : 0 < p) (hσ : 0 < σSq)
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (H1 : Matrix (Fin N) (Fin K) ℂ) (aN : Fin N → ℂ)
    {γ : Fin K → ℝ} (hγ : ∀ j, 0 < γ j) {v : Fin N → ℂ}
    (hv : IsUnitModulusPhaseVec v) :
    Complex.conjWirtingerGrad
      (fun w ↦ (sumRateRayleigh M p σSq β δ H1 aN γ w : ℂ)) v =
      sumRateGradient M p σSq β δ H1 aN γ v :=
  conjWirtingerGrad_sumRateRayleigh hN hMK hp hσ hβ hδ H1 aN hγ (hv.ne_zero hN)

/-! ### 5. Projected Gradient Ascent Update and Strict Local Ascent (Eqs. (35)–(36)) -/

/-- Unprojected gradient ascent update
`ṽ^{t+1} = v^t + μ (∂R^s(v) / ∂v*)|_{v = v^t}` (Eq. (35)). -/
def gradientAscentUnprojectedStep {N K : ℕ} (M : ℕ) (p σSq β δ : ℝ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (aN : Fin N → ℂ) (γ : Fin K → ℝ)
    (μ : ℝ) (v : Fin N → ℂ) : Fin N → ℂ :=
  v + (μ : ℂ) • sumRateGradient M p σSq β δ H1 aN γ v

@[simp, grind =]
theorem gradientAscentUnprojectedStep_apply {N K : ℕ} (M : ℕ) (p σSq β δ : ℝ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (aN : Fin N → ℂ) (γ : Fin K → ℝ)
    (μ : ℝ) (v : Fin N → ℂ) (n : Fin N) :
    gradientAscentUnprojectedStep M p σSq β δ H1 aN γ μ v n =
      v n + (μ : ℂ) * sumRateGradient M p σSq β δ H1 aN γ v n := rfl

/-- Unit-circle projected gradient ascent update
`v^{t+1} = exp(j arg(ṽ^{t+1}))` (Eq. (36)). -/
def gradientAscentStep {N K : ℕ} (M : ℕ) (p σSq β δ : ℝ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (aN : Fin N → ℂ) (γ : Fin K → ℝ)
    (μ : ℝ) (v : Fin N → ℂ) : Fin N → ℂ :=
  fun n ↦ Complex.unitCircleProj (gradientAscentUnprojectedStep M p σSq β δ H1 aN γ μ v n)

@[simp, grind =]
theorem gradientAscentStep_apply {N K : ℕ} (M : ℕ) (p σSq β δ : ℝ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (aN : Fin N → ℂ) (γ : Fin K → ℝ)
    (μ : ℝ) (v : Fin N → ℂ) (n : Fin N) :
    gradientAscentStep M p σSq β δ H1 aN γ μ v n =
      Complex.unitCircleProj (gradientAscentUnprojectedStep M p σSq β δ H1 aN γ μ v n) := rfl

/-- The projected gradient ascent update `gradientAscentStep` always satisfies the unit-modulus
constraint `IsUnitModulusPhaseVec` (Eq. (28b)). -/
theorem isUnitModulusPhaseVec_gradientAscentStep {N K : ℕ} (M : ℕ) (p σSq β δ : ℝ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (aN : Fin N → ℂ) (γ : Fin K → ℝ)
    (μ : ℝ) (v : Fin N → ℂ) :
    IsUnitModulusPhaseVec (gradientAscentStep M p σSq β δ H1 aN γ μ v) := by
  intro n
  exact Complex.norm_unitCircleProj (gradientAscentUnprojectedStep M p σSq β δ H1 aN γ μ v n)

/-- At step size `μ = 0`, `gradientAscentStep` fixes any unit-modulus phase vector `v`. -/
@[simp]
theorem gradientAscentStep_zero_of_isUnitModulusPhaseVec {N K : ℕ} (M : ℕ)
    (p σSq β δ : ℝ) (H1 : Matrix (Fin N) (Fin K) ℂ) (aN : Fin N → ℂ)
    (γ : Fin K → ℝ) {v : Fin N → ℂ} (hv : IsUnitModulusPhaseVec v) :
    gradientAscentStep M p σSq β δ H1 aN γ 0 v = v := by
  ext n; simp [Complex.unitCircleProj_of_norm_eq_one (hv n)]

/-- Directional derivative at `μ = 0` of the multi-user sum-rate objective `sumRateObjective`
along the unit-circle projected gradient ascent trajectory `μ ↦ gradientAscentStep ... μ v`:
`d/dμ |_{μ=0} R^s(v^{t+1}(μ)) = 2 ∑_{n=1}^N Im(conj(v_n) (∂R^s(v)/∂v*)_n)² ≥ 0`. -/
theorem hasDerivAt_sumRateObjective_gradientAscentStep {N K M : ℕ}
    (hN : 0 < N) (hMK : K < M) {p σSq β δ : ℝ} (hp : 0 < p) (hσ : 0 < σSq)
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (H1 : Matrix (Fin N) (Fin K) ℂ) (aN : Fin N → ℂ)
    {γ : Fin K → ℝ} (hγ : ∀ j, 0 < γ j) {v : Fin N → ℂ}
    (hv : IsUnitModulusPhaseVec v) :
    HasDerivAt
      (fun μ : ℝ ↦
        sumRateObjective M p σSq β δ H1 aN γ
          (gradientAscentStep M p σSq β δ H1 aN γ μ v))
      (2 * ∑ n : Fin N,
        (star (v n) * sumRateGradient M p σSq β δ H1 aN γ v n).im ^ 2) 0 := by
  have hf : DifferentiableAt ℝ (sumRateRayleigh M p σSq β δ H1 aN γ) v :=
    differentiableAt_sumRateRayleigh hN hMK hp hσ hβ hδ H1 aN hγ (hv.ne_zero hN)
  have hgrad :
      Complex.conjWirtingerGrad
        (fun w ↦ (sumRateRayleigh M p σSq β δ H1 aN γ w : ℂ)) v =
        sumRateGradient M p σSq β δ H1 aN γ v :=
    conjWirtingerGrad_sumRateRayleigh_of_isUnitModulusPhaseVec hN hMK hp hσ hβ hδ H1 aN hγ hv
  have hderiv := Complex.hasDerivAt_comp_unitCircleProj_grad hv hf
  rw [hgrad] at hderiv
  have hfun :
      (fun μ : ℝ ↦
        sumRateObjective M p σSq β δ H1 aN γ
          (gradientAscentStep M p σSq β δ H1 aN γ μ v)) =
      fun μ : ℝ ↦
        sumRateRayleigh M p σSq β δ H1 aN γ
          (fun n ↦
            Complex.unitCircleProj
              (v n + (μ : ℂ) * sumRateGradient M p σSq β δ H1 aN γ v n)) := by
    ext μ
    exact sumRateObjective_eq_sumRateRayleigh hN hMK hp hσ hβ hδ H1 aN hγ
      (isUnitModulusPhaseVec_gradientAscentStep M p σSq β δ H1 aN γ μ v)
  rwa [hfun]

/-- **Strict local sum-rate ascent under projected gradient ascent**: whenever the tangential
component of `sumRateGradient` at a unit-modulus RIS phase vector `v` is nonzero
(`∃ n, (sumRateGradient M p σSq β δ H1 aN γ v n * star (v n)).im ≠ 0`), there exists a positive
step size `μ > 0` such that the projected gradient ascent update `gradientAscentStep` strictly
increases `sumRateObjective`. -/
theorem exists_pos_lt_sumRateObjective_gradientAscentStep {N K M : ℕ}
    (hN : 0 < N) (hMK : K < M) {p σSq β δ : ℝ} (hp : 0 < p) (hσ : 0 < σSq)
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (H1 : Matrix (Fin N) (Fin K) ℂ) (aN : Fin N → ℂ)
    {γ : Fin K → ℝ} (hγ : ∀ j, 0 < γ j) {v : Fin N → ℂ}
    (hv : IsUnitModulusPhaseVec v)
    (hgrad : ∃ n : Fin N,
      (sumRateGradient M p σSq β δ H1 aN γ v n * star (v n)).im ≠ 0) :
    ∃ μ > 0,
      sumRateObjective M p σSq β δ H1 aN γ v <
        sumRateObjective M p σSq β δ H1 aN γ
          (gradientAscentStep M p σSq β δ H1 aN γ μ v) := by
  have hf : DifferentiableAt ℝ (sumRateRayleigh M p σSq β δ H1 aN γ) v :=
    differentiableAt_sumRateRayleigh hN hMK hp hσ hβ hδ H1 aN hγ (hv.ne_zero hN)
  have hgrad_eq :
      Complex.conjWirtingerGrad
        (fun w ↦ (sumRateRayleigh M p σSq β δ H1 aN γ w : ℂ)) v =
        sumRateGradient M p σSq β δ H1 aN γ v :=
    conjWirtingerGrad_sumRateRayleigh_of_isUnitModulusPhaseVec hN hMK hp hσ hβ hδ H1 aN hγ hv
  have hgrad' :
      ∃ n : Fin N,
        (star (v n) *
          Complex.conjWirtingerGrad
            (fun w ↦ (sumRateRayleigh M p σSq β δ H1 aN γ w : ℂ)) v n).im ≠ 0 := by
    rcases hgrad with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [hgrad_eq, mul_comm]
    exact hn
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Complex.exists_pos_lt_comp_unitCircleProj_grad hv hf hgrad'
  refine ⟨δ₀ / 2, half_pos hδ₀_pos, ?_⟩
  have hlt := hδ₀ (δ₀ / 2) ⟨half_pos hδ₀_pos, half_lt_self hδ₀_pos⟩
  rw [hgrad_eq] at hlt
  rw [sumRateObjective_eq_sumRateRayleigh hN hMK hp hσ hβ hδ H1 aN hγ hv,
    sumRateObjective_eq_sumRateRayleigh hN hMK hp hσ hβ hδ H1 aN hγ
      (isUnitModulusPhaseVec_gradientAscentStep M p σSq β δ H1 aN γ (δ₀ / 2) v)]
  exact hlt

/-! ### Non-Vacuity Benchmark Verification -/

/-- Non-vacuity benchmark for Section III passive beamforming design: on a concrete 4-antenna BS,
4-element (`2 × 2` USPA) RIS, 2-user system, the phase vector `v` associated with a phase-shift
vector `θ` satisfies `IsUnitModulusPhaseVec`, the sum-rate objective `sumRateObjective` equals the
Rayleigh-quotient form `sumRateRayleigh`, its conjugate Wirtinger gradient equals the closed-form
Lemma 1 expression `sumRateGradient`, every projected gradient ascent update `gradientAscentStep`
preserves the unit-modulus constraint, and the directional derivative at `μ = 0` along the
projected gradient ascent trajectory equals the non-negative squared tangential norm. -/
theorem benchmark_beamformingDesign_nonvacuous :
    let γ : Fin 2 → ℝ := ![1, 2]
    let H1 := uspaChannelH1 2 2 (1 / 2) 1 ![1, 1] ![0, Real.pi / 4] ![Real.pi / 3, Real.pi / 6]
    let aN := uspaArrayResponseVec 2 (1 / 2) 1 0 (Real.pi / 4)
    let v : Fin 4 → ℂ := ![1, Complex.I, -1, -Complex.I]
    IsUnitModulusPhaseVec v ∧
    sumRateObjective 4 1 1 1 1 H1 aN γ v = sumRateRayleigh 4 1 1 1 1 H1 aN γ v ∧
    Complex.conjWirtingerGrad
      (fun w ↦ (sumRateRayleigh 4 1 1 1 1 H1 aN γ w : ℂ)) v =
      sumRateGradient 4 1 1 1 1 H1 aN γ v ∧
    (∀ μ : ℝ, IsUnitModulusPhaseVec (gradientAscentStep 4 1 1 1 1 H1 aN γ μ v)) ∧
    HasDerivAt
      (fun μ : ℝ ↦
        sumRateObjective 4 1 1 1 1 H1 aN γ
          (gradientAscentStep 4 1 1 1 1 H1 aN γ μ v))
      (2 * ∑ n : Fin 4,
        (star (v n) * sumRateGradient 4 1 1 1 1 H1 aN γ v n).im ^ 2) 0 := by
  intro γ H1 aN v
  have hγ : ∀ j : Fin 2, 0 < γ j := fun j ↦ by fin_cases j <;> norm_num [γ]
  have hv : IsUnitModulusPhaseVec v := fun n ↦ by fin_cases n <;> simp [v]
  refine ⟨hv,
    sumRateObjective_eq_sumRateRayleigh (by decide) (by decide) zero_lt_one zero_lt_one
      zero_le_one zero_le_one H1 aN hγ hv,
    conjWirtingerGrad_sumRateRayleigh_of_isUnitModulusPhaseVec (by decide) (by decide)
      zero_lt_one zero_lt_one zero_le_one zero_le_one H1 aN hγ hv,
    fun μ ↦ isUnitModulusPhaseVec_gradientAscentStep 4 1 1 1 1 H1 aN γ μ v,
    hasDerivAt_sumRateObjective_gradientAscentStep (by decide) (by decide)
      zero_lt_one zero_lt_one zero_le_one zero_le_one H1 aN hγ hv⟩

end Papers.arxiv_2107_07925

end
