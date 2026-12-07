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

public import Papers.arxiv_2104_06355.MinimaxInnerBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Moments.Variance

/-!
# Model (2) Signal-in-White-Noise Minimax Bounds and Refutations for `arXiv:2104.06355v1`

This module formalizes Section 4.1 (Model (2): signal in white Gaussian noise) of
M. V. Burnashev, *"On Minimax Detection of Gaussian Stochastic Sequences and Gaussian Stationary
Signals"* (`arXiv:2104.06355v1`):

* **Model (2) reduction**: `SignalMinimaxRateClass` and `SignalLRTRateClass`, automatic
  positivity `posDef_one_add_of_posSemidef` and `posDef_one_add_one_add_inv_sub_inv` for
  positive-semidefinite `S, V`, automatic validity of `AssumptionIV` on positive-definite
  signal classes (`assumptionIV_of_posSemidef`), exact algebraic formula
  `tFactor_eq_mul_det_inv_add_two_add`, and unconditional (non-commuting) convexity of
  `repairedSignalClass` and `repairedSignalCommClass` via `Matrix.log_det_convex_combination_ge`.
* **Repaired Corollaries 2 and 3**: inner bounds `repaired_corollary_2` and
  `repaired_corollary_3` showing `tFactor ≥ e^{-o(n)}` (and its simultaneous-eigenvalue form
  Eq. (89)) implies both `SignalLRTRateClass` and `SignalMinimaxRateClass`.
* **Refutations of literal Corollaries 2 and 3**:
  * `corollary_2_and_3_literal_le_refuted`: `S_n = 2 I_n`, `V_n = (1 / 2) I_n` satisfies
    literal Corollary 2 (`tFactor = (2 / 3)^n ≤ 1 ≤ e^{o(n)}`) yet
    violates `SignalMinimaxRateClass` and `SignalLRTRateClass`.
  * `literal_tFactor_sublevel_not_convex` and `literal_tFactor_asymptotic_not_convex`:
    non-convexity of literal `tFactor ≤ 1` and `tFactor ≤ e^{o(n)}`.
  * `corollary_2_outer_equality_refuted`: commuting diagonal counterexample satisfying
    `AssumptionIII`, `AssumptionIV`, and `SignalMinimaxRateClass` while `tFactor` decays
    exponentially and every level-`α` LRT for `1 + S_n` fails `SignalLRTRateClass`.

## Source correspondence

* `main.tex`, Section 4.1 (`main.tex:1265-1404`, Assumptions III–IV, Corollaries 2–3).

## Formalization Notes

* Literal Eq. (88) and Eq. (91) reverse the sign of the compatibility exponent
  (`t(S_n, V_n) ≤ e^{o(n)}` instead of `t(S_n, V_n) ≥ e^{-o(n)}`); the reversed sublevel sets
  are non-convex and admit slower-decaying alternatives violating `SignalMinimaxRateClass`.
* Even with the corrected `t(S_n, V_n) ≥ e^{-o(n)}` condition, the outer equality claimed in
  Corollary 2 and asymptotic optimality of the `1 + S_n` LRT fail on
  commuting positive-definite alternatives.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2104_06355

/-! ### 1. Model (2) rate classes, automatic compatibility, and convexity -/

/-- Minimax rate equivalence for signal-in-white-noise model (2) (Eq. (2),
Eq. (87)): every matrix in `𝒮 n` is positive definite, and the shifted covariance family
`{ 1 + V | V ∈ 𝒮 n }` has the same minimax error exponent as `1 + S n`. -/
def SignalMinimaxRateClass (α : ℝ) (S : ∀ n, Matrix (Fin n) (Fin n) ℝ)
    (𝒮 : ∀ n, Set (Matrix (Fin n) (Fin n) ℝ)) : Prop :=
  (∀ n, ∀ V ∈ 𝒮 n, V.PosDef) ∧
  MinimaxRateClass α (fun n ↦ 1 + S n) (fun n ↦ { 1 + V | V ∈ 𝒮 n })

theorem signalMinimaxRateClass_def (α : ℝ) (S : ∀ n, Matrix (Fin n) (Fin n) ℝ)
    (𝒮 : ∀ n, Set (Matrix (Fin n) (Fin n) ℝ)) :
    SignalMinimaxRateClass α S 𝒮 ↔
      (∀ n, ∀ V ∈ 𝒮 n, V.PosDef) ∧
      MinimaxRateClass α (fun n ↦ 1 + S n) (fun n ↦ { 1 + V | V ∈ 𝒮 n }) :=
  Iff.rfl

/-- LRT rate preservation for signal-in-white-noise model (2) (Eq. (2), Eq. (87)):
every matrix in `𝒮 n` is positive definite, and `D` achieves `LRTRateClass` for `1 + S n`
against `{ 1 + V | V ∈ 𝒮 n }`. -/
def SignalLRTRateClass (α : ℝ) (S : ∀ n, Matrix (Fin n) (Fin n) ℝ)
    (𝒮 : ∀ n, Set (Matrix (Fin n) (Fin n) ℝ))
    (D : ∀ n, Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  (∀ n, ∀ V ∈ 𝒮 n, V.PosDef) ∧
  LRTRateClass α (fun n ↦ 1 + S n) (fun n ↦ { 1 + V | V ∈ 𝒮 n }) D

theorem signalLRTRateClass_def (α : ℝ) (S : ∀ n, Matrix (Fin n) (Fin n) ℝ)
    (𝒮 : ∀ n, Set (Matrix (Fin n) (Fin n) ℝ))
    (D : ∀ n, Set (EuclideanSpace ℝ (Fin n))) :
    SignalLRTRateClass α S 𝒮 D ↔
      (∀ n, ∀ V ∈ 𝒮 n, V.PosDef) ∧
      LRTRateClass α (fun n ↦ 1 + S n) (fun n ↦ { 1 + V | V ∈ 𝒮 n }) D :=
  Iff.rfl

/-- Any signal LRT rate equivalence implies signal minimax rate equivalence for `0 ≤ α < 1`. -/
theorem SignalLRTRateClass.signalMinimaxRateClass {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {S : ∀ n, Matrix (Fin n) (Fin n) ℝ} {𝒮 : ∀ n, Set (Matrix (Fin n) (Fin n) ℝ)}
    {D : ∀ n, Set (EuclideanSpace ℝ (Fin n))} (h : SignalLRTRateClass α S 𝒮 D) :
    SignalMinimaxRateClass α S 𝒮 :=
  ⟨h.1, h.2.minimaxRateClass hα0 hα1⟩

/-- If `S` is positive semidefinite, then `1 + S` is positive definite. -/
theorem posDef_one_add_of_posSemidef {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) : (1 + S).PosDef :=
  Matrix.PosDef.one.add_posSemidef hS

/-- For any positive-semidefinite matrix `S`, `1 - (1 + S)⁻¹` is positive semidefinite. -/
theorem posSemidef_one_sub_one_add_inv {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) : (1 - (1 + S)⁻¹).PosSemidef := by
  have hS1 := posDef_one_add_of_posSemidef hS
  refine (Matrix.posSemidef_iff_dotProduct_mulVec).mpr
    ⟨Matrix.isHermitian_one.sub hS1.inv.1, fun x ↦ ?_⟩
  let y : Fin n → ℝ := (1 + S)⁻¹ *ᵥ x
  have hS1_mul : (1 + S) * (1 + S)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (1 + S) (isUnit_iff_ne_zero.mpr hS1.det_pos.ne')
  have hx_eq : y + S *ᵥ y = x := by
    calc y + S *ᵥ y = (1 + S) *ᵥ y := by rw [Matrix.add_mulVec, Matrix.one_mulVec]
      _ = ((1 + S) * (1 + S)⁻¹) *ᵥ x := by simp only [y, Matrix.mulVec_mulVec]
      _ = x := by rw [hS1_mul, Matrix.one_mulVec]
  have hmul : (1 - (1 + S)⁻¹) *ᵥ x = S *ᵥ y := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    change x - y = S *ᵥ y
    rw [← hx_eq]; abel
  have h1 : 0 ≤ star y ⬝ᵥ S *ᵥ y := hS.dotProduct_mulVec_nonneg y
  have h2 : 0 ≤ star (S *ᵥ y) ⬝ᵥ (S *ᵥ y) := by
    simp only [star_trivial, dotProduct]
    exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  simp only [star_trivial] at h1 h2
  rw [hmul, ← hx_eq]
  simp only [star_trivial, add_dotProduct]
  linarith

/-- Compatibility condition `1 + (1 + V)⁻¹ - (1 + S)⁻¹ > 0` holds unconditionally for all
positive-semidefinite matrices `S` and `V`. -/
theorem posDef_one_add_one_add_inv_sub_inv {n : ℕ} {S V : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hV : V.PosSemidef) :
    (1 + (1 + V)⁻¹ - (1 + S)⁻¹).PosDef := by
  rw [show 1 + (1 + V)⁻¹ - (1 + S)⁻¹ = (1 + V)⁻¹ + (1 - (1 + S)⁻¹) by abel]
  exact (posDef_one_add_of_posSemidef hV).inv.add_posSemidef (posSemidef_one_sub_one_add_inv hS)

private lemma toEuclideanLin_apply_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    A.toEuclideanLin v = WithLp.toLp 2 (A *ᵥ v.ofLp) :=
  Matrix.toLpLin_apply 2 2 A v

private lemma inner_toEuclideanLin_eq_dotProduct {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, A.toEuclideanLin v⟫ = star v.ofLp ⬝ᵥ A *ᵥ v.ofLp := by
  rw [toEuclideanLin_apply_eq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

private lemma inner_eigenvectorBasis_eq_eigenvalue {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (i : Fin n) :
    ⟪hM.1.eigenvectorBasis i, M.toEuclideanLin (hM.1.eigenvectorBasis i)⟫ =
      hM.1.eigenvalues i := by
  have hv : ⟪hM.1.eigenvectorBasis i, hM.1.eigenvectorBasis i⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hM.1.eigenvectorBasis.orthonormal.1 i, one_pow]
  rw [hM.1.toEuclideanLin_eigenvectorBasis i, real_inner_smul_right, hv]
  simp

private lemma one_le_eigenvalue_one_add_of_posSemidef {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (i : Fin n) :
    1 ≤ (posDef_one_add_of_posSemidef hS).1.eigenvalues i := by
  let hM := posDef_one_add_of_posSemidef hS
  let v := hM.1.eigenvectorBasis i
  have hv : ⟪v, v⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hM.1.eigenvectorBasis.orthonormal.1 i, one_pow]
  have heig : ⟪v, (1 + S).toEuclideanLin v⟫ = hM.1.eigenvalues i :=
    inner_eigenvectorBasis_eq_eigenvalue hM i
  have hS_nn : 0 ≤ ⟪v, S.toEuclideanLin v⟫ := by
    rw [inner_toEuclideanLin_eq_dotProduct]; exact hS.dotProduct_mulVec_nonneg v.ofLp
  have h1 : ⟪v, (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v⟫ = ⟪v, v⟫ := by
    rw [toEuclideanLin_apply_eq, Matrix.one_mulVec]
  have hsplit : ⟪v, (1 + S).toEuclideanLin v⟫ = ⟪v, v⟫ + ⟪v, S.toEuclideanLin v⟫ := by
    simp only [map_add, LinearMap.add_apply, inner_add_right, h1]
  linarith

/-- Any family of positive-semidefinite matrices automatically satisfies `AssumptionII` for
`{ 1 + S | S ∈ 𝒮 n }` (Eq. (85) holds automatically with `δ = 1`, `C = 1`, `N = 1`). -/
theorem assumptionII_one_add_of_posSemidef {𝒮 : ∀ n, Set (Matrix (Fin n) (Fin n) ℝ)}
    (hpsd : ∀ n, ∀ S ∈ 𝒮 n, S.PosSemidef) :
    AssumptionII (fun n ↦ { 1 + S | S ∈ 𝒮 n }) := by
  rw [assumptionII_def]
  refine ⟨1, one_pos, 1, zero_le_one, 1, fun n hn _ ⟨S, hSmem, hMeq⟩ ↦ ?_⟩
  subst hMeq
  have hS := hpsd n S hSmem
  have hM := posDef_one_add_of_posSemidef hS
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [show (1 + 1 : ℝ) = 2 by norm_num, eigInvSubOnePowerSum_eq hM]
  have hterm (i : Fin n) : |(hM.1.eigenvalues i)⁻¹ - 1| ^ (2 : ℝ) ≤ 1 := by
    have hge1 := one_le_eigenvalue_one_add_of_posSemidef hS i
    have hinv_le := inv_le_one_of_one_le₀ hge1
    have hinv_pos : 0 < (hM.1.eigenvalues i)⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hge1)
    have habs : |(hM.1.eigenvalues i)⁻¹ - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    nlinarith [abs_le.mp habs, sq_abs ((hM.1.eigenvalues i)⁻¹ - 1)]
  have hsum : ∑ i : Fin n, |(hM.1.eigenvalues i)⁻¹ - 1| ^ (2 : ℝ) ≤ (n : ℝ) :=
    (Finset.sum_le_sum fun i _ ↦ hterm i).trans (by simp)
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, |(hM.1.eigenvalues i)⁻¹ - 1| ^ (2 : ℝ)
      ≤ (n : ℝ)⁻¹ * (n : ℝ) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
    _ = 1 := inv_mul_cancel₀ hn_pos.ne'

/-- `AssumptionIV` (Eq. (85)) holds automatically for every family of positive-definite
signal covariance matrices (with `δ = 1`, `C = 1`, `N = 1`). -/
theorem assumptionIV_of_posSemidef {𝒮 : ∀ n, Set (Matrix (Fin n) (Fin n) ℝ)}
    (hpos : ∀ n, ∀ S ∈ 𝒮 n, S.PosDef) : AssumptionIV 𝒮 := by
  rw [assumptionIV_def]
  exact ⟨hpos, assumptionII_one_add_of_posSemidef fun n S hS ↦ (hpos n S hS).posSemidef⟩

/-- Exact determinant factorization of `tFactor S V` (Eq. (86)) without commutativity:
for `S.PosDef` and any `V`,
`tFactor S V = S.det * (S⁻¹ + (2 : ℝ) • 1 + V).det / (1 + S).det ^ 2`. -/
theorem tFactor_eq_mul_det_inv_add_two_add {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (V : Matrix (Fin n) (Fin n) ℝ) :
    tFactor S V = S.det * (S⁻¹ + (2 : ℝ) • 1 + V).det / (1 + S).det ^ 2 := by
  have hS1 := posDef_one_add_of_posSemidef hS.posSemidef
  have hS1_inv : (1 + S)⁻¹ * (1 + S) = 1 :=
    Matrix.nonsing_inv_mul (1 + S) (isUnit_iff_ne_zero.mpr hS1.det_pos.ne')
  have hS_inv : S⁻¹ * S = 1 :=
    Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  have hmat : (1 + S + (V - S) * S * (1 + S)⁻¹) * (1 + S) = (S⁻¹ + (2 : ℝ) • 1 + V) * S := by
    calc (1 + S + (V - S) * S * (1 + S)⁻¹) * (1 + S)
        = (1 + S) * (1 + S) + (V - S) * S * ((1 + S)⁻¹ * (1 + S)) := by
          rw [add_mul, Matrix.mul_assoc]
      _ = (1 + S) * (1 + S) + (V - S) * S := by rw [hS1_inv, Matrix.mul_one]
      _ = 1 + (2 : ℝ) • S + V * S := by
          simp only [add_mul, mul_add, sub_mul, Matrix.mul_one, Matrix.one_mul, two_smul]; abel
      _ = S⁻¹ * S + ((2 : ℝ) • 1) * S + V * S := by
          rw [hS_inv, Matrix.smul_mul, Matrix.one_mul]
      _ = (S⁻¹ + (2 : ℝ) • 1 + V) * S := by rw [add_mul, add_mul]
  have hdet : (1 + S + (V - S) * S * (1 + S)⁻¹).det * (1 + S).det =
      (S⁻¹ + (2 : ℝ) • 1 + V).det * S.det := by
    rw [← Matrix.det_mul, ← Matrix.det_mul, hmat]
  rw [tFactor_def]
  field_simp [hS1.det_pos.ne']
  linarith

/-- Self-compatibility factor `tFactor S S = 1` whenever `(1 + S).PosDef`. -/
theorem tFactor_self {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS1 : (1 + S).PosDef) :
    tFactor S S = 1 := by
  rw [tFactor_def, sub_self, Matrix.zero_mul, Matrix.zero_mul, add_zero, div_self hS1.det_pos.ne']

/-- Strict positivity of `tFactor S V` for all positive-semidefinite matrices `S, V`. -/
theorem tFactor_pos {n : ℕ} {S V : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hV : V.PosSemidef) : 0 < tFactor S V := by
  have hS1 := posDef_one_add_of_posSemidef hS
  have hV1 := posDef_one_add_of_posSemidef hV
  have hcompat := posDef_one_add_one_add_inv_sub_inv hS hV
  rw [tFactor_eq_fFactor_inv_sq hS1 hV1 hcompat]
  exact sq_pos_of_pos (inv_pos.mpr (fFactor_pos hS1 hV1 hcompat))

/-- Repaired compatibility class `{ V | V.PosDef ∧ c ≤ tFactor S V }` for model (2)
(Eq. (88)). -/
def repairedSignalClass {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  { V | V.PosDef ∧ c ≤ tFactor S V }

theorem repairedSignalClass_def {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    repairedSignalClass S c = { V | V.PosDef ∧ c ≤ tFactor S V } := by rfl

theorem mem_repairedSignalClass_self {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) {c : ℝ} (hc : c ≤ 1) : S ∈ repairedSignalClass S c :=
  ⟨hS, by rwa [tFactor_self (posDef_one_add_of_posSemidef hS.posSemidef)]⟩

/-- Unconditional convexity of `repairedSignalClass S c` for `S.PosDef` and `0 < c`, valid
without commutativity via `tFactor_eq_mul_det_inv_add_two_add` and
`Matrix.log_det_convex_combination_ge`. -/
theorem convex_repairedSignalClass {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) {c : ℝ} (hc : 0 < c) : Convex ℝ (repairedSignalClass S c) := by
  intro V₁ ⟨hV₁, ht₁⟩ V₂ ⟨hV₂, ht₂⟩ a b ha hb hab
  let V : Matrix (Fin n) (Fin n) ℝ := a • V₁ + b • V₂
  have hV : V.PosDef := by
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      simpa [V, hb1] using hV₂
    · rcases hb.eq_or_lt with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        simpa [V, ha1] using hV₁
      · exact (hV₁.smul ha_pos).add (hV₂.smul hb_pos)
  let B : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun X ↦ S⁻¹ + (2 : ℝ) • 1 + X
  have hB_pd (X : Matrix (Fin n) (Fin n) ℝ) (hX : X.PosDef) : (B X).PosDef :=
    (hS.inv.add (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2))).add hX
  have hB₁ := hB_pd V₁ hV₁
  have hB₂ := hB_pd V₂ hV₂
  have hB_V := hB_pd V hV
  have hB_affine : B V = a • B V₁ + b • B V₂ := by
    dsimp only [B, V]
    have hbase : S⁻¹ + (2 : ℝ) • 1 = a • (S⁻¹ + (2 : ℝ) • 1) + b • (S⁻¹ + (2 : ℝ) • 1) := by
      rw [← add_smul, hab, one_smul]
    calc S⁻¹ + (2 : ℝ) • 1 + (a • V₁ + b • V₂)
        = (a • (S⁻¹ + (2 : ℝ) • 1) + b • (S⁻¹ + (2 : ℝ) • 1)) + (a • V₁ + b • V₂) := by
          nth_rw 1 [hbase]
      _ = a • (S⁻¹ + (2 : ℝ) • 1 + V₁) + b • (S⁻¹ + (2 : ℝ) • 1 + V₂) := by
          simp only [smul_add]; abel
  let k : ℝ := S.det / (1 + S).det ^ 2
  have hk_pos : 0 < k :=
    div_pos hS.det_pos (sq_pos_of_pos (posDef_one_add_of_posSemidef hS.posSemidef).det_pos)
  have ht_eq (X : Matrix (Fin n) (Fin n) ℝ) : tFactor S X = k * (B X).det := by
    rw [tFactor_eq_mul_det_inv_add_two_add hS X]; dsimp only [k, B]; ring
  have hlog_det := Matrix.log_det_convex_combination_ge hB₁ hB₂ ha hb hab
  rw [← hB_affine] at hlog_det
  have hlog_sub (X : Matrix (Fin n) (Fin n) ℝ) (hBX : (B X).PosDef) (htX : c ≤ tFactor S X) :
      Real.log (c / k) ≤ Real.log (B X).det :=
    (Real.log_le_log_iff (div_pos hc hk_pos) hBX.det_pos).mpr
      ((div_le_iff₀' hk_pos).mpr (by rwa [← ht_eq X]))
  have hsum : Real.log (c / k) = a * Real.log (c / k) + b * Real.log (c / k) := by
    rw [← add_mul, hab, one_mul]
  have hcomb : a * Real.log (c / k) + b * Real.log (c / k) ≤
      a * Real.log (B V₁).det + b * Real.log (B V₂).det :=
    add_le_add (mul_le_mul_of_nonneg_left (hlog_sub V₁ hB₁ ht₁) ha)
      (mul_le_mul_of_nonneg_left (hlog_sub V₂ hB₂ ht₂) hb)
  have hdet_V : c / k ≤ (B V).det :=
    (Real.log_le_log_iff (div_pos hc hk_pos) hB_V.det_pos).mp (by linarith)
  exact ⟨hV, by rw [ht_eq V]; exact (div_le_iff₀' hk_pos).mp hdet_V⟩

/-- Commuting repaired compatibility class `{ V | V.PosDef ∧ Commute S V ∧ c ≤ tFactor S V }`
for model (2) (Eq. (90), Eq. (91)). -/
def repairedSignalCommClass {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  { V | V.PosDef ∧ Commute S V ∧ c ≤ tFactor S V }

theorem repairedSignalCommClass_def {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    repairedSignalCommClass S c = { V | V.PosDef ∧ Commute S V ∧ c ≤ tFactor S V } := by rfl

theorem mem_repairedSignalCommClass_self {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) {c : ℝ} (hc : c ≤ 1) : S ∈ repairedSignalCommClass S c :=
  ⟨hS, Commute.refl S, by rwa [tFactor_self (posDef_one_add_of_posSemidef hS.posSemidef)]⟩

/-- Convexity of the commuting signal compatibility class `repairedSignalCommClass S c`. -/
theorem convex_repairedSignalCommClass {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) {c : ℝ} (hc : 0 < c) : Convex ℝ (repairedSignalCommClass S c) := by
  intro V₁ ⟨hV₁, hc₁, ht₁⟩ V₂ ⟨hV₂, hc₂, ht₂⟩ a b ha hb hab
  have hmem := convex_repairedSignalClass hS hc ⟨hV₁, ht₁⟩ ⟨hV₂, ht₂⟩ ha hb hab
  exact ⟨hmem.1, (hc₁.smul_right a).add_right (hc₂.smul_right b), hmem.2⟩

/-! ### 2. Repaired Corollary 2 and Repaired Corollary 3 (Eq. (88), Eq. (92)) -/

private lemma image_one_add_singleton {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    { 1 + X | X ∈ ({S} : Set (Matrix (Fin n) (Fin n) ℝ)) } = {1 + S} := by
  ext M; simp

/-- **Repaired Corollary 2 (Eq. (88))**: if `{S n}` satisfies `AssumptionIII` (from
which `AssumptionIV` follows automatically), `S n ∈ 𝒮 n`, every `V ∈ 𝒮 n` is positive definite,
and `tFactor (S n) V ≥ exp(-o(n))` uniformly over `V ∈ 𝒮 n`, then the LRT for `1 + S n`
achieves `SignalLRTRateClass` and `SignalMinimaxRateClass`. -/
theorem repaired_corollary_2 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {S : ∀ n, Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hIII : AssumptionIII (fun _ : Unit ↦ S) (fun _ ↦ L))
    {𝒮 : ∀ n, Set (Matrix (Fin n) (Fin n) ℝ)}
    (hmem : ∀ n, S n ∈ 𝒮 n)
    (hpos : ∀ n, ∀ V ∈ 𝒮 n, V.PosDef)
    (ht : ∀ δ > 0, ∀ᶠ n in atTop, ∀ V ∈ 𝒮 n,
      Real.exp (-(δ * (n : ℝ))) ≤ tFactor (S n) V) :
    SignalLRTRateClass α S 𝒮
        (fun n ↦ acceptRegion (1 + S n) (klDivOne (1 + S n) - mu0 α (1 + S n))) ∧
      SignalMinimaxRateClass α S 𝒮 := by
  have hIII' := (assumptionIII_def _ _).mp hIII
  have hIV' := (assumptionIV_def _).mp (assumptionIV_of_posSemidef (𝒮 := fun n ↦ {S n})
    fun n W hW ↦ hW ▸ hIII'.1 () n)
  have hI : AssumptionI (fun _ : Unit ↦ fun n ↦ 1 + S n) (fun _ ↦ L) := hIII'.2
  have hII : AssumptionII (fun n ↦ {1 + S n}) := by
    simpa only [image_one_add_singleton] using hIV'.2
  let 𝒱 : ∀ n, Set (Matrix (Fin n) (Fin n) ℝ) := fun n ↦ { 1 + V | V ∈ 𝒮 n }
  have hcompat' : ∀ n, ∀ W ∈ 𝒱 n, W.PosDef ∧ (1 + W⁻¹ - (1 + S n)⁻¹).PosDef := by
    rintro n _ ⟨V, hVmem, rfl⟩
    exact ⟨posDef_one_add_of_posSemidef (hpos n V hVmem).posSemidef,
      posDef_one_add_one_add_inv_sub_inv (hIII'.1 () n).posSemidef
        (hpos n V hVmem).posSemidef⟩
  have hf' : ∀ δ > 0, ∀ᶠ n in atTop, ∀ W ∈ 𝒱 n,
      fFactor (1 + S n) W ≤ Real.exp (δ * (n : ℝ)) := by
    intro δ hδ
    filter_upwards [ht (2 * δ) (by positivity)] with n hn
    rintro _ ⟨V, hVmem, rfl⟩
    have hS1 := posDef_one_add_of_posSemidef (hIII'.1 () n).posSemidef
    have hV1 := posDef_one_add_of_posSemidef (hpos n V hVmem).posSemidef
    have hcp := posDef_one_add_one_add_inv_sub_inv
      (hIII'.1 () n).posSemidef (hpos n V hVmem).posSemidef
    have hf_pos := fFactor_pos hS1 hV1 hcp
    have hle_t : (Real.exp (-(δ * (n : ℝ)))) ^ 2 ≤ (fFactor (1 + S n) (1 + V))⁻¹ ^ 2 := by
      rw [sq, ← Real.exp_add, ← tFactor_eq_fFactor_inv_sq hS1 hV1 hcp,
        show -(δ * (n : ℝ)) + -(δ * (n : ℝ)) = -(2 * δ * (n : ℝ)) by ring]
      exact hn V hVmem
    have hle_inv : (Real.exp (δ * (n : ℝ)))⁻¹ ≤ (fFactor (1 + S n) (1 + V))⁻¹ := by
      rw [← Real.exp_neg]
      have habs := sq_le_sq.mp hle_t
      rwa [abs_of_pos (Real.exp_pos _), abs_of_pos (inv_pos.mpr hf_pos)] at habs
    exact (inv_le_inv₀ (Real.exp_pos _) hf_pos).mp hle_inv
  have hmem' : ∀ n, 1 + S n ∈ 𝒱 n := fun n ↦ ⟨S n, hmem n, rfl⟩
  obtain ⟨hLRT, hMM⟩ := theorem_1_inner_bound hα0 hα1 hI hII hmem' hcompat' hf'
  exact ⟨⟨hpos, hLRT⟩, ⟨hpos, hMM⟩⟩

/-- **Repaired Corollary 3 (Eqs. (89), (92))**: commuting signal-in-noise
inner bound in terms of simultaneous eigenvalues `μ_i(S_n), ν_i(V_n)`. -/
theorem repaired_corollary_3 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {S : ∀ n, Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hIII : AssumptionIII (fun _ : Unit ↦ S) (fun _ ↦ L))
    {𝒮 : ∀ n, Set (Matrix (Fin n) (Fin n) ℝ)}
    (hmem : ∀ n, S n ∈ 𝒮 n)
    (hcomm : ∀ n, ∀ V ∈ 𝒮 n, V.PosDef ∧ Commute (S n) V)
    (heig : ∀ δ > 0, ∀ᶠ n in atTop, ∀ V ∈ 𝒮 n,
      ∃ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∃ mu nu : Fin n → ℝ,
        Qᵀ * S n * Q = Matrix.diagonal mu ∧
        Qᵀ * V * Q = Matrix.diagonal nu ∧
        Real.exp (-(δ * (n : ℝ))) ≤
          ∏ i : Fin n, (1 + (nu i - mu i) * mu i / (1 + mu i) ^ 2)) :
    SignalLRTRateClass α S 𝒮
        (fun n ↦ acceptRegion (1 + S n) (klDivOne (1 + S n) - mu0 α (1 + S n))) ∧
      SignalMinimaxRateClass α S 𝒮 := by
  have hIII' := (assumptionIII_def _ _).mp hIII
  have hpos : ∀ n, ∀ V ∈ 𝒮 n, V.PosDef := fun n V hV ↦ (hcomm n V hV).1
  refine repaired_corollary_2 hα0 hα1 hIII hmem hpos fun δ hδ ↦ ?_
  filter_upwards [heig δ hδ] with n hn V hV
  obtain ⟨Q, hQ, mu, nu, hQS, hQV, hle⟩ := hn V hV
  have hS_pd := hIII'.1 () n
  have hV_pd := hpos n V hV
  rwa [tFactor_of_orthogonal_diag (posDef_one_add_of_posSemidef hS_pd.posSemidef)
    (posDef_one_add_of_posSemidef hV_pd.posSemidef) hQ hQS hQV
    (posDef_one_add_one_add_inv_sub_inv hS_pd.posSemidef hV_pd.posSemidef)]

/-- Simultaneous-eigenvalue product lower bound for any element of `repairedSignalCommClass S c`
(Eq. (89)). -/
theorem repairedSignalCommClass_eigenvalue_formula {n : ℕ} {S V : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) {c : ℝ} (hV : V ∈ repairedSignalCommClass S c) :
    ∃ (mu nu : Fin n → ℝ),
      (∀ i, 0 < mu i) ∧ (∀ i, 0 < nu i) ∧
      c ≤ ∏ i : Fin n, (1 + (nu i - mu i) * mu i / (1 + mu i) ^ 2) := by
  rcases hV with ⟨hV_pd, hcomm, hc⟩
  obtain ⟨Q, hQ, mu, nu, hQS, hQV⟩ :=
    (Matrix.exists_mem_orthogonalGroup_diagonal_pair_iff_commute
      (Matrix.isHermitian_iff_isSymm.mp hS.1)
      (Matrix.isHermitian_iff_isSymm.mp hV_pd.1)).mpr hcomm
  have hQ_unit : IsUnit Q := by
    refine (Matrix.isUnit_iff_isUnit_det Q).mpr (isUnit_iff_ne_zero.mpr fun h0 ↦ ?_)
    have hQ_mul : Q * Qᵀ = 1 := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.mul_star_self_of_mem hQ
    have hdet : Q.det * Q.det = 1 := by
      calc Q.det * Q.det = (Q * Qᵀ).det := by rw [Matrix.det_mul, Matrix.det_transpose]
        _ = 1 := by rw [hQ_mul, Matrix.det_one]
    simp [h0] at hdet
  have hmu : ∀ i, 0 < mu i := (Matrix.posDef_diagonal_iff).mp
    (by rw [← hQS]; exact (Matrix.IsUnit.posDef_star_left_conjugate_iff (x := S) hQ_unit).mpr hS)
  have hnu : ∀ i, 0 < nu i := (Matrix.posDef_diagonal_iff).mp
    (by rw [← hQV]; exact (Matrix.IsUnit.posDef_star_left_conjugate_iff (x := V) hQ_unit).mpr hV_pd)
  rw [tFactor_of_orthogonal_diag (posDef_one_add_of_posSemidef hS.posSemidef)
    (posDef_one_add_of_posSemidef hV_pd.posSemidef) hQ hQS hQV
    (posDef_one_add_one_add_inv_sub_inv hS.posSemidef hV_pd.posSemidef)] at hc
  exact ⟨mu, nu, hmu, hnu, hc⟩

/-- Unit-threshold core class `repairedSignalClass (S n) 1` is convex (without commutativity),
contains `S n`, and satisfies both `SignalLRTRateClass` and `SignalMinimaxRateClass`. -/
theorem repaired_signal_core_class {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {S : ∀ n, Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hIII : AssumptionIII (fun _ : Unit ↦ S) (fun _ ↦ L)) :
    let 𝒮 : ∀ n, Set (Matrix (Fin n) (Fin n) ℝ) := fun n ↦ repairedSignalClass (S n) 1
    (∀ n, Convex ℝ (𝒮 n)) ∧
    (∀ n, S n ∈ 𝒮 n) ∧
    SignalLRTRateClass α S 𝒮
      (fun n ↦ acceptRegion (1 + S n) (klDivOne (1 + S n) - mu0 α (1 + S n))) ∧
    SignalMinimaxRateClass α S 𝒮 := by
  intro 𝒮
  have hS_pd (n : ℕ) : (S n).PosDef := ((assumptionIII_def _ _).mp hIII).1 () n
  have hmem : ∀ n, S n ∈ 𝒮 n := fun n ↦ mem_repairedSignalClass_self (hS_pd n) le_rfl
  obtain ⟨hLRT, hMM⟩ := repaired_corollary_2 hα0 hα1 hIII hmem (fun _ _ hV ↦ hV.1)
    fun δ hδ ↦ Eventually.of_forall fun n V hV ↦
      (Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])).trans hV.2
  exact ⟨fun n ↦ convex_repairedSignalClass (hS_pd n) one_pos, hmem, hLRT, hMM⟩

/-! ### 3. Shared diagonal, KL, splitting, and Gaussian box helpers -/

private lemma klScalarDiv_pos {c : ℝ} (hc : 0 < c) (hne : c ≠ 1) : 0 < klScalarDiv c :=
  lt_of_le_of_ne (klScalarDiv_nonneg hc) (fun h ↦ hne ((klScalarDiv_eq_zero_iff hc).mp h.symm))

private lemma posDef_smul_one {n : ℕ} {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
  Matrix.PosDef.one.smul hc

private lemma inv_smul_one {n : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]

private lemma inv_diagonal {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j <;> simp [hij, hd, Matrix.one_apply]

private lemma commute_diagonal {n : ℕ} (d₁ d₂ : Fin n → ℝ) :
    Commute (Matrix.diagonal d₁) (Matrix.diagonal d₂) := by
  rw [Commute, SemiconjBy, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; exact mul_comm _ _

private lemma one_add_diagonal {n : ℕ} (d : Fin n → ℝ) :
    1 + Matrix.diagonal d = Matrix.diagonal (fun i ↦ 1 + d i) := by
  ext i j; by_cases hij : i = j <;> simp [hij]

private lemma tFactor_diagonal_eq {n : ℕ} {mu nu : Fin n → ℝ}
    (hmu : ∀ i, 0 < mu i) (hnu : ∀ i, 0 < nu i) :
    tFactor (Matrix.diagonal mu) (Matrix.diagonal nu) =
      ∏ i : Fin n, (1 + (nu i - mu i) * mu i / (1 + mu i) ^ 2) :=
  tFactor_of_orthogonal_diag
    (posDef_one_add_of_posSemidef (Matrix.posDef_diagonal_iff.mpr hmu).posSemidef)
    (posDef_one_add_of_posSemidef (Matrix.posDef_diagonal_iff.mpr hnu).posSemidef)
    (Submonoid.one_mem _) (by simp) (by simp)
    (posDef_one_add_one_add_inv_sub_inv (Matrix.posDef_diagonal_iff.mpr hmu).posSemidef
      (Matrix.posDef_diagonal_iff.mpr hnu).posSemidef)

private lemma two_mul_klDivOne_smul_one (n : ℕ) {c : ℝ} (hc : 0 < c) :
    2 * klDivOne (c • (1 : Matrix (Fin n) (Fin n) ℝ)) = (n : ℝ) * klScalarDiv c := by
  rw [klDivOne_eq_closed_form (posDef_smul_one hc), inv_smul_one hc.ne', Matrix.det_smul,
    Matrix.det_one, mul_one, Fintype.card_fin, Real.log_pow, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul, klScalarDiv_def]
  ring

private lemma two_mul_klDivOne_diagonal {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    2 * klDivOne (Matrix.diagonal d) = ∑ i : Fin n, klScalarDiv (d i) := by
  have hlog : Real.log (Matrix.diagonal d).det = ∑ i : Fin n, Real.log (d i) := by
    rw [Matrix.det_diagonal, Real.log_prod fun i _ ↦ (hd i).ne']
  rw [klDivOne_eq_closed_form (Matrix.posDef_diagonal_iff.mpr hd), hlog,
    inv_diagonal (fun i ↦ (hd i).ne'), Matrix.trace_diagonal]
  simp only [klScalarDiv_def, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

private lemma assumptionI_singleton_smul_one {c : ℝ} (hc : 0 < c) (hne : c ≠ 1) :
    AssumptionI (fun (_ : Unit) n ↦ c • (1 : Matrix (Fin n) (Fin n) ℝ))
      (fun _ ↦ klScalarDiv c) := by
  rw [assumptionI_iff]
  refine ⟨fun _ ↦ klScalarDiv_pos hc hne, fun _ _ ↦ posDef_smul_one hc, fun ε hε ↦ ⟨1, ?_⟩⟩
  intro n hn _ hM
  have hkl : ∑ i : Fin n, klScalarDiv (hM.1.eigenvalues i) =
      2 * klDivOne (c • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    rw [klDivOne_eq_sum_eigenvalues hM]; ring
  rw [hkl, two_mul_klDivOne_smul_one n hc, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_pos.mpr hn).ne', one_mul, sub_self, abs_zero]
  exact hε

private lemma assumptionII_singleton_smul_one {c : ℝ} (hc : 0 < c) :
    AssumptionII (fun n ↦ {c • (1 : Matrix (Fin n) (Fin n) ℝ)}) := by
  rw [assumptionII_def]
  refine ⟨1, one_pos, (c⁻¹ - 1) ^ 2, sq_nonneg _, 1, fun n hn A hA ↦ ?_⟩
  subst hA
  have hM := posDef_smul_one (n := n) hc
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have heig (i : Fin n) : hM.1.eigenvalues i = c := by
    let v := hM.1.eigenvectorBasis i
    have hv : ⟪v, v⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, hM.1.eigenvectorBasis.orthonormal.1 i, one_pow]
    have h1 := inner_eigenvectorBasis_eq_eigenvalue hM i
    have h2 : ⟪v, (c • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v⟫ = c := by
      rw [inner_toEuclideanLin_eq_dotProduct, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul, show star v.ofLp ⬝ᵥ v.ofLp = ⟪v, v⟫ by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm], hv, mul_one]
    linarith
  have hsum : eigInvSubOnePowerSum (1 + 1 : ℝ) (c • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      (n : ℝ) * (c⁻¹ - 1) ^ 2 := by
    rw [show (1 + 1 : ℝ) = 2 by norm_num, eigInvSubOnePowerSum_eq hM,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num]
    simp [heig, sq_abs]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]

private lemma filter_card_lt (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k)).card = k := by
  have hbij : Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k) =
      Finset.image (Fin.castLE hk) Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hi ↦ ⟨⟨i, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hbij, Finset.card_image_of_injective _ (Fin.castLE_injective hk), Finset.card_univ,
    Fintype.card_fin]

private lemma filter_card_ge (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < k)).card = n - k := by
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun i ↦ (i : ℕ) < k)
  rw [filter_card_lt n k hk, Finset.card_univ, Fintype.card_fin] at hsum; omega

private lemma sum_ite_lt (n k : ℕ) (hk : k ≤ n) (a b : ℝ) :
    (∑ i : Fin n, if (i : ℕ) < k then a else b) =
      (k : ℝ) * a + ((n - k : ℕ) : ℝ) * b := by
  have hpt (i : Fin n) : (if (i : ℕ) < k then a else b) =
      (if (i : ℕ) < k then a else 0) + (if ¬ (i : ℕ) < k then b else 0) := by
    split_ifs <;> ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    filter_card_lt n k hk, filter_card_ge n k hk]

private lemma prod_ite_lt (n k : ℕ) (hk : k ≤ n) (a b : ℝ) :
    (∏ i : Fin n, if (i : ℕ) < k then a else b) = a ^ k * b ^ (n - k) := by
  have hpt (i : Fin n) : (if (i : ℕ) < k then a else b) =
      (if (i : ℕ) < k then a else 1) * (if ¬ (i : ℕ) < k then b else 1) := by
    split_ifs <;> ring
  simp_rw [hpt, Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const,
    filter_card_lt n k hk, filter_card_ge n k hk]

private lemma tendsto_mu0_div_n_zero_of_singleton {M : ∀ n, Matrix (Fin n) (Fin n) ℝ} {L α : ℝ}
    (hI : AssumptionI (fun _ : Unit ↦ M) (fun _ ↦ L)) (hII : AssumptionII (fun n ↦ {M n}))
    (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * mu0 α (M n)) atTop (𝓝 0) := by
  have hpos : ∀ n, ∀ A ∈ ({M n} : Set _), A.PosDef := fun n A hA ↦
    hA ▸ ((assumptionI_iff _ _).mp hI).2.1 () n
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨N_u, hN_u⟩ := assumptionII_mu0_div_n_tendsto_zero hII hpos hα0 hα1 (ε / 2) (by linarith)
  obtain ⟨N_s, hN_s⟩ := Metric.tendsto_atTop.mp
    (tendsto_log_simpleMissProb_div_n hI hII hα0 hα1) (ε / 4) (by linarith)
  obtain ⟨N_k, hN_k⟩ := Metric.tendsto_atTop.mp
    (tendsto_stein_limit hI hII).1 (ε / 4) (by linarith)
  refine ⟨max (max N_u N_s) (max N_k 1), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right _ 1) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hup := hN_u n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn) _ rfl
  have hs := hN_s n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
  have hk := hN_k n (le_trans (le_trans (le_max_left _ 1) (le_max_right _ _)) hn)
  rw [Real.dist_eq, abs_lt] at hs hk
  have hth3 := mul_le_mul_of_nonneg_left
    (theorem_3_upper hα0 hα1 (hpos n (M n) rfl)) (inv_nonneg.mpr hn_pos.le)
  have heq : (n : ℝ)⁻¹ * (-klDivOne (M n) + mu0 α (M n)) =
      -(n : ℝ)⁻¹ * klDivOne (M n) + (n : ℝ)⁻¹ * mu0 α (M n) := by ring
  rw [heq] at hth3
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ⟨by linarith [hs.1, hk.1], by linarith⟩

/-! ### 4. Refutations of literal Corollary 2 and Corollary 3 -/

/-- **Refutation of literal Corollary 2 and Corollary 3 (Eqs. (88), (91) with `≤ e^{o(n)}`)**:
`S_n = 2 I_n` and `V_n = (1 / 2) I_n` satisfy `AssumptionIII`, `AssumptionIV`, `PosDef`,
`Commute`, `(1 + (1 + V_n)⁻¹ - (1 + S_n)⁻¹).PosDef`, and `tFactor S_n V_n = (2 / 3)^n ≤ 1`
(hence `≤ exp(δ * n)` for every `δ > 0`), yet `{S_n, V_n}` fails `SignalMinimaxRateClass` (and
every `SignalLRTRateClass`) for every `0 < α < 1`. -/
theorem corollary_2_and_3_literal_le_refuted {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let S : ∀ n, Matrix (Fin n) (Fin n) ℝ := fun _ ↦ (2 : ℝ) • 1
    let V : ∀ n, Matrix (Fin n) (Fin n) ℝ := fun _ ↦ (1 / 2 : ℝ) • 1
    AssumptionIII (fun _ : Unit ↦ S) (fun _ ↦ klScalarDiv 3) ∧
    AssumptionIII (fun b : Bool ↦ fun n ↦ if b then S n else V n)
      (fun b ↦ if b then klScalarDiv 3 else klScalarDiv (3 / 2)) ∧
    AssumptionIV (fun n ↦ {S n}) ∧
    AssumptionIV (fun n ↦ {S n, V n}) ∧
    (∀ n, (S n).PosDef ∧ (V n).PosDef ∧ Commute (S n) (V n)) ∧
    (∀ n, (1 + (1 + V n)⁻¹ - (1 + S n)⁻¹).PosDef) ∧
    (∀ n, tFactor (S n) (V n) = (2 / 3 : ℝ) ^ n ∧ tFactor (S n) (V n) ≤ 1) ∧
    ¬ SignalMinimaxRateClass α S (fun n ↦ {S n, V n}) ∧
    (∀ D, ¬ SignalLRTRateClass α S (fun n ↦ {S n, V n}) D) := by
  intro S V
  have hS_pd (n : ℕ) : (S n).PosDef := posDef_smul_one (by norm_num)
  have hV_pd (n : ℕ) : (V n).PosDef := posDef_smul_one (by norm_num)
  have hcomm (n : ℕ) : Commute (S n) (V n) := by
    simp only [S, V, Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
  have hpos_pair : ∀ n, ∀ W ∈ ({S n, V n} : Set _), W.PosDef := fun n W hW ↦ by
    rcases hW with rfl | rfl <;> [exact hS_pd n; exact hV_pd n]
  have h1S_eq (n : ℕ) : (1 : Matrix (Fin n) (Fin n) ℝ) + S n = (3 : ℝ) • 1 := by
    ext i j; by_cases h : i = j <;> simp [S, h]; norm_num
  have h1V_eq (n : ℕ) : (1 : Matrix (Fin n) (Fin n) ℝ) + V n = (3 / 2 : ℝ) • 1 := by
    ext i j; by_cases h : i = j <;> simp [V, h]; norm_num
  have hI_S : AssumptionI (fun _ : Unit ↦ fun n ↦ 1 + S n) (fun _ ↦ klScalarDiv 3) := by
    simpa only [h1S_eq] using
      assumptionI_singleton_smul_one (by norm_num : (0 : ℝ) < 3) (by norm_num)
  have hI_pair : AssumptionI (fun b : Bool ↦ fun n ↦ 1 + if b then S n else V n)
      (fun b ↦ if b then klScalarDiv 3 else klScalarDiv (3 / 2)) := by
    rw [assumptionI_iff]
    refine ⟨fun b ↦ by cases b <;> exact klScalarDiv_pos (by norm_num) (by norm_num),
      fun b n ↦ by cases b <;> exact posDef_one_add_of_posSemidef (by
        first | exact (hV_pd n).posSemidef | exact (hS_pd n).posSemidef),
      fun _ hε ↦ ⟨1, fun n hn b hApd ↦ ?_⟩⟩
    have hkl : ∑ i : Fin n, klScalarDiv (hApd.1.eigenvalues i) =
        2 * klDivOne (1 + if b then S n else V n) := by rw [klDivOne_eq_sum_eigenvalues hApd]; ring
    rw [hkl]
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true]
    · rw [h1V_eq, two_mul_klDivOne_smul_one n (by norm_num), ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_pos.mpr hn).ne', one_mul, sub_self, abs_zero]; exact hε
    · rw [h1S_eq, two_mul_klDivOne_smul_one n (by norm_num), ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_pos.mpr hn).ne', one_mul, sub_self, abs_zero]; exact hε
  have hIII_pair : AssumptionIII (fun b : Bool ↦ fun n ↦ if b then S n else V n)
      (fun b ↦ if b then klScalarDiv 3 else klScalarDiv (3 / 2)) :=
    (assumptionIII_def _ _).mpr ⟨fun b n ↦ by cases b <;> [exact hV_pd n; exact hS_pd n], hI_pair⟩
  have hIII : AssumptionIII (fun _ : Unit ↦ S) (fun _ ↦ klScalarDiv 3) :=
    (assumptionIII_def _ _).mpr ⟨fun _ n ↦ hS_pd n, hI_S⟩
  have ht (n : ℕ) : tFactor (S n) (V n) = (2 / 3 : ℝ) ^ n ∧ tFactor (S n) (V n) ≤ 1 := by
    have hS_d : S n = Matrix.diagonal (fun _ : Fin n ↦ (2 : ℝ)) := by
      ext i j; by_cases hij : i = j <;> simp [S, hij]
    have hV_d : V n = Matrix.diagonal (fun _ : Fin n ↦ (1 / 2 : ℝ)) := by
      ext i j; by_cases hij : i = j <;> simp [V, hij]
    rw [hS_d, hV_d, tFactor_diagonal_eq (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)]
    have hprod : ∏ _i : Fin n, (1 + ((1 / 2 : ℝ) - 2) * 2 / (1 + 2) ^ 2) = (2 / 3 : ℝ) ^ n := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; norm_num
    exact ⟨hprod, by rw [hprod]; exact pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hnot_mm : ¬ SignalMinimaxRateClass α S (fun n ↦ {S n, V n}) := by
    intro hmm
    rw [signalMinimaxRateClass_def, minimaxRateClass_def] at hmm
    rcases hmm with ⟨_, _, _, d, hlimS, hlimMM⟩
    have hII_S : AssumptionII (fun n ↦ {1 + S n}) := by
      simpa only [h1S_eq] using assumptionII_singleton_smul_one (by norm_num : (0 : ℝ) < 3)
    have hI_V : AssumptionI (fun _ : Unit ↦ fun n ↦ 1 + V n) (fun _ ↦ klScalarDiv (3 / 2)) := by
      simpa only [h1V_eq] using
        assumptionI_singleton_smul_one (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num)
    have hII_V : AssumptionII (fun n ↦ {1 + V n}) := by
      simpa only [h1V_eq] using assumptionII_singleton_smul_one (by norm_num : (0 : ℝ) < 3 / 2)
    have hd_S : d = -(klScalarDiv 3) / 2 :=
      tendsto_nhds_unique hlimS (tendsto_log_simpleMissProb_div_n hI_S hII_S hα0 hα1)
    have hle_seq : ∀ n : ℕ,
        (n : ℝ)⁻¹ * Real.log (simpleMissProb α (1 + V n)) ≤
        (n : ℝ)⁻¹ * Real.log (minimaxMissProb α { 1 + W | W ∈ ({S n, V n} : Set _) }) := by
      intro n
      have hsm_pos := simpleMissProb_pos hα0.le hα1
        (posDef_one_add_of_posSemidef (hV_pd n).posSemidef)
      have hle := simpleMissProb_le_minimaxMissProb hα0.le
        (show 1 + V n ∈ { 1 + W | W ∈ ({S n, V n} : Set _) } from
          ⟨V n, Set.mem_insert_of_mem _ rfl, rfl⟩)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hsm_pos hle)
        (inv_nonneg.mpr (Nat.cast_nonneg n))
    have hd_ge := le_of_tendsto_of_tendsto'
      (tendsto_log_simpleMissProb_div_n hI_V hII_V hα0 hα1) hlimMM hle_seq
    have hdiff : klScalarDiv 3 - klScalarDiv (3 / 2) = Real.log 2 - 1 / 3 := by
      rw [klScalarDiv_def, klScalarDiv_def,
        show (3 : ℝ) / 2 = 3 / (2 : ℝ) by norm_num, Real.log_div (by norm_num) (by norm_num)]
      ring
    linarith [hdiff, Real.log_two_gt_d9]
  exact ⟨hIII, hIII_pair, assumptionIV_of_posSemidef fun n W hW ↦ hW ▸ hS_pd n,
    assumptionIV_of_posSemidef hpos_pair, fun n ↦ ⟨hS_pd n, hV_pd n, hcomm n⟩,
    fun n ↦ posDef_one_add_one_add_inv_sub_inv (hS_pd n).posSemidef (hV_pd n).posSemidef,
    ht, hnot_mm, fun _ hD ↦ hnot_mm (hD.signalMinimaxRateClass hα0.le hα1)⟩

/-- **Non-convexity of literal `tFactor ≤ 1` in `Fin 2`** (Eq. (88), Eq. (91)):
for `S = 2 I_2`, `V₁ = diag(1/2, 4)` and `V₂ = diag(4, 1/2)` commute with `S` and satisfy
`tFactor S V₁ = tFactor S V₂ = 26 / 27 ≤ 1`, yet their midpoint `Vmid = (9 / 4) I_2` has
`tFactor S Vmid = 361 / 324 > 1`. -/
theorem literal_tFactor_sublevel_not_convex :
    let S : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let V₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 4]
    let V₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1 / 2]
    let Vmid : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • V₁ + (1 / 2 : ℝ) • V₂
    S.PosDef ∧ V₁.PosDef ∧ V₂.PosDef ∧
    Commute S V₁ ∧ Commute S V₂ ∧
    tFactor S V₁ = 26 / 27 ∧ tFactor S V₁ ≤ 1 ∧
    tFactor S V₂ = 26 / 27 ∧ tFactor S V₂ ≤ 1 ∧
    Vmid = (9 / 4 : ℝ) • 1 ∧
    tFactor S Vmid = 361 / 324 ∧ 1 < tFactor S Vmid ∧
    ¬ Convex ℝ { V : Matrix (Fin 2) (Fin 2) ℝ | V.PosDef ∧ Commute S V ∧ tFactor S V ≤ 1 } ∧
    ¬ Convex ℝ { V : Matrix (Fin 2) (Fin 2) ℝ | V.PosDef ∧ tFactor S V ≤ 1 } := by
  intro S V₁ V₂ Vmid
  have hS_pd : S.PosDef := posDef_smul_one (by norm_num)
  have hV₁_pd : V₁.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hV₂_pd : V₂.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hS_diag : S = Matrix.diagonal ![2, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  have hcomm₁ : Commute S V₁ := by rw [hS_diag]; exact commute_diagonal _ _
  have hcomm₂ : Commute S V₂ := by rw [hS_diag]; exact commute_diagonal _ _
  have ht₁ : tFactor S V₁ = 26 / 27 := by
    rw [hS_diag]; dsimp only [V₁]
    rw [tFactor_diagonal_eq (fun i ↦ by fin_cases i <;> norm_num)
      (fun i ↦ by fin_cases i <;> norm_num), Fin.prod_univ_two]; norm_num
  have ht₂ : tFactor S V₂ = 26 / 27 := by
    rw [hS_diag]; dsimp only [V₂]
    rw [tFactor_diagonal_eq (fun i ↦ by fin_cases i <;> norm_num)
      (fun i ↦ by fin_cases i <;> norm_num), Fin.prod_univ_two]; norm_num
  have hVmid_eq : Vmid = (9 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Vmid, V₁, V₂]
  have ht_mid : tFactor S Vmid = 361 / 324 := by
    have hVmid_diag : Vmid = Matrix.diagonal ![9 / 4, 9 / 4] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hVmid_eq]
    rw [hS_diag, hVmid_diag, tFactor_diagonal_eq (fun i ↦ by fin_cases i <;> norm_num)
      (fun i ↦ by fin_cases i <;> norm_num), Fin.prod_univ_two]; norm_num
  have hnot_comm : ¬ Convex ℝ
      { V : Matrix (Fin 2) (Fin 2) ℝ | V.PosDef ∧ Commute S V ∧ tFactor S V ≤ 1 } := by
    intro hconv
    have hmem := hconv ⟨hV₁_pd, hcomm₁, by linarith⟩ ⟨hV₂_pd, hcomm₂, by linarith⟩
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    linarith [hmem.2.2]
  have hnot_plain : ¬ Convex ℝ { V : Matrix (Fin 2) (Fin 2) ℝ | V.PosDef ∧ tFactor S V ≤ 1 } := by
    intro hconv
    have hmem := hconv ⟨hV₁_pd, by linarith⟩ ⟨hV₂_pd, by linarith⟩
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    linarith [hmem.2]
  exact ⟨hS_pd, hV₁_pd, hV₂_pd, hcomm₁, hcomm₂, ht₁, by linarith, ht₂, by linarith, hVmid_eq,
    ht_mid, by linarith, hnot_comm, hnot_plain⟩

/-- Asymptotic `2m`-block-diagonal extension of `literal_tFactor_sublevel_not_convex`:
for `S_n = 2 I_n`, both `V₁(m)` and `V₂(m)` have `tFactor ≤ (26 / 27)^m ≤ 1`, while their
midpoint `Vmid(m) = (9 / 4) I_{2m}` has `tFactor = (361 / 324)^m`, growing exponentially in `2m`
and violating `tFactor ≤ e^{o(n)}`. -/
theorem literal_tFactor_asymptotic_not_convex :
    let S : ∀ n, Matrix (Fin n) (Fin n) ℝ := fun _ ↦ (2 : ℝ) • 1
    let V₁ : ∀ m, Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
      fun m ↦ Matrix.diagonal (fun i : Fin (2 * m) ↦ if (i : ℕ) < m then (1 / 2 : ℝ) else 4)
    let V₂ : ∀ m, Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
      fun m ↦ Matrix.diagonal (fun i : Fin (2 * m) ↦ if (i : ℕ) < m then (4 : ℝ) else 1 / 2)
    let Vmid : ∀ m, Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
      fun m ↦ (1 / 2 : ℝ) • V₁ m + (1 / 2 : ℝ) • V₂ m
    (∀ m, (S (2 * m)).PosDef ∧ (V₁ m).PosDef ∧ (V₂ m).PosDef) ∧
    (∀ m, Commute (S (2 * m)) (V₁ m) ∧ Commute (S (2 * m)) (V₂ m)) ∧
    (∀ m, tFactor (S (2 * m)) (V₁ m) = (26 / 27 : ℝ) ^ m ∧ tFactor (S (2 * m)) (V₁ m) ≤ 1) ∧
    (∀ m, tFactor (S (2 * m)) (V₂ m) = (26 / 27 : ℝ) ^ m ∧ tFactor (S (2 * m)) (V₂ m) ≤ 1) ∧
    (∀ m, Vmid m = (9 / 4 : ℝ) • 1 ∧ tFactor (S (2 * m)) (Vmid m) = (361 / 324 : ℝ) ^ m) ∧
    ∃ c > 0, ∀ m, Real.exp (c * ((2 * m : ℕ) : ℝ)) ≤ tFactor (S (2 * m)) (Vmid m) := by
  intro S V₁ V₂ Vmid
  have hV₁_pos (m : ℕ) (i : Fin (2 * m)) :
      0 < (if (i : ℕ) < m then (1 / 2 : ℝ) else 4) := by split_ifs <;> norm_num
  have hV₂_pos (m : ℕ) (i : Fin (2 * m)) :
      0 < (if (i : ℕ) < m then (4 : ℝ) else 1 / 2) := by split_ifs <;> norm_num
  have hS_diag (n : ℕ) : S n = Matrix.diagonal (fun _ : Fin n ↦ (2 : ℝ)) := by
    ext i j; by_cases hij : i = j <;> simp [S, hij]
  have ht₁ (m : ℕ) : tFactor (S (2 * m)) (V₁ m) = (26 / 27 : ℝ) ^ m := by
    rw [hS_diag]; dsimp only [V₁]
    rw [tFactor_diagonal_eq (fun _ ↦ by norm_num) (hV₁_pos m)]
    have hpt (i : Fin (2 * m)) :
        (1 + ((if (i : ℕ) < m then (1 / 2 : ℝ) else 4) - 2) * 2 / (1 + 2) ^ 2) =
          if (i : ℕ) < m then (2 / 3 : ℝ) else 13 / 9 := by split_ifs <;> norm_num
    simp_rw [hpt, prod_ite_lt (2 * m) m (by omega), show 2 * m - m = m by omega, ← mul_pow]
    norm_num
  have ht₂ (m : ℕ) : tFactor (S (2 * m)) (V₂ m) = (26 / 27 : ℝ) ^ m := by
    rw [hS_diag]; dsimp only [V₂]
    rw [tFactor_diagonal_eq (fun _ ↦ by norm_num) (hV₂_pos m)]
    have hpt (i : Fin (2 * m)) :
        (1 + ((if (i : ℕ) < m then (4 : ℝ) else 1 / 2) - 2) * 2 / (1 + 2) ^ 2) =
          if (i : ℕ) < m then (13 / 9 : ℝ) else 2 / 3 := by split_ifs <;> norm_num
    simp_rw [hpt, prod_ite_lt (2 * m) m (by omega), show 2 * m - m = m by omega, ← mul_pow]
    norm_num
  have hVmid_eq (m : ℕ) : Vmid m = (9 / 4 : ℝ) • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) := by
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [Vmid, V₁, V₂, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
        Matrix.one_apply_eq, smul_eq_mul]
      split_ifs <;> norm_num
    · simp [Vmid, V₁, V₂, hij]
  have ht_mid (m : ℕ) : tFactor (S (2 * m)) (Vmid m) = (361 / 324 : ℝ) ^ m := by
    have hVmid_diag : Vmid m = Matrix.diagonal (fun _ : Fin (2 * m) ↦ (9 / 4 : ℝ)) := by
      ext i j; by_cases hij : i = j <;> simp [hVmid_eq m, hij]
    rw [hS_diag, hVmid_diag, tFactor_diagonal_eq (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [pow_mul]; norm_num
  refine ⟨fun m ↦ ⟨posDef_smul_one (by norm_num), Matrix.posDef_diagonal_iff.mpr (hV₁_pos m),
      Matrix.posDef_diagonal_iff.mpr (hV₂_pos m)⟩,
    fun m ↦ ⟨by rw [hS_diag]; exact commute_diagonal _ _,
      by rw [hS_diag]; exact commute_diagonal _ _⟩,
    fun m ↦ ⟨ht₁ m, by rw [ht₁ m]; exact pow_le_one₀ (by norm_num) (by norm_num)⟩,
    fun m ↦ ⟨ht₂ m, by rw [ht₂ m]; exact pow_le_one₀ (by norm_num) (by norm_num)⟩,
    fun m ↦ ⟨hVmid_eq m, ht_mid m⟩,
    Real.log (361 / 324) / 2, half_pos (Real.log_pos (by norm_num)), fun m ↦ ?_⟩
  rw [ht_mid m]
  have hmul : Real.log (361 / 324) / 2 * ((2 * m : ℕ) : ℝ) = (m : ℝ) * Real.log (361 / 324) := by
    push_cast; ring
  rw [hmul, Real.exp_nat_mul, Real.exp_log (by norm_num)]

/-! ### 5. Refutation of Corollary 2 outer equality and LRT optimality -/

/-- Reference diagonal signal covariance `S_n = diag(1/10000, ..., 999, ...)` for the
Corollary 2 outer-equality counterexample. -/
def signalOuterS (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) < n / 2 then (1 / 10000 : ℝ) else 999)

theorem signalOuterS_def (n : ℕ) :
    signalOuterS n =
      Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) < n / 2 then (1 / 10000 : ℝ) else 999) := by
  rfl

/-- Competitor diagonal signal covariance `V_n = diag(999, ..., 1/10000, ...)` for the
Corollary 2 outer-equality counterexample. -/
def signalOuterV (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) < n / 2 then (999 : ℝ) else 1 / 10000)

theorem signalOuterV_def (n : ℕ) :
    signalOuterV n =
      Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) < n / 2 then (999 : ℝ) else 1 / 10000) := by
  rfl

private lemma signalOuterS_pos (n : ℕ) (i : Fin n) :
    0 < (if (i : ℕ) < n / 2 then (1 / 10000 : ℝ) else 999) := by split_ifs <;> norm_num

private lemma signalOuterV_pos (n : ℕ) (i : Fin n) :
    0 < (if (i : ℕ) < n / 2 then (999 : ℝ) else 1 / 10000) := by split_ifs <;> norm_num

private lemma signalOuterS_one_add (n : ℕ) :
    1 + signalOuterS n = Matrix.diagonal (fun i : Fin n ↦
      if (i : ℕ) < n / 2 then (10001 / 10000 : ℝ) else 1000) := by
  rw [signalOuterS_def, one_add_diagonal]; congr 1; ext i; split_ifs <;> norm_num

private lemma signalOuterV_one_add (n : ℕ) :
    1 + signalOuterV n = Matrix.diagonal (fun i : Fin n ↦
      if (i : ℕ) < n / 2 then (1000 : ℝ) else 10001 / 10000) := by
  rw [signalOuterV_def, one_add_diagonal]; congr 1; ext i; split_ifs <;> norm_num

/-- The signal pair `{signalOuterS n, signalOuterV n}` satisfies `AssumptionIII`,
`AssumptionIV`, positive definiteness, and commutativity with limiting KL constant
`L = (1 / 2) * (klScalarDiv (10001 / 10000) + klScalarDiv 1000)`. -/
theorem signalOuter_assumptions :
    let L : ℝ := (1 / 2 : ℝ) * (klScalarDiv (10001 / 10000) + klScalarDiv 1000)
    AssumptionIII (fun _ : Unit ↦ signalOuterS) (fun _ ↦ L) ∧
    AssumptionIII (fun b : Bool ↦ fun n ↦ if b then signalOuterS n else signalOuterV n)
      (fun _ ↦ L) ∧
    AssumptionIV (fun n ↦ {signalOuterS n}) ∧
    AssumptionIV (fun n ↦ {signalOuterS n, signalOuterV n}) ∧
    (∀ n, (signalOuterS n).PosDef ∧ (signalOuterV n).PosDef ∧
      Commute (signalOuterS n) (signalOuterV n)) := by
  intro L
  have hS_pd (n : ℕ) : (signalOuterS n).PosDef := by
    rw [signalOuterS_def]; exact Matrix.posDef_diagonal_iff.mpr (signalOuterS_pos n)
  have hV_pd (n : ℕ) : (signalOuterV n).PosDef := by
    rw [signalOuterV_def]; exact Matrix.posDef_diagonal_iff.mpr (signalOuterV_pos n)
  have hcomm (n : ℕ) : Commute (signalOuterS n) (signalOuterV n) := by
    rw [signalOuterS_def, signalOuterV_def]; exact commute_diagonal _ _
  have hpos_S : ∀ n, ∀ W ∈ ({signalOuterS n} : Set _), W.PosDef := fun n W hW ↦ hW ▸ hS_pd n
  have hpos_pair : ∀ n, ∀ W ∈ ({signalOuterS n, signalOuterV n} : Set _), W.PosDef := by
    intro n W hW; rcases hW with rfl | rfl <;> [exact hS_pd n; exact hV_pd n]
  have hL_pos : 0 < L := by
    have h1 := klScalarDiv_nonneg (show (0 : ℝ) < 10001 / 10000 by norm_num)
    have h2 := klScalarDiv_pos (show (0 : ℝ) < 1000 by norm_num) (by norm_num)
    dsimp [L]; positivity
  let a : ℝ := klScalarDiv (10001 / 10000)
  let b : ℝ := klScalarDiv 1000
  have h1S_kl (n : ℕ) : 2 * klDivOne (1 + signalOuterS n) =
      ((n / 2 : ℕ) : ℝ) * a + ((n - n / 2 : ℕ) : ℝ) * b := by
    rw [signalOuterS_one_add n, two_mul_klDivOne_diagonal (fun _ ↦ by split_ifs <;> norm_num)]
    simp_rw [apply_ite klScalarDiv]
    exact sum_ite_lt n (n / 2) (Nat.div_le_self n 2) a b
  have h1V_kl (n : ℕ) : 2 * klDivOne (1 + signalOuterV n) =
      ((n / 2 : ℕ) : ℝ) * b + ((n - n / 2 : ℕ) : ℝ) * a := by
    rw [signalOuterV_one_add n, two_mul_klDivOne_diagonal (fun _ ↦ by split_ifs <;> norm_num)]
    simp_rw [apply_ite klScalarDiv]
    exact sum_ite_lt n (n / 2) (Nat.div_le_self n 2) b a
  have hI_pair :
      AssumptionI (fun p : Bool ↦ fun n ↦
        1 + if p then signalOuterS n else signalOuterV n) (fun _ ↦ L) := by
    rw [assumptionI_iff]
    refine ⟨fun _ ↦ hL_pos, fun p n ↦ by
      cases p <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact posDef_one_add_of_posSemidef (hV_pd n).posSemidef
      · exact posDef_one_add_of_posSemidef (hS_pd n).posSemidef, ?_⟩
    intro ε hε
    let K : ℝ := |a - b| + 1
    obtain ⟨N0, hN0⟩ := exists_nat_gt (K / ε)
    refine ⟨max N0 1, fun n hn p hpd ↦ ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right N0 1) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hK_lt : K < (n : ℝ) * ε :=
      (div_lt_iff₀ hε).mp (lt_of_lt_of_le hN0 (Nat.cast_le.mpr (le_trans (le_max_left _ 1) hn)))
    have hkl_sum : ∑ i : Fin n, klScalarDiv (hpd.1.eigenvalues i) =
        2 * klDivOne (1 + if p then signalOuterS n else signalOuterV n) := by
      rw [klDivOne_eq_sum_eigenvalues hpd]; ring
    rw [hkl_sum]
    have h_half_diff : |((n / 2 : ℕ) : ℝ) - ((n - n / 2 : ℕ) : ℝ)| ≤ 1 := by
      have h1 : ((n / 2 : ℕ) : ℝ) ≤ ((n - n / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n / 2 ≤ n - n / 2)
      have h2 : ((n - n / 2 : ℕ) : ℝ) ≤ ((n / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : n - n / 2 ≤ n / 2 + 1)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h_add_nat : ((n / 2 : ℕ) : ℝ) + ((n - n / 2 : ℕ) : ℝ) = (n : ℝ) := by
      rw [Nat.cast_sub (Nat.div_le_self n 2)]; ring
    have hbound {W : Matrix (Fin n) (Fin n) ℝ} (x y : ℝ) (hx : |x - y| = |a - b|)
        (hval : 2 * klDivOne (1 + W) = ((n / 2 : ℕ) : ℝ) * x + ((n - n / 2 : ℕ) : ℝ) * y)
        (hLxy : L = (1 / 2 : ℝ) * (x + y)) :
        |(n : ℝ)⁻¹ * (2 * klDivOne (1 + W)) - L| < ε := by
      have hdiff : (n : ℝ)⁻¹ * (2 * klDivOne (1 + W)) - L =
          (n : ℝ)⁻¹ * (2⁻¹ * (((n / 2 : ℕ) : ℝ) - ((n - n / 2 : ℕ) : ℝ)) * (x - y)) := by
        rw [hval, hLxy]
        have h1 : (n : ℝ)⁻¹ * (((n / 2 : ℕ) : ℝ) * x + ((n - n / 2 : ℕ) : ℝ) * y) -
            (1 / 2 : ℝ) * (x + y) =
            (n : ℝ)⁻¹ * (((n / 2 : ℕ) : ℝ) * x + ((n - n / 2 : ℕ) : ℝ) * y -
              (n : ℝ) * ((1 / 2 : ℝ) * (x + y))) := by field_simp [hn_pos.ne']
        rw [h1, ← h_add_nat]; congr 1; ring
      rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hn_pos), abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), hx]
      have hle_K : 2⁻¹ * |((n / 2 : ℕ) : ℝ) - ((n - n / 2 : ℕ) : ℝ)| * |a - b| ≤ K := by
        have hstep : 2⁻¹ * |((n / 2 : ℕ) : ℝ) - ((n - n / 2 : ℕ) : ℝ)| * |a - b| ≤
            2⁻¹ * 1 * |a - b| := by gcongr
        dsimp [K]; linarith [abs_nonneg (a - b)]
      exact (mul_le_mul_of_nonneg_left hle_K (inv_nonneg.mpr hn_pos.le)).trans_lt
        (by rwa [inv_mul_lt_iff₀ hn_pos])
    cases p <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact hbound b a (abs_sub_comm b a) (h1V_kl n) (by dsimp [L, a, b]; ring)
    · exact hbound a b rfl (h1S_kl n) rfl
  have hIII_pair : AssumptionIII
      (fun b : Bool ↦ fun n ↦ if b then signalOuterS n else signalOuterV n) (fun _ ↦ L) :=
    (assumptionIII_def _ _).mpr ⟨fun b n ↦ by
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact hV_pd n
      · exact hS_pd n, hI_pair⟩
  have hIII_S : AssumptionIII (fun _ : Unit ↦ signalOuterS) (fun _ ↦ L) := by
    have hIp := (assumptionI_iff _ _).mp hI_pair
    refine (assumptionIII_def _ _).mpr ⟨fun _ n ↦ hS_pd n, (assumptionI_iff _ _).mpr ?_⟩
    exact ⟨fun _ ↦ hIp.1 true, fun _ n ↦ hIp.2.1 true n, fun ε hε ↦
      let ⟨N, hN⟩ := hIp.2.2 ε hε; ⟨N, fun n hn _ hpd ↦ hN n hn true hpd⟩⟩
  exact ⟨hIII_S, hIII_pair, assumptionIV_of_posSemidef hpos_S,
    assumptionIV_of_posSemidef hpos_pair, fun n ↦ ⟨hS_pd n, hV_pd n, hcomm n⟩⟩

/-- For any `0 < α < 1`, `{signalOuterS n, signalOuterV n}` belongs to `SignalMinimaxRateClass`
with reference `signalOuterS n` (achieved via the intersection of the two LRT regions). -/
theorem signalOuter_minimaxRateClass {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    SignalMinimaxRateClass α signalOuterS (fun n ↦ {signalOuterS n, signalOuterV n}) := by
  let L : ℝ := (1 / 2 : ℝ) * (klScalarDiv (10001 / 10000) + klScalarDiv 1000)
  obtain ⟨hIII_S, hIII_pair, hIV_S, _, hpd⟩ := signalOuter_assumptions
  have hpos : ∀ n, ∀ W ∈ ({signalOuterS n, signalOuterV n} : Set _), W.PosDef := by
    intro n W hW; rcases hW with rfl | rfl <;> [exact (hpd n).1; exact (hpd n).2.1]
  have hI_S : AssumptionI (fun _ : Unit ↦ fun n ↦ 1 + signalOuterS n) (fun _ ↦ L) :=
    ((assumptionIII_def _ _).mp hIII_S).2
  have hII_S : AssumptionII (fun n ↦ {1 + signalOuterS n}) := by
    simpa only [image_one_add_singleton] using ((assumptionIV_def _).mp hIV_S).2
  have hI_V : AssumptionI (fun _ : Unit ↦ fun n ↦ 1 + signalOuterV n) (fun _ ↦ L) := by
    have hIp := (assumptionI_iff _ _).mp ((assumptionIII_def _ _).mp hIII_pair).2
    refine (assumptionI_iff _ _).mpr ⟨fun _ ↦ hIp.1 false, fun _ n ↦ hIp.2.1 false n, ?_⟩
    intro ε hε; obtain ⟨N, hN⟩ := hIp.2.2 ε hε; exact ⟨N, fun n hn _ hpd ↦ hN n hn false hpd⟩
  have hII_V : AssumptionII (fun n ↦ {1 + signalOuterV n}) := by
    simpa only [image_one_add_singleton] using assumptionII_one_add_of_posSemidef
      fun n W hW ↦ (Set.mem_singleton_iff.mp hW) ▸ (hpd n).2.1.posSemidef
  have h1S_pd (n : ℕ) := posDef_one_add_of_posSemidef (hpd n).1.posSemidef
  have h1V_pd (n : ℕ) := posDef_one_add_of_posSemidef (hpd n).2.1.posSemidef
  have hlim_S := tendsto_log_simpleMissProb_div_n hI_S hII_S hα0 hα1
  let D : ∀ n, Set (EuclideanSpace ℝ (Fin n)) := fun n ↦
    acceptRegion (1 + signalOuterS n)
      (klDivOne (1 + signalOuterS n) - mu0 (α / 2) (1 + signalOuterS n)) ∩
    acceptRegion (1 + signalOuterV n)
      (klDivOne (1 + signalOuterV n) - mu0 (α / 2) (1 + signalOuterV n))
  have hDm (n : ℕ) : MeasurableSet (D n) :=
    (measurableSet_acceptRegion _ _).inter (measurableSet_acceptRegion _ _)
  have hDα (n : ℕ) : falseAlarmProb (D n) ≤ α := by
    have hA₁ := falseAlarmProb_acceptRegion_mu0_le (half_pos hα0) (by linarith) (1 + signalOuterS n)
    have hA₂ := falseAlarmProb_acceptRegion_mu0_le (half_pos hα0) (by linarith) (1 + signalOuterV n)
    rw [falseAlarmProb_def, Set.compl_inter]
    exact (measureReal_union_le _ _).trans (by
      rw [← falseAlarmProb_def, ← falseAlarmProb_def]; linarith)
  have hupper_seq (n : ℕ) :
      missProb (D n) { 1 + W | W ∈ ({signalOuterS n, signalOuterV n} : Set _) } ≤
        max (Real.exp (-klDivOne (1 + signalOuterS n) + mu0 (α / 2) (1 + signalOuterS n)))
          (Real.exp (-klDivOne (1 + signalOuterV n) + mu0 (α / 2) (1 + signalOuterV n))) := by
    rw [missProb_def]
    refine csSup_le ⟨_, 1 + signalOuterS n, ⟨signalOuterS n, Set.mem_insert _ _, rfl⟩, rfl⟩ ?_
    rintro _ ⟨_, ⟨W, hW, rfl⟩, rfl⟩
    rcases hW with rfl | rfl
    · have hm : missProbMatrix (D n) (1 + signalOuterS n) ≤ missProbMatrix (acceptRegion
          (1 + signalOuterS n) (klDivOne (1 + signalOuterS n) -
            mu0 (α / 2) (1 + signalOuterS n))) (1 + signalOuterS n) := by
        rw [missProbMatrix_def, missProbMatrix_def]
        exact measureReal_mono Set.inter_subset_left (measure_ne_top _ _)
      exact hm.trans ((missProbMatrix_acceptRegion_le_exp (h1S_pd n) _).trans (le_max_left _ _))
    · have hm : missProbMatrix (D n) (1 + signalOuterV n) ≤ missProbMatrix (acceptRegion
          (1 + signalOuterV n) (klDivOne (1 + signalOuterV n) -
            mu0 (α / 2) (1 + signalOuterV n))) (1 + signalOuterV n) := by
        rw [missProbMatrix_def, missProbMatrix_def]
        exact measureReal_mono Set.inter_subset_right (measure_ne_top _ _)
      exact hm.trans ((missProbMatrix_acceptRegion_le_exp (h1V_pd n) _).trans (le_max_right _ _))
  have hmuS := tendsto_mu0_div_n_zero_of_singleton hI_S hII_S (half_pos hα0) (by linarith)
  have hmuV := tendsto_mu0_div_n_zero_of_singleton hI_V hII_V (half_pos hα0) (by linarith)
  have hlim_up : Tendsto (fun n : ℕ ↦
      max (-(n : ℝ)⁻¹ * klDivOne (1 + signalOuterS n) +
          (n : ℝ)⁻¹ * mu0 (α / 2) (1 + signalOuterS n))
        (-(n : ℝ)⁻¹ * klDivOne (1 + signalOuterV n) +
          (n : ℝ)⁻¹ * mu0 (α / 2) (1 + signalOuterV n)))
      atTop (𝓝 (-L / 2)) := by
    simpa only [add_zero, max_self] using
      ((tendsto_stein_limit hI_S hII_S).1.add hmuS).max
        ((tendsto_stein_limit hI_V hII_V).1.add hmuV)
  have hlim_mm : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (minimaxMissProb α
      { 1 + W | W ∈ ({signalOuterS n, signalOuterV n} : Set _) })) atTop (𝓝 (-L / 2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_S hlim_up ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n _
      have hsm_pos := simpleMissProb_pos hα0.le hα1 (h1S_pd n)
      have hmm_ge := simpleMissProb_le_minimaxMissProb hα0.le
        (show 1 + signalOuterS n ∈ { 1 + W | W ∈ ({signalOuterS n, signalOuterV n} : Set _) }
          from ⟨signalOuterS n, Set.mem_insert _ _, rfl⟩)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hsm_pos hmm_ge)
        (inv_nonneg.mpr (Nat.cast_nonneg n))
    · filter_upwards [eventually_ge_atTop 1] with n _
      have hne : ({ 1 + W | W ∈ ({signalOuterS n, signalOuterV n} : Set _) } :
          Set (Matrix (Fin n) (Fin n) ℝ)).Nonempty :=
        ⟨1 + signalOuterS n, signalOuterS n, Set.mem_insert _ _, rfl⟩
      have hmm_pos : 0 < minimaxMissProb α
          { 1 + W | W ∈ ({signalOuterS n, signalOuterV n} : Set _) } :=
        (simpleMissProb_pos hα0.le hα1 (h1S_pd n)).trans_le
          (simpleMissProb_le_minimaxMissProb hα0.le ⟨signalOuterS n, Set.mem_insert _ _, rfl⟩)
      have hmm_le := (minimaxMissProb_le_missProb hne (hDm n) (hDα n)).trans (hupper_seq n)
      rcases le_max_iff.mp hmm_le with h1 | h2
      · have hl := mul_le_mul_of_nonneg_left (Real.log_le_log hmm_pos h1)
            (inv_nonneg.mpr (Nat.cast_nonneg n))
        rw [Real.log_exp] at hl; exact le_max_of_le_left (hl.trans_eq (by ring))
      · have hr := mul_le_mul_of_nonneg_left (Real.log_le_log hmm_pos h2)
            (inv_nonneg.mpr (Nat.cast_nonneg n))
        rw [Real.log_exp] at hr; exact le_max_of_le_right (hr.trans_eq (by ring))
  refine ⟨hpos, ?_⟩
  rw [minimaxRateClass_def]
  exact ⟨fun n ↦ ⟨signalOuterS n, Set.mem_insert _ _, rfl⟩,
    fun n _ ⟨W, hW, hEq⟩ ↦ hEq ▸ posDef_one_add_of_posSemidef (hpos n W hW).posSemidef,
    -L / 2, hlim_S, hlim_mm⟩

/-- Exponential decay of `tFactor (signalOuterS n) (signalOuterV n)` (`≤ exp(-n)` for all `n`),
violating `tFactor ≥ exp(-o(n))`. -/
theorem signalOuter_tFactor_exponential_decay (n : ℕ) :
    tFactor (signalOuterS n) (signalOuterV n) ≤ Real.exp (-((1 : ℝ) * (n : ℝ))) := by
  rw [signalOuterS_def, signalOuterV_def,
    tFactor_diagonal_eq (signalOuterS_pos n) (signalOuterV_pos n)]
  let f₁ : ℝ := 1 + (999 - 1 / 10000 : ℝ) * (1 / 10000) / (1 + 1 / 10000) ^ 2
  let f₂ : ℝ := 1 + (1 / 10000 - 999 : ℝ) * 999 / (1 + 999) ^ 2
  have hf₁_pos : 0 < f₁ := by dsimp [f₁]; norm_num
  have hf₂_pos : 0 < f₂ := by dsimp [f₂]; norm_num
  have hf₂_le1 : f₂ ≤ 1 := by dsimp [f₂]; norm_num
  have hf₂_le_27 : f₂ ≤ 1 / 27 := by dsimp [f₂]; norm_num
  have hprod_le_27 : f₁ * f₂ ≤ 1 / 27 := by dsimp [f₁, f₂]; norm_num
  have hpt (i : Fin n) :
      (1 + ((if (i : ℕ) < n / 2 then (999 : ℝ) else 1 / 10000) -
          (if (i : ℕ) < n / 2 then (1 / 10000 : ℝ) else 999)) *
          (if (i : ℕ) < n / 2 then (1 / 10000 : ℝ) else 999) /
          (1 + (if (i : ℕ) < n / 2 then (1 / 10000 : ℝ) else 999)) ^ 2) =
        if (i : ℕ) < n / 2 then f₁ else f₂ := by
    split_ifs <;> simp only [f₁, f₂]
  simp_rw [hpt, prod_ite_lt n (n / 2) (Nat.div_le_self n 2)]
  have hexp_inv : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 1) Real.exp_one_lt_three.le
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have hn_eq : n = 0 := by omega
    subst hn_eq; simp
  · simp only [Nat.reduceDiv, pow_zero, one_mul, tsub_zero, pow_one, Nat.cast_one, mul_one]
    exact hf₂_le_27.trans (le_trans (by norm_num) hexp_inv)
  · have hnk : n / 2 ≤ n - n / 2 := by omega
    have h3k : n ≤ 3 * (n / 2) := by omega
    have hstep1 : f₁ ^ (n / 2) * f₂ ^ (n - n / 2) ≤ (f₁ * f₂) ^ (n / 2) := by
      calc f₁ ^ (n / 2) * f₂ ^ (n - n / 2)
          ≤ f₁ ^ (n / 2) * f₂ ^ (n / 2) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hf₂_pos.le hf₂_le1 hnk) (by positivity)
        _ = (f₁ * f₂) ^ (n / 2) := (mul_pow _ _ _).symm
    have hstep2 : (f₁ * f₂) ^ (n / 2) ≤ (1 / 3 : ℝ) ^ n := by
      calc (f₁ * f₂) ^ (n / 2)
          ≤ ((1 / 3 : ℝ) ^ 3) ^ (n / 2) :=
            pow_le_pow_left₀ (mul_nonneg hf₁_pos.le hf₂_pos.le)
              (hprod_le_27.trans (by norm_num)) _
        _ = (1 / 3 : ℝ) ^ (3 * (n / 2)) := by rw [← pow_mul]
        _ ≤ (1 / 3 : ℝ) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) h3k
    have hstep3 : (1 / 3 : ℝ) ^ n ≤ Real.exp (-((1 : ℝ) * (n : ℝ))) := by
      calc (1 / 3 : ℝ) ^ n
          ≤ (Real.exp (-1)) ^ n := pow_le_pow_left₀ (by norm_num) hexp_inv n
        _ = Real.exp (-((1 : ℝ) * (n : ℝ))) := by rw [← Real.exp_nat_mul]; ring_nf
    exact hstep1.trans (hstep2.trans hstep3)

private lemma weighted_sq_chebyshev_noiseLaw {n : ℕ} (w : Fin n → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    (noiseLaw n).real { y : EuclideanSpace ℝ (Fin n) |
        ε ≤ |∑ i : Fin n, w i * (y i) ^ 2 - ∑ i : Fin n, w i| } ≤
      2 * (n : ℝ) / ε ^ 2 := by
  let μ : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)
  have hnoise_pi : noiseLaw n = μ.map (WithLp.toLp 2) := by
    rw [noiseLaw_def, multivariateGaussian_one_eq_map_pi 0]; simp [μ]
  have hmap_eq :
      (noiseLaw n).real { y : EuclideanSpace ℝ (Fin n) |
          ε ≤ |∑ i : Fin n, w i * (y i) ^ 2 - ∑ i : Fin n, w i| } =
        μ.real { x : Fin n → ℝ | ε ≤ |∑ i : Fin n, w i * (x i) ^ 2 - ∑ i : Fin n, w i| } := by
    have hm : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦
        |∑ i : Fin n, w i * (y i) ^ 2 - ∑ i : Fin n, w i|) := by fun_prop
    rw [hnoise_pi, measureReal_def]
    change ((μ.map (WithLp.toLp 2))
        ((fun y : EuclideanSpace ℝ (Fin n) ↦
          |∑ i : Fin n, w i * (y i) ^ 2 - ∑ i : Fin n, w i|) ⁻¹' Set.Ici ε)).toReal = _
    rw [Measure.map_apply (by fun_prop) (hm measurableSet_Ici), measureReal_def]
    congr 2
  rw [hmap_eq]
  let X : Fin n → (Fin n → ℝ) → ℝ := fun i x ↦ (x i) ^ 2
  have hmp (i : Fin n) : MeasurePreserving (fun x : Fin n → ℝ ↦ x i) μ (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i
  have hint4 : Integrable (fun t : ℝ ↦ t ^ 4) (gaussianReal 0 1) := by
    simpa [Real.norm_eq_abs, pow_abs, Even.pow_abs (by decide : Even 4)] using
      (memLp_id_gaussianReal 4).integrable_norm_pow (by norm_num)
  have hmem_t : MemLp (fun t : ℝ ↦ t ^ 2) 2 (gaussianReal 0 1) := by
    rw [memLp_two_iff_integrable_sq_norm (Continuous.aestronglyMeasurable (by continuity))]
    simpa [Real.norm_eq_abs, sq_abs, show (2 : ℕ) * 2 = 4 by rfl, ← pow_mul] using hint4
  have hX_mem (i : Fin n) : MemLp (X i) 2 μ := hmem_t.comp_measurePreserving (hmp i)
  have hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ := fun i j hij ↦
    ((iIndepFun_pi (μ := fun _ : Fin n ↦ gaussianReal 0 1) (X := fun _ (t : ℝ) ↦ t)
      (fun _ ↦ measurable_id.aemeasurable)).indepFun hij).comp
      (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hmean_t : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa using integral_sq_gaussianReal 0 1
  have hvar_t : ∫ t : ℝ, (t ^ 2 - 1) ^ 2 ∂gaussianReal 0 1 = 2 := by
    have h4 : ∫ t : ℝ, t ^ 4 ∂gaussianReal 0 1 = 3 := by
      simpa using integral_sub_pow_four_gaussianReal 0 1
    have hint2 : Integrable (fun t : ℝ ↦ 2 * t ^ 2) (gaussianReal 0 1) :=
      (hmem_t.integrable one_le_two).const_mul 2
    have hsub : Integrable (fun t : ℝ ↦ t ^ 4 - 2 * t ^ 2) (gaussianReal 0 1) := hint4.sub hint2
    rw [show (fun t : ℝ ↦ (t ^ 2 - 1) ^ 2) = fun t ↦ (t ^ 4 - 2 * t ^ 2) + 1 from by ext; ring,
      integral_add hsub (integrable_const 1), integral_sub hint4 hint2,
      integral_const_mul, integral_const, probReal_univ, one_smul, h4, hmean_t]
    ring
  have hcoord (i : Fin n) : ∫ x, X i x ∂μ = 1 := by
    have h := integral_map (μ := μ) (φ := fun x : Fin n → ℝ ↦ x i) (f := fun t : ℝ ↦ t ^ 2)
      (measurable_pi_apply i).aemeasurable (continuous_pow 2).aestronglyMeasurable
    simpa [X, (hmp i).map_eq, hmean_t] using h.symm
  have hmean_sum : ∫ x, ∑ i : Fin n, w i * X i x ∂μ = ∑ i : Fin n, w i := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ ((hX_mem i).integrable one_le_two).const_mul _]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, hcoord i, mul_one]
  have hvar_coord (i : Fin n) : Var[X i; μ] = 2 := by
    rw [variance_eq_integral ((measurable_id.pow_const 2).comp
      (measurable_pi_apply i)).aemeasurable, hcoord i]
    have h := integral_map (μ := μ) (φ := fun x : Fin n → ℝ ↦ x i)
      (f := fun t : ℝ ↦ (t ^ 2 - 1) ^ 2) (measurable_pi_apply i).aemeasurable
      (((continuous_pow 2).sub continuous_const).pow 2).aestronglyMeasurable
    simpa [X, (hmp i).map_eq, hvar_t] using h.symm
  have hcheb := TauCeti.Probability.measure_weighted_coordinate_sum_sub_mean_ge
    w hX_mem hindep hε
  simp only [hmean_sum, hvar_coord] at hcheb
  have hw_sq_sum : ∑ i : Fin n, w i ^ 2 * 2 ≤ 2 * (n : ℝ) := by
    calc ∑ i : Fin n, w i ^ 2 * 2
        ≤ ∑ _i : Fin n, (2 : ℝ) := Finset.sum_le_sum fun i _ ↦ by nlinarith [hw0 i, hw1 i]
      _ = 2 * (n : ℝ) := by simp [mul_comm]
  have hto : μ.real { x : Fin n → ℝ | ε ≤ |∑ i : Fin n, w i * (x i) ^ 2 - ∑ i : Fin n, w i| } ≤
      (∑ i : Fin n, w i ^ 2 * 2) / ε ^ 2 := by
    rw [measureReal_def]
    simpa [X, ENNReal.toReal_ofReal (by positivity : 0 ≤ (∑ i : Fin n, w i ^ 2 * 2) / ε ^ 2)]
      using ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
  exact hto.trans (div_le_div_of_nonneg_right hw_sq_sum (sq_nonneg ε))

private lemma exp_neg_nine_eighths_le_gaussianReal_Icc :
    Real.exp (-9 / 8 : ℝ) ≤ (gaussianReal 0 1).real (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
  have hsqrt_lt : √(2 * Real.pi) < Real.exp 1 := by
    have hpi : 2 * Real.pi < (Real.exp 1) ^ 2 := by
      have h1 : 2 * Real.pi < 6.3 := by linarith [Real.pi_lt_d2]
      have h3 : (2.71 : ℝ) ^ 2 < (Real.exp 1) ^ 2 :=
        sq_lt_sq' (by linarith [Real.exp_one_gt_d9]) (by linarith [Real.exp_one_gt_d9])
      linarith
    have hsqrt := Real.sqrt_lt_sqrt (by positivity) hpi
    rwa [Real.sqrt_sq (Real.exp_pos 1).le] at hsqrt
  have hconst_le : Real.exp (-1 : ℝ) ≤ (√(2 * Real.pi))⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hsqrt_lt.le
  have hpt : ∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      ENNReal.ofReal (Real.exp (-9 / 8 : ℝ)) ≤ gaussianPDF 0 1 x := by
    intro x hx
    rw [gaussianPDF_def]
    refine ENNReal.ofReal_le_ofReal ?_
    have hgf : Real.exp (-9 / 8 : ℝ) ≤ gaussianPDFReal 0 1 x := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one]
      have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith [hx.1, hx.2]
      have hexp_x : Real.exp (-1 / 8 : ℝ) ≤ Real.exp (-(x ^ 2 / 2)) :=
        Real.exp_le_exp.mpr (by linarith)
      calc Real.exp (-9 / 8 : ℝ)
          = Real.exp (-1 : ℝ) * Real.exp (-1 / 8 : ℝ) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) :=
            mul_le_mul hconst_le hexp_x (Real.exp_pos _).le (by positivity)
    exact hgf
  have hmeas_le :
      ENNReal.ofReal (Real.exp (-9 / 8 : ℝ)) ≤
        (gaussianReal 0 1) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    rw [gaussianReal_apply 0 one_ne_zero (Set.Icc (-1 / 2 : ℝ) (1 / 2))]
    have hvol :
        ∫⁻ _x in Set.Icc (-1 / 2 : ℝ) (1 / 2), ENNReal.ofReal (Real.exp (-9 / 8 : ℝ)) =
          ENNReal.ofReal (Real.exp (-9 / 8 : ℝ)) := by
      rw [setLIntegral_const, Real.volume_Icc]; norm_num
    rw [← hvol]; exact setLIntegral_mono' measurableSet_Icc hpt
  have hreal := ENNReal.toReal_mono (measure_ne_top _ _) hmeas_le
  rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le, ← measureReal_def] at hreal

private lemma altLaw_box_eq_pow {n : ℕ} {v : Fin n → ℝ} (hv : ∀ i, 0 < v i) :
    (altLaw (Matrix.diagonal v)).real
        { y : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |y i| ≤ (1 / 2 : ℝ) * √(v i) } =
      ((gaussianReal 0 1).real (Set.Icc (-1 / 2 : ℝ) (1 / 2))) ^ n := by
  let L : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i ↦ √(v i))
  have hLL : L * (1 : Matrix (Fin n) (Fin n) ℝ) * Lᵀ = Matrix.diagonal v := by
    rw [Matrix.mul_one, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; exact Real.mul_self_sqrt (hv i).le
  have hmap : (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)).map
      (fun z ↦ L.toEuclideanLin z + 0) = altLaw (Matrix.diagonal v) := by
    rw [altLaw_def, TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one L 0,
      hLL, map_zero, add_zero]
  let μ : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)
  have hnoise_pi : multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ) = μ.map (WithLp.toLp 2) :=
    TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0
  let B : Set (EuclideanSpace ℝ (Fin n)) :=
    { y : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |y i| ≤ (1 / 2 : ℝ) * √(v i) }
  have hB_meas : MeasurableSet B := by
    rw [show B = ⋂ i : Fin n,
        { y : EuclideanSpace ℝ (Fin n) | |y i| ≤ (1 / 2 : ℝ) * √(v i) } from by ext y; simp [B]]
    exact MeasurableSet.iInter fun i ↦
      (continuous_abs.measurable.comp (PiLp.continuous_apply 2 _ i).measurable) measurableSet_Iic
  have hL_meas : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦ L.toEuclideanLin z + 0) :=
    (LinearMap.continuous_of_finiteDimensional L.toEuclideanLin).measurable.add_const 0
  have hpre_eq :
      (WithLp.toLp 2) ⁻¹' ((fun z : EuclideanSpace ℝ (Fin n) ↦ L.toEuclideanLin z + 0) ⁻¹' B) =
        Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    ext x
    simp only [Set.mem_preimage, add_zero, B, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc]
    refine forall_congr' fun i ↦ ?_
    have hcoord : (L.toEuclideanLin (WithLp.toLp 2 x)) i = √(v i) * x i := by
      rw [toEuclideanLin_apply_eq]; simp [L, Matrix.mulVec_diagonal]
    rw [hcoord, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (hv i)), mul_comm (√(v i)) |x i|,
      mul_le_mul_iff_left₀ (Real.sqrt_pos.mpr (hv i)), abs_le,
      show -(1 / 2 : ℝ) = -1 / 2 by norm_num]
  rw [← hmap, measureReal_def, Measure.map_apply hL_meas hB_meas, hnoise_pi,
    Measure.map_apply (by fun_prop) (hL_meas hB_meas), hpre_eq, Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow,
    measureReal_def]

/-- For every `0 < α < 1` and every level-`α` LRT sequence for `1 + signalOuterS n`,
`SignalLRTRateClass` fails against `{signalOuterS n, signalOuterV n}`. -/
theorem signalOuter_not_lrtRateClass {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {γ : ℕ → ℝ}
    (hγ : ∀ n, falseAlarmProb (acceptRegion (1 + signalOuterS n) (γ n)) ≤ α) :
    ¬ SignalLRTRateClass α signalOuterS (fun n ↦ {signalOuterS n, signalOuterV n})
      (fun n ↦ acceptRegion (1 + signalOuterS n) (γ n)) := by
  intro hlrt
  obtain ⟨hIII_S, _, hIV_S, _, _⟩ := signalOuter_assumptions
  let L : ℝ := (1 / 2 : ℝ) * (klScalarDiv (10001 / 10000) + klScalarDiv 1000)
  have hI_S : AssumptionI (fun _ : Unit ↦ fun n ↦ 1 + signalOuterS n) (fun _ ↦ L) :=
    ((assumptionIII_def _ _).mp hIII_S).2
  have hII_S : AssumptionII (fun n ↦ {1 + signalOuterS n}) := by
    simpa only [image_one_add_singleton] using ((assumptionIV_def _).mp hIV_S).2
  rw [signalLRTRateClass_def, lrtRateClass_def] at hlrt
  rcases hlrt with ⟨_, _, _, _, d, hlim_s, hlim_D⟩
  have hd_eq : d = -L / 2 :=
    tendsto_nhds_unique hlim_s (tendsto_log_simpleMissProb_div_n hI_S hII_S hα0 hα1)
  let m : ∀ n, Fin n → ℝ := fun n i ↦ if (i : ℕ) < n / 2 then (10001 / 10000 : ℝ) else 1000
  let v : ∀ n, Fin n → ℝ := fun n i ↦ if (i : ℕ) < n / 2 then (1000 : ℝ) else 10001 / 10000
  let w : ∀ n, Fin n → ℝ := fun n i ↦ 1 - (m n i)⁻¹
  have hm_pos (n : ℕ) (i : Fin n) : 0 < m n i := by dsimp [m]; split_ifs <;> norm_num
  have hv_pos (n : ℕ) (i : Fin n) : 0 < v n i := by dsimp [v]; split_ifs <;> norm_num
  have hw0 (n : ℕ) (i : Fin n) : 0 ≤ w n i := by dsimp [w, m]; split_ifs <;> norm_num
  have hw1 (n : ℕ) (i : Fin n) : w n i ≤ 1 := by dsimp [w, m]; split_ifs <;> norm_num
  have hacc_eq (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
      y ∈ acceptRegion (1 + signalOuterS n) (γ n) ↔
        ∑ i : Fin n, w n i * (y i) ^ 2 ≤ Real.log (1 + signalOuterS n).det - 2 * γ n := by
    rw [acceptRegion_def, Set.mem_ofPred_eq, llrFun_def, signalOuterS_one_add n,
      inv_diagonal (fun i ↦ (hm_pos n i).ne')]
    have hmat : Matrix.diagonal (fun i ↦ (m n i)⁻¹) - (1 : Matrix (Fin n) (Fin n) ℝ) =
        Matrix.diagonal (fun i ↦ -w n i) := by
      ext i j; by_cases hij : i = j <;> simp [w, hij]
    have hinner :
        ⟪y, (Matrix.diagonal (fun i ↦ (m n i)⁻¹) - 1).toEuclideanLin y⟫ =
          -∑ i : Fin n, w n i * (y i) ^ 2 := by
      rw [hmat, inner_toEuclideanLin_eq_dotProduct]
      simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hinner]
    constructor <;> intro h <;> linarith
  let B : ∀ n, Set (EuclideanSpace ℝ (Fin n)) := fun n ↦
    { y : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |y i| ≤ (1 / 2 : ℝ) * √(v n i) }
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 / ((1995 / 10000 : ℝ) ^ 2 * (1 - α)))
  have hB_sub : ∀ n ≥ max N0 10, B n ⊆ acceptRegion (1 + signalOuterS n) (γ n) := by
    intro n hn y hy
    have hn10 : 10 ≤ n := le_trans (le_max_right N0 10) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN0_lt : 2 / ((1995 / 10000 : ℝ) ^ 2 * (1 - α)) < (n : ℝ) :=
      lt_of_lt_of_le hN0 (Nat.cast_le.mpr (le_trans (le_max_left N0 10) hn))
    have hμ_ge : (4995 / 10000 : ℝ) * (n : ℝ) ≤ ∑ i : Fin n, w n i := by
      have hpt (i : Fin n) :
          (if (i : ℕ) < n / 2 then (0 : ℝ) else 999 / 1000) ≤ w n i := by
        dsimp [w, m]; split_ifs <;> norm_num
      have hsum_eq : ∑ i : Fin n, (if (i : ℕ) < n / 2 then (0 : ℝ) else 999 / 1000) =
          ((n - n / 2 : ℕ) : ℝ) * (999 / 1000 : ℝ) := by
        rw [sum_ite_lt n (n / 2) (Nat.div_le_self n 2) 0 (999 / 1000), mul_zero, zero_add]
      have hsum_ge := hsum_eq ▸ Finset.sum_le_sum fun i _ ↦ hpt i
      have hhalf : (n : ℝ) / 2 ≤ ((n - n / 2 : ℕ) : ℝ) := by
        have : (n : ℝ) ≤ 2 * ((n - n / 2 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : n ≤ 2 * (n - n / 2))
        linarith
      linarith
    have hR_ge : (3 / 10 : ℝ) * (n : ℝ) ≤ Real.log (1 + signalOuterS n).det - 2 * γ n := by
      by_contra hlt
      have hR_lt := not_le.mp hlt
      have hsub : acceptRegion (1 + signalOuterS n) (γ n) ⊆
          { y : EuclideanSpace ℝ (Fin n) | (1995 / 10000 : ℝ) * (n : ℝ) ≤
            |∑ i : Fin n, w n i * (y i) ^ 2 - ∑ i : Fin n, w n i| } := by
        intro z hz
        have hz' := (hacc_eq n z).mp hz
        change (1995 / 10000 : ℝ) * (n : ℝ) ≤
          |∑ i : Fin n, w n i * (z i) ^ 2 - ∑ i : Fin n, w n i|
        rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
      have hcompl_le := hγ n
      rw [falseAlarmProb_def] at hcompl_le
      have hsum : (noiseLaw n).real (acceptRegion (1 + signalOuterS n) (γ n)) +
          (noiseLaw n).real (acceptRegion (1 + signalOuterS n) (γ n))ᶜ = 1 := by
        simpa using measureReal_add_measureReal_compl (μ := noiseLaw n)
          (measurableSet_acceptRegion (1 + signalOuterS n) (γ n))
      have hcheb := weighted_sq_chebyshev_noiseLaw (w n) (hw0 n) (hw1 n)
        (show 0 < (1995 / 10000 : ℝ) * (n : ℝ) from by positivity)
      have hle := ((by linarith : 1 - α ≤ _).trans
        (measureReal_mono hsub (measure_ne_top _ _))).trans hcheb
      have hsimp : 2 * (n : ℝ) / ((1995 / 10000 : ℝ) * (n : ℝ)) ^ 2 =
          2 / ((1995 / 10000 : ℝ) ^ 2 * (n : ℝ)) := by field_simp [hn_pos.ne']
      rw [hsimp] at hle
      have hlt_1α : 2 / ((1995 / 10000 : ℝ) ^ 2 * (n : ℝ)) < 1 - α := by
        rw [div_lt_iff₀ (mul_pos (by norm_num) hn_pos)]
        have h1 := (div_lt_iff₀ (mul_pos (by norm_num) (sub_pos.mpr hα1))).mp hN0_lt
        linarith
      linarith
    have hy_le : ∑ i : Fin n, w n i * (y i) ^ 2 ≤ (3 / 10 : ℝ) * (n : ℝ) := by
      have hterm (i : Fin n) :
          w n i * (y i) ^ 2 ≤
            (1 / 4 : ℝ) * (if (i : ℕ) < n / 2 then (1 / 10 : ℝ) else 1) := by
        have hyi : (y i) ^ 2 ≤ (1 / 4 : ℝ) * v n i := by
          have habs := hy i
          have hsq : (y i) ^ 2 ≤ ((1 / 2 : ℝ) * √(v n i)) ^ 2 := by
            nlinarith [abs_nonneg (y i), sq_abs (y i)]
          rwa [mul_pow, Real.sq_sqrt (hv_pos n i).le,
            show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] at hsq
        have hwv : w n i * v n i ≤ if (i : ℕ) < n / 2 then (1 / 10 : ℝ) else 1 := by
          dsimp [w, m, v]; split_ifs <;> norm_num
        calc w n i * (y i) ^ 2
            ≤ w n i * ((1 / 4 : ℝ) * v n i) := mul_le_mul_of_nonneg_left hyi (hw0 n i)
          _ = (1 / 4 : ℝ) * (w n i * v n i) := by ring
          _ ≤ (1 / 4 : ℝ) * (if (i : ℕ) < n / 2 then (1 / 10 : ℝ) else 1) :=
              mul_le_mul_of_nonneg_left hwv (by norm_num)
      have hdiv_le : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
        have : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 2
        linarith
      have hrem_le : ((n - n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 + 1 := by
        have : ((n - n / 2 : ℕ) : ℝ) ≤ ((n / 2 : ℕ) : ℝ) + 1 := by
          exact_mod_cast (by omega : n - n / 2 ≤ n / 2 + 1)
        linarith
      have hn10_r : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
      calc ∑ i : Fin n, w n i * (y i) ^ 2
          ≤ ∑ i : Fin n, (1 / 4 : ℝ) * (if (i : ℕ) < n / 2 then (1 / 10 : ℝ) else 1) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (1 / 4 : ℝ) * (((n / 2 : ℕ) : ℝ) * (1 / 10 : ℝ) + ((n - n / 2 : ℕ) : ℝ) * 1) := by
            rw [← Finset.mul_sum, sum_ite_lt n (n / 2) (Nat.div_le_self n 2)]
        _ ≤ (1 / 4 : ℝ) * (((n : ℝ) / 2) * (1 / 10 : ℝ) + ((n : ℝ) / 2 + 1)) := by linarith
        _ ≤ (3 / 10 : ℝ) * (n : ℝ) := by linarith
    exact (hacc_eq n y).mpr (hy_le.trans hR_ge)
  have hlog_lb : ∀ᶠ n : ℕ in atTop,
      -(9 / 8 : ℝ) ≤ (n : ℝ)⁻¹ * Real.log (missProb (acceptRegion (1 + signalOuterS n) (γ n))
        { 1 + W | W ∈ ({signalOuterS n, signalOuterV n} : Set _) }) := by
    filter_upwards [eventually_ge_atTop (max N0 10)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) :=
      Nat.cast_pos.mpr (by have := le_trans (le_max_right N0 10) hn; omega)
    have hV_mem : 1 + signalOuterV n ∈
        { 1 + W | W ∈ ({signalOuterS n, signalOuterV n} : Set _) } :=
      ⟨signalOuterV n, Set.mem_insert_of_mem _ rfl, rfl⟩
    have hstep1 : Real.exp (-(9 / 8 : ℝ) * (n : ℝ)) ≤
        ((gaussianReal 0 1).real (Set.Icc (-1 / 2 : ℝ) (1 / 2))) ^ n := by
      calc Real.exp (-(9 / 8 : ℝ) * (n : ℝ))
          = (Real.exp (-9 / 8 : ℝ)) ^ n := by
            rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ ((gaussianReal 0 1).real (Set.Icc (-1 / 2 : ℝ) (1 / 2))) ^ n :=
            pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_nine_eighths_le_gaussianReal_Icc n
    have hstep2 : ((gaussianReal 0 1).real (Set.Icc (-1 / 2 : ℝ) (1 / 2))) ^ n =
        (altLaw (1 + signalOuterV n)).real (B n) := by
      rw [signalOuterV_one_add n, altLaw_box_eq_pow (hv_pos n)]
    have hstep3 : (altLaw (1 + signalOuterV n)).real (B n) ≤
        missProbMatrix (acceptRegion (1 + signalOuterS n) (γ n)) (1 + signalOuterV n) := by
      rw [missProbMatrix_def]; exact measureReal_mono (hB_sub n hn) (measure_ne_top _ _)
    have hmiss := hstep1.trans (hstep2 ▸ hstep3.trans (missProbMatrix_le_missProb hV_mem))
    have hlog := Real.log_le_log (Real.exp_pos _) hmiss
    rw [Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hn_pos.le)
    rwa [show (n : ℝ)⁻¹ * (-(9 / 8 : ℝ) * (n : ℝ)) = -(9 / 8 : ℝ) by
      field_simp [hn_pos.ne']] at hmul
  have hd_ge : -(9 / 8 : ℝ) ≤ d := ge_of_tendsto hlim_D hlog_lb
  have hL_gt : (5 / 2 : ℝ) < L := by
    have hexp6 : Real.exp 6 < 1000 := by
      calc Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
        _ < (3 : ℝ) ^ 6 := pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos _).le (by norm_num)
        _ < 1000 := by norm_num
    have hlog1000 : (6 : ℝ) < Real.log 1000 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp6
    have hkl1000 : (5 : ℝ) < klScalarDiv 1000 := by rw [klScalarDiv_def]; linarith
    have hkl_nn := klScalarDiv_nonneg (show (0 : ℝ) < 10001 / 10000 by norm_num)
    dsimp [L]; linarith
  linarith

/-- **Refutation of Corollary 2 outer equality (Eq. (88)) and LRT optimality**:
Under all standing hypotheses (`AssumptionIII`, `AssumptionIV`, `PosDef`, `Commute`, `0 < α < 1`),
`{signalOuterS n, signalOuterV n}` belongs to `SignalMinimaxRateClass` with reference
`signalOuterS n`, yet `tFactor (signalOuterS n) (signalOuterV n)` decays exponentially
(`≤ exp(-n)`) and every level-`α` LRT region for `1 + signalOuterS n` fails
`SignalLRTRateClass`. -/
theorem corollary_2_outer_equality_refuted {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let L : ℝ := (1 / 2 : ℝ) * (klScalarDiv (10001 / 10000) + klScalarDiv 1000)
    AssumptionIII (fun _ : Unit ↦ signalOuterS) (fun _ ↦ L) ∧
    AssumptionIII (fun b : Bool ↦ fun n ↦ if b then signalOuterS n else signalOuterV n)
      (fun _ ↦ L) ∧
    AssumptionIV (fun n ↦ {signalOuterS n, signalOuterV n}) ∧
    (∀ n, Commute (signalOuterS n) (signalOuterV n)) ∧
    SignalMinimaxRateClass α signalOuterS (fun n ↦ {signalOuterS n, signalOuterV n}) ∧
    (∃ c > 0, ∀ n, tFactor (signalOuterS n) (signalOuterV n) ≤ Real.exp (-(c * (n : ℝ)))) ∧
    (∀ γ : ℕ → ℝ, (∀ n, falseAlarmProb (acceptRegion (1 + signalOuterS n) (γ n)) ≤ α) →
      ¬ SignalLRTRateClass α signalOuterS (fun n ↦ {signalOuterS n, signalOuterV n})
        (fun n ↦ acceptRegion (1 + signalOuterS n) (γ n))) := by
  obtain ⟨hIII_S, hIII_pair, _, hIV_pair, hpd⟩ := signalOuter_assumptions
  exact ⟨hIII_S, hIII_pair, hIV_pair, fun n ↦ (hpd n).2.2,
    signalOuter_minimaxRateClass hα0 hα1, ⟨1, one_pos, signalOuter_tFactor_exponential_decay⟩,
    fun _ hγ ↦ signalOuter_not_lrtRateClass hα0 hα1 hγ⟩

end Papers.arxiv_2104_06355

end
