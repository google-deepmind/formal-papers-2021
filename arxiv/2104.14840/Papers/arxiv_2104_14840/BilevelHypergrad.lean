module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhishuai Guo, Yi Xu, Wotao Yin, Rong Jin, and Tianbao Yang, "A Novel Convergence Analysis for
Algorithms of the Adam Family and Beyond", arXiv:2104.14840 (v7),
https://arxiv.org/abs/2104.14840. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Papers.arxiv_2104_14840.AdamFamily
public import Papers.arxiv_2104_14840.DualSidePL

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Bilevel Hypergradient Foundations and Randomized Neumann Inverse-Hessian Estimation

Formalizes the deterministic bilevel hypergradient calculus, smoothness constants, outer-loop
smooth descent, and randomized Neumann inverse-Hessian estimator from Appendix H of
Guo–Xu–Yin–Jin–Yang (`arXiv:2104.14840v7`) on real Hilbert spaces and `EuclideanSpace ℝ (Fin d)`.

## Main declarations

* **Operator bounds & Neumann inversion**: `IsLoewnerBounds`,
  `opNorm_le_of_isSelfAdjoint_inner_le`, `opNorm_le_of_isLoewnerBounds`,
  `opNorm_id_sub_smul_le_of_isLoewnerBounds`, `opNorm_id_sub_smul_le_one_of_isLoewnerBounds`,
  `isSelfAdjoint_inv_of_isSelfAdjoint`, `neumannPartialSum`, `neumannInv`,
  `comp_neumannInv_eq_one`, `neumannInv_comp_eq_one`, `eq_neumannInv_of_comp_eq_one`,
  `eq_neumannInv_of_eq_one_comp`, `neumannInv_congr_scale`, `opNorm_inv_le_of_isLoewnerBounds`,
  `opNorm_neumannInv_le`, `opNorm_inv_sub_inv_le`, `opNorm_neumannPartialSum_sub_inv_le`.
* **Bilevel argmin, hypergradient, and smoothness**: `bilevelArgmin`,
  `bilevelArgmin_stronglyConvex`, `bilevelArgmin_lipschitz`, `grad_bilevelArgmin_eq_zero`,
  `hasFDerivAt_bilevelArgmin`, `bilevelApproxGrad`, `bilevelHypergrad`, `hasFDerivAt_bilevelObj`,
  `hasFDerivAt_bilevelObj_argmin`, `bilevelC0`, `bilevelLF`,
  `norm_bilevelApproxGrad_sub_sq_le_joint`, `norm_bilevelApproxGrad_sub_sq_le`,
  `norm_bilevelHypergrad_sub_sq_le`, `norm_bilevelHypergrad_sub_le`, `hasLipschitzGrad_bilevelObj`.
* **Outer smooth descent**: `sbo_smooth_descent_le`, `integral_sbo_smooth_descent_le`.
* **Randomized Neumann estimator**: `neumannProd`, `neumannInvEst`, `opNorm_neumannProd_le_one`,
  `opNorm_neumannInvEst_le`, `opNorm_inv_sub_neumannInvEst_le`, `integrable_neumannProd`,
  `integral_neumannProd_eq_pow`, `indepFun_neumannProd_of_iIndepFun`,
  `integral_neumannInvEst_eq_neumannPartialSum`, `opNorm_integral_neumannInvEst_sub_inv_le`,
  `opNorm_integral_neumannInvEst_sub_inv_le_of_iIndepFun`.
* **Counterexample & witness**: `exists_neumann_one_indexed_counterexample`,
  `exists_bilevelHypergrad_witness` (all in `namespace Papers.«arxiv-2104.14840»`).

## Source correspondence

From `main.tex` (`arXiv:2104.14840v7`, Appendix H):

* Lemma 11 (`\label{lem:sbo_lip_y}`, `lines 1671–1681`): `bilevelArgmin`,
  `bilevelArgmin_stronglyConvex`, `bilevelArgmin_lipschitz`.
* Hypergradient `\label{eq:sbo_nabla_F}` (`lines 1749–1755`), approximate hypergradient
  `\label{eq:sbo_nabla_F_x_y}` (`lines 1757–1762`), smoothness constants `L_F`, `C_0`
  (`lines 1744`, `1773–1790`, `\label{eq:F_y_F_y_star}` `lines 1824–1842`):
  `hasFDerivAt_bilevelArgmin`, `bilevelApproxGrad`, `bilevelHypergrad`, `hasFDerivAt_bilevelObj`,
  `bilevelC0`, `bilevelLF`, `norm_bilevelApproxGrad_sub_sq_le`,
  `norm_bilevelHypergrad_sub_sq_le`, `hasLipschitzGrad_bilevelObj`.
* Lemma 12 (`\label{lem:sbo_1}`, `lines 1684–1692`): `sbo_smooth_descent_le`,
  `integral_sbo_smooth_descent_le`.
* Lemma 14 (`\label{lem:ghadimi_h_to_g}`, `\label{equ:ghadimi_h_to_g1}`,
  `\label{equ:ghadimi_h_to_g2}`, `lines 1707–1731`): `neumannProd`, `neumannInvEst`,
  `opNorm_neumannInvEst_le`, `opNorm_inv_sub_neumannInvEst_le`,
  `integral_neumannInvEst_eq_neumannPartialSum`, `opNorm_integral_neumannInvEst_sub_inv_le`.

## Formalization notes

* Algorithm 4 (`\label{alg:smb}`, `lines 1604, 1609`) and Equation `\label{eqn:sbo_proj}`
  (`line 2055`) sample `p` uniformly from `{1, ..., k_t}` rather than `{0, ..., k_t - 1}`. This
  omits the zeroth-order identity term and violates `\label{equ:ghadimi_h_to_g1}` for every
  `k ≥ 1` (e.g. `d' = 1`, `A = O_gyy = 1`, `λ = C_gyy = 1`; see
  `exists_neumann_one_indexed_counterexample`). The formalization samples `p` from `Fin k`.
* Lemma 15 (`\label{lem:sbo_var_1}`, `line 1744`) and `lines 1777–1789` write `L_F := C_0 (1 +
  L_y^2)` without the square root because `‖e_t‖` is bounded by a squared difference; the gradient
  Lipschitz constant is `bilevelLF = √(C_0 (1 + L_y^2))`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace MeasureTheory NNReal ProbabilityTheory

namespace Papers.arxiv_2104_14840

/-! ### Self-Adjoint Positive-Definite Operator Bounds and Neumann Inversion -/

section NeumannDefs

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Partial Neumann series `C⁻¹ • ∑ p ∈ Finset.range k, (1 - C⁻¹ • A) ^ p`. -/
def neumannPartialSum (C : ℝ) (k : ℕ) (A : H →L[ℝ] H) : H →L[ℝ] H :=
  C⁻¹ • ∑ p ∈ Finset.range k, ((1 : H →L[ℝ] H) - C⁻¹ • A) ^ p

/-- Defining formula for `Papers.«arxiv-2104.14840».neumannPartialSum`. -/
theorem neumannPartialSum_def (C : ℝ) (k : ℕ) (A : H →L[ℝ] H) :
    neumannPartialSum C k A =
      C⁻¹ • ∑ p ∈ Finset.range k, ((1 : H →L[ℝ] H) - C⁻¹ • A) ^ p := rfl

/-- Zero-term Neumann partial sum vanishes. -/
@[simp, grind =]
theorem neumannPartialSum_zero (C : ℝ) (A : H →L[ℝ] H) : neumannPartialSum C 0 A = 0 := by
  rw [neumannPartialSum_def, Finset.range_zero, Finset.sum_empty, smul_zero]

/-- Full Neumann series inverse `C⁻¹ • ∑' p : ℕ, (1 - C⁻¹ • A) ^ p`. -/
def neumannInv (C : ℝ) (A : H →L[ℝ] H) : H →L[ℝ] H :=
  C⁻¹ • ∑' p : ℕ, ((1 : H →L[ℝ] H) - C⁻¹ • A) ^ p

/-- Defining formula for `Papers.«arxiv-2104.14840».neumannInv`. -/
theorem neumannInv_def (C : ℝ) (A : H →L[ℝ] H) :
    neumannInv C A = C⁻¹ • ∑' p : ℕ, ((1 : H →L[ℝ] H) - C⁻¹ • A) ^ p := rfl

private lemma opNorm_pow_le_pow {T : H →L[ℝ] H} {r : ℝ} (hr : 0 ≤ r) (hT : ‖T‖ ≤ r) (p : ℕ) :
    ‖T ^ p‖ ≤ r ^ p := by
  induction p with
  | zero => rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
  | succ p ih =>
    rw [pow_succ, pow_succ, ContinuousLinearMap.mul_def]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul ih hT (norm_nonneg T) (pow_nonneg hr p))

private lemma comp_eq_one_apply {A B : H →L[ℝ] H} (h : A.comp B = 1) (w : H) : A (B w) = w := by
  simpa only [ContinuousLinearMap.comp_apply, one_apply_eq_self] using DFunLike.congr_fun h w

end NeumannDefs

section LoewnerAndNeumann

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Two-sided Loewner spectral bounds `a I ⪯ A ⪯ b I` for a self-adjoint operator `A`. -/
def IsLoewnerBounds (A : H →L[ℝ] H) (a b : ℝ) : Prop :=
  IsSelfAdjoint A ∧ ∀ v : H, a * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ ∧ ⟪v, A v⟫_ℝ ≤ b * ‖v‖ ^ 2

/-- Defining condition for `Papers.«arxiv-2104.14840».IsLoewnerBounds`. -/
theorem isLoewnerBounds_def (A : H →L[ℝ] H) (a b : ℝ) :
    IsLoewnerBounds A a b =
      (IsSelfAdjoint A ∧ ∀ v : H, a * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ ∧ ⟪v, A v⟫_ℝ ≤ b * ‖v‖ ^ 2) := rfl

/-- Characterization of `Papers.«arxiv-2104.14840».IsLoewnerBounds`. -/
@[simp, grind =]
theorem isLoewnerBounds_iff {A : H →L[ℝ] H} {a b : ℝ} :
    IsLoewnerBounds A a b ↔
      IsSelfAdjoint A ∧ ∀ v : H, a * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ ∧ ⟪v, A v⟫_ℝ ≤ b * ‖v‖ ^ 2 := Iff.rfl

namespace IsLoewnerBounds
/-- A Loewner-bounded operator is self-adjoint. -/
theorem isSelfAdjoint {A : H →L[ℝ] H} {a b : ℝ} (h : IsLoewnerBounds A a b) :
    IsSelfAdjoint A := h.1
/-- Lower quadratic-form bound `a * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ`. -/
theorem lower_le {A : H →L[ℝ] H} {a b : ℝ} (h : IsLoewnerBounds A a b) (v : H) :
    a * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ := (h.2 v).1
/-- Upper quadratic-form bound `⟪v, A v⟫_ℝ ≤ b * ‖v‖ ^ 2`. -/
theorem le_upper {A : H →L[ℝ] H} {a b : ℝ} (h : IsLoewnerBounds A a b) (v : H) :
    ⟪v, A v⟫_ℝ ≤ b * ‖v‖ ^ 2 := (h.2 v).2
end IsLoewnerBounds

/-- Polarization operator-norm bound for self-adjoint operators: if `IsSelfAdjoint A`, `0 ≤ M`,
and `∀ v, |⟪v, A v⟫_ℝ| ≤ M * ‖v‖ ^ 2`, then `‖A‖ ≤ M`. -/
theorem opNorm_le_of_isSelfAdjoint_inner_le {A : H →L[ℝ] H} {M : ℝ}
    (hA : IsSelfAdjoint A) (hM : 0 ≤ M) (hbd : ∀ v : H, |⟪v, A v⟫_ℝ| ≤ M * ‖v‖ ^ 2) :
    ‖A‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound A hM fun x ↦ ?_
  by_cases hAx : A x = 0
  · rw [hAx, norm_zero]; exact mul_nonneg hM (norm_nonneg x)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun hx0 ↦ hAx (by rw [hx0, map_zero])
  have hAx_pos : 0 < ‖A x‖ := norm_pos_iff.mpr hAx
  let v : H := (‖x‖ / ‖A x‖) • A x
  have hv_norm : ‖v‖ = ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hx_pos.le hAx_pos.le),
      div_mul_cancel₀ _ hAx_pos.ne']
  have hsym : ⟪x, A v⟫_ℝ = ⟪v, A x⟫_ℝ := (hA.isSymmetric x v).symm.trans (real_inner_comm v (A x))
  have hpol : 4 * ⟪v, A x⟫_ℝ = ⟪x + v, A (x + v)⟫_ℝ - ⟪x - v, A (x - v)⟫_ℝ := by
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    linarith
  have hinner_vx : ⟪v, A x⟫_ℝ = ‖x‖ * ‖A x‖ := by
    rw [show v = (‖x‖ / ‖A x‖) • A x from rfl, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hAx_pos.ne']
  have hpara : ‖x + v‖ ^ 2 + ‖x - v‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
    linarith [parallelogram_law_with_norm ℝ x v]
  have h1 := (le_abs_self ⟪x + v, A (x + v)⟫_ℝ).trans (hbd (x + v))
  have h2 := (neg_le_abs ⟪x - v, A (x - v)⟫_ℝ).trans (hbd (x - v))
  have h4 : 4 * (‖x‖ * ‖A x‖) ≤ 4 * (M * ‖x‖ ^ 2) := by
    calc 4 * (‖x‖ * ‖A x‖) = ⟪x + v, A (x + v)⟫_ℝ - ⟪x - v, A (x - v)⟫_ℝ := by
          rw [← hinner_vx, hpol]
      _ ≤ M * (‖x + v‖ ^ 2 + ‖x - v‖ ^ 2) := by linarith
      _ = 4 * (M * ‖x‖ ^ 2) := by rw [hpara, hv_norm]; ring
  nlinarith

/-- Any positive-semidefinite operator with `IsLoewnerBounds A a b` (`0 ≤ a`, `0 ≤ b`) satisfies
`‖A‖ ≤ b`. -/
theorem opNorm_le_of_isLoewnerBounds {A : H →L[ℝ] H} {a b : ℝ}
    (hA : IsLoewnerBounds A a b) (ha : 0 ≤ a) (hb : 0 ≤ b) : ‖A‖ ≤ b := by
  refine opNorm_le_of_isSelfAdjoint_inner_le hA.isSelfAdjoint hb fun v ↦ ?_
  rw [abs_of_nonneg ((mul_nonneg ha (sq_nonneg ‖v‖)).trans (hA.lower_le v))]; exact hA.le_upper v

private lemma isSelfAdjoint_id_sub_smul {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (c : ℝ) :
    IsSelfAdjoint ((1 : H →L[ℝ] H) - c • A) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v; change ⟪u - c • A u, v⟫_ℝ = ⟪u, v - c • A v⟫_ℝ
  rw [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    show ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ from hA.isSymmetric u v]

/-- Contraction bound for a rescaled Loewner-bounded operator: if `IsLoewnerBounds A lam C` with
`lam ≤ C` and `0 < C`, then `‖(1 : H →L[ℝ] H) - C⁻¹ • A‖ ≤ 1 - lam / C`. -/
theorem opNorm_id_sub_smul_le_of_isLoewnerBounds {A : H →L[ℝ] H} {lam C : ℝ}
    (hA : IsLoewnerBounds A lam C) (hlamC : lam ≤ C) (hC : 0 < C) :
    ‖(1 : H →L[ℝ] H) - C⁻¹ • A‖ ≤ 1 - lam / C := by
  refine opNorm_le_of_isSelfAdjoint_inner_le (isSelfAdjoint_id_sub_smul hA.isSelfAdjoint C⁻¹)
    (sub_nonneg.mpr ((div_le_one hC).mpr hlamC)) fun v ↦ ?_
  have hinner : ⟪v, ((1 : H →L[ℝ] H) - C⁻¹ • A) v⟫_ℝ = ‖v‖ ^ 2 - C⁻¹ * ⟪v, A v⟫_ℝ := by
    simp only [sub_apply, one_apply_eq_self, smul_apply, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_smul_right]
  have hCinv : 0 ≤ C⁻¹ := inv_nonneg.mpr hC.le
  have hlo : 0 ≤ ‖v‖ ^ 2 - C⁻¹ * ⟪v, A v⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_left (hA.le_upper v) hCinv
    rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul] at hmul; linarith
  have hhi : ‖v‖ ^ 2 - C⁻¹ * ⟪v, A v⟫_ℝ ≤ (1 - lam / C) * ‖v‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left (hA.lower_le v) hCinv
    linarith [show C⁻¹ * (lam * ‖v‖ ^ 2) = (lam / C) * ‖v‖ ^ 2 by ring]
  rw [hinner, abs_of_nonneg hlo]; exact hhi

/-- Non-expansiveness bound: if `IsLoewnerBounds B 0 C` and `0 < C`, then
`‖(1 : H →L[ℝ] H) - C⁻¹ • B‖ ≤ 1`. -/
theorem opNorm_id_sub_smul_le_one_of_isLoewnerBounds {B : H →L[ℝ] H} {C : ℝ}
    (hB : IsLoewnerBounds B 0 C) (hC : 0 < C) : ‖(1 : H →L[ℝ] H) - C⁻¹ • B‖ ≤ 1 := by
  simpa only [zero_div, sub_zero] using opNorm_id_sub_smul_le_of_isLoewnerBounds hB hC.le hC

/-- A right inverse of a self-adjoint operator is self-adjoint. -/
theorem isSelfAdjoint_inv_of_isSelfAdjoint {A A_inv : H →L[ℝ] H}
    (hA : IsSelfAdjoint A) (hinv : A.comp A_inv = 1) : IsSelfAdjoint A_inv := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  calc ⟪A_inv u, v⟫_ℝ = ⟪A_inv u, A (A_inv v)⟫_ℝ := by rw [comp_eq_one_apply hinv v]
    _ = ⟪A (A_inv u), A_inv v⟫_ℝ := (hA.isSymmetric (A_inv u) (A_inv v)).symm
    _ = ⟪u, A_inv v⟫_ℝ := by rw [comp_eq_one_apply hinv u]

private lemma summable_neumann_pow {A : H →L[ℝ] H} {lam C : ℝ}
    (hA : IsLoewnerBounds A lam C) (hlam : 0 < lam) (hlamC : lam ≤ C) :
    Summable fun p : ℕ ↦ ((1 : H →L[ℝ] H) - C⁻¹ • A) ^ p := by
  have hC : 0 < C := hlam.trans_le hlamC
  have hr_nn : 0 ≤ 1 - lam / C := sub_nonneg.mpr ((div_le_one hC).mpr hlamC)
  exact Summable.of_norm_bounded
    (summable_geometric_of_lt_one hr_nn (sub_lt_self 1 (div_pos hlam hC))) fun p ↦
      opNorm_pow_le_pow hr_nn (opNorm_id_sub_smul_le_of_isLoewnerBounds hA hlamC hC) p

private lemma tsum_neumann_split {A : H →L[ℝ] H} {lam C : ℝ}
    (hA : IsLoewnerBounds A lam C) (hlam : 0 < lam) (hlamC : lam ≤ C) :
    let T : H →L[ℝ] H := (1 : H →L[ℝ] H) - C⁻¹ • A
    (1 : H →L[ℝ] H) + ∑' p : ℕ, T ^ (p + 1) = ∑' p : ℕ, T ^ p := by
  intro T
  simpa only [Finset.sum_range_one, pow_zero, add_comm] using
    (summable_neumann_pow hA hlam hlamC).sum_add_tsum_nat_add 1

/-- Right-inverse identity `A.comp (neumannInv C A) = 1` under `IsLoewnerBounds A lam C`
(`0 < lam ≤ C`). -/
theorem comp_neumannInv_eq_one {A : H →L[ℝ] H} {lam C : ℝ}
    (hA : IsLoewnerBounds A lam C) (hlam : 0 < lam) (hlamC : lam ≤ C) :
    A.comp (neumannInv C A) = 1 := by
  set T : H →L[ℝ] H := (1 : H →L[ℝ] H) - C⁻¹ • A
  have hmul : T * (∑' p : ℕ, T ^ p) = ∑' p : ℕ, T ^ (p + 1) := by
    have h := (summable_neumann_pow hA hlam hlamC).hasSum.mul_left T
    rw [show (fun p : ℕ ↦ T * T ^ p) = fun p : ℕ ↦ T ^ (p + 1) by ext p; rw [pow_succ']] at h
    exact h.tsum_eq.symm
  have hone : ((1 : H →L[ℝ] H) - T) * (∑' p : ℕ, T ^ p) = 1 := by
    rw [sub_mul, one_mul, hmul]; exact sub_eq_of_eq_add (tsum_neumann_split hA hlam hlamC).symm
  rw [show (1 : H →L[ℝ] H) - T = C⁻¹ • A by simp only [T, sub_sub_cancel]] at hone
  rw [neumannInv_def, ← ContinuousLinearMap.mul_def]
  simpa only [smul_mul_assoc, mul_smul_comm] using hone

/-- Left-inverse identity `(neumannInv C A).comp A = 1` under `IsLoewnerBounds A lam C`
(`0 < lam ≤ C`). -/
theorem neumannInv_comp_eq_one {A : H →L[ℝ] H} {lam C : ℝ}
    (hA : IsLoewnerBounds A lam C) (hlam : 0 < lam) (hlamC : lam ≤ C) :
    (neumannInv C A).comp A = 1 := by
  set T : H →L[ℝ] H := (1 : H →L[ℝ] H) - C⁻¹ • A
  have hmul : (∑' p : ℕ, T ^ p) * T = ∑' p : ℕ, T ^ (p + 1) := by
    have h := (summable_neumann_pow hA hlam hlamC).hasSum.mul_right T
    rw [show (fun p : ℕ ↦ T ^ p * T) = fun p : ℕ ↦ T ^ (p + 1) by ext p; rw [pow_succ]] at h
    exact h.tsum_eq.symm
  have hone : (∑' p : ℕ, T ^ p) * ((1 : H →L[ℝ] H) - T) = 1 := by
    rw [mul_sub, mul_one, hmul]; exact sub_eq_of_eq_add (tsum_neumann_split hA hlam hlamC).symm
  rw [show (1 : H →L[ℝ] H) - T = C⁻¹ • A by simp only [T, sub_sub_cancel]] at hone
  rw [neumannInv_def, ← ContinuousLinearMap.mul_def]
  simpa only [mul_smul_comm, smul_mul_assoc] using hone

/-- Uniqueness of any right inverse of `A`: it coincides with `neumannInv C A`. -/
theorem eq_neumannInv_of_comp_eq_one {A A_inv : H →L[ℝ] H} {lam C : ℝ}
    (hA : IsLoewnerBounds A lam C) (hlam : 0 < lam) (hlamC : lam ≤ C)
    (hinv : A.comp A_inv = 1) : A_inv = neumannInv C A := by
  ext v
  calc A_inv v = (neumannInv C A) (A (A_inv v)) :=
        (comp_eq_one_apply (neumannInv_comp_eq_one hA hlam hlamC) (A_inv v)).symm
    _ = neumannInv C A v := by rw [comp_eq_one_apply hinv v]

/-- Uniqueness of any left inverse of `A`: it coincides with `neumannInv C A`. -/
theorem eq_neumannInv_of_eq_one_comp {A A_inv : H →L[ℝ] H} {lam C : ℝ}
    (hA : IsLoewnerBounds A lam C) (hlam : 0 < lam) (hlamC : lam ≤ C)
    (hinv : A_inv.comp A = 1) : A_inv = neumannInv C A := by
  ext v
  calc A_inv v = A_inv (A (neumannInv C A v)) := by
        rw [comp_eq_one_apply (comp_neumannInv_eq_one hA hlam hlamC) v]
    _ = neumannInv C A v := comp_eq_one_apply hinv _

/-- Scale independence of `neumannInv` across any two valid upper bounds `C₁, C₂ ≥ lam`. -/
theorem neumannInv_congr_scale {A : H →L[ℝ] H} {lam C₁ C₂ : ℝ}
    (hA₁ : IsLoewnerBounds A lam C₁) (hA₂ : IsLoewnerBounds A lam C₂)
    (hlam : 0 < lam) (h₁ : lam ≤ C₁) (h₂ : lam ≤ C₂) :
    neumannInv C₁ A = neumannInv C₂ A :=
  eq_neumannInv_of_comp_eq_one hA₂ hlam h₂ (comp_neumannInv_eq_one hA₁ hlam h₁)

/-- Inverse operator-norm bound: any right inverse `A_inv` of an operator satisfying
`IsLoewnerBounds A lam C` (`0 < lam`) has `‖A_inv‖ ≤ lam⁻¹`. -/
theorem opNorm_inv_le_of_isLoewnerBounds {A A_inv : H →L[ℝ] H} {lam C : ℝ}
    (hA : IsLoewnerBounds A lam C) (hlam : 0 < lam) (hinv : A.comp A_inv = 1) :
    ‖A_inv‖ ≤ lam⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound A_inv (inv_nonneg.mpr hlam.le) fun w ↦ ?_
  have hcoerc : lam * ‖A_inv w‖ ^ 2 ≤ ‖A_inv w‖ * ‖w‖ :=
    (hA.lower_le (A_inv w)).trans ((by rw [comp_eq_one_apply hinv w] :
      ⟪A_inv w, A (A_inv w)⟫_ℝ = ⟪A_inv w, w⟫_ℝ) ▸ real_inner_le_norm (A_inv w) w)
  by_cases hw : ‖A_inv w‖ = 0
  · rw [hw]; exact mul_nonneg (inv_nonneg.mpr hlam.le) (norm_nonneg w)
  have hpos : 0 < ‖A_inv w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw)
  rw [← div_eq_inv_mul, le_div_iff₀' hlam]; nlinarith

/-- Operator-norm bound `‖neumannInv C A‖ ≤ lam⁻¹` for `IsLoewnerBounds A lam C`
(`0 < lam ≤ C`). -/
theorem opNorm_neumannInv_le {A : H →L[ℝ] H} {lam C : ℝ}
    (hA : IsLoewnerBounds A lam C) (hlam : 0 < lam) (hlamC : lam ≤ C) :
    ‖neumannInv C A‖ ≤ lam⁻¹ :=
  opNorm_inv_le_of_isLoewnerBounds hA hlam (comp_neumannInv_eq_one hA hlam hlamC)

/-- Resolvent Lipschitz perturbation bound: `‖A_inv - B_inv‖ ≤ lam⁻¹ ^ 2 * ‖A - B‖`. -/
theorem opNorm_inv_sub_inv_le {A B A_inv B_inv : H →L[ℝ] H} {lam C_A C_B : ℝ}
    (hA : IsLoewnerBounds A lam C_A) (hB : IsLoewnerBounds B lam C_B) (hlam : 0 < lam)
    (hA_right : A.comp A_inv = 1) (hA_left : A_inv.comp A = 1) (hB_right : B.comp B_inv = 1) :
    ‖A_inv - B_inv‖ ≤ lam⁻¹ ^ 2 * ‖A - B‖ := by
  have hdiff : A_inv - B_inv = A_inv.comp ((B - A).comp B_inv) := by
    ext v
    simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub, comp_eq_one_apply hB_right,
      comp_eq_one_apply hA_left]
  have hA_bd := opNorm_inv_le_of_isLoewnerBounds hA hlam hA_right
  have hB_bd := opNorm_inv_le_of_isLoewnerBounds hB hlam hB_right
  rw [hdiff]
  calc ‖A_inv.comp ((B - A).comp B_inv)‖
      ≤ ‖A_inv‖ * ‖(B - A).comp B_inv‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖A_inv‖ * (‖A - B‖ * ‖B_inv‖) := by
        rw [← norm_sub_rev B A]
        exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ lam⁻¹ * (‖A - B‖ * lam⁻¹) := mul_le_mul hA_bd
        (mul_le_mul_of_nonneg_left hB_bd (norm_nonneg _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (inv_nonneg.mpr hlam.le)
    _ = lam⁻¹ ^ 2 * ‖A - B‖ := by ring

/-- Neumann partial-sum truncation bound: under `IsLoewnerBounds A lam C` (`0 < lam ≤ C`) and
`A.comp A_inv = 1`, `‖neumannPartialSum C k A - A_inv‖ ≤ lam⁻¹ * (1 - lam / C) ^ k`. -/
theorem opNorm_neumannPartialSum_sub_inv_le {A A_inv : H →L[ℝ] H} {lam C : ℝ}
    (hA : IsLoewnerBounds A lam C) (hlam : 0 < lam) (hlamC : lam ≤ C)
    (hinv : A.comp A_inv = 1) (k : ℕ) :
    ‖neumannPartialSum C k A - A_inv‖ ≤ lam⁻¹ * (1 - lam / C) ^ k := by
  rw [eq_neumannInv_of_comp_eq_one hA hlam hlamC hinv]
  have hC : 0 < C := hlam.trans_le hlamC
  set T : H →L[ℝ] H := (1 : H →L[ℝ] H) - C⁻¹ • A
  set r : ℝ := 1 - lam / C
  have hr_nn : 0 ≤ r := sub_nonneg.mpr ((div_le_one hC).mpr hlamC)
  have hr_lt : r < 1 := sub_lt_self 1 (div_pos hlam hC)
  have hT : ‖T‖ ≤ r := opNorm_id_sub_smul_le_of_isLoewnerBounds hA hlamC hC
  have htail_eq :
      neumannPartialSum C k A - neumannInv C A = -(C⁻¹ • ∑' p : ℕ, T ^ (p + k)) := by
    rw [neumannPartialSum_def, neumannInv_def, ← smul_sub,
      ← (summable_neumann_pow hA hlam hlamC).sum_add_tsum_nat_add k, sub_add_cancel_left, smul_neg]
  have hsum_r : Summable fun p : ℕ ↦ r ^ (p + k) :=
    (summable_nat_add_iff k).2 (summable_geometric_of_lt_one hr_nn hr_lt)
  have hsum_norm : Summable fun p : ℕ ↦ ‖T ^ (p + k)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ opNorm_pow_le_pow hr_nn hT (p + k))
      hsum_r
  have htail_norm : ‖∑' p : ℕ, T ^ (p + k)‖ ≤ r ^ k * (1 - r)⁻¹ := by
    refine (norm_tsum_le_tsum_norm hsum_norm).trans <|
      (hsum_norm.tsum_le_tsum (fun p ↦ opNorm_pow_le_pow hr_nn hT (p + k)) hsum_r).trans_eq ?_
    rw [show (fun p : ℕ ↦ r ^ (p + k)) = fun p : ℕ ↦ r ^ k * r ^ p by ext p; rw [pow_add, mul_comm],
      tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt]
  rw [htail_eq, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hC)]
  calc C⁻¹ * ‖∑' p : ℕ, T ^ (p + k)‖ ≤ C⁻¹ * (r ^ k * (1 - r)⁻¹) :=
        mul_le_mul_of_nonneg_left htail_norm (inv_nonneg.mpr hC.le)
    _ = lam⁻¹ * r ^ k := by
        rw [show 1 - r = lam / C by simp only [r, sub_sub_cancel]]; field_simp [hC.ne', hlam.ne']

end LoewnerAndNeumann

/-! ### Bilevel Lower-Level Argmin, Hypergradient Formula, and Smoothness Constants -/

section BilevelHypergrad

/-- Canonical lower-level minimizer `y*(x) ∈ argmin_{y ∈ Y} g x y`, via `argmaxMap` of `-g`. -/
def bilevelArgmin {E H : Type*} [Zero H] (g : E → H → ℝ) (Y : Set H) (x : E) : H :=
  argmaxMap (fun x' y' ↦ -g x' y') Y x

/-- Defining formula for `Papers.«arxiv-2104.14840».bilevelArgmin`. -/
theorem bilevelArgmin_def {E H : Type*} [Zero H] (g : E → H → ℝ) (Y : Set H) (x : E) :
    bilevelArgmin g Y x = argmaxMap (fun x' y' ↦ -g x' y') Y x := rfl

/-- Existence and uniqueness of the strongly convex lower-level minimizer `bilevelArgmin g Y x`
on any nonempty closed set `Y` in a complete real normed space `H`. -/
theorem bilevelArgmin_stronglyConvex
    {E H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {g : E → H → ℝ} {Y : Set H} {lam : ℝ} (hYne : Y.Nonempty) (hYcl : IsClosed Y) (hlam : 0 < lam)
    (hconv : ∀ x : E, StrongConvexOn Y lam (g x)) (hcont : ∀ x : E, ContinuousOn (g x) Y) (x : E) :
    (bilevelArgmin g Y x ∈ Y ∧ IsMinOn (g x) Y (bilevelArgmin g Y x)) ∧
      ∀ y : H, y ∈ Y → IsMinOn (g x) Y y → y = bilevelArgmin g Y x := by
  obtain ⟨⟨hmem, hmax⟩, huniq⟩ := argmaxMap_stronglyConcave hYne hYcl hlam
    (fun x' ↦ (hconv x').neg) (fun x' ↦ (hcont x').neg) x
  refine ⟨⟨hmem, fun y hy ↦ ?_⟩, fun y hy hmin ↦ huniq y hy fun z hz ↦ ?_⟩
  · have h : -g x y ≤ -g x (bilevelArgmin g Y x) := isMaxOn_iff.mp hmax y hy
    change g x (bilevelArgmin g Y x) ≤ g x y; linarith
  · have h : g x y ≤ g x z := isMinOn_iff.mp hmin z hz
    change -g x z ≤ -g x y; linarith

/-- Lipschitz continuity of the strongly convex lower-level minimizer map:
`‖bilevelArgmin g Y x₁ - bilevelArgmin g Y x₂‖ ≤ (L_gy / lam) * ‖x₁ - x₂‖`. -/
theorem bilevelArgmin_lipschitz
    {E H : Type*} [SeminormedAddCommGroup E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {g : E → H → ℝ} {gy : E → H → H} {Y : Set H} {lam L_gy : ℝ}
    (hYne : Y.Nonempty) (hYcl : IsClosed Y) (hlam : 0 < lam)
    (hconv : ∀ x : E, StrongConvexOn Y lam (g x))
    (hd : ∀ x : E, ∀ y : H, HasFDerivAt (g x) (innerSL ℝ (gy x y)) y)
    (hlip : ∀ x₁ x₂ : E, ∀ y : H, ‖gy x₁ y - gy x₂ y‖ ≤ L_gy * ‖x₁ - x₂‖) (x₁ x₂ : E) :
    ‖bilevelArgmin g Y x₁ - bilevelArgmin g Y x₂‖ ≤ (L_gy / lam) * ‖x₁ - x₂‖ :=
  argmaxMap_stronglyConcave_lipschitz hYne hYcl hlam (fun x ↦ (hconv x).neg)
    (fun x y ↦ ((hd x y).neg).congr_fderiv (by rw [map_neg]))
    (fun a b y ↦ by simpa only [neg_sub_neg, norm_sub_rev] using hlip a b y) x₁ x₂

/-- Unconstrained first-order optimality: `gy x (bilevelArgmin g Set.univ x) = 0`. -/
theorem grad_bilevelArgmin_eq_zero
    {E H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {g : E → H → ℝ} {gy : E → H → H} {lam : ℝ} (hlam : 0 < lam)
    (hconv : ∀ x : E, StrongConvexOn Set.univ lam (g x))
    (hd : ∀ x : E, ∀ y : H, HasFDerivAt (g x) (innerSL ℝ (gy x y)) y) (x : E) :
    gy x (bilevelArgmin g Set.univ x) = 0 := by
  have hcont : ∀ x' : E, ContinuousOn (g x') Set.univ := fun x' ↦
    (continuous_iff_continuousAt.2 fun y ↦ (hd x' y).continuousAt).continuousOn
  have hmin : IsMinOn (g x) Set.univ (bilevelArgmin g Set.univ x) :=
    (bilevelArgmin_stronglyConvex ⟨0, Set.mem_univ 0⟩ isClosed_univ hlam hconv hcont x).1.2
  have hzero : innerSL ℝ (gy x (bilevelArgmin g Set.univ x)) = 0 :=
    IsLocalMin.hasFDerivAt_eq_zero (hmin.isLocalMin Filter.univ_mem)
      (hd x (bilevelArgmin g Set.univ x))
  have hnorm : ‖gy x (bilevelArgmin g Set.univ x)‖ ^ 2 = 0 := by
    simpa only [innerSL_apply_apply, real_inner_self_eq_norm_sq, zero_apply] using
      DFunLike.congr_fun hzero (gy x (bilevelArgmin g Set.univ x))
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

/-- Implicit differentiation of `yStar = bilevelArgmin g Set.univ`: if `gy x' (yStar x') = 0`
near `x`, `yStar` is `L_y`-Lipschitz, `gy` has joint Fréchet derivative `Gyx.coprod Gyy` at
`(x, yStar x)`, and `Gyy_inv.comp Gyy = 1`, then `HasFDerivAt yStar (-(Gyy_inv.comp Gyx)) x`. -/
theorem hasFDerivAt_bilevelArgmin
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {g : E → H → ℝ} {gy : E → H → H} {Gyx : E →L[ℝ] H} {Gyy Gyy_inv : H →L[ℝ] H} {L_y : ℝ} {x : E}
    (hzero : ∀ᶠ x' : E in 𝓝 x, gy x' (bilevelArgmin g Set.univ x') = 0)
    (hlip : ∀ x₁ x₂ : E,
      ‖bilevelArgmin g Set.univ x₁ - bilevelArgmin g Set.univ x₂‖ ≤ L_y * ‖x₁ - x₂‖)
    (hgy_deriv : HasFDerivAt (fun p : E × H ↦ gy p.1 p.2) (Gyx.coprod Gyy)
      (x, bilevelArgmin g Set.univ x))
    (hGyy_left : Gyy_inv.comp Gyy = 1) :
    HasFDerivAt (bilevelArgmin g Set.univ) (-(Gyy_inv.comp Gyx)) x := by
  let yStar : E → H := bilevelArgmin g Set.univ
  have hzero_x : gy x (yStar x) = 0 := hzero.self_of_nhds
  have hyStar_cont : ContinuousAt yStar x := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have hlim : Tendsto (fun x' : E ↦ L_y * ‖x' - x‖) (𝓝 x) (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := L_y)).mul
        (tendsto_iff_norm_sub_tendsto_zero.1 tendsto_id : Tendsto (fun x' ↦ ‖x' - x‖) (𝓝 x) (𝓝 0))
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun x' ↦ hlip x' x) hlim
  have hpair_bigO :
      (fun x' : E ↦ (x', yStar x') - (x, yStar x)) =O[𝓝 x] (fun x' : E ↦ x' - x) := by
    refine Asymptotics.IsBigO.of_bound (max 1 L_y) (Eventually.of_forall fun x' ↦ ?_)
    rw [Prod.norm_def]
    exact max_le (le_mul_of_one_le_left (norm_nonneg _) (le_max_left 1 L_y))
      ((hlip x' x).trans (mul_le_mul_of_nonneg_right (le_max_right 1 L_y) (norm_nonneg _)))
  have hcomp :=
    (hgy_deriv.isLittleO.comp_tendsto (continuousAt_id.prodMk hyStar_cont)).trans_isBigO hpair_bigO
  have hlin_o :
      (fun x' : E ↦ Gyx (x' - x) + Gyy (yStar x' - yStar x)) =o[𝓝 x] (fun x' : E ↦ x' - x) := by
    refine hcomp.neg_left.congr' ?_ EventuallyEq.rfl
    filter_upwards [hzero] with x' hx'
    dsimp only [Function.comp_def, id_eq]
    change -(gy x' (yStar x') - gy x (yStar x) -
      (Gyx.coprod Gyy) ((x', yStar x') - (x, yStar x))) = _
    change gy x' (yStar x') = 0 at hx'
    simp only [hx', hzero_x, sub_self, zero_sub, neg_neg, Prod.mk_sub_mk,
      ContinuousLinearMap.coprod_apply]
  have hG : (fun x' : E ↦ Gyy_inv (Gyx (x' - x) + Gyy (yStar x' - yStar x))) =O[𝓝 x]
      (fun x' : E ↦ Gyx (x' - x) + Gyy (yStar x' - yStar x)) :=
    Asymptotics.IsBigO.of_bound ‖Gyy_inv‖
      (Eventually.of_forall fun x' ↦ ContinuousLinearMap.le_opNorm Gyy_inv _)
  rw [hasFDerivAt_iff_isLittleO]
  refine (hG.trans_isLittleO hlin_o).congr' (Eventually.of_forall fun x' ↦ ?_) EventuallyEq.rfl
  dsimp only
  have hleft : Gyy_inv (Gyy (yStar x' - yStar x)) = yStar x' - yStar x := by
    simpa only [ContinuousLinearMap.comp_apply, one_apply_eq_self] using
      DFunLike.congr_fun hGyy_left (yStar x' - yStar x)
  rw [map_add, hleft]
  simp only [neg_apply, ContinuousLinearMap.comp_apply, sub_neg_eq_add, add_comm]
  rfl

section ApproxGradDefs

variable {E H : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup H] [NormedSpace ℝ H]

/-- Approximate bilevel hypergradient `gx_f x y - Gxy x y (Gyy_inv x y (gy_f x y))`. -/
def bilevelApproxGrad (gx_f : E → H → E) (gy_f : E → H → H)
    (Gxy : E → H → (H →L[ℝ] E)) (Gyy_inv : E → H → (H →L[ℝ] H)) (x : E) (y : H) : E :=
  gx_f x y - Gxy x y (Gyy_inv x y (gy_f x y))

/-- Defining formula for `Papers.«arxiv-2104.14840».bilevelApproxGrad`. -/
theorem bilevelApproxGrad_def (gx_f : E → H → E) (gy_f : E → H → H)
    (Gxy : E → H → (H →L[ℝ] E)) (Gyy_inv : E → H → (H →L[ℝ] H)) (x : E) (y : H) :
    bilevelApproxGrad gx_f gy_f Gxy Gyy_inv x y =
      gx_f x y - Gxy x y (Gyy_inv x y (gy_f x y)) := rfl

/-- Exact bilevel hypergradient `bilevelApproxGrad gx_f gy_f Gxy Gyy_inv x (yStar x)`. -/
def bilevelHypergrad (gx_f : E → H → E) (gy_f : E → H → H)
    (Gxy : E → H → (H →L[ℝ] E)) (Gyy_inv : E → H → (H →L[ℝ] H)) (yStar : E → H) (x : E) : E :=
  bilevelApproxGrad gx_f gy_f Gxy Gyy_inv x (yStar x)

/-- Defining formula for `Papers.«arxiv-2104.14840».bilevelHypergrad`. -/
theorem bilevelHypergrad_def (gx_f : E → H → E) (gy_f : E → H → H)
    (Gxy : E → H → (H →L[ℝ] E)) (Gyy_inv : E → H → (H →L[ℝ] H)) (yStar : E → H) (x : E) :
    bilevelHypergrad gx_f gy_f Gxy Gyy_inv yStar x =
      bilevelApproxGrad gx_f gy_f Gxy Gyy_inv x (yStar x) := rfl

end ApproxGradDefs

/-- Chain-rule hypergradient identity for `F x' = f x' (yStar x')`. -/
theorem hasFDerivAt_bilevelObj
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : E → H → ℝ} {gx_f : E → H → E} {gy_f : E → H → H} {Gxy : E → H → (H →L[ℝ] E)}
    {Gyy_inv : E → H → (H →L[ℝ] H)} {Gyx : E →L[ℝ] H} {yStar : E → H} {x : E}
    (hf : HasFDerivAt (fun p : E × H ↦ f p.1 p.2)
      ((innerSL ℝ (gx_f x (yStar x))).coprod (innerSL ℝ (gy_f x (yStar x)))) (x, yStar x))
    (hyStar : HasFDerivAt yStar (-((Gyy_inv x (yStar x)).comp Gyx)) x)
    (hGyy_inv_sa : IsSelfAdjoint (Gyy_inv x (yStar x)))
    (hAdj : ∀ (u : E) (v : H), ⟪u, Gxy x (yStar x) v⟫_ℝ = ⟪Gyx u, v⟫_ℝ) :
    HasFDerivAt (fun x' : E ↦ f x' (yStar x'))
      (innerSL ℝ (bilevelHypergrad gx_f gy_f Gxy Gyy_inv yStar x)) x := by
  refine (hf.comp x ((hasFDerivAt_id x).prodMk hyStar)).congr_fderiv ?_
  ext u
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
    neg_apply, inner_neg_right, bilevelHypergrad_def, bilevelApproxGrad_def, inner_sub_left]
  have hsym := (hGyy_inv_sa.isSymmetric (gy_f x (yStar x)) (Gyx u)).symm
  have hadj : ⟪Gxy x (yStar x) (Gyy_inv x (yStar x) (gy_f x (yStar x))), u⟫_ℝ =
      ⟪Gyy_inv x (yStar x) (gy_f x (yStar x)), Gyx u⟫_ℝ := by
    rw [real_inner_comm, hAdj u _, real_inner_comm]
  rw [show ⟪gy_f x (yStar x), Gyy_inv x (yStar x) (Gyx u)⟫_ℝ =
    ⟪Gyy_inv x (yStar x) (gy_f x (yStar x)), Gyx u⟫_ℝ from hsym, ← hadj]; ring

/-- End-to-end hypergradient identity for `F x' = f x' (bilevelArgmin g Set.univ x')`. -/
theorem hasFDerivAt_bilevelObj_argmin
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f g : E → H → ℝ} {gx_f : E → H → E} {gy_f gy : E → H → H} {Gxy : E → H → (H →L[ℝ] E)}
    {Gyy Gyy_inv : E → H → (H →L[ℝ] H)} {Gyx : E →L[ℝ] H} {L_y : ℝ} {x : E}
    (hzero : ∀ᶠ x' : E in 𝓝 x, gy x' (bilevelArgmin g Set.univ x') = 0)
    (hlip : ∀ x₁ x₂ : E,
      ‖bilevelArgmin g Set.univ x₁ - bilevelArgmin g Set.univ x₂‖ ≤ L_y * ‖x₁ - x₂‖)
    (hgy_deriv : HasFDerivAt (fun p : E × H ↦ gy p.1 p.2)
      (Gyx.coprod (Gyy x (bilevelArgmin g Set.univ x))) (x, bilevelArgmin g Set.univ x))
    (hGyy_sa : IsSelfAdjoint (Gyy x (bilevelArgmin g Set.univ x)))
    (hGyy_right : (Gyy x (bilevelArgmin g Set.univ x)).comp
      (Gyy_inv x (bilevelArgmin g Set.univ x)) = 1)
    (hGyy_left : (Gyy_inv x (bilevelArgmin g Set.univ x)).comp
      (Gyy x (bilevelArgmin g Set.univ x)) = 1)
    (hAdj : ∀ (u : E) (v : H), ⟪u, Gxy x (bilevelArgmin g Set.univ x) v⟫_ℝ = ⟪Gyx u, v⟫_ℝ)
    (hf : HasFDerivAt (fun p : E × H ↦ f p.1 p.2)
      ((innerSL ℝ (gx_f x (bilevelArgmin g Set.univ x))).coprod
        (innerSL ℝ (gy_f x (bilevelArgmin g Set.univ x)))) (x, bilevelArgmin g Set.univ x)) :
    HasFDerivAt (fun x' : E ↦ f x' (bilevelArgmin g Set.univ x'))
      (innerSL ℝ (bilevelHypergrad gx_f gy_f Gxy Gyy_inv (bilevelArgmin g Set.univ) x)) x :=
  hasFDerivAt_bilevelObj hf (hasFDerivAt_bilevelArgmin hzero hlip hgy_deriv hGyy_left)
    (isSelfAdjoint_inv_of_isSelfAdjoint hGyy_sa hGyy_right) hAdj

/-- Squared approximation-error constant `C₀` for the approximate bilevel hypergradient. -/
def bilevelC0 (L_fx L_fy L_gxy L_gyy C_fy C_gxy lam : ℝ) : ℝ :=
  2 * L_fx ^ 2 + 6 * C_fy ^ 2 * L_gxy ^ 2 / lam ^ 2 +
    6 * C_fy ^ 2 * C_gxy ^ 2 * L_gyy ^ 2 / lam ^ 4 + 6 * L_fy ^ 2 * C_gxy ^ 2 / lam ^ 2

/-- Defining formula for `Papers.«arxiv-2104.14840».bilevelC0`. -/
theorem bilevelC0_def (L_fx L_fy L_gxy L_gyy C_fy C_gxy lam : ℝ) :
    bilevelC0 L_fx L_fy L_gxy L_gyy C_fy C_gxy lam =
      2 * L_fx ^ 2 + 6 * C_fy ^ 2 * L_gxy ^ 2 / lam ^ 2 +
        6 * C_fy ^ 2 * C_gxy ^ 2 * L_gyy ^ 2 / lam ^ 4 + 6 * L_fy ^ 2 * C_gxy ^ 2 / lam ^ 2 := rfl

/-- Nonnegativity of `bilevelC0`. -/
theorem bilevelC0_nonneg (L_fx L_fy L_gxy L_gyy C_fy C_gxy lam : ℝ) :
    0 ≤ bilevelC0 L_fx L_fy L_gxy L_gyy C_fy C_gxy lam := by rw [bilevelC0_def]; positivity

/-- Lipschitz constant `L_F := √(C₀ * (1 + L_y^2))` of the exact bilevel hypergradient `∇F`. -/
def bilevelLF (L_fx L_fy L_gxy L_gyy C_fy C_gxy lam L_y : ℝ) : ℝ :=
  Real.sqrt (bilevelC0 L_fx L_fy L_gxy L_gyy C_fy C_gxy lam * (1 + L_y ^ 2))

/-- Defining formula for `Papers.«arxiv-2104.14840».bilevelLF`. -/
theorem bilevelLF_def (L_fx L_fy L_gxy L_gyy C_fy C_gxy lam L_y : ℝ) :
    bilevelLF L_fx L_fy L_gxy L_gyy C_fy C_gxy lam L_y =
      Real.sqrt (bilevelC0 L_fx L_fy L_gxy L_gyy C_fy C_gxy lam * (1 + L_y ^ 2)) := rfl

/-- Nonnegativity of `bilevelLF`. -/
theorem bilevelLF_nonneg (L_fx L_fy L_gxy L_gyy C_fy C_gxy lam L_y : ℝ) :
    0 ≤ bilevelLF L_fx L_fy L_gxy L_gyy C_fy C_gxy lam L_y := Real.sqrt_nonneg _

/-- Squared value of `bilevelLF`: `bilevelLF ... ^ 2 = bilevelC0 ... * (1 + L_y ^ 2)`. -/
theorem bilevelLF_sq (L_fx L_fy L_gxy L_gyy C_fy C_gxy lam L_y : ℝ) :
    bilevelLF L_fx L_fy L_gxy L_gyy C_fy C_gxy lam L_y ^ 2 =
      bilevelC0 L_fx L_fy L_gxy L_gyy C_fy C_gxy lam * (1 + L_y ^ 2) :=
  Real.sq_sqrt (mul_nonneg (bilevelC0_nonneg L_fx L_fy L_gxy L_gyy C_fy C_gxy lam) (by positivity))

private lemma norm_sub_sq_le_two {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private lemma norm_add_three_sq_le {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _)
    (by linarith [norm_add_le (a + b) c, norm_add_le a b] : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]

private lemma bilevelApproxGrad_diff_sq_le_terms
    {E H : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (gx_f : E → H → E) {gy_f : E → H → H} {Gxy : E → H → (H →L[ℝ] E)}
    {Gyy Gyy_inv : E → H → (H →L[ℝ] H)} {C_fy C_gxy lam C_gyy : ℝ} {x₁ x₂ : E} {y₁ y₂ : H}
    (hlam : 0 < lam) (hGyy₁ : IsLoewnerBounds (Gyy x₁ y₁) lam C_gyy)
    (hGyy₂ : IsLoewnerBounds (Gyy x₂ y₂) lam C_gyy)
    (hinv₁_r : (Gyy x₁ y₁).comp (Gyy_inv x₁ y₁) = 1)
    (hinv₁_l : (Gyy_inv x₁ y₁).comp (Gyy x₁ y₁) = 1)
    (hinv₂_r : (Gyy x₂ y₂).comp (Gyy_inv x₂ y₂) = 1)
    (hC_fy : ‖gy_f x₁ y₁‖ ≤ C_fy) (hC_gxy : ‖Gxy x₂ y₂‖ ≤ C_gxy) :
    ‖bilevelApproxGrad gx_f gy_f Gxy Gyy_inv x₁ y₁ -
        bilevelApproxGrad gx_f gy_f Gxy Gyy_inv x₂ y₂‖ ^ 2 ≤
      2 * ‖gx_f x₁ y₁ - gx_f x₂ y₂‖ ^ 2 +
        (6 * C_fy ^ 2 / lam ^ 2) * ‖Gxy x₁ y₁ - Gxy x₂ y₂‖ ^ 2 +
        (6 * C_fy ^ 2 * C_gxy ^ 2 / lam ^ 4) * ‖Gyy x₁ y₁ - Gyy x₂ y₂‖ ^ 2 +
        (6 * C_gxy ^ 2 / lam ^ 2) * ‖gy_f x₁ y₁ - gy_f x₂ y₂‖ ^ 2 := by
  set M₁ := Gxy x₁ y₁; set M₂ := Gxy x₂ y₂
  set H₁ := Gyy_inv x₁ y₁; set H₂ := Gyy_inv x₂ y₂
  set v₁ := gy_f x₁ y₁; set v₂ := gy_f x₂ y₂
  have hH₁ := opNorm_inv_le_of_isLoewnerBounds hGyy₁ hlam hinv₁_r
  have hH₂ := opNorm_inv_le_of_isLoewnerBounds hGyy₂ hlam hinv₂_r
  have hHdiff := opNorm_inv_sub_inv_le hGyy₁ hGyy₂ hlam hinv₁_r hinv₁_l hinv₂_r
  have hC_gxy_nn : 0 ≤ C_gxy := (norm_nonneg M₂).trans hC_gxy
  have hrew : bilevelApproxGrad gx_f gy_f Gxy Gyy_inv x₁ y₁ -
      bilevelApproxGrad gx_f gy_f Gxy Gyy_inv x₂ y₂ = (gx_f x₁ y₁ - gx_f x₂ y₂) -
        ((M₁ - M₂) (H₁ v₁) + M₂ ((H₁ - H₂) v₁) + M₂ (H₂ (v₁ - v₂))) := by
    simp only [bilevelApproxGrad_def, sub_apply, map_sub, M₁, M₂, H₁, H₂, v₁, v₂]; abel
  have ht1 : ‖(M₁ - M₂) (H₁ v₁)‖ ^ 2 ≤ (C_fy ^ 2 / lam ^ 2) * ‖M₁ - M₂‖ ^ 2 := by
    have hnorm : ‖(M₁ - M₂) (H₁ v₁)‖ ≤ (C_fy / lam) * ‖M₁ - M₂‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans <|
        (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hH₁ hC_fy (norm_nonneg _) (inv_nonneg.mpr hlam.le)))
          (norm_nonneg _)).trans_eq (by ring)
    simpa only [mul_pow, div_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have ht2 : ‖M₂ ((H₁ - H₂) v₁)‖ ^ 2 ≤
      (C_fy ^ 2 * C_gxy ^ 2 / lam ^ 4) * ‖Gyy x₁ y₁ - Gyy x₂ y₂‖ ^ 2 := by
    have hnorm : ‖M₂ ((H₁ - H₂) v₁)‖ ≤ (C_fy * C_gxy / lam ^ 2) * ‖Gyy x₁ y₁ - Gyy x₂ y₂‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans <|
        (mul_le_mul hC_gxy ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hHdiff hC_fy (norm_nonneg _) (mul_nonneg (sq_nonneg _) (norm_nonneg _))))
          (norm_nonneg _) hC_gxy_nn).trans_eq (by ring)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rwa [mul_pow, show (C_fy * C_gxy / lam ^ 2) ^ 2 = C_fy ^ 2 * C_gxy ^ 2 / lam ^ 4 by ring] at hsq
  have ht3 : ‖M₂ (H₂ (v₁ - v₂))‖ ^ 2 ≤ (C_gxy ^ 2 / lam ^ 2) * ‖v₁ - v₂‖ ^ 2 := by
    have hnorm : ‖M₂ (H₂ (v₁ - v₂))‖ ≤ (C_gxy / lam) * ‖v₁ - v₂‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans <|
        (mul_le_mul hC_gxy ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hH₂ (norm_nonneg _)))
          (norm_nonneg _) hC_gxy_nn).trans_eq (by ring)
    simpa only [mul_pow, div_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have h1 := norm_sub_sq_le_two (gx_f x₁ y₁ - gx_f x₂ y₂)
    ((M₁ - M₂) (H₁ v₁) + M₂ ((H₁ - H₂) v₁) + M₂ (H₂ (v₁ - v₂)))
  have h2 := norm_add_three_sq_le ((M₁ - M₂) (H₁ v₁)) (M₂ ((H₁ - H₂) v₁)) (M₂ (H₂ (v₁ - v₂)))
  rw [hrew]
  linarith [show 6 * (C_fy ^ 2 / lam ^ 2 * ‖M₁ - M₂‖ ^ 2) = 6 * C_fy ^ 2 / lam ^ 2 * ‖M₁ - M₂‖ ^ 2
      by ring,
    show 6 * (C_fy ^ 2 * C_gxy ^ 2 / lam ^ 4 * ‖Gyy x₁ y₁ - Gyy x₂ y₂‖ ^ 2) =
      6 * C_fy ^ 2 * C_gxy ^ 2 / lam ^ 4 * ‖Gyy x₁ y₁ - Gyy x₂ y₂‖ ^ 2 by ring,
    show 6 * (C_gxy ^ 2 / lam ^ 2 * ‖v₁ - v₂‖ ^ 2) = 6 * C_gxy ^ 2 / lam ^ 2 * ‖v₁ - v₂‖ ^ 2
      by ring]

private lemma combine_bilevelC0_terms {L_fx L_fy L_gxy L_gyy C_fy C_gxy lam D a b c d : ℝ}
    (ha : a ≤ L_fx ^ 2 * D) (hb : b ≤ L_gxy ^ 2 * D) (hc : c ≤ L_gyy ^ 2 * D)
    (hd : d ≤ L_fy ^ 2 * D) :
    2 * a + (6 * C_fy ^ 2 / lam ^ 2) * b + (6 * C_fy ^ 2 * C_gxy ^ 2 / lam ^ 4) * c +
        (6 * C_gxy ^ 2 / lam ^ 2) * d ≤
      bilevelC0 L_fx L_fy L_gxy L_gyy C_fy C_gxy lam * D := by
  have h1 := mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ 2)
  have h2 := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 6 * C_fy ^ 2 / lam ^ 2)
  have h3 := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 6 * C_fy ^ 2 * C_gxy ^ 2 / lam ^ 4)
  have h4 := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 6 * C_gxy ^ 2 / lam ^ 2)
  rw [bilevelC0_def]
  linarith [show 2 * (L_fx ^ 2 * D) + 6 * C_fy ^ 2 / lam ^ 2 * (L_gxy ^ 2 * D) +
      6 * C_fy ^ 2 * C_gxy ^ 2 / lam ^ 4 * (L_gyy ^ 2 * D) +
      6 * C_gxy ^ 2 / lam ^ 2 * (L_fy ^ 2 * D) =
    (2 * L_fx ^ 2 + 6 * C_fy ^ 2 * L_gxy ^ 2 / lam ^ 2 +
      6 * C_fy ^ 2 * C_gxy ^ 2 * L_gyy ^ 2 / lam ^ 4 +
      6 * L_fy ^ 2 * C_gxy ^ 2 / lam ^ 2) * D by ring]

/-- Fixed-`x` squared error bound for `bilevelApproxGrad`:
`‖bilevelApproxGrad ... x y - bilevelApproxGrad ... x y'‖ ^ 2 ≤ bilevelC0 ... * ‖y - y'‖ ^ 2`. -/
theorem norm_bilevelApproxGrad_sub_sq_le
    {E H : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {gx_f : E → H → E} {gy_f : E → H → H} {Gxy : E → H → (H →L[ℝ] E)}
    {Gyy Gyy_inv : E → H → (H →L[ℝ] H)} {L_fx L_fy L_gxy L_gyy C_fy C_gxy lam C_gyy : ℝ} {x : E}
    (hlam : 0 < lam) (hGyy_loew : ∀ y, IsLoewnerBounds (Gyy x y) lam C_gyy)
    (hGyy_right : ∀ y, (Gyy x y).comp (Gyy_inv x y) = 1)
    (hGyy_left : ∀ y, (Gyy_inv x y).comp (Gyy x y) = 1)
    (hC_fy : ∀ y, ‖gy_f x y‖ ≤ C_fy) (hC_gxy : ∀ y, ‖Gxy x y‖ ≤ C_gxy)
    (hL_fx : ∀ y₁ y₂, ‖gx_f x y₁ - gx_f x y₂‖ ≤ L_fx * ‖y₁ - y₂‖)
    (hL_fy : ∀ y₁ y₂, ‖gy_f x y₁ - gy_f x y₂‖ ≤ L_fy * ‖y₁ - y₂‖)
    (hL_gxy : ∀ y₁ y₂, ‖Gxy x y₁ - Gxy x y₂‖ ≤ L_gxy * ‖y₁ - y₂‖)
    (hL_gyy : ∀ y₁ y₂, ‖Gyy x y₁ - Gyy x y₂‖ ≤ L_gyy * ‖y₁ - y₂‖) (y y' : H) :
    ‖bilevelApproxGrad gx_f gy_f Gxy Gyy_inv x y -
        bilevelApproxGrad gx_f gy_f Gxy Gyy_inv x y'‖ ^ 2 ≤
      bilevelC0 L_fx L_fy L_gxy L_gyy C_fy C_gxy lam * ‖y - y'‖ ^ 2 :=
  (bilevelApproxGrad_diff_sq_le_terms gx_f hlam (hGyy_loew y) (hGyy_loew y')
    (hGyy_right y) (hGyy_left y) (hGyy_right y') (hC_fy y) (hC_gxy y')).trans <|
    combine_bilevelC0_terms
      (by simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hL_fx y y') 2)
      (by simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hL_gxy y y') 2)
      (by simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hL_gyy y y') 2)
      (by simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hL_fy y y') 2)

section JointSmoothness

variable {E H : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {gx_f : E → H → E} {gy_f : E → H → H} {Gxy : E → H → (H →L[ℝ] E)}
  {Gyy Gyy_inv : E → H → (H →L[ℝ] H)} {L_fx L_fy L_gxy L_gyy C_fy C_gxy lam C_gyy : ℝ}
  (hlam : 0 < lam) (hGyy_loew : ∀ x y, IsLoewnerBounds (Gyy x y) lam C_gyy)
  (hGyy_right : ∀ x y, (Gyy x y).comp (Gyy_inv x y) = 1)
  (hGyy_left : ∀ x y, (Gyy_inv x y).comp (Gyy x y) = 1)
  (hC_fy : ∀ x y, ‖gy_f x y‖ ≤ C_fy) (hC_gxy : ∀ x y, ‖Gxy x y‖ ≤ C_gxy)
  (hL_fx : ∀ x₁ x₂ y₁ y₂,
    ‖gx_f x₁ y₁ - gx_f x₂ y₂‖ ^ 2 ≤ L_fx ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
  (hL_fy : ∀ x₁ x₂ y₁ y₂,
    ‖gy_f x₁ y₁ - gy_f x₂ y₂‖ ^ 2 ≤ L_fy ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
  (hL_gxy : ∀ x₁ x₂ y₁ y₂,
    ‖Gxy x₁ y₁ - Gxy x₂ y₂‖ ^ 2 ≤ L_gxy ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
  (hL_gyy : ∀ x₁ x₂ y₁ y₂,
    ‖Gyy x₁ y₁ - Gyy x₂ y₂‖ ^ 2 ≤ L_gyy ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))

include hlam hGyy_loew hGyy_right hGyy_left hC_fy hC_gxy hL_fx hL_fy hL_gxy hL_gyy

/-- Two-point squared Lipschitz bound for `bilevelApproxGrad` in `(x, y)` with respect to
`‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2`. -/
theorem norm_bilevelApproxGrad_sub_sq_le_joint (x₁ x₂ : E) (y₁ y₂ : H) :
    ‖bilevelApproxGrad gx_f gy_f Gxy Gyy_inv x₁ y₁ -
        bilevelApproxGrad gx_f gy_f Gxy Gyy_inv x₂ y₂‖ ^ 2 ≤
      bilevelC0 L_fx L_fy L_gxy L_gyy C_fy C_gxy lam * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) :=
  (bilevelApproxGrad_diff_sq_le_terms gx_f hlam (hGyy_loew x₁ y₁) (hGyy_loew x₂ y₂)
    (hGyy_right x₁ y₁) (hGyy_left x₁ y₁) (hGyy_right x₂ y₂) (hC_fy x₁ y₁) (hC_gxy x₂ y₂)).trans <|
    combine_bilevelC0_terms (hL_fx x₁ x₂ y₁ y₂) (hL_gxy x₁ x₂ y₁ y₂) (hL_gyy x₁ x₂ y₁ y₂)
      (hL_fy x₁ x₂ y₁ y₂)

/-- Squared Lipschitz bound for the exact bilevel hypergradient `bilevelHypergrad`:
`‖bilevelHypergrad ... x₁ - bilevelHypergrad ... x₂‖ ^ 2 ≤ bilevelC0 ... * (1 + L_y ^ 2) *
‖x₁ - x₂‖ ^ 2`. -/
theorem norm_bilevelHypergrad_sub_sq_le {yStar : E → H} {L_y : ℝ}
    (hLy : ∀ x₁ x₂, ‖yStar x₁ - yStar x₂‖ ≤ L_y * ‖x₁ - x₂‖) (x₁ x₂ : E) :
    ‖bilevelHypergrad gx_f gy_f Gxy Gyy_inv yStar x₁ -
        bilevelHypergrad gx_f gy_f Gxy Gyy_inv yStar x₂‖ ^ 2 ≤
      bilevelC0 L_fx L_fy L_gxy L_gyy C_fy C_gxy lam * (1 + L_y ^ 2) * ‖x₁ - x₂‖ ^ 2 := by
  have hjoint := norm_bilevelApproxGrad_sub_sq_le_joint hlam hGyy_loew hGyy_right hGyy_left
    hC_fy hC_gxy hL_fx hL_fy hL_gxy hL_gyy x₁ x₂ (yStar x₁) (yStar x₂)
  have hy_sq : ‖yStar x₁ - yStar x₂‖ ^ 2 ≤ L_y ^ 2 * ‖x₁ - x₂‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hLy x₁ x₂) 2
  rw [bilevelHypergrad_def, bilevelHypergrad_def, mul_assoc]
  exact hjoint.trans (mul_le_mul_of_nonneg_left (by linarith)
    (bilevelC0_nonneg L_fx L_fy L_gxy L_gyy C_fy C_gxy lam))

/-- Lipschitz continuity of the exact bilevel hypergradient with constant `bilevelLF`. -/
theorem norm_bilevelHypergrad_sub_le {yStar : E → H} {L_y : ℝ}
    (hLy : ∀ x₁ x₂, ‖yStar x₁ - yStar x₂‖ ≤ L_y * ‖x₁ - x₂‖) (x₁ x₂ : E) :
    ‖bilevelHypergrad gx_f gy_f Gxy Gyy_inv yStar x₁ -
        bilevelHypergrad gx_f gy_f Gxy Gyy_inv yStar x₂‖ ≤
      bilevelLF L_fx L_fy L_gxy L_gyy C_fy C_gxy lam L_y * ‖x₁ - x₂‖ := by
  have hsq := norm_bilevelHypergrad_sub_sq_le hlam hGyy_loew hGyy_right hGyy_left
    hC_fy hC_gxy hL_fx hL_fy hL_gxy hL_gyy hLy x₁ x₂
  rw [← bilevelLF_sq L_fx L_fy L_gxy L_gyy C_fy C_gxy lam L_y, ← mul_pow] at hsq
  have hrhs_nn : 0 ≤ bilevelLF L_fx L_fy L_gxy L_gyy C_fy C_gxy lam L_y * ‖x₁ - x₂‖ :=
    mul_nonneg (bilevelLF_nonneg _ _ _ _ _ _ _ _) (norm_nonneg _)
  nlinarith [norm_nonneg (bilevelHypergrad gx_f gy_f Gxy Gyy_inv yStar x₁ -
    bilevelHypergrad gx_f gy_f Gxy Gyy_inv yStar x₂)]

end JointSmoothness

/-- Global `bilevelLF`-smoothness (`TauCeti.HasLipschitzGrad`) of `F x = f x (yStar x)` with
gradient `bilevelHypergrad`. -/
theorem hasLipschitzGrad_bilevelObj
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : E → H → ℝ} {gx_f : E → H → E} {gy_f : E → H → H} {Gxy : E → H → (H →L[ℝ] E)}
    {Gyy Gyy_inv : E → H → (H →L[ℝ] H)} {yStar : E → H}
    {L_fx L_fy L_gxy L_gyy C_fy C_gxy lam C_gyy L_y : ℝ}
    (hlam : 0 < lam) (hGyy_loew : ∀ x y, IsLoewnerBounds (Gyy x y) lam C_gyy)
    (hGyy_right : ∀ x y, (Gyy x y).comp (Gyy_inv x y) = 1)
    (hGyy_left : ∀ x y, (Gyy_inv x y).comp (Gyy x y) = 1)
    (hC_fy : ∀ x y, ‖gy_f x y‖ ≤ C_fy) (hC_gxy : ∀ x y, ‖Gxy x y‖ ≤ C_gxy)
    (hL_fx : ∀ x₁ x₂ y₁ y₂,
      ‖gx_f x₁ y₁ - gx_f x₂ y₂‖ ^ 2 ≤ L_fx ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hL_fy : ∀ x₁ x₂ y₁ y₂,
      ‖gy_f x₁ y₁ - gy_f x₂ y₂‖ ^ 2 ≤ L_fy ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hL_gxy : ∀ x₁ x₂ y₁ y₂,
      ‖Gxy x₁ y₁ - Gxy x₂ y₂‖ ^ 2 ≤ L_gxy ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hL_gyy : ∀ x₁ x₂ y₁ y₂,
      ‖Gyy x₁ y₁ - Gyy x₂ y₂‖ ^ 2 ≤ L_gyy ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hLy : ∀ x₁ x₂, ‖yStar x₁ - yStar x₂‖ ≤ L_y * ‖x₁ - x₂‖)
    (hderiv : ∀ x : E, HasFDerivAt (fun x' : E ↦ f x' (yStar x'))
      (innerSL ℝ (bilevelHypergrad gx_f gy_f Gxy Gyy_inv yStar x)) x) :
    TauCeti.HasLipschitzGrad (bilevelLF L_fx L_fy L_gxy L_gyy C_fy C_gxy lam L_y)
      (fun x : E ↦ f x (yStar x)) (bilevelHypergrad gx_f gy_f Gxy Gyy_inv yStar) :=
  ⟨bilevelLF_nonneg _ _ _ _ _ _ _ _, hderiv,
    norm_bilevelHypergrad_sub_le hlam hGyy_loew hGyy_right hGyy_left
      hC_fy hC_gxy hL_fx hL_fy hL_gxy hL_gyy hLy⟩

end BilevelHypergrad

/-! ### Bilevel Outer-Loop Smooth Descent -/

section SmoothDescent

/-- Pointwise smooth descent inequality for an outer momentum step `x - η_x • z` when
`TauCeti.HasLipschitzGrad L_F F gradF`, `0 ≤ η_x`, and `η_x * L_F ≤ 1 / 2`. -/
theorem sbo_smooth_descent_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L_F η_x : ℝ} {F : E → ℝ} {gradF : E → E}
    (hF : TauCeti.HasLipschitzGrad L_F F gradF) (hη : 0 ≤ η_x) (hηL : η_x * L_F ≤ 1 / 2)
    (x z : E) :
    F (x - η_x • z) ≤
      F x + (η_x / 2) * ‖gradF x - z‖ ^ 2 - (η_x / 2) * ‖gradF x‖ ^ 2 -
        (η_x / 4) * ‖z‖ ^ 2 := by
  have hdesc := hF.apply_le_add_inner_add_div_norm_sq x (x - η_x • z)
  rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hη, mul_pow] at hdesc
  have hpol := norm_sub_sq_real (gradF x) z
  have hlin : -(η_x * ⟪gradF x, z⟫_ℝ) =
      (η_x / 2) * ‖gradF x - z‖ ^ 2 - (η_x / 2) * ‖gradF x‖ ^ 2 - (η_x / 2) * ‖z‖ ^ 2 := by
    nlinarith
  have hcoeff : L_F * η_x ^ 2 / 2 ≤ η_x / 4 := by
    have hmul := mul_le_mul_of_nonneg_left hηL (by linarith : 0 ≤ η_x / 2)
    linarith [show η_x / 2 * (η_x * L_F) = L_F * η_x ^ 2 / 2 by ring]
  have hquad : L_F / 2 * (η_x ^ 2 * ‖z‖ ^ 2) ≤ (η_x / 4) * ‖z‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖z‖)
    linarith [show L_F / 2 * (η_x ^ 2 * ‖z‖ ^ 2) = L_F * η_x ^ 2 / 2 * ‖z‖ ^ 2 by ring]
  linarith

/-- Expectation form of the bilevel smooth descent inequality on a finite measure space when
`x, z ∈ L²(P)` and `x_next =ᵐ[P] fun ω ↦ x ω - η_x • z ω`. -/
theorem integral_sbo_smooth_descent_le
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Measure Ω} [IsFiniteMeasure P] {L_F η_x : ℝ} {F : E → ℝ} {gradF : E → E}
    (hF : TauCeti.HasLipschitzGrad L_F F gradF) (hη : 0 ≤ η_x) (hηL : η_x * L_F ≤ 1 / 2)
    {x x_next z : Ω → E} (hx_L2 : MemLp x 2 P) (hz_L2 : MemLp z 2 P)
    (hx_next : x_next =ᵐ[P] fun ω ↦ x ω - η_x • z ω) :
    ∫ ω, F (x_next ω) ∂P ≤
      ∫ ω, F (x ω) ∂P + (η_x / 2) * ∫ ω, ‖gradF (x ω) - z ω‖ ^ 2 ∂P -
        (η_x / 2) * ∫ ω, ‖gradF (x ω)‖ ^ 2 ∂P - (η_x / 4) * ∫ ω, ‖z ω‖ ^ 2 ∂P := by
  have hx_next_L2 := (hx_L2.sub (hz_L2.const_smul η_x)).ae_eq hx_next.symm
  have hg_L2 := memLp_grad_of_hasLipschitzGrad hF hx_L2
  have hFx_int := integrable_comp_of_hasLipschitzGrad hF hx_L2
  have hFxn_int := integrable_comp_of_hasLipschitzGrad hF hx_next_L2
  have hg_sq_int := hg_L2.integrable_norm_pow (by norm_num)
  have herr_sq_int := (hg_L2.sub hz_L2).integrable_norm_pow (by norm_num)
  have hz_sq_int := hz_L2.integrable_norm_pow (by norm_num)
  have hrhs_int : Integrable (fun ω ↦ F (x ω) + (η_x / 2) * ‖gradF (x ω) - z ω‖ ^ 2 -
      (η_x / 2) * ‖gradF (x ω)‖ ^ 2 - (η_x / 4) * ‖z ω‖ ^ 2) P :=
    ((hFx_int.add (herr_sq_int.const_mul _)).sub (hg_sq_int.const_mul _)).sub
      (hz_sq_int.const_mul _)
  have hae : (fun ω ↦ F (x_next ω)) ≤ᵐ[P] fun ω ↦ F (x ω) + (η_x / 2) * ‖gradF (x ω) - z ω‖ ^ 2 -
      (η_x / 2) * ‖gradF (x ω)‖ ^ 2 - (η_x / 4) * ‖z ω‖ ^ 2 := by
    filter_upwards [hx_next] with ω hω
    rw [hω]; exact sbo_smooth_descent_le hF hη hηL (x ω) (z ω)
  refine (integral_mono_ae hFxn_int hrhs_int hae).trans_eq ?_
  rw [integral_sub
        (f := fun ω ↦
          F (x ω) + (η_x / 2) * ‖gradF (x ω) - z ω‖ ^ 2 - (η_x / 2) * ‖gradF (x ω)‖ ^ 2)
        (g := fun ω ↦ (η_x / 4) * ‖z ω‖ ^ 2)
        ((hFx_int.add (herr_sq_int.const_mul (η_x / 2))).sub (hg_sq_int.const_mul (η_x / 2)))
        (hz_sq_int.const_mul (η_x / 4)),
    integral_sub (f := fun ω ↦ F (x ω) + (η_x / 2) * ‖gradF (x ω) - z ω‖ ^ 2)
        (g := fun ω ↦ (η_x / 2) * ‖gradF (x ω)‖ ^ 2)
        (hFx_int.add (herr_sq_int.const_mul (η_x / 2))) (hg_sq_int.const_mul (η_x / 2)),
    integral_add (f := fun ω ↦ F (x ω)) (g := fun ω ↦ (η_x / 2) * ‖gradF (x ω) - z ω‖ ^ 2)
        hFx_int (herr_sq_int.const_mul (η_x / 2)),
    integral_const_mul, integral_const_mul, integral_const_mul]

end SmoothDescent

/-! ### Randomized Neumann Inverse-Hessian Estimator -/

section NeumannEstDefs

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Ordered Neumann product `∏_{i=0}^{p-1} (1 - C_gyy⁻¹ • O_gyy i)`. -/
def neumannProd (C_gyy : ℝ) (O_gyy : ℕ → H →L[ℝ] H) : ℕ → H →L[ℝ] H
  | 0 => 1
  | p + 1 => (neumannProd C_gyy O_gyy p).comp ((1 : H →L[ℝ] H) - C_gyy⁻¹ • O_gyy p)

/-- Defining recurrence for `Papers.«arxiv-2104.14840».neumannProd`. -/
theorem neumannProd_def (C_gyy : ℝ) (O_gyy : ℕ → H →L[ℝ] H) (p : ℕ) :
    neumannProd C_gyy O_gyy p =
      Nat.casesOn p (1 : H →L[ℝ] H) fun q ↦
        (neumannProd C_gyy O_gyy q).comp ((1 : H →L[ℝ] H) - C_gyy⁻¹ • O_gyy q) := by
  cases p <;> rfl

/-- Empty Neumann product equals the identity operator. -/
@[simp, grind =]
theorem neumannProd_zero (C_gyy : ℝ) (O_gyy : ℕ → H →L[ℝ] H) :
    neumannProd C_gyy O_gyy 0 = 1 := rfl

/-- Recursive step for `Papers.«arxiv-2104.14840».neumannProd`. -/
@[simp, grind =]
theorem neumannProd_succ (C_gyy : ℝ) (O_gyy : ℕ → H →L[ℝ] H) (p : ℕ) :
    neumannProd C_gyy O_gyy (p + 1) =
      (neumannProd C_gyy O_gyy p).comp ((1 : H →L[ℝ] H) - C_gyy⁻¹ • O_gyy p) := rfl

/-- Scaled randomized Neumann inverse-Hessian estimator `((k : ℝ) / C_gyy) • neumannProd ...`. -/
def neumannInvEst (C_gyy : ℝ) (k p : ℕ) (O_gyy : ℕ → H →L[ℝ] H) : H →L[ℝ] H :=
  ((k : ℝ) / C_gyy) • neumannProd C_gyy O_gyy p

/-- Defining formula for `Papers.«arxiv-2104.14840».neumannInvEst`. -/
theorem neumannInvEst_def (C_gyy : ℝ) (k p : ℕ) (O_gyy : ℕ → H →L[ℝ] H) :
    neumannInvEst C_gyy k p O_gyy = ((k : ℝ) / C_gyy) • neumannProd C_gyy O_gyy p := rfl

/-- Zero-length randomized Neumann estimator equals `(k / C_gyy) • 1`. -/
@[simp, grind =]
theorem neumannInvEst_zero (C_gyy : ℝ) (k : ℕ) (O_gyy : ℕ → H →L[ℝ] H) :
    neumannInvEst C_gyy k 0 O_gyy = ((k : ℝ) / C_gyy) • (1 : H →L[ℝ] H) := rfl

private lemma neumannProd_congr_lt {C_gyy : ℝ} {O₁ O₂ : ℕ → H →L[ℝ] H} {m : ℕ}
    (h : ∀ i < m, O₁ i = O₂ i) : neumannProd C_gyy O₁ m = neumannProd C_gyy O₂ m := by
  induction m with
  | zero => rfl
  | succ q ih =>
    simp only [neumannProd_succ, ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi), h q (Nat.lt_succ_self q)]

private lemma continuous_neumannProd_finset (C_gyy : ℝ) (j m : ℕ) (hm : m ≤ j) :
    Continuous (fun f : ↥(Finset.range j) → (H →L[ℝ] H) ↦
      neumannProd C_gyy (fun i ↦ if hi : i ∈ Finset.range j then f ⟨i, hi⟩ else 0) m) := by
  induction m with
  | zero => exact continuous_const
  | succ q ih =>
    have hq_mem : q ∈ Finset.range j := Finset.mem_range.mpr hm
    let idx : ↥(Finset.range j) := ⟨q, hq_mem⟩
    have hcur : Continuous (fun f : ↥(Finset.range j) → (H →L[ℝ] H) ↦
        (1 : H →L[ℝ] H) - C_gyy⁻¹ • (if hi : q ∈ Finset.range j then f ⟨q, hi⟩ else 0)) := by
      simp only [hq_mem, ↓reduceDIte]
      exact continuous_const.sub ((continuous_apply idx).const_smul C_gyy⁻¹)
    have hmul : Continuous fun z : (H →L[ℝ] H) × (H →L[ℝ] H) ↦ z.1.comp z.2 := by
      simpa only [← ContinuousLinearMap.mul_def] using continuous_mul (M := H →L[ℝ] H)
    simpa only [neumannProd_succ, Function.comp_def] using
      hmul.comp ((ih (Nat.le_of_succ_le hm)).prodMk hcur)

end NeumannEstDefs

section RandomizedNeumann

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Deterministic operator-norm bound `‖neumannProd C_gyy O_gyy p‖ ≤ 1`. -/
theorem opNorm_neumannProd_le_one {C_gyy : ℝ} {O_gyy : ℕ → H →L[ℝ] H} {p : ℕ}
    (hC : 0 < C_gyy) (hbd : ∀ i < p, IsLoewnerBounds (O_gyy i) 0 C_gyy) :
    ‖neumannProd C_gyy O_gyy p‖ ≤ 1 := by
  induction p with
  | zero => rw [neumannProd_zero]; exact ContinuousLinearMap.norm_id_le
  | succ p ih =>
    rw [neumannProd_succ]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul (ih fun i hi ↦ hbd i (Nat.lt_succ_of_lt hi))
        (opNorm_id_sub_smul_le_one_of_isLoewnerBounds (hbd p (Nat.lt_succ_self p)) hC)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- Deterministic norm bound `‖neumannInvEst C_gyy k p O_gyy‖ ≤ k / C_gyy`. -/
theorem opNorm_neumannInvEst_le {C_gyy : ℝ} {k p : ℕ} {O_gyy : ℕ → H →L[ℝ] H}
    (hC : 0 < C_gyy) (hbd : ∀ i < p, IsLoewnerBounds (O_gyy i) 0 C_gyy) :
    ‖neumannInvEst C_gyy k p O_gyy‖ ≤ (k : ℝ) / C_gyy := by
  rw [neumannInvEst_def, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (Nat.cast_nonneg k) hC.le)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (opNorm_neumannProd_le_one hC hbd)
    (div_nonneg (Nat.cast_nonneg k) hC.le)

/-- Deterministic residual bound `‖A_inv - neumannInvEst C_gyy k p O_gyy‖ ≤ lam⁻¹ + k / C_gyy`. -/
theorem opNorm_inv_sub_neumannInvEst_le {A A_inv : H →L[ℝ] H} {lam C_A C_gyy : ℝ}
    {k p : ℕ} {O_gyy : ℕ → H →L[ℝ] H} (hA : IsLoewnerBounds A lam C_A) (hlam : 0 < lam)
    (hinv : A.comp A_inv = 1) (hC : 0 < C_gyy)
    (hbd : ∀ i < p, IsLoewnerBounds (O_gyy i) 0 C_gyy) :
    ‖A_inv - neumannInvEst C_gyy k p O_gyy‖ ≤ lam⁻¹ + (k : ℝ) / C_gyy :=
  (norm_sub_le A_inv _).trans
    (add_le_add (opNorm_inv_le_of_isLoewnerBounds hA hlam hinv) (opNorm_neumannInvEst_le hC hbd))

private lemma ae_forall_lt_loewner {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {C_gyy : ℝ} {O_gyy : ℕ → Ω → (H →L[ℝ] H)} {p : ℕ}
    (hbd : ∀ i < p, ∀ᵐ ω ∂P, IsLoewnerBounds (O_gyy i ω) 0 C_gyy) :
    ∀ᵐ ω ∂P, ∀ i < p, IsLoewnerBounds (O_gyy i ω) 0 C_gyy := by
  induction p with
  | zero => exact Eventually.of_forall fun _ _ hi ↦ absurd hi (Nat.not_lt_zero _)
  | succ q ih =>
    filter_upwards [ih fun i hi ↦ hbd i (Nat.lt_succ_of_lt hi),
      hbd q (Nat.lt_succ_self q)] with ω hω hq i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact hω i hlt
    · exact hq

/-- Integrability of `ω ↦ neumannProd C_gyy (fun i ↦ O_gyy i ω) p` on any finite measure space. -/
theorem integrable_neumannProd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {C_gyy : ℝ} {O_gyy : ℕ → Ω → (H →L[ℝ] H)} {p : ℕ} (hC : 0 < C_gyy)
    (hmeas : ∀ i < p, AEStronglyMeasurable (O_gyy i) P)
    (hbd : ∀ i < p, ∀ᵐ ω ∂P, IsLoewnerBounds (O_gyy i ω) 0 C_gyy) :
    Integrable (fun ω ↦ neumannProd C_gyy (fun i ↦ O_gyy i ω) p) P := by
  have haesm : AEStronglyMeasurable (fun ω ↦ neumannProd C_gyy (fun i ↦ O_gyy i ω) p) P := by
    induction p with
    | zero => exact aestronglyMeasurable_const
    | succ q ih =>
      have hcur : AEStronglyMeasurable (fun ω ↦ (1 : H →L[ℝ] H) - C_gyy⁻¹ • O_gyy q ω) P :=
        aestronglyMeasurable_const.sub ((hmeas q (Nat.lt_succ_self q)).const_smul C_gyy⁻¹)
      have hmul : Continuous fun z : (H →L[ℝ] H) × (H →L[ℝ] H) ↦ z.1.comp z.2 := by
        simpa only [← ContinuousLinearMap.mul_def] using continuous_mul (M := H →L[ℝ] H)
      exact hmul.comp_aestronglyMeasurable
        ((ih (fun i hi ↦ hmeas i (Nat.lt_succ_of_lt hi))
          (fun i hi ↦ hbd i (Nat.lt_succ_of_lt hi))).prodMk hcur)
  refine Integrable.of_bound haesm 1 ?_
  filter_upwards [ae_forall_lt_loewner hbd] with ω hω
  exact opNorm_neumannProd_le_one hC hω

section ProbExpectation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {mOp : MeasurableSpace (H →L[ℝ] H)} (hBorel : BorelSpace (H →L[ℝ] H))
include hBorel

omit [CompleteSpace H] in
/-- Mutual independence `iIndepFun O_gyy P` on a second-countable operator space implies
progressive independence of `neumannProd ... j` from `O_gyy j`. -/
theorem indepFun_neumannProd_of_iIndepFun (hSC : SecondCountableTopology (H →L[ℝ] H))
    {C_gyy : ℝ} {O_gyy : ℕ → Ω → (H →L[ℝ] H)}
    (h_indep : iIndepFun O_gyy P)
    (hmeas : ∀ i : ℕ, AEStronglyMeasurable (O_gyy i) P) (j : ℕ) :
    IndepFun (fun ω ↦ neumannProd C_gyy (fun i ↦ O_gyy i ω) j) (O_gyy j) P := by
  have := hBorel; have := hSC
  have hfin := h_indep.indepFun_finset₀ (Finset.range j) ({j} : Finset ℕ)
    (Finset.disjoint_singleton_right.2 Finset.notMem_range_self)
    fun i ↦ (hmeas i).aemeasurable
  let φ : (↥(Finset.range j) → (H →L[ℝ] H)) → (H →L[ℝ] H) :=
    fun f ↦ neumannProd C_gyy (fun i ↦ if hi : i ∈ Finset.range j then f ⟨i, hi⟩ else 0) j
  let jMem : ↥({j} : Finset ℕ) := ⟨j, Finset.mem_singleton_self j⟩
  have hcomp := hfin.comp (continuous_neumannProd_finset (H := H) C_gyy j j le_rfl).measurable
    (measurable_pi_apply jMem)
  have hleft : (φ ∘ fun ω (i : ↥(Finset.range j)) ↦ O_gyy i ω) =
      fun ω ↦ neumannProd C_gyy (fun i ↦ O_gyy i ω) j := by
    funext ω; dsimp only [Function.comp_def, φ]
    refine neumannProd_congr_lt (H := H) fun i hi ↦ ?_
    simp only [Finset.mem_range.mpr hi, ↓reduceDIte]
  exact hleft ▸ hcomp

variable [IsProbabilityMeasure P]

/-- Exact expectation of `neumannProd` under progressive independence:
`∫ ω, neumannProd C_gyy (fun i ↦ O_gyy i ω) p ∂P = (1 - C_gyy⁻¹ • A) ^ p`. -/
theorem integral_neumannProd_eq_pow {C_gyy : ℝ} {A : H →L[ℝ] H}
    {O_gyy : ℕ → Ω → (H →L[ℝ] H)} {p : ℕ} (hC : 0 < C_gyy)
    (hmeas : ∀ i < p, AEStronglyMeasurable (O_gyy i) P)
    (hbd : ∀ i < p, ∀ᵐ ω ∂P, IsLoewnerBounds (O_gyy i ω) 0 C_gyy)
    (hunbiased : ∀ i < p, ∫ ω, O_gyy i ω ∂P = A)
    (hindep : ∀ j < p, IndepFun (fun ω ↦ neumannProd C_gyy (fun i ↦ O_gyy i ω) j) (O_gyy j) P) :
    ∫ ω, neumannProd C_gyy (fun i ↦ O_gyy i ω) p ∂P = ((1 : H →L[ℝ] H) - C_gyy⁻¹ • A) ^ p := by
  have := hBorel
  induction p with
  | zero => simp [integral_const, probReal_univ]
  | succ p ih =>
    have hprev_eq := ih (fun i hi ↦ hmeas i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ hbd i (Nat.lt_succ_of_lt hi)) (fun i hi ↦ hunbiased i (Nat.lt_succ_of_lt hi))
      (fun j hj ↦ hindep j (Nat.lt_succ_of_lt hj))
    let X : Ω → (H →L[ℝ] H) := fun ω ↦ neumannProd C_gyy (fun i ↦ O_gyy i ω) p
    let Y : Ω → (H →L[ℝ] H) := fun ω ↦ (1 : H →L[ℝ] H) - C_gyy⁻¹ • O_gyy p ω
    have hX_int : Integrable X P := integrable_neumannProd hC
      (fun i hi ↦ hmeas i (Nat.lt_succ_of_lt hi)) (fun i hi ↦ hbd i (Nat.lt_succ_of_lt hi))
    have hO_int : Integrable (O_gyy p) P := by
      refine Integrable.of_bound (hmeas p (Nat.lt_succ_self p)) C_gyy ?_
      filter_upwards [hbd p (Nat.lt_succ_self p)] with ω hω
      exact opNorm_le_of_isLoewnerBounds hω le_rfl hC.le
    have hY_int : Integrable Y P := (integrable_const (1 : H →L[ℝ] H)).sub (hO_int.smul C_gyy⁻¹)
    have hXY : IndepFun X Y P := (hindep p (Nat.lt_succ_self p)).comp measurable_id
      (continuous_const.sub (continuous_id.const_smul C_gyy⁻¹)).measurable
    have hbilin := hXY.integral_bilin hX_int hY_int (ContinuousLinearMap.compL ℝ H H H)
    have hY_mean : ∫ ω, Y ω ∂P = (1 : H →L[ℝ] H) - C_gyy⁻¹ • A := by
      dsimp only [Y]
      rw [integral_sub (f := fun _ ↦ (1 : H →L[ℝ] H)) (g := fun ω ↦ C_gyy⁻¹ • O_gyy p ω)
          (integrable_const _) (hO_int.smul C_gyy⁻¹),
        integral_const, probReal_univ, one_smul, integral_smul, hunbiased p (Nat.lt_succ_self p)]
    have hrew : (fun ω ↦ neumannProd C_gyy (fun i ↦ O_gyy i ω) (p + 1)) =
        fun ω ↦ ContinuousLinearMap.compL ℝ H H H (X ω) (Y ω) := by ext ω; simp [X, Y]
    rw [hrew, hbilin, ContinuousLinearMap.compL_apply, hprev_eq, hY_mean, pow_succ,
      ContinuousLinearMap.mul_def]

/-- Exact expectation identity on `(Fin k × Ω, uniformFinMeasure k × P)`: the expected randomized
Neumann inverse-Hessian estimator equals `neumannPartialSum C_gyy k A`. -/
theorem integral_neumannInvEst_eq_neumannPartialSum
    {C_gyy : ℝ} {A : H →L[ℝ] H} {O_gyy : ℕ → Ω → (H →L[ℝ] H)} {k : ℕ} (hk : 1 ≤ k)
    (hC : 0 < C_gyy) (hmeas : ∀ i < k, AEStronglyMeasurable (O_gyy i) P)
    (hbd : ∀ i < k, ∀ᵐ ω ∂P, IsLoewnerBounds (O_gyy i ω) 0 C_gyy)
    (hunbiased : ∀ i < k, ∫ ω, O_gyy i ω ∂P = A)
    (hindep : ∀ j < k, IndepFun (fun ω ↦ neumannProd C_gyy (fun i ↦ O_gyy i ω) j) (O_gyy j) P) :
    ∫ z : Fin k × Ω, neumannInvEst C_gyy k z.1 (fun i ↦ O_gyy i z.2)
        ∂((ProbabilityTheory.uniformFinMeasure k hk).prod P) =
      neumannPartialSum C_gyy k A := by
  let μ := ProbabilityTheory.uniformFinMeasure k hk
  let F : Fin k × Ω → (H →L[ℝ] H) := fun z ↦ neumannInvEst C_gyy k z.1 (fun i ↦ O_gyy i z.2)
  have hF_int : Integrable F (μ.prod P) := by
    have hsum : F = fun z ↦ ∑ p : Fin k, (({p} : Set (Fin k)) ×ˢ (Set.univ : Set Ω)).indicator
        (fun q : Fin k × Ω ↦ neumannInvEst C_gyy k p (fun i ↦ O_gyy i q.2)) z := by
      ext ⟨p, ω⟩; rw [Finset.sum_eq_single p]
      · simp [F]
      · intro q _ hqp; simp [hqp.symm]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    rw [hsum]
    refine integrable_finsetSum Finset.univ fun p _ ↦ ?_
    have hint_p : Integrable (fun ω ↦ neumannInvEst C_gyy k p (fun i ↦ O_gyy i ω)) P :=
      (integrable_neumannProd hC (fun i hi ↦ hmeas i (hi.trans p.isLt))
        (fun i hi ↦ hbd i (hi.trans p.isLt))).smul ((k : ℝ) / C_gyy)
    exact ((MeasureTheory.measurePreserving_snd (μ := μ) (ν := P)).integrable_comp_of_integrable
      hint_p).indicator ((measurableSet_singleton p).prod MeasurableSet.univ)
  have hinner : ∀ p : Fin k, ∫ ω, neumannInvEst C_gyy k p (fun i ↦ O_gyy i ω) ∂P =
      ((k : ℝ) / C_gyy) • ((1 : H →L[ℝ] H) - C_gyy⁻¹ • A) ^ (p : ℕ) := fun p ↦ by
    simp only [neumannInvEst_def, integral_smul]
    rw [integral_neumannProd_eq_pow hBorel hC (fun i hi ↦ hmeas i (hi.trans p.isLt))
      (fun i hi ↦ hbd i (hi.trans p.isLt)) (fun i hi ↦ hunbiased i (hi.trans p.isLt))
      (fun j hj ↦ hindep j (hj.trans p.isLt))]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [MeasureTheory.integral_prod F hF_int]; dsimp only [F]; simp_rw [hinner]
  rw [integral_fintype .of_finite]
  simp only [μ, ProbabilityTheory.uniformFinMeasure_real_singleton, smul_smul,
    show (k : ℝ)⁻¹ * ((k : ℝ) / C_gyy) = C_gyy⁻¹ by field_simp [hk_ne]]
  rw [← Finset.smul_sum, Fin.sum_univ_eq_sum_range, neumannPartialSum_def]

/-- Bias bound for the randomized Neumann inverse-Hessian estimator on `(Fin k × Ω,
uniformFinMeasure k × P)`: `‖E[neumannInvEst] - A_inv‖ ≤ lam⁻¹ * (1 - lam / C_gyy) ^ k`. -/
theorem opNorm_integral_neumannInvEst_sub_inv_le
    {A A_inv : H →L[ℝ] H} {lam C_gyy : ℝ} {O_gyy : ℕ → Ω → (H →L[ℝ] H)} {k : ℕ} (hk : 1 ≤ k)
    (hA : IsLoewnerBounds A lam C_gyy) (hlam : 0 < lam) (hlamC : lam ≤ C_gyy)
    (hinv : A.comp A_inv = 1) (hmeas : ∀ i < k, AEStronglyMeasurable (O_gyy i) P)
    (hbd : ∀ i < k, ∀ᵐ ω ∂P, IsLoewnerBounds (O_gyy i ω) 0 C_gyy)
    (hunbiased : ∀ i < k, ∫ ω, O_gyy i ω ∂P = A)
    (hindep : ∀ j < k, IndepFun (fun ω ↦ neumannProd C_gyy (fun i ↦ O_gyy i ω) j) (O_gyy j) P) :
    ‖(∫ z : Fin k × Ω, neumannInvEst C_gyy k z.1 (fun i ↦ O_gyy i z.2)
        ∂((ProbabilityTheory.uniformFinMeasure k hk).prod P)) - A_inv‖ ≤
      lam⁻¹ * (1 - lam / C_gyy) ^ k := by
  rw [integral_neumannInvEst_eq_neumannPartialSum hBorel hk (hlam.trans_le hlamC) hmeas hbd
    hunbiased hindep]
  exact opNorm_neumannPartialSum_sub_inv_le hA hlam hlamC hinv k

/-- Bias bound for the randomized Neumann estimator under mutual independence `iIndepFun`. -/
theorem opNorm_integral_neumannInvEst_sub_inv_le_of_iIndepFun
    (hSC : SecondCountableTopology (H →L[ℝ] H))
    {A A_inv : H →L[ℝ] H} {lam C_gyy : ℝ} {O_gyy : ℕ → Ω → (H →L[ℝ] H)} {k : ℕ} (hk : 1 ≤ k)
    (hA : IsLoewnerBounds A lam C_gyy) (hlam : 0 < lam) (hlamC : lam ≤ C_gyy)
    (hinv : A.comp A_inv = 1) (hmeas : ∀ i : ℕ, AEStronglyMeasurable (O_gyy i) P)
    (hbd : ∀ i < k, ∀ᵐ ω ∂P, IsLoewnerBounds (O_gyy i ω) 0 C_gyy)
    (hunbiased : ∀ i < k, ∫ ω, O_gyy i ω ∂P = A) (h_indep : iIndepFun O_gyy P) :
    ‖(∫ z : Fin k × Ω, neumannInvEst C_gyy k z.1 (fun i ↦ O_gyy i z.2)
        ∂((ProbabilityTheory.uniformFinMeasure k hk).prod P)) - A_inv‖ ≤
      lam⁻¹ * (1 - lam / C_gyy) ^ k :=
  opNorm_integral_neumannInvEst_sub_inv_le hBorel hk hA hlam hlamC hinv (fun i _ ↦ hmeas i) hbd
    hunbiased fun j _ ↦ indepFun_neumannProd_of_iIndepFun hBorel hSC h_indep hmeas j

end ProbExpectation

end RandomizedNeumann

/-! ### Erratum Counterexample and Concrete Intended-Domain Witness -/

section CounterexampleAndWitness

/-- **Counterexample to one-indexed Neumann sampling (`p ∈ {1, ..., k}`)**: on
`EuclideanSpace ℝ (Fin 1)` with `A = 1`, `lam = C_gyy = 1`, and `O_gyy _ = 1`, every `k ≥ 1`
gives average one-indexed estimator `0`, at distance `1 > 0 = 1⁻¹ * (1 - 1 / 1) ^ k` from `1`. -/
theorem exists_neumann_one_indexed_counterexample (k : ℕ) (hk : 1 ≤ k) :
    let H := EuclideanSpace ℝ (Fin 1)
    let A : H →L[ℝ] H := 1
    let O_gyy : ℕ → H →L[ℝ] H := fun _ ↦ 1
    IsLoewnerBounds A 1 1 ∧ (∀ i : ℕ, IsLoewnerBounds (O_gyy i) 0 1) ∧ A.comp A = 1 ∧
      ((1 : ℝ) / k) • ∑ j ∈ Finset.range k, neumannInvEst 1 k (j + 1) O_gyy = 0 ∧
      (1 : ℝ)⁻¹ * (1 - 1 / 1) ^ k <
        ‖((1 : ℝ) / k) • ∑ j ∈ Finset.range k, neumannInvEst 1 k (j + 1) O_gyy - A‖ := by
  intro H A O_gyy
  have hA_loew : IsLoewnerBounds A 1 1 := ⟨IsSelfAdjoint.one _, fun v ↦ by
    simp only [A, one_apply_eq_self, real_inner_self_eq_norm_sq, one_mul, le_refl, and_self]⟩
  have hO_loew : ∀ i : ℕ, IsLoewnerBounds (O_gyy i) 0 1 := fun _ ↦ ⟨IsSelfAdjoint.one _, fun v ↦ by
    simp only [O_gyy, one_apply_eq_self, real_inner_self_eq_norm_sq, zero_mul, one_mul,
      sq_nonneg, le_refl, and_self]⟩
  have hterm : ∀ j : ℕ, neumannInvEst 1 k (j + 1) O_gyy = 0 := fun j ↦ by
    simp only [neumannInvEst_def, neumannProd_succ, O_gyy, inv_one, one_smul, sub_self,
      ContinuousLinearMap.comp_zero, smul_zero]
  have havg : ((1 : ℝ) / k) • ∑ j ∈ Finset.range k, neumannInvEst 1 k (j + 1) O_gyy = 0 := by
    simp [hterm]
  have hnorm_one : ‖(1 : H →L[ℝ] H)‖ = 1 := by
    refine le_antisymm ContinuousLinearMap.norm_id_le ?_
    let e₀ : H := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    have he₀ : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀]
    simpa only [one_apply_eq_self, he₀, mul_one] using
      ContinuousLinearMap.le_opNorm (1 : H →L[ℝ] H) e₀
  refine ⟨hA_loew, hO_loew, by rw [← ContinuousLinearMap.mul_def, mul_one], havg, ?_⟩
  rw [havg, zero_sub, norm_neg, hnorm_one, div_self one_ne_zero, sub_self,
    zero_pow (Nat.ne_of_gt hk), mul_zero]
  exact zero_lt_one

private def witnessDiagCLM (a b : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![a * v 0, b * v 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp <;> ring }

private lemma isLoewnerBounds_witnessDiagCLM {a b lo hi : ℝ}
    (ha_lo : lo ≤ a) (ha_hi : a ≤ hi) (hb_lo : lo ≤ b) (hb_hi : b ≤ hi) :
    IsLoewnerBounds (witnessDiagCLM a b) lo hi := by
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro u v
    simp only [ContinuousLinearMap.coe_coe, PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue,
      RCLike.inner_apply, conj_trivial, witnessDiagCLM, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · have hnorm : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hinner : ⟪v, witnessDiagCLM a b v⟫_ℝ = a * v 0 ^ 2 + b * v 1 ^ 2 := by
      simp only [PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue, RCLike.inner_apply, conj_trivial,
        witnessDiagCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [hnorm, hinner]; constructor <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

private def witnessSwapCLM (a b : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 ![a * u 1, b * u 0]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }

private lemma opNorm_witnessSwapCLM_le {a b M : ℝ} (hM : 0 ≤ M)
    (ha : a ^ 2 ≤ M ^ 2) (hb : b ^ 2 ≤ M ^ 2) : ‖witnessSwapCLM a b‖ ≤ M :=
  ContinuousLinearMap.opNorm_le_bound _ hM fun u ↦ by
    have hsq : ‖witnessSwapCLM a b u‖ ^ 2 ≤ (M * ‖u‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [witnessSwapCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
      nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    nlinarith [norm_nonneg (witnessSwapCLM a b u), mul_nonneg hM (norm_nonneg u)]

private lemma indepFun_fst_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [IsProbabilityMeasure ν] :
    IndepFun (Prod.fst : α × β → α) (Prod.snd : α × β → β) (μ.prod ν) := by
  rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]; intro s t _ _
  rw [show (Prod.fst ⁻¹' s) ∩ (Prod.snd ⁻¹' t) = s ×ˢ t by ext ⟨a, b⟩; simp,
    show Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set β) by ext ⟨a, b⟩; simp,
    show Prod.snd ⁻¹' t = (Set.univ : Set α) ×ˢ t by ext ⟨a, b⟩; simp,
    Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, measure_univ, mul_one, one_mul]

private lemma quadBilevel_witness_core
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (c : E) (Gyx Gxy₀ Gyy₀ Gyy_inv₀ : E →L[ℝ] E) {lam C_gyy L_gxy C_fy : ℝ}
    (hlam : 0 < lam) (hGyy_loew : IsLoewnerBounds Gyy₀ lam C_gyy)
    (hGyy_right : Gyy₀.comp Gyy_inv₀ = 1) (hGyy_left : Gyy_inv₀.comp Gyy₀ = 1)
    (hAdj : ∀ u v : E, ⟪u, Gxy₀ v⟫_ℝ = ⟪Gyx u, v⟫_ℝ)
    (hGyx_norm : ‖Gyx‖ ≤ L_gxy) (hGxy_norm : ‖Gxy₀‖ ≤ L_gxy) (hc_norm : ‖c‖ ≤ C_fy) :
    let f : E → E → ℝ := fun x y ↦ ‖x‖ ^ 2 / 2 + ⟪c, y⟫_ℝ
    let g : E → E → ℝ := fun x y ↦ (1 / 2 : ℝ) * ⟪y, Gyy₀ y⟫_ℝ + ⟪Gyx x, y⟫_ℝ
    let gx_f : E → E → E := fun x _ ↦ x
    let gy_f : E → E → E := fun _ _ ↦ c
    let Gxy : E → E → (E →L[ℝ] E) := fun _ _ ↦ Gxy₀
    let Gyy_inv : E → E → (E →L[ℝ] E) := fun _ _ ↦ Gyy_inv₀
    (∀ x₁ x₂ : E,
      ‖bilevelArgmin g Set.univ x₁ - bilevelArgmin g Set.univ x₂‖ ≤ (L_gxy / lam) * ‖x₁ - x₂‖) ∧
    (∀ x : E, HasFDerivAt (fun x' : E ↦ f x' (bilevelArgmin g Set.univ x'))
      (innerSL ℝ (bilevelHypergrad gx_f gy_f Gxy Gyy_inv (bilevelArgmin g Set.univ) x)) x) ∧
    TauCeti.HasLipschitzGrad (bilevelLF 1 0 0 0 C_fy L_gxy lam (L_gxy / lam))
      (fun x : E ↦ f x (bilevelArgmin g Set.univ x))
      (bilevelHypergrad gx_f gy_f Gxy Gyy_inv (bilevelArgmin g Set.univ)) := by
  intro f g gx_f gy_f Gxy Gyy_inv
  let gy : E → E → E := fun x y ↦ Gyx x + Gyy₀ y
  have hg_conv : ∀ x : E, StrongConvexOn Set.univ lam (g x) := fun x ↦ by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    have hsym : ⟪u, Gyy₀ v⟫_ℝ = ⟪v, Gyy₀ u⟫_ℝ :=
      (hGyy_loew.isSelfAdjoint.isSymmetric u v).symm.trans (real_inner_comm v (Gyy₀ u))
    have hlo := hGyy_loew.lower_le (u - v)
    have hquad : a * ⟪u, Gyy₀ u⟫_ℝ + b * ⟪v, Gyy₀ v⟫_ℝ -
        ⟪a • u + b • v, Gyy₀ (a • u + b • v)⟫_ℝ = a * b * ⟪u - v, Gyy₀ (u - v)⟫_ℝ := by
      simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, real_inner_smul_left, real_inner_smul_right, hsym]
      rw [show a = 1 - b by linarith]; ring
    have hlin : ⟪Gyx x, a • u + b • v⟫_ℝ = a * ⟪Gyx x, u⟫_ℝ + b * ⟪Gyx x, v⟫_ℝ := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    dsimp only [g, smul_eq_mul]; nlinarith [mul_nonneg ha hb]
  have hg_deriv : ∀ x y : E, HasFDerivAt (g x) (innerSL ℝ (gy x y)) y := fun x y ↦ by
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have hδ : 0 < ε / (‖Gyy₀‖ + 1) := div_pos hε (by positivity)
    filter_upwards [Metric.ball_mem_nhds y hδ] with y' hy'
    have hdist : ‖y' - y‖ < ε / (‖Gyy₀‖ + 1) := by simpa [Metric.mem_ball, dist_eq_norm] using hy'
    have hq_exp : ⟪y', Gyy₀ y'⟫_ℝ =
        ⟪y, Gyy₀ y⟫_ℝ + 2 * ⟪Gyy₀ y, y' - y⟫_ℝ + ⟪y' - y, Gyy₀ (y' - y)⟫_ℝ := by
      have hsym : ⟪y, Gyy₀ (y' - y)⟫_ℝ = ⟪Gyy₀ y, y' - y⟫_ℝ :=
        (hGyy_loew.isSelfAdjoint.isSymmetric y (y' - y)).symm
      have hcomm : ⟪y' - y, Gyy₀ y⟫_ℝ = ⟪Gyy₀ y, y' - y⟫_ℝ := real_inner_comm _ _
      have hexp : ⟪y + (y' - y), Gyy₀ (y + (y' - y))⟫_ℝ =
          ⟪y, Gyy₀ y⟫_ℝ + 2 * ⟪Gyy₀ y, y' - y⟫_ℝ + ⟪y' - y, Gyy₀ (y' - y)⟫_ℝ := by
        simp only [map_add, inner_add_left, inner_add_right, hsym, hcomm]; ring
      rwa [add_sub_cancel] at hexp
    have hrem : g x y' - g x y - innerSL ℝ (gy x y) (y' - y) =
        (1 / 2 : ℝ) * ⟪y' - y, Gyy₀ (y' - y)⟫_ℝ := by
      have hlin : ⟪Gyx x, y'⟫_ℝ - ⟪Gyx x, y⟫_ℝ = ⟪Gyx x, y' - y⟫_ℝ :=
        (inner_sub_right _ _ _).symm
      simp only [g, gy, innerSL_apply_apply, inner_add_left]; linarith
    rw [hrem, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hbd : |⟪y' - y, Gyy₀ (y' - y)⟫_ℝ| ≤ ‖Gyy₀‖ * ‖y' - y‖ ^ 2 :=
      (abs_real_inner_le_norm _ _).trans <|
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm Gyy₀ _) (norm_nonneg _)).trans_eq
          (by ring)
    have hmul : (‖Gyy₀‖ + 1) * ‖y' - y‖ < ε := (lt_div_iff₀' (by positivity)).mp hdist
    nlinarith [norm_nonneg (y' - y), norm_nonneg Gyy₀]
  have hgy_lip_x : ∀ x₁ x₂ y : E, ‖gy x₁ y - gy x₂ y‖ ≤ L_gxy * ‖x₁ - x₂‖ := fun x₁ x₂ y ↦ by
    rw [show gy x₁ y - gy x₂ y = Gyx (x₁ - x₂) by simp only [gy, map_sub]; abel]
    exact (ContinuousLinearMap.le_opNorm Gyx (x₁ - x₂)).trans
      (mul_le_mul_of_nonneg_right hGyx_norm (norm_nonneg _))
  have hargmin_lip := bilevelArgmin_lipschitz ⟨0, Set.mem_univ 0⟩ isClosed_univ hlam hg_conv
    hg_deriv hgy_lip_x
  have hF_deriv : ∀ x : E, HasFDerivAt (fun x' : E ↦ f x' (bilevelArgmin g Set.univ x'))
      (innerSL ℝ (bilevelHypergrad gx_f gy_f Gxy Gyy_inv (bilevelArgmin g Set.univ) x)) x := by
    intro x
    let p₀ : E × E := (x, bilevelArgmin g Set.univ x)
    have hf_joint : HasFDerivAt (fun p : E × E ↦ f p.1 p.2)
        ((innerSL ℝ x).coprod (innerSL ℝ c)) p₀ := by
      rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro ε hε
      filter_upwards [Metric.ball_mem_nhds p₀ hε] with p hp
      have hdist : ‖p - p₀‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hp
      have hsq : ‖p.1‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, p.1 - x⟫_ℝ + ‖p.1 - x‖ ^ 2 := by
        simpa only [add_sub_cancel] using norm_add_sq_real x (p.1 - x)
      have hlin : ⟪c, p.2⟫_ℝ - ⟪c, p₀.2⟫_ℝ = ⟪c, p.2 - p₀.2⟫_ℝ := (inner_sub_right _ _ _).symm
      have hrem : f p.1 p.2 - f p₀.1 p₀.2 - ((innerSL ℝ x).coprod (innerSL ℝ c)) (p - p₀) =
          ‖p.1 - x‖ ^ 2 / 2 := by
        simp only [f, ContinuousLinearMap.coprod_apply, innerSL_apply_apply]
        change ‖p.1‖ ^ 2 / 2 + ⟪c, p.2⟫_ℝ - (‖x‖ ^ 2 / 2 + ⟪c, p₀.2⟫_ℝ) -
          (⟪x, p.1 - x⟫_ℝ + ⟪c, p.2 - p₀.2⟫_ℝ) = _
        linarith
      rw [hrem, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hle1 : ‖p.1 - x‖ ≤ ‖p - p₀‖ := le_max_left _ _
      nlinarith [norm_nonneg (p.1 - x), norm_nonneg (p - p₀)]
    have hgy_joint : HasFDerivAt (fun p : E × E ↦ gy p.1 p.2) (Gyx.coprod Gyy₀) p₀ := by
      rw [hasFDerivAt_iff_isLittleO]
      have hzero_rem : (fun p : E × E ↦ gy p.1 p.2 - gy p₀.1 p₀.2 - (Gyx.coprod Gyy₀) (p - p₀)) =
          0 := by
        funext p; simp only [gy, ContinuousLinearMap.coprod_apply, Pi.zero_apply, map_sub]; abel
      rw [hzero_rem]; exact Asymptotics.isLittleO_zero _ _
    exact hasFDerivAt_bilevelObj_argmin (Gyy := fun _ _ ↦ Gyy₀)
      (Eventually.of_forall fun x' ↦ grad_bilevelArgmin_eq_zero hlam hg_conv hg_deriv x')
      hargmin_lip hgy_joint hGyy_loew.isSelfAdjoint hGyy_right hGyy_left hAdj hf_joint
  refine ⟨hargmin_lip, hF_deriv,
    hasLipschitzGrad_bilevelObj (Gyy := fun _ _ ↦ Gyy₀) (L_fx := 1) (L_fy := 0) (L_gxy := 0)
      (L_gyy := 0) (C_fy := C_fy) (C_gxy := L_gxy) (lam := lam) (C_gyy := C_gyy)
      (L_y := L_gxy / lam) hlam (fun _ _ ↦ hGyy_loew) (fun _ _ ↦ hGyy_right) (fun _ _ ↦ hGyy_left)
      (fun _ _ ↦ hc_norm) (fun _ _ ↦ hGxy_norm)
      (fun x₁ x₂ y₁ y₂ ↦ by simp only [gx_f, one_pow, one_mul]; linarith [sq_nonneg ‖y₁ - y₂‖])
      (fun _ _ _ _ ↦ by simp [gy_f]) (fun _ _ _ _ ↦ by simp [Gxy]) (fun _ _ _ _ ↦ by simp)
      hargmin_lip hF_deriv⟩

/-- **Concrete intended-domain bilevel witness**: on `EuclideanSpace ℝ (Fin 2) ×
EuclideanSpace ℝ (Fin 2)` with lower-level quadratic
`g x y = (1 / 2) * ⟪y, Gyy₀ y⟫_ℝ + ⟪Gyx x, y⟫_ℝ` (`Gyy₀ = diag(2, 4)`, `lam = 2`, `C_gyy = 4`,
nonzero non-symmetric coupling `Gxy ≠ 0`), upper-level objective
`f x y = ‖x‖ ^ 2 / 2 + ⟪!₂[3, 4], y⟫_ℝ`, and a non-constant unbiased stochastic Hessian oracle
`O_gyy` on `Fin 2 × Fin 2`, all hypotheses and conclusions of `bilevelArgmin_lipschitz`,
`hasFDerivAt_bilevelObj`, `hasLipschitzGrad_bilevelObj`, and
`opNorm_integral_neumannInvEst_sub_inv_le` hold jointly. -/
theorem exists_bilevelHypergrad_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let μ₂ := ProbabilityTheory.uniformFinMeasure 2 (by omega)
    let P := μ₂.prod μ₂
    ∃ (f g : E → E → ℝ) (gx_f gy_f gy : E → E → E)
      (Gxy Gyy Gyy_inv : E → E → (E →L[ℝ] E)) (O_gyy : ℕ → (Fin 2 × Fin 2) → (E →L[ℝ] E)),
      Gxy 0 0 ≠ 0 ∧ Gyy 0 0 ≠ 1 ∧ O_gyy 0 (0, 0) ≠ O_gyy 0 (1, 0) ∧
      (∀ x₁ x₂ : E,
        ‖bilevelArgmin g Set.univ x₁ - bilevelArgmin g Set.univ x₂‖ ≤ (2 / 2 : ℝ) * ‖x₁ - x₂‖) ∧
      (∀ x : E, HasFDerivAt (fun x' : E ↦ f x' (bilevelArgmin g Set.univ x'))
        (innerSL ℝ (bilevelHypergrad gx_f gy_f Gxy Gyy_inv (bilevelArgmin g Set.univ) x)) x) ∧
      TauCeti.HasLipschitzGrad (bilevelLF 1 0 0 0 5 2 2 (2 / 2))
        (fun x : E ↦ f x (bilevelArgmin g Set.univ x))
        (bilevelHypergrad gx_f gy_f Gxy Gyy_inv (bilevelArgmin g Set.univ)) ∧
      ‖(∫ z : Fin 2 × (Fin 2 × Fin 2), neumannInvEst 4 2 z.1 (fun i ↦ O_gyy i z.2)
          ∂(μ₂.prod P)) - Gyy_inv 0 0‖ ≤ (2 : ℝ)⁻¹ * (1 - 2 / 4) ^ 2 := by
  intro E μ₂ P
  let c : E := WithLp.toLp 2 ![(3 : ℝ), 4]
  let Gyx : E →L[ℝ] E := witnessSwapCLM 1 2
  let Gxy₀ : E →L[ℝ] E := witnessSwapCLM 2 1
  let Gyy₀ : E →L[ℝ] E := witnessDiagCLM 2 4
  let Gyy_inv₀ : E →L[ℝ] E := witnessDiagCLM (1 / 2) (1 / 4)
  let A_lo : E →L[ℝ] E := witnessDiagCLM 1 4
  let A_hi : E →L[ℝ] E := witnessDiagCLM 3 4
  let O_gyy : ℕ → (Fin 2 × Fin 2) → (E →L[ℝ] E) := fun i ω ↦
    match i with
    | 0 => if ω.1 = 0 then A_lo else A_hi
    | 1 => if ω.2 = 0 then A_lo else A_hi
    | _ + 2 => Gyy₀
  have hGyy_loew : IsLoewnerBounds Gyy₀ 2 4 :=
    isLoewnerBounds_witnessDiagCLM le_rfl (by norm_num) (by norm_num) le_rfl
  have hGyy_right : Gyy₀.comp Gyy_inv₀ = 1 := by
    ext v i; fin_cases i <;> simp [Gyy₀, Gyy_inv₀, witnessDiagCLM]
  have hGyy_left : Gyy_inv₀.comp Gyy₀ = 1 := by
    ext v i; fin_cases i <;> simp [Gyy₀, Gyy_inv₀, witnessDiagCLM]
  have hGxy_ne : Gxy₀ ≠ 0 := fun h ↦ by
    simpa [Gxy₀, witnessSwapCLM] using congrArg (fun T : E →L[ℝ] E ↦ T (WithLp.toLp 2 ![1, 0]) 1) h
  have hGyy_ne : Gyy₀ ≠ 1 := fun h ↦ by
    simpa [Gyy₀, witnessDiagCLM] using congrArg (fun T : E →L[ℝ] E ↦ T (WithLp.toLp 2 ![1, 0]) 0) h
  have hO_ne : O_gyy 0 (0, 0) ≠ O_gyy 0 (1, 0) := fun h ↦ by
    simpa [O_gyy, A_lo, A_hi, witnessDiagCLM] using
      congrArg (fun T : E →L[ℝ] E ↦ T (WithLp.toLp 2 ![1, 0]) 0) h
  have hc_norm : ‖c‖ ≤ 5 := by
    have hsq : ‖c‖ ^ 2 = 25 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [c]; norm_num
    nlinarith [norm_nonneg c]
  have hAdj : ∀ u v : E, ⟪u, Gxy₀ v⟫_ℝ = ⟪Gyx u, v⟫_ℝ := fun u v ↦ by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.isValue, RCLike.inner_apply, conj_trivial, Gxy₀, Gyx, witnessSwapCLM,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  obtain ⟨hargmin_lip, hF_deriv, hF_smooth⟩ := quadBilevel_witness_core (L_gxy := 2) c Gyx Gxy₀
    Gyy₀ Gyy_inv₀ (by norm_num) hGyy_loew hGyy_right hGyy_left hAdj
    (opNorm_witnessSwapCLM_le (by norm_num) (by norm_num) (by norm_num))
    (opNorm_witnessSwapCLM_le (by norm_num) (by norm_num) (by norm_num)) hc_norm
  let _ : MeasurableSpace (E →L[ℝ] E) := borel (E →L[ℝ] E)
  have hBorelE : BorelSpace (E →L[ℝ] E) := ⟨rfl⟩
  have hO_bd : ∀ i < 2, ∀ᵐ ω ∂P, IsLoewnerBounds (O_gyy i ω) 0 4 := fun i hi ↦
    Eventually.of_forall fun ω ↦ by
      interval_cases i <;> (dsimp only [O_gyy]; split_ifs <;>
        exact isLoewnerBounds_witnessDiagCLM (by norm_num) (by norm_num) (by norm_num) le_rfl)
  have h1d : ∫ a : Fin 2, (if a = 0 then A_lo else A_hi) ∂μ₂ = Gyy₀ := by
    rw [integral_fintype .of_finite, Fin.sum_univ_two]
    simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, μ₂,
      ProbabilityTheory.uniformFinMeasure_real_singleton, Nat.cast_ofNat]
    ext v i; fin_cases i
    · change (2 : ℝ)⁻¹ * (1 * v 0) + (2 : ℝ)⁻¹ * (3 * v 0) = 2 * v 0; ring
    · change (2 : ℝ)⁻¹ * (4 * v 1) + (2 : ℝ)⁻¹ * (4 * v 1) = 4 * v 1; ring
  have hO_unbiased : ∀ i < 2, ∫ ω, O_gyy i ω ∂P = Gyy₀ := fun i hi ↦ by
    interval_cases i <;> rw [MeasureTheory.integral_prod _ .of_finite]
    · change ∫ a, (∫ _, (if a = 0 then A_lo else A_hi) ∂μ₂) ∂μ₂ = Gyy₀
      simpa only [integral_const, probReal_univ, one_smul] using h1d
    · change ∫ _, (∫ b, (if b = 0 then A_lo else A_hi) ∂μ₂) ∂μ₂ = Gyy₀
      rw [h1d, integral_const, probReal_univ, one_smul]
  have hO_indep : ∀ j < 2,
      IndepFun (fun ω ↦ neumannProd 4 (fun i ↦ O_gyy i ω) j) (O_gyy j) P := fun j hj ↦ by
    interval_cases j
    · simp only [neumannProd_zero]; exact ProbabilityTheory.indepFun_const_left (1 : E →L[ℝ] E) _
    · rw [show (fun ω : Fin 2 × Fin 2 ↦ neumannProd 4 (fun i ↦ O_gyy i ω) 1) =
          (fun a : Fin 2 ↦ (1 : E →L[ℝ] E) - (4 : ℝ)⁻¹ • (if a = 0 then A_lo else A_hi)) ∘
            Prod.fst by ext ω; simp [neumannProd_succ, neumannProd_zero, O_gyy],
        show O_gyy 1 = (fun b : Fin 2 ↦ if b = 0 then A_lo else A_hi) ∘ Prod.snd from rfl]
      exact (indepFun_fst_snd_prod μ₂ μ₂).comp Measurable.of_discrete Measurable.of_discrete
  exact ⟨fun x y ↦ ‖x‖ ^ 2 / 2 + ⟪c, y⟫_ℝ,
    fun x y ↦ (1 / 2 : ℝ) * ⟪y, Gyy₀ y⟫_ℝ + ⟪Gyx x, y⟫_ℝ, fun x _ ↦ x, fun _ _ ↦ c,
    fun x y ↦ Gyx x + Gyy₀ y, fun _ _ ↦ Gxy₀, fun _ _ ↦ Gyy₀, fun _ _ ↦ Gyy_inv₀, O_gyy,
    hGxy_ne, hGyy_ne, hO_ne, hargmin_lip, hF_deriv, hF_smooth,
    opNorm_integral_neumannInvEst_sub_inv_le hBorelE (by omega : 1 ≤ 2) hGyy_loew (by norm_num)
      (by norm_num) hGyy_right (fun _ _ ↦ Measurable.of_discrete.aestronglyMeasurable)
      hO_bd hO_unbiased hO_indep⟩

end CounterexampleAndWitness

end Papers.arxiv_2104_14840

end
