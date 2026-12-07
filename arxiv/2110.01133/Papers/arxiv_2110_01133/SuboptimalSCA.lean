module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Na Tang, Hongying Tang, Tho Le-Ngoc,
   Baoqing Li, and Xiaobing Yuan, "Lifetime Maximization for UAV-Enabled Cognitive-NOMA IoT
   Networks: Joint Location, Power, and Decoding Order Optimization", arXiv:2110.01133 (v2),
   https://arxiv.org/abs/2110.01133. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_01133.Defs
public import Papers.arxiv_2110_01133.OptimalPowerAndDuality
public import Papers.arxiv_2110_01133.DecodingOrderEquiv
public import PaperLib.Optimization.NonsmoothOptimization.DifferenceOfConvex

import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Closed-Form Power, Smooth Penalty Reformulation, and SCA Optimization

Formalization of Sections IV-B and IV-C of `arXiv:2110.01133v2`
(`IEEEtran.tex`):

1. **Closed-form power**: `closedFormPowerBinary`, `closedFormPowerBinary_eq_closedFormPower`,
   `isFeasibleP3_optPower_minimal`, and `isFeasibleP3_iff_reduced`.
2. **Smooth penalty reformulation**: `theta`, `gSmooth`, `phiPenalty`, `varphiPenalty`,
   `phiPenalty_nonneg`, `varphiPenalty_nonneg`, `smoothSIC_iff_sicOrder`, `convexOn_theta`, and
   `convexOn_abs_theta`.
3. **Subproblem 2 & exact penalty equivalence**: `IsFeasibleSubprob2`, `IsFeasiblePenalty`,
   `isFeasiblePenalty_to_isFeasibleSubprob2`, and `penalty_exact_equiv` (for all `ρ₁, ρ₂ > 0`).
4. **SCA surrogates, DC structure, & upper-bound descent**: `phiUpperLiteral`
   (`sca_phi_literal_counterexample`), `phiUpperRepaired` (`sca_phi_repaired_le`,
   `sca_phi_repaired_self`, `convexOn_phiUpperRepaired`), `dSlack` and `varphiUpper`
   (`sca_dc_ineq`, `sca_varphi_le`, `sca_varphi_self`, `convexOn_varphiUpper`, `isDC_gSmooth`),
   and `sca_problem37_upper_bound_and_descent` (`sca_problem37_literal_lower_bound_counterexample`).
5. **Initial-point feasibility condition**: `remark3_repaired_necessary`,
   `remark3_literal_counterexample`, and `remark3_index_counterexample`.

## Main declarations

* `Papers.arxiv_2110_01133.closedFormPowerBinary`,
  `closedFormPowerBinary_eq_closedFormPower`, `closedFormPowerBinary_qos_eq`,
  `isFeasibleP3_optPower_minimal`, `isFeasibleP3_iff_reduced`.
* `Papers.arxiv_2110_01133.theta`, `gSmooth`, `phiPenalty`, `varphiPenalty`,
  `smoothSIC_iff_sicOrder`, `convexOn_theta`, `convexOn_abs_theta`.
* `Papers.arxiv_2110_01133.IsFeasibleSubprob2`, `IsFeasiblePenalty`,
  `isFeasibleSubprob2_to_penalty_zero`, `isFeasiblePenalty_to_isFeasibleSubprob2`,
  `penalty_exact_equiv`, `penalty_exact_isLeast_iff`.
* `Papers.arxiv_2110_01133.phiUpperLiteral`, `sca_phi_literal_counterexample`,
  `sca_phi_literal_feasible_counterexample`, `phiUpperRepaired`, `sca_phi_repaired_le`,
  `dSlack`, `varphiUpper`, `sca_dc_ineq`, `sca_varphi_le`, `convexOn_varphiUpper`,
  `isDC_gSmooth`, `isDC_varphiPenalty`, `convex_problem37`,
  `sca_problem37_upper_bound_and_descent`, `sca_problem37_literal_lower_bound_counterexample`,
  `exists_intended_feasible_subprob2_fin2`.
* `Papers.arxiv_2110_01133.remark3_repaired_necessary`, `remark3_literal_counterexample`,
  `remark3_index_counterexample`.

## Source correspondence

Read against `IEEEtran.tex` (`arXiv:2110.01133v2`):

* Problem (27)/(27b)/Eq. (29): `closedFormPowerBinary`, `isFeasibleP3_optPower_minimal`.
* Smooth complementarity (Eq. (30), `IEEEtran.tex:757–776`) and reduced
  Problem (31): `theta`, `gSmooth`, `phiPenalty`, `varphiPenalty`,
  `smoothSIC_iff_sicOrder`, `isFeasibleP3_iff_reduced`.
* Subproblem 2 (Problem (33)) & penalized Problem (34): `IsFeasibleSubprob2`,
  `IsFeasiblePenalty`, `penalty_exact_equiv`,
  `penalty_exact_isLeast_iff`.
* SCA surrogates (Eq. (35) at `IEEEtran.tex:816`, Eq. (36) at `IEEEtran.tex:820–823`,
  Problem (37) at `IEEEtran.tex:834–839`): `phiUpperLiteral`, `phiUpperRepaired`, `dSlack`,
  `varphiUpper`, `convex_problem37`, `sca_problem37_upper_bound_and_descent`,
  `sca_problem37_literal_lower_bound_counterexample`.
* Remark 3 (`IEEEtran.tex:873–883`): `remark3_repaired_necessary`,
  `remark3_literal_counterexample`, `remark3_index_counterexample`.

## Formalization Notes

* Eq. (35) (`IEEEtran.tex:815–817`) writes `α_{k,j}^2` instead of
  `α_{k,j}` in the first term of `φ̄`, which fails to majorize `ϕ` at interior points such as
  `α = ᾱ = 1/2` (`sca_phi_literal_counterexample`); the linear-term repair `phiUpperRepaired`
  restores global majorization (`sca_phi_repaired_le`).
* Lines `842–844` claim the feasible set of Problem (37) is a subset
  of Problem (34) and yields a lower bound; in fact both share the
  same feasible set `IsFeasiblePenalty` while Problem (37) majorizes Problem (34), yielding an
  upper bound and monotone descent (`sca_problem37_upper_bound_and_descent`,
  `sca_problem37_literal_lower_bound_counterexample`).
* Remark 3 (`IEEEtran.tex:873–883`) inverts `σ² / ρ₀` as `ρ₀ / σ²` and shifts indices to
  `w_{f⁰(k)}, P̃_{f⁰(k)}` instead of `w_k, P̃_k` (`remark3_repaired_necessary`,
  `remark3_literal_counterexample`, `remark3_index_counterexample`).
-/

public section
noncomputable section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2110_01133

/-! ### 1. Closed-Form Power for Problem (27) -/

/-- Closed-form transmit power `p*_k = c_{orderIndex α k} (‖q - w_k‖² + H²)` induced by binary
decoding-order matrix `α`. -/
def closedFormPowerBinary {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (H ρ₀ sigmaSq r_star : ℝ) (q : EuclideanSpace ℝ (Fin 2))
    (α : Fin K → Fin K → ℝ) (k : Fin K) : ℝ :=
  powerCoeff K r_star sigmaSq ρ₀ (orderIndex α k) * distSq q (w k) H

/-- Defining formula for `closedFormPowerBinary`. -/
theorem closedFormPowerBinary_def {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (H ρ₀ sigmaSq r_star : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (α : Fin K → Fin K → ℝ) :
    closedFormPowerBinary w H ρ₀ sigmaSq r_star q α =
      fun k ↦ powerCoeff K r_star sigmaSq ρ₀ (orderIndex α k) * distSq q (w k) H := by rfl

/-- Evaluation lemma for `closedFormPowerBinary`. -/
@[simp, grind =]
theorem closedFormPowerBinary_apply {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (H ρ₀ sigmaSq r_star : ℝ) (q : EuclideanSpace ℝ (Fin 2))
    (α : Fin K → Fin K → ℝ) (k : Fin K) :
    closedFormPowerBinary w H ρ₀ sigmaSq r_star q α k =
      powerCoeff K r_star sigmaSq ρ₀ (orderIndex α k) * distSq q (w k) H := by rfl

private lemma powerCoeff_nonneg' {K : ℕ} {r_star sigmaSq ρ₀ : ℝ}
    (hr : 0 ≤ r_star) (hσ : 0 ≤ sigmaSq) (hρ : 0 < ρ₀) (m : Fin K) :
    0 ≤ powerCoeff K r_star sigmaSq ρ₀ m := by
  rw [powerCoeff_apply]
  exact mul_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr
    (Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hr)) hσ) hρ.le)
    (Real.rpow_nonneg (by norm_num) _)

/-- `closedFormPowerBinary` is non-negative when `0 < ρ₀`, `0 ≤ sigmaSq`, and `0 ≤ r_star`. -/
theorem closedFormPowerBinary_nonneg {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)}
    {H ρ₀ sigmaSq r_star : ℝ} (hρ : 0 < ρ₀) (hσ : 0 ≤ sigmaSq) (hr : 0 ≤ r_star)
    (q : EuclideanSpace ℝ (Fin 2)) (α : Fin K → Fin K → ℝ) (k : Fin K) :
    0 ≤ closedFormPowerBinary w H ρ₀ sigmaSq r_star q α k := by
  rw [closedFormPowerBinary_apply, distSq_apply]
  exact mul_nonneg (powerCoeff_nonneg' hr hσ hρ _) (by positivity)

/-- `closedFormPowerBinary` is strictly positive under positive parameters. -/
theorem closedFormPowerBinary_pos {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)}
    {H ρ₀ sigmaSq r_star : ℝ} (hH : 0 < H) (hρ : 0 < ρ₀) (hσ : 0 < sigmaSq) (hr : 0 < r_star)
    (q : EuclideanSpace ℝ (Fin 2)) (α : Fin K → Fin K → ℝ) (k : Fin K) :
    0 < closedFormPowerBinary w H ρ₀ sigmaSq r_star q α k := by
  rw [closedFormPowerBinary_apply]
  exact mul_pos (powerCoeff_pos hr hσ hρ _) (distSq_pos hH)

/-- Under `IsBinaryOrder`, `closedFormPowerBinary` coincides with `closedFormPower` evaluated at
the inverse rank permutation `(orderIndexPerm α hα).symm`. -/
theorem closedFormPowerBinary_eq_closedFormPower {K : ℕ}
    {w : Fin K → EuclideanSpace ℝ (Fin 2)} {H ρ₀ sigmaSq r_star : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} {α : Fin K → Fin K → ℝ}
    (hα : IsBinaryOrder w H q α) :
    closedFormPowerBinary w H ρ₀ sigmaSq r_star q α =
      closedFormPower w H ρ₀ sigmaSq r_star q (orderIndexPerm α hα).symm := by
  ext k
  rw [closedFormPowerBinary_apply, closedFormPower_apply, Equiv.symm_symm, orderIndexPerm_apply]

/-- Linearized QoS equality for `closedFormPowerBinary` under `0 < H`, `0 < ρ₀`, and
`IsBinaryOrder`. -/
theorem closedFormPowerBinary_qos_eq {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)}
    {H ρ₀ sigmaSq r_star : ℝ} (hH : 0 < H) (hρ : 0 < ρ₀)
    {q : EuclideanSpace ℝ (Fin 2)} {α : Fin K → Fin K → ℝ}
    (hα : IsBinaryOrder w H q α) (k : Fin K) :
    closedFormPowerBinary w H ρ₀ sigmaSq r_star q α k * channelGain ρ₀ H q (w k) =
      ((2 : ℝ) ^ r_star - 1) *
        ((∑ j : Fin K, if orderIndex α k < orderIndex α j then
          closedFormPowerBinary w H ρ₀ sigmaSq r_star q α j * channelGain ρ₀ H q (w j) else 0) +
          sigmaSq) := by
  let π := (orderIndexPerm α hα).symm
  have h1 := lemma1_closedFormPower_eq (w := w) (sigmaSq := sigmaSq) (r_star := r_star)
    hH hρ q π (orderIndex α k)
  rw [orderIndexPerm_symm_orderIndex α hα k] at h1
  rw [closedFormPowerBinary_eq_closedFormPower hα, h1]
  congr 2; rw [interferencePower_apply]
  exact Fintype.sum_equiv π _ _ fun m ↦ by
    simp [closedFormPower_apply, π, orderIndex_orderIndexPerm_symm α hα m]

/-- Optimality and componentwise minimality of `closedFormPowerBinary`: under `0 < H`, `0 < ρ₀`,
`0 < sigmaSq`, `0 ≤ r_star`, and `hα : IsBinaryOrder w H q α`, `closedFormPowerBinary`
achieves exact QoS equality in both linearized form and `sinrBinary`, and bounds every
QoS-feasible `p ≥ 0` from below componentwise. -/
theorem isFeasibleP3_optPower_minimal {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)}
    {H ρ₀ sigmaSq r_star : ℝ} (hH : 0 < H) (hρ : 0 < ρ₀) (hσ : 0 < sigmaSq) (hr : 0 ≤ r_star)
    {q : EuclideanSpace ℝ (Fin 2)} {α : Fin K → Fin K → ℝ}
    (hα : IsBinaryOrder w H q α) :
    (∀ k : Fin K,
      closedFormPowerBinary w H ρ₀ sigmaSq r_star q α k * channelGain ρ₀ H q (w k) =
        ((2 : ℝ) ^ r_star - 1) *
          ((∑ j : Fin K, if orderIndex α k < orderIndex α j then
            closedFormPowerBinary w H ρ₀ sigmaSq r_star q α j * channelGain ρ₀ H q (w j)
            else 0) + sigmaSq)) ∧
    (∀ k : Fin K,
      Real.logb 2 (1 + sinrBinary w H ρ₀ sigmaSq q
        (closedFormPowerBinary w H ρ₀ sigmaSq r_star q α) α k) = r_star) ∧
    (∀ p : Fin K → ℝ, (∀ k : Fin K, 0 ≤ p k) →
      (∀ k : Fin K, r_star ≤ Real.logb 2 (1 + sinrBinary w H ρ₀ sigmaSq q p α k)) →
      ∀ k : Fin K, closedFormPowerBinary w H ρ₀ sigmaSq r_star q α k ≤ p k) := by
  let pStar := closedFormPowerBinary w H ρ₀ sigmaSq r_star q α
  have hqos_eq := closedFormPowerBinary_qos_eq (sigmaSq := sigmaSq) (r_star := r_star) hH hρ hα
  refine ⟨hqos_eq, fun k ↦ ?_, fun p hp0 hqos k ↦ ?_⟩
  · have hsum : 0 ≤ ∑ j : Fin K, if j ≠ k then
        α k j * pStar j * channelGain ρ₀ H q (w j) else 0 := by
      rw [interferenceBinary_eq_orderIndex_sum hα k]
      exact Finset.sum_nonneg fun j _ ↦ by
        split_ifs
        · exact mul_nonneg (closedFormPowerBinary_nonneg hρ hσ.le hr q α j)
            (channelGain_pos hρ hH).le
        · exact le_rfl
    have hbin : pStar k * channelGain ρ₀ H q (w k) = ((2 : ℝ) ^ r_star - 1) *
        ((∑ j : Fin K, if j ≠ k then α k j * pStar j * channelGain ρ₀ H q (w j) else 0) +
          sigmaSq) := by rw [interferenceBinary_eq_orderIndex_sum hα k]; exact hqos_eq k
    rw [sinrBinary_apply, hbin, mul_div_cancel_right₀ _ (by linarith : 0 < _ + sigmaSq).ne',
      add_sub_cancel]
    exact Real.logb_rpow (by norm_num) (by norm_num)
  · let π := (orderIndexPerm α hα).symm
    have hlin_p : ∀ m : Fin K, ((2 : ℝ) ^ r_star - 1) *
        (interferencePower w H ρ₀ q p π m + sigmaSq) ≤
          p (π m) * channelGain ρ₀ H q (w (π m)) := fun m ↦ by
      have hm := hqos (π m)
      rw [← sinr_orderIndexPerm_symm_eq_sinrBinary hα m, sinr_apply] at hm
      exact (qos_iff_linear (mul_nonneg (hp0 _) (channelGain_pos hρ hH).le)
        (by linarith [interferencePower_nonneg (w := w) (q := q) (π := π) hH hρ hp0 m])).mp hm
    have hle := closedFormPower_le_of_qos hH hρ hr hlin_p k
    rwa [← closedFormPowerBinary_eq_closedFormPower hα] at hle

/-- Exact equivalence between `∃ p, IsFeasibleP3 ... ζ q p α` and the reduced constraints with
the closed-form power allocation substituted. -/
theorem isFeasibleP3_iff_reduced {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)}
    {H ρ₀ sigmaSq : ℝ} {E P_tilde : Fin K → ℝ} {P_c r_star : ℝ}
    (hH : 0 < H) (hρ : 0 < ρ₀) (hσ : 0 < sigmaSq) (hr : 0 ≤ r_star)
    (ζ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (α : Fin K → Fin K → ℝ) :
    (∃ p : Fin K → ℝ, IsFeasibleP3 w H ρ₀ sigmaSq E P_tilde P_c r_star ζ q p α) ↔
      (∀ k : Fin K,
        powerCoeff K r_star sigmaSq ρ₀ (orderIndex α k) * distSq q (w k) H + P_c ≤ ζ * E k) ∧
      (∀ k : Fin K,
        powerCoeff K r_star sigmaSq ρ₀ (orderIndex α k) * distSq q (w k) H ≤ P_tilde k) ∧
      IsBinaryOrder w H q α := by
  constructor
  · rintro ⟨p, hp⟩
    rcases (isFeasibleP3_def w H ρ₀ sigmaSq E P_tilde P_c r_star ζ q p α).mp hp with
      ⟨h1, h2, h3, hα⟩
    have hmin := (isFeasibleP3_optPower_minimal hH hρ hσ hr hα).2.2 p (fun k ↦ (h2 k).1) h3
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, hα⟩
    · have hk := hmin k; rw [closedFormPowerBinary_apply] at hk; linarith [h1 k]
    · have hk := hmin k; rw [closedFormPowerBinary_apply] at hk; exact hk.trans (h2 k).2
  · rintro ⟨h1, h2, hα⟩
    refine ⟨closedFormPowerBinary w H ρ₀ sigmaSq r_star q α, ?_⟩
    rw [isFeasibleP3_def]
    exact ⟨fun k ↦ by rw [closedFormPowerBinary_apply]; exact h1 k,
      fun k ↦ ⟨closedFormPowerBinary_nonneg hρ hσ.le hr q α k,
        by rw [closedFormPowerBinary_apply]; exact h2 k⟩,
      fun k ↦ ((isFeasibleP3_optPower_minimal hH hρ hσ hr hα).2.1 k).ge, hα⟩

/-! ### 2. Smooth Penalty Reformulation of Binary SIC Order Constraints -/

/-- Linearized pairwise squared-distance gap
`θ_{k,j}(q) = 2 ⟪w_j - w_k, q⟫ + ‖w_k‖² - ‖w_j‖² = d_k² - d_j²`. -/
def theta {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (q : EuclideanSpace ℝ (Fin 2)) (k j : Fin K) : ℝ :=
  2 * ⟪w j - w k, q⟫_ℝ + ‖w k‖ ^ 2 - ‖w j‖ ^ 2

/-- Defining formula for `theta`. -/
theorem theta_def {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (q : EuclideanSpace ℝ (Fin 2)) (k j : Fin K) :
    theta w q k j = 2 * ⟪w j - w k, q⟫_ℝ + ‖w k‖ ^ 2 - ‖w j‖ ^ 2 := by rfl

/-- Evaluation lemma for `theta`. -/
@[simp, grind =]
theorem theta_apply {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (q : EuclideanSpace ℝ (Fin 2)) (k j : Fin K) :
    theta w q k j = 2 * ⟪w j - w k, q⟫_ℝ + ‖w k‖ ^ 2 - ‖w j‖ ^ 2 := by rfl

/-- `theta w q k j` equals the squared 3D distance difference
`distSq q (w k) H - distSq q (w j) H` for any altitude `H`. -/
theorem theta_eq_distSq_sub {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (q : EuclideanSpace ℝ (Fin 2)) (H : ℝ) (k j : Fin K) :
    theta w q k j = distSq q (w k) H - distSq q (w j) H := by
  rw [theta_apply, distSq_apply, distSq_apply]
  linarith [norm_sub_sq_sub_norm_sub_sq q (w k) (w j)]

private lemma distSq_nonneg_all (q w_k : EuclideanSpace ℝ (Fin 2)) (H : ℝ) :
    0 ≤ distSq q w_k H := by rw [distSq_apply]; positivity

private lemma theta_lt_zero_iff_dist3D_lt {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (q : EuclideanSpace ℝ (Fin 2)) (H : ℝ) (k j : Fin K) :
    theta w q k j < 0 ↔ dist3D q (w k) H < dist3D q (w j) H := by
  rw [theta_eq_distSq_sub w q H k j, sub_neg, dist3D_apply, dist3D_apply,
    Real.sqrt_lt_sqrt_iff (distSq_nonneg_all q (w k) H)]

private lemma zero_lt_theta_iff_dist3D_lt {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (q : EuclideanSpace ℝ (Fin 2)) (H : ℝ) (k j : Fin K) :
    0 < theta w q k j ↔ dist3D q (w j) H < dist3D q (w k) H := by
  rw [theta_eq_distSq_sub w q H k j, sub_pos, dist3D_apply, dist3D_apply,
    Real.sqrt_lt_sqrt_iff (distSq_nonneg_all q (w j) H)]

/-- Smooth complementarity term `g_{k,j}(a, q) = θ_{k,j}(q) * (2 a - 1) + |θ_{k,j}(q)|`. -/
def gSmooth {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (q : EuclideanSpace ℝ (Fin 2)) (a : ℝ) (k j : Fin K) : ℝ :=
  theta w q k j * (2 * a - 1) + |theta w q k j|

/-- Defining formula for `gSmooth`. -/
theorem gSmooth_def {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (q : EuclideanSpace ℝ (Fin 2)) (a : ℝ) (k j : Fin K) :
    gSmooth w q a k j = theta w q k j * (2 * a - 1) + |theta w q k j| := by rfl

/-- Evaluation lemma for `gSmooth`. -/
@[simp, grind =]
theorem gSmooth_apply {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (q : EuclideanSpace ℝ (Fin 2)) (a : ℝ) (k j : Fin K) :
    gSmooth w q a k j = theta w q k j * (2 * a - 1) + |theta w q k j| := by rfl

/-- `gSmooth` is non-negative whenever `0 ≤ a ≤ 1`. -/
theorem gSmooth_nonneg {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)}
    {q : EuclideanSpace ℝ (Fin 2)} {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (k j : Fin K) :
    0 ≤ gSmooth w q a k j := by
  rw [gSmooth_apply]
  rcases le_total 0 (theta w q k j) with hθ | hθ <;>
    [rw [abs_of_nonneg hθ]; rw [abs_of_nonpos hθ]] <;> nlinarith

/-- Binary-integrality penalty `ϕ(α) = ∑_{k,j} (α_{k,j} - α_{k,j}²)`. -/
def phiPenalty {K : ℕ} (α : Fin K → Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ j : Fin K, (α k j - α k j ^ 2)

/-- Defining formula for `phiPenalty`. -/
theorem phiPenalty_def {K : ℕ} (α : Fin K → Fin K → ℝ) :
    phiPenalty α = ∑ k : Fin K, ∑ j : Fin K, (α k j - α k j ^ 2) := by rfl

/-- Evaluation lemma for `phiPenalty`. -/
@[simp, grind =]
theorem phiPenalty_apply {K : ℕ} (α : Fin K → Fin K → ℝ) :
    phiPenalty α = ∑ k : Fin K, ∑ j : Fin K, (α k j - α k j ^ 2) := by rfl

/-- Distance-ordering complementarity penalty `φ(q, α) = ∑_{k,j} g_{k,j}(α_{k,j}, q)`. -/
def varphiPenalty {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (q : EuclideanSpace ℝ (Fin 2)) (α : Fin K → Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ j : Fin K, gSmooth w q (α k j) k j

/-- Defining formula for `varphiPenalty`. -/
theorem varphiPenalty_def {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (q : EuclideanSpace ℝ (Fin 2)) (α : Fin K → Fin K → ℝ) :
    varphiPenalty w q α = ∑ k : Fin K, ∑ j : Fin K, gSmooth w q (α k j) k j := by rfl

/-- Evaluation lemma for `varphiPenalty`. -/
@[simp, grind =]
theorem varphiPenalty_apply {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (q : EuclideanSpace ℝ (Fin 2)) (α : Fin K → Fin K → ℝ) :
    varphiPenalty w q α = ∑ k : Fin K, ∑ j : Fin K, gSmooth w q (α k j) k j := by rfl

/-- `phiPenalty` is non-negative on the unit cube `0 ≤ α ≤ 1`. -/
theorem phiPenalty_nonneg {K : ℕ} {α : Fin K → Fin K → ℝ}
    (hα : ∀ k j : Fin K, 0 ≤ α k j ∧ α k j ≤ 1) : 0 ≤ phiPenalty α := by
  rw [phiPenalty_apply]
  exact Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ by nlinarith [hα k j]

/-- `varphiPenalty` is non-negative on the unit cube `0 ≤ α ≤ 1`. -/
theorem varphiPenalty_nonneg {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (q : EuclideanSpace ℝ (Fin 2)) {α : Fin K → Fin K → ℝ}
    (hα : ∀ k j : Fin K, 0 ≤ α k j ∧ α k j ≤ 1) : 0 ≤ varphiPenalty w q α := by
  rw [varphiPenalty_apply]
  exact Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦
    gSmooth_nonneg (hα k j).1 (hα k j).2 k j

private lemma sum2_eq_zero {K : ℕ} {f : Fin K → Fin K → ℝ}
    (hf : ∀ k j, 0 ≤ f k j) (hsum : ∑ k : Fin K, ∑ j : Fin K, f k j ≤ 0) (k j : Fin K) :
    f k j = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hf k y).mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ hf x y).mp
      (le_antisymm hsum (Finset.sum_nonneg fun x _ ↦
        Finset.sum_nonneg fun y _ ↦ hf x y)) k (Finset.mem_univ k)) j (Finset.mem_univ j)

/-- Equivalence between the smooth unit-cube penalty condition and the piecewise binary
distance-order condition, assuming zero diagonal `α k k = 0`. -/
theorem smoothSIC_iff_sicOrder {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)} {H : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} {α : Fin K → Fin K → ℝ}
    (hdiag : ∀ k : Fin K, α k k = 0) :
    ((∀ k j : Fin K, 0 ≤ α k j ∧ α k j ≤ 1) ∧
      phiPenalty α ≤ 0 ∧ varphiPenalty w q α ≤ 0) ↔
    ∀ k j : Fin K, k ≠ j →
      (dist3D q (w j) H < dist3D q (w k) H → α k j = 0) ∧
      (dist3D q (w k) H < dist3D q (w j) H → α k j = 1) ∧
      (dist3D q (w k) H = dist3D q (w j) H → α k j = 0 ∨ α k j = 1) := by
  constructor
  · rintro ⟨h01, hphi, hvar⟩ k j hkj
    have hphi0 := sum2_eq_zero (f := fun a b ↦ α a b - α a b ^ 2)
      (fun a b ↦ by nlinarith [h01 a b]) (by rw [phiPenalty_apply] at hphi; exact hphi) k j
    have hvar0 := sum2_eq_zero (f := fun a b ↦ gSmooth w q (α a b) a b)
      (fun a b ↦ gSmooth_nonneg (h01 a b).1 (h01 a b).2 a b)
      (by rw [varphiPenalty_apply] at hvar; exact hvar) k j
    have hbin_kj : α k j = 0 ∨ α k j = 1 :=
      (mul_eq_zero.mp (by linarith [hphi0] : α k j * (α k j - 1) = 0)).elim
        Or.inl (fun h ↦ Or.inr (sub_eq_zero.mp h))
    refine ⟨fun hgt ↦ ?_, fun hlt ↦ ?_, fun _ ↦ hbin_kj⟩
    · have hθ := (zero_lt_theta_iff_dist3D_lt w q H k j).mpr hgt
      rw [gSmooth_apply, abs_of_pos hθ] at hvar0
      exact (mul_eq_zero.mp (by linarith : 2 * theta w q k j * α k j = 0)).resolve_left
        (by linarith)
    · have hθ := (theta_lt_zero_iff_dist3D_lt w q H k j).mpr hlt
      rw [gSmooth_apply, abs_of_neg hθ] at hvar0
      exact sub_eq_zero.mp ((mul_eq_zero.mp
        (by linarith : 2 * theta w q k j * (α k j - 1) = 0)).resolve_left (by linarith))
  · intro hsic
    have hbin : ∀ k j : Fin K, α k j = 0 ∨ α k j = 1 := fun k j ↦ by
      by_cases hkj : k = j
      · subst hkj; exact Or.inl (hdiag k)
      · rcases lt_trichotomy (dist3D q (w k) H) (dist3D q (w j) H) with hlt | heq | hgt
        · exact Or.inr ((hsic k j hkj).2.1 hlt)
        · exact (hsic k j hkj).2.2 heq
        · exact Or.inl ((hsic k j hkj).1 hgt)
    refine ⟨fun k j ↦ by rcases hbin k j with h | h <;> rw [h] <;> norm_num, ?_, ?_⟩
    · rw [phiPenalty_apply]
      exact (Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        rcases hbin k j with h | h <;> simp [h]).le
    · rw [varphiPenalty_apply]
      refine (Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_).le
      rw [gSmooth_apply]
      by_cases hkj : k = j
      · subst hkj; simp [theta_apply]
      · rcases lt_trichotomy (dist3D q (w k) H) (dist3D q (w j) H) with hlt | heq | hgt
        · rw [(hsic k j hkj).2.1 hlt,
            abs_of_neg ((theta_lt_zero_iff_dist3D_lt w q H k j).mpr hlt)]; ring
        · rw [dist3D_apply, dist3D_apply,
            Real.sqrt_inj (distSq_nonneg_all q _ H) (distSq_nonneg_all q _ H)] at heq
          rw [theta_eq_distSq_sub w q H k j, heq, sub_self]; simp
        · rw [(hsic k j hkj).1 hgt,
            abs_of_pos ((zero_lt_theta_iff_dist3D_lt w q H k j).mpr hgt)]; ring

private lemma isBinaryOrder_iff_smoothSIC {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (H : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (α : Fin K → Fin K → ℝ) :
    IsBinaryOrder w H q α ↔
      (∀ k : Fin K, α k k = 0) ∧ (∀ k j : Fin K, k ≠ j → α k j + α j k = 1) ∧
      (∀ k j i : Fin K, α k j + α j i - 1 ≤ α k i) ∧
      (∀ k j : Fin K, 0 ≤ α k j ∧ α k j ≤ 1) ∧
      phiPenalty α ≤ 0 ∧ varphiPenalty w q α ≤ 0 := by
  rw [isBinaryOrder_def]
  exact ⟨fun ⟨hsic, hd, hp, ht⟩ ↦
      have h := (smoothSIC_iff_sicOrder (w := w) (H := H) (q := q) hd).mpr hsic
      ⟨hd, hp, ht, h.1, h.2.1, h.2.2⟩,
    fun ⟨hd, hp, ht, h01, hphi, hvar⟩ ↦
      ⟨(smoothSIC_iff_sicOrder (w := w) (H := H) (q := q) hd).mp ⟨h01, hphi, hvar⟩, hd, hp, ht⟩⟩

private lemma theta_affine_comb {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (x y : EuclideanSpace ℝ (Fin 2)) (k j : Fin K) {a b : ℝ} (hab : a + b = 1) :
    theta w (a • x + b • y) k j = a * theta w x k j + b * theta w y k j := by
  rw [theta_apply, theta_apply, theta_apply, inner_add_right, real_inner_smul_right,
    real_inner_smul_right]
  have hC : ‖w k‖ ^ 2 - ‖w j‖ ^ 2 = a * (‖w k‖ ^ 2 - ‖w j‖ ^ 2) + b * (‖w k‖ ^ 2 - ‖w j‖ ^ 2) :=
    by rw [← add_mul, hab, one_mul]
  linarith

/-- `theta w · k j` is globally convex (in fact affine) as a function of `q`. -/
theorem convexOn_theta {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (k j : Fin K) :
    ConvexOn ℝ Set.univ (fun q : EuclideanSpace ℝ (Fin 2) ↦ theta w q k j) :=
  ⟨convex_univ, fun x _ y _ _ _ _ _ hab ↦ by
    simp only [smul_eq_mul]; exact (theta_affine_comb w x y k j hab).le⟩

/-- `|theta w · k j|` is globally convex as a function of `q`. -/
theorem convexOn_abs_theta {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (k j : Fin K) :
    ConvexOn ℝ Set.univ (fun q : EuclideanSpace ℝ (Fin 2) ↦ |theta w q k j|) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]; rw [theta_affine_comb w x y k j hab]
  calc |a * theta w x k j + b * theta w y k j|
      ≤ |a * theta w x k j| + |b * theta w y k j| := abs_add_le _ _
    _ = a * |theta w x k j| + b * |theta w y k j| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-! ### 3. Subproblem 2 and Exact Penalty Equivalence -/

/-- Feasibility predicate for the smooth penalty-constrained `(ζ, q, α)` subproblem at fixed
rank map `f : Fin K → Fin K`. -/
def IsFeasibleSubprob2 {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ) (f : Fin K → Fin K)
    (ζ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (α : Fin K → Fin K → ℝ) : Prop :=
  (∀ k : Fin K, α k k = 0) ∧ (∀ k j : Fin K, k ≠ j → α k j + α j k = 1) ∧
    (∀ k j i : Fin K, α k j + α j i - 1 ≤ α k i) ∧ (∀ k j : Fin K, 0 ≤ α k j ∧ α k j ≤ 1) ∧
    phiPenalty α ≤ 0 ∧ varphiPenalty w q α ≤ 0 ∧
    (∀ k : Fin K, powerCoeff K r_star sigmaSq ρ₀ (f k) * distSq q (w k) H + P_c ≤ ζ * E k) ∧
    (∀ k : Fin K, powerCoeff K r_star sigmaSq ρ₀ (f k) * distSq q (w k) H ≤ P_tilde k)

/-- Defining condition for `IsFeasibleSubprob2`. -/
theorem isFeasibleSubprob2_def {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ) (f : Fin K → Fin K)
    (ζ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (α : Fin K → Fin K → ℝ) :
    IsFeasibleSubprob2 w H ρ₀ sigmaSq E P_tilde P_c r_star f ζ q α ↔
      (∀ k : Fin K, α k k = 0) ∧ (∀ k j : Fin K, k ≠ j → α k j + α j k = 1) ∧
      (∀ k j i : Fin K, α k j + α j i - 1 ≤ α k i) ∧ (∀ k j : Fin K, 0 ≤ α k j ∧ α k j ≤ 1) ∧
      phiPenalty α ≤ 0 ∧ varphiPenalty w q α ≤ 0 ∧
      (∀ k : Fin K, powerCoeff K r_star sigmaSq ρ₀ (f k) * distSq q (w k) H + P_c ≤ ζ * E k) ∧
      (∀ k : Fin K, powerCoeff K r_star sigmaSq ρ₀ (f k) * distSq q (w k) H ≤ P_tilde k) :=
  by rfl

/-- Feasibility predicate for the penalized `(ζ, q, α)` subproblem and its convex surrogate at
fixed rank map `f : Fin K → Fin K`. -/
def IsFeasiblePenalty {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ) (f : Fin K → Fin K)
    (ζ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (α : Fin K → Fin K → ℝ) : Prop :=
  (∀ k : Fin K, α k k = 0) ∧ (∀ k j : Fin K, k ≠ j → α k j + α j k = 1) ∧
    (∀ k j i : Fin K, α k j + α j i - 1 ≤ α k i) ∧ (∀ k j : Fin K, 0 ≤ α k j ∧ α k j ≤ 1) ∧
    (∀ k : Fin K, powerCoeff K r_star sigmaSq ρ₀ (f k) * distSq q (w k) H + P_c ≤ ζ * E k) ∧
    (∀ k : Fin K, powerCoeff K r_star sigmaSq ρ₀ (f k) * distSq q (w k) H ≤ P_tilde k)

/-- Defining condition for `IsFeasiblePenalty`. -/
theorem isFeasiblePenalty_def {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ) (f : Fin K → Fin K)
    (ζ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (α : Fin K → Fin K → ℝ) :
    IsFeasiblePenalty w H ρ₀ sigmaSq E P_tilde P_c r_star f ζ q α ↔
      (∀ k : Fin K, α k k = 0) ∧ (∀ k j : Fin K, k ≠ j → α k j + α j k = 1) ∧
      (∀ k j i : Fin K, α k j + α j i - 1 ≤ α k i) ∧ (∀ k j : Fin K, 0 ≤ α k j ∧ α k j ≤ 1) ∧
      (∀ k : Fin K, powerCoeff K r_star sigmaSq ρ₀ (f k) * distSq q (w k) H + P_c ≤ ζ * E k) ∧
      (∀ k : Fin K, powerCoeff K r_star sigmaSq ρ₀ (f k) * distSq q (w k) H ≤ P_tilde k) :=
  by rfl

/-- Every feasible tuple for `IsFeasibleSubprob2` is feasible for `IsFeasiblePenalty` with
vanishing penalties `phiPenalty α = 0` and `varphiPenalty w q α = 0`. -/
theorem isFeasibleSubprob2_to_penalty_zero {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)}
    {H ρ₀ sigmaSq : ℝ} {E P_tilde : Fin K → ℝ} {P_c r_star : ℝ} {f : Fin K → Fin K}
    {ζ : ℝ} {q : EuclideanSpace ℝ (Fin 2)} {α : Fin K → Fin K → ℝ}
    (h : IsFeasibleSubprob2 w H ρ₀ sigmaSq E P_tilde P_c r_star f ζ q α) :
    IsFeasiblePenalty w H ρ₀ sigmaSq E P_tilde P_c r_star f ζ q α ∧
      phiPenalty α = 0 ∧ varphiPenalty w q α = 0 := by
  rcases (isFeasibleSubprob2_def w H ρ₀ sigmaSq E P_tilde P_c r_star f ζ q α).mp h with
    ⟨h1, h2, h3, h4, hphi, hvar, h5, h6⟩
  exact ⟨(isFeasiblePenalty_def _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨h1, h2, h3, h4, h5, h6⟩,
    le_antisymm hphi (phiPenalty_nonneg h4), le_antisymm hvar (varphiPenalty_nonneg w q h4)⟩

/-- Given any feasible `(ζ, q, α)` for `IsFeasiblePenalty`, sorting devices by distance from `q`
produces a binary matrix `α'` making `(ζ, q, α')` feasible for `IsFeasibleSubprob2`. -/
theorem isFeasiblePenalty_to_isFeasibleSubprob2 {K : ℕ}
    {w : Fin K → EuclideanSpace ℝ (Fin 2)} {H ρ₀ sigmaSq : ℝ} {E P_tilde : Fin K → ℝ}
    {P_c r_star : ℝ} {f : Fin K → Fin K}
    {ζ : ℝ} {q : EuclideanSpace ℝ (Fin 2)} {α : Fin K → Fin K → ℝ}
    (h : IsFeasiblePenalty w H ρ₀ sigmaSq E P_tilde P_c r_star f ζ q α) :
    ∃ α' : Fin K → Fin K → ℝ,
      IsFeasibleSubprob2 w H ρ₀ sigmaSq E P_tilde P_c r_star f ζ q α' := by
  rw [isFeasiblePenalty_def] at h
  let d : Fin K → ℝ := fun k ↦ dist3D q (w k) H; let π := Tuple.sort d
  have hsm := (isBinaryOrder_iff_smoothSIC w H q (alphaOfPerm π)).mp (isBinaryOrder_alphaOfPerm
    ((isDistSorted_def w H q π).mpr fun _ _ hmn ↦ Tuple.monotone_sort d hmn))
  exact ⟨alphaOfPerm π, (isFeasibleSubprob2_def _ _ _ _ _ _ _ _ _ _ _ _).mpr
    ⟨hsm.1, hsm.2.1, hsm.2.2.1, hsm.2.2.2.1, hsm.2.2.2.2.1, hsm.2.2.2.2.2,
      h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

section

open scoped Pointwise

private lemma real_sInf_eq_of_cofinal {S T : Set ℝ}
    (hne : S.Nonempty ↔ T.Nonempty)
    (hlb : lowerBounds S = lowerBounds T) :
    sInf S = sInf T := by
  rw [Real.sInf_def, Real.sInf_def]
  congr 1
  have mem_ub_neg : ∀ (U : Set ℝ) (x : ℝ), x ∈ upperBounds (-U) ↔ -x ∈ lowerBounds U :=
    fun U x ↦ ⟨fun h z hz ↦ neg_le.mp (@h (-z) (by simpa using hz)),
      fun h y hy ↦ by simpa using neg_le.mpr (@h (-y) hy)⟩
  have hub : upperBounds (-S) = upperBounds (-T) := by
    ext x
    rw [mem_ub_neg, mem_ub_neg, hlb]
  have hne' : (-S).Nonempty ↔ (-T).Nonempty :=
    Set.nonempty_neg.trans (hne.trans Set.nonempty_neg.symm)
  have hbdd : BddAbove (-S) ↔ BddAbove (-T) := by
    simp [BddAbove, hub]
  have hlub : ∀ x : ℝ, IsLUB (-S) x ↔ IsLUB (-T) x := fun x ↦ by
    simp only [IsLUB, IsLeast, hub]
  simp only [Real.sSup_def]
  split_ifs with h1 h2 h3
  · exact (Real.exists_isLUB h1.1 h1.2).choose_spec.unique
      ((hlub _).mpr (Real.exists_isLUB h2.1 h2.2).choose_spec)
  · exact absurd ⟨hne'.mp h1.1, hbdd.mp h1.2⟩ h2
  · exact absurd ⟨hne'.mpr h3.1, hbdd.mpr h3.2⟩ h1
  · rfl

end

/-- Exact penalty equivalence for all `ρ₁ > 0` and `ρ₂ > 0`: because the fixed-`f` constraints
do not couple `α` to `(ζ, q)`, the infimum of `ζ` over `IsFeasibleSubprob2` equals the infimum
of `ζ + ρ₁ * phiPenalty α + ρ₂ * varphiPenalty w q α` over `IsFeasiblePenalty`. -/
theorem penalty_exact_equiv {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (H ρ₀ sigmaSq : ℝ) (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ) (f : Fin K → Fin K)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    sInf {ζ : ℝ | ∃ q α, IsFeasibleSubprob2 w H ρ₀ sigmaSq E P_tilde P_c r_star f ζ q α} =
      sInf {v : ℝ | ∃ ζ q α, IsFeasiblePenalty w H ρ₀ sigmaSq E P_tilde P_c r_star f ζ q α ∧
        v = ζ + ρ₁ * phiPenalty α + ρ₂ * varphiPenalty w q α} := by
  let S₂ := {ζ : ℝ | ∃ q α, IsFeasibleSubprob2 w H ρ₀ sigmaSq E P_tilde P_c r_star f ζ q α}
  let Spen := {v : ℝ | ∃ ζ q α,
    IsFeasiblePenalty w H ρ₀ sigmaSq E P_tilde P_c r_star f ζ q α ∧
    v = ζ + ρ₁ * phiPenalty α + ρ₂ * varphiPenalty w q α}
  have hsub : S₂ ⊆ Spen := fun ζ ⟨q, α, h⟩ ↦
    have ⟨hp, hphi, hvar⟩ := isFeasibleSubprob2_to_penalty_zero h
    ⟨ζ, q, α, hp, by rw [hphi, hvar]; ring⟩
  have hproj : ∀ v ∈ Spen, ∃ ζ ∈ S₂, ζ ≤ v := by
    rintro v ⟨ζ, q, α, hp, rfl⟩
    obtain ⟨α', hα'⟩ := isFeasiblePenalty_to_isFeasibleSubprob2 hp
    have h01 := ((isFeasiblePenalty_def _ _ _ _ _ _ _ _ _ _ _ _).mp hp).2.2.2.1
    exact ⟨ζ, ⟨q, α', hα'⟩, by nlinarith [phiPenalty_nonneg h01, varphiPenalty_nonneg w q h01]⟩
  have hne : S₂.Nonempty ↔ Spen.Nonempty :=
    ⟨fun ⟨ζ, hζ⟩ ↦ ⟨ζ, hsub hζ⟩, fun ⟨v, hv⟩ ↦ let ⟨ζ, hζ, _⟩ := hproj v hv; ⟨ζ, hζ⟩⟩
  have hlb : lowerBounds S₂ = lowerBounds Spen := Set.Subset.antisymm
    (fun b hb v hv ↦ let ⟨ζ, hζ, hle⟩ := hproj v hv; (hb hζ).trans hle)
    (fun b hb ζ hζ ↦ hb (hsub hζ))
  exact real_sInf_eq_of_cofinal hne hlb

/-- Exact equality of attained minima between `IsFeasibleSubprob2` and the penalized problem for
all `ρ₁ > 0` and `ρ₂ > 0`. -/
theorem penalty_exact_isLeast_iff {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (H ρ₀ sigmaSq : ℝ) (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ) (f : Fin K → Fin K)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (ζStar : ℝ) :
    IsLeast {ζ : ℝ | ∃ q α, IsFeasibleSubprob2 w H ρ₀ sigmaSq E P_tilde P_c r_star f ζ q α}
        ζStar ↔
      IsLeast {v : ℝ | ∃ ζ q α,
        IsFeasiblePenalty w H ρ₀ sigmaSq E P_tilde P_c r_star f ζ q α ∧
        v = ζ + ρ₁ * phiPenalty α + ρ₂ * varphiPenalty w q α} ζStar := by
  constructor
  · rintro ⟨⟨q, α, h⟩, hmin⟩
    rcases isFeasibleSubprob2_to_penalty_zero h with ⟨hp, hphi, hvar⟩
    refine ⟨⟨ζStar, q, α, hp, by rw [hphi, hvar]; ring⟩, fun v ⟨ζ, q', α', hp', hveq⟩ ↦ ?_⟩
    subst hveq; obtain ⟨α'', hα''⟩ := isFeasiblePenalty_to_isFeasibleSubprob2 hp'
    have h01 := ((isFeasiblePenalty_def _ _ _ _ _ _ _ _ _ _ _ _).mp hp').2.2.2.1
    nlinarith [hmin ⟨q', α'', hα''⟩, phiPenalty_nonneg h01, varphiPenalty_nonneg w q' h01]
  · rintro ⟨⟨ζ, q, α, hp, hveq⟩, hmin⟩
    obtain ⟨α', hα'⟩ := isFeasiblePenalty_to_isFeasibleSubprob2 hp
    have h01 := ((isFeasiblePenalty_def _ _ _ _ _ _ _ _ _ _ _ _).mp hp).2.2.2.1
    have hζ_le : ζ ≤ ζStar := by
      nlinarith [phiPenalty_nonneg h01, varphiPenalty_nonneg w q h01]
    have hζ_ge : ζStar ≤ ζ := by
      rcases isFeasibleSubprob2_to_penalty_zero hα' with ⟨hp', hphi', hvar'⟩
      have hle := hmin ⟨ζ, q, α', hp', rfl⟩; rw [hphi', hvar'] at hle; linarith
    refine ⟨⟨q, α', le_antisymm hζ_le hζ_ge ▸ hα'⟩, fun ζ' ⟨q', α'', h''⟩ ↦ ?_⟩
    rcases isFeasibleSubprob2_to_penalty_zero h'' with ⟨hp'', hphi'', hvar''⟩
    have hle := hmin ⟨ζ', q', α'', hp'', rfl⟩; rw [hphi'', hvar''] at hle; linarith

/-! ### 4. SCA Convex Surrogates, DC Structure, and Upper-Bound/Descent Correction -/

/-- Quadratic expression `∑_{k,j} (α_{k,j}² + ᾱ_{k,j}² - 2 ᾱ_{k,j} α_{k,j})` obtained when
replacing the linear term `α_{k,j}` in the binary-penalty majorant by `α_{k,j}²`. -/
def phiUpperLiteral {K : ℕ} (α α_bar : Fin K → Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ j : Fin K, (α k j ^ 2 + α_bar k j ^ 2 - 2 * α_bar k j * α k j)

/-- Defining formula for `phiUpperLiteral`. -/
theorem phiUpperLiteral_def {K : ℕ} (α α_bar : Fin K → Fin K → ℝ) :
    phiUpperLiteral α α_bar =
      ∑ k : Fin K, ∑ j : Fin K, (α k j ^ 2 + α_bar k j ^ 2 - 2 * α_bar k j * α k j) := by rfl

/-- Evaluation lemma for `phiUpperLiteral`. -/
@[simp, grind =]
theorem phiUpperLiteral_apply {K : ℕ} (α α_bar : Fin K → Fin K → ℝ) :
    phiUpperLiteral α α_bar =
      ∑ k : Fin K, ∑ j : Fin K, (α k j ^ 2 + α_bar k j ^ 2 - 2 * α_bar k j * α k j) := by rfl

/-- Counterexample showing `phiUpperLiteral` fails to majorize `phiPenalty`: for every `K > 0`
at `α = α_bar = 1 / 2` inside `[0, 1]`, `phiUpperLiteral α α < phiPenalty α`. -/
theorem sca_phi_literal_counterexample {K : ℕ} (hK : 0 < K) :
    let α : Fin K → Fin K → ℝ := fun _ _ ↦ 1 / 2
    (∀ k j : Fin K, 0 ≤ α k j ∧ α k j ≤ 1) ∧ phiUpperLiteral α α < phiPenalty α := by
  intro α
  refine ⟨fun _ _ ↦ by constructor <;> norm_num, ?_⟩
  rw [phiUpperLiteral_apply, phiPenalty_apply]
  have h0 : ∑ k : Fin K, ∑ j : Fin K, (α k j ^ 2 + α k j ^ 2 - 2 * α k j * α k j) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ by dsimp [α]; norm_num
  have hpos : 0 < ∑ k : Fin K, ∑ j : Fin K, (α k j - α k j ^ 2) := by
    rw [show ∑ k : Fin K, ∑ j : Fin K, (α k j - α k j ^ 2) =
        (K : ℝ) * (K : ℝ) * (1 / 4 : ℝ) by simp [α, Finset.sum_const, nsmul_eq_mul]; ring]
    have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    positivity
  linarith

/-- Feasible-matrix counterexample for `2 ≤ K`: the matrix `α k j = 1/2` (`k ≠ j`), `α k k = 0`
satisfies zero-diagonal, complementarity, linear transitivity, and unit-cube bounds, yet
`phiUpperLiteral α α < phiPenalty α`. -/
theorem sca_phi_literal_feasible_counterexample {K : ℕ} (hK : 2 ≤ K) :
    let α : Fin K → Fin K → ℝ := fun k j ↦ if k = j then 0 else 1 / 2
    (∀ k : Fin K, α k k = 0) ∧ (∀ k j : Fin K, k ≠ j → α k j + α j k = 1) ∧
    (∀ k j i : Fin K, α k j + α j i - 1 ≤ α k i) ∧
    (∀ k j : Fin K, 0 ≤ α k j ∧ α k j ≤ 1) ∧ phiUpperLiteral α α < phiPenalty α := by
  intro α
  refine ⟨fun k ↦ by simp [α], fun k j hkj ↦ by simp [α, hkj, hkj.symm]; norm_num,
    fun k j i ↦ by dsimp [α]; split_ifs <;> norm_num,
    fun k j ↦ by dsimp [α]; split_ifs <;> norm_num, ?_⟩
  rw [phiUpperLiteral_apply, phiPenalty_apply]
  have h0 : ∑ k : Fin K, ∑ j : Fin K, (α k j ^ 2 + α k j ^ 2 - 2 * α k j * α k j) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ by ring
  have hnn : ∀ k j : Fin K, 0 ≤ α k j - α k j ^ 2 := fun k j ↦ by
    dsimp [α]; split_ifs <;> norm_num
  have hpos : 0 < α ⟨0, by omega⟩ ⟨1, by omega⟩ - α ⟨0, by omega⟩ ⟨1, by omega⟩ ^ 2 := by
    dsimp [α]; simp; norm_num
  have hsum_pos : 0 < ∑ k : Fin K, ∑ j : Fin K, (α k j - α k j ^ 2) :=
    Finset.sum_pos' (fun k _ ↦ Finset.sum_nonneg fun j _ ↦ hnn k j)
      ⟨⟨0, by omega⟩, Finset.mem_univ _,
        Finset.sum_pos' (fun j _ ↦ hnn _ j) ⟨⟨1, by omega⟩, Finset.mem_univ _, hpos⟩⟩
  linarith

/-- Sharp repaired affine majorant
`φ̄(α; ᾱ) = ∑_{k,j} (α_{k,j} + ᾱ_{k,j}² - 2 ᾱ_{k,j} α_{k,j})` for `phiPenalty`. -/
def phiUpperRepaired {K : ℕ} (α α_bar : Fin K → Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ j : Fin K, (α k j + α_bar k j ^ 2 - 2 * α_bar k j * α k j)

/-- Defining formula for `phiUpperRepaired`. -/
theorem phiUpperRepaired_def {K : ℕ} (α α_bar : Fin K → Fin K → ℝ) :
    phiUpperRepaired α α_bar =
      ∑ k : Fin K, ∑ j : Fin K, (α k j + α_bar k j ^ 2 - 2 * α_bar k j * α k j) := by rfl

/-- Evaluation lemma for `phiUpperRepaired`. -/
@[simp, grind =]
theorem phiUpperRepaired_apply {K : ℕ} (α α_bar : Fin K → Fin K → ℝ) :
    phiUpperRepaired α α_bar =
      ∑ k : Fin K, ∑ j : Fin K, (α k j + α_bar k j ^ 2 - 2 * α_bar k j * α k j) := by rfl

/-- Global majorization `phiPenalty α ≤ phiUpperRepaired α α_bar`. -/
theorem sca_phi_repaired_le {K : ℕ} (α α_bar : Fin K → Fin K → ℝ) :
    phiPenalty α ≤ phiUpperRepaired α α_bar := by
  rw [phiPenalty_apply, phiUpperRepaired_apply]
  exact Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ by
    nlinarith [sq_nonneg (α k j - α_bar k j)]

/-- Exact tightness at the expansion point: `phiUpperRepaired α_bar α_bar = phiPenalty α_bar`. -/
theorem sca_phi_repaired_self {K : ℕ} (α_bar : Fin K → Fin K → ℝ) :
    phiUpperRepaired α_bar α_bar = phiPenalty α_bar := by
  rw [phiUpperRepaired_apply, phiPenalty_apply]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- `phiUpperRepaired · α_bar` is globally convex (in fact affine) in `α`. -/
theorem convexOn_phiUpperRepaired {K : ℕ} (α_bar : Fin K → Fin K → ℝ) :
    ConvexOn ℝ Set.univ (fun α : Fin K → Fin K → ℝ ↦ phiUpperRepaired α α_bar) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [smul_eq_mul, phiUpperRepaired_apply, Pi.add_apply, Pi.smul_apply]
  have hterm : ∀ k j : Fin K, a * x k j + b * y k j + α_bar k j ^ 2 -
      2 * α_bar k j * (a * x k j + b * y k j) =
      a * (x k j + α_bar k j ^ 2 - 2 * α_bar k j * x k j) +
        b * (y k j + α_bar k j ^ 2 - 2 * α_bar k j * y k j) := fun k j ↦ by
    nth_rw 1 [show α_bar k j ^ 2 = (a + b) * α_bar k j ^ 2 by rw [hab, one_mul]]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; exact le_rfl

/-- Convex quadratic upper bound `D_{k,j}` for `2 α_{k,j} θ_{k,j}` via difference-of-squares
linearization around `(q_bar, α_bar)`. -/
def dSlack {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (q : EuclideanSpace ℝ (Fin 2)) (α : Fin K → Fin K → ℝ)
    (q_bar : EuclideanSpace ℝ (Fin 2)) (α_bar : Fin K → Fin K → ℝ) (k j : Fin K) : ℝ :=
  (1 / 2 : ℝ) * ((theta w q k j + α k j) ^ 2 + (theta w q_bar k j - α_bar k j) ^ 2) -
    (theta w q_bar k j - α_bar k j) * (theta w q k j - α k j)

/-- Defining formula for `dSlack`. -/
theorem dSlack_def {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (q : EuclideanSpace ℝ (Fin 2)) (α : Fin K → Fin K → ℝ)
    (q_bar : EuclideanSpace ℝ (Fin 2)) (α_bar : Fin K → Fin K → ℝ) (k j : Fin K) :
    dSlack w q α q_bar α_bar k j =
      (1 / 2 : ℝ) * ((theta w q k j + α k j) ^ 2 + (theta w q_bar k j - α_bar k j) ^ 2) -
        (theta w q_bar k j - α_bar k j) * (theta w q k j - α k j) := by rfl

/-- Evaluation lemma for `dSlack`. -/
@[simp, grind =]
theorem dSlack_apply {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (q : EuclideanSpace ℝ (Fin 2)) (α : Fin K → Fin K → ℝ)
    (q_bar : EuclideanSpace ℝ (Fin 2)) (α_bar : Fin K → Fin K → ℝ) (k j : Fin K) :
    dSlack w q α q_bar α_bar k j =
      (1 / 2 : ℝ) * ((theta w q k j + α k j) ^ 2 + (theta w q_bar k j - α_bar k j) ^ 2) -
        (theta w q_bar k j - α_bar k j) * (theta w q k j - α k j) := by rfl

/-- Convex difference-of-convex majorant `φ̄(q, α; q̄, ᾱ)` for `varphiPenalty`. -/
def varphiUpper {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (q : EuclideanSpace ℝ (Fin 2)) (α : Fin K → Fin K → ℝ)
    (q_bar : EuclideanSpace ℝ (Fin 2)) (α_bar : Fin K → Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ j : Fin K,
    (dSlack w q α q_bar α_bar k j - theta w q k j + |theta w q k j|)

/-- Defining formula for `varphiUpper`. -/
theorem varphiUpper_def {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (q : EuclideanSpace ℝ (Fin 2)) (α : Fin K → Fin K → ℝ)
    (q_bar : EuclideanSpace ℝ (Fin 2)) (α_bar : Fin K → Fin K → ℝ) :
    varphiUpper w q α q_bar α_bar =
      ∑ k : Fin K, ∑ j : Fin K,
        (dSlack w q α q_bar α_bar k j - theta w q k j + |theta w q k j|) := by rfl

/-- Evaluation lemma for `varphiUpper`. -/
@[simp, grind =]
theorem varphiUpper_apply {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (q : EuclideanSpace ℝ (Fin 2)) (α : Fin K → Fin K → ℝ)
    (q_bar : EuclideanSpace ℝ (Fin 2)) (α_bar : Fin K → Fin K → ℝ) :
    varphiUpper w q α q_bar α_bar =
      ∑ k : Fin K, ∑ j : Fin K,
        (dSlack w q α q_bar α_bar k j - theta w q k j + |theta w q k j|) := by rfl

/-- Bilinear difference-of-squares majorization inequality `2 α_{k,j} θ_{k,j} ≤ D_{k,j}`. -/
theorem sca_dc_ineq {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (q : EuclideanSpace ℝ (Fin 2)) (α : Fin K → Fin K → ℝ)
    (q_bar : EuclideanSpace ℝ (Fin 2)) (α_bar : Fin K → Fin K → ℝ) (k j : Fin K) :
    2 * α k j * theta w q k j ≤ dSlack w q α q_bar α_bar k j := by
  rw [dSlack_apply]
  nlinarith [sq_nonneg ((theta w q k j - α k j) - (theta w q_bar k j - α_bar k j))]

/-- Exact equality of `dSlack` at the expansion point `(q_bar, α_bar)`. -/
theorem dSlack_self {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (q_bar : EuclideanSpace ℝ (Fin 2)) (α_bar : Fin K → Fin K → ℝ) (k j : Fin K) :
    dSlack w q_bar α_bar q_bar α_bar k j = 2 * α_bar k j * theta w q_bar k j := by
  rw [dSlack_apply]; ring

/-- Global majorization `varphiPenalty w q α ≤ varphiUpper w q α q_bar α_bar`. -/
theorem sca_varphi_le {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (q : EuclideanSpace ℝ (Fin 2)) (α : Fin K → Fin K → ℝ)
    (q_bar : EuclideanSpace ℝ (Fin 2)) (α_bar : Fin K → Fin K → ℝ) :
    varphiPenalty w q α ≤ varphiUpper w q α q_bar α_bar := by
  rw [varphiPenalty_apply, varphiUpper_apply]
  exact Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ by
    rw [gSmooth_apply]; linarith [sca_dc_ineq w q α q_bar α_bar k j]

/-- Exact tightness of `varphiUpper` at the expansion point `(q_bar, α_bar)`. -/
theorem sca_varphi_self {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (q_bar : EuclideanSpace ℝ (Fin 2)) (α_bar : Fin K → Fin K → ℝ) :
    varphiUpper w q_bar α_bar q_bar α_bar = varphiPenalty w q_bar α_bar := by
  rw [varphiUpper_apply, varphiPenalty_apply]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [dSlack_self, gSmooth_apply]; ring

private lemma real_sq_convex_comb {x y a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
  have h1 : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
    conv_lhs => rw [← mul_one (a * x ^ 2), ← mul_one (b * y ^ 2), ← hab]
    ring
  nlinarith [mul_nonneg ha hb, sq_nonneg (x - y)]

/-- Joint convexity of `(q, α) ↦ varphiUpper w q α q_bar α_bar` on `Set.univ`. -/
theorem convexOn_varphiUpper {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2))
    (q_bar : EuclideanSpace ℝ (Fin 2)) (α_bar : Fin K → Fin K → ℝ) :
    ConvexOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ (Fin 2) × (Fin K → Fin K → ℝ) ↦
        varphiUpper w x.1 x.2 q_bar α_bar) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [varphiUpper_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hsq := real_sq_convex_comb (x := theta w x.1 k j + x.2 k j)
    (y := theta w y.1 k j + y.2 k j) ha hb hab
  have habs := (convexOn_abs_theta w k j).2 (Set.mem_univ x.1) (Set.mem_univ y.1) ha hb hab
  simp only [dSlack_apply, smul_eq_mul, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
    Prod.smul_snd, Pi.add_apply, Pi.smul_apply] at habs ⊢
  rw [theta_affine_comb w x.1 y.1 k j hab] at habs ⊢
  rw [show a * theta w x.1 k j + b * theta w y.1 k j + (a * x.2 k j + b * y.2 k j) =
    a * (theta w x.1 k j + x.2 k j) + b * (theta w y.1 k j + y.2 k j) by ring]
  have hc := show (1 / 2 : ℝ) * (theta w q_bar k j - α_bar k j) ^ 2 =
      (a + b) * ((1 / 2 : ℝ) * (theta w q_bar k j - α_bar k j) ^ 2) by rw [hab, one_mul]
  linarith

/-- Smooth complementarity penalty `(q, a) ↦ gSmooth w q a k j` is globally difference-of-convex
(`NonsmoothOptimization.IsDC`) on `EuclideanSpace ℝ (Fin 2) × ℝ`. -/
theorem isDC_gSmooth {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (k j : Fin K) :
    NonsmoothOptimization.IsDC
      (fun x : EuclideanSpace ℝ (Fin 2) × ℝ ↦ gSmooth w x.1 x.2 k j) := by
  let g : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
    fun x ↦ (1 / 2 : ℝ) * (theta w x.1 k j + x.2) ^ 2 + |theta w x.1 k j|
  let h : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
    fun x ↦ (1 / 2 : ℝ) * (theta w x.1 k j - x.2) ^ 2 + theta w x.1 k j
  have hsq_conv : ∀ s : ℝ, ConvexOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        (1 / 2 : ℝ) * (theta w x.1 k j + s * x.2) ^ 2) := fun s ↦
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      have h1 := real_sq_convex_comb (x := theta w x.1 k j + s * x.2)
        (y := theta w y.1 k j + s * y.2) ha hb hab
      simp only [smul_eq_mul, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd]
      rw [theta_affine_comb w x.1 y.1 k j hab,
        show a * theta w x.1 k j + b * theta w y.1 k j + s * (a * x.2 + b * y.2) =
          a * (theta w x.1 k j + s * x.2) + b * (theta w y.1 k j + s * y.2) by ring]
      linarith⟩
  have hg_conv : ConvexOn ℝ Set.univ g := ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ by
    have h1 := (hsq_conv 1).2 hx hy ha hb hab
    have h2 := (convexOn_abs_theta w k j).2 (Set.mem_univ x.1) (Set.mem_univ y.1) ha hb hab
    simp only [g, smul_eq_mul, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      one_mul] at h1 h2 ⊢; linarith⟩
  have hh_conv : ConvexOn ℝ Set.univ h := ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ by
    have h1 := (hsq_conv (-1)).2 hx hy ha hb hab
    have h2 := (convexOn_theta w k j).2 (Set.mem_univ x.1) (Set.mem_univ y.1) ha hb hab
    simp only [h, smul_eq_mul, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      neg_one_mul] at h1 h2 ⊢; linarith⟩
  have hθ_cont : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ theta w q k j) := by
    simp only [theta_apply]; fun_prop
  refine ⟨?_, g, h, hg_conv, hh_conv, funext fun x ↦ by
    simp only [Pi.sub_apply, g, h, gSmooth_apply]; ring⟩
  simp only [gSmooth_apply]
  exact (hθ_cont.comp continuous_fst |>.mul ((continuous_const.mul continuous_snd).sub
    continuous_const)).add (continuous_abs.comp (hθ_cont.comp continuous_fst))

/-- Global `NonsmoothOptimization.IsDC` property for `(q, α) ↦ varphiPenalty w q α`. -/
theorem isDC_varphiPenalty {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) :
    NonsmoothOptimization.IsDC
      (fun x : EuclideanSpace ℝ (Fin 2) × (Fin K → Fin K → ℝ) ↦ varphiPenalty w x.1 x.2) := by
  simp only [varphiPenalty_apply]
  refine NonsmoothOptimization.IsDC.sum_apply Finset.univ fun k _ ↦
    NonsmoothOptimization.IsDC.sum_apply Finset.univ fun j _ ↦ ?_
  let L : EuclideanSpace ℝ (Fin 2) × (Fin K → Fin K → ℝ) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) × ℝ :=
    ContinuousLinearMap.prod
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (Fin K → Fin K → ℝ))
      ((ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.proj k).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (Fin K → Fin K → ℝ))))
  exact (isDC_gSmooth w k j).comp_continuousLinearMap L

private lemma distSq_convex_comb {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (x y z : EuclideanSpace ℝ (Fin 2)) (H : ℝ) :
    distSq (a • x + b • y) z H ≤ a * distSq x z H + b * distSq y z H := by
  have hshift : a • x + b • y - z = a • (x - z) + b • (y - z) := by
    nth_rw 1 [show z = (a + b) • z by rw [hab, one_smul]]; rw [add_smul]; module
  have hnorm : ‖a • x + b • y - z‖ ^ 2 ≤ a * ‖x - z‖ ^ 2 + b * ‖y - z‖ ^ 2 := by
    rw [hshift, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right]
    have hsq : 0 ≤ a * b * ‖(x - z) - (y - z)‖ ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    rw [norm_sub_sq_real] at hsq
    have hid := show a * ‖x - z‖ ^ 2 + b * ‖y - z‖ ^ 2 =
        (a + b) * (a * ‖x - z‖ ^ 2 + b * ‖y - z‖ ^ 2) by rw [hab, one_mul]
    linarith
  simp only [distSq_apply]
  have hH2 := show H ^ 2 = (a + b) * H ^ 2 by rw [hab, one_mul]
  linarith

/-- Convexity of the SCA convexified subproblem: `IsFeasiblePenalty` defines a convex feasible
set and the surrogate objective is globally convex when `0 ≤ ρ₁`, `0 ≤ ρ₂`, `0 < ρ₀`,
`0 ≤ sigmaSq`, and `0 ≤ r_star`. -/
theorem convex_problem37 {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (E P_tilde : Fin K → ℝ) (P_c r_star : ℝ) (f : Fin K → Fin K)
    (q_bar : EuclideanSpace ℝ (Fin 2)) (α_bar : Fin K → Fin K → ℝ)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂)
    (hρ : 0 < ρ₀) (hσ : 0 ≤ sigmaSq) (hr : 0 ≤ r_star) :
    Convex ℝ {x : ℝ × EuclideanSpace ℝ (Fin 2) × (Fin K → Fin K → ℝ) |
      IsFeasiblePenalty w H ρ₀ sigmaSq E P_tilde P_c r_star f x.1 x.2.1 x.2.2} ∧
    ConvexOn ℝ Set.univ
      (fun x : ℝ × EuclideanSpace ℝ (Fin 2) × (Fin K → Fin K → ℝ) ↦ x.1 +
        ρ₁ * phiUpperRepaired x.2.2 α_bar + ρ₂ * varphiUpper w x.2.1 x.2.2 q_bar α_bar) := by
  refine ⟨fun x hx y hy a b ha hb hab ↦ ?_, ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩⟩
  · rw [Set.mem_ofPred_eq, isFeasiblePenalty_def] at hx hy ⊢
    rcases hx with ⟨hx1, hx2, hx3, hx4, hx5, hx6⟩
    rcases hy with ⟨hy1, hy2, hy3, hy4, hy5, hy6⟩
    simp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    refine ⟨fun k ↦ by rw [hx1 k, hy1 k]; ring,
      fun k j hkj ↦ by linear_combination a * hx2 k j hkj + b * hy2 k j hkj + hab,
      fun k j i ↦ by linarith [mul_le_mul_of_nonneg_left (hx3 k j i) ha,
        mul_le_mul_of_nonneg_left (hy3 k j i) hb],
      fun k j ↦ ⟨by nlinarith [(hx4 k j).1, (hy4 k j).1],
        by nlinarith [(hx4 k j).2, (hy4 k j).2]⟩, fun k ↦ ?_, fun k ↦ ?_⟩
    · have hmul := mul_le_mul_of_nonneg_left
        (distSq_convex_comb ha hb hab x.2.1 y.2.1 (w k) H) (powerCoeff_nonneg' hr hσ hρ (f k))
      nlinarith [hx5 k, hy5 k, show P_c = (a + b) * P_c by rw [hab, one_mul]]
    · have hmul := mul_le_mul_of_nonneg_left
        (distSq_convex_comb ha hb hab x.2.1 y.2.1 (w k) H) (powerCoeff_nonneg' hr hσ hρ (f k))
      nlinarith [hx6 k, hy6 k, show P_tilde k = (a + b) * P_tilde k by rw [hab, one_mul]]
  · have hphi := (convexOn_phiUpperRepaired (K := K) α_bar).2 (Set.mem_univ x.2.2)
      (Set.mem_univ y.2.2) ha hb hab
    have hvar := (convexOn_varphiUpper w q_bar α_bar).2 (Set.mem_univ x.2)
      (Set.mem_univ y.2) ha hb hab
    simp only [smul_eq_mul, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd]
      at hphi hvar ⊢
    linarith [mul_le_mul_of_nonneg_left hphi hρ₁, mul_le_mul_of_nonneg_left hvar hρ₂]

private lemma bddBelow_penalty_obj {K : ℕ} (hK : 0 < K)
    {w : Fin K → EuclideanSpace ℝ (Fin 2)} {H ρ₀ sigmaSq : ℝ} {E P_tilde : Fin K → ℝ}
    {P_c r_star : ℝ} (hρ : 0 < ρ₀) (hσ : 0 ≤ sigmaSq) (hr : 0 ≤ r_star)
    (hE : ∀ k : Fin K, 0 < E k) (f : Fin K → Fin K)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂) :
    BddBelow {v : ℝ | ∃ ζ q α,
      IsFeasiblePenalty w H ρ₀ sigmaSq E P_tilde P_c r_star f ζ q α ∧
      v = ζ + ρ₁ * phiPenalty α + ρ₂ * varphiPenalty w q α} := by
  let k₀ : Fin K := ⟨0, hK⟩
  refine ⟨P_c / E k₀, fun v ⟨ζ, q, α, hp, hveq⟩ ↦ ?_⟩; subst hveq
  have hpc := (isFeasiblePenalty_def w H ρ₀ sigmaSq E P_tilde P_c r_star f ζ q α).mp hp
  have hpow : 0 ≤ powerCoeff K r_star sigmaSq ρ₀ (f k₀) * distSq q (w k₀) H :=
    mul_nonneg (powerCoeff_nonneg' hr hσ hρ (f k₀)) (distSq_nonneg_all q (w k₀) H)
  have hζ : P_c / E k₀ ≤ ζ := (div_le_iff₀ (hE k₀)).mpr (by linarith [hpc.2.2.2.2.1 k₀])
  linarith [mul_nonneg hρ₁ (phiPenalty_nonneg hpc.2.2.2.1),
    mul_nonneg hρ₂ (varphiPenalty_nonneg w q hpc.2.2.2.1)]

/-- Majorization, optimal-value upper bound, and monotone descent for the SCA surrogate: the
surrogate objective majorizes the penalized objective on their common feasible set
`IsFeasiblePenalty` with equality at `(q_bar, α_bar)`, so its infimum upper-bounds the penalized
infimum and any surrogate minimizer preserves or decreases the penalized objective relative to
`(ζ_bar, q_bar, α_bar)`. -/
theorem sca_problem37_upper_bound_and_descent {K : ℕ} (hK : 0 < K)
    {w : Fin K → EuclideanSpace ℝ (Fin 2)} {H ρ₀ sigmaSq : ℝ} {E P_tilde : Fin K → ℝ}
    {P_c r_star : ℝ} (hρ : 0 < ρ₀) (hσ : 0 ≤ sigmaSq) (hr : 0 ≤ r_star)
    (hE : ∀ k : Fin K, 0 < E k) (f : Fin K → Fin K)
    (q_bar : EuclideanSpace ℝ (Fin 2)) (α_bar : Fin K → Fin K → ℝ)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂) :
    (∀ ζ q α,
      ζ + ρ₁ * phiPenalty α + ρ₂ * varphiPenalty w q α ≤
        ζ + ρ₁ * phiUpperRepaired α α_bar + ρ₂ * varphiUpper w q α q_bar α_bar) ∧
    (∀ ζ,
      ζ + ρ₁ * phiUpperRepaired α_bar α_bar + ρ₂ * varphiUpper w q_bar α_bar q_bar α_bar =
        ζ + ρ₁ * phiPenalty α_bar + ρ₂ * varphiPenalty w q_bar α_bar) ∧
    (sInf {v : ℝ | ∃ ζ q α,
        IsFeasiblePenalty w H ρ₀ sigmaSq E P_tilde P_c r_star f ζ q α ∧
        v = ζ + ρ₁ * phiPenalty α + ρ₂ * varphiPenalty w q α} ≤
      sInf {v : ℝ | ∃ ζ q α,
        IsFeasiblePenalty w H ρ₀ sigmaSq E P_tilde P_c r_star f ζ q α ∧
        v = ζ + ρ₁ * phiUpperRepaired α α_bar + ρ₂ * varphiUpper w q α q_bar α_bar}) ∧
    (∀ ζ_bar ζStar qStar αStar,
      IsFeasiblePenalty w H ρ₀ sigmaSq E P_tilde P_c r_star f ζ_bar q_bar α_bar →
      IsFeasiblePenalty w H ρ₀ sigmaSq E P_tilde P_c r_star f ζStar qStar αStar →
      (∀ ζ q α, IsFeasiblePenalty w H ρ₀ sigmaSq E P_tilde P_c r_star f ζ q α →
        ζStar + ρ₁ * phiUpperRepaired αStar α_bar + ρ₂ * varphiUpper w qStar αStar q_bar α_bar ≤
          ζ + ρ₁ * phiUpperRepaired α α_bar + ρ₂ * varphiUpper w q α q_bar α_bar) →
      ζStar + ρ₁ * phiPenalty αStar + ρ₂ * varphiPenalty w qStar αStar ≤
        ζ_bar + ρ₁ * phiPenalty α_bar + ρ₂ * varphiPenalty w q_bar α_bar) := by
  have hmaj : ∀ ζ q α, ζ + ρ₁ * phiPenalty α + ρ₂ * varphiPenalty w q α ≤
      ζ + ρ₁ * phiUpperRepaired α α_bar + ρ₂ * varphiUpper w q α q_bar α_bar := fun ζ q α ↦ by
    linarith [mul_le_mul_of_nonneg_left (sca_phi_repaired_le α α_bar) hρ₁,
      mul_le_mul_of_nonneg_left (sca_varphi_le w q α q_bar α_bar) hρ₂]
  have hself : ∀ ζ,
      ζ + ρ₁ * phiUpperRepaired α_bar α_bar + ρ₂ * varphiUpper w q_bar α_bar q_bar α_bar =
        ζ + ρ₁ * phiPenalty α_bar + ρ₂ * varphiPenalty w q_bar α_bar := fun ζ ↦ by
    rw [sca_phi_repaired_self, sca_varphi_self]
  refine ⟨hmaj, hself, ?_, fun ζ_bar ζStar qStar αStar hbar _ hmin ↦
    (hmaj ζStar qStar αStar).trans ((hmin ζ_bar q_bar α_bar hbar).trans (hself ζ_bar).le)⟩
  let S34 := {v : ℝ | ∃ ζ q α, IsFeasiblePenalty w H ρ₀ sigmaSq E P_tilde P_c r_star f ζ q α ∧
    v = ζ + ρ₁ * phiPenalty α + ρ₂ * varphiPenalty w q α}
  let S37 := {v : ℝ | ∃ ζ q α, IsFeasiblePenalty w H ρ₀ sigmaSq E P_tilde P_c r_star f ζ q α ∧
    v = ζ + ρ₁ * phiUpperRepaired α α_bar + ρ₂ * varphiUpper w q α q_bar α_bar}
  have hbdd34 := bddBelow_penalty_obj hK hρ hσ hr hE f hρ₁ hρ₂ (w := w) (H := H)
    (P_tilde := P_tilde) (P_c := P_c)
  change sInf S34 ≤ sInf S37
  by_cases hne : S37.Nonempty
  · exact le_csInf hne fun v ⟨ζ, q, α, hp, hveq⟩ ↦
      hveq ▸ (csInf_le hbdd34 ⟨ζ, q, α, hp, rfl⟩).trans (hmaj ζ q α)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have h34_emp : S34 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun v ⟨ζ, q, α, hp, _⟩ ↦
      (Set.eq_empty_iff_forall_notMem.mp hne) _ ⟨ζ, q, α, hp, rfl⟩
    rw [h34_emp, hne]

/-- Two-device counterexample (`Fin 2`) with `ρ₁ = 1`, `ρ₂ = 1`, and feasible expansion point
`(q_bar, α_bar)` (`α_bar k j = if k = j then 0 else 1 / 2`) showing that the SCA surrogate
infimum can be strictly greater than the penalized infimum. -/
theorem sca_problem37_literal_lower_bound_counterexample :
    ∃ (w : Fin 2 → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ) (E P_tilde : Fin 2 → ℝ)
      (P_c r_star : ℝ) (f : Fin 2 → Fin 2) (ζ_bar : ℝ) (q_bar : EuclideanSpace ℝ (Fin 2))
      (α_bar : Fin 2 → Fin 2 → ℝ) (ρ₁ ρ₂ : ℝ),
      w 0 ≠ w 1 ∧ 0 < H ∧ 0 < ρ₀ ∧ 0 < sigmaSq ∧ (∀ k, 0 < E k) ∧ 0 < P_c ∧ 0 < r_star ∧
      0 < ρ₁ ∧ 0 < ρ₂ ∧
      IsFeasiblePenalty w H ρ₀ sigmaSq E P_tilde P_c r_star f ζ_bar q_bar α_bar ∧
      sInf {v : ℝ | ∃ ζ q α,
        IsFeasiblePenalty w H ρ₀ sigmaSq E P_tilde P_c r_star f ζ q α ∧
        v = ζ + ρ₁ * phiPenalty α + ρ₂ * varphiPenalty w q α} <
      sInf {v : ℝ | ∃ ζ q α,
        IsFeasiblePenalty w H ρ₀ sigmaSq E P_tilde P_c r_star f ζ q α ∧
        v = ζ + ρ₁ * phiUpperRepaired α α_bar + ρ₂ * varphiUpper w q α q_bar α_bar} := by
  obtain ⟨w, H, ρ₀, sigmaSq, E, P_tilde, P_c, r_star, ζ₀, q₀, _, α₀,
    hw, hH, hρ, hσ, hE, hPc, hr, hP3, _⟩ := exists_intended_feasible_P3_fin2
  have hred := (isFeasibleP3_iff_reduced hH hρ hσ hr.le ζ₀ q₀ α₀).mp ⟨_, hP3⟩
  let α_bar : Fin 2 → Fin 2 → ℝ := fun k j ↦ if k = j then 0 else 1 / 2
  have hα_bar_feas :
      IsFeasiblePenalty w H ρ₀ sigmaSq E P_tilde P_c r_star (orderIndex α₀) ζ₀ q₀ α_bar :=
    (isFeasiblePenalty_def _ _ _ _ _ _ _ _ _ _ _ _).mpr
      ⟨fun k ↦ by simp [α_bar], fun k j hkj ↦ by simp [α_bar, hkj, hkj.symm]; norm_num,
        fun k j i ↦ by dsimp [α_bar]; split_ifs <;> norm_num,
        fun k j ↦ by dsimp [α_bar]; split_ifs <;> norm_num, hred.1, hred.2.1⟩
  refine ⟨w, H, ρ₀, sigmaSq, E, P_tilde, P_c, r_star, orderIndex α₀, ζ₀, q₀, α_bar, 1, 1,
    hw, hH, hρ, hσ, hE, hPc, hr, one_pos, one_pos, hα_bar_feas, ?_⟩
  let S34 := {v : ℝ | ∃ ζ q α,
    IsFeasiblePenalty w H ρ₀ sigmaSq E P_tilde P_c r_star (orderIndex α₀) ζ q α ∧
    v = ζ + 1 * phiPenalty α + 1 * varphiPenalty w q α}
  let S37 := {v : ℝ | ∃ ζ q α,
    IsFeasiblePenalty w H ρ₀ sigmaSq E P_tilde P_c r_star (orderIndex α₀) ζ q α ∧
    v = ζ + 1 * phiUpperRepaired α α_bar + 1 * varphiUpper w q α q₀ α_bar}
  change sInf S34 < sInf S37
  have hbdd34 := bddBelow_penalty_obj (by omega) hρ hσ.le hr.le hE (orderIndex α₀)
    zero_le_one zero_le_one (w := w) (H := H) (P_tilde := P_tilde) (P_c := P_c)
  have hbound : sInf S34 + 1 / 2 ≤ sInf S37 := by
    refine le_csInf ⟨_, ζ₀, q₀, α_bar, hα_bar_feas, rfl⟩ fun v ⟨ζ, q, α, hp, hveq⟩ ↦ ?_
    subst hveq
    obtain ⟨α', hα'⟩ := isFeasiblePenalty_to_isFeasibleSubprob2 hp
    rcases isFeasibleSubprob2_to_penalty_zero hα' with ⟨hp', hphi', hvar'⟩
    have hζ_ge : sInf S34 ≤ ζ := csInf_le hbdd34 ⟨ζ, q, α', hp', by rw [hphi', hvar']; ring⟩
    have hpc := (isFeasiblePenalty_def w H ρ₀ sigmaSq E P_tilde P_c r_star
      (orderIndex α₀) ζ q α).mp hp
    have hphi_eq : phiUpperRepaired α α_bar = 1 / 2 := by
      rw [phiUpperRepaired_apply]; simp_rw [Fin.sum_univ_two]
      simp only [α_bar, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
        ↓reduceIte, hpc.1 0, hpc.1 1]; norm_num
    have hvar_nn : 0 ≤ varphiUpper w q α q₀ α_bar :=
      (varphiPenalty_nonneg w q hpc.2.2.2.1).trans (sca_varphi_le w q α q₀ α_bar)
    linarith
  linarith

/-- Non-vacuous intended-domain witness on `Fin 2` (`w 0 ≠ w 1`) for `IsFeasibleSubprob2` and
`IsFeasiblePenalty`. -/
theorem exists_intended_feasible_subprob2_fin2 :
    ∃ (w : Fin 2 → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ) (E P_tilde : Fin 2 → ℝ)
      (P_c r_star : ℝ) (f : Fin 2 → Fin 2) (ζ : ℝ) (q : EuclideanSpace ℝ (Fin 2))
      (α : Fin 2 → Fin 2 → ℝ),
      w 0 ≠ w 1 ∧ 0 < H ∧ 0 < ρ₀ ∧ 0 < sigmaSq ∧ (∀ k, 0 < E k) ∧ 0 < P_c ∧ 0 < r_star ∧
      IsFeasibleSubprob2 w H ρ₀ sigmaSq E P_tilde P_c r_star f ζ q α ∧
      IsFeasiblePenalty w H ρ₀ sigmaSq E P_tilde P_c r_star f ζ q α := by
  obtain ⟨w, H, ρ₀, sigmaSq, E, P_tilde, P_c, r_star, ζ, q, _, α,
    hw, hH, hρ, hσ, hE, hPc, hr, hP3, _⟩ := exists_intended_feasible_P3_fin2
  have hred := (isFeasibleP3_iff_reduced hH hρ hσ hr.le ζ q α).mp ⟨_, hP3⟩
  have hsm := (isBinaryOrder_iff_smoothSIC w H q α).mp hred.2.2
  have hsub : IsFeasibleSubprob2 w H ρ₀ sigmaSq E P_tilde P_c r_star (orderIndex α) ζ q α :=
    (isFeasibleSubprob2_def _ _ _ _ _ _ _ _ _ _ _ _).mpr
      ⟨hsm.1, hsm.2.1, hsm.2.2.1, hsm.2.2.2.1, hsm.2.2.2.2.1, hsm.2.2.2.2.2, hred.1, hred.2.1⟩
  exact ⟨w, H, ρ₀, sigmaSq, E, P_tilde, P_c, r_star, orderIndex α, ζ, q, α,
    hw, hH, hρ, hσ, hE, hPc, hr, hsub, (isFeasibleSubprob2_to_penalty_zero hsub).1⟩

/-! ### 5. Remark 3 Initial-Point Feasibility Condition -/

/-- Necessary initial-point feasibility condition: any `(q₀, α₀)` admitting feasible `(ζ, p)`
for `IsFeasibleP3` satisfies `powerCoeff K r_star sigmaSq ρ₀ (orderIndex α₀ k) * distSq q₀
(w k) H ≤ P_tilde k` for all `k`. -/
theorem remark3_repaired_necessary {K : ℕ} {w : Fin K → EuclideanSpace ℝ (Fin 2)}
    {H ρ₀ sigmaSq : ℝ} {E P_tilde : Fin K → ℝ} {P_c r_star : ℝ}
    (hH : 0 < H) (hρ : 0 < ρ₀) (hσ : 0 < sigmaSq) (hr : 0 ≤ r_star)
    {q₀ : EuclideanSpace ℝ (Fin 2)} {α₀ : Fin K → Fin K → ℝ}
    (hfeas : ∃ ζ p, IsFeasibleP3 w H ρ₀ sigmaSq E P_tilde P_c r_star ζ q₀ p α₀) :
    ∀ k : Fin K,
      powerCoeff K r_star sigmaSq ρ₀ (orderIndex α₀ k) * distSq q₀ (w k) H ≤ P_tilde k := by
  obtain ⟨ζ, p, hp⟩ := hfeas
  exact ((isFeasibleP3_iff_reduced hH hρ hσ hr ζ q₀ α₀).mp ⟨p, hp⟩).2.1

private lemma orderIndex_fin2_eq_zero {w : Fin 2 → EuclideanSpace ℝ (Fin 2)} {H : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} {α : Fin 2 → Fin 2 → ℝ}
    (hbin : IsBinaryOrder w H q α) (i : Fin 2) (h : α i 0 + α i 1 = 1) :
    orderIndex α i = 0 := by
  have hcast := rowSumNat_cast_eq_rowSum hbin i
  rw [rowSum_apply, Fin.sum_univ_two, h] at hcast
  have hr : rowSumNat α i = 1 := by exact_mod_cast hcast
  ext; rw [orderIndex_val, hr]; rfl

/-- Feasible two-device counterexample (`Fin 2`) with `ρ₀ = 10 ≠ 1 = sigmaSq` showing that
inverting the factor `sigmaSq / ρ₀` to `ρ₀ / sigmaSq` (both with and without the index shift
`k ↦ orderIndex α₀ k` on `w` and `P_tilde`) fails at a genuinely `IsFeasibleP3`-feasible point. -/
theorem remark3_literal_counterexample :
    ∃ (w : Fin 2 → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ) (E P_tilde : Fin 2 → ℝ)
      (P_c r_star ζ₀ : ℝ) (q₀ : EuclideanSpace ℝ (Fin 2)) (p₀ : Fin 2 → ℝ)
      (α₀ : Fin 2 → Fin 2 → ℝ),
      w 0 ≠ w 1 ∧ 0 < H ∧ 0 < ρ₀ ∧ 0 < sigmaSq ∧ ρ₀ ≠ sigmaSq ∧
      (∀ k, 0 < E k) ∧ (∀ k, 0 < P_tilde k) ∧ 0 < P_c ∧ 0 < r_star ∧
      IsFeasibleP3 w H ρ₀ sigmaSq E P_tilde P_c r_star ζ₀ q₀ p₀ α₀ ∧
      (¬ ∀ k : Fin 2,
        ((ρ₀ * ((2 : ℝ) ^ r_star - 1) *
          (2 : ℝ) ^ (((2 - 1 - (orderIndex α₀ k).val : ℕ) : ℝ) * r_star)) / sigmaSq) *
          distSq q₀ (w (orderIndex α₀ k)) H ≤ P_tilde (orderIndex α₀ k)) ∧
      (¬ ∀ k : Fin 2,
        ((ρ₀ * ((2 : ℝ) ^ r_star - 1) *
          (2 : ℝ) ^ (((2 - 1 - (orderIndex α₀ k).val : ℕ) : ℝ) * r_star)) / sigmaSq) *
          distSq q₀ (w k) H ≤ P_tilde k) := by
  let w0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let w1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let w : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![w0, w1]
  let E : Fin 2 → ℝ := ![10, 10]; let P_tilde : Fin 2 → ℝ := ![1, 1]
  let π : Equiv.Perm (Fin 2) := Equiv.refl (Fin 2)
  let p₀ : Fin 2 → ℝ := closedFormPower w 1 10 1 1 w0 π
  let α₀ : Fin 2 → Fin 2 → ℝ := alphaOfPerm π
  have hsq0 : ‖w0 - w 0‖ ^ 2 = 0 := by simp [w, w0]
  have hsq1 : ‖w0 - w 1‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [w, w0, w1, Fin.sum_univ_two]
  have hloc : IsFeasibleP2Loc w 1 10 1 E P_tilde (1 / 2) 1 1 w0 π := by
    rw [isFeasibleP2Loc_def]
    refine ⟨fun m ↦ by
        fin_cases m <;> simp [π, E, distSq_apply, hsq0, hsq1, powerCoeff_apply] <;> norm_num,
      fun m ↦ by
        fin_cases m <;> simp [π, P_tilde, barPower_apply, distSq_apply, hsq0, hsq1,
          powerCoeff_apply] <;> norm_num,
      ?_⟩
    rw [isLinearDistSorted_def]; intro m hm; obtain rfl : m = 0 := by omega
    have hw0 : w0 = 0 := by ext j; fin_cases j <;> rfl
    have hnorm1 : ‖w1‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [w1, Fin.sum_univ_two]
    simp only [π, Equiv.refl_apply, show (⟨0 + 1, hm⟩ : Fin 2) = 1 from rfl,
      show (⟨0, Nat.lt_of_succ_lt hm⟩ : Fin 2) = 0 from rfl]
    change 2 * ⟪w1 - w0, w0⟫_ℝ ≤ ‖w1‖ ^ 2 - ‖w0‖ ^ 2
    rw [hw0, inner_zero_right, norm_zero, hnorm1]; norm_num
  have hP3 := prop3_P2_to_P3 ((isFeasibleP2_iff_isFeasibleP2Lin (by norm_num) (by norm_num)
    (by norm_num) 1 w0 p₀ π).mpr ((isFeasibleP2Loc_iff_isFeasibleP2Lin_closedFormPower
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 w0 π).mp hloc))
  have hord0 : orderIndex α₀ 0 = 0 := orderIndex_fin2_eq_zero
    ((isFeasibleP3_def w 1 10 1 E P_tilde (1 / 2) 1 1 w0 p₀ α₀).mp hP3).2.2.2 0
    (by simp [α₀, alphaOfPerm_apply, π])
  refine ⟨w, 1, 10, 1, E, P_tilde, 1 / 2, 1, 1, w0, p₀, α₀,
    fun h ↦ by have := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h
               norm_num [w, w0, w1] at this,
    by norm_num, by norm_num, by norm_num, by norm_num,
    fun k ↦ by fin_cases k <;> norm_num [E],
    fun k ↦ by fin_cases k <;> norm_num [P_tilde], by norm_num, by norm_num, hP3, ?_, ?_⟩
  all_goals
    intro h; have h0 := h 0; rw [hord0] at h0
    simp only [Fin.val_zero, tsub_zero, Real.rpow_one, distSq_apply, hsq0, zero_add, one_pow,
      mul_one, P_tilde] at h0; norm_num at h0

/-- Feasible two-device counterexample (`Fin 2`) showing that even with the corrected factor
`powerCoeff`, shifting device arguments to `w (orderIndex α₀ k)` and `P_tilde (orderIndex α₀ k)`
fails at a genuinely `IsFeasibleP3`-feasible point. -/
theorem remark3_index_counterexample :
    ∃ (w : Fin 2 → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ) (E P_tilde : Fin 2 → ℝ)
      (P_c r_star ζ₀ : ℝ) (q₀ : EuclideanSpace ℝ (Fin 2)) (p₀ : Fin 2 → ℝ)
      (α₀ : Fin 2 → Fin 2 → ℝ),
      w 0 ≠ w 1 ∧ 0 < H ∧ 0 < ρ₀ ∧ 0 < sigmaSq ∧
      (∀ k, 0 < E k) ∧ (∀ k, 0 < P_tilde k) ∧ 0 < P_c ∧ 0 < r_star ∧
      IsFeasibleP3 w H ρ₀ sigmaSq E P_tilde P_c r_star ζ₀ q₀ p₀ α₀ ∧
      ¬ ∀ k : Fin 2,
        powerCoeff 2 r_star sigmaSq ρ₀ (orderIndex α₀ k) *
          distSq q₀ (w (orderIndex α₀ k)) H ≤ P_tilde (orderIndex α₀ k) := by
  let w0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let w1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, 0]
  let w : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![w0, w1]
  let E : Fin 2 → ℝ := ![100, 100]; let P_tilde : Fin 2 → ℝ := ![15, 1]
  let π : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let p₀ : Fin 2 → ℝ := closedFormPower w 1 10 1 1 w1 π
  let α₀ : Fin 2 → Fin 2 → ℝ := alphaOfPerm π
  have hsq0 : ‖w1 - w 0‖ ^ 2 = 100 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [w, w0, w1, Fin.sum_univ_two]; norm_num
  have hsq1 : ‖w1 - w 1‖ ^ 2 = 0 := by simp [w, w1]
  have hloc : IsFeasibleP2Loc w 1 10 1 E P_tilde (1 / 2) 1 1 w1 π := by
    rw [isFeasibleP2Loc_def]
    refine ⟨fun m ↦ by
        fin_cases m <;> simp [π, E, distSq_apply, hsq1, hsq0, powerCoeff_apply] <;> norm_num,
      fun m ↦ by
        fin_cases m <;> simp [π, P_tilde, barPower_apply, distSq_apply, hsq1, hsq0,
          powerCoeff_apply] <;> norm_num,
      ?_⟩
    rw [isLinearDistSorted_def]; intro m hm; obtain rfl : m = 0 := by omega
    have hw0 : w0 = 0 := by ext j; fin_cases j <;> rfl
    have hnorm1 : ‖w1‖ ^ 2 = 100 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [w1, Fin.sum_univ_two]; norm_num
    have hinner : ⟪w0 - w1, w1⟫_ℝ = -100 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [w0, w1]; norm_num
    change 2 * ⟪w (π 1) - w (π 0), w1⟫_ℝ ≤ ‖w (π 1)‖ ^ 2 - ‖w (π 0)‖ ^ 2
    simp only [π, Equiv.swap_apply_left, Equiv.swap_apply_right, w, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [hinner, hw0, norm_zero, hnorm1]; norm_num
  have hP3 := prop3_P2_to_P3 ((isFeasibleP2_iff_isFeasibleP2Lin (by norm_num) (by norm_num)
    (by norm_num) 1 w1 p₀ π).mpr ((isFeasibleP2Loc_iff_isFeasibleP2Lin_closedFormPower
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 w1 π).mp hloc))
  have hord1 : orderIndex α₀ 1 = 0 := orderIndex_fin2_eq_zero
    ((isFeasibleP3_def w 1 10 1 E P_tilde (1 / 2) 1 1 w1 p₀ α₀).mp hP3).2.2.2 1
    (by simp [α₀, alphaOfPerm_apply, π])
  refine ⟨w, 1, 10, 1, E, P_tilde, 1 / 2, 1, 1, w1, p₀, α₀,
    fun h ↦ by have := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h
               norm_num [w, w0, w1] at this,
    by norm_num, by norm_num, by norm_num,
    fun k ↦ by fin_cases k <;> norm_num [E],
    fun k ↦ by fin_cases k <;> norm_num [P_tilde], by norm_num, by norm_num, hP3, ?_⟩
  intro h; have h1 := h 1; rw [hord1] at h1
  simp only [powerCoeff_apply, Fin.val_zero, tsub_zero, Real.rpow_one, distSq_apply, hsq0,
    P_tilde] at h1; norm_num at h1

end Papers.arxiv_2110_01133
