module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keqin Liu, "Relaxed Indexability and Index
   Policy for Partially Observable Restless Bandits", arXiv:2107.11939 (v4),
   https://arxiv.org/abs/2107.11939, DOI: https://doi.org/10.1287/mnsc.2022.02831. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import «Papers».arxiv_2107_11939.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Matrix.Mul

/-!
# Linearized Threshold Policies, Relaxed Indexability, and Approximate Whittle Index

Formalizes Section 3 of Liu (2025): the linearized threshold policy driven by the immediate reward
$r(\omega) = \omega B'$, invertibility of the row-belief system matrix
$\mathbf{I}_K - \beta G(\mathbf{P})$ and unique solution of the $2K$-equation value system
(Lemma 3 / `lemma:linearEq1`), exact first-crossing unrolling of `policyReward` and
`policyPassiveTime`, affine dependence on the subsidy $m$ with exact derivative equal to the
discounted passive time, relaxed indexability (Definition 2), the necessary and sufficient condition
together with the closed-form approximate Whittle index $\hat{W}(\omega)$
(Theorem 3 / `prop:relaxIdx`), and the online truncated-search algorithm
(Algorithm 1 / `alg: whittle`).

## Main declarations
- `linearThresholdPolicy`, `thresholdF`, `thresholdG`, `thresholdFVec`, `thresholdGMat`,
  `thresholdSystemMat`, `thresholdHMat`: linearized threshold policy (eq. `def:threshold`) and
  associated first-crossing vector and matrix quantities.
- `thresholdGMat_rowSum_le_one`, `isUnit_thresholdSystemMat`, `IsThresholdValueSystemSol`,
  `thresholdRowValues`, `existsUnique_thresholdRowValues`, `existsUnique_isThresholdValueSystemSol`:
  invertibility of $\mathbf{I}_K - \beta G(\mathbf{P})$ and Lemma 3 (`lemma:linearEq1`).
- `thresholdValueFn`, `thresholdPassiveTime`, `policyPassiveTime_linearThresholdPolicy_eq`,
  `policyReward_linearThresholdPolicy_eq`, `thresholdValueFn_rowBelief_eq`,
  `thresholdPassiveTime_rowBelief_eq`, `hasDerivAt_thresholdValueFn`: exact unrolling of the
  linearized threshold policy, identification with the matrix solution, and differentiation in $m$.
- `thresholdActiveValue`, `thresholdPassiveValue`, `IsRelaxedIndexable`,
  `IsMultiArmRelaxedIndexable`, `approxWhittleDenom`, `approxWhittleNum`, `approxWhittleIndex`,
  `approxWhittleDenom_eq`, `isRelaxedIndexable_iff`, `isMultiArmRelaxedIndexable_iff`,
  `approxWhittleIndex_eq_unique_subsidy`, `approxWhittleDenom_pos_of_lt_half`,
  `isRelaxedIndexable_of_lt_half`: Definition 2, Theorem 3 (`prop:relaxIdx`), and relaxed
  indexability for $\beta < 1/2$.
- `truncatedFirstCrossing`, `algWhittleIndex`, `algWhittleIndex_eq_approxWhittleIndex`,
  `whittleActiveArms`, `whittlePolicyStep`: Algorithm 1 (`alg: whittle`) with exact agreement
  under sufficient search horizon and top-$M$ arm selection properties.

## Source correspondence
- `Liu22ArXiv_v2.tex` (`arXiv:2107.11939v4`), Section 3.1–3.3
  (eqs. `def:threshold`, `eq: linearET1`–`eq: linearET2`, Lemma `lemma:linearEq1`,
  eq. `eq:equal at threshold`, Definition 2, Theorem `prop:relaxIdx`, Algorithm `alg: whittle`)
  and e-companion proofs (`proof:lmaLE`, `proof:thmRI`).

## Formalization Notes
None in this module (minor typographical corrections in eq. `eq: linearET2` and Algorithm 1
Steps 3 and 7 are aligned with eq. `eq: value function in matrix form` and Theorem 3; Lemma 3 is
proved directly via the $\ell^\infty$-contraction bound on $\beta G(\mathbf{P})$).
-/

@[expose] public section

namespace Papers.arxiv_2107_11939

open Convexity
open scoped Matrix NNReal

section LinearizedThresholdAndMatrices

variable {K : ℕ}

/-- Stationary linearized threshold policy with threshold belief $\omega_{\mathrm{thr}}$ and
immediate reward $r(\omega) = \omega B'$ (eq. `def:threshold`): activates (`true`) iff
$r(\omega) > r(\omega_{\mathrm{thr}})$, and stays passive (`false`) iff
$r(\omega) \le r(\omega_{\mathrm{thr}})$. -/
noncomputable def linearThresholdPolicy (B : Fin K → ℝ) (ω_thr : StdSimplex ℝ (Fin K)) :
    Policy K :=
  fun _ ω ↦ by
    classical
    exact decide (immediateReward B ω_thr < immediateReward B ω)

lemma linearThresholdPolicy_shift (B : Fin K → ℝ) (ω_thr : StdSimplex ℝ (Fin K)) :
    (fun s ↦ linearThresholdPolicy B ω_thr (s + 1)) = linearThresholdPolicy B ω_thr := rfl

lemma linearThresholdPolicy_eq_true_iff (B : Fin K → ℝ) (ω_thr ω : StdSimplex ℝ (Fin K))
    (t : ℕ) :
    linearThresholdPolicy B ω_thr t ω = true ↔
      immediateReward B ω_thr < immediateReward B ω := by
  classical
  simp [linearThresholdPolicy]

lemma linearThresholdPolicy_eq_false_iff (B : Fin K → ℝ) (ω_thr ω : StdSimplex ℝ (Fin K))
    (t : ℕ) :
    linearThresholdPolicy B ω_thr t ω = false ↔
      immediateReward B ω ≤ immediateReward B ω_thr := by
  classical
  simp [linearThresholdPolicy, not_lt]

/-- Discounted pre-crossing passive factor
$f(\omega_1) = \frac{1 - \beta^{L(\omega_1, \omega)}}{1 - \beta}$ under the linearized threshold
policy with threshold $\omega$. -/
noncomputable def thresholdF (P : Matrix (Fin K) (Fin K) ℝ) (B : Fin K → ℝ) (β : ℝ)
    (ω₁ ω : Fin K → ℝ) : ℝ :=
  (1 - betaPow β (firstCrossing P B ω₁ ω)) / (1 - β)

/-- Discounted first-crossing belief vector
$g(\omega_1) = \beta^{L(\omega_1, \omega)} \omega_1 \mathbf{P}^{L(\omega_1, \omega)}$ (equal to
$0$ when $L(\omega_1, \omega) = \infty$). -/
noncomputable def thresholdG (P : Matrix (Fin K) (Fin K) ℝ) (B : Fin K → ℝ) (β : ℝ)
    (ω₁ ω : Fin K → ℝ) : Fin K → ℝ :=
  match firstCrossing P B ω₁ ω with
  | (n : ℕ) => (β ^ n) • (ω₁ ᵥ* P ^ n)
  | ⊤ => 0

lemma thresholdF_of_firstCrossing_coe {P : Matrix (Fin K) (Fin K) ℝ} {B : Fin K → ℝ} {β : ℝ}
    {ω₁ ω : Fin K → ℝ} {n : ℕ} (hL : firstCrossing P B ω₁ ω = (n : ℕ∞)) :
    thresholdF P B β ω₁ ω = (1 - β ^ n) / (1 - β) := by
  simp [thresholdF, hL]

lemma thresholdF_of_firstCrossing_top {P : Matrix (Fin K) (Fin K) ℝ} {B : Fin K → ℝ} {β : ℝ}
    {ω₁ ω : Fin K → ℝ} (hL : firstCrossing P B ω₁ ω = (⊤ : ℕ∞)) :
    thresholdF P B β ω₁ ω = (1 - β)⁻¹ := by
  simp [thresholdF, hL]

lemma thresholdG_of_firstCrossing_coe {P : Matrix (Fin K) (Fin K) ℝ} {B : Fin K → ℝ} {β : ℝ}
    {ω₁ ω : Fin K → ℝ} {n : ℕ} (hL : firstCrossing P B ω₁ ω = (n : ℕ∞)) :
    thresholdG P B β ω₁ ω = (β ^ n) • (ω₁ ᵥ* P ^ n) := by
  rw [thresholdG, hL]

lemma thresholdG_of_firstCrossing_top {P : Matrix (Fin K) (Fin K) ℝ} {B : Fin K → ℝ} {β : ℝ}
    {ω₁ ω : Fin K → ℝ} (hL : firstCrossing P B ω₁ ω = (⊤ : ℕ∞)) :
    thresholdG P B β ω₁ ω = 0 := by
  rw [thresholdG, hL]
  rfl

lemma thresholdG_nonneg (P : Matrix (Fin K) (Fin K) ℝ) (hP : P ∈ Matrix.rowStochastic ℝ (Fin K))
    (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) {ω₁ : Fin K → ℝ} (hω₁ : ∀ j, 0 ≤ ω₁ j)
    (ω : Fin K → ℝ) (j : Fin K) :
    0 ≤ thresholdG P B β ω₁ ω j := by
  cases hL : firstCrossing P B ω₁ ω with
  | top => simp [thresholdG_of_firstCrossing_top hL]
  | coe n =>
      rw [thresholdG_of_firstCrossing_coe hL]
      exact mul_nonneg (pow_nonneg hβ₀ n)
        (Matrix.nonneg_vecMul_of_mem_rowStochastic (Submonoid.pow_mem _ hP n) hω₁ j)

lemma sum_thresholdG_eq_betaPow (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) (β : ℝ) {ω₁ : Fin K → ℝ}
    (hω₁ : ∑ j : Fin K, ω₁ j = 1) (ω : Fin K → ℝ) :
    ∑ j : Fin K, thresholdG P B β ω₁ ω j = betaPow β (firstCrossing P B ω₁ ω) := by
  cases hL : firstCrossing P B ω₁ ω with
  | top => simp [thresholdG_of_firstCrossing_top hL]
  | coe n =>
      rw [thresholdG_of_firstCrossing_coe hL]
      have h1 : ω₁ ⬝ᵥ (1 : Fin K → ℝ) = 1 := by simpa [dotProduct] using hω₁
      have hrow : ∑ j : Fin K, (ω₁ ᵥ* P ^ n) j = 1 := by
        simpa [dotProduct] using
          Matrix.vecMul_dotProduct_one_eq_one_rowStochastic (Submonoid.pow_mem _ hP n) h1
      simp only [Pi.smul_apply, smul_eq_mul, betaPow_coe, ← Finset.mul_sum, hrow, mul_one]

/-- Column vector $F(\mathbf{P}) = (f(p_0), \dots, f(p_{K-1}))'$ of pre-crossing passive factors
from the post-observation row beliefs $p_k$. -/
noncomputable def thresholdFVec (P : Matrix (Fin K) (Fin K) ℝ) (B : Fin K → ℝ) (β : ℝ)
    (ω : Fin K → ℝ) : Fin K → ℝ :=
  fun k ↦ thresholdF P B β (P k) ω

/-- Matrix $G(\mathbf{P})$ whose $k$-th row is $g(p_k) = \beta^{L(p_k, \omega)} p_k
\mathbf{P}^{L(p_k, \omega)}$ (or $0$ if $L(p_k, \omega) = \infty$). -/
noncomputable def thresholdGMat (P : Matrix (Fin K) (Fin K) ℝ) (B : Fin K → ℝ) (β : ℝ)
    (ω : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun k j ↦ thresholdG P B β (P k) ω j

/-- System coefficient matrix $\mathbf{I}_K - \beta G(\mathbf{P})$ of Lemma 3 (`lemma:linearEq1`).
-/
noncomputable def thresholdSystemMat (P : Matrix (Fin K) (Fin K) ℝ) (B : Fin K → ℝ) (β : ℝ)
    (ω : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  1 - β • thresholdGMat P B β ω

/-- Resolvent matrix $H(\mathbf{P}) = (\mathbf{I}_K - \beta G(\mathbf{P}))^{-1}$ appearing in
Theorem 3 (`prop:relaxIdx`). -/
noncomputable def thresholdHMat (P : Matrix (Fin K) (Fin K) ℝ) (B : Fin K → ℝ) (β : ℝ)
    (ω : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  (thresholdSystemMat P B β ω)⁻¹

@[simp]
lemma thresholdFVec_apply (P : Matrix (Fin K) (Fin K) ℝ) (B : Fin K → ℝ) (β : ℝ)
    (ω : Fin K → ℝ) (k : Fin K) :
    thresholdFVec P B β ω k = thresholdF P B β (P k) ω := rfl

@[simp]
lemma thresholdGMat_apply (P : Matrix (Fin K) (Fin K) ℝ) (B : Fin K → ℝ) (β : ℝ)
    (ω : Fin K → ℝ) (k j : Fin K) :
    thresholdGMat P B β ω k j = thresholdG P B β (P k) ω j := rfl

lemma thresholdGMat_mulVec_apply (P : Matrix (Fin K) (Fin K) ℝ) (B : Fin K → ℝ) (β : ℝ)
    (ω v : Fin K → ℝ) (k : Fin K) :
    (thresholdGMat P B β ω *ᵥ v) k = thresholdG P B β (P k) ω ⬝ᵥ v := rfl

lemma thresholdGMat_nonneg (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (ω : Fin K → ℝ) (k j : Fin K) :
    0 ≤ thresholdGMat P B β ω k j :=
  thresholdG_nonneg P hP B hβ₀ (fun _ ↦ Matrix.nonneg_of_mem_rowStochastic hP) ω j

/-- Every row of $G(\mathbf{P})$ has nonnegative entries summing to at most $1$. -/
lemma thresholdGMat_rowSum_le_one (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β ≤ 1) (ω : Fin K → ℝ) (k : Fin K) :
    ∑ j : Fin K, thresholdGMat P B β ω k j ≤ 1 := by
  have hsum := sum_thresholdG_eq_betaPow P hP B β (Matrix.sum_row_of_mem_rowStochastic hP k) ω
  simpa [thresholdGMat_apply, hsum] using betaPow_le_one hβ₀ hβ₁ (firstCrossing P B (P k) ω)

end LinearizedThresholdAndMatrices

section Lemma3AndUnrolling

variable {K : ℕ}

/-- Invertibility of $\mathbf{I}_K - \beta G(\mathbf{P})$ for every row-stochastic matrix
$\mathbf{P}$ and $0 \le \beta < 1$: since $G(\mathbf{P})$ is entrywise nonnegative with row sums at
most $1$, the operator $\beta G(\mathbf{P})$ is a strict $\ell^\infty$-contraction. -/
theorem isUnit_thresholdSystemMat (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (ω : Fin K → ℝ) :
    IsUnit (thresholdSystemMat P B β ω) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  have hzero : thresholdSystemMat P B β ω *ᵥ (u - v) = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]
  set w : Fin K → ℝ := u - v
  have hnorm : ‖w‖ ≤ β * ‖w‖ := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hβ₀ (norm_nonneg w))]
    intro k
    have hk : w k = β * (thresholdGMat P B β ω *ᵥ w) k := by
      have h0 := congrFun hzero k
      simp only [thresholdSystemMat, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
      linarith
    calc
      ‖w k‖ = |w k| := Real.norm_eq_abs _
      _ = |β * ∑ j : Fin K, thresholdGMat P B β ω k j * w j| := by
            rw [hk, Matrix.mulVec, dotProduct]
      _ = β * |∑ j : Fin K, thresholdGMat P B β ω k j * w j| := by
            rw [abs_mul, abs_of_nonneg hβ₀]
      _ ≤ β * ∑ j : Fin K, |thresholdGMat P B β ω k j * w j| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hβ₀
      _ ≤ β * ∑ j : Fin K, thresholdGMat P B β ω k j * ‖w‖ := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hβ₀
            rw [abs_mul, abs_of_nonneg (thresholdGMat_nonneg P hP B hβ₀ ω k j)]
            exact mul_le_mul_of_nonneg_left (norm_le_pi_norm w j)
              (thresholdGMat_nonneg P hP B hβ₀ ω k j)
      _ = β * ((∑ j : Fin K, thresholdGMat P B β ω k j) * ‖w‖) := by rw [← Finset.sum_mul]
      _ ≤ β * (1 * ‖w‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (thresholdGMat_rowSum_le_one P hP B hβ₀ hβ₁.le ω k)
                (norm_nonneg w)) hβ₀
      _ = β * ‖w‖ := by rw [one_mul]
  have hw0 : ‖w‖ = 0 := by nlinarith [norm_nonneg w]
  exact sub_eq_zero.mp (norm_eq_zero.mp hw0)

lemma thresholdSystemMat_mul_thresholdHMat (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (ω : Fin K → ℝ) :
    thresholdSystemMat P B β ω * thresholdHMat P B β ω = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_thresholdSystemMat P hP B hβ₀ hβ₁ ω))

lemma thresholdHMat_mul_thresholdSystemMat (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (ω : Fin K → ℝ) :
    thresholdHMat P B β ω * thresholdSystemMat P B β ω = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_thresholdSystemMat P hP B hβ₀ hβ₁ ω))

private lemma thresholdSystemMat_mulVec_eq_iff (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (ω x y : Fin K → ℝ) :
    thresholdSystemMat P B β ω *ᵥ x = y ↔ x = thresholdHMat P B β ω *ᵥ y := by
  constructor
  · intro h
    rw [← h, Matrix.mulVec_mulVec, thresholdHMat_mul_thresholdSystemMat P hP B hβ₀ hβ₁ ω,
      Matrix.one_mulVec]
  · intro h
    rw [h, Matrix.mulVec_mulVec, thresholdSystemMat_mul_thresholdHMat P hP B hβ₀ hβ₁ ω,
      Matrix.one_mulVec]

/-- Solution predicate for the $2K$-equation linear system (`eq: linearET1`–`eq: linearET2`) of
Lemma 3 (`lemma:linearEq1`), pairing row-belief values $V_p(k) = \hat{V}_{\beta, m}(p_k)$ with
first-crossing active values
$V_{\mathrm{act}}(k) = \hat{V}_{\beta, m}(\mathcal{T}^{L(p_k, \omega)}(p_k); u = 1)$ (normalized
to $0$ when $L(p_k, \omega) = \infty$, where its coefficient $\beta^\infty$ vanishes). -/
def IsThresholdValueSystemSol (P : Matrix (Fin K) (Fin K) ℝ) (B : Fin K → ℝ) (β m : ℝ)
    (ω : Fin K → ℝ) (Vp Vact : Fin K → ℝ) : Prop :=
  (∀ k : Fin K,
    Vp k = thresholdF P B β (P k) ω * m +
      betaPow β (firstCrossing P B (P k) ω) * Vact k) ∧
  (∀ k : Fin K,
    Vact k = match firstCrossing P B (P k) ω with
      | (n : ℕ) => (P k ᵥ* P ^ n) ⬝ᵥ B + β * ((P k ᵥ* P ^ n) ⬝ᵥ Vp)
      | ⊤ => 0)

/-- Closed-form solution $H(\mathbf{P})(m F(\mathbf{P}) + G(\mathbf{P}) B')$ for the vector of
row-belief values $(\hat{V}_{\beta, m}(p_0), \dots, \hat{V}_{\beta, m}(p_{K-1}))'$ in Lemma 3. -/
noncomputable def thresholdRowValues (P : Matrix (Fin K) (Fin K) ℝ) (B : Fin K → ℝ) (β m : ℝ)
    (ω : Fin K → ℝ) : Fin K → ℝ :=
  thresholdHMat P B β ω *ᵥ (m • thresholdFVec P B β ω + thresholdGMat P B β ω *ᵥ B)

private lemma thresholdRowSystem_iff_mulVec (P : Matrix (Fin K) (Fin K) ℝ) (B : Fin K → ℝ)
    (β m : ℝ) (ω Vp : Fin K → ℝ) :
    (∀ k : Fin K,
      Vp k = thresholdF P B β (P k) ω * m + thresholdG P B β (P k) ω ⬝ᵥ B +
        β * (thresholdG P B β (P k) ω ⬝ᵥ Vp)) ↔
    thresholdSystemMat P B β ω *ᵥ Vp =
      m • thresholdFVec P B β ω + thresholdGMat P B β ω *ᵥ B := by
  constructor
  · intro h
    ext k
    simp only [thresholdSystemMat, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, thresholdFVec_apply,
      thresholdGMat_mulVec_apply]
    linarith [h k]
  · intro h k
    have hk := congrFun h k
    simp only [thresholdSystemMat, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, thresholdFVec_apply,
      thresholdGMat_mulVec_apply] at hk
    linarith

lemma eq_thresholdRowValues_of_sol (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (m : ℝ) (ω Vp : Fin K → ℝ)
    (hVp : ∀ k : Fin K,
      Vp k = thresholdF P B β (P k) ω * m + thresholdG P B β (P k) ω ⬝ᵥ B +
        β * (thresholdG P B β (P k) ω ⬝ᵥ Vp)) :
    Vp = thresholdRowValues P B β m ω :=
  (thresholdSystemMat_mulVec_eq_iff P hP B hβ₀ hβ₁ ω Vp _).mp
    ((thresholdRowSystem_iff_mulVec P B β m ω Vp).mp hVp)

lemma thresholdRowValues_sol (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (m : ℝ) (ω : Fin K → ℝ) :
    ∀ k : Fin K,
      thresholdRowValues P B β m ω k =
        thresholdF P B β (P k) ω * m + thresholdG P B β (P k) ω ⬝ᵥ B +
          β * (thresholdG P B β (P k) ω ⬝ᵥ thresholdRowValues P B β m ω) :=
  (thresholdRowSystem_iff_mulVec P B β m ω _).mpr
    ((thresholdSystemMat_mulVec_eq_iff P hP B hβ₀ hβ₁ ω _ _).mpr rfl)

/-- **Lemma 3 (`lemma:linearEq1`)** (reduced row-value form): the linear system for the row-belief
values $\{\hat{V}_{\beta, m}(p_k)\}_{k=0}^{K-1}$ has a unique solution, given in closed form by
`thresholdRowValues`. -/
theorem existsUnique_thresholdRowValues (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (m : ℝ) (ω : Fin K → ℝ) :
    ∃! Vp : Fin K → ℝ, ∀ k : Fin K,
      Vp k = thresholdF P B β (P k) ω * m +
        thresholdG P B β (P k) ω ⬝ᵥ B +
        β * (thresholdG P B β (P k) ω ⬝ᵥ Vp) :=
  ⟨thresholdRowValues P B β m ω, thresholdRowValues_sol P hP B hβ₀ hβ₁ m ω,
    fun Vp hVp ↦ eq_thresholdRowValues_of_sol P hP B hβ₀ hβ₁ m ω Vp hVp⟩

/-- **Lemma 3 (`lemma:linearEq1`)** ($2K$-equation form): the coupled linear system
(`eq: linearET1`–`eq: linearET2`) has a unique solution `(Vp, Vact)`, with `Vp` given by
`thresholdRowValues`. -/
theorem existsUnique_isThresholdValueSystemSol (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (m : ℝ) (ω : Fin K → ℝ) :
    ∃! sol : (Fin K → ℝ) × (Fin K → ℝ),
      IsThresholdValueSystemSol P B β m ω sol.1 sol.2 := by
  let Vp₀ := thresholdRowValues P B β m ω
  let Vact₀ : Fin K → ℝ := fun k ↦
    match firstCrossing P B (P k) ω with
    | (n : ℕ) => (P k ᵥ* P ^ n) ⬝ᵥ B + β * ((P k ᵥ* P ^ n) ⬝ᵥ Vp₀)
    | ⊤ => 0
  have hmul : ∀ (Vp : Fin K → ℝ) (k : Fin K),
      betaPow β (firstCrossing P B (P k) ω) *
        (match firstCrossing P B (P k) ω with
          | (n : ℕ) => (P k ᵥ* P ^ n) ⬝ᵥ B + β * ((P k ᵥ* P ^ n) ⬝ᵥ Vp)
          | ⊤ => 0) =
      thresholdG P B β (P k) ω ⬝ᵥ B + β * (thresholdG P B β (P k) ω ⬝ᵥ Vp) := by
    intro Vp k
    cases hL : firstCrossing P B (P k) ω with
    | top => simp [thresholdG_of_firstCrossing_top hL]
    | coe n =>
        rw [betaPow_coe, thresholdG_of_firstCrossing_coe hL, smul_dotProduct, smul_dotProduct,
          smul_eq_mul, smul_eq_mul]
        ring
  refine ⟨(Vp₀, Vact₀), ⟨fun k ↦ ?_, fun _ ↦ rfl⟩, ?_⟩
  · simpa [Vact₀, hmul Vp₀ k, add_assoc] using thresholdRowValues_sol P hP B hβ₀ hβ₁ m ω k
  · rintro ⟨Vp, Vact⟩ ⟨h1, h2⟩
    have hVp : Vp = Vp₀ := eq_thresholdRowValues_of_sol P hP B hβ₀ hβ₁ m ω Vp fun k ↦ by
      have hk := h1 k
      rw [h2 k, hmul Vp k] at hk
      linarith
    subst hVp
    ext k
    · rfl
    · exact h2 k

/-- Expected total discounted reward $\hat{V}_{\beta, m}(\omega_1)$ starting from belief $\omega_1$
under the linearized threshold policy with threshold $\omega_{\mathrm{thr}}$. -/
noncomputable def thresholdValueFn (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) (β m : ℝ)
    (ω_thr ω₁ : StdSimplex ℝ (Fin K)) : ℝ :=
  policyReward P hP B β m (linearThresholdPolicy B ω_thr) ω₁

/-- Expected total discounted passive time $\hat{D}_\beta(\omega_1)$ starting from belief $\omega_1$
under the linearized threshold policy with threshold $\omega_{\mathrm{thr}}$
(eq. `eq: passiveTimeTh`, independent of $m$). -/
noncomputable def thresholdPassiveTime (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) (β : ℝ)
    (ω_thr ω₁ : StdSimplex ℝ (Fin K)) : ℝ :=
  policyPassiveTime P hP β (linearThresholdPolicy B ω_thr) ω₁

private lemma firstCrossing_beliefUpdate_of_succ (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ)
    (ω_thr ω₁ : StdSimplex ℝ (Fin K)) {n : ℕ}
    (hL : firstCrossing P B ω₁.weights ω_thr.weights = ((n + 1 : ℕ) : ℕ∞)) :
    firstCrossing P B (beliefUpdate P hP ω₁).weights ω_thr.weights = (n : ℕ∞) := by
  rw [firstCrossing_eq_coe_iff] at hL ⊢
  refine ⟨?_, fun k hk ↦ ?_⟩
  · simpa [beliefUpdate_weights_fun, Matrix.vecMul_vecMul, pow_succ'] using hL.1
  · simpa [beliefUpdate_weights_fun, Matrix.vecMul_vecMul, pow_succ'] using
      hL.2 (k + 1) (Nat.succ_lt_succ hk)

private lemma firstCrossing_beliefUpdate_of_top (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ)
    (ω_thr ω₁ : StdSimplex ℝ (Fin K))
    (hL : firstCrossing P B ω₁.weights ω_thr.weights = (⊤ : ℕ∞)) :
    firstCrossing P B (beliefUpdate P hP ω₁).weights ω_thr.weights = (⊤ : ℕ∞) := by
  rw [firstCrossing_eq_top_iff] at hL ⊢
  intro k
  simpa [beliefUpdate_weights_fun, Matrix.vecMul_vecMul, pow_succ'] using hL (k + 1)

private lemma linearThresholdPolicy_eq_false_of_top (P : Matrix (Fin K) (Fin K) ℝ)
    (B : Fin K → ℝ) (ω_thr ω₁ : StdSimplex ℝ (Fin K))
    (hL : firstCrossing P B ω₁.weights ω_thr.weights = (⊤ : ℕ∞)) :
    linearThresholdPolicy B ω_thr 0 ω₁ = false := by
  have h0 : immediateReward B ω₁ ≤ immediateReward B ω_thr := by
    simpa [immediateReward] using
      (firstCrossing_eq_top_iff P B ω₁.weights ω_thr.weights).mp hL 0
  exact (linearThresholdPolicy_eq_false_iff B ω_thr ω₁ 0).mpr h0

private lemma stepPassiveProb_of_top (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) (ω_thr : StdSimplex ℝ (Fin K)) :
    ∀ (t : ℕ) (ω₁ : StdSimplex ℝ (Fin K)),
      firstCrossing P B ω₁.weights ω_thr.weights = (⊤ : ℕ∞) →
      stepPassiveProb P hP (linearThresholdPolicy B ω_thr) t ω₁ = 1 := by
  intro t
  induction t with
  | zero =>
      intro ω₁ hL
      simp [stepPassiveProb, linearThresholdPolicy_eq_false_of_top P B ω_thr ω₁ hL]
  | succ t ih =>
      intro ω₁ hL
      have hact := linearThresholdPolicy_eq_false_of_top P B ω_thr ω₁ hL
      simp only [stepPassiveProb, hact, Bool.false_eq_true, ↓reduceIte, linearThresholdPolicy_shift]
      exact ih (beliefUpdate P hP ω₁) (firstCrossing_beliefUpdate_of_top P hP B ω_thr ω₁ hL)

private lemma stepActiveReward_of_top (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) (ω_thr : StdSimplex ℝ (Fin K)) :
    ∀ (t : ℕ) (ω₁ : StdSimplex ℝ (Fin K)),
      firstCrossing P B ω₁.weights ω_thr.weights = (⊤ : ℕ∞) →
      stepActiveReward P hP B (linearThresholdPolicy B ω_thr) t ω₁ = 0 := by
  intro t
  induction t with
  | zero =>
      intro ω₁ hL
      simp [stepActiveReward, linearThresholdPolicy_eq_false_of_top P B ω_thr ω₁ hL]
  | succ t ih =>
      intro ω₁ hL
      have hact := linearThresholdPolicy_eq_false_of_top P B ω_thr ω₁ hL
      simp only [stepActiveReward, hact, Bool.false_eq_true, ↓reduceIte,
        linearThresholdPolicy_shift]
      exact ih (beliefUpdate P hP ω₁) (firstCrossing_beliefUpdate_of_top P hP B ω_thr ω₁ hL)

private lemma threshold_unroll_of_coe (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (h1β : 1 - β ≠ 0)
    (ω_thr : StdSimplex ℝ (Fin K)) (c : ℝ) (f act : StdSimplex ℝ (Fin K) → ℝ)
    (hact : ∀ ω₁, immediateReward B ω_thr < immediateReward B ω₁ → f ω₁ = act ω₁)
    (hpass : ∀ ω₁, immediateReward B ω₁ ≤ immediateReward B ω_thr →
      f ω₁ = c + β * f (beliefUpdate P hP ω₁)) :
    ∀ (n : ℕ) (ω₁ : StdSimplex ℝ (Fin K)),
      firstCrossing P B ω₁.weights ω_thr.weights = (n : ℕ∞) →
      f ω₁ = c * ((1 - β ^ n) / (1 - β)) + β ^ n * act (beliefUpdatePow P hP n ω₁) := by
  intro n
  induction n with
  | zero =>
      intro ω₁ hL
      have hgt : immediateReward B ω_thr < immediateReward B ω₁ := by
        simpa [immediateReward] using
          ((firstCrossing_eq_coe_iff P B ω₁.weights ω_thr.weights 0).mp hL).1
      simp [hact ω₁ hgt]
  | succ n ih =>
      intro ω₁ hL
      have hle : immediateReward B ω₁ ≤ immediateReward B ω_thr := by
        simpa [immediateReward] using
          ((firstCrossing_eq_coe_iff P B ω₁.weights ω_thr.weights (n + 1)).mp hL).2 0
            (Nat.zero_lt_succ n)
      rw [hpass ω₁ hle, ih _ (firstCrossing_beliefUpdate_of_succ P hP B ω_thr ω₁ hL),
        ← beliefUpdatePow_succ']
      field_simp [h1β]
      ring

/-- First-crossing unrolling for expected discounted passive time under `linearThresholdPolicy`. -/
theorem policyPassiveTime_linearThresholdPolicy_eq (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (ω_thr ω₁ : StdSimplex ℝ (Fin K)) :
    thresholdPassiveTime P hP B β ω_thr ω₁ =
      thresholdF P B β ω₁.weights ω_thr.weights +
        β * (thresholdG P B β ω₁.weights ω_thr.weights ⬝ᵥ
          fun k ↦ thresholdPassiveTime P hP B β ω_thr (rowBelief P hP k)) := by
  cases hL : firstCrossing P B ω₁.weights ω_thr.weights with
  | top =>
      rw [thresholdF_of_firstCrossing_top hL, thresholdG_of_firstCrossing_top hL]
      simp only [zero_dotProduct, mul_zero, add_zero]
      unfold thresholdPassiveTime policyPassiveTime
      have hterm : (fun t : ℕ ↦
          β ^ t * stepPassiveProb P hP (linearThresholdPolicy B ω_thr) t ω₁) =
          fun t : ℕ ↦ β ^ t := by
        funext t
        rw [stepPassiveProb_of_top P hP B ω_thr t ω₁ hL, mul_one]
      rw [hterm, tsum_geometric_of_lt_one hβ₀ hβ₁]
  | coe n =>
      rw [thresholdF_of_firstCrossing_coe hL, thresholdG_of_firstCrossing_coe hL]
      have hunroll := threshold_unroll_of_coe P hP B (sub_ne_zero.mpr hβ₁.ne') ω_thr 1
        (thresholdPassiveTime P hP B β ω_thr)
        (fun ω ↦ β * ((ω.weights : Fin K → ℝ) ⬝ᵥ
          fun k ↦ thresholdPassiveTime P hP B β ω_thr (rowBelief P hP k)))
        (fun ω hgt ↦ by
          have ha := (linearThresholdPolicy_eq_true_iff B ω_thr ω 0).mpr hgt
          unfold thresholdPassiveTime
          rw [policyPassiveTime_eq P hP hβ₀ hβ₁]
          simp [ha, linearThresholdPolicy_shift, dotProduct])
        (fun ω hle ↦ by
          have ha := (linearThresholdPolicy_eq_false_iff B ω_thr ω 0).mpr hle
          unfold thresholdPassiveTime
          rw [policyPassiveTime_eq P hP hβ₀ hβ₁]
          simp [ha, linearThresholdPolicy_shift])
        n ω₁ hL
      rw [hunroll, beliefUpdatePow_weights_fun, smul_dotProduct, smul_eq_mul]
      ring

/-- First-crossing unrolling for expected discounted active reward under `linearThresholdPolicy`.
-/
lemma policyActiveReward_linearThresholdPolicy_eq (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (ω_thr ω₁ : StdSimplex ℝ (Fin K)) :
    policyActiveReward P hP B β (linearThresholdPolicy B ω_thr) ω₁ =
      thresholdG P B β ω₁.weights ω_thr.weights ⬝ᵥ B +
        β * (thresholdG P B β ω₁.weights ω_thr.weights ⬝ᵥ
          fun k ↦ policyActiveReward P hP B β (linearThresholdPolicy B ω_thr)
            (rowBelief P hP k)) := by
  cases hL : firstCrossing P B ω₁.weights ω_thr.weights with
  | top =>
      rw [thresholdG_of_firstCrossing_top hL]
      simp only [zero_dotProduct, mul_zero, add_zero]
      unfold policyActiveReward
      have hterm : (fun t : ℕ ↦
          β ^ t * stepActiveReward P hP B (linearThresholdPolicy B ω_thr) t ω₁) =
          fun _ : ℕ ↦ (0 : ℝ) := by
        funext t
        rw [stepActiveReward_of_top P hP B ω_thr t ω₁ hL, mul_zero]
      rw [hterm, tsum_zero]
  | coe n =>
      rw [thresholdG_of_firstCrossing_coe hL]
      have hunroll := threshold_unroll_of_coe P hP B (sub_ne_zero.mpr hβ₁.ne') ω_thr 0
        (policyActiveReward P hP B β (linearThresholdPolicy B ω_thr))
        (fun ω ↦ immediateReward B ω + β * ((ω.weights : Fin K → ℝ) ⬝ᵥ
          fun k ↦ policyActiveReward P hP B β (linearThresholdPolicy B ω_thr) (rowBelief P hP k)))
        (fun ω hgt ↦ by
          have ha := (linearThresholdPolicy_eq_true_iff B ω_thr ω 0).mpr hgt
          rw [policyActiveReward_eq P hP B hβ₀ hβ₁]
          simp [ha, linearThresholdPolicy_shift, dotProduct])
        (fun ω hle ↦ by
          have ha := (linearThresholdPolicy_eq_false_iff B ω_thr ω 0).mpr hle
          rw [policyActiveReward_eq P hP B hβ₀ hβ₁]
          simp [ha, linearThresholdPolicy_shift])
        n ω₁ hL
      rw [hunroll, immediateReward, beliefUpdatePow_weights_fun, smul_dotProduct, smul_dotProduct,
        smul_eq_mul, smul_eq_mul]
      ring

/-- First-crossing unrolling for expected total discounted reward $\hat{V}_{\beta, m}(\omega_1)$
under `linearThresholdPolicy` (Remark after Lemma 3). -/
theorem policyReward_linearThresholdPolicy_eq (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (m : ℝ) (ω_thr ω₁ : StdSimplex ℝ (Fin K)) :
    thresholdValueFn P hP B β m ω_thr ω₁ =
      thresholdF P B β ω₁.weights ω_thr.weights * m +
        thresholdG P B β ω₁.weights ω_thr.weights ⬝ᵥ B +
        β * (thresholdG P B β ω₁.weights ω_thr.weights ⬝ᵥ
          fun k ↦ thresholdValueFn P hP B β m ω_thr (rowBelief P hP k)) := by
  have hA := policyActiveReward_linearThresholdPolicy_eq P hP B hβ₀ hβ₁ ω_thr ω₁
  have hD := policyPassiveTime_linearThresholdPolicy_eq P hP B hβ₀ hβ₁ ω_thr ω₁
  unfold thresholdValueFn policyReward
  change policyActiveReward P hP B β (linearThresholdPolicy B ω_thr) ω₁ +
      m * thresholdPassiveTime P hP B β ω_thr ω₁ = _
  rw [hA, hD]
  have hdot :
      (thresholdG P B β ω₁.weights ω_thr.weights ⬝ᵥ
        fun k ↦ policyActiveReward P hP B β (linearThresholdPolicy B ω_thr) (rowBelief P hP k) +
          m * policyPassiveTime P hP β (linearThresholdPolicy B ω_thr) (rowBelief P hP k)) =
      (thresholdG P B β ω₁.weights ω_thr.weights ⬝ᵥ
        fun k ↦ policyActiveReward P hP B β (linearThresholdPolicy B ω_thr) (rowBelief P hP k)) +
      m * (thresholdG P B β ω₁.weights ω_thr.weights ⬝ᵥ
        fun k ↦ thresholdPassiveTime P hP B β ω_thr (rowBelief P hP k)) := by
    simp only [dotProduct, thresholdPassiveTime, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hdot]
  ring

/-- The row-belief value vector $(\hat{V}_{\beta, m}(p_0), \dots, \hat{V}_{\beta, m}(p_{K-1}))'$
equals the closed-form solution `thresholdRowValues`. -/
theorem thresholdValueFn_rowBelief_eq (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (m : ℝ) (ω_thr : StdSimplex ℝ (Fin K)) :
    (fun k ↦ thresholdValueFn P hP B β m ω_thr (rowBelief P hP k)) =
      thresholdRowValues P B β m ω_thr.weights :=
  eq_thresholdRowValues_of_sol P hP B hβ₀ hβ₁ m ω_thr.weights _ fun k ↦ by
    simpa [rowBelief_weights_fun] using
      policyReward_linearThresholdPolicy_eq P hP B hβ₀ hβ₁ m ω_thr (rowBelief P hP k)

/-- The row-belief passive-time vector $(\hat{D}_\beta(p_0), \dots, \hat{D}_\beta(p_{K-1}))'$
equals $H(\mathbf{P}) F(\mathbf{P})$. -/
theorem thresholdPassiveTime_rowBelief_eq (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (ω_thr : StdSimplex ℝ (Fin K)) :
    (fun k ↦ thresholdPassiveTime P hP B β ω_thr (rowBelief P hP k)) =
      thresholdHMat P B β ω_thr.weights *ᵥ thresholdFVec P B β ω_thr.weights := by
  refine (thresholdSystemMat_mulVec_eq_iff P hP B hβ₀ hβ₁ ω_thr.weights _ _).mp ?_
  ext k
  have hk := policyPassiveTime_linearThresholdPolicy_eq P hP B hβ₀ hβ₁ ω_thr (rowBelief P hP k)
  simp only [rowBelief_weights_fun] at hk
  simp only [thresholdSystemMat, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, thresholdFVec_apply, thresholdGMat_mulVec_apply]
  linarith

/-- The row-belief active-reward vector equals $(H(\mathbf{P}) G(\mathbf{P})) B'$. -/
lemma policyActiveReward_rowBelief_eq (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (ω_thr : StdSimplex ℝ (Fin K)) :
    (fun k ↦ policyActiveReward P hP B β (linearThresholdPolicy B ω_thr) (rowBelief P hP k)) =
      (thresholdHMat P B β ω_thr.weights * thresholdGMat P B β ω_thr.weights) *ᵥ B := by
  rw [← Matrix.mulVec_mulVec]
  refine (thresholdSystemMat_mulVec_eq_iff P hP B hβ₀ hβ₁ ω_thr.weights _ _).mp ?_
  ext k
  have hk := policyActiveReward_linearThresholdPolicy_eq P hP B hβ₀ hβ₁ ω_thr (rowBelief P hP k)
  simp only [rowBelief_weights_fun] at hk
  simp only [thresholdSystemMat, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, thresholdGMat_mulVec_apply]
  linarith

/-- For a fixed linearized threshold $\omega_{\mathrm{thr}}$, the policy value function
$m \mapsto \hat{V}_{\beta, m}(\omega_1)$ is affine in $m$ with constant derivative equal to the
discounted passive time $\hat{D}_\beta(\omega_1)$ (Remark after Lemma 3, eq. `eq: passiveTimeTh`).
-/
theorem hasDerivAt_thresholdValueFn (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) (β : ℝ)
    (ω_thr ω₁ : StdSimplex ℝ (Fin K)) (m : ℝ) :
    HasDerivAt (fun m' ↦ thresholdValueFn P hP B β m' ω_thr ω₁)
      (thresholdPassiveTime P hP B β ω_thr ω₁) m := by
  change HasDerivAt
    (fun m' ↦ policyActiveReward P hP B β (linearThresholdPolicy B ω_thr) ω₁ +
      m' * thresholdPassiveTime P hP B β ω_thr ω₁)
    (thresholdPassiveTime P hP B β ω_thr ω₁) m
  simpa using ((hasDerivAt_id m).mul_const (thresholdPassiveTime P hP B β ω_thr ω₁)).const_add
    (policyActiveReward P hP B β (linearThresholdPolicy B ω_thr) ω₁)

lemma deriv_thresholdValueFn (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) (β : ℝ)
    (ω_thr ω₁ : StdSimplex ℝ (Fin K)) (m : ℝ) :
    deriv (fun m' ↦ thresholdValueFn P hP B β m' ω_thr ω₁) m =
      thresholdPassiveTime P hP B β ω_thr ω₁ :=
  (hasDerivAt_thresholdValueFn P hP B β ω_thr ω₁ m).deriv

end Lemma3AndUnrolling

section RelaxedIndexabilityAndTheorem3

variable {K : ℕ}

/-- One-step active value $\omega B' + \beta \sum_k \omega_k \hat{V}_{\beta, m}(p_k)$ followed by
the linearized threshold policy with threshold $\omega$ (eq. `eq:equal at threshold`). -/
noncomputable def thresholdActiveValue (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) (β m : ℝ)
    (ω : StdSimplex ℝ (Fin K)) : ℝ :=
  immediateReward B ω +
    β * ∑ k : Fin K, ω.weights k * thresholdValueFn P hP B β m ω (rowBelief P hP k)

/-- One-step passive value $m + \beta \hat{V}_{\beta, m}(\mathcal{T}^1(\omega))$ followed by the
linearized threshold policy with threshold $\omega$ (eq. `eq:equal at threshold`). -/
noncomputable def thresholdPassiveValue (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) (β m : ℝ)
    (ω : StdSimplex ℝ (Fin K)) : ℝ :=
  m + β * thresholdValueFn P hP B β m ω (beliefUpdate P hP ω)

/-- **Definition 2** (single-arm): a single-armed partially observable restless bandit satisfies
*relaxed indexability* with respect to the linearized threshold policy if for every belief state
$\omega$, there exists a unique subsidy $m \in \mathbb{R}$ making active and passive one-step
actions indifferent when $\omega$ is fixed in the threshold. -/
def IsRelaxedIndexable (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) (β : ℝ) : Prop :=
  ∀ ω : StdSimplex ℝ (Fin K),
    ∃! m : ℝ, thresholdActiveValue P hP B β m ω = thresholdPassiveValue P hP B β m ω

/-- **Definition 2** (multi-arm): a restless multi-armed bandit with $N$ independent arms satisfies
*relaxed indexability* with respect to the linearized threshold policy if each arm satisfies
`IsRelaxedIndexable`. -/
def IsMultiArmRelaxedIndexable {N : ℕ} (K : Fin N → ℕ)
    (P : ∀ n : Fin N, Matrix (Fin (K n)) (Fin (K n)) ℝ)
    (hP : ∀ n : Fin N, P n ∈ Matrix.rowStochastic ℝ (Fin (K n)))
    (B : ∀ n : Fin N, Fin (K n) → ℝ) (β : ℝ) : Prop :=
  ∀ n : Fin N, IsRelaxedIndexable (P n) (hP n) (B n) β

/-- Denominator $1 + \beta f(\omega \mathbf{P}) + \beta[\beta g(\omega \mathbf{P}) - \omega]
H(\mathbf{P}) F(\mathbf{P})$ of the approximate Whittle index formula
(eq. `eq: Approximated Whittle`). -/
noncomputable def approxWhittleDenom (P : Matrix (Fin K) (Fin K) ℝ) (B : Fin K → ℝ) (β : ℝ)
    (ω : Fin K → ℝ) : ℝ :=
  1 + β * thresholdF P B β (ω ᵥ* P) ω +
    β * ((β • thresholdG P B β (ω ᵥ* P) ω - ω) ⬝ᵥ
      (thresholdHMat P B β ω *ᵥ thresholdFVec P B β ω))

/-- Numerator $\omega B' - \beta g(\omega \mathbf{P})[\mathbf{I}_K + \beta H(\mathbf{P})
G(\mathbf{P})] B' + \beta \omega H(\mathbf{P}) G(\mathbf{P}) B'$ of the approximate Whittle index
formula (eq. `eq: Approximated Whittle`). -/
noncomputable def approxWhittleNum (P : Matrix (Fin K) (Fin K) ℝ) (B : Fin K → ℝ) (β : ℝ)
    (ω : Fin K → ℝ) : ℝ :=
  ω ⬝ᵥ B -
    β * (thresholdG P B β (ω ᵥ* P) ω ⬝ᵥ
      ((1 + β • (thresholdHMat P B β ω * thresholdGMat P B β ω)) *ᵥ B)) +
    β * (ω ⬝ᵥ ((thresholdHMat P B β ω * thresholdGMat P B β ω) *ᵥ B))

/-- Closed-form approximate Whittle index $\hat{W}(\omega)$ of Theorem 3
(eq. `eq: Approximated Whittle`). -/
noncomputable def approxWhittleIndex (P : Matrix (Fin K) (Fin K) ℝ) (B : Fin K → ℝ) (β : ℝ)
    (ω : Fin K → ℝ) : ℝ :=
  approxWhittleNum P B β ω / approxWhittleDenom P B β ω

/-- Exact identification of `approxWhittleDenom` with the passive-time slope difference
$(1 + \beta \hat{D}_\beta(\mathcal{T}^1(\omega))) -
\beta \sum_k \omega_k \hat{D}_\beta(p_k)$. -/
theorem approxWhittleDenom_eq (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (ω : StdSimplex ℝ (Fin K)) :
    approxWhittleDenom P B β ω.weights =
      (1 + β * thresholdPassiveTime P hP B β ω (beliefUpdate P hP ω)) -
        β * ∑ k : Fin K, ω.weights k * thresholdPassiveTime P hP B β ω (rowBelief P hP k) := by
  have hDrow := thresholdPassiveTime_rowBelief_eq P hP B hβ₀ hβ₁ ω
  have hDupd := policyPassiveTime_linearThresholdPolicy_eq P hP B hβ₀ hβ₁ ω (beliefUpdate P hP ω)
  rw [beliefUpdate_weights_fun, hDrow] at hDupd
  have hsum :
      (∑ k : Fin K, ω.weights k * thresholdPassiveTime P hP B β ω (rowBelief P hP k)) =
        (ω.weights : Fin K → ℝ) ⬝ᵥ
          (thresholdHMat P B β ω.weights *ᵥ thresholdFVec P B β ω.weights) := by
    simpa [dotProduct] using congrArg (fun v : Fin K → ℝ ↦ (ω.weights : Fin K → ℝ) ⬝ᵥ v) hDrow
  rw [hDupd, hsum, approxWhittleDenom, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

/-- Affine decomposition of the active-minus-passive threshold gap in the subsidy $m$. -/
lemma thresholdActiveValue_sub_thresholdPassiveValue (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (m : ℝ) (ω : StdSimplex ℝ (Fin K)) :
    thresholdActiveValue P hP B β m ω - thresholdPassiveValue P hP B β m ω =
      approxWhittleNum P B β ω.weights - m * approxWhittleDenom P B β ω.weights := by
  have hArow := policyActiveReward_rowBelief_eq P hP B hβ₀ hβ₁ ω
  have hAupd :=
    policyActiveReward_linearThresholdPolicy_eq P hP B hβ₀ hβ₁ ω (beliefUpdate P hP ω)
  rw [beliefUpdate_weights_fun, hArow] at hAupd
  have hAupd' :
      policyActiveReward P hP B β (linearThresholdPolicy B ω) (beliefUpdate P hP ω) =
        thresholdG P B β ((ω.weights : Fin K → ℝ) ᵥ* P) ω.weights ⬝ᵥ
          ((1 + β • (thresholdHMat P B β ω.weights * thresholdGMat P B β ω.weights)) *ᵥ B) := by
    rw [hAupd, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
  have hactA :
      (∑ k : Fin K, ω.weights k *
        policyActiveReward P hP B β (linearThresholdPolicy B ω) (rowBelief P hP k)) =
      (ω.weights : Fin K → ℝ) ⬝ᵥ
        ((thresholdHMat P B β ω.weights * thresholdGMat P B β ω.weights) *ᵥ B) := by
    simpa [dotProduct] using congrArg (fun v : Fin K → ℝ ↦ (ω.weights : Fin K → ℝ) ⬝ᵥ v) hArow
  have hactSplit :
      (∑ k : Fin K, ω.weights k * thresholdValueFn P hP B β m ω (rowBelief P hP k)) =
      (∑ k : Fin K, ω.weights k *
        policyActiveReward P hP B β (linearThresholdPolicy B ω) (rowBelief P hP k)) +
      m * (∑ k : Fin K, ω.weights k * thresholdPassiveTime P hP B β ω (rowBelief P hP k)) := by
    simp only [thresholdValueFn, policyReward, thresholdPassiveTime, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [thresholdActiveValue, thresholdPassiveValue, hactSplit, hactA, thresholdValueFn, policyReward,
    hAupd', approxWhittleNum, approxWhittleDenom_eq P hP B hβ₀ hβ₁ ω]
  change (ω.weights : Fin K → ℝ) ⬝ᵥ B + _ - _ = _
  unfold thresholdPassiveTime
  ring

private lemma existsUnique_affine_eq_iff (a b : ℝ) :
    (∃! m : ℝ, a - m * b = 0) ↔ b ≠ 0 := by
  constructor
  · rintro ⟨m, hm, huniq⟩ hb
    subst hb
    have ha : a = 0 := by linarith
    have h0 : (0 : ℝ) = m := huniq 0 (by simp [ha])
    have h1 : (1 : ℝ) = m := huniq 1 (by simp [ha])
    linarith
  · intro hb
    refine ⟨a / b, by field_simp [hb]; ring, fun m hm ↦ ?_⟩
    exact (eq_div_iff hb).mpr (by linarith)

/-- **Theorem 3 (`prop:relaxIdx`)**, Part 1 (eq. `eq: relaxedIdxIff`): a single-armed bandit is
relaxed indexable under the linearized threshold policy if and only if the active and passive
expected discounted passive times have distinct slopes in $m$ at every belief state $\omega$. -/
theorem isRelaxedIndexable_iff (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) :
    IsRelaxedIndexable P hP B β ↔
      ∀ ω : StdSimplex ℝ (Fin K),
        β * ∑ k : Fin K, ω.weights k * thresholdPassiveTime P hP B β ω (rowBelief P hP k) ≠
          1 + β * thresholdPassiveTime P hP B β ω (beliefUpdate P hP ω) := by
  unfold IsRelaxedIndexable
  refine forall_congr' fun ω ↦ ?_
  have hiff :
      (∃! m : ℝ, thresholdActiveValue P hP B β m ω = thresholdPassiveValue P hP B β m ω) ↔
        approxWhittleDenom P B β ω.weights ≠ 0 := by
    have hsub : ∀ m : ℝ,
        (thresholdActiveValue P hP B β m ω = thresholdPassiveValue P hP B β m ω) ↔
          approxWhittleNum P B β ω.weights - m * approxWhittleDenom P B β ω.weights = 0 := by
      intro m
      rw [← sub_eq_zero, thresholdActiveValue_sub_thresholdPassiveValue P hP B hβ₀ hβ₁ m ω]
    simp_rw [hsub]
    exact existsUnique_affine_eq_iff _ _
  rw [hiff, approxWhittleDenom_eq P hP B hβ₀ hβ₁ ω, sub_ne_zero]
  exact ne_comm

/-- Equivalent form of Theorem 3 (`prop:relaxIdx`): relaxed indexability holds iff the denominator
of `approxWhittleIndex` is nonvanishing on the belief simplex. -/
lemma isRelaxedIndexable_iff_denom_ne_zero (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) :
    IsRelaxedIndexable P hP B β ↔
      ∀ ω : StdSimplex ℝ (Fin K), approxWhittleDenom P B β ω.weights ≠ 0 := by
  rw [isRelaxedIndexable_iff P hP B hβ₀ hβ₁]
  refine forall_congr' fun ω ↦ ?_
  rw [approxWhittleDenom_eq P hP B hβ₀ hβ₁ ω, sub_ne_zero]
  exact ne_comm

/-- Multi-arm form of Theorem 3 (`prop:relaxIdx`). -/
theorem isMultiArmRelaxedIndexable_iff {N : ℕ} (K : Fin N → ℕ)
    (P : ∀ n : Fin N, Matrix (Fin (K n)) (Fin (K n)) ℝ)
    (hP : ∀ n : Fin N, P n ∈ Matrix.rowStochastic ℝ (Fin (K n)))
    (B : ∀ n : Fin N, Fin (K n) → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    IsMultiArmRelaxedIndexable K P hP B β ↔
      ∀ (n : Fin N) (ω : StdSimplex ℝ (Fin (K n))),
        β * ∑ k : Fin (K n),
            ω.weights k * thresholdPassiveTime (P n) (hP n) (B n) β ω (rowBelief (P n) (hP n) k) ≠
          1 + β * thresholdPassiveTime (P n) (hP n) (B n) β ω (beliefUpdate (P n) (hP n) ω) :=
  forall_congr' fun n ↦ isRelaxedIndexable_iff (P n) (hP n) (B n) hβ₀ hβ₁

/-- **Theorem 3 (`prop:relaxIdx`)**, Part 2 (eq. `eq: Approximated Whittle`): whenever the
denominator `approxWhittleDenom` is nonzero at $\omega$, `approxWhittleIndex P B β ω.weights` is
the unique subsidy making active and passive actions indifferent at threshold $\omega$. -/
theorem approxWhittleIndex_eq_unique_subsidy (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (ω : StdSimplex ℝ (Fin K))
    (hden : approxWhittleDenom P B β ω.weights ≠ 0) :
    thresholdActiveValue P hP B β (approxWhittleIndex P B β ω.weights) ω =
        thresholdPassiveValue P hP B β (approxWhittleIndex P B β ω.weights) ω ∧
      ∀ m : ℝ, thresholdActiveValue P hP B β m ω = thresholdPassiveValue P hP B β m ω →
        m = approxWhittleIndex P B β ω.weights := by
  have heq : ∀ m : ℝ,
      thresholdActiveValue P hP B β m ω = thresholdPassiveValue P hP B β m ω ↔
        m * approxWhittleDenom P B β ω.weights = approxWhittleNum P B β ω.weights := by
    intro m
    rw [← sub_eq_zero, thresholdActiveValue_sub_thresholdPassiveValue P hP B hβ₀ hβ₁ m ω,
      sub_eq_zero, eq_comm]
  constructor
  · rw [heq, approxWhittleIndex, div_mul_cancel₀ _ hden]
  · intro m hm
    exact (eq_div_iff hden).mpr ((heq m).mp hm)

/-- Under `IsRelaxedIndexable`, `approxWhittleIndex` uniquely solves the threshold indifference
equation at every belief state $\omega$. -/
lemma approxWhittleIndex_of_isRelaxedIndexable (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (hidx : IsRelaxedIndexable P hP B β) (ω : StdSimplex ℝ (Fin K)) :
    thresholdActiveValue P hP B β (approxWhittleIndex P B β ω.weights) ω =
        thresholdPassiveValue P hP B β (approxWhittleIndex P B β ω.weights) ω ∧
      ∀ m : ℝ, thresholdActiveValue P hP B β m ω = thresholdPassiveValue P hP B β m ω →
        m = approxWhittleIndex P B β ω.weights :=
  approxWhittleIndex_eq_unique_subsidy P hP B hβ₀ hβ₁ ω
    ((isRelaxedIndexable_iff_denom_ne_zero P hP B hβ₀ hβ₁).mp hidx ω)

/-- For $0 \le \beta < 1/2$, the approximate Whittle index denominator is strictly positive at
every belief state $\omega$, since $\beta \sum_k \omega_k \hat{D}_\beta(p_k) \le
\frac{\beta}{1 - \beta} < 1 \le 1 + \beta \hat{D}_\beta(\mathcal{T}^1(\omega))$. -/
theorem approxWhittleDenom_pos_of_lt_half (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβhalf : β < 1 / 2) (ω : StdSimplex ℝ (Fin K)) :
    0 < approxWhittleDenom P B β ω.weights := by
  have hβ₁ : β < 1 := by linarith
  rw [approxWhittleDenom_eq P hP B hβ₀ hβ₁ ω]
  have hD0 : 0 ≤ thresholdPassiveTime P hP B β ω (beliefUpdate P hP ω) :=
    policyPassiveTime_nonneg P hP hβ₀ _ _
  have hsum :
      ∑ k : Fin K, ω.weights k * thresholdPassiveTime P hP B β ω (rowBelief P hP k) ≤
        (1 - β)⁻¹ := by
    calc
      ∑ k : Fin K, ω.weights k * thresholdPassiveTime P hP B β ω (rowBelief P hP k)
        ≤ ∑ k : Fin K, ω.weights k * (1 - β)⁻¹ :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
              (policyPassiveTime_le P hP hβ₀ hβ₁ _ _) (ω.weights_nonneg k)
      _ = (1 - β)⁻¹ := by rw [← Finset.sum_mul, ω.total_of_fintype, one_mul]
  have h1βpos : 0 < 1 - β := by linarith
  have hfrac : β * (1 - β)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one h1βpos]
    linarith
  have hmul :
      β * ∑ k : Fin K, ω.weights k * thresholdPassiveTime P hP B β ω (rowBelief P hP k) ≤
        β * (1 - β)⁻¹ := mul_le_mul_of_nonneg_left hsum hβ₀
  have hnonneg : 0 ≤ β * thresholdPassiveTime P hP B β ω (beliefUpdate P hP ω) :=
    mul_nonneg hβ₀ hD0
  linarith

/-- Every single-armed partially observable restless bandit is relaxed indexable under the
linearized threshold policy whenever $0 \le \beta < 1/2$. -/
theorem isRelaxedIndexable_of_lt_half (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβhalf : β < 1 / 2) :
    IsRelaxedIndexable P hP B β :=
  (isRelaxedIndexable_iff_denom_ne_zero P hP B hβ₀ (by linarith)).mpr fun ω ↦
    (approxWhittleDenom_pos_of_lt_half P hP B hβ₀ hβhalf ω).ne'

end RelaxedIndexabilityAndTheorem3

section Algorithm1

variable {K : ℕ}

/-- Bounded first-crossing time search in $\{0, \dots, l_{\max}\}$ (Algorithm 1, Steps 3–4),
returning the least $k \le l_{\max}$ with $\omega_1 \mathbf{P}^k B' > \omega B'$, or $\top$ if
no such $k$ exists. -/
noncomputable def truncatedFirstCrossing (l_max : ℕ) (P : Matrix (Fin K) (Fin K) ℝ)
    (B : Fin K → ℝ) (ω₁ ω : Fin K → ℝ) : ℕ∞ := by
  classical
  exact if h : ∃ k : ℕ, k ≤ l_max ∧ ω ⬝ᵥ B < (ω₁ ᵥ* P ^ k) ⬝ᵥ B then
    (Nat.find h : ℕ∞)
  else
    (⊤ : ℕ∞)

lemma truncatedFirstCrossing_eq_firstCrossing (l_max : ℕ) (P : Matrix (Fin K) (Fin K) ℝ)
    (B : Fin K → ℝ) (ω₁ ω : Fin K → ℝ)
    (hbnd : ∀ n : ℕ, firstCrossing P B ω₁ ω = (n : ℕ∞) → n ≤ l_max) :
    truncatedFirstCrossing l_max P B ω₁ ω = firstCrossing P B ω₁ ω := by
  classical
  cases hL : firstCrossing P B ω₁ ω with
  | top =>
      have hall := (firstCrossing_eq_top_iff P B ω₁ ω).mp hL
      unfold truncatedFirstCrossing
      split_ifs with hex
      · rcases hex with ⟨k, _, hk⟩
        exact absurd hk (not_lt.mpr (hall k))
      · rfl
  | coe n =>
      have hn : n ≤ l_max := hbnd n hL
      obtain ⟨hgt, hle⟩ := (firstCrossing_eq_coe_iff P B ω₁ ω n).mp hL
      unfold truncatedFirstCrossing
      split_ifs with hex
      · have hfind : Nat.find hex = n :=
          le_antisymm (Nat.find_min' hex ⟨hn, hgt⟩)
            (not_lt.mp fun hlt ↦ not_le.mpr (Nat.find_spec hex).2 (hle _ hlt))
        exact_mod_cast hfind
      · exact absurd ⟨n, hn, hgt⟩ hex

/-- Truncated pre-crossing factor $f(\omega_1)$ used in Algorithm 1 (Steps 5 and 9). -/
noncomputable def algThresholdF (l_max : ℕ) (P : Matrix (Fin K) (Fin K) ℝ) (B : Fin K → ℝ)
    (β : ℝ) (ω₁ ω : Fin K → ℝ) : ℝ :=
  (1 - betaPow β (truncatedFirstCrossing l_max P B ω₁ ω)) / (1 - β)

/-- Truncated first-crossing belief vector $g(\omega_1)$ used in Algorithm 1 (Steps 7 and 10). -/
noncomputable def algThresholdG (l_max : ℕ) (P : Matrix (Fin K) (Fin K) ℝ) (B : Fin K → ℝ)
    (β : ℝ) (ω₁ ω : Fin K → ℝ) : Fin K → ℝ :=
  match truncatedFirstCrossing l_max P B ω₁ ω with
  | (n : ℕ) => (β ^ n) • (ω₁ ᵥ* P ^ n)
  | ⊤ => 0

/-- Denominator $A$ computed in Step 11 of Algorithm 1 (`alg: whittle`). -/
noncomputable def algWhittleDenom (l_max : ℕ) (P : Matrix (Fin K) (Fin K) ℝ) (B : Fin K → ℝ)
    (β : ℝ) (ω : Fin K → ℝ) : ℝ :=
  let F : Fin K → ℝ := fun k ↦ algThresholdF l_max P B β (P k) ω
  let G : Matrix (Fin K) (Fin K) ℝ := Matrix.of fun k j ↦ algThresholdG l_max P B β (P k) ω j
  let H : Matrix (Fin K) (Fin K) ℝ := (1 - β • G)⁻¹
  1 + β * algThresholdF l_max P B β (ω ᵥ* P) ω +
    β * ((β • algThresholdG l_max P B β (ω ᵥ* P) ω - ω) ⬝ᵥ (H *ᵥ F))

/-- Numerator of Step 13 of Algorithm 1 (`alg: whittle`). -/
noncomputable def algWhittleNum (l_max : ℕ) (P : Matrix (Fin K) (Fin K) ℝ) (B : Fin K → ℝ)
    (β : ℝ) (ω : Fin K → ℝ) : ℝ :=
  let G : Matrix (Fin K) (Fin K) ℝ := Matrix.of fun k j ↦ algThresholdG l_max P B β (P k) ω j
  let H : Matrix (Fin K) (Fin K) ℝ := (1 - β • G)⁻¹
  ω ⬝ᵥ B -
    β * (algThresholdG l_max P B β (ω ᵥ* P) ω ⬝ᵥ ((1 + β • (H * G)) *ᵥ B)) +
    β * (ω ⬝ᵥ ((H * G) *ᵥ B))

/-- Approximate Whittle index computed by Algorithm 1 (Steps 3–13): returns the immediate reward
$\omega B'$ when the truncated denominator $A$ vanishes, and the ratio `algWhittleNum / A`
otherwise. -/
noncomputable def algWhittleIndex (l_max : ℕ) (P : Matrix (Fin K) (Fin K) ℝ) (B : Fin K → ℝ)
    (β : ℝ) (ω : Fin K → ℝ) : ℝ :=
  let A := algWhittleDenom l_max P B β ω
  if A = 0 then ω ⬝ᵥ B else algWhittleNum l_max P B β ω / A

/-- Exactness of Algorithm 1: whenever every finite first-crossing time from $\omega \mathbf{P}$
and from the rows $p_k$ ($k \in \mathrm{Fin}\ K$) is at most $l_{\max}$ and
`approxWhittleDenom P B β ω ≠ 0`, `algWhittleIndex` coincides with `approxWhittleIndex`. -/
theorem algWhittleIndex_eq_approxWhittleIndex (l_max : ℕ) (P : Matrix (Fin K) (Fin K) ℝ)
    (B : Fin K → ℝ) (β : ℝ) (ω : Fin K → ℝ)
    (hω : ∀ n : ℕ, firstCrossing P B (ω ᵥ* P) ω = (n : ℕ∞) → n ≤ l_max)
    (hrow : ∀ k : Fin K, ∀ n : ℕ, firstCrossing P B (P k) ω = (n : ℕ∞) → n ≤ l_max)
    (hden : approxWhittleDenom P B β ω ≠ 0) :
    algWhittleIndex l_max P B β ω = approxWhittleIndex P B β ω := by
  have hLω := truncatedFirstCrossing_eq_firstCrossing l_max P B (ω ᵥ* P) ω hω
  have hLrow : ∀ k : Fin K, truncatedFirstCrossing l_max P B (P k) ω = firstCrossing P B (P k) ω :=
    fun k ↦ truncatedFirstCrossing_eq_firstCrossing l_max P B (P k) ω (hrow k)
  have hFω : algThresholdF l_max P B β (ω ᵥ* P) ω = thresholdF P B β (ω ᵥ* P) ω := by
    simp [algThresholdF, thresholdF, hLω]
  have hGω : algThresholdG l_max P B β (ω ᵥ* P) ω = thresholdG P B β (ω ᵥ* P) ω := by
    simp [algThresholdG, thresholdG, hLω]
  have hFrow : (fun k ↦ algThresholdF l_max P B β (P k) ω) = thresholdFVec P B β ω := by
    funext k
    simp [algThresholdF, thresholdFVec, thresholdF, hLrow k]
  have hGrow : (Matrix.of fun k j ↦ algThresholdG l_max P B β (P k) ω j) =
      thresholdGMat P B β ω := by
    ext k j
    simp [algThresholdG, thresholdGMat, thresholdG, hLrow k]
  have hDenEq : algWhittleDenom l_max P B β ω = approxWhittleDenom P B β ω := by
    simp [algWhittleDenom, approxWhittleDenom, thresholdHMat, thresholdSystemMat,
      hFω, hGω, hFrow, hGrow]
  have hNumEq : algWhittleNum l_max P B β ω = approxWhittleNum P B β ω := by
    simp [algWhittleNum, approxWhittleNum, thresholdHMat, thresholdSystemMat, hGω, hGrow]
  simp [algWhittleIndex, approxWhittleIndex, hDenEq, hNumEq, hden]

/-- Strict priority order among arms under index vector `scores`: arm `j` outranks arm `n` iff it
has strictly larger score, or equal score with smaller arm index. -/
def armOutranks {N : ℕ} (scores : Fin N → ℝ) (j n : Fin N) : Prop :=
  scores n < scores j ∨ (scores n = scores j ∧ j.val < n.val)

private lemma armOutranks_irrefl {N : ℕ} (scores : Fin N → ℝ) (n : Fin N) :
    ¬ armOutranks scores n n := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

private lemma armOutranks_trans {N : ℕ} (scores : Fin N → ℝ) {a b c : Fin N}
    (hab : armOutranks scores a b) (hbc : armOutranks scores b c) :
    armOutranks scores a c := by
  rcases hab with h1 | ⟨heq1, hlt1⟩ <;> rcases hbc with h2 | ⟨heq2, hlt2⟩
  · exact Or.inl (h2.trans h1)
  · exact Or.inl (heq2 ▸ h1)
  · exact Or.inl (heq1 ▸ h2)
  · exact Or.inr ⟨heq2.trans heq1, hlt1.trans hlt2⟩

private lemma armOutranks_trichotomous {N : ℕ} (scores : Fin N → ℝ) {a b : Fin N} (hab : a ≠ b) :
    armOutranks scores a b ∨ armOutranks scores b a := by
  rcases lt_trichotomy (scores a) (scores b) with hlt | heq | hgt
  · exact Or.inr (Or.inl hlt)
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hval | hval
    · exact Or.inl (Or.inr ⟨heq.symm, hval⟩)
    · exact Or.inr (Or.inr ⟨heq, hval⟩)
  · exact Or.inl (Or.inl hgt)

/-- Zero-based descending rank of arm `n` under `scores` (smaller arm index breaks ties). -/
noncomputable def armRank {N : ℕ} (scores : Fin N → ℝ) (n : Fin N) : ℕ := by
  classical
  exact (Finset.univ.filter fun j : Fin N ↦ armOutranks scores j n).card

private lemma armRank_lt_of_outranks {N : ℕ} (scores : Fin N → ℝ) {a b : Fin N}
    (hab : armOutranks scores a b) : armRank scores a < armRank scores b := by
  classical
  unfold armRank
  refine Finset.card_lt_card ⟨fun j hj ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact armOutranks_trans scores hj hab
  · have ha' := hsub (by simp [hab] : a ∈ Finset.univ.filter fun j ↦ armOutranks scores j b)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha'
    exact armOutranks_irrefl scores a ha'

private lemma armRank_injective {N : ℕ} (scores : Fin N → ℝ) :
    Function.Injective (armRank scores) := by
  intro a b hab
  by_contra hne
  rcases armOutranks_trichotomous scores hne with h | h
  · exact (armRank_lt_of_outranks scores h).ne hab
  · exact (armRank_lt_of_outranks scores h).ne hab.symm

private lemma armRank_lt {N : ℕ} (scores : Fin N → ℝ) (n : Fin N) :
    armRank scores n < N := by
  classical
  unfold armRank
  have hss : (Finset.univ.filter fun j : Fin N ↦ armOutranks scores j n) ⊂ Finset.univ := by
    refine ⟨Finset.filter_subset _ _, fun hsub ↦ ?_⟩
    have hn := hsub (Finset.mem_univ n)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
    exact armOutranks_irrefl scores n hn
  simpa using Finset.card_lt_card hss

/-- Set of top-$M$ arms selected for activation at one time slot of Algorithm 1 (Step 15) based on
`algWhittleIndex` (breaking ties deterministically by smaller arm index). -/
noncomputable def whittleActiveArms {N : ℕ} (K : Fin N → ℕ) (M l_max : ℕ)
    (P : ∀ n : Fin N, Matrix (Fin (K n)) (Fin (K n)) ℝ)
    (B : ∀ n : Fin N, Fin (K n) → ℝ) (β : ℝ)
    (ω : ∀ n : Fin N, StdSimplex ℝ (Fin (K n))) : Finset (Fin N) :=
  Finset.univ.filter fun n : Fin N ↦
    armRank (fun i ↦ algWhittleIndex l_max (P i) (B i) β (ω i).weights) n < M

/-- `whittleActiveArms` selects exactly $\min(M, N)$ arms. -/
theorem whittleActiveArms_card {N : ℕ} (K : Fin N → ℕ) (M l_max : ℕ)
    (P : ∀ n : Fin N, Matrix (Fin (K n)) (Fin (K n)) ℝ)
    (B : ∀ n : Fin N, Fin (K n) → ℝ) (β : ℝ)
    (ω : ∀ n : Fin N, StdSimplex ℝ (Fin (K n))) :
    (whittleActiveArms K M l_max P B β ω).card = min M N := by
  classical
  set scores : Fin N → ℝ := fun i ↦ algWhittleIndex l_max (P i) (B i) β (ω i).weights
  have himg : Finset.univ.image (armRank scores) = Finset.range N := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · rcases Finset.mem_image.mp hx with ⟨n, _, rfl⟩
      exact Finset.mem_range.mpr (armRank_lt scores n)
    · rw [Finset.card_image_of_injective _ (armRank_injective scores), Finset.card_fin,
        Finset.card_range]
  have hfilt : (whittleActiveArms K M l_max P B β ω).image (armRank scores) =
      Finset.range (min M N) := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
      simp only [whittleActiveArms, Finset.mem_filter, Finset.mem_univ, true_and] at hn
      exact Finset.mem_range.mpr (lt_min hn (armRank_lt scores n))
    · intro hx
      have hx' := Finset.mem_range.mp hx
      have hxN : x ∈ Finset.univ.image (armRank scores) := by
        rw [himg]
        exact Finset.mem_range.mpr (lt_of_lt_of_le hx' (min_le_right M N))
      rcases Finset.mem_image.mp hxN with ⟨n, _, rfl⟩
      refine Finset.mem_image.mpr ⟨n, ?_, rfl⟩
      simp only [whittleActiveArms, Finset.mem_filter, Finset.mem_univ, true_and]
      exact lt_of_lt_of_le hx' (min_le_left M N)
  rw [← Finset.card_image_of_injective (whittleActiveArms K M l_max P B β ω)
    (armRank_injective scores), hfilt, Finset.card_range]

/-- Every arm selected by `whittleActiveArms` has approximate Whittle index at least as large as
every unselected arm (Algorithm 1, Step 15). -/
theorem whittleActiveArms_ge_of_not_mem {N : ℕ} (K : Fin N → ℕ) (M l_max : ℕ)
    (P : ∀ n : Fin N, Matrix (Fin (K n)) (Fin (K n)) ℝ)
    (B : ∀ n : Fin N, Fin (K n) → ℝ) (β : ℝ)
    (ω : ∀ n : Fin N, StdSimplex ℝ (Fin (K n)))
    {a b : Fin N} (ha : a ∈ whittleActiveArms K M l_max P B β ω)
    (hb : b ∉ whittleActiveArms K M l_max P B β ω) :
    algWhittleIndex l_max (P b) (B b) β (ω b).weights ≤
      algWhittleIndex l_max (P a) (B a) β (ω a).weights := by
  simp only [whittleActiveArms, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha hb
  by_contra hlt
  have hba : armOutranks (fun i ↦ algWhittleIndex l_max (P i) (B i) β (ω i).weights) b a :=
    Or.inl (not_le.mp hlt)
  have hrank := armRank_lt_of_outranks _ hba
  omega

/-- Single-slot multi-arm belief evolution step of Algorithm 1 (Steps 15–22): activates the top-$M$
arms in `whittleActiveArms`, resetting each active arm `n` to the row belief `rowBelief` of its
observed state `obs n` and updating each passive arm via `beliefUpdate`. -/
noncomputable def whittlePolicyStep {N : ℕ} (K : Fin N → ℕ) (M l_max : ℕ)
    (P : ∀ n : Fin N, Matrix (Fin (K n)) (Fin (K n)) ℝ)
    (hP : ∀ n : Fin N, P n ∈ Matrix.rowStochastic ℝ (Fin (K n)))
    (B : ∀ n : Fin N, Fin (K n) → ℝ) (β : ℝ)
    (ω : ∀ n : Fin N, StdSimplex ℝ (Fin (K n)))
    (obs : ∀ n : Fin N, Fin (K n)) :
    ∀ n : Fin N, StdSimplex ℝ (Fin (K n)) :=
  fun n ↦
    if n ∈ whittleActiveArms K M l_max P B β ω then
      rowBelief (P n) (hP n) (obs n)
    else
      beliefUpdate (P n) (hP n) (ω n)

lemma whittlePolicyStep_of_mem {N : ℕ} (K : Fin N → ℕ) (M l_max : ℕ)
    (P : ∀ n : Fin N, Matrix (Fin (K n)) (Fin (K n)) ℝ)
    (hP : ∀ n : Fin N, P n ∈ Matrix.rowStochastic ℝ (Fin (K n)))
    (B : ∀ n : Fin N, Fin (K n) → ℝ) (β : ℝ)
    (ω : ∀ n : Fin N, StdSimplex ℝ (Fin (K n))) (obs : ∀ n : Fin N, Fin (K n))
    {n : Fin N} (hn : n ∈ whittleActiveArms K M l_max P B β ω) :
    whittlePolicyStep K M l_max P hP B β ω obs n = rowBelief (P n) (hP n) (obs n) := by
  simp [whittlePolicyStep, hn]

lemma whittlePolicyStep_of_not_mem {N : ℕ} (K : Fin N → ℕ) (M l_max : ℕ)
    (P : ∀ n : Fin N, Matrix (Fin (K n)) (Fin (K n)) ℝ)
    (hP : ∀ n : Fin N, P n ∈ Matrix.rowStochastic ℝ (Fin (K n)))
    (B : ∀ n : Fin N, Fin (K n) → ℝ) (β : ℝ)
    (ω : ∀ n : Fin N, StdSimplex ℝ (Fin (K n))) (obs : ∀ n : Fin N, Fin (K n))
    {n : Fin N} (hn : n ∉ whittleActiveArms K M l_max P B β ω) :
    whittlePolicyStep K M l_max P hP B β ω obs n = beliefUpdate (P n) (hP n) (ω n) := by
  simp [whittlePolicyStep, hn]

end Algorithm1

end Papers.arxiv_2107_11939
