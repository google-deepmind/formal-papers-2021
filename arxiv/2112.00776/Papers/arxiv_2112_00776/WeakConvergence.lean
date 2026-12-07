module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamed Sadeghi, Sebastian Banert, Pontus
   Giselsson, "Forward--Backward Splitting with Deviations for Monotone Inclusions",
   arXiv:2112.00776 (v2), https://arxiv.org/abs/2112.00776. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00776.Algorithm

import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Graph Residual, Lyapunov Inequality, and Weak Convergence

This module formalizes Section 4 (Lemma 1, Lemma 2, and Theorem 1) of
*Forward--Backward Splitting with Deviations for Monotone Inclusions* (`arXiv:2112.00776v2`)
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2112_00776.residualDelta`,
  `Papers.arxiv_2112_00776.residualDelta_mem_graph`,
  `Papers.arxiv_2112_00776.metricNorm_metricInv_residualDelta_le`,
  `Papers.arxiv_2112_00776.metricNorm_metricInv_residualDelta_le_expanded`, and
  `Papers.arxiv_2112_00776.residualDelta_simplified_le`: Lemma 1 (`lemma:iteration-in-graph`)
  and the simplified residual bound for Example 2.
- `Papers.arxiv_2112_00776.lyapunov_ineq_uv`,
  `Papers.arxiv_2112_00776.lyapunov_ineq_zero`,
  `Papers.arxiv_2112_00776.lyapunov_ineq_main`, and
  `Papers.arxiv_2112_00776.lyapunov_ineq_main_of_one_le`: Lemma 2 (`lemma:Lyapunov_ineq`).
- `Papers.arxiv_2112_00776.summable_ellSq_and_tendsto_dev_zero`,
  `Papers.arxiv_2112_00776.tendsto_metricNorm_sub_zeroSet`,
  `Papers.arxiv_2112_00776.tendsto_p_sub_x_zero`,
  `Papers.arxiv_2112_00776.tendsto_residualDelta_zero`,
  `Papers.arxiv_2112_00776.existsUnique_tendsto_toWeakSpace_zeroSet`,
  `Papers.arxiv_2112_00776.tendsto_toWeakSpace_zeroSet`, and
  `Papers.arxiv_2112_00776.main_weak_convergence`: Theorem 1 (`thm:main`).
- `Papers.arxiv_2112_00776.exists_nontrivial_fbDevSeq_weak_convergence`: non-degenerate
  Hilbert-space witness with $M \neq \mathrm{Id}$, nonzero initial point, and nonzero deviations.

## Source correspondence

- `ms.tex` (`arXiv:2112.00776v2`), Section 4 (`sec:conv`,
  lines 433–656): `lemma:iteration-in-graph`, `eq:Delta-estimation`, `lemma:Lyapunov_ineq`,
  `eq:Lyapunov_0`, `eq:Lyapunov_main`, and `thm:main`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_00776

open Filter Topology
open scoped InnerProductSpace

section GraphResidual

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The graph residual $\Delta_n = \frac{1}{\gamma_n}(M z_n - M p_n) - (C y_n - C p_n)$
associated with Algorithm 1 (`lemma:iteration-in-graph`). -/
noncomputable def residualDelta (M : H →L[ℝ] H) (C : H → H) (γ : ℝ) (y z p : H) : H :=
  (1 / γ) • (M z - M p) - (C y - C p)

/-- Definitional unfolding of `residualDelta`. -/
theorem residualDelta_def (M : H →L[ℝ] H) (C : H → H) (γ : ℝ) (y z p : H) :
    residualDelta M C γ y z p = (1 / γ) • (M z - M p) - (C y - C p) := by
  rfl

end GraphResidual

section LemmaOne

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Inclusion part of Lemma 1 (`lemma:iteration-in-graph`): for any step index $n$ with
$\gamma_n > 0$, the graph residual $\Delta_n$ belongs to $(A + C)(p_n)$. -/
theorem residualDelta_mem_opAdd {M : H →L[ℝ] H} {lMin lMax β : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax)
    {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {C : H → H} {ζ lam γ : ℕ → ℝ} {x y z p u v : ℕ → H}
    (halg : IsFBDevSeq M A C β ζ lam γ x y z p u v) (n : ℕ) (hγ : 0 < γ n) :
    residualDelta M C (γ n) (y n) (z n) (p n) ∈
      MonotoneOperator.opAdd A (MonotoneOperator.ofFun C) (p n) := by
  have hA_mem : (1 / γ n) • (M (z n) - M (p n)) - C (y n) ∈ A (p n) :=
    (eq_precondFBStep_iff hM hA C hγ).mp (halg.p_eq n)
  rw [MonotoneOperator.mem_opAdd_iff]
  refine ⟨(1 / γ n) • (M (z n) - M (p n)) - C (y n), hA_mem, C (p n),
    MonotoneOperator.mem_ofFun_iff.mpr rfl, ?_⟩
  rw [residualDelta_def]
  abel

/-- Graph membership form of Lemma 1 (`lemma:iteration-in-graph`):
$(p_n, \Delta_n) \in \mathrm{gra}(A + C)$ for every $n$ with $\gamma_n > 0$. -/
theorem residualDelta_mem_graph {M : H →L[ℝ] H} {lMin lMax β : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax)
    {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {C : H → H} {ζ lam γ : ℕ → ℝ} {x y z p u v : ℕ → H}
    (halg : IsFBDevSeq M A C β ζ lam γ x y z p u v) (n : ℕ) (hγ : 0 < γ n) :
    (p n, residualDelta M C (γ n) (y n) (z n) (p n)) ∈
      MonotoneOperator.graph (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C)) :=
  MonotoneOperator.mem_graph_iff.mpr (residualDelta_mem_opAdd hM hA halg n hγ)

/-- Residual norm bound from Lemma 1 (`eq:Delta-estimation`, first inequality): for $\beta > 0$,
$\gamma > 0$, and $C$ that is $\frac{1}{\beta}$-cocoercive w.r.t. $\|\cdot\|_M$,
$\|\Delta\|_{M^{-1}} \le \frac{1}{2\gamma}\|2(z - p) - \beta\gamma(y - p)\|_M
+ \frac{\beta}{2}\|y - p\|_M$. -/
theorem metricNorm_metricInv_residualDelta_le {M : H →L[ℝ] H} {lMin lMax β γ : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) (hβ : 0 < β) (hγ : 0 < γ)
    {C : H → H} (hC : IsMetricCocoercive M (1 / β) C) (y z p : H) :
    MonotoneOperator.metricNorm (metricInv M) (residualDelta M C γ y z p) ≤
      (1 / (2 * γ)) * MonotoneOperator.metricNorm M ((2 : ℝ) • (z - p) - (β * γ) • (y - p)) +
        (β / 2) * MonotoneOperator.metricNorm M (y - p) := by
  have hMinv := isMetricOperator_metricInv hM
  have hdecomp : residualDelta M C γ y z p =
      (1 / (2 * γ)) • M ((2 : ℝ) • (z - p) - (β * γ) • (y - p)) +
        (-(C y - C p - (β / 2) • M (y - p))) := by
    simp only [residualDelta_def, map_sub, map_smul, smul_sub, smul_smul]
    have hc1 : (1 / (2 * γ)) * (2 : ℝ) = 1 / γ := by field_simp [hγ.ne']
    have hc2 : (1 / (2 * γ)) * (β * γ) = β / 2 := by field_simp [hγ.ne']
    rw [hc1, hc2]
    abel
  have htri : MonotoneOperator.metricNorm (metricInv M) (residualDelta M C γ y z p) ≤
      MonotoneOperator.metricNorm (metricInv M)
        ((1 / (2 * γ)) • M ((2 : ℝ) • (z - p) - (β * γ) • (y - p))) +
      MonotoneOperator.metricNorm (metricInv M) (C y - C p - (β / 2) • M (y - p)) := by
    rw [hdecomp]
    simpa only [MonotoneOperator.metricNorm_neg] using
      MonotoneOperator.metricNorm_add_le hMinv
        ((1 / (2 * γ)) • M ((2 : ℝ) • (z - p) - (β * γ) • (y - p)))
        (-(C y - C p - (β / 2) • M (y - p)))
  have hterm1 : MonotoneOperator.metricNorm (metricInv M)
      ((1 / (2 * γ)) • M ((2 : ℝ) • (z - p) - (β * γ) • (y - p))) =
      (1 / (2 * γ)) * MonotoneOperator.metricNorm M ((2 : ℝ) • (z - p) - (β * γ) • (y - p)) := by
    rw [MonotoneOperator.metricNorm_smul, abs_of_pos (by positivity),
      metricNorm_metricInv_apply hM]
  have hterm2 : MonotoneOperator.metricNorm (metricInv M) (C y - C p - (β / 2) • M (y - p)) ≤
      (β / 2) * MonotoneOperator.metricNorm M (y - p) := by
    have hcoc := hC.two_div_mul_metricNorm_inv_sub_half_le hM hβ y p
    have hmul := mul_le_mul_of_nonneg_left hcoc (half_pos hβ).le
    have hcancel : (β / 2) * (2 / β) = 1 := by field_simp [hβ.ne']
    rwa [← mul_assoc, hcancel, one_mul] at hmul
  linarith

/-- Vector identity used in the expanded form of Lemma 1 (`eq:Delta-estimation`): expressing
$2(z_n - p_n) - \beta\gamma_n(y_n - p_n)$ directly in terms of $x_n - p_n$, $u_n$, and $v_n$. -/
theorem two_smul_z_sub_p_sub_y_sub_p_eq {M : H →L[ℝ] H} {A : H → Set H} {C : H → H} {β : ℝ}
    {ζ lam γ : ℕ → ℝ} {x y z p u v : ℕ → H}
    (halg : IsFBDevSeq M A C β ζ lam γ x y z p u v) (n : ℕ)
    (hd : 2 - lam n * γ n * β ≠ 0) :
    (2 : ℝ) • (z n - p n) - (β * γ n) • (y n - p n) =
      (2 - β * γ n) • (x n - p n) -
        (lam n * γ n * β * (2 - γ n * β) / (2 - lam n * γ n * β)) • u n +
        (2 : ℝ) • v n := by
  have hy : y n - p n = (x n - p n) + u n := by rw [halg.y_eq n]; abel
  have hz : z n - p n =
      (x n - p n) + ((1 - lam n) * γ n * β / (2 - lam n * γ n * β)) • u n + v n := by
    rw [halg.z_eq n]; abel
  have hcu : (2 : ℝ) * ((1 - lam n) * γ n * β / (2 - lam n * γ n * β)) - β * γ n =
      -(lam n * γ n * β * (2 - γ n * β) / (2 - lam n * γ n * β)) := by
    field_simp [hd]
    ring
  rw [hy, hz, smul_add, smul_add, smul_add, smul_smul, sub_smul]
  have hcomb :
      ((2 : ℝ) * ((1 - lam n) * γ n * β / (2 - lam n * γ n * β))) • u n - (β * γ n) • u n =
        -((lam n * γ n * β * (2 - γ n * β) / (2 - lam n * γ n * β)) • u n) := by
    rw [← sub_smul, hcu, neg_smul]
  calc
    (2 : ℝ) • (x n - p n) +
        ((2 : ℝ) * ((1 - lam n) * γ n * β / (2 - lam n * γ n * β))) • u n + (2 : ℝ) • v n -
        ((β * γ n) • (x n - p n) + (β * γ n) • u n) =
      ((2 : ℝ) • (x n - p n) - (β * γ n) • (x n - p n)) +
        (((2 : ℝ) * ((1 - lam n) * γ n * β / (2 - lam n * γ n * β))) • u n - (β * γ n) • u n) +
        (2 : ℝ) • v n := by abel
    _ = (2 : ℝ) • (x n - p n) - (β * γ n) • (x n - p n) -
          (lam n * γ n * β * (2 - γ n * β) / (2 - lam n * γ n * β)) • u n +
          (2 : ℝ) • v n := by
      rw [hcomb]; abel

/-- Expanded residual norm bound from Lemma 1 (`eq:Delta-estimation`), expressed purely in terms
of the quantities computed in Algorithm 1 without evaluating $C(p_n)$. -/
theorem metricNorm_metricInv_residualDelta_le_expanded {M : H →L[ℝ] H} {lMin lMax β ε : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) (hβ : 0 < β)
    {C : H → H} (hC : IsMetricCocoercive M (1 / β) C)
    {ζ lam γ : ℕ → ℝ} (hp : IsParameterSeq β ε ζ lam γ)
    {A : H → Set H} {x y z p u v : ℕ → H} (halg : IsFBDevSeq M A C β ζ lam γ x y z p u v)
    (n : ℕ) :
    MonotoneOperator.metricNorm (metricInv M) (residualDelta M C (γ n) (y n) (z n) (p n)) ≤
      (1 / (2 * γ n)) *
        MonotoneOperator.metricNorm M
          ((2 - β * γ n) • (x n - p n) -
            (lam n * γ n * β * (2 - γ n * β) / (2 - lam n * γ n * β)) • u n +
            (2 : ℝ) • v n) +
      (β / 2) * MonotoneOperator.metricNorm M (x n - p n + u n) := by
  have h1 := metricNorm_metricInv_residualDelta_le hM hβ (hp.γ_pos n) hC (y n) (z n) (p n)
  rw [two_smul_z_sub_p_sub_y_sub_p_eq halg n (hp.denom_two_pos hβ n).ne'] at h1
  have hy : y n - p n = x n - p n + u n := by rw [halg.y_eq n]; abel
  rwa [hy] at h1

/-- Simplified residual bound for Example 2 (`example:simplified-instance`): when $M = \mathrm{Id}$,
$\gamma_n = 1/\beta$, $\lambda_n = 1$, and $v_n = u_n$, Lemma 1 reduces to
$\|\Delta_n\| \le \beta \|y_n - p_n\|$. -/
theorem residualDelta_simplified_le {A : H → Set H} {C : H → H} {β : ℝ} (hβ : 0 < β)
    (hC : IsMetricCocoercive (ContinuousLinearMap.id ℝ H) (1 / β) C)
    {ζ : ℕ → ℝ} {x y z p u : ℕ → H}
    (halg : IsFBDevSeq (ContinuousLinearMap.id ℝ H) A C β ζ (fun _ ↦ 1) (fun _ ↦ 1 / β)
      x y z p u u) (n : ℕ) :
    ‖residualDelta (ContinuousLinearMap.id ℝ H) C (1 / β) (y n) (z n) (p n)‖ ≤
      β * ‖y n - p n‖ := by
  have hMid := MonotoneOperator.isMetricOperator_id (H := H)
  have hnorm_id : ∀ w : H,
      MonotoneOperator.metricNorm (ContinuousLinearMap.id ℝ H) w = ‖w‖ := fun w ↦ by
    rw [MonotoneOperator.metricNorm_def, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg w)]
  have h1 := metricNorm_metricInv_residualDelta_le hMid hβ (one_div_pos.mpr hβ) hC
    (y n) (z n) (p n)
  rw [metricInv_id, hnorm_id, hnorm_id, hnorm_id] at h1
  have hz_eq_y : z n = y n := by
    rw [halg.z_eq n, halg.y_eq n]
    simp
  have hvec : (2 : ℝ) • (z n - p n) - (β * (1 / β)) • (y n - p n) = y n - p n := by
    rw [hz_eq_y, mul_one_div_cancel hβ.ne', one_smul, two_smul, add_sub_cancel_right]
  have hcoeff : 1 / (2 * (1 / β)) = β / 2 := by field_simp [hβ.ne']
  rw [hvec, hcoeff] at h1
  linarith

end LemmaOne

section LyapunovInequality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact expansion of $\|a w + b u + c v\|_M^2$ in the $M$-induced inner product. -/
private theorem metricNorm_linear_comb_sq {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) (a b c : ℝ) (w u v : H) :
    MonotoneOperator.metricNorm M (a • w + b • u + c • v) ^ 2 =
      a ^ 2 * MonotoneOperator.metricNorm M w ^ 2 +
      b ^ 2 * MonotoneOperator.metricNorm M u ^ 2 +
      c ^ 2 * MonotoneOperator.metricNorm M v ^ 2 +
      2 * a * b * ⟪w, M u⟫_ℝ + 2 * a * c * ⟪w, M v⟫_ℝ + 2 * b * c * ⟪u, M v⟫_ℝ := by
  rw [MonotoneOperator.metricNorm_add_sq hM, MonotoneOperator.metricNorm_add_sq hM,
    MonotoneOperator.metricNorm_smul, MonotoneOperator.metricNorm_smul,
    MonotoneOperator.metricNorm_smul, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, sq_abs,
    map_smul, map_smul, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
  ring

/-- Core algebraic quadratic identity underlying Lemma 2 (`lemma:Lyapunov_ineq`), collapsing the
combined norm and inner-product terms in $w = p_n - z_n$, $u_n$, and $v_n$ into purely
diagonal $u_n$ and $v_n$ quadratic terms. -/
private theorem lyapunov_quadratic_identity {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) {l g : ℝ}
    (hd1 : 4 - 2 * l - g ≠ 0) (hd2 : 2 - l * g ≠ 0) (w u v : H) :
    -l * (2 - l) * MonotoneOperator.metricNorm M w ^ 2 +
      2 * l * ⟪w, M (-(((1 - l) * g / (2 - l * g)) • u) - v)⟫_ℝ +
      (l * g / 2) *
        MonotoneOperator.metricNorm M ((-1 : ℝ) • w + ((2 - g) / (2 - l * g)) • u + (-1 : ℝ) • v) ^
          2 +
      (l * (4 - 2 * l - g) / 2) *
        MonotoneOperator.metricNorm M
          ((1 : ℝ) • w + (g / (2 - l * g)) • u + ((2 - g) / (4 - 2 * l - g)) • v) ^ 2 =
      (l * g / (2 - l * g)) * MonotoneOperator.metricNorm M u ^ 2 +
        (l * (2 - l * g) / (4 - 2 * l - g)) * MonotoneOperator.metricNorm M v ^ 2 := by
  rw [metricNorm_linear_comb_sq hM, metricNorm_linear_comb_sq hM, map_sub, map_neg, map_smul,
    inner_sub_right, inner_neg_right, real_inner_smul_right]
  generalize hd1_eq : 4 - 2 * l - g = d1 at *
  generalize hd2_eq : 2 - l * g = d2 at *
  field_simp
  rw [← hd1_eq, ← hd2_eq]
  ring

variable [CompleteSpace H]

/-- First inequality of Lemma 2 (`eq:Lyapunov_0`): one-step Lyapunov estimate relating
$\|x_{n+1} - x^\star\|_M^2 + \ell_n^2$ to $\|x_n - x^\star\|_M^2$ and the deviation norms
$\|u_n\|_M^2, \|v_n\|_M^2$. -/
theorem lyapunov_ineq_uv {M : H →L[ℝ] H} {lMin lMax β ε : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) (hβ : 0 < β)
    {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {C : H → H} (hC : IsMetricCocoercive M (1 / β) C)
    {ζ lam γ : ℕ → ℝ} (hp : IsParameterSeq β ε ζ lam γ)
    {x y z p u v : ℕ → H} (halg : IsFBDevSeq M A C β ζ lam γ x y z p u v)
    {xStar : H}
    (hxStar :
      xStar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C)))
    (n : ℕ) :
    MonotoneOperator.metricNorm M (x (n + 1) - xStar) ^ 2 +
        ellSq M β (lam n) (γ n) (x n) (p n) (u n) (v n) ≤
      MonotoneOperator.metricNorm M (x n - xStar) ^ 2 +
        (lam n * γ n * β / (2 - lam n * γ n * β)) * MonotoneOperator.metricNorm M (u n) ^ 2 +
        (lam n * (2 - lam n * γ n * β) / (4 - 2 * lam n - γ n * β)) *
          MonotoneOperator.metricNorm M (v n) ^ 2 := by
  have hγ_pos : 0 < γ n := hp.γ_pos n
  have hlam_pos : 0 < lam n := hp.lam_pos n
  have hd1 : 4 - 2 * lam n - γ n * β ≠ 0 := (hp.denom_one_pos n).ne'
  have hd2 : 2 - lam n * γ n * β ≠ 0 := (hp.denom_two_pos hβ n).ne'
  have hA_p : (1 / γ n) • (M (z n) - M (p n)) - C (y n) ∈ A (p n) :=
    (eq_precondFBStep_iff hM hA C hγ_pos).mp (halg.p_eq n)
  have hA_star : -C xStar ∈ A xStar := by
    rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff] at hxStar
    obtain ⟨a, ha, b, hb, hab⟩ := hxStar
    rw [MonotoneOperator.mem_ofFun_iff] at hb
    have ha_eq : a = -C xStar := eq_neg_of_add_eq_zero_left (hb ▸ hab)
    rwa [← ha_eq]
  have hmono :
      0 ≤ (1 / γ n) * ⟪z n - p n, M (p n - xStar)⟫_ℝ - ⟪C (y n) - C xStar, p n - xStar⟫_ℝ := by
    have h0 := (MonotoneOperator.isSetMonotone_iff.mp hA.isSetMonotone) hA_p hA_star
    have hvec :
        ((1 / γ n) • (M (z n) - M (p n)) - C (y n)) - -C xStar =
          (1 / γ n) • M (z n - p n) - (C (y n) - C xStar) := by
      rw [map_sub]
      abel
    rw [hvec, inner_sub_right, real_inner_smul_right, hM.inner_comm,
      real_inner_comm (C (y n) - C xStar)] at h0
    exact h0
  have hcoc :
      (1 / β) * MonotoneOperator.metricNorm (metricInv M) (C (y n) - C xStar) ^ 2 ≤
        ⟪C (y n) - C xStar, y n - xStar⟫_ℝ :=
    (isMetricCocoercive_iff.mp hC) (y n) xStar
  have hdiff_in :
      ⟪C (y n) - C xStar, y n - xStar⟫_ℝ - ⟪C (y n) - C xStar, p n - xStar⟫_ℝ =
        ⟪y n - p n, C (y n) - C xStar⟫_ℝ := by
    rw [← inner_sub_right, show y n - xStar - (p n - xStar) = y n - p n by abel, real_inner_comm]
  have hyoung := young_inner_metric hM (half_pos hβ) (y n - p n) (C (y n) - C xStar)
  have hyoung' :
      ⟪y n - p n, C (y n) - C xStar⟫_ℝ ≤
        (β / 4) * MonotoneOperator.metricNorm M (y n - p n) ^ 2 +
          (1 / β) * MonotoneOperator.metricNorm (metricInv M) (C (y n) - C xStar) ^ 2 := by
    have h1 : β / 2 / 2 = β / 4 := by ring
    have h2 : 1 / (2 * (β / 2)) = 1 / β := by field_simp [hβ.ne']
    rwa [h1, h2] at hyoung
  have hstep1 :
      0 ≤ (1 / γ n) * ⟪z n - p n, M (p n - xStar)⟫_ℝ +
        (β / 4) * MonotoneOperator.metricNorm M (y n - p n) ^ 2 := by
    linarith
  have hx_diff : x n - x (n + 1) = lam n • (z n - p n) := by
    rw [halg.x_succ_eq n]
    have hneg : z n - p n = -(p n - z n) := by abel
    rw [hneg, smul_neg]
    abel
  have hstep2 :
      0 ≤ 2 * ⟪x n - x (n + 1), M (p n - xStar)⟫_ℝ +
        (lam n * γ n * β / 2) * MonotoneOperator.metricNorm M (y n - p n) ^ 2 := by
    have hmul := mul_nonneg (by positivity : 0 ≤ 2 * γ n * lam n) hstep1
    have hre1 :
        2 * γ n * lam n * ((1 / γ n) * ⟪z n - p n, M (p n - xStar)⟫_ℝ) =
          2 * ⟪x n - x (n + 1), M (p n - xStar)⟫_ℝ := by
      rw [hx_diff, real_inner_smul_left]
      field_simp [hγ_pos.ne']
    have hre2 :
        2 * γ n * lam n * ((β / 4) * MonotoneOperator.metricNorm M (y n - p n) ^ 2) =
          (lam n * γ n * β / 2) * MonotoneOperator.metricNorm M (y n - p n) ^ 2 := by
      ring
    linarith
  have hpol := two_inner_metric_sub_sub hM (x n) (x (n + 1)) (p n) xStar
  have hxp_expand :
      MonotoneOperator.metricNorm M (x (n + 1) - p n) ^ 2 -
          MonotoneOperator.metricNorm M (x n - p n) ^ 2 =
        -lam n * (2 - lam n) * MonotoneOperator.metricNorm M (p n - z n) ^ 2 +
          2 * lam n * ⟪p n - z n, M (x n - z n)⟫_ℝ := by
    have hsub1 : x (n + 1) - p n = (x n - p n) + lam n • (p n - z n) := by
      rw [halg.x_succ_eq n]; abel
    have hsub2 : x n - p n = (x n - z n) - (p n - z n) := by abel
    rw [hsub1, MonotoneOperator.metricNorm_add_sq hM, MonotoneOperator.metricNorm_smul, mul_pow,
      sq_abs, map_smul, real_inner_smul_right, hsub2, inner_sub_left, hM.inner_comm,
      ← MonotoneOperator.metricNorm_sq hM (p n - z n)]
    ring
  have hnorms :
      MonotoneOperator.metricNorm M (x (n + 1) - xStar) ^ 2 -
          MonotoneOperator.metricNorm M (x n - xStar) ^ 2 ≤
        -lam n * (2 - lam n) * MonotoneOperator.metricNorm M (p n - z n) ^ 2 +
          2 * lam n * ⟪p n - z n, M (x n - z n)⟫_ℝ +
          (lam n * γ n * β / 2) * MonotoneOperator.metricNorm M (y n - p n) ^ 2 := by
    linarith
  have hd2' : 2 - lam n * (γ n * β) ≠ 0 := by rwa [← mul_assoc]
  have hxz :
      x n - z n = -(((1 - lam n) * (γ n * β) / (2 - lam n * (γ n * β))) • u n) - v n := by
    rw [halg.z_eq n, mul_assoc (1 - lam n), mul_assoc (lam n)]
    abel
  have hyp :
      y n - p n =
        (-1 : ℝ) • (p n - z n) + ((2 - γ n * β) / (2 - lam n * (γ n * β))) • u n +
          (-1 : ℝ) • v n := by
    rw [halg.y_eq n, halg.z_eq n]
    have hc : (1 : ℝ) - (1 - lam n) * γ n * β / (2 - lam n * γ n * β) =
        (2 - γ n * β) / (2 - lam n * (γ n * β)) := by
      field_simp [hd2, hd2']; ring
    rw [← hc, sub_smul, one_smul, neg_smul, neg_smul, one_smul, one_smul]
    abel
  have hell_vec :
      p n - x n + (lam n * γ n * β / (2 - lam n * γ n * β)) • u n -
          (2 * (1 - lam n) / (4 - 2 * lam n - γ n * β)) • v n =
        (1 : ℝ) • (p n - z n) + (γ n * β / (2 - lam n * (γ n * β))) • u n +
          ((2 - γ n * β) / (4 - 2 * lam n - γ n * β)) • v n := by
    rw [halg.z_eq n]
    have hcu :
        (1 - lam n) * γ n * β / (2 - lam n * γ n * β) +
            lam n * γ n * β / (2 - lam n * γ n * β) =
          γ n * β / (2 - lam n * (γ n * β)) := by
      field_simp [hd2, hd2']; ring
    have hcv :
        (1 : ℝ) - 2 * (1 - lam n) / (4 - 2 * lam n - γ n * β) =
          (2 - γ n * β) / (4 - 2 * lam n - γ n * β) := by
      field_simp [hd1]; ring
    rw [← hcu, ← hcv, add_smul, sub_smul, one_smul, one_smul]
    abel
  have hquad := lyapunov_quadratic_identity hM (l := lam n) (g := γ n * β) hd1 hd2'
    (p n - z n) (u n) (v n)
  rw [← hxz, ← hyp] at hquad
  have hell_eq :
      ellSq M β (lam n) (γ n) (x n) (p n) (u n) (v n) =
        (lam n * (4 - 2 * lam n - γ n * β) / 2) *
          MonotoneOperator.metricNorm M
            ((1 : ℝ) • (p n - z n) + (γ n * β / (2 - lam n * (γ n * β))) • u n +
              ((2 - γ n * β) / (4 - 2 * lam n - γ n * β)) • v n) ^ 2 := by
    rw [ellSq_def, hell_vec]
  rw [← hell_eq] at hquad
  have hcoeff1 : lam n * (γ n * β) / 2 = lam n * γ n * β / 2 := by ring
  have hcoeff2 : lam n * (γ n * β) / (2 - lam n * (γ n * β)) =
      lam n * γ n * β / (2 - lam n * γ n * β) := by ring
  have hcoeff3 : lam n * (2 - lam n * (γ n * β)) / (4 - 2 * lam n - γ n * β) =
      lam n * (2 - lam n * γ n * β) / (4 - 2 * lam n - γ n * β) := by ring
  rw [hcoeff1, hcoeff2, hcoeff3] at hquad
  linarith

/-- Initial step ($n = 0$) of Lemma 2: since $u_0 = v_0 = 0$,
$\|x_1 - x^\star\|_M^2 + \ell_0^2 \le \|x_0 - x^\star\|_M^2$. -/
theorem lyapunov_ineq_zero {M : H →L[ℝ] H} {lMin lMax β ε : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) (hβ : 0 < β)
    {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {C : H → H} (hC : IsMetricCocoercive M (1 / β) C)
    {ζ lam γ : ℕ → ℝ} (hp : IsParameterSeq β ε ζ lam γ)
    {x y z p u v : ℕ → H} (halg : IsFBDevSeq M A C β ζ lam γ x y z p u v)
    {xStar : H}
    (hxStar :
      xStar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C))) :
    MonotoneOperator.metricNorm M (x 1 - xStar) ^ 2 +
        ellSq M β (lam 0) (γ 0) (x 0) (p 0) (u 0) (v 0) ≤
      MonotoneOperator.metricNorm M (x 0 - xStar) ^ 2 := by
  have h0 := lyapunov_ineq_uv hM hβ hA hC hp halg hxStar 0
  have hu0 : MonotoneOperator.metricNorm M (u 0) = 0 := by
    rw [halg.u_zero, MonotoneOperator.metricNorm_zero]
  have hv0 : MonotoneOperator.metricNorm M (v 0) = 0 := by
    rw [halg.v_zero, MonotoneOperator.metricNorm_zero]
  rw [hu0, hv0] at h0
  simpa only [zero_pow two_ne_zero, mul_zero, add_zero] using h0

/-- Second inequality of Lemma 2 (`eq:Lyapunov_main`), shifted form for all $n \in \mathbb{N}$:
$\|x_{n+2} - x^\star\|_M^2 + \ell_{n+1}^2 \le \|x_{n+1} - x^\star\|_M^2 + \zeta_n \ell_n^2$. -/
theorem lyapunov_ineq_main {M : H →L[ℝ] H} {lMin lMax β ε : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) (hβ : 0 < β)
    {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {C : H → H} (hC : IsMetricCocoercive M (1 / β) C)
    {ζ lam γ : ℕ → ℝ} (hp : IsParameterSeq β ε ζ lam γ)
    {x y z p u v : ℕ → H} (halg : IsFBDevSeq M A C β ζ lam γ x y z p u v)
    {xStar : H}
    (hxStar :
      xStar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C)))
    (n : ℕ) :
    MonotoneOperator.metricNorm M (x (n + 2) - xStar) ^ 2 +
        ellSq M β (lam (n + 1)) (γ (n + 1)) (x (n + 1)) (p (n + 1)) (u (n + 1)) (v (n + 1)) ≤
      MonotoneOperator.metricNorm M (x (n + 1) - xStar) ^ 2 +
        ζ n * ellSq M β (lam n) (γ n) (x n) (p n) (u n) (v n) := by
  have huv := lyapunov_ineq_uv hM hβ hA hC hp halg hxStar (n + 1)
  have hdev := halg.dev_bound n
  linarith

/-- Second inequality of Lemma 2 (`eq:Lyapunov_main`) indexed by $n \ge 1$:
$\|x_{n+1} - x^\star\|_M^2 + \ell_n^2 \le \|x_n - x^\star\|_M^2 + \zeta_{n-1} \ell_{n-1}^2$. -/
theorem lyapunov_ineq_main_of_one_le {M : H →L[ℝ] H} {lMin lMax β ε : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) (hβ : 0 < β)
    {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {C : H → H} (hC : IsMetricCocoercive M (1 / β) C)
    {ζ lam γ : ℕ → ℝ} (hp : IsParameterSeq β ε ζ lam γ)
    {x y z p u v : ℕ → H} (halg : IsFBDevSeq M A C β ζ lam γ x y z p u v)
    {xStar : H}
    (hxStar :
      xStar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C)))
    {n : ℕ} (hn : 1 ≤ n) :
    MonotoneOperator.metricNorm M (x (n + 1) - xStar) ^ 2 +
        ellSq M β (lam n) (γ n) (x n) (p n) (u n) (v n) ≤
      MonotoneOperator.metricNorm M (x n - xStar) ^ 2 +
        ζ (n - 1) *
          ellSq M β (lam (n - 1)) (γ (n - 1)) (x (n - 1)) (p (n - 1)) (u (n - 1)) (v (n - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa only [Nat.add_sub_cancel] using lyapunov_ineq_main hM hβ hA hC hp halg hxStar m

end LyapunovInequality

section WeakConvergence

/-- If $(c_n)$ is uniformly bounded in absolute value and $w_n \to 0$, then $c_n w_n \to 0$. -/
private theorem tendsto_smul_zero_of_bdd {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {c : ℕ → ℝ} {w : ℕ → H} {K : ℝ} (hc : ∀ n, |c n| ≤ K) (hw : Tendsto w atTop (𝓝 0)) :
    Tendsto (fun n ↦ c n • w n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at hw ⊢
  refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using hw.const_mul K)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hc n) (norm_nonneg _)

/-- If $0 \le c \|w_n\|^2 \le b_n$ with $c > 0$ and $b_n \to 0$, then $w_n \to 0$. -/
private theorem tendsto_zero_of_sq_norm_le {H : Type*} [NormedAddCommGroup H]
    {w : ℕ → H} {b : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hle : ∀ n, c * ‖w n‖ ^ 2 ≤ b n) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto w atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsq : Tendsto (fun n ↦ ‖w n‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ sq_nonneg _) (fun n ↦ ?_) (by simpa using hb.div_const c)
    exact (le_div_iff₀' hc).mpr (hle n)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Part (i) of Theorem 1 (`itm:thm-main-i`): $(\ell_n^2)_{n \in \mathbb{N}}$ is summable and
both deviation sequences $(u_n)$ and $(v_n)$ converge strongly to $0$. -/
theorem summable_ellSq_and_tendsto_dev_zero {M : H →L[ℝ] H} {lMin lMax β ε : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) (hβ : 0 < β)
    {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {C : H → H} (hC : IsMetricCocoercive M (1 / β) C)
    (hzer :
      (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C))).Nonempty)
    {ζ lam γ : ℕ → ℝ} (hp : IsParameterSeq β ε ζ lam γ)
    {x y z p u v : ℕ → H} (halg : IsFBDevSeq M A C β ζ lam γ x y z p u v) :
    Summable (fun n ↦ ellSq M β (lam n) (γ n) (x n) (p n) (u n) (v n)) ∧
      Tendsto u atTop (𝓝 0) ∧ Tendsto v atTop (𝓝 0) := by
  obtain ⟨xStar, hxStar⟩ := hzer
  let e : ℕ → ℝ := fun n ↦ ellSq M β (lam n) (γ n) (x n) (p n) (u n) (v n)
  let d : ℕ → ℝ := fun n ↦ MonotoneOperator.metricNorm M (x n - xStar) ^ 2
  have he_nn : ∀ n, 0 ≤ e n := fun n ↦ ellSq_nonneg hp n (x n) (p n) (u n) (v n)
  have hd_nn : ∀ n, 0 ≤ d n := fun n ↦ sq_nonneg _
  have htele : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, (1 - ζ n) * e n) + (d (N + 1) + e N) ≤ d 1 + e 0 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hstep := lyapunov_ineq_main hM hβ hA hC hp halg hxStar N
      have hre : (1 - ζ N) * e N + (d (N + 2) + e (N + 1)) ≤ d (N + 1) + e N := by
        dsimp only [d, e] at *
        linarith
      linarith
  have h0 : d 1 + e 0 ≤ d 0 := lyapunov_ineq_zero hM hβ hA hC hp halg hxStar
  have hsum_bdd : ∀ N : ℕ, ∑ n ∈ Finset.range N, e n ≤ d 0 / ε := by
    intro N
    have hε_sum : ε * ∑ n ∈ Finset.range N, e n ≤ ∑ n ∈ Finset.range N, (1 - ζ n) * e n := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (by linarith [hp.ζ_le n]) (he_nn n)
    have h1 : ε * ∑ n ∈ Finset.range N, e n ≤ d 0 := by
      linarith [htele N, hd_nn (N + 1), he_nn N]
    exact (le_div_iff₀' hp.ε_pos).mpr h1
  have hsum : Summable e := summable_of_sum_range_le he_nn hsum_bdd
  have he_lim : Tendsto e atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have hε_pos := hp.ε_pos
  have hlMin_pos := hM.pos_lower
  have hu_shift : Tendsto (fun n ↦ u (n + 1)) atTop (𝓝 0) := by
    refine tendsto_zero_of_sq_norm_le (c := (ε ^ 2 * β / 2) * lMin) (by positivity) (fun n ↦ ?_)
      he_lim
    have hdev := halg.dev_bound n
    have hcu := hp.uCoeff_ge hβ (n + 1)
    have hcv_nn : 0 ≤ (lam (n + 1) * (2 - lam (n + 1) * γ (n + 1) * β) /
        (4 - 2 * lam (n + 1) - γ (n + 1) * β)) *
        MonotoneOperator.metricNorm M (v (n + 1)) ^ 2 :=
      mul_nonneg ((by positivity : 0 ≤ ε ^ 3 * β / 8).trans (hp.vCoeff_ge hβ (n + 1)))
        (sq_nonneg _)
    have hlow : lMin * ‖u (n + 1)‖ ^ 2 ≤ MonotoneOperator.metricNorm M (u (n + 1)) ^ 2 := by
      rw [MonotoneOperator.metricNorm_sq hM]
      exact hM.lower_le (u (n + 1))
    have h1 : (ε ^ 2 * β / 2) * lMin * ‖u (n + 1)‖ ^ 2 ≤
        (lam (n + 1) * γ (n + 1) * β / (2 - lam (n + 1) * γ (n + 1) * β)) *
          MonotoneOperator.metricNorm M (u (n + 1)) ^ 2 := by
      calc
        (ε ^ 2 * β / 2) * lMin * ‖u (n + 1)‖ ^ 2 =
            (ε ^ 2 * β / 2) * (lMin * ‖u (n + 1)‖ ^ 2) := by ring
        _ ≤ (ε ^ 2 * β / 2) * MonotoneOperator.metricNorm M (u (n + 1)) ^ 2 :=
          mul_le_mul_of_nonneg_left hlow (by positivity)
        _ ≤ (lam (n + 1) * γ (n + 1) * β / (2 - lam (n + 1) * γ (n + 1) * β)) *
              MonotoneOperator.metricNorm M (u (n + 1)) ^ 2 :=
          mul_le_mul_of_nonneg_right hcu (sq_nonneg _)
    have hζ_le : ζ n * e n ≤ e n := by
      have hζ1 : ζ n ≤ 1 := by linarith [hp.ζ_le n]
      nlinarith [he_nn n]
    dsimp only [e] at hζ_le ⊢
    linarith
  have hv_shift : Tendsto (fun n ↦ v (n + 1)) atTop (𝓝 0) := by
    refine tendsto_zero_of_sq_norm_le (c := (ε ^ 3 * β / 8) * lMin) (by positivity) (fun n ↦ ?_)
      he_lim
    have hdev := halg.dev_bound n
    have hcv := hp.vCoeff_ge hβ (n + 1)
    have hcu_nn : 0 ≤ (lam (n + 1) * γ (n + 1) * β / (2 - lam (n + 1) * γ (n + 1) * β)) *
        MonotoneOperator.metricNorm M (u (n + 1)) ^ 2 :=
      mul_nonneg ((by positivity : 0 ≤ ε ^ 2 * β / 2).trans (hp.uCoeff_ge hβ (n + 1)))
        (sq_nonneg _)
    have hlow : lMin * ‖v (n + 1)‖ ^ 2 ≤ MonotoneOperator.metricNorm M (v (n + 1)) ^ 2 := by
      rw [MonotoneOperator.metricNorm_sq hM]
      exact hM.lower_le (v (n + 1))
    have h1 : (ε ^ 3 * β / 8) * lMin * ‖v (n + 1)‖ ^ 2 ≤
        (lam (n + 1) * (2 - lam (n + 1) * γ (n + 1) * β) /
          (4 - 2 * lam (n + 1) - γ (n + 1) * β)) *
          MonotoneOperator.metricNorm M (v (n + 1)) ^ 2 := by
      calc
        (ε ^ 3 * β / 8) * lMin * ‖v (n + 1)‖ ^ 2 =
            (ε ^ 3 * β / 8) * (lMin * ‖v (n + 1)‖ ^ 2) := by ring
        _ ≤ (ε ^ 3 * β / 8) * MonotoneOperator.metricNorm M (v (n + 1)) ^ 2 :=
          mul_le_mul_of_nonneg_left hlow (by positivity)
        _ ≤ (lam (n + 1) * (2 - lam (n + 1) * γ (n + 1) * β) /
              (4 - 2 * lam (n + 1) - γ (n + 1) * β)) *
              MonotoneOperator.metricNorm M (v (n + 1)) ^ 2 :=
          mul_le_mul_of_nonneg_right hcv (sq_nonneg _)
    have hζ_le : ζ n * e n ≤ e n := by
      have hζ1 : ζ n ≤ 1 := by linarith [hp.ζ_le n]
      nlinarith [he_nn n]
    dsimp only [e] at hζ_le ⊢
    linarith
  exact ⟨hsum, (tendsto_add_atTop_iff_nat 1).mp hu_shift, (tendsto_add_atTop_iff_nat 1).mp hv_shift⟩

/-- Part (ii) of Theorem 1 (`itm:thm-main-ii`): for every solution $x^\star \in \mathrm{zer}(A+C)$,
the distance sequence $(\|x_n - x^\star\|_M)_{n \in \mathbb{N}}$ converges. -/
theorem tendsto_metricNorm_sub_zeroSet {M : H →L[ℝ] H} {lMin lMax β ε : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) (hβ : 0 < β)
    {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {C : H → H} (hC : IsMetricCocoercive M (1 / β) C)
    {ζ lam γ : ℕ → ℝ} (hp : IsParameterSeq β ε ζ lam γ)
    {x y z p u v : ℕ → H} (halg : IsFBDevSeq M A C β ζ lam γ x y z p u v) :
    ∀ xStar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C)),
      ∃ L : ℝ, Tendsto (fun n ↦ MonotoneOperator.metricNorm M (x n - xStar)) atTop (𝓝 L) := by
  intro xStar hxStar
  have he_lim :
      Tendsto (fun n ↦ ellSq M β (lam n) (γ n) (x n) (p n) (u n) (v n)) atTop (𝓝 0) :=
    (summable_ellSq_and_tendsto_dev_zero hM hβ hA hC ⟨xStar, hxStar⟩ hp halg).1.tendsto_atTop_zero
  let V : ℕ → ℝ := fun n ↦
    MonotoneOperator.metricNorm M (x (n + 1) - xStar) ^ 2 +
      ellSq M β (lam n) (γ n) (x n) (p n) (u n) (v n)
  have hV_nn : ∀ n, 0 ≤ V n := fun n ↦
    add_nonneg (sq_nonneg _) (ellSq_nonneg hp n (x n) (p n) (u n) (v n))
  have hV_anti : Antitone V := antitone_nat_of_succ_le fun n ↦ by
    have hstep := lyapunov_ineq_main hM hβ hA hC hp halg hxStar n
    have hζ1 : ζ n ≤ 1 := by linarith [hp.ζ_le n, hp.ε_pos]
    have he_nn := ellSq_nonneg (M := M) hp n (x n) (p n) (u n) (v n)
    dsimp only [V]
    nlinarith
  have hV_lim : Tendsto V atTop (𝓝 (⨅ n, V n)) :=
    tendsto_atTop_ciInf hV_anti ⟨0, by rintro _ ⟨n, rfl⟩; exact hV_nn n⟩
  have hd_shift :
      Tendsto (fun n ↦ MonotoneOperator.metricNorm M (x (n + 1) - xStar) ^ 2) atTop
        (𝓝 (⨅ n, V n)) := by
    have hsub := hV_lim.sub he_lim
    rw [sub_zero] at hsub
    exact hsub.congr fun n ↦ by dsimp only [V]; ring
  have hd_lim :
      Tendsto (fun n ↦ MonotoneOperator.metricNorm M (x n - xStar) ^ 2) atTop (𝓝 (⨅ n, V n)) :=
    (tendsto_add_atTop_iff_nat 1).mp hd_shift
  refine ⟨Real.sqrt (⨅ n, V n), ?_⟩
  have hsqrt := (Real.continuous_sqrt.tendsto (⨅ n, V n)).comp hd_lim
  exact hsqrt.congr fun n ↦ Real.sqrt_sq (MonotoneOperator.metricNorm_nonneg M _)

/-- Convergence of the step difference $p_n - x_n \to 0$ in Theorem 1. -/
theorem tendsto_p_sub_x_zero {M : H →L[ℝ] H} {lMin lMax β ε : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) (hβ : 0 < β)
    {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {C : H → H} (hC : IsMetricCocoercive M (1 / β) C)
    (hzer :
      (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C))).Nonempty)
    {ζ lam γ : ℕ → ℝ} (hp : IsParameterSeq β ε ζ lam γ)
    {x y z p u v : ℕ → H} (halg : IsFBDevSeq M A C β ζ lam γ x y z p u v) :
    Tendsto (fun n ↦ p n - x n) atTop (𝓝 0) := by
  obtain ⟨hsum, hu_lim, hv_lim⟩ := summable_ellSq_and_tendsto_dev_zero hM hβ hA hC hzer hp halg
  have he_lim := hsum.tendsto_atTop_zero
  let a : ℕ → ℝ := fun n ↦ lam n * γ n * β / (2 - lam n * γ n * β)
  let b : ℕ → ℝ := fun n ↦ 2 * (1 - lam n) / (4 - 2 * lam n - γ n * β)
  let w : ℕ → H := fun n ↦ p n - x n + a n • u n - b n • v n
  have hε_pos := hp.ε_pos
  have hlMin_pos := hM.pos_lower
  have hw_lim : Tendsto w atTop (𝓝 0) := by
    refine tendsto_zero_of_sq_norm_le (c := (ε ^ 2 / 2) * lMin) (by positivity) (fun n ↦ ?_) he_lim
    have hlow : lMin * ‖w n‖ ^ 2 ≤ MonotoneOperator.metricNorm M (w n) ^ 2 := by
      rw [MonotoneOperator.metricNorm_sq hM]
      exact hM.lower_le (w n)
    have hcoeff := hp.ellCoeff_ge n
    rw [ellSq_def]
    calc
      (ε ^ 2 / 2) * lMin * ‖w n‖ ^ 2 = (ε ^ 2 / 2) * (lMin * ‖w n‖ ^ 2) := by ring
      _ ≤ (ε ^ 2 / 2) * MonotoneOperator.metricNorm M (w n) ^ 2 :=
        mul_le_mul_of_nonneg_left hlow (by positivity)
      _ ≤ (lam n * (4 - 2 * lam n - γ n * β) / 2) * MonotoneOperator.metricNorm M (w n) ^ 2 :=
        mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  have ha_bdd : ∀ n, |a n| ≤ 16 / (ε ^ 2 * β) := by
    intro n
    have hgb_pos : 0 < γ n * β := mul_pos (hp.γ_pos n) hβ
    have hgb_le : γ n * β ≤ 4 := by linarith [hp.γ_mul_β_le hβ n]
    have hlam_pos : 0 < lam n := hp.lam_pos n
    have hlam_lt : lam n < 2 := hp.lam_lt_two hβ n
    have hd2_pos : 0 < 2 - lam n * γ n * β := hp.denom_two_pos hβ n
    have hd2_ge : ε ^ 2 * β / 2 ≤ 2 - lam n * γ n * β := hp.denom_two_ge hβ n
    have hnum_pos : 0 < lam n * γ n * β := by nlinarith
    have hnum_le : lam n * γ n * β ≤ 8 := by nlinarith
    have ha_nn : 0 ≤ a n := div_nonneg hnum_pos.le hd2_pos.le
    rw [abs_of_nonneg ha_nn]
    dsimp only [a]
    rw [div_le_div_iff₀ hd2_pos (by positivity)]
    nlinarith
  have hb_bdd : ∀ n, |b n| ≤ 2 / ε := by
    intro n
    have hd1_pos : 0 < 4 - 2 * lam n - γ n * β := hp.denom_one_pos n
    have hd1_ge : ε ≤ 4 - 2 * lam n - γ n * β := hp.denom_one_ge n
    have hlam_pos : 0 < lam n := hp.lam_pos n
    have hlam_lt : lam n < 2 := hp.lam_lt_two hβ n
    have hnum : |2 * (1 - lam n)| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith
    dsimp only [b]
    rw [abs_div, abs_of_pos hd1_pos, div_le_div_iff₀ hd1_pos hε_pos]
    nlinarith
  have hau_lim : Tendsto (fun n ↦ a n • u n) atTop (𝓝 0) :=
    tendsto_smul_zero_of_bdd ha_bdd hu_lim
  have hbv_lim : Tendsto (fun n ↦ b n • v n) atTop (𝓝 0) :=
    tendsto_smul_zero_of_bdd hb_bdd hv_lim
  have hcomb : Tendsto (fun n ↦ w n - a n • u n + b n • v n) atTop (𝓝 0) := by
    simpa only [sub_zero, add_zero] using (hw_lim.sub hau_lim).add hbv_lim
  exact hcomb.congr fun n ↦ by dsimp only [w]; abel

/-- Strong convergence of the graph residual $\Delta_n \to 0$ in Theorem 1. -/
theorem tendsto_residualDelta_zero {M : H →L[ℝ] H} {lMin lMax β ε : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) (hβ : 0 < β)
    {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {C : H → H} (hC : IsMetricCocoercive M (1 / β) C)
    (hzer :
      (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C))).Nonempty)
    {ζ lam γ : ℕ → ℝ} (hp : IsParameterSeq β ε ζ lam γ)
    {x y z p u v : ℕ → H} (halg : IsFBDevSeq M A C β ζ lam γ x y z p u v) :
    Tendsto (fun n ↦ residualDelta M C (γ n) (y n) (z n) (p n)) atTop (𝓝 0) := by
  obtain ⟨-, hu_lim, hv_lim⟩ := summable_ellSq_and_tendsto_dev_zero hM hβ hA hC hzer hp halg
  have hpx_lim := tendsto_p_sub_x_zero hM hβ hA hC hzer hp halg
  have hxp_lim : Tendsto (fun n ↦ x n - p n) atTop (𝓝 0) := by
    simpa only [neg_zero] using hpx_lim.neg.congr fun n ↦ by abel
  have hε_pos := hp.ε_pos
  have hc1_bdd : ∀ n, |2 - β * γ n| ≤ 2 := by
    intro n
    have hgb_pos : 0 < γ n * β := mul_pos (hp.γ_pos n) hβ
    have hgb_le : γ n * β ≤ 4 := by linarith [hp.γ_mul_β_le hβ n]
    rw [abs_le]
    constructor <;> linarith
  have hc2_bdd : ∀ n,
      |lam n * γ n * β * (2 - γ n * β) / (2 - lam n * γ n * β)| ≤ 32 / (ε ^ 2 * β) := by
    intro n
    have hgb_pos : 0 < γ n * β := mul_pos (hp.γ_pos n) hβ
    have hgb_le : γ n * β ≤ 4 := by linarith [hp.γ_mul_β_le hβ n]
    have hlam_pos : 0 < lam n := hp.lam_pos n
    have hlam_lt : lam n < 2 := hp.lam_lt_two hβ n
    have hd2_pos : 0 < 2 - lam n * γ n * β := hp.denom_two_pos hβ n
    have hd2_ge : ε ^ 2 * β / 2 ≤ 2 - lam n * γ n * β := hp.denom_two_ge hβ n
    have hnum_abs : |lam n * γ n * β * (2 - γ n * β)| ≤ 16 := by
      have h1 : |2 - γ n * β| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith
      have h2 : 0 ≤ lam n * γ n * β := by nlinarith
      have h3 : lam n * γ n * β ≤ 8 := by nlinarith
      rw [abs_mul, abs_of_nonneg h2]
      nlinarith [abs_nonneg (2 - γ n * β)]
    rw [abs_div, abs_of_pos hd2_pos, div_le_div_iff₀ hd2_pos (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg ε) hβ.le]
  let q₁ : ℕ → H := fun n ↦
    (2 - β * γ n) • (x n - p n) -
      (lam n * γ n * β * (2 - γ n * β) / (2 - lam n * γ n * β)) • u n + (2 : ℝ) • v n
  have hq₁_lim : Tendsto q₁ atTop (𝓝 0) := by
    have ht1 := tendsto_smul_zero_of_bdd hc1_bdd hxp_lim
    have ht2 := tendsto_smul_zero_of_bdd hc2_bdd hu_lim
    have ht3 : Tendsto (fun n ↦ (2 : ℝ) • v n) atTop (𝓝 0) := by
      simpa only [smul_zero] using hv_lim.const_smul (2 : ℝ)
    simpa only [sub_zero, add_zero] using (ht1.sub ht2).add ht3
  have hq₂_lim : Tendsto (fun n ↦ x n - p n + u n) atTop (𝓝 0) := by
    simpa only [add_zero] using hxp_lim.add hu_lim
  have hm₁_lim : Tendsto (fun n ↦ MonotoneOperator.metricNorm M (q₁ n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, MonotoneOperator.metricNorm_zero] using
      ((MonotoneOperator.continuous_metricNorm M).tendsto 0).comp hq₁_lim
  have hm₂_lim :
      Tendsto (fun n ↦ MonotoneOperator.metricNorm M (x n - p n + u n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, MonotoneOperator.metricNorm_zero] using
      ((MonotoneOperator.continuous_metricNorm M).tendsto 0).comp hq₂_lim
  have hrhs1_lim :
      Tendsto (fun n ↦ (1 / (2 * γ n)) * MonotoneOperator.metricNorm M (q₁ n)) atTop (𝓝 0) := by
    refine squeeze_zero
      (fun n ↦ mul_nonneg (by positivity [hp.γ_pos n]) (MonotoneOperator.metricNorm_nonneg M _))
      (fun n ↦ ?_) (by simpa only [mul_zero] using hm₁_lim.const_mul (1 / (2 * ε)))
    refine mul_le_mul_of_nonneg_right ?_ (MonotoneOperator.metricNorm_nonneg M _)
    have hγ_ge : ε ≤ γ n := hp.γ_ge n
    exact one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 2 * ε) (by linarith)
  have hrhs2_lim :
      Tendsto (fun n ↦ (β / 2) * MonotoneOperator.metricNorm M (x n - p n + u n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hm₂_lim.const_mul (β / 2)
  have hMinv := isMetricOperator_metricInv hM
  have hc_pos : 0 < Real.sqrt (1 / max lMax lMin) :=
    Real.sqrt_pos.mpr hMinv.pos_lower
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
    (by
      have hsum_lim := (hrhs1_lim.add hrhs2_lim).div_const (Real.sqrt (1 / max lMax lMin))
      simpa only [add_zero, zero_div] using hsum_lim)
  rw [le_div_iff₀' hc_pos]
  exact (MonotoneOperator.sqrt_lower_mul_norm_le_metricNorm hMinv _).trans
    (metricNorm_metricInv_residualDelta_le_expanded hM hβ hC hp halg n)

/-- Unique weak convergence form of Part (iii) of Theorem 1: $(x_n)$ converges weakly to a unique
point $x^\star \in \mathrm{zer}(A + C)$. -/
theorem existsUnique_tendsto_toWeakSpace_zeroSet {M : H →L[ℝ] H} {lMin lMax β ε : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) (hβ : 0 < β)
    {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {C : H → H} (hC : IsMetricCocoercive M (1 / β) C)
    (hzer :
      (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C))).Nonempty)
    {ζ lam γ : ℕ → ℝ} (hp : IsParameterSeq β ε ζ lam γ)
    {x y z p u v : ℕ → H} (halg : IsFBDevSeq M A C β ζ lam γ x y z p u v) :
    ∃! xStar : H,
      xStar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C)) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  have hconv := tendsto_metricNorm_sub_zeroSet hM hβ hA hC hp halg
  have hpx := tendsto_p_sub_x_zero hM hβ hA hC hzer hp halg
  have hdelta := tendsto_residualDelta_zero hM hβ hA hC hzer hp halg
  have hAC_max := hC.isMaximalMonotone_opAdd hM hβ hA
  refine existsUnique_tendsto_toWeakSpace_of_metricNorm_tendsto hM hzer hconv ?_
  intro φ hφ w hlim
  have hp_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (p (φ k))) atTop (𝓝 (toWeakSpace ℝ H w)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hlim ⊢
    intro f
    have hf1 := hlim f
    have hf2 : Tendsto (fun k ↦ f (p (φ k) - x (φ k))) atTop (𝓝 0) := by
      have h0 : f 0 = 0 := map_zero f
      simpa only [Function.comp_def, h0] using
        (f.continuous.tendsto 0).comp (hpx.comp hφ.tendsto_atTop)
    have hadd : Tendsto (fun k ↦ f (x (φ k)) + f (p (φ k) - x (φ k))) atTop (𝓝 (f w)) := by
      simpa only [add_zero] using hf1.add hf2
    exact hadd.congr fun k ↦ by rw [← map_add, add_sub_cancel]
  have hdelta_sub :
      Tendsto (fun k ↦ residualDelta M C (γ (φ k)) (y (φ k)) (z (φ k)) (p (φ k))) atTop (𝓝 0) :=
    hdelta.comp hφ.tendsto_atTop
  have hmem : ∀ k,
      residualDelta M C (γ (φ k)) (y (φ k)) (z (φ k)) (p (φ k)) ∈
        MonotoneOperator.opAdd A (MonotoneOperator.ofFun C) (p (φ k)) :=
    fun k ↦ residualDelta_mem_opAdd hM hA halg (φ k) (hp.γ_pos (φ k))
  exact MonotoneOperator.mem_zeroSet_iff.mpr
    (hAC_max.mem_of_tendsto_toWeakSpace_of_tendsto hp_weak hdelta_sub hmem)

/-- Part (iii) of Theorem 1 (`itm:thm-main-iii`): $(x_n)$ converges weakly to a point in
$\mathrm{zer}(A + C)$. -/
theorem tendsto_toWeakSpace_zeroSet {M : H →L[ℝ] H} {lMin lMax β ε : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) (hβ : 0 < β)
    {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {C : H → H} (hC : IsMetricCocoercive M (1 / β) C)
    (hzer :
      (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C))).Nonempty)
    {ζ lam γ : ℕ → ℝ} (hp : IsParameterSeq β ε ζ lam γ)
    {x y z p u v : ℕ → H} (halg : IsFBDevSeq M A C β ζ lam γ x y z p u v) :
    ∃ xStar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C)),
      Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H xStar)) :=
  (existsUnique_tendsto_toWeakSpace_zeroSet hM hβ hA hC hzer hp halg).exists

/-- Theorem 1 (`thm:main`): weak convergence of forward--backward splitting with deviations.
Under `assum:monotone_inclusion` and `assum:parameters`, any sequence generated by Algorithm 1
satisfies:
(i) $(\ell_n^2)_{n \in \mathbb{N}}$ is summable and $u_n \to 0$, $v_n \to 0$;
(ii) for every $x^\star \in \mathrm{zer}(A + C)$, $(\|x_n - x^\star\|_M)_{n \in \mathbb{N}}$
converges;
(iii) $(x_n)_{n \in \mathbb{N}}$ converges weakly to a point in $\mathrm{zer}(A + C)$. -/
theorem main_weak_convergence {M : H →L[ℝ] H} {lMin lMax β ε : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) (hβ : 0 < β)
    {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {C : H → H} (hC : IsMetricCocoercive M (1 / β) C)
    (hzer :
      (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C))).Nonempty)
    {ζ lam γ : ℕ → ℝ} (hp : IsParameterSeq β ε ζ lam γ)
    {x y z p u v : ℕ → H} (halg : IsFBDevSeq M A C β ζ lam γ x y z p u v) :
    (Summable (fun n ↦ ellSq M β (lam n) (γ n) (x n) (p n) (u n) (v n)) ∧
      Tendsto u atTop (𝓝 0) ∧ Tendsto v atTop (𝓝 0)) ∧
    (∀ xStar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C)),
      ∃ L : ℝ, Tendsto (fun n ↦ MonotoneOperator.metricNorm M (x n - xStar)) atTop (𝓝 L)) ∧
    (∃ xStar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C)),
      Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H xStar))) :=
  ⟨summable_ellSq_and_tendsto_dev_zero hM hβ hA hC hzer hp halg,
   tendsto_metricNorm_sub_zeroSet hM hβ hA hC hp halg,
   tendsto_toWeakSpace_zeroSet hM hβ hA hC hzer hp halg⟩

end WeakConvergence

section NontrivialWitness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Non-degenerate intended-domain witness for Theorem 1 in any nontrivial real Hilbert space
(including infinite-dimensional spaces): with $M = 2\,\mathrm{Id} \neq \mathrm{Id}$,
$A = \mathrm{ofFun}\,\mathrm{id}$, $C = \mathrm{id}$, $\beta = 1$, a nonzero initial point
$x_0 \neq 0$, and nonzero deviations $u_1 \neq 0$, $v_1 \neq 0$ obeying the online safeguarding
bound, all hypotheses of Theorem 1 hold and $(x_n)$ converges weakly to
$0 \in \mathrm{zer}(A + C)$. -/
theorem exists_nontrivial_fbDevSeq_weak_convergence [Nontrivial H] :
    ∃ (M : H →L[ℝ] H) (lMin lMax β ε : ℝ) (A : H → Set H) (C : H → H)
      (ζ lam γ : ℕ → ℝ) (x y z p u v : ℕ → H),
      M ≠ ContinuousLinearMap.id ℝ H ∧
      x 0 ≠ 0 ∧ u 1 ≠ 0 ∧ v 1 ≠ 0 ∧
      MonotoneOperator.IsMetricOperator M lMin lMax ∧
      0 < β ∧
      MonotoneOperator.IsMaximalMonotone A ∧
      IsMetricCocoercive M (1 / β) C ∧
      (0 : H) ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C)) ∧
      IsParameterSeq β ε ζ lam γ ∧
      IsFBDevSeq M A C β ζ lam γ x y z p u v ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H (0 : H))) := by
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : H)
  let M : H →L[ℝ] H := (2 : ℝ) • ContinuousLinearMap.id ℝ H
  let A : H → Set H := MonotoneOperator.ofFun (id : H → H)
  let C : H → H := id
  let ζ : ℕ → ℝ := fun _ ↦ 1 - (1 / 2 : ℝ)
  let lam : ℕ → ℝ := fun _ ↦ 1
  let γ : ℕ → ℝ := fun _ ↦ 1 / (1 : ℝ)
  have hM : MonotoneOperator.IsMetricOperator M 2 2 := by
    refine ⟨fun a b ↦ ?_, by norm_num, fun a ↦ ?_, fun a ↦ ?_⟩
    · change ⟪(2 : ℝ) • a, b⟫_ℝ = ⟪a, (2 : ℝ) • b⟫_ℝ
      rw [real_inner_smul_left, real_inner_smul_right]
    · change 2 * ‖a‖ ^ 2 ≤ ⟪a, (2 : ℝ) • a⟫_ℝ
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    · change ⟪a, (2 : ℝ) • a⟫_ℝ ≤ 2 * ‖a‖ ^ 2
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hM_ne : M ≠ ContinuousLinearMap.id ℝ H := by
    intro h
    have h1 : (2 : ℝ) • e₀ = (1 : ℝ) • e₀ := by
      simpa [M] using congrArg (fun T ↦ T e₀) h
    have hsub : ((2 : ℝ) - 1) • e₀ = 0 := by rw [sub_smul, h1, sub_self]
    norm_num at hsub
    exact he₀ hsub
  have hA : MonotoneOperator.IsMaximalMonotone A := MonotoneOperator.isMaximalMonotone_ofFun_id
  have hMinv_apply : ∀ w : H, metricInv M w = (1 / 2 : ℝ) • w := fun w ↦ by
    have h1 := metricInv_apply_self hM ((1 / 2 : ℝ) • w)
    have h2 : M ((1 / 2 : ℝ) • w) = w := by
      change (2 : ℝ) • ((1 / 2 : ℝ) • w) = w
      rw [smul_smul]; norm_num
    rwa [h2] at h1
  have hC : IsMetricCocoercive M (1 / (1 : ℝ)) C := by
    rw [isMetricCocoercive_iff]
    intro a b
    dsimp only [C, id_eq]
    rw [MonotoneOperator.metricNorm_sq (isMetricOperator_metricInv hM), hMinv_apply,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖a - b‖]
  have hzer_mem :
      (0 : H) ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C)) := by
    rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff]
    exact ⟨0, MonotoneOperator.mem_ofFun_iff.mpr rfl, 0,
      MonotoneOperator.mem_ofFun_iff.mpr rfl, add_zero 0⟩
  have hzer_eq : ∀ w : H,
      w ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun C)) →
        w = 0 := by
    intro w hw
    rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff] at hw
    obtain ⟨a, ha, b, hb, hab⟩ := hw
    rw [MonotoneOperator.mem_ofFun_iff] at ha hb
    have h2w : (2 : ℝ) • w = 0 := by rw [two_smul]; simpa [A, C, ha, hb] using hab
    exact (smul_eq_zero.mp h2w).resolve_left (by norm_num)
  have hp : IsParameterSeq (1 : ℝ) (1 / 2 : ℝ) ζ lam γ :=
    isParameterSeq_simplified_instance zero_lt_one (by norm_num) (by norm_num) (by norm_num)
  let u : ℕ → H := fun n ↦ if n = 1 then (1 / 6 : ℝ) • e₀ else 0
  let v : ℕ → H := fun n ↦ if n = 1 then (1 / 6 : ℝ) • e₀ else 0
  let x : ℕ → H := Nat.rec e₀ fun n xn ↦
    xn + lam n • (precondFBStep M A C (γ n) (xn + u n) (xn + v n) - (xn + v n))
  let y : ℕ → H := fun n ↦ x n + u n
  let z : ℕ → H := fun n ↦ x n + v n
  let p : ℕ → H := fun n ↦ precondFBStep M A C (γ n) (y n) (z n)
  have hnormM_sq : ∀ w : H, MonotoneOperator.metricNorm M w ^ 2 = 2 * ‖w‖ ^ 2 := fun w ↦ by
    rw [MonotoneOperator.metricNorm_sq hM]
    change ⟪w, (2 : ℝ) • w⟫_ℝ = 2 * ‖w‖ ^ 2
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hx0 : x 0 = e₀ := rfl
  have hu0 : u 0 = 0 := by simp [u]
  have hv0 : v 0 = 0 := by simp [v]
  have hp0 : p 0 = (1 / 3 : ℝ) • e₀ := by
    have hγ0 : γ 0 = 1 := by simp [γ]
    have hy0 : y 0 = e₀ := by simp [y, hx0, hu0]
    have hz0 : z 0 = e₀ := by simp [z, hx0, hv0]
    change precondFBStep M A C (γ 0) (y 0) (z 0) = (1 / 3 : ℝ) • e₀
    rw [hγ0, hy0, hz0]
    symm
    rw [eq_precondFBStep_iff hM hA C zero_lt_one, MonotoneOperator.mem_ofFun_iff]
    change (1 / (1 : ℝ)) • ((2 : ℝ) • e₀ - (2 : ℝ) • ((1 / 3 : ℝ) • e₀)) - e₀ = (1 / 3 : ℝ) • e₀
    rw [div_one, one_smul, smul_smul,
      show (2 : ℝ) • e₀ - ((2 : ℝ) * (1 / 3 : ℝ)) • e₀ - e₀ =
        ((2 : ℝ) - 2 * (1 / 3 : ℝ) - 1) • e₀ by
        rw [sub_smul, sub_smul, one_smul]]
    norm_num
  have halg : IsFBDevSeq M A C 1 ζ lam γ x y z p u v := by
    refine ⟨hu0, hv0, fun _ ↦ rfl, fun n ↦ by dsimp only [z, lam, γ]; simp, fun _ ↦ rfl,
      fun _ ↦ rfl, fun n ↦ ?_⟩
    cases n with
    | zero =>
      rw [ellSq_def]
      have hu1 : u 1 = (1 / 6 : ℝ) • e₀ := by simp [u]
      have hv1 : v 1 = (1 / 6 : ℝ) • e₀ := by simp [v]
      have hpx0 : (1 / 3 : ℝ) • e₀ - e₀ = (-2 / 3 : ℝ) • e₀ := by
        rw [show (1 / 3 : ℝ) • e₀ - e₀ = (1 / 3 - 1 : ℝ) • e₀ by rw [sub_smul, one_smul]]
        norm_num
      simp only [lam, γ, ζ, hu1, hv1, hu0, hv0, hp0, hx0, hnormM_sq, div_one, one_mul, sub_self,
        mul_zero, zero_div, smul_zero, sub_zero, add_zero]
      rw [hpx0]
      simp only [norm_smul, Real.norm_eq_abs]
      norm_num
      nlinarith [sq_nonneg ‖e₀‖]
    | succ k =>
      have hu_zero : u (k + 2) = 0 := by simp [u]
      have hv_zero : v (k + 2) = 0 := by simp [v]
      rw [hu_zero, hv_zero, MonotoneOperator.metricNorm_zero, zero_pow two_ne_zero,
        mul_zero, mul_zero, add_zero]
      exact mul_nonneg (hp.ζ_nonneg (k + 1)) (ellSq_nonneg hp (k + 1) _ _ _ _)
  obtain ⟨xStar, hxStar_mem, hxStar_lim⟩ :=
    tendsto_toWeakSpace_zeroSet hM zero_lt_one hA hC ⟨0, hzer_mem⟩ hp halg
  refine ⟨M, 2, 2, 1, 1 / 2, A, C, ζ, lam, γ, x, y, z, p, u, v, hM_ne, he₀,
    by simp [u, he₀], by simp [v, he₀], hM, zero_lt_one, hA, hC, hzer_mem, hp, halg,
    hzer_eq xStar hxStar_mem ▸ hxStar_lim⟩

end NontrivialWitness

end Papers.arxiv_2112_00776
