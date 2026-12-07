module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liwei Zhang, Yule Zhang, Jia Wu, Xiantao
   Xiao, "Solving Stochastic Optimization with Expectation Constraints Efficiently by a
   Stochastic Augmented Lagrangian-Type Algorithm", arXiv:2106.11577v3,
   https://arxiv.org/abs/2106.11577. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_11577.Defs
public import PaperLib.Probability.Martingale.LightTailDrift
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import TauCeti.Probability.Independence.CondExp
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Basic Properties and Dual Multiplier Drift Bounds for SLPMM

Deterministic one-step subproblem optimality and primal displacement bounds, Slater conditional
inner-product inequality, multi-step piecewise Lyapunov drift of the dual multiplier norm, and
expectation and high-probability multiplier bounds for Liwei Zhang, Yule Zhang, Jia Wu, and
Xiantao Xiao, *Solving Stochastic Optimization with Expectation Constraints Efficiently by a
Stochastic Augmented Lagrangian-Type Algorithm* (`arXiv:2106.11577v3`).

## Main declarations

* `Papers.arxiv_2106_11577.opt_x_step_le`, `Papers.arxiv_2106_11577.opt_x_step_self_le`:
  one-step subproblem variational inequalities.
* `Papers.arxiv_2106_11577.norm_slpmmStep_sub_le`: primal step displacement bound in terms of
  `‖λ^k‖` and problem constants.
* `Papers.arxiv_2106_11577.condExp_inner_slpmmDual_G_le`: Slater conditional inner-product
  inequality for `t₂ ≤ t₁`.
* `Papers.arxiv_2106_11577.abs_norm_slpmmDual_succ_sub_le`,
  `Papers.arxiv_2106_11577.condExp_norm_slpmmDual_add_sub_le`: one-step jump bound and `s`-step
  piecewise conditional drift of `‖λ^k‖`.
* `Papers.arxiv_2106_11577.piecewise_drift_bound_eq_psi`,
  `Papers.arxiv_2106_11577.piecewise_drift_tail_eq_phi`,
  `Papers.arxiv_2106_11577.integral_norm_slpmmDual_le_psi`,
  `Papers.arxiv_2106_11577.measureReal_norm_slpmmDual_ge_le`: expected and exponential-tail
  bounds on `‖λ^k‖`.

## Source correspondence

* Section 2 (``, ``, ``):
  `opt_x_step_le`, `opt_x_step_self_le`.
* Section 2 (``): `norm_slpmmStep_sub_le` (proved directly from the first-order
  variational inequality without requiring `2 α - p κ_g^2 σ > 0`).
* Section 2 (``): `condExp_inner_slpmmDual_G_le` (generalized from `t₂ ≤ t₁ - 1`
  to all `t₂ ≤ t₁`).
* Section 2 (``, ``, ``):
  `abs_norm_slpmmDual_succ_sub_le`, `condExp_norm_slpmmDual_add_sub_le`.
* Section 2 (``, ``, ``,
  ``): `integral_norm_slpmmDual_le_psi`, `measureReal_norm_slpmmDual_ge_le`.

## Formalization Notes

Lemma 5 (``) in `arXiv:2106.11577v3` states its jump and drift hypotheses for
`t ≥ 1` rather than `t ≥ 0`; `integral_norm_slpmmDual_le_psi` and
`measureReal_norm_slpmmDual_ge_le` supply Lemma 4 (``) for all `k : ℕ` (`0 ≤ k`)
into `ProbabilityTheory.integral_le_of_piecewise_drift` and
`ProbabilityTheory.measureReal_ge_le_of_piecewise_drift`. See `README.md#formalization-notes`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2106_11577

/-! ### Internal Euclidean helpers -/

section Helpers

private lemma nonempty_of_prob {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] : Nonempty Ω := by
  by_contra! hemp
  have h0 : P Set.univ = 0 := by simp [Set.univ_eq_empty_iff.mpr hemp]
  exact one_ne_zero ((measure_univ (μ := P)).symm.trans h0)

private lemma euclidean_norm_sq_eq_sum {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    ‖y‖ ^ 2 = ∑ i : Fin m, (y.ofLp i) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

private lemma sum_abs_ofLp_le_sqrt_mul_norm {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    ∑ i : Fin m, |y.ofLp i| ≤ Real.sqrt (m : ℝ) * ‖y‖ := by
  let ones : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun _ : Fin m ↦ (1 : ℝ)
  let absY : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i : Fin m ↦ |y.ofLp i|
  have h_inner : ⟪ones, absY⟫_ℝ = ∑ i : Fin m, |y.ofLp i| := by
    rw [PiLp.inner_apply]
    simp [ones, absY]
  have h_ones : ‖ones‖ = Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg ones), euclidean_norm_sq_eq_sum]
    simp [ones]
  have h_absY : ‖absY‖ = ‖y‖ := by
    rw [← Real.sqrt_sq (norm_nonneg absY), ← Real.sqrt_sq (norm_nonneg y),
      euclidean_norm_sq_eq_sum, euclidean_norm_sq_eq_sum]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
    simp [absY, sq_abs]
  calc ∑ i : Fin m, |y.ofLp i|
      = ⟪ones, absY⟫_ℝ := h_inner.symm
    _ ≤ ‖ones‖ * ‖absY‖ := real_inner_le_norm ones absY
    _ = Real.sqrt (m : ℝ) * ‖y‖ := by rw [h_ones, h_absY]

private lemma norm_le_sum_ofLp_of_nonneg {m : ℕ} {y : EuclideanSpace ℝ (Fin m)}
    (hy : ∀ i : Fin m, 0 ≤ y.ofLp i) :
    ‖y‖ ≤ ∑ i : Fin m, y.ofLp i := by
  have hsum_nn : 0 ≤ ∑ i : Fin m, y.ofLp i := Finset.sum_nonneg fun i _ ↦ hy i
  have hsq : ∀ s : Finset (Fin m), ∑ i ∈ s, (y.ofLp i) ^ 2 ≤ (∑ i ∈ s, y.ofLp i) ^ 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hs_nn : 0 ≤ ∑ i ∈ s, y.ofLp i := Finset.sum_nonneg fun i _ ↦ hy i
      have ha_nn : 0 ≤ y.ofLp a := hy a
      nlinarith
  rw [← Real.sqrt_sq (norm_nonneg y), ← Real.sqrt_sq hsum_nn, euclidean_norm_sq_eq_sum]
  exact Real.sqrt_le_sqrt (hsq Finset.univ)

private lemma two_mul_max_zero_mul_sub_le (a b : ℝ) :
    2 * max a 0 * (b - a) ≤ (max b 0) ^ 2 - (max a 0) ^ 2 := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
    norm_num
  · rw [max_eq_right ha, max_eq_left hb]
    nlinarith [sq_nonneg b]
  · rw [max_eq_left ha, max_eq_right hb]
    nlinarith [sq_nonneg a]
  · rw [max_eq_left ha, max_eq_left hb]
    nlinarith [sq_nonneg (b - a)]

private lemma max_zero_sq_le_sq_of_le {a b : ℝ} (hab : a ≤ b) :
    (max a 0) ^ 2 ≤ b ^ 2 := by
  rcases le_total a 0 with ha | ha
  · rw [max_eq_right ha, zero_pow two_ne_zero]
    exact sq_nonneg b
  · rw [max_eq_left ha]
    exact pow_le_pow_left₀ ha hab 2

private lemma inner_three_point {n : ℕ} (α : ℝ) (xk xk1 z : EuclideanSpace ℝ (Fin n)) :
    α * ⟪xk1 - xk, z - xk1⟫_ℝ =
      (α / 2) * (‖z - xk‖ ^ 2 - ‖z - xk1‖ ^ 2 - ‖xk1 - xk‖ ^ 2) := by
  have hsplit : z - xk = (z - xk1) + (xk1 - xk) := by abel
  have hsq : ‖z - xk‖ ^ 2 = ‖z - xk1‖ ^ 2 + 2 * ⟪xk1 - xk, z - xk1⟫_ℝ + ‖xk1 - xk‖ ^ 2 := by
    rw [hsplit, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq (z - xk1),
      ← real_inner_self_eq_norm_sq (xk1 - xk), inner_add_left, inner_add_right, inner_add_right,
      real_inner_comm (z - xk1) (xk1 - xk)]
    ring
  rw [show ‖z - xk‖ ^ 2 - ‖z - xk1‖ ^ 2 - ‖xk1 - xk‖ ^ 2 = 2 * ⟪xk1 - xk, z - xk1⟫_ℝ by linarith]
  ring

end Helpers

/-! ### Subproblem optimality inequalities and primal step bound -/

section SubproblemBounds

variable {n p : ℕ}

/-- One-step variational inequality for the primal-dual SLPMM update at an arbitrary comparison
point `z ∈ C`. -/
theorem opt_x_step_le {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (xk : EuclideanSpace ℝ (Fin n)) (lamk : EuclideanSpace ℝ (Fin p))
    (v0k : EuclideanSpace ℝ (Fin n)) (gk : EuclideanSpace ℝ (Fin p))
    (vk : Fin p → EuclideanSpace ℝ (Fin n))
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ C) :
    let xk1 := slpmmStep C σ α xk lamk v0k gk vk
    let lamk1 := slpmmDualStep σ lamk gk vk xk xk1
    ⟪v0k, xk1 - xk⟫_ℝ + (1 / (2 * σ)) * ‖lamk1‖ ^ 2 + (α / 2) * ‖xk1 - xk‖ ^ 2 ≤
      ⟪v0k, z - xk⟫_ℝ +
        (1 / (2 * σ)) *
          ∑ i : Fin p, (max (lamk.ofLp i + σ * (gk.ofLp i + ⟪vk i, z - xk⟫_ℝ)) 0) ^ 2 +
        (α / 2) * (‖z - xk‖ ^ 2 - ‖z - xk1‖ ^ 2) := by
  intro xk1 lamk1
  have hxk1_mem : xk1 ∈ C := slpmmStep_mem hC_ne hC_comp hC_conv hσ hα xk lamk v0k gk vk
  have hmin : IsMinOn (slpmmSubObj σ α xk lamk v0k gk vk) C xk1 :=
    isMinOn_slpmmStep hC_ne hC_comp hC_conv hσ hα xk lamk v0k gk vk
  have hvi := (isMinOn_slpmmSubObj_iff hC_conv hσ hα.le xk lamk v0k gk vk hxk1_mem).mp hmin z hz
  rw [slpmmSubGrad_def, inner_add_left, inner_add_left, sum_inner, inner_smul_left,
    RCLike.conj_to_real] at hvi
  have hv0 : ⟪v0k, z - xk1⟫_ℝ = ⟪v0k, z - xk⟫_ℝ - ⟪v0k, xk1 - xk⟫_ℝ := by
    rw [← inner_sub_right]
    congr 1
    abel
  have hprox := inner_three_point α xk xk1 z
  have hlam_sq : ‖lamk1‖ ^ 2 =
      ∑ i : Fin p, (max (lamk.ofLp i + σ * (gk.ofLp i + ⟪vk i, xk1 - xk⟫_ℝ)) 0) ^ 2 := by
    rw [euclidean_norm_sq_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [slpmmDualStep_ofLp_apply]
  have hsum_le :
      ∑ i : Fin p,
        ⟪max (lamk.ofLp i + σ * (gk.ofLp i + ⟪vk i, xk1 - xk⟫_ℝ)) 0 • vk i, z - xk1⟫_ℝ ≤
      (1 / (2 * σ)) *
        (∑ i : Fin p, (max (lamk.ofLp i + σ * (gk.ofLp i + ⟪vk i, z - xk⟫_ℝ)) 0) ^ 2 -
          ‖lamk1‖ ^ 2) := by
    rw [hlam_sq, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real]
    set a := lamk.ofLp i + σ * (gk.ofLp i + ⟪vk i, xk1 - xk⟫_ℝ)
    set b := lamk.ofLp i + σ * (gk.ofLp i + ⟪vk i, z - xk⟫_ℝ)
    have hba : b - a = σ * ⟪vk i, z - xk1⟫_ℝ := by
      dsimp only [a, b]
      rw [show z - xk1 = (z - xk) - (xk1 - xk) by abel,
        inner_sub_right (vk i) (z - xk) (xk1 - xk)]
      ring
    have hstep := two_mul_max_zero_mul_sub_le a b
    have hpos : 0 < 1 / (2 * σ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hstep hpos.le
    have hleft : (1 / (2 * σ)) * (2 * max a 0 * (b - a)) = max a 0 * ⟪vk i, z - xk1⟫_ℝ := by
      rw [hba]
      field_simp [hσ.ne']
    linarith
  linarith

/-- Specialization of `opt_x_step_le` to `z = xk`. -/
theorem opt_x_step_self_le {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    {xk : EuclideanSpace ℝ (Fin n)} (hxk : xk ∈ C)
    (lamk : EuclideanSpace ℝ (Fin p)) (v0k : EuclideanSpace ℝ (Fin n))
    (gk : EuclideanSpace ℝ (Fin p)) (vk : Fin p → EuclideanSpace ℝ (Fin n)) :
    let xk1 := slpmmStep C σ α xk lamk v0k gk vk
    let lamk1 := slpmmDualStep σ lamk gk vk xk xk1
    ⟪v0k, xk1 - xk⟫_ℝ + (1 / (2 * σ)) * ‖lamk1‖ ^ 2 + α * ‖xk1 - xk‖ ^ 2 ≤
      (1 / (2 * σ)) * ∑ i : Fin p, (max (lamk.ofLp i + σ * gk.ofLp i) 0) ^ 2 := by
  intro xk1 lamk1
  have h := opt_x_step_le hC_ne hC_comp hC_conv hσ hα xk lamk v0k gk vk hxk
  dsimp only at h
  simp only [sub_self, inner_zero_right, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_sub, add_zero, zero_add] at h
  rw [norm_sub_rev xk xk1] at h
  linarith

/-- Bound on the primal step norm `‖x^{k+1} - x^k‖` in terms of `‖λ^k‖` and problem bounds. -/
theorem norm_slpmmStep_sub_le {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    {xk : EuclideanSpace ℝ (Fin n)} (hxk : xk ∈ C)
    {κf νg κg : ℝ}
    (lamk : EuclideanSpace ℝ (Fin p)) (v0k : EuclideanSpace ℝ (Fin n))
    (gk : EuclideanSpace ℝ (Fin p)) (vk : Fin p → EuclideanSpace ℝ (Fin n))
    (hv0k : ‖v0k‖ ≤ κf) (hgk : ‖gk‖ ≤ νg) (hvk : ∀ i : Fin p, ‖vk i‖ ≤ κg)
    (hκg : 0 ≤ κg) :
    ‖slpmmStep C σ α xk lamk v0k gk vk - xk‖ ≤
      (1 / α) * (κf + Real.sqrt (p : ℝ) * κg * ‖lamk‖ + Real.sqrt (p : ℝ) * νg * κg * σ) := by
  have hκf : 0 ≤ κf := (norm_nonneg _).trans hv0k
  have hνg : 0 ≤ νg := (norm_nonneg _).trans hgk
  set xk1 := slpmmStep C σ α xk lamk v0k gk vk
  rcases eq_or_lt_of_le (norm_nonneg (xk1 - xk)) with h0 | hpos
  · rw [← h0]
    positivity
  · have hxk1_mem : xk1 ∈ C := slpmmStep_mem hC_ne hC_comp hC_conv hσ hα xk lamk v0k gk vk
    have hmin : IsMinOn (slpmmSubObj σ α xk lamk v0k gk vk) C xk1 :=
      isMinOn_slpmmStep hC_ne hC_comp hC_conv hσ hα xk lamk v0k gk vk
    have hvi :=
      (isMinOn_slpmmSubObj_iff hC_conv hσ hα.le xk lamk v0k gk vk hxk1_mem).mp hmin xk hxk
    rw [slpmmSubGrad_def, inner_add_left, inner_add_left, sum_inner, inner_smul_left,
      RCLike.conj_to_real, show xk - xk1 = -(xk1 - xk) by abel] at hvi
    have hquad : ⟪xk1 - xk, -(xk1 - xk)⟫_ℝ = -‖xk1 - xk‖ ^ 2 := by
      rw [inner_neg_right, real_inner_self_eq_norm_sq]
    rw [hquad] at hvi
    have hv0_bd : ⟪v0k, -(xk1 - xk)⟫_ℝ ≤ κf * ‖xk1 - xk‖ := by
      calc ⟪v0k, -(xk1 - xk)⟫_ℝ
          ≤ ‖v0k‖ * ‖-(xk1 - xk)‖ := real_inner_le_norm _ _
        _ = ‖v0k‖ * ‖xk1 - xk‖ := by rw [norm_neg]
        _ ≤ κf * ‖xk1 - xk‖ := mul_le_mul_of_nonneg_right hv0k hpos.le
    have hcoord : ∀ i : Fin p,
        ⟪max (lamk.ofLp i + σ * (gk.ofLp i + ⟪vk i, xk1 - xk⟫_ℝ)) 0 • vk i, -(xk1 - xk)⟫_ℝ ≤
          (|lamk.ofLp i| + σ * |gk.ofLp i|) * (κg * ‖xk1 - xk‖) := fun i ↦ by
      rw [inner_smul_left, RCLike.conj_to_real, inner_neg_right]
      set u := ⟪vk i, xk1 - xk⟫_ℝ
      rcases le_or_gt 0 u with hu | hu
      · have hnonpos : max (lamk.ofLp i + σ * (gk.ofLp i + u)) 0 * (-u) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) (neg_nonpos.mpr hu)
        exact hnonpos.trans (by positivity)
      · have hle1 : lamk.ofLp i + σ * (gk.ofLp i + u) ≤ |lamk.ofLp i| + σ * |gk.ofLp i| := by
          have h1 := le_abs_self (lamk.ofLp i)
          have h2 := le_abs_self (gk.ofLp i)
          nlinarith
        have hmax_le : max (lamk.ofLp i + σ * (gk.ofLp i + u)) 0 ≤
            |lamk.ofLp i| + σ * |gk.ofLp i| :=
          max_le hle1 (by positivity)
        have hu_le : -u ≤ κg * ‖xk1 - xk‖ := by
          have hcs : |u| ≤ ‖vk i‖ * ‖xk1 - xk‖ := abs_real_inner_le_norm _ _
          have hvk_mul : ‖vk i‖ * ‖xk1 - xk‖ ≤ κg * ‖xk1 - xk‖ :=
            mul_le_mul_of_nonneg_right (hvk i) hpos.le
          linarith [(abs_le.mp hcs).1]
        exact mul_le_mul hmax_le hu_le (by linarith) (by positivity)
    have hsum_bd :
        ∑ i : Fin p,
          ⟪max (lamk.ofLp i + σ * (gk.ofLp i + ⟪vk i, xk1 - xk⟫_ℝ)) 0 • vk i, -(xk1 - xk)⟫_ℝ ≤
        (Real.sqrt (p : ℝ) * κg * ‖lamk‖ + Real.sqrt (p : ℝ) * νg * κg * σ) * ‖xk1 - xk‖ := by
      refine (Finset.sum_le_sum fun i _ ↦ hcoord i).trans ?_
      rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 := sum_abs_ofLp_le_sqrt_mul_norm lamk
      have h2 : ∑ i : Fin p, |gk.ofLp i| ≤ Real.sqrt (p : ℝ) * νg :=
        (sum_abs_ofLp_le_sqrt_mul_norm gk).trans
          (mul_le_mul_of_nonneg_left hgk (Real.sqrt_nonneg _))
      have hsum2 : ∑ i : Fin p, |lamk.ofLp i| + σ * ∑ i : Fin p, |gk.ofLp i| ≤
          Real.sqrt (p : ℝ) * ‖lamk‖ + σ * (Real.sqrt (p : ℝ) * νg) := by
        linarith [mul_le_mul_of_nonneg_left h2 hσ.le]
      calc (∑ i : Fin p, |lamk.ofLp i| + σ * ∑ i : Fin p, |gk.ofLp i|) * (κg * ‖xk1 - xk‖)
          ≤ (Real.sqrt (p : ℝ) * ‖lamk‖ + σ * (Real.sqrt (p : ℝ) * νg)) * (κg * ‖xk1 - xk‖) :=
            mul_le_mul_of_nonneg_right hsum2 (mul_nonneg hκg hpos.le)
        _ = (Real.sqrt (p : ℝ) * κg * ‖lamk‖ + Real.sqrt (p : ℝ) * νg * κg * σ) * ‖xk1 - xk‖ := by
            ring
    have hsq : α * ‖xk1 - xk‖ * ‖xk1 - xk‖ ≤
        (κf + Real.sqrt (p : ℝ) * κg * ‖lamk‖ + Real.sqrt (p : ℝ) * νg * κg * σ) * ‖xk1 - xk‖ := by
      have : α * ‖xk1 - xk‖ ^ 2 ≤
          (κf + Real.sqrt (p : ℝ) * κg * ‖lamk‖ + Real.sqrt (p : ℝ) * νg * κg * σ) *
            ‖xk1 - xk‖ := by
        linarith
      simpa [sq, mul_assoc] using this
    have hlin := le_of_mul_le_mul_right hsq hpos
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hα]
    exact hlin

end SubproblemBounds

/-! ### Slater conditional inner-product inequality -/

section SlaterCondExp

variable {n p : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ] [mΩ : MeasurableSpace Ω]

private lemma integrable_inner_of_indep {P : Measure Ω} [IsProbabilityMeasure P]
    {Pξ : Measure Ξ} (ℱ : Filtration ℕ mΩ) (t : ℕ)
    {X : Ω → EuclideanSpace ℝ (Fin p)} {Y : Ω → Ξ}
    {H : Ξ → EuclideanSpace ℝ (Fin p)}
    (hX_meas : Measurable[ℱ t] X) (hX_int : Integrable X P)
    (hY_meas : Measurable Y) (hindep : Indep (MeasurableSpace.comap Y inferInstance) (ℱ t) P)
    (hY_map : Measure.map Y P = Pξ)
    (hH_meas : Measurable H) (hH_int : Integrable H Pξ) :
    Integrable (fun ω ↦ ⟪X ω, H (Y ω)⟫_ℝ) P := by
  have hX' : Measurable X := hX_meas.mono (ℱ.le t) le_rfl
  have hXY : Measurable fun ω ↦ (X ω, Y ω) := hX'.prodMk hY_meas
  have hprod : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod Pξ := by
    have h := TauCeti.Probability.map_restrict_prodMk_eq_prod_of_indep (ℱ.le t) hX_meas hY_meas
      hindep MeasurableSet.univ
    simpa [Measure.restrict_univ, hY_map] using h
  let f : EuclideanSpace ℝ (Fin p) × Ξ → ℝ := fun q ↦ ⟪q.1, H q.2⟫_ℝ
  have hf_meas : StronglyMeasurable f :=
    (continuous_inner.measurable.comp
      (measurable_fst.prodMk (hH_meas.comp measurable_snd))).stronglyMeasurable
  have hnorm_X : Integrable (fun lam : EuclideanSpace ℝ (Fin p) ↦ ‖lam‖) (P.map X) := by
    rw [integrable_map_measure continuous_norm.stronglyMeasurable.aestronglyMeasurable
      hX'.aemeasurable]
    exact hX_int.norm
  have hnorm_H : Integrable (fun z : Ξ ↦ ‖H z‖) Pξ := hH_int.norm
  have hdom : Integrable (fun q : EuclideanSpace ℝ (Fin p) × Ξ ↦ ‖q.1‖ * ‖H q.2‖)
      ((P.map X).prod Pξ) := hnorm_X.mul_prod hnorm_H
  have hf_prod : Integrable f ((P.map X).prod Pξ) :=
    hdom.mono' hf_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q ↦ norm_inner_le_norm q.1 (H q.2))
  rw [← hprod, integrable_map_measure hf_meas.aestronglyMeasurable hXY.aemeasurable] at hf_prod
  exact hf_prod

/-- Under Slater's condition, for `t₂ ≤ t₁`, the conditional expectation of
`⟪λ^{t₁}, G(x̂, ξ^{t₁})⟫` given `ℱ_{t₂}` is bounded above by `-ε₀ E[‖λ^{t₁}‖ | ℱ_{t₂}]`. -/
theorem condExp_inner_slpmmDual_G_le {P : Measure Ω} [IsProbabilityMeasure P]
    {Pξ : Measure Ξ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p)}
    {v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n)}
    (hG_meas : Measurable (Function.uncurry G))
    (hv0_meas : Measurable (Function.uncurry v0))
    (hv_meas : ∀ i : Fin p, Measurable (Function.uncurry fun x z ↦ v x z i))
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) (x0 : EuclideanSpace ℝ (Fin n))
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ k, Measurable (ξ k))
    (hξ_indep : iIndepFun ξ P) (hξ_ident : ∀ k, Measure.map (ξ k) P = Pξ)
    {xHat : EuclideanSpace ℝ (Fin n)} {ε0 : ℝ} (hε0 : 0 < ε0)
    (hslater : ∀ i : Fin p, (gVec Pξ G xHat).ofLp i ≤ -ε0)
    (hG_int : Integrable (G xHat) Pξ)
    {t₁ t₂ : ℕ} (ht : t₂ ≤ t₁)
    (hlam_int : Integrable (slpmmDual C G v0 v σ α x0 ξ t₁) P) :
    P[fun ω ↦ ⟪slpmmDual C G v0 v σ α x0 ξ t₁ ω, G xHat (ξ t₁ ω)⟫_ℝ |
        prefixFiltration ξ hξ t₂] ≤ᵐ[P]
      fun ω ↦ -ε0 * P[fun ω' ↦ ‖slpmmDual C G v0 v σ α x0 ξ t₁ ω'‖ |
        prefixFiltration ξ hξ t₂] ω := by
  let ℱ := prefixFiltration ξ hξ
  let lam := slpmmDual C G v0 v σ α x0 ξ t₁
  have hlam_meas : Measurable[ℱ t₁] lam :=
    (measurable_slpmmState hC_ne hC_comp hC_conv hG_meas hv0_meas hv_meas hσ hα x0 hξ t₁).snd
  have hGxHat_meas : Measurable (G xHat) := hG_meas.comp (measurable_const.prodMk measurable_id)
  have hindep : Indep (MeasurableSpace.comap (ξ t₁) inferInstance) (ℱ t₁) P :=
    (hξ_indep.indep_prefixFiltration hξ t₁).symm
  let f : EuclideanSpace ℝ (Fin p) × Ξ → ℝ := fun q ↦ ⟪q.1, G xHat q.2⟫_ℝ
  have hf_meas : StronglyMeasurable f :=
    (continuous_inner.measurable.comp
      (measurable_fst.prodMk (hGxHat_meas.comp measurable_snd))).stronglyMeasurable
  have hint : Integrable (fun ω ↦ f (lam ω, ξ t₁ ω)) P :=
    integrable_inner_of_indep ℱ t₁ hlam_meas hlam_int (hξ t₁) hindep (hξ_ident t₁)
      hGxHat_meas hG_int
  have hce1 := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (ℱ.le t₁) hlam_meas (hξ t₁) hindep hf_meas hint
  have hpt : ∀ y : EuclideanSpace ℝ (Fin p), (∀ i, 0 ≤ y.ofLp i) →
      (∫ z, ⟪y, G xHat z⟫_ℝ ∂Pξ) ≤ -ε0 * ‖y‖ := fun y hy ↦ by
    have hlin : (∫ z, ⟪y, G xHat z⟫_ℝ ∂Pξ) = ⟪y, gVec Pξ G xHat⟫_ℝ := by
      let clm : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ := innerSL ℝ y
      simpa [clm, gVec_def] using (clm.integral_comp_comm hG_int)
    rw [hlin, PiLp.inner_apply]
    have hsum1 : ∑ i : Fin p, (gVec Pξ G xHat).ofLp i * y.ofLp i ≤
        ∑ i : Fin p, (-ε0) * y.ofLp i :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hslater i) (hy i)
    rw [← Finset.mul_sum] at hsum1
    have hsum2 : -ε0 * ∑ i : Fin p, y.ofLp i ≤ -ε0 * ‖y‖ := by
      have hle := norm_le_sum_ofLp_of_nonneg hy
      nlinarith
    exact (le_of_eq (Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm])).trans (hsum1.trans hsum2)
  have hstep1 : P[fun ω ↦ f (lam ω, ξ t₁ ω) | ℱ t₁] ≤ᵐ[P] fun ω ↦ -ε0 * ‖lam ω‖ := by
    filter_upwards [hce1] with ω hω
    rw [hω, hξ_ident t₁]
    exact hpt (lam ω) (slpmmDual_ofLp_nonneg C G v0 v σ α x0 ξ t₁ ω)
  have hm21 : ℱ t₂ ≤ ℱ t₁ := ℱ.mono ht
  have htower := condExp_condExp_of_le (μ := P) hm21 (ℱ.le t₁) (f := fun ω ↦ f (lam ω, ξ t₁ ω))
  have hmono := condExp_mono (m := ℱ t₂) integrable_condExp (hlam_int.norm.const_mul (-ε0)) hstep1
  have hsmul := condExp_smul (μ := P) (m := ℱ t₂) (-ε0) (fun ω ↦ ‖lam ω‖)
  filter_upwards [htower.symm, hmono, hsmul] with ω h1 h2 h3
  have h3' : P[fun ω' ↦ -ε0 * ‖lam ω'‖ | ℱ t₂] ω = -ε0 * P[fun ω' ↦ ‖lam ω'‖ | ℱ t₂] ω := h3
  linarith

end SlaterCondExp

/-! ### Dual multiplier increment bound and piecewise Lyapunov drift -/

section DualDrift

variable {n p : ℕ} {Ξ Ω : Type*}

private lemma abs_norm_slpmmDualStep_sub_le {σ νg κg R : ℝ} (hσ : 0 < σ)
    {lam gk : EuclideanSpace ℝ (Fin p)} {vk : Fin p → EuclideanSpace ℝ (Fin n)}
    {xk xk1 : EuclideanSpace ℝ (Fin n)}
    (hlam : lam ∈ ProperCone.nonnegOrthant (Fin p))
    (hgk : ‖gk‖ ≤ νg) (hvk : ∀ i : Fin p, ‖vk i‖ ≤ κg)
    (hdx : ‖xk1 - xk‖ ≤ R) (hκg : 0 ≤ κg) :
    |‖slpmmDualStep σ lam gk vk xk xk1‖ - ‖lam‖| ≤ σ * beta0 p νg κg R := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hdx
  let K := ProperCone.nonnegOrthant (Fin p)
  let w : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 fun i : Fin p ↦ ⟪vk i, xk1 - xk⟫_ℝ
  let u : EuclideanSpace ℝ (Fin p) := lam + σ • (gk + w)
  have hw_le : ‖w‖ ≤ Real.sqrt (p : ℝ) * κg * R := by
    have hnn : 0 ≤ Real.sqrt (p : ℝ) * κg * R := by positivity
    rw [← Real.sqrt_sq (norm_nonneg w), ← Real.sqrt_sq hnn, euclidean_norm_sq_eq_sum]
    refine Real.sqrt_le_sqrt ?_
    have hcoord : ∀ i : Fin p, (w.ofLp i) ^ 2 ≤ (κg * R) ^ 2 := fun i ↦ by
      have hcs : |w.ofLp i| ≤ κg * R := by
        dsimp only [w]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hvk i) hdx (norm_nonneg _) hκg)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
    calc ∑ i : Fin p, (w.ofLp i) ^ 2
        ≤ ∑ _i : Fin p, (κg * R) ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (p : ℝ) * (κg * R) ^ 2 := by simp
      _ = (Real.sqrt (p : ℝ) * κg * R) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
          ring
  have hproj_lip : ‖K.proj u - K.proj lam‖ ≤ ‖u - lam‖ := by
    simpa [dist_eq_norm] using (ProperCone.lipschitzWith_one_proj K).dist_le_mul u lam
  have hproj_lam : K.proj lam = lam := ProperCone.proj_of_mem hlam
  have hstep_eq : slpmmDualStep σ lam gk vk xk xk1 = K.proj u := rfl
  have hu_sub : ‖u - lam‖ ≤ σ * beta0 p νg κg R := by
    have hsub : u - lam = σ • (gk + w) := add_sub_cancel_left lam _
    rw [hsub, norm_smul, Real.norm_of_nonneg hσ.le, beta0_def]
    exact mul_le_mul_of_nonneg_left ((norm_add_le gk w).trans (by linarith)) hσ.le
  calc |‖slpmmDualStep σ lam gk vk xk xk1‖ - ‖lam‖|
      ≤ ‖slpmmDualStep σ lam gk vk xk xk1 - lam‖ := abs_norm_sub_norm_le _ _
    _ = ‖K.proj u - K.proj lam‖ := by rw [hstep_eq, hproj_lam]
    _ ≤ ‖u - lam‖ := hproj_lip
    _ ≤ σ * beta0 p νg κg R := hu_sub

/-- One-step bounded-increment property `|‖λ^{k+1}‖ - ‖λ^k‖| ≤ σ β₀` of the SLPMM dual process. -/
theorem abs_norm_slpmmDual_succ_sub_le {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {R : ℝ} (hC_diam : ∀ x' ∈ C, ∀ x'' ∈ C, ‖x' - x''‖ ≤ R)
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p)}
    (v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    {v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n)}
    {νg κg : ℝ} (hG_bdd : ∀ x ∈ C, ∀ z, ‖G x z‖ ≤ νg)
    (hv_bdd : ∀ x ∈ C, ∀ z (i : Fin p), ‖v x z i‖ ≤ κg) (hκg : 0 ≤ κg)
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    {x0 : EuclideanSpace ℝ (Fin n)} (hx0 : x0 ∈ C)
    (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    |‖slpmmDual C G v0 v σ α x0 ξ (k + 1) ω‖ - ‖slpmmDual C G v0 v σ α x0 ξ k ω‖| ≤
      σ * beta0 p νg κg R := by
  have hxk : slpmmPrimal C G v0 v σ α x0 ξ k ω ∈ C :=
    slpmmPrimal_mem hC_ne hC_comp hC_conv G v0 v hσ hα hx0 ξ k ω
  have hxk1 : slpmmPrimal C G v0 v σ α x0 ξ (k + 1) ω ∈ C :=
    slpmmPrimal_mem hC_ne hC_comp hC_conv G v0 v hσ hα hx0 ξ (k + 1) ω
  rw [slpmmDual_succ]
  exact abs_norm_slpmmDualStep_sub_le hσ
    (slpmmDual_mem_nonnegOrthant C G v0 v σ α x0 ξ k ω)
    (hG_bdd _ hxk (ξ k ω)) (hv_bdd _ hxk (ξ k ω))
    (hC_diam _ hxk1 _ hxk) hκg

private lemma abs_norm_slpmmDual_add_sub_le {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {R : ℝ} (hC_diam : ∀ x' ∈ C, ∀ x'' ∈ C, ‖x' - x''‖ ≤ R)
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p)}
    (v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    {v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n)}
    {νg κg : ℝ} (hG_bdd : ∀ x ∈ C, ∀ z, ‖G x z‖ ≤ νg)
    (hv_bdd : ∀ x ∈ C, ∀ z (i : Fin p), ‖v x z i‖ ≤ κg) (hκg : 0 ≤ κg)
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    {x0 : EuclideanSpace ℝ (Fin n)} (hx0 : x0 ∈ C)
    (ξ : ℕ → Ω → Ξ) (k m : ℕ) (ω : Ω) :
    |‖slpmmDual C G v0 v σ α x0 ξ (k + m) ω‖ - ‖slpmmDual C G v0 v σ α x0 ξ k ω‖| ≤
      (m : ℝ) * (σ * beta0 p νg κg R) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := abs_norm_slpmmDual_succ_sub_le hC_ne hC_comp hC_conv hC_diam v0 hG_bdd hv_bdd
      hκg hσ hα hx0 ξ (k + m) ω
    have htri :
        |‖slpmmDual C G v0 v σ α x0 ξ (k + (m + 1)) ω‖ -
          ‖slpmmDual C G v0 v σ α x0 ξ k ω‖| ≤
        |‖slpmmDual C G v0 v σ α x0 ξ (k + m + 1) ω‖ -
          ‖slpmmDual C G v0 v σ α x0 ξ (k + m) ω‖| +
        |‖slpmmDual C G v0 v σ α x0 ξ (k + m) ω‖ -
          ‖slpmmDual C G v0 v σ α x0 ξ k ω‖| := by
      simpa only [show k + (m + 1) = k + m + 1 by omega, sub_add_sub_cancel] using
        abs_add_le
          (‖slpmmDual C G v0 v σ α x0 ξ (k + m + 1) ω‖ -
            ‖slpmmDual C G v0 v σ α x0 ξ (k + m) ω‖)
          (‖slpmmDual C G v0 v σ α x0 ξ (k + m) ω‖ -
            ‖slpmmDual C G v0 v σ α x0 ξ k ω‖)
    push_cast
    linarith

private lemma norm_slpmmDual_le {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {R : ℝ} (hC_diam : ∀ x' ∈ C, ∀ x'' ∈ C, ‖x' - x''‖ ≤ R)
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p)}
    (v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    {v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n)}
    {νg κg : ℝ} (hG_bdd : ∀ x ∈ C, ∀ z, ‖G x z‖ ≤ νg)
    (hv_bdd : ∀ x ∈ C, ∀ z (i : Fin p), ‖v x z i‖ ≤ κg) (hκg : 0 ≤ κg)
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    {x0 : EuclideanSpace ℝ (Fin n)} (hx0 : x0 ∈ C)
    (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    ‖slpmmDual C G v0 v σ α x0 ξ k ω‖ ≤ (k : ℝ) * (σ * beta0 p νg κg R) := by
  have h := abs_norm_slpmmDual_add_sub_le hC_ne hC_comp hC_conv hC_diam v0 hG_bdd hv_bdd hκg
    hσ hα hx0 ξ 0 k ω
  simpa using h

private lemma integrable_slpmmDual_of_bdd [MeasurableSpace Ξ] [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P]
    {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {R : ℝ} (hC_diam : ∀ x' ∈ C, ∀ x'' ∈ C, ‖x' - x''‖ ≤ R)
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p)}
    {v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n)}
    (hG_meas : Measurable (Function.uncurry G))
    (hv0_meas : Measurable (Function.uncurry v0))
    (hv_meas : ∀ i : Fin p, Measurable (Function.uncurry fun x z ↦ v x z i))
    {νg κg : ℝ} (hG_bdd : ∀ x ∈ C, ∀ z, ‖G x z‖ ≤ νg)
    (hv_bdd : ∀ x ∈ C, ∀ z (i : Fin p), ‖v x z i‖ ≤ κg) (hκg : 0 ≤ κg)
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    {x0 : EuclideanSpace ℝ (Fin n)} (hx0 : x0 ∈ C)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ j, Measurable (ξ j)) (k : ℕ) :
    Integrable (slpmmDual C G v0 v σ α x0 ξ k) P := by
  have hmeas : Measurable (slpmmDual C G v0 v σ α x0 ξ k) :=
    ((measurable_slpmmState hC_ne hC_comp hC_conv hG_meas hv0_meas hv_meas hσ hα x0 hξ k).snd).mono
      ((prefixFiltration ξ hξ).le k) le_rfl
  refine Integrable.of_bound hmeas.stronglyMeasurable.aestronglyMeasurable
    ((k : ℝ) * (σ * beta0 p νg κg R)) (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact norm_slpmmDual_le hC_ne hC_comp hC_conv hC_diam v0 hG_bdd hv_bdd hκg hσ hα hx0 ξ k ω

private lemma slpmmDual_norm_sq_step_le {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {R : ℝ} (hC_diam : ∀ x' ∈ C, ∀ x'' ∈ C, ‖x' - x''‖ ≤ R)
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p)}
    {v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n)}
    {νg κf : ℝ} (hG_bdd : ∀ x ∈ C, ∀ z, ‖G x z‖ ≤ νg)
    (hv0_bdd : ∀ x ∈ C, ∀ z, ‖v0 x z‖ ≤ κf)
    (hv_sub : ∀ x ∈ C, ∀ y ∈ C, ∀ z (i : Fin p),
      (G x z).ofLp i + ⟪v x z i, y - x⟫_ℝ ≤ (G y z).ofLp i)
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    {x0 xHat : EuclideanSpace ℝ (Fin n)} (hx0 : x0 ∈ C) (hxHat : xHat ∈ C)
    (ξ : ℕ → Ω → Ξ) (j : ℕ) (ω : Ω) :
    ‖slpmmDual C G v0 v σ α x0 ξ (j + 1) ω‖ ^ 2 - ‖slpmmDual C G v0 v σ α x0 ξ j ω‖ ^ 2 ≤
      2 * σ * κf * R + 2 * σ * ⟪slpmmDual C G v0 v σ α x0 ξ j ω, G xHat (ξ j ω)⟫_ℝ +
        σ ^ 2 * νg ^ 2 +
        α * σ * (‖xHat - slpmmPrimal C G v0 v σ α x0 ξ j ω‖ ^ 2 -
          ‖xHat - slpmmPrimal C G v0 v σ α x0 ξ (j + 1) ω‖ ^ 2) := by
  set xj := slpmmPrimal C G v0 v σ α x0 ξ j ω
  set xj1 := slpmmPrimal C G v0 v σ α x0 ξ (j + 1) ω
  set lamj := slpmmDual C G v0 v σ α x0 ξ j ω
  set lamj1 := slpmmDual C G v0 v σ α x0 ξ (j + 1) ω
  have hxj : xj ∈ C := slpmmPrimal_mem hC_ne hC_comp hC_conv G v0 v hσ hα hx0 ξ j ω
  have hxj1 : xj1 ∈ C := slpmmPrimal_mem hC_ne hC_comp hC_conv G v0 v hσ hα hx0 ξ (j + 1) ω
  have hκf : 0 ≤ κf := (norm_nonneg _).trans (hv0_bdd xj hxj (ξ j ω))
  have hνg : 0 ≤ νg := (norm_nonneg _).trans (hG_bdd xHat hxHat (ξ j ω))
  have hopt := opt_x_step_le hC_ne hC_comp hC_conv hσ hα xj lamj
    (v0 xj (ξ j ω)) (G xj (ξ j ω)) (v xj (ξ j ω)) hxHat
  have hxj1_eq : slpmmStep C σ α xj lamj (v0 xj (ξ j ω)) (G xj (ξ j ω)) (v xj (ξ j ω)) = xj1 := rfl
  have hlamj1_eq : slpmmDualStep σ lamj (G xj (ξ j ω)) (v xj (ξ j ω)) xj xj1 = lamj1 := rfl
  dsimp only at hopt
  rw [hxj1_eq, hlamj1_eq] at hopt
  have hv0_diff : ⟪v0 xj (ξ j ω), xHat - xj⟫_ℝ - ⟪v0 xj (ξ j ω), xj1 - xj⟫_ℝ ≤ κf * R := by
    rw [← inner_sub_right, show (xHat - xj) - (xj1 - xj) = xHat - xj1 by abel]
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul (hv0_bdd xj hxj (ξ j ω)) (hC_diam xHat hxHat xj1 hxj1) (norm_nonneg _) hκf)
  have hmax_sum :
      ∑ i : Fin p,
        (max (lamj.ofLp i + σ * ((G xj (ξ j ω)).ofLp i + ⟪v xj (ξ j ω) i, xHat - xj⟫_ℝ)) 0) ^ 2 ≤
      ‖lamj‖ ^ 2 + 2 * σ * ⟪lamj, G xHat (ξ j ω)⟫_ℝ + σ ^ 2 * νg ^ 2 := by
    have h1 :
        ∑ i : Fin p,
          (max (lamj.ofLp i + σ * ((G xj (ξ j ω)).ofLp i + ⟪v xj (ξ j ω) i, xHat - xj⟫_ℝ)) 0) ^ 2 ≤
        ∑ i : Fin p, (lamj.ofLp i + σ * (G xHat (ξ j ω)).ofLp i) ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ max_zero_sq_le_sq_of_le ?_
      have hsub := hv_sub xj hxj xHat hxHat (ξ j ω) i
      nlinarith
    have h2 : ∑ i : Fin p, (lamj.ofLp i + σ * (G xHat (ξ j ω)).ofLp i) ^ 2 =
        ‖lamj‖ ^ 2 + 2 * σ * ⟪lamj, G xHat (ξ j ω)⟫_ℝ + σ ^ 2 * ‖G xHat (ξ j ω)‖ ^ 2 := by
      have hin : ⟪lamj, G xHat (ξ j ω)⟫_ℝ =
          ∑ i : Fin p, lamj.ofLp i * (G xHat (ξ j ω)).ofLp i := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [mul_comm]
      have hmid : ∑ i : Fin p, 2 * lamj.ofLp i * (σ * (G xHat (ξ j ω)).ofLp i) =
          2 * σ * ∑ i : Fin p, lamj.ofLp i * (G xHat (ξ j ω)).ofLp i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [euclidean_norm_sq_eq_sum, euclidean_norm_sq_eq_sum, hin]
      simp only [add_sq, mul_pow, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hmid]
    have h3 : ‖G xHat (ξ j ω)‖ ^ 2 ≤ νg ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hG_bdd xHat hxHat (ξ j ω)) 2
    nlinarith [h1, h2, h3, sq_nonneg σ]
  have hprox_nn : 0 ≤ (α / 2) * ‖xj1 - xj‖ ^ 2 := by positivity
  have hpos_inv : 0 < 1 / (2 * σ) := by positivity
  have hcomb : (1 / (2 * σ)) * ‖lamj1‖ ^ 2 ≤
      κf * R + (1 / (2 * σ)) * (‖lamj‖ ^ 2 + 2 * σ * ⟪lamj, G xHat (ξ j ω)⟫_ℝ + σ ^ 2 * νg ^ 2) +
        (α / 2) * (‖xHat - xj‖ ^ 2 - ‖xHat - xj1‖ ^ 2) := by
    linarith [mul_le_mul_of_nonneg_left hmax_sum hpos_inv.le]
  have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 2 * σ)
  have hsimp_l : 2 * σ * ((1 / (2 * σ)) * ‖lamj1‖ ^ 2) = ‖lamj1‖ ^ 2 := by field_simp [hσ.ne']
  have hsimp_r :
      2 * σ * (κf * R +
        (1 / (2 * σ)) * (‖lamj‖ ^ 2 + 2 * σ * ⟪lamj, G xHat (ξ j ω)⟫_ℝ + σ ^ 2 * νg ^ 2) +
        (α / 2) * (‖xHat - xj‖ ^ 2 - ‖xHat - xj1‖ ^ 2)) =
      ‖lamj‖ ^ 2 + 2 * σ * κf * R + 2 * σ * ⟪lamj, G xHat (ξ j ω)⟫_ℝ + σ ^ 2 * νg ^ 2 +
        α * σ * (‖xHat - xj‖ ^ 2 - ‖xHat - xj1‖ ^ 2) := by
    field_simp [hσ.ne']
    ring
  linarith

private lemma two_mul_sum_range_cast (s : ℕ) :
    2 * ∑ m ∈ Finset.range s, (m : ℝ) = (s : ℝ) * ((s : ℝ) - 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma integrable_sum_finset {ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sq_condExp_le_condExp_sq [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) (k : ℕ)
    {Z : Ω → ℝ} {M : ℝ} (hM : 0 ≤ M) (hZ_meas : AEStronglyMeasurable Z P)
    (hZ_bdd : ∀ ω, |Z ω| ≤ M) :
    (fun ω ↦ (P[Z | ℱ k] ω) ^ 2) ≤ᵐ[P] P[fun ω ↦ (Z ω) ^ 2 | ℱ k] := by
  have hm : ℱ k ≤ mΩ := ℱ.le k
  have hZ_int : Integrable Z P := Integrable.of_bound hZ_meas M
    (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hZ_bdd ω)
  have hZ2_int : Integrable (fun ω ↦ (Z ω) ^ 2) P := Integrable.of_bound (hZ_meas.pow 2) (M ^ 2)
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hZ_bdd ω) 2)
  let U : Ω → ℝ := P[Z | ℱ k]
  have hU_meas : StronglyMeasurable[ℱ k] U := stronglyMeasurable_condExp
  have hU_ae_bdd : ∀ᵐ ω ∂P, |U ω| ≤ M := by
    have hle1 : Z ≤ᵐ[P] fun _ ↦ M :=
      Filter.Eventually.of_forall fun ω ↦ (le_abs_self _).trans (hZ_bdd ω)
    have hle2 : (fun _ : Ω ↦ -M) ≤ᵐ[P] Z :=
      Filter.Eventually.of_forall fun ω ↦ neg_le_of_abs_le (hZ_bdd ω)
    have hce1 := condExp_mono (m := ℱ k) hZ_int (integrable_const M) hle1
    have hce2 := condExp_mono (m := ℱ k) (integrable_const (-M)) hZ_int hle2
    rw [condExp_const hm M] at hce1
    rw [condExp_const hm (-M)] at hce2
    filter_upwards [hce1, hce2] with ω h1 h2
    exact abs_le.mpr ⟨h2, h1⟩
  let U' : Ω → ℝ := fun ω ↦ max (-M) (min M (U ω))
  have hU'_meas : StronglyMeasurable[ℱ k] U' :=
    (measurable_const.max (measurable_const.min hU_meas.measurable)).stronglyMeasurable
  have hU'_eq : U' =ᵐ[P] U := by
    filter_upwards [hU_ae_bdd] with ω hω
    rcases abs_le.mp hω with ⟨hlo, hhi⟩
    simp [U', min_eq_right hhi, max_eq_right hlo]
  have hU'_bdd : ∀ ω, ‖U' ω‖ ≤ M := fun ω ↦ by
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hUZ_int : Integrable (U' * Z) P :=
    hZ_int.bdd_mul (hU'_meas.mono hm).aestronglyMeasurable (Filter.Eventually.of_forall hU'_bdd)
  have hU2_int : Integrable (fun ω ↦ (U' ω) ^ 2) P :=
    Integrable.of_bound ((hU'_meas.mono hm).aestronglyMeasurable.pow 2) (M ^ 2)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, ← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) (hU'_bdd ω) 2)
  let W1 : Ω → ℝ := (fun ω ↦ (Z ω) ^ 2) - fun ω ↦ 2 * (U' * Z) ω
  let W2 : Ω → ℝ := fun ω ↦ (U' ω) ^ 2
  have hpt : (0 : Ω → ℝ) ≤ W1 + W2 := fun ω ↦ by
    change 0 ≤ (Z ω) ^ 2 - 2 * (U' ω * Z ω) + (U' ω) ^ 2
    nlinarith [sq_nonneg (Z ω - U' ω)]
  have hnn := condExp_nonneg (μ := P) (m := ℱ k) (Filter.Eventually.of_forall hpt)
  have hsub := condExp_sub hZ2_int (hUZ_int.const_mul 2) (ℱ k)
  have hadd := condExp_add (hZ2_int.sub (hUZ_int.const_mul 2)) hU2_int (ℱ k)
  have hsmul := condExp_smul (μ := P) (m := ℱ k) (2 : ℝ) (U' * Z)
  have hpul := condExp_mul_of_stronglyMeasurable_left hU'_meas hUZ_int hZ_int
  have hself : P[W2 | ℱ k] = W2 :=
    condExp_of_stronglyMeasurable hm (hU'_meas.pow 2) hU2_int
  filter_upwards [hnn, hadd, hsub, hsmul, hpul, hU'_eq] with ω h0 ha hs h2 hp hu
  have ha' : P[W1 + W2 | ℱ k] ω = P[W1 | ℱ k] ω + (U' ω) ^ 2 := by
    simpa [W1, W2, hself] using ha
  have h2' : P[fun ω' ↦ 2 * (U' * Z) ω' | ℱ k] ω = 2 * P[U' * Z | ℱ k] ω := h2
  have hs' : P[W1 | ℱ k] ω = P[fun ω' ↦ (Z ω') ^ 2 | ℱ k] ω - 2 * (U' ω * U ω) := by
    calc P[W1 | ℱ k] ω
        = P[fun ω' ↦ (Z ω') ^ 2 | ℱ k] ω - P[fun ω' ↦ 2 * (U' * Z) ω' | ℱ k] ω := hs
      _ = P[fun ω' ↦ (Z ω') ^ 2 | ℱ k] ω - 2 * (U' ω * U ω) := by rw [h2', hp]; rfl
  have h0' : 0 ≤ P[W1 + W2 | ℱ k] ω := h0
  rw [ha', hs', hu] at h0'
  dsimp only [U] at h0' ⊢
  nlinarith

/-- Multi-step piecewise conditional Lyapunov drift of `‖λ^k‖` over `s ≥ 1` steps. -/
theorem condExp_norm_slpmmDual_add_sub_le [MeasurableSpace Ξ] [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {R : ℝ} (hC_diam : ∀ x' ∈ C, ∀ x'' ∈ C, ‖x' - x''‖ ≤ R)
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p)}
    {v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n)}
    (hG_meas : Measurable (Function.uncurry G))
    (hv0_meas : Measurable (Function.uncurry v0))
    (hv_meas : ∀ i : Fin p, Measurable (Function.uncurry fun x z ↦ v x z i))
    {νg κf κg : ℝ} (hG_bdd : ∀ x ∈ C, ∀ z, ‖G x z‖ ≤ νg)
    (hv0_bdd : ∀ x ∈ C, ∀ z, ‖v0 x z‖ ≤ κf)
    (hv_bdd : ∀ x ∈ C, ∀ z (i : Fin p), ‖v x z i‖ ≤ κg) (hκg : 0 ≤ κg)
    (hv_sub : ∀ x ∈ C, ∀ y ∈ C, ∀ z (i : Fin p),
      (G x z).ofLp i + ⟪v x z i, y - x⟫_ℝ ≤ (G y z).ofLp i)
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    {x0 xHat : EuclideanSpace ℝ (Fin n)} (hx0 : x0 ∈ C) (hxHat : xHat ∈ C)
    {ε0 : ℝ} (hε0 : 0 < ε0)
    (hslater : ∀ i : Fin p, (gVec Pξ G xHat).ofLp i ≤ -ε0)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ j, Measurable (ξ j))
    (hξ_indep : iIndepFun ξ P) (hξ_ident : ∀ j, Measure.map (ξ j) P = Pξ)
    (k : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    P[fun ω ↦ ‖slpmmDual C G v0 v σ α x0 ξ (k + s) ω‖ -
        ‖slpmmDual C G v0 v σ α x0 ξ k ω‖ | prefixFiltration ξ hξ k] ≤ᵐ[P]
      fun ω ↦
        if ‖slpmmDual C G v0 v σ α x0 ξ k ω‖ < vartheta p νg κf κg ε0 R σ α s
        then (s : ℝ) * (σ * beta0 p νg κg R)
        else -(s : ℝ) * (σ * ε0 / 2) := by
  let ℱ := prefixFiltration ξ hξ
  let lam := fun j ω ↦ slpmmDual C G v0 v σ α x0 ξ j ω
  obtain ⟨ω₀⟩ := nonempty_of_prob P
  have hR : 0 ≤ R := (norm_nonneg _).trans (hC_diam x0 hx0 x0 hx0)
  have hνg : 0 ≤ νg := (norm_nonneg _).trans (hG_bdd x0 hx0 (ξ 0 ω₀))
  have hκf : 0 ≤ κf := (norm_nonneg _).trans (hv0_bdd x0 hx0 (ξ 0 ω₀))
  have hβ0 : 0 ≤ beta0 p νg κg R := by rw [beta0_def]; positivity
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hPξ_fin : IsFiniteMeasure Pξ := by
    rw [← hξ_ident 0]
    refine ⟨?_⟩
    rw [Measure.map_apply (hξ 0) MeasurableSet.univ, Set.preimage_univ, measure_univ]
    exact ENNReal.one_lt_top
  have hGxHat_int : Integrable (G xHat) Pξ :=
    Integrable.of_bound
      (hG_meas.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable.aestronglyMeasurable
      νg (Filter.Eventually.of_forall fun z ↦ hG_bdd xHat hxHat z)
  have hlam_int : ∀ j, Integrable (lam j) P := fun j ↦
    integrable_slpmmDual_of_bdd hC_ne hC_comp hC_conv hC_diam hG_meas hv0_meas hv_meas
      hG_bdd hv_bdd hκg hσ hα hx0 hξ j
  have hlam_norm_meas : ∀ j, StronglyMeasurable[ℱ j] (fun ω ↦ ‖lam j ω‖) := fun j ↦
    continuous_norm.comp_stronglyMeasurable
      ((measurable_slpmmState hC_ne hC_comp hC_conv hG_meas hv0_meas hv_meas
        hσ hα x0 hξ j).snd.stronglyMeasurable)
  have hlam_sq_int : ∀ j, Integrable (fun ω ↦ ‖lam j ω‖ ^ 2) P := fun j ↦
    Integrable.of_bound (((hlam_norm_meas j).mono (ℱ.le j)).aestronglyMeasurable.pow 2)
      (((j : ℝ) * (σ * beta0 p νg κg R)) ^ 2)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (norm_slpmmDual_le hC_ne hC_comp hC_conv hC_diam v0 hG_bdd hv_bdd hκg hσ hα hx0 ξ j ω) 2)
  -- Upper bound valid everywhere: ‖lam (k + s)‖ - ‖lam k‖ ≤ s * (σ * beta0)
  have hupper_ce : P[fun ω ↦ ‖lam (k + s) ω‖ - ‖lam k ω‖ | ℱ k] ≤ᵐ[P]
      fun _ ↦ (s : ℝ) * (σ * beta0 p νg κg R) := by
    have hpt : (fun ω ↦ ‖lam (k + s) ω‖ - ‖lam k ω‖) ≤ᵐ[P]
        fun _ ↦ (s : ℝ) * (σ * beta0 p νg κg R) :=
      Filter.Eventually.of_forall fun ω ↦ (le_abs_self _).trans
        (abs_norm_slpmmDual_add_sub_le hC_ne hC_comp hC_conv hC_diam v0 hG_bdd hv_bdd hκg
          hσ hα hx0 ξ k s ω)
    have hce := condExp_mono (m := ℱ k) ((hlam_int (k + s)).norm.sub (hlam_int k).norm)
      (integrable_const _) hpt
    rwa [condExp_const (ℱ.le k)] at hce
  -- Multi-step quadratic bound in conditional expectation
  have hquad_pt : ∀ ω, ‖lam (k + s) ω‖ ^ 2 ≤
      ‖lam k ω‖ ^ 2 + (s : ℝ) * (2 * σ * κf * R + σ ^ 2 * νg ^ 2) + α * σ * R ^ 2 +
        ∑ m ∈ Finset.range s, 2 * σ * ⟪lam (k + m) ω, G xHat (ξ (k + m) ω)⟫_ℝ := fun ω ↦ by
    have htel : ∀ r : ℕ, ‖lam (k + r) ω‖ ^ 2 - ‖lam k ω‖ ^ 2 ≤
        (r : ℝ) * (2 * σ * κf * R + σ ^ 2 * νg ^ 2) +
          α * σ * (‖xHat - slpmmPrimal C G v0 v σ α x0 ξ k ω‖ ^ 2 -
            ‖xHat - slpmmPrimal C G v0 v σ α x0 ξ (k + r) ω‖ ^ 2) +
          ∑ m ∈ Finset.range r, 2 * σ * ⟪lam (k + m) ω, G xHat (ξ (k + m) ω)⟫_ℝ := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        have hst := slpmmDual_norm_sq_step_le hC_ne hC_comp hC_conv hC_diam hG_bdd hv0_bdd hv_sub
          hσ hα hx0 hxHat ξ (k + r) ω
        rw [Finset.sum_range_succ, show k + (r + 1) = k + r + 1 by omega]
        push_cast
        linarith
    have hts := htel s
    have hxk_mem := slpmmPrimal_mem hC_ne hC_comp hC_conv G v0 v hσ hα hx0 ξ k ω
    have hdist_sq : ‖xHat - slpmmPrimal C G v0 v σ α x0 ξ k ω‖ ^ 2 -
        ‖xHat - slpmmPrimal C G v0 v σ α x0 ξ (k + s) ω‖ ^ 2 ≤ R ^ 2 := by
      have h1 : ‖xHat - slpmmPrimal C G v0 v σ α x0 ξ k ω‖ ^ 2 ≤ R ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hC_diam xHat hxHat _ hxk_mem) 2
      linarith [sq_nonneg ‖xHat - slpmmPrimal C G v0 v σ α x0 ξ (k + s) ω‖]
    nlinarith [mul_le_mul_of_nonneg_left hdist_sq (mul_pos hα hσ).le]
  -- Conditional expectation of each inner product term m ∈ range s
  have hinner_int : ∀ m, Integrable (fun ω ↦ 2 * σ * ⟪lam (k + m) ω, G xHat (ξ (k + m) ω)⟫_ℝ) P :=
    fun m ↦ by
      have hlam_m := (measurable_slpmmState hC_ne hC_comp hC_conv hG_meas hv0_meas hv_meas
        hσ hα x0 hξ (k + m)).snd
      have hind := (hξ_indep.indep_prefixFiltration hξ (k + m)).symm
      have hGxHat_meas : Measurable (G xHat) := hG_meas.comp (measurable_const.prodMk measurable_id)
      exact (integrable_inner_of_indep ℱ (k + m) hlam_m (hlam_int (k + m)) (hξ (k + m)) hind
        (hξ_ident (k + m)) hGxHat_meas hGxHat_int).const_mul (2 * σ)
  have hterm_ce : ∀ m,
      P[fun ω ↦ 2 * σ * ⟪lam (k + m) ω, G xHat (ξ (k + m) ω)⟫_ℝ | ℱ k] ≤ᵐ[P]
        fun ω ↦ -2 * σ * ε0 * ‖lam k ω‖ + 2 * σ ^ 2 * ε0 * beta0 p νg κg R * (m : ℝ) := fun m ↦ by
    have haux4 := condExp_inner_slpmmDual_G_le hC_ne hC_comp hC_conv hG_meas hv0_meas
      hv_meas hσ hα x0 hξ hξ_indep hξ_ident hε0 hslater hGxHat_int
      (Nat.le_add_right k m) (hlam_int (k + m))
    have hsmul := condExp_smul (μ := P) (m := ℱ k) (2 * σ)
      (fun ω ↦ ⟪lam (k + m) ω, G xHat (ξ (k + m) ω)⟫_ℝ)
    have hlo_pt : (fun ω ↦ ‖lam k ω‖ - (m : ℝ) * (σ * beta0 p νg κg R)) ≤ᵐ[P]
        fun ω ↦ ‖lam (k + m) ω‖ :=
      Filter.Eventually.of_forall fun ω ↦ by
        have hab := abs_norm_slpmmDual_add_sub_le hC_ne hC_comp hC_conv hC_diam v0 hG_bdd hv_bdd
          hκg hσ hα hx0 ξ k m ω
        linarith [(abs_le.mp hab).1]
    have hlo_meas : StronglyMeasurable[ℱ k]
        (fun ω ↦ ‖lam k ω‖ - (m : ℝ) * (σ * beta0 p νg κg R)) :=
      (hlam_norm_meas k).sub stronglyMeasurable_const
    have hlo_int : Integrable (fun ω ↦ ‖lam k ω‖ - (m : ℝ) * (σ * beta0 p νg κg R)) P :=
      (hlam_int k).norm.sub (integrable_const _)
    have hlo_ce := condExp_mono (m := ℱ k) hlo_int (hlam_int (k + m)).norm hlo_pt
    rw [condExp_of_stronglyMeasurable (ℱ.le k) hlo_meas hlo_int] at hlo_ce
    filter_upwards [hsmul, haux4, hlo_ce] with ω hs1 ha4 hl
    have hs1' : P[fun ω' ↦ 2 * σ * ⟪lam (k + m) ω', G xHat (ξ (k + m) ω')⟫_ℝ | ℱ k] ω =
        2 * σ * P[fun ω' ↦ ⟪lam (k + m) ω', G xHat (ξ (k + m) ω')⟫_ℝ | ℱ k] ω := hs1
    rw [hs1']
    dsimp only [ℱ, lam] at ha4 hl ⊢
    have h1 := mul_le_mul_of_nonneg_left ha4 (by positivity : 0 ≤ 2 * σ)
    have h2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonpos_left hl (by linarith : -ε0 ≤ 0)) (by positivity : 0 ≤ 2 * σ)
    have h3 : 2 * σ * (-ε0 * (‖slpmmDual C G v0 v σ α x0 ξ k ω‖ -
          (m : ℝ) * (σ * beta0 p νg κg R))) =
        -2 * σ * ε0 * ‖slpmmDual C G v0 v σ α x0 ξ k ω‖ +
          2 * σ ^ 2 * ε0 * beta0 p νg κg R * (m : ℝ) := by ring
    exact h1.trans (h2.trans_eq h3)
  -- Sum conditional expectations over range s
  have hsum_ce :
      P[fun ω ↦ ∑ m ∈ Finset.range s, 2 * σ * ⟪lam (k + m) ω, G xHat (ξ (k + m) ω)⟫_ℝ | ℱ k] ≤ᵐ[P]
        fun ω ↦ -2 * (s : ℝ) * σ * ε0 * ‖lam k ω‖ +
          σ ^ 2 * ε0 * beta0 p νg κg R * (s : ℝ) * ((s : ℝ) - 1) := by
    have h_ind : ∀ r : ℕ,
        P[fun ω ↦ ∑ m ∈ Finset.range r, 2 * σ * ⟪lam (k + m) ω, G xHat (ξ (k + m) ω)⟫_ℝ | ℱ k] ≤ᵐ[P]
          fun ω ↦ ∑ m ∈ Finset.range r,
            (-2 * σ * ε0 * ‖lam k ω‖ + 2 * σ ^ 2 * ε0 * beta0 p νg κg R * (m : ℝ)) := by
      intro r
      induction r with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        rw [show (fun _ : Ω ↦ (0 : ℝ)) = 0 from rfl, condExp_zero]
      | succ r ih =>
        have hsum_int : Integrable
            (fun ω ↦ ∑ m ∈ Finset.range r, 2 * σ * ⟪lam (k + m) ω, G xHat (ξ (k + m) ω)⟫_ℝ) P :=
          integrable_sum_finset _ _ fun m _ ↦ hinner_int m
        have hadd := condExp_add hsum_int (hinner_int r) (ℱ k)
        filter_upwards [hadd, ih, hterm_ce r] with ω ha h1 h2
        have heq : (fun ω' ↦ ∑ m ∈ Finset.range (r + 1),
              2 * σ * ⟪lam (k + m) ω', G xHat (ξ (k + m) ω')⟫_ℝ) =
            (fun ω' ↦ ∑ m ∈ Finset.range r, 2 * σ * ⟪lam (k + m) ω', G xHat (ξ (k + m) ω')⟫_ℝ) +
              (fun ω' ↦ 2 * σ * ⟪lam (k + r) ω', G xHat (ξ (k + r) ω')⟫_ℝ) := by
          ext ω'; exact Finset.sum_range_succ _ r
        have ha' : P[(fun ω' ↦ ∑ m ∈ Finset.range r,
              2 * σ * ⟪lam (k + m) ω', G xHat (ξ (k + m) ω')⟫_ℝ) +
            (fun ω' ↦ 2 * σ * ⟪lam (k + r) ω', G xHat (ξ (k + r) ω')⟫_ℝ) | ℱ k] ω =
          P[fun ω' ↦ ∑ m ∈ Finset.range r,
              2 * σ * ⟪lam (k + m) ω', G xHat (ξ (k + m) ω')⟫_ℝ | ℱ k] ω +
            P[fun ω' ↦ 2 * σ * ⟪lam (k + r) ω', G xHat (ξ (k + r) ω')⟫_ℝ | ℱ k] ω := ha
        rw [heq, ha', Finset.sum_range_succ]
        linarith
    filter_upwards [h_ind s] with ω hω
    refine hω.trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum]
    have h2m := two_mul_sum_range_cast s
    linear_combination σ ^ 2 * ε0 * beta0 p νg κg R * h2m
  -- Combine into P[‖lam (k + s)‖ ^ 2 | ℱ k] bound
  let C_const : ℝ := (s : ℝ) * (2 * σ * κf * R + σ ^ 2 * νg ^ 2) + α * σ * R ^ 2
  have hbase_meas : StronglyMeasurable[ℱ k] (fun ω ↦ ‖lam k ω‖ ^ 2 + C_const) :=
    ((hlam_norm_meas k).pow 2).add stronglyMeasurable_const
  have hbase_int : Integrable (fun ω ↦ ‖lam k ω‖ ^ 2 + C_const) P :=
    (hlam_sq_int k).add (integrable_const _)
  have htot_sum_int : Integrable
      (fun ω ↦ ∑ m ∈ Finset.range s, 2 * σ * ⟪lam (k + m) ω, G xHat (ξ (k + m) ω)⟫_ℝ) P :=
    integrable_sum_finset _ _ fun m _ ↦ hinner_int m
  have hquad_pt' : (fun ω ↦ ‖lam (k + s) ω‖ ^ 2) ≤ᵐ[P]
      (fun ω ↦ ‖lam k ω‖ ^ 2 + C_const) +
        fun ω ↦ ∑ m ∈ Finset.range s, 2 * σ * ⟪lam (k + m) ω, G xHat (ξ (k + m) ω)⟫_ℝ :=
    Filter.Eventually.of_forall fun ω ↦ by
      change ‖lam (k + s) ω‖ ^ 2 ≤
        (‖lam k ω‖ ^ 2 + C_const) +
          ∑ m ∈ Finset.range s, 2 * σ * ⟪lam (k + m) ω, G xHat (ξ (k + m) ω)⟫_ℝ
      dsimp only [C_const]
      linarith [hquad_pt ω]
  have hquad_ce_mono := condExp_mono (m := ℱ k) (hlam_sq_int (k + s))
    (hbase_int.add htot_sum_int) hquad_pt'
  have hquad_ce_add := condExp_add hbase_int htot_sum_int (ℱ k)
  have hbase_ce := condExp_of_stronglyMeasurable (ℱ.le k) hbase_meas hbase_int
  have hcs := sq_condExp_le_condExp_sq (P := P) ℱ k
    (by positivity : 0 ≤ ((k + s : ℕ) : ℝ) * (σ * beta0 p νg κg R))
    ((hlam_norm_meas (k + s)).mono (ℱ.le (k + s))).aestronglyMeasurable
    (fun ω ↦ by
      rw [abs_of_nonneg (norm_nonneg _)]
      exact norm_slpmmDual_le hC_ne hC_comp hC_conv hC_diam v0 hG_bdd hv_bdd hκg hσ hα hx0
        ξ (k + s) ω)
  have hsub_ce := condExp_sub (hlam_int (k + s)).norm (hlam_int k).norm (ℱ k)
  have hself_k := condExp_of_stronglyMeasurable (ℱ.le k) (hlam_norm_meas k) (hlam_int k).norm
  filter_upwards [hupper_ce, hquad_ce_mono, hquad_ce_add, hsum_ce, hcs, hsub_ce] with
    ω hup hqm hqa hsum hsq hsub
  split_ifs with hlt
  · exact hup
  · have hge : vartheta p νg κf κg ε0 R σ α s ≤ ‖lam k ω‖ := not_lt.mp hlt
    have hs1_nn : 0 ≤ (s : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs
      linarith
    have htheta_ge : ε0 * σ * (s : ℝ) / 2 ≤ vartheta p νg κf κg ε0 R σ α s := by
      rw [vartheta_def]
      have h1 : 0 ≤ σ * beta0 p νg κg R * ((s : ℝ) - 1) := by positivity
      have h2 : 0 ≤ α * R ^ 2 / (ε0 * (s : ℝ)) := by positivity
      have h3 : 0 ≤ 2 * κf * R / ε0 := by positivity
      have h4 : 0 ≤ σ * νg ^ 2 / ε0 := by positivity
      linarith
    have htarget_nn : 0 ≤ ‖lam k ω‖ - (s : ℝ) * (σ * ε0 / 2) := by linarith
    have htheta_mul :
        (s : ℝ) * σ * ε0 * vartheta p νg κf κg ε0 R σ α s =
          (s : ℝ) ^ 2 * σ ^ 2 * ε0 ^ 2 / 2 +
            σ ^ 2 * ε0 * beta0 p νg κg R * (s : ℝ) * ((s : ℝ) - 1) +
            α * σ * R ^ 2 + 2 * (s : ℝ) * σ * κf * R + (s : ℝ) * σ ^ 2 * νg ^ 2 := by
      rw [vartheta_def]
      field_simp [hε0.ne', hs_pos.ne']
    have hlam_mul := mul_le_mul_of_nonneg_left hge (by positivity : 0 ≤ (s : ℝ) * σ * ε0)
    rw [htheta_mul] at hlam_mul
    have hqa' : P[(fun ω' ↦ ‖lam k ω'‖ ^ 2 + C_const) +
          fun ω' ↦ ∑ m ∈ Finset.range s, 2 * σ * ⟪lam (k + m) ω', G xHat (ξ (k + m) ω')⟫_ℝ |
          ℱ k] ω =
        (‖lam k ω‖ ^ 2 + C_const) +
          P[fun ω' ↦ ∑ m ∈ Finset.range s, 2 * σ * ⟪lam (k + m) ω', G xHat (ξ (k + m) ω')⟫_ℝ |
            ℱ k] ω := by
      simpa [hbase_ce] using hqa
    have hsq_bd : (P[fun ω' ↦ ‖lam (k + s) ω'‖ | ℱ k] ω) ^ 2 ≤
        (‖lam k ω‖ - (s : ℝ) * (σ * ε0 / 2)) ^ 2 := by
      dsimp only [C_const] at hqa'
      nlinarith [hsq, hqm, hqa', hsum, hlam_mul, sq_nonneg ((s : ℝ) * σ * ε0)]
    have hle_target : P[fun ω' ↦ ‖lam (k + s) ω'‖ | ℱ k] ω ≤
        ‖lam k ω‖ - (s : ℝ) * (σ * ε0 / 2) := by
      have habs : |P[fun ω' ↦ ‖lam (k + s) ω'‖ | ℱ k] ω| ≤
          ‖lam k ω‖ - (s : ℝ) * (σ * ε0 / 2) := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq htarget_nn]
        exact Real.sqrt_le_sqrt hsq_bd
      exact (le_abs_self _).trans habs
    have hsub' : P[fun ω' ↦ ‖lam (k + s) ω'‖ - ‖lam k ω'‖ | ℱ k] ω =
        P[fun ω' ↦ ‖lam (k + s) ω'‖ | ℱ k] ω - ‖lam k ω‖ := by
      have hsub_eq : P[(fun a ↦ ‖lam (k + s) a‖) - (fun a ↦ ‖lam k a‖) | ℱ k] ω =
          P[fun a ↦ ‖lam (k + s) a‖ | ℱ k] ω - ‖lam k ω‖ := by
        simpa [hself_k] using hsub
      exact hsub_eq
    linarith

end DualDrift

/-! ### Expected and high-probability dual multiplier bounds -/

section DualBounds

variable {n p : ℕ} {Ξ Ω : Type*}

/-- Algebraic identity equating the Yu–Neely–Wei piecewise-drift expectation bound to
`psi p νg κf κg ε0 R σ α s`. -/
theorem piecewise_drift_bound_eq_psi {νg κf κg ε0 R σ α : ℝ} {s : ℕ}
    (hσ : 0 < σ) (hε0 : 0 < ε0) (hs : 1 ≤ s) :
    let θ := vartheta p νg κf κg ε0 R σ α s
    let δmax := σ * beta0 p νg κg R
    let ζ := σ * ε0 / 2
    θ + (s : ℝ) * δmax + (s : ℝ) * (4 * δmax ^ 2 / ζ) * Real.log (8 * δmax ^ 2 / ζ ^ 2) =
      psi p νg κf κg ε0 R σ α s := by
  intro θ δmax ζ
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : 4 * δmax ^ 2 / ζ = (8 * (beta0 p νg κg R) ^ 2 / ε0) * σ := by
    dsimp only [δmax, ζ]
    field_simp [hσ.ne', hε0.ne']
    ring
  have h2 : 8 * δmax ^ 2 / ζ ^ 2 = 32 * (beta0 p νg κg R) ^ 2 / ε0 ^ 2 := by
    dsimp only [δmax, ζ]
    field_simp [hσ.ne', hε0.ne']
    ring
  rw [h1, h2]
  dsimp only [θ, δmax]
  rw [vartheta_def, psi_def, kappa0_def, kappa1_def, kappa2_def, kappa3_def]
  field_simp [hε0.ne', hs_pos.ne']
  ring

/-- Algebraic identity equating the Yu–Neely–Wei piecewise-drift tail threshold to
`phi p νg κf κg ε0 R σ α μ s`. -/
theorem piecewise_drift_tail_eq_phi {νg κf κg ε0 R σ α μ : ℝ} {s : ℕ}
    (hσ : 0 < σ) (hε0 : 0 < ε0) (hs : 1 ≤ s) :
    let θ := vartheta p νg κf κg ε0 R σ α s
    let δmax := σ * beta0 p νg κg R
    let ζ := σ * ε0 / 2
    θ + (s : ℝ) * δmax + (s : ℝ) * (4 * δmax ^ 2 / ζ) * Real.log (8 * δmax ^ 2 / ζ ^ 2) +
        (s : ℝ) * (4 * δmax ^ 2 / ζ) * Real.log (1 / μ) =
      phi p νg κf κg ε0 R σ α μ s := by
  intro θ δmax ζ
  have hpsi := piecewise_drift_bound_eq_psi (p := p) (νg := νg) (κf := κf) (κg := κg)
    (R := R) (α := α) hσ hε0 hs
  dsimp only at hpsi
  have h1 : 4 * δmax ^ 2 / ζ = (8 * (beta0 p νg κg R) ^ 2 / ε0) * σ := by
    dsimp only [δmax, ζ]
    field_simp [hσ.ne', hε0.ne']
    ring
  dsimp only [θ, δmax, ζ] at h1 ⊢
  rw [hpsi, h1, phi_def]
  ring

private lemma psi_zero_pos {νg κf κg ε0 R σ α : ℝ} {s : ℕ}
    (hνg : 0 ≤ νg) (hκf : 0 ≤ κf) (hR : 0 ≤ R) (hε0 : 0 < ε0) (hσ : 0 < σ) (hα : 0 < α)
    (hs : 1 ≤ s) :
    0 < psi 0 νg κf κg ε0 R σ α s := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs
  have hβ0 : beta0 0 νg κg R = νg := by
    rw [beta0_def]
    simp
  set x : ℝ := 32 * νg ^ 2 / ε0 ^ 2
  have hx_nn : 0 ≤ x := by positivity
  have hxlog : -1 ≤ x * Real.log x := by
    rcases eq_or_lt_of_le hx_nn with hx0 | hx_pos
    · rw [← hx0, zero_mul]
      norm_num
    · have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hx_pos)
      rw [Real.log_inv] at hinv
      have h1 : 1 - x⁻¹ ≤ Real.log x := by linarith
      have hmul := mul_le_mul_of_nonneg_left h1 hx_pos.le
      have hsimp : x * (1 - x⁻¹) = x - 1 := by field_simp [hx_pos.ne']
      linarith
  have hlog_term :
      -(ε0 / 4) ≤ (8 * νg ^ 2 / ε0) * Real.log (32 * νg ^ 2 / ε0 ^ 2) := by
    have heq : (8 * νg ^ 2 / ε0) * Real.log (32 * νg ^ 2 / ε0 ^ 2) =
        (ε0 / 4) * (x * Real.log x) := by
      dsimp only [x]
      field_simp [hε0.ne']
      ring
    rw [heq]
    nlinarith
  rw [psi_def, kappa0_def, kappa1_def, kappa2_def, kappa3_def, hβ0]
  have h0 : 0 ≤ 2 * κf * R / ε0 := by positivity
  have h1 : 0 ≤ R ^ 2 / ε0 * (α / (s : ℝ)) := by positivity
  have h2 : 0 ≤ (νg ^ 2 / ε0) * σ := by positivity
  have h3 : 0 ≤ νg * σ * (2 * (s : ℝ) - 1) := by
    have : 0 ≤ 2 * (s : ℝ) - 1 := by linarith
    positivity
  have h4 : 0 < (ε0 / 4) * σ * (s : ℝ) := by positivity
  have h5 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hlog_term hσ.le) hs_pos.le
  nlinarith

private lemma slater_eps_le_beta0 [MeasurableSpace Ξ] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p)}
    (hG_meas : Measurable (Function.uncurry G))
    {νg κg R ε0 : ℝ} (hG_bdd : ∀ x ∈ C, ∀ z, ‖G x z‖ ≤ νg)
    (hκg : 0 ≤ κg) (hR : 0 ≤ R)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : xHat ∈ C)
    (hslater : ∀ i : Fin p, (gVec Pξ G xHat).ofLp i ≤ -ε0)
    {ξ : ℕ → Ω → Ξ} (hξ0 : Measurable (ξ 0)) (hξ_ident0 : Measure.map (ξ 0) P = Pξ)
    (hp : 0 < p) :
    ε0 ≤ beta0 p νg κg R := by
  let i₀ : Fin p := ⟨0, hp⟩
  have hPξ_prob : IsProbabilityMeasure Pξ := by
    refine ⟨?_⟩
    rw [← hξ_ident0, Measure.map_apply hξ0 MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hGxHat_in : Measurable (G xHat) := hG_meas.comp (measurable_const.prodMk measurable_id)
  have hGxHat_int : Integrable (G xHat) Pξ :=
    Integrable.of_bound hGxHat_in.stronglyMeasurable.aestronglyMeasurable
      νg (Filter.Eventually.of_forall fun z ↦ hG_bdd xHat hxHat z)
  have hcoord_int : Integrable (fun z ↦ (G xHat z).ofLp i₀) Pξ :=
    (EuclideanSpace.proj i₀ : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ).integrable_comp hGxHat_int
  have hpt : (fun _ : Ξ ↦ -νg) ≤ fun z ↦ (G xHat z).ofLp i₀ := fun z ↦ by
    have habs : |(G xHat z).ofLp i₀| ≤ νg := by
      have h1 : |(G xHat z).ofLp i₀| ≤ ‖G xHat z‖ := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg _), euclidean_norm_sq_eq_sum]
        refine Real.sqrt_le_sqrt ?_
        exact Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
      exact h1.trans (hG_bdd xHat hxHat z)
    exact neg_le_of_abs_le habs
  have hint_le : ∫ _ : Ξ, (-νg) ∂Pξ ≤ ∫ z, (G xHat z).ofLp i₀ ∂Pξ :=
    integral_mono (integrable_const _) hcoord_int hpt
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul,
    ← gVec_ofLp_apply hGxHat_int i₀] at hint_le
  have hνg_ge : ε0 ≤ νg := by linarith [hslater i₀]
  rw [beta0_def]
  have htail : 0 ≤ Real.sqrt (p : ℝ) * κg * R := by positivity
  linarith

private lemma slpmmDual_drift_conditions [MeasurableSpace Ξ] [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {R : ℝ} (hC_diam : ∀ x' ∈ C, ∀ x'' ∈ C, ‖x' - x''‖ ≤ R)
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p)}
    {v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n)}
    (hG_meas : Measurable (Function.uncurry G))
    (hv0_meas : Measurable (Function.uncurry v0))
    (hv_meas : ∀ i : Fin p, Measurable (Function.uncurry fun x z ↦ v x z i))
    {νg κf κg : ℝ} (hG_bdd : ∀ x ∈ C, ∀ z, ‖G x z‖ ≤ νg)
    (hv0_bdd : ∀ x ∈ C, ∀ z, ‖v0 x z‖ ≤ κf)
    (hv_bdd : ∀ x ∈ C, ∀ z (i : Fin p), ‖v x z i‖ ≤ κg) (hκg : 0 ≤ κg)
    (hv_sub : ∀ x ∈ C, ∀ y ∈ C, ∀ z (i : Fin p),
      (G x z).ofLp i + ⟪v x z i, y - x⟫_ℝ ≤ (G y z).ofLp i)
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    {x0 xHat : EuclideanSpace ℝ (Fin n)} (hx0 : x0 ∈ C) (hxHat : xHat ∈ C)
    {ε0 : ℝ} (hε0 : 0 < ε0)
    (hslater : ∀ i : Fin p, (gVec Pξ G xHat).ofLp i ≤ -ε0)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ j, Measurable (ξ j))
    (hξ_indep : iIndepFun ξ P) (hξ_ident : ∀ j, Measure.map (ξ j) P = Pξ)
    {s : ℕ} (hs : 1 ≤ s) (hp : 0 < p) :
    let ℱ := prefixFiltration ξ hξ
    let Z : ℕ → Ω → ℝ := fun k ω ↦ ‖slpmmDual C G v0 v σ α x0 ξ k ω‖
    0 ≤ vartheta p νg κf κg ε0 R σ α s ∧
      0 < σ * beta0 p νg κg R ∧
      σ * ε0 / 2 ≤ σ * beta0 p νg κg R ∧
      StronglyAdapted ℱ Z ∧
      Z 0 =ᵐ[P] 0 ∧
      (∀ k, ∀ᵐ ω ∂P, |Z (k + 1) ω - Z k ω| ≤ σ * beta0 p νg κg R) ∧
      (∀ k, ∀ᵐ ω ∂P, vartheta p νg κf κg ε0 R σ α s ≤ Z k ω →
        P[fun ω' ↦ Z (k + s) ω' - Z k ω' | ℱ k] ω ≤ -(s : ℝ) * (σ * ε0 / 2)) := by
  intro ℱ Z
  obtain ⟨ω₀⟩ := nonempty_of_prob P
  have hR : 0 ≤ R := (norm_nonneg _).trans (hC_diam x0 hx0 x0 hx0)
  have hνg : 0 ≤ νg := (norm_nonneg _).trans (hG_bdd x0 hx0 (ξ 0 ω₀))
  have hκf : 0 ≤ κf := (norm_nonneg _).trans (hv0_bdd x0 hx0 (ξ 0 ω₀))
  have hε_le_β : ε0 ≤ beta0 p νg κg R :=
    slater_eps_le_beta0 hG_meas hG_bdd hκg hR hxHat hslater (hξ 0) (hξ_ident 0) hp
  have hβ_pos : 0 < beta0 p νg κg R := hε0.trans_le hε_le_β
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs1_nn : 0 ≤ (s : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs
    linarith
  have hθ_nn : 0 ≤ vartheta p νg κf κg ε0 R σ α s := by
    rw [vartheta_def]
    positivity
  have hZ_adp : StronglyAdapted ℱ Z := fun k ↦
    continuous_norm.comp_stronglyMeasurable
      ((measurable_slpmmState hC_ne hC_comp hC_conv hG_meas hv0_meas hv_meas
        hσ hα x0 hξ k).snd.stronglyMeasurable)
  have hZ0 : Z 0 =ᵐ[P] 0 := Filter.Eventually.of_forall fun ω ↦ by simp [Z]
  have hZ_step : ∀ k, ∀ᵐ ω ∂P, |Z (k + 1) ω - Z k ω| ≤ σ * beta0 p νg κg R := fun k ↦
    Filter.Eventually.of_forall fun ω ↦
      abs_norm_slpmmDual_succ_sub_le hC_ne hC_comp hC_conv hC_diam v0 hG_bdd hv_bdd hκg
        hσ hα hx0 ξ k ω
  have hZ_drift : ∀ k, ∀ᵐ ω ∂P,
      vartheta p νg κf κg ε0 R σ α s ≤ Z k ω →
        P[fun ω' ↦ Z (k + s) ω' - Z k ω' | ℱ k] ω ≤ -(s : ℝ) * (σ * ε0 / 2) := fun k ↦ by
    filter_upwards [condExp_norm_slpmmDual_add_sub_le hC_ne hC_comp hC_conv hC_diam
      hG_meas hv0_meas hv_meas hG_bdd hv0_bdd hv_bdd hκg hv_sub hσ hα hx0 hxHat hε0
      hslater hξ hξ_indep hξ_ident k hs] with ω hω hge
    have hnotlt : ¬ (Z k ω < vartheta p νg κf κg ε0 R σ α s) := not_lt.mpr hge
    simpa [Z, ℱ, hnotlt, neg_mul] using hω
  exact ⟨hθ_nn, mul_pos hσ hβ_pos, by nlinarith, hZ_adp, hZ0, hZ_step, hZ_drift⟩

/-- Uniform expectation bound `E[‖λ^t‖] ≤ ψ(σ, α, s)` for every iterate `t : ℕ`. -/
theorem integral_norm_slpmmDual_le_psi [MeasurableSpace Ξ] [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {R : ℝ} (hC_diam : ∀ x' ∈ C, ∀ x'' ∈ C, ‖x' - x''‖ ≤ R)
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p)}
    {v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n)}
    (hG_meas : Measurable (Function.uncurry G))
    (hv0_meas : Measurable (Function.uncurry v0))
    (hv_meas : ∀ i : Fin p, Measurable (Function.uncurry fun x z ↦ v x z i))
    {νg κf κg : ℝ} (hG_bdd : ∀ x ∈ C, ∀ z, ‖G x z‖ ≤ νg)
    (hv0_bdd : ∀ x ∈ C, ∀ z, ‖v0 x z‖ ≤ κf)
    (hv_bdd : ∀ x ∈ C, ∀ z (i : Fin p), ‖v x z i‖ ≤ κg) (hκg : 0 ≤ κg)
    (hv_sub : ∀ x ∈ C, ∀ y ∈ C, ∀ z (i : Fin p),
      (G x z).ofLp i + ⟪v x z i, y - x⟫_ℝ ≤ (G y z).ofLp i)
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    {x0 xHat : EuclideanSpace ℝ (Fin n)} (hx0 : x0 ∈ C) (hxHat : xHat ∈ C)
    {ε0 : ℝ} (hε0 : 0 < ε0)
    (hslater : ∀ i : Fin p, (gVec Pξ G xHat).ofLp i ≤ -ε0)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ j, Measurable (ξ j))
    (hξ_indep : iIndepFun ξ P) (hξ_ident : ∀ j, Measure.map (ξ j) P = Pξ)
    {s : ℕ} (hs : 1 ≤ s) (t : ℕ) :
    ∫ ω, ‖slpmmDual C G v0 v σ α x0 ξ t ω‖ ∂P ≤ psi p νg κf κg ε0 R σ α s := by
  obtain ⟨ω₀⟩ := nonempty_of_prob P
  have hR : 0 ≤ R := (norm_nonneg _).trans (hC_diam x0 hx0 x0 hx0)
  have hνg : 0 ≤ νg := (norm_nonneg _).trans (hG_bdd x0 hx0 (ξ 0 ω₀))
  have hκf : 0 ≤ κf := (norm_nonneg _).trans (hv0_bdd x0 hx0 (ξ 0 ω₀))
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hzero : ∀ ω, ‖slpmmDual C G v0 v σ α x0 ξ t ω‖ = 0 := fun ω ↦ by
      rw [← Real.sqrt_sq (norm_nonneg _), euclidean_norm_sq_eq_sum]
      simp
    simp only [hzero, integral_zero]
    exact (psi_zero_pos (κg := κg) hνg hκf hR hε0 hσ hα hs).le
  · obtain ⟨hθ_nn, hδ_pos, hζ_le, hZ_adp, hZ0, hZ_step, hZ_drift⟩ :=
      slpmmDual_drift_conditions hC_ne hC_comp hC_conv hC_diam hG_meas hv0_meas hv_meas
        hG_bdd hv0_bdd hv_bdd hκg hv_sub hσ hα hx0 hxHat hε0 hslater hξ hξ_indep hξ_ident hs hp
    have hynw := ProbabilityTheory.integral_le_of_piecewise_drift (P := P)
      (ℱ := prefixFiltration ξ hξ) (Z := fun k ω ↦ ‖slpmmDual C G v0 v σ α x0 ξ k ω‖)
      (t₀ := s) (θ := vartheta p νg κf κg ε0 R σ α s)
      (δmax := σ * beta0 p νg κg R) (ζ := σ * ε0 / 2)
      hs hθ_nn hδ_pos (by positivity) hζ_le hZ_adp hZ0 hZ_step hZ_drift t
    exact hynw.trans_eq (piecewise_drift_bound_eq_psi hσ hε0 hs)

/-- High-probability tail bound `P.real {ω | φ(σ, α, s, μ) ≤ ‖λ^t ω‖} ≤ μ` for every `0 < μ` and
`t : ℕ`. -/
theorem measureReal_norm_slpmmDual_ge_le [MeasurableSpace Ξ] [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {R : ℝ} (hC_diam : ∀ x' ∈ C, ∀ x'' ∈ C, ‖x' - x''‖ ≤ R)
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin p)}
    {v0 : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n) → Ξ → Fin p → EuclideanSpace ℝ (Fin n)}
    (hG_meas : Measurable (Function.uncurry G))
    (hv0_meas : Measurable (Function.uncurry v0))
    (hv_meas : ∀ i : Fin p, Measurable (Function.uncurry fun x z ↦ v x z i))
    {νg κf κg : ℝ} (hG_bdd : ∀ x ∈ C, ∀ z, ‖G x z‖ ≤ νg)
    (hv0_bdd : ∀ x ∈ C, ∀ z, ‖v0 x z‖ ≤ κf)
    (hv_bdd : ∀ x ∈ C, ∀ z (i : Fin p), ‖v x z i‖ ≤ κg) (hκg : 0 ≤ κg)
    (hv_sub : ∀ x ∈ C, ∀ y ∈ C, ∀ z (i : Fin p),
      (G x z).ofLp i + ⟪v x z i, y - x⟫_ℝ ≤ (G y z).ofLp i)
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    {x0 xHat : EuclideanSpace ℝ (Fin n)} (hx0 : x0 ∈ C) (hxHat : xHat ∈ C)
    {ε0 : ℝ} (hε0 : 0 < ε0)
    (hslater : ∀ i : Fin p, (gVec Pξ G xHat).ofLp i ≤ -ε0)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ j, Measurable (ξ j))
    (hξ_indep : iIndepFun ξ P) (hξ_ident : ∀ j, Measure.map (ξ j) P = Pξ)
    {μ : ℝ} (hμ : 0 < μ) {s : ℕ} (hs : 1 ≤ s) (t : ℕ) :
    P.real {ω | phi p νg κf κg ε0 R σ α μ s ≤ ‖slpmmDual C G v0 v σ α x0 ξ t ω‖} ≤ μ := by
  obtain ⟨ω₀⟩ := nonempty_of_prob P
  have hR : 0 ≤ R := (norm_nonneg _).trans (hC_diam x0 hx0 x0 hx0)
  have hνg : 0 ≤ νg := (norm_nonneg _).trans (hG_bdd x0 hx0 (ξ 0 ω₀))
  have hκf : 0 ≤ κf := (norm_nonneg _).trans (hv0_bdd x0 hx0 (ξ 0 ω₀))
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rcases le_or_gt 1 μ with hμ1 | hμ1
    · exact measureReal_le_one.trans hμ1
    · have hzero : ∀ ω, ‖slpmmDual C G v0 v σ α x0 ξ t ω‖ = 0 := fun ω ↦ by
        rw [← Real.sqrt_sq (norm_nonneg _), euclidean_norm_sq_eq_sum]
        simp
      have hpsi_pos := psi_zero_pos (κg := κg) hνg hκf hR hε0 hσ hα hs
      have hlog_nn : 0 ≤ Real.log (1 / μ) :=
        Real.log_nonneg ((one_le_div hμ).mpr hμ1.le)
      have hβ0_nn : 0 ≤ beta0 0 νg κg R := by rw [beta0_def]; positivity
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
      have hphi_pos : 0 < phi 0 νg κf κg ε0 R σ α μ s := by
        rw [phi_def]
        have htail : 0 ≤ (8 * (beta0 0 νg κg R) ^ 2 / ε0) * Real.log (1 / μ) * σ * (s : ℝ) := by
          positivity
        linarith
      have hemp_set :
          {ω | phi 0 νg κf κg ε0 R σ α μ s ≤ ‖slpmmDual C G v0 v σ α x0 ξ t ω‖} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, hzero ω]
        linarith
      rw [hemp_set, measureReal_empty]
      exact hμ.le
  · obtain ⟨hθ_nn, hδ_pos, hζ_le, hZ_adp, hZ0, hZ_step, hZ_drift⟩ :=
      slpmmDual_drift_conditions hC_ne hC_comp hC_conv hC_diam hG_meas hv0_meas hv_meas
        hG_bdd hv0_bdd hv_bdd hκg hv_sub hσ hα hx0 hxHat hε0 hslater hξ hξ_indep hξ_ident hs hp
    have hynw := ProbabilityTheory.measureReal_ge_le_of_piecewise_drift
      (P := P) (ℱ := prefixFiltration ξ hξ)
      (Z := fun k ω ↦ ‖slpmmDual C G v0 v σ α x0 ξ k ω‖)
      (t₀ := s) (θ := vartheta p νg κf κg ε0 R σ α s)
      (δmax := σ * beta0 p νg κg R) (ζ := σ * ε0 / 2) (μ := μ)
      hs hθ_nn hδ_pos (by positivity) hζ_le hμ
      hZ_adp hZ0 hZ_step hZ_drift t
    rwa [piecewise_drift_tail_eq_phi hσ hε0 hs] at hynw

end DualBounds

end Papers.arxiv_2106_11577
