module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhishuai Guo, Yi Xu, Wotao Yin, Rong Jin, and Tianbao Yang, "A Novel Convergence Analysis for
Algorithms of the Adam Family and Beyond", arXiv:2104.14840 (v7),
https://arxiv.org/abs/2104.14840. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2104_14840.AdamConvergenceConst

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Non-Convex Convergence of Adam-Style Algorithms

Formalizes Section 4, Theorem 1 (`\label{thm:2}`, Appendix C, via
`Papers.«arxiv-2104.14840».AdamConvergenceConst`) and Theorem 2 (`\label{thm:SHB_decrease}`,
Appendix D) of Guo–Xu–Yin–Jin–Yang (`arXiv:2104.14840v7`), establishing non-asymptotic convergence
rates for both the average expected squared gradient norm and the average SEMA
gradient-estimation error of Algorithm 1 (ASA) over `EuclideanSpace ℝ (Fin d)` under constant and
$O(1/\sqrt{t+1})$ decreasing schedules, together with a counterexample demonstrating the necessity
of bounding `γ * c` in Theorem 1 and a concrete 2D intended-domain witness, under standard Lean
axioms.

## Main declarations

* **Constant-schedule convergence (re-exported from `AdamConvergenceConst`)**:
  `Papers.«arxiv-2104.14840».asaX`, `Papers.«arxiv-2104.14840».asaV`,
  `Papers.«arxiv-2104.14840».asaGradErr`, `Papers.«arxiv-2104.14840».asa_const_avg_grad_sq_le`,
  `Papers.«arxiv-2104.14840».asa_const_convergence_grad`,
  `Papers.«arxiv-2104.14840».asa_const_isEpsStationary`,
  `Papers.«arxiv-2104.14840».asa_const_avg_var_le`,
  `Papers.«arxiv-2104.14840».asa_const_convergence_var`.
* **Decreasing-schedule convergence (Theorem 2, Appendix D)**:
  `Papers.«arxiv-2104.14840».decGamma`, `Papers.«arxiv-2104.14840».decEta`,
  `Papers.«arxiv-2104.14840».decEta_eq_min_and_smooth_step`,
  `Papers.«arxiv-2104.14840».asa_decreasing_weighted_grad_sq_le`,
  `Papers.«arxiv-2104.14840».asa_decreasing_avg_grad_sq_le`,
  `Papers.«arxiv-2104.14840».asa_decreasing_avg_var_le`,
  `Papers.«arxiv-2104.14840».asa_decreasing_convergence_of_horizon`.
* **Erratum counterexample and intended-domain witness**:
  `Papers.«arxiv-2104.14840».exists_thm1_unbounded_c_counterexample`,
  `Papers.«arxiv-2104.14840».exists_adamConvergence_witness`.

## Source correspondence

From `main.tex` (`arXiv:2104.14840v7`):

* Section 4, Theorem 1 (`\label{thm:2}`, `lines 573–579`) and Appendix C (`lines 891–938`):
  re-exported from `Papers.«arxiv-2104.14840».AdamConvergenceConst`.
* Section 4, Theorem 2 (`\label{thm:SHB_decrease}`, `lines 585–595`) and Appendix D
  (`lines 939–1000`): `Papers.«arxiv-2104.14840».decGamma`, `Papers.«arxiv-2104.14840».decEta`,
  `Papers.«arxiv-2104.14840».decEta_eq_min_and_smooth_step`,
  `Papers.«arxiv-2104.14840».asa_decreasing_weighted_grad_sq_le`,
  `Papers.«arxiv-2104.14840».asa_decreasing_avg_grad_sq_le`,
  `Papers.«arxiv-2104.14840».asa_decreasing_avg_var_le`,
  `Papers.«arxiv-2104.14840».asa_decreasing_convergence_of_horizon`.

## Formalization notes

* Theorem 1 (`\label{thm:2}`, `line 574`) omits `γ ≤ 1`, `γ ≤ c_l / (8 * c_u * σ ^ 2 * c)`
  (used in Appendix C `line 918`), and `η ≤ c_l / (2 * L_F * c_u ^ 2)` (commented out in source
  `line 574`, needed for Lemma 2). Without an upper bound on `γ * c`, the conclusion of Theorem 1
  fails as shown in `Papers.«arxiv-2104.14840».exists_thm1_unbounded_c_counterexample`.
* Appendix C (`lines 931–932`) omits the factor `2` from
  `‖v_{t+1}‖ ^ 2 ≤ 2 * Δ_t + 2 * ‖∇F(x_t)‖ ^ 2`; see `asa_const_convergence_var`.
* Theorem 2 (`\label{thm:SHB_decrease}`, `lines 587–590`) omits Assumption 2 and
  `γ₀ ≤ √(c_l / c_u)` ensuring `γ_t ≤ 1` and
  `η_t = γ_t √c_l / (2 L_F √(c_u ^ 3)) ≤ c_l / (2 L_F c_u ^ 2)`; Appendix D (`line 943`) writes
  `γ_t` instead of `γ_{t+1}` when applying Lemma 1 to `Δ_{t+1} = ‖v_{t+2} - ∇F(x_{t+1})‖ ^ 2`.
  Using `Preliminaries.integral_sema_step_le_sharp` absorbs the `γ_{t+1}` index shift cleanly.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2104_14840

/-! ### Theorem 2: Convergence of ASA with decreasing hyperparameters (Appendix D) -/

section DecreasingSchedule

/-- Decreasing SEMA weight schedule `γ t = γ₀ / √(t + 1)`. -/
def decGamma (γ₀ : ℝ) (t : ℕ) : ℝ := γ₀ / Real.sqrt ((t : ℝ) + 1)

/-- Defining formula for `Papers.«arxiv-2104.14840».decGamma`. -/
theorem decGamma_def (γ₀ : ℝ) (t : ℕ) : decGamma γ₀ t = γ₀ / Real.sqrt ((t : ℝ) + 1) := rfl

/-- Pointwise evaluation of `Papers.«arxiv-2104.14840».decGamma`. -/
@[simp, grind =]
theorem decGamma_apply (γ₀ : ℝ) (t : ℕ) : decGamma γ₀ t = γ₀ / Real.sqrt ((t : ℝ) + 1) := rfl

/-- Decreasing step-size schedule `η t = decGamma γ₀ t * √c_l / (2 * L_F * √(c_u ^ 3))`. -/
def decEta (γ₀ c_l c_u L_F : ℝ) (t : ℕ) : ℝ :=
  decGamma γ₀ t * Real.sqrt c_l / (2 * L_F * Real.sqrt (c_u ^ 3))

/-- Defining formula for `Papers.«arxiv-2104.14840».decEta`. -/
theorem decEta_def (γ₀ c_l c_u L_F : ℝ) (t : ℕ) :
    decEta γ₀ c_l c_u L_F t = decGamma γ₀ t * Real.sqrt c_l / (2 * L_F * Real.sqrt (c_u ^ 3)) :=
  rfl

/-- Pointwise evaluation of `Papers.«arxiv-2104.14840».decEta`. -/
@[simp, grind =]
theorem decEta_apply (γ₀ c_l c_u L_F : ℝ) (t : ℕ) :
    decEta γ₀ c_l c_u L_F t = decGamma γ₀ t * Real.sqrt c_l / (2 * L_F * Real.sqrt (c_u ^ 3)) :=
  rfl

private lemma sqrt_cube_eq {x : ℝ} (hx : 0 ≤ x) : Real.sqrt (x ^ 3) = x * Real.sqrt x := by
  rw [show x ^ 3 = x ^ 2 * x by ring, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx]

private lemma decGamma_le_init {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (t : ℕ) : decGamma γ₀ t ≤ γ₀ := by
  have h1 : (1 : ℝ) ≤ Real.sqrt ((t : ℝ) + 1) := by
    rw [Real.le_sqrt zero_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) t]
  exact div_le_self hγ₀.le h1

private lemma decGamma_pos {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (t : ℕ) : 0 < decGamma γ₀ t :=
  div_pos hγ₀ (Real.sqrt_pos.mpr (by positivity))

private lemma decGamma_antitone {γ₀ : ℝ} (hγ₀ : 0 < γ₀) {s t : ℕ} (hst : s ≤ t) :
    decGamma γ₀ t ≤ decGamma γ₀ s :=
  div_le_div_of_nonneg_left hγ₀.le (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_succ hst))

private lemma decEta_antitone {γ₀ c_l c_u L_F : ℝ} (hγ₀ : 0 < γ₀) (hcu : 0 < c_u) (hLF : 0 < L_F)
    {s t : ℕ} (hst : s ≤ t) : decEta γ₀ c_l c_u L_F t ≤ decEta γ₀ c_l c_u L_F s :=
  div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (decGamma_antitone hγ₀ hst) (Real.sqrt_nonneg c_l)) (by positivity)

private lemma decGamma_ratio {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (t : ℕ) :
    decGamma γ₀ t / decGamma γ₀ (t + 1) = Real.sqrt (((t : ℝ) + 2) / ((t : ℝ) + 1)) := by
  simp only [decGamma_apply]
  have hcast : ((t + 1 : ℕ) : ℝ) + 1 = (t : ℝ) + 2 := by push_cast; ring
  rw [hcast, Real.sqrt_div (by positivity : (0 : ℝ) ≤ (t : ℝ) + 2)]
  field_simp [hγ₀.ne', (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (t : ℝ) + 1)).ne',
    (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (t : ℝ) + 2)).ne']

private lemma sqrt_three_half_combo {γ₀ : ℝ} (hγ₀_le : γ₀ ≤ 1) :
    γ₀ + Real.sqrt (3 / 2) * (1 - γ₀ / Real.sqrt 2) ≤ 3 / 2 := by
  have hprod : Real.sqrt (3 / 2) * (γ₀ / Real.sqrt 2) = γ₀ * (Real.sqrt 3 / 2) := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3)]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']; nlinarith [hsq2]
  have hsq3_le2 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsq32_le : Real.sqrt (3 / 2) ≤ 1 / 2 + Real.sqrt 3 / 2 := by
    have h13 : 1 ≤ Real.sqrt 3 := by rw [Real.le_sqrt zero_le_one (by norm_num)]; norm_num
    have hsq : (Real.sqrt (3 / 2)) ^ 2 ≤ (1 / 2 + Real.sqrt 3 / 2) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    nlinarith [Real.sqrt_nonneg (3 / 2), Real.sqrt_nonneg 3]
  linarith [mul_le_mul_of_nonneg_right hγ₀_le (show 0 ≤ 1 - Real.sqrt 3 / 2 by linarith)]

private lemma sqrt_ratio_div_succ_le (k : ℕ) :
    Real.sqrt (((k : ℝ) + 3) / ((k : ℝ) + 2)) / ((k : ℝ) + 3) ≤ ((k : ℝ) + 2)⁻¹ := by
  have h2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have h3 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
  rw [Real.sqrt_div h3.le, div_le_iff₀ h3, inv_mul_eq_div,
    div_le_div_iff₀ (Real.sqrt_pos.mpr h2) h2]
  have hsq : (Real.sqrt ((k : ℝ) + 3) * ((k : ℝ) + 2)) ^ 2 ≤
      (((k : ℝ) + 3) * Real.sqrt ((k : ℝ) + 2)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt h3.le, Real.sq_sqrt h2.le]; nlinarith
  nlinarith [mul_nonneg (Real.sqrt_nonneg ((k : ℝ) + 3)) h2.le,
    mul_nonneg h3.le (Real.sqrt_nonneg ((k : ℝ) + 2))]

private lemma sqrt_add_two_div_le (T : ℕ) :
    Real.sqrt (((T + 1 : ℕ) : ℝ) + 1) / ((T : ℝ) + 1) ≤ Real.sqrt 2 / Real.sqrt ((T : ℝ) + 1) := by
  have hT1 : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  have hcast : ((T + 1 : ℕ) : ℝ) + 1 = (T : ℝ) + 2 := by push_cast; ring
  rw [hcast, div_le_div_iff₀ hT1 (Real.sqrt_pos.mpr hT1)]
  have hsq : (Real.sqrt ((T : ℝ) + 2) * Real.sqrt ((T : ℝ) + 1)) ^ 2 ≤
      (Real.sqrt 2 * ((T : ℝ) + 1)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hT1.le,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [Nat.cast_nonneg (α := ℝ) T]
  nlinarith [mul_nonneg (Real.sqrt_nonneg ((T : ℝ) + 2)) (Real.sqrt_nonneg ((T : ℝ) + 1)),
    mul_nonneg (Real.sqrt_nonneg 2) hT1.le]

private lemma weighted_shifted_sum_le_of_geom_decay {a b γ w : ℕ → ℝ} {T : ℕ}
    (ha_nn : ∀ t ≤ T + 1, 0 ≤ a t) (hw_nn : ∀ t ≤ T + 1, 0 ≤ w t)
    (hw_anti : ∀ k < T, w (k + 2) ≤ w (k + 1))
    (hstep : ∀ k < T, a (k + 2) ≤ (1 - γ (k + 2)) * a (k + 1) + b (k + 1)) :
    ∑ k ∈ Finset.range T, w (k + 1) * (γ (k + 2) * a (k + 1)) ≤
      w 1 * a 1 + ∑ k ∈ Finset.range T, w (k + 1) * b (k + 1) := by
  have htel : ∀ n ≤ T,
      ∑ k ∈ Finset.range n, w (k + 1) * (γ (k + 2) * a (k + 1)) + w (n + 1) * a (n + 1) ≤
        w 1 * a 1 + ∑ k ∈ Finset.range n, w (k + 1) * b (k + 1) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have ih' := ih (Nat.le_of_succ_le hk)
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 := mul_le_mul_of_nonneg_left
        (show γ (k + 2) * a (k + 1) ≤ a (k + 1) - a (k + 2) + b (k + 1) by linarith [hstep k hk])
        (hw_nn (k + 1) (by omega))
      have h2 := mul_le_mul_of_nonneg_right (hw_anti k hk) (ha_nn (k + 2) (by omega))
      linarith
  linarith [htel T le_rfl, mul_nonneg (hw_nn (T + 1) le_rfl) (ha_nn (T + 1) le_rfl)]

/-- **Decreasing schedule admissibility:** whenever `0 < c_l ≤ c_u`, `0 < L_F`, and
`0 < γ₀ ≤ √(c_l / c_u)`, the decreasing step size `decEta γ₀ c_l c_u L_F t` equals
`min (decGamma γ₀ t * √c_l / (2 * L_F * √(c_u ^ 3))) (1 / (2 * L_F * c_u))` and satisfies
`decEta γ₀ c_l c_u L_F t * L_F ≤ c_l / (2 * c_u ^ 2)` for every `t : ℕ`. -/
theorem decEta_eq_min_and_smooth_step {γ₀ c_l c_u L_F : ℝ} (hcl : 0 < c_l) (hlu : c_l ≤ c_u)
    (hLF : 0 < L_F) (hγ₀ : 0 < γ₀) (hγ₀_le : γ₀ ≤ Real.sqrt (c_l / c_u)) (t : ℕ) :
    decEta γ₀ c_l c_u L_F t =
        min (decGamma γ₀ t * Real.sqrt c_l / (2 * L_F * Real.sqrt (c_u ^ 3)))
          (1 / (2 * L_F * c_u)) ∧
      decEta γ₀ c_l c_u L_F t * L_F ≤ c_l / (2 * c_u ^ 2) := by
  have hcu : 0 < c_u := hcl.trans_le hlu
  have hγt : decGamma γ₀ t ≤ Real.sqrt c_l / Real.sqrt c_u := by
    rw [← Real.sqrt_div hcl.le]; exact (decGamma_le_init hγ₀ t).trans hγ₀_le
  have hη_le_smooth : decEta γ₀ c_l c_u L_F t ≤ c_l / (2 * L_F * c_u ^ 2) := by
    rw [decEta_apply, sqrt_cube_eq hcu.le]
    have hmul : decGamma γ₀ t * Real.sqrt c_l ≤ c_l / Real.sqrt c_u := calc
      decGamma γ₀ t * Real.sqrt c_l ≤ (Real.sqrt c_l / Real.sqrt c_u) * Real.sqrt c_l :=
        mul_le_mul_of_nonneg_right hγt (Real.sqrt_nonneg c_l)
      _ = c_l / Real.sqrt c_u := by rw [div_mul_eq_mul_div, Real.mul_self_sqrt hcl.le]
    calc decGamma γ₀ t * Real.sqrt c_l / (2 * L_F * (c_u * Real.sqrt c_u))
        ≤ (c_l / Real.sqrt c_u) / (2 * L_F * (c_u * Real.sqrt c_u)) :=
          div_le_div_of_nonneg_right hmul (by positivity)
      _ = c_l / (2 * L_F * c_u ^ 2) := by
          have hsq := Real.mul_self_sqrt hcu.le
          field_simp [hLF.ne', hcu.ne', (Real.sqrt_pos.mpr hcu).ne']; nlinarith [hsq]
  have hη_le_half : decEta γ₀ c_l c_u L_F t ≤ 1 / (2 * L_F * c_u) := hη_le_smooth.trans (by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hlu (by positivity : 0 ≤ 2 * L_F * c_u)])
  refine ⟨(min_eq_left hη_le_half).symm,
    (mul_le_mul_of_nonneg_right hη_le_smooth hLF.le).trans_eq (by field_simp [hLF.ne', hcu.ne'])⟩

private lemma decEta_sq_le_quarter {γ₀ c_l c_u L_F : ℝ} (hcl : 0 < c_l) (hlu : c_l ≤ c_u)
    (hLF : 0 < L_F) (hγ₀ : 0 < γ₀) (hγ₀_le : γ₀ ≤ Real.sqrt (c_l / c_u)) (t : ℕ) :
    L_F ^ 2 * decEta γ₀ c_l c_u L_F t ^ 2 * c_u ^ 2 ≤ 1 / 4 := by
  have hcu : 0 < c_u := hcl.trans_le hlu
  have hpos : 0 < decEta γ₀ c_l c_u L_F t := by rw [decEta_apply, decGamma_apply]; positivity
  have h1 := (le_div_iff₀ (by positivity : 0 < 2 * L_F * c_u)).mp
    ((decEta_eq_min_and_smooth_step hcl hlu hLF hγ₀ hγ₀_le t).1.le.trans (min_le_right _ _))
  have hsq := pow_le_pow_left₀ (mul_nonneg hpos.le (by positivity)) h1 2
  have hrew : (decEta γ₀ c_l c_u L_F t * (2 * L_F * c_u)) ^ 2 =
      4 * (L_F ^ 2 * decEta γ₀ c_l c_u L_F t ^ 2 * c_u ^ 2) := by ring
  linarith

private lemma one_add_log_div_sqrt_le {K x : ℝ} (hK : 1 ≤ K)
    (hx : (6 * K * (1 + Real.log (6 * K))) ^ 2 ≤ x) :
    (1 + Real.log x) / Real.sqrt x ≤ 1 / K := by
  have hlog6K_nn : 0 ≤ Real.log (6 * K) := Real.log_nonneg (by linarith)
  set L : ℝ := 1 + Real.log (6 * K)
  have hL_le : L ≤ 6 * K := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 6 * K)]
  set B : ℝ := 6 * K * L
  have hB_pos : 0 < B := by positivity
  have hlogB : Real.log B ≤ 2 * Real.log (6 * K) := calc
    Real.log B ≤ Real.log ((6 * K) ^ 2) := Real.log_le_log hB_pos (by
      calc B = (6 * K) * L := rfl
        _ ≤ (6 * K) * (6 * K) := mul_le_mul_of_nonneg_left hL_le (by linarith)
        _ = (6 * K) ^ 2 := by ring)
    _ = 2 * Real.log (6 * K) := by rw [Real.log_pow]; norm_num
  set t : ℝ := x / B ^ 2
  have ht_ge1 : 1 ≤ t := (one_le_div (sq_pos_of_pos hB_pos)).mpr hx
  have ht_pos : 0 < t := by linarith
  have hx_eq : x = t * B ^ 2 := (div_mul_cancel₀ x (sq_pos_of_pos hB_pos).ne').symm
  have hsqrt_t : 1 ≤ Real.sqrt t := by rw [Real.le_sqrt zero_le_one ht_pos.le]; linarith
  have hsqrt_x : Real.sqrt x = Real.sqrt t * B := by
    rw [hx_eq, Real.sqrt_mul ht_pos.le, Real.sqrt_sq hB_pos.le]
  have hlog_t : Real.log t ≤ 2 * (Real.sqrt t - 1) := by
    have h2 : Real.log t = 2 * Real.log (Real.sqrt t) := by
      conv_lhs => rw [← Real.sq_sqrt ht_pos.le]
      rw [Real.log_pow]; norm_num
    linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht_pos)]
  have hlog_x : Real.log x = Real.log t + 2 * Real.log B := by
    rw [hx_eq, Real.log_mul ht_pos.ne' (sq_pos_of_pos hB_pos).ne', Real.log_pow]; norm_num
  have hnum : 1 + Real.log x ≤ Real.sqrt t * (4 * L) := by
    have h2 := le_mul_of_one_le_left (by positivity : 0 ≤ 4 * Real.log (6 * K)) hsqrt_t
    dsimp only [L] at h2 ⊢; linarith
  rw [hsqrt_x, div_le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr ht_pos) hB_pos) (by linarith : 0 < K)]
  have hmul := mul_le_mul_of_nonneg_right hnum (by linarith : 0 ≤ K)
  have hB_eq : Real.sqrt t * B = Real.sqrt t * (6 * L) * K := by dsimp only [B]; ring
  have hpos_tLK : 0 ≤ Real.sqrt t * L * K := by positivity
  linarith

section DecreasingMain

variable {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℕ m} {L_F c_l c_u σ c γ₀ F_star Δ_F ε : ℝ}
  {F : EuclideanSpace ℝ (Fin d) → ℝ}
  {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} {s O : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
  (hF : TauCeti.HasLipschitzGrad L_F F gradF) (hLF : 0 < L_F) (hσ : 0 < σ)
  (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hv₀_meas : StronglyMeasurable[ℱ 0] v₀)
  (hs_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (s t))
  (hO_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (O t))
  (hx₀_L2 : MemLp x₀ 2 P) (hv₀_L2 : MemLp v₀ 2 P) (hs_bd : IsStochasticAdaptiveBound s c_l c_u)
  (horacle : IsFilteredAffineVarOracle P ℱ gradF
    (asaX x₀ v₀ (fun k ↦ 1 - decGamma γ₀ k) (decEta γ₀ c_l c_u L_F) s O) O σ c)
  (hF_min : ∀ z, F_star ≤ F z) (hΔF : ∫ ω, (F (x₀ ω) - F_star) ∂P ≤ Δ_F)
  (hγ₀_pos : 0 < γ₀) (hγ₀_c : γ₀ ≤ c_l / (8 * σ ^ 2 * c * c_u))
  (hγ₀_sqrt : γ₀ ≤ Real.sqrt (c_l / c_u))

include hF hLF hσ hx₀_meas hv₀_meas hs_meas hO_meas hx₀_L2 hv₀_L2 hs_bd horacle hF_min hΔF hγ₀_pos
  hγ₀_c hγ₀_sqrt

/-- **Weighted gradient sum bound for decreasing-schedule ASA:** with `γ t = γ₀ / √(t + 1)` and
`η t = γ t * √c_l / (2 * L_F * √(c_u ^ 3))` where `0 < γ₀ ≤ min (c_l / (8 * σ ^ 2 * c * c_u))`
`(√(c_l / c_u))`,
`∑ t ≤ T, η t * c_l * E‖gradF (x t)‖ ^ 2 ≤ 4 * Δ_F + (√c_l / (L_F * √c_u)) * EΔ₀ +`
`(2 * √c_l / (L_F * √c_u)) * σ ^ 2 * γ₀ ^ 2 * (1 + Real.log (T + 1))`. -/
theorem asa_decreasing_weighted_grad_sq_le (T : ℕ) :
    ∑ t ∈ Finset.range (T + 1),
        decEta γ₀ c_l c_u L_F t * c_l *
          ∫ ω, ‖gradF (asaX x₀ v₀ (fun k ↦ 1 - decGamma γ₀ k)
            (decEta γ₀ c_l c_u L_F) s O t ω)‖ ^ 2 ∂P ≤
      4 * Δ_F + (Real.sqrt c_l / (L_F * Real.sqrt c_u)) *
          ∫ ω, asaGradErr gradF x₀ v₀ (fun k ↦ 1 - decGamma γ₀ k)
            (decEta γ₀ c_l c_u L_F) s O 0 ω ∂P +
        (2 * Real.sqrt c_l / (L_F * Real.sqrt c_u)) * σ ^ 2 * γ₀ ^ 2 *
          (1 + Real.log ((T : ℝ) + 1)) := by
  have hcl : 0 < c_l := hs_bd.1
  have hlu : c_l ≤ c_u := hs_bd.2.1
  have hcu : 0 < c_u := hcl.trans_le hlu
  have hc : 0 < c := horacle.2.1
  have hγ₀_le_one : γ₀ ≤ 1 := hγ₀_sqrt.trans (by
    rw [Real.sqrt_le_one]; exact (div_le_one hcu).mpr hlu)
  set K : ℝ := Real.sqrt c_l / (2 * L_F * Real.sqrt (c_u ^ 3))
  have hK_pos : 0 < K := by positivity
  have hη_eq : ∀ t, decEta γ₀ c_l c_u L_F t = K * decGamma γ₀ t := fun t ↦ by
    rw [decEta_apply]; ring
  have h2Kcu : 2 * K * c_u = Real.sqrt c_l / (L_F * Real.sqrt c_u) := by
    dsimp only [K]; rw [sqrt_cube_eq hcu.le]
    field_simp [hLF.ne', hcu.ne', (Real.sqrt_pos.mpr hcu).ne']
  have hK2 : K ^ 2 * L_F ^ 2 * c_u ^ 3 = c_l / 4 := by
    dsimp only [K]; rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hcl.le,
      Real.sq_sqrt (by positivity : 0 ≤ c_u ^ 3)]
    field_simp [hLF.ne', hcu.ne']; ring
  have hη_pos : ∀ t, 0 < decEta γ₀ c_l c_u L_F t := fun t ↦ by
    rw [hη_eq]; exact mul_pos hK_pos (decGamma_pos hγ₀_pos t)
  have hγc : ∀ t, decGamma γ₀ t * σ ^ 2 * c * c_u ≤ c_l / 8 := fun t ↦ by
    linarith [(le_div_iff₀ (by positivity : 0 < 8 * σ ^ 2 * c * c_u)).mp
      ((decGamma_le_init hγ₀_pos t).trans hγ₀_c)]
  let a : ℕ → ℝ := fun t ↦ ∫ ω, asaGradErr gradF x₀ v₀ (fun k ↦ 1 - decGamma γ₀ k)
    (decEta γ₀ c_l c_u L_F) s O t ω ∂P
  let g : ℕ → ℝ := fun t ↦ ∫ ω, ‖gradF (asaX x₀ v₀ (fun k ↦ 1 - decGamma γ₀ k)
    (decEta γ₀ c_l c_u L_F) s O t ω)‖ ^ 2 ∂P
  let v : ℕ → ℝ := fun t ↦ ∫ ω, ‖asaV x₀ v₀ (fun k ↦ 1 - decGamma γ₀ k)
    (decEta γ₀ c_l c_u L_F) s O (t + 1) ω‖ ^ 2 ∂P
  let b : ℕ → ℝ := fun t ↦ decGamma γ₀ (t + 1) ^ 2 * σ ^ 2 +
    2 * decGamma γ₀ (t + 1) ^ 2 * σ ^ 2 * c * g t +
    (L_F ^ 2 * decEta γ₀ c_l c_u L_F t ^ 2 * c_u ^ 2 / decGamma γ₀ (t + 1) +
      2 * decGamma γ₀ (t + 1) ^ 2 * σ ^ 2 * c * L_F ^ 2 * decEta γ₀ c_l c_u L_F t ^ 2 * c_u ^ 2) *
      v t
  let w : ℕ → ℝ := fun t ↦ decEta γ₀ c_l c_u L_F t * c_u / (2 * decGamma γ₀ (t + 1))
  let w' : ℕ → ℝ := fun t ↦ if t = 0 then w 1 else w t
  have ha_nn : ∀ t, 0 ≤ a t := fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hg_nn : ∀ t, 0 ≤ g t := fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hv_nn : ∀ t, 0 ≤ v t := fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hw_eq : ∀ t, w t = (K * c_u / 2) * Real.sqrt (((t : ℝ) + 2) / ((t : ℝ) + 1)) := fun t ↦ by
    dsimp only [w]
    rw [hη_eq t, show K * decGamma γ₀ t * c_u / (2 * decGamma γ₀ (t + 1)) =
      (K * c_u / 2) * (decGamma γ₀ t / decGamma γ₀ (t + 1)) by ring, decGamma_ratio hγ₀_pos]
  have hw_nn : ∀ t, 0 ≤ w t := fun t ↦ by rw [hw_eq]; positivity
  have hstep : ∀ t, a (t + 1) ≤ (1 - decGamma γ₀ (t + 1)) * a t + b t := fun t ↦ by
    have h := integral_asa_sema_step_le_sharp (γ := decGamma γ₀) (η := decEta γ₀ c_l c_u L_F) hF
      hx₀_meas hv₀_meas hs_meas hO_meas hx₀_L2 hv₀_L2 hs_bd horacle (t := t)
      (decGamma_pos hγ₀_pos (t + 1)) ((decGamma_le_init hγ₀_pos (t + 1)).trans hγ₀_le_one)
    dsimp only [a, b, g, v] at h ⊢; linarith
  have htail := weighted_shifted_sum_le_of_geom_decay (T := T) (a := a) (b := b)
    (γ := decGamma γ₀) (w := w) (fun t _ ↦ ha_nn t) (fun t _ ↦ hw_nn t) (fun k _ ↦ by
      rw [hw_eq (k + 2), hw_eq (k + 1)]
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]) (fun k _ ↦ hstep (k + 1))
  have hSΔ_le : ∑ t ∈ Finset.range (T + 1), (decEta γ₀ c_l c_u L_F t * c_u / 2) * a t ≤
      (decEta γ₀ c_l c_u L_F 0 * c_u / 2 + w 1 * (1 - decGamma γ₀ 1)) * a 0 +
        ∑ t ∈ Finset.range (T + 1), w' t * b t := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hlhs : ∑ k ∈ Finset.range T, (decEta γ₀ c_l c_u L_F (k + 1) * c_u / 2) * a (k + 1) =
        ∑ k ∈ Finset.range T, w (k + 1) * (decGamma γ₀ (k + 2) * a (k + 1)) :=
      Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [w]
        have hne : decGamma γ₀ (k + 1 + 1) ≠ 0 := (decGamma_pos hγ₀_pos (k + 2)).ne'
        field_simp [hne]
    have hrhs : ∑ k ∈ Finset.range T, w' (k + 1) * b (k + 1) =
        ∑ k ∈ Finset.range T, w (k + 1) * b (k + 1) :=
      Finset.sum_congr rfl fun k _ ↦ by simp [w']
    have h0 := mul_le_mul_of_nonneg_left (hstep 0) (hw_nn 1)
    rw [hlhs, hrhs]; simp only [w', ↓reduceIte]; linarith
  have h32_val : (((1 : ℕ) : ℝ) + 2) / (((1 : ℕ) : ℝ) + 1) = 3 / 2 := by norm_num
  have hγ0_val : decGamma γ₀ 0 = γ₀ := by rw [decGamma_apply]; norm_num
  have hγ1_val : decGamma γ₀ 1 = γ₀ / Real.sqrt 2 := by rw [decGamma_apply]; norm_num
  have hγ1_sq : decGamma γ₀ 1 ^ 2 = γ₀ ^ 2 / 2 := by rw [decGamma_apply, div_pow]; norm_num
  have hsq32_half : Real.sqrt (3 / 2) / 2 ≤ 1 := by
    have : Real.sqrt (3 / 2) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have ha0_coeff : decEta γ₀ c_l c_u L_F 0 * c_u / 2 + w 1 * (1 - decGamma γ₀ 1) ≤
      (3 / 2 : ℝ) * (K * c_u / 2) := by
    rw [hη_eq 0, hw_eq 1, hγ0_val, hγ1_val, h32_val,
      show K * γ₀ * c_u / 2 + (K * c_u / 2) * Real.sqrt (3 / 2) * (1 - γ₀ / Real.sqrt 2) =
        (γ₀ + Real.sqrt (3 / 2) * (1 - γ₀ / Real.sqrt 2)) * (K * c_u / 2) by ring]
    exact mul_le_mul_of_nonneg_right (sqrt_three_half_combo hγ₀_le_one) (by positivity)
  have hw'_noise : ∀ t, w' t * (decGamma γ₀ (t + 1) ^ 2 * σ ^ 2) ≤
      (K * c_u / 2) * σ ^ 2 * γ₀ ^ 2 * ((t : ℝ) + 1)⁻¹ := fun t ↦ by
    cases t with
    | zero =>
      simp only [w', ↓reduceIte, hw_eq 1, h32_val, hγ1_sq, Nat.cast_zero, zero_add, inv_one,
        mul_one]
      rw [show (K * c_u / 2) * Real.sqrt (3 / 2) * (γ₀ ^ 2 / 2 * σ ^ 2) =
          ((K * c_u / 2) * σ ^ 2 * γ₀ ^ 2) * (Real.sqrt (3 / 2) / 2) by ring]
      exact mul_le_of_le_one_right (by positivity) hsq32_half
    | succ k =>
      simp only [w', Nat.succ_ne_zero, ↓reduceIte, hw_eq (k + 1)]
      have hc1 : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
      have hc2 : ((k + 1 : ℕ) : ℝ) + 2 = (k : ℝ) + 3 := by push_cast; ring
      have hγ2 : decGamma γ₀ (k + 2) ^ 2 = γ₀ ^ 2 / ((k : ℝ) + 3) := by
        rw [decGamma_apply, div_pow, Real.sq_sqrt (by positivity)]; push_cast; ring_nf
      rw [hγ2, hc1, hc2, show (K * c_u / 2) * Real.sqrt (((k : ℝ) + 3) / ((k : ℝ) + 2)) *
            (γ₀ ^ 2 / ((k : ℝ) + 3) * σ ^ 2) = ((K * c_u / 2) * σ ^ 2 * γ₀ ^ 2) *
              (Real.sqrt (((k : ℝ) + 3) / ((k : ℝ) + 2)) / ((k : ℝ) + 3)) by ring]
      exact mul_le_mul_of_nonneg_left (sqrt_ratio_div_succ_le k) (by positivity)
  have hw'_g : ∀ t, w' t * (2 * decGamma γ₀ (t + 1) ^ 2 * σ ^ 2 * c) ≤
      (1 / 8 : ℝ) * (decEta γ₀ c_l c_u L_F t * c_l) := fun t ↦ by
    cases t with
    | zero =>
      simp only [w', ↓reduceIte, hw_eq 1, h32_val, hγ1_sq, hη_eq 0, hγ0_val]
      have hc0 := hγc 0; rw [hγ0_val] at hc0
      rw [show (K * c_u / 2) * Real.sqrt (3 / 2) * (2 * (γ₀ ^ 2 / 2) * σ ^ 2 * c) =
          ((Real.sqrt (3 / 2) / 2) * (K * γ₀)) * (γ₀ * σ ^ 2 * c * c_u) by ring]
      calc ((Real.sqrt (3 / 2) / 2) * (K * γ₀)) * (γ₀ * σ ^ 2 * c * c_u)
          ≤ (1 * (K * γ₀)) * (c_l / 8) := mul_le_mul
            (mul_le_mul_of_nonneg_right hsq32_half (by positivity)) hc0
            (by positivity) (by positivity)
        _ = (1 / 8 : ℝ) * (K * γ₀ * c_l) := by ring
    | succ k =>
      simp only [w', Nat.succ_ne_zero, ↓reduceIte]; dsimp only [w]
      rw [show decEta γ₀ c_l c_u L_F (k + 1) * c_u / (2 * decGamma γ₀ (k + 2)) *
            (2 * decGamma γ₀ (k + 2) ^ 2 * σ ^ 2 * c) =
          decEta γ₀ c_l c_u L_F (k + 1) * (decGamma γ₀ (k + 2) * σ ^ 2 * c * c_u) by
        field_simp [(decGamma_pos hγ₀_pos (k + 2)).ne']]
      linarith [mul_le_mul_of_nonneg_left (hγc (k + 2)) (hη_pos (k + 1)).le]
  have hw'_v : ∀ t, w' t * (L_F ^ 2 * decEta γ₀ c_l c_u L_F t ^ 2 * c_u ^ 2 / decGamma γ₀ (t + 1) +
        2 * decGamma γ₀ (t + 1) ^ 2 * σ ^ 2 * c * L_F ^ 2 * decEta γ₀ c_l c_u L_F t ^ 2 * c_u ^ 2) ≤
      (1 / 4 : ℝ) * (decEta γ₀ c_l c_u L_F t * c_l) := fun t ↦ by
    have hη_nn : 0 ≤ decEta γ₀ c_l c_u L_F t := (hη_pos t).le
    have hterm2 : w' t * (2 * decGamma γ₀ (t + 1) ^ 2 * σ ^ 2 * c * L_F ^ 2 *
          decEta γ₀ c_l c_u L_F t ^ 2 * c_u ^ 2) ≤ (1 / 32 : ℝ) * (decEta γ₀ c_l c_u L_F t * c_l) :=
      calc w' t * (2 * decGamma γ₀ (t + 1) ^ 2 * σ ^ 2 * c * L_F ^ 2 *
              decEta γ₀ c_l c_u L_F t ^ 2 * c_u ^ 2)
          = (w' t * (2 * decGamma γ₀ (t + 1) ^ 2 * σ ^ 2 * c)) *
              (L_F ^ 2 * decEta γ₀ c_l c_u L_F t ^ 2 * c_u ^ 2) := by ring
        _ ≤ ((1 / 8 : ℝ) * (decEta γ₀ c_l c_u L_F t * c_l)) * (1 / 4 : ℝ) :=
            mul_le_mul (hw'_g t) (decEta_sq_le_quarter hcl hlu hLF hγ₀_pos hγ₀_sqrt t)
              (by positivity) (by positivity)
        _ = (1 / 32 : ℝ) * (decEta γ₀ c_l c_u L_F t * c_l) := by ring
    have hterm1 : w' t * (L_F ^ 2 * decEta γ₀ c_l c_u L_F t ^ 2 * c_u ^ 2 / decGamma γ₀ (t + 1)) ≤
        (7 / 32 : ℝ) * (decEta γ₀ c_l c_u L_F t * c_l) := by
      cases t with
      | zero =>
        simp only [w', ↓reduceIte, hw_eq 1, h32_val]
        have hη0_div : decEta γ₀ c_l c_u L_F 0 / decGamma γ₀ 1 = K * Real.sqrt 2 := by
          rw [hη_eq 0, hγ0_val, hγ1_val]; field_simp [hγ₀_pos.ne']
        have hprod : Real.sqrt (3 / 2) * Real.sqrt 2 = Real.sqrt 3 := by
          rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]; norm_num
        have hsq3 : Real.sqrt 3 ≤ 7 / 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        calc (K * c_u / 2) * Real.sqrt (3 / 2) *
              (L_F ^ 2 * decEta γ₀ c_l c_u L_F 0 ^ 2 * c_u ^ 2 / decGamma γ₀ 1)
            = (K * c_u / 2) * Real.sqrt (3 / 2) * (L_F ^ 2 * decEta γ₀ c_l c_u L_F 0 *
                (decEta γ₀ c_l c_u L_F 0 / decGamma γ₀ 1) * c_u ^ 2) := by ring
          _ = ((K ^ 2 * L_F ^ 2 * c_u ^ 3) / 2) * (Real.sqrt (3 / 2) * Real.sqrt 2) *
                decEta γ₀ c_l c_u L_F 0 := by rw [hη0_div]; ring
          _ = Real.sqrt 3 * (c_l / 8 * decEta γ₀ c_l c_u L_F 0) := by rw [hK2, hprod]; ring
          _ ≤ (7 / 4 : ℝ) * (c_l / 8 * decEta γ₀ c_l c_u L_F 0) :=
              mul_le_mul_of_nonneg_right hsq3 (by positivity)
          _ = (7 / 32 : ℝ) * (decEta γ₀ c_l c_u L_F 0 * c_l) := by ring
      | succ k =>
        simp only [w', Nat.succ_ne_zero, ↓reduceIte]
        set r : ℝ := (((k + 1 : ℕ) : ℝ) + 2) / (((k + 1 : ℕ) : ℝ) + 1)
        have hratio : decEta γ₀ c_l c_u L_F (k + 1) / decGamma γ₀ (k + 2) = K * Real.sqrt r := by
          rw [hη_eq (k + 1), mul_div_assoc, decGamma_ratio hγ₀_pos]
        have hr_le : r ≤ 3 / 2 := by
          dsimp only [r]; rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
          push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
        calc w (k + 1) * (L_F ^ 2 * decEta γ₀ c_l c_u L_F (k + 1) ^ 2 * c_u ^ 2 /
              decGamma γ₀ (k + 2))
            = (K * c_u / 2) * Real.sqrt r * (L_F ^ 2 * decEta γ₀ c_l c_u L_F (k + 1) *
                (decEta γ₀ c_l c_u L_F (k + 1) / decGamma γ₀ (k + 2)) * c_u ^ 2) := by
              rw [hw_eq (k + 1)]; ring
          _ = ((K ^ 2 * L_F ^ 2 * c_u ^ 3) / 2) * (Real.sqrt r * Real.sqrt r) *
                decEta γ₀ c_l c_u L_F (k + 1) := by rw [hratio]; ring
          _ = r * (c_l / 8 * decEta γ₀ c_l c_u L_F (k + 1)) := by
              rw [hK2, Real.mul_self_sqrt (by dsimp only [r]; positivity)]; ring
          _ ≤ (3 / 2 : ℝ) * (c_l / 8 * decEta γ₀ c_l c_u L_F (k + 1)) :=
              mul_le_mul_of_nonneg_right hr_le (by positivity)
          _ ≤ (7 / 32 : ℝ) * (decEta γ₀ c_l c_u L_F (k + 1) * c_l) := by
              have : 0 ≤ decEta γ₀ c_l c_u L_F (k + 1) * c_l := by positivity
              linarith
    rw [mul_add]; linarith
  have hsum_wb : ∑ t ∈ Finset.range (T + 1), w' t * b t ≤
      (K * c_u / 2) * σ ^ 2 * γ₀ ^ 2 * (1 + Real.log ((T : ℝ) + 1)) +
        (1 / 8 : ℝ) * ∑ t ∈ Finset.range (T + 1), decEta γ₀ c_l c_u L_F t * c_l * g t +
        ∑ t ∈ Finset.range (T + 1), (decEta γ₀ c_l c_u L_F t * c_l / 4) * v t := by
    have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range (T + 1)) ↦ show
        w' t * b t ≤ (K * c_u / 2) * σ ^ 2 * γ₀ ^ 2 * ((t : ℝ) + 1)⁻¹ +
          (1 / 8 : ℝ) * (decEta γ₀ c_l c_u L_F t * c_l * g t) +
          (decEta γ₀ c_l c_u L_F t * c_l / 4) * v t from by
      dsimp only [b]; rw [mul_add, mul_add]
      linarith [hw'_noise t, mul_le_mul_of_nonneg_right (hw'_g t) (hg_nn t),
        mul_le_mul_of_nonneg_right (hw'_v t) (hv_nn t)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hharm := ProbabilityTheory.sum_inv_succ_le_one_add_log (N := T + 1) (Nat.le_add_left 1 T)
    rw [Nat.cast_add, Nat.cast_one] at hharm
    linarith [mul_le_mul_of_nonneg_left hharm (by positivity : 0 ≤ (K * c_u / 2) * σ ^ 2 * γ₀ ^ 2)]
  have hdesc := integral_asa_descent_sum_le (β := fun k ↦ 1 - decGamma γ₀ k)
    (η := decEta γ₀ c_l c_u L_F) hF hx₀_L2 hv₀_L2 hs_bd hs_meas (fun k ↦ (horacle.2.2 k).1)
    hF_min hΔF (T := T) (fun t _ ↦ (hη_pos t).le)
    (fun t _ ↦ (decEta_eq_min_and_smooth_step hcl hlu hLF hγ₀_pos hγ₀_sqrt t).2)
  have hΔF_nn : 0 ≤ Δ_F := by
    linarith [integral_nonneg (μ := P) fun ω ↦ sub_nonneg.mpr (hF_min (x₀ ω))]
  have hlog_nn : 0 ≤ 1 + Real.log ((T : ℝ) + 1) := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ (T : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) T])]
  have hrew_g : ∑ t ∈ Finset.range (T + 1), (decEta γ₀ c_l c_u L_F t * c_l / 2) * g t =
      (1 / 2 : ℝ) * ∑ t ∈ Finset.range (T + 1), decEta γ₀ c_l c_u L_F t * c_l * g t := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
  change ∑ t ∈ Finset.range (T + 1), (decEta γ₀ c_l c_u L_F t * c_l / 2) * g t ≤
      Δ_F - ∑ t ∈ Finset.range (T + 1), (decEta γ₀ c_l c_u L_F t * c_l / 4) * v t +
        ∑ t ∈ Finset.range (T + 1), (decEta γ₀ c_l c_u L_F t * c_u / 2) * a t at hdesc
  rw [hrew_g] at hdesc
  have ha0_bd := mul_le_mul_of_nonneg_right ha0_coeff (ha_nn 0)
  have hnoise_nn : 0 ≤ (K * c_u) * σ ^ 2 * γ₀ ^ 2 * (1 + Real.log ((T : ℝ) + 1)) := by positivity
  change ∑ t ∈ Finset.range (T + 1), decEta γ₀ c_l c_u L_F t * c_l * g t ≤
      4 * Δ_F + (Real.sqrt c_l / (L_F * Real.sqrt c_u)) * a 0 +
        (2 * Real.sqrt c_l / (L_F * Real.sqrt c_u)) * σ ^ 2 * γ₀ ^ 2 *
          (1 + Real.log ((T : ℝ) + 1))
  rw [← h2Kcu, show 2 * Real.sqrt c_l / (L_F * Real.sqrt c_u) = 2 * (2 * K * c_u) by
    rw [h2Kcu]; ring]
  linarith

/-- **Decreasing-schedule ASA gradient convergence (`O((1 + log(T + 1)) / √(T + 1))` rate):**
dividing the weighted gradient sum bound by `decEta ... T * c_l * (T + 1)` yields an explicit
`O((1 + log(T + 1)) / √(T + 1))` upper bound on the average expected squared gradient norm. -/
theorem asa_decreasing_avg_grad_sq_le (T : ℕ) :
    let EΔ₀ : ℝ := ∫ ω, asaGradErr gradF x₀ v₀ (fun k ↦ 1 - decGamma γ₀ k)
      (decEta γ₀ c_l c_u L_F) s O 0 ω ∂P
    let C_grad : ℝ :=
      8 * L_F * Δ_F * Real.sqrt (c_u ^ 3) / (γ₀ * Real.sqrt (c_l ^ 3)) +
        2 * EΔ₀ * c_u / (γ₀ * c_l) + 4 * σ ^ 2 * γ₀ * c_u / c_l
    (1 / ((T : ℝ) + 1)) * ∑ t ∈ Finset.range (T + 1),
        ∫ ω, ‖gradF (asaX x₀ v₀ (fun k ↦ 1 - decGamma γ₀ k)
          (decEta γ₀ c_l c_u L_F) s O t ω)‖ ^ 2 ∂P ≤
      C_grad * (1 + Real.log ((T : ℝ) + 1)) / Real.sqrt ((T : ℝ) + 1) := by
  intro EΔ₀ C_grad
  have hcl : 0 < c_l := hs_bd.1
  have hcu : 0 < c_u := hcl.trans_le hs_bd.2.1
  have hw := asa_decreasing_weighted_grad_sq_le hF hLF hσ hx₀_meas hv₀_meas hs_meas hO_meas
    hx₀_L2 hv₀_L2 hs_bd horacle hF_min hΔF hγ₀_pos hγ₀_c hγ₀_sqrt T
  set ηT : ℝ := decEta γ₀ c_l c_u L_F T
  set Sg : ℝ := ∑ t ∈ Finset.range (T + 1),
    ∫ ω, ‖gradF (asaX x₀ v₀ (fun k ↦ 1 - decGamma γ₀ k) (decEta γ₀ c_l c_u L_F) s O t ω)‖ ^ 2 ∂P
  have hηT_pos : 0 < ηT := by dsimp only [ηT]; rw [decEta_apply, decGamma_apply]; positivity
  have hlow : (ηT * c_l) * Sg ≤ ∑ t ∈ Finset.range (T + 1), decEta γ₀ c_l c_u L_F t * c_l *
      ∫ ω, ‖gradF (asaX x₀ v₀ (fun k ↦ 1 - decGamma γ₀ k)
        (decEta γ₀ c_l c_u L_F) s O t ω)‖ ^ 2 ∂P := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (decEta_antitone hγ₀_pos hcu hLF
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))) hcl.le) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hT1_pos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  have hden_pos : 0 < ηT * c_l * ((T : ℝ) + 1) := by positivity
  have hdiv := div_le_div_of_nonneg_right (hlow.trans hw) hden_pos.le
  rw [show ((ηT * c_l) * Sg) / (ηT * c_l * ((T : ℝ) + 1)) = (1 / ((T : ℝ) + 1)) * Sg by
    field_simp [hηT_pos.ne', hcl.ne', hT1_pos.ne']] at hdiv
  have hlog_ge : (1 : ℝ) ≤ 1 + Real.log ((T : ℝ) + 1) := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ (T : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) T])]
  have hΔF_nn : 0 ≤ Δ_F := by
    linarith [integral_nonneg (μ := P) fun ω ↦ sub_nonneg.mpr (hF_min (x₀ ω))]
  have hEΔ₀_nn : 0 ≤ EΔ₀ := integral_nonneg fun _ ↦ sq_nonneg _
  have hden_eq : ηT * c_l * ((T : ℝ) + 1) =
      γ₀ * Real.sqrt (c_l ^ 3) * Real.sqrt ((T : ℝ) + 1) / (2 * L_F * Real.sqrt (c_u ^ 3)) := by
    dsimp only [ηT]; rw [decEta_apply, decGamma_apply, sqrt_cube_eq hcl.le]
    have hsqT := Real.mul_self_sqrt hT1_pos.le
    field_simp [hLF.ne', (Real.sqrt_pos.mpr (pow_pos hcu 3)).ne', (Real.sqrt_pos.mpr hT1_pos).ne']
    nlinarith [hsqT]
  have hnum_le : 4 * Δ_F + (Real.sqrt c_l / (L_F * Real.sqrt c_u)) * EΔ₀ +
        (2 * Real.sqrt c_l / (L_F * Real.sqrt c_u)) * σ ^ 2 * γ₀ ^ 2 *
          (1 + Real.log ((T : ℝ) + 1)) ≤
      (4 * Δ_F + (Real.sqrt c_l / (L_F * Real.sqrt c_u)) * EΔ₀ +
        (2 * Real.sqrt c_l / (L_F * Real.sqrt c_u)) * σ ^ 2 * γ₀ ^ 2) *
        (1 + Real.log ((T : ℝ) + 1)) := by
    linarith [le_mul_of_one_le_right (by positivity : 0 ≤ 4 * Δ_F) hlog_ge,
      le_mul_of_one_le_right (by positivity : 0 ≤ (Real.sqrt c_l / (L_F * Real.sqrt c_u)) * EΔ₀)
        hlog_ge]
  refine hdiv.trans ((div_le_div_of_nonneg_right hnum_le hden_pos.le).trans_eq ?_)
  rw [hden_eq]; dsimp only [C_grad]; rw [sqrt_cube_eq hcl.le, sqrt_cube_eq hcu.le]
  field_simp [hLF.ne', hcl.ne', hcu.ne', hγ₀_pos.ne', (Real.sqrt_pos.mpr hcl).ne',
    (Real.sqrt_pos.mpr hcu).ne', (Real.sqrt_pos.mpr hT1_pos).ne']
  ring

/-- **Decreasing-schedule ASA SEMA-variance convergence (`O((1 + log(T + 1)) / √(T + 1))` rate):**
under the `O(1 / √(t + 1))` decreasing schedule, the average expected squared SEMA error `Δ t` over
`0, …, T` satisfies an explicit `O((1 + log(T + 1)) / √(T + 1))` upper bound. -/
theorem asa_decreasing_avg_var_le (T : ℕ) :
    let EΔ₀ : ℝ := ∫ ω, asaGradErr gradF x₀ v₀ (fun k ↦ 1 - decGamma γ₀ k)
      (decEta γ₀ c_l c_u L_F) s O 0 ω ∂P
    let C_grad : ℝ :=
      8 * L_F * Δ_F * Real.sqrt (c_u ^ 3) / (γ₀ * Real.sqrt (c_l ^ 3)) +
        2 * EΔ₀ * c_u / (γ₀ * c_l) + 4 * σ ^ 2 * γ₀ * c_u / c_l
    let C_var : ℝ := Real.sqrt 2 * (10 * EΔ₀ / γ₀ + 8 * σ ^ 2 * γ₀ + 11 * C_grad)
    (1 / ((T : ℝ) + 1)) * ∑ t ∈ Finset.range (T + 1),
        ∫ ω, asaGradErr gradF x₀ v₀ (fun k ↦ 1 - decGamma γ₀ k)
          (decEta γ₀ c_l c_u L_F) s O t ω ∂P ≤
      C_var * (1 + Real.log ((T : ℝ) + 1)) / Real.sqrt ((T : ℝ) + 1) := by
  intro EΔ₀ C_grad C_var
  have hcl : 0 < c_l := hs_bd.1
  have hlu : c_l ≤ c_u := hs_bd.2.1
  have hcu : 0 < c_u := hcl.trans_le hlu
  have hc : 0 < c := horacle.2.1
  have hγ₀_le_one : γ₀ ≤ 1 := hγ₀_sqrt.trans (by
    rw [Real.sqrt_le_one]; exact (div_le_one hcu).mpr hlu)
  let a : ℕ → ℝ := fun t ↦ ∫ ω, asaGradErr gradF x₀ v₀ (fun k ↦ 1 - decGamma γ₀ k)
    (decEta γ₀ c_l c_u L_F) s O t ω ∂P
  let g : ℕ → ℝ := fun t ↦ ∫ ω, ‖gradF (asaX x₀ v₀ (fun k ↦ 1 - decGamma γ₀ k)
    (decEta γ₀ c_l c_u L_F) s O t ω)‖ ^ 2 ∂P
  let D : ℕ → ℝ := fun t ↦ L_F ^ 2 * decEta γ₀ c_l c_u L_F t ^ 2 * c_u ^ 2 / decGamma γ₀ (t + 1) +
    2 * decGamma γ₀ (t + 1) ^ 2 * σ ^ 2 * c * L_F ^ 2 * decEta γ₀ c_l c_u L_F t ^ 2 * c_u ^ 2
  have ha_nn : ∀ t, 0 ≤ a t := fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hg_nn : ∀ t, 0 ≤ g t := fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hD_nn : ∀ t, 0 ≤ D t := fun t ↦ by
    dsimp only [D]; have := decGamma_pos hγ₀_pos (t + 1); positivity
  have hγc : ∀ t, decGamma γ₀ t * σ ^ 2 * c ≤ 1 / 8 := fun t ↦ le_of_mul_le_mul_right (by
    linarith [(le_div_iff₀ (by positivity : 0 < 8 * σ ^ 2 * c * c_u)).mp
      ((decGamma_le_init hγ₀_pos t).trans hγ₀_c)]) hcu
  have hD_bound : ∀ t, 2 * D t ≤
      ((1 / 2 : ℝ) * (((t : ℝ) + 2) / ((t : ℝ) + 1)) + 1 / 8) * decGamma γ₀ (t + 1) := fun t ↦ by
    have hLη_eq : L_F ^ 2 * decEta γ₀ c_l c_u L_F t ^ 2 * c_u ^ 2 =
        (c_l / (4 * c_u)) * decGamma γ₀ t ^ 2 := by
      rw [decEta_apply, div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hcl.le,
        Real.sq_sqrt (by positivity : 0 ≤ c_u ^ 3)]
      field_simp [hLF.ne', hcu.ne']; ring
    have hratio : decGamma γ₀ t ^ 2 / decGamma γ₀ (t + 1) =
        (((t : ℝ) + 2) / ((t : ℝ) + 1)) * decGamma γ₀ (t + 1) := by
      rw [show decGamma γ₀ t ^ 2 / decGamma γ₀ (t + 1) =
        (decGamma γ₀ t / decGamma γ₀ (t + 1)) ^ 2 * decGamma γ₀ (t + 1) by
          field_simp [(decGamma_pos hγ₀_pos (t + 1)).ne'],
        decGamma_ratio hγ₀_pos, Real.sq_sqrt (by positivity)]
    have h1 : 2 * (L_F ^ 2 * decEta γ₀ c_l c_u L_F t ^ 2 * c_u ^ 2 / decGamma γ₀ (t + 1)) ≤
        (1 / 2 : ℝ) * (((t : ℝ) + 2) / ((t : ℝ) + 1)) * decGamma γ₀ (t + 1) := by
      rw [hLη_eq, mul_div_assoc, hratio]
      have hcl_cu : c_l / (4 * c_u) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]; linarith
      have hpos : 0 ≤ (((t : ℝ) + 2) / ((t : ℝ) + 1)) * decGamma γ₀ (t + 1) := by
        have := decGamma_pos hγ₀_pos (t + 1); positivity
      linarith [mul_le_mul_of_nonneg_right hcl_cu hpos]
    have h2 : 2 * (2 * decGamma γ₀ (t + 1) ^ 2 * σ ^ 2 * c * L_F ^ 2 *
          decEta γ₀ c_l c_u L_F t ^ 2 * c_u ^ 2) ≤ (1 / 8 : ℝ) * decGamma γ₀ (t + 1) := by
      rw [show 2 * (2 * decGamma γ₀ (t + 1) ^ 2 * σ ^ 2 * c * L_F ^ 2 *
            decEta γ₀ c_l c_u L_F t ^ 2 * c_u ^ 2) =
          (4 * ((decGamma γ₀ (t + 1) * σ ^ 2 * c) *
            (L_F ^ 2 * decEta γ₀ c_l c_u L_F t ^ 2 * c_u ^ 2))) * decGamma γ₀ (t + 1) by ring]
      have hprod := mul_le_mul (hγc (t + 1))
        (decEta_sq_le_quarter hcl hlu hLF hγ₀_pos hγ₀_sqrt t) (by positivity) (by norm_num)
      exact mul_le_mul_of_nonneg_right (by linarith) (decGamma_pos hγ₀_pos (t + 1)).le
    dsimp only [D]; linarith
  have hD_all : ∀ t, 2 * D t ≤ (9 / 8 : ℝ) * decGamma γ₀ (t + 1) := fun t ↦ by
    have hfrac : ((t : ℝ) + 2) / ((t : ℝ) + 1) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) t]
    linarith [hD_bound t, mul_le_mul_of_nonneg_right hfrac (decGamma_pos hγ₀_pos (t + 1)).le]
  have hstep_full : ∀ t, a (t + 1) ≤ (1 - decGamma γ₀ (t + 1)) * a t +
      decGamma γ₀ (t + 1) ^ 2 * σ ^ 2 + (2 * decGamma γ₀ (t + 1) ^ 2 * σ ^ 2 * c + 2 * D t) * g t +
      2 * D t * a t := fun t ↦ by
    have hsema := integral_asa_sema_step_le_sharp (γ := decGamma γ₀) (η := decEta γ₀ c_l c_u L_F)
      hF hx₀_meas hv₀_meas hs_meas hO_meas hx₀_L2 hv₀_L2 hs_bd horacle (t := t)
      (decGamma_pos hγ₀_pos (t + 1)) ((decGamma_le_init hγ₀_pos (t + 1)).trans hγ₀_le_one)
    have hvle := integral_asa_vel_sq_le (β := fun k ↦ 1 - decGamma γ₀ k)
      (η := decEta γ₀ c_l c_u L_F) hF hx₀_L2 hv₀_L2 hs_bd hs_meas (fun k ↦ (horacle.2.2 k).1) t
    have hDmul := mul_le_mul_of_nonneg_left hvle (hD_nn t)
    dsimp only [a, g, D] at hsema hvle hDmul ⊢; linarith
  have hg_coef : ∀ t, 2 * decGamma γ₀ (t + 1) ^ 2 * σ ^ 2 * c + 2 * D t ≤
      (11 / 8 : ℝ) * decGamma γ₀ t := fun t ↦ by
    have h1 := decGamma_antitone hγ₀_pos (Nat.le_succ t)
    linarith [mul_le_mul_of_nonneg_left (hγc (t + 1)) (decGamma_pos hγ₀_pos (t + 1)).le,
      (hD_all t).trans (mul_le_mul_of_nonneg_left h1 (by norm_num))]
  have htail_sum := weighted_shifted_sum_le_of_geom_decay (T := T) (a := a)
    (γ := fun k ↦ (1 / 8 : ℝ) * decGamma γ₀ k)
    (b := fun t ↦ decGamma γ₀ (t + 1) ^ 2 * σ ^ 2 + (11 / 8 : ℝ) * decGamma γ₀ t * g t)
    (w := fun _ ↦ 1) (fun t _ ↦ ha_nn t) (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl) fun k _ ↦ by
      have hfrac : (((k + 1 : ℕ) : ℝ) + 2) / (((k + 1 : ℕ) : ℝ) + 1) ≤ 3 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hDt : 2 * D (k + 1) ≤ (7 / 8 : ℝ) * decGamma γ₀ (k + 2) := by
        linarith [hD_bound (k + 1),
          mul_le_mul_of_nonneg_right hfrac (decGamma_pos hγ₀_pos (k + 2)).le]
      linarith [hstep_full (k + 1), mul_le_mul_of_nonneg_right hDt (ha_nn (k + 1)),
        mul_le_mul_of_nonneg_right (hg_coef (k + 1)) (hg_nn (k + 1))]
  simp only [one_mul] at htail_sum
  have ha1_le : a 1 ≤ (9 / 8 : ℝ) * a 0 + decGamma γ₀ 1 ^ 2 * σ ^ 2 +
      (11 / 8 : ℝ) * decGamma γ₀ 0 * g 0 := by
    have hγ1_le1 : decGamma γ₀ 1 ≤ 1 := (decGamma_le_init hγ₀_pos 1).trans hγ₀_le_one
    linarith [hstep_full 0, mul_le_mul_of_nonneg_right (hD_all 0) (ha_nn 0),
      mul_le_mul_of_nonneg_right (hg_coef 0) (hg_nn 0),
      mul_le_mul_of_nonneg_right (show (1 / 8 : ℝ) * decGamma γ₀ 1 ≤ 1 / 8 by linarith) (ha_nn 0)]
  have hsum_all : (1 / 8 : ℝ) * decGamma γ₀ (T + 1) * ∑ t ∈ Finset.range (T + 1), a t ≤
      (5 / 4 : ℝ) * a 0 + ∑ t ∈ Finset.range (T + 1), decGamma γ₀ (t + 1) ^ 2 * σ ^ 2 +
        (11 / 8 : ℝ) * ∑ t ∈ Finset.range (T + 1), decGamma γ₀ t * g t := by
    have hlow : (1 / 8 : ℝ) * decGamma γ₀ (T + 1) * ∑ t ∈ Finset.range (T + 1), a t ≤
        (1 / 8 : ℝ) * a 0 +
          ∑ k ∈ Finset.range T, (1 / 8 : ℝ) * decGamma γ₀ (k + 2) * a (k + 1) := by
      rw [Finset.sum_range_succ', mul_add, Finset.mul_sum]
      have h0 : (1 / 8 : ℝ) * decGamma γ₀ (T + 1) * a 0 ≤ (1 / 8 : ℝ) * a 0 :=
        mul_le_mul_of_nonneg_right (by
          linarith [(decGamma_le_init hγ₀_pos (T + 1)).trans hγ₀_le_one]) (ha_nn 0)
      have hrest : ∑ k ∈ Finset.range T, (1 / 8 : ℝ) * decGamma γ₀ (T + 1) * a (k + 1) ≤
          ∑ k ∈ Finset.range T, (1 / 8 : ℝ) * decGamma γ₀ (k + 2) * a (k + 1) :=
        Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (decGamma_antitone hγ₀_pos (by have := Finset.mem_range.mp hk; omega)) (by norm_num))
          (ha_nn (k + 1))
      linarith
    have hsplit : ∑ t ∈ Finset.range (T + 1), decGamma γ₀ (t + 1) ^ 2 * σ ^ 2 +
          (11 / 8 : ℝ) * ∑ t ∈ Finset.range (T + 1), decGamma γ₀ t * g t =
        (decGamma γ₀ 1 ^ 2 * σ ^ 2 + (11 / 8 : ℝ) * decGamma γ₀ 0 * g 0) +
          ∑ k ∈ Finset.range T,
            (decGamma γ₀ (k + 2) ^ 2 * σ ^ 2 + (11 / 8 : ℝ) * decGamma γ₀ (k + 1) * g (k + 1)) := by
      rw [Finset.sum_add_distrib, Finset.sum_range_succ', Finset.sum_range_succ', mul_add,
        Finset.mul_sum]
      rw [show ∑ k ∈ Finset.range T, (11 / 8 : ℝ) * decGamma γ₀ (k + 1) * g (k + 1) =
          ∑ k ∈ Finset.range T, (11 / 8 : ℝ) * (decGamma γ₀ (k + 1) * g (k + 1)) from
        Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
    linarith
  have hnoise_sum : ∑ t ∈ Finset.range (T + 1), decGamma γ₀ (t + 1) ^ 2 * σ ^ 2 ≤
      σ ^ 2 * γ₀ ^ 2 * (1 + Real.log ((T : ℝ) + 1)) := by
    have hsum : ∑ t ∈ Finset.range (T + 1), decGamma γ₀ (t + 1) ^ 2 * σ ^ 2 ≤
        σ ^ 2 * γ₀ ^ 2 * ∑ t ∈ Finset.range (T + 1), ((t : ℝ) + 1)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      rw [decGamma_apply, div_pow, Real.sq_sqrt (by positivity),
        show γ₀ ^ 2 / (((t + 1 : ℕ) : ℝ) + 1) * σ ^ 2 =
          (σ ^ 2 * γ₀ ^ 2) * (((t + 1 : ℕ) : ℝ) + 1)⁻¹ by ring]
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ (by positivity) (by push_cast; linarith)) (by positivity)
    have hharm := ProbabilityTheory.sum_inv_succ_le_one_add_log (N := T + 1) (Nat.le_add_left 1 T)
    rw [Nat.cast_add, Nat.cast_one] at hharm
    exact hsum.trans (mul_le_mul_of_nonneg_left hharm (by positivity))
  have hlog_ge : (1 : ℝ) ≤ 1 + Real.log ((T : ℝ) + 1) := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ (T : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) T])]
  have hΔF_nn : 0 ≤ Δ_F := by
    linarith [integral_nonneg (μ := P) fun ω ↦ sub_nonneg.mpr (hF_min (x₀ ω))]
  have hEΔ₀_nn : 0 ≤ EΔ₀ := ha_nn 0
  have hgrad_sum : ∑ t ∈ Finset.range (T + 1), decGamma γ₀ t * g t ≤
      C_grad * γ₀ * (1 + Real.log ((T : ℝ) + 1)) := by
    have hscale : ∑ t ∈ Finset.range (T + 1), decGamma γ₀ t * g t =
        (2 * L_F * Real.sqrt (c_u ^ 3) / Real.sqrt (c_l ^ 3)) *
          ∑ t ∈ Finset.range (T + 1), decEta γ₀ c_l c_u L_F t * c_l * g t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [decEta_apply, sqrt_cube_eq hcl.le]
      field_simp [hLF.ne', hcl.ne', (Real.sqrt_pos.mpr hcl).ne',
        (Real.sqrt_pos.mpr (pow_pos hcu 3)).ne']
    rw [hscale]
    have hw_grad := asa_decreasing_weighted_grad_sq_le hF hLF hσ hx₀_meas hv₀_meas hs_meas hO_meas
      hx₀_L2 hv₀_L2 hs_bd horacle hF_min hΔF hγ₀_pos hγ₀_c hγ₀_sqrt T
    have hnum_le : 4 * Δ_F + (Real.sqrt c_l / (L_F * Real.sqrt c_u)) * EΔ₀ +
          (2 * Real.sqrt c_l / (L_F * Real.sqrt c_u)) * σ ^ 2 * γ₀ ^ 2 *
            (1 + Real.log ((T : ℝ) + 1)) ≤
        (4 * Δ_F + (Real.sqrt c_l / (L_F * Real.sqrt c_u)) * EΔ₀ +
          (2 * Real.sqrt c_l / (L_F * Real.sqrt c_u)) * σ ^ 2 * γ₀ ^ 2) *
          (1 + Real.log ((T : ℝ) + 1)) := by
      linarith [le_mul_of_one_le_right (by positivity : 0 ≤ 4 * Δ_F) hlog_ge,
        le_mul_of_one_le_right (by positivity : 0 ≤ (Real.sqrt c_l / (L_F * Real.sqrt c_u)) * EΔ₀)
          hlog_ge]
    refine (mul_le_mul_of_nonneg_left (hw_grad.trans hnum_le) (by positivity)).trans_eq ?_
    dsimp only [C_grad]; rw [sqrt_cube_eq hcl.le, sqrt_cube_eq hcu.le]
    field_simp [hLF.ne', hcl.ne', hcu.ne', hγ₀_pos.ne', (Real.sqrt_pos.mpr hcl).ne',
      (Real.sqrt_pos.mpr hcu).ne']; ring
  have hcomb : (1 / 8 : ℝ) * decGamma γ₀ (T + 1) * ∑ t ∈ Finset.range (T + 1), a t ≤
      ((5 / 4 : ℝ) * EΔ₀ + σ ^ 2 * γ₀ ^ 2 + (11 / 8 : ℝ) * C_grad * γ₀) *
        (1 + Real.log ((T : ℝ) + 1)) := by
    have ha0_eq : a 0 = EΔ₀ := rfl
    linarith [le_mul_of_one_le_right (by positivity : 0 ≤ (5 / 4 : ℝ) * EΔ₀) hlog_ge]
  have hT1_pos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  have hγT1_pos : 0 < decGamma γ₀ (T + 1) := decGamma_pos hγ₀_pos (T + 1)
  have hdiv := div_le_div_of_nonneg_right hcomb
    (by positivity : 0 ≤ (1 / 8 : ℝ) * decGamma γ₀ (T + 1) * ((T : ℝ) + 1))
  rw [show ((1 / 8 : ℝ) * decGamma γ₀ (T + 1) * ∑ t ∈ Finset.range (T + 1), a t) /
      ((1 / 8 : ℝ) * decGamma γ₀ (T + 1) * ((T : ℝ) + 1)) =
      (1 / ((T : ℝ) + 1)) * ∑ t ∈ Finset.range (T + 1), a t by
    field_simp [hγT1_pos.ne', hT1_pos.ne']] at hdiv
  have hrhs_eq : (((5 / 4 : ℝ) * EΔ₀ + σ ^ 2 * γ₀ ^ 2 + (11 / 8 : ℝ) * C_grad * γ₀) *
        (1 + Real.log ((T : ℝ) + 1))) / ((1 / 8 : ℝ) * decGamma γ₀ (T + 1) * ((T : ℝ) + 1)) =
      ((10 * EΔ₀ / γ₀ + 8 * σ ^ 2 * γ₀ + 11 * C_grad) * (1 + Real.log ((T : ℝ) + 1))) *
        (Real.sqrt (((T + 1 : ℕ) : ℝ) + 1) / ((T : ℝ) + 1)) := by
    rw [decGamma_apply]
    field_simp [hγ₀_pos.ne', hT1_pos.ne', (Real.sqrt_pos.mpr (by positivity :
      (0 : ℝ) < ((T + 1 : ℕ) : ℝ) + 1)).ne']; ring
  rw [hrhs_eq] at hdiv
  have hCg_nn : 0 ≤ C_grad := by dsimp only [C_grad]; positivity
  refine hdiv.trans ((mul_le_mul_of_nonneg_left (sqrt_add_two_div_le T)
    (by positivity)).trans_eq ?_)
  dsimp only [C_var]; ring

/-- **Explicit `Õ(1 / ε ^ 4)` complexity horizon for decreasing-schedule ASA:** for any `ε > 0`,
setting `K = max 1 (C_var / ε ^ 2)` and choosing `T + 1 ≥ (6 * K * (1 + log (6 * K))) ^ 2`
simultaneously guarantees `(1 / (T + 1)) * ∑ E‖gradF (x t)‖ ^ 2 ≤ ε ^ 2`,
`(1 / (T + 1)) * ∑ E[Δ t] ≤ ε ^ 2`, and `IsEpsStationary` for the uniform random iterate. -/
theorem asa_decreasing_convergence_of_horizon (hε : 0 < ε) {T : ℕ}
    (hT :
      let EΔ₀ : ℝ := ∫ ω, asaGradErr gradF x₀ v₀ (fun k ↦ 1 - decGamma γ₀ k)
        (decEta γ₀ c_l c_u L_F) s O 0 ω ∂P
      let C_grad : ℝ :=
        8 * L_F * Δ_F * Real.sqrt (c_u ^ 3) / (γ₀ * Real.sqrt (c_l ^ 3)) +
          2 * EΔ₀ * c_u / (γ₀ * c_l) + 4 * σ ^ 2 * γ₀ * c_u / c_l
      let C_var : ℝ := Real.sqrt 2 * (10 * EΔ₀ / γ₀ + 8 * σ ^ 2 * γ₀ + 11 * C_grad)
      let K : ℝ := max 1 (C_var / ε ^ 2)
      (6 * K * (1 + Real.log (6 * K))) ^ 2 ≤ (T : ℝ) + 1) :
    ((1 / ((T : ℝ) + 1)) * ∑ t ∈ Finset.range (T + 1),
        ∫ ω, ‖gradF (asaX x₀ v₀ (fun k ↦ 1 - decGamma γ₀ k)
          (decEta γ₀ c_l c_u L_F) s O t ω)‖ ^ 2 ∂P ≤ ε ^ 2) ∧
      ((1 / ((T : ℝ) + 1)) * ∑ t ∈ Finset.range (T + 1),
        ∫ ω, asaGradErr gradF x₀ v₀ (fun k ↦ 1 - decGamma γ₀ k)
          (decEta γ₀ c_l c_u L_F) s O t ω ∂P ≤ ε ^ 2) ∧
      IsEpsStationary
        (P.prod (ProbabilityTheory.uniformFinMeasure (T + 1) (Nat.le_add_left 1 T))) gradF
        (fun p : Ω × Fin (T + 1) ↦
          asaX x₀ v₀ (fun k ↦ 1 - decGamma γ₀ k) (decEta γ₀ c_l c_u L_F) s O p.2 p.1) ε := by
  set EΔ₀ : ℝ := ∫ ω, asaGradErr gradF x₀ v₀ (fun k ↦ 1 - decGamma γ₀ k)
    (decEta γ₀ c_l c_u L_F) s O 0 ω ∂P
  set C_grad : ℝ := 8 * L_F * Δ_F * Real.sqrt (c_u ^ 3) / (γ₀ * Real.sqrt (c_l ^ 3)) +
    2 * EΔ₀ * c_u / (γ₀ * c_l) + 4 * σ ^ 2 * γ₀ * c_u / c_l
  set C_var : ℝ := Real.sqrt 2 * (10 * EΔ₀ / γ₀ + 8 * σ ^ 2 * γ₀ + 11 * C_grad)
  set K : ℝ := max 1 (C_var / ε ^ 2)
  have hcl : 0 < c_l := hs_bd.1
  have hcu : 0 < c_u := hcl.trans_le hs_bd.2.1
  have hΔF_nn : 0 ≤ Δ_F := by
    linarith [integral_nonneg (μ := P) fun ω ↦ sub_nonneg.mpr (hF_min (x₀ ω))]
  have hEΔ₀_nn : 0 ≤ EΔ₀ := integral_nonneg fun _ ↦ sq_nonneg _
  have hCg_nn : 0 ≤ C_grad := by dsimp only [C_grad]; positivity
  have hCv_nn : 0 ≤ C_var := by dsimp only [C_var]; positivity
  have hCg_le_Cv : C_grad ≤ C_var := by
    have hsq2 : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt zero_le_one (by norm_num)]; norm_num
    have hnn : 0 ≤ 10 * EΔ₀ / γ₀ + 8 * σ ^ 2 * γ₀ := by positivity
    calc C_grad ≤ 1 * (10 * EΔ₀ / γ₀ + 8 * σ ^ 2 * γ₀ + 11 * C_grad) := by linarith
      _ ≤ C_var := mul_le_mul_of_nonneg_right hsq2 (by linarith)
  have hCv_rate : C_var * ((1 + Real.log ((T : ℝ) + 1)) / Real.sqrt ((T : ℝ) + 1)) ≤ ε ^ 2 := calc
    C_var * ((1 + Real.log ((T : ℝ) + 1)) / Real.sqrt ((T : ℝ) + 1))
        ≤ C_var * (1 / K) :=
          mul_le_mul_of_nonneg_left (one_add_log_div_sqrt_le (le_max_left 1 _) hT) hCv_nn
    _ ≤ ε ^ 2 := by
        rw [mul_one_div, div_le_iff₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
        linarith [(div_le_iff₀ (sq_pos_of_pos hε)).mp (le_max_right (1 : ℝ) (C_var / ε ^ 2))]
  have hlog_nn : 0 ≤ (1 + Real.log ((T : ℝ) + 1)) / Real.sqrt ((T : ℝ) + 1) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ (T : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) T])
    positivity
  have hgrad_eps : (1 / ((T : ℝ) + 1)) * ∑ t ∈ Finset.range (T + 1),
      ∫ ω, ‖gradF (asaX x₀ v₀ (fun k ↦ 1 - decGamma γ₀ k) (decEta γ₀ c_l c_u L_F) s O t ω)‖ ^ 2
        ∂P ≤ ε ^ 2 := by
    refine (asa_decreasing_avg_grad_sq_le hF hLF hσ hx₀_meas hv₀_meas hs_meas hO_meas hx₀_L2 hv₀_L2
      hs_bd horacle hF_min hΔF hγ₀_pos hγ₀_c hγ₀_sqrt T).trans ?_
    rw [mul_div_assoc]; exact (mul_le_mul_of_nonneg_right hCg_le_Cv hlog_nn).trans hCv_rate
  have hvar_eps : (1 / ((T : ℝ) + 1)) * ∑ t ∈ Finset.range (T + 1),
      ∫ ω, asaGradErr gradF x₀ v₀ (fun k ↦ 1 - decGamma γ₀ k) (decEta γ₀ c_l c_u L_F) s O t ω
        ∂P ≤ ε ^ 2 := by
    refine (asa_decreasing_avg_var_le hF hLF hσ hx₀_meas hv₀_meas hs_meas hO_meas hx₀_L2 hv₀_L2
      hs_bd horacle hF_min hΔF hγ₀_pos hγ₀_c hγ₀_sqrt T).trans ?_
    rw [mul_div_assoc]; exact hCv_rate
  refine ⟨hgrad_eps, hvar_eps, ?_⟩
  rw [one_div] at hgrad_eps
  refine isEpsStationary_uniform_of_avg_sq_le hε.le (fun t _ ↦ ?_) hgrad_eps
  exact memLp_grad_of_hasLipschitzGrad hF
    (memLp_asaSeq hx₀_L2 hv₀_L2 hs_bd hs_meas (fun k ↦ (horacle.2.2 k).1) t).1

end DecreasingMain

end DecreasingSchedule

/-! ### Erratum counterexample and concrete intended-domain witnesses -/

section CounterexampleAndWitness

private lemma memLp_of_fintype {α E : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ : Measure α} [IsFiniteMeasure μ]
    (f : α → E) : MemLp f 2 μ := by
  have := Fintype.ofFinite α
  exact MemLp.of_bound (measurable_of_finite f).aestronglyMeasurable (∑ a : α, ‖f a‖)
    (Eventually.of_forall fun a ↦
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ a))

private def radSign (b : Bool) : ℝ := if b then 1 else -1

private def uniformBoolPMF : PMF Bool :=
  PMF.ofFintype (fun _ : Bool ↦ (2 : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

private def uniformPairPMF : PMF (Bool × Bool) :=
  PMF.ofFintype (fun _ : Bool × Bool ↦ (4 : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
    norm_num [ENNReal.mul_inv_cancel])

private lemma integral_uniformPair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool × Bool → E) :
    ∫ p, f p ∂uniformPairPMF.toMeasure =
      (1 / 4 : ℝ) • (f (true, true) + f (true, false) + f (false, true) + f (false, false)) := by
  rw [PMF.integral_eq_sum]
  simp only [uniformPairPMF, PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [one_div]
  module

private lemma integral_uniformBool {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ b, f b ∂uniformBoolPMF.toMeasure =
      (1 / 2 : ℝ) • f true + (1 / 2 : ℝ) • f false := by
  rw [PMF.integral_eq_sum]
  simp only [uniformBoolPMF, PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    Fintype.sum_bool]
  norm_num [one_div]

private def pairFiltration : Filtration ℕ (inferInstance : MeasurableSpace (Bool × Bool)) where
  seq t := match t with
    | 0 => ⊥
    | 1 => MeasurableSpace.comap Prod.fst inferInstance
    | _ + 2 => inferInstance
  mono' := fun i j hij ↦ by
    match i, j with
    | 0, _ => exact bot_le
    | 1, 0 => omega
    | 1, 1 => exact le_rfl
    | 1, _ + 2 => exact measurable_fst.comap_le
    | _ + 2, 0 | _ + 2, 1 => omega
    | _ + 2, _ + 2 => exact le_rfl
  le' := fun t ↦ by
    cases t with
    | zero => exact bot_le
    | succ k =>
      cases k with
      | zero => exact measurable_fst.comap_le
      | succ _ => exact le_rfl

private lemma condExp_snd_rad_pair (v : EuclideanSpace ℝ (Fin 1)) :
    let P := uniformPairPMF.toMeasure
    P[fun p : Bool × Bool ↦ radSign p.2 • v | pairFiltration 1] =ᵐ[P] 0 := by
  intro P
  have : IsProbabilityMeasure P := PMF.toMeasure.isProbabilityMeasure uniformPairPMF
  refine (ae_eq_condExp_of_forall_setIntegral_eq (hm := pairFiltration.le 1)
    ((memLp_of_fintype _).integrable one_le_two) (fun _ _ _ ↦ integrableOn_zero) ?_
    stronglyMeasurable_const.aestronglyMeasurable).symm
  intro s hs _
  rcases hs with ⟨A, _, rfl⟩
  rw [integral_zero, ← integral_indicator MeasurableSet.of_discrete, integral_uniformPair]
  have hpair : ∀ a : Bool,
      (Prod.fst ⁻¹' A).indicator (fun p : Bool × Bool ↦ radSign p.2 • v) (a, true) +
        (Prod.fst ⁻¹' A).indicator (fun p : Bool × Bool ↦ radSign p.2 • v) (a, false) = 0 := by
    intro a; by_cases ha : a ∈ A <;> simp [Set.indicator, ha, radSign]
  rw [add_assoc, hpair false, add_zero, hpair true, smul_zero]

private def ceE1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

private lemma norm_ceE1 : ‖ceE1‖ = 1 := by simp [ceE1]

private def ceTraj (ω : Bool × Bool) :
    ℕ → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
  | 0 => (0, 0)
  | t + 1 =>
    let xv := ceTraj ω t
    let o := match t with
      | 0 => radSign ω.1 • ceE1
      | 1 => xv.1 + (4320 * radSign ω.2) • ceE1
      | _ + 2 => xv.1
    let v' := (1 - (1 / 12 : ℝ)) • xv.2 + (1 / 12 : ℝ) • o
    (xv.1 - (1 / 24 : ℝ) • v', v')

private def ceOracle (t : ℕ) (ω : Bool × Bool) : EuclideanSpace ℝ (Fin 1) :=
  match t with
  | 0 => radSign ω.1 • ceE1
  | 1 => (ceTraj ω 1).1 + (4320 * radSign ω.2) • ceE1
  | _ + 2 => (ceTraj ω t).1

private lemma asaSeq_eq_ceTraj (ω : Bool × Bool) (t : ℕ) :
    asaSeq (0 : EuclideanSpace ℝ (Fin 1)) 0 (fun _ ↦ 1 - (1 / 12 : ℝ)) (fun _ ↦ (1 / 24 : ℝ))
      (fun k ↦ shbScaling k) (fun k ↦ ceOracle k ω) t = ceTraj ω t := by
  have hhad : ∀ k (v : EuclideanSpace ℝ (Fin 1)), hadamard (shbScaling k) v = v := fun k v ↦ by
    ext i; rw [hadamard_apply, shbScaling_apply, one_mul]
  induction t with
  | zero => simp only [asaSeq_zero, ceTraj]
  | succ k ih =>
    rw [asaSeq_succ, ih]; dsimp only; rw [hhad]
    cases k with
    | zero => simp only [ceTraj, ceOracle, sub_sub_cancel]
    | succ m =>
      cases m with
      | zero => simp only [ceTraj, ceOracle, sub_sub_cancel]
      | succ n => simp only [ceTraj, ceOracle, sub_sub_cancel]

/-- **Necessity of bounding `γ * c` in constant-schedule ASA (erratum counterexample):**
on `EuclideanSpace ℝ (Fin 1)` with `F x = ‖x‖ ^ 2 / 2` (`L_F = 1`, `F_star = 0`, `Δ_F = 0`),
`x₀ = v₀ = 0`, `s = shbScaling` (`c_l = c_u = 1`), `σ = 1`, `ε = 1`, `γ = 1 / 12`, `η = 1 / 24`,
and `T = 200`, all `c`-independent constant-schedule hypotheses hold — including
`IsFilteredAffineVarOracle` with `c = (288 * 4320) ^ 2 > 0`, `γ ≤ 1`,
`γ ≤ ε ^ 2 * c_l / (12 * σ ^ 2 * c_u)`,
`η ≤ min (γ * √c_l / (2 * L_F * √(c_u ^ 3)))`
`(min (1 / (√2 * L_F * c_u)) (c_l / (2 * L_F * c_u ^ 2)))`, and
`T + 1 ≥ max (6 * EΔ₀ * c_u / (γ * ε ^ 2 * c_l)) (12 * Δ_F / (η * ε ^ 2 * c_l))` — yet the
conclusion `(1 / (T + 1)) * ∑ t ≤ T, E‖gradF (x t)‖ ^ 2 ≤ ε ^ 2` fails strictly. -/
theorem exists_thm1_unbounded_c_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ ‹_›) (F : EuclideanSpace ℝ (Fin 1) → ℝ)
      (gradF : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (L_F c_l c_u σ c γ η F_star Δ_F ε : ℝ)
      (x₀ v₀ : Ω → EuclideanSpace ℝ (Fin 1)) (s O : ℕ → Ω → EuclideanSpace ℝ (Fin 1)) (T : ℕ),
      TauCeti.HasLipschitzGrad L_F F gradF ∧ 0 < L_F ∧ 0 < σ ∧ 0 < ε ∧
      StronglyMeasurable[ℱ 0] x₀ ∧ StronglyMeasurable[ℱ 0] v₀ ∧
      (∀ t, StronglyMeasurable[ℱ (t + 1)] (s t)) ∧
      (∀ t, StronglyMeasurable[ℱ (t + 1)] (O t)) ∧
      MemLp x₀ 2 P ∧ MemLp v₀ 2 P ∧ IsStochasticAdaptiveBound s c_l c_u ∧
      IsFilteredAffineVarOracle P ℱ gradF (asaX x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O) O σ c ∧
      (∀ z, F_star ≤ F z) ∧ (∫ ω, (F (x₀ ω) - F_star) ∂P ≤ Δ_F) ∧
      0 < γ ∧ γ ≤ 1 ∧ γ ≤ ε ^ 2 * c_l / (12 * σ ^ 2 * c_u) ∧ 0 < η ∧
      η ≤ min (γ * Real.sqrt c_l / (2 * L_F * Real.sqrt (c_u ^ 3)))
        (min (1 / (Real.sqrt 2 * L_F * c_u)) (c_l / (2 * L_F * c_u ^ 2))) ∧
      max (6 * (∫ ω, asaGradErr gradF x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O 0 ω ∂P) * c_u /
            (γ * ε ^ 2 * c_l)) (12 * Δ_F / (η * ε ^ 2 * c_l)) ≤ (T : ℝ) + 1 ∧
      ε ^ 2 < (1 / ((T : ℝ) + 1)) * ∑ t ∈ Finset.range (T + 1),
        ∫ ω, ‖gradF (asaX x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O t ω)‖ ^ 2 ∂P := by
  let P : Measure (Bool × Bool) := uniformPairPMF.toMeasure
  have : IsProbabilityMeasure P := PMF.toMeasure.isProbabilityMeasure uniformPairPMF
  let x₀ : Bool × Bool → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let v₀ : Bool × Bool → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let s : ℕ → Bool × Bool → EuclideanSpace ℝ (Fin 1) := fun t _ ↦ shbScaling t
  let β : ℕ → ℝ := fun _ ↦ 1 - (1 / 12 : ℝ)
  let η : ℕ → ℝ := fun _ ↦ (1 / 24 : ℝ)
  let c : ℝ := (288 * 4320 : ℝ) ^ 2
  have hX : ∀ t ω, asaX x₀ v₀ β η s ceOracle t ω = (ceTraj ω t).1 := fun t ω ↦ by
    rw [asaX_def]; dsimp only [x₀, v₀, β, η, s]; rw [asaSeq_eq_ceTraj]
  have hV : ∀ t ω, asaV x₀ v₀ β η s ceOracle t ω = (ceTraj ω t).2 := fun t ω ↦ by
    rw [asaV_def]; dsimp only [x₀, v₀, β, η, s]; rw [asaSeq_eq_ceTraj]
  have hx1_eq : ∀ ω, (ceTraj ω 1).1 = (-(1 / 288 : ℝ) * radSign ω.1) • ceE1 := fun ω ↦ by
    simp only [ceTraj, smul_zero, zero_add, zero_sub, smul_smul, ← neg_smul]; congr 1; ring
  have hv1_eq : ∀ ω, (ceTraj ω 1).2 = ((1 / 12 : ℝ) * radSign ω.1) • ceE1 := fun ω ↦ by
    simp only [ceTraj, smul_zero, zero_add, smul_smul]
  have hx2_eq : ∀ ω, (ceTraj ω 2).1 =
      (-(551 / 82944 : ℝ) * radSign ω.1 - 15 * radSign ω.2) • ceE1 := fun ω ↦ by
    ext i; simp only [ceTraj, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
      smul_eq_mul]; ring
  have hO_meas : ∀ t, StronglyMeasurable[pairFiltration (t + 1)] (ceOracle t) := fun t ↦ by
    cases t with
    | zero =>
      have hmeas : Measurable[MeasurableSpace.comap Prod.fst inferInstance] (ceOracle 0) :=
        (measurable_of_finite (fun b : Bool ↦ radSign b • ceE1)).comp (comap_measurable Prod.fst)
      exact hmeas.stronglyMeasurable
    | succ k =>
      change StronglyMeasurable[(inferInstance : MeasurableSpace (Bool × Bool))] _
      exact (measurable_of_finite _).stronglyMeasurable
  have horacle : IsFilteredAffineVarOracle P pairFiltration id (asaX x₀ v₀ β η s ceOracle)
      ceOracle 1 c := by
    refine ⟨zero_le_one, by positivity, fun t ↦ ⟨memLp_of_fintype _, ?_, ?_⟩⟩
    · cases t with
      | zero =>
        change P[ceOracle 0 | ⊥] =ᵐ[P] _
        rw [condExp_bot', probReal_univ, inv_one, one_smul]
        refine Eventually.of_forall fun ω ↦ ?_
        dsimp only; rw [integral_uniformPair, id_eq, hX 0]
        ext i; simp only [ceOracle, ceTraj, radSign, ↓reduceIte, Bool.false_eq_true,
          PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]; ring
      | succ k =>
        cases k with
        | zero =>
          have hx1_meas : StronglyMeasurable[pairFiltration 1] (fun ω ↦ (ceTraj ω 1).1) := by
            rw [show (fun ω : Bool × Bool ↦ (ceTraj ω 1).1) =
                (fun b : Bool ↦ (-(1 / 288 : ℝ) * radSign b) • ceE1) ∘ Prod.fst from
              funext hx1_eq]
            exact ((measurable_of_finite (fun b : Bool ↦ (-(1 / 288 : ℝ) * radSign b) • ceE1)).comp
              (comap_measurable Prod.fst)).stronglyMeasurable
          have hadd : ceOracle 1 = (fun ω ↦ (ceTraj ω 1).1) +
              (fun ω ↦ radSign ω.2 • ((4320 : ℝ) • ceE1)) := by
            ext ω; simp only [ceOracle, Pi.add_apply, smul_smul, mul_comm]
          change P[ceOracle 1 | pairFiltration 1] =ᵐ[P] _
          rw [hadd]
          have hce_add := condExp_add
            ((memLp_of_fintype (μ := P) (fun ω ↦ (ceTraj ω 1).1)).integrable one_le_two)
            ((memLp_of_fintype (μ := P) (fun ω ↦ radSign ω.2 • ((4320 : ℝ) • ceE1))).integrable
              one_le_two) (pairFiltration 1)
          have hce_x1 : P[fun ω ↦ (ceTraj ω 1).1 | pairFiltration 1] =ᵐ[P]
              fun ω ↦ (ceTraj ω 1).1 :=
            Eventually.of_forall <| congrFun <| condExp_of_stronglyMeasurable (pairFiltration.le 1)
              hx1_meas ((memLp_of_fintype (μ := P) _).integrable one_le_two)
          filter_upwards [hce_add, hce_x1, condExp_snd_rad_pair ((4320 : ℝ) • ceE1)] with ω h1 h2 h3
          rw [h1, Pi.add_apply, h2, h3, Pi.zero_apply, add_zero, id_eq, hX 1]
        | succ m =>
          have htop : P[ceOracle (m + 2) | pairFiltration (m + 2)] = ceOracle (m + 2) := by
            change P[ceOracle (m + 2) | (inferInstance : MeasurableSpace (Bool × Bool))] = _
            exact condExp_of_stronglyMeasurable le_rfl (measurable_of_finite _).stronglyMeasurable
              ((memLp_of_fintype _).integrable one_le_two)
          exact Eventually.of_forall fun ω ↦ by dsimp only; rw [htop, id_eq, hX (m + 2)]; rfl
    · cases t with
      | zero =>
        have hconst : (fun ω ↦ ‖ceOracle 0 ω - id (asaX x₀ v₀ β η s ceOracle 0 ω)‖ ^ 2) =
            fun _ ↦ (1 : ℝ) := by
          ext ω; rw [id_eq, hX 0]; simp only [ceOracle, ceTraj, sub_zero, norm_smul, norm_ceE1,
            mul_one, Real.norm_eq_abs, sq_abs]
          cases ω.1 <;> norm_num [radSign]
        rw [hconst, condExp_const (pairFiltration.le 0)]
        exact Eventually.of_forall fun ω ↦ by dsimp only; rw [id_eq, hX 0]; simp [ceTraj]
      | succ k =>
        cases k with
        | zero =>
          have hconst : (fun ω ↦ ‖ceOracle 1 ω - id (asaX x₀ v₀ β η s ceOracle 1 ω)‖ ^ 2) =
              fun _ ↦ (4320 : ℝ) ^ 2 := by
            ext ω; rw [id_eq, hX 1]
            simp only [ceOracle, add_sub_cancel_left, norm_smul, norm_ceE1, mul_one,
              Real.norm_eq_abs, sq_abs]
            cases ω.2 <;> norm_num [radSign]
          change P[fun ω ↦ ‖ceOracle 1 ω - id (asaX x₀ v₀ β η s ceOracle 1 ω)‖ ^ 2 |
            pairFiltration 1] ≤ᵐ[P] _
          rw [hconst, condExp_const (pairFiltration.le 1)]
          refine Eventually.of_forall fun ω ↦ ?_
          dsimp only; rw [id_eq, hX 1, hx1_eq]
          have hnorm : ‖(-(1 / 288 : ℝ) * radSign ω.1) • ceE1‖ ^ 2 = (1 / 288 : ℝ) ^ 2 := by
            simp only [norm_smul, norm_ceE1, mul_one, Real.norm_eq_abs, sq_abs]
            cases ω.1 <;> norm_num [radSign]
          rw [hnorm]; dsimp only [c]; norm_num
        | succ m =>
          have hzero : (fun ω ↦
              ‖ceOracle (m + 2) ω - id (asaX x₀ v₀ β η s ceOracle (m + 2) ω)‖ ^ 2) =
              fun _ ↦ (0 : ℝ) := by
            ext ω; rw [id_eq, hX (m + 2)]; simp [ceOracle]
          rw [hzero, condExp_const (pairFiltration.le (m + 2))]
          exact Eventually.of_forall fun ω ↦ by positivity
  have hEΔ₀ : ∫ ω, asaGradErr id x₀ v₀ β η s ceOracle 0 ω ∂P = 1 / 144 := by
    have hpt : ∀ ω, asaGradErr id x₀ v₀ β η s ceOracle 0 ω = (1 / 144 : ℝ) := fun ω ↦ by
      rw [asaGradErr_apply, hV 1, hv1_eq, id_eq, hX 0]
      simp only [ceTraj, sub_zero, norm_smul, norm_ceE1, mul_one, Real.norm_eq_abs, sq_abs]
      cases ω.1 <;> norm_num [radSign]
    simp_rw [hpt]; rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hgrad2 : (225 : ℝ) ≤ ∫ ω, ‖id (asaX x₀ v₀ β η s ceOracle 2 ω)‖ ^ 2 ∂P := by
    have hpt : ∀ ω, ‖id (asaX x₀ v₀ β η s ceOracle 2 ω)‖ ^ 2 =
        (-(551 / 82944 : ℝ) * radSign ω.1 - 15 * radSign ω.2) ^ 2 := fun ω ↦ by
      rw [id_eq, hX 2, hx2_eq, norm_smul, norm_ceE1, mul_one, Real.norm_eq_abs, sq_abs]
    simp_rw [hpt]; rw [integral_uniformPair]; simp only [radSign, ↓reduceIte, Bool.false_eq_true,
      smul_eq_mul]; norm_num
  have hviol : (1 : ℝ) ^ 2 < (1 / ((200 : ℕ) + 1 : ℝ)) * ∑ t ∈ Finset.range (200 + 1),
      ∫ ω, ‖id (asaX x₀ v₀ β η s ceOracle t ω)‖ ^ 2 ∂P := by
    have hmem : 2 ∈ Finset.range (200 + 1) := Finset.mem_range.mpr (by omega)
    have hge := Finset.single_le_sum (f := fun t ↦
      ∫ ω, ‖id (asaX x₀ v₀ β η s ceOracle t ω)‖ ^ 2 ∂P)
      (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hmem
    calc (1 : ℝ) ^ 2 < (1 / ((200 : ℕ) + 1 : ℝ)) * 225 := by norm_num
      _ ≤ (1 / ((200 : ℕ) + 1 : ℝ)) * ∫ ω, ‖id (asaX x₀ v₀ β η s ceOracle 2 ω)‖ ^ 2 ∂P :=
          mul_le_mul_of_nonneg_left hgrad2 (by positivity)
      _ ≤ (1 / ((200 : ℕ) + 1 : ℝ)) * ∑ t ∈ Finset.range (200 + 1),
            ∫ ω, ‖id (asaX x₀ v₀ β η s ceOracle t ω)‖ ^ 2 ∂P :=
          mul_le_mul_of_nonneg_left hge (by positivity)
  refine ⟨Bool × Bool, inferInstance, P, inferInstance, pairFiltration,
    fun z ↦ ‖z‖ ^ 2 / 2, id, 1, 1, 1, 1, c, 1 / 12, 1 / 24, 0, 0, 1, x₀, v₀, s, ceOracle, 200,
    TauCeti.hasLipschitzGrad_half_norm_sq, one_pos, one_pos, one_pos, stronglyMeasurable_const,
    stronglyMeasurable_const, fun _ ↦ stronglyMeasurable_const, hO_meas,
    memLp_of_fintype _, memLp_of_fintype _,
    ⟨one_pos, le_rfl, fun t _ i ↦ by simp [s, shbScaling_apply]⟩, horacle,
    fun z ↦ by positivity, by simp [x₀], by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, hviol⟩
  · refine le_min (by norm_num) (le_min ?_ (by norm_num))
    have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    rw [le_div_iff₀ (by positivity : 0 < Real.sqrt 2 * 1 * 1)]; linarith
  · rw [hEΔ₀]; norm_num

private def coinFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq t := match t with
    | 0 => ⊥
    | _ + 1 => inferInstance
  mono' := fun i j hij ↦ by
    match i, j with
    | 0, _ => exact bot_le
    | _ + 1, 0 => omega
    | _ + 1, _ + 1 => exact le_rfl
  le' := fun t ↦ by
    cases t with
    | zero => exact bot_le
    | succ _ => exact le_rfl

private def witE0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

private def witScaleVec : EuclideanSpace ℝ (Fin 2) := !₂[(1 / 2 : ℝ), 1]

private def witTraj (β η : ℕ → ℝ) (b : Bool) :
    ℕ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)
  | 0 => (witE0, 0)
  | t + 1 =>
    let xv := witTraj β η b t
    let o := if t = 0 then witE0 + radSign b • witE0 else xv.1
    let v' := β t • xv.2 + (1 - β t) • o
    (xv.1 - η t • hadamard witScaleVec v', v')

private def witOracle (β η : ℕ → ℝ) (t : ℕ) (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  if t = 0 then witE0 + radSign b • witE0 else (witTraj β η b t).1

private lemma asaSeq_eq_witTraj (β η : ℕ → ℝ) (b : Bool) (t : ℕ) :
    asaSeq witE0 0 β η (fun _ ↦ witScaleVec) (fun k ↦ witOracle β η k b) t = witTraj β η b t := by
  induction t with
  | zero => simp only [asaSeq_zero, witTraj]
  | succ k ih => rw [asaSeq_succ, ih]; simp [witTraj, witOracle]

private lemma isFilteredAffineVarOracle_witOracle (β η : ℕ → ℝ) :
    IsFilteredAffineVarOracle uniformBoolPMF.toMeasure coinFiltration id
      (asaX (fun _ ↦ witE0) (fun _ ↦ 0) β η (fun _ _ ↦ witScaleVec) (witOracle β η))
      (witOracle β η) 1 1 := by
  let P : Measure Bool := uniformBoolPMF.toMeasure
  have : IsProbabilityMeasure P := PMF.toMeasure.isProbabilityMeasure uniformBoolPMF
  let X := asaX (fun _ ↦ witE0) (fun _ ↦ 0) β η (fun _ _ ↦ witScaleVec) (witOracle β η)
  have hX : ∀ t b, X t b = (witTraj β η b t).1 := fun t b ↦ by
    dsimp only [X]; rw [asaX_def, asaSeq_eq_witTraj]
  have hnorm0 : ‖witE0‖ = 1 := by simp [witE0]
  refine ⟨zero_le_one, one_pos, fun t ↦ ⟨memLp_of_fintype _, ?_, ?_⟩⟩
  · cases t with
    | zero =>
      change P[witOracle β η 0 | ⊥] =ᵐ[P] _
      rw [condExp_bot', probReal_univ, inv_one, one_smul]
      refine Eventually.of_forall fun b ↦ ?_
      dsimp only; rw [integral_uniformBool, id_eq]; change _ = X 0 b; rw [hX 0]
      ext i; simp only [witOracle, ↓reduceIte, witTraj, radSign, Bool.false_eq_true,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    | succ k =>
      have htop : P[witOracle β η (k + 1) | coinFiltration (k + 1)] = witOracle β η (k + 1) := by
        change P[witOracle β η (k + 1) | (inferInstance : MeasurableSpace Bool)] = _
        exact condExp_of_stronglyMeasurable le_rfl (measurable_of_finite _).stronglyMeasurable
          ((memLp_of_fintype _).integrable one_le_two)
      exact Eventually.of_forall fun b ↦ by
        dsimp only; rw [htop, id_eq]; change _ = X (k + 1) b; rw [hX (k + 1)]; simp [witOracle]
  · cases t with
    | zero =>
      have hconst : (fun b ↦ ‖witOracle β η 0 b - id (X 0 b)‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
        ext b; rw [id_eq, hX 0]; simp only [witOracle, ↓reduceIte, witTraj, add_sub_cancel_left,
          norm_smul, hnorm0, mul_one, Real.norm_eq_abs, sq_abs]
        cases b <;> norm_num [radSign]
      change P[fun b ↦ ‖witOracle β η 0 b - id (X 0 b)‖ ^ 2 | coinFiltration 0] ≤ᵐ[P] _
      rw [hconst, condExp_const (coinFiltration.le 0)]
      refine Eventually.of_forall fun b ↦ ?_
      dsimp only; rw [id_eq]; change _ ≤ 1 ^ 2 * (1 + 1 * ‖X 0 b‖ ^ 2); rw [hX 0]
      simp [witTraj, hnorm0]
    | succ k =>
      have hzero : (fun b ↦ ‖witOracle β η (k + 1) b - id (X (k + 1) b)‖ ^ 2) =
          fun _ ↦ (0 : ℝ) := by
        ext b; rw [id_eq, hX (k + 1)]; simp [witOracle]
      change P[fun b ↦ ‖witOracle β η (k + 1) b - id (X (k + 1) b)‖ ^ 2 | coinFiltration (k + 1)]
        ≤ᵐ[P] _
      rw [hzero, condExp_const (coinFiltration.le (k + 1))]
      exact Eventually.of_forall fun b ↦ by positivity

/-- **Concrete intended-domain non-vacuity witness for constant and decreasing ASA convergence:**
on `EuclideanSpace ℝ (Fin 2)` with `F z = ‖z‖ ^ 2 / 2` (`L_F = 1`, `F_star = 0`, `Δ_F = 1 / 2`),
distinct coordinatewise adaptive scaling `c_l = 1 / 2 < 1 = c_u`, nonzero initial gradient
`‖gradF (x₀ ω)‖ = 1`, and genuine stochastic oracle noise `E‖O 0 - gradF (x₀)‖ ^ 2 = 1 > 0`,
both the constant-schedule bounds (`asa_const_convergence_var`, `asa_const_isEpsStationary`)
and the decreasing-schedule bounds (`asa_decreasing_avg_grad_sq_le`,
`asa_decreasing_avg_var_le`) apply simultaneously. -/
theorem exists_adamConvergence_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (x₀ v₀ : Ω → EuclideanSpace ℝ (Fin 2)) (s Oc Od : ℕ → Ω → EuclideanSpace ℝ (Fin 2)),
      let βc : ℕ → ℝ := fun _ ↦ 1 - (1 / 32 : ℝ)
      let ηc : ℕ → ℝ := fun _ ↦ (1 / 256 : ℝ)
      let βd : ℕ → ℝ := fun k ↦ 1 - decGamma (1 / 16) k
      let ηd : ℕ → ℝ := decEta (1 / 16) (1 / 2) 1 1
      IsStochasticAdaptiveBound s (1 / 2) 1 ∧
        (∀ ω, ‖id (x₀ ω)‖ = 1) ∧
        (∫ ω, ‖Oc 0 ω - id (x₀ ω)‖ ^ 2 ∂P = 1) ∧
        ((1 / ((4000 : ℕ) + 1 : ℝ)) * ∑ t ∈ Finset.range (4000 + 1),
            ∫ ω, ‖id (asaX x₀ v₀ βc ηc s Oc t ω)‖ ^ 2 ∂P ≤ 1 ^ 2) ∧
        ((1 / ((4000 : ℕ) + 1 : ℝ)) * ∑ t ∈ Finset.range (4000 + 1),
            ∫ ω, asaGradErr id x₀ v₀ βc ηc s Oc t ω ∂P ≤ 2 * 1 ^ 2) ∧
        IsEpsStationary
          (P.prod (ProbabilityTheory.uniformFinMeasure (4000 + 1) (by omega))) id
          (fun p : Ω × Fin (4000 + 1) ↦ asaX x₀ v₀ βc ηc s Oc p.2 p.1) 1 ∧
        ((1 / ((10 : ℕ) + 1 : ℝ)) * ∑ t ∈ Finset.range (10 + 1),
            ∫ ω, ‖id (asaX x₀ v₀ βd ηd s Od t ω)‖ ^ 2 ∂P ≤
          (8 * 1 * (1 / 2) * Real.sqrt (1 ^ 3) / ((1 / 16) * Real.sqrt ((1 / 2) ^ 3)) +
              2 * (∫ ω, asaGradErr id x₀ v₀ βd ηd s Od 0 ω ∂P) * 1 /
                ((1 / 16) * (1 / 2)) + 4 * 1 ^ 2 * (1 / 16) * 1 / (1 / 2)) *
            (1 + Real.log ((10 : ℕ) + 1 : ℝ)) / Real.sqrt ((10 : ℕ) + 1 : ℝ)) := by
  let P : Measure Bool := uniformBoolPMF.toMeasure
  have : IsProbabilityMeasure P := PMF.toMeasure.isProbabilityMeasure uniformBoolPMF
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ‖z‖ ^ 2 / 2
  let x₀ : Bool → EuclideanSpace ℝ (Fin 2) := fun _ ↦ witE0
  let v₀ : Bool → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let s : ℕ → Bool → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ witScaleVec
  let βc : ℕ → ℝ := fun _ ↦ 1 - (1 / 32 : ℝ)
  let ηc : ℕ → ℝ := fun _ ↦ (1 / 256 : ℝ)
  let βd : ℕ → ℝ := fun k ↦ 1 - decGamma (1 / 16) k
  let ηd : ℕ → ℝ := decEta (1 / 16) (1 / 2) 1 1
  have hnorm0 : ‖witE0‖ = 1 := by simp [witE0]
  have hs_bd : IsStochasticAdaptiveBound s (1 / 2) 1 := by
    refine ⟨by norm_num, by norm_num, fun _ _ i ↦ ?_⟩
    fin_cases i <;> simp [s, witScaleVec] <;> norm_num
  have hΔF : ∫ b, (F (x₀ b) - 0) ∂P ≤ 1 / 2 := by
    simp [F, x₀, hnorm0]
  have hsq_half : (1 / 2 : ℝ) ≤ Real.sqrt (1 / 2) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hEΔ₀_le : ∫ b, asaGradErr id x₀ v₀ βc ηc s (witOracle βc ηc) 0 b ∂P ≤ 1 := by
    have hpt : ∀ b, asaGradErr id x₀ v₀ βc ηc s (witOracle βc ηc) 0 b ≤ 1 := fun b ↦ by
      rw [asaGradErr_apply, asaV_def, asaX_zero]
      dsimp only [x₀, v₀, s]
      rw [asaSeq_eq_witTraj]
      simp only [witTraj, ↓reduceIte, smul_zero, zero_add, βc, sub_sub_cancel, id_eq]
      have hrew : (1 / 32 : ℝ) • (witE0 + radSign b • witE0) - witE0 =
          ((1 / 32 : ℝ) * (1 + radSign b) - 1) • witE0 := by
        ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hrew, norm_smul, hnorm0, mul_one, Real.norm_eq_abs, sq_abs]
      cases b <;> norm_num [radSign]
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
      integral_mono ((memLp_of_fintype (μ := P) _).integrable one_le_two) (integrable_const 1) hpt
  have hT_c : max (6 * (∫ b, asaGradErr id x₀ v₀ βc ηc s (witOracle βc ηc) 0 b ∂P) * 1 /
        ((1 / 32 : ℝ) * 1 ^ 2 * (1 / 2))) (12 * (1 / 2 : ℝ) / ((1 / 256 : ℝ) * 1 ^ 2 * (1 / 2)))
      ≤ ((4000 : ℕ) : ℝ) + 1 := by
    refine max_le ?_ (by norm_num)
    calc 6 * (∫ b, asaGradErr id x₀ v₀ βc ηc s (witOracle βc ηc) 0 b ∂P) * 1 /
            ((1 / 32 : ℝ) * 1 ^ 2 * (1 / 2))
        = 384 * ∫ b, asaGradErr id x₀ v₀ βc ηc s (witOracle βc ηc) 0 b ∂P := by ring
      _ ≤ 384 * 1 := by linarith
      _ ≤ ((4000 : ℕ) : ℝ) + 1 := by norm_num
  have hO_meas : ∀ (β η : ℕ → ℝ) (t : ℕ),
      StronglyMeasurable[coinFiltration (t + 1)] (witOracle β η t) := fun _ _ _ ↦ by
    change StronglyMeasurable[(inferInstance : MeasurableSpace Bool)] _
    exact (measurable_of_finite _).stronglyMeasurable
  have hηc_bd : (1 / 256 : ℝ) ≤ min ((1 / 32 : ℝ) * Real.sqrt (1 / 2) / (4 * 1 * Real.sqrt (1 ^ 3)))
      (min (1 / (2 * 1 * 1)) ((1 / 2) / (2 * 1 * 1 ^ 2))) := by
    refine le_min ?_ (by norm_num)
    rw [one_pow, Real.sqrt_one]; ring_nf; linarith
  have hconst := asa_const_convergence_var (P := P) (ℱ := coinFiltration)
    (F := F) (gradF := id) (L_F := 1) (c_l := 1 / 2) (c_u := 1) (σ := 1) (c := 1)
    (γ := 1 / 32) (η := 1 / 256) (F_star := 0) (Δ_F := 1 / 2) (ε := 1)
    TauCeti.hasLipschitzGrad_half_norm_sq stronglyMeasurable_const stronglyMeasurable_const
    (fun _ ↦ stronglyMeasurable_const) (hO_meas βc ηc)
    (memLp_of_fintype _) (memLp_of_fintype _) hs_bd (isFilteredAffineVarOracle_witOracle βc ηc)
    one_pos one_pos one_pos (fun z ↦ by positivity) hΔF (by norm_num) (by norm_num) (by norm_num)
    hηc_bd (T := 4000) hT_c
  have heps : IsEpsStationary
      (P.prod (ProbabilityTheory.uniformFinMeasure (4000 + 1) (by omega))) id
      (fun p : Bool × Fin (4000 + 1) ↦ asaX x₀ v₀ βc ηc s (witOracle βc ηc) p.2 p.1) 1 := by
    have havg := hconst.1; rw [one_div] at havg
    exact isEpsStationary_uniform_of_avg_sq_le zero_le_one (fun t _ ↦ memLp_of_fintype _) havg
  have hdec := asa_decreasing_avg_grad_sq_le (P := P) (ℱ := coinFiltration)
    (F := F) (gradF := id) (L_F := 1) (c_l := 1 / 2) (c_u := 1) (σ := 1) (c := 1)
    (γ₀ := 1 / 16) (F_star := 0) (Δ_F := 1 / 2)
    TauCeti.hasLipschitzGrad_half_norm_sq one_pos one_pos stronglyMeasurable_const
    stronglyMeasurable_const (fun _ ↦ stronglyMeasurable_const) (hO_meas βd ηd)
    (memLp_of_fintype _) (memLp_of_fintype _) hs_bd (isFilteredAffineVarOracle_witOracle βd ηd)
    (fun z ↦ by positivity) hΔF (by norm_num) (by norm_num) (by rw [div_one]; linarith) 10
  refine ⟨Bool, inferInstance, P, inferInstance, x₀, v₀, s, witOracle βc ηc, witOracle βd ηd,
    hs_bd, fun _ ↦ hnorm0, ?_, hconst.1, hconst.2, heps, hdec⟩
  rw [integral_uniformBool]
  simp only [witOracle, ↓reduceIte, x₀, id_eq, add_sub_cancel_left, norm_smul, hnorm0, mul_one,
    Real.norm_eq_abs, sq_abs, radSign, Bool.false_eq_true, smul_eq_mul]
  norm_num

end CounterexampleAndWitness

end Papers.arxiv_2104_14840

end
