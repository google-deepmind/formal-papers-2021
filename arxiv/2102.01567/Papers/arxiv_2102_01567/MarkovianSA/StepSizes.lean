module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaiwei Chen, Siva Theja Maguluri, Sanjay
   Shakkottai, Karthikeyan Shanmugam, "A Lyapunov Theory for Finite-Sample Guarantees of
   Asynchronous Q-Learning and TD-Learning Variants", arXiv:2102.01567 (v4),
   https://arxiv.org/abs/2102.01567. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2102_01567.MarkovianSA.Drift
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Topology.Algebra.Module.FiniteDimension
/-! # Markovian SA: Step-Size Convergence Rates and Sample Complexity (`arXiv:2102.01567v4`)
## Main declarations
* `sum_constStep_geom_eq`, `sum_constStep_geom_le`, `prod_one_sub_linear_le`,
  `sum_linearStep_lt_one_le`, `sum_linearStep_eq_one_le`, `sum_linearStep_gt_one_slack_le`,
  `sum_linearStep_Ioc_one_two_le`, `sum_linearStep_gt_one_le`, `prod_one_sub_poly_le`,
  `sum_polyStep_le`, `saBurnIn_const`, `exists_polyStep_lag_threshold`,
  `sa_linearStep_from_lag_bound`, `sa_polyStep_from_lag_bound`, `sa_constStep_from_lag_exact`,
  `sa_constStep_from_lag`, `sa_bound_preBurnIn_admissible`, `sa_bound_preBurnIn_literal`,
  `sa_bound_constStep_admissible`, `sa_bound_constStep_literal`, `sa_bound_linearStep_admissible`,
  `sa_bound_linearStep_literal`, `sa_bound_polyStep_admissible`, `sa_bound_polyStep_literal`,
  `sa_convergence_constStep`, `sa_convergence_linearStep`, `sa_convergence_polyStep`,
  `sampleComplexityConst`, `sampleComplexityConst_def`, `sampleComplexityConst_pos`,
  `exists_sampleComplexity_explicit`, `exists_sampleComplexity`, `integral_seminorm_le_of_sq_le`.
## Source correspondence & errata
* `\label{thm:sa}` (195–230), `\label{thm:sa1}` (904–940), `\label{le:rate_linear_diminishing}`
  (972–981, 1208–1233), `\label{le:rate_polynomial_diminishing}` (984–990, 1234–1273),
  `\label{pf:co:Q}` (1384–1398).
* `\label{thm:sa1}` (916, 934) states `\alpha_{0,K-1} \le \min(...)`, whereas the proof uses the
  post-burn-in window bound and `\alpha_{k-t_k} \le 2\alpha_k` (`k \ge t_k`);
  `exists_polyStep_lag_threshold` and `sa_convergence_*` ensure `t_j \le j` when `t_k` plateaus.
-/
@[expose] public section
namespace Papers.arxiv_2102_01567
open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace Matrix NNReal ENNReal Topology

/-! ### 1. Constant, Linear, and Polynomial Step-Size Product and Sum Bounds -/

private lemma rpow_succ_div_bound {x r s c : ℝ} (hx : 0 < x) (hr0 : r ≠ 0)
    (hc : ∀ t ∈ Set.Icc x (x + 1), c ≤ s * t ^ (r - 1)) : c ≤ s * ((x + 1) ^ r - x ^ r) / r := by
  have hg t (ht : t ∈ Set.Icc x (x + 1)) :
      HasDerivAt (fun u ↦ s * (u ^ r / r) - c * u) (s * t ^ (r - 1) - c) t :=
    ((((Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1] : (t : ℝ) ≠ 0))).div_const
      r).congr_deriv (mul_div_cancel_left₀ _ hr0)).const_mul s).sub
      (((hasDerivAt_id t).const_mul c).congr_deriv (mul_one c))
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc x (x + 1))
    (fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [(hg t (interior_subset ht)).deriv]; linarith [hc t (interior_subset ht)])
    (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith)) (by linarith)
  dsimp at hm; linarith [show s * ((x + 1) ^ r / r) - s * (x ^ r / r) =
    s * ((x + 1) ^ r - x ^ r) / r by ring]

private lemma log_succ_sub_le {x : ℝ} (hx : 0 < x) : Real.log (x + 1) - Real.log x ≤ 1 / x := by
  rw [← Real.log_div (by positivity) hx.ne']
  exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by field_simp; ring)

private lemma inv_succ_le_log_sub {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) ≤ Real.log (x + 1) - Real.log x := by
  have h := Real.log_le_sub_one_of_pos (show 0 < x / (x + 1) by positivity)
  rw [Real.log_div hx.ne' (by positivity)] at h
  linarith [show x / (x + 1) - 1 = -(1 / (x + 1)) by field_simp; ring]

private lemma prod_one_sub_le_exp_neg_sum {ι' : Type*} (s : Finset ι') {u : ι' → ℝ}
    (hu : ∀ j ∈ s, u j ≤ 1) : ∏ j ∈ s, (1 - u j) ≤ Real.exp (-∑ j ∈ s, u j) := by
  let _ := Classical.decEq ι'
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, neg_add, Real.exp_add]
    exact mul_le_mul (by linarith [Real.add_one_le_exp (-u a)])
      (ih fun j hj ↦ hu j (mem_insert_of_mem hj))
      (prod_nonneg fun j hj ↦ sub_nonneg.mpr (hu j (mem_insert_of_mem hj))) (Real.exp_pos _).le

private lemma sum_Ico_telescope (g : ℕ → ℝ) {K₀ k : ℕ} (hk : K₀ ≤ k) :
    ∑ i ∈ Ico K₀ k, (g (i + 1) - g i) = g k - g K₀ := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih => rw [sum_Ico_succ_top hm, ih]; ring

/-- Closed-form constant-step geometric variance sum on `Finset.Ico K₀ k`. -/
theorem sum_constStep_geom_eq {φ₂ α₀ : ℝ} (hφ₂ : φ₂ ≠ 0) (T : ℕ) {K₀ k : ℕ} (hk : K₀ ≤ k) :
    ∑ i ∈ Ico K₀ k, α₀ ^ 2 * (T : ℝ) * (1 - φ₂ * α₀) ^ (k - 1 - i) =
      (α₀ * (T : ℝ) / φ₂) * (1 - (1 - φ₂ * α₀) ^ (k - K₀)) := by
  set r : ℝ := 1 - φ₂ * α₀; induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hs : ∑ i ∈ Ico K₀ m, α₀ ^ 2 * (T : ℝ) * r ^ (m + 1 - 1 - i) =
        r * ∑ i ∈ Ico K₀ m, α₀ ^ 2 * (T : ℝ) * r ^ (m - 1 - i) := by
      rw [mul_sum]; refine sum_congr rfl fun i hi ↦ ?_; have := (mem_Ico.mp hi).2
      rw [show m + 1 - 1 - i = (m - 1 - i) + 1 by omega, pow_succ]; ring
    rw [sum_Ico_succ_top hm, hs, ih, show m + 1 - 1 - m = 0 by omega, pow_zero, mul_one,
      show m + 1 - K₀ = (m - K₀) + 1 by omega, pow_succ]; dsimp [r]; field_simp [hφ₂]; ring

/-- Upper bound `≤ α₀ * T / φ₂` on the constant-step geometric variance sum. -/
theorem sum_constStep_geom_le {φ₂ α₀ : ℝ} (hφ₂ : 0 < φ₂) (hα₀ : 0 < α₀) (hprod : φ₂ * α₀ < 1)
    (T : ℕ) {K₀ k : ℕ} (hk : K₀ ≤ k) :
    ∑ i ∈ Ico K₀ k, α₀ ^ 2 * (T : ℝ) * (1 - φ₂ * α₀) ^ (k - 1 - i) ≤ α₀ * (T : ℝ) / φ₂ := by
  rw [sum_constStep_geom_eq hφ₂.ne' T hk]
  have := pow_nonneg (show 0 ≤ 1 - φ₂ * α₀ by linarith) (k - K₀)
  exact (mul_le_of_le_one_right (by positivity) (by linarith)).trans_eq (by ring)

private lemma prod_one_sub_linear_Ico_pos {p h : ℝ} {K₀ k : ℕ} (hKh : 0 < (K₀ : ℝ) + h)
    (hp : 0 < p) (hk : K₀ ≤ k) (hle : ∀ j ∈ Ico K₀ k, p / ((j : ℝ) + h) ≤ 1) :
    ∏ j ∈ Ico K₀ k, (1 - p / ((j : ℝ) + h)) ≤ (((K₀ : ℝ) + h) / ((k : ℝ) + h)) ^ p := by
  have hkh0 : 0 < (k : ℝ) + h := by linarith [(Nat.cast_le.mpr hk : (K₀ : ℝ) ≤ k)]
  have hsum : Real.log ((k : ℝ) + h) - Real.log ((K₀ : ℝ) + h) ≤ ∑ j ∈ Ico K₀ k, 1 / ((j : ℝ) + h)
      := (sum_Ico_telescope (fun j : ℕ ↦ Real.log ((j : ℝ) + h)) hk) ▸ sum_le_sum fun j hj ↦ by
    simpa [Nat.cast_add, Nat.cast_one, add_right_comm] using log_succ_sub_le
      (show 0 < (j : ℝ) + h by linarith [(Nat.cast_le.mpr (mem_Ico.mp hj).1 : (K₀ : ℝ) ≤ j)])
  have hmul : ∑ j ∈ Ico K₀ k, p / ((j : ℝ) + h) = p * ∑ j ∈ Ico K₀ k, 1 / ((j : ℝ) + h) := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ div_eq_mul_one_div p _
  refine (prod_one_sub_le_exp_neg_sum _ hle).trans ?_; rw [hmul]
  exact (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hsum hp.le))).trans_eq (by
    rw [Real.rpow_def_of_pos (div_pos hKh hkh0), Real.log_div hKh.ne' hkh0.ne']; congr 1; ring)

/-- Polynomial decay bound on `∏ j ∈ Ico K₀ k, (1 - φ₂ * α₀ / (j + h))`. -/
theorem prod_one_sub_linear_le {φ₂ α₀ h : ℝ} {K₀ k : ℕ} (hk : K₀ ≤ k) (hKh : 1 ≤ (K₀ : ℝ) + h)
    (hp : 0 < φ₂ * α₀) (hle : ∀ j ∈ Ico K₀ k, φ₂ * α₀ / ((j : ℝ) + h) ≤ 1) :
    ∏ j ∈ Ico K₀ k, (1 - φ₂ * α₀ / ((j : ℝ) + h)) ≤
      (((K₀ : ℝ) + h) / ((k : ℝ) + h)) ^ (φ₂ * α₀) :=
  prod_one_sub_linear_Ico_pos (zero_lt_one.trans_le hKh) hp hk hle

private lemma sq_succ_add_div_le_four {h : ℝ} {i : ℕ} (hih : 1 ≤ (i : ℝ) + h) :
    (((i : ℝ) + 1 + h) / ((i : ℝ) + h)) ^ 2 ≤ 4 :=
  (pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith))
    ((div_le_iff₀ (zero_lt_one.trans_le hih)).mpr (show (i : ℝ) + 1 + h ≤ 2 * ((i : ℝ) + h) by
      linarith)) 2).trans_eq (by norm_num)

private lemma sum_linear_le_mul_sum_rpow {α₀ p h κ : ℝ} {K₀ k : ℕ} (hp : 0 < p)
    (hi_pos : ∀ i ∈ Ico K₀ k, 0 < (i : ℝ) + h)
    (hκ : ∀ i ∈ Ico K₀ k, (((i : ℝ) + 1 + h) / ((i : ℝ) + h)) ^ 2 ≤ κ)
    (hle : ∀ j ∈ Ico (K₀ + 1) k, p / ((j : ℝ) + h) ≤ 1) :
    ∑ i ∈ Ico K₀ k, (α₀ ^ 2 / ((i : ℝ) + h) ^ 2) * ∏ j ∈ Ico (i + 1) k, (1 - p / ((j : ℝ) + h)) ≤
      (κ * α₀ ^ 2 / ((k : ℝ) + h) ^ p) * ∑ i ∈ Ico K₀ k, ((i : ℝ) + 1 + h) ^ (p - 2) := by
  rw [mul_sum]; refine sum_le_sum fun i hi ↦ ?_
  have hhi := hi_pos i hi; have hik := (mem_Ico.mp hi).2; have hi1 : 0 < (i : ℝ) + 1 + h := by
    linarith
  have hk0 : 0 < (k : ℝ) + h := by
    have : (i : ℝ) + 1 ≤ k := by exact_mod_cast hik
    linarith
  have hp_le := prod_one_sub_linear_Ico_pos (K₀ := i + 1) (k := k) (by push_cast; linarith) hp hik
    fun j hj ↦ hle j (Ico_subset_Ico_left (Nat.add_le_add_right (mem_Ico.mp hi).1 1) hj)
  rw [show ((i + 1 : ℕ) : ℝ) + h = (i : ℝ) + 1 + h by push_cast; ring,
    Real.div_rpow hi1.le hk0.le] at hp_le
  have hrp : ((i : ℝ) + 1 + h) ^ p / ((i : ℝ) + 1 + h) ^ 2 = ((i : ℝ) + 1 + h) ^ (p - 2) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_sub hi1]; push_cast; rfl
  have hsq : α₀ ^ 2 / ((i : ℝ) + h) ^ 2 * (((i : ℝ) + 1 + h) ^ p / ((k : ℝ) + h) ^ p) =
      (((i : ℝ) + 1 + h) / ((i : ℝ) + h)) ^ 2 * (α₀ ^ 2 / ((k : ℝ) + h) ^ p) *
        ((i : ℝ) + 1 + h) ^ (p - 2) := by rw [← hrp]; field_simp [hhi.ne', hi1.ne']
  exact (mul_le_mul_of_nonneg_left hp_le (by positivity)).trans (hsq ▸
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hκ i hi)
      (div_nonneg (sq_nonneg α₀) (Real.rpow_nonneg hk0.le p)))
      (Real.rpow_nonneg hi1.le (p - 2))).trans_eq (by ring))

private lemma sum_rpow_sub_two_tel {p h c : ℝ} {K₀ k : ℕ} (hh : 0 < h + c) (hp_ne : p ≠ 1)
    (hk : K₀ ≤ k)
    (hcmp : ∀ i : ℕ, ∀ t ∈ Set.Icc ((i : ℝ) + h + c) ((i : ℝ) + h + c + 1),
      ((i : ℝ) + 1 + h) ^ (p - 2) ≤ t ^ (p - 2)) :
    ∑ i ∈ Ico K₀ k, ((i : ℝ) + 1 + h) ^ (p - 2) ≤
      (((k : ℝ) + h + c) ^ (p - 1) - ((K₀ : ℝ) + h + c) ^ (p - 1)) / (p - 1) := by
  have htel : ∑ i ∈ Ico K₀ k, ((i : ℝ) + 1 + h) ^ (p - 2) ≤ ∑ i ∈ Ico K₀ k,
      ((((i + 1 : ℕ) : ℝ) + h + c) ^ (p - 1) - ((i : ℝ) + h + c) ^ (p - 1)) / (p - 1) :=
    sum_le_sum fun i _ ↦ by
      simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm, one_mul, sub_div] using
        rpow_succ_div_bound (x := (i : ℝ) + h + c) (s := 1) (r := p - 1)
          (c := ((i : ℝ) + 1 + h) ^ (p - 2)) (by linarith [Nat.cast_nonneg (α := ℝ) i])
          (sub_ne_zero.mpr hp_ne) fun t ht ↦ by
            rw [one_mul, show p - 1 - 1 = p - 2 by ring]; exact hcmp i t ht
  simp_rw [div_eq_mul_inv] at htel
  rwa [← sum_mul, sum_Ico_telescope (fun i : ℕ ↦ ((i : ℝ) + h + c) ^ (p - 1)) hk,
    ← div_eq_mul_inv] at htel

/-- Sub-linear variance-sum bound (`0 < φ₂ * α₀ < 1`) under linear diminishing steps. -/
theorem sum_linearStep_lt_one_le {φ₂ α₀ h : ℝ} {K₀ k : ℕ} (hh : 1 ≤ h) (hp0 : 0 < φ₂ * α₀)
    (hp1 : φ₂ * α₀ < 1) (hle : ∀ j ∈ Ico (K₀ + 1) k, φ₂ * α₀ / ((j : ℝ) + h) ≤ 1) :
    ∑ i ∈ Ico K₀ k, (α₀ ^ 2 / ((i : ℝ) + h) ^ 2) *
      ∏ j ∈ Ico (i + 1) k, (1 - φ₂ * α₀ / ((j : ℝ) + h)) ≤
      (4 * α₀ ^ 2 / (1 - φ₂ * α₀)) / ((k : ℝ) + h) ^ (φ₂ * α₀) := by
  set p := φ₂ * α₀; have hkh0 : 0 < (k : ℝ) + h := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rcases le_or_gt K₀ k with hk | hk
  · have hK : ((K₀ : ℝ) + h) ^ (p - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith [Nat.cast_nonneg (α := ℝ) K₀]) (by linarith)
    have hstep : ∑ i ∈ Ico K₀ k, ((i : ℝ) + 1 + h) ^ (p - 2) ≤ 1 / (1 - p) := by
      have htel := sum_rpow_sub_two_tel (p := p) (h := h) (c := 0) (by linarith) hp1.ne hk
        fun i t ht ↦ Real.rpow_le_rpow_of_nonpos
          (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) i]) (by linarith [ht.2]) (by linarith)
      simp only [add_zero] at htel
      refine htel.trans ?_
      rw [show (((k : ℝ) + h) ^ (p - 1) - ((K₀ : ℝ) + h) ^ (p - 1)) / (p - 1) =
          (((K₀ : ℝ) + h) ^ (p - 1) - ((k : ℝ) + h) ^ (p - 1)) / (1 - p) by
        field_simp [show 1 - p ≠ 0 by linarith, show p - 1 ≠ 0 by linarith]; ring]
      exact div_le_div_of_nonneg_right
        (by linarith [Real.rpow_nonneg hkh0.le (p - 1)]) (by linarith)
    exact (sum_linear_le_mul_sum_rpow hp0 (fun i _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) i])
      (fun i _ ↦ sq_succ_add_div_le_four (by linarith [Nat.cast_nonneg (α := ℝ) i])) hle).trans
      ((mul_le_mul_of_nonneg_left hstep (by positivity)).trans_eq (by ring))
  · rw [Ico_eq_empty_of_le hk.le, sum_empty]
    exact div_nonneg (div_nonneg (by positivity) (by linarith)) (Real.rpow_nonneg hkh0.le p)

/-- Critical variance-sum bound (`φ₂ * α₀ = 1`) under linear diminishing steps. -/
theorem sum_linearStep_eq_one_le {φ₂ α₀ h : ℝ} {K₀ k : ℕ} (hk : K₀ ≤ k) (hKh : 1 ≤ (K₀ : ℝ) + h)
    (hp1 : φ₂ * α₀ = 1) : ∑ i ∈ Ico K₀ k, (α₀ ^ 2 / ((i : ℝ) + h) ^ 2) *
      ∏ j ∈ Ico (i + 1) k, (1 - φ₂ * α₀ / ((j : ℝ) + h)) ≤
      (4 * α₀ ^ 2 * Real.log ((k : ℝ) + h)) / ((k : ℝ) + h) := by
  have hlog : ∑ i ∈ Ico K₀ k, ((i : ℝ) + 1 + h) ^ ((1 : ℝ) - 2) ≤ Real.log ((k : ℝ) + h) := by
    have htel := sum_le_sum fun i (hi : i ∈ Ico K₀ k) ↦ show ((i : ℝ) + 1 + h) ^ ((1 : ℝ) - 2) ≤
        Real.log (((i + 1 : ℕ) : ℝ) + h) - Real.log ((i : ℝ) + h) by
      rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, ← one_div]
      simpa [Nat.cast_add, Nat.cast_one, add_right_comm] using inv_succ_le_log_sub
        (show 0 < (i : ℝ) + h by linarith [(Nat.cast_le.mpr (mem_Ico.mp hi).1 : (K₀ : ℝ) ≤ i)])
    rw [sum_Ico_telescope (fun i : ℕ ↦ Real.log ((i : ℝ) + h)) hk] at htel
    linarith [Real.log_nonneg hKh]
  have hj1 j (hj : j ∈ Ico (K₀ + 1) k) : 1 ≤ (j : ℝ) + h := by
    have : (K₀ : ℝ) + 1 ≤ j := by exact_mod_cast (mem_Ico.mp hj).1
    linarith
  simp_rw [hp1]
  refine (sum_linear_le_mul_sum_rpow (κ := 4) zero_lt_one
    (fun i hi ↦ by linarith [(Nat.cast_le.mpr (mem_Ico.mp hi).1 : (K₀ : ℝ) ≤ i)])
    (fun i hi ↦ sq_succ_add_div_le_four
      (by linarith [(Nat.cast_le.mpr (mem_Ico.mp hi).1 : (K₀ : ℝ) ≤ i)]))
    (fun j hj ↦ div_le_one_of_le₀ (hj1 j hj) (by linarith [hj1 j hj]))).trans ?_
  rw [Real.rpow_one]
  exact (mul_le_mul_of_nonneg_left hlog (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg α₀))
    (by linarith [(Nat.cast_le.mpr hk : (K₀ : ℝ) ≤ k)]))).trans_eq (by ring)

/-- Variance-sum bound without `e` when `1 < φ₂ * α₀ ≤ 2` and step-ratio slack `1 + δ`. -/
theorem sum_linearStep_gt_one_slack_le {φ₂ α₀ h δ : ℝ} {K₀ k : ℕ} (hh : 0 < h) (_hδ : 0 ≤ δ)
    (hp1 : 1 < φ₂ * α₀) (hp2 : φ₂ * α₀ ≤ 2)
    (hslack : ∀ i ∈ Ico K₀ k, (((i : ℝ) + 1 + h) / ((i : ℝ) + h)) ^ 2 ≤ 1 + δ)
    (hle : ∀ j ∈ Ico (K₀ + 1) k, φ₂ * α₀ / ((j : ℝ) + h) ≤ 1) :
    ∑ i ∈ Ico K₀ k, (α₀ ^ 2 / ((i : ℝ) + h) ^ 2) *
      ∏ j ∈ Ico (i + 1) k, (1 - φ₂ * α₀ / ((j : ℝ) + h)) ≤
      ((1 + δ) * α₀ ^ 2 / (φ₂ * α₀ - 1)) / ((k : ℝ) + h) := by
  set p := φ₂ * α₀; have hkh0 : 0 < (k : ℝ) + h := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rcases le_or_gt K₀ k with hk | hk
  · have hstep : ∑ i ∈ Ico K₀ k, ((i : ℝ) + 1 + h) ^ (p - 2) ≤
        ((k : ℝ) + h) ^ (p - 1) / (p - 1) := by
      have htel := sum_rpow_sub_two_tel (p := p) (h := h) (c := 0) (by linarith) hp1.ne' hk
        fun i t ht ↦ Real.rpow_le_rpow_of_nonpos
          (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) i]) (by linarith [ht.2]) (by linarith)
      simp only [add_zero] at htel
      exact htel.trans (div_le_div_of_nonneg_right
        (sub_le_self _ (Real.rpow_nonneg
          (by linarith [Nat.cast_nonneg (α := ℝ) K₀]) _)) (by linarith))
    refine (sum_linear_le_mul_sum_rpow (zero_lt_one.trans hp1)
      (fun i _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) i]) hslack hle).trans
      ((mul_le_mul_of_nonneg_left hstep (by positivity)).trans_eq ?_)
    rw [show ((1 + δ) * α₀ ^ 2 / ((k : ℝ) + h) ^ p) * (((k : ℝ) + h) ^ (p - 1) / (p - 1)) =
        ((1 + δ) * α₀ ^ 2 / (p - 1)) * (((k : ℝ) + h) ^ (p - 1) / ((k : ℝ) + h) ^ p) by ring,
      ← Real.rpow_sub hkh0, show p - 1 - p = -1 by ring, Real.rpow_neg_one]; ring
  · rw [Ico_eq_empty_of_le hk.le, sum_empty]
    exact div_nonneg (div_nonneg (by positivity) (by linarith)) hkh0.le

/-- Sharper variance-sum bound without `Real.exp 1` for `1 < φ₂ * α₀ ≤ 2` (`1 ≤ h`). -/
theorem sum_linearStep_Ioc_one_two_le {φ₂ α₀ h : ℝ} {K₀ k : ℕ} (hh : 1 ≤ h) (hp1 : 1 < φ₂ * α₀)
    (hp2 : φ₂ * α₀ ≤ 2) (hle : ∀ j ∈ Ico (K₀ + 1) k, φ₂ * α₀ / ((j : ℝ) + h) ≤ 1) :
    ∑ i ∈ Ico K₀ k, (α₀ ^ 2 / ((i : ℝ) + h) ^ 2) *
      ∏ j ∈ Ico (i + 1) k, (1 - φ₂ * α₀ / ((j : ℝ) + h)) ≤
      (4 * α₀ ^ 2 / (φ₂ * α₀ - 1)) / ((k : ℝ) + h) := by
  simpa [show (1 : ℝ) + 3 = 4 by norm_num] using sum_linearStep_gt_one_slack_le (δ := 3)
    (zero_lt_one.trans_le hh) (by norm_num) hp1 hp2 (fun i _ ↦ (sq_succ_add_div_le_four
      (by linarith [Nat.cast_nonneg (α := ℝ) i])).trans_eq (by norm_num)) hle

/-- Super-linear variance-sum bound (`1 < φ₂ * α₀`) under linear diminishing steps. -/
theorem sum_linearStep_gt_one_le {φ₂ α₀ h : ℝ} {K₀ k : ℕ} (hh : 1 ≤ h) (hp1 : 1 < φ₂ * α₀)
    (hkh_le : φ₂ * α₀ / ((k : ℝ) + h) ≤ 1)
    (hle : ∀ j ∈ Ico (K₀ + 1) k, φ₂ * α₀ / ((j : ℝ) + h) ≤ 1) :
    ∑ i ∈ Ico K₀ k, (α₀ ^ 2 / ((i : ℝ) + h) ^ 2) *
      ∏ j ∈ Ico (i + 1) k, (1 - φ₂ * α₀ / ((j : ℝ) + h)) ≤
      (4 * Real.exp 1 * α₀ ^ 2 / (φ₂ * α₀ - 1)) / ((k : ℝ) + h) := by
  set p := φ₂ * α₀; have hkh0 : 0 < (k : ℝ) + h := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rcases le_or_gt p 2 with hp2 | hp2
  · have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact (sum_linearStep_Ioc_one_two_le hh hp1 hp2 hle).trans (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg α₀]) (by linarith)) hkh0.le)
  · rcases le_or_gt K₀ k with hk | hk
    · have htel := (sum_rpow_sub_two_tel (p := p) (h := h) (c := 1) (by linarith) hp1.ne' hk
          fun i t ht ↦ Real.rpow_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) i])
            (by linarith [ht.1]) (by linarith)).trans (div_le_div_of_nonneg_right
              (sub_le_self _ (Real.rpow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) K₀]) _))
              (by linarith))
      have hexp : ((k : ℝ) + h + 1) ^ (p - 1) ≤ Real.exp 1 * ((k : ℝ) + h) ^ (p - 1) := by
        rw [← div_le_iff₀ (Real.rpow_pos_of_pos hkh0 _), ← Real.div_rpow (by positivity) hkh0.le,
          Real.rpow_def_of_pos (by positivity)]
        refine Real.exp_le_exp.mpr ?_
        have hsub : ((k : ℝ) + h + 1) / ((k : ℝ) + h) - 1 = 1 / ((k : ℝ) + h) := by
          rw [div_sub_one hkh0.ne']; ring
        have hlog := (Real.log_le_sub_one_of_pos
          (show 0 < ((k : ℝ) + h + 1) / ((k : ℝ) + h) by positivity)).trans_eq hsub
        have hpm : (p - 1) / ((k : ℝ) + h) ≤ p / ((k : ℝ) + h) :=
          div_le_div_of_nonneg_right (by linarith) hkh0.le
        calc Real.log (((k : ℝ) + h + 1) / ((k : ℝ) + h)) * (p - 1)
            ≤ (1 / ((k : ℝ) + h)) * (p - 1) := mul_le_mul_of_nonneg_right hlog (by linarith)
          _ = (p - 1) / ((k : ℝ) + h) := by ring
          _ ≤ p / ((k : ℝ) + h) := hpm
          _ ≤ 1 := hkh_le
      refine (sum_linear_le_mul_sum_rpow (zero_lt_one.trans hp1)
        (fun i _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) i])
        (fun i _ ↦ sq_succ_add_div_le_four (by linarith [Nat.cast_nonneg (α := ℝ) i])) hle).trans
        ((mul_le_mul_of_nonneg_left (htel.trans (div_le_div_of_nonneg_right hexp (by linarith)))
          (by positivity)).trans_eq ?_)
      rw [show (4 * α₀ ^ 2 / ((k : ℝ) + h) ^ p) * (Real.exp 1 * ((k : ℝ) + h) ^ (p - 1) / (p - 1))
          = (4 * Real.exp 1 * α₀ ^ 2 / (p - 1)) * (((k : ℝ) + h) ^ (p - 1) / ((k : ℝ) + h) ^ p) by
          ring, ← Real.rpow_sub hkh0, show p - 1 - p = -1 by ring, Real.rpow_neg_one]; ring
    · rw [Ico_eq_empty_of_le hk.le, sum_empty]
      exact div_nonneg (div_nonneg (by positivity) (by linarith)) hkh0.le

/-- Sub-exponential decay bound on `∏ j ∈ Ico K₀ k, (1 - φ₂ * α₀ / (j + h) ^ ξ)`. -/
theorem prod_one_sub_poly_le {φ₂ α₀ h ξ : ℝ} {K₀ k : ℕ} (hk : K₀ ≤ k) (hh : 0 < h)
    (hξ : ξ ∈ Set.Ioo 0 1) (hp : 0 < φ₂ * α₀)
    (hle : ∀ j ∈ Ico K₀ k, φ₂ * α₀ / ((j : ℝ) + h) ^ ξ ≤ 1) :
    ∏ j ∈ Ico K₀ k, (1 - φ₂ * α₀ / ((j : ℝ) + h) ^ ξ) ≤
      Real.exp (-(φ₂ * α₀ / (1 - ξ)) * (((k : ℝ) + h) ^ (1 - ξ) - ((K₀ : ℝ) + h) ^ (1 - ξ))) := by
  have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ.2
  have hsum : (((k : ℝ) + h) ^ (1 - ξ) - ((K₀ : ℝ) + h) ^ (1 - ξ)) / (1 - ξ) ≤
      ∑ j ∈ Ico K₀ k, 1 / ((j : ℝ) + h) ^ ξ := by
    rw [← sum_Ico_telescope (fun j : ℕ ↦ ((j : ℝ) + h) ^ (1 - ξ)) hk, Finset.sum_div]
    refine sum_le_sum fun j _ ↦ ?_
    have hj0 : 0 < (j : ℝ) + h := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hr := rpow_succ_div_bound (s := -1) (r := 1 - ξ) (c := -(((j : ℝ) + h) ^ (-ξ))) hj0
      h1ξ.ne' fun t ht ↦ by
        rw [show 1 - ξ - 1 = -ξ by ring, neg_one_mul]
        exact neg_le_neg (Real.rpow_le_rpow_of_nonpos hj0 ht.1 (by linarith [hξ.1]))
    rw [show -1 * (((j : ℝ) + h + 1) ^ (1 - ξ) - ((j : ℝ) + h) ^ (1 - ξ)) / (1 - ξ) =
        -((((j : ℝ) + h + 1) ^ (1 - ξ) - ((j : ℝ) + h) ^ (1 - ξ)) / (1 - ξ)) by ring,
      Real.rpow_neg hj0.le, ← one_div] at hr
    simpa [Nat.cast_add, Nat.cast_one, add_right_comm] using
      show (((j : ℝ) + h + 1) ^ (1 - ξ) - ((j : ℝ) + h) ^ (1 - ξ)) / (1 - ξ) ≤
        1 / ((j : ℝ) + h) ^ ξ by linarith
  have hmul : ∑ j ∈ Ico K₀ k, (φ₂ * α₀) / ((j : ℝ) + h) ^ ξ =
      (φ₂ * α₀) * ∑ j ∈ Ico K₀ k, 1 / ((j : ℝ) + h) ^ ξ := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ div_eq_mul_one_div _ _
  refine (prod_one_sub_le_exp_neg_sum _ hle).trans ?_; rw [hmul]
  exact (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hsum hp.le))).trans_eq
    (by congr 1; ring)

/-- Inductive variance-sum bound `≤ (2 * α₀ / φ₂) / (k + h) ^ ξ` for `ξ ∈ (0, 1)`. -/
theorem sum_polyStep_le {φ₂ α₀ h ξ : ℝ} {K₀ k : ℕ} (hφ₂ : 0 < φ₂) (hα₀ : 0 < α₀) (hh : 0 < h)
    (hξ : ξ ∈ Set.Ioo 0 1) (hh_th : (2 * ξ / (φ₂ * α₀)) ^ (1 / (1 - ξ)) ≤ h)
    (hle : ∀ j ∈ Ico K₀ k, φ₂ * α₀ / ((j : ℝ) + h) ^ ξ ≤ 1) :
    ∑ i ∈ Ico K₀ k, (α₀ ^ 2 / ((i : ℝ) + h) ^ (2 * ξ)) *
      ∏ j ∈ Ico (i + 1) k, (1 - φ₂ * α₀ / ((j : ℝ) + h) ^ ξ) ≤
      (2 * α₀ / φ₂) / ((k : ℝ) + h) ^ ξ := by
  have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ.2; rcases le_or_gt K₀ k with hk | hk
  · induction k, hk using Nat.le_induction with
    | base =>
      rw [Ico_self, sum_empty]
      exact div_nonneg (by positivity)
        (Real.rpow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) K₀]) ξ)
    | succ j hj₀ ih =>
      set x := (j : ℝ) + h; set x₁ := ((j + 1 : ℕ) : ℝ) + h
      have hx : 0 < x := by change 0 < (j : ℝ) + h; linarith [Nat.cast_nonneg (α := ℝ) j]
      have hx₁ : 0 < x₁ := by change 0 < ((j + 1 : ℕ) : ℝ) + h; push_cast; linarith
      have hsplit : ∑ i ∈ Ico K₀ j, (α₀ ^ 2 / ((i : ℝ) + h) ^ (2 * ξ)) *
            ∏ m₁ ∈ Ico (i + 1) (j + 1), (1 - φ₂ * α₀ / ((m₁ : ℝ) + h) ^ ξ) =
          (1 - φ₂ * α₀ / x ^ ξ) * ∑ i ∈ Ico K₀ j, (α₀ ^ 2 / ((i : ℝ) + h) ^ (2 * ξ)) *
            ∏ m₁ ∈ Ico (i + 1) j, (1 - φ₂ * α₀ / ((m₁ : ℝ) + h) ^ ξ) := by
        rw [mul_sum]; refine sum_congr rfl fun i hi ↦ ?_
        rw [prod_Ico_succ_top (Nat.succ_le_of_lt (mem_Ico.mp hi).2)]; ring
      change _ ≤ (2 * α₀ / φ₂) / x₁ ^ ξ
      rw [sum_Ico_succ_top hj₀, Ico_self, prod_empty, mul_one, hsplit]
      refine (add_le_add (mul_le_mul_of_nonneg_left (ih fun m hm ↦ hle m (Ico_subset_Ico_right
        (Nat.le_succ j) hm)) (sub_nonneg.mpr (hle j (mem_Ico.mpr ⟨hj₀, Nat.lt_succ_self j⟩))))
        le_rfl).trans ?_
      have hratio : 1 - ξ / x ≤ (x / x₁) ^ ξ := by
        have hl := log_succ_sub_le hx
        rw [← Real.log_div (by positivity) hx.ne', ← neg_le_neg_iff, ← Real.log_inv, inv_div] at hl
        have hlog : -1 / x ≤ Real.log (x / x₁) := by
          simpa [x, x₁, Nat.cast_add, Nat.cast_one, add_assoc, add_comm 1 h, neg_div] using hl
        rw [Real.rpow_def_of_pos (div_pos hx hx₁)]
        exact (by linarith [Real.add_one_le_exp (-(ξ / x))] : 1 - ξ / x ≤ Real.exp _).trans
          (Real.exp_le_exp.mpr ((show -(ξ / x) = (-1 / x) * ξ by ring).symm ▸
            mul_le_mul_of_nonneg_right hlog hξ.1.le))
      have hkey : ξ / x ≤ (φ₂ * α₀ / 2) / x ^ ξ := by
        have h0 : 0 ≤ 2 * ξ / (φ₂ * α₀) := by have := hξ.1; positivity
        have hr := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) hh_th h1ξ.le
        rw [← Real.rpow_mul h0, one_div_mul_cancel h1ξ.ne', Real.rpow_one] at hr
        have hm := mul_le_mul_of_nonneg_right ((div_le_iff₀ (mul_pos hφ₂ hα₀)).mp
          (hr.trans (Real.rpow_le_rpow hh.le
            (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) j)) h1ξ.le)))
          (Real.rpow_nonneg hx.le ξ)
        rw [mul_assoc _ (φ₂ * α₀) _, mul_left_comm _ (φ₂ * α₀) _, ← Real.rpow_add hx,
          sub_add_cancel, Real.rpow_one, mul_comm] at hm
        rw [div_le_div_iff₀ hx (Real.rpow_pos_of_pos hx ξ)]; linarith
      have hne1 := (Real.rpow_pos_of_pos hx ξ).ne'; have hne2 := (Real.rpow_pos_of_pos hx₁ ξ).ne'
      rw [show (1 - φ₂ * α₀ / x ^ ξ) * ((2 * α₀ / φ₂) / x ^ ξ) + α₀ ^ 2 / x ^ (2 * ξ) =
          ((2 * α₀ / φ₂) / x ^ ξ) * (1 - (φ₂ * α₀ / 2) / x ^ ξ) by
        rw [mul_comm 2 ξ, Real.rpow_mul hx.le, Real.rpow_two]; field_simp [hφ₂.ne', hne1]; ring]
      refine (mul_le_mul_of_nonneg_left ((show 1 - (φ₂ * α₀ / 2) / x ^ ξ ≤ 1 - ξ / x by
        linarith).trans hratio) (div_nonneg (by positivity) (Real.rpow_nonneg hx.le _))).trans_eq
        ?_
      rw [Real.div_rpow hx.le hx₁.le]; field_simp [hφ₂.ne', hne1, hne2]
  · rw [Ico_eq_empty_of_le hk.le, sum_empty]
    exact div_nonneg (by positivity) (Real.rpow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k]) ξ)


/-! ### 2. Fixed-Lag, Monotone-Lag, and Finite-Sample SA Convergence Bounds -/

/-- Constant-step burn-in `saBurnIn P μ_stat (fun _ ↦ α₀)` equals `P.mixingTime μ_stat α₀`. -/
@[simp] theorem saBurnIn_const {Y : Type*} [Fintype Y] [DecidableEq Y] (P : Matrix Y Y ℝ)
    (μ_stat : Y → ℝ) (α₀ : ℝ) : saBurnIn P μ_stat (fun _ ↦ α₀) = P.mixingTime μ_stat α₀ := by
  rw [saBurnIn_def]
  have hm : P.mixingTime μ_stat α₀ ∈ {k | P.mixingTime μ_stat α₀ ≤ k} := Set.mem_ofPred.mpr le_rfl
  exact le_antisymm (Nat.sInf_le hm) (le_csInf ⟨_, hm⟩ fun _ hk ↦ hk)

/-- Threshold existence for diminishing step sizes with lag offset `n_lag` (`ξ ∈ (0, 1]`). -/
theorem exists_polyStep_lag_threshold {Y : Type*} [Fintype Y] [DecidableEq Y] {P : Matrix Y Y ℝ}
    {μ_stat : Y → ℝ} {C σ : ℝ} (hMC : HasGeometricTVMixing P μ_stat C σ) {M α₀ ξ : ℝ}
    (hM : 0 < M) (hα₀ : 0 < α₀) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (n_lag : ℕ) :
    ∃ h_bar ≥ (1 : ℝ), ∀ h ≥ h_bar, polyStepSeq α₀ h ξ 0 < 1 / 2 ∧
      ∃ K₀ ≥ 1, (∑ j ∈ Ico 0 K₀, polyStepSeq α₀ h ξ j ≤ M) ∧ ∀ j ≥ K₀,
        max (P.mixingTime μ_stat (polyStepSeq α₀ h ξ j) + n_lag) 1 ≤ j ∧
        polyStepSeq α₀ h ξ (j - max (P.mixingTime μ_stat (polyStepSeq α₀ h ξ j) + n_lag) 1) ≤
          2 * polyStepSeq α₀ h ξ j ∧
        windowStepSum (polyStepSeq α₀ h ξ)
          (max (P.mixingTime μ_stat (polyStepSeq α₀ h ξ j) + n_lag) 1) j ≤ M := by
  have hδ0 : Tendsto (fun u : ℝ ↦ α₀ / u ^ ξ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hξ0)
  have hδt : Tendsto (fun u : ℝ ↦ α₀ / u ^ ξ) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hδ0
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
          exact div_pos hα₀ (Real.rpow_pos_of_pos hu ξ))
  have hsup : Tendsto (fun u : ℝ ↦ (α₀ / u ^ ξ) *
      ((P.mixingTime μ_stat (α₀ / u ^ ξ) : ℝ) + ((n_lag : ℝ) + 1))) atTop (𝓝 0) := by
    have hadd := (hMC.tendsto_mul_mixingTime_nhdsGT_zero.comp hδt).add
      (hδ0.const_mul ((n_lag : ℝ) + 1))
    rw [mul_zero, add_zero] at hadd
    exact hadd.congr fun u ↦ by simp only [Function.comp_apply, mul_add]; ring
  have hm_tend : Tendsto (fun u : ℝ ↦
      (α₀ / u ^ ξ) * ((max (P.mixingTime μ_stat (α₀ / u ^ ξ) + n_lag) 1 : ℕ) : ℝ))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsup
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
          exact mul_nonneg (div_pos hα₀ (Real.rpow_pos_of_pos hu ξ)).le (Nat.cast_nonneg _))
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
          have hle : ((max (P.mixingTime μ_stat (α₀ / u ^ ξ) + n_lag) 1 : ℕ) : ℝ) ≤
              (P.mixingTime μ_stat (α₀ / u ^ ξ) : ℝ) + ((n_lag : ℝ) + 1) := by
            exact_mod_cast (show max _ 1 ≤ P.mixingTime μ_stat (α₀ / u ^ ξ) + (n_lag + 1) by omega)
          exact mul_le_mul_of_nonneg_left hle (div_pos hα₀ (Real.rpow_pos_of_pos hu ξ)).le)
  obtain ⟨u₀, hu₀⟩ := Filter.eventually_atTop.mp (((tendsto_order.mp hm_tend).2 (min (M / 2)
    (α₀ / 2)) (lt_min (half_pos hM) (half_pos hα₀))).and (((tendsto_order.mp hδ0).2 (min (1 / 2) M)
    (lt_min (by norm_num) hM)).and (eventually_ge_atTop (2 : ℝ))))
  have hlogσ : 0 < Real.log (1 / σ) :=
    Real.log_pos (one_lt_one_div hMC.2.2.2.2.2.1 hMC.2.2.2.2.2.2.1)
  refine ⟨max u₀ 2, le_trans (by norm_num) (le_max_right _ _), fun h hh ↦ ?_⟩
  let α := polyStepSeq α₀ h ξ; let tm j := max (P.mixingTime μ_stat (α j) + n_lag) 1
  have hh0 : 0 < h := by linarith [le_max_right u₀ 2]
  have hu_h := hu₀ h (le_trans (le_max_left _ _) hh)
  have hkey j : α j * (tm j : ℝ) ≤ min (M / 2) (α₀ / 2) ∧ (tm j : ℝ) ≤ ((j : ℝ) + h) / 2 := by
    have hjh : 0 < (j : ℝ) + h := by positivity
    have hprod : α j * (tm j : ℝ) ≤ min (M / 2) (α₀ / 2) := (hu₀ ((j : ℝ) + h)
      (by linarith [le_max_left u₀ 2, Nat.cast_nonneg (α := ℝ) j])).1.le
    have h1 := hprod.trans (min_le_right _ _)
    have hux : ((j : ℝ) + h) ^ ξ ≤ (j : ℝ) + h := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) j]) hξ1
    change polyStepSeq α₀ h ξ j * (tm j : ℝ) ≤ α₀ / 2 at h1
    rw [polyStepSeq_apply, div_mul_eq_mul_div, div_le_iff₀ (Real.rpow_pos_of_pos hjh ξ)] at h1
    exact ⟨hprod, by nlinarith⟩
  have hratio j (htj : tm j ≤ j) : α (j - tm j) ≤ 2 * α j := by
    have hu_pos : 0 < (j : ℝ) + h := by positivity
    have hsub : ((j : ℝ) + h) / 2 ≤ ((j - tm j : ℕ) : ℝ) + h := by
      rw [Nat.cast_sub htj]; linarith [(hkey j).2]
    refine (div_le_div_of_nonneg_left hα₀.le (Real.rpow_pos_of_pos (half_pos hu_pos) ξ)
      (Real.rpow_le_rpow (half_pos hu_pos).le hsub hξ0.le)).trans ?_
    rw [Real.div_rpow hu_pos.le (by norm_num : (0 : ℝ) ≤ 2), div_div_eq_mul_div, mul_comm,
      mul_div_assoc, ← polyStepSeq_apply]
    exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      hξ1).trans_eq (Real.rpow_one 2)) (polyStepSeq_pos hα₀ hh0 ξ j).le
  have hwin j (htj : tm j ≤ j) : windowStepSum α (tm j) j ≤ M :=
    (windowStepSum_le_mul_of_antitone (polyStepSeq_antitone hα₀.le hh0 hξ0.le) htj).trans
      ((mul_le_mul_of_nonneg_left (hratio j htj) (Nat.cast_nonneg _)).trans
        (by linarith [(hkey j).1.trans (min_le_left _ _)]))
  let B₀ : ℝ := (Real.log (C / σ) - Real.log α₀) / Real.log (1 / σ) + (n_lag : ℝ) + 1
  have htail : Tendsto (fun j : ℕ ↦
      ξ / Real.log (1 / σ) * (Real.log ((j : ℝ) + h) / (j : ℝ)) + B₀ / (j : ℝ)) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun j : ℕ ↦ Real.log ((j : ℝ) + h) / (j : ℝ)) atTop (𝓝 0) :=
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-h) 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := h)))).congr fun _ ↦ by
        simp
    simpa using (ht1.const_mul (ξ / Real.log (1 / σ))).add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  obtain ⟨K_m, hKm⟩ := Filter.eventually_atTop.mp
    (((tendsto_order.mp htail).2 1 zero_lt_one).and (eventually_ge_atTop (max n_lag 1)))
  have hS_ne : {m : ℕ | 1 ≤ m ∧ ∀ j ≥ m, tm j ≤ j}.Nonempty :=
    ⟨K_m, le_trans (le_max_right _ _) (hKm K_m le_rfl).2, fun j hj ↦ by
      obtain ⟨hlt1, hj_max⟩ := hKm j hj; have hj1 := le_trans (le_max_right _ _) hj_max
      have hj_pos : 0 < (j : ℝ) := Nat.cast_pos.mpr hj1
      have hbd := hMC.mixingTime_le_max_log (polyStepSeq_pos hα₀ hh0 ξ j)
      have hlog_eq : (Real.log (1 / α j) + Real.log (C / σ)) / Real.log (1 / σ) + (n_lag : ℝ) =
          (j : ℝ) * (ξ / Real.log (1 / σ) * (Real.log ((j : ℝ) + h) / (j : ℝ)) + B₀ / (j : ℝ)) -
            1 := by
        dsimp only [α, B₀]; rw [polyStepSeq_apply, one_div_div,
          Real.log_div (Real.rpow_pos_of_pos (add_pos hj_pos hh0) ξ).ne' hα₀.ne',
          Real.log_rpow (add_pos hj_pos hh0)]; field_simp [hj_pos.ne', hlogσ.ne']; ring
      have hmx : (P.mixingTime μ_stat (α j) : ℝ) + (n_lag : ℝ) ≤ j := by
        linarith [hbd.trans (max_le (sub_nonneg.mpr (Nat.cast_le.mpr (le_trans (le_max_left _ _)
          hj_max))) (by linarith [mul_lt_of_lt_one_right hj_pos hlt1]))]
      exact max_le (Nat.cast_le.mp (by push_cast; exact hmx)) hj1⟩
  set K₀ : ℕ := sInf {m : ℕ | 1 ≤ m ∧ ∀ j ≥ m, tm j ≤ j}; have hK₀ := Nat.sInf_mem hS_ne
  refine ⟨by simpa [α] using hu_h.2.1.trans_le (min_le_left _ _), K₀, hK₀.1, ?_, fun j hj ↦
    ⟨hK₀.2 j hj, hratio j (hK₀.2 j hj), hwin j (hK₀.2 j hj)⟩⟩
  rcases eq_or_lt_of_le hK₀.1 with hK1 | hK1
  · rw [show K₀ = 1 from hK1.symm]; simpa [α] using hu_h.2.1.le.trans (min_le_right _ _)
  · have hlt_prev : K₀ - 1 < tm (K₀ - 1) := by
      by_contra! hle
      have hmem : K₀ - 1 ∈ {m : ℕ | 1 ≤ m ∧ ∀ j ≥ m, tm j ≤ j} := ⟨by omega, fun j hj ↦
        (eq_or_lt_of_le hj).elim (fun e ↦ e ▸ hle) (fun _ ↦ hK₀.2 j (by omega))⟩
      exact (Nat.sub_lt (by omega) zero_lt_one).not_ge (Nat.sInf_le hmem)
    have hmono : tm (K₀ - 1) ≤ tm K₀ := max_le_max_right 1 (Nat.add_le_add_right
      (hMC.mixingTime_antitone_on (polyStepSeq_pos hα₀ hh0 ξ K₀)
        (polyStepSeq_antitone hα₀.le hh0 hξ0.le (Nat.sub_le K₀ 1))) n_lag)
    have ht_eq : tm K₀ = K₀ := by have := hK₀.2 K₀ le_rfl; omega
    have hwK₀ := hwin K₀ (hK₀.2 K₀ le_rfl)
    rwa [ht_eq, windowStepSum_def, Nat.sub_self] at hwK₀

private lemma admissible_burnIn_init_sum {Y : Type*} [Fintype Y] [DecidableEq Y] {P : Matrix Y Y ℝ}
    {μ_stat : Y → ℝ} {C σ φ₂ φ₃ A : ℝ} {α : ℕ → ℝ} (hMC : HasGeometricTVMixing P μ_stat C σ)
    (hpos : ∀ j, 0 < α j) (hadm : IsAdmissibleStepSeq P μ_stat φ₂ φ₃ A α)
    (hmix : ∀ j, max (saBurnIn P μ_stat α) 1 ≤ j → P.mixingTime μ_stat (α j) ≤ j) :
    ∑ j ∈ Ico 0 (max (saBurnIn P μ_stat α) 1), α j ≤ 1 / (4 * A) := by
  set K₁ := max (saBurnIn P μ_stat α) 1
  have htK₁ : max (P.mixingTime μ_stat (α K₁)) 1 = K₁ := by
    refine le_antisymm (max_le (hmix K₁ le_rfl) (le_max_right _ _)) ?_
    by_cases hK : 1 ≤ saBurnIn P μ_stat α
    · rw [show K₁ = saBurnIn P μ_stat α from max_eq_left hK]
      have := lt_mixingTime_of_lt_saBurnIn (P := P) (μ_stat := μ_stat) (α := α)
        (k := saBurnIn P μ_stat α - 1) (by omega)
      have := hMC.mixingTime_antitone_on (hpos (saBurnIn P μ_stat α)) (hadm.2.1 (Nat.sub_le _ 1))
      omega
    · have : K₁ = 1 := max_eq_right (by omega); omega
  have hw0 := (hadm.2.2 K₁ (hmix K₁ le_rfl)).trans (min_le_right _ _)
  rwa [htK₁, windowStepSum_def, Nat.sub_self] at hw0

private lemma literal_burnIn_init_sum {Y : Type*} [Fintype Y] [DecidableEq Y] [Nontrivial Y]
    {P : Matrix Y Y ℝ} {μ_stat : Y → ℝ} {C σ φ₂ φ₃ A : ℝ} {α : ℕ → ℝ}
    (hMC : HasGeometricTVMixing P μ_stat C σ) (hpos : ∀ j, 0 < α j) (hα0 : α 0 < 1 / 2)
    (hlit : IsLiteralStepSeq P μ_stat φ₂ φ₃ A α)
    (hmix : ∀ j, saBurnIn P μ_stat α ≤ j → P.mixingTime μ_stat (α j) ≤ j) :
    ∑ j ∈ Ico 0 (saBurnIn P μ_stat α), α j ≤ 1 / (4 * A) := by
  have hK1 : 1 ≤ saBurnIn P μ_stat α := by
    by_contra! hlt; have := hMC.one_le_mixingTime (hpos 0) hα0; have := hmix 0 (by omega); omega
  have hs := admissible_burnIn_init_sum hMC hpos
    ((hMC.isAdmissibleStepSeq_iff_isLiteralStepSeq φ₂ φ₃ A hpos hα0).mpr hlit)
    fun j hj ↦ hmix j (by omega)
  rwa [max_eq_left hK1] at hs

private lemma phi1_nn {θ ℓ_cs u_cs φ₁ : ℝ} (hθ : 0 < θ) (hℓ : 0 < ℓ_cs) (hu : 0 < u_cs)
    (hφ₁ : moreauPhi1 θ ℓ_cs u_cs ≤ φ₁) : 0 ≤ φ₁ :=
  (show 0 ≤ moreauPhi1 θ ℓ_cs u_cs by rw [moreauPhi1_def]; positivity).trans hφ₁

private lemma phi3_pos {L θ ℓ_cs u_cs φ₃ : ℝ} (hθ : 0 < θ) (hL : 0 < L) (hℓ : 0 < ℓ_cs)
    (hu : 0 < u_cs) (hφ₃ : moreauPhi3 L θ ℓ_cs u_cs ≤ φ₃) : 0 < φ₃ :=
  (show 0 < moreauPhi3 L θ ℓ_cs u_cs by rw [moreauPhi3_def]; positivity).trans_le hφ₃

private lemma phi2_le_one {β θ ℓ_cs u_cs φ₂ : ℝ} (hβ : 0 < β)
    (hφ₂ : φ₂ ≤ moreauPhi2 β θ ℓ_cs u_cs) : φ₂ ≤ 1 := hφ₂.trans (by
  rw [moreauPhi2_def]; linarith [mul_nonneg hβ.le (Real.sqrt_nonneg (moreauPhi1 θ ℓ_cs u_cs))])

private lemma win_phi2 {φ₂ φ₃ β θ ℓ_cs u_cs A W : ℝ} (hφ₃ : 0 < φ₃) (hA : 0 < A)
    (hφ₂ : φ₂ ≤ moreauPhi2 β θ ℓ_cs u_cs) (hW : W ≤ min (φ₂ / (φ₃ * A ^ 2)) (1 / (4 * A))) :
    W ≤ min ((2 * moreauPhi2 β θ ℓ_cs u_cs - φ₂) / (φ₃ * A ^ 2)) (1 / (4 * A)) :=
  hW.trans (min_le_min_right _ (div_le_div_of_nonneg_right (by linarith) (by positivity)))

private lemma sa_lin_unpack {P0 P1 P2 P3 P4 : Prop} {φ₂ α₀ : ℝ} (hφ₂ : 0 < φ₂)
    (h : P0 ∧ (φ₂ * α₀ < 1 → P1) ∧ (φ₂ * α₀ = 1 → P2) ∧ (1 < φ₂ * α₀ → P3) ∧ P4) :
    P0 ∧ (α₀ < 1 / φ₂ → P1) ∧ (α₀ = 1 / φ₂ → P2) ∧ (1 / φ₂ < α₀ → P3) :=
  ⟨h.1, fun hlt ↦ h.2.1 ((lt_div_iff₀' hφ₂).mp hlt),
    fun heq ↦ h.2.2.1 (by rw [heq, mul_one_div_cancel hφ₂.ne']),
    fun hgt ↦ h.2.2.2.1 ((div_lt_iff₀' hφ₂).mp hgt)⟩

private lemma int_sq_le_c1 {ι Y Ω : Type*} [Fintype ι] [Finite Y] [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {normC : Seminorm ℝ (EuclideanSpace ℝ ι)} {F : EuclideanSpace ℝ ι → Y → EuclideanSpace ℝ ι}
    {A₁ B₁ A₂ B₂ : ℝ} {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {α : ℕ → ℝ} {Y_seq : ℕ → Ω → Y}
    {w : ℕ → Ω → EuclideanSpace ℝ ι} {x₀ : EuclideanSpace ℝ ι} (hC : ∀ z, normC z = 0 → z = 0)
    (hF : IsUniformlyLipschitzBounded normC F A₁ B₁) (hY : ∀ j, Measurable[ℱ j] (Y_seq j))
    (hw : IsAffineBoundedMartingaleDiff normC ℱ μ (saIterate F α Y_seq w x₀) w A₂ B₂)
    (hα : ∀ j, 0 ≤ α j) (xS : EuclideanSpace ℝ ι) {K₀ : ℕ}
    (hsum : ∑ j ∈ Ico 0 K₀, α j ≤ 1 / (4 * effLip A₁ A₂)) :
    ∫ ω, (normC (saIterate F α Y_seq w x₀ K₀ ω - xS)) ^ 2 ∂μ ≤
      saConstC1 normC x₀ xS (effLip A₁ A₂) (effBound B₁ B₂) := by
  obtain ⟨R, hR⟩ := hF.exists_norm_saIterate_le hC α Y_seq hw.2.1 hw.2.2.1 hw.2.2.2 K₀
  have hc : Continuous (fun z : EuclideanSpace ℝ ι ↦ (normC (z - xS)) ^ 2) :=
    ((Seminorm.continuous_of_finiteDimensional normC).comp
      (continuous_id.sub continuous_const)).pow 2
  obtain ⟨Cg, hCg⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ ι) (max R 0)).exists_bound_of_continuousOn
      hc.continuousOn
  have hint := (memLp_top_of_bound (μ := μ) (hc.comp_stronglyMeasurable
    ((hF.stronglyMeasurable_saIterate hC α hY hw.1.stronglyMeasurable_succ x₀ K₀).mono
      (ℱ.le K₀))).aestronglyMeasurable Cg (Eventually.of_forall fun ω ↦ hCg _
      (mem_closedBall_zero_iff.mpr ((hR ω).trans (le_max_left R 0))))).integrable le_top
  exact (integral_mono_ae hint (integrable_const _) (Eventually.of_forall
    (sq_normC_saIterate_sub_le_saConstC1 hF hw.2.1 hw.2.2.1 hw.2.2.2 hα xS hsum
      le_rfl))).trans_eq (by rw [integral_const, probReal_univ, one_smul])

section ConvergenceBounds
variable {ι Y Ω : Type*} [Fintype ι] [Fintype Y] [DecidableEq Y] [MeasurableSpace Y]
  [DiscreteMeasurableSpace Y] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {normC normS : Seminorm ℝ (EuclideanSpace ℝ ι)} {F : EuclideanSpace ℝ ι → Y → EuclideanSpace ℝ ι}
  {P : Matrix Y Y ℝ} {μ_stat : Y → ℝ} {C σ A₁ B₁ A₂ B₂ β θ L ℓ_cs u_cs φ₁ φ₂ φ₃ : ℝ}
  {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {Y_seq : ℕ → Ω → Y} {w : ℕ → Ω → EuclideanSpace ℝ ι}
  {x₀ : EuclideanSpace ℝ ι} (hC : ∀ z, normC z = 0 → z = 0) (hS : ∀ z, normS z = 0 → z = 0)
  (hθ : 0 < θ) (hL : 0 < L) (hℓ : 0 < ℓ_cs) (hu : 0 < u_cs) (hℓ_le : ∀ z, ℓ_cs * normS z ≤ normC z)
  (hu_le : ∀ z, normC z ≤ u_cs * normS z)
  (hg : IsSmoothWrtNorm normS L (fun z ↦ (1 / 2 : ℝ) * (normS z) ^ 2))
  (hF : IsUniformlyLipschitzBounded normC F A₁ B₁) (hMC : HasGeometricTVMixing P μ_stat C σ)
  (hChain : TauCeti.Probability.IsMarkovChain ℱ Y_seq
    (Matrix.rowStochastic.toKernel hMC.1.toRowStochastic) μ)
  (hbarF : IsExpectedContraction normC (expectedOp F μ_stat) β)
  (hφ₁ : moreauPhi1 θ ℓ_cs u_cs ≤ φ₁) (hφ₃ : moreauPhi3 L θ ℓ_cs u_cs ≤ φ₃)
include hC hS hθ hL hℓ hu hℓ_le hu_le hg hF hMC hChain hbarF hφ₁ hφ₃

local notation "xS" => saFixedPoint normC (expectedOp F μ_stat)
local notation "eL" => effLip A₁ A₂
local notation "c₁" =>
  saConstC1 normC x₀ (saFixedPoint normC (expectedOp F μ_stat)) (effLip A₁ A₂) (effBound B₁ B₂)
local notation "c₂" =>
  saConstC2 normC (saFixedPoint normC (expectedOp F μ_stat)) (effLip A₁ A₂) (effBound B₁ B₂)
local notation "AB" => IsAffineBoundedMartingaleDiff normC ℱ μ
local notation "bIn" => saBurnIn P μ_stat
local notation "tM" => P.mixingTime μ_stat
local notation "xI(" α ")" => saIterate F α Y_seq w x₀
local notation "m2(" α "," k ")" =>
  ∫ ω, (normC (saIterate F α Y_seq w x₀ k ω - saFixedPoint normC (expectedOp F μ_stat))) ^ 2 ∂μ
local notation "αL(" α₀ "," h ")" => polyStepSeq α₀ h 1
local notation "αP(" α₀ "," h "," ξ ")" => polyStepSeq α₀ h ξ
local notation "kB(" α ")" => max (saBurnIn P μ_stat α) 1
local notation "linB(" K "," h "," k "," p ")" => φ₁ * c₁ * (((K : ℝ) + h) / ((k : ℝ) + h)) ^ p
local notation "polB(" K "," h "," ξ "," k "," p ")" =>
  φ₁ * c₁ * Real.exp (-(p / (1 - ξ)) * (((k : ℝ) + h) ^ (1 - ξ) - ((K : ℝ) + h) ^ (1 - ξ)))
local notation "wLim(" ψ ")" =>
  min ((2 * moreauPhi2 β θ ℓ_cs u_cs - ψ) / (φ₃ * eL ^ 2)) (1 / (4 * eL))
local notation "saUnr" =>
  sa_unrolled_bound_from_index hC hS hθ hL hℓ hu hℓ_le hu_le hg hF hMC hChain

private lemma sa_diminishing_mother_bound {α : ℕ → ℝ} {ψ₂ : ℝ} {T : ℕ → ℕ} {K₀ : ℕ}
    (hw : AB xI(α) w A₂ B₂) (hψ₂_pos : 0 < ψ₂) (hψ₂_lt : ψ₂ < 2 * moreauPhi2 β θ ℓ_cs u_cs)
    (hα_nn : ∀ j, 0 ≤ α j) (hanti : Antitone α) (hmonoT : Monotone T) (hT1 : ∀ j, K₀ ≤ j → 1 ≤ T j)
    (hT_le : ∀ j, K₀ ≤ j → T j ≤ j) (htv : ∀ j, K₀ ≤ j → P.maxTvDist μ_stat (T j) ≤ α j)
    (hratio : ∀ j, K₀ ≤ j → α (j - T j) ≤ 2 * α j)
    (hwin_init : ∑ j ∈ Ico 0 K₀, α j ≤ 1 / (4 * eL))
    (hwin : ∀ j, K₀ ≤ j → windowStepSum α (T j) j ≤ wLim(ψ₂)) :
    (∀ k ≤ K₀, ∀ ω, (normC (xI(α) k ω - xS)) ^ 2 ≤ c₁) ∧ (∀ j, K₀ ≤ j → ψ₂ * α j ≤ 1) ∧
      ∀ k ≥ K₀, m2(α, k) ≤ φ₁ * c₁ * (∏ j ∈ Ico K₀ k, (1 - ψ₂ * α j)) +
        2 * φ₃ * c₂ * (T k : ℝ) * ∑ i ∈ Ico K₀ k, (α i) ^ 2 * ∏ j ∈ Ico (i + 1) k,
          (1 - ψ₂ * α j) := by
  have hA1 := one_lt_effLip hF.1 hw.2.1; have hA : 0 < eL := zero_lt_one.trans hA1
  have hφ1_nn := phi1_nn hθ hℓ hu hφ₁; have hφ3p := phi3_pos hθ hL hℓ hu hφ₃
  have hc2_nn : 0 ≤ c₂ := by rw [saConstC2_def]; positivity
  have hψ2_le2 : ψ₂ ≤ 2 := by
    linarith [phi2_le_one (θ := θ) (ℓ_cs := ℓ_cs) (u_cs := u_cs) hbarF.1 le_rfl]
  have hrate1 j (hj : K₀ ≤ j) : ψ₂ * α j ≤ 1 := by
    have hα4 : α j ≤ 1 / 4 := ((le_windowStepSum_of_antitone hα_nn hanti (hT1 j hj)
      (hT_le j hj)).trans ((hwin j hj).trans (min_le_right _ _))).trans
      (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
    nlinarith [hα_nn j]
  refine ⟨fun k hk ω ↦ sq_normC_saIterate_sub_le_saConstC1 hF hw.2.1 hw.2.2.1 hw.2.2.2 hα_nn xS
    hwin_init hk ω, hrate1, fun k hk ↦ ?_⟩
  have hu0 := saUnr hw hbarF hα_nn hanti hφ₁ hψ₂_pos hφ₃ hT1 hT_le htv
    (fun j hj ↦ (hwin j hj).trans (min_le_right _ _)) (fun j hj ↦ by
      have := (le_div_iff₀' (mul_pos hφ3p (sq_pos_of_pos hA))).mp
        ((hwin j hj).trans (min_le_left _ _))
      linarith) hk
  have hIK₀ := int_sq_le_c1 hC hF hChain.adapted hw hα_nn xS hwin_init
  have hp_nn := prod_nonneg fun j (hj : j ∈ Ico K₀ k) ↦ sub_nonneg.mpr (hrate1 j (mem_Ico.mp hj).1)
  have hsum_ub : ∑ i ∈ Ico K₀ k, α i * windowStepSum α (T i) i * ∏ j ∈ Ico (i + 1) k,
      (1 - ψ₂ * α j) ≤ 2 * (T k : ℝ) * ∑ i ∈ Ico K₀ k, (α i) ^ 2 *
      ∏ j ∈ Ico (i + 1) k, (1 - ψ₂ * α j) := by
    rw [mul_sum]; refine sum_le_sum fun i hi ↦ ?_; have hi0 := (mem_Ico.mp hi).1
    have hw_le : windowStepSum α (T i) i ≤ 2 * (T k : ℝ) * α i :=
      ((windowStepSum_le_mul_of_antitone hanti (hT_le i hi0)).trans
        (mul_le_mul_of_nonneg_left (hratio i hi0) (Nat.cast_nonneg _))).trans
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hmonoT (mem_Ico.mp hi).2.le))
          (mul_nonneg zero_le_two (hα_nn i))).trans_eq (by ring))
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw_le (hα_nn i)) (prod_nonneg fun j
      hj ↦ sub_nonneg.mpr (hrate1 j (le_trans hi0 (Nat.le_of_succ_le (mem_Ico.mp hj).1))))).trans_eq
      (by ring)
  exact hu0.trans (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hIK₀ hφ1_nn)
    hp_nn) ((mul_le_mul_of_nonneg_left hsum_ub (mul_nonneg hφ3p.le hc2_nn)).trans_eq (by ring)))

local notation "saDim" =>
  sa_diminishing_mother_bound hC hS hθ hL hℓ hu hℓ_le hu_le hg hF hMC hChain hbarF hφ₁ hφ₃

/-- Linear diminishing-step SA convergence helper with rate `ψ₂` and monotone lag bound `T`. -/
theorem sa_linearStep_from_lag_bound {α₀ h ψ₂ : ℝ} {T : ℕ → ℕ} {K₀ : ℕ}
    (hw : AB xI(αL(α₀,h)) w A₂ B₂) (hψ₂_pos : 0 < ψ₂)
    (hψ₂_lt : ψ₂ < 2 * moreauPhi2 β θ ℓ_cs u_cs) (hα₀ : 0 < α₀) (hh : 1 ≤ h) (hmonoT : Monotone T)
    (hT1 : ∀ j, K₀ ≤ j → 1 ≤ T j) (hT_le : ∀ j, K₀ ≤ j → T j ≤ j)
    (htv : ∀ j, K₀ ≤ j → P.maxTvDist μ_stat (T j) ≤ αL(α₀,h) j)
    (hratio : ∀ j, K₀ ≤ j → αL(α₀,h) (j - T j) ≤ 2 * αL(α₀,h) j)
    (hwin_init : ∑ j ∈ Ico 0 K₀, αL(α₀,h) j ≤ 1 / (4 * eL))
    (hwin : ∀ j, K₀ ≤ j → windowStepSum αL(α₀,h) (T j) j ≤ wLim(ψ₂)) :
    (∀ k ≤ K₀, ∀ ω, (normC (xI(αL(α₀,h)) k ω - xS)) ^ 2 ≤ c₁) ∧
    (ψ₂ * α₀ < 1 → ∀ k ≥ K₀, m2(αL(α₀,h), k) ≤ linB(K₀, h, k, ψ₂ * α₀) +
      (8 * α₀ ^ 2 * φ₃ * c₂ / (1 - ψ₂ * α₀)) * ((T k : ℝ) / ((k : ℝ) + h) ^ (ψ₂ * α₀))) ∧
    (ψ₂ * α₀ = 1 → ∀ k ≥ K₀, m2(αL(α₀,h), k) ≤ φ₁ * c₁ * (((K₀ : ℝ) + h) / ((k : ℝ) + h)) +
      8 * α₀ ^ 2 * φ₃ * c₂ * ((T k : ℝ) * Real.log ((k : ℝ) + h) / ((k : ℝ) + h))) ∧
    (1 < ψ₂ * α₀ → ∀ k ≥ K₀, m2(αL(α₀,h), k) ≤ linB(K₀, h, k, ψ₂ * α₀) +
      (8 * Real.exp 1 * α₀ ^ 2 * φ₃ * c₂ / (ψ₂ * α₀ - 1)) * ((T k : ℝ) / ((k : ℝ) + h))) ∧
    (1 < ψ₂ * α₀ → ψ₂ * α₀ ≤ 2 → ∀ k ≥ K₀, m2(αL(α₀,h), k) ≤ linB(K₀, h, k, ψ₂ * α₀) +
      (8 * α₀ ^ 2 * φ₃ * c₂ / (ψ₂ * α₀ - 1)) * ((T k : ℝ) / ((k : ℝ) + h))) := by
  set α := αL(α₀,h); have hh0 : 0 < h := zero_lt_one.trans_le hh
  have hφ1_nn := phi1_nn hθ hℓ hu hφ₁; have hφ3p := phi3_pos hθ hL hℓ hu hφ₃
  have hc1_nn : 0 ≤ c₁ := by rw [saConstC1_def]; positivity
  have hc2_nn : 0 ≤ c₂ := by rw [saConstC2_def]; positivity
  obtain ⟨hpre, hrate0, hm0⟩ := saDim hw hψ₂_pos hψ₂_lt (fun j ↦ (polyStepSeq_pos hα₀ hh0 1 j).le)
    (polyStepSeq_antitone hα₀.le hh0 zero_le_one) hmonoT hT1 hT_le htv hratio hwin_init hwin
  have hrate1 j (hj : K₀ ≤ j) : ψ₂ * α₀ / ((j : ℝ) + h) ≤ 1 := by
    simpa [α, polyStepSeq_apply, mul_div_assoc'] using hrate0 j hj
  have hfin {k : ℕ} {B : ℝ} (hk : K₀ ≤ k) (hs : ∑ i ∈ Ico K₀ k, (α₀ ^ 2 / ((i : ℝ) + h) ^ 2) *
      ∏ j ∈ Ico (i + 1) k, (1 - ψ₂ * α₀ / ((j : ℝ) + h)) ≤ B) :
      m2(α, k) ≤ linB(K₀, h, k, ψ₂ * α₀) + 2 * φ₃ * c₂ * (T k : ℝ) * B := by
    have hp_ub : ∏ j ∈ Ico K₀ k, (1 - ψ₂ * α j) ≤ (((K₀ : ℝ) + h) / ((k : ℝ) + h)) ^ (ψ₂ * α₀) := by
      simpa [α, polyStepSeq_apply, mul_div_assoc'] using prod_one_sub_linear_le hk
        (by linarith [Nat.cast_nonneg (α := ℝ) K₀]) (mul_pos hψ₂_pos hα₀) fun j hj ↦
        hrate1 j (mem_Ico.mp hj).1
    have hsum_eq : ∑ i ∈ Ico K₀ k, (α i) ^ 2 * ∏ j ∈ Ico (i + 1) k, (1 - ψ₂ * α j) = ∑ i ∈ Ico K₀
        k, (α₀ ^ 2 / ((i : ℝ) + h) ^ 2) * ∏ j ∈ Ico (i + 1) k, (1 - ψ₂ * α₀ / ((j : ℝ) + h)) :=
      sum_congr rfl fun i _ ↦ by simp only [α, polyStepSeq_apply, Real.rpow_one, div_pow,
        mul_div_assoc']
    exact (hm0 k hk).trans (add_le_add (mul_le_mul_of_nonneg_left hp_ub (mul_nonneg hφ1_nn hc1_nn))
      (hsum_eq ▸ mul_le_mul_of_nonneg_left hs (by positivity)))
  refine ⟨hpre,
    fun hlt k hk ↦ (hfin hk (sum_linearStep_lt_one_le hh (mul_pos hψ₂_pos hα₀) hlt fun j hj ↦
      hrate1 j (Nat.le_of_succ_le (mem_Ico.mp hj).1))).trans_eq (by ring),
    fun heq k hk ↦ (hfin hk (sum_linearStep_eq_one_le hk (by linarith [Nat.cast_nonneg (α := ℝ) K₀])
      heq)).trans_eq (by rw [heq, Real.rpow_one]; ring),
    fun hgt k hk ↦ (hfin hk (sum_linearStep_gt_one_le hh hgt (hrate1 k hk) fun j hj ↦
      hrate1 j (Nat.le_of_succ_le (mem_Ico.mp hj).1))).trans_eq (by ring),
    fun hgt hle2 k hk ↦ (hfin hk (sum_linearStep_Ioc_one_two_le hh hgt hle2 fun j hj ↦
      hrate1 j (Nat.le_of_succ_le (mem_Ico.mp hj).1))).trans_eq (by ring)⟩

/-- Polynomial diminishing-step SA convergence helper with rate `ψ₂` and monotone lag bound `T`. -/
theorem sa_polyStep_from_lag_bound {α₀ h ξ ψ₂ : ℝ} {T : ℕ → ℕ} {K₀ : ℕ}
    (hw : AB xI(αP(α₀,h,ξ)) w A₂ B₂) (hψ₂_pos : 0 < ψ₂)
    (hψ₂_lt : ψ₂ < 2 * moreauPhi2 β θ ℓ_cs u_cs) (hα₀ : 0 < α₀) (hh : 0 < h) (hξ : ξ ∈ Set.Ioo 0 1)
    (hh_th : (2 * ξ / (ψ₂ * α₀)) ^ (1 / (1 - ξ)) ≤ h) (hmonoT : Monotone T)
    (hT1 : ∀ j, K₀ ≤ j → 1 ≤ T j) (hT_le : ∀ j, K₀ ≤ j → T j ≤ j)
    (htv : ∀ j, K₀ ≤ j → P.maxTvDist μ_stat (T j) ≤ αP(α₀,h,ξ) j)
    (hratio : ∀ j, K₀ ≤ j → αP(α₀,h,ξ) (j - T j) ≤ 2 * αP(α₀,h,ξ) j)
    (hwin_init : ∑ j ∈ Ico 0 K₀, αP(α₀,h,ξ) j ≤ 1 / (4 * eL))
    (hwin : ∀ j, K₀ ≤ j → windowStepSum αP(α₀,h,ξ) (T j) j ≤ wLim(ψ₂)) :
    (∀ k ≤ K₀, ∀ ω, (normC (xI(αP(α₀,h,ξ)) k ω - xS)) ^ 2 ≤ c₁) ∧
    ∀ k ≥ K₀, m2(αP(α₀,h,ξ), k) ≤ polB(K₀, h, ξ, k, ψ₂ * α₀) +
      (4 * φ₃ * c₂ * α₀ / ψ₂) * ((T k : ℝ) / ((k : ℝ) + h) ^ ξ) := by
  set α := αP(α₀,h,ξ); have hφ1_nn := phi1_nn hθ hℓ hu hφ₁
  have hφ3p := phi3_pos hθ hL hℓ hu hφ₃
  have hc1_nn : 0 ≤ c₁ := by rw [saConstC1_def]; positivity
  have hc2_nn : 0 ≤ c₂ := by rw [saConstC2_def]; positivity
  obtain ⟨hpre, hrate0, hm0⟩ := saDim hw hψ₂_pos hψ₂_lt (fun j ↦ (polyStepSeq_pos hα₀ hh ξ j).le)
    (polyStepSeq_antitone hα₀.le hh hξ.1.le) hmonoT hT1 hT_le htv hratio hwin_init hwin
  have hrate1 j (hj : K₀ ≤ j) : ψ₂ * α₀ / ((j : ℝ) + h) ^ ξ ≤ 1 := by
    simpa [α, polyStepSeq_apply, mul_div_assoc'] using hrate0 j hj
  refine ⟨hpre, fun k hk ↦ (hm0 k hk).trans ?_⟩
  have hp_ub : ∏ j ∈ Ico K₀ k, (1 - ψ₂ * α j) ≤ Real.exp (-(ψ₂ * α₀ / (1 - ξ)) * (((k : ℝ) + h) ^
      (1 - ξ) - ((K₀ : ℝ) + h) ^ (1 - ξ))) := by
    simpa [α, polyStepSeq_apply, mul_div_assoc'] using prod_one_sub_poly_le hk hh hξ
      (mul_pos hψ₂_pos hα₀) fun j hj ↦ hrate1 j (mem_Ico.mp hj).1
  have hsum_eq : ∑ i ∈ Ico K₀ k, (α i) ^ 2 * ∏ j ∈ Ico (i + 1) k, (1 - ψ₂ * α j) =
      ∑ i ∈ Ico K₀ k, (α₀ ^ 2 / ((i : ℝ) + h) ^ (2 * ξ)) *
        ∏ j ∈ Ico (i + 1) k, (1 - ψ₂ * α₀ / ((j : ℝ) + h) ^ ξ) := sum_congr rfl fun i _ ↦ by
    have hih : 0 < (i : ℝ) + h := by linarith [Nat.cast_nonneg (α := ℝ) i]
    rw [mul_comm 2 ξ, Real.rpow_mul hih.le, Real.rpow_two]
    simp only [α, polyStepSeq_apply, div_pow, mul_div_assoc']
  have hs := sum_polyStep_le (K₀ := K₀) (k := k) hψ₂_pos hα₀ hh hξ hh_th fun j hj ↦
    hrate1 j (mem_Ico.mp hj).1
  rw [hsum_eq]
  exact add_le_add (mul_le_mul_of_nonneg_left hp_ub (mul_nonneg hφ1_nn hc1_nn))
    ((mul_le_mul_of_nonneg_left hs (a := 2 * φ₃ * c₂ * (T k : ℝ)) (by positivity)).trans_eq
      (by ring))

local notation "saLinLag" =>
  sa_linearStep_from_lag_bound hC hS hθ hL hℓ hu hℓ_le hu_le hg hF hMC hChain hbarF hφ₁ hφ₃
local notation "saPolLag(" K ")" =>
  sa_polyStep_from_lag_bound hC hS hθ hL hℓ hu hℓ_le hu_le hg hF hMC hChain hbarF hφ₁ hφ₃ (K₀ := K)

section Phi2Bounds
variable (hφ₂_pos : 0 < φ₂) (hφ₂ : φ₂ ≤ moreauPhi2 β θ ℓ_cs u_cs)
include hφ₂_pos hφ₂

/-- Exact `(1 - (1 - φ₂ * α₀) ^ (k - T))` constant-step SA bound from any fixed lag `T ≥ 1`. -/
theorem sa_constStep_from_lag_exact {α₀ : ℝ} {T : ℕ} (hw : AB xI(fun _ ↦ α₀) w A₂ B₂)
    (hα₀ : 0 < α₀) (hT : 1 ≤ T) (htv : P.maxTvDist μ_stat T ≤ α₀)
    (hcond : α₀ * (T : ℝ) ≤ min (φ₂ / (φ₃ * eL ^ 2)) (1 / (4 * eL))) {k : ℕ} (hk : T ≤ k) :
    m2(fun _ ↦ α₀, k) ≤ φ₁ * m2(fun _ ↦ α₀, T) * (1 - φ₂ * α₀) ^ (k - T) +
      (φ₃ * c₂ / φ₂) * α₀ * (T : ℝ) * (1 - (1 - φ₂ * α₀) ^ (k - T)) := by
  have hA : 0 < eL := zero_lt_one.trans (one_lt_effLip hF.1 hw.2.1)
  have hφ3p := phi3_pos hθ hL hℓ hu hφ₃
  have hwinT j (hj : T ≤ j) : windowStepSum (fun _ ↦ α₀) T j = α₀ * (T : ℝ) := by
    rw [windowStepSum_def, sum_const, Nat.card_Ico, Nat.sub_sub_self hj, nsmul_eq_mul, mul_comm]
  have hu0 := saUnr hw hbarF (fun _ ↦ hα₀.le) antitone_const hφ₁ hφ₂_pos hφ₃ (t := fun _ ↦ T)
    (K₀ := T) (fun _ _ ↦ hT) (fun _ hj ↦ hj) (fun _ _ ↦ htv)
    (fun j hj ↦ (hwinT j hj).trans_le (hcond.trans (min_le_right _ _))) (fun j hj ↦ by
      rw [hwinT j hj]; have := (le_div_iff₀' (mul_pos hφ3p (sq_pos_of_pos hA))).mp
        (hcond.trans (min_le_left _ _)); linarith) hk
  have hsum : ∑ i ∈ Ico T k, α₀ * windowStepSum (fun _ ↦ α₀) T i * ∏ _j ∈ Ico (i + 1) k,
      (1 - φ₂ * α₀) = ∑ i ∈ Ico T k, α₀ ^ 2 * (T : ℝ) * (1 - φ₂ * α₀) ^ (k - 1 - i) :=
    sum_congr rfl fun i hi ↦ by
      rw [hwinT i (mem_Ico.mp hi).1, prod_const, Nat.card_Ico,
        show k - (i + 1) = k - 1 - i by omega]; ring
  rw [prod_const, Nat.card_Ico, hsum, sum_constStep_geom_eq hφ₂_pos.ne' T hk] at hu0
  exact hu0.trans_eq (by ring)

/-- Constant-step fixed-lag SA bound in `c₁` and `(φ₃ * c₂ / φ₂) * α₀ * T` from any lag `T ≥ 1`. -/
theorem sa_constStep_from_lag {α₀ : ℝ} {T : ℕ} (hw : AB xI(fun _ ↦ α₀) w A₂ B₂) (hα₀ : 0 < α₀)
    (hT : 1 ≤ T) (htv : P.maxTvDist μ_stat T ≤ α₀)
    (hcond : α₀ * (T : ℝ) ≤ min (φ₂ / (φ₃ * eL ^ 2)) (1 / (4 * eL))) {k : ℕ} (hk : T ≤ k) :
    m2(fun _ ↦ α₀, k) ≤ φ₁ * c₁ * (1 - φ₂ * α₀) ^ (k - T) + (φ₃ * c₂ / φ₂) * α₀ * (T : ℝ) := by
  have hA1 := one_lt_effLip hF.1 hw.2.1; have hφ1_nn := phi1_nn hθ hℓ hu hφ₁
  have hφ3p := phi3_pos hθ hL hℓ hu hφ₃; have hφ2_le1 := phi2_le_one hbarF.1 hφ₂
  have hc2_nn : 0 ≤ c₂ := by rw [saConstC2_def]; positivity
  have hex := sa_constStep_from_lag_exact hC hS hθ hL hℓ hu hℓ_le hu_le hg hF hMC hChain hbarF hφ₁
    hφ₃ hφ₂_pos hφ₂ hw hα₀ hT htv hcond hk
  have hsum0 : ∑ _j ∈ Ico 0 T, α₀ ≤ 1 / (4 * eL) := by
    rw [sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul, mul_comm]
    exact hcond.trans (min_le_right _ _)
  have hIT := int_sq_le_c1 hC hF hChain.adapted hw (fun _ ↦ hα₀.le) xS hsum0
  have hr_nn : 0 ≤ 1 - φ₂ * α₀ := by
    have hα4 : α₀ ≤ 1 / 4 := ((le_mul_of_one_le_right hα₀.le (Nat.one_le_cast.mpr hT)).trans
      (hcond.trans (min_le_right _ _))).trans
      (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
    nlinarith
  exact hex.trans (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hIT hφ1_nn)
    (pow_nonneg hr_nn _))
    (mul_le_of_le_one_right (by positivity) (by linarith [pow_nonneg hr_nn (k - T)])))

/-- Pre-burn-in sample-path bound `(normC (x_k - x^*))^2 ≤ c₁` under `IsAdmissibleStepSeq`. -/
theorem sa_bound_preBurnIn_admissible {α : ℕ → ℝ} (hw : AB xI(α) w A₂ B₂) (hα_pos : ∀ j, 0 < α j)
    (hadm : IsAdmissibleStepSeq P μ_stat φ₂ φ₃ eL α)
    (hmix : ∀ j, kB(α) ≤ j → tM (α j) ≤ j) {k : ℕ} (hk : k ≤ kB(α)) (ω : Ω) :
    (normC (xI(α) k ω - xS)) ^ 2 ≤ c₁ :=
  (sa_main_bound_admissible hC hS hθ hL hℓ hu hℓ_le hu_le hg hF hMC hChain hw hbarF hφ₁ hφ₂_pos hφ₂
    hφ₃ hα_pos hadm hmix).1 k hk ω

/-- Pre-burn-in sample-path bound `(normC (x_k - x^*))^2 ≤ c₁` for `k < K` on `[Nontrivial Y]`. -/
theorem sa_bound_preBurnIn_literal [Nontrivial Y] {α : ℕ → ℝ} (hw : AB xI(α) w A₂ B₂)
    (hα_pos : ∀ j, 0 < α j) (hα0 : α 0 < 1 / 2) (hlit : IsLiteralStepSeq P μ_stat φ₂ φ₃ eL α)
    (hmix : ∀ j, bIn α ≤ j → tM (α j) ≤ j) {k : ℕ} (hk : k < bIn α) (ω : Ω) :
    (normC (xI(α) k ω - xS)) ^ 2 ≤ c₁ :=
  (sa_main_bound_literal hC hS hθ hL hℓ hu hℓ_le hu_le hg hF hMC hChain hw hbarF hφ₁ hφ₂_pos hφ₂ hφ₃
    hα_pos hα0 hlit hmix).1 k hk ω

/-- Constant-step SA convergence bound under clamped `max (P.mixingTime μ_stat α₀) 1`. -/
theorem sa_bound_constStep_admissible {α₀ : ℝ} (hw : AB xI(fun _ ↦ α₀) w A₂ B₂) (hα₀ : 0 < α₀)
    (hcond : α₀ * ((max (tM α₀) 1 : ℕ) : ℝ) ≤ min (φ₂ / (φ₃ * eL ^ 2)) (1 / (4 * eL))) :
    (∀ k ≤ max (tM α₀) 1, ∀ ω, (normC (xI(fun _ ↦ α₀) k ω - xS)) ^ 2 ≤ c₁) ∧
    ∀ k ≥ max (tM α₀) 1, m2(fun _ ↦ α₀, k) ≤
      φ₁ * c₁ * (1 - φ₂ * α₀) ^ (k - max (tM α₀) 1) +
      (φ₃ * c₂ / φ₂) * α₀ * ((max (tM α₀) 1 : ℕ) : ℝ) := by
  have hsum0 : ∑ _j ∈ Ico 0 (max (tM α₀) 1), α₀ ≤ 1 / (4 * eL) := by
    rw [sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul, mul_comm]
    exact hcond.trans (min_le_right _ _)
  exact ⟨fun k hk ω ↦ sq_normC_saIterate_sub_le_saConstC1 hF hw.2.1 hw.2.2.1 hw.2.2.2
    (fun _ ↦ hα₀.le) _ hsum0 hk ω,
    fun k hk ↦ sa_constStep_from_lag hC hS hθ hL hℓ hu hℓ_le hu_le hg hF hMC hChain hbarF hφ₁ hφ₃
      hφ₂_pos hφ₂ hw hα₀ (le_max_right _ _) ((P.maxTvDist_antitone hMC.1 hMC.2.2.1
        (le_max_left _ _)).trans (hMC.maxTvDist_mixingTime_le hα₀)) hcond hk⟩

/-- Literal constant-step SA convergence bound (`k ≥ t_α`) on `[Nontrivial Y]`. -/
theorem sa_bound_constStep_literal [Nontrivial Y] {α₀ : ℝ} (hw : AB xI(fun _ ↦ α₀) w A₂ B₂)
    (hα₀ : 0 < α₀) (hα_lt : α₀ < 1 / 2)
    (hcond : α₀ * (tM α₀ : ℝ) ≤ min (φ₂ / (φ₃ * eL ^ 2)) (1 / (4 * eL))) :
    (∀ k ≤ tM α₀, ∀ ω, (normC (xI(fun _ ↦ α₀) k ω - xS)) ^ 2 ≤ c₁) ∧ ∀ k ≥ tM α₀,
      m2(fun _ ↦ α₀, k) ≤
        φ₁ * c₁ * (1 - φ₂ * α₀) ^ (k - tM α₀) + (φ₃ * c₂ / φ₂) * α₀ * (tM α₀ : ℝ) := by
  have ht1 := hMC.one_le_mixingTime hα₀ hα_lt
  have h := sa_bound_constStep_admissible hC hS hθ hL hℓ hu hℓ_le hu_le hg hF hMC hChain hbarF hφ₁
    hφ₃ hφ₂_pos hφ₂ hw hα₀ (by rwa [max_eq_left ht1])
  rwa [max_eq_left ht1] at h

/-- Linear diminishing-step SA bounds under `IsAdmissibleStepSeq` (clamped lag `max t_k 1`). -/
theorem sa_bound_linearStep_admissible {α₀ h : ℝ} (hw : AB xI(αL(α₀,h)) w A₂ B₂) (hα₀ : 0 < α₀)
    (hh : 1 ≤ h) (hadm : IsAdmissibleStepSeq P μ_stat φ₂ φ₃ eL αL(α₀,h))
    (hratio : ∀ j, kB(αL(α₀,h)) ≤ j → αL(α₀,h) (j - max (tM (αL(α₀,h) j)) 1) ≤ 2 * αL(α₀,h) j)
    (hmix : ∀ j, kB(αL(α₀,h)) ≤ j → tM (αL(α₀,h) j) ≤ j) :
    (∀ k ≤ kB(αL(α₀,h)), ∀ ω, (normC (xI(αL(α₀,h)) k ω - xS)) ^ 2 ≤ c₁) ∧
    (α₀ < 1 / φ₂ → ∀ k ≥ kB(αL(α₀,h)), m2(αL(α₀,h), k) ≤ linB(kB(αL(α₀,h)), h, k, φ₂ * α₀) +
      (8 * α₀ ^ 2 * φ₃ * c₂ / (1 - φ₂ * α₀)) *
        (((max (tM (αL(α₀,h) k)) 1 : ℕ) : ℝ) / ((k : ℝ) + h) ^ (φ₂ * α₀))) ∧
    (α₀ = 1 / φ₂ → ∀ k ≥ kB(αL(α₀,h)), m2(αL(α₀,h), k) ≤
      φ₁ * c₁ * (((kB(αL(α₀,h)) : ℝ) + h) / ((k : ℝ) + h)) + 8 * α₀ ^ 2 * φ₃ * c₂ *
        (((max (tM (αL(α₀,h) k)) 1 : ℕ) : ℝ) * Real.log ((k : ℝ) + h) / ((k : ℝ) + h))) ∧
    (1 / φ₂ < α₀ → ∀ k ≥ kB(αL(α₀,h)), m2(αL(α₀,h), k) ≤ linB(kB(αL(α₀,h)), h, k, φ₂ * α₀) +
      (8 * Real.exp 1 * α₀ ^ 2 * φ₃ * c₂ / (φ₂ * α₀ - 1)) *
        (((max (tM (αL(α₀,h) k)) 1 : ℕ) : ℝ) / ((k : ℝ) + h))) := by
  have hpos := polyStepSeq_pos hα₀ (zero_lt_one.trans_le hh) 1
  simpa only [Nat.cast_max, Nat.cast_one] using sa_lin_unpack hφ₂_pos (saLinLag hw hφ₂_pos
    (by linarith) hα₀ hh
    (fun _ j hij ↦ max_le_max_right 1 (hMC.mixingTime_antitone_on (hpos j) (hadm.2.1 hij)))
    (fun _ _ ↦ le_max_right _ _) (fun j hj ↦ max_le (hmix j hj) (le_trans (le_max_right _ _) hj))
    (fun j _ ↦ (P.maxTvDist_antitone hMC.1 hMC.2.2.1 (le_max_left _ _)).trans
      (hMC.maxTvDist_mixingTime_le (hpos j))) hratio (admissible_burnIn_init_sum hMC hpos hadm hmix)
    fun j hj ↦ win_phi2 (phi3_pos hθ hL hℓ hu hφ₃) (zero_lt_one.trans (one_lt_effLip hF.1 hw.2.1))
      hφ₂ (hadm.2.2 j (hmix j hj)))

/-- Literal linear diminishing-step SA bounds on `[Nontrivial Y]`. -/
theorem sa_bound_linearStep_literal [Nontrivial Y] {α₀ h : ℝ} (hw : AB xI(αL(α₀,h)) w A₂ B₂)
    (hα₀ : 0 < α₀) (hh : 1 ≤ h) (hα0 : αL(α₀,h) 0 < 1 / 2)
    (hlit : IsLiteralStepSeq P μ_stat φ₂ φ₃ eL αL(α₀,h))
    (hratio : ∀ j, bIn αL(α₀,h) ≤ j → αL(α₀,h) (j - tM (αL(α₀,h) j)) ≤ 2 * αL(α₀,h) j)
    (hmix : ∀ j, bIn αL(α₀,h) ≤ j → tM (αL(α₀,h) j) ≤ j) :
    (∀ k < bIn αL(α₀,h), ∀ ω, (normC (xI(αL(α₀,h)) k ω - xS)) ^ 2 ≤ c₁) ∧
    (α₀ < 1 / φ₂ → ∀ k ≥ bIn αL(α₀,h), m2(αL(α₀,h), k) ≤ linB(bIn αL(α₀,h), h, k, φ₂ * α₀) +
      (8 * α₀ ^ 2 * φ₃ * c₂ / (1 - φ₂ * α₀)) *
        ((tM (αL(α₀,h) k) : ℝ) / ((k : ℝ) + h) ^ (φ₂ * α₀))) ∧
    (α₀ = 1 / φ₂ → ∀ k ≥ bIn αL(α₀,h), m2(αL(α₀,h), k) ≤
      φ₁ * c₁ * (((bIn αL(α₀,h) : ℝ) + h) / ((k : ℝ) + h)) + 8 * α₀ ^ 2 * φ₃ * c₂ *
        ((tM (αL(α₀,h) k) : ℝ) * Real.log ((k : ℝ) + h) / ((k : ℝ) + h))) ∧
    (1 / φ₂ < α₀ → ∀ k ≥ bIn αL(α₀,h), m2(αL(α₀,h), k) ≤ linB(bIn αL(α₀,h), h, k, φ₂ * α₀) +
      (8 * Real.exp 1 * α₀ ^ 2 * φ₃ * c₂ / (φ₂ * α₀ - 1)) *
        ((tM (αL(α₀,h) k) : ℝ) / ((k : ℝ) + h))) := by
  have hpos := polyStepSeq_pos hα₀ (zero_lt_one.trans_le hh) 1
  have hm := sa_lin_unpack hφ₂_pos (saLinLag hw hφ₂_pos (by linarith) hα₀ hh
    (fun _ j hij ↦ hMC.mixingTime_antitone_on (hpos j) (hlit.2.1 hij))
    (fun j _ ↦ hMC.one_le_mixingTime (hpos j) ((hlit.2.1 (Nat.zero_le j)).trans_lt hα0))
    hmix (fun j _ ↦ hMC.maxTvDist_mixingTime_le (hpos j)) hratio
    (literal_burnIn_init_sum hMC hpos hα0 hlit hmix) fun j hj ↦ win_phi2 (phi3_pos hθ hL hℓ hu hφ₃)
      (zero_lt_one.trans (one_lt_effLip hF.1 hw.2.1)) hφ₂ (hlit.2.2 j (hmix j hj)))
  exact ⟨fun k hk ω ↦ hm.1 k hk.le ω, hm.2⟩

/-- Polynomial diminishing-step SA bound under `IsAdmissibleStepSeq` (clamped lag `max t_k 1`). -/
theorem sa_bound_polyStep_admissible {α₀ h ξ : ℝ} (hw : AB xI(αP(α₀,h,ξ)) w A₂ B₂)
    (hα₀ : 0 < α₀) (hh : 0 < h) (hξ : ξ ∈ Set.Ioo 0 1)
    (hh_th : (2 * ξ / (φ₂ * α₀)) ^ (1 / (1 - ξ)) ≤ h)
    (hadm : IsAdmissibleStepSeq P μ_stat φ₂ φ₃ eL αP(α₀,h,ξ))
    (hratio : ∀ j, kB(αP(α₀,h,ξ)) ≤ j →
      αP(α₀,h,ξ) (j - max (tM (αP(α₀,h,ξ) j)) 1) ≤ 2 * αP(α₀,h,ξ) j)
    (hmix : ∀ j, kB(αP(α₀,h,ξ)) ≤ j → tM (αP(α₀,h,ξ) j) ≤ j) :
    (∀ k ≤ kB(αP(α₀,h,ξ)), ∀ ω, (normC (xI(αP(α₀,h,ξ)) k ω - xS)) ^ 2 ≤ c₁) ∧
    ∀ k ≥ kB(αP(α₀,h,ξ)), m2(αP(α₀,h,ξ), k) ≤
      polB(kB(αP(α₀,h,ξ)), h, ξ, k, φ₂ * α₀) +
      (4 * φ₃ * c₂ * α₀ / φ₂) * (((max (tM (αP(α₀,h,ξ) k)) 1 : ℕ) : ℝ) / ((k : ℝ) + h) ^ ξ) := by
  have hpos := polyStepSeq_pos hα₀ hh ξ
  simpa only [Nat.cast_max, Nat.cast_one] using saPolLag(kB(αP(α₀,h,ξ))) hw hφ₂_pos (by linarith)
    hα₀ hh hξ hh_th
    (fun _ j hij ↦ max_le_max_right 1 (hMC.mixingTime_antitone_on (hpos j) (hadm.2.1 hij)))
    (fun _ _ ↦ le_max_right _ _) (fun j hj ↦ max_le (hmix j hj) (le_trans (le_max_right _ _) hj))
    (fun j _ ↦ (P.maxTvDist_antitone hMC.1 hMC.2.2.1 (le_max_left _ _)).trans
      (hMC.maxTvDist_mixingTime_le (hpos j))) hratio (admissible_burnIn_init_sum hMC hpos hadm hmix)
    fun j hj ↦ win_phi2 (phi3_pos hθ hL hℓ hu hφ₃) (zero_lt_one.trans (one_lt_effLip hF.1 hw.2.1))
      hφ₂ (hadm.2.2 j (hmix j hj))

/-- Literal polynomial diminishing-step SA bound on `[Nontrivial Y]`. -/
theorem sa_bound_polyStep_literal [Nontrivial Y] {α₀ h ξ : ℝ} (hw : AB xI(αP(α₀,h,ξ)) w A₂ B₂)
    (hα₀ : 0 < α₀) (hh : 0 < h) (hξ : ξ ∈ Set.Ioo 0 1)
    (hh_th : (2 * ξ / (φ₂ * α₀)) ^ (1 / (1 - ξ)) ≤ h) (hα0 : αP(α₀,h,ξ) 0 < 1 / 2)
    (hlit : IsLiteralStepSeq P μ_stat φ₂ φ₃ eL αP(α₀,h,ξ))
    (hratio : ∀ j, bIn αP(α₀,h,ξ) ≤ j →
      αP(α₀,h,ξ) (j - tM (αP(α₀,h,ξ) j)) ≤ 2 * αP(α₀,h,ξ) j)
    (hmix : ∀ j, bIn αP(α₀,h,ξ) ≤ j → tM (αP(α₀,h,ξ) j) ≤ j) :
    (∀ k < bIn αP(α₀,h,ξ), ∀ ω, (normC (xI(αP(α₀,h,ξ)) k ω - xS)) ^ 2 ≤ c₁) ∧
    ∀ k ≥ bIn αP(α₀,h,ξ), m2(αP(α₀,h,ξ), k) ≤
      polB(bIn αP(α₀,h,ξ), h, ξ, k, φ₂ * α₀) +
      (4 * φ₃ * c₂ * α₀ / φ₂) * ((tM (αP(α₀,h,ξ) k) : ℝ) / ((k : ℝ) + h) ^ ξ) := by
  have hpos := polyStepSeq_pos hα₀ hh ξ
  have hm := saPolLag(bIn αP(α₀,h,ξ)) hw hφ₂_pos (by linarith) hα₀ hh hξ hh_th
    (fun _ j hij ↦ hMC.mixingTime_antitone_on (hpos j) (hlit.2.1 hij))
    (fun j _ ↦ hMC.one_le_mixingTime (hpos j) ((hlit.2.1 (Nat.zero_le j)).trans_lt hα0))
    hmix (fun j _ ↦ hMC.maxTvDist_mixingTime_le (hpos j)) hratio
    (literal_burnIn_init_sum hMC hpos hα0 hlit hmix) fun j hj ↦ win_phi2 (phi3_pos hθ hL hℓ hu hφ₃)
      (zero_lt_one.trans (one_lt_effLip hF.1 hw.2.1)) hφ₂ (hlit.2.2 j (hmix j hj))
  exact ⟨fun k hk ω ↦ hm.1 k hk.le ω, hm.2⟩

/-- End-to-end constant-step threshold and finite-sample convergence on `[Nontrivial Y]`. -/
theorem sa_convergence_constStep [Nontrivial Y] (hA₂ : 0 ≤ A₂) :
    ∃ α_bar ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ α₀ ∈ Set.Ioo 0 α_bar, AB xI(fun _ ↦ α₀) w A₂ B₂ →
      (∀ k ≤ tM α₀, ∀ ω, (normC (xI(fun _ ↦ α₀) k ω - xS)) ^ 2 ≤ c₁) ∧ ∀ k ≥ tM α₀,
        m2(fun _ ↦ α₀, k) ≤
          φ₁ * c₁ * (1 - φ₂ * α₀) ^ (k - tM α₀) + (φ₃ * c₂ / φ₂) * α₀ * (tM α₀ : ℝ) := by
  obtain ⟨α_b, hα_b, hth⟩ := hMC.exists_constStep_threshold hφ₂_pos (phi3_pos hθ hL hℓ hu hφ₃)
    (zero_lt_one.trans (one_lt_effLip hF.1 hA₂))
  refine ⟨min α_b (1 / 4), ⟨lt_min hα_b.1 (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num)⟩, fun α₀ hα₀ hw ↦ ?_⟩
  have hα_lt : α₀ < 1 / 2 := hα₀.2.trans_le ((min_le_right _ _).trans (by norm_num))
  have hcond := (hth α₀ ⟨hα₀.1, hα₀.2.trans_le (min_le_left _ _)⟩).1
  rw [max_eq_left (hMC.one_le_mixingTime hα₀.1 hα_lt)] at hcond
  exact sa_bound_constStep_literal hC hS hθ hL hℓ hu hℓ_le hu_le hg hF hMC hChain hbarF hφ₁ hφ₃
    hφ₂_pos hφ₂ hw hα₀.1 hα_lt hcond

/-- End-to-end linear diminishing-step threshold and convergence on `[Nontrivial Y]`. -/
theorem sa_convergence_linearStep [Nontrivial Y] (hA₂ : 0 ≤ A₂) {α₀ : ℝ} (hα₀ : 0 < α₀) :
    ∃ h_bar ≥ (1 : ℝ), ∀ h ≥ h_bar, ∃ K₀ ≥ 1, AB xI(αL(α₀,h)) w A₂ B₂ →
      (∀ k ≤ K₀, ∀ ω, (normC (xI(αL(α₀,h)) k ω - xS)) ^ 2 ≤ c₁) ∧
      (α₀ < 1 / φ₂ → ∀ k ≥ K₀, m2(αL(α₀,h), k) ≤ linB(K₀, h, k, φ₂ * α₀) +
        (8 * α₀ ^ 2 * φ₃ * c₂ / (1 - φ₂ * α₀)) *
          ((tM (αL(α₀,h) k) : ℝ) / ((k : ℝ) + h) ^ (φ₂ * α₀))) ∧
      (α₀ = 1 / φ₂ → ∀ k ≥ K₀, m2(αL(α₀,h), k) ≤ φ₁ * c₁ * (((K₀ : ℝ) + h) / ((k : ℝ) + h)) +
        8 * α₀ ^ 2 * φ₃ * c₂ * ((tM (αL(α₀,h) k) : ℝ) * Real.log ((k : ℝ) + h) / ((k : ℝ) + h))) ∧
      (1 / φ₂ < α₀ → ∀ k ≥ K₀, m2(αL(α₀,h), k) ≤ linB(K₀, h, k, φ₂ * α₀) +
        (8 * Real.exp 1 * α₀ ^ 2 * φ₃ * c₂ / (φ₂ * α₀ - 1)) *
          ((tM (αL(α₀,h) k) : ℝ) / ((k : ℝ) + h))) := by
  have hA : 0 < eL := zero_lt_one.trans (one_lt_effLip hF.1 hA₂)
  have hφ3p := phi3_pos hθ hL hℓ hu hφ₃
  obtain ⟨h_b, hh_b1, hth⟩ := exists_polyStep_lag_threshold hMC
    (show 0 < min (φ₂ / (φ₃ * eL ^ 2)) (1 / (4 * eL)) by positivity) hα₀ zero_lt_one le_rfl 0
  refine ⟨h_b, hh_b1, fun h hh ↦ ?_⟩
  have hh1 := le_trans hh_b1 hh; have hh0 := zero_lt_one.trans_le hh1
  obtain ⟨hα0_lt, K₀, hK₀1, hinit, hpost⟩ := hth h hh; refine ⟨K₀, hK₀1, fun hw ↦ ?_⟩
  have hpos := polyStepSeq_pos hα₀ hh0 1; have hanti := polyStepSeq_antitone hα₀.le hh0 zero_le_one
  have ht1 j := hMC.one_le_mixingTime (hpos j) ((hanti (Nat.zero_le j)).trans_lt hα0_lt)
  exact sa_lin_unpack hφ₂_pos (saLinLag hw hφ₂_pos (by linarith) hα₀ hh1
    (fun _ j hij ↦ hMC.mixingTime_antitone_on (hpos j) (hanti hij)) (fun j _ ↦ ht1 j)
    (fun j hj ↦ by have := (hpost j hj).1; omega)
    (fun j _ ↦ hMC.maxTvDist_mixingTime_le (hpos j))
    (fun j hj ↦ by have hp := (hpost j hj).2.1; rwa [Nat.add_zero, max_eq_left (ht1 j)] at hp)
    (hinit.trans (min_le_right _ _)) fun j hj ↦ win_phi2 hφ3p hA hφ₂
      (by have hwj := (hpost j hj).2.2; rwa [Nat.add_zero, max_eq_left (ht1 j)] at hwj))

/-- End-to-end polynomial diminishing-step threshold and convergence on `[Nontrivial Y]`. -/
theorem sa_convergence_polyStep [Nontrivial Y] (hA₂ : 0 ≤ A₂) {α₀ ξ : ℝ} (hα₀ : 0 < α₀)
    (hξ : ξ ∈ Set.Ioo 0 1) : ∃ h_bar ≥ (2 * ξ / (φ₂ * α₀)) ^ (1 / (1 - ξ)), ∀ h ≥ h_bar, ∃ K₀ ≥ 1,
      AB xI(αP(α₀,h,ξ)) w A₂ B₂ →
      (∀ k ≤ K₀, ∀ ω, (normC (xI(αP(α₀,h,ξ)) k ω - xS)) ^ 2 ≤ c₁) ∧ ∀ k ≥ K₀,
        m2(αP(α₀,h,ξ), k) ≤ polB(K₀, h, ξ, k, φ₂ * α₀) + (4 * φ₃ * c₂ * α₀ / φ₂) *
          ((tM (αP(α₀,h,ξ) k) : ℝ) / ((k : ℝ) + h) ^ ξ) := by
  have hA : 0 < eL := zero_lt_one.trans (one_lt_effLip hF.1 hA₂)
  have hφ3p := phi3_pos hθ hL hℓ hu hφ₃
  obtain ⟨h_b, hh_b1, hth⟩ := exists_polyStep_lag_threshold hMC
    (show 0 < min (φ₂ / (φ₃ * eL ^ 2)) (1 / (4 * eL)) by positivity) hα₀ hξ.1 hξ.2.le 0
  refine ⟨max h_b ((2 * ξ / (φ₂ * α₀)) ^ (1 / (1 - ξ))), le_max_right _ _, fun h hh ↦ ?_⟩
  have hh_ge := le_trans (le_max_left _ _) hh; have hh_th := le_trans (le_max_right _ _) hh
  have hh0 := zero_lt_one.trans_le (le_trans hh_b1 hh_ge)
  obtain ⟨hα0_lt, K₀, hK₀1, hinit, hpost⟩ := hth h hh_ge; refine ⟨K₀, hK₀1, fun hw ↦ ?_⟩
  have hpos := polyStepSeq_pos hα₀ hh0 ξ; have hanti := polyStepSeq_antitone hα₀.le hh0 hξ.1.le
  have ht1 j := hMC.one_le_mixingTime (hpos j) ((hanti (Nat.zero_le j)).trans_lt hα0_lt)
  exact saPolLag(K₀) hw hφ₂_pos (by linarith) hα₀ hh0 hξ hh_th
    (fun _ j hij ↦ hMC.mixingTime_antitone_on (hpos j) (hanti hij))
    (fun j _ ↦ ht1 j) (fun j hj ↦ by have := (hpost j hj).1; omega)
    (fun j _ ↦ hMC.maxTvDist_mixingTime_le (hpos j))
    (fun j hj ↦ by have hp := (hpost j hj).2.1; rwa [Nat.add_zero, max_eq_left (ht1 j)] at hp)
    (hinit.trans (min_le_right _ _)) fun j hj ↦ win_phi2 hφ3p hA hφ₂
      (by have hwj := (hpost j hj).2.2; rwa [Nat.add_zero, max_eq_left (ht1 j)] at hwj)

end Phi2Bounds
end ConvergenceBounds


/-! ### 3. General Constant-Step Sample Complexity and Jensen Reduction -/

/-- Closed-form polynomial/logarithmic sample-complexity constant in `(z₀, τ₂, L, 1 / α_max)`. -/
noncomputable def sampleComplexityConst (z₀ τ₂ L α_max : ℝ) : ℝ :=
  32 * L * (1 + 1 / τ₂) * (Real.log (16 * L * (τ₂ + 1)) + 4) * (1 / α_max) *
    (Real.log (2 * (z₀ + 1)) + 2) + 4 / τ₂

/-- Unfolding formula for `sampleComplexityConst`. -/
theorem sampleComplexityConst_def (z₀ τ₂ L α_max : ℝ) : sampleComplexityConst z₀ τ₂ L α_max =
    32 * L * (1 + 1 / τ₂) * (Real.log (16 * L * (τ₂ + 1)) + 4) * (1 / α_max) *
      (Real.log (2 * (z₀ + 1)) + 2) + 4 / τ₂ := rfl

/-- Strict positivity of `sampleComplexityConst` under `0 < τ₂`, `0 ≤ z₀`, `1 ≤ L`, `0 < α_max`. -/
theorem sampleComplexityConst_pos {z₀ τ₂ L α_max : ℝ} (hτ₂ : 0 < τ₂) (hz₀ : 0 ≤ z₀) (hL : 1 ≤ L)
    (hα0 : 0 < α_max) : 0 < sampleComplexityConst z₀ τ₂ L α_max := by
  rw [sampleComplexityConst_def]; have hL0 := zero_lt_one.trans_le hL
  have hl1 : 0 < Real.log (16 * L * (τ₂ + 1)) + 4 := by
    linarith [Real.log_nonneg (show 1 ≤ 16 * L * (τ₂ + 1) by nlinarith)]
  have hl2 : 0 < Real.log (2 * (z₀ + 1)) + 2 := by
    linarith [Real.log_nonneg (show 1 ≤ 2 * (z₀ + 1) by linarith)]
  positivity

/-- Explicit sample-complexity bound with closed-form `sampleComplexityConst z₀ τ₂ L α_max`. -/
theorem exists_sampleComplexity_explicit {z : ℝ → ℕ → ℝ} {t_α : ℝ → ℕ} {z₀ τ₁ τ₂ L α_max : ℝ}
    (hτ₁0 : 0 < τ₁) (hτ₁1 : τ₁ ≤ 1) (hτ₂ : 0 < τ₂) (hz₀ : 0 ≤ z₀) (hL : 1 ≤ L) (hα0 : 0 < α_max)
    (hα_half : α_max ≤ 1 / 2)
    (hz_bd : ∀ α ∈ Set.Ioo 0 α_max, ∀ k ≥ t_α α,
      z α k ≤ z₀ * (1 - τ₁ * α) ^ (k - t_α α) + τ₂ * α * (t_α α : ℝ))
    (ht_bd : ∀ α ∈ Set.Ioo 0 α_max, (t_α α : ℝ) ≤ L * (Real.log (1 / α) + 1))
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (1 / 2)) : ∃ α ∈ Set.Ioo 0 α_max, ∃ K : ℕ, t_α α ≤ K ∧
      (K : ℝ) ≤ sampleComplexityConst z₀ τ₂ L α_max * (τ₂ / τ₁) * (Real.log (1 / ε)) ^ 2 / ε ^ 2 ∧
      ∀ k ≥ K, z α k ≤ ε ^ 2 := by
  rcases hε with ⟨hε0, hε_half⟩; have hL0 := zero_lt_one.trans_le hL; set Λ : ℝ := Real.log (1 / ε)
  have hΛ_eq : Λ = -Real.log ε := by dsimp [Λ]; rw [one_div, Real.log_inv]
  have hΛ_pos : 1 / 2 < Λ := (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) < Real.log 2).trans_le
    (Real.log_le_log zero_lt_two ((lt_one_div zero_lt_two hε0).mpr hε_half).le)
  set R : ℝ := Real.log (16 * L * (τ₂ + 1)) + 4; set W : ℝ := 2 / α_max
  have hR_ge4 : 4 ≤ R := by
    dsimp [R]; linarith [Real.log_nonneg (show 1 ≤ 16 * L * (τ₂ + 1) by nlinarith)]
  have hW_ge4 : 4 ≤ W := (le_div_iff₀ hα0).mpr (by linarith)
  set D : ℝ := 8 * L * (τ₂ + 1) * R * W; have hD_pos : 0 < D := by dsimp [D]; positivity
  set α : ℝ := ε ^ 2 / (D * Λ); have hα_pos : 0 < α := by positivity
  have hα_lt_max : α < α_max := (div_lt_iff₀ (mul_pos hD_pos (by linarith))).mpr (by
    rw [show α_max * (D * Λ) = (8 * L * (τ₂ + 1) * R) * (2 * Λ) by
      dsimp [D, W]; field_simp [hα0.ne']]
    have : 1 ≤ L * (τ₂ + 1) := by nlinarith
    have h8 : 2 ≤ 8 * L * (τ₂ + 1) * R := by nlinarith
    nlinarith)
  have ht_le : (t_α α : ℝ) ≤ 4 * L * R * W * Λ := by
    have hl1 : Real.log (8 * L * (τ₂ + 1)) ≤ R - 4 := by
      dsimp [R]; linarith [Real.log_le_log (by positivity)
        (show 8 * L * (τ₂ + 1) ≤ 16 * L * (τ₂ + 1) by nlinarith)]
    have hlogD : Real.log D ≤ 2 * R * W - 4 := by
      dsimp [D]; rw [Real.log_mul (by positivity) (by linarith : W ≠ 0),
        Real.log_mul (by positivity) (by linarith : R ≠ 0)]
      nlinarith [Real.log_le_sub_one_of_pos (by linarith : 0 < R),
        Real.log_le_sub_one_of_pos (by linarith : 0 < W)]
    have h1 : Real.log (1 / α) = 2 * Λ + Real.log D + Real.log Λ := by
      dsimp [α]; rw [one_div_div, Real.log_div (mul_pos hD_pos (by linarith)).ne'
        (sq_pos_of_pos hε0).ne', Real.log_mul hD_pos.ne' (by linarith : Λ ≠ 0), Real.log_pow,
        Nat.cast_ofNat, hΛ_eq]; ring
    have hRW : 16 ≤ R * W := by nlinarith
    have hlog_α : Real.log (1 / α) + 1 ≤ 4 * R * W * Λ := by
      nlinarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Λ)]
    exact (ht_bd α ⟨hα_pos, hα_lt_max⟩).trans ((mul_le_mul_of_nonneg_left hlog_α hL0.le).trans_eq
      (by ring))
  have hvar : τ₂ * α * (t_α α : ℝ) ≤ ε ^ 2 / 2 := (mul_le_mul (mul_le_mul_of_nonneg_right
    (by linarith : τ₂ ≤ τ₂ + 1) hα_pos.le) ht_le (Nat.cast_nonneg _) (by positivity)).trans_eq (by
      dsimp [α, D]; field_simp [hL0.ne', (by positivity : τ₂ + 1 ≠ 0), (by linarith : R ≠ 0),
        (by linarith : W ≠ 0), (by linarith : Λ ≠ 0)]; ring)
  set N_r : ℝ := (Real.log (2 * (z₀ + 1)) + 2 * Λ) / (τ₁ * α)
  have hZ0 : 0 ≤ Real.log (2 * (z₀ + 1)) := Real.log_nonneg (by linarith)
  have hNr_pos : 0 < N_r := div_pos (by linarith) (mul_pos hτ₁0 hα_pos)
  set K : ℕ := t_α α + ⌈N_r⌉₊
  refine ⟨α, ⟨hα_pos, hα_lt_max⟩, K, Nat.le_add_right _ _, ?_, fun k hk ↦ ?_⟩
  · set Q : ℝ := (τ₂ / τ₁) * Λ ^ 2 / ε ^ 2; set C₀ : ℝ := 32 * L * (1 + 1 / τ₂) * R * (1 / α_max)
    have h1Λ : 1 ≤ 4 * Λ ^ 2 / ε ^ 2 := (one_le_div (sq_pos_of_pos hε0)).mpr (by nlinarith)
    have h1τ : 1 ≤ 1 / τ₁ := (one_le_div hτ₁0).mpr hτ₁1
    have ht_Q : (t_α α : ℝ) ≤ C₀ * Q := by
      have h1_r : 1 ≤ (1 / τ₁) * (2 * Λ / ε ^ 2) := (by norm_num : (1 : ℝ) ≤ 1 * 1).trans
        (mul_le_mul h1τ ((one_le_div (sq_pos_of_pos hε0)).mpr (by nlinarith)) zero_le_one
          (by positivity))
      have heq : 4 * L * R * W * Λ * ((1 / τ₁) * (2 * Λ / ε ^ 2)) =
          16 * L * (1 / τ₂) * R * (1 / α_max) * Q := by dsimp [W, Q]; field_simp [hτ₂.ne']; ring
      have h16 : 16 * L * (1 / τ₂) * R * (1 / α_max) ≤ C₀ := by
        dsimp [C₀]; gcongr
        · norm_num
        · linarith [one_div_pos.mpr hτ₂]
      exact (ht_le.trans (le_mul_of_one_le_right (by positivity) h1_r)).trans
        (heq ▸ mul_le_mul_of_nonneg_right h16 (by dsimp [Q]; positivity))
    have hNr_Q : N_r ≤ (C₀ * (Real.log (2 * (z₀ + 1)) + 1)) * Q := by
      have hnum : Real.log (2 * (z₀ + 1)) + 2 * Λ ≤ 2 * (Real.log (2 * (z₀ + 1)) + 1) * Λ := by
        nlinarith
      rw [show N_r = (Real.log (2 * (z₀ + 1)) + 2 * Λ) * D * Λ / (τ₁ * ε ^ 2) by
        dsimp [N_r, α]; field_simp [hτ₁0.ne', hε0.ne', hD_pos.ne', (by linarith : Λ ≠ 0)]]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnum
        hD_pos.le) (by linarith)) (by positivity)).trans_eq (by
          dsimp [C₀, Q, D, W]; field_simp [hτ₁0.ne', hτ₂.ne', hε0.ne', hα0.ne']; ring)
    have h1_Q : (1 : ℝ) ≤ (4 / τ₂) * Q := (by norm_num : (1 : ℝ) ≤ 1 * 1).trans ((mul_le_mul h1τ
      h1Λ zero_le_one (by positivity)).trans_eq
        (by dsimp [Q]; field_simp [hτ₁0.ne', hτ₂.ne', hε0.ne']))
    have hK_le : (K : ℝ) ≤ (t_α α : ℝ) + N_r + 1 := by
      rw [show (K : ℝ) = (t_α α : ℝ) + (⌈N_r⌉₊ : ℝ) by dsimp [K]; push_cast; rfl]
      linarith [(Nat.ceil_lt_add_one hNr_pos.le).le]
    exact (hK_le.trans (add_le_add (add_le_add ht_Q hNr_Q) h1_Q)).trans_eq
      (by rw [sampleComplexityConst_def]; dsimp [C₀, Q, R]; ring)
  · have hk_t := le_trans (Nat.le_add_right (t_α α) ⌈N_r⌉₊) hk
    have hk_sub : ⌈N_r⌉₊ ≤ k - t_α α := by dsimp [K] at hk; omega
    have hr_nn : 0 ≤ 1 - τ₁ * α := by
      linarith [mul_le_mul hτ₁1 (hα_lt_max.trans_le hα_half).le hα_pos.le zero_le_one]
    have hpow : (1 - τ₁ * α) ^ (k - t_α α) ≤ Real.exp (-(τ₁ * α * ((k - t_α α : ℕ) : ℝ))) :=
      (pow_le_pow_left₀ hr_nn (b := Real.exp (-(τ₁ * α)))
        (by linarith [Real.add_one_le_exp (-(τ₁ * α))]) (k - t_α α)).trans_eq
        (by rw [← Real.exp_nat_mul]; congr 1; ring)
    have hN_le : Real.log (2 * (z₀ + 1)) + 2 * Λ ≤ τ₁ * α * ((k - t_α α : ℕ) : ℝ) := by
      linarith [(div_le_iff₀ (mul_pos hτ₁0 hα_pos)).mp
        ((Nat.le_ceil N_r).trans (Nat.cast_le.mpr hk_sub))]
    have hexp : Real.exp (-(τ₁ * α * ((k - t_α α : ℕ) : ℝ))) ≤ (ε ^ 2 / 2) / (z₀ + 1) :=
      (Real.exp_le_exp.mpr (neg_le_neg hN_le)).trans_eq (by
        rw [show -(Real.log (2 * (z₀ + 1)) + 2 * Λ) = Real.log ((ε ^ 2 / 2) / (z₀ + 1)) by
          rw [Real.log_div (by positivity) (by positivity), Real.log_div (sq_pos_of_pos hε0).ne'
            two_ne_zero, Real.log_pow, Nat.cast_ofNat, Real.log_mul two_ne_zero (by positivity),
            hΛ_eq]; ring, Real.exp_log (by positivity)])
    have hbias : z₀ * (1 - τ₁ * α) ^ (k - t_α α) ≤ ε ^ 2 / 2 :=
      ((mul_le_mul_of_nonneg_left (hpow.trans hexp) hz₀).trans_eq
        (by ring : z₀ * ((ε ^ 2 / 2) / (z₀ + 1)) = (ε ^ 2 / 2) * (z₀ / (z₀ + 1)))).trans
        (mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith)))
    linarith [hz_bd α ⟨hα_pos, hα_lt_max⟩ k hk_t]

/-- Existential sample-complexity bound (`∃ C > 0` independent of `ε`) for constant steps. -/
theorem exists_sampleComplexity {z : ℝ → ℕ → ℝ} {t_α : ℝ → ℕ} {z₀ τ₁ τ₂ L α_max : ℝ}
    (hτ₁0 : 0 < τ₁) (hτ₁1 : τ₁ ≤ 1) (hτ₂ : 0 < τ₂) (hz₀ : 0 ≤ z₀) (hL : 1 ≤ L) (hα0 : 0 < α_max)
    (hα_half : α_max ≤ 1 / 2)
    (hz_bd : ∀ α ∈ Set.Ioo 0 α_max, ∀ k ≥ t_α α,
      z α k ≤ z₀ * (1 - τ₁ * α) ^ (k - t_α α) + τ₂ * α * (t_α α : ℝ))
    (ht_bd : ∀ α ∈ Set.Ioo 0 α_max, (t_α α : ℝ) ≤ L * (Real.log (1 / α) + 1)) :
    ∃ C > 0, ∀ ε ∈ Set.Ioo 0 (1 / 2), ∃ α ∈ Set.Ioo 0 α_max, ∃ K : ℕ, t_α α ≤ K ∧
      (K : ℝ) ≤ C * (τ₂ / τ₁) * (Real.log (1 / ε)) ^ 2 / ε ^ 2 ∧ ∀ k ≥ K, z α k ≤ ε ^ 2 :=
  ⟨sampleComplexityConst z₀ τ₂ L α_max, sampleComplexityConst_pos hτ₂ hz₀ hL hα0,
    fun _ hε ↦ exists_sampleComplexity_explicit hτ₁0 hτ₁1 hτ₂ hz₀ hL hα0 hα_half hz_bd ht_bd hε⟩

/-- Jensen/Cauchy–Schwarz reduction from `∫ (normC (X ω))^2 ≤ ε^2` to `∫ normC (X ω) ≤ ε`. -/
theorem integral_seminorm_le_of_sq_le {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (normC : Seminorm ℝ (EuclideanSpace ℝ ι)) {X : Ω → EuclideanSpace ℝ ι}
    {ε : ℝ} (hε : 0 ≤ ε) (hint : Integrable (fun ω ↦ normC (X ω)) μ)
    (hint2 : Integrable (fun ω ↦ (normC (X ω)) ^ 2) μ)
    (hsq : ∫ ω, (normC (X ω)) ^ 2 ∂μ ≤ ε ^ 2) : ∫ ω, normC (X ω) ∂μ ≤ ε := by
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · simp [integral_congr_ae (((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint2).mp
      (le_antisymm (by simpa using hsq) (integral_nonneg fun _ ↦ sq_nonneg (normC (X _))))).mono
      fun _ hω ↦ sq_eq_zero_iff.mp hω)]
  · have hle := integral_mono_ae (hint.mul_const (2 * ε)) (hint2.add (integrable_const (ε ^ 2)))
      (Eventually.of_forall fun ω ↦ by
        change normC (X ω) * (2 * ε) ≤ normC (X ω) ^ 2 + ε ^ 2
        nlinarith [sq_nonneg (normC (X ω) - ε)])
    have hadd : ∫ ω, (normC (X ω) ^ 2 + ε ^ 2) ∂μ = ∫ ω, normC (X ω) ^ 2 ∂μ + ε ^ 2 := by
      rw [integral_add hint2 (integrable_const (ε ^ 2)), integral_const, probReal_univ, one_smul]
    rw [integral_mul_const] at hle; have := hle.trans hadd.le; nlinarith

end Papers.arxiv_2102_01567
end
