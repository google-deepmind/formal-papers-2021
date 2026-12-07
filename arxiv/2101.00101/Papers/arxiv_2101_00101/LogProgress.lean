module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid A. Levin, "Climbing LP Algorithms",
   arXiv:2101.00101 (v2), https://arxiv.org/abs/2101.00101, DOI:
   https://doi.org/10.1145/3406325.3457137. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_00101.StepAlgebra

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue

/-!
# Logarithmic Determinant Progress, Rounding Robustness, and Step Bound

This module formalizes the analytic progress bounds, $O(l)$-digit rounding robustness,
Hadamard/AM-GM determinant upper bound, and $O(n^3 L)$ iteration bound of Leonid A. Levin's
Dual Matrix Algorithm (DMA) under standard Lean axioms:

- Logarithmic single-step lower bound
  $\ln \lambda \ge (n - 1) \ln(1 - 1/s^2) + \ln(1 + n / (s^2 - 1))$.
- Reduction at $s = n - 1$ to $f(s) - f(s - 1)$ for $f(s) = s \ln(1 + 1/s)$ and strict gain
  $f(n - 1) - f(n - 2) > \frac{1}{2 n^2}$ for all $n \ge 3$ (together with $\ln \lambda > 1 / 8$
  at $n = 2, s = 2$).
- Perturbation stability showing $\ln \lambda > \frac{1}{2 n^2}$ persists across
  $s \in [n - 1, n - 1 + \frac{1}{8 n^2}]$, and the tightened two-sided margin
  $\ln \lambda > \frac{1}{2 n^2} + \frac{1}{1152 n^3}$ across
  $s \in [n - 1 - \frac{1}{64 n^2}, n - 1 + \frac{1}{16 n^2}]$, supporting $O(l)$-digit rounding
  of $s$ and the step scale $t$.
- Potential growth $\ln|\det(D' C')| - \ln|\det(D C)| > \frac{1}{2 n^2}$ and the upper bound
  $\ln(n! |\det(D C)|) < n \ln(b \cdot \mathbf{1}) + 3 L$ for $l$-bit $m \times n$ integer
  matrices with $L = n l$.
- Multi-step potential accumulation, the $O(n^3 L)$ step bound before $b \cdot \mathbf{1}$
  exceeds $4^L$, and a concrete $3 \times 4$ non-vacuity witness.

## Main declarations

- `Papers.«arxiv-2101.00101».gainFactor_pos`, `Papers.«arxiv-2101.00101».log_gainFactor_ge`:
  positivity and logarithmic closed-form lower bound for $\lambda$.
- `Papers.«arxiv-2101.00101».log_bound_sub_one_eq_gainLogFun_diff`,
  `Papers.«arxiv-2101.00101».gainLogFun_diff_gt`,
  `Papers.«arxiv-2101.00101».log_gainFactor_sub_one_gt`,
  `Papers.«arxiv-2101.00101».log_gainFactor_dim_two_gt`:
  strict $> \frac{1}{2 n^2}$ logarithmic progress at $s = n - 1$ ($n \ge 3$) and $s = 2$ ($n = 2$).
- `Papers.«arxiv-2101.00101».log_gainFactor_perturbed_gt`,
  `Papers.«arxiv-2101.00101».stepLogLower_perturbed_symm_gt`,
  `Papers.«arxiv-2101.00101».log_gainFactor_perturbed_symm_gt`,
  `Papers.«arxiv-2101.00101».log_gainFactor_rounded_stepScale_gt`:
  one-sided and two-sided $O(l)$-digit perturbation stability of $\ln \lambda$ and rounded
  step scale $\tilde{t}$.
- `Papers.«arxiv-2101.00101».scaledDualDet_step_eq`,
  `Papers.«arxiv-2101.00101».log_abs_scaledDualDet_step_gt`,
  `Papers.«arxiv-2101.00101».log_factorial_mul_abs_scaledDualDet_lt`:
  step growth of $\ln|\det(D C)|$ and Hadamard/AM-GM upper bound
  $\ln(n! |\det(D C)|) < n \ln(b \cdot \mathbf{1}) + 3 L$.
- `Papers.«arxiv-2101.00101».IsDmaStep`, `Papers.«arxiv-2101.00101».IsDmaRun`,
  `Papers.«arxiv-2101.00101».log_abs_scaledDualDet_after_steps_ge`,
  `Papers.«arxiv-2101.00101».dma_steps_bound_of_primalMultiplier_le`,
  `Papers.«arxiv-2101.00101».dmaRun_nonvacuity_example`:
  multi-step invariant preservation, potential accumulation, $O(n^3 L)$ step count bound, and
  concrete witness.

## Source correspondence

- `main.tex`, Section 1.1 (`The Idea`, lines 67–76) and
  Section 2 (`Main Algorithm and Analysis`, lines 154–158).
-/

@[expose] public section

namespace Papers.arxiv_2101_00101

open Matrix

/-! ### Private Analytic and Determinant Helpers -/

private noncomputable def gainLogDeriv (x : ℝ) : ℝ :=
  Real.log (1 + 1 / x) - 1 / (x + 1)

private lemma hasDerivAt_gainLogFun {x : ℝ} (hx : 0 < x) :
    HasDerivAt gainLogFun (gainLogDeriv x) x := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hx1 : x + 1 ≠ 0 := by linarith
  have hpos : 0 < 1 + 1 / x := by positivity
  have hinv : HasDerivAt (fun t : ℝ ↦ 1 + 1 / t) (-1 / x ^ 2) x := by
    simpa [one_div, neg_div] using (hasDerivAt_inv hx0).const_add (1 : ℝ)
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + 1 / t))
      ((-1 / x ^ 2) / (1 + 1 / x)) x :=
    hinv.log (ne_of_gt hpos)
  have hprod : HasDerivAt (fun t : ℝ ↦ t * Real.log (1 + 1 / t))
      (1 * Real.log (1 + 1 / x) + x * ((-1 / x ^ 2) / (1 + 1 / x))) x :=
    (hasDerivAt_id x).mul hlog
  have hfun : (fun t : ℝ ↦ t * Real.log (1 + 1 / t)) = gainLogFun := by
    ext t
    rw [gainLogFun_def]
  have hval : 1 * Real.log (1 + 1 / x) + x * ((-1 / x ^ 2) / (1 + 1 / x)) =
      gainLogDeriv x := by
    rw [gainLogDeriv]
    have hrat : x * ((-1 / x ^ 2) / (1 + 1 / x)) = -(1 / (x + 1)) := by
      field_simp [hx0, hx1]
    linarith
  rw [← hfun, ← hval]
  exact hprod

private lemma hasDerivAt_gainLogDeriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt gainLogDeriv (-1 / (x * (x + 1) ^ 2)) x := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hx1 : x + 1 ≠ 0 := by linarith
  have hpos : 0 < 1 + 1 / x := by positivity
  have hinv : HasDerivAt (fun t : ℝ ↦ 1 + 1 / t) (-1 / x ^ 2) x := by
    simpa [one_div, neg_div] using (hasDerivAt_inv hx0).const_add (1 : ℝ)
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + 1 / t))
      ((-1 / x ^ 2) / (1 + 1 / x)) x :=
    hinv.log (ne_of_gt hpos)
  have hshift : HasDerivAt (fun t : ℝ ↦ 1 / (t + 1)) (-1 / (x + 1) ^ 2) x := by
    have hd : HasDerivAt (fun t : ℝ ↦ t + 1) 1 x := (hasDerivAt_id x).add_const (1 : ℝ)
    convert (hasDerivAt_const x (1 : ℝ)).div hd hx1 using 1
    ring
  have hsub := hlog.sub hshift
  have hfun : (fun t : ℝ ↦ Real.log (1 + 1 / t) - 1 / (t + 1)) = gainLogDeriv := by
    ext t
    rfl
  have hval : (-1 / x ^ 2) / (1 + 1 / x) - -1 / (x + 1) ^ 2 = -1 / (x * (x + 1) ^ 2) := by
    field_simp [hx0, hx1]
    ring
  rw [← hfun, ← hval]
  exact hsub

private lemma strictAntiOn_gainLogDeriv : StrictAntiOn gainLogDeriv (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ)) ?_ ?_
  · intro x hx
    exact (hasDerivAt_gainLogDeriv hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(hasDerivAt_gainLogDeriv hx).deriv]
    have hx_pos : 0 < x := hx
    have hden : 0 < x * (x + 1) ^ 2 := by positivity
    exact div_neg_of_neg_of_pos (by norm_num) hden

private lemma log_one_add_ge_taylor4 {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4 ≤ Real.log (1 + u) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4)
  have hderiv : ∀ t : ℝ, 0 < 1 + t →
      HasDerivAt g (1 / (1 + t) - (1 - t + t ^ 2 - t ^ 3)) t := by
    intro t ht1
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).log (ne_of_gt ht1)
    have hp1 : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
    have hp2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1
      ring
    have hp3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t := by
      convert (hasDerivAt_pow 3 t).div_const 3 using 1
      ring
    have hp4 : HasDerivAt (fun s : ℝ ↦ s ^ 4 / 4) (t ^ 3) t := by
      convert (hasDerivAt_pow 4 t).div_const 4 using 1
      ring
    exact hlog.sub (((hp1.sub hp2).add hp3).sub hp4)
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) ?_ ?_ ?_
    · intro t ht
      have ht1 : 0 < 1 + t := by linarith [show (0 : ℝ) ≤ t from ht]
      exact (hderiv t ht1).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht1 : 0 < 1 + t := by linarith [show (0 : ℝ) < t from ht]
      exact (hderiv t ht1).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht1 : 0 < 1 + t := by linarith [show (0 : ℝ) < t from ht]
      rw [(hderiv t ht1).deriv]
      have hid : 1 / (1 + t) - (1 - t + t ^ 2 - t ^ 3) = t ^ 4 / (1 + t) := by
        field_simp [ne_of_gt ht1]
        ring
      rw [hid]
      positivity
  have hg0 : g 0 ≤ g u := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  have hg0_val : g 0 = 0 := by norm_num [g]
  rw [hg0_val] at hg0
  dsimp [g] at hg0
  linarith

private lemma gainLogDeriv_ge_add_margin {s : ℝ} (hs : 4 ≤ s) :
    1 / (2 * (s + 1) ^ 2) + 1 / (4 * s * (s + 1) ^ 2) ≤ gainLogDeriv s := by
  have hs0 : s ≠ 0 := by linarith
  have hs1 : s + 1 ≠ 0 := by linarith
  have hlog := log_one_add_ge_taylor4 (show 0 ≤ 1 / s by positivity)
  rw [gainLogDeriv]
  have halg : 1 / s - (1 / s) ^ 2 / 2 + (1 / s) ^ 3 / 3 - (1 / s) ^ 4 / 4 - 1 / (s + 1) -
      (1 / (2 * (s + 1) ^ 2) + 1 / (4 * s * (s + 1) ^ 2)) =
      (s ^ 3 - s ^ 2 - 2 * s - 3) / (12 * s ^ 4 * (s + 1) ^ 2) := by
    field_simp [hs0, hs1]
    ring
  have hnum : 0 ≤ s ^ 3 - s ^ 2 - 2 * s - 3 := by
    have hid : s ^ 3 - s ^ 2 - 2 * s - 3 = (s - 4) * (s ^ 2 + 3 * s + 10) + 37 := by ring
    have hs4 : 0 ≤ s - 4 := sub_nonneg.mpr hs
    nlinarith [sq_nonneg s]
  have hden : 0 < 12 * s ^ 4 * (s + 1) ^ 2 := by positivity
  have hnonneg : 0 ≤ (s ^ 3 - s ^ 2 - 2 * s - 3) / (12 * s ^ 4 * (s + 1) ^ 2) :=
    div_nonneg hnum (le_of_lt hden)
  linarith

private lemma log_rat_gt_of_inv_gap {c d : ℝ} (hcd : 0 < c) (hd : c < d)
    {a : ℝ} (ha : 0 < a) (hgap : a * d ≤ d - c) :
    a < Real.log (d / c) := by
  have hneg : -a ≠ 0 := neg_ne_zero.mpr (ne_of_gt ha)
  have hexp1 : -a + 1 < Real.exp (-a) := Real.add_one_lt_exp hneg
  have hexp_inv : Real.exp (-a) = (Real.exp a)⁻¹ := Real.exp_neg a
  have hpos_d : 0 < d := lt_trans hcd hd
  have hpos_lhs : 0 < 1 - a := by nlinarith
  have hcd_le : c ≤ d * (1 - a) := by linarith
  have hexp_lt : Real.exp a < (1 - a)⁻¹ := by
    rw [hexp_inv] at hexp1
    have hexp1' : 1 - a < (Real.exp a)⁻¹ := by linarith
    exact (lt_inv_comm₀ hpos_lhs (Real.exp_pos a)).mp hexp1'
  have hfrac : (1 - a)⁻¹ ≤ d / c := by
    rw [inv_le_iff_one_le_mul₀ hpos_lhs, div_mul_eq_mul_div, one_le_div hcd]
    exact hcd_le
  have hlt : Real.exp a < d / c := lt_of_lt_of_le hexp_lt hfrac
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos a) hlt

private noncomputable def stepLogLower (n : ℕ) (s : ℝ) : ℝ :=
  ((n : ℝ) - 1) * Real.log (1 - 1 / s ^ 2) + Real.log (1 + (n : ℝ) / (s ^ 2 - 1))

private noncomputable def stepLogLowerDeriv (n : ℕ) (x : ℝ) : ℝ :=
  -2 * (x ^ 2 - ((n : ℝ) - 1) ^ 2) / (x * (x ^ 2 - 1) * (x ^ 2 - 1 + (n : ℝ)))

private lemma hasDerivAt_stepLogLower {n : ℕ} (hn : 3 ≤ n) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (stepLogLower n) (stepLogLowerDeriv n x) x := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hx0 : x ≠ 0 := by linarith
  have hx2 : 1 < x ^ 2 := by nlinarith
  have hx2_sub : x ^ 2 - 1 ≠ 0 := by linarith
  have h1_pos : 0 < 1 - 1 / x ^ 2 := by
    have : 1 / x ^ 2 < 1 := (div_lt_one (by positivity)).mpr hx2
    linarith
  have h2_pos : 0 < 1 + (n : ℝ) / (x ^ 2 - 1) := by positivity
  have hden2 : x ^ 2 - 1 + (n : ℝ) ≠ 0 := by linarith
  have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - 1 / t ^ 2) (2 / x ^ 3) x := by
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hinv : HasDerivAt (fun t : ℝ ↦ 1 / t ^ 2) (-(2 * x) / (x ^ 2) ^ 2) x := by
      convert (hasDerivAt_const x (1 : ℝ)).div hp (by positivity : x ^ 2 ≠ 0) using 1
      ring
    have hsub := hinv.const_sub (1 : ℝ)
    convert hsub using 1
    field_simp [hx0]
  have hlog1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - 1 / t ^ 2))
      ((2 / x ^ 3) / (1 - 1 / x ^ 2)) x :=
    hd1.log (ne_of_gt h1_pos)
  have hd2 : HasDerivAt (fun t : ℝ ↦ 1 + (n : ℝ) / (t ^ 2 - 1))
      (-(n : ℝ) * (2 * x) / (x ^ 2 - 1) ^ 2) x := by
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 1) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).sub_const (1 : ℝ)
    have hdiv : HasDerivAt (fun t : ℝ ↦ (n : ℝ) / (t ^ 2 - 1))
        (-(n : ℝ) * (2 * x) / (x ^ 2 - 1) ^ 2) x := by
      convert (hp.inv hx2_sub).const_mul (n : ℝ) using 1
      · simp [div_eq_mul_inv]
      · ring
    simpa using hdiv.const_add (1 : ℝ)
  have hlog2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + (n : ℝ) / (t ^ 2 - 1)))
      ((-(n : ℝ) * (2 * x) / (x ^ 2 - 1) ^ 2) / (1 + (n : ℝ) / (x ^ 2 - 1))) x :=
    hd2.log (ne_of_gt h2_pos)
  have hcomb := (hlog1.const_mul ((n : ℝ) - 1)).add hlog2
  have hfun : (fun t : ℝ ↦ ((n : ℝ) - 1) * Real.log (1 - 1 / t ^ 2) +
      Real.log (1 + (n : ℝ) / (t ^ 2 - 1))) = stepLogLower n := by
    ext t
    rfl
  have hval : ((n : ℝ) - 1) * ((2 / x ^ 3) / (1 - 1 / x ^ 2)) +
      (-(n : ℝ) * (2 * x) / (x ^ 2 - 1) ^ 2) / (1 + (n : ℝ) / (x ^ 2 - 1)) =
      stepLogLowerDeriv n x := by
    rw [stepLogLowerDeriv]
    field_simp [hx0, hx2_sub, hden2]
    ring
  rw [← hfun, ← hval]
  exact hcomb

/-! ### Single-Step Logarithmic Gain and Rounding Robustness -/

/-- Under the pivot conditions of `gainFactor_ge_closed_form`, the single-step gain factor
$\lambda$ is strictly positive. -/
theorem gainFactor_pos {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : IsUnit (dualMatrix B A))
    {i : Fin m} {j : Fin n} {s : ℝ}
    (hs : 1 < s) (hav_pos : 0 < A i ⬝ᵥ simplexVertex B A j)
    (hav_sum : A i ⬝ᵥ simplexVertexSum B A ≤ 0)
    (hav_max : ∀ k : Fin n, A i ⬝ᵥ simplexVertex B A k ≤ A i ⬝ᵥ simplexVertex B A j)
    (hd : ∀ k : Fin n, dualWeights B A k ≠ 0) :
    0 < gainFactor B A i j s := by
  have hs2 : 1 < s ^ 2 := by nlinarith
  have h1 : 0 < 1 - 1 / s ^ 2 := by
    have : 1 / s ^ 2 < 1 := (div_lt_one (by positivity)).mpr hs2
    linarith
  have h2 : 0 < 1 + (n : ℝ) / (s ^ 2 - 1) := by positivity
  have hprod : 0 < (1 - 1 / s ^ 2) ^ (n - 1) * (1 + (n : ℝ) / (s ^ 2 - 1)) := by positivity
  exact lt_of_lt_of_le hprod (gainFactor_ge_closed_form hC hs hav_pos hav_sum hav_max hd)

/-- Logarithmic single-step lower bound
$\ln \lambda \ge (n - 1) \ln(1 - 1 / s^2) + \ln(1 + n / (s^2 - 1))$. -/
theorem log_gainFactor_ge {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : IsUnit (dualMatrix B A))
    {i : Fin m} {j : Fin n} {s : ℝ}
    (hs : 1 < s) (hav_pos : 0 < A i ⬝ᵥ simplexVertex B A j)
    (hav_sum : A i ⬝ᵥ simplexVertexSum B A ≤ 0)
    (hav_max : ∀ k : Fin n, A i ⬝ᵥ simplexVertex B A k ≤ A i ⬝ᵥ simplexVertex B A j)
    (hd : ∀ k : Fin n, dualWeights B A k ≠ 0) :
    ((n : ℝ) - 1) * Real.log (1 - 1 / s ^ 2) + Real.log (1 + (n : ℝ) / (s ^ 2 - 1)) ≤
      Real.log (gainFactor B A i j s) := by
  have hs2 : 1 < s ^ 2 := by nlinarith
  have h1 : 0 < 1 - 1 / s ^ 2 := by
    have : 1 / s ^ 2 < 1 := (div_lt_one (by positivity)).mpr hs2
    linarith
  have h2 : 0 < 1 + (n : ℝ) / (s ^ 2 - 1) := by positivity
  have hprod_pos : 0 < (1 - 1 / s ^ 2) ^ (n - 1) * (1 + (n : ℝ) / (s ^ 2 - 1)) := by positivity
  have hlog := Real.log_le_log hprod_pos
    (gainFactor_ge_closed_form hC hs hav_pos hav_sum hav_max hd)
  rw [Real.log_mul (ne_of_gt (pow_pos h1 _)) (ne_of_gt h2), Real.log_pow] at hlog
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt (Fin.pos j)
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    simpa using Nat.cast_sub hn1
  rwa [hcast] at hlog

/-- At $s = n - 1$ ($n \ge 3$), the logarithmic lower bound equals $f(s) - f(s - 1)$ for
$f(s) = s \ln(1 + 1 / s)$. -/
theorem log_bound_sub_one_eq_gainLogFun_diff {n : ℕ} (hn : 3 ≤ n) :
    ((n : ℝ) - 1) * Real.log (1 - 1 / ((n : ℝ) - 1) ^ 2) +
        Real.log (1 + (n : ℝ) / (((n : ℝ) - 1) ^ 2 - 1)) =
      gainLogFun ((n : ℝ) - 1) - gainLogFun ((n : ℝ) - 2) := by
  set s : ℝ := (n : ℝ) - 1 with hs_def
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs2 : 2 ≤ s := by linarith [hs_def]
  have hs0 : s ≠ 0 := by linarith
  have hs1 : s - 1 ≠ 0 := by linarith
  have hsp1 : s + 1 ≠ 0 := by linarith
  have h1_pos : 0 < 1 + 1 / s := by positivity
  have h2_pos : 0 < 1 + 1 / (s - 1) := by
    have : 0 < s - 1 := by linarith
    positivity
  have hfac1 : 1 - 1 / s ^ 2 = (1 + 1 / s) / (1 + 1 / (s - 1)) := by
    field_simp [hs0, hs1]
    ring
  have hfac2 : 1 + (n : ℝ) / (s ^ 2 - 1) = 1 + 1 / (s - 1) := by
    have hn_eq : (n : ℝ) = s + 1 := by linarith [hs_def]
    have hs2_ne : s ^ 2 - 1 ≠ 0 := by nlinarith
    rw [hn_eq]
    field_simp [hs1, hs2_ne]
    ring
  rw [hfac1, hfac2, Real.log_div (ne_of_gt h1_pos) (ne_of_gt h2_pos),
    gainLogFun_def, gainLogFun_def]
  have hs_sub : (n : ℝ) - 2 = s - 1 := by linarith [hs_def]
  rw [hs_sub]
  ring

/-- Strict logarithmic progress $f(n - 1) - f(n - 2) > \frac{1}{2 n^2}$ for all $n \ge 3$. -/
theorem gainLogFun_diff_gt {n : ℕ} (hn : 3 ≤ n) :
    1 / (2 * (n : ℝ) ^ 2) < gainLogFun ((n : ℝ) - 1) - gainLogFun ((n : ℝ) - 2) := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn4
  · norm_num [gainLogFun_def]
    have hdiff : 2 * Real.log (3 / 2) - Real.log 2 = Real.log (9 / 8) := by
      have hsq : Real.log ((3 / 2 : ℝ) ^ 2) = 2 * Real.log (3 / 2) := Real.log_pow (3 / 2) 2
      rw [← hsq, ← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    rw [hdiff]
    exact log_rat_gt_of_inv_gap (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rcases Nat.eq_or_lt_of_le hn4 with rfl | hn5
    · norm_num [gainLogFun_def]
      have hdiff : 3 * Real.log (4 / 3) - 2 * Real.log (3 / 2) = Real.log (256 / 243) := by
        have h3 : Real.log ((4 / 3 : ℝ) ^ 3) = 3 * Real.log (4 / 3) := Real.log_pow (4 / 3) 3
        have h2 : Real.log ((3 / 2 : ℝ) ^ 2) = 2 * Real.log (3 / 2) := Real.log_pow (3 / 2) 2
        rw [← h3, ← h2, ← Real.log_div (by norm_num) (by norm_num)]
        norm_num
      rw [hdiff]
      exact log_rat_gt_of_inv_gap (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · set s : ℝ := (n : ℝ) - 1 with hs_def
      have hn5' : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
      have hs4 : 4 ≤ s := by linarith [hs_def]
      have hs_sub : (n : ℝ) - 2 = s - 1 := by linarith [hs_def]
      rw [hs_sub]
      have hmvt : ∃ ξ ∈ Set.Ioo (s - 1) s,
          gainLogDeriv ξ = (gainLogFun s - gainLogFun (s - 1)) / (s - (s - 1)) := by
        refine exists_hasDerivAt_eq_slope gainLogFun gainLogDeriv (by linarith) ?_ ?_
        · intro x hx
          exact (hasDerivAt_gainLogFun (by linarith [hx.1])).continuousAt.continuousWithinAt
        · intro x hx
          exact hasDerivAt_gainLogFun (by linarith [hx.1])
      rcases hmvt with ⟨ξ, hξ, hslope⟩
      have hξ_pos : 0 < ξ := by linarith [hξ.1]
      have hs_pos : 0 < s := by linarith
      have hderiv_lt : gainLogDeriv s < gainLogDeriv ξ :=
        strictAntiOn_gainLogDeriv hξ_pos hs_pos hξ.2
      have hdiff_eq : gainLogFun s - gainLogFun (s - 1) = gainLogDeriv ξ := by
        have h1 : s - (s - 1) = 1 := by ring
        rw [h1, div_one] at hslope
        exact hslope.symm
      have hmargin := gainLogDeriv_ge_add_margin hs4
      have hsp1 : s + 1 = (n : ℝ) := by linarith [hs_def]
      rw [hsp1] at hmargin
      have hpos_m : 0 < 1 / (4 * s * (n : ℝ) ^ 2) := by positivity
      linarith

/-- At $s = n - 1$ ($n \ge 3$), the logarithmic single-step gain satisfies
$\ln \lambda > \frac{1}{2 n^2}$. -/
theorem log_gainFactor_sub_one_gt {m n : ℕ} (hn : 3 ≤ n) {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : IsUnit (dualMatrix B A))
    {i : Fin m} {j : Fin n}
    (hav_pos : 0 < A i ⬝ᵥ simplexVertex B A j)
    (hav_sum : A i ⬝ᵥ simplexVertexSum B A ≤ 0)
    (hav_max : ∀ k : Fin n, A i ⬝ᵥ simplexVertex B A k ≤ A i ⬝ᵥ simplexVertex B A j)
    (hd : ∀ k : Fin n, dualWeights B A k ≠ 0) :
    1 / (2 * (n : ℝ) ^ 2) < Real.log (gainFactor B A i j ((n : ℝ) - 1)) := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs : 1 < (n : ℝ) - 1 := by linarith
  have h1 := gainLogFun_diff_gt hn
  rw [← log_bound_sub_one_eq_gainLogFun_diff hn] at h1
  exact lt_of_lt_of_le h1 (log_gainFactor_ge hC hs hav_pos hav_sum hav_max hd)

/-- In dimension $n = 2$, choosing $s = 2$ yields
$\ln \lambda > \frac{1}{2 \cdot 2^2} = \frac{1}{8}$. -/
theorem log_gainFactor_dim_two_gt {m : ℕ} {B : Matrix (Fin 2) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin 2) ℝ} (hC : IsUnit (dualMatrix B A))
    {i : Fin m} {j : Fin 2}
    (hav_pos : 0 < A i ⬝ᵥ simplexVertex B A j)
    (hav_sum : A i ⬝ᵥ simplexVertexSum B A ≤ 0)
    (hav_max : ∀ k : Fin 2, A i ⬝ᵥ simplexVertex B A k ≤ A i ⬝ᵥ simplexVertex B A j)
    (hd : ∀ k : Fin 2, dualWeights B A k ≠ 0) :
    1 / (2 * (2 : ℝ) ^ 2) < Real.log (gainFactor B A i j 2) := by
  have hge := log_gainFactor_ge hC (by norm_num : (1 : ℝ) < 2) hav_pos hav_sum hav_max hd
  norm_num at hge
  have hsum : Real.log (3 / 4) + Real.log (5 / 3) = Real.log (5 / 4) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hsum] at hge
  have hlt : 1 / (2 * (2 : ℝ) ^ 2) < Real.log (5 / 4) :=
    log_rat_gt_of_inv_gap (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact lt_of_lt_of_le hlt hge

private lemma stepLogLower_sub_one_gt_margin {n : ℕ} (hn : 3 ≤ n) :
    1 / (2 * (n : ℝ) ^ 2) + 1 / (576 * (n : ℝ) ^ 3) < stepLogLower n ((n : ℝ) - 1) := by
  set s₀ : ℝ := (n : ℝ) - 1 with hs₀_def
  rcases Nat.eq_or_lt_of_le hn with rfl | hn4
  · norm_num [s₀, stepLogLower]
    have hlog_eq :
        2 * Real.log (3 / 4) + Real.log 2 < 2 * Real.log (3 / 4) + Real.log (5 / 2) := by
      gcongr
      norm_num
    have hlt_base : (865 : ℝ) / 15552 < Real.log (9 / 8) :=
      log_rat_gt_of_inv_gap (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h98 : Real.log (9 / 8) = 2 * Real.log (3 / 4) + Real.log 2 := by
      have h2 : Real.log ((3 / 4 : ℝ) ^ 2) = 2 * Real.log (3 / 4) := Real.log_pow (3 / 4) 2
      rw [← h2, ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    linarith
  · rcases Nat.eq_or_lt_of_le hn4 with rfl | hn5
    · norm_num [s₀, stepLogLower]
      have hsum : 3 * Real.log (8 / 9) + Real.log (3 / 2) = Real.log (256 / 243) := by
        have h3 : Real.log ((8 / 9 : ℝ) ^ 3) = 3 * Real.log (8 / 9) := Real.log_pow (8 / 9) 3
        rw [← h3, ← Real.log_mul (by norm_num) (by norm_num)]
        norm_num
      have hdiff_gt : Real.log (3 / 2) < Real.log (7 / 3) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      have hlt2 : (1 : ℝ) / 32 + 1 / 36864 < Real.log (256 / 243) :=
        log_rat_gt_of_inv_gap (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    · have hn5' : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
      have hs₀4 : 4 ≤ s₀ := by linarith [hs₀_def]
      have hmvt : ∃ ξ ∈ Set.Ioo (s₀ - 1) s₀,
          gainLogDeriv ξ = (gainLogFun s₀ - gainLogFun (s₀ - 1)) / (s₀ - (s₀ - 1)) := by
        refine exists_hasDerivAt_eq_slope gainLogFun gainLogDeriv (by linarith) ?_ ?_
        · intro x hx
          exact (hasDerivAt_gainLogFun (by linarith [hx.1])).continuousAt.continuousWithinAt
        · intro x hx
          exact hasDerivAt_gainLogFun (by linarith [hx.1])
      rcases hmvt with ⟨ξ, hξ, hslope⟩
      have hξ_pos : 0 < ξ := by linarith [hξ.1]
      have hs₀_pos : 0 < s₀ := by linarith
      have hderiv_lt : gainLogDeriv s₀ < gainLogDeriv ξ :=
        strictAntiOn_gainLogDeriv hξ_pos hs₀_pos hξ.2
      have hdiff_eq : gainLogFun s₀ - gainLogFun (s₀ - 1) = gainLogDeriv ξ := by
        have h1 : s₀ - (s₀ - 1) = 1 := by ring
        rw [h1, div_one] at hslope
        exact hslope.symm
      have hmargin := gainLogDeriv_ge_add_margin hs₀4
      have hs₀p1 : s₀ + 1 = (n : ℝ) := by linarith [hs₀_def]
      rw [hs₀p1] at hmargin
      have heq_step : stepLogLower n s₀ = gainLogFun s₀ - gainLogFun (s₀ - 1) := by
        have heq := log_bound_sub_one_eq_gainLogFun_diff hn
        have hsub2 : (n : ℝ) - 2 = s₀ - 1 := by linarith [hs₀_def]
        rw [hsub2] at heq
        exact heq
      have hs₀_lt : s₀ < (n : ℝ) := by linarith [hs₀_def]
      have hcmp : 1 / (576 * (n : ℝ) ^ 3) ≤ 1 / (4 * s₀ * (n : ℝ) ^ 2) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith
      linarith

/-- Perturbation robustness ($O(l)$-digit rounding): for $n \ge 3$ and any
$s \in [n - 1, n - 1 + \frac{1}{8 n^2}]$, the logarithmic gain still satisfies
$\ln \lambda > \frac{1}{2 n^2}$. -/
theorem log_gainFactor_perturbed_gt {m n : ℕ} (hn : 3 ≤ n) {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : IsUnit (dualMatrix B A))
    {i : Fin m} {j : Fin n} {s : ℝ}
    (hs_lo : (n : ℝ) - 1 ≤ s) (hs_hi : s ≤ (n : ℝ) - 1 + 1 / (8 * (n : ℝ) ^ 2))
    (hav_pos : 0 < A i ⬝ᵥ simplexVertex B A j)
    (hav_sum : A i ⬝ᵥ simplexVertexSum B A ≤ 0)
    (hav_max : ∀ k : Fin n, A i ⬝ᵥ simplexVertex B A k ≤ A i ⬝ᵥ simplexVertex B A j)
    (hd : ∀ k : Fin n, dualWeights B A k ≠ 0) :
    1 / (2 * (n : ℝ) ^ 2) < Real.log (gainFactor B A i j s) := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs_gt1 : 1 < s := by linarith
  have hge := log_gainFactor_ge hC hs_gt1 hav_pos hav_sum hav_max hd
  change stepLogLower n s ≤ Real.log (gainFactor B A i j s) at hge
  suffices hpert : 1 / (2 * (n : ℝ) ^ 2) < stepLogLower n s from lt_of_lt_of_le hpert hge
  set s₀ : ℝ := (n : ℝ) - 1 with hs₀_def
  have hs₀2 : 2 ≤ s₀ := by linarith [hs₀_def]
  have hbase := stepLogLower_sub_one_gt_margin hn
  rcases eq_or_lt_of_le hs_lo with rfl | hs_lt
  · have hpos : 0 < 1 / (576 * (n : ℝ) ^ 3) := by positivity
    linarith
  · have hmvt : ∃ ξ ∈ Set.Ioo s₀ s,
        stepLogLowerDeriv n ξ = (stepLogLower n s - stepLogLower n s₀) / (s - s₀) := by
      refine exists_hasDerivAt_eq_slope (stepLogLower n) (stepLogLowerDeriv n) hs_lt ?_ ?_
      · intro x hx
        exact (hasDerivAt_stepLogLower hn (by linarith [hx.1])).continuousAt.continuousWithinAt
      · intro x hx
        exact hasDerivAt_stepLogLower hn (by linarith [hx.1])
    rcases hmvt with ⟨ξ, hξ, hslope⟩
    have hξ_lo : s₀ ≤ ξ := le_of_lt hξ.1
    have hξ_hi : ξ ≤ s₀ + 1 / (8 * (n : ℝ) ^ 2) := by linarith [hξ.2]
    have hden_ge : 36 ≤ ξ * (ξ ^ 2 - 1) * (ξ ^ 2 - 1 + (n : ℝ)) := by
      have hξ2 : 2 ≤ ξ := by linarith
      have hξsq : 3 ≤ ξ ^ 2 - 1 := by nlinarith
      have hξsqn : 6 ≤ ξ ^ 2 - 1 + (n : ℝ) := by linarith
      have hprod1 : 6 ≤ ξ * (ξ ^ 2 - 1) := by nlinarith
      nlinarith
    have hnum_le : 2 * (ξ ^ 2 - s₀ ^ 2) ≤ 1 / (2 * (n : ℝ)) := by
      have hd1 : 0 ≤ ξ - s₀ := sub_nonneg.mpr hξ_lo
      have hd2 : ξ - s₀ ≤ 1 / (8 * (n : ℝ) ^ 2) := by linarith
      have hsum_le : ξ + s₀ ≤ 2 * (n : ℝ) := by
        have hsmall : 1 / (8 * (n : ℝ) ^ 2) ≤ 2 := by
          have : (1 : ℝ) ≤ 16 * (n : ℝ) ^ 2 := by nlinarith
          rw [div_le_iff₀ (by positivity)]
          linarith
        dsimp [s₀] at *
        linarith
      have hprod_le : (ξ - s₀) * (ξ + s₀) ≤ (1 / (8 * (n : ℝ) ^ 2)) * (2 * (n : ℝ)) := by
        refine mul_le_mul hd2 hsum_le ?_ (by positivity)
        have : 0 ≤ ξ + s₀ := by linarith
        exact this
      have hid : 2 * ((1 / (8 * (n : ℝ) ^ 2)) * (2 * (n : ℝ))) = 1 / (2 * (n : ℝ)) := by
        have hn0 : (n : ℝ) ≠ 0 := by linarith
        field_simp [hn0]
        ring
      have hsq : ξ ^ 2 - s₀ ^ 2 = (ξ - s₀) * (ξ + s₀) := by ring
      rw [hsq]
      linarith
    have hderiv_ge : -(1 / (72 * (n : ℝ))) ≤ stepLogLowerDeriv n ξ := by
      rw [stepLogLowerDeriv]
      have hξ2 : 2 ≤ ξ := by linarith
      have hξsq : 3 ≤ ξ ^ 2 - 1 := by nlinarith
      have hξsqn : 6 ≤ ξ ^ 2 - 1 + (n : ℝ) := by linarith
      have hden_pos : 0 < ξ * (ξ ^ 2 - 1) * (ξ ^ 2 - 1 + (n : ℝ)) := by positivity
      have h1 : (-2 * (ξ ^ 2 - s₀ ^ 2)) / (ξ * (ξ ^ 2 - 1) * (ξ ^ 2 - 1 + (n : ℝ))) ≥
          -(1 / (2 * (n : ℝ))) / 36 := by
        rw [ge_iff_le, div_le_div_iff₀ (by norm_num) hden_pos]
        have hnonpos : -(1 / (2 * (n : ℝ))) ≤ 0 := by
          have : 0 ≤ 1 / (2 * (n : ℝ)) := by positivity
          linarith
        nlinarith
      have h2 : -(1 / (2 * (n : ℝ))) / 36 = -(1 / (72 * (n : ℝ))) := by ring
      linarith
    have hdiff_ge : -(1 / (576 * (n : ℝ) ^ 3)) ≤ stepLogLower n s - stepLogLower n s₀ := by
      have hsub_pos : 0 < s - s₀ := sub_pos.mpr hs_lt
      have hsub_le : s - s₀ ≤ 1 / (8 * (n : ℝ) ^ 2) := by linarith
      have hdiff_eq : stepLogLower n s - stepLogLower n s₀ =
          stepLogLowerDeriv n ξ * (s - s₀) := by
        rw [hslope, div_mul_cancel₀ _ (ne_of_gt hsub_pos)]
      rw [hdiff_eq]
      have h1 : -(1 / (72 * (n : ℝ))) * (s - s₀) ≤ stepLogLowerDeriv n ξ * (s - s₀) :=
        mul_le_mul_of_nonneg_right hderiv_ge (le_of_lt hsub_pos)
      have h2 : -(1 / (72 * (n : ℝ))) * (1 / (8 * (n : ℝ) ^ 2)) ≤
          -(1 / (72 * (n : ℝ))) * (s - s₀) := by
        have hneg_le : -(1 / (72 * (n : ℝ))) ≤ 0 := by
          have : 0 ≤ 1 / (72 * (n : ℝ)) := by positivity
          linarith
        exact mul_le_mul_of_nonpos_left hsub_le hneg_le
      have h3 : -(1 / (72 * (n : ℝ))) * (1 / (8 * (n : ℝ) ^ 2)) =
          -(1 / (576 * (n : ℝ) ^ 3)) := by ring
      linarith
    linarith

/-- Two-sided perturbation margin for the closed-form logarithmic gain bound: for $n \ge 3$ and
any $s \in [n - 1 - \frac{1}{64 n^2}, n - 1 + \frac{1}{16 n^2}]$, the closed-form lower bound
exceeds $\frac{1}{2 n^2} + \frac{1}{1152 n^3}$. -/
theorem stepLogLower_perturbed_symm_gt {n : ℕ} (hn : 3 ≤ n) {s : ℝ}
    (hs_lo : (n : ℝ) - 1 - 1 / (64 * (n : ℝ) ^ 2) ≤ s)
    (hs_hi : s ≤ (n : ℝ) - 1 + 1 / (16 * (n : ℝ) ^ 2)) :
    1 / (2 * (n : ℝ) ^ 2) + 1 / (1152 * (n : ℝ) ^ 3) <
      ((n : ℝ) - 1) * Real.log (1 - 1 / s ^ 2) + Real.log (1 + (n : ℝ) / (s ^ 2 - 1)) := by
  change 1 / (2 * (n : ℝ) ^ 2) + 1 / (1152 * (n : ℝ) ^ 3) < stepLogLower n s
  set s₀ : ℝ := (n : ℝ) - 1 with hs₀_def
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs₀2 : 2 ≤ s₀ := by linarith [hs₀_def]
  have hbase := stepLogLower_sub_one_gt_margin hn
  have hs_ge : (3 : ℝ) / 2 ≤ s := by
    have h64 : (576 : ℝ) ≤ 64 * (n : ℝ) ^ 2 := by nlinarith
    have hinv : 1 / (64 * (n : ℝ) ^ 2) ≤ 1 / 576 :=
      one_div_le_one_div_of_le (by norm_num) h64
    linarith
  rcases lt_trichotomy s s₀ with hs_lt | rfl | hs_gt
  · have hmvt : ∃ ξ ∈ Set.Ioo s s₀,
        stepLogLowerDeriv n ξ = (stepLogLower n s₀ - stepLogLower n s) / (s₀ - s) := by
      refine exists_hasDerivAt_eq_slope (stepLogLower n) (stepLogLowerDeriv n) hs_lt ?_ ?_
      · intro x hx
        exact (hasDerivAt_stepLogLower hn (by linarith [hx.1])).continuousAt.continuousWithinAt
      · intro x hx
        exact hasDerivAt_stepLogLower hn (by linarith [hx.1])
    rcases hmvt with ⟨ξ, hξ, hslope⟩
    have hξ_lo : (3 : ℝ) / 2 ≤ ξ := by linarith [hξ.1]
    have hξ_hi : ξ ≤ s₀ := le_of_lt hξ.2
    have hden_ge : 7 ≤ ξ * (ξ ^ 2 - 1) * (ξ ^ 2 - 1 + (n : ℝ)) := by
      have hξsq : (5 : ℝ) / 4 ≤ ξ ^ 2 - 1 := by nlinarith
      have hξsqn : (17 : ℝ) / 4 ≤ ξ ^ 2 - 1 + (n : ℝ) := by linarith
      have hprod1 : (15 : ℝ) / 8 ≤ ξ * (ξ ^ 2 - 1) := by nlinarith
      nlinarith
    have hnum_le : 2 * (s₀ ^ 2 - ξ ^ 2) ≤ 1 / (16 * (n : ℝ)) := by
      have hd1 : 0 ≤ s₀ - ξ := sub_nonneg.mpr hξ_hi
      have hd2 : s₀ - ξ ≤ 1 / (64 * (n : ℝ) ^ 2) := by linarith [hξ.1]
      have hsum_le : s₀ + ξ ≤ 2 * (n : ℝ) := by linarith [hs₀_def]
      have hprod_le : (s₀ - ξ) * (s₀ + ξ) ≤ (1 / (64 * (n : ℝ) ^ 2)) * (2 * (n : ℝ)) := by
        refine mul_le_mul hd2 hsum_le ?_ (by positivity)
        linarith
      have hid : 2 * ((1 / (64 * (n : ℝ) ^ 2)) * (2 * (n : ℝ))) = 1 / (16 * (n : ℝ)) := by
        have hn0 : (n : ℝ) ≠ 0 := by linarith
        field_simp [hn0]
        ring
      have hsq : s₀ ^ 2 - ξ ^ 2 = (s₀ - ξ) * (s₀ + ξ) := by ring
      rw [hsq]
      linarith
    have hderiv_le : stepLogLowerDeriv n ξ ≤ 1 / (112 * (n : ℝ)) := by
      rw [stepLogLowerDeriv]
      have hden_pos : 0 < ξ * (ξ ^ 2 - 1) * (ξ ^ 2 - 1 + (n : ℝ)) := by positivity
      have hnum_eq : -2 * (ξ ^ 2 - s₀ ^ 2) = 2 * (s₀ ^ 2 - ξ ^ 2) := by ring
      rw [hnum_eq, div_le_iff₀ hden_pos]
      have h1 : (1 / (112 * (n : ℝ))) * 7 = 1 / (16 * (n : ℝ)) := by
        have hn0 : (n : ℝ) ≠ 0 := by linarith
        field_simp [hn0]
        norm_num
      have hnonneg : 0 ≤ 1 / (112 * (n : ℝ)) := by positivity
      nlinarith
    have hdrop_le : stepLogLower n s₀ - stepLogLower n s ≤ 1 / (1152 * (n : ℝ) ^ 3) := by
      have hsub_pos : 0 < s₀ - s := sub_pos.mpr hs_lt
      have hsub_le : s₀ - s ≤ 1 / (64 * (n : ℝ) ^ 2) := by linarith
      have hdiff_eq : stepLogLower n s₀ - stepLogLower n s =
          stepLogLowerDeriv n ξ * (s₀ - s) := by
        rw [hslope, div_mul_cancel₀ _ (ne_of_gt hsub_pos)]
      rw [hdiff_eq]
      have h1 : stepLogLowerDeriv n ξ * (s₀ - s) ≤
          (1 / (112 * (n : ℝ))) * (1 / (64 * (n : ℝ) ^ 2)) :=
        mul_le_mul hderiv_le hsub_le (le_of_lt hsub_pos) (by positivity)
      have h2 : (1 / (112 * (n : ℝ))) * (1 / (64 * (n : ℝ) ^ 2)) ≤
          1 / (1152 * (n : ℝ) ^ 3) := by
        have hlin : (1152 : ℝ) * (n : ℝ) ^ 3 ≤ (112 * (n : ℝ)) * (64 * (n : ℝ) ^ 2) := by
          nlinarith
        have hid : (1 / (112 * (n : ℝ))) * (1 / (64 * (n : ℝ) ^ 2)) =
            1 / ((112 * (n : ℝ)) * (64 * (n : ℝ) ^ 2)) := by ring
        rw [hid]
        exact one_div_le_one_div_of_le (by positivity) hlin
      exact le_trans h1 h2
    change 1 / (2 * (n : ℝ) ^ 2) + 1 / (576 * (n : ℝ) ^ 3) < stepLogLower n s₀ at hbase
    have h576 : 1 / (1152 * (n : ℝ) ^ 3) =
        1 / (576 * (n : ℝ) ^ 3) - 1 / (1152 * (n : ℝ) ^ 3) := by ring
    linarith
  · have hpos : 1 / (1152 * (n : ℝ) ^ 3) < 1 / (576 * (n : ℝ) ^ 3) := by
      refine one_div_lt_one_div_of_lt (by positivity) ?_
      nlinarith
    linarith
  · have hmvt : ∃ ξ ∈ Set.Ioo s₀ s,
        stepLogLowerDeriv n ξ = (stepLogLower n s - stepLogLower n s₀) / (s - s₀) := by
      refine exists_hasDerivAt_eq_slope (stepLogLower n) (stepLogLowerDeriv n) hs_gt ?_ ?_
      · intro x hx
        exact (hasDerivAt_stepLogLower hn (by linarith [hx.1])).continuousAt.continuousWithinAt
      · intro x hx
        exact hasDerivAt_stepLogLower hn (by linarith [hx.1])
    rcases hmvt with ⟨ξ, hξ, hslope⟩
    have hξ_lo : s₀ ≤ ξ := le_of_lt hξ.1
    have hξ_hi : ξ ≤ s₀ + 1 / (16 * (n : ℝ) ^ 2) := by linarith [hξ.2]
    have hden_ge : 36 ≤ ξ * (ξ ^ 2 - 1) * (ξ ^ 2 - 1 + (n : ℝ)) := by
      have hξ2 : 2 ≤ ξ := by linarith
      have hξsq : 3 ≤ ξ ^ 2 - 1 := by nlinarith
      have hξsqn : 6 ≤ ξ ^ 2 - 1 + (n : ℝ) := by linarith
      have hprod1 : 6 ≤ ξ * (ξ ^ 2 - 1) := by nlinarith
      nlinarith
    have hnum_le : 2 * (ξ ^ 2 - s₀ ^ 2) ≤ 1 / (4 * (n : ℝ)) := by
      have hd2 : ξ - s₀ ≤ 1 / (16 * (n : ℝ) ^ 2) := by linarith
      have hsum_le : ξ + s₀ ≤ 2 * (n : ℝ) := by
        have hsmall : 1 / (16 * (n : ℝ) ^ 2) ≤ 2 := by
          have : (1 : ℝ) ≤ 32 * (n : ℝ) ^ 2 := by nlinarith
          rw [div_le_iff₀ (by positivity)]
          linarith
        dsimp [s₀] at *
        linarith
      have hprod_le : (ξ - s₀) * (ξ + s₀) ≤ (1 / (16 * (n : ℝ) ^ 2)) * (2 * (n : ℝ)) :=
        mul_le_mul hd2 hsum_le (by linarith) (by positivity)
      have hid : 2 * ((1 / (16 * (n : ℝ) ^ 2)) * (2 * (n : ℝ))) = 1 / (4 * (n : ℝ)) := by
        have hn0 : (n : ℝ) ≠ 0 := by linarith
        field_simp [hn0]
        ring
      have hsq : ξ ^ 2 - s₀ ^ 2 = (ξ - s₀) * (ξ + s₀) := by ring
      rw [hsq]
      linarith
    have hderiv_ge : -(1 / (144 * (n : ℝ))) ≤ stepLogLowerDeriv n ξ := by
      rw [stepLogLowerDeriv]
      have hξ2 : 2 ≤ ξ := by linarith
      have hξsq : 3 ≤ ξ ^ 2 - 1 := by nlinarith
      have hξsqn : 6 ≤ ξ ^ 2 - 1 + (n : ℝ) := by linarith
      have hden_pos : 0 < ξ * (ξ ^ 2 - 1) * (ξ ^ 2 - 1 + (n : ℝ)) := by positivity
      have h1 : (-2 * (ξ ^ 2 - s₀ ^ 2)) / (ξ * (ξ ^ 2 - 1) * (ξ ^ 2 - 1 + (n : ℝ))) ≥
          -(1 / (4 * (n : ℝ))) / 36 := by
        rw [ge_iff_le, div_le_div_iff₀ (by norm_num) hden_pos]
        have hnonpos : -(1 / (4 * (n : ℝ))) ≤ 0 := by
          have : 0 ≤ 1 / (4 * (n : ℝ)) := by positivity
          linarith
        nlinarith
      have h2 : -(1 / (4 * (n : ℝ))) / 36 = -(1 / (144 * (n : ℝ))) := by ring
      linarith
    have hdiff_ge : -(1 / (1152 * (n : ℝ) ^ 3)) ≤ stepLogLower n s - stepLogLower n s₀ := by
      have hsub_pos : 0 < s - s₀ := sub_pos.mpr hs_gt
      have hsub_le : s - s₀ ≤ 1 / (16 * (n : ℝ) ^ 2) := by linarith
      have hdiff_eq : stepLogLower n s - stepLogLower n s₀ =
          stepLogLowerDeriv n ξ * (s - s₀) := by
        rw [hslope, div_mul_cancel₀ _ (ne_of_gt hsub_pos)]
      rw [hdiff_eq]
      have h1 : -(1 / (144 * (n : ℝ))) * (s - s₀) ≤ stepLogLowerDeriv n ξ * (s - s₀) :=
        mul_le_mul_of_nonneg_right hderiv_ge (le_of_lt hsub_pos)
      have h2 : -(1 / (144 * (n : ℝ))) * (1 / (16 * (n : ℝ) ^ 2)) ≤
          -(1 / (144 * (n : ℝ))) * (s - s₀) := by
        have hneg_le : -(1 / (144 * (n : ℝ))) ≤ 0 := by
          have : 0 ≤ 1 / (144 * (n : ℝ)) := by positivity
          linarith
        exact mul_le_mul_of_nonpos_left hsub_le hneg_le
      have h3 : -(1 / (144 * (n : ℝ))) * (1 / (16 * (n : ℝ) ^ 2)) =
          -(1 / (2304 * (n : ℝ) ^ 3)) := by ring
      have h4 : -(1 / (1152 * (n : ℝ) ^ 3)) ≤ -(1 / (2304 * (n : ℝ) ^ 3)) := by
        have : 1 / (2304 * (n : ℝ) ^ 3) ≤ 1 / (1152 * (n : ℝ) ^ 3) :=
          one_div_le_one_div_of_le (by positivity) (by nlinarith)
        linarith
      linarith
    have h576 : 1 / (1152 * (n : ℝ) ^ 3) =
        1 / (576 * (n : ℝ) ^ 3) - 1 / (1152 * (n : ℝ) ^ 3) := by ring
    linarith

/-- Two-sided perturbation robustness of the single-step gain: for $n \ge 3$ and any
$s \in [n - 1 - \frac{1}{64 n^2}, n - 1 + \frac{1}{16 n^2}]$, the logarithmic gain satisfies
$\ln \lambda > \frac{1}{2 n^2} + \frac{1}{1152 n^3}$. -/
theorem log_gainFactor_perturbed_symm_gt {m n : ℕ} (hn : 3 ≤ n) {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : IsUnit (dualMatrix B A))
    {i : Fin m} {j : Fin n} {s : ℝ}
    (hs_lo : (n : ℝ) - 1 - 1 / (64 * (n : ℝ) ^ 2) ≤ s)
    (hs_hi : s ≤ (n : ℝ) - 1 + 1 / (16 * (n : ℝ) ^ 2))
    (hav_pos : 0 < A i ⬝ᵥ simplexVertex B A j)
    (hav_sum : A i ⬝ᵥ simplexVertexSum B A ≤ 0)
    (hav_max : ∀ k : Fin n, A i ⬝ᵥ simplexVertex B A k ≤ A i ⬝ᵥ simplexVertex B A j)
    (hd : ∀ k : Fin n, dualWeights B A k ≠ 0) :
    1 / (2 * (n : ℝ) ^ 2) + 1 / (1152 * (n : ℝ) ^ 3) < Real.log (gainFactor B A i j s) := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h64 : (576 : ℝ) ≤ 64 * (n : ℝ) ^ 2 := by nlinarith
  have hinv : 1 / (64 * (n : ℝ) ^ 2) ≤ 1 / 576 :=
    one_div_le_one_div_of_le (by norm_num) h64
  have hs_gt1 : 1 < s := by linarith
  exact lt_of_lt_of_le (stepLogLower_perturbed_symm_gt hn hs_lo hs_hi)
    (log_gainFactor_ge hC hs_gt1 hav_pos hav_sum hav_max hd)

/-- Step-scale rounding robustness ($O(l)$ significant bits): when $n \ge 3$ (with $n < 2^l$ in the
integer bit-length regime, so relative error $1 / (64 n^3) > 2^{-(6 + 3l)}$ uses $O(l)$ bits),
replacing the nominal step scale $t_0 = ((n - 1)^2 - 1)(a_i \cdot v_j)$ by any approximation
$\tilde{t}$ with $|\tilde{t} - t_0| \le t_0 / (64 n^3)$ produces an effective parameter
$\tilde{s} = \sqrt{1 + \tilde{t} / (a_i \cdot v_j)}$ satisfying $|\tilde{s} - (n - 1)| \le
\frac{1}{64 n^2}$ and preserving $\ln \lambda(\tilde{s}) > \frac{1}{2 n^2} +
\frac{1}{1152 n^3}$ (and hence $> \frac{1}{2 n^2}$). -/
theorem log_gainFactor_rounded_stepScale_gt {m n : ℕ} (hn : 3 ≤ n) {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : IsUnit (dualMatrix B A))
    {i : Fin m} {j : Fin n} {t_tilde : ℝ}
    (hav_pos : 0 < A i ⬝ᵥ simplexVertex B A j)
    (hav_sum : A i ⬝ᵥ simplexVertexSum B A ≤ 0)
    (hav_max : ∀ k : Fin n, A i ⬝ᵥ simplexVertex B A k ≤ A i ⬝ᵥ simplexVertex B A j)
    (hd : ∀ k : Fin n, dualWeights B A k ≠ 0)
    (ht : |t_tilde - stepScale B A i j ((n : ℝ) - 1)| ≤
      stepScale B A i j ((n : ℝ) - 1) / (64 * (n : ℝ) ^ 3)) :
    let s_tilde : ℝ := Real.sqrt (1 + t_tilde / (A i ⬝ᵥ simplexVertex B A j))
    stepScale B A i j s_tilde = t_tilde ∧
    stepMatrix B A i j s_tilde =
      B + (t_tilde * dualWeights B A j)⁻¹ • Matrix.single j i 1 ∧
    |s_tilde - ((n : ℝ) - 1)| ≤ 1 / (64 * (n : ℝ) ^ 2) ∧
    1 / (2 * (n : ℝ) ^ 2) + 1 / (1152 * (n : ℝ) ^ 3) <
      Real.log (gainFactor B A i j s_tilde) := by
  intro s_tilde
  set s₀ : ℝ := (n : ℝ) - 1 with hs₀_def
  set av : ℝ := A i ⬝ᵥ simplexVertex B A j
  set t₀ : ℝ := stepScale B A i j s₀
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs₀2 : 2 ≤ s₀ := by linarith [hs₀_def]
  have hs₀_pos : 0 < s₀ := by linarith
  have hs₀_sq : 4 ≤ s₀ ^ 2 := by nlinarith
  have hav_ne : av ≠ 0 := ne_of_gt hav_pos
  have ht₀_eq : t₀ = (s₀ ^ 2 - 1) * av := stepScale_def B A i j s₀
  have hdiv_bound : |t_tilde - t₀| / av ≤ (s₀ ^ 2 - 1) / (64 * (n : ℝ) ^ 3) := by
    have h1 := (div_le_div_iff_of_pos_right hav_pos).mpr ht
    have h2 : t₀ / (64 * (n : ℝ) ^ 3) / av = (s₀ ^ 2 - 1) / (64 * (n : ℝ) ^ 3) := by
      rw [ht₀_eq]
      field_simp [hav_ne]
    rwa [h2] at h1
  have hrad_eq : 1 + t_tilde / av = s₀ ^ 2 + (t_tilde - t₀) / av := by
    rw [ht₀_eq]
    field_simp [hav_ne]
    ring
  have hden_ge : (1728 : ℝ) ≤ 64 * (n : ℝ) ^ 3 := by nlinarith
  have h1728 : (s₀ ^ 2 - 1) / (64 * (n : ℝ) ^ 3) ≤ (s₀ ^ 2 - 1) / 1728 :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) hden_ge
  have hrad_gt : (9 : ℝ) / 4 < 1 + t_tilde / av := by
    have hlow : -((s₀ ^ 2 - 1) / 1728) ≤ (t_tilde - t₀) / av := by
      have hdiv_abs : |(t_tilde - t₀) / av| ≤ (s₀ ^ 2 - 1) / (64 * (n : ℝ) ^ 3) := by
        rwa [abs_div, abs_of_pos hav_pos]
      exact (abs_le.mp (le_trans hdiv_abs h1728)).1
    linarith
  have hrad_nonneg : 0 ≤ 1 + t_tilde / av := by linarith
  have hs_sq : s_tilde ^ 2 = 1 + t_tilde / av := Real.sq_sqrt hrad_nonneg
  have hstepScale : stepScale B A i j s_tilde = t_tilde := by
    rw [stepScale_def]
    change (s_tilde ^ 2 - 1) * av = t_tilde
    rw [hs_sq]
    field_simp [hav_ne]
    ring
  have hstepMatrix : stepMatrix B A i j s_tilde =
      B + (t_tilde * dualWeights B A j)⁻¹ • Matrix.single j i 1 := by
    rw [stepMatrix_def, hstepScale]
  have hs_tilde_gt : (3 : ℝ) / 2 < s_tilde := by
    have hs_nonneg : 0 ≤ s_tilde := Real.sqrt_nonneg _
    nlinarith
  have hsum_gt : s₀ < s_tilde + s₀ := by linarith
  have hsum_pos : 0 < s_tilde + s₀ := by linarith
  have hsq_diff : (s_tilde - s₀) * (s_tilde + s₀) = (t_tilde - t₀) / av := by
    have : (s_tilde - s₀) * (s_tilde + s₀) = s_tilde ^ 2 - s₀ ^ 2 := by ring
    rw [this, hs_sq, hrad_eq]
    ring
  have habs_prod : |s_tilde - s₀| * (s_tilde + s₀) ≤ s₀ ^ 2 / (64 * (n : ℝ) ^ 3) := by
    have h1 : |s_tilde - s₀| * (s_tilde + s₀) = |(t_tilde - t₀) / av| := by
      rw [← abs_of_pos hsum_pos, ← abs_mul, hsq_diff]
    have h2 : |(t_tilde - t₀) / av| ≤ (s₀ ^ 2 - 1) / (64 * (n : ℝ) ^ 3) := by
      rwa [abs_div, abs_of_pos hav_pos]
    have h3 : (s₀ ^ 2 - 1) / (64 * (n : ℝ) ^ 3) ≤ s₀ ^ 2 / (64 * (n : ℝ) ^ 3) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  have habs_s0 : |s_tilde - s₀| * s₀ ≤ s₀ ^ 2 / (64 * (n : ℝ) ^ 3) := by
    have hle : |s_tilde - s₀| * s₀ ≤ |s_tilde - s₀| * (s_tilde + s₀) :=
      mul_le_mul_of_nonneg_left (le_of_lt hsum_gt) (abs_nonneg _)
    exact le_trans hle habs_prod
  have hs_abs_le : |s_tilde - s₀| ≤ 1 / (64 * (n : ℝ) ^ 2) := by
    have h1 : |s_tilde - s₀| ≤ s₀ / (64 * (n : ℝ) ^ 3) := by
      rw [le_div_iff₀ (by positivity)]
      have hmul : |s_tilde - s₀| * (64 * (n : ℝ) ^ 3) * s₀ =
          (|s_tilde - s₀| * s₀) * (64 * (n : ℝ) ^ 3) := by ring
      have hle_mul := mul_le_mul_of_nonneg_right habs_s0 (by positivity : 0 ≤ 64 * (n : ℝ) ^ 3)
      rw [div_mul_cancel₀ _ (by positivity)] at hle_mul
      nlinarith
    have h2 : s₀ / (64 * (n : ℝ) ^ 3) ≤ (n : ℝ) / (64 * (n : ℝ) ^ 3) :=
      div_le_div_of_nonneg_right (by linarith [hs₀_def]) (by positivity)
    have h3 : (n : ℝ) / (64 * (n : ℝ) ^ 3) = 1 / (64 * (n : ℝ) ^ 2) := by
      have hn0 : (n : ℝ) ≠ 0 := by linarith
      field_simp [hn0]
    linarith
  have hs_lo : (n : ℝ) - 1 - 1 / (64 * (n : ℝ) ^ 2) ≤ s_tilde := by
    have := (abs_le.mp hs_abs_le).1
    dsimp [s₀] at this
    linarith
  have hs_hi : s_tilde ≤ (n : ℝ) - 1 + 1 / (16 * (n : ℝ) ^ 2) := by
    have h1 := (abs_le.mp hs_abs_le).2
    have h2 : 1 / (64 * (n : ℝ) ^ 2) ≤ 1 / (16 * (n : ℝ) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    dsimp [s₀] at h1
    linarith
  exact ⟨hstepScale, hstepMatrix, hs_abs_le,
    log_gainFactor_perturbed_symm_gt hn hC hs_lo hs_hi hav_pos hav_sum hav_max hd⟩

/-! ### Determinant Potential Growth and Hadamard/AM-GM Upper Bound -/

/-- Multiplicative update $\det(D' C') = \lambda \det(D C)$ for the scaled dual determinant. -/
theorem scaledDualDet_step_eq {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : IsUnit (dualMatrix B A))
    (i : Fin m) (j : Fin n) (s : ℝ)
    (hd : ∀ k : Fin n, dualWeights B A k ≠ 0) :
    scaledDualDet (stepMatrix B A i j s) A = gainFactor B A i j s * scaledDualDet B A := by
  rw [scaledDualDet_def, scaledDualDet_def, gainFactor_def, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal, Matrix.det_diagonal]
  have hprod : ∏ k : Fin n, dualWeights (stepMatrix B A i j s) A k =
      (∏ k : Fin n, weightRatio B A i j s k) * (∏ k : Fin n, dualWeights B A k) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [weightRatio_def, div_mul_cancel₀ _ (hd k)]
  have hdetC : (dualMatrix B A).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hC).ne_zero
  have hdet_eq : (dualMatrix (stepMatrix B A i j s) A).det =
      ((dualMatrix (stepMatrix B A i j s) A).det / (dualMatrix B A).det) *
        (dualMatrix B A).det :=
    (div_mul_cancel₀ _ hdetC).symm
  rw [hprod]
  conv_lhs =>
    rhs
    rw [hdet_eq]
  ring

/-- Absolute-value update $|\det(D' C')| = \lambda |\det(D C)|$ when $\lambda > 0$. -/
theorem abs_scaledDualDet_step_eq {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : IsUnit (dualMatrix B A))
    {i : Fin m} {j : Fin n} {s : ℝ}
    (hlam : 0 < gainFactor B A i j s)
    (hd : ∀ k : Fin n, dualWeights B A k ≠ 0) :
    |scaledDualDet (stepMatrix B A i j s) A| =
      gainFactor B A i j s * |scaledDualDet B A| := by
  rw [scaledDualDet_step_eq hC i j s hd, abs_mul, abs_of_pos hlam]

/-- Single-step logarithmic growth
$\ln|\det(D' C')| > \ln|\det(D C)| + \frac{1}{2 n^2}$ for $n \ge 3$ and
$s \in [n - 1, n - 1 + \frac{1}{8 n^2}]$. -/
theorem log_abs_scaledDualDet_step_gt {m n : ℕ} (hn : 3 ≤ n) {B : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hC : IsUnit (dualMatrix B A))
    {i : Fin m} {j : Fin n} {s : ℝ}
    (hs_lo : (n : ℝ) - 1 ≤ s) (hs_hi : s ≤ (n : ℝ) - 1 + 1 / (8 * (n : ℝ) ^ 2))
    (hav_pos : 0 < A i ⬝ᵥ simplexVertex B A j)
    (hav_sum : A i ⬝ᵥ simplexVertexSum B A ≤ 0)
    (hav_max : ∀ k : Fin n, A i ⬝ᵥ simplexVertex B A k ≤ A i ⬝ᵥ simplexVertex B A j)
    (hd : ∀ k : Fin n, dualWeights B A k ≠ 0) :
    Real.log |scaledDualDet B A| + 1 / (2 * (n : ℝ) ^ 2) <
      Real.log |scaledDualDet (stepMatrix B A i j s) A| := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs_gt1 : 1 < s := by linarith
  have hlam_pos : 0 < gainFactor B A i j s :=
    gainFactor_pos hC hs_gt1 hav_pos hav_sum hav_max hd
  have hdet_ne : scaledDualDet B A ≠ 0 := by
    rw [scaledDualDet_def, Matrix.det_mul, Matrix.det_diagonal]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hd k) ?_
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hC).ne_zero
  have habs_pos : 0 < |scaledDualDet B A| := abs_pos.mpr hdet_ne
  rw [abs_scaledDualDet_step_eq hC hlam_pos hd,
    Real.log_mul (ne_of_gt hlam_pos) (ne_of_gt habs_pos)]
  have hgain := log_gainFactor_perturbed_gt hn hC hs_lo hs_hi hav_pos hav_sum hav_max hd
  linarith

/-- Hadamard and AM-GM determinant upper bound: for an $m \times n$ integer matrix $A$ with
$1 \le n < 2^l$, $|A_{r, c}| < 2^l$, $L = n l$, and any nonnegative $B$ with positive dual
weights $d > \mathbf{0}$ and nonsingular $C = B A$,
$\ln(n! |\det(D C)|) < n \ln(b \cdot \mathbf{1}) + 3 L$. -/
theorem log_factorial_mul_abs_scaledDualDet_lt {m n l : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ l)
    (hnl : n < 2 ^ l) {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : ∀ (r : Fin m) (c : Fin n), |A r c| < (2 : ℤ) ^ l)
    {B : Matrix (Fin n) (Fin m) ℝ} (hB : ∀ (r : Fin n) (c : Fin m), 0 ≤ B r c)
    (hC : IsUnit (dualMatrix B (intToRealMatrix A)))
    (hd : ∀ k : Fin n, 0 < dualWeights B (intToRealMatrix A) k)
    (hb_pos : 0 < ∑ r : Fin m, primalMultiplier B (intToRealMatrix A) r) :
    Real.log ((Nat.factorial n : ℝ) * |scaledDualDet B (intToRealMatrix A)|) <
      (n : ℝ) * Real.log (∑ r : Fin m, primalMultiplier B (intToRealMatrix A) r) +
        3 * ((n * l : ℕ) : ℝ) := by
  set A_R : Matrix (Fin m) (Fin n) ℝ := intToRealMatrix A
  set d : Fin n → ℝ := dualWeights B A_R
  set M : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d * dualMatrix B A_R
  let w : Fin n → ℝ := fun k ↦ ∑ r : Fin m, d k * B k r
  have hw_nonneg : ∀ k : Fin n, 0 ≤ w k := fun k ↦
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (le_of_lt (hd k)) (hB k r)
  have hA_bound : ∀ (r : Fin m) (c : Fin n), |A_R r c| ≤ (2 : ℝ) ^ l := by
    intro r c
    have hlt : (|A r c| : ℝ) < ((2 : ℤ) ^ l : ℝ) := by exact_mod_cast hA r c
    have habs : |A_R r c| = (|A r c| : ℝ) := by
      simp [A_R, intToRealMatrix_apply]
    rw [habs]
    exact_mod_cast le_of_lt hlt
  have hrow_bound : ∀ k : Fin n, ∑ c : Fin n, |M k c| ≤ (n : ℝ) * (2 : ℝ) ^ l * w k := by
    intro k
    have hentry : ∀ c : Fin n, |M k c| ≤ w k * (2 : ℝ) ^ l := by
      intro c
      have hM : M k c = ∑ r : Fin m, (d k * B k r) * A_R r c := by
        dsimp [M]
        rw [Matrix.mul_apply, Finset.sum_eq_single k]
        · simp [dualMatrix_apply, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
        · intro j _ hjk
          simp [Matrix.diagonal_apply_ne d hjk.symm]
        · intro hk
          exact False.elim (hk (Finset.mem_univ k))
      rw [hM]
      calc
        |∑ r : Fin m, (d k * B k r) * A_R r c|
            ≤ ∑ r : Fin m, |(d k * B k r) * A_R r c| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ r : Fin m, (d k * B k r) * |A_R r c| := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (mul_nonneg (le_of_lt (hd k)) (hB k r))]
        _ ≤ ∑ r : Fin m, (d k * B k r) * (2 : ℝ) ^ l := by
              refine Finset.sum_le_sum fun r _ ↦ ?_
              exact mul_le_mul_of_nonneg_left (hA_bound r c)
                (mul_nonneg (le_of_lt (hd k)) (hB k r))
        _ = w k * (2 : ℝ) ^ l := by
              dsimp [w]
              rw [← Finset.sum_mul]
    calc
      ∑ c : Fin n, |M k c| ≤ ∑ _c : Fin n, w k * (2 : ℝ) ^ l :=
        Finset.sum_le_sum fun c _ ↦ hentry c
      _ = (n : ℝ) * (2 : ℝ) ^ l * w k := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hadamard : |scaledDualDet B A_R| ≤ ∏ k : Fin n, ((n : ℝ) * (2 : ℝ) ^ l * w k) := by
    rw [scaledDualDet_def]
    refine le_trans (Matrix.abs_det_le_prod_sum_abs M) ?_
    exact Finset.prod_le_prod₀ (fun k _ ↦ Finset.sum_nonneg fun c _ ↦ abs_nonneg _)
      (fun k _ ↦ hrow_bound k)
  have hsum_w : ∑ k : Fin n, w k = ∑ r : Fin m, primalMultiplier B A_R r := by
    dsimp [w]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [primalMultiplier_def, d, Matrix.vecMul, dotProduct]
  have hamgm : ∏ k : Fin n, w k ≤
      ((∑ r : Fin m, primalMultiplier B A_R r) / (n : ℝ)) ^ n := by
    have hsum_eq : ∑ k : Fin n, (1 : ℝ) * w k =
        ∑ r : Fin m, primalMultiplier B A_R r := by
      simpa using hsum_w
    have hpow := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin n))
      (fun _ ↦ (n : ℝ)⁻¹) w (fun _ _ ↦ by positivity)
      (by
        simp [Finset.sum_const, nsmul_eq_mul]
        field_simp)
      (fun k _ ↦ hw_nonneg k)
    have hprod_pow : (∏ k : Fin n, w k ^ (n : ℝ)⁻¹) ^ n = ∏ k : Fin n, w k := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hw_nonneg k)]
      simp [show (n : ℝ) ≠ 0 by positivity]
    have harith : (∑ k : Fin n, (n : ℝ)⁻¹ * w k) =
        (∑ r : Fin m, primalMultiplier B A_R r) / (n : ℝ) := by
      rw [← Finset.mul_sum, hsum_w, inv_mul_eq_div]
    rw [harith] at hpow
    have hle := pow_le_pow_left₀ (Finset.prod_nonneg fun k _ ↦ Real.rpow_nonneg (hw_nonneg k) _)
      hpow n
    rwa [hprod_pow] at hle
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hdet_bound : |scaledDualDet B A_R| ≤
      (2 : ℝ) ^ (n * l) * (∑ r : Fin m, primalMultiplier B A_R r) ^ n := by
    calc
      |scaledDualDet B A_R|
          ≤ ∏ k : Fin n, ((n : ℝ) * (2 : ℝ) ^ l * w k) := hadamard
      _ = ((n : ℝ) * (2 : ℝ) ^ l) ^ n * ∏ k : Fin n, w k := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ((n : ℝ) * (2 : ℝ) ^ l) ^ n *
            ((∑ r : Fin m, primalMultiplier B A_R r) / (n : ℝ)) ^ n :=
            mul_le_mul_of_nonneg_left hamgm (by positivity)
      _ = (2 : ℝ) ^ (n * l) * (∑ r : Fin m, primalMultiplier B A_R r) ^ n := by
            rw [mul_pow, div_pow, ← pow_mul, mul_comm l n]
            field_simp [hn_ne]
  have hfact_lt : (Nat.factorial n : ℝ) < (2 : ℝ) ^ (n * l) := by
    have hfact_le : Nat.factorial n ≤ n ^ n := Nat.factorial_le_pow n
    have hfact_le_r : (Nat.factorial n : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast hfact_le
    have hnl_r : (n : ℝ) < (2 : ℝ) ^ l := by exact_mod_cast hnl
    have hpow_lt : (n : ℝ) ^ n < ((2 : ℝ) ^ l) ^ n :=
      pow_lt_pow_left₀ hnl_r (by positivity) (by omega)
    rw [← pow_mul, mul_comm l n] at hpow_lt
    exact lt_of_le_of_lt hfact_le_r hpow_lt
  have hexp_bound : (2 : ℝ) ^ (2 * (n * l)) < Real.exp (3 * ((n * l : ℕ) : ℝ)) := by
    have h2e : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hL_pos : 0 < 2 * (n * l) := by
      have : 0 < n * l := Nat.mul_pos (by omega) (by omega)
      omega
    have hpow_e : (2 : ℝ) ^ (2 * (n * l)) < (Real.exp 1) ^ (2 * (n * l)) :=
      pow_lt_pow_left₀ h2e (by norm_num) (by omega)
    rw [← Real.exp_nat_mul] at hpow_e
    have hL_ge : (1 : ℝ) ≤ ((n * l : ℕ) : ℝ) := by
      have : 1 ≤ n * l := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this
    have hcast : ((2 * (n * l) : ℕ) : ℝ) * 1 = 2 * ((n * l : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hcast] at hpow_e
    exact lt_trans hpow_e (Real.exp_lt_exp.mpr (by linarith))
  have hprod_lt : (Nat.factorial n : ℝ) * |scaledDualDet B A_R| <
      Real.exp (3 * ((n * l : ℕ) : ℝ)) *
        (∑ r : Fin m, primalMultiplier B A_R r) ^ n := by
    have hdet_ne : scaledDualDet B A_R ≠ 0 := by
      rw [scaledDualDet_def, Matrix.det_mul, Matrix.det_diagonal]
      refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ ne_of_gt (hd k)) ?_
      exact ((Matrix.isUnit_iff_isUnit_det _).mp hC).ne_zero
    have habs_pos : 0 < |scaledDualDet B A_R| := abs_pos.mpr hdet_ne
    have hb_pow_pos : 0 < (∑ r : Fin m, primalMultiplier B A_R r) ^ n := pow_pos hb_pos n
    calc
      (Nat.factorial n : ℝ) * |scaledDualDet B A_R|
          < (2 : ℝ) ^ (n * l) * |scaledDualDet B A_R| :=
            mul_lt_mul_of_pos_right hfact_lt habs_pos
      _ ≤ (2 : ℝ) ^ (n * l) * ((2 : ℝ) ^ (n * l) *
            (∑ r : Fin m, primalMultiplier B A_R r) ^ n) :=
            mul_le_mul_of_nonneg_left hdet_bound (by positivity)
      _ = (2 : ℝ) ^ (2 * (n * l)) * (∑ r : Fin m, primalMultiplier B A_R r) ^ n := by
            rw [two_mul, pow_add]
            ring
      _ < Real.exp (3 * ((n * l : ℕ) : ℝ)) *
            (∑ r : Fin m, primalMultiplier B A_R r) ^ n :=
            mul_lt_mul_of_pos_right hexp_bound hb_pow_pos
  have hlhs_pos : 0 < (Nat.factorial n : ℝ) * |scaledDualDet B A_R| := by
    have hdet_ne : scaledDualDet B A_R ≠ 0 := by
      rw [scaledDualDet_def, Matrix.det_mul, Matrix.det_diagonal]
      refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ ne_of_gt (hd k)) ?_
      exact ((Matrix.isUnit_iff_isUnit_det _).mp hC).ne_zero
    exact mul_pos (by positivity) (abs_pos.mpr hdet_ne)
  have hlog := Real.log_lt_log hlhs_pos hprod_lt
  rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (pow_pos hb_pos n)),
    Real.log_exp, Real.log_pow] at hlog
  linarith

/-! ### Multi-Step DMA Trajectory and $O(n^3 L)$ Iteration Bound -/

/-- Valid single standard step $B \mapsto B'$ of the Dual Matrix Algorithm with parameter
$s > 1$ in $[n - 1, n - 1 + \frac{1}{8 n^2}]$ and pivot $(i, j)$ maximizing $a_i \cdot v_k$ with
$a_i \cdot \mathbf{v} \le 0 < a_i \cdot v_j$. -/
def IsDmaStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B B' : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∃ (i : Fin m) (j : Fin n) (s : ℝ),
    1 < s ∧
    (n : ℝ) - 1 ≤ s ∧ s ≤ (n : ℝ) - 1 + 1 / (8 * (n : ℝ) ^ 2) ∧
    0 < A i ⬝ᵥ simplexVertex B A j ∧
    A i ⬝ᵥ simplexVertexSum B A ≤ 0 ∧
    (∀ k : Fin n, A i ⬝ᵥ simplexVertex B A k ≤ A i ⬝ᵥ simplexVertex B A j) ∧
    B' = stepMatrix B A i j s

theorem isDmaStep_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {B B' : Matrix (Fin n) (Fin m) ℝ} :
    IsDmaStep A B B' ↔
      ∃ (i : Fin m) (j : Fin n) (s : ℝ),
        1 < s ∧
        (n : ℝ) - 1 ≤ s ∧ s ≤ (n : ℝ) - 1 + 1 / (8 * (n : ℝ) ^ 2) ∧
        0 < A i ⬝ᵥ simplexVertex B A j ∧
        A i ⬝ᵥ simplexVertexSum B A ≤ 0 ∧
        (∀ k : Fin n, A i ⬝ᵥ simplexVertex B A k ≤ A i ⬝ᵥ simplexVertex B A j) ∧
        B' = stepMatrix B A i j s := Iff.rfl

/-- Valid $T$-step trajectory $B_0, B_1, \dots, B_T$ of the Dual Matrix Algorithm starting from
the initial selector $B_0 = B^o$. -/
def IsDmaRun {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (T : ℕ) (Bseq : ℕ → Matrix (Fin n) (Fin m) ℝ) : Prop :=
  Bseq 0 = initialSelector n m ∧ ∀ t < T, IsDmaStep A (Bseq t) (Bseq (t + 1))

theorem isDmaRun_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {T : ℕ} {Bseq : ℕ → Matrix (Fin n) (Fin m) ℝ} :
    IsDmaRun A T Bseq ↔
      Bseq 0 = initialSelector n m ∧ ∀ t < T, IsDmaStep A (Bseq t) (Bseq (t + 1)) := Iff.rfl

/-- Along any valid $T$-step DMA trajectory starting from nonsingular $B^o A$,
every iterate $B_t$ ($t \le T$) remains entrywise nonnegative with nonsingular $B_t A$ and
strictly positive dual weights $d_t > \mathbf{0}$. -/
theorem isDmaRun_invariants {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hC₀ : IsUnit (dualMatrix (initialSelector n m) A))
    {T : ℕ} {Bseq : ℕ → Matrix (Fin n) (Fin m) ℝ} (hrun : IsDmaRun A T Bseq) :
    ∀ t ≤ T,
      IsUnit (dualMatrix (Bseq t) A) ∧
      (∀ k : Fin n, 0 < dualWeights (Bseq t) A k) ∧
      (∀ (r : Fin n) (c : Fin m), 0 ≤ Bseq t r c) := by
  rcases isDmaRun_iff.mp hrun with ⟨hB0, hsteps⟩
  intro t
  induction t with
  | zero =>
    intro _
    rw [hB0]
    refine ⟨hC₀, ?_, initialSelector_nonneg n m⟩
    intro k
    rw [dualWeights_initialSelector A hC₀]
    norm_num
  | succ t ih =>
    intro ht
    obtain ⟨hCt, hdt, hBt⟩ := ih (Nat.le_of_succ_le ht)
    rcases isDmaStep_iff.mp (hsteps t (Nat.lt_of_succ_le ht)) with
      ⟨i, j, s, hs, _, _, hav_pos, _, hav_max, hB_eq⟩
    have habs : 1 < |s| := lt_of_lt_of_le hs (le_abs_self s)
    rw [hB_eq]
    refine ⟨isUnit_dualMatrix_step hCt habs (ne_of_gt (hdt j)) (ne_of_gt hav_pos), ?_, ?_⟩
    · intro k
      exact dualWeights_step_pos hCt hs (ne_of_gt (hdt j)) hav_pos (hdt k) (hav_max k)
    · intro r c
      exact stepMatrix_nonneg hBt hs (hdt j) hav_pos r c

/-- Multi-step logarithmic potential accumulation: after $T$ standard DMA steps ($n \ge 3$),
$\ln|\det(D_T C_T)| \ge \ln|\det(D_0 C_0)| + \frac{T}{2 n^2}$. -/
theorem log_abs_scaledDualDet_after_steps_ge {m n : ℕ} (hn : 3 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ}
    (hC₀ : IsUnit (dualMatrix (initialSelector n m) A))
    {T : ℕ} {Bseq : ℕ → Matrix (Fin n) (Fin m) ℝ} (hrun : IsDmaRun A T Bseq) :
    Real.log |scaledDualDet (initialSelector n m) A| + (T : ℝ) / (2 * (n : ℝ) ^ 2) ≤
      Real.log |scaledDualDet (Bseq T) A| := by
  have hinv := isDmaRun_invariants hC₀ hrun
  rcases isDmaRun_iff.mp hrun with ⟨hB0, hsteps⟩
  suffices hgen : ∀ t ≤ T,
      Real.log |scaledDualDet (initialSelector n m) A| + (t : ℝ) / (2 * (n : ℝ) ^ 2) ≤
        Real.log |scaledDualDet (Bseq t) A| from hgen T (le_refl T)
  intro t
  induction t with
  | zero =>
    intro _
    rw [hB0]
    simp
  | succ t ih =>
    intro ht
    have hprev := ih (Nat.le_of_succ_le ht)
    obtain ⟨hCt, hdt, _⟩ := hinv t (Nat.le_of_succ_le ht)
    rcases isDmaStep_iff.mp (hsteps t (Nat.lt_of_succ_le ht)) with
      ⟨i, j, s, _, hs_lo, hs_hi, hav_pos, hav_sum, hav_max, hB_eq⟩
    have hstep := log_abs_scaledDualDet_step_gt hn hCt hs_lo hs_hi hav_pos hav_sum hav_max
      (fun k ↦ ne_of_gt (hdt k))
    rw [← hB_eq] at hstep
    have hcast : ((t + 1 : ℕ) : ℝ) / (2 * (n : ℝ) ^ 2) =
        (t : ℝ) / (2 * (n : ℝ) ^ 2) + 1 / (2 * (n : ℝ) ^ 2) := by
      push_cast
      ring
    rw [hcast]
    linarith

/-- Explicit $O(n^3 L)$ step bound: along any valid DMA trajectory on an $l$-bit integer matrix
$A$ ($n \ge 3$, $n < 2^l$, $|A_{r, c}| < 2^l$, $L = n l$), while
$0 < b_T \cdot \mathbf{1} \le 4^L$, the iteration count satisfies $T < 2 n^2 (2 n + 3) L$. -/
theorem dma_steps_bound_of_primalMultiplier_le {m n l : ℕ} (hn : 3 ≤ n) (hl : 1 ≤ l)
    (hnl : n < 2 ^ l) {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : ∀ (r : Fin m) (c : Fin n), |A r c| < (2 : ℤ) ^ l)
    (hC₀ : IsUnit (dualMatrix (initialSelector n m) (intToRealMatrix A)))
    {T : ℕ} {Bseq : ℕ → Matrix (Fin n) (Fin m) ℝ}
    (hrun : IsDmaRun (intToRealMatrix A) T Bseq)
    (hb_pos : 0 < ∑ r : Fin m, primalMultiplier (Bseq T) (intToRealMatrix A) r)
    (hb_le : ∑ r : Fin m, primalMultiplier (Bseq T) (intToRealMatrix A) r ≤
      (4 : ℝ) ^ (n * l)) :
    (T : ℝ) < 2 * (n : ℝ) ^ 2 * (2 * (n : ℝ) + 3) * ((n * l : ℕ) : ℝ) := by
  set A_R : Matrix (Fin m) (Fin n) ℝ := intToRealMatrix A
  obtain ⟨hCT, hdT, hBT⟩ := isDmaRun_invariants hC₀ hrun T (le_refl T)
  have hacc := log_abs_scaledDualDet_after_steps_ge hn hC₀ hrun
  have hup := log_factorial_mul_abs_scaledDualDet_lt (by omega) hl hnl hA hBT hCT hdT hb_pos
  have hdet₀_ne : scaledDualDet (initialSelector n m) A_R ≠ 0 := by
    rw [scaledDualDet_def, Matrix.det_mul, Matrix.det_diagonal]
    refine mul_ne_zero ?_ (((Matrix.isUnit_iff_isUnit_det _).mp hC₀).ne_zero)
    exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ by
      rw [dualWeights_initialSelector A_R hC₀]
      norm_num
  have hfact_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by positivity
  have hlog_split :
      Real.log ((Nat.factorial n : ℝ) * |scaledDualDet (initialSelector n m) A_R|) =
        Real.log (Nat.factorial n : ℝ) + Real.log |scaledDualDet (initialSelector n m) A_R| :=
    Real.log_mul (ne_of_gt hfact_pos) (ne_of_gt (abs_pos.mpr hdet₀_ne))
  have hfact_ge1 : 0 ≤ Real.log (Nat.factorial n : ℝ) := by
    apply Real.log_nonneg
    have : 1 ≤ Nat.factorial n := Nat.factorial_pos n
    exact_mod_cast this
  have hlog_b_le : Real.log (∑ r : Fin m, primalMultiplier (Bseq T) A_R r) ≤
      2 * ((n * l : ℕ) : ℝ) := by
    have h1 := Real.log_le_log hb_pos hb_le
    have h4_eq : (4 : ℝ) ^ (n * l) = (2 : ℝ) ^ (2 * (n * l)) := by
      have : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [this, ← pow_mul]
    have h2e : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpow_e : (2 : ℝ) ^ (2 * (n * l)) < (Real.exp 1) ^ (2 * (n * l)) :=
      pow_lt_pow_left₀ h2e (by norm_num) (by
        have : 0 < n * l := Nat.mul_pos (by omega) (by omega)
        omega)
    rw [← Real.exp_nat_mul] at hpow_e
    have hcast : ((2 * (n * l) : ℕ) : ℝ) * 1 = 2 * ((n * l : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hcast] at hpow_e
    have hlog_exp : Real.log ((4 : ℝ) ^ (n * l)) ≤ 2 * ((n * l : ℕ) : ℝ) := by
      rw [h4_eq]
      exact le_of_lt ((Real.log_lt_iff_lt_exp (by positivity)).mpr hpow_e)
    linarith
  have hchain : Real.log ((Nat.factorial n : ℝ) * |scaledDualDet (initialSelector n m) A_R|) +
      (T : ℝ) / (2 * (n : ℝ) ^ 2) <
      (n : ℝ) * (2 * ((n * l : ℕ) : ℝ)) + 3 * ((n * l : ℕ) : ℝ) := by
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hmul_b : (n : ℝ) * Real.log (∑ r : Fin m, primalMultiplier (Bseq T) A_R r) ≤
        (n : ℝ) * (2 * ((n * l : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_b_le hn_nonneg
    change Real.log ((Nat.factorial n : ℝ) * |scaledDualDet (Bseq T) A_R|) <
      (n : ℝ) * Real.log (∑ r : Fin m, primalMultiplier (Bseq T) A_R r) +
        3 * ((n * l : ℕ) : ℝ) at hup
    have hdetT_ne : scaledDualDet (Bseq T) A_R ≠ 0 := by
      rw [scaledDualDet_def, Matrix.det_mul, Matrix.det_diagonal]
      refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ (hdT k).ne') ?_
      exact ((Matrix.isUnit_iff_isUnit_det _).mp hCT).ne_zero
    have hlog_split_T :
        Real.log ((Nat.factorial n : ℝ) * |scaledDualDet (Bseq T) A_R|) =
          Real.log (Nat.factorial n : ℝ) + Real.log |scaledDualDet (Bseq T) A_R| :=
      Real.log_mul (ne_of_gt hfact_pos) (ne_of_gt (abs_pos.mpr hdetT_ne))
    linarith
  have hinit_nonneg :
      0 ≤ Real.log ((Nat.factorial n : ℝ) * |scaledDualDet (initialSelector n m) A_R|) := by
    have hdet_int : ∃ z : ℤ, z ≠ 0 ∧ scaledDualDet (initialSelector n m) A_R = (z : ℝ) := by
      let B₀Z : Matrix (Fin n) (Fin m) ℤ :=
        Matrix.of fun (k : Fin n) (r : Fin m) ↦ if (k : ℕ) = (r : ℕ) then (1 : ℤ) else 0
      have hC_cast : dualMatrix (initialSelector n m) A_R = ((B₀Z * A).map Int.cast) := by
        ext r c
        simp only [dualMatrix_apply, Matrix.mul_apply, initialSelector_apply, A_R,
          intToRealMatrix_apply, Matrix.map_apply, B₀Z, Matrix.of_apply, Int.cast_sum,
          Int.cast_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs
        · simp
        · simp
      refine ⟨(B₀Z * A).det, ?_, ?_⟩
      · intro hz
        apply hdet₀_ne
        rw [scaledDualDet_def, Matrix.det_mul, Matrix.det_diagonal, hC_cast, ← Int.cast_det, hz]
        simp
      · rw [scaledDualDet_def, Matrix.det_mul, Matrix.det_diagonal]
        have hd_prod : ∏ k : Fin n, dualWeights (initialSelector n m) A_R k = 1 := by
          refine Finset.prod_eq_one fun k _ ↦ ?_
          rw [dualWeights_initialSelector A_R hC₀]
        rw [hd_prod, one_mul, hC_cast, ← Int.cast_det]
    rcases hdet_int with ⟨z, hz0, hz_eq⟩
    have habs_ge1 : (1 : ℝ) ≤ |scaledDualDet (initialSelector n m) A_R| := by
      rw [hz_eq, ← Int.cast_abs]
      have : (1 : ℤ) ≤ |z| := Int.one_le_abs hz0
      exact_mod_cast this
    have hfact_ge1' : (1 : ℝ) ≤ (Nat.factorial n : ℝ) := by
      have : 1 ≤ Nat.factorial n := Nat.factorial_pos n
      exact_mod_cast this
    apply Real.log_nonneg
    nlinarith
  have hdiv_lt : (T : ℝ) / (2 * (n : ℝ) ^ 2) <
      (2 * (n : ℝ) + 3) * ((n * l : ℕ) : ℝ) := by
    linarith
  have hden_pos : 0 < 2 * (n : ℝ) ^ 2 := by positivity
  rw [div_lt_iff₀ hden_pos] at hdiv_lt
  linarith

/-- Concrete $3 \times 4$ non-vacuity witness for `IsDmaRun` and
`dma_steps_bound_of_primalMultiplier_le`: on the $2$-bit integer matrix $A$ with rows
$e_0, e_1, e_2, (1, -2, -2)$, taking one standard DMA step at $(i, j, s) = (3, 0, 2)$ yields a
valid $1$-step trajectory with $0 < b_1 \cdot \mathbf{1} \le 4^{3 \cdot 2}$, so
`dma_steps_bound_of_primalMultiplier_le` applies without vacuity. -/
theorem dmaRun_nonvacuity_example :
    let A : Matrix (Fin 4) (Fin 3) ℤ :=
      Matrix.of ![ ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, -2, -2] ]
    let Bseq : ℕ → Matrix (Fin 3) (Fin 4) ℝ := fun t ↦
      match t with
      | 0 => initialSelector 3 4
      | _ + 1 => stepMatrix (initialSelector 3 4) (intToRealMatrix A) 3 0 2
    IsUnit (dualMatrix (initialSelector 3 4) (intToRealMatrix A)) ∧
    IsDmaRun (intToRealMatrix A) 1 Bseq ∧
    0 < ∑ r : Fin 4, primalMultiplier (Bseq 1) (intToRealMatrix A) r ∧
    ∑ r : Fin 4, primalMultiplier (Bseq 1) (intToRealMatrix A) r ≤ (4 : ℝ) ^ (3 * 2) ∧
    (1 : ℝ) < 2 * (3 : ℝ) ^ 2 * (2 * (3 : ℝ) + 3) * ((3 * 2 : ℕ) : ℝ) := by
  intro A Bseq
  set AR : Matrix (Fin 4) (Fin 3) ℝ := intToRealMatrix A
  set B₀ : Matrix (Fin 3) (Fin 4) ℝ := initialSelector 3 4
  have hC₀_eq : dualMatrix B₀ AR = 1 := by
    ext r c
    fin_cases r
    all_goals
      fin_cases c
      all_goals simp [B₀, AR, A, dualMatrix_apply, Matrix.mul_apply, Fin.sum_univ_four]
  have hC₀ : IsUnit (dualMatrix B₀ AR) := by
    rw [hC₀_eq]
    exact isUnit_one
  have hV₀_eq : invDualMatrix B₀ AR = 1 := by
    rw [invDualMatrix_def, hC₀_eq, inv_one]
  have hd₀_eq : dualWeights B₀ AR = fun _ ↦ 1 :=
    dualWeights_initialSelector AR hC₀
  have hav0 : AR 3 ⬝ᵥ simplexVertex B₀ AR 0 = 1 := by
    simp [dotProduct, hd₀_eq, hV₀_eq, Matrix.one_apply, AR, A]
  have hav1 : AR 3 ⬝ᵥ simplexVertex B₀ AR 1 = -2 := by
    simp [dotProduct, hd₀_eq, hV₀_eq, Matrix.one_apply, AR, A]
  have hav2 : AR 3 ⬝ᵥ simplexVertex B₀ AR 2 = -2 := by
    simp [dotProduct, hd₀_eq, hV₀_eq, Matrix.one_apply, AR, A]
  have hav_sum : AR 3 ⬝ᵥ simplexVertexSum B₀ AR ≤ 0 := by
    rw [simplexVertexSum_def, dotProduct_sum, Fin.sum_univ_three, hav0, hav1, hav2]
    norm_num
  have hav_max : ∀ k : Fin 3, AR 3 ⬝ᵥ simplexVertex B₀ AR k ≤ AR 3 ⬝ᵥ simplexVertex B₀ AR 0 := by
    intro k
    fin_cases k
    all_goals simp [hav0, hav1, hav2]
    all_goals norm_num
  have hrun : IsDmaRun AR 1 Bseq := by
    refine ⟨rfl, fun t ht ↦ ?_⟩
    have ht0 : t = 0 := by omega
    subst ht0
    refine ⟨3, 0, 2, by norm_num, by norm_num, by norm_num, by linarith, hav_sum, hav_max, rfl⟩
  have hwr : ∀ k : Fin 3, dualWeights (Bseq 1) AR k = weightRatio B₀ AR 3 0 2 k := by
    intro k
    change dualWeights (stepMatrix B₀ AR 3 0 2) AR k = weightRatio B₀ AR 3 0 2 k
    rw [weightRatio_def, hd₀_eq, div_one]
  have hd1_0 : dualWeights (Bseq 1) AR 0 = 3 / 4 := by
    rw [hwr 0, weightRatio_pivot_eq hC₀ (by norm_num) (by simp [hd₀_eq]) (by linarith)]
    norm_num
  have hd1_1 : dualWeights (Bseq 1) AR 1 = 3 / 2 := by
    rw [hwr 1, weightRatio_eq hC₀ (by norm_num) (by simp [hd₀_eq]) (by linarith)
      (by simp [hd₀_eq]), hav0, hav1]
    norm_num
  have hd1_2 : dualWeights (Bseq 1) AR 2 = 3 / 2 := by
    rw [hwr 2, weightRatio_eq hC₀ (by norm_num) (by simp [hd₀_eq]) (by linarith)
      (by simp [hd₀_eq]), hav0, hav2]
    norm_num
  have hsum_b : ∑ r : Fin 4, primalMultiplier (Bseq 1) AR r = 4 := by
    have hB1 : Bseq 1 = stepMatrix B₀ AR 3 0 2 := rfl
    have ht_scale : stepScale B₀ AR 3 0 2 = 3 := by
      rw [stepScale_def, hav0]
      norm_num
    simp only [Fin.sum_univ_four, primalMultiplier_def, Matrix.vecMul, dotProduct,
      Fin.sum_univ_three, hd1_0, hd1_1, hd1_2]
    rw [hB1, stepMatrix_def, ht_scale, hd₀_eq]
    norm_num [B₀, Matrix.single_apply, initialSelector_apply]
  have hb_pos : 0 < ∑ r : Fin 4, primalMultiplier (Bseq 1) AR r := by linarith
  have hb_le : ∑ r : Fin 4, primalMultiplier (Bseq 1) AR r ≤ (4 : ℝ) ^ (3 * 2) := by
    rw [hsum_b]
    norm_num
  have hA_bound : ∀ (r : Fin 4) (c : Fin 3), |A r c| < (2 : ℤ) ^ 2 := by
    intro r c
    fin_cases r
    all_goals
      fin_cases c
      all_goals simp [A]
  have hbound := dma_steps_bound_of_primalMultiplier_le (n := 3) (l := 2) (le_refl 3)
    (by omega) (by norm_num) hA_bound hC₀ hrun hb_pos hb_le
  exact ⟨hC₀, hrun, hb_pos, hb_le, by simpa using hbound⟩

end Papers.arxiv_2101_00101
