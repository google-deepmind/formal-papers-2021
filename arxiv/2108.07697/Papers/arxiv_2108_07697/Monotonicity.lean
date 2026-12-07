module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keneth Adrian Precillas Dagal, Jose Arnaldo
   Bebita Dris, "On the quantity $I(q^k) + I(n^2)$ where $q^k n^2$ is an odd perfect number --
   Part II", arXiv:2108.07697 (v2), https://arxiv.org/abs/2108.07697. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2108_07697.DeficiencyAndGCD

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Monotonicity of $g(x) = I(q^x) + I(n^2)$ and Exponent Equivalence Theorems

Formalization of Subsection 3.1 (``) and the equivalence theorem of
Subsection 3.2 (``) in Dagal and Dris (`arXiv:2108.07697v2`):
* continuous interpolation functions $f_q(x) = 3 - g_q(x)$ (`excessDiff`) and
  $g_q(x) = \frac{q^{x+1}-1}{q^x(q-1)} + \frac{2 q^x(q-1)}{q^{x+1}-1}$ (`abundancySumFn`);
* partial-fraction decomposition, evaluation $g_q(1) = U(q)$, and limit
  $\lim_{x \to \infty} g_q(x) = L(q)$;
* exact derivative formula $f_q'(x) > 0$ and $g_q'(x) = -f_q'(x) < 0$ for $q \ge 5$ and $x > 0$,
  establishing strict antitonicity and intermediate-value invertibility of $g_q$ on $(0, \infty)$;
* equivalence between $k \ne 1$ and improving the upper bound $U(q)$
  (Theorem ``);
* equivalence between bounding $k \le e$ by an integer $e$ and improving the lower bound $L(q)$
  (Theorem ``).

## Main declarations

- `excessDiff`, `abundancySumFn`.
- `excessDiff_eq_three_sub`, `abundancySumFn_eq_partial_fraction`, `abundancySumFn_one`,
  `tendsto_abundancySumFn_atTop`.
- `hasDerivAt_excessDiff`, `hasDerivAt_abundancySumFn`, `deriv_excessDiff_pos`,
  `deriv_abundancySumFn_neg`, `strictAntiOn_abundancySumFn`, `existsUnique_abundancySumFn_eq`.
- `IsOddPerfectDecomp.improved_upperBound_iff_ne_one`,
  `IsOddPerfectDecomp.improved_lowerBound_iff_le_int`.

## Source correspondence

- `main.tex` (`arXiv:2108.07697v2`), Subsection 3.1
  (lines 197--238, Theorem ``) and Subsection 3.2 (lines 240--263,
  Theorem ``).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_07697

open Filter Topology
open scoped ArithmeticFunction.sigma

section ContinuousInterpolation

/-- Continuous excess function
$f_q(x) = \frac{(q^x - 1)(q^{x+1} - 2 q^x + 1)}{q^x (q - 1)(q^{x+1} - 1)}$
interpolating $3 - (I(q^k) + I(n^2))$ for real $x > 0$. -/
noncomputable def excessDiff (q x : ℝ) : ℝ :=
  ((q ^ x - 1) * (q ^ (x + 1) - 2 * q ^ x + 1)) /
    (q ^ x * (q - 1) * (q ^ (x + 1) - 1))

/-- Continuous abundancy-sum function
$g_q(x) = \frac{q^{x+1} - 1}{q^x (q - 1)} + \frac{2 q^x (q - 1)}{q^{x+1} - 1}$
interpolating $I(q^k) + I(n^2)$ for real $x > 0$. -/
noncomputable def abundancySumFn (q x : ℝ) : ℝ :=
  (q ^ (x + 1) - 1) / (q ^ x * (q - 1)) +
    (2 * q ^ x * (q - 1)) / (q ^ (x + 1) - 1)

/-- For $1 < q$ and $0 < x$, $f_q(x) = 3 - g_q(x)$. -/
theorem excessDiff_eq_three_sub {q x : ℝ} (hq : 1 < q) (hx : 0 < x) :
    excessDiff q x = 3 - abundancySumFn q x := by
  have hqx_ne : q ^ x ≠ 0 := (Real.rpow_pos_of_pos (by linarith) x).ne'
  have hq1_ne : q - 1 ≠ 0 := by linarith
  have hqx1_ne : q ^ (x + 1) - 1 ≠ 0 := by
    have : 1 < q ^ (x + 1) := Real.one_lt_rpow hq (by linarith)
    linarith
  have hsucc : q ^ (x + 1) = q ^ x * q := by
    rw [Real.rpow_add (by linarith), Real.rpow_one]
  rw [excessDiff, abundancySumFn]
  field_simp [hqx_ne, hq1_ne, hqx1_ne]
  rw [hsucc]
  ring

/-- Partial-fraction expansion of $g_q(x)$ for $1 < q$ and $0 < x$:
$$g_q(x) = \frac{3q^2 - 4q + 2}{q(q - 1)} +
\frac{2(q - 1)}{q(q^{x+1} - 1)} - \frac{1}{q^x (q - 1)}.$$ -/
theorem abundancySumFn_eq_partial_fraction {q x : ℝ} (hq : 1 < q) (hx : 0 < x) :
    abundancySumFn q x =
      (3 * q ^ 2 - 4 * q + 2) / (q * (q - 1)) +
        (2 * (q - 1)) / (q * (q ^ (x + 1) - 1)) -
        1 / (q ^ x * (q - 1)) := by
  have hq_ne : q ≠ 0 := by linarith
  have hqx_ne : q ^ x ≠ 0 := (Real.rpow_pos_of_pos (by linarith) x).ne'
  have hq1_ne : q - 1 ≠ 0 := by linarith
  have hqx1_ne : q ^ (x + 1) - 1 ≠ 0 := by
    have : 1 < q ^ (x + 1) := Real.one_lt_rpow hq (by linarith)
    linarith
  have hsucc : q ^ (x + 1) = q ^ x * q := by
    rw [Real.rpow_add (by linarith), Real.rpow_one]
  rw [abundancySumFn]
  field_simp [hq_ne, hqx_ne, hq1_ne, hqx1_ne]
  rw [hsucc]
  ring

/-- Partial-fraction expansion of $f_q(x)$ for $1 < q$ and $0 < x$:
$$f_q(x) = \frac{q - 2}{q(q - 1)} -
\frac{2(q - 1)}{q(q^{x+1} - 1)} + \frac{1}{q^x (q - 1)}.$$ -/
theorem excessDiff_eq_partial_fraction {q x : ℝ} (hq : 1 < q) (hx : 0 < x) :
    excessDiff q x =
      (q - 2) / (q * (q - 1)) -
        (2 * (q - 1)) / (q * (q ^ (x + 1) - 1)) +
        1 / (q ^ x * (q - 1)) := by
  rw [excessDiff_eq_three_sub hq hx, abundancySumFn_eq_partial_fraction hq hx]
  have hq_ne : q ≠ 0 := by linarith
  have hq1_ne : q - 1 ≠ 0 := by linarith
  field_simp [hq_ne, hq1_ne]
  ring

/-- Evaluation $g_q(1) = U(q)$ for $1 < q$. -/
theorem abundancySumFn_one {q : ℝ} (hq : 1 < q) :
    abundancySumFn q 1 = upperBoundU q := by
  have hq_ne : q ≠ 0 := by linarith
  have hq1_ne : q - 1 ≠ 0 := by linarith
  have hqp1_ne : q + 1 ≠ 0 := by linarith
  have h2 : q ^ ((1 : ℝ) + 1) = q ^ 2 := by
    rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  rw [abundancySumFn, upperBoundU_def, h2, Real.rpow_one]
  have hsq : q ^ 2 - 1 = (q - 1) * (q + 1) := by ring
  rw [hsq]
  field_simp [hq_ne, hq1_ne, hqp1_ne]
  ring

/-- On any odd perfect decomposition $m = q^k n^2$, $g_q(k) = I(q^k) + I(n^2)$. -/
theorem IsOddPerfectDecomp.abundancySumFn_natCast {m q k n : ℕ}
    (h : IsOddPerfectDecomp m q k n) :
    abundancySumFn (q : ℝ) (k : ℝ) =
      ((q ^ k).abundancyIndex : ℝ) + ((n ^ 2).abundancyIndex : ℝ) := by
  have hq_ge5 : (5 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr h.five_le_q
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr h.one_le_k
  rw [abundancySumFn_eq_partial_fraction (by linarith) hk_pos,
    h.abundancySum_eq_partial_fraction]
  have hp1 : (q : ℝ) ^ (k : ℝ) = (q : ℝ) ^ k := Real.rpow_natCast (q : ℝ) k
  have hp2 : (q : ℝ) ^ ((k : ℝ) + 1) = (q : ℝ) ^ (k + 1) := by
    rw [← Nat.cast_one, ← Nat.cast_add, Real.rpow_natCast]
  rw [hp1, hp2]

/-- Asymptotic limit $\lim_{x \to \infty} g_q(x) = L(q)$ for $1 < q$. -/
theorem tendsto_abundancySumFn_atTop {q : ℝ} (hq : 1 < q) :
    Tendsto (abundancySumFn q) atTop (nhds (lowerBoundL q)) := by
  have hq_pos : 0 < q := by linarith
  have hq_ne : q ≠ 0 := by linarith
  have hq1_ne : q - 1 ≠ 0 := by linarith
  have hlim_qx : Tendsto (fun x : ℝ ↦ q ^ x) atTop atTop :=
    tendsto_rpow_atTop_of_base_gt_one q hq
  have hlim_qx1 : Tendsto (fun x : ℝ ↦ q ^ (x + 1)) atTop atTop :=
    hlim_qx.comp (tendsto_id.atTop_add tendsto_const_nhds)
  have hlim_sub : Tendsto (fun x : ℝ ↦ q ^ (x + 1) - 1) atTop atTop :=
    hlim_qx1.atTop_add tendsto_const_nhds
  have hterm1 : Tendsto (fun x : ℝ ↦ (2 * (q - 1)) / (q * (q ^ (x + 1) - 1))) atTop (nhds 0) := by
    have hmul : Tendsto (fun x : ℝ ↦ q * (q ^ (x + 1) - 1)) atTop atTop :=
      Tendsto.const_mul_atTop hq_pos hlim_sub
    exact tendsto_const_nhds.div_atTop hmul
  have hterm2 : Tendsto (fun x : ℝ ↦ 1 / (q ^ x * (q - 1))) atTop (nhds 0) := by
    have hmul : Tendsto (fun x : ℝ ↦ q ^ x * (q - 1)) atTop atTop :=
      Tendsto.atTop_mul_const (by linarith) hlim_qx
    exact tendsto_const_nhds.div_atTop hmul
  have hsum_tendsto : Tendsto
      (fun x : ℝ ↦ (3 * q ^ 2 - 4 * q + 2) / (q * (q - 1)) +
        (2 * (q - 1)) / (q * (q ^ (x + 1) - 1)) -
        1 / (q ^ x * (q - 1))) atTop
      (nhds ((3 * q ^ 2 - 4 * q + 2) / (q * (q - 1)) + 0 - 0)) :=
    (tendsto_const_nhds.add hterm1).sub hterm2
  rw [add_zero, sub_zero, ← lowerBoundL_eq_rat hq_ne hq1_ne] at hsum_tendsto
  refine hsum_tendsto.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [abundancySumFn_eq_partial_fraction hq hx, lowerBoundL_eq_rat hq_ne hq1_ne]

/-- Exact derivative formula for $f_q(x) = 3 - g_q(x)$ at any $x > 0$ when $1 < q$:
$$f_q'(x) = \left(\frac{(q - 4) q^{2x+1} + 2 q^{x+1} + 2 q^{2x} - 1}
{q^x (q - 1)(q^{x+1} - 1)^2}\right) \ln q.$$ -/
theorem hasDerivAt_excessDiff {q x : ℝ} (hq : 1 < q) (hx : 0 < x) :
    HasDerivAt (excessDiff q)
      ((((q - 4) * q ^ (2 * x + 1) + 2 * q ^ (x + 1) + 2 * q ^ (2 * x) - 1) /
        (q ^ x * (q - 1) * (q ^ (x + 1) - 1) ^ 2)) * Real.log q) x := by
  have hq_pos : 0 < q := by linarith
  have hqx_pos : 0 < q ^ x := Real.rpow_pos_of_pos hq_pos x
  have hqx1_gt1 : 1 < q ^ (x + 1) := Real.one_lt_rpow hq (by linarith)
  have hq1_ne : q - 1 ≠ 0 := by linarith
  have hqx1_ne : q ^ (x + 1) - 1 ≠ 0 := by linarith
  have hd_qx : HasDerivAt (fun t : ℝ ↦ q ^ t) (q ^ x * Real.log q) x := by
    simpa [mul_comm] using (hasDerivAt_id x).const_rpow hq_pos
  have hd_qx1 : HasDerivAt (fun t : ℝ ↦ q ^ (t + 1) - 1) (q ^ (x + 1) * Real.log q) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t + 1) 1 x := (hasDerivAt_id x).add_const 1
    simpa [mul_comm] using (h1.const_rpow hq_pos).sub_const 1
  have hd_term1 : HasDerivAt
      (fun t : ℝ ↦ (2 * (q - 1) / q) * (q ^ (t + 1) - 1)⁻¹)
      ((2 * (q - 1) / q) * (-(q ^ (x + 1) * Real.log q) / (q ^ (x + 1) - 1) ^ 2)) x :=
    (hd_qx1.inv hqx1_ne).const_mul (2 * (q - 1) / q)
  have hd_term2 : HasDerivAt
      (fun t : ℝ ↦ (1 / (q - 1)) * (q ^ t)⁻¹)
      ((1 / (q - 1)) * (-(q ^ x * Real.log q) / (q ^ x) ^ 2)) x :=
    (hd_qx.inv hqx_pos.ne').const_mul (1 / (q - 1))
  have hd_pf : HasDerivAt
      (fun t : ℝ ↦ (q - 2) / (q * (q - 1)) -
        (2 * (q - 1) / q) * (q ^ (t + 1) - 1)⁻¹ +
        (1 / (q - 1)) * (q ^ t)⁻¹)
      (0 - (2 * (q - 1) / q) * (-(q ^ (x + 1) * Real.log q) / (q ^ (x + 1) - 1) ^ 2) +
        (1 / (q - 1)) * (-(q ^ x * Real.log q) / (q ^ x) ^ 2)) x :=
    ((hasDerivAt_const x ((q - 2) / (q * (q - 1)))).sub hd_term1).add hd_term2
  have hev : (fun t : ℝ ↦ (q - 2) / (q * (q - 1)) -
      (2 * (q - 1) / q) * (q ^ (t + 1) - 1)⁻¹ +
      (1 / (q - 1)) * (q ^ t)⁻¹) =ᶠ[nhds x] excessDiff q := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    have hqt_ne : q ^ t ≠ 0 := (Real.rpow_pos_of_pos hq_pos t).ne'
    have hqt1_ne : q ^ (t + 1) - 1 ≠ 0 := by
      have : 1 < q ^ (t + 1) := Real.one_lt_rpow hq (by linarith)
      linarith
    rw [excessDiff_eq_partial_fraction hq ht]
    field_simp [hq_pos.ne', hq1_ne, hqt_ne, hqt1_ne]
  have hd_f := hd_pf.congr_of_eventuallyEq hev.symm
  convert hd_f using 1
  have hp_succ : q ^ (x + 1) = q ^ x * q := by
    rw [Real.rpow_add hq_pos, Real.rpow_one]
  have hp_2x : q ^ (2 * x) = (q ^ x) ^ 2 := by
    rw [show 2 * x = x + x by ring, Real.rpow_add hq_pos, sq]
  have hp_2x1 : q ^ (2 * x + 1) = (q ^ x) ^ 2 * q := by
    rw [show 2 * x + 1 = 2 * x + 1 by rfl, Real.rpow_add hq_pos, Real.rpow_one, hp_2x]
  field_simp [hq_pos.ne', hqx_pos.ne', hq1_ne, hqx1_ne]
  rw [hp_2x1, hp_2x, hp_succ]
  ring

/-- Exact derivative formula for $g_q(x) = I(q^x) + I(n^2)$ at any $x > 0$ when $1 < q$:
$g_q'(x) = -f_q'(x)$. -/
theorem hasDerivAt_abundancySumFn {q x : ℝ} (hq : 1 < q) (hx : 0 < x) :
    HasDerivAt (abundancySumFn q)
      (-((((q - 4) * q ^ (2 * x + 1) + 2 * q ^ (x + 1) + 2 * q ^ (2 * x) - 1) /
        (q ^ x * (q - 1) * (q ^ (x + 1) - 1) ^ 2)) * Real.log q)) x := by
  have hd_f := hasDerivAt_excessDiff hq hx
  have hd_3f : HasDerivAt (fun t : ℝ ↦ 3 - excessDiff q t)
      (0 - (((q - 4) * q ^ (2 * x + 1) + 2 * q ^ (x + 1) + 2 * q ^ (2 * x) - 1) /
        (q ^ x * (q - 1) * (q ^ (x + 1) - 1) ^ 2)) * Real.log q) x :=
    (hasDerivAt_const x 3).sub hd_f
  rw [zero_sub] at hd_3f
  refine hd_3f.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hx] with t ht
  rw [excessDiff_eq_three_sub hq ht]
  ring

/-- Positivity of $f_q'(x)$ for $q \ge 5$ and $x > 0$. -/
theorem deriv_excessDiff_pos {q x : ℝ} (hq : 5 ≤ q) (hx : 0 < x) :
    0 < deriv (excessDiff q) x := by
  have hq1 : 1 < q := by linarith
  rw [(hasDerivAt_excessDiff hq1 hx).deriv]
  have hq_pos : 0 < q := by linarith
  have hlog_pos : 0 < Real.log q := Real.log_pos hq1
  have hq2x1_gt1 : 1 < q ^ (2 * x + 1) := Real.one_lt_rpow hq1 (by linarith)
  have hnum_pos : 0 < (q - 4) * q ^ (2 * x + 1) + 2 * q ^ (x + 1) + 2 * q ^ (2 * x) - 1 := by
    have h1 : 1 < (q - 4) * q ^ (2 * x + 1) := by nlinarith
    have h2 : 0 < 2 * q ^ (x + 1) := by positivity
    have h3 : 0 < 2 * q ^ (2 * x) := by positivity
    linarith
  have hden_pos : 0 < q ^ x * (q - 1) * (q ^ (x + 1) - 1) ^ 2 := by
    have hqx : 0 < q ^ x := Real.rpow_pos_of_pos hq_pos x
    have hqx1 : 1 < q ^ (x + 1) := Real.one_lt_rpow hq1 (by linarith)
    positivity
  exact mul_pos (div_pos hnum_pos hden_pos) hlog_pos

/-- Negativity of $g_q'(x)$ for $q \ge 5$ and $x > 0$. -/
theorem deriv_abundancySumFn_neg {q x : ℝ} (hq : 5 ≤ q) (hx : 0 < x) :
    deriv (abundancySumFn q) x < 0 := by
  have hq1 : 1 < q := by linarith
  rw [(hasDerivAt_abundancySumFn hq1 hx).deriv]
  have hpos := deriv_excessDiff_pos hq hx
  rw [(hasDerivAt_excessDiff hq1 hx).deriv] at hpos
  linarith

/-- Continuity of $g_q$ on $(0, \infty)$ for $1 < q$. -/
theorem continuousOn_abundancySumFn {q : ℝ} (hq : 1 < q) :
    ContinuousOn (abundancySumFn q) (Set.Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_abundancySumFn hq hx).continuousAt.continuousWithinAt

/-- Strict antitonicity of $g_q$ on $(0, \infty)$ for $q \ge 5$. -/
theorem strictAntiOn_abundancySumFn {q : ℝ} (hq : 5 ≤ q) :
    StrictAntiOn (abundancySumFn q) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (continuousOn_abundancySumFn (by linarith)) ?_
  intro x hx
  rw [interior_Ioi] at hx
  exact deriv_abundancySumFn_neg hq hx

/-- Intermediate-value existence and uniqueness for $g_q$: for $q \ge 5$, $a > 0$, and
$L(q) < y \le g_q(a)$, there exists a unique $x > 0$ such that $g_q(x) = y$ (and $a \le x$). -/
theorem existsUnique_abundancySumFn_eq {q a y : ℝ} (hq : 5 ≤ q) (ha : 0 < a)
    (hy_low : lowerBoundL q < y) (hy_high : y ≤ abundancySumFn q a) :
    ∃! x : ℝ, 0 < x ∧ abundancySumFn q x = y := by
  have hanti := strictAntiOn_abundancySumFn hq
  have hlim := tendsto_abundancySumFn_atTop (by linarith : 1 < q)
  have hb0 : ∀ᶠ b in atTop, abundancySumFn q b < y := (tendsto_order.mp hlim).2 y hy_low
  obtain ⟨M, hM⟩ := eventually_atTop.mp hb0
  set b := max (a + 1) M
  have hab : a ≤ b := le_max_of_le_left (by linarith)
  have hgb : abundancySumFn q b < y := hM b (le_max_right _ _)
  have hcont : ContinuousOn (abundancySumFn q) (Set.Icc a b) :=
    (continuousOn_abundancySumFn (by linarith)).mono fun x hx ↦ lt_of_lt_of_le ha hx.1
  have hy_mem : y ∈ Set.Icc (abundancySumFn q b) (abundancySumFn q a) := ⟨hgb.le, hy_high⟩
  obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc' hab hcont hy_mem
  have hx_pos : 0 < x := lt_of_lt_of_le ha hx_mem.1
  refine ⟨x, ⟨hx_pos, hx_eq⟩, ?_⟩
  intro x' ⟨hx'_pos, hx'_eq⟩
  exact hanti.injOn (Set.mem_Ioi.mpr hx'_pos) (Set.mem_Ioi.mpr hx_pos) (hx'_eq.trans hx_eq.symm)

/-- Strict lower bound $L(q) < g_q(x)$ for all $q \ge 5$ and $x > 0$, since $g_q$ is strictly
decreasing on $(0, \infty)$ with $\lim_{t \to \infty} g_q(t) = L(q)$. -/
theorem lowerBoundL_lt_abundancySumFn {q x : ℝ} (hq : 5 ≤ q) (hx : 0 < x) :
    lowerBoundL q < abundancySumFn q x := by
  have hanti := strictAntiOn_abundancySumFn hq
  have hlim := tendsto_abundancySumFn_atTop (by linarith : 1 < q)
  by_contra! hle
  have hx1_lt : abundancySumFn q (x + 1) < lowerBoundL q :=
    lt_of_lt_of_le (hanti (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr (by linarith)) (by linarith)) hle
  have hev : ∀ᶠ t in atTop, abundancySumFn q (x + 1) < abundancySumFn q t :=
    (tendsto_order.mp hlim).1 (abundancySumFn q (x + 1)) hx1_lt
  obtain ⟨M, hM⟩ := eventually_atTop.mp hev
  set t := max (x + 1) M
  have ht_pos : 0 < t := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hM_lt : abundancySumFn q (x + 1) < abundancySumFn q t := hM t (le_max_right _ _)
  have ht_le : abundancySumFn q t ≤ abundancySumFn q (x + 1) :=
    hanti.antitoneOn (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr ht_pos) (le_max_left _ _)
  linarith

end ContinuousInterpolation

namespace IsOddPerfectDecomp

variable {m q k n : ℕ}

/-- Equivalence between $k \ne 1$ and improving the upper bound $U(q)$ for $I(q^k) + I(n^2)$:
1. If $k \ne 1$, then $I(q^k) + I(n^2) \le g_q(5) < U(q)$.
2. If there exists $h_1 < U(q)$ with $I(q^k) + I(n^2) \le h_1$, then $k \ne 1$. -/
theorem improved_upperBound_iff_ne_one (h : IsOddPerfectDecomp m q k n) :
    (k ≠ 1 → ((q ^ k).abundancyIndex : ℝ) + ((n ^ 2).abundancyIndex : ℝ) ≤
        abundancySumFn (q : ℝ) 5 ∧ abundancySumFn (q : ℝ) 5 < upperBoundU (q : ℝ)) ∧
    ((∃ h₁ : ℝ, h₁ < upperBoundU (q : ℝ) ∧
        ((q ^ k).abundancyIndex : ℝ) + ((n ^ 2).abundancyIndex : ℝ) ≤ h₁) → k ≠ 1) := by
  have hq_ge5 : (5 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr h.five_le_q
  have hanti := strictAntiOn_abundancySumFn hq_ge5
  rw [← h.abundancySumFn_natCast, ← abundancySumFn_one (by linarith : (1 : ℝ) < (q : ℝ))]
  refine ⟨fun hk_ne1 ↦ ?_, fun ⟨h₁, hh₁_lt, hle⟩ hk_eq1 ↦ ?_⟩
  · have hk5 : (5 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr (h.five_le_k_of_ne_one hk_ne1)
    exact ⟨hanti.antitoneOn (Set.mem_Ioi.mpr (by norm_num)) (Set.mem_Ioi.mpr (by linarith)) hk5,
      hanti (Set.mem_Ioi.mpr (by norm_num)) (Set.mem_Ioi.mpr (by norm_num)) (by norm_num)⟩
  · subst hk_eq1
    simp only [Nat.cast_one] at hle
    linarith

/-- Equivalence between bounding $k \le e$ by an integer $e$ and improving the lower bound
$L(q)$ for $I(q^k) + I(n^2)$:
1. If $k \le e$ for an integer $e$, then $L(q) < g_q(e) \le I(q^k) + I(n^2)$.
2. If $L(q) < h_2 \le I(q^k) + I(n^2)$, then there exists a unique real $k_0 > 0$ such that
   $g_q(k_0) = h_2$, and $k \le \lceil k_0 \rceil$. -/
theorem improved_lowerBound_iff_le_int (h : IsOddPerfectDecomp m q k n) :
    (∀ e : ℤ, (k : ℤ) ≤ e →
      lowerBoundL (q : ℝ) < abundancySumFn (q : ℝ) (e : ℝ) ∧
      abundancySumFn (q : ℝ) (e : ℝ) ≤
        ((q ^ k).abundancyIndex : ℝ) + ((n ^ 2).abundancyIndex : ℝ)) ∧
    (∀ h₂ : ℝ, lowerBoundL (q : ℝ) < h₂ →
      h₂ ≤ ((q ^ k).abundancyIndex : ℝ) + ((n ^ 2).abundancyIndex : ℝ) →
      ∃! k₀ : ℝ, 0 < k₀ ∧ abundancySumFn (q : ℝ) k₀ = h₂ ∧ (k : ℤ) ≤ ⌈k₀⌉) := by
  have hq_ge5 : (5 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr h.five_le_q
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr h.one_le_k
  have hanti := strictAntiOn_abundancySumFn hq_ge5
  rw [← h.abundancySumFn_natCast]
  refine ⟨fun e hke ↦ ?_, fun h₂ hh₂_low hh₂_high ↦ ?_⟩
  · have hke_r : (k : ℝ) ≤ (e : ℝ) := by exact_mod_cast hke
    have he_pos : (0 : ℝ) < (e : ℝ) := lt_of_lt_of_le hk_pos hke_r
    exact ⟨lowerBoundL_lt_abundancySumFn hq_ge5 he_pos,
      hanti.antitoneOn (Set.mem_Ioi.mpr hk_pos) (Set.mem_Ioi.mpr he_pos) hke_r⟩
  · obtain ⟨k₀, ⟨hk₀_pos, hk₀_eq⟩, hk₀_uniq⟩ :=
      existsUnique_abundancySumFn_eq hq_ge5 hk_pos hh₂_low hh₂_high
    have hk_le_k₀ : (k : ℝ) ≤ k₀ := by
      by_contra! hk₀_lt
      have := hanti (Set.mem_Ioi.mpr hk₀_pos) (Set.mem_Ioi.mpr hk_pos) hk₀_lt
      linarith
    have hk_le_ceil : (k : ℤ) ≤ ⌈k₀⌉ :=
      Int.le_ceil_iff.mpr (by push_cast; linarith)
    refine ⟨k₀, ⟨hk₀_pos, hk₀_eq, hk_le_ceil⟩, ?_⟩
    intro k₁ ⟨hk₁_pos, hk₁_eq, _⟩
    exact hk₀_uniq k₁ ⟨hk₁_pos, hk₁_eq⟩

end IsOddPerfectDecomp

end Papers.arxiv_2108_07697

end
