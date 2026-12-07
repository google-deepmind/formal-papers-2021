module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Hendrickson, Claude F. Leibovici,
   "Exact and approximate solutions to the minimum of $1+x+\cdots+x^{2n}$", arXiv:2105.00135
   (v1), https://arxiv.org/abs/2105.00135. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.KGamma
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2105_00135.PolynomialConvexity
public import Papers.arxiv_2105_00135.SeriesPowers

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Papers.arxiv_2105_00135.LagrangeParamSeries

/-!
# Perturbed Root Polynomial, Perturbation Coefficients, and Eq. (5) Formal Recurrence

Formalization of $g_{m,\epsilon}$, perturbation coefficients $a_k$, double-series rearrangement,
the Eq. (5) recurrence, and $g_{m,\epsilon}(x_{m,\epsilon}) = 0$ in Section 5 of Aaron Hendrickson
and Claude F. Leibovici, *Exact and approximate solutions to the minimum of $1+x+\cdots+x^{2n}$*
(`arXiv:2105.00135v4`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `perturbedPoly`, `perturbedPoly_def`, `perturbedPoly_eval`, `perturbedPoly_one_eval`,
  `perturbedPoly_one_eval_eq_zero_iff`.
* `pertCoeff`, `pertCoeff_zero`, `pertCoeff_succ`, `pertCoeff_eq_gamma`, `pertSeries`,
  `pertSeries_def`, `coeff_pertSeries`.
* `pertDoubleTerm`, `pertDoubleTerm_def`, `sum_antidiagonal_pertDoubleTerm`,
  `pertCoeff_zero_pow_even`, `pertCoeff_zero_pow_succ_even`, `pertScaledOuterTerm`,
  `pertScaledOuterTerm_def`, `hasSum_pertDoubleTerm_inner`, `hasSum_abs_pertDoubleTerm_inner`.
* `pertCoeff_satisfies_recurrence`, `pertSeries_functional_eq`, `eq_pertSeries_of_functional_eq`.
-/

public section

namespace Papers.arxiv_2105_00135

open scoped Polynomial PowerSeries

/-! ### Perturbed polynomial $g_{m,\epsilon}$ -/

/-- The perturbed root polynomial
$g_{m,\epsilon}(X) = X^m (2 + 1/m - \epsilon (1 + X)) - 1/m \in \mathbb{R}[X]$. -/
@[expose]
noncomputable def perturbedPoly (m : ℕ) (ε : ℝ) : ℝ[X] :=
  Polynomial.X ^ m * (Polynomial.C (2 + 1 / (m : ℝ)) - Polynomial.C ε * (1 + Polynomial.X)) -
    Polynomial.C (1 / (m : ℝ))

theorem perturbedPoly_def (m : ℕ) (ε : ℝ) :
    perturbedPoly m ε = Polynomial.X ^ m *
      (Polynomial.C (2 + 1 / (m : ℝ)) - Polynomial.C ε * (1 + Polynomial.X)) -
      Polynomial.C (1 / (m : ℝ)) := rfl

/-- Evaluation of $g_{m,\epsilon}$ at $x \in \mathbb{R}$. -/
@[simp]
theorem perturbedPoly_eval (m : ℕ) (ε x : ℝ) :
    (perturbedPoly m ε).eval x = x ^ m * (2 - (1 + x) * ε + 1 / (m : ℝ)) - 1 / (m : ℝ) := by
  simp only [perturbedPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_one]
  ring

/-- At $\epsilon = 1$ and $m > 0$, $g_{m,1}(x) = -(1/m)\,g_m^{\mathrm{Sec.3}}(x)$: note that
Section 3 defines $g_m(x) = m x^{m+1} - (m+1) x^m + 1$ (`gPoly m`), whereas Sections 5–6 define
$g_m(x) = x^m (1 - x + 1/m) - 1/m = -(1/m) g_m^{\mathrm{Sec.3}}(x) = g_{m,1}(x)$
(`perturbedPoly m 1`). -/
theorem perturbedPoly_one_eval {m : ℕ} (hm0 : 0 < m) (x : ℝ) :
    (perturbedPoly m 1).eval x = -(1 / (m : ℝ)) * (gPoly m).eval x := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
  rw [perturbedPoly_eval, gPoly_eval]; push_cast; field_simp; ring

/-- For $m > 0$, the real roots of $g_{m,1}$ coincide with those of $g_m$. -/
theorem perturbedPoly_one_eval_eq_zero_iff {m : ℕ} (hm0 : 0 < m) (x : ℝ) :
    (perturbedPoly m 1).eval x = 0 ↔ (gPoly m).eval x = 0 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
  rw [perturbedPoly_one_eval hm0, mul_eq_zero]
  exact or_iff_right (neg_ne_zero.mpr (one_div_ne_zero hm_ne))

/-! ### Perturbation series coefficients $a_k$ and formal series $x_{m,\epsilon}$ -/

/-- Perturbation series coefficients $a_k$ of $x_{m,\epsilon} = \sum_{k=0}^\infty a_k \epsilon^k$
in Theorem 3 (`thm:xm_closed_form_2`). -/
@[expose]
noncomputable def pertCoeff (m : ℕ) : ℕ → ℝ
  | 0 => -(1 + 2 * (m : ℝ)) ^ (-1 / (m : ℝ))
  | k + 1 =>
      ∑ l ∈ Finset.range (k + 2),
        (Real.kPochhammer (m : ℝ) ((l : ℝ) + m + 1) k /
            ((l.factorial : ℝ) * ((k + 1 - l).factorial : ℝ))) *
          (-(1 + 2 * (m : ℝ)) ^ (-1 / (m : ℝ))) ^ (m * (k + 1) + l + 1)

theorem pertCoeff_zero (m : ℕ) : pertCoeff m 0 = -(1 + 2 * (m : ℝ)) ^ (-1 / (m : ℝ)) := rfl

theorem pertCoeff_succ (m k : ℕ) :
    pertCoeff m (k + 1) = ∑ l ∈ Finset.range (k + 2),
      (Real.kPochhammer (m : ℝ) ((l : ℝ) + m + 1) k /
          ((l.factorial : ℝ) * ((k + 1 - l).factorial : ℝ))) *
        (-(1 + 2 * (m : ℝ)) ^ (-1 / (m : ℝ))) ^ (m * (k + 1) + l + 1) := rfl

/-- Gamma-function representation of $a_k$ for $m > 0$ and $k \ge 1$. -/
theorem pertCoeff_eq_gamma {m : ℕ} (hm0 : 0 < m) {k : ℕ} (hk : 1 ≤ k) :
    pertCoeff m k =
      ∑ l ∈ Finset.range (k + 1),
        (((m : ℝ) ^ (k - 1) / ((l.factorial : ℝ) * ((k - l).factorial : ℝ))) *
          (Real.Gamma ((k : ℝ) + ((l : ℝ) + 1) / m) /
            Real.Gamma (1 + ((l : ℝ) + 1) / m))) *
          (pertCoeff m 0) ^ (m * k + l + 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [pertCoeff_succ]; simp only [Nat.add_sub_cancel, ← pertCoeff_zero]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Real.kPochhammer_natCast_eq_pow_mul_ascPochhammer hm_pos (by positivity) n,
    ascPochhammer_eval_eq_prod_range, ← Real.Gamma_add_nat_div (by positivity) n,
    show ((l : ℝ) + (m : ℝ) + 1) / (m : ℝ) = 1 + ((l : ℝ) + 1) / (m : ℝ) by field_simp; ring,
    show 1 + ((l : ℝ) + 1) / (m : ℝ) + (n : ℝ) =
      ((n + 1 : ℕ) : ℝ) + ((l : ℝ) + 1) / (m : ℝ) by push_cast; ring]
  ring

/-- Formal perturbation series $x_{m,\epsilon} = \sum_{k=0}^\infty a_k \epsilon^k$. -/
@[expose]
noncomputable def pertSeries (m : ℕ) : PowerSeries ℝ := PowerSeries.mk (pertCoeff m)

theorem pertSeries_def (m : ℕ) : pertSeries m = PowerSeries.mk (pertCoeff m) := rfl

@[simp]
theorem coeff_pertSeries (m k : ℕ) : PowerSeries.coeff k (pertSeries m) = pertCoeff m k := by
  rw [pertSeries, PowerSeries.coeff_mk]

/-! ### Double-series decomposition and inner negative-binomial evaluation -/

/-- Term $(l, j)$ in the double-series representation of $a_k$. -/
@[expose]
noncomputable def pertDoubleTerm (m l j : ℕ) : ℝ :=
  (pertCoeff m 0 / (m : ℝ)) *
    (Real.Gamma (((m : ℝ) * l + l + 1) / m) / Real.Gamma (1 + ((l : ℝ) + 1) / m)) *
    (((m : ℝ) * (pertCoeff m 0) ^ (m + 1)) ^ l / (l.factorial : ℝ)) *
    ((ascPochhammer ℝ j).eval (((m : ℝ) * l + l + 1) / m) *
      ((m : ℝ) * (pertCoeff m 0) ^ m) ^ j / (j.factorial : ℝ))

theorem pertDoubleTerm_def (m l j : ℕ) :
    pertDoubleTerm m l j =
      (pertCoeff m 0 / (m : ℝ)) *
        (Real.Gamma (((m : ℝ) * l + l + 1) / m) / Real.Gamma (1 + ((l : ℝ) + 1) / m)) *
        (((m : ℝ) * (pertCoeff m 0) ^ (m + 1)) ^ l / (l.factorial : ℝ)) *
        ((ascPochhammer ℝ j).eval (((m : ℝ) * l + l + 1) / m) *
          ((m : ℝ) * (pertCoeff m 0) ^ m) ^ j / (j.factorial : ℝ)) :=
  rfl

/-- Antidiagonal sum of `pertDoubleTerm m` recovers `pertCoeff m k`. -/
theorem sum_antidiagonal_pertDoubleTerm {m : ℕ} (hm0 : 0 < m) (k : ℕ) :
    ∑ p ∈ Finset.antidiagonal k, pertDoubleTerm m p.1 p.2 = pertCoeff m k := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  cases k with
  | zero =>
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_one]
    simp only [pertDoubleTerm, Nat.cast_zero, mul_zero, zero_add, Nat.sub_zero, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, ascPochhammer_zero, Polynomial.eval_one, mul_one]
    have hg := Real.Gamma_add_one (one_div_ne_zero hm_ne)
    rw [add_comm (1 / (m : ℝ)) 1] at hg
    have hg_pos : 0 < Real.Gamma (1 + 1 / (m : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
    rw [hg]; field_simp
  | succ n =>
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, pertCoeff_eq_gamma hm0 (Nat.succ_pos n)]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hln : l ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hα_pos : 0 < ((m : ℝ) * l + l + 1) / (m : ℝ) := by positivity
    have hg_ne : Real.Gamma (((m : ℝ) * l + l + 1) / (m : ℝ)) ≠ 0 :=
      (Real.Gamma_pos_of_pos hα_pos).ne'
    have hg1_ne : Real.Gamma (1 + ((l : ℝ) + 1) / (m : ℝ)) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hlf_ne : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    have hnlf_ne : ((n + 1 - l).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1 - l))
    set a₀ : ℝ := pertCoeff m 0
    have hmpow : (m : ℝ) ^ l * (m : ℝ) ^ (n + 1 - l) = (m : ℝ) ^ n * (m : ℝ) := by
      rw [← pow_add, Nat.add_sub_of_le hln, pow_succ]
    have hapow : a₀ * (a₀ ^ (m + 1)) ^ l * (a₀ ^ m) ^ (n + 1 - l) =
        a₀ ^ (m * (n + 1) + l + 1) := by
      rw [← pow_mul, ← pow_mul, ← pow_succ', ← pow_add,
        show (m + 1) * l + 1 + m * (n + 1 - l) = m * (n + 1) + l + 1 by
          have hle : m * l ≤ m * (n + 1) := Nat.mul_le_mul_left m hln
          rw [Nat.mul_sub_left_distrib, Nat.add_mul, one_mul]; omega]
    rw [pertDoubleTerm, ascPochhammer_eval_eq_prod_range,
      ← Real.Gamma_add_nat_div hα_pos (n + 1 - l),
      show ((m : ℝ) * l + l + 1) / (m : ℝ) + ((n + 1 - l : ℕ) : ℝ) =
        ((n + 1 : ℕ) : ℝ) + ((l : ℝ) + 1) / (m : ℝ) by
        rw [Nat.cast_sub hln]; push_cast; field_simp; ring,
      mul_pow, mul_pow]
    have h2 : (a₀ / (m : ℝ)) * (Real.Gamma (((m : ℝ) * l + l + 1) / m) /
        Real.Gamma (1 + ((l : ℝ) + 1) / m)) *
        ((m : ℝ) ^ l * (a₀ ^ (m + 1)) ^ l / (l.factorial : ℝ)) *
        (Real.Gamma (((n + 1 : ℕ) : ℝ) + ((l : ℝ) + 1) / m) /
          Real.Gamma (((m : ℝ) * l + l + 1) / m) *
          ((m : ℝ) ^ (n + 1 - l) * (a₀ ^ m) ^ (n + 1 - l)) / ((n + 1 - l).factorial : ℝ)) =
        (a₀ * (a₀ ^ (m + 1)) ^ l * (a₀ ^ m) ^ (n + 1 - l)) *
        ((m : ℝ) ^ l * (m : ℝ) ^ (n + 1 - l)) / (m : ℝ) *
        (Real.Gamma (((n + 1 : ℕ) : ℝ) + ((l : ℝ) + 1) / m) /
          Real.Gamma (1 + ((l : ℝ) + 1) / m)) /
        ((l.factorial : ℝ) * ((n + 1 - l).factorial : ℝ)) := by field_simp
    rw [h2, hapow, hmpow]
    simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using by field_simp

/-- For positive even $m$, $a_0^m = 1 / (1 + 2m)$. -/
theorem pertCoeff_zero_pow_even {m : ℕ} (hm : Even m) (hm0 : 0 < m) :
    (pertCoeff m 0) ^ m = 1 / (1 + 2 * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have h12m_pos : (0 : ℝ) < 1 + 2 * (m : ℝ) := by positivity
  rw [pertCoeff_zero, hm.neg_pow, ← Real.rpow_natCast _ m, ← Real.rpow_mul h12m_pos.le,
    show (-1 / (m : ℝ)) * (m : ℝ) = -1 by field_simp, Real.rpow_neg_one, one_div]

/-- For positive even $m$, $a_0^{m+1} = -(1 + 2m)^{-(m+1)/m}$. -/
theorem pertCoeff_zero_pow_succ_even {m : ℕ} (hm : Even m) (hm0 : 0 < m) :
    (pertCoeff m 0) ^ (m + 1) = -(1 + 2 * (m : ℝ)) ^ (-((m : ℝ) + 1) / m) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have h12m_pos : (0 : ℝ) < 1 + 2 * (m : ℝ) := by positivity
  rw [pow_succ, pertCoeff_zero_pow_even hm hm0, pertCoeff_zero,
    show (1 + 2 * (m : ℝ)) ^ (-((m : ℝ) + 1) / m) =
      (1 + 2 * (m : ℝ))⁻¹ * (1 + 2 * (m : ℝ)) ^ (-1 / (m : ℝ)) by
      rw [← Real.rpow_neg_one, ← Real.rpow_add h12m_pos]; congr 1; field_simp; ring, one_div]
  ring

/-- Outer summand after evaluating the inner negative-binomial series at parameter $r$. -/
@[expose]
noncomputable def pertScaledOuterTerm (m : ℕ) (r : ℝ) (l : ℕ) : ℝ :=
  let u : ℝ := 1 + 2 * (m : ℝ) - (m : ℝ) * r;
  -(u ^ (-1 / (m : ℝ))) / (m : ℝ) *
    (Real.Gamma (((m : ℝ) * l + l + 1) / m) / Real.Gamma (((m : ℝ) + l + 1) / m)) *
    ((-(m : ℝ) * r * u ^ (-((m : ℝ) + 1) / m)) ^ l / (l.factorial : ℝ))

theorem pertScaledOuterTerm_def (m : ℕ) (r : ℝ) (l : ℕ) :
    pertScaledOuterTerm m r l =
      -(1 + 2 * (m : ℝ) - (m : ℝ) * r) ^ (-1 / (m : ℝ)) / (m : ℝ) *
        (Real.Gamma (((m : ℝ) * l + l + 1) / m) /
          Real.Gamma (((m : ℝ) + l + 1) / m)) *
        ((-(m : ℝ) * r *
          (1 + 2 * (m : ℝ) - (m : ℝ) * r) ^ (-((m : ℝ) + 1) / m)) ^ l /
          (l.factorial : ℝ)) :=
  rfl

private lemma rpow_neg_alpha_split {x : ℝ} (hx : 0 < x) (m l : ℕ) (hm : (m : ℝ) ≠ 0) :
    x ^ (-(((m : ℝ) * l + l + 1) / (m : ℝ))) =
      x ^ (-1 / (m : ℝ)) * (x ^ (-((m : ℝ) + 1) / (m : ℝ))) ^ l := by
  rw [show -(((m : ℝ) * l + l + 1) / (m : ℝ)) =
      -1 / (m : ℝ) + (-((m : ℝ) + 1) / (m : ℝ)) * (l : ℝ) by field_simp; ring,
    Real.rpow_add hx, Real.rpow_mul hx.le, Real.rpow_natCast]

/-- Inner summation over $j$ of `pertDoubleTerm m l j * r ^ (l + j)` for $|r| \le 1$. -/
theorem hasSum_pertDoubleTerm_inner {m : ℕ} (hm : Even m) (hm0 : 0 < m)
    {r : ℝ} (hr : |r| ≤ 1) (l : ℕ) :
    HasSum (fun j : ℕ ↦ pertDoubleTerm m l j * r ^ (l + j))
      (pertScaledOuterTerm m r l) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  set b : ℝ := 1 + 2 * (m : ℝ)
  have hb_pos : 0 < b := by positivity
  have hb_ne : b ≠ 0 := hb_pos.ne'
  set q : ℝ := (m : ℝ) * (pertCoeff m 0) ^ m
  have hq_eq : q = (m : ℝ) / b := by
    rw [show q = (m : ℝ) * (pertCoeff m 0) ^ m from rfl, pertCoeff_zero_pow_even hm hm0]; ring
  have hqr_abs : |q * r| < 1 := by
    have hq_pos : 0 < q := by rw [hq_eq]; positivity
    have hq_lt : q < 1 / 2 := by rw [hq_eq, div_lt_div_iff₀ hb_pos (by norm_num)]; linarith
    rw [abs_mul, abs_of_pos hq_pos]
    exact (mul_le_mul_of_nonneg_left hr hq_pos.le).trans_lt (by linarith)
  set α : ℝ := ((m : ℝ) * l + l + 1) / (m : ℝ)
  have hα_pos : 0 < α := by positivity
  set pref : ℝ := (pertCoeff m 0 / (m : ℝ)) *
    (Real.Gamma α / Real.Gamma (1 + ((l : ℝ) + 1) / (m : ℝ))) *
    (((m : ℝ) * (pertCoeff m 0) ^ (m + 1) * r) ^ l / (l.factorial : ℝ))
  have hmul := (Real.hasSum_negBinom_of_abs_lt_one hα_pos hqr_abs).mul_left pref
  have hterm_eq : (fun j : ℕ ↦ pref *
      ((Real.Gamma (α + (j : ℝ)) / (Real.Gamma α * (j.factorial : ℝ))) * (q * r) ^ j)) =
      fun j : ℕ ↦ pertDoubleTerm m l j * r ^ (l + j) := by
    ext j
    rw [pertDoubleTerm, ascPochhammer_eval_eq_prod_range, ← Real.Gamma_add_nat_div hα_pos j,
      pow_add, mul_pow, mul_pow]
    dsimp [pref, α, q]
    have hlf_ne : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    have hjf_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hga_ne : Real.Gamma (((m : ℝ) * l + l + 1) / (m : ℝ)) ≠ 0 :=
      (Real.Gamma_pos_of_pos hα_pos).ne'
    field_simp; rw [pow_succ', pow_add]; ring
  rw [hterm_eq] at hmul
  have hval_eq : pref * (1 - q * r) ^ (-α) = pertScaledOuterTerm m r l := by
    set u : ℝ := b - (m : ℝ) * r
    have hu_pos : 0 < u := by dsimp [u, b]; nlinarith [(abs_le.mp hr).1, (abs_le.mp hr).2]
    have h1qr_rpow : (1 - q * r) ^ (-α) = u ^ (-α) * b ^ α := by
      rw [show 1 - q * r = u / b by rw [hq_eq]; dsimp [u]; field_simp,
        Real.div_rpow hu_pos.le hb_pos.le, Real.rpow_neg hu_pos.le, Real.rpow_neg hb_pos.le]
      field_simp
    have hu_split := rpow_neg_alpha_split hu_pos m l hm_ne
    have hb_pow : b ^ (-1 / (m : ℝ)) * (b ^ (-((m : ℝ) + 1) / (m : ℝ))) ^ l * b ^ α = 1 := by
      rw [← rpow_neg_alpha_split hb_pos m l hm_ne, ← Real.rpow_add hb_pos, neg_add_cancel,
        Real.rpow_zero]
    have hlf_ne : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    have hneg1 : ∀ x y : ℝ, (-x * y) ^ l = (-1 : ℝ) ^ l * (x * y) ^ l := fun x y ↦ by
      rw [neg_mul, neg_pow]
    have hrear : pref * (1 - q * r) ^ (-α) = pertScaledOuterTerm m r l *
        (b ^ (-1 / (m : ℝ)) * (b ^ (-((m : ℝ) + 1) / (m : ℝ))) ^ l * b ^ α) := by
      rw [h1qr_rpow]; dsimp only [α] at hu_split ⊢; rw [hu_split]
      dsimp only [pref, pertScaledOuterTerm]
      rw [show 1 + 2 * (m : ℝ) - (m : ℝ) * r = u from rfl,
        show 1 + ((l : ℝ) + 1) / (m : ℝ) = ((m : ℝ) + l + 1) / (m : ℝ) by field_simp; ring,
        pertCoeff_zero_pow_succ_even hm hm0, pertCoeff_zero,
        show (m : ℝ) * -(b ^ (-((m : ℝ) + 1) / m)) * r =
          -((m : ℝ) * r) * b ^ (-((m : ℝ) + 1) / m) by ring,
        show -(m : ℝ) * r * u ^ (-((m : ℝ) + 1) / m) =
          -((m : ℝ) * r) * u ^ (-((m : ℝ) + 1) / m) by ring,
        hneg1, hneg1, mul_pow, mul_pow, mul_pow, mul_pow,
        show 1 + 2 * (m : ℝ) = b from rfl, show ((m : ℝ) * l + l + 1) / (m : ℝ) = α from rfl]
      field_simp
    rw [hrear, hb_pow, mul_one]
  rwa [hval_eq] at hmul

/-- Absolute inner summation over $j$ of `|pertDoubleTerm m l j * r ^ (l + j)|` for $|r| \le 1$. -/
theorem hasSum_abs_pertDoubleTerm_inner {m : ℕ} (hm : Even m) (hm0 : 0 < m)
    {r : ℝ} (hr : |r| ≤ 1) (l : ℕ) :
    HasSum (fun j : ℕ ↦ |pertDoubleTerm m l j * r ^ (l + j)|)
      (|pertScaledOuterTerm m |r| l|) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hs := (hasSum_pertDoubleTerm_inner hm hm0 (show |(|r|)| ≤ 1 by rwa [abs_abs]) l).mul_left
    ((-1 : ℝ) ^ (l + 1))
  have ha0_neg : pertCoeff m 0 < 0 := by rw [pertCoeff_zero, neg_lt_zero]; positivity
  have ha0m_pos : 0 < (pertCoeff m 0) ^ m := by rw [pertCoeff_zero_pow_even hm hm0]; positivity
  have ha0m1_neg : (pertCoeff m 0) ^ (m + 1) < 0 := by
    rw [pertCoeff_zero_pow_succ_even hm hm0, neg_lt_zero]; positivity
  have hg1 : 0 ≤ Real.Gamma (((m : ℝ) * l + l + 1) / m) :=
    (Real.Gamma_pos_of_pos (by positivity)).le
  have hneg1_even : (-1 : ℝ) ^ (l * 2) = 1 := by rw [mul_comm l 2, pow_mul]; norm_num
  have hout_eq : (-1 : ℝ) ^ (l + 1) * pertScaledOuterTerm m |r| l =
      |pertScaledOuterTerm m |r| l| := by
    set u : ℝ := 1 + 2 * (m : ℝ) - (m : ℝ) * |r|
    have hu_pos : 0 < u := by dsimp [u]; nlinarith [abs_nonneg r]
    dsimp only [pertScaledOuterTerm]
    rw [show 1 + 2 * (m : ℝ) - (m : ℝ) * |r| = u from rfl]
    simp only [abs_mul, abs_div, abs_pow, abs_neg, abs_abs, Nat.abs_cast, abs_of_pos hm_pos,
      abs_of_pos (Real.rpow_pos_of_pos hu_pos _), abs_of_nonneg hg1,
      abs_of_nonneg (Real.Gamma_pos_of_pos (by positivity : 0 < ((m : ℝ) + l + 1) / m)).le]
    rw [show -(m : ℝ) * |r| * u ^ (-((m : ℝ) + 1) / m) =
        -((m : ℝ) * |r| * u ^ (-((m : ℝ) + 1) / m)) by ring, neg_pow]
    linear_combination (u ^ (-1 / (m : ℝ)) / (m : ℝ) *
      (Real.Gamma (((m : ℝ) * l + l + 1) / m) / Real.Gamma (((m : ℝ) + l + 1) / m)) *
      (((m : ℝ) * |r| * u ^ (-((m : ℝ) + 1) / m)) ^ l / (l.factorial : ℝ))) * hneg1_even
  rw [hout_eq] at hs
  refine hs.congr_fun fun j ↦ ?_
  have hasc : 0 ≤ (ascPochhammer ℝ j).eval (((m : ℝ) * l + l + 1) / m) := by
    rw [ascPochhammer_eval_eq_prod_range]; exact Finset.prod_nonneg fun i _ ↦ by positivity
  simp only [pertDoubleTerm, abs_mul, abs_div, abs_pow, Nat.abs_cast, abs_of_neg ha0_neg,
    abs_of_neg ha0m1_neg, abs_of_pos hm_pos, abs_of_pos ha0m_pos, abs_of_nonneg hg1,
    abs_of_nonneg (Real.Gamma_pos_of_pos (by positivity : 0 < 1 + ((l : ℝ) + 1) / m)).le,
    abs_of_nonneg hasc]
  ring

/-! ### Formal perturbation recurrence Eq. (5) and functional equation -/

private lemma summable_pertScaledOuterTerm_abs_of_lt {m : ℕ} (hm : Even m) (hm0 : 0 < m)
    {r : ℝ} (hr : |r| < 1) : Summable (fun l : ℕ ↦ |pertScaledOuterTerm m |r| l|) := by
  have hm2 : 2 ≤ m := two_le_of_even_of_pos hm hm0
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have h1m_pos : (0 : ℝ) < 1 + (m : ℝ) := by positivity
  set u : ℝ := 1 + 2 * (m : ℝ) - (m : ℝ) * |r|
  have hu_ge : 1 + (m : ℝ) ≤ u := by dsimp [u]; nlinarith [abs_nonneg r]
  have hu_pos : 0 < u := lt_of_lt_of_le h1m_pos hu_ge
  set t : ℝ := (m : ℝ) * (1 + (m : ℝ)) ^ (-((m : ℝ) + 1) / m)
  have ht_pos : 0 < t := by positivity
  set q : ℝ := (m : ℝ) * |r| * u ^ (-((m : ℝ) + 1) / m)
  have hq_nonneg : 0 ≤ q := by positivity
  have hq_le : q ≤ |r| * t := by
    have hrpow_le : u ^ (-((m : ℝ) + 1) / m) ≤ (1 + (m : ℝ)) ^ (-((m : ℝ) + 1) / m) := by
      rw [show -((m : ℝ) + 1) / m = -(((m : ℝ) + 1) / m) by ring, Real.rpow_neg hu_pos.le,
        Real.rpow_neg h1m_pos.le, inv_le_inv₀ (by positivity) (by positivity)]
      exact Real.rpow_le_rpow h1m_pos.le hu_ge (by positivity)
    exact (mul_le_mul_of_nonneg_left hrpow_le (by positivity)).trans_eq (by dsimp [q, t]; ring)
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun l ↦ ?_)
    ((summable_geometric_of_lt_one (abs_nonneg r) hr).mul_left (u ^ (-1 / (m : ℝ))))
  have hg_pos : 0 < Real.Gamma (((m : ℝ) * l + l + 1) / (m : ℝ)) /
      Real.Gamma (((m : ℝ) + l + 1) / (m : ℝ)) :=
    div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by positivity))
  have hu_rpow_pos : 0 < u ^ (-1 / (m : ℝ)) := Real.rpow_pos_of_pos hu_pos _
  have habs_eq : |pertScaledOuterTerm m |r| l| =
      u ^ (-1 / (m : ℝ)) * (PowerSeries.coeff (l + 1) (lagrangeParamInv m) * t ^ l) *
        (q / t) ^ l := by
    dsimp only [pertScaledOuterTerm]
    rw [show 1 + 2 * (m : ℝ) - (m : ℝ) * |r| = u from rfl, coeff_succ_lagrangeParamInv hm0 l,
      show -(m : ℝ) * |r| * u ^ (-((m : ℝ) + 1) / m) = -q by dsimp [q]; ring]
    simp only [abs_div, abs_mul, abs_pow, abs_neg, Nat.abs_cast, abs_of_pos hm_pos,
      abs_of_pos hg_pos, abs_of_pos hu_rpow_pos, abs_of_nonneg hq_nonneg]
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hlf_ne : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    have ht_ne : t ≠ 0 := ht_pos.ne'
    rw [div_pow]; field_simp
  have hqt_nn : 0 ≤ q / t := div_nonneg hq_nonneg ht_pos.le
  rw [habs_eq, mul_assoc]
  simpa only [one_mul] using mul_le_mul_of_nonneg_left
    (mul_le_mul (coeff_succ_lagrangeParamInv_mul_rpow_le_one hm2 l)
      (pow_le_pow_left₀ hqt_nn ((div_le_iff₀ ht_pos).mpr hq_le) l)
      (pow_nonneg hqt_nn l) zero_le_one)
    hu_rpow_pos.le

private lemma summable_and_tsum_pertCoeff_mul_pow_of_lt {m : ℕ} (hm : Even m) (hm0 : 0 < m)
    {r : ℝ} (hr : |r| < 1) :
    Summable (fun k : ℕ ↦ pertCoeff m k * r ^ k) ∧
      Summable (fun k : ℕ ↦ ‖pertCoeff m k * r ^ k‖) ∧
      (∑' k : ℕ, pertCoeff m k * r ^ k) = ∑' l : ℕ, pertScaledOuterTerm m r l := by
  let f : ℕ × ℕ → ℝ := fun p ↦ pertDoubleTerm m p.1 p.2 * r ^ (p.1 + p.2)
  have hprod_abs : Summable (fun p : ℕ × ℕ ↦ |f p|) :=
    (summable_prod_of_nonneg (fun _ ↦ abs_nonneg _)).mpr
      ⟨fun l ↦ (hasSum_abs_pertDoubleTerm_inner hm hm0 hr.le l).summable, by
        rw [show (fun l : ℕ ↦ ∑' j : ℕ, |f (l, j)|) = fun l : ℕ ↦ |pertScaledOuterTerm m |r| l| from
          funext fun l ↦ (hasSum_abs_pertDoubleTerm_inner hm hm0 hr.le l).tsum_eq]
        exact summable_pertScaledOuterTerm_abs_of_lt hm hm0 hr⟩
  have hprod : Summable f := hprod_abs.of_abs
  let e := Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ ↦ p.1 + p.2)
  let eAnt : ∀ k : ℕ, {p : ℕ × ℕ // p.1 + p.2 = k} ≃ Finset.antidiagonal k := fun k ↦
    ⟨fun x ↦ ⟨x.1, Finset.mem_antidiagonal.mpr x.2⟩,
     fun y ↦ ⟨y.1, Finset.mem_antidiagonal.mp y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hfiber_sum : ∀ k : ℕ,
      (∑' x : {p : ℕ × ℕ // p.1 + p.2 = k}, f x.1) = pertCoeff m k * r ^ k := fun k ↦ by
    change (∑' x : {p : ℕ × ℕ // p.1 + p.2 = k},
      (fun y : Finset.antidiagonal k ↦ f y.1) (eAnt k x)) = _
    rw [(eAnt k).tsum_eq (fun y : Finset.antidiagonal k ↦ f y.1), tsum_fintype,
      Finset.univ_eq_attach, Finset.sum_attach (Finset.antidiagonal k) f,
      show ∑ p ∈ Finset.antidiagonal k, f p =
          ∑ p ∈ Finset.antidiagonal k, pertDoubleTerm m p.1 p.2 * r ^ k from
        Finset.sum_congr rfl fun p hp ↦ by dsimp [f]; rw [Finset.mem_antidiagonal.mp hp],
      ← Finset.sum_mul, sum_antidiagonal_pertDoubleTerm hm0 k]
  have hfiber_norm : ∀ k : ℕ,
      ‖pertCoeff m k * r ^ k‖ ≤ ∑' x : {p : ℕ × ℕ // p.1 + p.2 = k}, |f (e ⟨k, x⟩)| := fun k ↦ by
    rw [Real.norm_eq_abs, ← hfiber_sum k]
    change |∑' x : {p : ℕ × ℕ // p.1 + p.2 = k},
      (fun y : Finset.antidiagonal k ↦ f y.1) (eAnt k x)| ≤
      ∑' x : {p : ℕ × ℕ // p.1 + p.2 = k}, (fun y : Finset.antidiagonal k ↦ |f y.1|) (eAnt k x)
    rw [(eAnt k).tsum_eq (fun y : Finset.antidiagonal k ↦ f y.1),
      (eAnt k).tsum_eq (fun y : Finset.antidiagonal k ↦ |f y.1|),
      tsum_fintype, tsum_fintype, Finset.univ_eq_attach]
    exact Finset.abs_sum_le_sum_abs _ _
  have hfib : ∀ k : ℕ, Summable (fun x : {p : ℕ × ℕ // p.1 + p.2 = k} ↦ f (e ⟨k, x⟩)) := fun k ↦
    ((eAnt k).summable_iff (f := fun y : Finset.antidiagonal k ↦ f y.1)).mpr
      (hasSum_fintype _).summable
  have htsum : (∑' k : ℕ, pertCoeff m k * r ^ k) = ∑' l : ℕ, pertScaledOuterTerm m r l := by
    calc ∑' k : ℕ, pertCoeff m k * r ^ k
        = ∑' k : ℕ, ∑' x : {p : ℕ × ℕ // p.1 + p.2 = k}, f x.1 :=
          tsum_congr fun k ↦ (hfiber_sum k).symm
      _ = ∑' s : Σ k : ℕ, {p : ℕ × ℕ // p.1 + p.2 = k}, f (e s) :=
          ((e.summable_iff.mpr hprod).tsum_sigma' hfib).symm
      _ = ∑' p : ℕ × ℕ, f p := e.tsum_eq f
      _ = ∑' l : ℕ, ∑' j : ℕ, f (l, j) := hprod.tsum_prod
      _ = ∑' l : ℕ, pertScaledOuterTerm m r l :=
          tsum_congr fun l ↦ (hasSum_pertDoubleTerm_inner hm hm0 hr.le l).tsum_eq
  exact ⟨(e.summable_iff.mpr hprod).sigma.congr hfiber_sum,
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hfiber_norm
      (e.summable_iff.mpr hprod_abs).sigma, htsum⟩

private lemma summable_and_tsum_seriesPowCoeff_mul_pow {m : ℕ} (hm : Even m) (hm0 : 0 < m)
    (p : ℕ) (s : ℝ) (hs : |s| < 1) :
    Summable (fun j : ℕ ↦ ‖seriesPowCoeff (pertSeries m) p j * s ^ j‖) ∧
      (∑' j : ℕ, seriesPowCoeff (pertSeries m) p j * s ^ j) =
        (∑' j : ℕ, pertCoeff m j * s ^ j) ^ p := by
  induction p with
  | zero =>
    have h0 : ∀ j ≠ 0, seriesPowCoeff (pertSeries m) 0 j * s ^ j = 0 := fun j hj ↦ by
      rw [seriesPowCoeff_def, pow_zero, PowerSeries.coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hj), zero_mul]
    exact ⟨summable_of_ne_finset_zero (s := {0}) fun j hj ↦ by
        rw [h0 j (Finset.mem_singleton.not.mp hj), norm_zero],
      (tsum_eq_single 0 h0).trans (by simp)⟩
  | succ p ih =>
    have h1 := summable_and_tsum_pertCoeff_mul_pow_of_lt hm hm0 hs
    have hterm : ∀ j : ℕ, (∑ ij ∈ Finset.antidiagonal j,
        (seriesPowCoeff (pertSeries m) p ij.1 * s ^ ij.1) * (pertCoeff m ij.2 * s ^ ij.2)) =
        seriesPowCoeff (pertSeries m) (p + 1) j * s ^ j := fun j ↦ by
      rw [seriesPowCoeff_def, pow_succ, PowerSeries.coeff_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun ij hij ↦ by
        rw [← Finset.mem_antidiagonal.mp hij, pow_add, coeff_pertSeries, ← seriesPowCoeff_def]; ring
    refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ by rw [← hterm j])
      (summable_sum_mul_antidiagonal_of_summable_norm' ih.1 ih.1.of_norm h1.2.1 h1.1).norm, ?_⟩
    rw [← tsum_congr hterm,
      ← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ih.1 h1.2.1, ih.2, pow_succ]

private lemma coeff_eq_zero_of_tsum_eq_zero_on_Ioo {d : ℕ → ℝ} {R : ℝ} (hR : 0 < R)
    (hsummable : Summable (fun k : ℕ ↦ |d k| * R ^ k))
    (hzero : ∀ s ∈ Set.Ioo (0 : ℝ) R, ∑' k : ℕ, d k * s ^ k = 0) (k : ℕ) : d k = 0 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hR_ne : (R ^ k) ≠ 0 := pow_ne_zero k hR.ne'
    have hshift_zero : ∀ s ∈ Set.Ioo (0 : ℝ) R, ∑' n : ℕ, d (k + n) * s ^ n = 0 := fun s hs ↦ by
      have hfull_sum : Summable (fun n : ℕ ↦ d n * s ^ n) := Summable.of_norm
        (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hs.1]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1.le hs.2.le n) (abs_nonneg _))
          hsummable)
      have hsplit := hfull_sum.sum_add_tsum_nat_add k
      rw [Finset.sum_eq_zero fun i hi ↦ by rw [ih i (Finset.mem_range.mp hi), zero_mul],
        zero_add] at hsplit
      have hmul : s ^ k * (∑' n : ℕ, d (k + n) * s ^ n) = 0 := by
        rw [← tsum_mul_left, show (fun n : ℕ ↦ s ^ k * (d (k + n) * s ^ n)) =
          fun n : ℕ ↦ d (n + k) * s ^ (n + k) from
          funext fun n ↦ by rw [Nat.add_comm n k, pow_add]; ring, hsplit, hzero s hs]
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero k hs.1.ne')
    have hcont : ContinuousOn (fun s : ℝ ↦ ∑' n : ℕ, d (k + n) * s ^ n) (Set.Icc 0 R) := by
      refine continuousOn_tsum (u := fun n : ℕ ↦ (R ^ k)⁻¹ * (|d (k + n)| * R ^ (k + n)))
        (fun n ↦ (continuous_const.mul (continuous_pow n)).continuousOn)
        (((summable_nat_add_iff k).mpr (hsummable.mul_left (R ^ k)⁻¹)).congr fun n ↦ by
          rw [Nat.add_comm n k]) fun n s hs ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hs.1]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs.2 n) (abs_nonneg _)).trans_eq
        (by rw [pow_add]; field_simp)
    have hlim0 : Filter.Tendsto (fun s : ℝ ↦ ∑' n : ℕ, d (k + n) * s ^ n)
        (nhdsWithin 0 (Set.Ioo 0 R)) (nhds (d k)) := by
      have h0 := (hcont 0 ⟨le_rfl, hR.le⟩).mono_left (nhdsWithin_le_iff.mpr
        (Filter.mem_of_superset self_mem_nhdsWithin Set.Ioo_subset_Icc_self))
      dsimp only at h0
      rwa [show (∑' n : ℕ, d (k + n) * (0 : ℝ) ^ n) = d k by
        rw [tsum_eq_single 0 (fun n hn ↦ by simp [hn])]; simp] at h0
    have hne : (nhdsWithin (0 : ℝ) (Set.Ioo 0 R)).NeBot :=
      Filter.neBot_of_le (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsGT hR))
    exact tendsto_nhds_unique hlim0 (tendsto_const_nhds.congr'
      (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s hs ↦ (hshift_zero s hs).symm))

private lemma pertSeries_eval_eq_of_Ioo {m : ℕ} (hm : Even m) (hm0 : 0 < m)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    let As := ∑' j : ℕ, pertCoeff m j * s ^ j
    ((1 + 2 * (m : ℝ)) - (m : ℝ) * s - (m : ℝ) * s * As) * As ^ m = 1 := by
  intro As
  have hm2 : 2 ≤ m := two_le_of_even_of_pos hm hm0
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have h1m_pos : (0 : ℝ) < 1 + (m : ℝ) := by positivity
  have hs_abs : |s| < 1 := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  set u : ℝ := 1 + 2 * (m : ℝ) - (m : ℝ) * s
  have hu_gt : 1 + (m : ℝ) < u := by dsimp [u]; nlinarith [hs.2]
  have hu_pos : 0 < u := lt_trans h1m_pos hu_gt
  set r : ℝ := (m : ℝ) * s * u ^ (-((m : ℝ) + 1) / m)
  have hr_pos : 0 < r := mul_pos (mul_pos hm_pos hs.1) (Real.rpow_pos_of_pos hu_pos _)
  have habs_neg_r : |-r| < (m : ℝ) * (1 + (m : ℝ)) ^ (-((m : ℝ) + 1) / m) := by
    rw [abs_neg, abs_of_pos hr_pos]; dsimp [r]
    rw [show -((m : ℝ) + 1) / m = -(((m : ℝ) + 1) / m) by ring,
      Real.rpow_neg hu_pos.le, Real.rpow_neg h1m_pos.le]
    exact (mul_lt_mul_of_pos_left
      ((inv_lt_inv₀ (Real.rpow_pos_of_pos hu_pos _) (Real.rpow_pos_of_pos h1m_pos _)).mpr
        (Real.rpow_lt_rpow h1m_pos.le hu_gt (by positivity)))
      (mul_pos hm_pos hs.1)).trans_le
      (mul_le_mul_of_nonneg_right (by nlinarith [hs.2]) (inv_nonneg.mpr (by positivity)))
  set Lr := ∑' n : ℕ, PowerSeries.coeff n (lagrangeParamInv m) * (-r) ^ n
  have hfeq := lagrangeParamInv_eval_functional_eq_of_abs_lt hm2 habs_neg_r
  dsimp only at hfeq; rw [hm.neg_pow] at hfeq
  have hs_ne : s ≠ 0 := hs.1.ne'
  have hu_ne : u ≠ 0 := hu_pos.ne'
  have hAs_eq : As = (u / ((m : ℝ) * s)) * Lr := by
    dsimp [As, Lr]
    rw [(summable_and_tsum_pertCoeff_mul_pow_of_lt hm hm0 hs_abs).2.2]
    have hsplit :=
      (summable_lagrangeParamInv_eval_of_abs_lt hm2 habs_neg_r).sum_add_tsum_nat_add 1
    rw [Finset.sum_range_one, pow_zero, mul_one, coeff_zero_lagrangeParamInv, zero_add] at hsplit
    rw [← hsplit, ← tsum_mul_left]
    refine tsum_congr fun l ↦ ?_
    dsimp [pertScaledOuterTerm, r]
    rw [coeff_succ_lagrangeParamInv hm0, pow_succ',
      show u ^ (-((m : ℝ) + 1) / m) = u⁻¹ * u ^ (-1 / (m : ℝ)) by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hu_pos]; congr 1; field_simp; ring,
      show -((m : ℝ) * s * (u⁻¹ * u ^ (-1 / (m : ℝ)))) =
        -(m : ℝ) * s * (u⁻¹ * u ^ (-1 / (m : ℝ))) by ring]
    have hlf_ne : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    field_simp; rfl
  have hLr_eq : Lr = ((m : ℝ) * s / u) * As := by rw [hAs_eq]; field_simp
  have hrm : r ^ m = ((m : ℝ) * s / u) ^ m * u⁻¹ := by
    dsimp [r]
    rw [div_pow, mul_pow, ← Real.rpow_natCast (u ^ (-((m : ℝ) + 1) / m)) m,
      ← Real.rpow_mul hu_pos.le,
      show (-((m : ℝ) + 1) / m) * (m : ℝ) = -(((m : ℝ) + 1)) by field_simp,
      Real.rpow_neg hu_pos.le, Real.rpow_add hu_pos, Real.rpow_natCast, Real.rpow_one]
    field_simp
  change (1 - Lr) * Lr ^ m = r ^ m at hfeq
  rw [hLr_eq, hrm, mul_pow] at hfeq
  have hcancel : (1 - (m : ℝ) * s / u * As) * As ^ m = u⁻¹ :=
    mul_left_cancel₀ (pow_ne_zero m (div_ne_zero (mul_ne_zero hm_ne hs_ne) hu_ne))
      (by linear_combination hfeq)
  exact (show u * ((1 - (m : ℝ) * s / u * As) * As ^ m) =
    ((1 + 2 * (m : ℝ)) - (m : ℝ) * s - (m : ℝ) * s * As) * As ^ m by
    field_simp; dsimp [u]; ring) ▸
    ((congr_arg (u * ·) hcancel).trans (mul_inv_cancel₀ hu_ne))

/-- **Eq. (5)** (`eq:recurrence_relation`): for every positive even $m$ and every $k \ge 1$, the
perturbation coefficients $a_k$ satisfy
$$(1 + 2m) c_{k,m} - m (c_{k-1,m} + c_{k-1,m+1}) = 0.$$ -/
theorem pertCoeff_satisfies_recurrence {m : ℕ} (hm : Even m) (hm0 : 0 < m)
    {k : ℕ} (hk : 1 ≤ k) :
    (1 + 2 * (m : ℝ)) * seriesPowCoeff (pertSeries m) m k -
      (m : ℝ) * (seriesPowCoeff (pertSeries m) m (k - 1) +
        seriesPowCoeff (pertSeries m) (m + 1) (k - 1)) = 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  let c := seriesPowCoeff (pertSeries m)
  let d : ℕ → ℝ := fun n ↦ (1 + 2 * (m : ℝ)) * c m (n + 1) - (m : ℝ) * (c m n + c (m + 1) n)
  have hd_sum : Summable (fun n : ℕ ↦ |d n| * (1 / 2 : ℝ) ^ n) := by
    have hm_s := (summable_and_tsum_seriesPowCoeff_mul_pow hm hm0 m (1 / 2) (by norm_num)).1
    have hm1_s :=
      (summable_and_tsum_seriesPowCoeff_mul_pow hm hm0 (m + 1) (1 / 2) (by norm_num)).1
    have hm_shift : Summable (fun n : ℕ ↦ |c m (n + 1)| * (1 / 2 : ℝ) ^ n) :=
      (((summable_nat_add_iff 1).mpr hm_s).mul_left 2).congr fun n ↦ by
        simp only [c, pow_succ', Real.norm_eq_abs, abs_mul, abs_pow,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((hm_shift.mul_left (1 + 2 * (m : ℝ))).add ((hm_s.add hm1_s).mul_left (m : ℝ)))
    have habs_le : |d n| ≤ (1 + 2 * (m : ℝ)) * |c m (n + 1)| +
        (m : ℝ) * (|c m n| + |c (m + 1) n|) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos hm_pos]
      gcongr; exact abs_add_le _ _
    simp only [c, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact (mul_le_mul_of_nonneg_right habs_le (by positivity)).trans_eq (by ring)
  have hd_zero_on_Ioo : ∀ s ∈ Set.Ioo (0 : ℝ) (1 / 2), ∑' n : ℕ, d n * s ^ n = 0 := by
    intro s hs
    have hs_abs : |s| < 1 := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hm_s := summable_and_tsum_seriesPowCoeff_mul_pow hm hm0 m s hs_abs
    have hm1_s := summable_and_tsum_seriesPowCoeff_mul_pow hm hm0 (m + 1) s hs_abs
    have hsplit_m := hm_s.1.of_norm.sum_add_tsum_nat_add 1
    have hconst_m : PowerSeries.constantCoeff (pertSeries m) = pertCoeff m 0 :=
      PowerSeries.constantCoeff_mk
    rw [Finset.sum_range_one, pow_zero, mul_one, seriesPowCoeff_zero, hconst_m,
      pertCoeff_zero_pow_even hm hm0] at hsplit_m
    have hsucc_eq : (∑' n : ℕ, c m (n + 1) * s ^ (n + 1)) =
        (∑' j : ℕ, pertCoeff m j * s ^ j) ^ m - 1 / (1 + 2 * (m : ℝ)) := by
      rw [← hm_s.2, ← hsplit_m, add_sub_cancel_left]
    have hmul_s : s * (∑' n : ℕ, d n * s ^ n) = 0 := by
      rw [← tsum_mul_left, show (fun n : ℕ ↦ s * (d n * s ^ n)) = fun n : ℕ ↦
          (1 + 2 * (m : ℝ)) * (c m (n + 1) * s ^ (n + 1)) -
            (m : ℝ) * (s * (c m n * s ^ n) + s * (c (m + 1) n * s ^ n)) from
          funext fun n ↦ by dsimp [d]; rw [pow_succ']; ring,
        (((summable_nat_add_iff 1).mpr hm_s.1.of_norm).mul_left (1 + 2 * (m : ℝ))).tsum_sub
          (((hm_s.1.of_norm.mul_left s).add (hm1_s.1.of_norm.mul_left s)).mul_left (m : ℝ)),
        tsum_mul_left, tsum_mul_left,
        (hm_s.1.of_norm.mul_left s).tsum_add (hm1_s.1.of_norm.mul_left s),
        tsum_mul_left, tsum_mul_left, hsucc_eq, hm_s.2, hm1_s.2]
      set As := ∑' j : ℕ, pertCoeff m j * s ^ j
      have hg := pertSeries_eval_eq_of_Ioo hm hm0 hs; dsimp only at hg
      have h12m_ne : 1 + 2 * (m : ℝ) ≠ 0 := by positivity
      linear_combination hg - (by field_simp : (1 + 2 * (m : ℝ)) * (1 / (1 + 2 * (m : ℝ))) = 1) +
        (by rw [pow_succ]; ring :
          (1 + 2 * (m : ℝ)) * (As ^ m - 1 / (1 + 2 * (m : ℝ))) -
            (m : ℝ) * (s * As ^ m + s * As ^ (m + 1)) =
          ((1 + 2 * (m : ℝ)) - (m : ℝ) * s - (m : ℝ) * s * As) * As ^ m -
            (1 + 2 * (m : ℝ)) * (1 / (1 + 2 * (m : ℝ))))
    exact (mul_eq_zero.mp hmul_s).resolve_left hs.1.ne'
  have hdk := coeff_eq_zero_of_tsum_eq_zero_on_Ioo (by norm_num : (0 : ℝ) < 1 / 2) hd_sum
    hd_zero_on_Ioo (k - 1)
  dsimp [d, c] at hdk
  rwa [Nat.sub_add_cancel hk] at hdk

/-- Exact formal power-series functional equation $g_{m,\epsilon}(x_{m,\epsilon}) = 0$ in
$\mathbb{R}\llbracket X \rrbracket$ for every positive even $m$:
$$x_{m,\epsilon}^m \bigl(2 + \tfrac{1}{m} - \epsilon(1 + x_{m,\epsilon})\bigr)
  - \tfrac{1}{m} = 0.$$ -/
theorem pertSeries_functional_eq {m : ℕ} (hm : Even m) (hm0 : 0 < m) :
    (pertSeries m) ^ m *
      (PowerSeries.C (2 + 1 / (m : ℝ)) - PowerSeries.X * (1 + pertSeries m)) -
      PowerSeries.C (1 / (m : ℝ)) = 0 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
  rw [show (pertSeries m) ^ m *
      (PowerSeries.C (2 + 1 / (m : ℝ)) - PowerSeries.X * (1 + pertSeries m)) -
      PowerSeries.C (1 / (m : ℝ)) =
    PowerSeries.C (2 + 1 / (m : ℝ)) * (pertSeries m) ^ m -
      PowerSeries.X * (pertSeries m) ^ m - PowerSeries.X * (pertSeries m) ^ (m + 1) -
      PowerSeries.C (1 / (m : ℝ)) by rw [pow_succ]; ring]
  ext k; rw [map_zero]
  simp only [map_sub, PowerSeries.coeff_C_mul, ← seriesPowCoeff_def]
  cases k with
  | zero =>
    rw [seriesPowCoeff_zero, pertSeries_def, PowerSeries.constantCoeff_mk,
      pertCoeff_zero_pow_even hm hm0]
    simp only [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_C, sub_zero]
    have h12m_ne : 1 + 2 * (m : ℝ) ≠ 0 := by positivity
    field_simp; ring
  | succ n =>
    simp only [PowerSeries.coeff_succ_X_mul, ← seriesPowCoeff_def]
    rw [PowerSeries.coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)),
      sub_zero]
    have hrec := pertCoeff_satisfies_recurrence hm hm0 (Nat.succ_pos n)
    rw [Nat.succ_sub_one] at hrec
    linear_combination (1 / (m : ℝ)) * hrec + (by field_simp; ring :
      (2 + 1 / (m : ℝ)) * seriesPowCoeff (pertSeries m) m (n + 1) -
        seriesPowCoeff (pertSeries m) m n - seriesPowCoeff (pertSeries m) (m + 1) n =
      (1 / (m : ℝ)) * ((1 + 2 * (m : ℝ)) * seriesPowCoeff (pertSeries m) m (n + 1) -
        (m : ℝ) * (seriesPowCoeff (pertSeries m) m n +
          seriesPowCoeff (pertSeries m) (m + 1) n)))

private lemma seriesPowCoeff_congr_le {A B : ℝ⟦X⟧} {n : ℕ}
    (h : ∀ j ≤ n, PowerSeries.coeff j A = PowerSeries.coeff j B) (p : ℕ) :
    ∀ j ≤ n, seriesPowCoeff A p j = seriesPowCoeff B p j := by
  induction p with
  | zero =>
    intro j _
    simp [seriesPowCoeff_def]
  | succ p ih =>
    intro j hj
    simp only [seriesPowCoeff_def, pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun xy hxy ↦ ?_
    have hxy' := Finset.mem_antidiagonal.mp hxy
    rw [← seriesPowCoeff_def, ← seriesPowCoeff_def,
      ih xy.1 (by omega), h xy.2 (by omega)]

private lemma functional_eq_coeff_succ {m : ℕ} {A : ℝ⟦X⟧}
    (hfeq : A ^ m * (PowerSeries.C (2 + 1 / (m : ℝ)) - PowerSeries.X * (1 + A)) -
      PowerSeries.C (1 / (m : ℝ)) = 0) (n : ℕ) :
    (2 + 1 / (m : ℝ)) * seriesPowCoeff A m (n + 1) -
      seriesPowCoeff A m n - seriesPowCoeff A (m + 1) n = 0 := by
  have hrew : A ^ m * (PowerSeries.C (2 + 1 / (m : ℝ)) - PowerSeries.X * (1 + A)) -
      PowerSeries.C (1 / (m : ℝ)) =
      PowerSeries.C (2 + 1 / (m : ℝ)) * A ^ m - PowerSeries.X * A ^ m -
        PowerSeries.X * A ^ (m + 1) - PowerSeries.C (1 / (m : ℝ)) := by
    rw [pow_succ]; ring
  have hcoeff := congr_arg (PowerSeries.coeff (n + 1)) (hrew.symm.trans hfeq)
  simpa only [map_sub, map_zero, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)),
    sub_zero, ← seriesPowCoeff_def] using hcoeff

/-- Uniqueness of the formal power series solution to $g_{m,\epsilon}(A) = 0$ with prescribed
constant term $A_0 = a_0$ (Section 5, Eq. (5) and p. 7). -/
theorem eq_pertSeries_of_functional_eq {m : ℕ} (hm : Even m) (hm0 : 0 < m) {A : ℝ⟦X⟧}
    (hA0 : PowerSeries.constantCoeff A = pertCoeff m 0)
    (hfeq : A ^ m * (PowerSeries.C (2 + 1 / (m : ℝ)) - PowerSeries.X * (1 + A)) -
      PowerSeries.C (1 / (m : ℝ)) = 0) :
    A = pertSeries m := by
  ext k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hA0, pertSeries_def,
        PowerSeries.constantCoeff_mk]
    | succ n =>
      have hle : ∀ j ≤ n, PowerSeries.coeff j A = PowerSeries.coeff j (pertSeries m) :=
        fun j hj ↦ ih j (Nat.lt_succ_of_le hj)
      have hpow_mn : seriesPowCoeff A m n = seriesPowCoeff (pertSeries m) m n :=
        seriesPowCoeff_congr_le hle m n le_rfl
      have hpow_m1n : seriesPowCoeff A (m + 1) n = seriesPowCoeff (pertSeries m) (m + 1) n :=
        seriesPowCoeff_congr_le hle (m + 1) n le_rfl
      have hrecA := functional_eq_coeff_succ hfeq n
      have hrecB := functional_eq_coeff_succ (pertSeries_functional_eq hm hm0) n
      rw [hpow_mn, hpow_m1n] at hrecA
      have h2m_pos : (0 : ℝ) < 2 + 1 / (m : ℝ) := by positivity
      have hpow_succ : seriesPowCoeff A m (n + 1) = seriesPowCoeff (pertSeries m) m (n + 1) :=
        mul_left_cancel₀ h2m_pos.ne' (by linear_combination hrecA - hrecB)
      have hmA := seriesPowCoeff_succ_miller A m (Nat.succ_pos n)
      have hmB := seriesPowCoeff_succ_miller (pertSeries m) m (Nat.succ_pos n)
      have hB0 : PowerSeries.constantCoeff (pertSeries m) = pertCoeff m 0 :=
        PowerSeries.constantCoeff_mk
      rw [hA0, hpow_succ] at hmA
      rw [hB0] at hmB
      have hrhs_eq :
          ∑ l ∈ Finset.Icc 1 (n + 1),
            (((m + 1 : ℝ) * (l : ℝ) - ((n + 1 : ℕ) : ℝ)) * PowerSeries.coeff l A *
              seriesPowCoeff A m (n + 1 - l)) =
          ∑ l ∈ Finset.Icc 1 (n + 1),
            (((m + 1 : ℝ) * (l : ℝ) - ((n + 1 : ℕ) : ℝ)) *
              PowerSeries.coeff l (pertSeries m) *
              seriesPowCoeff (pertSeries m) m (n + 1 - l)) :=
        hmA.symm.trans hmB
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos n),
        Finset.sum_Icc_succ_top (Nat.succ_pos n)] at hrhs_eq
      have hprefix :
          ∑ l ∈ Finset.Icc 1 n,
            (((m + 1 : ℝ) * (l : ℝ) - ((n + 1 : ℕ) : ℝ)) * PowerSeries.coeff l A *
              seriesPowCoeff A m (n + 1 - l)) =
          ∑ l ∈ Finset.Icc 1 n,
            (((m + 1 : ℝ) * (l : ℝ) - ((n + 1 : ℕ) : ℝ)) *
              PowerSeries.coeff l (pertSeries m) *
              seriesPowCoeff (pertSeries m) m (n + 1 - l)) := by
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        rcases Finset.mem_Icc.mp hl with ⟨hl1, hln⟩
        rw [hle l hln, seriesPowCoeff_congr_le hle m (n + 1 - l) (by omega)]
      rw [hprefix] at hrhs_eq
      have htop := add_left_cancel hrhs_eq
      simp only [Nat.sub_self, seriesPowCoeff_zero, hA0, hB0] at htop
      have hlead :
          ((m : ℝ) * ((n + 1 : ℕ) : ℝ) * (pertCoeff m 0) ^ m) * PowerSeries.coeff (n + 1) A =
          ((m : ℝ) * ((n + 1 : ℕ) : ℝ) * (pertCoeff m 0) ^ m) *
            PowerSeries.coeff (n + 1) (pertSeries m) := by
        linear_combination htop
      have ha0m_ne : (pertCoeff m 0) ^ m ≠ 0 := by
        rw [pertCoeff_zero_pow_even hm hm0]
        positivity
      have hfactor_ne : (m : ℝ) * ((n + 1 : ℕ) : ℝ) * (pertCoeff m 0) ^ m ≠ 0 :=
        mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hm0.ne') (Nat.cast_ne_zero.mpr (by omega)))
          ha0m_ne
      exact mul_left_cancel₀ hfactor_ne hlead

end Papers.arxiv_2105_00135
