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

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2105_00135.Basic
public import Papers.arxiv_2105_00135.PerturbationRecurrence
public import Papers.arxiv_2105_00135.SeriesPowers

import Papers.arxiv_2105_00135.LagrangeSeries

/-!
# Perturbation Series Convergence, Eq. (4), and Theorem 3 for $x_m$

This module builds on `Papers.arxiv_2105_00135.SeriesPowers` and
`Papers.arxiv_2105_00135.PerturbationRecurrence` to formalize the analytic convergence and
functional equation of the perturbation series in Section 5 of Aaron Hendrickson and Claude F.
Leibovici, *Exact and approximate solutions to the minimum of $1+x+\cdots+x^{2n}$*
(`arXiv:2105.00135v4`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Convergence of the parameterized perturbation series** (`summable_pertCoeff_mul_pow`,
   `summable_norm_pertCoeff_mul_pow`): absolute convergence of
   $x_{m,\epsilon} = \sum_{k=0}^\infty a_k \epsilon^k$ for every positive even $m$ and
   $|\epsilon| \le 1$ via Fubini rearrangement against the Lagrange inversion series.
2. **Theorem 3** (`summable_pertCoeff`, `summable_norm_pertCoeff`, `minimizer_eq_tsum_pertCoeff`):
   absolute convergence of $\sum_{k=0}^\infty a_k$ and equality $x_m = \sum_{k=0}^\infty a_k$ at
   $\epsilon = 1$.
3. **Analytic functional equation Eq. (4)** (`perturbedPoly_eval_tsum_pertCoeff`):
   $g_{m,\epsilon}(x_{m,\epsilon}) = 0$ for every positive even $m$ and every $|\epsilon| \le 1$,
   proved via Cauchy-product evaluation of powers of $x_{m,\epsilon}$ and
   `pertSeries_functional_eq`.

## Main declarations

* `Papers.arxiv_2105_00135.summable_pertCoeff_mul_pow`,
  `Papers.arxiv_2105_00135.summable_norm_pertCoeff_mul_pow`: convergence and absolute convergence
  of $\sum_{k=0}^\infty a_k r^k$ for $|r| \le 1$.
* `Papers.arxiv_2105_00135.summable_pertCoeff`,
  `Papers.arxiv_2105_00135.summable_norm_pertCoeff`,
  `Papers.arxiv_2105_00135.minimizer_eq_tsum_pertCoeff`: Theorem 3
  ($x_m = \sum_{k=0}^\infty a_k$).
* `Papers.arxiv_2105_00135.perturbedPoly_eval_tsum_pertCoeff`: Eq. (4) analytic root identity
  $g_{m,r}\!\left(\sum_{k=0}^\infty a_k r^k\right) = 0$ for $|r| \le 1$.

## Source correspondence

* `hendrickson_leibovici_manuscript.tex` (`arXiv:2105.00135v4`):
  * Eq. (4) (``): `perturbedPoly_eval_tsum_pertCoeff`.
  * Theorem 3 (``): `summable_pertCoeff`,
    `summable_norm_pertCoeff`, `minimizer_eq_tsum_pertCoeff`.

## Formalization notes

* None.
-/

public section

namespace Papers.arxiv_2105_00135

open scoped PowerSeries

/-! ### Convergence of the perturbation series and Theorem 3 -/

private lemma abs_lagrangeSeriesTerm {m : ℕ} (hm0 : 0 < m) (l : ℕ) :
    |lagrangeSeriesTerm m l| =
      ((1 + (m : ℝ)) ^ (-1 / (m : ℝ)) / (m : ℝ)) *
        (Real.Gamma (((m : ℝ) * l + l + 1) / m) / Real.Gamma (((m : ℝ) + l + 1) / m)) *
        (((m : ℝ) * (1 + (m : ℝ)) ^ (-((m : ℝ) + 1) / m)) ^ l / (l.factorial : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have h1m_pos : (0 : ℝ) < 1 + (m : ℝ) := by positivity
  have hg_pos : 0 < Real.Gamma (((m : ℝ) * l + l + 1) / m) /
      Real.Gamma (((m : ℝ) + l + 1) / m) :=
    div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by positivity))
  have hlf_pos : (0 : ℝ) < (l.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos l)
  rw [lagrangeSeriesTerm_def]
  simp only [abs_div, abs_mul, abs_pow, abs_neg, abs_of_pos hm_pos, abs_of_pos hg_pos,
    abs_of_pos hlf_pos, abs_of_pos (by positivity : (0 : ℝ) < (1 + (m : ℝ)) ^ (-1 / (m : ℝ))),
    abs_of_pos (by positivity : (0 : ℝ) < (1 + (m : ℝ)) ^ (-((m : ℝ) + 1) / m))]

private lemma pertScaledOuterTerm_eq (m : ℕ) (r : ℝ) (l : ℕ) :
    pertScaledOuterTerm m r l =
      -((1 + 2 * (m : ℝ) - (m : ℝ) * r) ^ (-1 / (m : ℝ))) / (m : ℝ) *
        (Real.Gamma (((m : ℝ) * l + l + 1) / m) / Real.Gamma (((m : ℝ) + l + 1) / m)) *
        ((-(m : ℝ) * r * (1 + 2 * (m : ℝ) - (m : ℝ) * r) ^ (-((m : ℝ) + 1) / m)) ^ l /
          (l.factorial : ℝ)) :=
  rfl

private lemma summable_pertScaledOuterTerm_abs {m : ℕ} (hm : Even m) (hm0 : 0 < m)
    {r : ℝ} (hr : |r| ≤ 1) : Summable (fun l : ℕ ↦ |pertScaledOuterTerm m |r| l|) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have h1m_pos : (0 : ℝ) < 1 + (m : ℝ) := by positivity
  set u : ℝ := 1 + 2 * (m : ℝ) - (m : ℝ) * |r|
  have hu_ge : 1 + (m : ℝ) ≤ u := by dsimp [u]; nlinarith [abs_nonneg r]
  have hu_pos : 0 < u := lt_of_lt_of_le h1m_pos hu_ge
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun l ↦ ?_)
    (summable_norm_lagrangeSeriesTerm hm hm0)
  rw [abs_lagrangeSeriesTerm hm0 l, pertScaledOuterTerm_eq]
  have hu_def : 1 + 2 * (m : ℝ) - (m : ℝ) * |r| = u := rfl
  simp only [hu_def]
  have hrpow1 : u ^ (-1 / (m : ℝ)) ≤ (1 + (m : ℝ)) ^ (-1 / (m : ℝ)) := by
    rw [show -1 / (m : ℝ) = -((1 : ℝ) / (m : ℝ)) by ring, Real.rpow_neg hu_pos.le,
      Real.rpow_neg h1m_pos.le, inv_le_inv₀ (by positivity) (by positivity)]
    exact Real.rpow_le_rpow h1m_pos.le hu_ge (by positivity)
  have hrpow2 : u ^ (-((m : ℝ) + 1) / (m : ℝ)) ≤ (1 + (m : ℝ)) ^ (-((m : ℝ) + 1) / (m : ℝ)) := by
    rw [show -((m : ℝ) + 1) / (m : ℝ) = -(((m : ℝ) + 1) / (m : ℝ)) by ring,
      Real.rpow_neg hu_pos.le, Real.rpow_neg h1m_pos.le,
      inv_le_inv₀ (by positivity) (by positivity)]
    exact Real.rpow_le_rpow h1m_pos.le hu_ge (by positivity)
  have hg_pos : 0 < Real.Gamma (((m : ℝ) * l + l + 1) / (m : ℝ)) /
      Real.Gamma (((m : ℝ) + l + 1) / (m : ℝ)) :=
    div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by positivity))
  have hlf_pos : (0 : ℝ) < (l.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos l)
  have hmr : (m : ℝ) * |r| ≤ (m : ℝ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hr hm_pos.le
  have hbase_le : (m : ℝ) * |r| * u ^ (-((m : ℝ) + 1) / (m : ℝ)) ≤
      (m : ℝ) * (1 + (m : ℝ)) ^ (-((m : ℝ) + 1) / (m : ℝ)) :=
    (mul_le_mul_of_nonneg_left hrpow2 (by positivity)).trans
      (mul_le_mul_of_nonneg_right hmr (by positivity))
  simp only [abs_div, abs_mul, abs_pow, abs_neg, abs_abs, abs_of_pos hm_pos, abs_of_pos hg_pos,
    abs_of_pos hlf_pos, abs_of_pos (by positivity : (0 : ℝ) < u ^ (-1 / (m : ℝ))),
    abs_of_pos (by positivity : (0 : ℝ) < u ^ (-((m : ℝ) + 1) / m))]
  gcongr

private lemma summable_and_tsum_pertCoeff_mul_pow {m : ℕ} (hm : Even m) (hm0 : 0 < m)
    {r : ℝ} (hr : |r| ≤ 1) :
    Summable (fun k : ℕ ↦ pertCoeff m k * r ^ k) ∧
      Summable (fun k : ℕ ↦ ‖pertCoeff m k * r ^ k‖) ∧
      (∑' k : ℕ, pertCoeff m k * r ^ k) = ∑' l : ℕ, pertScaledOuterTerm m r l := by
  let f : ℕ × ℕ → ℝ := fun p ↦ pertDoubleTerm m p.1 p.2 * r ^ (p.1 + p.2)
  have hprod_abs : Summable (fun p : ℕ × ℕ ↦ |f p|) := by
    rw [summable_prod_of_nonneg (fun _ ↦ abs_nonneg _)]
    refine ⟨fun l ↦ (hasSum_abs_pertDoubleTerm_inner hm hm0 hr l).summable, ?_⟩
    rw [show (fun l : ℕ ↦ ∑' j : ℕ, |f (l, j)|) = fun l : ℕ ↦ |pertScaledOuterTerm m |r| l| from
      funext fun l ↦ (hasSum_abs_pertDoubleTerm_inner hm hm0 hr l).tsum_eq]
    exact summable_pertScaledOuterTerm_abs hm hm0 hr
  have hprod : Summable f := hprod_abs.of_abs
  let e := Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ ↦ p.1 + p.2)
  have hsig_abs := e.summable_iff.mpr hprod_abs
  have hsig := e.summable_iff.mpr hprod
  let eAnt : ∀ k : ℕ, {p : ℕ × ℕ // p.1 + p.2 = k} ≃ Finset.antidiagonal k := fun k ↦
    { toFun := fun x ↦ ⟨x.1, Finset.mem_antidiagonal.mpr x.2⟩
      invFun := fun y ↦ ⟨y.1, Finset.mem_antidiagonal.mp y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hfiber_sum : ∀ k : ℕ,
      (∑' x : {p : ℕ × ℕ // p.1 + p.2 = k}, f x.1) = pertCoeff m k * r ^ k := fun k ↦ by
    change (∑' x : {p : ℕ × ℕ // p.1 + p.2 = k},
      (fun y : Finset.antidiagonal k ↦ f y.1) (eAnt k x)) = _
    rw [(eAnt k).tsum_eq (fun y : Finset.antidiagonal k ↦ f y.1), tsum_fintype,
      Finset.univ_eq_attach, Finset.sum_attach (Finset.antidiagonal k) f]
    have hsum_eq : ∑ p ∈ Finset.antidiagonal k, f p =
        ∑ p ∈ Finset.antidiagonal k, pertDoubleTerm m p.1 p.2 * r ^ k :=
      Finset.sum_congr rfl fun p hp ↦ by dsimp [f]; rw [Finset.mem_antidiagonal.mp hp]
    rw [hsum_eq, ← Finset.sum_mul, sum_antidiagonal_pertDoubleTerm hm0 k]
  have hfiber_norm : ∀ k : ℕ,
      ‖pertCoeff m k * r ^ k‖ ≤ ∑' x : {p : ℕ × ℕ // p.1 + p.2 = k}, |f (e ⟨k, x⟩)| := fun k ↦ by
    rw [Real.norm_eq_abs, ← hfiber_sum k]
    dsimp only [e]
    change |∑' x : {p : ℕ × ℕ // p.1 + p.2 = k},
      (fun y : Finset.antidiagonal k ↦ f y.1) (eAnt k x)| ≤
      ∑' x : {p : ℕ × ℕ // p.1 + p.2 = k},
        (fun y : Finset.antidiagonal k ↦ |f y.1|) (eAnt k x)
    rw [(eAnt k).tsum_eq (fun y : Finset.antidiagonal k ↦ f y.1),
      (eAnt k).tsum_eq (fun y : Finset.antidiagonal k ↦ |f y.1|),
      tsum_fintype, tsum_fintype, Finset.univ_eq_attach]
    exact Finset.abs_sum_le_sum_abs _ _
  have hfib_summable : ∀ k : ℕ,
      Summable (fun x : {p : ℕ × ℕ // p.1 + p.2 = k} ↦ f (e ⟨k, x⟩)) := fun k ↦
    ((eAnt k).summable_iff (f := fun y : Finset.antidiagonal k ↦ f y.1)).mpr
      (hasSum_fintype _).summable
  have htsum_eq : (∑' k : ℕ, pertCoeff m k * r ^ k) = ∑' l : ℕ, pertScaledOuterTerm m r l := by
    calc
      ∑' k : ℕ, pertCoeff m k * r ^ k
          = ∑' k : ℕ, ∑' x : {p : ℕ × ℕ // p.1 + p.2 = k}, f x.1 :=
            tsum_congr fun k ↦ (hfiber_sum k).symm
      _ = ∑' s : Σ k : ℕ, {p : ℕ × ℕ // p.1 + p.2 = k}, f (e s) :=
            (hsig.tsum_sigma' hfib_summable).symm
      _ = ∑' p : ℕ × ℕ, f p := e.tsum_eq f
      _ = ∑' l : ℕ, ∑' j : ℕ, f (l, j) := hprod.tsum_prod
      _ = ∑' l : ℕ, pertScaledOuterTerm m r l :=
            tsum_congr fun l ↦ (hasSum_pertDoubleTerm_inner hm hm0 hr l).tsum_eq
  exact ⟨hsig.sigma.congr hfiber_sum,
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hfiber_norm hsig_abs.sigma, htsum_eq⟩

/-- Summability of the parameterized perturbation series $\sum_{k=0}^\infty a_k r^k$ for every
positive even $m$ and $|r| \le 1$. -/
theorem summable_pertCoeff_mul_pow {m : ℕ} (hm : Even m) (hm0 : 0 < m)
    {r : ℝ} (hr : |r| ≤ 1) :
    Summable (fun k : ℕ ↦ pertCoeff m k * r ^ k) :=
  (summable_and_tsum_pertCoeff_mul_pow hm hm0 hr).1

/-- Absolute summability of the parameterized perturbation series $\sum_{k=0}^\infty |a_k r^k|$
for every positive even $m$ and $|r| \le 1$. -/
theorem summable_norm_pertCoeff_mul_pow {m : ℕ} (hm : Even m) (hm0 : 0 < m)
    {r : ℝ} (hr : |r| ≤ 1) :
    Summable (fun k : ℕ ↦ ‖pertCoeff m k * r ^ k‖) :=
  (summable_and_tsum_pertCoeff_mul_pow hm hm0 hr).2.1

/-- Summability of the perturbation series $\sum_{k=0}^\infty a_k$ for every positive even $m$. -/
theorem summable_pertCoeff {m : ℕ} (hm : Even m) (hm0 : 0 < m) : Summable (pertCoeff m) := by
  simpa only [one_pow, mul_one] using
    summable_pertCoeff_mul_pow hm hm0 (r := 1) (by norm_num)

/-- Absolute summability of the perturbation series $\sum_{k=0}^\infty |a_k|$ for every positive
even $m$. -/
theorem summable_norm_pertCoeff {m : ℕ} (hm : Even m) (hm0 : 0 < m) :
    Summable (fun k : ℕ ↦ ‖pertCoeff m k‖) := by
  simpa only [one_pow, mul_one] using
    summable_norm_pertCoeff_mul_pow hm hm0 (r := 1) (by norm_num)

/-- **Theorem 3** (`thm:xm_closed_form_2`): for every positive even integer $m$, the unique
minimizer $x_m$ of $f_m$ equals the sum of the perturbation series $\sum_{k=0}^\infty a_k$. -/
theorem minimizer_eq_tsum_pertCoeff {m : ℕ} (hm : Even m) (hm0 : 0 < m) :
    minimizer hm hm0 = ∑' k : ℕ, pertCoeff m k := by
  have h := (summable_and_tsum_pertCoeff_mul_pow hm hm0 (r := 1) (by norm_num)).2.2
  simp only [one_pow, mul_one] at h
  have houter : (fun l : ℕ ↦ pertScaledOuterTerm m 1 l) = lagrangeSeriesTerm m := by
    ext l; rw [pertScaledOuterTerm_eq, lagrangeSeriesTerm_def]
    rw [show 1 + 2 * (m : ℝ) - (m : ℝ) * 1 = 1 + (m : ℝ) by ring, mul_one]
  rw [h, houter, ← minimizer_eq_tsum_lagrangeSeriesTerm hm hm0]

/-! ### Analytic functional equation Eq. (4) on $|r| \le 1$ -/

private lemma summable_and_tsum_seriesPowCoeff_mul_pow {m : ℕ} (hm : Even m) (hm0 : 0 < m)
    (p : ℕ) {r : ℝ} (hr : |r| ≤ 1) :
    Summable (fun j : ℕ ↦ ‖seriesPowCoeff (pertSeries m) p j * r ^ j‖) ∧
      (∑' j : ℕ, seriesPowCoeff (pertSeries m) p j * r ^ j) =
        (∑' j : ℕ, pertCoeff m j * r ^ j) ^ p := by
  induction p with
  | zero =>
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun j hj ↦ ?_,
      (tsum_eq_single 0 fun j hj ↦ ?_).trans (by simp)⟩
    · simp only [Finset.mem_singleton] at hj
      rw [seriesPowCoeff_def, pow_zero, PowerSeries.coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hj), zero_mul, norm_zero]
    · rw [seriesPowCoeff_def, pow_zero, PowerSeries.coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hj), zero_mul]
  | succ p ih =>
    have h1 := summable_pertCoeff_mul_pow hm hm0 hr
    have h1_norm := summable_norm_pertCoeff_mul_pow hm hm0 hr
    have hterm : ∀ j : ℕ, (∑ ij ∈ Finset.antidiagonal j,
        (seriesPowCoeff (pertSeries m) p ij.1 * r ^ ij.1) *
          (pertCoeff m ij.2 * r ^ ij.2)) =
        seriesPowCoeff (pertSeries m) (p + 1) j * r ^ j := fun j ↦ by
      rw [seriesPowCoeff_def, pow_succ, PowerSeries.coeff_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun ij hij ↦ by
        rw [← Finset.mem_antidiagonal.mp hij, pow_add, coeff_pertSeries, ← seriesPowCoeff_def]
        ring
    refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ by rw [← hterm j])
      (summable_sum_mul_antidiagonal_of_summable_norm' ih.1 ih.1.of_norm h1_norm h1).norm, ?_⟩
    rw [← tsum_congr hterm,
      ← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ih.1 h1_norm, ih.2, pow_succ]

private lemma summable_and_tsum_X_mul_seriesPowCoeff_mul_pow {m : ℕ} (hm : Even m) (hm0 : 0 < m)
    (p : ℕ) {r : ℝ} (hr : |r| ≤ 1) :
    Summable (fun j : ℕ ↦ PowerSeries.coeff j (PowerSeries.X * (pertSeries m) ^ p) * r ^ j) ∧
      (∑' j : ℕ, PowerSeries.coeff j (PowerSeries.X * (pertSeries m) ^ p) * r ^ j) =
        r * (∑' j : ℕ, pertCoeff m j * r ^ j) ^ p := by
  have hp := summable_and_tsum_seriesPowCoeff_mul_pow hm hm0 p hr
  have hshift : Summable (fun n : ℕ ↦
      PowerSeries.coeff (n + 1) (PowerSeries.X * (pertSeries m) ^ p) * r ^ (n + 1)) := by
    refine (hp.1.of_norm.mul_left r).congr fun n ↦ ?_
    rw [PowerSeries.coeff_succ_X_mul, seriesPowCoeff_def, pow_succ']
    ring
  have hsum : Summable (fun j : ℕ ↦
      PowerSeries.coeff j (PowerSeries.X * (pertSeries m) ^ p) * r ^ j) :=
    (summable_nat_add_iff 1).mp hshift
  refine ⟨hsum, ?_⟩
  have hsplit := hsum.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one, PowerSeries.coeff_zero_X_mul, zero_mul, zero_add] at hsplit
  rw [← hsplit]
  have htail : (fun n : ℕ ↦
      PowerSeries.coeff (n + 1) (PowerSeries.X * (pertSeries m) ^ p) * r ^ (n + 1)) =
      fun n : ℕ ↦ r * (seriesPowCoeff (pertSeries m) p n * r ^ n) := funext fun n ↦ by
    rw [PowerSeries.coeff_succ_X_mul, seriesPowCoeff_def, pow_succ']
    ring
  rw [htail, tsum_mul_left, hp.2]

/-- **Eq. (4)** (`eq:pert_series_gen_form`): for every positive even integer $m$ and every
$|r| \le 1$, the convergent perturbation series $x_{m,r} = \sum_{k=0}^\infty a_k r^k$ satisfies
$g_{m,r}(x_{m,r}) = 0$. -/
theorem perturbedPoly_eval_tsum_pertCoeff {m : ℕ} (hm : Even m) (hm0 : 0 < m)
    {r : ℝ} (hr : |r| ≤ 1) :
    (perturbedPoly m r).eval (∑' k : ℕ, pertCoeff m k * r ^ k) = 0 := by
  set xr : ℝ := ∑' k : ℕ, pertCoeff m k * r ^ k
  have hm_s := summable_and_tsum_seriesPowCoeff_mul_pow hm hm0 m hr
  have hXm_s := summable_and_tsum_X_mul_seriesPowCoeff_mul_pow hm hm0 m hr
  have hXm1_s := summable_and_tsum_X_mul_seriesPowCoeff_mul_pow hm hm0 (m + 1) hr
  let u₁ : ℕ → ℝ := fun j ↦
    PowerSeries.coeff j (PowerSeries.C (2 + 1 / (m : ℝ)) * (pertSeries m) ^ m) * r ^ j
  let u₂ : ℕ → ℝ := fun j ↦ PowerSeries.coeff j (PowerSeries.X * (pertSeries m) ^ m) * r ^ j
  let u₃ : ℕ → ℝ := fun j ↦ PowerSeries.coeff j (PowerSeries.X * (pertSeries m) ^ (m + 1)) * r ^ j
  let u₄ : ℕ → ℝ := fun j ↦ PowerSeries.coeff j (PowerSeries.C (1 / (m : ℝ))) * r ^ j
  have hu₁_eq : u₁ = fun j ↦ (2 + 1 / (m : ℝ)) * (seriesPowCoeff (pertSeries m) m j * r ^ j) :=
    funext fun j ↦ by dsimp [u₁]; rw [PowerSeries.coeff_C_mul, seriesPowCoeff_def, mul_assoc]
  have hu₁_sum : Summable u₁ := hu₁_eq ▸ hm_s.1.of_norm.mul_left (2 + 1 / (m : ℝ))
  have hu₁_tsum : ∑' j : ℕ, u₁ j = (2 + 1 / (m : ℝ)) * xr ^ m := by
    rw [hu₁_eq, tsum_mul_left, hm_s.2]
  have hu₂_sum : Summable u₂ := hXm_s.1
  have hu₃_sum : Summable u₃ := hXm1_s.1
  have hu₄_zero : ∀ j ≠ 0, u₄ j = 0 := fun j hj ↦ by
    dsimp [u₄]
    rw [PowerSeries.coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h hj), zero_mul]
  have hu₄_sum : Summable u₄ := summable_of_ne_finset_zero (s := {0}) fun j hj ↦
    hu₄_zero j (Finset.mem_singleton.not.mp hj)
  have hu₄_tsum : ∑' j : ℕ, u₄ j = 1 / (m : ℝ) := by
    rw [tsum_eq_single 0 hu₄_zero]
    simp [u₄]
  have hcomb_zero : ∀ j : ℕ, u₁ j - u₂ j - u₃ j - u₄ j = 0 := fun j ↦ by
    have hfun := pertSeries_functional_eq hm hm0
    have hrew : (pertSeries m) ^ m *
        (PowerSeries.C (2 + 1 / (m : ℝ)) - PowerSeries.X * (1 + pertSeries m)) -
        PowerSeries.C (1 / (m : ℝ)) =
        PowerSeries.C (2 + 1 / (m : ℝ)) * (pertSeries m) ^ m -
          PowerSeries.X * (pertSeries m) ^ m - PowerSeries.X * (pertSeries m) ^ (m + 1) -
          PowerSeries.C (1 / (m : ℝ)) := by
      rw [pow_succ]; ring
    have hc := congr_arg (fun P : ℝ⟦X⟧ ↦ PowerSeries.coeff j P * r ^ j) (hrew.symm.trans hfun)
    simpa only [map_sub, map_zero, zero_mul, sub_mul] using hc
  have htsum_comb : (∑' j : ℕ, u₁ j) - (∑' j : ℕ, u₂ j) - (∑' j : ℕ, u₃ j) - (∑' j : ℕ, u₄ j) =
      0 := by
    rw [← hu₁_sum.tsum_sub hu₂_sum, ← (hu₁_sum.sub hu₂_sum).tsum_sub hu₃_sum,
      ← ((hu₁_sum.sub hu₂_sum).sub hu₃_sum).tsum_sub hu₄_sum]
    simp_rw [hcomb_zero, tsum_zero]
  rw [hu₁_tsum, hXm_s.2, hXm1_s.2, hu₄_tsum] at htsum_comb
  rw [perturbedPoly_eval]
  linear_combination htsum_comb + (by rw [pow_succ]; ring :
    xr ^ m * (2 - (1 + xr) * r + 1 / (m : ℝ)) - 1 / (m : ℝ) =
      (2 + 1 / (m : ℝ)) * xr ^ m - r * xr ^ m - r * xr ^ (m + 1) - 1 / (m : ℝ))

end Papers.arxiv_2105_00135
