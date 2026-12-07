module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stéphane Fischler, "Linear independence of
   odd zeta values using Siegel's lemma", arXiv:2109.10136 (v3), https://arxiv.org/abs/2109.10136,
   DOI: https://doi.org/10.1112/jlms.70535. Original paper copyright (c) 2026 Stéphane Fischler,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Laurent Expansions and Logarithmic Remainders

This module formalizes the rational function
$F_n(t) = \sum_{i=1}^a \sum_{j=0}^n c_{i,j} / (t + j)^i$, its $p$-th derivatives $F_n^{(p)}(t)$,
its Laurent expansion at infinity on the domain $|t| > n$ (away from the poles $0, -1, \dots, -n$)
with integer coefficients $\mathfrak{A}_d$, and the Fischler–Rivoal logarithmic remainder
$R_n(z) = \sum_{i=1}^a P_i(z) (-1)^{i-1} (\log z)^{i-1} / (i - 1)!$ together with the equivalence
between vanishing of the first $M - 1$ Laurent coefficients $\mathfrak{A}_d$, the asymptotic decay
$F_n(t) = O(t^{-M})$ as $|t| \to \infty$, the local estimate $R_n(z) = O((z - 1)^{M - 1})$ as
$z \to 1$, and vanishing of the first $M - 1$ derivatives of $R_n$ at $z = 1$. All declarations in
this module are proved under standard Lean axioms.

## Main declarations

- **Rational function and Laurent expansion**:
  `Papers.arxiv_2109_10136.ratFn`, `Papers.arxiv_2109_10136.ratFn_def`,
  `Papers.arxiv_2109_10136.ratFnDeriv`, `Papers.arxiv_2109_10136.ratFnDeriv_def`,
  `Papers.arxiv_2109_10136.ratFnDeriv_zero`, `Papers.arxiv_2109_10136.hasDerivAt_ratFnDeriv`,
  `Papers.arxiv_2109_10136.iteratedDeriv_ratFn`, `Papers.arxiv_2109_10136.laurentCoeff`,
  `Papers.arxiv_2109_10136.laurentCoeff_def`, `Papers.arxiv_2109_10136.laurentCoeff_zero`,
  `Papers.arxiv_2109_10136.hasSum_ratFn_laurent`,
  `Papers.arxiv_2109_10136.hasSum_ratFnDeriv_laurent`,
  `Papers.arxiv_2109_10136.summable_norm_ratFnDeriv_laurent`,
  `Papers.arxiv_2109_10136.exists_bound_ratFnDeriv_of_laurentCoeff_eq_zero`,
  `Papers.arxiv_2109_10136.ratFn_isBigO_iff_laurentCoeff_eq_zero`,
  `Papers.arxiv_2109_10136.ratFn_isBigO_cobounded_iff_laurentCoeff_eq_zero`.
- **Logarithmic remainder and vanishing equivalences**:
  `Papers.arxiv_2109_10136.polyP`, `Papers.arxiv_2109_10136.polyP_def`,
  `Papers.arxiv_2109_10136.natDegree_polyP_le`, `Papers.arxiv_2109_10136.eval_map_polyP`,
  `Papers.arxiv_2109_10136.logRemFn`, `Papers.arxiv_2109_10136.logRemFn_def`,
  `Papers.arxiv_2109_10136.analyticAt_logRemFn`, `Papers.arxiv_2109_10136.hasSum_logRemFn`,
  `Papers.arxiv_2109_10136.laurentCoeff_eq_zero_iff_logRemFn_isBigO`,
  `Papers.arxiv_2109_10136.laurentCoeff_eq_zero_iff_iteratedDeriv_logRemFn_eq_zero`.

## Source correspondence

- `siegel_arxiv_v3.tex` (`arXiv:2109.10136v3`):
  - Section 3.1 (lines 612–615): rational function $F_n$ and Laurent coefficients $\mathfrak{A}_d$.
  - Section 3.5 (lines 1060–1092): Laurent expansion of $F_n$, explicit formula for
    $\mathfrak{A}_d$, logarithmic remainder $R_n(z)$, and equivalence of vanishing conditions.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2109_10136

open Filter Set
open scoped Asymptotics Topology

/-! ### Part 1: Rational Function `F_n`, Derivatives `F_n^{(p)}`, and Laurent Expansion -/

section RationalFunction

/-- The rational function $F_n(t) = \sum_{i=1}^a \sum_{j=0}^n c_{i,j} / (t + j)^i$. -/
noncomputable def ratFn (a n : ℕ) (c : ℕ → ℕ → ℤ) (t : ℂ) : ℂ :=
  ∑ i ∈ Finset.Icc 1 a, ∑ j ∈ Finset.range (n + 1), (c i j : ℂ) / (t + (j : ℂ)) ^ i

/-- Definitional unfolding of `Papers.arxiv_2109_10136.ratFn`. -/
theorem ratFn_def (a n : ℕ) (c : ℕ → ℕ → ℤ) (t : ℂ) :
    ratFn a n c t =
      ∑ i ∈ Finset.Icc 1 a, ∑ j ∈ Finset.range (n + 1), (c i j : ℂ) / (t + (j : ℂ)) ^ i := by
  rfl

/-- The $p$-th derivative formula
$F_n^{(p)}(t) = \sum_{i=1}^a \sum_{j=0}^n c_{i,j} (-1)^p (i)_p / (t + j)^{i+p}$. -/
noncomputable def ratFnDeriv (a n : ℕ) (c : ℕ → ℕ → ℤ) (p : ℕ) (t : ℂ) : ℂ :=
  ∑ i ∈ Finset.Icc 1 a, ∑ j ∈ Finset.range (n + 1),
    (c i j : ℂ) * (-1 : ℂ) ^ p * (i.ascFactorial p : ℂ) / (t + (j : ℂ)) ^ (i + p)

/-- Definitional unfolding of `Papers.arxiv_2109_10136.ratFnDeriv`. -/
theorem ratFnDeriv_def (a n : ℕ) (c : ℕ → ℕ → ℤ) (p : ℕ) (t : ℂ) :
    ratFnDeriv a n c p t =
      ∑ i ∈ Finset.Icc 1 a, ∑ j ∈ Finset.range (n + 1),
        (c i j : ℂ) * (-1 : ℂ) ^ p * (i.ascFactorial p : ℂ) / (t + (j : ℂ)) ^ (i + p) := by
  rfl

/-- At `p = 0`, `Papers.arxiv_2109_10136.ratFnDeriv` reduces to
`Papers.arxiv_2109_10136.ratFn`. -/
@[simp]
theorem ratFnDeriv_zero (a n : ℕ) (c : ℕ → ℕ → ℤ) (t : ℂ) :
    ratFnDeriv a n c 0 t = ratFn a n c t := by
  simp [ratFnDeriv, ratFn]

/-- Away from the poles `{0, -1, ..., -n}`, the derivative of `ratFnDeriv a n c p` is
`ratFnDeriv a n c (p + 1)`. -/
theorem hasDerivAt_ratFnDeriv (a n : ℕ) (c : ℕ → ℕ → ℤ) (p : ℕ) {t : ℂ}
    (ht : ∀ j ∈ Finset.range (n + 1), t + (j : ℂ) ≠ 0) :
    HasDerivAt (ratFnDeriv a n c p) (ratFnDeriv a n c (p + 1) t) t := by
  rw [funext (ratFnDeriv_def a n c p), ratFnDeriv_def]
  refine HasDerivAt.fun_sum fun i hi ↦ HasDerivAt.fun_sum fun j hj ↦ ?_
  have hne : t + (j : ℂ) ≠ 0 := ht j hj
  have hpow : HasDerivAt (fun w : ℂ ↦ (w + (j : ℂ)) ^ (i + p))
      (((i + p : ℕ) : ℂ) * (t + (j : ℂ)) ^ (i + p - 1)) t :=
    (((hasDerivAt_id t).add_const (j : ℂ)).fun_pow (i + p)).congr_deriv (mul_one _)
  have hinv : HasDerivAt (fun w : ℂ ↦ ((w + (j : ℂ)) ^ (i + p))⁻¹)
      (-((i + p : ℕ) : ℂ) / (t + (j : ℂ)) ^ (i + p + 1)) t := by
    refine (hpow.inv (pow_ne_zero (i + p) hne)).congr_deriv ?_
    have hi_pos : 1 ≤ i + p := by have := (Finset.mem_Icc.mp hi).1; omega
    have hexp : (t + (j : ℂ)) ^ (i + p - 1) * (t + (j : ℂ)) ^ (i + p + 1) =
        ((t + (j : ℂ)) ^ (i + p)) ^ 2 := by
      rw [← pow_add, ← pow_mul]; congr 1; omega
    field_simp [hne]; linear_combination -((i + p : ℕ) : ℂ) * hexp
  refine ((hinv.const_mul
      ((c i j : ℂ) * (-1 : ℂ) ^ p * (i.ascFactorial p : ℂ))).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ by rw [div_eq_mul_inv])).congr_deriv ?_
  rw [Nat.ascFactorial_succ, Nat.cast_mul, Nat.cast_add, pow_succ,
    show i + (p + 1) = i + p + 1 by omega]
  ring

private lemma add_nat_ne_zero_of_norm_gt {n : ℕ} {t : ℂ} (ht : (n : ℝ) < ‖t‖) {j : ℕ}
    (hj : j ∈ Finset.range (n + 1)) : t + (j : ℂ) ≠ 0 := by
  intro h0
  have hjn : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hnorm : ‖t‖ = (j : ℝ) := by
    rw [eq_neg_of_add_eq_zero_left h0, norm_neg, Complex.norm_natCast]
  linarith

/-- For `‖t‖ > n`, the `p`-th iterated derivative of `Papers.arxiv_2109_10136.ratFn` equals
`Papers.arxiv_2109_10136.ratFnDeriv`. -/
theorem iteratedDeriv_ratFn (a n : ℕ) (c : ℕ → ℕ → ℤ) (p : ℕ) {t : ℂ} (ht : (n : ℝ) < ‖t‖) :
    iteratedDeriv p (ratFn a n c) t = ratFnDeriv a n c p t := by
  have hopen : IsOpen {w : ℂ | (n : ℝ) < ‖w‖} := isOpen_lt continuous_const continuous_norm
  suffices hEq : ∀ q : ℕ, Set.EqOn (iteratedDeriv q (ratFn a n c)) (ratFnDeriv a n c q)
      {w : ℂ | (n : ℝ) < ‖w‖} from hEq p ht
  intro q
  induction q with
  | zero => intro w _; simp [iteratedDeriv_zero]
  | succ q ih =>
    intro w hw
    rw [iteratedDeriv_succ, (EventuallyEq.deriv_eq (by
      filter_upwards [hopen.mem_nhds hw] with u hu; exact ih hu))]
    exact (hasDerivAt_ratFnDeriv a n c q (fun j hj ↦ add_nat_ne_zero_of_norm_gt hw hj)).deriv

/-- The $d$-th Laurent coefficient of $F_n(t)$ at infinity:
$\mathfrak{A}_d = (-1)^d \sum_{i=1}^{\min(a, d)} \sum_{j=0}^n (-1)^i \binom{d-1}{i-1} j^{d-i}
c_{i,j}$. -/
def laurentCoeff (a n : ℕ) (c : ℕ → ℕ → ℤ) (d : ℕ) : ℤ :=
  (-1 : ℤ) ^ d * ∑ i ∈ Finset.Icc 1 (min a d), ∑ j ∈ Finset.range (n + 1),
    (-1 : ℤ) ^ i * ((d - 1).choose (i - 1) : ℤ) * (j : ℤ) ^ (d - i) * c i j

/-- Definitional unfolding of `Papers.arxiv_2109_10136.laurentCoeff`. -/
theorem laurentCoeff_def (a n : ℕ) (c : ℕ → ℕ → ℤ) (d : ℕ) :
    laurentCoeff a n c d =
      (-1 : ℤ) ^ d * ∑ i ∈ Finset.Icc 1 (min a d), ∑ j ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ i * ((d - 1).choose (i - 1) : ℤ) * (j : ℤ) ^ (d - i) * c i j := by
  rfl

/-- The `d = 0` Laurent coefficient vanishes. -/
@[simp]
theorem laurentCoeff_zero (a n : ℕ) (c : ℕ → ℕ → ℤ) : laurentCoeff a n c 0 = 0 := by
  simp [laurentCoeff]

private lemma ascFactorial_mul_choose_eq {i k p : ℕ} (hi : 1 ≤ i) :
    i.ascFactorial p * (i + p + k - 1).choose k =
      (i + k - 1).choose (i - 1) * (i + k).ascFactorial p := by
  have h1 := Nat.factorial_mul_ascFactorial' i p (by omega)
  have h2 := Nat.factorial_mul_ascFactorial' (i + k) p (by omega)
  have hch1 := Nat.choose_mul_factorial_mul_factorial (n := i + p + k - 1) (k := k) (by omega)
  rw [show i + p + k - 1 - k = i + p - 1 by omega] at hch1
  have hch2 := Nat.choose_mul_factorial_mul_factorial (n := i + k - 1) (k := i - 1) (by omega)
  rw [show i + k - 1 - (i - 1) = k by omega] at hch2
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.factorial_pos (i - 1)) (Nat.factorial_pos k))
  calc
    (i - 1).factorial * k.factorial * (i.ascFactorial p * (i + p + k - 1).choose k)
        = (i + p + k - 1).choose k * k.factorial *
            ((i - 1).factorial * i.ascFactorial p) := by ring
    _ = (i + p + k - 1).choose k * k.factorial * (i + p - 1).factorial := by rw [h1]
    _ = (i + p + k - 1).factorial := hch1
    _ = (i + k + p - 1).factorial := by congr 1; omega
    _ = (i + k - 1).factorial * (i + k).ascFactorial p := h2.symm
    _ = ((i + k - 1).choose (i - 1) * (i - 1).factorial * k.factorial) *
          (i + k).ascFactorial p := by rw [hch2]
    _ = (i - 1).factorial * k.factorial *
          ((i + k - 1).choose (i - 1) * (i + k).ascFactorial p) := by ring

private lemma mem_eball_zero_one_of_norm_lt_one {x : ℂ} (hx : ‖x‖ < 1) :
    x ∈ Metric.eball (0 : ℂ) 1 := by
  rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
  exact ENNReal.ofReal_lt_one.mpr hx

private lemma hasSum_inv_one_add_pow (m : ℕ) {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ k * ((m + k).choose m : ℂ) * x ^ k)
      (1 / (1 + x) ^ (m + 1)) := by
  have hneg := mem_eball_zero_one_of_norm_lt_one (x := -x) (by simpa only [norm_neg] using hx)
  have hfps := (Complex.one_div_one_sub_pow_hasFPowerSeriesOnBall_zero m).hasSum hneg
  simp only [zero_add, sub_neg_eq_add, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul] at hfps
  refine hfps.congr_fun fun k ↦ ?_
  rw [neg_eq_neg_one_mul, mul_pow]; ring

private lemma summable_norm_inv_one_add_pow (m : ℕ) {x : ℂ} (hx : ‖x‖ < 1) :
    Summable (fun k : ℕ ↦ ‖(-1 : ℂ) ^ k * ((m + k).choose m : ℂ) * x ^ k‖) := by
  have hpos : ((‖x‖ : ℝ) : ℂ) ∈ Metric.eball (0 : ℂ) 1 :=
    mem_eball_zero_one_of_norm_lt_one (by
      rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg x)]; exact hx)
  have hsum := ((Complex.one_div_one_sub_pow_hasFPowerSeriesOnBall_zero m).hasSum hpos).summable
  refine (Complex.reCLM.summable hsum).congr fun k ↦ ?_
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, Complex.reCLM_apply]
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_natCast, norm_pow, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma hasSum_inv_add_pow_shift {m : ℕ} (hm : 1 ≤ m) {j : ℕ} {t : ℂ}
    (ht : (j : ℝ) < ‖t‖) :
    HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ k * ((m + k - 1).choose k : ℂ) * (j : ℂ) ^ k / t ^ (m + k))
      (1 / (t + (j : ℂ)) ^ m) := by
  have ht0 : t ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at ht; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hx : ‖(j : ℂ) / t‖ < 1 := by
    rw [norm_div, Complex.norm_natCast, div_lt_one (norm_pos_iff.mpr ht0)]; exact ht
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hbase := (hasSum_inv_one_add_pow r hx).div_const (t ^ (r + 1))
  rw [show 1 / (1 + (j : ℂ) / t) ^ (r + 1) / t ^ (r + 1) = 1 / (t + (j : ℂ)) ^ (r + 1) by
    rw [div_div, ← mul_pow, add_mul, one_mul, div_mul_cancel₀ _ ht0]] at hbase
  refine hbase.congr_fun fun k ↦ ?_
  rw [add_right_comm r 1 k, Nat.add_sub_cancel, Nat.choose_symm_add (a := r) (b := k),
    div_pow, pow_add]; ring

private lemma summable_norm_inv_add_pow_shift {m : ℕ} (hm : 1 ≤ m) {j : ℕ} {t : ℂ}
    (ht : (j : ℝ) < ‖t‖) :
    Summable (fun k : ℕ ↦
      ‖(-1 : ℂ) ^ k * ((m + k - 1).choose k : ℂ) * (j : ℂ) ^ k / t ^ (m + k)‖) := by
  have ht0 : t ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at ht; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hx : ‖(j : ℂ) / t‖ < 1 := by
    rw [norm_div, Complex.norm_natCast, div_lt_one (norm_pos_iff.mpr ht0)]; exact ht
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  refine ((summable_norm_inv_one_add_pow r hx).div_const ‖t ^ (r + 1)‖).congr fun k ↦ ?_
  rw [← norm_div, add_right_comm r 1 k, Nat.add_sub_cancel,
    Nat.choose_symm_add (a := r) (b := k)]
  congr 1; rw [div_pow, pow_add]; ring

private lemma ratFnDeriv_laurent_piece_eq (a n p : ℕ) (c : ℕ → ℕ → ℤ) (t : ℂ) (d : ℕ) :
    (laurentCoeff a n c (d + 1) : ℂ) * (-1 : ℂ) ^ p * ((d + 1).ascFactorial p : ℂ) /
        t ^ (d + 1 + p) =
      ∑ i ∈ Finset.Icc 1 a, ∑ j ∈ Finset.range (n + 1),
        if i ≤ d + 1 then
          (c i j : ℂ) * (-1 : ℂ) ^ p * (i.ascFactorial p : ℂ) *
            ((-1 : ℂ) ^ (d + 1 - i) * ((i + p + (d + 1 - i) - 1).choose (d + 1 - i) : ℂ) *
              (j : ℂ) ^ (d + 1 - i) / t ^ (i + p + (d + 1 - i)))
        else 0 := by
  rw [laurentCoeff_def]; push_cast
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_div]
  have hfilter :
      Finset.Icc 1 (min a (d + 1)) = (Finset.Icc 1 a).filter (fun i ↦ i ≤ d + 1) := by
    ext i; simp [Finset.mem_Icc, Finset.mem_filter, le_min_iff, and_assoc]
  rw [hfilter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  split_ifs with hid
  · rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp : i + p + (d + 1 - i) = d + 1 + p := by omega
    have hcomb : i.ascFactorial p * (d + 1 + p - 1).choose (d + 1 - i) =
        d.choose (i - 1) * (d + 1).ascFactorial p := by
      have h := ascFactorial_mul_choose_eq (i := i) (k := d + 1 - i) (p := p) hi1
      simpa only [hexp, Nat.add_sub_of_le hid, Nat.add_sub_cancel] using h
    have hsign : (-1 : ℂ) ^ (d + 1) * (-1 : ℂ) ^ i = (-1 : ℂ) ^ (d + 1 - i) := by
      rw [← pow_add, show d + 1 + i = (d + 1 - i) + 2 * i by omega, pow_add, pow_mul]; norm_num
    have hcombC : (i.ascFactorial p : ℂ) * ((d + 1 + p - 1).choose (d + 1 - i) : ℂ) =
        (d.choose (i - 1) : ℂ) * ((d + 1).ascFactorial p : ℂ) := by exact_mod_cast hcomb
    rw [hexp]
    calc
      ((-1 : ℂ) ^ (d + 1) *
          ((-1 : ℂ) ^ i * (d.choose (i - 1) : ℂ) * (j : ℂ) ^ (d + 1 - i) * (c i j : ℂ))) *
          (-1 : ℂ) ^ p * ((d + 1).ascFactorial p : ℂ) / t ^ (d + 1 + p)
          = (c i j : ℂ) * (-1 : ℂ) ^ p * ((-1 : ℂ) ^ (d + 1) * (-1 : ℂ) ^ i) *
              ((d.choose (i - 1) : ℂ) * ((d + 1).ascFactorial p : ℂ)) *
              (j : ℂ) ^ (d + 1 - i) / t ^ (d + 1 + p) := by ring
      _ = (c i j : ℂ) * (-1 : ℂ) ^ p * (-1 : ℂ) ^ (d + 1 - i) *
              ((i.ascFactorial p : ℂ) * ((d + 1 + p - 1).choose (d + 1 - i) : ℂ)) *
              (j : ℂ) ^ (d + 1 - i) / t ^ (d + 1 + p) := by rw [hsign, ← hcombC]
      _ = (c i j : ℂ) * (-1 : ℂ) ^ p * (i.ascFactorial p : ℂ) *
              ((-1 : ℂ) ^ (d + 1 - i) * ((d + 1 + p - 1).choose (d + 1 - i) : ℂ) *
                (j : ℂ) ^ (d + 1 - i) / t ^ (d + 1 + p)) := by ring
  · simp

/-- Laurent expansion of the $p$-th derivative $F_n^{(p)}(t)$ at infinity: for `‖t‖ > n`,
`∑_{d=0}^∞ A_{d+1} (-1)^p (d+1)_p / t^{d+1+p} = F_n^{(p)}(t)`. -/
theorem hasSum_ratFnDeriv_laurent (a n p : ℕ) (c : ℕ → ℕ → ℤ) {t : ℂ} (ht : (n : ℝ) < ‖t‖) :
    HasSum (fun d : ℕ ↦
        (laurentCoeff a n c (d + 1) : ℂ) * (-1 : ℂ) ^ p * ((d + 1).ascFactorial p : ℂ) /
          t ^ (d + 1 + p))
      (ratFnDeriv a n c p t) := by
  rw [funext (ratFnDeriv_laurent_piece_eq a n p c t), ratFnDeriv_def]
  refine hasSum_sum fun i hi ↦ hasSum_sum fun j hj ↦ ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hjt : (j : ℝ) < ‖t‖ :=
    lt_of_le_of_lt (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) ht
  have hpiece := (hasSum_inv_add_pow_shift (m := i + p) (by omega) hjt).mul_left
    ((c i j : ℂ) * (-1 : ℂ) ^ p * (i.ascFactorial p : ℂ))
  rw [mul_one_div] at hpiece
  rw [← hasSum_nat_add_iff' (i - 1),
    Finset.sum_eq_zero fun d hd ↦ ite_eq_right_iff.mpr fun h ↦ by
      have := Finset.mem_range.mp hd; omega,
    sub_zero]
  refine hpiece.congr_fun fun k ↦ ?_
  have hle : i ≤ k + (i - 1) + 1 := by omega
  rw [ite_eq_left_iff.mpr (fun h ↦ (h hle).elim), show k + (i - 1) + 1 - i = k by omega]

/-- Absolute summability of the Laurent expansion of `Papers.arxiv_2109_10136.ratFnDeriv`
for `‖t‖ > n`. -/
theorem summable_norm_ratFnDeriv_laurent (a n p : ℕ) (c : ℕ → ℕ → ℤ) {t : ℂ}
    (ht : (n : ℝ) < ‖t‖) :
    Summable (fun d : ℕ ↦
      ‖(laurentCoeff a n c (d + 1) : ℂ) * (-1 : ℂ) ^ p * ((d + 1).ascFactorial p : ℂ) /
        t ^ (d + 1 + p)‖) := by
  let term : ℕ → ℕ → ℕ → ℝ := fun i j d ↦
    if i ≤ d + 1 then
      ‖(c i j : ℂ) * (-1 : ℂ) ^ p * (i.ascFactorial p : ℂ) *
        ((-1 : ℂ) ^ (d + 1 - i) * ((i + p + (d + 1 - i) - 1).choose (d + 1 - i) : ℂ) *
          (j : ℂ) ^ (d + 1 - i) / t ^ (i + p + (d + 1 - i)))‖
    else 0
  have hsum_all :
      Summable (fun d : ℕ ↦
        ∑ i ∈ Finset.Icc 1 a, ∑ j ∈ Finset.range (n + 1), term i j d) := by
    refine summable_sum fun i hi ↦ summable_sum fun j hj ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hjt : (j : ℝ) < ‖t‖ :=
      lt_of_le_of_lt (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) ht
    rw [← summable_nat_add_iff (i - 1)]
    refine ((summable_norm_inv_add_pow_shift (m := i + p) (by omega) hjt).mul_left
      ‖(c i j : ℂ) * (-1 : ℂ) ^ p * (i.ascFactorial p : ℂ)‖).congr fun k ↦ ?_
    dsimp only [term]
    have hle : i ≤ k + (i - 1) + 1 := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hle).elim), show k + (i - 1) + 1 - i = k by omega,
      ← norm_mul]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun d ↦ ?_) hsum_all
  rw [ratFnDeriv_laurent_piece_eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans ?_)
  refine Finset.sum_le_sum fun j _ ↦ ?_
  dsimp only [term]; split_ifs <;> simp

/-- Laurent expansion of $F_n(t)$ at infinity: for `‖t‖ > n`,
`∑_{d=0}^∞ A_{d+1} / t^{d+1} = F_n(t)`. -/
theorem hasSum_ratFn_laurent (a n : ℕ) (c : ℕ → ℕ → ℤ) {t : ℂ} (ht : (n : ℝ) < ‖t‖) :
    HasSum (fun d : ℕ ↦ (laurentCoeff a n c (d + 1) : ℂ) / t ^ (d + 1)) (ratFn a n c t) := by
  simpa only [ratFnDeriv_zero, pow_zero, mul_one, Nat.ascFactorial_zero, Nat.cast_one, add_zero]
    using hasSum_ratFnDeriv_laurent a n 0 c ht

private lemma laurent_tail_bound (a n p M : ℕ) (c : ℕ → ℕ → ℤ) (hM : 1 ≤ M) {R : ℝ}
    (hR : (n : ℝ) < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℂ, R ≤ ‖t‖ →
      ‖∑' k : ℕ, (laurentCoeff a n c (M + k) : ℂ) * (-1 : ℂ) ^ p *
        ((M + k).ascFactorial p : ℂ) / t ^ (M + k + p)‖ ≤ C / ‖t‖ ^ (M + p) := by
  have hR_pos : 0 < R := lt_of_le_of_lt (Nat.cast_nonneg n) hR
  have hR_norm : (n : ℝ) < ‖(R : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hR_pos.le]; exact hR
  have hnormR_shift : Summable (fun k : ℕ ↦
      ‖(laurentCoeff a n c (M + k) : ℂ) * (-1 : ℂ) ^ p *
        ((M + k).ascFactorial p : ℂ) / (R : ℂ) ^ (M + k + p)‖) :=
    ((summable_nat_add_iff (M - 1)).mpr (summable_norm_ratFnDeriv_laurent a n p c hR_norm)).congr
      fun k ↦ by rw [show k + (M - 1) + 1 = M + k by omega]
  let C : ℝ := R ^ (M + p) *
    ∑' k : ℕ, ‖(laurentCoeff a n c (M + k) : ℂ) * (-1 : ℂ) ^ p *
      ((M + k).ascFactorial p : ℂ) / (R : ℂ) ^ (M + k + p)‖
  refine ⟨C, mul_nonneg (pow_nonneg hR_pos.le _) (tsum_nonneg fun _ ↦ norm_nonneg _),
    fun t ht ↦ ?_⟩
  have ht_pos : 0 < ‖t‖ := hR_pos.trans_le ht
  have hnorm_shift : Summable (fun k : ℕ ↦
      ‖(laurentCoeff a n c (M + k) : ℂ) * (-1 : ℂ) ^ p *
        ((M + k).ascFactorial p : ℂ) / t ^ (M + k + p)‖) :=
    ((summable_nat_add_iff (M - 1)).mpr
      (summable_norm_ratFnDeriv_laurent a n p c (hR.trans_le ht))).congr
      fun k ↦ by rw [show k + (M - 1) + 1 = M + k by omega]
  refine (norm_tsum_le_tsum_norm hnorm_shift).trans ?_
  dsimp only [C]; rw [mul_div_right_comm, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k ↦ ?_) hnorm_shift (hnormR_shift.mul_left _)
  rw [norm_div, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
    show ‖t‖ ^ (M + k + p) = ‖t‖ ^ (M + p) * ‖t‖ ^ k by rw [← pow_add]; congr 1; omega,
    show R ^ (M + k + p) = R ^ (M + p) * R ^ k by rw [← pow_add]; congr 1; omega]
  have hRk : 0 < R ^ k := pow_pos hR_pos k
  have htM : 0 < ‖t‖ ^ (M + p) := pow_pos ht_pos _
  rw [show R ^ (M + p) / ‖t‖ ^ (M + p) *
      (‖(laurentCoeff a n c (M + k) : ℂ) * (-1 : ℂ) ^ p * ((M + k).ascFactorial p : ℂ)‖ /
        (R ^ (M + p) * R ^ k)) =
      ‖(laurentCoeff a n c (M + k) : ℂ) * (-1 : ℂ) ^ p * ((M + k).ascFactorial p : ℂ)‖ /
        (‖t‖ ^ (M + p) * R ^ k) by field_simp [(pow_ne_zero _ hR_pos.ne'), hRk.ne', htM.ne']]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos htM hRk)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR_pos.le ht k) htM.le)

/-- Uniform tail decay bound for `Papers.arxiv_2109_10136.ratFnDeriv`: if
`laurentCoeff a n c d = 0` for all `1 ≤ d < M`, then on `{t : ℂ | R ≤ ‖t‖}` with `n < R`, we have
`‖ratFnDeriv a n c p t‖ ≤ C / ‖t‖ ^ (M + p)` for a constant `C ≥ 0`. -/
theorem exists_bound_ratFnDeriv_of_laurentCoeff_eq_zero (a n p M : ℕ) (c : ℕ → ℕ → ℤ)
    (hM : 1 ≤ M) (h_vanish : ∀ d, 1 ≤ d → d < M → laurentCoeff a n c d = 0)
    {R : ℝ} (hR : (n : ℝ) < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℂ, R ≤ ‖t‖ → ‖ratFnDeriv a n c p t‖ ≤ C / ‖t‖ ^ (M + p) := by
  obtain ⟨C, hC0, hC⟩ := laurent_tail_bound a n p M c hM hR
  refine ⟨C, hC0, fun t ht ↦ ?_⟩
  have hsum_t := hasSum_ratFnDeriv_laurent a n p c (hR.trans_le ht)
  have hshift :
      ratFnDeriv a n c p t =
        ∑' k : ℕ, (laurentCoeff a n c (M + k) : ℂ) * (-1 : ℂ) ^ p *
          ((M + k).ascFactorial p : ℂ) / t ^ (M + k + p) := by
    rw [← hsum_t.tsum_eq, ← hsum_t.summable.sum_add_tsum_nat_add (M - 1),
      Finset.sum_eq_zero fun d hd ↦ by
        rw [h_vanish (d + 1) (Nat.succ_pos d) (by have := Finset.mem_range.mp hd; omega)]; simp,
      zero_add]
    exact tsum_congr fun k ↦ by rw [show k + (M - 1) + 1 = M + k by omega]
  rw [hshift]; exact hC t ht

/-- Equivalence between vanishing of the first `M - 1` Laurent coefficients of `F_n` and the
asymptotic bound `F_n(t) = O(t^{-M})` as `‖t‖ → ∞`. -/
theorem ratFn_isBigO_iff_laurentCoeff_eq_zero (a n M : ℕ) (c : ℕ → ℕ → ℤ) (hM : 1 ≤ M) :
    (∀ d, 1 ≤ d → d < M → laurentCoeff a n c d = 0) ↔
      (fun t : ℂ ↦ ratFn a n c t) =O[Filter.comap norm Filter.atTop]
        (fun t : ℂ ↦ t ^ (-(M : ℤ))) := by
  constructor
  · intro h_vanish
    obtain ⟨C, _, hC⟩ := exists_bound_ratFnDeriv_of_laurentCoeff_eq_zero a n 0 M c hM h_vanish
      (R := (n : ℝ) + 1) (by linarith)
    rw [Asymptotics.isBigO_iff]
    refine ⟨C, ?_⟩
    rw [Filter.eventually_comap]
    filter_upwards [Filter.eventually_ge_atTop ((n : ℝ) + 1)] with r hr t htr
    simpa only [ratFnDeriv_zero, add_zero, norm_zpow, zpow_neg, zpow_natCast, norm_inv, norm_pow,
      div_eq_mul_inv] using hC t (htr.symm ▸ hr)
  · intro hO
    by_contra hnot
    push Not at hnot
    classical
    let d₀ : ℕ := Nat.find hnot
    have hd₀ : 1 ≤ d₀ ∧ d₀ < M ∧ laurentCoeff a n c d₀ ≠ 0 := Nat.find_spec hnot
    have hprev : ∀ d, 1 ≤ d → d < d₀ → laurentCoeff a n c d = 0 := fun d hd1 hlt ↦ by
      by_contra hne; exact Nat.find_min hnot hlt ⟨hd1, hlt.trans hd₀.2.1, hne⟩
    have h_seq : Tendsto (fun m : ℕ ↦ ((m : ℝ) : ℂ)) atTop (Filter.comap norm Filter.atTop) := by
      rw [Filter.tendsto_comap_iff]
      refine Filter.tendsto_atTop.mpr fun B ↦ ?_
      filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (max B 0))] with m hm
      rw [Function.comp_apply, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg m)]
      exact (le_max_left B 0).trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr hm))
    have hO_seq : (fun m : ℕ ↦ ((m : ℝ) : ℂ) ^ d₀ * ratFn a n c ((m : ℝ) : ℂ)) =O[atTop]
        (fun m : ℕ ↦ ((m : ℝ) : ℂ) ^ (-(1 : ℤ))) := by
      obtain ⟨C₂, hC₂⟩ := Asymptotics.isBigO_iff.mp (hO.comp_tendsto h_seq)
      rw [Asymptotics.isBigO_iff]
      refine ⟨C₂, ?_⟩
      filter_upwards [hC₂, Filter.eventually_ge_atTop 1] with m hm hm1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hnorm_m : ‖((m : ℝ) : ℂ)‖ = (m : ℝ) := by
        rw [Complex.norm_real, Real.norm_of_nonneg hm_pos.le]
      rw [norm_mul, norm_pow, hnorm_m, norm_zpow, zpow_neg_one, hnorm_m]
      have hm' : ‖ratFn a n c ((m : ℝ) : ℂ)‖ ≤ C₂ * (m : ℝ) ^ (-(M : ℤ)) := by
        simpa only [Function.comp_apply, norm_zpow, hnorm_m] using hm
      have hC₂_nn : 0 ≤ C₂ :=
        nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hm') (zpow_pos hm_pos _)
      calc
        (m : ℝ) ^ d₀ * ‖ratFn a n c ((m : ℝ) : ℂ)‖
            ≤ (m : ℝ) ^ d₀ * (C₂ * (m : ℝ) ^ (-(M : ℤ))) :=
              mul_le_mul_of_nonneg_left hm' (pow_nonneg hm_pos.le d₀)
        _ = C₂ * ((m : ℝ) ^ ((d₀ : ℤ) - (M : ℤ))) := by
              rw [← zpow_natCast, zpow_sub₀ hm_pos.ne', div_eq_mul_inv, ← zpow_neg]; ring
        _ ≤ C₂ * (m : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_left
                (by rw [← zpow_neg_one]; exact zpow_le_zpow_right₀ hm_ge1 (by omega)) hC₂_nn
    have hlim_zero : Tendsto (fun m : ℕ ↦ ((m : ℝ) : ℂ) ^ d₀ * ratFn a n c ((m : ℝ) : ℂ))
        atTop (𝓝 0) := by
      have hinv0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) : ℂ) ^ (-(1 : ℤ))) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr fun m ↦ ?_
        rw [Function.comp_apply, norm_zpow, zpow_neg_one, Complex.norm_real,
          Real.norm_of_nonneg (Nat.cast_nonneg m)]
      exact hO_seq.trans_tendsto hinv0
    have hlim_val : Tendsto (fun m : ℕ ↦ ((m : ℝ) : ℂ) ^ d₀ * ratFn a n c ((m : ℝ) : ℂ))
        atTop (𝓝 (laurentCoeff a n c d₀ : ℂ)) := by
      let R : ℝ := (n : ℝ) + 1
      have hR_pos : 0 < R := by positivity
      obtain ⟨K, _, hK⟩ := laurent_tail_bound a n 0 (d₀ + 1) c (by omega) (R := R) (by linarith)
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hK0 : Tendsto (fun m : ℕ ↦ K / (m : ℝ)) atTop (𝓝 0) := by
        have hinv : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        exact (by simpa only [mul_zero] using (tendsto_const_nhds (x := K)).mul hinv :
          Tendsto (fun m : ℕ ↦ K * (m : ℝ)⁻¹) atTop (𝓝 0)).congr
          fun m ↦ (div_eq_mul_inv K (m : ℝ)).symm
      refine squeeze_zero_norm' ?_ hK0
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop R] with m hmR
      have hm_pos : (0 : ℝ) < (m : ℝ) := hR_pos.trans_le hmR
      have hm_ne : ((m : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm_pos.ne'
      have hm_norm : ‖((m : ℝ) : ℂ)‖ = (m : ℝ) := by
        rw [Complex.norm_real, Real.norm_of_nonneg hm_pos.le]
      have hhs := hasSum_ratFn_laurent a n c (by rw [hm_norm]; dsimp only [R] at hmR; linarith)
      have hsplit := hhs.summable.sum_add_tsum_nat_add d₀
      rw [hhs.tsum_eq] at hsplit
      have hfin :
          ∑ d ∈ Finset.range d₀,
              (laurentCoeff a n c (d + 1) : ℂ) / ((m : ℝ) : ℂ) ^ (d + 1) =
            (laurentCoeff a n c d₀ : ℂ) / ((m : ℝ) : ℂ) ^ d₀ := by
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hd₀.1
        rw [hr, Finset.sum_range_succ,
          Finset.sum_eq_zero fun d hd ↦ by
            rw [hprev (d + 1) (Nat.succ_pos d) (by have := Finset.mem_range.mp hd; omega)]; simp,
          zero_add]
      rw [hfin] at hsplit
      have hdiff :
          ((m : ℝ) : ℂ) ^ d₀ * ratFn a n c ((m : ℝ) : ℂ) - (laurentCoeff a n c d₀ : ℂ) =
            ((m : ℝ) : ℂ) ^ d₀ *
              ∑' k : ℕ, (laurentCoeff a n c (d₀ + 1 + k) : ℂ) * (-1 : ℂ) ^ 0 *
                ((d₀ + 1 + k).ascFactorial 0 : ℂ) / ((m : ℝ) : ℂ) ^ (d₀ + 1 + k + 0) := by
        rw [← hsplit, mul_add, mul_div_cancel₀ _ (pow_ne_zero d₀ hm_ne), add_sub_cancel_left]
        congr 1; refine tsum_congr fun k ↦ ?_
        simp only [pow_zero, mul_one, Nat.ascFactorial_zero, Nat.cast_one, add_zero]
        rw [show k + d₀ + 1 = d₀ + 1 + k by omega]
      rw [Real.norm_eq_abs, abs_norm, hdiff, norm_mul, norm_pow, hm_norm]
      have htail_le := hK ((m : ℝ) : ℂ) (by rw [hm_norm]; exact hmR)
      rw [hm_norm, add_zero] at htail_le
      calc
        (m : ℝ) ^ d₀ * _ ≤ (m : ℝ) ^ d₀ * (K / (m : ℝ) ^ (d₀ + 1)) :=
          mul_le_mul_of_nonneg_left htail_le (pow_nonneg hm_pos.le d₀)
        _ = K / (m : ℝ) := by rw [pow_succ]; field_simp [hm_pos.ne']
    exact hd₀.2.2 (Int.cast_eq_zero.mp (tendsto_nhds_unique hlim_val hlim_zero))

/-- Equivalent `Bornology.cobounded ℂ` form of
`Papers.arxiv_2109_10136.ratFn_isBigO_iff_laurentCoeff_eq_zero`. -/
theorem ratFn_isBigO_cobounded_iff_laurentCoeff_eq_zero (a n M : ℕ) (c : ℕ → ℕ → ℤ)
    (hM : 1 ≤ M) :
    (∀ d, 1 ≤ d → d < M → laurentCoeff a n c d = 0) ↔
      (fun t : ℂ ↦ ratFn a n c t) =O[Bornology.cobounded ℂ] (fun t : ℂ ↦ t ^ (-(M : ℤ))) := by
  rw [← comap_norm_atTop]
  exact ratFn_isBigO_iff_laurentCoeff_eq_zero a n M c hM

end RationalFunction

/-! ### Part 2: Logarithmic Remainder `R_n(z)` and Vanishing Equivalences -/

section LogarithmicRemainder

/-- The integer polynomial $P_i(z) = \sum_{j=0}^n c_{i,j} z^j$. -/
noncomputable def polyP (n : ℕ) (c : ℕ → ℕ → ℤ) (i : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (c i j)

/-- Definitional unfolding of `Papers.arxiv_2109_10136.polyP`. -/
theorem polyP_def (n : ℕ) (c : ℕ → ℕ → ℤ) (i : ℕ) :
    polyP n c i = ∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (c i j) := by
  rfl

/-- Degree bound for `Papers.arxiv_2109_10136.polyP`: `(polyP n c i).natDegree ≤ n`. -/
theorem natDegree_polyP_le (n : ℕ) (c : ℕ → ℕ → ℤ) (i : ℕ) : (polyP n c i).natDegree ≤ n := by
  rw [polyP_def]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦
    (Polynomial.natDegree_monomial_le (c i j)).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

/-- Complex evaluation formula for `Papers.arxiv_2109_10136.polyP`. -/
theorem eval_map_polyP (n : ℕ) (c : ℕ → ℕ → ℤ) (i : ℕ) (z : ℂ) :
    ((polyP n c i).map (Int.castRingHom ℂ)).eval z =
      ∑ j ∈ Finset.range (n + 1), (c i j : ℂ) * z ^ j := by
  rw [polyP_def, Polynomial.map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.map_monomial, Polynomial.eval_monomial]; simp

/-- The Fischler–Rivoal logarithmic remainder function
$R_n(z) = \sum_{i=1}^a P_i(z) (-1)^{i-1} (\log z)^{i-1} / (i - 1)!$. -/
noncomputable def logRemFn (a n : ℕ) (c : ℕ → ℕ → ℤ) (z : ℂ) : ℂ :=
  ∑ i ∈ Finset.Icc 1 a,
    ((polyP n c i).map (Int.castRingHom ℂ)).eval z *
      (-1 : ℂ) ^ (i - 1) * (Complex.log z) ^ (i - 1) / ((i - 1).factorial : ℂ)

/-- Definitional unfolding of `Papers.arxiv_2109_10136.logRemFn`. -/
theorem logRemFn_def (a n : ℕ) (c : ℕ → ℕ → ℤ) (z : ℂ) :
    logRemFn a n c z =
      ∑ i ∈ Finset.Icc 1 a,
        ((polyP n c i).map (Int.castRingHom ℂ)).eval z *
          (-1 : ℂ) ^ (i - 1) * (Complex.log z) ^ (i - 1) / ((i - 1).factorial : ℂ) := by
  rfl

private noncomputable def logRemExpFn (a n : ℕ) (c : ℕ → ℕ → ℤ) (w : ℂ) : ℂ :=
  ∑ i ∈ Finset.Icc 1 a,
    ((polyP n c i).map (Int.castRingHom ℂ)).eval (Complex.exp w) *
      (-1 : ℂ) ^ (i - 1) * w ^ (i - 1) / ((i - 1).factorial : ℂ)

private lemma logRemFn_eq_logRemExpFn {a n : ℕ} {c : ℕ → ℕ → ℤ} {z : ℂ} (hz : z ≠ 0) :
    logRemFn a n c z = logRemExpFn a n c (Complex.log z) := by
  rw [logRemFn_def, logRemExpFn, Complex.exp_log hz]

private lemma hasSum_complex_exp (w : ℂ) :
    HasSum (fun m : ℕ ↦ w ^ m / (m.factorial : ℂ)) (Complex.exp w) := by
  rw [Complex.exp_eq_exp_ℂ]
  have hmem : w ∈ Metric.eball (0 : ℂ) (NormedSpace.expSeries ℂ ℂ).radius := by
    rw [NormedSpace.expSeries_radius_eq_top ℂ ℂ, Metric.eball_top]; exact Set.mem_univ w
  simpa only [NormedSpace.expSeries_apply_eq_div] using
    NormedSpace.expSeries_hasSum_exp_of_mem_ball (𝕂 := ℂ) w hmem

private lemma hasSum_logRemExpFn (a n : ℕ) (c : ℕ → ℕ → ℤ) (w : ℂ) :
    HasSum (fun d : ℕ ↦
        (laurentCoeff a n c (d + 1) : ℂ) * (-1 : ℂ) ^ d * w ^ d / (d.factorial : ℂ))
      (logRemExpFn a n c w) := by
  have hpiece :
      (fun d : ℕ ↦
        (laurentCoeff a n c (d + 1) : ℂ) * (-1 : ℂ) ^ d * w ^ d / (d.factorial : ℂ)) =
      fun d : ℕ ↦ ∑ i ∈ Finset.Icc 1 a, ∑ j ∈ Finset.range (n + 1),
        if i ≤ d + 1 then
          ((c i j : ℂ) * (-1 : ℂ) ^ (i - 1) * w ^ (i - 1) / ((i - 1).factorial : ℂ)) *
            (((j : ℂ) * w) ^ (d + 1 - i) / ((d + 1 - i).factorial : ℂ))
        else 0 := by
    ext d
    rw [laurentCoeff_def]; push_cast
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_div]
    have hfilter :
        Finset.Icc 1 (min a (d + 1)) = (Finset.Icc 1 a).filter (fun i ↦ i ≤ d + 1) := by
      ext i; simp [Finset.mem_Icc, Finset.mem_filter, le_min_iff, and_assoc]
    rw [hfilter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    split_ifs with hid
    · rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsign : (-1 : ℂ) ^ (d + 1) * (-1 : ℂ) ^ i * (-1 : ℂ) ^ d = (-1 : ℂ) ^ (i - 1) := by
        rw [← pow_add, ← pow_add, show d + 1 + i + d = (i - 1) + 2 * (d + 1) by omega,
          pow_add, pow_mul]; norm_num
      have hw : w ^ (i - 1) * w ^ (d + 1 - i) = w ^ d := by rw [← pow_add]; congr 1; omega
      have hfac :
          (d.choose (i - 1) : ℂ) * ((i - 1).factorial : ℂ) * ((d + 1 - i).factorial : ℂ) =
            (d.factorial : ℂ) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial (n := d) (k := i - 1) (by omega)
        rw [show d - (i - 1) = d + 1 - i by omega] at hnat; exact_mod_cast hnat
      have hfac_d : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
      have hfac_i : ((i - 1).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfac_m : ((d + 1 - i).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [mul_pow]; field_simp [hfac_d, hfac_i, hfac_m]
      calc
        (-1 : ℂ) ^ (d + 1) * (-1 : ℂ) ^ i * (d.choose (i - 1) : ℂ) * (j : ℂ) ^ (d + 1 - i) *
            (c i j : ℂ) * (-1 : ℂ) ^ d * w ^ d * ((i - 1).factorial : ℂ) *
            ((d + 1 - i).factorial : ℂ)
            = (c i j : ℂ) * ((-1 : ℂ) ^ (d + 1) * (-1 : ℂ) ^ i * (-1 : ℂ) ^ d) *
                ((d.choose (i - 1) : ℂ) * ((i - 1).factorial : ℂ) *
                  ((d + 1 - i).factorial : ℂ)) *
                (j : ℂ) ^ (d + 1 - i) * w ^ d := by ring
        _ = (c i j : ℂ) * (-1 : ℂ) ^ (i - 1) * (d.factorial : ℂ) *
                (j : ℂ) ^ (d + 1 - i) * (w ^ (i - 1) * w ^ (d + 1 - i)) := by
              rw [hsign, hfac, ← hw]
        _ = (j : ℂ) ^ (d + 1 - i) * (c i j : ℂ) * (d.factorial : ℂ) * (-1 : ℂ) ^ (i - 1) *
              w ^ (i - 1) * w ^ (d + 1 - i) := by ring
    · simp
  rw [hpiece, logRemExpFn]
  have hrhs :
      (∑ i ∈ Finset.Icc 1 a,
        ((polyP n c i).map (Int.castRingHom ℂ)).eval (Complex.exp w) *
          (-1 : ℂ) ^ (i - 1) * w ^ (i - 1) / ((i - 1).factorial : ℂ)) =
      ∑ i ∈ Finset.Icc 1 a, ∑ j ∈ Finset.range (n + 1),
        ((c i j : ℂ) * (-1 : ℂ) ^ (i - 1) * w ^ (i - 1) / ((i - 1).factorial : ℂ)) *
          Complex.exp ((j : ℂ) * w) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [eval_map_polyP, Finset.sum_mul, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.exp_nat_mul]; ring
  rw [hrhs]
  refine hasSum_sum fun i hi ↦ hasSum_sum fun j _ ↦ ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  rw [← hasSum_nat_add_iff' (i - 1),
    Finset.sum_eq_zero fun d hd ↦ ite_eq_right_iff.mpr fun h ↦ by
      have := Finset.mem_range.mp hd; omega,
    sub_zero]
  refine ((hasSum_complex_exp ((j : ℂ) * w)).mul_left _).congr_fun fun k ↦ ?_
  have hle : i ≤ k + (i - 1) + 1 := by omega
  rw [ite_eq_left_iff.mpr (fun h ↦ (h hle).elim), show k + (i - 1) + 1 - i = k by omega]

/-- Fischler–Rivoal identity: for `‖z - 1‖ < 1`,
`∑_{d=0}^∞ A_{d+1} (-1)^d (log z)^d / d! = R_n(z)`. -/
theorem hasSum_logRemFn (a n : ℕ) (c : ℕ → ℕ → ℤ) {z : ℂ} (hz : ‖z - 1‖ < 1) :
    HasSum (fun d : ℕ ↦
        (laurentCoeff a n c (d + 1) : ℂ) * (-1 : ℂ) ^ d * (Complex.log z) ^ d /
          (d.factorial : ℂ))
      (logRemFn a n c z) := by
  have hz0 : z ≠ 0 := fun h0 ↦ by
    rw [h0, zero_sub, norm_neg, norm_one] at hz; exact lt_irrefl 1 hz
  rw [logRemFn_eq_logRemExpFn hz0]
  exact hasSum_logRemExpFn a n c (Complex.log z)

private lemma analyticAt_polynomial_eval (P : Polynomial ℂ) (z : ℂ) :
    AnalyticAt ℂ (fun w : ℂ ↦ P.eval w) z := by
  have hfun : (fun w : ℂ ↦ P.eval w) = fun w ↦ ∑ k ∈ P.support, P.coeff k * w ^ k :=
    funext fun w ↦ Polynomial.eval_eq_sum
  rw [hfun]
  exact Finset.analyticAt_fun_sum _ fun k _ ↦ analyticAt_const.mul (analyticAt_id.pow k)

/-- `Papers.arxiv_2109_10136.logRemFn` is complex-analytic on `Complex.slitPlane`. -/
theorem analyticAt_logRemFn (a n : ℕ) (c : ℕ → ℕ → ℤ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    AnalyticAt ℂ (logRemFn a n c) z := by
  have hdiff : DifferentiableOn ℂ (logRemFn a n c) Complex.slitPlane := fun w hw ↦ by
    rw [funext (logRemFn_def a n c)]
    exact (DifferentiableAt.fun_sum fun i _ ↦
      (((analyticAt_polynomial_eval _ w).differentiableAt.mul_const _).mul
        ((Complex.differentiableAt_log hw).pow (i - 1))).div_const _).differentiableWithinAt
  exact (hdiff.analyticOnNhd Complex.isOpen_slitPlane) z hz

private lemma powerSeries_coeff_eq_zero_iff_isBigO {f : ℂ → ℂ} {b : ℕ → ℂ} {z₀ : ℂ} {r : ℝ}
    (hr : 0 < r) (hf : ∀ z ∈ Metric.ball z₀ r, HasSum (fun m : ℕ ↦ b m * (z - z₀) ^ m) (f z))
    (N : ℕ) :
    (∀ m < N, b m = 0) ↔ f =O[𝓝 z₀] (fun z : ℂ ↦ (z - z₀) ^ N) := by
  have hhalf : 0 < r / 2 := half_pos hr
  have hsum_r2 : Summable (fun m : ℕ ↦ ‖b m‖ * (r / 2) ^ m) := by
    let r' : ℝ := 3 * r / 4
    have hr'_pos : 0 < r' := by dsimp only [r']; linarith
    have hsum' := (hf (z₀ + (r' : ℂ)) (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg hr'_pos.le]; dsimp only [r']; linarith)).summable
    have htend : Tendsto (fun m : ℕ ↦ ‖b m‖ * r' ^ m) atTop (𝓝 0) :=
      ((tendsto_norm_zero.comp hsum'.tendsto_cofinite_zero).mono_left atTop_le_cofinite).congr
        fun m ↦ by
          rw [Function.comp_apply, add_sub_cancel_left, norm_mul, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg hr'_pos.le]
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_nhds.mp htend 1 zero_lt_one).exists_forall_of_atTop
    let M : ℝ := max 1 (∑ m ∈ Finset.range N₀, ‖b m‖ * r' ^ m)
    have hM : ∀ m : ℕ, ‖b m‖ * r' ^ m ≤ M := fun m ↦ by
      by_cases hm : m < N₀
      · exact (Finset.single_le_sum (f := fun k ↦ ‖b k‖ * r' ^ k)
          (fun k _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr'_pos.le k))
          (Finset.mem_range.mpr hm)).trans (le_max_right _ _)
      · have hlt := hN₀ m (Nat.le_of_not_lt hm)
        rw [dist_zero_right, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr'_pos.le m))] at hlt
        exact hlt.le.trans (le_max_left _ _)
    have hq_pos : 0 ≤ (r / 2) / r' := div_nonneg hhalf.le hr'_pos.le
    have hq_lt : (r / 2) / r' < 1 := by rw [div_lt_one hr'_pos]; dsimp only [r']; linarith
    refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hhalf.le m))
      (fun m ↦ ?_) ((summable_geometric_of_lt_one hq_pos hq_lt).mul_left M)
    rw [show ‖b m‖ * (r / 2) ^ m = (‖b m‖ * r' ^ m) * ((r / 2) / r') ^ m by
      rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hr'_pos.ne']]
    exact mul_le_mul_of_nonneg_right (hM m) (pow_nonneg hq_pos m)
  constructor
  · intro hzero
    rw [Asymptotics.isBigO_iff]
    let C : ℝ := ∑' k : ℕ, ‖b (N + k)‖ * (r / 2) ^ k
    refine ⟨C, ?_⟩
    filter_upwards [Metric.ball_mem_nhds z₀ hhalf] with z hz
    have hz_le : ‖z - z₀‖ ≤ r / 2 :=
      (by rwa [Metric.mem_ball, dist_eq_norm] at hz : ‖z - z₀‖ < r / 2).le
    have hhs := hf z (Metric.ball_subset_ball (by linarith) hz)
    have hsplit := hhs.summable.sum_add_tsum_nat_add N
    rw [hhs.tsum_eq,
      Finset.sum_eq_zero fun m hm ↦ by rw [hzero m (Finset.mem_range.mp hm), zero_mul],
      zero_add] at hsplit
    have htail_norm : Summable (fun k : ℕ ↦ ‖b (k + N) * (z - z₀) ^ (k + N)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hz_le _) (norm_nonneg _))
        ((summable_nat_add_iff N).mpr hsum_r2)
    have htail_C : Summable (fun k : ℕ ↦ ‖b (N + k)‖ * (r / 2) ^ k) :=
      (((summable_nat_add_iff N).mpr hsum_r2).div_const ((r / 2) ^ N)).congr fun k ↦ by
        rw [add_comm k N, pow_add, mul_div_assoc,
          mul_div_cancel_left₀ _ (pow_ne_zero N hhalf.ne')]
    rw [← hsplit]
    refine (norm_tsum_le_tsum_norm htail_norm).trans ?_
    dsimp only [C]; rw [norm_pow, ← tsum_mul_right]
    refine Summable.tsum_le_tsum (fun k ↦ ?_) htail_norm (htail_C.mul_right _)
    rw [norm_mul, norm_pow, add_comm k N, pow_add]
    calc
      ‖b (N + k)‖ * (‖z - z₀‖ ^ N * ‖z - z₀‖ ^ k)
          = (‖b (N + k)‖ * ‖z - z₀‖ ^ k) * ‖z - z₀‖ ^ N := by ring
      _ ≤ (‖b (N + k)‖ * (r / 2) ^ k) * ‖z - z₀‖ ^ N :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz_le k) (norm_nonneg _))
            (pow_nonneg (norm_nonneg _) N)
  · intro hO
    by_contra hnot
    push Not at hnot
    classical
    let m₀ : ℕ := Nat.find hnot
    have hm₀ : m₀ < N ∧ b m₀ ≠ 0 := Nat.find_spec hnot
    have hprev : ∀ m < m₀, b m = 0 := fun m hm ↦ by
      by_contra hne; exact Nat.find_min hnot hm ⟨hm.trans hm₀.1, hne⟩
    have hstep0 : Tendsto (fun k : ℕ ↦ r / (2 * (k + 1 : ℝ))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun k : ℕ ↦ (k + 1 : ℝ)) atTop atTop := by
        simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
          tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      have h1 : Tendsto (fun k : ℕ ↦ (2 * (k + 1 : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Filter.Tendsto.const_mul_atTop zero_lt_two h2)
      exact (by simpa only [mul_zero] using (tendsto_const_nhds (x := r)).mul h1 :
        Tendsto (fun k : ℕ ↦ r * (2 * (k + 1 : ℝ))⁻¹) atTop (𝓝 0)).congr
        fun k ↦ (div_eq_mul_inv _ _).symm
    let w : ℕ → ℂ := fun k ↦ z₀ + ((r / (2 * (k + 1 : ℝ)) : ℝ) : ℂ)
    have hw_tend : Tendsto w atTop (𝓝 z₀) := by
      have h0 : Tendsto (fun k : ℕ ↦ ((r / (2 * (k + 1 : ℝ)) : ℝ) : ℂ)) atTop (𝓝 0) := by
        rw [← Complex.ofReal_zero]
        exact Complex.continuous_ofReal.continuousAt.tendsto.comp hstep0
      simpa only [add_zero] using (tendsto_const_nhds (x := z₀)).add h0
    have hlim_zero : Tendsto (fun k : ℕ ↦ f (w k) / (w k - z₀) ^ m₀) atTop (𝓝 0) := by
      obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (hO.comp_tendsto hw_tend)
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero_norm' (a := fun k : ℕ ↦ C * (r / (2 * (k + 1 : ℝ))) ^ (N - m₀)) ?_ ?_
      · filter_upwards [hC] with k hk
        have hd_pos : 0 < r / (2 * (k + 1 : ℝ)) := by positivity
        have hwk_sub : w k - z₀ = ((r / (2 * (k + 1 : ℝ)) : ℝ) : ℂ) := by dsimp only [w]; ring
        have hnorm_sub : ‖w k - z₀‖ = r / (2 * (k + 1 : ℝ)) := by
          rw [hwk_sub, Complex.norm_real, Real.norm_of_nonneg hd_pos.le]
        rw [Real.norm_eq_abs, abs_norm, norm_div, norm_pow, hnorm_sub]
        have hk' : ‖f (w k)‖ ≤ C * (r / (2 * (k + 1 : ℝ))) ^ N := by
          simpa only [Function.comp_apply, norm_pow, hnorm_sub] using hk
        calc
          ‖f (w k)‖ / (r / (2 * (k + 1 : ℝ))) ^ m₀
              ≤ (C * (r / (2 * (k + 1 : ℝ))) ^ N) / (r / (2 * (k + 1 : ℝ))) ^ m₀ :=
                div_le_div_of_nonneg_right hk' (pow_nonneg hd_pos.le m₀)
          _ = C * (r / (2 * (k + 1 : ℝ))) ^ (N - m₀) := by
                rw [mul_div_assoc, pow_sub₀ _ hd_pos.ne' hm₀.1.le, div_eq_mul_inv]
      · simpa only [zero_pow (by omega : N - m₀ ≠ 0), mul_zero] using
          (tendsto_const_nhds (x := C)).mul (hstep0.pow (N - m₀))
    have hlim_bm : Tendsto (fun k : ℕ ↦ f (w k) / (w k - z₀) ^ m₀) atTop (𝓝 (b m₀)) := by
      let C₁ : ℝ := ∑' j : ℕ, ‖b (m₀ + 1 + j)‖ * (r / 2) ^ j
      have htail_C₁ : Summable (fun j : ℕ ↦ ‖b (m₀ + 1 + j)‖ * (r / 2) ^ j) :=
        (((summable_nat_add_iff (m₀ + 1)).mpr hsum_r2).div_const ((r / 2) ^ (m₀ + 1))).congr
          fun j ↦ by
            rw [add_comm j (m₀ + 1), pow_add, mul_div_assoc,
              mul_div_cancel_left₀ _ (pow_ne_zero _ hhalf.ne')]
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (g := fun k : ℕ ↦ C₁ * (r / (2 * (k + 1 : ℝ))))
        (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (by simpa only [mul_zero] using (tendsto_const_nhds (x := C₁)).mul hstep0)
      have hd_pos : 0 < r / (2 * (k + 1 : ℝ)) := by positivity
      have hd_le : r / (2 * (k + 1 : ℝ)) ≤ r / 2 :=
        div_le_div_of_nonneg_left hr.le zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hwk_sub : w k - z₀ = ((r / (2 * (k + 1 : ℝ)) : ℝ) : ℂ) := by dsimp only [w]; ring
      have hnorm_sub : ‖w k - z₀‖ = r / (2 * (k + 1 : ℝ)) := by
        rw [hwk_sub, Complex.norm_real, Real.norm_of_nonneg hd_pos.le]
      have hhs := hf (w k) (by rw [Metric.mem_ball, dist_eq_norm, hnorm_sub]; linarith)
      have hsplit := hhs.summable.sum_add_tsum_nat_add (m₀ + 1)
      rw [hhs.tsum_eq, Finset.sum_range_succ,
        Finset.sum_eq_zero fun m hm ↦ by rw [hprev m (Finset.mem_range.mp hm), zero_mul],
        zero_add] at hsplit
      have hne : (w k - z₀) ^ m₀ ≠ 0 :=
        pow_ne_zero m₀ (by rw [hwk_sub]; exact Complex.ofReal_ne_zero.mpr hd_pos.ne')
      rw [show f (w k) / (w k - z₀) ^ m₀ - b m₀ =
          (∑' j : ℕ, b (j + (m₀ + 1)) * (w k - z₀) ^ (j + (m₀ + 1))) / (w k - z₀) ^ m₀ by
          rw [← hsplit, add_div, mul_div_cancel_right₀ _ hne, add_sub_cancel_left],
        norm_div, norm_pow, hnorm_sub]
      have hnorm_tail :
          Summable (fun j : ℕ ↦ ‖b (j + (m₀ + 1)) * (w k - z₀) ^ (j + (m₀ + 1))‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ by
          rw [norm_mul, norm_pow, hnorm_sub]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd_pos.le hd_le _) (norm_nonneg _))
          ((summable_nat_add_iff (m₀ + 1)).mpr hsum_r2)
      have hle_tsum :
          ‖∑' j : ℕ, b (j + (m₀ + 1)) * (w k - z₀) ^ (j + (m₀ + 1))‖ ≤
            C₁ * (r / (2 * (k + 1 : ℝ))) ^ (m₀ + 1) := by
        refine (norm_tsum_le_tsum_norm hnorm_tail).trans ?_
        dsimp only [C₁]; rw [← tsum_mul_right]
        refine Summable.tsum_le_tsum (fun j ↦ ?_) hnorm_tail (htail_C₁.mul_right _)
        rw [norm_mul, norm_pow, hnorm_sub, add_comm j (m₀ + 1), pow_add]
        calc
          ‖b (m₀ + 1 + j)‖ * ((r / (2 * (k + 1 : ℝ))) ^ (m₀ + 1) *
              (r / (2 * (k + 1 : ℝ))) ^ j)
              = (‖b (m₀ + 1 + j)‖ * (r / (2 * (k + 1 : ℝ))) ^ j) *
                  (r / (2 * (k + 1 : ℝ))) ^ (m₀ + 1) := by ring
          _ ≤ (‖b (m₀ + 1 + j)‖ * (r / 2) ^ j) * (r / (2 * (k + 1 : ℝ))) ^ (m₀ + 1) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd_pos.le hd_le j) (norm_nonneg _))
                (pow_nonneg hd_pos.le _)
      calc
        ‖∑' j : ℕ, b (j + (m₀ + 1)) * (w k - z₀) ^ (j + (m₀ + 1))‖ /
            (r / (2 * (k + 1 : ℝ))) ^ m₀
            ≤ (C₁ * (r / (2 * (k + 1 : ℝ))) ^ (m₀ + 1)) / (r / (2 * (k + 1 : ℝ))) ^ m₀ :=
              div_le_div_of_nonneg_right hle_tsum (pow_nonneg hd_pos.le m₀)
        _ = C₁ * (r / (2 * (k + 1 : ℝ))) := by rw [pow_succ]; field_simp [hd_pos.ne']
    exact hm₀.2 (tendsto_nhds_unique hlim_bm hlim_zero)

/-- Equivalence between vanishing of the first `M - 1` Laurent coefficients of `F_n` and
`R_n(z) = O((z - 1)^{M - 1})` as `z → 1`. -/
theorem laurentCoeff_eq_zero_iff_logRemFn_isBigO (a n M : ℕ) (c : ℕ → ℕ → ℤ) (hM : 1 ≤ M) :
    (∀ d, 1 ≤ d → d < M → laurentCoeff a n c d = 0) ↔
      (fun z : ℂ ↦ logRemFn a n c z) =O[𝓝 1] (fun z : ℂ ↦ (z - 1) ^ (M - 1)) := by
  let b : ℕ → ℂ := fun d ↦
    (laurentCoeff a n c (d + 1) : ℂ) * (-1 : ℂ) ^ d / (d.factorial : ℂ)
  have hb_iff : (∀ d, 1 ≤ d → d < M → laurentCoeff a n c d = 0) ↔ ∀ m < M - 1, b m = 0 := by
    constructor
    · intro h m hm; dsimp only [b]; rw [h (m + 1) (Nat.succ_pos m) (by omega)]; simp
    · intro h d hd1 hdM
      have hbm := h (d - 1) (by omega); dsimp only [b] at hbm; rw [Nat.sub_add_cancel hd1] at hbm
      have hmul := (div_eq_zero_iff.mp hbm).resolve_right
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      exact Int.cast_eq_zero.mp
        ((mul_eq_zero.mp hmul).resolve_right (pow_ne_zero _ (by norm_num)))
  have hexp_iff :
      (∀ m < M - 1, b m = 0) ↔
        (fun w : ℂ ↦ logRemExpFn a n c w) =O[𝓝 0] (fun w : ℂ ↦ w ^ (M - 1)) := by
    simpa only [sub_zero] using powerSeries_coeff_eq_zero_iff_isBigO (f := logRemExpFn a n c)
      (b := b) (z₀ := 0) (r := 1) zero_lt_one
      (fun w _ ↦ (hasSum_logRemExpFn a n c w).congr_fun fun m ↦ by
        dsimp only [b]; rw [sub_zero]; ring)
      (M - 1)
  rw [hb_iff, hexp_iff]
  constructor
  · intro hO
    have hlog_tend : Tendsto Complex.log (𝓝 (1 : ℂ)) (𝓝 0) := by
      simpa only [Complex.log_one] using
        (Complex.hasDerivAt_log Complex.one_mem_slitPlane).continuousAt.tendsto
    have hlog_O : Complex.log =O[𝓝 (1 : ℂ)] (fun z : ℂ ↦ z - 1) := by
      simpa only [Complex.log_one, sub_zero] using
        (Complex.hasDerivAt_log Complex.one_mem_slitPlane).isBigO_sub
    refine ((hO.comp_tendsto hlog_tend).trans (hlog_O.pow (M - 1))).congr' ?_ EventuallyEq.rfl
    filter_upwards [Metric.ball_mem_nhds (1 : ℂ) zero_lt_one] with z hz
    have hz0 : z ≠ 0 := fun h0 ↦ by
      rw [Metric.mem_ball, dist_eq_norm, h0, zero_sub, norm_neg, norm_one] at hz
      exact lt_irrefl 1 hz
    exact (logRemFn_eq_logRemExpFn hz0).symm
  · intro hO
    have hexp_tend : Tendsto Complex.exp (𝓝 (0 : ℂ)) (𝓝 1) := by
      simpa only [Complex.exp_zero] using (Complex.continuous_exp.continuousAt (x := 0)).tendsto
    have hexp_O : (fun w : ℂ ↦ Complex.exp w - 1) =O[𝓝 (0 : ℂ)] (fun w : ℂ ↦ w) := by
      simpa only [Complex.exp_zero, sub_zero] using (Complex.hasDerivAt_exp 0).isBigO_sub
    refine ((hO.comp_tendsto hexp_tend).trans (hexp_O.pow (M - 1))).congr' ?_ EventuallyEq.rfl
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) Real.pi_pos] with w hw
    have him : |w.im| < Real.pi :=
      (Complex.abs_im_le_norm w).trans_lt
        (by simpa only [Metric.mem_ball, dist_zero_right] using hw)
    have hlogexp : Complex.log (Complex.exp w) = w :=
      Complex.log_exp (neg_lt_of_abs_lt him) (lt_of_abs_lt him).le
    change logRemFn a n c (Complex.exp w) = logRemExpFn a n c w
    rw [logRemFn_eq_logRemExpFn (Complex.exp_ne_zero w), hlogexp]

/-- Equivalence between vanishing of the first `M - 1` Laurent coefficients of `F_n` and
vanishing of the first `M - 1` derivatives of `R_n(z)` at `z = 1`. -/
theorem laurentCoeff_eq_zero_iff_iteratedDeriv_logRemFn_eq_zero (a n M : ℕ) (c : ℕ → ℕ → ℤ)
    (hM : 1 ≤ M) :
    (∀ d, 1 ≤ d → d < M → laurentCoeff a n c d = 0) ↔
      (∀ k, 1 ≤ k → k < M → iteratedDeriv (k - 1) (logRemFn a n c) 1 = 0) := by
  rw [laurentCoeff_eq_zero_iff_logRemFn_isBigO a n M c hM]
  have hdiff : DifferentiableOn ℂ (logRemFn a n c) (Metric.ball 1 1) := fun z hz ↦ by
    have h1 : ‖z - 1‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hz
    have hre : 0 < z.re := by
      have hle : |z.re - 1| ≤ ‖z - 1‖ := by
        simpa only [Complex.sub_re, Complex.one_re] using Complex.abs_re_le_norm (z - 1)
      linarith [(abs_lt.mp (hle.trans_lt h1)).1]
    exact (analyticAt_logRemFn a n c
      (Complex.mem_slitPlane_iff.mpr (Or.inl hre))).differentiableAt.differentiableWithinAt
  have hps := powerSeries_coeff_eq_zero_iff_isBigO (f := logRemFn a n c)
    (b := fun m : ℕ ↦ (m.factorial : ℂ)⁻¹ * iteratedDeriv m (logRemFn a n c) 1)
    (z₀ := 1) (r := 1) zero_lt_one
    (fun z hz ↦ (Complex.hasSum_taylorSeries_on_ball hdiff hz).congr_fun fun m ↦ by
      simp only [smul_eq_mul]; ring) (M - 1)
  rw [← hps]
  constructor
  · intro h k hk1 hkM
    exact (mul_eq_zero.mp (h (k - 1) (by omega))).resolve_left
      (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
  · intro h m hm
    have h1 := h (m + 1) (Nat.succ_pos m) (by omega)
    rw [Nat.add_sub_cancel] at h1; rw [h1, mul_zero]

end LogarithmicRemainder

end Papers.arxiv_2109_10136
