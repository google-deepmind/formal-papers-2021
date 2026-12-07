module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changgui Zhang, "On the positive powers of
   $q$-analogs of Euler series", arXiv:2107.03536 (v1), https://arxiv.org/abs/2107.03536.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QDifference.Multisummability
public import Papers.arxiv_2107_03536.BasicOperator
public import Papers.arxiv_2107_03536.GeneralOperator

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $q$-Analogs of Euler Series, Differential Limits, and Multi-Level $Gq$-Summability

Formalization of Section 1 (Introduction) and Section 5 (*About the summability
of the powers of $q$-Euler series*) of Changgui Zhang, *On the positive powers of $q$-analogs of
Euler series* (`arXiv:2107.03536v1`):

1. **First $q$-Euler series $\hat E_q(x)$ (`firstQEulerSeries`)**:
   - Formal power series $\hat E_q(x) = \sum_{n \ge 0} (-1)^n q^{n(n-1)/2} x^n$, divergence for
     $q > 1$, single-level $[1]$-$Gq$-summability, first
     order $q$-difference equation $(x \sigma_q + 1)\hat E_q(x) = 1$,
     and second-order equation $(x \sigma_q + 1)(x^2 \sigma_q - 1)\hat E_q(x)^2 = x - 1$.
   - Cleared $n$-th order identity (`firstQEulerSeries_pow_eq_Eulern`),
     closed-form polynomial expansion $P_k = \sum_{j=0}^{k-1} q^{j(j-1)/2} (-x)^j$ (`PSeq_one_eq`),
     counterexample + non-vacuity witness for the unhalved inline exponent typo $q^{(k-1)(k-2)}$ at
     `main.tex:414`, and the $q = 1$ rational/Laurent product identity (`main.tex:419-422`).
2. **Classical Euler series $\hat E(x)$ (`classicalEulerSeries`)**:
   - Divergent series $\hat E(x) = \sum_{n \ge 0} (-1)^n n! x^{n+1}$,
     first-order Euler ODE $(x \delta + 1)\hat E(x) = x$, and both
     equivalent second-order ODEs $(x \delta + 1 - x)(x \delta + 2)\hat E(x)^2 = 2 x^2$ and
     $(\delta + x^{-1})(\delta + 2 x^{-1})\hat E(x)^2 = 2$.
3. **Second $q$-analog $\hat E(x; q)$ (`secondQEulerSeries`)**:
   - Basic hypergeometric $q$-Euler series, $(x \delta_q + 1)\hat E(x; q)
     = x$, rational coefficients $\alpha = x/(q - 1 - x)$ and $\beta = (q - 1)\alpha$, $(\alpha
     \sigma_q + 1)\hat E(x; q) = \beta$, and the second-order $\delta_q$-operator equation for
     $\hat E(x; q)^2$.
4. **Multi-level $Gq$-summability of positive powers (`isQGqSummable_qEuler_powers`)**:
   - Exact Newton slope multiset $\{1, 2, \dots, n\}$ and positive integer level list
     $\vec k = (1, 2, \dots, n)$ (`levelsUpTo n`) for $L_n^{\alpha, \beta}$ whenever
     $\alpha, \beta \in \mathbb{C}[x^{-1}]\{x\} \setminus \{0\}$ satisfy $\nu_0(\alpha) = 1$,
     yielding Theorem 5.1 for both $\hat E_q(x)^n$ and
     $\hat E(x; q)^n$ ($n \ge 2$).

## Main declarations

* `Papers.arxiv_2107_03536.firstQEulerSeries`,
  `Papers.arxiv_2107_03536.apply_eulerOp_firstQEulerSeries`,
  `Papers.arxiv_2107_03536.apply_orderTwo_firstQEulerSeries_sq`,
  `Papers.arxiv_2107_03536.firstQEulerSeries_pow_eq_Eulern`: $\hat E_q(x)$ and its $q$-difference
  equations of orders $1$, $2$, and $n$.
* `Papers.arxiv_2107_03536.firstQEulerSeries_cube_ne_unhalved_rhs`,
  `Papers.arxiv_2107_03536.firstQEulerSeries_cube_unhalved_discrepancy_witness`: counterexample
  and real-$q > 1$ non-vacuity witness for the unhalved inline exponent in `main.tex:414`.
* `Papers.arxiv_2107_03536.prod_sub_neg_one_pow_div_geom`: $q = 1$ product identity.
* `Papers.arxiv_2107_03536.classicalEulerSeries`,
  `Papers.arxiv_2107_03536.diffApply_classicalEulerSeries`,
  `Papers.arxiv_2107_03536.diffApply_classicalEulerSeries_sq`,
  `Papers.arxiv_2107_03536.diffApply_classicalEulerSeries_sq_reduced`: classical Euler ODEs.
* `Papers.arxiv_2107_03536.secondQEulerSeries`, `Papers.arxiv_2107_03536.qEulerAlpha`,
  `Papers.arxiv_2107_03536.qEulerBeta`, `Papers.arxiv_2107_03536.apply_secondQEulerSeries`,
  `Papers.arxiv_2107_03536.apply_qEuler2_secondQEulerSeries_sq`: second $q$-analog $\hat E(x;q)$
  and its first- and second-order equations.
* `Papers.arxiv_2107_03536.levelsUpTo`,
  `Papers.arxiv_2107_03536.isQGqSummable_firstQEulerSeries_pow`,
  `Papers.arxiv_2107_03536.isQGqSummable_secondQEulerSeries_pow`,
  `Papers.arxiv_2107_03536.isQGqSummable_qEuler_powers`: multi-level $Gq$-summability of order
  $(1, 2, \dots, n)$ for $\hat E_q(x)^n$ and $\hat E(x; q)^n$.

## Source correspondence

* `main.tex` (`arXiv:2107.03536v1`):
  - Eq. (1.1): `firstQEulerSeries`, `not_isConvergent_firstQEulerSeries`,
    `isQGqSummable_firstQEulerSeries_one`.
  - Eq. (1.2): `X_mul_rescale_add_firstQEulerSeries`,
    `apply_eulerOp_firstQEulerSeries`.
  - Eq. (1.3): `apply_orderTwo_firstQEulerSeries_sq`.
  - Eq. (5.1) (Section 5, Remark 5.1): `PSeq_one_eq`,
    `firstQEulerSeries_pow_eq_Eulern`.
  - Section 5 (`q = 1` specialization, `main.tex:419-422`): `one_add_X_mul_firstQEulerSeries_one`,
    `prod_sub_neg_one_pow_div_geom`.
  - Eq. (5.2), Eq. (5.4):
    `classicalEulerSeries`, `not_isConvergent_classicalEulerSeries`,
    `diffApply_classicalEulerSeries`, `diffApply_classicalEulerSeries_sq`.
  - Eq. (5.5), Eq. (5.7):
    `qFactorialCoeff`, `secondQEulerSeries`, `apply_qEulerOp_secondQEulerSeries`, `qEulerAlpha`,
    `qEulerBeta`, `apply_secondQEulerSeries`.
  - Remark 5.2, Eq. (5.11):
    `betaSeq_qEuler_two`, `apply_euler2L_secondQEulerSeries_sq`,
    `apply_qEuler2_secondQEulerSeries_sq`, `diffApply_classicalEulerSeries_sq_reduced`.
  - Theorem 5.1: `levelsUpTo`, `isQGqSummable_firstQEulerSeries_pow`,
    `isQGqSummable_secondQEulerSeries_pow`, `isQGqSummable_qEuler_powers`.

## Formalization Notes

In Section 5, Remark 5.1 (`main.tex:414`), the inline expansion of $P_k$ writes
$P_k = 1 - x + \dots + q^{(k-1)(k-2)}(-x)^{k-1}$, omitting the factor $1/2$ in the triangular
exponent $(k - 1)(k - 2)/2$ coming from `(-x \sigma_q)^j(1) = q^{j(j-1)/2}(-x)^j` in Section 2
(`main.tex:121-123`). For $n = 3$ and any $q \in K^\times$ with $q \ne 1$, the left-hand side of
Eq. (5.1) (which involves only $P_2 = 1 - x$) equals $-(1 - x + q x^2)$ rather than
$-(1 - x + q^2 x^2)$; see `firstQEulerSeries_cube_ne_unhalved_rhs`,
`firstQEulerSeries_cube_unhalved_discrepancy_witness`, and the sharp identity
`firstQEulerSeries_pow_eq_Eulern` using `PSeq q 1 k`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2107_03536

open Finset HahnSeries LaurentSeries PowerSeries QDifference TauCeti
open scoped LaurentSeries PowerSeries

/-! ### Part 1: First $q$-Euler series $\hat E_q(x)$ and its $q$-difference equations -/

section FirstQEuler

/-- The first formal $q$-Euler power series
$\hat E_q(x) = \sum_{n \ge 0} (-1)^n q^{n(n-1)/2} x^n \in R\llbracket X\rrbracket$. -/
noncomputable def firstQEulerSeries {R : Type*} [CommRing R] (q : R) : R⟦X⟧ :=
  PowerSeries.mk fun n : ℕ ↦ (-1 : R) ^ n * q ^ (n * (n - 1) / 2)

/-- Definitional unfolding of `firstQEulerSeries`. -/
theorem firstQEulerSeries_def {R : Type*} [CommRing R] (q : R) :
    firstQEulerSeries q = PowerSeries.mk fun n : ℕ ↦ (-1 : R) ^ n * q ^ (n * (n - 1) / 2) := by
  rfl

@[simp]
theorem coeff_firstQEulerSeries {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    PowerSeries.coeff n (firstQEulerSeries q) = (-1 : R) ^ n * q ^ (n * (n - 1) / 2) := by
  simp [firstQEulerSeries_def]

/-- Over $\mathbb{C}$, `firstQEulerSeries` coincides with `QDifference.qEulerSeries`. -/
theorem firstQEulerSeries_eq_qEulerSeries (q : ℂ) :
    firstQEulerSeries q = QDifference.qEulerSeries q := by
  ext n
  simp

private lemma tri_add_self (m : ℕ) : m + m * (m - 1) / 2 = (m + 1) * m / 2 := by
  have h : (m + 1) * m = 2 * m + m * (m - 1) := by
    cases m with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel]; ring
  omega

/-- For $q > 1$, the formal $q$-Euler series $\hat E_q(x) \in \mathbb{C}\llbracket X\rrbracket$ has
radius of convergence zero (divergent). -/
theorem not_isConvergent_firstQEulerSeries {q : ℝ} (hq : 1 < q) :
    ¬ (firstQEulerSeries (q : ℂ)).IsConvergent := by
  intro hconv
  obtain ⟨C, A, _, hA, hbd⟩ := hconv.exists_bound
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hq_tend : Filter.Tendsto (fun m : ℕ ↦ q ^ m) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hq
  have h2_tend : Filter.Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (2 * m + 1)) Filter.atTop Filter.atTop := by
    have hlin : Filter.Tendsto (fun m : ℕ ↦ 2 * m + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop.mpr fun b ↦ by
        filter_upwards [Filter.eventually_ge_atTop b] with m hm; omega
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp hlin
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    ((hq_tend.eventually_ge_atTop (2 * A)).and (h2_tend.eventually_gt_atTop C))
  obtain ⟨hMq, hM2⟩ := hM M le_rfl
  let N : ℕ := 2 * M + 1
  have htri : (2 * M + 1) * M = N * (N - 1) / 2 := by
    dsimp only [N]
    rw [Nat.add_sub_cancel, show (2 * M + 1) * (2 * M) = 2 * ((2 * M + 1) * M) by ring,
      Nat.mul_div_right _ (by norm_num)]
  have hcoeff : ‖PowerSeries.coeff N (firstQEulerSeries (q : ℂ))‖ = q ^ ((2 * M + 1) * M) := by
    rw [coeff_firstQEulerSeries, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg hq_pos.le, htri]
  have hle_C : q ^ ((2 * M + 1) * M) ≤ C * A ^ N := hcoeff ▸ hbd N
  have hge : (2 * A) ^ N ≤ q ^ ((2 * M + 1) * M) := by
    calc (2 * A) ^ N ≤ (q ^ M) ^ N := pow_le_pow_left₀ (by positivity) hMq N
      _ = q ^ (M * (2 * M + 1)) := (pow_mul q M N).symm
      _ = q ^ ((2 * M + 1) * M) := by rw [mul_comm]
  have hlt : C * A ^ N < (2 * A) ^ N := by
    rw [mul_pow]
    exact mul_lt_mul_of_pos_right hM2 (pow_pos hA N)
  linarith

/-- Single-level $Gq$-summability of $\hat E_q(x)$ of order `[1]` for $q > 1$. -/
theorem isQGqSummable_firstQEulerSeries_one {q : ℝ} (hq : 1 < q) :
    IsQGqSummable q [1] (firstQEulerSeries (q : ℂ)) :=
  isQGqSummable_qEulerSeries_one hq

/-- Term-by-term first-order $q$-difference identity
$X \, \hat E_q(q X) + \hat E_q(X) = 1$ in $R\llbracket X\rrbracket$. -/
theorem X_mul_rescale_add_firstQEulerSeries {R : Type*} [CommRing R] (q : R) :
    PowerSeries.X * PowerSeries.rescale q (firstQEulerSeries q) + firstQEulerSeries q = 1 := by
  ext n
  rcases n with _ | m
  · simp [firstQEulerSeries_def]
  · rw [map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale,
      coeff_firstQEulerSeries, coeff_firstQEulerSeries, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel]
    calc q ^ m * ((-1 : R) ^ m * q ^ (m * (m - 1) / 2)) + (-1 : R) ^ (m + 1) * q ^ ((m + 1) * m / 2)
        = (-1 : R) ^ m * (q ^ m * q ^ (m * (m - 1) / 2)) +
            (-1 : R) ^ m * (-1 : R) * q ^ ((m + 1) * m / 2) := by rw [pow_succ]; ring
      _ = (-1 : R) ^ m * q ^ ((m + 1) * m / 2) - (-1 : R) ^ m * q ^ ((m + 1) * m / 2) := by
          rw [← pow_add, tri_add_self m]; ring
      _ = 0 := sub_self _

/-- Laurent-series form of $x \sigma_q \hat E_q(x) + \hat E_q(x) = 1$. -/
theorem single_one_mul_rescale_firstQEulerSeries {R : Type*} [CommRing R] (q : Rˣ) :
    single (1 : ℤ) (1 : R) * TauCeti.LaurentSeries.rescale q (firstQEulerSeries (q : R) : R⸨X⸩) +
      (firstQEulerSeries (q : R) : R⸨X⸩) = 1 := by
  rw [TauCeti.LaurentSeries.rescale_coe, ← PowerSeries.coe_X, ← PowerSeries.coe_mul,
    ← PowerSeries.coe_add, X_mul_rescale_add_firstQEulerSeries (q : R), PowerSeries.coe_one]

/-- Operator form $(x \sigma_q + 1)\hat E_q(x) = 1$ in
$(R\llparenthesis X\rrparenthesis)[\sigma_q]$. -/
theorem apply_eulerOp_firstQEulerSeries {R : Type*} [CommRing R] (q : Rˣ) :
    apply q (OreExtension.C (single (1 : ℤ) (1 : R)) * OreExtension.X + 1)
      (firstQEulerSeries (q : R) : R⸨X⸩) = 1 := by
  rw [apply_add, apply_mul, apply_C, apply_X, apply_one]
  exact single_one_mul_rescale_firstQEulerSeries q

/-- Squaring $x \sigma_q y = 1 - y$ gives $(x^2 \sigma_q - 1)(y^2) = 1 - 2 y$. -/
theorem apply_orderOne_sq_of_euler_eq {R : Type*} [CommRing R] (q : Rˣ) {y : R⸨X⸩}
    (hy : single (1 : ℤ) (1 : R) * TauCeti.LaurentSeries.rescale q y + y = 1) :
    apply q (OreExtension.C (single (2 : ℤ) (1 : R)) * OreExtension.X - 1) (y ^ 2) =
      1 - 2 * y := by
  have hxy : single (1 : ℤ) (1 : R) * TauCeti.LaurentSeries.rescale q y = 1 - y :=
    eq_sub_of_add_eq hy
  have hs2 : single (2 : ℤ) (1 : R) = single (1 : ℤ) (1 : R) ^ 2 := by
    rw [sq, HahnSeries.single_mul_single, one_mul]; rfl
  rw [apply_sub, apply_mul, apply_C, apply_X, apply_one, map_pow, hs2, ← mul_pow, hxy]
  ring

/-- Second-order linear $q$-difference equation
$(x \sigma_q + 1)(x^2 \sigma_q - 1)\hat E_q(x)^2 = x - 1$. -/
theorem apply_orderTwo_firstQEulerSeries_sq {R : Type*} [CommRing R] (q : Rˣ) :
    apply q
      ((OreExtension.C (single (1 : ℤ) (1 : R)) * OreExtension.X + 1) *
        (OreExtension.C (single (2 : ℤ) (1 : R)) * OreExtension.X - 1))
      ((firstQEulerSeries (q : R) : R⸨X⸩) ^ 2) =
      single (1 : ℤ) (1 : R) - 1 := by
  let y : R⸨X⸩ := (firstQEulerSeries (q : R) : R⸨X⸩)
  have hy : single (1 : ℤ) (1 : R) * TauCeti.LaurentSeries.rescale q y + y = 1 :=
    single_one_mul_rescale_firstQEulerSeries q
  have hr2 : TauCeti.LaurentSeries.rescale q (1 - 2 * y) =
      1 - 2 * TauCeti.LaurentSeries.rescale q y := by
    rw [two_mul, two_mul, map_sub, map_add, map_one (TauCeti.LaurentSeries.rescale q)]
  rw [apply_mul, apply_orderOne_sq_of_euler_eq q hy, apply_add, apply_mul, apply_C, apply_X,
    apply_one, hr2]
  linear_combination -(2 : R⸨X⸩) * hy

/-- Closed-form polynomial expansion of $P_k = \sum_{j=0}^{k-1} (-x \sigma_q)^j(1)$ at $P = 1$:
$P_k = \sum_{j=0}^{k-1} (-1)^j q^{j(j-1)/2} x^j$. -/
theorem PSeq_one_eq {R : Type*} [CommRing R] (q : Rˣ) (k : ℕ) :
    PSeq q (1 : R⸨X⸩) k =
      ∑ j ∈ range k,
        single (j : ℤ) ((-1 : R) ^ j * ((q ^ (j * (j - 1) / 2) : Rˣ) : R)) := by
  rw [PSeq_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [negXRescale_iterate, map_one, mul_one]

/-- Cleared-denominator $n$-th order $q$-difference equation for $\hat E_q(x)^n$ ($n \ge 2$):
$(x \sigma_q + 1) \frac{1}{P_{n-1}} (x^2 \sigma_q - 1) \cdots (x^n \sigma_q - (-1)^n)
\hat E_q(x)^n = (-1)^{n(n-1)/2} P_n$. -/
theorem firstQEulerSeries_pow_eq_Eulern {K : Type*} [Field K] (q : Kˣ) {n : ℕ} (hn : 2 ≤ n) :
    apply q
      ((OreExtension.C (single (1 : ℤ) (1 : K)) * OreExtension.X + 1) *
        iteratedQDiffOp q 1 n (n - 1))
      ((firstQEulerSeries (q : K) : K⸨X⸩) ^ n) =
      ((-1 : K) ^ (n * (n - 1) / 2)) • PSeq q (1 : K⸨X⸩) n := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  have hn1 : 1 ≤ m + 2 := by omega
  have hP1 : (1 : K⸨X⸩) ≠ 0 := one_ne_zero
  have hPn_ne : PSeq q (1 : K⸨X⸩) (m + 2) ≠ 0 := PSeq_ne_zero q hP1 hn1
  have htop := iteratedQDiffOp_apply_pow_top q hP1
    (single_one_mul_rescale_firstQEulerSeries q) hn1
  have hsucc : iteratedQDiffOp q (1 : K⸨X⸩) (m + 2) (m + 2) =
      OreExtension.C (PSeq q 1 (m + 2))⁻¹ *
        ((OreExtension.C (single (1 : ℤ) (1 : K)) * OreExtension.X + 1) *
          iteratedQDiffOp q 1 (m + 2) (m + 1)) := by
    change iteratedQDiffOp q (1 : K⸨X⸩) (m + 2) ((m + 1) + 1) = _
    rw [iteratedQDiffOp_succ]
    have hsubZ : ((m + 2 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) = 1 := by omega
    have hsubN : (m + 2) - (m + 1) = 1 := by omega
    have hm2 : (m + 1) + 1 = m + 2 := rfl
    have hc1 : (OreExtension.C (algebraMap K K⸨X⸩ (-1 : K)) : LaurentOp K q) = -1 := by
      rw [(algebraMap K K⸨X⸩).map_neg, (algebraMap K K⸨X⸩).map_one, map_neg, OreExtension.C_one]
    rw [hsubZ, hsubN, hm2, pow_one, hc1, sub_neg_eq_add, mul_assoc]
  have hm2_sub : m + 2 - 1 = m + 1 := rfl
  rw [hm2_sub]
  rw [hsucc, apply_mul, apply_C] at htop
  calc apply q
        ((OreExtension.C (single (1 : ℤ) (1 : K)) * OreExtension.X + 1) *
          iteratedQDiffOp q 1 (m + 2) (m + 1))
        ((firstQEulerSeries (q : K) : K⸨X⸩) ^ (m + 2))
      = PSeq q (1 : K⸨X⸩) (m + 2) *
          ((PSeq q (1 : K⸨X⸩) (m + 2))⁻¹ *
            apply q
              ((OreExtension.C (single (1 : ℤ) (1 : K)) * OreExtension.X + 1) *
                iteratedQDiffOp q 1 (m + 2) (m + 1))
              ((firstQEulerSeries (q : K) : K⸨X⸩) ^ (m + 2))) := by
          rw [← mul_assoc, mul_inv_cancel₀ hPn_ne, one_mul]
    _ = PSeq q (1 : K⸨X⸩) (m + 2) *
          algebraMap K K⸨X⸩ ((-1 : K) ^ ((m + 2) * (m + 2 - 1) / 2)) := by
          rw [htop]
    _ = ((-1 : K) ^ ((m + 2) * (m + 2 - 1) / 2)) • PSeq q (1 : K⸨X⸩) (m + 2) := by
          rw [mul_comm, TauCeti.laurentSeries_algebraMap_mul_eq_smul]

/-- Unhalved-exponent polynomial $\sum_{j=0}^{k-1} q^{j(j-1)} (-x)^j$ omitting the factor $1/2$
in the triangular exponent of $q$. -/
noncomputable def unhalvedPSeqPoly {R : Type*} [CommRing R] (q : R) (k : ℕ) : R⸨X⸩ :=
  ∑ j ∈ range k, single (j : ℤ) ((-1 : R) ^ j * q ^ (j * (j - 1)))

/-- Definitional unfolding of `unhalvedPSeqPoly`. -/
theorem unhalvedPSeqPoly_def {R : Type*} [CommRing R] (q : R) (k : ℕ) :
    unhalvedPSeqPoly q k =
      ∑ j ∈ range k, single (j : ℤ) ((-1 : R) ^ j * q ^ (j * (j - 1))) := by
  rfl

/-- Counterexample to the unhalved inline exponent $q^{(k-1)(k-2)}$ at $n = 3$: for any field $K$
and any unit $q \in K^\times$ with $q \ne 1$, the left-hand side of the $n = 3$ operator equation
(whose sole denominator factor $P_2 = 1 - x$ is unaffected) evaluates to $-(1 - x + q x^2)$ and is
not equal to $-(1 - x + q^2 x^2) = (-1)^{3 \cdot 2 / 2} \, \mathrm{unhalvedPSeqPoly}(q, 3)$. -/
theorem firstQEulerSeries_cube_ne_unhalved_rhs {K : Type*} [Field K] (q : Kˣ)
    (hq1 : (q : K) ≠ 1) :
    apply q
      ((OreExtension.C (single (1 : ℤ) (1 : K)) * OreExtension.X + 1) *
        iteratedQDiffOp q 1 3 2)
      ((firstQEulerSeries (q : K) : K⸨X⸩) ^ 3) ≠
      ((-1 : K) ^ (3 * (3 - 1) / 2)) • unhalvedPSeqPoly (q : K) 3 := by
  rw [firstQEulerSeries_pow_eq_Eulern q (by decide : 2 ≤ 3)]
  intro heq
  have hsign : (-1 : K) ^ (3 * (3 - 1) / 2) = -1 := by norm_num
  rw [hsign, neg_one_smul, neg_one_smul, neg_inj] at heq
  have hc2 := congrArg (fun s : K⸨X⸩ ↦ s.coeff 2) heq
  rw [PSeq_one_eq, unhalvedPSeqPoly, HahnSeries.coeff_sum, HahnSeries.coeff_sum,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hc2
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, HahnSeries.coeff_single,
    Units.val_pow_eq_pow_val] at hc2
  norm_num at hc2
  have hsub : (q : K) * (1 - (q : K)) = 0 := by linear_combination hc2
  rcases mul_eq_zero.mp hsub with hq0 | h1q
  · exact q.ne_zero hq0
  · exact hq1 (sub_eq_zero.mp h1q).symm

/-- Non-vacuity witness on $\mathbb{C}\llparenthesis X\rrparenthesis$ under the Section 5 standing
hypothesis $q > 1$: for every real $q > 1$, `realUnit hq` satisfies all hypotheses of
`firstQEulerSeries_cube_ne_unhalved_rhs`, refuting the unhalved $n = 3$ right-hand side while
satisfying the sharp identity with $P_3 = 1 - x + q x^2$. -/
theorem firstQEulerSeries_cube_unhalved_discrepancy_witness {q : ℝ} (hq : 1 < q) :
    let qu : ℂˣ := realUnit hq
    (qu : ℂ) ≠ 1 ∧
      apply qu
        ((OreExtension.C (single (1 : ℤ) (1 : ℂ)) * OreExtension.X + 1) *
          iteratedQDiffOp qu 1 3 2)
        ((firstQEulerSeries (q : ℂ) : ℂ⸨X⸩) ^ 3) =
        -(1 - single (1 : ℤ) (1 : ℂ) + single (2 : ℤ) (q : ℂ)) ∧
      apply qu
        ((OreExtension.C (single (1 : ℤ) (1 : ℂ)) * OreExtension.X + 1) *
          iteratedQDiffOp qu 1 3 2)
        ((firstQEulerSeries (q : ℂ) : ℂ⸨X⸩) ^ 3) ≠
        -(unhalvedPSeqPoly (q : ℂ) 3) := by
  dsimp only
  have hq1 : ((realUnit hq : ℂˣ) : ℂ) ≠ 1 := by
    rw [coe_realUnit]
    exact_mod_cast hq.ne'
  refine ⟨hq1, ?_, ?_⟩
  · rw [← coe_realUnit hq, firstQEulerSeries_pow_eq_Eulern (realUnit hq) (by decide : 2 ≤ 3),
      PSeq_one_eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hsign : (-1 : ℂ) ^ (3 * (3 - 1) / 2) = -1 := by norm_num
    rw [hsign, neg_one_smul]
    congr 1
    ext m
    simp only [HahnSeries.coeff_add, HahnSeries.coeff_sub, HahnSeries.coeff_one,
      HahnSeries.coeff_single, coe_realUnit]
    norm_num
    split_ifs <;> ring
  · have hne := firstQEulerSeries_cube_ne_unhalved_rhs (realUnit hq) hq1
    have hsign : (-1 : ℂ) ^ (3 * (3 - 1) / 2) = -1 := by norm_num
    rw [hsign, neg_one_smul] at hne
    simpa [coe_realUnit] using hne

/-- At $q = 1$, $\hat E_1(X) = \sum_{n \ge 0} (-X)^n$ satisfies $(1 + X) \hat E_1(X) = 1$. -/
theorem one_add_X_mul_firstQEulerSeries_one {R : Type*} [CommRing R] :
    (1 + PowerSeries.X) * firstQEulerSeries (1 : R) = 1 := by
  have h := X_mul_rescale_add_firstQEulerSeries (1 : R)
  rw [PowerSeries.rescale_one, RingHom.id_apply] at h
  calc (1 + PowerSeries.X) * firstQEulerSeries (1 : R)
      = PowerSeries.X * firstQEulerSeries (1 : R) + firstQEulerSeries (1 : R) := by ring
    _ = 1 := h

private lemma add_one_mul_geom_neg {R : Type*} [CommRing R] (u : R) (m : ℕ) :
    (u + 1) * (∑ j ∈ range m, (-u) ^ j) = 1 - (-u) ^ m := by
  have htel : (∑ j ∈ range m, (-u) ^ j) * ((-u) - 1) = (-u) ^ m - 1 := geom_sum_mul (-u) m
  linear_combination -htel

private lemma neg_pow_sub_eq_smul {K : Type*} [Field K] (u : K⸨X⸩) (n : ℕ) :
    1 - algebraMap K K⸨X⸩ ((-1 : K) ^ (n + 1)) * u =
      (-1 : K) ^ n • (u - algebraMap K K⸨X⸩ ((-1 : K) ^ (n + 1))) := by
  rw [← TauCeti.laurentSeries_algebraMap_mul_eq_smul, mul_sub, ← (algebraMap K K⸨X⸩).map_mul]
  have hsign : (-1 : K) ^ n * (-1 : K) ^ (n + 1) = -1 := by
    rw [← pow_add, show n + (n + 1) = 2 * n + 1 by ring, pow_succ,
      Even.neg_one_pow (even_two_mul n), one_mul]
  have hinv : (-1 : K) ^ (n + 1) = -((-1 : K) ^ n) := by rw [pow_succ]; ring
  rw [hsign, (algebraMap K K⸨X⸩).map_neg, (algebraMap K K⸨X⸩).map_one, hinv,
    (algebraMap K K⸨X⸩).map_neg]
  ring

/-- Elementary $q = 1$ Laurent product relation:
$\prod_{k=1}^n \frac{x^k - (-1)^k}{\sum_{j=0}^{k-1} (-x)^j} = (-1)^{n(n-1)/2} (x + 1)^n$. -/
theorem prod_sub_neg_one_pow_div_geom {K : Type*} [Field K] (n : ℕ) :
    ∏ k ∈ Finset.Icc 1 n,
      ((single (k : ℤ) (1 : K) - algebraMap K K⸨X⸩ ((-1 : K) ^ k)) /
        (∑ j ∈ range k, (-single (1 : ℤ) (1 : K)) ^ j)) =
      ((-1 : K) ^ (n * (n - 1) / 2)) • (single (1 : ℤ) (1 : K) + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hIcc, Finset.prod_insert hnotmem, ih]
    set x : K⸨X⸩ := single (1 : ℤ) (1 : K)
    set S : K⸨X⸩ := ∑ j ∈ range (n + 1), (-x) ^ j
    have hS_ne : S ≠ 0 := by
      intro h0
      have hc0 := congrArg (fun s : K⸨X⸩ ↦ s.coeff 0) h0
      rw [HahnSeries.coeff_zero] at hc0
      dsimp only [S] at hc0
      rw [HahnSeries.coeff_sum, Finset.sum_range_succ'] at hc0
      have htail : ∑ i ∈ range n, ((-x) ^ (i + 1)).coeff 0 = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hpow : (-x) ^ (i + 1) = single ((i + 1 : ℕ) : ℤ) ((-1 : K) ^ (i + 1)) := by
          dsimp only [x]
          rw [← single_neg, HahnSeries.single_pow, nsmul_eq_mul, mul_one]
        rw [hpow, HahnSeries.coeff_single_of_ne (by omega)]
      rw [htail, zero_add, pow_zero, HahnSeries.coeff_one, ite_eq_left rfl] at hc0
      exact one_ne_zero hc0
    have hgeom : (x + 1) * S = (-1 : K) ^ n •
        (single ((n + 1 : ℕ) : ℤ) (1 : K) - algebraMap K K⸨X⸩ ((-1 : K) ^ (n + 1))) := by
      have htel : (x + 1) * S = 1 - (-x) ^ (n + 1) := add_one_mul_geom_neg x (n + 1)
      have hxpow : (-x) ^ (n + 1) =
          algebraMap K K⸨X⸩ ((-1 : K) ^ (n + 1)) * single ((n + 1 : ℕ) : ℤ) (1 : K) := by
        have h1 : -x = (-1 : K) • x := by rw [neg_one_smul]
        rw [h1, smul_pow, ← TauCeti.laurentSeries_algebraMap_mul_eq_smul]
        congr 1
        dsimp only [x]
        rw [HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow]
      rw [htel, hxpow, neg_pow_sub_eq_smul]
    have hdiv :
        (single ((n + 1 : ℕ) : ℤ) (1 : K) - algebraMap K K⸨X⸩ ((-1 : K) ^ (n + 1))) / S =
          ((-1 : K) ^ n) • (x + 1) := by
      rw [div_eq_iff hS_ne]
      calc single ((n + 1 : ℕ) : ℤ) (1 : K) - algebraMap K K⸨X⸩ ((-1 : K) ^ (n + 1))
          = ((-1 : K) ^ n * (-1 : K) ^ n) •
              (single ((n + 1 : ℕ) : ℤ) (1 : K) -
                algebraMap K K⸨X⸩ ((-1 : K) ^ (n + 1))) := by
              rw [← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul n), one_smul]
        _ = ((-1 : K) ^ n) • ((x + 1) * S) := by rw [mul_smul, ← hgeom]
        _ = (((-1 : K) ^ n) • (x + 1)) * S := (smul_mul_assoc _ _ _).symm
    change ((single ((n + 1 : ℕ) : ℤ) (1 : K) - algebraMap K K⸨X⸩ ((-1 : K) ^ (n + 1))) / S) *
        (((-1 : K) ^ (n * (n - 1) / 2)) • (x + 1) ^ n) =
      ((-1 : K) ^ ((n + 1) * n / 2)) • (x + 1) ^ (n + 1)
    rw [hdiv, smul_mul_smul_comm, ← pow_succ', ← pow_add, tri_add_self n]

end FirstQEuler

/-! ### Part 2: Classical Euler series $\hat E(x)$ and Euler differential equations -/

section ClassicalEuler

/-- Classical Euler formal power series $\hat E(x) = \sum_{n \ge 0} (-1)^n n! \, x^{n+1}$. -/
noncomputable def classicalEulerSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.X * PowerSeries.mk fun n : ℕ ↦ (-1 : R) ^ n * (n.factorial : R)

/-- Definitional unfolding of `classicalEulerSeries`. -/
theorem classicalEulerSeries_def (R : Type*) [CommRing R] :
    classicalEulerSeries R =
      PowerSeries.X * PowerSeries.mk fun n : ℕ ↦ (-1 : R) ^ n * (n.factorial : R) := by
  rfl

@[simp]
theorem coeff_zero_classicalEulerSeries (R : Type*) [CommRing R] :
    PowerSeries.coeff 0 (classicalEulerSeries R) = 0 := by
  simp [classicalEulerSeries_def]

@[simp]
theorem coeff_succ_classicalEulerSeries (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.coeff (n + 1) (classicalEulerSeries R) = (-1 : R) ^ n * (n.factorial : R) := by
  simp [classicalEulerSeries_def]

/-- Divergence of the classical Euler series $\hat E(x)$ in $\mathbb{C}\llbracket X\rrbracket$. -/
theorem not_isConvergent_classicalEulerSeries : ¬ (classicalEulerSeries ℂ).IsConvergent := by
  rw [classicalEulerSeries_def, ← pow_one PowerSeries.X, PowerSeries.isConvergent_X_pow_mul_iff]
  exact PowerSeries.not_isConvergent_euler

/-- First-order Euler differential equation $(x \delta + 1)\hat E(x) = x$, where
$\delta = x \frac{d}{dx}$. -/
theorem diffApply_classicalEulerSeries (R : Type*) [CommRing R] :
    diffApply (OreExtension.C (single (1 : ℤ) (1 : R)) * OreExtension.X + 1)
      (classicalEulerSeries R : R⸨X⸩) =
      single (1 : ℤ) (1 : R) := by
  rw [diffApply_add, diffApply_mul, diffApply_C, diffApply_X, diffApply_one, ← mul_assoc,
    HahnSeries.single_mul_single, one_mul, show (1 : ℤ) + 1 = 2 by rfl]
  ext m
  rw [HahnSeries.coeff_add, HahnSeries.coeff_single_mul, one_mul,
    _root_.LaurentSeries.derivative_apply, _root_.LaurentSeries.hasseDeriv_coeff,
    Ring.choose_one_right, zsmul_eq_mul, PowerSeries.coeff_coe, PowerSeries.coeff_coe,
    HahnSeries.coeff_single]
  by_cases hm1 : m < 1
  · have hm_sub : m - 2 + (1 : ℕ) < 0 := by omega
    rw [ite_eq_left hm_sub, mul_zero, zero_add]
    by_cases hm0 : m < 0
    · rw [ite_eq_left hm0, ite_eq_right (by omega)]
    · have hm_eq0 : m = 0 := by omega
      subst hm_eq0
      simp
  · push Not at hm1
    by_cases hm_one : m = 1
    · subst hm_one
      simp
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = (n + 2 : ℕ) := ⟨(m - 2).toNat, by omega⟩
      have h1 : ((n + 2 : ℕ) : ℤ) - 2 + (1 : ℕ) = ((n + 1 : ℕ) : ℤ) := by omega
      rw [h1, ite_eq_right (Int.natCast_nonneg _).not_gt,
        ite_eq_right (Int.natCast_nonneg _).not_gt, Int.natAbs_natCast, Int.natAbs_natCast,
        coeff_succ_classicalEulerSeries, coeff_succ_classicalEulerSeries,
        ite_eq_right (by omega), Nat.factorial_succ]
      push_cast
      ring

/-- Second-order Euler differential equation
$(x \delta + 1 - x)(x \delta + 2)\hat E(x)^2 = 2 x^2$ in characteristic zero. -/
theorem diffApply_classicalEulerSeries_sq (K : Type*) [Field K] [CharZero K] :
    diffApply
      ((OreExtension.C (single (1 : ℤ) (1 : K)) * OreExtension.X +
          OreExtension.C (1 - single (1 : ℤ) (1 : K))) *
        (OreExtension.C (single (1 : ℤ) (1 : K)) * OreExtension.X +
          OreExtension.C (algebraMap K K⸨X⸩ 2)))
      ((classicalEulerSeries K : K⸨X⸩) ^ 2) =
      single (2 : ℤ) (2 : K) := by
  let y : K⸨X⸩ := (classicalEulerSeries K : K⸨X⸩)
  let x : K⸨X⸩ := single (1 : ℤ) (1 : K)
  have hy : x * eulerSigmaDerivation K y + y = x := by
    simpa [y, x, eulerSigmaDerivation_apply] using diffApply_classicalEulerSeries K
  have hxy : x * eulerSigmaDerivation K y = x - y := eq_sub_of_add_eq hy
  have hleib : eulerSigmaDerivation K (y * y) =
      y * eulerSigmaDerivation K y + eulerSigmaDerivation K y * y := by
    simpa using (eulerSigmaDerivation K).leibniz' y y
  have hstep1 :
      diffApply
        (OreExtension.C x * OreExtension.X + OreExtension.C (algebraMap K K⸨X⸩ 2)) (y ^ 2) =
        algebraMap K K⸨X⸩ 2 * x * y := by
    rw [diffApply_add, diffApply_mul, diffApply_C, diffApply_X, diffApply_C,
      ← eulerSigmaDerivation_apply, sq y, hleib, map_ofNat]
    calc x * (y * eulerSigmaDerivation K y + eulerSigmaDerivation K y * y) + 2 * (y * y)
        = 2 * y * (x * eulerSigmaDerivation K y) + 2 * y * y := by ring
      _ = 2 * y * (x - y) + 2 * y * y := by rw [hxy]
      _ = 2 * x * y := by ring
  have hcomm := C_single_mul_eulerDeriv_sub (K := K)
  have h2ne : (2 : K) ≠ 0 := two_ne_zero
  have hhalf_mul : single (-1 : ℤ) ((2 : K)⁻¹) * (algebraMap K K⸨X⸩ 2 * x * y) = y := by
    have hs : single (-1 : ℤ) ((2 : K)⁻¹) * (algebraMap K K⸨X⸩ 2 * x) = 1 := by
      have ha2 : algebraMap K K⸨X⸩ 2 * x = single (1 : ℤ) (2 : K) := by
        ext m
        rw [TauCeti.LaurentSeries.coeff_algebraMap_mul]
        simp [x, HahnSeries.coeff_single]
      rw [ha2, HahnSeries.single_mul_single, inv_mul_cancel₀ h2ne, neg_add_cancel,
        HahnSeries.single_zero_one]
    rw [← mul_assoc, hs, one_mul]
  have happ := congrArg (fun L : EulerDiffOp K ↦
    diffApply L (algebraMap K K⸨X⸩ 2 * x * y)) hcomm
  rw [diffApply_mul, diffApply_C, hhalf_mul, diffApply_mul, diffApply_C] at happ
  have hlhs : diffApply (OreExtension.C x * OreExtension.X + 1) y = x :=
    diffApply_classicalEulerSeries K
  rw [hlhs] at happ
  rw [diffApply_mul, hstep1]
  calc diffApply
        (OreExtension.C x * OreExtension.X + OreExtension.C (1 - x))
        (algebraMap K K⸨X⸩ 2 * x * y)
      = single (1 : ℤ) (2 : K) *
          (single (-1 : ℤ) ((2 : K)⁻¹) *
            diffApply
              (OreExtension.C x * OreExtension.X + OreExtension.C (1 - x))
              (algebraMap K K⸨X⸩ 2 * x * y)) := by
          rw [← mul_assoc, HahnSeries.single_mul_single, mul_inv_cancel₀ h2ne, add_neg_cancel,
            HahnSeries.single_zero_one, one_mul]
    _ = single (1 : ℤ) (2 : K) * x := by rw [← happ]
    _ = single (2 : ℤ) (2 : K) := by
          dsimp only [x]
          rw [HahnSeries.single_mul_single, mul_one]; rfl

/-- Reduced second-order Euler differential equation
$(\delta + x^{-1})(\delta + 2 x^{-1})\hat E(x)^2 = 2$ obtained in the $q \to 1$ confluence limit.
-/
theorem diffApply_classicalEulerSeries_sq_reduced (K : Type*) [Field K] :
    diffApply
      ((OreExtension.X + OreExtension.C (single (-1 : ℤ) (1 : K))) *
        (OreExtension.X + OreExtension.C (single (-1 : ℤ) (2 : K))))
      ((classicalEulerSeries K : K⸨X⸩) ^ 2) =
      algebraMap K K⸨X⸩ 2 := by
  let y : K⸨X⸩ := (classicalEulerSeries K : K⸨X⸩)
  let x : K⸨X⸩ := single (1 : ℤ) (1 : K)
  let xinv : K⸨X⸩ := single (-1 : ℤ) (1 : K)
  have hxinv_x : xinv * x = 1 := by
    dsimp only [x, xinv]
    rw [HahnSeries.single_mul_single, one_mul, neg_add_cancel, HahnSeries.single_zero_one]
  have hy : x * eulerSigmaDerivation K y + y = x := by
    simpa [y, x, eulerSigmaDerivation_apply] using diffApply_classicalEulerSeries K
  have hdy : eulerSigmaDerivation K y + xinv * y = 1 := by
    calc eulerSigmaDerivation K y + xinv * y
        = xinv * (x * eulerSigmaDerivation K y + y) := by
            rw [mul_add, ← mul_assoc, hxinv_x, one_mul]
      _ = xinv * x := by rw [hy]
      _ = 1 := hxinv_x
  have hs2 : single (-1 : ℤ) (2 : K) = algebraMap K K⸨X⸩ 2 * xinv := by
    ext m
    rw [TauCeti.LaurentSeries.coeff_algebraMap_mul]
    simp [xinv, HahnSeries.coeff_single]
  have hleib : eulerSigmaDerivation K (y * y) =
      y * eulerSigmaDerivation K y + eulerSigmaDerivation K y * y := by
    simpa using (eulerSigmaDerivation K).leibniz' y y
  have hfirst :
      diffApply (OreExtension.X + OreExtension.C (single (-1 : ℤ) (2 : K))) (y ^ 2) =
        algebraMap K K⸨X⸩ 2 * y := by
    rw [diffApply_add, diffApply_X, diffApply_C, ← eulerSigmaDerivation_apply, sq y,
      hleib, hs2, map_ofNat]
    calc y * eulerSigmaDerivation K y + eulerSigmaDerivation K y * y + 2 * xinv * (y * y)
        = 2 * y * (eulerSigmaDerivation K y + xinv * y) := by ring
      _ = 2 * y * 1 := by rw [hdy]
      _ = 2 * y := mul_one _
  rw [diffApply_mul, hfirst, diffApply_add, diffApply_X, diffApply_C,
    ← eulerSigmaDerivation_apply, map_ofNat]
  have hder2 : eulerSigmaDerivation K (2 * y) = 2 * eulerSigmaDerivation K y := by
    rw [two_mul, map_add, ← two_mul]
  rw [hder2]
  calc 2 * eulerSigmaDerivation K y + xinv * (2 * y)
      = 2 * (eulerSigmaDerivation K y + xinv * y) := by ring
    _ = 2 * 1 := by rw [hdy]
    _ = 2 := mul_one _

end ClassicalEuler

/-! ### Part 3: Second $q$-analog $\hat E(x; q)$ and its $q$-difference equations -/

section SecondQEuler

/-- Coefficient $(-1)^n \prod_{j=1}^n \frac{1 - q^j}{1 - q}$ of $x^{n+1}$ in $\hat E(x; q)$. -/
noncomputable def qFactorialCoeff {K : Type*} [Field K] (q : K) (n : ℕ) : K :=
  (-1 : K) ^ n * ∏ j ∈ range n, ((1 - q ^ (j + 1)) / (1 - q))

/-- Definitional unfolding of `qFactorialCoeff`. -/
theorem qFactorialCoeff_def {K : Type*} [Field K] (q : K) (n : ℕ) :
    qFactorialCoeff q n = (-1 : K) ^ n * ∏ j ∈ range n, ((1 - q ^ (j + 1)) / (1 - q)) := by
  rfl

@[simp]
theorem qFactorialCoeff_zero {K : Type*} [Field K] (q : K) : qFactorialCoeff q 0 = 1 := by
  simp [qFactorialCoeff]

theorem qFactorialCoeff_succ {K : Type*} [Field K] (q : K) (n : ℕ) :
    qFactorialCoeff q (n + 1) = -qFactorialCoeff q n * ((1 - q ^ (n + 1)) / (1 - q)) := by
  simp only [qFactorialCoeff, prod_range_succ, pow_succ]
  ring

/-- The basic-hypergeometric $q$-analog of Euler series:
$\hat E(x; q) = x + \sum_{n \ge 1} (-1)^n \frac{(1 - q)\cdots(1 - q^n)}{(1 - q)^n} x^{n+1}$. -/
noncomputable def secondQEulerSeries {K : Type*} [Field K] (q : K) : K⟦X⟧ :=
  PowerSeries.X * PowerSeries.mk (qFactorialCoeff q)

/-- Definitional unfolding of `secondQEulerSeries`. -/
theorem secondQEulerSeries_def {K : Type*} [Field K] (q : K) :
    secondQEulerSeries q = PowerSeries.X * PowerSeries.mk (qFactorialCoeff q) := by
  rfl

@[simp]
theorem coeff_zero_secondQEulerSeries {K : Type*} [Field K] (q : K) :
    PowerSeries.coeff 0 (secondQEulerSeries q) = 0 := by
  simp [secondQEulerSeries_def]

@[simp]
theorem coeff_succ_secondQEulerSeries {K : Type*} [Field K] (q : K) (n : ℕ) :
    PowerSeries.coeff (n + 1) (secondQEulerSeries q) = qFactorialCoeff q n := by
  simp [secondQEulerSeries_def]

/-- Power-series identity $X \cdot (q - 1)^{-1} (\sigma_q \hat E(x; q) - \hat E(x; q)) +
\hat E(x; q) = X$ for $q \ne 1$. -/
theorem X_mul_qDiff_add_secondQEulerSeries {K : Type*} [Field K] {q : K} (hq1 : q ≠ 1) :
    PowerSeries.X * ((q - 1)⁻¹ • (PowerSeries.rescale q (secondQEulerSeries q) -
        secondQEulerSeries q)) +
      secondQEulerSeries q = PowerSeries.X := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  have hq1_sub : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  ext m
  rcases m with _ | m
  · simp [secondQEulerSeries_def]
  · rcases m with _ | n
    · simp [secondQEulerSeries_def]
    · rw [map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_smul, map_sub,
        PowerSeries.coeff_rescale, coeff_succ_secondQEulerSeries, coeff_succ_secondQEulerSeries,
        qFactorialCoeff_succ, smul_eq_mul, PowerSeries.coeff_X,
        ite_eq_right (by omega : n + 2 ≠ 1)]
      field_simp [h1q, hq1_sub]
      ring

/-- First-order $q$-Euler operator equation $(x \delta_q + 1)\hat E(x; q) = x$ for $q \ne 0, 1$. -/
theorem apply_qEulerOp_secondQEulerSeries {K : Type*} [Field K] (q : Kˣ) (hq1 : (q : K) ≠ 1) :
    apply q (OreExtension.C (single (1 : ℤ) (1 : K)) * qEulerOp q + 1)
      (secondQEulerSeries (q : K) : K⸨X⸩) =
      single (1 : ℤ) (1 : K) := by
  rw [apply_add, apply_mul, apply_C, apply_qEulerOp, apply_one, TauCeti.LaurentSeries.rescale_coe,
    ← PowerSeries.coe_sub, ← PowerSeries.coe_smul, ← PowerSeries.coe_X, ← PowerSeries.coe_mul,
    ← PowerSeries.coe_add, X_mul_qDiff_add_secondQEulerSeries hq1]

/-- Rational Laurent coefficient $\alpha = \frac{x}{q - 1 - x}$ associated with $\hat E(x; q)$. -/
noncomputable def qEulerAlpha {K : Type*} [Field K] (q : K) : K⸨X⸩ :=
  single (1 : ℤ) (1 : K) * (algebraMap K K⸨X⸩ (q - 1) - single (1 : ℤ) (1 : K))⁻¹

/-- Rational Laurent right-hand side $\beta = (q - 1)\alpha$ associated with $\hat E(x; q)$. -/
noncomputable def qEulerBeta {K : Type*} [Field K] (q : K) : K⸨X⸩ :=
  (q - 1) • qEulerAlpha q

theorem qEulerAlpha_def {K : Type*} [Field K] (q : K) :
    qEulerAlpha q =
      single (1 : ℤ) (1 : K) * (algebraMap K K⸨X⸩ (q - 1) - single (1 : ℤ) (1 : K))⁻¹ := by
  rfl

theorem qEulerBeta_def {K : Type*} [Field K] (q : K) :
    qEulerBeta q = (q - 1) • qEulerAlpha q := by
  rfl

theorem qEulerDenom_ne_zero {K : Type*} [Field K] {q : K} (hq1 : q ≠ 1) :
    algebraMap K K⸨X⸩ (q - 1) - single (1 : ℤ) (1 : K) ≠ 0 := by
  intro h0
  have hc := congrArg (fun s : K⸨X⸩ ↦ s.coeff 0) h0
  have h1 : (algebraMap K K⸨X⸩ (q - 1)).coeff 0 = q - 1 := by
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, PowerSeries.coe_C,
      HahnSeries.C_apply, HahnSeries.coeff_single_same]
  rw [HahnSeries.coeff_sub, h1, HahnSeries.coeff_single_of_ne (by decide), sub_zero,
    HahnSeries.coeff_zero] at hc
  exact sub_ne_zero.mpr hq1 hc

theorem order_qEulerDenom {K : Type*} [Field K] {q : K} (hq1 : q ≠ 1) :
    (algebraMap K K⸨X⸩ (q - 1) - single (1 : ℤ) (1 : K)).order = 0 := by
  have hc0 : (algebraMap K K⸨X⸩ (q - 1) - single (1 : ℤ) (1 : K)).coeff 0 ≠ 0 := by
    rw [HahnSeries.coeff_sub, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq,
      PowerSeries.coe_C, HahnSeries.C_apply, HahnSeries.coeff_single_same,
      HahnSeries.coeff_single_of_ne (by decide), sub_zero]
    exact sub_ne_zero.mpr hq1
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc0) ?_
  by_contra hlt
  push Not at hlt
  set d := algebraMap K K⸨X⸩ (q - 1) - single (1 : ℤ) (1 : K)
  set kd : ℤ := d.order
  have hk_neg : kd < 0 := hlt
  have hd_ne : d ≠ 0 := qEulerDenom_ne_zero hq1
  have hord_nz : d.coeff kd ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr hd_ne
  have h0 : d.coeff kd = 0 := by
    change (algebraMap K K⸨X⸩ (q - 1) - single (1 : ℤ) (1 : K)).coeff kd = 0
    rw [HahnSeries.coeff_sub, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq,
      PowerSeries.coe_C, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hk_neg.ne,
      HahnSeries.coeff_single_of_ne (by omega), sub_zero]
  exact hord_nz h0

theorem qEulerAlpha_ne_zero {K : Type*} [Field K] {q : K} (hq1 : q ≠ 1) :
    qEulerAlpha q ≠ 0 :=
  mul_ne_zero (HahnSeries.single_ne_zero one_ne_zero) (inv_ne_zero (qEulerDenom_ne_zero hq1))

theorem qEulerBeta_ne_zero {K : Type*} [Field K] {q : K} (hq1 : q ≠ 1) :
    qEulerBeta q ≠ 0 := by
  rw [qEulerBeta_def, ← TauCeti.laurentSeries_algebraMap_mul_eq_smul]
  refine mul_ne_zero (fun h ↦ ?_) (qEulerAlpha_ne_zero hq1)
  exact sub_ne_zero.mpr hq1 ((RingHom.injective (algebraMap K K⸨X⸩)) (h.trans (map_zero _).symm))

theorem order_qEulerAlpha {K : Type*} [Field K] {q : K} (hq1 : q ≠ 1) :
    (qEulerAlpha q).order = 1 := by
  set d := algebraMap K K⸨X⸩ (q - 1) - single (1 : ℤ) (1 : K)
  have hd_ne : d ≠ 0 := qEulerDenom_ne_zero hq1
  have hd_inv_ne : d⁻¹ ≠ 0 := inv_ne_zero hd_ne
  have hord_inv : (d⁻¹).order = 0 := by
    have hmul : (d * d⁻¹).order = d.order + (d⁻¹).order := HahnSeries.order_mul hd_ne hd_inv_ne
    rw [mul_inv_cancel₀ hd_ne, HahnSeries.order_one, order_qEulerDenom hq1, zero_add] at hmul
    exact hmul.symm
  rw [qEulerAlpha_def, HahnSeries.order_mul (HahnSeries.single_ne_zero one_ne_zero) hd_inv_ne,
    HahnSeries.order_single one_ne_zero, hord_inv, add_zero]

/-- Standard first-order $q$-difference equation $(\alpha \sigma_q + 1)\hat E(x; q) = \beta$. -/
theorem alpha_mul_rescale_secondQEulerSeries {K : Type*} [Field K] (q : Kˣ)
    (hq1 : (q : K) ≠ 1) :
    qEulerAlpha (q : K) * TauCeti.LaurentSeries.rescale q (secondQEulerSeries (q : K) : K⸨X⸩) +
      (secondQEulerSeries (q : K) : K⸨X⸩) =
      qEulerBeta (q : K) := by
  set y : K⸨X⸩ := (secondQEulerSeries (q : K) : K⸨X⸩)
  set x : K⸨X⸩ := single (1 : ℤ) (1 : K)
  set c : K⸨X⸩ := algebraMap K K⸨X⸩ ((q : K) - 1)
  set d : K⸨X⸩ := c - x
  have hd_ne : d ≠ 0 := qEulerDenom_ne_zero hq1
  have hc_ne : c ≠ 0 := by
    intro h0
    exact sub_ne_zero.mpr hq1 ((RingHom.injective (algebraMap K K⸨X⸩)) (by simpa [c] using h0))
  have hqop := apply_qEulerOp_secondQEulerSeries q hq1
  rw [apply_add, apply_mul, apply_C, apply_qEulerOp, apply_one,
    ← TauCeti.laurentSeries_algebraMap_mul_eq_smul, map_inv₀] at hqop
  have hlin : x * TauCeti.LaurentSeries.rescale q y + d * y = c * x := by
    have hmul := congrArg (fun s : K⸨X⸩ ↦ c * s) hqop
    dsimp only [y, x, d] at hmul ⊢
    calc x * TauCeti.LaurentSeries.rescale q y + (c - x) * y
        = c * (x * (c⁻¹ * (TauCeti.LaurentSeries.rescale q y - y)) + y) := by
            have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc_ne
            calc x * TauCeti.LaurentSeries.rescale q y + (c - x) * y
                = (c * c⁻¹) * (x * (TauCeti.LaurentSeries.rescale q y - y)) + c * y := by
                    rw [hcc]; ring
              _ = c * (x * (c⁻¹ * (TauCeti.LaurentSeries.rescale q y - y)) + y) := by ring
      _ = c * x := hmul
  rw [qEulerAlpha_def, qEulerBeta_def, ← TauCeti.laurentSeries_algebraMap_mul_eq_smul]
  dsimp only [y, x, c, d]
  calc (x * d⁻¹) * TauCeti.LaurentSeries.rescale q y + y
      = d⁻¹ * (x * TauCeti.LaurentSeries.rescale q y + d * y) := by
          have hdd : d⁻¹ * d = 1 := inv_mul_cancel₀ hd_ne
          calc (x * d⁻¹) * TauCeti.LaurentSeries.rescale q y + y
              = d⁻¹ * (x * TauCeti.LaurentSeries.rescale q y) + (d⁻¹ * d) * y := by
                  rw [hdd]; ring
            _ = d⁻¹ * (x * TauCeti.LaurentSeries.rescale q y + d * y) := by ring
    _ = d⁻¹ * (c * x) := by rw [hlin]
    _ = c * (x * d⁻¹) := by ring

/-- Operator form $(\alpha \sigma_q + 1)\hat E(x; q) = \beta$. -/
theorem apply_secondQEulerSeries {K : Type*} [Field K] (q : Kˣ) (hq1 : (q : K) ≠ 1) :
    apply q (OreExtension.C (qEulerAlpha (q : K)) * OreExtension.X + 1)
      (secondQEulerSeries (q : K) : K⸨X⸩) =
      qEulerBeta (q : K) := by
  rw [apply_add, apply_mul, apply_C, apply_X, apply_one]
  exact alpha_mul_rescale_secondQEulerSeries q hq1

/-- Explicit formula $\beta_2 = (q - 1)\alpha(1 - \sigma_q \alpha)$ for $\alpha, \beta$ attached to
$\hat E(x; q)$. -/
theorem betaSeq_qEuler_two {K : Type*} [Field K] (q : Kˣ) :
    betaSeq q (qEulerAlpha (q : K)) (qEulerBeta (q : K)) 2 =
      ((q : K) - 1) •
        (qEulerAlpha (q : K) * (1 - TauCeti.LaurentSeries.rescale q (qEulerAlpha (q : K)))) := by
  rw [betaSeq_two, qEulerBeta_def, ← TauCeti.laurentSeries_algebraMap_mul_eq_smul,
    ← TauCeti.laurentSeries_algebraMap_mul_eq_smul, map_mul, AlgEquiv.commutes]
  ring

private lemma smul_laurentOp_eq {K : Type*} [Field K] (q : Kˣ) (c : K) (P : LaurentOp K q) :
    c • P = OreExtension.C (algebraMap K K⸨X⸩ c) * P := by
  rw [Algebra.smul_def, OreExtension.algebraMap_apply]

private lemma X_mul_C_algebraMap {K : Type*} [Field K] (q : Kˣ) (c : K) :
    (OreExtension.X : LaurentOp K q) * OreExtension.C (algebraMap K K⸨X⸩ c) =
      OreExtension.C (algebraMap K K⸨X⸩ c) * OreExtension.X := by
  rw [OreExtension.X_mul_C, SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero]
  refine congrArg (fun a ↦ OreExtension.C a * OreExtension.X) ?_
  simp

/-- Second-order $\sigma_q$-operator equation
$\frac{1}{(q - 1)^2}(\alpha \sigma_q + 1)(\alpha \sigma_q - \alpha^{-1})\hat E(x; q)^2 =
\alpha(\sigma_q \alpha - 1)$ for $q \ne 0, 1$. -/
theorem apply_euler2L_secondQEulerSeries_sq {K : Type*} [Field K] (q : Kˣ) (hq1 : (q : K) ≠ 1) :
    let α := qEulerAlpha (q : K)
    apply q
      ((((q : K) - 1) ^ 2)⁻¹ •
        ((OreExtension.C α * OreExtension.X + 1) *
          (OreExtension.C α * OreExtension.X - OreExtension.C α⁻¹)))
      ((secondQEulerSeries (q : K) : K⸨X⸩) ^ 2) =
      α * (TauCeti.LaurentSeries.rescale q α - 1) := by
  dsimp only
  set α := qEulerAlpha (q : K)
  set β := qEulerBeta (q : K)
  have hα_ne : α ≠ 0 := qEulerAlpha_ne_zero hq1
  have hβ_ne : β ≠ 0 := qEulerBeta_ne_zero hq1
  have hord : α.order ≠ 0 := by rw [order_qEulerAlpha hq1]; decide
  have hβ2_ne : betaSeq q α β 2 ≠ 0 :=
    betaSeq_ne_zero_of_order_ne_zero q hα_ne hβ_ne hord (by decide : 0 < 2)
  have hgen := genQDiffOp_apply_pow_of_order_ne_zero q (by decide : 1 ≤ 2) hα_ne hβ_ne hord
    (alpha_mul_rescale_secondQEulerSeries q hq1)
  have hsign : ((-1 : K) ^ (2 * (2 - 1) / 2)) = -1 := by norm_num
  rw [genQDiffOp_two, hsign, (algebraMap K K⸨X⸩).map_neg, (algebraMap K K⸨X⸩).map_one] at hgen
  have hfac :
      (OreExtension.C β⁻¹ : LaurentOp K q) *
          (OreExtension.C (α ^ 2) * OreExtension.X - 1) =
        ((q : K) - 1)⁻¹ • (OreExtension.C α * OreExtension.X - OreExtension.C α⁻¹) := by
    have hβ_eq : β⁻¹ = algebraMap K K⸨X⸩ (((q : K) - 1)⁻¹) * α⁻¹ := by
      dsimp only [β]
      rw [qEulerBeta_def, ← TauCeti.laurentSeries_algebraMap_mul_eq_smul, mul_inv,
        ← map_inv₀ (algebraMap K K⸨X⸩)]
    have hmul_sq : (algebraMap K K⸨X⸩ (((q : K) - 1)⁻¹) * α⁻¹) * α ^ 2 =
        algebraMap K K⸨X⸩ (((q : K) - 1)⁻¹) * α := by
      rw [sq α, mul_assoc _ α⁻¹, ← mul_assoc α⁻¹, inv_mul_cancel₀ hα_ne, one_mul]
    rw [hβ_eq, smul_laurentOp_eq, ← OreExtension.C_one, mul_sub, ← mul_assoc, ← OreExtension.C_mul,
      ← OreExtension.C_mul, mul_one, hmul_sq, mul_sub, ← mul_assoc, ← OreExtension.C_mul,
      ← OreExtension.C_mul]
  rw [hfac, mul_smul_comm, apply_smul, mul_assoc (OreExtension.C (betaSeq q α β 2)⁻¹),
    apply_mul, apply_C] at hgen
  have hcleared :
      ((q : K) - 1)⁻¹ •
        apply q
          ((OreExtension.C α * OreExtension.X + 1) *
            (OreExtension.C α * OreExtension.X - OreExtension.C α⁻¹))
          ((secondQEulerSeries (q : K) : K⸨X⸩) ^ 2) =
        -betaSeq q α β 2 := by
    rw [← TauCeti.laurentSeries_algebraMap_mul_eq_smul] at hgen ⊢
    calc algebraMap K K⸨X⸩ (((q : K) - 1)⁻¹) *
          apply q
            ((OreExtension.C α * OreExtension.X + 1) *
              (OreExtension.C α * OreExtension.X - OreExtension.C α⁻¹))
            ((secondQEulerSeries (q : K) : K⸨X⸩) ^ 2)
        = betaSeq q α β 2 *
            ((betaSeq q α β 2)⁻¹ *
              (algebraMap K K⸨X⸩ (((q : K) - 1)⁻¹) *
                apply q
                  ((OreExtension.C α * OreExtension.X + 1) *
                    (OreExtension.C α * OreExtension.X - OreExtension.C α⁻¹))
                  ((secondQEulerSeries (q : K) : K⸨X⸩) ^ 2))) := by
            rw [← mul_assoc, mul_inv_cancel₀ hβ2_ne, one_mul]
      _ = betaSeq q α β 2 * (-1) := by rw [mul_left_comm (betaSeq q α β 2)⁻¹, hgen]
      _ = -betaSeq q α β 2 := by ring
  have hc_ne : (q : K) - 1 ≠ 0 := sub_ne_zero.mpr hq1
  rw [apply_smul, sq ((q : K) - 1), mul_inv, mul_smul, hcleared, betaSeq_qEuler_two,
    ← smul_neg, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
  ring

/-- Second-order $\delta_q$-operator identity for $\hat E(x; q)^2$:
$(\alpha \delta_q + \frac{1}{q - 1 - x})(\alpha \delta_q - \frac{1}{x} + \frac{1}{q - 1 - x})
\hat E(x; q)^2 = \alpha(\sigma_q \alpha - 1)$ for $q \ne 0, 1$. -/
theorem apply_qEuler2_secondQEulerSeries_sq {K : Type*} [Field K] (q : Kˣ) (hq1 : (q : K) ≠ 1) :
    let α := qEulerAlpha (q : K)
    let d := (algebraMap K K⸨X⸩ ((q : K) - 1) - single (1 : ℤ) (1 : K))⁻¹
    apply q
      ((OreExtension.C α * qEulerOp q + OreExtension.C d) *
        (OreExtension.C α * qEulerOp q - OreExtension.C (single (-1 : ℤ) (1 : K)) +
          OreExtension.C d))
      ((secondQEulerSeries (q : K) : K⸨X⸩) ^ 2) =
      α * (TauCeti.LaurentSeries.rescale q α - 1) := by
  dsimp only
  set α := qEulerAlpha (q : K)
  set x : K⸨X⸩ := single (1 : ℤ) (1 : K)
  set xinv : K⸨X⸩ := single (-1 : ℤ) (1 : K)
  set c : K⸨X⸩ := algebraMap K K⸨X⸩ ((q : K) - 1)
  set d : K⸨X⸩ := (c - x)⁻¹
  have hc_ne : (q : K) - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have hcx_ne : c - x ≠ 0 := qEulerDenom_ne_zero hq1
  have hxinv : x⁻¹ = xinv := by
    refine inv_eq_of_mul_eq_one_right ?_
    dsimp only [x, xinv]
    rw [HahnSeries.single_mul_single, one_mul, add_neg_cancel, HahnSeries.single_zero_one]
  have hα1 : algebraMap K K⸨X⸩ (((q : K) - 1)⁻¹) * (α + 1) = d := by
    have hsum : α + 1 = c * d := by
      dsimp only [α, d]
      rw [qEulerAlpha_def]
      calc x * (c - x)⁻¹ + 1 = x * (c - x)⁻¹ + (c - x) * (c - x)⁻¹ := by
              rw [mul_inv_cancel₀ hcx_ne]
        _ = c * (c - x)⁻¹ := by ring
    rw [hsum, ← mul_assoc, ← (algebraMap K K⸨X⸩).map_mul, inv_mul_cancel₀ hc_ne,
      (algebraMap K K⸨X⸩).map_one, one_mul]
  have hα2 : algebraMap K K⸨X⸩ (((q : K) - 1)⁻¹) * (α - α⁻¹) = d - xinv := by
    have hα_inv : α⁻¹ = xinv * (c - x) := by
      dsimp only [α]
      rw [qEulerAlpha_def, mul_inv, inv_inv, hxinv]
    have hx_xinv : x * xinv = 1 := by
      dsimp only [x, xinv]
      rw [HahnSeries.single_mul_single, one_mul, add_neg_cancel, HahnSeries.single_zero_one]
    have hdiff : α - α⁻¹ = c * (d - xinv) := by
      rw [hα_inv]
      dsimp only [α, d]
      rw [qEulerAlpha_def]
      calc x * (c - x)⁻¹ - xinv * (c - x)
          = x * (c - x)⁻¹ - (xinv * c - xinv * x) * ((c - x) * (c - x)⁻¹) := by
              rw [mul_inv_cancel₀ hcx_ne, mul_one]; ring
        _ = x * (c - x)⁻¹ - (xinv * c - 1) * ((c - x) * (c - x)⁻¹) := by
              rw [mul_comm xinv x, hx_xinv]
        _ = c * (c - x)⁻¹ - c * (xinv * ((c - x) * (c - x)⁻¹)) := by ring
        _ = c * ((c - x)⁻¹ - xinv) := by rw [mul_inv_cancel₀ hcx_ne, mul_one]; ring
    rw [hdiff, ← mul_assoc, ← (algebraMap K K⸨X⸩).map_mul, inv_mul_cancel₀ hc_ne,
      (algebraMap K K⸨X⸩).map_one, one_mul]
  let cinvOp : LaurentOp K q := OreExtension.C (algebraMap K K⸨X⸩ (((q : K) - 1)⁻¹))
  have hF1 :
      (OreExtension.C α * qEulerOp q + OreExtension.C d : LaurentOp K q) =
        cinvOp * (OreExtension.C α * OreExtension.X + 1) := by
    dsimp only [cinvOp]
    rw [qEulerOp_def, smul_laurentOp_eq, ← hα1, OreExtension.C_mul, map_add, OreExtension.C_one]
    have hcommC :
        (OreExtension.C α : LaurentOp K q) *
            OreExtension.C (algebraMap K K⸨X⸩ (((q : K) - 1)⁻¹)) =
          OreExtension.C (algebraMap K K⸨X⸩ (((q : K) - 1)⁻¹)) * OreExtension.C α := by
      rw [← OreExtension.C_mul, ← OreExtension.C_mul, mul_comm]
    rw [← mul_assoc (OreExtension.C α), hcommC]
    noncomm_ring
  have hF2 :
      (OreExtension.C α * qEulerOp q - OreExtension.C xinv + OreExtension.C d : LaurentOp K q) =
        cinvOp * (OreExtension.C α * OreExtension.X - OreExtension.C α⁻¹) := by
    dsimp only [cinvOp]
    have hd_sub : -OreExtension.C xinv + OreExtension.C d =
        (OreExtension.C (d - xinv) : LaurentOp K q) := by
      rw [map_sub]; abel
    rw [sub_eq_add_neg, add_assoc, hd_sub, ← hα2, qEulerOp_def, smul_laurentOp_eq,
      OreExtension.C_mul, map_sub]
    have hcommC :
        (OreExtension.C α : LaurentOp K q) *
            OreExtension.C (algebraMap K K⸨X⸩ (((q : K) - 1)⁻¹)) =
          OreExtension.C (algebraMap K K⸨X⸩ (((q : K) - 1)⁻¹)) * OreExtension.C α := by
      rw [← OreExtension.C_mul, ← OreExtension.C_mul, mul_comm]
    rw [← mul_assoc (OreExtension.C α), hcommC]
    noncomm_ring
  have hcomm_mid :
      (OreExtension.C α * OreExtension.X + 1 : LaurentOp K q) * cinvOp =
        cinvOp * (OreExtension.C α * OreExtension.X + 1) := by
    dsimp only [cinvOp]
    rw [add_mul, mul_add, one_mul, mul_one, mul_assoc, X_mul_C_algebraMap, ← mul_assoc,
      ← OreExtension.C_mul, mul_comm α, OreExtension.C_mul, mul_assoc]
  have hprod :
      (OreExtension.C α * qEulerOp q + OreExtension.C d) *
          (OreExtension.C α * qEulerOp q - OreExtension.C xinv + OreExtension.C d) =
        ((((q : K) - 1) ^ 2)⁻¹) •
          ((OreExtension.C α * OreExtension.X + 1) *
            (OreExtension.C α * OreExtension.X - OreExtension.C α⁻¹)) := by
    have hassoc :
        (cinvOp * (OreExtension.C α * OreExtension.X + 1)) *
            (cinvOp * (OreExtension.C α * OreExtension.X - OreExtension.C α⁻¹)) =
          (cinvOp * cinvOp) *
            ((OreExtension.C α * OreExtension.X + 1) *
              (OreExtension.C α * OreExtension.X - OreExtension.C α⁻¹)) := by
      calc (cinvOp * (OreExtension.C α * OreExtension.X + 1)) *
              (cinvOp * (OreExtension.C α * OreExtension.X - OreExtension.C α⁻¹))
          = cinvOp * ((OreExtension.C α * OreExtension.X + 1) * cinvOp) *
              (OreExtension.C α * OreExtension.X - OreExtension.C α⁻¹) := by
              simp only [mul_assoc]
        _ = (cinvOp * cinvOp) *
              ((OreExtension.C α * OreExtension.X + 1) *
                (OreExtension.C α * OreExtension.X - OreExtension.C α⁻¹)) := by
              rw [hcomm_mid]; simp only [mul_assoc]
    rw [hF1, hF2, hassoc, smul_laurentOp_eq]
    congr 1
    dsimp only [cinvOp]
    rw [← OreExtension.C_mul, ← (algebraMap K K⸨X⸩).map_mul, ← mul_inv, ← sq]
  rw [hprod]
  exact apply_euler2L_secondQEulerSeries_sq q hq1

end SecondQEuler

/-! ### Part 4: Multi-level $Gq$-summability of order $(1, 2, \dots, n)$ -/

section SummabilityOfPowers

/-- The strictly increasing positive-integer multi-level tuple $(1, 2, \dots, n)$. -/
def levelsUpTo (n : ℕ) : List ℕ+ :=
  List.ofFn fun i : Fin n ↦ (i : ℕ).succPNat

theorem levelsUpTo_def (n : ℕ) :
    levelsUpTo n = List.ofFn fun i : Fin n ↦ (i : ℕ).succPNat := by
  rfl

@[simp]
theorem length_levelsUpTo (n : ℕ) : (levelsUpTo n).length = n := by
  rw [levelsUpTo_def, List.length_ofFn]

@[simp]
theorem mem_levelsUpTo_iff {n : ℕ} {k : ℕ+} :
    k ∈ levelsUpTo n ↔ (k : ℕ) ≤ n := by
  rw [levelsUpTo_def, List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    rw [Nat.succPNat_coe]
    exact Nat.succ_le_of_lt i.isLt
  · intro hle
    refine ⟨⟨(k : ℕ) - 1, by have := k.pos; omega⟩, ?_⟩
    apply PNat.eq
    rw [Nat.succPNat_coe]
    have := k.pos
    dsimp only
    omega

theorem pairwise_lt_levelsUpTo (n : ℕ) : (levelsUpTo n).Pairwise (· < ·) := by
  rw [levelsUpTo_def, List.pairwise_ofFn]
  intro i j hij
  rw [← PNat.coe_lt_coe, Nat.succPNat_coe, Nat.succPNat_coe]
  exact Nat.succ_lt_succ hij

private lemma order_pow_laurent {K : Type*} [Field K] {a : K⸨X⸩} (ha : a ≠ 0) (m : ℕ) :
    (a ^ m).order = (m : ℤ) * a.order := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', HahnSeries.order_mul ha (pow_ne_zero m ha), ih]
    push_cast
    ring

private lemma isConvergent_pow_laurent {K : Type*} [NormedField K] {a : K⸨X⸩}
    (ha : a.IsConvergent) (m : ℕ) : (a ^ m).IsConvergent := by
  induction m with
  | zero => exact LaurentSeries.isConvergent_one
  | succ m ih => rw [pow_succ']; exact ha.mul ih

private lemma isConvergent_sum_laurent {K : Type*} [NormedField K] {ι : Type*} (s : Finset ι)
    (u : ι → K⸨X⸩) (hu : ∀ i ∈ s, (u i).IsConvergent) :
    (∑ i ∈ s, u i).IsConvergent := by
  classical
  induction s using Finset.induction_on with
  | empty => exact LaurentSeries.isConvergent_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hu a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

private lemma isConvergent_betaSeq {q : ℂˣ} {α β : ℂ⸨X⸩} (hα : α.IsConvergent)
    (hβ : β.IsConvergent) (m : ℕ) : (betaSeq q α β m).IsConvergent := by
  have hiter : ∀ k : ℕ, (((negAlphaRescale q α)^[k]) β).IsConvergent := by
    intro k
    induction k with
    | zero => exact hβ
    | succ k ih =>
      rw [Function.iterate_succ_apply', negAlphaRescale_def]
      exact hα.neg.mul ((LaurentSeries.isConvergent_rescale_iff q _).mpr ih)
  rw [betaSeq_def]
  exact isConvergent_sum_laurent (range m) _ fun k _ ↦ hiter k

private lemma isConvergent_mul_laurentOp {q : ℂˣ} {P Q : LaurentOp ℂ q}
    (hP : ∀ j : ℕ, (P.coeff j).IsConvergent) (hQ : ∀ j : ℕ, (Q.coeff j).IsConvergent) (j : ℕ) :
    ((P * Q).coeff j).IsConvergent := by
  rw [OreExtension.coeff_mul_eq_sum_antidiagonal]
  refine isConvergent_sum_laurent _ _ fun x _ ↦ (hP x.1).mul ?_
  have hiter : ∀ m : ℕ, ∀ a : ℂ⸨X⸩, a.IsConvergent →
      ((((TauCeti.LaurentSeries.rescale q : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩).toAlgHom)^[m]) a).IsConvergent := by
    intro m a ha
    induction m generalizing a with
    | zero => exact ha
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact (LaurentSeries.isConvergent_rescale_iff q _).mpr (ih a ha)
  exact hiter x.1 _ (hQ x.2)

private lemma rescale_algHom_iterate_zero (q : ℂˣ) (m : ℕ) :
    ((((TauCeti.LaurentSeries.rescale q : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩).toAlgHom)^[m]) 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]

private lemma genIteratedQDiffOp_props {q : ℝ} (hq : 1 < q) {α β : ℂ⸨X⸩}
    (hα_conv : α.IsConvergent) (hβ_conv : β.IsConvergent)
    (hα_ne : α ≠ 0) (hβ_ne : β ≠ 0) (hα_ord : α.order = 1) (n : ℕ) :
    ∀ k : ℕ, k ≤ n →
      let L := genIteratedQDiffOp (realUnit hq) α β n k
      (∀ j : ℕ, (L.coeff j).IsConvergent) ∧
        L.coeff 0 ≠ 0 ∧
        L.natDegree = k ∧
        L.coeff k ≠ 0 ∧
        (∀ s : ℝ, s ∈ newtonSlopes L ↔ ∃ m < k, s = ((n - m : ℕ) : ℝ)) := by
  set qu : ℂˣ := realUnit hq
  have hα_pos : 0 < α.order := by rw [hα_ord]; decide
  intro k hkn
  induction k with
  | zero =>
    dsimp only
    rw [genIteratedQDiffOp_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j
      rw [← OreExtension.C_one, OreExtension.coeff_C]
      split_ifs
      · exact LaurentSeries.isConvergent_one
      · exact LaurentSeries.isConvergent_zero
    · rw [← OreExtension.C_one, OreExtension.coeff_C, ite_eq_left rfl]
      exact one_ne_zero
    · rw [← OreExtension.C_one]
      exact OreExtension.natDegree_C 1
    · rw [← OreExtension.C_one, OreExtension.coeff_C, ite_eq_left rfl]
      exact one_ne_zero
    · intro s
      rw [newtonSlopes_one]
      simp
  | succ k ih =>
    have hkn' : k ≤ n := Nat.le_of_succ_le hkn
    obtain ⟨hLk_conv, hLk_0, hLk_deg, hLk_top, hLk_slopes⟩ := ih hkn'
    set Lk := genIteratedQDiffOp qu α β n k
    have hLk_ne : Lk ≠ 0 := fun h ↦ hLk_0 (by rw [h]; simp)
    set c : ℂ⸨X⸩ := (betaSeq qu α β (k + 1))⁻¹
    have hβk1_ne : betaSeq qu α β (k + 1) ≠ 0 :=
      betaSeq_ne_zero_of_order_pos qu hα_ne hβ_ne hα_pos (Nat.succ_pos k)
    have hc_ne : c ≠ 0 := inv_ne_zero hβk1_ne
    have hc_conv : c.IsConvergent := (isConvergent_betaSeq hα_conv hβ_conv (k + 1)).inv
    set a : ℂ⸨X⸩ := α ^ (n - k)
    set b : ℂ⸨X⸩ := algebraMap ℂ ℂ⸨X⸩ ((-1 : ℂ) ^ (n - k))
    have ha_ne : a ≠ 0 := pow_ne_zero (n - k) hα_ne
    have hb_ne : b ≠ 0 := by
      dsimp only [b]
      intro h0
      exact pow_ne_zero (n - k) (neg_ne_zero.mpr one_ne_zero)
        ((RingHom.injective (algebraMap ℂ ℂ⸨X⸩)) (h0.trans (map_zero _).symm))
    have ha_conv : a.IsConvergent := isConvergent_pow_laurent hα_conv (n - k)
    have hb_conv : b.IsConvergent :=
      (LaurentSeries.mem_convergentSubalgebra_iff b).mp
        ((LaurentSeries.convergentSubalgebra ℂ).algebraMap_mem _)
    set F : LaurentOp ℂ qu := OreExtension.C a * OreExtension.X - OreExtension.C b
    set G : LaurentOp ℂ qu := OreExtension.C c * F
    have hF_eq : F = OreExtension.monomial 1 a - OreExtension.C b := by
      dsimp only [F]
      rw [← pow_one (OreExtension.X : LaurentOp ℂ qu), OreExtension.C_mul_X_pow_eq_monomial]
    have hG_coeff (j : ℕ) :
        G.coeff j = c * ((if 1 = j then a else 0) - (if j = 0 then b else 0)) := by
      dsimp only [G]
      rw [OreExtension.coeff_C_mul, hF_eq, OreExtension.coeff_sub, OreExtension.coeff_monomial,
        OreExtension.coeff_C]
    have hG0 : G.coeff 0 = -(c * b) := by rw [hG_coeff 0]; simp
    have hG1 : G.coeff 1 = c * a := by rw [hG_coeff 1]; simp
    have hG_gt (j : ℕ) (hj : 2 ≤ j) : G.coeff j = 0 := by
      rw [hG_coeff j, ite_eq_right (by omega), ite_eq_right (by omega), sub_zero, mul_zero]
    have hG_conv (j : ℕ) : (G.coeff j).IsConvergent := by
      rcases j with _ | _ | j
      · rw [hG0]; exact (hc_conv.mul hb_conv).neg
      · rw [hG1]; exact hc_conv.mul ha_conv
      · rw [hG_gt (j + 2) (by omega)]; exact LaurentSeries.isConvergent_zero
    have hG_ne : G ≠ 0 := by
      intro h0
      have hc0 := congrArg (fun p : LaurentOp ℂ qu ↦ p.coeff 0) h0
      rw [hG0, OreExtension.coeff_zero, neg_eq_zero] at hc0
      exact mul_ne_zero hc_ne hb_ne hc0
    dsimp only
    rw [genIteratedQDiffOp_succ]
    change (∀ j : ℕ, ((G * Lk).coeff j).IsConvergent) ∧ _
    have hprod_0 : (G * Lk).coeff 0 ≠ 0 := by
      rw [OreExtension.coeff_mul_eq_sum_antidiagonal, Finset.Nat.antidiagonal_zero,
        Finset.sum_singleton, Function.iterate_zero_apply, hG0, neg_mul]
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hc_ne hb_ne) hLk_0)
    have hprod_gt (j : ℕ) (hj : k + 1 < j) : (G * Lk).coeff j = 0 := by
      rw [OreExtension.coeff_mul_eq_sum_antidiagonal]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      by_cases hx1 : 2 ≤ x.1
      · rw [hG_gt x.1 hx1, zero_mul]
      · have hx2 : Lk.natDegree < x.2 := by omega
        rw [OreExtension.coeff_eq_zero_of_natDegree_lt hx2, rescale_algHom_iterate_zero, mul_zero]
    have hprod_top : (G * Lk).coeff (k + 1) ≠ 0 := by
      rw [OreExtension.coeff_mul_eq_sum_antidiagonal]
      have hmem : (1, k) ∈ Finset.HasAntidiagonal.antidiagonal (k + 1) :=
        Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.one_add k)
      rw [← Finset.add_sum_erase _ _ hmem]
      have hrest :
          ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (k + 1)).erase (1, k),
            G.coeff x.1 *
              (((TauCeti.LaurentSeries.rescale qu : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩).toAlgHom)^[x.1])
                (Lk.coeff x.2) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        obtain ⟨hxne, hxmem⟩ := Finset.mem_erase.mp hx
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hxmem
        rcases x with ⟨u, v⟩
        rcases u with _ | _ | u
        · have hv : Lk.natDegree < v := by dsimp only at hsum; omega
          rw [OreExtension.coeff_eq_zero_of_natDegree_lt hv, rescale_algHom_iterate_zero, mul_zero]
        · exfalso
          apply hxne
          dsimp only at hsum
          exact Prod.ext rfl (by omega)
        · rw [hG_gt (u + 2) (by omega), zero_mul]
      rw [hrest, add_zero, Function.iterate_one, hG1]
      have hres_ne : TauCeti.LaurentSeries.rescale qu (Lk.coeff k) ≠ 0 :=
        fun h ↦ hLk_top ((TauCeti.LaurentSeries.rescale qu).injective (by simpa using h))
      exact mul_ne_zero (mul_ne_zero hc_ne ha_ne) hres_ne
    have hprod_deg : (G * Lk).natDegree = k + 1 := by
      refine le_antisymm ?_ (OreExtension.le_natDegree_of_ne_zero hprod_top)
      rw [OreExtension.natDegree_le_iff]
      exact fun j hj ↦ hprod_gt j hj
    have hG_slopes : newtonSlopes G = {((n - k : ℕ) : ℝ)} := by
      dsimp only [G, F]
      rw [newtonSlopes_C_mul hc_ne, newtonSlopes_C_mul_X_sub_C ha_ne hb_ne]
      have ha_ord : a.order = ((n - k : ℕ) : ℤ) := by
        dsimp only [a]
        rw [order_pow_laurent hα_ne, hα_ord, mul_one]
      have hb_ord : b.order = 0 := by
        have hbc0 : b.coeff 0 ≠ 0 := by
          dsimp only [b]
          rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, PowerSeries.coe_C,
            HahnSeries.C_apply, HahnSeries.coeff_single_same]
          exact pow_ne_zero (n - k) (neg_ne_zero.mpr one_ne_zero)
        refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hbc0) ?_
        by_contra hlt
        push Not at hlt
        set kb : ℤ := b.order
        have hkb_neg : kb < 0 := hlt
        have hnz : b.coeff kb ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr hb_ne
        have hz : b.coeff kb = 0 := by
          change (algebraMap ℂ ℂ⸨X⸩ ((-1 : ℂ) ^ (n - k))).coeff kb = 0
          rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, PowerSeries.coe_C,
            HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hkb_neg.ne]
        exact hnz hz
      rw [ha_ord, hb_ord]
      simp
    have hslopes_iff (s : ℝ) :
        s ∈ newtonSlopes (G * Lk) ↔ ∃ m < k + 1, s = ((n - m : ℕ) : ℝ) := by
      rw [newtonSlopes_mul hG_ne hLk_ne, hG_slopes, Multiset.mem_add, Multiset.mem_singleton,
        hLk_slopes]
      constructor
      · rintro (rfl | ⟨m, hm, rfl⟩)
        · exact ⟨k, Nat.lt_succ_self k, rfl⟩
        · exact ⟨m, Nat.lt_succ_of_lt hm, rfl⟩
      · rintro ⟨m, hm, rfl⟩
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hm) with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨m, hlt, rfl⟩
    exact ⟨isConvergent_mul_laurentOp hG_conv hLk_conv, hprod_0, hprod_deg, hprod_top, hslopes_iff⟩

/-- General multi-level $Gq$-summability criterion for positive powers of formal power-series
solutions to $(\alpha \sigma_q + 1) f = \beta$: when $q > 1$, $\alpha, \beta \in
\mathbb{C}[x^{-1}]\{x\} \setminus \{0\}$ with $\nu_0(\alpha) = 1$, and $n \ge 1$, $f^n$ is
$Gq$-summable of multi-level order $(1, 2, \dots, n)$. -/
theorem isQGqSummable_pow_of_alpha_order_one {q : ℝ} (hq : 1 < q) {α β : ℂ⸨X⸩}
    (hα_conv : α.IsConvergent) (hβ_conv : β.IsConvergent)
    (hα_ne : α ≠ 0) (hβ_ne : β ≠ 0) (hα_ord : α.order = 1)
    {f : ℂ⟦X⟧} (hf : α * TauCeti.LaurentSeries.rescale (realUnit hq) (f : ℂ⸨X⸩) + (f : ℂ⸨X⸩) = β)
    {n : ℕ} (hn : 1 ≤ n) :
    IsQGqSummable q (levelsUpTo n) (f ^ n) := by
  let L : LaurentOp ℂ (realUnit hq) := genQDiffOp (realUnit hq) α β n
  have hL_eq : L = genIteratedQDiffOp (realUnit hq) α β n n := genQDiffOp_def (realUnit hq) α β n
  obtain ⟨hL_conv, hL_0, hL_deg, hL_n, hL_slopes⟩ :=
    genIteratedQDiffOp_props hq hα_conv hβ_conv hα_ne hβ_ne hα_ord n n le_rfl
  rw [← hL_eq] at hL_conv hL_0 hL_deg hL_n hL_slopes
  have hL_top : L.coeff L.natDegree ≠ 0 := by rw [hL_deg]; exact hL_n
  have hL_int : ∀ s ∈ newtonSlopes L, ∃ z : ℤ, (z : ℝ) = s := by
    intro s hs
    obtain ⟨m, _, rfl⟩ := (hL_slopes s).mp hs
    exact ⟨((n - m : ℕ) : ℤ), by push_cast; rfl⟩
  have hLf : LaurentSeries.IsConvergent (apply (realUnit hq) L ((f ^ n : ℂ⟦X⟧) : ℂ⸨X⸩)) := by
    rw [PowerSeries.coe_pow,
      genQDiffOp_apply_pow_of_order_ne_zero (realUnit hq) hn hα_ne hβ_ne
        (by rw [hα_ord]; decide) hf]
    exact (LaurentSeries.mem_convergentSubalgebra_iff _).mp
      ((LaurentSeries.convergentSubalgebra ℂ).algebraMap_mem _)
  have hsum := isQGqSummable_of_isConvergent_laurentOp hq L hL_conv hL_0 hL_top hL_int (f ^ n) hLf
  have hpos_eq : positiveIntSlopes L = levelsUpTo n := by
    have hperm : List.Perm (positiveIntSlopes L) (levelsUpTo n) := by
      refine (List.perm_ext_iff_of_nodup (pairwise_lt_positiveIntSlopes L).nodup
        (pairwise_lt_levelsUpTo n).nodup).mpr fun k ↦ ?_
      rw [mem_positiveIntSlopes_iff, mem_levelsUpTo_iff, hL_slopes]
      constructor
      · rintro ⟨m, hm, heq⟩
        have hnat : (k : ℕ) = n - m := by exact_mod_cast heq
        omega
      · intro hle
        have hkpos : 1 ≤ (k : ℕ) := k.pos
        refine ⟨n - (k : ℕ), by omega, ?_⟩
        rw [show n - (n - (k : ℕ)) = (k : ℕ) by omega]
    exact hperm.eq_of_pairwise' ((pairwise_lt_positiveIntSlopes L).imp le_of_lt)
      ((pairwise_lt_levelsUpTo n).imp le_of_lt)
  rwa [hpos_eq] at hsum

/-- Multi-level $Gq$-summability of $\hat E_q(x)^n$ of order $(1, 2, \dots, n)$ for $q > 1$ and
$n \ge 2$. -/
theorem isQGqSummable_firstQEulerSeries_pow {q : ℝ} (hq : 1 < q) {n : ℕ} (hn : 2 ≤ n) :
    IsQGqSummable q (levelsUpTo n) (firstQEulerSeries (q : ℂ) ^ n) :=
  isQGqSummable_pow_of_alpha_order_one hq
    (LaurentSeries.isConvergent_single 1 1)
    LaurentSeries.isConvergent_one
    (HahnSeries.single_ne_zero one_ne_zero)
    one_ne_zero
    (HahnSeries.order_single one_ne_zero)
    (by simpa [coe_realUnit] using single_one_mul_rescale_firstQEulerSeries (realUnit hq))
    (by omega)

/-- Multi-level $Gq$-summability of $\hat E(x; q)^n$ of order $(1, 2, \dots, n)$ for $q > 1$ and
$n \ge 2$. -/
theorem isQGqSummable_secondQEulerSeries_pow {q : ℝ} (hq : 1 < q) {n : ℕ} (hn : 2 ≤ n) :
    IsQGqSummable q (levelsUpTo n) (secondQEulerSeries (q : ℂ) ^ n) := by
  have hq1 : (q : ℂ) ≠ 1 := by exact_mod_cast hq.ne'
  have hc_conv : (algebraMap ℂ ℂ⸨X⸩ ((q : ℂ) - 1)).IsConvergent :=
    (LaurentSeries.mem_convergentSubalgebra_iff _).mp
      ((LaurentSeries.convergentSubalgebra ℂ).algebraMap_mem _)
  have hd_conv : (algebraMap ℂ ℂ⸨X⸩ ((q : ℂ) - 1) - single (1 : ℤ) (1 : ℂ)).IsConvergent :=
    hc_conv.sub (LaurentSeries.isConvergent_single 1 1)
  have hα_conv : (qEulerAlpha (q : ℂ)).IsConvergent :=
    (LaurentSeries.isConvergent_single 1 1).mul hd_conv.inv
  have hβ_conv : (qEulerBeta (q : ℂ)).IsConvergent := by
    rw [qEulerBeta_def, ← TauCeti.laurentSeries_algebraMap_mul_eq_smul]
    exact hc_conv.mul hα_conv
  exact isQGqSummable_pow_of_alpha_order_one hq hα_conv hβ_conv
    (qEulerAlpha_ne_zero hq1)
    (qEulerBeta_ne_zero hq1)
    (order_qEulerAlpha hq1)
    (by simpa [coe_realUnit] using alpha_mul_rescale_secondQEulerSeries (realUnit hq) hq1)
    (by omega)

/-- Combined multi-level $Gq$-summability statement: for every real $q > 1$ and every integer
$n \ge 2$, both $\hat E_q(x)^n$ and $\hat E(x; q)^n$ are $Gq$-summable of order
$(1, 2, \dots, n)$. -/
theorem isQGqSummable_qEuler_powers {q : ℝ} (hq : 1 < q) {n : ℕ} (hn : 2 ≤ n) :
    IsQGqSummable q (levelsUpTo n) (firstQEulerSeries (q : ℂ) ^ n) ∧
      IsQGqSummable q (levelsUpTo n) (secondQEulerSeries (q : ℂ) ^ n) :=
  ⟨isQGqSummable_firstQEulerSeries_pow hq hn, isQGqSummable_secondQEulerSeries_pow hq hn⟩

end SummabilityOfPowers

end Papers.arxiv_2107_03536
