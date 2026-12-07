module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lahcen Oussi, "$(p, q)$-analogues of the
   generalized Touchard polynomials and Stirling numbers", arXiv:2106.12935,
   https://arxiv.org/abs/2106.12935, DOI: https://doi.org/10.1016/j.indag.2021.12.009. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.PostQuantumExp
public import Papers.arxiv_2106_12935.GeneralizedStirling
import Mathlib.Tactic.NormNum

/-!
# $(p, q)$-Deformed Generalized Touchard Polynomials

Formalizes Section 3.2 (up to Remark 3.15) of Lahcen Oussi, *$(p, q)$-analogues of the generalized
Touchard polynomials and Stirling numbers* (`arXiv:2106.12935v2`,
`main.tex`), under standard Lean axioms.

## Main declarations

- `rpowMulPqDeriv`, `pqTouchard`: the operator $X^m D_{p,q}$ on `ℝ → ℝ` and $T_{n;p,q}^{(m)}(x) =
  E_{p,q}(-p^n x) (X^m D_{p,q})^n e_{p,q}(x)$.
- `pqTouchard_order_zero`, `pqTouchard_order_one`, `pqTouchard_order_one_Icc`: specializations at
  $m = 0$ and $m = 1$ recovering $p^{\binom{n}{2}}$ and $\tilde{B}_n(p, q; x)$.
- `pqDeriv_rpowMul_eq`, `rpowMulPqDeriv_iter_apply`, `pqTouchard_eq_rpow_mul_tildeGenPqBellPoly`:
  commutation Eq. (45) (Sec. 3 (3.13)), two-base normal ordering Eq. (46) (Sec. 3 (3.14)), and
  generalized Bell formula Eq. (47) (Sec. 3 (3.15)).
- `pqTouchard_succ`, `pqTouchard_succ_one_left`: two-term recurrence Eq. (48) (Sec. 3 (3.16)) and
  $p = 1$ case.
- `discrepancy_example_m0_intermediate`, `discrepancy_example_m1_zero`,
  `discrepancy_prop311_eq313_counterexample`, `discrepancy_thm313_eq314_counterexample`,
  `discrepancy_prop314_eq315_counterexample`: counterexamples at $(p, q) = (1/2, 1/4)$.

## Source correspondence & errata

- Def. 3.8 (Eq. (44)), Remark 3.9: `rpowMulPqDeriv`,
  `pqTouchard`, `rpowMulPqDeriv_one_left`, `pqTouchard_one_left`,
  `rpowMulPqDeriv_iter_pqExpLittle_eq`.
- Examples 3.10: `pqTouchard_order_zero`, `pqTouchard_order_one`, `pqTouchard_order_one_Icc`.
- Prop. 3.11 (Eqs. (45)–(46)), Remark 3.12,
  Thm. 3.13 (Eq. (47)): `pqDeriv_rpowMul_eq`,
  `rpowMulPqDeriv_iter_apply`, `rpowMulPqDeriv_iter_one_eq`,
  `genPqStirlingTwoBaseReal_eq_single_le_two`, `pqTouchard_eq_rpow_mul_tildeGenPqBellPoly`,
  `pqTouchard_eq_rpow_mul_sum`.
- Prop. 3.14 (Eq. (48)), Remark 3.15: `pqTouchard_succ`,
  `pqTouchard_succ_one_left`.
- **Errata**: (1) Prop. 3.11 Eq. (46) and Thm. 3.13 Eq. (47) require two-base parameters
  $(p, p^m, q^m)$ rather than single-base $(p, q^m)$;
  (2) Examples 3.10 writes $E_{p,q}(-x)$ at $m = 0$ and starts at $k = 1$ for $m = 1$, $n = 0$;
  (3) Prop. 3.14 Eq. (48) omits $p^n$ before $N_p T_{n;p,q}^{(m)}(x)$.
-/

public section

namespace Papers.arxiv_2106_12935

section Definitions

/-- The deformed differential operator $(X^m D_{p,q} f)(x) = x^m (D_{p,q} f)(x)$ on `ℝ → ℝ`. -/
noncomputable def rpowMulPqDeriv (p q m : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  QCalculus.rpowMul m (QCalculus.pqDeriv p q f)
theorem rpowMulPqDeriv_def (p q m : ℝ) (f : ℝ → ℝ) :
    rpowMulPqDeriv p q m f = QCalculus.rpowMul m (QCalculus.pqDeriv p q f) := by rfl
@[simp, grind =] theorem rpowMulPqDeriv_apply (p q m : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    rpowMulPqDeriv p q m f x = x ^ m * QCalculus.pqDeriv p q f x := by
  rw [rpowMulPqDeriv_def, QCalculus.rpowMul_apply]

theorem rpowMulPqDeriv_congr_of_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (m : ℝ)
    {f g : ℝ → ℝ} (hfg : ∀ t : ℝ, 0 < t → f t = g t) {x : ℝ} (hx : 0 < x) :
    rpowMulPqDeriv p q m f x = rpowMulPqDeriv p q m g x := by
  simp only [rpowMulPqDeriv_apply]
  rw [QCalculus.pqDeriv_congr_of_ne_zero hx.ne' (hfg _ (mul_pos hp hx)) (hfg _ (mul_pos hq hx))]

theorem rpowMulPqDeriv_iter_congr_of_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (m : ℝ)
    {f g : ℝ → ℝ} (hfg : ∀ t : ℝ, 0 < t → f t = g t) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    ((rpowMulPqDeriv p q m)^[n] f) x = ((rpowMulPqDeriv p q m)^[n] g) x := by
  induction n generalizing x with
  | zero => exact hfg x hx
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact rpowMulPqDeriv_congr_of_pos hp hq m (fun _ ht ↦ ih ht) hx

@[simp] theorem rpowMulPqDeriv_one_left (q m : ℝ) (f : ℝ → ℝ) :
    rpowMulPqDeriv 1 q m f = QCalculus.rpowMul m (QCalculus.qDeriv q f) := by
  ext x; simp [rpowMulPqDeriv_apply, QCalculus.rpowMul_apply]

/-- The $(p, q)$-deformed generalized Touchard polynomial of order $m$ and degree $n$. -/
noncomputable def pqTouchard (p q m : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  QCalculus.pqExpBig p q (-(p ^ n * x)) *
    ((rpowMulPqDeriv p q m)^[n] (QCalculus.pqExpLittle p q)) x
theorem pqTouchard_def (p q m : ℝ) (n : ℕ) (x : ℝ) :
    pqTouchard p q m n x = QCalculus.pqExpBig p q (-(p ^ n * x)) *
      ((rpowMulPqDeriv p q m)^[n] (QCalculus.pqExpLittle p q)) x := by rfl

theorem pqTouchard_zero_deg {p q x : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q)
    (hx : |(p - q) * x| < max p q) (m : ℝ) : pqTouchard p q m 0 x = 1 := by
  rw [pqTouchard_def, pow_zero, one_mul, Function.iterate_zero_apply]
  refine QCalculus.pqExpBig_neg_mul_pqExpLittle
    (by simpa [Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hq.le] using hpq) ?_
  simpa only [Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hq.le, Real.norm_eq_abs] using hx

theorem pqTouchard_one_left (q m : ℝ) (n : ℕ) (x : ℝ) :
    pqTouchard 1 q m n x = QCalculus.pqExpBig 1 q (-x) *
      ((fun f ↦ QCalculus.rpowMul m (QCalculus.qDeriv q f))^[n]
        (QCalculus.pqExpLittle 1 q)) x := by
  rw [pqTouchard_def, one_pow, one_mul, show rpowMulPqDeriv 1 q m =
    fun f ↦ QCalculus.rpowMul m (QCalculus.qDeriv q f) from funext (rpowMulPqDeriv_one_left q m)]

theorem rpowMulPqDeriv_iter_pqExpLittle_eq {p q x : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q)
    (m : ℝ) (n : ℕ) (hx : |(p - q) * (p ^ n * x)| < max p q) :
    ((rpowMulPqDeriv p q m)^[n] (QCalculus.pqExpLittle p q)) x =
      QCalculus.pqExpLittle p q (p ^ n * x) * pqTouchard p q m n x := by
  rw [pqTouchard_def, ← mul_assoc, QCalculus.pqExpLittle_mul_pqExpBig_neg
    (by simpa [Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hq.le] using hpq) ?_, one_mul]
  simpa only [Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hq.le, Real.norm_eq_abs] using hx

end Definitions

section Examples310

private lemma hp_le_conv {p q x : ℝ} (hp : 0 < p) (hq : 0 < q) (n : ℕ)
    (hconv : max 1 (p ^ n) * |(p - q) * x| < max p q) :
    ∀ k ≤ n, max 1 (‖p‖ ^ k) * ‖(p - q) * (p ^ (n - k) * x)‖ < max ‖p‖ ‖q‖ := by
  intro k hk
  have hp_bd : max 1 (p ^ k) * p ^ (n - k) ≤ max 1 (p ^ n) := by
    rcases le_total p 1 with hp1 | hp1
    · rw [max_eq_left (pow_le_one₀ hp.le hp1), one_mul]
      exact (pow_le_one₀ hp.le hp1).trans (le_max_left _ _)
    · rw [max_eq_right (one_le_pow₀ hp1), max_eq_right (one_le_pow₀ hp1), ← pow_add,
        Nat.add_sub_of_le hk]
  rw [Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hq.le,
    mul_left_comm (p - q) (p ^ (n - k)) x, norm_mul,
    Real.norm_of_nonneg (pow_nonneg hp.le _), Real.norm_eq_abs, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hp_bd (abs_nonneg _)).trans_lt hconv

/-- Specialization of `pqTouchard` at order $m = 0$ (Examples 3.10):
$T_{n; p, q}^{(0)}(x) = p^{\binom{n}{2}}$. -/
theorem pqTouchard_order_zero {p q x : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) (n : ℕ)
    (hx : max 1 (p ^ n) * |(p - q) * x| < max p q) :
    pqTouchard p q 0 n x = p ^ Nat.choose n 2 := by
  have hne : ‖p‖ ≠ ‖q‖ := by simpa [Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hq.le] using hpq
  have hxn : max 1 (‖p‖ ^ n) * ‖(p - q) * x‖ < max ‖p‖ ‖q‖ := by
    simpa [Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hq.le] using hx
  have hx1 : ‖(p - q) * (p ^ n * x)‖ < max ‖p‖ ‖q‖ := by
    simpa [Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hq.le, mul_left_comm] using
      (mul_le_mul_of_nonneg_right (le_max_right 1 (p ^ n)) (abs_nonneg _)).trans_lt hx
  have hop : rpowMulPqDeriv p q 0 = QCalculus.pqDeriv p q := by ext t; simp [rpowMulPqDeriv_apply]
  rw [pqTouchard_def, hop, QCalculus.pqDeriv_iter_pqExpLittle hne n hxn,
    mul_comm (p ^ Nat.choose n 2), ← mul_assoc, QCalculus.pqExpBig_neg_mul_pqExpLittle hne hx1,
    one_mul]

/-- Specialization of `pqTouchard` at order $m = 1$ (Examples 3.10):
$T_{n; p, q}^{(1)}(x) = \tilde{B}_n(p, q; x)$. -/
theorem pqTouchard_order_one {p q x : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) (n : ℕ)
    (hconv : max 1 (p ^ n) * |(p - q) * x| < max p q) :
    pqTouchard p q 1 n x = tildePqBellPoly p q n x := by
  have hne : ‖p‖ ≠ ‖q‖ := by simpa [Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hq.le] using hpq
  have hop : rpowMulPqDeriv p q 1 = fun g ↦ QCalculus.coordMul (QCalculus.pqDeriv p q g) := by
    ext t; simp [rpowMulPqDeriv_apply, QCalculus.coordMul_apply]
  by_cases hx : x = 0
  · subst hx
    rw [pqTouchard_def, mul_zero, neg_zero, QCalculus.pqExpBig_zero, one_mul, hop,
      tildePqBellPoly_def]
    cases n with
    | zero => simp [tildePqStirlingSecond_def]
    | succ n =>
      rw [Function.iterate_succ_apply', QCalculus.coordMul_apply, zero_mul,
        Finset.sum_range_succ', tildePqStirlingSecond_def, pqStirlingSecond_succ_zero, mul_zero,
        zero_mul, add_zero]
      exact (Finset.sum_eq_zero fun k _ ↦ by simp [pow_succ]).symm
  · have hx1 : ‖(p - q) * (p ^ n * x)‖ < max ‖p‖ ‖q‖ := by
      simpa [Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hq.le, mul_left_comm] using
        (mul_le_mul_of_nonneg_right (le_max_right 1 (p ^ n)) (abs_nonneg _)).trans_lt hconv
    have hrec := QCalculus.pqExpBig_neg_mul_pqExpLittle hne hx1
    rw [pqTouchard_def, hop, coordMul_pqDeriv_iter_of_ne_zero hp.ne' hq.ne' hpq n _ hx,
      Finset.mul_sum, tildePqBellPoly_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [QCalculus.fibScale_iter_apply,
      QCalculus.pqDeriv_iter_pqExpLittle hne k (hp_le_conv hp hq n hconv k hkn),
      ← mul_assoc (p ^ k), ← pow_add, Nat.add_sub_of_le hkn, tildePqStirlingSecond_def,
      show QCalculus.pqExpBig p q (-(p ^ n * x)) * (pqStirlingSecond p q n k * x ^ k *
        (p ^ Nat.choose k 2 * QCalculus.pqExpLittle p q (p ^ n * x))) =
      (QCalculus.pqExpBig p q (-(p ^ n * x)) * QCalculus.pqExpLittle p q (p ^ n * x)) *
        (p ^ Nat.choose k 2 * pqStirlingSecond p q n k * x ^ k) by ring, hrec, one_mul]

/-- For $1 \le n$, the $k = 0$ term vanishes so `pqTouchard p q 1 n x` equals the sum over
`Finset.Icc 1 n`. -/
theorem pqTouchard_order_one_Icc {p q x : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q)
    {n : ℕ} (hn : 1 ≤ n) (hconv : max 1 (p ^ n) * |(p - q) * x| < max p q) :
    pqTouchard p q 1 n x =
      ∑ k ∈ Finset.Icc 1 n, tildePqStirlingSecond p q n k * x ^ k := by
  rw [pqTouchard_order_one hp hq hpq n hconv, tildePqBellPoly_def]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Finset.sum_range_succ', tildePqStirlingSecond_def, pqStirlingSecond_succ_zero, mul_zero,
    zero_mul, add_zero]
  refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ (fun _ _ _ _ h ↦ by omega) ?_ (fun _ _ ↦ rfl)
  · intro k hk; rw [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr ⟨Nat.succ_pos k, by omega⟩
  · intro k hk; rw [Finset.mem_Icc] at hk
    exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩

end Examples310

section Proposition311AndTheorem313

/-- Eq. (45):
$D_{p,q} X^m = q^m X^m D_{p,q} + [m]_{p,q} X^{m - 1} N_p$ on $(0, \infty)$. -/
theorem pqDeriv_rpowMul_eq {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) (m : ℝ)
    (f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    QCalculus.pqDeriv p q (QCalculus.rpowMul m f) x =
      q ^ m * QCalculus.rpowMul m (QCalculus.pqDeriv p q f) x +
        QCalculus.pqNumber p q m * QCalculus.rpowMul (m - 1) (QCalculus.fibScale p f) x :=
  QCalculus.pqDeriv_rpowMul_of_pos hp hq hpq m f hx

/-- Repaired Eq. (46): two-base normal ordering of $(X^m D_{p,q})^n$ on $(0, \infty)$ for
$m \neq 0$, with two-base parameters $(p, p^m, q^m)$ (correcting single-base $(p, q^m)$ in the
paper). -/
theorem rpowMulPqDeriv_iter_apply {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q)
    {m : ℝ} (hm : m ≠ 0) (n : ℕ) (f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    ((rpowMulPqDeriv p q m)^[n] f) x =
      x ^ ((n : ℝ) * (m - 1)) * ∑ k ∈ Finset.range (n + 1),
        genPqStirlingTwoBaseReal ((m - 1) / m) (QCalculus.pqNumber p q m) p (p ^ m) (q ^ m) n k *
          x ^ k * ((QCalculus.fibScale p)^[n - k] ((QCalculus.pqDeriv p q)^[k] f)) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    let s := (m - 1) / m; let h := QCalculus.pqNumber p q m
    let c (j k : ℕ) := genPqStirlingTwoBaseReal s h p (p ^ m) (q ^ m) j k
    let φ (k : ℕ) (y : ℝ) := ((QCalculus.fibScale p)^[n - k] ((QCalculus.pqDeriv p q)^[k] f)) y
    let S (y : ℝ) := ∑ k ∈ Finset.range (n + 1), c n k * y ^ ((n : ℝ) * (m - 1) + (k : ℝ)) * φ k y
    have hS : ∀ y : ℝ, 0 < y → ((rpowMulPqDeriv p q m)^[n] f) y = S y := fun y hy ↦ by
      rw [ih hy, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Real.rpow_add hy, Real.rpow_natCast]; ring
    rw [Function.iterate_succ_apply', rpowMulPqDeriv_apply,
      QCalculus.pqDeriv_congr_of_ne_zero hx.ne' (hS _ (mul_pos hp hx)) (hS _ (mul_pos hq hx)),
      QCalculus.pqDeriv_fun_sum _ p q _ hx.ne', Finset.mul_sum]
    let A (k : ℕ) := p ^ (n - k) * (q ^ m) ^ (s * ((n : ℝ) - (k : ℝ)) + (k : ℝ)) * c n k *
      x ^ (((n + 1 : ℕ) : ℝ) * (m - 1) + ((k + 1 : ℕ) : ℝ)) *
      ((QCalculus.fibScale p)^[n - k] ((QCalculus.pqDeriv p q)^[k + 1] f)) x
    let B (k : ℕ) := h * QCalculus.pqNumber (p ^ m) (q ^ m) (s * ((n : ℝ) - (k : ℝ)) + (k : ℝ)) *
      c n k * x ^ (((n + 1 : ℕ) : ℝ) * (m - 1) + (k : ℝ)) *
      ((QCalculus.fibScale p)^[n + 1 - k] ((QCalculus.pqDeriv p q)^[k] f)) x
    have hstep : ∀ k ∈ Finset.range (n + 1), x ^ m * QCalculus.pqDeriv p q
        (fun y ↦ c n k * y ^ ((n : ℝ) * (m - 1) + (k : ℝ)) * φ k y) x = A k + B k := by
      intro k hk; have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      let α : ℝ := s * ((n : ℝ) - (k : ℝ)) + (k : ℝ)
      have hmα : m * α = (n : ℝ) * (m - 1) + (k : ℝ) := by dsimp [α, s]; field_simp [hm]; ring
      have hxpA : x ^ m * x ^ (m * α) = x ^ (((n + 1 : ℕ) : ℝ) * (m - 1) + ((k + 1 : ℕ) : ℝ)) :=
        by rw [← Real.rpow_add hx, hmα]; congr 1; push_cast; ring
      have hxpB : x ^ m * x ^ (m * α - 1) = x ^ (((n + 1 : ℕ) : ℝ) * (m - 1) + (k : ℝ)) := by
        rw [← Real.rpow_add hx, hmα]; congr 1; push_cast; ring
      have hd : QCalculus.pqDeriv p q (φ k) x = p ^ (n - k) *
          ((QCalculus.fibScale p)^[n - k] ((QCalculus.pqDeriv p q)^[k + 1] f)) x := by
        dsimp only [φ]
        rw [QCalculus.pqDeriv_fibScale_iter_of_ne_zero hp.ne' q (n - k) _ hx.ne',
          ← Function.iterate_succ_apply' (QCalculus.pqDeriv p q) k f, Nat.succ_eq_add_one]
      have hf : QCalculus.fibScale p (φ k) x =
          ((QCalculus.fibScale p)^[n + 1 - k] ((QCalculus.pqDeriv p q)^[k] f)) x := by
        dsimp only [φ]
        rw [← Function.iterate_succ_apply' (QCalculus.fibScale p) (n - k),
          Nat.succ_eq_add_one, show n - k + 1 = n + 1 - k by omega]
      rw [show (fun y ↦ c n k * y ^ ((n : ℝ) * (m - 1) + (k : ℝ)) * φ k y) =
          fun y ↦ c n k * QCalculus.rpowMul (m * α) (φ k) y by
            ext y; simp only [QCalculus.rpowMul_apply, hmα, mul_assoc],
        QCalculus.pqDeriv_const_mul _ _ _ _ hx.ne',
        QCalculus.pqDeriv_rpowMul_of_pos hp hq hpq (m * α) (φ k) hx,
        ← QCalculus.pqNumber_mul_pqNumber_rpow hp hq hpq hm α, Real.rpow_mul hq.le,
        QCalculus.rpowMul_apply, QCalculus.rpowMul_apply, hd, hf]
      have hsp : x ^ m * (c n k * ((q ^ m) ^ α * (x ^ (m * α) * (p ^ (n - k) *
            ((QCalculus.fibScale p)^[n - k] ((QCalculus.pqDeriv p q)^[k + 1] f)) x)) +
            QCalculus.pqNumber p q m * QCalculus.pqNumber (p ^ m) (q ^ m) α * (x ^ (m * α - 1) *
              ((QCalculus.fibScale p)^[n + 1 - k] ((QCalculus.pqDeriv p q)^[k] f)) x))) =
          (q ^ m) ^ α * c n k * p ^ (n - k) * (x ^ m * x ^ (m * α)) *
            ((QCalculus.fibScale p)^[n - k] ((QCalculus.pqDeriv p q)^[k + 1] f)) x +
          QCalculus.pqNumber p q m * QCalculus.pqNumber (p ^ m) (q ^ m) α * c n k *
            (x ^ m * x ^ (m * α - 1)) *
            ((QCalculus.fibScale p)^[n + 1 - k] ((QCalculus.pqDeriv p q)^[k] f)) x := by ring
      rw [hsp, hxpA, hxpB]; dsimp only [A, B, α, h]; ring
    have hBsplit : ∑ k ∈ Finset.range (n + 1), B k = ∑ k ∈ Finset.range (n + 1), B (k + 1) := by
      rw [← add_zero (∑ k ∈ Finset.range (n + 1), B k), ← show B (n + 1) = 0 by simp [B, c],
        ← Finset.sum_range_succ, Finset.sum_range_succ',
        show B 0 = 0 by cases n <;> simp [B, c], add_zero]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, hBsplit, ← Finset.sum_add_distrib]
    symm; rw [Finset.mul_sum, Finset.sum_range_succ']
    simp only [genPqStirlingTwoBaseReal_succ_zero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hxp : x ^ (((n + 1 : ℕ) : ℝ) * (m - 1)) * x ^ (k + 1) =
        x ^ (((n + 1 : ℕ) : ℝ) * (m - 1) + ((k + 1 : ℕ) : ℝ)) := by
      rw [Real.rpow_add hx, Real.rpow_natCast]
    have hexp : s * ((n : ℝ) - ((k + 1 : ℕ) : ℝ)) + ((k + 1 : ℕ) : ℝ) =
        s * ((n : ℝ) - (k + 1 : ℝ)) + (k + 1 : ℝ) := by push_cast; rfl
    dsimp only [A, B, c]; rw [Nat.succ_sub_succ_eq_sub, genPqStirlingTwoBaseReal_succ_succ, hexp]
    have hfac : x ^ (((n + 1 : ℕ) : ℝ) * (m - 1)) *
        ((p ^ (n - k) * (q ^ m) ^ (s * ((n : ℝ) - (k : ℝ)) + (k : ℝ)) * c n k +
          h * QCalculus.pqNumber (p ^ m) (q ^ m) (s * ((n : ℝ) - (k + 1 : ℝ)) + (k + 1 : ℝ)) *
            c n (k + 1)) * x ^ (k + 1) *
          ((QCalculus.fibScale p)^[n - k] ((QCalculus.pqDeriv p q)^[k + 1] f)) x) =
        (x ^ (((n + 1 : ℕ) : ℝ) * (m - 1)) * x ^ (k + 1)) *
          (p ^ (n - k) * (q ^ m) ^ (s * ((n : ℝ) - (k : ℝ)) + (k : ℝ)) * c n k +
            h * QCalculus.pqNumber (p ^ m) (q ^ m)
              (s * ((n : ℝ) - (k + 1 : ℝ)) + (k + 1 : ℝ)) * c n (k + 1)) *
          ((QCalculus.fibScale p)^[n - k] ((QCalculus.pqDeriv p q)^[k + 1] f)) x := by ring
    rw [hfac, hxp]; push_cast; ring

/-- Remark 3.12 (first part): at $m = 1$, `rpowMulPqDeriv_iter_apply` recovers Proposition 2.1
with single-base $(p, q)$-Stirling numbers. -/
theorem rpowMulPqDeriv_iter_one_eq {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q)
    (n : ℕ) (f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    ((rpowMulPqDeriv p q 1)^[n] f) x =
      ∑ k ∈ Finset.range (n + 1), pqStirlingSecond p q n k * x ^ k *
        ((QCalculus.fibScale p)^[n - k] ((QCalculus.pqDeriv p q)^[k] f)) x := by
  have h1 := rpowMulPqDeriv_iter_apply hp hq hpq one_ne_zero n f hx
  simp only [sub_self, zero_div, mul_zero, Real.rpow_zero, one_mul, Real.rpow_one,
    QCalculus.pqNumber_one hpq] at h1
  rw [h1]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← genPqStirlingReal_def, genPqStirlingReal_zero_one hpq]

/-- Remark 3.12 (small-degree coincidence): for $n \le 2$, the two-base coefficient in Eq. (46)
(Sec. 3 (3.14)) coincides with Oussi's single-base generalized Stirling number when $p, q > 0$,
$p \neq q$, and $p \neq q^m$. -/
theorem genPqStirlingTwoBaseReal_eq_single_le_two {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p ≠ q) {m : ℝ} (hm : m ≠ 0) (hpqm' : p ≠ q ^ m) {n k : ℕ} (hn : n ≤ 2) :
    genPqStirlingTwoBaseReal ((m - 1) / m) (QCalculus.pqNumber p q m) p (p ^ m) (q ^ m) n k =
      genPqStirlingReal ((m - 1) / m) (QCalculus.pqNumber p q m) p (q ^ m) n k := by
  have h21 : ∀ p₁ : ℝ, p₁ ≠ q ^ m →
      genPqStirlingTwoBaseReal ((m - 1) / m) (QCalculus.pqNumber p q m) p p₁ (q ^ m) 2 1 =
        QCalculus.pqNumber p q m := fun p₁ hp₁ ↦ by
    rw [genPqStirlingTwoBaseReal_succ_succ, genPqStirlingTwoBaseReal_succ_zero,
      genPqStirlingTwoBaseReal_self, show Nat.choose 1 2 = 0 by decide, pow_zero, mul_zero,
      zero_add, Nat.cast_zero, Nat.cast_one,
      show (m - 1) / m * (1 - (0 + 1)) + (0 + 1) = 1 by ring,
      QCalculus.pqNumber_one hp₁, mul_one, mul_one]
  rcases n with _ | _ | _ | n
  · cases k <;> simp
  · rcases k with _ | _ | k <;> simp [genPqStirlingTwoBaseReal_eq_zero_of_lt,
      genPqStirlingReal_eq_zero_of_lt]
  · rcases k with _ | _ | _ | k
    · simp
    · rw [h21 _ (QCalculus.rpow_ne_rpow_of_ne hp hq hpq hm), genPqStirlingReal_def, h21 _ hpqm']
    · simp
    · simp
  · omega

/-- Repaired Theorem 3.13 (Eq. (47)):
$T_{n; p, q}^{(m)}(x) = x^{n(m - 1)} \tilde{\mathfrak{B}}_{\frac{m-1}{m}; [m]_{p,q} \mid n;
p, p^m, q^m}(x)$ on $(0, \infty)$. -/
theorem pqTouchard_eq_rpow_mul_tildeGenPqBellPoly {p q x : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p ≠ q) {m : ℝ} (hm : m ≠ 0) (n : ℕ) (hx : 0 < x)
    (hconv : max 1 (p ^ n) * |(p - q) * x| < max p q) :
    pqTouchard p q m n x = x ^ ((n : ℝ) * (m - 1)) *
      tildeGenPqBellPolyTwoBaseReal ((m - 1) / m) (QCalculus.pqNumber p q m) p (p ^ m) (q ^ m)
        n x := by
  have hne : ‖p‖ ≠ ‖q‖ := by simpa [Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hq.le] using hpq
  have hx1 : ‖(p - q) * (p ^ n * x)‖ < max ‖p‖ ‖q‖ := by
    simpa [Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hq.le, mul_left_comm] using
      (mul_le_mul_of_nonneg_right (le_max_right 1 (p ^ n)) (abs_nonneg _)).trans_lt hconv
  have hrec := QCalculus.pqExpBig_neg_mul_pqExpLittle hne hx1
  rw [pqTouchard_def, rpowMulPqDeriv_iter_apply hp hq hpq hm n _ hx,
    tildeGenPqBellPolyTwoBaseReal_def, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [QCalculus.fibScale_iter_apply,
    QCalculus.pqDeriv_iter_pqExpLittle hne k (hp_le_conv hp hq n hconv k hkn),
    ← mul_assoc (p ^ k), ← pow_add, Nat.add_sub_of_le hkn, tildeGenPqStirlingTwoBaseReal_def,
    show QCalculus.pqExpBig p q (-(p ^ n * x)) * (x ^ ((n : ℝ) * (m - 1)) *
      (genPqStirlingTwoBaseReal ((m - 1) / m) (QCalculus.pqNumber p q m) p (p ^ m) (q ^ m) n k *
        x ^ k * (p ^ Nat.choose k 2 * QCalculus.pqExpLittle p q (p ^ n * x)))) =
    (QCalculus.pqExpBig p q (-(p ^ n * x)) * QCalculus.pqExpLittle p q (p ^ n * x)) *
      (x ^ ((n : ℝ) * (m - 1)) * (p ^ Nat.choose k 2 * genPqStirlingTwoBaseReal ((m - 1) / m)
        (QCalculus.pqNumber p q m) p (p ^ m) (q ^ m) n k * x ^ k)) by ring, hrec, one_mul]

/-- Expanded-sum form of Theorem 3.13 (Eq. (47)). -/
theorem pqTouchard_eq_rpow_mul_sum {p q x : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q)
    {m : ℝ} (hm : m ≠ 0) (n : ℕ) (hx : 0 < x)
    (hconv : max 1 (p ^ n) * |(p - q) * x| < max p q) :
    pqTouchard p q m n x = x ^ ((n : ℝ) * (m - 1)) * ∑ k ∈ Finset.range (n + 1),
      tildeGenPqStirlingTwoBaseReal ((m - 1) / m) (QCalculus.pqNumber p q m) p (p ^ m) (q ^ m)
        n k * x ^ k := by
  rw [pqTouchard_eq_rpow_mul_tildeGenPqBellPoly hp hq hpq hm n hx hconv,
    tildeGenPqBellPolyTwoBaseReal_def]

end Proposition311AndTheorem313

section Proposition314

/-- Repaired Proposition 3.14 (Eq. (48)):
$T_{n+1; p, q}^{(m)}(x) = x^m \bigl(p^n N_p + E_{p,q}(-p^{n+1} x) e_{p,q}(p^n q x)
D_{p,q}\bigr) T_{n; p, q}^{(m)}(x)$ on $(0, \infty)$. -/
theorem pqTouchard_succ {p q x : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) (m : ℝ)
    (n : ℕ) (hx : 0 < x) (hconv : max (p ^ (n + 1)) (p ^ n * q) * |(p - q) * x| < max p q) :
    pqTouchard p q m (n + 1) x = x ^ m * (p ^ n * QCalculus.fibScale p (pqTouchard p q m n) x +
      QCalculus.pqExpBig p q (-(p ^ (n + 1) * x)) * QCalculus.pqExpLittle p q (p ^ n * q * x) *
        QCalculus.pqDeriv p q (pqTouchard p q m n) x) := by
  have hne : ‖p‖ ≠ ‖q‖ := by simpa [Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hq.le] using hpq
  have hlt_px : |(p - q) * (p ^ n * (p * x))| < max p q := by
    rw [show (p - q) * (p ^ n * (p * x)) = p ^ (n + 1) * ((p - q) * x) by rw [pow_succ']; ring,
      abs_mul, abs_of_nonneg (pow_nonneg hp.le _)]
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)).trans_lt hconv
  have hlt_qx : |(p - q) * (p ^ n * (q * x))| < max p q := by
    rw [show (p - q) * (p ^ n * (q * x)) = (p ^ n * q) * ((p - q) * x) by ring,
      abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg hp.le _) hq.le)]
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)).trans_lt hconv
  have hconv_exp : ‖p‖ < ‖q‖ ∨ ‖(p - q) * (p ^ n * x)‖ < 1 := by
    rw [Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hq.le]
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · exact Or.inl hlt
    · right
      have hconv' : max (p ^ (n + 1)) (p ^ n * q) * |(p - q) * x| < p := by
        rwa [max_eq_left hgt.le] at hconv
      have h1 : p * (p ^ n * |(p - q) * x|) ≤
          max (p ^ (n + 1)) (p ^ n * q) * |(p - q) * x| := by
        rw [← mul_assoc, ← pow_succ']
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
      rw [mul_left_comm, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hp.le n)]
      exact (mul_lt_iff_lt_one_right hp).mp (h1.trans_lt hconv')
  have hderiv : QCalculus.pqDeriv p q ((rpowMulPqDeriv p q m)^[n] (QCalculus.pqExpLittle p q)) x =
      QCalculus.pqDeriv p q
        (fun t ↦ QCalculus.pqExpLittle p q (p ^ n * t) * pqTouchard p q m n t) x :=
    QCalculus.pqDeriv_congr_of_ne_zero hx.ne'
      (rpowMulPqDeriv_iter_pqExpLittle_eq hp hq hpq m n hlt_px)
      (rpowMulPqDeriv_iter_pqExpLittle_eq hp hq hpq m n hlt_qx)
  have hrec := QCalculus.pqExpBig_neg_mul_pqExpLittle hne (by
    rw [show (p - q) * (p ^ (n + 1) * x) = (p - q) * (p ^ n * (p * x)) by rw [pow_succ']; ring]
    simpa only [Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hq.le, Real.norm_eq_abs]
      using hlt_px)
  rw [pqTouchard_def, Function.iterate_succ_apply', rpowMulPqDeriv_apply, hderiv,
    QCalculus.pqDeriv_mul p q (fun t ↦ QCalculus.pqExpLittle p q (p ^ n * t))
      (pqTouchard p q m n) hx.ne',
    QCalculus.pqDeriv_pqExpLittle_comp_mul hne hconv_exp, QCalculus.fibScale_apply,
    show p ^ n * (p * x) = p ^ (n + 1) * x by rw [pow_succ']; ring,
    show p ^ n * (q * x) = p ^ n * q * x by ring,
    show QCalculus.pqExpBig p q (-(p ^ (n + 1) * x)) * (x ^ m * (p ^ n *
          QCalculus.pqExpLittle p q (p ^ (n + 1) * x) * pqTouchard p q m n (p * x) +
        QCalculus.pqExpLittle p q (p ^ n * q * x) *
          QCalculus.pqDeriv p q (pqTouchard p q m n) x)) =
      x ^ m * (p ^ n * (QCalculus.pqExpBig p q (-(p ^ (n + 1) * x)) *
            QCalculus.pqExpLittle p q (p ^ (n + 1) * x)) * pqTouchard p q m n (p * x) +
          QCalculus.pqExpBig p q (-(p ^ (n + 1) * x)) *
            QCalculus.pqExpLittle p q (p ^ n * q * x) *
              QCalculus.pqDeriv p q (pqTouchard p q m n) x) by ring, hrec, mul_one]

/-- Remark 3.15: at $p = 1$, `pqTouchard_succ` reduces to the $q$-deformed generalized Touchard
recurrence (without the extra $p^n$ factor). -/
theorem pqTouchard_succ_one_left {q x : ℝ} (hq : 0 < q) (hq1 : 1 ≠ q) (m : ℝ)
    (n : ℕ) (hx : 0 < x) (hconv : |(1 - q) * x| < 1) :
    pqTouchard 1 q m (n + 1) x = x ^ m * (pqTouchard 1 q m n x +
      QCalculus.pqExpBig 1 q (-x) * QCalculus.pqExpLittle 1 q (q * x) *
        QCalculus.qDeriv q (pqTouchard 1 q m n) x) := by
  have h := pqTouchard_succ zero_lt_one hq hq1 m n hx
    (by simpa [one_pow, one_mul] using
      mul_lt_of_lt_one_right (lt_max_of_lt_left zero_lt_one) hconv)
  simpa [QCalculus.fibScale_one, QCalculus.pqDeriv_one_left] using h

end Proposition314

section ErrataCounterexamples

/-- Discrepancy 2 (Examples 3.10, $m = 0$): at $(p, q, n, x) = (1 / 2, 1 / 4, 1, 1)$, the
paper's intermediate expression $E_{p,q}(-x) D_{p,q}^1 e_{p,q}(x)$ does not equal
$p^{\binom{1}{2}} = 1$. -/
theorem discrepancy_example_m0_intermediate :
    QCalculus.pqExpBig (1 / 2 : ℝ) (1 / 4) (-1) *
      QCalculus.pqDeriv (1 / 2 : ℝ) (1 / 4) (QCalculus.pqExpLittle (1 / 2 : ℝ) (1 / 4)) 1 ≠
        (1 / 2 : ℝ) ^ Nat.choose 1 2 := by
  have hd : QCalculus.pqDeriv (1 / 2 : ℝ) (1 / 4) (QCalculus.pqExpLittle (1 / 2 : ℝ) (1 / 4)) 1 =
      QCalculus.pqExpLittle (1 / 2 : ℝ) (1 / 4) (1 / 2) := by
    simpa [one_div] using QCalculus.pqDeriv_pqExpLittle_half_quarter (x := 1) (by norm_num)
  have hrec := QCalculus.pqExpLittle_mul_pqExpBig_neg_half_quarter (x := 1 / 2) (by norm_num)
  have hrec1 := QCalculus.pqExpLittle_mul_pqExpBig_neg_half_quarter (x := 1) (by norm_num)
  have hs0 : Summable (QCalculus.pqExpLittleTerm (1 / 2 : ℝ) (1 / 4) (1 / 2)) :=
    (QCalculus.summable_norm_pqExpLittle (p := (1 / 2 : ℝ)) (q := 1 / 4) (x := 1 / 2)
      (by norm_num) (by norm_num)).of_norm
  have hpos : 0 < QCalculus.pqExpLittle (1 / 2 : ℝ) (1 / 4) (1 / 2) := by
    linarith [QCalculus.pqExpLittle_pos_of_nonneg (p := (1 / 2 : ℝ)) (q := 1 / 4) (x := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) hs0]
  have hgt : QCalculus.pqExpLittle (1 / 2 : ℝ) (1 / 4) (1 / 2) <
      QCalculus.pqExpLittle (1 / 2 : ℝ) (1 / 4) 1 := by
    rw [QCalculus.pqExpLittle_def, QCalculus.pqExpLittle_def]
    refine Summable.tsum_lt_tsum (fun k ↦ ?_) (by
      rw [QCalculus.pqExpLittleTerm_one_right, QCalculus.pqExpLittleTerm_one_right]; norm_num)
      hs0 ((QCalculus.summable_norm_pqExpLittle (p := (1 / 2 : ℝ)) (q := 1 / 4) (x := 1)
        (by norm_num) (by norm_num)).of_norm)
    rw [QCalculus.pqExpLittleTerm_def, QCalculus.pqExpLittleTerm_def]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) k)
      (div_nonneg (pow_nonneg (by norm_num) _) (QCalculus.pqFactorial_nonneg (by norm_num)
        (by norm_num) k))
  have hlt_inv : QCalculus.pqExpBig (1 / 2 : ℝ) (1 / 4) (-1) <
      QCalculus.pqExpBig (1 / 2 : ℝ) (1 / 4) (-(1 / 2 : ℝ)) := by
    by_contra hle; have hge := le_of_not_gt hle
    have hb_pos : 0 < QCalculus.pqExpBig (1 / 2 : ℝ) (1 / 4) (-(1 / 2 : ℝ)) := by
      nlinarith [hrec, hpos]
    nlinarith [hrec1, hgt, hpos]
  rw [hd]; intro heq
  have h1 : QCalculus.pqExpBig (1 / 2 : ℝ) (1 / 4) (-(1 / 2 : ℝ)) *
      QCalculus.pqExpLittle (1 / 2 : ℝ) (1 / 4) (1 / 2) = 1 := by rw [mul_comm, hrec]
  have h2 : (1 / 2 : ℝ) ^ Nat.choose 1 2 = 1 := by norm_num
  nlinarith

/-- Discrepancy 2 (Examples 3.10, $m = 1$): for $n = 0$, the sum starting at $k = 1$ evaluates
to $0$ whereas $T_{0; p, q}^{(1)}(x) = 1$. -/
theorem discrepancy_example_m1_zero :
    pqTouchard (1 / 2 : ℝ) (1 / 4) 1 0 1 ≠
      ∑ k ∈ Finset.Icc 1 0, tildePqStirlingSecond (1 / 2 : ℝ) (1 / 4) 0 k * (1 : ℝ) ^ k := by
  rw [pqTouchard_zero_deg (p := (1 / 2 : ℝ)) (q := 1 / 4) (x := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 1]
  norm_num

private lemma stirling_half_quarter_eval :
    genPqStirlingTwoBaseReal (1 / 2 : ℝ) (3 / 4) (1 / 2) (1 / 4) (1 / 16) 3 1 = 21 / 64 ∧
    genPqStirlingTwoBaseReal (1 / 2 : ℝ) (3 / 4) (1 / 2) (1 / 4) (1 / 16) 3 2 = 21 / 1024 ∧
    genPqStirlingReal (1 / 2 : ℝ) (3 / 4) (1 / 2) (1 / 16) 3 1 =
      (9 / 7 : ℝ) * ((1 / 2 : ℝ) ^ (3 / 2 : ℝ) - 1 / 64) ∧
    genPqStirlingReal (1 / 2 : ℝ) (3 / 4) (1 / 2) (1 / 16) 3 2 = 33 / 1024 := by
  have h16 : (1 / 16 : ℝ) ^ (3 / 2 : ℝ) = 1 / 64 := by
    rw [show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ (2 : ℕ) by norm_num,
      ← Real.rpow_natCast (1 / 4 : ℝ) 2, ← Real.rpow_mul (by norm_num)]; norm_num
  have hr4 : (1 / 4 : ℝ) ^ (3 / 2 : ℝ) = 1 / 8 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num,
      ← Real.rpow_natCast (1 / 2 : ℝ) 2, ← Real.rpow_mul (by norm_num)]; norm_num
  have h21 : ∀ p₁ : ℝ, p₁ ≠ 1 / 16 →
      genPqStirlingTwoBaseReal (1 / 2 : ℝ) (3 / 4) (1 / 2) p₁ (1 / 16) 2 1 = 3 / 4 := by
    intro p₁ hp₁
    rw [genPqStirlingTwoBaseReal_succ_succ, genPqStirlingTwoBaseReal_succ_zero,
      genPqStirlingTwoBaseReal_self, show Nat.choose 1 2 = 0 by decide, pow_zero, mul_zero,
      zero_add, Nat.cast_zero, Nat.cast_one, show (1 / 2 : ℝ) * (1 - (0 + 1)) + (0 + 1) = 1 by
        norm_num, QCalculus.pqNumber_one hp₁, mul_one, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [genPqStirlingTwoBaseReal_succ_succ, genPqStirlingTwoBaseReal_succ_zero,
      h21 _ (by norm_num), QCalculus.pqNumber_def]; norm_num [hr4, h16]
  · rw [genPqStirlingTwoBaseReal_succ_succ, h21 _ (by norm_num), genPqStirlingTwoBaseReal_self,
      QCalculus.pqNumber_def]; norm_num [h16]
  · rw [genPqStirlingReal_def, genPqStirlingTwoBaseReal_succ_succ,
      genPqStirlingTwoBaseReal_succ_zero, h21 _ (by norm_num), QCalculus.pqNumber_def]
    norm_num [h16]; ring
  · rw [genPqStirlingReal_def, genPqStirlingTwoBaseReal_succ_succ, h21 _ (by norm_num),
      genPqStirlingTwoBaseReal_self, QCalculus.pqNumber_def]; norm_num [h16]

/-- Discrepancy 1 (Proposition 3.11 Eq. (46) / Sec. 3 (3.14)): at
$(p, q, m, n, x) = (1 / 2, 1 / 4, 2, 3, 1)$, Oussi's single-base generalized Stirling coefficient
fails on $f = \mathrm{id}$. -/
theorem discrepancy_prop311_eq313_counterexample :
    ((rpowMulPqDeriv (1 / 2 : ℝ) (1 / 4) 2)^[3] id) 1 ≠
      (1 : ℝ) ^ ((3 : ℝ) * (2 - 1)) * ∑ k ∈ Finset.range 4,
        genPqStirlingReal ((2 - 1) / 2) (QCalculus.pqNumber (1 / 2 : ℝ) (1 / 4) 2) (1 / 2)
          ((1 / 4 : ℝ) ^ (2 : ℝ)) 3 k * (1 : ℝ) ^ k *
            ((QCalculus.fibScale (1 / 2 : ℝ))^[3 - k]
              ((QCalculus.pqDeriv (1 / 2 : ℝ) (1 / 4))^[k] id)) 1 := by
  have h1 : QCalculus.pqDeriv (1 / 2 : ℝ) (1 / 4) id = fun _ ↦ 1 :=
    funext (QCalculus.pqDeriv_id (by norm_num))
  have h0 : QCalculus.pqDeriv (1 / 2 : ℝ) (1 / 4) (fun _ ↦ (1 : ℝ)) = fun _ ↦ 0 :=
    funext (QCalculus.pqDeriv_const _ _ _)
  rw [rpowMulPqDeriv_iter_apply (by norm_num) (by norm_num) (by norm_num) (by norm_num) 3 id
      (by norm_num), show (2 - 1 : ℝ) / 2 = 1 / 2 by norm_num,
    show QCalculus.pqNumber (1 / 2 : ℝ) (1 / 4) 2 = 3 / 4 by rw [QCalculus.pqNumber_def]; norm_num,
    show (1 / 2 : ℝ) ^ (2 : ℝ) = 1 / 4 by norm_num,
    show (1 / 4 : ℝ) ^ (2 : ℝ) = 1 / 16 by norm_num]
  simp only [Real.one_rpow, one_mul, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, one_pow, mul_one, QCalculus.fibScale_iter_apply,
    genPqStirlingTwoBaseReal_succ_zero, genPqStirlingReal_succ_zero, zero_mul,
    Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h0, QCalculus.pqDeriv_const,
    stirling_half_quarter_eval.1, stirling_half_quarter_eval.2.2.1]
  intro heq
  have hr : (1 / 2 : ℝ) ^ (3 / 2 : ℝ) = 13 / 48 := by linarith
  have hsq := congr_arg (fun t : ℝ ↦ t ^ 2) hr
  rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)] at hsq
  norm_num at hsq

/-- Discrepancy 1 (Theorem 3.13 Eq. (47) / Sec. 3 (3.15)): at
$(p, q, m, n, x) = (1 / 2, 1 / 4, 2, 3, 1)$, Oussi's single-base generalized Bell formula
fails. -/
theorem discrepancy_thm313_eq314_counterexample :
    pqTouchard (1 / 2 : ℝ) (1 / 4) 2 3 1 ≠
      (1 : ℝ) ^ ((3 : ℝ) * (2 - 1)) * tildeGenPqBellPolyReal ((2 - 1) / 2)
        (QCalculus.pqNumber (1 / 2 : ℝ) (1 / 4) 2) (1 / 2) ((1 / 4 : ℝ) ^ (2 : ℝ)) 3 1 := by
  rw [pqTouchard_eq_rpow_mul_tildeGenPqBellPoly (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) 3 (by norm_num) (by norm_num),
    tildeGenPqBellPolyReal_def, tildeGenPqBellPolyTwoBaseReal_def,
    tildeGenPqBellPolyTwoBaseReal_def, show (2 - 1 : ℝ) / 2 = 1 / 2 by norm_num,
    show QCalculus.pqNumber (1 / 2 : ℝ) (1 / 4) 2 = 3 / 4 by rw [QCalculus.pqNumber_def]; norm_num,
    show (1 / 2 : ℝ) ^ (2 : ℝ) = 1 / 4 by norm_num,
    show (1 / 4 : ℝ) ^ (2 : ℝ) = 1 / 16 by norm_num]
  simp only [Real.one_rpow, one_mul, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, one_pow, mul_one, tildeGenPqStirlingTwoBaseReal_def,
    genPqStirlingTwoBaseReal_succ_zero, genPqStirlingTwoBaseReal_self,
    stirling_half_quarter_eval.1, stirling_half_quarter_eval.2.1, ← genPqStirlingReal_def,
    stirling_half_quarter_eval.2.2.1, stirling_half_quarter_eval.2.2.2]
  intro heq; norm_num [Nat.choose] at heq
  have hr : (1 / 2 : ℝ) ^ (3 / 2 : ℝ) = 409 / 1536 := by linarith
  have hsq := congr_arg (fun t : ℝ ↦ t ^ 2) hr
  rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)] at hsq
  norm_num at hsq

/-- Discrepancy 3 (Proposition 3.14 Eq. (48) / Sec. 3 (3.16)): at
$(p, q, m, n, x) = (1 / 2, 1 / 4, 0, 1, 1)$ and $(1 / 2, 1 / 4, 1, 1, 1)$, Oussi's recurrence
missing $p^n$ fails. -/
theorem discrepancy_prop314_eq315_counterexample :
    pqTouchard (1 / 2 : ℝ) (1 / 4) 0 2 1 ≠ (1 : ℝ) ^ (0 : ℝ) *
      (QCalculus.fibScale (1 / 2 : ℝ) (pqTouchard (1 / 2 : ℝ) (1 / 4) 0 1) 1 +
        QCalculus.pqExpBig (1 / 2 : ℝ) (1 / 4) (-((1 / 2 : ℝ) ^ 2 * 1)) *
          QCalculus.pqExpLittle (1 / 2 : ℝ) (1 / 4) ((1 / 2 : ℝ) ^ 1 * (1 / 4) * 1) *
            QCalculus.pqDeriv (1 / 2 : ℝ) (1 / 4) (pqTouchard (1 / 2 : ℝ) (1 / 4) 0 1) 1) ∧
    pqTouchard (1 / 2 : ℝ) (1 / 4) 1 2 1 ≠ (1 : ℝ) ^ (1 : ℝ) *
      (QCalculus.fibScale (1 / 2 : ℝ) (pqTouchard (1 / 2 : ℝ) (1 / 4) 1 1) 1 +
        QCalculus.pqExpBig (1 / 2 : ℝ) (1 / 4) (-((1 / 2 : ℝ) ^ 2 * 1)) *
          QCalculus.pqExpLittle (1 / 2 : ℝ) (1 / 4) ((1 / 2 : ℝ) ^ 1 * (1 / 4) * 1) *
            QCalculus.pqDeriv (1 / 2 : ℝ) (1 / 4) (pqTouchard (1 / 2 : ℝ) (1 / 4) 1 1) 1) := by
  have hp : (0 : ℝ) < 1 / 2 := by norm_num
  have hq : (0 : ℝ) < 1 / 4 := by norm_num
  have hpq : (1 / 2 : ℝ) ≠ 1 / 4 := by norm_num
  have hbd : ∀ t : ℝ, 0 < t → t < 2 →
      max 1 ((1 / 2 : ℝ) ^ 1) * |(1 / 2 - 1 / 4 : ℝ) * t| < max (1 / 2 : ℝ) (1 / 4) := by
    intro t ht0 ht2
    rw [max_eq_left (by norm_num), max_eq_left (by norm_num), one_mul,
      show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by ring, abs_mul, abs_of_pos (by norm_num),
      abs_of_pos ht0]; linarith
  constructor
  · have hc : ∀ t : ℝ, 0 < t → t < 2 → pqTouchard (1 / 2 : ℝ) (1 / 4) 0 1 t = 1 :=
      fun t ht0 ht2 ↦ by rw [pqTouchard_order_zero hp hq hpq 1 (hbd t ht0 ht2)]; norm_num
    have hd :
        QCalculus.pqDeriv (1 / 2 : ℝ) (1 / 4) (pqTouchard (1 / 2 : ℝ) (1 / 4) 0 1) 1 = 0 := by
      rw [QCalculus.pqDeriv_of_ne_zero one_ne_zero, hc _ (by norm_num) (by norm_num),
        hc _ (by norm_num) (by norm_num), sub_self, zero_div]
    rw [pqTouchard_order_zero hp hq hpq 2 (by norm_num), QCalculus.fibScale_apply,
      hc _ (by norm_num) (by norm_num), hd]; norm_num
  · have hlhs : pqTouchard (1 / 2 : ℝ) (1 / 4) 1 2 1 = 9 / 8 := by
      rw [pqTouchard_order_one (x := 1) hp hq hpq 2 (by norm_num), tildePqBellPoly_def]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, one_pow,
        mul_one, tildePqStirlingSecond_def, pqStirlingSecond_succ_zero, pqStirlingSecond_self]
      rw [pqStirlingSecond_succ_succ, pqStirlingSecond_succ_zero, pqStirlingSecond_self]; norm_num
    have hid : ∀ t : ℝ, 0 < t → t < 2 → pqTouchard (1 / 2 : ℝ) (1 / 4) 1 1 t = t :=
      fun t ht0 ht2 ↦ by
        rw [pqTouchard_order_one (x := t) hp hq hpq 1 (hbd t ht0 ht2), tildePqBellPoly_def]
        simp [Finset.sum_range_succ, tildePqStirlingSecond_def]
    have hd :
        QCalculus.pqDeriv (1 / 2 : ℝ) (1 / 4) (pqTouchard (1 / 2 : ℝ) (1 / 4) 1 1) 1 = 1 := by
      rw [QCalculus.pqDeriv_of_ne_zero one_ne_zero, hid _ (by norm_num) (by norm_num),
        hid _ (by norm_num) (by norm_num)]; norm_num
    have hsucc := pqTouchard_succ (x := 1) hp hq hpq 1 1 (by norm_num) (by norm_num)
    rw [hlhs, QCalculus.fibScale_apply, hid _ (by norm_num) (by norm_num), hd] at hsucc ⊢
    simp only [Real.one_rpow, one_mul] at hsucc ⊢; norm_num at hsucc ⊢; linarith

end ErrataCounterexamples

end Papers.arxiv_2106_12935
