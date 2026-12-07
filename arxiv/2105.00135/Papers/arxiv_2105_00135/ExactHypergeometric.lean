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

public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2105_00135.Basic

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import Papers.arxiv_2105_00135.HypergeometricIdentities
import Papers.arxiv_2105_00135.LagrangeSeries

/-!
# Generalized Hypergeometric Closed Form for $x_m$ and Specialization to $m = 2$

This module formalizes the second half of Section 4 of Aaron Hendrickson and Claude F. Leibovici,
*Exact and approximate solutions to the minimum of $1+x+\cdots+x^{2n}$* (`arXiv:2105.00135v4`),
under standard Lean axioms:

1. **Hypergeometric parameters and prefactors** (`hypergeomUpperParam`, `hypergeomLowerParam`,
   `hypergeomPrefactor`): for $m \in \mathbb{N}$ and $k \in \{1, \dots, m\}$, the upper parameter
   tuple $\bigl(1, \{\frac{k}{m} + \frac{\ell - 1}{m + 1}\}_{\ell=0}^m\bigr)$, lower parameter tuple
   $\bigl(\frac{m + k}{m}, \{\frac{k + \ell}{m}\}_{\ell=0}^{m-1}\bigr)$, and Gamma-power
   prefactor.
2. **Convergence and Theorem 2** (`ascPochhammer_eval_mul_nat`,
   `summable_generalizedCoeff_minimizer`, `minimizer_eq_sum_hypergeometric`): splitting the
   Lagrange inversion series `minimizer_eq_tsum_lagrangeSeriesTerm` along residue classes
   $n = m j + (k - 1)$ for $k = 1, \dots, m$ and applying the Pochhammer step-splitting
   multiplication identity `ascPochhammer_eval_mul_nat` proves
   $$x_m = \sum_{k=1}^m \frac{(-m)^{k-2}}{(1 + m)^{\frac{m k + k}{m} - 1}}
     \frac{\Gamma\left(\frac{m k + k}{m} - 1\right)}{\Gamma\left(\frac{m + k}{m}\right)\Gamma(k)}
     \,{}_{m+2}F_{m+1}\!\left(\begin{matrix}
       1, \{\frac{k}{m} + \frac{\ell - 1}{m + 1}\}_{\ell=0}^m \\
       \frac{m + k}{m}, \{\frac{k + \ell}{m}\}_{\ell=0}^{m-1}
     \end{matrix}; 1\right)$$
   for every positive even integer $m$.
3. **Specialization to $m = 2$** (`minimizer_two_hypergeom_form`,
   `minimizer_two_via_hypergeometric`): specializing Theorem 2 to $m = 2$ and applying the
   ${}_3F_2(1, \beta, \gamma; 2, \varepsilon; 1)$ reduction and Gauss summation evaluations from
   `Papers.arxiv_2105_00135.HypergeometricIdentities` recovers $x_2 = -1/2$ directly from
   Theorem 2.

## Main declarations

* `Papers.arxiv_2105_00135.hypergeomUpperParam`,
  `Papers.arxiv_2105_00135.hypergeomLowerParam`,
  `Papers.arxiv_2105_00135.hypergeomPrefactor`: parameters and prefactor of the $k$-th
  hypergeometric summand.
* `Papers.arxiv_2105_00135.ascPochhammer_eval_mul_nat`: Pochhammer step-splitting multiplication
  identity $(\alpha)_{rn} = r^{rn} \prod_{j=0}^{r-1} \left(\frac{\alpha + j}{r}\right)_n$.
* `Papers.arxiv_2105_00135.summable_generalizedCoeff_minimizer`: summability of each
  ${}_{m+2}F_{m+1}(\dots; 1)$ series for $m \ge 2$ and $1 \le k \le m$.
* `Papers.arxiv_2105_00135.minimizer_eq_sum_hypergeometric`: closed-form sum of $m$
  generalized hypergeometric functions for $x_m$ (Theorem 2).
* `Papers.arxiv_2105_00135.minimizer_two_hypergeom_form`,
  `Papers.arxiv_2105_00135.minimizer_two_via_hypergeometric`: verification of $x_2 = -1/2$
  directly from Theorem 2.

## Source correspondence

* `hendrickson_leibovici_manuscript.tex` (`arXiv:2105.00135v4`):
  * Section 4 (``, Pochhammer multiplication identity):
    `ascPochhammer_eval_mul_nat`.
  * Theorem 2 (``): `hypergeomUpperParam`, `hypergeomLowerParam`,
    `hypergeomPrefactor`, `summable_generalizedCoeff_minimizer`, `minimizer_eq_sum_hypergeometric`.
  * Section 4 (``, $m = 2$ specialization):
    `minimizer_two_hypergeom_form`, `minimizer_two_via_hypergeometric`.

## Formalization notes

* None.
-/

public section

namespace Papers.arxiv_2105_00135

/-- Upper parameter vector $\bigl(1, \{\frac{k}{m} + \frac{\ell - 1}{m + 1}\}_{\ell=0}^m\bigr)$
of the $k$-th hypergeometric function in Theorem 2 (`thm:xm_closed_form`). -/
@[expose]
noncomputable def hypergeomUpperParam (m k : ℕ) : Fin (m + 2) → ℝ :=
  Fin.cases 1 fun l : Fin (m + 1) ↦ (k : ℝ) / m + ((l : ℝ) - 1) / (m + 1)

theorem hypergeomUpperParam_def (m k : ℕ) :
    hypergeomUpperParam m k =
      Fin.cases 1 fun l : Fin (m + 1) ↦ (k : ℝ) / m + ((l : ℝ) - 1) / (m + 1) :=
  rfl

@[simp]
theorem hypergeomUpperParam_zero (m k : ℕ) :
    hypergeomUpperParam m k 0 = 1 :=
  rfl

@[simp]
theorem hypergeomUpperParam_succ (m k : ℕ) (l : Fin (m + 1)) :
    hypergeomUpperParam m k l.succ = (k : ℝ) / m + ((l : ℝ) - 1) / (m + 1) :=
  rfl

/-- Lower parameter vector $\bigl(\frac{m + k}{m}, \{\frac{k + \ell}{m}\}_{\ell=0}^{m-1}\bigr)$
of the $k$-th hypergeometric function in Theorem 2 (`thm:xm_closed_form`). -/
@[expose]
noncomputable def hypergeomLowerParam (m k : ℕ) : Fin (m + 1) → ℝ :=
  Fin.cases (((m : ℝ) + k) / m) fun l : Fin m ↦ ((k : ℝ) + l) / m

theorem hypergeomLowerParam_def (m k : ℕ) :
    hypergeomLowerParam m k =
      Fin.cases (((m : ℝ) + k) / m) fun l : Fin m ↦ ((k : ℝ) + l) / m :=
  rfl

@[simp]
theorem hypergeomLowerParam_zero (m k : ℕ) :
    hypergeomLowerParam m k 0 = ((m : ℝ) + k) / m :=
  rfl

@[simp]
theorem hypergeomLowerParam_succ (m k : ℕ) (l : Fin m) :
    hypergeomLowerParam m k l.succ = ((k : ℝ) + l) / m :=
  rfl

/-- Prefactor $\frac{(-m)^{k-2}}{(1 + m)^{\frac{mk+k}{m}-1}}
\frac{\Gamma(\frac{mk+k}{m}-1)}{\Gamma(\frac{m+k}{m})\Gamma(k)}$ of the $k$-th summand in
Theorem 2 (`thm:xm_closed_form`). -/
@[expose]
noncomputable def hypergeomPrefactor (m k : ℕ) : ℝ :=
  ((-(m : ℝ)) ^ ((k : ℤ) - 2) / (1 + (m : ℝ)) ^ (((m : ℝ) * k + k) / m - 1)) *
    (Real.Gamma (((m : ℝ) * k + k) / m - 1) /
      (Real.Gamma (((m : ℝ) + k) / m) * Real.Gamma (k : ℝ)))

theorem hypergeomPrefactor_def (m k : ℕ) :
    hypergeomPrefactor m k =
      ((-(m : ℝ)) ^ ((k : ℤ) - 2) / (1 + (m : ℝ)) ^ (((m : ℝ) * k + k) / m - 1)) *
        (Real.Gamma (((m : ℝ) * k + k) / m - 1) /
          (Real.Gamma (((m : ℝ) + k) / m) * Real.Gamma (k : ℝ))) :=
  rfl

private lemma ascPochhammer_eval_pos {a : ℝ} (ha : 0 < a) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by positivity)

private lemma ascPochhammer_eval_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (n : ℕ) :
    (ascPochhammer ℝ n).eval a ≤ (ascPochhammer ℝ n).eval b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    have ha_nn : 0 ≤ a + (n : ℝ) := by positivity
    exact mul_le_mul ih (by linarith) ha_nn (ascPochhammer_eval_pos (ha.trans_le hab) n).le

private lemma hypergeomUpperParam_pos {m : ℕ} (hm2 : 2 ≤ m) {k : ℕ} (hk : k ∈ Finset.Icc 1 m)
    (i : Fin (m + 2)) : 0 < hypergeomUpperParam m k i := by
  rw [Finset.mem_Icc] at hk
  refine Fin.cases (by norm_num) (fun l ↦ ?_) i
  rw [hypergeomUpperParam_succ]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk.1
  have hl_nn : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg _
  rw [div_add_div _ _ hm_pos.ne' hm1_pos.ne', div_pos_iff]
  left
  refine ⟨?_, mul_pos hm_pos hm1_pos⟩
  nlinarith

private lemma hypergeomLowerParam_pos {m : ℕ} (hm2 : 2 ≤ m) {k : ℕ} (hk : k ∈ Finset.Icc 1 m)
    (i : Fin (m + 1)) : 0 < hypergeomLowerParam m k i := by
  rw [Finset.mem_Icc] at hk
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  refine Fin.cases ?_ (fun l ↦ ?_) i
  · rw [hypergeomLowerParam_zero]
    positivity
  · rw [hypergeomLowerParam_succ]
    positivity

private lemma generalizedCoeff_minimizer_nonneg {m : ℕ} (hm2 : 2 ≤ m) {k : ℕ}
    (hk : k ∈ Finset.Icc 1 m) (j : ℕ) :
    0 ≤ Hypergeometric.generalizedCoeff
      (hypergeomUpperParam m k) (hypergeomLowerParam m k) 1 j := by
  rw [Hypergeometric.generalizedCoeff_def, one_pow, mul_one]
  refine div_nonneg ?_ ?_
  · exact Finset.prod_nonneg fun i _ ↦
      (ascPochhammer_eval_pos (hypergeomUpperParam_pos hm2 hk i) j).le
  · refine mul_nonneg (Nat.cast_nonneg _) ?_
    exact Finset.prod_nonneg fun i _ ↦
      (ascPochhammer_eval_pos (hypergeomLowerParam_pos hm2 hk i) j).le

private lemma generalizedCoeff_minimizer_le_head_ratio {m : ℕ} (hm2 : 2 ≤ m) {k : ℕ}
    (hk : k ∈ Finset.Icc 1 m) (j : ℕ) :
    Hypergeometric.generalizedCoeff (hypergeomUpperParam m k) (hypergeomLowerParam m k) 1 j ≤
      (ascPochhammer ℝ j).eval (hypergeomUpperParam m k (Fin.succ 0)) /
        (ascPochhammer ℝ j).eval (hypergeomLowerParam m k 0) := by
  rw [Hypergeometric.generalizedCoeff_def, one_pow, mul_one,
    Fin.prod_univ_succ, hypergeomUpperParam_zero, ascPochhammer_eval_one,
    Fin.prod_univ_succ, Fin.prod_univ_succ]
  have hjf_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hv0_pos : 0 < (ascPochhammer ℝ j).eval (hypergeomLowerParam m k 0) :=
    ascPochhammer_eval_pos (hypergeomLowerParam_pos hm2 hk 0) j
  have hprod_den_pos :
      0 < ∏ l : Fin m, (ascPochhammer ℝ j).eval (hypergeomLowerParam m k l.succ) :=
    Finset.prod_pos fun l _ ↦ ascPochhammer_eval_pos (hypergeomLowerParam_pos hm2 hk l.succ) j
  have hcancel :
      ((j.factorial : ℝ) * ((ascPochhammer ℝ j).eval (hypergeomUpperParam m k (Fin.succ 0)) *
        ∏ l : Fin m, (ascPochhammer ℝ j).eval (hypergeomUpperParam m k l.succ.succ))) /
      ((j.factorial : ℝ) * ((ascPochhammer ℝ j).eval (hypergeomLowerParam m k 0) *
        ∏ l : Fin m, (ascPochhammer ℝ j).eval (hypergeomLowerParam m k l.succ))) =
      ((ascPochhammer ℝ j).eval (hypergeomUpperParam m k (Fin.succ 0)) /
        (ascPochhammer ℝ j).eval (hypergeomLowerParam m k 0)) *
      ((∏ l : Fin m, (ascPochhammer ℝ j).eval (hypergeomUpperParam m k l.succ.succ)) /
        (∏ l : Fin m, (ascPochhammer ℝ j).eval (hypergeomLowerParam m k l.succ))) := by
    field_simp
  rw [hcancel]
  have htail_le_one :
      (∏ l : Fin m, (ascPochhammer ℝ j).eval (hypergeomUpperParam m k l.succ.succ)) /
        (∏ l : Fin m, (ascPochhammer ℝ j).eval (hypergeomLowerParam m k l.succ)) ≤ 1 := by
    rw [div_le_one hprod_den_pos]
    have hpt : ∀ l : Fin m,
        (ascPochhammer ℝ j).eval (hypergeomUpperParam m k l.succ.succ) ≤
          (ascPochhammer ℝ j).eval (hypergeomLowerParam m k l.succ) := by
      intro l
      refine ascPochhammer_eval_mono (hypergeomUpperParam_pos hm2 hk l.succ.succ) ?_ j
      rw [hypergeomUpperParam_succ, hypergeomLowerParam_succ]
      simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hl_nn : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg _
      have hdiv : ((l : ℝ) + 1 - 1) / ((m : ℝ) + 1) ≤ (l : ℝ) / (m : ℝ) := by
        have hsub : (l : ℝ) + 1 - 1 = (l : ℝ) := by ring
        rw [hsub, div_le_div_iff₀ hm1_pos hm_pos]
        nlinarith
      linarith [add_div (k : ℝ) (l : ℝ) (m : ℝ)]
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hpt a) ih
        (Finset.prod_nonneg fun l _ ↦
          (ascPochhammer_eval_pos (hypergeomUpperParam_pos hm2 hk l.succ.succ) j).le)
        (ascPochhammer_eval_pos (hypergeomLowerParam_pos hm2 hk a.succ) j).le
  have hhead_nn :
      0 ≤ (ascPochhammer ℝ j).eval (hypergeomUpperParam m k (Fin.succ 0)) /
        (ascPochhammer ℝ j).eval (hypergeomLowerParam m k 0) :=
    div_nonneg (ascPochhammer_eval_pos (hypergeomUpperParam_pos hm2 hk (Fin.succ 0)) j).le
      hv0_pos.le
  simpa only [mul_one] using mul_le_mul_of_nonneg_left htail_le_one hhead_nn

private lemma gamma_add_nat_eq_mul_ascPochhammer {a : ℝ} (ha : 0 < a) (N : ℕ) :
    Real.Gamma (a + (N : ℝ)) = Real.Gamma a * (ascPochhammer ℝ N).eval a := by
  induction N with
  | zero => simp
  | succ N ih =>
    have haN : a + (N : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one haN, ih,
      ascPochhammer_succ_eval]
    ring

/-- Summability of the $k$-th generalized hypergeometric series at unit argument in
Theorem 2 (`thm:xm_closed_form`) for every $m \ge 2$ and $k \in \{1, \dots, m\}$. -/
theorem summable_generalizedCoeff_minimizer {m : ℕ} (hm2 : 2 ≤ m) {k : ℕ}
    (hk : k ∈ Finset.Icc 1 m) :
    Summable
      (Hypergeometric.generalizedCoeff (hypergeomUpperParam m k) (hypergeomLowerParam m k) 1) := by
  set a : ℝ := hypergeomUpperParam m k (Fin.succ 0)
  set c : ℝ := hypergeomLowerParam m k 0
  have ha : 0 < a := hypergeomUpperParam_pos hm2 hk (Fin.succ 0)
  have hc : 0 < c := hypergeomLowerParam_pos hm2 hk 0
  have habc : a + 1 < c := by
    change hypergeomUpperParam m k (Fin.succ 0) + 1 < hypergeomLowerParam m k 0
    rw [hypergeomUpperParam_succ, hypergeomLowerParam_zero]
    simp only [Fin.val_zero, Nat.cast_zero, zero_sub]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h1 : (-1 : ℝ) / ((m : ℝ) + 1) < 0 := div_neg_of_neg_of_pos (by norm_num) hm1_pos
    have h2 : ((m : ℝ) + (k : ℝ)) / (m : ℝ) = 1 + (k : ℝ) / (m : ℝ) := by
      field_simp
    linarith
  have hgauss := Real.summable_gaussHypergeom_one ha zero_lt_one habc
  have hscale :
      Summable (fun j : ℕ ↦ (ascPochhammer ℝ j).eval a / (ascPochhammer ℝ j).eval c) := by
    have hconst_pos : 0 < Real.Gamma c / Real.Gamma a :=
      div_pos (Real.Gamma_pos_of_pos hc) (Real.Gamma_pos_of_pos ha)
    refine (hgauss.mul_left (Real.Gamma c / Real.Gamma a)).congr fun j ↦ ?_
    have hjf_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hG1 : Real.Gamma (1 + (j : ℝ)) = (j.factorial : ℝ) := by
      rw [add_comm, Real.Gamma_nat_eq_factorial]
    have hGa_ne : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    have hGc_ne : Real.Gamma c ≠ 0 := (Real.Gamma_pos_of_pos hc).ne'
    have hP_ne : (ascPochhammer ℝ j).eval c ≠ 0 := (ascPochhammer_eval_pos hc j).ne'
    rw [gamma_add_nat_eq_mul_ascPochhammer ha j, gamma_add_nat_eq_mul_ascPochhammer hc j, hG1]
    field_simp
  exact Summable.of_nonneg_of_le (generalizedCoeff_minimizer_nonneg hm2 hk)
    (generalizedCoeff_minimizer_le_head_ratio hm2 hk) hscale

private lemma factorial_add_eq_mul_ascPochhammer (a N : ℕ) :
    ((a + N).factorial : ℝ) = (a.factorial : ℝ) * (ascPochhammer ℝ N).eval ((a + 1 : ℕ) : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [← Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul, ih, ascPochhammer_succ_eval]
    push_cast
    ring

private lemma ascPochhammer_eval_add (a b : ℕ) (u : ℝ) :
    (ascPochhammer ℝ (a + b)).eval u =
      (ascPochhammer ℝ a).eval u * (ascPochhammer ℝ b).eval (u + a) := by
  have hcomp : (ascPochhammer ℝ b).comp (Polynomial.X + (a : Polynomial ℝ)) =
      (ascPochhammer ℝ b).comp ((Polynomial.X + (a : Polynomial ℕ)).map (algebraMap ℕ ℝ)) := by
    simp
  rw [← ascPochhammer_mul, Polynomial.eval_mul, hcomp, ascPochhammer_eval_comp]
  simp

private lemma ascPochhammer_eval_eq_prod_fin (k : ℕ) (u : ℝ) :
    (ascPochhammer ℝ k).eval u = ∏ i : Fin k, (u + i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Fin.prod_univ_castSucc]
    simp

/-- Pochhammer multiplication identity (Section 4, p. 5):
$(\alpha)_{rn} = r^{rn} \prod_{j=0}^{r-1} \left(\frac{\alpha + j}{r}\right)_n$ for $r \ne 0$. -/
theorem ascPochhammer_eval_mul_nat {k : ℕ} (hk : k ≠ 0) (m : ℕ) (u : ℝ) :
    (ascPochhammer ℝ (m * k)).eval u =
      (k : ℝ) ^ (m * k) * ∏ i : Fin k, (ascPochhammer ℝ m).eval ((u + i) / k) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  induction m with
  | zero => simp
  | succ m ih =>
    have htail : (k : ℝ) ^ k * ∏ i : Fin k, ((u + i) / k + m) =
        (ascPochhammer ℝ k).eval (u + (m * k : ℕ)) := by
      rw [ascPochhammer_eval_eq_prod_fin,
        show (k : ℝ) ^ k = ∏ _ : Fin k, (k : ℝ) by simp, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      field_simp [hk0]
      push_cast
      ring
    calc (ascPochhammer ℝ ((m + 1) * k)).eval u
        = (ascPochhammer ℝ (m * k)).eval u * (ascPochhammer ℝ k).eval (u + (m * k : ℕ)) := by
          rw [Nat.succ_mul, ascPochhammer_eval_add]
      _ = ((k : ℝ) ^ (m * k) * ∏ i : Fin k, (ascPochhammer ℝ m).eval ((u + i) / k)) *
            ((k : ℝ) ^ k * ∏ i : Fin k, ((u + i) / k + m)) := by rw [ih, htail]
      _ = (k : ℝ) ^ ((m + 1) * k) *
            ∏ i : Fin k, (ascPochhammer ℝ (m + 1)).eval ((u + i) / k) := by
          simp_rw [ascPochhammer_succ_eval, Finset.prod_mul_distrib, Nat.succ_mul, pow_add]
          ring

private lemma lagrangeSeriesTerm_residue_eq {m : ℕ} (hm : Even m) (hm0 : 0 < m)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 m) (j : ℕ) :
    lagrangeSeriesTerm m (m * j + (k - 1)) =
      hypergeomPrefactor m k *
        Hypergeometric.generalizedCoeff
          (hypergeomUpperParam m k) (hypergeomLowerParam m k) 1 j := by
  have hm2 : 2 ≤ m := two_le_of_even_of_pos hm hm0
  rw [Finset.mem_Icc] at hk
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have h1m_pos : (0 : ℝ) < 1 + (m : ℝ) := by positivity
  have h1m_ne : 1 + (m : ℝ) ≠ 0 := h1m_pos.ne'
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_sub_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk.1, Nat.cast_one]
  set aNum : ℝ := ((m : ℝ) * k + k) / m - 1
  set aDen : ℝ := ((m : ℝ) + k) / m
  have haNum_pos : 0 < aNum := by
    dsimp [aNum]
    rw [sub_pos, lt_div_iff₀ hm_pos]
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk.1
    nlinarith
  have haDen_pos : 0 < aDen := by
    dsimp [aDen]
    positivity
  have hnum_arg :
      ((m : ℝ) * ((m * j + (k - 1) : ℕ) : ℝ) + ((m * j + (k - 1) : ℕ) : ℝ) + 1) / m =
        aNum + (((m + 1) * j : ℕ) : ℝ) := by
    dsimp [aNum]
    push_cast
    rw [hk_sub_cast]
    field_simp
    ring
  have hden_arg :
      ((m : ℝ) + ((m * j + (k - 1) : ℕ) : ℝ) + 1) / m = aDen + (j : ℝ) := by
    dsimp [aDen]
    push_cast
    rw [hk_sub_cast]
    field_simp
    ring
  have hgamma_num :
      Real.Gamma (((m : ℝ) * ((m * j + (k - 1) : ℕ) : ℝ) +
          ((m * j + (k - 1) : ℕ) : ℝ) + 1) / m) =
        Real.Gamma aNum * (((m : ℝ) + 1) ^ (j * (m + 1)) *
          ∏ l : Fin (m + 1), (ascPochhammer ℝ j).eval (hypergeomUpperParam m k l.succ)) := by
    rw [hnum_arg, gamma_add_nat_eq_mul_ascPochhammer haNum_pos ((m + 1) * j),
      mul_comm (m + 1) j,
      ascPochhammer_eval_mul_nat (k := m + 1) (by omega) j aNum]
    push_cast
    congr 2
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    rw [hypergeomUpperParam_succ]
    congr 1
    dsimp [aNum]
    field_simp
    ring
  have hgamma_den :
      Real.Gamma (((m : ℝ) + ((m * j + (k - 1) : ℕ) : ℝ) + 1) / m) =
        Real.Gamma aDen * (ascPochhammer ℝ j).eval (hypergeomLowerParam m k 0) := by
    rw [hden_arg, gamma_add_nat_eq_mul_ascPochhammer haDen_pos j, hypergeomLowerParam_zero]
  have hfac_eq :
      (((m * j + (k - 1)).factorial : ℕ) : ℝ) =
        Real.Gamma (k : ℝ) * ((m : ℝ) ^ (j * m) *
          ∏ l : Fin m, (ascPochhammer ℝ j).eval (hypergeomLowerParam m k l.succ)) := by
    have hcomm : m * j + (k - 1) = (k - 1) + m * j := Nat.add_comm _ _
    have hk1_eq : ((k - 1) + 1 : ℕ) = k := Nat.sub_add_cancel hk.1
    have hgamma_k : (((k - 1).factorial : ℕ) : ℝ) = Real.Gamma (k : ℝ) := by
      have hg := Real.Gamma_nat_eq_factorial (k - 1)
      rw [← Nat.cast_add_one, hk1_eq] at hg
      exact hg.symm
    rw [hcomm, factorial_add_eq_mul_ascPochhammer (k - 1) (m * j), hk1_eq, hgamma_k,
      mul_comm m j, ascPochhammer_eval_mul_nat (k := m) hm0.ne' j (k : ℝ)]
    congr 2
  have hpow_split :
      (-(m : ℝ) * (1 + (m : ℝ)) ^ (-((m : ℝ) + 1) / m)) ^ (m * j + (k - 1)) =
        ((m : ℝ) ^ (j * m) * ((1 + (m : ℝ)) ^ (j * (m + 1)))⁻¹) *
          ((-(m : ℝ)) ^ (k - 1) *
            ((1 + (m : ℝ)) ^ (-((m : ℝ) + 1) / m)) ^ (k - 1)) := by
    rw [pow_add, mul_pow, mul_pow]
    have hm_even_pow : (-(m : ℝ)) ^ (m * j) = (m : ℝ) ^ (j * m) := by
      rw [mul_comm m j, (hm.mul_left j).neg_pow]
    have h1m_pow :
        ((1 + (m : ℝ)) ^ (-((m : ℝ) + 1) / m)) ^ (m * j) =
          ((1 + (m : ℝ)) ^ (j * (m + 1)))⁻¹ := by
      rw [← Real.rpow_natCast ((1 + (m : ℝ)) ^ (-((m : ℝ) + 1) / m)) (m * j),
        ← Real.rpow_mul h1m_pos.le]
      have hexp : (-((m : ℝ) + 1) / m) * ((m * j : ℕ) : ℝ) = -((j * (m + 1) : ℕ) : ℝ) := by
        push_cast
        field_simp
      rw [hexp, Real.rpow_neg h1m_pos.le, Real.rpow_natCast]
    rw [hm_even_pow, h1m_pow]
  have hpre_m :
      -(1 / (m : ℝ)) * (-(m : ℝ)) ^ (k - 1) = (-(m : ℝ)) ^ ((k : ℤ) - 2) := by
    have hneg_m_ne : -(m : ℝ) ≠ 0 := neg_ne_zero.mpr hm_ne
    have h1 : -(1 / (m : ℝ)) = (-(m : ℝ)) ^ (-1 : ℤ) := by
      rw [zpow_neg_one]
      field_simp
    have hk_z : (-1 : ℤ) + ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 2 := by
      omega
    rw [h1, ← zpow_natCast (-(m : ℝ)) (k - 1), ← zpow_add₀ hneg_m_ne, hk_z]
  have hpre_1m :
      (1 + (m : ℝ)) ^ (-1 / (m : ℝ)) * ((1 + (m : ℝ)) ^ (-((m : ℝ) + 1) / m)) ^ (k - 1) =
        ((1 + (m : ℝ)) ^ aNum)⁻¹ := by
    rw [← Real.rpow_natCast ((1 + (m : ℝ)) ^ (-((m : ℝ) + 1) / m)) (k - 1),
      ← Real.rpow_mul h1m_pos.le, ← Real.rpow_add h1m_pos]
    have hexp :
        -1 / (m : ℝ) + (-((m : ℝ) + 1) / m) * ((k - 1 : ℕ) : ℝ) = -aNum := by
      dsimp [aNum]
      rw [hk_sub_cast]
      field_simp
      ring
    rw [hexp, Real.rpow_neg h1m_pos.le]
  rw [lagrangeSeriesTerm_def, hgamma_num, hgamma_den, hfac_eq, hpow_split,
    hypergeomPrefactor_def, Hypergeometric.generalizedCoeff_def,
    Fin.prod_univ_succ (f := fun i : Fin (m + 2) ↦
      (ascPochhammer ℝ j).eval (hypergeomUpperParam m k i)),
    hypergeomUpperParam_zero, ascPochhammer_eval_one,
    Fin.prod_univ_succ (f := fun l : Fin (m + 1) ↦
      (ascPochhammer ℝ j).eval (hypergeomLowerParam m k l)),
    one_pow, mul_one]
  have hk_mem : k ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr hk
  have h1m_jm_ne : (1 + (m : ℝ)) ^ (j * (m + 1)) ≠ 0 := pow_ne_zero _ h1m_ne
  have hm_jm_ne : (m : ℝ) ^ (j * m) ≠ 0 := pow_ne_zero _ hm_ne
  have hGden_ne : Real.Gamma aDen ≠ 0 := (Real.Gamma_pos_of_pos haDen_pos).ne'
  have hGk_ne : Real.Gamma (k : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hk_pos).ne'
  have hjf_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hP0_ne : (ascPochhammer ℝ j).eval (hypergeomLowerParam m k 0) ≠ 0 :=
    (ascPochhammer_eval_pos (hypergeomLowerParam_pos hm2 hk_mem 0) j).ne'
  have hPprod_ne :
      (∏ l : Fin m, (ascPochhammer ℝ j).eval (hypergeomLowerParam m k l.succ)) ≠ 0 :=
    (Finset.prod_pos fun l _ ↦
      ascPochhammer_eval_pos (hypergeomLowerParam_pos hm2 hk_mem l.succ) j).ne'
  have h1m_aNum_ne : (1 + (m : ℝ)) ^ aNum ≠ 0 := (Real.rpow_pos_of_pos h1m_pos aNum).ne'
  have h1m_aNum_eq :
      (1 + (m : ℝ)) ^ (((m : ℝ) * k + k) / m - 1) = (1 + (m : ℝ)) ^ aNum := rfl
  have hGnum_eq :
      Real.Gamma (((m : ℝ) * k + k) / m - 1) = Real.Gamma aNum := rfl
  have hGden_eq :
      Real.Gamma (((m : ℝ) + k) / m) = Real.Gamma aDen := rfl
  rw [h1m_aNum_eq, hGnum_eq, hGden_eq, ← hpre_m,
    div_eq_mul_inv (-(1 / (m : ℝ)) * (-(m : ℝ)) ^ (k - 1)), ← hpre_1m]
  field_simp
  ring

private lemma tsum_eq_sum_Icc_tsum_residue {m : ℕ} (hm0 : 0 < m) {f : ℕ → ℝ} (hf : Summable f) :
    ∑' n : ℕ, f n = ∑ k ∈ Finset.Icc 1 m, ∑' j : ℕ, f (m * j + (k - 1)) := by
  let e : Finset.Icc 1 m × ℕ ≃ ℕ :=
    { toFun := fun p ↦ m * p.2 + (p.1.1 - 1)
      invFun := fun n ↦
        (⟨n % m + 1, Finset.mem_Icc.mpr ⟨by omega, Nat.mod_lt n hm0⟩⟩, n / m)
      left_inv := by
        rintro ⟨⟨k, hk⟩, j⟩
        rw [Finset.mem_Icc] at hk
        ext
        · dsimp only
          have hlt : k - 1 < m := by omega
          have hmod : (m * j + (k - 1)) % m = k - 1 := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
          omega
        · dsimp only
          have hlt : k - 1 < m := by omega
          rw [Nat.mul_add_div hm0, Nat.div_eq_of_lt hlt, add_zero]
      right_inv := by
        intro n
        dsimp only
        have h1 : n % m + 1 - 1 = n % m := by omega
        rw [h1]
        exact Nat.div_add_mod n m }
  have hprod : Summable (fun p : Finset.Icc 1 m × ℕ ↦ f (e p)) := e.summable_iff.mpr hf
  rw [← e.tsum_eq f, hprod.tsum_prod, tsum_fintype, ← Finset.sum_coe_sort (Finset.Icc 1 m)]
  simp only [e, Equiv.coe_fn_mk]

/-- **Theorem 2** (`thm:xm_closed_form`): for every positive even integer $m$, the unique
minimizer $x_m$ of $f_m(x) = 1 + x + \cdots + x^m$ equals the finite sum of $m$ generalized
hypergeometric functions ${}_{m+2}F_{m+1}(\dots; 1)$. -/
theorem minimizer_eq_sum_hypergeometric {m : ℕ} (hm : Even m) (hm0 : 0 < m) :
    minimizer hm hm0 =
      ∑ k ∈ Finset.Icc 1 m,
        hypergeomPrefactor m k *
          Hypergeometric.generalized (hypergeomUpperParam m k) (hypergeomLowerParam m k) 1 := by
  rw [minimizer_eq_tsum_lagrangeSeriesTerm hm hm0,
    tsum_eq_sum_Icc_tsum_residue hm0 (summable_lagrangeSeriesTerm hm hm0)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp_rw [lagrangeSeriesTerm_residue_eq hm hm0 hk]
  rw [tsum_mul_left, Hypergeometric.generalized_def]

private lemma hypergeomPrefactor_two_one :
    hypergeomPrefactor 2 1 = -(1 / Real.sqrt 3) := by
  rw [hypergeomPrefactor_def]
  norm_num
  have h3_pos : (0 : ℝ) < 3 := by norm_num
  have hsqrt_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr h3_pos).ne'
  have hrpow3 : (3 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 3 := (Real.sqrt_eq_rpow 3).symm
  have hG32 : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ) := by
    have h := Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0)
    norm_num at h
    exact h
  have hG12_ne : Real.Gamma (1 / 2 : ℝ) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne'
  rw [hrpow3, hG32]
  field_simp

private lemma hypergeomPrefactor_two_two :
    hypergeomPrefactor 2 2 = 1 / 9 := by
  rw [hypergeomPrefactor_def]
  norm_num [Real.Gamma_two]

private lemma hypergeomCoeff_two_one_eq (n : ℕ) :
    Hypergeometric.generalizedCoeff (hypergeomUpperParam 2 1) (hypergeomLowerParam 2 1) 1 n =
      Hypergeometric.generalizedCoeff ![(1 / 6 : ℝ), 5 / 6] ![(3 / 2 : ℝ)] 1 n := by
  have hu1 : hypergeomUpperParam 2 1 1 = 1 / 6 := by
    rw [show (1 : Fin 4) = Fin.succ 0 by decide, hypergeomUpperParam_succ]
    norm_num
  have hu2 : hypergeomUpperParam 2 1 2 = 1 / 2 := by
    rw [show (2 : Fin 4) = Fin.succ 1 by decide, hypergeomUpperParam_succ]
    norm_num
  have hu3 : hypergeomUpperParam 2 1 3 = 5 / 6 := by
    rw [show (3 : Fin 4) = Fin.succ 2 by decide, hypergeomUpperParam_succ]
    norm_num
  have hl1 : hypergeomLowerParam 2 1 1 = 1 / 2 := by
    rw [show (1 : Fin 3) = Fin.succ 0 by decide, hypergeomLowerParam_succ]
    norm_num
  have hl2 : hypergeomLowerParam 2 1 2 = 1 := by
    rw [show (2 : Fin 3) = Fin.succ 1 by decide, hypergeomLowerParam_succ]
    norm_num
  rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
    Fin.prod_univ_four, Fin.prod_univ_three, Fin.prod_univ_two, Fin.prod_univ_one]
  simp only [hypergeomUpperParam_zero, hypergeomLowerParam_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
  rw [hu1, hu2, hu3, hl1, hl2]
  norm_num
  have h1_ne : (ascPochhammer ℝ n).eval (1 : ℝ) ≠ 0 :=
    (ascPochhammer_eval_pos zero_lt_one n).ne'
  have h12_ne : (ascPochhammer ℝ n).eval (1 / 2 : ℝ) ≠ 0 :=
    (ascPochhammer_eval_pos (by norm_num : (0 : ℝ) < 1 / 2) n).ne'
  have h32_ne : (ascPochhammer ℝ n).eval (3 / 2 : ℝ) ≠ 0 :=
    (ascPochhammer_eval_pos (by norm_num : (0 : ℝ) < 3 / 2) n).ne'
  have hnf_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

private lemma hypergeomCoeff_two_two_eq (n : ℕ) :
    Hypergeometric.generalizedCoeff (hypergeomUpperParam 2 2) (hypergeomLowerParam 2 2) 1 n =
      Hypergeometric.generalizedCoeff ![(1 : ℝ), 2 / 3, 4 / 3] ![(2 : ℝ), 3 / 2] 1 n := by
  have hu1 : hypergeomUpperParam 2 2 1 = 2 / 3 := by
    rw [show (1 : Fin 4) = Fin.succ 0 by decide, hypergeomUpperParam_succ]
    norm_num
  have hu2 : hypergeomUpperParam 2 2 2 = 1 := by
    rw [show (2 : Fin 4) = Fin.succ 1 by decide, hypergeomUpperParam_succ]
    norm_num
  have hu3 : hypergeomUpperParam 2 2 3 = 4 / 3 := by
    rw [show (3 : Fin 4) = Fin.succ 2 by decide, hypergeomUpperParam_succ]
    norm_num
  have hl1 : hypergeomLowerParam 2 2 1 = 1 := by
    rw [show (1 : Fin 3) = Fin.succ 0 by decide, hypergeomLowerParam_succ]
    norm_num
  have hl2 : hypergeomLowerParam 2 2 2 = 3 / 2 := by
    rw [show (2 : Fin 3) = Fin.succ 1 by decide, hypergeomLowerParam_succ]
    norm_num
  rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
    Fin.prod_univ_four, Fin.prod_univ_three, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [hypergeomUpperParam_zero, hypergeomLowerParam_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, one_pow, mul_one]
  rw [hu1, hu2, hu3, hl1, hl2]
  norm_num
  have h1_ne : (ascPochhammer ℝ n).eval (1 : ℝ) ≠ 0 :=
    (ascPochhammer_eval_pos zero_lt_one n).ne'
  have h2_ne : (ascPochhammer ℝ n).eval (2 : ℝ) ≠ 0 :=
    (ascPochhammer_eval_pos (by norm_num : (0 : ℝ) < 2) n).ne'
  have h32_ne : (ascPochhammer ℝ n).eval (3 / 2 : ℝ) ≠ 0 :=
    (ascPochhammer_eval_pos (by norm_num : (0 : ℝ) < 3 / 2) n).ne'
  have hnf_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

private lemma hypergeom_two_one_eq :
    Hypergeometric.generalized (hypergeomUpperParam 2 1) (hypergeomLowerParam 2 1) 1 =
      Hypergeometric.generalized ![(1 / 6 : ℝ), 5 / 6] ![(3 / 2 : ℝ)] 1 := by
  rw [Hypergeometric.generalized_def, Hypergeometric.generalized_def]
  exact tsum_congr hypergeomCoeff_two_one_eq

private lemma hypergeom_two_two_eq :
    Hypergeometric.generalized (hypergeomUpperParam 2 2) (hypergeomLowerParam 2 2) 1 =
      Hypergeometric.generalized ![(1 : ℝ), 2 / 3, 4 / 3] ![(2 : ℝ), 3 / 2] 1 := by
  rw [Hypergeometric.generalized_def, Hypergeometric.generalized_def]
  exact tsum_congr hypergeomCoeff_two_two_eq

/-- Hypergeometric representation of $x_2$ obtained by specializing Theorem 2 (`thm:xm_closed_form`)
to $m = 2$. -/
theorem minimizer_two_hypergeom_form :
    minimizer even_two zero_lt_two =
      (1 / 9 : ℝ) * Hypergeometric.generalized ![1, 2 / 3, 4 / 3] ![2, 3 / 2] 1 -
        (1 / Real.sqrt 3) * Hypergeometric.generalized ![1 / 6, 5 / 6] ![3 / 2] 1 := by
  rw [minimizer_eq_sum_hypergeometric even_two zero_lt_two,
    show Finset.Icc 1 2 = {1, 2} by decide,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
    hypergeomPrefactor_two_one, hypergeomPrefactor_two_two,
    hypergeom_two_one_eq, hypergeom_two_two_eq]
  ring

/-- Evaluation $x_2 = -1/2$ deduced directly from Theorem 2 (`minimizer_eq_sum_hypergeometric`),
confirming the closed-form hypergeometric identity at $m = 2$. -/
theorem minimizer_two_via_hypergeometric :
    minimizer even_two zero_lt_two = -1 / 2 := by
  have hsum32 :
      Summable (Hypergeometric.generalizedCoeff ![(1 : ℝ), 2 / 3, 4 / 3] ![(2 : ℝ), 3 / 2] 1) := by
    have h22 := summable_generalizedCoeff_minimizer (by decide : 2 ≤ 2)
      (Finset.mem_Icc.mpr ⟨by decide, by decide⟩ : 2 ∈ Finset.Icc 1 2)
    exact h22.congr hypergeomCoeff_two_two_eq
  have h32 :=
    generalized_3F2_one_eq_2F1 (by norm_num : (2 / 3 : ℝ) ≠ 1) (by norm_num : (4 / 3 : ℝ) ≠ 1)
      (by norm_num : (3 / 2 : ℝ) ≠ 1) hsum32
  norm_num at h32
  have h_neg_one_third :
      Hypergeometric.generalized ![-(1 / 3 : ℝ), 1 / 3] ![(1 / 2 : ℝ)] 1 = 1 / 2 := by
    simpa only [neg_div] using generalized_2F1_neg_one_third_one_third
  rw [minimizer_two_hypergeom_form, h32, h_neg_one_third, generalized_2F1_one_sixth_five_sixths]
  have hsqrt_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  field_simp
  ring

end Papers.arxiv_2105_00135
