module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Boldizsár Kalmár,
"Some approximate solutions to the spread of influenza A virus infection",
arXiv:2110.02790 (v2), https://arxiv.org/abs/2110.02790. Original paper copyright (c) 2021
Boldizsár Kalmár, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.ExistsUnique
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2110_02790.Eigenvectors

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Topology.Algebra.Polynomial

/-!
# Spectral Classification, Definite/Indefinite Regimes, and Algebraic Multiplicities

This file formalizes the eigenvalue sign analysis, critical-point structure, definite/indefinite
regime classification, complete nine-cell eigenvalue tables for even and odd $n_I$, and algebraic
multiplicity bounds for the eclipse-free ($n_E = 0$) hyperplane endomorphism $\varphi$ studied by
Boldizsár Kalmár (`arXiv:2110.02790v2`, Section 3.1).

## Main declarations

* `noEclipseAuxPoly`, `derivQuadEval`, `derivQuadDiscrim`, `critRoot₁`, `critRoot₂`: the
  auxiliary factor $F(\lambda) = (c_I + \lambda)^{n_I}(\lambda^2 + c\lambda - \beta T p)$, the
  derivative quadratic $Q(\lambda) = (n_I + 2)\lambda^2 + (c(n_I + 1) + 2c_I)\lambda +
  (c c_I - \beta T p n_I)$, its strictly positive discriminant, and its two real roots
  $\lambda_1 < \lambda_2$.
* `not_pos_quadratic_root_le_neg_cI`, `neg_cI_le_neg_quadratic_root_iff`, `c_lt_cI_of_sub_sq_ge`,
  `neg_cI_mem_Ioo_quadratic_roots_iff`: parameter regime equivalences comparing $-c_I$ against the
  quadratic roots $\frac{-c \pm \sqrt{c^2 + 4\beta T p}}{2}$ and $c_I^2 - c c_I$ against
  $\beta T p$.
* `IsDefinite`, `IsIndefinite`: Definition 3.1 classifying the system as definite when
  $c > \tau_I p \beta T$ and indefinite when $c < \tau_I p \beta T$.
* `eigenvalues_neg_of_isDefinite`, `exists_unique_pos_eigenvalue_of_isIndefinite`,
  `eigenvalues_influenzaSliceEndo_zero_neg_of_isDefinite`,
  `exists_unique_pos_eigenvalue_influenzaSliceEndo_zero_of_isIndefinite`: Proposition 3.2 showing
  that in the definite regime all nonzero eigenvalues are negative, whereas in the indefinite
  regime there is a unique positive eigenvalue and all other nonzero eigenvalues are negative.
* `EvenNegSubThresholdSpec`, `even_spectrum_table_subcritical`, `even_spectrum_table_threshold`,
  `even_spectrum_table_supercritical`: complete nine-cell classification of real eigenvalues in
  Table 1 for even $n_I \ge 2$.
* `odd_spectrum_table_subcritical`, `odd_spectrum_table_threshold`,
  `odd_spectrum_table_supercritical`: complete nine-cell classification of real eigenvalues in
  Table 2 for odd $n_I \ge 1$.
* `rootMultiplicity_charpoly_eq_one_of_ne`, `rootMultiplicity_charpoly_zero_eq_two`: Proposition 3.3
  showing that every real eigenvalue has algebraic multiplicity $1$, except possibly negative
  eigenvalues below $-c_I$ when $2 \mid n_I$ and $\mu = 0$ at $c = \beta T p \tau_I$ (which has
  algebraic multiplicity $2$).

## Source correspondence

* `virus2.tex` (`arXiv:2110.02790v2`), Section 3.1 (lines 535–661):
  `noEclipseAuxPoly`, `deriv_eval_charpoly_noEclipseEndo`, `not_pos_quadratic_root_le_neg_cI`,
  `neg_cI_le_neg_quadratic_root_iff`, `c_lt_cI_of_sub_sq_ge`, and
  `neg_cI_mem_Ioo_quadratic_roots_iff`.
* `virus2.tex`, Section 3.1, Definition 3.1 (lines 753–757):
  `IsDefinite` and `IsIndefinite`.
* `virus2.tex`, Section 3.1, Proposition 3.2 (lines 765–773):
  `eigenvalues_neg_of_isDefinite`, `exists_unique_pos_eigenvalue_of_isIndefinite`,
  `eigenvalues_influenzaSliceEndo_zero_neg_of_isDefinite`, and
  `exists_unique_pos_eigenvalue_influenzaSliceEndo_zero_of_isIndefinite`.
* `virus2.tex`, Section 3.1, Table 1 (`\label{tablazat_1}`,
  lines 776–793): `even_spectrum_table_subcritical`, `even_spectrum_table_threshold`, and
  `even_spectrum_table_supercritical`.
* `virus2.tex`, Section 3.1, Table 2 (`\label{tablazat_2}`,
  lines 795–815): `odd_spectrum_table_subcritical`, `odd_spectrum_table_threshold`, and
  `odd_spectrum_table_supercritical`.
* `virus2.tex`, Section 3.1, Proposition 3.3 (lines 818–825):
  `rootMultiplicity_charpoly_eq_one_of_ne` and `rootMultiplicity_charpoly_zero_eq_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_02790

open Polynomial

/-! ### Auxiliary function $F(\lambda)$, derivative quadratic $Q(\lambda)$,
and regime equivalences -/

/-- Auxiliary function $F(\lambda) = (c_I + \lambda)^{n_I}(\lambda^2 + c\lambda - \beta T p)$
satisfying $(-1)^{n_I}\det(A - \lambda I) = F(\lambda) + \beta T p c_I^{n_I}$ (`virus2.tex`,
Section 3.1, line 542). -/
def noEclipseAuxPoly (n_I : ℕ) (β T c_I p c μ : ℝ) : ℝ :=
  (c_I + μ) ^ n_I * (μ ^ 2 + c * μ - β * T * p)

lemma noEclipseAuxPoly_def (n_I : ℕ) (β T c_I p c μ : ℝ) :
    noEclipseAuxPoly n_I β T c_I p c μ = (c_I + μ) ^ n_I * (μ ^ 2 + c * μ - β * T * p) := rfl

/-- Decomposition $(-1)^{n_I}\det(A - \mu I) = F(\mu) + \beta T p c_I^{n_I}$ (`virus2.tex`,
Section 3.1, lines 537–541). -/
theorem eval_charpoly_noEclipseEndo_eq_auxPoly (n_I : ℕ) (β T c_I p c v_a μ : ℝ) :
    (noEclipseEndo n_I β T c_I p c v_a).charpoly.eval μ =
      noEclipseAuxPoly n_I β T c_I p c μ + β * T * p * c_I ^ n_I := by
  rw [eval_charpoly_noEclipseEndo, noEclipseAuxPoly_def]; ring

/-- Quadratic factor $Q(\lambda) = (n_I + 2)\lambda^2 + (c(n_I + 1) + 2c_I)\lambda +
(c c_I - \beta T p n_I)$ in $F'(\lambda) = (c_I + \lambda)^{n_I - 1} Q(\lambda)$ (`virus2.tex`,
Section 3.1, line 553). -/
def derivQuadEval (n_I : ℕ) (β T c_I p c μ : ℝ) : ℝ :=
  (n_I + 2 : ℝ) * μ ^ 2 + (c * (n_I + 1 : ℝ) + 2 * c_I) * μ + (c * c_I - β * T * p * n_I)

/-- Discriminant $(c(n_I + 1) + 2c_I)^2 - 4(n_I + 2)(c c_I - \beta T p n_I)$ of the derivative
quadratic $Q(\lambda)$ (`virus2.tex`, Section 3.1, lines 598 and 648). -/
def derivQuadDiscrim (n_I : ℕ) (β T c_I p c : ℝ) : ℝ :=
  (c * (n_I + 1 : ℝ) + 2 * c_I) ^ 2 - 4 * (n_I + 2 : ℝ) * (c * c_I - β * T * p * n_I)

/-- Algebraic sum-of-squares identity proving that `derivQuadDiscrim` is strictly positive whenever
$n_I \ge 1$, $c > 0$, and $\beta T p \ge 0$. -/
theorem derivQuadDiscrim_eq_sum_sq (n_I : ℕ) (β T c_I p c : ℝ) :
    derivQuadDiscrim n_I β T c_I p c =
      (2 * c_I - c) ^ 2 + (n_I : ℝ) * (n_I + 2 : ℝ) * (c ^ 2 + 4 * β * T * p) := by
  simp only [derivQuadDiscrim]; ring

theorem derivQuadDiscrim_pos {n_I : ℕ} {β T c_I p c : ℝ} (hn : 1 ≤ n_I) (hc : 0 < c)
    (hβTp : 0 ≤ β * T * p) : 0 < derivQuadDiscrim n_I β T c_I p c := by
  rw [derivQuadDiscrim_eq_sum_sq]
  have hn1 : (0 : ℝ) < n_I := Nat.cast_pos.mpr (by omega)
  have hn2 : (0 : ℝ) < (n_I : ℝ) + 2 := by linarith
  have hc2 : 0 < c ^ 2 + 4 * β * T * p := by nlinarith [sq_pos_of_pos hc]
  have hsq : 0 ≤ (2 * c_I - c) ^ 2 := sq_nonneg _
  have hprod : 0 < (n_I : ℝ) * (n_I + 2 : ℝ) * (c ^ 2 + 4 * β * T * p) :=
    mul_pos (mul_pos hn1 hn2) hc2
  linarith

/-- Smaller root $\lambda_1$ of the derivative quadratic $Q(\lambda)$. -/
noncomputable def critRoot₁ (n_I : ℕ) (β T c_I p c : ℝ) : ℝ :=
  (-(c * (n_I + 1 : ℝ) + 2 * c_I) - Real.sqrt (derivQuadDiscrim n_I β T c_I p c)) /
    (2 * (n_I + 2 : ℝ))

/-- Larger root $\lambda_2$ of the derivative quadratic $Q(\lambda)$. -/
noncomputable def critRoot₂ (n_I : ℕ) (β T c_I p c : ℝ) : ℝ :=
  (-(c * (n_I + 1 : ℝ) + 2 * c_I) + Real.sqrt (derivQuadDiscrim n_I β T c_I p c)) /
    (2 * (n_I + 2 : ℝ))

theorem critRoot₁_lt_critRoot₂ {n_I : ℕ} {β T c_I p c : ℝ} (hn : 1 ≤ n_I) (hc : 0 < c)
    (hβTp : 0 ≤ β * T * p) : critRoot₁ n_I β T c_I p c < critRoot₂ n_I β T c_I p c := by
  simp only [critRoot₁, critRoot₂]
  have hΔ : 0 < Real.sqrt (derivQuadDiscrim n_I β T c_I p c) :=
    Real.sqrt_pos.mpr (derivQuadDiscrim_pos hn hc hβTp)
  have hden : (0 : ℝ) < 2 * (n_I + 2 : ℝ) := by
    have : (0 : ℝ) ≤ n_I := Nat.cast_nonneg n_I; linarith
  exact div_lt_div_of_pos_right (by linarith) hden

theorem derivQuadEval_eq_mul_roots {n_I : ℕ} {β T c_I p c : ℝ} (hn : 1 ≤ n_I) (hc : 0 < c)
    (hβTp : 0 ≤ β * T * p) (μ : ℝ) :
    derivQuadEval n_I β T c_I p c μ =
      (n_I + 2 : ℝ) * (μ - critRoot₁ n_I β T c_I p c) * (μ - critRoot₂ n_I β T c_I p c) := by
  have hΔ : 0 ≤ derivQuadDiscrim n_I β T c_I p c := (derivQuadDiscrim_pos hn hc hβTp).le
  have hsq : Real.sqrt (derivQuadDiscrim n_I β T c_I p c) ^ 2 =
      derivQuadDiscrim n_I β T c_I p c := Real.sq_sqrt hΔ
  have hden : (n_I + 2 : ℝ) ≠ 0 := by
    have : (0 : ℝ) ≤ n_I := Nat.cast_nonneg n_I; linarith
  have h1 :
      (2 * ((n_I : ℝ) + 2) * μ -
        (-(c * ((n_I : ℝ) + 1) + 2 * c_I) - Real.sqrt (derivQuadDiscrim n_I β T c_I p c))) *
      (2 * ((n_I : ℝ) + 2) * μ -
        (-(c * ((n_I : ℝ) + 1) + 2 * c_I) + Real.sqrt (derivQuadDiscrim n_I β T c_I p c))) =
      4 * ((n_I : ℝ) + 2) *
        (((n_I : ℝ) + 2) * μ ^ 2 + (c * ((n_I : ℝ) + 1) + 2 * c_I) * μ +
          (c * c_I - β * T * p * (n_I : ℝ))) := by
    have hdiff :
        (2 * ((n_I : ℝ) + 2) * μ -
          (-(c * ((n_I : ℝ) + 1) + 2 * c_I) - Real.sqrt (derivQuadDiscrim n_I β T c_I p c))) *
        (2 * ((n_I : ℝ) + 2) * μ -
          (-(c * ((n_I : ℝ) + 1) + 2 * c_I) + Real.sqrt (derivQuadDiscrim n_I β T c_I p c))) =
        (2 * ((n_I : ℝ) + 2) * μ + (c * ((n_I : ℝ) + 1) + 2 * c_I)) ^ 2 -
          Real.sqrt (derivQuadDiscrim n_I β T c_I p c) ^ 2 := by ring
    rw [hdiff, hsq, derivQuadDiscrim]
    ring
  simp only [critRoot₁, critRoot₂, derivQuadEval]
  field_simp [hden]
  rw [h1]
  ring

theorem derivQuadEval_neg_cI (n_I : ℕ) (β T c_I p c : ℝ) :
    derivQuadEval n_I β T c_I p c (-c_I) = (n_I : ℝ) * (c_I ^ 2 - c * c_I - β * T * p) := by
  simp only [derivQuadEval]; ring

theorem derivQuadEval_zero (n_I : ℕ) (β T : ℝ) {τ_I : ℝ} (hτ : τ_I ≠ 0) (p c : ℝ) :
    derivQuadEval n_I β T (infectiousRate n_I τ_I) p c 0 =
      infectiousRate n_I τ_I * (c - β * T * p * τ_I) := by
  have hmul := infectiousRate_mul_eq (n_I := n_I) hτ
  calc derivQuadEval n_I β T (infectiousRate n_I τ_I) p c 0
      = c * infectiousRate n_I τ_I - β * T * p * (n_I : ℝ) := by
          simp only [derivQuadEval]; ring
    _ = c * infectiousRate n_I τ_I - β * T * p * (infectiousRate n_I τ_I * τ_I) := by rw [hmul]
    _ = infectiousRate n_I τ_I * (c - β * T * p * τ_I) := by ring

/-- Derivative formula for the characteristic polynomial of `noEclipseEndo n_I` (`virus2.tex`,
Section 3.1, lines 549–554). -/
theorem deriv_eval_charpoly_noEclipseEndo {n_I : ℕ} (hn : 1 ≤ n_I) (β T c_I p c v_a μ : ℝ) :
    deriv (fun x ↦ (noEclipseEndo n_I β T c_I p c v_a).charpoly.eval x) μ =
      (c_I + μ) ^ (n_I - 1) * derivQuadEval n_I β T c_I p c μ := by
  obtain ⟨m, rfl⟩ : ∃ m, n_I = m + 1 := ⟨n_I - 1, by omega⟩
  have hpoly : (fun x ↦ (noEclipseEndo (m + 1) β T c_I p c v_a).charpoly.eval x) =
      fun x ↦ ((C c_I + X) ^ (m + 1) * (C c + X) * X +
        C (β * T * p) * (C (c_I ^ (m + 1)) - (C c_I + X) ^ (m + 1))).eval x := by
    ext x; rw [charpoly_noEclipseEndo]
  rw [hpoly, Polynomial.deriv]
  simp only [Nat.add_sub_cancel, derivative_add, derivative_mul, derivative_pow,
    derivative_C, derivative_X, zero_add, mul_one, zero_mul, derivative_sub,
    eval_add, eval_sub, eval_zero, eval_mul, eval_pow, eval_C, eval_X,
    derivQuadEval, Nat.cast_add, Nat.cast_one]
  ring

/-- Observation (`virus2.tex`, Section 3.1, lines 555–560): when $c_I > 0$ and $\beta T p \ge 0$,
$(-c + \sqrt{c^2 + 4\beta T p})/2 \le -c_I$ is impossible. -/
theorem not_pos_quadratic_root_le_neg_cI {β T c_I p c : ℝ} (hcI : 0 < c_I)
    (hβTp : 0 ≤ β * T * p) : ¬ ((-c + Real.sqrt (c ^ 2 + 4 * β * T * p)) / 2 ≤ -c_I) := by
  intro hle
  have hmul : -c + Real.sqrt (c ^ 2 + 4 * β * T * p) ≤ -c_I * 2 :=
    (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hle
  have hsq_ge : |c| ≤ Real.sqrt (c ^ 2 + 4 * β * T * p) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have hnonneg : 0 ≤ -c + Real.sqrt (c ^ 2 + 4 * β * T * p) := by
    rw [← sub_eq_neg_add]
    exact sub_nonneg.mpr (le_trans (le_abs_self c) hsq_ge)
  have hneg : -c_I * 2 < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr hcI) (by norm_num)
  exact not_le_of_gt (lt_of_lt_of_le hneg hnonneg) hmul

/-- Equivalence (`virus2.tex`, Section 3.1.1, lines 562–587): for $c_I > 0$ and $\beta T p \ge 0$,
$-c_I \le (-c - \sqrt{c^2 + 4\beta T p})/2 \iff c_I^2 - c c_I \ge \beta T p$, and when
$\beta T p > 0$ this implies $c_I > c$. -/
theorem neg_cI_le_neg_quadratic_root_iff {β T c_I p c : ℝ} (hcI : 0 < c_I)
    (hβTp : 0 ≤ β * T * p) :
    -c_I ≤ (-c - Real.sqrt (c ^ 2 + 4 * β * T * p)) / 2 ↔ β * T * p ≤ c_I ^ 2 - c * c_I := by
  have hdisc : 0 ≤ c ^ 2 + 4 * β * T * p := by nlinarith [sq_nonneg c]
  have hsqrt_nn : 0 ≤ Real.sqrt (c ^ 2 + 4 * β * T * p) := Real.sqrt_nonneg _
  constructor
  · intro hle
    have h1 : Real.sqrt (c ^ 2 + 4 * β * T * p) ≤ 2 * c_I - c := by linarith
    have h2 : Real.sqrt (c ^ 2 + 4 * β * T * p) ^ 2 ≤ (2 * c_I - c) ^ 2 :=
      pow_le_pow_left₀ hsqrt_nn h1 2
    rw [Real.sq_sqrt hdisc] at h2
    linarith
  · intro hge
    have h2c : 0 < 2 * c_I - c := by nlinarith
    have hsq : Real.sqrt (c ^ 2 + 4 * β * T * p) ≤ 2 * c_I - c := by
      rw [← Real.sqrt_sq h2c.le]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith

theorem c_lt_cI_of_sub_sq_ge {β T c_I p c : ℝ} (hcI : 0 < c_I) (hβTp : 0 < β * T * p)
    (hge : β * T * p ≤ c_I ^ 2 - c * c_I) : c < c_I := by
  nlinarith

/-- Equivalence (`virus2.tex`, Section 3.1.2, lines 624–642): for $c_I > 0$ and $\beta T p \ge 0$,
$(-c - \sqrt{c^2 + 4\beta T p})/2 < -c_I < (-c + \sqrt{c^2 + 4\beta T p})/2
\iff c_I^2 - c c_I < \beta T p$. -/
theorem neg_cI_mem_Ioo_quadratic_roots_iff {β T c_I p c : ℝ} (hcI : 0 < c_I)
    (hβTp : 0 ≤ β * T * p) :
    (-c - Real.sqrt (c ^ 2 + 4 * β * T * p)) / 2 < -c_I ∧
        -c_I < (-c + Real.sqrt (c ^ 2 + 4 * β * T * p)) / 2 ↔
      c_I ^ 2 - c * c_I < β * T * p := by
  constructor
  · rintro ⟨hlt, _⟩
    by_contra hge
    push Not at hge
    exact hlt.not_ge ((neg_cI_le_neg_quadratic_root_iff hcI hβTp).mpr hge)
  · intro hlt
    refine ⟨?_, ?_⟩
    · by_contra hle
      push Not at hle
      exact hlt.not_ge ((neg_cI_le_neg_quadratic_root_iff hcI hβTp).mp hle)
    · by_contra hle
      push Not at hle
      exact not_pos_quadratic_root_le_neg_cI hcI hβTp hle

/-! ### Definition 3.1: Definite and indefinite systems -/

/-- Definition 3.1 (`virus2.tex`, Section 3.1, lines 753–757): the system is *definite* when
$c > \tau_I p \beta T$. -/
def IsDefinite (τ_I p β T c : ℝ) : Prop := c > τ_I * p * β * T

/-- Definition 3.1 (`virus2.tex`, Section 3.1, lines 753–757): the system is *indefinite* when
$c < \tau_I p \beta T$. -/
def IsIndefinite (τ_I p β T c : ℝ) : Prop := c < τ_I * p * β * T

@[simp, grind =] lemma isDefinite_iff (τ_I p β T c : ℝ) :
    IsDefinite τ_I p β T c ↔ τ_I * p * β * T < c := Iff.rfl

@[simp, grind =] lemma isIndefinite_iff (τ_I p β T c : ℝ) :
    IsIndefinite τ_I p β T c ↔ c < τ_I * p * β * T := Iff.rfl

theorem not_isIndefinite_of_isDefinite {τ_I p β T c : ℝ} (h : IsDefinite τ_I p β T c) :
    ¬ IsIndefinite τ_I p β T c := not_lt.mpr h.le

/-! ### Monotonicity and root-counting helpers for the $n_E = 0$ characteristic polynomial -/

section MonotonicityHelpers

private lemma critRoot₁_lt_zero {n_I : ℕ} {β T c_I p c : ℝ} (hn : 1 ≤ n_I) (hcI : 0 < c_I)
    (hc : 0 < c) (hβTp : 0 ≤ β * T * p) : critRoot₁ n_I β T c_I p c < 0 := by
  simp only [critRoot₁]
  have hΔ : 0 < Real.sqrt (derivQuadDiscrim n_I β T c_I p c) :=
    Real.sqrt_pos.mpr (derivQuadDiscrim_pos hn hc hβTp)
  have hnum :
      -(c * (n_I + 1 : ℝ) + 2 * c_I) - Real.sqrt (derivQuadDiscrim n_I β T c_I p c) < 0 := by
    have : (0 : ℝ) ≤ n_I := Nat.cast_nonneg n_I; nlinarith
  have hden : (0 : ℝ) < 2 * (n_I + 2 : ℝ) := by
    have : (0 : ℝ) ≤ n_I := Nat.cast_nonneg n_I; linarith
  exact div_neg_of_neg_of_pos hnum hden

private lemma critRoot₂_sign_of_compare {n_I : ℕ} {β T τ_I p c : ℝ} (hn : 1 ≤ n_I)
    (hτ : 0 < τ_I) (hc : 0 < c) (hβTp : 0 ≤ β * T * p) :
    (c < β * T * p * τ_I → 0 < critRoot₂ n_I β T (infectiousRate n_I τ_I) p c) ∧
    (c = β * T * p * τ_I → critRoot₂ n_I β T (infectiousRate n_I τ_I) p c = 0) ∧
    (β * T * p * τ_I < c → critRoot₂ n_I β T (infectiousRate n_I τ_I) p c < 0) := by
  let c_I := infectiousRate n_I τ_I
  have hcI : 0 < c_I := infectiousRate_pos (by omega) hτ
  have hΔ_nn : 0 ≤ derivQuadDiscrim n_I β T c_I p c := (derivQuadDiscrim_pos hn hc hβTp).le
  have hsq : Real.sqrt (derivQuadDiscrim n_I β T c_I p c) ^ 2 =
      derivQuadDiscrim n_I β T c_I p c := Real.sq_sqrt hΔ_nn
  have hb : 0 < c * (n_I + 1 : ℝ) + 2 * c_I := by
    have : (0 : ℝ) ≤ n_I := Nat.cast_nonneg n_I; nlinarith
  have hden : (0 : ℝ) < 2 * (n_I + 2 : ℝ) := by
    have : (0 : ℝ) ≤ n_I := Nat.cast_nonneg n_I; linarith
  have hQ0 := derivQuadEval_zero n_I β T hτ.ne' p c
  simp only [derivQuadEval, mul_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at hQ0
  refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩
  · have hQ_neg : c * c_I - β * T * p * (n_I : ℝ) < 0 := by
      rw [hQ0]; exact mul_neg_of_pos_of_neg hcI (sub_neg.mpr hlt)
    have hlt_sq : (c * (n_I + 1 : ℝ) + 2 * c_I) ^ 2 < derivQuadDiscrim n_I β T c_I p c := by
      simp only [derivQuadDiscrim]; nlinarith
    have hlt_sqrt : c * (n_I + 1 : ℝ) + 2 * c_I <
        Real.sqrt (derivQuadDiscrim n_I β T c_I p c) := by
      rw [← Real.sqrt_sq hb.le]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt_sq
    exact div_pos (by linarith) hden
  · have hQ_zero : c * c_I - β * T * p * (n_I : ℝ) = 0 := by
      rw [hQ0, heq, sub_self, mul_zero]
    have heq_sq : derivQuadDiscrim n_I β T c_I p c = (c * (n_I + 1 : ℝ) + 2 * c_I) ^ 2 := by
      simp only [derivQuadDiscrim, hQ_zero]; ring
    have heq_sqrt : Real.sqrt (derivQuadDiscrim n_I β T c_I p c) =
        c * (n_I + 1 : ℝ) + 2 * c_I := by
      rw [heq_sq, Real.sqrt_sq hb.le]
    simp [critRoot₂, c_I, heq_sqrt]
  · have hQ_pos : 0 < c * c_I - β * T * p * (n_I : ℝ) := by
      rw [hQ0]; exact mul_pos hcI (sub_pos.mpr hgt)
    have hgt_sq : derivQuadDiscrim n_I β T c_I p c < (c * (n_I + 1 : ℝ) + 2 * c_I) ^ 2 := by
      simp only [derivQuadDiscrim]; nlinarith
    have hgt_sqrt : Real.sqrt (derivQuadDiscrim n_I β T c_I p c) <
        c * (n_I + 1 : ℝ) + 2 * c_I := by
      rw [← Real.sqrt_sq hb.le]; exact Real.sqrt_lt_sqrt hΔ_nn hgt_sq
    exact div_neg_of_neg_of_pos (by linarith) hden

private lemma critRoot_neg_cI_order {n_I : ℕ} {β T c_I p c : ℝ} (hn : 1 ≤ n_I) (hcI : 0 < c_I)
    (hc : 0 < c) (hβTp : 0 ≤ β * T * p) :
    (β * T * p < c_I ^ 2 - c * c_I →
      -c_I < critRoot₁ n_I β T c_I p c ∧ critRoot₁ n_I β T c_I p c < critRoot₂ n_I β T c_I p c) ∧
    (β * T * p = c_I ^ 2 - c * c_I →
      -c_I = critRoot₁ n_I β T c_I p c ∧ critRoot₁ n_I β T c_I p c < critRoot₂ n_I β T c_I p c) ∧
    (c_I ^ 2 - c * c_I < β * T * p →
      critRoot₁ n_I β T c_I p c < -c_I ∧ -c_I < critRoot₂ n_I β T c_I p c) := by
  have h12 := critRoot₁_lt_critRoot₂ (c_I := c_I) hn hc hβTp
  have hQ_eval := derivQuadEval_eq_mul_roots (c_I := c_I) hn hc hβTp (-c_I)
  rw [derivQuadEval_neg_cI] at hQ_eval
  have hn_pos : (0 : ℝ) < n_I := Nat.cast_pos.mpr (by omega)
  have hn2_pos : (0 : ℝ) < (n_I : ℝ) + 2 := by linarith
  have hden : (0 : ℝ) < 2 * (n_I + 2 : ℝ) := by linarith
  refine ⟨fun hgt ↦ ?_, fun heq ↦ ?_, fun hlt ↦ ?_⟩
  · have hc_lt : c < 2 * c_I := by nlinarith
    have hmid : -c_I < (-(c * (n_I + 1 : ℝ) + 2 * c_I)) / (2 * (n_I + 2 : ℝ)) := by
      rw [lt_div_iff₀ hden]; nlinarith
    have hprod_pos : 0 < (-c_I - critRoot₁ n_I β T c_I p c) *
        (-c_I - critRoot₂ n_I β T c_I p c) := by
      have : 0 < (n_I : ℝ) * (c_I ^ 2 - c * c_I - β * T * p) :=
        mul_pos hn_pos (sub_pos.mpr hgt)
      nlinarith
    have hnot_between :
        ¬ (critRoot₁ n_I β T c_I p c ≤ -c_I ∧ -c_I ≤ critRoot₂ n_I β T c_I p c) := by
      rintro ⟨h1, h2⟩; nlinarith
    have hnot_gt2 : ¬ (critRoot₂ n_I β T c_I p c ≤ -c_I) := by
      intro h2
      have hsum : critRoot₁ n_I β T c_I p c + critRoot₂ n_I β T c_I p c =
          2 * ((-(c * (n_I + 1 : ℝ) + 2 * c_I)) / (2 * (n_I + 2 : ℝ))) := by
        simp only [critRoot₁, critRoot₂]; ring
      linarith
    have hlt1 : -c_I < critRoot₁ n_I β T c_I p c := by
      by_contra h1; push Not at h1
      by_cases h2 : -c_I ≤ critRoot₂ n_I β T c_I p c
      · exact hnot_between ⟨h1, h2⟩
      · push Not at h2; exact hnot_gt2 h2.le
    exact ⟨hlt1, h12⟩
  · have hc_lt : c < 2 * c_I := by nlinarith
    have hmid : -c_I < (-(c * (n_I + 1 : ℝ) + 2 * c_I)) / (2 * (n_I + 2 : ℝ)) := by
      rw [lt_div_iff₀ hden]; nlinarith
    have hprod_zero : (-c_I - critRoot₁ n_I β T c_I p c) *
        (-c_I - critRoot₂ n_I β T c_I p c) = 0 := by
      have hlhs : (n_I : ℝ) * (c_I ^ 2 - c * c_I - β * T * p) = 0 := by rw [heq]; ring
      have hmul0 :
          (n_I + 2 : ℝ) * ((-c_I - critRoot₁ n_I β T c_I p c) *
            (-c_I - critRoot₂ n_I β T c_I p c)) = 0 := by linarith [hQ_eval, hlhs]
      exact (mul_eq_zero.mp hmul0).resolve_left hn2_pos.ne'
    rcases mul_eq_zero.mp hprod_zero with h1 | h2
    · exact ⟨by linarith, h12⟩
    · exfalso
      have hsum : critRoot₁ n_I β T c_I p c + critRoot₂ n_I β T c_I p c =
          2 * ((-(c * (n_I + 1 : ℝ) + 2 * c_I)) / (2 * (n_I + 2 : ℝ))) := by
        simp only [critRoot₁, critRoot₂]; ring
      linarith
  · have hprod_neg : (-c_I - critRoot₁ n_I β T c_I p c) *
        (-c_I - critRoot₂ n_I β T c_I p c) < 0 := by
      have : (n_I : ℝ) * (c_I ^ 2 - c * c_I - β * T * p) < 0 :=
        mul_neg_of_pos_of_neg hn_pos (sub_neg.mpr hlt)
      nlinarith
    refine ⟨?_, ?_⟩
    · by_contra h1; push Not at h1
      have h2 : -c_I ≤ critRoot₂ n_I β T c_I p c := le_trans h1 h12.le
      nlinarith
    · by_contra h2; push Not at h2
      have h1 : critRoot₁ n_I β T c_I p c ≤ -c_I := le_trans h12.le h2
      nlinarith

private lemma eval_charpoly_strictMonoOn_of_derivQuad_pos {n_I : ℕ} (hn : 1 ≤ n_I)
    (β T c_I p c v_a : ℝ) {s : Set ℝ} (hs : Convex ℝ s)
    (hpos : ∀ μ ∈ interior s, 0 < (c_I + μ) ^ (n_I - 1) * derivQuadEval n_I β T c_I p c μ) :
    StrictMonoOn (fun μ ↦ (noEclipseEndo n_I β T c_I p c v_a).charpoly.eval μ) s := by
  refine strictMonoOn_of_deriv_pos hs (Polynomial.continuousOn _) fun μ hμ ↦ ?_
  rw [deriv_eval_charpoly_noEclipseEndo hn]
  exact hpos μ hμ

private lemma eval_charpoly_strictAntiOn_of_derivQuad_neg {n_I : ℕ} (hn : 1 ≤ n_I)
    (β T c_I p c v_a : ℝ) {s : Set ℝ} (hs : Convex ℝ s)
    (hneg : ∀ μ ∈ interior s, (c_I + μ) ^ (n_I - 1) * derivQuadEval n_I β T c_I p c μ < 0) :
    StrictAntiOn (fun μ ↦ (noEclipseEndo n_I β T c_I p c v_a).charpoly.eval μ) s := by
  refine strictAntiOn_of_deriv_neg hs (Polynomial.continuousOn _) fun μ hμ ↦ ?_
  rw [deriv_eval_charpoly_noEclipseEndo hn]
  exact hneg μ hμ

private lemma pow_sub_one_pos_of_odd {n_I : ℕ} (hodd : Odd n_I) {x : ℝ} (hx : x ≠ 0) :
    0 < x ^ (n_I - 1) := by
  obtain ⟨k, rfl⟩ := hodd
  have hsub : 2 * k + 1 - 1 = 2 * k := by omega
  rw [hsub, pow_mul]
  exact pow_pos (sq_pos_of_ne_zero hx) k

private lemma pow_sub_one_pos_of_even_of_pos {n_I : ℕ} {x : ℝ} (hx : 0 < x) :
    0 < x ^ (n_I - 1) := pow_pos hx (n_I - 1)

private lemma pow_sub_one_neg_of_even_of_neg {n_I : ℕ} (hn : 1 ≤ n_I) (heven : Even n_I)
    {x : ℝ} (hx : x < 0) : x ^ (n_I - 1) < 0 := by
  obtain ⟨k, rfl⟩ := heven
  have hsub : k + k - 1 = 2 * (k - 1) + 1 := by omega
  rw [hsub, pow_succ, pow_mul]
  have hp : 0 < (x ^ 2) ^ (k - 1) := pow_pos (sq_pos_of_ne_zero hx.ne) (k - 1)
  exact mul_neg_of_pos_of_neg hp hx

private lemma exists_large_pos_eval_pos (n_I : ℕ) {β T c_I p c : ℝ} (v_a b : ℝ) (hcI : 0 < c_I)
    (hc : 0 < c) (hβTp : 0 < β * T * p) :
    ∃ R : ℝ, b < R ∧ 0 < (noEclipseEndo n_I β T c_I p c v_a).charpoly.eval R := by
  refine ⟨max (b + 1) (1 + β * T * p),
    lt_of_lt_of_le (lt_add_one b) (le_max_left (b + 1) (1 + β * T * p)), ?_⟩
  set R := max (b + 1) (1 + β * T * p)
  have hR1 : 1 < R := by have := le_max_right (b + 1) (1 + β * T * p); linarith
  have hR2 : 1 + β * T * p ≤ R := le_max_right (b + 1) (1 + β * T * p)
  rw [eval_charpoly_noEclipseEndo_eq_auxPoly, noEclipseAuxPoly_def]
  have hbase : 0 < (c_I + R) ^ n_I := pow_pos (by linarith) n_I
  have hquad : 0 < R ^ 2 + c * R - β * T * p := by nlinarith
  have hconst : 0 < β * T * p * c_I ^ n_I := mul_pos hβTp (pow_pos hcI n_I)
  nlinarith

private lemma exists_large_neg_eval_pos_of_even {n_I : ℕ} (heven : Even n_I) {β T c_I p c : ℝ}
    (v_a b : ℝ) (hcI : 0 < c_I) (hc : 0 < c) (hβTp : 0 < β * T * p) :
    ∃ L : ℝ, L < b ∧ 0 < (noEclipseEndo n_I β T c_I p c v_a).charpoly.eval L := by
  set M := max (-b + 1) (1 + c_I + c + β * T * p)
  have hbM : -b < M :=
    lt_of_lt_of_le (lt_add_one (-b)) (le_max_left (-b + 1) (1 + c_I + c + β * T * p))
  refine ⟨-M, neg_lt.mpr hbM, ?_⟩
  have hM : 1 + c_I + c + β * T * p ≤ M := le_max_right _ _
  rw [eval_charpoly_noEclipseEndo_eq_auxPoly, noEclipseAuxPoly_def]
  obtain ⟨k, rfl⟩ := heven
  have hpow : 0 < (c_I + -M) ^ (k + k) := by
    rw [show k + k = 2 * k by omega, pow_mul]
    exact pow_pos (sq_pos_of_ne_zero (by linarith)) k
  have hquad : 0 < (-M) ^ 2 + c * -M - β * T * p := by nlinarith
  have hconst : 0 < β * T * p * c_I ^ (k + k) := mul_pos hβTp (pow_pos hcI (k + k))
  nlinarith

private lemma exists_large_neg_eval_neg_of_odd {n_I : ℕ} (hodd : Odd n_I) {β T c_I p c : ℝ}
    (v_a b : ℝ) (hcI : 0 < c_I) (hc : 0 < c) (hβTp : 0 < β * T * p) :
    ∃ L : ℝ, L < b ∧ (noEclipseEndo n_I β T c_I p c v_a).charpoly.eval L < 0 := by
  set M := max (-b + 1) (1 + c_I + c + β * T * p * (1 + c_I ^ n_I))
  have hbM : -b < M := lt_of_lt_of_le (lt_add_one (-b))
    (le_max_left (-b + 1) (1 + c_I + c + β * T * p * (1 + c_I ^ n_I)))
  refine ⟨-M, neg_lt.mpr hbM, ?_⟩
  have hcI_pow : 0 < c_I ^ n_I := pow_pos hcI n_I
  have hM : 1 + c_I + c + β * T * p * (1 + c_I ^ n_I) ≤ M := le_max_right _ _
  rw [eval_charpoly_noEclipseEndo_eq_auxPoly, noEclipseAuxPoly_def]
  obtain ⟨k, rfl⟩ := hodd
  have hneg_base : 1 ≤ M - c_I := by nlinarith
  have hpow_le : (c_I + -M) ^ (2 * k + 1) ≤ -1 := by
    rw [show c_I + -M = -(M - c_I) by ring, Odd.neg_pow ⟨k, rfl⟩]
    have : 1 ≤ (M - c_I) ^ (2 * k + 1) := one_le_pow₀ hneg_base
    linarith
  have hquad : 1 + β * T * p * c_I ^ (2 * k + 1) ≤ (-M) ^ 2 + c * -M - β * T * p := by
    have hM1 : 1 ≤ M := by linarith
    have hMc : 1 + c_I + β * T * p * (1 + c_I ^ (2 * k + 1)) ≤ M - c := by linarith
    have hprod : 1 * (1 + c_I + β * T * p * (1 + c_I ^ (2 * k + 1))) ≤ M * (M - c) :=
      mul_le_mul hM1 hMc (by positivity) (by positivity)
    linarith [show (-M) ^ 2 + c * -M = M * (M - c) by ring]
  have hqpos : 0 < (-M) ^ 2 + c * -M - β * T * p := by nlinarith
  nlinarith

private lemma eval_charpoly_noEclipseEndo_on_Ici_neg_cI {n_I : ℕ} {β T τ_I p c : ℝ}
    (hn : 1 ≤ n_I) (hβ : 0 < β) (hT : 0 < T) (hp : 0 < p) (hc : 0 < c) (hτ : 0 < τ_I)
    (v_a : ℝ) :
    let c_I := infectiousRate n_I τ_I
    let φ := noEclipseEndo n_I β T c_I p c v_a
    (c < β * T * p * τ_I →
      (∀ μ ∈ Set.Icc (-c_I) 0, μ ≠ 0 → 0 < φ.charpoly.eval μ) ∧
      (∃! μ : ℝ, 0 < μ ∧ Module.End.HasEigenvalue φ μ)) ∧
    (c = β * T * p * τ_I →
      ∀ μ ∈ Set.Ici (-c_I), Module.End.HasEigenvalue φ μ ↔ μ = 0) ∧
    (β * T * p * τ_I < c →
      (∃! μ : ℝ, μ ∈ Set.Ioo (-c_I) 0 ∧ Module.End.HasEigenvalue φ μ) ∧
      (∀ μ : ℝ, 0 < μ → ¬ Module.End.HasEigenvalue φ μ)) := by
  intro c_I φ
  have hcI : 0 < c_I := infectiousRate_pos (by omega) hτ
  have hβTp : 0 < β * T * p := mul_pos (mul_pos hβ hT) hp
  set r₁ := critRoot₁ n_I β T c_I p c
  set r₂ := critRoot₂ n_I β T c_I p c
  have h12 : r₁ < r₂ := critRoot₁_lt_critRoot₂ hn hc hβTp.le
  have hr₁_neg : r₁ < 0 := critRoot₁_lt_zero hn hcI hc hβTp.le
  have hP_neg_cI : 0 < φ.charpoly.eval (-c_I) := by
    rw [eval_charpoly_noEclipseEndo, add_neg_cancel, zero_pow (by omega),
      zero_mul, zero_mul, zero_add, sub_zero]
    exact mul_pos hβTp (pow_pos hcI n_I)
  have hP_zero : φ.charpoly.eval 0 = 0 := by rw [eval_charpoly_noEclipseEndo]; ring
  have hQ_factor : ∀ μ, derivQuadEval n_I β T c_I p c μ = (n_I + 2 : ℝ) * (μ - r₁) * (μ - r₂) :=
    derivQuadEval_eq_mul_roots hn hc hβTp.le
  have hn2_pos : (0 : ℝ) < (n_I : ℝ) + 2 := by
    have : (0 : ℝ) ≤ n_I := Nat.cast_nonneg n_I; linarith
  let m₁ := max (-c_I) r₁
  have hm₁_lt_r₂ : m₁ < r₂ := max_lt ?_ h12
  swap
  · rcases lt_trichotomy (c_I ^ 2 - c * c_I) (β * T * p) with hlt | heq | hgt
    · exact ((critRoot_neg_cI_order hn hcI hc hβTp.le).2.2 hlt).2
    · rw [((critRoot_neg_cI_order hn hcI hc hβTp.le).2.1 heq.symm).1]; exact h12
    · exact lt_trans ((critRoot_neg_cI_order hn hcI hc hβTp.le).1 hgt).1 h12
  have hmono1 : StrictMonoOn (fun μ ↦ φ.charpoly.eval μ) (Set.Icc (-c_I) m₁) := by
    refine eval_charpoly_strictMonoOn_of_derivQuad_pos hn β T c_I p c v_a (convex_Icc _ _) ?_
    intro μ hμ; rw [interior_Icc] at hμ
    have hbase : 0 < (c_I + μ) ^ (n_I - 1) := pow_pos (by linarith [hμ.1]) (n_I - 1)
    have hμ_lt1 : μ < r₁ := lt_of_lt_of_le hμ.2 (by
      rcases le_total (-c_I) r₁ with h | h
      · exact (max_eq_right h).le
      · exfalso
        have hμ2 : μ < max (-c_I) r₁ := hμ.2
        rw [max_eq_left h] at hμ2
        linarith [hμ.1, hμ2])
    rw [hQ_factor]
    exact mul_pos hbase (mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg hn2_pos (sub_neg.mpr hμ_lt1))
      (sub_neg.mpr (lt_trans hμ_lt1 h12)))
  have hanti : StrictAntiOn (fun μ ↦ φ.charpoly.eval μ) (Set.Icc m₁ r₂) := by
    refine eval_charpoly_strictAntiOn_of_derivQuad_neg hn β T c_I p c v_a (convex_Icc _ _) ?_
    intro μ hμ; rw [interior_Icc] at hμ
    have hbase : 0 < (c_I + μ) ^ (n_I - 1) :=
      pow_pos (by linarith [le_max_left (-c_I) r₁, hμ.1]) (n_I - 1)
    have hr₁_lt : r₁ < μ := lt_of_le_of_lt (le_max_right (-c_I) r₁) hμ.1
    rw [hQ_factor]
    exact mul_neg_of_pos_of_neg hbase (mul_neg_of_pos_of_neg
      (mul_pos hn2_pos (sub_pos.mpr hr₁_lt)) (sub_neg.mpr hμ.2))
  have hmono2 : StrictMonoOn (fun μ ↦ φ.charpoly.eval μ) (Set.Ici r₂) := by
    refine eval_charpoly_strictMonoOn_of_derivQuad_pos hn β T c_I p c v_a (convex_Ici _) ?_
    intro μ hμ; rw [interior_Ici] at hμ
    have hm₁' : -c_I < r₂ := lt_of_le_of_lt (le_max_left (-c_I) r₁) hm₁_lt_r₂
    have hμ' : r₂ < μ := hμ
    have hbase : 0 < (c_I + μ) ^ (n_I - 1) := pow_pos (by linarith [hm₁', hμ']) (n_I - 1)
    rw [hQ_factor]
    exact mul_pos hbase (mul_pos (mul_pos hn2_pos (sub_pos.mpr (lt_trans h12 hμ)))
      (sub_pos.mpr hμ))
  have hm₁_pos : 0 < φ.charpoly.eval m₁ := by
    rcases eq_or_lt_of_le (le_max_left (-c_I) r₁) with heq | hlt
    · dsimp only [m₁]; rw [← heq]; exact hP_neg_cI
    · exact lt_trans hP_neg_cI (hmono1 ⟨le_rfl, le_max_left _ _⟩ ⟨hlt.le, le_rfl⟩ hlt)
  have hsign2 := critRoot₂_sign_of_compare (n_I := n_I) (β := β) (T := T) (τ_I := τ_I)
    (p := p) (c := c) hn hτ hc hβTp.le
  refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩
  · have hr₂_pos : 0 < r₂ := hsign2.1 hlt
    have h0_mem : (0 : ℝ) ∈ Set.Icc m₁ r₂ :=
      ⟨max_le (by linarith) hr₁_neg.le, hr₂_pos.le⟩
    have hIcc : ∀ μ ∈ Set.Icc (-c_I) 0, μ ≠ 0 → 0 < φ.charpoly.eval μ := by
      intro μ hμ hμ0
      have hμ_lt0 : μ < 0 := lt_of_le_of_ne hμ.2 hμ0
      rcases le_total μ m₁ with hle | hge
      · rcases eq_or_lt_of_le hμ.1 with rfl | hgt_cI
        · exact hP_neg_cI
        · exact lt_trans hP_neg_cI (hmono1 ⟨le_rfl, le_max_left _ _⟩ ⟨hgt_cI.le, hle⟩ hgt_cI)
      · rw [← hP_zero]
        exact hanti ⟨hge, le_trans hμ.2 hr₂_pos.le⟩ h0_mem hμ_lt0
    have hr₂_neg : φ.charpoly.eval r₂ < 0 := by
      rw [← hP_zero]; exact hanti h0_mem ⟨hm₁_lt_r₂.le, le_rfl⟩ hr₂_pos
    obtain ⟨R, hr₂_R, hR_pos⟩ := exists_large_pos_eval_pos n_I v_a r₂ hcI hc hβTp
    have hivt := intermediate_value_Icc hr₂_R.le (Polynomial.continuousOn (p := φ.charpoly))
    obtain ⟨μ_pos, hμ_pos_mem, hμ_pos_root⟩ := hivt ⟨hr₂_neg.le, hR_pos.le⟩
    have hμ_pos_gt_r₂ : r₂ < μ_pos := lt_of_le_of_ne hμ_pos_mem.1 (by rintro rfl; linarith)
    refine ⟨hIcc, ⟨μ_pos, ⟨lt_trans hr₂_pos hμ_pos_gt_r₂,
      (Module.End.hasEigenvalue_iff_isRoot_charpoly φ μ_pos).mpr hμ_pos_root⟩, ?_⟩⟩
    rintro μ ⟨hμ_pos, heig⟩
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Polynomial.IsRoot.def] at heig
    rcases lt_trichotomy μ r₂ with hlt' | rfl | hgt'
    · have hne0 : φ.charpoly.eval μ ≠ 0 := by
        rw [← hP_zero]; exact (hanti h0_mem ⟨le_trans h0_mem.1 hμ_pos.le, hlt'.le⟩ hμ_pos).ne
      exact (hne0 heig).elim
    · exact (hr₂_neg.ne heig).elim
    · rcases lt_trichotomy μ μ_pos with h1 | rfl | h2
      · exact ((hmono2 hgt'.le hμ_pos_mem.1 h1).ne (heig.trans hμ_pos_root.symm)).elim
      · rfl
      · exact ((hmono2 hμ_pos_mem.1 hgt'.le h2).ne (hμ_pos_root.trans heig.symm)).elim
  · have hr₂_zero : r₂ = 0 := hsign2.2.1 heq
    intro μ hμ
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Polynomial.IsRoot.def]
    constructor
    · intro hroot
      rcases lt_trichotomy μ 0 with hlt' | rfl | hgt'
      · rcases le_total μ m₁ with hle | hge
        · have hpos' : 0 < φ.charpoly.eval μ := by
            rcases eq_or_lt_of_le hμ with rfl | hgt_cI
            · exact hP_neg_cI
            · exact lt_trans hP_neg_cI (hmono1 ⟨le_rfl, le_max_left _ _⟩ ⟨hgt_cI.le, hle⟩ hgt_cI)
          exact (hpos'.ne' hroot).elim
        · have hpos' : 0 < φ.charpoly.eval μ := by
            rw [← hP_zero]
            exact hanti ⟨hge, by rw [hr₂_zero]; exact hlt'.le⟩
              ⟨by rw [← hr₂_zero]; exact hm₁_lt_r₂.le, by rw [hr₂_zero]⟩ hlt'
          exact (hpos'.ne' hroot).elim
      · rfl
      · have hpos' : 0 < φ.charpoly.eval μ := by
          rw [← hP_zero]
          exact hmono2 (by rw [hr₂_zero]; exact le_rfl) (by rw [hr₂_zero]; exact hgt'.le) hgt'
        exact (hpos'.ne' hroot).elim
    · rintro rfl; exact hP_zero
  · have hr₂_neg : r₂ < 0 := hsign2.2.2 hgt
    have h0_mem : (0 : ℝ) ∈ Set.Ici r₂ := hr₂_neg.le
    have hP_r₂_neg : φ.charpoly.eval r₂ < 0 := by
      rw [← hP_zero]; exact hmono2 le_rfl h0_mem hr₂_neg
    have hno_pos : ∀ μ : ℝ, 0 < μ → ¬ Module.End.HasEigenvalue φ μ := by
      intro μ hμ_pos heig
      rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Polynomial.IsRoot.def] at heig
      have hpos' : 0 < φ.charpoly.eval μ := by
        rw [← hP_zero]; exact hmono2 h0_mem (le_trans h0_mem hμ_pos.le) hμ_pos
      exact hpos'.ne' heig
    have hivt := intermediate_value_Icc' hm₁_lt_r₂.le (Polynomial.continuousOn (p := φ.charpoly))
    obtain ⟨μ_neg, hμ_neg_mem, hμ_neg_root⟩ := hivt ⟨hP_r₂_neg.le, hm₁_pos.le⟩
    have hμ_neg_lt_r₂ : μ_neg < r₂ := lt_of_le_of_ne hμ_neg_mem.2 (by rintro rfl; linarith)
    have hμ_neg_gt_neg_cI : -c_I < μ_neg :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_max_left (-c_I) r₁) (by
        rcases eq_or_lt_of_le hμ_neg_mem.1 with heq' | hgt'
        · exfalso; dsimp only at hμ_neg_root; rw [← heq'] at hμ_neg_root
          linarith [hm₁_pos, hμ_neg_root]
        · exact hgt')) le_rfl
    refine ⟨⟨μ_neg, ⟨⟨hμ_neg_gt_neg_cI, lt_trans hμ_neg_lt_r₂ hr₂_neg⟩,
      (Module.End.hasEigenvalue_iff_isRoot_charpoly φ μ_neg).mpr hμ_neg_root⟩, ?_⟩, hno_pos⟩
    rintro μ ⟨⟨hgt_cI, hlt0⟩, heig⟩
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Polynomial.IsRoot.def] at heig
    rcases lt_trichotomy μ m₁ with hlt_m₁ | rfl | hgt_m₁
    · have hpos' : 0 < φ.charpoly.eval μ :=
        lt_trans hP_neg_cI (hmono1 ⟨le_rfl, le_max_left _ _⟩ ⟨hgt_cI.le, hlt_m₁.le⟩ hgt_cI)
      exact (hpos'.ne' heig).elim
    · exact (hm₁_pos.ne' heig).elim
    · rcases lt_trichotomy μ r₂ with hlt_r₂ | rfl | hgt_r₂
      · rcases lt_trichotomy μ μ_neg with h1 | rfl | h2
        · exact ((hanti ⟨hgt_m₁.le, hlt_r₂.le⟩ hμ_neg_mem h1).ne
            (hμ_neg_root.trans heig.symm)).elim
        · rfl
        · exact ((hanti hμ_neg_mem ⟨hgt_m₁.le, hlt_r₂.le⟩ h2).ne
            (heig.trans hμ_neg_root.symm)).elim
      · exact (hP_r₂_neg.ne heig).elim
      · have hneg' : φ.charpoly.eval μ < 0 := by
          rw [← hP_zero]; exact hmono2 (le_of_lt hgt_r₂) h0_mem hlt0
        exact (hneg'.ne heig).elim
where
  hr₂_gt_le {a : ℝ} : a ≤ a := le_rfl

/-- Specification for the $(-\infty, -c_I]$ real eigenvalues in Table 1
when $n_I$ is even: none if $c_I^2 - c c_I \ge \beta T p$ (Columns 1–2) and at most two distinct
eigenvalues if $c_I^2 - c c_I < \beta T p$ (Column 3). -/
def EvenNegSubThresholdSpec (n_I : ℕ) (β T c_I p c v_a : ℝ) : Prop :=
  let φ := noEclipseEndo n_I β T c_I p c v_a
  (β * T * p ≤ c_I ^ 2 - c * c_I → ∀ μ ≤ -c_I, ¬ Module.End.HasEigenvalue φ μ) ∧
    (c_I ^ 2 - c * c_I < β * T * p →
      ∀ μ₁ μ₂ μ₃ : ℝ, μ₁ < μ₂ → μ₂ < μ₃ → μ₃ ≤ -c_I →
        ¬ (Module.End.HasEigenvalue φ μ₁ ∧ Module.End.HasEigenvalue φ μ₂ ∧
            Module.End.HasEigenvalue φ μ₃))

private lemma eval_charpoly_noEclipseEndo_lt_neg_cI_even {n_I : ℕ} (hn : 1 ≤ n_I)
    (heven : Even n_I) {β T c_I p c : ℝ} (hcI : 0 < c_I) (hc : 0 < c) (hβTp : 0 < β * T * p)
    (v_a : ℝ) :
    EvenNegSubThresholdSpec n_I β T c_I p c v_a := by
  dsimp only [EvenNegSubThresholdSpec]
  set φ := noEclipseEndo n_I β T c_I p c v_a
  set r₁ := critRoot₁ n_I β T c_I p c
  set r₂ := critRoot₂ n_I β T c_I p c
  have h12 : r₁ < r₂ := critRoot₁_lt_critRoot₂ hn hc hβTp.le
  have hP_neg_cI : 0 < φ.charpoly.eval (-c_I) := by
    rw [eval_charpoly_noEclipseEndo, add_neg_cancel, zero_pow (by omega),
      zero_mul, zero_mul, zero_add, sub_zero]
    exact mul_pos hβTp (pow_pos hcI n_I)
  have hQ_factor : ∀ μ, derivQuadEval n_I β T c_I p c μ = (n_I + 2 : ℝ) * (μ - r₁) * (μ - r₂) :=
    derivQuadEval_eq_mul_roots hn hc hβTp.le
  have hn2_pos : (0 : ℝ) < (n_I : ℝ) + 2 := by
    have : (0 : ℝ) ≤ n_I := Nat.cast_nonneg n_I; linarith
  refine ⟨fun hge μ hμ heig ↦ ?_, fun hlt μ₁ μ₂ μ₃ h12' h23' h3 ⟨he1, he2, he3⟩ ↦ ?_⟩
  · have hneg_cI_le_r₁ : -c_I ≤ r₁ := by
      rcases lt_or_eq_of_le hge with hgt | heq
      · exact ((critRoot_neg_cI_order hn hcI hc hβTp.le).1 hgt).1.le
      · exact ((critRoot_neg_cI_order hn hcI hc hβTp.le).2.1 heq).1.le
    have hanti : StrictAntiOn (fun x ↦ φ.charpoly.eval x) (Set.Iic (-c_I)) := by
      refine eval_charpoly_strictAntiOn_of_derivQuad_neg hn β T c_I p c v_a (convex_Iic _) ?_
      intro x hx; rw [interior_Iic] at hx
      have hbase : (c_I + x) ^ (n_I - 1) < 0 :=
        pow_sub_one_neg_of_even_of_neg hn heven (by linarith [show x < -c_I from hx])
      have hx_lt1 : x < r₁ := lt_of_lt_of_le hx hneg_cI_le_r₁
      rw [hQ_factor]
      exact mul_neg_of_neg_of_pos hbase (mul_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg hn2_pos (sub_neg.mpr hx_lt1))
        (sub_neg.mpr (lt_trans hx_lt1 h12)))
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Polynomial.IsRoot.def] at heig
    rcases eq_or_lt_of_le hμ with rfl | hlt_cI
    · exact hP_neg_cI.ne' heig
    · have hpos' : 0 < φ.charpoly.eval μ := lt_trans hP_neg_cI (hanti hμ le_rfl hlt_cI)
      exact hpos'.ne' heig
  · obtain ⟨hr₁_lt, hneg_cI_lt⟩ := (critRoot_neg_cI_order hn hcI hc hβTp.le).2.2 hlt
    have hanti : StrictAntiOn (fun x ↦ φ.charpoly.eval x) (Set.Iic r₁) := by
      refine eval_charpoly_strictAntiOn_of_derivQuad_neg hn β T c_I p c v_a (convex_Iic _) ?_
      intro x hx; rw [interior_Iic] at hx
      have hbase : (c_I + x) ^ (n_I - 1) < 0 :=
        pow_sub_one_neg_of_even_of_neg hn heven (by linarith [show x < r₁ from hx, hr₁_lt])
      rw [hQ_factor]
      exact mul_neg_of_neg_of_pos hbase (mul_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg hn2_pos (sub_neg.mpr hx))
        (sub_neg.mpr (lt_trans hx h12)))
    have hmono : StrictMonoOn (fun x ↦ φ.charpoly.eval x) (Set.Icc r₁ (-c_I)) := by
      refine eval_charpoly_strictMonoOn_of_derivQuad_pos hn β T c_I p c v_a (convex_Icc _ _) ?_
      intro x hx; rw [interior_Icc] at hx
      have hbase : (c_I + x) ^ (n_I - 1) < 0 :=
        pow_sub_one_neg_of_even_of_neg hn heven (by linarith [hx.2])
      rw [hQ_factor]
      exact mul_pos_of_neg_of_neg hbase (mul_neg_of_pos_of_neg
        (mul_pos hn2_pos (sub_pos.mpr hx.1)) (sub_neg.mpr (lt_trans hx.2 hneg_cI_lt)))
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Polynomial.IsRoot.def] at he1 he2 he3
    rcases le_total μ₂ r₁ with hle | hge
    · exact ((hanti (le_trans h12'.le hle) hle h12').ne (he2.trans he1.symm)).elim
    · exact ((hmono ⟨hge, le_trans h23'.le h3⟩ ⟨le_trans hge h23'.le, h3⟩ h23').ne
        (he2.trans he3.symm)).elim

private lemma eval_charpoly_noEclipseEndo_lt_neg_cI_odd {n_I : ℕ} (hn : 1 ≤ n_I)
    (hodd : Odd n_I) {β T c_I p c : ℝ} (hcI : 0 < c_I) (hc : 0 < c) (hβTp : 0 < β * T * p)
    (v_a : ℝ) :
    ∃! μ : ℝ, μ ≤ -c_I ∧
      Module.End.HasEigenvalue (noEclipseEndo n_I β T c_I p c v_a) μ := by
  let φ := noEclipseEndo n_I β T c_I p c v_a
  set r₁ := critRoot₁ n_I β T c_I p c
  set r₂ := critRoot₂ n_I β T c_I p c
  have h12 : r₁ < r₂ := critRoot₁_lt_critRoot₂ hn hc hβTp.le
  have hP_neg_cI : 0 < φ.charpoly.eval (-c_I) := by
    rw [eval_charpoly_noEclipseEndo, add_neg_cancel, zero_pow (by omega),
      zero_mul, zero_mul, zero_add, sub_zero]
    exact mul_pos hβTp (pow_pos hcI n_I)
  have hQ_factor : ∀ μ, derivQuadEval n_I β T c_I p c μ = (n_I + 2 : ℝ) * (μ - r₁) * (μ - r₂) :=
    derivQuadEval_eq_mul_roots hn hc hβTp.le
  have hn2_pos : (0 : ℝ) < (n_I : ℝ) + 2 := by
    have : (0 : ℝ) ≤ n_I := Nat.cast_nonneg n_I; linarith
  have hmono : StrictMonoOn (fun x ↦ φ.charpoly.eval x) (Set.Iic (min (-c_I) r₁)) := by
    refine eval_charpoly_strictMonoOn_of_derivQuad_pos hn β T c_I p c v_a (convex_Iic _) ?_
    intro x hx; rw [interior_Iic] at hx
    have hx_cI : x ≠ -c_I := (lt_of_lt_of_le hx (min_le_left _ _)).ne
    have hbase : 0 < (c_I + x) ^ (n_I - 1) :=
      pow_sub_one_pos_of_odd hodd (by intro h; exact hx_cI (by linarith))
    have hx_lt1 : x < r₁ := lt_of_lt_of_le hx (min_le_right _ _)
    rw [hQ_factor]
    exact mul_pos hbase (mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg hn2_pos (sub_neg.mpr hx_lt1))
      (sub_neg.mpr (lt_trans hx_lt1 h12)))
  have hanti : StrictAntiOn (fun x ↦ φ.charpoly.eval x) (Set.Icc (min (-c_I) r₁) (-c_I)) := by
    refine eval_charpoly_strictAntiOn_of_derivQuad_neg hn β T c_I p c v_a (convex_Icc _ _) ?_
    intro x hx; rw [interior_Icc] at hx
    have hbase : 0 < (c_I + x) ^ (n_I - 1) :=
      pow_sub_one_pos_of_odd hodd (by linarith [hx.2])
    have hr₁_lt : r₁ < x := lt_of_le_of_lt (by
      rcases le_total (-c_I) r₁ with h | h
      · exfalso
        have hx1 : min (-c_I) r₁ < x := hx.1
        rw [min_eq_left h] at hx1
        linarith [hx1, hx.2]
      · exact (min_eq_right h).ge) hx.1
    have hx_lt2 : x < r₂ := by
      rcases lt_trichotomy (c_I ^ 2 - c * c_I) (β * T * p) with hlt | heq | hgt
      · exact lt_trans hx.2 ((critRoot_neg_cI_order hn hcI hc hβTp.le).2.2 hlt).2
      · have h12' : critRoot₁ n_I β T c_I p c < r₂ := h12
        rw [← ((critRoot_neg_cI_order hn hcI hc hβTp.le).2.1 heq.symm).1] at h12'
        exact lt_trans hx.2 h12'
      · exact lt_trans hx.2 (lt_trans ((critRoot_neg_cI_order hn hcI hc hβTp.le).1 hgt).1 h12)
    rw [hQ_factor]
    exact mul_neg_of_pos_of_neg hbase (mul_neg_of_pos_of_neg
      (mul_pos hn2_pos (sub_pos.mpr hr₁_lt)) (sub_neg.mpr hx_lt2))
  have hmin_pos : 0 < φ.charpoly.eval (min (-c_I) r₁) := by
    rcases eq_or_lt_of_le (min_le_left (-c_I) r₁) with heq | hlt
    · rw [heq]; exact hP_neg_cI
    · exact lt_trans hP_neg_cI (hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt)
  obtain ⟨L, hL_lt, hL_neg⟩ :=
    exists_large_neg_eval_neg_of_odd hodd v_a (min (-c_I) r₁) hcI hc hβTp
  have hivt := intermediate_value_Icc hL_lt.le (Polynomial.continuousOn (p := φ.charpoly))
  obtain ⟨μ₁, hμ₁_mem, hμ₁_root⟩ := hivt ⟨hL_neg.le, hmin_pos.le⟩
  refine ⟨μ₁, ⟨le_trans hμ₁_mem.2 (min_le_left _ _),
    (Module.End.hasEigenvalue_iff_isRoot_charpoly φ μ₁).mpr hμ₁_root⟩, ?_⟩
  rintro μ ⟨hμ_le, heig⟩
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Polynomial.IsRoot.def] at heig
  rcases le_total μ (min (-c_I) r₁) with hle | hge
  · rcases lt_trichotomy μ μ₁ with h1 | rfl | h2
    · exact ((hmono hle hμ₁_mem.2 h1).ne (heig.trans hμ₁_root.symm)).elim
    · rfl
    · exact ((hmono hμ₁_mem.2 hle h2).ne (hμ₁_root.trans heig.symm)).elim
  · have hpos' : 0 < φ.charpoly.eval μ := by
      rcases eq_or_lt_of_le hμ_le with rfl | hlt_cI
      · exact hP_neg_cI
      · exact lt_trans hP_neg_cI (hanti ⟨hge, hlt_cI.le⟩ ⟨min_le_left _ _, le_rfl⟩ hlt_cI)
    exact (hpos'.ne' heig).elim

end MonotonicityHelpers

/-! ### Proposition 3.2: Eigenvalue signs in definite and indefinite regimes -/

/-- Proposition 3.2 (definite case, `virus2.tex`, Section 3.1, lines 765–773): for $n_E = 0$ and
$n_I \ge 1$, if the system is definite ($c > \tau_I p \beta T$), then $0$ is an eigenvalue of
`noEclipseEndo` and every nonzero real eigenvalue is strictly negative. -/
theorem eigenvalues_neg_of_isDefinite {n_I : ℕ} {β T τ_I p c v_a : ℝ} (hn : 1 ≤ n_I)
    (hβ : 0 < β) (hT : 0 < T) (hp : 0 < p) (hc : 0 < c) (hτ : 0 < τ_I)
    (hdef : IsDefinite τ_I p β T c) :
    Module.End.HasEigenvalue
        (noEclipseEndo n_I β T (infectiousRate n_I τ_I) p c v_a) 0 ∧
      ∀ μ : ℝ, μ ≠ 0 →
        Module.End.HasEigenvalue
          (noEclipseEndo n_I β T (infectiousRate n_I τ_I) p c v_a) μ → μ < 0 := by
  have hgt : β * T * p * τ_I < c := by rw [isDefinite_iff] at hdef; linarith
  refine ⟨hasEigenvalue_noEclipseEndo_zero _ _ _ _ _ _ _, fun μ hμ0 heig ↦ ?_⟩
  by_contra hnonneg; push Not at hnonneg
  exact (eval_charpoly_noEclipseEndo_on_Ici_neg_cI hn hβ hT hp hc hτ v_a).2.2 hgt |>.2
    μ (lt_of_le_of_ne hnonneg hμ0.symm) heig

/-- Proposition 3.2 (indefinite case, `virus2.tex`, Section 3.1, lines 765–773): for $n_E = 0$ and
$n_I \ge 1$, if the system is indefinite ($c < \tau_I p \beta T$), then $0$ is an eigenvalue of
`noEclipseEndo`, there is a unique positive real eigenvalue, and every other nonzero real
eigenvalue is strictly negative. -/
theorem exists_unique_pos_eigenvalue_of_isIndefinite {n_I : ℕ} {β T τ_I p c v_a : ℝ} (hn : 1 ≤ n_I)
    (hβ : 0 < β) (hT : 0 < T) (hp : 0 < p) (hc : 0 < c) (hτ : 0 < τ_I)
    (hindef : IsIndefinite τ_I p β T c) :
    Module.End.HasEigenvalue
        (noEclipseEndo n_I β T (infectiousRate n_I τ_I) p c v_a) 0 ∧
      ∃! μ_pos : ℝ, 0 < μ_pos ∧
        Module.End.HasEigenvalue
          (noEclipseEndo n_I β T (infectiousRate n_I τ_I) p c v_a) μ_pos := by
  have hlt : c < β * T * p * τ_I := by rw [isIndefinite_iff] at hindef; linarith
  exact ⟨hasEigenvalue_noEclipseEndo_zero _ _ _ _ _ _ _,
    (eval_charpoly_noEclipseEndo_on_Ici_neg_cI hn hβ hT hp hc hτ v_a).1 hlt |>.2⟩

/-- Proposition 3.2 (definite case) stated directly on `influenzaSliceEndo 0 n_I`. -/
theorem eigenvalues_influenzaSliceEndo_zero_neg_of_isDefinite {n_I : ℕ}
    {β T c_E τ_I p c v_a : ℝ} (hn : 1 ≤ n_I) (hβ : 0 < β) (hT : 0 < T) (hp : 0 < p)
    (hc : 0 < c) (hτ : 0 < τ_I) (hdef : IsDefinite τ_I p β T c) :
    Module.End.HasEigenvalue
        (influenzaSliceEndo 0 n_I β T c_E (infectiousRate n_I τ_I) p c v_a) 0 ∧
      ∀ μ : ℝ, μ ≠ 0 →
        Module.End.HasEigenvalue
          (influenzaSliceEndo 0 n_I β T c_E (infectiousRate n_I τ_I) p c v_a) μ → μ < 0 := by
  obtain ⟨h0, hneg⟩ := eigenvalues_neg_of_isDefinite (v_a := v_a) hn hβ hT hp hc hτ hdef
  refine ⟨(hasEigenvalue_influenzaSliceEndo_zero_iff n_I β T c_E
      (infectiousRate n_I τ_I) p c v_a 0).mpr h0, fun μ hμ heig ↦ ?_⟩
  exact hneg μ hμ ((hasEigenvalue_influenzaSliceEndo_zero_iff n_I β T c_E
    (infectiousRate n_I τ_I) p c v_a μ).mp heig)

/-- Proposition 3.2 (indefinite case) stated directly on `influenzaSliceEndo 0 n_I`. -/
theorem exists_unique_pos_eigenvalue_influenzaSliceEndo_zero_of_isIndefinite {n_I : ℕ}
    {β T c_E τ_I p c v_a : ℝ} (hn : 1 ≤ n_I) (hβ : 0 < β) (hT : 0 < T) (hp : 0 < p)
    (hc : 0 < c) (hτ : 0 < τ_I) (hindef : IsIndefinite τ_I p β T c) :
    Module.End.HasEigenvalue
        (influenzaSliceEndo 0 n_I β T c_E (infectiousRate n_I τ_I) p c v_a) 0 ∧
      ∃! μ_pos : ℝ, 0 < μ_pos ∧
        Module.End.HasEigenvalue
          (influenzaSliceEndo 0 n_I β T c_E (infectiousRate n_I τ_I) p c v_a) μ_pos := by
  obtain ⟨h0, ⟨μ_pos, ⟨hpos, heig⟩, huniq⟩⟩ :=
    exists_unique_pos_eigenvalue_of_isIndefinite (v_a := v_a) hn hβ hT hp hc hτ hindef
  refine ⟨(hasEigenvalue_influenzaSliceEndo_zero_iff n_I β T c_E
      (infectiousRate n_I τ_I) p c v_a 0).mpr h0,
    ⟨μ_pos, ⟨hpos, (hasEigenvalue_influenzaSliceEndo_zero_iff n_I β T c_E
      (infectiousRate n_I τ_I) p c v_a μ_pos).mpr heig⟩, ?_⟩⟩
  rintro μ ⟨hμpos, hμeig⟩
  exact huniq μ ⟨hμpos, (hasEigenvalue_influenzaSliceEndo_zero_iff n_I β T c_E
    (infectiousRate n_I τ_I) p c v_a μ).mp hμeig⟩

/-! ### Tables 1 and 2: Complete nine-cell real eigenvalue classification -/

/-- Table 1 (`\label{tablazat_1}`, Row 1: $c < \beta T p \tau_I$, `virus2.tex`, lines 776–793):
for even $n_I \ge 2$ in the indefinite regime, the real eigenvalues on $[-c_I, \infty)$ are
$0$ and a unique positive eigenvalue $\mu_+ > 0$; on $(-\infty, -c_I)$ there are none if
$c_I^2 - c c_I \ge \beta T p$ (Columns 1–2) and at most two distinct eigenvalues if
$c_I^2 - c c_I < \beta T p$ (Column 3). -/
theorem even_spectrum_table_subcritical {n_I : ℕ} {β T τ_I p c v_a : ℝ} (hn : 1 ≤ n_I)
    (heven : Even n_I) (hβ : 0 < β) (hT : 0 < T) (hp : 0 < p) (hc : 0 < c) (hτ : 0 < τ_I)
    (hlt : c < β * T * p * τ_I) :
    let c_I := infectiousRate n_I τ_I
    let φ := noEclipseEndo n_I β T c_I p c v_a
    Module.End.HasEigenvalue φ 0 ∧
      (∀ μ ∈ Set.Icc (-c_I) 0, μ ≠ 0 → ¬ Module.End.HasEigenvalue φ μ) ∧
      (∃! μ_pos : ℝ, 0 < μ_pos ∧ Module.End.HasEigenvalue φ μ_pos) ∧
      EvenNegSubThresholdSpec n_I β T c_I p c v_a := by
  intro c_I φ
  have hcI : 0 < c_I := infectiousRate_pos (by omega) hτ
  have hβTp : 0 < β * T * p := mul_pos (mul_pos hβ hT) hp
  obtain ⟨hIcc, hpos⟩ := (eval_charpoly_noEclipseEndo_on_Ici_neg_cI hn hβ hT hp hc hτ v_a).1 hlt
  refine ⟨hasEigenvalue_noEclipseEndo_zero _ _ _ _ _ _ _, fun μ hμ hμ0 heig ↦ ?_, hpos,
    eval_charpoly_noEclipseEndo_lt_neg_cI_even hn heven hcI hc hβTp v_a⟩
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Polynomial.IsRoot.def] at heig
  exact (hIcc μ hμ hμ0).ne' heig

/-- Table 1 (`\label{tablazat_1}`, Row 2: $c = \beta T p \tau_I$, `virus2.tex`, lines 776–793):
for even $n_I \ge 2$ at the threshold, $0$ is the unique eigenvalue on $[-c_I, \infty)$, and on
$(-\infty, -c_I)$ there are none when $c_I^2 - c c_I \ge \beta T p$ and at most two when
$c_I^2 - c c_I < \beta T p$. -/
theorem even_spectrum_table_threshold {n_I : ℕ} {β T τ_I p c v_a : ℝ} (hn : 1 ≤ n_I)
    (heven : Even n_I) (hβ : 0 < β) (hT : 0 < T) (hp : 0 < p) (hc : 0 < c) (hτ : 0 < τ_I)
    (heq : c = β * T * p * τ_I) :
    let c_I := infectiousRate n_I τ_I
    let φ := noEclipseEndo n_I β T c_I p c v_a
    (∀ μ ∈ Set.Ici (-c_I), Module.End.HasEigenvalue φ μ ↔ μ = 0) ∧
      EvenNegSubThresholdSpec n_I β T c_I p c v_a := by
  intro c_I φ
  have hcI : 0 < c_I := infectiousRate_pos (by omega) hτ
  have hβTp : 0 < β * T * p := mul_pos (mul_pos hβ hT) hp
  exact ⟨(eval_charpoly_noEclipseEndo_on_Ici_neg_cI hn hβ hT hp hc hτ v_a).2.1 heq,
    eval_charpoly_noEclipseEndo_lt_neg_cI_even hn heven hcI hc hβTp v_a⟩

/-- Table 1 (`\label{tablazat_1}`, Row 3: $c > \beta T p \tau_I$, `virus2.tex`, lines 776–793):
for even $n_I \ge 2$ in the definite regime, the real eigenvalues on $[-c_I, \infty)$ are $0$ and
a unique eigenvalue $\mu_- \in (-c_I, 0)$, while on $(-\infty, -c_I)$ there are none when
$c_I^2 - c c_I \ge \beta T p$ and at most two when $c_I^2 - c c_I < \beta T p$. -/
theorem even_spectrum_table_supercritical {n_I : ℕ} {β T τ_I p c v_a : ℝ} (hn : 1 ≤ n_I)
    (heven : Even n_I) (hβ : 0 < β) (hT : 0 < T) (hp : 0 < p) (hc : 0 < c) (hτ : 0 < τ_I)
    (hgt : β * T * p * τ_I < c) :
    let c_I := infectiousRate n_I τ_I
    let φ := noEclipseEndo n_I β T c_I p c v_a
    Module.End.HasEigenvalue φ 0 ∧
      (∃! μ_neg : ℝ, μ_neg ∈ Set.Ioo (-c_I) 0 ∧ Module.End.HasEigenvalue φ μ_neg) ∧
      (∀ μ : ℝ, 0 < μ → ¬ Module.End.HasEigenvalue φ μ) ∧
      EvenNegSubThresholdSpec n_I β T c_I p c v_a := by
  intro c_I φ
  have hcI : 0 < c_I := infectiousRate_pos (by omega) hτ
  have hβTp : 0 < β * T * p := mul_pos (mul_pos hβ hT) hp
  obtain ⟨hneg, hnopos⟩ := (eval_charpoly_noEclipseEndo_on_Ici_neg_cI hn hβ hT hp hc hτ v_a).2.2 hgt
  exact ⟨hasEigenvalue_noEclipseEndo_zero _ _ _ _ _ _ _, hneg, hnopos,
    eval_charpoly_noEclipseEndo_lt_neg_cI_even hn heven hcI hc hβTp v_a⟩

private lemma eval_charpoly_noEclipseEndo_strict_lt_neg_cI_odd {n_I : ℕ} (hn : 1 ≤ n_I)
    (hodd : Odd n_I) {β T c_I p c : ℝ} (hcI : 0 < c_I) (hc : 0 < c) (hβTp : 0 < β * T * p)
    (v_a : ℝ) :
    ∃! μ₁ : ℝ, μ₁ < -c_I ∧
      Module.End.HasEigenvalue (noEclipseEndo n_I β T c_I p c v_a) μ₁ := by
  obtain ⟨μ₁, ⟨hμ₁_le, hμ₁_eig⟩, hμ₁_uniq⟩ :=
    eval_charpoly_noEclipseEndo_lt_neg_cI_odd hn hodd hcI hc hβTp v_a
  have hμ₁_lt : μ₁ < -c_I := lt_of_le_of_ne hμ₁_le (by
    rintro rfl
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Polynomial.IsRoot.def,
      eval_charpoly_noEclipseEndo, add_neg_cancel, zero_pow (by omega),
      zero_mul, zero_mul, zero_add, sub_zero] at hμ₁_eig
    exact (mul_pos hβTp (pow_pos hcI n_I)).ne' hμ₁_eig)
  exact ⟨μ₁, ⟨hμ₁_lt, hμ₁_eig⟩, fun μ ⟨hμ_lt, hμ_eig⟩ ↦ hμ₁_uniq μ ⟨hμ_lt.le, hμ_eig⟩⟩

/-- Table 2 (`\label{tablazat_2}`, Row 1: $c < \beta T p \tau_I$, `virus2.tex`, lines 795–815):
for odd $n_I \ge 1$ in the indefinite regime, there is a unique eigenvalue $\mu_1 < -c_I$, no
eigenvalues in $[-c_I, 0)$, the eigenvalue $0$, and a unique positive eigenvalue $\mu_+ > 0$
(across all three columns). -/
theorem odd_spectrum_table_subcritical {n_I : ℕ} {β T τ_I p c v_a : ℝ} (hn : 1 ≤ n_I)
    (hodd : Odd n_I) (hβ : 0 < β) (hT : 0 < T) (hp : 0 < p) (hc : 0 < c) (hτ : 0 < τ_I)
    (hlt : c < β * T * p * τ_I) :
    let c_I := infectiousRate n_I τ_I
    let φ := noEclipseEndo n_I β T c_I p c v_a
    (∃! μ₁ : ℝ, μ₁ < -c_I ∧ Module.End.HasEigenvalue φ μ₁) ∧
      (∀ μ ∈ Set.Icc (-c_I) 0, μ ≠ 0 → ¬ Module.End.HasEigenvalue φ μ) ∧
      Module.End.HasEigenvalue φ 0 ∧
      (∃! μ_pos : ℝ, 0 < μ_pos ∧ Module.End.HasEigenvalue φ μ_pos) := by
  intro c_I φ
  have hcI : 0 < c_I := infectiousRate_pos (by omega) hτ
  have hβTp : 0 < β * T * p := mul_pos (mul_pos hβ hT) hp
  obtain ⟨hIcc, hpos⟩ := (eval_charpoly_noEclipseEndo_on_Ici_neg_cI hn hβ hT hp hc hτ v_a).1 hlt
  refine ⟨eval_charpoly_noEclipseEndo_strict_lt_neg_cI_odd hn hodd hcI hc hβTp v_a,
    fun μ hμ hμ0 heig ↦ ?_, hasEigenvalue_noEclipseEndo_zero _ _ _ _ _ _ _, hpos⟩
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Polynomial.IsRoot.def] at heig
  exact (hIcc μ hμ hμ0).ne' heig

/-- Table 2 (`\label{tablazat_2}`, Row 2: $c = \beta T p \tau_I$, `virus2.tex`, lines 795–815):
for odd $n_I \ge 1$ at the threshold, the real eigenvalues are a unique $\mu_1 < -c_I$ and $0$
(across all three columns). -/
theorem odd_spectrum_table_threshold {n_I : ℕ} {β T τ_I p c v_a : ℝ} (hn : 1 ≤ n_I)
    (hodd : Odd n_I) (hβ : 0 < β) (hT : 0 < T) (hp : 0 < p) (hc : 0 < c) (hτ : 0 < τ_I)
    (heq : c = β * T * p * τ_I) :
    let c_I := infectiousRate n_I τ_I
    let φ := noEclipseEndo n_I β T c_I p c v_a
    (∃! μ₁ : ℝ, μ₁ < -c_I ∧ Module.End.HasEigenvalue φ μ₁) ∧
      (∀ μ ∈ Set.Ici (-c_I), Module.End.HasEigenvalue φ μ ↔ μ = 0) := by
  intro c_I φ
  have hcI : 0 < c_I := infectiousRate_pos (by omega) hτ
  have hβTp : 0 < β * T * p := mul_pos (mul_pos hβ hT) hp
  exact ⟨eval_charpoly_noEclipseEndo_strict_lt_neg_cI_odd hn hodd hcI hc hβTp v_a,
    (eval_charpoly_noEclipseEndo_on_Ici_neg_cI hn hβ hT hp hc hτ v_a).2.1 heq⟩

/-- Table 2 (`\label{tablazat_2}`, Row 3: $c > \beta T p \tau_I$, `virus2.tex`, lines 795–815):
for odd $n_I \ge 1$ in the definite regime, the real eigenvalues are a unique $\mu_1 < -c_I$, a
unique $\mu_- \in (-c_I, 0)$, and $0$ (across all three columns). -/
theorem odd_spectrum_table_supercritical {n_I : ℕ} {β T τ_I p c v_a : ℝ} (hn : 1 ≤ n_I)
    (hodd : Odd n_I) (hβ : 0 < β) (hT : 0 < T) (hp : 0 < p) (hc : 0 < c) (hτ : 0 < τ_I)
    (hgt : β * T * p * τ_I < c) :
    let c_I := infectiousRate n_I τ_I
    let φ := noEclipseEndo n_I β T c_I p c v_a
    (∃! μ₁ : ℝ, μ₁ < -c_I ∧ Module.End.HasEigenvalue φ μ₁) ∧
      (∃! μ_neg : ℝ, μ_neg ∈ Set.Ioo (-c_I) 0 ∧ Module.End.HasEigenvalue φ μ_neg) ∧
      Module.End.HasEigenvalue φ 0 ∧
      (∀ μ : ℝ, 0 < μ → ¬ Module.End.HasEigenvalue φ μ) := by
  intro c_I φ
  have hcI : 0 < c_I := infectiousRate_pos (by omega) hτ
  have hβTp : 0 < β * T * p := mul_pos (mul_pos hβ hT) hp
  obtain ⟨hneg, hnopos⟩ := (eval_charpoly_noEclipseEndo_on_Ici_neg_cI hn hβ hT hp hc hτ v_a).2.2 hgt
  exact ⟨eval_charpoly_noEclipseEndo_strict_lt_neg_cI_odd hn hodd hcI hc hβTp v_a,
    hneg, hasEigenvalue_noEclipseEndo_zero _ _ _ _ _ _ _, hnopos⟩

/-! ### Proposition 3.3: Algebraic multiplicity of real eigenvalues -/

section RootMultHelpers

private lemma rootMultiplicity_eq_one_of_isRoot_of_deriv_ne_zero {P : ℝ[X]} {μ : ℝ}
    (hP : P ≠ 0) (hroot : P.IsRoot μ) (hderiv : P.derivative.eval μ ≠ 0) :
    P.rootMultiplicity μ = 1 := by
  obtain ⟨Q, hfac, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP μ
  have hQμ : Q.eval μ ≠ 0 := by rwa [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def] at hndvd
  set k := P.rootMultiplicity μ
  have hk_ne : k ≠ 0 := by
    intro hk0
    have hev := congrArg (Polynomial.eval μ) hfac
    rw [hk0, pow_zero, one_mul] at hev
    exact hQμ (hev.symm.trans hroot)
  have hk_lt : k < 2 := by
    by_contra hk2; push Not at hk2
    obtain ⟨m, hm⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have hd := congrArg (fun R : ℝ[X] ↦ R.derivative.eval μ) hfac
    rw [hm] at hd
    simp only [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
      sub_zero, mul_one, eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self,
      zero_pow (by omega : m + 2 - 1 ≠ 0), zero_pow (by omega : m + 2 ≠ 0),
      zero_mul, mul_zero, add_zero] at hd
    exact hderiv hd
  omega

end RootMultHelpers

/-- Proposition 3.3 (`virus2.tex`, Section 3.1, lines 818–825): for $n_I \ge 1$ and positive
parameters $\beta, T, p, c, \tau_I > 0$, the algebraic multiplicity
`Polynomial.rootMultiplicity μ (noEclipseEndo ...).charpoly` of every real eigenvalue $\mu$ equals
$1$, except possibly when $2 \mid n_I$ with $\mu < -c_I$ or when $c = \beta T p \tau_I$ with
$\mu = 0$. -/
theorem rootMultiplicity_charpoly_eq_one_of_ne {n_I : ℕ} {β T τ_I p c v_a μ : ℝ}
    (hn : 1 ≤ n_I) (hβ : 0 < β) (hT : 0 < T) (hp : 0 < p) (hc : 0 < c) (hτ : 0 < τ_I)
    (heig : Module.End.HasEigenvalue
      (noEclipseEndo n_I β T (infectiousRate n_I τ_I) p c v_a) μ)
    (hnot_even_neg : ¬ (Even n_I ∧ μ < -infectiousRate n_I τ_I))
    (hnot_thresh_zero : ¬ (c = β * T * p * τ_I ∧ μ = 0)) :
    Polynomial.rootMultiplicity μ
      (noEclipseEndo n_I β T (infectiousRate n_I τ_I) p c v_a).charpoly = 1 := by
  let c_I := infectiousRate n_I τ_I
  let φ := noEclipseEndo n_I β T c_I p c v_a
  have hcI : 0 < c_I := infectiousRate_pos (by omega) hτ
  have hβTp : 0 < β * T * p := mul_pos (mul_pos hβ hT) hp
  have hroot : φ.charpoly.IsRoot μ := (Module.End.hasEigenvalue_iff_isRoot_charpoly φ μ).mp heig
  have hP_neg_cI : 0 < φ.charpoly.eval (-c_I) := by
    rw [eval_charpoly_noEclipseEndo, add_neg_cancel, zero_pow (by omega),
      zero_mul, zero_mul, zero_add, sub_zero]
    exact mul_pos hβTp (pow_pos hcI n_I)
  have hP_ne : φ.charpoly ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (-c_I)) h0
    rw [Polynomial.eval_zero] at hev
    exact hP_neg_cI.ne' hev
  refine rootMultiplicity_eq_one_of_isRoot_of_deriv_ne_zero hP_ne hroot ?_
  rw [← Polynomial.deriv, deriv_eval_charpoly_noEclipseEndo hn]
  have hcI_add : c_I + μ ≠ 0 := add_ne_zero_of_hasEigenvalue_noEclipseEndo hn hcI hβTp heig
  refine mul_ne_zero (pow_ne_zero (n_I - 1) hcI_add) ?_
  set r₁ := critRoot₁ n_I β T c_I p c
  set r₂ := critRoot₂ n_I β T c_I p c
  have h12 : r₁ < r₂ := critRoot₁_lt_critRoot₂ hn hc hβTp.le
  have hn2_ne : (n_I + 2 : ℝ) ≠ 0 := by
    have : (0 : ℝ) ≤ n_I := Nat.cast_nonneg n_I; linarith
  rw [derivQuadEval_eq_mul_roots hn hc hβTp.le]
  refine mul_ne_zero (mul_ne_zero hn2_ne ?_) ?_
  · intro hμ1
    have hμ_eq : μ = r₁ := sub_eq_zero.mp hμ1
    subst hμ_eq
    rcases le_or_gt (β * T * p) (c_I ^ 2 - c * c_I) with hge | hlt
    · have hneg_cI_le : -c_I ≤ r₁ := by
        rcases lt_or_eq_of_le hge with hgt | heq
        · exact ((critRoot_neg_cI_order hn hcI hc hβTp.le).1 hgt).1.le
        · exact ((critRoot_neg_cI_order hn hcI hc hβTp.le).2.1 heq).1.le
      have hmono : StrictMonoOn (fun x ↦ φ.charpoly.eval x) (Set.Icc (-c_I) r₁) := by
        refine eval_charpoly_strictMonoOn_of_derivQuad_pos hn β T c_I p c v_a
          (convex_Icc _ _) ?_
        intro x hx; rw [interior_Icc] at hx
        have hbase : 0 < (c_I + x) ^ (n_I - 1) := pow_pos (by linarith [hx.1]) (n_I - 1)
        rw [derivQuadEval_eq_mul_roots hn hc hβTp.le]
        exact mul_pos hbase (mul_pos_of_neg_of_neg
          (mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr hx.2))
          (sub_neg.mpr (lt_trans hx.2 h12)))
      rcases eq_or_lt_of_le hneg_cI_le with heq | hlt'
      · rw [← heq] at hroot; exact hP_neg_cI.ne' hroot
      · exact (lt_trans hP_neg_cI (hmono ⟨le_rfl, hneg_cI_le⟩ ⟨hneg_cI_le, le_rfl⟩ hlt')).ne' hroot
    · obtain ⟨hr₁_lt, hneg_cI_lt⟩ := (critRoot_neg_cI_order hn hcI hc hβTp.le).2.2 hlt
      rcases Nat.even_or_odd n_I with heven | hodd
      · exact hnot_even_neg ⟨heven, hr₁_lt⟩
      · have hanti : StrictAntiOn (fun x ↦ φ.charpoly.eval x) (Set.Icc r₁ (-c_I)) := by
          refine eval_charpoly_strictAntiOn_of_derivQuad_neg hn β T c_I p c v_a
            (convex_Icc _ _) ?_
          intro x hx; rw [interior_Icc] at hx
          have hbase : 0 < (c_I + x) ^ (n_I - 1) :=
            pow_sub_one_pos_of_odd hodd (by linarith [hx.2])
          rw [derivQuadEval_eq_mul_roots hn hc hβTp.le]
          exact mul_neg_of_pos_of_neg hbase (mul_neg_of_pos_of_neg
            (mul_pos (by linarith) (sub_pos.mpr hx.1))
            (sub_neg.mpr (lt_trans hx.2 hneg_cI_lt)))
        exact (lt_trans hP_neg_cI (hanti ⟨le_rfl, hr₁_lt.le⟩ ⟨hr₁_lt.le, le_rfl⟩ hr₁_lt)).ne'
          hroot
  · intro hμ2
    have hμ_eq : μ = r₂ := sub_eq_zero.mp hμ2
    subst hμ_eq
    have hsign2 := critRoot₂_sign_of_compare (n_I := n_I) (β := β) (T := T) (τ_I := τ_I)
      (p := p) (c := c) hn hτ hc hβTp.le
    rcases lt_trichotomy c (β * T * p * τ_I) with hlt | heq | hgt
    · have hr₂_pos : 0 < r₂ := hsign2.1 hlt
      obtain ⟨hIcc, _⟩ := (eval_charpoly_noEclipseEndo_on_Ici_neg_cI hn hβ hT hp hc hτ v_a).1 hlt
      have h0_mem : (0 : ℝ) ∈ Set.Icc (max (-c_I) r₁) r₂ :=
        ⟨max_le (by linarith) (critRoot₁_lt_zero hn hcI hc hβTp.le).le, hr₂_pos.le⟩
      have hm₁_lt : max (-c_I) r₁ < r₂ := max_lt (by linarith) h12
      have hanti : StrictAntiOn (fun x ↦ φ.charpoly.eval x) (Set.Icc (max (-c_I) r₁) r₂) := by
        refine eval_charpoly_strictAntiOn_of_derivQuad_neg hn β T c_I p c v_a
          (convex_Icc _ _) ?_
        intro x hx; rw [interior_Icc] at hx
        have hbase : 0 < (c_I + x) ^ (n_I - 1) :=
          pow_pos (by linarith [le_max_left (-c_I) r₁, hx.1]) (n_I - 1)
        have hr₁_lt : r₁ < x := lt_of_le_of_lt (le_max_right (-c_I) r₁) hx.1
        rw [derivQuadEval_eq_mul_roots hn hc hβTp.le]
        exact mul_neg_of_pos_of_neg hbase (mul_neg_of_pos_of_neg
          (mul_pos (by linarith) (sub_pos.mpr hr₁_lt)) (sub_neg.mpr hx.2))
      have hP0 : φ.charpoly.eval 0 = 0 := by rw [eval_charpoly_noEclipseEndo]; ring
      have hneg : φ.charpoly.eval r₂ < 0 := by
        rw [← hP0]; exact hanti h0_mem ⟨hm₁_lt.le, le_rfl⟩ hr₂_pos
      exact hneg.ne hroot
    · exact hnot_thresh_zero ⟨heq, hsign2.2.1 heq⟩
    · have hr₂_neg : r₂ < 0 := hsign2.2.2 hgt
      have hmono : StrictMonoOn (fun x ↦ φ.charpoly.eval x) (Set.Ici r₂) := by
        refine eval_charpoly_strictMonoOn_of_derivQuad_pos hn β T c_I p c v_a (convex_Ici _) ?_
        intro x hx; rw [interior_Ici] at hx
        have hbase : 0 < (c_I + x) ^ (n_I - 1) := by
          have : -c_I ≤ r₂ := le_trans (by
            rcases lt_trichotomy (c_I ^ 2 - c * c_I) (β * T * p) with h1 | h2 | h3
            · exact ((critRoot_neg_cI_order hn hcI hc hβTp.le).2.2 h1).2.le
            · rw [((critRoot_neg_cI_order hn hcI hc hβTp.le).2.1 h2.symm).1]; exact h12.le
            · exact le_trans ((critRoot_neg_cI_order hn hcI hc hβTp.le).1 h3).1.le h12.le) le_rfl
          have hx' : r₂ < x := hx
          exact pow_pos (by linarith [hx']) (n_I - 1)
        rw [derivQuadEval_eq_mul_roots hn hc hβTp.le]
        exact mul_pos hbase (mul_pos (mul_pos (by linarith) (sub_pos.mpr (lt_trans h12 hx)))
          (sub_pos.mpr hx))
      have hP0 : φ.charpoly.eval 0 = 0 := by rw [eval_charpoly_noEclipseEndo]; ring
      have hneg : φ.charpoly.eval r₂ < 0 := by
        rw [← hP0]; exact hmono le_rfl hr₂_neg.le hr₂_neg
      exact hneg.ne hroot

/-- Proposition 3.3 (threshold addendum, `virus2.tex`, Section 3.1, lines 818–825): at the
bifurcation threshold $c = \beta T p \tau_I$ with $n_I \ge 1$ and $c, \tau_I > 0$, the algebraic
multiplicity of the eigenvalue $0$ equals $2$. -/
theorem rootMultiplicity_charpoly_zero_eq_two {n_I : ℕ} {β T τ_I p c v_a : ℝ} (hn : 1 ≤ n_I)
    (hc : 0 < c) (hτ : 0 < τ_I) (heq : c = β * T * p * τ_I) :
    Polynomial.rootMultiplicity 0
      (noEclipseEndo n_I β T (infectiousRate n_I τ_I) p c v_a).charpoly = 2 := by
  let c_I := infectiousRate n_I τ_I
  let φ := noEclipseEndo n_I β T c_I p c v_a
  have hcI : 0 < c_I := infectiousRate_pos (by omega) hτ
  have hβTp : 0 < β * T * p := by
    have hpos : 0 < β * T * p * τ_I := by linarith
    exact pos_of_mul_pos_left hpos hτ.le
  have hP_neg_cI : 0 < φ.charpoly.eval (-c_I) := by
    rw [eval_charpoly_noEclipseEndo, add_neg_cancel, zero_pow (by omega),
      zero_mul, zero_mul, zero_add, sub_zero]
    exact mul_pos hβTp (pow_pos hcI n_I)
  have hP_ne : φ.charpoly ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (-c_I)) h0
    rw [Polynomial.eval_zero] at hev
    exact hP_neg_cI.ne' hev
  obtain ⟨Q, hfac, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    φ.charpoly hP_ne 0
  rw [map_zero, sub_zero] at hfac hndvd
  have hQ0 : Q.eval 0 ≠ 0 := by
    intro h0
    exact hndvd (Polynomial.X_dvd_iff.mpr ((Polynomial.coeff_zero_eq_eval_zero Q).trans h0))
  set k := φ.charpoly.rootMultiplicity 0
  have hk_ne0 : k ≠ 0 := by
    intro hk0
    have hev := congrArg (Polynomial.eval 0) hfac
    rw [hk0, pow_zero, one_mul, eval_charpoly_noEclipseEndo] at hev
    ring_nf at hev
    exact hQ0 hev.symm
  have hk_ne1 : k ≠ 1 := by
    intro hk1
    have hd := congrArg (fun R : ℝ[X] ↦ R.derivative.eval 0) hfac
    rw [hk1] at hd
    simp only [pow_one, derivative_mul, derivative_X, one_mul, eval_add, eval_mul, eval_X,
      zero_mul, add_zero] at hd
    rw [← Polynomial.deriv, deriv_eval_charpoly_noEclipseEndo hn, derivQuadEval_zero _ _ _ hτ.ne',
      heq, sub_self, mul_zero, mul_zero] at hd
    exact hQ0 hd.symm
  have hk_lt3 : k < 3 := by
    by_contra hk3; push Not at hk3
    obtain ⟨m, hm⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
    have hd2 := congrArg (fun R : ℝ[X] ↦ R.derivative.derivative.eval 0) hfac
    rw [hm] at hd2
    simp only [derivative_add, derivative_mul, derivative_C, derivative_X_pow, zero_mul,
      zero_add, eval_add, eval_mul, eval_pow, eval_X, zero_pow (by omega : m + 3 ≠ 0),
      zero_pow (by omega : m + 3 - 1 ≠ 0), zero_pow (by omega : m + 3 - 1 - 1 ≠ 0),
      mul_zero, add_zero] at hd2
    obtain ⟨r, rfl⟩ : ∃ r, n_I = r + 1 := ⟨n_I - 1, by omega⟩
    have hderiv_eq : φ.charpoly.derivative.derivative.eval 0 =
        c_I ^ r * (c * (r + 1 + 1 : ℝ) + 2 * c_I) := by
      let Qpoly : ℝ[X] := C ((r + 1 + 2 : ℝ)) * X ^ 2 +
        C (c * (r + 1 + 1 : ℝ) + 2 * c_I) * X + C (c * c_I - β * T * p * (r + 1 : ℝ))
      have hderiv_poly : φ.charpoly.derivative = (C c_I + X) ^ r * Qpoly := by
        apply Polynomial.funext
        intro x
        rw [← Polynomial.deriv, deriv_eval_charpoly_noEclipseEndo hn]
        simp only [Nat.add_sub_cancel, eval_mul, eval_pow, eval_add, eval_C, eval_X, Qpoly,
          derivQuadEval, Nat.cast_add, Nat.cast_one]
      have hQ0' : Qpoly.eval 0 = 0 := by
        have hq : Qpoly.eval 0 = derivQuadEval (r + 1) β T c_I p c 0 := by
          simp only [Qpoly, derivQuadEval, eval_add, eval_mul, eval_pow, eval_C, eval_X,
            Nat.cast_add, Nat.cast_one]
        rw [hq, derivQuadEval_zero _ _ _ hτ.ne', heq, sub_self, mul_zero]
      have hQd0 : Qpoly.derivative.eval 0 = c * (r + 1 + 1 : ℝ) + 2 * c_I := by
        simp [Qpoly]
      rw [hderiv_poly]
      rcases r with _ | s
      · simp only [pow_zero, one_mul, hQd0]
      · simp only [derivative_mul, derivative_pow, derivative_add, derivative_C, derivative_X,
          zero_add, mul_one, Nat.add_sub_cancel, eval_add, eval_mul, eval_pow, eval_C, eval_X,
          add_zero, hQ0', mul_zero, zero_add, hQd0]
    rw [hderiv_eq] at hd2
    have hpos2 : 0 < c_I ^ r * (c * (r + 1 + 1 : ℝ) + 2 * c_I) := by
      have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      exact mul_pos (pow_pos hcI r) (by nlinarith)
    exact hpos2.ne' hd2
  omega

end Papers.arxiv_2110_02790
