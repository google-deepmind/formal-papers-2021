module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stéphane Fischler, "Linear independence of
   odd zeta values using Siegel's lemma", arXiv:2109.10136 (v3), https://arxiv.org/abs/2109.10136,
   DOI: https://doi.org/10.1112/jlms.70535. Original paper copyright (c) 2026 Stéphane Fischler,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2109_10136.LaurentRemainder
public import Papers.arxiv_2109_10136.PolylogAnalytic

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Polylogarithm Expansions and Termwise Iterated Derivatives

This module formalizes the rational polynomials $V_p^{[\infty]}(z)$, $V_p^{[0]}(z)$, and $V_p(z)$,
the exterior, interior, and symmetrized series $S_{n,p}^{[\infty]}(z)$, $S_{n,p}^{[0]}(z)$, and
$S_{n,p}(z)$, their analytic closed forms in terms of `TauCeti.Polylog.polylog` and
`Papers.arxiv_2109_10136.polylogSym`, the polylogarithm expansion on $|z| = 1$, $z \neq 1$, and
termwise iterated derivative formulas on the boundary $|z| = 1$, $z \neq 1$. All declarations in
this module are proved under standard Lean axioms.

## Main declarations

- **Polylogarithm expansions**:
  `Papers.arxiv_2109_10136.polyVInf`, `Papers.arxiv_2109_10136.polyVInf_def`,
  `Papers.arxiv_2109_10136.natDegree_polyVInf_le`,
  `Papers.arxiv_2109_10136.natDegree_polyVInf_le_add`,
  `Papers.arxiv_2109_10136.polyVZero`, `Papers.arxiv_2109_10136.polyVZero_def`,
  `Papers.arxiv_2109_10136.natDegree_polyVZero_le`,
  `Papers.arxiv_2109_10136.polyV`, `Papers.arxiv_2109_10136.polyV_def`,
  `Papers.arxiv_2109_10136.natDegree_polyV_le`,
  `Papers.arxiv_2109_10136.seriesInf`, `Papers.arxiv_2109_10136.seriesInf_def`,
  `Papers.arxiv_2109_10136.seriesZero`, `Papers.arxiv_2109_10136.seriesZero_def`,
  `Papers.arxiv_2109_10136.seriesSym`, `Papers.arxiv_2109_10136.seriesSym_def`,
  `Papers.arxiv_2109_10136.seriesInfClosed`, `Papers.arxiv_2109_10136.seriesInfClosed_def`,
  `Papers.arxiv_2109_10136.seriesZeroClosed`, `Papers.arxiv_2109_10136.seriesZeroClosed_def`,
  `Papers.arxiv_2109_10136.seriesSymClosed`, `Papers.arxiv_2109_10136.seriesSymClosed_def`,
  `Papers.arxiv_2109_10136.seriesSymClosed_eq_sub`,
  `Papers.arxiv_2109_10136.analyticAt_seriesInfClosed`,
  `Papers.arxiv_2109_10136.analyticAt_seriesZeroClosed`,
  `Papers.arxiv_2109_10136.analyticAt_seriesSymClosed`,
  `Papers.arxiv_2109_10136.summable_seriesInf_terms`,
  `Papers.arxiv_2109_10136.summable_seriesZero_terms`,
  `Papers.arxiv_2109_10136.seriesInf_eq_closed`,
  `Papers.arxiv_2109_10136.seriesZero_eq_closed`,
  `Papers.arxiv_2109_10136.seriesSym_eq_closed`,
  `Papers.arxiv_2109_10136.lemma_four_polylog_expansion`.
- **Termwise iterated derivatives for asymptotic estimates**:
  `Papers.arxiv_2109_10136.summable_iteratedDeriv_seriesInf_terms`,
  `Papers.arxiv_2109_10136.iteratedDeriv_seriesInfClosed`,
  `Papers.arxiv_2109_10136.summable_iteratedDeriv_seriesZero_terms`,
  `Papers.arxiv_2109_10136.iteratedDeriv_seriesZeroClosed`,
  `Papers.arxiv_2109_10136.iteratedDeriv_seriesSymClosed`.

## Source correspondence

- `siegel_arxiv_v3.tex` (`arXiv:2109.10136v3`):
  - Sections 4.1–4.2 (Lemma 4, lines 1134–1294): polylogarithm expansions of $S_{n,p}^{[\infty]}$,
    $S_{n,p}^{[0]}$, and $S_{n,p}$, and degree bounds on $V_p^{[\infty]}$, $V_p^{[0]}$, $V_p$.
  - Section 4.4 (Lemma 6, lines 1353–1448): termwise iterated derivatives of the
    analytic polylogarithm expansions at $|z| = 1$, $z \neq 1$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2109_10136

open Filter Set
open scoped Topology

/-! ### Part 1: Polylogarithm Expansions `S_{n,p}^{[∞]}`, `S_{n,p}^{[0]}`, and `S_{n,p}` -/

section PolylogExpansions

/-- The rational polynomial $V_p^{[\infty]}(z)$ in the expansion of $S_{n,p}^{[\infty]}(z)$. -/
noncomputable def polyVInf (a n rn p : ℕ) (c : ℕ → ℕ → ℤ) : Polynomial ℚ :=
  - ∑ i ∈ Finset.Icc 1 a, ∑ j ∈ Finset.range (n + 1),
      Polynomial.C ((c i j : ℚ) * (-1 : ℚ) ^ p * (i.ascFactorial p : ℚ)) *
        ∑ t ∈ Finset.range (rn + j),
          Polynomial.monomial t (1 / ((rn + j - t : ℚ) ^ (i + p)))

/-- Definitional unfolding of `Papers.arxiv_2109_10136.polyVInf`. -/
theorem polyVInf_def (a n rn p : ℕ) (c : ℕ → ℕ → ℤ) :
    polyVInf a n rn p c =
      - ∑ i ∈ Finset.Icc 1 a, ∑ j ∈ Finset.range (n + 1),
          Polynomial.C ((c i j : ℚ) * (-1 : ℚ) ^ p * (i.ascFactorial p : ℚ)) *
            ∑ t ∈ Finset.range (rn + j),
              Polynomial.monomial t (1 / ((rn + j - t : ℚ) ^ (i + p))) := by
  rfl

/-- Degree bound for `Papers.arxiv_2109_10136.polyVInf`:
`(polyVInf a n rn p c).natDegree ≤ rn + n - 1`. -/
theorem natDegree_polyVInf_le (a n rn p : ℕ) (c : ℕ → ℕ → ℤ) :
    (polyVInf a n rn p c).natDegree ≤ rn + n - 1 := by
  rw [polyVInf_def, Polynomial.natDegree_neg]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun t ht ↦
    (Polynomial.natDegree_monomial_le _).trans (by have := Finset.mem_range.mp ht; omega)

/-- Weaker degree bound `(polyVInf a n rn p c).natDegree ≤ rn + n`. -/
theorem natDegree_polyVInf_le_add (a n rn p : ℕ) (c : ℕ → ℕ → ℤ) :
    (polyVInf a n rn p c).natDegree ≤ rn + n :=
  (natDegree_polyVInf_le a n rn p c).trans (Nat.sub_le _ 1)

/-- The rational polynomial $V_p^{[0]}(z)$ in the expansion of $S_{n,p}^{[0]}(z)$. -/
noncomputable def polyVZero (a n rn p : ℕ) (c : ℕ → ℕ → ℤ) : Polynomial ℚ :=
  - ∑ i ∈ Finset.Icc 1 a, ∑ j ∈ Finset.range (n + 1),
      Polynomial.C ((c i j : ℚ) * (-1 : ℚ) ^ i * (i.ascFactorial p : ℚ)) *
        ∑ t ∈ Finset.Icc (rn + j + 1) (2 * rn),
          Polynomial.monomial t (1 / ((t - rn - j : ℚ) ^ (i + p)))

/-- Definitional unfolding of `Papers.arxiv_2109_10136.polyVZero`. -/
theorem polyVZero_def (a n rn p : ℕ) (c : ℕ → ℕ → ℤ) :
    polyVZero a n rn p c =
      - ∑ i ∈ Finset.Icc 1 a, ∑ j ∈ Finset.range (n + 1),
          Polynomial.C ((c i j : ℚ) * (-1 : ℚ) ^ i * (i.ascFactorial p : ℚ)) *
            ∑ t ∈ Finset.Icc (rn + j + 1) (2 * rn),
              Polynomial.monomial t (1 / ((t - rn - j : ℚ) ^ (i + p))) := by
  rfl

/-- Degree bound for `Papers.arxiv_2109_10136.polyVZero`:
`(polyVZero a n rn p c).natDegree ≤ 2 * rn`. -/
theorem natDegree_polyVZero_le (a n rn p : ℕ) (c : ℕ → ℕ → ℤ) :
    (polyVZero a n rn p c).natDegree ≤ 2 * rn := by
  rw [polyVZero_def, Polynomial.natDegree_neg]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun t ht ↦
    (Polynomial.natDegree_monomial_le _).trans (Finset.mem_Icc.mp ht).2

/-- The rational polynomial $V_p(z) = V_p^{[\infty]}(z) - V_p^{[0]}(z)$ in the expansion of
$S_{n,p}(z)$. -/
noncomputable def polyV (a n rn p : ℕ) (c : ℕ → ℕ → ℤ) : Polynomial ℚ :=
  polyVInf a n rn p c - polyVZero a n rn p c

/-- Definitional unfolding of `Papers.arxiv_2109_10136.polyV`. -/
theorem polyV_def (a n rn p : ℕ) (c : ℕ → ℕ → ℤ) :
    polyV a n rn p c = polyVInf a n rn p c - polyVZero a n rn p c := by
  rfl

/-- Degree bound for `Papers.arxiv_2109_10136.polyV`: when `n ≤ rn`,
`(polyV a n rn p c).natDegree ≤ 2 * rn`. -/
theorem natDegree_polyV_le (a n rn p : ℕ) (c : ℕ → ℕ → ℤ) (h : n ≤ rn) :
    (polyV a n rn p c).natDegree ≤ 2 * rn := by
  rw [polyV_def]
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (natDegree_polyVZero_le a n rn p c))
  exact (natDegree_polyVInf_le_add a n rn p c).trans (by omega)

/-- The exterior series $S_{n,p}^{[\infty]}(z) = z^{rn} \sum_{t=rn+1}^\infty F_n^{(p)}(t) z^{-t}$.
-/
noncomputable def seriesInf (a n rn p : ℕ) (c : ℕ → ℕ → ℤ) (z : ℂ) : ℂ :=
  z ^ rn * ∑' t : ℕ, ratFnDeriv a n c p ((rn + 1 + t : ℕ) : ℂ) * z ^ (-(rn + 1 + t : ℤ))

/-- Definitional unfolding of `Papers.arxiv_2109_10136.seriesInf`. -/
theorem seriesInf_def (a n rn p : ℕ) (c : ℕ → ℕ → ℤ) (z : ℂ) :
    seriesInf a n rn p c z =
      z ^ rn * ∑' t : ℕ, ratFnDeriv a n c p ((rn + 1 + t : ℕ) : ℂ) * z ^ (-(rn + 1 + t : ℤ)) := by
  rfl

/-- The interior series $S_{n,p}^{[0]}(z) = z^{rn} \sum_{t=rn+1}^\infty F_n^{(p)}(-t) z^{t}$. -/
noncomputable def seriesZero (a n rn p : ℕ) (c : ℕ → ℕ → ℤ) (z : ℂ) : ℂ :=
  z ^ rn * ∑' t : ℕ, ratFnDeriv a n c p (-((rn + 1 + t : ℕ) : ℂ)) * z ^ (rn + 1 + t)

/-- Definitional unfolding of `Papers.arxiv_2109_10136.seriesZero`. -/
theorem seriesZero_def (a n rn p : ℕ) (c : ℕ → ℕ → ℤ) (z : ℂ) :
    seriesZero a n rn p c z =
      z ^ rn * ∑' t : ℕ, ratFnDeriv a n c p (-((rn + 1 + t : ℕ) : ℂ)) * z ^ (rn + 1 + t) := by
  rfl

/-- The symmetrized series
$S_{n,p}(z) = z^{rn} \sum_{t=rn+1}^\infty (F_n^{(p)}(t) z^{-t} - F_n^{(p)}(-t) z^{t})$. -/
noncomputable def seriesSym (a n rn p : ℕ) (c : ℕ → ℕ → ℤ) (z : ℂ) : ℂ :=
  z ^ rn * ∑' t : ℕ,
    (ratFnDeriv a n c p ((rn + 1 + t : ℕ) : ℂ) * z ^ (-(rn + 1 + t : ℤ)) -
      ratFnDeriv a n c p (-((rn + 1 + t : ℕ) : ℂ)) * z ^ (rn + 1 + t))

/-- Definitional unfolding of `Papers.arxiv_2109_10136.seriesSym`. -/
theorem seriesSym_def (a n rn p : ℕ) (c : ℕ → ℕ → ℤ) (z : ℂ) :
    seriesSym a n rn p c z =
      z ^ rn * ∑' t : ℕ,
        (ratFnDeriv a n c p ((rn + 1 + t : ℕ) : ℂ) * z ^ (-(rn + 1 + t : ℤ)) -
          ratFnDeriv a n c p (-((rn + 1 + t : ℕ) : ℂ)) * z ^ (rn + 1 + t)) := by
  rfl

/-- Analytic closed form of $S_{n,p}^{[\infty]}(z)$ in terms of `polyVInf` and `polylog` at `z⁻¹`.
-/
noncomputable def seriesInfClosed (a n rn p : ℕ) (c : ℕ → ℕ → ℤ) (z : ℂ) : ℂ :=
  ((polyVInf a n rn p c).map (algebraMap ℚ ℂ)).eval z +
    ∑ i ∈ Finset.Icc 1 a,
      z ^ rn * ((polyP n c i).map (Int.castRingHom ℂ)).eval z *
        (-1 : ℂ) ^ p * (i.ascFactorial p : ℂ) *
          TauCeti.Polylog.polylog ((i + p : ℕ) : ℤ) z⁻¹

/-- Definitional unfolding of `Papers.arxiv_2109_10136.seriesInfClosed`. -/
theorem seriesInfClosed_def (a n rn p : ℕ) (c : ℕ → ℕ → ℤ) (z : ℂ) :
    seriesInfClosed a n rn p c z =
      ((polyVInf a n rn p c).map (algebraMap ℚ ℂ)).eval z +
        ∑ i ∈ Finset.Icc 1 a,
          z ^ rn * ((polyP n c i).map (Int.castRingHom ℂ)).eval z *
            (-1 : ℂ) ^ p * (i.ascFactorial p : ℂ) *
              TauCeti.Polylog.polylog ((i + p : ℕ) : ℤ) z⁻¹ := by
  rfl

/-- Analytic closed form of $S_{n,p}^{[0]}(z)$ in terms of `polyVZero` and `polylog` at `z`. -/
noncomputable def seriesZeroClosed (a n rn p : ℕ) (c : ℕ → ℕ → ℤ) (z : ℂ) : ℂ :=
  ((polyVZero a n rn p c).map (algebraMap ℚ ℂ)).eval z +
    ∑ i ∈ Finset.Icc 1 a,
      z ^ rn * ((polyP n c i).map (Int.castRingHom ℂ)).eval z *
        (-1 : ℂ) ^ p * (i.ascFactorial p : ℂ) * (-1 : ℂ) ^ (i + p) *
          TauCeti.Polylog.polylog ((i + p : ℕ) : ℤ) z

/-- Definitional unfolding of `Papers.arxiv_2109_10136.seriesZeroClosed`. -/
theorem seriesZeroClosed_def (a n rn p : ℕ) (c : ℕ → ℕ → ℤ) (z : ℂ) :
    seriesZeroClosed a n rn p c z =
      ((polyVZero a n rn p c).map (algebraMap ℚ ℂ)).eval z +
        ∑ i ∈ Finset.Icc 1 a,
          z ^ rn * ((polyP n c i).map (Int.castRingHom ℂ)).eval z *
            (-1 : ℂ) ^ p * (i.ascFactorial p : ℂ) * (-1 : ℂ) ^ (i + p) *
              TauCeti.Polylog.polylog ((i + p : ℕ) : ℤ) z := by
  rfl

/-- Analytic closed form of $S_{n,p}(z)$ in terms of `polyV` and `polylogSym`. -/
noncomputable def seriesSymClosed (a n rn p : ℕ) (c : ℕ → ℕ → ℤ) (z : ℂ) : ℂ :=
  ((polyV a n rn p c).map (algebraMap ℚ ℂ)).eval z +
    ∑ i ∈ Finset.Icc 1 a,
      z ^ rn * ((polyP n c i).map (Int.castRingHom ℂ)).eval z *
        (-1 : ℂ) ^ p * (i.ascFactorial p : ℂ) * polylogSym (i + p) z

/-- Definitional unfolding of `Papers.arxiv_2109_10136.seriesSymClosed`. -/
theorem seriesSymClosed_def (a n rn p : ℕ) (c : ℕ → ℕ → ℤ) (z : ℂ) :
    seriesSymClosed a n rn p c z =
      ((polyV a n rn p c).map (algebraMap ℚ ℂ)).eval z +
        ∑ i ∈ Finset.Icc 1 a,
          z ^ rn * ((polyP n c i).map (Int.castRingHom ℂ)).eval z *
            (-1 : ℂ) ^ p * (i.ascFactorial p : ℂ) * polylogSym (i + p) z := by
  rfl

/-- `Papers.arxiv_2109_10136.seriesSymClosed` equals `seriesInfClosed - seriesZeroClosed`. -/
theorem seriesSymClosed_eq_sub (a n rn p : ℕ) (c : ℕ → ℕ → ℤ) (z : ℂ) :
    seriesSymClosed a n rn p c z =
      seriesInfClosed a n rn p c z - seriesZeroClosed a n rn p c z := by
  rw [seriesSymClosed_def, seriesInfClosed_def, seriesZeroClosed_def, polyV_def,
    Polynomial.map_sub, Polynomial.eval_sub]
  have hsum :
      (∑ i ∈ Finset.Icc 1 a,
          z ^ rn * ((polyP n c i).map (Int.castRingHom ℂ)).eval z *
            (-1 : ℂ) ^ p * (i.ascFactorial p : ℂ) * polylogSym (i + p) z) =
        (∑ i ∈ Finset.Icc 1 a,
          z ^ rn * ((polyP n c i).map (Int.castRingHom ℂ)).eval z *
            (-1 : ℂ) ^ p * (i.ascFactorial p : ℂ) *
              TauCeti.Polylog.polylog ((i + p : ℕ) : ℤ) z⁻¹) -
        (∑ i ∈ Finset.Icc 1 a,
          z ^ rn * ((polyP n c i).map (Int.castRingHom ℂ)).eval z *
            (-1 : ℂ) ^ p * (i.ascFactorial p : ℂ) * (-1 : ℂ) ^ (i + p) *
              TauCeti.Polylog.polylog ((i + p : ℕ) : ℤ) z) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [polylogSym_def]; ring
  rw [hsum]; ring

private lemma analyticAt_polynomial_eval (P : Polynomial ℂ) (z : ℂ) :
    AnalyticAt ℂ (fun w : ℂ ↦ P.eval w) z := by
  have hfun : (fun w : ℂ ↦ P.eval w) = fun w ↦ ∑ k ∈ P.support, P.coeff k * w ^ k :=
    funext fun w ↦ Polynomial.eval_eq_sum
  rw [hfun]
  exact Finset.analyticAt_fun_sum _ fun k _ ↦ analyticAt_const.mul (analyticAt_id.pow k)

/-- `Papers.arxiv_2109_10136.seriesInfClosed` is complex-analytic whenever `z ≠ 0` and
`z⁻¹ ∈ Papers.arxiv_2109_10136.polylogDomain`. -/
theorem analyticAt_seriesInfClosed (a n rn p : ℕ) (c : ℕ → ℕ → ℤ) {z : ℂ}
    (hz0 : z ≠ 0) (hz : z⁻¹ ∈ polylogDomain) :
    AnalyticAt ℂ (seriesInfClosed a n rn p c) z := by
  rw [funext (seriesInfClosed_def a n rn p c)]
  refine (analyticAt_polynomial_eval _ z).add (Finset.analyticAt_fun_sum _ fun i hi ↦ ?_)
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  exact ((((analyticAt_id.pow rn).mul (analyticAt_polynomial_eval _ z)).mul analyticAt_const).mul
    analyticAt_const).mul (analyticAt_polylog_inv (by omega : 1 ≤ i + p) hz0 hz)

/-- `Papers.arxiv_2109_10136.seriesZeroClosed` is complex-analytic on
`Papers.arxiv_2109_10136.polylogDomain`. -/
theorem analyticAt_seriesZeroClosed (a n rn p : ℕ) (c : ℕ → ℕ → ℤ) {z : ℂ}
    (hz : z ∈ polylogDomain) :
    AnalyticAt ℂ (seriesZeroClosed a n rn p c) z := by
  rw [funext (seriesZeroClosed_def a n rn p c)]
  refine (analyticAt_polynomial_eval _ z).add (Finset.analyticAt_fun_sum _ fun i hi ↦ ?_)
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  exact (((((analyticAt_id.pow rn).mul (analyticAt_polynomial_eval _ z)).mul analyticAt_const).mul
    analyticAt_const).mul analyticAt_const).mul (analyticAt_polylog_nat (by omega : 1 ≤ i + p) hz)

/-- `Papers.arxiv_2109_10136.seriesSymClosed` is complex-analytic whenever `z ≠ 0`,
`z ∈ polylogDomain`, and `z⁻¹ ∈ polylogDomain`. -/
theorem analyticAt_seriesSymClosed (a n rn p : ℕ) (c : ℕ → ℕ → ℤ) {z : ℂ}
    (hz0 : z ≠ 0) (hz : z ∈ polylogDomain) (hzinv : z⁻¹ ∈ polylogDomain) :
    AnalyticAt ℂ (seriesSymClosed a n rn p c) z := by
  rw [funext (seriesSymClosed_eq_sub a n rn p c)]
  exact (analyticAt_seriesInfClosed a n rn p c hz0 hzinv).sub
    (analyticAt_seriesZeroClosed a n rn p c hz)

private lemma summable_one_div_add_one_sq :
    Summable (fun t : ℕ ↦ (1 : ℝ) / ((t + 1 : ℝ) ^ 2)) := by
  have h := (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, one_div] using
    h.comp_injective (add_left_injective 1)

private lemma one_le_add_one_nat (rn t : ℕ) : (1 : ℝ) ≤ (rn + 1 + t : ℝ) := by
  have h : (0 : ℝ) ≤ (rn : ℝ) := Nat.cast_nonneg rn
  have h' : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  linarith

/-- Summability of the terms of `Papers.arxiv_2109_10136.seriesInf` for `n ≤ rn`,
`laurentCoeff a n c 1 = 0`, and `1 ≤ ‖z‖`. -/
theorem summable_seriesInf_terms (a n rn p : ℕ) (c : ℕ → ℕ → ℤ)
    (h_rn : n ≤ rn) (h_a1 : laurentCoeff a n c 1 = 0) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    Summable
      (fun t : ℕ ↦ ratFnDeriv a n c p ((rn + 1 + t : ℕ) : ℂ) * z ^ (-(rn + 1 + t : ℤ))) := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_ratFnDeriv_of_laurentCoeff_eq_zero a n p 2 c (by omega)
    (fun d hd1 hd2 ↦ (show d = 1 by omega) ▸ h_a1)
    (R := (rn + 1 : ℝ)) (by exact_mod_cast (by omega : n < rn + 1))
  refine Summable.of_norm_bounded (summable_one_div_add_one_sq.mul_left C) fun t ↦ ?_
  have ht_norm : ‖((rn + 1 + t : ℕ) : ℂ)‖ = (rn + 1 + t : ℝ) := by
    rw [Complex.norm_natCast]; push_cast; rfl
  have hz_le : ‖z ^ (-(rn + 1 + t : ℤ))‖ ≤ 1 := by
    rw [norm_zpow, zpow_neg]; exact inv_le_one_of_one_le₀ (one_le_zpow₀ hz (by positivity))
  have h1 : (t + 1 : ℝ) ≤ (rn + 1 + t : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) rn]
  have hbd := hC ((rn + 1 + t : ℕ) : ℂ) (by rw [ht_norm]; linarith [Nat.cast_nonneg (α := ℝ) t])
  rw [ht_norm] at hbd
  rw [norm_mul, mul_one_div]
  calc
    ‖ratFnDeriv a n c p ((rn + 1 + t : ℕ) : ℂ)‖ * ‖z ^ (-(rn + 1 + t : ℤ))‖
        ≤ (C / (rn + 1 + t : ℝ) ^ (2 + p)) * 1 :=
          mul_le_mul hbd hz_le (norm_nonneg _) (div_nonneg hC0 (by positivity))
    _ ≤ C / (t + 1 : ℝ) ^ 2 := by
          rw [mul_one]
          exact div_le_div_of_nonneg_left hC0 (by positivity)
            ((pow_le_pow_left₀ (by positivity) h1 2).trans
              (pow_le_pow_right₀ (one_le_add_one_nat rn t) (by omega : 2 ≤ 2 + p)))

/-- Summability of the terms of `Papers.arxiv_2109_10136.seriesZero` for `n ≤ rn`,
`laurentCoeff a n c 1 = 0`, and `‖z‖ ≤ 1`. -/
theorem summable_seriesZero_terms (a n rn p : ℕ) (c : ℕ → ℕ → ℤ)
    (h_rn : n ≤ rn) (h_a1 : laurentCoeff a n c 1 = 0) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable (fun t : ℕ ↦ ratFnDeriv a n c p (-((rn + 1 + t : ℕ) : ℂ)) * z ^ (rn + 1 + t)) := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_ratFnDeriv_of_laurentCoeff_eq_zero a n p 2 c (by omega)
    (fun d hd1 hd2 ↦ (show d = 1 by omega) ▸ h_a1)
    (R := (rn + 1 : ℝ)) (by exact_mod_cast (by omega : n < rn + 1))
  refine Summable.of_norm_bounded (summable_one_div_add_one_sq.mul_left C) fun t ↦ ?_
  have ht_norm : ‖(-((rn + 1 + t : ℕ) : ℂ))‖ = (rn + 1 + t : ℝ) := by
    rw [norm_neg, Complex.norm_natCast]; push_cast; rfl
  have hz_le : ‖z ^ (rn + 1 + t)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz
  have h1 : (t + 1 : ℝ) ≤ (rn + 1 + t : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) rn]
  have hbd := hC (-((rn + 1 + t : ℕ) : ℂ))
    (by rw [ht_norm]; linarith [Nat.cast_nonneg (α := ℝ) t])
  rw [ht_norm] at hbd
  rw [norm_mul, mul_one_div]
  calc
    ‖ratFnDeriv a n c p (-((rn + 1 + t : ℕ) : ℂ))‖ * ‖z ^ (rn + 1 + t)‖
        ≤ (C / (rn + 1 + t : ℝ) ^ (2 + p)) * 1 :=
          mul_le_mul hbd hz_le (norm_nonneg _) (div_nonneg hC0 (by positivity))
    _ ≤ C / (t + 1 : ℝ) ^ 2 := by
          rw [mul_one]
          exact div_le_div_of_nonneg_left hC0 (by positivity)
            ((pow_le_pow_left₀ (by positivity) h1 2).trans
              (pow_le_pow_right₀ (one_le_add_one_nat rn t) (by omega : 2 ≤ 2 + p)))

private lemma tendsto_sum_polylog_nat {m : ℕ} (hm : 1 ≤ m) {w : ℂ} (h1 : ‖w‖ ≤ 1) (h2 : w ≠ 1) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, w ^ (k + 1) / ((k + 1 : ℂ) ^ m))
      atTop (𝓝 (TauCeti.Polylog.polylog (m : ℤ) w)) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simpa only [Nat.cast_one, pow_one] using tendsto_sum_polylog_one h1 h2
  · exact (hasSum_polylog_nat_of_two_le hm2 h1).tendsto_sum_nat

/-- Polylogarithm expansion of `Papers.arxiv_2109_10136.seriesInf`: for `n ≤ rn`,
`laurentCoeff a n c 1 = 0`, `1 ≤ ‖z‖`, and `z ≠ 1`,
`seriesInf a n rn p c z = seriesInfClosed a n rn p c z`. -/
theorem seriesInf_eq_closed (a n rn p : ℕ) (c : ℕ → ℕ → ℤ)
    (h_rn : n ≤ rn) (h_a1 : laurentCoeff a n c 1 = 0) {z : ℂ} (hz : 1 ≤ ‖z‖) (hz1 : z ≠ 1) :
    seriesInf a n rn p c z = seriesInfClosed a n rn p c z := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans_le hz).ne'
  have hinv_norm : ‖z⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hz
  have hinv_ne1 : z⁻¹ ≠ 1 := fun h ↦
    hz1 (by simpa only [inv_inv, inv_one] using congr_arg Inv.inv h)
  have htend_lhs :
      Tendsto (fun N : ℕ ↦ z ^ rn * ∑ t ∈ Finset.range N,
          ratFnDeriv a n c p ((rn + 1 + t : ℕ) : ℂ) * z ^ (-(rn + 1 + t : ℤ)))
        atTop (𝓝 (seriesInf a n rn p c z)) :=
    ((summable_seriesInf_terms a n rn p c h_rn h_a1 hz).hasSum.tendsto_sum_nat).const_mul (z ^ rn)
  have hpart : ∀ N : ℕ,
      z ^ rn * ∑ t ∈ Finset.range N,
          ratFnDeriv a n c p ((rn + 1 + t : ℕ) : ℂ) * z ^ (-(rn + 1 + t : ℤ)) =
        ((polyVInf a n rn p c).map (algebraMap ℚ ℂ)).eval z +
          ∑ i ∈ Finset.Icc 1 a, ∑ j ∈ Finset.range (n + 1),
            (c i j : ℂ) * (-1 : ℂ) ^ p * (i.ascFactorial p : ℂ) * z ^ (rn + j) *
              ∑ k ∈ Finset.range (rn + j + N),
                (z⁻¹) ^ (k + 1) / ((k + 1 : ℂ) ^ (i + p)) := by
    intro N
    have hV :
        ((polyVInf a n rn p c).map (algebraMap ℚ ℂ)).eval z =
          - ∑ i ∈ Finset.Icc 1 a, ∑ j ∈ Finset.range (n + 1),
              (c i j : ℂ) * (-1 : ℂ) ^ p * (i.ascFactorial p : ℂ) * z ^ (rn + j) *
                ∑ k ∈ Finset.range (rn + j),
                  (z⁻¹) ^ (k + 1) / ((k + 1 : ℂ) ^ (i + p)) := by
      rw [polyVInf_def, Polynomial.map_neg, Polynomial.eval_neg, Polynomial.map_sum,
        Polynomial.eval_finsetSum]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.map_sum, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_C, Polynomial.eval_C,
        Polynomial.map_sum, Polynomial.eval_finsetSum, map_mul, map_mul, map_pow]
      simp only [map_intCast, map_neg, map_one, map_natCast]
      rw [Finset.mul_sum, Finset.mul_sum]
      rw [← Finset.sum_range_reflect
        (fun k ↦ (c i j : ℂ) * (-1 : ℂ) ^ p * (i.ascFactorial p : ℂ) * z ^ (rn + j) *
          ((z⁻¹) ^ (k + 1) / ((k + 1 : ℂ) ^ (i + p)))) (rn + j)]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htlt : t < rn + j := Finset.mem_range.mp ht
      rw [Polynomial.map_monomial, Polynomial.eval_monomial,
        show rn + j - 1 - t + 1 = rn + j - t by omega]
      have hpow : z ^ (rn + j) * (z⁻¹) ^ (rn + j - t) = z ^ t := by
        rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hz0), ← pow_add]; congr 1; omega
      have hcast : ((algebraMap ℚ ℂ) (1 / ((rn + j - t : ℚ) ^ (i + p)))) =
          1 / (((rn + j - t : ℕ) : ℂ) ^ (i + p)) := by
        rw [map_div₀, map_one, map_pow, map_sub, map_add]
        simp only [map_natCast]; rw [Nat.cast_sub htlt.le, Nat.cast_add]
      have hsub : ((rn + j - 1 - t : ℕ) : ℂ) + 1 = ((rn + j - t : ℕ) : ℂ) := by
        exact_mod_cast (by omega : rn + j - 1 - t + 1 = rn + j - t)
      rw [hcast, hsub, ← hpow]; ring
    rw [hV, neg_add_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    simp_rw [ratFnDeriv_def, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_range_add, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hzpow :
        z ^ rn * z ^ (-(rn + 1 + t : ℤ)) = z ^ (rn + j) * (z⁻¹) ^ (rn + j + t + 1) := by
      rw [inv_pow, ← zpow_natCast z rn, ← zpow_natCast z (rn + j),
        ← zpow_natCast z (rn + j + t + 1), ← zpow_neg, ← zpow_add₀ hz0, ← zpow_add₀ hz0]
      congr 1; omega
    have hden : ((rn + 1 + t : ℕ) : ℂ) + (j : ℂ) = ((rn + j + t : ℕ) : ℂ) + 1 := by
      push_cast; ring
    rw [hden]
    calc
      z ^ rn * ((c i j : ℂ) * (-1 : ℂ) ^ p * (i.ascFactorial p : ℂ) /
          (((rn + j + t : ℕ) : ℂ) + 1) ^ (i + p) * z ^ (-(rn + 1 + t : ℤ)))
          = (c i j : ℂ) * (-1 : ℂ) ^ p * (i.ascFactorial p : ℂ) *
              (z ^ rn * z ^ (-(rn + 1 + t : ℤ))) /
              (((rn + j + t : ℕ) : ℂ) + 1) ^ (i + p) := by ring
      _ = (c i j : ℂ) * (-1 : ℂ) ^ p * (i.ascFactorial p : ℂ) *
            (z ^ (rn + j) * (z⁻¹) ^ (rn + j + t + 1)) /
            (((rn + j + t : ℕ) : ℂ) + 1) ^ (i + p) := by rw [hzpow]
      _ = (c i j : ℂ) * (-1 : ℂ) ^ p * (i.ascFactorial p : ℂ) * z ^ (rn + j) *
            ((z⁻¹) ^ (rn + j + t + 1) / (((rn + j + t : ℕ) : ℂ) + 1) ^ (i + p)) := by ring
  have htend_rhs :
      Tendsto (fun N : ℕ ↦ z ^ rn * ∑ t ∈ Finset.range N,
          ratFnDeriv a n c p ((rn + 1 + t : ℕ) : ℂ) * z ^ (-(rn + 1 + t : ℤ)))
        atTop (𝓝 (seriesInfClosed a n rn p c z)) := by
    simp_rw [hpart]
    rw [seriesInfClosed_def]
    refine tendsto_const_nhds.add (tendsto_finsetSum _ fun i hi ↦ ?_)
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have htarget :
        z ^ rn * ((polyP n c i).map (Int.castRingHom ℂ)).eval z *
            (-1 : ℂ) ^ p * (i.ascFactorial p : ℂ) *
            TauCeti.Polylog.polylog ((i + p : ℕ) : ℤ) z⁻¹ =
          ∑ j ∈ Finset.range (n + 1),
            (c i j : ℂ) * (-1 : ℂ) ^ p * (i.ascFactorial p : ℂ) * z ^ (rn + j) *
              TauCeti.Polylog.polylog ((i + p : ℕ) : ℤ) z⁻¹ := by
      rw [eval_map_polyP, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [pow_add]; ring
    rw [htarget]
    refine tendsto_finsetSum _ fun j _ ↦ ?_
    have hshift : Tendsto (fun N : ℕ ↦ rn + j + N) atTop atTop :=
      (tendsto_add_atTop_nat (rn + j)).congr fun N ↦ add_comm N (rn + j)
    exact ((tendsto_sum_polylog_nat (by omega : 1 ≤ i + p) hinv_norm hinv_ne1).comp
      hshift).const_mul _
  exact tendsto_nhds_unique htend_lhs htend_rhs

/-- Polylogarithm expansion of `Papers.arxiv_2109_10136.seriesZero`: for `n ≤ rn`,
`laurentCoeff a n c 1 = 0`, `‖z‖ ≤ 1`, and `z ≠ 1`,
`seriesZero a n rn p c z = seriesZeroClosed a n rn p c z`. -/
theorem seriesZero_eq_closed (a n rn p : ℕ) (c : ℕ → ℕ → ℤ)
    (h_rn : n ≤ rn) (h_a1 : laurentCoeff a n c 1 = 0) {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) :
    seriesZero a n rn p c z = seriesZeroClosed a n rn p c z := by
  have htend_lhs :
      Tendsto (fun N : ℕ ↦ z ^ rn * ∑ t ∈ Finset.range N,
          ratFnDeriv a n c p (-((rn + 1 + t : ℕ) : ℂ)) * z ^ (rn + 1 + t))
        atTop (𝓝 (seriesZero a n rn p c z)) :=
    ((summable_seriesZero_terms a n rn p c h_rn h_a1 hz).hasSum.tendsto_sum_nat).const_mul
      (z ^ rn)
  have hpart : ∀ N : ℕ,
      z ^ rn * ∑ t ∈ Finset.range N,
          ratFnDeriv a n c p (-((rn + 1 + t : ℕ) : ℂ)) * z ^ (rn + 1 + t) =
        ((polyVZero a n rn p c).map (algebraMap ℚ ℂ)).eval z +
          ∑ i ∈ Finset.Icc 1 a, ∑ j ∈ Finset.range (n + 1),
            (c i j : ℂ) * (-1 : ℂ) ^ p * (i.ascFactorial p : ℂ) * (-1 : ℂ) ^ (i + p) *
              z ^ (rn + j) *
              ∑ k ∈ Finset.range (rn - j + N), z ^ (k + 1) / ((k + 1 : ℂ) ^ (i + p)) := by
    intro N
    have hV :
        ((polyVZero a n rn p c).map (algebraMap ℚ ℂ)).eval z =
          - ∑ i ∈ Finset.Icc 1 a, ∑ j ∈ Finset.range (n + 1),
              (c i j : ℂ) * (-1 : ℂ) ^ p * (i.ascFactorial p : ℂ) * (-1 : ℂ) ^ (i + p) *
                z ^ (rn + j) *
                ∑ k ∈ Finset.range (rn - j), z ^ (k + 1) / ((k + 1 : ℂ) ^ (i + p)) := by
      rw [polyVZero_def, Polynomial.map_neg, Polynomial.eval_neg, Polynomial.map_sum,
        Polynomial.eval_finsetSum]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.map_sum, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjrn : j ≤ rn := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans h_rn
      rw [Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_C, Polynomial.eval_C,
        Polynomial.map_sum, Polynomial.eval_finsetSum, map_mul, map_mul, map_pow]
      simp only [map_intCast, map_neg, map_one, map_natCast]
      have hsign : (-1 : ℂ) ^ p * (-1 : ℂ) ^ (i + p) = (-1 : ℂ) ^ i := by
        rw [← pow_add, show p + (i + p) = i + 2 * p by omega, pow_add, pow_mul]; norm_num
      have hcoeff :
          (c i j : ℂ) * (-1 : ℂ) ^ p * (i.ascFactorial p : ℂ) * (-1 : ℂ) ^ (i + p) =
            (c i j : ℂ) * (-1 : ℂ) ^ i * (i.ascFactorial p : ℂ) := by
        calc
          (c i j : ℂ) * (-1 : ℂ) ^ p * (i.ascFactorial p : ℂ) * (-1 : ℂ) ^ (i + p)
              = (c i j : ℂ) * ((-1 : ℂ) ^ p * (-1 : ℂ) ^ (i + p)) * (i.ascFactorial p : ℂ) := by
                ring
          _ = (c i j : ℂ) * (-1 : ℂ) ^ i * (i.ascFactorial p : ℂ) := by rw [hsign]
      rw [hcoeff, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_nbij (fun t ↦ t - (rn + j + 1)) ?_ ?_ ?_ ?_
      · intro t ht
        rcases Finset.mem_Icc.mp ht with ⟨ht1, ht2⟩
        exact Finset.mem_range.mpr (by omega)
      · intro t₁ ht₁ t₂ ht₂ h
        dsimp only at h
        have h1 := (Finset.mem_Icc.mp ht₁).1; have h2 := (Finset.mem_Icc.mp ht₂).1; omega
      · intro k hk
        have hklt : k < rn - j := Finset.mem_range.mp hk
        exact ⟨rn + j + 1 + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
      · intro t ht
        rcases Finset.mem_Icc.mp ht with ⟨ht1, _⟩
        rw [Polynomial.map_monomial, Polynomial.eval_monomial]
        have hcast :
            ((algebraMap ℚ ℂ) (1 / ((t - rn - j : ℚ) ^ (i + p)))) =
              1 / (((t - (rn + j + 1) : ℕ) + 1 : ℂ) ^ (i + p)) := by
          rw [map_div₀, map_one, map_pow, map_sub, map_sub]
          simp only [map_natCast]
          have hsub : (t : ℂ) - (rn : ℂ) - (j : ℂ) = ((t - (rn + j + 1) : ℕ) : ℂ) + 1 := by
            have hcast' : (((t - (rn + j + 1)) + 1 + rn + j : ℕ) : ℂ) = (t : ℂ) := by
              exact_mod_cast (by omega : (t - (rn + j + 1)) + 1 + rn + j = t)
            push_cast at hcast'; linear_combination -hcast'
          rw [hsub]
        have hzpow : z ^ (rn + j) * z ^ (t - (rn + j + 1) + 1) = z ^ t := by
          rw [← pow_add]; congr 1; omega
        rw [hcast, ← hzpow]; ring
    rw [hV, neg_add_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    simp_rw [ratFnDeriv_def, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjrn : j ≤ rn := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans h_rn
    rw [Finset.sum_range_add, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hden :
        (-((rn + 1 + t : ℕ) : ℂ) + (j : ℂ)) ^ (i + p) =
          (-1 : ℂ) ^ (i + p) * (((rn - j + t : ℕ) : ℂ) + 1) ^ (i + p) := by
      have heq : -((rn + 1 + t : ℕ) : ℂ) + (j : ℂ) =
          (-1 : ℂ) * (((rn - j + t : ℕ) : ℂ) + 1) := by
        have hcast : (((rn - j + t) + 1 + j : ℕ) : ℂ) = ((rn + 1 + t : ℕ) : ℂ) := by
          exact_mod_cast (by omega : (rn - j + t) + 1 + j = rn + 1 + t)
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at hcast
        rw [← hcast]; ring
      rw [heq, mul_pow]
    have hsign_inv : ((-1 : ℂ) ^ (i + p))⁻¹ = (-1 : ℂ) ^ (i + p) := by
      rw [← inv_pow, inv_neg, inv_one]
    have hzpow : z ^ rn * z ^ (rn + 1 + t) = z ^ (rn + j) * z ^ (rn - j + t + 1) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [hden, div_mul_eq_div_div, div_eq_mul_inv _ ((-1 : ℂ) ^ (i + p)), hsign_inv]
    calc
      z ^ rn * (((c i j : ℂ) * (-1 : ℂ) ^ p * (i.ascFactorial p : ℂ) * (-1 : ℂ) ^ (i + p) /
          (((rn - j + t : ℕ) : ℂ) + 1) ^ (i + p)) * z ^ (rn + 1 + t))
          = (c i j : ℂ) * (-1 : ℂ) ^ p * (i.ascFactorial p : ℂ) * (-1 : ℂ) ^ (i + p) *
              (z ^ rn * z ^ (rn + 1 + t)) /
              (((rn - j + t : ℕ) : ℂ) + 1) ^ (i + p) := by ring
      _ = (c i j : ℂ) * (-1 : ℂ) ^ p * (i.ascFactorial p : ℂ) * (-1 : ℂ) ^ (i + p) *
            (z ^ (rn + j) * z ^ (rn - j + t + 1)) /
            (((rn - j + t : ℕ) : ℂ) + 1) ^ (i + p) := by rw [hzpow]
      _ = (c i j : ℂ) * (-1 : ℂ) ^ p * (i.ascFactorial p : ℂ) * (-1 : ℂ) ^ (i + p) *
            z ^ (rn + j) *
            (z ^ (rn - j + t + 1) / (((rn - j + t : ℕ) : ℂ) + 1) ^ (i + p)) := by ring
  have htend_rhs :
      Tendsto (fun N : ℕ ↦ z ^ rn * ∑ t ∈ Finset.range N,
          ratFnDeriv a n c p (-((rn + 1 + t : ℕ) : ℂ)) * z ^ (rn + 1 + t))
        atTop (𝓝 (seriesZeroClosed a n rn p c z)) := by
    simp_rw [hpart]
    rw [seriesZeroClosed_def]
    refine tendsto_const_nhds.add (tendsto_finsetSum _ fun i hi ↦ ?_)
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have htarget :
        z ^ rn * ((polyP n c i).map (Int.castRingHom ℂ)).eval z *
            (-1 : ℂ) ^ p * (i.ascFactorial p : ℂ) * (-1 : ℂ) ^ (i + p) *
            TauCeti.Polylog.polylog ((i + p : ℕ) : ℤ) z =
          ∑ j ∈ Finset.range (n + 1),
            (c i j : ℂ) * (-1 : ℂ) ^ p * (i.ascFactorial p : ℂ) * (-1 : ℂ) ^ (i + p) *
              z ^ (rn + j) * TauCeti.Polylog.polylog ((i + p : ℕ) : ℤ) z := by
      rw [eval_map_polyP, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [pow_add]; ring
    rw [htarget]
    refine tendsto_finsetSum _ fun j _ ↦ ?_
    have hshift : Tendsto (fun N : ℕ ↦ rn - j + N) atTop atTop :=
      (tendsto_add_atTop_nat (rn - j)).congr fun N ↦ add_comm N (rn - j)
    exact ((tendsto_sum_polylog_nat (by omega : 1 ≤ i + p) hz hz1).comp hshift).const_mul _
  exact tendsto_nhds_unique htend_lhs htend_rhs

/-- Polylogarithm expansion of `Papers.arxiv_2109_10136.seriesSym`: for `n ≤ rn`,
`laurentCoeff a n c 1 = 0`, `‖z‖ = 1`, and `z ≠ 1`,
`seriesSym a n rn p c z = seriesSymClosed a n rn p c z`. -/
theorem seriesSym_eq_closed (a n rn p : ℕ) (c : ℕ → ℕ → ℤ)
    (h_rn : n ≤ rn) (h_a1 : laurentCoeff a n c 1 = 0) {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) :
    seriesSym a n rn p c z = seriesSymClosed a n rn p c z := by
  have hsum1 := summable_seriesInf_terms a n rn p c h_rn h_a1 hz.ge
  have hsum2 := summable_seriesZero_terms a n rn p c h_rn h_a1 hz.le
  rw [seriesSym_def, hsum1.tsum_sub hsum2, mul_sub, ← seriesInf_def, ← seriesZero_def,
    seriesInf_eq_closed a n rn p c h_rn h_a1 hz.ge hz1,
    seriesZero_eq_closed a n rn p c h_rn h_a1 hz.le hz1,
    ← seriesSymClosed_eq_sub]

/-- Polylogarithm expansion of the symmetrized series $S_{n,p}(z)$ on the punctured unit circle:
when `n ≤ rn` and `laurentCoeff a n c 1 = 0`, there exists a rational polynomial `V` of degree at
most `2 * rn` such that for every `z : ℂ` with `‖z‖ = 1` and `z ≠ 1`, `seriesSym a n rn p c z`
equals `(V.map (algebraMap ℚ ℂ)).eval z` plus the linear combination of `polylogSym (i + p) z`. -/
theorem lemma_four_polylog_expansion (a n rn p : ℕ) (c : ℕ → ℕ → ℤ)
    (h_rn : n ≤ rn) (h_a1 : laurentCoeff a n c 1 = 0) :
    ∃ V : Polynomial ℚ, V.natDegree ≤ 2 * rn ∧
      ∀ z : ℂ, ‖z‖ = 1 → z ≠ 1 →
        seriesSym a n rn p c z =
          (V.map (algebraMap ℚ ℂ)).eval z +
            ∑ i ∈ Finset.Icc 1 a,
              z ^ rn * ((polyP n c i).map (Int.castRingHom ℂ)).eval z *
                (-1 : ℂ) ^ p * (i.ascFactorial p : ℂ) * polylogSym (i + p) z :=
  ⟨polyV a n rn p c, natDegree_polyV_le a n rn p c h_rn, fun z hz hz1 ↦ by
    rw [seriesSym_eq_closed a n rn p c h_rn h_a1 hz hz1, seriesSymClosed_def]⟩

end PolylogExpansions

/-! ### Part 2: Termwise Iterated Derivatives for Asymptotic Estimates -/

section IteratedDerivativeBridges

private lemma continuousAt_iteratedDeriv_of_analyticAt {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (m : ℕ) : ContinuousAt (iteratedDeriv m f) z := by
  have hcf : ContinuousAt (iteratedFDeriv ℂ m f) z :=
    hf.contDiffAt.continuousAt_iteratedFDeriv (le_top : (m : WithTop ℕ∞) ≤ ⊤)
  rw [show iteratedDeriv m f =
      (ContinuousMultilinearMap.piFieldEquiv ℂ (Fin m) ℂ).symm ∘ iteratedFDeriv ℂ m f from
    iteratedDeriv_eq_equiv_comp]
  exact
    (ContinuousMultilinearMap.piFieldEquiv ℂ (Fin m) ℂ).symm.continuous.continuousAt.comp hcf

private lemma choose_le_pow_mul_self (a b : ℕ) :
    ((a + b).choose b : ℝ) ≤ (b + 1 : ℝ) ^ b * (a + 1 : ℝ) ^ b := by
  have h1 : (a + b).choose b ≤ (a + b) ^ b := Nat.choose_le_pow (a + b) b
  have h2 : a + b ≤ (b + 1) * (a + 1) := by
    have : (b + 1) * (a + 1) = a * b + a + b + 1 := by ring
    omega
  rw [← mul_pow]; exact_mod_cast h1.trans (Nat.pow_le_pow_left h2 b)

private lemma summable_deriv_seriesInf_bound (a n rn p ωn m : ℕ) (c : ℕ → ℕ → ℤ)
    (h_rn : n ≤ rn) (h_vanish : ∀ d, 1 ≤ d → d < ωn → laurentCoeff a n c d = 0)
    (hmω : m + 2 ≤ ωn) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ (t : ℕ) (w : ℂ), 1 ≤ ‖w‖ →
      ‖ratFnDeriv a n c p ((rn + 1 + t : ℕ) : ℂ) * ((t + m).choose m : ℂ) *
        w ^ (-(t + m + 1 : ℤ))‖ ≤ u t := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_ratFnDeriv_of_laurentCoeff_eq_zero a n p ωn c (by omega)
    h_vanish (R := (rn + 1 : ℝ)) (by exact_mod_cast (by omega : n < rn + 1))
  refine ⟨fun t ↦ C * (m + 1 : ℝ) ^ m / ((t + 1 : ℝ) ^ 2),
    (summable_one_div_add_one_sq.mul_left (C * (m + 1 : ℝ) ^ m)).congr (fun t ↦ by ring), ?_⟩
  intro t w hw
  have ht_norm : ‖((rn + 1 + t : ℕ) : ℂ)‖ = (rn + 1 + t : ℝ) := by
    rw [Complex.norm_natCast]; push_cast; rfl
  have hw_le : ‖w ^ (-(t + m + 1 : ℤ))‖ ≤ 1 := by
    rw [norm_zpow, zpow_neg]; exact inv_le_one_of_one_le₀ (one_le_zpow₀ hw (by positivity))
  have h1 : (t + 1 : ℝ) ≤ (rn + 1 + t : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) rn]
  have hrat : ‖ratFnDeriv a n c p ((rn + 1 + t : ℕ) : ℂ)‖ ≤ C / (t + 1 : ℝ) ^ (m + 2) := by
    have hbd := hC _ (by rw [ht_norm]; linarith [Nat.cast_nonneg (α := ℝ) t])
    rw [ht_norm] at hbd
    exact hbd.trans (div_le_div_of_nonneg_left hC0 (by positivity)
      ((pow_le_pow_left₀ (by positivity) h1 (m + 2)).trans
        (pow_le_pow_right₀ (one_le_add_one_nat rn t) (by omega : m + 2 ≤ ωn + p))))
  have hch : ‖((t + m).choose m : ℂ)‖ ≤ (m + 1 : ℝ) ^ m * (t + 1 : ℝ) ^ m := by
    rw [Complex.norm_natCast]; exact choose_le_pow_mul_self t m
  rw [norm_mul, norm_mul]
  calc
    ‖ratFnDeriv a n c p ((rn + 1 + t : ℕ) : ℂ)‖ * ‖((t + m).choose m : ℂ)‖ *
        ‖w ^ (-(t + m + 1 : ℤ))‖
        ≤ (C / (t + 1 : ℝ) ^ (m + 2)) * ((m + 1 : ℝ) ^ m * (t + 1 : ℝ) ^ m) * 1 :=
          mul_le_mul (mul_le_mul hrat hch (norm_nonneg _) (div_nonneg hC0 (by positivity)))
            hw_le (norm_nonneg _) (by positivity)
    _ = C * (m + 1 : ℝ) ^ m / (t + 1 : ℝ) ^ 2 := by
          rw [mul_one, pow_add]; field_simp [(by positivity : (t + 1 : ℝ) ≠ 0)]

/-- Absolute summability of the termwise `(k - 1)`-th derivative series of `seriesInfClosed` for
`1 ≤ ‖z‖`. -/
theorem summable_iteratedDeriv_seriesInf_terms (a n rn p ωn k : ℕ) (c : ℕ → ℕ → ℤ)
    (h_rn : n ≤ rn) (h_vanish : ∀ d, 1 ≤ d → d < ωn → laurentCoeff a n c d = 0)
    (hk1 : 1 ≤ k) (hkω : k + 1 ≤ ωn) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    Summable (fun t : ℕ ↦
      ‖ratFnDeriv a n c p ((rn + 1 + t : ℕ) : ℂ) * ((t + k - 1).choose (k - 1) : ℂ) *
        z ^ (-(t + k : ℤ))‖) := by
  obtain ⟨u, hu, hbound⟩ := summable_deriv_seriesInf_bound a n rn p ωn (k - 1) c h_rn h_vanish
    (by omega)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hu
  have h1 : t + (k - 1) = t + k - 1 := by omega
  have h2 : -((t : ℤ) + ((k - 1 : ℕ) : ℤ) + 1) = -((t : ℤ) + (k : ℤ)) := by omega
  have hbd := hbound t z hz
  rw [h1, h2] at hbd; exact hbd

private lemma iteratedDeriv_seriesInfClosed_of_one_lt_norm (a n rn p ωn : ℕ) (c : ℕ → ℕ → ℤ)
    (h_rn : n ≤ rn) (h_vanish : ∀ d, 1 ≤ d → d < ωn → laurentCoeff a n c d = 0)
    (m : ℕ) (hmω : m + 2 ≤ ωn) {w : ℂ} (hw : 1 < ‖w‖) :
    iteratedDeriv m (seriesInfClosed a n rn p c) w =
      (-1 : ℂ) ^ m * (m.factorial : ℂ) *
        ∑' t : ℕ, ratFnDeriv a n c p ((rn + 1 + t : ℕ) : ℂ) *
          ((t + m).choose m : ℂ) * w ^ (-(t + m + 1 : ℤ)) := by
  have h_a1 : laurentCoeff a n c 1 = 0 := h_vanish 1 le_rfl (by omega)
  induction m generalizing w with
  | zero =>
    have hw1 : w ≠ 1 := fun h1 ↦ by rw [h1, norm_one] at hw; exact lt_irrefl 1 hw
    have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans hw).ne'
    rw [iteratedDeriv_zero, ← seriesInf_eq_closed a n rn p c h_rn h_a1 hw.le hw1,
      seriesInf_def, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, one_mul,
      ← tsum_mul_left]
    refine tsum_congr fun t ↦ ?_
    simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    have hzpow : w ^ rn * w ^ (-(rn + 1 + t : ℤ)) = w ^ (-(t + 1 : ℤ)) := by
      rw [← zpow_natCast w rn, ← zpow_add₀ hw0]; congr 1; omega
    calc
      w ^ rn * (ratFnDeriv a n c p ((rn + 1 + t : ℕ) : ℂ) * w ^ (-(rn + 1 + t : ℤ)))
          = ratFnDeriv a n c p ((rn + 1 + t : ℕ) : ℂ) *
              (w ^ rn * w ^ (-(rn + 1 + t : ℤ))) := by ring
      _ = ratFnDeriv a n c p ((rn + 1 + t : ℕ) : ℂ) * w ^ (-(t + 1 : ℤ)) := by rw [hzpow]
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hopen : IsOpen {u : ℂ | 1 < ‖u‖} := isOpen_lt continuous_const continuous_norm
    have hev : iteratedDeriv m (seriesInfClosed a n rn p c) =ᶠ[𝓝 w]
        fun u ↦ (-1 : ℂ) ^ m * (m.factorial : ℂ) *
          ∑' t : ℕ, ratFnDeriv a n c p ((rn + 1 + t : ℕ) : ℂ) *
            ((t + m).choose m : ℂ) * u ^ (-(t + m + 1 : ℤ)) := by
      filter_upwards [hopen.mem_nhds hw] with u hu; exact ih (by omega) hu
    rw [hev.deriv_eq]
    let δ : ℝ := (‖w‖ - 1) / 2
    have hδ0 : 0 < δ := half_pos (sub_pos.mpr hw)
    have hball_sub : ∀ u ∈ Metric.ball w δ, 1 ≤ ‖u‖ := fun u hu ↦ by
      have hdist : ‖u - w‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hu
      have htri := norm_sub_norm_le w u; rw [norm_sub_rev] at htri
      dsimp only [δ] at hdist; linarith
    obtain ⟨u, hu, hbound⟩ :=
      summable_deriv_seriesInf_bound a n rn p ωn (m + 1) c h_rn h_vanish hmω
    obtain ⟨u₀, hu₀, hbound₀⟩ :=
      summable_deriv_seriesInf_bound a n rn p ωn m c h_rn h_vanish (by omega)
    let g : ℕ → ℂ → ℂ := fun t x ↦
      ratFnDeriv a n c p ((rn + 1 + t : ℕ) : ℂ) * ((t + m).choose m : ℂ) *
        x ^ (-(t + m + 1 : ℤ))
    let g' : ℕ → ℂ → ℂ := fun t x ↦
      (-((m + 1 : ℕ) : ℂ)) * (ratFnDeriv a n c p ((rn + 1 + t : ℕ) : ℂ) *
        ((t + (m + 1)).choose (m + 1) : ℂ) * x ^ (-((t : ℤ) + ((m + 1 : ℕ) : ℤ) + 1)))
    have hg_deriv : ∀ (t : ℕ) (y : ℂ), y ∈ Metric.ball w δ → HasDerivAt (g t) (g' t y) y := by
      intro t y hy
      have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans_le (hball_sub y hy)).ne'
      refine ((hasDerivAt_zpow (-(t + m + 1 : ℤ)) y (Or.inl hy0)).const_mul _).congr_deriv ?_
      have hnat : (t + m + 1) * (t + m).choose m = (t + (m + 1)).choose (m + 1) * (m + 1) := by
        rw [show t + (m + 1) = (t + m) + 1 by omega]
        exact Nat.add_one_mul_choose_eq (t + m) m
      have hch : (((t + m).choose m : ℂ) * ((t + m + 1 : ℕ) : ℂ)) =
          ((m + 1 : ℕ) : ℂ) * ((t + (m + 1)).choose (m + 1) : ℂ) := by
        have hcast : (((t + m + 1) * (t + m).choose m : ℕ) : ℂ) =
            (((t + (m + 1)).choose (m + 1) * (m + 1) : ℕ) : ℂ) := by exact_mod_cast hnat
        rw [Nat.cast_mul, Nat.cast_mul] at hcast; linear_combination hcast
      have hexp : -(t + m + 1 : ℤ) - 1 = -((t : ℤ) + ((m + 1 : ℕ) : ℤ) + 1) := by omega
      have hcast_neg : ((-(t + m + 1 : ℤ) : ℤ) : ℂ) = -((t + m + 1 : ℕ) : ℂ) := by
        push_cast; ring
      dsimp only [g']
      rw [hexp, hcast_neg]
      linear_combination -ratFnDeriv a n c p ((rn + 1 + t : ℕ) : ℂ) *
        y ^ (-((t : ℤ) + ((m + 1 : ℕ) : ℤ) + 1)) * hch
    have hg'_bound :
        ∀ (t : ℕ) (y : ℂ), y ∈ Metric.ball w δ → ‖g' t y‖ ≤ (m + 1 : ℝ) * u t := by
      intro t y hy
      dsimp only [g']
      rw [norm_mul, norm_neg, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
      exact mul_le_mul_of_nonneg_left (hbound t y (hball_sub y hy)) (by positivity)
    have hderiv_tsum : HasDerivAt (fun x : ℂ ↦ ∑' t : ℕ, g t x) (∑' t : ℕ, g' t w) w :=
      hasDerivAt_tsum_of_isPreconnected (hu.mul_left (m + 1 : ℝ)) Metric.isOpen_ball
        (convex_ball w δ).isPreconnected hg_deriv hg'_bound (Metric.mem_ball_self hδ0)
        (Summable.of_norm_bounded hu₀ fun t ↦ hbound₀ t w hw.le) (Metric.mem_ball_self hδ0)
    rw [(hderiv_tsum.const_mul ((-1 : ℂ) ^ m * (m.factorial : ℂ))).deriv]
    dsimp only [g']
    rw [tsum_mul_left, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

/-- Termwise `(k - 1)`-th derivative of `Papers.arxiv_2109_10136.seriesInfClosed` on
`{z | 1 ≤ ‖z‖, z ≠ 1}` when the first `ωn - 1` Laurent coefficients vanish and `k + 1 ≤ ωn`. -/
theorem iteratedDeriv_seriesInfClosed (a n rn p ωn k : ℕ) (c : ℕ → ℕ → ℤ)
    (h_rn : n ≤ rn) (h_vanish : ∀ d, 1 ≤ d → d < ωn → laurentCoeff a n c d = 0)
    (hk1 : 1 ≤ k) (hkω : k + 1 ≤ ωn) {z : ℂ} (hz : 1 ≤ ‖z‖) (hz1 : z ≠ 1) :
    iteratedDeriv (k - 1) (seriesInfClosed a n rn p c) z =
      (-1 : ℂ) ^ (k - 1) * ((k - 1).factorial : ℂ) *
        ∑' t : ℕ, ratFnDeriv a n c p ((rn + 1 + t : ℕ) : ℂ) *
          ((t + k - 1).choose (k - 1) : ℂ) * z ^ (-(t + k : ℤ)) := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans_le hz).ne'
  have hcont : ContinuousAt (iteratedDeriv (k - 1) (seriesInfClosed a n rn p c)) z :=
    continuousAt_iteratedDeriv_of_analyticAt
      (analyticAt_seriesInfClosed a n rn p c hz0 (inv_mem_polylogDomain_of_one_le_norm hz hz1))
      (k - 1)
  let wseq : ℕ → ℂ := fun N ↦ (((1 + 1 / (N + 1 : ℝ) : ℝ) : ℂ)) * z
  have hw_tend : Tendsto wseq atTop (𝓝 z) := by
    have h0 : Tendsto (fun N : ℕ ↦ (N + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (by
        simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
          tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have h1 : Tendsto (fun N : ℕ ↦ (1 + 1 / (N + 1 : ℝ) : ℝ)) atTop (𝓝 1) := by
      simpa only [add_zero, one_div] using tendsto_const_nhds.add h0
    have h2 : Tendsto (fun N : ℕ ↦ ((1 + 1 / (N + 1 : ℝ) : ℝ) : ℂ)) atTop (𝓝 1) := by
      have hcomp := (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))).tendsto.comp h1
      simpa only [Function.comp_def, Complex.ofReal_one] using hcomp
    simpa only [one_mul] using h2.mul tendsto_const_nhds
  have hw_gt : ∀ N : ℕ, 1 < ‖wseq N‖ := fun N ↦ by
    dsimp only [wseq]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hgt1 : 1 < 1 + 1 / (N + 1 : ℝ) := by
      have : (0 : ℝ) < 1 / (N + 1 : ℝ) := by positivity
      linarith
    calc
      1 = 1 * 1 := by ring
      _ < (1 + 1 / (N + 1 : ℝ)) * 1 := by linarith
      _ ≤ (1 + 1 / (N + 1 : ℝ)) * ‖z‖ := mul_le_mul_of_nonneg_left hz (by positivity)
  obtain ⟨u, hu, hbound⟩ := summable_deriv_seriesInf_bound a n rn p ωn (k - 1) c h_rn h_vanish
    (by omega)
  have htend_tsum :
      Tendsto (fun N : ℕ ↦ ∑' t : ℕ, ratFnDeriv a n c p ((rn + 1 + t : ℕ) : ℂ) *
          ((t + k - 1).choose (k - 1) : ℂ) * (wseq N) ^ (-(t + k : ℤ)))
        atTop (𝓝 (∑' t : ℕ, ratFnDeriv a n c p ((rn + 1 + t : ℕ) : ℂ) *
          ((t + k - 1).choose (k - 1) : ℂ) * z ^ (-(t + k : ℤ)))) := by
    refine tendsto_tsum_of_dominated_convergence hu (fun t ↦ ?_)
      (Eventually.of_forall fun N t ↦ ?_)
    · exact (((hasDerivAt_zpow (-(t + k : ℤ)) z (Or.inl hz0)).continuousAt.tendsto).comp
        hw_tend).const_mul _
    · have h1 : t + (k - 1) = t + k - 1 := by omega
      have h2 : -((t : ℤ) + ((k - 1 : ℕ) : ℤ) + 1) = -((t : ℤ) + (k : ℤ)) := by omega
      have hbd := hbound t (wseq N) (hw_gt N).le
      rw [h1, h2] at hbd; exact hbd
  have htend_rhs :
      Tendsto (fun N : ℕ ↦ iteratedDeriv (k - 1) (seriesInfClosed a n rn p c) (wseq N))
        atTop (𝓝 ((-1 : ℂ) ^ (k - 1) * ((k - 1).factorial : ℂ) *
          ∑' t : ℕ, ratFnDeriv a n c p ((rn + 1 + t : ℕ) : ℂ) *
            ((t + k - 1).choose (k - 1) : ℂ) * z ^ (-(t + k : ℤ)))) := by
    have hcongr :
        (fun N : ℕ ↦ iteratedDeriv (k - 1) (seriesInfClosed a n rn p c) (wseq N)) =
        fun N : ℕ ↦ (-1 : ℂ) ^ (k - 1) * ((k - 1).factorial : ℂ) *
          ∑' t : ℕ, ratFnDeriv a n c p ((rn + 1 + t : ℕ) : ℂ) *
            ((t + k - 1).choose (k - 1) : ℂ) * (wseq N) ^ (-(t + k : ℤ)) := by
      ext N
      rw [iteratedDeriv_seriesInfClosed_of_one_lt_norm a n rn p ωn c h_rn h_vanish (k - 1)
        (by omega) (hw_gt N)]
      congr 1; refine tsum_congr fun t ↦ ?_
      rw [show t + (k - 1) = t + k - 1 by omega,
        show -((t : ℤ) + ((k - 1 : ℕ) : ℤ) + 1) = -((t : ℤ) + (k : ℤ)) by omega]
    rw [hcongr]; exact htend_tsum.const_mul _
  exact tendsto_nhds_unique (hcont.tendsto.comp hw_tend) htend_rhs

private lemma summable_deriv_seriesZero_bound (a n rn p ωn m : ℕ) (c : ℕ → ℕ → ℤ)
    (h_rn : n ≤ rn) (h_vanish : ∀ d, 1 ≤ d → d < ωn → laurentCoeff a n c d = 0)
    (hmω : m + 2 ≤ ωn) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ (t : ℕ) (w : ℂ), ‖w‖ ≤ 1 →
      ‖ratFnDeriv a n c p (-((rn + 1 + t : ℕ) : ℂ)) *
        ((2 * rn + 1 + t).choose m : ℂ) * w ^ (2 * rn + 1 + t - m)‖ ≤ u t := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_ratFnDeriv_of_laurentCoeff_eq_zero a n p ωn c (by omega)
    h_vanish (R := (rn + 1 : ℝ)) (by exact_mod_cast (by omega : n < rn + 1))
  refine ⟨fun t ↦ C * (2 : ℝ) ^ m / ((t + 1 : ℝ) ^ 2),
    (summable_one_div_add_one_sq.mul_left (C * (2 : ℝ) ^ m)).congr (fun t ↦ by ring), ?_⟩
  intro t w hw
  have ht_norm : ‖(-((rn + 1 + t : ℕ) : ℂ))‖ = (rn + 1 + t : ℝ) := by
    rw [norm_neg, Complex.norm_natCast]; push_cast; rfl
  have hw_le : ‖w ^ (2 * rn + 1 + t - m)‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg w) hw
  have h1 : (t + 1 : ℝ) ≤ (rn + 1 + t : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) rn]
  have hrat : ‖ratFnDeriv a n c p (-((rn + 1 + t : ℕ) : ℂ))‖ ≤
      C / (rn + 1 + t : ℝ) ^ (m + 2) := by
    have hbd := hC _ (by rw [ht_norm]; linarith [Nat.cast_nonneg (α := ℝ) t])
    rw [ht_norm] at hbd
    exact hbd.trans (div_le_div_of_nonneg_left hC0 (by positivity)
      (pow_le_pow_right₀ (one_le_add_one_nat rn t) (by omega : m + 2 ≤ ωn + p)))
  have hch : ‖((2 * rn + 1 + t).choose m : ℂ)‖ ≤ (2 : ℝ) ^ m * (rn + 1 + t : ℝ) ^ m := by
    rw [Complex.norm_natCast]
    have hle : (2 * rn + 1 + t).choose m ≤ (2 * (rn + 1 + t)) ^ m :=
      (Nat.choose_le_pow (2 * rn + 1 + t) m).trans (Nat.pow_le_pow_left (by omega) m)
    rw [← mul_pow]
    have hcast : ((2 * (rn + 1 + t) : ℕ) : ℝ) = 2 * (rn + 1 + t : ℝ) := by push_cast; ring
    rw [← hcast]; exact_mod_cast hle
  rw [norm_mul, norm_mul]
  calc
    ‖ratFnDeriv a n c p (-((rn + 1 + t : ℕ) : ℂ))‖ * ‖((2 * rn + 1 + t).choose m : ℂ)‖ *
        ‖w ^ (2 * rn + 1 + t - m)‖
        ≤ (C / (rn + 1 + t : ℝ) ^ (m + 2)) * ((2 : ℝ) ^ m * (rn + 1 + t : ℝ) ^ m) * 1 :=
          mul_le_mul (mul_le_mul hrat hch (norm_nonneg _) (div_nonneg hC0 (by positivity)))
            hw_le (norm_nonneg _) (by positivity)
    _ = C * (2 : ℝ) ^ m / (rn + 1 + t : ℝ) ^ 2 := by
          rw [mul_one, pow_add]; field_simp [(by positivity : (rn + 1 + t : ℝ) ≠ 0)]
    _ ≤ C * (2 : ℝ) ^ m / (t + 1 : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_left₀ (by positivity) h1 2)

/-- Absolute summability of the termwise `(k - 1)`-th derivative series of `seriesZeroClosed` for
`‖z‖ ≤ 1`. -/
theorem summable_iteratedDeriv_seriesZero_terms (a n rn p ωn k : ℕ) (c : ℕ → ℕ → ℤ)
    (h_rn : n ≤ rn) (h_vanish : ∀ d, 1 ≤ d → d < ωn → laurentCoeff a n c d = 0)
    (hk : 2 * rn + 2 ≤ k) (hkω : k + 1 ≤ ωn) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable (fun t : ℕ ↦
      ‖ratFnDeriv a n c p (-((k - 1 - rn + t : ℕ) : ℂ)) * ((k - 1 + t).choose (k - 1) : ℂ) *
        z ^ t‖) := by
  obtain ⟨u, hu, hbound⟩ := summable_deriv_seriesZero_bound a n rn p ωn (k - 1) c h_rn h_vanish
    (by omega)
  let s₀ : ℕ := k - 2 * rn - 2
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
    ((summable_nat_add_iff s₀).mpr hu)
  have h1 : rn + 1 + (t + s₀) = k - 1 - rn + t := by omega
  have h2 : 2 * rn + 1 + (t + s₀) = k - 1 + t := by omega
  have h3 : 2 * rn + 1 + (t + s₀) - (k - 1) = t := by omega
  have hbd := hbound (t + s₀) z hz
  rw [h3, h1, h2] at hbd; exact hbd

private lemma iteratedDeriv_seriesZeroClosed_of_norm_lt_one (a n rn p ωn : ℕ) (c : ℕ → ℕ → ℤ)
    (h_rn : n ≤ rn) (h_vanish : ∀ d, 1 ≤ d → d < ωn → laurentCoeff a n c d = 0)
    (m : ℕ) (hmω : m + 2 ≤ ωn) {w : ℂ} (hw : ‖w‖ < 1) :
    iteratedDeriv m (seriesZeroClosed a n rn p c) w =
      (m.factorial : ℂ) *
        ∑' t : ℕ, ratFnDeriv a n c p (-((rn + 1 + t : ℕ) : ℂ)) *
          ((2 * rn + 1 + t).choose m : ℂ) * w ^ (2 * rn + 1 + t - m) := by
  have h_a1 : laurentCoeff a n c 1 = 0 := h_vanish 1 le_rfl (by omega)
  induction m generalizing w with
  | zero =>
    have hw1 : w ≠ 1 := fun h1 ↦ by rw [h1, norm_one] at hw; exact lt_irrefl 1 hw
    rw [iteratedDeriv_zero, ← seriesZero_eq_closed a n rn p c h_rn h_a1 hw.le hw1,
      seriesZero_def, Nat.factorial_zero, Nat.cast_one, one_mul, ← tsum_mul_left]
    refine tsum_congr fun t ↦ ?_
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero]
    have hzpow : w ^ rn * w ^ (rn + 1 + t) = w ^ (2 * rn + 1 + t) := by
      rw [← pow_add]; congr 1; omega
    calc
      w ^ rn * (ratFnDeriv a n c p (-((rn + 1 + t : ℕ) : ℂ)) * w ^ (rn + 1 + t))
          = ratFnDeriv a n c p (-((rn + 1 + t : ℕ) : ℂ)) *
              (w ^ rn * w ^ (rn + 1 + t)) := by ring
      _ = ratFnDeriv a n c p (-((rn + 1 + t : ℕ) : ℂ)) * w ^ (2 * rn + 1 + t) := by rw [hzpow]
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by rwa [Metric.mem_ball, dist_zero_right]
    have hev : iteratedDeriv m (seriesZeroClosed a n rn p c) =ᶠ[𝓝 w]
        fun x ↦ (m.factorial : ℂ) *
          ∑' t : ℕ, ratFnDeriv a n c p (-((rn + 1 + t : ℕ) : ℂ)) *
            ((2 * rn + 1 + t).choose m : ℂ) * x ^ (2 * rn + 1 + t - m) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hw_ball] with x hx
      exact ih (by omega) (by rwa [Metric.mem_ball, dist_zero_right] at hx)
    rw [hev.deriv_eq]
    obtain ⟨u, hu, hbound⟩ :=
      summable_deriv_seriesZero_bound a n rn p ωn (m + 1) c h_rn h_vanish hmω
    obtain ⟨u₀, hu₀, hbound₀⟩ :=
      summable_deriv_seriesZero_bound a n rn p ωn m c h_rn h_vanish (by omega)
    let g : ℕ → ℂ → ℂ := fun t x ↦
      ratFnDeriv a n c p (-((rn + 1 + t : ℕ) : ℂ)) *
        ((2 * rn + 1 + t).choose m : ℂ) * x ^ (2 * rn + 1 + t - m)
    let g' : ℕ → ℂ → ℂ := fun t x ↦
      ((m + 1 : ℕ) : ℂ) * (ratFnDeriv a n c p (-((rn + 1 + t : ℕ) : ℂ)) *
        ((2 * rn + 1 + t).choose (m + 1) : ℂ) * x ^ (2 * rn + 1 + t - (m + 1)))
    have hg_deriv :
        ∀ (t : ℕ) (y : ℂ), y ∈ Metric.ball (0 : ℂ) 1 → HasDerivAt (g t) (g' t y) y := by
      intro t y _
      refine ((hasDerivAt_pow (2 * rn + 1 + t - m) y).const_mul _).congr_deriv ?_
      dsimp only [g']
      by_cases hle : m + 1 ≤ 2 * rn + 1 + t
      · have hnat := Nat.choose_succ_right_eq (2 * rn + 1 + t) m
        have hch : ((2 * rn + 1 + t).choose m : ℂ) * ((2 * rn + 1 + t - m : ℕ) : ℂ) =
            ((m + 1 : ℕ) : ℂ) * ((2 * rn + 1 + t).choose (m + 1) : ℂ) := by
          have hcast : (((2 * rn + 1 + t).choose (m + 1) * (m + 1) : ℕ) : ℂ) =
              (((2 * rn + 1 + t).choose m * (2 * rn + 1 + t - m) : ℕ) : ℂ) := by
            exact_mod_cast hnat
          rw [Nat.cast_mul, Nat.cast_mul] at hcast; linear_combination -hcast
        rw [show 2 * rn + 1 + t - m - 1 = 2 * rn + 1 + t - (m + 1) by omega]
        linear_combination ratFnDeriv a n c p (-((rn + 1 + t : ℕ) : ℂ)) *
          y ^ (2 * rn + 1 + t - (m + 1)) * hch
      · have hlt' : 2 * rn + 1 + t < m + 1 := by omega
        rw [Nat.choose_eq_zero_of_lt hlt', Nat.cast_zero, mul_zero, zero_mul, mul_zero,
          show 2 * rn + 1 + t - m = 0 by omega, Nat.cast_zero, zero_mul, mul_zero]
    have hg'_bound :
        ∀ (t : ℕ) (y : ℂ), y ∈ Metric.ball (0 : ℂ) 1 → ‖g' t y‖ ≤ (m + 1 : ℝ) * u t := by
      intro t y hy
      have hy1 : ‖y‖ ≤ 1 := (by rwa [Metric.mem_ball, dist_zero_right] at hy : ‖y‖ < 1).le
      dsimp only [g']
      rw [norm_mul, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
      exact mul_le_mul_of_nonneg_left (hbound t y hy1) (by positivity)
    have hderiv_tsum : HasDerivAt (fun x : ℂ ↦ ∑' t : ℕ, g t x) (∑' t : ℕ, g' t w) w :=
      hasDerivAt_tsum_of_isPreconnected (hu.mul_left (m + 1 : ℝ)) Metric.isOpen_ball
        (convex_ball (0 : ℂ) 1).isPreconnected hg_deriv hg'_bound
        (Metric.mem_ball_self zero_lt_one)
        (Summable.of_norm_bounded hu₀ fun t ↦ hbound₀ t 0 (by simp)) hw_ball
    rw [(hderiv_tsum.const_mul (m.factorial : ℂ)).deriv]
    dsimp only [g']
    rw [tsum_mul_left, Nat.factorial_succ, Nat.cast_mul]; ring

/-- Termwise `(k - 1)`-th derivative of `Papers.arxiv_2109_10136.seriesZeroClosed` on
`{z | ‖z‖ ≤ 1, z ≠ 1}` when the first `ωn - 1` Laurent coefficients vanish, `2 * rn + 2 ≤ k`, and
`k + 1 ≤ ωn`. -/
theorem iteratedDeriv_seriesZeroClosed (a n rn p ωn k : ℕ) (c : ℕ → ℕ → ℤ)
    (h_rn : n ≤ rn) (h_vanish : ∀ d, 1 ≤ d → d < ωn → laurentCoeff a n c d = 0)
    (hk : 2 * rn + 2 ≤ k) (hkω : k + 1 ≤ ωn) {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) :
    iteratedDeriv (k - 1) (seriesZeroClosed a n rn p c) z =
      ((k - 1).factorial : ℂ) *
        ∑' t : ℕ, ratFnDeriv a n c p (-((k - 1 - rn + t : ℕ) : ℂ)) *
          ((k - 1 + t).choose (k - 1) : ℂ) * z ^ t := by
  have hcont : ContinuousAt (iteratedDeriv (k - 1) (seriesZeroClosed a n rn p c)) z :=
    continuousAt_iteratedDeriv_of_analyticAt
      (analyticAt_seriesZeroClosed a n rn p c (mem_polylogDomain_of_norm_le_one hz hz1)) (k - 1)
  let wseq : ℕ → ℂ := fun N ↦ (((1 - 1 / (N + 2 : ℝ) : ℝ) : ℂ)) * z
  have hw_tend : Tendsto wseq atTop (𝓝 z) := by
    have h0 : Tendsto (fun N : ℕ ↦ (N + 2 : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (by
        simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
          tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
    have h1 : Tendsto (fun N : ℕ ↦ (1 - 1 / (N + 2 : ℝ) : ℝ)) atTop (𝓝 1) := by
      simpa only [sub_zero, one_div] using tendsto_const_nhds.sub h0
    have h2 : Tendsto (fun N : ℕ ↦ ((1 - 1 / (N + 2 : ℝ) : ℝ) : ℂ)) atTop (𝓝 1) := by
      have hcomp := (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))).tendsto.comp h1
      simpa only [Function.comp_def, Complex.ofReal_one] using hcomp
    simpa only [one_mul] using h2.mul tendsto_const_nhds
  have hw_lt : ∀ N : ℕ, ‖wseq N‖ < 1 := fun N ↦ by
    dsimp only [wseq]
    have hnn : 0 ≤ 1 - 1 / (N + 2 : ℝ) := by
      have : 1 / (N + 2 : ℝ) ≤ 1 := div_le_one_of_le₀
        (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by positivity)
      linarith
    have hlt1 : 1 - 1 / (N + 2 : ℝ) < 1 := by
      have : (0 : ℝ) < 1 / (N + 2 : ℝ) := by positivity
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
    calc
      (1 - 1 / (N + 2 : ℝ)) * ‖z‖ ≤ (1 - 1 / (N + 2 : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hz hnn
      _ = 1 - 1 / (N + 2 : ℝ) := mul_one _
      _ < 1 := hlt1
  obtain ⟨u, hu, hbound⟩ := summable_deriv_seriesZero_bound a n rn p ωn (k - 1) c h_rn h_vanish
    (by omega)
  have htend_tsum :
      Tendsto (fun N : ℕ ↦ ∑' t : ℕ, ratFnDeriv a n c p (-((rn + 1 + t : ℕ) : ℂ)) *
          ((2 * rn + 1 + t).choose (k - 1) : ℂ) * (wseq N) ^ (2 * rn + 1 + t - (k - 1)))
        atTop (𝓝 (∑' t : ℕ, ratFnDeriv a n c p (-((rn + 1 + t : ℕ) : ℂ)) *
          ((2 * rn + 1 + t).choose (k - 1) : ℂ) * z ^ (2 * rn + 1 + t - (k - 1)))) :=
    tendsto_tsum_of_dominated_convergence hu
      (fun t ↦ ((continuous_pow _).continuousAt.tendsto.comp hw_tend).const_mul _)
      (Eventually.of_forall fun N t ↦ hbound t (wseq N) (hw_lt N).le)
  have htend_rhs :
      Tendsto (fun N : ℕ ↦ iteratedDeriv (k - 1) (seriesZeroClosed a n rn p c) (wseq N))
        atTop (𝓝 (((k - 1).factorial : ℂ) *
          ∑' t : ℕ, ratFnDeriv a n c p (-((rn + 1 + t : ℕ) : ℂ)) *
            ((2 * rn + 1 + t).choose (k - 1) : ℂ) * z ^ (2 * rn + 1 + t - (k - 1)))) := by
    have hcongr :
        (fun N : ℕ ↦ iteratedDeriv (k - 1) (seriesZeroClosed a n rn p c) (wseq N)) =
        fun N : ℕ ↦ ((k - 1).factorial : ℂ) *
          ∑' t : ℕ, ratFnDeriv a n c p (-((rn + 1 + t : ℕ) : ℂ)) *
            ((2 * rn + 1 + t).choose (k - 1) : ℂ) * (wseq N) ^ (2 * rn + 1 + t - (k - 1)) :=
      funext fun N ↦ iteratedDeriv_seriesZeroClosed_of_norm_lt_one a n rn p ωn c h_rn h_vanish
        (k - 1) (by omega) (hw_lt N)
    rw [hcongr]; exact htend_tsum.const_mul _
  rw [tendsto_nhds_unique (hcont.tendsto.comp hw_tend) htend_rhs]
  congr 1
  let s₀ : ℕ := k - 2 * rn - 2
  have hsum_full : Summable (fun t : ℕ ↦ ratFnDeriv a n c p (-((rn + 1 + t : ℕ) : ℂ)) *
      ((2 * rn + 1 + t).choose (k - 1) : ℂ) * z ^ (2 * rn + 1 + t - (k - 1))) :=
    Summable.of_norm_bounded hu fun t ↦ hbound t z hz
  rw [← hsum_full.sum_add_tsum_nat_add s₀,
    Finset.sum_eq_zero fun t ht ↦ by
      rw [Nat.choose_eq_zero_of_lt (by have := Finset.mem_range.mp ht; omega)]; simp,
    zero_add]
  refine tsum_congr fun t ↦ ?_
  have h1 : rn + 1 + (t + s₀) = k - 1 - rn + t := by omega
  have h2 : 2 * rn + 1 + (t + s₀) = k - 1 + t := by omega
  have h3 : 2 * rn + 1 + (t + s₀) - (k - 1) = t := by omega
  rw [h3, h1, h2]

/-- For `z ≠ 0`, `z ∈ polylogDomain`, and `z⁻¹ ∈ polylogDomain`, the `m`-th iterated derivative
of `Papers.arxiv_2109_10136.seriesSymClosed` equals the difference of the `m`-th iterated
derivatives of `seriesInfClosed` and `seriesZeroClosed`. -/
theorem iteratedDeriv_seriesSymClosed (a n rn p m : ℕ) (c : ℕ → ℕ → ℤ) {z : ℂ}
    (hz0 : z ≠ 0) (hz : z ∈ polylogDomain) (hzinv : z⁻¹ ∈ polylogDomain) :
    iteratedDeriv m (seriesSymClosed a n rn p c) z =
      iteratedDeriv m (seriesInfClosed a n rn p c) z -
        iteratedDeriv m (seriesZeroClosed a n rn p c) z := by
  rw [funext (seriesSymClosed_eq_sub a n rn p c)]
  exact iteratedDeriv_fun_sub
    (analyticAt_seriesInfClosed a n rn p c hz0 hzinv).contDiffAt
    (analyticAt_seriesZeroClosed a n rn p c hz).contDiffAt

end IteratedDerivativeBridges

end Papers.arxiv_2109_10136
