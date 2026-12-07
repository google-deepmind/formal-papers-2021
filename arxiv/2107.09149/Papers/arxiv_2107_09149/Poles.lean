module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faqruddin Ali Azam, Edward Richmond, "On
   the Generating Function for Intervals in Young's Lattice", arXiv:2107.09149,
   https://arxiv.org/abs/2107.09149, DOI: https://doi.org/10.37236/11407. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09149.DominantPole
public import Papers.arxiv_2107_09149.Recursion

/-!
# Multivariate Summands $R_{i, r}$ and Single-Variable Specializations $Q_k(X_m)$

This module formalizes the first part of Section 4 (pp. 9–10) of Azam–Richmond
(`arXiv:2107.09149v1`), under standard Lean axioms:

1. **Multivariate summands $R_{i, r}$ and denominator polynomiality**: we define `summandRir` in
   `FractionRing (MvPolynomial (Fin (k + 1)) K)`, prove the divided rational recursion for
   `genRatFunc` and `genSeries`, and record the existential polynomiality corollary for
   $D_k \cdot Q_k$.
2. **Single-variable specialization $X_m = (X^{m+1}, X, \dots, X, 1)$**: we define
   `singleVarSubstPoly`, `singleVarDenPoly`, `singleVarNumPoly`, `singleVarRatFunc`, and
   `singleVarSummandRir`, bridge `singleVarDenPoly * singleVarGenSeries = singleVarNumPoly` in
   `R⟦X⟧`, prove the general single-variable recursion (`singleVarRatFunc_recursion_general`) and
   its $x$-numerator specialization for $k \ge 2$ or $(k, m) = (1, 0)$, and establish closed forms
   for $Q_1(X_m)$ and $Q_2(X_m)$ along with exact compiled-source discrepancy witnesses.

## Main declarations

- `Papers.«arxiv-2107.09149».summandRir`,
  `Papers.«arxiv-2107.09149».genRatFunc_eq_add_sum_summandRir`,
  `Papers.«arxiv-2107.09149».genSeries_eq_add_sum_summandRir`,
  `Papers.«arxiv-2107.09149».exists_poly_genDenPoly_mul_genSeries`: multivariate summands $R_{i, r}$
  and divided recursion.
- `Papers.«arxiv-2107.09149».singleVarSubstPoly`, `Papers.«arxiv-2107.09149».singleVarDenPoly`,
  `Papers.«arxiv-2107.09149».singleVarNumPoly`, `Papers.«arxiv-2107.09149».singleVarRatFunc`,
  `Papers.«arxiv-2107.09149».singleVarSummandRir`,
  `Papers.«arxiv-2107.09149».singleVarDenPoly_mul_singleVarGenSeries`,
  `Papers.«arxiv-2107.09149».singleVarRatFunc_recursion_general`,
  `Papers.«arxiv-2107.09149».singleVarRatFunc_recursion`: single-variable rational generating
  functions $Q_k(X_m)$ and their recursion.
- `Papers.«arxiv-2107.09149».singleVarRatFunc_one`,
  `Papers.«arxiv-2107.09149».singleVarRatFunc_two`,
  `Papers.«arxiv-2107.09149».erratum_singleVarRatFunc_recursion_one_one_ne`,
  `Papers.«arxiv-2107.09149».erratum_singleVarRatFunc_two_display_ne`: closed forms for $Q_1(X_m)$
  and $Q_2(X_m)$ and compiled-source discrepancy witnesses.

## Source correspondence

Source file: `main_v3.tex` (`arXiv:2107.09149v1`):
- Section 4 (p. 9, lines 604–624, `\label{Eq:Main_theorem_summands}`, `\label{P:denominator}`):
  `summandRir`, `genRatFunc_eq_add_sum_summandRir`, `genSeries_eq_add_sum_summandRir`,
  `exists_poly_genDenPoly_mul_genSeries`.
- Section 4 (pp. 9–10, lines 634–642, `\label{Eq:single_variable_recursion}`):
  `singleVarSubstPoly`, `singleVarDenPoly`, `singleVarNumPoly`,
  `singleVarDenPoly_mul_singleVarGenSeries`, `singleVarRatFunc`, `singleVarSummandRir`,
  `singleVarRatFunc_recursion_general`, `singleVarRatFunc_recursion`,
  `erratum_singleVarRatFunc_recursion_one_one_ne`.
- Section 4 (p. 10, lines 652–658, `\label{P:Q_k^m_singularities}`): `singleVarRatFunc_one`,
  `singleVarRatFunc_two`, `erratum_singleVarRatFunc_two_display_ne`.

## Formalization notes

- In `arXiv:2107.09149v1`, Section 4, Equation (4.2) (`\label{Eq:single_variable_recursion}`,
  line 638), the first summand on the right-hand side is written $\frac{x \cdot Q_{k-1}(X_m)}
  {1 - x^{k+m}}$. Under $X_m = (x^{m+1}, x, \dots, x, 1)$, the $k$-th variable $x_k$ specializes to
  $x$ when $k \ge 2$ or $m = 0$, but to $x^{m+1}$ when $k = 1$ and $m \ge 1$
  (`erratum_singleVarRatFunc_recursion_one_one_ne` witnesses $Q_1(X_1)(1/2) = 7/9 \ne 10/9$).
  `singleVarRatFunc_recursion_general` states the exact numerator
  `if k = 1 then X ^ (m + 1) else X` for all $k \ge 1, m \ge 0$.
- In `arXiv:2107.09149v1`, Section 4, proof of Proposition 4.3 (line 657), $Q_2(X_m)$ is displayed
  as $\frac{3x^{m+2} - 2x^{2m+3} - 2x^{2m+4} + x^{3m+6}}{(1 - x)^2 (1 - x^{m+2})^3}$. Substituting
  $X_m$ into $Q_2(x_1, x_2, y)$ gives $\frac{3x^{m+2} - x^{2m+3} - 3x^{2m+4} + x^{3m+6}}
  {(1 - x^{m+1})^2 (1 - x^{m+2})^3}$ (`singleVarRatFunc_two`), which is distinct in `RatFunc ℝ` for
  every $m \ge 0$ (`erratum_singleVarRatFunc_two_display_ne`), while still having poles of order at
  most $3$ away from $x = 1$.
-/

@[expose] public section

open scoped BigOperators Polynomial PowerSeries

namespace Papers.arxiv_2107_09149

/-! ### 1. Multivariate Summands $R_{i, r}$, Divided Recursion & Denominator Polynomiality -/

/-- Multivariate rational summand
$$R_{i, r}(x_1, \dots, x_k, y) =
  \frac{y^r p_k \cdot Q_i \cdot Q_{k-r}(Z_r)}{(1 - p_k)(1 - y^r p_r)}$$
in `FractionRing (MvPolynomial (Fin (k + 1)) K)` for `i < r ≤ k` (and `0` outside that range). -/
noncomputable def summandRir (K : Type*) [Field K] (k i r : ℕ) :
    FractionRing (MvPolynomial (Fin (k + 1)) K) :=
  if h : i < r ∧ r ≤ k then
    let alg := algebraMap (MvPolynomial (Fin (k + 1)) K)
      (FractionRing (MvPolynomial (Fin (k + 1)) K))
    (alg (MvPolynomial.X (Fin.last k) ^ r * polySquareFreeMonomial K k k) *
        renameRatFunc K (h.1.le.trans h.2) (genRatFunc K i) *
        substParamZRatFunc K (by omega : 1 ≤ r) h.2 (genRatFunc K (k - r))) /
      (alg (1 - polySquareFreeMonomial K k k) *
        alg (1 - MvPolynomial.X (Fin.last k) ^ r * polySquareFreeMonomial K k r))
  else 0

/-- Definitional unfolding of `summandRir`. -/
theorem summandRir_def (K : Type*) [Field K] (k i r : ℕ) :
    summandRir K k i r =
      if h : i < r ∧ r ≤ k then
        let alg := algebraMap (MvPolynomial (Fin (k + 1)) K)
          (FractionRing (MvPolynomial (Fin (k + 1)) K))
        (alg (MvPolynomial.X (Fin.last k) ^ r * polySquareFreeMonomial K k k) *
            renameRatFunc K (h.1.le.trans h.2) (genRatFunc K i) *
            substParamZRatFunc K (by omega : 1 ≤ r) h.2 (genRatFunc K (k - r))) /
          (alg (1 - polySquareFreeMonomial K k k) *
            alg (1 - MvPolynomial.X (Fin.last k) ^ r * polySquareFreeMonomial K k r))
      else 0 := rfl

/-- Unfolding of `summandRir K k i r` when `i < r` and `r ≤ k`. -/
theorem summandRir_of_lt_of_le (K : Type*) [Field K] {k i r : ℕ} (hir : i < r) (hrk : r ≤ k) :
    let alg := algebraMap (MvPolynomial (Fin (k + 1)) K)
      (FractionRing (MvPolynomial (Fin (k + 1)) K))
    summandRir K k i r =
      (alg (MvPolynomial.X (Fin.last k) ^ r * polySquareFreeMonomial K k k) *
          renameRatFunc K (hir.le.trans hrk) (genRatFunc K i) *
          substParamZRatFunc K (by omega : 1 ≤ r) hrk (genRatFunc K (k - r))) /
        (alg (1 - polySquareFreeMonomial K k k) *
          alg (1 - MvPolynomial.X (Fin.last k) ^ r * polySquareFreeMonomial K k r)) := by
  dsimp only
  rw [summandRir_def, dite_eq_left ⟨hir, hrk⟩]

private theorem one_sub_polySquareFreeMonomial_ne_zero (K : Type*) [Field K] {k : ℕ} (hk : 1 ≤ k) :
    (1 - polySquareFreeMonomial K k k : MvPolynomial (Fin (k + 1)) K) ≠ 0 := by
  intro hz
  have hc := congrArg MvPolynomial.constantCoeff hz
  rw [map_sub, map_one, constantCoeff_polySquareFreeMonomial K hk le_rfl, sub_zero, map_zero] at hc
  exact one_ne_zero hc

private theorem one_sub_yrPow_poly_ne_zero' (K : Type*) [Field K] {k r : ℕ}
    (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    (1 - MvPolynomial.X (Fin.last k) ^ r * polySquareFreeMonomial K k r :
      MvPolynomial (Fin (k + 1)) K) ≠ 0 := by
  intro hz
  have hc := congrArg MvPolynomial.constantCoeff hz
  rw [map_sub, map_one, map_mul, constantCoeff_polySquareFreeMonomial K hr1 hrk, mul_zero,
    sub_zero, map_zero] at hc
  exact one_ne_zero hc

/-- Divided multivariate rational recursion:
$$Q_k = \frac{x_k Q_{k-1}}{1 - p_k} + \sum_{r=1}^k \sum_{i=0}^{r-1} R_{i, r}$$
in `FractionRing (MvPolynomial (Fin (k + 1)) K)` for `1 ≤ k`. -/
theorem genRatFunc_eq_add_sum_summandRir (K : Type*) [Field K] {k : ℕ} (hk : 1 ≤ k) :
    let alg := algebraMap (MvPolynomial (Fin (k + 1)) K)
      (FractionRing (MvPolynomial (Fin (k + 1)) K))
    genRatFunc K k =
      (alg (MvPolynomial.X (Fin.castSucc ⟨k - 1, by omega⟩)) *
          renameRatFunc K (Nat.sub_le k 1) (genRatFunc K (k - 1))) /
        alg (1 - polySquareFreeMonomial K k k) +
      ∑ r ∈ Finset.Icc 1 k, ∑ i ∈ Finset.range r, summandRir K k i r := by
  dsimp only
  set alg := algebraMap (MvPolynomial (Fin (k + 1)) K)
    (FractionRing (MvPolynomial (Fin (k + 1)) K))
  have h1p_ne : alg (1 - polySquareFreeMonomial K k k) ≠ 0 :=
    (IsFractionRing.to_map_eq_zero_iff
      (K := FractionRing (MvPolynomial (Fin (k + 1)) K))).not.mpr
      (one_sub_polySquareFreeMonomial_ne_zero K hk)
  have h1p_eq : alg (1 - polySquareFreeMonomial K k k) = 1 - alg (polySquareFreeMonomial K k k) :=
    by rw [map_sub, map_one]
  refine mul_left_cancel₀ h1p_ne ?_
  rw [h1p_eq, genRatFunc_recursion K hk, ← h1p_eq, mul_add, mul_div_cancel₀ _ h1p_ne,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  obtain ⟨hr1, hrk⟩ := Finset.mem_Icc.mp hr
  have hB_ne : alg (1 - MvPolynomial.X (Fin.last k) ^ r * polySquareFreeMonomial K k r) ≠ 0 :=
    (IsFractionRing.to_map_eq_zero_iff
      (K := FractionRing (MvPolynomial (Fin (k + 1)) K))).not.mpr
      (one_sub_yrPow_poly_ne_zero' K hr1 hrk)
  rw [dite_eq_left ⟨hr1, hrk⟩, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hir : i < r := Finset.mem_range.mp hi
  have hik : i ≤ k := hir.le.trans hrk
  rw [dite_eq_left hik, summandRir_of_lt_of_le K hir hrk]
  dsimp only [alg] at h1p_ne hB_ne ⊢
  field_simp [h1p_ne, hB_ne]

/-- Formal power-series version of the divided recursion in `MvPowerSeries (Fin (k + 1)) K`. -/
theorem genSeries_eq_add_sum_summandRir (K : Type*) [Field K] {k : ℕ} (hk : 1 ≤ k) :
    genSeries K k =
      (MvPowerSeries.X (Fin.castSucc ⟨k - 1, by omega⟩) *
          MvPowerSeries.rename (embedVars (Nat.sub_le k 1)) (genSeries K (k - 1))) /
        (1 - squareFreeMonomial K k k) +
      ∑ r ∈ Finset.Icc 1 k, ∑ i ∈ Finset.range r,
        ((MvPowerSeries.X (Fin.last k) ^ r * squareFreeMonomial K k k *
            (if hik : i ≤ k then MvPowerSeries.rename (embedVars hik) (genSeries K i) else 0) *
            MvPowerSeries.subst (substParamZ K k r) (genSeries K (k - r))) /
          ((1 - squareFreeMonomial K k k) *
            (1 - MvPowerSeries.X (Fin.last k) ^ r * squareFreeMonomial K k r))) := by
  have hc1 : MvPowerSeries.constantCoeff (1 - squareFreeMonomial K k k) ≠ 0 := by
    rw [map_sub, map_one, constantCoeff_squareFreeMonomial_of_pos K hk hk, sub_zero]
    exact one_ne_zero
  have hunit : IsUnit (1 - squareFreeMonomial K k k) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]; exact hc1.isUnit
  refine hunit.mul_left_cancel ?_
  rw [genSeries_recursion K hk, mul_add, mul_comm (1 - squareFreeMonomial K k k),
    mvPowerSeries_div_mul_cancel _ hc1, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr1 := (Finset.mem_Icc.mp hr).1
  have hcr : MvPowerSeries.constantCoeff
      (1 - MvPowerSeries.X (Fin.last k) ^ r * squareFreeMonomial K k r) ≠ 0 := by
    rw [constantCoeff_one_sub_yrPow K k hr1]; exact one_ne_zero
  have hprod_c : MvPowerSeries.constantCoeff
      ((1 - squareFreeMonomial K k k) *
        (1 - MvPowerSeries.X (Fin.last k) ^ r * squareFreeMonomial K k r)) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hc1 hcr
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set P := 1 - squareFreeMonomial K k k
  set B := 1 - MvPowerSeries.X (Fin.last k) ^ r * squareFreeMonomial K k r
  set A := MvPowerSeries.X (Fin.last k) ^ r * squareFreeMonomial K k k
  set C := if hik : i ≤ k then MvPowerSeries.rename (embedVars hik) (genSeries K i) else 0
  set D := MvPowerSeries.subst (substParamZ K k r) (genSeries K (k - r))
  have hB_unit : IsUnit B := MvPowerSeries.isUnit_iff_constantCoeff.mpr hcr.isUnit
  refine hB_unit.mul_right_cancel ?_
  calc A / B * C * D * B
      = (A / B * B) * C * D := by ring
    _ = A * C * D := by rw [mvPowerSeries_div_mul_cancel _ hcr]
    _ = ((A * C * D) / (P * B)) * (P * B) :=
        (mvPowerSeries_div_mul_cancel (A * C * D) hprod_c).symm
    _ = P * ((A * C * D) / (P * B)) * B := by ring

/-- Existential polynomiality corollary of `genDenPoly_mul_genSeries_eq_genNumPoly`: for every
commutative ring `R` and `k : ℕ`, the product $D_k \cdot Q_k$ is a polynomial. -/
theorem exists_poly_genDenPoly_mul_genSeries (R : Type*) [CommRing R] (k : ℕ) :
    ∃ P : MvPolynomial (Fin (k + 1)) R,
      (genDenPoly R k : MvPowerSeries (Fin (k + 1)) R) * genSeries R k =
        (P : MvPowerSeries (Fin (k + 1)) R) :=
  ⟨genNumPoly R k, genDenPoly_mul_genSeries_eq_genNumPoly R k⟩

/-! ### 2. Single-Variable Specialization $X_m = (X^{m+1}, X, \dots, X, 1)$ & Recursion -/

/-- Polynomial specialization tuple $X_m = (X^{m+1}, X, \dots, X, 1)$ sending $x_1 \mapsto X^{m+1}$,
$x_i \mapsto X$ for $2 \le i \le k$, and $y \mapsto 1$. -/
noncomputable def singleVarSubstPoly (R : Type*) [CommRing R] (k m : ℕ) (s : Fin (k + 1)) : R[X] :=
  Fin.lastCases 1 (fun i : Fin k ↦ if i.1 = 0 then Polynomial.X ^ (m + 1) else Polynomial.X) s

/-- Definitional unfolding of `singleVarSubstPoly`. -/
theorem singleVarSubstPoly_def (R : Type*) [CommRing R] (k m : ℕ) (s : Fin (k + 1)) :
    singleVarSubstPoly R k m s =
      Fin.lastCases 1
        (fun i : Fin k ↦ if i.1 = 0 then Polynomial.X ^ (m + 1) else Polynomial.X) s := rfl

/-- `singleVarSubstPoly` sends the last variable $y$ (`Fin.last k`) to `1`. -/
@[simp, grind =]
theorem singleVarSubstPoly_last (R : Type*) [CommRing R] (k m : ℕ) :
    singleVarSubstPoly R k m (Fin.last k) = 1 := by
  rw [singleVarSubstPoly_def, Fin.lastCases_last]

/-- `singleVarSubstPoly` sends `Fin.castSucc i` to `X ^ (m + 1)` if `i.1 = 0`, else `X`. -/
@[simp, grind =]
theorem singleVarSubstPoly_castSucc (R : Type*) [CommRing R] (k m : ℕ) (i : Fin k) :
    singleVarSubstPoly R k m (Fin.castSucc i) =
      if i.1 = 0 then Polynomial.X ^ (m + 1) else Polynomial.X := by
  rw [singleVarSubstPoly_def, Fin.lastCases_castSucc]

/-- Single-variable denominator polynomial $D_k(X_m) \in R[X]$. -/
noncomputable def singleVarDenPoly (R : Type*) [CommRing R] (k m : ℕ) : R[X] :=
  MvPolynomial.aeval (singleVarSubstPoly R k m) (genDenPoly R k)

/-- Definitional unfolding of `singleVarDenPoly`. -/
theorem singleVarDenPoly_def (R : Type*) [CommRing R] (k m : ℕ) :
    singleVarDenPoly R k m = MvPolynomial.aeval (singleVarSubstPoly R k m) (genDenPoly R k) := rfl

/-- Single-variable numerator polynomial $N_k(X_m) \in R[X]$. -/
noncomputable def singleVarNumPoly (R : Type*) [CommRing R] (k m : ℕ) : R[X] :=
  MvPolynomial.aeval (singleVarSubstPoly R k m) (genNumPoly R k)

/-- Definitional unfolding of `singleVarNumPoly`. -/
theorem singleVarNumPoly_def (R : Type*) [CommRing R] (k m : ℕ) :
    singleVarNumPoly R k m = MvPolynomial.aeval (singleVarSubstPoly R k m) (genNumPoly R k) := rfl

@[simp, grind =]
theorem singleVarDenPoly_zero_left (R : Type*) [CommRing R] (m : ℕ) :
    singleVarDenPoly R 0 m = 1 := by
  simp [singleVarDenPoly_def]

@[simp, grind =]
theorem singleVarNumPoly_zero_left (R : Type*) [CommRing R] (m : ℕ) :
    singleVarNumPoly R 0 m = 1 := by
  simp [singleVarNumPoly_def]

private theorem aeval_singleVarSubstPoly_polySquareFreeMonomial (R : Type*) [CommRing R]
    {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) (m : ℕ) :
    MvPolynomial.aeval (singleVarSubstPoly R k m) (polySquareFreeMonomial R k r) =
      (Polynomial.X : R[X]) ^ (r + m) := by
  rw [polySquareFreeMonomial_def, map_prod]
  let i₀ : Fin k := ⟨0, by omega⟩
  have hi₀ : i₀ ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < r) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1⟩
  rw [← Finset.mul_prod_erase _ _ hi₀, MvPolynomial.aeval_X, singleVarSubstPoly_castSucc,
    ite_eq_left rfl]
  have hrest : (∏ x ∈ (Finset.univ.filter (fun i : Fin k ↦ i.1 < r)).erase i₀,
      MvPolynomial.aeval (singleVarSubstPoly R k m)
        (MvPolynomial.X (Fin.castSucc x) : MvPolynomial (Fin (k + 1)) R)) =
      (Polynomial.X : R[X]) ^ (r - 1) := by
    have hcongr : ∀ x ∈ (Finset.univ.filter (fun i : Fin k ↦ i.1 < r)).erase i₀,
        MvPolynomial.aeval (singleVarSubstPoly R k m)
          (MvPolynomial.X (Fin.castSucc x) : MvPolynomial (Fin (k + 1)) R) =
          (Polynomial.X : R[X]) := fun x hx ↦ by
      have hx0 : x.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hx).1 (Fin.ext h0)
      rw [MvPolynomial.aeval_X, singleVarSubstPoly_castSucc, ite_eq_right hx0]
    have hcard : ((Finset.univ.filter (fun i : Fin k ↦ i.1 < r)).erase i₀).card = r - 1 := by
      rw [Finset.card_erase_of_mem hi₀]
      have hbij : (Finset.univ.filter (fun i : Fin k ↦ i.1 < r)).card = (Finset.range r).card :=
        Finset.card_bij (fun i _ ↦ i.1)
          (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun b hb ↦ ⟨⟨b, lt_of_lt_of_le (Finset.mem_range.mp hb) hrk⟩,
            by simp [Finset.mem_range.mp hb], rfl⟩)
      simpa using congrArg (· - 1) hbij
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const, hcard]
  rw [hrest, ← pow_add, show m + 1 + (r - 1) = r + m by omega]

/-- Explicit cyclotomic product formula for $D_k(X_m)$:
$$D_k(X_m) = \prod_{r=1}^k (1 - X^{r+m})^{r+1}.$$ -/
theorem singleVarDenPoly_eq_prod (R : Type*) [CommRing R] (k m : ℕ) :
    singleVarDenPoly R k m =
      ∏ r ∈ Finset.Icc 1 k, (1 - (Polynomial.X : R[X]) ^ (r + m)) ^ (r + 1) := by
  rw [singleVarDenPoly_def, genDenPoly_def, map_prod]
  refine Finset.prod_congr rfl fun r hr ↦ ?_
  obtain ⟨hr1, hrk⟩ := Finset.mem_Icc.mp hr
  rw [map_prod]
  have hcongr : ∀ j ∈ Finset.Icc 0 r,
      MvPolynomial.aeval (singleVarSubstPoly R k m)
        (1 - MvPolynomial.X (Fin.last k) ^ j * polySquareFreeMonomial R k r) =
        1 - (Polynomial.X : R[X]) ^ (r + m) := fun j _ ↦ by
    rw [map_sub, map_one, map_mul, map_pow, MvPolynomial.aeval_X, singleVarSubstPoly_last,
      one_pow, one_mul, aeval_singleVarSubstPoly_polySquareFreeMonomial R hr1 hrk m]
  rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Nat.card_Icc, Nat.sub_zero]

/-- Over any field `K`, `singleVarDenPoly K k m` is nonzero. -/
theorem singleVarDenPoly_ne_zero (K : Type*) [Field K] (k m : ℕ) :
    singleVarDenPoly K k m ≠ 0 := by
  rw [singleVarDenPoly_eq_prod]
  exact Finset.prod_ne_zero_iff.mpr fun r hr ↦ pow_ne_zero (r + 1)
    (one_sub_X_pow_ne_zero (by have := (Finset.mem_Icc.mp hr).1; omega))

/-- Every complex root of `singleVarDenPoly ℝ k m` lies on the unit circle (`‖z‖ = 1`), i.e., is a
root of unity dividing `1 - z ^ (r + m)` for some `1 ≤ r ≤ k`. -/
theorem norm_eq_one_of_aeval_singleVarDenPoly_eq_zero {k m : ℕ} {z : ℂ}
    (hz : Polynomial.aeval z (singleVarDenPoly ℝ k m) = 0) : ‖z‖ = 1 := by
  rw [singleVarDenPoly_eq_prod, map_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨r, hr, hzr⟩ := hz
  rw [map_pow] at hzr
  exact norm_eq_one_of_aeval_one_sub_X_pow_eq_zero
    (by have := (Finset.mem_Icc.mp hr).1; omega) (eq_zero_of_pow_eq_zero hzr)

/-! #### Power-Series Cleared-Denominator Bridge -/

private noncomputable def toMvPowerSeriesY (R : Type*) [CommRing R] (k : ℕ) :
    MvPowerSeries (Fin k) R[X] →+* MvPowerSeries (Fin (k + 1)) R where
  toFun F e :=
    (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun i ↦ e (Fin.castSucc i)) F).coeff
      (e (Fin.last k))
  map_zero' := by ext e; exact Polynomial.coeff_zero _
  map_one' := by
    ext e
    change (MvPowerSeries.coeff _ (1 : MvPowerSeries (Fin k) R[X])).coeff _ =
      MvPowerSeries.coeff e 1
    rw [MvPowerSeries.coeff_one, MvPowerSeries.coeff_one]
    set a : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ e (Fin.castSucc i)
    by_cases ha : a = 0
    · rw [ite_eq_left ha]
      by_cases hd : e (Fin.last k) = 0
      · have he0 : e = 0 := by
          ext s; cases s using Fin.lastCases with
          | last => exact hd
          | cast i =>
            simpa [a] using congrArg (fun f : Fin k →₀ ℕ ↦ f i) ha
        rw [hd, Polynomial.coeff_one, ite_eq_left rfl, ite_eq_left he0]
      · have he_ne : e ≠ 0 := fun h0 ↦ hd (by simp [h0])
        rw [Polynomial.coeff_one, ite_eq_right hd, ite_eq_right he_ne]
    · have he_ne : e ≠ 0 := fun h0 ↦ ha (by subst h0; ext i; simp [a])
      rw [ite_eq_right ha, Polynomial.coeff_zero, ite_eq_right he_ne]
  map_add' F G := by
    ext e
    change (MvPowerSeries.coeff _ (F + G)).coeff _ =
      (MvPowerSeries.coeff _ F).coeff _ + (MvPowerSeries.coeff _ G).coeff _
    rw [map_add, Polynomial.coeff_add]
  map_mul' F G := by
    ext e
    set a : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ e (Fin.castSucc i)
    set d : ℕ := e (Fin.last k)
    let G1 : MvPowerSeries (Fin (k + 1)) R := fun e' ↦
      (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun i ↦ e' (Fin.castSucc i)) F).coeff
        (e' (Fin.last k))
    let G2 : MvPowerSeries (Fin (k + 1)) R := fun e' ↦
      (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun i ↦ e' (Fin.castSucc i)) G).coeff
        (e' (Fin.last k))
    change (MvPowerSeries.coeff a (F * G)).coeff d = MvPowerSeries.coeff e (G1 * G2)
    have hcoeff_sum :
        (∑ p ∈ Finset.antidiagonal a,
          MvPowerSeries.coeff p.1 F * MvPowerSeries.coeff p.2 G).coeff d =
        ∑ p ∈ Finset.antidiagonal a,
          (MvPowerSeries.coeff p.1 F * MvPowerSeries.coeff p.2 G).coeff d := by
      simp
    rw [MvPowerSeries.coeff_mul, hcoeff_sum, MvPowerSeries.coeff_mul]
    simp_rw [Polynomial.coeff_mul]
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun q ↦ (Finsupp.equivFunOnFinite.symm (Fin.lastCases q.2.1 fun i ↦ q.1.1 i),
        Finsupp.equivFunOnFinite.symm (Fin.lastCases q.2.2 fun i ↦ q.1.2 i)))
      (fun p ↦ ⟨(Finsupp.equivFunOnFinite.symm fun i ↦ p.1 (Fin.castSucc i),
        Finsupp.equivFunOnFinite.symm fun i ↦ p.2 (Fin.castSucc i)),
        (p.1 (Fin.last k), p.2 (Fin.last k))⟩)
      (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun _ _ ↦ ?_) (fun _ _ ↦ ?_) (fun _ _ ↦ ?_)
    · obtain ⟨hqa, hqd⟩ := Finset.mem_sigma.mp hq
      rw [Finset.mem_antidiagonal] at hqa hqd ⊢
      ext s; cases s using Fin.lastCases with
      | last => simp [d, hqd]
      | cast i =>
        simpa [a] using congrArg (fun f : Fin k →₀ ℕ ↦ f i) hqa
    · rw [Finset.mem_antidiagonal] at hp
      refine Finset.mem_sigma.mpr ⟨Finset.mem_antidiagonal.mpr ?_, Finset.mem_antidiagonal.mpr ?_⟩
      · ext i
        simpa [a] using congrArg (fun f : Fin (k + 1) →₀ ℕ ↦ f (Fin.castSucc i)) hp
      · simpa [d] using congrArg (fun f : Fin (k + 1) →₀ ℕ ↦ f (Fin.last k)) hp
    · refine Sigma.ext (Prod.ext ?_ ?_) (heq_of_eq (Prod.ext ?_ ?_))
      · ext i; simp
      · ext i; simp
      · simp
      · simp
    · refine Prod.ext ?_ ?_ <;> (ext s; cases s using Fin.lastCases <;> simp)
    · change _ = (MvPowerSeries.coeff _ F).coeff _ * (MvPowerSeries.coeff _ G).coeff _
      congr 2
      · congr 1; ext i; simp
      · simp
      · congr 1; ext i; simp
      · simp

private theorem toMvPowerSeriesY_injective (R : Type*) [CommRing R] (k : ℕ) :
    Function.Injective (toMvPowerSeriesY R k) := by
  intro F G h
  ext a d
  let e : Fin (k + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm (Fin.lastCases d fun i ↦ a i)
  have he := congrArg (MvPowerSeries.coeff e) h
  have ha : (Finsupp.equivFunOnFinite.symm fun i : Fin k ↦ e (Fin.castSucc i)) = a := by
    ext i; simp [e]
  have hd : e (Fin.last k) = d := by simp [e]
  change (MvPowerSeries.coeff _ F).coeff _ = (MvPowerSeries.coeff _ G).coeff _ at he
  rwa [ha, hd] at he

private theorem toMvPowerSeriesY_aeval (R : Type*) [CommRing R] (k : ℕ)
    (P : MvPolynomial (Fin (k + 1)) R) :
    toMvPowerSeriesY R k
        (MvPolynomial.aeval (Fin.lastCases (MvPowerSeries.C Polynomial.X) MvPowerSeries.X) P) =
      (P : MvPowerSeries (Fin (k + 1)) R) := by
  let f : MvPolynomial (Fin (k + 1)) R →+* MvPowerSeries (Fin (k + 1)) R :=
    (toMvPowerSeriesY R k).comp
      (MvPolynomial.aeval
        (Fin.lastCases (MvPowerSeries.C (Polynomial.X : R[X])) MvPowerSeries.X)).toRingHom
  let g : MvPolynomial (Fin (k + 1)) R →+* MvPowerSeries (Fin (k + 1)) R :=
    MvPolynomial.coeToMvPowerSeries.ringHom
  have hfg : f = g := MvPolynomial.ringHom_ext
    (fun c ↦ by
      ext e
      dsimp only [f, g, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply R R[X] (MvPowerSeries (Fin k) R[X]),
        MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C, Polynomial.algebraMap_eq]
      change (MvPowerSeries.coeff _ ((algebraMap R[X] (MvPowerSeries (Fin k) R[X]))
        (Polynomial.C c))).coeff _ = MvPowerSeries.coeff e (MvPowerSeries.C c)
      rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        MvPowerSeries.coeff_C, MvPowerSeries.coeff_C]
      set a : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ e (Fin.castSucc i)
      by_cases ha : a = 0
      · rw [ite_eq_left ha]
        by_cases hd : e (Fin.last k) = 0
        · have he0 : e = 0 := by
            ext s; cases s using Fin.lastCases with
            | last => exact hd
            | cast i => simpa [a] using congrArg (fun u : Fin k →₀ ℕ ↦ u i) ha
          rw [hd, Polynomial.coeff_C_zero, ite_eq_left he0]
        · have he_ne : e ≠ 0 := fun h0 ↦ hd (by simp [h0])
          rw [Polynomial.coeff_C, ite_eq_right hd, ite_eq_right he_ne]
      · have he_ne : e ≠ 0 := fun h0 ↦ ha (by subst h0; ext i; simp [a])
        rw [ite_eq_right ha, Polynomial.coeff_zero, ite_eq_right he_ne])
    (fun s ↦ by
      ext e
      dsimp only [f, g, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [MvPolynomial.aeval_X, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]
      cases s using Fin.lastCases with
      | last =>
        rw [Fin.lastCases_last]
        change (MvPowerSeries.coeff _ (MvPowerSeries.C (Polynomial.X : R[X]))).coeff _ =
          MvPowerSeries.coeff e (MvPowerSeries.X (Fin.last k))
        rw [MvPowerSeries.coeff_C, MvPowerSeries.coeff_X]
        set a : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ e (Fin.castSucc i)
        by_cases ha : a = 0
        · rw [ite_eq_left ha, Polynomial.coeff_X]
          by_cases hd : e (Fin.last k) = 1
          · have he1 : e = Finsupp.single (Fin.last k) 1 := by
              ext t; cases t using Fin.lastCases with
              | last => simp [hd]
              | cast i =>
                have hi0 : e (Fin.castSucc i) = 0 := by
                  simpa [a] using congrArg (fun u : Fin k →₀ ℕ ↦ u i) ha
                rw [hi0, Finsupp.single_eq_of_ne (Fin.castSucc_lt_last i).ne]
            rw [ite_eq_left hd.symm, ite_eq_left he1]
          · have he_ne : e ≠ Finsupp.single (Fin.last k) 1 := fun h1 ↦ hd (by simp [h1])
            rw [ite_eq_right (Ne.symm hd), ite_eq_right he_ne]
        · have he_ne : e ≠ Finsupp.single (Fin.last k) 1 := fun h1 ↦ ha (by
            subst h1; ext i; simp [a])
          rw [ite_eq_right ha, Polynomial.coeff_zero, ite_eq_right he_ne]
      | cast i =>
        rw [Fin.lastCases_castSucc]
        change (MvPowerSeries.coeff _ (MvPowerSeries.X i : MvPowerSeries (Fin k) R[X])).coeff _ =
          MvPowerSeries.coeff e (MvPowerSeries.X (Fin.castSucc i))
        rw [MvPowerSeries.coeff_X, MvPowerSeries.coeff_X]
        set a : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ e (Fin.castSucc j)
        by_cases ha : a = Finsupp.single i 1
        · rw [ite_eq_left ha]
          by_cases hd : e (Fin.last k) = 0
          · have hei : e = Finsupp.single (Fin.castSucc i) 1 := by
              ext t; cases t using Fin.lastCases with
              | last =>
                rw [hd, Finsupp.single_eq_of_ne (Fin.castSucc_lt_last i).ne.symm]
              | cast j =>
                have hj := congrArg (fun u : Fin k →₀ ℕ ↦ u j) ha
                dsimp [a] at hj
                rw [hj]
                by_cases hij : j = i
                · subst hij; simp
                · rw [Finsupp.single_eq_of_ne hij,
                    Finsupp.single_eq_of_ne (Fin.castSucc_inj.ne.mpr hij)]
            rw [hd, Polynomial.coeff_one, ite_eq_left rfl, ite_eq_left hei]
          · have he_ne : e ≠ Finsupp.single (Fin.castSucc i) 1 := fun h1 ↦ hd (by
              subst h1; exact Finsupp.single_eq_of_ne (Fin.castSucc_lt_last i).ne.symm)
            rw [Polynomial.coeff_one, ite_eq_right hd, ite_eq_right he_ne]
        · have he_ne : e ≠ Finsupp.single (Fin.castSucc i) 1 := fun h1 ↦ ha (by
            subst h1; ext j; dsimp [a]
            by_cases hij : j = i
            · subst hij; simp
            · rw [Finsupp.single_eq_of_ne hij,
                Finsupp.single_eq_of_ne (Fin.castSucc_inj.ne.mpr hij)])
          rw [ite_eq_right ha, Polynomial.coeff_zero, ite_eq_right he_ne])
  exact DFunLike.congr_fun hfg P

/-- Cleared-denominator power-series identity for the single-variable specialization $Q_k(X_m)$:
$$D_k(X_m) \cdot Q_k(X_m) = N_k(X_m) \quad \text{in } R\llbracket X \rrbracket.$$ -/
theorem singleVarDenPoly_mul_singleVarGenSeries (R : Type*) [CommRing R] (k m : ℕ) :
    ((singleVarDenPoly R k m : R[X]) : R⟦X⟧) * singleVarGenSeries R k m =
      ((singleVarNumPoly R k m : R[X]) : R⟦X⟧) := by
  let liftY : MvPolynomial (Fin (k + 1)) R →+* MvPowerSeries (Fin k) R[X] :=
    (MvPolynomial.aeval
      (Fin.lastCases (MvPowerSeries.C (Polynomial.X : R[X])) MvPowerSeries.X)).toRingHom
  have hpull : liftY (genDenPoly R k) * genSeriesPoly R k = liftY (genNumPoly R k) := by
    refine toMvPowerSeriesY_injective R k ?_
    rw [map_mul]
    dsimp only [liftY, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [toMvPowerSeriesY_aeval, toMvPowerSeriesY_aeval]
    exact genDenPoly_mul_genSeries_eq_genNumPoly R k
  let ψ : MvPowerSeries (Fin k) R[X] →+* R⟦X⟧ :=
    (MvPowerSeries.substAlgHom (hasSubst_shiftedVarSubst R k m)).toRingHom.comp
      (MvPowerSeries.map (Polynomial.evalRingHom 1))
  have hψ_poly : ∀ P : MvPolynomial (Fin (k + 1)) R,
      ψ (liftY P) = ((MvPolynomial.aeval (singleVarSubstPoly R k m) P : R[X]) : R⟦X⟧) := by
    have hext : ψ.comp liftY =
        Polynomial.coeToPowerSeries.ringHom.comp
          (MvPolynomial.aeval (singleVarSubstPoly R k m)).toRingHom :=
      MvPolynomial.ringHom_ext
        (fun c ↦ by
          dsimp only [ψ, liftY, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          rw [MvPolynomial.aeval_C,
            IsScalarTower.algebraMap_apply R R[X] (MvPowerSeries (Fin k) R[X]),
            MvPolynomial.aeval_C,
            Polynomial.algebraMap_eq, MvPowerSeries.algebraMap_apply,
            Algebra.algebraMap_self, RingHom.id_apply, MvPowerSeries.map_C,
            Polynomial.coe_evalRingHom, Polynomial.eval_C]
          simp only [MvPowerSeries.substAlgHom_apply, MvPowerSeries.subst_C,
            Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
          rfl)
        (fun s ↦ by
          dsimp only [ψ, liftY, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, Polynomial.coeToPowerSeries.ringHom_apply]
          cases s using Fin.lastCases with
          | last =>
            rw [Fin.lastCases_last, singleVarSubstPoly_last, MvPowerSeries.map_C,
              Polynomial.coe_evalRingHom, Polynomial.eval_X, map_one, map_one, Polynomial.coe_one]
          | cast i =>
            rw [Fin.lastCases_castSucc, singleVarSubstPoly_castSucc, MvPowerSeries.map_X,
              MvPowerSeries.substAlgHom_apply,
              MvPowerSeries.subst_X (hasSubst_shiftedVarSubst R k m), shiftedVarSubst_def]
            split_ifs <;> simp)
    exact fun P ↦ DFunLike.congr_fun hext P
  have hm := congrArg ψ hpull
  rw [map_mul, hψ_poly, hψ_poly] at hm
  have hgen : ψ (genSeriesPoly R k) = singleVarGenSeries R k m := by
    simpa [ψ] using subst_shiftedVarSubst_genSeriesPoly R k m
  rwa [hgen, ← singleVarDenPoly_def, ← singleVarNumPoly_def] at hm

/-! #### Single-Variable Rational Functions `singleVarRatFunc` and Recursion -/

/-- Single-variable rational function $Q_k(X_m) = N_k(X_m) / D_k(X_m) \in \mathrm{RatFunc}\, K$. -/
noncomputable def singleVarRatFunc (K : Type*) [Field K] (k m : ℕ) : RatFunc K :=
  algebraMap K[X] (RatFunc K) (singleVarNumPoly K k m) /
    algebraMap K[X] (RatFunc K) (singleVarDenPoly K k m)

/-- Definitional unfolding of `singleVarRatFunc`. -/
theorem singleVarRatFunc_def (K : Type*) [Field K] (k m : ℕ) :
    singleVarRatFunc K k m =
      algebraMap K[X] (RatFunc K) (singleVarNumPoly K k m) /
        algebraMap K[X] (RatFunc K) (singleVarDenPoly K k m) := rfl

/-- At `k = 0`, $Q_0(X_m) = 1$ in `RatFunc K`. -/
@[simp, grind =]
theorem singleVarRatFunc_zero_left (K : Type*) [Field K] (m : ℕ) :
    singleVarRatFunc K 0 m = 1 := by
  simp [singleVarRatFunc_def]

/-- Clearing the denominator of `singleVarRatFunc K k m` in `RatFunc K`. -/
theorem singleVarRatFunc_mul_singleVarDenPoly (K : Type*) [Field K] (k m : ℕ) :
    singleVarRatFunc K k m * algebraMap K[X] (RatFunc K) (singleVarDenPoly K k m) =
      algebraMap K[X] (RatFunc K) (singleVarNumPoly K k m) :=
  div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero (singleVarDenPoly_ne_zero K k m))

/-- Single-variable rational summand
$$R_{i, r}(X_m) = \frac{X^{k+m} \cdot Q_{k-r}(X_{r+m}) \cdot Q_i(X_m)}
{(1 - X^{k+m})(1 - X^{r+m})}$$
in `RatFunc K`. -/
noncomputable def singleVarSummandRir (K : Type*) [Field K] (k m i r : ℕ) : RatFunc K :=
  (algebraMap K[X] (RatFunc K) (Polynomial.X ^ (k + m)) *
      singleVarRatFunc K (k - r) (r + m) * singleVarRatFunc K i m) /
    (algebraMap K[X] (RatFunc K) (1 - Polynomial.X ^ (k + m)) *
      algebraMap K[X] (RatFunc K) (1 - Polynomial.X ^ (r + m)))

/-- Definitional unfolding of `singleVarSummandRir`. -/
theorem singleVarSummandRir_def (K : Type*) [Field K] (k m i r : ℕ) :
    singleVarSummandRir K k m i r =
      (algebraMap K[X] (RatFunc K) (Polynomial.X ^ (k + m)) *
          singleVarRatFunc K (k - r) (r + m) * singleVarRatFunc K i m) /
        (algebraMap K[X] (RatFunc K) (1 - Polynomial.X ^ (k + m)) *
          algebraMap K[X] (RatFunc K) (1 - Polynomial.X ^ (r + m))) := rfl

private theorem aeval_singleVarSubstPoly_rename_embedVars (R : Type*) [CommRing R] {i k : ℕ}
    (hik : i ≤ k) (m : ℕ) (P : MvPolynomial (Fin (i + 1)) R) :
    MvPolynomial.aeval (singleVarSubstPoly R k m) (MvPolynomial.rename (embedVars hik) P) =
      MvPolynomial.aeval (singleVarSubstPoly R i m) P := by
  rw [MvPolynomial.aeval_rename]
  congr 2; funext s
  cases s using Fin.lastCases with
  | last => simp
  | cast j =>
    rw [Function.comp_apply, embedVars_castSucc, singleVarSubstPoly_castSucc,
      singleVarSubstPoly_castSucc]
    rfl

private theorem aeval_singleVarSubstPoly_aeval_polySubstParamZ (R : Type*) [CommRing R]
    {k r : ℕ} (hrk : r ≤ k) (m : ℕ) (P : MvPolynomial (Fin (k - r + 1)) R) :
    MvPolynomial.aeval (singleVarSubstPoly R k m)
        (MvPolynomial.aeval (polySubstParamZ R k r) P) =
      MvPolynomial.aeval (singleVarSubstPoly R (k - r) (r + m)) P := by
  let f : MvPolynomial (Fin (k - r + 1)) R →+* R[X] :=
    (MvPolynomial.aeval (singleVarSubstPoly R k m)).toRingHom.comp
      (MvPolynomial.aeval (polySubstParamZ R k r)).toRingHom
  let g : MvPolynomial (Fin (k - r + 1)) R →+* R[X] :=
    (MvPolynomial.aeval (singleVarSubstPoly R (k - r) (r + m))).toRingHom
  have hfg : f = g := MvPolynomial.ringHom_ext
    (fun c ↦ by simp [f, g])
    (fun s ↦ by
      dsimp only [f, g, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      cases s using Fin.lastCases with
      | last =>
        rw [polySubstParamZ_def, Fin.lastCases_last, MvPolynomial.aeval_X,
          singleVarSubstPoly_last, singleVarSubstPoly_last]
      | cast j =>
        have hrj : r + j.1 < k := by have := j.isLt; omega
        rw [polySubstParamZ_def, Fin.lastCases_castSucc, singleVarSubstPoly_castSucc]
        by_cases hj0 : j.1 = 0
        · rw [ite_eq_left hj0, ite_eq_left hj0, map_mul, map_pow, MvPolynomial.aeval_X,
            singleVarSubstPoly_last, one_pow, one_mul,
            aeval_singleVarSubstPoly_polySquareFreeMonomial R (by omega) (by omega) m]
          congr 1; omega
        · rw [ite_eq_right hj0, ite_eq_right hj0, dite_eq_left hrj, MvPolynomial.aeval_X,
            singleVarSubstPoly_castSucc, ite_eq_right (by dsimp; omega)])
  exact DFunLike.congr_fun hfg P

private theorem aeval_singleVarSubstPoly_firstDenCofactor (R : Type*) [CommRing R]
    {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    singleVarDenPoly R (k - 1) m * (1 - (Polynomial.X : R[X]) ^ (k + m)) *
      MvPolynomial.aeval (singleVarSubstPoly R k m) (firstDenCofactor R k) =
      singleVarDenPoly R k m := by
  have hcf : MvPolynomial.aeval (singleVarSubstPoly R k m) (firstDenCofactor R k) =
      (1 - (Polynomial.X : R[X]) ^ (k + m)) ^ k := by
    rw [firstDenCofactor_def, map_prod]
    have hcongr : ∀ j ∈ Finset.Icc 1 k,
        MvPolynomial.aeval (singleVarSubstPoly R k m)
          (1 - MvPolynomial.X (Fin.last k) ^ j * polySquareFreeMonomial R k k) =
          1 - (Polynomial.X : R[X]) ^ (k + m) := fun j _ ↦ by
      rw [map_sub, map_one, map_mul, map_pow, MvPolynomial.aeval_X, singleVarSubstPoly_last,
        one_pow, one_mul, aeval_singleVarSubstPoly_polySquareFreeMonomial R hk le_rfl m]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  rw [hcf, singleVarDenPoly_eq_prod R (k - 1) m, singleVarDenPoly_eq_prod R k m]
  have hsplit : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.prod_insert (by simp; omega)]
  ring

private theorem aeval_singleVarSubstPoly_secondDenCofactor (R : Type*) [CommRing R]
    {k i r : ℕ} (hir : i < r) (hrk : r ≤ k) (m : ℕ) :
    singleVarDenPoly R i m * singleVarDenPoly R (k - r) (r + m) *
      (1 - (Polynomial.X : R[X]) ^ (k + m)) * (1 - (Polynomial.X : R[X]) ^ (r + m)) *
      MvPolynomial.aeval (singleVarSubstPoly R k m) (secondDenCofactor R k i r) =
      singleVarDenPoly R k m := by
  let g : ℕ → R[X] := fun s ↦ 1 - (Polynomial.X : R[X]) ^ (s + m)
  have hf : ∀ (j s : ℕ), 1 ≤ s → s ≤ k →
      MvPolynomial.aeval (singleVarSubstPoly R k m)
        (1 - MvPolynomial.X (Fin.last k) ^ j * polySquareFreeMonomial R k s) = g s :=
    fun j s hs1 hsk ↦ by
      rw [map_sub, map_one, map_mul, map_pow, MvPolynomial.aeval_X, singleVarSubstPoly_last,
        one_pow, one_mul, aeval_singleVarSubstPoly_polySquareFreeMonomial R hs1 hsk m]
  have hDi : singleVarDenPoly R i m = ∏ s ∈ Finset.Icc 1 i, g s ^ (s + 1) :=
    singleVarDenPoly_eq_prod R i m
  have hDZr : singleVarDenPoly R (k - r) (r + m) =
      ∏ s ∈ Finset.Icc (r + 1) k, g s ^ (s - r + 1) := by
    rw [singleVarDenPoly_eq_prod]
    refine Finset.prod_bij (fun u _ ↦ r + u) ?_ ?_ ?_ ?_
    · intro u hu; rw [Finset.mem_Icc] at hu ⊢; omega
    · intro u₁ _ u₂ _ h; omega
    · intro s hs; rw [Finset.mem_Icc] at hs
      exact ⟨s - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro u _; dsimp only [g]
      rw [show u + (r + m) = r + u + m by omega, show r + u - r + 1 = u + 1 by omega]
  have hDk : singleVarDenPoly R k m = ∏ s ∈ Finset.Icc 1 k, g s ^ (s + 1) :=
    singleVarDenPoly_eq_prod R k m
  rw [hDi, hDZr, hDk]
  change (∏ s ∈ Finset.Icc 1 i, g s ^ (s + 1)) *
      (∏ s ∈ Finset.Icc (r + 1) k, g s ^ (s - r + 1)) * g k * g r *
      MvPolynomial.aeval (singleVarSubstPoly R k m) (secondDenCofactor R k i r) =
      ∏ s ∈ Finset.Icc 1 k, g s ^ (s + 1)
  rw [secondDenCofactor_def]; dsimp only
  by_cases hr_eq : r = k
  · subst hr_eq
    rw [ite_eq_left rfl, show Finset.Icc (r + 1) r = ∅ from Finset.Icc_eq_empty (by omega),
      Finset.prod_empty, mul_one, map_mul, map_prod, map_prod]
    have hp1 : (∏ x ∈ (Finset.Icc (i + 1) r).erase r,
        MvPolynomial.aeval (singleVarSubstPoly R r m)
          (∏ j ∈ Finset.Icc 0 x,
            (1 - MvPolynomial.X (Fin.last r) ^ j * polySquareFreeMonomial R r x))) =
        ∏ s ∈ Finset.Icc (i + 1) (r - 1), g s ^ (s + 1) := by
      have her : (Finset.Icc (i + 1) r).erase r = Finset.Icc (i + 1) (r - 1) := by
        ext s; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
      rw [her]
      refine Finset.prod_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_Icc] at hs
      rw [map_prod, Finset.prod_congr rfl fun j _ ↦ hf j s (by omega) (by omega),
        Finset.prod_const, Nat.card_Icc, Nat.sub_zero]
    have hp2 : (∏ x ∈ ((Finset.Icc 0 r).erase 0).erase r,
        MvPolynomial.aeval (singleVarSubstPoly R r m)
          (1 - MvPolynomial.X (Fin.last r) ^ x * polySquareFreeMonomial R r r)) =
        g r ^ (r - 1) := by
      rw [Finset.prod_congr rfl fun j _ ↦ hf j r (by omega) le_rfl, Finset.prod_const]
      congr 1
      have h0 : 0 ∈ Finset.Icc 0 r := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      have hr0 : r ∈ (Finset.Icc 0 r).erase 0 :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
      rw [Finset.card_erase_of_mem hr0, Finset.card_erase_of_mem h0, Nat.card_Icc]; omega
    rw [hp1, hp2]
    have hu1 : Finset.Icc 1 (r - 1) = Finset.Icc 1 i ∪ Finset.Icc (i + 1) (r - 1) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hd1 : Disjoint (Finset.Icc 1 i) (Finset.Icc (i + 1) (r - 1)) := by
      rw [Finset.disjoint_left]; intro s h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
    have hu2 : Finset.Icc 1 r = insert r (Finset.Icc 1 (r - 1)) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hu2, Finset.prod_insert (by simp; omega), hu1, Finset.prod_union hd1,
      show g r ^ (r + 1) = g r * g r * g r ^ (r - 1) by
        rw [show r + 1 = (r - 1) + 2 by omega, pow_add, pow_two]; ring]
    ring
  · rw [ite_eq_right hr_eq, map_mul, map_mul, map_mul]
    have hp1 : MvPolynomial.aeval (singleVarSubstPoly R k m)
        (∏ s ∈ (Finset.Icc (i + 1) r).erase r, ∏ j ∈ Finset.Icc 0 s,
          (1 - MvPolynomial.X (Fin.last k) ^ j * polySquareFreeMonomial R k s)) =
        ∏ s ∈ Finset.Icc (i + 1) (r - 1), g s ^ (s + 1) := by
      have her : (Finset.Icc (i + 1) r).erase r = Finset.Icc (i + 1) (r - 1) := by
        ext s; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
      rw [her, map_prod]
      refine Finset.prod_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_Icc] at hs
      rw [map_prod, Finset.prod_congr rfl fun j _ ↦ hf j s (by omega) (by omega),
        Finset.prod_const, Nat.card_Icc, Nat.sub_zero]
    have hp2 : MvPolynomial.aeval (singleVarSubstPoly R k m)
        (∏ j ∈ (Finset.Icc 0 r).erase r,
          (1 - MvPolynomial.X (Fin.last k) ^ j * polySquareFreeMonomial R k r)) = g r ^ r := by
      rw [map_prod, Finset.prod_congr rfl fun j _ ↦ hf j r (by omega) hrk, Finset.prod_const]
      congr 1
      have hr0 : r ∈ Finset.Icc 0 r := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      rw [Finset.card_erase_of_mem hr0, Nat.card_Icc]; omega
    have hp3 : MvPolynomial.aeval (singleVarSubstPoly R k m)
        (∏ s ∈ (Finset.Icc (r + 1) k).erase k, ∏ j ∈ Finset.Icc 0 (r - 1),
          (1 - MvPolynomial.X (Fin.last k) ^ j * polySquareFreeMonomial R k s)) =
        ∏ s ∈ Finset.Icc (r + 1) (k - 1), g s ^ r := by
      have her : (Finset.Icc (r + 1) k).erase k = Finset.Icc (r + 1) (k - 1) := by
        ext s; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
      rw [her, map_prod]
      refine Finset.prod_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_Icc] at hs
      rw [map_prod, Finset.prod_congr rfl fun j _ ↦ hf j s (by omega) (by omega),
        Finset.prod_const, Nat.card_Icc]; congr 1; omega
    have hp4 : MvPolynomial.aeval (singleVarSubstPoly R k m)
        (∏ j ∈ (Finset.Icc 0 (r - 1)).erase 0,
          (1 - MvPolynomial.X (Fin.last k) ^ j * polySquareFreeMonomial R k k)) =
        g k ^ (r - 1) := by
      rw [map_prod, Finset.prod_congr rfl fun j _ ↦ hf j k (by omega) le_rfl, Finset.prod_const]
      congr 1
      have h0 : 0 ∈ Finset.Icc 0 (r - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      rw [Finset.card_erase_of_mem h0, Nat.card_Icc]; omega
    rw [hp1, hp2, hp3, hp4]
    have hsplit_top : Finset.Icc (r + 1) k = insert k (Finset.Icc (r + 1) (k - 1)) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit_top, Finset.prod_insert (by simp; omega)]
    have hmerge_mid : (∏ s ∈ Finset.Icc (r + 1) (k - 1), g s ^ (s - r + 1)) *
        (∏ s ∈ Finset.Icc (r + 1) (k - 1), g s ^ r) =
        ∏ s ∈ Finset.Icc (r + 1) (k - 1), g s ^ (s + 1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_Icc] at hs
      rw [← pow_add, show s - r + 1 + r = s + 1 by omega]
    have hmerge_bot : (∏ s ∈ Finset.Icc 1 i, g s ^ (s + 1)) *
        (∏ s ∈ Finset.Icc (i + 1) (r - 1), g s ^ (s + 1)) * (g r * g r ^ r) =
        ∏ s ∈ Finset.Icc 1 r, g s ^ (s + 1) := by
      have hu1 : Finset.Icc 1 (r - 1) = Finset.Icc 1 i ∪ Finset.Icc (i + 1) (r - 1) := by
        ext s; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hd1 : Disjoint (Finset.Icc 1 i) (Finset.Icc (i + 1) (r - 1)) := by
        rw [Finset.disjoint_left]; intro s h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
      have hu2 : Finset.Icc 1 r = insert r (Finset.Icc 1 (r - 1)) := by
        ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hu2, Finset.prod_insert (by simp; omega), hu1, Finset.prod_union hd1, pow_succ']
      ring
    have hgk : g k ^ (k - r + 1) * g k * g k ^ (r - 1) = g k ^ (k + 1) := by
      rw [← pow_succ, ← pow_add, show k - r + 1 + 1 + (r - 1) = k + 1 by omega]
    have hsplit_all : Finset.Icc 1 k =
        insert k (Finset.Icc 1 r ∪ Finset.Icc (r + 1) (k - 1)) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega
    have hdisj_all : Disjoint (Finset.Icc 1 r) (Finset.Icc (r + 1) (k - 1)) := by
      rw [Finset.disjoint_left]; intro s h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit_all, Finset.prod_insert (by simp; omega), Finset.prod_union hdisj_all]
    calc (∏ s ∈ Finset.Icc 1 i, g s ^ (s + 1)) *
            (g k ^ (k - r + 1) * ∏ s ∈ Finset.Icc (r + 1) (k - 1), g s ^ (s - r + 1)) *
            g k * g r *
            ((∏ s ∈ Finset.Icc (i + 1) (r - 1), g s ^ (s + 1)) * g r ^ r *
              (∏ s ∈ Finset.Icc (r + 1) (k - 1), g s ^ r) * g k ^ (r - 1))
        = (g k ^ (k - r + 1) * g k * g k ^ (r - 1)) *
            ((∏ s ∈ Finset.Icc 1 i, g s ^ (s + 1)) *
              (∏ s ∈ Finset.Icc (i + 1) (r - 1), g s ^ (s + 1)) * (g r * g r ^ r)) *
            ((∏ s ∈ Finset.Icc (r + 1) (k - 1), g s ^ (s - r + 1)) *
              (∏ s ∈ Finset.Icc (r + 1) (k - 1), g s ^ r)) := by ring
      _ = g k ^ (k + 1) * ((∏ s ∈ Finset.Icc 1 r, g s ^ (s + 1)) *
            ∏ s ∈ Finset.Icc (r + 1) (k - 1), g s ^ (s + 1)) := by
            rw [hgk, hmerge_bot, hmerge_mid]; ring

/-- General single-variable rational recursion for $Q_k(X_m)$ valid for **all** `1 ≤ k` and all
`m : ℕ`: the first summand numerator is `X ^ (m + 1)` when `k = 1` and `X` when `2 ≤ k`, matching
the specialization of $x_k$ under $X_m = (X^{m+1}, X, \dots, X, 1)$. -/
theorem singleVarRatFunc_recursion_general (K : Type*) [Field K] {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    singleVarRatFunc K k m =
      (algebraMap K[X] (RatFunc K) (if k = 1 then Polynomial.X ^ (m + 1) else Polynomial.X) *
          singleVarRatFunc K (k - 1) m) /
        algebraMap K[X] (RatFunc K) (1 - Polynomial.X ^ (k + m)) +
      ∑ r ∈ Finset.Icc 1 k, ∑ i ∈ Finset.range r, singleVarSummandRir K k m i r := by
  rcases k with _ | k
  · omega
  · let K1 := k + 1
    set alg := algebraMap K[X] (RatFunc K)
    have hD_ne : alg (singleVarDenPoly K K1 m) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (singleVarDenPoly_ne_zero K K1 m)
    refine mul_right_cancel₀ hD_ne ?_
    rw [singleVarRatFunc_mul_singleVarDenPoly, add_mul]
    have hx_last : MvPolynomial.aeval (singleVarSubstPoly K K1 m)
        (MvPolynomial.X (Fin.castSucc ⟨k, Nat.lt_succ_self k⟩) :
          MvPolynomial (Fin (K1 + 1)) K) =
        (if K1 = 1 then (Polynomial.X : K[X]) ^ (m + 1) else Polynomial.X) := by
      rw [MvPolynomial.aeval_X, singleVarSubstPoly_castSucc]
      dsimp only [K1]
      split_ifs with h0 h1 h1 <;> first | rfl | omega
    have hN_rec : singleVarNumPoly K K1 m =
        (if K1 = 1 then (Polynomial.X : K[X]) ^ (m + 1) else Polynomial.X) *
          singleVarNumPoly K k m *
          MvPolynomial.aeval (singleVarSubstPoly K K1 m) (firstDenCofactor K K1) +
        ∑ r ∈ (Finset.Icc 1 K1).attach, ∑ i ∈ (Finset.range r.1).attach,
          (Polynomial.X : K[X]) ^ (K1 + m) *
            singleVarNumPoly K i.1 m *
            singleVarNumPoly K (K1 - r.1) (r.1 + m) *
            MvPolynomial.aeval (singleVarSubstPoly K K1 m) (secondDenCofactor K K1 i.1 r.1) := by
      rw [singleVarNumPoly_def, genNumPoly_succ, map_add, map_mul, map_mul, hx_last,
        aeval_singleVarSubstPoly_rename_embedVars K (Nat.le_succ k) m, ← singleVarNumPoly_def]
      congr 1
      rw [map_sum]
      refine Finset.sum_congr rfl fun ⟨r, hr⟩ _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun ⟨i, hi⟩ _ ↦ ?_
      have hlast : MvPolynomial.aeval (singleVarSubstPoly K K1 m)
          (MvPolynomial.X (Fin.last K1) : MvPolynomial (Fin (K1 + 1)) K) = 1 := by
        rw [MvPolynomial.aeval_X, singleVarSubstPoly_last]
      simp only [map_mul, map_pow]
      rw [hlast, one_pow, one_mul,
        aeval_singleVarSubstPoly_polySquareFreeMonomial K (Nat.succ_pos k) le_rfl m,
        aeval_singleVarSubstPoly_rename_embedVars K _ m,
        aeval_singleVarSubstPoly_aeval_polySubstParamZ K (Finset.mem_Icc.mp hr).2 m]
      simp only [K1, singleVarNumPoly_def]
    have ht1 : (alg (if K1 = 1 then Polynomial.X ^ (m + 1) else Polynomial.X) *
          singleVarRatFunc K (K1 - 1) m) /
        alg (1 - Polynomial.X ^ (K1 + m)) * alg (singleVarDenPoly K K1 m) =
        alg ((if K1 = 1 then Polynomial.X ^ (m + 1) else Polynomial.X) *
          singleVarNumPoly K k m *
          MvPolynomial.aeval (singleVarSubstPoly K K1 m) (firstDenCofactor K K1)) := by
      change (alg (if K1 = 1 then Polynomial.X ^ (m + 1) else Polynomial.X) *
          singleVarRatFunc K k m) /
        alg (1 - Polynomial.X ^ (K1 + m)) * alg (singleVarDenPoly K K1 m) = _
      have hcf := aeval_singleVarSubstPoly_firstDenCofactor K (Nat.succ_pos k) m
      rw [show K1 - 1 = k from rfl] at hcf
      rw [singleVarRatFunc_def, ← hcf]
      have hd1 : alg (singleVarDenPoly K k m) ≠ 0 :=
        RatFunc.algebraMap_ne_zero (singleVarDenPoly_ne_zero K k m)
      have hd2 : alg (1 - Polynomial.X ^ (K1 + m)) ≠ 0 :=
        RatFunc.algebraMap_ne_zero (one_sub_X_pow_ne_zero (by omega))
      dsimp only [alg] at hd1 hd2 ⊢
      simp only [map_mul]
      field_simp [hd1, hd2]
      ring
    have htsum : (∑ r ∈ Finset.Icc 1 K1, ∑ i ∈ Finset.range r, singleVarSummandRir K K1 m i r) *
        alg (singleVarDenPoly K K1 m) =
        alg (∑ r ∈ (Finset.Icc 1 K1).attach, ∑ i ∈ (Finset.range r.1).attach,
          (Polynomial.X : K[X]) ^ (K1 + m) *
            singleVarNumPoly K i.1 m *
            singleVarNumPoly K (K1 - r.1) (r.1 + m) *
            MvPolynomial.aeval (singleVarSubstPoly K K1 m) (secondDenCofactor K K1 i.1 r.1)) := by
      rw [← Finset.sum_attach (Finset.Icc 1 K1), Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun ⟨r, hr⟩ _ ↦ ?_
      obtain ⟨hr1, hrk⟩ := Finset.mem_Icc.mp hr
      rw [← Finset.sum_attach (Finset.range r), Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun ⟨i, hi⟩ _ ↦ ?_
      have hir : i < r := Finset.mem_range.mp hi
      rw [singleVarSummandRir_def, singleVarRatFunc_def, singleVarRatFunc_def,
        ← aeval_singleVarSubstPoly_secondDenCofactor K hir hrk m]
      have hDi : alg (singleVarDenPoly K i m) ≠ 0 :=
        RatFunc.algebraMap_ne_zero (singleVarDenPoly_ne_zero K i m)
      have hDZr : alg (singleVarDenPoly K (K1 - r) (r + m)) ≠ 0 :=
        RatFunc.algebraMap_ne_zero (singleVarDenPoly_ne_zero K (K1 - r) (r + m))
      have h1k : alg (1 - Polynomial.X ^ (K1 + m)) ≠ 0 :=
        RatFunc.algebraMap_ne_zero (one_sub_X_pow_ne_zero (by omega))
      have h1r : alg (1 - Polynomial.X ^ (r + m)) ≠ 0 :=
        RatFunc.algebraMap_ne_zero (one_sub_X_pow_ne_zero (by omega))
      dsimp only [alg] at hDi hDZr h1k h1r ⊢
      simp only [map_mul]
      field_simp [hDi, hDZr, h1k, h1r]
    rw [hN_rec, map_add, ht1, htsum]

/-- Single-variable rational recursion with `X` in the first summand numerator, holding whenever
`2 ≤ k ∨ (k = 1 ∧ m = 0)`:
$$Q_k(X_m) = \frac{X \cdot Q_{k-1}(X_m)}{1 - X^{k+m}} +
\sum_{r=1}^k \sum_{i=0}^{r-1} R_{i, r}(X_m).$$ -/
theorem singleVarRatFunc_recursion (K : Type*) [Field K] {k m : ℕ}
    (hkm : 2 ≤ k ∨ (k = 1 ∧ m = 0)) :
    singleVarRatFunc K k m =
      (algebraMap K[X] (RatFunc K) Polynomial.X * singleVarRatFunc K (k - 1) m) /
        algebraMap K[X] (RatFunc K) (1 - Polynomial.X ^ (k + m)) +
      ∑ r ∈ Finset.Icc 1 k, ∑ i ∈ Finset.range r, singleVarSummandRir K k m i r := by
  have hk : 1 ≤ k := by rcases hkm with h2 | ⟨rfl, _⟩ <;> omega
  rw [singleVarRatFunc_recursion_general K hk m]
  congr 3
  rcases hkm with h2 | ⟨rfl, rfl⟩
  · rw [ite_eq_right (by omega)]
  · simp

/-- Convenience specialization of `singleVarRatFunc_recursion` for `2 ≤ k` and arbitrary `m : ℕ`. -/
theorem singleVarRatFunc_recursion_of_two_le (K : Type*) [Field K] {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    singleVarRatFunc K k m =
      (algebraMap K[X] (RatFunc K) Polynomial.X * singleVarRatFunc K (k - 1) m) /
        algebraMap K[X] (RatFunc K) (1 - Polynomial.X ^ (k + m)) +
      ∑ r ∈ Finset.Icc 1 k, ∑ i ∈ Finset.range r, singleVarSummandRir K k m i r :=
  singleVarRatFunc_recursion K (Or.inl hk)

/-- Closed-form formula for $Q_1(X_m)$ over any field `K`:
$$Q_1(X_m) = \frac{2 X^{m+1} - X^{2m+2}}{(1 - X^{m+1})^2}.$$ -/
theorem singleVarRatFunc_one (K : Type*) [Field K] (m : ℕ) :
    singleVarRatFunc K 1 m =
      algebraMap K[X] (RatFunc K) (2 * Polynomial.X ^ (m + 1) - Polynomial.X ^ (2 * m + 2)) /
        algebraMap K[X] (RatFunc K) ((1 - Polynomial.X ^ (m + 1)) ^ 2) := by
  rw [singleVarRatFunc_recursion_general K (k := 1) le_rfl m]
  have hIcc : Finset.Icc 1 1 = {1} := by decide
  have hrange : Finset.range 1 = {0} := by decide
  rw [ite_eq_left rfl, Nat.sub_self, singleVarRatFunc_zero_left, mul_one,
    hIcc, Finset.sum_singleton, hrange, Finset.sum_singleton,
    singleVarSummandRir_def, Nat.sub_self, singleVarRatFunc_zero_left, singleVarRatFunc_zero_left,
    mul_one, mul_one, show 1 + m = m + 1 by omega]
  have hd : algebraMap K[X] (RatFunc K) (1 - Polynomial.X ^ (m + 1)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (one_sub_X_pow_ne_zero (by omega))
  rw [show (2 * (Polynomial.X : K[X]) ^ (m + 1) - Polynomial.X ^ (2 * m + 2)) =
    Polynomial.X ^ (m + 1) * (1 - Polynomial.X ^ (m + 1)) + Polynomial.X ^ (m + 1) by
      rw [show 2 * m + 2 = (m + 1) + (m + 1) by omega, pow_add]; ring]
  simp only [map_add, map_mul, map_pow]
  field_simp [hd]

/-- At $k = 1, m = 1$, writing $X \cdot Q_0(X_1)$ instead of $X^2 \cdot Q_0(X_1)$ in the first
summand of the single-variable recursion produces a distinct rational function whose value at
$x = 1/2$ is $10/9$ rather than $Q_1(X_1)(1/2) = 7/9$. -/
theorem erratum_singleVarRatFunc_recursion_one_one_ne :
    let rhsLiteral : RatFunc ℝ :=
      (algebraMap ℝ[X] (RatFunc ℝ) Polynomial.X * singleVarRatFunc ℝ 0 1) /
        algebraMap ℝ[X] (RatFunc ℝ) (1 - Polynomial.X ^ 2) +
      singleVarSummandRir ℝ 1 1 0 1
    singleVarRatFunc ℝ 1 1 ≠ rhsLiteral ∧
      ratEvalAt (singleVarRatFunc ℝ 1 1) (1 / 2 : ℝ) = 7 / 9 ∧
      ratEvalAt rhsLiteral (1 / 2 : ℝ) = 10 / 9 := by
  dsimp only
  set rhsLiteral : RatFunc ℝ :=
    (algebraMap ℝ[X] (RatFunc ℝ) Polynomial.X * singleVarRatFunc ℝ 0 1) /
      algebraMap ℝ[X] (RatFunc ℝ) (1 - Polynomial.X ^ 2) +
    singleVarSummandRir ℝ 1 1 0 1
  have hlhs_val : ratEvalAt (singleVarRatFunc ℝ 1 1) (1 / 2 : ℝ) = 7 / 9 := by
    rw [singleVarRatFunc_one ℝ 1]
    have hden : ((1 - (Polynomial.X : ℝ[X]) ^ (1 + 1)) ^ 2).eval (1 / 2 : ℝ) ≠ 0 := by
      simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
      norm_num
    rw [ratEvalAt_div_algebraMap _ hden]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    norm_num
  have hrhs_eq : rhsLiteral =
      algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X - Polynomial.X ^ 3 + Polynomial.X ^ 2) /
        algebraMap ℝ[X] (RatFunc ℝ) ((1 - Polynomial.X ^ 2) ^ 2) := by
    dsimp only [rhsLiteral]
    rw [singleVarSummandRir_def, Nat.sub_self, singleVarRatFunc_zero_left,
      singleVarRatFunc_zero_left]
    have hd : algebraMap ℝ[X] (RatFunc ℝ) (1 - Polynomial.X ^ 2) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (one_sub_X_pow_ne_zero (by decide))
    rw [show 1 + 1 = 2 from rfl,
      show ((Polynomial.X : ℝ[X]) - Polynomial.X ^ 3 + Polynomial.X ^ 2) =
        Polynomial.X * (1 - Polynomial.X ^ 2) + Polynomial.X ^ 2 by ring]
    simp only [map_add, map_mul, map_pow, mul_one]
    field_simp [hd]
  have hrhs_val : ratEvalAt rhsLiteral (1 / 2 : ℝ) = 10 / 9 := by
    rw [hrhs_eq]
    have hden : ((1 - (Polynomial.X : ℝ[X]) ^ 2) ^ 2).eval (1 / 2 : ℝ) ≠ 0 := by
      simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
      norm_num
    rw [ratEvalAt_div_algebraMap _ hden]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]
    norm_num
  refine ⟨fun heq ↦ ?_, hlhs_val, hrhs_val⟩
  have h79 := congrArg (fun f ↦ ratEvalAt f (1 / 2 : ℝ)) heq
  rw [hlhs_val, hrhs_val] at h79
  norm_num at h79

/-- Closed-form formula for $Q_2(X_m)$ over any field `K`:
$$Q_2(X_m) = \frac{3 X^{m+2} - X^{2m+3} - 3 X^{2m+4} + X^{3m+6}}
  {(1 - X^{m+1})^2 (1 - X^{m+2})^3}.$$ -/
theorem singleVarRatFunc_two (K : Type*) [Field K] (m : ℕ) :
    singleVarRatFunc K 2 m =
      algebraMap K[X] (RatFunc K)
          (3 * Polynomial.X ^ (m + 2) - Polynomial.X ^ (2 * m + 3) -
            3 * Polynomial.X ^ (2 * m + 4) + Polynomial.X ^ (3 * m + 6)) /
        algebraMap K[X] (RatFunc K)
          ((1 - Polynomial.X ^ (m + 1)) ^ 2 * (1 - Polynomial.X ^ (m + 2)) ^ 3) := by
  rw [singleVarRatFunc_recursion_of_two_le K (k := 2) le_rfl m]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  have hr1 : Finset.range 1 = {0} := by decide
  have hr2 : Finset.range 2 = {0, 1} := by decide
  rw [hIcc, Finset.sum_pair (by decide), hr1, Finset.sum_singleton, hr2,
    Finset.sum_pair (by decide), show 2 - 1 = 1 from rfl, show 2 + m = m + 2 by omega,
    singleVarSummandRir_def, singleVarSummandRir_def, singleVarSummandRir_def,
    show 2 - 1 = 1 from rfl, show 2 - 2 = 0 from rfl,
    show 1 + m = m + 1 by omega, show 2 + m = m + 2 by omega]
  simp only [singleVarRatFunc_zero_left, singleVarRatFunc_one]
  have hd1 : algebraMap K[X] (RatFunc K) (1 - Polynomial.X ^ (m + 1)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (one_sub_X_pow_ne_zero (by omega))
  have hd2 : algebraMap K[X] (RatFunc K) (1 - Polynomial.X ^ (m + 2)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (one_sub_X_pow_ne_zero (by omega))
  set Y : K[X] := Polynomial.X ^ (m + 1)
  have hY2 : (Polynomial.X : K[X]) ^ (m + 2) = Polynomial.X * Y := by
    dsimp only [Y]; rw [pow_succ']
  have hY2m2 : (Polynomial.X : K[X]) ^ (2 * m + 2) = Y ^ 2 := by
    dsimp only [Y]; rw [← pow_mul, show (m + 1) * 2 = 2 * m + 2 by omega]
  have hY2m3 : (Polynomial.X : K[X]) ^ (2 * m + 3) = Polynomial.X * Y ^ 2 := by
    rw [show 2 * m + 3 = 1 + (2 * m + 2) by omega, pow_add, pow_one, hY2m2]
  have hY2m4 : (Polynomial.X : K[X]) ^ (2 * (m + 1) + 2) = Polynomial.X ^ 2 * Y ^ 2 := by
    rw [show 2 * (m + 1) + 2 = 2 + (2 * m + 2) by omega, pow_add, hY2m2]
  have hY2m4' : (Polynomial.X : K[X]) ^ (2 * m + 4) = Polynomial.X ^ 2 * Y ^ 2 := by
    rw [show 2 * m + 4 = 2 * (m + 1) + 2 by omega, hY2m4]
  have hY3m6 : (Polynomial.X : K[X]) ^ (3 * m + 6) = Polynomial.X ^ 3 * Y ^ 3 := by
    dsimp only [Y]; rw [← mul_pow, ← pow_succ', ← pow_mul, show (m + 2) * 3 = 3 * m + 6 by omega]
  have hnum_id :
      (3 * (Polynomial.X : K[X]) ^ (m + 2) - Polynomial.X ^ (2 * m + 3) -
          3 * Polynomial.X ^ (2 * m + 4) + Polynomial.X ^ (3 * m + 6)) =
        Polynomial.X * (2 * Y - Y ^ 2) * (1 - Polynomial.X * Y) ^ 2 +
          Polynomial.X * Y * (2 * (Polynomial.X * Y) - Polynomial.X ^ 2 * Y ^ 2) * (1 - Y) +
          Polynomial.X * Y * (1 - Y) ^ 2 * (1 - Polynomial.X * Y) +
          Polynomial.X * Y * (2 * Y - Y ^ 2) * (1 - Polynomial.X * Y) := by
    rw [hY2, hY2m3, hY2m4', hY3m6]; ring
  have hd1' : 1 - algebraMap K[X] (RatFunc K) Y ≠ 0 := by rwa [map_sub, map_one] at hd1
  have hd2' : 1 - algebraMap K[X] (RatFunc K) Polynomial.X *
      algebraMap K[X] (RatFunc K) Y ≠ 0 := by rwa [hY2, map_sub, map_one, map_mul] at hd2
  rw [hnum_id, show m + 1 + 1 = m + 2 by omega, hY2m2, hY2m4, hY2]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, mul_one]
  field_simp [hd1', hd2']
  ring

/-- For every `m : ℕ`, `singleVarRatFunc ℝ 2 m` differs in `RatFunc ℝ` from the rational fraction
$\frac{3 X^{m+2} - 2 X^{2m+3} - 2 X^{2m+4} + X^{3m+6}}{(1 - X)^2 (1 - X^{m+2})^3}$. -/
theorem erratum_singleVarRatFunc_two_display_ne (m : ℕ) :
    singleVarRatFunc ℝ 2 m ≠
      algebraMap ℝ[X] (RatFunc ℝ)
          (3 * Polynomial.X ^ (m + 2) - 2 * Polynomial.X ^ (2 * m + 3) -
            2 * Polynomial.X ^ (2 * m + 4) + Polynomial.X ^ (3 * m + 6)) /
        algebraMap ℝ[X] (RatFunc ℝ)
          ((1 - Polynomial.X) ^ 2 * (1 - Polynomial.X ^ (m + 2)) ^ 3) := by
  rw [singleVarRatFunc_two ℝ m]
  intro heq
  set N₁ : ℝ[X] := 3 * Polynomial.X ^ (m + 2) - Polynomial.X ^ (2 * m + 3) -
    3 * Polynomial.X ^ (2 * m + 4) + Polynomial.X ^ (3 * m + 6)
  set N₂ : ℝ[X] := 3 * Polynomial.X ^ (m + 2) - 2 * Polynomial.X ^ (2 * m + 3) -
    2 * Polynomial.X ^ (2 * m + 4) + Polynomial.X ^ (3 * m + 6)
  set D₁ : ℝ[X] := (1 - Polynomial.X ^ (m + 1)) ^ 2 * (1 - Polynomial.X ^ (m + 2)) ^ 3
  set D₂ : ℝ[X] := (1 - Polynomial.X) ^ 2 * (1 - Polynomial.X ^ (m + 2)) ^ 3
  have hD₁ : algebraMap ℝ[X] (RatFunc ℝ) D₁ ≠ 0 := RatFunc.algebraMap_ne_zero
    (mul_ne_zero (pow_ne_zero 2 (one_sub_X_pow_ne_zero (by omega)))
      (pow_ne_zero 3 (one_sub_X_pow_ne_zero (by omega))))
  have hD₂ : algebraMap ℝ[X] (RatFunc ℝ) D₂ ≠ 0 := RatFunc.algebraMap_ne_zero
    (mul_ne_zero (pow_ne_zero 2 (by simpa using one_sub_X_pow_ne_zero (K := ℝ) (m := 1) le_rfl))
      (pow_ne_zero 3 (one_sub_X_pow_ne_zero (by omega))))
  have hmul : algebraMap ℝ[X] (RatFunc ℝ) (N₁ * D₂) = algebraMap ℝ[X] (RatFunc ℝ) (N₂ * D₁) := by
    have hcross := (div_eq_div_iff hD₁ hD₂).mp heq
    rwa [← map_mul, ← map_mul] at hcross
  have hpoly : N₁ * D₂ = N₂ * D₁ := RatFunc.algebraMap_injective ℝ hmul
  have hcancel : N₁ * (1 - Polynomial.X) ^ 2 = N₂ * (1 - Polynomial.X ^ (m + 1)) ^ 2 := by
    apply mul_right_cancel₀
      (pow_ne_zero 3 (one_sub_X_pow_ne_zero (K := ℝ) (m := m + 2) (by omega)))
    dsimp only [D₁, D₂] at hpoly
    rwa [← mul_assoc, ← mul_assoc] at hpoly
  rcases m with _ | m
  · have h1 : N₁ = N₂ := mul_right_cancel₀
      (pow_ne_zero 2 (by simpa using one_sub_X_pow_ne_zero (K := ℝ) (m := 1) le_rfl))
      (by simpa using hcancel)
    have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 3) h1
    simp only [N₁, N₂, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul,
      Polynomial.coeff_X_pow] at hc
    norm_num at hc
  · have hev := congrArg (Polynomial.eval (2 : ℝ)) hcancel
    simp only [N₁, N₂, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_ofNat] at hev
    set t : ℝ := (2 : ℝ) ^ m
    have ht : 1 ≤ t := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hp1 : (2 : ℝ) ^ (m + 1 + 2) = 8 * t := by
      rw [show m + 1 + 2 = m + 3 by omega, pow_add]; norm_num [t]; ring
    have hp2 : (2 : ℝ) ^ (2 * (m + 1) + 3) = 32 * t ^ 2 := by
      rw [show 2 * (m + 1) + 3 = m * 2 + 5 by omega, pow_add, pow_mul]; norm_num [t]; ring
    have hp3 : (2 : ℝ) ^ (2 * (m + 1) + 4) = 64 * t ^ 2 := by
      rw [show 2 * (m + 1) + 4 = m * 2 + 6 by omega, pow_add, pow_mul]; norm_num [t]; ring
    have hp4 : (2 : ℝ) ^ (3 * (m + 1) + 6) = 512 * t ^ 3 := by
      rw [show 3 * (m + 1) + 6 = m * 3 + 9 by omega, pow_add, pow_mul]; norm_num [t]; ring
    have hp5 : (2 : ℝ) ^ (m + 1 + 1) = 4 * t := by
      rw [show m + 1 + 1 = m + 2 by omega, pow_add]; norm_num [t]; ring
    rw [hp1, hp2, hp3, hp4, hp5] at hev
    have hpos : 0 <
        (3 * (8 * t) - 2 * (32 * t ^ 2) - 2 * (64 * t ^ 2) + 512 * t ^ 3) * (1 - 4 * t) ^ 2 -
          (3 * (8 * t) - 32 * t ^ 2 - 3 * (64 * t ^ 2) + 512 * t ^ 3) * (1 - 2) ^ 2 := by
      have hdecomp :
          (3 * (8 * t) - 2 * (32 * t ^ 2) - 2 * (64 * t ^ 2) + 512 * t ^ 3) * (1 - 4 * t) ^ 2 -
            (3 * (8 * t) - 32 * t ^ 2 - 3 * (64 * t ^ 2) + 512 * t ^ 3) * (1 - 2) ^ 2 =
          8192 * (t - 1) ^ 5 + 33792 * (t - 1) ^ 4 + 55168 * (t - 1) ^ 3 +
            44512 * (t - 1) ^ 2 + 17728 * (t - 1) + 2784 := by ring
      rw [hdecomp]
      have hs : 0 ≤ t - 1 := by linarith
      positivity
    linarith

end Papers.arxiv_2107_09149
