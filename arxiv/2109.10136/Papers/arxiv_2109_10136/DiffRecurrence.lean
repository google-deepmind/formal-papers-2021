module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stéphane Fischler, "Linear independence of
   odd zeta values using Siegel's lemma", arXiv:2109.10136 (v3), https://arxiv.org/abs/2109.10136,
   DOI: https://doi.org/10.1112/jlms.70535. Original paper copyright (c) 2026 Stéphane Fischler,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Derivation.Basic

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.RingTheory.Derivation.Localization

/-!
# Differential Recurrence of Rational Functions and Analytic Derivative Bridge

Formalization of the rational-function differential recurrence, cleared numerator polynomials,
complex analytic iterated-derivative identities, logarithmic remainder derivative evaluation at
`z = 1`, and linearity decomposition of cleared polynomial coefficients in terms of initial
polynomial coefficients (all declarations are proved under standard Lean axioms).

## Main declarations

- **Formal derivation and rational recurrence**: `Papers.arxiv_2109_10136.ratFuncDerivQ`,
  `Papers.arxiv_2109_10136.initPoly`, `Papers.arxiv_2109_10136.diffRatFun`,
  `Papers.arxiv_2109_10136.clearedPolyPos`, `Papers.arxiv_2109_10136.clearedPolyZero`,
  `Papers.arxiv_2109_10136.clearedPolyPos_eq_mul_diffRatFun`,
  `Papers.arxiv_2109_10136.clearedPolyZero_eq_mul_diffRatFun`,
  `Papers.arxiv_2109_10136.natDegree_clearedPolyPos_le`,
  `Papers.arxiv_2109_10136.natDegree_clearedPolyZero_le`.
- **Analytic derivative bridge**: `Papers.arxiv_2109_10136.evalDiffPos`,
  `Papers.arxiv_2109_10136.evalDiffZero`, `Papers.arxiv_2109_10136.hasDerivAt_evalDiffPos`,
  `Papers.arxiv_2109_10136.hasDerivAt_evalDiffZero`,
  `Papers.arxiv_2109_10136.iteratedDeriv_sum_evalDiffPos`,
  `Papers.arxiv_2109_10136.iteratedDeriv_sum_evalDiff`,
  `Papers.arxiv_2109_10136.iteratedDeriv_logRem_eq_sum`,
  `Papers.arxiv_2109_10136.iteratedDeriv_logRem_one`,
  `Papers.arxiv_2109_10136.eval_clearedPolyPos_one_eq_sum`.
- **Linearity coefficients**: `Papers.arxiv_2109_10136.basisCoeff`,
  `Papers.arxiv_2109_10136.thetaCoeff`,
  `Papers.arxiv_2109_10136.clearedPolyPos_coeff_eq_sum_thetaCoeff`,
  `Papers.arxiv_2109_10136.clearedPolyZero_coeff_eq_sum_thetaCoeff`.

## Source correspondence

- `siegel_arxiv_v3.tex` (`arXiv:2109.10136v3`, Sections 3.2, 3.4, and 3.5, lines 655–701,
  960–1025, and 1072–1100).

## Formalization notes

None.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2109_10136

/-! ### Formal Derivation on `RatFunc ℚ` and Polynomial Recurrence -/

section RatFuncRecurrence

/-- Formal `ℚ`-derivation `d/dX` on `RatFunc ℚ` extending `Polynomial.derivative'`. -/
noncomputable def ratFuncDerivQ : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ) :=
  ((Algebra.linearMap ℚ[X] (RatFunc ℚ)).compDer
    (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X])).extendOfIsLocalization
      (nonZeroDivisors ℚ[X])

/-- `ratFuncDerivQ` agrees with `Polynomial.derivative` on embedded polynomials. -/
@[simp]
theorem ratFuncDerivQ_algebraMap (p : ℚ[X]) :
    ratFuncDerivQ (algebraMap ℚ[X] (RatFunc ℚ) p) =
      algebraMap ℚ[X] (RatFunc ℚ) p.derivative := by
  simp [ratFuncDerivQ]

/-- `ratFuncDerivQ` sends `RatFunc.X` to `1`. -/
@[simp]
theorem ratFuncDerivQ_X : ratFuncDerivQ (RatFunc.X : RatFunc ℚ) = 1 := by
  rw [← RatFunc.algebraMap_X, ratFuncDerivQ_algebraMap, Polynomial.derivative_X, map_one]

/-- `ratFuncDerivQ` vanishes on rational constants `RatFunc.C q`. -/
theorem ratFuncDerivQ_C (q : ℚ) : ratFuncDerivQ (RatFunc.C q) = 0 := by
  rw [← RatFunc.algebraMap_C, ratFuncDerivQ_algebraMap, Polynomial.derivative_C, map_zero]

/-- The indeterminate `RatFunc.X` in `RatFunc ℚ` is nonzero. -/
theorem ratFunc_X_ne_zero : (RatFunc.X : RatFunc ℚ) ≠ 0 := fun h ↦
  Polynomial.X_ne_zero (RatFunc.algebraMap_injective ℚ (by simpa [RatFunc.algebraMap_X] using h))

/-- The rational function `1 - RatFunc.X` in `RatFunc ℚ` is nonzero. -/
theorem ratFunc_one_sub_X_ne_zero : (1 - RatFunc.X : RatFunc ℚ) ≠ 0 := fun h ↦ by
  have h0 : (algebraMap ℚ[X] (RatFunc ℚ)) (1 - Polynomial.X) =
      (algebraMap ℚ[X] (RatFunc ℚ)) 0 := by
    simpa [RatFunc.algebraMap_X] using h
  have h1 := congrArg (fun p : ℚ[X] ↦ p.eval 0) (RatFunc.algebraMap_injective ℚ h0)
  norm_num at h1

private lemma ratFuncDerivQ_mul_pow_eq (u P : RatFunc ℚ) (m : ℕ) :
    u * ratFuncDerivQ (u ^ m * P) =
      RatFunc.C (m : ℚ) * ratFuncDerivQ u * (u ^ m * P) + u ^ (m + 1) * ratFuncDerivQ P := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  cases m with
  | zero =>
    simp only [Nat.cast_zero, map_zero, zero_mul, pow_zero, zero_add, one_mul, pow_one]; ring
  | succ r =>
    simp only [Nat.add_sub_cancel, nsmul_eq_mul]
    rw [← map_natCast RatFunc.C (r + 1), pow_succ u r, pow_succ u (r + 1)]; ring

/-- The initial polynomial `P_i(z) = ∑ j ∈ Finset.range (n + 1), c i j * X ^ j` in `ℚ[X]`. -/
noncomputable def initPoly (n : ℕ) (c : ℕ → ℕ → ℚ) (i : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (c i j)

/-- Definitional equation for `initPoly`. -/
theorem initPoly_def (n : ℕ) (c : ℕ → ℕ → ℚ) (i : ℕ) :
    initPoly n c i = ∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (c i j) := by rfl

/-- Coefficient formula for `initPoly`. -/
@[simp]
theorem coeff_initPoly (n : ℕ) (c : ℕ → ℕ → ℚ) (i j : ℕ) :
    (initPoly n c i).coeff j = if j ≤ n then c i j else 0 := by
  rw [initPoly_def, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']; simp

/-- Degree bound `(initPoly n c i).natDegree ≤ n`. -/
theorem natDegree_initPoly_le (n : ℕ) (c : ℕ → ℕ → ℚ) (i : ℕ) :
    (initPoly n c i).natDegree ≤ n := by
  rw [initPoly_def]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦
    (Polynomial.natDegree_monomial_le (c i j)).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

/-- The rational functions `P_{k, i}(z) ∈ RatFunc ℚ` defined by the differential recurrence
`P_{1, 0} = 0`, `P_{1, i} = P_i` (`1 ≤ i ≤ a`), `P_{k+1, i} = P'_{k, i} - X⁻¹ P_{k, i+1}`
(`1 ≤ i ≤ a`), and `P_{k+1, 0} = P'_{k, 0} + (α₁ X + α₀) / (X (1 - X)) * P_{k, 1}`. -/
noncomputable def diffRatFun (a n : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℚ) : ℕ → ℕ → RatFunc ℚ
  | 0, _ => 0
  | 1, i => if 1 ≤ i ∧ i ≤ a then algebraMap ℚ[X] (RatFunc ℚ) (initPoly n c i) else 0
  | k + 2, i =>
    if i = 0 then
      ratFuncDerivQ (diffRatFun a n α₀ α₁ c (k + 1) 0) +
        (RatFunc.C (α₁ : ℚ) * RatFunc.X + RatFunc.C (α₀ : ℚ)) /
          (RatFunc.X * (1 - RatFunc.X)) * diffRatFun a n α₀ α₁ c (k + 1) 1
    else if i ≤ a then
      ratFuncDerivQ (diffRatFun a n α₀ α₁ c (k + 1) i) -
        RatFunc.X⁻¹ * diffRatFun a n α₀ α₁ c (k + 1) (i + 1)
    else 0

/-- Vanishing of `diffRatFun` at `k = 0`. -/
@[simp]
theorem diffRatFun_zero (a n : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℚ) (i : ℕ) :
    diffRatFun a n α₀ α₁ c 0 i = 0 := by rfl

/-- Base case `k = 1, i = 0` of `diffRatFun`. -/
@[simp]
theorem diffRatFun_one_zero (a n : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℚ) :
    diffRatFun a n α₀ α₁ c 1 0 = 0 := by simp [diffRatFun]

/-- Base case `k = 1, 1 ≤ i ≤ a` of `diffRatFun`. -/
theorem diffRatFun_one_pos (a n : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℚ) {i : ℕ}
    (hi1 : 1 ≤ i) (hia : i ≤ a) :
    diffRatFun a n α₀ α₁ c 1 i = algebraMap ℚ[X] (RatFunc ℚ) (initPoly n c i) := by
  simp [diffRatFun, hi1, hia]

/-- Vanishing of `diffRatFun` for `i > a`. -/
theorem diffRatFun_eq_zero_of_gt (a n : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℚ) (k : ℕ) {i : ℕ}
    (hi : a < i) : diffRatFun a n α₀ α₁ c k i = 0 := by
  match k with
  | 0 => rfl
  | 1 => simp [diffRatFun, not_le.mpr hi]
  | k + 2 =>
    have hi0 : i ≠ 0 := by omega
    simp [diffRatFun, hi0, not_le.mpr hi]

/-- Recurrence of `diffRatFun` for `k ≥ 1` and `1 ≤ i ≤ a`. -/
theorem diffRatFun_succ_pos (a n : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℚ) {k i : ℕ}
    (hk : 1 ≤ k) (hi1 : 1 ≤ i) (hia : i ≤ a) :
    diffRatFun a n α₀ α₁ c (k + 1) i =
      ratFuncDerivQ (diffRatFun a n α₀ α₁ c k i) -
        RatFunc.X⁻¹ * diffRatFun a n α₀ α₁ c k (i + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hi0 : i ≠ 0 := by omega
  simp [diffRatFun, hi0, hia]

/-- Recurrence of `diffRatFun` for `k ≥ 1` and `i = 0`. -/
theorem diffRatFun_succ_zero (a n : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℚ) {k : ℕ} (hk : 1 ≤ k) :
    diffRatFun a n α₀ α₁ c (k + 1) 0 =
      ratFuncDerivQ (diffRatFun a n α₀ α₁ c k 0) +
        (RatFunc.C (α₁ : ℚ) * RatFunc.X + RatFunc.C (α₀ : ℚ)) /
          (RatFunc.X * (1 - RatFunc.X)) * diffRatFun a n α₀ α₁ c k 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0); simp [diffRatFun]

/-- For `i ≥ 1`, `diffRatFun a n α₀ α₁ c k i` is independent of `(α₀, α₁)`. -/
theorem diffRatFun_pos_indep (a n : ℕ) (α₀ α₁ α₀' α₁' : ℤ) (c : ℕ → ℕ → ℚ) (k : ℕ) :
    ∀ {i : ℕ}, 1 ≤ i → diffRatFun a n α₀ α₁ c k i = diffRatFun a n α₀' α₁' c k i := by
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    cases k with
    | zero =>
      intro i hi1
      by_cases hia : i ≤ a
      · rw [diffRatFun_one_pos a n α₀ α₁ c hi1 hia, diffRatFun_one_pos a n α₀' α₁' c hi1 hia]
      · rw [diffRatFun_eq_zero_of_gt a n α₀ α₁ c 1 (not_le.mp hia),
          diffRatFun_eq_zero_of_gt a n α₀' α₁' c 1 (not_le.mp hia)]
    | succ k =>
      intro i hi1
      by_cases hia : i ≤ a
      · rw [diffRatFun_succ_pos a n α₀ α₁ c (by omega) hi1 hia,
          diffRatFun_succ_pos a n α₀' α₁' c (by omega) hi1 hia,
          ih hi1, ih (by omega : 1 ≤ i + 1)]
      · rw [diffRatFun_eq_zero_of_gt a n α₀ α₁ c (k + 2) (not_le.mp hia),
          diffRatFun_eq_zero_of_gt a n α₀' α₁' c (k + 2) (not_le.mp hia)]

/-- The cleared polynomial `z^{k-1} P_{k, i}(z) ∈ ℚ[X]` for `i ≥ 1` (zero for `k = 0`, `i = 0`,
or `i > a`). -/
noncomputable def clearedPolyPos (a n : ℕ) (c : ℕ → ℕ → ℚ) : ℕ → ℕ → ℚ[X]
  | 0, _ => 0
  | 1, i => if 1 ≤ i ∧ i ≤ a then initPoly n c i else 0
  | k + 2, i =>
    if 1 ≤ i ∧ i ≤ a then
      Polynomial.X * (clearedPolyPos a n c (k + 1) i).derivative -
        Polynomial.C (k : ℚ) * clearedPolyPos a n c (k + 1) i -
        clearedPolyPos a n c (k + 1) (i + 1)
    else 0

/-- Vanishing of `clearedPolyPos` at `k = 0`. -/
@[simp]
theorem clearedPolyPos_zero_left (a n : ℕ) (c : ℕ → ℕ → ℚ) (i : ℕ) :
    clearedPolyPos a n c 0 i = 0 := by rfl

/-- Base case `k = 1` of `clearedPolyPos`. -/
theorem clearedPolyPos_one (a n : ℕ) (c : ℕ → ℕ → ℚ) {i : ℕ} (hi1 : 1 ≤ i) (hia : i ≤ a) :
    clearedPolyPos a n c 1 i = initPoly n c i := by simp [clearedPolyPos, hi1, hia]

/-- Vanishing of `clearedPolyPos` at `i = 0`. -/
@[simp]
theorem clearedPolyPos_zero_index (a n : ℕ) (c : ℕ → ℕ → ℚ) (k : ℕ) :
    clearedPolyPos a n c k 0 = 0 := by
  match k with | 0 => rfl | 1 => simp [clearedPolyPos] | k + 2 => simp [clearedPolyPos]

/-- Vanishing of `clearedPolyPos` for `i > a`. -/
theorem clearedPolyPos_eq_zero_of_gt (a n : ℕ) (c : ℕ → ℕ → ℚ) (k : ℕ) {i : ℕ} (hi : a < i) :
    clearedPolyPos a n c k i = 0 := by
  match k with
  | 0 => rfl | 1 => simp [clearedPolyPos, not_le.mpr hi]
  | k + 2 => simp [clearedPolyPos, not_le.mpr hi]

/-- Recurrence of `clearedPolyPos` for `k ≥ 1` and `1 ≤ i ≤ a`. -/
theorem clearedPolyPos_succ (a n : ℕ) (c : ℕ → ℕ → ℚ) {k i : ℕ}
    (hk : 1 ≤ k) (hi1 : 1 ≤ i) (hia : i ≤ a) :
    clearedPolyPos a n c (k + 1) i =
      Polynomial.X * (clearedPolyPos a n c k i).derivative -
        Polynomial.C ((k - 1 : ℕ) : ℚ) * clearedPolyPos a n c k i -
        clearedPolyPos a n c k (i + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp [clearedPolyPos, hi1, hia]

/-- Coefficient recurrence for `clearedPolyPos` when `k ≥ 1` and `1 ≤ i ≤ a`. -/
theorem coeff_clearedPolyPos_succ (a n : ℕ) (c : ℕ → ℕ → ℚ) {k i : ℕ}
    (hk : 1 ≤ k) (hi1 : 1 ≤ i) (hia : i ≤ a) (j : ℕ) :
    (clearedPolyPos a n c (k + 1) i).coeff j =
      ((j : ℚ) - ((k - 1 : ℕ) : ℚ)) * (clearedPolyPos a n c k i).coeff j -
        (clearedPolyPos a n c k (i + 1)).coeff j := by
  rw [clearedPolyPos_succ a n c hk hi1 hia, Polynomial.coeff_sub, Polynomial.coeff_sub,
    Polynomial.coeff_C_mul]
  cases j with
  | zero => simp only [Polynomial.coeff_X_mul_zero, Nat.cast_zero, zero_sub]; ring
  | succ j' => rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]; push_cast; ring

/-- The cleared polynomial `z^{k-1} (1 - z)^{k-1} P_{k, 0}(z) ∈ ℚ[X]`. -/
noncomputable def clearedPolyZero (a n : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℚ) : ℕ → ℚ[X]
  | 0 => 0
  | 1 => 0
  | k + 2 =>
    Polynomial.X * (1 - Polynomial.X) * (clearedPolyZero a n α₀ α₁ c (k + 1)).derivative -
      Polynomial.C (k : ℚ) * (1 - 2 * Polynomial.X) * clearedPolyZero a n α₀ α₁ c (k + 1) +
      (Polynomial.C (α₁ : ℚ) * Polynomial.X + Polynomial.C (α₀ : ℚ)) *
        (1 - Polynomial.X) ^ k * clearedPolyPos a n c (k + 1) 1

/-- Vanishing of `clearedPolyZero` at `k = 0`. -/
@[simp]
theorem clearedPolyZero_zero (a n : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℚ) :
    clearedPolyZero a n α₀ α₁ c 0 = 0 := by rfl

/-- Base case `k = 1` of `clearedPolyZero`. -/
@[simp]
theorem clearedPolyZero_one (a n : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℚ) :
    clearedPolyZero a n α₀ α₁ c 1 = 0 := by rfl

/-- Recurrence of `clearedPolyZero` for `k ≥ 1`. -/
theorem clearedPolyZero_succ (a n : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℚ) {k : ℕ} (hk : 1 ≤ k) :
    clearedPolyZero a n α₀ α₁ c (k + 1) =
      Polynomial.X * (1 - Polynomial.X) * (clearedPolyZero a n α₀ α₁ c k).derivative -
        Polynomial.C ((k - 1 : ℕ) : ℚ) * (1 - 2 * Polynomial.X) *
          clearedPolyZero a n α₀ α₁ c k +
        (Polynomial.C (α₁ : ℚ) * Polynomial.X + Polynomial.C (α₀ : ℚ)) *
          (1 - Polynomial.X) ^ (k - 1) * clearedPolyPos a n c k 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0); simp [clearedPolyZero]

/-- Exact relation between `clearedPolyPos` and `diffRatFun`:
for `k ≥ 1` and `i ≥ 1`, `clearedPolyPos a n c k i = X^{k-1} P_{k, i}(X)` in `RatFunc ℚ`. -/
theorem clearedPolyPos_eq_mul_diffRatFun (a n : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℚ) {k : ℕ}
    (hk : 1 ≤ k) : ∀ {i : ℕ}, 1 ≤ i →
      algebraMap ℚ[X] (RatFunc ℚ) (clearedPolyPos a n c k i) =
        RatFunc.X ^ (k - 1) * diffRatFun a n α₀ α₁ c k i := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩; clear hk
  induction m with
  | zero =>
    intro i hi1
    by_cases hia : i ≤ a
    · rw [clearedPolyPos_one a n c hi1 hia, diffRatFun_one_pos a n α₀ α₁ c hi1 hia]; simp
    · rw [clearedPolyPos_eq_zero_of_gt a n c 1 (not_le.mp hia),
        diffRatFun_eq_zero_of_gt a n α₀ α₁ c 1 (not_le.mp hia), map_zero, mul_zero]
  | succ m ih =>
    intro i hi1
    by_cases hia : i ≤ a
    · rw [clearedPolyPos_succ a n c (by omega) hi1 hia,
        diffRatFun_succ_pos a n α₀ α₁ c (by omega) hi1 hia]
      simp only [Nat.add_sub_cancel, map_sub, map_mul, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
      rw [← ratFuncDerivQ_algebraMap, ih hi1, ih (by omega : 1 ≤ i + 1)]
      simp only [Nat.add_sub_cancel]
      have hleib := ratFuncDerivQ_mul_pow_eq (RatFunc.X : RatFunc ℚ)
        (diffRatFun a n α₀ α₁ c (m + 1) i) m
      rw [ratFuncDerivQ_X, mul_one] at hleib
      rw [hleib, mul_sub]
      have hpow : RatFunc.X ^ (m + 1) * (RatFunc.X⁻¹ * diffRatFun a n α₀ α₁ c (m + 1) (i + 1)) =
          RatFunc.X ^ m * diffRatFun a n α₀ α₁ c (m + 1) (i + 1) := by
        rw [pow_succ, mul_assoc, mul_inv_cancel_left₀ ratFunc_X_ne_zero]
      rw [hpow]; ring
    · rw [clearedPolyPos_eq_zero_of_gt a n c (m + 2) (not_le.mp hia),
        diffRatFun_eq_zero_of_gt a n α₀ α₁ c (m + 2) (not_le.mp hia), map_zero, mul_zero]

/-- Exact relation between `clearedPolyZero` and `diffRatFun`: for `k ≥ 1`,
`clearedPolyZero a n α₀ α₁ c k = X^{k-1} (1 - X)^{k-1} P_{k, 0}(X)` in `RatFunc ℚ`. -/
theorem clearedPolyZero_eq_mul_diffRatFun (a n : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℚ) {k : ℕ}
    (hk : 1 ≤ k) :
    algebraMap ℚ[X] (RatFunc ℚ) (clearedPolyZero a n α₀ α₁ c k) =
      RatFunc.X ^ (k - 1) * (1 - RatFunc.X) ^ (k - 1) * diffRatFun a n α₀ α₁ c k 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩; clear hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [clearedPolyZero_succ a n α₀ α₁ c (by omega), diffRatFun_succ_zero a n α₀ α₁ c (by omega)]
    simp only [Nat.add_sub_cancel, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
      RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    rw [← ratFuncDerivQ_algebraMap, ih,
      clearedPolyPos_eq_mul_diffRatFun a n α₀ α₁ c (by omega : 1 ≤ m + 1) le_rfl]
    simp only [Nat.add_sub_cancel]
    set u : RatFunc ℚ := RatFunc.X * (1 - RatFunc.X)
    have hu_ne : u ≠ 0 := mul_ne_zero ratFunc_X_ne_zero ratFunc_one_sub_X_ne_zero
    have hdu : ratFuncDerivQ u = 1 - 2 * RatFunc.X := by
      dsimp only [u]
      rw [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, ratFuncDerivQ_X,
        smul_eq_mul, smul_eq_mul]
      ring
    have hpow_u : RatFunc.X ^ m * (1 - RatFunc.X) ^ m = u ^ m := (mul_pow _ _ m).symm
    rw [hpow_u, (mul_pow RatFunc.X (1 - RatFunc.X) (m + 1)).symm]
    have hleib := ratFuncDerivQ_mul_pow_eq u (diffRatFun a n α₀ α₁ c (m + 1) 0) m
    rw [hdu] at hleib; rw [hleib, mul_add]
    have hmul_div : u ^ (m + 1) * ((RatFunc.C (α₁ : ℚ) * RatFunc.X + RatFunc.C (α₀ : ℚ)) / u) =
        u ^ m * (RatFunc.C (α₁ : ℚ) * RatFunc.X + RatFunc.C (α₀ : ℚ)) := by
      rw [pow_succ]; field_simp [hu_ne]
    rw [← mul_assoc (u ^ (m + 1)), hmul_div, ← hpow_u]; ring

/-- Degree bound `(clearedPolyPos a n c k i).natDegree ≤ n`. -/
theorem natDegree_clearedPolyPos_le (a n : ℕ) (c : ℕ → ℕ → ℚ) (k i : ℕ) :
    (clearedPolyPos a n c k i).natDegree ≤ n := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero =>
      by_cases h : 1 ≤ i ∧ i ≤ a
      · rw [clearedPolyPos_one a n c h.1 h.2]; exact natDegree_initPoly_le n c i
      · simp [clearedPolyPos, h]
    | succ k =>
      by_cases h : 1 ≤ i ∧ i ≤ a
      · rw [clearedPolyPos_succ a n c (by omega) h.1 h.2]
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (ih (i + 1)))
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_
          ((Polynomial.natDegree_C_mul_le _ _).trans (ih i)))
        set q := clearedPolyPos a n c (k + 1) i
        by_cases hq : q.derivative = 0
        · simp [hq]
        · have hqdeg : 1 ≤ q.natDegree := by
            by_contra hlt
            have h0 : q.natDegree = 0 := by omega
            rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C] at hq
            exact hq rfl
          have h1 := Polynomial.natDegree_mul_le (p := (Polynomial.X : ℚ[X])) (q := q.derivative)
          have h2 := Polynomial.natDegree_derivative_le q
          have h3 : q.natDegree ≤ n := ih i
          rw [Polynomial.natDegree_X] at h1; omega
      · simp [clearedPolyPos, h]

/-- Degree bound `(clearedPolyZero a n α₀ α₁ c k).natDegree ≤ n + (k - 1)`. -/
theorem natDegree_clearedPolyZero_le (a n : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℚ) (k : ℕ) :
    (clearedPolyZero a n α₀ α₁ c k).natDegree ≤ n + (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [clearedPolyZero_succ a n α₀ α₁ c (by omega)]
      simp only [Nat.add_sub_cancel] at ih ⊢
      have h1sub : (1 - Polynomial.X : ℚ[X]).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · set q := clearedPolyZero a n α₀ α₁ c (k + 1)
          by_cases hq : q.derivative = 0
          · simp [hq]
          · have hqdeg : 1 ≤ q.natDegree := by
              by_contra hlt
              have h0 : q.natDegree = 0 := by omega
              rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C] at hq
              exact hq rfl
            have hX1 : (Polynomial.X * (1 - Polynomial.X) : ℚ[X]).natDegree ≤ 2 := by
              have h := Polynomial.natDegree_mul_le (p := (Polynomial.X : ℚ[X]))
                (q := 1 - Polynomial.X)
              rw [Polynomial.natDegree_X] at h; omega
            have hprod := Polynomial.natDegree_mul_le
              (p := (Polynomial.X * (1 - Polynomial.X) : ℚ[X])) (q := q.derivative)
            have hder := Polynomial.natDegree_derivative_le q
            have hih : q.natDegree ≤ n + k := ih
            omega
        · have h12 : (1 - 2 * Polynomial.X : ℚ[X]).natDegree ≤ 1 :=
            (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
              (Polynomial.natDegree_mul_le.trans (by simp)))
          have hC12 := (Polynomial.natDegree_C_mul_le (k : ℚ) (1 - 2 * Polynomial.X)).trans h12
          have hmul := Polynomial.natDegree_mul_le
            (p := Polynomial.C (k : ℚ) * (1 - 2 * Polynomial.X))
            (q := clearedPolyZero a n α₀ α₁ c (k + 1))
          omega
      · have hlin :
            (Polynomial.C (α₁ : ℚ) * Polynomial.X + Polynomial.C (α₀ : ℚ)).natDegree ≤ 1 :=
          (Polynomial.natDegree_add_le _ _).trans
            (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
        have h1sub_pow : ((1 - Polynomial.X : ℚ[X]) ^ k).natDegree ≤ k :=
          Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left k h1sub).trans (by omega))
        have hmul1 : ((Polynomial.C (α₁ : ℚ) * Polynomial.X + Polynomial.C (α₀ : ℚ)) *
            (1 - Polynomial.X) ^ k).natDegree ≤ 1 + k :=
          Polynomial.natDegree_mul_le.trans (Nat.add_le_add hlin h1sub_pow)
        have hmul2 := Polynomial.natDegree_mul_le
          (p := (Polynomial.C (α₁ : ℚ) * Polynomial.X + Polynomial.C (α₀ : ℚ)) *
            (1 - Polynomial.X) ^ k) (q := clearedPolyPos a n c (k + 1) 1)
        have hpos := natDegree_clearedPolyPos_le a n c (k + 1) 1
        omega

end RatFuncRecurrence

/-! ### Complex Analytic Derivative Bridge -/

section AnalyticBridge

open Filter
open scoped Topology

/-- Complex evaluation `P_{k, i}(z) = clearedPolyPos(z) / z^{k-1}` for `i ≥ 1`. -/
noncomputable def evalDiffPos (a n : ℕ) (c : ℕ → ℕ → ℚ) (k i : ℕ) (z : ℂ) : ℂ :=
  ((clearedPolyPos a n c k i).map (Rat.castHom ℂ)).eval z / z ^ (k - 1)

/-- Definitional equation for `evalDiffPos`. -/
theorem evalDiffPos_def (a n : ℕ) (c : ℕ → ℕ → ℚ) (k i : ℕ) (z : ℂ) :
    evalDiffPos a n c k i z =
      ((clearedPolyPos a n c k i).map (Rat.castHom ℂ)).eval z / z ^ (k - 1) := by rfl

/-- Complex evaluation `P_{k, 0}(z) = clearedPolyZero(z) / (z (1 - z))^{k-1}` for `i = 0`. -/
noncomputable def evalDiffZero (a n : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℚ) (k : ℕ) (z : ℂ) : ℂ :=
  ((clearedPolyZero a n α₀ α₁ c k).map (Rat.castHom ℂ)).eval z / (z * (1 - z)) ^ (k - 1)

/-- Definitional equation for `evalDiffZero`. -/
theorem evalDiffZero_def (a n : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℚ) (k : ℕ) (z : ℂ) :
    evalDiffZero a n α₀ α₁ c k z =
      ((clearedPolyZero a n α₀ α₁ c k).map (Rat.castHom ℂ)).eval z / (z * (1 - z)) ^ (k - 1) := by
  rfl

/-- Complex derivative of `evalDiffPos a n c k i` at any `z ≠ 0` for `k ≥ 1` and `1 ≤ i ≤ a`. -/
theorem hasDerivAt_evalDiffPos (a n : ℕ) (c : ℕ → ℕ → ℚ) {k i : ℕ}
    (hk : 1 ≤ k) (hi1 : 1 ≤ i) (hia : i ≤ a) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (evalDiffPos a n c k i)
      (evalDiffPos a n c (k + 1) i z + (1 / z) * evalDiffPos a n c k (i + 1) z) z := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩; clear hk
  set P : ℂ[X] := (clearedPolyPos a n c (m + 1) i).map (Rat.castHom ℂ)
  have hdiv : HasDerivAt (fun w ↦ P.eval w / w ^ m) _ z :=
    (Polynomial.hasDerivAt P z).div (hasDerivAt_pow m z) (pow_ne_zero m hz)
  have hfun : evalDiffPos a n c (m + 1) i = fun w ↦ P.eval w / w ^ m := by
    funext w; simp [evalDiffPos_def, P]
  rw [hfun]; refine hdiv.congr_deriv ?_
  rw [evalDiffPos_def, evalDiffPos_def, clearedPolyPos_succ a n c (by omega) hi1 hia]
  simp only [Nat.add_sub_cancel, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X,
    Polynomial.map_C, eq_ratCast, Rat.cast_natCast, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C]
  rw [Polynomial.derivative_map]
  cases m with
  | zero =>
    simp only [Nat.cast_zero, pow_zero, zero_mul, sub_zero, div_one, one_pow]
    field_simp [hz]; ring
  | succ r =>
    simp only [Nat.add_sub_cancel]
    have hzr : z ^ r ≠ 0 := pow_ne_zero r hz
    rw [pow_succ z (r + 1), pow_succ z r]; field_simp [hz, hzr]; ring

/-- Complex derivative of `evalDiffZero a n α₀ α₁ c k` at any `z ∉ {0, 1}` for `k ≥ 1`. -/
theorem hasDerivAt_evalDiffZero (a n : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℚ) {k : ℕ}
    (hk : 1 ≤ k) {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    HasDerivAt (evalDiffZero a n α₀ α₁ c k)
      (evalDiffZero a n α₀ α₁ c (k + 1) z -
        ((α₁ : ℂ) * z + (α₀ : ℂ)) / (z * (1 - z)) * evalDiffPos a n c k 1 z) z := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩; clear hk
  set P : ℂ[X] := (clearedPolyZero a n α₀ α₁ c (m + 1)).map (Rat.castHom ℂ)
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
  have hu : HasDerivAt (fun w : ℂ ↦ w * (1 - w)) (1 - 2 * z) z :=
    ((hasDerivAt_id z).mul ((hasDerivAt_id z).const_sub 1)).congr_deriv (by dsimp [id]; ring)
  have hupow : HasDerivAt (fun w ↦ (w * (1 - w)) ^ m)
      ((m : ℂ) * (z * (1 - z)) ^ (m - 1) * (1 - 2 * z)) z := hu.pow m
  have hdiv : HasDerivAt (fun w ↦ P.eval w / (w * (1 - w)) ^ m) _ z :=
    (Polynomial.hasDerivAt P z).div hupow (pow_ne_zero m (mul_ne_zero hz0 h1z))
  have hfun : evalDiffZero a n α₀ α₁ c (m + 1) = fun w ↦ P.eval w / (w * (1 - w)) ^ m := by
    funext w; simp [evalDiffZero_def, P]
  rw [hfun]; refine hdiv.congr_deriv ?_
  rw [evalDiffZero_def, evalDiffPos_def, clearedPolyZero_succ a n α₀ α₁ c (by omega)]
  simp only [Nat.add_sub_cancel, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one,
    Polynomial.map_ofNat, eq_ratCast, Rat.cast_natCast, Rat.cast_intCast, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_ofNat]
  rw [Polynomial.derivative_map]
  cases m with
  | zero =>
    simp only [Nat.cast_zero, pow_zero, zero_mul, sub_zero, div_one, one_pow, mul_one]
    field_simp [hz0, h1z]; ring
  | succ r =>
    simp only [Nat.add_sub_cancel]
    have hzr : z ^ r ≠ 0 := pow_ne_zero r hz0
    have h1zr : (1 - z) ^ r ≠ 0 := pow_ne_zero r h1z
    rw [mul_pow z (1 - z) (r + 1 + 1), mul_pow z (1 - z) (r + 1), mul_pow z (1 - z) r,
      pow_succ z (r + 1), pow_succ (1 - z) (r + 1), pow_succ z r, pow_succ (1 - z) r]
    field_simp [hz0, h1z, hzr, h1zr]; ring

private lemma sum_Icc_telescoping_cancel (a : ℕ) (f g : ℕ → ℂ) (hfa : f (a + 1) = 0) :
    (∑ i ∈ Finset.Icc 1 a, f (i + 1) * g i) +
      (∑ i ∈ Finset.Icc 2 a, -(f i * g (i - 1))) = 0 := by
  cases a with
  | zero => simp
  | succ a' =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ a' + 1), hfa, zero_mul, add_zero]
    have hshift : ∑ i ∈ Finset.Icc 2 (a' + 1), -(f i * g (i - 1)) =
        ∑ i ∈ Finset.Icc 1 a', -(f (i + 1) * g i) := by
      refine Finset.sum_bij (fun i _ ↦ i - 1)
        (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega)
        (fun i₁ hi₁ i₂ hi₂ _ ↦ by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
        (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
          by have := (Finset.mem_Icc.mp hj).2; omega⟩, by omega⟩)
        (fun i hi ↦ by rw [show i - 1 + 1 = i by have := (Finset.mem_Icc.mp hi).1; omega])
    rw [hshift, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ ↦ add_neg_cancel _

/-- Analytic iterated-derivative identity for the homogeneous system (`g 1' = 0`,
`g i' = -(1/z) g (i - 1)` for `2 ≤ i ≤ a`) on an open set `U ⊆ ℂ \ {0}`. -/
theorem iteratedDeriv_sum_evalDiffPos (a n : ℕ) (c : ℕ → ℕ → ℚ) (g : ℕ → ℂ → ℂ)
    {U : Set ℂ} (hU : IsOpen U) (hU0 : ∀ w ∈ U, w ≠ 0)
    (hg1 : ∀ w ∈ U, HasDerivAt (g 1) 0 w)
    (hgi : ∀ i, 2 ≤ i → i ≤ a → ∀ w ∈ U, HasDerivAt (g i) (-(1 / w) * g (i - 1) w) w)
    {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : z ∈ U) :
    iteratedDeriv (k - 1)
      (fun w ↦ ∑ i ∈ Finset.Icc 1 a, ((initPoly n c i).map (Rat.castHom ℂ)).eval w * g i w) z =
      ∑ i ∈ Finset.Icc 1 a, evalDiffPos a n c k i z * g i z := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩; clear hk
  simp only [Nat.add_sub_cancel]
  induction m generalizing z with
  | zero =>
    simp only [iteratedDeriv_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [evalDiffPos_def, clearedPolyPos_one a n c hi.1 hi.2]
    simp only [Nat.sub_self, pow_zero, div_one]
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m
        (fun w ↦ ∑ i ∈ Finset.Icc 1 a,
          ((initPoly n c i).map (Rat.castHom ℂ)).eval w * g i w) =ᶠ[𝓝 z]
        (fun w ↦ ∑ i ∈ Finset.Icc 1 a, evalDiffPos a n c (m + 1) i w * g i w) := by
      filter_upwards [hU.mem_nhds hz] with w hw; exact ih hw
    rw [hev.deriv_eq]
    have hderiv_term : ∀ i ∈ Finset.Icc 1 a,
        HasDerivAt (fun w ↦ evalDiffPos a n c (m + 1) i w * g i w)
          ((evalDiffPos a n c (m + 2) i z + (1 / z) * evalDiffPos a n c (m + 1) (i + 1) z) *
              g i z +
            evalDiffPos a n c (m + 1) i z *
              (if i = 1 then 0 else -(1 / z) * g (i - 1) z)) z := fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      have hp := hasDerivAt_evalDiffPos a n c (by omega : 1 ≤ m + 1) hi.1 hi.2 (hU0 z hz)
      split_ifs with hi1
      · subst hi1; exact hp.mul (hg1 z hz)
      · exact hp.mul (hgi i (by omega) hi.2 z hz)
    rw [(HasDerivAt.fun_sum hderiv_term).deriv, Finset.sum_add_distrib]
    have hsec : ∑ i ∈ Finset.Icc 1 a,
        evalDiffPos a n c (m + 1) i z * (if i = 1 then 0 else -(1 / z) * g (i - 1) z) =
        ∑ i ∈ Finset.Icc 2 a, -((1 / z) * evalDiffPos a n c (m + 1) i z * g (i - 1) z) := by
      cases a with
      | zero => simp
      | succ a' =>
        rw [← Finset.insert_Icc_add_one_left_eq_Icc (by omega : 1 ≤ a' + 1),
          Finset.sum_insert (by simp)]
        simp only [↓reduceIte, mul_zero, zero_add]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [show i ≠ 1 by have := (Finset.mem_Icc.mp hi).1; omega, ↓reduceIte]; ring
    have hfirst : ∑ i ∈ Finset.Icc 1 a,
        (evalDiffPos a n c (m + 2) i z + (1 / z) * evalDiffPos a n c (m + 1) (i + 1) z) * g i z =
        (∑ i ∈ Finset.Icc 1 a, evalDiffPos a n c (m + 2) i z * g i z) +
          ∑ i ∈ Finset.Icc 1 a, (1 / z) * evalDiffPos a n c (m + 1) (i + 1) z * g i z := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hfa : (1 / z) * evalDiffPos a n c (m + 1) (a + 1) z = 0 := by
      rw [evalDiffPos_def, clearedPolyPos_eq_zero_of_gt a n c (m + 1) (Nat.lt_succ_self a)]; simp
    rw [hfirst, hsec, add_assoc,
      sum_Icc_telescoping_cancel a (fun i ↦ (1 / z) * evalDiffPos a n c (m + 1) i z)
        (fun i ↦ g i z) hfa, add_zero]

/-- Analytic iterated-derivative identity for the full inhomogeneous differential system
(`g 0' = 0`, `g 1' = ((α₁ w + α₀) / (w (1 - w))) g 0`, `g i' = -(1/w) g (i - 1)` for `2 ≤ i ≤ a`)
on an open set `U ⊆ ℂ \ {0, 1}`. -/
theorem iteratedDeriv_sum_evalDiff (a n : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℚ) (g : ℕ → ℂ → ℂ)
    {U : Set ℂ} (hU : IsOpen U) (hU0 : ∀ w ∈ U, w ≠ 0) (hU1 : ∀ w ∈ U, w ≠ 1)
    (hg0 : ∀ w ∈ U, HasDerivAt (g 0) 0 w)
    (hg1 : ∀ w ∈ U, HasDerivAt (g 1) (((α₁ : ℂ) * w + (α₀ : ℂ)) / (w * (1 - w)) * g 0 w) w)
    (hgi : ∀ i, 2 ≤ i → i ≤ a → ∀ w ∈ U, HasDerivAt (g i) (-(1 / w) * g (i - 1) w) w)
    {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : z ∈ U) :
    iteratedDeriv (k - 1)
      (fun w ↦ ∑ i ∈ Finset.Icc 1 a, ((initPoly n c i).map (Rat.castHom ℂ)).eval w * g i w) z =
      evalDiffZero a n α₀ α₁ c k z * g 0 z +
        ∑ i ∈ Finset.Icc 1 a, evalDiffPos a n c k i z * g i z := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩; clear hk
  simp only [Nat.add_sub_cancel]
  induction m generalizing z with
  | zero =>
    simp only [iteratedDeriv_zero, evalDiffZero_def, clearedPolyZero_one, Polynomial.map_zero,
      Polynomial.eval_zero, zero_div, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [evalDiffPos_def, clearedPolyPos_one a n c hi.1 hi.2]
    simp only [Nat.sub_self, pow_zero, div_one]
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m
        (fun w ↦ ∑ i ∈ Finset.Icc 1 a,
          ((initPoly n c i).map (Rat.castHom ℂ)).eval w * g i w) =ᶠ[𝓝 z]
        (fun w ↦ evalDiffZero a n α₀ α₁ c (m + 1) w * g 0 w +
          ∑ i ∈ Finset.Icc 1 a, evalDiffPos a n c (m + 1) i w * g i w) := by
      filter_upwards [hU.mem_nhds hz] with w hw; exact ih hw
    rw [hev.deriv_eq]
    have hd0 := (hasDerivAt_evalDiffZero a n α₀ α₁ c (by omega : 1 ≤ m + 1)
      (hU0 z hz) (hU1 z hz)).mul (hg0 z hz)
    have hderiv_term : ∀ i ∈ Finset.Icc 1 a,
        HasDerivAt (fun w ↦ evalDiffPos a n c (m + 1) i w * g i w)
          ((evalDiffPos a n c (m + 2) i z + (1 / z) * evalDiffPos a n c (m + 1) (i + 1) z) *
              g i z +
            evalDiffPos a n c (m + 1) i z *
              (if i = 1 then ((α₁ : ℂ) * z + (α₀ : ℂ)) / (z * (1 - z)) * g 0 z
               else -(1 / z) * g (i - 1) z)) z := fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      have hp := hasDerivAt_evalDiffPos a n c (by omega : 1 ≤ m + 1) hi.1 hi.2 (hU0 z hz)
      split_ifs with hi1
      · subst hi1; exact hp.mul (hg1 z hz)
      · exact hp.mul (hgi i (by omega) hi.2 z hz)
    have hsum : HasDerivAt
        (fun w ↦ evalDiffZero a n α₀ α₁ c (m + 1) w * g 0 w +
          ∑ i ∈ Finset.Icc 1 a, evalDiffPos a n c (m + 1) i w * g i w) _ z :=
      hd0.add (HasDerivAt.fun_sum hderiv_term)
    rw [hsum.deriv]
    have hcancel := sum_Icc_telescoping_cancel a
      (fun i ↦ (1 / z) * evalDiffPos a n c (m + 1) i z) (fun i ↦ g i z) (by
        rw [evalDiffPos_def, clearedPolyPos_eq_zero_of_gt a n c (m + 1) (Nat.lt_succ_self a)]
        simp)
    cases a with
    | zero =>
      have h10 : evalDiffPos 0 n c (m + 1) 1 z = 0 := by
        rw [evalDiffPos_def, clearedPolyPos_eq_zero_of_gt 0 n c (m + 1) Nat.zero_lt_one]; simp
      simp [h10]
    | succ a' =>
      have hsec : ∑ i ∈ Finset.Icc 1 (a' + 1),
          evalDiffPos (a' + 1) n c (m + 1) i z *
            (if i = 1 then ((α₁ : ℂ) * z + (α₀ : ℂ)) / (z * (1 - z)) * g 0 z
             else -(1 / z) * g (i - 1) z) =
          evalDiffPos (a' + 1) n c (m + 1) 1 z *
              (((α₁ : ℂ) * z + (α₀ : ℂ)) / (z * (1 - z)) * g 0 z) +
            ∑ i ∈ Finset.Icc 2 (a' + 1),
              -((1 / z) * evalDiffPos (a' + 1) n c (m + 1) i z * g (i - 1) z) := by
        rw [← Finset.insert_Icc_add_one_left_eq_Icc (by omega : 1 ≤ a' + 1),
          Finset.sum_insert (by simp)]; simp only [↓reduceIte]; congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [show i ≠ 1 by have := (Finset.mem_Icc.mp hi).1; omega, ↓reduceIte]; ring
      have hfirst : ∑ i ∈ Finset.Icc 1 (a' + 1),
          (evalDiffPos (a' + 1) n c (m + 2) i z +
            (1 / z) * evalDiffPos (a' + 1) n c (m + 1) (i + 1) z) * g i z =
          (∑ i ∈ Finset.Icc 1 (a' + 1), evalDiffPos (a' + 1) n c (m + 2) i z * g i z) +
            ∑ i ∈ Finset.Icc 1 (a' + 1),
              (1 / z) * evalDiffPos (a' + 1) n c (m + 1) (i + 1) z * g i z := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [Finset.sum_add_distrib, hfirst, hsec]; linear_combination hcancel

private lemma hasDerivAt_neg_log_pow_div_factorial {i : ℕ} (hi : 2 ≤ i) {w : ℂ}
    (hw : w ∈ Complex.slitPlane) :
    HasDerivAt
      (fun u ↦ (-1 : ℂ) ^ (i - 1) * (Complex.log u) ^ (i - 1) / ((i - 1).factorial : ℂ))
      (-(1 / w) * ((-1 : ℂ) ^ (i - 2) *
        (Complex.log w) ^ (i - 2) / ((i - 2).factorial : ℂ))) w := by
  obtain ⟨r, rfl⟩ : ∃ r, i = r + 2 := ⟨i - 2, by omega⟩
  simp only [show r + 2 - 1 = r + 1 by omega, show r + 2 - 2 = r by omega]
  have hpow : HasDerivAt (fun u ↦ (Complex.log u) ^ (r + 1))
      (((r + 1 : ℕ) : ℂ) * (Complex.log w) ^ r * w⁻¹) w := by
    simpa [Nat.add_sub_cancel] using (Complex.hasDerivAt_log hw).fun_pow (r + 1)
  refine ((hpow.const_mul ((-1 : ℂ) ^ (r + 1))).div_const
    (((r + 1).factorial : ℂ))).congr_deriv ?_
  have hr1 : ((r + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  have hrf : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  rw [Nat.factorial_succ, pow_succ]; push_cast; field_simp [hr1, hrf]

/-- Iterated derivative formula for the logarithmic remainder function
`R_n(z) = ∑_{i=1}^a P_i(z) (-1)^{i-1} (log z)^{i-1} / (i - 1)!` on `Complex.slitPlane`. -/
theorem iteratedDeriv_logRem_eq_sum (a n : ℕ) (c : ℕ → ℕ → ℚ) {k : ℕ} (hk : 1 ≤ k)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    iteratedDeriv (k - 1)
      (fun w ↦ ∑ i ∈ Finset.Icc 1 a,
        ((initPoly n c i).map (Rat.castHom ℂ)).eval w *
          (-1 : ℂ) ^ (i - 1) * (Complex.log w) ^ (i - 1) / ((i - 1).factorial : ℂ)) z =
      ∑ i ∈ Finset.Icc 1 a,
        evalDiffPos a n c k i z *
          ((-1 : ℂ) ^ (i - 1) * (Complex.log z) ^ (i - 1) / ((i - 1).factorial : ℂ)) := by
  let g : ℕ → ℂ → ℂ := fun i w ↦
    (-1 : ℂ) ^ (i - 1) * (Complex.log w) ^ (i - 1) / ((i - 1).factorial : ℂ)
  have hfn : (fun w ↦ ∑ i ∈ Finset.Icc 1 a,
      ((initPoly n c i).map (Rat.castHom ℂ)).eval w *
        (-1 : ℂ) ^ (i - 1) * (Complex.log w) ^ (i - 1) / ((i - 1).factorial : ℂ)) =
      (fun w ↦ ∑ i ∈ Finset.Icc 1 a, ((initPoly n c i).map (Rat.castHom ℂ)).eval w * g i w) := by
    funext w; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [g]; ring
  rw [hfn]
  refine iteratedDeriv_sum_evalDiffPos a n c g Complex.isOpen_slitPlane
    (fun _ hw ↦ Complex.slitPlane_ne_zero hw) (fun w _ ↦ ?_) (fun i hi2 _ w hw ↦ ?_) hk hz
  · rw [show g 1 = fun _ ↦ (1 : ℂ) by funext u; simp [g]]; exact hasDerivAt_const w (1 : ℂ)
  · simpa only [g, show i - 1 - 1 = i - 2 by omega] using
      hasDerivAt_neg_log_pow_div_factorial hi2 hw

/-- Evaluation at `z = 1` of the `(k - 1)`-th derivative of `R_n`: for `1 ≤ a` and `1 ≤ k`,
`R_n^{(k-1)}(1) = ((clearedPolyPos a n c k 1).map (Rat.castHom ℂ)).eval 1`. -/
theorem iteratedDeriv_logRem_one (a n : ℕ) (c : ℕ → ℕ → ℚ) (ha : 1 ≤ a) {k : ℕ} (hk : 1 ≤ k) :
    iteratedDeriv (k - 1)
      (fun w ↦ ∑ i ∈ Finset.Icc 1 a,
        ((initPoly n c i).map (Rat.castHom ℂ)).eval w *
          (-1 : ℂ) ^ (i - 1) * (Complex.log w) ^ (i - 1) / ((i - 1).factorial : ℂ)) 1 =
      ((clearedPolyPos a n c k 1).map (Rat.castHom ℂ)).eval 1 := by
  rw [iteratedDeriv_logRem_eq_sum a n c hk Complex.one_mem_slitPlane,
    ← Finset.insert_Icc_add_one_left_eq_Icc ha, Finset.sum_insert (by simp)]
  have htail : ∑ i ∈ Finset.Icc 2 a, evalDiffPos a n c k i 1 *
      ((-1 : ℂ) ^ (i - 1) * (Complex.log 1) ^ (i - 1) / ((i - 1).factorial : ℂ)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Complex.log_one, zero_pow (by have := (Finset.mem_Icc.mp hi).1; omega)]; simp
  simp only [Nat.reduceAdd]; rw [htail, add_zero, evalDiffPos_def]; simp

/-- Sum-of-coefficients form of `((clearedPolyPos a n c k i).map (Rat.castHom ℂ)).eval 1`. -/
theorem eval_clearedPolyPos_one_eq_sum (a n : ℕ) (c : ℕ → ℕ → ℚ) (k i : ℕ) :
    ((clearedPolyPos a n c k i).map (Rat.castHom ℂ)).eval 1 =
      ∑ j ∈ Finset.range (n + 1), ((clearedPolyPos a n c k i).coeff j : ℂ) := by
  have hdeg : ((clearedPolyPos a n c k i).map (Rat.castHom ℂ)).natDegree ≤ n :=
    Polynomial.natDegree_map_le.trans (natDegree_clearedPolyPos_le a n c k i)
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

end AnalyticBridge

/-! ### Linearity Coefficients `ϑ_{k, i, j, I, T}` -/

section Linearity

/-- Basis coefficient family supported at `(I, T)` with value `1`. -/
def basisCoeff (I T i' j' : ℕ) : ℚ := if i' = I ∧ j' = T then 1 else 0

/-- Definitional equation for `basisCoeff`. -/
theorem basisCoeff_def (I T i' j' : ℕ) :
    basisCoeff I T i' j' = if i' = I ∧ j' = T then 1 else 0 := by rfl

/-- The linearity coefficients `ϑ_{k, i, j, I, T} ∈ ℚ` expressing the `j`-th coefficient of the
cleared polynomial at `(k, i)` in terms of the initial coefficients `c_{I, T}`. -/
noncomputable def thetaCoeff (a n : ℕ) (α₀ α₁ : ℤ) (k i j I T : ℕ) : ℚ :=
  if i = 0 then (clearedPolyZero a n α₀ α₁ (basisCoeff I T) k).coeff j
  else (clearedPolyPos a n (basisCoeff I T) k i).coeff j

/-- Definitional equation for `thetaCoeff`. -/
theorem thetaCoeff_def (a n : ℕ) (α₀ α₁ : ℤ) (k i j I T : ℕ) :
    thetaCoeff a n α₀ α₁ k i j I T =
      if i = 0 then (clearedPolyZero a n α₀ α₁ (basisCoeff I T) k).coeff j
      else (clearedPolyPos a n (basisCoeff I T) k i).coeff j := by rfl

/-- For `i ≥ 1`, `thetaCoeff` equals `(clearedPolyPos a n (basisCoeff I T) k i).coeff j`. -/
theorem thetaCoeff_pos_eq (a n : ℕ) (α₀ α₁ : ℤ) (k : ℕ) {i : ℕ} (hi : 1 ≤ i) (j I T : ℕ) :
    thetaCoeff a n α₀ α₁ k i j I T = (clearedPolyPos a n (basisCoeff I T) k i).coeff j := by
  have hi0 : i ≠ 0 := by omega
  simp [thetaCoeff_def, hi0]

/-- For `i ≥ 1`, `thetaCoeff` is independent of `(α₀, α₁)`. -/
theorem thetaCoeff_pos_indep (a n : ℕ) (α₀ α₁ α₀' α₁' : ℤ) (k : ℕ) {i : ℕ} (hi : 1 ≤ i)
    (j I T : ℕ) :
    thetaCoeff a n α₀ α₁ k i j I T = thetaCoeff a n α₀' α₁' k i j I T := by
  rw [thetaCoeff_pos_eq a n α₀ α₁ k hi, thetaCoeff_pos_eq a n α₀' α₁' k hi]

/-- For `i = 0`, `thetaCoeff` equals `(clearedPolyZero a n α₀ α₁ (basisCoeff I T) k).coeff j`. -/
@[simp]
theorem thetaCoeff_zero_eq (a n : ℕ) (α₀ α₁ : ℤ) (k j I T : ℕ) :
    thetaCoeff a n α₀ α₁ k 0 j I T =
      (clearedPolyZero a n α₀ α₁ (basisCoeff I T) k).coeff j := by
  simp [thetaCoeff_def]

private lemma initPoly_linear_comb {ι : Type*} (S : Finset ι) (w : ι → ℚ) (f : ι → ℕ → ℕ → ℚ)
    (n i : ℕ) :
    initPoly n (fun i' j' ↦ ∑ x ∈ S, w x * f x i' j') i =
      ∑ x ∈ S, Polynomial.C (w x) * initPoly n (f x) i := by
  ext j; rw [coeff_initPoly, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, coeff_initPoly]
  split_ifs <;> simp

private lemma clearedPolyPos_linear_comb {ι : Type*} (S : Finset ι) (w : ι → ℚ)
    (f : ι → ℕ → ℕ → ℚ) (a n k i : ℕ) :
    clearedPolyPos a n (fun i' j' ↦ ∑ x ∈ S, w x * f x i' j') k i =
      ∑ x ∈ S, Polynomial.C (w x) * clearedPolyPos a n (f x) k i := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero =>
      by_cases h : 1 ≤ i ∧ i ≤ a
      · rw [clearedPolyPos_one _ _ _ h.1 h.2, initPoly_linear_comb]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [clearedPolyPos_one _ _ _ h.1 h.2]
      · simp [clearedPolyPos, h]
    | succ k =>
      by_cases h : 1 ≤ i ∧ i ≤ a
      · rw [clearedPolyPos_succ a n _ (by omega : 1 ≤ k + 1) h.1 h.2, ih i, ih (i + 1),
          map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [clearedPolyPos_succ a n (f x) (by omega : 1 ≤ k + 1) h.1 h.2,
          Polynomial.derivative_C_mul]
        ring
      · simp [clearedPolyPos, h]

private lemma clearedPolyZero_linear_comb {ι : Type*} (S : Finset ι) (w : ι → ℚ)
    (f : ι → ℕ → ℕ → ℚ) (a n : ℕ) (α₀ α₁ : ℤ) (k : ℕ) :
    clearedPolyZero a n α₀ α₁ (fun i' j' ↦ ∑ x ∈ S, w x * f x i' j') k =
      ∑ x ∈ S, Polynomial.C (w x) * clearedPolyZero a n α₀ α₁ (f x) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [clearedPolyZero_succ a n α₀ α₁ _ (by omega : 1 ≤ k + 1), ih,
        clearedPolyPos_linear_comb, map_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [clearedPolyZero_succ a n α₀ α₁ (f x) (by omega : 1 ≤ k + 1),
        Polynomial.derivative_C_mul]
      ring

/-- `clearedPolyPos a n c k i` depends on `c` only through `1 ≤ i' ≤ a` and `0 ≤ j' ≤ n`. -/
theorem clearedPolyPos_congr_on (a n : ℕ) (c₁ c₂ : ℕ → ℕ → ℚ)
    (hc : ∀ i' ∈ Finset.Icc 1 a, ∀ j' ∈ Finset.range (n + 1), c₁ i' j' = c₂ i' j') (k i : ℕ) :
    clearedPolyPos a n c₁ k i = clearedPolyPos a n c₂ k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero =>
      by_cases h : 1 ≤ i ∧ i ≤ a
      · rw [clearedPolyPos_one _ _ _ h.1 h.2, clearedPolyPos_one _ _ _ h.1 h.2]
        ext j; rw [coeff_initPoly, coeff_initPoly]
        split_ifs with hj
        · exact hc i (Finset.mem_Icc.mpr ⟨h.1, h.2⟩) j (Finset.mem_range.mpr (by omega))
        · rfl
      · simp [clearedPolyPos, h]
    | succ k =>
      by_cases h : 1 ≤ i ∧ i ≤ a
      · rw [clearedPolyPos_succ a n c₁ (by omega : 1 ≤ k + 1) h.1 h.2,
          clearedPolyPos_succ a n c₂ (by omega : 1 ≤ k + 1) h.1 h.2, ih i, ih (i + 1)]
      · simp [clearedPolyPos, h]

/-- `clearedPolyZero a n α₀ α₁ c k` depends on `c` only through `1 ≤ i' ≤ a` and `0 ≤ j' ≤ n`. -/
theorem clearedPolyZero_congr_on (a n : ℕ) (α₀ α₁ : ℤ) (c₁ c₂ : ℕ → ℕ → ℚ)
    (hc : ∀ i' ∈ Finset.Icc 1 a, ∀ j' ∈ Finset.range (n + 1), c₁ i' j' = c₂ i' j') (k : ℕ) :
    clearedPolyZero a n α₀ α₁ c₁ k = clearedPolyZero a n α₀ α₁ c₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [clearedPolyZero_succ a n α₀ α₁ c₁ (by omega : 1 ≤ k + 1),
        clearedPolyZero_succ a n α₀ α₁ c₂ (by omega : 1 ≤ k + 1), ih,
        clearedPolyPos_congr_on a n c₁ c₂ hc (k + 1) 1]

/-- Vanishing of `clearedPolyPos` when all initial coefficients are `0`. -/
@[simp]
theorem clearedPolyPos_zero_coeff (a n k i : ℕ) :
    clearedPolyPos a n (fun _ _ ↦ 0) k i = 0 := by
  simpa using clearedPolyPos_linear_comb (∅ : Finset Unit) (fun _ ↦ 0) (fun _ _ _ ↦ 0) a n k i

/-- Vanishing of `clearedPolyZero` when all initial coefficients are `0`. -/
@[simp]
theorem clearedPolyZero_zero_coeff (a n : ℕ) (α₀ α₁ : ℤ) (k : ℕ) :
    clearedPolyZero a n α₀ α₁ (fun _ _ ↦ 0) k = 0 := by
  simpa using
    clearedPolyZero_linear_comb (∅ : Finset Unit) (fun _ ↦ 0) (fun _ _ _ ↦ 0) a n α₀ α₁ k

/-- Vanishing of `thetaCoeff` when `(I, T)` lies outside `[1, a] × [0, n]`. -/
theorem thetaCoeff_eq_zero_of_out_init (a n : ℕ) (α₀ α₁ : ℤ) (k i j I T : ℕ)
    (hout : I = 0 ∨ a < I ∨ n < T) :
    thetaCoeff a n α₀ α₁ k i j I T = 0 := by
  have hc : ∀ i' ∈ Finset.Icc 1 a, ∀ j' ∈ Finset.range (n + 1),
      basisCoeff I T i' j' = 0 := by
    intro i' hi' j' hj'
    rw [Finset.mem_Icc] at hi'
    rw [Finset.mem_range] at hj'
    rw [basisCoeff_def, ite_eq_right_iff]
    rintro ⟨rfl, rfl⟩
    omega
  rw [thetaCoeff_def]
  split_ifs
  · rw [clearedPolyZero_congr_on a n α₀ α₁ _ (fun _ _ ↦ 0) hc k, clearedPolyZero_zero_coeff,
      Polynomial.coeff_zero]
  · rw [clearedPolyPos_congr_on a n _ (fun _ _ ↦ 0) hc k i, clearedPolyPos_zero_coeff,
      Polynomial.coeff_zero]

private lemma sum_basisCoeff_eq (a n : ℕ) (c : ℕ → ℕ → ℚ) {i' j' : ℕ}
    (hi' : i' ∈ Finset.Icc 1 a) (hj' : j' ∈ Finset.range (n + 1)) :
    c i' j' = ∑ p ∈ (Finset.Icc 1 a) ×ˢ (Finset.range (n + 1)),
      c p.1 p.2 * basisCoeff p.1 p.2 i' j' := by
  have hmem : (i', j') ∈ (Finset.Icc 1 a) ×ˢ (Finset.range (n + 1)) :=
    Finset.mem_product.mpr ⟨hi', hj'⟩
  have hsum : ∑ p ∈ (Finset.Icc 1 a) ×ˢ (Finset.range (n + 1)),
      c p.1 p.2 * basisCoeff p.1 p.2 i' j' =
      ∑ p ∈ (Finset.Icc 1 a) ×ˢ (Finset.range (n + 1)),
        if p = (i', j') then c i' j' else 0 := by
    refine Finset.sum_congr rfl fun ⟨I, T⟩ _ ↦ ?_
    rw [basisCoeff_def]
    by_cases h : i' = I ∧ j' = T
    · rcases h with ⟨rfl, rfl⟩; simp
    · have hne : (I, T) ≠ (i', j') := fun heq ↦
        h ⟨(Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2.symm⟩
      simp [h, hne]
  rw [hsum, Finset.sum_ite_eq']
  simp [hmem]

/-- Linearity decomposition of `(clearedPolyPos a n c k i).coeff j` for `i ≥ 1` in terms of
`thetaCoeff` and the initial coefficients `c`. -/
theorem clearedPolyPos_coeff_eq_sum_thetaCoeff (a n : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℚ)
    (k : ℕ) {i : ℕ} (hi : 1 ≤ i) (j : ℕ) :
    (clearedPolyPos a n c k i).coeff j =
      ∑ I ∈ Finset.Icc 1 a, ∑ T ∈ Finset.range (n + 1),
        thetaCoeff a n α₀ α₁ k i j I T * c I T := by
  rw [clearedPolyPos_congr_on a n c _ (fun _ hi' _ hj' ↦ sum_basisCoeff_eq a n c hi' hj') k i,
    clearedPolyPos_linear_comb, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Finset.sum_product]
  refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun T _ ↦ ?_
  rw [thetaCoeff_pos_eq a n α₀ α₁ k hi, mul_comm]

/-- Linearity decomposition of `(clearedPolyZero a n α₀ α₁ c k).coeff j` in terms of `thetaCoeff`
at `i = 0` and the initial coefficients `c`. -/
theorem clearedPolyZero_coeff_eq_sum_thetaCoeff (a n : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℚ)
    (k j : ℕ) :
    (clearedPolyZero a n α₀ α₁ c k).coeff j =
      ∑ I ∈ Finset.Icc 1 a, ∑ T ∈ Finset.range (n + 1),
        thetaCoeff a n α₀ α₁ k 0 j I T * c I T := by
  rw [clearedPolyZero_congr_on a n α₀ α₁ c _
    (fun _ hi' _ hj' ↦ sum_basisCoeff_eq a n c hi' hj') k,
    clearedPolyZero_linear_comb, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Finset.sum_product]
  refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun T _ ↦ ?_
  rw [thetaCoeff_zero_eq, mul_comm]

end Linearity

end Papers.arxiv_2109_10136
