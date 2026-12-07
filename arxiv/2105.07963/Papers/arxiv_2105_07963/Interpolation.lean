module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephan Mohr, Yuji Nakatsukasa, Carolina
   Urzúa-Torres, "Full operator preconditioning and the accuracy of solving linear systems",
   arXiv:2105.07963v1, https://arxiv.org/abs/2105.07963v1, DOI:
   https://doi.org/10.1093/imanum/drad104. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.IntervalEmbedding
public import PaperLib.NumericalAnalysis.Approximation.ChebyshevCollocation

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Polynomial Interpolation as Full Operator Preconditioning (Section 3)

Formalization of Section 3 of Mohr, Nakatsukasa, and Urzúa-Torres,
*Full operator preconditioning and the accuracy of solving linear systems*
(`arXiv:2105.07963v1`, `main_plain.tex`, lines 701–977):

1. **Interpolation matrix & basis-change FOP (Sec. 3.1–3.2, eqs. `(3.1)`–`(3.4)`)**:
   `interpMatrix`, `interpMatrix_mulVec_apply`, the right-preconditioning basis-change law
   `interpMatrix_eq_mul_of_linearComb`, specializations to monomial Vandermonde
   `Matrix.vandermonde` and Chebyshev Vandermonde `Polynomial.Chebyshev.chebyshevVandermonde`,
   the upper-triangular Chebyshev-to-monomial change-of-basis matrix `chebyshevToMonomialMatrix`
   with factorization `V_n = M_n * C_n`, exponential norm/conditioning lower bounds
   `2 ^ (n - 2) ≤ ‖C_n‖` and `2 ^ (n - 2) ≤ κ₂(C_n)` (`n ≥ 2`), and bridges to
   `ChebyshevCollocation` (`κ₂(V_n) = √2` for `n ≥ 2`, `1` for `n = 1`, explicit DCT inverse,
   stability bounds).
2. **Exponential lower bound for monomial Vandermonde on `[-1, 1]` (Sec. 3, lines 748–752)**:
   `pow_sub_two_le_l2CondNumber_vandermonde` proves that for every `n ≥ 2` and every injective
   node family in `[-1, 1]`, `Matrix.vandermonde nodes` is nonsingular with
   `2 ^ (n - 2) ≤ (Matrix.vandermonde nodes).l2CondNumber`, yielding an exponential-vs-constant
   separation against `chebyshevVandermonde n` on the Chebyshev zeros `Polynomial.chebyshevTZero n`.
3. **Sobolev `H¹(-1, 1)` point-evaluation & repaired matrix norm bounds (Sec. 3.3,
   eqs. `(3.5)`–`(3.6)`)**:
   `diracFunctionalIoo` via `ContinuousMap.evalCLM` and `TauCeti.W1p.intervalRepresentativeL`
   with explicit dual norm bound `‖δ_x‖ ≤ √(3 / 2)`, repaired interpolation matrix bounds
   `‖L‖ ≤ √n * √(3 / 2) * √(∑ k, ‖φ k‖ ^ 2)` and `‖L‖ ≤ n * √(3 / 2) * max_k ‖φ k‖`, and the
   bounded-entry estimate `‖L‖ ≤ n * M` specializing to `‖Matrix.vandermonde nodes‖ ≤ n` on
   `[-1, 1]`.
4. **Section 3 Errata Counterexamples**:
   `erratum_chebpts_formula_refutation` (refuting eq. `(3.3)`'s missing `π`, wrong `2(n + 1)`
   denominator, and `n = 1` claim) and `erratum_interp_norm_bound_missing_n` (refuting line 950's
   missing factor of `n`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2105_07963`:
* `interpMatrix`, `interpMatrix_def`, `interpMatrix_apply`, `interpMatrix_mulVec_apply`,
  `interpMatrix_eq_mul_of_linearComb`, `interpMatrix_monomial_eq_vandermonde`,
  `isUnit_interpMatrix_of_linearComb`.
* `interpMatrix_chebyshevT_eq_chebyshevVandermonde`, `chebyshevToMonomialMatrix`,
  `chebyshevToMonomialMatrix_def`, `chebyshevToMonomialMatrix_apply`,
  `chebyshevToMonomialMatrix_eq_zero_of_lt`, `chebyshevToMonomialMatrix_diag`,
  `chebyshevToMonomialMatrix_diag_of_pos`, `interpMatrix_chebyshevT_eq_vandermonde_mul`,
  `chebyshevVandermonde_eq_vandermonde_mul_chebyshevToMonomialMatrix`,
  `isUnit_chebyshevToMonomialMatrix`, `pow_sub_two_le_l2_opNorm_chebyshevToMonomialMatrix`,
  `pow_sub_two_le_l2CondNumber_chebyshevToMonomialMatrix`,
  `l2CondNumber_interpMatrix_chebyshevT_one`, `l2CondNumber_interpMatrix_chebyshevT`,
  `inv_interpMatrix_chebyshevT_eq`, `div_norm_sub_interpMatrix_chebyshevT_sandwich`.
* `abs_entry_le_l2_opNorm`, `sqrt_le_l2_opNorm_vandermonde`,
  `pow_sub_two_le_l2CondNumber_vandermonde`,
  `pow_sub_two_le_l2CondNumber_vandermonde_chebyshevTZero`.
* `diracFunctionalIoo`, `diracFunctionalIoo_def`, `diracFunctionalIoo_apply`,
  `diracFunctionalIoo_const`, `abs_diracFunctionalIoo_le`, `norm_diracFunctionalIoo_le`,
  `l2_opNorm_le_sqrt_card_mul_sqrt_sum_sq`, `l2_opNorm_le_nat_mul_of_abs_le`,
  `l2_opNorm_vandermonde_le`, `l2_opNorm_diracMatrix_le_sqrt_sum_sq`,
  `l2_opNorm_diracMatrix_le_nat_mul_sup`.
* `erratum_chebpts_formula_refutation`, `erratum_interp_norm_bound_missing_n`.

## Source correspondence

Anchored to `main_plain.tex`, Section 3
(``):
* Lines 704–743, 780–816 (`eq:interpolation-condition`, `eq:polynomial-interpolation-linear`,
  `eq:polynomial-interpolation-discretized`): `interpMatrix`, `interpMatrix_mulVec_apply`,
  `isUnit_interpMatrix_of_linearComb`.
* Lines 744–776, 818–907 (`eq:chebpts`): `interpMatrix_eq_mul_of_linearComb`,
  `interpMatrix_monomial_eq_vandermonde`, `interpMatrix_chebyshevT_eq_chebyshevVandermonde`,
  `chebyshevToMonomialMatrix`,
  `chebyshevVandermonde_eq_vandermonde_mul_chebyshevToMonomialMatrix`,
  `pow_sub_two_le_l2_opNorm_chebyshevToMonomialMatrix`,
  `pow_sub_two_le_l2CondNumber_chebyshevToMonomialMatrix`,
  `pow_sub_two_le_l2CondNumber_vandermonde`,
  `pow_sub_two_le_l2CondNumber_vandermonde_chebyshevTZero`, plus `ChebyshevCollocation` bridges.
* Lines 910–976 (`eq:bound-beta`, `eq:delta-distributions-continuous`): `diracFunctionalIoo`,
  `norm_diracFunctionalIoo_le`, `l2_opNorm_diracMatrix_le_sqrt_sum_sq`,
  `l2_opNorm_diracMatrix_le_nat_mul_sup`, `l2_opNorm_le_nat_mul_of_abs_le`,
  `l2_opNorm_vandermonde_le`.

## Formalization Notes

* Line 766 (`eq:chebpts`) writes $\cos((2j - 1) / (2(n + 1)))$ (missing factor of $\pi$ and wrong
  denominator $2(n + 1)$ instead of $2n$), and line 771 claims $\kappa(\mathbf{L}_T(n)) = \sqrt{2}$
  for all $n \in \mathbb{N}$ (false at $n = 1$, where $\kappa_2 = 1$). Refuted by
  `erratum_chebpts_formula_refutation`.
* Line 950 omits a factor of $n$ (or $\sqrt{n}$ in the $\ell^2$ form) in the Sobolev bound on
  $\|\mathbf{L}_\phi\|_2$ in terms of $\max_{1 \le l \le n} \|\phi_l\|_{H^1(-1, 1)}$. Refuted by
  `erratum_interp_norm_bound_missing_n` and repaired by
  `l2_opNorm_diracMatrix_le_sqrt_sum_sq` and `l2_opNorm_diracMatrix_le_nat_mul_sup`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2105_07963

private lemma norm_withLp_single_one {κ : Type*} [Fintype κ] [DecidableEq κ] (k : κ) :
    ‖(WithLp.toLp 2 (Pi.single k (1 : ℝ)) : EuclideanSpace ℝ κ)‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : (∑ i : κ, ‖(WithLp.toLp 2 (Pi.single k (1 : ℝ)) : EuclideanSpace ℝ κ) i‖ ^ 2) =
      1 := by
    rw [Fintype.sum_eq_single k (fun i hi ↦ by simp [Pi.single_eq_of_ne hi])]
    simp
  rw [hsum, Real.sqrt_one]

private lemma norm_withLp_all_ones (n : ℕ) :
    ‖(WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)) : EuclideanSpace ℝ (Fin n))‖ = Real.sqrt n := by
  rw [EuclideanSpace.norm_eq]
  simp

private lemma norm_toLp_mulVec_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    ‖(WithLp.toLp 2 (A *ᵥ x) : EuclideanSpace ℝ (Fin m))‖ ≤
      ‖A‖ * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ :=
  A.l2_opNorm_mulVec (WithLp.toLp 2 x)

/-! ### 1. Interpolation Matrix and Basis-Change FOP -/

section InterpMatrix

open Polynomial

/-- The polynomial interpolation matrix `(L_φ)_{j, k} = (φ k).eval (nodes j)` evaluating a
polynomial family `φ : κ → R[X]` at interpolation nodes `nodes : ι → R`. -/
def interpMatrix {R : Type*} [Semiring R] {ι κ : Type*} (φ : κ → R[X]) (nodes : ι → R) :
    Matrix ι κ R :=
  Matrix.of fun j k ↦ (φ k).eval (nodes j)

/-- Definitional expansion of `Matrix.interpMatrix`. -/
theorem interpMatrix_def {R : Type*} [Semiring R] {ι κ : Type*} (φ : κ → R[X]) (nodes : ι → R) :
    interpMatrix φ nodes = Matrix.of fun j k ↦ (φ k).eval (nodes j) :=
  rfl

/-- Entrywise evaluation formula for `Matrix.interpMatrix`. -/
@[simp, grind =]
theorem interpMatrix_apply {R : Type*} [Semiring R] {ι κ : Type*} (φ : κ → R[X]) (nodes : ι → R)
    (j : ι) (k : κ) :
    interpMatrix φ nodes j k = (φ k).eval (nodes j) :=
  rfl

/-- Action of `Matrix.interpMatrix φ nodes` on a coefficient vector `c : κ → R`: row `j`
evaluates the synthesized polynomial `∑ k, c k • φ k` at `nodes j`. -/
theorem interpMatrix_mulVec_apply {R : Type*} [CommSemiring R] {ι κ : Type*} [Fintype κ]
    (φ : κ → R[X]) (nodes : ι → R) (c : κ → R) (j : ι) :
    (interpMatrix φ nodes *ᵥ c) j = (∑ k : κ, c k • φ k).eval (nodes j) := by
  simp only [Matrix.mulVec, dotProduct, interpMatrix_apply, eval_finsetSum, eval_smul,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- **FOP basis-change identity**: if `Φ k = ∑ i, Rmat i k • φ i`, then the interpolation matrix
in the `Φ` basis satisfies `interpMatrix Φ nodes = interpMatrix φ nodes * Rmat`. -/
theorem interpMatrix_eq_mul_of_linearComb {R : Type*} [CommSemiring R] {ι μ κ : Type*}
    [Fintype μ] (φ : μ → R[X]) (Φ : κ → R[X]) (nodes : ι → R) (Rmat : Matrix μ κ R)
    (hΦ : ∀ k, Φ k = ∑ i : μ, Rmat i k • φ i) :
    interpMatrix Φ nodes = interpMatrix φ nodes * Rmat := by
  ext j k
  simp only [interpMatrix_apply, hΦ k, eval_finsetSum, eval_smul, smul_eq_mul, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Specialization of `Matrix.interpMatrix` to the monomial basis `X ^ k`: it coincides with
`Matrix.vandermonde nodes`. -/
theorem interpMatrix_monomial_eq_vandermonde {R : Type*} [CommRing R] {n : ℕ}
    (nodes : Fin n → R) :
    interpMatrix (fun k : Fin n ↦ (X : R[X]) ^ (k : ℕ)) nodes = Matrix.vandermonde nodes := by
  ext j k
  simp [interpMatrix_apply, Matrix.vandermonde_apply]

/-- Nonsingularity of `Matrix.interpMatrix Φ nodes` over a field `K` when `nodes` is injective
and `Φ` is obtained from the monomial basis via an invertible transformation matrix `Rmat`. -/
theorem isUnit_interpMatrix_of_linearComb {K : Type*} [Field K] {n : ℕ} (Φ : Fin n → K[X])
    (nodes : Fin n → K) (hinj : Function.Injective nodes) (Rmat : Matrix (Fin n) (Fin n) K)
    (hR : IsUnit Rmat) (hΦ : ∀ k, Φ k = ∑ i : Fin n, Rmat i k • (X : K[X]) ^ (i : ℕ)) :
    IsUnit (interpMatrix Φ nodes) := by
  rw [interpMatrix_eq_mul_of_linearComb (fun i : Fin n ↦ (X : K[X]) ^ (i : ℕ)) Φ nodes Rmat hΦ,
    interpMatrix_monomial_eq_vandermonde]
  have hV : IsUnit (Matrix.vandermonde nodes) :=
    (Matrix.vandermonde nodes).isUnit_iff_isUnit_det.mpr
      (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hinj))
  exact hV.mul hR

/-- Every entry of a real matrix `A : Matrix ι κ ℝ` is bounded in absolute value by the Euclidean
`ℓ₂` operator norm `‖A‖`. -/
theorem abs_entry_le_l2_opNorm {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (i : ι) (k : κ) : |A i k| ≤ ‖A‖ := by
  let e : EuclideanSpace ℝ κ := WithLp.toLp 2 (Pi.single k (1 : ℝ))
  have he : ‖e‖ = 1 := norm_withLp_single_one k
  have hmulVec : (A *ᵥ e.ofLp) i = A i k := by simp [e]
  have hcomp : |A i k| ≤ ‖(EuclideanSpace.equiv ι ℝ).symm (A *ᵥ e.ofLp)‖ := by
    rw [← hmulVec]
    have hle := PiLp.norm_apply_le ((EuclideanSpace.equiv ι ℝ).symm (A *ᵥ e.ofLp)) i
    simpa [Real.norm_eq_abs] using hle
  have hop := A.l2_opNorm_mulVec e
  rw [he, mul_one] at hop
  exact hcomp.trans hop

end InterpMatrix

section ChebyshevVandermonde

open Polynomial Polynomial.Chebyshev

/-- Specialization of `interpMatrix` to the Chebyshev basis `T ℝ k` at the Chebyshev–Gauss
zeros `Polynomial.chebyshevTZero n`: it coincides with `chebyshevVandermonde n`. -/
theorem interpMatrix_chebyshevT_eq_chebyshevVandermonde (n : ℕ) :
    interpMatrix (fun k : Fin n ↦ T ℝ (k : ℕ)) (chebyshevTZero n) =
      chebyshevVandermonde n := by
  ext j k
  simp [interpMatrix_apply, chebyshevVandermonde_apply]

/-- The upper-triangular Chebyshev-to-monomial change-of-basis matrix `C_n` (`Cᵀ` in the paper):
entry `(i, k)` is the `i`-th monomial coefficient `(T ℝ k).coeff i` of `T_k`. -/
noncomputable def chebyshevToMonomialMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k : Fin n ↦ (T ℝ (k : ℕ)).coeff (i : ℕ)

/-- Definitional expansion of `Polynomial.Chebyshev.chebyshevToMonomialMatrix`. -/
theorem chebyshevToMonomialMatrix_def (n : ℕ) :
    chebyshevToMonomialMatrix n = Matrix.of fun i k : Fin n ↦ (T ℝ (k : ℕ)).coeff (i : ℕ) :=
  rfl

/-- Entrywise formula for `Polynomial.Chebyshev.chebyshevToMonomialMatrix`. -/
@[simp, grind =]
theorem chebyshevToMonomialMatrix_apply (n : ℕ) (i k : Fin n) :
    chebyshevToMonomialMatrix n i k = (T ℝ (k : ℕ)).coeff (i : ℕ) :=
  rfl

/-- `chebyshevToMonomialMatrix n` is upper-triangular: entries below the main diagonal (`k < i`)
vanish. -/
theorem chebyshevToMonomialMatrix_eq_zero_of_lt {n : ℕ} {i k : Fin n} (hki : k < i) :
    chebyshevToMonomialMatrix n i k = 0 := by
  rw [chebyshevToMonomialMatrix_apply]
  refine coeff_eq_zero_of_natDegree_lt ?_
  have hdeg : (T ℝ (k : ℕ)).natDegree = (k : ℕ) := by simp
  rw [hdeg]
  exact hki

/-- Diagonal entry `(k, k)` of `chebyshevToMonomialMatrix n` equals `1` at `k = 0` and
`2 ^ ((k : ℕ) - 1)` for `1 ≤ (k : ℕ)`. -/
theorem chebyshevToMonomialMatrix_diag (n : ℕ) (k : Fin n) :
    chebyshevToMonomialMatrix n k k = if (k : ℕ) = 0 then 1 else (2 : ℝ) ^ ((k : ℕ) - 1) := by
  by_cases hk0 : (k : ℕ) = 0
  · simp [hk0, chebyshevToMonomialMatrix_apply]
  · have hnat : (T ℝ (k : ℕ)).natDegree = (k : ℕ) := by simp
    have hsub : ((k : ℕ) : ℤ).natAbs - 1 = (k : ℕ) - 1 := by simp
    rw [chebyshevToMonomialMatrix_apply]
    nth_rw 2 [← hnat]
    rw [coeff_natDegree, leadingCoeff_T, hsub, ite_eq_right_iff.mpr fun h ↦ False.elim (hk0 h)]

/-- Diagonal entry `(k, k)` of `chebyshevToMonomialMatrix n` for `1 ≤ (k : ℕ)` equals
`2 ^ ((k : ℕ) - 1)`. -/
theorem chebyshevToMonomialMatrix_diag_of_pos {n : ℕ} {k : Fin n} (hk : 1 ≤ (k : ℕ)) :
    chebyshevToMonomialMatrix n k k = (2 : ℝ) ^ ((k : ℕ) - 1) := by
  rw [chebyshevToMonomialMatrix_diag, ite_eq_right_iff.mpr fun h ↦ False.elim (by omega)]

/-- The `0`-th column of `chebyshevToMonomialMatrix n` (`1 ≤ n`) is the standard basis vector
`e_0`. -/
theorem chebyshevToMonomialMatrix_col_zero {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    chebyshevToMonomialMatrix n i ⟨0, hn⟩ = if i = ⟨0, hn⟩ then 1 else 0 := by
  rw [chebyshevToMonomialMatrix_apply, show ((⟨0, hn⟩ : Fin n) : ℕ) = 0 from rfl,
    Nat.cast_zero, T_zero, coeff_one]
  by_cases hi0 : i = ⟨0, hn⟩
  · subst hi0; simp
  · have hval : (i : ℕ) ≠ 0 := fun h ↦ hi0 (Fin.ext h)
    simp [hi0, hval]

/-- For ANY node family `nodes : Fin n → ℝ`, the Chebyshev evaluation matrix factors as
`Matrix.vandermonde nodes * chebyshevToMonomialMatrix n`. -/
theorem interpMatrix_chebyshevT_eq_vandermonde_mul (n : ℕ) (nodes : Fin n → ℝ) :
    interpMatrix (fun k : Fin n ↦ T ℝ (k : ℕ)) nodes =
      Matrix.vandermonde nodes * chebyshevToMonomialMatrix n := by
  have hdeg : ∀ k : Fin n, (T ℝ (k : ℕ)).natDegree ≤ (k : ℕ) := fun k ↦ by simp
  simpa only [interpMatrix_def, chebyshevToMonomialMatrix_def] using
    Matrix.eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials nodes
      (fun k : Fin n ↦ T ℝ (k : ℕ)) hdeg

/-- **Right-preconditioning factorization at Chebyshev zeros**:
`chebyshevVandermonde n = Matrix.vandermonde (chebyshevTZero n) * chebyshevToMonomialMatrix n`. -/
theorem chebyshevVandermonde_eq_vandermonde_mul_chebyshevToMonomialMatrix (n : ℕ) :
    chebyshevVandermonde n =
      Matrix.vandermonde (chebyshevTZero n) * chebyshevToMonomialMatrix n := by
  rw [← interpMatrix_chebyshevT_eq_chebyshevVandermonde]
  exact interpMatrix_chebyshevT_eq_vandermonde_mul n (chebyshevTZero n)

/-- `chebyshevToMonomialMatrix n` is nonsingular (`IsUnit`) for every `n : ℕ`. -/
theorem isUnit_chebyshevToMonomialMatrix (n : ℕ) : IsUnit (chebyshevToMonomialMatrix n) := by
  have hunit := isUnit_chebyshevVandermonde n
  rw [chebyshevVandermonde_eq_vandermonde_mul_chebyshevToMonomialMatrix] at hunit
  have hdet : IsUnit
      ((Matrix.vandermonde (chebyshevTZero n)).det * (chebyshevToMonomialMatrix n).det) := by
    rw [← Matrix.det_mul]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hunit
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_right hdet)

/-- **Exponential norm growth of the Chebyshev-to-monomial transformation**:
for every `n ≥ 2`, `2 ^ (n - 2) ≤ ‖chebyshevToMonomialMatrix n‖`. -/
theorem pow_sub_two_le_l2_opNorm_chebyshevToMonomialMatrix {n : ℕ} (hn : 2 ≤ n) :
    (2 : ℝ) ^ (n - 2) ≤ ‖chebyshevToMonomialMatrix n‖ := by
  let kLast : Fin n := ⟨n - 1, by omega⟩
  have hkLast : 1 ≤ (kLast : ℕ) := by dsimp [kLast]; omega
  have hdiag := chebyshevToMonomialMatrix_diag_of_pos hkLast
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (n - 2) := by positivity
  have hle := abs_entry_le_l2_opNorm (chebyshevToMonomialMatrix n) kLast kLast
  rw [hdiag, show (kLast : ℕ) - 1 = n - 2 by dsimp [kLast]; omega, abs_of_nonneg hpos] at hle
  exact hle

/-- For `n ≥ 1`, the inverse Chebyshev-to-monomial matrix satisfies
`1 ≤ ‖(chebyshevToMonomialMatrix n)⁻¹‖`. -/
theorem one_le_l2_opNorm_inv_chebyshevToMonomialMatrix {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ ‖(chebyshevToMonomialMatrix n)⁻¹‖ := by
  let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have he0 : ‖e0‖ = 1 := by simp [e0, EuclideanSpace.single, PiLp.norm_single]
  have he0_ofLp : e0.ofLp = Pi.single ⟨0, hn⟩ (1 : ℝ) := PiLp.ofLp_single 2 _ _
  have hC : chebyshevToMonomialMatrix n *ᵥ e0.ofLp = e0.ofLp := by
    ext i
    rw [he0_ofLp, Matrix.mulVec_single_one, Matrix.col_apply,
      chebyshevToMonomialMatrix_col_zero hn i, Pi.single_apply]
  have hdet : IsUnit (chebyshevToMonomialMatrix n).det :=
    ((chebyshevToMonomialMatrix n).isUnit_iff_isUnit_det).mp (isUnit_chebyshevToMonomialMatrix n)
  have hCinv : (chebyshevToMonomialMatrix n)⁻¹ *ᵥ e0.ofLp = e0.ofLp := by
    conv_lhs => rw [← hC, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hop := (chebyshevToMonomialMatrix n)⁻¹.l2_opNorm_mulVec e0
  have heq : (EuclideanSpace.equiv (Fin n) ℝ).symm ((chebyshevToMonomialMatrix n)⁻¹ *ᵥ e0.ofLp) =
      e0 := by
    rw [hCinv]
    rfl
  rw [heq, he0, mul_one] at hop
  exact hop

/-- **Exponential ill-conditioning of `chebyshevToMonomialMatrix n`**:
for every `n ≥ 2`, `2 ^ (n - 2) ≤ (chebyshevToMonomialMatrix n).l2CondNumber`. -/
theorem pow_sub_two_le_l2CondNumber_chebyshevToMonomialMatrix {n : ℕ} (hn : 2 ≤ n) :
    (2 : ℝ) ^ (n - 2) ≤ (chebyshevToMonomialMatrix n).l2CondNumber := by
  rw [Matrix.l2CondNumber_def]
  have hnorm := pow_sub_two_le_l2_opNorm_chebyshevToMonomialMatrix hn
  have hinv := one_le_l2_opNorm_inv_chebyshevToMonomialMatrix (by omega : 1 ≤ n)
  calc
    (2 : ℝ) ^ (n - 2) = (2 : ℝ) ^ (n - 2) * 1 := (mul_one _).symm
    _ ≤ ‖chebyshevToMonomialMatrix n‖ * ‖(chebyshevToMonomialMatrix n)⁻¹‖ :=
      mul_le_mul hnorm hinv zero_le_one (norm_nonneg _)

/-- Bridge to `ChebyshevCollocation`: at `n = 1`, the Chebyshev interpolation matrix has
condition number `1`. -/
theorem l2CondNumber_interpMatrix_chebyshevT_one :
    (interpMatrix (fun k : Fin 1 ↦ T ℝ (k : ℕ)) (chebyshevTZero 1)).l2CondNumber = 1 := by
  rw [interpMatrix_chebyshevT_eq_chebyshevVandermonde, l2CondNumber_chebyshevVandermonde_one]

/-- Bridge to `ChebyshevCollocation`: for every `n ≥ 2`, the Chebyshev interpolation matrix has
dimension-independent spectral condition number `√2`. -/
theorem l2CondNumber_interpMatrix_chebyshevT {n : ℕ} (hn : 2 ≤ n) :
    (interpMatrix (fun k : Fin n ↦ T ℝ (k : ℕ)) (chebyshevTZero n)).l2CondNumber =
      Real.sqrt 2 := by
  rw [interpMatrix_chebyshevT_eq_chebyshevVandermonde, l2CondNumber_chebyshevVandermonde hn]

/-- Bridge to `ChebyshevCollocation`: explicit DCT inverse of the Chebyshev interpolation
matrix. -/
theorem inv_interpMatrix_chebyshevT_eq (n : ℕ) :
    (interpMatrix (fun k : Fin n ↦ T ℝ (k : ℕ)) (chebyshevTZero n))⁻¹ =
      Matrix.diagonal (fun k : Fin n ↦ if (k : ℕ) = 0 then (n : ℝ)⁻¹ else 2 / (n : ℝ)) *
        (interpMatrix (fun k : Fin n ↦ T ℝ (k : ℕ)) (chebyshevTZero n))ᵀ := by
  rw [interpMatrix_chebyshevT_eq_chebyshevVandermonde, inv_chebyshevVandermonde_eq]

/-- Bridge to `ChebyshevCollocation`: two-sided relative residual–error conditioning sandwich for
the Chebyshev interpolation matrix (`n ≥ 2`). -/
theorem div_norm_sub_interpMatrix_chebyshevT_sandwich {n : ℕ} (hn : 2 ≤ n)
    {c y : EuclideanSpace ℝ (Fin n)}
    (hc : (interpMatrix (fun k : Fin n ↦ T ℝ (k : ℕ)) (chebyshevTZero n)).toEuclideanLin c
      = y)
    (hy : y ≠ 0) (c_hat : EuclideanSpace ℝ (Fin n)) :
    (Real.sqrt 2)⁻¹ *
        (‖y - (interpMatrix (fun k : Fin n ↦ T ℝ (k : ℕ))
          (chebyshevTZero n)).toEuclideanLin c_hat‖ / ‖y‖) ≤
        ‖c - c_hat‖ / ‖c‖ ∧
      ‖c - c_hat‖ / ‖c‖ ≤
        Real.sqrt 2 *
          (‖y - (interpMatrix (fun k : Fin n ↦ T ℝ (k : ℕ))
            (chebyshevTZero n)).toEuclideanLin c_hat‖ / ‖y‖) := by
  rw [interpMatrix_chebyshevT_eq_chebyshevVandermonde] at hc ⊢
  exact div_norm_sub_chebyshevVandermonde_sandwich hn hc hy c_hat

end ChebyshevVandermonde

/-! ### 2. Exponential Lower Bound for Monomial Vandermonde on `[-1, 1]` -/

section MonomialVandermonde

open Polynomial Polynomial.Chebyshev

/-- For `1 ≤ n` and any node family `nodes : Fin n → ℝ`, the monomial Vandermonde matrix
satisfies `√n ≤ ‖Matrix.vandermonde nodes‖`. -/
theorem sqrt_le_l2_opNorm_vandermonde {n : ℕ} (hn : 1 ≤ n) (nodes : Fin n → ℝ) :
    Real.sqrt n ≤ ‖Matrix.vandermonde nodes‖ := by
  let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have he0 : ‖e0‖ = 1 := by simp [e0, EuclideanSpace.single, PiLp.norm_single]
  have he0_ofLp : e0.ofLp = Pi.single ⟨0, hn⟩ (1 : ℝ) := PiLp.ofLp_single 2 _ _
  have hM : Matrix.vandermonde nodes *ᵥ e0.ofLp = fun _ ↦ 1 := by
    ext j
    simp [he0_ofLp]
  have hop := (Matrix.vandermonde nodes).l2_opNorm_mulVec e0
  have heq : (EuclideanSpace.equiv (Fin n) ℝ).symm (Matrix.vandermonde nodes *ᵥ e0.ofLp) =
      WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)) := by
    rw [hM]
    rfl
  rw [heq, norm_withLp_all_ones, he0, mul_one] at hop
  exact hop

/-- **Exponential lower bound for monomial Vandermonde on `[-1, 1]`**: for every `n ≥ 2` and
every injective node family `nodes : Fin n → ℝ` with `nodes j ∈ [-1, 1]`,
`Matrix.vandermonde nodes` is nonsingular and satisfies
`2 ^ (n - 2) ≤ (Matrix.vandermonde nodes).l2CondNumber`. -/
theorem pow_sub_two_le_l2CondNumber_vandermonde {n : ℕ} (hn : 2 ≤ n) {nodes : Fin n → ℝ}
    (hinj : Function.Injective nodes) (hnodes : ∀ j, nodes j ∈ Set.Icc (-1 : ℝ) 1) :
    IsUnit (Matrix.vandermonde nodes) ∧
      (2 : ℝ) ^ (n - 2) ≤ (Matrix.vandermonde nodes).l2CondNumber := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.vandermonde nodes
  have hdet : M.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hinj
  have hunit : IsUnit M := M.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet)
  have hn1 : 1 ≤ n := by omega
  have hnorm_M : Real.sqrt n ≤ ‖M‖ := sqrt_le_l2_opNorm_vandermonde hn1 nodes
  let c : Fin n → ℝ := fun k ↦ (T ℝ (n - 1 : ℕ)).coeff (k : ℕ)
  let y : Fin n → ℝ := M *ᵥ c
  have hy_eval : ∀ j : Fin n, y j = (T ℝ (n - 1 : ℕ)).eval (nodes j) := fun j ↦ by
    have hdeg : (T ℝ (n - 1 : ℕ)).natDegree < n := by simp; omega
    simp only [y, M, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, c]
    rw [eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hy_le : ∀ j : Fin n, |y j| ≤ 1 := fun j ↦ by
    rw [hy_eval j]
    exact abs_eval_T_real_le_one (n - 1 : ℕ) (abs_le.mpr (hnodes j))
  have hy_norm : ‖WithLp.toLp 2 y‖ ≤ Real.sqrt n := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    calc
      ∑ j : Fin n, ‖y j‖ ^ 2 ≤ ∑ _j : Fin n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]
        nlinarith [abs_le.mp (hy_le j)]
      _ = n := by simp
  have hMinv_y : M⁻¹ *ᵥ y = c := by
    rw [show y = M *ᵥ c from rfl, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  let kLast : Fin n := ⟨n - 1, by omega⟩
  have hc_last : c kLast = (2 : ℝ) ^ (n - 2) := by
    have h1 : 1 ≤ n - 1 := by omega
    have hdiag := chebyshevToMonomialMatrix_diag_of_pos (n := n) (k := kLast) h1
    simpa [chebyshevToMonomialMatrix_apply, kLast, c, show n - 1 - 1 = n - 2 by omega] using hdiag
  have hc_norm : (2 : ℝ) ^ (n - 2) ≤ ‖WithLp.toLp 2 c‖ := by
    have hcomp := PiLp.norm_apply_le (WithLp.toLp 2 c) kLast
    rw [WithLp.ofLp_toLp, hc_last, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hcomp
    exact hcomp
  have hop_inv : (2 : ℝ) ^ (n - 2) ≤ ‖M⁻¹‖ * Real.sqrt n := by
    have hop := norm_toLp_mulVec_le M⁻¹ y
    rw [hMinv_y] at hop
    exact hc_norm.trans (hop.trans (mul_le_mul_of_nonneg_left hy_norm (norm_nonneg _)))
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  have hcond_mul : (2 : ℝ) ^ (n - 2) * Real.sqrt n ≤ M.l2CondNumber * Real.sqrt n := by
    rw [M.l2CondNumber_def]
    calc
      (2 : ℝ) ^ (n - 2) * Real.sqrt n
        ≤ (‖M⁻¹‖ * Real.sqrt n) * Real.sqrt n := mul_le_mul_of_nonneg_right hop_inv hsqrt_pos.le
      _ ≤ (‖M⁻¹‖ * ‖M‖) * Real.sqrt n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm_M (norm_nonneg _))
            hsqrt_pos.le
      _ = ‖M‖ * ‖M⁻¹‖ * Real.sqrt n := by ring
  exact ⟨hunit, le_of_mul_le_mul_right hcond_mul hsqrt_pos⟩

end MonomialVandermonde

section ChebyshevSeparation

open Polynomial Polynomial.Chebyshev

/-- **Universal same-grid separation on `chebyshevTZero n`**: for every `n ≥ 2`,
`Matrix.vandermonde (chebyshevTZero n)` is nonsingular with condition number at least
`2 ^ (n - 2)`, while `(chebyshevVandermonde n).l2CondNumber = √2` (strictly better for all
`n ≥ 3`). -/
theorem pow_sub_two_le_l2CondNumber_vandermonde_chebyshevTZero {n : ℕ} (hn : 2 ≤ n) :
    IsUnit (Matrix.vandermonde (chebyshevTZero n)) ∧
      (chebyshevVandermonde n).l2CondNumber = Real.sqrt 2 ∧
      (2 : ℝ) ^ (n - 2) ≤ (Matrix.vandermonde (chebyshevTZero n)).l2CondNumber ∧
      (3 ≤ n →
        (chebyshevVandermonde n).l2CondNumber <
          (Matrix.vandermonde (chebyshevTZero n)).l2CondNumber) := by
  have hinj : Function.Injective (chebyshevTZero n) := (strictAnti_chebyshevTZero n).injective
  have hmem : ∀ j : Fin n, chebyshevTZero n j ∈ Set.Icc (-1 : ℝ) 1 := fun j ↦ by
    rw [chebyshevTZero_def]
    exact Real.cos_mem_Icc _
  obtain ⟨hunit, hpow⟩ := pow_sub_two_le_l2CondNumber_vandermonde hn hinj hmem
  have hcheb : (chebyshevVandermonde n).l2CondNumber = Real.sqrt 2 :=
    l2CondNumber_chebyshevVandermonde hn
  refine ⟨hunit, hcheb, hpow, fun hn3 ↦ ?_⟩
  have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ (n - 2) := by
    have h1 : 1 ≤ n - 2 := by omega
    calc
      (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ (n - 2) := pow_le_pow_right₀ (by norm_num) h1
  have hlt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  exact hcheb ▸ (hlt.trans_le (h2_le.trans hpow))

end ChebyshevSeparation

/-! ### 3. Sobolev `H¹(-1, 1)` Point-Evaluation and Repaired Matrix Norm Bounds -/

section SobolevDirac

open MeasureTheory Set TopologicalSpace TauCeti TauCeti.W1p

private lemma one_sub_neg_one_sobolevConst :
    TauCeti.sobolevIntervalConst (1 - (-1 : ℝ)) = Real.sqrt (3 / 2) := by
  rw [TauCeti.sobolevIntervalConst_def]
  norm_num

/-- Continuous point-evaluation functional `δ_x : H¹(-1, 1) →L[ℝ] ℝ` at `x ∈ [-1, 1]`,
defined via the continuous representative `TauCeti.W1p.intervalRepresentativeL`. -/
noncomputable def diracFunctionalIoo (x : Set.Icc (-1 : ℝ) 1) :
    StrongDual ℝ (W1p volume ⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2) :=
  (ContinuousMap.evalCLM ℝ x).comp (intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1))

/-- Definitional expansion of `diracFunctionalIoo`. -/
theorem diracFunctionalIoo_def (x : Set.Icc (-1 : ℝ) 1) :
    diracFunctionalIoo x =
      (ContinuousMap.evalCLM ℝ x).comp (intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)) :=
  rfl

/-- Pointwise evaluation formula for `diracFunctionalIoo`. -/
@[grind =]
theorem diracFunctionalIoo_apply (x : Set.Icc (-1 : ℝ) 1)
    (u : W1p volume ⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2) :
    diracFunctionalIoo x u = intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1) u x :=
  rfl

local instance instIsFiniteMeasureIoo : IsFiniteMeasure (volume.restrict
    ((⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩

/-- Evaluating `diracFunctionalIoo x` on a constant Sobolev function `const c` returns `c`. -/
theorem diracFunctionalIoo_const (x : Set.Icc (-1 : ℝ) 1) (c : ℝ) :
    diracFunctionalIoo x (const c : W1p volume ⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2) = c := by
  rw [diracFunctionalIoo_apply, intervalRepresentativeL_const, ContinuousMap.const_apply]

/-- Pointwise Sobolev bound `|δ_x(u)| ≤ √(3 / 2) * ‖u‖` for `u ∈ H¹(-1, 1)` and
`x ∈ [-1, 1]`. -/
theorem abs_diracFunctionalIoo_le (x : Set.Icc (-1 : ℝ) 1)
    (u : W1p volume ⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2) :
    |diracFunctionalIoo x u| ≤ Real.sqrt (3 / 2) * ‖u‖ := by
  rw [diracFunctionalIoo_apply, ← one_sub_neg_one_sobolevConst]
  exact abs_intervalRepresentativeL_le_sobolevIntervalConst (by norm_num : (-1 : ℝ) < 1) u x

/-- Explicit dual operator-norm bound `‖δ_x‖ ≤ √(3 / 2)` for every `x ∈ [-1, 1]`. -/
theorem norm_diracFunctionalIoo_le (x : Set.Icc (-1 : ℝ) 1) :
    ‖diracFunctionalIoo x‖ ≤ Real.sqrt (3 / 2) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u ↦ by
    simpa [Real.norm_eq_abs] using abs_diracFunctionalIoo_le x u

end SobolevDirac

section BoundedEntryNorm

/-- **Column-dominated Frobenius-to-spectral bound**: if a rectangular matrix
`A : Matrix (Fin m) (Fin n) ℝ` satisfies `|A j k| ≤ c k` for all `j, k`, then
`‖A‖ ≤ √m * √(∑ k, c k ^ 2)`. -/
theorem l2_opNorm_le_sqrt_card_mul_sqrt_sum_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {c : Fin n → ℝ} (hc : ∀ j k, |A j k| ≤ c k) :
    ‖A‖ ≤ Real.sqrt m * Real.sqrt (∑ k : Fin n, c k ^ 2) := by
  have hfrob := (Matrix.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul A).1
  have hsum : ∑ j : Fin m, ∑ k : Fin n, ‖A j k‖ ^ 2 ≤ (m : ℝ) * ∑ k : Fin n, c k ^ 2 := by
    calc
      ∑ j : Fin m, ∑ k : Fin n, ‖A j k‖ ^ 2
        ≤ ∑ _j : Fin m, ∑ k : Fin n, c k ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hc j k) 2
      _ = (m : ℝ) * ∑ k : Fin n, c k ^ 2 := by simp
  have hsqrt : Real.sqrt (∑ j : Fin m, ∑ k : Fin n, ‖A j k‖ ^ 2) ≤
      Real.sqrt m * Real.sqrt (∑ k : Fin n, c k ^ 2) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg m)]
    exact Real.sqrt_le_sqrt hsum
  exact hfrob.trans hsqrt

/-- **Bounded-entry spectral norm bound**: if `0 ≤ M` and `|A j k| ≤ M` for all entries of a
square matrix `A : Matrix (Fin n) (Fin n) ℝ`, then `‖A‖ ≤ n * M`. -/
theorem l2_opNorm_le_nat_mul_of_abs_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hA : ∀ j k, |A j k| ≤ M) :
    ‖A‖ ≤ (n : ℝ) * M := by
  have h := l2_opNorm_le_sqrt_card_mul_sqrt_sum_sq A (c := fun _ ↦ M) hA
  have hsum : Real.sqrt (∑ _k : Fin n, M ^ 2) = Real.sqrt n * M := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hM]
  rw [hsum] at h
  have hsq : Real.sqrt n * (Real.sqrt n * M) = (n : ℝ) * M := by
    rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  exact h.trans_eq hsq

/-- **Bounded-entry norm bound for monomial Vandermonde on `[-1, 1]`**: if `nodes j ∈ [-1, 1]`
for all `j : Fin n`, then `‖Matrix.vandermonde nodes‖ ≤ n`. -/
theorem l2_opNorm_vandermonde_le {n : ℕ} {nodes : Fin n → ℝ}
    (hnodes : ∀ j, nodes j ∈ Set.Icc (-1 : ℝ) 1) :
    ‖Matrix.vandermonde nodes‖ ≤ (n : ℝ) := by
  have hent : ∀ j k : Fin n, |(Matrix.vandermonde nodes) j k| ≤ 1 := fun j k ↦ by
    rw [Matrix.vandermonde_apply, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr (hnodes j))
  simpa using l2_opNorm_le_nat_mul_of_abs_le (Matrix.vandermonde nodes) zero_le_one hent

end BoundedEntryNorm

section SobolevDiracMatrix

open MeasureTheory Set TopologicalSpace TauCeti TauCeti.W1p

/-- **Repaired `ℓ²`-type Sobolev interpolation matrix norm bound**: for any
`φ : Fin n → W1p volume ⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2` and
`nodes : Fin n → Set.Icc (-1 : ℝ) 1`, `‖L‖ ≤ √n * √(3 / 2) * √(∑ k, ‖φ k‖ ^ 2)`. -/
theorem l2_opNorm_diracMatrix_le_sqrt_sum_sq {n : ℕ}
    (φ : Fin n → W1p volume ⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2)
    (nodes : Fin n → Set.Icc (-1 : ℝ) 1) :
    ‖Matrix.of fun j k ↦ diracFunctionalIoo (nodes j) (φ k)‖ ≤
      Real.sqrt n * Real.sqrt (3 / 2) * Real.sqrt (∑ k : Fin n, ‖φ k‖ ^ 2) := by
  let L : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j k ↦ diracFunctionalIoo (nodes j) (φ k)
  have hL : ∀ j k : Fin n, |L j k| ≤ Real.sqrt (3 / 2) * ‖φ k‖ := fun j k ↦
    abs_diracFunctionalIoo_le (nodes j) (φ k)
  have h1 := l2_opNorm_le_sqrt_card_mul_sqrt_sum_sq L hL
  have hsum : Real.sqrt (∑ k : Fin n, (Real.sqrt (3 / 2) * ‖φ k‖) ^ 2) =
      Real.sqrt (3 / 2) * Real.sqrt (∑ k : Fin n, ‖φ k‖ ^ 2) := by
    simp_rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2), ← Finset.mul_sum]
    exact Real.sqrt_mul (by norm_num) _
  rw [hsum, ← mul_assoc] at h1
  exact h1

/-- **Repaired `sup`-type Sobolev interpolation matrix norm bound**: for `1 ≤ n`,
`φ : Fin n → W1p volume ⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2`, and
`nodes : Fin n → Set.Icc (-1 : ℝ) 1`, `‖L‖ ≤ n * √(3 / 2) * max_k ‖φ k‖`. -/
theorem l2_opNorm_diracMatrix_le_nat_mul_sup {n : ℕ} (hn : 1 ≤ n)
    (φ : Fin n → W1p volume ⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2)
    (nodes : Fin n → Set.Icc (-1 : ℝ) 1) :
    ‖Matrix.of fun j k ↦ diracFunctionalIoo (nodes j) (φ k)‖ ≤
      (n : ℝ) * Real.sqrt (3 / 2) *
        (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun k ↦ ‖φ k‖) := by
  let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let supPhi : ℝ := Finset.univ.sup' hne fun k ↦ ‖φ k‖
  have hsup_nn : 0 ≤ supPhi :=
    (norm_nonneg (φ ⟨0, hn⟩)).trans (Finset.le_sup' (fun k ↦ ‖φ k‖) (Finset.mem_univ ⟨0, hn⟩))
  have hM : 0 ≤ Real.sqrt (3 / 2) * supPhi := mul_nonneg (Real.sqrt_nonneg _) hsup_nn
  have hent : ∀ j k : Fin n,
      |(Matrix.of fun j k ↦ diracFunctionalIoo (nodes j) (φ k)) j k| ≤
        Real.sqrt (3 / 2) * supPhi := fun j k ↦ by
    refine (abs_diracFunctionalIoo_le (nodes j) (φ k)).trans ?_
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun l ↦ ‖φ l‖) (Finset.mem_univ k))
      (Real.sqrt_nonneg _)
  have h := l2_opNorm_le_nat_mul_of_abs_le
    (Matrix.of fun j k ↦ diracFunctionalIoo (nodes j) (φ k)) hM hent
  exact h.trans_eq (mul_assoc _ _ _).symm

end SobolevDiracMatrix

/-! ### 4. Section 3 Errata Counterexamples -/

section Section3Errata

open Polynomial Polynomial.Chebyshev

private lemma l2CondNumber_chebyshev_two_gt_sqrt_two {a b : ℝ} (hba : b < a) (hab1 : a - b < 1) :
    let L := interpMatrix (fun k : Fin 2 ↦ T ℝ (k : ℕ)) ![a, b]
    IsUnit L ∧ Real.sqrt 2 < L.l2CondNumber ∧ L.l2CondNumber ≠ Real.sqrt 2 := by
  intro L
  have hab_ne : a ≠ b := hba.ne'
  have hL_eq : L = Matrix.of ![![(1 : ℝ), a], ![1, b]] := by
    ext j k
    fin_cases j <;> fin_cases k <;> simp [L, interpMatrix_apply]
  have hdet_val : L.det = b - a := by
    rw [hL_eq, Matrix.det_fin_two]
    simp
  have hdet_ne : L.det ≠ 0 := by
    rw [hdet_val]
    exact sub_ne_zero.mpr hab_ne.symm
  have hunit : IsUnit L := L.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet_ne)
  have hnorm2 : ∀ u v : ℝ,
      ‖(WithLp.toLp 2 ![u, v] : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt (u ^ 2 + v ^ 2) :=
    fun u v ↦ by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
  have hLe0 : L *ᵥ ![1, 0] = ![1, 1] := by
    ext i
    fin_cases i <;> simp [hL_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hnorm_L : Real.sqrt 2 ≤ ‖L‖ := by
    have hop := norm_toLp_mulVec_le L ![1, 0]
    rw [hLe0, hnorm2, hnorm2] at hop
    norm_num at hop
    exact hop
  have hv_act : L *ᵥ ![b, -1] = ![b - a, 0] := by
    ext i
    fin_cases i
    · simp [hL_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
    · simp [hL_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hLinv_act : L⁻¹ *ᵥ ![b - a, 0] = ![b, -1] := by
    rw [← hv_act, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul L (isUnit_iff_ne_zero.mpr hdet_ne), Matrix.one_mulVec]
  have hnorm_Linv_mul : 1 ≤ ‖L⁻¹‖ * (a - b) := by
    have hop := norm_toLp_mulVec_le L⁻¹ ![b - a, 0]
    rw [hLinv_act, hnorm2, hnorm2] at hop
    have hL_ge : 1 ≤ Real.sqrt (b ^ 2 + (-1) ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      nlinarith
    have hR_eq : Real.sqrt ((b - a) ^ 2 + 0 ^ 2) = a - b := by
      rw [zero_pow (by norm_num), add_zero, show (b - a) ^ 2 = (a - b) ^ 2 by ring,
        Real.sqrt_sq (sub_pos.mpr hba).le]
    rw [hR_eq] at hop
    exact hL_ge.trans hop
  have h1_lt_Linv : 1 < ‖L⁻¹‖ := by
    by_contra hle
    push Not at hle
    have hmul : ‖L⁻¹‖ * (a - b) ≤ 1 * (a - b) :=
      mul_le_mul_of_nonneg_right hle (sub_pos.mpr hba).le
    linarith
  have hlt : Real.sqrt 2 < L.l2CondNumber := by
    rw [L.l2CondNumber_def]
    calc
      Real.sqrt 2 = Real.sqrt 2 * 1 := (mul_one _).symm
      _ < Real.sqrt 2 * ‖L⁻¹‖ := mul_lt_mul_of_pos_left h1_lt_Linv (Real.sqrt_pos.mpr (by norm_num))
      _ ≤ ‖L‖ * ‖L⁻¹‖ := mul_le_mul_of_nonneg_right hnorm_L (norm_nonneg _)
  exact ⟨hunit, hlt, hlt.ne'⟩

/-- **Refutation of Section 3 Chebyshev-node formula and universal condition claim**:
`eq:chebpts` (`cos((2j + 1) / (2(n + 1)))` for 0-indexed `j : Fin n`, i.e. `cos((2j - 1) /
(2(n + 1)))` for `j ∈ {1, ..., n}`) fails to yield roots of `T_1` at `n = 1` (`cos(1/4) ≠ 0`) and
`T_2` at `n = 2` (`T_2(cos(1/6)) ≠ 0`); at `n = 2`, both `cos((2j + 1) / (2(n + 1)))` and
`cos((2j + 1)π / (2(n + 1)))` yield invertible Chebyshev evaluation matrices whose `ℓ₂` condition
number strictly exceeds `√2` (hence `≠ √2`), and at `n = 1` the true Chebyshev matrix satisfies
`(chebyshevVandermonde 1).l2CondNumber = 1 ≠ √2`. -/
theorem erratum_chebpts_formula_refutation :
    let nodesMissingPi : Fin 2 → ℝ := fun j ↦
      Real.cos ((2 * (j : ℝ) + 1) / (2 * ((2 : ℝ) + 1)))
    let nodesWrongDenom : Fin 2 → ℝ := fun j ↦
      Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (2 * ((2 : ℝ) + 1)))
    let LMissingPi := interpMatrix (fun k : Fin 2 ↦ T ℝ (k : ℕ)) nodesMissingPi
    let LWrongDenom := interpMatrix (fun k : Fin 2 ↦ T ℝ (k : ℕ)) nodesWrongDenom
    (T ℝ 1).eval (Real.cos ((2 * (0 : ℝ) + 1) / (2 * ((1 : ℝ) + 1)))) ≠ 0 ∧
    (T ℝ 2).eval (nodesMissingPi 0) ≠ 0 ∧
    IsUnit LMissingPi ∧ Real.sqrt 2 < LMissingPi.l2CondNumber ∧
      LMissingPi.l2CondNumber ≠ Real.sqrt 2 ∧
    IsUnit LWrongDenom ∧ Real.sqrt 2 < LWrongDenom.l2CondNumber ∧
      LWrongDenom.l2CondNumber ≠ Real.sqrt 2 ∧
    (chebyshevVandermonde 1).l2CondNumber ≠ Real.sqrt 2 := by
  dsimp only
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hT1_ne : (T ℝ 1).eval (Real.cos ((2 * (0 : ℝ) + 1) / (2 * ((1 : ℝ) + 1)))) ≠ 0 := by
    have harg : (2 * (0 : ℝ) + 1) / (2 * ((1 : ℝ) + 1)) = 1 / 4 := by norm_num
    rw [harg, T_one, eval_X]
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have hT2_ne :
      (T ℝ 2).eval (Real.cos ((2 * ((0 : Fin 2) : ℝ) + 1) / (2 * ((2 : ℝ) + 1)))) ≠ 0 := by
    have harg : (2 * ((0 : Fin 2) : ℝ) + 1) / (2 * ((2 : ℝ) + 1)) = 1 / 6 := by
      simp only [Fin.val_zero, Nat.cast_zero]; norm_num
    rw [harg, T_two, eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X, eval_one]
    have hcos_gt : Real.sqrt 2 / 2 < Real.cos (1 / 6) := by
      rw [← Real.cos_pi_div_four]
      exact Real.strictAntiOn_cos ⟨by norm_num, by linarith⟩
        ⟨by positivity, by linarith⟩ (by linarith)
    have hcos_pos : 0 < Real.cos (1 / 6) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hsq_gt : (1 / 2 : ℝ) < Real.cos (1 / 6) ^ 2 := by
      have hmul : (Real.sqrt 2 / 2) ^ 2 < Real.cos (1 / 6) ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_pos (by positivity), abs_of_pos hcos_pos]; exact hcos_gt)
      have hhalf : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      linarith
    linarith
  let a1 : ℝ := Real.cos (1 / 6)
  let b1 : ℝ := Real.cos (1 / 2)
  have hb1_pos : 0 < b1 := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hb1_lt_a1 : b1 < a1 := Real.strictAntiOn_cos
    ⟨by norm_num, by linarith⟩ ⟨by norm_num, by linarith⟩ (by norm_num)
  have ha1_le : a1 ≤ 1 := Real.cos_le_one _
  have h1_nodes : (fun j : Fin 2 ↦ Real.cos ((2 * (j : ℝ) + 1) / (2 * ((2 : ℝ) + 1)))) =
      ![a1, b1] := by
    ext j
    fin_cases j
    · change Real.cos ((2 * ((0 : Fin 2) : ℝ) + 1) / (2 * ((2 : ℝ) + 1))) = a1
      dsimp [a1]; congr 1; norm_num
    · change Real.cos ((2 * ((1 : Fin 2) : ℝ) + 1) / (2 * ((2 : ℝ) + 1))) = b1
      dsimp [b1]; congr 1; norm_num
  have h1 := l2CondNumber_chebyshev_two_gt_sqrt_two hb1_lt_a1 (by linarith)
  dsimp only at h1
  rw [← h1_nodes] at h1
  let a2 : ℝ := Real.sqrt 3 / 2
  let b2 : ℝ := 0
  have ha2_lt : a2 < 1 := by
    rw [div_lt_one (by norm_num), Real.sqrt_lt' (by norm_num)]
    norm_num
  have hb2_lt_a2 : b2 < a2 := by
    dsimp [a2, b2]
    positivity
  have h2_nodes : (fun j : Fin 2 ↦ Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (2 * ((2 : ℝ) + 1)))) =
      ![a2, b2] := by
    ext j
    fin_cases j
    · change Real.cos ((2 * ((0 : Fin 2) : ℝ) + 1) * Real.pi / (2 * ((2 : ℝ) + 1))) = a2
      rw [show (2 * ((0 : Fin 2) : ℝ) + 1) * Real.pi / (2 * ((2 : ℝ) + 1)) = Real.pi / 6 by
        simp only [Fin.val_zero, Nat.cast_zero]; ring, Real.cos_pi_div_six]
    · change Real.cos ((2 * ((1 : Fin 2) : ℝ) + 1) * Real.pi / (2 * ((2 : ℝ) + 1))) = b2
      rw [show (2 * ((1 : Fin 2) : ℝ) + 1) * Real.pi / (2 * ((2 : ℝ) + 1)) = Real.pi / 2 by
        simp only [Fin.val_one, Nat.cast_one]; ring, Real.cos_pi_div_two]
  have h2 := l2CondNumber_chebyshev_two_gt_sqrt_two hb2_lt_a2 (by linarith)
  dsimp only at h2
  rw [← h2_nodes] at h2
  exact ⟨hT1_ne, hT2_ne, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2,
    chebyshevVandermonde_one_condNumber_witness.2.2⟩

open MeasureTheory Set TopologicalSpace TauCeti TauCeti.W1p
open scoped ENNReal

local instance instIsFiniteMeasureIooErrata : IsFiniteMeasure (volume.restrict
    ((⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩

private noncomputable def monomH1Ioo (k : ℕ) :
    W1p volume ⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2 :=
  have hf : MemLp (fun x : ℝ ↦ x ^ k) 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
    refine MemLp.of_bound (by fun_prop : Continuous fun x : ℝ ↦ x ^ k).aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨hx.1.le, hx.2.le⟩)
  have hf' : MemLp (fun x : ℝ ↦ (k : ℝ) * x ^ (k - 1)) 2
      (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
    refine MemLp.of_bound
      (by fun_prop : Continuous fun x : ℝ ↦ (k : ℝ) * x ^ (k - 1)).aestronglyMeasurable
      (k : ℝ) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs, abs_mul, Nat.abs_cast, abs_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg k)
      (pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨hx.1.le, hx.2.le⟩))
  W1p.mk (hf.toLp _) (hf'.toLp _) (hasWeakFDerivOn_iff.mpr fun c ↦ by
    have hw0 : HasWeakLineDerivOn volume ⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩
        (fun x : ℝ ↦ x ^ k) (fun x : ℝ ↦ (k : ℝ) * x ^ (k - 1)) 1 :=
      hasWeakLineDerivOn_of_hasLineDerivAt
        (MeasureTheory.LocallyIntegrable.locallyIntegrableOn
          (by fun_prop : Continuous fun x : ℝ ↦ x ^ k).locallyIntegrable _)
        (MeasureTheory.LocallyIntegrable.locallyIntegrableOn
          (by fun_prop : Continuous fun x : ℝ ↦ (k : ℝ) * x ^ (k - 1)).locallyIntegrable _)
        fun x _ ↦ by
          simpa using ((hasDerivAt_id' x).fun_pow k).hasFDerivAt.hasLineDerivAt 1
    have hw1 := (hw0.congr_ae hf.coeFn_toLp.symm).congr_ae_deriv hf'.coeFn_toLp.symm
    have hw2 := hw1.smul_direction c
    have hfn : (c • (hf'.toLp _ : ℝ → ℝ)) = fun x ↦ c * (hf'.toLp _ : ℝ → ℝ) x := rfl
    rw [hfn, smul_eq_mul, mul_one] at hw2
    simpa [mul_comm] using hw2)

private lemma memLp_pow_Ioo (k : ℕ) :
    MemLp (fun x : ℝ ↦ x ^ k) 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
  refine MemLp.of_bound (by fun_prop : Continuous fun x : ℝ ↦ x ^ k).aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨hx.1.le, hx.2.le⟩)

private lemma memLp_deriv_pow_Ioo (k : ℕ) :
    MemLp (fun x : ℝ ↦ (k : ℝ) * x ^ (k - 1)) 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
  refine MemLp.of_bound
    (by fun_prop : Continuous fun x : ℝ ↦ (k : ℝ) * x ^ (k - 1)).aestronglyMeasurable
    (k : ℝ) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs, abs_mul, Nat.abs_cast, abs_pow]
  exact mul_le_of_le_one_right (Nat.cast_nonneg k)
    (pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨hx.1.le, hx.2.le⟩))

private lemma diracFunctionalIoo_monomH1Ioo (x : Set.Icc (-1 : ℝ) 1) (k : ℕ) :
    diracFunctionalIoo x (monomH1Ioo k) = x.1 ^ k := by
  have hrep : intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1) (monomH1Ioo k) =
      ⟨fun t : Set.Icc (-1 : ℝ) 1 ↦ t.1 ^ k, by fun_prop⟩ := by
    rw [intervalRepresentativeL_eq_iff (by norm_num : (-1 : ℝ) < 1)]
    dsimp only [monomH1Ioo]
    rw [W1p.value_mk]
    filter_upwards [(memLp_pow_Ioo k).coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with
      t ht htIoo
    simp only [ContinuousMap.coe_mk]
    rw [ht, Set.projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) (Set.Ioo_subset_Icc_self htIoo)]
  exact congrArg (fun f : C(Set.Icc (-1 : ℝ) 1, ℝ) ↦ f x) hrep

private lemma norm_lp_Ioo_le_of_ae_bound {f : Lp ℝ 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))}
    {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ᵐ x ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)), ‖(f : ℝ → ℝ) x‖ ≤ C) :
    ‖f‖ ≤ C * Real.sqrt 2 := by
  have he := eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) (Lp.aestronglyMeasurable f) hf
  rw [Lp.norm_def]
  have hmeas : volume.restrict (Set.Ioo (-1 : ℝ) 1) Set.univ = ENNReal.ofReal 2 := by
    simp [Real.volume_Ioo]
    norm_num
  rw [hmeas] at he
  have hne_top : ENNReal.ofReal 2 ^ (ENNReal.toReal 2)⁻¹ * ENNReal.ofReal C ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top
  have htoReal := (ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top f) hne_top).mpr he
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal hC, ENNReal.toReal_ofNat] at htoReal
  simpa [Real.sqrt_eq_rpow, mul_comm] using htoReal

private lemma norm_monomH1Ioo_le {n k : ℕ} (hk : k ≤ n) :
    ‖monomH1Ioo k‖ ≤ Real.sqrt 2 * ((n : ℝ) + 1) := by
  have hv : ‖W1p.value (monomH1Ioo k)‖ ≤ Real.sqrt 2 := by
    have h1 := norm_lp_Ioo_le_of_ae_bound zero_le_one (f := W1p.value (monomH1Ioo k)) (by
      dsimp only [monomH1Ioo]
      rw [W1p.value_mk]
      filter_upwards [(memLp_pow_Ioo k).coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with
        x hx hxIoo
      rw [hx, Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨hxIoo.1.le, hxIoo.2.le⟩))
    simpa using h1
  have hg : ‖W1p.gradient (monomH1Ioo k)‖ ≤ (n : ℝ) * Real.sqrt 2 := by
    refine norm_lp_Ioo_le_of_ae_bound (Nat.cast_nonneg n) ?_
    dsimp only [monomH1Ioo]
    rw [W1p.gradient_mk]
    filter_upwards [(memLp_deriv_pow_Ioo k).coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with
      x hx hxIoo
    rw [hx, Real.norm_eq_abs, abs_mul, Nat.abs_cast, abs_pow]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg k)
      (pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨hxIoo.1.le, hxIoo.2.le⟩))).trans
      (by exact_mod_cast hk)
  have hsq : ‖monomH1Ioo k‖ ^ 2 ≤ 2 * ((n : ℝ) + 1) ^ 2 := by
    rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
    have hv2 : ‖W1p.value (monomH1Ioo k)‖ ^ 2 ≤ 2 := by
      have hmul : ‖W1p.value (monomH1Ioo k)‖ ^ 2 ≤ Real.sqrt 2 ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hv 2
      rwa [Real.sq_sqrt (by norm_num)] at hmul
    have hg2 : ‖W1p.gradient (monomH1Ioo k)‖ ^ 2 ≤ (n : ℝ) ^ 2 * 2 := by
      have hmul : ‖W1p.gradient (monomH1Ioo k)‖ ^ 2 ≤ ((n : ℝ) * Real.sqrt 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hg 2
      rw [mul_pow, Real.sq_sqrt (by norm_num)] at hmul
      exact hmul
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1),
    ← Real.sqrt_mul (by norm_num)]
  exact Real.sqrt_le_sqrt hsq

/-- **Refutation of the missing factor of `n` in Section 3.3 (`main_plain.tex` line 950)**: for
every `α > 0`, there exist `n ≥ 1`, a **linearly independent** polynomial basis
`φ : Fin n → H¹(-1, 1)` (`φ_k(x) = 1 + (n + 1)⁻¹ x^k`), and **distinct** nodes
`nodes : Fin n → [-1, 1]` (`nodes j = j / (n + 1)`) such that
`α * max_k ‖φ k‖ < ‖Matrix.of fun j k ↦ diracFunctionalIoo (nodes j) (φ k)‖`. -/
theorem erratum_interp_norm_bound_missing_n (α : ℝ) (hα : 0 < α) :
    ∃ (n : ℕ) (hn : 1 ≤ n) (φ : Fin n → W1p volume ⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2)
      (nodes : Fin n → Set.Icc (-1 : ℝ) 1),
      LinearIndependent ℝ φ ∧
      Function.Injective nodes ∧
      α * (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun k ↦ ‖φ k‖) <
        ‖Matrix.of fun j k ↦ diracFunctionalIoo (nodes j) (φ k)‖ := by
  obtain ⟨n, hlt_n⟩ := exists_nat_gt (α * (2 * Real.sqrt 2))
  have hpos : 0 < (n : ℝ) :=
    lt_trans (mul_pos hα (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))) hlt_n
  have hn : 1 ≤ n := Nat.cast_pos.mp hpos
  let ε : ℝ := 1 / ((n : ℝ) + 1)
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_ne : ε ≠ 0 := hε_pos.ne'
  let φ : Fin n → W1p volume ⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2 :=
    fun k ↦ const 1 + ε • monomH1Ioo k.1
  let nodes : Fin n → Set.Icc (-1 : ℝ) 1 := fun j ↦
    ⟨(j : ℝ) / ((n : ℝ) + 1), ⟨by
      have hnn : 0 ≤ (j : ℝ) / ((n : ℝ) + 1) :=
        div_nonneg (Nat.cast_nonneg (α := ℝ) j.1) (by positivity)
      linarith, by
      rw [div_le_one (by positivity)]
      have hj : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast j.isLt.le
      linarith⟩⟩
  have hinj_nodes : Function.Injective nodes := by
    intro j1 j2 h
    have hval : (j1 : ℝ) / ((n : ℝ) + 1) = (j2 : ℝ) / ((n : ℝ) + 1) :=
      congrArg Subtype.val h
    have hden : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hcast : (j1 : ℝ) = (j2 : ℝ) :=
      mul_right_cancel₀ hden ((div_eq_div_iff hden hden).mp hval)
    exact Fin.ext (Nat.cast_injective hcast)
  have hli_φ : LinearIndependent ℝ φ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let P : ℝ[X] := ∑ k : Fin n, C (c k) * (1 + C ε * X ^ (k : ℕ))
    have hP_eval : ∀ x ∈ Set.Icc (-1 : ℝ) 1, P.IsRoot x := by
      intro x hx
      have h0 := congrArg (fun u ↦ diracFunctionalIoo ⟨x, hx⟩ u) hc
      rw [map_sum, diracFunctionalIoo_apply, map_zero, ContinuousMap.zero_apply] at h0
      have hterm : ∀ k : Fin n, diracFunctionalIoo ⟨x, hx⟩ (c k • φ k) =
          c k * (1 + ε * x ^ (k : ℕ)) := fun k ↦ by
        rw [map_smul, smul_eq_mul, map_add, map_smul, smul_eq_mul, diracFunctionalIoo_const,
          diracFunctionalIoo_monomH1Ioo]
      simp only [hterm] at h0
      rw [Polynomial.IsRoot]
      simpa [P, eval_finsetSum, eval_mul, eval_add, eval_C, eval_one, eval_pow, eval_X] using h0
    have hP_zero : P = 0 :=
      Polynomial.eq_zero_of_infinite_isRoot P
        ((Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).mono hP_eval)
    have hcoeff_high : ∀ k : Fin n, 1 ≤ (k : ℕ) → c k = 0 := by
      intro k hk1
      have hck := congrArg (fun q : ℝ[X] ↦ q.coeff (k : ℕ)) hP_zero
      have hk0 : (k : ℕ) ≠ 0 := by omega
      have hck' : (∑ x : Fin n, if (k : ℕ) = (x : ℕ) then c x * ε else 0) = 0 := by
        simpa [P, Polynomial.coeff_one, hk0] using hck
      rw [Finset.sum_eq_single k] at hck'
      · simp only [↓reduceIte] at hck'
        exact (mul_eq_zero.mp hck').resolve_right hε_ne
      · intro i _ hik
        have hne : (k : ℕ) ≠ (i : ℕ) := fun h ↦ hik (Fin.ext h.symm)
        simp [hne]
      · intro hk_mem; exact False.elim (hk_mem (Finset.mem_univ k))
    have hc0 : c ⟨0, hn⟩ = 0 := by
      have hc0_eq := congrArg (fun q : ℝ[X] ↦ q.coeff 0) hP_zero
      have hc0_eq' : (∑ x : Fin n, c x * (1 + if 0 = (x : ℕ) then ε else 0)) = 0 := by
        simpa [P] using hc0_eq
      have hsum0 : (∑ i : Fin n, c i * (1 + if 0 = (i : ℕ) then ε else 0)) =
          c ⟨0, hn⟩ * (1 + ε) := by
        rw [Finset.sum_eq_single ⟨0, hn⟩]
        · simp
        · intro i _ hi0
          have hi1 : 1 ≤ (i : ℕ) := Nat.one_le_iff_ne_zero.mpr fun h ↦ hi0 (Fin.ext h)
          simp [hcoeff_high i hi1]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      rw [hsum0] at hc0_eq'
      exact (mul_eq_zero.mp hc0_eq').resolve_right (by linarith)
    intro k
    by_cases hk0 : (k : ℕ) = 0
    · convert hc0 using 2; exact Fin.ext hk0
    · exact hcoeff_high k (Nat.one_le_iff_ne_zero.mpr hk0)
  have hnorm_const : ‖(const 1 : W1p volume ⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2)‖ = Real.sqrt 2 := by
    rw [norm_const_Ioo (by norm_num : (-1 : ℝ) ≤ 1) 1, abs_one, one_mul]
    norm_num
  have hφ_norm : ∀ k : Fin n, ‖φ k‖ ≤ 2 * Real.sqrt 2 := fun k ↦ by
    have htri : ‖φ k‖ ≤ ‖(const 1 : W1p volume ⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2)‖ +
        ‖ε • monomH1Ioo k.1‖ := norm_add_le _ _
    rw [hnorm_const, norm_smul, Real.norm_of_nonneg hε_pos.le] at htri
    have hm := norm_monomH1Ioo_le k.isLt.le
    have hεm : ε * ‖monomH1Ioo k.1‖ ≤ Real.sqrt 2 := by
      have hden : ((n : ℝ) + 1) ≠ 0 := by positivity
      calc
        ε * ‖monomH1Ioo k.1‖ ≤ ε * (Real.sqrt 2 * ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hm hε_pos.le
        _ = Real.sqrt 2 := by dsimp [ε]; field_simp [hden]
    linarith
  have hsup : (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun k ↦ ‖φ k‖) ≤ 2 * Real.sqrt 2 :=
    Finset.sup'_le _ _ fun k _ ↦ hφ_norm k
  let L : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j k ↦ diracFunctionalIoo (nodes j) (φ k)
  have hL_ge_one : ∀ j k : Fin n, 1 ≤ L j k := fun j k ↦ by
    dsimp [L, φ]
    rw [map_add, map_smul, smul_eq_mul, diracFunctionalIoo_const, diracFunctionalIoo_monomH1Ioo]
    have hnode_nn : 0 ≤ (nodes j).1 := by dsimp [nodes]; positivity
    have hterm_nn : 0 ≤ ε * (nodes j).1 ^ (k : ℕ) :=
      mul_nonneg hε_pos.le (pow_nonneg hnode_nn _)
    linarith
  let x : Fin n → ℝ := fun _ ↦ 1
  have hx_norm : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ = Real.sqrt n :=
    norm_withLp_all_ones n
  have hLx_ge : ∀ j : Fin n, (n : ℝ) ≤ (L *ᵥ x) j := fun j ↦ by
    simp only [Matrix.mulVec, dotProduct, x, mul_one]
    calc
      (n : ℝ) = ∑ _k : Fin n, (1 : ℝ) := by simp
      _ ≤ ∑ k : Fin n, L j k := Finset.sum_le_sum fun k _ ↦ hL_ge_one j k
  have hLx_norm : (n : ℝ) * Real.sqrt n ≤
      ‖(WithLp.toLp 2 (L *ᵥ x) : EuclideanSpace ℝ (Fin n))‖ := by
    rw [EuclideanSpace.norm_eq]
    have hsum : (n : ℝ) ^ 3 ≤ ∑ j : Fin n, ‖(L *ᵥ x) j‖ ^ 2 := by
      calc
        (n : ℝ) ^ 3 = ∑ _j : Fin n, (n : ℝ) ^ 2 := by simp; ring
        _ ≤ ∑ j : Fin n, ‖(L *ᵥ x) j‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]
          exact pow_le_pow_left₀ (Nat.cast_nonneg n) (hLx_ge j) 2
    have hsqrt_eq : (n : ℝ) * Real.sqrt n = Real.sqrt ((n : ℝ) ^ 3) := by
      rw [show (n : ℝ) ^ 3 = (n : ℝ) ^ 2 * (n : ℝ) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg n)]
    rw [hsqrt_eq]
    exact Real.sqrt_le_sqrt hsum
  have hop := (norm_toLp_mulVec_le L x).trans' hLx_norm
  rw [hx_norm] at hop
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  have hn_le_L : (n : ℝ) ≤ ‖L‖ := le_of_mul_le_mul_right hop hsqrt_pos
  refine ⟨n, hn, φ, nodes, hli_φ, hinj_nodes, ?_⟩
  exact (mul_le_mul_of_nonneg_left hsup hα.le).trans_lt (hlt_n.trans_le hn_le_L)

end Section3Errata

end Papers.arxiv_2105_07963
