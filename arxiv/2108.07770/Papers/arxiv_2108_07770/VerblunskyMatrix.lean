module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Javad Latifi Jebelli, "Lattice
   models and super telescoping formula", arXiv:2108.07770 (v2),
   https://arxiv.org/abs/2108.07770. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07770.SuperTelescoping
public import PaperLib.Analysis.OrthogonalPolynomials.UnitCircle
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Matrix.Basic

/-!
# Verblunsky Szegő Matrix Recursion and Generating-Function Remark

Formalizes the first half of Appendix I and the Generating Function Remark of
`main.tex` (`arXiv:2108.07770v2`): the Laurent involution
`laurentStar`, the $2 \times 2$ Szegő matrix recursion for OPUC (`opucPhi`, `opucPhiStar`),
expansion of $\gamma_M + \delta_M$ and $\hat{x}_{n, M}$ over `IntegerSubset`, and the $2 \times 2$
generating-function matrix product converging to $(1 - x)^{-1/\beta}$.

## Main declarations

* `laurentStar`, `laurentEval`, `paperVerblunsky`, `szegoStepMatrix`, `szegoProdMatrix`,
  `szegoProdMatrix_mulVec_opuc`, `verblunskyGamma`, `verblunskyDelta`, `altAlphaProd`, `xHatCutoff`,
  `xHat`, `verblunskyGamma_add_verblunskyDelta_eq`, `xHatCutoff_eq_sum_boundedLengthClass`,
  `genFunStepMatrix`, `genFunProdMatrix`, `genFunProdMatrix_one_one_eq`,
  `genFunProdMatrix_zero_zero_eq`, `tendsto_eval_genFunProdMatrix_one_one`,
  `genFunProdMatrix_one_swap_witness`

## Source correspondence

* `main.tex:776`: `laurentStar`; `784-835`: `paperVerblunsky`, `szegoStepMatrix`,
  `szegoProdMatrix`, `szegoProdMatrix_mulVec_opuc`.
* `main.tex:184-195, 841-855, 958-961`: `verblunskyGamma`, `verblunskyDelta`, `altAlphaProd`,
  `xHatCutoff`, `xHat`, `verblunskyGamma_add_verblunskyDelta_eq`,
  `xHatCutoff_eq_sum_boundedLengthClass`, `tendsto_xHatCutoff_of_summable`, `xHatCutoff_two_one`.
* `main.tex:974-1011`: `genFunStepMatrix`, `genFunProdMatrix`, `genFunProdMatrix_one_one_eq`,
  `genFunProdMatrix_zero_zero_eq`, `tendsto_eval_genFunProdMatrix_one_one`,
  `genFunProdMatrix_one_swap_witness`.

## Formalization Notes

1. At `main.tex:184-195` and `main.tex:841-855`, the indices `k` and `n` are overloaded and a
   finite cutoff $\gamma_2 + \delta_2 = 1 + \sum_{k=1}^n \hat{x}_k z^k$ is written for
   $\prod_{j=1}^M$. At finite cutoff $M$, `xHatCutoff α M n` does not stabilize at $M = n$
   (`xHatCutoff_one_one` vs. `xHatCutoff_two_one`, where `[1, 2]` contributes
   $\alpha_2 \alpha_1^*$), summing `altAlphaProd` over `boundedLengthClass n M`; $\hat{x}_n$
   (`xHat`) is the $M \to \infty$ sum over $\mathcal{A}_n$.
2. At `main.tex:983-1000`, the matrix display swaps `(0, 0)` and `(1, 1)`: the left-ordered
   product $\cdots G_2 G_1 G_0$ with $\eta_0 = 1$ has equal columns (`(0, 1) = (0, 0)` and
   `(1, 0) = (1, 1)`), with $A(1/x)$ at `(0, 0)` and $A(x) = (1 - x)^{-1/\beta}$ at `(1, 1)`.
   At $M = 1$, $\beta = 1$, $x = 1/2$, `(0, 0)` evaluates to $2$ while `(1, 1)` evaluates to
   $5/4$ (`genFunProdMatrix_one_swap_witness`).
-/

public section

namespace Papers.arxiv_2108_07770

open Finset MeasureTheory Polynomial
open scoped ComplexConjugate Matrix

/-! ### Section 1: Laurent Involution `laurentStar` and Evaluation `laurentEval` -/

private lemma coeff_C_mul_T (c : ℂ) (m n : ℤ) :
    (LaurentPolynomial.C c * LaurentPolynomial.T m).coeff n = if m = n then c else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
  split_ifs with h1 <;> simp_all

/-- Laurent polynomial involution $f^*(z) = \bar f(1/\bar z)$, sending
$c \, T^k \mapsto \bar c \, T^{-k}$. -/
@[expose] noncomputable def laurentStar (p : LaurentPolynomial ℂ) : LaurentPolynomial ℂ :=
  AddMonoidAlgebra.mapRingHom ℤ (starRingEnd ℂ) (LaurentPolynomial.invert p)

/-- Definitional unfolding of `laurentStar`. -/
theorem laurentStar_def (p : LaurentPolynomial ℂ) : laurentStar p =
    AddMonoidAlgebra.mapRingHom ℤ (starRingEnd ℂ) (LaurentPolynomial.invert p) := rfl

@[simp] theorem coeff_laurentStar (p : LaurentPolynomial ℂ) (n : ℤ) :
    (laurentStar p).coeff n = starRingEnd ℂ (p.coeff (-n)) := by
  rw [laurentStar_def]; simp [AddMonoidAlgebra.mapRingHom]

@[simp] theorem laurentStar_zero : laurentStar 0 = 0 := by ext n; simp
@[simp] theorem laurentStar_add (p q : LaurentPolynomial ℂ) : laurentStar (p + q) =
    laurentStar p + laurentStar q := by rw [laurentStar_def, map_add, map_add]; rfl
@[simp] theorem laurentStar_neg (p : LaurentPolynomial ℂ) :
    laurentStar (-p) = -laurentStar p := by rw [laurentStar_def, map_neg, map_neg]; rfl
@[simp] theorem laurentStar_sub (p q : LaurentPolynomial ℂ) : laurentStar (p - q) =
    laurentStar p - laurentStar q := by rw [laurentStar_def, map_sub, map_sub]; rfl
@[simp] theorem laurentStar_mul (p q : LaurentPolynomial ℂ) : laurentStar (p * q) =
    laurentStar p * laurentStar q := by rw [laurentStar_def, map_mul, map_mul]; rfl
@[simp] theorem laurentStar_C (c : ℂ) : laurentStar (LaurentPolynomial.C c) =
    LaurentPolynomial.C (starRingEnd ℂ c) := by
  ext n; simp [LaurentPolynomial.C_apply]; split_ifs <;> simp_all
@[simp] theorem laurentStar_T (k : ℤ) :
    laurentStar (LaurentPolynomial.T k) = LaurentPolynomial.T (-k) := by
  ext n; simp [LaurentPolynomial.T_apply]; split_ifs <;> simp_all [neg_eq_iff_eq_neg]
@[simp] theorem laurentStar_one : laurentStar 1 = 1 := by simp [← LaurentPolynomial.T_zero]
@[simp] theorem laurentStar_laurentStar (p : LaurentPolynomial ℂ) :
    laurentStar (laurentStar p) = p := by ext n; simp

/-- Finite sums commute with `laurentStar`. -/
theorem laurentStar_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentPolynomial ℂ) :
    laurentStar (∑ i ∈ s, f i) = ∑ i ∈ s, laurentStar (f i) := by
  rw [laurentStar_def, map_sum, map_sum]; rfl

/-- For `p.degree ≤ n`, reversing via `Polynomial.circleStar n p` matches
`T n * laurentStar p.toLaurent`. -/
theorem toLaurent_circleStar {n : ℕ} {p : ℂ[X]} (hp : p.degree ≤ (n : WithBot ℕ)) :
    (Polynomial.circleStar n p).toLaurent =
      LaurentPolynomial.T (n : ℤ) * laurentStar p.toLaurent := by
  have hp_sum : p = ∑ j ∈ Finset.range (n + 1), Polynomial.C (p.coeff j) * Polynomial.X ^ j := by
    ext m; simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]
    split_ifs with hm <;> [rfl; exact Polynomial.coeff_eq_zero_of_degree_lt
      (lt_of_le_of_lt hp (WithBot.coe_lt_coe.mpr (Nat.lt_of_not_le hm)))]
  have hrhs : LaurentPolynomial.T (n : ℤ) * laurentStar p.toLaurent =
      ∑ j ∈ Finset.range (n + 1), LaurentPolynomial.C (starRingEnd ℂ (p.coeff j)) *
        LaurentPolynomial.T ((n : ℤ) - (j : ℤ)) := by
    conv_lhs => rw [hp_sum]
    rw [map_sum, laurentStar_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X_pow, laurentStar_mul,
      laurentStar_C, laurentStar_T, LaurentPolynomial.T_mul, LaurentPolynomial.mul_T_assoc,
      sub_eq_add_neg, add_comm]
  rw [hrhs, Polynomial.circleStar_def, map_sum]
  simp_rw [map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X_pow]
  rw [← Finset.sum_range_reflect (fun k ↦
    LaurentPolynomial.C (starRingEnd ℂ (p.coeff (n - k))) * LaurentPolynomial.T (k : ℤ)) (n + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show n - (n + 1 - 1 - j) = j by omega,
    show ((n + 1 - 1 - j : ℕ) : ℤ) = (n : ℤ) - (j : ℤ) by omega]

/-- Pointwise evaluation of a complex Laurent polynomial `p` at `x : ℂ` via
$\sum_{n \in \mathbb{Z}} p_n x^n$, matching `LaurentPolynomial.smeval` on `x ≠ 0`. -/
@[expose] noncomputable def laurentEval (x : ℂ) (p : LaurentPolynomial ℂ) : ℂ :=
  p.coeff.sum fun n c ↦ c * x ^ n

/-- Definitional unfolding of `laurentEval`. -/
theorem laurentEval_def (x : ℂ) (p : LaurentPolynomial ℂ) :
    laurentEval x p = p.coeff.sum fun n c ↦ c * x ^ n := rfl

@[simp] theorem laurentEval_zero (x : ℂ) : laurentEval x 0 = 0 := by simp [laurentEval_def]
@[simp] theorem laurentEval_add (x : ℂ) (p q : LaurentPolynomial ℂ) :
    laurentEval x (p + q) = laurentEval x p + laurentEval x q := by
  simp [laurentEval_def, Finsupp.sum_add_index, add_mul]
@[simp] theorem laurentEval_neg (x : ℂ) (p : LaurentPolynomial ℂ) : laurentEval x (-p) =
    -laurentEval x p := by
  rw [eq_neg_iff_add_eq_zero, ← laurentEval_add, neg_add_cancel, laurentEval_zero]
@[simp] theorem laurentEval_sub (x : ℂ) (p q : LaurentPolynomial ℂ) :
    laurentEval x (p - q) = laurentEval x p - laurentEval x q := by simp [sub_eq_add_neg]

/-- Finite sums commute with `laurentEval`. -/
theorem laurentEval_sum {ι : Type*} (x : ℂ) (s : Finset ι) (f : ι → LaurentPolynomial ℂ) :
    laurentEval x (∑ i ∈ s, f i) = ∑ i ∈ s, laurentEval x (f i) := by
  classical induction s using Finset.induction_on with | empty => simp | insert i s hi ih =>
    simp [Finset.sum_insert hi, ih]

private lemma laurentEval_single (x c : ℂ) (k : ℤ) :
    laurentEval x (AddMonoidAlgebra.single k c) = c * x ^ k := by
  rw [laurentEval_def]; change (Finsupp.single k c).sum (fun n a ↦ a * x ^ n) = c * x ^ k; simp

@[simp] theorem laurentEval_C (x c : ℂ) : laurentEval x (LaurentPolynomial.C c) = c := by
  rw [← LaurentPolynomial.single_eq_C, laurentEval_single, zpow_zero, mul_one]
@[simp] theorem laurentEval_T (x : ℂ) (k : ℤ) : laurentEval x (LaurentPolynomial.T k) = x ^ k :=
  by rw [show (LaurentPolynomial.T k : LaurentPolynomial ℂ) = AddMonoidAlgebra.single k 1 from rfl,
    laurentEval_single, one_mul]
@[simp] theorem laurentEval_one (x : ℂ) : laurentEval x 1 = 1 := by
  rw [← LaurentPolynomial.T_zero, laurentEval_T, zpow_zero]
@[simp] theorem laurentEval_C_mul_T (x c : ℂ) (k : ℤ) :
    laurentEval x (LaurentPolynomial.C c * LaurentPolynomial.T k) = c * x ^ k := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, laurentEval_single]

/-- On nonzero `x : ℂ`, `laurentEval x` agrees with `LaurentPolynomial.smeval`. -/
theorem laurentEval_eq_smeval {x : ℂ} (hx : x ≠ 0) (p : LaurentPolynomial ℂ) :
    laurentEval x p = p.smeval (Units.mk0 x hx) := by
  rw [laurentEval_def, LaurentPolynomial.smeval_eq_sum]
  exact Finsupp.sum_congr fun n _ ↦ by simp [smul_eq_mul]

/-! ### Section 2: Verblunsky Parameters and Szegő $2 \times 2$ Laurent Matrix Product -/

/-- Paper-convention Verblunsky coefficients $\alpha_n := \overline{\Phi_n(\mu; 0)}$ for a measure
`μ` on `Circle` (`main.tex:786`), conjugate to `Polynomial.verblunskyAlpha μ n`. -/
@[expose] noncomputable def paperVerblunsky (μ : Measure Circle) (n : ℕ) : ℂ :=
  starRingEnd ℂ (Polynomial.verblunskyAlpha μ n)

/-- Definitional unfolding of `paperVerblunsky`. -/
theorem paperVerblunsky_def (μ : Measure Circle) (n : ℕ) :
    paperVerblunsky μ n = starRingEnd ℂ (Polynomial.verblunskyAlpha μ n) := rfl

@[simp] theorem paperVerblunsky_zero (μ : Measure Circle) : paperVerblunsky μ 0 = 1 := by
  simp [paperVerblunsky_def]

private noncomputable def twoStepMatrix (a b : ℂ) (k : ℕ) :
    Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ) :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => LaurentPolynomial.C b * LaurentPolynomial.T (-(k : ℤ))
    | 1, 0 => LaurentPolynomial.C a * LaurentPolynomial.T (k : ℤ) | 1, 1 => 1

private noncomputable def twoProdMatrix (a b : ℕ → ℂ) :
    ℕ → Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ)
  | 0 => 1 | M + 1 => twoStepMatrix (a (M + 1)) (b (M + 1)) (M + 1) * twoProdMatrix a b M

/-- Single-step $2 \times 2$ Szegő transfer matrix
$\begin{pmatrix} 1 & \alpha^* z^{-k} \\ \alpha z^k & 1 \end{pmatrix}$ (`main.tex:821-830`). -/
@[expose] noncomputable def szegoStepMatrix (α : ℂ) (k : ℕ) :
    Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ) :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => LaurentPolynomial.C (starRingEnd ℂ α) * LaurentPolynomial.T (-(k : ℤ))
    | 1, 0 => LaurentPolynomial.C α * LaurentPolynomial.T (k : ℤ) | 1, 1 => 1

/-- Definitional unfolding of `szegoStepMatrix`. -/
theorem szegoStepMatrix_def (α : ℂ) (k : ℕ) :
    szegoStepMatrix α k = Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => LaurentPolynomial.C (starRingEnd ℂ α) * LaurentPolynomial.T (-(k : ℤ))
      | 1, 0 => LaurentPolynomial.C α * LaurentPolynomial.T (k : ℤ) | 1, 1 => 1 := rfl

@[simp] theorem szegoStepMatrix_zero_zero (α : ℂ) (k : ℕ) : szegoStepMatrix α k 0 0 = 1 := rfl
@[simp] theorem szegoStepMatrix_zero_one (α : ℂ) (k : ℕ) : szegoStepMatrix α k 0 1 =
    LaurentPolynomial.C (starRingEnd ℂ α) * LaurentPolynomial.T (-(k : ℤ)) := rfl
@[simp] theorem szegoStepMatrix_one_zero (α : ℂ) (k : ℕ) :
    szegoStepMatrix α k 1 0 = LaurentPolynomial.C α * LaurentPolynomial.T (k : ℤ) := rfl
@[simp] theorem szegoStepMatrix_one_one (α : ℂ) (k : ℕ) : szegoStepMatrix α k 1 1 = 1 := rfl

/-- Left-ordered product $\prod_{k=1}^M \begin{pmatrix} 1 & \alpha_k^* z^{-k} \\ \alpha_k z^k & 1
\end{pmatrix}$ (`main.tex:827-830, 850-853`). -/
@[expose] noncomputable def szegoProdMatrix (α : ℕ → ℂ) :
    ℕ → Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ)
  | 0 => 1 | M + 1 => szegoStepMatrix (α (M + 1)) (M + 1) * szegoProdMatrix α M

@[simp] theorem szegoProdMatrix_zero (α : ℕ → ℂ) : szegoProdMatrix α 0 = 1 := rfl
@[simp] theorem szegoProdMatrix_succ (α : ℕ → ℂ) (M : ℕ) :
    szegoProdMatrix α (M + 1) = szegoStepMatrix (α (M + 1)) (M + 1) * szegoProdMatrix α M := rfl

private lemma szegoProdMatrix_eq_twoProdMatrix (α : ℕ → ℂ) (M : ℕ) :
    szegoProdMatrix α M = twoProdMatrix α (fun k ↦ starRingEnd ℂ (α k)) M := by
  induction M with | zero => rfl | succ M ih =>
    rw [szegoProdMatrix_succ, ih, show szegoStepMatrix (α (M + 1)) (M + 1) =
      twoStepMatrix (α (M + 1)) (starRingEnd ℂ (α (M + 1))) (M + 1) by
      ext i j; fin_cases i <;> fin_cases j <;> rfl]; rfl

/-- Conjugate-inversion symmetry of `szegoProdMatrix`: `(0, 0) = laurentStar (1, 1)` and
`(0, 1) = laurentStar (1, 0)` (`main.tex:848`). -/
theorem szegoProdMatrix_zero_zero_and_zero_one (α : ℕ → ℂ) (M : ℕ) :
    szegoProdMatrix α M 0 0 = laurentStar (szegoProdMatrix α M 1 1) ∧
      szegoProdMatrix α M 0 1 = laurentStar (szegoProdMatrix α M 1 0) := by
  induction M with | zero => simp | succ M ih =>
    rcases ih with ⟨ih00, ih01⟩; rw [szegoProdMatrix_succ]
    constructor <;>
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, szegoStepMatrix_zero_zero,
          szegoStepMatrix_zero_one, szegoStepMatrix_one_zero, szegoStepMatrix_one_one, one_mul,
          laurentStar_add, laurentStar_mul, laurentStar_C, laurentStar_T]
        rw [ih00, ih01, laurentStar_laurentStar, add_comm]

/-- Szegő $2 \times 2$ matrix recurrence for OPUC (`main.tex:818-834`): for finite `μ` on `Circle`
with infinite support, `(szegoProdMatrix (paperVerblunsky μ) n) *ᵥ (fun _ ↦ 1)` has `0`-entry
`T (-(n : ℤ)) * (opucPhi μ n).toLaurent` and `1`-entry `(opucPhiStar μ n).toLaurent`, with
`0`-entry equal to `laurentStar` of the `1`-entry. -/
theorem szegoProdMatrix_mulVec_opuc {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    let v := (szegoProdMatrix (paperVerblunsky μ) n) *ᵥ (fun _ : Fin 2 ↦ (1 : LaurentPolynomial ℂ))
    v 0 = LaurentPolynomial.T (-(n : ℤ)) * (Polynomial.opucPhi μ n).toLaurent ∧
      v 1 = (Polynomial.opucPhiStar μ n).toLaurent ∧ v 0 = laurentStar (v 1) := by
  induction n with | zero => dsimp only; simp [Matrix.one_mulVec] | succ n ih =>
    rcases ih with ⟨ih0, ih1, _⟩; dsimp only; rw [szegoProdMatrix_succ, ← Matrix.mulVec_mulVec]
    set v := (szegoProdMatrix (paperVerblunsky μ) n) *ᵥ (fun _ : Fin 2 ↦ (1 : LaurentPolynomial ℂ))
    have hstar : (szegoStepMatrix (paperVerblunsky μ (n + 1)) (n + 1) *ᵥ v) 0 =
        laurentStar ((szegoStepMatrix (paperVerblunsky μ (n + 1)) (n + 1) *ᵥ v) 1) := by
      have hsym := szegoProdMatrix_zero_zero_and_zero_one (paperVerblunsky μ) (n + 1)
      rw [Matrix.mulVec_mulVec, ← szegoProdMatrix_succ]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, mul_one]
      rw [hsym.1, hsym.2, laurentStar_add, add_comm]
    have h0 : (szegoStepMatrix (paperVerblunsky μ (n + 1)) (n + 1) *ᵥ v) 0 =
        LaurentPolynomial.T (-((n + 1 : ℕ) : ℤ)) * (Polynomial.opucPhi μ (n + 1)).toLaurent := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        szegoStepMatrix_zero_zero, szegoStepMatrix_zero_one, one_mul]
      rw [ih0, ih1, show starRingEnd ℂ (paperVerblunsky μ (n + 1)) =
          Polynomial.verblunskyAlpha μ (n + 1) by simp [paperVerblunsky_def],
        Polynomial.opucPhi_succ_eq hsupp n, map_add, map_mul, map_mul, Polynomial.toLaurent_X,
        Polynomial.toLaurent_C, mul_add, ← mul_assoc,
        show (LaurentPolynomial.T (-((n + 1 : ℕ) : ℤ)) : LaurentPolynomial ℂ) *
          LaurentPolynomial.T 1 = LaurentPolynomial.T (-(n : ℤ)) by
          rw [← LaurentPolynomial.T_add]; congr 1; omega]; ring
    have h1 : (szegoStepMatrix (paperVerblunsky μ (n + 1)) (n + 1) *ᵥ v) 1 =
        (Polynomial.opucPhiStar μ (n + 1)).toLaurent := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        szegoStepMatrix_one_zero, szegoStepMatrix_one_one, one_mul]
      rw [ih0, ih1, Polynomial.opucPhiStar_succ_eq hsupp n, map_add, map_mul, map_mul,
        Polynomial.toLaurent_C, Polynomial.toLaurent_X, paperVerblunsky_def, add_comm,
        mul_assoc (LaurentPolynomial.C _), ← mul_assoc (LaurentPolynomial.T _),
        show (LaurentPolynomial.T ((n + 1 : ℕ) : ℤ) : LaurentPolynomial ℂ) *
          LaurentPolynomial.T (-(n : ℤ)) = LaurentPolynomial.T 1 by
          rw [← LaurentPolynomial.T_add]; congr 1; omega]; ring
    exact ⟨h0, h1, hstar⟩

/-- Positive witness instantiating `szegoProdMatrix_mulVec_opuc` at $n = 1$ on the circle density
$\varphi(z) = 2 + \mathrm{Re}(z)$ from `PaperLib.Analysis.OrthogonalPolynomials.UnitCircle`. -/
theorem szegoProdMatrix_circleDensityMeasure_two_add_re_one :
    let μ := TauCeti.circleDensityMeasure (fun z : ℂ ↦ 2 + z.re)
    let v := (szegoProdMatrix (paperVerblunsky μ) 1) *ᵥ (fun _ : Fin 2 ↦ (1 : LaurentPolynomial ℂ))
    v 0 = 1 - LaurentPolynomial.C (1 / 4) * LaurentPolynomial.T (-1) ∧
      v 1 = 1 - LaurentPolynomial.C (1 / 4) * LaurentPolynomial.T 1 := by
  have hw := Polynomial.opucPhi_circleDensityMeasure_two_add_re_one; dsimp only at hw
  let μ := TauCeti.circleDensityMeasure (fun z : ℂ ↦ 2 + z.re)
  have : IsFiniteMeasure μ := TauCeti.isFiniteMeasure_circleDensityMeasure
    (((continuous_const.add Complex.continuous_re).comp
      (continuous_circleMap 0 1)).intervalIntegrable 0 (2 * Real.pi))
  have hv := szegoProdMatrix_mulVec_opuc hw.1 1; dsimp only at hv
  have hphi : (Polynomial.opucPhi μ 1).toLaurent =
      LaurentPolynomial.T 1 - LaurentPolynomial.C (1 / 4) := by
    rw [hw.2.1, map_sub, Polynomial.toLaurent_X, Polynomial.toLaurent_C]
  have hstar : (Polynomial.opucPhiStar μ 1).toLaurent =
      1 - LaurentPolynomial.C (1 / 4) * LaurentPolynomial.T 1 := by
    rw [Polynomial.opucPhiStar_def, toLaurent_circleStar (Polynomial.degree_opucPhi μ 1).le,
      hphi, laurentStar_sub, laurentStar_T, laurentStar_C, show starRingEnd ℂ (1 / 4 : ℂ) = 1 / 4
        by rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal],
      mul_sub, ← LaurentPolynomial.T_add, mul_comm (LaurentPolynomial.T _)]; simp
  exact ⟨by rw [hv.1, hphi, mul_sub, ← LaurentPolynomial.T_add]; simp, hv.2.1.trans hstar⟩

/-! ### Section 3: Expansion of $\gamma_M + \delta_M$ and $\hat{x}_{n, M}$ in `IntegerSubset` -/

/-- Entry `(1, 0)` ($\gamma_M$) of the Szegő Laurent matrix product (`main.tex:849`). -/
@[expose] noncomputable def verblunskyGamma (α : ℕ → ℂ) (M : ℕ) : LaurentPolynomial ℂ :=
  szegoProdMatrix α M 1 0

/-- Definitional unfolding of `verblunskyGamma`. -/
theorem verblunskyGamma_def (α : ℕ → ℂ) (M : ℕ) :
    verblunskyGamma α M = szegoProdMatrix α M 1 0 := rfl

@[simp] theorem verblunskyGamma_zero (α : ℕ → ℂ) : verblunskyGamma α 0 = 0 := by
  simp [verblunskyGamma_def]

/-- Entry `(1, 1)` ($\delta_M$) of the Szegő Laurent matrix product (`main.tex:849`). -/
@[expose] noncomputable def verblunskyDelta (α : ℕ → ℂ) (M : ℕ) : LaurentPolynomial ℂ :=
  szegoProdMatrix α M 1 1

/-- Definitional unfolding of `verblunskyDelta`. -/
theorem verblunskyDelta_def (α : ℕ → ℂ) (M : ℕ) :
    verblunskyDelta α M = szegoProdMatrix α M 1 1 := rfl

@[simp] theorem verblunskyDelta_zero (α : ℕ → ℂ) : verblunskyDelta α 0 = 1 := by
  simp [verblunskyDelta_def]

/-- Finite-cutoff Verblunsky intermediate coefficient $\hat{x}_{n, M}$, defined as the $z^n$
coefficient of $\gamma_M + \delta_M$ (`main.tex:842`). -/
@[expose] noncomputable def xHatCutoff (α : ℕ → ℂ) (M n : ℕ) : ℂ :=
  (verblunskyGamma α M + verblunskyDelta α M).coeff (n : ℤ)

/-- Definitional unfolding of `xHatCutoff`. -/
theorem xHatCutoff_def (α : ℕ → ℂ) (M n : ℕ) :
    xHatCutoff α M n = (verblunskyGamma α M + verblunskyDelta α M).coeff (n : ℤ) := rfl

private def pairProdList (a b : ℕ → ℂ) : List ℕ → ℂ
  | x :: y :: rest => (if x = 0 then 1 else b x) * a y * pairProdList a b rest
  | _ => 1

private def oddPairProdList (a b : ℕ → ℂ) : List ℕ → ℂ
  | [x] => if x = 0 then 1 else b x
  | x :: y :: rest => (if x = 0 then 1 else b x) * a y * oddPairProdList a b rest
  | [] => 1

/-- Alternating Verblunsky product along a sorted list of boundary points, pairing each interval
`[a, b]` with `(if a = 0 then 1 else starRingEnd ℂ (α a)) * α b`. -/
@[expose] def altAlphaProdList (α : ℕ → ℂ) : List ℕ → ℂ
  | a :: b :: rest => (if a = 0 then 1 else starRingEnd ℂ (α a)) * α b * altAlphaProdList α rest
  | _ => 1

@[simp] theorem altAlphaProdList_nil (α : ℕ → ℂ) : altAlphaProdList α [] = 1 := rfl
@[simp] theorem altAlphaProdList_singleton (α : ℕ → ℂ) (a : ℕ) : altAlphaProdList α [a] = 1 := rfl
@[simp] theorem altAlphaProdList_cons_cons (α : ℕ → ℂ) (a b : ℕ) (rest : List ℕ) :
    altAlphaProdList α (a :: b :: rest) =
      (if a = 0 then 1 else starRingEnd ℂ (α a)) * α b * altAlphaProdList α rest := rfl

private lemma pairProdList_eq_altAlphaProdList (α : ℕ → ℂ) (l : List ℕ) :
    pairProdList α (fun k ↦ starRingEnd ℂ (α k)) l = altAlphaProdList α l := by
  match l with
  | [] | [_] => rfl
  | a :: b :: rest =>
    simp [pairProdList, altAlphaProdList_cons_cons, pairProdList_eq_altAlphaProdList α rest]

/-- Alternating Verblunsky product over the intervals of an `IntegerSubset` (`main.tex:842-855,
958-961`): each component `[a_j, b_j]` contributes `α_{b_j}` if `a_j = 0` and
`α_{a_j}^* α_{b_j}` otherwise. -/
@[expose] noncomputable def altAlphaProd (α : ℕ → ℂ) (S : IntegerSubset) : ℂ :=
  altAlphaProdList α (S.boundary.sort (· ≤ ·))

/-- Definitional unfolding of `altAlphaProd`. -/
theorem altAlphaProd_def (α : ℕ → ℂ) (S : IntegerSubset) :
    altAlphaProd α S = altAlphaProdList α (S.boundary.sort (· ≤ ·)) := rfl

@[simp] theorem altAlphaProd_empty (α : ℕ → ℂ) : altAlphaProd α ∅ = 1 := by simp [altAlphaProd_def]

/-- Infinite-sum intermediate coefficient $\hat{x}_n = \sum_{S \in \mathcal{A}_n}
\mathrm{altAlphaProd}(\alpha, S)$ (`main.tex:959`). -/
@[expose] noncomputable def xHat (α : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑' S : lengthClass n, altAlphaProd α S.1

/-- Definitional unfolding of `xHat`. -/
theorem xHat_def (α : ℕ → ℂ) (n : ℕ) :
    xHat α n = ∑' S : lengthClass n, altAlphaProd α S.1 := rfl

@[simp] theorem xHat_zero (α : ℕ → ℂ) : xHat α 0 = 1 := by
  let e0 : lengthClass 0 := ⟨∅, mem_lengthClass_iff.mpr IntegerSubset.length_empty⟩
  rw [xHat_def, tsum_eq_single e0 fun S hS ↦ absurd (Subtype.ext
    (IntegerSubset.length_eq_zero_iff.mp (mem_lengthClass_iff.mp S.2))) hS]
  exact altAlphaProd_empty α

private lemma even_tail {a b : ℕ} {l : List ℕ} (h : Even (a :: b :: l).length) : Even l.length :=
  by rcases h with ⟨k, hk⟩; simp only [List.length_cons] at hk; exact ⟨k - 1, by omega⟩

private lemma odd_tail {a b : ℕ} {l : List ℕ} (h : Odd (a :: b :: l).length) : Odd l.length :=
  by rcases h with ⟨k, hk⟩; simp only [List.length_cons] at hk; exact ⟨k - 1, by omega⟩

private lemma sort_insert_of_lt {B : Finset ℕ} {M : ℕ} (hlt : ∀ x ∈ B, x < M) :
    (insert M B).sort (· ≤ ·) = B.sort (· ≤ ·) ++ [M] := by
  have hnot : M ∉ B.sort (· ≤ ·) := fun hm ↦
    absurd (hlt M ((Finset.mem_sort (· ≤ ·)).mp hm)) (lt_irrefl _)
  have hnodup : (B.sort (· ≤ ·) ++ [M]).Nodup := List.nodup_append.mpr
    ⟨B.sort_nodup _, List.nodup_singleton _, fun x hx y hy h ↦
      hnot (by rw [List.mem_singleton.mp hy] at h; exact h ▸ hx)⟩
  have hpair : (B.sort (· ≤ ·) ++ [M]).Pairwise (· ≤ ·) := List.pairwise_append.mpr
    ⟨B.pairwise_sort _, List.pairwise_singleton _ _, fun x hx y hy ↦ by
      rw [List.mem_singleton.mp hy]; exact (hlt x ((Finset.mem_sort (· ≤ ·)).mp hx)).le⟩
  rw [← show (B.sort (· ≤ ·) ++ [M]).toFinset = insert M B by ext x; simp]
  exact (List.toFinset_sort (· ≤ ·) hnodup).mpr hpair

private lemma sort_pair_of_lt {a b : ℕ} (hab : a < b) :
    ({a, b} : Finset ℕ).sort (· ≤ ·) = [a, b] := by
  rw [← show ([a, b] : List ℕ).toFinset = {a, b} by ext x; simp]
  exact (List.toFinset_sort (· ≤ ·) (by simp [hab.ne])).mpr (by simp [hab.le])

/-- Alternating Verblunsky product on a single interval `[a, b]`. -/
theorem altAlphaProd_singleInterval (α : ℕ → ℂ) {a b : ℕ} (hab : a < b) :
    altAlphaProd α (IntegerSubset.singleInterval a b hab) =
      (if a = 0 then 1 else starRingEnd ℂ (α a)) * α b := by
  rw [altAlphaProd_def, IntegerSubset.boundary_singleInterval, sort_pair_of_lt hab]; simp

/-- Alternating Verblunsky product on `[1, 2]` equals `α 2 * conj (α 1)`. -/
theorem altAlphaProd_one_two (α : ℕ → ℂ) :
    altAlphaProd α (IntegerSubset.singleInterval 1 2 (by omega)) =
      α 2 * starRingEnd ℂ (α 1) := by rw [altAlphaProd_singleInterval]; simp [mul_comm]

/-- Alternating Verblunsky product on `[0, 2]` equals `α 2`. -/
theorem altAlphaProd_zero_two (α : ℕ → ℂ) :
    altAlphaProd α (IntegerSubset.singleInterval 0 2 (by omega)) = α 2 := by
  rw [altAlphaProd_singleInterval]; simp

/-- Alternating Verblunsky product on `[0, 1] ∪ [2, 3]` equals `α 3 * conj (α 2) * α 1`. -/
theorem altAlphaProd_ofBoundary_zero_one_two_three (α : ℕ → ℂ) :
    altAlphaProd α (IntegerSubset.ofBoundary {0, 1, 2, 3} (by decide)) =
      α 3 * starRingEnd ℂ (α 2) * α 1 := by
  have hsort : ({0, 1, 2, 3} : Finset ℕ).sort (· ≤ ·) = [0, 1, 2, 3] := by
    rw [← show ([0, 1, 2, 3] : List ℕ).toFinset = {0, 1, 2, 3} by decide]
    exact (List.toFinset_sort (· ≤ ·) (by decide)).mpr (by decide)
  rw [altAlphaProd_def, IntegerSubset.boundary_ofBoundary, hsort]
  simp only [altAlphaProdList_cons_cons, altAlphaProdList_nil, ↓reduceIte, one_mul, mul_one]
  norm_num; ring

private lemma oddIntervalLength_append_singleton {l : List ℕ} (heven : Even l.length) (M : ℕ) :
    oddIntervalLength M (l ++ [M]) = intervalListLength l := by
  match l with
  | [] => simp | [_] => simp at heven
  | _ :: _ :: _ =>
    rw [List.cons_append, List.cons_append, oddIntervalLength_cons_cons,
      intervalListLength_cons_cons, oddIntervalLength_append_singleton (even_tail heven) M]

private lemma intervalListLength_append_singleton {l : List ℕ} (hodd : Odd l.length) (M : ℕ) :
    intervalListLength (l ++ [M]) = oddIntervalLength M l := by
  match l with
  | [] => simp at hodd | [_] => simp
  | _ :: _ :: _ =>
    rw [List.cons_append, List.cons_append, intervalListLength_cons_cons,
      oddIntervalLength_cons_cons, intervalListLength_append_singleton (odd_tail hodd) M]

private lemma oddIntervalLength_succ {M : ℕ} {l : List ℕ} (hodd : Odd l.length)
    (hle : ∀ x ∈ l, x ≤ M) : oddIntervalLength (M + 1) l = oddIntervalLength M l + 1 := by
  match l with
  | [] => simp at hodd | [a] => have := hle a (by simp); simp; omega
  | _ :: _ :: _ => rw [oddIntervalLength_cons_cons, oddIntervalLength_cons_cons,
      oddIntervalLength_succ (odd_tail hodd) (fun z hz ↦ hle z (by simp [hz]))]; omega

private lemma pairProdList_append_singleton (a b : ℕ → ℂ) {l : List ℕ}
    (hodd : Odd l.length) (M : ℕ) : pairProdList a b (l ++ [M]) = oddPairProdList a b l * a M := by
  match l with
  | [] => simp at hodd | [_] => simp [pairProdList, oddPairProdList]
  | _ :: _ :: _ => rw [List.cons_append, List.cons_append, pairProdList, oddPairProdList,
      pairProdList_append_singleton a b (odd_tail hodd) M]; ring

private lemma oddPairProdList_append_succ (a b : ℕ → ℂ) {l : List ℕ}
    (heven : Even l.length) (M : ℕ) :
    oddPairProdList a b (l ++ [M + 1]) = pairProdList a b l * b (M + 1) := by
  match l with
  | [] => simp [oddPairProdList, pairProdList] | [_] => simp at heven
  | _ :: _ :: _ => rw [List.cons_append, List.cons_append, oddPairProdList, pairProdList,
      oddPairProdList_append_succ a b (even_tail heven) M]; ring

private def oddFinsetsLe (M : ℕ) : Finset (Finset ℕ) :=
  (Finset.range (M + 1)).powerset.filter fun B : Finset ℕ ↦ B.card % 2 = 1

private lemma mem_oddFinsetsLe_iff {M : ℕ} {B : Finset ℕ} :
    B ∈ oddFinsetsLe M ↔ (∀ i ∈ B, i ≤ M) ∧ Odd B.card := by
  simp only [oddFinsetsLe, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
    Finset.mem_range, Nat.lt_succ_iff, Nat.odd_iff]

private noncomputable def twoProdEvenSum (a b : ℕ → ℂ) (M : ℕ) : LaurentPolynomial ℂ :=
  ∑ B ∈ boundedEvenFinset M, LaurentPolynomial.C (pairProdList a b (B.sort (· ≤ ·))) *
    LaurentPolynomial.T (intervalListLength (B.sort (· ≤ ·)) : ℤ)

private noncomputable def twoProdOddSum (a b : ℕ → ℂ) (M : ℕ) : LaurentPolynomial ℂ :=
  ∑ B ∈ oddFinsetsLe M, LaurentPolynomial.C (oddPairProdList a b (B.sort (· ≤ ·))) *
    LaurentPolynomial.T ((oddIntervalLength M (B.sort (· ≤ ·)) : ℤ) - (M : ℤ))

private lemma twoProdEvenSum_zero (a b : ℕ → ℂ) : twoProdEvenSum a b 0 = 1 := by
  have hsub : boundedEvenFinset 0 = {∅} := by
    ext B; rw [mem_boundedEvenFinset_iff, Finset.mem_singleton]
    exact ⟨fun ⟨hle, he⟩ ↦ (Finset.subset_singleton_iff.mp fun i hi ↦ Finset.mem_singleton.mpr
      (Nat.le_zero.mp (hle i hi))).resolve_right fun h ↦ by simp [h] at he, by rintro rfl; simp⟩
  simp [twoProdEvenSum, hsub, pairProdList]

private lemma twoProdOddSum_zero (a b : ℕ → ℂ) : twoProdOddSum a b 0 = 1 := by
  have hsub : oddFinsetsLe 0 = {{0}} := by
    ext B; rw [mem_oddFinsetsLe_iff, Finset.mem_singleton]
    exact ⟨fun ⟨hle, ho⟩ ↦ (Finset.subset_singleton_iff.mp fun i hi ↦ Finset.mem_singleton.mpr
      (Nat.le_zero.mp (hle i hi))).resolve_left fun h ↦ by simp [h] at ho, by rintro rfl; simp⟩
  simp [twoProdOddSum, hsub, oddPairProdList]

private lemma le_of_le_succ_notMem {B : Finset ℕ} {M : ℕ}
    (hle : ∀ i ∈ B, i ≤ M + 1) (hn : M + 1 ∉ B) : ∀ i ∈ B, i ≤ M :=
  fun i hi ↦ Nat.lt_succ_iff.mp (lt_of_le_of_ne (hle i hi) fun h ↦ hn (by subst h; exact hi))

private lemma mem_erase_succ_le {B : Finset ℕ} {M : ℕ} (hle : ∀ i ∈ B, i ≤ M + 1) :
    ∀ x ∈ B.erase (M + 1), x ≤ M := fun x hx ↦ Nat.lt_succ_iff.mp
  (lt_of_le_of_ne (hle x (Finset.mem_of_mem_erase hx)) (Finset.mem_erase.mp hx).1)

private lemma mem_insert_succ_le {B' : Finset ℕ} {M : ℕ} (hle : ∀ i ∈ B', i ≤ M) :
    ∀ i ∈ insert (M + 1) B', i ≤ M + 1 := fun i hi ↦
  (Finset.mem_insert.mp hi).elim (· ▸ le_rfl) fun h ↦ (hle i h).trans (Nat.le_succ M)

private lemma sum_filter_mem_insert {γ : Type*} [AddCommMonoid γ] (M : ℕ)
    (S₁ S₂ : Finset (Finset ℕ)) (f : Finset ℕ → γ)
    (h12 : ∀ B ∈ S₁, M + 1 ∈ B → B.erase (M + 1) ∈ S₂)
    (h21 : ∀ B' ∈ S₂, insert (M + 1) B' ∈ S₁ ∧ M + 1 ∉ B') :
    ∑ B ∈ S₁.filter (fun B ↦ M + 1 ∈ B), f B = ∑ B' ∈ S₂, f (insert (M + 1) B') :=
  Finset.sum_nbij' (fun B ↦ B.erase (M + 1)) (fun B' ↦ insert (M + 1) B')
    (fun B hB ↦ h12 B (Finset.mem_filter.mp hB).1 (Finset.mem_filter.mp hB).2)
    (fun B' hB' ↦ Finset.mem_filter.mpr ⟨(h21 B' hB').1, Finset.mem_insert_self _ _⟩)
    (fun B hB ↦ Finset.insert_erase (Finset.mem_filter.mp hB).2)
    (fun B' hB' ↦ Finset.erase_insert (h21 B' hB').2)
    (fun B hB ↦ by rw [Finset.insert_erase (Finset.mem_filter.mp hB).2])

private lemma twoProdEvenSum_succ (a b : ℕ → ℂ) (M : ℕ) :
    twoProdEvenSum a b (M + 1) = twoProdEvenSum a b M +
      LaurentPolynomial.C (a (M + 1)) * LaurentPolynomial.T ((M + 1 : ℕ) : ℤ) *
        twoProdOddSum a b M := by
  classical rw [twoProdEvenSum, twoProdEvenSum, twoProdOddSum]
  have hnot : (boundedEvenFinset (M + 1)).filter (fun B ↦ M + 1 ∉ B) = boundedEvenFinset M := by
    ext B; simp only [Finset.mem_filter, mem_boundedEvenFinset_iff]
    exact ⟨fun ⟨⟨hle, he⟩, hn⟩ ↦ ⟨le_of_le_succ_notMem hle hn, he⟩, fun ⟨hle, he⟩ ↦
      ⟨⟨fun i hi ↦ (hle i hi).trans (Nat.le_succ M), he⟩, fun hm ↦ absurd (hle _ hm) (by omega)⟩⟩
  rw [← Finset.sum_filter_add_sum_filter_not (boundedEvenFinset (M + 1)) (fun B ↦ M + 1 ∈ B),
    add_comm, hnot, Finset.mul_sum]; congr 1
  rw [sum_filter_mem_insert M (boundedEvenFinset (M + 1)) (oddFinsetsLe M) _
    (fun B hB hm ↦ by
      rcases mem_boundedEvenFinset_iff.mp hB with ⟨hle, ⟨k, hk⟩⟩
      have hc := Finset.card_erase_add_one hm
      exact mem_oddFinsetsLe_iff.mpr ⟨mem_erase_succ_le hle, ⟨k - 1, by omega⟩⟩)
    (fun B' hB' ↦ by
      rcases mem_oddFinsetsLe_iff.mp hB' with ⟨hle, ho⟩
      have hn : M + 1 ∉ B' := fun h ↦ absurd (hle _ h) (by omega)
      exact ⟨mem_boundedEvenFinset_iff.mpr ⟨mem_insert_succ_le hle,
        Finset.card_insert_of_notMem hn ▸ Odd.add_one ho⟩, hn⟩)]
  refine Finset.sum_congr rfl fun B' hB' ↦ ?_
  rcases mem_oddFinsetsLe_iff.mp hB' with ⟨hle, hodd⟩
  have hodd' : Odd (B'.sort (· ≤ ·)).length := by rw [Finset.length_sort]; exact hodd
  rw [sort_insert_of_lt fun x hx ↦ Nat.lt_succ_of_le (hle x hx),
    pairProdList_append_singleton a b hodd', intervalListLength_append_singleton hodd',
    oddIntervalLength_succ hodd' fun x hx ↦ hle x ((Finset.mem_sort (· ≤ ·)).mp hx),
    map_mul, show ((oddIntervalLength M (B'.sort (· ≤ ·)) + 1 : ℕ) : ℤ) = ((M + 1 : ℕ) : ℤ) +
      ((oddIntervalLength M (B'.sort (· ≤ ·)) : ℤ) - (M : ℤ)) by push_cast; omega,
    LaurentPolynomial.T_add]; ring

private lemma twoProdOddSum_succ (a b : ℕ → ℂ) (M : ℕ) :
    twoProdOddSum a b (M + 1) = twoProdOddSum a b M +
      LaurentPolynomial.C (b (M + 1)) * LaurentPolynomial.T (-((M + 1 : ℕ) : ℤ)) *
        twoProdEvenSum a b M := by
  classical rw [twoProdOddSum, twoProdOddSum, twoProdEvenSum]
  have hnot : (oddFinsetsLe (M + 1)).filter (fun B ↦ M + 1 ∉ B) = oddFinsetsLe M := by
    ext B; simp only [Finset.mem_filter, mem_oddFinsetsLe_iff]
    exact ⟨fun ⟨⟨hle, ho⟩, hn⟩ ↦ ⟨le_of_le_succ_notMem hle hn, ho⟩, fun ⟨hle, ho⟩ ↦
      ⟨⟨fun i hi ↦ (hle i hi).trans (Nat.le_succ M), ho⟩, fun hm ↦ absurd (hle _ hm) (by omega)⟩⟩
  rw [← Finset.sum_filter_add_sum_filter_not (oddFinsetsLe (M + 1)) (fun B ↦ M + 1 ∈ B),
    add_comm, hnot, Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun B hB ↦ ?_) ?_
  · rcases mem_oddFinsetsLe_iff.mp hB with ⟨hle, hodd⟩
    have hodd' : Odd (B.sort (· ≤ ·)).length := by rw [Finset.length_sort]; exact hodd
    rw [oddIntervalLength_succ hodd' fun x hx ↦ hle x ((Finset.mem_sort (· ≤ ·)).mp hx)]
    congr 2; push_cast; omega
  rw [sum_filter_mem_insert M (oddFinsetsLe (M + 1)) (boundedEvenFinset M) _
    (fun B hB hm ↦ by
      rcases mem_oddFinsetsLe_iff.mp hB with ⟨hle, ⟨k, hk⟩⟩
      have hc := Finset.card_erase_add_one hm
      exact mem_boundedEvenFinset_iff.mpr ⟨mem_erase_succ_le hle, ⟨k, by omega⟩⟩)
    (fun B' hB' ↦ by
      rcases mem_boundedEvenFinset_iff.mp hB' with ⟨hle, he⟩
      have hn : M + 1 ∉ B' := fun h ↦ absurd (hle _ h) (by omega)
      exact ⟨mem_oddFinsetsLe_iff.mpr ⟨mem_insert_succ_le hle,
        Finset.card_insert_of_notMem hn ▸ Even.add_one he⟩, hn⟩)]
  refine Finset.sum_congr rfl fun B' hB' ↦ ?_
  rcases mem_boundedEvenFinset_iff.mp hB' with ⟨hle, heven⟩
  have heven' : Even (B'.sort (· ≤ ·)).length := by rw [Finset.length_sort]; exact heven
  rw [sort_insert_of_lt fun x hx ↦ Nat.lt_succ_of_le (hle x hx),
    oddPairProdList_append_succ a b heven' M, oddIntervalLength_append_singleton heven', map_mul,
    show ((intervalListLength (B'.sort (· ≤ ·)) : ℤ) - ((M + 1 : ℕ) : ℤ)) =
      (-((M + 1 : ℕ) : ℤ)) + (intervalListLength (B'.sort (· ≤ ·)) : ℤ) by omega,
    LaurentPolynomial.T_add]; ring

private lemma twoProdMatrix_mulVec_ones (a b : ℕ → ℂ) (M : ℕ) :
    ((twoProdMatrix a b M) *ᵥ (fun _ : Fin 2 ↦ (1 : LaurentPolynomial ℂ))) 0 =
        twoProdOddSum a b M ∧
      ((twoProdMatrix a b M) *ᵥ (fun _ : Fin 2 ↦ (1 : LaurentPolynomial ℂ))) 1 =
        twoProdEvenSum a b M := by
  induction M with
  | zero => simp [twoProdMatrix, Matrix.one_mulVec, twoProdOddSum_zero, twoProdEvenSum_zero]
  | succ M ih =>
    rcases ih with ⟨ih0, ih1⟩
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, mul_one] at ih0 ih1
    rw [twoProdMatrix, ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, twoStepMatrix,
      Matrix.of_apply, one_mul, mul_one]
    exact ⟨by rw [ih0, ih1, twoProdOddSum_succ], by rw [ih0, ih1, twoProdEvenSum_succ, add_comm]⟩

private lemma sum_boundedSet_eq {γ : Type*} [AddCommMonoid γ] (M : ℕ) (f : IntegerSubset → γ) :
    ∑ S ∈ boundedSet M, f S =
      ∑ B ∈ (boundedEvenFinset M).attach,
        f (IntegerSubset.ofBoundary B.1 (mem_boundedEvenFinset_iff.mp B.2).2) := by
  rw [boundedSet_def, Finset.sum_image]
  intro B₁ _ B₂ _ h; apply Subtype.ext
  simpa [IntegerSubset.boundary_ofBoundary] using congrArg IntegerSubset.boundary h

/-- Exact expansion of $\gamma_M + \delta_M$ (`verblunskyGamma α M + verblunskyDelta α M`) as a
finite Laurent polynomial over `boundedSet M` (`main.tex:842-855, 958-961`). -/
theorem verblunskyGamma_add_verblunskyDelta_eq (α : ℕ → ℂ) (M : ℕ) :
    verblunskyGamma α M + verblunskyDelta α M =
      ∑ S ∈ boundedSet M,
        LaurentPolynomial.C (altAlphaProd α S) * LaurentPolynomial.T (S.length : ℤ) := by
  rw [show verblunskyGamma α M + verblunskyDelta α M = ((szegoProdMatrix α M) *ᵥ
      (fun _ : Fin 2 ↦ (1 : LaurentPolynomial ℂ))) 1 by
        simp [verblunskyGamma_def, verblunskyDelta_def, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two],
    szegoProdMatrix_eq_twoProdMatrix, (twoProdMatrix_mulVec_ones _ _ M).2,
    twoProdEvenSum, sum_boundedSet_eq]; symm
  refine (Finset.sum_congr rfl fun B _ ↦ ?_).trans (Finset.sum_attach _ _)
  rw [altAlphaProd_def, IntegerSubset.length_def, IntegerSubset.boundary_ofBoundary,
    pairProdList_eq_altAlphaProdList]

private lemma coeff_one_apply (n : ℤ) :
    (1 : LaurentPolynomial ℂ).coeff n = if n = 0 then 1 else 0 := by
  rw [← LaurentPolynomial.T_zero, ← one_mul (LaurentPolynomial.T 0),
    ← map_one LaurentPolynomial.C, coeff_C_mul_T]; simp [eq_comm]

private lemma coeff_sum_boundedSet (α : ℕ → ℂ) (M n : ℕ) :
    (∑ S ∈ boundedSet M, LaurentPolynomial.C (altAlphaProd α S) *
      LaurentPolynomial.T (S.length : ℤ)).coeff (n : ℤ) =
      ∑ S ∈ boundedLengthClass n M, altAlphaProd α S := by
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  simp_rw [fun S : IntegerSubset ↦ show (LaurentPolynomial.C (altAlphaProd α S) *
    LaurentPolynomial.T (S.length : ℤ)).coeff (n : ℤ) =
    if S.length = n then altAlphaProd α S else 0 by simp [coeff_C_mul_T], ← Finset.sum_filter]
  exact Finset.sum_congr (by ext S; simp only [Finset.mem_filter, mem_boundedSet_iff,
    mem_boundedLengthClass_iff, and_comm]) fun _ _ ↦ rfl

/-- Finite-cutoff expansion of `xHatCutoff α M n` as a sum of `altAlphaProd α S` over
$\mathcal{A}_{n, M} = \mathrm{boundedLengthClass}\;n\;M$ (`main.tex:842, 958-961`). -/
theorem xHatCutoff_eq_sum_boundedLengthClass (α : ℕ → ℂ) (M n : ℕ) :
    xHatCutoff α M n = ∑ S ∈ boundedLengthClass n M, altAlphaProd α S := by
  rw [xHatCutoff_def, verblunskyGamma_add_verblunskyDelta_eq, coeff_sum_boundedSet]

@[simp] theorem xHatCutoff_zero_right (α : ℕ → ℂ) (M : ℕ) : xHatCutoff α M 0 = 1 := by
  rw [xHatCutoff_eq_sum_boundedLengthClass, show boundedLengthClass 0 M = {∅} by
    ext S; rw [mem_boundedLengthClass_iff, Finset.mem_singleton, IntegerSubset.length_eq_zero_iff]
    exact ⟨And.left, by rintro rfl; simp⟩, Finset.sum_singleton, altAlphaProd_empty]

/-- For `M < n`, no subset in $[0, M]$ has length `n`, so `xHatCutoff α M n = 0`. -/
theorem xHatCutoff_eq_zero_of_lt {α : ℕ → ℂ} {M n : ℕ} (h : M < n) : xHatCutoff α M n = 0 := by
  rw [xHatCutoff_eq_sum_boundedLengthClass, show boundedLengthClass n M = ∅ from
    Finset.eq_empty_iff_forall_notMem.mpr fun S hS ↦ by
      rcases mem_boundedLengthClass_iff.mp hS with ⟨hlen, hsub⟩
      have := IntegerSubset.length_le_of_subset_Icc hsub; omega, Finset.sum_empty]

/-- Concrete witness at $M = 1, n = 1$: `xHatCutoff α 1 1 = α 1`. -/
theorem xHatCutoff_one_one (α : ℕ → ℂ) : xHatCutoff α 1 1 = α 1 := by
  rw [xHatCutoff_def, verblunskyGamma_def, verblunskyDelta_def]
  simp only [szegoProdMatrix_succ, szegoProdMatrix_zero, mul_one,
    szegoStepMatrix_one_zero, szegoStepMatrix_one_one]
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul_T, coeff_one_apply]; simp

/-- Concrete witness at $M = 2, n = 1$ (`main.tex:842` non-stabilization):
`xHatCutoff α 2 1 = α 1 + α 2 * starRingEnd ℂ (α 1)` because `[1, 2] ∈ boundedLengthClass 1 2`
contributes `α 2 * starRingEnd ℂ (α 1)`, so `xHatCutoff α M n` does not stabilize at $M = n$. -/
theorem xHatCutoff_two_one (α : ℕ → ℂ) :
    xHatCutoff α 2 1 = α 1 + α 2 * starRingEnd ℂ (α 1) := by
  rw [xHatCutoff_def, verblunskyGamma_def, verblunskyDelta_def]
  simp only [szegoProdMatrix_succ, szegoProdMatrix_zero, mul_one, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.isValue, szegoStepMatrix_one_zero, szegoStepMatrix_one_one,
    szegoStepMatrix_zero_zero, szegoStepMatrix_zero_one, one_mul, mul_one,
    show LaurentPolynomial.C (α 2) * LaurentPolynomial.T ((1 + 1 : ℕ) : ℤ) *
      (LaurentPolynomial.C (starRingEnd ℂ (α 1)) * LaurentPolynomial.T (-((0 + 1 : ℕ) : ℤ))) =
      LaurentPolynomial.C (α 2 * starRingEnd ℂ (α 1)) * LaurentPolynomial.T 1 by
      rw [mul_mul_mul_comm, ← map_mul, ← LaurentPolynomial.T_add]; norm_num]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul_T, coeff_one_apply]; simp

/-- In-domain non-stabilization witness at `n = 1` for $\alpha_k \equiv 1/2 \in \Delta$:
`xHatCutoff α 1 1 = 1/2` jumps to `xHatCutoff α 2 1 = 3/4` at `M = 2` (`main.tex:780, 842`). -/
theorem xHatCutoff_not_stable_witness :
    let α : ℕ → ℂ := fun _ ↦ (1 / 2 : ℂ)
    (∀ n : ℕ, ‖α n‖ < 1) ∧ xHatCutoff α 1 1 ≠ xHatCutoff α 2 1 := by
  intro α
  refine ⟨fun _ ↦ by dsimp only [α]; norm_num, ?_⟩
  rw [xHatCutoff_one_one, xHatCutoff_two_one]
  dsimp only [α]
  norm_num

private lemma tendsto_boundedSet_atTop :
    Filter.Tendsto boundedSet Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_atTop.mpr fun F ↦
    ⟨F.sup (fun S ↦ S.boundary.sup id), fun M hM S hS ↦ ?_⟩
  rw [mem_boundedSet_iff, IntegerSubset.toSet_subset_Icc_iff]
  exact fun i hi ↦ le_trans (Finset.le_sup (f := id) hi)
    (le_trans (Finset.le_sup (f := fun T : IntegerSubset ↦ T.boundary.sup id) hS) hM)

/-- Under summability of `altAlphaProd α` over `lengthClass n`, the finite-cutoff coefficient
`xHatCutoff α M n` converges to `xHat α n` as $M \to \infty$. -/
theorem tendsto_xHatCutoff_of_summable {α : ℕ → ℂ} {n : ℕ}
    (hs : Summable fun S : lengthClass n ↦ altAlphaProd α S.1) :
    Filter.Tendsto (fun M ↦ xHatCutoff α M n) Filter.atTop (nhds (xHat α n)) := by
  let b : ℕ → Finset (lengthClass n) := fun M ↦ (boundedLengthClass n M).attach.map
    ⟨fun S : {S : IntegerSubset // S ∈ boundedLengthClass n M} ↦
        (⟨S.1, mem_lengthClass_iff.mpr (mem_boundedLengthClass_iff.mp S.2).1⟩ : lengthClass n),
      fun _ _ h ↦ Subtype.ext (congrArg (fun x : lengthClass n ↦ x.1) h)⟩
  have hb_top : Filter.Tendsto b Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun F ↦ ⟨F.sup (fun S ↦ S.1.boundary.sup id), fun M hM S hS ↦ by
      simp only [b, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨S.1, mem_boundedLengthClass_iff.mpr ⟨mem_lengthClass_iff.mp S.2,
        IntegerSubset.toSet_subset_Icc_iff.mpr fun i hi ↦ le_trans (Finset.le_sup (f := id) hi)
          (le_trans (Finset.le_sup (f := fun T : lengthClass n ↦ T.1.boundary.sup id) hS) hM)⟩,
        Subtype.ext rfl⟩⟩
  rw [xHat_def]; convert hs.hasSum.comp hb_top using 1; ext M; dsimp only [Function.comp_def]
  rw [xHatCutoff_eq_sum_boundedLengthClass]; simp only [b, Finset.sum_map]
  exact (Finset.sum_attach (boundedLengthClass n M) (fun S ↦ altAlphaProd α S)).symm

/-! ### Section 4: Generating-Function Remark (`main.tex:974-1011`) -/

/-- Single-step $2 \times 2$ generating-function matrix
$\begin{pmatrix} 1 & \eta_i z^{-i} \\ \eta_i z^i & 1 \end{pmatrix}$ with
$\eta_i = (i\beta + 1)^{-1}$ (`main.tex:988-1004`). -/
@[expose] noncomputable def genFunStepMatrix (β : ℂ) (i : ℕ) :
    Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ) :=
  let η : ℂ := ((i : ℂ) * β + 1)⁻¹
  Matrix.of fun r c : Fin 2 ↦ match r, c with
    | 0, 0 => 1 | 0, 1 => LaurentPolynomial.C η * LaurentPolynomial.T (-(i : ℤ))
    | 1, 0 => LaurentPolynomial.C η * LaurentPolynomial.T (i : ℤ) | 1, 1 => 1

/-- Definitional unfolding of `genFunStepMatrix`. -/
theorem genFunStepMatrix_def (β : ℂ) (i : ℕ) :
    genFunStepMatrix β i = Matrix.of fun r c : Fin 2 ↦ match r, c with
      | 0, 0 => 1 | 0, 1 => LaurentPolynomial.C ((i : ℂ) * β + 1)⁻¹ * LaurentPolynomial.T (-(i : ℤ))
      | 1, 0 => LaurentPolynomial.C ((i : ℂ) * β + 1)⁻¹ * LaurentPolynomial.T (i : ℤ) | 1, 1 => 1 :=
  rfl

@[simp] theorem genFunStepMatrix_zero_zero (β : ℂ) (i : ℕ) : genFunStepMatrix β i 0 0 = 1 := rfl
@[simp] theorem genFunStepMatrix_zero_one (β : ℂ) (i : ℕ) : genFunStepMatrix β i 0 1 =
    LaurentPolynomial.C ((i : ℂ) * β + 1)⁻¹ * LaurentPolynomial.T (-(i : ℤ)) := rfl
@[simp] theorem genFunStepMatrix_one_zero (β : ℂ) (i : ℕ) : genFunStepMatrix β i 1 0 =
    LaurentPolynomial.C ((i : ℂ) * β + 1)⁻¹ * LaurentPolynomial.T (i : ℤ) := rfl
@[simp] theorem genFunStepMatrix_one_one (β : ℂ) (i : ℕ) : genFunStepMatrix β i 1 1 = 1 := rfl

/-- Left-ordered finite cutoff product $G_M G_{M-1} \cdots G_1 G_0$ of the generating-function
transfer matrices (`main.tex:987-1000`). -/
@[expose] noncomputable def genFunProdMatrix (β : ℂ) :
    ℕ → Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ)
  | 0 => genFunStepMatrix β 0 | M + 1 => genFunStepMatrix β (M + 1) * genFunProdMatrix β M

@[simp] theorem genFunProdMatrix_zero (β : ℂ) : genFunProdMatrix β 0 = genFunStepMatrix β 0 := rfl
@[simp] theorem genFunProdMatrix_succ (β : ℂ) (M : ℕ) :
    genFunProdMatrix β (M + 1) = genFunStepMatrix β (M + 1) * genFunProdMatrix β M := rfl

private lemma genFunProdMatrix_eq_twoProdMatrix_mul (β : ℂ) (M : ℕ) :
    genFunProdMatrix β M = twoProdMatrix (fun k ↦ ((k : ℂ) * β + 1)⁻¹)
      (fun k ↦ ((k : ℂ) * β + 1)⁻¹) M * genFunStepMatrix β 0 := by
  induction M with | zero => simp [twoProdMatrix] | succ M ih =>
    rw [genFunProdMatrix_succ, ih, show genFunStepMatrix β (M + 1) =
      twoStepMatrix (((M + 1 : ℕ) : ℂ) * β + 1)⁻¹ (((M + 1 : ℕ) : ℂ) * β + 1)⁻¹ (M + 1) by
      ext r c; fin_cases r <;> fin_cases c <;> rfl, ← Matrix.mul_assoc]; rfl

/-- Because $G_0 = [[1, 1], [1, 1]]$ has equal columns, both columns of `genFunProdMatrix β M` are
equal and row `0` is the $T \mapsto T^{-1}$ inversion of row `1`. -/
theorem genFunProdMatrix_col_and_invert (β : ℂ) (M : ℕ) :
    genFunProdMatrix β M 0 1 = genFunProdMatrix β M 0 0 ∧
      genFunProdMatrix β M 1 0 = genFunProdMatrix β M 1 1 ∧
      genFunProdMatrix β M 0 0 = LaurentPolynomial.invert (genFunProdMatrix β M 1 1) := by
  induction M with | zero => simp | succ M ih =>
    rcases ih with ⟨h01, h10, hinv⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp only [genFunProdMatrix_succ, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.isValue, genFunStepMatrix_zero_zero, genFunStepMatrix_zero_one, genFunStepMatrix_one_zero,
      genFunStepMatrix_one_one, one_mul, map_add, map_mul, LaurentPolynomial.invert_C,
      LaurentPolynomial.invert_T] <;>
      first | (rw [h01, h10]; done) |
        rw [h01, hinv, h10, LaurentPolynomial.involutive_invert _, add_comm]

private lemma pairProdList_eta_eq_prod {β : ℂ} {l : List ℕ} (hl : l.SortedLT)
    (heven : Even l.length) :
    pairProdList (fun k ↦ ((k : ℂ) * β + 1)⁻¹) (fun k ↦ ((k : ℂ) * β + 1)⁻¹) l =
      (l.map fun i : ℕ ↦ ((i : ℂ) * β + 1)⁻¹).prod := by
  match l with
  | [] => simp [pairProdList] | [_] => simp at heven
  | x :: y :: rest =>
    have hcons := List.sortedLT_cons.mp hl; have hcons2 := List.sortedLT_cons.mp hcons.2
    rw [pairProdList, pairProdList_eta_eq_prod hcons2.2 (even_tail heven),
      List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
      show (if x = 0 then (1 : ℂ) else ((x : ℂ) * β + 1)⁻¹) = ((x : ℂ) * β + 1)⁻¹ by
        split_ifs <;> simp [*], mul_assoc]

/-- Exact finite-cutoff expansion of entry `(1, 1)` of `genFunProdMatrix β M` over
`boundedSet M`: $\sum_{S \subset [0, M]} w_\beta(S) z^{|S|}$ (`main.tex:983-1009`). -/
theorem genFunProdMatrix_one_one_eq (β : ℂ) (M : ℕ) :
    genFunProdMatrix β M 1 1 =
      ∑ S ∈ boundedSet M,
        LaurentPolynomial.C (S.paramWeight β) * LaurentPolynomial.T (S.length : ℤ) := by
  let η : ℕ → ℂ := fun k ↦ ((k : ℂ) * β + 1)⁻¹
  have h11 : genFunProdMatrix β M 1 1 =
      ((twoProdMatrix η η M) *ᵥ (fun _ : Fin 2 ↦ (1 : LaurentPolynomial ℂ))) 1 := by
    rw [genFunProdMatrix_eq_twoProdMatrix_mul]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, η]
  rw [h11, (twoProdMatrix_mulVec_ones η η M).2, twoProdEvenSum, sum_boundedSet_eq]; symm
  refine (Finset.sum_congr rfl fun B _ ↦ ?_).trans (Finset.sum_attach _ _)
  have hB := (mem_boundedEvenFinset_iff.mp B.2).2
  rw [IntegerSubset.length_def, IntegerSubset.boundary_ofBoundary, IntegerSubset.paramWeight_def,
    IntegerSubset.boundary_ofBoundary, pairProdList_eta_eq_prod (Finset.sortedLT_sort B.1)
      (by simpa using hB),
    Finset.prod_eq_multiset_prod, ← Finset.sort_eq B.1 (· ≤ ·), Multiset.map_coe, Multiset.prod_coe]

/-- Exact finite-cutoff expansion of entry `(0, 0)` of `genFunProdMatrix β M` over
`boundedSet M`: $\sum_{S \subset [0, M]} w_\beta(S) z^{-|S|}$, realizing $A(1/x)$ rather than
$A(x)$ (`main.tex:983-1000`). -/
theorem genFunProdMatrix_zero_zero_eq (β : ℂ) (M : ℕ) :
    genFunProdMatrix β M 0 0 =
      ∑ S ∈ boundedSet M,
        LaurentPolynomial.C (S.paramWeight β) * LaurentPolynomial.T (-(S.length : ℤ)) := by
  rw [(genFunProdMatrix_col_and_invert β M).2.2, genFunProdMatrix_one_one_eq, map_sum]
  exact Finset.sum_congr rfl fun S _ ↦ by simp

/-- Generating-function convergence of the `(1, 1)` entry of `genFunProdMatrix β M`: for $\beta \neq
0$ (avoiding $-1/i$) and $\|x\| < 1$, `laurentEval x (genFunProdMatrix β M 1 1)` converges to
$(1 - x)^{-1/\beta}$ (`main.tex:1006-1010`). -/
theorem tendsto_eval_genFunProdMatrix_one_one {β x : ℂ} (hβ0 : β ≠ 0)
    (hβ : ∀ i : ℕ, 1 ≤ i → (i : ℂ) * β + 1 ≠ 0) (hx : ‖x‖ < 1) :
    Filter.Tendsto (fun M ↦ laurentEval x (genFunProdMatrix β M 1 1))
      Filter.atTop (nhds (1 / (1 - x) ^ (β⁻¹))) := by
  have heq : (fun M ↦ laurentEval x (genFunProdMatrix β M 1 1)) =
      fun M ↦ ∑ S ∈ boundedSet M, S.paramWeight β * x ^ S.length := by
    ext M; rw [genFunProdMatrix_one_one_eq, laurentEval_sum]
    exact Finset.sum_congr rfl fun S _ ↦ by rw [laurentEval_C_mul_T, zpow_natCast]
  rw [heq]; exact (hasSum_superTelescoping hβ0 hβ hx).comp tendsto_boundedSet_atTop

/-- Unit-evaluation (`LaurentPolynomial.smeval`) form of `tendsto_eval_genFunProdMatrix_one_one`
for $0 < \|x\| < 1$. -/
theorem tendsto_smeval_genFunProdMatrix_one_one {β x : ℂ} (hβ0 : β ≠ 0)
    (hβ : ∀ i : ℕ, 1 ≤ i → (i : ℂ) * β + 1 ≠ 0) (hx0 : x ≠ 0) (hx : ‖x‖ < 1) :
    Filter.Tendsto (fun M ↦ (genFunProdMatrix β M 1 1).smeval (Units.mk0 x hx0))
      Filter.atTop (nhds (1 / (1 - x) ^ (β⁻¹))) := by
  simpa only [← laurentEval_eq_smeval hx0] using tendsto_eval_genFunProdMatrix_one_one hβ0 hβ hx

/-- Discrepancy witness for `main.tex:983-1000`: at $M = 1$, $\beta = 1$, $x = 1/2$, entry
`(0, 0)` of `genFunProdMatrix 1 1` evaluates to $1 + \frac{1}{2} \cdot 2 = 2$ (the $A(1/x)$
entry), whereas entry `(1, 1)` evaluates to $1 + \frac{1}{2} \cdot \frac{1}{2} = \frac{5}{4}$
(the $A(x)$ entry), showing `main.tex:984-985` swapped the `(0, 0)` and `(1, 1)` positions. -/
theorem genFunProdMatrix_one_swap_witness :
    laurentEval (1 / 2) (genFunProdMatrix 1 1 0 0) = 2 ∧
      laurentEval (1 / 2) (genFunProdMatrix 1 1 1 1) = 5 / 4 ∧
      laurentEval (1 / 2) (genFunProdMatrix 1 1 0 0) ≠
        laurentEval (1 / 2) (genFunProdMatrix 1 1 1 1) := by
  have h00 : genFunProdMatrix 1 1 0 0 =
      1 + LaurentPolynomial.C (1 / 2) * LaurentPolynomial.T (-1) := by
    simp only [genFunProdMatrix_succ, genFunProdMatrix_zero, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.isValue, genFunStepMatrix_zero_zero, genFunStepMatrix_zero_one, mul_one]; norm_num
  have h11 : genFunProdMatrix 1 1 1 1 =
      1 + LaurentPolynomial.C (1 / 2) * LaurentPolynomial.T 1 := by
    simp only [genFunProdMatrix_succ, genFunProdMatrix_zero, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.isValue, genFunStepMatrix_one_zero, genFunStepMatrix_one_one, genFunStepMatrix_zero_one,
      mul_one]; norm_num; ring
  exact ⟨by rw [h00, laurentEval_add, laurentEval_one, laurentEval_C_mul_T]; norm_num,
    by rw [h11, laurentEval_add, laurentEval_one, laurentEval_C_mul_T]; norm_num,
    by rw [h00, h11, laurentEval_add, laurentEval_add, laurentEval_one,
      laurentEval_C_mul_T, laurentEval_C_mul_T]; norm_num⟩

end Papers.arxiv_2108_07770
