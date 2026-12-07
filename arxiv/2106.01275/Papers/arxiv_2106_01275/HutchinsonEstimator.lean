module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Switzer, Andreas Stathopoulos, Eloy
   Romero, Jesse Laeuchli, Kostas Orginos, "Probing for the Trace Estimation of a Permuted
   Matrix Inverse Corresponding to a Lattice Displacement", arXiv:2106.01275 (v2),
   https://arxiv.org/abs/2106.01275. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.HansonWright.Hutchinson
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Real and $\mathbb{Z}_4$-Rademacher Hutchinson Trace Estimation and Variance

This module formalizes Section 1 (``, ``,
``) of `arXiv:2106.01275v2` (*Probing for the Trace Estimation of a
Permuted Matrix Inverse Corresponding to a Lattice Displacement*):

- **Hutchinson trace estimator (``)**: real Rademacher vectors
  `rademacherVec`, complex $\mathbb{Z}_4$-Rademacher vectors `z4RademacherVec`, the $s$-sample
  estimator `hutchinsonEstimator` over an arbitrary field, its exact bridge
  `hutchinsonSampleEst_eq_hutchinsonEstimator` to
  `ProbabilityTheory.hutchinsonSampleEst`, and exact discrete and measure-theoretic unbiasedness
  (`sum_rademacher_quad_form`, `sum_hutchinsonEstimator_rademacher`,
  `sum_z4Rademacher_quad_form`, `integral_hutchinsonEstimator_eq_trace_rademacher`).
- **Hutchinson variance and Frobenius norm (``)**: the exact real
  Rademacher variance `hutchinsonVariance` and `rademacher_variance_eq` (including non-symmetric
  matrices such as $P_p A^{-1}$), its measure-theoretic equivalence
  `variance_hutchinsonEst_eq_hutchinsonVariance` on `(Ω, P)` with
  `TauCeti.Probability.rademacherMeasure`, its symmetric simplification
  `rademacher_variance_of_isSymm` and `rademacher_variance_inv_of_isSymm` in terms of the canonical
  squared Frobenius norm `‖M‖ ^ 2`, and the complex $\mathbb{Z}_4$-Rademacher variance identity
  `z4Rademacher_variance_eq` and `z4Rademacher_variance_eq_frobenius`.

## Main declarations

- `Papers.arxiv_2106_01275.rademacherVec`, `Papers.arxiv_2106_01275.z4RademacherVec`,
  `Papers.arxiv_2106_01275.hutchinsonEstimator`
- `Papers.arxiv_2106_01275.sum_rademacher_quad_form`,
  `Papers.arxiv_2106_01275.sum_hutchinsonEstimator_rademacher`,
  `Papers.arxiv_2106_01275.sum_z4Rademacher_quad_form`
- `Papers.arxiv_2106_01275.hutchinsonVariance`,
  `Papers.arxiv_2106_01275.variance_hutchinsonEst_eq_hutchinsonVariance`,
  `Papers.arxiv_2106_01275.rademacher_variance_eq`,
  `Papers.arxiv_2106_01275.rademacher_variance_of_isSymm`,
  `Papers.arxiv_2106_01275.rademacher_variance_inv_of_isSymm`,
  `Papers.arxiv_2106_01275.z4Rademacher_variance_eq`,
  `Papers.arxiv_2106_01275.z4Rademacher_variance_eq_frobenius`

## Source correspondence

- `Sections/Introduction.tex` (`arXiv:2106.01275v2`):
  ``, `` (lines 8–12), ``
  (lines 15–20).

## Formalization Notes

- In `Sections/Introduction.tex` (``, line 16), the diagonal subtraction in
  the Hutchinson variance formula is printed as $\sum_{i=1}^N (A_{i,i})^2$ rather than
  $\sum_{i=1}^N ((A^{-1})_{i,i})^2$, and the factor $2$ on the squared off-diagonal Frobenius norm
  holds when the target matrix is real symmetric (for general real $M$,
  $\mathrm{Var}(z^T M z) = \sum_{i \ne j} (M_{i,j}^2 + M_{i,j} M_{j,i})$, while for complex
  $\mathbb{Z}_4$-Rademacher vectors $\mathrm{Var}(z^* M z) = \|M\|_F^2 - \sum_i |M_{i,i}|^2$).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix BigOperators

namespace Papers.arxiv_2106_01275

section HutchinsonEstimator

/-- Real Rademacher sign vector in $\{\pm 1\}^N$ indexed by `Fin N → Bool`. -/
def rademacherVec {N : ℕ} (s : Fin N → Bool) : Fin N → ℝ :=
  fun i ↦ if s i then 1 else -1

/-- Definitional unfolding of `rademacherVec`. -/
lemma rademacherVec_def {N : ℕ} (s : Fin N → Bool) (i : Fin N) :
    rademacherVec s i = if s i then 1 else -1 := by rfl

/-- Squaring any coordinate of `rademacherVec s` yields `1`. -/
@[simp, grind =]
lemma rademacherVec_mul_self {N : ℕ} (s : Fin N → Bool) (i : Fin N) :
    rademacherVec s i * rademacherVec s i = 1 := by
  by_cases h : s i <;> simp [rademacherVec_def, h]

/-- Complex $\mathbb{Z}_4$-Rademacher vector in $\{\pm 1, \pm i\}^N$ indexed by `Fin N → Fin 4`. -/
def z4RademacherVec {N : ℕ} (q : Fin N → Fin 4) : Fin N → ℂ :=
  fun i ↦ Complex.I ^ (q i : ℕ)

/-- Definitional unfolding of `z4RademacherVec`. -/
lemma z4RademacherVec_def {N : ℕ} (q : Fin N → Fin 4) (i : Fin N) :
    z4RademacherVec q i = Complex.I ^ (q i : ℕ) := by rfl

/-- Unit-modulus identity `star (z4RademacherVec q i) * z4RademacherVec q i = 1`. -/
lemma star_z4RademacherVec_mul_self {N : ℕ} (q : Fin N → Fin 4) (i : Fin N) :
    star (z4RademacherVec q i) * z4RademacherVec q i = 1 := by
  have hq : q i = 0 ∨ q i = 1 ∨ q i = 2 ∨ q i = 3 := by omega
  rcases hq with h | h | h | h <;> simp [z4RademacherVec_def, h]

/-- Simp-normal unit-modulus identity for `z4RademacherVec`. -/
@[simp, grind =]
lemma starRingEnd_z4RademacherVec_mul_self {N : ℕ} (q : Fin N → Fin 4) (i : Fin N) :
    (starRingEnd ℂ) (z4RademacherVec q i) * z4RademacherVec q i = 1 :=
  star_z4RademacherVec_mul_self q i

/-- The $s$-sample Hutchinson stochastic trace estimator $\frac{1}{s} \sum_{r=1}^s z_r^T M z_r$. -/
def hutchinsonEstimator {n R : Type*} [Fintype n] [Field R]
    (M : Matrix n n R) (s : ℕ) (z : Fin s → n → R) : R :=
  (s : R)⁻¹ * ∑ r : Fin s, dotProduct (z r) (M *ᵥ z r)

/-- Definitional unfolding of `hutchinsonEstimator`. -/
lemma hutchinsonEstimator_def {n R : Type*} [Fintype n] [Field R]
    (M : Matrix n n R) (s : ℕ) (z : Fin s → n → R) :
    hutchinsonEstimator M s z = (s : R)⁻¹ * ∑ r : Fin s, dotProduct (z r) (M *ᵥ z r) := by rfl

/-- Exact bridge from `ProbabilityTheory.hutchinsonEst` to the quadratic form `dotProduct`. -/
lemma hutchinsonEst_eq_dotProduct {Ω n : Type*} [Fintype n]
    (M : Matrix n n ℝ) (X : n → Ω → ℝ) (ω : Ω) :
    hutchinsonEst M X ω = dotProduct (fun i ↦ X i ω) (M *ᵥ fun i ↦ X i ω) := by
  rw [hutchinsonEst_def, quadForm_def]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact pointwise agreement between `ProbabilityTheory.hutchinsonSampleEst` and
`hutchinsonEstimator` on real random vector draws. -/
theorem hutchinsonSampleEst_eq_hutchinsonEstimator {Ω n : Type*} [Fintype n]
    (M : Matrix n n ℝ) (s : ℕ) (X : Fin s → n → Ω → ℝ) (ω : Ω) :
    hutchinsonSampleEst M s X ω = hutchinsonEstimator M s (fun r i ↦ X r i ω) := by
  rw [hutchinsonSampleEst_def, hutchinsonEstimator_def]
  simp_rw [hutchinsonEst_eq_dotProduct]

/-- Measure-theoretic unbiasedness of `hutchinsonEstimator` for independent Rademacher probing
vectors on any probability space `(Ω, P)`. -/
theorem integral_hutchinsonEstimator_eq_trace_rademacher {Ω n : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype n] (M : Matrix n n ℝ) {s : ℕ} (hs : 0 < s)
    {ε : Fin s → n → Ω → ℝ}
    (hindep : ∀ r : Fin s, iIndepFun (ε r) P)
    (hε : ∀ r : Fin s, ∀ i : n, HasLaw (ε r i) TauCeti.Probability.rademacherMeasure P) :
    (∫ ω, hutchinsonEstimator M s (fun r i ↦ ε r i ω) ∂P) = M.trace := by
  simp_rw [← hutchinsonSampleEst_eq_hutchinsonEstimator, hutchinsonSampleEst_def]
  have hint : ∀ r ∈ (Finset.univ : Finset (Fin s)),
      Integrable (fun ω ↦ hutchinsonEst M (ε r) ω) P := by
    intro r _
    simp_rw [hutchinsonEst_def, quadForm_def]
    refine integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ ?_
    have : IsProbabilityMeasure P := (hindep r).isProbabilityMeasure
    have hae := (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (hε r i).map_eq).and
      (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hε r j).map_eq)
    exact Integrable.of_bound
      (((hε r i).aemeasurable.const_mul (M i j) |>.mul (hε r j).aemeasurable).aestronglyMeasurable)
      |M i j| (hae.mono fun ω ⟨hi, hj⟩ ↦ by
        have h1 : |ε r i ω| = 1 := by rcases hi with h | h <;> simp [h]
        have h2 : |ε r j ω| = 1 := by rcases hj with h | h <;> simp [h]
        simp [Real.norm_eq_abs, h1, h2, mul_assoc])
  rw [integral_const_mul, integral_finsetSum Finset.univ hint]
  simp_rw [integral_hutchinsonEst_eq_trace_rademacher M (hindep _) (hε _)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hs.ne' : (s : ℝ) ≠ 0), one_mul]

private lemma sum_fun_split {N : ℕ} {α R : Type*} [Fintype α] [CommSemiring R]
    (r : Fin N) (h : (Fin N → α) → R) (f : α → R) (g : ({k : Fin N // k ≠ r} → α) → R)
    (hh : ∀ s, h s = f (s r) * g (fun k ↦ s k.1)) :
    (∑ s : Fin N → α, h s) = (∑ b : α, f b) * ∑ s' : {k : Fin N // k ≠ r} → α, g s' := by
  simp_rw [hh]
  let splitEquiv : (Fin N → α) ≃ α × ({k : Fin N // k ≠ r} → α) :=
    { toFun := fun s ↦ (s r, fun k ↦ s k.1)
      invFun := fun p k ↦ if hk : k = r then p.1 else p.2 ⟨k, hk⟩
      left_inv := fun s ↦ by ext k; by_cases hk : k = r <;> simp [hk]
      right_inv := fun p ↦ Prod.ext (by simp) (by ext k; simp [k.2]) }
  have h1 : (∑ s : Fin N → α, f (s r) * g (fun k ↦ s k.1)) =
      ∑ p : α × ({k : Fin N // k ≠ r} → α), f p.1 * g p.2 :=
    Fintype.sum_equiv splitEquiv _ _ (fun _ ↦ rfl)
  rw [h1, Fintype.sum_prod_type, ← Finset.sum_mul_sum]

private lemma sum_rademacherVec_mul {N : ℕ} (i j : Fin N) :
    (∑ s : Fin N → Bool, rademacherVec s i * rademacherVec s j) =
      if i = j then (2 : ℝ) ^ N else 0 := by
  by_cases hij : i = j
  · subst hij
    simp [rademacherVec_mul_self]
  · have hji : j ≠ i := Ne.symm hij
    rw [ite_eq_right_iff.2 (fun h ↦ absurd h hij),
      sum_fun_split (α := Bool) i _ (fun b ↦ if b then (1 : ℝ) else -1)
        (fun s' ↦ rademacherVec (fun k : Fin N ↦ if hk : k = i then true else s' ⟨k, hk⟩) j)
        (fun s ↦ by simp [rademacherVec_def, hji])]
    norm_num

/-- Exact unbiasedness of the real Rademacher quadratic form: summing $z^T M z$ over all
$2^N$ Rademacher sign vectors yields $2^N \mathrm{Tr}(M)$. -/
theorem sum_rademacher_quad_form {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    (∑ s : Fin N → Bool, dotProduct (rademacherVec s) (M *ᵥ rademacherVec s)) =
      (2 : ℝ) ^ N * Matrix.trace M := by
  have hexp : ∀ s : Fin N → Bool,
      dotProduct (rademacherVec s) (M *ᵥ rademacherVec s) =
        ∑ i : Fin N, ∑ j : Fin N, M i j * (rademacherVec s i * rademacherVec s j) := fun s ↦ by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hexp]
  have hcomm : (∑ s : Fin N → Bool, ∑ i : Fin N, ∑ j : Fin N,
      M i j * (rademacherVec s i * rademacherVec s j)) =
      ∑ i : Fin N, ∑ j : Fin N, M i j *
        ∑ s : Fin N → Bool, rademacherVec s i * rademacherVec s j := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hcomm]
  simp_rw [sum_rademacherVec_mul, Matrix.trace, Matrix.diag, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Exact unbiasedness of the $m$-sample Hutchinson estimator over i.i.d. Rademacher draws for
every $m \ge 1$. -/
theorem sum_hutchinsonEstimator_rademacher {N m : ℕ} (hm : 0 < m)
    (M : Matrix (Fin N) (Fin N) ℝ) :
    (∑ s : Fin m → Fin N → Bool, hutchinsonEstimator M m (fun r ↦ rademacherVec (s r))) =
      (2 : ℝ) ^ (m * N) * Matrix.trace M := by
  simp only [hutchinsonEstimator_def, ← Finset.mul_sum]
  have hsingle : ∀ r : Fin m,
      (∑ s : Fin m → Fin N → Bool,
        dotProduct (rademacherVec (s r)) (M *ᵥ rademacherVec (s r))) =
        (2 : ℝ) ^ (m * N) * Matrix.trace M := by
    intro r
    let splitEquiv : (Fin m → Fin N → Bool) ≃
        (Fin N → Bool) × ({k : Fin m // k ≠ r} → Fin N → Bool) :=
      { toFun := fun s ↦ (s r, fun k ↦ s k.1)
        invFun := fun p k ↦ if hk : k = r then p.1 else p.2 ⟨k, hk⟩
        left_inv := fun s ↦ by ext k i; by_cases hk : k = r <;> simp [hk]
        right_inv := fun p ↦ Prod.ext (by simp) (by ext k; simp [k.2]) }
    have h1 : (∑ s : Fin m → Fin N → Bool,
        dotProduct (rademacherVec (s r)) (M *ᵥ rademacherVec (s r))) =
        ∑ p : (Fin N → Bool) × ({k : Fin m // k ≠ r} → Fin N → Bool),
          dotProduct (rademacherVec p.1) (M *ᵥ rademacherVec p.1) :=
      Fintype.sum_equiv splitEquiv _ _ (fun _ ↦ rfl)
    have hcard : Fintype.card {k : Fin m // k ≠ r} = m - 1 := by
      rw [Fintype.card_subtype]; simp [Finset.filter_ne']
    rw [h1, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, hcard,
      Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, ← Finset.mul_sum,
      sum_rademacher_quad_form]
    conv_rhs => rw [show m = 1 + (m - 1) by omega, Nat.add_mul, Nat.one_mul, pow_add]
    push_cast; ring
  rw [Finset.sum_comm]
  simp_rw [hsingle, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), one_mul]

private lemma sum_z4_single : (∑ a : Fin 4, Complex.I ^ (a : ℕ)) = 0 := by
  rw [Fin.sum_univ_four]; norm_num [Complex.I_sq]

private lemma sum_z4_sq : (∑ a : Fin 4, (Complex.I ^ (a : ℕ)) ^ 2) = 0 := by
  rw [Fin.sum_univ_four]; norm_num [Complex.I_sq]

private lemma sum_z4RademacherVec_mul {N : ℕ} (i j : Fin N) :
    (∑ q : Fin N → Fin 4, star (z4RademacherVec q i) * z4RademacherVec q j) =
      if i = j then (4 : ℂ) ^ N else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [star_z4RademacherVec_mul_self, ↓reduceIte]
    simp [mul_comm]
  · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hij),
      sum_fun_split (α := Fin 4) i _ (fun a ↦ star (Complex.I ^ (a : ℕ)))
        (fun q' ↦ Complex.I ^ (q' ⟨j, Ne.symm hij⟩ : ℕ)) (fun q ↦ by simp [z4RademacherVec_def]),
      show (∑ a : Fin 4, star (Complex.I ^ (a : ℕ))) =
        star (∑ a : Fin 4, Complex.I ^ (a : ℕ)) by simp,
      sum_z4_single, star_zero, zero_mul]

/-- Exact unbiasedness of the complex $\mathbb{Z}_4$-Rademacher estimator: summing $z^* M z$ over
all $4^N$ $\mathbb{Z}_4$-Rademacher vectors yields $4^N \mathrm{Tr}(M)$. -/
theorem sum_z4Rademacher_quad_form {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    (∑ q : Fin N → Fin 4, dotProduct (star (z4RademacherVec q)) (M *ᵥ z4RademacherVec q)) =
      (4 : ℂ) ^ N * Matrix.trace M := by
  have hexp : ∀ q : Fin N → Fin 4,
      dotProduct (star (z4RademacherVec q)) (M *ᵥ z4RademacherVec q) =
        ∑ i : Fin N, ∑ j : Fin N, M i j * (star (z4RademacherVec q i) * z4RademacherVec q j) :=
    fun q ↦ by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hexp]
  have hcomm : (∑ q : Fin N → Fin 4, ∑ i : Fin N, ∑ j : Fin N,
      M i j * (star (z4RademacherVec q i) * z4RademacherVec q j)) =
      ∑ i : Fin N, ∑ j : Fin N, M i j *
        ∑ q : Fin N → Fin 4, star (z4RademacherVec q i) * z4RademacherVec q j := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hcomm]
  simp_rw [sum_z4RademacherVec_mul]
  simp [Matrix.trace, Finset.mul_sum, mul_comm]

end HutchinsonEstimator

section HutchinsonVariance

open scoped Matrix.Norms.Frobenius

/-- Exact real Rademacher Hutchinson variance
$\mathrm{Var}(z^T M z) = \sum_{i \ne j} (M_{i,j}^2 + M_{i,j} M_{j,i})$ for any real square matrix
$M$ (including non-symmetric permuted matrices $P_p A^{-1}$). -/
def hutchinsonVariance {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) : ℝ :=
  ∑ i : V, ∑ j : V, if i = j then 0 else M i j ^ 2 + M i j * M j i

/-- Definitional unfolding of `hutchinsonVariance`. -/
lemma hutchinsonVariance_def {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) :
    hutchinsonVariance M = ∑ i : V, ∑ j : V, if i = j then 0 else M i j ^ 2 + M i j * M j i := by
  rfl

/-- Exact agreement between `MeasureTheory.variance (ProbabilityTheory.hutchinsonEst M ε) P` for
independent Rademacher coordinates on `(Ω, P)` and `hutchinsonVariance M`. -/
theorem variance_hutchinsonEst_eq_hutchinsonVariance {Ω V : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) {ε : V → Ω → ℝ}
    (hindep : iIndepFun ε P)
    (hε : ∀ i : V, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P) :
    variance (hutchinsonEst M ε) P = hutchinsonVariance M := by
  rw [variance_hutchinsonEst_rademacher_general M hindep hε, hutchinsonVariance_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij; simp
  · rw [Matrix.offDiagPart_apply_of_ne M hij, Matrix.offDiagPart_apply_of_ne M (Ne.symm hij),
      ite_eq_right_iff.2 (fun h ↦ absurd h hij)]
    ring

/-- Entrywise expansion of the canonical squared Frobenius norm `‖M‖ ^ 2` for matrices over a
normed additive group. -/
lemma frobenius_norm_sq_eq_sum {m n α : Type*} [Fintype m] [Fintype n] [NormedAddCommGroup α]
    (M : Matrix m n α) :
    ‖M‖ ^ 2 = ∑ i : m, ∑ j : n, ‖M i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnn : 0 ≤ ∑ i : m, ∑ j : n, ‖M i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num

/-- Entrywise expansion of the canonical squared Frobenius norm `‖M‖ ^ 2` for real matrices. -/
lemma frobenius_norm_sq_real {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    ‖M‖ ^ 2 = ∑ i : m, ∑ j : n, (M i j) ^ 2 := by
  rw [frobenius_norm_sq_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [Real.norm_eq_abs, sq_abs]

private lemma sum_rademacherVec_four {N : ℕ} (i j k l : Fin N) :
    (∑ s : Fin N → Bool,
      rademacherVec s i * rademacherVec s j * rademacherVec s k * rademacherVec s l) =
      if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) then (2 : ℝ) ^ N else 0 := by
  by_cases h1 : i = j
  · subst h1
    simp_rw [rademacherVec_mul_self, one_mul]
    rw [sum_rademacherVec_mul k l]
    by_cases hkl : k = l
    · subst hkl; simp
    · by_cases hik : i = k
      · subst hik; simp [hkl]
      · by_cases hil : i = l
        · subst hil; simp [Ne.symm hkl]
        · simp [hkl, hik, hil]
  · by_cases h2 : i = k
    · subst h2
      have hrew : ∀ s : Fin N → Bool,
          rademacherVec s i * rademacherVec s j * rademacherVec s i * rademacherVec s l =
            rademacherVec s j * rademacherVec s l := fun s ↦ by
        rw [show rademacherVec s i * rademacherVec s j * rademacherVec s i * rademacherVec s l =
          (rademacherVec s i * rademacherVec s i) * (rademacherVec s j * rademacherVec s l) by ring,
          rademacherVec_mul_self, one_mul]
      simp_rw [hrew, sum_rademacherVec_mul j l]
      by_cases hjl : j = l
      · subst hjl; simp
      · by_cases hil : i = l
        · subst hil; simp [Ne.symm hjl]
        · simp [h1, hjl, hil]
    · by_cases h3 : i = l
      · subst h3
        have hrew : ∀ s : Fin N → Bool,
            rademacherVec s i * rademacherVec s j * rademacherVec s k * rademacherVec s i =
              rademacherVec s j * rademacherVec s k := fun s ↦ by
          rw [show rademacherVec s i * rademacherVec s j * rademacherVec s k * rademacherVec s i =
              (rademacherVec s i * rademacherVec s i) *
                (rademacherVec s j * rademacherVec s k) by ring,
            rademacherVec_mul_self, one_mul]
        simp_rw [hrew, sum_rademacherVec_mul j k]
        by_cases hjk : j = k
        · subst hjk; simp
        · simp [h1, h2, hjk]
      · have hj : j ≠ i := Ne.symm h1
        have hk : k ≠ i := Ne.symm h2
        have hl : l ≠ i := Ne.symm h3
        rw [ite_eq_right_iff.2 (by tauto),
          sum_fun_split i _ (fun b ↦ if b then (1 : ℝ) else -1)
            (fun s' ↦
              rademacherVec (fun r : Fin N ↦ if hr : r = i then true else s' ⟨r, hr⟩) j *
              rademacherVec (fun r : Fin N ↦ if hr : r = i then true else s' ⟨r, hr⟩) k *
              rademacherVec (fun r : Fin N ↦ if hr : r = i then true else s' ⟨r, hr⟩) l)
            (fun s ↦ by simp only [rademacherVec_def, hj, hk, hl, ↓reduceDIte]; ring)]
        norm_num

private lemma sum_offDiag_pair_eq {N : ℕ} (f : Fin N → Fin N → ℝ) :
    (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
      if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) then f i j * f k l else 0) =
      (∑ i : Fin N, f i i) ^ 2 +
        ∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else f i j ^ 2 + f i j * f j i := by
  have hrow : ∀ i j : Fin N,
      (∑ k : Fin N, ∑ l : Fin N,
        if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) then f i j * f k l else 0) =
        (if i = j then f i i * ∑ k : Fin N, f k k else 0) +
          (if i = j then 0 else f i j ^ 2 + f i j * f j i) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have hcond : ∀ k l : Fin N,
          (k = l ∨ (i = k ∧ i = l) ∨ (i = l ∧ i = k)) ↔ k = l := fun k l ↦
        ⟨fun h ↦ by
          rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h
          · exact h1.symm.trans h2
          · exact h2.symm.trans h1, Or.inl⟩
      simp only [true_and, hcond, reduceIte, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk; simp [Ne.symm hlk]
      · intro hk; exact False.elim (hk (Finset.mem_univ k))
    · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hij), ite_eq_right_iff.2 (fun h ↦ absurd h hij),
        zero_add]
      have hsplit : ∀ k l : Fin N,
          (if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) then f i j * f k l else 0) =
            (if i = k ∧ j = l then f i j * f k l else 0) +
              (if i = l ∧ j = k then f i j * f k l else 0) := by
        intro k l
        by_cases h1 : i = k ∧ j = l <;> by_cases h2 : i = l ∧ j = k
        · exact False.elim (hij (h1.1.trans h2.2.symm))
        · obtain ⟨rfl, rfl⟩ := h1; simp [hij]
        · obtain ⟨rfl, rfl⟩ := h2; simp [hij]
        · simp [hij, h1, h2]
      have hsum : (∑ k : Fin N, ∑ l : Fin N,
          if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) then f i j * f k l else 0) =
          (∑ k : Fin N, ∑ l : Fin N, if i = k ∧ j = l then f i j * f k l else 0) +
            (∑ k : Fin N, ∑ l : Fin N, if i = l ∧ j = k then f i j * f k l else 0) := by
        simp_rw [hsplit, Finset.sum_add_distrib]
      have s1 : (∑ k : Fin N, ∑ l : Fin N,
          if i = k ∧ j = l then f i j * f k l else 0) = f i j ^ 2 := by
        rw [Finset.sum_eq_single i] <;> simp_all [eq_comm, sq]
      have s2 : (∑ k : Fin N, ∑ l : Fin N, if i = l ∧ j = k then f i j * f k l else 0) =
          f i j * f j i := by
        rw [Finset.sum_eq_single j] <;> simp_all [eq_comm]
      rw [hsum, s1, s2]
  simp_rw [hrow, Finset.sum_add_distrib]
  congr 1
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Exact Hutchinson variance formula for a general real $N \times N$ matrix $M$:
$\mathbb{E}[(z^T M z - \mathrm{Tr}(M))^2] = \sum_{i \ne j} (M_{i,j}^2 + M_{i,j} M_{j,i})$. -/
theorem rademacher_variance_eq {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    (2 : ℝ)⁻¹ ^ N *
      (∑ s : Fin N → Bool, (dotProduct (rademacherVec s) (M *ᵥ rademacherVec s) -
        Matrix.trace M) ^ 2) = hutchinsonVariance M := by
  rw [hutchinsonVariance_def]
  have hdev : ∀ s : Fin N → Bool,
      (dotProduct (rademacherVec s) (M *ᵥ rademacherVec s) - Matrix.trace M) ^ 2 =
        (dotProduct (rademacherVec s) (M *ᵥ rademacherVec s)) ^ 2 -
          2 * Matrix.trace M * dotProduct (rademacherVec s) (M *ᵥ rademacherVec s) +
          (Matrix.trace M) ^ 2 := fun s ↦ by ring
  simp_rw [hdev, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_rademacher_quad_form]
  have hsq : ∀ s : Fin N → Bool,
      (dotProduct (rademacherVec s) (M *ᵥ rademacherVec s)) ^ 2 =
        ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
          (M i j * M k l) * (rademacherVec s i * rademacherVec s j *
            rademacherVec s k * rademacherVec s l) := by
    intro s
    simp only [dotProduct, Matrix.mulVec, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  simp_rw [hsq]
  have hswap : (∑ s : Fin N → Bool, ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
      (M i j * M k l) * (rademacherVec s i * rademacherVec s j *
        rademacherVec s k * rademacherVec s l)) =
      (2 : ℝ) ^ N * ((Matrix.trace M) ^ 2 +
        ∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else M i j ^ 2 + M i j * M j i) := by
    simp only [Finset.sum_comm (s := (Finset.univ : Finset (Fin N → Bool)))]
    simp_rw [← Finset.mul_sum, sum_rademacherVec_four]
    have hite : ∀ i j k l : Fin N,
        M i j * M k l * (if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k)
          then (2 : ℝ) ^ N else 0) =
          (2 : ℝ) ^ N * (if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k)
            then M i j * M k l else 0) := fun i j k l ↦ by split_ifs <;> ring
    simp_rw [hite, ← Finset.mul_sum]
    have hpair := sum_offDiag_pair_eq (fun i j ↦ M i j)
    simpa [Matrix.trace, Matrix.diag] using congrArg ((2 : ℝ) ^ N * ·) hpair
  rw [hswap, show (∑ _s : Fin N → Bool, (Matrix.trace M) ^ 2) =
    (2 : ℝ) ^ N * (Matrix.trace M) ^ 2 by simp [mul_comm]]
  have hpow : (2 : ℝ)⁻¹ ^ N * (2 : ℝ) ^ N = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
  rw [show (2 : ℝ)⁻¹ ^ N * ((2 : ℝ) ^ N * ((Matrix.trace M) ^ 2 +
      ∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else M i j ^ 2 + M i j * M j i) -
      2 * Matrix.trace M * ((2 : ℝ) ^ N * Matrix.trace M) + (2 : ℝ) ^ N * (Matrix.trace M) ^ 2) =
    ((2 : ℝ)⁻¹ ^ N * (2 : ℝ) ^ N) *
      (∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else M i j ^ 2 + M i j * M j i) by ring,
    hpow, one_mul]

/-- Symmetric simplification of `hutchinsonVariance` in terms of the canonical Frobenius norm:
when $M^T = M$, $\mathrm{Var}(z^T M z) = 2 (\|M\|_F^2 - \sum_i M_{i,i}^2)$. -/
theorem hutchinsonVariance_eq_of_isSymm {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsSymm) :
    hutchinsonVariance M = 2 * (‖M‖ ^ 2 - ∑ i : V, (M i i) ^ 2) := by
  rw [hutchinsonVariance_def, frobenius_norm_sq_real]
  have hsymm : ∀ i j : V, M j i = M i j := fun i j ↦ hM.apply i j
  have hdiag : (∑ i : V, (M i i) ^ 2) =
      ∑ i : V, ∑ j : V, if i = j then (M i j) ^ 2 else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by simp
  rw [hdiag, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, hsymm i j]; ring

/-- Hutchinson variance formula for real symmetric matrices:
when $M^T = M$, $\mathrm{Var}(z^T M z) = 2 (\|M\|_F^2 - \sum_{i=1}^N M_{i,i}^2)$. -/
theorem rademacher_variance_of_isSymm {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsSymm) :
    (2 : ℝ)⁻¹ ^ N *
      (∑ s : Fin N → Bool, (dotProduct (rademacherVec s) (M *ᵥ rademacherVec s) -
        Matrix.trace M) ^ 2) =
      2 * (‖M‖ ^ 2 - ∑ i : Fin N, (M i i) ^ 2) :=
  (rademacher_variance_eq M).trans (hutchinsonVariance_eq_of_isSymm hM)

/-- Hutchinson variance formula applied to $A^{-1}$ for a real symmetric matrix $A$:
$\mathrm{Var}(z^T A^{-1} z) = 2 (\|A^{-1}\|_F^2 - \sum_{i=1}^N ((A^{-1})_{i,i})^2)$. -/
theorem rademacher_variance_inv_of_isSymm {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsSymm) :
    (2 : ℝ)⁻¹ ^ N *
      (∑ s : Fin N → Bool, (dotProduct (rademacherVec s) (A⁻¹ *ᵥ rademacherVec s) -
        Matrix.trace A⁻¹) ^ 2) =
      2 * (‖A⁻¹‖ ^ 2 - ∑ i : Fin N, (A⁻¹ i i) ^ 2) :=
  rademacher_variance_of_isSymm (by rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hA.eq])

private lemma sum_z4RademacherVec_four {N : ℕ} {i j k l : Fin N} (hij : i ≠ j) (hkl : k ≠ l) :
    (∑ q : Fin N → Fin 4,
      star (z4RademacherVec q i) * z4RademacherVec q j *
        z4RademacherVec q k * star (z4RademacherVec q l)) =
      if i = k ∧ j = l then (4 : ℂ) ^ N else 0 := by
  by_cases hik : i = k
  · subst hik
    by_cases hjl : j = l
    · subst hjl
      rw [ite_eq_left_iff.2 (fun h ↦ absurd ⟨rfl, rfl⟩ h)]
      have hterm : ∀ q : Fin N → Fin 4,
          star (z4RademacherVec q i) * z4RademacherVec q j *
            z4RademacherVec q i * star (z4RademacherVec q j) = 1 := fun q ↦ by
        rw [show star (z4RademacherVec q i) * z4RademacherVec q j *
          z4RademacherVec q i * star (z4RademacherVec q j) =
          (star (z4RademacherVec q i) * z4RademacherVec q i) *
            (star (z4RademacherVec q j) * z4RademacherVec q j) by ring,
          star_z4RademacherVec_mul_self, star_z4RademacherVec_mul_self, mul_one]
      simp_rw [hterm]
      simp [mul_comm]
    · rw [ite_eq_right_iff.2 (fun h ↦ absurd h.2 hjl),
        sum_fun_split (α := Fin 4) j _ (fun a ↦ Complex.I ^ (a : ℕ))
          (fun q' ↦ star (Complex.I ^ (q' ⟨i, hij⟩ : ℕ)) * Complex.I ^ (q' ⟨i, hij⟩ : ℕ) *
            star (Complex.I ^ (q' ⟨l, Ne.symm hjl⟩ : ℕ)))
          (fun q ↦ by simp only [z4RademacherVec_def]; ring),
        sum_z4_single, zero_mul]
  · rw [ite_eq_right_iff.2 (fun h ↦ absurd h.1 hik)]
    by_cases hil : i = l
    · subst hil
      by_cases hjk : j = k
      · subst hjk
        rw [sum_fun_split (α := Fin 4) i _ (fun a ↦ (star (Complex.I ^ (a : ℕ))) ^ 2)
          (fun q' ↦ (Complex.I ^ (q' ⟨j, Ne.symm hij⟩ : ℕ)) ^ 2)
          (fun q ↦ by simp only [z4RademacherVec_def]; ring),
          show (∑ a : Fin 4, (star (Complex.I ^ (a : ℕ))) ^ 2) =
            star (∑ a : Fin 4, (Complex.I ^ (a : ℕ)) ^ 2) by simp,
          sum_z4_sq, star_zero, zero_mul]
      · rw [sum_fun_split (α := Fin 4) j _ (fun a ↦ Complex.I ^ (a : ℕ))
          (fun q' ↦ (star (Complex.I ^ (q' ⟨i, hij⟩ : ℕ))) ^ 2 *
            Complex.I ^ (q' ⟨k, Ne.symm hjk⟩ : ℕ))
          (fun q ↦ by simp only [z4RademacherVec_def]; ring),
          sum_z4_single, zero_mul]
    · rw [sum_fun_split (α := Fin 4) i _ (fun a ↦ star (Complex.I ^ (a : ℕ)))
        (fun q' ↦ Complex.I ^ (q' ⟨j, Ne.symm hij⟩ : ℕ) *
          Complex.I ^ (q' ⟨k, Ne.symm hik⟩ : ℕ) *
          star (Complex.I ^ (q' ⟨l, Ne.symm hil⟩ : ℕ)))
        (fun q ↦ by simp only [z4RademacherVec_def]; ring),
        show (∑ a : Fin 4, star (Complex.I ^ (a : ℕ))) =
          star (∑ a : Fin 4, Complex.I ^ (a : ℕ)) by simp,
        sum_z4_single, star_zero, zero_mul]

/-- Exact variance identity for complex $\mathbb{Z}_4$-Rademacher trace estimation on any
complex matrix $M$: $\mathbb{E}[|z^* M z - \mathrm{Tr}(M)|^2] = \sum_{i \ne j} |M_{i,j}|^2$. -/
theorem z4Rademacher_variance_eq {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    (4 : ℝ)⁻¹ ^ N *
      (∑ q : Fin N → Fin 4,
        ‖dotProduct (star (z4RademacherVec q)) (M *ᵥ z4RademacherVec q) - Matrix.trace M‖ ^ 2) =
      ∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else ‖M i j‖ ^ 2 := by
  have hdev : ∀ q : Fin N → Fin 4,
      dotProduct (star (z4RademacherVec q)) (M *ᵥ z4RademacherVec q) - Matrix.trace M =
        ∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℂ) else
          M i j * (star (z4RademacherVec q i) * z4RademacherVec q j) := by
    intro q
    simp only [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag, Finset.mul_sum]
    have hdiag : (∑ i : Fin N, M i i) =
        ∑ i : Fin N, ∑ j : Fin N,
          if i = j then M i j * (star (z4RademacherVec q i) * z4RademacherVec q j) else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rw [hdiag, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, Pi.star_apply]; ring
    · simp only [hij, ↓reduceIte, sub_zero, Pi.star_apply]; ring
  have hcomplex : (∑ q : Fin N → Fin 4,
      ((‖dotProduct (star (z4RademacherVec q)) (M *ᵥ z4RademacherVec q) -
        Matrix.trace M‖ ^ 2 : ℝ) : ℂ)) =
      (4 : ℂ) ^ N * ∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else ((‖M i j‖ ^ 2 : ℝ) : ℂ) := by
    have hnormSq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z ↦ by
      have h := (Complex.mul_conj z).symm; rw [Complex.normSq_eq_norm_sq] at h; exact h
    simp_rw [hnormSq, hdev]
    have hexp : ∀ q : Fin N → Fin 4,
        (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℂ) else
          M i j * (star (z4RademacherVec q i) * z4RademacherVec q j)) *
        star (∑ k : Fin N, ∑ l : Fin N, if k = l then (0 : ℂ) else
          M k l * (star (z4RademacherVec q k) * z4RademacherVec q l)) =
          ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
            if i = j ∨ k = l then 0 else
              (M i j * star (M k l)) *
                (star (z4RademacherVec q i) * z4RademacherVec q j *
                  z4RademacherVec q k * star (z4RademacherVec q l)) := fun q ↦ by
      rw [star_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [star_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hij : i = j <;> by_cases hkl : k = l
      · simp [hij, hkl]
      · simp [hij, hkl]
      · simp [hij, hkl]
      · simp only [hij, hkl, or_self, ↓reduceIte, star_mul, star_star]; ring
    simp_rw [hexp]
    simp only [Finset.sum_comm (s := (Finset.univ : Finset (Fin N → Fin 4)))]
    have hterm : ∀ i j k l : Fin N,
        (∑ q : Fin N → Fin 4,
          if i = j ∨ k = l then (0 : ℂ) else
            (M i j * star (M k l)) *
              (star (z4RademacherVec q i) * z4RademacherVec q j *
                z4RademacherVec q k * star (z4RademacherVec q l))) =
          (4 : ℂ) ^ N * (if i = j ∨ k = l then 0 else
            if i = k ∧ j = l then M i j * star (M k l) else 0) := fun i j k l ↦ by
      by_cases hij : i = j <;> by_cases hkl : k = l
      · simp [hij, hkl]
      · simp [hij, hkl]
      · simp [hij, hkl]
      · simp only [hij, hkl, or_self, ↓reduceIte, ← Finset.mul_sum,
          sum_z4RademacherVec_four hij hkl]
        split_ifs <;> ring
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte, false_or]
      have hk : (∑ k : Fin N, ∑ l : Fin N,
          if k = l then (0 : ℂ) else if i = k ∧ j = l then M i j * star (M k l) else 0) =
          M i j * star (M i j) := by
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp [hij]
          · intro l _ hlj; by_cases hil : i = l <;> simp [hil, hlj.symm]
          · intro hj; exact False.elim (hj (Finset.mem_univ j))
        · intro k _ hki
          exact Finset.sum_eq_zero fun l _ ↦ by
            by_cases hkl : k = l
            · subst hkl; simp
            · simp [hkl, hki.symm]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      exact hk
  have hreal : (∑ q : Fin N → Fin 4,
      ‖dotProduct (star (z4RademacherVec q)) (M *ᵥ z4RademacherVec q) - Matrix.trace M‖ ^ 2) =
      (4 : ℝ) ^ N * ∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else ‖M i j‖ ^ 2 := by
    rw [← Complex.ofReal_inj]
    have hcomm : (∑ i : Fin N, ∑ j : Fin N,
        ((if i = j then (0 : ℝ) else ‖M i j‖ ^ 2 : ℝ) : ℂ)) =
        ∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℂ) else ((‖M i j‖ ^ 2 : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    simpa [Complex.ofReal_sum, hcomm] using hcomplex
  rw [hreal, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, one_mul]

/-- Complex $\mathbb{Z}_4$-Rademacher variance in terms of the canonical Frobenius norm:
$\mathbb{E}[|z^* M z - \mathrm{Tr}(M)|^2] = \|M\|_F^2 - \sum_{i=1}^N |M_{i,i}|^2$. -/
theorem z4Rademacher_variance_eq_frobenius {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    (4 : ℝ)⁻¹ ^ N *
      (∑ q : Fin N → Fin 4,
        ‖dotProduct (star (z4RademacherVec q)) (M *ᵥ z4RademacherVec q) - Matrix.trace M‖ ^ 2) =
      ‖M‖ ^ 2 - ∑ i : Fin N, ‖M i i‖ ^ 2 := by
  rw [z4Rademacher_variance_eq, frobenius_norm_sq_eq_sum]
  have hdiag : (∑ i : Fin N, ‖M i i‖ ^ 2) =
      ∑ i : Fin N, ∑ j : Fin N, if i = j then ‖M i j‖ ^ 2 else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by simp
  rw [hdiag, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j <;> simp [hij]

end HutchinsonVariance

end Papers.arxiv_2106_01275
