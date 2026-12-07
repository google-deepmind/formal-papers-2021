module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sung Hyuck Hong, Jaeyong Park, Sung-Jin
   Kim, Junil Choi, "Hybrid Beamforming for Intelligent Reflecting Surface Aided Millimeter Wave
   MIMO Systems", arXiv:2105.13647 (v5), https://arxiv.org/abs/2105.13647, DOI:
   https://doi.org/10.1109/TWC.2022.3157880. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13647.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Channel Gram Expansions, Array Orthogonality, and Almost-Sure Non-Aliasing

This module provides shared Euclidean/Frobenius norm estimates, rank-one Gram expansions,
asymptotic transmit array orthogonality `(A_t^TR)ᴴ A_t^TI → 0` (Eq. (10)), the asymptotic
Gram expansion of `H_tot H_totᴴ` (Eq. (11)), and almost-sure spatial-frequency non-aliasing for
independent continuous angles (`arXiv:2105.13647v5`, Section III.B).

## Main declarations

- `vecNormSq_smul`, `vecNormSq_add_le`, `vecNormSq_sub_le`, `vecNormSq_sum_le`,
  `frobeniusNormSq_add_le`, `frobeniusNormSq_sub_le`, `frobeniusNormSq_sum_le`,
  `offDiagNormSum`, `vecNormSq_mulVec_le_one_add_offDiag`,
  `vecNormSq_conjTranspose_mulVec_le_one_add_offDiag`: shared `ℓ₂`/Frobenius norm estimates.
- `ae_anglePairNonAliased_of_indep`, `ae_anglePairNonAliased_of_ac`,
  `ae_anglePairNonAliased_of_iIndepFun`: almost-sure non-aliasing for continuous independent
  propagation angles.
- `tendsto_conjTranspose_txArrayMatrix_mul_zero`: asymptotic transmit array orthogonality
  (Eq. (10)).
- `tendsto_frobeniusNormSq_totalChannel_gram_sub`: asymptotic Gram expansion of `H_tot H_totᴴ`
  (Eq. (11)).
-/

public section

noncomputable section

open scoped BigOperators ComplexConjugate ComplexOrder Matrix MeasureTheory

namespace Papers.arxiv_2105_13647

/-! ### Shared Euclidean and Frobenius Norm Estimates -/

private lemma norm_add_sq_le_two_mul (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have h2 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (a + b), norm_nonneg a, norm_nonneg b]) h1
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private lemma norm_sum_sq_le_card_mul {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    ‖∑ k ∈ s, z k‖ ^ 2 ≤ (s.card : ℝ) * ∑ k ∈ s, ‖z k‖ ^ 2 := by
  have h1 : ‖∑ k ∈ s, z k‖ ≤ ∑ k ∈ s, ‖z k‖ := norm_sum_le _ _
  have hnn : 0 ≤ ∑ k ∈ s, ‖z k‖ := Finset.sum_nonneg fun k _ ↦ norm_nonneg (z k)
  have h2 : ‖∑ k ∈ s, z k‖ ^ 2 ≤ (∑ k ∈ s, ‖z k‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (∑ k ∈ s, z k)]) h1
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun k ↦ ‖z k‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  exact h2.trans hcs

theorem vecNormSq_smul {n : Type*} [Fintype n] (c : ℂ) (x : n → ℂ) :
    vecNormSq (c • x) = ‖c‖ ^ 2 * vecNormSq x := by
  simp only [vecNormSq_def, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]

theorem vecNormSq_star {n : Type*} [Fintype n] (x : n → ℂ) :
    vecNormSq (star x) = vecNormSq x := by
  simp only [vecNormSq_def, Pi.star_apply, RCLike.star_def, Complex.norm_conj]

theorem vecNormSq_neg {n : Type*} [Fintype n] (x : n → ℂ) :
    vecNormSq (-x) = vecNormSq x := by
  simp only [vecNormSq_def, Pi.neg_apply, norm_neg]

theorem vecNormSq_add_le {n : Type*} [Fintype n] (x y : n → ℂ) :
    vecNormSq (x + y) ≤ 2 * vecNormSq x + 2 * vecNormSq y := by
  simp only [vecNormSq_def, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ norm_add_sq_le_two_mul (x i) (y i)

theorem vecNormSq_sub_le {n : Type*} [Fintype n] (x y : n → ℂ) :
    vecNormSq (x - y) ≤ 2 * vecNormSq x + 2 * vecNormSq y := by
  rw [sub_eq_add_neg]; simpa only [vecNormSq_neg] using vecNormSq_add_le x (-y)

theorem vecNormSq_sum_le {ι n : Type*} [Fintype n] (s : Finset ι) (x : ι → n → ℂ) :
    vecNormSq (∑ k ∈ s, x k) ≤ (s.card : ℝ) * ∑ k ∈ s, vecNormSq (x k) := by
  simp only [vecNormSq_def, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.mul_sum]
  exact norm_sum_sq_le_card_mul s (fun k ↦ x k i)

theorem frobeniusNormSq_neg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobeniusNormSq (-A) = frobeniusNormSq A := by
  simp only [frobeniusNormSq_def, Matrix.neg_apply, norm_neg]

theorem frobeniusNormSq_add_le {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℂ) :
    frobeniusNormSq (A + B) ≤ 2 * frobeniusNormSq A + 2 * frobeniusNormSq B := by
  simp only [frobeniusNormSq_def, Matrix.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    norm_add_sq_le_two_mul (A i j) (B i j)

theorem frobeniusNormSq_sub_le {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℂ) :
    frobeniusNormSq (A - B) ≤ 2 * frobeniusNormSq A + 2 * frobeniusNormSq B := by
  rw [sub_eq_add_neg]; simpa only [frobeniusNormSq_neg] using frobeniusNormSq_add_le A (-B)

theorem frobeniusNormSq_sum_le {ι m n : Type*} [Fintype m] [Fintype n]
    (s : Finset ι) (A : ι → Matrix m n ℂ) :
    frobeniusNormSq (∑ k ∈ s, A k) ≤ (s.card : ℝ) * ∑ k ∈ s, frobeniusNormSq (A k) := by
  simp only [frobeniusNormSq_def, Matrix.sum_apply]
  calc ∑ i : m, ∑ j : n, ‖∑ k ∈ s, A k i j‖ ^ 2
      ≤ ∑ i : m, ∑ j : n, (s.card : ℝ) * ∑ k ∈ s, ‖A k i j‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          norm_sum_sq_le_card_mul s (fun k ↦ A k i j)
    _ = (s.card : ℝ) * ∑ i : m, ∑ j : n, ∑ k ∈ s, ‖A k i j‖ ^ 2 := by simp only [Finset.mul_sum]
    _ = (s.card : ℝ) * ∑ k ∈ s, ∑ i : m, ∑ j : n, ‖A k i j‖ ^ 2 := by
        congr 1
        simp_rw [Finset.sum_comm (s := Finset.univ) (t := s)]

theorem frobeniusNormSq_vecMulVec_eq {m n : Type*} [Fintype m] [Fintype n]
    (u : m → ℂ) (v : n → ℂ) :
    frobeniusNormSq (Matrix.vecMulVec u v) = vecNormSq u * vecNormSq v := by
  rw [vecNormSq_def, vecNormSq_def]; exact frobeniusNormSq_vecMulVec u v

theorem vecNormSq_mulVec_le_frobeniusNormSq_mul {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (x : n → ℂ) :
    vecNormSq (A *ᵥ x) ≤ frobeniusNormSq A * vecNormSq x := by
  simp only [vecNormSq_def, frobeniusNormSq_def, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.sum_mul]
  have h1 : ‖∑ j : n, A i j * x j‖ ≤ ∑ j : n, ‖A i j‖ * ‖x j‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ norm_mul _ _)
  have hnn : 0 ≤ ∑ j : n, ‖A i j‖ * ‖x j‖ :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have h2 : ‖∑ j : n, A i j * x j‖ ^ 2 ≤ (∑ j : n, ‖A i j‖ * ‖x j‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (∑ j : n, A i j * x j)]) h1
  exact h2.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖A i j‖) (fun j ↦ ‖x j‖))

theorem norm_star_dotProduct_le_sqrt_vecNormSq {n : Type*} [Fintype n]
    (x y : n → ℂ) :
    ‖star x ⬝ᵥ y‖ ≤ Real.sqrt (vecNormSq x) * Real.sqrt (vecNormSq y) := by
  have h1 : ‖star x ⬝ᵥ y‖ ≤ ∑ i : n, ‖x i‖ * ‖y i‖ := by
    calc ‖star x ⬝ᵥ y‖ ≤ ∑ i : n, ‖(star x i) * y i‖ := norm_sum_le _ _
      _ = ∑ i : n, ‖x i‖ * ‖y i‖ := Finset.sum_congr rfl fun i _ ↦ by
          simp only [Pi.star_apply, RCLike.star_def, norm_mul, Complex.norm_conj]
  have h2 : (∑ i : n, ‖x i‖ * ‖y i‖) ^ 2 ≤ vecNormSq x * vecNormSq y := by
    rw [vecNormSq_def, vecNormSq_def]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖x i‖) (fun i ↦ ‖y i‖)
  exact h1.trans <| (Real.le_sqrt_of_sq_le h2).trans_eq
    (Real.sqrt_mul (vecNormSq_nonneg x) (vecNormSq y))

theorem vecNormSq_upaResponse {nH nV : ℕ} (hnH : 0 < nH) (hnV : 0 < nV) (ρ φ θ : ℝ) :
    vecNormSq (upaResponse nH nV ρ φ θ) = 1 := by
  rw [vecNormSq_def]; exact sum_norm_sq_upaResponse hnH hnV ρ φ θ

theorem vecNormSq_upaResponse_le_one (nH nV : ℕ) (ρ φ θ : ℝ) :
    vecNormSq (upaResponse nH nV ρ φ θ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos nH with rfl | hnH
  · simp [vecNormSq_def]
  · rcases Nat.eq_zero_or_pos nV with rfl | hnV
    · simp [vecNormSq_def]
    · rw [vecNormSq_upaResponse hnH hnV]

theorem vecNormSq_unitModulusDiag_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Φ : Matrix ι ι ℂ} (hΦ : IsUnitModulusDiag Φ) (x : ι → ℂ) :
    vecNormSq (Φ *ᵥ x) = vecNormSq x := by
  rw [isUnitModulusDiag_iff] at hΦ
  rcases hΦ with ⟨v, rfl, hv⟩
  simp only [vecNormSq_def, Matrix.mulVec_diagonal, norm_mul, hv, one_mul]

theorem star_mulVec_dotProduct_mulVec {r m : Type*} [Fintype r] [Fintype m]
    (A : Matrix r m ℂ) (x y : m → ℂ) :
    star (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = star x ⬝ᵥ ((Aᴴ * A) *ᵥ y) := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
  simp only [Matrix.dotProduct_mulVec]

theorem tendsto_sum_zero {ι α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter ι} (s : Finset α) (f : α → ι → E)
    (hf : ∀ a ∈ s, Filter.Tendsto (f a) l (nhds 0)) :
    Filter.Tendsto (fun k ↦ ∑ a ∈ s, f a k) l (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | @insert a s ha ih =>
    have hadd := (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    simp only [add_zero] at hadd
    simpa only [Finset.sum_insert ha] using hadd

theorem conjTranspose_txArrayMatrix_mul_apply {n₁ n₂ : ℕ} (nH nV : ℕ) (ρ : ℝ)
    (P₁ : ChannelPathData n₁) (P₂ : ChannelPathData n₂) (s : Fin n₁) (j : Fin n₂) :
    ((txArrayMatrix nH nV ρ P₁)ᴴ * txArrayMatrix nH nV ρ P₂) s j =
      star (upaResponse nH nV ρ (P₁.azT s) (P₁.elT s)) ⬝ᵥ
        upaResponse nH nV ρ (P₂.azT j) (P₂.elT j) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, txArrayMatrix_apply,
    dotProduct, Pi.star_apply]

theorem conjTranspose_rxArrayMatrix_mul_apply {n₁ n₂ : ℕ} (nH nV : ℕ) (ρ : ℝ)
    (P₁ : ChannelPathData n₁) (P₂ : ChannelPathData n₂) (s : Fin n₁) (j : Fin n₂) :
    ((rxArrayMatrix nH nV ρ P₁)ᴴ * rxArrayMatrix nH nV ρ P₂) s j =
      star (upaResponse nH nV ρ (P₁.azR s) (P₁.elR s)) ⬝ᵥ
        upaResponse nH nV ρ (P₂.azR j) (P₂.elR j) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rxArrayMatrix_apply,
    dotProduct, Pi.star_apply]

/-- Sum of off-diagonal entry moduli `∑_{p ≠ q} |G_{p, q}|` of a square complex matrix. -/
def offDiagNormSum {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ‖G p q‖

theorem offDiagNormSum_def {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) :
    offDiagNormSum G = ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ‖G p q‖ := by rfl

theorem offDiagNormSum_nonneg {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ offDiagNormSum G :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

theorem vecNormSq_mulVec_le_one_add_offDiag {α : Type*} [Fintype α] {n : ℕ}
    (A : Matrix α (Fin n) ℂ) (hdiag : ∀ q : Fin n, (Aᴴ * A) q q = 1) (y : Fin n → ℂ) :
    vecNormSq (A *ᵥ y) ≤ (1 + offDiagNormSum (Aᴴ * A)) * vecNormSq y := by
  rw [vecNormSq_eq_re_star_dotProduct, star_mulVec_dotProduct_mulVec]
  have hexp : (star y ⬝ᵥ ((Aᴴ * A) *ᵥ y)).re =
      vecNormSq y + ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
        (conj (y p) * ((Aᴴ * A) p q * y q)).re := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, Finset.mul_sum,
      Complex.re_sum, vecNormSq_def]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), hdiag p, one_mul, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hexp, add_mul, one_mul]
  gcongr
  rw [offDiagNormSum_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  have h1 : (conj (y p) * ((Aᴴ * A) p q * y q)).re ≤ ‖(Aᴴ * A) p q‖ * (‖y p‖ * ‖y q‖) := by
    calc (conj (y p) * ((Aᴴ * A) p q * y q)).re
        ≤ ‖conj (y p) * ((Aᴴ * A) p q * y q)‖ := Complex.re_le_norm _
      _ = ‖(Aᴴ * A) p q‖ * (‖y p‖ * ‖y q‖) := by rw [norm_mul, norm_mul, Complex.norm_conj]; ring
  have hp : ‖y p‖ ^ 2 ≤ vecNormSq y := by
    rw [vecNormSq_def]; exact Finset.single_le_sum (fun r _ ↦ sq_nonneg ‖y r‖) (Finset.mem_univ p)
  have hq : ‖y q‖ ^ 2 ≤ vecNormSq y := by
    rw [vecNormSq_def]; exact Finset.single_le_sum (fun r _ ↦ sq_nonneg ‖y r‖) (Finset.mem_univ q)
  have hprod : ‖y p‖ * ‖y q‖ ≤ vecNormSq y := by nlinarith [sq_nonneg (‖y p‖ - ‖y q‖)]
  exact h1.trans (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))

theorem vecNormSq_conjTranspose_mulVec_le_one_add_offDiag {α : Type*} [Fintype α] {n : ℕ}
    (A : Matrix α (Fin n) ℂ) (hdiag : ∀ q : Fin n, (Aᴴ * A) q q = 1) (x : α → ℂ) :
    vecNormSq (Aᴴ *ᵥ x) ≤ (1 + offDiagNormSum (Aᴴ * A)) * vecNormSq x := by
  set z : Fin n → ℂ := Aᴴ *ᵥ x
  by_cases hz : vecNormSq z = 0
  · rw [hz]; exact mul_nonneg (by linarith [offDiagNormSum_nonneg (Aᴴ * A)]) (vecNormSq_nonneg x)
  · have hzpos : 0 < vecNormSq z := lt_of_le_of_ne (vecNormSq_nonneg z) (Ne.symm hz)
    have hdot : star z ⬝ᵥ z = star (A *ᵥ z) ⬝ᵥ x := by
      rw [Matrix.star_mulVec (M := A) (v := z)]
      change star z ⬝ᵥ (Aᴴ *ᵥ x) = (star z ᵥ* Aᴴ) ⬝ᵥ x
      exact Matrix.dotProduct_mulVec (star z) Aᴴ x
    have hcs : vecNormSq z ≤ Real.sqrt (vecNormSq (A *ᵥ z)) * Real.sqrt (vecNormSq x) := by
      rw [vecNormSq_eq_re_star_dotProduct, hdot]
      exact (Complex.re_le_norm _).trans (norm_star_dotProduct_le_sqrt_vecNormSq (A *ᵥ z) x)
    have hsq : vecNormSq z ^ 2 ≤ vecNormSq (A *ᵥ z) * vecNormSq x := by
      have h1 : vecNormSq z ^ 2 ≤
          (Real.sqrt (vecNormSq (A *ᵥ z)) * Real.sqrt (vecNormSq x)) ^ 2 :=
        sq_le_sq' (by linarith [vecNormSq_nonneg z, Real.sqrt_nonneg (vecNormSq (A *ᵥ z)),
          Real.sqrt_nonneg (vecNormSq x)]) hcs
      rw [mul_pow, Real.sq_sqrt (vecNormSq_nonneg _), Real.sq_sqrt (vecNormSq_nonneg _)] at h1
      exact h1
    have hcomb : vecNormSq z ^ 2 ≤ (1 + offDiagNormSum (Aᴴ * A)) * vecNormSq x * vecNormSq z := by
      calc vecNormSq z ^ 2 ≤ vecNormSq (A *ᵥ z) * vecNormSq x := hsq
        _ ≤ ((1 + offDiagNormSum (Aᴴ * A)) * vecNormSq z) * vecNormSq x :=
            mul_le_mul_of_nonneg_right (vecNormSq_mulVec_le_one_add_offDiag A hdiag z)
              (vecNormSq_nonneg x)
        _ = (1 + offDiagNormSum (Aᴴ * A)) * vecNormSq x * vecNormSq z := by ring
    rw [sq] at hcomb
    exact le_of_mul_le_mul_right hcomb hzpos

/-! ### Rank-One Channel Gram Algebra -/

theorem vecMulVec_mul_conjTranspose_vecMulVec {r t : Type*} [Fintype t]
    (u₁ u₂ : r → ℂ) (w₁ w₂ : t → ℂ) :
    Matrix.vecMulVec u₁ (star w₁) * (Matrix.vecMulVec u₂ (star w₂))ᴴ =
      (star w₁ ⬝ᵥ w₂) • Matrix.vecMulVec u₁ (star u₂) := by
  ext i l
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
    Matrix.smul_apply, smul_eq_mul, dotProduct, Pi.star_apply, RCLike.star_def,
    map_mul, starRingEnd_self_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

theorem mul_svChannel_eq_sum_qVec {r m : Type*} [Fintype m] {nTI tH tV : ℕ} {ρ : ℝ}
    (H_IR : Matrix r m ℂ) (Φ : Matrix m m ℂ) (P_TI : ChannelPathData nTI)
    (a_r_TI : Fin nTI → m → ℂ) :
    (H_IR * Φ) * (∑ j : Fin nTI, P_TI.gain j • Matrix.vecMulVec (a_r_TI j)
        (star (upaResponse tH tV ρ (P_TI.azT j) (P_TI.elT j)))) =
      ∑ j : Fin nTI, P_TI.gain j • Matrix.vecMulVec (qVec H_IR Φ (a_r_TI j))
        (star (upaResponse tH tV ρ (P_TI.azT j) (P_TI.elT j))) := by
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ext i p
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.vecMulVec_apply, qVec_def, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

theorem sum_rankOne_mul_conjTranspose {r t ι₁ ι₂ : Type*} [Fintype t]
    [Fintype ι₁] [Fintype ι₂]
    (c₁ : ι₁ → ℂ) (u₁ : ι₁ → r → ℂ) (w₁ : ι₁ → t → ℂ)
    (c₂ : ι₂ → ℂ) (u₂ : ι₂ → r → ℂ) (w₂ : ι₂ → t → ℂ) :
    (∑ a : ι₁, c₁ a • Matrix.vecMulVec (u₁ a) (star (w₁ a))) *
      (∑ b : ι₂, c₂ b • Matrix.vecMulVec (u₂ b) (star (w₂ b)))ᴴ =
      ∑ a : ι₁, ∑ b : ι₂,
        (c₁ a * conj (c₂ b) * (star (w₁ a) ⬝ᵥ w₂ b)) •
          Matrix.vecMulVec (u₁ a) (star (u₂ b)) := by
  rw [Matrix.conjTranspose_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    vecMulVec_mul_conjTranspose_vecMulVec, smul_smul, smul_smul]
  simp only [RCLike.star_def, mul_assoc]

theorem sum_rankOne_gram_sub_diag {r t ι : Type*} [Fintype t] [Fintype ι] [DecidableEq ι]
    (c : ι → ℂ) (u : ι → r → ℂ) (w : ι → t → ℂ)
    (hw : ∀ a, star (w a) ⬝ᵥ w a = 1) :
    (∑ a : ι, c a • Matrix.vecMulVec (u a) (star (w a))) *
      (∑ a : ι, c a • Matrix.vecMulVec (u a) (star (w a)))ᴴ -
      ∑ a : ι, ((‖c a‖ ^ 2 : ℝ) : ℂ) • Matrix.vecMulVec (u a) (star (u a)) =
      ∑ a : ι, ∑ b ∈ Finset.univ.erase a,
        (c a * conj (c b) * (star (w a) ⬝ᵥ w b)) •
          Matrix.vecMulVec (u a) (star (u b)) := by
  rw [sum_rankOne_mul_conjTranspose, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hw a, mul_one,
    Complex.mul_conj', ← Complex.ofReal_pow, add_sub_cancel_left]

private lemma frobeniusNormSq_sum_sum_rankOne_le {r ι₁ ι₂ : Type*} [Fintype r]
    (s₁ : Finset ι₁) (s₂ : ι₁ → Finset ι₂) (c : ι₁ → ι₂ → ℂ)
    (u : ι₁ → r → ℂ) (v : ι₂ → r → ℂ) :
    frobeniusNormSq (∑ a ∈ s₁, ∑ b ∈ s₂ a, c a b • Matrix.vecMulVec (u a) (star (v b))) ≤
      (s₁.card : ℝ) * ∑ a ∈ s₁, ((s₂ a).card : ℝ) *
        ∑ b ∈ s₂ a, ‖c a b‖ ^ 2 * (vecNormSq (u a) * vecNormSq (v b)) := by
  refine (frobeniusNormSq_sum_le s₁ _).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ ?_) (Nat.cast_nonneg _)
  refine (frobeniusNormSq_sum_le (s₂ a) _).trans_eq ?_
  simp only [frobeniusNormSq_smul, frobeniusNormSq_vecMulVec_eq, vecNormSq_star]

theorem frobeniusNormSq_totalChannel_gram_sub_le
    {nTR nTI rH rV mH mV tH tV : ℕ} {ρ : ℝ}
    (htH : 0 < tH) (htV : 0 < tV)
    (P_TR : ChannelPathData nTR) (P_TI : ChannelPathData nTI)
    (H_IR : Matrix (Fin rH × Fin rV) (Fin mH × Fin mV) ℂ)
    (Φ : Matrix (Fin mH × Fin mV) (Fin mH × Fin mV) ℂ) :
    let H_TR := svChannel rH rV tH tV ρ P_TR
    let H_TI := svChannel mH mV tH tV ρ P_TI
    let H_tot := totalChannel H_TR H_IR Φ H_TI
    let aR := fun s : Fin nTR ↦ upaResponse rH rV ρ (P_TR.azR s) (P_TR.elR s)
    let aT_TR := fun s : Fin nTR ↦ upaResponse tH tV ρ (P_TR.azT s) (P_TR.elT s)
    let aT_TI := fun j : Fin nTI ↦ upaResponse tH tV ρ (P_TI.azT j) (P_TI.elT j)
    let q := fun j : Fin nTI ↦ qVec H_IR Φ (upaResponse mH mV ρ (P_TI.azR j) (P_TI.elR j))
    let L := (∑ s : Fin nTR, ((‖P_TR.gain s‖ ^ 2 : ℝ) : ℂ) •
        Matrix.vecMulVec (aR s) (star (aR s))) +
      (∑ j : Fin nTI, ((‖P_TI.gain j‖ ^ 2 : ℝ) : ℂ) •
        Matrix.vecMulVec (q j) (star (q j)))
    frobeniusNormSq (H_tot * H_totᴴ - L) ≤
      4 * ((nTR : ℝ) * ∑ s₁ : Fin nTR, ((Finset.univ.erase s₁).card : ℝ) *
        ∑ s₂ ∈ Finset.univ.erase s₁,
          ‖P_TR.gain s₁ * conj (P_TR.gain s₂) * (star (aT_TR s₁) ⬝ᵥ aT_TR s₂)‖ ^ 2 *
            (vecNormSq (aR s₁) * vecNormSq (aR s₂))) +
      4 * ((nTR : ℝ) * ∑ s : Fin nTR, (nTI : ℝ) * ∑ j : Fin nTI,
        ‖P_TR.gain s * conj (P_TI.gain j) * (star (aT_TR s) ⬝ᵥ aT_TI j)‖ ^ 2 *
          (vecNormSq (aR s) * vecNormSq (q j))) +
      4 * ((nTI : ℝ) * ∑ j : Fin nTI, (nTR : ℝ) * ∑ s : Fin nTR,
        ‖P_TI.gain j * conj (P_TR.gain s) * (star (aT_TI j) ⬝ᵥ aT_TR s)‖ ^ 2 *
          (vecNormSq (q j) * vecNormSq (aR s))) +
      4 * ((nTI : ℝ) * ∑ j₁ : Fin nTI, ((Finset.univ.erase j₁).card : ℝ) *
        ∑ j₂ ∈ Finset.univ.erase j₁,
          ‖P_TI.gain j₁ * conj (P_TI.gain j₂) * (star (aT_TI j₁) ⬝ᵥ aT_TI j₂)‖ ^ 2 *
            (vecNormSq (q j₁) * vecNormSq (q j₂))) := by
  intro H_TR H_TI H_tot aR aT_TR aT_TI q L
  set A := H_TR
  set B := H_IR * Φ * H_TI
  have hA : A = ∑ s : Fin nTR, P_TR.gain s • Matrix.vecMulVec (aR s) (star (aT_TR s)) :=
    svChannel_def rH rV tH tV ρ P_TR
  have hB : B = ∑ j : Fin nTI, P_TI.gain j • Matrix.vecMulVec (q j) (star (aT_TI j)) := by
    rw [show B = (H_IR * Φ) * H_TI from rfl, show H_TI = _ from svChannel_def mH mV tH tV ρ P_TI]
    exact mul_svChannel_eq_sum_qVec H_IR Φ P_TI
      (fun j ↦ upaResponse mH mV ρ (P_TI.azR j) (P_TI.elR j))
  have hsplit : H_tot * H_totᴴ - L =
      ((A * Aᴴ - ∑ s : Fin nTR, ((‖P_TR.gain s‖ ^ 2 : ℝ) : ℂ) •
          Matrix.vecMulVec (aR s) (star (aR s))) + A * Bᴴ) +
      (B * Aᴴ + (B * Bᴴ - ∑ j : Fin nTI, ((‖P_TI.gain j‖ ^ 2 : ℝ) : ℂ) •
          Matrix.vecMulVec (q j) (star (q j)))) := by
    have ht : H_tot = A + B := totalChannel_def H_TR H_IR Φ H_TI
    rw [ht, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    dsimp only [L]; abel
  rw [hsplit]
  have h4 : ∀ X₁ X₂ X₃ X₄ : Matrix (Fin rH × Fin rV) (Fin rH × Fin rV) ℂ,
      frobeniusNormSq ((X₁ + X₂) + (X₃ + X₄)) ≤
        4 * frobeniusNormSq X₁ + 4 * frobeniusNormSq X₂ +
          4 * frobeniusNormSq X₃ + 4 * frobeniusNormSq X₄ := fun X₁ X₂ X₃ X₄ ↦ by
    linarith [frobeniusNormSq_add_le (X₁ + X₂) (X₃ + X₄),
      frobeniusNormSq_add_le X₁ X₂, frobeniusNormSq_add_le X₃ X₄]
  refine (h4 _ _ _ _).trans (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) <;>
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  · rw [hA, sum_rankOne_gram_sub_diag P_TR.gain aR aT_TR
      (fun s ↦ star_dotProduct_upaResponse_self htH htV ρ (P_TR.azT s) (P_TR.elT s))]
    simpa only [Finset.card_univ, Fintype.card_fin] using
      frobeniusNormSq_sum_sum_rankOne_le Finset.univ (fun s₁ ↦ Finset.univ.erase s₁)
        (fun s₁ s₂ ↦ P_TR.gain s₁ * conj (P_TR.gain s₂) * (star (aT_TR s₁) ⬝ᵥ aT_TR s₂)) aR aR
  · rw [hA, hB, sum_rankOne_mul_conjTranspose P_TR.gain aR aT_TR P_TI.gain q aT_TI]
    simpa only [Finset.card_univ, Fintype.card_fin] using
      frobeniusNormSq_sum_sum_rankOne_le Finset.univ (fun _ ↦ Finset.univ)
        (fun s j ↦ P_TR.gain s * conj (P_TI.gain j) * (star (aT_TR s) ⬝ᵥ aT_TI j)) aR q
  · rw [hA, hB, sum_rankOne_mul_conjTranspose P_TI.gain q aT_TI P_TR.gain aR aT_TR]
    simpa only [Finset.card_univ, Fintype.card_fin] using
      frobeniusNormSq_sum_sum_rankOne_le Finset.univ (fun _ ↦ Finset.univ)
        (fun j s ↦ P_TI.gain j * conj (P_TR.gain s) * (star (aT_TI j) ⬝ᵥ aT_TR s)) q aR
  · rw [hB, sum_rankOne_gram_sub_diag P_TI.gain q aT_TI
      (fun j ↦ star_dotProduct_upaResponse_self htH htV ρ (P_TI.azT j) (P_TI.elT j))]
    simpa only [Finset.card_univ, Fintype.card_fin] using
      frobeniusNormSq_sum_sum_rankOne_le Finset.univ (fun j₁ ↦ Finset.univ.erase j₁)
        (fun j₁ j₂ ↦ P_TI.gain j₁ * conj (P_TI.gain j₂) * (star (aT_TI j₁) ⬝ᵥ aT_TI j₂)) q q

theorem tendsto_star_dotProduct_upaResponse_zero {ι : Type*} {l : Filter ι}
    {nH nV : ι → ℕ} (hpos : ∀ᶠ k in l, 0 < nH k ∧ 0 < nV k)
    (htop : Filter.Tendsto (fun k ↦ nH k * nV k) l Filter.atTop)
    {ρ φ₁ θ₁ φ₂ θ₂ : ℝ} (h : AnglePairNonAliased ρ φ₁ θ₁ φ₂ θ₂) :
    Filter.Tendsto
      (fun k ↦ star (upaResponse (nH k) (nV k) ρ φ₁ θ₁) ⬝ᵥ
        upaResponse (nH k) (nV k) ρ φ₂ θ₂)
      l (nhds 0) := by
  simp_rw [upaResponse_def]
  exact tendsto_star_dotProduct_upaVec_zero hpos htop ((anglePairNonAliased_iff _ _ _ _ _).mp h)

/-! ### Almost-Sure Non-Aliasing for Continuous Independent Angles -/

private lemma countable_cos_eq (c : ℝ) : Set.Countable {x : ℝ | Real.cos x = c} := by
  by_cases h : ∃ x₀ : ℝ, Real.cos x₀ = c
  · rcases h with ⟨x₀, rfl⟩
    refine Set.Countable.mono ?_ (Set.countable_iUnion fun k : ℤ ↦
      ({x₀ - 2 * (k : ℝ) * Real.pi, 2 * (k : ℝ) * Real.pi - x₀} : Set ℝ).to_countable)
    intro x hx
    change Real.cos x = Real.cos x₀ at hx
    rw [Real.cos_eq_cos_iff] at hx
    rcases hx with ⟨k, hk | hk⟩
    · exact Set.mem_iUnion.mpr ⟨k, Set.mem_insert_iff.mpr (Or.inl (by linarith))⟩
    · refine Set.mem_iUnion.mpr ⟨k, Set.mem_insert_iff.mpr (Or.inr ?_)⟩
      simp only [Set.mem_singleton_iff]; linarith
  · rw [show {x : ℝ | Real.cos x = c} = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ h ⟨x, hx⟩]
    exact Set.countable_empty

private lemma countable_sin_eq (c : ℝ) : Set.Countable {x : ℝ | Real.sin x = c} := by
  by_cases h : ∃ x₀ : ℝ, Real.sin x₀ = c
  · rcases h with ⟨x₀, rfl⟩
    refine Set.Countable.mono ?_ (Set.countable_iUnion fun k : ℤ ↦
      ({x₀ - 2 * (k : ℝ) * Real.pi,
        (2 * (k : ℝ) + 1) * Real.pi - x₀} : Set ℝ).to_countable)
    intro x hx
    change Real.sin x = Real.sin x₀ at hx
    rw [Real.sin_eq_sin_iff] at hx
    rcases hx with ⟨k, hk | hk⟩
    · exact Set.mem_iUnion.mpr ⟨k, Set.mem_insert_iff.mpr (Or.inl (by linarith))⟩
    · refine Set.mem_iUnion.mpr ⟨k, Set.mem_insert_iff.mpr (Or.inr ?_)⟩
      simp only [Set.mem_singleton_iff]; linarith
  · rw [show {x : ℝ | Real.sin x = c} = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ h ⟨x, hx⟩]
    exact Set.countable_empty

private lemma int_mul_of_exp_I_mul_eq_one {ρ x : ℝ} (hρ : ρ ≠ 0)
    (hx : Complex.exp (Complex.I * ((2 * Real.pi * ρ * x : ℝ) : ℂ)) = 1) :
    ∃ k : ℤ, x = (k : ℝ) / ρ := by
  rw [Complex.exp_eq_one_iff] at hx
  rcases hx with ⟨k, hk⟩
  have hre : 2 * Real.pi * ρ * x = (k : ℝ) * (2 * Real.pi) := by
    apply Complex.ofReal_inj.mp
    have hmul : (((2 * Real.pi * ρ * x : ℝ) : ℂ)) * Complex.I =
        (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      rw [mul_comm _ Complex.I, hk, Complex.ofReal_mul, Complex.ofReal_intCast,
        Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
    exact mul_right_cancel₀ Complex.I_ne_zero hmul
  have hdiv : ρ * x = (k : ℝ) :=
    mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by linear_combination hre)
  exact ⟨k, by field_simp [hρ]; linarith⟩

private lemma countable_exp_cos_sub_eq_one {ρ : ℝ} (hρ : ρ ≠ 0) (g₁ : ℝ) :
    Set.Countable {θ₂ : ℝ |
      Complex.exp (Complex.I * ((2 * Real.pi * ρ * (Real.cos θ₂ - g₁) : ℝ) : ℂ)) = 1} := by
  refine Set.Countable.mono ?_
    (Set.countable_iUnion fun k : ℤ ↦ countable_cos_eq (g₁ + (k : ℝ) / ρ))
  intro θ₂ hθ₂
  rcases int_mul_of_exp_I_mul_eq_one hρ hθ₂ with ⟨k, hk⟩
  exact Set.mem_iUnion.mpr ⟨k, show Real.cos θ₂ = g₁ + (k : ℝ) / ρ by linarith⟩

private lemma countable_exp_sin_mul_sub_eq_one {ρ : ℝ} (hρ : ρ ≠ 0) (f₁ : ℝ)
    {θ₂ : ℝ} (hθ₂ : Real.sin θ₂ ≠ 0) :
    Set.Countable {φ₂ : ℝ |
      Complex.exp (Complex.I *
        ((2 * Real.pi * ρ * (Real.sin φ₂ * Real.sin θ₂ - f₁) : ℝ) : ℂ)) = 1} := by
  refine Set.Countable.mono ?_
    (Set.countable_iUnion fun k : ℤ ↦ countable_sin_eq ((f₁ + (k : ℝ) / ρ) / Real.sin θ₂))
  intro φ₂ hφ₂
  rcases int_mul_of_exp_I_mul_eq_one hρ hφ₂ with ⟨k, hk⟩
  refine Set.mem_iUnion.mpr ⟨k, ?_⟩
  change Real.sin φ₂ = (f₁ + (k : ℝ) / ρ) / Real.sin θ₂
  rw [eq_div_iff hθ₂]; linarith

/-- Almost-sure non-aliasing of independent angle pairs `(φ₁, θ₁)` and `(φ₂, θ₂)` when the
marginal distributions of `φ₂` and `θ₂` have no atoms (Eq. (10) probability-one condition). -/
theorem ae_anglePairNonAliased_of_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {ρ : ℝ} (hρ : ρ ≠ 0) {φ₁ θ₁ φ₂ θ₂ : Ω → ℝ}
    (hφ₁ : AEMeasurable φ₁ P) (hθ₁ : AEMeasurable θ₁ P)
    (hφ₂ : AEMeasurable φ₂ P) (hθ₂ : AEMeasurable θ₂ P)
    (hNoAtomφ₂ : MeasureTheory.NullSingletonClass (P.map φ₂))
    (hNoAtomθ₂ : MeasureTheory.NullSingletonClass (P.map θ₂))
    (hindθ : ProbabilityTheory.IndepFun θ₂ θ₁ P)
    (hindφ : ProbabilityTheory.IndepFun φ₂ (fun ω ↦ (φ₁ ω, θ₁ ω, θ₂ ω)) P) :
    ∀ᵐ ω ∂P, AnglePairNonAliased ρ (φ₁ ω) (θ₁ ω) (φ₂ ω) (θ₂ ω) := by
  have hsin_ne : ∀ᵐ ω ∂P, Real.sin (θ₂ ω) ≠ 0 := by
    let S₀ : Set ℝ := {x : ℝ | Real.sin x = 0}
    have hS₀_null : P.map θ₂ S₀ = 0 := (countable_sin_eq 0).measure_zero _
    rw [MeasureTheory.Measure.map_apply_of_aemeasurable hθ₂
      (isClosed_eq Real.continuous_sin continuous_const).measurableSet] at hS₀_null
    exact MeasureTheory.ae_iff.mpr (by simpa [S₀] using hS₀_null)
  have hvert : ∀ᵐ ω ∂P, Complex.exp (Complex.I *
      ((2 * Real.pi * ρ * (Real.cos (θ₂ ω) - Real.cos (θ₁ ω)) : ℝ) : ℂ)) ≠ 1 := by
    let S₁ : Set (ℝ × ℝ) := {p | Complex.exp (Complex.I *
      ((2 * Real.pi * ρ * (Real.cos p.2 - Real.cos p.1) : ℝ) : ℂ)) = 1}
    have hS₁_meas : MeasurableSet S₁ := (isClosed_eq (by fun_prop) continuous_const).measurableSet
    have hprod_null : ((P.map θ₁).prod (P.map θ₂)) S₁ = 0 :=
      MeasureTheory.Measure.measure_prod_null_of_ae_null hS₁_meas <|
        Filter.Eventually.of_forall fun t₁ ↦
          (countable_exp_cos_sub_eq_one hρ (Real.cos t₁)).measure_zero (P.map θ₂)
    rw [← hindθ.symm.map_prod_eq_prod_map_map hθ₁ hθ₂,
      MeasureTheory.Measure.map_apply_of_aemeasurable (hθ₁.prodMk hθ₂) hS₁_meas] at hprod_null
    exact MeasureTheory.ae_iff.mpr (by simpa [S₁] using hprod_null)
  have hhoriz : ∀ᵐ ω ∂P, Real.sin (θ₂ ω) = 0 ∨ Complex.exp (Complex.I *
      ((2 * Real.pi * ρ *
        (Real.sin (φ₂ ω) * Real.sin (θ₂ ω) - Real.sin (φ₁ ω) * Real.sin (θ₁ ω)) : ℝ) : ℂ)) ≠
      1 := by
    let S₂ : Set ((ℝ × ℝ × ℝ) × ℝ) := {q | Real.sin q.1.2.2 ≠ 0 ∧ Complex.exp (Complex.I *
      ((2 * Real.pi * ρ *
        (Real.sin q.2 * Real.sin q.1.2.2 - Real.sin q.1.1 * Real.sin q.1.2.1) : ℝ) : ℂ)) = 1}
    have hS₂_meas : MeasurableSet S₂ :=
      (isClosed_eq (by fun_prop) continuous_const).measurableSet.compl.inter
        (isClosed_eq (by fun_prop) continuous_const).measurableSet
    have hprod_null : ((P.map (fun ω ↦ (φ₁ ω, θ₁ ω, θ₂ ω))).prod (P.map φ₂)) S₂ = 0 := by
      refine MeasureTheory.Measure.measure_prod_null_of_ae_null hS₂_meas ?_
      refine Filter.Eventually.of_forall fun t ↦ ?_
      dsimp only [Pi.zero_apply]
      by_cases hsin : Real.sin t.2.2 = 0
      · have hemp : Prod.mk t ⁻¹' S₂ = ∅ := by ext x; simp [S₂, hsin]
        rw [hemp, MeasureTheory.measure_empty]
      · have hsub : Prod.mk t ⁻¹' S₂ = {x : ℝ | Complex.exp (Complex.I *
            ((2 * Real.pi * ρ *
              (Real.sin x * Real.sin t.2.2 - Real.sin t.1 * Real.sin t.2.1) : ℝ) : ℂ)) = 1} := by
          ext x; simp [S₂, hsin]
        rw [hsub]
        exact (countable_exp_sin_mul_sub_eq_one hρ (Real.sin t.1 * Real.sin t.2.1)
          hsin).measure_zero (P.map φ₂)
    rw [← hindφ.symm.map_prod_eq_prod_map_map (hφ₁.prodMk (hθ₁.prodMk hθ₂)) hφ₂,
      MeasureTheory.Measure.map_apply_of_aemeasurable
        ((hφ₁.prodMk (hθ₁.prodMk hθ₂)).prodMk hφ₂) hS₂_meas] at hprod_null
    rw [MeasureTheory.ae_iff]; convert hprod_null using 2; ext ω; simp [S₂, not_or]
  filter_upwards [hsin_ne, hvert, hhoriz] with ω h1 h2 h3
  rw [anglePairNonAliased_iff, spatialFreqNonAliased_iff]
  exact ⟨h3.resolve_left h1, h2⟩

/-- Almost-sure non-aliasing for independent angle pairs whose distributions are absolutely
continuous with respect to Lebesgue measure. -/
theorem ae_anglePairNonAliased_of_ac {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {ρ : ℝ} (hρ : ρ ≠ 0) {φ₁ θ₁ φ₂ θ₂ : Ω → ℝ}
    (hφ₁ : AEMeasurable φ₁ P) (hθ₁ : AEMeasurable θ₁ P)
    (hφ₂ : AEMeasurable φ₂ P) (hθ₂ : AEMeasurable θ₂ P)
    (hAcφ₂ : P.map φ₂ ≪ MeasureTheory.volume)
    (hAcθ₂ : P.map θ₂ ≪ MeasureTheory.volume)
    (hindθ : ProbabilityTheory.IndepFun θ₂ θ₁ P)
    (hindφ : ProbabilityTheory.IndepFun φ₂ (fun ω ↦ (φ₁ ω, θ₁ ω, θ₂ ω)) P) :
    ∀ᵐ ω ∂P, AnglePairNonAliased ρ (φ₁ ω) (θ₁ ω) (φ₂ ω) (θ₂ ω) :=
  ae_anglePairNonAliased_of_indep hρ hφ₁ hθ₁ hφ₂ hθ₂
    ⟨fun x ↦ hAcφ₂ (MeasureTheory.measure_singleton x)⟩
    ⟨fun x ↦ hAcθ₂ (MeasureTheory.measure_singleton x)⟩ hindθ hindφ

/-- Almost-sure non-aliasing for a mutually independent 4-tuple of random angles
`X = (φ₁, θ₁, φ₂, θ₂)` whose `(φ₂, θ₂)` marginals have atomless laws. -/
theorem ae_anglePairNonAliased_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {ρ : ℝ} (hρ : ρ ≠ 0) (X : Fin 4 → Ω → ℝ)
    (hmeas : ∀ i, Measurable (X i)) (hindep : ProbabilityTheory.iIndepFun X P)
    (hNoAtom₂ : MeasureTheory.NullSingletonClass (P.map (X 2)))
    (hNoAtom₃ : MeasureTheory.NullSingletonClass (P.map (X 3))) :
    ∀ᵐ ω ∂P, AnglePairNonAliased ρ (X 0 ω) (X 1 ω) (X 2 ω) (X 3 ω) := by
  have := hindep.isProbabilityMeasure
  have hindθ : ProbabilityTheory.IndepFun (X 3) (X 1) P := hindep.indepFun (by decide)
  have hind_set := hindep.indepFun_finset {2} {0, 1, 3} (by decide) hmeas
  have hindφ : ProbabilityTheory.IndepFun (X 2) (fun ω ↦ (X 0 ω, X 1 ω, X 3 ω)) P :=
    hind_set.comp
      (measurable_pi_apply (⟨2, by decide⟩ : ({2} : Finset (Fin 4))))
      ((measurable_pi_apply (⟨0, by decide⟩ : ({0, 1, 3} : Finset (Fin 4)))).prodMk
        ((measurable_pi_apply (⟨1, by decide⟩ : ({0, 1, 3} : Finset (Fin 4)))).prodMk
          (measurable_pi_apply (⟨3, by decide⟩ : ({0, 1, 3} : Finset (Fin 4))))))
  exact ae_anglePairNonAliased_of_indep hρ (hmeas 0).aemeasurable (hmeas 1).aemeasurable
    (hmeas 2).aemeasurable (hmeas 3).aemeasurable hNoAtom₂ hNoAtom₃ hindθ hindφ

/-! ### Asymptotic Orthogonality of Transmit Array Matrices & `H_tot H_totᴴ` (Eqs. (10)–(11)) -/

/-- Asymptotic orthogonality `(A_t^TR)ᴴ A_t^TI → 0` as `N_t = tH * tV → ∞` (Eq. (10)). -/
theorem tendsto_conjTranspose_txArrayMatrix_mul_zero {ι : Type*} {l : Filter ι}
    {nTR nTI : ℕ} {tH tV : ι → ℕ} {ρ : ℝ}
    {P_TR : ChannelPathData nTR} {P_TI : ChannelPathData nTI}
    (htPos : ∀ᶠ k in l, 0 < tH k ∧ 0 < tV k)
    (htTop : Filter.Tendsto (fun k ↦ tH k * tV k) l Filter.atTop)
    (hNonAlias : ∀ (s : Fin nTR) (j : Fin nTI),
      AnglePairNonAliased ρ (P_TR.azT s) (P_TR.elT s) (P_TI.azT j) (P_TI.elT j))
    (s : Fin nTR) (j : Fin nTI) :
    Filter.Tendsto
      (fun k ↦ ((txArrayMatrix (tH k) (tV k) ρ P_TR)ᴴ *
        txArrayMatrix (tH k) (tV k) ρ P_TI) s j)
      l (nhds 0) := by
  simp_rw [conjTranspose_txArrayMatrix_mul_apply]
  exact tendsto_star_dotProduct_upaResponse_zero htPos htTop (hNonAlias s j)

private lemma tendsto_quad_cross_zero {ι α₁ α₂ : Type*} {l : Filter ι}
    {tH tV : ι → ℕ} {ρ : ℝ}
    (htPos : ∀ᶠ k in l, 0 < tH k ∧ 0 < tV k)
    (htTop : Filter.Tendsto (fun k ↦ tH k * tV k) l Filter.atTop)
    (s₁ : Finset α₁) (s₂ : α₁ → Finset α₂) (n₀ : ℝ)
    (c : α₁ → α₂ → ℂ) (C : α₁ → α₂ → ℝ)
    (φ₁ θ₁ : α₁ → ℝ) (φ₂ θ₂ : α₂ → ℝ)
    (hna : ∀ a ∈ s₁, ∀ b ∈ s₂ a, AnglePairNonAliased ρ (φ₁ a) (θ₁ a) (φ₂ b) (θ₂ b)) :
    Filter.Tendsto (fun k ↦ 4 * (n₀ * ∑ a ∈ s₁, ((s₂ a).card : ℝ) * ∑ b ∈ s₂ a,
      ‖c a b * (star (upaResponse (tH k) (tV k) ρ (φ₁ a) (θ₁ a)) ⬝ᵥ
        upaResponse (tH k) (tV k) ρ (φ₂ b) (θ₂ b))‖ ^ 2 * C a b)) l (nhds 0) := by
  have hs := tendsto_sum_zero s₁
    (fun a k ↦ ((s₂ a).card : ℝ) * ∑ b ∈ s₂ a,
      ‖c a b * (star (upaResponse (tH k) (tV k) ρ (φ₁ a) (θ₁ a)) ⬝ᵥ
        upaResponse (tH k) (tV k) ρ (φ₂ b) (θ₂ b))‖ ^ 2 * C a b)
    fun a ha ↦ by
      have hin := tendsto_sum_zero (s₂ a)
        (fun b k ↦ ‖c a b * (star (upaResponse (tH k) (tV k) ρ (φ₁ a) (θ₁ a)) ⬝ᵥ
          upaResponse (tH k) (tV k) ρ (φ₂ b) (θ₂ b))‖ ^ 2 * C a b)
        fun b hb ↦ by
          have h0 := (tendsto_star_dotProduct_upaResponse_zero htPos htTop
            (hna a ha b hb)).const_mul (c a b)
          simpa only [mul_zero, norm_zero, zero_pow two_ne_zero, zero_mul] using
            ((h0.norm).pow 2).mul_const (C a b)
      simpa only [mul_zero] using hin.const_mul ((s₂ a).card : ℝ)
  simpa only [mul_zero] using (hs.const_mul n₀).const_mul 4

/-- Asymptotic Gram expansion of `H_tot H_totᴴ` as `N_t = tH * tV → ∞` (Eq. (11)). -/
theorem tendsto_frobeniusNormSq_totalChannel_gram_sub {ι : Type*} {l : Filter ι}
    {nTR nTI rH rV mH mV : ℕ} {tH tV : ι → ℕ} {ρ : ℝ}
    {P_TR : ChannelPathData nTR} {P_TI : ChannelPathData nTI}
    (H_IR : Matrix (Fin rH × Fin rV) (Fin mH × Fin mV) ℂ)
    (Φ : Matrix (Fin mH × Fin mV) (Fin mH × Fin mV) ℂ)
    (htPos : ∀ᶠ k in l, 0 < tH k ∧ 0 < tV k)
    (htTop : Filter.Tendsto (fun k ↦ tH k * tV k) l Filter.atTop)
    (hTR : ∀ s₁ s₂ : Fin nTR, s₁ ≠ s₂ →
      AnglePairNonAliased ρ (P_TR.azT s₁) (P_TR.elT s₁) (P_TR.azT s₂) (P_TR.elT s₂))
    (hTI : ∀ j₁ j₂ : Fin nTI, j₁ ≠ j₂ →
      AnglePairNonAliased ρ (P_TI.azT j₁) (P_TI.elT j₁) (P_TI.azT j₂) (P_TI.elT j₂))
    (hCross : ∀ (s : Fin nTR) (j : Fin nTI),
      AnglePairNonAliased ρ (P_TR.azT s) (P_TR.elT s) (P_TI.azT j) (P_TI.elT j)) :
    Filter.Tendsto
      (fun k ↦
        let H_tot := totalChannel (svChannel rH rV (tH k) (tV k) ρ P_TR) H_IR Φ
          (svChannel mH mV (tH k) (tV k) ρ P_TI)
        let L :=
          (∑ s : Fin nTR, ((‖P_TR.gain s‖ ^ 2 : ℝ) : ℂ) •
            Matrix.vecMulVec (upaResponse rH rV ρ (P_TR.azR s) (P_TR.elR s))
              (star (upaResponse rH rV ρ (P_TR.azR s) (P_TR.elR s)))) +
          (∑ j : Fin nTI, ((‖P_TI.gain j‖ ^ 2 : ℝ) : ℂ) •
            Matrix.vecMulVec
              (qVec H_IR Φ (upaResponse mH mV ρ (P_TI.azR j) (P_TI.elR j)))
              (star (qVec H_IR Φ (upaResponse mH mV ρ (P_TI.azR j) (P_TI.elR j)))))
        frobeniusNormSq (H_tot * H_totᴴ - L))
      l (nhds 0) := by
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ frobeniusNormSq_nonneg _)
    (htPos.mono fun k hk ↦
      frobeniusNormSq_totalChannel_gram_sub_le hk.1 hk.2 P_TR P_TI H_IR Φ) ?_
  have h1 := tendsto_quad_cross_zero htPos htTop
    (Finset.univ : Finset (Fin nTR)) (fun s₁ ↦ Finset.univ.erase s₁) (nTR : ℝ)
    (fun s₁ s₂ ↦ P_TR.gain s₁ * conj (P_TR.gain s₂))
    (fun s₁ s₂ ↦ vecNormSq (upaResponse rH rV ρ (P_TR.azR s₁) (P_TR.elR s₁)) *
      vecNormSq (upaResponse rH rV ρ (P_TR.azR s₂) (P_TR.elR s₂)))
    P_TR.azT P_TR.elT P_TR.azT P_TR.elT
    fun s₁ _ s₂ hs₂ ↦ hTR s₁ s₂ (Finset.ne_of_mem_erase hs₂).symm
  have h2 := tendsto_quad_cross_zero htPos htTop
    (Finset.univ : Finset (Fin nTR)) (fun _ ↦ (Finset.univ : Finset (Fin nTI))) (nTR : ℝ)
    (fun s j ↦ P_TR.gain s * conj (P_TI.gain j))
    (fun s j ↦ vecNormSq (upaResponse rH rV ρ (P_TR.azR s) (P_TR.elR s)) *
      vecNormSq (qVec H_IR Φ (upaResponse mH mV ρ (P_TI.azR j) (P_TI.elR j))))
    P_TR.azT P_TR.elT P_TI.azT P_TI.elT fun s _ j _ ↦ hCross s j
  have h3 := tendsto_quad_cross_zero htPos htTop
    (Finset.univ : Finset (Fin nTI)) (fun _ ↦ (Finset.univ : Finset (Fin nTR))) (nTI : ℝ)
    (fun j s ↦ P_TI.gain j * conj (P_TR.gain s))
    (fun j s ↦ vecNormSq (qVec H_IR Φ (upaResponse mH mV ρ (P_TI.azR j) (P_TI.elR j))) *
      vecNormSq (upaResponse rH rV ρ (P_TR.azR s) (P_TR.elR s)))
    P_TI.azT P_TI.elT P_TR.azT P_TR.elT fun j _ s _ ↦ (hCross s j).symm
  have h4 := tendsto_quad_cross_zero htPos htTop
    (Finset.univ : Finset (Fin nTI)) (fun j₁ ↦ Finset.univ.erase j₁) (nTI : ℝ)
    (fun j₁ j₂ ↦ P_TI.gain j₁ * conj (P_TI.gain j₂))
    (fun j₁ j₂ ↦ vecNormSq (qVec H_IR Φ (upaResponse mH mV ρ (P_TI.azR j₁) (P_TI.elR j₁))) *
      vecNormSq (qVec H_IR Φ (upaResponse mH mV ρ (P_TI.azR j₂) (P_TI.elR j₂))))
    P_TI.azT P_TI.elT P_TI.azT P_TI.elT
    fun j₁ _ j₂ hj₂ ↦ hTI j₁ j₂ (Finset.ne_of_mem_erase hj₂).symm
  simp only [Finset.card_univ, Fintype.card_fin] at h2 h3
  simpa only [add_zero] using ((h1.add h2).add h3).add h4

end Papers.arxiv_2105_13647

end
