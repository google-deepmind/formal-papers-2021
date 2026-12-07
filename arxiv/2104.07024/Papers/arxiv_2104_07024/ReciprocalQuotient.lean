module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Roudy El Haddad,
"Explicit Formula for the n-th Derivative of a Quotient", arXiv:2104.07024 (v4),
https://arxiv.org/abs/2104.07024 (DOI: 10.30538/psrp-oma2022.0117).
Original paper copyright (c) 2021 Roudy El Haddad, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.IteratedDifferentiable
public import Papers.arxiv_2104_07024.PartitionMultinomial

import PaperLib.Analysis.SpecialFunctions.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Explicit Formulas for the $n$-th Derivative of a Reciprocal and of a Quotient

This module formalizes Sections 2 and 3 of Roudy El Haddad, *Explicit Formula for the $n$-th
Derivative of a Quotient* (`arXiv:2104.07024v4`), over an arbitrary characteristic-zero
nontrivially normed field `𝕜` under minimal pointwise $n$-th order differentiability
(`IteratedDifferentiableAt 𝕜 n`) inside `namespace Papers.arxiv_2104_07024`:

- **Reciprocal derivative factor $C_k$ (`reciprocalDerivFactor`)**:
  Defines $C_k(z) = \frac{(-1)^{|p|} |p|!}{z^{|p| + 1}}$ for an integer partition `p : m.Partition`
  and proves its identification with the $|p|$-th iterated derivative of $w \mapsto 1 / w$ at
  any nonzero $z \in \mathbb{k}$.
- **Explicit reciprocal rule and equivalent partition forms**:
  Proves the explicit partition-sum formula for $(v^{-1})^{(n)}$ and $(1 / v)^{(n)}$ by strong
  induction on $n$ from Xenophontos's recursive formula together with single-part partition
  insertion reindexing and shifted-multinomial summation, followed by the compact $C_k$ form,
  the multiset-multinomial $\binom{n}{I_k}$ forms, and the `Finset.Icc 1 m` multinomial Leibniz
  product rule.
- **First derivative of a finite product**:
  Proves both the unconditional product rule over `Finset.Icc 1 n` and the logarithmic-derivative
  sum form under explicit pointwise non-vanishing of the factors, together with a concrete real
  counterexample at $x = 0$ demonstrating that the non-vanishing hypothesis is necessary.
- **Explicit quotient rule and equivalent partition forms**:
  Combines the pointwise binary Leibniz rule with the explicit reciprocal rule to establish the
  iterated and flattened $\Sigma$-indexed partition-sum formulas for $(u / v)^{(n)}$, together
  with the compact $C_k$ forms and the extended multiset-multinomial $\binom{n}{I_k, n - \pi_k}$
  forms.
- **Intended-domain non-vacuity and regularity-sharpness witnesses**:
  Verifies all hypotheses and explicit evaluated values of the quotient rule both for the
  non-$C^1$ denominator $v(y) = 2 + y^2 \sin(1 / y)$ at $x = 0$, $n = 1$ (confirming applicability
  strictly beyond `ContDiffAt`) and at higher order $n = 3$, $x = 1$ for $u(y) = y^2$,
  $v(y) = 1 + y$.

## Main declarations

All public declarations live in `namespace Papers.arxiv_2104_07024`:

- `reciprocalDerivFactor`, `reciprocalDerivFactor_def`, `reciprocalDerivFactor_zero`,
  `reciprocalDerivFactor_eq_iteratedDeriv_one_div`.
- `iteratedDeriv_inv_eq_partition_sum`, `iteratedDeriv_one_div_eq_partition_sum`,
  `iteratedDeriv_one_div_eq_partition_sum_reciprocalDerivFactor`,
  `iteratedDeriv_one_div_eq_parts_multinomial_sum_reciprocalDerivFactor`,
  `iteratedDeriv_one_div_eq_parts_multinomial_sum_neg_div`,
  `iteratedDeriv_Icc_prod_of_iteratedDifferentiableAt`.
- `deriv_Icc_prod_eq_sum_mul_prod_erase`, `deriv_finset_prod_eq_prod_mul_sum_div`,
  `deriv_Icc_prod_eq_prod_mul_sum_div`, `deriv_Icc_prod_ne_prod_mul_sum_div_at_zero`.
- `iteratedDeriv_div_eq_partition_sum`, `iteratedDeriv_div_eq_sigma_partition_sum`,
  `iteratedDeriv_div_eq_sub_partition_sum_reciprocalDerivFactor`,
  `iteratedDeriv_div_eq_sigma_partition_sum_reciprocalDerivFactor`,
  `iteratedDeriv_div_eq_sigma_cons_multinomial_reciprocalDerivFactor`,
  `iteratedDeriv_div_eq_sigma_cons_multinomial_neg_div`.
- `iteratedDeriv_div_one_add_div_two_add_sqMulSinInv_zero`,
  `iteratedDeriv_three_sq_div_one_add_one`.

## Source correspondence

Source file: `DerivativeOfAQuotient.tex` (`arXiv:2104.07024v4`):

- Section 2, Eq. (5) (``, lines 141–146):
  `Papers.arxiv_2104_07024.reciprocalDerivFactor`,
  `Papers.arxiv_2104_07024.reciprocalDerivFactor_def`,
  `Papers.arxiv_2104_07024.reciprocalDerivFactor_zero`,
  `Papers.arxiv_2104_07024.reciprocalDerivFactor_eq_iteratedDeriv_one_div`.
- Section 2, Theorem 2.1 (``, lines 126–133, 157–229):
  `Papers.arxiv_2104_07024.iteratedDeriv_inv_eq_partition_sum`,
  `Papers.arxiv_2104_07024.iteratedDeriv_one_div_eq_partition_sum`.
- Section 2, Remark 1 on Theorem 2.1 (lines 134–148):
  `Papers.arxiv_2104_07024.iteratedDeriv_one_div_eq_partition_sum_reciprocalDerivFactor`.
- Section 2, Remark 2 on Theorem 2.1 (lines 149–156):
  `Papers.arxiv_2104_07024.iteratedDeriv_one_div_eq_parts_multinomial_sum_reciprocalDerivFactor`,
  `Papers.arxiv_2104_07024.iteratedDeriv_one_div_eq_parts_multinomial_sum_neg_div`.
- Section 2, Remark (multinomial product rule), Eq. (6) (lines 230–236):
  `Papers.arxiv_2104_07024.iteratedDeriv_Icc_prod_of_iteratedDifferentiableAt`.
- Section 2, Proposition 2.1 (``, lines 240–260; formalized with summation index `i`
  matching line 257 and explicit non-vanishing denominator guard `∀ i ∈ Finset.Icc 1 n, u i x ≠ 0`
  alongside the unconditional product rule):
  `Papers.arxiv_2104_07024.deriv_Icc_prod_eq_sum_mul_prod_erase`,
  `Papers.arxiv_2104_07024.deriv_finset_prod_eq_prod_mul_sum_div`,
  `Papers.arxiv_2104_07024.deriv_Icc_prod_eq_prod_mul_sum_div`,
  `Papers.arxiv_2104_07024.deriv_Icc_prod_ne_prod_mul_sum_div_at_zero`.
- Section 3, Theorem 3.1 (``, lines 314–327):
  `Papers.arxiv_2104_07024.iteratedDeriv_div_eq_partition_sum`,
  `Papers.arxiv_2104_07024.iteratedDeriv_div_eq_sigma_partition_sum`.
- Section 3, Remark 1 on Theorem 3.1 (lines 328–337):
  `Papers.arxiv_2104_07024.iteratedDeriv_div_eq_sub_partition_sum_reciprocalDerivFactor`,
  `Papers.arxiv_2104_07024.iteratedDeriv_div_eq_sigma_partition_sum_reciprocalDerivFactor`.
- Section 3, Remark 2 on Theorem 3.1 (lines 348–357):
  `Papers.arxiv_2104_07024.iteratedDeriv_div_eq_sigma_cons_multinomial_reciprocalDerivFactor`,
  `Papers.arxiv_2104_07024.iteratedDeriv_div_eq_sigma_cons_multinomial_neg_div`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_07024

open Filter Topology
open scoped Nat

/-! ### Section 1: Reciprocal Derivative Factor -/

/-- The reciprocal derivative factor
$C_k(z) = \frac{(-1)^{|p|} |p|!}{z^{|p| + 1}}$ associated with an integer partition
`p : m.Partition` and a scalar `z : 𝕜`. -/
def reciprocalDerivFactor {𝕜 : Type*} [DivisionRing 𝕜] {m : ℕ} (p : m.Partition) (z : 𝕜) : 𝕜 :=
  (-1 : 𝕜) ^ p.parts.card * (p.parts.card ! : 𝕜) / z ^ (p.parts.card + 1)

/-- Definitional unfolding of `reciprocalDerivFactor`. -/
theorem reciprocalDerivFactor_def {𝕜 : Type*} [DivisionRing 𝕜] {m : ℕ}
    (p : m.Partition) (z : 𝕜) :
    reciprocalDerivFactor p z =
      (-1 : 𝕜) ^ p.parts.card * (p.parts.card ! : 𝕜) / z ^ (p.parts.card + 1) := by
  rfl

@[scoped simp]
theorem reciprocalDerivFactor_zero {𝕜 : Type*} [DivisionRing 𝕜]
    (p : (0 : ℕ).Partition) (z : 𝕜) :
    reciprocalDerivFactor p z = 1 / z := by
  simp [reciprocalDerivFactor_def]

/-- At any nonzero point `z : 𝕜`, `reciprocalDerivFactor p z` equals the `p.parts.card`-th
iterated derivative of `w ↦ 1 / w` evaluated at `z`. -/
theorem reciprocalDerivFactor_eq_iteratedDeriv_one_div {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {m : ℕ} (p : m.Partition) {z : 𝕜} (hz : z ≠ 0) :
    reciprocalDerivFactor p z = iteratedDeriv p.parts.card (fun w : 𝕜 ↦ 1 / w) z := by
  simp only [one_div]
  rw [iteratedDeriv_inv hz p.parts.card, reciprocalDerivFactor_def, inv_pow, div_eq_mul_inv]

/-! ### Section 2: Algebraic Partition-Term Helpers -/

section Helpers

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

private lemma partCountMultinomial_mul_div_eq_reciprocalDerivFactor {m : ℕ}
    (p : m.Partition) (z : 𝕜) (a : ℕ → 𝕜) :
    (partCountMultinomial p : 𝕜) *
        ((-1 : 𝕜) ^ p.parts.card / z ^ (p.parts.card + 1)) *
        (∏ i ∈ Finset.Icc 1 m, a i) =
      reciprocalDerivFactor p z *
        ∏ i ∈ Finset.Icc 1 m, ((1 : 𝕜) / ((p.parts.count i)! : 𝕜)) * a i := by
  set P : 𝕜 := ∏ i ∈ Finset.Icc 1 m, ((p.parts.count i)! : 𝕜)
  have hfac : (p.parts.card ! : 𝕜) = (partCountMultinomial p : 𝕜) * P := by
    dsimp only [P]
    exact_mod_cast (partCountMultinomial_mul_prod_factorial p).symm
  have hP_ne : P ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hdiv : ∏ i ∈ Finset.Icc 1 m, ((1 : 𝕜) / ((p.parts.count i)! : 𝕜)) = P⁻¹ := by
    simp only [one_div, P, Finset.prod_inv_distrib]
  rw [Finset.prod_mul_distrib, hdiv, reciprocalDerivFactor_def, hfac]
  simp only [div_eq_mul_inv]
  calc
    (partCountMultinomial p : 𝕜) * ((-1 : 𝕜) ^ p.parts.card * (z ^ (p.parts.card + 1))⁻¹) *
        ∏ i ∈ Finset.Icc 1 m, a i
      = ((partCountMultinomial p : 𝕜) * P * P⁻¹) *
          ((-1 : 𝕜) ^ p.parts.card * (z ^ (p.parts.card + 1))⁻¹) *
          ∏ i ∈ Finset.Icc 1 m, a i := by
        rw [mul_inv_cancel_right₀ hP_ne]
    _ = (-1 : 𝕜) ^ p.parts.card * ((partCountMultinomial p : 𝕜) * P) *
          (z ^ (p.parts.card + 1))⁻¹ * (P⁻¹ * ∏ i ∈ Finset.Icc 1 m, a i) := by ring

private lemma prod_factorial_pow_mul_prod_div_eq {m : ℕ} (p : m.Partition) (d : ℕ → 𝕜) :
    (∏ i ∈ Finset.Icc 1 m, ((i ! : 𝕜) ^ (p.parts.count i))) *
        (∏ i ∈ Finset.Icc 1 m,
          ((1 : 𝕜) / ((p.parts.count i)! : 𝕜)) *
            (d i / (i ! : 𝕜)) ^ (p.parts.count i)) =
      ∏ i ∈ Finset.Icc 1 m, (d i) ^ (p.parts.count i) / ((p.parts.count i)! : 𝕜) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hi_ne : ((i ! : 𝕜) ^ (p.parts.count i)) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))
  rw [div_pow]
  calc
    (i ! : 𝕜) ^ p.parts.count i *
        (1 / ((p.parts.count i)! : 𝕜) * (d i ^ p.parts.count i / (i ! : 𝕜) ^ p.parts.count i))
      = (1 / ((p.parts.count i)! : 𝕜)) *
          ((i ! : 𝕜) ^ p.parts.count i * (d i ^ p.parts.count i / (i ! : 𝕜) ^ p.parts.count i)) :=
        by ring
    _ = (1 / ((p.parts.count i)! : 𝕜)) * d i ^ p.parts.count i := by
        rw [mul_div_cancel₀ _ hi_ne]
    _ = d i ^ p.parts.count i / ((p.parts.count i)! : 𝕜) := by ring

private lemma prod_factorial_pow_mul_neg_pow_div_eq {m : ℕ} (p : m.Partition) (z : 𝕜)
    (d : ℕ → 𝕜) :
    (∏ i ∈ Finset.Icc 1 m, ((i ! : 𝕜) ^ (p.parts.count i))) *
        ((-1 : 𝕜) ^ p.parts.card / z ^ (p.parts.card + 1)) *
        (∏ i ∈ Finset.Icc 1 m, (d i / (i ! : 𝕜)) ^ (p.parts.count i)) =
      (1 / z) * ∏ i ∈ Finset.Icc 1 m, (-(d i / z)) ^ (p.parts.count i) := by
  have hpow_z :
      (-1 : 𝕜) ^ p.parts.card / z ^ (p.parts.card + 1) =
        (1 / z) * ((-1 : 𝕜) / z) ^ p.parts.card := by
    rw [pow_succ', div_pow]
    ring
  have hcard_prod :
      ((-1 : 𝕜) / z) ^ p.parts.card =
        ∏ i ∈ Finset.Icc 1 m, ((-1 : 𝕜) / z) ^ (p.parts.count i) := by
    rw [← sum_Icc_count p, Finset.prod_pow_eq_pow_sum]
  rw [hpow_z, hcard_prod]
  have hrearr :
      (∏ i ∈ Finset.Icc 1 m, (i ! : 𝕜) ^ p.parts.count i) *
          (1 / z * ∏ i ∈ Finset.Icc 1 m, ((-1 : 𝕜) / z) ^ p.parts.count i) *
          (∏ i ∈ Finset.Icc 1 m, (d i / (i ! : 𝕜)) ^ p.parts.count i) =
        (1 / z) *
          (((∏ i ∈ Finset.Icc 1 m, (i ! : 𝕜) ^ p.parts.count i) *
              ∏ i ∈ Finset.Icc 1 m, ((-1 : 𝕜) / z) ^ p.parts.count i) *
            ∏ i ∈ Finset.Icc 1 m, (d i / (i ! : 𝕜)) ^ p.parts.count i) := by ring
  rw [hrearr, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← mul_pow, ← mul_pow]
  congr 1
  have hi_ne : (i ! : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  calc
    (i ! : 𝕜) * (-1 / z) * (d i / (i ! : 𝕜))
      = (-1 / z) * ((i ! : 𝕜) * (d i / (i ! : 𝕜))) := by ring
    _ = (-1 / z) * d i := by rw [mul_div_cancel₀ _ hi_ne]
    _ = -(d i / z) := by ring

private lemma sum_range_sum_partition_eq_sum_sigma {M : Type*} [AddCommMonoid M] (n : ℕ)
    (F : ∀ l : ℕ, l.Partition → M) :
    (∑ l ∈ Finset.range (n + 1), ∑ p : l.Partition, F l p) =
      ∑ pq : Σ l : Fin (n + 1), (l : ℕ).Partition, F (pq.1 : ℕ) pq.2 := by
  rw [← Fin.sum_univ_eq_sum_range (fun l ↦ ∑ p : l.Partition, F l p) (n + 1)]
  exact (Fintype.sum_sigma (f := fun pq : Σ l : Fin (n + 1), (l : ℕ).Partition ↦ F pq.1 pq.2)).symm

end Helpers

/-! ### Section 3: Explicit Reciprocal Rule and Remarks -/

section ReciprocalRule

/-- Explicit partition-sum formula for the `n`-th iterated derivative of a reciprocal
`y ↦ (v y)⁻¹` at `x` over a characteristic-zero nontrivially normed field `𝕜`, assuming `v` is `n`
times differentiable at `x` and `v x ≠ 0`. -/
theorem iteratedDeriv_inv_eq_partition_sum {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {v : 𝕜 → 𝕜} {n : ℕ} {x : 𝕜} (hv : IteratedDifferentiableAt 𝕜 n v x) (hvx : v x ≠ 0) :
    iteratedDeriv n (fun y ↦ (v y)⁻¹) x =
      (n ! : 𝕜) *
        ∑ p : n.Partition,
          (partCountMultinomial p : 𝕜) *
            ((-1 : 𝕜) ^ p.parts.card / (v x) ^ (p.parts.card + 1)) *
            ∏ i ∈ Finset.Icc 1 n,
              (iteratedDeriv i v x / (i ! : 𝕜)) ^ (p.parts.count i) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn1 : 1 ≤ n := hn
      rw [iteratedDeriv_inv_eq_recurrence hn1 hv hvx]
      set w : ℕ → 𝕜 := fun i ↦ iteratedDeriv i v x / (i ! : 𝕜)
      set g : ℕ → 𝕜 := fun r ↦ (-1 : 𝕜) ^ (r + 1) / (v x) ^ (r + 2)
      have hreindex :
          ∑ j ∈ Finset.range n,
              w (n - j) * (iteratedDeriv j (fun y ↦ (v y)⁻¹) x / (j ! : 𝕜)) =
            ∑ a ∈ Finset.Icc 1 n,
              w a * (iteratedDeriv (n - a) (fun y ↦ (v y)⁻¹) x / ((n - a)! : 𝕜)) := by
        refine Finset.sum_nbij' (fun j ↦ n - j) (fun a ↦ n - a) ?_ ?_ ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_range] at hj
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro a ha
          rw [Finset.mem_Icc] at ha
          exact Finset.mem_range.mpr (by omega)
        · intro j hj
          rw [Finset.mem_range] at hj
          omega
        · intro a ha
          rw [Finset.mem_Icc] at ha
          omega
        · intro j hj
          rw [Finset.mem_range] at hj
          rw [show n - (n - j) = j by omega]
      change -((n ! : 𝕜) / v x) *
          (∑ j ∈ Finset.range n,
            w (n - j) * (iteratedDeriv j (fun y ↦ (v y)⁻¹) x / (j ! : 𝕜))) = _
      rw [hreindex]
      have hpush :
          -((n ! : 𝕜) / v x) *
              (∑ a ∈ Finset.Icc 1 n,
                w a * (iteratedDeriv (n - a) (fun y ↦ (v y)⁻¹) x / ((n - a)! : 𝕜))) =
            (n ! : 𝕜) *
              ∑ a ∈ Finset.Icc 1 n,
                ((-1 : 𝕜) / v x) *
                  (w a * (iteratedDeriv (n - a) (fun y ↦ (v y)⁻¹) x / ((n - a)! : 𝕜))) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        ring
      rw [hpush]
      congr 1
      have hstep :
          ∀ a ∈ Finset.Icc 1 n,
            ((-1 : 𝕜) / v x) *
                (w a * (iteratedDeriv (n - a) (fun y ↦ (v y)⁻¹) x / ((n - a)! : 𝕜))) =
              ∑ p : n.Partition,
                (shiftedMultinomial (Finset.Icc 1 n) (fun i ↦ p.parts.count i) a : 𝕜) *
                  g (p.parts.card - 1) *
                  ∏ i ∈ Finset.Icc 1 n, w i ^ (p.parts.count i) := by
        intro a ha
        obtain ⟨ha1, han⟩ := Finset.mem_Icc.mp ha
        have hlt : n - a < n := by omega
        have hna_ne : ((n - a)! : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [ih (n - a) hlt (hv.of_le (Nat.sub_le n a)), mul_div_cancel_left₀ _ hna_ne,
          Finset.mul_sum, Finset.mul_sum]
        have hterm :
            (∑ q : (n - a).Partition,
                (-1 : 𝕜) / v x *
                  (w a *
                    ((partCountMultinomial q : 𝕜) *
                      ((-1 : 𝕜) ^ q.parts.card / (v x) ^ (q.parts.card + 1)) *
                      ∏ i ∈ Finset.Icc 1 (n - a), w i ^ (q.parts.count i)))) =
              ∑ q : (n - a).Partition,
                (partCountMultinomial q : 𝕜) * g q.parts.card *
                  (w a * ∏ i ∈ Finset.Icc 1 (n - a), w i ^ (q.parts.count i)) := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          dsimp only [g]
          rw [pow_succ (-1 : 𝕜) q.parts.card, pow_succ (v x) (q.parts.card + 1)]
          ring
        rw [hterm, sum_sub_partition_eq_sum_shiftedMultinomial ha1 han g w]
      rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hsum_shift :
          (∑ a ∈ Finset.Icc 1 n,
              (shiftedMultinomial (Finset.Icc 1 n) (fun i ↦ p.parts.count i) a : 𝕜)) =
            (partCountMultinomial p : 𝕜) := by
        rw [← Nat.cast_sum, ← sum_range_shiftedMultinomial_sub,
          sum_range_shiftedMultinomial_eq_partCountMultinomial hn1 p]
      have hcard_pos : 1 ≤ p.parts.card := card_parts_pos hn1 p
      have hg_card :
          g (p.parts.card - 1) = (-1 : 𝕜) ^ p.parts.card / (v x) ^ (p.parts.card + 1) := by
        dsimp only [g]
        rw [Nat.sub_add_cancel hcard_pos, show p.parts.card - 1 + 2 = p.parts.card + 1 by omega]
      have hfactor :
          (∑ a ∈ Finset.Icc 1 n,
              (shiftedMultinomial (Finset.Icc 1 n) (fun i ↦ p.parts.count i) a : 𝕜) *
                g (p.parts.card - 1) *
                ∏ i ∈ Finset.Icc 1 n, w i ^ (p.parts.count i)) =
            (∑ a ∈ Finset.Icc 1 n,
              (shiftedMultinomial (Finset.Icc 1 n) (fun i ↦ p.parts.count i) a : 𝕜)) *
              g (p.parts.card - 1) *
              ∏ i ∈ Finset.Icc 1 n, w i ^ (p.parts.count i) := by
        rw [Finset.sum_mul, Finset.sum_mul]
      rw [hfactor, hsum_shift, hg_card]

/-- Explicit partition-sum formula for the `n`-th iterated derivative of `y ↦ 1 / v y` at `x` over
a characteristic-zero nontrivially normed field `𝕜`, assuming `v` is `n` times differentiable at
`x` and `v x ≠ 0`. -/
theorem iteratedDeriv_one_div_eq_partition_sum {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CharZero 𝕜] {v : 𝕜 → 𝕜} {n : ℕ} {x : 𝕜}
    (hv : IteratedDifferentiableAt 𝕜 n v x) (hvx : v x ≠ 0) :
    iteratedDeriv n (fun y ↦ 1 / v y) x =
      (n ! : 𝕜) *
        ∑ p : n.Partition,
          (partCountMultinomial p : 𝕜) *
            ((-1 : 𝕜) ^ p.parts.card / (v x) ^ (p.parts.card + 1)) *
            ∏ i ∈ Finset.Icc 1 n,
              (iteratedDeriv i v x / (i ! : 𝕜)) ^ (p.parts.count i) := by
  simpa only [one_div] using iteratedDeriv_inv_eq_partition_sum hv hvx

/-- Compact partition-sum formula for the `n`-th iterated derivative of `y ↦ 1 / v y` at `x`
in terms of `reciprocalDerivFactor`. -/
theorem iteratedDeriv_one_div_eq_partition_sum_reciprocalDerivFactor
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {v : 𝕜 → 𝕜} {n : ℕ} {x : 𝕜}
    (hv : IteratedDifferentiableAt 𝕜 n v x) (hvx : v x ≠ 0) :
    iteratedDeriv n (fun y ↦ 1 / v y) x =
      (n ! : 𝕜) *
        ∑ p : n.Partition,
          reciprocalDerivFactor p (v x) *
            ∏ i ∈ Finset.Icc 1 n,
              ((1 : 𝕜) / ((p.parts.count i)! : 𝕜)) *
                (iteratedDeriv i v x / (i ! : 𝕜)) ^ (p.parts.count i) := by
  rw [iteratedDeriv_one_div_eq_partition_sum hv hvx]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  exact partCountMultinomial_mul_div_eq_reciprocalDerivFactor p (v x)
    (fun i ↦ (iteratedDeriv i v x / (i ! : 𝕜)) ^ (p.parts.count i))

/-- Multiset-multinomial and `reciprocalDerivFactor` formula for the `n`-th iterated
derivative of `y ↦ 1 / v y` at `x`. -/
theorem iteratedDeriv_one_div_eq_parts_multinomial_sum_reciprocalDerivFactor
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {v : 𝕜 → 𝕜} {n : ℕ} {x : 𝕜}
    (hv : IteratedDifferentiableAt 𝕜 n v x) (hvx : v x ≠ 0) :
    iteratedDeriv n (fun y ↦ 1 / v y) x =
      ∑ p : n.Partition,
        (p.parts.multinomial : 𝕜) * reciprocalDerivFactor p (v x) *
          ∏ i ∈ Finset.Icc 1 n,
            (iteratedDeriv i v x) ^ (p.parts.count i) / ((p.parts.count i)! : 𝕜) := by
  rw [iteratedDeriv_one_div_eq_partition_sum_reciprocalDerivFactor hv hvx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hn_fac :
      (n ! : 𝕜) =
        (p.parts.multinomial : 𝕜) *
          ∏ i ∈ Finset.Icc 1 n, ((i ! : 𝕜) ^ (p.parts.count i)) := by
    exact_mod_cast (parts_multinomial_mul_prod_factorial_pow p).symm
  rw [hn_fac, ← prod_factorial_pow_mul_prod_div_eq p (fun i ↦ iteratedDeriv i v x)]
  ring

/-- Normalized-ratio multiset-multinomial formula for the `n`-th iterated derivative of
`y ↦ 1 / v y` at `x`, expressing each partition term via products of
`-(iteratedDeriv i v x / v x)`. -/
theorem iteratedDeriv_one_div_eq_parts_multinomial_sum_neg_div
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {v : 𝕜 → 𝕜} {n : ℕ} {x : 𝕜}
    (hv : IteratedDifferentiableAt 𝕜 n v x) (hvx : v x ≠ 0) :
    iteratedDeriv n (fun y ↦ 1 / v y) x =
      (1 / v x) *
        ∑ p : n.Partition,
          (p.parts.multinomial : 𝕜) * (partCountMultinomial p : 𝕜) *
            ∏ i ∈ Finset.Icc 1 n,
              (-(iteratedDeriv i v x / v x)) ^ (p.parts.count i) := by
  rw [iteratedDeriv_one_div_eq_partition_sum hv hvx, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hn_fac :
      (n ! : 𝕜) =
        (p.parts.multinomial : 𝕜) *
          ∏ i ∈ Finset.Icc 1 n, ((i ! : 𝕜) ^ (p.parts.count i)) := by
    exact_mod_cast (parts_multinomial_mul_prod_factorial_pow p).symm
  have hprod := prod_factorial_pow_mul_neg_pow_div_eq p (v x) (fun i ↦ iteratedDeriv i v x)
  calc
    (n ! : 𝕜) *
        ((partCountMultinomial p : 𝕜) *
          ((-1 : 𝕜) ^ p.parts.card / (v x) ^ (p.parts.card + 1)) *
          ∏ i ∈ Finset.Icc 1 n, (iteratedDeriv i v x / (i ! : 𝕜)) ^ p.parts.count i)
      = (p.parts.multinomial : 𝕜) * (partCountMultinomial p : 𝕜) *
          ((∏ i ∈ Finset.Icc 1 n, (i ! : 𝕜) ^ p.parts.count i) *
            ((-1 : 𝕜) ^ p.parts.card / (v x) ^ (p.parts.card + 1)) *
            ∏ i ∈ Finset.Icc 1 n, (iteratedDeriv i v x / (i ! : 𝕜)) ^ p.parts.count i) := by
        rw [hn_fac]; ring
    _ = (1 / v x) *
          ((p.parts.multinomial : 𝕜) * (partCountMultinomial p : 𝕜) *
            ∏ i ∈ Finset.Icc 1 n, (-(iteratedDeriv i v x / v x)) ^ p.parts.count i) := by
        rw [hprod]; ring

/-- Pointwise `n`-th order multinomial Leibniz rule for a finite product indexed by
`Finset.Icc 1 m` under `IteratedDifferentiableAt`. -/
theorem iteratedDeriv_Icc_prod_of_iteratedDifferentiableAt
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] {m n : ℕ} {u : ℕ → 𝕜 → 𝕜} {x : 𝕜}
    (hu : ∀ i ∈ Finset.Icc 1 m, IteratedDifferentiableAt 𝕜 n (u i) x) :
    iteratedDeriv n (fun y ↦ ∏ i ∈ Finset.Icc 1 m, u i y) x =
      ∑ l ∈ (Finset.Icc 1 m).piAntidiag n,
        (Nat.multinomial (Finset.Icc 1 m) l : 𝕜) *
          ∏ i ∈ Finset.Icc 1 m, iteratedDeriv (l i) (u i) x :=
  iteratedDeriv_finset_prod_of_iteratedDifferentiableAt hu

end ReciprocalRule

/-! ### Section 4: First Derivative of a Finite Product -/

section ProductDeriv

/-- Unconditional product rule for the first derivative of `∏ i ∈ Finset.Icc 1 n, u i y` at `x`,
valid even when one or more factors vanish at `x`. -/
theorem deriv_Icc_prod_eq_sum_mul_prod_erase {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {n : ℕ} {u : ℕ → 𝕜 → 𝕜} {x : 𝕜}
    (hu : ∀ i ∈ Finset.Icc 1 n, DifferentiableAt 𝕜 (u i) x) :
    deriv (fun y ↦ ∏ i ∈ Finset.Icc 1 n, u i y) x =
      ∑ i ∈ Finset.Icc 1 n,
        deriv (u i) x * ∏ j ∈ (Finset.Icc 1 n).erase i, u j x := by
  rw [deriv_fun_finsetProd hu]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_eq_mul, mul_comm]

/-- Logarithmic-derivative sum formula for the first derivative of a finite product over `s` at
`x`, assuming every factor `u i` is differentiable and nonzero at `x`. -/
theorem deriv_finset_prod_eq_prod_mul_sum_div {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {ι : Type*} {s : Finset ι} {u : ι → 𝕜 → 𝕜} {x : 𝕜}
    (hu : ∀ i ∈ s, DifferentiableAt 𝕜 (u i) x) (hu_ne : ∀ i ∈ s, u i x ≠ 0) :
    deriv (fun y ↦ ∏ i ∈ s, u i y) x =
      (∏ i ∈ s, u i x) * ∑ i ∈ s, deriv (u i) x / u i x := by
  classical
  rw [deriv_fun_finsetProd hu, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [smul_eq_mul, ← Finset.mul_prod_erase s (fun j ↦ u j x) hi, mul_comm (u i x), mul_assoc,
    mul_div_cancel₀ _ (hu_ne i hi)]

/-- Logarithmic-derivative sum formula for the first derivative of `∏ i ∈ Finset.Icc 1 n, u i y`
at `x`, assuming every factor `u i` (`1 ≤ i ≤ n`) is differentiable and nonzero at `x`. -/
theorem deriv_Icc_prod_eq_prod_mul_sum_div {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {n : ℕ} {u : ℕ → 𝕜 → 𝕜} {x : 𝕜}
    (hu : ∀ i ∈ Finset.Icc 1 n, DifferentiableAt 𝕜 (u i) x)
    (hu_ne : ∀ i ∈ Finset.Icc 1 n, u i x ≠ 0) :
    deriv (fun y ↦ ∏ i ∈ Finset.Icc 1 n, u i y) x =
      (∏ i ∈ Finset.Icc 1 n, u i x) *
        ∑ i ∈ Finset.Icc 1 n, deriv (u i) x / u i x :=
  deriv_finset_prod_eq_prod_mul_sum_div hu hu_ne

/-- Sharpness witness for the non-vanishing hypothesis in `deriv_Icc_prod_eq_prod_mul_sum_div`:
for `n = 1` and `u _ y = y` at `x = 0`, every factor is differentiable at `0` and the derivative of
the product is `1`, whereas `(∏ i ∈ Finset.Icc 1 1, u i 0) * ∑ i ∈ Finset.Icc 1 1, ...` vanishes
because `u 1 0 = 0`. -/
theorem deriv_Icc_prod_ne_prod_mul_sum_div_at_zero :
    let u : ℕ → ℝ → ℝ := fun _ y ↦ y
    (∀ i ∈ Finset.Icc 1 1, DifferentiableAt ℝ (u i) 0) ∧
      deriv (fun y ↦ ∏ i ∈ Finset.Icc 1 1, u i y) 0 = 1 ∧
      (∏ i ∈ Finset.Icc 1 1, u i 0) * (∑ i ∈ Finset.Icc 1 1, deriv (u i) 0 / u i 0) = 0 ∧
      deriv (fun y ↦ ∏ i ∈ Finset.Icc 1 1, u i y) 0 ≠
        (∏ i ∈ Finset.Icc 1 1, u i 0) * (∑ i ∈ Finset.Icc 1 1, deriv (u i) 0 / u i 0) := by
  dsimp only
  exact ⟨fun _ _ ↦ differentiableAt_id, by simp, by simp, by simp⟩

end ProductDeriv

/-! ### Section 5: Explicit Quotient Rule and Remarks -/

section QuotientRule

/-- Explicit iterated partition-sum formula for the `n`-th iterated derivative of a quotient
`y ↦ u y / v y` at `x` over a characteristic-zero nontrivially normed field `𝕜`, assuming `u` and
`v` are `n` times differentiable at `x` and `v x ≠ 0`. -/
theorem iteratedDeriv_div_eq_partition_sum {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {u v : 𝕜 → 𝕜} {n : ℕ} {x : 𝕜}
    (hu : IteratedDifferentiableAt 𝕜 n u x) (hv : IteratedDifferentiableAt 𝕜 n v x)
    (hvx : v x ≠ 0) :
    iteratedDeriv n (fun y ↦ u y / v y) x =
      (n ! : 𝕜) *
        ∑ l ∈ Finset.range (n + 1),
          (iteratedDeriv (n - l) u x / ((n - l)! : 𝕜)) *
            ∑ p : l.Partition,
              (partCountMultinomial p : 𝕜) *
                ((-1 : 𝕜) ^ p.parts.card / (v x) ^ (p.parts.card + 1)) *
                ∏ i ∈ Finset.Icc 1 l,
                  (iteratedDeriv i v x / (i ! : 𝕜)) ^ (p.parts.count i) := by
  rw [show (fun y ↦ u y / v y) = fun y ↦ u y * (v y)⁻¹ from funext fun y ↦ div_eq_mul_inv _ _,
    iteratedDeriv_mul_of_iteratedDifferentiableAt hu (hv.inv hvx),
    ← Finset.sum_range_reflect]
  simp only [Nat.add_sub_cancel]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hle : l ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  have hsub : n - (n - l) = l := Nat.sub_sub_self hle
  rw [hsub, iteratedDeriv_inv_eq_partition_sum (hv.of_le hle) hvx]
  have hchoose :
      (n.choose (n - l) : 𝕜) * ((n - l)! : 𝕜) * (l ! : 𝕜) = (n ! : 𝕜) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le n l)
    rw [hsub] at hnat
    exact_mod_cast hnat
  have hnl_ne : ((n - l)! : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  set S : 𝕜 :=
    ∑ p : l.Partition,
      (partCountMultinomial p : 𝕜) *
        ((-1 : 𝕜) ^ p.parts.card / (v x) ^ (p.parts.card + 1)) *
        ∏ i ∈ Finset.Icc 1 l, (iteratedDeriv i v x / (i ! : 𝕜)) ^ (p.parts.count i)
  calc
    (n.choose (n - l) : 𝕜) * iteratedDeriv (n - l) u x * ((l ! : 𝕜) * S)
      = ((n.choose (n - l) : 𝕜) * ((n - l)! : 𝕜) * (l ! : 𝕜)) *
          (iteratedDeriv (n - l) u x / ((n - l)! : 𝕜)) * S := by
        field_simp [hnl_ne]
    _ = (n ! : 𝕜) * ((iteratedDeriv (n - l) u x / ((n - l)! : 𝕜)) * S) := by
        rw [hchoose, mul_assoc]

/-- Flattened `Σ l : Fin (n + 1), (l : ℕ).Partition` sum formula for the `n`-th iterated
derivative of `y ↦ u y / v y` at `x`. -/
theorem iteratedDeriv_div_eq_sigma_partition_sum {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CharZero 𝕜] {u v : 𝕜 → 𝕜} {n : ℕ} {x : 𝕜}
    (hu : IteratedDifferentiableAt 𝕜 n u x) (hv : IteratedDifferentiableAt 𝕜 n v x)
    (hvx : v x ≠ 0) :
    iteratedDeriv n (fun y ↦ u y / v y) x =
      (n ! : 𝕜) *
        ∑ pq : Σ l : Fin (n + 1), (l : ℕ).Partition,
          (iteratedDeriv (n - (pq.1 : ℕ)) u x / ((n - (pq.1 : ℕ))! : 𝕜)) *
            (partCountMultinomial pq.2 : 𝕜) *
            ((-1 : 𝕜) ^ pq.2.parts.card / (v x) ^ (pq.2.parts.card + 1)) *
            ∏ i ∈ Finset.Icc 1 (pq.1 : ℕ),
              (iteratedDeriv i v x / (i ! : 𝕜)) ^ (pq.2.parts.count i) := by
  rw [iteratedDeriv_div_eq_partition_sum hu hv hvx]
  congr 1
  rw [← sum_range_sum_partition_eq_sum_sigma n
    (fun l p ↦
      (iteratedDeriv (n - l) u x / ((n - l)! : 𝕜)) *
        (partCountMultinomial p : 𝕜) *
        ((-1 : 𝕜) ^ p.parts.card / (v x) ^ (p.parts.card + 1)) *
        ∏ i ∈ Finset.Icc 1 l, (iteratedDeriv i v x / (i ! : 𝕜)) ^ (p.parts.count i))]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ring

/-- Compact iterated `(n - l).Partition` sum formula for the `n`-th iterated derivative of
`y ↦ u y / v y` at `x` in terms of `reciprocalDerivFactor`. -/
theorem iteratedDeriv_div_eq_sub_partition_sum_reciprocalDerivFactor
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {u v : 𝕜 → 𝕜} {n : ℕ} {x : 𝕜}
    (hu : IteratedDifferentiableAt 𝕜 n u x) (hv : IteratedDifferentiableAt 𝕜 n v x)
    (hvx : v x ≠ 0) :
    iteratedDeriv n (fun y ↦ u y / v y) x =
      (n ! : 𝕜) *
        ∑ l ∈ Finset.range (n + 1),
          ∑ p : (n - l).Partition,
            reciprocalDerivFactor p (v x) *
              (iteratedDeriv l u x / (l ! : 𝕜)) *
              ∏ i ∈ Finset.Icc 1 (n - l),
                ((1 : 𝕜) / ((p.parts.count i)! : 𝕜)) *
                  (iteratedDeriv i v x / (i ! : 𝕜)) ^ (p.parts.count i) := by
  rw [show (fun y ↦ u y / v y) = fun y ↦ u y * (1 / v y) from
      funext fun y ↦ div_eq_mul_one_div _ _,
    iteratedDeriv_mul_of_iteratedDifferentiableAt hu
      (by simpa only [one_div] using hv.inv hvx),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hle : l ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  rw [iteratedDeriv_one_div_eq_partition_sum_reciprocalDerivFactor (hv.of_le (Nat.sub_le n l)) hvx]
  have hchoose : (n.choose l : 𝕜) * (l ! : 𝕜) * ((n - l)! : 𝕜) = (n ! : 𝕜) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hl_ne : (l ! : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  set Q : 𝕜 :=
    ∏ i ∈ Finset.Icc 1 (n - l),
      ((1 : 𝕜) / ((p.parts.count i)! : 𝕜)) *
        (iteratedDeriv i v x / (i ! : 𝕜)) ^ (p.parts.count i)
  calc
    (n.choose l : 𝕜) * iteratedDeriv l u x *
        (((n - l)! : 𝕜) * (reciprocalDerivFactor p (v x) * Q))
      = ((n.choose l : 𝕜) * (l ! : 𝕜) * ((n - l)! : 𝕜)) *
          (reciprocalDerivFactor p (v x) * (iteratedDeriv l u x / (l ! : 𝕜)) * Q) := by
        field_simp [hl_ne]
    _ = (n ! : 𝕜) *
          (reciprocalDerivFactor p (v x) * (iteratedDeriv l u x / (l ! : 𝕜)) * Q) := by
        rw [hchoose]

/-- Flattened `Σ l : Fin (n + 1), (l : ℕ).Partition` sum formula for the `n`-th iterated
derivative of `y ↦ u y / v y` at `x` in terms of `reciprocalDerivFactor`. -/
theorem iteratedDeriv_div_eq_sigma_partition_sum_reciprocalDerivFactor
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {u v : 𝕜 → 𝕜} {n : ℕ} {x : 𝕜}
    (hu : IteratedDifferentiableAt 𝕜 n u x) (hv : IteratedDifferentiableAt 𝕜 n v x)
    (hvx : v x ≠ 0) :
    iteratedDeriv n (fun y ↦ u y / v y) x =
      (n ! : 𝕜) *
        ∑ pq : Σ l : Fin (n + 1), (l : ℕ).Partition,
          reciprocalDerivFactor pq.2 (v x) *
            (iteratedDeriv (n - (pq.1 : ℕ)) u x / ((n - (pq.1 : ℕ))! : 𝕜)) *
            ∏ i ∈ Finset.Icc 1 (pq.1 : ℕ),
              ((1 : 𝕜) / ((pq.2.parts.count i)! : 𝕜)) *
                (iteratedDeriv i v x / (i ! : 𝕜)) ^ (pq.2.parts.count i) := by
  rw [iteratedDeriv_div_eq_sigma_partition_sum hu hv hvx]
  congr 1
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  have hterm := partCountMultinomial_mul_div_eq_reciprocalDerivFactor pq.2 (v x)
    (fun i ↦ (iteratedDeriv i v x / (i ! : 𝕜)) ^ (pq.2.parts.count i))
  linear_combination
    (iteratedDeriv (n - (pq.1 : ℕ)) u x / ((n - (pq.1 : ℕ))! : 𝕜)) * hterm

/-- Flattened partition-sum formula for the `n`-th iterated derivative of `y ↦ u y / v y` at `x`
using `reciprocalDerivFactor` and the extended multiset multinomial
`((n - pq.1) ::ₘ pq.2.parts).multinomial`. -/
theorem iteratedDeriv_div_eq_sigma_cons_multinomial_reciprocalDerivFactor
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {u v : 𝕜 → 𝕜} {n : ℕ} {x : 𝕜}
    (hu : IteratedDifferentiableAt 𝕜 n u x) (hv : IteratedDifferentiableAt 𝕜 n v x)
    (hvx : v x ≠ 0) :
    iteratedDeriv n (fun y ↦ u y / v y) x =
      ∑ pq : Σ l : Fin (n + 1), (l : ℕ).Partition,
        reciprocalDerivFactor pq.2 (v x) *
          (((n - (pq.1 : ℕ)) ::ₘ pq.2.parts).multinomial : 𝕜) *
          iteratedDeriv (n - (pq.1 : ℕ)) u x *
          ∏ i ∈ Finset.Icc 1 (pq.1 : ℕ),
            (iteratedDeriv i v x) ^ (pq.2.parts.count i) / ((pq.2.parts.count i)! : 𝕜) := by
  rw [iteratedDeriv_div_eq_sigma_partition_sum_reciprocalDerivFactor hu hv hvx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  have hle : (pq.1 : ℕ) ≤ n := Nat.le_of_lt_succ pq.1.isLt
  have hn_fac :
      (n ! : 𝕜) =
        (((n - (pq.1 : ℕ)) ::ₘ pq.2.parts).multinomial : 𝕜) * ((n - (pq.1 : ℕ))! : 𝕜) *
          ∏ i ∈ Finset.Icc 1 (pq.1 : ℕ), ((i ! : 𝕜) ^ (pq.2.parts.count i)) := by
    exact_mod_cast (cons_sub_multinomial_mul_factorial_mul_prod hle pq.2).symm
  have hnl_ne : ((n - (pq.1 : ℕ))! : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcancel_u :
      ((n - (pq.1 : ℕ))! : 𝕜) * (iteratedDeriv (n - (pq.1 : ℕ)) u x / ((n - (pq.1 : ℕ))! : 𝕜)) =
        iteratedDeriv (n - (pq.1 : ℕ)) u x :=
    mul_div_cancel₀ _ hnl_ne
  have hprod := prod_factorial_pow_mul_prod_div_eq pq.2 (fun i ↦ iteratedDeriv i v x)
  calc
    (n ! : 𝕜) *
        (reciprocalDerivFactor pq.2 (v x) *
          (iteratedDeriv (n - (pq.1 : ℕ)) u x / ((n - (pq.1 : ℕ))! : 𝕜)) *
          ∏ i ∈ Finset.Icc 1 (pq.1 : ℕ),
            1 / ((pq.2.parts.count i)! : 𝕜) *
              (iteratedDeriv i v x / (i ! : 𝕜)) ^ pq.2.parts.count i)
      = reciprocalDerivFactor pq.2 (v x) *
          (((n - (pq.1 : ℕ)) ::ₘ pq.2.parts).multinomial : 𝕜) *
          (((n - (pq.1 : ℕ))! : 𝕜) *
            (iteratedDeriv (n - (pq.1 : ℕ)) u x / ((n - (pq.1 : ℕ))! : 𝕜))) *
          ((∏ i ∈ Finset.Icc 1 (pq.1 : ℕ), (i ! : 𝕜) ^ pq.2.parts.count i) *
            ∏ i ∈ Finset.Icc 1 (pq.1 : ℕ),
              1 / ((pq.2.parts.count i)! : 𝕜) *
                (iteratedDeriv i v x / (i ! : 𝕜)) ^ pq.2.parts.count i) := by
        rw [hn_fac]; ring
    _ = reciprocalDerivFactor pq.2 (v x) *
          (((n - (pq.1 : ℕ)) ::ₘ pq.2.parts).multinomial : 𝕜) *
          iteratedDeriv (n - (pq.1 : ℕ)) u x *
          ∏ i ∈ Finset.Icc 1 (pq.1 : ℕ),
            iteratedDeriv i v x ^ pq.2.parts.count i / ((pq.2.parts.count i)! : 𝕜) := by
        rw [hcancel_u, hprod]

/-- Flattened partition-sum formula for the `n`-th iterated derivative of `y ↦ u y / v y` at `x`
using the extended multiset multinomial `((n - pq.1) ::ₘ pq.2.parts).multinomial`,
`partCountMultinomial pq.2`, and normalized negative-ratio powers. -/
theorem iteratedDeriv_div_eq_sigma_cons_multinomial_neg_div
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {u v : 𝕜 → 𝕜} {n : ℕ} {x : 𝕜}
    (hu : IteratedDifferentiableAt 𝕜 n u x) (hv : IteratedDifferentiableAt 𝕜 n v x)
    (hvx : v x ≠ 0) :
    iteratedDeriv n (fun y ↦ u y / v y) x =
      ∑ pq : Σ l : Fin (n + 1), (l : ℕ).Partition,
        (((n - (pq.1 : ℕ)) ::ₘ pq.2.parts).multinomial : 𝕜) *
          (partCountMultinomial pq.2 : 𝕜) *
          (iteratedDeriv (n - (pq.1 : ℕ)) u x / v x) *
          ∏ i ∈ Finset.Icc 1 (pq.1 : ℕ),
            (-(iteratedDeriv i v x / v x)) ^ (pq.2.parts.count i) := by
  rw [iteratedDeriv_div_eq_sigma_partition_sum hu hv hvx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  have hle : (pq.1 : ℕ) ≤ n := Nat.le_of_lt_succ pq.1.isLt
  have hn_fac :
      (n ! : 𝕜) =
        (((n - (pq.1 : ℕ)) ::ₘ pq.2.parts).multinomial : 𝕜) * ((n - (pq.1 : ℕ))! : 𝕜) *
          ∏ i ∈ Finset.Icc 1 (pq.1 : ℕ), ((i ! : 𝕜) ^ (pq.2.parts.count i)) := by
    exact_mod_cast (cons_sub_multinomial_mul_factorial_mul_prod hle pq.2).symm
  have hnl_ne : ((n - (pq.1 : ℕ))! : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcancel_u :
      ((n - (pq.1 : ℕ))! : 𝕜) * (iteratedDeriv (n - (pq.1 : ℕ)) u x / ((n - (pq.1 : ℕ))! : 𝕜)) =
        iteratedDeriv (n - (pq.1 : ℕ)) u x :=
    mul_div_cancel₀ _ hnl_ne
  have hprod := prod_factorial_pow_mul_neg_pow_div_eq pq.2 (v x) (fun i ↦ iteratedDeriv i v x)
  calc
    (n ! : 𝕜) *
        (iteratedDeriv (n - (pq.1 : ℕ)) u x / ((n - (pq.1 : ℕ))! : 𝕜) *
          (partCountMultinomial pq.2 : 𝕜) *
          ((-1 : 𝕜) ^ pq.2.parts.card / (v x) ^ (pq.2.parts.card + 1)) *
          ∏ i ∈ Finset.Icc 1 (pq.1 : ℕ),
            (iteratedDeriv i v x / (i ! : 𝕜)) ^ pq.2.parts.count i)
      = (((n - (pq.1 : ℕ)) ::ₘ pq.2.parts).multinomial : 𝕜) *
          (partCountMultinomial pq.2 : 𝕜) *
          (((n - (pq.1 : ℕ))! : 𝕜) *
            (iteratedDeriv (n - (pq.1 : ℕ)) u x / ((n - (pq.1 : ℕ))! : 𝕜))) *
          ((∏ i ∈ Finset.Icc 1 (pq.1 : ℕ), (i ! : 𝕜) ^ pq.2.parts.count i) *
            ((-1 : 𝕜) ^ pq.2.parts.card / (v x) ^ (pq.2.parts.card + 1)) *
            ∏ i ∈ Finset.Icc 1 (pq.1 : ℕ),
              (iteratedDeriv i v x / (i ! : 𝕜)) ^ pq.2.parts.count i) := by
        rw [hn_fac]; ring
    _ = (((n - (pq.1 : ℕ)) ::ₘ pq.2.parts).multinomial : 𝕜) *
          (partCountMultinomial pq.2 : 𝕜) *
          (iteratedDeriv (n - (pq.1 : ℕ)) u x / v x) *
          ∏ i ∈ Finset.Icc 1 (pq.1 : ℕ),
            (-(iteratedDeriv i v x / v x)) ^ pq.2.parts.count i := by
        rw [hcancel_u, hprod]; ring

end QuotientRule

/-! ### Section 6: Intended-Domain Non-Vacuity and Regularity-Sharpness Witnesses -/

section Witnesses

private lemma deriv_sqMulSinInv_zero : deriv Real.sqMulSinInv 0 = 0 := by
  refine HasDerivAt.deriv ?_
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hlim : Tendsto (fun t : ℝ ↦ t * Real.sin (1 / t)) (𝓝 0) (𝓝 0) := by
    refine squeeze_zero_norm (fun t ↦ ?_) (by simpa using continuous_abs.tendsto (0 : ℝ))
    calc
      ‖t * Real.sin (1 / t)‖ = |t| * |Real.sin (1 / t)| := by rw [Real.norm_eq_abs, abs_mul]
      _ ≤ |t| * 1 := by gcongr; exact Real.abs_sin_le_one (1 / t)
      _ = |t| := mul_one |t|
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht
  simp only [Real.sqMulSinInv_apply, zero_add, zero_pow two_ne_zero, zero_mul, sub_zero,
    smul_eq_mul]
  field_simp [ht0]

/-- Non-`C^1` intended-domain witness at `n = 1`, `x = 0`: for `u(y) = 1 + y` and
`v(y) = 2 + Real.sqMulSinInv y`, all hypotheses of `iteratedDeriv_div_eq_partition_sum` hold
while `¬ ContDiffAt ℝ 1 v 0`, and the first derivative evaluates via the partition sum to
`1 / 2`. -/
theorem iteratedDeriv_div_one_add_div_two_add_sqMulSinInv_zero :
    let u : ℝ → ℝ := fun y ↦ 1 + y
    let v : ℝ → ℝ := fun y ↦ 2 + Real.sqMulSinInv y
    IteratedDifferentiableAt ℝ 1 u 0 ∧
      IteratedDifferentiableAt ℝ 1 v 0 ∧
      v 0 ≠ 0 ∧
      ¬ ContDiffAt ℝ 1 v 0 ∧
      iteratedDeriv 1 (fun y ↦ u y / v y) 0 = 1 / 2 := by
  dsimp only
  set u : ℝ → ℝ := fun y ↦ 1 + y
  set v : ℝ → ℝ := fun y ↦ 2 + Real.sqMulSinInv y
  have hu : IteratedDifferentiableAt ℝ 1 u 0 :=
    (iteratedDifferentiableAt_const (1 : ℝ)).add iteratedDifferentiableAt_id
  have hv : IteratedDifferentiableAt ℝ 1 v 0 :=
    (iteratedDifferentiableAt_const (2 : ℝ)).add Real.iteratedDifferentiableAt_one_sqMulSinInv_zero
  have hv0_eq : v 0 = 2 := by simp [v]
  have hv0 : v 0 ≠ 0 := by rw [hv0_eq]; norm_num
  have hnot_cd : ¬ ContDiffAt ℝ 1 v 0 := by
    intro hcd
    have hsub : ContDiffAt ℝ 1 (fun y ↦ v y - 2) 0 := hcd.sub contDiffAt_const
    have heq : (fun y ↦ v y - 2) = Real.sqMulSinInv := by
      funext y
      dsimp only [v]
      ring
    rw [heq] at hsub
    exact Real.not_contDiffAt_one_sqMulSinInv_zero hsub
  refine ⟨hu, hv, hv0, hnot_cd, ?_⟩
  rw [iteratedDeriv_div_eq_partition_sum hu hv hv0]
  have hu1 : iteratedDeriv 1 u 0 = 1 := by
    rw [iteratedDeriv_one]
    dsimp only [u]
    rw [deriv_const_add, deriv_id'']
  have hv1 : iteratedDeriv 1 v 0 = 0 := by
    rw [iteratedDeriv_one]
    dsimp only [v]
    rw [deriv_const_add, deriv_sqMulSinInv_zero]
  have huniv1 : (Finset.univ : Finset (1 : ℕ).Partition) = {Nat.Partition.indiscrete 1} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    refine ⟨Finset.mem_univ _, fun p _ ↦ ?_⟩
    apply (equivMultiplicityTuple 1).injective
    ext i
    obtain rfl : i = 0 := Fin.eq_zero i
    have hp := (equivMultiplicityTuple 1 p).2
    have hi := (equivMultiplicityTuple 1 (Nat.Partition.indiscrete 1)).2
    rw [Fin.sum_univ_one] at hp hi
    change (equivMultiplicityTuple 1 p).1 0 =
      (equivMultiplicityTuple 1 (Nat.Partition.indiscrete 1)).1 0
    omega
  rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  simp only [tsub_self, Nat.sub_zero, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one,
    iteratedDeriv_zero]
  rw [Fintype.sum_unique (ι := (0 : ℕ).Partition), huniv1, Finset.sum_singleton]
  have hIcc1 : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
  have hc1 : (Nat.Partition.indiscrete 1).parts.count 1 = 1 := by
    have h := sum_Icc_mul_count (Nat.Partition.indiscrete 1)
    rw [hIcc1, Finset.sum_singleton, one_mul] at h
    exact h
  have hcard0 : (default : (0 : ℕ).Partition).parts.card = 0 := by simp
  simp only [partCountMultinomial_zero, partCountMultinomial_one,
    Nat.cast_one, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), hIcc1, Finset.prod_empty,
    Finset.prod_singleton, Nat.factorial_one, div_one, hv1, hc1, pow_one, mul_zero, hu1, hv0_eq,
    hcard0]
  norm_num

/-- Higher-order intended-domain witness at `n = 3`, `x = 1`: for `u(y) = y ^ 2` and
`v(y) = 1 + y`, all hypotheses of `iteratedDeriv_div_eq_partition_sum` hold and the third
derivative evaluates to `-3 / 8`. -/
theorem iteratedDeriv_three_sq_div_one_add_one :
    let u : ℝ → ℝ := fun y ↦ y ^ 2
    let v : ℝ → ℝ := fun y ↦ 1 + y
    IteratedDifferentiableAt ℝ 3 u 1 ∧
      IteratedDifferentiableAt ℝ 3 v 1 ∧
      v 1 ≠ 0 ∧
      iteratedDeriv 3 (fun y ↦ u y / v y) 1 = -3 / 8 := by
  dsimp only
  set u : ℝ → ℝ := fun y ↦ y ^ 2
  set v : ℝ → ℝ := fun y ↦ 1 + y
  have hu : IteratedDifferentiableAt ℝ 3 u 1 := iteratedDifferentiableAt_id.pow 2
  have hv : IteratedDifferentiableAt ℝ 3 v 1 :=
    (iteratedDifferentiableAt_const (1 : ℝ)).add iteratedDifferentiableAt_id
  have hv1 : v 1 ≠ 0 := by dsimp [v]; norm_num
  refine ⟨hu, hv, hv1, ?_⟩
  have hev : (fun y : ℝ ↦ u y / v y) =ᶠ[𝓝 (1 : ℝ)] fun y ↦ (y - 1) + (1 + y)⁻¹ := by
    filter_upwards [eventually_ne_nhds (show (1 : ℝ) ≠ -1 by norm_num)] with y hy
    have hy1 : (1 : ℝ) + y ≠ 0 := fun h ↦ hy (by linarith)
    dsimp only [u, v]
    field_simp [hy1]
    ring
  have hlin_diff : IteratedDifferentiableAt ℝ 3 (fun y : ℝ ↦ y - 1) 1 :=
    iteratedDifferentiableAt_id.sub (iteratedDifferentiableAt_const (1 : ℝ))
  have hinv_diff : IteratedDifferentiableAt ℝ 3 (fun y : ℝ ↦ (1 + y)⁻¹) 1 := hv.inv hv1
  have hlin3 : iteratedDeriv 3 (fun y : ℝ ↦ y - 1) 1 = 0 := by
    rw [iteratedDeriv_sub_of_iteratedDifferentiableAt iteratedDifferentiableAt_id
      (iteratedDifferentiableAt_const (1 : ℝ))]
    have hid3 : iteratedDeriv 3 (fun y : ℝ ↦ y) 1 = 0 := by
      rw [iteratedDeriv_succ', deriv_id'', iteratedDeriv_const]
      simp
    have hc3 : iteratedDeriv 3 (fun _ : ℝ ↦ (1 : ℝ)) 1 = 0 := by
      rw [iteratedDeriv_const]
      simp
    rw [hid3, hc3, sub_zero]
  rw [hev.iteratedDeriv_eq 3,
    iteratedDeriv_add_of_iteratedDifferentiableAt hlin_diff hinv_diff, hlin3, zero_add,
    iteratedDeriv_inv_const_add (1 : ℝ) (by norm_num : (1 : ℝ) + 1 ≠ 0) 3]
  norm_num

end Witnesses

end Papers.arxiv_2104_07024
