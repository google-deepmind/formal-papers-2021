module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Muriel, M. C. Nucci, "Generalized
   symmetries, first integrals, and exact solutions of chains of differential equations",
   arXiv:2104.04800 (v2), https://arxiv.org/abs/2104.04800, DOI:
   https://doi.org/10.46298/ocnmp.7360. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_04800.RiccatiChain

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Riccati Chain: Complete First Integrals, Remark 2, and General Solutions

Formalizes Section 5.2–5.3 (Corollary 1,
Equations (49)–(53), Remark 2, and Table 2)
of C. Muriel and M. C. Nucci, *Generalized symmetries, first integrals, and exact
solutions of chains of differential equations* (`arXiv:2104.04800v2`):

1. **Corollary 1 (Eq. (49)–(50))**:
   the `(n + 1)`-st first integral `I_{(n;n+1)} = H^R_{n,n+1} / R_{n-1}` satisfying
   `A_n(I_{(n;n+1)}) = 0`, trajectory constancy on `{R_{n-1} ≠ 0}`, exact `n × n` Jacobian
   determinant `det(\bar{\mathcal{M}}_R) = R_{-1} / (R_{n-1})^{n+1} = (1 / k) / (R_{n-1})^{n+1} ≠ 0`
   (valid globally on `{R_{n-1} ≠ 0}` without `u_0 ≠ 0`), full `n × (n + 1)` Jacobian row
   independence, and non-vacuity witness `corollary1_witness`.
2. **Remark 2**:
   `∂_t` recursion `∂_t I_{(n;i)} = I_{(n;i-1)}` (`partialT_riccatiFirstIntegral`,
   `iterPartialT_riccatiFirstIntegral`) and explicit formulas for `ρ_{4,5}, ..., ρ_{4,1}` and
   `I_{(4,5)}, I_{(4,4)}, I_{(4,3)}, I_{(4,2)}` of the fourth-order Riccati equation `R_4 = 0`.
3. **General solutions (Eq. (53) and Table 2)**:
   explicit rational solutions of `R_1 = 0, ..., R_4 = 0` on any open set with nonzero denominator
   (with corrected `n = 3, 4` coefficients).
-/

public section

namespace Papers.arxiv_2104_04800

open Finset Matrix Real

/-- Extended basis of `n` first integrals `I_{(n;i)} = H^R_{n,i} / R_{n-1}` (`2 ≤ i ≤ n + 1`)
for the `n`-th order Riccati equation `R_n = 0` (Eq. (49)). -/
@[nolint defsWithUnderscore]
noncomputable def riccatiFirstIntegral (k : ℝ) (n i : ℕ) (p : JetPoint) : ℝ :=
  riccatiSymPolyH k n i p / riccatiPoly k (n - 1) p

/-- Compatibility of `riccatiFirstIntegral` with `firstIntegral` (`m = 1`) for `1 ≤ i ≤ n`. -/
theorem riccatiFirstIntegral_eq_firstIntegral (k : ℝ) {n i : ℕ} (_hn : 1 ≤ n) (hin : i ≤ n)
    (p : JetPoint) :
    riccatiFirstIntegral k n i p = firstIntegral k 1 n i p := by
  rw [riccatiFirstIntegral, riccatiSymPolyH_eq_symPolyH k hin p,
    firstIntegral_eq_div_chainPoly k 1 n i p]
  rfl

private lemma riccatiPoly_diffAt_coords (k : ℝ) (q : ℕ) (p : JetPoint) :
    DifferentiableAt ℝ (fun s ↦ riccatiPoly k q (s, p.2)) p.1 ∧
      ∀ r : ℕ, DifferentiableAt ℝ (fun x ↦ riccatiPoly k q (p.1, Function.update p.2 r x))
        (p.2 r) := by
  simpa only [riccatiPoly_def, Nat.cast_one] using chainPoly_nat_differentiableAt_coords k 1 q p

private lemma partialU_riccatiPoly_self (k : ℝ) (n : ℕ) (p : JetPoint) :
    partialU n (riccatiPoly k n) p = 1 := by
  have hfn : riccatiPoly k n = chainPoly k ((1 : ℕ) : ℝ) n :=
    funext fun q ↦ by rw [riccatiPoly_def, Nat.cast_one]
  rw [hfn]
  exact partialU_chainPoly_nat_self k 1 n p

private lemma riccatiSymPolyH_top_diffAt (k : ℝ) (n : ℕ) (q : JetPoint) :
    DifferentiableAt ℝ (fun s ↦ riccatiSymPolyH k n (n + 1) (s, q.2)) q.1 ∧
      ∀ r : ℕ, DifferentiableAt ℝ
        (fun x ↦ riccatiSymPolyH k n (n + 1) (q.1, Function.update q.2 r x)) (q.2 r) := by
  have hfun : riccatiSymPolyH k n (n + 1) =
      fun r ↦ (∑ j ∈ Icc 1 n,
        ((-1 : ℝ) ^ (j + 1) / ((n + 1 - j).factorial : ℝ)) * (jetT r) ^ (n + 1 - j) *
          riccatiPoly k (n - j) r) + (-1 : ℝ) ^ (n + 2) * (1 / k) := by
    ext r; simp only [riccatiSymPolyH_top_eq, riccatiMinusOne_def]
  rw [hfun]
  simp only [jetT_def]
  refine ⟨?_, fun r ↦ ?_⟩
  · refine (DifferentiableAt.fun_sum fun j _ ↦ ?_).add_const _
    exact (((hasDerivAt_pow (n + 1 - j) q.1).differentiableAt).const_mul _).mul
      (riccatiPoly_diffAt_coords k (n - j) q).1
  · refine (DifferentiableAt.fun_sum fun j _ ↦ ?_).add_const _
    exact ((riccatiPoly_diffAt_coords k (n - j) q).2 r).const_mul _

private lemma restrictedTotalDeriv_riccatiSymPolyH_top_global {k : ℝ} (hk : k ≠ 0) {n : ℕ}
    (hn : 1 ≤ n) (p : JetPoint) :
    restrictedTotalDeriv k 1 n (riccatiSymPolyH k n (n + 1)) p =
      -k * jetU 0 p * riccatiSymPolyH k n (n + 1) p := by
  let q := restrictJet k 1 n p
  have hq_agree : ∀ j ≤ n - 1, q.2 j = p.2 j := fun j hj ↦
    Function.update_of_ne (by omega) _ p.2
  have hpt :
      partialT (riccatiSymPolyH k n (n + 1)) q =
      ∑ j ∈ Icc 1 n,
        ((-1 : ℝ) ^ (j + 1) / ((n - j).factorial : ℝ)) * (jetT p) ^ (n - j) *
          chainPoly k 1 (n - j) p := by
    rw [partialT_riccatiSymPolyH k n (by omega : 1 < n + 1) q, riccatiSymPolyH_def]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    have hjn : j ≤ n := (mem_Icc.mp hj).2
    have hPq : chainPoly k 1 (n - j) q = chainPoly k 1 (n - j) p :=
      hasJetOrder_chainPoly k 1 (n - j) p.1 _ _ fun r hr ↦ hq_agree r (by omega)
    simp only [Nat.add_sub_cancel, hjn, ↓reduceIte, riccatiPoly_def, hPq]
    rfl
  have hpu :
      ∑ r ∈ range (n - 1 + 1), q.2 (r + 1) * partialU r (riccatiSymPolyH k n (n + 1)) q =
      ∑ j ∈ Icc 1 n,
        ((-1 : ℝ) ^ (j + 1) / ((n + 1 - j).factorial : ℝ)) * (jetT p) ^ (n + 1 - j) *
          restrictedTotalDeriv k 1 n (chainPoly k 1 (n - j)) p := by
    have hterm_r : ∀ r ∈ range (n - 1 + 1),
        q.2 (r + 1) * partialU r (riccatiSymPolyH k n (n + 1)) q =
        ∑ j ∈ Icc 1 n,
          ((-1 : ℝ) ^ (j + 1) / ((n + 1 - j).factorial : ℝ)) * q.1 ^ (n + 1 - j) *
            (q.2 (r + 1) * partialU r (chainPoly k 1 (n - j)) q) := by
      intro r _
      have hfun : (fun x ↦ riccatiSymPolyH k n (n + 1) (q.1, Function.update q.2 r x)) =
          fun x ↦ (∑ j ∈ Icc 1 n,
            ((-1 : ℝ) ^ (j + 1) / ((n + 1 - j).factorial : ℝ)) * q.1 ^ (n + 1 - j) *
              chainPoly k 1 (n - j) (q.1, Function.update q.2 r x)) +
            (-1 : ℝ) ^ (n + 2) * (1 / k) := by
        ext x
        simp only [riccatiSymPolyH_top_eq, riccatiMinusOne_def, riccatiPoly_def, jetT_mk]
      have hdiff_j : ∀ j : ℕ,
          DifferentiableAt ℝ
            (fun x ↦ chainPoly k 1 (n - j) (q.1, Function.update q.2 r x)) (q.2 r) :=
        fun j ↦ (riccatiPoly_diffAt_coords k (n - j) q).2 r
      rw [partialU_def, hfun, deriv_add_const,
        deriv_fun_sum fun j _ ↦ (hdiff_j j).const_mul _, mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [deriv_const_mul _ (hdiff_j j), ← partialU_def]
      ring
    rw [sum_congr rfl hterm_r, sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← mul_sum]
    congr 1
    simp only [restrictedTotalDeriv_def, totalDeriv_def, partialT_chainPoly, zero_add]
    rfl
  rw [restrictedTotalDeriv_def, totalDeriv_def]
  change partialT (riccatiSymPolyH k n (n + 1)) q +
    ∑ r ∈ range (n - 1 + 1), q.2 (r + 1) * partialU r (riccatiSymPolyH k n (n + 1)) q = _
  rw [hpt, hpu]
  have hsplit1 : Icc 1 n = insert 1 (Icc 2 n) := by
    ext j; simp only [mem_Icc, mem_insert]; omega
  rw [hsplit1, sum_insert (by simp)]
  have h1_term :
      ((-1 : ℝ) ^ (1 + 1) / ((n + 1 - 1).factorial : ℝ)) * (jetT p) ^ (n + 1 - 1) *
        restrictedTotalDeriv k 1 n (chainPoly k 1 (n - 1)) p =
      (-k * jetU 0 p) *
        (((-1 : ℝ) ^ (1 + 1) / ((n + 1 - 1).factorial : ℝ)) * (jetT p) ^ (n + 1 - 1) *
          chainPoly k 1 (n - 1) p) := by
    have hpred := restrictedTotalDeriv_chainPoly_nat_pred k 1 hn p
    rw [Nat.cast_one, Real.rpow_one] at hpred
    rw [hpred]
    ring
  have hrest_sum :
      ∑ j ∈ Icc 2 n,
        ((-1 : ℝ) ^ (j + 1) / ((n + 1 - j).factorial : ℝ)) * (jetT p) ^ (n + 1 - j) *
          restrictedTotalDeriv k 1 n (chainPoly k 1 (n - j)) p =
      ∑ j ∈ Icc 2 n,
        (((-1 : ℝ) ^ (j + 1) / ((n + 1 - j).factorial : ℝ)) * (jetT p) ^ (n + 1 - j) *
            chainPoly k 1 (n - j + 1) p +
          (-k * jetU 0 p) *
            (((-1 : ℝ) ^ (j + 1) / ((n + 1 - j).factorial : ℝ)) * (jetT p) ^ (n + 1 - j) *
              chainPoly k 1 (n - j) p)) := by
    refine sum_congr rfl fun j hj ↦ ?_
    have hj2 : 2 ≤ j := (mem_Icc.mp hj).1
    have hjn : j ≤ n := (mem_Icc.mp hj).2
    let l := n - j + 1
    have hrec := restrictedTotalDeriv_chainPoly_lt k 1 (by omega : 1 ≤ l) (by omega : l ≤ n - 1) p
    rw [show l - 1 = n - j by omega, Real.rpow_one] at hrec
    rw [hrec]
    dsimp only [l]
    ring
  conv_lhs => arg 2; rw [sum_insert (by simp)]
  rw [h1_term, hrest_sum, sum_add_distrib]
  have hcancel :
      ∑ j ∈ Icc 2 n,
        ((-1 : ℝ) ^ (j + 1) / ((n + 1 - j).factorial : ℝ)) * (jetT p) ^ (n + 1 - j) *
          chainPoly k 1 (n - j + 1) p =
      -(∑ r ∈ Icc 1 (n - 1),
        ((-1 : ℝ) ^ (r + 1) / ((n - r).factorial : ℝ)) * (jetT p) ^ (n - r) *
          chainPoly k 1 (n - r) p) := by
    rw [← sum_neg_distrib]
    refine sum_bij (fun j _ ↦ j - 1)
      (fun j hj ↦ by simp only [mem_Icc] at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [mem_Icc] at hj₁ hj₂; omega)
      (fun r hr ↦ ⟨r + 1, by simp only [mem_Icc] at hr ⊢; omega, by omega⟩)
      fun j hj ↦ ?_
    have hj2 : 2 ≤ j := (mem_Icc.mp hj).1
    have hjn : j ≤ n := (mem_Icc.mp hj).2
    have h_exp : (-1 : ℝ) ^ (j + 1) = -((-1 : ℝ) ^ ((j - 1) + 1)) := by
      rw [show j + 1 = ((j - 1) + 1) + 1 by omega, pow_succ]; ring
    rw [h_exp, show n + 1 - j = n - (j - 1) by omega, show n - j + 1 = n - (j - 1) by omega]
    ring
  have htop_cancel :
      ((-1 : ℝ) ^ (n + 1) / ((n - n).factorial : ℝ)) * (jetT p) ^ (n - n) *
          chainPoly k 1 (n - n) p =
        (-k * jetU 0 p) * ((-1 : ℝ) ^ (n + 2) * riccatiMinusOne k p) := by
    rw [riccatiMinusOne_def]
    have hexp : (-1 : ℝ) ^ (n + 2) = -((-1 : ℝ) ^ (n + 1)) := by rw [pow_succ]; ring
    simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one,
      chainPoly_zero, hexp]
    field_simp [hk]
  have hsplit_top : Icc 1 n = insert n (Icc 1 (n - 1)) := by
    ext r; simp only [mem_Icc, mem_insert]; omega
  have h1 :
      ∑ j ∈ Icc 1 n,
        ((-1 : ℝ) ^ (j + 1) / ((n - j).factorial : ℝ)) * (jetT p) ^ (n - j) *
          chainPoly k 1 (n - j) p =
      (-1 : ℝ) ^ (1 + 1) / ((n - 1).factorial : ℝ) * (jetT p) ^ (n - 1) *
          chainPoly k 1 (n - 1) p +
        ∑ x ∈ Icc 2 n,
          (-1 : ℝ) ^ (x + 1) / ((n - x).factorial : ℝ) * (jetT p) ^ (n - x) *
            chainPoly k 1 (n - x) p := by
    rw [hsplit1, sum_insert (by simp)]
  have h2 :
      ∑ j ∈ Icc 1 n,
        ((-1 : ℝ) ^ (j + 1) / ((n - j).factorial : ℝ)) * (jetT p) ^ (n - j) *
          chainPoly k 1 (n - j) p =
      (-1 : ℝ) ^ (n + 1) / ((n - n).factorial : ℝ) * (jetT p) ^ (n - n) *
          chainPoly k 1 (n - n) p +
        ∑ r ∈ Icc 1 (n - 1),
          (-1 : ℝ) ^ (r + 1) / ((n - r).factorial : ℝ) * (jetT p) ^ (n - r) *
            chainPoly k 1 (n - r) p := by
    rw [hsplit_top, sum_insert (by simp only [mem_Icc]; omega)]
  rw [hcancel, h1.symm.trans h2, riccatiSymPolyH_top_eq]
  simp only [riccatiPoly_def, riccatiMinusOne_def]
  rw [hsplit1, sum_insert (by simp)]
  rw [riccatiMinusOne_def] at htop_cancel
  simp_rw [← mul_sum]
  linear_combination htop_cancel

/-- **Corollary 1 (Eq. (49))**:
`A_n(I_{(n;n+1)}) = 0` on `{R_{n-1} ≠ 0}` for `k ≠ 0` and `n ≥ 1` (no `u_0` condition needed). -/
theorem restrictedTotalDeriv_riccatiExtraFirstIntegral {k : ℝ} (hk : k ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {p : JetPoint} (hRn1 : riccatiPoly k (n - 1) p ≠ 0) :
    restrictedTotalDeriv k 1 n (riccatiFirstIntegral k n (n + 1)) p = 0 := by
  let q := restrictJet k 1 n p
  have hq_agree : ∀ r ≤ n - 1, q.2 r = p.2 r := fun r hr ↦
    Function.update_of_ne (by omega) _ p.2
  have hHq : riccatiSymPolyH k n (n + 1) q = riccatiSymPolyH k n (n + 1) p :=
    hasJetOrder_riccatiSymPolyH k hn (le_refl _) p.1 _ _ hq_agree
  have hRq : riccatiPoly k (n - 1) q = riccatiPoly k (n - 1) p :=
    hasJetOrder_chainPoly k 1 (n - 1) p.1 _ _ hq_agree
  have hRq_ne : riccatiPoly k (n - 1) q ≠ 0 := by rwa [hRq]
  have hH_diff := riccatiSymPolyH_top_diffAt k n q
  have hR_diff := riccatiPoly_diffAt_coords k (n - 1) q
  simp only [restrictedTotalDeriv_def, riccatiFirstIntegral,
    totalDeriv_def, partialT_def, partialU_def]
  have hdt := (hH_diff.1.hasDerivAt.div hR_diff.1.hasDerivAt hRq_ne).deriv
  change deriv ((fun s ↦ riccatiSymPolyH k n (n + 1) (s, q.2)) /
      (fun s ↦ riccatiPoly k (n - 1) (s, q.2))) q.1 + _ = 0
  rw [hdt]
  have hpu : ∀ r ∈ range (n - 1 + 1),
      q.2 (r + 1) *
        deriv (fun x ↦ riccatiSymPolyH k n (n + 1) (q.1, Function.update q.2 r x) /
          riccatiPoly k (n - 1) (q.1, Function.update q.2 r x)) (q.2 r) =
      ((q.2 (r + 1) *
          deriv (fun x ↦ riccatiSymPolyH k n (n + 1) (q.1, Function.update q.2 r x)) (q.2 r)) *
          riccatiPoly k (n - 1) q -
        riccatiSymPolyH k n (n + 1) q *
          (q.2 (r + 1) *
            deriv (fun x ↦ riccatiPoly k (n - 1) (q.1, Function.update q.2 r x)) (q.2 r))) /
        (riccatiPoly k (n - 1) q) ^ 2 := by
    intro r _
    have h0 : riccatiPoly k (n - 1) (q.1, Function.update q.2 r (q.2 r)) ≠ 0 := by
      simpa [Function.update_eq_self] using hRq_ne
    have hdu := ((hH_diff.2 r).hasDerivAt.div (hR_diff.2 r).hasDerivAt h0).deriv
    simp only [Function.update_eq_self] at hdu
    change q.2 (r + 1) *
      deriv ((fun x ↦ riccatiSymPolyH k n (n + 1) (q.1, Function.update q.2 r x)) /
        (fun x ↦ riccatiPoly k (n - 1) (q.1, Function.update q.2 r x))) (q.2 r) = _
    rw [hdu]
    ring
  rw [sum_congr rfl hpu]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← add_mul, mul_eq_zero]
  left
  have hlin :
      deriv (fun s ↦ riccatiSymPolyH k n (n + 1) (s, q.2)) q.1 * riccatiPoly k (n - 1) q -
        riccatiSymPolyH k n (n + 1) q *
          deriv (fun s ↦ riccatiPoly k (n - 1) (s, q.2)) q.1 +
      ∑ r ∈ range (n - 1 + 1),
        ((q.2 (r + 1) *
            deriv (fun x ↦ riccatiSymPolyH k n (n + 1) (q.1, Function.update q.2 r x)) (q.2 r)) *
            riccatiPoly k (n - 1) q -
          riccatiSymPolyH k n (n + 1) q *
            (q.2 (r + 1) *
              deriv (fun x ↦ riccatiPoly k (n - 1) (q.1, Function.update q.2 r x)) (q.2 r))) =
      restrictedTotalDeriv k 1 n (riccatiSymPolyH k n (n + 1)) p * riccatiPoly k (n - 1) q -
        riccatiSymPolyH k n (n + 1) q *
          restrictedTotalDeriv k 1 n (chainPoly k 1 (n - 1)) p := by
    simp only [restrictedTotalDeriv_def, totalDeriv_def, partialT_def, partialU_def,
      riccatiPoly_def]
    dsimp only [q]
    rw [sum_sub_distrib, ← sum_mul, ← mul_sum]
    ring
  have hpred := restrictedTotalDeriv_chainPoly_nat_pred k 1 hn p
  rw [Nat.cast_one, Real.rpow_one] at hpred
  rw [hlin, restrictedTotalDeriv_riccatiSymPolyH_top_global hk hn p, hpred, hHq, hRq]
  simp only [riccatiPoly_def]
  ring

/-- `n × n` Jacobian submatrix `M̄_R = ∂(I_{(n;2)}, ..., I_{(n;n+1)}) / ∂(u_0, u_1, ..., u_{n-1})`
formed by the last `n` columns of `M_R` (Corollary 1, Eq. (50)). -/
@[nolint defsWithUnderscore]
noncomputable def riccatiSubJacobianM (k : ℝ) (n : ℕ) (p : JetPoint) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b ↦ partialU b.1 (riccatiFirstIntegral k n (a.1 + 2)) p

/-- `n × (n + 1)` full Jacobian matrix
`M_R = ∂(I_{(n;2)}, ..., I_{(n;n+1)}) / ∂(t, u_0, ..., u_{n-1})` (Eq. (50)). -/
@[nolint defsWithUnderscore]
noncomputable def riccatiFullJacobianM (k : ℝ) (n : ℕ) (p : JetPoint) :
    Matrix (Fin n) (Fin (n + 1)) ℝ :=
  Matrix.of fun a j ↦
    if j.1 = 0 then partialT (riccatiFirstIntegral k n (a.1 + 2)) p
    else partialU (j.1 - 1) (riccatiFirstIntegral k n (a.1 + 2)) p

private noncomputable def riccatiExtTerm (k : ℝ) (d idx : ℕ) (p : JetPoint) : ℝ :=
  if idx < d then riccatiPoly k (d - 1 - idx) p else 1 / k

private lemma partialU_riccatiExtTerm_div (k : ℝ) (d idx b : ℕ) {p : JetPoint}
    (hRd : riccatiPoly k d p ≠ 0) :
    partialU b (fun r ↦ riccatiExtTerm k d idx r / riccatiPoly k d r) p =
      (partialU b (riccatiExtTerm k d idx) p * riccatiPoly k d p -
        riccatiExtTerm k d idx p * partialU b (riccatiPoly k d) p) /
        (riccatiPoly k d p) ^ 2 := by
  have hR_diff := (riccatiPoly_diffAt_coords k d p).2 b
  have hN_diff : DifferentiableAt ℝ (fun x ↦ riccatiExtTerm k d idx (p.1, Function.update p.2 b x))
      (p.2 b) := by
    by_cases hidx : idx < d
    · simp only [riccatiExtTerm, hidx, ↓reduceIte]
      exact (riccatiPoly_diffAt_coords k (d - 1 - idx) p).2 b
    · simp only [riccatiExtTerm, hidx, ↓reduceIte]
      exact differentiableAt_const _
  rw [partialU_def]
  have hd := (hN_diff.hasDerivAt.div hR_diff.hasDerivAt
    (by simpa [Function.update_eq_self] using hRd)).deriv
  simp only [Function.update_eq_self] at hd
  exact hd

private lemma riccatiSubJacobianM_entry_eq_sum (k : ℝ) (d : ℕ) (a b : Fin (d + 1))
    {p : JetPoint} (hRd : riccatiPoly k d p ≠ 0) :
    riccatiSubJacobianM k (d + 1) p a b =
      ∑ c ∈ Icc 0 a.1,
        ((p.1) ^ (a.1 - c) / ((a.1 - c).factorial : ℝ)) *
          ((-1 : ℝ) ^ (c + 1) *
            partialU b.1 (fun r ↦ riccatiExtTerm k d c r / riccatiPoly k d r) p) := by
  have hfun :
      (fun x ↦ riccatiFirstIntegral k (d + 1) (a.1 + 2) (p.1, Function.update p.2 b.1 x)) =
      fun x ↦ ∑ r ∈ Icc 1 (a.1 + 2),
        ((-1 : ℝ) ^ (r + 1) / ((a.1 + 2 - r).factorial : ℝ)) * (p.1) ^ (a.1 + 2 - r) *
          ((if r ≤ d + 1 then riccatiPoly k (d + 1 - r) (p.1, Function.update p.2 b.1 x)
            else 1 / k) / riccatiPoly k d (p.1, Function.update p.2 b.1 x)) := by
    ext x
    rw [riccatiFirstIntegral, riccatiSymPolyH_def, jetT_def, riccatiMinusOne_def]
    simp only [Nat.add_sub_cancel, div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun r _ ↦ by ring
  simp only [riccatiSubJacobianM, partialU_def]
  simp only [Matrix.of_apply, hfun]
  have hterm_diff : ∀ r ∈ Icc 1 (a.1 + 2),
      DifferentiableAt ℝ
        (fun x ↦ ((-1 : ℝ) ^ (r + 1) / ((a.1 + 2 - r).factorial : ℝ)) * (p.1) ^ (a.1 + 2 - r) *
          ((if r ≤ d + 1 then riccatiPoly k (d + 1 - r) (p.1, Function.update p.2 b.1 x)
            else 1 / k) / riccatiPoly k d (p.1, Function.update p.2 b.1 x))) (p.2 b.1) := by
    intro r _
    have hR0 : riccatiPoly k d (p.1, Function.update p.2 b.1 (p.2 b.1)) ≠ 0 := by
      simpa [Function.update_eq_self] using hRd
    have hR_d := (riccatiPoly_diffAt_coords k d p).2 b.1
    by_cases hrd : r ≤ d + 1
    · simp only [hrd, ↓reduceIte]
      have hnum := (riccatiPoly_diffAt_coords k (d + 1 - r) p).2 b.1
      exact (hnum.div hR_d hR0).const_mul _
    · simp only [hrd, ↓reduceIte]
      exact ((differentiableAt_const (1 / k)).div hR_d hR0).const_mul _
  have hd_sum :
      deriv (fun x ↦ ∑ r ∈ Icc 1 (a.1 + 2),
        ((-1 : ℝ) ^ (r + 1) / ((a.1 + 2 - r).factorial : ℝ)) * (p.1) ^ (a.1 + 2 - r) *
          ((if r ≤ d + 1 then riccatiPoly k (d + 1 - r) (p.1, Function.update p.2 b.1 x)
            else 1 / k) / riccatiPoly k d (p.1, Function.update p.2 b.1 x))) (p.2 b.1) =
      ∑ r ∈ Icc 1 (a.1 + 2),
        deriv (fun x ↦
          ((-1 : ℝ) ^ (r + 1) / ((a.1 + 2 - r).factorial : ℝ)) * (p.1) ^ (a.1 + 2 - r) *
            ((if r ≤ d + 1 then riccatiPoly k (d + 1 - r) (p.1, Function.update p.2 b.1 x)
              else 1 / k) / riccatiPoly k d (p.1, Function.update p.2 b.1 x))) (p.2 b.1) := by
    have h := HasDerivAt.sum fun r hr ↦ (hterm_diff r hr).hasDerivAt
    convert h.deriv using 2
    ext x
    simp only [Finset.sum_apply]
  rw [hd_sum]
  have hsplit : Icc 1 (a.1 + 2) = insert 1 (Icc 2 (a.1 + 2)) := by
    ext r; simp only [mem_Icc, mem_insert]; omega
  rw [hsplit, sum_insert (by simp)]
  have h_r1 :
      deriv (fun x ↦
        ((-1 : ℝ) ^ (1 + 1) / ((a.1 + 2 - 1).factorial : ℝ)) * (p.1) ^ (a.1 + 2 - 1) *
          ((if 1 ≤ d + 1 then riccatiPoly k (d + 1 - 1) (p.1, Function.update p.2 b.1 x)
            else 1 / k) / riccatiPoly k d (p.1, Function.update p.2 b.1 x))) (p.2 b.1) = 0 := by
    simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte, Nat.add_sub_cancel]
    rw [deriv_const_mul_field]
    have hev :
        (fun x ↦ riccatiPoly k d (p.1, Function.update p.2 b.1 x) /
          riccatiPoly k d (p.1, Function.update p.2 b.1 x)) =ᶠ[nhds (p.2 b.1)] fun _ ↦ (1 : ℝ) := by
      have hcont : ContinuousAt
          (fun x ↦ riccatiPoly k d (p.1, Function.update p.2 b.1 x)) (p.2 b.1) :=
        ((riccatiPoly_diffAt_coords k d p).2 b.1).continuousAt
      have hne0 : riccatiPoly k d (p.1, Function.update p.2 b.1 (p.2 b.1)) ≠ 0 := by
        simpa [Function.update_eq_self] using hRd
      filter_upwards [hcont.eventually_ne hne0] with x hx
      exact div_self hx
    rw [hev.deriv_eq, deriv_const, mul_zero]
  rw [h_r1, zero_add]
  refine sum_bij (fun r _ ↦ r - 2) ?_ ?_ ?_ ?_
  · intro r hr; simp only [mem_Icc] at hr ⊢; omega
  · intro r₁ hr₁ r₂ hr₂ h; simp only [mem_Icc] at hr₁ hr₂; omega
  · intro c hc; refine ⟨c + 2, ?_, by omega⟩; simp only [mem_Icc] at hc ⊢; omega
  · intro r hr
    have hr2 : 2 ≤ r := (mem_Icc.mp hr).1
    have hra : r ≤ a.1 + 2 := (mem_Icc.mp hr).2
    have had : a.1 ≤ d := Nat.lt_succ_iff.mp a.2
    rw [deriv_const_mul_field]
    have hsub1 : a.1 + 2 - r = a.1 - (r - 2) := by omega
    have hpow : (-1 : ℝ) ^ (r + 1) = (-1 : ℝ) ^ ((r - 2) + 1) := by
      have : r + 1 = ((r - 2) + 1) + 2 := by omega
      rw [this, pow_add]; norm_num
    have hcond : (r ≤ d + 1) ↔ (r - 2 < d) := by omega
    have hfun_r :
        (fun x ↦ (if r ≤ d + 1 then riccatiPoly k (d + 1 - r) (p.1, Function.update p.2 b.1 x)
          else 1 / k) / riccatiPoly k d (p.1, Function.update p.2 b.1 x)) =
        fun x ↦ riccatiExtTerm k d (r - 2) (p.1, Function.update p.2 b.1 x) /
          riccatiPoly k d (p.1, Function.update p.2 b.1 x) := by
      ext x
      by_cases hrd : r ≤ d + 1
      · have hrd' : r - 2 < d := hcond.mp hrd
        have hidx : d + 1 - r = d - 1 - (r - 2) := by omega
        simp [riccatiExtTerm, hrd, hrd', hidx]
      · have hrd' : ¬ (r - 2 < d) := mt hcond.mpr hrd
        simp [riccatiExtTerm, hrd, hrd']
    rw [hsub1, hpow, hfun_r]
    ring

private lemma det_riccatiReducedMatrix (k : ℝ) (d : ℕ) (p : JetPoint) :
    det (Matrix.of fun (c b : Fin (d + 1)) ↦
      (-1 : ℝ) ^ (c.1 + 1) *
        (if b.1 < d then partialU b.1 (riccatiExtTerm k d c.1) p
         else riccatiExtTerm k d c.1 p)) = -(1 / k) := by
  let C : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of fun c b ↦
      (-1 : ℝ) ^ (c.1 + 1) *
        (if b.1 < d then partialU b.1 (riccatiExtTerm k d c.1) p
         else riccatiExtTerm k d c.1 p)
  rw [det_succ_row C (Fin.last d)]
  have hlast_row : ∀ b : Fin (d + 1), b ≠ Fin.last d → C (Fin.last d) b = 0 := by
    intro b hb
    have hbd : b.1 < d := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp b.2) (fun h ↦ hb (Fin.ext h))
    simp only [C, Matrix.of_apply, Fin.val_last, hbd, ↓reduceIte, riccatiExtTerm, lt_irrefl,
      partialU_def, deriv_const, mul_zero]
  rw [sum_eq_single (Fin.last d)
    (fun b _ hb ↦ by rw [hlast_row b hb, mul_zero, zero_mul])
    (fun h ↦ absurd (mem_univ _) h)]
  have hlast_diag : C (Fin.last d) (Fin.last d) = (-1 : ℝ) ^ (d + 1) * (1 / k) := by
    simp [C, Matrix.of_apply, riccatiExtTerm]
  have hsub_eq : C.submatrix (Fin.last d).succAbove (Fin.last d).succAbove =
      Matrix.of fun (c b : Fin d) ↦
        (-1 : ℝ) ^ (c.1 + 1) * partialU b.1 (riccatiPoly k (d - 1 - c.1)) p := by
    ext c b
    simp only [C, Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_last, Fin.val_castSucc,
      b.2, ↓reduceIte]
    have hfn : riccatiExtTerm k d c.1 = riccatiPoly k (d - 1 - c.1) := by
      ext q; simp [riccatiExtTerm, c.2]
    rw [hfn]
  rw [hlast_diag, hsub_eq]
  have hanti : ∀ s : ℕ,
      det (Matrix.of fun (c b : Fin s) ↦
        (-1 : ℝ) ^ (c.1 + 1) * partialU b.1 (riccatiPoly k (s - 1 - c.1)) p) =
      (-1 : ℝ) ^ s := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      let M : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ :=
        Matrix.of fun c b ↦
          (-1 : ℝ) ^ (c.1 + 1) * partialU b.1 (riccatiPoly k (s - c.1)) p
      have hM_eq : (Matrix.of fun (c b : Fin (s + 1)) ↦
          (-1 : ℝ) ^ (c.1 + 1) * partialU b.1 (riccatiPoly k (s + 1 - 1 - c.1)) p) = M := by
        ext c b; simp [M]
      rw [hM_eq, det_succ_column M (Fin.last s)]
      have hM_col : ∀ c : Fin (s + 1), c ≠ 0 → M c (Fin.last s) = 0 := by
        intro c hc
        have hcpos : 0 < c.1 := Nat.pos_of_ne_zero (fun h ↦ hc (Fin.ext h))
        change (-1 : ℝ) ^ (c.1 + 1) * partialU s (chainPoly k 1 (s - c.1)) p = 0
        rw [partialU_chainPoly_of_gt k 1 (by omega : s - c.1 < s) p, mul_zero]
      rw [sum_eq_single 0
        (fun c _ hc ↦ by rw [hM_col c hc, mul_zero, zero_mul])
        (fun h ↦ absurd (mem_univ _) h)]
      have hM_0 : M 0 (Fin.last s) = -1 := by
        change (-1 : ℝ) ^ (1 : ℕ) * partialU s (riccatiPoly k s) p = -1
        rw [partialU_riccatiPoly_self k s p]
        ring
      have hM_sub : M.submatrix (0 : Fin (s + 1)).succAbove (Fin.last s).succAbove =
          -(Matrix.of fun (c b : Fin s) ↦
            (-1 : ℝ) ^ (c.1 + 1) * partialU b.1 (riccatiPoly k (s - 1 - c.1)) p) := by
        ext c b
        simp only [M, Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succAbove_last,
          Matrix.of_apply, Matrix.neg_apply, Fin.val_succ, Fin.val_castSucc]
        rw [show s - (c.1 + 1) = s - 1 - c.1 by omega, pow_succ]
        ring
      rw [hM_0, hM_sub, Matrix.det_neg, Fintype.card_fin, ih]
      calc
        (-1 : ℝ) ^ (0 + s) * (-1 : ℝ) * ((-1 : ℝ) ^ s * (-1 : ℝ) ^ s)
          = ((-1 : ℝ) ^ s * (-1 : ℝ) ^ s) * ((-1 : ℝ) ^ s * (-1 : ℝ)) := by ring
        _ = ((-1 : ℝ) ^ (s + s)) * (-1 : ℝ) ^ (s + 1) := by rw [← pow_add, ← pow_succ]
        _ = ((-1 : ℝ) ^ (2 * s)) * (-1 : ℝ) ^ (s + 1) := by ring_nf
        _ = 1 * (-1 : ℝ) ^ (s + 1) := by simp
        _ = (-1 : ℝ) ^ (s + 1) := one_mul _
  rw [hanti d]
  calc
    (-1 : ℝ) ^ (d + d) * ((-1 : ℝ) ^ (d + 1) * (1 / k)) * (-1 : ℝ) ^ d
      = ((-1 : ℝ) ^ (2 * d)) * (((-1 : ℝ) ^ d * (-1 : ℝ) ^ d) * (-1 : ℝ)) * (1 / k) := by
          rw [pow_succ]; ring_nf
    _ = ((-1 : ℝ) ^ (2 * d)) * ((-1 : ℝ) ^ (2 * d) * (-1 : ℝ)) * (1 / k) := by
          rw [← pow_add, show d + d = 2 * d by ring]
    _ = -(1 / k) := by simp

/-- **Corollary 1 (Eq. (50))**:
For all `n ≥ 1`, `k : ℝ`, and any jet point `p` with `R_{n-1}(p) ≠ 0` (even when `u_0 = 0`), the
`n × n` Jacobian submatrix
`M̄_R = ∂(I_{(n;2)}, ..., I_{(n;n+1)}) / ∂(u_0, ..., u_{n-1})` has determinant
`det(M̄_R) = R_{-1} / (R_{n-1})^{n+1} = (1 / k) / (R_{n-1})^{n+1}`, so when `k ≠ 0`,
`I_{(n;2)}, ..., I_{(n;n+1)}` form a complete set of `n` functionally independent first integrals
of `R_n = 0`. -/
theorem det_riccatiSubJacobianM (k : ℝ) {n : ℕ} (hn : 1 ≤ n) {p : JetPoint}
    (hRn1 : riccatiPoly k (n - 1) p ≠ 0) :
    det (riccatiSubJacobianM k n p) =
      riccatiMinusOne k p / (riccatiPoly k (n - 1) p) ^ (n + 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hRd : riccatiPoly k d p ≠ 0 := by simpa using hRn1
  let L : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of fun a c ↦
      if c.1 ≤ a.1 then (p.1) ^ (a.1 - c.1) / ((a.1 - c.1).factorial : ℝ) else 0
  let B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of fun c b ↦
      (-1 : ℝ) ^ (c.1 + 1) *
        partialU b.1 (fun r ↦ riccatiExtTerm k d c.1 r / riccatiPoly k d r) p
  have hfac : riccatiSubJacobianM k (d + 1) p = L * B := by
    ext a b
    rw [riccatiSubJacobianM_entry_eq_sum k d a b hRd, Matrix.mul_apply,
      ← sum_filter_add_sum_filter_not univ (fun c : Fin (d + 1) ↦ c.1 ≤ a.1)]
    have hzero : ∑ c ∈ univ.filter (fun c : Fin (d + 1) ↦ ¬ c.1 ≤ a.1), L a c * B c b = 0 := by
      refine sum_eq_zero fun c hc ↦ ?_
      have hnot : ¬ c.1 ≤ a.1 := (mem_filter.mp hc).2
      simp only [L, Matrix.of_apply, hnot, ↓reduceIte, zero_mul]
    rw [hzero, add_zero]
    symm
    refine sum_bij (fun c _ ↦ c.1) ?_ ?_ ?_ ?_
    · intro c hc; exact mem_Icc.mpr ⟨Nat.zero_le _, (mem_filter.mp hc).2⟩
    · intro c₁ _ c₂ _ h; exact Fin.ext h
    · intro c hc
      have hca : c ≤ a.1 := (mem_Icc.mp hc).2
      refine ⟨⟨c, Nat.lt_of_le_of_lt hca a.2⟩, mem_filter.mpr ⟨mem_univ _, hca⟩, rfl⟩
    · intro c hc
      have hca : c.1 ≤ a.1 := (mem_filter.mp hc).2
      simp only [L, B, Matrix.of_apply, hca, ↓reduceIte]
  have hL_tri : L.IsLowerTriangular := fun a c hca ↦ by
    have hnot : ¬ c.1 ≤ a.1 := Nat.not_le.mpr hca
    simp only [L, Matrix.of_apply, hnot, ↓reduceIte]
  have hL_det : det L = 1 := by
    rw [det_of_isLowerTriangular L hL_tri]
    refine prod_eq_one fun a _ ↦ ?_
    simp [L]
  let Rtop := riccatiPoly k d p
  let E : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of fun r b ↦
      if b.1 < d then
        if r = b then Rtop
        else if r = Fin.last d then -Rtop * partialU b.1 (riccatiPoly k d) p
        else 0
      else
        if r = Fin.last d then -(Rtop ^ 2) else 0
  let C : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of fun c b ↦
      (-1 : ℝ) ^ (c.1 + 1) *
        (if b.1 < d then partialU b.1 (riccatiExtTerm k d c.1) p
         else riccatiExtTerm k d c.1 p)
  have hBE : B * E = C := by
    ext c b
    rw [Matrix.mul_apply]
    have hlast_der : partialU (Fin.last d).1 (riccatiPoly k d) p = 1 :=
      partialU_riccatiPoly_self k d p
    have hlast_ext : partialU (Fin.last d).1 (riccatiExtTerm k d c.1) p = 0 := by
      by_cases hcd : c.1 < d
      · have hfn : riccatiExtTerm k d c.1 = chainPoly k 1 (d - 1 - c.1) := by
          ext q; simp [riccatiExtTerm, hcd, riccatiPoly_def]
        rw [hfn, Fin.val_last]
        exact partialU_chainPoly_of_gt k 1 (by omega : d - 1 - c.1 < d) p
      · have hfn : riccatiExtTerm k d c.1 = fun _ ↦ 1 / k := by
          ext q; simp [riccatiExtTerm, hcd]
        rw [hfn]
        simp [partialU_def]
    have hRtop_ne : Rtop ≠ 0 := hRd
    by_cases hbd : b.1 < d
    · have hb_ne_last : b ≠ Fin.last d := fun h ↦ by simp [h] at hbd
      rw [← add_sum_erase univ _ (mem_univ b),
        ← add_sum_erase (univ.erase b) _ (mem_erase.mpr ⟨hb_ne_last.symm, mem_univ _⟩)]
      have hrest_zero :
          ∑ r ∈ (univ.erase b).erase (Fin.last d), B c r * E r b = 0 := by
        refine sum_eq_zero fun r hr ↦ ?_
        have hrlast : r ≠ Fin.last d := (mem_erase.mp hr).1
        have hrb : r ≠ b := (mem_erase.mp (mem_erase.mp hr).2).1
        simp only [E, Matrix.of_apply, hbd, ↓reduceIte, hrb, hrlast, mul_zero]
      rw [hrest_zero, add_zero]
      simp only [E, Matrix.of_apply, hbd, ↓reduceIte, hb_ne_last.symm]
      simp only [B, C, Matrix.of_apply, hbd, ↓reduceIte]
      rw [partialU_riccatiExtTerm_div k d c.1 b.1 hRd,
        partialU_riccatiExtTerm_div k d c.1 (Fin.last d).1 hRd, hlast_der, hlast_ext]
      change (-1 : ℝ) ^ (c.1 + 1) *
        ((partialU b.1 (riccatiExtTerm k d c.1) p * Rtop -
            riccatiExtTerm k d c.1 p * partialU b.1 (riccatiPoly k d) p) / Rtop ^ 2) * Rtop +
        (-1 : ℝ) ^ (c.1 + 1) * ((0 * Rtop - riccatiExtTerm k d c.1 p * 1) / Rtop ^ 2) *
        (-Rtop * partialU b.1 (riccatiPoly k d) p) =
        (-1 : ℝ) ^ (c.1 + 1) * partialU b.1 (riccatiExtTerm k d c.1) p
      field_simp [hRtop_ne]
      ring
    · rw [sum_eq_single (Fin.last d)]
      · simp only [E, Matrix.of_apply, hbd, ↓reduceIte]
        simp only [B, C, Matrix.of_apply, hbd, ↓reduceIte]
        rw [partialU_riccatiExtTerm_div k d c.1 (Fin.last d).1 hRd, hlast_der, hlast_ext]
        change (-1 : ℝ) ^ (c.1 + 1) *
          ((0 * Rtop - riccatiExtTerm k d c.1 p * 1) / Rtop ^ 2) * (-(Rtop ^ 2)) =
          (-1 : ℝ) ^ (c.1 + 1) * riccatiExtTerm k d c.1 p
        field_simp [hRtop_ne]
        ring
      · intro r _ hrlast
        simp only [E, Matrix.of_apply, hbd, ↓reduceIte, hrlast, mul_zero]
      · intro h; exact absurd (mem_univ _) h
  have hE_tri : E.IsLowerTriangular := by
    intro r b hrb
    have hrb_ne : r ≠ b := Fin.ne_of_lt hrb
    have hrlast : r ≠ Fin.last d := fun h ↦ by
      have hb_le : b.1 ≤ d := Nat.lt_succ_iff.mp b.2
      have h1 : r.1 = d := congrArg Fin.val h
      have h2 : r.1 < b.1 := hrb
      omega
    by_cases hbd : b.1 < d
    · simp only [E, Matrix.of_apply, hbd, ↓reduceIte, hrb_ne, hrlast]
    · simp only [E, Matrix.of_apply, hbd, ↓reduceIte, hrlast]
  have hE_det : det E = -(Rtop ^ (d + 2)) := by
    rw [det_of_isLowerTriangular E hE_tri, Fin.prod_univ_castSucc]
    have hfront : ∏ i : Fin d, E (Fin.castSucc i) (Fin.castSucc i) = Rtop ^ d := by
      have hterm : ∀ i : Fin d, E (Fin.castSucc i) (Fin.castSucc i) = Rtop := fun i ↦ by
        simp [E, i.2]
      simp [hterm]
    have hback : E (Fin.last d) (Fin.last d) = -(Rtop ^ 2) := by simp [E]
    rw [hfront, hback]
    ring
  have hdet_eq : det B * (-(Rtop ^ (d + 2))) = -(1 / k) := by
    rw [← hE_det, ← det_mul, hBE, det_riccatiReducedMatrix k d p]
  rw [hfac, det_mul, hL_det, one_mul]
  have hpow_ne : Rtop ^ (d + 2) ≠ 0 := pow_ne_zero _ hRd
  change det B = (1 / k) / Rtop ^ (d + 2)
  rw [eq_div_iff hpow_ne]
  linarith [hdet_eq]

/-- **Corollary 1 — Full Jacobian rank**:
For `n ≥ 1`, `k ≠ 0`, and any jet point `p` with `R_{n-1}(p) ≠ 0` (no `u_0` condition needed),
the `n` rows of the full Jacobian matrix
`M_R = ∂(I_{(n;2)}, ..., I_{(n;n+1)}) / ∂(t, u_0, ..., u_{n-1})` are linearly independent
over `ℝ`. -/
theorem linearIndependent_riccatiFullJacobianM {k : ℝ} (hk : k ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {p : JetPoint} (hRn1 : riccatiPoly k (n - 1) p ≠ 0) :
    LinearIndependent ℝ (fun a : Fin n ↦ riccatiFullJacobianM k n p a) := by
  have hdet_ne : det (riccatiSubJacobianM k n p) ≠ 0 := by
    rw [det_riccatiSubJacobianM k hn hRn1]
    exact div_ne_zero (one_div_ne_zero hk) (pow_ne_zero _ hRn1)
  have hsub_li : LinearIndependent ℝ (fun a : Fin n ↦ riccatiSubJacobianM k n p a) :=
    Matrix.linearIndependent_rows_of_det_ne_zero hdet_ne
  rw [Fintype.linearIndependent_iff] at hsub_li ⊢
  intro c hc
  refine hsub_li c (funext fun b ↦ ?_)
  let j : Fin (n + 1) := ⟨b.1 + 1, by omega⟩
  have hj := congrFun hc j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
  convert hj using 2 with a _
  simp [riccatiFullJacobianM, riccatiSubJacobianM, j]

/-- **Corollary 1** — Trajectory derivative:
along any `C^n` curve `φ : ℝ → ℝ` with `R_{n-1}(jetOf φ t) ≠ 0` and `R_n(jetOf φ t) = 0`,
`t ↦ I_{(n;n+1)}(jetOf φ t)` has derivative `0` at `t` (no `φ t ≠ 0` condition needed). -/
theorem hasDerivAt_riccatiFirstIntegral_jetOf {k : ℝ} (hk : k ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {φ : ℝ → ℝ} {t : ℝ} (hφ : ContDiffAt ℝ n φ t)
    (hRn1 : riccatiPoly k (n - 1) (jetOf φ t) ≠ 0)
    (hRn : riccatiPoly k n (jetOf φ t) = 0) :
    HasDerivAt (fun s ↦ riccatiFirstIntegral k n (n + 1) (jetOf φ s)) 0 t := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hdim : d + 1 - 1 = d := Nat.add_sub_cancel d 1
  let embed : ℝ × (Fin (d + 1) → ℝ) → JetPoint :=
    fun q ↦ (q.1, fun r ↦ if h : r < d + 1 then q.2 ⟨r, h⟩ else 0)
  let f : ℝ × (Fin (d + 1) → ℝ) → ℝ :=
    fun q ↦ riccatiSymPolyH k (d + 1) (d + 2) (embed q) / riccatiPoly k d (embed q)
  have hFf : ∀ p : JetPoint, riccatiFirstIntegral k (d + 1) (d + 1 + 1) p =
      f (p.1, fun a : Fin (d + 1) ↦ p.2 a.1) := by
    intro p
    rw [riccatiFirstIntegral, hdim]
    dsimp only [f, embed]
    congr 1
    · refine hasJetOrder_riccatiSymPolyH k (by omega) le_rfl p.1 _ _ fun r hr ↦ ?_
      rw [hdim] at hr
      simp [Nat.lt_succ_of_le hr]
    · refine hasJetOrder_chainPoly k 1 d p.1 _ _ fun r hr ↦ ?_
      simp [Nat.lt_succ_of_le hr]
  have hcd_poly : ∀ m ≤ d,
      ContDiff ℝ ⊤ (fun q : ℝ × (Fin (d + 1) → ℝ) ↦ riccatiPoly k m (embed q)) := by
    intro m hm
    let proj : ℝ × (Fin (d + 1) → ℝ) → Fin (m + 1) → ℝ :=
      fun q a ↦ q.2 ⟨a.1, by omega⟩
    have hproj_cd : ContDiff ℝ ⊤ proj :=
      contDiff_pi.2 fun a ↦
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin (d + 1)) (φ := fun _ ↦ ℝ)
          ⟨a.1, by omega⟩).contDiff.comp contDiff_snd
    have h1 : ContDiff ℝ ⊤
        (fun x : Fin (m + 1) → ℝ ↦
          chainPoly k ((1 : ℕ) : ℝ) m
            (0, fun r ↦ if h : r ≤ m then x ⟨r, Nat.lt_succ_of_le h⟩ else 0)) :=
      chainPoly_nat_contDiff k 1 m 0
    have heq : (fun q : ℝ × (Fin (d + 1) → ℝ) ↦ riccatiPoly k m (embed q)) =
        (fun x : Fin (m + 1) → ℝ ↦
          chainPoly k ((1 : ℕ) : ℝ) m
            (0, fun r ↦ if h : r ≤ m then x ⟨r, Nat.lt_succ_of_le h⟩ else 0)) ∘ proj := by
      ext q
      dsimp only [Function.comp_apply, embed]
      rw [riccatiPoly_def, ← Nat.cast_one, chainPoly_indep_t k ((1 : ℕ) : ℝ) m 0 q.1]
      refine hasJetOrder_chainPoly k ((1 : ℕ) : ℝ) m q.1 _ _ fun r hr ↦ ?_
      simp [proj, hr, show r < d + 1 by omega]
    rw [heq]
    exact h1.comp hproj_cd
  have hcd_R : ContDiff ℝ ⊤ (fun q : ℝ × (Fin (d + 1) → ℝ) ↦ riccatiPoly k d (embed q)) :=
    hcd_poly d le_rfl
  have hcd_H : ContDiff ℝ ⊤
      (fun q : ℝ × (Fin (d + 1) → ℝ) ↦ riccatiSymPolyH k (d + 1) (d + 2) (embed q)) := by
    have hterm : ∀ j ∈ Icc 1 (d + 1), ContDiff ℝ ⊤
        (fun q : ℝ × (Fin (d + 1) → ℝ) ↦
          ((-1 : ℝ) ^ (j + 1) / ((d + 2 - j).factorial : ℝ)) * (q.1) ^ (d + 2 - j) *
            riccatiPoly k (d + 1 - j) (embed q)) := by
      intro j hj
      have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
      exact (contDiff_const.mul (contDiff_fst.pow (d + 2 - j))).mul
        (hcd_poly (d + 1 - j) (by omega))
    have heq :
        (fun q : ℝ × (Fin (d + 1) → ℝ) ↦ riccatiSymPolyH k (d + 1) (d + 2) (embed q)) =
        fun q ↦ (∑ j ∈ Icc 1 (d + 1),
          ((-1 : ℝ) ^ (j + 1) / ((d + 2 - j).factorial : ℝ)) * (q.1) ^ (d + 2 - j) *
            riccatiPoly k (d + 1 - j) (embed q)) + (-1 : ℝ) ^ (d + 3) * (1 / k) := by
      ext q
      simp only [riccatiSymPolyH_top_eq, riccatiMinusOne_def, jetT_def, embed,
        show d + 1 + 1 = d + 2 by rfl, show d + 1 + 2 = d + 3 by rfl]
    rw [heq]
    exact (ContDiff.sum hterm).add contDiff_const
  let q₀ : ℝ × (Fin (d + 1) → ℝ) := (t, fun a : Fin (d + 1) ↦ iteratedDeriv a.1 φ t)
  have hR_q₀_ne : riccatiPoly k d (embed q₀) ≠ 0 := by
    have heq : riccatiPoly k d (embed q₀) = riccatiPoly k d (jetOf φ t) :=
      hasJetOrder_chainPoly k 1 d t _ _ fun r hr ↦ by simp [Nat.lt_succ_of_le hr, q₀]
    rw [hdim] at hRn1
    rwa [heq]
  have hf_diff : DifferentiableAt ℝ f q₀ :=
    (hcd_H.contDiffAt.div hcd_R.contDiffAt hR_q₀_ne).differentiableAt (by simp)
  have hφ_deriv : ∀ r ≤ d, DifferentiableAt ℝ (iteratedDeriv r φ) t := by
    intro r hr
    have hw := (hφ.contDiffWithinAt (s := Set.univ)).differentiableWithinAt_iteratedDerivWithin
      (m := r) (by exact_mod_cast (by omega : r < d + 1)) (by simp)
    exact differentiableWithinAt_univ.mp (by simpa using hw)
  have hchain := hasDerivAt_comp_jetOf (r := d) (f := f) hFf hf_diff hφ_deriv
  have hzero : totalDeriv d (riccatiFirstIntegral k (d + 1) (d + 1 + 1)) (jetOf φ t) = 0 := by
    rw [← hdim, ← restrictedTotalDeriv_eq_totalDeriv_of_chainPoly_eq_zero hRn]
    exact restrictedTotalDeriv_riccatiExtraFirstIntegral hk (by omega) hRn1
  rwa [hzero] at hchain

/-- **Corollary 1** — Constancy of `I_{(n;i)}` along solutions:
if `k ≠ 0`, `1 ≤ n`, and `φ : ℝ → ℝ` is a `C^n` solution of `R_n = 0` on an open preconnected
set `s` with `R_{n-1}(jetOf φ t) ≠ 0` for all `t ∈ s`, then `t ↦ I_{(n;i)}(jetOf φ t)` is
constant on `s` for all `1 ≤ i ≤ n + 1` (no `φ t ≠ 0` hypothesis needed). -/
theorem riccatiFirstIntegral_const_on_solution {k : ℝ} (hk : k ≠ 0) {n i : ℕ}
    (hn : 1 ≤ n) (hi1 : 1 ≤ i) (hin : i ≤ n + 1)
    {s : Set ℝ} (hs_open : IsOpen s) (hs_conn : IsPreconnected s)
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ n φ s)
    (hRn1 : ∀ t ∈ s, riccatiPoly k (n - 1) (jetOf φ t) ≠ 0)
    (hRn : ∀ t ∈ s, riccatiPoly k n (jetOf φ t) = 0)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    riccatiFirstIntegral k n i (jetOf φ t₁) = riccatiFirstIntegral k n i (jetOf φ t₂) := by
  rcases Nat.lt_or_eq_of_le hin with hlt | rfl
  · have hin' : i ≤ n := Nat.lt_succ_iff.mp hlt
    rw [riccatiFirstIntegral_eq_firstIntegral k hn hin',
      riccatiFirstIntegral_eq_firstIntegral k hn hin']
    simpa only [Nat.cast_one] using
      firstIntegral_const_on_solution_nat k 1 hi1 hin' hs_open hs_conn hφ
        (fun t ht ↦ by simpa only [Nat.cast_one, riccatiPoly_def] using hRn1 t ht)
        (fun t ht ↦ by simpa only [Nat.cast_one, riccatiPoly_def] using hRn t ht) ht₁ ht₂
  · exact hs_open.is_const_of_deriv_eq_zero
      (f := fun t ↦ riccatiFirstIntegral k n (n + 1) (jetOf φ t)) hs_conn
      (fun t ht ↦ (hasDerivAt_riccatiFirstIntegral_jetOf hk hn
        (hφ.contDiffAt (hs_open.mem_nhds ht)) (hRn1 t ht)
        (hRn t ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hasDerivAt_riccatiFirstIntegral_jetOf hk hn
        (hφ.contDiffAt (hs_open.mem_nhds ht)) (hRn1 t ht) (hRn t ht)).deriv)
      ht₁ ht₂

/-- **Remark 2 (Eq. (21))**:
`∂_t(I_{(n;i)}) = I_{(n;i-1)}` for `1 < i` (so `I_{(n;2)}, ..., I_{(n;n)}` can be generated from
`I_{(n;n+1)}` by successive derivations with respect to `t`). -/
theorem partialT_riccatiFirstIntegral (k : ℝ) (n : ℕ) {i : ℕ} (hi : 1 < i) (p : JetPoint) :
    partialT (riccatiFirstIntegral k n i) p = riccatiFirstIntegral k n (i - 1) p := by
  have hfun : (fun s ↦ riccatiFirstIntegral k n i (s, p.2)) =
      fun s ↦ riccatiSymPolyH k n i (s, p.2) / riccatiPoly k (n - 1) p := by
    ext s
    rw [riccatiFirstIntegral, riccatiPoly_def, chainPoly_indep_t k 1 (n - 1) s p.1 p.2]
    rfl
  rw [riccatiFirstIntegral, partialT_def, hfun, deriv_div_const]
  have hH := partialT_riccatiSymPolyH k n hi p
  rw [partialT_def] at hH
  rw [hH]

/-- Iterated **Remark 2**: `∂_t^j(I_{(n;i)}) = I_{(n;i-j)}` whenever `j < i`.
Taking `i = n + 1` and `j = n + 1 - r` gives `I_{(n;r)} = ∂_t^{n+1-r}(I_{(n;n+1)})` for
`1 ≤ r ≤ n + 1`. -/
theorem iterPartialT_riccatiFirstIntegral (k : ℝ) (n : ℕ) {i j : ℕ} (hji : j < i) (p : JetPoint) :
    (Nat.iterate partialT j (riccatiFirstIntegral k n i)) p =
      riccatiFirstIntegral k n (i - j) p := by
  induction j generalizing p with
  | zero => simp
  | succ j ih =>
    have hfn : Nat.iterate partialT j (riccatiFirstIntegral k n i) =
        riccatiFirstIntegral k n (i - j) :=
      funext fun q ↦ ih (by omega) q
    rw [Function.iterate_succ_apply', hfn,
      partialT_riccatiFirstIntegral k n (by omega : 1 < i - j) p]
    rfl

/-- **Remark 2**:
Explicit formulas for the five generalized symmetry characteristics `ρ_{4,5}, ..., ρ_{4,1}` and
the four first integrals `I_{(4,5)}, I_{(4,4)}, I_{(4,3)}, I_{(4,2)}` of the fourth-order
Riccati equation `R_4 = 0`. -/
theorem remark2_riccati_order4 (k : ℝ) {p : JetPoint} (hR3 : riccatiPoly k 3 p ≠ 0) :
    let t := jetT p
    let u := jetU 0 p
    let R0 := riccatiPoly k 0 p
    let R1 := riccatiPoly k 1 p
    let R2 := riccatiPoly k 2 p
    let R3 := riccatiPoly k 3 p
    let Rm1 := riccatiMinusOne k p
    riccatiSymCharacteristic k 4 5 p =
      u * (R3 * t ^ 4 / 24 - R2 * t ^ 3 / 6 + R1 * t ^ 2 / 2 - R0 * t + Rm1) ∧
    riccatiSymCharacteristic k 4 4 p =
      u * (R3 * t ^ 3 / 6 - R2 * t ^ 2 / 2 + R1 * t - R0) ∧
    riccatiSymCharacteristic k 4 3 p = u * (R3 * t ^ 2 / 2 - R2 * t + R1) ∧
    riccatiSymCharacteristic k 4 2 p = u * (R3 * t - R2) ∧
    riccatiSymCharacteristic k 4 1 p = u * R3 ∧
    riccatiFirstIntegral k 4 5 p =
      t ^ 4 / 24 - (R2 / R3) * (t ^ 3 / 6) + (R1 / R3) * (t ^ 2 / 2) - (R0 / R3) * t + Rm1 / R3 ∧
    riccatiFirstIntegral k 4 4 p =
      t ^ 3 / 6 - (R2 / R3) * (t ^ 2 / 2) + (R1 / R3) * t - R0 / R3 ∧
    riccatiFirstIntegral k 4 3 p = t ^ 2 / 2 - (R2 / R3) * t + R1 / R3 ∧
    riccatiFirstIntegral k 4 2 p = t - R2 / R3 := by
  dsimp only
  simp only [riccatiSymCharacteristic_def, riccatiFirstIntegral, riccatiSymPolyH_def,
    show Icc 1 5 = {1, 2, 3, 4, 5} by decide,
    show Icc 1 4 = {1, 2, 3, 4} by decide,
    show Icc 1 3 = {1, 2, 3} by decide,
    show Icc 1 2 = {1, 2} by decide,
    show Icc 1 1 = {1} by decide]
  norm_num [Nat.factorial]
  have hR3' : chainPoly k 1 3 p ≠ 0 := hR3
  refine ⟨by left; ring, by left; ring, by left; ring, by left; ring,
    by field_simp [hR3']; ring,
    by field_simp [hR3']; ring,
    by field_simp [hR3']; ring,
    by field_simp [hR3']; ring⟩

/-! ### 3. General Solutions of the Riccati Chain (Eq. (53) & Table 2) -/

/-- **Eq. (53) and Table 2**:
Explicit general solutions of the first four Riccati chain equations `R_1 = 0, ..., R_4 = 0` on any
open set `s` where the denominator is nonzero (requiring neither positivity of the numerator nor
positivity of the denominator, with the corrected leading denominator coefficients `2 t^3` for
`n = 3` and `12 (...) / (k (3 t^4 + 4 C_2 t^3 + 6 C_3 t^2 + 12 C_4 t) + 12 C_1)` for `n = 4`). -/
theorem table2_riccati_general_solutions (k C₁ C₂ C₃ C₄ : ℝ) :
    (∀ {s : Set ℝ}, IsOpen s → ∀ {t : ℝ}, t ∈ s →
      (∀ τ ∈ s, k * τ + C₁ ≠ 0) →
      riccatiPoly k 1 (jetOf (fun τ ↦ 1 / (k * τ + C₁)) t) = 0) ∧
    (∀ {s : Set ℝ}, IsOpen s → ∀ {t : ℝ}, t ∈ s →
      (∀ τ ∈ s, k * (τ ^ 2 + 2 * C₂ * τ) + 2 * C₁ ≠ 0) →
      riccatiPoly k 2 (jetOf (fun τ ↦ 2 * (τ + C₂) / (k * (τ ^ 2 + 2 * C₂ * τ) + 2 * C₁)) t) = 0) ∧
    (∀ {s : Set ℝ}, IsOpen s → ∀ {t : ℝ}, t ∈ s →
      (∀ τ ∈ s, k * (2 * τ ^ 3 + 3 * C₂ * τ ^ 2 + 6 * C₃ * τ) + 6 * C₁ ≠ 0) →
      riccatiPoly k 3 (jetOf
        (fun τ ↦ 6 * (τ ^ 2 + C₂ * τ + C₃) /
          (k * (2 * τ ^ 3 + 3 * C₂ * τ ^ 2 + 6 * C₃ * τ) + 6 * C₁)) t) = 0) ∧
    (∀ {s : Set ℝ}, IsOpen s → ∀ {t : ℝ}, t ∈ s →
      (∀ τ ∈ s, k * (3 * τ ^ 4 + 4 * C₂ * τ ^ 3 + 6 * C₃ * τ ^ 2 + 12 * C₄ * τ) + 12 * C₁ ≠ 0) →
      riccatiPoly k 4 (jetOf
        (fun τ ↦ 12 * (τ ^ 3 + C₂ * τ ^ 2 + C₃ * τ + C₄) /
          (k * (3 * τ ^ 4 + 4 * C₂ * τ ^ 3 + 6 * C₃ * τ ^ 2 + 12 * C₄ * τ) + 12 * C₁)) t) = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- n = 1
    intro s hs_open t ht hD_ne
    let D : ℝ → ℝ := fun τ ↦ k * τ + C₁
    have hT_eq : genPolyT 1 (fun _ ↦ 0) = fun _ ↦ (1 : ℝ) := by ext τ; simp [genPolyT_def]
    have hD_cd : ContDiffOn ℝ 2 D s :=
      ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn
    have hD_d : ∀ τ ∈ s, HasDerivAt D (k * genPolyT 1 (fun _ ↦ 0) τ) τ := by
      intro τ _
      rw [hT_eq]
      exact ((hasDerivAt_id' τ).const_mul k).add_const C₁
    have hgen := theorem3_generalSolution_riccati k (le_refl 1) (fun _ ↦ 0) hs_open
      hD_cd hD_ne hD_d ht
    have hfun : (fun τ ↦ 1 / (k * τ + C₁)) = fun τ ↦ genPolyT 1 (fun _ ↦ 0) τ / D τ := by
      ext τ; rw [hT_eq]
    rwa [hfun]
  · -- n = 2
    intro s hs_open t ht hD_ne
    let C : ℕ → ℝ := fun r ↦ if r = 2 then C₂ else 0
    let D : ℝ → ℝ := fun τ ↦ (k * (τ ^ 2 + 2 * C₂ * τ) + 2 * C₁) / 2
    have hT_eq : genPolyT 2 C = fun τ ↦ τ + C₂ := by
      ext τ; simp [genPolyT_def, C]
    have hD_cd : ContDiffOn ℝ 3 D s :=
      ((contDiff_const.mul ((contDiff_id.pow 2).add (contDiff_const.mul contDiff_id))).add
        contDiff_const).div_const 2 |>.of_le le_top |>.contDiffOn
    have hD_d : ∀ τ ∈ s, HasDerivAt D (k * genPolyT 2 C τ) τ := by
      intro τ _
      rw [hT_eq]
      have hd1 := ((hasDerivAt_pow 2 τ).add ((hasDerivAt_id' τ).const_mul (2 * C₂))).const_mul k
      convert (hd1.add_const (2 * C₁)).div_const 2 using 1
      norm_num; ring
    have hgen := theorem3_generalSolution_riccati k (by omega : 1 ≤ 2) C hs_open
      hD_cd (fun τ hτ ↦ div_ne_zero (hD_ne τ hτ) (by norm_num)) hD_d ht
    have hfun : (fun τ ↦ 2 * (τ + C₂) / (k * (τ ^ 2 + 2 * C₂ * τ) + 2 * C₁)) =
        fun τ ↦ genPolyT 2 C τ / D τ := by
      ext τ
      rw [hT_eq]
      dsimp only [D]
      have h2 : (2 : ℝ) ≠ 0 := by norm_num
      field_simp [h2]
    rwa [hfun]
  · -- n = 3 (corrected denominator)
    intro s hs_open t ht hD_ne
    let C : ℕ → ℝ := fun r ↦ if r = 2 then C₂ else C₃
    let D : ℝ → ℝ := fun τ ↦ (k * (2 * τ ^ 3 + 3 * C₂ * τ ^ 2 + 6 * C₃ * τ) + 6 * C₁) / 6
    have hT_eq : genPolyT 3 C = fun τ ↦ τ ^ 2 + C₂ * τ + C₃ := by
      ext τ; simp [genPolyT_def, C, show Icc 2 3 = {2, 3} by decide]; ring
    have hD_cd : ContDiffOn ℝ 4 D s :=
      ((contDiff_const.mul (((contDiff_const.mul (contDiff_id.pow 3)).add
        (contDiff_const.mul (contDiff_id.pow 2))).add (contDiff_const.mul contDiff_id))).add
        contDiff_const).div_const 6 |>.of_le le_top |>.contDiffOn
    have hD_d : ∀ τ ∈ s, HasDerivAt D (k * genPolyT 3 C τ) τ := by
      intro τ _
      rw [hT_eq]
      have hd1 := (((hasDerivAt_poly_term 2 3 τ).add (hasDerivAt_poly_term (3 * C₂) 2 τ)).add
        ((hasDerivAt_id' τ).const_mul (6 * C₃))).const_mul k
      convert (hd1.add_const (6 * C₁)).div_const 6 using 1
      norm_num; ring
    have hgen := theorem3_generalSolution_riccati k (by omega : 1 ≤ 3) C hs_open
      hD_cd (fun τ hτ ↦ div_ne_zero (hD_ne τ hτ) (by norm_num)) hD_d ht
    have hfun :
        (fun τ ↦ 6 * (τ ^ 2 + C₂ * τ + C₃) /
          (k * (2 * τ ^ 3 + 3 * C₂ * τ ^ 2 + 6 * C₃ * τ) + 6 * C₁)) =
        fun τ ↦ genPolyT 3 C τ / D τ := by
      ext τ
      rw [hT_eq]
      dsimp only [D]
      have h6 : (6 : ℝ) ≠ 0 := by norm_num
      field_simp [h6]
    rwa [hfun]
  · -- n = 4 (corrected formula)
    intro s hs_open t ht hD_ne
    let C : ℕ → ℝ := fun r ↦ if r = 2 then C₂ else if r = 3 then C₃ else C₄
    let D : ℝ → ℝ := fun τ ↦
      (k * (3 * τ ^ 4 + 4 * C₂ * τ ^ 3 + 6 * C₃ * τ ^ 2 + 12 * C₄ * τ) + 12 * C₁) / 12
    have hT_eq : genPolyT 4 C = fun τ ↦ τ ^ 3 + C₂ * τ ^ 2 + C₃ * τ + C₄ := by
      ext τ
      have h42 : (4 : ℕ) ≠ 2 := by decide
      have h43 : (4 : ℕ) ≠ 3 := by decide
      simp [genPolyT_def, C, show Icc 2 4 = {2, 3, 4} by decide, h42, h43]; ring
    have hD_cd : ContDiffOn ℝ 5 D s :=
      ((contDiff_const.mul ((((contDiff_const.mul (contDiff_id.pow 4)).add
        (contDiff_const.mul (contDiff_id.pow 3))).add
        (contDiff_const.mul (contDiff_id.pow 2))).add (contDiff_const.mul contDiff_id))).add
        contDiff_const).div_const 12 |>.of_le le_top |>.contDiffOn
    have hD_d : ∀ τ ∈ s, HasDerivAt D (k * genPolyT 4 C τ) τ := by
      intro τ _
      rw [hT_eq]
      have hd1 := ((((hasDerivAt_poly_term 3 4 τ).add (hasDerivAt_poly_term (4 * C₂) 3 τ)).add
        (hasDerivAt_poly_term (6 * C₃) 2 τ)).add
        ((hasDerivAt_id' τ).const_mul (12 * C₄))).const_mul k
      convert (hd1.add_const (12 * C₁)).div_const 12 using 1
      norm_num; ring
    have hgen := theorem3_generalSolution_riccati k (by omega : 1 ≤ 4) C hs_open
      hD_cd (fun τ hτ ↦ div_ne_zero (hD_ne τ hτ) (by norm_num)) hD_d ht
    have hfun :
        (fun τ ↦ 12 * (τ ^ 3 + C₂ * τ ^ 2 + C₃ * τ + C₄) /
          (k * (3 * τ ^ 4 + 4 * C₂ * τ ^ 3 + 6 * C₃ * τ ^ 2 + 12 * C₄ * τ) + 12 * C₁)) =
        fun τ ↦ genPolyT 4 C τ / D τ := by
      ext τ
      rw [hT_eq]
      dsimp only [D]
      have h12 : (12 : ℝ) ≠ 0 := by norm_num
      field_simp [h12]
    rwa [hfun]

/-! ### 4. Corollary 1 Non-Vacuity Witness -/

/-- Non-vacuity witness for Corollary 1:
for `n = 2`, `k = 1`, along the explicit solution `u(t) = 2 * (t + 1) / ((t + 1)^2 + 1)` of
`R_2 = 0` on `Ioi 0`, `R_1(jetOf u t) ≠ 0`, `R_2(jetOf u t) = 0`, all three first integrals
`I_{(2;1)}, I_{(2;2)}, I_{(2;3)}` are constant on `Ioi 0`, `det(M̄_R) ≠ 0`, and the `2` rows of
the full Jacobian `M_R` are linearly independent over `ℝ`. -/
theorem corollary1_witness :
    ∃ u : ℝ → ℝ, ContDiffOn ℝ 2 u (Set.Ioi 0) ∧
      (∀ τ ∈ Set.Ioi 0, u τ ≠ 0) ∧
      (∀ τ ∈ Set.Ioi 0, riccatiPoly 1 1 (jetOf u τ) ≠ 0) ∧
      (∀ τ ∈ Set.Ioi 0, riccatiPoly 1 2 (jetOf u τ) = 0) ∧
      (∀ i ∈ Icc 1 3, ∀ t₁ ∈ Set.Ioi 0, ∀ t₂ ∈ Set.Ioi 0,
        riccatiFirstIntegral 1 2 i (jetOf u t₁) = riccatiFirstIntegral 1 2 i (jetOf u t₂)) ∧
      det (riccatiSubJacobianM 1 2 (jetOf u 1)) ≠ 0 ∧
      LinearIndependent ℝ (fun a : Fin 2 ↦ riccatiFullJacobianM 1 2 (jetOf u 1) a) := by
  let w : ℝ → ℝ := fun t ↦ (t + 1) ^ 2 + 1
  let u : ℝ → ℝ := fun t ↦ 2 * (t + 1) / w t
  have hw_pos : ∀ t : ℝ, 0 < w t := fun t ↦ by positivity
  have hu_cd : ContDiff ℝ ⊤ u :=
    (contDiff_const.mul (contDiff_id.add contDiff_const)).div
      (((contDiff_id.add contDiff_const).pow 2).add contDiff_const) fun t ↦ (hw_pos t).ne'
  have hu_cd2 : ContDiffOn ℝ 2 u (Set.Ioi 0) := (hu_cd.of_le le_top).contDiffOn
  have hw_d : ∀ t : ℝ, HasDerivAt w (2 * (t + 1)) t := fun t ↦ by
    change HasDerivAt (fun s : ℝ ↦ (s + 1) ^ 2 + 1) (2 * (t + 1)) t
    simpa using (((hasDerivAt_id' t).add_const 1).pow 2).add_const 1
  have hu_d : ∀ t : ℝ, HasDerivAt u (2 / w t - (u t) ^ 2) t := fun t ↦ by
    have hnum : HasDerivAt (fun s : ℝ ↦ 2 * (s + 1)) 2 t := by
      simpa using ((hasDerivAt_id' t).add_const 1).const_mul 2
    convert hnum.div (hw_d t) (hw_pos t).ne' using 1
    have hwt : w t ≠ 0 := (hw_pos t).ne'
    dsimp only [u, w] at hwt ⊢
    field_simp [hwt]
  have hu_ne : ∀ τ ∈ Set.Ioi (0 : ℝ), u τ ≠ 0 := fun τ (hτ : 0 < τ) ↦
    div_ne_zero (by linarith) (hw_pos τ).ne'
  have hR1 : ∀ τ ∈ Set.Ioi (0 : ℝ), riccatiPoly 1 1 (jetOf u τ) ≠ 0 := by
    intro τ _
    rw [(table1_riccati_equations 1 (jetOf u τ)).1, jetU_jetOf, jetU_jetOf,
      iteratedDeriv_zero, iteratedDeriv_one, (hu_d τ).deriv,
      show 2 / w τ - (u τ) ^ 2 + 1 * (u τ) ^ 2 = 2 / w τ by ring]
    exact div_ne_zero two_ne_zero (hw_pos τ).ne'
  have hR2 : ∀ τ ∈ Set.Ioi (0 : ℝ), riccatiPoly 1 2 (jetOf u τ) = 0 := by
    intro τ hτ
    have htab := (table2_riccati_general_solutions 1 1 1 0 0).2.1 isOpen_Ioi hτ
      (fun x _ ↦ by
        have hx : 0 < 1 * (x ^ 2 + 2 * 1 * x) + 2 * 1 := by
          nlinarith [sq_nonneg (x + 1)]
        exact hx.ne')
    have hu_eq : (fun x ↦ 2 * (x + 1) / (1 * (x ^ 2 + 2 * 1 * x) + 2 * 1)) = u := by
      ext x; dsimp only [u, w]; congr 1; ring
    rwa [hu_eq] at htab
  have hconst : ∀ i ∈ Icc 1 3, ∀ t₁ ∈ Set.Ioi (0 : ℝ), ∀ t₂ ∈ Set.Ioi (0 : ℝ),
      riccatiFirstIntegral 1 2 i (jetOf u t₁) = riccatiFirstIntegral 1 2 i (jetOf u t₂) := by
    intro i hi t₁ ht₁ t₂ ht₂
    simp only [mem_Icc] at hi
    exact riccatiFirstIntegral_const_on_solution one_ne_zero (n := 2) (by omega) hi.1 hi.2
      isOpen_Ioi isPreconnected_Ioi hu_cd2 hR1 hR2 ht₁ ht₂
  have ht1 : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
  have hdet_ne : det (riccatiSubJacobianM 1 2 (jetOf u 1)) ≠ 0 := by
    rw [det_riccatiSubJacobianM 1 (n := 2) (by omega) (hR1 1 ht1), riccatiMinusOne_def]
    exact div_ne_zero (one_div_ne_zero one_ne_zero) (pow_ne_zero _ (hR1 1 ht1))
  exact ⟨u, hu_cd2, hu_ne, hR1, hR2, hconst, hdet_ne,
    linearIndependent_riccatiFullJacobianM one_ne_zero (n := 2) (by omega) (hR1 1 ht1)⟩

end Papers.arxiv_2104_04800
