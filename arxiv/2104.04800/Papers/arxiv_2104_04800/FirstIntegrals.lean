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

public import Papers.arxiv_2104_04800.SymmetriesAndIntegrals
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ratio First Integrals and Functional Independence (Section 3)

Formalizes Section 3 (Eq. (18)–(28), and Theorem 2)
of C. Muriel and M. C. Nucci, *Generalized symmetries, first integrals, and exact solutions of
chains of differential equations* (`arXiv:2104.04800v2`):

1. **General ratio quotient identity (Eq. (18))**:
   `restrictedTotalDeriv_div_eq_zero_of_lambda` proving $\mathbf{A}_n(\rho_1 / \rho_2) = 0$
   whenever $\mathbf{A}_n(\rho_a) = \lambda \rho_a$.
2. **Ratio first integrals $I_{(n;i,j)}$ and $I_{(n;i)}$ (Eq. (19)–(21))**:
   `ratioFirstIntegral`, `firstIntegral`, `firstIntegral_eq_sum`,
   $\mathbf{A}_n(I_{(n;i,j)}) = 0$, $\mathbf{A}_n(I_{(n;i)}) = 0$,
   $\partial_t I_{(n;i)} = I_{(n;i-1)}$, iterated recursion
   `iterPartialT_firstIntegral` ($I_{(n;i-j)} = \partial_t^j I_{(n;i)}$), and constancy along
   $C^n$ solutions of $P_n = 0$ across real ($m \in \mathbb{R}$, $u_0 > 0$), integer
   ($m \in \mathbb{Z}$, $u_0 \neq 0$), and natural ($m \in \mathbb{N}$, global) domains.
3. **Functional independence of $I_{(n;2)}, \dots, I_{(n;n)}$
   (Theorem 2, Eq. (22)–(28))**:
   `subJacobianM`, `fullJacobianM`, exact Jacobian determinant
   $\det(\bar{\mathcal{M}}) = u_0 / (P_{n-1})^n$, and maximal row rank $n - 1$ across all three
   exponent domains, plus the explicit non-vacuity witness `theorem2_witness`.
-/

public section

namespace Papers.arxiv_2104_04800

open Finset Matrix

/-! ### 1. Ratio First Integrals `I_{(n;i,j)}` and `I_{(n;i)}` (Eq. (18)–(21)) -/

/-- General ratio first integral `I_{(n;i,j)} = H_{n,i} / H_{n,j} = ρ_{n,i} / ρ_{n,j}` from
Eq. (19) of `arXiv:2104.04800v2`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ratioFirstIntegral (k m : ℝ) (n i j : ℕ) (p : JetPoint) : ℝ :=
  symPolyH k m n i p / symPolyH k m n j p

theorem ratioFirstIntegral_def (k m : ℝ) (n i j : ℕ) (p : JetPoint) :
    ratioFirstIntegral k m n i j p = symPolyH k m n i p / symPolyH k m n j p := rfl

/-- Standard basis of `n - 1` first integrals `I_{(n;i)} = I_{(n;i,1)} = H_{n,i} / P_{n-1}`
from Eq. (20) of `arXiv:2104.04800v2`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def firstIntegral (k m : ℝ) (n i : ℕ) (p : JetPoint) : ℝ :=
  ratioFirstIntegral k m n i 1 p

theorem firstIntegral_def (k m : ℝ) (n i : ℕ) (p : JetPoint) :
    firstIntegral k m n i p = ratioFirstIntegral k m n i 1 p := rfl

theorem symCharacteristic_div_eq_ratioFirstIntegral (k m : ℝ) (n i j : ℕ) {p : JetPoint}
    (hu0 : 0 < jetU 0 p) (hPn1 : 0 < chainPoly k m (n - 1) p) :
    symCharacteristic k m n i p / symCharacteristic k m n j p =
      ratioFirstIntegral k m n i j p := by
  have hpre : jetU 0 p * (chainPoly k m (n - 1) p) ^ (m - 1) ≠ 0 :=
    mul_ne_zero (ne_of_gt hu0) (ne_of_gt (Real.rpow_pos_of_pos hPn1 (m - 1)))
  rw [symCharacteristic_def, symCharacteristic_def, ratioFirstIntegral_def]
  exact mul_div_mul_left _ _ hpre

theorem symCharacteristic_div_eq_ratioFirstIntegral_int (k : ℝ) (m : ℤ) (n i j : ℕ)
    {p : JetPoint} (hu0 : jetU 0 p ≠ 0) (hPn1 : chainPoly k (m : ℝ) (n - 1) p ≠ 0) :
    symCharacteristic k (m : ℝ) n i p / symCharacteristic k (m : ℝ) n j p =
      ratioFirstIntegral k (m : ℝ) n i j p := by
  have hpow : (chainPoly k (m : ℝ) (n - 1) p) ^ ((m : ℝ) - 1) ≠ 0 := by
    rw [show (m : ℝ) - 1 = ((m - 1 : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast]
    exact zpow_ne_zero _ hPn1
  rw [symCharacteristic_def, symCharacteristic_def, ratioFirstIntegral_def]
  exact mul_div_mul_left _ _ (mul_ne_zero hu0 hpow)

theorem symCharacteristic_div_eq_ratioFirstIntegral_nat (k : ℝ) (m : ℕ) (n i j : ℕ)
    {p : JetPoint} (hu0 : jetU 0 p ≠ 0) (hPn1 : chainPoly k (m : ℝ) (n - 1) p ≠ 0) :
    symCharacteristic k (m : ℝ) n i p / symCharacteristic k (m : ℝ) n j p =
      ratioFirstIntegral k (m : ℝ) n i j p := by
  simpa only [Int.cast_natCast] using
    symCharacteristic_div_eq_ratioFirstIntegral_int k (m : ℤ) n i j hu0 hPn1

theorem firstIntegral_eq_div_chainPoly (k m : ℝ) (n i : ℕ) (p : JetPoint) :
    firstIntegral k m n i p = symPolyH k m n i p / chainPoly k m (n - 1) p := by
  rw [firstIntegral, ratioFirstIntegral, symPolyH_one k m n p]

/-- Eq. (20):
`I_{(n;i)} = ∑_{r=1}^i (-1)^{r+1} / (i - r)! * t^{i-r} * (P_{n-r} / P_{n-1})`. -/
theorem firstIntegral_eq_sum (k m : ℝ) (n i : ℕ) (p : JetPoint) :
    firstIntegral k m n i p =
      ∑ r ∈ Icc 1 i,
        ((-1 : ℝ) ^ (r + 1) / ((i - r).factorial : ℝ)) * (jetT p) ^ (i - r) *
          (chainPoly k m (n - r) p / chainPoly k m (n - 1) p) := by
  rw [firstIntegral_eq_div_chainPoly k m n i p, symPolyH_def, div_eq_mul_inv, Finset.sum_mul]
  refine sum_congr rfl fun r _ ↦ ?_
  ring

/-- **Eq. (18)** — General quotient identity:
for any two jet functions `ρ₁, ρ₂ : JetPoint → ℝ` differentiable along `t` and `u_r` (`r ≤ n - 1`)
at `q = restrictJet k m n p` with `ρ₂ q ≠ 0`, if `A_n(ρ₁)(p) = lam * ρ₁ q` and
`A_n(ρ₂)(p) = lam * ρ₂ q`, then `A_n(ρ₁ / ρ₂)(p) = 0`. -/
theorem restrictedTotalDeriv_div_eq_zero_of_lambda (k m : ℝ) (n : ℕ)
    {ρ₁ ρ₂ : JetPoint → ℝ} {p : JetPoint} (lam : ℝ)
    (hρ₁_t : DifferentiableAt ℝ (fun s ↦ ρ₁ (s, (restrictJet k m n p).2))
      (restrictJet k m n p).1)
    (hρ₂_t : DifferentiableAt ℝ (fun s ↦ ρ₂ (s, (restrictJet k m n p).2))
      (restrictJet k m n p).1)
    (hρ₁_u : ∀ r ≤ n - 1, DifferentiableAt ℝ
      (fun x ↦ ρ₁ ((restrictJet k m n p).1, Function.update (restrictJet k m n p).2 r x))
      ((restrictJet k m n p).2 r))
    (hρ₂_u : ∀ r ≤ n - 1, DifferentiableAt ℝ
      (fun x ↦ ρ₂ ((restrictJet k m n p).1, Function.update (restrictJet k m n p).2 r x))
      ((restrictJet k m n p).2 r))
    (hρ₂_ne : ρ₂ (restrictJet k m n p) ≠ 0)
    (hA₁ : restrictedTotalDeriv k m n ρ₁ p = lam * ρ₁ (restrictJet k m n p))
    (hA₂ : restrictedTotalDeriv k m n ρ₂ p = lam * ρ₂ (restrictJet k m n p)) :
    restrictedTotalDeriv k m n (fun q ↦ ρ₁ q / ρ₂ q) p = 0 := by
  let q := restrictJet k m n p
  simp only [restrictedTotalDeriv_def, totalDeriv_def, partialT_def, partialU_def] at hA₁ hA₂ ⊢
  change deriv ((fun s ↦ ρ₁ (s, q.2)) / (fun s ↦ ρ₂ (s, q.2))) q.1 +
      ∑ r ∈ range (n - 1 + 1),
        q.2 (r + 1) * deriv (fun x ↦ ρ₁ (q.1, Function.update q.2 r x) /
          ρ₂ (q.1, Function.update q.2 r x)) (q.2 r) = 0
  rw [(hρ₁_t.hasDerivAt.div hρ₂_t.hasDerivAt hρ₂_ne).deriv]
  have hpu : ∀ r ∈ range (n - 1 + 1),
      q.2 (r + 1) * deriv (fun x ↦ ρ₁ (q.1, Function.update q.2 r x) /
          ρ₂ (q.1, Function.update q.2 r x)) (q.2 r) =
        ((q.2 (r + 1) * deriv (fun x ↦ ρ₁ (q.1, Function.update q.2 r x)) (q.2 r)) * ρ₂ q -
          ρ₁ q * (q.2 (r + 1) * deriv (fun x ↦ ρ₂ (q.1, Function.update q.2 r x)) (q.2 r))) /
          (ρ₂ q) ^ 2 := by
    intro r hr
    have hr_le : r ≤ n - 1 := Nat.lt_succ_iff.mp (mem_range.mp hr)
    have h0 : ρ₂ (q.1, Function.update q.2 r (q.2 r)) ≠ 0 := by
      simpa [Function.update_eq_self] using hρ₂_ne
    have hdu := ((hρ₁_u r hr_le).hasDerivAt.div (hρ₂_u r hr_le).hasDerivAt h0).deriv
    simp only [Function.update_eq_self] at hdu
    change q.2 (r + 1) *
      deriv ((fun x ↦ ρ₁ (q.1, Function.update q.2 r x)) /
        (fun x ↦ ρ₂ (q.1, Function.update q.2 r x))) (q.2 r) = _
    rw [hdu]
    ring
  rw [sum_congr rfl hpu]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← add_mul, mul_eq_zero]
  left
  have hlin :
      (deriv (fun s ↦ ρ₁ (s, q.2)) q.1 * ρ₂ q - ρ₁ q * deriv (fun s ↦ ρ₂ (s, q.2)) q.1) +
        ∑ r ∈ range (n - 1 + 1),
          ((q.2 (r + 1) * deriv (fun x ↦ ρ₁ (q.1, Function.update q.2 r x)) (q.2 r)) * ρ₂ q -
            ρ₁ q * (q.2 (r + 1) * deriv (fun x ↦ ρ₂ (q.1, Function.update q.2 r x)) (q.2 r))) =
        (deriv (fun s ↦ ρ₁ (s, q.2)) q.1 +
          ∑ r ∈ range (n - 1 + 1),
            q.2 (r + 1) * deriv (fun x ↦ ρ₁ (q.1, Function.update q.2 r x)) (q.2 r)) * ρ₂ q -
        ρ₁ q * (deriv (fun s ↦ ρ₂ (s, q.2)) q.1 +
          ∑ r ∈ range (n - 1 + 1),
            q.2 (r + 1) * deriv (fun x ↦ ρ₂ (q.1, Function.update q.2 r x)) (q.2 r)) := by
    rw [sum_sub_distrib, ← sum_mul, ← mul_sum]
    ring
  rw [hlin, hA₁, hA₂]
  ring

private lemma restrictedTotalDeriv_ratioFirstIntegral_aux (k m : ℝ) {n i j : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ n) (_hj1 : 1 ≤ j) (_hjn : j ≤ n) {p : JetPoint}
    (hHi_diff :
      DifferentiableAt ℝ (fun s ↦ symPolyH k m n i (s, (restrictJet k m n p).2))
        (restrictJet k m n p).1 ∧
      ∀ r < n, DifferentiableAt ℝ
        (fun x ↦ symPolyH k m n i ((restrictJet k m n p).1,
          Function.update (restrictJet k m n p).2 r x)) ((restrictJet k m n p).2 r))
    (hHj_diff :
      DifferentiableAt ℝ (fun s ↦ symPolyH k m n j (s, (restrictJet k m n p).2))
        (restrictJet k m n p).1 ∧
      ∀ r < n, DifferentiableAt ℝ
        (fun x ↦ symPolyH k m n j ((restrictJet k m n p).1,
          Function.update (restrictJet k m n p).2 r x)) ((restrictJet k m n p).2 r))
    (hHj : symPolyH k m n j p ≠ 0)
    (hAi : restrictedTotalDeriv k m n (symPolyH k m n i) p =
      -k * (jetU 0 p) ^ m * symPolyH k m n i p)
    (hAj : restrictedTotalDeriv k m n (symPolyH k m n j) p =
      -k * (jetU 0 p) ^ m * symPolyH k m n j p) :
    restrictedTotalDeriv k m n (ratioFirstIntegral k m n i j) p = 0 := by
  have hn : 1 ≤ n := hi1.trans hin
  let q := restrictJet k m n p
  have hq_agree : ∀ r ≤ n - 1, q.2 r = p.2 r := fun r hr ↦
    Function.update_of_ne (by omega) _ p.2
  have hHi_q : symPolyH k m n i q = symPolyH k m n i p :=
    hasJetOrder_symPolyH k m n i p.1 _ _ hq_agree
  have hHj_q : symPolyH k m n j q = symPolyH k m n j p :=
    hasJetOrder_symPolyH k m n j p.1 _ _ hq_agree
  exact restrictedTotalDeriv_div_eq_zero_of_lambda k m n (-k * (jetU 0 p) ^ m)
    hHi_diff.1 hHj_diff.1 (fun r hr ↦ hHi_diff.2 r (by omega))
    (fun r hr ↦ hHj_diff.2 r (by omega)) (by rwa [hHj_q])
    (by rwa [hHi_q]) (by rwa [hHj_q])

/-- Eq. (18): `A_n(I_{(n;i,j)}) = 0` on `{u_0 > 0, H_{n,j} ≠ 0}`. -/
theorem restrictedTotalDeriv_ratioFirstIntegral (k m : ℝ) {n i j : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    {p : JetPoint} (hu0 : 0 < jetU 0 p) (hHj : symPolyH k m n j p ≠ 0) :
    restrictedTotalDeriv k m n (ratioFirstIntegral k m n i j) p = 0 := by
  have hn : 1 ≤ n := hi1.trans hin
  have hq0 : 0 < jetU 0 (restrictJet k m n p) := by
    simp only [restrictJet_def, jetU_mk, Function.update_of_ne (by omega : (0 : ℕ) ≠ n)]
    exact hu0
  exact restrictedTotalDeriv_ratioFirstIntegral_aux k m hi1 hin hj1 hjn
    (symPolyH_differentiableAt_coords k m hn i hq0)
    (symPolyH_differentiableAt_coords k m hn j hq0) hHj
    (restrictedTotalDeriv_symPolyH k m hi1 hin hu0)
    (restrictedTotalDeriv_symPolyH k m hj1 hjn hu0)

/-- Eq. (18) for integer exponents `m : ℤ` on `{u_0 ≠ 0, H_{n,j} ≠ 0}`. -/
theorem restrictedTotalDeriv_ratioFirstIntegral_int (k : ℝ) (m : ℤ) {n i j : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    {p : JetPoint} (hu0 : jetU 0 p ≠ 0) (hHj : symPolyH k (m : ℝ) n j p ≠ 0) :
    restrictedTotalDeriv k (m : ℝ) n (ratioFirstIntegral k (m : ℝ) n i j) p = 0 := by
  have hn : 1 ≤ n := hi1.trans hin
  have hq0 : jetU 0 (restrictJet k (m : ℝ) n p) ≠ 0 := by
    simp only [restrictJet_def, jetU_mk, Function.update_of_ne (by omega : (0 : ℕ) ≠ n)]
    exact hu0
  exact restrictedTotalDeriv_ratioFirstIntegral_aux k (m : ℝ) hi1 hin hj1 hjn
    (symPolyH_int_differentiableAt_coords k m hn i hq0)
    (symPolyH_int_differentiableAt_coords k m hn j hq0) hHj
    (restrictedTotalDeriv_symPolyH_int k m hi1 hin hu0)
    (restrictedTotalDeriv_symPolyH_int k m hj1 hjn hu0)

/-- Global Eq. (18) for natural exponents `m : ℕ` on `{H_{n,j} ≠ 0}`
(no `u_0 ≠ 0` hypothesis needed). -/
theorem restrictedTotalDeriv_ratioFirstIntegral_nat (k : ℝ) (m : ℕ) {n i j : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    {p : JetPoint} (hHj : symPolyH k (m : ℝ) n j p ≠ 0) :
    restrictedTotalDeriv k (m : ℝ) n (ratioFirstIntegral k (m : ℝ) n i j) p = 0 := by
  have hn : 1 ≤ n := hi1.trans hin
  exact restrictedTotalDeriv_ratioFirstIntegral_aux k (m : ℝ) hi1 hin hj1 hjn
    (symPolyH_nat_differentiableAt_coords k m hn i _)
    (symPolyH_nat_differentiableAt_coords k m hn j _) hHj
    (restrictedTotalDeriv_symPolyH_nat k m hi1 hin p)
    (restrictedTotalDeriv_symPolyH_nat k m hj1 hjn p)

/-- `A_n(I_{(n;i)}) = 0` on `{u_0 > 0, P_{n-1} ≠ 0}` for `1 ≤ i ≤ n`. -/
theorem restrictedTotalDeriv_firstIntegral (k m : ℝ) {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n)
    {p : JetPoint} (hu0 : 0 < jetU 0 p) (hPn1 : chainPoly k m (n - 1) p ≠ 0) :
    restrictedTotalDeriv k m n (firstIntegral k m n i) p = 0 := by
  have hn : 1 ≤ n := hi1.trans hin
  have hH1 : symPolyH k m n 1 p ≠ 0 := by rwa [symPolyH_one k m n p]
  exact restrictedTotalDeriv_ratioFirstIntegral k m hi1 hin (le_refl 1) hn hu0 hH1

/-- `A_n(I_{(n;i)}) = 0` for integer `m : ℤ` on `{u_0 ≠ 0, P_{n-1} ≠ 0}` for `1 ≤ i ≤ n`. -/
theorem restrictedTotalDeriv_firstIntegral_int (k : ℝ) (m : ℤ) {n i : ℕ} (hi1 : 1 ≤ i)
    (hin : i ≤ n) {p : JetPoint} (hu0 : jetU 0 p ≠ 0)
    (hPn1 : chainPoly k (m : ℝ) (n - 1) p ≠ 0) :
    restrictedTotalDeriv k (m : ℝ) n (firstIntegral k (m : ℝ) n i) p = 0 := by
  have hn : 1 ≤ n := hi1.trans hin
  have hH1 : symPolyH k (m : ℝ) n 1 p ≠ 0 := by rwa [symPolyH_one k (m : ℝ) n p]
  exact restrictedTotalDeriv_ratioFirstIntegral_int k m hi1 hin (le_refl 1) hn hu0 hH1

/-- Global `A_n(I_{(n;i)}) = 0` for natural `m : ℕ` on `{P_{n-1} ≠ 0}` for `1 ≤ i ≤ n`
(valid even when `u_0 = 0`). -/
theorem restrictedTotalDeriv_firstIntegral_nat (k : ℝ) (m : ℕ) {n i : ℕ} (hi1 : 1 ≤ i)
    (hin : i ≤ n) {p : JetPoint} (hPn1 : chainPoly k (m : ℝ) (n - 1) p ≠ 0) :
    restrictedTotalDeriv k (m : ℝ) n (firstIntegral k (m : ℝ) n i) p = 0 := by
  have hn : 1 ≤ n := hi1.trans hin
  have hH1 : symPolyH k (m : ℝ) n 1 p ≠ 0 := by rwa [symPolyH_one k (m : ℝ) n p]
  exact restrictedTotalDeriv_ratioFirstIntegral_nat k m hi1 hin (le_refl 1) hn hH1

/-- Eq. (21): `∂_t(I_{(n;i)}) = I_{(n;i-1)}` for `2 < i`. -/
theorem partialT_firstIntegral (k m : ℝ) (n : ℕ) {i : ℕ} (hi : 2 < i) (p : JetPoint) :
    partialT (firstIntegral k m n i) p = firstIntegral k m n (i - 1) p := by
  have hfun : (fun s ↦ firstIntegral k m n i (s, p.2)) =
      fun s ↦ symPolyH k m n i (s, p.2) / chainPoly k m (n - 1) p := by
    ext s
    rw [firstIntegral_eq_div_chainPoly k m n i, chainPoly_indep_t k m (n - 1) s p.1 p.2]
  rw [firstIntegral_eq_div_chainPoly k m n (i - 1) p, partialT_def, hfun, deriv_div_const]
  have hH := partialT_symPolyH k m n (by omega : 1 < i) p
  rw [partialT_def] at hH
  rw [hH]

/-- Iterated Eq. (21): `∂_t^j(I_{(n;i)}) = I_{(n;i-j)}` whenever `j + 2 ≤ i`.
Taking `i = n` and `j = n - r` gives `I_{(n;r)} = ∂_t^{n-r}(I_{(n;n)})` for `2 ≤ r ≤ n`. -/
theorem iterPartialT_firstIntegral (k m : ℝ) (n : ℕ) {i j : ℕ} (hji : j + 2 ≤ i) (p : JetPoint) :
    (Nat.iterate partialT j (firstIntegral k m n i)) p = firstIntegral k m n (i - j) p := by
  induction j generalizing p with
  | zero => simp
  | succ j ih =>
    have hfn : Nat.iterate partialT j (firstIntegral k m n i) = firstIntegral k m n (i - j) :=
      funext fun q ↦ ih (by omega) q
    rw [Function.iterate_succ_apply', hfn, partialT_firstIntegral k m n (by omega : 2 < i - j) p]
    rfl

private lemma hasDerivAt_firstIntegral_jetOf_of_isOpen {k m : ℝ} (V : Set ℝ) (hV : IsOpen V)
    (hcd : ∀ d t, ContDiffOn ℝ ⊤
      (fun x : Fin (d + 1) → ℝ ↦
        chainPoly k m d (t, fun r ↦ if h : r ≤ d then x ⟨r, Nat.lt_succ_of_le h⟩ else 0))
      {x | x 0 ∈ V})
    {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n)
    {φ : ℝ → ℝ} {t : ℝ} (hφ : ContDiffAt ℝ n φ t)
    (huV : φ t ∈ V) (hPn1 : chainPoly k m (n - 1) (jetOf φ t) ≠ 0)
    (hA : restrictedTotalDeriv k m n (firstIntegral k m n i) (jetOf φ t) = 0)
    (hPn : chainPoly k m n (jetOf φ t) = 0) :
    HasDerivAt (fun s ↦ firstIntegral k m n i (jetOf φ s)) 0 t := by
  have hn : 1 ≤ n := hi1.trans hin
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hdim : d + 1 - 1 = d := Nat.add_sub_cancel d 1
  let f : ℝ × (Fin (d + 1) → ℝ) → ℝ :=
    fun q ↦ symPolyH k m (d + 1) i (q.1, fun r ↦ if h : r < d + 1 then q.2 ⟨r, h⟩ else 0) /
      chainPoly k m d (q.1, fun r ↦ if h : r < d + 1 then q.2 ⟨r, h⟩ else 0)
  have hFf : ∀ p : JetPoint, firstIntegral k m (d + 1) i p =
      f (p.1, fun a : Fin (d + 1) ↦ p.2 a.1) := by
    intro p
    rw [firstIntegral_eq_div_chainPoly k m (d + 1) i p, hdim]
    dsimp only [f]
    congr 1
    · refine hasJetOrder_symPolyH k m (d + 1) i p.1 _ _ fun r hr ↦ ?_
      rw [hdim] at hr
      simp [Nat.lt_succ_of_le hr]
    · refine hasJetOrder_chainPoly k m d p.1 _ _ fun r hr ↦ ?_
      simp [Nat.lt_succ_of_le hr]
  let U : Set (ℝ × (Fin (d + 1) → ℝ)) := {q | q.2 0 ∈ V}
  have hopen : IsOpen U := hV.preimage ((continuous_apply 0).comp continuous_snd)
  let q₀ : ℝ × (Fin (d + 1) → ℝ) := (t, fun a : Fin (d + 1) ↦ iteratedDeriv a.1 φ t)
  have hq₀ : q₀ ∈ U := by simpa [U, q₀] using huV
  have hcd_H : ContDiffOn ℝ ⊤
      (fun q : ℝ × (Fin (d + 1) → ℝ) ↦
        symPolyH k m (d + 1) i (q.1, fun r ↦ if h : r < d + 1 then q.2 ⟨r, h⟩ else 0)) U := by
    let proj : ℝ × (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ := fun q a ↦ q.2 a
    have hproj_cd : ContDiff ℝ ⊤ proj := contDiff_snd
    have h1 : ContDiffOn ℝ ⊤
        (fun p : ℝ × (Fin (d + 1) → ℝ) ↦
          symPolyH k m (d + 1) i (p.1, fun r ↦ if h : r < d + 1 then p.2 ⟨r, h⟩ else 0))
        {q | q.2 ⟨0, Nat.succ_pos d⟩ ∈ V} := by
      have hcd_term : ∀ j ∈ Icc 1 i,
          ContDiffOn ℝ ⊤
            (fun q : ℝ × (Fin (d + 1) → ℝ) ↦
              ((-1 : ℝ) ^ (j + 1) / ((i - j).factorial : ℝ)) * (q.1) ^ (i - j) *
                chainPoly k m (d + 1 - j)
                  (q.1, fun r ↦ if h : r < d + 1 then q.2 ⟨r, h⟩ else 0))
            {q | q.2 ⟨0, Nat.succ_pos d⟩ ∈ V} := by
        intro j hj
        have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
        have hcoeff : ContDiffOn ℝ ⊤
            (fun q : ℝ × (Fin (d + 1) → ℝ) ↦
              ((-1 : ℝ) ^ (j + 1) / ((i - j).factorial : ℝ)) * (q.1) ^ (i - j))
            {q | q.2 ⟨0, Nat.succ_pos d⟩ ∈ V} :=
          contDiffOn_const.mul ((contDiff_fst.pow (i - j)).contDiffOn)
        let subproj : ℝ × (Fin (d + 1) → ℝ) → Fin (d + 1 - j + 1) → ℝ :=
          fun q a ↦ q.2 ⟨a.1, by omega⟩
        have hsubproj_cd : ContDiff ℝ ⊤ subproj :=
          contDiff_pi.2 fun a ↦
            (ContinuousLinearMap.proj (R := ℝ) (ι := Fin (d + 1)) (φ := fun _ ↦ ℝ)
              ⟨a.1, by omega⟩).contDiff.comp contDiff_snd
        have hsub1 : ContDiffOn ℝ ⊤
            (fun p : ℝ × (Fin (d + 1 - j + 1) → ℝ) ↦
              chainPoly k m (d + 1 - j)
                (p.1, fun r ↦ if h : r ≤ d + 1 - j then
                  p.2 ⟨r, Nat.lt_succ_of_le h⟩ else 0))
            (Set.univ ×ˢ {x : Fin (d + 1 - j + 1) → ℝ | x 0 ∈ V}) := by
          have h_indep :
              (fun p : ℝ × (Fin (d + 1 - j + 1) → ℝ) ↦
                chainPoly k m (d + 1 - j)
                  (p.1, fun r ↦ if h : r ≤ d + 1 - j then
                    p.2 ⟨r, Nat.lt_succ_of_le h⟩ else 0)) =
              (fun x : Fin (d + 1 - j + 1) → ℝ ↦
                chainPoly k m (d + 1 - j)
                  (0, fun r ↦ if h : r ≤ d + 1 - j then
                    x ⟨r, Nat.lt_succ_of_le h⟩ else 0)) ∘ Prod.snd := by
            ext p; exact chainPoly_indep_t k m (d + 1 - j) p.1 0 _
          rw [h_indep]
          exact (hcd (d + 1 - j) 0).comp contDiffOn_snd fun _ h ↦ h.2
        have hP_cd : ContDiffOn ℝ ⊤
            (fun q : ℝ × (Fin (d + 1) → ℝ) ↦
              chainPoly k m (d + 1 - j)
                (q.1, fun r ↦ if h : r ≤ d + 1 - j then
                  subproj q ⟨r, Nat.lt_succ_of_le h⟩ else 0))
            {q | q.2 ⟨0, Nat.succ_pos d⟩ ∈ V} :=
          hsub1.comp (contDiffOn_fst.prodMk hsubproj_cd.contDiffOn) fun _ hq ↦ ⟨trivial, hq⟩
        have hP_congr : ContDiffOn ℝ ⊤
            (fun q : ℝ × (Fin (d + 1) → ℝ) ↦
              chainPoly k m (d + 1 - j)
                (q.1, fun r ↦ if h : r < d + 1 then q.2 ⟨r, h⟩ else 0))
            {q | q.2 ⟨0, Nat.succ_pos d⟩ ∈ V} :=
          hP_cd.congr fun q _ ↦ hasJetOrder_chainPoly k m (d + 1 - j) q.1 _ _ fun r hr ↦ by
            simp [hr, show r < d + 1 by omega, subproj]
        exact hcoeff.mul hP_congr
      exact (ContDiffOn.sum hcd_term).congr fun q _ ↦ by rw [symPolyH_def, jetT_def]
    exact h1
  have hcd_P : ContDiffOn ℝ ⊤
      (fun q : ℝ × (Fin (d + 1) → ℝ) ↦
        chainPoly k m d (q.1, fun r ↦ if h : r < d + 1 then q.2 ⟨r, h⟩ else 0)) U := by
    have h1 : ContDiffOn ℝ ⊤
        (fun x : Fin (d + 1) → ℝ ↦
          chainPoly k m d (0, fun r ↦ if h : r ≤ d then x ⟨r, Nat.lt_succ_of_le h⟩ else 0))
        {x : Fin (d + 1) → ℝ | x 0 ∈ V} :=
      hcd d 0
    have hcomp := h1.comp contDiffOn_snd fun _ (hq : _ ∈ U) ↦ hq
    refine hcomp.congr fun q _ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [chainPoly_indep_t k m d q.1 0]
    refine hasJetOrder_chainPoly k m d 0 _ _ fun r hr ↦ ?_
    simp [hr, Nat.lt_succ_of_le hr]
  have hP_q₀_ne :
      chainPoly k m d (q₀.1, fun r ↦ if h : r < d + 1 then q₀.2 ⟨r, h⟩ else 0) ≠ 0 := by
    have heq : chainPoly k m d (q₀.1, fun r ↦ if h : r < d + 1 then q₀.2 ⟨r, h⟩ else 0) =
        chainPoly k m d (jetOf φ t) :=
      hasJetOrder_chainPoly k m d t _ _ fun r hr ↦ by simp [Nat.lt_succ_of_le hr, q₀]
    rw [hdim] at hPn1
    rwa [heq]
  have hf_diff : DifferentiableAt ℝ f q₀ :=
    ((hcd_H.contDiffAt (hopen.mem_nhds hq₀)).div
      (hcd_P.contDiffAt (hopen.mem_nhds hq₀)) hP_q₀_ne).differentiableAt (by simp)
  have hφ_deriv : ∀ r ≤ d, DifferentiableAt ℝ (iteratedDeriv r φ) t := by
    intro r hr
    have hw := (hφ.contDiffWithinAt (s := Set.univ)).differentiableWithinAt_iteratedDerivWithin
      (m := r) (by exact_mod_cast (by omega : r < d + 1)) (by simp)
    exact differentiableWithinAt_univ.mp (by simpa using hw)
  have hchain := hasDerivAt_comp_jetOf (r := d) (f := f) hFf hf_diff hφ_deriv
  have hzero : totalDeriv d (firstIntegral k m (d + 1) i) (jetOf φ t) = 0 := by
    rw [← hdim, ← restrictedTotalDeriv_eq_totalDeriv_of_chainPoly_eq_zero hPn]
    exact hA
  rwa [hzero] at hchain

/-- Trajectory derivative of `t ↦ I_{(n;i)}(jetOf φ t)` along a `C^n` curve `φ` with `φ(t) > 0`
and `P_{n-1}(jetOf φ t) ≠ 0` vanishes wherever `P_n(jetOf φ t) = 0`. -/
theorem hasDerivAt_firstIntegral_jetOf (k m : ℝ) {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n)
    {φ : ℝ → ℝ} {t : ℝ} (hφ : ContDiffAt ℝ n φ t)
    (hu0 : 0 < φ t) (hPn1 : chainPoly k m (n - 1) (jetOf φ t) ≠ 0)
    (hPn : chainPoly k m n (jetOf φ t) = 0) :
    HasDerivAt (fun s ↦ firstIntegral k m n i (jetOf φ s)) 0 t :=
  hasDerivAt_firstIntegral_jetOf_of_isOpen (Set.Ioi 0) isOpen_Ioi (chainPoly_contDiffOn k m)
    hi1 hin hφ hu0 hPn1
    (restrictedTotalDeriv_firstIntegral k m hi1 hin (by simpa [jetU_def, jetOf_def] using hu0)
      hPn1)
    hPn

/-- Trajectory derivative of `t ↦ I_{(n;i)}(jetOf φ t)` for integer `m : ℤ` along a `C^n` curve
`φ` with `φ(t) ≠ 0` and `P_{n-1}(jetOf φ t) ≠ 0` wherever `P_n(jetOf φ t) = 0`. -/
theorem hasDerivAt_firstIntegral_jetOf_int (k : ℝ) (m : ℤ) {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n)
    {φ : ℝ → ℝ} {t : ℝ} (hφ : ContDiffAt ℝ n φ t)
    (hu0 : φ t ≠ 0) (hPn1 : chainPoly k (m : ℝ) (n - 1) (jetOf φ t) ≠ 0)
    (hPn : chainPoly k (m : ℝ) n (jetOf φ t) = 0) :
    HasDerivAt (fun s ↦ firstIntegral k (m : ℝ) n i (jetOf φ s)) 0 t :=
  hasDerivAt_firstIntegral_jetOf_of_isOpen {x : ℝ | x ≠ 0} isOpen_ne
    (chainPoly_int_contDiffOn k m) hi1 hin hφ hu0 hPn1
    (restrictedTotalDeriv_firstIntegral_int k m hi1 hin
      (by simpa [jetU_def, jetOf_def] using hu0) hPn1)
    hPn

/-- Trajectory derivative of `t ↦ I_{(n;i)}(jetOf φ t)` for natural `m : ℕ` along any `C^n` curve
`φ` with `P_{n-1}(jetOf φ t) ≠ 0` wherever `P_n(jetOf φ t) = 0` (no `φ(t) ≠ 0` needed). -/
theorem hasDerivAt_firstIntegral_jetOf_nat (k : ℝ) (m : ℕ) {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n)
    {φ : ℝ → ℝ} {t : ℝ} (hφ : ContDiffAt ℝ n φ t)
    (hPn1 : chainPoly k (m : ℝ) (n - 1) (jetOf φ t) ≠ 0)
    (hPn : chainPoly k (m : ℝ) n (jetOf φ t) = 0) :
    HasDerivAt (fun s ↦ firstIntegral k (m : ℝ) n i (jetOf φ s)) 0 t :=
  hasDerivAt_firstIntegral_jetOf_of_isOpen Set.univ isOpen_univ
    (fun d t ↦ by
      have hset : {x : Fin (d + 1) → ℝ | x 0 ∈ (Set.univ : Set ℝ)} = Set.univ := by ext x; simp
      rw [hset]
      exact (chainPoly_nat_contDiff k m d t).contDiffOn)
    hi1 hin hφ (Set.mem_univ _) hPn1
    (restrictedTotalDeriv_firstIntegral_nat k m hi1 hin hPn1) hPn

/-- **Constancy of `I_{(n;i)}` along solutions of `P_n = 0`**:
If `φ : ℝ → ℝ` is `C^n` on an open connected interval `s` with `φ(t) > 0`, `P_{n-1}(jetOf φ t) ≠ 0`,
and `P_n(jetOf φ t) = 0` for all `t ∈ s`, then `t ↦ I_{(n;i)}(jetOf φ t)` is constant on `s`. -/
theorem firstIntegral_const_on_solution (k m : ℝ) {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n)
    {s : Set ℝ} (hs_open : IsOpen s) (hs_conn : IsPreconnected s)
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ n φ s)
    (hu0 : ∀ t ∈ s, 0 < φ t) (hPn1 : ∀ t ∈ s, chainPoly k m (n - 1) (jetOf φ t) ≠ 0)
    (hPn : ∀ t ∈ s, chainPoly k m n (jetOf φ t) = 0)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    firstIntegral k m n i (jetOf φ t₁) = firstIntegral k m n i (jetOf φ t₂) :=
  hs_open.is_const_of_deriv_eq_zero (f := fun t ↦ firstIntegral k m n i (jetOf φ t)) hs_conn
    (fun t ht ↦ (hasDerivAt_firstIntegral_jetOf k m hi1 hin
      (hφ.contDiffAt (hs_open.mem_nhds ht)) (hu0 t ht) (hPn1 t ht)
      (hPn t ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hasDerivAt_firstIntegral_jetOf k m hi1 hin
      (hφ.contDiffAt (hs_open.mem_nhds ht)) (hu0 t ht) (hPn1 t ht) (hPn t ht)).deriv)
    ht₁ ht₂

/-- **Constancy of `I_{(n;i)}` along solutions of `P_n = 0`** for integer exponents `m : ℤ`
on `{φ(t) ≠ 0, P_{n-1}(jetOf φ t) ≠ 0}`. -/
theorem firstIntegral_const_on_solution_int (k : ℝ) (m : ℤ) {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n)
    {s : Set ℝ} (hs_open : IsOpen s) (hs_conn : IsPreconnected s)
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ n φ s)
    (hu0 : ∀ t ∈ s, φ t ≠ 0) (hPn1 : ∀ t ∈ s, chainPoly k (m : ℝ) (n - 1) (jetOf φ t) ≠ 0)
    (hPn : ∀ t ∈ s, chainPoly k (m : ℝ) n (jetOf φ t) = 0)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    firstIntegral k (m : ℝ) n i (jetOf φ t₁) = firstIntegral k (m : ℝ) n i (jetOf φ t₂) :=
  hs_open.is_const_of_deriv_eq_zero (f := fun t ↦ firstIntegral k (m : ℝ) n i (jetOf φ t)) hs_conn
    (fun t ht ↦ (hasDerivAt_firstIntegral_jetOf_int k m hi1 hin
      (hφ.contDiffAt (hs_open.mem_nhds ht)) (hu0 t ht) (hPn1 t ht)
      (hPn t ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hasDerivAt_firstIntegral_jetOf_int k m hi1 hin
      (hφ.contDiffAt (hs_open.mem_nhds ht)) (hu0 t ht) (hPn1 t ht) (hPn t ht)).deriv)
    ht₁ ht₂

/-- **Constancy of `I_{(n;i)}` along solutions of `P_n = 0`** for natural exponents `m : ℕ`
on `{P_{n-1}(jetOf φ t) ≠ 0}` (no `φ(t) ≠ 0` hypothesis needed). -/
theorem firstIntegral_const_on_solution_nat (k : ℝ) (m : ℕ) {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n)
    {s : Set ℝ} (hs_open : IsOpen s) (hs_conn : IsPreconnected s)
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ n φ s)
    (hPn1 : ∀ t ∈ s, chainPoly k (m : ℝ) (n - 1) (jetOf φ t) ≠ 0)
    (hPn : ∀ t ∈ s, chainPoly k (m : ℝ) n (jetOf φ t) = 0)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    firstIntegral k (m : ℝ) n i (jetOf φ t₁) = firstIntegral k (m : ℝ) n i (jetOf φ t₂) :=
  hs_open.is_const_of_deriv_eq_zero (f := fun t ↦ firstIntegral k (m : ℝ) n i (jetOf φ t)) hs_conn
    (fun t ht ↦ (hasDerivAt_firstIntegral_jetOf_nat k m hi1 hin
      (hφ.contDiffAt (hs_open.mem_nhds ht)) (hPn1 t ht)
      (hPn t ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hasDerivAt_firstIntegral_jetOf_nat k m hi1 hin
      (hφ.contDiffAt (hs_open.mem_nhds ht)) (hPn1 t ht) (hPn t ht)).deriv)
    ht₁ ht₂

/-! ### 2. Functional Independence of `I_{(n;2)}, ..., I_{(n;n)}` (Theorem 2, Eq. (22)–(28)) -/

/-- `(n - 1) × (n - 1)` Jacobian submatrix
`M̄ = ∂(I_{(n;2)}, ..., I_{(n;n)}) / ∂(u_1, ..., u_{n-1})`
from Eq. (22)–(28) of `arXiv:2104.04800v2`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def subJacobianM (k m : ℝ) (n : ℕ) (p : JetPoint) :
    Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
  Matrix.of fun a b ↦ partialU (b.1 + 1) (firstIntegral k m n (a.1 + 2)) p

/-- `(n - 1) × (n + 1)` full Jacobian matrix
`M = ∂(I_{(n;2)}, ..., I_{(n;n)}) / ∂(t, u_0, u_1, ..., u_{n-1})` from Eq. (22) of
`arXiv:2104.04800v2`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def fullJacobianM (k m : ℝ) (n : ℕ) (p : JetPoint) :
    Matrix (Fin (n - 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun a j ↦
    if j.1 = 0 then partialT (firstIntegral k m n (a.1 + 2)) p
    else partialU (j.1 - 1) (firstIntegral k m n (a.1 + 2)) p

private lemma partialU_chainPoly_div_aux (k m : ℝ) (n q c : ℕ) {p : JetPoint}
    (hq_diff : DifferentiableAt ℝ (fun x ↦ chainPoly k m q (p.1, Function.update p.2 c x)) (p.2 c))
    (hPn1_diff : DifferentiableAt ℝ
      (fun x ↦ chainPoly k m (n - 1) (p.1, Function.update p.2 c x)) (p.2 c))
    (hPn1 : chainPoly k m (n - 1) p ≠ 0) :
    partialU c (fun r ↦ chainPoly k m q r / chainPoly k m (n - 1) r) p =
      (partialU c (chainPoly k m q) p * chainPoly k m (n - 1) p -
        chainPoly k m q p * partialU c (chainPoly k m (n - 1)) p) /
        (chainPoly k m (n - 1) p) ^ 2 := by
  have h0 : chainPoly k m (n - 1) (p.1, Function.update p.2 c (p.2 c)) ≠ 0 := by
    simpa [Function.update_eq_self] using hPn1
  rw [partialU_def]
  have hdu := (hq_diff.hasDerivAt.div hPn1_diff.hasDerivAt h0).deriv
  simp only [Function.update_eq_self] at hdu
  change deriv ((fun x ↦ chainPoly k m q (p.1, Function.update p.2 c x)) /
    (fun x ↦ chainPoly k m (n - 1) (p.1, Function.update p.2 c x))) (p.2 c) = _
  exact hdu

private lemma subJacobianM_entry_eq_sum_aux (k m : ℝ) (n : ℕ) (a b : Fin (n - 1)) {p : JetPoint}
    (hdiff : ∀ d, DifferentiableAt ℝ
      (fun x ↦ chainPoly k m d (p.1, Function.update p.2 (b.1 + 1) x)) (p.2 (b.1 + 1)))
    (hPn1 : chainPoly k m (n - 1) p ≠ 0) :
    subJacobianM k m n p a b =
      ∑ c ∈ Icc 0 a.1,
        ((p.1) ^ (a.1 - c) / ((a.1 - c).factorial : ℝ)) *
          ((-1 : ℝ) ^ (c + 1) *
            partialU (b.1 + 1)
              (fun r ↦ chainPoly k m (n - c - 2) r / chainPoly k m (n - 1) r) p) := by
  have hfun : (fun x ↦ firstIntegral k m n (a.1 + 2) (p.1, Function.update p.2 (b.1 + 1) x)) =
      ∑ r ∈ Icc 1 (a.1 + 2), fun x ↦
        (((-1 : ℝ) ^ (r + 1) / ((a.1 + 2 - r).factorial : ℝ)) * (p.1) ^ (a.1 + 2 - r)) *
          (chainPoly k m (n - r) (p.1, Function.update p.2 (b.1 + 1) x) /
            chainPoly k m (n - 1) (p.1, Function.update p.2 (b.1 + 1) x)) := by
    ext x
    rw [firstIntegral_eq_sum k m n (a.1 + 2)]
    simp [jetT_def]
  have hdiff_quot : ∀ r : ℕ,
      DifferentiableAt ℝ
        (fun x ↦ chainPoly k m (n - r) (p.1, Function.update p.2 (b.1 + 1) x) /
          chainPoly k m (n - 1) (p.1, Function.update p.2 (b.1 + 1) x)) (p.2 (b.1 + 1)) := by
    intro r
    have h0 : chainPoly k m (n - 1) (p.1, Function.update p.2 (b.1 + 1) (p.2 (b.1 + 1))) ≠ 0 := by
      simpa [Function.update_eq_self] using hPn1
    exact (hdiff (n - r)).div (hdiff (n - 1)) h0
  simp only [subJacobianM, partialU_def, Matrix.of_apply]
  rw [hfun, deriv_sum (fun r _ ↦ (hdiff_quot r).const_mul _)]
  have hsplit : Icc 1 (a.1 + 2) = insert 1 (Icc 2 (a.1 + 2)) := by
    ext r; simp only [mem_Icc, mem_insert]; omega
  rw [hsplit, sum_insert (by simp)]
  have h_r1 :
      deriv (fun x ↦
        (((-1 : ℝ) ^ (1 + 1) / ((a.1 + 2 - 1).factorial : ℝ)) * (p.1) ^ (a.1 + 2 - 1)) *
          (chainPoly k m (n - 1) (p.1, Function.update p.2 (b.1 + 1) x) /
            chainPoly k m (n - 1) (p.1, Function.update p.2 (b.1 + 1) x))) (p.2 (b.1 + 1)) = 0 := by
    rw [deriv_const_mul_field]
    have hev :
        (fun x ↦ chainPoly k m (n - 1) (p.1, Function.update p.2 (b.1 + 1) x) /
          chainPoly k m (n - 1) (p.1, Function.update p.2 (b.1 + 1) x)) =ᶠ[nhds (p.2 (b.1 + 1))]
        fun _ ↦ (1 : ℝ) := by
      have hne0 : chainPoly k m (n - 1)
          (p.1, Function.update p.2 (b.1 + 1) (p.2 (b.1 + 1))) ≠ 0 := by
        simpa [Function.update_eq_self] using hPn1
      filter_upwards [(hdiff (n - 1)).continuousAt.eventually_ne hne0] with x hx
      exact div_self hx
    rw [hev.deriv_eq, deriv_const, mul_zero]
  rw [h_r1, zero_add]
  refine sum_bij (fun r _ ↦ r - 2)
    (fun r hr ↦ by simp only [mem_Icc] at hr ⊢; omega)
    (fun r₁ hr₁ r₂ hr₂ h ↦ by simp only [mem_Icc] at hr₁ hr₂; omega)
    (fun c hc ↦ ⟨c + 2, by simp only [mem_Icc] at hc ⊢; omega, by omega⟩)
    fun r hr ↦ ?_
  have hr2 : 2 ≤ r := (mem_Icc.mp hr).1
  have hra : r ≤ a.1 + 2 := (mem_Icc.mp hr).2
  rw [deriv_const_mul_field]
  have hpow : (-1 : ℝ) ^ (r + 1) = (-1 : ℝ) ^ ((r - 2) + 1) := by
    rw [show r + 1 = ((r - 2) + 1) + 2 by omega, pow_add]
    norm_num
  rw [show a.1 + 2 - r = a.1 - (r - 2) by omega,
    show n - r = n - (r - 2) - 2 by omega, hpow]
  ring

private lemma det_reducedChainMatrix_aux (k m : ℝ) (d : ℕ) {p : JetPoint}
    (hself : ∀ s : ℕ, partialU s (chainPoly k m s) p = 1) :
    det (Matrix.of fun (c b : Fin (d + 1)) ↦
      (-1 : ℝ) ^ (c.1 + 1) *
        (if b.1 < d then partialU (b.1 + 1) (chainPoly k m (d - c.1)) p
         else chainPoly k m (d - c.1) p)) = -jetU 0 p := by
  let C : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of fun c b ↦
      (-1 : ℝ) ^ (c.1 + 1) *
        (if b.1 < d then partialU (b.1 + 1) (chainPoly k m (d - c.1)) p
         else chainPoly k m (d - c.1) p)
  rw [det_succ_row C (Fin.last d)]
  have hlast_row : ∀ b : Fin (d + 1), b ≠ Fin.last d → C (Fin.last d) b = 0 := by
    intro b hb
    have hbd : b.1 < d := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp b.2) (fun h ↦ hb (Fin.ext h))
    simp only [C, Matrix.of_apply, Fin.val_last, Nat.sub_self, hbd, ↓reduceIte]
    rw [partialU_chainPoly_of_gt k m (by omega : 0 < b.1 + 1) p, mul_zero]
  rw [sum_eq_single (Fin.last d)
    (fun b _ hb ↦ by rw [hlast_row b hb, mul_zero, zero_mul])
    (fun h ↦ absurd (mem_univ _) h)]
  have hlast_diag : C (Fin.last d) (Fin.last d) = (-1 : ℝ) ^ (d + 1) * jetU 0 p := by
    simp [C, Matrix.of_apply, chainPoly_def]
  have hsub_eq : C.submatrix (Fin.last d).succAbove (Fin.last d).succAbove =
      Matrix.of fun (c b : Fin d) ↦
        (-1 : ℝ) ^ (c.1 + 1) * partialU (b.1 + 1) (chainPoly k m (d - c.1)) p := by
    ext c b; simp [C, Fin.succAbove_last, b.2]
  rw [hlast_diag, hsub_eq]
  have hanti : ∀ s : ℕ,
      det (Matrix.of fun (c b : Fin s) ↦
        (-1 : ℝ) ^ (c.1 + 1) * partialU (b.1 + 1) (chainPoly k m (s - c.1)) p) =
      (-1 : ℝ) ^ s := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      let M : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ :=
        Matrix.of fun c b ↦
          (-1 : ℝ) ^ (c.1 + 1) * partialU (b.1 + 1) (chainPoly k m (s + 1 - c.1)) p
      rw [det_succ_column M (Fin.last s)]
      have hM_col : ∀ c : Fin (s + 1), c ≠ 0 → M c (Fin.last s) = 0 := by
        intro c hc
        have hcpos : 0 < c.1 := Nat.pos_of_ne_zero (fun h ↦ hc (Fin.ext h))
        simp only [M, Matrix.of_apply, Fin.val_last]
        rw [partialU_chainPoly_of_gt k m (by omega : s + 1 - c.1 < s + 1) p, mul_zero]
      rw [sum_eq_single 0
        (fun c _ hc ↦ by rw [hM_col c hc, mul_zero, zero_mul])
        (fun h ↦ absurd (mem_univ _) h)]
      have hM_0 : M 0 (Fin.last s) = -1 := by
        simp only [M, Matrix.of_apply, Fin.val_zero, zero_add, Fin.val_last, Nat.sub_zero]
        rw [hself (s + 1)]
        ring
      have hM_sub : M.submatrix (0 : Fin (s + 1)).succAbove (Fin.last s).succAbove =
          -(Matrix.of fun (c b : Fin s) ↦
            (-1 : ℝ) ^ (c.1 + 1) * partialU (b.1 + 1) (chainPoly k m (s - c.1)) p) := by
        ext c b
        simp only [M, Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succAbove_last,
          Matrix.of_apply, Matrix.neg_apply, Fin.val_succ, Fin.val_castSucc,
          Nat.succ_sub_succ_eq_sub]
        rw [pow_succ]; ring
      rw [hM_0, hM_sub, Matrix.det_neg, Fintype.card_fin, ih]
      calc
        (-1 : ℝ) ^ (0 + s) * (-1 : ℝ) * ((-1 : ℝ) ^ s * (-1 : ℝ) ^ s)
          = ((-1 : ℝ) ^ (2 * s)) * (-1 : ℝ) ^ (s + 1) := by rw [pow_succ]; ring_nf
        _ = (-1 : ℝ) ^ (s + 1) := by simp
  rw [hanti d]
  calc
    (-1 : ℝ) ^ (d + d) * ((-1 : ℝ) ^ (d + 1) * jetU 0 p) * (-1 : ℝ) ^ d
      = ((-1 : ℝ) ^ (2 * d)) * ((-1 : ℝ) ^ (2 * d) * (-1 : ℝ)) * jetU 0 p := by
          rw [pow_succ]; ring_nf
    _ = -jetU 0 p := by simp

private lemma det_subJacobianM_aux (k m : ℝ) {n : ℕ} (hn : 2 ≤ n) {p : JetPoint}
    (hdiff : ∀ b : Fin (n - 1), ∀ d, DifferentiableAt ℝ
      (fun x ↦ chainPoly k m d (p.1, Function.update p.2 (b.1 + 1) x)) (p.2 (b.1 + 1)))
    (hself : ∀ s : ℕ, partialU s (chainPoly k m s) p = 1)
    (hPn1 : chainPoly k m (n - 1) p ≠ 0) :
    det (subJacobianM k m n p) = jetU 0 p / (chainPoly k m (n - 1) p) ^ n := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n - 2, by omega⟩
  let L : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of fun a c ↦
      if c.1 ≤ a.1 then (p.1) ^ (a.1 - c.1) / ((a.1 - c.1).factorial : ℝ) else 0
  let B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of fun c b ↦
      (-1 : ℝ) ^ (c.1 + 1) *
        partialU (b.1 + 1)
          (fun r ↦ chainPoly k m (d + 2 - c.1 - 2) r / chainPoly k m (d + 2 - 1) r) p
  have hfac : subJacobianM k m (d + 2) p = L * B := by
    ext a b
    rw [subJacobianM_entry_eq_sum_aux k m (d + 2) a b (hdiff b) hPn1, Matrix.mul_apply,
      ← sum_filter_add_sum_filter_not univ (fun c : Fin (d + 1) ↦ c.1 ≤ a.1)]
    have hzero : ∑ c ∈ univ.filter (fun c : Fin (d + 1) ↦ ¬ c.1 ≤ a.1), L a c * B c b = 0 := by
      refine sum_eq_zero fun c hc ↦ ?_
      have hnot : ¬ c.1 ≤ a.1 := (mem_filter.mp hc).2
      simp only [L, Matrix.of_apply, hnot, ↓reduceIte, zero_mul]
    rw [hzero, add_zero]
    symm
    refine sum_bij (fun c _ ↦ c.1)
      (fun c hc ↦ mem_Icc.mpr ⟨Nat.zero_le _, (mem_filter.mp hc).2⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun c hc ↦ ⟨⟨c, Nat.lt_of_le_of_lt (mem_Icc.mp hc).2 a.2⟩,
        mem_filter.mpr ⟨mem_univ _, (mem_Icc.mp hc).2⟩, rfl⟩)
      fun c hc ↦ ?_
    have hca : c.1 ≤ a.1 := (mem_filter.mp hc).2
    simp only [L, B, Matrix.of_apply, hca, ↓reduceIte]
  have hL_tri : L.IsLowerTriangular := fun a c hca ↦ by
    have hnot : ¬ c.1 ≤ a.1 := Nat.not_le.mpr hca
    simp only [L, Matrix.of_apply, hnot, ↓reduceIte]
  have hL_det : det L = 1 := by
    rw [det_of_isLowerTriangular L hL_tri]
    exact prod_eq_one fun a _ ↦ by simp [L]
  have hdet_MB : det (subJacobianM k m (d + 2) p) = det B := by
    rw [hfac, det_mul, hL_det, one_mul]
  let Ptop := chainPoly k m (d + 1) p
  have hPtop_ne : Ptop ≠ 0 := by simpa [Ptop] using hPn1
  let E : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of fun r b ↦
      if b.1 < d then
        if r = b then Ptop
        else if r = Fin.last d then -Ptop * partialU (b.1 + 1) (chainPoly k m (d + 1)) p
        else 0
      else
        if r = Fin.last d then -(Ptop ^ 2) else 0
  let C : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of fun c b ↦
      (-1 : ℝ) ^ (c.1 + 1) *
        (if b.1 < d then partialU (b.1 + 1) (chainPoly k m (d - c.1)) p
         else chainPoly k m (d - c.1) p)
  have hBE : B * E = C := by
    ext c b
    rw [Matrix.mul_apply]
    have hsub_idx : d + 2 - c.1 - 2 = d - c.1 := by omega
    have hgt_idx : d - c.1 < d + 1 := by omega
    have hdiv_last :
        partialU ((Fin.last d).1 + 1)
          (fun r ↦ chainPoly k m (d - c.1) r / chainPoly k m (d + 2 - 1) r) p =
        (0 * Ptop - chainPoly k m (d - c.1) p * 1) / Ptop ^ 2 := by
      rw [partialU_chainPoly_div_aux k m (d + 2) (d - c.1) ((Fin.last d).1 + 1)
        (hdiff (Fin.last d) (d - c.1)) (hdiff (Fin.last d) (d + 2 - 1)) hPn1]
      have hself' : partialU ((Fin.last d).1 + 1) (chainPoly k m (d + 2 - 1)) p = 1 :=
        hself (d + 1)
      have hgt : partialU ((Fin.last d).1 + 1) (chainPoly k m (d - c.1)) p = 0 := by
        simpa [Fin.val_last] using partialU_chainPoly_of_gt k m hgt_idx p
      rw [hself', hgt]
      rfl
    by_cases hbd : b.1 < d
    · have hb_ne_last : b ≠ Fin.last d := fun h ↦ by simp [h] at hbd
      rw [← add_sum_erase univ _ (mem_univ b),
        ← add_sum_erase (univ.erase b) _ (mem_erase.mpr ⟨hb_ne_last.symm, mem_univ _⟩)]
      have hrest_zero :
          ∑ r ∈ (univ.erase b).erase (Fin.last d), B c r * E r b = 0 :=
        sum_eq_zero fun r hr ↦ by
          simp [E, hbd, (mem_erase.mp (mem_erase.mp hr).2).1, (mem_erase.mp hr).1]
      rw [hrest_zero, add_zero]
      simp only [E, Matrix.of_apply, hbd, ↓reduceIte, hb_ne_last.symm]
      simp only [B, C, Matrix.of_apply, hbd, ↓reduceIte, hsub_idx]
      rw [partialU_chainPoly_div_aux k m (d + 2) (d - c.1) (b.1 + 1)
        (hdiff b (d - c.1)) (hdiff b (d + 2 - 1)) hPn1, hdiv_last]
      change (-1 : ℝ) ^ (c.1 + 1) *
        ((partialU (b.1 + 1) (chainPoly k m (d - c.1)) p * Ptop -
            chainPoly k m (d - c.1) p * partialU (b.1 + 1) (chainPoly k m (d + 1)) p) /
          Ptop ^ 2) * Ptop +
        (-1 : ℝ) ^ (c.1 + 1) *
        ((0 * Ptop - chainPoly k m (d - c.1) p * 1) / Ptop ^ 2) *
        (-Ptop * partialU (b.1 + 1) (chainPoly k m (d + 1)) p) =
        (-1 : ℝ) ^ (c.1 + 1) * partialU (b.1 + 1) (chainPoly k m (d - c.1)) p
      field_simp [hPtop_ne]
      ring
    · rw [sum_eq_single (Fin.last d)
        (fun r _ hrlast ↦ by simp [E, hbd, hrlast])
        (fun h ↦ absurd (mem_univ _) h)]
      simp only [E, Matrix.of_apply, hbd, ↓reduceIte, B, C, hsub_idx]
      rw [hdiv_last]
      change (-1 : ℝ) ^ (c.1 + 1) *
        ((0 * Ptop - chainPoly k m (d - c.1) p * 1) / Ptop ^ 2) * (-(Ptop ^ 2)) =
        (-1 : ℝ) ^ (c.1 + 1) * chainPoly k m (d - c.1) p
      field_simp [hPtop_ne]
      ring
  have hE_tri : E.IsLowerTriangular := by
    intro r b hrb
    have hrb_lt : r.1 < b.1 := hrb
    have hrb_ne : r ≠ b := Fin.ne_of_lt hrb
    have hrlast : r ≠ Fin.last d := fun h ↦ by
      have hr_eq : r.1 = d := congrArg Fin.val h
      have hb_le : b.1 ≤ d := Nat.lt_succ_iff.mp b.2
      omega
    by_cases hbd : b.1 < d
    · simp only [E, Matrix.of_apply, hbd, ↓reduceIte, hrb_ne, hrlast]
    · simp only [E, Matrix.of_apply, hbd, ↓reduceIte, hrlast]
  have hE_det : det E = -(Ptop ^ (d + 2)) := by
    rw [det_of_isLowerTriangular E hE_tri, Fin.prod_univ_castSucc]
    have hfront : ∏ i : Fin d, E (Fin.castSucc i) (Fin.castSucc i) = Ptop ^ d := by
      simp [E]
    have hback : E (Fin.last d) (Fin.last d) = -(Ptop ^ 2) := by simp [E]
    rw [hfront, hback]
    ring
  have hC_det : det C = -jetU 0 p := det_reducedChainMatrix_aux k m d hself
  have hdet_eq : det B * (-(Ptop ^ (d + 2))) = -jetU 0 p := by
    rw [← hE_det, ← det_mul, hBE, hC_det]
  rw [hdet_MB]
  have hpow_ne : Ptop ^ (d + 2) ≠ 0 := pow_ne_zero _ hPtop_ne
  change det B = jetU 0 p / Ptop ^ (d + 2)
  rw [eq_div_iff hpow_ne]
  linarith [hdet_eq]

/-- **Theorem 2 (Eq. (28))**:
For `n ≥ 2`, `0 < u_0`, and `P_{n-1}(p) ≠ 0`, the `(n - 1) × (n - 1)` Jacobian submatrix
`M̄ = ∂(I_{(n;2)}, ..., I_{(n;n)}) / ∂(u_1, ..., u_{n-1})` has determinant
`det(M̄) = u_0 / (P_{n-1})^n = P_0 / (P_{n-1})^n ≠ 0`. -/
theorem det_subJacobianM (k m : ℝ) {n : ℕ} (hn : 2 ≤ n) {p : JetPoint}
    (hu0 : 0 < jetU 0 p) (hPn1 : chainPoly k m (n - 1) p ≠ 0) :
    det (subJacobianM k m n p) = jetU 0 p / (chainPoly k m (n - 1) p) ^ n :=
  det_subJacobianM_aux k m hn
    (fun b d ↦ (chainPoly_differentiableAt_coords k m d hu0).2 (b.1 + 1))
    (fun s ↦ partialU_chainPoly_self k m s hu0) hPn1

/-- **Theorem 2 (Eq. (28))** for integer
exponents `m : ℤ` on `{u_0 ≠ 0, P_{n-1} ≠ 0}`. -/
theorem det_subJacobianM_int (k : ℝ) (m : ℤ) {n : ℕ} (hn : 2 ≤ n) {p : JetPoint}
    (hu0 : jetU 0 p ≠ 0) (hPn1 : chainPoly k (m : ℝ) (n - 1) p ≠ 0) :
    det (subJacobianM k (m : ℝ) n p) = jetU 0 p / (chainPoly k (m : ℝ) (n - 1) p) ^ n :=
  det_subJacobianM_aux k (m : ℝ) hn
    (fun b d ↦ (chainPoly_int_differentiableAt_coords k m d hu0).2 (b.1 + 1))
    (fun s ↦ partialU_chainPoly_int_self k m s hu0) hPn1

/-- Global **Theorem 2 (Eq. (28))** for
natural exponents `m : ℕ` on `{P_{n-1} ≠ 0}` (valid even at `u_0 = 0`, where `det(M̄) = 0`). -/
theorem det_subJacobianM_nat (k : ℝ) (m : ℕ) {n : ℕ} (hn : 2 ≤ n) {p : JetPoint}
    (hPn1 : chainPoly k (m : ℝ) (n - 1) p ≠ 0) :
    det (subJacobianM k (m : ℝ) n p) = jetU 0 p / (chainPoly k (m : ℝ) (n - 1) p) ^ n :=
  det_subJacobianM_aux k (m : ℝ) hn
    (fun b d ↦ (chainPoly_nat_differentiableAt_coords k m d p).2 (b.1 + 1))
    (fun s ↦ partialU_chainPoly_nat_self k m s p) hPn1

private lemma linearIndependent_fullJacobianM_of_det_ne_zero (k m : ℝ) (n : ℕ) (p : JetPoint)
    (hdet_ne : det (subJacobianM k m n p) ≠ 0) :
    LinearIndependent ℝ (fun a : Fin (n - 1) ↦ fullJacobianM k m n p a) := by
  have hsub_li : LinearIndependent ℝ (fun a : Fin (n - 1) ↦ subJacobianM k m n p a) :=
    Matrix.linearIndependent_rows_of_det_ne_zero hdet_ne
  rw [Fintype.linearIndependent_iff] at hsub_li ⊢
  intro c hc
  refine hsub_li c (funext fun b ↦ ?_)
  let j : Fin (n + 1) := ⟨b.1 + 2, by omega⟩
  have hj := congrFun hc j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
  convert hj using 2 with a _
  simp [fullJacobianM, subJacobianM, j]

/-- **Theorem 2 — Maximal Jacobian rank**:
For `n ≥ 2`, `0 < u_0`, and `P_{n-1}(p) ≠ 0`, the `n - 1` rows of the full Jacobian matrix
`M = ∂(I_{(n;2)}, ..., I_{(n;n)}) / ∂(t, u_0, u_1, ..., u_{n-1})` are linearly independent over `ℝ`,
so `rank(M) = n - 1` and `I_{(n;2)}, ..., I_{(n;n)}` are `n - 1` functionally independent
first integrals of `P_n = 0`. -/
theorem linearIndependent_fullJacobianM (k m : ℝ) {n : ℕ} (hn : 2 ≤ n) {p : JetPoint}
    (hu0 : 0 < jetU 0 p) (hPn1 : chainPoly k m (n - 1) p ≠ 0) :
    LinearIndependent ℝ (fun a : Fin (n - 1) ↦ fullJacobianM k m n p a) := by
  refine linearIndependent_fullJacobianM_of_det_ne_zero k m n p ?_
  rw [det_subJacobianM k m hn hu0 hPn1]
  exact div_ne_zero (ne_of_gt hu0) (pow_ne_zero _ hPn1)

/-- **Theorem 2 — Maximal Jacobian rank** for integer exponents
`m : ℤ` on `{u_0 ≠ 0, P_{n-1} ≠ 0}`. -/
theorem linearIndependent_fullJacobianM_int (k : ℝ) (m : ℤ) {n : ℕ} (hn : 2 ≤ n) {p : JetPoint}
    (hu0 : jetU 0 p ≠ 0) (hPn1 : chainPoly k (m : ℝ) (n - 1) p ≠ 0) :
    LinearIndependent ℝ (fun a : Fin (n - 1) ↦ fullJacobianM k (m : ℝ) n p a) := by
  refine linearIndependent_fullJacobianM_of_det_ne_zero k (m : ℝ) n p ?_
  rw [det_subJacobianM_int k m hn hu0 hPn1]
  exact div_ne_zero hu0 (pow_ne_zero _ hPn1)

/-- **Theorem 2 — Maximal Jacobian rank** for natural exponents
`m : ℕ` on `{u_0 ≠ 0, P_{n-1} ≠ 0}`. -/
theorem linearIndependent_fullJacobianM_nat (k : ℝ) (m : ℕ) {n : ℕ} (hn : 2 ≤ n) {p : JetPoint}
    (hu0 : jetU 0 p ≠ 0) (hPn1 : chainPoly k (m : ℝ) (n - 1) p ≠ 0) :
    LinearIndependent ℝ (fun a : Fin (n - 1) ↦ fullJacobianM k (m : ℝ) n p a) := by
  simpa only [Int.cast_natCast] using
    linearIndependent_fullJacobianM_int k (m : ℤ) hn hu0 hPn1

/-! ### 3. Theorem 2 Non-Vacuity Witness -/

/-- Non-vacuity witness for Theorem 2: for `n = 2`, `k = 1`, `m = 1`,
along the explicit positive solution `u(t) = 2 * (t + 1) / ((t + 1)^2 + 1)` of `P_2 = 0` on
`Ioi 0`, the first integral `I_{(2;2)}` is constant on `Ioi 0`, `det(M̄) ≠ 0`, and the rows of the
full Jacobian `M` are linearly independent over `ℝ`. -/
theorem theorem2_witness :
    ∃ u : ℝ → ℝ, ContDiffOn ℝ 2 u (Set.Ioi 0) ∧
      (∀ t ∈ Set.Ioi 0, 0 < u t) ∧
      (∀ t ∈ Set.Ioi 0, chainPoly 1 1 1 (jetOf u t) ≠ 0) ∧
      (∀ t ∈ Set.Ioi 0, chainPoly 1 1 2 (jetOf u t) = 0) ∧
      (∀ t₁ ∈ Set.Ioi 0, ∀ t₂ ∈ Set.Ioi 0,
        firstIntegral 1 1 2 2 (jetOf u t₁) = firstIntegral 1 1 2 2 (jetOf u t₂)) ∧
      det (subJacobianM 1 1 2 (jetOf u 1)) ≠ 0 ∧
      LinearIndependent ℝ (fun a : Fin (2 - 1) ↦ fullJacobianM 1 1 2 (jetOf u 1) a) := by
  obtain ⟨u, hu_cd5, hu_pos, hP1, hP2, _⟩ := theorem1_witness
  have hu_cd2 : ContDiffOn ℝ 2 u (Set.Ioi 0) :=
    hu_cd5.of_le (WithTop.coe_le_coe.mpr (by decide))
  have hu0_1 : 0 < jetU 0 (jetOf u 1) := by
    rw [jetU_jetOf, iteratedDeriv_zero]
    exact hu_pos 1 (by norm_num)
  have hPn1_1 : chainPoly 1 1 (2 - 1) (jetOf u 1) ≠ 0 := hP1 1 (by norm_num)
  have hdet_ne : det (subJacobianM 1 1 2 (jetOf u 1)) ≠ 0 := by
    rw [det_subJacobianM 1 1 (by omega) hu0_1 hPn1_1]
    exact div_ne_zero (ne_of_gt hu0_1) (pow_ne_zero _ hPn1_1)
  refine ⟨u, hu_cd2, hu_pos, hP1, hP2, ?_, hdet_ne,
    linearIndependent_fullJacobianM 1 1 (by omega) hu0_1 hPn1_1⟩
  intro t₁ ht₁ t₂ ht₂
  exact firstIntegral_const_on_solution 1 1 (n := 2) (i := 2) (by omega) (by omega) isOpen_Ioi
    isPreconnected_Ioi hu_cd2 hu_pos hP1 hP2 ht₁ ht₂

end Papers.arxiv_2104_04800
