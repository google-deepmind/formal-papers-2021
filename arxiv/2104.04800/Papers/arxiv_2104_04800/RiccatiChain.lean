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

public import PaperLib.Analysis.ODE.Riccati
public import Papers.arxiv_2104_04800.GeneralSolution

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Riccati Chain: Equations and Additional Generalized Symmetries

Formalizes Section 5.1–5.2 (Equations (42)–(48), Table 1,
and Theorem 4) of C. Muriel and M. C. Nucci, *Generalized
symmetries, first integrals, and exact solutions of chains of differential equations*
(`arXiv:2104.04800v2`):

1. **Riccati chain polynomials `R_n` (`m = 1`, Eq. (42)) and Table 1**: explicit
jet-polynomial expansions `R_1, R_2, R_3, R_4` and
   equivalence of `R_1 = 0` on an open interval with `ODE.IsRiccatiSolOn`
   (`PaperLib.Analysis.ODE.Riccati`).
2. **Seed element `R_{-1} = 1 / k` and Theorem 4**:
   `(D_t + k u)(R_{-1}) = R_0`, the `(n + 1)`-st generalized
   symmetry characteristic `ρ_{n,n+1}` satisfying
   `A_n(ρ_{n,n+1}) = (u_1 / u_0 - k u_0) ρ_{n,n+1}`, and
   `v_{ρ_{n,n+1}}^{(n)}(R_n) = 0` (`theorem4_riccati_generalized_symmetry`).

Complete first integrals (Corollary 1), `n = 4` explicit formulas (Remark 2), and Table 2 general
solutions are formalized in `Papers.arxiv_2104_04800.RiccatiIntegrals`.
-/

public section

namespace Papers.arxiv_2104_04800

open Finset Matrix Real

/-! ### Shared Jet-Monomial Total-Derivative Helpers -/

lemma totalDeriv_pow_jetU {r j : ℕ} (hjr : j ≤ r) (d : ℕ) (p : JetPoint) :
    totalDeriv r (fun q ↦ (jetU j q) ^ d) p =
      (d : ℝ) * (jetU j p) ^ (d - 1) * jetU (j + 1) p := by
  simp only [totalDeriv_def, partialT_def, partialU_def]
  simp only [jetU_def]
  rw [deriv_const, zero_add, sum_eq_single j]
  · simp only [Function.update_self]
    have hd : deriv (fun x : ℝ ↦ x ^ d) (p.2 j) = (d : ℝ) * (p.2 j) ^ (d - 1) := by
      simp [(hasDerivAt_pow d (p.2 j)).deriv]
    rw [hd]
    ring
  · intro l _ hlj
    have hconst : (fun x : ℝ ↦ ((p.1, Function.update p.2 l x).2 j) ^ d) =
        fun _ ↦ (jetU j p) ^ d := by
      ext x
      simp [jetU_def, Function.update_of_ne (Ne.symm hlj)]
    rw [hconst, deriv_const, mul_zero]
  · intro hj
    exact absurd (mem_range.mpr (Nat.lt_succ_of_le hjr)) hj

lemma diffAt_jetU_coords (j : ℕ) (p : JetPoint) :
    DifferentiableAt ℝ (fun s ↦ jetU j (s, p.2)) p.1 ∧
      ∀ l : ℕ, DifferentiableAt ℝ (fun x ↦ jetU j (p.1, Function.update p.2 l x)) (p.2 l) := by
  refine ⟨differentiableAt_const _, fun l ↦ ?_⟩
  by_cases hlj : l = j
  · subst hlj; simp [jetU_def]
  · simp [jetU_def, Function.update_of_ne (Ne.symm hlj), differentiableAt_const]

lemma diffAt_pow_jetU_coords (j d : ℕ) (p : JetPoint) :
    DifferentiableAt ℝ (fun s ↦ (jetU j (s, p.2)) ^ d) p.1 ∧
      ∀ l : ℕ, DifferentiableAt ℝ (fun x ↦ (jetU j (p.1, Function.update p.2 l x)) ^ d)
        (p.2 l) :=
  ⟨(diffAt_jetU_coords j p).1.pow d, fun l ↦ ((diffAt_jetU_coords j p).2 l).pow d⟩

lemma totalDeriv_const_mul' (r : ℕ) (c : ℝ) {F : JetPoint → ℝ} (p : JetPoint) :
    totalDeriv r (fun q ↦ c * F q) p = c * totalDeriv r F p := by
  simp only [totalDeriv_def, partialT_def, partialU_def]
  rw [deriv_const_mul_field]
  have hsum :
      ∑ k ∈ range (r + 1),
        p.2 (k + 1) * deriv (fun x ↦ c * F (p.1, Function.update p.2 k x)) (p.2 k) =
      c * ∑ k ∈ range (r + 1),
        p.2 (k + 1) * deriv (fun x ↦ F (p.1, Function.update p.2 k x)) (p.2 k) := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [deriv_const_mul_field]
    ring
  rw [hsum]
  ring

lemma hasDerivAt_poly_term (c : ℝ) (d : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * s ^ d) (c * ((d : ℝ) * t ^ (d - 1))) t :=
  (hasDerivAt_pow d t).const_mul c

/-! ### 1. Riccati Chain Polynomials `R_n` and Table 1 -/

/-- `n`-th polynomial `R_n = (D_t + k u)^n(u)` of the Riccati chain (`m = 1`, Eq. (42)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def riccatiPoly (k : ℝ) (n : ℕ) (p : JetPoint) : ℝ :=
  chainPoly k 1 n p

theorem riccatiPoly_def (k : ℝ) (n : ℕ) (p : JetPoint) :
    riccatiPoly k n p = chainPoly k 1 n p := rfl

@[simp] theorem riccatiPoly_zero (k : ℝ) (p : JetPoint) :
    riccatiPoly k 0 p = jetU 0 p := rfl

theorem riccatiPoly_succ (k : ℝ) (n : ℕ) (p : JetPoint) :
    riccatiPoly k (n + 1) p =
      totalDeriv n (riccatiPoly k n) p + k * jetU 0 p * riccatiPoly k n p := by
  unfold riccatiPoly
  rw [chainPoly_succ, Real.rpow_one]

/-- First-order Riccati chain equation `R_1(p) = u_1 + k u_0^2`. -/
theorem riccatiPoly_one (k : ℝ) (p : JetPoint) :
    riccatiPoly k 1 p = jetU 1 p + k * (jetU 0 p) ^ 2 := by
  rw [riccatiPoly_succ, riccatiPoly_zero]
  change totalDeriv 0 (jetU 0) p + k * jetU 0 p * jetU 0 p = _
  rw [totalDeriv_jetU (le_refl 0)]
  ring

/-- Canonical carrier bridge: on an open set `s : Set ℝ`, a differentiable function `u : ℝ → ℝ`
solves the first-order Riccati chain equation `R_1(jetOf u t) = 0` for all `t ∈ s` if and only if
`u` solves the scalar Riccati equation `u'(t) = -k u(t)^2` in the sense of
`ODE.IsRiccatiSolOn` (`PaperLib.Analysis.ODE.Riccati`). -/
theorem riccatiPoly_one_iff_isRiccatiSolOn (k : ℝ) {s : Set ℝ} (hs_open : IsOpen s)
    {u : ℝ → ℝ} (hu : DifferentiableOn ℝ u s) :
    (∀ t ∈ s, riccatiPoly k 1 (jetOf u t) = 0) ↔
      ODE.IsRiccatiSolOn (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ -k) u s := by
  rw [ODE.isRiccatiSolOn_iff]
  constructor
  · intro hR t ht
    have h0 := hR t ht
    rw [riccatiPoly_one] at h0
    simp only [jetU_def, jetOf_def, iteratedDeriv_zero, iteratedDeriv_one] at h0
    have hd : HasDerivAt u (deriv u t) t :=
      ((hu t ht).differentiableAt (hs_open.mem_nhds ht)).hasDerivAt
    have hval : deriv u t = 0 + 0 * u t + (-k) * (u t) ^ 2 := by linarith
    rw [hval] at hd
    exact hd.hasDerivWithinAt
  · intro hRic t ht
    have hd : HasDerivAt u (0 + 0 * u t + (-k) * (u t) ^ 2) t :=
      (hRic t ht).hasDerivAt (hs_open.mem_nhds ht)
    rw [riccatiPoly_one]
    simp only [jetU_def, jetOf_def, iteratedDeriv_zero, iteratedDeriv_one, hd.deriv]
    ring

/-- **Table 1**: Explicit jet-polynomial formulas for the first four
equations `R_1, R_2, R_3, R_4` of the Riccati chain. -/
theorem table1_riccati_equations (k : ℝ) (p : JetPoint) :
    riccatiPoly k 1 p = jetU 1 p + k * (jetU 0 p) ^ 2 ∧
    riccatiPoly k 2 p = jetU 2 p + k ^ 2 * (jetU 0 p) ^ 3 + 3 * k * jetU 0 p * jetU 1 p ∧
    riccatiPoly k 3 p =
      jetU 3 p + k * (k ^ 2 * (jetU 0 p) ^ 4 + 6 * k * (jetU 0 p) ^ 2 * jetU 1 p +
        4 * jetU 0 p * jetU 2 p + 3 * (jetU 1 p) ^ 2) ∧
    riccatiPoly k 4 p =
      jetU 4 p + k * (k ^ 3 * (jetU 0 p) ^ 5 + 10 * k ^ 2 * (jetU 0 p) ^ 3 * jetU 1 p +
        10 * k * (jetU 0 p) ^ 2 * jetU 2 p +
        5 * jetU 0 p * (3 * k * (jetU 1 p) ^ 2 + jetU 3 p) + 10 * jetU 1 p * jetU 2 p) := by
  have hR1 : riccatiPoly k 1 = fun q ↦ jetU 1 q + k * (jetU 0 q) ^ 2 := by
    ext q; exact riccatiPoly_one k q
  have hR2_fn : riccatiPoly k 2 =
      fun q ↦ jetU 2 q + k ^ 2 * (jetU 0 q) ^ 3 + 3 * k * jetU 0 q * jetU 1 q := by
    ext q
    rw [riccatiPoly_succ, hR1]
    have hd1 := diffAt_jetU_coords 1 q
    have hd0_2 := diffAt_pow_jetU_coords 0 2 q
    rw [totalDeriv_add 1 hd1.1 (hd0_2.1.const_mul k) (fun l _ ↦ hd1.2 l)
      (fun l _ ↦ (hd0_2.2 l).const_mul k)]
    rw [totalDeriv_jetU (by omega : 1 ≤ 1), totalDeriv_const_mul' 1 k,
      totalDeriv_pow_jetU (by omega : 0 ≤ 1) 2]
    norm_num
    ring
  have hR3_fn : riccatiPoly k 3 =
      fun q ↦ jetU 3 q + k * (k ^ 2 * (jetU 0 q) ^ 4 + 6 * k * (jetU 0 q) ^ 2 * jetU 1 q +
        4 * jetU 0 q * jetU 2 q + 3 * (jetU 1 q) ^ 2) := by
    ext q
    rw [riccatiPoly_succ, hR2_fn]
    have hd2 := diffAt_jetU_coords 2 q
    have hd0_3 := diffAt_pow_jetU_coords 0 3 q
    have hd0 := diffAt_jetU_coords 0 q
    have hd1 := diffAt_jetU_coords 1 q
    have hprod01 : DifferentiableAt ℝ (fun s ↦ (3 * k) * (jetU 0 (s, q.2) * jetU 1 (s, q.2))) q.1 ∧
        ∀ l : ℕ, DifferentiableAt ℝ
          (fun x ↦ (3 * k) * (jetU 0 (q.1, Function.update q.2 l x) *
            jetU 1 (q.1, Function.update q.2 l x))) (q.2 l) :=
      ⟨(hd0.1.mul hd1.1).const_mul (3 * k), fun l ↦ ((hd0.2 l).mul (hd1.2 l)).const_mul (3 * k)⟩
    have hsum12 :
        DifferentiableAt ℝ (fun s ↦ jetU 2 (s, q.2) + k ^ 2 * (jetU 0 (s, q.2)) ^ 3) q.1 ∧
        ∀ l : ℕ, DifferentiableAt ℝ
          (fun x ↦ jetU 2 (q.1, Function.update q.2 l x) +
            k ^ 2 * (jetU 0 (q.1, Function.update q.2 l x)) ^ 3) (q.2 l) :=
      ⟨hd2.1.add (hd0_3.1.const_mul (k ^ 2)), fun l ↦ (hd2.2 l).add ((hd0_3.2 l).const_mul (k ^ 2))⟩
    have hrewrite :
        (fun r ↦ jetU 2 r + k ^ 2 * (jetU 0 r) ^ 3 + 3 * k * jetU 0 r * jetU 1 r) =
        fun r ↦ (jetU 2 r + k ^ 2 * (jetU 0 r) ^ 3) + (3 * k) * (jetU 0 r * jetU 1 r) := by
      ext r; ring
    rw [hrewrite, totalDeriv_add 2 hsum12.1 hprod01.1 (fun l _ ↦ hsum12.2 l)
      (fun l _ ↦ hprod01.2 l)]
    rw [totalDeriv_add 2 hd2.1 (hd0_3.1.const_mul (k ^ 2)) (fun l _ ↦ hd2.2 l)
      (fun l _ ↦ (hd0_3.2 l).const_mul (k ^ 2))]
    rw [totalDeriv_jetU (by omega : 2 ≤ 2), totalDeriv_const_mul' 2 (k ^ 2),
      totalDeriv_pow_jetU (by omega : 0 ≤ 2) 3, totalDeriv_const_mul' 2 (3 * k),
      totalDeriv_mul 2 hd0.1 hd1.1 (fun l _ ↦ hd0.2 l) (fun l _ ↦ hd1.2 l),
      totalDeriv_jetU (by omega : 0 ≤ 2), totalDeriv_jetU (by omega : 1 ≤ 2)]
    norm_num
    ring
  have hR4_fn : riccatiPoly k 4 =
      fun q ↦ jetU 4 q + k * (k ^ 3 * (jetU 0 q) ^ 5 + 10 * k ^ 2 * (jetU 0 q) ^ 3 * jetU 1 q +
        10 * k * (jetU 0 q) ^ 2 * jetU 2 q +
        5 * jetU 0 q * (3 * k * (jetU 1 q) ^ 2 + jetU 3 q) + 10 * jetU 1 q * jetU 2 q) := by
    ext q
    rw [riccatiPoly_succ, hR3_fn]
    have hd3 := diffAt_jetU_coords 3 q
    have hd0 := diffAt_jetU_coords 0 q
    have hd1 := diffAt_jetU_coords 1 q
    have hd2 := diffAt_jetU_coords 2 q
    have hd0_4 := diffAt_pow_jetU_coords 0 4 q
    have hd0_2 := diffAt_pow_jetU_coords 0 2 q
    have hd1_2 := diffAt_pow_jetU_coords 1 2 q
    have ht1 :
        DifferentiableAt ℝ (fun s ↦ k ^ 3 * (jetU 0 (s, q.2)) ^ 4) q.1 ∧
        ∀ l : ℕ, DifferentiableAt ℝ
          (fun x ↦ k ^ 3 * (jetU 0 (q.1, Function.update q.2 l x)) ^ 4) (q.2 l) :=
      ⟨hd0_4.1.const_mul (k ^ 3), fun l ↦ (hd0_4.2 l).const_mul (k ^ 3)⟩
    have ht2 :
        DifferentiableAt ℝ (fun s ↦ (6 * k ^ 2) * ((jetU 0 (s, q.2)) ^ 2 * jetU 1 (s, q.2))) q.1 ∧
        ∀ l : ℕ, DifferentiableAt ℝ
          (fun x ↦ (6 * k ^ 2) * ((jetU 0 (q.1, Function.update q.2 l x)) ^ 2 *
            jetU 1 (q.1, Function.update q.2 l x))) (q.2 l) :=
      ⟨(hd0_2.1.mul hd1.1).const_mul (6 * k ^ 2),
        fun l ↦ ((hd0_2.2 l).mul (hd1.2 l)).const_mul (6 * k ^ 2)⟩
    have ht3 :
        DifferentiableAt ℝ (fun s ↦ (4 * k) * (jetU 0 (s, q.2) * jetU 2 (s, q.2))) q.1 ∧
        ∀ l : ℕ, DifferentiableAt ℝ
          (fun x ↦ (4 * k) * (jetU 0 (q.1, Function.update q.2 l x) *
            jetU 2 (q.1, Function.update q.2 l x))) (q.2 l) :=
      ⟨(hd0.1.mul hd2.1).const_mul (4 * k),
        fun l ↦ ((hd0.2 l).mul (hd2.2 l)).const_mul (4 * k)⟩
    have ht4 :
        DifferentiableAt ℝ (fun s ↦ (3 * k) * (jetU 1 (s, q.2)) ^ 2) q.1 ∧
        ∀ l : ℕ, DifferentiableAt ℝ
          (fun x ↦ (3 * k) * (jetU 1 (q.1, Function.update q.2 l x)) ^ 2) (q.2 l) :=
      ⟨hd1_2.1.const_mul (3 * k), fun l ↦ (hd1_2.2 l).const_mul (3 * k)⟩
    have hrewrite :
        (fun r ↦ jetU 3 r + k * (k ^ 2 * (jetU 0 r) ^ 4 + 6 * k * (jetU 0 r) ^ 2 * jetU 1 r +
          4 * jetU 0 r * jetU 2 r + 3 * (jetU 1 r) ^ 2)) =
        fun r ↦
          (((jetU 3 r + k ^ 3 * (jetU 0 r) ^ 4) +
              (6 * k ^ 2) * ((jetU 0 r) ^ 2 * jetU 1 r)) +
            (4 * k) * (jetU 0 r * jetU 2 r)) +
          (3 * k) * (jetU 1 r) ^ 2 := by
      ext r; ring
    have ha1 : DifferentiableAt ℝ (fun s ↦ jetU 3 (s, q.2) + k ^ 3 * (jetU 0 (s, q.2)) ^ 4) q.1 ∧
        ∀ l : ℕ, DifferentiableAt ℝ
          (fun x ↦ jetU 3 (q.1, Function.update q.2 l x) +
            k ^ 3 * (jetU 0 (q.1, Function.update q.2 l x)) ^ 4) (q.2 l) :=
      ⟨hd3.1.add ht1.1, fun l ↦ (hd3.2 l).add (ht1.2 l)⟩
    have ha2 : DifferentiableAt ℝ
        (fun s ↦ (jetU 3 (s, q.2) + k ^ 3 * (jetU 0 (s, q.2)) ^ 4) +
          (6 * k ^ 2) * ((jetU 0 (s, q.2)) ^ 2 * jetU 1 (s, q.2))) q.1 ∧
        ∀ l : ℕ, DifferentiableAt ℝ
          (fun x ↦ (jetU 3 (q.1, Function.update q.2 l x) +
            k ^ 3 * (jetU 0 (q.1, Function.update q.2 l x)) ^ 4) +
            (6 * k ^ 2) * ((jetU 0 (q.1, Function.update q.2 l x)) ^ 2 *
              jetU 1 (q.1, Function.update q.2 l x))) (q.2 l) :=
      ⟨ha1.1.add ht2.1, fun l ↦ (ha1.2 l).add (ht2.2 l)⟩
    have ha3 : DifferentiableAt ℝ
        (fun s ↦ ((jetU 3 (s, q.2) + k ^ 3 * (jetU 0 (s, q.2)) ^ 4) +
          (6 * k ^ 2) * ((jetU 0 (s, q.2)) ^ 2 * jetU 1 (s, q.2))) +
          (4 * k) * (jetU 0 (s, q.2) * jetU 2 (s, q.2))) q.1 ∧
        ∀ l : ℕ, DifferentiableAt ℝ
          (fun x ↦ ((jetU 3 (q.1, Function.update q.2 l x) +
            k ^ 3 * (jetU 0 (q.1, Function.update q.2 l x)) ^ 4) +
            (6 * k ^ 2) * ((jetU 0 (q.1, Function.update q.2 l x)) ^ 2 *
              jetU 1 (q.1, Function.update q.2 l x))) +
            (4 * k) * (jetU 0 (q.1, Function.update q.2 l x) *
              jetU 2 (q.1, Function.update q.2 l x))) (q.2 l) :=
      ⟨ha2.1.add ht3.1, fun l ↦ (ha2.2 l).add (ht3.2 l)⟩
    rw [hrewrite,
      totalDeriv_add 3 ha3.1 ht4.1 (fun l _ ↦ ha3.2 l) (fun l _ ↦ ht4.2 l),
      totalDeriv_add 3 ha2.1 ht3.1 (fun l _ ↦ ha2.2 l) (fun l _ ↦ ht3.2 l),
      totalDeriv_add 3 ha1.1 ht2.1 (fun l _ ↦ ha1.2 l) (fun l _ ↦ ht2.2 l),
      totalDeriv_add 3 hd3.1 ht1.1 (fun l _ ↦ hd3.2 l) (fun l _ ↦ ht1.2 l)]
    rw [totalDeriv_jetU (by omega : 3 ≤ 3),
      totalDeriv_const_mul' 3 (k ^ 3), totalDeriv_pow_jetU (by omega : 0 ≤ 3) 4,
      totalDeriv_const_mul' 3 (6 * k ^ 2),
      totalDeriv_mul 3 hd0_2.1 hd1.1 (fun l _ ↦ hd0_2.2 l) (fun l _ ↦ hd1.2 l),
      totalDeriv_pow_jetU (by omega : 0 ≤ 3) 2, totalDeriv_jetU (by omega : 1 ≤ 3),
      totalDeriv_const_mul' 3 (4 * k),
      totalDeriv_mul 3 hd0.1 hd2.1 (fun l _ ↦ hd0.2 l) (fun l _ ↦ hd2.2 l),
      totalDeriv_jetU (by omega : 0 ≤ 3), totalDeriv_jetU (by omega : 2 ≤ 3),
      totalDeriv_const_mul' 3 (3 * k), totalDeriv_pow_jetU (by omega : 1 ≤ 3) 2]
    norm_num
    ring
  exact ⟨congrFun hR1 p, congrFun hR2_fn p, congrFun hR3_fn p, congrFun hR4_fn p⟩

/-! ### 2. Additional Generalized Symmetry and Complete First Integrals for `R_n = 0` -/

/-- Seed term `R_{-1} = 1 / k` from Eq. (43) of `arXiv:2104.04800v2`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def riccatiMinusOne (k : ℝ) (_ : JetPoint) : ℝ := 1 / k

theorem riccatiMinusOne_def (k : ℝ) (p : JetPoint) :
    riccatiMinusOne k p = 1 / k := rfl

/-- Eq. (44): `(D_t + k u)(R_{-1}) = R_0` when `k ≠ 0`. -/
theorem diffOp_riccatiMinusOne {k : ℝ} (hk : k ≠ 0) (r : ℕ) (p : JetPoint) :
    diffOp (fun u ↦ k * u) r (riccatiMinusOne k) p = riccatiPoly k 0 p := by
  rw [diffOp_def, riccatiMinusOne, riccatiPoly, show riccatiMinusOne k = fun _ ↦ 1 / k from rfl]
  rw [totalDeriv_const, zero_add, chainPoly_zero]
  field_simp [hk]

/-- Extended Riccati polynomial factor `H^R_{n,i}` for `1 ≤ i ≤ n + 1`, incorporating
`R_{-1} = 1 / k` at `j = n + 1` (Eq. (45)–(46)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def riccatiSymPolyH (k : ℝ) (n i : ℕ) (p : JetPoint) : ℝ :=
  ∑ j ∈ Icc 1 i,
    ((-1 : ℝ) ^ (j + 1) / ((i - j).factorial : ℝ)) * (jetT p) ^ (i - j) *
      (if j ≤ n then riccatiPoly k (n - j) p else riccatiMinusOne k p)

theorem riccatiSymPolyH_def (k : ℝ) (n i : ℕ) (p : JetPoint) :
    riccatiSymPolyH k n i p =
      ∑ j ∈ Icc 1 i,
        ((-1 : ℝ) ^ (j + 1) / ((i - j).factorial : ℝ)) * (jetT p) ^ (i - j) *
          (if j ≤ n then riccatiPoly k (n - j) p else riccatiMinusOne k p) := rfl

/-- Extended symmetry characteristic `ρ_{n,i}` for `1 ≤ i ≤ n + 1` in the Riccati chain
(Eq. (46)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def riccatiSymCharacteristic (k : ℝ) (n i : ℕ) (p : JetPoint) : ℝ :=
  jetU 0 p * riccatiSymPolyH k n i p

theorem riccatiSymCharacteristic_def (k : ℝ) (n i : ℕ) (p : JetPoint) :
    riccatiSymCharacteristic k n i p = jetU 0 p * riccatiSymPolyH k n i p := rfl

theorem riccatiSymPolyH_eq_symPolyH (k : ℝ) {n i : ℕ} (hin : i ≤ n) (p : JetPoint) :
    riccatiSymPolyH k n i p = symPolyH k 1 n i p := by
  simp only [riccatiSymPolyH, symPolyH_def, riccatiPoly]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := (mem_Icc.mp hj).2.trans hin
  simp [hjn]

theorem riccatiSymPolyH_top_eq (k : ℝ) (n : ℕ) (p : JetPoint) :
    riccatiSymPolyH k n (n + 1) p =
      (∑ j ∈ Icc 1 n,
        ((-1 : ℝ) ^ (j + 1) / ((n + 1 - j).factorial : ℝ)) * (jetT p) ^ (n + 1 - j) *
          riccatiPoly k (n - j) p) +
        (-1 : ℝ) ^ (n + 2) * riccatiMinusOne k p := by
  unfold riccatiSymPolyH
  have hsplit : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
    ext j; simp only [mem_Icc, mem_insert]; omega
  rw [hsplit, sum_insert (by simp)]
  have htop :
      ((-1 : ℝ) ^ (n + 1 + 1) / ((n + 1 - (n + 1)).factorial : ℝ)) * (jetT p) ^ (n + 1 - (n + 1)) *
        (if n + 1 ≤ n then riccatiPoly k (n - (n + 1)) p else riccatiMinusOne k p) =
      (-1 : ℝ) ^ (n + 2) * riccatiMinusOne k p := by
    simp
  rw [htop, add_comm]
  congr 1
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := (mem_Icc.mp hj).2
  simp [hjn]

theorem hasJetOrder_riccatiSymPolyH (k : ℝ) {n i : ℕ} (hn : 1 ≤ n) (hin : i ≤ n + 1) :
    HasJetOrder (n - 1) (riccatiSymPolyH k n i) := by
  have _ := hn
  have _ := hin
  intro t u v huv
  unfold riccatiSymPolyH
  refine sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
  simp only [jetT_def]
  by_cases hjn : j ≤ n
  · simp only [hjn, ↓reduceIte]
    have hP : riccatiPoly k (n - j) (t, u) = riccatiPoly k (n - j) (t, v) :=
      (hasJetOrder_chainPoly k 1 (n - j)).mono (Nat.sub_le_sub_left hj1 n) t u v huv
    rw [hP]
  · simp [hjn, riccatiMinusOne]

/-- Remark 2: `∂_t(H^R_{n,i}) = H^R_{n,i-1}` and
`∂_t(ρ_{n,i}) = ρ_{n,i-1}` for `1 < i ≤ n + 1`. -/
theorem partialT_riccatiSymPolyH (k : ℝ) (n : ℕ) {i : ℕ} (hi : 1 < i) (p : JetPoint) :
    partialT (riccatiSymPolyH k n i) p = riccatiSymPolyH k n (i - 1) p := by
  let coeff : ℕ → ℝ := fun j ↦
    ((-1 : ℝ) ^ (j + 1) / ((i - j).factorial : ℝ)) *
      (if j ≤ n then riccatiPoly k (n - j) p else riccatiMinusOne k p)
  have hfun : (fun s ↦ riccatiSymPolyH k n i (s, p.2)) =
      fun s ↦ ∑ j ∈ Icc 1 i, coeff j * s ^ (i - j) := by
    ext s
    dsimp only [coeff]
    rw [riccatiSymPolyH, jetT_def]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases hjn : j ≤ n
    · simp only [hjn, ↓reduceIte, riccatiPoly]
      rw [chainPoly_indep_t k 1 (n - j) s p.1 p.2]
      ring
    · simp only [hjn, ↓reduceIte, riccatiMinusOne]
      ring
  rw [partialT_def]
  rw [hfun]
  have hj_d : ∀ j ∈ Icc 1 i,
      HasDerivAt (fun s ↦ coeff j * s ^ (i - j))
        (coeff j * (((i - j : ℕ) : ℝ) * p.1 ^ (i - j - 1))) p.1 :=
    fun j _ ↦ (hasDerivAt_pow (i - j) p.1).const_mul _
  have hsum : HasDerivAt (fun s ↦ ∑ j ∈ Icc 1 i, coeff j * s ^ (i - j))
      (∑ j ∈ Icc 1 i, coeff j * (((i - j : ℕ) : ℝ) * p.1 ^ (i - j - 1))) p.1 := by
    convert HasDerivAt.sum hj_d using 1
    ext s; simp
  rw [hsum.deriv]
  have hsplit : Icc 1 i = insert i (Icc 1 (i - 1)) := by
    ext j; simp only [mem_Icc, mem_insert]; omega
  rw [hsplit, sum_insert (by simp only [mem_Icc]; omega)]
  have htop : coeff i * (((i - i : ℕ) : ℝ) * p.1 ^ (i - i - 1)) = 0 := by simp
  rw [htop, zero_add]
  rw [riccatiSymPolyH, jetT_def]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ i - 1 := (mem_Icc.mp hj).2
  have hij_eq : i - j = (i - 1 - j) + 1 := by omega
  dsimp only [coeff]
  rw [hij_eq, Nat.factorial_succ, Nat.cast_mul]
  have hfac_ne : (((i - 1 - j).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hstep_ne : ((i - 1 - j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : i - 1 - j + 1 - 1 = i - 1 - j := by omega
  rw [hsub]
  field_simp [hfac_ne, hstep_ne]

/-- Remark 2: `∂_t(ρ_{n,i}) = ρ_{n,i-1}` for `1 < i ≤ n + 1`. -/
theorem partialT_riccatiSymCharacteristic (k : ℝ) (n : ℕ) {i : ℕ} (hi : 1 < i) (p : JetPoint) :
    partialT (riccatiSymCharacteristic k n i) p = riccatiSymCharacteristic k n (i - 1) p := by
  have hfun : (fun s ↦ riccatiSymCharacteristic k n i (s, p.2)) =
      fun s ↦ jetU 0 p * riccatiSymPolyH k n i (s, p.2) := by
    ext s
    simp only [riccatiSymCharacteristic, jetU_def]
  rw [partialT_def, hfun, deriv_const_mul_field]
  have hH := partialT_riccatiSymPolyH k n hi p
  rw [partialT_def] at hH
  rw [hH]
  rfl

/-- Iterated Remark 2: `∂_t^j(H^R_{n,i}) = H^R_{n,i-j}` for `j < i`. -/
theorem iterPartialT_riccatiSymPolyH (k : ℝ) (n : ℕ) {i j : ℕ} (hji : j < i) (p : JetPoint) :
    (Nat.iterate partialT j (riccatiSymPolyH k n i)) p = riccatiSymPolyH k n (i - j) p := by
  induction j generalizing p with
  | zero => simp
  | succ j ih =>
    have hfn : Nat.iterate partialT j (riccatiSymPolyH k n i) = riccatiSymPolyH k n (i - j) :=
      funext fun q ↦ ih (by omega) q
    rw [Function.iterate_succ_apply', hfn, partialT_riccatiSymPolyH k n (by omega : 1 < i - j) p]
    rfl

/-- Iterated Remark 2: `∂_t^j(ρ_{n,i}) = ρ_{n,i-j}` for `j < i`. -/
theorem iterPartialT_riccatiSymCharacteristic (k : ℝ) (n : ℕ) {i j : ℕ} (hji : j < i)
    (p : JetPoint) :
    (Nat.iterate partialT j (riccatiSymCharacteristic k n i)) p =
      riccatiSymCharacteristic k n (i - j) p := by
  induction j generalizing p with
  | zero => simp
  | succ j ih =>
    have hfn : Nat.iterate partialT j (riccatiSymCharacteristic k n i) =
        riccatiSymCharacteristic k n (i - j) :=
      funext fun q ↦ ih (by omega) q
    rw [Function.iterate_succ_apply', hfn,
      partialT_riccatiSymCharacteristic k n (by omega : 1 < i - j) p]
    rfl

/-- Key restricted-derivative identity for `H^R_{n,n+1}`:
`A_n(H^R_{n,n+1}) = -k u_0 H^R_{n,n+1}` for `k ≠ 0`, `n ≥ 1`, `u_0 ≠ 0`. -/
theorem restrictedTotalDeriv_riccatiSymPolyH_top {k : ℝ} (hk : k ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {p : JetPoint} (hu0 : jetU 0 p ≠ 0) :
    restrictedTotalDeriv k 1 n (riccatiSymPolyH k n (n + 1)) p =
      -k * jetU 0 p * riccatiSymPolyH k n (n + 1) p := by
  let q := restrictJet k 1 n p
  have hq0 : jetU 0 q ≠ 0 := by
    simp only [q, restrictJet_def, jetU_mk, Function.update_of_ne (by omega : (0 : ℕ) ≠ n)]
    exact hu0
  have hq_agree : ∀ j ≤ n - 1, q.2 j = p.2 j := fun j hj ↦
    Function.update_of_ne (by omega) _ p.2
  have htq : jetT q = jetT p := rfl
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
    simp only [Nat.add_sub_cancel, hjn, ↓reduceIte, riccatiPoly_def, htq, hPq]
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
            (fun x ↦ chainPoly k 1 (n - j) (q.1, Function.update q.2 r x)) (q.2 r) := fun j ↦ by
        have hd := (chainPoly_int_differentiableAt_coords k 1 (n - j) hq0).2 r
        rwa [Int.cast_one] at hd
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
    have hpred := restrictedTotalDeriv_chainPoly_int_pred k 1 hn hu0
    rw [Int.cast_one, Real.rpow_one] at hpred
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
    have hl_pred : l - 1 = n - j := by omega
    rw [hl_pred, Real.rpow_one] at hrec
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
    refine sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
    · intro j hj; simp only [mem_Icc] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ h; simp only [mem_Icc] at hj₁ hj₂; omega
    · intro r hr; refine ⟨r + 1, ?_, by omega⟩; simp only [mem_Icc] at hr ⊢; omega
    · intro j hj
      have hj2 : 2 ≤ j := (mem_Icc.mp hj).1
      have hjn : j ≤ n := (mem_Icc.mp hj).2
      have h_exp : (-1 : ℝ) ^ (j + 1) = -((-1 : ℝ) ^ ((j - 1) + 1)) := by
        have : j + 1 = ((j - 1) + 1) + 1 := by omega
        rw [this, pow_succ]; ring
      have h_sub1 : n + 1 - j = n - (j - 1) := by omega
      have h_sub2 : n - j + 1 = n - (j - 1) := by omega
      rw [h_exp, h_sub1, h_sub2]
      ring
  have htop_cancel :
      ((-1 : ℝ) ^ (n + 1) / ((n - n).factorial : ℝ)) * (jetT p) ^ (n - n) *
          chainPoly k 1 (n - n) p =
        (-k * jetU 0 p) * ((-1 : ℝ) ^ (n + 2) * riccatiMinusOne k p) := by
    unfold riccatiMinusOne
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
  unfold riccatiMinusOne at htop_cancel
  simp_rw [← mul_sum]
  linear_combination htop_cancel

private lemma riccatiSymPolyH_top_differentiableAt_coords (k : ℝ) (n : ℕ) (q : JetPoint) :
    DifferentiableAt ℝ (fun s ↦ riccatiSymPolyH k n (n + 1) (s, q.2)) q.1 ∧
      ∀ r : ℕ, DifferentiableAt ℝ
        (fun x ↦ riccatiSymPolyH k n (n + 1) (q.1, Function.update q.2 r x)) (q.2 r) := by
  have hfun : riccatiSymPolyH k n (n + 1) =
      fun r ↦ (∑ j ∈ Icc 1 n,
        ((-1 : ℝ) ^ (j + 1) / ((n + 1 - j).factorial : ℝ)) * (jetT r) ^ (n + 1 - j) *
          chainPoly k ((1 : ℕ) : ℝ) (n - j) r) + (-1 : ℝ) ^ (n + 2) * (1 / k) := by
    ext r
    simp only [riccatiSymPolyH_top_eq, riccatiMinusOne_def, riccatiPoly_def, Nat.cast_one]
  rw [hfun]
  simp only [jetT_def]
  refine ⟨?_, fun r ↦ ?_⟩
  · refine (DifferentiableAt.fun_sum fun j _ ↦ ?_).add_const _
    exact (((hasDerivAt_pow (n + 1 - j) q.1).differentiableAt).const_mul _).mul
      (chainPoly_nat_differentiableAt_coords k 1 (n - j) q).1
  · refine (DifferentiableAt.fun_sum fun j _ ↦ ?_).add_const _
    exact ((chainPoly_nat_differentiableAt_coords k 1 (n - j) q).2 r).const_mul _

/-- **Theorem 4 (Eq. (48))**:
For any `n ≥ 1`, `k ≠ 0`, and `u_0 ≠ 0`, the additional characteristic `ρ_{n,n+1}` of the
Riccati chain satisfies `A_n(ρ_{n,n+1}) = (u_1 / u_0 - k u_0) * ρ_{n,n+1}` on `{R_n = 0}`. -/
theorem theorem4_riccati_extra_symmetry {k : ℝ} (hk : k ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {p : JetPoint} (hu0 : jetU 0 p ≠ 0) (hRn : riccatiPoly k n p = 0) :
    restrictedTotalDeriv k 1 n (riccatiSymCharacteristic k n (n + 1)) p =
      (jetU 1 p / jetU 0 p - k * jetU 0 p) * riccatiSymCharacteristic k n (n + 1) p := by
  let q := restrictJet k 1 n p
  have hq_eq : q = p := restrictJet_eq_self_of_chainPoly_eq_zero hRn
  have hH_diff := riccatiSymPolyH_top_differentiableAt_coords k n q
  have hu0_diff := diffAt_jetU_coords 0 q
  rw [restrictedTotalDeriv_def, riccatiSymCharacteristic]
  change totalDeriv (n - 1) (fun r ↦ jetU 0 r * riccatiSymPolyH k n (n + 1) r) q = _
  rw [totalDeriv_mul (n - 1) hu0_diff.1 hH_diff.1 (fun r _ ↦ hu0_diff.2 r)
    (fun r _ ↦ hH_diff.2 r)]
  have htot_H : totalDeriv (n - 1) (riccatiSymPolyH k n (n + 1)) q =
      -k * jetU 0 p * riccatiSymPolyH k n (n + 1) p :=
    restrictedTotalDeriv_riccatiSymPolyH_top hk hn hu0
  rw [totalDeriv_jetU (Nat.zero_le _) q, htot_H, hq_eq]
  field_simp [hu0]
  ring

/-- **Theorem 4 — Evolutionary generalized symmetry invariance**:
For any `n ≥ 1` and `k ≠ 0`, the `(n + 1)`-st evolutionary vector field
`v_{ρ_{n,n+1}} = ρ_{n,n+1} ∂_u` is an additional generalized symmetry of the `n`-th order
Riccati equation `R_n = 0`: along any `C^{2n+1}` nonvanishing solution `u` of `R_n = 0` on an open
interval `s`, `v_{ρ_{n,n+1}}^{(n)}(R_n)(jetOf u t) = 0`. -/
theorem theorem4_riccati_generalized_symmetry {k : ℝ} (hk : k ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {s : Set ℝ} (hs_open : IsOpen s) {t : ℝ} (ht : t ∈ s)
    {u : ℝ → ℝ} (hu_smooth : ContDiffOn ℝ (2 * n + 1) u s)
    (hu_ne : ∀ τ ∈ s, u τ ≠ 0)
    (hsol : ∀ τ ∈ s, riccatiPoly k n (jetOf u τ) = 0) :
    evolProlong n (riccatiSymCharacteristic k n (n + 1)) (riccatiPoly k n) (jetOf u t) = 0 := by
  let idx0 : Fin n := ⟨0, Nat.pos_of_ne_zero (by omega)⟩
  let embed : ℝ × (Fin n → ℝ) → JetPoint :=
    fun q ↦ (q.1, fun r ↦ if h : r < n then q.2 ⟨r, h⟩ else 0)
  let fρ : ℝ × (Fin n → ℝ) → ℝ := fun q ↦ riccatiSymCharacteristic k n (n + 1) (embed q)
  let U : Set (ℝ × (Fin n → ℝ)) := {q | q.2 idx0 ≠ 0}
  have hU_open : IsOpen U :=
    isOpen_ne.preimage ((continuous_apply idx0).comp continuous_snd)
  have hfρ_cd : ContDiffOn ℝ n fρ U := by
    have hsum_cd : ContDiffOn ℝ ⊤
        (fun q : ℝ × (Fin n → ℝ) ↦
          ∑ j ∈ Icc 1 n,
            ((-1 : ℝ) ^ (j + 1) / ((n + 1 - j).factorial : ℝ)) * (q.1) ^ (n + 1 - j) *
              chainPoly k 1 (n - j) (embed q)) U := by
      refine ContDiffOn.sum fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
      have hjn : j ≤ n := (mem_Icc.mp hj).2
      have hcoeff : ContDiffOn ℝ ⊤
          (fun q : ℝ × (Fin n → ℝ) ↦
            ((-1 : ℝ) ^ (j + 1) / ((n + 1 - j).factorial : ℝ)) * (q.1) ^ (n + 1 - j)) U :=
        contDiffOn_const.mul ((contDiff_fst.pow (n + 1 - j)).contDiffOn)
      let proj : ℝ × (Fin n → ℝ) → Fin (n - j + 1) → ℝ :=
        fun q a ↦ q.2 ⟨a.1, by omega⟩
      have hproj_cd : ContDiff ℝ ⊤ proj :=
        contDiff_pi.2 fun a ↦
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ)
            ⟨a.1, by omega⟩).contDiff.comp contDiff_snd
      have h1 : ContDiff ℝ ⊤
          (fun x : Fin (n - j + 1) → ℝ ↦
            chainPoly k 1 (n - j)
              (0, fun r ↦ if h : r ≤ n - j then x ⟨r, Nat.lt_succ_of_le h⟩ else 0)) := by
        simpa only [Nat.cast_one] using chainPoly_nat_contDiff k 1 (n - j) 0
      have hP_congr : ContDiffOn ℝ ⊤
          (fun q : ℝ × (Fin n → ℝ) ↦ chainPoly k 1 (n - j) (embed q)) U := by
        refine ((h1.comp hproj_cd).contDiffOn (s := U)).congr fun q _ ↦ ?_
        dsimp only [Function.comp_apply, embed]
        rw [chainPoly_indep_t k 1 (n - j) 0 q.1]
        refine hasJetOrder_chainPoly k 1 (n - j) q.1 _ _ fun r hr ↦ ?_
        have hrn : r < n := by omega
        simp [proj, hr, hrn]
      exact hcoeff.mul hP_congr
    have hu0_cd : ContDiffOn ℝ ⊤ (fun q : ℝ × (Fin n → ℝ) ↦ q.2 idx0) U :=
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ)
        idx0).contDiff.comp contDiff_snd).contDiffOn
    have hprod : ContDiffOn ℝ ⊤
        (fun q : ℝ × (Fin n → ℝ) ↦
          q.2 idx0 * ((∑ j ∈ Icc 1 n,
            ((-1 : ℝ) ^ (j + 1) / ((n + 1 - j).factorial : ℝ)) * (q.1) ^ (n + 1 - j) *
              chainPoly k 1 (n - j) (embed q)) + (-1 : ℝ) ^ (n + 2) * (1 / k))) U :=
      hu0_cd.mul (hsum_cd.add contDiffOn_const)
    refine (hprod.of_le le_top).congr fun q _ ↦ ?_
    simp [fρ, riccatiSymCharacteristic, riccatiSymPolyH_top_eq, riccatiMinusOne, riccatiPoly,
      embed, jetT_def, jetU_def, idx0, show 0 < n by omega]
  have horder : HasJetOrder (n - 1) (riccatiSymCharacteristic k n (n + 1)) := by
    intro τ u₁ u₂ huv
    unfold riccatiSymCharacteristic
    rw [hasJetOrder_jetU (Nat.zero_le _) τ u₁ u₂ huv,
      hasJetOrder_riccatiSymPolyH k hn le_rfl τ u₁ u₂ huv]
  have hsol' : ∀ τ ∈ s, chainPoly k ((1 : ℤ) : ℝ) n (jetOf u τ) = 0 := by
    simpa only [Int.cast_one, riccatiPoly_def] using hsol
  have hres :
      evolProlong n (riccatiSymCharacteristic k n (n + 1))
        (chainPoly k ((1 : ℤ) : ℝ) n) (jetOf u t) = 0 := by
    refine evolProlong_chainPoly_int_eq_zero k 1 hn hs_open ht hu_smooth hu_ne hsol'
      (fun p ↦ horder p.1 _ _ fun r hr ↦ by
        have hrn : r < n := by omega
        simp [hrn])
      hU_open hfρ_cd (fun τ hτ ↦ by simpa [U, idx0] using hu_ne τ hτ) (fun τ hτ ↦ ?_)
    have hu0_τ : jetU 0 (jetOf u τ) ≠ 0 := by
      rw [jetU_def, jetOf_def]
      simpa using hu_ne τ hτ
    simp only [Int.cast_one, Real.rpow_one, mul_one]
    exact theorem4_riccati_extra_symmetry hk hn hu0_τ (hsol τ hτ)
  have hR_fn : chainPoly k 1 n = riccatiPoly k n := funext fun p ↦ (riccatiPoly_def k n p).symm
  rw [Int.cast_one, hR_fn] at hres
  exact hres

/-- Non-vacuity witness for Theorem 4: for `n = 2`, `k = 1`,
`u(t) = 2 * (t + 1) / ((t + 1)^2 + 1)` is a smooth nonvanishing solution of `R_2 = 0` on `Ioi 0`
with nonzero additional symmetry characteristic `ρ_{2,3}(jetOf u 1) ≠ 0`,
`A_2(ρ_{2,3}) = (u_1 / u_0 - u_0) ρ_{2,3}`, and `v_{ρ_{2,3}}^{(2)}(R_2)(jetOf u 1) = 0`. -/
theorem theorem4_witness :
    ∃ u : ℝ → ℝ, ContDiffOn ℝ (2 * 2 + 1) u (Set.Ioi 0) ∧
      (∀ τ ∈ Set.Ioi 0, u τ ≠ 0) ∧
      (∀ τ ∈ Set.Ioi 0, riccatiPoly 1 2 (jetOf u τ) = 0) ∧
      riccatiSymCharacteristic 1 2 3 (jetOf u 1) ≠ 0 ∧
      restrictedTotalDeriv 1 1 2 (riccatiSymCharacteristic 1 2 3) (jetOf u 1) =
        (jetU 1 (jetOf u 1) / jetU 0 (jetOf u 1) - 1 * jetU 0 (jetOf u 1)) *
          riccatiSymCharacteristic 1 2 3 (jetOf u 1) ∧
      evolProlong 2 (riccatiSymCharacteristic 1 2 3) (riccatiPoly 1 2) (jetOf u 1) = 0 := by
  let w : ℝ → ℝ := fun t ↦ (t + 1) ^ 2 + 1
  let u : ℝ → ℝ := fun t ↦ 2 * (t + 1) / w t
  have hw_pos : ∀ t : ℝ, 0 < w t := fun t ↦ by positivity
  have hu_cd : ContDiff ℝ ⊤ u :=
    (contDiff_const.mul (contDiff_id.add contDiff_const)).div
      (((contDiff_id.add contDiff_const).pow 2).add contDiff_const) fun t ↦ (hw_pos t).ne'
  have hu_cd5 : ContDiffOn ℝ (2 * 2 + 1) u (Set.Ioi 0) := (hu_cd.of_le le_top).contDiffOn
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
  have hiter1 : ∀ t : ℝ, iteratedDeriv 1 u t = 2 / w t - (u t) ^ 2 := fun t ↦ by
    rw [iteratedDeriv_one]; exact (hu_d t).deriv
  have hiter2 : ∀ t : ℝ,
      iteratedDeriv 2 u t = -2 * (2 * (t + 1)) / (w t) ^ 2 - 2 * u t * (2 / w t - (u t) ^ 2) := by
    intro t
    have heq : iteratedDeriv 1 u = fun s ↦ 2 / w s - (u s) ^ 2 := funext hiter1
    rw [iteratedDeriv_succ, heq]
    have hd_inv : HasDerivAt (fun s : ℝ ↦ 2 / w s) (-2 * (2 * (t + 1)) / (w t) ^ 2) t := by
      convert ((hw_d t).inv (hw_pos t).ne').const_mul 2 using 1
      · ext s; simp [div_eq_mul_inv]
      · ring
    have hd_sq : HasDerivAt (fun s : ℝ ↦ (u s) ^ 2) (2 * u t * (2 / w t - (u t) ^ 2)) t := by
      convert (hu_d t).pow 2 using 1; ring
    exact (hd_inv.sub hd_sq).deriv
  have hu_ne : ∀ τ ∈ Set.Ioi (0 : ℝ), u τ ≠ 0 := fun τ (hτ : 0 < τ) ↦
    div_ne_zero (by linarith) (hw_pos τ).ne'
  have hR2 : ∀ τ ∈ Set.Ioi (0 : ℝ), riccatiPoly 1 2 (jetOf u τ) = 0 := by
    intro τ _
    rw [(table1_riccati_equations 1 (jetOf u τ)).2.1, jetU_jetOf, jetU_jetOf, jetU_jetOf,
      iteratedDeriv_zero, hiter1, hiter2]
    have hwt : w τ ≠ 0 := (hw_pos τ).ne'
    dsimp only [u]; field_simp [hwt]; ring
  have hrho_ne : riccatiSymCharacteristic 1 2 3 (jetOf u 1) ≠ 0 := by
    rw [riccatiSymCharacteristic_def, riccatiSymPolyH_top_eq, riccatiMinusOne_def,
      show Icc 1 2 = {1, 2} by decide, sum_pair (by decide),
      (table1_riccati_equations 1 (jetOf u 1)).1, riccatiPoly_zero]
    simp only [jetT_jetOf, jetU_jetOf, iteratedDeriv_zero, hiter1]
    norm_num [u, w]
  have ht1 : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
  have hu0_1 : jetU 0 (jetOf u 1) ≠ 0 := by
    rw [jetU_jetOf, iteratedDeriv_zero]; exact hu_ne 1 ht1
  refine ⟨u, hu_cd5, hu_ne, hR2, hrho_ne,
    theorem4_riccati_extra_symmetry one_ne_zero (by omega) hu0_1 (hR2 1 ht1),
    theorem4_riccati_generalized_symmetry one_ne_zero (by omega) isOpen_Ioi ht1 hu_cd5 hu_ne hR2⟩

end Papers.arxiv_2104_04800
