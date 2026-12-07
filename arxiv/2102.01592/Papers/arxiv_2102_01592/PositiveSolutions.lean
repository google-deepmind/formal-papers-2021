module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. M. Feldman,
   "Solution of the Kac--Bernstein functional equation on Abelian groups in the class of positive
   functions", arXiv:2102.01592 (v1), https://arxiv.org/abs/2102.01592.
   Original paper copyright (c) 2021 G. M. Feldman, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import PaperLib.Analysis.FunctionalEquation.GroupPolynomial
public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2102_01592.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Positive Solutions of the Kac--Bernstein Functional Equation and Kannappan's Theorem A

This module formalizes Section 2 and Kannappan's Theorem A of G. M. Feldman, *Solution of the
Kac--Bernstein functional equation on Abelian groups in the class of positive functions*
(`arXiv:2102.01592v1`):

1. Real-valued specializations of parallelogram and Cauchy additive degree remarks, Djoković's
   polynomial representation (Lemma 2.1), and degree-`≤ 2` polynomial decomposition (Corollary 2.1).
2. Feldman's finite-difference decomposition theorem (Lemma 2.2) for real-valued solutions `T` of
   `Δ_[2 • k] (Δ_[h]^[2] T) x = 0`, together with its even and odd refinements and converse.
3. The general positive solution theorem (Theorem 2.1) for `IsKacBernsteinPair f g` on an
   arbitrary abelian group `X`, and its even specialization used in Section 3.
4. The completeness converse (Remark 2.1), `2`-divisible group specialization (Corollary 2.2),
   Kannappan's Theorem A on `ℝ`, the symmetric equation `IsSymmetricKacBernstein` (Corollary 2.3),
   and a non-degenerate witness on `ℤ × ZMod 2` exhibiting nontrivial quadratic, distinct linear,
   and `4`-valued `X^{(2)}`-coset terms.

## Main declarations

* `Papers.arxiv_2102_01592.isParallelogramLaw_real_iff`,
  `Papers.arxiv_2102_01592.exists_isSymmMultiAdditive_real`,
  `Papers.arxiv_2102_01592.exists_parallelogram_cauchy_of_deg_le_two_real`: real-valued
  specializations of
  Section 2 opening remarks, Lemma 2.1, and Corollary 2.1.
* `Papers.arxiv_2102_01592.exists_decomp_of_fwdDiff_two_nsmul_iter_two_eq_zero`,
  `Papers.arxiv_2102_01592.exists_even_decomp_of_fwdDiff_two_nsmul_iter_two_eq_zero`,
  `Papers.arxiv_2102_01592.isCauchyAdditive_of_odd_of_fwdDiff_two_nsmul_iter_two_eq_zero`,
  `Papers.arxiv_2102_01592.fwdDiff_two_nsmul_iter_two_eq_zero_iff`: Lemma 2.2 (``) and
  refinements.
* `Papers.arxiv_2102_01592.IsKacBernsteinPair.symm`,
  `Papers.arxiv_2102_01592.exists_exp_rep_of_pos_isKacBernsteinPair`,
  `Papers.arxiv_2102_01592.exists_exp_rep_of_pos_even_isKacBernsteinPair`: Theorem 2.1
  (``) and its
  even specialization.
* `Papers.arxiv_2102_01592.isKacBernsteinPair_exp_of_isCosetConst`,
  `Papers.arxiv_2102_01592.pos_and_isKacBernsteinPair_iff`,
  `Papers.arxiv_2102_01592.exists_exp_rep_of_nsmulSubgroup_two_eq_top_pos_isKacBernsteinPair`,
  `Papers.arxiv_2102_01592.exists_exp_rep_real_of_pos_isKacBernsteinPair`,
  `Papers.arxiv_2102_01592.exists_exp_rep_of_pos_isSymmetricKacBernstein`,
  `Papers.arxiv_2102_01592.positiveSolutions_int_prod_zmod2_witness`: Remark 2.1, Corollary 2.2,
  Theorem A,
  Corollary 2.3, and an explicit non-degenerate witness on `ℤ × ZMod 2`.

## Source correspondence

* `main.tex`:
  - Section 1, ``:
    `Papers.arxiv_2102_01592.exists_exp_rep_real_of_pos_isKacBernsteinPair`,
    `Papers.arxiv_2102_01592.pos_and_isKacBernsteinPair_real_iff`.
  - Section 2, degree remarks (``):
    `Papers.arxiv_2102_01592.isParallelogramLaw_real_iff`,
    `Papers.arxiv_2102_01592.eq_zero_or_groupPolynomialDeg_eq_two_of_parallelogram_real`,
    `Papers.arxiv_2102_01592.eq_zero_or_groupPolynomialDeg_eq_one_of_cauchy_real`.
  - Section 2, Lemma 2.1 (``):
    `Papers.arxiv_2102_01592.exists_isSymmMultiAdditive_real`.
  - Section 2, Corollary 2.1 (``):
    `Papers.arxiv_2102_01592.exists_parallelogram_cauchy_of_deg_le_two_real`,
    `Papers.arxiv_2102_01592.exists_parallelogram_cauchy_of_isGroupPolynomialOfDegLE_two_real`.
  - Section 2, Lemma 2.2 (``, ``, ``):
    `Papers.arxiv_2102_01592.exists_decomp_of_fwdDiff_two_nsmul_iter_two_eq_zero`,
    `Papers.arxiv_2102_01592.exists_even_decomp_of_fwdDiff_two_nsmul_iter_two_eq_zero`,
    `Papers.arxiv_2102_01592.isCauchyAdditive_of_odd_of_fwdDiff_two_nsmul_iter_two_eq_zero`,
    `Papers.arxiv_2102_01592.fwdDiff_two_nsmul_iter_two_eq_zero_of_decomp`,
    `Papers.arxiv_2102_01592.fwdDiff_two_nsmul_iter_two_eq_zero_iff`.
  - Section 2, Theorem 2.1 (``, ``):
    `Papers.arxiv_2102_01592.exists_exp_rep_of_pos_isKacBernsteinPair`,
    `Papers.arxiv_2102_01592.exists_exp_rep_of_pos_even_isKacBernsteinPair`.
  - Section 2, Corollary 2.2 (``):
    `Papers.arxiv_2102_01592.exists_exp_rep_of_nsmulSubgroup_two_eq_top_pos_isKacBernsteinPair`,
    `Papers.arxiv_2102_01592.pos_and_isKacBernsteinPair_iff_of_nsmulSubgroup_two_eq_top`.
  - Section 2, Corollary 2.3 (``, ``):
    `Papers.arxiv_2102_01592.exists_exp_rep_of_pos_isSymmetricKacBernstein`,
    `Papers.arxiv_2102_01592.pos_and_isSymmetricKacBernstein_iff`.
  - Section 2, Remark 2.1 (``):
    `Papers.arxiv_2102_01592.isKacBernsteinPair_exp_of_isCosetConst`,
    `Papers.arxiv_2102_01592.pos_and_isKacBernsteinPair_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open FiniteDifference
open scoped fwdDiff

namespace Papers.arxiv_2102_01592

/-! ### 1. Real-valued polynomial specializations -/

section RealPolynomials

variable {X : Type*} [AddCommGroup X]

-- Not `@[simp]`: `isParallelogramLaw_iff` already rewrites the left-hand side (`simpNF`).
/-- Real-scalar form of `FiniteDifference.IsParallelogramLaw`:
`P (x + y) + P (x - y) = 2 * (P x + P y)` for all `x, y : X`. -/
theorem isParallelogramLaw_real_iff {P : X → ℝ} :
    IsParallelogramLaw P ↔ ∀ x y : X, P (x + y) + P (x - y) = 2 * (P x + P y) := by
  simp only [isParallelogramLaw_iff, nsmul_eq_mul, Nat.cast_ofNat]

/-- Every real-valued function satisfying the parallelogram equation
`P (x + y) + P (x - y) = 2 * (P x + P y)` is either identically zero or a group polynomial of
degree `2`. -/
theorem eq_zero_or_groupPolynomialDeg_eq_two_of_parallelogram_real {P : X → ℝ}
    (hP : ∀ x y : X, P (x + y) + P (x - y) = 2 * (P x + P y)) :
    P = 0 ∨ GroupPolynomial.groupPolynomialDegree P = 2 :=
  (isParallelogramLaw_real_iff.mpr hP).eq_zero_or_groupPolynomialDegree_eq_two

/-- Every real-valued function satisfying Cauchy's functional equation `l (x + y) = l x + l y` is
either identically zero or a group polynomial of degree `1`. -/
theorem eq_zero_or_groupPolynomialDeg_eq_one_of_cauchy_real {l : X → ℝ}
    (hl : ∀ x y : X, l (x + y) = l x + l y) :
    l = 0 ∨ GroupPolynomial.groupPolynomialDegree l = 1 :=
  (isCauchyAdditive_iff.mpr hl).eq_zero_or_groupPolynomialDegree_eq_one

/-- Every real-valued function `T : X → ℝ` satisfying `Δ_[h]^[n + 1] T x = 0` decomposes as
`a₀ + ∑ j : Fin n, (a j).evalDiag x` for symmetric `(j + 1)`-multilinear maps
`a j : MultilinearMap ℤ (fun _ : Fin (j.1 + 1) ↦ X) ℝ`. -/
theorem exists_isSymmMultiAdditive_real {n : ℕ} {T : X → ℝ}
    (hT : ∀ h x : X, Δ_[h]^[n + 1] T x = 0) :
    GroupPolynomial.IsGeneralizedPolynomialOfDegLe n T :=
  (GroupPolynomial.isGroupPolynomialOfDegLe_of_forall_fwdDiff_iter_eq_zero
    fun x h ↦ hT h x).isGeneralizedPolynomialOfDegLe

/-- Every real-valued group polynomial `T : X → ℝ` with
`GroupPolynomial.groupPolynomialDegree T ≤ 2` decomposes as `T x = P x + l x + r`, where `P`
satisfies the parallelogram law, `l` is Cauchy additive, and `r : ℝ` is constant. -/
theorem exists_parallelogram_cauchy_of_deg_le_two_real {T : X → ℝ}
    (hT : GroupPolynomial.IsGroupPolynomial T)
    (hdeg : GroupPolynomial.groupPolynomialDegree T ≤ 2) :
    ∃ (P l : X → ℝ) (r : ℝ),
      IsParallelogramLaw P ∧ IsCauchyAdditive l ∧ ∀ x : X, T x = P x + l x + r :=
  exists_parallelogram_cauchy_of_groupPolynomialDegree_le_two hT hdeg

/-- Every `T : X → ℝ` satisfying `GroupPolynomial.IsGroupPolynomialOfDegLe 2 T` decomposes as
`T x = P x + l x + r`, where `P` satisfies the parallelogram law, `l` is Cauchy additive, and
`r : ℝ` is constant. -/
theorem exists_parallelogram_cauchy_of_isGroupPolynomialOfDegLE_two_real {T : X → ℝ}
    (hT : GroupPolynomial.IsGroupPolynomialOfDegLe 2 T) :
    ∃ (P l : X → ℝ) (r : ℝ),
      IsParallelogramLaw P ∧ IsCauchyAdditive l ∧ ∀ x : X, T x = P x + l x + r :=
  isGroupPolynomialOfDegLe_two_iff.mp hT

end RealPolynomials

/-! ### 2. Feldman's finite-difference decomposition theorem -/

section LemmaTwoTwo

variable {X : Type*} [AddCommGroup X]

private lemma fwdDiff_iter_two_apply {T : X → ℝ} (h x : X) :
    Δ_[h]^[2] T x = T (x + 2 • h) - 2 * T (x + h) + T x := by
  change (T (x + h + h) - T (x + h)) - (T (x + h) - T x) = _
  rw [two_nsmul, add_assoc]; ring

private lemma fwdDiff_two_nsmul_iter_two_eq_nine {T : X → ℝ}
    (hT : ∀ k h x : X, Δ_[2 • k] (Δ_[h]^[2] T) x = 0) (x h : X) :
    T (x + 4 • h) - 2 * T (x + 3 • h) + 2 * T (x + h) - T x = 0 := by
  have h0 := hT h h x
  change Δ_[h]^[2] T (x + 2 • h) - Δ_[h]^[2] T x = 0 at h0
  rw [fwdDiff_iter_two_apply, fwdDiff_iter_two_apply] at h0
  rw [show x + 2 • h + 2 • h = x + 4 • h by rw [show (4 : ℕ) = 2 + 2 by rfl, add_nsmul, add_assoc],
    show x + 2 • h + h = x + 3 • h by
      rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, one_nsmul, add_assoc]] at h0
  linarith

private lemma fwdDiff_two_nsmul_iter_two_neg {T : X → ℝ}
    (hT : ∀ k h x : X, Δ_[2 • k] (Δ_[h]^[2] T) x = 0) :
    ∀ k h x : X, Δ_[2 • k] (Δ_[h]^[2] (fun y ↦ T (-y))) x = 0 := by
  intro k h x
  have hneg : ∀ y : X, Δ_[h]^[2] (fun z ↦ T (-z)) y = Δ_[h]^[2] T (-y - 2 • h) := fun y ↦ by
    rw [fwdDiff_iter_two_apply, fwdDiff_iter_two_apply]
    rw [sub_add_cancel, show -y - 2 • h + h = -(y + h) by rw [two_nsmul]; abel,
      show -(y + 2 • h) = -y - 2 • h by abel]
    ring
  change Δ_[h]^[2] (fun z ↦ T (-z)) (x + 2 • k) - Δ_[h]^[2] (fun z ↦ T (-z)) x = 0
  rw [hneg (x + 2 • k), hneg x]
  have hmain := hT k h (-(x + 2 • k) - 2 • h)
  change Δ_[h]^[2] T ((-(x + 2 • k) - 2 • h) + 2 • k) -
    Δ_[h]^[2] T (-(x + 2 • k) - 2 • h) = 0 at hmain
  rw [show -(x + 2 • k) - 2 • h + 2 • k = -x - 2 • h by abel] at hmain
  linarith

private lemma fwdDiff_two_nsmul_iter_two_sub_const {T : X → ℝ}
    (hT : ∀ k h x : X, Δ_[2 • k] (Δ_[h]^[2] T) x = 0) (c : ℝ) :
    ∀ k h x : X, Δ_[2 • k] (Δ_[h]^[2] (fun y ↦ T y - c)) x = 0 := fun k h x ↦ by
  have hsub : ∀ y : X, Δ_[h]^[2] (fun z ↦ T z - c) y = Δ_[h]^[2] T y := fun y ↦ by
    rw [fwdDiff_iter_two_apply, fwdDiff_iter_two_apply]; ring
  change Δ_[h]^[2] (fun z ↦ T z - c) (x + 2 • k) - Δ_[h]^[2] (fun z ↦ T z - c) x = 0
  rw [hsub, hsub]; exact hT k h x

private lemma fwdDiff_two_nsmul_iter_two_add {T₁ T₂ : X → ℝ}
    (hT₁ : ∀ k h x : X, Δ_[2 • k] (Δ_[h]^[2] T₁) x = 0)
    (hT₂ : ∀ k h x : X, Δ_[2 • k] (Δ_[h]^[2] T₂) x = 0) :
    ∀ k h x : X, Δ_[2 • k] (Δ_[h]^[2] (fun y ↦ T₁ y + T₂ y)) x = 0 := fun k h x ↦ by
  have hadd : ∀ y : X, Δ_[h]^[2] (fun z ↦ T₁ z + T₂ z) y = Δ_[h]^[2] T₁ y + Δ_[h]^[2] T₂ y :=
    fun y ↦ by rw [fwdDiff_iter_two_apply, fwdDiff_iter_two_apply, fwdDiff_iter_two_apply]; ring
  change Δ_[h]^[2] (fun z ↦ T₁ z + T₂ z) (x + 2 • k) - Δ_[h]^[2] (fun z ↦ T₁ z + T₂ z) x = 0
  rw [hadd, hadd]
  have e₁ := hT₁ k h x; have e₂ := hT₂ k h x
  change Δ_[h]^[2] T₁ (x + 2 • k) - Δ_[h]^[2] T₁ x = 0 at e₁
  change Δ_[h]^[2] T₂ (x + 2 • k) - Δ_[h]^[2] T₂ x = 0 at e₂
  linarith

private lemma fwdDiff_two_nsmul_iter_two_smul {T : X → ℝ}
    (hT : ∀ k h x : X, Δ_[2 • k] (Δ_[h]^[2] T) x = 0) (c : ℝ) :
    ∀ k h x : X, Δ_[2 • k] (Δ_[h]^[2] (fun y ↦ c * T y)) x = 0 := fun k h x ↦ by
  have hsmul : ∀ y : X, Δ_[h]^[2] (fun z ↦ c * T z) y = c * Δ_[h]^[2] T y := fun y ↦ by
    rw [fwdDiff_iter_two_apply, fwdDiff_iter_two_apply]; ring
  change Δ_[h]^[2] (fun z ↦ c * T z) (x + 2 • k) - Δ_[h]^[2] (fun z ↦ c * T z) x = 0
  rw [hsmul, hsmul]
  have e := hT k h x
  change Δ_[h]^[2] T (x + 2 • k) - Δ_[h]^[2] T x = 0 at e
  rw [← mul_sub, e, mul_zero]

private lemma local_nsmul_decomp {T : X → ℝ}
    (hT : ∀ k h x : X, Δ_[2 • k] (Δ_[h]^[2] T) x = 0) (z : X) :
    ∃ (P l : X → ℝ) (A : X → X → ℝ) (s : ℝ),
      IsParallelogramLaw P ∧ IsCauchyAdditive l ∧
      (∀ x y : X, A x y = A y x) ∧
      (∀ x₁ x₂ y : X, A (x₁ + x₂) y = A x₁ y + A x₂ y) ∧
      (∀ x y₁ y₂ : X, A x (y₁ + y₂) = A x y₁ + A x y₂) ∧
      (∀ x : X, P x = A x x) ∧
      (∀ u ∈ nsmulSubgroup X 2, T (z + u) = P u + l u + s) := by
  let H := nsmulSubgroup X 2
  have hdeg : GroupPolynomial.IsGroupPolynomialOfDegLe 2 (fun u : H ↦ T (z + u.1)) :=
    GroupPolynomial.isGroupPolynomialOfDegLe_of_forall_fwdDiff_iter_eq_zero fun u k ↦ by
      obtain ⟨a, ha⟩ := mem_nsmulSubgroup_iff.mp k.2
      rw [Function.iterate_succ_apply']
      have h2 : ∀ v : H, (Δ_[k]^[2] (fun w : H ↦ T (z + w.1))) v = Δ_[k.1]^[2] T (z + v.1) := by
        intro v
        rw [fwdDiff_iter_two_apply, fwdDiff_iter_two_apply]
        have h2k : ((2 • k : H) : X) = 2 • (k : X) := by simp [two_nsmul]
        rw [AddSubgroup.coe_add, AddSubgroup.coe_add, h2k, add_assoc, add_assoc]
      change (Δ_[k]^[2] (fun w : H ↦ T (z + w.1))) (u + k) -
        (Δ_[k]^[2] (fun w : H ↦ T (z + w.1))) u = 0
      rw [h2 (u + k), h2 u, AddSubgroup.coe_add, ← add_assoc, ← ha]
      have ha0 := hT a k.1 (z + u.1)
      change Δ_[k.1]^[2] T (z + u.1 + 2 • a) - Δ_[k.1]^[2] T (z + u.1) = 0 at ha0
      simpa [ha] using ha0
  obtain ⟨P₀, l₀, s, hP₀, hl₀, hT₀⟩ := isGroupPolynomialOfDegLe_two_iff.mp hdeg
  obtain ⟨A₀, hA₀_symm, ⟨hA₀_1, hA₀_2⟩, hP₀A⟩ :=
    isParallelogramLaw_iff_exists_symm_biadditive.mp hP₀
  let φ : X →+ H :=
    { toFun := fun x ↦ ⟨2 • x, nsmul_mem_nsmulSubgroup 2 x⟩
      map_zero' := Subtype.ext (nsmul_zero 2)
      map_add' := fun x y ↦ Subtype.ext (nsmul_add x y 2) }
  let P : X → ℝ := fun x ↦ (1 / 4 : ℝ) * P₀ (φ x)
  let l : X → ℝ := fun x ↦ (1 / 2 : ℝ) * l₀ (φ x)
  let A : X → X → ℝ := fun x y ↦ (1 / 4 : ℝ) * A₀ (φ x) (φ y)
  have hP : IsParallelogramLaw P := isParallelogramLaw_real_iff.mpr fun x y ↦ by
    have hp := isParallelogramLaw_real_iff.mp hP₀ (φ x) (φ y)
    dsimp only [P]; rw [φ.map_add, φ.map_sub]; linarith
  have hl : IsCauchyAdditive l := isCauchyAdditive_iff.mpr fun x y ↦ by
    dsimp only [l]; rw [φ.map_add, isCauchyAdditive_iff.mp hl₀]; ring
  refine ⟨P, l, A, s, hP, hl, fun x y ↦ by dsimp only [A]; rw [hA₀_symm],
    fun x₁ x₂ y ↦ by dsimp only [A]; rw [φ.map_add, hA₀_1]; ring,
    fun x y₁ y₂ ↦ by dsimp only [A]; rw [φ.map_add, hA₀_2]; ring,
    fun x ↦ by dsimp only [P, A]; rw [hP₀A], fun u hu ↦ ?_⟩
  let uH : H := ⟨u, hu⟩
  have hφu : φ u = 2 • uH := Subtype.ext rfl
  have hPu : P u = P₀ uH := by
    dsimp only [P]; rw [hφu, hP₀.map_two_nsmul, nsmul_eq_mul, Nat.cast_ofNat]; ring
  have hlu : l u = l₀ uH := by
    dsimp only [l]; rw [hφu, hl₀.map_nsmul 2 uH, nsmul_eq_mul, Nat.cast_ofNat]; ring
  rw [hPu, hlu]
  exact hT₀ uH

private lemma biadditive_neg_one {A : X → X → ℝ}
    (hA1 : ∀ x₁ x₂ y : X, A (x₁ + x₂) y = A x₁ y + A x₂ y)
    (hA2 : ∀ x y₁ y₂ : X, A x (y₁ + y₂) = A x y₁ + A x y₂) :
    (∀ y : X, A 0 y = 0) ∧ (∀ x : X, A x 0 = 0) ∧
    (∀ x y : X, A (-x) y = -A x y) ∧ (∀ x y : X, A x (-y) = -A x y) := by
  have h01 : ∀ y : X, A 0 y = 0 := fun y ↦ by
    have h := hA1 0 0 y; rw [zero_add] at h; linarith
  have h02 : ∀ x : X, A x 0 = 0 := fun x ↦ by
    have h := hA2 x 0 0; rw [zero_add] at h; linarith
  have hn1 : ∀ x y : X, A (-x) y = -A x y := fun x y ↦ by
    have h := hA1 (-x) x y; rw [neg_add_cancel, h01] at h; linarith
  have hn2 : ∀ x y : X, A x (-y) = -A x y := fun x y ↦ by
    have h := hA2 x (-y) y; rw [neg_add_cancel, h02] at h; linarith
  exact ⟨h01, h02, hn1, hn2⟩

private lemma two_neg_nsmul_sub_mem {z w : X} (hw : w ∈ nsmulSubgroup X 2) :
    -(2 • z) - w ∈ nsmulSubgroup X 2 := by
  refine (nsmulSubgroup X 2).sub_mem ?_ hw
  exact mem_nsmulSubgroup_iff.mpr ⟨-z, by rw [two_nsmul, two_nsmul]; abel⟩

private lemma quad_eval_neg_two_z_sub {P : X → ℝ} {A : X → X → ℝ}
    (hA_symm : ∀ x y : X, A x y = A y x)
    (hA1 : ∀ x₁ x₂ y : X, A (x₁ + x₂) y = A x₁ y + A x₂ y)
    (hA2 : ∀ x y₁ y₂ : X, A x (y₁ + y₂) = A x y₁ + A x y₂)
    (hPA : ∀ x : X, P x = A x x) (hP : IsParallelogramLaw P) (z w : X) :
    P (-(2 • z) - w) = 4 * P z + 4 * A z w + P w := by
  have hevP : P (-(2 • z) - w) = P (2 • z + w) := by
    rw [← hP.map_neg (2 • z + w)]; congr 1; abel
  rw [hevP, hPA (2 • z + w), two_nsmul]
  rw [hA1 (z + z) w, hA1 z z (z + z + w), hA2 z (z + z) w, hA2 z z z,
    hA2 w (z + z) w, hA2 w z z, hA_symm w z, hPA z, hPA w]
  ring

private lemma linear_eval_neg_two_z_sub {l : X → ℝ} (hl : IsCauchyAdditive l) (z w : X) :
    l (-(2 • z) - w) = -2 * l z - l w := by
  rw [sub_eq_add_neg, isCauchyAdditive_iff.mp hl, hl.map_neg, hl.map_neg,
    hl.map_nsmul 2 z, nsmul_eq_mul, Nat.cast_ofNat]
  ring

private lemma local_nsmul_even_coset {E : X → ℝ}
    (hE : ∀ k h x : X, Δ_[2 • k] (Δ_[h]^[2] E) x = 0)
    (heven : ∀ x : X, E (-x) = E x) (z : X) :
    ∃ (P : X → ℝ) (r : ℝ), IsParallelogramLaw P ∧
      ∀ u ∈ nsmulSubgroup X 2, E (z + u) = P (z + u) + r := by
  obtain ⟨P, l, A, s, hP, hl, hA_symm, hA1, hA2, hPA, hEu⟩ := local_nsmul_decomp hE z
  have hl_eq : ∀ u ∈ nsmulSubgroup X 2, l u = 2 * A z u := by
    intro u hu
    have h1 := hEu u hu
    have h2 := hEu (-(2 • z) - u) (two_neg_nsmul_sub_mem hu)
    rw [show z + (-(2 • z) - u) = -(z + u) by rw [two_nsmul]; abel, heven (z + u), h1,
      quad_eval_neg_two_z_sub hA_symm hA1 hA2 hPA hP z u, linear_eval_neg_two_z_sub hl z u] at h2
    have hconst : 4 * P z - 2 * l z = 0 := by
      have hz0 := hEu 0 (nsmulSubgroup X 2).zero_mem
      have hz2 := hEu (-(2 • z) - 0) (two_neg_nsmul_sub_mem (nsmulSubgroup X 2).zero_mem)
      rw [show z + (-(2 • z) - 0) = -z by rw [two_nsmul]; abel, heven z, sub_zero] at hz2
      rw [add_zero, hP.apply_zero, hl.apply_zero, zero_add, zero_add] at hz0
      rw [hz0] at hz2
      have hP0 : P (-(2 • z)) = 4 * P z := by
        rw [hP.map_neg, hP.map_two_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
      have hl0 : l (-(2 • z)) = -2 * l z := by
        rw [hl.map_neg, hl.map_nsmul 2 z, nsmul_eq_mul, Nat.cast_ofNat]; ring
      rw [hP0, hl0] at hz2
      linarith
    linarith
  refine ⟨P, -P z + s, hP, fun u hu ↦ ?_⟩
  rw [hEu u hu, hl_eq u hu, hPA (z + u), hA1, hA2, hA2, hPA z, hPA u, hA_symm u z]
  ring

private lemma local_nsmul_odd_eq {O : X → ℝ}
    (hO : ∀ k h x : X, Δ_[2 • k] (Δ_[h]^[2] O) x = 0)
    (hodd : ∀ x : X, O (-x) = -O x) (z : X) :
    ∃ l : X → ℝ, IsCauchyAdditive l ∧
      ∀ u ∈ nsmulSubgroup X 2, O (z + u) = l (z + u) := by
  obtain ⟨P, l, A, s, hP, hl, hA_symm, hA1, hA2, hPA, hOu⟩ := local_nsmul_decomp hO z
  obtain ⟨_, h02, _, hn2⟩ := biadditive_neg_one hA1 hA2
  have hP_zero : ∀ u ∈ nsmulSubgroup X 2, P u = 0 := by
    intro u hu
    have hrel : ∀ w ∈ nsmulSubgroup X 2,
        2 * P w + 4 * A z w + (4 * P z - 2 * l z + 2 * s) = 0 := by
      intro w hw
      have h1 := hOu w hw
      have h2 := hOu (-(2 • z) - w) (two_neg_nsmul_sub_mem hw)
      rw [show z + (-(2 • z) - w) = -(z + w) by rw [two_nsmul]; abel, hodd (z + w), h1,
        quad_eval_neg_two_z_sub hA_symm hA1 hA2 hPA hP z w, linear_eval_neg_two_z_sub hl z w] at h2
      linarith
    have hc0 := hrel 0 (nsmulSubgroup X 2).zero_mem
    rw [hP.apply_zero, h02, mul_zero, mul_zero, zero_add, zero_add] at hc0
    have hp := hrel u hu
    have hm := hrel (-u) ((nsmulSubgroup X 2).neg_mem hu)
    rw [hP.map_neg, hn2, hc0, add_zero] at hm
    rw [hc0, add_zero] at hp
    linarith
  have hs_eq : s = l z := by
    have hv0 := two_neg_nsmul_sub_mem (z := z) (nsmulSubgroup X 2).zero_mem
    have h1 := hOu 0 (nsmulSubgroup X 2).zero_mem
    have h2 := hOu (-(2 • z) - 0) hv0
    rw [show z + (-(2 • z) - 0) = -z by rw [two_nsmul]; abel, hodd z] at h2
    rw [add_zero, hP.apply_zero, hl.apply_zero, zero_add, zero_add] at h1
    have hP2z : P (-(2 • z) - 0) = 0 := hP_zero (-(2 • z) - 0) hv0
    have hl2z : l (-(2 • z) - 0) = -2 * l z := by
      rw [sub_zero, hl.map_neg, hl.map_nsmul 2 z, nsmul_eq_mul, Nat.cast_ofNat]; ring
    rw [hP2z, hl2z, h1] at h2
    linarith
  refine ⟨l, hl, fun u hu ↦ ?_⟩
  rw [hOu u hu, hP_zero u hu, zero_add, hs_eq, isCauchyAdditive_iff.mp hl]
  ring

/-- Any even function `T : X → ℝ` satisfying `Δ_[2 • k] (Δ_[h]^[2] T) x = 0` for all `k, h, x : X`
decomposes as `T x = P x + r x` with `IsParallelogramLaw P` and
`IsCosetConst (nsmulSubgroup X 2) r`. -/
theorem exists_even_decomp_of_fwdDiff_two_nsmul_iter_two_eq_zero {T : X → ℝ}
    (hT : ∀ k h x : X, Δ_[2 • k] (Δ_[h]^[2] T) x = 0) (heven : ∀ x : X, T (-x) = T x) :
    ∃ P r : X → ℝ, IsParallelogramLaw P ∧ IsCosetConst (nsmulSubgroup X 2) r ∧
      ∀ x : X, T x = P x + r x := by
  let E : X → ℝ := fun x ↦ T x - T 0
  have hE : ∀ k h x : X, Δ_[2 • k] (Δ_[h]^[2] E) x = 0 :=
    fwdDiff_two_nsmul_iter_two_sub_const hT (T 0)
  have hE_even : ∀ x : X, E (-x) = E x := fun x ↦ by dsimp only [E]; rw [heven x]
  have hE0 : E 0 = 0 := sub_self (T 0)
  obtain ⟨P₀, r₀, hP₀, hE_0⟩ := local_nsmul_even_coset hE hE_even 0
  have hr₀ : r₀ = 0 := by
    have h0 := hE_0 0 (nsmulSubgroup X 2).zero_mem
    rw [zero_add, hE0, hP₀.apply_zero, zero_add] at h0
    exact h0.symm
  have hE_H : ∀ u ∈ nsmulSubgroup X 2, E u = P₀ u := fun u hu ↦ by
    have h := hE_0 u hu; rw [zero_add, hr₀, add_zero] at h; exact h
  have hP_eq : ∀ z : X, ∃ r_z : ℝ, ∀ u ∈ nsmulSubgroup X 2, E (z + u) = P₀ (z + u) + r_z := by
    intro z
    obtain ⟨P_z, r_z, hP_z, hE_z⟩ := local_nsmul_even_coset hE hE_even z
    have h_ten : ∀ w : X, P₀ (z + 2 • w) = P_z (z + 2 • w) := by
      intro w
      have h9 := fwdDiff_two_nsmul_iter_two_eq_nine hE 0 (z + 2 • w)
      rw [zero_add, zero_add, zero_add, hE0, sub_zero] at h9
      have h4_mem : 4 • (z + 2 • w) ∈ nsmulSubgroup X 2 :=
        mem_nsmulSubgroup_iff.mpr ⟨2 • (z + 2 • w), by rw [← mul_nsmul]⟩
      have h4_eq : E (4 • (z + 2 • w)) = 16 * P₀ (z + 2 • w) := by
        rw [hE_H _ h4_mem, ← natCast_zsmul (z + 2 • w) 4, Nat.cast_ofNat,
          hP₀.map_zsmul 4 (z + 2 • w), zsmul_eq_mul]
        norm_num
      have h3_mem : 2 • z + 6 • w ∈ nsmulSubgroup X 2 :=
        mem_nsmulSubgroup_iff.mpr ⟨z + 3 • w, by rw [smul_add, ← mul_nsmul]⟩
      have h3_shift : 3 • (z + 2 • w) = z + (2 • z + 6 • w) := by
        rw [smul_add, ← mul_nsmul, show (3 : ℕ) = 1 + 2 by rfl, add_nsmul, one_nsmul, add_assoc]
      have h3_eq : E (3 • (z + 2 • w)) = 9 * P_z (z + 2 • w) + r_z := by
        rw [h3_shift, hE_z _ h3_mem, ← h3_shift, ← natCast_zsmul (z + 2 • w) 3, Nat.cast_ofNat,
          hP_z.map_zsmul 3 (z + 2 • w), zsmul_eq_mul]
        norm_num
      have h1_eq : E (z + 2 • w) = P_z (z + 2 • w) + r_z :=
        hE_z (2 • w) (nsmul_mem_nsmulSubgroup 2 w)
      rw [h4_eq, h3_eq, h1_eq] at h9
      linarith
    have hQ : IsParallelogramLaw (P₀ - P_z) := isParallelogramLaw_real_iff.mpr fun a b ↦ by
      have ha := isParallelogramLaw_real_iff.mp hP₀ a b
      have hb := isParallelogramLaw_real_iff.mp hP_z a b
      simp only [Pi.sub_apply]
      linarith
    have hPQ : ∀ w : X, P_z w = P₀ w := by
      intro w
      have hQ_shift : ∀ v : X, (P₀ - P_z) (z + 2 • v) = 0 := fun v ↦ by
        simp only [Pi.sub_apply, sub_eq_zero]; exact h_ten v
      have hQz : (P₀ - P_z) z = 0 := by simpa using hQ_shift 0
      have hQp := isParallelogramLaw_real_iff.mp hQ z (2 • w)
      have hQm : z - 2 • w = z + 2 • (-w) := by rw [two_nsmul, two_nsmul]; abel
      rw [hQ_shift w, hQm, hQ_shift (-w), hQz, zero_add, zero_add] at hQp
      have hQ2w : (P₀ - P_z) (2 • w) = 0 := by linarith
      have hQmul := hQ.map_two_nsmul w
      rw [hQ2w, nsmul_eq_mul, Nat.cast_ofNat] at hQmul
      have hQw0 : (P₀ - P_z) w = 0 := by linarith
      simp only [Pi.sub_apply, sub_eq_zero] at hQw0
      exact hQw0.symm
    exact ⟨r_z, fun u hu ↦ by rw [hE_z u hu, hPQ]⟩
  refine ⟨P₀, fun x ↦ T x - P₀ x, hP₀, ?_, fun x ↦ by ring⟩
  rw [isCosetConst_iff]
  intro x y hxy
  obtain ⟨r_y, hEy⟩ := hP_eq y
  have hx := hEy (x - y) hxy
  have hy := hEy 0 (nsmulSubgroup X 2).zero_mem
  rw [add_sub_cancel] at hx
  rw [add_zero] at hy
  dsimp only [E] at hx hy
  linarith

/-- Any odd function `T : X → ℝ` satisfying `Δ_[2 • k] (Δ_[h]^[2] T) x = 0` for all `k, h, x : X`
is Cauchy additive. -/
theorem isCauchyAdditive_of_odd_of_fwdDiff_two_nsmul_iter_two_eq_zero {T : X → ℝ}
    (hT : ∀ k h x : X, Δ_[2 • k] (Δ_[h]^[2] T) x = 0) (hodd : ∀ x : X, T (-x) = -T x) :
    IsCauchyAdditive T := by
  have hT0 : T 0 = 0 := by have h := hodd 0; rw [neg_zero] at h; linarith
  obtain ⟨l₀, hl₀, hT_0⟩ := local_nsmul_odd_eq hT hodd 0
  have hT_H : ∀ u ∈ nsmulSubgroup X 2, T u = l₀ u := fun u hu ↦ by
    have h := hT_0 u hu; rwa [zero_add] at h
  have hT_eq : ∀ z : X, T z = l₀ z := by
    intro z
    obtain ⟨l_z, hl_z, hT_z⟩ := local_nsmul_odd_eq hT hodd z
    have h9 := fwdDiff_two_nsmul_iter_two_eq_nine hT 0 z
    rw [zero_add, zero_add, zero_add, hT0, sub_zero] at h9
    have h4_mem : 4 • z ∈ nsmulSubgroup X 2 :=
      mem_nsmulSubgroup_iff.mpr ⟨2 • z, by rw [← mul_nsmul]⟩
    have h4_eq : T (4 • z) = 4 * l₀ z := by
      rw [hT_H _ h4_mem, hl₀.map_nsmul 4 z, nsmul_eq_mul, Nat.cast_ofNat]
    have h3_shift : 3 • z = z + 2 • z := by
      rw [show (3 : ℕ) = 1 + 2 by rfl, add_nsmul, one_nsmul]
    have h3_eq : T (3 • z) = 3 * l_z z := by
      rw [h3_shift, hT_z _ (nsmul_mem_nsmulSubgroup 2 z), ← h3_shift, hl_z.map_nsmul 3 z,
        nsmul_eq_mul, Nat.cast_ofNat]
    have h1_eq : T z = l_z z := by
      have h := hT_z 0 (nsmulSubgroup X 2).zero_mem; rwa [add_zero] at h
    rw [h4_eq, h3_eq, h1_eq] at h9
    linarith
  rw [isCauchyAdditive_iff]
  intro x y
  rw [hT_eq (x + y), hT_eq x, hT_eq y]
  exact isCauchyAdditive_iff.mp hl₀ x y

/-- Every function `T : X → ℝ` satisfying `Δ_[2 • k] (Δ_[h]^[2] T) x = 0` for all `k, h, x : X`
decomposes as `T x = P x + l x + r x`, where `P` satisfies the parallelogram law, `l` is Cauchy
additive, and `r` is constant on cosets of `nsmulSubgroup X 2`. -/
theorem exists_decomp_of_fwdDiff_two_nsmul_iter_two_eq_zero {T : X → ℝ}
    (hT : ∀ k h x : X, Δ_[2 • k] (Δ_[h]^[2] T) x = 0) :
    ∃ P l r : X → ℝ, IsParallelogramLaw P ∧ IsCauchyAdditive l ∧
      IsCosetConst (nsmulSubgroup X 2) r ∧ ∀ x : X, T x = P x + l x + r x := by
  let T_even : X → ℝ := fun x ↦ (1 / 2 : ℝ) * (T x + T (-x))
  let T_odd : X → ℝ := fun x ↦ (1 / 2 : ℝ) * (T x - T (-x))
  have hT_neg := fwdDiff_two_nsmul_iter_two_neg hT
  have hTe : ∀ k h x : X, Δ_[2 • k] (Δ_[h]^[2] T_even) x = 0 :=
    fwdDiff_two_nsmul_iter_two_smul (fwdDiff_two_nsmul_iter_two_add hT hT_neg) (1 / 2)
  have hTo : ∀ k h x : X, Δ_[2 • k] (Δ_[h]^[2] T_odd) x = 0 := by
    have hneg_smul := fwdDiff_two_nsmul_iter_two_smul hT_neg (-1 : ℝ)
    have hdiff : ∀ y : X, T y - T (-y) = T y + (-1 : ℝ) * T (-y) := fun y ↦ by ring
    simpa only [T_odd, hdiff] using
      fwdDiff_two_nsmul_iter_two_smul (fwdDiff_two_nsmul_iter_two_add hT hneg_smul) (1 / 2)
  obtain ⟨P, r, hP, hr, hTe_eq⟩ := exists_even_decomp_of_fwdDiff_two_nsmul_iter_two_eq_zero hTe
    (fun x ↦ by dsimp only [T_even]; rw [neg_neg, add_comm])
  have hl : IsCauchyAdditive T_odd := isCauchyAdditive_of_odd_of_fwdDiff_two_nsmul_iter_two_eq_zero
    hTo (fun x ↦ by dsimp only [T_odd]; rw [neg_neg]; ring)
  refine ⟨P, T_odd, r, hP, hl, hr, fun x ↦ ?_⟩
  have hsum : T x = T_even x + T_odd x := by dsimp only [T_even, T_odd]; ring
  rw [hsum, hTe_eq x]
  ring

/-- Every function `T : X → ℝ` of the form `P x + l x + r x` with `IsParallelogramLaw P`,
`IsCauchyAdditive l`, and `IsCosetConst (nsmulSubgroup X 2) r` satisfies
`Δ_[2 • k] (Δ_[h]^[2] T) x = 0` for all `k, h, x : X`. -/
theorem fwdDiff_two_nsmul_iter_two_eq_zero_of_decomp {T P l r : X → ℝ}
    (hP : IsParallelogramLaw P) (hl : IsCauchyAdditive l)
    (hr : IsCosetConst (nsmulSubgroup X 2) r) (hT : ∀ x : X, T x = P x + l x + r x) :
    ∀ k h x : X, Δ_[2 • k] (Δ_[h]^[2] T) x = 0 := by
  intro k h x
  have h2 : ∀ y : X, Δ_[h]^[2] T y = 2 * P h + Δ_[h]^[2] r y := fun y ↦ by
    rw [fwdDiff_iter_two_apply, hT, hT, hT, fwdDiff_iter_two_apply]
    have hp := hP.fwdDiff_two_eq h y
    rw [fwdDiff_iter_two_apply, nsmul_eq_mul, Nat.cast_ofNat] at hp
    have hl2 : l (y + 2 • h) - 2 * l (y + h) + l y = 0 := by
      rw [two_nsmul, ← add_assoc, isCauchyAdditive_iff.mp hl (y + h) h,
        isCauchyAdditive_iff.mp hl y h]
      ring
    linarith
  change Δ_[h]^[2] T (x + 2 • k) - Δ_[h]^[2] T x = 0
  rw [h2 (x + 2 • k), h2 x, fwdDiff_iter_two_apply, fwdDiff_iter_two_apply]
  have hk2 : 2 • k ∈ nsmulSubgroup X 2 := nsmul_mem_nsmulSubgroup 2 k
  have ha : r (x + 2 • k + 2 • h) = r (x + 2 • h) := by
    rw [add_right_comm x (2 • k) (2 • h)]; exact hr.apply_add_of_mem _ hk2
  have hb : r (x + 2 • k + h) = r (x + h) := by
    rw [add_right_comm x (2 • k) h]; exact hr.apply_add_of_mem _ hk2
  have hc : r (x + 2 • k) = r x := hr.apply_add_of_mem _ hk2
  rw [ha, hb, hc]
  ring

/-- Characterization of real-valued solutions of `Δ_[2 • k] (Δ_[h]^[2] T) x = 0`: the equation
holds for all `k, h, x : X` if and only if `T x = P x + l x + r x` with `IsParallelogramLaw P`,
`IsCauchyAdditive l`, and `IsCosetConst (nsmulSubgroup X 2) r`. -/
theorem fwdDiff_two_nsmul_iter_two_eq_zero_iff {T : X → ℝ} :
    (∀ k h x : X, Δ_[2 • k] (Δ_[h]^[2] T) x = 0) ↔
      ∃ P l r : X → ℝ, IsParallelogramLaw P ∧ IsCauchyAdditive l ∧
        IsCosetConst (nsmulSubgroup X 2) r ∧ ∀ x : X, T x = P x + l x + r x :=
  ⟨exists_decomp_of_fwdDiff_two_nsmul_iter_two_eq_zero,
    fun ⟨_, _, _, hP, hl, hr, hT⟩ ↦ fwdDiff_two_nsmul_iter_two_eq_zero_of_decomp hP hl hr hT⟩

end LemmaTwoTwo

/-! ### 3. General positive solutions -/

section PositiveSolutions

/-- Symmetry of the Kac--Bernstein equation over a commutative semigroup: replacing `y` by `-y`
in `f (x + y) * g (x - y) = f x * f y * g x * g (-y)` shows `IsKacBernsteinPair g f`. -/
theorem IsKacBernsteinPair.symm {X R : Type*} [AddCommGroup X] [CommSemigroup R]
    {f g : X → R} (h : IsKacBernsteinPair f g) : IsKacBernsteinPair g f := by
  rw [isKacBernsteinPair_iff] at h ⊢
  intro x y
  have hy := h x (-y)
  rw [sub_neg_eq_add, neg_neg, ← sub_eq_add_neg] at hy
  calc g (x + y) * f (x - y) = f (x - y) * g (x + y) := mul_comm _ _
    _ = f x * f (-y) * g x * g y := hy
    _ = g x * g y * f x * f (-y) := by ac_rfl

section GeneralGroup

variable {X : Type*} [AddCommGroup X]

private lemma fwdDiff_two_nsmul_iter_two_of_pos_kacBernstein {f g : X → ℝ}
    (hf : ∀ x : X, 0 < f x) (hg : ∀ x : X, 0 < g x) (hfg : IsKacBernsteinPair f g) :
    ∀ k h x : X, Δ_[2 • k] (Δ_[h]^[2] (fun y ↦ Real.log (f y))) x = 0 := by
  let T : X → ℝ := fun x ↦ Real.log (f x)
  let S : X → ℝ := fun x ↦ Real.log (g x)
  let A : X → ℝ := fun x ↦ T x + S x
  let B : X → ℝ := fun y ↦ T y + S (-y)
  have h16 : ∀ x y : X, T (x + y) + S (x - y) = A x + B y := fun x y ↦ by
    have heq := isKacBernsteinPair_iff.mp hfg x y
    have hlog := congrArg Real.log heq
    rw [Real.log_mul (hf _).ne' (hg _).ne',
      Real.log_mul (mul_pos (mul_pos (hf _) (hf _)) (hg _)).ne' (hg _).ne',
      Real.log_mul (mul_pos (hf _) (hf _)).ne' (hg _).ne',
      Real.log_mul (hf _).ne' (hf _).ne'] at hlog
    dsimp only [T, S, A, B]
    linarith
  have h17 : ∀ k x y : X, Δ_[2 • k] T (x + y) = Δ_[k] A x + Δ_[k] B y := fun k x y ↦ by
    have e1 := h16 (x + k) (y + k)
    have e2 := h16 x y
    rw [show (x + k) + (y + k) = (x + y) + 2 • k by rw [two_nsmul]; abel,
      show (x + k) - (y + k) = x - y by abel] at e1
    change T (x + y + 2 • k) - T (x + y) = (A (x + k) - A x) + (B (y + k) - B y)
    linarith
  have h18 : ∀ k h x y : X, Δ_[h] (Δ_[2 • k] T) (x + y) = Δ_[h] (Δ_[k] B) y := fun k h x y ↦ by
    have e1 := h17 k x (y + h)
    have e2 := h17 k x y
    rw [← add_assoc] at e1
    change Δ_[2 • k] T (x + y + h) - Δ_[2 • k] T (x + y) = Δ_[k] B (y + h) - Δ_[k] B y
    linarith
  intro k h x
  have hcomm : Δ_[2 • k] (Δ_[h]^[2] T) x = Δ_[h] (Δ_[h] (Δ_[2 • k] T)) x := by
    change Δ_[h]^[2] T (x + 2 • k) - Δ_[h]^[2] T x =
      (Δ_[h] (Δ_[2 • k] T)) (x + h) - (Δ_[h] (Δ_[2 • k] T)) x
    rw [fwdDiff_iter_two_apply, fwdDiff_iter_two_apply]
    simp only [fwdDiff, two_nsmul, add_assoc]
    rw [show x + (h + (h + (k + k))) = x + (k + (k + (h + h))) by abel,
      show x + (h + (k + k)) = x + (k + (k + h)) by abel]
    ring
  rw [hcomm]
  change (Δ_[h] (Δ_[2 • k] T)) (x + h) - (Δ_[h] (Δ_[2 • k] T)) x = 0
  have e1 := h18 k h (x + h) 0
  have e2 := h18 k h x 0
  rw [add_zero] at e1 e2
  rw [e1, e2, sub_self]

private lemma parallelogram_and_cosetConst_eq_of_kacBernstein_log {T S P Q l m r s : X → ℝ}
    (hP : IsParallelogramLaw P) (hQ : IsParallelogramLaw Q)
    (hl : IsCauchyAdditive l) (hm : IsCauchyAdditive m)
    (hr : IsCosetConst (nsmulSubgroup X 2) r) (hs : IsCosetConst (nsmulSubgroup X 2) s)
    (hT : ∀ x : X, T x = P x + l x + r x) (hS : ∀ x : X, S x = Q x + m x + s x)
    (heq : ∀ x y : X, T (x + y) + S (x - y) = T x + T y + S x + S (-y)) :
    (∀ x : X, Q x = P x) ∧ ∀ x : X, s x = -r x := by
  have h00 := heq 0 0
  rw [add_zero, sub_self, neg_zero, hT 0, hS 0, hP.apply_zero, hQ.apply_zero,
    hl.apply_zero, hm.apply_zero] at h00
  have hrs0 : r 0 + s 0 = 0 := by linarith
  have hdiff : ∀ z : X, P z - Q z = r z + s z := fun z ↦ by
    have hzz := heq z z
    rw [← two_nsmul, sub_self, hT (2 • z), hS 0, hT z, hS z, hS (-z),
      hP.map_two_nsmul, nsmul_eq_mul, Nat.cast_ofNat, hQ.apply_zero, hm.apply_zero,
      hr.apply_two_nsmul_eq_zero, hs.apply_neg_of_nsmulSubgroup_two,
      hl.map_nsmul 2 z, nsmul_eq_mul, Nat.cast_ofNat, hm.map_neg, hQ.map_neg] at hzz
    linarith
  have hPQ : ∀ z : X, Q z = P z := fun z ↦ by
    have h2z := hdiff (2 • z)
    rw [hP.map_two_nsmul, hQ.map_two_nsmul, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      hr.apply_two_nsmul_eq_zero, hs.apply_two_nsmul_eq_zero, hrs0] at h2z
    have hz := hdiff z
    linarith
  exact ⟨hPQ, fun z ↦ by have h := hdiff z; rw [hPQ z, sub_self] at h; linarith⟩

/-- On an arbitrary additive commutative group `X`, every pair of positive functions `f, g : X → ℝ`
satisfying `IsKacBernsteinPair f g` admits the representation
`f x = Real.exp (P x + l x + r x)` and `g x = Real.exp (P x + m x - r x)`, where `P` satisfies the
parallelogram law, `l` and `m` are Cauchy additive, and `r` is constant on cosets of
`nsmulSubgroup X 2`. -/
theorem exists_exp_rep_of_pos_isKacBernsteinPair {f g : X → ℝ}
    (hf : ∀ x : X, 0 < f x) (hg : ∀ x : X, 0 < g x) (hfg : IsKacBernsteinPair f g) :
    ∃ P l m r : X → ℝ, IsParallelogramLaw P ∧ IsCauchyAdditive l ∧ IsCauchyAdditive m ∧
      IsCosetConst (nsmulSubgroup X 2) r ∧
      (∀ x : X, f x = Real.exp (P x + l x + r x)) ∧
      ∀ x : X, g x = Real.exp (P x + m x - r x) := by
  let T : X → ℝ := fun x ↦ Real.log (f x)
  let S : X → ℝ := fun x ↦ Real.log (g x)
  have hT5 := fwdDiff_two_nsmul_iter_two_of_pos_kacBernstein hf hg hfg
  have hS5 := fwdDiff_two_nsmul_iter_two_of_pos_kacBernstein hg hf hfg.symm
  obtain ⟨P, l, r, hP, hl, hr, hTeq⟩ := exists_decomp_of_fwdDiff_two_nsmul_iter_two_eq_zero hT5
  obtain ⟨Q, m, s, hQ, hm, hs, hSeq⟩ := exists_decomp_of_fwdDiff_two_nsmul_iter_two_eq_zero hS5
  have hTS : ∀ x y : X, T (x + y) + S (x - y) = T x + T y + S x + S (-y) := fun x y ↦ by
    have hlog := congrArg Real.log (isKacBernsteinPair_iff.mp hfg x y)
    rw [Real.log_mul (hf _).ne' (hg _).ne',
      Real.log_mul (mul_pos (mul_pos (hf _) (hf _)) (hg _)).ne' (hg _).ne',
      Real.log_mul (mul_pos (hf _) (hf _)).ne' (hg _).ne',
      Real.log_mul (hf _).ne' (hf _).ne'] at hlog
    dsimp only [T, S]
    linarith
  obtain ⟨hPQ, hrs⟩ :=
    parallelogram_and_cosetConst_eq_of_kacBernstein_log hP hQ hl hm hr hs hTeq hSeq hTS
  refine ⟨P, l, m, r, hP, hl, hm, hr, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [← hTeq x]; exact (Real.exp_log (hf x)).symm
  · rw [show P x + m x - r x = Q x + m x + s x by rw [hPQ x, hrs x]; ring, ← hSeq x]
    exact (Real.exp_log (hg x)).symm

/-- If `f, g : X → ℝ` are positive, even, and satisfy `IsKacBernsteinPair f g`, then
`f x = Real.exp (P x + r x)` and `g x = Real.exp (P x - r x)` with `IsParallelogramLaw P` and
`IsCosetConst (nsmulSubgroup X 2) r`. -/
theorem exists_exp_rep_of_pos_even_isKacBernsteinPair {f g : X → ℝ}
    (hf : ∀ x : X, 0 < f x) (hg : ∀ x : X, 0 < g x)
    (hfe : ∀ x : X, f (-x) = f x) (hge : ∀ x : X, g (-x) = g x)
    (hfg : IsKacBernsteinPair f g) :
    ∃ P r : X → ℝ, IsParallelogramLaw P ∧ IsCosetConst (nsmulSubgroup X 2) r ∧
      (∀ x : X, f x = Real.exp (P x + r x)) ∧ ∀ x : X, g x = Real.exp (P x - r x) := by
  let T : X → ℝ := fun x ↦ Real.log (f x)
  let S : X → ℝ := fun x ↦ Real.log (g x)
  have hT5 := fwdDiff_two_nsmul_iter_two_of_pos_kacBernstein hf hg hfg
  have hS5 := fwdDiff_two_nsmul_iter_two_of_pos_kacBernstein hg hf hfg.symm
  obtain ⟨P, r, hP, hr, hTeq⟩ := exists_even_decomp_of_fwdDiff_two_nsmul_iter_two_eq_zero hT5
    (fun x ↦ congrArg Real.log (hfe x))
  obtain ⟨Q, s, hQ, hs, hSeq⟩ := exists_even_decomp_of_fwdDiff_two_nsmul_iter_two_eq_zero hS5
    (fun x ↦ congrArg Real.log (hge x))
  have hTS : ∀ x y : X, T (x + y) + S (x - y) = T x + T y + S x + S (-y) := fun x y ↦ by
    have hlog := congrArg Real.log (isKacBernsteinPair_iff.mp hfg x y)
    rw [Real.log_mul (hf _).ne' (hg _).ne',
      Real.log_mul (mul_pos (mul_pos (hf _) (hf _)) (hg _)).ne' (hg _).ne',
      Real.log_mul (mul_pos (hf _) (hf _)).ne' (hg _).ne',
      Real.log_mul (hf _).ne' (hf _).ne'] at hlog
    dsimp only [T, S]
    linarith
  have hc0 : IsCauchyAdditive (0 : X → ℝ) := isCauchyAdditive_iff.mpr fun _ _ ↦ (add_zero 0).symm
  obtain ⟨hPQ, hrs⟩ := parallelogram_and_cosetConst_eq_of_kacBernstein_log hP hQ hc0 hc0 hr hs
    (fun x ↦ by dsimp only [T]; rw [hTeq x, Pi.zero_apply, add_zero])
    (fun x ↦ by dsimp only [S]; rw [hSeq x, Pi.zero_apply, add_zero]) hTS
  refine ⟨P, r, hP, hr, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [← hTeq x]; exact (Real.exp_log (hf x)).symm
  · rw [show P x - r x = Q x + s x by rw [hPQ x, hrs x]; ring, ← hSeq x]
    exact (Real.exp_log (hg x)).symm

/-- Every pair `f x = Real.exp (P x + l x + r x)` and `g x = Real.exp (P x + m x - r x)` with
`IsParallelogramLaw P`, Cauchy additive `l, m`, and `IsCosetConst (nsmulSubgroup X 2) r` satisfies
`IsKacBernsteinPair f g`. -/
theorem isKacBernsteinPair_exp_of_isCosetConst {P l m r : X → ℝ}
    (hP : IsParallelogramLaw P) (hl : IsCauchyAdditive l) (hm : IsCauchyAdditive m)
    (hr : IsCosetConst (nsmulSubgroup X 2) r) :
    IsKacBernsteinPair (fun x ↦ Real.exp (P x + l x + r x))
      (fun x ↦ Real.exp (P x + m x - r x)) := by
  rw [isKacBernsteinPair_iff]
  intro x y
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  have hp := isParallelogramLaw_real_iff.mp hP x y
  have hQ : P (-y) = P y := hP.map_neg y
  have hlxy := isCauchyAdditive_iff.mp hl x y
  have hmxy : m (x - y) = m x + m (-y) := by
    rw [sub_eq_add_neg, isCauchyAdditive_iff.mp hm x (-y)]
  have hr1 : r (x + y) = r (x - y) := hr.apply_add_eq_apply_sub_of_nsmulSubgroup_two x y
  have hr2 : r (-y) = r y := hr.apply_neg_of_nsmulSubgroup_two y
  linarith

/-- Full characterization of positive Kac--Bernstein pairs on an arbitrary additive commutative
group `X`. -/
theorem pos_and_isKacBernsteinPair_iff {f g : X → ℝ} :
    ((∀ x : X, 0 < f x) ∧ (∀ x : X, 0 < g x) ∧ IsKacBernsteinPair f g) ↔
      ∃ P l m r : X → ℝ, IsParallelogramLaw P ∧ IsCauchyAdditive l ∧ IsCauchyAdditive m ∧
        IsCosetConst (nsmulSubgroup X 2) r ∧
        (∀ x : X, f x = Real.exp (P x + l x + r x)) ∧
        ∀ x : X, g x = Real.exp (P x + m x - r x) := by
  refine ⟨fun ⟨hf, hg, hfg⟩ ↦ exists_exp_rep_of_pos_isKacBernsteinPair hf hg hfg, ?_⟩
  rintro ⟨P, l, m, r, hP, hl, hm, hr, hf, hg⟩
  refine ⟨fun x ↦ hf x ▸ Real.exp_pos _, fun x ↦ hg x ▸ Real.exp_pos _, ?_⟩
  rw [show f = fun x ↦ Real.exp (P x + l x + r x) from funext hf,
    show g = fun x ↦ Real.exp (P x + m x - r x) from funext hg]
  exact isKacBernsteinPair_exp_of_isCosetConst hP hl hm hr

/-- When `nsmulSubgroup X 2 = ⊤`, every positive Kac--Bernstein pair on `X` admits the
exponential representation with a global constant `r : ℝ`. -/
theorem exists_exp_rep_of_nsmulSubgroup_two_eq_top_pos_isKacBernsteinPair
    (hX : nsmulSubgroup X 2 = ⊤) {f g : X → ℝ}
    (hf : ∀ x : X, 0 < f x) (hg : ∀ x : X, 0 < g x) (hfg : IsKacBernsteinPair f g) :
    ∃ (P l m : X → ℝ) (r : ℝ), IsParallelogramLaw P ∧ IsCauchyAdditive l ∧ IsCauchyAdditive m ∧
      (∀ x : X, f x = Real.exp (P x + l x + r)) ∧
      ∀ x : X, g x = Real.exp (P x + m x - r) := by
  obtain ⟨P, l, m, rFun, hP, hl, hm, hr, hf_eq, hg_eq⟩ :=
    exists_exp_rep_of_pos_isKacBernsteinPair hf hg hfg
  rw [hX] at hr
  obtain ⟨r, hr_const⟩ := isCosetConst_top_iff_exists_const.mp hr
  exact ⟨P, l, m, r, hP, hl, hm, fun x ↦ by rw [hf_eq x, hr_const x],
    fun x ↦ by rw [hg_eq x, hr_const x]⟩

/-- Full characterization of positive Kac--Bernstein pairs on `2`-divisible additive commutative
groups (`nsmulSubgroup X 2 = ⊤`). -/
theorem pos_and_isKacBernsteinPair_iff_of_nsmulSubgroup_two_eq_top
    (hX : nsmulSubgroup X 2 = ⊤) {f g : X → ℝ} :
    ((∀ x : X, 0 < f x) ∧ (∀ x : X, 0 < g x) ∧ IsKacBernsteinPair f g) ↔
      ∃ (P l m : X → ℝ) (r : ℝ), IsParallelogramLaw P ∧ IsCauchyAdditive l ∧ IsCauchyAdditive m ∧
        (∀ x : X, f x = Real.exp (P x + l x + r)) ∧
        ∀ x : X, g x = Real.exp (P x + m x - r) := by
  refine ⟨fun ⟨hf, hg, hfg⟩ ↦
    exists_exp_rep_of_nsmulSubgroup_two_eq_top_pos_isKacBernsteinPair hX hf hg hfg, ?_⟩
  rintro ⟨P, l, m, r, hP, hl, hm, hf, hg⟩
  refine pos_and_isKacBernsteinPair_iff.mpr ⟨P, l, m, fun _ ↦ r, hP, hl, hm, ?_, hf, hg⟩
  exact isCosetConst_const (nsmulSubgroup X 2) r

/-- Every positive solution `f : X → ℝ` of the symmetric Kac--Bernstein equation
`IsSymmetricKacBernstein f` has the form `f x = Real.exp (P x + l x)` with `IsParallelogramLaw P`
and `IsCauchyAdditive l`. -/
theorem exists_exp_rep_of_pos_isSymmetricKacBernstein {f : X → ℝ}
    (hf : ∀ x : X, 0 < f x) (hf_eq : IsSymmetricKacBernstein f) :
    ∃ P l : X → ℝ, IsParallelogramLaw P ∧ IsCauchyAdditive l ∧
      ∀ x : X, f x = Real.exp (P x + l x) := by
  obtain ⟨P, l, m, r, hP, hl, hm, _, hf1, hf2⟩ :=
    exists_exp_rep_of_pos_isKacBernsteinPair hf hf
      (isSymmetricKacBernstein_iff_isKacBernsteinPair.mp hf_eq)
  let l' : X → ℝ := fun x ↦ (1 / 2 : ℝ) * (l x + m x)
  have hl' : IsCauchyAdditive l' := by
    rw [isCauchyAdditive_iff]
    intro x y
    dsimp only [l']
    rw [isCauchyAdditive_iff.mp hl, isCauchyAdditive_iff.mp hm]
    ring
  refine ⟨P, l', hP, hl', fun x ↦ ?_⟩
  have h1 := hf1 x
  have h2 := hf2 x
  have hexp : P x + l x + r x = P x + m x - r x := Real.exp_injective (h1.symm.trans h2)
  have hadd : P x + l x + r x = P x + l' x := by dsimp only [l']; linarith
  rwa [hadd] at h1

/-- Full characterization of positive solutions of the symmetric Kac--Bernstein equation on an
arbitrary additive commutative group `X`. -/
theorem pos_and_isSymmetricKacBernstein_iff {f : X → ℝ} :
    ((∀ x : X, 0 < f x) ∧ IsSymmetricKacBernstein f) ↔
      ∃ P l : X → ℝ, IsParallelogramLaw P ∧ IsCauchyAdditive l ∧
        ∀ x : X, f x = Real.exp (P x + l x) := by
  refine ⟨fun ⟨hf, hfeq⟩ ↦ exists_exp_rep_of_pos_isSymmetricKacBernstein hf hfeq, ?_⟩
  rintro ⟨P, l, hP, hl, hf⟩
  have hpair : IsKacBernsteinPair (fun x ↦ Real.exp (P x + l x + 0))
      (fun x ↦ Real.exp (P x + l x - 0)) :=
    isKacBernsteinPair_exp_of_isCosetConst hP hl hl (isCosetConst_const (nsmulSubgroup X 2) 0)
  simp only [add_zero, sub_zero] at hpair
  refine ⟨fun x ↦ hf x ▸ Real.exp_pos _, isSymmetricKacBernstein_iff_isKacBernsteinPair.mpr ?_⟩
  rwa [show f = fun x ↦ Real.exp (P x + l x) from funext hf]

end GeneralGroup

section TheoremA

/-- **Kannappan's Theorem**: every pair of positive functions `f, g : ℝ → ℝ` satisfying the
Kac--Bernstein functional equation on `ℝ` has the form `f x = Real.exp (P x + l x + r)` and
`g x = Real.exp (P x + m x - r)` with `IsParallelogramLaw P`, `IsCauchyAdditive l`,
`IsCauchyAdditive m`, and constant `r : ℝ`. -/
theorem exists_exp_rep_real_of_pos_isKacBernsteinPair {f g : ℝ → ℝ}
    (hf : ∀ x : ℝ, 0 < f x) (hg : ∀ x : ℝ, 0 < g x) (hfg : IsKacBernsteinPair f g) :
    ∃ (P l m : ℝ → ℝ) (r : ℝ), IsParallelogramLaw P ∧ IsCauchyAdditive l ∧ IsCauchyAdditive m ∧
      (∀ x : ℝ, f x = Real.exp (P x + l x + r)) ∧
      ∀ x : ℝ, g x = Real.exp (P x + m x - r) :=
  exists_exp_rep_of_nsmulSubgroup_two_eq_top_pos_isKacBernsteinPair nsmulSubgroup_real_two hf hg hfg

/-- Full characterization of positive Kac--Bernstein pairs on `ℝ`. -/
theorem pos_and_isKacBernsteinPair_real_iff {f g : ℝ → ℝ} :
    ((∀ x : ℝ, 0 < f x) ∧ (∀ x : ℝ, 0 < g x) ∧ IsKacBernsteinPair f g) ↔
      ∃ (P l m : ℝ → ℝ) (r : ℝ), IsParallelogramLaw P ∧ IsCauchyAdditive l ∧ IsCauchyAdditive m ∧
        (∀ x : ℝ, f x = Real.exp (P x + l x + r)) ∧
        ∀ x : ℝ, g x = Real.exp (P x + m x - r) :=
  pos_and_isKacBernsteinPair_iff_of_nsmulSubgroup_two_eq_top nsmulSubgroup_real_two

end TheoremA

/-! ### 4. Non-degenerate witness on `ℤ × ZMod 2` -/

section Witness

/-- Explicit non-degenerate witness on `ℤ × ZMod 2` exhibiting positive Kac--Bernstein solutions
with non-vanishing quadratic part `P`, distinct Cauchy additive parts `l ≠ m`, and a coset-constant
function `r` taking four distinct values across the four cosets of `(ℤ × ZMod 2)^{(2)}`. -/
theorem positiveSolutions_int_prod_zmod2_witness :
    ∃ (f g P l m r : ℤ × ZMod 2 → ℝ),
      (∀ x, 0 < f x) ∧ (∀ x, 0 < g x) ∧ IsKacBernsteinPair f g ∧ f ≠ g ∧
      IsParallelogramLaw P ∧ P ≠ 0 ∧ IsCauchyAdditive l ∧ IsCauchyAdditive m ∧ l ≠ m ∧
      IsCosetConst (nsmulSubgroup (ℤ × ZMod 2) 2) r ∧
      r (0, 0) = 0 ∧ r (1, 0) = 1 ∧ r (0, 1) = 2 ∧ r (1, 1) = 3 ∧
      (∀ x, f x = Real.exp (P x + l x + r x)) ∧
      ∀ x, g x = Real.exp (P x + m x - r x) := by
  classical
  let P : ℤ × ZMod 2 → ℝ := fun x ↦ -(x.1 : ℝ) ^ 2
  let l : ℤ × ZMod 2 → ℝ := fun x ↦ (x.1 : ℝ)
  let m : ℤ × ZMod 2 → ℝ := fun x ↦ -2 * (x.1 : ℝ)
  let r : ℤ × ZMod 2 → ℝ := fun x ↦ (if Even x.1 then (0 : ℝ) else 1) + (if x.2 = 0 then 0 else 2)
  let f : ℤ × ZMod 2 → ℝ := fun x ↦ Real.exp (P x + l x + r x)
  let g : ℤ × ZMod 2 → ℝ := fun x ↦ Real.exp (P x + m x - r x)
  have hP : IsParallelogramLaw P := isParallelogramLaw_real_iff.mpr fun x y ↦ by
    dsimp only [P, Prod.fst_add, Prod.fst_sub]
    push_cast
    ring
  have hl : IsCauchyAdditive l := isCauchyAdditive_iff.mpr fun x y ↦ by
    dsimp only [l, Prod.fst_add]; push_cast; ring
  have hm : IsCauchyAdditive m := isCauchyAdditive_iff.mpr fun x y ↦ by
    dsimp only [m, Prod.fst_add]; push_cast; ring
  have hr : IsCosetConst (nsmulSubgroup (ℤ × ZMod 2) 2) r := by
    rw [isCosetConst_iff]
    rintro ⟨n₁, c₁⟩ ⟨n₂, c₂⟩ hxy
    rw [mem_nsmulSubgroup_prod_iff] at hxy
    obtain ⟨k, hk⟩ := mem_nsmulSubgroup_iff.mp hxy.1
    obtain ⟨d, hd⟩ := mem_nsmulSubgroup_iff.mp hxy.2
    have hd0 : 2 • d = 0 := by fin_cases d <;> decide
    have hc : c₁ = c₂ := sub_eq_zero.mp (hd.symm.trans hd0)
    have hn : Even n₁ ↔ Even n₂ := by
      have hk' : 2 * k = n₁ - n₂ := by simpa [two_nsmul, two_mul] using hk
      simp only [Int.even_iff]
      omega
    dsimp only [r]
    simp only [hc, hn]
  have hfg : IsKacBernsteinPair f g := isKacBernsteinPair_exp_of_isCosetConst hP hl hm hr
  have hf_ne_g : f ≠ g := fun heq ↦ by
    have h1 := Real.exp_injective (congrFun heq (1, 0))
    dsimp only [P, l, m, r] at h1
    norm_num at h1
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 (1, 0)
    dsimp only [P] at h1
    norm_num at h1
  have hl_ne_m : l ≠ m := fun heq ↦ by
    have h1 := congrFun heq (1, 0)
    dsimp only [l, m] at h1
    norm_num at h1
  refine ⟨f, g, P, l, m, r, fun _ ↦ Real.exp_pos _, fun _ ↦ Real.exp_pos _, hfg, hf_ne_g, hP,
    hP_ne, hl, hm, hl_ne_m, hr, ?_, ?_, ?_, ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · dsimp only [r]; norm_num
  · dsimp only [r]; simp
  · dsimp only [r]; norm_num [show (1 : ZMod 2) ≠ 0 by decide]
  · dsimp only [r]; simp [show (1 : ZMod 2) ≠ 0 by decide]; norm_num

end Witness

end PositiveSolutions

end Papers.arxiv_2102_01592
