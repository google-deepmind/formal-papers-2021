module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Andrews, Michael A. Forbes, "Ideals,
   Determinants, and Straightening: Proving and Using Lower Bounds for Polynomial Ideals",
   arXiv:2112.00792, https://arxiv.org/abs/2112.00792, DOI:
   https://doi.org/10.1145/3519935.3520025. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic.Border
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.RingTheory.HahnSeries.Multiplication
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Algebra.MvPolynomial.HasseDeriv.Basic

import Papers.arxiv_2112_00792.Border

import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.HasseDeriv.Taylor

/-!
# Hasse Derivatives and Partial Derivative Spaces

This module formalizes Section 2.4 (Hasse derivatives and partial derivative spaces) of Andrews
and Forbes (arXiv:2112.00792), reusing `MvPolynomial.hasseDeriv` from
`TauCeti.Algebra.MvPolynomial.HasseDeriv.Basic`.

## Main definitions

* `Papers.arxiv_2112_00792.partialDerivSpace`: `∂_{<∞}(f)`, the `F`-span of all Hasse
  derivatives of `f`.
* `Papers.arxiv_2112_00792.partialDerivSpaceEq`: `∂_d(f)`, the `F`-span of order-`d` Hasse
  derivatives of `f`.
* `Papers.arxiv_2112_00792.partialDerivSpaceLe`: `∂_{\le d}(f)`, the `F`-span of Hasse
  derivatives of `f` of order at most `d`.
* `Papers.arxiv_2112_00792.IsBihomogeneous`: `(rowDeg, colDeg)`-multihomogeneity in `F[X]`.
* `Papers.arxiv_2112_00792.linSubst`: linear change of variables `x ↦ Ax`.

## Main results

* `Papers.arxiv_2112_00792.hasseDeriv_totalDegree_le`,
  `Papers.arxiv_2112_00792.hasseDeriv_totalDegree_eq_of_isHomogeneous`, and
  `Papers.arxiv_2112_00792.hasseDeriv_totalDegree_nonhom_counterexample`: degree behavior of
  Hasse derivatives (with counterexample witness for non-homogeneous polynomials).
* `Papers.arxiv_2112_00792.hasseDeriv_comm` (`lem:pd commute`) and
  `Papers.arxiv_2112_00792.hasseDeriv_single_list_prod_top` (`lem:product rule`).
* `Papers.arxiv_2112_00792.hasseDeriv_bihomogeneous` (`lem:multideg partial derivative`) and
  `Papers.arxiv_2112_00792.linearIndependent_of_bihomogeneous`.
* `Papers.arxiv_2112_00792.finrank_partialDerivSpaceLe_linearTransform` and
  `Papers.arxiv_2112_00792.finrank_partialDerivSpace_linearTransform`
  (`lem:pd linear transformation`).
* `Papers.arxiv_2112_00792.finrank_partialDerivSpaceLe_le_of_approximates` and
  `Papers.arxiv_2112_00792.finrank_partialDerivSpace_le_of_approximates`: semicontinuity of
  partial derivative dimension under border degeneration.
-/

public section

namespace Papers.arxiv_2112_00792

open MvPolynomial Cslib.Circuits.Arithmetic
open scoped LaurentSeries LaurentPolynomial

/-! ### Section 2.4: Hasse derivatives, degree, commutativity, product rule, and chain rule -/

section HassePrelims

variable {R : Type*} [CommRing R] {σ : Type*}

/-- Degree bound for Hasse derivatives: `totalDegree (∂^d f) ≤ totalDegree f - |d|`. -/
theorem hasseDeriv_totalDegree_le (d : σ →₀ ℕ) (f : MvPolynomial σ R) :
    (MvPolynomial.hasseDeriv d f).totalDegree ≤ f.totalDegree - d.sum (fun _ k => k) := by
  classical
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun m hm => ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.hasseDeriv_coeff] at hm
  have hmem : m + d ∈ f.support := MvPolynomial.mem_support_iff.2 (right_ne_zero_of_mul hm)
  have hle : (m + d).sum (fun _ k => k) ≤ f.totalDegree := MvPolynomial.le_totalDegree hmem
  have hadd : (m + d).sum (fun _ k => k) = m.sum (fun _ k => k) + d.sum (fun _ k => k) :=
    Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
  omega

/-- For a homogeneous polynomial `f` of degree `deg`, every nonzero Hasse derivative `∂^d f` is
homogeneous of degree `deg - |d|` and satisfies `totalDegree (∂^d f) = totalDegree f - |d|`. -/
theorem hasseDeriv_totalDegree_eq_of_isHomogeneous {d : σ →₀ ℕ} {f : MvPolynomial σ R} {deg : ℕ}
    (hfh : f.IsHomogeneous deg) (hne : MvPolynomial.hasseDeriv d f ≠ 0) :
    (MvPolynomial.hasseDeriv d f).totalDegree = f.totalDegree - d.sum (fun _ k => k) := by
  classical
  have hf_ne : f ≠ 0 := fun h0 => hne (by simp [h0])
  have hdeg_f : f.totalDegree = deg := hfh.totalDegree hf_ne
  apply le_antisymm (hasseDeriv_totalDegree_le d f)
  obtain ⟨m, hm⟩ : (MvPolynomial.hasseDeriv d f).support.Nonempty :=
    MvPolynomial.support_nonempty.2 hne
  have hm' := hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.hasseDeriv_coeff] at hm'
  have hmd : m + d ∈ f.support := MvPolynomial.mem_support_iff.2 (right_ne_zero_of_mul hm')
  have hsum : (m + d).sum (fun _ k => k) = deg := by
    have h1 := hfh (MvPolynomial.mem_support_iff.1 hmd)
    simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using h1
  have hadd : (m + d).sum (fun _ k => k) = m.sum (fun _ k => k) + d.sum (fun _ k => k) :=
    Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
  have hle := MvPolynomial.le_totalDegree hm
  omega

/-- Compiling witness showing that equality in Section 2.4 (`deg(∂^a f) = deg(f) - ‖a‖₁` when
`∂^a f ≠ 0`) fails for non-homogeneous polynomials: `f = x₀² + x₁` has `∂_{x₁} f = 1 ≠ 0` with
`totalDegree (∂_{x₁} f) = 0 < 1 = totalDegree f - 1`. -/
theorem hasseDeriv_totalDegree_nonhom_counterexample :
    let f : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1
    let a : Fin 2 →₀ ℕ := Finsupp.single 1 1
    MvPolynomial.hasseDeriv a f ≠ 0 ∧
      (MvPolynomial.hasseDeriv a f).totalDegree < f.totalDegree - a.sum (fun _ k => k) := by
  intro f a
  have hderiv : MvPolynomial.hasseDeriv a f = 1 := by
    have h1 : MvPolynomial.hasseDeriv a (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℚ) = 0 := by
      have hdeg0 : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℚ).degreeOf 1 = 0 := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.degreeOf_monomial_eq]
        · simp
        · exact one_ne_zero
      exact MvPolynomial.hasseDeriv_eq_zero_of_degreeOf_lt (i := 1) (by simp [a, hdeg0])
    have h2 : MvPolynomial.hasseDeriv a (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) = 1 := by
      rw [MvPolynomial.X, MvPolynomial.hasseDeriv_monomial]
      simp [a]
    simp [f, h1, h2]
  have hf_deg : f.totalDegree = 2 := by
    apply le_antisymm
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
      exact (MvPolynomial.totalDegree_pow _ _).trans (by simp)
    · have hmem : Finsupp.single (0 : Fin 2) 2 ∈ f.support := by
        rw [MvPolynomial.mem_support_iff]
        have h01 : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single (1 : Fin 2) 1 := by
          intro h; have := DFunLike.congr_fun h 0; simp at this
        simp [f, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_X, h01.symm]
      have := MvPolynomial.le_totalDegree hmem
      simpa using this
  have ha_sum : a.sum (fun _ k => k) = 1 := by simp [a]
  rw [hderiv, hf_deg, ha_sum]
  exact ⟨one_ne_zero, by simp⟩

/-- **Lemma `lem:pd commute`**: Hasse derivatives commute. -/
theorem hasseDeriv_comm (a b : σ →₀ ℕ) (f : MvPolynomial σ R) :
    MvPolynomial.hasseDeriv a (MvPolynomial.hasseDeriv b f) =
      MvPolynomial.hasseDeriv b (MvPolynomial.hasseDeriv a f) := by
  classical
  have h1 := LinearMap.congr_fun (MvPolynomial.hasseDeriv_comp (R := R) a b) f
  have h2 := LinearMap.congr_fun (MvPolynomial.hasseDeriv_comp (R := R) b a) f
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h1 h2
  have hprod : (a.prod fun j k => (k + b j).choose k) =
      (b.prod fun j k => (k + a j).choose k) := by
    have hA : (a.prod fun j k => (k + b j).choose k) =
        ∏ j ∈ a.support ∪ b.support, (a j + b j).choose (a j) := by
      rw [Finsupp.prod]
      refine Finset.prod_subset Finset.subset_union_left fun j _ hj => ?_
      rw [Finsupp.notMem_support_iff.1 hj]
      simp
    have hB : (b.prod fun j k => (k + a j).choose k) =
        ∏ j ∈ a.support ∪ b.support, (b j + a j).choose (b j) := by
      rw [Finsupp.prod]
      refine Finset.prod_subset Finset.subset_union_right fun j _ hj => ?_
      rw [Finsupp.notMem_support_iff.1 hj]
      simp
    rw [hA, hB]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Nat.choose_symm_add, add_comm]
  rw [h1, h2, hprod, add_comm a b]

/-- **Lemma `lem:product rule`** (two factors, single variable):
`∂^{a e_i}(f * g) = ∑_{k=0}^a ∂^{k e_i}(f) * ∂^{(a-k) e_i}(g)`. -/
theorem hasseDeriv_single_mul (i : σ) (a : ℕ) (f g : MvPolynomial σ R) :
    MvPolynomial.hasseDeriv (Finsupp.single i a) (f * g) =
      ∑ k ∈ Finset.range (a + 1),
        MvPolynomial.hasseDeriv (Finsupp.single i k) f *
          MvPolynomial.hasseDeriv (Finsupp.single i (a - k)) g := by
  classical
  rw [MvPolynomial.hasseDeriv_mul]
  refine Finset.sum_bij (fun x _ => x.1 i)
    (fun x hx => by
      have hadd := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      have hxi : x.1 i + x.2 i = a := by
        simpa [Finsupp.add_apply] using DFunLike.congr_fun hadd i
      exact Finset.mem_range.2 (by omega))
    (fun x₁ hx₁ x₂ hx₂ heq => by
      have h1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hx₁
      have h2 := Finset.HasAntidiagonal.mem_antidiagonal.1 hx₂
      have h1j : ∀ j ≠ i, x₁.1 j = 0 ∧ x₁.2 j = 0 := fun j hj => by
        have h := DFunLike.congr_fun h1 j
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hj] at h
        exact Nat.add_eq_zero_iff.1 h
      have h2j : ∀ j ≠ i, x₂.1 j = 0 ∧ x₂.2 j = 0 := fun j hj => by
        have h := DFunLike.congr_fun h2 j
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hj] at h
        exact Nat.add_eq_zero_iff.1 h
      have hx1_eq : x₁.1 = x₂.1 := by
        ext j
        by_cases hj : j = i
        · rw [hj]; exact heq
        · rw [(h1j j hj).1, (h2j j hj).1]
      have hx2_eq : x₁.2 = x₂.2 := by
        ext j
        by_cases hj : j = i
        · rw [hj]
          have hi1 := DFunLike.congr_fun h1 i
          have hi2 := DFunLike.congr_fun h2 i
          simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hi1 hi2
          omega
        · rw [(h1j j hj).2, (h2j j hj).2]
      exact Prod.ext hx1_eq hx2_eq)
    (fun k hk => by
      have hka : k ≤ a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      refine ⟨(Finsupp.single i k, Finsupp.single i (a - k)), ?_, by simp⟩
      rw [Finset.HasAntidiagonal.mem_antidiagonal, ← Finsupp.single_add, Nat.add_sub_of_le hka])
    (fun x hx => by
      have hadd := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      have hx1 : x.1 = Finsupp.single i (x.1 i) := by
        ext j
        by_cases hj : j = i
        · rw [hj]; simp
        · have h := DFunLike.congr_fun hadd j
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hj] at h
          rw [(Nat.add_eq_zero_iff.1 h).1, Finsupp.single_eq_of_ne hj]
      have hx2 : x.2 = Finsupp.single i (a - x.1 i) := by
        ext j
        by_cases hj : j = i
        · rw [hj]
          have hi := DFunLike.congr_fun hadd i
          simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hi
          simp; omega
        · have h := DFunLike.congr_fun hadd j
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hj] at h
          rw [(Nat.add_eq_zero_iff.1 h).2, Finsupp.single_eq_of_ne hj]
      conv_lhs => rw [hx1, hx2])

/-- Top-degree product rule for a list of polynomials: differentiating `l.prod` in `x_i` to order
`∑ p ∈ l, p.degreeOf i` differentiates each factor to its own `x_i`-degree. -/
theorem hasseDeriv_single_list_prod_top (i : σ) (l : List (MvPolynomial σ R)) :
    MvPolynomial.hasseDeriv (Finsupp.single i (l.map (fun p => p.degreeOf i)).sum) l.prod =
      (l.map (fun p => MvPolynomial.hasseDeriv (Finsupp.single i (p.degreeOf i)) p)).prod := by
  classical
  induction l with
  | nil => simp
  | cons p l' ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    rw [hasseDeriv_single_mul, Finset.sum_eq_single (p.degreeOf i)]
    · rw [Nat.add_sub_cancel_left, ih]
    · intro k hk hne
      have hk_le : k ≤ p.degreeOf i + (l'.map (fun q => q.degreeOf i)).sum :=
        Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hdeg_l' : l'.prod.degreeOf i ≤ (l'.map (fun q => q.degreeOf i)).sum := by
          clear ih hlt hk_le hk hne p
          induction l' with
          | nil => simp
          | cons q qs ihq =>
            simp only [List.prod_cons, List.map_cons, List.sum_cons]
            exact (MvPolynomial.degreeOf_mul_le i q qs.prod).trans (Nat.add_le_add_left ihq _)
        have hlt2 : l'.prod.degreeOf i <
            p.degreeOf i + (l'.map (fun q => q.degreeOf i)).sum - k := by
          omega
        rw [MvPolynomial.hasseDeriv_eq_zero_of_degreeOf_lt (P := l'.prod) (i := i)
          (by simpa using hlt2), mul_zero]
      · rw [MvPolynomial.hasseDeriv_eq_zero_of_degreeOf_lt (P := p) (i := i)
          (by simpa using hgt), zero_mul]
    · intro hnot
      exact absurd (Finset.mem_range.2 (by omega)) hnot

/-! ### Bihomogeneity and Lemma `lem:multideg partial derivative` -/

/-- Row multidegree of a matrix monomial exponent `e : (Fin n × Fin m) →₀ ℕ`. -/
@[expose] def rowMultideg {n m : ℕ} (e : (Fin n × Fin m) →₀ ℕ) : Fin n → ℕ :=
  fun i => ∑ j : Fin m, e (i, j)

theorem rowMultideg_def {n m : ℕ} (e : (Fin n × Fin m) →₀ ℕ) (i : Fin n) :
    rowMultideg e i = ∑ j : Fin m, e (i, j) := rfl

/-- Column multidegree of a matrix monomial exponent `e : (Fin n × Fin m) →₀ ℕ`. -/
@[expose] def colMultideg {n m : ℕ} (e : (Fin n × Fin m) →₀ ℕ) : Fin m → ℕ :=
  fun j => ∑ i : Fin n, e (i, j)

theorem colMultideg_def {n m : ℕ} (e : (Fin n × Fin m) →₀ ℕ) (j : Fin m) :
    colMultideg e j = ∑ i : Fin n, e (i, j) := rfl

theorem rowMultideg_add {n m : ℕ} (e₁ e₂ : (Fin n × Fin m) →₀ ℕ) :
    rowMultideg (e₁ + e₂) = rowMultideg e₁ + rowMultideg e₂ := by
  funext i; simp [rowMultideg, Finset.sum_add_distrib]

theorem colMultideg_add {n m : ℕ} (e₁ e₂ : (Fin n × Fin m) →₀ ℕ) :
    colMultideg (e₁ + e₂) = colMultideg e₁ + colMultideg e₂ := by
  funext j; simp [colMultideg, Finset.sum_add_distrib]

/-- A matrix polynomial `f ∈ R[X]` is bihomogeneous of row-multidegree `rdeg` and
column-multidegree `cdeg` if every monomial in its support has `(rowMultideg, colMultideg) =
(rdeg, cdeg)`. -/
@[expose] def IsBihomogeneous {n m : ℕ} (rdeg : Fin n → ℕ) (cdeg : Fin m → ℕ)
    (f : MvPolynomial (Fin n × Fin m) R) : Prop :=
  ∀ e ∈ f.support, rowMultideg e = rdeg ∧ colMultideg e = cdeg

theorem isBihomogeneous_zero {n m : ℕ} (rdeg : Fin n → ℕ) (cdeg : Fin m → ℕ) :
    IsBihomogeneous rdeg cdeg (0 : MvPolynomial (Fin n × Fin m) R) := by
  intro e he; simp at he

theorem isBihomogeneous_add {n m : ℕ} {rdeg : Fin n → ℕ} {cdeg : Fin m → ℕ}
    {f g : MvPolynomial (Fin n × Fin m) R}
    (hf : IsBihomogeneous rdeg cdeg f) (hg : IsBihomogeneous rdeg cdeg g) :
    IsBihomogeneous rdeg cdeg (f + g) := by
  classical
  intro e he
  rcases Finset.mem_union.1 (MvPolynomial.support_add he) with h | h
  · exact hf e h
  · exact hg e h

theorem isBihomogeneous_mul {n m : ℕ} {r₁ r₂ : Fin n → ℕ} {c₁ c₂ : Fin m → ℕ}
    {f g : MvPolynomial (Fin n × Fin m) R}
    (hf : IsBihomogeneous r₁ c₁ f) (hg : IsBihomogeneous r₂ c₂ g) :
    IsBihomogeneous (r₁ + r₂) (c₁ + c₂) (f * g) := by
  classical
  intro e he
  rcases Finset.mem_add.1 (MvPolynomial.support_mul f g he) with ⟨e₁, h₁, e₂, h₂, rfl⟩
  exact ⟨by rw [rowMultideg_add, (hf e₁ h₁).1, (hg e₂ h₂).1],
    by rw [colMultideg_add, (hf e₁ h₁).2, (hg e₂ h₂).2]⟩

/-- **Lemma `lem:multideg partial derivative`**: If `f` is `(rdeg, cdeg)`-bihomogeneous, then any
Hasse derivative `∂^A f` is `(rdeg - rowMultideg A, cdeg - colMultideg A)`-bihomogeneous (and if
`∂^A f ≠ 0`, then `rowMultideg A ≤ rdeg` and `colMultideg A ≤ cdeg`). -/
theorem hasseDeriv_bihomogeneous {n m : ℕ} {rdeg : Fin n → ℕ} {cdeg : Fin m → ℕ}
    {f : MvPolynomial (Fin n × Fin m) R} (hf : IsBihomogeneous rdeg cdeg f)
    (A : (Fin n × Fin m) →₀ ℕ) :
    IsBihomogeneous (fun i => rdeg i - rowMultideg A i) (fun j => cdeg j - colMultideg A j)
      (MvPolynomial.hasseDeriv A f) ∧
    (MvPolynomial.hasseDeriv A f ≠ 0 →
      (∀ i, rowMultideg A i ≤ rdeg i) ∧ (∀ j, colMultideg A j ≤ cdeg j)) := by
  classical
  have h1 : IsBihomogeneous (fun i => rdeg i - rowMultideg A i)
      (fun j => cdeg j - colMultideg A j) (MvPolynomial.hasseDeriv A f) := by
    intro e he
    rw [MvPolynomial.mem_support_iff, MvPolynomial.hasseDeriv_coeff] at he
    have hmem : e + A ∈ f.support := MvPolynomial.mem_support_iff.2 (right_ne_zero_of_mul he)
    have hbi := hf (e + A) hmem
    constructor
    · funext i
      have hi := congrFun hbi.1 i
      rw [rowMultideg_add, Pi.add_apply] at hi
      omega
    · funext j
      have hj := congrFun hbi.2 j
      rw [colMultideg_add, Pi.add_apply] at hj
      omega
  refine ⟨h1, fun hne => ?_⟩
  obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.2 hne
  rw [MvPolynomial.mem_support_iff, MvPolynomial.hasseDeriv_coeff] at he
  have hmem : e + A ∈ f.support := MvPolynomial.mem_support_iff.2 (right_ne_zero_of_mul he)
  have hbi := hf (e + A) hmem
  constructor
  · intro i
    have hi := congrFun hbi.1 i
    rw [rowMultideg_add, Pi.add_apply] at hi
    omega
  · intro j
    have hj := congrFun hbi.2 j
    rw [colMultideg_add, Pi.add_apply] at hj
    omega

/-- Nonzero bihomogeneous polynomials of pairwise distinct `(rowMultideg, colMultideg)` are
linearly independent over any field `F`. -/
theorem linearIndependent_of_bihomogeneous {F : Type*} [Field F] {n m : ℕ} {ι : Type*}
    (rdeg : ι → Fin n → ℕ) (cdeg : ι → Fin m → ℕ)
    (v : ι → MvPolynomial (Fin n × Fin m) F)
    (hbi : ∀ k, IsBihomogeneous (rdeg k) (cdeg k) (v k))
    (hne : ∀ k, v k ≠ 0)
    (hinj : Function.Injective (fun k => (rdeg k, cdeg k))) :
    LinearIndependent F v := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum k hk
  by_contra hgk
  obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.2 (hne k)
  have hcoeff := congrArg (fun p : MvPolynomial (Fin n × Fin m) F => p.coeff e) hsum
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
  rw [Finset.sum_eq_single k] at hcoeff
  · exact mul_ne_zero hgk (MvPolynomial.mem_support_iff.1 he) hcoeff
  · intro j _ hjk
    have hj0 : (v j).coeff e = 0 := by
      by_contra hne0
      have hmem : e ∈ (v j).support := MvPolynomial.mem_support_iff.2 hne0
      have h1 := hbi k e he
      have h2 := hbi j e hmem
      exact hjk (hinj (Prod.ext (h2.1.symm.trans h1.1) (h2.2.symm.trans h1.2)))
    rw [hj0, mul_zero]
  · intro h; exact absurd hk h

end HassePrelims

/-! ### Partial derivative spaces and Lemma `lem:pd linear transformation` -/

section PartialDerivSpaces

variable {F : Type*} [Field F] {σ : Type*}

/-- `∂_{<∞}(f)`: the `F`-linear span of all Hasse derivatives of `f`. -/
@[expose] noncomputable def partialDerivSpace (f : MvPolynomial σ F) :
    Submodule F (MvPolynomial σ F) :=
  Submodule.span F (Set.range fun d : σ →₀ ℕ => MvPolynomial.hasseDeriv d f)

/-- `∂_d(f)`: the `F`-linear span of order-`d` Hasse derivatives of `f`. -/
@[expose] noncomputable def partialDerivSpaceEq (d : ℕ) (f : MvPolynomial σ F) :
    Submodule F (MvPolynomial σ F) :=
  Submodule.span F { p | ∃ a : σ →₀ ℕ, a.sum (fun _ k => k) = d ∧ MvPolynomial.hasseDeriv a f = p }

/-- `∂_{\le d}(f)`: the `F`-linear span of Hasse derivatives of `f` of order at most `d`. -/
@[expose] noncomputable def partialDerivSpaceLe (d : ℕ) (f : MvPolynomial σ F) :
    Submodule F (MvPolynomial σ F) :=
  Submodule.span F { p | ∃ a : σ →₀ ℕ, a.sum (fun _ k => k) ≤ d ∧ MvPolynomial.hasseDeriv a f = p }

theorem partialDerivSpaceLe_le_partialDerivSpace (d : ℕ) (f : MvPolynomial σ F) :
    partialDerivSpaceLe d f ≤ partialDerivSpace f := by
  refine Submodule.span_mono ?_
  rintro p ⟨a, _, rfl⟩
  exact ⟨a, rfl⟩

/-- When `d ≥ f.totalDegree`, `∂_{\le d}(f) = ∂_{<∞}(f)`. -/
theorem partialDerivSpaceLe_eq_partialDerivSpace {d : ℕ} {f : MvPolynomial σ F}
    (hd : f.totalDegree ≤ d) :
    partialDerivSpaceLe d f = partialDerivSpace f := by
  apply le_antisymm (partialDerivSpaceLe_le_partialDerivSpace d f)
  refine Submodule.span_le.2 ?_
  rintro p ⟨a, rfl⟩
  by_cases ha : a.sum (fun _ k => k) ≤ d
  · exact Submodule.subset_span ⟨a, ha, rfl⟩
  · have h0 : MvPolynomial.hasseDeriv a f = 0 := by
      ext m
      rw [MvPolynomial.hasseDeriv_coeff]
      have hnot : m + a ∉ f.support := by
        intro hmem
        have hle := MvPolynomial.le_totalDegree hmem
        have hadd : (m + a).sum (fun _ k => k) = m.sum (fun _ k => k) + a.sum (fun _ k => k) :=
          Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
        omega
      simp [MvPolynomial.notMem_support_iff.1 hnot]
    change MvPolynomial.hasseDeriv a f ∈ partialDerivSpaceLe d f
    rw [h0]
    exact Submodule.zero_mem _

/-- Every partial derivative space of a polynomial over a finite variable set is
finite-dimensional. -/
theorem finiteDimensional_partialDerivSpace [Finite σ] (f : MvPolynomial σ F) :
    FiniteDimensional F (partialDerivSpace f) := by
  classical
  cases nonempty_fintype σ
  let D : Finset (σ →₀ ℕ) :=
    (Finset.univ.pi fun i : σ => Finset.range (f.degreeOf i + 1)).image fun g =>
      Finsupp.onFinset Finset.univ (fun i => g i (Finset.mem_univ i)) (fun _ _ => Finset.mem_univ _)
  have hle : partialDerivSpace f ≤ Submodule.span F (D.image fun a => MvPolynomial.hasseDeriv a f :
      Set (MvPolynomial σ F)) := by
    refine Submodule.span_le.2 ?_
    rintro p ⟨a, rfl⟩
    by_cases hdeg : ∀ i : σ, a i ≤ f.degreeOf i
    · apply Submodule.subset_span
      rw [Finset.coe_image]
      refine ⟨a, ?_, rfl⟩
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨fun i _ => a i, Finset.mem_pi.2 fun i _ => Finset.mem_range.2
        (Nat.lt_succ_of_le (hdeg i)), ?_⟩
      ext i; simp
    · push Not at hdeg
      rcases hdeg with ⟨i, hi⟩
      change MvPolynomial.hasseDeriv a f ∈ _
      rw [MvPolynomial.hasseDeriv_eq_zero_of_degreeOf_lt hi]
      exact Submodule.zero_mem _
  have : FiniteDimensional F
      (Submodule.span F (D.image fun a => MvPolynomial.hasseDeriv a f : Set (MvPolynomial σ F))) :=
    FiniteDimensional.span_of_finite F (Finset.finite_toSet _)
  exact Submodule.finiteDimensional_of_le hle

theorem finiteDimensional_partialDerivSpaceLe [Finite σ] (d : ℕ) (f : MvPolynomial σ F) :
    FiniteDimensional F (partialDerivSpaceLe d f) := by
  have := finiteDimensional_partialDerivSpace f
  exact Submodule.finiteDimensional_of_le (partialDerivSpaceLe_le_partialDerivSpace d f)

/-- Linear change of variables `x_i ↦ ∑_j A_{i,j} x_j`. -/
@[expose] noncomputable def linSubst [Fintype σ] (A : Matrix σ σ F) :
    MvPolynomial σ F →ₐ[F] MvPolynomial σ F :=
  MvPolynomial.aeval (fun i => ∑ j : σ, MvPolynomial.C (A i j) * MvPolynomial.X j)

theorem linSubst_def [Fintype σ] (A : Matrix σ σ F) :
    linSubst A =
      MvPolynomial.aeval (fun i => ∑ j : σ, MvPolynomial.C (A i j) * MvPolynomial.X j) := rfl

/-- Exact chain rule for Hasse derivatives under a linear change of variables `x ↦ A x`: every
order-`e` Hasse derivative of `f(Ax)` lies in the `F`-span of `{ (∂^b f)(Ax) : |b| = |e| }`. -/
theorem hasseDeriv_linSubst_mem_span [Fintype σ] (A : Matrix σ σ F)
    (f : MvPolynomial σ F) (e : σ →₀ ℕ) :
    MvPolynomial.hasseDeriv e (linSubst A f) ∈
      Submodule.span F
        { p | ∃ b : σ →₀ ℕ, b.sum (fun _ k => k) = e.sum (fun _ k => k) ∧
          linSubst A (MvPolynomial.hasseDeriv b f) = p } := by
  classical
  let ax : σ → MvPolynomial σ F := fun i =>
    ∑ j : σ, MvPolynomial.C (A i j) * MvPolynomial.X j
  let ay : σ → MvPolynomial σ (MvPolynomial σ F) := fun i =>
    ∑ j : σ, MvPolynomial.C (MvPolynomial.C (A i j)) * MvPolynomial.X j
  have htaylor_eq :
      MvPolynomial.taylor (MvPolynomial.X : σ → MvPolynomial σ F)
        (MvPolynomial.map MvPolynomial.C (linSubst A f)) =
      ∑ b ∈ (MvPolynomial.taylor (MvPolynomial.X : σ → MvPolynomial σ F)
          (MvPolynomial.map MvPolynomial.C f)).support,
        MvPolynomial.C (linSubst A (MvPolynomial.hasseDeriv b f)) *
          b.prod (fun i k => ay i ^ k) := by
    have hcomp :
        MvPolynomial.taylor (MvPolynomial.X : σ → MvPolynomial σ F)
          (MvPolynomial.map MvPolynomial.C (linSubst A f)) =
        MvPolynomial.eval₂Hom
          (MvPolynomial.C.comp (MvPolynomial.C : F →+* MvPolynomial σ F))
          (fun i => MvPolynomial.C (ax i) + ay i) f := by
      have hlhs :
          (MvPolynomial.taylor (MvPolynomial.X : σ → MvPolynomial σ F)).toRingHom.comp
            ((MvPolynomial.map MvPolynomial.C).comp (linSubst A).toRingHom) =
          MvPolynomial.eval₂Hom
            (MvPolynomial.C.comp (MvPolynomial.C : F →+* MvPolynomial σ F))
            (fun i => MvPolynomial.C (ax i) + ay i) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [linSubst]
        · intro i
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, linSubst,
            MvPolynomial.aeval_X, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
            MvPolynomial.taylor_C, MvPolynomial.taylor_X, MvPolynomial.eval₂Hom_X', ax, ay]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      exact congrArg (fun φ => φ f) hlhs
    rw [hcomp]
    let Φ : MvPolynomial σ (MvPolynomial σ F) →+* MvPolynomial σ (MvPolynomial σ F) :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (linSubst A).toRingHom) ay
    have hΦ_eq : Φ.comp ((MvPolynomial.taylor
        (MvPolynomial.X : σ → MvPolynomial σ F)).toRingHom.comp
        (MvPolynomial.map MvPolynomial.C)) =
        MvPolynomial.eval₂Hom
          (MvPolynomial.C.comp (MvPolynomial.C : F →+* MvPolynomial σ F))
          (fun i => MvPolynomial.C (ax i) + ay i) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [Φ, linSubst]
      · intro i
        simp only [RingHom.comp_apply, MvPolynomial.map_X, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.taylor_X, map_add, Φ, MvPolynomial.eval₂Hom_C,
          MvPolynomial.eval₂Hom_X', linSubst, MvPolynomial.aeval_X, ax]
        rw [add_comm]
    rw [← congrArg (fun φ => φ f) hΦ_eq]
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    conv_lhs => rw [(MvPolynomial.taylor (MvPolynomial.X : σ → MvPolynomial σ F)
      (MvPolynomial.map MvPolynomial.C f)).as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd]
    simp only [Φ, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, MvPolynomial.coeff_taylor_X_map_C, map_pow, MvPolynomial.eval₂Hom_X']
  have hcoeff := congrArg (fun P => P.coeff e) htaylor_eq
  rw [MvPolynomial.coeff_taylor_X_map_C, MvPolynomial.coeff_sum] at hcoeff
  rw [hcoeff]
  refine Submodule.sum_mem _ fun b _ => ?_
  let ayF : σ → MvPolynomial σ F := fun i =>
    ∑ j : σ, MvPolynomial.C (A i j) * MvPolynomial.X j
  have hay_map : ∀ i, ay i = MvPolynomial.map MvPolynomial.C (ayF i) := fun i => by
    simp [ay, ayF, map_sum, map_mul]
  have hprod_map : b.prod (fun i k => ay i ^ k) =
      MvPolynomial.map MvPolynomial.C (b.prod (fun i k => ayF i ^ k)) := by
    rw [map_finsuppProd]
    refine Finsupp.prod_congr fun i _ => ?_
    rw [map_pow, hay_map]
  rw [hprod_map, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
  by_cases hdeg : b.sum (fun _ k => k) = e.sum (fun _ k => k)
  · rw [mul_comm, ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, hdeg, rfl⟩)
  · have hhom : (b.prod (fun i k => ayF i ^ k)).IsHomogeneous (b.sum (fun _ k => k)) := by
      rw [Finsupp.prod, Finsupp.sum]
      refine MvPolynomial.IsHomogeneous.prod b.support _ _ fun i _ => ?_
      have hi1 : (ayF i).IsHomogeneous 1 :=
        MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ =>
          by simpa using (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X _ _)
      simpa using hi1.pow (b i)
    have hcoeff0 : (b.prod (fun i k => ayF i ^ k)).coeff e = 0 := by
      by_contra hne
      have hw : e.sum (fun _ k => k) = b.sum (fun _ k => k) := by
        simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using hhom hne
      exact hdeg hw.symm
    rw [hcoeff0, map_zero, mul_zero]
    exact Submodule.zero_mem _

/-- **Lemma `lem:pd linear transformation`** (bounded order): for any linear substitution `x ↦ Ax`,
`dim(∂_{\le d}(f(Ax))) ≤ dim(∂_{\le d}(f))`, with equality when `A` is invertible. -/
theorem finrank_partialDerivSpaceLe_linearTransform [Fintype σ] (A : Matrix σ σ F)
    (d : ℕ) (f : MvPolynomial σ F) :
    Module.finrank F (partialDerivSpaceLe d (linSubst A f)) ≤
      Module.finrank F (partialDerivSpaceLe d f) := by
  have := finiteDimensional_partialDerivSpaceLe d f
  have hle : partialDerivSpaceLe d (linSubst A f) ≤
      (partialDerivSpaceLe d f).map (linSubst A).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro p ⟨e, he, rfl⟩
    have hmem := hasseDeriv_linSubst_mem_span A f e
    refine Submodule.span_le.2 ?_ hmem
    rintro q ⟨b, hbe, rfl⟩
    exact ⟨MvPolynomial.hasseDeriv b f, Submodule.subset_span ⟨b, hbe ▸ he, rfl⟩, rfl⟩
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)

theorem finrank_partialDerivSpaceLe_linearTransform_eq [Fintype σ] [DecidableEq σ]
    {A : Matrix σ σ F} (hA : IsUnit A.det) (d : ℕ) (f : MvPolynomial σ F) :
    Module.finrank F (partialDerivSpaceLe d (linSubst A f)) =
      Module.finrank F (partialDerivSpaceLe d f) := by
  apply le_antisymm (finrank_partialDerivSpaceLe_linearTransform A d f)
  have hinv : linSubst A⁻¹ (linSubst A f) = f := by
    have hcomp : (linSubst A⁻¹).comp (linSubst A) = AlgHom.id F _ := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, AlgHom.id_apply, linSubst, MvPolynomial.aeval_X, map_sum,
        map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      calc ∑ j : σ, MvPolynomial.C (A i j) *
              ∑ k : σ, MvPolynomial.C (A⁻¹ j k) * MvPolynomial.X k
          = ∑ k : σ, (∑ j : σ, MvPolynomial.C (A i j) * MvPolynomial.C (A⁻¹ j k)) *
              MvPolynomial.X k := by
            simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
            exact Finset.sum_comm
        _ = ∑ k : σ, MvPolynomial.C ((A * A⁻¹) i k) * MvPolynomial.X k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp [Matrix.mul_apply, map_sum, map_mul]
        _ = MvPolynomial.X i := by
            rw [Matrix.mul_nonsing_inv A hA]
            simp [Matrix.one_apply]
    exact AlgHom.congr_fun hcomp f
  conv_lhs => rw [← hinv]
  exact finrank_partialDerivSpaceLe_linearTransform A⁻¹ d (linSubst A f)

/-- **Lemma `lem:pd linear transformation`** (unbounded order `∂_{<∞}`). -/
theorem finrank_partialDerivSpace_linearTransform [Fintype σ] (A : Matrix σ σ F)
    (f : MvPolynomial σ F) :
    Module.finrank F (partialDerivSpace (linSubst A f)) ≤
      Module.finrank F (partialDerivSpace f) := by
  let d := max f.totalDegree (linSubst A f).totalDegree
  rw [← partialDerivSpaceLe_eq_partialDerivSpace (le_max_right _ _),
    ← partialDerivSpaceLe_eq_partialDerivSpace (le_max_left _ _)]
  exact finrank_partialDerivSpaceLe_linearTransform A d f

theorem finrank_partialDerivSpace_linearTransform_eq [Fintype σ] [DecidableEq σ]
    {A : Matrix σ σ F} (hA : IsUnit A.det) (f : MvPolynomial σ F) :
    Module.finrank F (partialDerivSpace (linSubst A f)) =
      Module.finrank F (partialDerivSpace f) := by
  let d := max f.totalDegree (linSubst A f).totalDegree
  rw [← partialDerivSpaceLe_eq_partialDerivSpace (le_max_right _ _),
    ← partialDerivSpaceLe_eq_partialDerivSpace (le_max_left _ _)]
  exact finrank_partialDerivSpaceLe_linearTransform_eq hA d f

/-- Hasse derivatives commute with border approximation `g(X, ε) = g₀(X) + O(ε)`. -/
theorem approximates_hasseDeriv {g : MvPolynomial σ F⸨X⸩} {g₀ : MvPolynomial σ F}
    (h : Approximates g g₀) (a : σ →₀ ℕ) :
    Approximates (MvPolynomial.hasseDeriv a g) (MvPolynomial.hasseDeriv a g₀) := by
  intro e t ht
  rw [MvPolynomial.hasseDeriv_coeff, MvPolynomial.hasseDeriv_coeff]
  rw [← nsmul_eq_mul, HahnSeries.coeff_nsmul, Pi.smul_apply, nsmul_eq_mul, h (e + a) t ht]
  split_ifs <;> simp

/-- Scaling by a nonzero scalar preserves `∂_{\le d}` and `∂_{<∞}`. -/
theorem partialDerivSpaceLe_C_mul {α : F} (hα : α ≠ 0) (d : ℕ) (f : MvPolynomial σ F) :
    partialDerivSpaceLe d (MvPolynomial.C α * f) = partialDerivSpaceLe d f := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro p ⟨a, ha, rfl⟩
    rw [← MvPolynomial.algebraMap_eq, ← Algebra.smul_def, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)
  · refine Submodule.span_le.2 ?_
    rintro p ⟨a, ha, rfl⟩
    have h1 : MvPolynomial.hasseDeriv a f =
        α⁻¹ • MvPolynomial.hasseDeriv a (MvPolynomial.C α * f) := by
      rw [← MvPolynomial.algebraMap_eq, ← Algebra.smul_def, map_smul, smul_smul,
        inv_mul_cancel₀ hα, one_smul]
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)

theorem partialDerivSpace_C_mul {α : F} (hα : α ≠ 0) (f : MvPolynomial σ F) :
    partialDerivSpace (MvPolynomial.C α * f) = partialDerivSpace f := by
  let d := max f.totalDegree (MvPolynomial.C α * f).totalDegree
  rw [← partialDerivSpaceLe_eq_partialDerivSpace (le_max_right _ _),
    ← partialDerivSpaceLe_eq_partialDerivSpace (le_max_left _ _)]
  exact partialDerivSpaceLe_C_mul hα d f

/-- Extension of scalars `F ↪ F⸨X⸩` does not increase `dim(∂_{\le d})`. -/
theorem finrank_partialDerivSpaceLe_map_C_le [Finite σ] (d : ℕ) (f : MvPolynomial σ F) :
    Module.finrank F⸨X⸩
        (partialDerivSpaceLe d (MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) f)) ≤
      Module.finrank F (partialDerivSpaceLe d f) := by
  classical
  have := finiteDimensional_partialDerivSpaceLe d f
  have := finiteDimensional_partialDerivSpaceLe d
    (MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) f)
  let b := Module.finBasis F (partialDerivSpaceLe d f)
  let imgs : Fin (Module.finrank F (partialDerivSpaceLe d f)) → MvPolynomial σ F⸨X⸩ :=
    fun i => MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) (b i).1
  have hle : partialDerivSpaceLe d (MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) f) ≤
      Submodule.span F⸨X⸩ (Set.range imgs) := by
    refine Submodule.span_le.2 ?_
    rintro p ⟨a, ha, rfl⟩
    have hcomm : MvPolynomial.hasseDeriv a (MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) f) =
        MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) (MvPolynomial.hasseDeriv a f) := by
      ext e
      rw [MvPolynomial.hasseDeriv_coeff, MvPolynomial.coeff_map, MvPolynomial.coeff_map,
        MvPolynomial.hasseDeriv_coeff, map_mul, map_natCast]
    rw [hcomm]
    let v : partialDerivSpaceLe d f := ⟨MvPolynomial.hasseDeriv a f,
      Submodule.subset_span ⟨a, ha, rfl⟩⟩
    have hv : (v : MvPolynomial σ F) = ∑ i, (b.repr v i) • (b i).1 := by
      have hsr := congrArg Subtype.val (b.sum_repr v).symm
      simpa only [Submodule.coe_sum, SetLike.val_smul] using hsr
    change MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) (v : MvPolynomial σ F) ∈ _
    rw [hv, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.map_C,
      ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have : Module.Finite F⸨X⸩ (Submodule.span F⸨X⸩ (Set.range imgs)) :=
    Module.Finite.span_of_finite F⸨X⸩ (Set.finite_range imgs)
  refine (Submodule.finrank_mono hle).trans ?_
  rw [← Fintype.range_linearCombination F⸨X⸩ imgs]
  exact (LinearMap.finrank_range_le _).trans (by rw [Module.finrank_fin_fun])

/-- Semicontinuity of `dim(∂_{\le d})` under border specialization `ε ↦ 0` over `F⸨X⸩`. -/
theorem finrank_partialDerivSpaceLe_le_of_approximates [Finite σ] {d : ℕ}
    {g : MvPolynomial σ F⸨X⸩} {g₀ : MvPolynomial σ F} (h : Approximates g g₀) :
    Module.finrank F (partialDerivSpaceLe d g₀) ≤
      Module.finrank F⸨X⸩ (partialDerivSpaceLe d g) := by
  classical
  have := finiteDimensional_partialDerivSpaceLe d g₀
  have := finiteDimensional_partialDerivSpaceLe d g
  let S : Set (MvPolynomial σ F) :=
    { p | ∃ a : σ →₀ ℕ, a.sum (fun _ k => k) ≤ d ∧ MvPolynomial.hasseDeriv a g₀ = p }
  obtain ⟨B, hBS, hB_span, hB_ind⟩ := exists_linearIndependent F S
  have hB_mem : ∀ x : B, x.1 ∈ partialDerivSpaceLe d g₀ :=
    fun x => Submodule.subset_span (hBS x.2)
  let ι : B → partialDerivSpaceLe d g₀ := fun x => ⟨x.1, hB_mem x⟩
  have hι_ind : LinearIndependent F ι := by
    rw [linearIndependent_iff'] at hB_ind ⊢
    intro s c hc i hi
    have hc' : ∑ x ∈ s, c x • (x : MvPolynomial σ F) = 0 := by
      simpa [ι] using congrArg Subtype.val hc
    exact hB_ind s c hc' i hi
  have hι_span : ⊤ ≤ Submodule.span F (Set.range ι) := by
    have hmap_eq : Submodule.span F (Set.range ι) = ⊤ := by
      apply Submodule.map_injective_of_injective
        (f := (partialDerivSpaceLe d g₀).subtype) Subtype.val_injective
      rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span]
      have himg : (partialDerivSpaceLe d g₀).subtype '' Set.range ι = B := by
        ext x
        constructor
        · rintro ⟨_, ⟨⟨y, hy⟩, rfl⟩, rfl⟩; exact hy
        · intro hx; exact ⟨ι ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
      rw [himg, hB_span]
      rfl
    rw [hmap_eq]
  let basisB : Module.Basis B F (partialDerivSpaceLe d g₀) := Module.Basis.mk hι_ind hι_span
  have : Finite B := Module.Finite.finite_basis basisB
  have : Fintype B := Fintype.ofFinite B
  have hcard : Module.finrank F (partialDerivSpaceLe d g₀) = Fintype.card B :=
    Module.finrank_eq_card_basis basisB
  rw [hcard]
  have ha_ex : ∀ x : B, ∃ a : σ →₀ ℕ,
      a.sum (fun _ k => k) ≤ d ∧ MvPolynomial.hasseDeriv a g₀ = x.1 :=
    fun x => hBS x.2
  choose a ha_deg ha_eq using ha_ex
  let lift : B → partialDerivSpaceLe d g :=
    fun x => ⟨MvPolynomial.hasseDeriv (a x) g, Submodule.subset_span ⟨a x, ha_deg x, rfl⟩⟩
  have hlift_ind : LinearIndependent F⸨X⸩ lift := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push Not at hne
    let Sc : Finset B := Finset.univ.filter (fun x => c x ≠ 0)
    have hSc_ne : Sc.Nonempty := by
      rcases hne with ⟨x, hx⟩
      exact ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩⟩
    have hsupp_ne : ∀ x ∈ Sc, (c x).support.Nonempty := fun x hx => by
      have hc0 : c x ≠ 0 := (Finset.mem_filter.1 hx).2
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      apply hc0
      ext t
      have ht : t ∉ (c x).support := by rw [hempty]; exact Set.notMem_empty t
      simpa [HahnSeries.mem_support] using ht
    let ord : B → ℤ := fun x =>
      if hx : x ∈ Sc then (c x).isPWO_support.isWF.min (hsupp_ne x hx) else 0
    let k₀ : ℤ := Sc.inf' hSc_ne ord
    have hk₀_le : ∀ x : B, ∀ t < k₀, (c x).coeff t = 0 := fun x t ht => by
      by_cases hx : x ∈ Sc
      · have hle : k₀ ≤ ord x := Finset.inf'_le ord hx
        have hlt : t < ord x := lt_of_lt_of_le ht hle
        by_contra h0
        have hmem : t ∈ (c x).support := (HahnSeries.mem_support (c x) t).2 h0
        have hmin : ord x ≤ t := by
          dsimp only [ord]; simp only [hx, ↓reduceDIte]
          exact (c x).isPWO_support.isWF.min_le (hsupp_ne x hx) hmem
        exact not_le_of_gt hlt hmin
      · have hc0 : c x = 0 := by
          by_contra h0; exact hx (Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩)
        rw [hc0]; simp
    obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := Finset.exists_mem_eq_inf' hSc_ne ord
    have hx₀_ne : (c x₀).coeff k₀ ≠ 0 := by
      have hmin_mem : ord x₀ ∈ (c x₀).support := by
        dsimp only [ord]; simp only [hx₀_mem, ↓reduceDIte]
        exact (c x₀).isPWO_support.isWF.min_mem (hsupp_ne x₀ hx₀_mem)
      rw [← hx₀_eq] at hmin_mem
      exact (HahnSeries.mem_support (c x₀) k₀).1 hmin_mem
    have hrel0 : ∑ x : B, ((c x).coeff k₀) • x.1 = 0 := by
      ext e
      rw [MvPolynomial.coeff_sum]
      change ∑ x : B, (((c x).coeff k₀) • x.1).coeff e = 0
      have hhc : (∑ x : B, c x • MvPolynomial.hasseDeriv (a x) g) = 0 := by
        have := congrArg Subtype.val hc
        simpa [lift] using this
      have hce := congrArg (fun P => (P.coeff e).coeff k₀) hhc
      have h0e : ((0 : MvPolynomial σ F⸨X⸩).coeff e).coeff k₀ = 0 := by simp
      simp only [MvPolynomial.coeff_sum, HahnSeries.coeff_sum, h0e] at hce
      rw [← hce]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, smul_eq_mul, smul_eq_mul,
        HahnSeries.coeff_mul]
      have happ := approximates_hasseDeriv h (a x)
      have hzero_other : ∀ uv ∈ Finset.antidiagonal (c x).isPWO_support
          ((MvPolynomial.hasseDeriv (a x) g).coeff e).isPWO_support k₀,
          uv ≠ (k₀, 0) →
          (c x).coeff uv.1 * ((MvPolynomial.hasseDeriv (a x) g).coeff e).coeff uv.2 = 0 := by
        intro uv huv hne_pair
        have hsum_uv : uv.1 + uv.2 = k₀ := (Finset.mem_antidiagonal.1 huv).2.2
        by_cases h1 : uv.1 < k₀
        · rw [hk₀_le x uv.1 h1, zero_mul]
        · have h2 : uv.2 < 0 := by
            by_contra hge
            have hu1 : uv.1 = k₀ := by omega
            have hu2 : uv.2 = 0 := by omega
            exact hne_pair (Prod.ext hu1 hu2)
          rw [happ e uv.2 (le_of_lt h2)]
          simp [ne_of_lt h2]
      by_cases hmem : (k₀, (0 : ℤ)) ∈ Finset.antidiagonal (c x).isPWO_support
          ((MvPolynomial.hasseDeriv (a x) g).coeff e).isPWO_support k₀
      · rw [Finset.sum_eq_single (k₀, 0) hzero_other (fun h => absurd hmem h)]
        rw [happ e 0 le_rfl, ha_eq x]
        simp
      · rw [Finset.sum_eq_zero fun uv huv => hzero_other uv huv (fun h => hmem (h ▸ huv))]
        rw [Finset.mem_antidiagonal] at hmem
        have hsum0 : k₀ + 0 = k₀ := add_zero k₀
        have hor : (c x).coeff k₀ = 0 ∨
            ((MvPolynomial.hasseDeriv (a x) g).coeff e).coeff 0 = 0 := by
          by_contra hboth
          push Not at hboth
          exact hmem ⟨(HahnSeries.mem_support _ _).2 hboth.1,
            (HahnSeries.mem_support _ _).2 hboth.2, hsum0⟩
        rcases hor with h1 | h2
        · rw [h1, zero_mul]
        · rw [happ e 0 le_rfl, ha_eq x] at h2
          simp only [↓reduceIte] at h2
          rw [h2, mul_zero]
    have hcoeff0 := (Fintype.linearIndependent_iff.1 hB_ind) (fun x => (c x).coeff k₀) hrel0 x₀
    exact hx₀_ne hcoeff0
  exact hlift_ind.fintype_card_le_finrank

/-- Semicontinuity of `dim(∂_{<∞})` under border specialization `ε ↦ 0` over `F⸨X⸩`. -/
theorem finrank_partialDerivSpace_le_of_approximates [Finite σ]
    {g : MvPolynomial σ F⸨X⸩} {g₀ : MvPolynomial σ F} (h : Approximates g g₀) :
    Module.finrank F (partialDerivSpace g₀) ≤
      Module.finrank F⸨X⸩ (partialDerivSpace g) := by
  let d := max g₀.totalDegree g.totalDegree
  rw [← partialDerivSpaceLe_eq_partialDerivSpace (le_max_left _ _),
    ← partialDerivSpaceLe_eq_partialDerivSpace (le_max_right _ _)]
  exact finrank_partialDerivSpaceLe_le_of_approximates h

end PartialDerivSpaces

end Papers.arxiv_2112_00792
