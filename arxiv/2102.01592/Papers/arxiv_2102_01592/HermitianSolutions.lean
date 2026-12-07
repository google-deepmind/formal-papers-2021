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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2102_01592.Defs
public import Papers.arxiv_2102_01592.Examples
public import Papers.arxiv_2102_01592.PositiveSolutions

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Complex-Valued Hermitian Solutions of the Kac--Bernstein Functional Equation

This module formalizes the main representation theorems of Section 3 of G. M. Feldman,
*Solution of the Kac--Bernstein functional equation on Abelian groups in the class of positive
functions* (`arXiv:2102.01592v1`):

1. **General nowhere-vanishing Hermitian solutions (``, ``)**: every pair of
   nowhere-vanishing Hermitian functions $f, g : X \to \mathbb{C}$ satisfying the Kac--Bernstein
   functional equation on an additive commutative group $X$ admits the representation
   $f(x) = \alpha(x) a(x) \exp(P(x) + r(x))$ and $g(x) = \beta(x) b(x) \exp(P(x) - r(x))$, where
   $\alpha, \beta$ are unit-circle characters, $a, b$ are $\pm 1$-valued and constant on cosets of
   $X^{(4)}$, $P$ satisfies the parallelogram law, and $r$ is constant on cosets of $X^{(2)}$.
2. **Refinements when $X / X^{(2)} \cong \mathbb{Z}/2\mathbb{Z}$ or $X^{(2)} = X$ (``,
   ``)**: when $X / X^{(2)} \cong \mathbb{Z}/2\mathbb{Z}$, the sign factors $a, b$
   become unit-circle characters and the representation simplifies to
   $f(x) = \pm \alpha(x) \exp(P(x) + r(x))$, $g(x) = \pm \beta(x) \exp(P(x) - r(x))$; when
   $X^{(2)} = X$, $r$ reduces further to a real constant.
3. **Symmetric equation in the nowhere-vanishing Hermitian class (``, ``)**:
   for $f = g$, the sign factor $a$ is constant on cosets of $X^{(2)}$, giving a complete
   characterization $f(x) = \alpha(x) a(x) \exp(P(x))$.
4. **General not-identically-zero Hermitian solutions on $2$-divisible groups (``,
   ``)**: when $X^{(2)} = X$, every pair of not-identically-zero Hermitian solutions
   is supported on a subgroup $G \le X$ whose quotient $X / G$ contains no elements of order $2$,
   with $f(x) = \pm \alpha(x) \exp(P(x) + r)$ and $g(x) = \pm \beta(x) \exp(P(x) - r)$ on $G$
   (with the same sign) and $0$ outside $G$.
5. **Non-degenerate intended-domain witnesses**: explicit realizations on
   $(\mathbb{Z}/4\mathbb{Z})^2$
   and $\mathbb{R} \times \mathbb{Z}/3\mathbb{Z}$ with proper order-$2$-free-quotient support
   subgroup $\mathbb{R} \times \{0\}$.

## Main declarations

* `Papers.arxiv_2102_01592.exists_complex_rep_of_ne_zero_hermitian_isKacBernsteinPair`:
  Theorem 3.1 (``, ``).
* `Papers.arxiv_2102_01592.isUnitCircleChar_of_quotient_nsmulSubgroup_two_equiv_zmod_two`,
  `Papers.arxiv_2102_01592.exists_complex_rep_of_quotient_nsmulSubgroup_two_equiv_zmod_two`,
`Papers.arxiv_2102_01592.exists_complex_rep_of_two_divisible_ne_zero_hermitian_kb`:
  Remark 3.2 (``, ``).
* `Papers.arxiv_2102_01592.exists_complex_rep_of_ne_zero_hermitian_isSymmetricKacBernstein`,
  `Papers.arxiv_2102_01592.ne_zero_and_hermitian_and_isSymmetricKacBernstein_iff`:
  Corollary 3.1 (``, ``).
*
  `Papers.arxiv_2102_01592.exists_piecewise_rep_of_two_divisible_hermitian_kb`,
  `Papers.arxiv_2102_01592.two_divisible_hermitian_and_isKacBernsteinPair_iff`:
  Theorem 3.2 (``, ``).
* `Papers.arxiv_2102_01592.complexSolutions_zmodFour_prod_witness`,
  `Papers.arxiv_2102_01592.piecewiseComplexSolutions_real_prod_zmodThree_witness`:
  non-degenerate witnesses for Theorems 3.1 and 3.2.

## Source correspondence

* `main.tex`:
  - Section 3, Theorem 3.1 (``, ``):
    `Papers.arxiv_2102_01592.exists_complex_rep_of_ne_zero_hermitian_isKacBernsteinPair`.
  - Section 3, Remark 3.2 (``, ``):
    `Papers.arxiv_2102_01592.isUnitCircleChar_of_quotient_nsmulSubgroup_two_equiv_zmod_two`,
    `Papers.arxiv_2102_01592.exists_complex_rep_of_quotient_nsmulSubgroup_two_equiv_zmod_two`,
`Papers.arxiv_2102_01592.exists_complex_rep_of_two_divisible_ne_zero_hermitian_kb`.
  - Section 3, Corollary 3.1 (``, ``):
    `Papers.arxiv_2102_01592.exists_complex_rep_of_ne_zero_hermitian_isSymmetricKacBernstein`,
    `Papers.arxiv_2102_01592.ne_zero_and_hermitian_and_isSymmetricKacBernstein_iff`.
  - Section 3, Theorem 3.2 (``, ``):
`Papers.arxiv_2102_01592.exists_piecewise_rep_of_two_divisible_hermitian_kb`,
    `Papers.arxiv_2102_01592.two_divisible_hermitian_and_isKacBernsteinPair_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open FiniteDifference

namespace Papers.arxiv_2102_01592

section HermitianSolutions

variable {X : Type*} [AddCommGroup X]

/-! ### 1. Unit-modulus Kac--Bernstein pairs and coset constancy on $X^{(4)}$ -/

private lemma unit_norm_kacBernstein_two_nsmul {p q : X → ℂ}
    (hq0 : q 0 = 1) (hq_norm : ∀ x : X, ‖q x‖ = 1)
    (hqH : IsHermitianFun q) (hpq : IsKacBernsteinPair p q) (x : X) :
    p (2 • x) = p x ^ 2 := by
  have hxx := isKacBernsteinPair_iff.mp hpq x x
  rw [← two_nsmul, sub_self, hq0, mul_one] at hxx
  have hqq : q x * q (-x) = 1 := hqH.mul_apply_neg_eq_one (hq_norm x)
  calc p (2 • x) = p x * p x * (q x * q (-x)) := by rw [hxx]; ring
    _ = p x ^ 2 := by rw [hqq, mul_one, sq]

private lemma unit_norm_kacBernstein_add_sq {p q : X → ℂ}
    (hq_norm : ∀ x : X, ‖q x‖ = 1) (hqH : IsHermitianFun q)
    (hpq : IsKacBernsteinPair p q) (x y : X) :
    p (x + y) ^ 2 = p x ^ 2 * p y ^ 2 := by
  have h1 := isKacBernsteinPair_iff.mp hpq x y
  have h2 := isKacBernsteinPair_iff.mp hpq y x
  rw [add_comm y x, show y - x = -(x - y) by abel] at h2
  have hq_xy : q (x - y) * q (-(x - y)) = 1 := hqH.mul_apply_neg_eq_one (hq_norm (x - y))
  have hq_x : q x * q (-x) = 1 := hqH.mul_apply_neg_eq_one (hq_norm x)
  have hq_y : q y * q (-y) = 1 := hqH.mul_apply_neg_eq_one (hq_norm y)
  calc p (x + y) ^ 2
      = p (x + y) ^ 2 * (q (x - y) * q (-(x - y))) := by rw [hq_xy, mul_one]
    _ = (p (x + y) * q (x - y)) * (p (x + y) * q (-(x - y))) := by ring
    _ = (p x * p y * q x * q (-y)) * (p y * p x * q y * q (-x)) := by rw [h1, h2]
    _ = p x ^ 2 * p y ^ 2 * (q x * q (-x)) * (q y * q (-y)) := by ring
    _ = p x ^ 2 * p y ^ 2 := by rw [hq_x, hq_y, mul_one, mul_one]

private lemma unit_norm_kacBernstein_mul_on_nsmulSubgroup_two {p q : X → ℂ}
    (hq0 : q 0 = 1) (hq_norm : ∀ x : X, ‖q x‖ = 1)
    (hqH : IsHermitianFun q) (hpq : IsKacBernsteinPair p q)
    {u v : X} (hu : u ∈ nsmulSubgroup X 2) (hv : v ∈ nsmulSubgroup X 2) :
    p (u + v) = p u * p v := by
  obtain ⟨x, rfl⟩ := mem_nsmulSubgroup_iff.mp hu
  obtain ⟨y, rfl⟩ := mem_nsmulSubgroup_iff.mp hv
  rw [← nsmul_add, unit_norm_kacBernstein_two_nsmul hq0 hq_norm hqH hpq (x + y),
    unit_norm_kacBernstein_add_sq hq_norm hqH hpq x y,
    unit_norm_kacBernstein_two_nsmul hq0 hq_norm hqH hpq x,
    unit_norm_kacBernstein_two_nsmul hq0 hq_norm hqH hpq y]

private lemma signValued_kacBernstein_coset_eq_rel {a b : X → ℂ}
    (ha : IsSignValued a) (hb : IsSignValued b) (hbH : IsHermitianFun b)
    (ha2 : ∀ x ∈ nsmulSubgroup X 2, a x = 1) (hb2 : ∀ x ∈ nsmulSubgroup X 2, b x = 1)
    (hab : IsKacBernsteinPair a b) :
    (∀ x y : X, a (x + y) * b (x - y) = a x * a y * b x * b y) ∧
      (∀ (x₀ u : X), u ∈ nsmulSubgroup X 2 → b (x₀ + u) = a x₀ * b x₀ * a (x₀ + u)) ∧
      ∀ (x₀ u v : X), u ∈ nsmulSubgroup X 2 → v ∈ nsmulSubgroup X 2 →
        a (x₀ + u + v) * a (x₀ + u - v) = 1 := by
  have heq26 : ∀ x y : X, a (x + y) * b (x - y) = a x * a y * b x * b y := by
    intro x y
    have h := isKacBernsteinPair_iff.mp hab x y
    rwa [hbH.apply_neg y, hb.star_eq_self y] at h
  have hcoset_rel : ∀ (x₀ u : X), u ∈ nsmulSubgroup X 2 →
      b (x₀ + u) = a x₀ * b x₀ * a (x₀ + u) := by
    intro x₀ u hu
    have hsum : (x₀ + u) + x₀ ∈ nsmulSubgroup X 2 := by
      have h2x : 2 • x₀ ∈ nsmulSubgroup X 2 := nsmul_mem_nsmulSubgroup 2 x₀
      convert (nsmulSubgroup X 2).add_mem h2x hu using 1
      rw [two_nsmul]
      abel
    have hdiff : (x₀ + u) - x₀ ∈ nsmulSubgroup X 2 := by simpa using hu
    have h26 := heq26 (x₀ + u) x₀
    rw [ha2 _ hsum, hb2 _ hdiff, one_mul] at h26
    have ha0_sq : a x₀ * a x₀ = 1 := ha.mul_self_eq_one x₀
    have hbx_sq : b (x₀ + u) * b (x₀ + u) = 1 := hb.mul_self_eq_one (x₀ + u)
    calc b (x₀ + u)
        = 1 * ((a x₀ * a x₀) * b (x₀ + u)) := by rw [ha0_sq, one_mul, one_mul]
      _ = (a (x₀ + u) * a x₀ * b (x₀ + u) * b x₀) * ((a x₀ * a x₀) * b (x₀ + u)) := by
          rw [← h26]
      _ = (a x₀ * a x₀) * (a x₀ * b x₀ * a (x₀ + u)) * (b (x₀ + u) * b (x₀ + u)) := by ring
      _ = a x₀ * b x₀ * a (x₀ + u) := by rw [ha0_sq, hbx_sq, one_mul, mul_one]
  refine ⟨heq26, hcoset_rel, fun x₀ u v hu hv ↦ ?_⟩
  have h26 := heq26 (x₀ + u) v
  rw [ha2 v hv, hb2 v hv, mul_one, mul_one] at h26
  have huv_sub : x₀ + u - v = x₀ + (u - v) := by abel
  have hb_sub : b (x₀ + u - v) = a x₀ * b x₀ * a (x₀ + u - v) := by
    rw [huv_sub, hcoset_rel x₀ (u - v) ((nsmulSubgroup X 2).sub_mem hu hv)]
  have hb_x : b (x₀ + u) = a x₀ * b x₀ * a (x₀ + u) := hcoset_rel x₀ u hu
  rw [hb_sub, hb_x] at h26
  have heps_sq : (a x₀ * b x₀) * (a x₀ * b x₀) = 1 := by
    calc (a x₀ * b x₀) * (a x₀ * b x₀)
        = (a x₀ * a x₀) * (b x₀ * b x₀) := by ring
      _ = 1 := by rw [ha.mul_self_eq_one, hb.mul_self_eq_one, mul_one]
  have hax_sq : a (x₀ + u) * a (x₀ + u) = 1 := ha.mul_self_eq_one (x₀ + u)
  calc a (x₀ + u + v) * a (x₀ + u - v)
      = ((a x₀ * b x₀) * (a x₀ * b x₀)) * (a (x₀ + u + v) * a (x₀ + u - v)) := by
          rw [heps_sq, one_mul]
    _ = (a x₀ * b x₀) * (a (x₀ + u + v) * (a x₀ * b x₀ * a (x₀ + u - v))) := by ring
    _ = (a x₀ * b x₀) * (a (x₀ + u) * (a x₀ * b x₀ * a (x₀ + u))) := by rw [h26]
    _ = ((a x₀ * b x₀) * (a x₀ * b x₀)) * (a (x₀ + u) * a (x₀ + u)) := by ring
    _ = 1 := by rw [heps_sq, hax_sq, mul_one]

private lemma signValued_kacBernstein_cosetConst_four {a b : X → ℂ}
    (ha : IsSignValued a) (hb : IsSignValued b) (hbH : IsHermitianFun b)
    (ha2 : ∀ x ∈ nsmulSubgroup X 2, a x = 1) (hb2 : ∀ x ∈ nsmulSubgroup X 2, b x = 1)
    (hab : IsKacBernsteinPair a b) :
    IsCosetConst (nsmulSubgroup X 4) a := by
  have h27 := (signValued_kacBernstein_coset_eq_rel ha hb hbH ha2 hb2 hab).2.2
  rw [isCosetConst_iff]
  intro z₁ z₂ hz
  obtain ⟨w, hw⟩ := mem_nsmulSubgroup_iff.mp hz
  have hz1 : z₁ = (z₂ + 2 • w) + 0 + 2 • w := by
    have h4w : 2 • w + 2 • w = z₁ - z₂ := by rw [← add_nsmul]; exact hw
    calc z₁ = (z₁ - z₂) + z₂ := by abel
      _ = (2 • w + 2 • w) + z₂ := by rw [← h4w]
      _ = (z₂ + 2 • w) + 0 + 2 • w := by abel
  have hz2 : z₂ = (z₂ + 2 • w) + 0 - 2 • w := by abel
  have hprod := h27 (z₂ + 2 • w) 0 (2 • w)
    (nsmulSubgroup X 2).zero_mem (nsmul_mem_nsmulSubgroup 2 w)
  rw [← hz1, ← hz2] at hprod
  calc a z₁ = a z₁ * (a z₂ * a z₂) := by rw [ha.mul_self_eq_one z₂, mul_one]
    _ = (a z₁ * a z₂) * a z₂ := by ring
    _ = a z₂ := by rw [hprod, one_mul]

private lemma exists_normalized_complex_rep_core
    {f g : X → ℂ} (hf1 : f 0 = 1) (hg1 : g 0 = 1)
    (hf0 : ∀ x : X, f x ≠ 0) (hg0 : ∀ x : X, g x ≠ 0)
    (hfH : IsHermitianFun f) (hgH : IsHermitianFun g)
    (hfg : IsKacBernsteinPair f g) :
    ∃ (α β a b : X → ℂ) (P r : X → ℝ),
      IsUnitCircleChar α ∧ IsUnitCircleChar β ∧
      IsSignValued a ∧ IsSignValued b ∧
      IsHermitianFun a ∧ IsHermitianFun b ∧
      (∀ x ∈ nsmulSubgroup X 2, a x = 1) ∧
      (∀ x ∈ nsmulSubgroup X 2, b x = 1) ∧
      IsKacBernsteinPair a b ∧
      IsCosetConst (nsmulSubgroup X 4) a ∧
      IsCosetConst (nsmulSubgroup X 4) b ∧
      IsParallelogramLaw P ∧
      IsCosetConst (nsmulSubgroup X 2) r ∧
      (∀ x : X, f x = α x * a x * Complex.exp (P x + r x)) ∧
      ∀ x : X, g x = β x * b x * Complex.exp (P x - r x) := by
  obtain ⟨P, r, hP, hr, hfnorm, hgnorm⟩ :=
    exists_exp_rep_of_pos_even_isKacBernsteinPair
      (fun x ↦ norm_pos_iff.mpr (hf0 x)) (fun x ↦ norm_pos_iff.mpr (hg0 x))
      hfH.norm_neg hgH.norm_neg hfg.norm
  let p : X → ℂ := fun x ↦ f x / (‖f x‖ : ℂ)
  let q : X → ℂ := fun x ↦ g x / (‖g x‖ : ℂ)
  have hp0 : p 0 = 1 := by simp [p, hf1]
  have hq0 : q 0 = 1 := by simp [q, hg1]
  have hp_norm : ∀ x : X, ‖p x‖ = 1 := fun x ↦ by
    dsimp only [p]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      div_self (norm_ne_zero_iff.mpr (hf0 x))]
  have hq_norm : ∀ x : X, ‖q x‖ = 1 := fun x ↦ by
    dsimp only [q]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      div_self (norm_ne_zero_iff.mpr (hg0 x))]
  have hpH : IsHermitianFun p := hfH.div (isHermitianFun_ofReal_of_even hfH.norm_neg)
  have hqH : IsHermitianFun q := hgH.div (isHermitianFun_ofReal_of_even hgH.norm_neg)
  have hpq : IsKacBernsteinPair p q := hfg.div hfg.norm.ofReal
  obtain ⟨α, hα, hα_eq⟩ := exists_isUnitCircleChar_eq_on_subgroup (nsmulSubgroup X 2)
    (fun u v hu hv ↦ unit_norm_kacBernstein_mul_on_nsmulSubgroup_two hq0 hq_norm hqH hpq hu hv)
    (fun u _ ↦ hp_norm u)
  obtain ⟨β, hβ, hβ_eq⟩ := exists_isUnitCircleChar_eq_on_subgroup (nsmulSubgroup X 2)
    (fun u v hu hv ↦
      unit_norm_kacBernstein_mul_on_nsmulSubgroup_two hp0 hp_norm hpH hpq.symm hu hv)
    (fun u _ ↦ hq_norm u)
  let a : X → ℂ := fun x ↦ p x / α x
  let b : X → ℂ := fun x ↦ q x / β x
  have haH : IsHermitianFun a := hpH.div hα.isHermitianFun
  have hbH : IsHermitianFun b := hqH.div hβ.isHermitianFun
  have ha2 : ∀ x ∈ nsmulSubgroup X 2, a x = 1 := fun x hx ↦ by
    dsimp only [a]; rw [hα_eq x hx]
    exact div_self (by intro h0; have := hp_norm x; simp [h0] at this)
  have hb2 : ∀ x ∈ nsmulSubgroup X 2, b x = 1 := fun x hx ↦ by
    dsimp only [b]; rw [hβ_eq x hx]
    exact div_self (by intro h0; have := hq_norm x; simp [h0] at this)
  have ha_sign : IsSignValued a := isSignValued_iff_sq_eq_one.mpr fun x ↦ by
    dsimp only [a]
    rw [div_pow, ← unit_norm_kacBernstein_two_nsmul hq0 hq_norm hqH hpq x, ← hα.map_two_nsmul x]
    exact ha2 (2 • x) (nsmul_mem_nsmulSubgroup 2 x)
  have hb_sign : IsSignValued b := isSignValued_iff_sq_eq_one.mpr fun x ↦ by
    dsimp only [b]
    rw [div_pow, ← unit_norm_kacBernstein_two_nsmul hp0 hp_norm hpH hpq.symm x,
      ← hβ.map_two_nsmul x]
    exact hb2 (2 • x) (nsmul_mem_nsmulSubgroup 2 x)
  have hab : IsKacBernsteinPair a b := hpq.div (hα.isKacBernsteinPair hβ)
  have ha_const4 : IsCosetConst (nsmulSubgroup X 4) a :=
    signValued_kacBernstein_cosetConst_four ha_sign hb_sign hbH ha2 hb2 hab
  have hb_const4 : IsCosetConst (nsmulSubgroup X 4) b :=
    signValued_kacBernstein_cosetConst_four hb_sign ha_sign haH hb2 ha2 hab.symm
  refine ⟨α, β, a, b, P, r, hα, hβ, ha_sign, hb_sign, haH, hbH, ha2, hb2, hab,
    ha_const4, hb_const4, hP, hr, ?_, ?_⟩
  · intro x
    have hfn_ne : (‖f x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hf0 x))
    calc f x = p x * (‖f x‖ : ℂ) := by dsimp only [p]; rw [div_mul_cancel₀ _ hfn_ne]
      _ = (α x * a x) * (‖f x‖ : ℂ) := by
          dsimp only [a]; rw [mul_div_cancel₀ _ (hα.ne_zero x)]
      _ = α x * a x * Complex.exp (P x + r x) := by
          rw [hfnorm x, Complex.ofReal_exp, Complex.ofReal_add]
  · intro x
    have hgn_ne : (‖g x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hg0 x))
    calc g x = q x * (‖g x‖ : ℂ) := by dsimp only [q]; rw [div_mul_cancel₀ _ hgn_ne]
      _ = (β x * b x) * (‖g x‖ : ℂ) := by
          dsimp only [b]; rw [mul_div_cancel₀ _ (hβ.ne_zero x)]
      _ = β x * b x * Complex.exp (P x - r x) := by
          rw [hgnorm x, Complex.ofReal_exp, Complex.ofReal_sub]

private lemma unnormalize_zero_value {f g : X → ℂ} (hf0 : f 0 ≠ 0) (hg0 : g 0 ≠ 0)
    (hfH : IsHermitianFun f) (hgH : IsHermitianFun g) (hfg : IsKacBernsteinPair f g) :
    ∃ (s : ℂ) (c : ℝ), (s = 1 ∨ s = -1) ∧
      f 0 = s * Complex.exp c ∧ g 0 = s * Complex.exp (-c) := by
  have h01 : f 0 * g 0 = 1 := hfg.apply_zero_mul_eq_one_of_ne_zero hf0 hg0
  have hf_re : ((f 0).re : ℂ) = f 0 := hfH.coe_re_zero
  have hg_re : ((g 0).re : ℂ) = g 0 := hgH.coe_re_zero
  set c₀ : ℝ := (f 0).re
  set d₀ : ℝ := (g 0).re
  have hre_prod : c₀ * d₀ = 1 := by
    have h := congrArg Complex.re h01
    rw [← hf_re, ← hg_re] at h
    simpa [c₀, d₀] using h
  have hc_ne : c₀ ≠ 0 := left_ne_zero_of_mul_eq_one hre_prod
  rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
  · have hpos : 0 < -c₀ := neg_pos.mpr hc_neg
    refine ⟨-1, Real.log (-c₀), Or.inr rfl, ?_, ?_⟩
    · have h1 : c₀ = -Real.exp (Real.log (-c₀)) := by rw [Real.exp_log hpos, neg_neg]
      rw [← hf_re, neg_one_mul, ← Complex.ofReal_exp, ← Complex.ofReal_neg, ← h1]
    · have hd_real : d₀ = -Real.exp (-Real.log (-c₀)) := by
        rw [← inv_eq_of_mul_eq_one_right hre_prod, Real.exp_neg, Real.exp_log hpos,
          inv_neg, neg_neg]
      rw [← hg_re, hd_real, Complex.ofReal_neg, Complex.ofReal_exp,
        Complex.ofReal_neg, neg_one_mul]
  · refine ⟨1, Real.log c₀, Or.inl rfl, ?_, ?_⟩
    · rw [← hf_re, ← Complex.ofReal_exp, Real.exp_log hc_pos, one_mul]
    · have hd_real : d₀ = Real.exp (-Real.log c₀) := by
        rw [← inv_eq_of_mul_eq_one_right hre_prod, Real.exp_neg, Real.exp_log hc_pos]
      rw [← hg_re, hd_real, Complex.ofReal_exp, Complex.ofReal_neg, one_mul]

/-! ### 2. Theorem 3.1 (``), Remark 3.2 (``), and Corollary 3.1 -/

/-- **Theorem 3.1 (``, ``)**: on an arbitrary additive commutative group `X`,
every pair of nowhere-vanishing Hermitian functions `f, g : X → ℂ` satisfying the Kac--Bernstein
functional equation admits the representation `f x = α x * a x * Complex.exp (P x + r x)` and
`g x = β x * b x * Complex.exp (P x - r x)`, where `α, β` are unit-circle characters, `a, b` are
`± 1`-valued and constant on cosets of `X^{(4)}`, `P` satisfies the parallelogram law, and `r` is
constant on cosets of `X^{(2)}`. -/
theorem exists_complex_rep_of_ne_zero_hermitian_isKacBernsteinPair
    {f g : X → ℂ} (hf0 : ∀ x : X, f x ≠ 0) (hg0 : ∀ x : X, g x ≠ 0)
    (hfH : IsHermitianFun f) (hgH : IsHermitianFun g)
    (hfg : IsKacBernsteinPair f g) :
    ∃ (α β a b : X → ℂ) (P r : X → ℝ),
      IsUnitCircleChar α ∧ IsUnitCircleChar β ∧
      IsSignValued a ∧ IsSignValued b ∧
      IsCosetConst (nsmulSubgroup X 4) a ∧
      IsCosetConst (nsmulSubgroup X 4) b ∧
      IsParallelogramLaw P ∧
      IsCosetConst (nsmulSubgroup X 2) r ∧
      (∀ x : X, f x = α x * a x * Complex.exp (P x + r x)) ∧
      ∀ x : X, g x = β x * b x * Complex.exp (P x - r x) := by
  let f₀ : X → ℂ := fun x ↦ f x / f 0
  let g₀ : X → ℂ := fun x ↦ g x / g 0
  obtain ⟨α, β, a, b, P, r, hα, hβ, ha, hb, _, _, _, _, _, ha4, hb4, hP, hr, hf₀_eq, hg₀_eq⟩ :=
    exists_normalized_complex_rep_core (X := X)
      (div_self (hf0 0)) (div_self (hg0 0))
      (fun x ↦ div_ne_zero (hf0 x) (hf0 0)) (fun x ↦ div_ne_zero (hg0 x) (hg0 0))
      hfH.div_apply_zero hgH.div_apply_zero (hfg.div_apply_zero (hf0 0) (hg0 0))
  obtain ⟨s, c, hs, hf_0_exp, hg_0_exp⟩ :=
    unnormalize_zero_value (hf0 0) (hg0 0) hfH hgH hfg
  let r' : X → ℝ := fun x ↦ r x + c
  have hr' : IsCosetConst (nsmulSubgroup X 2) r' :=
    hr.add (isCosetConst_const (nsmulSubgroup X 2) c)
  have hs_sign : IsSignValued (fun _ : X ↦ s) := fun _ ↦ hs
  have hs_const4 : IsCosetConst (nsmulSubgroup X 4) (fun _ : X ↦ s) :=
    isCosetConst_const (nsmulSubgroup X 4) s
  refine ⟨α, β, fun x ↦ s * a x, fun x ↦ s * b x, P, r', hα, hβ,
    hs_sign.mul ha, hs_sign.mul hb, hs_const4.mul ha4, hs_const4.mul hb4, hP, hr', ?_, ?_⟩
  · intro x
    calc f x = f 0 * f₀ x := (mul_div_cancel₀ (f x) (hf0 0)).symm
      _ = α x * (s * a x) * (Complex.exp (P x + r x) * Complex.exp c) := by
          dsimp only [f₀]; rw [hf₀_eq x, hf_0_exp]; ring
      _ = α x * (s * a x) * Complex.exp (P x + r' x) := by
          rw [← Complex.exp_add]; dsimp only [r']; push_cast; ring_nf
  · intro x
    calc g x = g 0 * g₀ x := (mul_div_cancel₀ (g x) (hg0 0)).symm
      _ = β x * (s * b x) * (Complex.exp (P x - r x) * Complex.exp (-c)) := by
          dsimp only [g₀]; rw [hg₀_eq x, hg_0_exp]; ring
      _ = β x * (s * b x) * Complex.exp (P x - r' x) := by
          rw [← Complex.exp_add]; dsimp only [r']; push_cast; ring_nf

/-- **Remark 3.2 (``, index-`2` case)**: if `X ⧸ nsmulSubgroup X 2 ≃+ ZMod 2`, then
every sign-valued function `a : X → ℂ` taking the value `1` on `nsmulSubgroup X 2` and constant
on cosets of `nsmulSubgroup X 2` is a unit-circle character on `X`. -/
theorem isUnitCircleChar_of_quotient_nsmulSubgroup_two_equiv_zmod_two
    (e : (X ⧸ nsmulSubgroup X 2) ≃+ ZMod 2) {a : X → ℂ}
    (ha : IsSignValued a) (ha_one : ∀ x ∈ nsmulSubgroup X 2, a x = 1)
    (ha_const : IsCosetConst (nsmulSubgroup X 2) a) :
    IsUnitCircleChar a := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ha.norm_eq_one x⟩
  let q : X → ZMod 2 := fun z ↦ e (QuotientAddGroup.mk z)
  have hq_add : ∀ u v : X, q (u + v) = q u + q v := fun u v ↦ by
    dsimp only [q]; rw [QuotientAddGroup.mk_add, e.map_add]
  have hq_zero_iff : ∀ z : X, q z = 0 ↔ z ∈ nsmulSubgroup X 2 := fun z ↦ by
    dsimp only [q]
    rw [AddEquiv.map_eq_zero_iff, QuotientAddGroup.eq_zero_iff]
  have hzmod : ∀ c : ZMod 2, c = 0 ∨ c = 1 := fun c ↦ by
    fin_cases c <;> [exact Or.inl rfl; exact Or.inr rfl]
  rcases hzmod (q x) with hqx | hqx <;> rcases hzmod (q y) with hqy | hqy
  · have hx2 : x ∈ nsmulSubgroup X 2 := (hq_zero_iff x).mp hqx
    have hy2 : y ∈ nsmulSubgroup X 2 := (hq_zero_iff y).mp hqy
    rw [ha_one (x + y) ((nsmulSubgroup X 2).add_mem hx2 hy2), ha_one x hx2, ha_one y hy2, mul_one]
  · have hx2 : x ∈ nsmulSubgroup X 2 := (hq_zero_iff x).mp hqx
    rw [ha_const.apply_add_left_of_mem hx2 y, ha_one x hx2, one_mul]
  · have hy2 : y ∈ nsmulSubgroup X 2 := (hq_zero_iff y).mp hqy
    rw [ha_const.apply_add_of_mem x hy2, ha_one y hy2, mul_one]
  · have hxy0 : q (x + y) = 0 := by rw [hq_add, hqx, hqy]; decide
    have hxy2 : x + y ∈ nsmulSubgroup X 2 := (hq_zero_iff (x + y)).mp hxy0
    have hdiff0 : q (x - y) = 0 := by
      have hqneg : q (-y) = -q y := by
        dsimp only [q]; rw [QuotientAddGroup.mk_neg, e.map_neg]
      rw [sub_eq_add_neg, hq_add, hqx, hqneg, hqy]; decide
    have hdiff2 : x - y ∈ nsmulSubgroup X 2 := (hq_zero_iff (x - y)).mp hdiff0
    rw [ha_one (x + y) hxy2, ha_const.eq_of_sub_mem hdiff2, ha.mul_self_eq_one]

private lemma cosetConst_two_of_quotient_zmod_two_signValued_kb
    (e : (X ⧸ nsmulSubgroup X 2) ≃+ ZMod 2) {a b : X → ℂ}
    (ha : IsSignValued a) (hb : IsSignValued b) (hbH : IsHermitianFun b)
    (ha2 : ∀ x ∈ nsmulSubgroup X 2, a x = 1) (hb2 : ∀ x ∈ nsmulSubgroup X 2, b x = 1)
    (hab : IsKacBernsteinPair a b) :
    IsCosetConst (nsmulSubgroup X 2) a := by
  obtain ⟨heq26, hcoset_rel, h27⟩ := signValued_kacBernstein_coset_eq_rel ha hb hbH ha2 hb2 hab
  let q : X → ZMod 2 := fun z ↦ e (QuotientAddGroup.mk z)
  have hq_add : ∀ u v : X, q (u + v) = q u + q v := fun u v ↦ by
    dsimp only [q]; rw [QuotientAddGroup.mk_add, e.map_add]
  have hq_zero_iff : ∀ z : X, q z = 0 ↔ z ∈ nsmulSubgroup X 2 := fun z ↦ by
    dsimp only [q]; rw [AddEquiv.map_eq_zero_iff, QuotientAddGroup.eq_zero_iff]
  have hzmod : ∀ c : ZMod 2, c = 0 ∨ c = 1 := fun c ↦ by
    fin_cases c <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hall : ∀ x y : X, a (x + y) * a (x - y) = 1 := by
    intro x y
    rcases hzmod (q y) with hqy | hqy
    · have hy2 : y ∈ nsmulSubgroup X 2 := (hq_zero_iff y).mp hqy
      rcases hzmod (q x) with hqx | hqx
      · have hx2 : x ∈ nsmulSubgroup X 2 := (hq_zero_iff x).mp hqx
        simpa using h27 0 x y hx2 hy2
      · simpa using h27 x 0 y (nsmulSubgroup X 2).zero_mem hy2
    · rcases hzmod (q x) with hqx | hqx
      · have hx2 : x ∈ nsmulSubgroup X 2 := (hq_zero_iff x).mp hqx
        have h26 := heq26 x y
        rw [ha2 x hx2, hb2 x hx2, one_mul, mul_one] at h26
        have hdiff_u : x - y = y + (x - 2 • y) := by rw [two_nsmul]; abel
        have hu2 : x - 2 • y ∈ nsmulSubgroup X 2 :=
          (nsmulSubgroup X 2).sub_mem hx2 (nsmul_mem_nsmulSubgroup 2 y)
        have hb_diff : b (x - y) = a y * b y * a (x - y) := by
          rw [hdiff_u, hcoset_rel y (x - 2 • y) hu2]
        rw [hb_diff] at h26
        have hy_sq : (a y * b y) * (a y * b y) = 1 := by
          calc (a y * b y) * (a y * b y)
              = (a y * a y) * (b y * b y) := by ring
            _ = 1 := by rw [ha.mul_self_eq_one, hb.mul_self_eq_one, mul_one]
        calc a (x + y) * a (x - y)
            = ((a y * b y) * (a y * b y)) * (a (x + y) * a (x - y)) := by rw [hy_sq, one_mul]
          _ = (a y * b y) * (a (x + y) * (a y * b y * a (x - y))) := by ring
          _ = (a y * b y) * (a y * b y) := by rw [h26]
          _ = 1 := hy_sq
      · have hsum0 : q (x + y) = 0 := by rw [hq_add, hqx, hqy]; decide
        have hdiff0 : q (x - y) = 0 := by
          have hqneg : q (-y) = -q y := by
            dsimp only [q]; rw [QuotientAddGroup.mk_neg, e.map_neg]
          rw [sub_eq_add_neg, hq_add, hqx, hqneg, hqy]; decide
        rw [ha2 (x + y) ((hq_zero_iff (x + y)).mp hsum0),
          ha2 (x - y) ((hq_zero_iff (x - y)).mp hdiff0), mul_one]
  rw [isCosetConst_iff]
  intro z₁ z₂ hz
  obtain ⟨w, hw⟩ := mem_nsmulSubgroup_iff.mp hz
  have h2w : w + w = z₁ - z₂ := by simpa [two_nsmul] using hw
  have hz1 : z₁ = (z₂ + w) + w := by
    calc z₁ = (z₁ - z₂) + z₂ := by abel
      _ = (w + w) + z₂ := by rw [← h2w]
      _ = z₂ + w + w := by abel
  have hz2 : z₂ = (z₂ + w) - w := by abel
  have hprod := hall (z₂ + w) w
  rw [← hz1, ← hz2] at hprod
  calc a z₁ = a z₁ * (a z₂ * a z₂) := by rw [ha.mul_self_eq_one z₂, mul_one]
    _ = (a z₁ * a z₂) * a z₂ := by ring
    _ = a z₂ := by rw [hprod, one_mul]

/-- **Remark 3.2 (``, index-`2` representation)**: when `X ⧸ nsmulSubgroup X 2 ≃+ ZMod 2`,
the sign factors in Theorem 3.1 become unit-circle characters, yielding
`f x = s₁ * α x * Complex.exp (P x + r x)` and `g x = s₂ * β x * Complex.exp (P x - r x)` with
`s₁, s₂ ∈ {1, -1}`. -/
theorem exists_complex_rep_of_quotient_nsmulSubgroup_two_equiv_zmod_two
    (e : (X ⧸ nsmulSubgroup X 2) ≃+ ZMod 2)
    {f g : X → ℂ} (hf0 : ∀ x : X, f x ≠ 0) (hg0 : ∀ x : X, g x ≠ 0)
    (hfH : IsHermitianFun f) (hgH : IsHermitianFun g)
    (hfg : IsKacBernsteinPair f g) :
    ∃ (s₁ s₂ : ℂ) (α β : X → ℂ) (P r : X → ℝ),
      (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
      IsUnitCircleChar α ∧ IsUnitCircleChar β ∧
      IsParallelogramLaw P ∧
      IsCosetConst (nsmulSubgroup X 2) r ∧
      (∀ x : X, f x = s₁ * α x * Complex.exp (P x + r x)) ∧
      ∀ x : X, g x = s₂ * β x * Complex.exp (P x - r x) := by
  let f₀ : X → ℂ := fun x ↦ f x / f 0
  let g₀ : X → ℂ := fun x ↦ g x / g 0
  obtain ⟨α₀, β₀, a, b, P, r, hα₀, hβ₀, ha, hb, haH, hbH, ha2, hb2, hab, _, _, hP, hr, hf₀_eq,
      hg₀_eq⟩ :=
    exists_normalized_complex_rep_core (X := X)
      (div_self (hf0 0)) (div_self (hg0 0))
      (fun x ↦ div_ne_zero (hf0 x) (hf0 0)) (fun x ↦ div_ne_zero (hg0 x) (hg0 0))
      hfH.div_apply_zero hgH.div_apply_zero (hfg.div_apply_zero (hf0 0) (hg0 0))
  have ha_const2 : IsCosetConst (nsmulSubgroup X 2) a :=
    cosetConst_two_of_quotient_zmod_two_signValued_kb e ha hb hbH ha2 hb2 hab
  have hb_const2 : IsCosetConst (nsmulSubgroup X 2) b :=
    cosetConst_two_of_quotient_zmod_two_signValued_kb e hb ha haH hb2 ha2 hab.symm
  have ha_char : IsUnitCircleChar a :=
    isUnitCircleChar_of_quotient_nsmulSubgroup_two_equiv_zmod_two e ha ha2 ha_const2
  have hb_char : IsUnitCircleChar b :=
    isUnitCircleChar_of_quotient_nsmulSubgroup_two_equiv_zmod_two e hb hb2 hb_const2
  obtain ⟨s, c, hs, hf_0_exp, hg_0_exp⟩ :=
    unnormalize_zero_value (hf0 0) (hg0 0) hfH hgH hfg
  let r' : X → ℝ := fun x ↦ r x + c
  have hr' : IsCosetConst (nsmulSubgroup X 2) r' :=
    hr.add (isCosetConst_const (nsmulSubgroup X 2) c)
  refine ⟨s, s, fun x ↦ α₀ x * a x, fun x ↦ β₀ x * b x, P, r', hs, hs,
    hα₀.mul ha_char, hβ₀.mul hb_char, hP, hr', ?_, ?_⟩
  · intro x
    calc f x = f 0 * f₀ x := (mul_div_cancel₀ (f x) (hf0 0)).symm
      _ = s * (α₀ x * a x) * (Complex.exp (P x + r x) * Complex.exp c) := by
          dsimp only [f₀]; rw [hf₀_eq x, hf_0_exp]; ring
      _ = s * (α₀ x * a x) * Complex.exp (P x + r' x) := by
          rw [← Complex.exp_add]; dsimp only [r']; push_cast; ring_nf
  · intro x
    calc g x = g 0 * g₀ x := (mul_div_cancel₀ (g x) (hg0 0)).symm
      _ = s * (β₀ x * b x) * (Complex.exp (P x - r x) * Complex.exp (-c)) := by
          dsimp only [g₀]; rw [hg₀_eq x, hg_0_exp]; ring
      _ = s * (β₀ x * b x) * Complex.exp (P x - r' x) := by
          rw [← Complex.exp_add]; dsimp only [r']; push_cast; ring_nf

/-- **Remark 3.2 (``, `2`-divisible case)**: when `nsmulSubgroup X 2 = ⊤`, every
pair of nowhere-vanishing Hermitian solutions of the Kac--Bernstein equation admits the
representation `f x = s₁ * α x * Complex.exp (P x + r)` and
`g x = s₂ * β x * Complex.exp (P x - r)` with `s₁, s₂ ∈ {1, -1}` and a real constant `r`. -/
theorem exists_complex_rep_of_two_divisible_ne_zero_hermitian_kb
    (hX : nsmulSubgroup X 2 = ⊤) {f g : X → ℂ}
    (hf0 : ∀ x : X, f x ≠ 0) (hg0 : ∀ x : X, g x ≠ 0)
    (hfH : IsHermitianFun f) (hgH : IsHermitianFun g)
    (hfg : IsKacBernsteinPair f g) :
    ∃ (s₁ s₂ : ℂ) (α β : X → ℂ) (P : X → ℝ) (r : ℝ),
      (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
      IsUnitCircleChar α ∧ IsUnitCircleChar β ∧
      IsParallelogramLaw P ∧
      (∀ x : X, f x = s₁ * α x * Complex.exp (P x + r)) ∧
      ∀ x : X, g x = s₂ * β x * Complex.exp (P x - r) := by
  obtain ⟨α, β, aFun, bFun, P, rFun, hα, hβ, ha, hb, ha4, hb4, hP, hr, hf_eq, hg_eq⟩ :=
    exists_complex_rep_of_ne_zero_hermitian_isKacBernsteinPair hf0 hg0 hfH hgH hfg
  have hX4 : nsmulSubgroup X 4 = ⊤ := nsmulSubgroup_four_eq_top_of_two hX
  rw [hX4] at ha4 hb4
  rw [hX] at hr
  obtain ⟨s₁, hs₁_const⟩ := isCosetConst_top_iff_exists_const.mp ha4
  obtain ⟨s₂, hs₂_const⟩ := isCosetConst_top_iff_exists_const.mp hb4
  obtain ⟨r, hr_const⟩ := isCosetConst_top_iff_exists_const.mp hr
  have hs₁ : s₁ = 1 ∨ s₁ = -1 := by simpa [hs₁_const 0] using ha 0
  have hs₂ : s₂ = 1 ∨ s₂ = -1 := by simpa [hs₂_const 0] using hb 0
  refine ⟨s₁, s₂, α, β, P, r, hs₁, hs₂, hα, hβ, hP, ?_, ?_⟩
  · intro x
    rw [hf_eq x, hs₁_const x, hr_const x]
    ring
  · intro x
    rw [hg_eq x, hs₂_const x, hr_const x]
    ring

/-- **Corollary 3.1 (``, ``)**: every nowhere-vanishing Hermitian function
`f : X → ℂ` satisfying the symmetric Kac--Bernstein equation `IsSymmetricKacBernstein f` admits
the representation `f x = α x * a x * Complex.exp (P x)`, where `α` is a unit-circle character,
`a` is `± 1`-valued and constant on cosets of `X^{(2)}`, and `P` satisfies the parallelogram law. -/
theorem exists_complex_rep_of_ne_zero_hermitian_isSymmetricKacBernstein
    {f : X → ℂ} (hf0 : ∀ x : X, f x ≠ 0) (hfH : IsHermitianFun f)
    (hf_eq : IsSymmetricKacBernstein f) :
    ∃ (α a : X → ℂ) (P : X → ℝ),
      IsUnitCircleChar α ∧ IsSignValued a ∧
      IsCosetConst (nsmulSubgroup X 2) a ∧
      IsParallelogramLaw P ∧
      ∀ x : X, f x = α x * a x * Complex.exp (P x) := by
  have hff : IsKacBernsteinPair f f := isSymmetricKacBernstein_iff_isKacBernsteinPair.mp hf_eq
  have h01 : f 0 * f 0 = 1 := hff.apply_zero_mul_eq_one_of_ne_zero (hf0 0) (hf0 0)
  have hf0_sign : f 0 = 1 ∨ f 0 = -1 := sq_eq_one_iff.mp (by simpa [sq] using h01)
  let f₀ : X → ℂ := fun x ↦ f x / f 0
  have hf₀1 : f₀ 0 = 1 := div_self (hf0 0)
  have hf₀0 : ∀ x : X, f₀ x ≠ 0 := fun x ↦ div_ne_zero (hf0 x) (hf0 0)
  have hf₀H : IsHermitianFun f₀ := hfH.div_apply_zero
  have hf₀_kb : IsKacBernsteinPair f₀ f₀ := hff.div_apply_zero (hf0 0) (hf0 0)
  obtain ⟨P, r, hP, _, hfnorm, hgnorm⟩ :=
    exists_exp_rep_of_pos_even_isKacBernsteinPair
      (fun x ↦ norm_pos_iff.mpr (hf₀0 x)) (fun x ↦ norm_pos_iff.mpr (hf₀0 x))
      hf₀H.norm_neg hf₀H.norm_neg hf₀_kb.norm
  have hr0 : ∀ x : X, r x = 0 := fun x ↦ by
    have h1 := Real.exp_injective ((hfnorm x).symm.trans (hgnorm x))
    linarith
  let p : X → ℂ := fun x ↦ f₀ x / (‖f₀ x‖ : ℂ)
  have hp0 : p 0 = 1 := by simp [p, hf₀1]
  have hp_norm : ∀ x : X, ‖p x‖ = 1 := fun x ↦ by
    dsimp only [p]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      div_self (norm_ne_zero_iff.mpr (hf₀0 x))]
  have hpH : IsHermitianFun p := hf₀H.div (isHermitianFun_ofReal_of_even hf₀H.norm_neg)
  have hp_kb : IsKacBernsteinPair p p := hf₀_kb.div hf₀_kb.norm.ofReal
  obtain ⟨α, hα, hα_eq⟩ := exists_isUnitCircleChar_eq_on_subgroup (nsmulSubgroup X 2)
    (fun u v hu hv ↦ unit_norm_kacBernstein_mul_on_nsmulSubgroup_two hp0 hp_norm hpH hp_kb hu hv)
    (fun u _ ↦ hp_norm u)
  let a₀ : X → ℂ := fun x ↦ p x / α x
  have ha₀2 : ∀ x ∈ nsmulSubgroup X 2, a₀ x = 1 := fun x hx ↦ by
    dsimp only [a₀]; rw [hα_eq x hx]
    exact div_self (by intro h0; have := hp_norm x; simp [h0] at this)
  have ha₀_sign : IsSignValued a₀ := isSignValued_iff_sq_eq_one.mpr fun x ↦ by
    dsimp only [a₀]
    rw [div_pow, ← unit_norm_kacBernstein_two_nsmul hp0 hp_norm hpH hp_kb x, ← hα.map_two_nsmul x]
    exact ha₀2 (2 • x) (nsmul_mem_nsmulSubgroup 2 x)
  have ha₀_kb : IsKacBernsteinPair a₀ a₀ := hp_kb.div (hα.isKacBernsteinPair hα)
  have ha₀_const2 : IsCosetConst (nsmulSubgroup X 2) a₀ := by
    have ha₀H : IsHermitianFun a₀ := hpH.div hα.isHermitianFun
    have hall : ∀ x y : X, a₀ (x + y) * a₀ (x - y) = 1 := by
      intro x y
      have h := isKacBernsteinPair_iff.mp ha₀_kb x y
      rw [ha₀H.apply_neg y, ha₀_sign.star_eq_self y] at h
      calc a₀ (x + y) * a₀ (x - y)
          = (a₀ x * a₀ x) * (a₀ y * a₀ y) := by rw [h]; ring
        _ = 1 := by rw [ha₀_sign.mul_self_eq_one, ha₀_sign.mul_self_eq_one, mul_one]
    rw [isCosetConst_iff]
    intro z₁ z₂ hz
    rw [mem_nsmulSubgroup_iff] at hz
    obtain ⟨w, hw⟩ := hz
    have h2w : w + w = z₁ - z₂ := by simpa [two_nsmul] using hw
    have hz1 : z₁ = (z₂ + w) + w := by
      calc z₁ = (z₁ - z₂) + z₂ := by abel
        _ = (w + w) + z₂ := by rw [← h2w]
        _ = (z₂ + w) + w := by abel
    have hz2 : z₂ = (z₂ + w) - w := by abel
    have hprod := hall (z₂ + w) w
    rw [← hz1, ← hz2] at hprod
    calc a₀ z₁ = a₀ z₁ * (a₀ z₂ * a₀ z₂) := by rw [ha₀_sign.mul_self_eq_one z₂, mul_one]
      _ = (a₀ z₁ * a₀ z₂) * a₀ z₂ := by ring
      _ = a₀ z₂ := by rw [hprod, one_mul]
  have hs₀_sign : IsSignValued (fun _ : X ↦ f 0) := fun _ ↦ hf0_sign
  have hs₀_const2 : IsCosetConst (nsmulSubgroup X 2) (fun _ : X ↦ f 0) :=
    isCosetConst_const (nsmulSubgroup X 2) (f 0)
  refine ⟨α, fun x ↦ f 0 * a₀ x, P, hα, hs₀_sign.mul ha₀_sign, hs₀_const2.mul ha₀_const2, hP, ?_⟩
  intro x
  have hfn_ne : (‖f₀ x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hf₀0 x))
  calc f x = f 0 * f₀ x := (mul_div_cancel₀ (f x) (hf0 0)).symm
    _ = f 0 * (p x * (‖f₀ x‖ : ℂ)) := by dsimp only [p]; rw [div_mul_cancel₀ _ hfn_ne]
    _ = f 0 * ((α x * a₀ x) * (‖f₀ x‖ : ℂ)) := by
        dsimp only [a₀]; rw [mul_div_cancel₀ _ (hα.ne_zero x)]
    _ = α x * (f 0 * a₀ x) * Complex.exp (P x) := by
        rw [hfnorm x, hr0 x, add_zero, Complex.ofReal_exp]; ring

/-- Full characterization of nowhere-vanishing Hermitian solutions of the symmetric Kac--Bernstein
equation (`` together with ``). -/
theorem ne_zero_and_hermitian_and_isSymmetricKacBernstein_iff {f : X → ℂ} :
    ((∀ x : X, f x ≠ 0) ∧ IsHermitianFun f ∧ IsSymmetricKacBernstein f) ↔
      ∃ (α a : X → ℂ) (P : X → ℝ),
        IsUnitCircleChar α ∧ IsSignValued a ∧
        IsCosetConst (nsmulSubgroup X 2) a ∧
        IsParallelogramLaw P ∧
        ∀ x : X, f x = α x * a x * Complex.exp (P x) := by
  refine ⟨fun ⟨hf0, hfH, hfeq⟩ ↦
    exists_complex_rep_of_ne_zero_hermitian_isSymmetricKacBernstein hf0 hfH hfeq, ?_⟩
  rintro ⟨α, a, P, hα, ha, ha2, hP, hf⟩
  have h := isSymmetricKacBernstein_of_unitCircleChar_signValued_cosetConst_two hα ha ha2 hP
  rw [show f = fun x ↦ α x * a x * Complex.exp (P x) from funext hf]
  exact h

/-! ### 3. Theorem 3.2 (``, ``) -/

private lemma apply_zero_mul_eq_one_of_nsmulSubgroup_two_eq_top
    (hX : nsmulSubgroup X 2 = ⊤) {f g : X → ℂ}
    (hf_ne : ∃ x : X, f x ≠ 0) (hg_ne : ∃ x : X, g x ≠ 0)
    (hfH : IsHermitianFun f) (hgH : IsHermitianFun g)
    (hfg : IsKacBernsteinPair f g) :
    f 0 * g 0 = 1 := by
  have hsame : ∀ {F G : X → ℂ}, F 0 = 0 → IsHermitianFun F → IsKacBernsteinPair F G →
      ∀ u v : X, F u * G v = 0 := by
    intro F G hF0 hFH hFG u v
    have hself : ∀ x : X, F x * G x = 0 := by
      intro x
      have hx := isKacBernsteinPair_iff.mp hFG x (-x)
      rw [add_neg_cancel, hF0, zero_mul, neg_neg] at hx
      have hnorm : ((‖F x‖ ^ 2 : ℝ) : ℂ) * (G x * G x) = 0 := by
        calc ((‖F x‖ ^ 2 : ℝ) : ℂ) * (G x * G x)
            = (F x * F (-x)) * (G x * G x) := by rw [hFH.mul_apply_neg_eq_norm_sq x]
          _ = F x * F (-x) * G x * G x := by ring
          _ = 0 := hx.symm
      rcases mul_eq_zero.mp hnorm with hFn | hGn
      · have hFn0 : ‖F x‖ = 0 := sq_eq_zero_iff.mp (Complex.ofReal_eq_zero.mp hFn)
        rw [norm_eq_zero.mp hFn0, zero_mul]
      · have hGx0 : G x = 0 := mul_self_eq_zero.mp hGn
        rw [hGx0, mul_zero]
    obtain ⟨a, ha⟩ := (nsmulSubgroup_eq_top_iff.mp hX) (u - v)
    have h2a : a + a = u - v := by simpa [two_nsmul] using ha
    have hsum : (v + a) + a = u := by
      calc (v + a) + a = v + (a + a) := by abel
        _ = v + (u - v) := by rw [h2a]
        _ = u := by abel
    have hdiff : (v + a) - a = v := add_sub_cancel_right v a
    have hkb := isKacBernsteinPair_iff.mp hFG (v + a) a
    rw [hsum, hdiff] at hkb
    calc F u * G v = (F (v + a) * G (v + a)) * F a * G (-a) := by rw [hkb]; ring
      _ = 0 := by rw [hself (v + a), zero_mul, zero_mul]
  rcases hfg.apply_zero_mul_eq_zero_or_one with h0 | h1
  · exfalso
    obtain ⟨u₀, hu₀⟩ := hf_ne
    obtain ⟨v₀, hv₀⟩ := hg_ne
    rcases mul_eq_zero.mp h0 with hf0 | hg0
    · exact mul_ne_zero hu₀ hv₀ (hsame hf0 hfH hfg u₀ v₀)
    · exact mul_ne_zero hv₀ hu₀ (hsame hg0 hgH hfg.symm v₀ u₀)
  · exact h1

/-- **Theorem 3.2 (``, ``)**: let `X` satisfy `X^{(2)} = X`, and let
`f, g : X → ℂ` be not-identically-zero Hermitian functions satisfying the Kac--Bernstein
functional equation. Then there exist a subgroup `G ≤ X` whose quotient `X / G` contains no
elements of order `2`, a sign `s ∈ {1, -1}`, unit-circle characters `α, β : X → ℂ`, a
parallelogram-law map `P : X → ℝ`, and `r : ℝ` such that `f x = s * α x * Complex.exp (P x + r)`
and `g x = s * β x * Complex.exp (P x - r)` for `x ∈ G`, and `f x = g x = 0` for `x ∉ G`. -/
theorem exists_piecewise_rep_of_two_divisible_hermitian_kb
    (hX : nsmulSubgroup X 2 = ⊤) {f g : X → ℂ}
    (hf_ne : ∃ x : X, f x ≠ 0) (hg_ne : ∃ x : X, g x ≠ 0)
    (hfH : IsHermitianFun f) (hgH : IsHermitianFun g)
    (hfg : IsKacBernsteinPair f g) :
    ∃ (G : AddSubgroup X) (s : ℂ) (α β : X → ℂ) (P : X → ℝ) (r : ℝ),
      (∀ q : X ⧸ G, addOrderOf q ≠ 2) ∧
      (s = 1 ∨ s = -1) ∧
      IsUnitCircleChar α ∧ IsUnitCircleChar β ∧
      IsParallelogramLaw P ∧
      (∀ x ∈ G, f x = s * α x * Complex.exp (P x + r)) ∧
      (∀ x ∉ G, f x = 0) ∧
      (∀ x ∈ G, g x = s * β x * Complex.exp (P x - r)) ∧
      ∀ x ∉ G, g x = 0 := by
  have h01 : f 0 * g 0 = 1 :=
    apply_zero_mul_eq_one_of_nsmulSubgroup_two_eq_top hX hf_ne hg_ne hfH hgH hfg
  have hf0_ne : f 0 ≠ 0 := left_ne_zero_of_mul_eq_one h01
  have hg0_ne : g 0 ≠ 0 := right_ne_zero_of_mul_eq_one h01
  let f₀ : X → ℂ := fun x ↦ f x / f 0
  let g₀ : X → ℂ := fun x ↦ g x / g 0
  have hf₀1 : f₀ 0 = 1 := div_self hf0_ne
  have hg₀1 : g₀ 0 = 1 := div_self hg0_ne
  have hf₀H : IsHermitianFun f₀ := hfH.div_apply_zero
  have hg₀H : IsHermitianFun g₀ := hgH.div_apply_zero
  have hfg₀ : IsKacBernsteinPair f₀ g₀ := hfg.div_apply_zero hf0_ne hg0_ne
  have hf₀_two : ∀ x : X, f₀ (2 • x) = f₀ x ^ 2 * ((‖g₀ x‖ ^ 2 : ℝ) : ℂ) := fun x ↦ by
    have h := isKacBernsteinPair_iff.mp hfg₀ x x
    rw [← two_nsmul, sub_self, hg₀1, mul_one] at h
    calc f₀ (2 • x) = (f₀ x * f₀ x) * (g₀ x * g₀ (-x)) := by rw [h]; ring
      _ = f₀ x ^ 2 * ((‖g₀ x‖ ^ 2 : ℝ) : ℂ) := by rw [sq, hg₀H.mul_apply_neg_eq_norm_sq x]
  have hg₀_two : ∀ x : X, g₀ (2 • x) = ((‖f₀ x‖ ^ 2 : ℝ) : ℂ) * g₀ x ^ 2 := fun x ↦ by
    have h := isKacBernsteinPair_iff.mp hfg₀ x (-x)
    rw [add_neg_cancel, hf₀1, one_mul, sub_neg_eq_add, neg_neg, ← two_nsmul] at h
    calc g₀ (2 • x) = (f₀ x * f₀ (-x)) * (g₀ x * g₀ x) := by rw [h]; ring
      _ = ((‖f₀ x‖ ^ 2 : ℝ) : ℂ) * g₀ x ^ 2 := by rw [hf₀H.mul_apply_neg_eq_norm_sq x]; ring
  have hnorm_eq : ∀ z : X, ‖f₀ z‖ = ‖g₀ z‖ := fun z ↦ by
    obtain ⟨x, rfl⟩ := (nsmulSubgroup_eq_top_iff.mp hX) z
    rw [hf₀_two x, hg₀_two x, norm_mul, norm_mul, norm_pow, norm_pow,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_pow, abs_pow, abs_norm, abs_norm]
  have hf₀_iff_g₀ : ∀ z : X, f₀ z ≠ 0 ↔ g₀ z ≠ 0 := fun z ↦ by
    rw [← norm_ne_zero_iff, hnorm_eq z, norm_ne_zero_iff]
  let G : AddSubgroup X :=
    { carrier := {x : X | f₀ x ≠ 0}
      zero_mem' := by change f₀ 0 ≠ 0; rw [hf₀1]; exact one_ne_zero
      neg_mem' := by
        intro x hx
        change f₀ (-x) ≠ 0
        rw [← norm_ne_zero_iff, hf₀H.norm_neg x, norm_ne_zero_iff]
        exact hx
      add_mem' := by
        intro x y hx hy
        change f₀ (x + y) ≠ 0
        intro hsum
        have hkb := isKacBernsteinPair_iff.mp hfg₀ x y
        rw [hsum, zero_mul] at hkb
        have hgx : g₀ x ≠ 0 := (hf₀_iff_g₀ x).mp hx
        have hgy : g₀ (-y) ≠ 0 := (hf₀_iff_g₀ (-y)).mp (by
          rw [← norm_ne_zero_iff, hf₀H.norm_neg y, norm_ne_zero_iff]; exact hy)
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero hx hy) hgx) hgy hkb.symm }
  have hno2 : ∀ x : X, 2 • x ∈ G → x ∈ G := by
    intro x hx2
    change f₀ (2 • x) ≠ 0 at hx2
    change f₀ x ≠ 0
    intro hx0
    rw [hf₀_two x, hx0, sq, zero_mul, zero_mul] at hx2
    exact hx2 rfl
  have hG_no2 : ∀ q : X ⧸ G, addOrderOf q ≠ 2 :=
    (quotient_addOrderOf_ne_two_iff_mem_of_two_nsmul_mem G).mpr hno2
  have hG_two : nsmulSubgroup G 2 = ⊤ :=
    nsmulSubgroup_two_eq_top_of_quotient_addOrderOf_ne_two hX hG_no2
  let fG : G → ℂ := fun u ↦ f₀ u
  let gG : G → ℂ := fun u ↦ g₀ u
  obtain ⟨s₁, s₂, αG, βG, PG, r₀, hs₁, hs₂, hαG, hβG, hPG, hfG_eq, hgG_eq⟩ :=
    exists_complex_rep_of_two_divisible_ne_zero_hermitian_kb
      hG_two (fun u ↦ u.2) (fun u ↦ (hf₀_iff_g₀ u).mp u.2)
      (fun u ↦ hf₀H u) (fun u ↦ hg₀H u) (fun u v ↦ hfg₀ u v)
  have hfG0 : s₁ * Complex.exp r₀ = 1 := by
    have h0 := hfG_eq 0
    change f₀ 0 = s₁ * αG 0 * Complex.exp (PG 0 + r₀) at h0
    rw [hf₀1, hαG.map_zero, hPG.apply_zero, Complex.ofReal_zero, zero_add, mul_one] at h0
    exact h0.symm
  have hgG0 : s₂ * Complex.exp (-r₀) = 1 := by
    have h0 := hgG_eq 0
    change g₀ 0 = s₂ * βG 0 * Complex.exp (PG 0 - r₀) at h0
    rw [hg₀1, hβG.map_zero, hPG.apply_zero, Complex.ofReal_zero, zero_sub, mul_one] at h0
    exact h0.symm
  have hr₀ : r₀ = 0 := by
    have hnorm := congrArg norm hfG0
    rw [norm_mul, norm_one] at hnorm
    have hs₁_norm : ‖s₁‖ = 1 := by rcases hs₁ with h | h <;> simp [h]
    rw [hs₁_norm, one_mul, Complex.norm_exp] at hnorm
    have hexp : Real.exp r₀ = Real.exp 0 := by simpa using hnorm
    exact Real.exp_injective hexp
  have hs₁_one : s₁ = 1 := by simpa [hr₀] using hfG0
  have hs₂_one : s₂ = 1 := by simpa [hr₀] using hgG0
  obtain ⟨α, hα, hα_ext⟩ := exists_isUnitCircleChar_extends G hαG.1 hαG.2
  obtain ⟨β, hβ, hβ_ext⟩ := exists_isUnitCircleChar_extends G hβG.1 hβG.2
  obtain ⟨P, hP, hP_ext⟩ := exists_isParallelogramLaw_extends G hPG
  obtain ⟨s, r, hs, hf_0_exp, hg_0_exp⟩ :=
    unnormalize_zero_value hf0_ne hg0_ne hfH hgH hfg
  refine ⟨G, s, α, β, P, r, hG_no2, hs, hα, hβ, hP, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hxu : f₀ x = α x * Complex.exp (P x) := by
      have h := hfG_eq ⟨x, hx⟩
      change f₀ x = s₁ * αG ⟨x, hx⟩ * Complex.exp (PG ⟨x, hx⟩ + r₀) at h
      rw [h, hs₁_one, one_mul, hr₀, Complex.ofReal_zero, add_zero, hα_ext ⟨x, hx⟩, hP_ext ⟨x, hx⟩]
    calc f x = f 0 * f₀ x := (mul_div_cancel₀ (f x) hf0_ne).symm
      _ = (s * Complex.exp r) * (α x * Complex.exp (P x)) := by rw [hf_0_exp, hxu]
      _ = s * α x * (Complex.exp (P x) * Complex.exp r) := by ring
      _ = s * α x * Complex.exp (P x + r) := by
          rw [← Complex.exp_add]
  · intro x hx
    have hf₀_zero : f₀ x = 0 := Classical.not_not.mp hx
    calc f x = f 0 * f₀ x := (mul_div_cancel₀ (f x) hf0_ne).symm
      _ = 0 := by rw [hf₀_zero, mul_zero]
  · intro x hx
    have hxu : g₀ x = β x * Complex.exp (P x) := by
      have h := hgG_eq ⟨x, hx⟩
      change g₀ x = s₂ * βG ⟨x, hx⟩ * Complex.exp (PG ⟨x, hx⟩ - r₀) at h
      rw [h, hs₂_one, one_mul, hr₀, Complex.ofReal_zero, sub_zero, hβ_ext ⟨x, hx⟩, hP_ext ⟨x, hx⟩]
    calc g x = g 0 * g₀ x := (mul_div_cancel₀ (g x) hg0_ne).symm
      _ = (s * Complex.exp (-r)) * (β x * Complex.exp (P x)) := by rw [hg_0_exp, hxu]
      _ = s * β x * (Complex.exp (P x) * Complex.exp (-r)) := by ring
      _ = s * β x * Complex.exp (P x - r) := by
          rw [← Complex.exp_add, ← sub_eq_add_neg]
  · intro x hx
    have hg₀_zero : g₀ x = 0 := Classical.not_not.mp fun hgx ↦ hx ((hf₀_iff_g₀ x).mpr hgx)
    calc g x = g 0 * g₀ x := (mul_div_cancel₀ (g x) hg0_ne).symm
      _ = 0 := by rw [hg₀_zero, mul_zero]

/-- Full characterization of not-identically-zero Hermitian solutions of the Kac--Bernstein
functional equation on `2`-divisible groups (`` together with ``). -/
theorem two_divisible_hermitian_and_isKacBernsteinPair_iff
    (hX : nsmulSubgroup X 2 = ⊤) {f g : X → ℂ} :
    ((∃ x : X, f x ≠ 0) ∧ (∃ x : X, g x ≠ 0) ∧
        IsHermitianFun f ∧ IsHermitianFun g ∧ IsKacBernsteinPair f g) ↔
      ∃ (G : AddSubgroup X) (s : ℂ) (α β : X → ℂ) (P : X → ℝ) (r : ℝ),
        (∀ q : X ⧸ G, addOrderOf q ≠ 2) ∧
        (s = 1 ∨ s = -1) ∧
        IsUnitCircleChar α ∧ IsUnitCircleChar β ∧
        IsParallelogramLaw P ∧
        (∀ x ∈ G, f x = s * α x * Complex.exp (P x + r)) ∧
        (∀ x ∉ G, f x = 0) ∧
        (∀ x ∈ G, g x = s * β x * Complex.exp (P x - r)) ∧
        ∀ x ∉ G, g x = 0 := by
  refine ⟨fun ⟨hf_ne, hg_ne, hfH, hgH, hfg⟩ ↦
    exists_piecewise_rep_of_two_divisible_hermitian_kb
      hX hf_ne hg_ne hfH hgH hfg, ?_⟩
  rintro ⟨G, s, α, β, P, r, hG, hs, hα, hβ, hP, hf_in, hf_out, hg_in, hg_out⟩
  exact isKacBernsteinPair_of_piecewise_subgroup_no_order_two hG hs hα hβ hP r
    hf_in hf_out hg_in hg_out

end HermitianSolutions

/-! ### 4. Non-degenerate witnesses for Theorems 3.1 and 3.2 -/

section Witnesses

/-- Non-degenerate witness on `(ZMod 4) × (ZMod 4)` realizing Theorem 3.1 (``) with
nowhere-vanishing Hermitian solutions whose `± 1` factors `remark31F` and `remark31G` are
constant on cosets of `X^{(4)} = {0}` but not constant on cosets of `X^{(2)}`. -/
theorem complexSolutions_zmodFour_prod_witness :
    (∀ x : ZMod 4 × ZMod 4, remark31F x ≠ 0) ∧
      (∀ x : ZMod 4 × ZMod 4, remark31G x ≠ 0) ∧
      IsHermitianFun remark31F ∧ IsHermitianFun remark31G ∧
      IsKacBernsteinPair remark31F remark31G ∧
      ¬ IsCosetConst (nsmulSubgroup (ZMod 4 × ZMod 4) 2) remark31F ∧
      ¬ IsCosetConst (nsmulSubgroup (ZMod 4 × ZMod 4) 2) remark31G :=
  ⟨remark31F_ne_zero, remark31G_ne_zero, isHermitianFun_remark31F, isHermitianFun_remark31G,
    isKacBernsteinPair_remark31, not_isCosetConst_two_remark31F, not_isCosetConst_two_remark31G⟩

/-- Non-degenerate witness on `ℝ × ZMod 3` realizing Theorem 3.2 (``) on a `2`-divisible
group with proper support subgroup `G = ℝ × {0}` (whose quotient `ZMod 3` has no elements of order
`2`), nontrivial unit-circle character `α`, nontrivial quadratic term `P`, sign `-1`, and nonzero
constant `r = 1`. -/
theorem piecewiseComplexSolutions_real_prod_zmodThree_witness :
    nsmulSubgroup (ℝ × ZMod 3) 2 = ⊤ ∧
      ∃ (G : AddSubgroup (ℝ × ZMod 3)) (f g : ℝ × ZMod 3 → ℂ),
        G ≠ ⊤ ∧ G ≠ ⊥ ∧
        (∀ q : (ℝ × ZMod 3) ⧸ G, addOrderOf q ≠ 2) ∧
        (∃ x, f x ≠ 0) ∧ (∃ x, g x ≠ 0) ∧
        (∃ x, f x = 0) ∧ (∃ x, g x = 0) ∧
        IsHermitianFun f ∧ IsHermitianFun g ∧ IsKacBernsteinPair f g := by
  have hX : nsmulSubgroup (ℝ × ZMod 3) 2 = ⊤ := by
    rw [nsmulSubgroup_eq_top_iff]
    rintro ⟨x, c⟩
    refine ⟨(x / 2, 2 * c), Prod.ext ?_ ?_⟩
    · change 2 • (x / 2) = x
      rw [two_nsmul]; ring
    · change 2 • (2 * c) = c
      have h4 : (4 : ZMod 3) = 1 := by decide
      calc 2 • (2 * c) = (4 : ZMod 3) * c := by rw [two_nsmul]; ring
        _ = c := by rw [h4, one_mul]
  let G : AddSubgroup (ℝ × ZMod 3) :=
    { carrier := {p | p.2 = 0}
      zero_mem' := rfl
      neg_mem' := fun {p} (hp : p.2 = 0) ↦ by change (-p).2 = 0; simp [hp]
      add_mem' := fun {p q} (hp : p.2 = 0) (hq : q.2 = 0) ↦ by change (p + q).2 = 0; simp [hp, hq] }
  have hG_ne_top : G ≠ ⊤ := fun htop ↦ by
    have hmem : ((0 : ℝ), (1 : ZMod 3)) ∈ G := htop ▸ trivial
    change (1 : ZMod 3) = 0 at hmem
    revert hmem; decide
  have hG_ne_bot : G ≠ ⊥ := fun hbot ↦ by
    have hmem : ((1 : ℝ), (0 : ZMod 3)) ∈ G := rfl
    rw [hbot, AddSubgroup.mem_bot, Prod.mk_eq_zero] at hmem
    exact one_ne_zero hmem.1
  have hG_no2 : ∀ q : (ℝ × ZMod 3) ⧸ G, addOrderOf q ≠ 2 :=
    (quotient_addOrderOf_ne_two_iff_mem_of_two_nsmul_mem G).mpr fun ⟨x, c⟩ hc ↦ by
      change (2 • c : ZMod 3) = 0 at hc
      have h4 : (4 : ZMod 3) = 1 := by decide
      have hc' : (4 : ZMod 3) * c = 0 := by
        calc (4 : ZMod 3) * c = (2 : ZMod 3) * (2 • c) := by rw [two_nsmul]; ring
          _ = 0 := by rw [hc, mul_zero]
      change c = 0
      rwa [h4, one_mul] at hc'
  let α : ℝ × ZMod 3 → ℂ := fun p ↦ Complex.exp (Complex.I * p.1)
  have hα : IsUnitCircleChar α := by
    refine ⟨fun p q ↦ ?_, fun p ↦ ?_⟩
    · dsimp only [α, Prod.fst_add]
      rw [Complex.ofReal_add, mul_add, Complex.exp_add]
    · dsimp only [α]
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  let P : ℝ × ZMod 3 → ℝ := fun p ↦ -p.1 ^ 2
  have hP : IsParallelogramLaw P := isParallelogramLaw_real_iff.mpr fun p q ↦ by
    dsimp only [P, Prod.fst_add, Prod.fst_sub]; ring
  classical
  let f : ℝ × ZMod 3 → ℂ := fun p ↦ if p ∈ G then -1 * α p * Complex.exp (P p + 1) else 0
  let g : ℝ × ZMod 3 → ℂ := fun p ↦ if p ∈ G then -1 * α p * Complex.exp (P p - 1) else 0
  have hkb := isKacBernsteinPair_of_piecewise_subgroup_no_order_two (f := f) (g := g)
    hG_no2 (Or.inr rfl) hα hα hP 1
    (fun p hp ↦ by simp [f, hp]) (fun p hp ↦ by simp [f, hp])
    (fun p hp ↦ by simp [g, hp]) (fun p hp ↦ by simp [g, hp])
  have h01_out : ((0 : ℝ), (1 : ZMod 3)) ∉ G := by
    intro hmem
    change (1 : ZMod 3) = 0 at hmem
    revert hmem; decide
  refine ⟨hX, G, f, g, hG_ne_top, hG_ne_bot, hG_no2, hkb.1, hkb.2.1,
    ⟨(0, 1), by simp [f, h01_out]⟩, ⟨(0, 1), by simp [g, h01_out]⟩,
    hkb.2.2.1, hkb.2.2.2.1, hkb.2.2.2.2⟩

end Witnesses

end Papers.arxiv_2102_01592
