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

/-!
# Sharpness Counterexamples and Converse Theorems for the Kac–Bernstein Equation

This module formalizes the concrete group-theoretic counterexamples, sharpness constructions, and
sufficiency/converse remarks from Section 3 of G. M. Feldman, *Solution of the Kac--Bernstein
functional equation on Abelian groups in the class of positive functions* (`arXiv:2102.01592v1`):

1. **Sharpness of $X^{(4)}$ versus $X^{(2)}$ on $(\mathbb{Z}/4\mathbb{Z})^2$**: explicit
   $\pm 1$-valued Hermitian functions `Papers.arxiv_2102_01592.remark31F` and
  `Papers.arxiv_2102_01592.remark31G` on
   `ZMod 4 × ZMod 4` forming a Kac–Bernstein pair that is constant on cosets of $X^{(4)} = \{0\}$,
   fails to be constant on cosets of $X^{(2)}$, and admits no representation
   $\alpha(x) a(x) \exp(P(x) + r(x))$ with $a$ constant on cosets of $X^{(2)}$.
2. **Failure of multiplicativity of the $\pm 1$ factors on $(\mathbb{Z}/4\mathbb{Z})^2$**: neither
   `remark31F` nor `remark31G` satisfies $h(x + y) = h(x) h(y)$.
3. **Non-sufficiency of the general $X^{(4)}$-coset representation and sufficient $X^{(2)}$
   criterion**: explicit functions `Papers.arxiv_2102_01592.remark33A` and
  `Papers.arxiv_2102_01592.remark33B` on
   `ZMod 4 × ZMod 4` having the general $X^{(4)}$-coset form yet failing the Kac–Bernstein
   equation, together with sufficiency when $a, b$ are $X^{(2)}$-coset-constant with $a(x)b(x) = 1$.
4. **Non-multiplicativity of the $\pm 1$ factor in the symmetric case on $\mathbb{Z}^2$**: the
   function `Papers.arxiv_2102_01592.remark34F` given by $f(m, n) = \exp(i \pi m n) = (-1)^{m
  n}$ on
   `ℤ × ℤ`, which satisfies the symmetric Kac–Bernstein equation and is constant on cosets of
   $(\mathbb{Z}^2)^{(2)}$, yet is not multiplicative and forces $a$ to be non-multiplicative in
   every decomposition $f(x) = \alpha(x) a(x) \exp(P(x))$.
5. **Completeness converses for the symmetric and support-subgroup representations**: sufficiency
   of $f(x) = \alpha(x) a(x) \exp(P(x))$ for the symmetric Kac–Bernstein equation when $a$ is
   $X^{(2)}$-coset-constant, and sufficiency of piecewise support-subgroup solutions on $G \le X$
   when $X / G$ contains no elements of order $2$ (with matching signs at $0$).

## Main declarations

* `Papers.arxiv_2102_01592.mem_nsmulSubgroup_zmodFour_prod_two_iff`,
  `Papers.arxiv_2102_01592.nsmulSubgroup_zmodFour_prod_four`: explicit descriptions of $X^{(2)}$
  and
  $X^{(4)}$ for $X = (\mathbb{Z}/4\mathbb{Z})^2$.
* `Papers.arxiv_2102_01592.remark31F`, `Papers.arxiv_2102_01592.remark31G`,
  `Papers.arxiv_2102_01592.isKacBernsteinPair_remark31`,
  `Papers.arxiv_2102_01592.not_isCosetConst_two_remark31F`,
  `Papers.arxiv_2102_01592.not_isCosetConst_two_remark31G`,
  `Papers.arxiv_2102_01592.not_exists_cosetConst_two_rep_remark31F`,
  `Papers.arxiv_2102_01592.not_exists_cosetConst_two_rep_remark31G`: sharpness counterexample on
  $(\mathbb{Z}/4\mathbb{Z})^2$.
* `Papers.arxiv_2102_01592.not_mul_remark31F`, `Papers.arxiv_2102_01592.not_mul_remark31G`:
  non-multiplicativity of
  `remark31F` and `remark31G`.
* `Papers.arxiv_2102_01592.remark33A`, `Papers.arxiv_2102_01592.remark33B`,
  `Papers.arxiv_2102_01592.not_isKacBernsteinPair_remark33`,
  `Papers.arxiv_2102_01592.isKacBernsteinPair_of_unitCircleChar_signValued_cosetConst_two`:
  non-sufficiency
  of the unconstrained $X^{(4)}$ representation and sufficiency under $X^{(2)}$-coset-constancy
  with $a(x) b(x) = 1$.
* `Papers.arxiv_2102_01592.remark34F`, `Papers.arxiv_2102_01592.remark34F_eq_neg_one_zpow`,
  `Papers.arxiv_2102_01592.isSymmetricKacBernstein_remark34F`,
  `Papers.arxiv_2102_01592.not_mul_remark34F`,
  `Papers.arxiv_2102_01592.not_mul_sign_factor_of_rep_remark34F`: the $\mathbb{Z}^2$ symmetric
  example
  $f(m, n) = \exp(i \pi m n)$.
* `Papers.arxiv_2102_01592.isSymmetricKacBernstein_of_unitCircleChar_signValued_cosetConst_two`,
  `Papers.arxiv_2102_01592.isKacBernsteinPair_of_piecewise_subgroup_no_order_two`,
  `Papers.arxiv_2102_01592.not_isKacBernsteinPair_of_piecewise_opposite_signs`: converse
  theorems for the
  symmetric and order-$2$-free quotient representations.

## Source correspondence

* Section 3, `` — `Papers.arxiv_2102_01592.remark31F`,
  `Papers.arxiv_2102_01592.remark31G`,
  `Papers.arxiv_2102_01592.isKacBernsteinPair_remark31`,
  `Papers.arxiv_2102_01592.not_exists_cosetConst_two_rep_remark31F`,
  `Papers.arxiv_2102_01592.not_exists_cosetConst_two_rep_remark31G`.
* Section 3, `` (first part) — `Papers.arxiv_2102_01592.not_mul_remark31F`,
  `Papers.arxiv_2102_01592.not_mul_remark31G`.
* Section 3, `` — `Papers.arxiv_2102_01592.remark33A`,
  `Papers.arxiv_2102_01592.remark33B`,
  `Papers.arxiv_2102_01592.not_isKacBernsteinPair_remark33`,
  `Papers.arxiv_2102_01592.isKacBernsteinPair_of_unitCircleChar_signValued_cosetConst_two`.
* Section 3, `` — `Papers.arxiv_2102_01592.remark34F`,
  `Papers.arxiv_2102_01592.isSymmetricKacBernstein_remark34F`,
  `Papers.arxiv_2102_01592.not_mul_sign_factor_of_rep_remark34F`.
* Section 3, `` —
  `Papers.arxiv_2102_01592.isSymmetricKacBernstein_of_unitCircleChar_signValued_cosetConst_two`.
* Section 3, `` —
  `Papers.arxiv_2102_01592.isKacBernsteinPair_of_piecewise_subgroup_no_order_two`,
  `Papers.arxiv_2102_01592.not_isKacBernsteinPair_of_piecewise_opposite_signs`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_01592

/-! ### 1. Sharpness of $X^{(4)}$ versus $X^{(2)}$ on $(\mathbb{Z}/4\mathbb{Z})^2$ -/

section ZModFourProd

private lemma zmodFour_cases (a : ZMod 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  revert a
  decide

private lemma mem_nsmulSubgroup_zmodFour_two_iff (a : ZMod 4) :
    a ∈ nsmulSubgroup (ZMod 4) 2 ↔ a = 0 ∨ a = 2 := by
  rw [mem_nsmulSubgroup_iff]
  rcases zmodFour_cases a with rfl | rfl | rfl | rfl
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨0, by decide⟩⟩
  · refine ⟨fun ⟨x, hx⟩ ↦ ?_, by decide⟩
    rcases zmodFour_cases x with rfl | rfl | rfl | rfl <;> revert hx <;> decide
  · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨1, by decide⟩⟩
  · refine ⟨fun ⟨x, hx⟩ ↦ ?_, by decide⟩
    rcases zmodFour_cases x with rfl | rfl | rfl | rfl <;> revert hx <;> decide

/-- For $X = (\mathbb{Z}/4\mathbb{Z})^2$, the $2$-multiple subgroup $X^{(2)}$ consists of the four
elements $(0, 0), (0, 2), (2, 0), (2, 2)$. -/
theorem mem_nsmulSubgroup_zmodFour_prod_two_iff (x : ZMod 4 × ZMod 4) :
    x ∈ nsmulSubgroup (ZMod 4 × ZMod 4) 2 ↔
      x ∈ ({(0, 0), (0, 2), (2, 0), (2, 2)} : Set (ZMod 4 × ZMod 4)) := by
  rcases x with ⟨m, n⟩
  rw [mem_nsmulSubgroup_prod_iff, mem_nsmulSubgroup_zmodFour_two_iff,
    mem_nsmulSubgroup_zmodFour_two_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  tauto

/-- For $X = (\mathbb{Z}/4\mathbb{Z})^2$, the $4$-multiple subgroup $X^{(4)}$ is trivial. -/
@[simp]
theorem nsmulSubgroup_zmodFour_prod_four :
    nsmulSubgroup (ZMod 4 × ZMod 4) 4 = ⊥ := by
  rw [nsmulSubgroup_eq_bot_iff]
  rintro ⟨m, n⟩
  have hm : (4 : ℕ) • m = 0 := by rcases zmodFour_cases m with rfl | rfl | rfl | rfl <;> decide
  have hn : (4 : ℕ) • n = 0 := by rcases zmodFour_cases n with rfl | rfl | rfl | rfl <;> decide
  exact Prod.ext hm hn

private def remark31PosFinsetF : Finset (ZMod 4 × ZMod 4) :=
  {(0, 0), (0, 2), (2, 0), (2, 2), (1, 0), (3, 0), (0, 1), (0, 3), (1, 1), (3, 3)}

private def remark31PosFinsetG : Finset (ZMod 4 × ZMod 4) :=
  {(0, 0), (0, 2), (2, 0), (2, 2), (1, 0), (3, 0), (0, 1), (0, 3), (1, 3), (3, 1)}

private def remark31SignF (x : ZMod 4 × ZMod 4) : ℤ :=
  if x ∈ remark31PosFinsetF then 1 else -1

private def remark31SignG (x : ZMod 4 × ZMod 4) : ℤ :=
  if x ∈ remark31PosFinsetG then 1 else -1

/-- The first $\pm 1$-valued function $f : (\mathbb{Z}/4\mathbb{Z})^2 \to \mathbb{C}$, equal to
$1$ on $X^{(2)} \cup \{(1, 0), (3, 0), (0, 1), (0, 3), (1, 1), (3, 3)\}$ and $-1$ on
$\{(1, 2), (3, 2), (2, 1), (2, 3), (1, 3), (3, 1)\}$. -/
def remark31F (x : ZMod 4 × ZMod 4) : ℂ :=
  if x ∈ ({(0, 0), (0, 2), (2, 0), (2, 2), (1, 0), (3, 0),
      (0, 1), (0, 3), (1, 1), (3, 3)} : Finset (ZMod 4 × ZMod 4)) then 1 else -1

/-- Definitional unfolding of `remark31F`. -/
theorem remark31F_def (x : ZMod 4 × ZMod 4) :
    remark31F x = if x ∈ ({(0, 0), (0, 2), (2, 0), (2, 2), (1, 0), (3, 0),
        (0, 1), (0, 3), (1, 1), (3, 3)} : Finset (ZMod 4 × ZMod 4)) then 1 else -1 := rfl

/-- The second $\pm 1$-valued function $g : (\mathbb{Z}/4\mathbb{Z})^2 \to \mathbb{C}$, equal to
$1$ on $X^{(2)} \cup \{(1, 0), (3, 0), (0, 1), (0, 3), (1, 3), (3, 1)\}$ and $-1$ on
$\{(1, 2), (3, 2), (2, 1), (2, 3), (1, 1), (3, 3)\}$. -/
def remark31G (x : ZMod 4 × ZMod 4) : ℂ :=
  if x ∈ ({(0, 0), (0, 2), (2, 0), (2, 2), (1, 0), (3, 0),
      (0, 1), (0, 3), (1, 3), (3, 1)} : Finset (ZMod 4 × ZMod 4)) then 1 else -1

/-- Definitional unfolding of `remark31G`. -/
theorem remark31G_def (x : ZMod 4 × ZMod 4) :
    remark31G x = if x ∈ ({(0, 0), (0, 2), (2, 0), (2, 2), (1, 0), (3, 0),
        (0, 1), (0, 3), (1, 3), (3, 1)} : Finset (ZMod 4 × ZMod 4)) then 1 else -1 := rfl

private lemma remark31F_eq_intCast (x : ZMod 4 × ZMod 4) :
    remark31F x = (remark31SignF x : ℂ) := by
  rw [remark31F_def]
  unfold remark31SignF
  by_cases hx : x ∈ remark31PosFinsetF
  · rw [ite_eq_left hx, Int.cast_one]
    dsimp only [remark31PosFinsetF] at hx
    rw [ite_eq_left hx]
  · rw [ite_eq_right hx, Int.cast_neg, Int.cast_one]
    dsimp only [remark31PosFinsetF] at hx
    rw [ite_eq_right hx]

private lemma remark31G_eq_intCast (x : ZMod 4 × ZMod 4) :
    remark31G x = (remark31SignG x : ℂ) := by
  rw [remark31G_def]
  unfold remark31SignG
  by_cases hx : x ∈ remark31PosFinsetG
  · rw [ite_eq_left hx, Int.cast_one]
    dsimp only [remark31PosFinsetG] at hx
    rw [ite_eq_left hx]
  · rw [ite_eq_right hx, Int.cast_neg, Int.cast_one]
    dsimp only [remark31PosFinsetG] at hx
    rw [ite_eq_right hx]

/-- Characterization of the six elements of $(\mathbb{Z}/4\mathbb{Z})^2$ where `remark31F` equals
$-1$. -/
theorem remark31F_eq_neg_one_iff (x : ZMod 4 × ZMod 4) :
    remark31F x = -1 ↔
      x ∈ ({(1, 2), (3, 2), (2, 1), (2, 3), (1, 3), (3, 1)} : Set (ZMod 4 × ZMod 4)) := by
  have h1 : (1 : ℂ) ≠ -1 := by norm_num
  have hmem : x ∉ remark31PosFinsetF ↔
      x ∈ ({(1, 2), (3, 2), (2, 1), (2, 3), (1, 3), (3, 1)} : Finset (ZMod 4 × ZMod 4)) := by
    revert x
    decide
  rw [remark31F_def]
  by_cases hx : x ∈ remark31PosFinsetF
  · have hx' : ¬ x ∈ ({(1, 2), (3, 2), (2, 1), (2, 3), (1, 3), (3, 1)} :
        Set (ZMod 4 × ZMod 4)) := by
      simpa only [Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] using mt hmem.mpr (not_not.mpr hx)
    dsimp only [remark31PosFinsetF] at hx
    rw [ite_eq_left hx]
    exact ⟨fun h ↦ absurd h h1, fun h ↦ absurd h hx'⟩
  · have hx' : x ∈ ({(1, 2), (3, 2), (2, 1), (2, 3), (1, 3), (3, 1)} :
        Set (ZMod 4 × ZMod 4)) := by
      simpa only [Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] using hmem.mp hx
    dsimp only [remark31PosFinsetF] at hx
    rw [ite_eq_right hx]
    exact ⟨fun _ ↦ hx', fun _ ↦ rfl⟩

/-- Characterization of the six elements of $(\mathbb{Z}/4\mathbb{Z})^2$ where `remark31G` equals
$-1$. -/
theorem remark31G_eq_neg_one_iff (x : ZMod 4 × ZMod 4) :
    remark31G x = -1 ↔
      x ∈ ({(1, 2), (3, 2), (2, 1), (2, 3), (1, 1), (3, 3)} : Set (ZMod 4 × ZMod 4)) := by
  have h1 : (1 : ℂ) ≠ -1 := by norm_num
  have hmem : x ∉ remark31PosFinsetG ↔
      x ∈ ({(1, 2), (3, 2), (2, 1), (2, 3), (1, 1), (3, 3)} : Finset (ZMod 4 × ZMod 4)) := by
    revert x
    decide
  rw [remark31G_def]
  by_cases hx : x ∈ remark31PosFinsetG
  · have hx' : ¬ x ∈ ({(1, 2), (3, 2), (2, 1), (2, 3), (1, 1), (3, 3)} :
        Set (ZMod 4 × ZMod 4)) := by
      simpa only [Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] using mt hmem.mpr (not_not.mpr hx)
    dsimp only [remark31PosFinsetG] at hx
    rw [ite_eq_left hx]
    exact ⟨fun h ↦ absurd h h1, fun h ↦ absurd h hx'⟩
  · have hx' : x ∈ ({(1, 2), (3, 2), (2, 1), (2, 3), (1, 1), (3, 3)} :
        Set (ZMod 4 × ZMod 4)) := by
      simpa only [Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] using hmem.mp hx
    dsimp only [remark31PosFinsetG] at hx
    rw [ite_eq_right hx]
    exact ⟨fun _ ↦ hx', fun _ ↦ rfl⟩

@[simp] theorem remark31F_zero_zero : remark31F (0, 0) = 1 := by
  rw [remark31F_def, ite_eq_left (by decide)]

@[simp] theorem remark31F_zero_two : remark31F (0, 2) = 1 := by
  rw [remark31F_def, ite_eq_left (by decide)]

@[simp] theorem remark31F_one_zero : remark31F (1, 0) = 1 := by
  rw [remark31F_def, ite_eq_left (by decide)]

@[simp] theorem remark31F_one_two : remark31F (1, 2) = -1 := by
  rw [remark31F_def, ite_eq_right (by decide)]

@[simp] theorem remark31G_zero_zero : remark31G (0, 0) = 1 := by
  rw [remark31G_def, ite_eq_left (by decide)]

@[simp] theorem remark31G_zero_two : remark31G (0, 2) = 1 := by
  rw [remark31G_def, ite_eq_left (by decide)]

@[simp] theorem remark31G_one_zero : remark31G (1, 0) = 1 := by
  rw [remark31G_def, ite_eq_left (by decide)]

@[simp] theorem remark31G_one_two : remark31G (1, 2) = -1 := by
  rw [remark31G_def, ite_eq_right (by decide)]

/-- `remark31F` takes values in $\{1, -1\}$. -/
theorem isSignValued_remark31F : IsSignValued remark31F := by
  rw [isSignValued_iff]
  intro x
  rw [remark31F_def]
  split_ifs <;> simp

/-- `remark31G` takes values in $\{1, -1\}$. -/
theorem isSignValued_remark31G : IsSignValued remark31G := by
  rw [isSignValued_iff]
  intro x
  rw [remark31G_def]
  split_ifs <;> simp

/-- `remark31F` is nowhere vanishing on $(\mathbb{Z}/4\mathbb{Z})^2$. -/
theorem remark31F_ne_zero (x : ZMod 4 × ZMod 4) : remark31F x ≠ 0 :=
  isSignValued_remark31F.ne_zero x

/-- `remark31G` is nowhere vanishing on $(\mathbb{Z}/4\mathbb{Z})^2$. -/
theorem remark31G_ne_zero (x : ZMod 4 × ZMod 4) : remark31G x ≠ 0 :=
  isSignValued_remark31G.ne_zero x

private lemma remark31SignF_neg (x : ZMod 4 × ZMod 4) : remark31SignF (-x) = remark31SignF x := by
  revert x
  decide

private lemma remark31SignG_neg (x : ZMod 4 × ZMod 4) : remark31SignG (-x) = remark31SignG x := by
  revert x
  decide

/-- `remark31F` satisfies the Hermitian condition $f(-x) = \overline{f(x)}$. -/
theorem isHermitianFun_remark31F : IsHermitianFun remark31F := by
  rw [isHermitianFun_iff]
  intro x
  rw [isSignValued_remark31F.star_eq_self x, remark31F_eq_intCast, remark31F_eq_intCast,
    remark31SignF_neg]

/-- `remark31G` satisfies the Hermitian condition $g(-x) = \overline{g(x)}$. -/
theorem isHermitianFun_remark31G : IsHermitianFun remark31G := by
  rw [isHermitianFun_iff]
  intro x
  rw [isSignValued_remark31G.star_eq_self x, remark31G_eq_intCast, remark31G_eq_intCast,
    remark31SignG_neg]

private lemma remark31Sign_kacBernstein (x₁ x₂ y₁ y₂ : ZMod 4) :
    remark31SignF (x₁ + y₁, x₂ + y₂) * remark31SignG (x₁ - y₁, x₂ - y₂) =
      remark31SignF (x₁, x₂) * remark31SignF (y₁, y₂) *
        remark31SignG (x₁, x₂) * remark31SignG (-y₁, -y₂) := by
  rcases zmodFour_cases x₁ with rfl | rfl | rfl | rfl <;> revert x₂ y₁ y₂ <;> decide

/-- The functions `remark31F` and `remark31G` satisfy the Kac--Bernstein functional equation on
$(\mathbb{Z}/4\mathbb{Z})^2$. -/
theorem isKacBernsteinPair_remark31 : IsKacBernsteinPair remark31F remark31G := by
  rw [isKacBernsteinPair_iff]
  rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  change remark31F (x₁ + y₁, x₂ + y₂) * remark31G (x₁ - y₁, x₂ - y₂) =
    remark31F (x₁, x₂) * remark31F (y₁, y₂) * remark31G (x₁, x₂) * remark31G (-y₁, -y₂)
  simp only [remark31F_eq_intCast, remark31G_eq_intCast]
  exact_mod_cast remark31Sign_kacBernstein x₁ x₂ y₁ y₂

/-- `remark31F` is constant on cosets of $X^{(4)}$ in $X = (\mathbb{Z}/4\mathbb{Z})^2$. -/
theorem isCosetConst_four_remark31F :
    IsCosetConst (nsmulSubgroup (ZMod 4 × ZMod 4) 4) remark31F := by
  rw [nsmulSubgroup_zmodFour_prod_four]
  exact isCosetConst_bot remark31F

/-- `remark31G` is constant on cosets of $X^{(4)}$ in $X = (\mathbb{Z}/4\mathbb{Z})^2$. -/
theorem isCosetConst_four_remark31G :
    IsCosetConst (nsmulSubgroup (ZMod 4 × ZMod 4) 4) remark31G := by
  rw [nsmulSubgroup_zmodFour_prod_four]
  exact isCosetConst_bot remark31G

private lemma zero_two_mem_nsmulSubgroup_two :
    ((0, 2) : ZMod 4 × ZMod 4) ∈ nsmulSubgroup (ZMod 4 × ZMod 4) 2 := by
  rw [mem_nsmulSubgroup_zmodFour_prod_two_iff]
  simp

/-- `remark31F` is not constant on cosets of $X^{(2)}$ in $X = (\mathbb{Z}/4\mathbb{Z})^2$. -/
theorem not_isCosetConst_two_remark31F :
    ¬ IsCosetConst (nsmulSubgroup (ZMod 4 × ZMod 4) 2) remark31F := by
  intro hc
  have h := hc.apply_add_of_mem (1, 0) zero_two_mem_nsmulSubgroup_two
  have hsum : ((1, 0) : ZMod 4 × ZMod 4) + (0, 2) = (1, 2) := by decide
  rw [hsum, remark31F_one_two, remark31F_one_zero] at h
  norm_num at h

/-- `remark31G` is not constant on cosets of $X^{(2)}$ in $X = (\mathbb{Z}/4\mathbb{Z})^2$. -/
theorem not_isCosetConst_two_remark31G :
    ¬ IsCosetConst (nsmulSubgroup (ZMod 4 × ZMod 4) 2) remark31G := by
  intro hc
  have h := hc.apply_add_of_mem (1, 0) zero_two_mem_nsmulSubgroup_two
  have hsum : ((1, 0) : ZMod 4 × ZMod 4) + (0, 2) = (1, 2) := by decide
  rw [hsum, remark31G_one_two, remark31G_one_zero] at h
  norm_num at h

private lemma eq_zero_and_cexp_eq_one_of_norm_eq_one {z w : ℂ} {t : ℝ}
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (h : ‖z * w * Complex.exp (t : ℂ)‖ = 1) :
    t = 0 ∧ Complex.exp (t : ℂ) = 1 := by
  rw [norm_mul, norm_mul, hz, hw, mul_one, one_mul, Complex.norm_exp_ofReal] at h
  have ht : t = 0 := Real.exp_injective (h.trans Real.exp_zero.symm)
  exact ⟨ht, by rw [ht, Complex.ofReal_zero, Complex.exp_zero]⟩

private lemma not_exists_cosetConst_two_rep_of_eval {f : ZMod 4 × ZMod 4 → ℂ}
    (hf_sign : IsSignValued f) (h00 : f (0, 0) = 1) (h02 : f (0, 2) = 1)
    (h10 : f (1, 0) = 1) (h12 : f (1, 2) = -1) :
    ¬ ∃ (α a : ZMod 4 × ZMod 4 → ℂ) (P r : ZMod 4 × ZMod 4 → ℝ),
      IsUnitCircleChar α ∧ IsSignValued a ∧
        IsCosetConst (nsmulSubgroup (ZMod 4 × ZMod 4) 2) a ∧
        ∀ x : ZMod 4 × ZMod 4, f x = α x * a x * Complex.exp (P x + r x) := by
  rintro ⟨α, a, P, r, hα, ha, ha_const, hrep⟩
  have hprod : ∀ x : ZMod 4 × ZMod 4, f x = α x * a x := fun x ↦ by
    have hn : ‖α x * a x * Complex.exp ((P x + r x : ℝ) : ℂ)‖ = 1 := by
      rw [Complex.ofReal_add, ← hrep x]
      exact hf_sign.norm_eq_one x
    have hexp := (eq_zero_and_cexp_eq_one_of_norm_eq_one (hα.norm_eq_one x) (ha.norm_eq_one x) hn).2
    rw [hrep x, ← Complex.ofReal_add, hexp, mul_one]
  have hα00 : α (0, 0) = 1 := hα.map_zero
  have ha00 : a (0, 0) = 1 := by
    have h := hprod (0, 0)
    rw [h00, hα00, one_mul] at h
    exact h.symm
  have ha02 : a (0, 2) = 1 := by
    have h := ha_const.apply_eq_zero_of_mem zero_two_mem_nsmulSubgroup_two
    exact h.trans ha00
  have hα02 : α (0, 2) = 1 := by
    have h := hprod (0, 2)
    rw [h02, ha02, mul_one] at h
    exact h.symm
  have ha12 : a (1, 2) = a (1, 0) := by
    have h := ha_const.apply_add_of_mem (1, 0) zero_two_mem_nsmulSubgroup_two
    have hsum : ((1, 0) : ZMod 4 × ZMod 4) + (0, 2) = (1, 2) := by decide
    rwa [hsum] at h
  have hα12 : α (1, 2) = α (1, 0) := by
    have hsum : ((1, 2) : ZMod 4 × ZMod 4) = (1, 0) + (0, 2) := by decide
    rw [hsum, hα.map_add, hα02, mul_one]
  have heq : f (1, 2) = f (1, 0) := by
    rw [hprod (1, 2), hprod (1, 0), hα12, ha12]
  rw [h12, h10] at heq
  norm_num at heq

/-- `remark31F` admits no representation $f(x) = \alpha(x) a(x) \exp(P(x) + r(x))$ on
$(\mathbb{Z}/4\mathbb{Z})^2$ in which $\alpha$ is a unit-circle character and $a$ is a
$\pm 1$-valued function constant on cosets of $X^{(2)}$. -/
theorem not_exists_cosetConst_two_rep_remark31F :
    ¬ ∃ (α a : ZMod 4 × ZMod 4 → ℂ) (P r : ZMod 4 × ZMod 4 → ℝ),
      IsUnitCircleChar α ∧ IsSignValued a ∧
        IsCosetConst (nsmulSubgroup (ZMod 4 × ZMod 4) 2) a ∧
        ∀ x : ZMod 4 × ZMod 4, remark31F x = α x * a x * Complex.exp (P x + r x) :=
  not_exists_cosetConst_two_rep_of_eval isSignValued_remark31F
    remark31F_zero_zero remark31F_zero_two remark31F_one_zero remark31F_one_two

/-- `remark31G` admits no representation $g(x) = \beta(x) b(x) \exp(P(x) - r(x))$ on
$(\mathbb{Z}/4\mathbb{Z})^2$ in which $\beta$ is a unit-circle character and $b$ is a
$\pm 1$-valued function constant on cosets of $X^{(2)}$. -/
theorem not_exists_cosetConst_two_rep_remark31G :
    ¬ ∃ (β b : ZMod 4 × ZMod 4 → ℂ) (P r : ZMod 4 × ZMod 4 → ℝ),
      IsUnitCircleChar β ∧ IsSignValued b ∧
        IsCosetConst (nsmulSubgroup (ZMod 4 × ZMod 4) 2) b ∧
        ∀ x : ZMod 4 × ZMod 4, remark31G x = β x * b x * Complex.exp (P x - r x) := by
  rintro ⟨β, b, P, r, hβ, hb, hb_const, hrep⟩
  refine not_exists_cosetConst_two_rep_of_eval isSignValued_remark31G
    remark31G_zero_zero remark31G_zero_two remark31G_one_zero remark31G_one_two
    ⟨β, b, P, fun x ↦ -r x, hβ, hb, hb_const, fun x ↦ ?_⟩
  simpa [sub_eq_add_neg] using hrep x

/-! ### 2. Non-multiplicativity of `remark31F` and `remark31G` on $(\mathbb{Z}/4\mathbb{Z})^2$ -/

/-- `remark31F` does not satisfy the multiplicative character equation $f(x + y) = f(x) f(y)$. -/
theorem not_mul_remark31F :
    ¬ ∀ x y : ZMod 4 × ZMod 4, remark31F (x + y) = remark31F x * remark31F y := by
  intro hmul
  have h := hmul (1, 0) (0, 2)
  have hsum : ((1, 0) : ZMod 4 × ZMod 4) + (0, 2) = (1, 2) := by decide
  rw [hsum, remark31F_one_two, remark31F_one_zero, remark31F_zero_two] at h
  norm_num at h

/-- `remark31G` does not satisfy the multiplicative character equation $g(x + y) = g(x) g(y)$. -/
theorem not_mul_remark31G :
    ¬ ∀ x y : ZMod 4 × ZMod 4, remark31G (x + y) = remark31G x * remark31G y := by
  intro hmul
  have h := hmul (1, 0) (0, 2)
  have hsum : ((1, 0) : ZMod 4 × ZMod 4) + (0, 2) = (1, 2) := by decide
  rw [hsum, remark31G_one_two, remark31G_one_zero, remark31G_zero_two] at h
  norm_num at h

/-! ### 3. Non-sufficiency of $X^{(4)}$-coset representations and sufficient $X^{(2)}$ criterion -/

/-- Constant function $a \equiv 1$ on $(\mathbb{Z}/4\mathbb{Z})^2$ used to witness non-sufficiency
of the unconstrained $X^{(4)}$-coset representation. -/
def remark33A (_ : ZMod 4 × ZMod 4) : ℂ := 1

/-- Definitional unfolding of `remark33A`. -/
theorem remark33A_def (x : ZMod 4 × ZMod 4) : remark33A x = 1 := rfl

@[simp]
theorem remark33A_apply (x : ZMod 4 × ZMod 4) : remark33A x = 1 := rfl

/-- Sign-valued function $b$ on $(\mathbb{Z}/4\mathbb{Z})^2$ equal to $1$ at $(0, 0)$ and $-1$
elsewhere, witnessing non-sufficiency of the unconstrained $X^{(4)}$-coset representation. -/
def remark33B (x : ZMod 4 × ZMod 4) : ℂ :=
  if x = (0, 0) then 1 else -1

/-- Definitional unfolding of `remark33B`. -/
theorem remark33B_def (x : ZMod 4 × ZMod 4) :
    remark33B x = if x = (0, 0) then 1 else -1 := rfl

@[simp]
theorem remark33B_zero_zero : remark33B (0, 0) = 1 := rfl

theorem remark33B_of_ne_zero {x : ZMod 4 × ZMod 4} (hx : x ≠ (0, 0)) :
    remark33B x = -1 :=
  ite_eq_right hx

/-- `remark33A` is sign-valued. -/
theorem isSignValued_remark33A : IsSignValued remark33A :=
  isSignValued_const_one

/-- `remark33B` is sign-valued. -/
theorem isSignValued_remark33B : IsSignValued remark33B := by
  rw [isSignValued_iff]
  intro x
  rw [remark33B_def]
  split_ifs <;> simp

/-- `remark33A` is nowhere vanishing on $(\mathbb{Z}/4\mathbb{Z})^2$. -/
theorem remark33A_ne_zero (x : ZMod 4 × ZMod 4) : remark33A x ≠ 0 :=
  isSignValued_remark33A.ne_zero x

/-- `remark33B` is nowhere vanishing on $(\mathbb{Z}/4\mathbb{Z})^2$. -/
theorem remark33B_ne_zero (x : ZMod 4 × ZMod 4) : remark33B x ≠ 0 :=
  isSignValued_remark33B.ne_zero x

/-- `remark33A` is constant on cosets of $X^{(4)}$ in $(\mathbb{Z}/4\mathbb{Z})^2$. -/
theorem isCosetConst_four_remark33A :
    IsCosetConst (nsmulSubgroup (ZMod 4 × ZMod 4) 4) remark33A :=
  isCosetConst_const _ 1

/-- `remark33B` is constant on cosets of $X^{(4)}$ in $(\mathbb{Z}/4\mathbb{Z})^2$. -/
theorem isCosetConst_four_remark33B :
    IsCosetConst (nsmulSubgroup (ZMod 4 × ZMod 4) 4) remark33B := by
  rw [nsmulSubgroup_zmodFour_prod_four]
  exact isCosetConst_bot remark33B

/-- `remark33A` is Hermitian. -/
theorem isHermitianFun_remark33A : IsHermitianFun remark33A := by
  simp [isHermitianFun_iff]

/-- `remark33B` is Hermitian. -/
theorem isHermitianFun_remark33B : IsHermitianFun remark33B := by
  rw [isHermitianFun_iff]
  intro x
  rw [isSignValued_remark33B.star_eq_self x, remark33B_def, remark33B_def]
  have h0 : (-x = ((0, 0) : ZMod 4 × ZMod 4)) ↔ x = (0, 0) := neg_eq_zero
  by_cases hx : x = (0, 0)
  · rw [ite_eq_left (h0.mpr hx), ite_eq_left hx]
  · rw [ite_eq_right (mt h0.mp hx), ite_eq_right hx]

/-- Although `remark33A` and `remark33B` are non-vanishing Hermitian $\pm 1$-valued functions
constant on cosets of $X^{(4)}$ with $a(0) = b(0) = 1$, they do not satisfy the Kac--Bernstein
functional equation on $(\mathbb{Z}/4\mathbb{Z})^2$. -/
theorem not_isKacBernsteinPair_remark33 : ¬ IsKacBernsteinPair remark33A remark33B := by
  rw [isKacBernsteinPair_iff]
  intro h
  have h10 := h (1, 0) (0, 1)
  have hsub : ((1, 0) : ZMod 4 × ZMod 4) - (0, 1) ≠ (0, 0) := by decide
  have hx : ((1, 0) : ZMod 4 × ZMod 4) ≠ (0, 0) := by decide
  have hny : -((0, 1) : ZMod 4 × ZMod 4) ≠ (0, 0) := by decide
  rw [remark33A_apply, remark33A_apply, remark33A_apply,
    remark33B_of_ne_zero hsub, remark33B_of_ne_zero hx, remark33B_of_ne_zero hny] at h10
  norm_num at h10

end ZModFourProd

section SufficientConditions

variable {X : Type*} [AddCommGroup X]

/-- Exponential pairs $x \mapsto \exp(P(x) + r(x))$ and $x \mapsto \exp(P(x) - r(x))$ satisfy the
Kac--Bernstein equation whenever $P$ satisfies the parallelogram law and $r$ is constant on cosets
of $X^{(2)}$. -/
theorem isKacBernsteinPair_cexp_parallelogram_cosetConst {P r : X → ℝ}
    (hP : FiniteDifference.IsParallelogramLaw P)
    (hr : IsCosetConst (nsmulSubgroup X 2) r) :
    IsKacBernsteinPair (fun x ↦ Complex.exp (P x + r x))
      (fun x ↦ Complex.exp (P x - r x)) := by
  rw [isKacBernsteinPair_iff]
  intro x y
  have hPxy : P (x + y) + P (x - y) = 2 * (P x + P y) := by
    rw [FiniteDifference.isParallelogramLaw_iff.mp hP x y, two_nsmul]
    ring
  have hrxy : r (x + y) = r (x - y) := hr.apply_add_eq_apply_sub_of_nsmulSubgroup_two x y
  have hPy : P (-y) = P y := hP.map_neg y
  have hry : r (-y) = r y := hr.apply_neg_of_nsmulSubgroup_two y
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, hPy, hry]
  congr 1
  have hcastP : (P (x + y) : ℂ) + P (x - y) = 2 * ((P x : ℂ) + P y) := by exact_mod_cast hPxy
  have hcastr : (r (x + y) : ℂ) = r (x - y) := by exact_mod_cast hrxy
  linear_combination hcastP + hcastr

/-- Complex exponential $x \mapsto \exp(P(x) + r(x))$ is Hermitian whenever $P$ satisfies the
parallelogram law and $r$ is constant on cosets of $X^{(2)}$. -/
theorem isHermitianFun_cexp_parallelogram_cosetConst {P r : X → ℝ}
    (hP : FiniteDifference.IsParallelogramLaw P)
    (hr : IsCosetConst (nsmulSubgroup X 2) r) :
    IsHermitianFun (fun x ↦ Complex.exp (P x + r x)) := by
  have heq : (fun x : X ↦ Complex.exp (P x + r x)) =
      fun x : X ↦ ((Real.exp (P x + r x) : ℝ) : ℂ) := by
    ext x
    rw [Complex.ofReal_exp, Complex.ofReal_add]
  rw [heq]
  exact isHermitianFun_ofReal_of_even fun x ↦ by
    rw [hP.map_neg x, hr.apply_neg_of_nsmulSubgroup_two x]

/-- If $\alpha, \beta$ are unit-circle characters, $a, b$ are $\pm 1$-valued functions constant on
cosets of $X^{(2)}$ satisfying $a(x) b(x) = 1$ for all $x \in X$, $P$ satisfies the parallelogram
law, and $r$ is constant on cosets of $X^{(2)}$, then
$f(x) = \alpha(x) a(x) \exp(P(x) + r(x))$ and $g(x) = \beta(x) b(x) \exp(P(x) - r(x))$ satisfy the
Kac--Bernstein functional equation. -/
theorem isKacBernsteinPair_of_unitCircleChar_signValued_cosetConst_two
    {α β a b : X → ℂ} {P r : X → ℝ}
    (hα : IsUnitCircleChar α) (hβ : IsUnitCircleChar β)
    (ha : IsSignValued a) (hb : IsSignValued b)
    (ha_const : IsCosetConst (nsmulSubgroup X 2) a)
    (hb_const : IsCosetConst (nsmulSubgroup X 2) b)
    (hab : ∀ x : X, a x * b x = 1)
    (hP : FiniteDifference.IsParallelogramLaw P)
    (hr : IsCosetConst (nsmulSubgroup X 2) r) :
    IsKacBernsteinPair (fun x ↦ α x * a x * Complex.exp (P x + r x))
      (fun x ↦ β x * b x * Complex.exp (P x - r x)) := by
  have hba : ∀ z : X, b z = a z := fun z ↦
    (eq_inv_of_mul_eq_one_right (hab z)).trans (ha.inv_eq_self z)
  have hab_kb : IsKacBernsteinPair a b := by
    rw [isKacBernsteinPair_iff]
    intro x y
    have hby : b (-y) = b y :=
      ((hb.isHermitianFun_of_nsmulSubgroup_two hb_const).apply_neg y).trans (hb.star_eq_self y)
    rw [hba (x - y), ha.mul_add_sub_eq_one_of_nsmulSubgroup_two ha_const x y, hby]
    calc (1 : ℂ) = 1 * 1 := (mul_one 1).symm
      _ = (a x * b x) * (a y * b y) := by rw [hab x, hab y]
      _ = a x * a y * b x * b y := by ring
  exact ((hα.isKacBernsteinPair hβ).mul hab_kb).mul
    (isKacBernsteinPair_cexp_parallelogram_cosetConst hP hr)

/-- Under the sufficient conditions $a, b \in \{\pm 1\}$ constant on cosets of $X^{(2)}$, the
functions $f(x) = \alpha(x) a(x) \exp(P(x) + r(x))$ and
$g(x) = \beta(x) b(x) \exp(P(x) - r(x))$ are non-vanishing and Hermitian. -/
theorem isHermitianFun_and_ne_zero_of_unitCircleChar_signValued_cosetConst_two
    {α β a b : X → ℂ} {P r : X → ℝ}
    (hα : IsUnitCircleChar α) (hβ : IsUnitCircleChar β)
    (ha : IsSignValued a) (hb : IsSignValued b)
    (ha_const : IsCosetConst (nsmulSubgroup X 2) a)
    (hb_const : IsCosetConst (nsmulSubgroup X 2) b)
    (hP : FiniteDifference.IsParallelogramLaw P)
    (hr : IsCosetConst (nsmulSubgroup X 2) r) :
    (∀ x : X, α x * a x * Complex.exp (P x + r x) ≠ 0) ∧
      (∀ x : X, β x * b x * Complex.exp (P x - r x) ≠ 0) ∧
      IsHermitianFun (fun x ↦ α x * a x * Complex.exp (P x + r x)) ∧
      IsHermitianFun (fun x ↦ β x * b x * Complex.exp (P x - r x)) := by
  refine ⟨fun x ↦ mul_ne_zero (mul_ne_zero (hα.ne_zero x) (ha.ne_zero x)) (Complex.exp_ne_zero _),
    fun x ↦ mul_ne_zero (mul_ne_zero (hβ.ne_zero x) (hb.ne_zero x)) (Complex.exp_ne_zero _),
    (hα.isHermitianFun.mul (ha.isHermitianFun_of_nsmulSubgroup_two ha_const)).mul
      (isHermitianFun_cexp_parallelogram_cosetConst hP hr), ?_⟩
  have hsub : (fun x : X ↦ β x * b x * Complex.exp (P x - r x)) =
      fun x : X ↦ β x * b x * Complex.exp (P x + ((-r x : ℝ) : ℂ)) := by
    ext x
    simp [sub_eq_add_neg]
  rw [hsub]
  exact (hβ.isHermitianFun.mul (hb.isHermitianFun_of_nsmulSubgroup_two hb_const)).mul
    (isHermitianFun_cexp_parallelogram_cosetConst hP hr.neg)

end SufficientConditions

/-! ### 4. Non-multiplicativity of the $\pm 1$ factor in the symmetric case on $\mathbb{Z}^2$ -/

section IntProdExample

/-- The function $f(m, n) = \exp(i \pi m n)$ on $\mathbb{Z}^2$, which satisfies the symmetric
Kac--Bernstein equation and is constant on cosets of $(\mathbb{Z}^2)^{(2)}$ without being
multiplicative. -/
noncomputable def remark34F (x : ℤ × ℤ) : ℂ :=
  Complex.exp (Complex.I * Real.pi * x.1 * x.2)

/-- Definitional unfolding of `remark34F`. -/
theorem remark34F_def (x : ℤ × ℤ) :
    remark34F x = Complex.exp (Complex.I * Real.pi * x.1 * x.2) := rfl

/-- Evaluation of `remark34F` on a pair $(m, n) \in \mathbb{Z}^2$. -/
@[simp]
theorem remark34F_apply (m n : ℤ) :
    remark34F (m, n) = Complex.exp (Complex.I * Real.pi * m * n) := rfl

/-- Explicit sign-power formula $\exp(i \pi m n) = (-1)^{m n}$ for $(m, n) \in \mathbb{Z}^2$. -/
theorem remark34F_eq_neg_one_zpow (m n : ℤ) :
    remark34F (m, n) = (-1 : ℂ) ^ (m * n) := by
  rw [remark34F_apply]
  have harg : Complex.I * Real.pi * (m : ℂ) * (n : ℂ) =
      ((m * n : ℤ) : ℂ) * (Real.pi * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.exp_int_mul, Complex.exp_pi_mul_I]

/-- `remark34F` takes values in $\{1, -1\}$. -/
theorem isSignValued_remark34F : IsSignValued remark34F := by
  refine isSignValued_iff_sq_eq_one.mpr ?_
  rintro ⟨m, n⟩
  rw [remark34F_eq_neg_one_zpow, sq, ← mul_zpow, show (-1 : ℂ) * -1 = 1 by norm_num, one_zpow]

/-- `remark34F` is nowhere vanishing on $\mathbb{Z}^2$. -/
theorem remark34F_ne_zero (x : ℤ × ℤ) : remark34F x ≠ 0 :=
  isSignValued_remark34F.ne_zero x

/-- `remark34F` is constant on cosets of $(\mathbb{Z}^2)^{(2)}$ in $\mathbb{Z}^2$. -/
theorem isCosetConst_two_remark34F :
    IsCosetConst (nsmulSubgroup (ℤ × ℤ) 2) remark34F := by
  rw [isCosetConst_iff_add_mem]
  rintro ⟨m, n⟩ h hh
  rcases mem_nsmulSubgroup_iff.mp hh with ⟨⟨u, v⟩, rfl⟩
  change remark34F (m + 2 • u, n + 2 • v) = remark34F (m, n)
  rw [remark34F_eq_neg_one_zpow, remark34F_eq_neg_one_zpow, two_nsmul, two_nsmul]
  let k : ℤ := m * v + u * n + 2 * u * v
  have hexp : (m + (u + u)) * (n + (v + v)) = m * n + (k + k) := by
    dsimp only [k]
    ring
  have hne : (-1 : ℂ) ≠ 0 := by norm_num
  have hk : (-1 : ℂ) ^ (k + k) = 1 := by
    rw [zpow_add₀ hne, ← mul_zpow, show (-1 : ℂ) * -1 = 1 by norm_num, one_zpow]
  rw [hexp, zpow_add₀ hne, hk, mul_one]

/-- `remark34F` is a Hermitian function on $\mathbb{Z}^2$. -/
theorem isHermitianFun_remark34F : IsHermitianFun remark34F :=
  isSignValued_remark34F.isHermitianFun_of_nsmulSubgroup_two isCosetConst_two_remark34F

/-- `remark34F` satisfies the symmetric Kac--Bernstein equation on $\mathbb{Z}^2$. -/
theorem isSymmetricKacBernstein_remark34F : IsSymmetricKacBernstein remark34F :=
  isSignValued_remark34F.isSymmetricKacBernstein_of_nsmulSubgroup_two isCosetConst_two_remark34F

/-- `remark34F` does not satisfy $f(x + y) = f(x) f(y)$ on $\mathbb{Z}^2$. -/
theorem not_mul_remark34F :
    ¬ ∀ x y : ℤ × ℤ, remark34F (x + y) = remark34F x * remark34F y := by
  intro hmul
  have h := hmul (1, 0) (0, 1)
  have hsum : ((1, 0) : ℤ × ℤ) + (0, 1) = (1, 1) := rfl
  rw [hsum, remark34F_eq_neg_one_zpow, remark34F_eq_neg_one_zpow, remark34F_eq_neg_one_zpow] at h
  norm_num at h

/-- In every representation $f(x) = \alpha(x) a(x) \exp(P(x))$ of `remark34F` on $\mathbb{Z}^2$
with a unit-circle character $\alpha$ and a $\pm 1$-valued function $a$, the real exponent $P$
vanishes identically and the sign factor $a$ cannot be multiplicative. -/
theorem not_mul_sign_factor_of_rep_remark34F {α a : ℤ × ℤ → ℂ} {P : ℤ × ℤ → ℝ}
    (hα : IsUnitCircleChar α) (ha : IsSignValued a)
    (hrep : ∀ x : ℤ × ℤ, remark34F x = α x * a x * Complex.exp (P x)) :
    (∀ x : ℤ × ℤ, P x = 0) ∧ ¬ ∀ x y : ℤ × ℤ, a (x + y) = a x * a y := by
  have hP0 : ∀ x : ℤ × ℤ, P x = 0 ∧ Complex.exp (P x : ℂ) = 1 := fun x ↦ by
    have hn : ‖α x * a x * Complex.exp (P x : ℂ)‖ = 1 := by
      rw [← hrep x]
      exact isSignValued_remark34F.norm_eq_one x
    exact eq_zero_and_cexp_eq_one_of_norm_eq_one (hα.norm_eq_one x) (ha.norm_eq_one x) hn
  refine ⟨fun x ↦ (hP0 x).1, fun ha_mul ↦ not_mul_remark34F fun x y ↦ ?_⟩
  have hprod : ∀ z : ℤ × ℤ, remark34F z = α z * a z := fun z ↦ by
    rw [hrep z, (hP0 z).2, mul_one]
  rw [hprod (x + y), hprod x, hprod y, hα.map_add, ha_mul]
  ring

end IntProdExample

/-! ### 5. Converse theorems for symmetric and support-subgroup representations -/

section ConverseTheorems

variable {X : Type*} [AddCommGroup X]

/-- Every function of the form $f(x) = \alpha(x) a(x) \exp(P(x))$, where $\alpha$ is a unit-circle
character, $a$ is a $\pm 1$-valued function constant on cosets of $X^{(2)}$, and $P$ satisfies the
parallelogram law, is non-vanishing, Hermitian, and satisfies the symmetric Kac--Bernstein
functional equation. -/
theorem isSymmetricKacBernstein_of_unitCircleChar_signValued_cosetConst_two
    {α a : X → ℂ} {P : X → ℝ}
    (hα : IsUnitCircleChar α) (ha : IsSignValued a)
    (ha_const : IsCosetConst (nsmulSubgroup X 2) a)
    (hP : FiniteDifference.IsParallelogramLaw P) :
    (∀ x : X, α x * a x * Complex.exp (P x) ≠ 0) ∧
      IsHermitianFun (fun x ↦ α x * a x * Complex.exp (P x)) ∧
      IsSymmetricKacBernstein (fun x ↦ α x * a x * Complex.exp (P x)) := by
  have hr0 : IsCosetConst (nsmulSubgroup X 2) (fun _ : X ↦ (0 : ℝ)) := isCosetConst_const _ 0
  have hfull := isHermitianFun_and_ne_zero_of_unitCircleChar_signValued_cosetConst_two
    hα hα ha ha ha_const ha_const hP hr0
  have hkb := isKacBernsteinPair_of_unitCircleChar_signValued_cosetConst_two
    hα hα ha ha ha_const ha_const ha.mul_self_eq_one hP hr0
  simp only [Complex.ofReal_zero, add_zero, sub_zero] at hfull hkb
  exact ⟨hfull.1, hfull.2.2.1, isSymmetricKacBernstein_iff_isKacBernsteinPair.mpr hkb⟩

/-- Let $G$ be a subgroup of $X$ such that $X / G$ contains no elements of order $2$, let
$s \in \{1, -1\}$, let $\alpha, \beta : X \to \mathbb{C}$ be unit-circle characters, let
$P : X \to \mathbb{R}$ satisfy the parallelogram law, and let $r \in \mathbb{R}$. If $f, g : X \to
\mathbb{C}$ equal $s \alpha(x) \exp(P(x) + r)$ and $s \beta(x) \exp(P(x) - r)$ on $G$ and vanish
outside $G$, then $f$ and $g$ are not identically zero, satisfy the Hermitian condition, and form a
Kac--Bernstein pair on $X$. -/
theorem isKacBernsteinPair_of_piecewise_subgroup_no_order_two
    {G : AddSubgroup X} (hG : ∀ q : X ⧸ G, addOrderOf q ≠ 2)
    {s : ℂ} (hs : s = 1 ∨ s = -1)
    {α β : X → ℂ} (hα : IsUnitCircleChar α) (hβ : IsUnitCircleChar β)
    {P : X → ℝ} (hP : FiniteDifference.IsParallelogramLaw P) (r : ℝ)
    {f g : X → ℂ}
    (hf_in : ∀ x ∈ G, f x = s * α x * Complex.exp (P x + r))
    (hf_out : ∀ x ∉ G, f x = 0)
    (hg_in : ∀ x ∈ G, g x = s * β x * Complex.exp (P x - r))
    (hg_out : ∀ x ∉ G, g x = 0) :
    (∃ x : X, f x ≠ 0) ∧ (∃ x : X, g x ≠ 0) ∧
      IsHermitianFun f ∧ IsHermitianFun g ∧ IsKacBernsteinPair f g := by
  have hs_sign : IsSignValued (fun _ : X ↦ s) := fun _ ↦ hs
  have hs_const : IsCosetConst (nsmulSubgroup X 2) (fun _ : X ↦ s) := isCosetConst_const _ s
  have hr_const : IsCosetConst (nsmulSubgroup X 2) (fun _ : X ↦ r) := isCosetConst_const _ r
  let F : X → ℂ := fun x ↦ α x * s * Complex.exp (P x + r)
  let H : X → ℂ := fun x ↦ β x * s * Complex.exp (P x - r)
  have hfF : ∀ x ∈ G, f x = F x := fun x hx ↦ by
    rw [hf_in x hx]
    dsimp only [F]
    ring
  have hgH : ∀ x ∈ G, g x = H x := fun x hx ↦ by
    rw [hg_in x hx]
    dsimp only [H]
    ring
  have hFH_props := isHermitianFun_and_ne_zero_of_unitCircleChar_signValued_cosetConst_two
    hα hβ hs_sign hs_sign hs_const hs_const hP hr_const
  have hFH_kb := isKacBernsteinPair_of_unitCircleChar_signValued_cosetConst_two
    hα hβ hs_sign hs_sign hs_const hs_const hs_sign.mul_self_eq_one hP hr_const
  have hno2 := (quotient_addOrderOf_ne_two_iff_mem_of_two_nsmul_mem G).mp hG
  refine ⟨⟨0, by rw [hfF 0 G.zero_mem]; exact hFH_props.1 0⟩,
    ⟨0, by rw [hgH 0 G.zero_mem]; exact hFH_props.2.1 0⟩, ?_, ?_, ?_⟩
  · rw [isHermitianFun_iff]
    intro x
    by_cases hx : x ∈ G
    · rw [hfF (-x) (G.neg_mem hx), hfF x hx]
      exact hFH_props.2.2.1 x
    · have hnx : -x ∉ G := fun hmem ↦ hx (by simpa using G.neg_mem hmem)
      rw [hf_out (-x) hnx, hf_out x hx, map_zero]
  · rw [isHermitianFun_iff]
    intro x
    by_cases hx : x ∈ G
    · rw [hgH (-x) (G.neg_mem hx), hgH x hx]
      exact hFH_props.2.2.2 x
    · have hnx : -x ∉ G := fun hmem ↦ hx (by simpa using G.neg_mem hmem)
      rw [hg_out (-x) hnx, hg_out x hx, map_zero]
  · rw [isKacBernsteinPair_iff]
    intro x y
    by_cases hxy : x ∈ G ∧ y ∈ G
    · rcases hxy with ⟨hx, hy⟩
      rw [hfF (x + y) (G.add_mem hx hy), hgH (x - y) (G.sub_mem hx hy),
        hfF x hx, hfF y hy, hgH x hx, hgH (-y) (G.neg_mem hy)]
      exact isKacBernsteinPair_iff.mp hFH_kb x y
    · have hrhs : f x * f y * g x * g (-y) = 0 := by
        by_cases hx : x ∈ G
        · have hy : y ∉ G := fun hyG ↦ hxy ⟨hx, hyG⟩
          rw [hf_out y hy, mul_zero, zero_mul, zero_mul]
        · rw [hf_out x hx, zero_mul, zero_mul, zero_mul]
      have hlhs : f (x + y) * g (x - y) = 0 := by
        by_cases hsum : x + y ∈ G
        · by_cases hdiff : x - y ∈ G
          · exfalso
            have h2x : 2 • x ∈ G := by
              convert G.add_mem hsum hdiff using 1
              rw [two_nsmul]
              abel
            have h2y : 2 • y ∈ G := by
              convert G.sub_mem hsum hdiff using 1
              rw [two_nsmul]
              abel
            exact hxy ⟨hno2 x h2x, hno2 y h2y⟩
          · rw [hg_out (x - y) hdiff, mul_zero]
        · rw [hf_out (x + y) hsum, zero_mul]
      rw [hlhs, hrhs]

/-- Opposite sign choices $s_1 = 1$ and $s_2 = -1$ on a support subgroup $G \le X$ never satisfy
the Kac--Bernstein functional equation, failing already at $x = y = 0 \in G$. -/
theorem not_isKacBernsteinPair_of_piecewise_opposite_signs
    {G : AddSubgroup X} {α β : X → ℂ} (hα : IsUnitCircleChar α) (hβ : IsUnitCircleChar β)
    {P : X → ℝ} (hP : FiniteDifference.IsParallelogramLaw P) (r : ℝ)
    {f g : X → ℂ}
    (hf_in : ∀ x ∈ G, f x = α x * Complex.exp (P x + r))
    (hg_in : ∀ x ∈ G, g x = -β x * Complex.exp (P x - r)) :
    ¬ IsKacBernsteinPair f g := by
  intro hkb
  have hf_val : f 0 = Complex.exp r := by
    rw [hf_in 0 G.zero_mem, hα.map_zero, one_mul, hP.apply_zero, Complex.ofReal_zero, zero_add]
  have hg_val : g 0 = -Complex.exp (-r : ℂ) := by
    rw [hg_in 0 G.zero_mem, hβ.map_zero, neg_one_mul, hP.apply_zero, Complex.ofReal_zero, zero_sub]
  have hf_ne : f 0 ≠ 0 := hf_val ▸ Complex.exp_ne_zero _
  have hg_ne : g 0 ≠ 0 := hg_val ▸ neg_ne_zero.mpr (Complex.exp_ne_zero _)
  have hprod := hkb.apply_zero_mul_eq_one_of_ne_zero hf_ne hg_ne
  rw [hf_val, hg_val, mul_neg, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero] at hprod
  norm_num at hprod

end ConverseTheorems

end Papers.arxiv_2102_01592
