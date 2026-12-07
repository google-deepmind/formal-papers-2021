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

public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Module.Injective
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Foundational Definitions and Character Extension for the Kac–Bernstein Functional Equation

This module develops the core algebraic and functional-equation definitions together with the
unit-circle character extension theorem for G. M. Feldman, *Solution of the Kac--Bernstein
functional equation on Abelian groups in the class of positive functions* (`arXiv:2102.01592v1`).

Given an additive commutative group $X$, we formalize:
1. The $n$-multiple image subgroup $X^{(n)} = \{n x \mid x \in X\}$
   (`Papers.arxiv_2102_01592.nsmulSubgroup`),
   its containment and surjectivity properties, parity coset memberships for $X^{(2)}$, and the
   characterizations of subgroups $G \le X$ whose quotient $X / G$ has no elements of order $2$.
2. Coset-constancy of functions $r : X \to \alpha$ with respect to a subgroup $H \le X$
   (`Papers.arxiv_2102_01592.IsCosetConst`), quotient factorization across $X / H$, monotonicity
  in $H$, and
   evenness/sum-difference invariance for $X^{(2)}$-coset-constant functions.
3. The asymmetric and symmetric Kac–Bernstein functional equations
   (`Papers.arxiv_2102_01592.IsKacBernsteinPair`,
  `Papers.arxiv_2102_01592.IsSymmetricKacBernstein`), algebraic closure
   under pointwise multiplication, division, and complex norm, and normalization at $0$.
4. Complex-valued Hermitian functions (`Papers.arxiv_2102_01592.IsHermitianFun`), unit-circle
   characters
   (`Papers.arxiv_2102_01592.IsUnitCircleChar`), and $\pm 1$-valued functions
  (`Papers.arxiv_2102_01592.IsSignValued`).
5. Unconditional extension of unit-circle characters from an arbitrary subgroup $H \le X$ to the
   ambient discrete abelian group $X$ (`Papers.arxiv_2102_01592.exists_isUnitCircleChar_extends`,
   `Papers.arxiv_2102_01592.exists_isUnitCircleChar_eq_on_subgroup`), proved in Lean with
  standard axioms via
   divisibility of $\mathbb{R} / \mathbb{Z}$ and Baer's criterion over $\mathbb{Z}$.

## Main declarations

* `Papers.arxiv_2102_01592.nsmulSubgroup`: the subgroup $X^{(n)} = \{n x \mid x \in X\}$ of an
  additive
  commutative group $X$.
* `Papers.arxiv_2102_01592.quotient_addOrderOf_ne_two_iff_two_nsmul_eq_zero`,
  `Papers.arxiv_2102_01592.quotient_addOrderOf_ne_two_iff_mem_of_two_nsmul_mem`,
  `Papers.arxiv_2102_01592.nsmulSubgroup_two_eq_top_of_quotient_addOrderOf_ne_two`:
  characterizations of
  quotients $X / G$ without elements of order $2$ and the implication $X^{(2)} = X \implies
  G^{(2)} = G$.
* `Papers.arxiv_2102_01592.IsCosetConst`: predicate that $r : X \to \alpha$ is constant on
  cosets of $H \le X$.
* `Papers.arxiv_2102_01592.IsKacBernsteinPair`: the Kac–Bernstein equation
  $f(x + y) g(x - y) = f(x) f(y) g(x) g(-y)$.
* `Papers.arxiv_2102_01592.IsSymmetricKacBernstein`: the symmetric Kac–Bernstein equation
  $f(x + y) f(x - y) = f(x)^2 f(y) f(-y)$.
* `Papers.arxiv_2102_01592.IsHermitianFun`: the Hermitian symmetry condition $f(-x) =
  \overline{f(x)}$.
* `Papers.arxiv_2102_01592.IsUnitCircleChar`: multiplicative characters $\alpha : X \to
  \mathbb{C}$ with
  $|\alpha(x)| = 1$.
* `Papers.arxiv_2102_01592.IsSignValued`: functions $a : X \to \mathbb{C}$ taking values in
  $\{1, -1\}$.
* `Papers.arxiv_2102_01592.exists_isUnitCircleChar_extends`,
  `Papers.arxiv_2102_01592.exists_isUnitCircleChar_eq_on_subgroup`: extension of unit-circle
  characters from
  any subgroup $H \le X$ to $X$.

## Source correspondence

* Section 1, `` — `Papers.arxiv_2102_01592.IsKacBernsteinPair`.
* Section 2 (opening paragraph) — `Papers.arxiv_2102_01592.nsmulSubgroup`,
  `Papers.arxiv_2102_01592.IsCosetConst`.
* Section 2, `` — `Papers.arxiv_2102_01592.IsSymmetricKacBernstein`.
* Section 3, `` — `Papers.arxiv_2102_01592.IsHermitianFun`.
* Section 3, `` and `` — `Papers.arxiv_2102_01592.IsUnitCircleChar`,
  `Papers.arxiv_2102_01592.IsSignValued`.
* Section 3 (character extension in the proof of ``) —
  `Papers.arxiv_2102_01592.exists_isUnitCircleChar_extends`,
  `Papers.arxiv_2102_01592.exists_isUnitCircleChar_eq_on_subgroup`.
* Section 3 (order-$2$-free quotient step in ``) —
  `Papers.arxiv_2102_01592.quotient_addOrderOf_ne_two_iff_two_nsmul_eq_zero`,
  `Papers.arxiv_2102_01592.quotient_addOrderOf_ne_two_iff_mem_of_two_nsmul_mem`,
  `Papers.arxiv_2102_01592.nsmulSubgroup_two_eq_top_of_quotient_addOrderOf_ne_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_01592

/-! ### 1. Multiple image subgroups $X^{(n)}$ and order-$2$-free quotients -/

section NsmulSubgroup

/-- The image subgroup $X^{(n)} = \{n x \mid x \in X\}$ of an additive commutative group $X$ under
multiplication by $n \in \mathbb{N}$. -/
def nsmulSubgroup (X : Type*) [AddCommGroup X] (n : ℕ) : AddSubgroup X :=
  (nsmulAddMonoidHom n).range

/-- Definitional unfolding of `nsmulSubgroup` as the range of `nsmulAddMonoidHom n`. -/
theorem nsmulSubgroup_def (X : Type*) [AddCommGroup X] (n : ℕ) :
    nsmulSubgroup X n = (nsmulAddMonoidHom n).range := rfl

section General

variable {X : Type*} [AddCommGroup X]

/-- An element $y \in X$ belongs to $X^{(n)}$ if and only if $n \cdot x = y$ for some $x \in X$. -/
@[simp, grind =]
theorem mem_nsmulSubgroup_iff {n : ℕ} {y : X} :
    y ∈ nsmulSubgroup X n ↔ ∃ x : X, n • x = y :=
  AddMonoidHom.mem_range

/-- Every scalar multiple $n \cdot x$ belongs to $X^{(n)}$. -/
theorem nsmul_mem_nsmulSubgroup (n : ℕ) (x : X) : n • x ∈ nsmulSubgroup X n :=
  mem_nsmulSubgroup_iff.mpr ⟨x, rfl⟩

/-- If $m \mid n$, then $X^{(n)} \le X^{(m)}$. -/
theorem nsmulSubgroup_dvd_le {m n : ℕ} (h : m ∣ n) :
    nsmulSubgroup X n ≤ nsmulSubgroup X m := by
  rcases h with ⟨k, rfl⟩
  intro y hy
  rcases mem_nsmulSubgroup_iff.mp hy with ⟨x, rfl⟩
  exact mem_nsmulSubgroup_iff.mpr ⟨k • x, (mul_nsmul' x m k).symm⟩

/-- The subgroup $X^{(n)}$ equals the whole group $X$ if and only if every element of $X$ is an
$n$-multiple. -/
theorem nsmulSubgroup_eq_top_iff {n : ℕ} :
    nsmulSubgroup X n = ⊤ ↔ ∀ x : X, ∃ y : X, n • y = x := by
  rw [AddSubgroup.eq_top_iff']
  simp only [mem_nsmulSubgroup_iff]

/-- The subgroup $X^{(n)}$ is trivial if and only if $n \cdot x = 0$ for every $x \in X$. -/
theorem nsmulSubgroup_eq_bot_iff {n : ℕ} :
    nsmulSubgroup X n = ⊥ ↔ ∀ x : X, n • x = 0 := by
  constructor
  · intro h x
    exact AddSubgroup.mem_bot.mp (h ▸ nsmul_mem_nsmulSubgroup n x)
  · intro h
    ext y
    simp [h, eq_comm]

/-- If $X^{(m)} = X$ and $X^{(n)} = X$, then $X^{(m n)} = X$. -/
theorem nsmulSubgroup_mul_eq_top {m n : ℕ} (hm : nsmulSubgroup X m = ⊤)
    (hn : nsmulSubgroup X n = ⊤) : nsmulSubgroup X (m * n) = ⊤ := by
  rw [nsmulSubgroup_eq_top_iff] at hm hn ⊢
  intro x
  obtain ⟨y, rfl⟩ := hm x
  obtain ⟨z, rfl⟩ := hn y
  exact ⟨z, mul_nsmul' z m n⟩

/-- If $X^{(2)} = X$, then $X^{(4)} = X$. -/
theorem nsmulSubgroup_four_eq_top_of_two (h : nsmulSubgroup X 2 = ⊤) :
    nsmulSubgroup X 4 = ⊤ :=
  nsmulSubgroup_mul_eq_top h h

/-- For any $x, y \in X$, the difference $(x + y) - (x - y) = 2 y$ belongs to $X^{(2)}$. -/
theorem add_sub_sub_mem_nsmulSubgroup_two (x y : X) :
    (x + y) - (x - y) ∈ nsmulSubgroup X 2 :=
  mem_nsmulSubgroup_iff.mpr ⟨y, by rw [two_nsmul]; abel⟩

/-- For any $x \in X$, the difference $x - (-x) = 2 x$ belongs to $X^{(2)}$. -/
theorem sub_neg_mem_nsmulSubgroup_two (x : X) : x - (-x) ∈ nsmulSubgroup X 2 :=
  mem_nsmulSubgroup_iff.mpr ⟨x, by rw [two_nsmul, sub_neg_eq_add]⟩

/-- For any $x \in X$, the difference $(-x) - x = 2(-x)$ belongs to $X^{(2)}$. -/
theorem neg_sub_mem_nsmulSubgroup_two (x : X) : -x - x ∈ nsmulSubgroup X 2 :=
  mem_nsmulSubgroup_iff.mpr ⟨-x, by rw [two_nsmul]; abel⟩

/-- For any $x, y \in X$, $x + y \in X^{(2)}$ if and only if $x - y \in X^{(2)}$. -/
theorem add_mem_nsmulSubgroup_two_iff_sub_mem {x y : X} :
    x + y ∈ nsmulSubgroup X 2 ↔ x - y ∈ nsmulSubgroup X 2 := by
  constructor <;> intro h
  · convert (nsmulSubgroup X 2).sub_mem h (nsmul_mem_nsmulSubgroup 2 y) using 1
    rw [two_nsmul]; abel
  · convert (nsmulSubgroup X 2).add_mem h (nsmul_mem_nsmulSubgroup 2 y) using 1
    rw [two_nsmul]; abel

end General

/-- The subgroup $X^{(4)}$ is contained in $X^{(2)}$. -/
theorem nsmulSubgroup_four_le_two (X : Type*) [AddCommGroup X] :
    nsmulSubgroup X 4 ≤ nsmulSubgroup X 2 :=
  nsmulSubgroup_dvd_le ⟨2, rfl⟩

/-- The $0$-multiple subgroup $X^{(0)}$ is the trivial subgroup. -/
@[simp]
theorem nsmulSubgroup_zero (X : Type*) [AddCommGroup X] :
    nsmulSubgroup X 0 = ⊥ := by
  ext y
  simp [eq_comm]

/-- The $1$-multiple subgroup $X^{(1)}$ is the whole group $X$. -/
@[simp]
theorem nsmulSubgroup_one (X : Type*) [AddCommGroup X] :
    nsmulSubgroup X 1 = ⊤ := by
  ext y
  simp

/-- The group of real numbers is $2$-divisible: $\mathbb{R}^{(2)} = \mathbb{R}$. -/
@[simp]
theorem nsmulSubgroup_real_two : nsmulSubgroup ℝ 2 = ⊤ := by
  rw [nsmulSubgroup_eq_top_iff]
  intro x
  refine ⟨x / 2, ?_⟩
  rw [two_nsmul]
  ring

/-- A pair $(x, y) \in X \times Y$ belongs to $(X \times Y)^{(n)}$ if and only if
$x \in X^{(n)}$ and $y \in Y^{(n)}$. -/
theorem mem_nsmulSubgroup_prod_iff {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {n : ℕ} {x : X} {y : Y} :
    (x, y) ∈ nsmulSubgroup (X × Y) n ↔ x ∈ nsmulSubgroup X n ∧ y ∈ nsmulSubgroup Y n := by
  simp only [mem_nsmulSubgroup_iff, Prod.exists, Prod.smul_mk, Prod.mk.injEq]
  exact ⟨fun ⟨a, b, ha, hb⟩ ↦ ⟨⟨a, ha⟩, ⟨b, hb⟩⟩, fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨a, b, ha, hb⟩⟩

section QuotientNoOrderTwo

variable {X : Type*} [AddCommGroup X]

/-- The quotient group $X / G$ contains no elements of additive order $2$ if and only if
$2 \cdot q = 0$ implies $q = 0$ for every $q \in X / G$. -/
theorem quotient_addOrderOf_ne_two_iff_two_nsmul_eq_zero (G : AddSubgroup X) :
    (∀ q : X ⧸ G, addOrderOf q ≠ 2) ↔ ∀ q : X ⧸ G, 2 • q = 0 → q = 0 := by
  constructor
  · intro hno q hq
    have hdvd : addOrderOf q ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hq
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exact AddMonoid.addOrderOf_eq_one_iff.mp h1
    · exact absurd h2 (hno q)
  · intro htor q hq2
    have hmul : 2 • q = 0 := by
      rw [← hq2]
      exact addOrderOf_nsmul_eq_zero q
    have hq0 : q = 0 := htor q hmul
    rw [hq0, addOrderOf_zero] at hq2
    omega

/-- The quotient group $X / G$ contains no elements of additive order $2$ if and only if
$2 \cdot x \in G$ implies $x \in G$ for every $x \in X$. -/
theorem quotient_addOrderOf_ne_two_iff_mem_of_two_nsmul_mem (G : AddSubgroup X) :
    (∀ q : X ⧸ G, addOrderOf q ≠ 2) ↔ ∀ x : X, 2 • x ∈ G → x ∈ G := by
  rw [quotient_addOrderOf_ne_two_iff_two_nsmul_eq_zero]
  constructor
  · intro h x hx
    have hmk : (QuotientAddGroup.mk x : X ⧸ G) = 0 := by
      apply h
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
      exact hx
    exact (QuotientAddGroup.eq_zero_iff x).mp hmk
  · intro h q hq
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hq
      exact (QuotientAddGroup.eq_zero_iff x).mpr (h x hq)

/-- If $X^{(2)} = X$ and the quotient $X / G$ contains no elements of order $2$, then the subgroup
$G$ also satisfies $G^{(2)} = G$. -/
theorem nsmulSubgroup_two_eq_top_of_quotient_addOrderOf_ne_two {G : AddSubgroup X}
    (hX : nsmulSubgroup X 2 = ⊤) (hG : ∀ q : X ⧸ G, addOrderOf q ≠ 2) :
    nsmulSubgroup G 2 = ⊤ := by
  have hmem := (quotient_addOrderOf_ne_two_iff_mem_of_two_nsmul_mem G).mp hG
  rw [nsmulSubgroup_eq_top_iff] at hX ⊢
  rintro ⟨g, hg⟩
  obtain ⟨x, hx⟩ := hX g
  have hxG : x ∈ G := hmem x (hx.symm ▸ hg)
  exact ⟨⟨x, hxG⟩, Subtype.ext hx⟩

end QuotientNoOrderTwo

end NsmulSubgroup

/-! ### 2. Coset-constancy with respect to an additive subgroup -/

section CosetConst

/-- A function $r : X \to \alpha$ on an additive commutative group $X$ is constant on each coset
of a subgroup $H \le X$ if $r(x) = r(y)$ whenever $x - y \in H$. -/
def IsCosetConst {X α : Type*} [AddCommGroup X] (H : AddSubgroup X) (r : X → α) : Prop :=
  ∀ x y : X, x - y ∈ H → r x = r y

/-- Definitional unfolding of `IsCosetConst`. -/
theorem isCosetConst_def {X α : Type*} [AddCommGroup X] (H : AddSubgroup X) (r : X → α) :
    IsCosetConst H r = (∀ x y : X, x - y ∈ H → r x = r y) := rfl

section Basic

variable {X α β : Type*} [AddCommGroup X]

/-- Unfolding characterization of `IsCosetConst` for rewriting and `grind`. -/
@[grind =]
theorem isCosetConst_iff {H : AddSubgroup X} {r : X → α} :
    IsCosetConst H r ↔ ∀ x y : X, x - y ∈ H → r x = r y := Iff.rfl

/-- If $r$ is constant on cosets of $H$ and $x - y \in H$, then $r(x) = r(y)$. -/
theorem IsCosetConst.eq_of_sub_mem {H : AddSubgroup X} {r : X → α}
    (hr : IsCosetConst H r) {x y : X} (hxy : x - y ∈ H) : r x = r y :=
  hr x y hxy

/-- Shifting the argument by an element $h \in H$ preserves an $H$-coset-constant function. -/
theorem IsCosetConst.apply_add_of_mem {H : AddSubgroup X} {r : X → α}
    (hr : IsCosetConst H r) (x : X) {h : X} (hh : h ∈ H) : r (x + h) = r x :=
  hr (x + h) x (by simpa using hh)

/-- Left-shifting the argument by $h \in H$ preserves an $H$-coset-constant function. -/
theorem IsCosetConst.apply_add_left_of_mem {H : AddSubgroup X} {r : X → α}
    (hr : IsCosetConst H r) {h : X} (hh : h ∈ H) (x : X) : r (h + x) = r x := by
  rw [add_comm]
  exact hr.apply_add_of_mem x hh

/-- Subtracting an element $h \in H$ preserves an $H$-coset-constant function. -/
theorem IsCosetConst.apply_sub_of_mem {H : AddSubgroup X} {r : X → α}
    (hr : IsCosetConst H r) (x : X) {h : X} (hh : h ∈ H) : r (x - h) = r x :=
  hr (x - h) x (by simpa using H.neg_mem hh)

/-- Every element of $H$ takes the value $r(0)$ under an $H$-coset-constant function $r$. -/
theorem IsCosetConst.apply_eq_zero_of_mem {H : AddSubgroup X} {r : X → α}
    (hr : IsCosetConst H r) {h : X} (hh : h ∈ H) : r h = r 0 :=
  hr h 0 (by simpa using hh)

/-- A function $r : X \to \alpha$ is constant on cosets of $H$ if and only if it is invariant
under translation by elements of $H$. -/
theorem isCosetConst_iff_add_mem {H : AddSubgroup X} {r : X → α} :
    IsCosetConst H r ↔ ∀ x h : X, h ∈ H → r (x + h) = r x := by
  refine ⟨fun hr x h hh ↦ hr.apply_add_of_mem x hh, fun h x y hxy ↦ ?_⟩
  simpa using h y (x - y) hxy

/-- A function $r : X \to \alpha$ is constant on cosets of $H$ if and only if it factors through
the canonical quotient projection $X \to X / H$. -/
theorem isCosetConst_iff_factors_quotient {H : AddSubgroup X} {r : X → α} :
    IsCosetConst H r ↔ ∃ q : X ⧸ H → α, ∀ x : X, r x = q (QuotientAddGroup.mk x) := by
  constructor
  · intro hr
    refine ⟨Quotient.lift r fun a b hab ↦ ?_, fun _ ↦ rfl⟩
    have hmem : -a + b ∈ H := QuotientAddGroup.leftRel_apply.mp hab
    exact hr a b (by convert H.neg_mem hmem using 1; abel)
  · rintro ⟨q, hq⟩ x y hxy
    rw [hq x, hq y]
    congr 1
    rw [QuotientAddGroup.eq]
    convert H.neg_mem hxy using 1
    abel

/-- Coset-constancy is contravariant in the subgroup: if $H_1 \le H_2$, every $H_2$-coset-constant
function is $H_1$-coset-constant. -/
theorem IsCosetConst.mono {H₁ H₂ : AddSubgroup X} {r : X → α}
    (hle : H₁ ≤ H₂) (hr : IsCosetConst H₂ r) : IsCosetConst H₁ r :=
  fun x y hxy ↦ hr x y (hle hxy)

/-- Coset-constancy with respect to $\top \le X$ is equivalent to global constancy on $X$. -/
@[simp]
theorem isCosetConst_top_iff_exists_const {r : X → α} :
    IsCosetConst (⊤ : AddSubgroup X) r ↔ ∃ c : α, ∀ x : X, r x = c :=
  ⟨fun hr ↦ ⟨r 0, fun x ↦ hr x 0 trivial⟩, fun ⟨_, hc⟩ x y _ ↦ (hc x).trans (hc y).symm⟩

/-- Every function on $X$ is constant on cosets of the trivial subgroup $\bot$. -/
@[simp]
theorem isCosetConst_bot (r : X → α) : IsCosetConst (⊥ : AddSubgroup X) r := by
  intro x y hxy
  rw [AddSubgroup.mem_bot, sub_eq_zero] at hxy
  rw [hxy]

/-- Every constant function on $X$ is constant on cosets of any subgroup $H \le X$. -/
theorem isCosetConst_const (H : AddSubgroup X) (c : α) : IsCosetConst H (fun _ ↦ c) :=
  fun _ _ _ ↦ rfl

/-- Post-composition preserves coset-constancy. -/
theorem IsCosetConst.comp {H : AddSubgroup X} {r : X → α}
    (hr : IsCosetConst H r) (φ : α → β) : IsCosetConst H (fun x ↦ φ (r x)) :=
  fun x y hxy ↦ congrArg φ (hr x y hxy)

/-- Pointwise addition preserves coset-constancy. -/
theorem IsCosetConst.add [Add α] {H : AddSubgroup X} {r₁ r₂ : X → α}
    (hr₁ : IsCosetConst H r₁) (hr₂ : IsCosetConst H r₂) :
    IsCosetConst H (fun x ↦ r₁ x + r₂ x) :=
  fun x y hxy ↦ congrArg₂ (· + ·) (hr₁ x y hxy) (hr₂ x y hxy)

/-- Pointwise subtraction preserves coset-constancy. -/
theorem IsCosetConst.sub [Sub α] {H : AddSubgroup X} {r₁ r₂ : X → α}
    (hr₁ : IsCosetConst H r₁) (hr₂ : IsCosetConst H r₂) :
    IsCosetConst H (fun x ↦ r₁ x - r₂ x) :=
  fun x y hxy ↦ congrArg₂ (· - ·) (hr₁ x y hxy) (hr₂ x y hxy)

/-- Pointwise negation preserves coset-constancy. -/
theorem IsCosetConst.neg [Neg α] {H : AddSubgroup X} {r : X → α}
    (hr : IsCosetConst H r) : IsCosetConst H (fun x ↦ -r x) :=
  fun x y hxy ↦ congrArg Neg.neg (hr x y hxy)

/-- Pointwise multiplication preserves coset-constancy. -/
theorem IsCosetConst.mul [Mul α] {H : AddSubgroup X} {r₁ r₂ : X → α}
    (hr₁ : IsCosetConst H r₁) (hr₂ : IsCosetConst H r₂) :
    IsCosetConst H (fun x ↦ r₁ x * r₂ x) :=
  fun x y hxy ↦ congrArg₂ (· * ·) (hr₁ x y hxy) (hr₂ x y hxy)

/-- Every function constant on cosets of $X^{(2)}$ is even. -/
theorem IsCosetConst.apply_neg_of_nsmulSubgroup_two {r : X → α}
    (hr : IsCosetConst (nsmulSubgroup X 2) r) (x : X) : r (-x) = r x :=
  hr (-x) x (neg_sub_mem_nsmulSubgroup_two x)

/-- Every function constant on cosets of $X^{(2)}$ takes equal values on $x + y$ and $x - y$. -/
theorem IsCosetConst.apply_add_eq_apply_sub_of_nsmulSubgroup_two {r : X → α}
    (hr : IsCosetConst (nsmulSubgroup X 2) r) (x y : X) : r (x + y) = r (x - y) :=
  hr (x + y) (x - y) (add_sub_sub_mem_nsmulSubgroup_two x y)

/-- Every function constant on cosets of $X^{(2)}$ maps $2 \cdot x$ to $r(0)$. -/
theorem IsCosetConst.apply_two_nsmul_eq_zero {r : X → α}
    (hr : IsCosetConst (nsmulSubgroup X 2) r) (x : X) : r (2 • x) = r 0 :=
  hr.apply_eq_zero_of_mem (nsmul_mem_nsmulSubgroup 2 x)

/-- Every function constant on cosets of $X^{(2)}$ is also constant on cosets of $X^{(4)}$. -/
theorem IsCosetConst.nsmulSubgroup_four_of_two {r : X → α}
    (hr : IsCosetConst (nsmulSubgroup X 2) r) : IsCosetConst (nsmulSubgroup X 4) r :=
  hr.mono (nsmulSubgroup_four_le_two X)

end Basic

end CosetConst

/-! ### 3. The Kac–Bernstein and symmetric Kac–Bernstein functional equations -/

section KacBernsteinEquations

/-- Two functions $f, g : X \to R$ on an additive commutative group $X$ satisfy the
Kac--Bernstein functional equation if $f(x + y) g(x - y) = f(x) f(y) g(x) g(-y)$ for all
$x, y \in X$. -/
def IsKacBernsteinPair {X R : Type*} [AddCommGroup X] [Mul R] (f g : X → R) : Prop :=
  ∀ x y : X, f (x + y) * g (x - y) = f x * f y * g x * g (-y)

/-- Definitional unfolding of `IsKacBernsteinPair`. -/
theorem isKacBernsteinPair_def {X R : Type*} [AddCommGroup X] [Mul R] (f g : X → R) :
    IsKacBernsteinPair f g =
      (∀ x y : X, f (x + y) * g (x - y) = f x * f y * g x * g (-y)) := rfl

/-- Unfolding characterization of `IsKacBernsteinPair`. -/
@[simp, grind =]
theorem isKacBernsteinPair_iff {X R : Type*} [AddCommGroup X] [Mul R] {f g : X → R} :
    IsKacBernsteinPair f g ↔
      ∀ x y : X, f (x + y) * g (x - y) = f x * f y * g x * g (-y) := Iff.rfl

/-- A function $f : X \to R$ on an additive commutative group $X$ satisfies the symmetric
Kac--Bernstein functional equation if $f(x + y) f(x - y) = f(x)^2 f(y) f(-y)$ for all
$x, y \in X$. -/
def IsSymmetricKacBernstein {X R : Type*} [AddCommGroup X] [Monoid R] (f : X → R) : Prop :=
  ∀ x y : X, f (x + y) * f (x - y) = f x ^ 2 * f y * f (-y)

/-- Definitional unfolding of `IsSymmetricKacBernstein`. -/
theorem isSymmetricKacBernstein_def {X R : Type*} [AddCommGroup X] [Monoid R] (f : X → R) :
    IsSymmetricKacBernstein f =
      (∀ x y : X, f (x + y) * f (x - y) = f x ^ 2 * f y * f (-y)) := rfl

/-- Unfolding characterization of `IsSymmetricKacBernstein` for `grind`. -/
@[grind =]
theorem isSymmetricKacBernstein_iff {X R : Type*} [AddCommGroup X] [Monoid R] {f : X → R} :
    IsSymmetricKacBernstein f ↔
      ∀ x y : X, f (x + y) * f (x - y) = f x ^ 2 * f y * f (-y) := Iff.rfl

section CommSemigroup

variable {X R : Type*} [AddCommGroup X] [CommSemigroup R]

/-- Pointwise multiplication of two Kac--Bernstein pairs over a commutative semigroup yields a
Kac--Bernstein pair. -/
theorem IsKacBernsteinPair.mul {f₁ g₁ f₂ g₂ : X → R}
    (h₁ : IsKacBernsteinPair f₁ g₁) (h₂ : IsKacBernsteinPair f₂ g₂) :
    IsKacBernsteinPair (fun x ↦ f₁ x * f₂ x) (fun x ↦ g₁ x * g₂ x) := by
  intro x y
  calc (f₁ (x + y) * f₂ (x + y)) * (g₁ (x - y) * g₂ (x - y))
      = (f₁ (x + y) * g₁ (x - y)) * (f₂ (x + y) * g₂ (x - y)) := by ac_rfl
    _ = (f₁ x * f₁ y * g₁ x * g₁ (-y)) * (f₂ x * f₂ y * g₂ x * g₂ (-y)) := by rw [h₁ x y, h₂ x y]
    _ = (f₁ x * f₂ x) * (f₁ y * f₂ y) * (g₁ x * g₂ x) * (g₁ (-y) * g₂ (-y)) := by ac_rfl

end CommSemigroup

section CommMonoid

variable {X R : Type*} [AddCommGroup X] [CommMonoid R]

/-- Over a commutative monoid, $f$ satisfies the symmetric Kac--Bernstein equation if and only if
$(f, f)$ is a Kac--Bernstein pair. -/
@[simp]
theorem isSymmetricKacBernstein_iff_isKacBernsteinPair {f : X → R} :
    IsSymmetricKacBernstein f ↔ IsKacBernsteinPair f f := by
  simp only [isSymmetricKacBernstein_iff, isKacBernsteinPair_iff, sq]
  refine forall₂_congr fun x y ↦ ?_
  have hrhs : f x * f x * f y * f (-y) = f x * f y * f x * f (-y) := by ac_rfl
  rw [hrhs]

/-- At the identity element $0 \in X$, any Kac--Bernstein pair over a commutative monoid satisfies
$f(0) g(0) = (f(0) g(0))^2$. -/
theorem IsKacBernsteinPair.apply_zero_mul_eq_sq {f g : X → R}
    (h : IsKacBernsteinPair f g) : f 0 * g 0 = (f 0 * g 0) ^ 2 := by
  have h0 := h 0 0
  simp only [add_zero, sub_zero, neg_zero] at h0
  calc f 0 * g 0 = f 0 * f 0 * g 0 * g 0 := h0
    _ = (f 0 * g 0) ^ 2 := by rw [sq]; ac_rfl

/-- Pointwise multiplication preserves solutions of the symmetric Kac--Bernstein equation over a
commutative monoid. -/
theorem IsSymmetricKacBernstein.mul {f₁ f₂ : X → R}
    (h₁ : IsSymmetricKacBernstein f₁) (h₂ : IsSymmetricKacBernstein f₂) :
    IsSymmetricKacBernstein (fun x ↦ f₁ x * f₂ x) := by
  rw [isSymmetricKacBernstein_iff_isKacBernsteinPair] at h₁ h₂ ⊢
  exact h₁.mul h₂

end CommMonoid

section CommGroupWithZero

variable {X R : Type*} [AddCommGroup X] [CommGroupWithZero R]

/-- Over a commutative group with zero, any Kac--Bernstein pair satisfies either
$f(0) g(0) = 0$ or $f(0) g(0) = 1$. -/
theorem IsKacBernsteinPair.apply_zero_mul_eq_zero_or_one {f g : X → R}
    (h : IsKacBernsteinPair f g) : f 0 * g 0 = 0 ∨ f 0 * g 0 = 1 := by
  by_cases h0 : f 0 * g 0 = 0
  · exact Or.inl h0
  · refine Or.inr ?_
    have hsq := h.apply_zero_mul_eq_sq
    rw [sq] at hsq
    exact (mul_left_cancel₀ h0 (by simpa using hsq)).symm

/-- Over a commutative group with zero, if $f(0) \ne 0$ and $g(0) \ne 0$, any Kac--Bernstein pair
satisfies $f(0) g(0) = 1$. -/
theorem IsKacBernsteinPair.apply_zero_mul_eq_one_of_ne_zero {f g : X → R}
    (h : IsKacBernsteinPair f g) (hf0 : f 0 ≠ 0) (hg0 : g 0 ≠ 0) :
    f 0 * g 0 = 1 :=
  (h.apply_zero_mul_eq_zero_or_one.resolve_left (mul_ne_zero hf0 hg0))

/-- Pointwise inversion preserves Kac--Bernstein pairs over a commutative group with zero. -/
theorem IsKacBernsteinPair.inv {f g : X → R} (h : IsKacBernsteinPair f g) :
    IsKacBernsteinPair (fun x ↦ (f x)⁻¹) (fun x ↦ (g x)⁻¹) := by
  intro x y
  calc (f (x + y))⁻¹ * (g (x - y))⁻¹
      = (f (x + y) * g (x - y))⁻¹ := by rw [mul_inv_rev, mul_comm]
    _ = (f x * f y * g x * g (-y))⁻¹ := by rw [h x y]
    _ = (f x)⁻¹ * (f y)⁻¹ * (g x)⁻¹ * (g (-y))⁻¹ := by
        simp only [mul_inv_rev]
        ac_rfl

/-- Pointwise division of two Kac--Bernstein pairs over a commutative group with zero yields a
Kac--Bernstein pair. -/
theorem IsKacBernsteinPair.div {f₁ g₁ f₂ g₂ : X → R}
    (h₁ : IsKacBernsteinPair f₁ g₁) (h₂ : IsKacBernsteinPair f₂ g₂) :
    IsKacBernsteinPair (fun x ↦ f₁ x / f₂ x) (fun x ↦ g₁ x / g₂ x) := by
  simpa only [div_eq_mul_inv] using h₁.mul h₂.inv

/-- Normalizing a Kac--Bernstein pair $(f, g)$ with $f(0) \ne 0$ and $g(0) \ne 0$ by dividing by
$f(0)$ and $g(0)$ yields a Kac--Bernstein pair taking the value $1$ at $0$. -/
theorem IsKacBernsteinPair.div_apply_zero {f g : X → R}
    (h : IsKacBernsteinPair f g) (hf0 : f 0 ≠ 0) (hg0 : g 0 ≠ 0) :
    IsKacBernsteinPair (fun x ↦ f x / f 0) (fun x ↦ g x / g 0) := by
  have h01 : f 0 * g 0 = 1 := h.apply_zero_mul_eq_one_of_ne_zero hf0 hg0
  intro x y
  calc (f (x + y) / f 0) * (g (x - y) / g 0)
      = (f (x + y) * g (x - y)) / (f 0 * g 0) := div_mul_div_comm _ _ _ _
    _ = f (x + y) * g (x - y) := by rw [h01, div_one]
    _ = f x * f y * g x * g (-y) := h x y
    _ = (f x * f y * g x * g (-y)) / ((f 0 * g 0) * (f 0 * g 0)) := by rw [h01, mul_one, div_one]
    _ = (f x / f 0) * (f y / f 0) * (g x / g 0) * (g (-y) / g 0) := by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ac_rfl

end CommGroupWithZero

section NormAndReal

variable {X : Type*} [AddCommGroup X]

/-- If $f, g : X \to \mathbb{C}$ satisfy the Kac--Bernstein equation, then their pointwise complex
norms $x \mapsto \|f(x)\|$ and $x \mapsto \|g(x)\|$ also satisfy the Kac--Bernstein equation. -/
theorem IsKacBernsteinPair.norm {f g : X → ℂ} (h : IsKacBernsteinPair f g) :
    IsKacBernsteinPair (fun x ↦ ‖f x‖) (fun x ↦ ‖g x‖) := by
  intro x y
  rw [← norm_mul, h x y, norm_mul, norm_mul, norm_mul]

/-- Casting a real-valued Kac--Bernstein pair to $\mathbb{C}$ yields a complex-valued
Kac--Bernstein pair. -/
theorem IsKacBernsteinPair.ofReal {f g : X → ℝ} (h : IsKacBernsteinPair f g) :
    IsKacBernsteinPair (fun x ↦ (f x : ℂ)) (fun x ↦ (g x : ℂ)) := by
  intro x y
  dsimp only
  exact_mod_cast h x y

end NormAndReal

end KacBernsteinEquations

/-! ### 4. Hermitian functions, unit-circle characters, and sign-valued functions -/

section HermitianAndCharacters

/-- A complex-valued function $f : X \to \mathbb{C}$ on an additive commutative group $X$ is
Hermitian if $f(-x) = \overline{f(x)}$ for all $x \in X$. -/
def IsHermitianFun {X : Type*} [AddCommGroup X] (f : X → ℂ) : Prop :=
  ∀ x : X, f (-x) = starRingEnd ℂ (f x)

/-- Definitional unfolding of `IsHermitianFun`. -/
theorem isHermitianFun_def {X : Type*} [AddCommGroup X] (f : X → ℂ) :
    IsHermitianFun f = (∀ x : X, f (-x) = starRingEnd ℂ (f x)) := rfl

/-- Unfolding characterization of `IsHermitianFun`. -/
@[simp, grind =]
theorem isHermitianFun_iff {X : Type*} [AddCommGroup X] {f : X → ℂ} :
    IsHermitianFun f ↔ ∀ x : X, f (-x) = starRingEnd ℂ (f x) := Iff.rfl

section HermitianProps

variable {X : Type*} [AddCommGroup X]

/-- Evaluation of the Hermitian symmetry relation $f(-x) = \overline{f(x)}$. -/
theorem IsHermitianFun.apply_neg {f : X → ℂ} (hf : IsHermitianFun f) (x : X) :
    f (-x) = starRingEnd ℂ (f x) :=
  hf x

/-- Every Hermitian function has even complex norm: $\|f(-x)\| = \|f(x)\|$. -/
theorem IsHermitianFun.norm_neg {f : X → ℂ} (hf : IsHermitianFun f) (x : X) :
    ‖f (-x)‖ = ‖f x‖ := by
  rw [hf x, Complex.norm_conj]

/-- For a Hermitian function $f$, the product $f(x) f(-x)$ equals $\|f(x)\|^2$. -/
theorem IsHermitianFun.mul_apply_neg_eq_norm_sq {f : X → ℂ} (hf : IsHermitianFun f) (x : X) :
    f x * f (-x) = (‖f x‖ ^ 2 : ℝ) := by
  rw [hf x, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- If $f$ is Hermitian and $\|f(x)\| = 1$, then $f(x) f(-x) = 1$. -/
theorem IsHermitianFun.mul_apply_neg_eq_one {f : X → ℂ} (hf : IsHermitianFun f) {x : X}
    (hx : ‖f x‖ = 1) : f x * f (-x) = 1 := by
  rw [hf.mul_apply_neg_eq_norm_sq, hx, one_pow, Complex.ofReal_one]

/-- For a Hermitian function $f$, the value $f(0)$ has zero imaginary part. -/
theorem IsHermitianFun.im_zero {f : X → ℂ} (hf : IsHermitianFun f) :
    (f 0).im = 0 := by
  have h0 : f 0 = starRingEnd ℂ (f 0) := by simpa using hf 0
  have him : (f 0).im = -(f 0).im := by
    simpa [Complex.conj_im] using congrArg Complex.im h0
  linarith

/-- For a Hermitian function $f$, the value $f(0)$ equals the coercion of its real part. -/
theorem IsHermitianFun.coe_re_zero {f : X → ℂ} (hf : IsHermitianFun f) :
    ((f 0).re : ℂ) = f 0 :=
  Complex.ext (by simp) (by simp [hf.im_zero])

/-- Pointwise multiplication preserves Hermitian functions. -/
theorem IsHermitianFun.mul {f g : X → ℂ} (hf : IsHermitianFun f) (hg : IsHermitianFun g) :
    IsHermitianFun (fun x ↦ f x * g x) := by
  intro x
  dsimp only
  rw [hf x, hg x, map_mul]

/-- Pointwise division preserves Hermitian functions. -/
theorem IsHermitianFun.div {f g : X → ℂ} (hf : IsHermitianFun f) (hg : IsHermitianFun g) :
    IsHermitianFun (fun x ↦ f x / g x) := by
  intro x
  dsimp only
  rw [hf x, hg x, map_div₀]

/-- Every real constant viewed as a function $X \to \mathbb{C}$ is Hermitian. -/
theorem isHermitianFun_const_real (c : ℝ) :
    IsHermitianFun (fun _ : X ↦ (c : ℂ)) := by
  intro _
  simp

/-- Every even real-valued function $u : X \to \mathbb{R}$ coerced into $\mathbb{C}$ is
Hermitian. -/
theorem isHermitianFun_ofReal_of_even {u : X → ℝ} (hu : ∀ x : X, u (-x) = u x) :
    IsHermitianFun (fun x ↦ (u x : ℂ)) := by
  intro x
  dsimp only
  rw [hu x, Complex.conj_ofReal]

/-- Dividing a Hermitian function $f$ by $f(0)$ preserves the Hermitian property. -/
theorem IsHermitianFun.div_apply_zero {f : X → ℂ} (hf : IsHermitianFun f) :
    IsHermitianFun (fun x ↦ f x / f 0) := by
  have hc : IsHermitianFun (fun _ : X ↦ f 0) := by
    simpa only [hf.coe_re_zero] using isHermitianFun_const_real (X := X) (f 0).re
  exact hf.div hc

end HermitianProps

/-- A function $\alpha : X \to \mathbb{C}$ on an additive commutative group $X$ is a unit-circle
character if $\alpha(x + y) = \alpha(x) \alpha(y)$ for all $x, y \in X$ and $\|\alpha(x)\| = 1$
for all $x \in X$. -/
def IsUnitCircleChar {X : Type*} [AddCommGroup X] (α : X → ℂ) : Prop :=
  (∀ x y : X, α (x + y) = α x * α y) ∧ ∀ x : X, ‖α x‖ = 1

/-- Definitional unfolding of `IsUnitCircleChar`. -/
theorem isUnitCircleChar_def {X : Type*} [AddCommGroup X] (α : X → ℂ) :
    IsUnitCircleChar α = ((∀ x y : X, α (x + y) = α x * α y) ∧ ∀ x : X, ‖α x‖ = 1) := rfl

/-- Unfolding characterization of `IsUnitCircleChar`. -/
@[simp, grind =]
theorem isUnitCircleChar_iff {X : Type*} [AddCommGroup X] {α : X → ℂ} :
    IsUnitCircleChar α ↔ (∀ x y : X, α (x + y) = α x * α y) ∧ ∀ x : X, ‖α x‖ = 1 := Iff.rfl

section UnitCircleCharProps

variable {X : Type*} [AddCommGroup X]

/-- Multiplicativity of a unit-circle character on sums. -/
theorem IsUnitCircleChar.map_add {α : X → ℂ} (hα : IsUnitCircleChar α) (x y : X) :
    α (x + y) = α x * α y :=
  hα.1 x y

/-- Unit-norm property $\|\alpha(x)\| = 1$ of a unit-circle character. -/
theorem IsUnitCircleChar.norm_eq_one {α : X → ℂ} (hα : IsUnitCircleChar α) (x : X) :
    ‖α x‖ = 1 :=
  hα.2 x

/-- Every value of a unit-circle character is nonzero. -/
theorem IsUnitCircleChar.ne_zero {α : X → ℂ} (hα : IsUnitCircleChar α) (x : X) :
    α x ≠ 0 := by
  intro h0
  have hn := hα.norm_eq_one x
  rw [h0, norm_zero] at hn
  exact zero_ne_one hn

/-- Every unit-circle character maps $0$ to $1$. -/
theorem IsUnitCircleChar.map_zero {α : X → ℂ} (hα : IsUnitCircleChar α) :
    α 0 = 1 := by
  have h0 : α 0 * α 0 = α 0 * 1 := by
    rw [mul_one, ← hα.map_add 0 0, add_zero]
  exact mul_left_cancel₀ (hα.ne_zero 0) h0

/-- Every unit-circle character maps $-x$ to $(\alpha(x))^{-1}$. -/
theorem IsUnitCircleChar.map_neg {α : X → ℂ} (hα : IsUnitCircleChar α) (x : X) :
    α (-x) = (α x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← hα.map_add, neg_add_cancel, hα.map_zero])

/-- Every unit-circle character maps $-x$ to the complex conjugate $\overline{\alpha(x)}$. -/
theorem IsUnitCircleChar.map_neg_eq_star {α : X → ℂ} (hα : IsUnitCircleChar α) (x : X) :
    α (-x) = starRingEnd ℂ (α x) := by
  rw [hα.map_neg]
  apply inv_eq_of_mul_eq_one_right
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hα.norm_eq_one, one_pow, Complex.ofReal_one]

/-- Every unit-circle character is a Hermitian function. -/
theorem IsUnitCircleChar.isHermitianFun {α : X → ℂ} (hα : IsUnitCircleChar α) :
    IsHermitianFun α :=
  hα.map_neg_eq_star

/-- Every unit-circle character maps $x - y$ to $\alpha(x) / \alpha(y)$. -/
theorem IsUnitCircleChar.map_sub {α : X → ℂ} (hα : IsUnitCircleChar α) (x y : X) :
    α (x - y) = α x / α y := by
  rw [sub_eq_add_neg, hα.map_add, hα.map_neg, div_eq_mul_inv]

/-- Every unit-circle character maps $n \cdot x$ to $\alpha(x)^n$ for $n \in \mathbb{N}$. -/
theorem IsUnitCircleChar.map_nsmul {α : X → ℂ} (hα : IsUnitCircleChar α) (n : ℕ) (x : X) :
    α (n • x) = α x ^ n := by
  induction n with
  | zero => rw [zero_nsmul, hα.map_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, hα.map_add, ih, pow_succ]

/-- Every unit-circle character maps $2 \cdot x$ to $\alpha(x)^2$. -/
theorem IsUnitCircleChar.map_two_nsmul {α : X → ℂ} (hα : IsUnitCircleChar α) (x : X) :
    α (2 • x) = α x ^ 2 :=
  hα.map_nsmul 2 x

/-- Any pair of unit-circle characters $(\alpha, \beta)$ satisfies the Kac--Bernstein functional
equation. -/
theorem IsUnitCircleChar.isKacBernsteinPair {α β : X → ℂ}
    (hα : IsUnitCircleChar α) (hβ : IsUnitCircleChar β) :
    IsKacBernsteinPair α β := by
  intro x y
  rw [hα.map_add, hβ.map_sub, hβ.map_neg, div_eq_mul_inv]
  ring

/-- The constant function $1$ is a unit-circle character on any additive commutative group $X$. -/
theorem isUnitCircleChar_const_one : IsUnitCircleChar (fun _ : X ↦ (1 : ℂ)) :=
  ⟨fun _ _ ↦ (mul_one 1).symm, fun _ ↦ norm_one⟩

/-- Pointwise multiplication of two unit-circle characters yields a unit-circle character. -/
theorem IsUnitCircleChar.mul {α β : X → ℂ}
    (hα : IsUnitCircleChar α) (hβ : IsUnitCircleChar β) :
    IsUnitCircleChar (fun x ↦ α x * β x) := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · dsimp only
    rw [hα.map_add, hβ.map_add]
    ring
  · dsimp only
    rw [norm_mul, hα.norm_eq_one, hβ.norm_eq_one, mul_one]

/-- Pointwise inversion of a unit-circle character yields a unit-circle character. -/
theorem IsUnitCircleChar.inv {α : X → ℂ} (hα : IsUnitCircleChar α) :
    IsUnitCircleChar (fun x ↦ (α x)⁻¹) := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · dsimp only
    rw [hα.map_add, mul_inv_rev, mul_comm]
  · dsimp only
    rw [norm_inv, hα.norm_eq_one, inv_one]

/-- Pointwise division of two unit-circle characters yields a unit-circle character. -/
theorem IsUnitCircleChar.div {α β : X → ℂ}
    (hα : IsUnitCircleChar α) (hβ : IsUnitCircleChar β) :
    IsUnitCircleChar (fun x ↦ α x / β x) := by
  simpa only [div_eq_mul_inv] using hα.mul hβ.inv

/-- Pointwise complex conjugation of a unit-circle character yields a unit-circle character. -/
theorem IsUnitCircleChar.conj {α : X → ℂ} (hα : IsUnitCircleChar α) :
    IsUnitCircleChar (fun x ↦ starRingEnd ℂ (α x)) := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · dsimp only
    rw [hα.map_add, (starRingEnd ℂ).map_mul]
  · dsimp only
    rw [Complex.norm_conj, hα.norm_eq_one]

/-- Precomposing a unit-circle character with an additive group homomorphism yields a unit-circle
character. -/
theorem IsUnitCircleChar.comp_addMonoidHom {Y : Type*} [AddCommGroup Y] {α : X → ℂ}
    (hα : IsUnitCircleChar α) (φ : Y →+ X) :
    IsUnitCircleChar (fun y ↦ α (φ y)) :=
  ⟨fun y₁ y₂ ↦ by dsimp only; rw [φ.map_add, hα.map_add], fun y ↦ hα.norm_eq_one (φ y)⟩

end UnitCircleCharProps

/-- A function $a : X \to \mathbb{C}$ is sign-valued if $a(x) \in \{1, -1\}$ for every $x \in X$. -/
def IsSignValued {X : Type*} (a : X → ℂ) : Prop :=
  ∀ x : X, a x = 1 ∨ a x = -1

/-- Definitional unfolding of `IsSignValued`. -/
theorem isSignValued_def {X : Type*} (a : X → ℂ) :
    IsSignValued a = (∀ x : X, a x = 1 ∨ a x = -1) := rfl

/-- Unfolding characterization of `IsSignValued`. -/
@[simp, grind =]
theorem isSignValued_iff {X : Type*} {a : X → ℂ} :
    IsSignValued a ↔ ∀ x : X, a x = 1 ∨ a x = -1 := Iff.rfl

section SignValuedProps

variable {X : Type*}

/-- Every sign-valued function satisfies $a(x)^2 = 1$ pointwise. -/
theorem IsSignValued.sq_eq_one {a : X → ℂ} (ha : IsSignValued a) (x : X) :
    a x ^ 2 = 1 := by
  rcases ha x with h | h <;> simp [h]

/-- Every sign-valued function satisfies $a(x) a(x) = 1$ pointwise. -/
theorem IsSignValued.mul_self_eq_one {a : X → ℂ} (ha : IsSignValued a) (x : X) :
    a x * a x = 1 := by
  simpa [sq] using ha.sq_eq_one x

/-- A complex-valued function $a : X \to \mathbb{C}$ is sign-valued if and only if $a(x)^2 = 1$
for all $x \in X$. -/
theorem isSignValued_iff_sq_eq_one {a : X → ℂ} :
    IsSignValued a ↔ ∀ x : X, a x ^ 2 = 1 :=
  ⟨fun ha x ↦ ha.sq_eq_one x, fun h x ↦ sq_eq_one_iff.mp (h x)⟩

/-- Every sign-valued function has unit norm $\|a(x)\| = 1$ pointwise. -/
theorem IsSignValued.norm_eq_one {a : X → ℂ} (ha : IsSignValued a) (x : X) :
    ‖a x‖ = 1 := by
  rcases ha x with h | h <;> simp [h]

/-- Every sign-valued function is nowhere vanishing. -/
theorem IsSignValued.ne_zero {a : X → ℂ} (ha : IsSignValued a) (x : X) :
    a x ≠ 0 := by
  rcases ha x with h | h <;> simp [h]

/-- Every sign-valued function is invariant under complex conjugation. -/
theorem IsSignValued.star_eq_self {a : X → ℂ} (ha : IsSignValued a) (x : X) :
    starRingEnd ℂ (a x) = a x := by
  rcases ha x with h | h <;> simp [h]

/-- Every sign-valued function is equal to its own multiplicative inverse. -/
theorem IsSignValued.inv_eq_self {a : X → ℂ} (ha : IsSignValued a) (x : X) :
    (a x)⁻¹ = a x := by
  rcases ha x with h | h <;> simp [h]

/-- Pointwise multiplication preserves sign-valued functions. -/
theorem IsSignValued.mul {a b : X → ℂ} (ha : IsSignValued a) (hb : IsSignValued b) :
    IsSignValued (fun x ↦ a x * b x) :=
  isSignValued_iff_sq_eq_one.mpr fun x ↦ by
    rw [mul_pow, ha.sq_eq_one, hb.sq_eq_one, mul_one]

/-- Pointwise division preserves sign-valued functions. -/
theorem IsSignValued.div {a b : X → ℂ} (ha : IsSignValued a) (hb : IsSignValued b) :
    IsSignValued (fun x ↦ a x / b x) :=
  isSignValued_iff_sq_eq_one.mpr fun x ↦ by
    rw [div_pow, ha.sq_eq_one, hb.sq_eq_one, div_one]

/-- Pointwise negation preserves sign-valued functions. -/
theorem IsSignValued.neg {a : X → ℂ} (ha : IsSignValued a) :
    IsSignValued (fun x ↦ -a x) :=
  isSignValued_iff_sq_eq_one.mpr fun x ↦ by
    rw [neg_sq, ha.sq_eq_one]

/-- The constant function $1$ is sign-valued. -/
theorem isSignValued_const_one : IsSignValued (fun _ : X ↦ (1 : ℂ)) :=
  fun _ ↦ Or.inl rfl

/-- The constant function $-1$ is sign-valued. -/
theorem isSignValued_const_neg_one : IsSignValued (fun _ : X ↦ (-1 : ℂ)) :=
  fun _ ↦ Or.inr rfl

/-- Any sign-valued function constant on cosets of $X^{(2)}$ is Hermitian. -/
theorem IsSignValued.isHermitianFun_of_nsmulSubgroup_two [AddCommGroup X] {a : X → ℂ}
    (ha : IsSignValued a) (hc : IsCosetConst (nsmulSubgroup X 2) a) :
    IsHermitianFun a := by
  intro x
  rw [hc.apply_neg_of_nsmulSubgroup_two x, ha.star_eq_self x]

/-- Any sign-valued function constant on cosets of $X^{(2)}$ satisfies $a(x + y) a(x - y) = 1$. -/
theorem IsSignValued.mul_add_sub_eq_one_of_nsmulSubgroup_two [AddCommGroup X] {a : X → ℂ}
    (ha : IsSignValued a) (hc : IsCosetConst (nsmulSubgroup X 2) a) (x y : X) :
    a (x + y) * a (x - y) = 1 := by
  rw [hc.apply_add_eq_apply_sub_of_nsmulSubgroup_two x y, ha.mul_self_eq_one]

/-- Any sign-valued function constant on cosets of $X^{(2)}$ satisfies the symmetric
Kac--Bernstein equation. -/
theorem IsSignValued.isSymmetricKacBernstein_of_nsmulSubgroup_two [AddCommGroup X] {a : X → ℂ}
    (ha : IsSignValued a) (hc : IsCosetConst (nsmulSubgroup X 2) a) :
    IsSymmetricKacBernstein a := by
  rw [isSymmetricKacBernstein_iff]
  intro x y
  rw [ha.mul_add_sub_eq_one_of_nsmulSubgroup_two hc, ha.sq_eq_one, one_mul,
    hc.apply_neg_of_nsmulSubgroup_two, ha.mul_self_eq_one]

end SignValuedProps

end HermitianAndCharacters

/-! ### 5. Extension of unit-circle characters on discrete abelian groups -/

section CharacterExtension

private lemma baer_int_of_divisible (A : Type*) [AddCommGroup A] [DivisibleBy A ℤ] :
    Module.Baer ℤ A := fun I g ↦ by
  rcases IsPrincipalIdealRing.principal I with ⟨m, rfl⟩
  obtain rfl | hm := eq_or_ne m 0
  · refine ⟨0, fun n hn ↦ ?_⟩
    rw [Submodule.span_zero_singleton] at hn
    subst hn
    exact (map_zero g).symm
  · let gₘ := g ⟨m, Submodule.subset_span (Set.mem_singleton m)⟩
    refine ⟨LinearMap.toSpanSingleton ℤ A (DivisibleBy.div gₘ m), fun n hn ↦ ?_⟩
    rcases Submodule.mem_span_singleton.mp hn with ⟨k, rfl⟩
    rw [map_zsmul, LinearMap.toSpanSingleton_apply, DivisibleBy.div_cancel gₘ hm,
      ← map_zsmul g, SetLike.mk_smul_mk]

/-- Every multiplicative unit-norm function $p : H \to \mathbb{C}$ defined on a subgroup $H$ of an
additive commutative group $X$ extends to a unit-circle character $\alpha : X \to \mathbb{C}$. -/
theorem exists_isUnitCircleChar_extends {X : Type*} [AddCommGroup X] (H : AddSubgroup X)
    {p : H → ℂ} (hp_add : ∀ u v : H, p (u + v) = p u * p v) (hp_norm : ∀ u : H, ‖p u‖ = 1) :
    ∃ α : X → ℂ, IsUnitCircleChar α ∧ ∀ u : H, α u = p u := by
  have hp_char : IsUnitCircleChar p := ⟨hp_add, hp_norm⟩
  let e : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  have he_symm_one : e.symm 1 = 0 := by
    apply e.injective
    rw [e.apply_symm_apply, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zero]
  have he_symm_mul : ∀ z w : Circle, e.symm (z * w) = e.symm z + e.symm w := by
    intro z w
    apply e.injective
    rw [e.apply_symm_apply, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add,
      ← AddCircle.homeomorphCircle_apply one_ne_zero,
      ← AddCircle.homeomorphCircle_apply one_ne_zero,
      e.apply_symm_apply, e.apply_symm_apply]
  let p' : H → Circle := fun u ↦ ⟨p u, mem_sphere_zero_iff_norm.mpr (hp_norm u)⟩
  have hp'_val : ∀ u : H, (p' u : ℂ) = p u := fun _ ↦ rfl
  have hp'_zero : p' 0 = 1 := Circle.ext (by rw [hp'_val, Circle.coe_one, hp_char.map_zero])
  have hp'_add : ∀ u v : H, p' (u + v) = p' u * p' v := fun u v ↦
    Circle.ext (by rw [hp'_val, Circle.coe_mul, hp'_val, hp'_val, hp_add u v])
  let φ₀ : H →+ AddCircle (1 : ℝ) :=
    { toFun := fun u ↦ e.symm (p' u)
      map_zero' := by rw [hp'_zero, he_symm_one]
      map_add' := fun u v ↦ by rw [hp'_add, he_symm_mul] }
  have hbaer : Module.Baer ℤ (AddCircle (1 : ℝ)) := baer_int_of_divisible (AddCircle (1 : ℝ))
  obtain ⟨φ, hφ⟩ := hbaer.extension_property_addMonoidHom H.subtype H.subtype_injective φ₀
  refine ⟨fun x ↦ (AddCircle.toCircle (φ x) : ℂ), ⟨?_, ?_⟩, ?_⟩
  · intro x y
    dsimp only
    rw [map_add, AddCircle.toCircle_add, Circle.coe_mul]
  · intro x
    exact Circle.norm_coe (AddCircle.toCircle (φ x))
  · intro u
    have hφu : φ u = e.symm (p' u) := DFunLike.congr_fun hφ u
    have hcirc : AddCircle.toCircle (φ u) = p' u := by
      rw [hφu, ← AddCircle.homeomorphCircle_apply one_ne_zero]
      exact e.apply_symm_apply (p' u)
    exact (congrArg (fun z : Circle ↦ (z : ℂ)) hcirc).trans (hp'_val u)

/-- Every function $p : X \to \mathbb{C}$ on an additive commutative group $X$ whose restriction
to a subgroup $H \le X$ is multiplicative and has unit norm agrees on $H$ with a global
unit-circle character $\alpha : X \to \mathbb{C}$. -/
theorem exists_isUnitCircleChar_eq_on_subgroup {X : Type*} [AddCommGroup X] (H : AddSubgroup X)
    {p : X → ℂ} (hp_add : ∀ x y : X, x ∈ H → y ∈ H → p (x + y) = p x * p y)
    (hp_norm : ∀ x : X, x ∈ H → ‖p x‖ = 1) :
    ∃ α : X → ℂ, IsUnitCircleChar α ∧ ∀ x ∈ H, α x = p x := by
  obtain ⟨α, hα, hα_eq⟩ := exists_isUnitCircleChar_extends H
    (p := fun u : H ↦ p u) (fun u v ↦ hp_add u v u.2 v.2) (fun u ↦ hp_norm u u.2)
  exact ⟨α, hα, fun x hx ↦ hα_eq ⟨x, hx⟩⟩

end CharacterExtension

end Papers.arxiv_2102_01592
