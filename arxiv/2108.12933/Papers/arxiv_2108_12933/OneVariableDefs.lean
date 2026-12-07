module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khodr Shamseddine, "On the analyticity of
   WLUD^\infty functions of one variable and WLUD^\infty functions of several variables in a
   complete non-Archimedean valued field", arXiv:2108.12933 (v2),
   https://arxiv.org/abs/2108.12933. Original paper copyright (c) 2021 Khodr Shamseddine,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Topology.Order.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Order.Field

/-!
# One-Variable Ordered-Field Differentiability and Weak Local Uniform Differentiability

This module defines one-variable ordered-field differentiability (`HasOrderedDerivAt`,
`IsOrderedDiffAt`, `orderedDeriv`), iterated ordered derivatives (`iterOrderedDeriv`,
`HasIterOrderedDerivOn`, `HasIterOrderedDerivInftyOn`, `taylorPoly`), and weak local uniform
differentiability (`IsWLUDAt`, `IsWLUDOn`, `IsWLUDOrderWithRadiusAt`, `IsWLUDOrderAt`,
`IsWLUDOrderOn`, `IsWLUDInftyAt`, `IsWLUDInftyOn`) over a linearly ordered field `𝒩`, together
with foundational derivative rules, polynomial/rational closed forms, and topological slope
characterizations, following Khodr Shamseddine, *On the analyticity of $\mathrm{WLUD}^\infty$
functions of one variable and $\mathrm{WLUD}^\infty$ functions of several variables in a complete
non-Archimedean valued field* (`arXiv:2108.12933v2`).

## Main declarations

* `Nonarchimedean.HasOrderedDerivAt`, `Nonarchimedean.IsOrderedDiffAt`,
  `Nonarchimedean.orderedDeriv`: pointwise ordered-field differentiability and derivative, with
  uniqueness (`Nonarchimedean.HasOrderedDerivAt.unique`), continuity
  (`Nonarchimedean.HasOrderedDerivAt.continuousAt`), slope-limit characterization
  (`Nonarchimedean.hasOrderedDerivAt_iff_tendsto_slope`), and algebraic/chain/polynomial rules.
* `Nonarchimedean.iterOrderedDeriv`, `Nonarchimedean.HasIterOrderedDerivOn`,
  `Nonarchimedean.HasIterOrderedDerivInftyOn`, `Nonarchimedean.taylorPoly`: iterated derivatives,
  $k$-fold differentiability on subsets, and order-$k$ Taylor polynomials, including closed formulas
  on powers, polynomials (`Polynomial.iterOrderedDeriv_eval`), and `(1 - x)⁻¹`
  (`Nonarchimedean.iterOrderedDeriv_inv_one_sub`).
* `Nonarchimedean.IsWLUDAt`, `Nonarchimedean.IsWLUDOn`,
  `Nonarchimedean.IsWLUDOrderWithRadiusAt`, `Nonarchimedean.IsWLUDOrderAt`,
  `Nonarchimedean.IsWLUDOrderOn`, `Nonarchimedean.IsWLUDInftyAt`,
  `Nonarchimedean.IsWLUDInftyOn`: weak local uniform differentiability of first, $k$-th, and
  infinite order at a point and on open sets.

## Source correspondence

* Section 2, Definition 1 (unlabelled): `Nonarchimedean.IsWLUDAt`, `Nonarchimedean.IsWLUDOn`.
* Section 2, Definition 2 (``): `Nonarchimedean.IsWLUDOrderWithRadiusAt`,
  `Nonarchimedean.IsWLUDOrderAt`, `Nonarchimedean.IsWLUDOrderOn`,
  `Nonarchimedean.IsWLUDInftyAt`, `Nonarchimedean.IsWLUDInftyOn`.

## Formalization Notes

None.
-/


@[expose] public section

namespace Papers.arxiv_2108_12933

namespace Nonarchimedean

/-! ### 1. Ordered-field differentiability and iterated derivatives -/

section OrderedDefs

variable {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩]

/-- A function `f : 𝒩 → 𝒩` over a linearly ordered field `𝒩` has ordered derivative `d` at `x₀`
if for every `ε > 0` there exists `δ > 0` such that `|f x - f x₀ - d * (x - x₀)| ≤ ε * |x - x₀|`
whenever `|x - x₀| < δ`. -/
def HasOrderedDerivAt (f : 𝒩 → 𝒩) (d x₀ : 𝒩) : Prop :=
  ∀ ε : 𝒩, 0 < ε → ∃ δ : 𝒩, 0 < δ ∧
    ∀ x : 𝒩, |x - x₀| < δ → |f x - f x₀ - d * (x - x₀)| ≤ ε * |x - x₀|

theorem hasOrderedDerivAt_def (f : 𝒩 → 𝒩) (d x₀ : 𝒩) :
    HasOrderedDerivAt f d x₀ ↔
      ∀ ε : 𝒩, 0 < ε → ∃ δ : 𝒩, 0 < δ ∧
        ∀ x : 𝒩, |x - x₀| < δ → |f x - f x₀ - d * (x - x₀)| ≤ ε * |x - x₀| :=
  Iff.rfl

/-- A function `f : 𝒩 → 𝒩` is ordered-differentiable at `x₀` if it admits some ordered derivative
`d` at `x₀`. -/
def IsOrderedDiffAt (f : 𝒩 → 𝒩) (x₀ : 𝒩) : Prop :=
  ∃ d : 𝒩, HasOrderedDerivAt f d x₀

theorem isOrderedDiffAt_def (f : 𝒩 → 𝒩) (x₀ : 𝒩) :
    IsOrderedDiffAt f x₀ ↔ ∃ d : 𝒩, HasOrderedDerivAt f d x₀ :=
  Iff.rfl

/-- The ordered derivative of `f : 𝒩 → 𝒩` at `x₀`, defaulting to `0` when `f` is not
ordered-differentiable at `x₀`. -/
noncomputable def orderedDeriv (f : 𝒩 → 𝒩) (x₀ : 𝒩) : 𝒩 := by
  classical exact if h : IsOrderedDiffAt f x₀ then h.choose else 0

theorem orderedDeriv_def (f : 𝒩 → 𝒩) (x₀ : 𝒩) :
    orderedDeriv f x₀ = by classical exact if h : IsOrderedDiffAt f x₀ then h.choose else 0 :=
  rfl

/-- A function with an ordered derivative `d` at `x₀` is ordered-differentiable at `x₀`. -/
theorem HasOrderedDerivAt.isOrderedDiffAt {f : 𝒩 → 𝒩} {d x₀ : 𝒩}
    (h : HasOrderedDerivAt f d x₀) : IsOrderedDiffAt f x₀ :=
  ⟨d, h⟩

/-- If `f` is ordered-differentiable at `x₀`, then `orderedDeriv f x₀` is an ordered derivative of
`f` at `x₀`. -/
theorem IsOrderedDiffAt.hasOrderedDerivAt {f : 𝒩 → 𝒩} {x₀ : 𝒩}
    (h : IsOrderedDiffAt f x₀) : HasOrderedDerivAt f (orderedDeriv f x₀) x₀ := by
  classical
  have heq : orderedDeriv f x₀ = h.choose := by
    rw [orderedDeriv_def]
    exact dite_eq_left h
  rw [heq]
  exact h.choose_spec

/-- When `f` is not ordered-differentiable at `x₀`, `orderedDeriv f x₀ = 0`. -/
theorem orderedDeriv_eq_zero_of_not_isOrderedDiffAt {f : 𝒩 → 𝒩} {x₀ : 𝒩}
    (h : ¬ IsOrderedDiffAt f x₀) : orderedDeriv f x₀ = 0 := by
  classical
  rw [orderedDeriv_def]
  exact dite_eq_right h

end OrderedDefs

section IterDefs

variable {𝒩 : Type*}

/-- The `j`-th iterated ordered derivative `f^{(j)}` of `f : 𝒩 → 𝒩`. -/
noncomputable def iterOrderedDeriv [Field 𝒩] [LinearOrder 𝒩] : ℕ → (𝒩 → 𝒩) → (𝒩 → 𝒩)
  | 0, f => f
  | j + 1, f => orderedDeriv (iterOrderedDeriv j f)

@[simp, grind =]
theorem iterOrderedDeriv_zero [Field 𝒩] [LinearOrder 𝒩] (f : 𝒩 → 𝒩) :
    iterOrderedDeriv 0 f = f :=
  rfl

@[simp high, grind =]
theorem iterOrderedDeriv_one [Field 𝒩] [LinearOrder 𝒩] (f : 𝒩 → 𝒩) :
    iterOrderedDeriv 1 f = orderedDeriv f :=
  rfl

@[simp, grind =]
theorem iterOrderedDeriv_succ [Field 𝒩] [LinearOrder 𝒩] (j : ℕ) (f : 𝒩 → 𝒩) :
    iterOrderedDeriv (j + 1) f = orderedDeriv (iterOrderedDeriv j f) :=
  rfl

/-- Addition law `f^{(a + b)} = (f^{(b)})^{(a)}` for iterated ordered derivatives. -/
@[simp, grind =]
theorem iterOrderedDeriv_add [Field 𝒩] [LinearOrder 𝒩] (a b : ℕ) (f : 𝒩 → 𝒩) :
    iterOrderedDeriv (a + b) f = iterOrderedDeriv a (iterOrderedDeriv b f) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_add, iterOrderedDeriv_succ, iterOrderedDeriv_succ, ih]

theorem iterOrderedDeriv_succ_right [Field 𝒩] [LinearOrder 𝒩] (j : ℕ) (f : 𝒩 → 𝒩) :
    iterOrderedDeriv (j + 1) f = iterOrderedDeriv j (orderedDeriv f) :=
  iterOrderedDeriv_add j 1 f

/-- `HasIterOrderedDerivOn k f Ω` states that `f` is `k` times ordered-differentiable on `Ω`, i.e.
for every `j < k` and `x ∈ Ω`, the `j`-th iterated derivative `iterOrderedDeriv j f` is
ordered-differentiable at `x`. -/
def HasIterOrderedDerivOn [Field 𝒩] [LinearOrder 𝒩] (k : ℕ) (f : 𝒩 → 𝒩) (Ω : Set 𝒩) : Prop :=
  ∀ j < k, ∀ x ∈ Ω, IsOrderedDiffAt (iterOrderedDeriv j f) x

theorem hasIterOrderedDerivOn_def [Field 𝒩] [LinearOrder 𝒩] (k : ℕ) (f : 𝒩 → 𝒩) (Ω : Set 𝒩) :
    HasIterOrderedDerivOn k f Ω ↔
      ∀ j < k, ∀ x ∈ Ω, IsOrderedDiffAt (iterOrderedDeriv j f) x :=
  Iff.rfl

@[simp]
theorem hasIterOrderedDerivOn_zero [Field 𝒩] [LinearOrder 𝒩] (f : 𝒩 → 𝒩) (Ω : Set 𝒩) :
    HasIterOrderedDerivOn 0 f Ω :=
  fun _ hj ↦ absurd hj (Nat.not_lt_zero _)

@[simp]
theorem hasIterOrderedDerivOn_one_iff [Field 𝒩] [LinearOrder 𝒩] {f : 𝒩 → 𝒩} {Ω : Set 𝒩} :
    HasIterOrderedDerivOn 1 f Ω ↔ ∀ x ∈ Ω, IsOrderedDiffAt f x :=
  ⟨fun h x hx ↦ h 0 Nat.zero_lt_one x hx,
    fun h j hj x hx ↦ by
      obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
      exact h x hx⟩

theorem hasIterOrderedDerivOn_succ_iff [Field 𝒩] [LinearOrder 𝒩] {k : ℕ} {f : 𝒩 → 𝒩}
    {Ω : Set 𝒩} :
    HasIterOrderedDerivOn (k + 1) f Ω ↔
      HasIterOrderedDerivOn k f Ω ∧ ∀ x ∈ Ω, IsOrderedDiffAt (iterOrderedDeriv k f) x :=
  ⟨fun h ↦ ⟨fun j hj ↦ h j (Nat.lt_succ_of_lt hj), h k (Nat.lt_succ_self k)⟩,
    fun ⟨hk, hlast⟩ j hj ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hk j hlt
      · exact hlast⟩

theorem HasIterOrderedDerivOn.mono [Field 𝒩] [LinearOrder 𝒩] {k : ℕ} {f : 𝒩 → 𝒩}
    {Ω₁ Ω₂ : Set 𝒩} (h : HasIterOrderedDerivOn k f Ω₂) (hsub : Ω₁ ⊆ Ω₂) :
    HasIterOrderedDerivOn k f Ω₁ :=
  fun j hj x hx ↦ h j hj x (hsub hx)

theorem HasIterOrderedDerivOn.mono_nat [Field 𝒩] [LinearOrder 𝒩] {m k : ℕ} {f : 𝒩 → 𝒩}
    {Ω : Set 𝒩} (h : HasIterOrderedDerivOn k f Ω) (hmk : m ≤ k) :
    HasIterOrderedDerivOn m f Ω :=
  fun j hj ↦ h j (lt_of_lt_of_le hj hmk)

/-- `HasIterOrderedDerivInftyOn f Ω` states that `f` is infinitely often ordered-differentiable on
`Ω`. -/
def HasIterOrderedDerivInftyOn [Field 𝒩] [LinearOrder 𝒩] (f : 𝒩 → 𝒩) (Ω : Set 𝒩) : Prop :=
  ∀ k : ℕ, HasIterOrderedDerivOn k f Ω

theorem hasIterOrderedDerivInftyOn_def [Field 𝒩] [LinearOrder 𝒩] (f : 𝒩 → 𝒩) (Ω : Set 𝒩) :
    HasIterOrderedDerivInftyOn f Ω ↔ ∀ k : ℕ, HasIterOrderedDerivOn k f Ω :=
  Iff.rfl

theorem HasIterOrderedDerivInftyOn.mono [Field 𝒩] [LinearOrder 𝒩] {f : 𝒩 → 𝒩}
    {Ω₁ Ω₂ : Set 𝒩} (h : HasIterOrderedDerivInftyOn f Ω₂) (hsub : Ω₁ ⊆ Ω₂) :
    HasIterOrderedDerivInftyOn f Ω₁ :=
  fun k ↦ (h k).mono hsub

/-- The order-`k` Taylor polynomial `∑_{j=0}^k (f^{(j)}(x) / j!) * (y - x)^j` of `f` centered at
`x` and evaluated at `y`. -/
noncomputable def taylorPoly [Field 𝒩] [LinearOrder 𝒩] (k : ℕ) (f : 𝒩 → 𝒩) (x y : 𝒩) : 𝒩 :=
  ∑ j ∈ Finset.range (k + 1), iterOrderedDeriv j f x / (j.factorial : 𝒩) * (y - x) ^ j

theorem taylorPoly_def [Field 𝒩] [LinearOrder 𝒩] (k : ℕ) (f : 𝒩 → 𝒩) (x y : 𝒩) :
    taylorPoly k f x y =
      ∑ j ∈ Finset.range (k + 1), iterOrderedDeriv j f x / (j.factorial : 𝒩) * (y - x) ^ j :=
  rfl

@[simp, grind =]
theorem taylorPoly_zero [Field 𝒩] [LinearOrder 𝒩] (f : 𝒩 → 𝒩) (x y : 𝒩) :
    taylorPoly 0 f x y = f x := by
  simp [taylorPoly]

@[simp, grind =]
theorem taylorPoly_succ [Field 𝒩] [LinearOrder 𝒩] (k : ℕ) (f : 𝒩 → 𝒩) (x y : 𝒩) :
    taylorPoly (k + 1) f x y =
      taylorPoly k f x y +
        iterOrderedDeriv (k + 1) f x / ((k + 1).factorial : 𝒩) * (y - x) ^ (k + 1) :=
  Finset.sum_range_succ _ (k + 1)

@[simp high, grind =]
theorem taylorPoly_self [Field 𝒩] [LinearOrder 𝒩] (k : ℕ) (f : 𝒩 → 𝒩) (x : 𝒩) :
    taylorPoly k f x x = f x := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

@[simp high, grind =]
theorem taylorPoly_one [Field 𝒩] [LinearOrder 𝒩] (f : 𝒩 → 𝒩) (x y : 𝒩) :
    taylorPoly 1 f x y = f x + orderedDeriv f x * (y - x) := by
  simp [taylorPoly_succ]

@[simp high, grind =]
theorem taylorPoly_two [Field 𝒩] [LinearOrder 𝒩] (f : 𝒩 → 𝒩) (x y : 𝒩) :
    taylorPoly 2 f x y =
      f x + orderedDeriv f x * (y - x) + iterOrderedDeriv 2 f x / 2 * (y - x) ^ 2 := by
  rw [taylorPoly_succ, taylorPoly_one]
  have hfac : ((2 : ℕ).factorial : 𝒩) = 2 := by norm_num [Nat.factorial]
  rw [hfac]

end IterDefs

section OrderedFieldRules

variable {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩]

/-- Negation rule for ordered derivatives. -/
theorem HasOrderedDerivAt.neg {f : 𝒩 → 𝒩} {df x₀ : 𝒩}
    (hf : HasOrderedDerivAt f df x₀) :
    HasOrderedDerivAt (fun x ↦ -f x) (-df) x₀ := by
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := hf ε hε
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  have hneg : -f x - -f x₀ - -df * (x - x₀) = -(f x - f x₀ - df * (x - x₀)) := by ring
  rw [hneg, abs_neg]
  exact hb x hx

theorem IsOrderedDiffAt.neg {f : 𝒩 → 𝒩} {x₀ : 𝒩}
    (hf : IsOrderedDiffAt f x₀) : IsOrderedDiffAt (fun x ↦ -f x) x₀ :=
  hf.hasOrderedDerivAt.neg.isOrderedDiffAt

end OrderedFieldRules

section StrictOrderedField

variable {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩]

private lemma mem_Ioo_sub_add_iff {x x₀ δ : 𝒩} :
    x ∈ Set.Ioo (x₀ - δ) (x₀ + δ) ↔ |x - x₀| < δ := by
  rw [Set.mem_Ioo, abs_sub_lt_iff]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Uniqueness of the ordered derivative at a point in a strictly ordered field. -/
theorem HasOrderedDerivAt.unique {f : 𝒩 → 𝒩} {d₁ d₂ x₀ : 𝒩}
    (h₁ : HasOrderedDerivAt f d₁ x₀) (h₂ : HasOrderedDerivAt f d₂ x₀) : d₁ = d₂ := by
  by_contra hne
  have hpos : 0 < |d₁ - d₂| := abs_sub_pos.mpr hne
  have hε : 0 < |d₁ - d₂| / 3 := by linarith
  obtain ⟨δ₁, hδ₁, hb₁⟩ := h₁ (|d₁ - d₂| / 3) hε
  obtain ⟨δ₂, hδ₂, hb₂⟩ := h₂ (|d₁ - d₂| / 3) hε
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  let x := x₀ + δ / 2
  have hx_sub : x - x₀ = δ / 2 := by ring
  have hx_abs : |x - x₀| = δ / 2 := by
    rw [hx_sub, abs_of_pos (half_pos hδ)]
  have hx₁ : |x - x₀| < δ₁ := by
    rw [hx_abs]
    exact lt_of_lt_of_le (half_lt_self hδ) (min_le_left _ _)
  have hx₂ : |x - x₀| < δ₂ := by
    rw [hx_abs]
    exact lt_of_lt_of_le (half_lt_self hδ) (min_le_right _ _)
  have heq : (d₁ - d₂) * (x - x₀) =
      (f x - f x₀ - d₂ * (x - x₀)) - (f x - f x₀ - d₁ * (x - x₀)) := by ring
  have hmul : |d₁ - d₂| * (δ / 2) ≤ 2 * (|d₁ - d₂| / 3) * (δ / 2) := by
    calc |d₁ - d₂| * (δ / 2)
        = |d₁ - d₂| * |x - x₀| := by rw [hx_abs]
      _ = |(d₁ - d₂) * (x - x₀)| := (abs_mul _ _).symm
      _ = |(f x - f x₀ - d₂ * (x - x₀)) - (f x - f x₀ - d₁ * (x - x₀))| := by rw [heq]
      _ ≤ |f x - f x₀ - d₂ * (x - x₀)| + |f x - f x₀ - d₁ * (x - x₀)| := abs_sub _ _
      _ ≤ |d₁ - d₂| / 3 * |x - x₀| + |d₁ - d₂| / 3 * |x - x₀| := add_le_add (hb₂ x hx₂) (hb₁ x hx₁)
      _ = 2 * (|d₁ - d₂| / 3) * (δ / 2) := by rw [hx_abs]; ring
  have hle : |d₁ - d₂| ≤ 2 * (|d₁ - d₂| / 3) :=
    le_of_mul_le_mul_right hmul (half_pos hδ)
  linarith

/-- If `f` has ordered derivative `d` at `x₀`, then `orderedDeriv f x₀ = d`. -/
theorem HasOrderedDerivAt.orderedDeriv_eq {f : 𝒩 → 𝒩} {d x₀ : 𝒩}
    (h : HasOrderedDerivAt f d x₀) : orderedDeriv f x₀ = d :=
  h.isOrderedDiffAt.hasOrderedDerivAt.unique h

theorem hasOrderedDerivAt_iff_isOrderedDiffAt_and_eq {f : 𝒩 → 𝒩} {d x₀ : 𝒩} :
    HasOrderedDerivAt f d x₀ ↔ IsOrderedDiffAt f x₀ ∧ orderedDeriv f x₀ = d :=
  ⟨fun h ↦ ⟨h.isOrderedDiffAt, h.orderedDeriv_eq⟩,
    fun ⟨hdiff, hd⟩ ↦ hd ▸ hdiff.hasOrderedDerivAt⟩

/-- Local congruence for `HasOrderedDerivAt` on an `|·|`-ball around `x₀`. -/
theorem HasOrderedDerivAt.congr_of_ball {f g : 𝒩 → 𝒩} {d x₀ r : 𝒩}
    (hf : HasOrderedDerivAt f d x₀) (hr : 0 < r)
    (hfg : ∀ x : 𝒩, |x - x₀| < r → f x = g x) :
    HasOrderedDerivAt g d x₀ := by
  have hx₀ : f x₀ = g x₀ := hfg x₀ (by simpa using hr)
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := hf ε hε
  refine ⟨min r δ, lt_min hr hδ, fun x hx ↦ ?_⟩
  rw [← hfg x (lt_of_lt_of_le hx (min_le_left _ _)), ← hx₀]
  exact hb x (lt_of_lt_of_le hx (min_le_right _ _))

/-- A constant function has ordered derivative `0` at every point. -/
theorem hasOrderedDerivAt_const (c x₀ : 𝒩) : HasOrderedDerivAt (fun _ ↦ c) 0 x₀ := by
  intro ε hε
  refine ⟨1, one_pos, fun x _ ↦ ?_⟩
  simp only [sub_self, zero_mul, abs_zero]
  exact mul_nonneg hε.le (abs_nonneg _)

theorem isOrderedDiffAt_const (c x₀ : 𝒩) : IsOrderedDiffAt (fun _ ↦ c) x₀ :=
  (hasOrderedDerivAt_const c x₀).isOrderedDiffAt

@[simp]
theorem orderedDeriv_const (c x₀ : 𝒩) : orderedDeriv (fun _ ↦ c) x₀ = 0 :=
  (hasOrderedDerivAt_const c x₀).orderedDeriv_eq

/-- The identity function has ordered derivative `1` at every point. -/
theorem hasOrderedDerivAt_id (x₀ : 𝒩) : HasOrderedDerivAt (fun x ↦ x) 1 x₀ := by
  intro ε hε
  refine ⟨1, one_pos, fun x _ ↦ ?_⟩
  simp only [one_mul, sub_self, abs_zero]
  exact mul_nonneg hε.le (abs_nonneg _)

theorem isOrderedDiffAt_id (x₀ : 𝒩) : IsOrderedDiffAt (fun x ↦ x) x₀ :=
  (hasOrderedDerivAt_id x₀).isOrderedDiffAt

@[simp, grind =]
theorem orderedDeriv_id (x₀ : 𝒩) : orderedDeriv (fun x ↦ x) x₀ = 1 :=
  (hasOrderedDerivAt_id x₀).orderedDeriv_eq

/-- Sum rule for ordered derivatives. -/
theorem HasOrderedDerivAt.add {f g : 𝒩 → 𝒩} {df dg x₀ : 𝒩}
    (hf : HasOrderedDerivAt f df x₀) (hg : HasOrderedDerivAt g dg x₀) :
    HasOrderedDerivAt (fun x ↦ f x + g x) (df + dg) x₀ := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, hb₁⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hb₂⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx ↦ ?_⟩
  have hsplit : f x + g x - (f x₀ + g x₀) - (df + dg) * (x - x₀) =
      (f x - f x₀ - df * (x - x₀)) + (g x - g x₀ - dg * (x - x₀)) := by ring
  rw [hsplit]
  calc |(f x - f x₀ - df * (x - x₀)) + (g x - g x₀ - dg * (x - x₀))|
      ≤ |f x - f x₀ - df * (x - x₀)| + |g x - g x₀ - dg * (x - x₀)| := abs_add_le _ _
    _ ≤ ε / 2 * |x - x₀| + ε / 2 * |x - x₀| :=
      add_le_add (hb₁ x (lt_of_lt_of_le hx (min_le_left _ _)))
        (hb₂ x (lt_of_lt_of_le hx (min_le_right _ _)))
    _ = ε * |x - x₀| := by ring

theorem IsOrderedDiffAt.add {f g : 𝒩 → 𝒩} {x₀ : 𝒩}
    (hf : IsOrderedDiffAt f x₀) (hg : IsOrderedDiffAt g x₀) :
    IsOrderedDiffAt (fun x ↦ f x + g x) x₀ :=
  (hf.hasOrderedDerivAt.add hg.hasOrderedDerivAt).isOrderedDiffAt

theorem orderedDeriv_add {f g : 𝒩 → 𝒩} {x₀ : 𝒩}
    (hf : IsOrderedDiffAt f x₀) (hg : IsOrderedDiffAt g x₀) :
    orderedDeriv (fun x ↦ f x + g x) x₀ = orderedDeriv f x₀ + orderedDeriv g x₀ :=
  (hf.hasOrderedDerivAt.add hg.hasOrderedDerivAt).orderedDeriv_eq

@[simp]
theorem orderedDeriv_neg (f : 𝒩 → 𝒩) (x₀ : 𝒩) :
    orderedDeriv (fun x ↦ -f x) x₀ = -orderedDeriv f x₀ := by
  by_cases hf : IsOrderedDiffAt f x₀
  · exact hf.hasOrderedDerivAt.neg.orderedDeriv_eq
  · have hnf : ¬ IsOrderedDiffAt (fun x ↦ -f x) x₀ := fun h ↦
      hf (by simpa only [neg_neg] using h.neg)
    rw [orderedDeriv_eq_zero_of_not_isOrderedDiffAt hf,
      orderedDeriv_eq_zero_of_not_isOrderedDiffAt hnf, neg_zero]

/-- Subtraction rule for ordered derivatives. -/
theorem HasOrderedDerivAt.sub {f g : 𝒩 → 𝒩} {df dg x₀ : 𝒩}
    (hf : HasOrderedDerivAt f df x₀) (hg : HasOrderedDerivAt g dg x₀) :
    HasOrderedDerivAt (fun x ↦ f x - g x) (df - dg) x₀ := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem IsOrderedDiffAt.sub {f g : 𝒩 → 𝒩} {x₀ : 𝒩}
    (hf : IsOrderedDiffAt f x₀) (hg : IsOrderedDiffAt g x₀) :
    IsOrderedDiffAt (fun x ↦ f x - g x) x₀ :=
  (hf.hasOrderedDerivAt.sub hg.hasOrderedDerivAt).isOrderedDiffAt

theorem orderedDeriv_sub {f g : 𝒩 → 𝒩} {x₀ : 𝒩}
    (hf : IsOrderedDiffAt f x₀) (hg : IsOrderedDiffAt g x₀) :
    orderedDeriv (fun x ↦ f x - g x) x₀ = orderedDeriv f x₀ - orderedDeriv g x₀ :=
  (hf.hasOrderedDerivAt.sub hg.hasOrderedDerivAt).orderedDeriv_eq

/-- Left scalar multiplication rule for ordered derivatives. -/
theorem HasOrderedDerivAt.const_mul (c : 𝒩) {f : 𝒩 → 𝒩} {df x₀ : 𝒩}
    (hf : HasOrderedDerivAt f df x₀) :
    HasOrderedDerivAt (fun x ↦ c * f x) (c * df) x₀ := by
  intro ε hε
  have hc1 : 0 < |c| + 1 := by positivity
  obtain ⟨δ, hδ, hb⟩ := hf (ε / (|c| + 1)) (div_pos hε hc1)
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  have hfactor : c * f x - c * f x₀ - c * df * (x - x₀) =
      c * (f x - f x₀ - df * (x - x₀)) := by ring
  rw [hfactor, abs_mul]
  calc |c| * |f x - f x₀ - df * (x - x₀)|
      ≤ |c| * (ε / (|c| + 1) * |x - x₀|) :=
        mul_le_mul_of_nonneg_left (hb x hx) (abs_nonneg c)
    _ ≤ (|c| + 1) * (ε / (|c| + 1) * |x - x₀|) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = ε * |x - x₀| := by
        rw [← mul_assoc, mul_div_cancel₀ _ hc1.ne']

theorem HasOrderedDerivAt.mul_const {f : 𝒩 → 𝒩} {df x₀ : 𝒩}
    (hf : HasOrderedDerivAt f df x₀) (c : 𝒩) :
    HasOrderedDerivAt (fun x ↦ f x * c) (df * c) x₀ := by
  simpa only [mul_comm c] using hf.const_mul c

theorem IsOrderedDiffAt.const_mul (c : 𝒩) {f : 𝒩 → 𝒩} {x₀ : 𝒩}
    (hf : IsOrderedDiffAt f x₀) : IsOrderedDiffAt (fun x ↦ c * f x) x₀ :=
  (hf.hasOrderedDerivAt.const_mul c).isOrderedDiffAt

@[simp]
theorem orderedDeriv_const_mul (c : 𝒩) (f : 𝒩 → 𝒩) (x₀ : 𝒩) :
    orderedDeriv (fun x ↦ c * f x) x₀ = c * orderedDeriv f x₀ := by
  by_cases hc : c = 0
  · subst hc
    simp
  · by_cases hf : IsOrderedDiffAt f x₀
    · exact (hf.hasOrderedDerivAt.const_mul c).orderedDeriv_eq
    · have hcf : ¬ IsOrderedDiffAt (fun x ↦ c * f x) x₀ := fun h ↦
        hf (by
          have h' := h.const_mul c⁻¹
          simpa only [inv_mul_cancel_left₀ hc] using h')
      rw [orderedDeriv_eq_zero_of_not_isOrderedDiffAt hf,
        orderedDeriv_eq_zero_of_not_isOrderedDiffAt hcf, mul_zero]

private lemma abs_sub_le_of_linear_bound {f : 𝒩 → 𝒩} {x y d : 𝒩}
    (h : |f y - f x - d * (y - x)| ≤ 1 * |y - x|) :
    |f y - f x| ≤ (|d| + 1) * |y - x| := by
  calc |f y - f x|
      = |(f y - f x - d * (y - x)) + d * (y - x)| := by ring_nf
    _ ≤ |f y - f x - d * (y - x)| + |d * (y - x)| := abs_add_le _ _
    _ ≤ 1 * |y - x| + |d| * |y - x| := by
        rw [abs_mul]
        exact add_le_add h le_rfl
    _ = (|d| + 1) * |y - x| := by ring

/-- Product (Leibniz) rule for ordered derivatives. -/
theorem HasOrderedDerivAt.mul {f g : 𝒩 → 𝒩} {df dg x₀ : 𝒩}
    (hf : HasOrderedDerivAt f df x₀) (hg : HasOrderedDerivAt g dg x₀) :
    HasOrderedDerivAt (fun x ↦ f x * g x) (df * g x₀ + f x₀ * dg) x₀ := by
  intro ε hε
  have hdf1 : 0 < |df| + 1 := by positivity
  have hdg1 : 0 < |dg| + 1 := by positivity
  have hfx1 : 0 < |f x₀| + 1 := by positivity
  have hgx1 : 0 < |g x₀| + 1 := by positivity
  obtain ⟨δf₀, hδf₀, hbf₀⟩ := hf 1 one_pos
  obtain ⟨δg₀, hδg₀, hbg₀⟩ := hg 1 one_pos
  obtain ⟨δf₁, hδf₁, hbf₁⟩ := hf (ε / 3 / (|g x₀| + 1)) (by positivity)
  obtain ⟨δg₁, hδg₁, hbg₁⟩ := hg (ε / 3 / (|f x₀| + 1)) (by positivity)
  let δ₃ := ε / 3 / ((|df| + 1) * (|dg| + 1))
  let δ := min (min δf₀ δg₀) (min δ₃ (min δf₁ δg₁))
  refine ⟨δ, lt_min (lt_min hδf₀ hδg₀) (lt_min (by positivity) (lt_min hδf₁ hδg₁)), fun x hx ↦ ?_⟩
  have huf := abs_sub_le_of_linear_bound
    (hbf₀ x (lt_of_lt_of_le hx ((min_le_left _ _).trans (min_le_left _ _))))
  have hug := abs_sub_le_of_linear_bound
    (hbg₀ x (lt_of_lt_of_le hx ((min_le_left _ _).trans (min_le_right _ _))))
  have hx₃ : |x - x₀| < δ₃ :=
    lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_left _ _))
  have hxf₁ : |x - x₀| < δf₁ :=
    lt_of_lt_of_le hx ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hxg₁ : |x - x₀| < δg₁ :=
    lt_of_lt_of_le hx ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hterm₁ : |(f x - f x₀ - df * (x - x₀)) * g x₀| ≤ ε / 3 * |x - x₀| := by
    rw [abs_mul]
    calc |f x - f x₀ - df * (x - x₀)| * |g x₀|
        ≤ (ε / 3 / (|g x₀| + 1) * |x - x₀|) * (|g x₀| + 1) :=
          mul_le_mul (hbf₁ x hxf₁) (by linarith) (abs_nonneg _) (by positivity)
      _ = ε / 3 * |x - x₀| := by rw [mul_comm, ← mul_assoc, mul_div_cancel₀ _ hgx1.ne']
  have hterm₂ : |f x₀ * (g x - g x₀ - dg * (x - x₀))| ≤ ε / 3 * |x - x₀| := by
    rw [abs_mul]
    calc |f x₀| * |g x - g x₀ - dg * (x - x₀)|
        ≤ (|f x₀| + 1) * (ε / 3 / (|f x₀| + 1) * |x - x₀|) :=
          mul_le_mul (by linarith) (hbg₁ x hxg₁) (abs_nonneg _) (by positivity)
      _ = ε / 3 * |x - x₀| := by rw [← mul_assoc, mul_div_cancel₀ _ hfx1.ne']
  have hterm₃ : |(f x - f x₀) * (g x - g x₀)| ≤ ε / 3 * |x - x₀| := by
    rw [abs_mul]
    have hprod_pos : 0 < (|df| + 1) * (|dg| + 1) := mul_pos hdf1 hdg1
    have hsmall : (|df| + 1) * (|dg| + 1) * |x - x₀| ≤ ε / 3 := by
      calc (|df| + 1) * (|dg| + 1) * |x - x₀|
          ≤ (|df| + 1) * (|dg| + 1) * δ₃ := mul_le_mul_of_nonneg_left hx₃.le hprod_pos.le
        _ = ε / 3 := mul_div_cancel₀ _ hprod_pos.ne'
    calc |f x - f x₀| * |g x - g x₀|
        ≤ ((|df| + 1) * |x - x₀|) * ((|dg| + 1) * |x - x₀|) :=
          mul_le_mul huf hug (abs_nonneg _) (by positivity)
      _ = ((|df| + 1) * (|dg| + 1) * |x - x₀|) * |x - x₀| := by ring
      _ ≤ ε / 3 * |x - x₀| := mul_le_mul_of_nonneg_right hsmall (abs_nonneg _)
  have hsplit : f x * g x - f x₀ * g x₀ - (df * g x₀ + f x₀ * dg) * (x - x₀) =
      (f x - f x₀ - df * (x - x₀)) * g x₀ +
        f x₀ * (g x - g x₀ - dg * (x - x₀)) + (f x - f x₀) * (g x - g x₀) := by ring
  rw [hsplit]
  linarith [abs_add_le
      ((f x - f x₀ - df * (x - x₀)) * g x₀ + f x₀ * (g x - g x₀ - dg * (x - x₀)))
      ((f x - f x₀) * (g x - g x₀)),
    abs_add_le ((f x - f x₀ - df * (x - x₀)) * g x₀) (f x₀ * (g x - g x₀ - dg * (x - x₀))),
    show ε / 3 * |x - x₀| + ε / 3 * |x - x₀| + ε / 3 * |x - x₀| = ε * |x - x₀| by ring]

theorem IsOrderedDiffAt.mul {f g : 𝒩 → 𝒩} {x₀ : 𝒩}
    (hf : IsOrderedDiffAt f x₀) (hg : IsOrderedDiffAt g x₀) :
    IsOrderedDiffAt (fun x ↦ f x * g x) x₀ :=
  (hf.hasOrderedDerivAt.mul hg.hasOrderedDerivAt).isOrderedDiffAt

theorem orderedDeriv_mul {f g : 𝒩 → 𝒩} {x₀ : 𝒩}
    (hf : IsOrderedDiffAt f x₀) (hg : IsOrderedDiffAt g x₀) :
    orderedDeriv (fun x ↦ f x * g x) x₀ =
      orderedDeriv f x₀ * g x₀ + f x₀ * orderedDeriv g x₀ :=
  (hf.hasOrderedDerivAt.mul hg.hasOrderedDerivAt).orderedDeriv_eq

/-- Chain rule for ordered derivatives. -/
theorem HasOrderedDerivAt.comp {f g : 𝒩 → 𝒩} {df dg : 𝒩} (x₀ : 𝒩)
    (hg : HasOrderedDerivAt g dg (f x₀)) (hf : HasOrderedDerivAt f df x₀) :
    HasOrderedDerivAt (g ∘ f) (dg * df) x₀ := by
  intro ε hε
  have hdf1 : 0 < |df| + 1 := by positivity
  have hdg1 : 0 < |dg| + 1 := by positivity
  obtain ⟨δg, hδg, hbg⟩ := hg (ε / 2 / (|df| + 1)) (by positivity)
  obtain ⟨δf₀, hδf₀, hbf₀⟩ := hf 1 one_pos
  obtain ⟨δf₁, hδf₁, hbf₁⟩ := hf (ε / 2 / (|dg| + 1)) (by positivity)
  refine ⟨min δf₀ (min δf₁ (δg / (|df| + 1))),
    lt_min hδf₀ (lt_min hδf₁ (div_pos hδg hdf1)), fun x hx ↦ ?_⟩
  have hlip := abs_sub_le_of_linear_bound (hbf₀ x (lt_of_lt_of_le hx (min_le_left _ _)))
  have hxf₁ : |x - x₀| < δf₁ :=
    lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_left _ _))
  have hxfg : |x - x₀| < δg / (|df| + 1) :=
    lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_right _ _))
  have hfx_in : |f x - f x₀| < δg := by
    calc |f x - f x₀|
        ≤ (|df| + 1) * |x - x₀| := hlip
      _ < (|df| + 1) * (δg / (|df| + 1)) := mul_lt_mul_of_pos_left hxfg hdf1
      _ = δg := mul_div_cancel₀ _ hdf1.ne'
  have hterm₁ : |g (f x) - g (f x₀) - dg * (f x - f x₀)| ≤ ε / 2 * |x - x₀| := by
    calc |g (f x) - g (f x₀) - dg * (f x - f x₀)|
        ≤ ε / 2 / (|df| + 1) * |f x - f x₀| := hbg (f x) hfx_in
      _ ≤ ε / 2 / (|df| + 1) * ((|df| + 1) * |x - x₀|) :=
          mul_le_mul_of_nonneg_left hlip (by positivity)
      _ = ε / 2 * |x - x₀| := by rw [← mul_assoc, div_mul_cancel₀ _ hdf1.ne']
  have hterm₂ : |dg * (f x - f x₀ - df * (x - x₀))| ≤ ε / 2 * |x - x₀| := by
    rw [abs_mul]
    calc |dg| * |f x - f x₀ - df * (x - x₀)|
        ≤ (|dg| + 1) * (ε / 2 / (|dg| + 1) * |x - x₀|) :=
          mul_le_mul (by linarith) (hbf₁ x hxf₁) (abs_nonneg _) (by positivity)
      _ = ε / 2 * |x - x₀| := by rw [← mul_assoc, mul_div_cancel₀ _ hdg1.ne']
  have hsplit : (g ∘ f) x - (g ∘ f) x₀ - dg * df * (x - x₀) =
      (g (f x) - g (f x₀) - dg * (f x - f x₀)) + dg * (f x - f x₀ - df * (x - x₀)) := by
    simp only [Function.comp_apply]
    ring
  rw [hsplit]
  linarith [abs_add_le (g (f x) - g (f x₀) - dg * (f x - f x₀)) (dg * (f x - f x₀ - df * (x - x₀))),
    show ε / 2 * |x - x₀| + ε / 2 * |x - x₀| = ε * |x - x₀| by ring]

theorem IsOrderedDiffAt.comp {f g : 𝒩 → 𝒩} (x₀ : 𝒩)
    (hg : IsOrderedDiffAt g (f x₀)) (hf : IsOrderedDiffAt f x₀) :
    IsOrderedDiffAt (g ∘ f) x₀ :=
  (hg.hasOrderedDerivAt.comp x₀ hf.hasOrderedDerivAt).isOrderedDiffAt

theorem orderedDeriv_comp {f g : 𝒩 → 𝒩} (x₀ : 𝒩)
    (hg : IsOrderedDiffAt g (f x₀)) (hf : IsOrderedDiffAt f x₀) :
    orderedDeriv (g ∘ f) x₀ = orderedDeriv g (f x₀) * orderedDeriv f x₀ :=
  (hg.hasOrderedDerivAt.comp x₀ hf.hasOrderedDerivAt).orderedDeriv_eq

/-- Ordered derivative of the reciprocal map `x ↦ x⁻¹` at `x₀ ≠ 0`. -/
theorem hasOrderedDerivAt_inv {x₀ : 𝒩} (hx₀ : x₀ ≠ 0) :
    HasOrderedDerivAt (fun x ↦ x⁻¹) (-(x₀ ^ 2)⁻¹) x₀ := by
  have hx₀_pos : 0 < |x₀| := abs_pos.mpr hx₀
  intro ε hε
  let δ := min (|x₀| / 2) (ε * |x₀| ^ 3 / 2)
  have hδ : 0 < δ := lt_min (half_pos hx₀_pos) (by positivity)
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  have hx_half : |x - x₀| < |x₀| / 2 := lt_of_lt_of_le hx (min_le_left _ _)
  have hx_eps : |x - x₀| < ε * |x₀| ^ 3 / 2 := lt_of_lt_of_le hx (min_le_right _ _)
  have hx_lb : |x₀| / 2 < |x| := by
    have htri : |x₀| ≤ |x| + |x - x₀| := by
      calc |x₀| = |x - (x - x₀)| := by ring_nf
        _ ≤ |x| + |x - x₀| := abs_sub _ _
    linarith
  have hx_pos : 0 < |x| := lt_trans (half_pos hx₀_pos) hx_lb
  have hx_ne : x ≠ 0 := abs_pos.mp hx_pos
  have hid : x⁻¹ - x₀⁻¹ - -(x₀ ^ 2)⁻¹ * (x - x₀) = (x - x₀) ^ 2 / (x * x₀ ^ 2) := by
    field_simp
    ring
  have hden_lb : |x₀| ^ 3 / 2 ≤ |x * x₀ ^ 2| := by
    rw [abs_mul, abs_pow]
    calc |x₀| ^ 3 / 2 = |x₀| / 2 * |x₀| ^ 2 := by ring
      _ ≤ |x| * |x₀| ^ 2 := mul_le_mul_of_nonneg_right hx_lb.le (by positivity)
  have hden_pos : 0 < |x * x₀ ^ 2| := lt_of_lt_of_le (by positivity) hden_lb
  rw [hid, abs_div, abs_pow]
  rw [div_le_iff₀ hden_pos]
  calc |x - x₀| ^ 2
      = |x - x₀| * |x - x₀| := sq _
    _ ≤ (ε * |x₀| ^ 3 / 2) * |x - x₀| :=
        mul_le_mul_of_nonneg_right hx_eps.le (abs_nonneg _)
    _ = ε * |x - x₀| * (|x₀| ^ 3 / 2) := by ring
    _ ≤ ε * |x - x₀| * |x * x₀ ^ 2| :=
        mul_le_mul_of_nonneg_left hden_lb (by positivity)

/-- Reciprocal rule for `HasOrderedDerivAt`. -/
theorem HasOrderedDerivAt.inv {f : 𝒩 → 𝒩} {df x₀ : 𝒩}
    (hf : HasOrderedDerivAt f df x₀) (hx₀ : f x₀ ≠ 0) :
    HasOrderedDerivAt (fun x ↦ (f x)⁻¹) (-df / f x₀ ^ 2) x₀ := by
  have hcomp := (hasOrderedDerivAt_inv hx₀).comp x₀ hf
  have heq : -(f x₀ ^ 2)⁻¹ * df = -df / f x₀ ^ 2 := by ring
  simpa only [Function.comp_def, heq] using hcomp

theorem IsOrderedDiffAt.inv {f : 𝒩 → 𝒩} {x₀ : 𝒩}
    (hf : IsOrderedDiffAt f x₀) (hx₀ : f x₀ ≠ 0) :
    IsOrderedDiffAt (fun x ↦ (f x)⁻¹) x₀ :=
  (hf.hasOrderedDerivAt.inv hx₀).isOrderedDiffAt

theorem orderedDeriv_inv {f : 𝒩 → 𝒩} {x₀ : 𝒩}
    (hf : IsOrderedDiffAt f x₀) (hx₀ : f x₀ ≠ 0) :
    orderedDeriv (fun x ↦ (f x)⁻¹) x₀ = -orderedDeriv f x₀ / f x₀ ^ 2 :=
  (hf.hasOrderedDerivAt.inv hx₀).orderedDeriv_eq

/-- Quotient rule for ordered derivatives. -/
theorem HasOrderedDerivAt.div {f g : 𝒩 → 𝒩} {df dg x₀ : 𝒩}
    (hf : HasOrderedDerivAt f df x₀) (hg : HasOrderedDerivAt g dg x₀) (hx₀ : g x₀ ≠ 0) :
    HasOrderedDerivAt (fun x ↦ f x / g x) ((df * g x₀ - f x₀ * dg) / g x₀ ^ 2) x₀ := by
  have hmul := hf.mul (hg.inv hx₀)
  have heq : df * (g x₀)⁻¹ + f x₀ * (-dg / g x₀ ^ 2) = (df * g x₀ - f x₀ * dg) / g x₀ ^ 2 := by
    field_simp
    ring
  have hdiv : (fun x ↦ f x / g x) = fun x ↦ f x * (g x)⁻¹ := by
    ext x
    rw [div_eq_mul_inv]
  rw [hdiv, ← heq]
  exact hmul

theorem IsOrderedDiffAt.div {f g : 𝒩 → 𝒩} {x₀ : 𝒩}
    (hf : IsOrderedDiffAt f x₀) (hg : IsOrderedDiffAt g x₀) (hx₀ : g x₀ ≠ 0) :
    IsOrderedDiffAt (fun x ↦ f x / g x) x₀ :=
  (hf.hasOrderedDerivAt.div hg.hasOrderedDerivAt hx₀).isOrderedDiffAt

theorem orderedDeriv_div {f g : 𝒩 → 𝒩} {x₀ : 𝒩}
    (hf : IsOrderedDiffAt f x₀) (hg : IsOrderedDiffAt g x₀) (hx₀ : g x₀ ≠ 0) :
    orderedDeriv (fun x ↦ f x / g x) x₀ =
      (orderedDeriv f x₀ * g x₀ - f x₀ * orderedDeriv g x₀) / g x₀ ^ 2 :=
  (hf.hasOrderedDerivAt.div hg.hasOrderedDerivAt hx₀).orderedDeriv_eq

/-- Power rule `x ↦ x ^ n` for ordered derivatives. -/
theorem hasOrderedDerivAt_pow (n : ℕ) (x₀ : 𝒩) :
    HasOrderedDerivAt (fun x ↦ x ^ n) ((n : 𝒩) * x₀ ^ (n - 1)) x₀ := by
  induction n with
  | zero =>
    simpa using hasOrderedDerivAt_const (1 : 𝒩) x₀
  | succ n ih =>
    have hmul := ih.mul (hasOrderedDerivAt_id x₀)
    cases n with
    | zero =>
      simpa using hmul
    | succ m =>
      have heq : ((m + 1 : ℕ) : 𝒩) * x₀ ^ m * x₀ + x₀ ^ (m + 1) * 1 =
          ((m + 2 : ℕ) : 𝒩) * x₀ ^ (m + 1) := by
        push_cast
        ring
      have hpow : (fun x : 𝒩 ↦ x ^ (m + 2)) = fun x ↦ x ^ (m + 1) * x := by
        ext x
        rw [pow_succ]
      rw [hpow, show (m + 2 - 1 : ℕ) = m + 1 from rfl, ← heq]
      exact hmul

/-- Chain-power rule `x ↦ (f x) ^ n` for ordered derivatives. -/
theorem HasOrderedDerivAt.pow {f : 𝒩 → 𝒩} {df x₀ : 𝒩}
    (hf : HasOrderedDerivAt f df x₀) (n : ℕ) :
    HasOrderedDerivAt (fun x ↦ f x ^ n) ((n : 𝒩) * f x₀ ^ (n - 1) * df) x₀ :=
  (hasOrderedDerivAt_pow n (f x₀)).comp x₀ hf

theorem isOrderedDiffAt_pow (n : ℕ) (x₀ : 𝒩) :
    IsOrderedDiffAt (fun x ↦ x ^ n) x₀ :=
  (hasOrderedDerivAt_pow n x₀).isOrderedDiffAt

theorem IsOrderedDiffAt.pow {f : 𝒩 → 𝒩} {x₀ : 𝒩}
    (hf : IsOrderedDiffAt f x₀) (n : ℕ) :
    IsOrderedDiffAt (fun x ↦ f x ^ n) x₀ :=
  (hf.hasOrderedDerivAt.pow n).isOrderedDiffAt

@[simp]
theorem orderedDeriv_pow_id (n : ℕ) (x₀ : 𝒩) :
    orderedDeriv (fun x ↦ x ^ n) x₀ = (n : 𝒩) * x₀ ^ (n - 1) :=
  (hasOrderedDerivAt_pow n x₀).orderedDeriv_eq

theorem orderedDeriv_pow {f : 𝒩 → 𝒩} {x₀ : 𝒩}
    (hf : IsOrderedDiffAt f x₀) (n : ℕ) :
    orderedDeriv (fun x ↦ f x ^ n) x₀ = (n : 𝒩) * f x₀ ^ (n - 1) * orderedDeriv f x₀ :=
  (hf.hasOrderedDerivAt.pow n).orderedDeriv_eq

/-- Every polynomial `p : Polynomial 𝒩` has ordered derivative `p.derivative.eval x₀` at `x₀`. -/
theorem Polynomial.hasOrderedDerivAt_eval (p : Polynomial 𝒩) (x₀ : 𝒩) :
    HasOrderedDerivAt (fun x ↦ p.eval x) (p.derivative.eval x₀) x₀ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval_add, Polynomial.derivative_add] using hp.add hq
  | monomial n a =>
    have hmon := (hasOrderedDerivAt_pow n x₀).const_mul a
    simpa only [Polynomial.eval_monomial, Polynomial.derivative_monomial, mul_assoc] using hmon

theorem Polynomial.isOrderedDiffAt_eval (p : Polynomial 𝒩) (x₀ : 𝒩) :
    IsOrderedDiffAt (fun x ↦ p.eval x) x₀ :=
  (Polynomial.hasOrderedDerivAt_eval p x₀).isOrderedDiffAt

@[simp]
theorem Polynomial.orderedDeriv_eval (p : Polynomial 𝒩) (x₀ : 𝒩) :
    orderedDeriv (fun x ↦ p.eval x) x₀ = p.derivative.eval x₀ :=
  (Polynomial.hasOrderedDerivAt_eval p x₀).orderedDeriv_eq

/-- Iterated ordered derivative of a polynomial coincides with evaluation of iterated formal
polynomial derivatives. -/
@[simp]
theorem Polynomial.iterOrderedDeriv_eval (p : Polynomial 𝒩) (j : ℕ) (x₀ : 𝒩) :
    iterOrderedDeriv j (fun x ↦ p.eval x) x₀ = (Polynomial.derivative^[j] p).eval x₀ := by
  induction j generalizing x₀ with
  | zero => rfl
  | succ j ih =>
    have hfun : iterOrderedDeriv j (fun x ↦ p.eval x) =
        fun x ↦ (Polynomial.derivative^[j] p).eval x := funext ih
    rw [iterOrderedDeriv_succ, hfun, Polynomial.orderedDeriv_eval, Function.iterate_succ_apply']

/-- Iterated ordered derivative of a constant function vanishes for all positive orders `j + 1`. -/
theorem iterOrderedDeriv_const_succ (j : ℕ) (c : 𝒩) :
    iterOrderedDeriv (j + 1) (fun _ : 𝒩 ↦ c) = fun _ ↦ 0 := by
  induction j with
  | zero =>
    ext x
    simp
  | succ j ih =>
    ext x
    rw [iterOrderedDeriv_succ, ih, orderedDeriv_const]

/-- First ordered derivative of an affine function `x ↦ a * x + b`. -/
@[simp]
theorem orderedDeriv_linear (a b x₀ : 𝒩) :
    orderedDeriv (fun x ↦ a * x + b) x₀ = a := by
  have hd : HasOrderedDerivAt (fun x ↦ a * x + b) (a * 1 + 0) x₀ :=
    ((hasOrderedDerivAt_id x₀).const_mul a).add (hasOrderedDerivAt_const b x₀)
  simpa using hd.orderedDeriv_eq

/-- Higher iterated derivatives (`j + 2`) of an affine function `x ↦ a * x + b` vanish. -/
theorem iterOrderedDeriv_linear_add_two (j : ℕ) (a b : 𝒩) :
    iterOrderedDeriv (j + 2) (fun x ↦ a * x + b) = fun _ ↦ 0 := by
  have h1 : iterOrderedDeriv 1 (fun x ↦ a * x + b) = fun _ ↦ a := by
    ext x
    exact orderedDeriv_linear a b x
  rw [show j + 2 = (j + 1) + 1 from rfl, iterOrderedDeriv_add (j + 1) 1, h1,
    iterOrderedDeriv_const_succ]

/-- Iterated ordered derivative of `x ↦ x ^ n` in terms of `Nat.descFactorial`. -/
@[simp]
theorem iterOrderedDeriv_pow (j n : ℕ) :
    iterOrderedDeriv j (fun x : 𝒩 ↦ x ^ n) =
      fun x ↦ (n.descFactorial j : 𝒩) * x ^ (n - j) := by
  induction j with
  | zero =>
    ext x
    simp
  | succ j ih =>
    ext x
    rw [iterOrderedDeriv_succ, ih, orderedDeriv_const_mul, orderedDeriv_pow_id,
      Nat.descFactorial_succ, Nat.sub_sub, Nat.add_comm j 1]
    push_cast
    ring

@[simp]
theorem iterOrderedDeriv_neg (j : ℕ) (f : 𝒩 → 𝒩) :
    iterOrderedDeriv j (fun x ↦ -f x) = fun x ↦ -iterOrderedDeriv j f x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    ext x
    rw [iterOrderedDeriv_succ, ih, orderedDeriv_neg, iterOrderedDeriv_succ]

@[simp]
theorem iterOrderedDeriv_const_mul (j : ℕ) (c : 𝒩) (f : 𝒩 → 𝒩) :
    iterOrderedDeriv j (fun x ↦ c * f x) = fun x ↦ c * iterOrderedDeriv j f x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    ext x
    rw [iterOrderedDeriv_succ, ih, orderedDeriv_const_mul, iterOrderedDeriv_succ]

/-- Closed formula `f^{(j)}(x) = j! * (1 - x)⁻¹ ^ (j + 1)` for `f(x) = (1 - x)⁻¹` at `x ≠ 1`. -/
theorem iterOrderedDeriv_inv_one_sub (j : ℕ) {x : 𝒩} (hx : x ≠ 1) :
    iterOrderedDeriv j (fun t : 𝒩 ↦ (1 - t)⁻¹) x = (j.factorial : 𝒩) * (1 - x)⁻¹ ^ (j + 1) := by
  induction j generalizing x with
  | zero =>
    simp
  | succ j ih =>
    have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
    have hrad : 0 < |1 - x| := abs_pos.mpr h1x
    have hsub : HasOrderedDerivAt (fun t : 𝒩 ↦ 1 - t) (-1) x := by
      simpa using (hasOrderedDerivAt_const (1 : 𝒩) x).sub (hasOrderedDerivAt_id x)
    have hinv : HasOrderedDerivAt (fun t : 𝒩 ↦ (1 - t)⁻¹) ((1 - x)⁻¹ ^ 2) x := by
      have h0 := hsub.inv h1x
      have heq : -(-1) / (1 - x) ^ 2 = (1 - x)⁻¹ ^ 2 := by
        field_simp
      simpa only [heq] using h0
    have hpow : HasOrderedDerivAt
        (fun t : 𝒩 ↦ (j.factorial : 𝒩) * (1 - t)⁻¹ ^ (j + 1))
        (((j + 1).factorial : 𝒩) * (1 - x)⁻¹ ^ (j + 2)) x := by
      have hp := (hinv.pow (j + 1)).const_mul (j.factorial : 𝒩)
      have heq : (j.factorial : 𝒩) * (((j + 1 : ℕ) : 𝒩) * ((1 - x)⁻¹ ^ (j + 1 - 1)) *
          (1 - x)⁻¹ ^ 2) = ((j + 1).factorial : 𝒩) * (1 - x)⁻¹ ^ (j + 2) := by
        rw [Nat.add_sub_cancel, Nat.factorial_succ]
        push_cast
        ring
      simpa only [heq] using hp
    have hcongr : HasOrderedDerivAt
        (iterOrderedDeriv j (fun t : 𝒩 ↦ (1 - t)⁻¹))
        (((j + 1).factorial : 𝒩) * (1 - x)⁻¹ ^ (j + 2)) x := by
      refine hpow.congr_of_ball hrad fun t ht ↦ ?_
      have ht1 : t ≠ 1 := by
        intro hteq
        subst hteq
        rw [abs_sub_comm] at ht
        exact lt_irrefl _ ht
      exact (ih ht1).symm
    rw [iterOrderedDeriv_succ]
    exact hcongr.orderedDeriv_eq

end StrictOrderedField

section OrderTopology

variable {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩]
  [TopologicalSpace 𝒩] [OrderTopology 𝒩]

/-- Local congruence of `HasOrderedDerivAt` under filter eventual equality at `nhds x₀`. -/
theorem HasOrderedDerivAt.congr_of_eventuallyEq {f g : 𝒩 → 𝒩} {d x₀ : 𝒩}
    (hf : HasOrderedDerivAt f d x₀) (hfg : f =ᶠ[nhds x₀] g) :
    HasOrderedDerivAt g d x₀ := by
  obtain ⟨r, hr, hball⟩ := (nhds_basis_abs_sub_lt x₀).mem_iff.mp hfg
  exact hf.congr_of_ball hr fun x hx ↦ hball hx

theorem IsOrderedDiffAt.congr_of_eventuallyEq {f g : 𝒩 → 𝒩} {x₀ : 𝒩}
    (hf : IsOrderedDiffAt f x₀) (hfg : f =ᶠ[nhds x₀] g) :
    IsOrderedDiffAt g x₀ :=
  (hf.hasOrderedDerivAt.congr_of_eventuallyEq hfg).isOrderedDiffAt

theorem Filter.EventuallyEq.orderedDeriv_eq {f g : 𝒩 → 𝒩} {x₀ : 𝒩}
    (hfg : f =ᶠ[nhds x₀] g) : orderedDeriv f x₀ = orderedDeriv g x₀ := by
  by_cases hf : IsOrderedDiffAt f x₀
  · exact ((hf.hasOrderedDerivAt.congr_of_eventuallyEq hfg).orderedDeriv_eq).trans
      hf.hasOrderedDerivAt.orderedDeriv_eq.symm |>.symm
  · have hg : ¬ IsOrderedDiffAt g x₀ := fun h ↦
      hf (h.congr_of_eventuallyEq hfg.symm)
    rw [orderedDeriv_eq_zero_of_not_isOrderedDiffAt hf,
      orderedDeriv_eq_zero_of_not_isOrderedDiffAt hg]

theorem Filter.EventuallyEq.iterOrderedDeriv {f g : 𝒩 → 𝒩} {x₀ : 𝒩}
    (hfg : f =ᶠ[nhds x₀] g) (j : ℕ) :
    iterOrderedDeriv j f =ᶠ[nhds x₀] iterOrderedDeriv j g := by
  induction j generalizing x₀ with
  | zero => exact hfg
  | succ j ih =>
    have hev : ∀ᶠ x in nhds x₀,
        Nonarchimedean.iterOrderedDeriv j f =ᶠ[nhds x]
          Nonarchimedean.iterOrderedDeriv j g := by
      obtain ⟨U, hU_mem, hU_eq⟩ := Filter.eventuallyEq_iff_exists_mem.mp (ih hfg)
      obtain ⟨V, hV_sub, hV_open, hx₀_V⟩ := mem_nhds_iff.mp hU_mem
      exact Filter.eventually_iff_exists_mem.mpr
        ⟨V, hV_open.mem_nhds hx₀_V, fun x hx ↦
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV_open.mem_nhds hx,
            fun y hy ↦ hU_eq (hV_sub hy)⟩⟩
    filter_upwards [hev] with x hx
    exact Filter.EventuallyEq.orderedDeriv_eq hx

/-- On an open set `Ω`, agreement of `f` and `g` implies agreement of all iterated ordered
derivatives `iterOrderedDeriv j f` and `iterOrderedDeriv j g` on `Ω`. -/
theorem iterOrderedDeriv_eqOn_of_isOpen {Ω : Set 𝒩} (hΩ : IsOpen Ω)
    {f g : 𝒩 → 𝒩} (hfg : Set.EqOn f g Ω) (j : ℕ) :
    Set.EqOn (iterOrderedDeriv j f) (iterOrderedDeriv j g) Ω := by
  intro x hx
  have hev : f =ᶠ[nhds x] g := Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω, hΩ.mem_nhds hx, hfg⟩
  exact (Filter.EventuallyEq.iterOrderedDeriv hev j).self_of_nhds

/-- An ordered-differentiable function at `x₀` is continuous at `x₀` in the order topology. -/
theorem HasOrderedDerivAt.continuousAt {f : 𝒩 → 𝒩} {d x₀ : 𝒩}
    (hf : HasOrderedDerivAt f d x₀) : ContinuousAt f x₀ := by
  rw [ContinuousAt, (nhds_basis_abs_sub_lt x₀).tendsto_iff (nhds_basis_abs_sub_lt (f x₀))]
  intro ε hε
  have hd1 : 0 < |d| + 1 := by positivity
  obtain ⟨δ₀, hδ₀, hb₀⟩ := hf 1 one_pos
  refine ⟨min δ₀ (ε / (|d| + 1)), lt_min hδ₀ (div_pos hε hd1), fun x hx ↦ ?_⟩
  have hx₀ : |x - x₀| < δ₀ := lt_of_lt_of_le hx (min_le_left _ _)
  have hx₁ : |x - x₀| < ε / (|d| + 1) := lt_of_lt_of_le hx (min_le_right _ _)
  calc |f x - f x₀|
      = |(f x - f x₀ - d * (x - x₀)) + d * (x - x₀)| := by ring_nf
    _ ≤ |f x - f x₀ - d * (x - x₀)| + |d * (x - x₀)| := abs_add_le _ _
    _ ≤ 1 * |x - x₀| + |d| * |x - x₀| := by
        rw [abs_mul]
        exact add_le_add (hb₀ x hx₀) le_rfl
    _ = (|d| + 1) * |x - x₀| := by ring
    _ < (|d| + 1) * (ε / (|d| + 1)) := mul_lt_mul_of_pos_left hx₁ hd1
    _ = ε := mul_div_cancel₀ _ hd1.ne'

theorem IsOrderedDiffAt.continuousAt {f : 𝒩 → 𝒩} {x₀ : 𝒩}
    (hf : IsOrderedDiffAt f x₀) : ContinuousAt f x₀ :=
  hf.hasOrderedDerivAt.continuousAt

/-- Characterization of `HasOrderedDerivAt f d x₀` as convergence of the difference quotient
`(f x - f x₀) / (x - x₀)` to `d` along the punctured neighborhood filter `nhdsWithin x₀ {x₀}ᶜ`. -/
theorem hasOrderedDerivAt_iff_tendsto_slope {f : 𝒩 → 𝒩} {d x₀ : 𝒩} :
    HasOrderedDerivAt f d x₀ ↔
      Filter.Tendsto (fun x ↦ (f x - f x₀) / (x - x₀)) (nhdsWithin x₀ {x₀}ᶜ) (nhds d) := by
  rw [(nhds_basis_abs_sub_lt d).tendsto_right_iff]
  constructor
  · intro hf ε hε
    obtain ⟨δ, hδ, hb⟩ := hf (ε / 2) (half_pos hε)
    rw [eventually_nhdsWithin_iff]
    filter_upwards [(nhds_basis_abs_sub_lt x₀).mem_of_mem hδ] with x hx hx_ne
    have hsub_ne : x - x₀ ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hx_ne)
    have hsub_pos : 0 < |x - x₀| := abs_pos.mpr hsub_ne
    have hquot : (f x - f x₀) / (x - x₀) - d = (f x - f x₀ - d * (x - x₀)) / (x - x₀) := by
      field_simp
    rw [hquot, abs_div]
    calc |f x - f x₀ - d * (x - x₀)| / |x - x₀|
        ≤ (ε / 2 * |x - x₀|) / |x - x₀| :=
          div_le_div_of_nonneg_right (hb x hx) hsub_pos.le
      _ = ε / 2 := mul_div_cancel_right₀ _ hsub_pos.ne'
      _ < ε := half_lt_self hε
  · intro ht ε hε
    have hev := ht ε hε
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨δ, hδ, hb⟩ := (nhds_basis_abs_sub_lt x₀).mem_iff.mp hev
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    by_cases hxx₀ : x = x₀
    · subst hxx₀
      simp
    · have hsub_ne : x - x₀ ≠ 0 := sub_ne_zero.mpr hxx₀
      have hsub_pos : 0 < |x - x₀| := abs_pos.mpr hsub_ne
      have hsl : |(f x - f x₀) / (x - x₀) - d| < ε :=
        hb hx (Set.mem_compl_singleton_iff.mpr hxx₀)
      have hprod : (f x - f x₀ - d * (x - x₀)) = ((f x - f x₀) / (x - x₀) - d) * (x - x₀) := by
        field_simp
      rw [hprod, abs_mul]
      exact mul_le_mul_of_nonneg_right hsl.le hsub_pos.le

end OrderTopology

/-! ### 2. Weak local uniform differentiability (`WLUD`, `WLUD^k`, `WLUD^∞`) -/

section WLUDDefs

variable {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩] [TopologicalSpace 𝒩]

/-- A function `f : 𝒩 → 𝒩` is weakly locally uniformly differentiable (`WLUD`) at `x₀` relative to
`A` if there exists an open neighborhood `Ω ⊆ A` of `x₀` on which `f` is ordered-differentiable and
for every `ε > 0` there exists `δ > 0` such that `Ioo (x₀ - δ) (x₀ + δ) ⊆ Ω` and
`|f y - f x - orderedDeriv f x * (y - x)| ≤ ε * |y - x|` for all `x, y ∈ Ioo (x₀ - δ) (x₀ + δ)`. -/
def IsWLUDAt (f : 𝒩 → 𝒩) (A : Set 𝒩) (x₀ : 𝒩) : Prop :=
  ∃ Ω, IsOpen Ω ∧ x₀ ∈ Ω ∧ Ω ⊆ A ∧ (∀ x ∈ Ω, IsOrderedDiffAt f x) ∧
    ∀ ε : 𝒩, 0 < ε → ∃ δ : 𝒩, 0 < δ ∧ Set.Ioo (x₀ - δ) (x₀ + δ) ⊆ Ω ∧
      ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ), ∀ y ∈ Set.Ioo (x₀ - δ) (x₀ + δ),
        |f y - f x - orderedDeriv f x * (y - x)| ≤ ε * |y - x|

theorem isWLUDAt_def (f : 𝒩 → 𝒩) (A : Set 𝒩) (x₀ : 𝒩) :
    IsWLUDAt f A x₀ ↔
      ∃ Ω, IsOpen Ω ∧ x₀ ∈ Ω ∧ Ω ⊆ A ∧ (∀ x ∈ Ω, IsOrderedDiffAt f x) ∧
        ∀ ε : 𝒩, 0 < ε → ∃ δ : 𝒩, 0 < δ ∧ Set.Ioo (x₀ - δ) (x₀ + δ) ⊆ Ω ∧
          ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ), ∀ y ∈ Set.Ioo (x₀ - δ) (x₀ + δ),
            |f y - f x - orderedDeriv f x * (y - x)| ≤ ε * |y - x| :=
  Iff.rfl

/-- A function `f : 𝒩 → 𝒩` is `WLUD` on `A` if it is `WLUD` at every point of `A`. -/
def IsWLUDOn (f : 𝒩 → 𝒩) (A : Set 𝒩) : Prop :=
  ∀ x₀ ∈ A, IsWLUDAt f A x₀

theorem isWLUDOn_def (f : 𝒩 → 𝒩) (A : Set 𝒩) :
    IsWLUDOn f A ↔ ∀ x₀ ∈ A, IsWLUDAt f A x₀ :=
  Iff.rfl

/-- Explicit radius witness predicate for `WLUD^k` at `x₀` with tolerance `ε` and radius `δ > 0`. -/
def IsWLUDOrderWithRadiusAt (k : ℕ) (f : 𝒩 → 𝒩) (A : Set 𝒩) (x₀ ε δ : 𝒩) : Prop :=
  0 < δ ∧ ∃ Ω, IsOpen Ω ∧ x₀ ∈ Ω ∧ Ω ⊆ A ∧ HasIterOrderedDerivOn k f Ω ∧
    Set.Ioo (x₀ - δ) (x₀ + δ) ⊆ Ω ∧
    ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ), ∀ y ∈ Set.Ioo (x₀ - δ) (x₀ + δ),
      |f y - taylorPoly k f x y| ≤ ε * |y - x| ^ k

theorem isWLUDOrderWithRadiusAt_def (k : ℕ) (f : 𝒩 → 𝒩) (A : Set 𝒩) (x₀ ε δ : 𝒩) :
    IsWLUDOrderWithRadiusAt k f A x₀ ε δ ↔
      0 < δ ∧ ∃ Ω, IsOpen Ω ∧ x₀ ∈ Ω ∧ Ω ⊆ A ∧ HasIterOrderedDerivOn k f Ω ∧
        Set.Ioo (x₀ - δ) (x₀ + δ) ⊆ Ω ∧
        ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ), ∀ y ∈ Set.Ioo (x₀ - δ) (x₀ + δ),
          |f y - taylorPoly k f x y| ≤ ε * |y - x| ^ k :=
  Iff.rfl

/-- A function `f : 𝒩 → 𝒩` is `WLUD^k` at `x₀` relative to `A` if `f` is `k` times
ordered-differentiable on an open neighborhood `Ω ⊆ A` of `x₀` and satisfies the uniform order-`k`
Taylor remainder estimate near `x₀` (``). -/
def IsWLUDOrderAt (k : ℕ) (f : 𝒩 → 𝒩) (A : Set 𝒩) (x₀ : 𝒩) : Prop :=
  ∃ Ω, IsOpen Ω ∧ x₀ ∈ Ω ∧ Ω ⊆ A ∧ HasIterOrderedDerivOn k f Ω ∧
    ∀ ε : 𝒩, 0 < ε → ∃ δ : 𝒩, 0 < δ ∧ Set.Ioo (x₀ - δ) (x₀ + δ) ⊆ Ω ∧
      ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ), ∀ y ∈ Set.Ioo (x₀ - δ) (x₀ + δ),
        |f y - taylorPoly k f x y| ≤ ε * |y - x| ^ k

theorem isWLUDOrderAt_def (k : ℕ) (f : 𝒩 → 𝒩) (A : Set 𝒩) (x₀ : 𝒩) :
    IsWLUDOrderAt k f A x₀ ↔
      ∃ Ω, IsOpen Ω ∧ x₀ ∈ Ω ∧ Ω ⊆ A ∧ HasIterOrderedDerivOn k f Ω ∧
        ∀ ε : 𝒩, 0 < ε → ∃ δ : 𝒩, 0 < δ ∧ Set.Ioo (x₀ - δ) (x₀ + δ) ⊆ Ω ∧
          ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ), ∀ y ∈ Set.Ioo (x₀ - δ) (x₀ + δ),
            |f y - taylorPoly k f x y| ≤ ε * |y - x| ^ k :=
  Iff.rfl

/-- A function `f : 𝒩 → 𝒩` is `WLUD^k` on `A` if it is `WLUD^k` at every point of `A`
(``). -/
def IsWLUDOrderOn (k : ℕ) (f : 𝒩 → 𝒩) (A : Set 𝒩) : Prop :=
  ∀ x₀ ∈ A, IsWLUDOrderAt k f A x₀

theorem isWLUDOrderOn_def (k : ℕ) (f : 𝒩 → 𝒩) (A : Set 𝒩) :
    IsWLUDOrderOn k f A ↔ ∀ x₀ ∈ A, IsWLUDOrderAt k f A x₀ :=
  Iff.rfl

/-- A function `f : 𝒩 → 𝒩` is `WLUD^∞` at `x₀` relative to `A` if it is `WLUD^k` at `x₀` for every
`k : ℕ` (``). -/
def IsWLUDInftyAt (f : 𝒩 → 𝒩) (A : Set 𝒩) (x₀ : 𝒩) : Prop :=
  ∀ k : ℕ, IsWLUDOrderAt k f A x₀

theorem isWLUDInftyAt_def (f : 𝒩 → 𝒩) (A : Set 𝒩) (x₀ : 𝒩) :
    IsWLUDInftyAt f A x₀ ↔ ∀ k : ℕ, IsWLUDOrderAt k f A x₀ :=
  Iff.rfl

/-- A function `f : 𝒩 → 𝒩` is `WLUD^∞` on `A` if it is `WLUD^∞` at every point of `A`
(``). -/
def IsWLUDInftyOn (f : 𝒩 → 𝒩) (A : Set 𝒩) : Prop :=
  ∀ x₀ ∈ A, IsWLUDInftyAt f A x₀

theorem isWLUDInftyOn_def (f : 𝒩 → 𝒩) (A : Set 𝒩) :
    IsWLUDInftyOn f A ↔ ∀ x₀ ∈ A, IsWLUDInftyAt f A x₀ :=
  Iff.rfl

/-- Equivalence between `WLUD^1` at `x₀` and `WLUD` at `x₀`. -/
@[simp, grind =]
theorem isWLUDOrderAt_one_iff_isWLUDAt {f : 𝒩 → 𝒩} {A : Set 𝒩} {x₀ : 𝒩} :
    IsWLUDOrderAt 1 f A x₀ ↔ IsWLUDAt f A x₀ := by
  simp only [isWLUDOrderAt_def, isWLUDAt_def, hasIterOrderedDerivOn_one_iff, taylorPoly_one,
    pow_one, sub_add_eq_sub_sub]

/-- Equivalence between `WLUD^1` on `A` and `WLUD` on `A`. -/
@[simp, grind =]
theorem isWLUDOrderOn_one_iff_isWLUDOn {f : 𝒩 → 𝒩} {A : Set 𝒩} :
    IsWLUDOrderOn 1 f A ↔ IsWLUDOn f A := by
  simp only [isWLUDOrderOn_def, isWLUDOn_def, isWLUDOrderAt_one_iff_isWLUDAt]

/-- Extracting an explicit radius witness `δ > 0` for any `ε > 0` from `IsWLUDOrderAt`. -/
theorem IsWLUDOrderAt.exists_isWLUDOrderWithRadiusAt {k : ℕ} {f : 𝒩 → 𝒩} {A : Set 𝒩} {x₀ : 𝒩}
    (hf : IsWLUDOrderAt k f A x₀) {ε : 𝒩} (hε : 0 < ε) :
    ∃ δ : 𝒩, IsWLUDOrderWithRadiusAt k f A x₀ ε δ := by
  obtain ⟨Ω, hΩ_open, hx₀, hΩA, hdiff, hrad⟩ := hf
  obtain ⟨δ, hδ, hsub, hb⟩ := hrad ε hε
  exact ⟨δ, hδ, Ω, hΩ_open, hx₀, hΩA, hdiff, hsub, hb⟩

/-- If `f` is `WLUD` at `x₀` relative to `A`, then `x₀ ∈ A`. -/
theorem IsWLUDAt.mem {f : 𝒩 → 𝒩} {A : Set 𝒩} {x₀ : 𝒩} (h : IsWLUDAt f A x₀) : x₀ ∈ A := by
  obtain ⟨Ω, _, hx₀, hΩA, _, _⟩ := h
  exact hΩA hx₀

/-- If `f` is `WLUD^k` at `x₀` relative to `A`, then `x₀ ∈ A`. -/
theorem IsWLUDOrderAt.mem {k : ℕ} {f : 𝒩 → 𝒩} {A : Set 𝒩} {x₀ : 𝒩}
    (h : IsWLUDOrderAt k f A x₀) : x₀ ∈ A := by
  obtain ⟨Ω, _, hx₀, hΩA, _, _⟩ := h
  exact hΩA hx₀

/-- Any set `A` on which some function is `WLUD` at every point is necessarily open. -/
theorem IsWLUDOn.isOpen {f : 𝒩 → 𝒩} {A : Set 𝒩} (h : IsWLUDOn f A) : IsOpen A := by
  rw [isOpen_iff_forall_mem_open]
  intro x₀ hx₀
  obtain ⟨Ω, hΩ_open, hx₀Ω, hΩA, _, _⟩ := h x₀ hx₀
  exact ⟨Ω, hΩA, hΩ_open, hx₀Ω⟩

/-- Any set `A` on which some function is `WLUD^k` at every point is necessarily open. -/
theorem IsWLUDOrderOn.isOpen {k : ℕ} {f : 𝒩 → 𝒩} {A : Set 𝒩}
    (h : IsWLUDOrderOn k f A) : IsOpen A := by
  rw [isOpen_iff_forall_mem_open]
  intro x₀ hx₀
  obtain ⟨Ω, hΩ_open, hx₀Ω, hΩA, _, _⟩ := h x₀ hx₀
  exact ⟨Ω, hΩA, hΩ_open, hx₀Ω⟩

theorem IsWLUDAt.mono_set {f : 𝒩 → 𝒩} {A B : Set 𝒩} {x₀ : 𝒩}
    (h : IsWLUDAt f A x₀) (hAB : A ⊆ B) : IsWLUDAt f B x₀ := by
  obtain ⟨Ω, hΩ_open, hx₀, hΩA, hdiff, hb⟩ := h
  exact ⟨Ω, hΩ_open, hx₀, hΩA.trans hAB, hdiff, hb⟩

theorem IsWLUDOrderAt.mono_set {k : ℕ} {f : 𝒩 → 𝒩} {A B : Set 𝒩} {x₀ : 𝒩}
    (h : IsWLUDOrderAt k f A x₀) (hAB : A ⊆ B) : IsWLUDOrderAt k f B x₀ := by
  obtain ⟨Ω, hΩ_open, hx₀, hΩA, hdiff, hb⟩ := h
  exact ⟨Ω, hΩ_open, hx₀, hΩA.trans hAB, hdiff, hb⟩

/-- Pointwise ordered differentiability extracted from `IsWLUDAt`. -/
theorem IsWLUDAt.isOrderedDiffAt {f : 𝒩 → 𝒩} {A : Set 𝒩} {x₀ : 𝒩}
    (hf : IsWLUDAt f A x₀) : IsOrderedDiffAt f x₀ := by
  obtain ⟨Ω, _, hx₀Ω, _, hdiff, _⟩ := hf
  exact hdiff x₀ hx₀Ω

end WLUDDefs

end Nonarchimedean

end Papers.arxiv_2108_12933
