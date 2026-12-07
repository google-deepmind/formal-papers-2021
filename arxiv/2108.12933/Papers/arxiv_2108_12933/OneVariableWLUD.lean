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


public import Papers.arxiv_2108_12933.OneVariableDefs

import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Order.Field

/-!
# Regularity and Closure Properties of `WLUD` and `WLUD^2` Functions

This module proves $C^1$ and $C^2$ regularity, derivative inheritance, local congruence, and
algebraic/compositional closure (`+`, `-`, scalar multiplication, `*`, and `∘`) for `WLUD`
functions over a linearly ordered field `𝒩`, as well as $C^2$ regularity (`iterOrderedDeriv 2 f`
continuous) and `WLUD` inheritance (`orderedDeriv f` is `WLUD`) for `WLUD^2` functions, following
Section 2 of Khodr Shamseddine (`arXiv:2108.12933v2`).

## Main declarations

* `Nonarchimedean.IsWLUDAt.continuousAt_orderedDeriv`: every `WLUD` function is $C^1$
  (`orderedDeriv f` is continuous).
* `Nonarchimedean.IsWLUDOrderAt.isWLUDAt_orderedDeriv`,
  `Nonarchimedean.IsWLUDOrderAt.continuousAt_iterOrderedDeriv_two`,
  `Nonarchimedean.IsWLUDOrderAt.isWLUDAt`: every `WLUD^2` function has a `WLUD` first derivative,
  a continuous second derivative ($C^2$), and is itself `WLUD`.
* `Nonarchimedean.IsWLUDAt.add`, `Nonarchimedean.IsWLUDAt.neg`, `Nonarchimedean.IsWLUDAt.sub`,
  `Nonarchimedean.IsWLUDAt.const_mul`, `Nonarchimedean.IsWLUDAt.mul`,
  `Nonarchimedean.IsWLUDAt.comp`: closure of `WLUD` under arithmetic operations and composition.
* `Nonarchimedean.IsWLUDOrderAt.neg`, `Nonarchimedean.IsWLUDOrderAt.const_mul`,
  `Nonarchimedean.isWLUDOrderAt_const`, `Nonarchimedean.isWLUDOrderAt_two_id`: `WLUD^k` /
  `WLUD^2` closure under negation and scaling and base cases for constants and the identity.

## Source correspondence

* Section 2 prose properties (lines 115–119, 191–200): $C^1$ / $C^2$ regularity and algebraic
  and compositional closure of `WLUD` functions.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_12933

namespace Nonarchimedean

private lemma mem_Ioo_sub_add_iff {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩]
    [IsStrictOrderedRing 𝒩] {x x₀ δ : 𝒩} :
    x ∈ Set.Ioo (x₀ - δ) (x₀ + δ) ↔ |x - x₀| < δ := by
  rw [Set.mem_Ioo, abs_sub_lt_iff]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma abs_sub_le_of_linear_bound {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩]
    [IsStrictOrderedRing 𝒩] {f : 𝒩 → 𝒩} {x y d : 𝒩}
    (h : |f y - f x - d * (y - x)| ≤ 1 * |y - x|) :
    |f y - f x| ≤ (|d| + 1) * |y - x| := by
  calc |f y - f x|
      = |(f y - f x - d * (y - x)) + d * (y - x)| := by ring_nf
    _ ≤ |f y - f x - d * (y - x)| + |d * (y - x)| := abs_add_le _ _
    _ ≤ 1 * |y - x| + |d| * |y - x| := by
        rw [abs_mul]
        exact add_le_add h le_rfl
    _ = (|d| + 1) * |y - x| := by ring

section WLUDStrict

variable {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩]

theorem IsWLUDOrderWithRadiusAt.mono_radius [TopologicalSpace 𝒩] {k : ℕ} {f : 𝒩 → 𝒩}
    {A : Set 𝒩} {x₀ ε δ δ' : 𝒩}
    (h : IsWLUDOrderWithRadiusAt k f A x₀ ε δ) (hδ' : 0 < δ') (hle : δ' ≤ δ) :
    IsWLUDOrderWithRadiusAt k f A x₀ ε δ' := by
  obtain ⟨_, Ω, hΩ_open, hx₀, hΩA, hdiff, hsub, hb⟩ := h
  have hIoo : Set.Ioo (x₀ - δ') (x₀ + δ') ⊆ Set.Ioo (x₀ - δ) (x₀ + δ) := fun z hz ↦
    mem_Ioo_sub_add_iff.mpr (lt_of_lt_of_le (mem_Ioo_sub_add_iff.mp hz) hle)
  exact ⟨hδ', Ω, hΩ_open, hx₀, hΩA, hdiff, hIoo.trans hsub,
    fun x hx y hy ↦ hb x (hIoo hx) y (hIoo hy)⟩

/-- Symmetric two-point uniform remainder estimate implies uniform oscillation bound `2 * ε` on
`orderedDeriv f`. -/
theorem abs_orderedDeriv_sub_le_two_mul {f : 𝒩 → 𝒩} {x₀ ε δ : 𝒩}
    (h : ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ), ∀ y ∈ Set.Ioo (x₀ - δ) (x₀ + δ),
      |f y - f x - orderedDeriv f x * (y - x)| ≤ ε * |y - x|)
    {x y : 𝒩} (hx : x ∈ Set.Ioo (x₀ - δ) (x₀ + δ)) (hy : y ∈ Set.Ioo (x₀ - δ) (x₀ + δ))
    (hε : 0 ≤ ε) :
    |orderedDeriv f y - orderedDeriv f x| ≤ 2 * ε := by
  by_cases hxy : y = x
  · subst hxy
    simpa using mul_nonneg zero_le_two hε
  · have hpos : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    have h₁ := h x hx y hy
    have h₂ : |f x - f y - orderedDeriv f y * (x - y)| ≤ ε * |y - x| := by
      have h₂' := h y hy x hx
      rwa [abs_sub_comm x y] at h₂'
    have hid : (orderedDeriv f y - orderedDeriv f x) * (y - x) =
        (f y - f x - orderedDeriv f x * (y - x)) +
          (f x - f y - orderedDeriv f y * (x - y)) := by ring
    have hmul : |orderedDeriv f y - orderedDeriv f x| * |y - x| ≤ (2 * ε) * |y - x| := by
      calc |orderedDeriv f y - orderedDeriv f x| * |y - x|
          = |(orderedDeriv f y - orderedDeriv f x) * (y - x)| := (abs_mul _ _).symm
        _ = |(f y - f x - orderedDeriv f x * (y - x)) +
              (f x - f y - orderedDeriv f y * (x - y))| := by rw [hid]
        _ ≤ |f y - f x - orderedDeriv f x * (y - x)| +
              |f x - f y - orderedDeriv f y * (x - y)| := abs_add_le _ _
        _ ≤ ε * |y - x| + ε * |y - x| := add_le_add h₁ h₂
        _ = (2 * ε) * |y - x| := by ring
    exact le_of_mul_le_mul_right hmul hpos

private lemma second_diff_uniform_bounds {f : 𝒩 → 𝒩} {x₀ ε δ : 𝒩}
    (hε : 0 ≤ ε)
    (hb : ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ), ∀ y ∈ Set.Ioo (x₀ - δ) (x₀ + δ),
      |f y - taylorPoly 2 f x y| ≤ ε * |y - x| ^ 2)
    {x y : 𝒩} (hx : x ∈ Set.Ioo (x₀ - δ / 3) (x₀ + δ / 3))
    (hy : y ∈ Set.Ioo (x₀ - δ / 3) (x₀ + δ / 3)) :
    |iterOrderedDeriv 2 f y - iterOrderedDeriv 2 f x| ≤ 8 * ε ∧
      |orderedDeriv f y - orderedDeriv f x - iterOrderedDeriv 2 f x * (y - x)| ≤
        6 * ε * |y - x| := by
  by_cases hxy : y = x
  · subst hxy
    simp only [sub_self, abs_zero, mul_zero]
    exact ⟨by linarith, le_rfl⟩
  · rw [mem_Ioo_sub_add_iff] at hx hy
    have hδ : 0 < δ := by linarith [abs_nonneg (x - x₀)]
    let h := y - x
    have hh_pos : 0 < |h| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    have hx_in : x ∈ Set.Ioo (x₀ - δ) (x₀ + δ) := mem_Ioo_sub_add_iff.mpr (by linarith)
    have hy_in : y ∈ Set.Ioo (x₀ - δ) (x₀ + δ) := mem_Ioo_sub_add_iff.mpr (by linarith)
    let z := x + 2 * h
    have hz_in : z ∈ Set.Ioo (x₀ - δ) (x₀ + δ) := by
      rw [mem_Ioo_sub_add_iff]
      have hz_eq : z - x₀ = 2 * (y - x₀) - (x - x₀) := by dsimp [z, h]; ring
      rw [hz_eq]
      have htri := abs_sub (2 * (y - x₀)) (x - x₀)
      rw [abs_mul, abs_of_pos (zero_lt_two' 𝒩)] at htri
      linarith
    have he₁ := hb x hx_in y hy_in
    have he₂ := hb x hx_in z hz_in
    have he₃ := hb y hy_in x hx_in
    have he₄ := hb y hy_in z hz_in
    simp only [taylorPoly_two] at he₁ he₂ he₃ he₄
    rw [show z - x = 2 * h from by dsimp [z]; ring,
      abs_mul, abs_of_pos (zero_lt_two' 𝒩)] at he₂
    rw [show x - y = -h from by dsimp [h]; ring, abs_neg] at he₃
    rw [show z - y = h from by dsimp [z, h]; ring] at he₄
    let r₁ := f y - (f x + orderedDeriv f x * h + iterOrderedDeriv 2 f x / 2 * h ^ 2)
    let r₂ := f z - (f x + orderedDeriv f x * (2 * h) + iterOrderedDeriv 2 f x / 2 * (2 * h) ^ 2)
    let r₃ := f x - (f y + orderedDeriv f y * (-h) + iterOrderedDeriv 2 f y / 2 * (-h) ^ 2)
    let r₄ := f z - (f y + orderedDeriv f y * h + iterOrderedDeriv 2 f y / 2 * h ^ 2)
    have hr₁ : |r₁| ≤ ε * |h| ^ 2 := he₁
    have hr₂ : |r₂| ≤ 4 * ε * |h| ^ 2 := by
      calc |r₂| ≤ ε * (2 * |h|) ^ 2 := he₂
        _ = 4 * ε * |h| ^ 2 := by ring
    have hr₃ : |r₃| ≤ ε * |h| ^ 2 := he₃
    have hr₄ : |r₄| ≤ ε * |h| ^ 2 := he₄
    have hid₂ : (iterOrderedDeriv 2 f y - iterOrderedDeriv 2 f x) * h ^ 2 =
        r₂ - 2 * r₁ - r₃ - r₄ := by dsimp [r₁, r₂, r₃, r₄]; ring
    have htri₂ : |r₂ - 2 * r₁ - r₃ - r₄| ≤ |r₂| + 2 * |r₁| + |r₃| + |r₄| := by
      have t3 := abs_sub r₂ (2 * r₁)
      rw [abs_mul, abs_of_pos (zero_lt_two' 𝒩)] at t3
      linarith [abs_sub (r₂ - 2 * r₁ - r₃) r₄, abs_sub (r₂ - 2 * r₁) r₃]
    have hsq_pos : 0 < |h| ^ 2 := pow_pos hh_pos 2
    have hbound_d2 : |iterOrderedDeriv 2 f y - iterOrderedDeriv 2 f x| ≤ 8 * ε := by
      have hmul : |iterOrderedDeriv 2 f y - iterOrderedDeriv 2 f x| * |h| ^ 2 ≤
          (8 * ε) * |h| ^ 2 := by
        calc |iterOrderedDeriv 2 f y - iterOrderedDeriv 2 f x| * |h| ^ 2
            = |(iterOrderedDeriv 2 f y - iterOrderedDeriv 2 f x) * h ^ 2| := by
                rw [abs_mul, abs_pow]
          _ = |r₂ - 2 * r₁ - r₃ - r₄| := by rw [hid₂]
          _ ≤ 4 * ε * |h| ^ 2 + 2 * (ε * |h| ^ 2) + ε * |h| ^ 2 + ε * |h| ^ 2 := by linarith
          _ = (8 * ε) * |h| ^ 2 := by ring
      exact le_of_mul_le_mul_right hmul hsq_pos
    have hid₁ : (orderedDeriv f y - orderedDeriv f x - iterOrderedDeriv 2 f x * h) * h =
        r₁ + r₃ + (iterOrderedDeriv 2 f y - iterOrderedDeriv 2 f x) / 2 * h ^ 2 := by
      dsimp [r₁, r₃]; ring
    have hhalf : |(iterOrderedDeriv 2 f y - iterOrderedDeriv 2 f x) / 2 * h ^ 2| ≤
        4 * ε * |h| ^ 2 := by
      rw [abs_mul, abs_div, abs_of_pos (zero_lt_two' 𝒩), abs_pow]
      exact mul_le_mul_of_nonneg_right (by linarith) hsq_pos.le
    have hbound_d1 : |orderedDeriv f y - orderedDeriv f x - iterOrderedDeriv 2 f x * h| ≤
        6 * ε * |h| := by
      have hmul : |orderedDeriv f y - orderedDeriv f x - iterOrderedDeriv 2 f x * h| * |h| ≤
          (6 * ε * |h|) * |h| := by
        calc |orderedDeriv f y - orderedDeriv f x - iterOrderedDeriv 2 f x * h| * |h|
            = |r₁ + r₃ + (iterOrderedDeriv 2 f y - iterOrderedDeriv 2 f x) / 2 * h ^ 2| := by
                rw [← abs_mul, hid₁]
          _ ≤ ε * |h| ^ 2 + ε * |h| ^ 2 + 4 * ε * |h| ^ 2 := by
                linarith [abs_add_le (r₁ + r₃)
                    ((iterOrderedDeriv 2 f y - iterOrderedDeriv 2 f x) / 2 * h ^ 2),
                  abs_add_le r₁ r₃]
          _ = (6 * ε * |h|) * |h| := by ring
      exact le_of_mul_le_mul_right hmul hh_pos
    exact ⟨hbound_d2, hbound_d1⟩

section TopNotOrdered

variable [TopologicalSpace 𝒩]

/-- If `f` is `WLUD^2` at `x₀` relative to `A`, then `orderedDeriv f` is `WLUD` at `x₀` relative
to `A`. -/
theorem IsWLUDOrderAt.isWLUDAt_orderedDeriv {f : 𝒩 → 𝒩} {A : Set 𝒩} {x₀ : 𝒩}
    (hf : IsWLUDOrderAt 2 f A x₀) : IsWLUDAt (orderedDeriv f) A x₀ := by
  obtain ⟨Ω, hΩ_open, hx₀Ω, hΩA, hdiff, hb⟩ := hf
  refine ⟨Ω, hΩ_open, hx₀Ω, hΩA, fun x hx ↦ hdiff 1 (by decide) x hx, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hsub, hbound⟩ := hb (ε / 6) (by linarith)
  have hIoo : Set.Ioo (x₀ - δ / 3) (x₀ + δ / 3) ⊆ Set.Ioo (x₀ - δ) (x₀ + δ) := fun z hz ↦
    mem_Ioo_sub_add_iff.mpr (by linarith [mem_Ioo_sub_add_iff.mp hz])
  refine ⟨δ / 3, by linarith, hIoo.trans hsub, fun x hx y hy ↦ ?_⟩
  have h2 := (second_diff_uniform_bounds (by linarith) hbound hx hy).2
  change |orderedDeriv f y - orderedDeriv f x -
      orderedDeriv (orderedDeriv f) x * (y - x)| ≤ ε * |y - x|
  rw [← iterOrderedDeriv_one f, ← iterOrderedDeriv_succ 1 f]
  calc |orderedDeriv f y - orderedDeriv f x - iterOrderedDeriv 2 f x * (y - x)|
      ≤ 6 * (ε / 6) * |y - x| := h2
    _ = ε * |y - x| := by ring

theorem IsWLUDOrderOn.isWLUDOn_orderedDeriv {f : 𝒩 → 𝒩} {A : Set 𝒩}
    (hf : IsWLUDOrderOn 2 f A) : IsWLUDOn (orderedDeriv f) A :=
  fun x₀ hx₀ ↦ (hf x₀ hx₀).isWLUDAt_orderedDeriv

/-- Closure of `IsWLUDAt` under addition. -/
theorem IsWLUDAt.add {f g : 𝒩 → 𝒩} {A : Set 𝒩} {x₀ : 𝒩}
    (hf : IsWLUDAt f A x₀) (hg : IsWLUDAt g A x₀) :
    IsWLUDAt (fun x ↦ f x + g x) A x₀ := by
  obtain ⟨Ω₁, hΩ₁_open, hx₀₁, hΩ₁A, hdiff₁, hb₁⟩ := hf
  obtain ⟨Ω₂, hΩ₂_open, hx₀₂, _, hdiff₂, hb₂⟩ := hg
  refine ⟨Ω₁ ∩ Ω₂, hΩ₁_open.inter hΩ₂_open, ⟨hx₀₁, hx₀₂⟩, Set.inter_subset_left.trans hΩ₁A,
    fun x hx ↦ (hdiff₁ x hx.1).add (hdiff₂ x hx.2), fun ε hε ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, hsub₁, hbound₁⟩ := hb₁ (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hsub₂, hbound₂⟩ := hb₂ (ε / 2) (half_pos hε)
  let δ := min δ₁ δ₂
  have hI₁ : Set.Ioo (x₀ - δ) (x₀ + δ) ⊆ Set.Ioo (x₀ - δ₁) (x₀ + δ₁) := fun z hz ↦
    mem_Ioo_sub_add_iff.mpr (lt_of_lt_of_le (mem_Ioo_sub_add_iff.mp hz) (min_le_left _ _))
  have hI₂ : Set.Ioo (x₀ - δ) (x₀ + δ) ⊆ Set.Ioo (x₀ - δ₂) (x₀ + δ₂) := fun z hz ↦
    mem_Ioo_sub_add_iff.mpr (lt_of_lt_of_le (mem_Ioo_sub_add_iff.mp hz) (min_le_right _ _))
  refine ⟨δ, lt_min hδ₁ hδ₂, fun z hz ↦ ⟨hsub₁ (hI₁ hz), hsub₂ (hI₂ hz)⟩, fun x hx y hy ↦ ?_⟩
  have hder := orderedDeriv_add (hdiff₁ x (hsub₁ (hI₁ hx))) (hdiff₂ x (hsub₂ (hI₂ hx)))
  have hsplit : f y + g y - (f x + g x) - orderedDeriv (fun t ↦ f t + g t) x * (y - x) =
      (f y - f x - orderedDeriv f x * (y - x)) +
        (g y - g x - orderedDeriv g x * (y - x)) := by rw [hder]; ring
  rw [hsplit]
  linarith [abs_add_le (f y - f x - orderedDeriv f x * (y - x))
      (g y - g x - orderedDeriv g x * (y - x)),
    hbound₁ x (hI₁ hx) y (hI₁ hy), hbound₂ x (hI₂ hx) y (hI₂ hy),
    show ε / 2 * |y - x| + ε / 2 * |y - x| = ε * |y - x| by ring]

theorem IsWLUDOn.add {f g : 𝒩 → 𝒩} {A : Set 𝒩}
    (hf : IsWLUDOn f A) (hg : IsWLUDOn g A) :
    IsWLUDOn (fun x ↦ f x + g x) A :=
  fun x₀ hx₀ ↦ (hf x₀ hx₀).add (hg x₀ hx₀)

/-- Closure of `IsWLUDAt` under negation. -/
theorem IsWLUDAt.neg {f : 𝒩 → 𝒩} {A : Set 𝒩} {x₀ : 𝒩}
    (hf : IsWLUDAt f A x₀) : IsWLUDAt (fun x ↦ -f x) A x₀ := by
  obtain ⟨Ω, hΩ_open, hx₀, hΩA, hdiff, hb⟩ := hf
  refine ⟨Ω, hΩ_open, hx₀, hΩA, fun x hx ↦ (hdiff x hx).neg, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hsub, hbound⟩ := hb ε hε
  refine ⟨δ, hδ, hsub, fun x hx y hy ↦ ?_⟩
  have hneg : -f y - -f x - orderedDeriv (fun t ↦ -f t) x * (y - x) =
      -(f y - f x - orderedDeriv f x * (y - x)) := by rw [orderedDeriv_neg]; ring
  rw [hneg, abs_neg]
  exact hbound x hx y hy

theorem IsWLUDOn.neg {f : 𝒩 → 𝒩} {A : Set 𝒩}
    (hf : IsWLUDOn f A) : IsWLUDOn (fun x ↦ -f x) A :=
  fun x₀ hx₀ ↦ (hf x₀ hx₀).neg

/-- Closure of `IsWLUDAt` under subtraction. -/
theorem IsWLUDAt.sub {f g : 𝒩 → 𝒩} {A : Set 𝒩} {x₀ : 𝒩}
    (hf : IsWLUDAt f A x₀) (hg : IsWLUDAt g A x₀) :
    IsWLUDAt (fun x ↦ f x - g x) A x₀ := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem IsWLUDOn.sub {f g : 𝒩 → 𝒩} {A : Set 𝒩}
    (hf : IsWLUDOn f A) (hg : IsWLUDOn g A) :
    IsWLUDOn (fun x ↦ f x - g x) A :=
  fun x₀ hx₀ ↦ (hf x₀ hx₀).sub (hg x₀ hx₀)

/-- Closure of `IsWLUDAt` under scalar multiplication. -/
theorem IsWLUDAt.const_mul (c : 𝒩) {f : 𝒩 → 𝒩} {A : Set 𝒩} {x₀ : 𝒩}
    (hf : IsWLUDAt f A x₀) : IsWLUDAt (fun x ↦ c * f x) A x₀ := by
  obtain ⟨Ω, hΩ_open, hx₀, hΩA, hdiff, hb⟩ := hf
  refine ⟨Ω, hΩ_open, hx₀, hΩA, fun x hx ↦ (hdiff x hx).const_mul c, fun ε hε ↦ ?_⟩
  have hc1 : 0 < |c| + 1 := by positivity
  obtain ⟨δ, hδ, hsub, hbound⟩ := hb (ε / (|c| + 1)) (div_pos hε hc1)
  refine ⟨δ, hδ, hsub, fun x hx y hy ↦ ?_⟩
  have hfac : c * f y - c * f x - orderedDeriv (fun t ↦ c * f t) x * (y - x) =
      c * (f y - f x - orderedDeriv f x * (y - x)) := by rw [orderedDeriv_const_mul]; ring
  rw [hfac, abs_mul]
  calc |c| * |f y - f x - orderedDeriv f x * (y - x)|
      ≤ (|c| + 1) * (ε / (|c| + 1) * |y - x|) :=
        mul_le_mul (by linarith) (hbound x hx y hy) (abs_nonneg _) (by positivity)
    _ = ε * |y - x| := by rw [← mul_assoc, mul_div_cancel₀ _ hc1.ne']

theorem IsWLUDOn.const_mul (c : 𝒩) {f : 𝒩 → 𝒩} {A : Set 𝒩}
    (hf : IsWLUDOn f A) : IsWLUDOn (fun x ↦ c * f x) A :=
  fun x₀ hx₀ ↦ (hf x₀ hx₀).const_mul c

/-- Closure of `IsWLUDOrderAt` under negation (for arbitrary order `k`). -/
theorem IsWLUDOrderAt.neg {k : ℕ} {f : 𝒩 → 𝒩} {A : Set 𝒩} {x₀ : 𝒩}
    (hf : IsWLUDOrderAt k f A x₀) : IsWLUDOrderAt k (fun x ↦ -f x) A x₀ := by
  obtain ⟨Ω, hΩ_open, hx₀, hΩA, hdiff, hb⟩ := hf
  have hdiff_neg : HasIterOrderedDerivOn k (fun x ↦ -f x) Ω := fun j hj x hx ↦ by
    rw [iterOrderedDeriv_neg]
    exact (hdiff j hj x hx).neg
  refine ⟨Ω, hΩ_open, hx₀, hΩA, hdiff_neg, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hsub, hbound⟩ := hb ε hε
  refine ⟨δ, hδ, hsub, fun x hx y hy ↦ ?_⟩
  have ht : taylorPoly k (fun t ↦ -f t) x y = -taylorPoly k f x y := by
    simp only [taylorPoly_def, iterOrderedDeriv_neg, neg_div, neg_mul, Finset.sum_neg_distrib]
  rw [ht, show -f y - -taylorPoly k f x y = -(f y - taylorPoly k f x y) by ring, abs_neg]
  exact hbound x hx y hy

theorem IsWLUDOrderOn.neg {k : ℕ} {f : 𝒩 → 𝒩} {A : Set 𝒩}
    (hf : IsWLUDOrderOn k f A) : IsWLUDOrderOn k (fun x ↦ -f x) A :=
  fun x₀ hx₀ ↦ (hf x₀ hx₀).neg

/-- Closure of `IsWLUDOrderAt` under scalar multiplication (for arbitrary order `k`). -/
theorem IsWLUDOrderAt.const_mul {k : ℕ} (c : 𝒩) {f : 𝒩 → 𝒩} {A : Set 𝒩} {x₀ : 𝒩}
    (hf : IsWLUDOrderAt k f A x₀) : IsWLUDOrderAt k (fun x ↦ c * f x) A x₀ := by
  obtain ⟨Ω, hΩ_open, hx₀, hΩA, hdiff, hb⟩ := hf
  have hdiff_cmul : HasIterOrderedDerivOn k (fun x ↦ c * f x) Ω := fun j hj x hx ↦ by
    rw [iterOrderedDeriv_const_mul]
    exact (hdiff j hj x hx).const_mul c
  refine ⟨Ω, hΩ_open, hx₀, hΩA, hdiff_cmul, fun ε hε ↦ ?_⟩
  have hc1 : 0 < |c| + 1 := by positivity
  obtain ⟨δ, hδ, hsub, hbound⟩ := hb (ε / (|c| + 1)) (div_pos hε hc1)
  refine ⟨δ, hδ, hsub, fun x hx y hy ↦ ?_⟩
  have ht : taylorPoly k (fun t ↦ c * f t) x y = c * taylorPoly k f x y := by
    rw [taylorPoly_def, taylorPoly_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iterOrderedDeriv_const_mul]
    ring
  rw [ht, show c * f y - c * taylorPoly k f x y = c * (f y - taylorPoly k f x y) by ring, abs_mul]
  calc |c| * |f y - taylorPoly k f x y|
      ≤ (|c| + 1) * (ε / (|c| + 1) * |y - x| ^ k) :=
        mul_le_mul (by linarith) (hbound x hx y hy) (abs_nonneg _) (by positivity)
    _ = ε * |y - x| ^ k := by rw [← mul_assoc, mul_div_cancel₀ _ hc1.ne']

theorem IsWLUDOrderOn.const_mul {k : ℕ} (c : 𝒩) {f : 𝒩 → 𝒩} {A : Set 𝒩}
    (hf : IsWLUDOrderOn k f A) : IsWLUDOrderOn k (fun x ↦ c * f x) A :=
  fun x₀ hx₀ ↦ (hf x₀ hx₀).const_mul c

end TopNotOrdered

end WLUDStrict

private lemma abs_sub_le_tri {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩]
    {a b c : 𝒩} : |a - b| ≤ |a - c| + |b - c| := by
  calc |a - b| = |(a - c) - (b - c)| := by ring_nf
    _ ≤ |a - c| + |b - c| := abs_sub _ _

section WLUDTopology

variable {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩]
  [TopologicalSpace 𝒩] [OrderTopology 𝒩]

private lemma mem_nhds_ball_bound {g : 𝒩 → 𝒩} {x₀ : 𝒩} (hg : ContinuousAt g x₀) :
    ∃ r > 0, ∀ x, |x - x₀| < r → |g x| ≤ |g x₀| + 1 := by
  obtain ⟨r, hr, hball⟩ := (nhds_basis_abs_sub_lt x₀).mem_iff.mp
    ((nhds_basis_abs_sub_lt (g x₀)).mem_of_mem one_pos |> hg)
  refine ⟨r, hr, fun x hx ↦ ?_⟩
  have h1 : |g x - g x₀| < 1 := hball hx
  have htri := abs_add_le (g x - g x₀) (g x₀)
  rw [sub_add_cancel] at htri
  linarith

theorem IsWLUDAt.of_open_subset {f : 𝒩 → 𝒩} {A U : Set 𝒩} {x₀ : 𝒩}
    (h : IsWLUDAt f A x₀) (hU : IsOpen U) (hx₀U : x₀ ∈ U) : IsWLUDAt f (A ∩ U) x₀ := by
  obtain ⟨Ω, hΩ_open, hx₀Ω, hΩA, hdiff, hb⟩ := h
  obtain ⟨r, hr, hrU⟩ := (nhds_basis_abs_sub_lt x₀).mem_iff.mp (hU.mem_nhds hx₀U)
  refine ⟨Ω ∩ U, hΩ_open.inter hU, ⟨hx₀Ω, hx₀U⟩, Set.inter_subset_inter_left U hΩA,
    fun x hx ↦ hdiff x hx.1, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hsub, hbound⟩ := hb ε hε
  refine ⟨min δ r, lt_min hδ hr, fun z hz ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [mem_Ioo_sub_add_iff] at hz
    exact ⟨hsub (mem_Ioo_sub_add_iff.mpr (lt_of_lt_of_le hz (min_le_left _ _))),
      hrU (lt_of_lt_of_le hz (min_le_right _ _))⟩
  · rw [mem_Ioo_sub_add_iff] at hx hy
    exact hbound x (mem_Ioo_sub_add_iff.mpr (lt_of_lt_of_le hx (min_le_left _ _)))
      y (mem_Ioo_sub_add_iff.mpr (lt_of_lt_of_le hy (min_le_left _ _)))

theorem IsWLUDOrderAt.of_open_subset {k : ℕ} {f : 𝒩 → 𝒩} {A U : Set 𝒩} {x₀ : 𝒩}
    (h : IsWLUDOrderAt k f A x₀) (hU : IsOpen U) (hx₀U : x₀ ∈ U) :
    IsWLUDOrderAt k f (A ∩ U) x₀ := by
  obtain ⟨Ω, hΩ_open, hx₀Ω, hΩA, hdiff, hb⟩ := h
  obtain ⟨r, hr, hrU⟩ := (nhds_basis_abs_sub_lt x₀).mem_iff.mp (hU.mem_nhds hx₀U)
  refine ⟨Ω ∩ U, hΩ_open.inter hU, ⟨hx₀Ω, hx₀U⟩, Set.inter_subset_inter_left U hΩA,
    hdiff.mono Set.inter_subset_left, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hsub, hbound⟩ := hb ε hε
  refine ⟨min δ r, lt_min hδ hr, fun z hz ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [mem_Ioo_sub_add_iff] at hz
    exact ⟨hsub (mem_Ioo_sub_add_iff.mpr (lt_of_lt_of_le hz (min_le_left _ _))),
      hrU (lt_of_lt_of_le hz (min_le_right _ _))⟩
  · rw [mem_Ioo_sub_add_iff] at hx hy
    exact hbound x (mem_Ioo_sub_add_iff.mpr (lt_of_lt_of_le hx (min_le_left _ _)))
      y (mem_Ioo_sub_add_iff.mpr (lt_of_lt_of_le hy (min_le_left _ _)))

theorem IsWLUDOn.mono_open {f : 𝒩 → 𝒩} {A B : Set 𝒩}
    (h : IsWLUDOn f B) (hAB : A ⊆ B) (hA : IsOpen A) : IsWLUDOn f A := fun x₀ hx₀ ↦ by
  simpa only [Set.inter_eq_self_of_subset_right hAB] using
    (h x₀ (hAB hx₀)).of_open_subset hA hx₀

theorem IsWLUDOrderOn.mono_open {k : ℕ} {f : 𝒩 → 𝒩} {A B : Set 𝒩}
    (h : IsWLUDOrderOn k f B) (hAB : A ⊆ B) (hA : IsOpen A) : IsWLUDOrderOn k f A :=
  fun x₀ hx₀ ↦ by
    simpa only [Set.inter_eq_self_of_subset_right hAB] using
      (h x₀ (hAB hx₀)).of_open_subset hA hx₀

theorem IsWLUDInftyOn.mono_open {f : 𝒩 → 𝒩} {A B : Set 𝒩}
    (h : IsWLUDInftyOn f B) (hAB : A ⊆ B) (hA : IsOpen A) : IsWLUDInftyOn f A :=
  fun x₀ hx₀ k ↦ ((h x₀ (hAB hx₀) k).of_open_subset hA hx₀).mono_set Set.inter_subset_right

/-- Local congruence of `IsWLUDOrderAt` on an open neighborhood `U` of `x₀`. -/
theorem IsWLUDOrderAt.congr_of_open {k : ℕ} {f g : 𝒩 → 𝒩} {A U : Set 𝒩} {x₀ : 𝒩}
    (hf : IsWLUDOrderAt k f A x₀) (hU : IsOpen U) (hx₀U : x₀ ∈ U) (hfg : Set.EqOn f g U) :
    IsWLUDOrderAt k g A x₀ := by
  obtain ⟨Ω, hΩ_open, hx₀Ω, hΩA, hdiff, hb⟩ := hf
  let Ω' := Ω ∩ U
  have hΩ'_open : IsOpen Ω' := hΩ_open.inter hU
  have heq_iter : ∀ j, Set.EqOn (iterOrderedDeriv j f) (iterOrderedDeriv j g) Ω' := fun j ↦
    iterOrderedDeriv_eqOn_of_isOpen hΩ'_open (hfg.mono Set.inter_subset_right) j
  have hdiff' : HasIterOrderedDerivOn k g Ω' := fun j hj x hx ↦ by
    have hev : iterOrderedDeriv j f =ᶠ[nhds x] iterOrderedDeriv j g :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω', hΩ'_open.mem_nhds hx, heq_iter j⟩
    exact (hdiff j hj x hx.1).congr_of_eventuallyEq hev
  obtain ⟨r, hr, hrU⟩ := (nhds_basis_abs_sub_lt x₀).mem_iff.mp (hU.mem_nhds hx₀U)
  refine ⟨Ω', hΩ'_open, ⟨hx₀Ω, hx₀U⟩, Set.inter_subset_left.trans hΩA, hdiff', fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hsub, hbound⟩ := hb ε hε
  refine ⟨min δ r, lt_min hδ hr, fun z hz ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [mem_Ioo_sub_add_iff] at hz
    exact ⟨hsub (mem_Ioo_sub_add_iff.mpr (lt_of_lt_of_le hz (min_le_left _ _))),
      hrU (lt_of_lt_of_le hz (min_le_right _ _))⟩
  · have hxδ : x ∈ Set.Ioo (x₀ - δ) (x₀ + δ) :=
      mem_Ioo_sub_add_iff.mpr (lt_of_lt_of_le (mem_Ioo_sub_add_iff.mp hx) (min_le_left _ _))
    have hyδ : y ∈ Set.Ioo (x₀ - δ) (x₀ + δ) :=
      mem_Ioo_sub_add_iff.mpr (lt_of_lt_of_le (mem_Ioo_sub_add_iff.mp hy) (min_le_left _ _))
    have hxΩ' : x ∈ Ω' :=
      ⟨hsub hxδ, hrU (lt_of_lt_of_le (mem_Ioo_sub_add_iff.mp hx) (min_le_right _ _))⟩
    have hyU : y ∈ U := hrU (lt_of_lt_of_le (mem_Ioo_sub_add_iff.mp hy) (min_le_right _ _))
    have htaylor : taylorPoly k g x y = taylorPoly k f x y := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [heq_iter j hxΩ']
    rw [← hfg hyU, htaylor]
    exact hbound x hxδ y hyδ

/-- Local congruence of `IsWLUDAt` on an open neighborhood `U` of `x₀`. -/
theorem IsWLUDAt.congr_of_open {f g : 𝒩 → 𝒩} {A U : Set 𝒩} {x₀ : 𝒩}
    (hf : IsWLUDAt f A x₀) (hU : IsOpen U) (hx₀U : x₀ ∈ U) (hfg : Set.EqOn f g U) :
    IsWLUDAt g A x₀ :=
  isWLUDOrderAt_one_iff_isWLUDAt.mp <|
    (isWLUDOrderAt_one_iff_isWLUDAt.mpr hf).congr_of_open hU hx₀U hfg

/-- Every function `WLUD` at `x₀` is continuous at `x₀`. -/
theorem IsWLUDAt.continuousAt {f : 𝒩 → 𝒩} {A : Set 𝒩} {x₀ : 𝒩}
    (hf : IsWLUDAt f A x₀) : ContinuousAt f x₀ :=
  hf.isOrderedDiffAt.continuousAt

/-- Every function `WLUD` at `x₀` is $C^1$ at `x₀`: its ordered derivative `orderedDeriv f` is
continuous at `x₀`. -/
theorem IsWLUDAt.continuousAt_orderedDeriv {f : 𝒩 → 𝒩} {A : Set 𝒩} {x₀ : 𝒩}
    (hf : IsWLUDAt f A x₀) : ContinuousAt (orderedDeriv f) x₀ := by
  rw [ContinuousAt, (nhds_basis_abs_sub_lt x₀).tendsto_iff
    (nhds_basis_abs_sub_lt (orderedDeriv f x₀))]
  intro ε hε
  obtain ⟨_, _, _, _, _, hb⟩ := hf
  obtain ⟨δ, hδ, _, hbound⟩ := hb (ε / 3) (by linarith)
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  have hx₀ : x₀ ∈ Set.Ioo (x₀ - δ) (x₀ + δ) :=
    mem_Ioo_sub_add_iff.mpr (by simpa only [sub_self, abs_zero] using hδ)
  have hx' : x ∈ Set.Ioo (x₀ - δ) (x₀ + δ) := mem_Ioo_sub_add_iff.mpr hx
  have hle := abs_orderedDeriv_sub_le_two_mul hbound hx₀ hx' (by linarith)
  change |orderedDeriv f x - orderedDeriv f x₀| < ε
  linarith

/-- Every function `WLUD^2` at `x₀` is $C^2$ at `x₀`: its second iterated derivative
`iterOrderedDeriv 2 f` is continuous at `x₀`. -/
theorem IsWLUDOrderAt.continuousAt_iterOrderedDeriv_two {f : 𝒩 → 𝒩} {A : Set 𝒩} {x₀ : 𝒩}
    (hf : IsWLUDOrderAt 2 f A x₀) : ContinuousAt (iterOrderedDeriv 2 f) x₀ := by
  rw [ContinuousAt, (nhds_basis_abs_sub_lt x₀).tendsto_iff
    (nhds_basis_abs_sub_lt (iterOrderedDeriv 2 f x₀))]
  intro ε hε
  obtain ⟨_, _, _, _, _, hb⟩ := hf
  obtain ⟨δ, hδ, _, hbound⟩ := hb (ε / 9) (by linarith)
  have hδ3 : 0 < δ / 3 := by linarith
  refine ⟨δ / 3, hδ3, fun x hx ↦ ?_⟩
  have hx₀ : x₀ ∈ Set.Ioo (x₀ - δ / 3) (x₀ + δ / 3) :=
    mem_Ioo_sub_add_iff.mpr (by simpa only [sub_self, abs_zero] using hδ3)
  have hx' : x ∈ Set.Ioo (x₀ - δ / 3) (x₀ + δ / 3) := mem_Ioo_sub_add_iff.mpr hx
  have h2 := (second_diff_uniform_bounds (by linarith) hbound hx₀ hx').1
  change |iterOrderedDeriv 2 f x - iterOrderedDeriv 2 f x₀| < ε
  linarith

theorem IsWLUDOrderAt.isWLUDAt {f : 𝒩 → 𝒩} {A : Set 𝒩} {x₀ : 𝒩}
    (hf : IsWLUDOrderAt 2 f A x₀) : IsWLUDAt f A x₀ := by
  have hcont_d2 : ContinuousAt (iterOrderedDeriv 2 f) x₀ :=
    hf.continuousAt_iterOrderedDeriv_two
  obtain ⟨Ω, hΩ_open, hx₀Ω, hΩA, hdiff, hb⟩ := hf
  obtain ⟨r, hr, hr_bound⟩ := mem_nhds_ball_bound hcont_d2
  let M : 𝒩 := |iterOrderedDeriv 2 f x₀| + 3
  have hM_pos : 0 < M := by positivity
  refine ⟨Ω, hΩ_open, hx₀Ω, hΩA, fun x hx ↦ hdiff 0 (by decide) x hx, fun ε hε ↦ ?_⟩
  obtain ⟨δ₀, hδ₀, hsub, hbound⟩ := hb 1 one_pos
  let δ := min δ₀ (min r (ε / M))
  have hIoo : Set.Ioo (x₀ - δ) (x₀ + δ) ⊆ Set.Ioo (x₀ - δ₀) (x₀ + δ₀) := fun z hz ↦
    mem_Ioo_sub_add_iff.mpr (lt_of_lt_of_le (mem_Ioo_sub_add_iff.mp hz) (min_le_left _ _))
  refine ⟨δ, lt_min hδ₀ (lt_min hr (div_pos hε hM_pos)), hIoo.trans hsub, fun x hx y hy ↦ ?_⟩
  have hx_abs := mem_Ioo_sub_add_iff.mp hx
  have hy_abs := mem_Ioo_sub_add_iff.mp hy
  have hd2_le : |iterOrderedDeriv 2 f x| ≤ |iterOrderedDeriv 2 f x₀| + 1 :=
    hr_bound x (lt_of_lt_of_le hx_abs ((min_le_right _ _).trans (min_le_left _ _)))
  have hxy_lt : |y - x| ≤ 2 * (ε / M) := by
    have hxM : |x - x₀| < ε / M :=
      lt_of_lt_of_le hx_abs ((min_le_right _ _).trans (min_le_right _ _))
    have hyM : |y - x₀| < ε / M :=
      lt_of_lt_of_le hy_abs ((min_le_right _ _).trans (min_le_right _ _))
    linarith [abs_sub_le_tri (a := y) (b := x) (c := x₀)]
  have hb2 := hbound x (hIoo hx) y (hIoo hy)
  rw [taylorPoly_two] at hb2
  have hsplit : f y - f x - orderedDeriv f x * (y - x) =
      (f y - (f x + orderedDeriv f x * (y - x) + iterOrderedDeriv 2 f x / 2 * (y - x) ^ 2)) +
        iterOrderedDeriv 2 f x / 2 * (y - x) ^ 2 := by ring
  rw [hsplit]
  have hquad : |f y - (f x + orderedDeriv f x * (y - x) +
      iterOrderedDeriv 2 f x / 2 * (y - x) ^ 2)| +
      |iterOrderedDeriv 2 f x / 2 * (y - x) ^ 2| ≤ (M / 2 * |y - x|) * |y - x| := by
    rw [abs_mul, abs_div, abs_of_pos (zero_lt_two' 𝒩), abs_pow]
    have hcoef : 1 + |iterOrderedDeriv 2 f x| / 2 ≤ M / 2 := by
      have hnonneg : 0 ≤ |iterOrderedDeriv 2 f x₀| := abs_nonneg _
      have h1 : 1 + |iterOrderedDeriv 2 f x| / 2 ≤ 1 + (|iterOrderedDeriv 2 f x₀| + 1) / 2 := by
        linarith [hd2_le]
      have h2 : 1 + (|iterOrderedDeriv 2 f x₀| + 1) / 2 ≤ M / 2 := by
        change 1 + (|iterOrderedDeriv 2 f x₀| + 1) / 2 ≤ (|iterOrderedDeriv 2 f x₀| + 3) / 2
        linarith
      exact h1.trans h2
    calc |f y - (f x + orderedDeriv f x * (y - x) +
            iterOrderedDeriv 2 f x / 2 * (y - x) ^ 2)| +
            |iterOrderedDeriv 2 f x| / 2 * |y - x| ^ 2
        ≤ (1 + |iterOrderedDeriv 2 f x| / 2) * |y - x| ^ 2 := by linarith
      _ ≤ M / 2 * |y - x| ^ 2 := mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = (M / 2 * |y - x|) * |y - x| := by ring
  have hMxy : M / 2 * |y - x| ≤ ε := by
    calc M / 2 * |y - x|
        ≤ M / 2 * (2 * (ε / M)) := mul_le_mul_of_nonneg_left hxy_lt (by positivity)
      _ = M * (ε / M) := by ring
      _ = ε := mul_div_cancel₀ _ hM_pos.ne'
  calc |(f y - (f x + orderedDeriv f x * (y - x) +
          iterOrderedDeriv 2 f x / 2 * (y - x) ^ 2)) +
          iterOrderedDeriv 2 f x / 2 * (y - x) ^ 2|
      ≤ (M / 2 * |y - x|) * |y - x| :=
        (abs_add_le _ _).trans hquad
    _ ≤ ε * |y - x| := mul_le_mul_of_nonneg_right hMxy (abs_nonneg _)

/-! ### 3. Algebraic and compositional closure of `WLUD` and `WLUD^2` -/

/-- Constant functions are `WLUD` at every point of an open set `A`. -/
theorem isWLUDAt_const (c : 𝒩) {A : Set 𝒩} (hA : IsOpen A) {x₀ : 𝒩} (hx₀ : x₀ ∈ A) :
    IsWLUDAt (fun _ ↦ c) A x₀ := by
  obtain ⟨r, hr, hrA⟩ := (nhds_basis_abs_sub_lt x₀).mem_iff.mp (hA.mem_nhds hx₀)
  refine ⟨A, hA, hx₀, Set.Subset.rfl, fun x _ ↦ isOrderedDiffAt_const c x, fun ε hε ↦ ?_⟩
  refine ⟨r, hr, fun z hz ↦ hrA (mem_Ioo_sub_add_iff.mp hz), fun x _ y _ ↦ ?_⟩
  simp only [orderedDeriv_const, sub_self, zero_mul, abs_zero]
  exact mul_nonneg hε.le (abs_nonneg _)

theorem isWLUDOn_const (c : 𝒩) {A : Set 𝒩} (hA : IsOpen A) :
    IsWLUDOn (fun _ ↦ c) A :=
  fun _ hx₀ ↦ isWLUDAt_const c hA hx₀

/-- Constant functions are `WLUD^k` at every point of an open set `A`. -/
theorem isWLUDOrderAt_const (k : ℕ) (c : 𝒩) {A : Set 𝒩} (hA : IsOpen A) {x₀ : 𝒩}
    (hx₀ : x₀ ∈ A) : IsWLUDOrderAt k (fun _ ↦ c) A x₀ := by
  obtain ⟨r, hr, hrA⟩ := (nhds_basis_abs_sub_lt x₀).mem_iff.mp (hA.mem_nhds hx₀)
  have hdiff : HasIterOrderedDerivOn k (fun _ : 𝒩 ↦ c) A := fun j _ x _ ↦ by
    cases j with
    | zero => exact isOrderedDiffAt_const c x
    | succ j =>
      rw [iterOrderedDeriv_const_succ]
      exact isOrderedDiffAt_const 0 x
  refine ⟨A, hA, hx₀, Set.Subset.rfl, hdiff, fun ε hε ↦ ?_⟩
  refine ⟨r, hr, fun z hz ↦ hrA (mem_Ioo_sub_add_iff.mp hz), fun x _ y _ ↦ ?_⟩
  have ht : taylorPoly k (fun _ : 𝒩 ↦ c) x y = c := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [taylorPoly_succ]
      have hih : taylorPoly m (fun _ : 𝒩 ↦ c) x y = c :=
        ih (fun j hj ↦ hdiff j (Nat.lt_succ_of_lt hj))
      rw [hih, iterOrderedDeriv_const_succ, zero_div, zero_mul, add_zero]
  rw [ht, sub_self, abs_zero]
  exact mul_nonneg hε.le (by positivity)

theorem isWLUDOrderOn_const (k : ℕ) (c : 𝒩) {A : Set 𝒩} (hA : IsOpen A) :
    IsWLUDOrderOn k (fun _ ↦ c) A :=
  fun _ hx₀ ↦ isWLUDOrderAt_const k c hA hx₀

/-- The identity function is `WLUD` at every point of an open set `A`. -/
theorem isWLUDAt_id {A : Set 𝒩} (hA : IsOpen A) {x₀ : 𝒩} (hx₀ : x₀ ∈ A) :
    IsWLUDAt (fun x ↦ x) A x₀ := by
  obtain ⟨r, hr, hrA⟩ := (nhds_basis_abs_sub_lt x₀).mem_iff.mp (hA.mem_nhds hx₀)
  refine ⟨A, hA, hx₀, Set.Subset.rfl, fun x _ ↦ isOrderedDiffAt_id x, fun ε hε ↦ ?_⟩
  refine ⟨r, hr, fun z hz ↦ hrA (mem_Ioo_sub_add_iff.mp hz), fun x _ y _ ↦ ?_⟩
  simp only [orderedDeriv_id, one_mul, sub_self, abs_zero]
  exact mul_nonneg hε.le (abs_nonneg _)

theorem isWLUDOn_id {A : Set 𝒩} (hA : IsOpen A) : IsWLUDOn (fun x ↦ x) A :=
  fun _ hx₀ ↦ isWLUDAt_id hA hx₀

/-- The identity function is `WLUD^2` at every point of an open set `A`. -/
theorem isWLUDOrderAt_two_id {A : Set 𝒩} (hA : IsOpen A) {x₀ : 𝒩} (hx₀ : x₀ ∈ A) :
    IsWLUDOrderAt 2 (fun x ↦ x) A x₀ := by
  obtain ⟨r, hr, hrA⟩ := (nhds_basis_abs_sub_lt x₀).mem_iff.mp (hA.mem_nhds hx₀)
  have hid1 : iterOrderedDeriv 1 (fun x : 𝒩 ↦ x) = fun _ ↦ 1 := by
    ext x
    exact orderedDeriv_id x
  have hid2 : iterOrderedDeriv 2 (fun x : 𝒩 ↦ x) = fun _ ↦ 0 := by
    ext x
    rw [show (2 : ℕ) = 1 + 1 from rfl, iterOrderedDeriv_succ, hid1, orderedDeriv_const]
  have hdiff : HasIterOrderedDerivOn 2 (fun x : 𝒩 ↦ x) A := fun j hj x _ ↦ by
    rcases j with _ | _ | j
    · exact isOrderedDiffAt_id x
    · rw [hid1]
      exact isOrderedDiffAt_const 1 x
    · omega
  refine ⟨A, hA, hx₀, Set.Subset.rfl, hdiff, fun ε hε ↦ ?_⟩
  refine ⟨r, hr, fun z hz ↦ hrA (mem_Ioo_sub_add_iff.mp hz), fun x _ y _ ↦ ?_⟩
  rw [taylorPoly_two, orderedDeriv_id, hid2]
  have hzero : y - (x + 1 * (y - x) + (0 : 𝒩) / 2 * (y - x) ^ 2) = 0 := by ring
  rw [hzero, abs_zero]
  exact mul_nonneg hε.le (by positivity)

theorem isWLUDOrderOn_two_id {A : Set 𝒩} (hA : IsOpen A) :
    IsWLUDOrderOn 2 (fun x ↦ x) A :=
  fun _ hx₀ ↦ isWLUDOrderAt_two_id hA hx₀

/-- Closure of `IsWLUDAt` under pointwise multiplication. -/
theorem IsWLUDAt.mul {f g : 𝒩 → 𝒩} {A : Set 𝒩} {x₀ : 𝒩}
    (hf : IsWLUDAt f A x₀) (hg : IsWLUDAt g A x₀) :
    IsWLUDAt (fun x ↦ f x * g x) A x₀ := by
  obtain ⟨r_f, hr_f, hbf_val⟩ := mem_nhds_ball_bound hf.continuousAt
  obtain ⟨r_g, hr_g, hbg_val⟩ := mem_nhds_ball_bound hg.continuousAt
  obtain ⟨r_df, hr_df, hbdf_val⟩ := mem_nhds_ball_bound hf.continuousAt_orderedDeriv
  obtain ⟨r_dg, hr_dg, hbdg_val⟩ := mem_nhds_ball_bound hg.continuousAt_orderedDeriv
  obtain ⟨Ω₁, hΩ₁_open, hx₀₁, hΩ₁A, hdiff₁, hb₁⟩ := hf
  obtain ⟨Ω₂, hΩ₂_open, hx₀₂, _, hdiff₂, hb₂⟩ := hg
  obtain ⟨δf₀, hδf₀, _, hboundf₀⟩ := hb₁ 1 one_pos
  obtain ⟨δg₀, hδg₀, _, hboundg₀⟩ := hb₂ 1 one_pos
  let Mf : 𝒩 := |f x₀| + 2
  let Mg : 𝒩 := |g x₀| + 2
  let Lf : 𝒩 := |orderedDeriv f x₀| + 2
  let Lg : 𝒩 := |orderedDeriv g x₀| + 2
  have hMf : 0 < Mf := by positivity
  have hMg : 0 < Mg := by positivity
  have hLf : 0 < Lf := by positivity
  have hLg : 0 < Lg := by positivity
  have hLL : 0 < Lf * Lg := mul_pos hLf hLg
  let r₀ := min (min r_f r_g) (min (min r_df r_dg) (min δf₀ δg₀))
  have hr₀ : 0 < r₀ :=
    lt_min (lt_min hr_f hr_g) (lt_min (lt_min hr_df hr_dg) (lt_min hδf₀ hδg₀))
  refine ⟨Ω₁ ∩ Ω₂, hΩ₁_open.inter hΩ₂_open, ⟨hx₀₁, hx₀₂⟩, Set.inter_subset_left.trans hΩ₁A,
    fun x hx ↦ (hdiff₁ x hx.1).mul (hdiff₂ x hx.2), fun ε hε ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, hsub₁, hbound₁⟩ := hb₁ (ε / 3 / Mg) (by positivity)
  obtain ⟨δ₂, hδ₂, hsub₂, hbound₂⟩ := hb₂ (ε / 3 / Mf) (by positivity)
  let δ := min r₀ (min (min δ₁ δ₂) (ε / 6 / (Lf * Lg)))
  refine ⟨δ, lt_min hr₀ (lt_min (lt_min hδ₁ hδ₂) (by positivity)), fun z hz ↦ ?_,
    fun x hx y hy ↦ ?_⟩
  · have hz_abs := mem_Ioo_sub_add_iff.mp hz
    exact ⟨hsub₁ (mem_Ioo_sub_add_iff.mpr (lt_of_lt_of_le hz_abs
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))),
      hsub₂ (mem_Ioo_sub_add_iff.mpr (lt_of_lt_of_le hz_abs
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))))⟩
  · have hx_abs := mem_Ioo_sub_add_iff.mp hx
    have hy_abs := mem_Ioo_sub_add_iff.mp hy
    have hxr₀ : |x - x₀| < r₀ := lt_of_lt_of_le hx_abs (min_le_left _ _)
    have hyr₀ : |y - x₀| < r₀ := lt_of_lt_of_le hy_abs (min_le_left _ _)
    have hx_f : |f x| ≤ Mf :=
      (hbf_val x (lt_of_lt_of_le hxr₀ ((min_le_left _ _).trans (min_le_left _ _)))).trans
        (by dsimp [Mf]; linarith)
    have hx_g : |g x| ≤ Mg :=
      (hbg_val x (lt_of_lt_of_le hxr₀ ((min_le_left _ _).trans (min_le_right _ _)))).trans
        (by dsimp [Mg]; linarith)
    have hx_df : |orderedDeriv f x| + 1 ≤ Lf := by
      have h1 := hbdf_val x (lt_of_lt_of_le hxr₀
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
      dsimp [Lf]; linarith
    have hx_dg : |orderedDeriv g x| + 1 ≤ Lg := by
      have h1 := hbdg_val x (lt_of_lt_of_le hxr₀
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
      dsimp [Lg]; linarith
    have hlip_f : |f y - f x| ≤ Lf * |y - x| :=
      (abs_sub_le_of_linear_bound (hboundf₀ x
        (mem_Ioo_sub_add_iff.mpr (lt_of_lt_of_le hxr₀
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
        y (mem_Ioo_sub_add_iff.mpr (lt_of_lt_of_le hyr₀
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))).trans
        (mul_le_mul_of_nonneg_right hx_df (abs_nonneg _))
    have hlip_g : |g y - g x| ≤ Lg * |y - x| :=
      (abs_sub_le_of_linear_bound (hboundg₀ x
        (mem_Ioo_sub_add_iff.mpr (lt_of_lt_of_le hxr₀
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
        y (mem_Ioo_sub_add_iff.mpr (lt_of_lt_of_le hyr₀
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))).trans
        (mul_le_mul_of_nonneg_right hx_dg (abs_nonneg _))
    have hx₁ : x ∈ Set.Ioo (x₀ - δ₁) (x₀ + δ₁) := mem_Ioo_sub_add_iff.mpr
      (lt_of_lt_of_le hx_abs ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
    have hy₁ : y ∈ Set.Ioo (x₀ - δ₁) (x₀ + δ₁) := mem_Ioo_sub_add_iff.mpr
      (lt_of_lt_of_le hy_abs ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
    have hx₂ : x ∈ Set.Ioo (x₀ - δ₂) (x₀ + δ₂) := mem_Ioo_sub_add_iff.mpr
      (lt_of_lt_of_le hx_abs
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
    have hy₂ : y ∈ Set.Ioo (x₀ - δ₂) (x₀ + δ₂) := mem_Ioo_sub_add_iff.mpr
      (lt_of_lt_of_le hy_abs
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
    have hterm₁ : |(f y - f x - orderedDeriv f x * (y - x)) * g x| ≤ ε / 3 * |y - x| := by
      rw [abs_mul]
      calc |f y - f x - orderedDeriv f x * (y - x)| * |g x|
          ≤ (ε / 3 / Mg * |y - x|) * Mg :=
            mul_le_mul (hbound₁ x hx₁ y hy₁) hx_g (abs_nonneg _) (by positivity)
        _ = ε / 3 * |y - x| := by rw [mul_comm, ← mul_assoc, mul_div_cancel₀ _ hMg.ne']
    have hterm₂ : |f x * (g y - g x - orderedDeriv g x * (y - x))| ≤ ε / 3 * |y - x| := by
      rw [abs_mul]
      calc |f x| * |g y - g x - orderedDeriv g x * (y - x)|
          ≤ Mf * (ε / 3 / Mf * |y - x|) :=
            mul_le_mul hx_f (hbound₂ x hx₂ y hy₂) (abs_nonneg _) hMf.le
        _ = ε / 3 * |y - x| := by rw [← mul_assoc, mul_div_cancel₀ _ hMf.ne']
    have hxy_small : |y - x| ≤ 2 * (ε / 6 / (Lf * Lg)) := by
      have hx3 : |x - x₀| < ε / 6 / (Lf * Lg) :=
        lt_of_lt_of_le hx_abs ((min_le_right _ _).trans (min_le_right _ _))
      have hy3 : |y - x₀| < ε / 6 / (Lf * Lg) :=
        lt_of_lt_of_le hy_abs ((min_le_right _ _).trans (min_le_right _ _))
      linarith [abs_sub_le_tri (a := y) (b := x) (c := x₀)]
    have hterm₃ : |(f y - f x) * (g y - g x)| ≤ ε / 3 * |y - x| := by
      rw [abs_mul]
      have hcoef : Lf * Lg * |y - x| ≤ ε / 3 := by
        calc Lf * Lg * |y - x|
            ≤ Lf * Lg * (2 * (ε / 6 / (Lf * Lg))) := mul_le_mul_of_nonneg_left hxy_small hLL.le
          _ = 2 * ((Lf * Lg) * (ε / 6 / (Lf * Lg))) := by ring
          _ = 2 * (ε / 6) := by rw [mul_div_cancel₀ _ hLL.ne']
          _ = ε / 3 := by ring
      calc |f y - f x| * |g y - g x|
          ≤ (Lf * |y - x|) * (Lg * |y - x|) :=
            mul_le_mul hlip_f hlip_g (abs_nonneg _) (by positivity)
        _ = (Lf * Lg * |y - x|) * |y - x| := by ring
        _ ≤ ε / 3 * |y - x| := mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
    have hder := orderedDeriv_mul (hdiff₁ x (hsub₁ hx₁)) (hdiff₂ x (hsub₂ hx₂))
    have hsplit : f y * g y - f x * g x - orderedDeriv (fun t ↦ f t * g t) x * (y - x) =
        (f y - f x - orderedDeriv f x * (y - x)) * g x +
          f x * (g y - g x - orderedDeriv g x * (y - x)) + (f y - f x) * (g y - g x) := by
      rw [hder]; ring
    rw [hsplit]
    linarith [abs_add_le
        ((f y - f x - orderedDeriv f x * (y - x)) * g x +
          f x * (g y - g x - orderedDeriv g x * (y - x)))
        ((f y - f x) * (g y - g x)),
      abs_add_le ((f y - f x - orderedDeriv f x * (y - x)) * g x)
        (f x * (g y - g x - orderedDeriv g x * (y - x))),
      show ε / 3 * |y - x| + ε / 3 * |y - x| + ε / 3 * |y - x| = ε * |y - x| by ring]

theorem IsWLUDOn.mul {f g : 𝒩 → 𝒩} {A : Set 𝒩}
    (hf : IsWLUDOn f A) (hg : IsWLUDOn g A) :
    IsWLUDOn (fun x ↦ f x * g x) A :=
  fun x₀ hx₀ ↦ (hf x₀ hx₀).mul (hg x₀ hx₀)

/-- Closure of `IsWLUDAt` under composition: if `f` is `WLUD` at `x₀` relative to `A` and `g` is
`WLUD` at `f x₀` relative to `B` with `Set.MapsTo f A B`, then `g ∘ f` is `WLUD` at `x₀` relative
to `A`. -/
theorem IsWLUDAt.comp {f g : 𝒩 → 𝒩} {A B : Set 𝒩} {x₀ : 𝒩}
    (hg : IsWLUDAt g B (f x₀)) (hf : IsWLUDAt f A x₀) (hmaps : Set.MapsTo f A B) :
    IsWLUDAt (g ∘ f) A x₀ := by
  obtain ⟨r_df, hr_df, hbdf_val⟩ := mem_nhds_ball_bound hf.continuousAt_orderedDeriv
  obtain ⟨r_dg, hr_dg, hbdg_val⟩ := mem_nhds_ball_bound hg.continuousAt_orderedDeriv
  obtain ⟨Ωg, _, _, _, hdiffg, hbg⟩ := hg
  obtain ⟨Ωf, _, _, hΩfA, hdifff, hbf⟩ := hf
  obtain ⟨δf₀, hδf₀, hsubf₀, hboundf₀⟩ := hbf 1 one_pos
  obtain ⟨δg₀, hδg₀, hsubg₀, _⟩ := hbg 1 one_pos
  let Lf : 𝒩 := |orderedDeriv f x₀| + 2
  let Lg : 𝒩 := |orderedDeriv g (f x₀)| + 2
  have hLf : 0 < Lf := by positivity
  have hLg : 0 < Lg := by positivity
  let rg_safe := min r_dg δg₀
  let r₀ := min r_df (min δf₀ (rg_safe / Lf))
  have hr₀ : 0 < r₀ := lt_min hr_df (lt_min hδf₀ (div_pos (lt_min hr_dg hδg₀) hLf))
  let U := Set.Ioo (x₀ - r₀) (x₀ + r₀)
  have hx₀U : x₀ ∈ U := mem_Ioo_sub_add_iff.mpr (by simpa using hr₀)
  have hU_sub_Ωf : U ⊆ Ωf := fun x hx ↦
    hsubf₀ (mem_Ioo_sub_add_iff.mpr (lt_of_lt_of_le (mem_Ioo_sub_add_iff.mp hx)
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hU_sub_A : U ⊆ A := hU_sub_Ωf.trans hΩfA
  have hfx_dist : ∀ x ∈ U, |f x - f x₀| ≤ Lf * |x - x₀| := fun x hx ↦
    (abs_sub_le_of_linear_bound (hboundf₀ x₀ (mem_Ioo_sub_add_iff.mpr (by simpa using hδf₀))
      x (mem_Ioo_sub_add_iff.mpr (lt_of_lt_of_le (mem_Ioo_sub_add_iff.mp hx)
        ((min_le_right _ _).trans (min_le_left _ _)))))).trans
      (mul_le_mul_of_nonneg_right (by dsimp [Lf]; linarith) (abs_nonneg _))
  have hU_maps_g : ∀ x ∈ U, |f x - f x₀| < rg_safe := fun x hx ↦ by
    have hx_lt : |x - x₀| < rg_safe / Lf :=
      lt_of_lt_of_le (mem_Ioo_sub_add_iff.mp hx) ((min_le_right _ _).trans (min_le_right _ _))
    calc |f x - f x₀|
        ≤ Lf * |x - x₀| := hfx_dist x hx
      _ < Lf * (rg_safe / Lf) := mul_lt_mul_of_pos_left hx_lt hLf
      _ = rg_safe := mul_div_cancel₀ _ hLf.ne'
  have hU_maps_Ωg : ∀ x ∈ U, f x ∈ Ωg ∧ f x ∈ B := fun x hx ↦
    ⟨hsubg₀ (mem_Ioo_sub_add_iff.mpr (lt_of_lt_of_le (hU_maps_g x hx) (min_le_right _ _))),
      hmaps (hU_sub_A hx)⟩
  refine ⟨U, isOpen_Ioo, hx₀U, hU_sub_A,
    fun x hx ↦ (hdiffg (f x) (hU_maps_Ωg x hx).1).comp x (hdifff x (hU_sub_Ωf hx)),
    fun ε hε ↦ ?_⟩
  obtain ⟨δg, hδg, _, hboundg⟩ := hbg (ε / 2 / Lf) (by positivity)
  obtain ⟨δf, hδf, _, hboundf⟩ := hbf (ε / 2 / Lg) (by positivity)
  let δ := min r₀ (min δf (δg / Lf))
  have hIoo_U : Set.Ioo (x₀ - δ) (x₀ + δ) ⊆ U := fun z hz ↦
    mem_Ioo_sub_add_iff.mpr (lt_of_lt_of_le (mem_Ioo_sub_add_iff.mp hz) (min_le_left _ _))
  refine ⟨δ, lt_min hr₀ (lt_min hδf (div_pos hδg hLf)), hIoo_U, fun x hx y hy ↦ ?_⟩
  have hxU := hIoo_U hx
  have hyU := hIoo_U hy
  have hx_abs := mem_Ioo_sub_add_iff.mp hx
  have hy_abs := mem_Ioo_sub_add_iff.mp hy
  have hx_df : |orderedDeriv f x| + 1 ≤ Lf := by
    have h1 := hbdf_val x (lt_of_lt_of_le (mem_Ioo_sub_add_iff.mp hxU) (min_le_left _ _))
    dsimp [Lf]; linarith
  have hfx_dg : |orderedDeriv g (f x)| ≤ Lg :=
    (hbdg_val (f x) (lt_of_lt_of_le (hU_maps_g x hxU) (min_le_left _ _))).trans
      (by dsimp [Lg]; linarith)
  have hlip_xy : |f y - f x| ≤ Lf * |y - x| :=
    (abs_sub_le_of_linear_bound (hboundf₀ x
      (mem_Ioo_sub_add_iff.mpr (lt_of_lt_of_le (mem_Ioo_sub_add_iff.mp hxU)
        ((min_le_right _ _).trans (min_le_left _ _))))
      y (mem_Ioo_sub_add_iff.mpr (lt_of_lt_of_le (mem_Ioo_sub_add_iff.mp hyU)
        ((min_le_right _ _).trans (min_le_left _ _)))))).trans
      (mul_le_mul_of_nonneg_right hx_df (abs_nonneg _))
  have hfx_in : f x ∈ Set.Ioo (f x₀ - δg) (f x₀ + δg) := mem_Ioo_sub_add_iff.mpr <| by
    have hx_lt : |x - x₀| < δg / Lf :=
      lt_of_lt_of_le hx_abs ((min_le_right _ _).trans (min_le_right _ _))
    calc |f x - f x₀| ≤ Lf * |x - x₀| := hfx_dist x hxU
      _ < Lf * (δg / Lf) := mul_lt_mul_of_pos_left hx_lt hLf
      _ = δg := mul_div_cancel₀ _ hLf.ne'
  have hfy_in : f y ∈ Set.Ioo (f x₀ - δg) (f x₀ + δg) := mem_Ioo_sub_add_iff.mpr <| by
    have hy_lt : |y - x₀| < δg / Lf :=
      lt_of_lt_of_le hy_abs ((min_le_right _ _).trans (min_le_right _ _))
    calc |f y - f x₀| ≤ Lf * |y - x₀| := hfx_dist y hyU
      _ < Lf * (δg / Lf) := mul_lt_mul_of_pos_left hy_lt hLf
      _ = δg := mul_div_cancel₀ _ hLf.ne'
  have hterm₁ : |g (f y) - g (f x) - orderedDeriv g (f x) * (f y - f x)| ≤ ε / 2 * |y - x| :=
    (hboundg (f x) hfx_in (f y) hfy_in).trans <|
      (mul_le_mul_of_nonneg_left hlip_xy (by positivity)).trans_eq
        (by rw [← mul_assoc, div_mul_cancel₀ _ hLf.ne'])
  have hx_f : x ∈ Set.Ioo (x₀ - δf) (x₀ + δf) := mem_Ioo_sub_add_iff.mpr
    (lt_of_lt_of_le hx_abs ((min_le_right _ _).trans (min_le_left _ _)))
  have hy_f : y ∈ Set.Ioo (x₀ - δf) (x₀ + δf) := mem_Ioo_sub_add_iff.mpr
    (lt_of_lt_of_le hy_abs ((min_le_right _ _).trans (min_le_left _ _)))
  have hterm₂ : |orderedDeriv g (f x) * (f y - f x - orderedDeriv f x * (y - x))| ≤
      ε / 2 * |y - x| := by
    rw [abs_mul]
    exact (mul_le_mul hfx_dg (hboundf x hx_f y hy_f) (abs_nonneg _) hLg.le).trans_eq
      (by rw [← mul_assoc, mul_div_cancel₀ _ hLg.ne'])
  have hder := orderedDeriv_comp x (hdiffg (f x) (hU_maps_Ωg x hxU).1) (hdifff x (hU_sub_Ωf hxU))
  have hsplit : (g ∘ f) y - (g ∘ f) x - orderedDeriv (g ∘ f) x * (y - x) =
      (g (f y) - g (f x) - orderedDeriv g (f x) * (f y - f x)) +
        orderedDeriv g (f x) * (f y - f x - orderedDeriv f x * (y - x)) := by
    simp only [Function.comp_apply, hder]; ring
  rw [hsplit]
  linarith [abs_add_le (g (f y) - g (f x) - orderedDeriv g (f x) * (f y - f x))
      (orderedDeriv g (f x) * (f y - f x - orderedDeriv f x * (y - x))),
    show ε / 2 * |y - x| + ε / 2 * |y - x| = ε * |y - x| by ring]

theorem IsWLUDOn.comp {f g : 𝒩 → 𝒩} {A B : Set 𝒩}
    (hg : IsWLUDOn g B) (hf : IsWLUDOn f A) (hmaps : Set.MapsTo f A B) :
    IsWLUDOn (g ∘ f) A :=
  fun x₀ hx₀ ↦ (hg (f x₀) (hmaps hx₀)).comp (hf x₀ hx₀) hmaps


end WLUDTopology

end Nonarchimedean

end Papers.arxiv_2108_12933
