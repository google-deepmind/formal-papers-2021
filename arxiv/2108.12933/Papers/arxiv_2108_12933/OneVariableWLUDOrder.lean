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

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.Order.Field
import Papers.arxiv_2108_12933.OneVariableWLUD

/-!
# Second-Order `WLUD^2` Closure and `WLUD^∞` Polynomial and Rational Witnesses

This module proves closure of `WLUD^2` functions under addition, subtraction, multiplication, and
composition, proves that every polynomial over `𝒩` is `WLUD^∞` on any open set, and verifies
that the non-polynomial rational function `x ↦ (1 - x)⁻¹` is `WLUD^∞` on `{x : 𝒩 | |x| < 1 / 2}`
with explicit `ε = 1` radius witnesses `δ_k = 1 / (k + 4)` at `x₀ = 0`, following Sections 2 and 3
of Khodr Shamseddine (`arXiv:2108.12933v2`).

## Main declarations

* `Nonarchimedean.IsWLUDOrderAt.add_two`, `Nonarchimedean.IsWLUDOrderAt.sub_two`,
  `Nonarchimedean.IsWLUDOrderAt.mul_two`, `Nonarchimedean.IsWLUDOrderAt.comp_two` (and their
  `IsWLUDOrderOn` counterparts): closure of `WLUD^2` under `+`, `-`, `*`, and `∘`.
* `Polynomial.isWLUDInftyOn`: every polynomial `p : Polynomial 𝒩` is `WLUD^∞` on any open subset.
* `Nonarchimedean.inv_one_sub_sub_taylorPoly`, `Nonarchimedean.isWLUDInftyOn_inv_one_sub`,
  `Nonarchimedean.isWLUDOrderWithRadiusAt_inv_one_sub_zero`: exact remainder identity, `WLUD^∞`
  regularity, and explicit radius witness `δ_k = 1 / (k + 4)` for `x ↦ (1 - x)⁻¹`.

## Source correspondence

* Section 2 prose properties (lines 115–119, 191–200): polynomial inclusion in `WLUD^∞` and
  algebraic/compositional closure of `WLUD^2`.
* Section 3 (`` witness infrastructure): concrete non-polynomial `WLUD^∞`
  function `(1 - x)⁻¹` with explicit radius growth bound.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_12933

namespace Nonarchimedean

private lemma mem_Ioo_sub_add_iff {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩]
    {x x₀ δ : 𝒩} :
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

private lemma abs_sub_le_tri {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩]
    {a b c : 𝒩} : |a - b| ≤ |a - c| + |b - c| := by
  calc |a - b| = |(a - c) - (b - c)| := by ring_nf
    _ ≤ |a - c| + |b - c| := abs_sub _ _

section WLUDOrderTwo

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

/-- Closure of `IsWLUDOrderAt 2` under addition. -/
theorem IsWLUDOrderAt.add_two {f g : 𝒩 → 𝒩} {A : Set 𝒩} {x₀ : 𝒩}
    (hf : IsWLUDOrderAt 2 f A x₀) (hg : IsWLUDOrderAt 2 g A x₀) :
    IsWLUDOrderAt 2 (fun x ↦ f x + g x) A x₀ := by
  obtain ⟨Ω₁, hΩ₁_open, hx₀₁, hΩ₁A, hdiff₁, hb₁⟩ := hf
  obtain ⟨Ω₂, hΩ₂_open, hx₀₂, _, hdiff₂, hb₂⟩ := hg
  let Ω := Ω₁ ∩ Ω₂
  have hΩ_open : IsOpen Ω := hΩ₁_open.inter hΩ₂_open
  have hd1_eq : Set.EqOn (orderedDeriv (fun t ↦ f t + g t))
      (fun t ↦ orderedDeriv f t + orderedDeriv g t) Ω :=
    fun x hx ↦ orderedDeriv_add (hdiff₁ 0 (by decide) x hx.1) (hdiff₂ 0 (by decide) x hx.2)
  have hd2_diff : ∀ x ∈ Ω, IsOrderedDiffAt (orderedDeriv (fun t ↦ f t + g t)) x := fun x hx ↦
    ((hdiff₁ 1 (by decide) x hx.1).add (hdiff₂ 1 (by decide) x hx.2)).congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω, hΩ_open.mem_nhds hx, hd1_eq.symm⟩)
  have hd2_eq : ∀ x ∈ Ω, iterOrderedDeriv 2 (fun t ↦ f t + g t) x =
      iterOrderedDeriv 2 f x + iterOrderedDeriv 2 g x := fun x hx ↦ by
    have hev : orderedDeriv (fun t ↦ f t + g t) =ᶠ[nhds x]
        fun t ↦ orderedDeriv f t + orderedDeriv g t :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω, hΩ_open.mem_nhds hx, hd1_eq⟩
    have hlhs : iterOrderedDeriv 2 (fun t ↦ f t + g t) x =
        orderedDeriv (orderedDeriv (fun t ↦ f t + g t)) x := rfl
    have hrf : iterOrderedDeriv 2 f x = orderedDeriv (iterOrderedDeriv 1 f) x := rfl
    have hrg : iterOrderedDeriv 2 g x = orderedDeriv (iterOrderedDeriv 1 g) x := rfl
    rw [hlhs, Filter.EventuallyEq.orderedDeriv_eq hev, hrf, hrg,
      iterOrderedDeriv_one, iterOrderedDeriv_one]
    exact orderedDeriv_add (hdiff₁ 1 (by decide) x hx.1) (hdiff₂ 1 (by decide) x hx.2)
  have hdiff_sum : HasIterOrderedDerivOn 2 (fun t ↦ f t + g t) Ω := fun j hj x hx ↦ by
    rcases j with _ | _ | j
    · exact (hdiff₁ 0 (by decide) x hx.1).add (hdiff₂ 0 (by decide) x hx.2)
    · exact hd2_diff x hx
    · omega
  refine ⟨Ω, hΩ_open, ⟨hx₀₁, hx₀₂⟩, Set.inter_subset_left.trans hΩ₁A, hdiff_sum, fun ε hε ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, hsub₁, hbound₁⟩ := hb₁ (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hsub₂, hbound₂⟩ := hb₂ (ε / 2) (half_pos hε)
  let δ := min δ₁ δ₂
  have hI₁ : Set.Ioo (x₀ - δ) (x₀ + δ) ⊆ Set.Ioo (x₀ - δ₁) (x₀ + δ₁) := fun z hz ↦
    mem_Ioo_sub_add_iff.mpr (lt_of_lt_of_le (mem_Ioo_sub_add_iff.mp hz) (min_le_left _ _))
  have hI₂ : Set.Ioo (x₀ - δ) (x₀ + δ) ⊆ Set.Ioo (x₀ - δ₂) (x₀ + δ₂) := fun z hz ↦
    mem_Ioo_sub_add_iff.mpr (lt_of_lt_of_le (mem_Ioo_sub_add_iff.mp hz) (min_le_right _ _))
  refine ⟨δ, lt_min hδ₁ hδ₂, fun z hz ↦ ⟨hsub₁ (hI₁ hz), hsub₂ (hI₂ hz)⟩, fun x hx y hy ↦ ?_⟩
  have hxΩ : x ∈ Ω := ⟨hsub₁ (hI₁ hx), hsub₂ (hI₂ hx)⟩
  have hsplit : f y + g y - taylorPoly 2 (fun t ↦ f t + g t) x y =
      (f y - taylorPoly 2 f x y) + (g y - taylorPoly 2 g x y) := by
    simp only [taylorPoly_two, hd1_eq hxΩ, hd2_eq x hxΩ]
    ring
  rw [hsplit]
  linarith [abs_add_le (f y - taylorPoly 2 f x y) (g y - taylorPoly 2 g x y),
    hbound₁ x (hI₁ hx) y (hI₁ hy), hbound₂ x (hI₂ hx) y (hI₂ hy),
    show ε / 2 * |y - x| ^ 2 + ε / 2 * |y - x| ^ 2 = ε * |y - x| ^ 2 by ring]

theorem IsWLUDOrderOn.add_two {f g : 𝒩 → 𝒩} {A : Set 𝒩}
    (hf : IsWLUDOrderOn 2 f A) (hg : IsWLUDOrderOn 2 g A) :
    IsWLUDOrderOn 2 (fun x ↦ f x + g x) A :=
  fun x₀ hx₀ ↦ (hf x₀ hx₀).add_two (hg x₀ hx₀)

/-- Closure of `IsWLUDOrderAt 2` under subtraction. -/
theorem IsWLUDOrderAt.sub_two {f g : 𝒩 → 𝒩} {A : Set 𝒩} {x₀ : 𝒩}
    (hf : IsWLUDOrderAt 2 f A x₀) (hg : IsWLUDOrderAt 2 g A x₀) :
    IsWLUDOrderAt 2 (fun x ↦ f x - g x) A x₀ := by
  simpa only [sub_eq_add_neg] using hf.add_two hg.neg

theorem IsWLUDOrderOn.sub_two {f g : 𝒩 → 𝒩} {A : Set 𝒩}
    (hf : IsWLUDOrderOn 2 f A) (hg : IsWLUDOrderOn 2 g A) :
    IsWLUDOrderOn 2 (fun x ↦ f x - g x) A :=
  fun x₀ hx₀ ↦ (hf x₀ hx₀).sub_two (hg x₀ hx₀)

/-- Closure of `IsWLUDOrderAt 2` under pointwise multiplication. -/
theorem IsWLUDOrderAt.mul_two {f g : 𝒩 → 𝒩} {A : Set 𝒩} {x₀ : 𝒩}
    (hf : IsWLUDOrderAt 2 f A x₀) (hg : IsWLUDOrderAt 2 g A x₀) :
    IsWLUDOrderAt 2 (fun x ↦ f x * g x) A x₀ := by
  have hf1 := hf.isWLUDAt
  have hg1 := hg.isWLUDAt
  obtain ⟨r_f, hr_f, hbf_val⟩ := mem_nhds_ball_bound hf1.continuousAt
  obtain ⟨r_g, hr_g, hbg_val⟩ := mem_nhds_ball_bound hg1.continuousAt
  obtain ⟨r_df, hr_df, hbdf_val⟩ := mem_nhds_ball_bound hf1.continuousAt_orderedDeriv
  obtain ⟨r_dg, hr_dg, hbdg_val⟩ := mem_nhds_ball_bound hg1.continuousAt_orderedDeriv
  obtain ⟨r_d2f, hr_d2f, hbd2f_val⟩ := mem_nhds_ball_bound hf.continuousAt_iterOrderedDeriv_two
  obtain ⟨r_d2g, hr_d2g, hbd2g_val⟩ := mem_nhds_ball_bound hg.continuousAt_iterOrderedDeriv_two
  obtain ⟨Ω₁, hΩ₁_open, hx₀₁, hΩ₁A, hdiff₁, hb₁⟩ := hf
  obtain ⟨Ω₂, hΩ₂_open, hx₀₂, _, hdiff₂, hb₂⟩ := hg
  obtain ⟨δf₀, hδf₀, _, hboundf₀⟩ := hb₁ 1 one_pos
  obtain ⟨δg₀, hδg₀, _, hboundg₀⟩ := hb₂ 1 one_pos
  let Ω := Ω₁ ∩ Ω₂
  have hΩ_open : IsOpen Ω := hΩ₁_open.inter hΩ₂_open
  have hd1_eq : Set.EqOn (orderedDeriv (fun t ↦ f t * g t))
      (fun t ↦ orderedDeriv f t * g t + f t * orderedDeriv g t) Ω :=
    fun x hx ↦ orderedDeriv_mul (hdiff₁ 0 (by decide) x hx.1) (hdiff₂ 0 (by decide) x hx.2)
  have hd1_rhs_has : ∀ x ∈ Ω,
      HasOrderedDerivAt (fun t ↦ orderedDeriv f t * g t + f t * orderedDeriv g t)
        (iterOrderedDeriv 2 f x * g x + 2 * orderedDeriv f x * orderedDeriv g x +
          f x * iterOrderedDeriv 2 g x) x := fun x hx ↦ by
    have hsum := ((hdiff₁ 1 (by decide) x hx.1).hasOrderedDerivAt.mul
        (hdiff₂ 0 (by decide) x hx.2).hasOrderedDerivAt).add
      ((hdiff₁ 0 (by decide) x hx.1).hasOrderedDerivAt.mul
        (hdiff₂ 1 (by decide) x hx.2).hasOrderedDerivAt)
    have hfun_eq : (fun x ↦ iterOrderedDeriv 1 f x * iterOrderedDeriv 0 g x +
          iterOrderedDeriv 0 f x * iterOrderedDeriv 1 g x) =
        fun t ↦ orderedDeriv f t * g t + f t * orderedDeriv g t := rfl
    have hval_eq : orderedDeriv (iterOrderedDeriv 1 f) x * iterOrderedDeriv 0 g x +
          iterOrderedDeriv 1 f x * orderedDeriv (iterOrderedDeriv 0 g) x +
          (orderedDeriv (iterOrderedDeriv 0 f) x * iterOrderedDeriv 1 g x +
            iterOrderedDeriv 0 f x * orderedDeriv (iterOrderedDeriv 1 g) x) =
        iterOrderedDeriv 2 f x * g x + 2 * orderedDeriv f x * orderedDeriv g x +
          f x * iterOrderedDeriv 2 g x := by
      change iterOrderedDeriv 2 f x * g x + orderedDeriv f x * orderedDeriv g x +
          (orderedDeriv f x * orderedDeriv g x + f x * iterOrderedDeriv 2 g x) = _
      ring
    rw [hfun_eq, hval_eq] at hsum
    exact hsum
  have hd2_has : ∀ x ∈ Ω, HasOrderedDerivAt (orderedDeriv (fun t ↦ f t * g t))
      (iterOrderedDeriv 2 f x * g x + 2 * orderedDeriv f x * orderedDeriv g x +
        f x * iterOrderedDeriv 2 g x) x := fun x hx ↦
    (hd1_rhs_has x hx).congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω, hΩ_open.mem_nhds hx, hd1_eq.symm⟩)
  have hdiff_mul : HasIterOrderedDerivOn 2 (fun t ↦ f t * g t) Ω := fun j hj x hx ↦ by
    rcases j with _ | _ | j
    · exact (hdiff₁ 0 (by decide) x hx.1).mul (hdiff₂ 0 (by decide) x hx.2)
    · exact (hd2_has x hx).isOrderedDiffAt
    · omega
  let Mf : 𝒩 := |f x₀| + 2
  let Mg : 𝒩 := |g x₀| + 2
  let Lf : 𝒩 := |orderedDeriv f x₀| + 2
  let Lg : 𝒩 := |orderedDeriv g x₀| + 2
  let Qf : 𝒩 := |iterOrderedDeriv 2 f x₀| + 3
  let Qg : 𝒩 := |iterOrderedDeriv 2 g x₀| + 3
  have hMf : 0 < Mf := by positivity
  have hMg : 0 < Mg := by positivity
  have hLf : 0 < Lf := by positivity
  have hLg : 0 < Lg := by positivity
  have hQf : 0 < Qf := by positivity
  have hQg : 0 < Qg := by positivity
  let C3 : 𝒩 := Qf * Lg + Lf * Qg + Qf * Qg + 1
  have hC3 : 0 < C3 := by positivity
  let r₀ := min (min (min r_f r_g) (min r_df r_dg)) (min (min r_d2f r_d2g) (min δf₀ δg₀))
  have hr₀ : 0 < r₀ := lt_min
    (lt_min (lt_min hr_f hr_g) (lt_min hr_df hr_dg))
    (lt_min (lt_min hr_d2f hr_d2g) (lt_min hδf₀ hδg₀))
  refine ⟨Ω, hΩ_open, ⟨hx₀₁, hx₀₂⟩, Set.inter_subset_left.trans hΩ₁A, hdiff_mul, fun ε hε ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, hsub₁, hbound₁⟩ := hb₁ (ε / 4 / Mg) (by positivity)
  obtain ⟨δ₂, hδ₂, hsub₂, hbound₂⟩ := hb₂ (ε / 4 / Mf) (by positivity)
  let δ := min (min r₀ (1 / 2)) (min (min δ₁ δ₂) (ε / 8 / C3))
  refine ⟨δ, lt_min (lt_min hr₀ one_half_pos) (lt_min (lt_min hδ₁ hδ₂) (by positivity)),
    fun z hz ↦ ?_, fun x hx y hy ↦ ?_⟩
  · have hz_abs := mem_Ioo_sub_add_iff.mp hz
    exact ⟨hsub₁ (mem_Ioo_sub_add_iff.mpr (lt_of_lt_of_le hz_abs
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))),
      hsub₂ (mem_Ioo_sub_add_iff.mpr (lt_of_lt_of_le hz_abs
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))))⟩
  · have hx_abs := mem_Ioo_sub_add_iff.mp hx
    have hy_abs := mem_Ioo_sub_add_iff.mp hy
    have hxr₀ : |x - x₀| < r₀ := lt_of_lt_of_le hx_abs ((min_le_left _ _).trans (min_le_left _ _))
    have hyr₀ : |y - x₀| < r₀ := lt_of_lt_of_le hy_abs ((min_le_left _ _).trans (min_le_left _ _))
    have hxy_le_one : |y - x| ≤ 1 := by
      have hx_half : |x - x₀| < 1 / 2 :=
        lt_of_lt_of_le hx_abs ((min_le_left _ _).trans (min_le_right _ _))
      have hy_half : |y - x₀| < 1 / 2 :=
        lt_of_lt_of_le hy_abs ((min_le_left _ _).trans (min_le_right _ _))
      linarith [abs_sub_le_tri (a := y) (b := x) (c := x₀)]
    have hx_f : |f x| ≤ Mf :=
      (hbf_val x (lt_of_lt_of_le hxr₀
        ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))).trans
        (by dsimp [Mf]; linarith)
    have hx_g : |g x| ≤ Mg :=
      (hbg_val x (lt_of_lt_of_le hxr₀
        ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))).trans
        (by dsimp [Mg]; linarith)
    have hx_df : |orderedDeriv f x| ≤ Lf :=
      (hbdf_val x (lt_of_lt_of_le hxr₀
        ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))).trans
        (by dsimp [Lf]; linarith)
    have hx_dg : |orderedDeriv g x| ≤ Lg :=
      (hbdg_val x (lt_of_lt_of_le hxr₀
        ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))).trans
        (by dsimp [Lg]; linarith)
    have hx_d2f : 1 + |iterOrderedDeriv 2 f x| / 2 ≤ Qf := by
      have h1 := hbd2f_val x (lt_of_lt_of_le hxr₀
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
      have hnonneg : 0 ≤ |iterOrderedDeriv 2 f x₀| := abs_nonneg _
      have h2 : 1 + |iterOrderedDeriv 2 f x| / 2 ≤ 1 + (|iterOrderedDeriv 2 f x₀| + 1) / 2 := by
        linarith [h1]
      have h3 : 1 + (|iterOrderedDeriv 2 f x₀| + 1) / 2 ≤ Qf := by
        change 1 + (|iterOrderedDeriv 2 f x₀| + 1) / 2 ≤ |iterOrderedDeriv 2 f x₀| + 3
        linarith
      exact h2.trans h3
    have hx_d2g : 1 + |iterOrderedDeriv 2 g x| / 2 ≤ Qg := by
      have h1 := hbd2g_val x (lt_of_lt_of_le hxr₀
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
      have hnonneg : 0 ≤ |iterOrderedDeriv 2 g x₀| := abs_nonneg _
      have h2 : 1 + |iterOrderedDeriv 2 g x| / 2 ≤ 1 + (|iterOrderedDeriv 2 g x₀| + 1) / 2 := by
        linarith [h1]
      have h3 : 1 + (|iterOrderedDeriv 2 g x₀| + 1) / 2 ≤ Qg := by
        change 1 + (|iterOrderedDeriv 2 g x₀| + 1) / 2 ≤ |iterOrderedDeriv 2 g x₀| + 3
        linarith
      exact h2.trans h3
    let rf := f y - taylorPoly 2 f x y
    let rg := g y - taylorPoly 2 g x y
    let ef := f y - f x - orderedDeriv f x * (y - x)
    let eg := g y - g x - orderedDeriv g x * (y - x)
    have hef_eq : ef = rf + iterOrderedDeriv 2 f x / 2 * (y - x) ^ 2 := by
      change f y - f x - orderedDeriv f x * (y - x) =
        (f y - taylorPoly 2 f x y) + iterOrderedDeriv 2 f x / 2 * (y - x) ^ 2
      rw [taylorPoly_two]; ring
    have heg_eq : eg = rg + iterOrderedDeriv 2 g x / 2 * (y - x) ^ 2 := by
      change g y - g x - orderedDeriv g x * (y - x) =
        (g y - taylorPoly 2 g x y) + iterOrderedDeriv 2 g x / 2 * (y - x) ^ 2
      rw [taylorPoly_two]; ring
    have hef_bound : |ef| ≤ Qf * |y - x| ^ 2 := by
      have hb_f0 := hboundf₀ x (mem_Ioo_sub_add_iff.mpr (lt_of_lt_of_le hxr₀
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
        y (mem_Ioo_sub_add_iff.mpr (lt_of_lt_of_le hyr₀
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
      rw [hef_eq]
      calc |rf + iterOrderedDeriv 2 f x / 2 * (y - x) ^ 2|
          ≤ |rf| + |iterOrderedDeriv 2 f x / 2 * (y - x) ^ 2| := abs_add_le _ _
        _ ≤ (1 + |iterOrderedDeriv 2 f x| / 2) * |y - x| ^ 2 := by
            rw [abs_mul, abs_div, abs_of_pos (zero_lt_two' 𝒩), abs_pow]
            linarith
        _ ≤ Qf * |y - x| ^ 2 := mul_le_mul_of_nonneg_right hx_d2f (by positivity)
    have heg_bound : |eg| ≤ Qg * |y - x| ^ 2 := by
      have hb_g0 := hboundg₀ x (mem_Ioo_sub_add_iff.mpr (lt_of_lt_of_le hxr₀
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
        y (mem_Ioo_sub_add_iff.mpr (lt_of_lt_of_le hyr₀
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
      rw [heg_eq]
      calc |rg + iterOrderedDeriv 2 g x / 2 * (y - x) ^ 2|
          ≤ |rg| + |iterOrderedDeriv 2 g x / 2 * (y - x) ^ 2| := abs_add_le _ _
        _ ≤ (1 + |iterOrderedDeriv 2 g x| / 2) * |y - x| ^ 2 := by
            rw [abs_mul, abs_div, abs_of_pos (zero_lt_two' 𝒩), abs_pow]
            linarith
        _ ≤ Qg * |y - x| ^ 2 := mul_le_mul_of_nonneg_right hx_d2g (by positivity)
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
    have hxΩ : x ∈ Ω := ⟨hsub₁ hx₁, hsub₂ hx₂⟩
    have hterm₁ : |rf * g x| ≤ ε / 4 * |y - x| ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul (hbound₁ x hx₁ y hy₁) hx_g (abs_nonneg _) (by positivity)).trans_eq
        (by rw [mul_comm, ← mul_assoc, mul_div_cancel₀ _ hMg.ne'])
    have hterm₂ : |f x * rg| ≤ ε / 4 * |y - x| ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul hx_f (hbound₂ x hx₂ y hy₂) (abs_nonneg _) hMf.le).trans_eq
        (by rw [← mul_assoc, mul_div_cancel₀ _ hMf.ne'])
    have hxy_small : |y - x| ≤ 2 * (ε / 8 / C3) := by
      have hx3 : |x - x₀| < ε / 8 / C3 :=
        lt_of_lt_of_le hx_abs ((min_le_right _ _).trans (min_le_right _ _))
      have hy3 : |y - x₀| < ε / 8 / C3 :=
        lt_of_lt_of_le hy_abs ((min_le_right _ _).trans (min_le_right _ _))
      linarith [abs_sub_le_tri (a := y) (b := x) (c := x₀)]
    let rem3 := ef * orderedDeriv g x * (y - x) + orderedDeriv f x * (y - x) * eg + ef * eg
    have hterm₃ : |rem3| ≤ ε / 2 * |y - x| ^ 2 := by
      have h_ef_dg : |ef * orderedDeriv g x * (y - x)| ≤ Qf * Lg * |y - x| ^ 3 := by
        rw [abs_mul, abs_mul]
        calc |ef| * |orderedDeriv g x| * |y - x|
            ≤ (Qf * |y - x| ^ 2) * Lg * |y - x| :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hef_bound hx_dg (abs_nonneg _) (by positivity)) (abs_nonneg _)
          _ = Qf * Lg * |y - x| ^ 3 := by ring
      have h_df_eg : |orderedDeriv f x * (y - x) * eg| ≤ Lf * Qg * |y - x| ^ 3 := by
        rw [abs_mul, abs_mul]
        calc |orderedDeriv f x| * |y - x| * |eg|
            ≤ Lf * |y - x| * (Qg * |y - x| ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hx_df (abs_nonneg _))
                heg_bound (abs_nonneg _) (by positivity)
          _ = Lf * Qg * |y - x| ^ 3 := by ring
      have h_ef_eg : |ef * eg| ≤ Qf * Qg * |y - x| ^ 3 := by
        rw [abs_mul]
        have h4 : |y - x| ^ 4 ≤ |y - x| ^ 3 := by
          calc |y - x| ^ 4 = |y - x| ^ 3 * |y - x| := by ring
            _ ≤ |y - x| ^ 3 * 1 := mul_le_mul_of_nonneg_left hxy_le_one (by positivity)
            _ = |y - x| ^ 3 := mul_one _
        calc |ef| * |eg|
            ≤ (Qf * |y - x| ^ 2) * (Qg * |y - x| ^ 2) :=
              mul_le_mul hef_bound heg_bound (abs_nonneg _) (by positivity)
          _ = Qf * Qg * |y - x| ^ 4 := by ring
          _ ≤ Qf * Qg * |y - x| ^ 3 := mul_le_mul_of_nonneg_left h4 (by positivity)
      have hC3_le : (Qf * Lg + Lf * Qg + Qf * Qg) * |y - x| ≤ ε / 2 := by
        calc (Qf * Lg + Lf * Qg + Qf * Qg) * |y - x|
            ≤ C3 * |y - x| := mul_le_mul_of_nonneg_right (by dsimp [C3]; linarith) (abs_nonneg _)
          _ ≤ C3 * (2 * (ε / 8 / C3)) := mul_le_mul_of_nonneg_left hxy_small hC3.le
          _ = 2 * (C3 * (ε / 8 / C3)) := by ring
          _ = 2 * (ε / 8) := by rw [mul_div_cancel₀ _ hC3.ne']
          _ ≤ ε / 2 := by linarith
      calc |rem3|
          ≤ Qf * Lg * |y - x| ^ 3 + Lf * Qg * |y - x| ^ 3 + Qf * Qg * |y - x| ^ 3 := by
            dsimp [rem3]
            linarith [abs_add_le
                (ef * orderedDeriv g x * (y - x) + orderedDeriv f x * (y - x) * eg) (ef * eg),
              abs_add_le (ef * orderedDeriv g x * (y - x)) (orderedDeriv f x * (y - x) * eg)]
        _ = ((Qf * Lg + Lf * Qg + Qf * Qg) * |y - x|) * |y - x| ^ 2 := by ring
        _ ≤ ε / 2 * |y - x| ^ 2 := mul_le_mul_of_nonneg_right hC3_le (by positivity)
    have hd2_val : iterOrderedDeriv 2 (fun t ↦ f t * g t) x =
        iterOrderedDeriv 2 f x * g x + 2 * orderedDeriv f x * orderedDeriv g x +
          f x * iterOrderedDeriv 2 g x :=
      (hd2_has x hxΩ).orderedDeriv_eq
    have hsplit : f y * g y - taylorPoly 2 (fun t ↦ f t * g t) x y =
        rf * g x + f x * rg + rem3 := by
      have hfy_decomp : f y = f x + orderedDeriv f x * (y - x) + ef := by dsimp [ef]; ring
      have hgy_decomp : g y = g x + orderedDeriv g x * (y - x) + eg := by dsimp [eg]; ring
      rw [taylorPoly_two, hd1_eq hxΩ, hd2_val]
      dsimp [rem3]
      calc f y * g y -
            (f x * g x + (orderedDeriv f x * g x + f x * orderedDeriv g x) * (y - x) +
              (iterOrderedDeriv 2 f x * g x + 2 * orderedDeriv f x * orderedDeriv g x +
                f x * iterOrderedDeriv 2 g x) / 2 * (y - x) ^ 2)
          = (f x + orderedDeriv f x * (y - x) + ef) * (g x + orderedDeriv g x * (y - x) + eg) -
            (f x * g x + (orderedDeriv f x * g x + f x * orderedDeriv g x) * (y - x) +
              (iterOrderedDeriv 2 f x * g x + 2 * orderedDeriv f x * orderedDeriv g x +
                f x * iterOrderedDeriv 2 g x) / 2 * (y - x) ^ 2) := by
              rw [← hfy_decomp, ← hgy_decomp]
        _ = (ef - iterOrderedDeriv 2 f x / 2 * (y - x) ^ 2) * g x +
              f x * (eg - iterOrderedDeriv 2 g x / 2 * (y - x) ^ 2) +
              (ef * orderedDeriv g x * (y - x) + orderedDeriv f x * (y - x) * eg + ef * eg) := by
              ring
        _ = rf * g x + f x * rg +
              (ef * orderedDeriv g x * (y - x) + orderedDeriv f x * (y - x) * eg + ef * eg) := by
              rw [hef_eq, heg_eq]; ring
    rw [hsplit]
    linarith [abs_add_le (rf * g x + f x * rg) rem3, abs_add_le (rf * g x) (f x * rg),
      show ε / 4 * |y - x| ^ 2 + ε / 4 * |y - x| ^ 2 + ε / 2 * |y - x| ^ 2 =
        ε * |y - x| ^ 2 by ring]

theorem IsWLUDOrderOn.mul_two {f g : 𝒩 → 𝒩} {A : Set 𝒩}
    (hf : IsWLUDOrderOn 2 f A) (hg : IsWLUDOrderOn 2 g A) :
    IsWLUDOrderOn 2 (fun x ↦ f x * g x) A :=
  fun x₀ hx₀ ↦ (hf x₀ hx₀).mul_two (hg x₀ hx₀)

/-- Closure of `IsWLUDOrderAt 2` under composition: if `f` is `WLUD^2` at `x₀` relative to `A` and
`g` is `WLUD^2` at `f x₀` relative to `B` with `Set.MapsTo f A B`, then `g ∘ f` is `WLUD^2` at
`x₀` relative to `A`. -/
theorem IsWLUDOrderAt.comp_two {f g : 𝒩 → 𝒩} {A B : Set 𝒩} {x₀ : 𝒩}
    (hg : IsWLUDOrderAt 2 g B (f x₀)) (hf : IsWLUDOrderAt 2 f A x₀)
    (hmaps : Set.MapsTo f A B) :
    IsWLUDOrderAt 2 (g ∘ f) A x₀ := by
  have hf1 := hf.isWLUDAt
  have hg1 := hg.isWLUDAt
  obtain ⟨r_df, hr_df, hbdf_val⟩ := mem_nhds_ball_bound hf1.continuousAt_orderedDeriv
  obtain ⟨r_d2f, hr_d2f, hbd2f_val⟩ := mem_nhds_ball_bound hf.continuousAt_iterOrderedDeriv_two
  obtain ⟨r_dg, hr_dg, hbdg_val⟩ := mem_nhds_ball_bound hg1.continuousAt_orderedDeriv
  obtain ⟨r_d2g, hr_d2g, hbd2g_val⟩ := mem_nhds_ball_bound hg.continuousAt_iterOrderedDeriv_two
  obtain ⟨Ωg, _, _, _, hdiffg, hbg⟩ := hg
  obtain ⟨Ωf, _, _, hΩfA, hdifff, hbf⟩ := hf
  obtain ⟨_, _, _, _, _, hbf₁⟩ := hf1
  obtain ⟨δf₁, hδf₁, _, hboundf₁⟩ := hbf₁ 1 one_pos
  obtain ⟨δf₂, hδf₂, hsubf₂, hboundf₂⟩ := hbf 1 one_pos
  obtain ⟨δg₂, hδg₂, hsubg₂, _⟩ := hbg 1 one_pos
  let Lf : 𝒩 := |orderedDeriv f x₀| + 2
  let Lg : 𝒩 := |orderedDeriv g (f x₀)| + 2
  let Qf : 𝒩 := |iterOrderedDeriv 2 f x₀| + 3
  let Qg : 𝒩 := |iterOrderedDeriv 2 g (f x₀)| + 2
  have hLf : 0 < Lf := by positivity
  have hLg : 0 < Lg := by positivity
  have hQf : 0 < Qf := by positivity
  have hQg : 0 < Qg := by positivity
  let C3 : 𝒩 := Qg * Lf * Qf + Qg * Qf ^ 2 + 1
  have hC3 : 0 < C3 := by positivity
  let rg_safe := min r_dg (min r_d2g δg₂)
  let r₀ := min (min r_df r_d2f) (min (min δf₁ δf₂) (rg_safe / Lf))
  have hr₀ : 0 < r₀ := lt_min (lt_min hr_df hr_d2f)
    (lt_min (lt_min hδf₁ hδf₂) (div_pos (lt_min hr_dg (lt_min hr_d2g hδg₂)) hLf))
  let U := Set.Ioo (x₀ - r₀) (x₀ + r₀)
  have hU_open : IsOpen U := isOpen_Ioo
  have hx₀U : x₀ ∈ U := mem_Ioo_sub_add_iff.mpr (by simpa using hr₀)
  have hU_sub_Ωf : U ⊆ Ωf := fun x hx ↦
    hsubf₂ (mem_Ioo_sub_add_iff.mpr (lt_of_lt_of_le (mem_Ioo_sub_add_iff.mp hx)
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))))
  have hU_sub_A : U ⊆ A := hU_sub_Ωf.trans hΩfA
  have hfx_dist : ∀ x ∈ U, |f x - f x₀| ≤ Lf * |x - x₀| := fun x hx ↦
    (abs_sub_le_of_linear_bound (hboundf₁ x₀ (mem_Ioo_sub_add_iff.mpr (by simpa using hδf₁))
      x (mem_Ioo_sub_add_iff.mpr (lt_of_lt_of_le (mem_Ioo_sub_add_iff.mp hx)
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))))).trans
      (mul_le_mul_of_nonneg_right (by dsimp [Lf]; linarith) (abs_nonneg _))
  have hU_maps_g : ∀ x ∈ U, |f x - f x₀| < rg_safe := fun x hx ↦ by
    have hx_lt : |x - x₀| < rg_safe / Lf :=
      lt_of_lt_of_le (mem_Ioo_sub_add_iff.mp hx) ((min_le_right _ _).trans (min_le_right _ _))
    calc |f x - f x₀| ≤ Lf * |x - x₀| := hfx_dist x hx
      _ < Lf * (rg_safe / Lf) := mul_lt_mul_of_pos_left hx_lt hLf
      _ = rg_safe := mul_div_cancel₀ _ hLf.ne'
  have hU_maps_Ωg : ∀ x ∈ U, f x ∈ Ωg ∧ f x ∈ B := fun x hx ↦
    ⟨hsubg₂ (mem_Ioo_sub_add_iff.mpr (lt_of_lt_of_le (hU_maps_g x hx)
        ((min_le_right _ _).trans (min_le_right _ _)))),
      hmaps (hU_sub_A hx)⟩
  have hd1_eq : Set.EqOn (orderedDeriv (g ∘ f))
      (fun x ↦ orderedDeriv g (f x) * orderedDeriv f x) U := fun x hx ↦
    orderedDeriv_comp x (hdiffg 0 (by decide) (f x) (hU_maps_Ωg x hx).1)
      (hdifff 0 (by decide) x (hU_sub_Ωf hx))
  have hd2_has : ∀ x ∈ U, HasOrderedDerivAt (orderedDeriv (g ∘ f))
      (iterOrderedDeriv 2 g (f x) * (orderedDeriv f x) ^ 2 +
        orderedDeriv g (f x) * iterOrderedDeriv 2 f x) x := fun x hx ↦ by
    have hprod := ((hdiffg 1 (by decide) (f x) (hU_maps_Ωg x hx).1).hasOrderedDerivAt.comp x
        (hdifff 0 (by decide) x (hU_sub_Ωf hx)).hasOrderedDerivAt).mul
      (hdifff 1 (by decide) x (hU_sub_Ωf hx)).hasOrderedDerivAt
    have hfun_eq : (fun t ↦ (iterOrderedDeriv 1 g ∘ f) t * iterOrderedDeriv 1 f t) =
        fun t ↦ orderedDeriv g (f t) * orderedDeriv f t := rfl
    have hval_eq : orderedDeriv (iterOrderedDeriv 1 g) (f x) *
          orderedDeriv (iterOrderedDeriv 0 f) x * iterOrderedDeriv 1 f x +
          (iterOrderedDeriv 1 g ∘ f) x * orderedDeriv (iterOrderedDeriv 1 f) x =
        iterOrderedDeriv 2 g (f x) * (orderedDeriv f x) ^ 2 +
          orderedDeriv g (f x) * iterOrderedDeriv 2 f x := by
      change iterOrderedDeriv 2 g (f x) * orderedDeriv f x * orderedDeriv f x +
          orderedDeriv g (f x) * iterOrderedDeriv 2 f x = _
      ring
    rw [hfun_eq, hval_eq] at hprod
    exact hprod.congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU_open.mem_nhds hx, hd1_eq.symm⟩)
  have hdiff_comp : HasIterOrderedDerivOn 2 (g ∘ f) U := fun j hj x hx ↦ by
    rcases j with _ | _ | j
    · exact (hdiffg 0 (by decide) (f x) (hU_maps_Ωg x hx).1).comp x
        (hdifff 0 (by decide) x (hU_sub_Ωf hx))
    · exact (hd2_has x hx).isOrderedDiffAt
    · omega
  refine ⟨U, hU_open, hx₀U, hU_sub_A, hdiff_comp, fun ε hε ↦ ?_⟩
  obtain ⟨δg, hδg, _, hboundg⟩ := hbg (ε / 3 / Lf ^ 2) (by positivity)
  obtain ⟨δf, hδf, _, hboundf⟩ := hbf (ε / 3 / Lg) (by positivity)
  let δ := min (min r₀ (1 / 2)) (min (min δf (δg / Lf)) (ε / 6 / C3))
  have hIoo_U : Set.Ioo (x₀ - δ) (x₀ + δ) ⊆ U := fun z hz ↦
    mem_Ioo_sub_add_iff.mpr (lt_of_lt_of_le (mem_Ioo_sub_add_iff.mp hz)
      ((min_le_left _ _).trans (min_le_left _ _)))
  refine ⟨δ, lt_min (lt_min hr₀ one_half_pos)
    (lt_min (lt_min hδf (div_pos hδg hLf)) (by positivity)), hIoo_U, fun x hx y hy ↦ ?_⟩
  have hxU := hIoo_U hx
  have hyU := hIoo_U hy
  have hx_abs := mem_Ioo_sub_add_iff.mp hx
  have hy_abs := mem_Ioo_sub_add_iff.mp hy
  have hxU_abs := mem_Ioo_sub_add_iff.mp hxU
  have hyU_abs := mem_Ioo_sub_add_iff.mp hyU
  have hxy_le_one : |y - x| ≤ 1 := by
    have hx_half : |x - x₀| < 1 / 2 :=
      lt_of_lt_of_le hx_abs ((min_le_left _ _).trans (min_le_right _ _))
    have hy_half : |y - x₀| < 1 / 2 :=
      lt_of_lt_of_le hy_abs ((min_le_left _ _).trans (min_le_right _ _))
    linarith [abs_sub_le_tri (a := y) (b := x) (c := x₀)]
  have hx_df1 : |orderedDeriv f x| + 1 ≤ Lf := by
    have h1 := hbdf_val x (lt_of_lt_of_le hxU_abs ((min_le_left _ _).trans (min_le_left _ _)))
    dsimp [Lf]; linarith
  have hx_df : |orderedDeriv f x| ≤ Lf := by linarith
  have hx_d2f : 1 + |iterOrderedDeriv 2 f x| / 2 ≤ Qf := by
    have h1 := hbd2f_val x (lt_of_lt_of_le hxU_abs ((min_le_left _ _).trans (min_le_right _ _)))
    have hnonneg : 0 ≤ |iterOrderedDeriv 2 f x₀| := abs_nonneg _
    have h2 : 1 + |iterOrderedDeriv 2 f x| / 2 ≤ 1 + (|iterOrderedDeriv 2 f x₀| + 1) / 2 := by
      linarith [h1]
    have h3 : 1 + (|iterOrderedDeriv 2 f x₀| + 1) / 2 ≤ Qf := by
      change 1 + (|iterOrderedDeriv 2 f x₀| + 1) / 2 ≤ |iterOrderedDeriv 2 f x₀| + 3
      linarith
    exact h2.trans h3
  have hfx_dg : |orderedDeriv g (f x)| ≤ Lg :=
    (hbdg_val (f x) (lt_of_lt_of_le (hU_maps_g x hxU) (min_le_left _ _))).trans
      (by dsimp [Lg]; linarith)
  have hfx_d2g : |iterOrderedDeriv 2 g (f x)| ≤ Qg :=
    (hbd2g_val (f x) (lt_of_lt_of_le (hU_maps_g x hxU)
      ((min_le_right _ _).trans (min_le_left _ _)))).trans (by dsimp [Qg]; linarith)
  have hlip_xy : |f y - f x| ≤ Lf * |y - x| :=
    (abs_sub_le_of_linear_bound (hboundf₁ x
      (mem_Ioo_sub_add_iff.mpr (lt_of_lt_of_le hxU_abs
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))))
      y (mem_Ioo_sub_add_iff.mpr (lt_of_lt_of_le hyU_abs
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))))).trans
      (mul_le_mul_of_nonneg_right hx_df1 (abs_nonneg _))
  let rf := f y - taylorPoly 2 f x y
  let rg := g (f y) - taylorPoly 2 g (f x) (f y)
  let ef := f y - f x - orderedDeriv f x * (y - x)
  have hef_eq : ef = rf + iterOrderedDeriv 2 f x / 2 * (y - x) ^ 2 := by
    change f y - f x - orderedDeriv f x * (y - x) =
      (f y - taylorPoly 2 f x y) + iterOrderedDeriv 2 f x / 2 * (y - x) ^ 2
    rw [taylorPoly_two]; ring
  have hef_bound : |ef| ≤ Qf * |y - x| ^ 2 := by
    have hb_f0 := hboundf₂ x (mem_Ioo_sub_add_iff.mpr (lt_of_lt_of_le hxU_abs
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))))
      y (mem_Ioo_sub_add_iff.mpr (lt_of_lt_of_le hyU_abs
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))))
    rw [hef_eq]
    calc |rf + iterOrderedDeriv 2 f x / 2 * (y - x) ^ 2|
        ≤ |rf| + |iterOrderedDeriv 2 f x / 2 * (y - x) ^ 2| := abs_add_le _ _
      _ ≤ (1 + |iterOrderedDeriv 2 f x| / 2) * |y - x| ^ 2 := by
          rw [abs_mul, abs_div, abs_of_pos (zero_lt_two' 𝒩), abs_pow]
          linarith
      _ ≤ Qf * |y - x| ^ 2 := mul_le_mul_of_nonneg_right hx_d2f (by positivity)
  have hfx_in : f x ∈ Set.Ioo (f x₀ - δg) (f x₀ + δg) := mem_Ioo_sub_add_iff.mpr <| by
    have hx_lt : |x - x₀| < δg / Lf :=
      lt_of_lt_of_le hx_abs ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    calc |f x - f x₀| ≤ Lf * |x - x₀| := hfx_dist x hxU
      _ < Lf * (δg / Lf) := mul_lt_mul_of_pos_left hx_lt hLf
      _ = δg := mul_div_cancel₀ _ hLf.ne'
  have hfy_in : f y ∈ Set.Ioo (f x₀ - δg) (f x₀ + δg) := mem_Ioo_sub_add_iff.mpr <| by
    have hy_lt : |y - x₀| < δg / Lf :=
      lt_of_lt_of_le hy_abs ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    calc |f y - f x₀| ≤ Lf * |y - x₀| := hfx_dist y hyU
      _ < Lf * (δg / Lf) := mul_lt_mul_of_pos_left hy_lt hLf
      _ = δg := mul_div_cancel₀ _ hLf.ne'
  have hterm₁ : |rg| ≤ ε / 3 * |y - x| ^ 2 := by
    have hsq : |f y - f x| ^ 2 ≤ Lf ^ 2 * |y - x| ^ 2 := by
      calc |f y - f x| ^ 2 = |f y - f x| * |f y - f x| := sq _
        _ ≤ (Lf * |y - x|) * (Lf * |y - x|) :=
            mul_le_mul hlip_xy hlip_xy (abs_nonneg _) (by positivity)
        _ = Lf ^ 2 * |y - x| ^ 2 := by ring
    exact (hboundg (f x) hfx_in (f y) hfy_in).trans <|
      (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq
        (by rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hLf.ne')])
  have hx_f : x ∈ Set.Ioo (x₀ - δf) (x₀ + δf) := mem_Ioo_sub_add_iff.mpr
    (lt_of_lt_of_le hx_abs ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  have hy_f : y ∈ Set.Ioo (x₀ - δf) (x₀ + δf) := mem_Ioo_sub_add_iff.mpr
    (lt_of_lt_of_le hy_abs ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  have hterm₂ : |orderedDeriv g (f x) * rf| ≤ ε / 3 * |y - x| ^ 2 := by
    rw [abs_mul]
    exact (mul_le_mul hfx_dg (hboundf x hx_f y hy_f) (abs_nonneg _) hLg.le).trans_eq
      (by rw [← mul_assoc, mul_div_cancel₀ _ hLg.ne'])
  let rem3 := iterOrderedDeriv 2 g (f x) * orderedDeriv f x * (y - x) * ef +
    iterOrderedDeriv 2 g (f x) / 2 * ef ^ 2
  have hxy_small : |y - x| ≤ 2 * (ε / 6 / C3) := by
    have hx3 : |x - x₀| < ε / 6 / C3 :=
      lt_of_lt_of_le hx_abs ((min_le_right _ _).trans (min_le_right _ _))
    have hy3 : |y - x₀| < ε / 6 / C3 :=
      lt_of_lt_of_le hy_abs ((min_le_right _ _).trans (min_le_right _ _))
    linarith [abs_sub_le_tri (a := y) (b := x) (c := x₀)]
  have hterm₃ : |rem3| ≤ ε / 3 * |y - x| ^ 2 := by
    have hp1 : |iterOrderedDeriv 2 g (f x) * orderedDeriv f x * (y - x) * ef| ≤
        Qg * Lf * Qf * |y - x| ^ 3 := by
      rw [abs_mul, abs_mul, abs_mul]
      calc |iterOrderedDeriv 2 g (f x)| * |orderedDeriv f x| * |y - x| * |ef|
          ≤ Qg * Lf * |y - x| * (Qf * |y - x| ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_right
                (mul_le_mul hfx_d2g hx_df (abs_nonneg _) hQg.le) (abs_nonneg _))
              hef_bound (abs_nonneg _) (by positivity)
        _ = Qg * Lf * Qf * |y - x| ^ 3 := by ring
    have hp2 : |iterOrderedDeriv 2 g (f x) / 2 * ef ^ 2| ≤ Qg * Qf ^ 2 * |y - x| ^ 3 := by
      rw [abs_mul, abs_div, abs_of_pos (zero_lt_two' 𝒩), abs_pow]
      have h4 : |y - x| ^ 4 ≤ |y - x| ^ 3 := by
        calc |y - x| ^ 4 = |y - x| ^ 3 * |y - x| := by ring
          _ ≤ |y - x| ^ 3 * 1 := mul_le_mul_of_nonneg_left hxy_le_one (by positivity)
          _ = |y - x| ^ 3 := mul_one _
      have hef2 : |ef| ^ 2 ≤ Qf ^ 2 * |y - x| ^ 4 := by
        calc |ef| ^ 2 = |ef| * |ef| := sq _
          _ ≤ (Qf * |y - x| ^ 2) * (Qf * |y - x| ^ 2) :=
              mul_le_mul hef_bound hef_bound (abs_nonneg _) (by positivity)
          _ = Qf ^ 2 * |y - x| ^ 4 := by ring
      calc |iterOrderedDeriv 2 g (f x)| / 2 * |ef| ^ 2
          ≤ Qg * (Qf ^ 2 * |y - x| ^ 4) :=
            mul_le_mul (by linarith [abs_nonneg (iterOrderedDeriv 2 g (f x))]) hef2
              (by positivity) hQg.le
        _ = Qg * Qf ^ 2 * |y - x| ^ 4 := by ring
        _ ≤ Qg * Qf ^ 2 * |y - x| ^ 3 := mul_le_mul_of_nonneg_left h4 (by positivity)
    have hC3_le : (Qg * Lf * Qf + Qg * Qf ^ 2) * |y - x| ≤ ε / 3 := by
      calc (Qg * Lf * Qf + Qg * Qf ^ 2) * |y - x|
          ≤ C3 * |y - x| := mul_le_mul_of_nonneg_right (by dsimp [C3]; linarith) (abs_nonneg _)
        _ ≤ C3 * (2 * (ε / 6 / C3)) := mul_le_mul_of_nonneg_left hxy_small hC3.le
        _ = 2 * (C3 * (ε / 6 / C3)) := by ring
        _ = 2 * (ε / 6) := by rw [mul_div_cancel₀ _ hC3.ne']
        _ = ε / 3 := by ring
    calc |rem3|
        ≤ Qg * Lf * Qf * |y - x| ^ 3 + Qg * Qf ^ 2 * |y - x| ^ 3 :=
          (abs_add_le _ _).trans (add_le_add hp1 hp2)
      _ = ((Qg * Lf * Qf + Qg * Qf ^ 2) * |y - x|) * |y - x| ^ 2 := by ring
      _ ≤ ε / 3 * |y - x| ^ 2 := mul_le_mul_of_nonneg_right hC3_le (by positivity)
  have hd2_val : iterOrderedDeriv 2 (g ∘ f) x =
      iterOrderedDeriv 2 g (f x) * (orderedDeriv f x) ^ 2 +
        orderedDeriv g (f x) * iterOrderedDeriv 2 f x :=
    (hd2_has x hxU).orderedDeriv_eq
  have hsplit : (g ∘ f) y - taylorPoly 2 (g ∘ f) x y =
      rg + orderedDeriv g (f x) * rf + rem3 := by
    have hfy_diff : f y - f x = orderedDeriv f x * (y - x) + ef := by
      change f y - f x = orderedDeriv f x * (y - x) + (f y - f x - orderedDeriv f x * (y - x))
      ring
    have hrg_def : rg = g (f y) -
        (g (f x) + orderedDeriv g (f x) * (f y - f x) +
          iterOrderedDeriv 2 g (f x) / 2 * (f y - f x) ^ 2) := by
      change g (f y) - taylorPoly 2 g (f x) (f y) = _
      rw [taylorPoly_two]
    have hrem3_def : rem3 =
        iterOrderedDeriv 2 g (f x) * orderedDeriv f x * (y - x) * ef +
          iterOrderedDeriv 2 g (f x) / 2 * ef ^ 2 := rfl
    rw [Function.comp_apply, taylorPoly_two, Function.comp_apply, hd1_eq hxU, hd2_val,
      hrg_def, hrem3_def, hfy_diff, hef_eq]
    ring
  rw [hsplit]
  linarith [abs_add_le (rg + orderedDeriv g (f x) * rf) rem3,
    abs_add_le rg (orderedDeriv g (f x) * rf),
    show ε / 3 * |y - x| ^ 2 + ε / 3 * |y - x| ^ 2 + ε / 3 * |y - x| ^ 2 =
      ε * |y - x| ^ 2 by ring]

theorem IsWLUDOrderOn.comp_two {f g : 𝒩 → 𝒩} {A B : Set 𝒩}
    (hg : IsWLUDOrderOn 2 g B) (hf : IsWLUDOrderOn 2 f A) (hmaps : Set.MapsTo f A B) :
    IsWLUDOrderOn 2 (g ∘ f) A :=
  fun x₀ hx₀ ↦ (hg (f x₀) (hmaps hx₀)).comp_two (hf x₀ hx₀) hmaps


end WLUDOrderTwo

section PolynomialAndRational

variable {𝒩 : Type*} [Field 𝒩] [LinearOrder 𝒩] [IsStrictOrderedRing 𝒩]

private lemma polynomial_taylorPoly_eq (p : Polynomial 𝒩) (k : ℕ) (x y : 𝒩) :
    taylorPoly k (fun t ↦ p.eval t) x y =
      ∑ j ∈ Finset.range (k + 1), (p.taylor x).coeff j * (y - x) ^ j := by
  rw [taylorPoly_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfac_ne : (j.factorial : 𝒩) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hhasse : (Polynomial.derivative^[j] p).eval x =
      (j.factorial : 𝒩) * (Polynomial.hasseDeriv j p).eval x := by
    have hfun := congr_fun (Polynomial.factorial_smul_hasseDeriv (R := 𝒩) (k := j)) p
    rw [← hfun]
    simp
  rw [Polynomial.iterOrderedDeriv_eval, hhasse, Polynomial.taylor_coeff,
    mul_div_cancel_left₀ _ hfac_ne]

section Topo

variable [TopologicalSpace 𝒩] [OrderTopology 𝒩]

/-- Every polynomial `p : Polynomial 𝒩` is `WLUD^∞` on any open subset `A ⊆ 𝒩`. -/
theorem Polynomial.isWLUDInftyOn (p : Polynomial 𝒩) {A : Set 𝒩} (hA : IsOpen A) :
    IsWLUDInftyOn (fun x ↦ p.eval x) A := by
  intro x₀ hx₀ k
  obtain ⟨rA, hrA, hsubA⟩ := (nhds_basis_abs_sub_lt x₀).mem_iff.mp (hA.mem_nhds hx₀)
  have hdiff : HasIterOrderedDerivOn k (fun x ↦ p.eval x) A := fun j _ x _ ↦ by
    have hfun : iterOrderedDeriv j (fun x ↦ p.eval x) =
        fun x ↦ (Polynomial.derivative^[j] p).eval x :=
      funext (Polynomial.iterOrderedDeriv_eval p j)
    rw [hfun]
    exact Polynomial.isOrderedDiffAt_eval (Polynomial.derivative^[j] p) x
  refine ⟨A, hA, hx₀, Set.Subset.rfl, hdiff, fun ε hε ↦ ?_⟩
  let N := p.natDegree + k + 2
  let M : 𝒩 := ∑ i ∈ Finset.Ico (k + 1) N,
    ∑ m ∈ Finset.range ((Polynomial.hasseDeriv i p).natDegree + 1),
      |(Polynomial.hasseDeriv i p).coeff m| * (|x₀| + 1) ^ m
  have hM_nonneg : 0 ≤ M :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun m _ ↦ by positivity
  have hM1 : 0 < 2 * (M + 1) := by linarith
  let δ := min rA (min (1 / 2) (ε / (2 * (M + 1))))
  refine ⟨δ, lt_min hrA (lt_min one_half_pos (div_pos hε hM1)),
    fun z hz ↦ hsubA (lt_of_lt_of_le (mem_Ioo_sub_add_iff.mp hz) (min_le_left _ _)),
    fun x hx y hy ↦ ?_⟩
  have hx_abs := mem_Ioo_sub_add_iff.mp hx
  have hy_abs := mem_Ioo_sub_add_iff.mp hy
  have hx_half : |x - x₀| < 1 / 2 :=
    lt_of_lt_of_le hx_abs ((min_le_right _ _).trans (min_le_left _ _))
  have hy_half : |y - x₀| < 1 / 2 :=
    lt_of_lt_of_le hy_abs ((min_le_right _ _).trans (min_le_left _ _))
  have hxy_le_one : |y - x| ≤ 1 := by
    linarith [abs_sub_le_tri (a := y) (b := x) (c := x₀)]
  have hxy_eps : |y - x| ≤ ε / (M + 1) := by
    have hx_e : |x - x₀| < ε / (2 * (M + 1)) :=
      lt_of_lt_of_le hx_abs ((min_le_right _ _).trans (min_le_right _ _))
    have hy_e : |y - x₀| < ε / (2 * (M + 1)) :=
      lt_of_lt_of_le hy_abs ((min_le_right _ _).trans (min_le_right _ _))
    have htwo : ε / (2 * (M + 1)) + ε / (2 * (M + 1)) = ε / (M + 1) := by
      have hne : M + 1 ≠ 0 := by linarith
      field_simp; ring
    linarith [abs_sub_le_tri (a := y) (b := x) (c := x₀)]
  have hdeg : (p.taylor x).natDegree < N := by
    rw [Polynomial.natDegree_taylor]
    dsimp [N]; omega
  have heval_y : p.eval y = ∑ j ∈ Finset.range N, (p.taylor x).coeff j * (y - x) ^ j := by
    rw [← p.taylor_eval_sub x y, (p.taylor x).eval_eq_sum_range' hdeg (y - x)]
  have hkN : k + 1 ≤ N := by dsimp [N]; omega
  have hrem_eq : p.eval y - taylorPoly k (fun t ↦ p.eval t) x y =
      ∑ i ∈ Finset.Ico (k + 1) N, (p.taylor x).coeff i * (y - x) ^ i := by
    rw [heval_y, polynomial_taylorPoly_eq, ← Finset.sum_Ico_eq_sub _ hkN]
  have hx_bound : |x| ≤ |x₀| + 1 := by
    have htri := abs_add_le (x - x₀) x₀
    rw [sub_add_cancel] at htri
    linarith
  have hcoeff_le : ∀ i, |(p.taylor x).coeff i| ≤
      ∑ m ∈ Finset.range ((Polynomial.hasseDeriv i p).natDegree + 1),
        |(Polynomial.hasseDeriv i p).coeff m| * (|x₀| + 1) ^ m := fun i ↦ by
    rw [Polynomial.taylor_coeff, (Polynomial.hasseDeriv i p).eval_eq_sum_range]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx_bound m) (abs_nonneg _)
  have hpow_le : ∀ i ∈ Finset.Ico (k + 1) N, |y - x| ^ i ≤ |y - x| ^ (k + 1) := fun i hi ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Ico.mp hi).1
    rw [pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hxy_le_one)
  rw [hrem_eq]
  have hsum_le : |∑ i ∈ Finset.Ico (k + 1) N, (p.taylor x).coeff i * (y - x) ^ i| ≤
      M * |y - x| ^ (k + 1) := by
    calc |∑ i ∈ Finset.Ico (k + 1) N, (p.taylor x).coeff i * (y - x) ^ i|
        ≤ ∑ i ∈ Finset.Ico (k + 1) N, |(p.taylor x).coeff i * (y - x) ^ i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.Ico (k + 1) N,
            (∑ m ∈ Finset.range ((Polynomial.hasseDeriv i p).natDegree + 1),
              |(Polynomial.hasseDeriv i p).coeff m| * (|x₀| + 1) ^ m) * |y - x| ^ (k + 1) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [abs_mul, abs_pow]
          exact mul_le_mul (hcoeff_le i) (hpow_le i hi) (by positivity)
            (Finset.sum_nonneg fun m _ ↦ by positivity)
      _ = M * |y - x| ^ (k + 1) := (Finset.sum_mul _ _ _).symm
  have hM_eps : M * |y - x| ≤ ε := by
    have hM1_pos : 0 < M + 1 := by linarith
    calc M * |y - x| ≤ (M + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ ≤ (M + 1) * (ε / (M + 1)) := mul_le_mul_of_nonneg_left hxy_eps hM1_pos.le
      _ = ε := mul_div_cancel₀ _ hM1_pos.ne'
  calc |∑ i ∈ Finset.Ico (k + 1) N, (p.taylor x).coeff i * (y - x) ^ i|
      ≤ M * |y - x| ^ (k + 1) := hsum_le
    _ = (M * |y - x|) * |y - x| ^ k := by rw [pow_succ']; ring
    _ ≤ ε * |y - x| ^ k := mul_le_mul_of_nonneg_right hM_eps (by positivity)

end Topo

/-- Exact algebraic Taylor remainder identity for `f(t) = (1 - t)⁻¹` at `x ≠ 1` and `y ≠ 1`:
`(1 - y)⁻¹ - taylorPoly k (fun t ↦ (1 - t)⁻¹) x y` equals
`(y - x) ^ (k + 1) / ((1 - x) ^ (k + 1) * (1 - y))`. -/
theorem inv_one_sub_sub_taylorPoly (k : ℕ) {x y : 𝒩} (hx : x ≠ 1) (hy : y ≠ 1) :
    (1 - y)⁻¹ - taylorPoly k (fun t ↦ (1 - t)⁻¹) x y =
      (y - x) ^ (k + 1) / ((1 - x) ^ (k + 1) * (1 - y)) := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  rw [taylorPoly_def]
  have hsum : ∑ j ∈ Finset.range (k + 1),
      iterOrderedDeriv j (fun t : 𝒩 ↦ (1 - t)⁻¹) x / (j.factorial : 𝒩) * (y - x) ^ j =
      (1 - x)⁻¹ * ∑ j ∈ Finset.range (k + 1), ((y - x) * (1 - x)⁻¹) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfac : (j.factorial : 𝒩) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    rw [iterOrderedDeriv_inv_one_sub j hx, mul_div_cancel_left₀ _ hfac, pow_succ', mul_pow]
    ring
  rw [hsum]
  let r := (y - x) * (1 - x)⁻¹
  have h1mr : 1 - r = (1 - y) / (1 - x) := by dsimp [r]; field_simp; ring
  have hr_ne : r ≠ 1 := by
    intro hr1
    have h0 : 1 - r = 0 := sub_eq_zero.mpr hr1.symm
    rw [h1mr, div_eq_zero_iff] at h0
    exact h0.elim h1y h1x
  have hgeom := geom_sum_eq hr_ne (k + 1)
  have hgeom' : ∑ i ∈ Finset.range (k + 1), r ^ i = (1 - r ^ (k + 1)) / (1 - r) := by
    rw [hgeom]
    have hrm1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr_ne
    have h1mr_ne : 1 - r ≠ 0 := sub_ne_zero.mpr hr_ne.symm
    field_simp; ring
  change (1 - y)⁻¹ - (1 - x)⁻¹ * ∑ j ∈ Finset.range (k + 1), r ^ j =
    (y - x) ^ (k + 1) / ((1 - x) ^ (k + 1) * (1 - y))
  rw [hgeom', h1mr]
  have hrpow : r ^ (k + 1) = (y - x) ^ (k + 1) / (1 - x) ^ (k + 1) := by
    dsimp [r]; rw [mul_pow, inv_pow, div_eq_mul_inv]
  rw [hrpow]
  have h1xk : (1 - x) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) h1x
  field_simp; ring

section Topo

variable [TopologicalSpace 𝒩] [OrderTopology 𝒩]

private lemma isOpen_abs_lt_half : IsOpen {x : 𝒩 | |x| < 1 / 2} := by
  have heq : {x : 𝒩 | |x| < 1 / 2} = Set.Ioo (0 - 1 / 2) (0 + 1 / 2) := by
    ext x
    change |x| < 1 / 2 ↔ x ∈ Set.Ioo (0 - 1 / 2) (0 + 1 / 2)
    rw [mem_Ioo_sub_add_iff, sub_zero]
  rw [heq]
  exact isOpen_Ioo

/-- The non-polynomial rational function `f(x) = (1 - x)⁻¹` is `WLUD^∞` on the open ball
`{x : 𝒩 | |x| < 1 / 2}`. -/
theorem isWLUDInftyOn_inv_one_sub :
    IsWLUDInftyOn (fun x : 𝒩 ↦ (1 - x)⁻¹) {x : 𝒩 | |x| < 1 / 2} := by
  have hA_open : IsOpen {x : 𝒩 | |x| < 1 / 2} := isOpen_abs_lt_half
  have hdiff_all : ∀ k : ℕ,
      HasIterOrderedDerivOn k (fun x : 𝒩 ↦ (1 - x)⁻¹) {x : 𝒩 | |x| < 1 / 2} := by
    intro k j _ x hx
    have hx_lt : |x| < 1 / 2 := hx
    have hx_ne : x ≠ 1 := by intro h1; subst h1; norm_num at hx_lt
    have hfun_diff : IsOrderedDiffAt
        (fun t : 𝒩 ↦ (j.factorial : 𝒩) * (1 - t)⁻¹ ^ (j + 1)) x :=
      (((isOrderedDiffAt_const 1 x).sub (isOrderedDiffAt_id x)).inv (sub_ne_zero.mpr hx_ne.symm)
        |>.pow (j + 1)).const_mul (j.factorial : 𝒩)
    refine hfun_diff.congr_of_eventuallyEq ?_
    refine Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨{t : 𝒩 | |t| < 1 / 2}, hA_open.mem_nhds hx, fun t ht ↦ ?_⟩
    have ht_lt : |t| < 1 / 2 := ht
    have ht_ne : t ≠ 1 := by intro h1; subst h1; norm_num at ht_lt
    exact (iterOrderedDeriv_inv_one_sub j ht_ne).symm
  intro x₀ hx₀ k
  have hx₀_lt : |x₀| < 1 / 2 := hx₀
  refine ⟨{x : 𝒩 | |x| < 1 / 2}, hA_open, hx₀, Set.Subset.rfl, hdiff_all k, fun ε hε ↦ ?_⟩
  let rA : 𝒩 := 1 / 2 - |x₀|
  have hrA : 0 < rA := sub_pos.mpr hx₀_lt
  let Ck : 𝒩 := (2 : 𝒩) ^ (k + 2)
  have hCk : 0 < Ck := by positivity
  let δ := min rA (min (1 / 2) (ε / (2 * Ck)))
  have hsub : Set.Ioo (x₀ - δ) (x₀ + δ) ⊆ {x : 𝒩 | |x| < 1 / 2} := fun z hz ↦ by
    have hz_abs : |z - x₀| < rA := lt_of_lt_of_le (mem_Ioo_sub_add_iff.mp hz) (min_le_left _ _)
    have htri := abs_add_le (z - x₀) x₀
    rw [sub_add_cancel] at htri
    change |z| < 1 / 2
    dsimp [rA] at hz_abs
    linarith
  refine ⟨δ, lt_min hrA (lt_min one_half_pos (by positivity)), hsub, fun x hx y hy ↦ ?_⟩
  have hx_in : |x| < 1 / 2 := hsub hx
  have hy_in : |y| < 1 / 2 := hsub hy
  have hx_ne : x ≠ 1 := by intro h; subst h; norm_num at hx_in
  have hy_ne : y ≠ 1 := by intro h; subst h; norm_num at hy_in
  have h1x_lb : (1 : 𝒩) / 2 ≤ |1 - x| := by
    have htri := abs_add_le (1 - x) x
    rw [sub_add_cancel, abs_one] at htri
    linarith
  have h1y_lb : (1 : 𝒩) / 2 ≤ |1 - y| := by
    have htri := abs_add_le (1 - y) y
    rw [sub_add_cancel, abs_one] at htri
    linarith
  have hden_lb : (1 / 2 : 𝒩) ^ (k + 2) ≤ |(1 - x) ^ (k + 1) * (1 - y)| := by
    rw [abs_mul, abs_pow, pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) h1x_lb (k + 1)) h1y_lb
      (by positivity) (by positivity)
  have hden_pos : 0 < |(1 - x) ^ (k + 1) * (1 - y)| := lt_of_lt_of_le (by positivity) hden_lb
  have hxy_small : |y - x| ≤ ε / Ck := by
    have hx_e : |x - x₀| < ε / (2 * Ck) :=
      lt_of_lt_of_le (mem_Ioo_sub_add_iff.mp hx) ((min_le_right _ _).trans (min_le_right _ _))
    have hy_e : |y - x₀| < ε / (2 * Ck) :=
      lt_of_lt_of_le (mem_Ioo_sub_add_iff.mp hy) ((min_le_right _ _).trans (min_le_right _ _))
    have htwo : ε / (2 * Ck) + ε / (2 * Ck) = ε / Ck := by field_simp; ring
    linarith [abs_sub_le_tri (a := y) (b := x) (c := x₀)]
  rw [inv_one_sub_sub_taylorPoly k hx_ne hy_ne, abs_div, abs_pow, div_le_iff₀ hden_pos]
  have hCk_inv : Ck * (1 / 2 : 𝒩) ^ (k + 2) = 1 := by
    dsimp [Ck]; rw [← mul_pow]; norm_num
  calc |y - x| ^ (k + 1) = |y - x| * |y - x| ^ k := pow_succ' _ _
    _ ≤ (ε / Ck) * |y - x| ^ k := mul_le_mul_of_nonneg_right hxy_small (by positivity)
    _ = ε * |y - x| ^ k * ((1 / 2 : 𝒩) ^ (k + 2)) := by
        calc ε / Ck * |y - x| ^ k
            = ε / Ck * (Ck * (1 / 2 : 𝒩) ^ (k + 2)) * |y - x| ^ k := by rw [hCk_inv, mul_one]
          _ = ε * |y - x| ^ k * ((1 / 2 : 𝒩) ^ (k + 2)) := by field_simp
    _ ≤ ε * |y - x| ^ k * |(1 - x) ^ (k + 1) * (1 - y)| :=
        mul_le_mul_of_nonneg_left hden_lb (by positivity)

/-- Explicit `ε = 1` radius witness `δ_k = 1 / (k + 4)` at `x₀ = 0` for the rational function
`f(x) = (1 - x)⁻¹` on `A = {x : 𝒩 | |x| < 1 / 2}`, establishing non-vacuity of the radius
growth hypothesis of the one-variable analyticity theorem (``). -/
theorem isWLUDOrderWithRadiusAt_inv_one_sub_zero (k : ℕ) :
    IsWLUDOrderWithRadiusAt k (fun x : 𝒩 ↦ (1 - x)⁻¹) {x : 𝒩 | |x| < 1 / 2}
      0 1 (1 / ((k + 4 : ℕ) : 𝒩)) := by
  let δ : 𝒩 := 1 / ((k + 4 : ℕ) : 𝒩)
  have hk4_pos : (0 : 𝒩) < ((k + 4 : ℕ) : 𝒩) := by positivity
  have hδ_pos : 0 < δ := div_pos one_pos hk4_pos
  have hk4_ge4 : (4 : 𝒩) ≤ ((k + 4 : ℕ) : 𝒩) := by exact_mod_cast (Nat.le_add_left 4 k)
  have hδ_lt_half : δ < 1 / 2 := by
    dsimp [δ]; rw [div_lt_div_iff₀ hk4_pos (zero_lt_two' 𝒩)]; linarith
  have hA_open : IsOpen {x : 𝒩 | |x| < 1 / 2} := isOpen_abs_lt_half
  have h0_mem : (0 : 𝒩) ∈ {x : 𝒩 | |x| < 1 / 2} := by
    change |(0 : 𝒩)| < 1 / 2; rw [abs_zero]; exact one_half_pos
  have hIoo_sub : Set.Ioo (0 - δ) (0 + δ) ⊆ {x : 𝒩 | |x| < 1 / 2} := fun z hz ↦ by
    have hz_abs := mem_Ioo_sub_add_iff.mp hz
    rw [sub_zero] at hz_abs
    exact lt_trans hz_abs hδ_lt_half
  have hdiff_A : HasIterOrderedDerivOn k (fun x : 𝒩 ↦ (1 - x)⁻¹) {x : 𝒩 | |x| < 1 / 2} := by
    intro j hj x hx
    obtain ⟨_, _, hxΩx, _, hdiffx, _⟩ := isWLUDInftyOn_inv_one_sub x hx k
    exact hdiffx j hj x hxΩx
  refine ⟨hδ_pos, {x : 𝒩 | |x| < 1 / 2}, hA_open, h0_mem, Set.Subset.rfl, hdiff_A, hIoo_sub,
    fun x hx y hy ↦ ?_⟩
  have hx_abs : |x| < δ := by simpa only [sub_zero] using mem_Ioo_sub_add_iff.mp hx
  have hy_abs : |y| < δ := by simpa only [sub_zero] using mem_Ioo_sub_add_iff.mp hy
  have hx_half : |x| < 1 / 2 := lt_trans hx_abs hδ_lt_half
  have hy_half : |y| < 1 / 2 := lt_trans hy_abs hδ_lt_half
  have hx_ne : x ≠ 1 := by intro h; subst h; norm_num at hx_half
  have hy_ne : y ≠ 1 := by intro h; subst h; norm_num at hy_half
  have h1mδ_pos : 0 < 1 - δ := by linarith
  have h1x_lb : 1 - δ ≤ |1 - x| := by
    have htri := abs_add_le (1 - x) x; rw [sub_add_cancel, abs_one] at htri; linarith
  have h1y_lb : 1 - δ ≤ |1 - y| := by
    have htri := abs_add_le (1 - y) y; rw [sub_add_cancel, abs_one] at htri; linarith
  have hden_lb : (1 - δ) ^ (k + 2) ≤ |(1 - x) ^ (k + 1) * (1 - y)| := by
    rw [abs_mul, abs_pow, pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ h1mδ_pos.le h1x_lb (k + 1)) h1y_lb
      h1mδ_pos.le (by positivity)
  have hden_pos : 0 < |(1 - x) ^ (k + 1) * (1 - y)| := lt_of_lt_of_le (by positivity) hden_lb
  have hbernoulli : 2 * δ ≤ (1 - δ) ^ (k + 2) := by
    have hm2 : (-2 : 𝒩) ≤ -δ := by linarith
    have hb := one_add_mul_le_pow hm2 (k + 2)
    have hcast : 1 + ((k + 2 : ℕ) : 𝒩) * (-δ) = 2 * δ := by
      dsimp [δ]; have hk4_ne : ((k + 4 : ℕ) : 𝒩) ≠ 0 := hk4_pos.ne'
      push_cast; field_simp; ring
    rw [← sub_eq_add_neg] at hb
    linarith
  have hxy_le : |y - x| ≤ 2 * δ := by
    have htri : |y - x| ≤ |y| + |x| := by
      calc |y - x| = |y + (-x)| := by ring_nf
        _ ≤ |y| + |-x| := abs_add_le _ _
        _ = |y| + |x| := by rw [abs_neg]
    linarith
  rw [inv_one_sub_sub_taylorPoly k hx_ne hy_ne, abs_div, abs_pow, one_mul, div_le_iff₀ hden_pos,
    pow_succ]
  exact mul_le_mul_of_nonneg_left (hxy_le.trans (hbernoulli.trans hden_lb)) (by positivity)

end Topo

end PolynomialAndRational

end Nonarchimedean

end Papers.arxiv_2108_12933
