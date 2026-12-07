module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Dalaklis, Kiko Kawamura, Tobey
   Mathis, Michalis Paizanis, "The partial derivative of Okamoto's functions with respect to the
   parameter", arXiv:2110.11555, https://arxiv.org/abs/2110.11555. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# De Rham's Functional Equation, Takagi's Function, and Okamoto's Self-Affine Family

This module formalizes Section 1 of Dalaklis, Kawamura, Mathis, and Paizanis
(`arXiv:2110.11555v2`), establishing:

1. **De Rham's functional equation and Takagi's function**: `IsDeRhamSolution` for Lebesgue's
   singular function $L_a$, the sawtooth distance `takagiDist`, Takagi's function `takagiFun`,
   and Hata–Yamaguti's derivative identity $\partial_a L_a(x)|_{a=1/2} = 2 T(x)$.
2. **Okamoto's piecewise-linear approximation sequence and limit $F_a$**: the inductive sequence
   `okamotoApprox a n x` ($f_n$), its uniform Cauchy bound on $\mathbb{R}$ for $a \in (0, 1)$, the
   uniform limit `okamotoFun a x` ($F_a$), continuity and surjectivity of $F_a : [0, 1] \to [0, 1]$,
   the self-affine functional equation for $F_a$, and the identity $F_{1/3}(x) = x$.

## Main declarations

* `IsDeRhamSolution`, `takagiDist`, `takagiFun`, `hata_yamaguti_takagi_formula`.
* `okamotoKernel`, `okamotoContractionFactor`, `okamotoApprox`, `okamotoFun`,
  `continuous_okamotoFun`, `surjOn_okamotoFun_Icc`, `okamotoFun_functional_eq`,
  `okamotoFun_functional_eq_branches`, `okamotoFun_one_third`.

## Source correspondence

* `Draft-Okamoto-partial_derivative.tex` (`arXiv:2110.11555v2`):
  * `` — `IsDeRhamSolution`
  * `` — `takagiDist`, `takagiFun`, `hata_yamaguti_takagi_formula`
  * `` — `okamotoKernel`, `okamotoApprox`, `okamotoFun`,
    `continuous_okamotoFun`, `surjOn_okamotoFun_Icc`
  * `` — `okamotoFun_functional_eq`, `okamotoFun_functional_eq_branches`,
    `okamotoFun_one_third`

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Section 2 notes.
-/

@[expose] public section

open Filter Function Set Topology
open scoped BigOperators

namespace Papers.arxiv_2110_11555

/-! ### 1. De Rham's Functional Equation and Takagi's Function -/

section DeRhamAndTakagi

/-- Predicate asserting that `L : ℝ → ℝ` satisfies De Rham's functional equation on `[0, 1]` with
parameter `a`: `L x = a * L (2 * x)` on `[0, 1 / 2]` and
`L x = (1 - a) * L (2 * x - 1) + a` on `[1 / 2, 1]`. -/
def IsDeRhamSolution (a : ℝ) (L : ℝ → ℝ) : Prop :=
  (∀ x ∈ Icc (0 : ℝ) (1 / 2), L x = a * L (2 * x)) ∧
    (∀ x ∈ Icc (1 / 2 : ℝ) 1, L x = (1 - a) * L (2 * x - 1) + a)

/-- Definitional expansion of `IsDeRhamSolution`. -/
theorem isDeRhamSolution_def (a : ℝ) (L : ℝ → ℝ) :
    IsDeRhamSolution a L =
      ((∀ x ∈ Icc (0 : ℝ) (1 / 2), L x = a * L (2 * x)) ∧
        (∀ x ∈ Icc (1 / 2 : ℝ) 1, L x = (1 - a) * L (2 * x - 1) + a)) :=
  rfl

/-- At `a ≠ 1`, any solution of De Rham's functional equation vanishes at `0`. -/
theorem IsDeRhamSolution.map_zero {a : ℝ} (ha : a ≠ 1) {L : ℝ → ℝ} (hL : IsDeRhamSolution a L) :
    L 0 = 0 := by
  have h0 := hL.1 0 ⟨le_rfl, by norm_num⟩
  rw [mul_zero] at h0
  have hsub : (1 - a) * L 0 = 0 := by linarith
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr ha.symm)

/-- At `a ≠ 0`, any solution of De Rham's functional equation takes value `1` at `1`. -/
theorem IsDeRhamSolution.map_one {a : ℝ} (ha : a ≠ 0) {L : ℝ → ℝ} (hL : IsDeRhamSolution a L) :
    L 1 = 1 := by
  have h1 := hL.2 1 ⟨by norm_num, le_rfl⟩
  norm_num at h1
  have hsub : a * (L 1 - 1) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left ha)

/-- At `a ≠ 0`, any solution of De Rham's functional equation takes value `a` at `1 / 2`. -/
theorem IsDeRhamSolution.map_half {a : ℝ} (ha0 : a ≠ 0) {L : ℝ → ℝ}
    (hL : IsDeRhamSolution a L) : L (1 / 2) = a := by
  have hhalf := hL.1 (1 / 2) ⟨by norm_num, le_rfl⟩
  norm_num at hhalf
  rw [hhalf, hL.map_one ha0, mul_one]

/-- The identity function `id` solves De Rham's functional equation at `a = 1 / 2`. -/
theorem isDeRhamSolution_half_id : IsDeRhamSolution (1 / 2) id := by
  refine ⟨fun x _ ↦ ?_, fun x _ ↦ ?_⟩ <;> simp; ring

/-- Distance from `x : ℝ` to the nearest integer: `ϕ(x) = |x - round x|`. -/
noncomputable def takagiDist (x : ℝ) : ℝ :=
  |x - round x|

/-- Definitional expansion of `takagiDist`. -/
theorem takagiDist_def (x : ℝ) : takagiDist x = |x - round x| :=
  rfl

/-- `takagiDist` is non-negative everywhere. -/
theorem takagiDist_nonneg (x : ℝ) : 0 ≤ takagiDist x :=
  abs_nonneg _

/-- `takagiDist` is bounded above by `1 / 2` everywhere. -/
theorem takagiDist_le_half (x : ℝ) : takagiDist x ≤ 1 / 2 :=
  abs_sub_round x

/-- `takagiDist` is `1`-periodicity on `ℝ`. -/
@[simp, grind =]
theorem takagiDist_add_one (x : ℝ) : takagiDist (x + 1) = takagiDist x := by
  simp only [takagiDist_def, round_add_one, Int.cast_add, Int.cast_one]
  ring_nf

/-- Adding any natural number leaves `takagiDist` invariant. -/
@[simp]
theorem takagiDist_add_natCast (x : ℝ) (m : ℕ) : takagiDist (x + (m : ℝ)) = takagiDist x := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [← add_assoc, takagiDist_add_one, ih]

/-- On `[0, 1 / 2]`, `takagiDist x = x`. -/
theorem takagiDist_eq_self {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) : takagiDist x = x := by
  rcases eq_or_lt_of_le hx1 with rfl | hxlt
  · norm_num [takagiDist_def, round_eq]
  · have hr : round x = 0 := round_eq_zero_iff.mpr ⟨by linarith, hxlt⟩
    simp [takagiDist_def, hr, abs_of_nonneg hx0]

/-- On `[1 / 2, 1]`, `takagiDist x = 1 - x`. -/
theorem takagiDist_eq_one_sub {x : ℝ} (hx0 : 1 / 2 ≤ x) (hx1 : x ≤ 1) : takagiDist x = 1 - x := by
  have h := takagiDist_add_one (x - 1)
  have hsub : x - 1 + 1 = x := by ring
  rw [hsub] at h
  have hr : round (x - 1) = 0 := round_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  rw [h, takagiDist_def, hr]
  simp [abs_of_nonpos (by linarith : x - 1 ≤ 0)]

/-- Takagi's continuous nowhere-differentiable function
`T(x) = ∑' n : ℕ, (1 / 2) ^ n * takagiDist (2 ^ n * x)`. -/
noncomputable def takagiFun (x : ℝ) : ℝ :=
  ∑' n : ℕ, (1 / 2 : ℝ) ^ n * takagiDist ((2 : ℝ) ^ n * x)

/-- Definitional expansion of `takagiFun`. -/
theorem takagiFun_def (x : ℝ) :
    takagiFun x = ∑' n : ℕ, (1 / 2 : ℝ) ^ n * takagiDist ((2 : ℝ) ^ n * x) :=
  rfl

/-- Summability of the defining series for `takagiFun x`. -/
theorem summable_takagiFun_term (x : ℝ) :
    Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * takagiDist ((2 : ℝ) ^ n * x) := by
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (by positivity) (takagiDist_nonneg _))
    (fun n ↦ mul_le_mul_of_nonneg_left (takagiDist_le_half _) (by positivity)) ?_
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _

/-- Functional equation satisfied by Takagi's function `T(x)` on `[0, 1]`. -/
theorem takagiFun_functional_eq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    takagiFun x =
      if x ≤ 1 / 2 then x + (1 / 2 : ℝ) * takagiFun (2 * x)
      else (1 - x) + (1 / 2 : ℝ) * takagiFun (2 * x - 1) := by
  rw [takagiFun_def, (summable_takagiFun_term x).tsum_eq_zero_add]
  simp only [pow_zero, one_mul, pow_succ', mul_assoc]
  rw [tsum_mul_left]
  split_ifs with hhalf
  · rw [takagiDist_eq_self hx0 hhalf, takagiFun_def]
    congr 2
    refine tsum_congr fun n ↦ ?_
    ring_nf
  · push Not at hhalf
    rw [takagiDist_eq_one_sub hhalf.le hx1, takagiFun_def]
    congr 2
    refine tsum_congr fun n ↦ ?_
    congr 1
    have hpow : (2 : ℝ) * ((2 : ℝ) ^ n * x) = (2 : ℝ) ^ n * (2 * x - 1) + ((2 ^ n : ℕ) : ℝ) := by
      push_cast; ring
    rw [hpow, takagiDist_add_natCast]

/-- **Hata–Yamaguti formula**: if `a ↦ L a` solves De Rham's functional equation for every
`a ∈ (0, 1)` with `L (1 / 2) = id` on `[0, 1]` and bounded derivative `D(x) = ∂_a L_a(x)|_{a=1/2}`
on `[0, 1]`, then `D(x) = 2 * takagiFun x` for all `x ∈ [0, 1]`. -/
theorem hata_yamaguti_takagi_formula {L : ℝ → ℝ → ℝ}
    (hL : ∀ a ∈ Ioo (0 : ℝ) 1, IsDeRhamSolution a (L a))
    (hL_half : ∀ x ∈ Icc (0 : ℝ) 1, L (1 / 2) x = x)
    {D : ℝ → ℝ} (hD : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (fun a ↦ L a x) (D x) (1 / 2))
    (hD_bdd : ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, |D x| ≤ M) :
    ∀ x ∈ Icc (0 : ℝ) 1, D x = 2 * takagiFun x := by
  have hD_fe : ∀ x ∈ Icc (0 : ℝ) 1,
      D x = if x ≤ 1 / 2 then 2 * x + (1 / 2 : ℝ) * D (2 * x)
            else 2 * (1 - x) + (1 / 2 : ℝ) * D (2 * x - 1) := by
    intro x hx
    split_ifs with hhalf
    · have hx2 : 2 * x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith⟩
      have h1 : HasDerivAt (fun a ↦ a * L a (2 * x))
          (1 * L (1 / 2) (2 * x) + (1 / 2 : ℝ) * D (2 * x)) (1 / 2) :=
        (hasDerivAt_id (1 / 2 : ℝ)).mul (hD (2 * x) hx2)
      have hev : (fun a ↦ L a x) =ᶠ[𝓝 (1 / 2 : ℝ)] fun a ↦ a * L a (2 * x) := by
        filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)] with a ha
        exact (hL a ha).1 x ⟨hx.1, hhalf⟩
      have heq := (hD x hx).unique (h1.congr_of_eventuallyEq hev)
      rw [hL_half (2 * x) hx2] at heq
      linarith
    · push Not at hhalf
      have hx2 : 2 * x - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hx.2]⟩
      have h1 : HasDerivAt (fun a ↦ (1 - a) * L a (2 * x - 1) + a)
          ((0 - 1) * L (1 / 2) (2 * x - 1) + (1 - (1 / 2 : ℝ)) * D (2 * x - 1) + 1) (1 / 2) :=
        (((hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (1 / 2 : ℝ))).mul
          (hD (2 * x - 1) hx2)).add (hasDerivAt_id (1 / 2 : ℝ))
      have hev : (fun a ↦ L a x) =ᶠ[𝓝 (1 / 2 : ℝ)] fun a ↦ (1 - a) * L a (2 * x - 1) + a := by
        filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)] with a ha
        exact (hL a ha).2 x ⟨hhalf.le, hx.2⟩
      have heq := (hD x hx).unique (h1.congr_of_eventuallyEq hev)
      rw [hL_half (2 * x - 1) hx2] at heq
      linarith
  obtain ⟨M₀, hM₀⟩ := hD_bdd
  let M : ℝ := max (|M₀| + 2) 1
  have hM_pos : 0 < M := by positivity
  have hM_bound : ∀ x ∈ Icc (0 : ℝ) 1, |D x - 2 * takagiFun x| ≤ M := by
    intro x hx
    have hT_le : |takagiFun x| ≤ 1 := by
      have hnonneg : 0 ≤ takagiFun x :=
        tsum_nonneg fun n ↦ mul_nonneg (by positivity) (takagiDist_nonneg _)
      rw [abs_of_nonneg hnonneg, takagiFun_def]
      calc ∑' n : ℕ, (1 / 2 : ℝ) ^ n * takagiDist ((2 : ℝ) ^ n * x)
          ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) :=
            (summable_takagiFun_term x).tsum_le_tsum
              (fun n ↦ mul_le_mul_of_nonneg_left (takagiDist_le_half _) (by positivity))
              ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _)
        _ = 1 := by
            rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
            norm_num
    have hDx : |D x| ≤ |M₀| := (hM₀ x hx).trans (le_abs_self M₀)
    have hM1 : |M₀| + 2 ≤ M := le_max_left _ _
    have habs2 : |2 * takagiFun x| = 2 * |takagiFun x| := by
      rw [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    calc |D x - 2 * takagiFun x| ≤ |D x| + |2 * takagiFun x| := abs_sub _ _
      _ = |D x| + 2 * |takagiFun x| := by rw [habs2]
      _ ≤ |M₀| + 2 * 1 := by linarith
      _ ≤ M := by linarith
  have hstep : ∀ n : ℕ, ∀ x ∈ Icc (0 : ℝ) 1, |D x - 2 * takagiFun x| ≤ (1 / 2 : ℝ) ^ n * M := by
    intro n
    induction n with
    | zero => simpa using hM_bound
    | succ n ih =>
      intro x hx
      rw [hD_fe x hx, takagiFun_functional_eq hx.1 hx.2]
      split_ifs with hhalf
      · have hx2 : 2 * x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith⟩
        have hdiff : (2 * x + 1 / 2 * D (2 * x)) - 2 * (x + 1 / 2 * takagiFun (2 * x)) =
            (1 / 2 : ℝ) * (D (2 * x) - 2 * takagiFun (2 * x)) := by ring
        rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left (ih (2 * x) hx2) (by norm_num)
      · push Not at hhalf
        have hx2 : 2 * x - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hx.2]⟩
        have hdiff :
            (2 * (1 - x) + 1 / 2 * D (2 * x - 1)) - 2 * ((1 - x) + 1 / 2 * takagiFun (2 * x - 1)) =
              (1 / 2 : ℝ) * (D (2 * x - 1) - 2 * takagiFun (2 * x - 1)) := by ring
        rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left (ih (2 * x - 1) hx2) (by norm_num)
  intro x hx
  have htend : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * M) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_const M
  have hle0 : |D x - 2 * takagiFun x| ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun n ↦ hstep n x hx
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

end DeRhamAndTakagi

/-! ### 2. Okamoto's Piecewise-Linear Approximations and Self-Affine Limit $F_a$ -/

section OkamotoConstruction

/-- Elementary three-piece affine refinement kernel `w_a : ℝ → ℝ` sending
`0 ↦ 0`, `1/3 ↦ a`, `2/3 ↦ 1 - a`, `1 ↦ 1`. -/
noncomputable def okamotoKernel (a t : ℝ) : ℝ :=
  if t < 1 / 3 then 3 * a * t
  else if t < 2 / 3 then a + (3 * t - 1) * (1 - 2 * a)
  else (1 - a) + (3 * t - 2) * a

/-- Definitional expansion of `okamotoKernel`. -/
theorem okamotoKernel_def (a t : ℝ) :
    okamotoKernel a t =
      if t < 1 / 3 then 3 * a * t
      else if t < 2 / 3 then a + (3 * t - 1) * (1 - 2 * a)
      else (1 - a) + (3 * t - 2) * a :=
  rfl

@[simp, grind =]
theorem okamotoKernel_zero (a : ℝ) : okamotoKernel a 0 = 0 := by
  simp [okamotoKernel_def]

theorem okamotoKernel_one_third (a : ℝ) : okamotoKernel a (1 / 3) = a := by
  rw [okamotoKernel_def]
  split_ifs <;> linarith

@[simp, grind =]
theorem okamotoKernel_two_thirds (a : ℝ) : okamotoKernel a (2 / 3) = 1 - a := by
  rw [okamotoKernel_def]
  split_ifs <;> linarith

@[simp, grind =]
theorem okamotoKernel_one (a : ℝ) : okamotoKernel a 1 = 1 := by
  rw [okamotoKernel_def]
  split_ifs <;> linarith

theorem okamotoKernel_eq_left {a t : ℝ} (ht : t ≤ 1 / 3) : okamotoKernel a t = 3 * a * t := by
  rw [okamotoKernel_def]
  split_ifs with h1 h2
  · rfl
  · have ht_eq : t = 1 / 3 := le_antisymm ht (not_lt.mp h1)
    subst ht_eq; ring
  · linarith

theorem okamotoKernel_eq_mid {a t : ℝ} (ht0 : 1 / 3 ≤ t) (ht1 : t ≤ 2 / 3) :
    okamotoKernel a t = a + (3 * t - 1) * (1 - 2 * a) := by
  rw [okamotoKernel_def]
  split_ifs with h1 h2
  · linarith
  · rfl
  · have ht_eq : t = 2 / 3 := le_antisymm ht1 (not_lt.mp h2)
    subst ht_eq; ring

theorem okamotoKernel_eq_right {a t : ℝ} (ht : 2 / 3 ≤ t) :
    okamotoKernel a t = (1 - a) + (3 * t - 2) * a := by
  rw [okamotoKernel_def]
  split_ifs with h1 h2 <;> linarith

/-- On `[0, 1]`, `|okamotoKernel a t - t| ≤ |a - 1 / 3|`. -/
theorem abs_okamotoKernel_sub_self_le {a t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |okamotoKernel a t - t| ≤ |a - 1 / 3| := by
  rw [okamotoKernel_def]
  split_ifs with h1 h2
  · have hdiff : 3 * a * t - t = (3 * t) * (a - 1 / 3) := by ring
    rw [hdiff, abs_mul, abs_of_nonneg (by linarith)]
    nlinarith [abs_nonneg (a - 1 / 3)]
  · push Not at h1
    have hdiff : a + (3 * t - 1) * (1 - 2 * a) - t = (3 - 6 * t) * (a - 1 / 3) := by ring
    rw [hdiff, abs_mul]
    have habs : |3 - 6 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg (a - 1 / 3)]
  · push Not at h2
    have hdiff : (1 - a) + (3 * t - 2) * a - t = (3 * t - 3) * (a - 1 / 3) := by ring
    rw [hdiff, abs_mul, abs_of_nonpos (by linarith)]
    nlinarith [abs_nonneg (a - 1 / 3)]

/-- Contraction factor `max |a| |1 - 2 * a|` controlling Okamoto's iteration on `(0, 1)`. -/
def okamotoContractionFactor (a : ℝ) : ℝ :=
  max |a| |1 - 2 * a|

/-- Definitional expansion of `okamotoContractionFactor`. -/
theorem okamotoContractionFactor_def (a : ℝ) :
    okamotoContractionFactor a = max |a| |1 - 2 * a| :=
  rfl

theorem okamotoContractionFactor_nonneg (a : ℝ) : 0 ≤ okamotoContractionFactor a :=
  le_max_of_le_left (abs_nonneg a)

theorem okamotoContractionFactor_lt_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    okamotoContractionFactor a < 1 := by
  rw [okamotoContractionFactor_def, max_lt_iff, abs_lt, abs_lt]
  exact ⟨⟨by linarith, ha1⟩, ⟨by linarith, by linarith⟩⟩

/-- On `[0, 1]`,
`|okamotoKernel a t₂ - okamotoKernel a t₁| ≤ 3 * okamotoContractionFactor a * |t₂ - t₁|`. -/
theorem lipschitz_okamotoKernel_Icc (a : ℝ) {t₁ t₂ : ℝ}
    (ht₁0 : 0 ≤ t₁) (ht₁1 : t₁ ≤ 1) (ht₂0 : 0 ≤ t₂) (ht₂1 : t₂ ≤ 1) :
    |okamotoKernel a t₂ - okamotoKernel a t₁| ≤ 3 * okamotoContractionFactor a * |t₂ - t₁| := by
  set r := okamotoContractionFactor a
  have hr_a : |a| ≤ r := le_max_left _ _
  have hr_12a : |1 - 2 * a| ≤ r := le_max_right _ _
  have h_piece : ∀ u v : ℝ,
      ((0 ≤ u ∧ u ≤ 1 / 3 ∧ 0 ≤ v ∧ v ≤ 1 / 3) ∨
       (1 / 3 ≤ u ∧ u ≤ 2 / 3 ∧ 1 / 3 ≤ v ∧ v ≤ 2 / 3) ∨
       (2 / 3 ≤ u ∧ u ≤ 1 ∧ 2 / 3 ≤ v ∧ v ≤ 1)) →
      |okamotoKernel a v - okamotoKernel a u| ≤ 3 * r * |v - u| := by
    intro u v hcases
    have hvu : 0 ≤ |v - u| := abs_nonneg _
    rcases hcases with ⟨_, hu1, _, hv1⟩ | ⟨hu0, hu1, hv0, hv1⟩ | ⟨hu0, _, hv0, _⟩
    · rw [okamotoKernel_eq_left hv1, okamotoKernel_eq_left hu1]
      have hdiff : 3 * a * v - 3 * a * u = (3 * a) * (v - u) := by ring
      rw [hdiff, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      nlinarith
    · rw [okamotoKernel_eq_mid hv0 hv1, okamotoKernel_eq_mid hu0 hu1]
      have hdiff : (a + (3 * v - 1) * (1 - 2 * a)) - (a + (3 * u - 1) * (1 - 2 * a)) =
          (3 * (1 - 2 * a)) * (v - u) := by ring
      rw [hdiff, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      nlinarith
    · rw [okamotoKernel_eq_right hv0, okamotoKernel_eq_right hu0]
      have hdiff : ((1 - a) + (3 * v - 2) * a) - ((1 - a) + (3 * u - 2) * a) =
          (3 * a) * (v - u) := by ring
      rw [hdiff, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      nlinarith
  have h_ord : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      |okamotoKernel a v - okamotoKernel a u| ≤ 3 * r * |v - u| := by
    intro u v hu0 huv hv1
    by_cases hv_le1 : v ≤ 1 / 3
    · exact h_piece u v (Or.inl ⟨hu0, huv.trans hv_le1, hu0.trans huv, hv_le1⟩)
    push Not at hv_le1
    by_cases hu_le1 : u ≤ 1 / 3
    · by_cases hv_le2 : v ≤ 2 / 3
      · calc |okamotoKernel a v - okamotoKernel a u|
            ≤ |okamotoKernel a v - okamotoKernel a (1 / 3)| +
                |okamotoKernel a (1 / 3) - okamotoKernel a u| := abs_sub_le _ _ _
          _ ≤ 3 * r * |v - 1 / 3| + 3 * r * |1 / 3 - u| := add_le_add
                (h_piece (1 / 3) v (Or.inr (Or.inl ⟨le_rfl, by norm_num, hv_le1.le, hv_le2⟩)))
                (h_piece u (1 / 3) (Or.inl ⟨hu0, hu_le1, by norm_num, le_rfl⟩))
          _ = 3 * r * |v - u| := by
                rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
                  abs_of_nonneg (by linarith)]
                ring
      · push Not at hv_le2
        calc |okamotoKernel a v - okamotoKernel a u|
            ≤ |okamotoKernel a v - okamotoKernel a (2 / 3)| +
                (|okamotoKernel a (2 / 3) - okamotoKernel a (1 / 3)| +
                 |okamotoKernel a (1 / 3) - okamotoKernel a u|) := by
              have h1 :=
                abs_sub_le (okamotoKernel a v) (okamotoKernel a (2 / 3)) (okamotoKernel a u)
              have h2 := abs_sub_le (okamotoKernel a (2 / 3)) (okamotoKernel a (1 / 3))
                (okamotoKernel a u)
              linarith
          _ ≤ 3 * r * |v - 2 / 3| + (3 * r * |2 / 3 - 1 / 3| + 3 * r * |1 / 3 - u|) := add_le_add
                (h_piece (2 / 3) v (Or.inr (Or.inr ⟨le_rfl, by norm_num, hv_le2.le, hv1⟩)))
                (add_le_add
                  (h_piece (1 / 3) (2 / 3)
                    (Or.inr (Or.inl ⟨le_rfl, by norm_num, by norm_num, le_rfl⟩)))
                  (h_piece u (1 / 3) (Or.inl ⟨hu0, hu_le1, by norm_num, le_rfl⟩)))
          _ = 3 * r * |v - u| := by
                rw [abs_of_nonneg (by linarith),
                  abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3 - 1 / 3),
                  abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
                ring
    · push Not at hu_le1
      by_cases hv_le2 : v ≤ 2 / 3
      · exact h_piece u v
          (Or.inr (Or.inl ⟨hu_le1.le, huv.trans hv_le2, hu_le1.le.trans huv, hv_le2⟩))
      · push Not at hv_le2
        by_cases hu_le2 : u ≤ 2 / 3
        · calc |okamotoKernel a v - okamotoKernel a u|
              ≤ |okamotoKernel a v - okamotoKernel a (2 / 3)| +
                  |okamotoKernel a (2 / 3) - okamotoKernel a u| := abs_sub_le _ _ _
            _ ≤ 3 * r * |v - 2 / 3| + 3 * r * |2 / 3 - u| := add_le_add
                  (h_piece (2 / 3) v (Or.inr (Or.inr ⟨le_rfl, by norm_num, hv_le2.le, hv1⟩)))
                  (h_piece u (2 / 3) (Or.inr (Or.inl ⟨hu_le1.le, hu_le2, by norm_num, le_rfl⟩)))
            _ = 3 * r * |v - u| := by
                  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
                    abs_of_nonneg (by linarith)]
                  ring
        · push Not at hu_le2
          exact h_piece u v (Or.inr (Or.inr ⟨hu_le2.le, huv.trans hv1, hu_le2.le.trans huv, hv1⟩))
  rcases le_total t₁ t₂ with hle | hge
  · exact h_ord t₁ t₂ ht₁0 hle ht₂1
  · rw [abs_sub_comm (okamotoKernel a t₂), abs_sub_comm t₂]
    exact h_ord t₂ t₁ ht₂0 hge ht₁1

/-- Okamoto's `n`-th piecewise-linear approximation `f_n(x)` on `ℝ`:
`okamotoApprox a 0 x = x`, and on each ternary interval `[k / 3 ^ n, (k + 1) / 3 ^ n]`,
`okamotoApprox a (n + 1)` interpolates the endpoints via `okamotoKernel a`. -/
noncomputable def okamotoApprox (a : ℝ) : ℕ → ℝ → ℝ
  | 0, x => x
  | n + 1, x =>
    let k : ℤ := ⌊(3 : ℝ) ^ n * x⌋
    let y₀ := okamotoApprox a n ((k : ℝ) / (3 : ℝ) ^ n)
    let y₁ := okamotoApprox a n (((k + 1 : ℤ) : ℝ) / (3 : ℝ) ^ n)
    y₀ + okamotoKernel a ((3 : ℝ) ^ n * x - (k : ℝ)) * (y₁ - y₀)

@[simp, grind =]
theorem okamotoApprox_zero (a x : ℝ) : okamotoApprox a 0 x = x :=
  rfl

theorem okamotoApprox_succ (a : ℝ) (n : ℕ) (x : ℝ) :
    okamotoApprox a (n + 1) x =
      let k : ℤ := ⌊(3 : ℝ) ^ n * x⌋
      let y₀ := okamotoApprox a n ((k : ℝ) / (3 : ℝ) ^ n)
      let y₁ := okamotoApprox a n (((k + 1 : ℤ) : ℝ) / (3 : ℝ) ^ n)
      y₀ + okamotoKernel a ((3 : ℝ) ^ n * x - (k : ℝ)) * (y₁ - y₀) :=
  rfl

/-- On each closed ternary interval `[k / 3 ^ n, (k + 1) / 3 ^ n]` (`k : ℤ`),
`okamotoApprox a (n + 1)` is given explicitly by the `k`-th branch formula. -/
theorem okamotoApprox_succ_of_mem_Icc (a : ℝ) (n : ℕ) (k : ℤ) {x : ℝ}
    (hlo : (k : ℝ) / (3 : ℝ) ^ n ≤ x) (hhi : x ≤ ((k + 1 : ℤ) : ℝ) / (3 : ℝ) ^ n) :
    okamotoApprox a (n + 1) x =
      okamotoApprox a n ((k : ℝ) / (3 : ℝ) ^ n) +
        okamotoKernel a ((3 : ℝ) ^ n * x - (k : ℝ)) *
          (okamotoApprox a n (((k + 1 : ℤ) : ℝ) / (3 : ℝ) ^ n) -
            okamotoApprox a n ((k : ℝ) / (3 : ℝ) ^ n)) := by
  have h3n : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have hmul_lo : (k : ℝ) ≤ (3 : ℝ) ^ n * x := by
    have := (div_le_iff₀ h3n).mp hlo; linarith
  have hmul_hi : (3 : ℝ) ^ n * x ≤ ((k + 1 : ℤ) : ℝ) := by
    have := (le_div_iff₀ h3n).mp hhi; linarith
  rcases lt_or_eq_of_le hmul_hi with hlt | heq
  · have hfl : ⌊(3 : ℝ) ^ n * x⌋ = k := Int.floor_eq_iff.mpr ⟨hmul_lo, by exact_mod_cast hlt⟩
    simp [okamotoApprox_succ, hfl]
  · have hfl : ⌊(3 : ℝ) ^ n * x⌋ = k + 1 :=
      Int.floor_eq_iff.mpr ⟨heq.ge, by push_cast at heq ⊢; linarith⟩
    have hsub1 : (3 : ℝ) ^ n * x - (k : ℝ) = 1 := by push_cast at heq; linarith
    have hsub0 : (3 : ℝ) ^ n * x - ((k + 1 : ℤ) : ℝ) = 0 := sub_eq_zero.mpr heq
    rw [okamotoApprox_succ]
    dsimp only
    rw [hfl, hsub0, okamotoKernel_zero, zero_mul, add_zero, hsub1, okamotoKernel_one, one_mul]
    ring

/-- For every `n : ℕ` and `k : ℤ`, `okamotoApprox a n` is affine on
`[k / 3 ^ n, (k + 1) / 3 ^ n]`. -/
theorem okamotoApprox_affine_on_Icc (a : ℝ) (n : ℕ) (k : ℤ) {x : ℝ}
    (hlo : (k : ℝ) / (3 : ℝ) ^ n ≤ x) (hhi : x ≤ ((k + 1 : ℤ) : ℝ) / (3 : ℝ) ^ n) :
    okamotoApprox a n x =
      okamotoApprox a n ((k : ℝ) / (3 : ℝ) ^ n) +
        ((3 : ℝ) ^ n * x - (k : ℝ)) *
          (okamotoApprox a n (((k + 1 : ℤ) : ℝ) / (3 : ℝ) ^ n) -
            okamotoApprox a n ((k : ℝ) / (3 : ℝ) ^ n)) := by
  cases n with
  | zero =>
    simp only [okamotoApprox_zero, pow_zero, div_one, one_mul, Int.cast_add, Int.cast_one]
    ring
  | succ m =>
    have h3m : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
    have h3s : (3 : ℝ) ^ (m + 1) = 3 * (3 : ℝ) ^ m := by ring
    let q : ℤ := k / 3
    let r : ℤ := k % 3
    have hk_eq : k = 3 * q + r := (Int.mul_ediv_add_emod k 3).symm
    have hr0 : 0 ≤ r := Int.emod_nonneg k (by norm_num)
    have hr3 : r < 3 := Int.emod_lt_of_pos k (by norm_num)
    have hq_lo_k : (q : ℝ) / (3 : ℝ) ^ m ≤ (k : ℝ) / (3 : ℝ) ^ (m + 1) := by
      rw [div_le_div_iff₀ h3m (by positivity), h3s]
      have hcast : ((3 * q : ℤ) : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr (by omega)
      push_cast at hcast ⊢; nlinarith
    have hq_lo : (q : ℝ) / (3 : ℝ) ^ m ≤ x := hq_lo_k.trans hlo
    have hq_hi : x ≤ ((q + 1 : ℤ) : ℝ) / (3 : ℝ) ^ m := by
      refine hhi.trans ?_
      rw [div_le_div_iff₀ (by positivity) h3m, h3s]
      have hcast : ((k + 1 : ℤ) : ℝ) ≤ ((3 * (q + 1) : ℤ) : ℝ) := Int.cast_le.mpr (by omega)
      push_cast at hcast ⊢; nlinarith
    have hq_hi_k1 : ((k + 1 : ℤ) : ℝ) / (3 : ℝ) ^ (m + 1) ≤ ((q + 1 : ℤ) : ℝ) / (3 : ℝ) ^ m := by
      rw [div_le_div_iff₀ (by positivity) h3m, h3s]
      have hcast : ((k + 1 : ℤ) : ℝ) ≤ ((3 * (q + 1) : ℤ) : ℝ) := Int.cast_le.mpr (by omega)
      push_cast at hcast ⊢; nlinarith
    have hk_le_k1 : (k : ℝ) / (3 : ℝ) ^ (m + 1) ≤ ((k + 1 : ℤ) : ℝ) / (3 : ℝ) ^ (m + 1) := by
      gcongr; linarith
    rw [okamotoApprox_succ_of_mem_Icc a m q hq_lo hq_hi,
      okamotoApprox_succ_of_mem_Icc a m q hq_lo_k (hk_le_k1.trans hq_hi_k1),
      okamotoApprox_succ_of_mem_Icc a m q (hq_lo_k.trans hk_le_k1) hq_hi_k1]
    set t : ℝ := (3 : ℝ) ^ m * x - (q : ℝ)
    set t₀ : ℝ := (3 : ℝ) ^ m * ((k : ℝ) / (3 : ℝ) ^ (m + 1)) - (q : ℝ)
    set t₁ : ℝ := (3 : ℝ) ^ m * (((k + 1 : ℤ) : ℝ) / (3 : ℝ) ^ (m + 1)) - (q : ℝ)
    have ht₀_eq : t₀ = (r : ℝ) / 3 := by
      dsimp only [t₀]; rw [h3s, hk_eq]; push_cast; field_simp [h3m.ne']; ring
    have ht₁_eq : t₁ = ((r : ℝ) + 1) / 3 := by
      dsimp only [t₁]; rw [h3s, hk_eq]; push_cast; field_simp [h3m.ne']; ring
    have ht_eq : t = t₀ + ((3 : ℝ) ^ (m + 1) * x - (k : ℝ)) * (t₁ - t₀) := by
      dsimp only [t, t₀, t₁]; rw [h3s]; push_cast; field_simp [h3m.ne']; ring
    have hlo_t : t₀ ≤ t := by dsimp [t₀, t]; gcongr
    have hhi_t : t ≤ t₁ := by dsimp [t, t₁]; gcongr
    have hk_aff : okamotoKernel a t =
        okamotoKernel a t₀ + ((3 : ℝ) ^ (m + 1) * x - (k : ℝ)) *
          (okamotoKernel a t₁ - okamotoKernel a t₀) := by
      have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hr_cases with hr0' | hr1' | hr2'
      · have ht0_val : t₀ = 0 := by simp [ht₀_eq, hr0']
        have ht1_val : t₁ = 1 / 3 := by simp [ht₁_eq, hr0']
        rw [okamotoKernel_eq_left (ht1_val ▸ hhi_t), okamotoKernel_eq_left (by linarith [ht0_val]),
          okamotoKernel_eq_left (by linarith [ht1_val]), ht_eq]
        ring
      · have ht0_val : t₀ = 1 / 3 := by simp [ht₀_eq, hr1']
        have ht1_val : t₁ = 2 / 3 := by rw [ht₁_eq, hr1']; push_cast; norm_num
        rw [okamotoKernel_eq_mid (ht0_val ▸ hlo_t) (ht1_val ▸ hhi_t),
          okamotoKernel_eq_mid (by linarith [ht0_val]) (by linarith [ht0_val]),
          okamotoKernel_eq_mid (by linarith [ht1_val]) (by linarith [ht1_val]), ht_eq]
        ring
      · have ht0_val : t₀ = 2 / 3 := by simp [ht₀_eq, hr2']
        have ht1_val : t₁ = 1 := by rw [ht₁_eq, hr2']; norm_num
        rw [okamotoKernel_eq_right (ht0_val ▸ hlo_t),
          okamotoKernel_eq_right (by linarith [ht0_val]),
          okamotoKernel_eq_right (by linarith [ht1_val]), ht_eq]
        ring
    rw [hk_aff]
    ring

/-- Continuity of `okamotoApprox a n` on `ℝ` for every `n : ℕ`. -/
theorem continuous_okamotoApprox (a : ℝ) (n : ℕ) : Continuous (okamotoApprox a n) := by
  rw [continuous_iff_continuousAt]
  intro x
  let k : ℤ := ⌊(3 : ℝ) ^ n * x⌋
  have h3n : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have hlo : (k : ℝ) / (3 : ℝ) ^ n ≤ x := by
    rw [div_le_iff₀ h3n]
    have := Int.floor_le ((3 : ℝ) ^ n * x)
    dsimp only [k]; linarith
  have hhi : x < ((k + 1 : ℤ) : ℝ) / (3 : ℝ) ^ n := by
    rw [lt_div_iff₀ h3n, mul_comm]; push_cast
    exact Int.lt_floor_add_one ((3 : ℝ) ^ n * x)
  rcases lt_or_eq_of_le hlo with hlt | heq
  · have hmem : Ioo ((k : ℝ) / (3 : ℝ) ^ n) (((k + 1 : ℤ) : ℝ) / (3 : ℝ) ^ n) ∈ 𝓝 x :=
      Ioo_mem_nhds hlt hhi
    have hev : okamotoApprox a n =ᶠ[𝓝 x] fun y : ℝ ↦
        okamotoApprox a n ((k : ℝ) / (3 : ℝ) ^ n) +
          ((3 : ℝ) ^ n * y - (k : ℝ)) *
            (okamotoApprox a n (((k + 1 : ℤ) : ℝ) / (3 : ℝ) ^ n) -
              okamotoApprox a n ((k : ℝ) / (3 : ℝ) ^ n)) :=
      Filter.mem_of_superset hmem fun y hy ↦ okamotoApprox_affine_on_Icc a n k hy.1.le hy.2.le
    exact (Continuous.continuousAt (by fun_prop)).congr hev.symm
  · have hmem : Ioo (((k - 1 : ℤ) : ℝ) / (3 : ℝ) ^ n) (((k + 1 : ℤ) : ℝ) / (3 : ℝ) ^ n) ∈ 𝓝 x := by
      refine Ioo_mem_nhds ?_ hhi
      rw [← heq]; gcongr; linarith
    have hev : okamotoApprox a n =ᶠ[𝓝 x] fun y : ℝ ↦
        if y ≤ (k : ℝ) / (3 : ℝ) ^ n then
          okamotoApprox a n (((k - 1 : ℤ) : ℝ) / (3 : ℝ) ^ n) +
            ((3 : ℝ) ^ n * y - ((k - 1 : ℤ) : ℝ)) *
              (okamotoApprox a n ((k : ℝ) / (3 : ℝ) ^ n) -
                okamotoApprox a n (((k - 1 : ℤ) : ℝ) / (3 : ℝ) ^ n))
        else
          okamotoApprox a n ((k : ℝ) / (3 : ℝ) ^ n) +
            ((3 : ℝ) ^ n * y - (k : ℝ)) *
              (okamotoApprox a n (((k + 1 : ℤ) : ℝ) / (3 : ℝ) ^ n) -
                okamotoApprox a n ((k : ℝ) / (3 : ℝ) ^ n)) := by
      refine Filter.mem_of_superset hmem fun y hy ↦ ?_
      change okamotoApprox a n y =
        if y ≤ (k : ℝ) / (3 : ℝ) ^ n then
          okamotoApprox a n (((k - 1 : ℤ) : ℝ) / (3 : ℝ) ^ n) +
            ((3 : ℝ) ^ n * y - ((k - 1 : ℤ) : ℝ)) *
              (okamotoApprox a n ((k : ℝ) / (3 : ℝ) ^ n) -
                okamotoApprox a n (((k - 1 : ℤ) : ℝ) / (3 : ℝ) ^ n))
        else
          okamotoApprox a n ((k : ℝ) / (3 : ℝ) ^ n) +
            ((3 : ℝ) ^ n * y - (k : ℝ)) *
              (okamotoApprox a n (((k + 1 : ℤ) : ℝ) / (3 : ℝ) ^ n) -
                okamotoApprox a n ((k : ℝ) / (3 : ℝ) ^ n))
      split_ifs with hle
      · simpa using okamotoApprox_affine_on_Icc a n (k - 1) hy.1.le
          (by push_cast; ring_nf at *; linarith)
      · push Not at hle
        exact okamotoApprox_affine_on_Icc a n k hle.le hy.2.le
    have hcont_if : Continuous fun y : ℝ ↦
        if y ≤ (k : ℝ) / (3 : ℝ) ^ n then
          okamotoApprox a n (((k - 1 : ℤ) : ℝ) / (3 : ℝ) ^ n) +
            ((3 : ℝ) ^ n * y - ((k - 1 : ℤ) : ℝ)) *
              (okamotoApprox a n ((k : ℝ) / (3 : ℝ) ^ n) -
                okamotoApprox a n (((k - 1 : ℤ) : ℝ) / (3 : ℝ) ^ n))
        else
          okamotoApprox a n ((k : ℝ) / (3 : ℝ) ^ n) +
            ((3 : ℝ) ^ n * y - (k : ℝ)) *
              (okamotoApprox a n (((k + 1 : ℤ) : ℝ) / (3 : ℝ) ^ n) -
                okamotoApprox a n ((k : ℝ) / (3 : ℝ) ^ n)) := by
      refine Continuous.if (fun y hy ↦ ?_) (by fun_prop) (by fun_prop)
      have hset : {x : ℝ | x ≤ (k : ℝ) / (3 : ℝ) ^ n} = Iic ((k : ℝ) / (3 : ℝ) ^ n) := rfl
      have hy_eq : y = (k : ℝ) / (3 : ℝ) ^ n := by
        rw [hset, frontier_Iic, mem_singleton_iff] at hy
        exact hy
      rw [hy_eq]
      have hsub1 : (3 : ℝ) ^ n * ((k : ℝ) / (3 : ℝ) ^ n) - ((k - 1 : ℤ) : ℝ) = 1 := by
        push_cast; field_simp [h3n.ne']; ring
      have hsub0 : (3 : ℝ) ^ n * ((k : ℝ) / (3 : ℝ) ^ n) - (k : ℝ) = 0 := by
        field_simp [h3n.ne']; ring
      rw [hsub1, hsub0]
      ring
    exact hcont_if.continuousAt.congr hev.symm

@[simp, grind =]
theorem okamotoApprox_eval_zero (a : ℝ) (n : ℕ) : okamotoApprox a n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [okamotoApprox_succ, ih]

@[simp, grind =]
theorem okamotoApprox_eval_one (a : ℝ) (n : ℕ) : okamotoApprox a n 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := okamotoApprox_succ_of_mem_Icc a n (3 ^ n)
      (by push_cast; rw [div_self (by positivity)])
      (by push_cast; rw [one_le_div (by positivity)]; linarith)
    have hk_eq : ((3 ^ n : ℤ) : ℝ) / (3 : ℝ) ^ n = 1 := by
      push_cast; exact div_self (by positivity)
    have ht_eq : (3 : ℝ) ^ n * 1 - ((3 ^ n : ℤ) : ℝ) = 0 := by
      push_cast; ring
    rw [h, hk_eq, ht_eq, okamotoKernel_zero, zero_mul, add_zero, ih]

/-- Grid-step oscillation bound: on any ternary grid interval `[k / 3 ^ n, (k + 1) / 3 ^ n]`,
`|okamotoApprox a n ((k + 1) / 3 ^ n) - okamotoApprox a n (k / 3 ^ n)| ≤
  okamotoContractionFactor a ^ n`. -/
theorem okamotoApprox_grid_diff_le (a : ℝ) (n : ℕ) (k : ℤ) :
    |okamotoApprox a n (((k + 1 : ℤ) : ℝ) / (3 : ℝ) ^ n) -
        okamotoApprox a n ((k : ℝ) / (3 : ℝ) ^ n)| ≤ okamotoContractionFactor a ^ n := by
  induction n generalizing k with
  | zero => simp [okamotoApprox_zero]
  | succ m ih =>
    have h3m : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
    have h3s : (3 : ℝ) ^ (m + 1) = 3 * (3 : ℝ) ^ m := by ring
    let q : ℤ := k / 3
    have hq_lo0 : (q : ℝ) / (3 : ℝ) ^ m ≤ (k : ℝ) / (3 : ℝ) ^ (m + 1) := by
      rw [div_le_div_iff₀ h3m (by positivity), h3s]
      have hcast : ((3 * q : ℤ) : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr (by omega)
      push_cast at hcast ⊢; nlinarith
    have hq_hi0 : (k : ℝ) / (3 : ℝ) ^ (m + 1) ≤ ((q + 1 : ℤ) : ℝ) / (3 : ℝ) ^ m := by
      rw [div_le_div_iff₀ (by positivity) h3m, h3s]
      have hcast : (k : ℝ) ≤ ((3 * (q + 1) : ℤ) : ℝ) := Int.cast_le.mpr (by omega)
      push_cast at hcast ⊢; nlinarith
    have hq_lo1 : (q : ℝ) / (3 : ℝ) ^ m ≤ ((k + 1 : ℤ) : ℝ) / (3 : ℝ) ^ (m + 1) :=
      hq_lo0.trans (by gcongr; linarith)
    have hq_hi1 : ((k + 1 : ℤ) : ℝ) / (3 : ℝ) ^ (m + 1) ≤ ((q + 1 : ℤ) : ℝ) / (3 : ℝ) ^ m := by
      rw [div_le_div_iff₀ (by positivity) h3m, h3s]
      have hcast : ((k + 1 : ℤ) : ℝ) ≤ ((3 * (q + 1) : ℤ) : ℝ) := Int.cast_le.mpr (by omega)
      push_cast at hcast ⊢; nlinarith
    rw [okamotoApprox_succ_of_mem_Icc a m q hq_lo1 hq_hi1,
      okamotoApprox_succ_of_mem_Icc a m q hq_lo0 hq_hi0]
    set t₀ : ℝ := (3 : ℝ) ^ m * ((k : ℝ) / (3 : ℝ) ^ (m + 1)) - (q : ℝ)
    set t₁ : ℝ := (3 : ℝ) ^ m * (((k + 1 : ℤ) : ℝ) / (3 : ℝ) ^ (m + 1)) - (q : ℝ)
    have ht₀_bounds : 0 ≤ t₀ ∧ t₀ ≤ 1 := by
      refine ⟨?_, ?_⟩
      · have := (div_le_iff₀ h3m).mp hq_lo0; dsimp [t₀]; linarith
      · have := (le_div_iff₀ h3m).mp hq_hi0; dsimp [t₀]; push_cast at this; linarith
    have ht₁_bounds : 0 ≤ t₁ ∧ t₁ ≤ 1 := by
      refine ⟨?_, ?_⟩
      · have := (div_le_iff₀ h3m).mp hq_lo1; dsimp [t₁]; linarith
      · have := (le_div_iff₀ h3m).mp hq_hi1; dsimp [t₁]; push_cast at this ⊢; linarith
    have ht_diff : |t₁ - t₀| = 1 / 3 := by
      have hsub : t₁ - t₀ = 1 / 3 := by
        dsimp [t₁, t₀]; rw [h3s]; push_cast; field_simp [h3m.ne']; ring
      rw [hsub, abs_of_pos (by norm_num)]
    set Δ := okamotoApprox a m (((q + 1 : ℤ) : ℝ) / (3 : ℝ) ^ m) -
      okamotoApprox a m ((q : ℝ) / (3 : ℝ) ^ m)
    have hfactor : (okamotoApprox a m ((q : ℝ) / (3 : ℝ) ^ m) + okamotoKernel a t₁ * Δ) -
        (okamotoApprox a m ((q : ℝ) / (3 : ℝ) ^ m) + okamotoKernel a t₀ * Δ) =
        (okamotoKernel a t₁ - okamotoKernel a t₀) * Δ := by ring
    rw [hfactor, abs_mul, pow_succ']
    calc |okamotoKernel a t₁ - okamotoKernel a t₀| * |Δ|
        ≤ (3 * okamotoContractionFactor a * |t₁ - t₀|) * |Δ| :=
          mul_le_mul_of_nonneg_right
            (lipschitz_okamotoKernel_Icc a ht₀_bounds.1 ht₀_bounds.2 ht₁_bounds.1 ht₁_bounds.2)
            (abs_nonneg Δ)
      _ ≤ (okamotoContractionFactor a * 1) * okamotoContractionFactor a ^ m := by
          rw [ht_diff]
          have h3eq :
              3 * okamotoContractionFactor a * (1 / 3) = okamotoContractionFactor a * 1 := by
            ring
          rw [h3eq]
          exact mul_le_mul_of_nonneg_left (ih q)
            (mul_nonneg (okamotoContractionFactor_nonneg a) zero_le_one)
      _ = okamotoContractionFactor a * okamotoContractionFactor a ^ m := by ring

/-- Pointwise step difference bound:
`|okamotoApprox a (n + 1) x - okamotoApprox a n x| ≤ |a - 1 / 3| * okamotoContractionFactor a ^ n`.
-/
theorem abs_okamotoApprox_succ_sub_le (a : ℝ) (n : ℕ) (x : ℝ) :
    |okamotoApprox a (n + 1) x - okamotoApprox a n x| ≤
      |a - 1 / 3| * okamotoContractionFactor a ^ n := by
  let k : ℤ := ⌊(3 : ℝ) ^ n * x⌋
  have h3n : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have hlo : (k : ℝ) / (3 : ℝ) ^ n ≤ x := by
    rw [div_le_iff₀ h3n]
    have := Int.floor_le ((3 : ℝ) ^ n * x)
    dsimp only [k]; linarith
  have hhi : x ≤ ((k + 1 : ℤ) : ℝ) / (3 : ℝ) ^ n := by
    rw [le_div_iff₀ h3n, mul_comm]; push_cast
    exact (Int.lt_floor_add_one ((3 : ℝ) ^ n * x)).le
  rw [okamotoApprox_succ_of_mem_Icc a n k hlo hhi, okamotoApprox_affine_on_Icc a n k hlo hhi]
  set t : ℝ := (3 : ℝ) ^ n * x - (k : ℝ)
  have ht0 : 0 ≤ t := by have := (div_le_iff₀ h3n).mp hlo; dsimp [t]; linarith
  have ht1 : t ≤ 1 := by have := (le_div_iff₀ h3n).mp hhi; dsimp [t]; push_cast at this; linarith
  set Δ := okamotoApprox a n (((k + 1 : ℤ) : ℝ) / (3 : ℝ) ^ n) -
    okamotoApprox a n ((k : ℝ) / (3 : ℝ) ^ n)
  have hdiff : (okamotoApprox a n ((k : ℝ) / (3 : ℝ) ^ n) + okamotoKernel a t * Δ) -
      (okamotoApprox a n ((k : ℝ) / (3 : ℝ) ^ n) + t * Δ) =
      (okamotoKernel a t - t) * Δ := by ring
  rw [hdiff, abs_mul]
  exact mul_le_mul (abs_okamotoKernel_sub_self_le ht0 ht1) (okamotoApprox_grid_diff_le a n k)
    (abs_nonneg Δ) (abs_nonneg _)

/-- At `a = 1 / 3`, `okamotoApprox (1 / 3) n x = x` for every `n` and `x`. -/
theorem okamotoApprox_one_third (n : ℕ) (x : ℝ) : okamotoApprox (1 / 3) n x = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h0 := abs_okamotoApprox_succ_sub_le (1 / 3) n x
    have hzero : |(1 / 3 : ℝ) - 1 / 3| * okamotoContractionFactor (1 / 3) ^ n = 0 := by
      simp
    rw [hzero, abs_nonpos_iff, sub_eq_zero] at h0
    rw [h0, ih]

/-- Okamoto's function `F_a(x) := lim_{n → ∞} f_n(x)`. -/
noncomputable def okamotoFun (a x : ℝ) : ℝ :=
  limUnder atTop fun n : ℕ ↦ okamotoApprox a n x

/-- Definitional expansion of `okamotoFun`. -/
theorem okamotoFun_def (a x : ℝ) :
    okamotoFun a x = limUnder atTop fun n : ℕ ↦ okamotoApprox a n x :=
  rfl

/-- Uniform convergence of `(okamotoApprox a n)` to `okamotoFun a` on `ℝ` for every `a ∈ (0, 1)`. -/
theorem tendstoUniformly_okamotoApprox {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    TendstoUniformly (okamotoApprox a) (okamotoFun a) atTop := by
  set r := okamotoContractionFactor a
  have hr0 : 0 ≤ r := okamotoContractionFactor_nonneg a
  have hr1 : r < 1 := okamotoContractionFactor_lt_one ha0 ha1
  have hstep : ∀ n : ℕ, ∀ x : ℝ, |okamotoApprox a (n + 1) x - okamotoApprox a n x| ≤ r ^ n := by
    intro n x
    have ha_le : |a - 1 / 3| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact (abs_okamotoApprox_succ_sub_le a n x).trans
      (mul_le_of_le_one_left (pow_nonneg hr0 n) ha_le)
  have hpointwise : ∀ x : ℝ, CauchySeq fun n : ℕ ↦ okamotoApprox a n x := fun x ↦
    cauchySeq_of_le_geometric r (1 : ℝ) hr1 fun n ↦ by
      rw [Real.dist_eq, abs_sub_comm, one_mul]
      exact hstep n x
  have htend :
      ∀ x : ℝ, Tendsto (fun n : ℕ ↦ okamotoApprox a n x) atTop (nhds (okamotoFun a x)) := by
    intro x
    rw [okamotoFun_def, (cauchySeq_tendsto_of_complete (hpointwise x)).choose_spec.limUnder_eq]
    exact (cauchySeq_tendsto_of_complete (hpointwise x)).choose_spec
  have htail : ∀ n : ℕ, ∀ x : ℝ, |okamotoFun a x - okamotoApprox a n x| ≤ r ^ n / (1 - r) := by
    intro n x
    have hshift :
        Tendsto (fun m : ℕ ↦ okamotoApprox a (n + m) x) atTop (nhds (okamotoFun a x)) := by
      simpa [Nat.add_comm] using (tendsto_add_atTop_iff_nat n).mpr (htend x)
    have hdiff_lim : Tendsto (fun m : ℕ ↦ |okamotoApprox a (n + m) x - okamotoApprox a n x|) atTop
        (nhds |okamotoFun a x - okamotoApprox a n x|) :=
      (hshift.sub_const _).abs
    refine le_of_tendsto hdiff_lim (Filter.Eventually.of_forall fun m ↦ ?_)
    have htel : |okamotoApprox a (n + m) x - okamotoApprox a n x| ≤
        ∑ j ∈ Finset.range m, r ^ (n + j) := by
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, show n + (m + 1) = (n + m) + 1 by omega]
        calc |okamotoApprox a (n + m + 1) x - okamotoApprox a n x|
            ≤ |okamotoApprox a (n + m + 1) x - okamotoApprox a (n + m) x| +
                |okamotoApprox a (n + m) x - okamotoApprox a n x| := abs_sub_le _ _ _
          _ ≤ r ^ (n + m) + ∑ j ∈ Finset.range m, r ^ (n + j) := add_le_add (hstep _ x) ihm
          _ = (∑ j ∈ Finset.range m, r ^ (n + j)) + r ^ (n + m) := add_comm _ _
    have hgeom : (∑ j ∈ Finset.range m, r ^ (n + j)) ≤ r ^ n / (1 - r) := by
      have hfactor : (∑ j ∈ Finset.range m, r ^ (n + j)) = r ^ n * ∑ j ∈ Finset.range m, r ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ pow_add r n j
      rw [hfactor, div_eq_mul_one_div]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr0 n)
      exact ((summable_geometric_of_lt_one hr0 hr1).sum_le_tsum (Finset.range m)
        (fun _ _ ↦ pow_nonneg hr0 _)).trans_eq
        (by rw [tsum_geometric_of_lt_one hr0 hr1, one_div])
    exact htel.trans hgeom
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have htend0 : Tendsto (fun n : ℕ ↦ r ^ n / (1 - r)) atTop (nhds 0) := by
    have heq : (fun n : ℕ ↦ r ^ n / (1 - r)) = fun n : ℕ ↦ r ^ n * (1 / (1 - r)) :=
      funext fun n ↦ div_eq_mul_one_div _ _
    rw [heq]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (1 / (1 - r))
  filter_upwards [htend0.eventually (gt_mem_nhds hε)] with n hn x
  rw [Real.dist_eq]
  exact (htail n x).trans_lt hn

/-- Pointwise convergence `okamotoApprox a n x → okamotoFun a x` for `a ∈ (0, 1)`. -/
theorem tendsto_okamotoApprox {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ okamotoApprox a n x) atTop (nhds (okamotoFun a x)) :=
  (tendstoUniformly_okamotoApprox ha0 ha1).tendsto_at x

/-- Continuity of `okamotoFun a` on `ℝ` for every `a ∈ (0, 1)`. -/
theorem continuous_okamotoFun {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Continuous (okamotoFun a) :=
  (tendstoUniformly_okamotoApprox ha0 ha1).continuous
    (Filter.Frequently.of_forall fun n ↦ continuous_okamotoApprox a n)

@[simp, grind =]
theorem okamotoFun_zero {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : okamotoFun a 0 = 0 := by
  have ht := tendsto_okamotoApprox ha0 ha1 0
  simp only [okamotoApprox_eval_zero] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

@[simp, grind =]
theorem okamotoFun_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : okamotoFun a 1 = 1 := by
  have ht := tendsto_okamotoApprox ha0 ha1 1
  simp only [okamotoApprox_eval_one] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

theorem okamotoFun_one_third (x : ℝ) : okamotoFun (1 / 3) x = x := by
  have ht := tendsto_okamotoApprox (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1) x
  simp only [okamotoApprox_one_third] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- For `a ∈ [0, 1]` and `t ∈ [0, 1]`, `okamotoKernel a t ∈ [0, 1]`. -/
theorem okamotoKernel_mem_Icc {a t : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    okamotoKernel a t ∈ Icc (0 : ℝ) 1 := by
  rw [okamotoKernel_def]
  split_ifs with h1 h2
  · refine ⟨by nlinarith, by nlinarith⟩
  · push Not at h1
    refine ⟨by nlinarith, by nlinarith⟩
  · push Not at h2
    refine ⟨by nlinarith, by nlinarith⟩

/-- For `a ∈ (0, 1)` and `x ∈ [0, 1]`, `okamotoFun a x ∈ [0, 1]`. -/
theorem okamotoFun_mem_Icc {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    okamotoFun a x ∈ Icc (0 : ℝ) 1 := by
  have hstep : ∀ n : ℕ, ∀ y ∈ Icc (0 : ℝ) 1, okamotoApprox a n y ∈ Icc (0 : ℝ) 1 := by
    intro n
    induction n with
    | zero => intro y hy; simpa using hy
    | succ m ih =>
      intro y hy
      rcases eq_or_lt_of_le hy.2 with rfl | hy_lt1
      · rw [okamotoApprox_eval_one]
        exact ⟨zero_le_one, le_rfl⟩
      · let k : ℤ := ⌊(3 : ℝ) ^ m * y⌋
        have h3m : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
        have hk_nonneg : 0 ≤ k := Int.floor_nonneg.mpr (mul_nonneg h3m.le hy.1)
        have hk_lt : k < (3 : ℤ) ^ m := Int.floor_lt.mpr (by push_cast; nlinarith)
        have hk1_le : k + 1 ≤ (3 : ℤ) ^ m := by omega
        have hy0_mem : (k : ℝ) / (3 : ℝ) ^ m ∈ Icc (0 : ℝ) 1 := by
          refine ⟨by positivity, ?_⟩
          rw [div_le_one h3m]
          have hcast : (k : ℝ) ≤ (((3 : ℤ) ^ m : ℤ) : ℝ) := Int.cast_le.mpr (by omega)
          simpa only [Int.cast_pow, Int.cast_ofNat] using hcast
        have hy1_mem : ((k + 1 : ℤ) : ℝ) / (3 : ℝ) ^ m ∈ Icc (0 : ℝ) 1 := by
          refine ⟨by positivity, ?_⟩
          rw [div_le_one h3m]
          have hcast : ((k + 1 : ℤ) : ℝ) ≤ (((3 : ℤ) ^ m : ℤ) : ℝ) := Int.cast_le.mpr hk1_le
          simpa only [Int.cast_pow, Int.cast_ofNat] using hcast
        have hlo : (k : ℝ) / (3 : ℝ) ^ m ≤ y := by
          rw [div_le_iff₀ h3m]
          have := Int.floor_le ((3 : ℝ) ^ m * y)
          dsimp only [k]; linarith
        have hhi : y ≤ ((k + 1 : ℤ) : ℝ) / (3 : ℝ) ^ m := by
          rw [le_div_iff₀ h3m, mul_comm]; push_cast
          exact (Int.lt_floor_add_one ((3 : ℝ) ^ m * y)).le
        rw [okamotoApprox_succ_of_mem_Icc a m k hlo hhi]
        set y₀ := okamotoApprox a m ((k : ℝ) / (3 : ℝ) ^ m)
        set y₁ := okamotoApprox a m (((k + 1 : ℤ) : ℝ) / (3 : ℝ) ^ m)
        set t : ℝ := (3 : ℝ) ^ m * y - (k : ℝ)
        have ht0 : 0 ≤ t := by have := (div_le_iff₀ h3m).mp hlo; dsimp [t]; linarith
        have ht1 : t ≤ 1 := by
          have := (le_div_iff₀ h3m).mp hhi; dsimp [t]; push_cast at this; linarith
        have hκ := okamotoKernel_mem_Icc ha0.le ha1.le ht0 ht1
        have hy₀ := ih _ hy0_mem
        have hy₁ := ih _ hy1_mem
        refine ⟨by nlinarith [hy₀.1, hy₁.1, hκ.1, hκ.2], by nlinarith [hy₀.2, hy₁.2, hκ.1, hκ.2]⟩
  exact isClosed_Icc.mem_of_tendsto (tendsto_okamotoApprox ha0 ha1 x)
    (Filter.Eventually.of_forall fun n ↦ hstep n x hx)

/-- Surjectivity of `okamotoFun a` onto `[0, 1]` for every `a ∈ (0, 1)`. -/
theorem surjOn_okamotoFun_Icc {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    SurjOn (okamotoFun a) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
  have hiv := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    (continuous_okamotoFun ha0 ha1).continuousOn
  rw [okamotoFun_zero ha0 ha1, okamotoFun_one ha0 ha1] at hiv
  exact hiv

/-- Subinterval self-similarity of `okamotoApprox a (n + 1)` on `[0, 1/3]`, `[1/3, 2/3]`, and
`[2/3, 1]`. -/
theorem okamotoApprox_succ_subinterval (a : ℝ) (n : ℕ) (x : ℝ) :
    (x ∈ Icc (0 : ℝ) (1 / 3) → okamotoApprox a (n + 1) x = a * okamotoApprox a n (3 * x)) ∧
    (x ∈ Icc (1 / 3 : ℝ) (2 / 3) →
      okamotoApprox a (n + 1) x = (1 - 2 * a) * okamotoApprox a n (3 * x - 1) + a) ∧
    (x ∈ Icc (2 / 3 : ℝ) 1 →
      okamotoApprox a (n + 1) x = a * okamotoApprox a n (3 * x - 2) + (1 - a)) := by
  induction n generalizing x with
  | zero =>
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have h01 : ((0 : ℤ) : ℝ) / (3 : ℝ) ^ 0 ≤ x ∧ x ≤ ((0 + 1 : ℤ) : ℝ) / (3 : ℝ) ^ 0 := by
        push_cast
        simp only [pow_zero, div_one, ne_eq, one_ne_zero, not_false_eq_true, div_self]
        exact ⟨hx.1, by linarith [hx.2]⟩
      rw [okamotoApprox_succ_of_mem_Icc a 0 0 h01.1 h01.2]
      simp [okamotoKernel_eq_left hx.2]
      ring
    · have h01 : ((0 : ℤ) : ℝ) / (3 : ℝ) ^ 0 ≤ x ∧ x ≤ ((0 + 1 : ℤ) : ℝ) / (3 : ℝ) ^ 0 := by
        push_cast
        simp only [pow_zero, div_one, ne_eq, one_ne_zero, not_false_eq_true, div_self]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [okamotoApprox_succ_of_mem_Icc a 0 0 h01.1 h01.2]
      simp [okamotoKernel_eq_mid hx.1 hx.2]
      ring
    · have h01 : ((0 : ℤ) : ℝ) / (3 : ℝ) ^ 0 ≤ x ∧ x ≤ ((0 + 1 : ℤ) : ℝ) / (3 : ℝ) ^ 0 := by
        push_cast
        simp only [pow_zero, div_one, ne_eq, one_ne_zero, not_false_eq_true, div_self]
        exact ⟨by linarith [hx.1], hx.2⟩
      rw [okamotoApprox_succ_of_mem_Icc a 0 0 h01.1 h01.2]
      simp [okamotoKernel_eq_right hx.1]
      ring
  | succ m ih =>
    have h3m : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
    have h3s : (3 : ℝ) ^ (m + 1) = 3 * (3 : ℝ) ^ m := by ring
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_⟩
    · -- Branch 1: x ∈ [0, 1 / 3]
      obtain ⟨k, hk0, hk1, hlo, hhi⟩ :
          ∃ k : ℤ, 0 ≤ k ∧ k + 1 ≤ (3 : ℤ) ^ m ∧
            (k : ℝ) / (3 : ℝ) ^ (m + 1) ≤ x ∧ x ≤ ((k + 1 : ℤ) : ℝ) / (3 : ℝ) ^ (m + 1) := by
        rcases eq_or_lt_of_le hx.2 with rfl | hxlt
        · have hm1 : (1 : ℤ) ≤ (3 : ℤ) ^ m := one_le_pow₀ (by norm_num)
          refine ⟨(3 : ℤ) ^ m - 1, by omega, by omega, ?_, ?_⟩
          · rw [div_le_div_iff₀ (by positivity) (by norm_num), h3s]
            have hcast : (((3 : ℤ) ^ m - 1 : ℤ) : ℝ) ≤ (((3 : ℤ) ^ m : ℤ) : ℝ) :=
              Int.cast_le.mpr (by omega)
            simp only [Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_one] at hcast ⊢
            nlinarith
          · rw [div_le_div_iff₀ (by positivity) (by norm_num), h3s]
            push_cast; ring_nf; linarith
        · let k : ℤ := ⌊(3 : ℝ) ^ (m + 1) * x⌋
          refine ⟨k, Int.floor_nonneg.mpr (mul_nonneg (by positivity) hx.1), ?_, ?_, ?_⟩
          · have hlt : k < (3 : ℤ) ^ m := Int.floor_lt.mpr (by rw [h3s]; push_cast; nlinarith)
            omega
          · rw [div_le_iff₀ (by positivity)]
            have := Int.floor_le ((3 : ℝ) ^ (m + 1) * x)
            dsimp only [k]; linarith
          · rw [le_div_iff₀ (by positivity), mul_comm]; push_cast
            exact (Int.lt_floor_add_one ((3 : ℝ) ^ (m + 1) * x)).le
      have hlo3 : (k : ℝ) / (3 : ℝ) ^ m ≤ 3 * x := by
        rw [div_le_iff₀ h3m]; have := (div_le_iff₀ (by positivity)).mp hlo
        rw [h3s] at this; linarith
      have hhi3 : 3 * x ≤ ((k + 1 : ℤ) : ℝ) / (3 : ℝ) ^ m := by
        rw [le_div_iff₀ h3m]; have := (le_div_iff₀ (by positivity)).mp hhi; rw [h3s] at this
        push_cast at this ⊢; linarith
      rw [okamotoApprox_succ_of_mem_Icc a (m + 1) k hlo hhi,
        okamotoApprox_succ_of_mem_Icc a m k hlo3 hhi3]
      have hep0 : (k : ℝ) / (3 : ℝ) ^ (m + 1) ∈ Icc (0 : ℝ) (1 / 3) := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_div_iff₀ (by positivity) (by norm_num), h3s]
        have hcast : (k : ℝ) ≤ (((3 : ℤ) ^ m : ℤ) : ℝ) := Int.cast_le.mpr (by omega)
        simp only [Int.cast_pow, Int.cast_ofNat] at hcast
        nlinarith
      have hep1 : ((k + 1 : ℤ) : ℝ) / (3 : ℝ) ^ (m + 1) ∈ Icc (0 : ℝ) (1 / 3) := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_div_iff₀ (by positivity) (by norm_num), h3s]
        have hcast : ((k + 1 : ℤ) : ℝ) ≤ (((3 : ℤ) ^ m : ℤ) : ℝ) := Int.cast_le.mpr hk1
        simp only [Int.cast_pow, Int.cast_ofNat] at hcast
        nlinarith
      rw [(ih _).1 hep0, (ih _).1 hep1]
      have harg0 : 3 * ((k : ℝ) / (3 : ℝ) ^ (m + 1)) = (k : ℝ) / (3 : ℝ) ^ m := by
        rw [h3s]; field_simp [h3m.ne']
      have harg1 :
          3 * (((k + 1 : ℤ) : ℝ) / (3 : ℝ) ^ (m + 1)) = ((k + 1 : ℤ) : ℝ) / (3 : ℝ) ^ m := by
        rw [h3s]; push_cast; field_simp [h3m.ne']
      have ht : (3 : ℝ) ^ (m + 1) * x - (k : ℝ) = (3 : ℝ) ^ m * (3 * x) - (k : ℝ) := by
        rw [h3s]; ring
      rw [harg0, harg1, ht]
      ring
    · -- Branch 2: x ∈ [1 / 3, 2 / 3]
      obtain ⟨k, hk0, hk1, hlo, hhi⟩ :
          ∃ k : ℤ, (3 : ℤ) ^ m ≤ k ∧ k + 1 ≤ 2 * (3 : ℤ) ^ m ∧
            (k : ℝ) / (3 : ℝ) ^ (m + 1) ≤ x ∧ x ≤ ((k + 1 : ℤ) : ℝ) / (3 : ℝ) ^ (m + 1) := by
        rcases eq_or_lt_of_le hx.2 with rfl | hxlt
        · have hm1 : (1 : ℤ) ≤ (3 : ℤ) ^ m := one_le_pow₀ (by norm_num)
          refine ⟨2 * (3 : ℤ) ^ m - 1, by omega, by omega, ?_, ?_⟩
          · rw [div_le_div_iff₀ (by positivity) (by norm_num), h3s]
            have hcast : ((2 * (3 : ℤ) ^ m - 1 : ℤ) : ℝ) ≤ ((2 * (3 : ℤ) ^ m : ℤ) : ℝ) :=
              Int.cast_le.mpr (by omega)
            push_cast at hcast ⊢; nlinarith
          · rw [div_le_div_iff₀ (by positivity) (by norm_num), h3s]
            push_cast; ring_nf; linarith
        · let k : ℤ := ⌊(3 : ℝ) ^ (m + 1) * x⌋
          refine ⟨k, ?_, ?_, ?_, ?_⟩
          · exact Int.le_floor.mpr (by rw [h3s]; push_cast; nlinarith [hx.1])
          · have hlt : k < 2 * (3 : ℤ) ^ m :=
              Int.floor_lt.mpr (by rw [h3s]; push_cast; nlinarith)
            omega
          · rw [div_le_iff₀ (by positivity)]
            have := Int.floor_le ((3 : ℝ) ^ (m + 1) * x)
            dsimp only [k]; linarith
          · rw [le_div_iff₀ (by positivity), mul_comm]; push_cast
            exact (Int.lt_floor_add_one ((3 : ℝ) ^ (m + 1) * x)).le
      have hlo3 : ((k - (3 : ℤ) ^ m : ℤ) : ℝ) / (3 : ℝ) ^ m ≤ 3 * x - 1 := by
        rw [div_le_iff₀ h3m]; have := (div_le_iff₀ (by positivity)).mp hlo; rw [h3s] at this
        push_cast; linarith
      have hhi3 : 3 * x - 1 ≤ (((k - (3 : ℤ) ^ m) + 1 : ℤ) : ℝ) / (3 : ℝ) ^ m := by
        rw [le_div_iff₀ h3m]; have := (le_div_iff₀ (by positivity)).mp hhi; rw [h3s] at this
        push_cast at this ⊢; linarith
      rw [okamotoApprox_succ_of_mem_Icc a (m + 1) k hlo hhi,
        okamotoApprox_succ_of_mem_Icc a m (k - (3 : ℤ) ^ m) hlo3 hhi3]
      have hep0 : (k : ℝ) / (3 : ℝ) ^ (m + 1) ∈ Icc (1 / 3 : ℝ) (2 / 3) := by
        refine ⟨?_, ?_⟩
        · rw [div_le_div_iff₀ (by norm_num) (by positivity), h3s]
          have hcast : (((3 : ℤ) ^ m : ℤ) : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr hk0
          simp only [Int.cast_pow, Int.cast_ofNat] at hcast
          nlinarith
        · rw [div_le_div_iff₀ (by positivity) (by norm_num), h3s]
          have hcast : (k : ℝ) ≤ ((2 * (3 : ℤ) ^ m : ℤ) : ℝ) := Int.cast_le.mpr (by omega)
          push_cast at hcast ⊢; nlinarith
      have hep1 : ((k + 1 : ℤ) : ℝ) / (3 : ℝ) ^ (m + 1) ∈ Icc (1 / 3 : ℝ) (2 / 3) := by
        refine ⟨?_, ?_⟩
        · rw [div_le_div_iff₀ (by norm_num) (by positivity), h3s]
          have hcast : (((3 : ℤ) ^ m : ℤ) : ℝ) ≤ ((k + 1 : ℤ) : ℝ) := Int.cast_le.mpr (by omega)
          simp only [Int.cast_pow, Int.cast_ofNat] at hcast
          nlinarith
        · rw [div_le_div_iff₀ (by positivity) (by norm_num), h3s]
          have hcast : ((k + 1 : ℤ) : ℝ) ≤ ((2 * (3 : ℤ) ^ m : ℤ) : ℝ) := Int.cast_le.mpr hk1
          push_cast at hcast ⊢; nlinarith
      rw [(ih _).2.1 hep0, (ih _).2.1 hep1]
      have harg0 : 3 * ((k : ℝ) / (3 : ℝ) ^ (m + 1)) - 1 =
          ((k - (3 : ℤ) ^ m : ℤ) : ℝ) / (3 : ℝ) ^ m := by
        rw [h3s]; push_cast; field_simp [h3m.ne']
      have harg1 : 3 * (((k + 1 : ℤ) : ℝ) / (3 : ℝ) ^ (m + 1)) - 1 =
          (((k - (3 : ℤ) ^ m) + 1 : ℤ) : ℝ) / (3 : ℝ) ^ m := by
        rw [h3s]; push_cast; field_simp [h3m.ne']; ring
      have ht : (3 : ℝ) ^ (m + 1) * x - (k : ℝ) =
          (3 : ℝ) ^ m * (3 * x - 1) - ((k - (3 : ℤ) ^ m : ℤ) : ℝ) := by
        rw [h3s]; push_cast; ring
      rw [harg0, harg1, ht]
      ring
    · -- Branch 3: x ∈ [2 / 3, 1]
      obtain ⟨k, hk0, hk1, hlo, hhi⟩ :
          ∃ k : ℤ, 2 * (3 : ℤ) ^ m ≤ k ∧ k + 1 ≤ 3 * (3 : ℤ) ^ m ∧
            (k : ℝ) / (3 : ℝ) ^ (m + 1) ≤ x ∧ x ≤ ((k + 1 : ℤ) : ℝ) / (3 : ℝ) ^ (m + 1) := by
        rcases eq_or_lt_of_le hx.2 with rfl | hxlt
        · have hm1 : (1 : ℤ) ≤ (3 : ℤ) ^ m := one_le_pow₀ (by norm_num)
          refine ⟨3 * (3 : ℤ) ^ m - 1, by omega, by omega, ?_, ?_⟩
          · rw [div_le_one (by positivity), h3s]
            have hcast : ((3 * (3 : ℤ) ^ m - 1 : ℤ) : ℝ) ≤ ((3 * (3 : ℤ) ^ m : ℤ) : ℝ) :=
              Int.cast_le.mpr (by omega)
            push_cast at hcast ⊢; nlinarith
          · rw [le_div_iff₀ (by positivity), h3s]
            push_cast; ring_nf; linarith
        · let k : ℤ := ⌊(3 : ℝ) ^ (m + 1) * x⌋
          refine ⟨k, ?_, ?_, ?_, ?_⟩
          · exact Int.le_floor.mpr (by rw [h3s]; push_cast; nlinarith [hx.1])
          · have hlt : k < 3 * (3 : ℤ) ^ m := Int.floor_lt.mpr (by rw [h3s]; push_cast; nlinarith)
            omega
          · rw [div_le_iff₀ (by positivity)]
            have := Int.floor_le ((3 : ℝ) ^ (m + 1) * x)
            dsimp only [k]; linarith
          · rw [le_div_iff₀ (by positivity), mul_comm]; push_cast
            exact (Int.lt_floor_add_one ((3 : ℝ) ^ (m + 1) * x)).le
      have hlo3 : ((k - 2 * (3 : ℤ) ^ m : ℤ) : ℝ) / (3 : ℝ) ^ m ≤ 3 * x - 2 := by
        rw [div_le_iff₀ h3m]; have := (div_le_iff₀ (by positivity)).mp hlo; rw [h3s] at this
        push_cast; linarith
      have hhi3 : 3 * x - 2 ≤ (((k - 2 * (3 : ℤ) ^ m) + 1 : ℤ) : ℝ) / (3 : ℝ) ^ m := by
        rw [le_div_iff₀ h3m]; have := (le_div_iff₀ (by positivity)).mp hhi; rw [h3s] at this
        push_cast at this ⊢; linarith
      rw [okamotoApprox_succ_of_mem_Icc a (m + 1) k hlo hhi,
        okamotoApprox_succ_of_mem_Icc a m (k - 2 * (3 : ℤ) ^ m) hlo3 hhi3]
      have hep0 : (k : ℝ) / (3 : ℝ) ^ (m + 1) ∈ Icc (2 / 3 : ℝ) 1 := by
        refine ⟨?_, ?_⟩
        · rw [div_le_div_iff₀ (by norm_num) (by positivity), h3s]
          have hcast : ((2 * (3 : ℤ) ^ m : ℤ) : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr hk0
          push_cast at hcast ⊢; nlinarith
        · rw [div_le_one (by positivity), h3s]
          have hcast : (k : ℝ) ≤ ((3 * (3 : ℤ) ^ m : ℤ) : ℝ) := Int.cast_le.mpr (by omega)
          push_cast at hcast ⊢; nlinarith
      have hep1 : ((k + 1 : ℤ) : ℝ) / (3 : ℝ) ^ (m + 1) ∈ Icc (2 / 3 : ℝ) 1 := by
        refine ⟨?_, ?_⟩
        · rw [div_le_div_iff₀ (by norm_num) (by positivity), h3s]
          have hcast : ((2 * (3 : ℤ) ^ m : ℤ) : ℝ) ≤ ((k + 1 : ℤ) : ℝ) := Int.cast_le.mpr (by omega)
          push_cast at hcast ⊢; nlinarith
        · rw [div_le_one (by positivity), h3s]
          have hcast : ((k + 1 : ℤ) : ℝ) ≤ ((3 * (3 : ℤ) ^ m : ℤ) : ℝ) := Int.cast_le.mpr hk1
          push_cast at hcast ⊢; nlinarith
      rw [(ih _).2.2 hep0, (ih _).2.2 hep1]
      have harg0 : 3 * ((k : ℝ) / (3 : ℝ) ^ (m + 1)) - 2 =
          ((k - 2 * (3 : ℤ) ^ m : ℤ) : ℝ) / (3 : ℝ) ^ m := by
        rw [h3s]; push_cast; field_simp [h3m.ne']
      have harg1 : 3 * (((k + 1 : ℤ) : ℝ) / (3 : ℝ) ^ (m + 1)) - 2 =
          (((k - 2 * (3 : ℤ) ^ m) + 1 : ℤ) : ℝ) / (3 : ℝ) ^ m := by
        rw [h3s]; push_cast; field_simp [h3m.ne']; ring
      have ht : (3 : ℝ) ^ (m + 1) * x - (k : ℝ) =
          (3 : ℝ) ^ m * (3 * x - 2) - ((k - 2 * (3 : ℤ) ^ m : ℤ) : ℝ) := by
        rw [h3s]; push_cast; ring
      rw [harg0, harg1, ht]
      ring

/-- Okamoto's functional equation `\eqref{FE:F_a}` for `a ∈ (0, 1)` on `[0, 1]`. -/
theorem okamotoFun_functional_eq {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    okamotoFun a x =
      if x ≤ 1 / 3 then a * okamotoFun a (3 * x)
      else if x ≤ 2 / 3 then (1 - 2 * a) * okamotoFun a (3 * x - 1) + a
      else a * okamotoFun a (3 * x - 2) + (1 - a) := by
  split_ifs with h1 h2
  · have hlim1 : Tendsto (fun n : ℕ ↦ okamotoApprox a (n + 1) x) atTop (nhds (okamotoFun a x)) :=
      (tendsto_add_atTop_iff_nat 1).mpr (tendsto_okamotoApprox ha0 ha1 x)
    have hlim2 : Tendsto (fun n : ℕ ↦ a * okamotoApprox a n (3 * x)) atTop
        (nhds (a * okamotoFun a (3 * x))) :=
      tendsto_const_nhds.mul (tendsto_okamotoApprox ha0 ha1 (3 * x))
    have heq : (fun n : ℕ ↦ okamotoApprox a (n + 1) x) =
        fun n : ℕ ↦ a * okamotoApprox a n (3 * x) :=
      funext fun n ↦ (okamotoApprox_succ_subinterval a n x).1 ⟨hx.1, h1⟩
    rw [heq] at hlim1
    exact tendsto_nhds_unique hlim1 hlim2
  · push Not at h1
    have hlim1 : Tendsto (fun n : ℕ ↦ okamotoApprox a (n + 1) x) atTop (nhds (okamotoFun a x)) :=
      (tendsto_add_atTop_iff_nat 1).mpr (tendsto_okamotoApprox ha0 ha1 x)
    have hlim2 : Tendsto (fun n : ℕ ↦ (1 - 2 * a) * okamotoApprox a n (3 * x - 1) + a) atTop
        (nhds ((1 - 2 * a) * okamotoFun a (3 * x - 1) + a)) :=
      (tendsto_const_nhds.mul (tendsto_okamotoApprox ha0 ha1 (3 * x - 1))).add tendsto_const_nhds
    have heq : (fun n : ℕ ↦ okamotoApprox a (n + 1) x) =
        fun n : ℕ ↦ (1 - 2 * a) * okamotoApprox a n (3 * x - 1) + a :=
      funext fun n ↦ (okamotoApprox_succ_subinterval a n x).2.1 ⟨h1.le, h2⟩
    rw [heq] at hlim1
    exact tendsto_nhds_unique hlim1 hlim2
  · push Not at h2
    have hlim1 : Tendsto (fun n : ℕ ↦ okamotoApprox a (n + 1) x) atTop (nhds (okamotoFun a x)) :=
      (tendsto_add_atTop_iff_nat 1).mpr (tendsto_okamotoApprox ha0 ha1 x)
    have hlim2 : Tendsto (fun n : ℕ ↦ a * okamotoApprox a n (3 * x - 2) + (1 - a)) atTop
        (nhds (a * okamotoFun a (3 * x - 2) + (1 - a))) :=
      (tendsto_const_nhds.mul (tendsto_okamotoApprox ha0 ha1 (3 * x - 2))).add tendsto_const_nhds
    have heq : (fun n : ℕ ↦ okamotoApprox a (n + 1) x) =
        fun n : ℕ ↦ a * okamotoApprox a n (3 * x - 2) + (1 - a) :=
      funext fun n ↦ (okamotoApprox_succ_subinterval a n x).2.2 ⟨h2.le, hx.2⟩
    rw [heq] at hlim1
    exact tendsto_nhds_unique hlim1 hlim2

/-- The three subinterval equations of Okamoto's functional equation `\eqref{FE:F_a}`. -/
theorem okamotoFun_functional_eq_branches {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (∀ x ∈ Icc (0 : ℝ) (1 / 3), okamotoFun a x = a * okamotoFun a (3 * x)) ∧
    (∀ x ∈ Icc (1 / 3 : ℝ) (2 / 3),
      okamotoFun a x = (1 - 2 * a) * okamotoFun a (3 * x - 1) + a) ∧
    (∀ x ∈ Icc (2 / 3 : ℝ) 1,
      okamotoFun a x = a * okamotoFun a (3 * x - 2) + (1 - a)) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [okamotoFun_functional_eq ha0 ha1 ⟨hx.1, hx.2.trans (by norm_num)⟩]
    split_ifs with h1 h2
    · rfl
    · linarith [hx.2]
    · linarith [hx.2]
  · rw [okamotoFun_functional_eq ha0 ha1 ⟨(by norm_num : (0 : ℝ) ≤ 1 / 3).trans hx.1,
      hx.2.trans (by norm_num)⟩]
    split_ifs with h1 h2
    · have hx13 : x = 1 / 3 := le_antisymm h1 hx.1
      subst hx13
      norm_num [okamotoFun_one ha0 ha1, okamotoFun_zero ha0 ha1]
    · rfl
    · linarith [hx.2]
  · rw [okamotoFun_functional_eq ha0 ha1 ⟨(by norm_num : (0 : ℝ) ≤ 2 / 3).trans hx.1, hx.2⟩]
    split_ifs with h1 h2
    · linarith [hx.1]
    · have hx23 : x = 2 / 3 := le_antisymm h2 hx.1
      subst hx23
      norm_num [okamotoFun_one ha0 ha1, okamotoFun_zero ha0 ha1]
      ring
    · rfl

end OkamotoConstruction

end Papers.arxiv_2110_11555
