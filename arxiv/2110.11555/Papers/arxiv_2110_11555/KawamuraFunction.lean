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

public import Papers.arxiv_2110_11555.KobayashiSeries

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Kawamura's Function, Functional Equation, Oddness, and Nowhere Differentiability

This module formalizes the second half of Section 2 of Dalaklis, Kawamura, Mathis, and Paizanis
(`arXiv:2110.11555v2`), establishing:

1. **Sawtooth generator $\Phi(x)$ and Kawamura's function $K(x)$**: the $1$-periodic sawtooth
   function `phiSawtooth` ($\Phi(x) = 3x$ on $[0, 1/3]$, $3(1 - 2x)$ on $[1/3, 2/3]$,
   $3(x - 1)$ on $[2/3, 1]$, extended by $\Phi(x + 1) = \Phi(x)$) and the series
   `kawamuraFun` $K(x) = \sum_{n=0}^\infty 3^{-n} \Phi(3^n x)$.
2. **Functional equation and equality with $\partial_a F_a(x)|_{a=1/3}$**: proof that
   `kawamuraFun` satisfies `\eqref{FE:K}` on $[0, 1]$ and equals the parameter derivative
   $\partial_a F_a(x)|_{a=1/3}$ (`hasDerivAt_okamotoFun_kawamuraFun`,
   `kawamuraFun_eq_kobayashiDerivSeries`).
3. **Yamaguti–Hata fixed-point theorem (``)**: existence and uniqueness
   of bounded solutions to $F(x) - t F(\psi(x)) = g(x)$ on $[0, 1]$ for $|t| < 1$
   (`yamaguti_hata_unique_bounded_solution`), together with a counterexample at $t = 1$
   (`not_yamaguti_hata_at_one`).
4. **Symmetry and nowhere differentiability**: $1$-periodicity (`kawamuraFun_add_one`), oddness
   (`kawamuraFun_one_sub`, `kawamuraFun_neg`, Proposition 2.2), continuity
   (`continuous_kawamuraFun`), and Billingsley-type nowhere finite differentiability
   (`not_differentiableAt_kawamuraFun`, Theorem 2.4).

## Main declarations

* `phiSawtooth`, `kawamuraFun`, `kawamuraFun_functional_eq`,
  `kawamuraFun_functional_eq_branches`.
* `hasDerivAt_okamotoFun_kawamuraFun`, `kawamuraFun_eq_kobayashiDerivSeries`.
* `yamagutiHataSeries`, `yamaguti_hata_unique_bounded_solution`, `not_yamaguti_hata_at_one`.
* `kawamuraFun_one_sub`, `kawamuraFun_neg`, `continuous_kawamuraFun`,
  `not_differentiableAt_kawamuraFun`.

## Source correspondence

* `Draft-Okamoto-partial_derivative.tex` (`arXiv:2110.11555v2`):
  * `` & `` — `phiSawtooth`, `kawamuraFun`,
    `kawamuraFun_functional_eq`, `hasDerivAt_okamotoFun_kawamuraFun`
  * `` — `yamagutiHataSeries`, `yamaguti_hata_unique_bounded_solution`
  * `` — `kawamuraFun_one_sub`, `kawamuraFun_neg`
  * `` — `continuous_kawamuraFun`,
    `not_differentiableAt_kawamuraFun`

## Formalization Notes

* Theorem 2.1 (``, line 305 of `Draft-Okamoto-partial_derivative.tex`)
  omits the contraction condition $|t| < 1$ when asserting existence and uniqueness of a bounded
  solution to $F(t, x) - t F(t, \psi(x)) = g(x)$; `yamaguti_hata_unique_bounded_solution` states the
  theorem with `(ht : |t| < 1)`, and `not_yamaguti_hata_at_one` exhibits a counterexample at
  $t = 1$.
-/

@[expose] public section

open Filter Function Set Topology
open scoped BigOperators

namespace Papers.arxiv_2110_11555

/-! ### 1. Sawtooth Generator `Φ` and Kawamura's Function `K` -/

section SawtoothAndKawamura

/-- Auxiliary evaluation of the sawtooth generator `Φ` on `[0, 1]`. -/
noncomputable def phiSawtoothUnit (t : ℝ) : ℝ :=
  if t ≤ 1 / 3 then 3 * t
  else if t ≤ 2 / 3 then 3 * (1 - 2 * t)
  else 3 * (t - 1)

/-- The `1`-periodic sawtooth function `Φ(x)` defined on `[0, 1]` by
`Φ(x) = 3x` on `[0, 1/3]`, `3(1 - 2x)` on `[1/3, 2/3]`, `3(x - 1)` on `[2/3, 1]`,
and extended periodically to `ℝ` via `Int.fract x`. -/
noncomputable def phiSawtooth (x : ℝ) : ℝ :=
  phiSawtoothUnit (Int.fract x)

theorem phiSawtooth_def (x : ℝ) : phiSawtooth x = phiSawtoothUnit (Int.fract x) :=
  rfl

@[simp, grind =]
theorem phiSawtooth_add_one (x : ℝ) : phiSawtooth (x + 1) = phiSawtooth x := by
  simp [phiSawtooth_def, Int.fract_add_one]

@[simp]
theorem phiSawtooth_add_intCast (x : ℝ) (k : ℤ) : phiSawtooth (x + (k : ℝ)) = phiSawtooth x := by
  simp [phiSawtooth_def, Int.fract_add_intCast]

@[simp]
theorem phiSawtooth_add_natCast (x : ℝ) (m : ℕ) : phiSawtooth (x + (m : ℝ)) = phiSawtooth x := by
  simpa using phiSawtooth_add_intCast x (m : ℤ)

@[simp, grind =]
theorem phiSawtooth_zero : phiSawtooth 0 = 0 := by
  simp [phiSawtooth_def, phiSawtoothUnit]

@[simp, grind =]
theorem phiSawtooth_one : phiSawtooth 1 = 0 := by
  simpa using phiSawtooth_add_one 0

theorem phiSawtooth_one_third : phiSawtooth (1 / 3) = 1 := by
  have hf : Int.fract (1 / 3 : ℝ) = 1 / 3 := Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
  rw [phiSawtooth_def, hf, phiSawtoothUnit]
  split_ifs <;> linarith

@[simp, grind =]
theorem phiSawtooth_two_thirds : phiSawtooth (2 / 3) = -1 := by
  have hf : Int.fract (2 / 3 : ℝ) = 2 / 3 := Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
  rw [phiSawtooth_def, hf, phiSawtoothUnit]
  split_ifs <;> linarith

theorem phiSawtooth_eq_left {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 3) :
    phiSawtooth x = 3 * x := by
  have hf : Int.fract x = x := Int.fract_eq_self.mpr ⟨hx0, hx1.trans_lt (by norm_num)⟩
  rw [phiSawtooth_def, hf, phiSawtoothUnit]
  split_ifs <;> linarith

theorem phiSawtooth_eq_mid {x : ℝ} (hx0 : 1 / 3 ≤ x) (hx1 : x ≤ 2 / 3) :
    phiSawtooth x = 3 * (1 - 2 * x) := by
  have hf : Int.fract x = x :=
    Int.fract_eq_self.mpr ⟨(by norm_num : (0 : ℝ) ≤ 1 / 3).trans hx0, hx1.trans_lt (by norm_num)⟩
  rw [phiSawtooth_def, hf, phiSawtoothUnit]
  split_ifs <;> linarith

theorem phiSawtooth_eq_right {x : ℝ} (hx0 : 2 / 3 ≤ x) (hx1 : x ≤ 1) :
    phiSawtooth x = 3 * (x - 1) := by
  rcases eq_or_lt_of_le hx1 with rfl | hlt
  · simp
  · have hf : Int.fract x = x :=
      Int.fract_eq_self.mpr ⟨(by norm_num : (0 : ℝ) ≤ 2 / 3).trans hx0, hlt⟩
    rw [phiSawtooth_def, hf, phiSawtoothUnit]
    split_ifs <;> linarith

/-- Global uniform bound `|Φ(x)| ≤ 1` for all `x : ℝ`. -/
theorem abs_phiSawtooth_le_one (x : ℝ) : |phiSawtooth x| ≤ 1 := by
  have h0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have h1 : Int.fract x < 1 := Int.fract_lt_one x
  rw [phiSawtooth_def, phiSawtoothUnit]
  split_ifs with h13 h23
  · rw [abs_of_nonneg (by linarith)]; linarith
  · push Not at h13
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · push Not at h23
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Reflection antisymmetry `Φ(1 - x) = -Φ(x)` on `ℝ`. -/
theorem phiSawtooth_one_sub (x : ℝ) : phiSawtooth (1 - x) = -phiSawtooth x := by
  set t : ℝ := Int.fract x
  have ht0 : 0 ≤ t := Int.fract_nonneg x
  have ht1 : t < 1 := Int.fract_lt_one x
  have hx_eq : x = (⌊x⌋ : ℝ) + t := (Int.floor_add_fract x).symm
  have h1x : 1 - x = (1 - t) + ((-⌊x⌋ : ℤ) : ℝ) := by
    conv_lhs => rw [hx_eq]
    push_cast; ring
  rw [h1x, phiSawtooth_add_intCast]
  have ht_eq : phiSawtooth x = phiSawtooth t := by
    rw [phiSawtooth_def, phiSawtooth_def, Int.fract_fract]
  rw [ht_eq]
  rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
  · rw [← ht_zero]; simp
  · by_cases h13 : t ≤ 1 / 3
    · rw [phiSawtooth_eq_left ht0 h13, phiSawtooth_eq_right (by linarith) (by linarith)]
      ring
    · push Not at h13
      by_cases h23 : t ≤ 2 / 3
      · rw [phiSawtooth_eq_mid h13.le h23, phiSawtooth_eq_mid (by linarith) (by linarith)]
        ring
      · push Not at h23
        rw [phiSawtooth_eq_right h23.le ht1.le, phiSawtooth_eq_left (by linarith) (by linarith)]
        ring

/-- Oddness `Φ(-x) = -Φ(x)` on `ℝ`. -/
theorem phiSawtooth_neg (x : ℝ) : phiSawtooth (-x) = -phiSawtooth x := by
  have h : -x + 1 = 1 - x := by ring
  rw [← phiSawtooth_add_one (-x), h, phiSawtooth_one_sub]

/-- Continuity of `phiSawtooth` on `ℝ`. -/
theorem continuous_phiSawtooth : Continuous phiSawtooth := by
  have hunit_cont : Continuous phiSawtoothUnit := by
    unfold phiSawtoothUnit
    refine Continuous.if (fun t ht ↦ ?_) (by fun_prop)
      (Continuous.if (fun t ht ↦ ?_) (by fun_prop) (by fun_prop))
    · have ht_eq : t = 1 / 3 := by
        rw [Set.Iic_def, frontier_Iic, mem_singleton_iff] at ht
        exact ht
      rw [ht_eq]; norm_num
    · have ht_eq : t = 2 / 3 := by
        rw [Set.Iic_def, frontier_Iic, mem_singleton_iff] at ht
        exact ht
      rw [ht_eq]; norm_num
  rw [continuous_iff_continuousAt]
  intro x
  let k : ℤ := ⌊x⌋
  have hk_le : (k : ℝ) ≤ x := Int.floor_le x
  have hk_lt : x < ((k + 1 : ℤ) : ℝ) := by push_cast; exact Int.lt_floor_add_one x
  rcases lt_or_eq_of_le hk_le with hlt | heq
  · have hmem : Ioo (k : ℝ) ((k + 1 : ℤ) : ℝ) ∈ 𝓝 x := Ioo_mem_nhds hlt hk_lt
    have hev : phiSawtooth =ᶠ[𝓝 x] fun y : ℝ ↦ phiSawtoothUnit (y - (k : ℝ)) := by
      refine Filter.mem_of_superset hmem fun y hy ↦ ?_
      dsimp only [Set.mem_ofPred_eq]
      have hfl : ⌊y⌋ = k := Int.floor_eq_iff.mpr ⟨hy.1.le, by push_cast at hy ⊢; exact hy.2⟩
      simp only [phiSawtooth_def, Int.fract, hfl]
    exact (hunit_cont.comp (continuous_id.sub continuous_const)).continuousAt.congr hev.symm
  · have hmem : Ioo ((k - 1 : ℤ) : ℝ) ((k + 1 : ℤ) : ℝ) ∈ 𝓝 x := by
      refine Ioo_mem_nhds ?_ hk_lt
      rw [← heq]; push_cast; linarith
    have hev : phiSawtooth =ᶠ[𝓝 x] fun y : ℝ ↦
        if y < (k : ℝ) then phiSawtoothUnit (y - ((k - 1 : ℤ) : ℝ))
        else phiSawtoothUnit (y - (k : ℝ)) := by
      refine Filter.mem_of_superset hmem fun y hy ↦ ?_
      dsimp only [Set.mem_ofPred_eq]
      split_ifs with hlt_k
      · have hfl : ⌊y⌋ = k - 1 := by
          refine Int.floor_eq_iff.mpr ⟨hy.1.le, ?_⟩
          push_cast; linarith
        simp only [phiSawtooth_def, Int.fract, hfl]
      · push Not at hlt_k
        have hfl : ⌊y⌋ = k := Int.floor_eq_iff.mpr ⟨hlt_k, by push_cast at hy ⊢; exact hy.2⟩
        simp only [phiSawtooth_def, Int.fract, hfl]
    have hcont_if : Continuous fun y : ℝ ↦
        if y < (k : ℝ) then phiSawtoothUnit (y - ((k - 1 : ℤ) : ℝ))
        else phiSawtoothUnit (y - (k : ℝ)) := by
      refine Continuous.if (fun y hy ↦ ?_) (hunit_cont.comp (continuous_id.sub continuous_const))
        (hunit_cont.comp (continuous_id.sub continuous_const))
      have hy_eq : y = (k : ℝ) := by
        rw [Set.Iio_def, frontier_Iio, mem_singleton_iff] at hy
        exact hy
      rw [hy_eq]
      have hsub1 : (k : ℝ) - ((k - 1 : ℤ) : ℝ) = 1 := by push_cast; ring
      rw [hsub1, sub_self]
      norm_num [phiSawtoothUnit]
    exact hcont_if.continuousAt.congr hev.symm

/-- Kawamura's function `K(x) := ∑' n : ℕ, (1 / 3) ^ n * Φ(3 ^ n * x)` (`\eqref{expression-K2}`).
-/
noncomputable def kawamuraFun (x : ℝ) : ℝ :=
  ∑' n : ℕ, (1 / 3 : ℝ) ^ n * phiSawtooth ((3 : ℝ) ^ n * x)

theorem kawamuraFun_def (x : ℝ) :
    kawamuraFun x = ∑' n : ℕ, (1 / 3 : ℝ) ^ n * phiSawtooth ((3 : ℝ) ^ n * x) :=
  rfl

/-- Summability of the defining series for `kawamuraFun x`. -/
theorem summable_kawamuraFun_term (x : ℝ) :
    Summable fun n : ℕ ↦ (1 / 3 : ℝ) ^ n * phiSawtooth ((3 : ℝ) ^ n * x) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ ↦ (1 / 3 : ℝ) ^ n)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (abs_phiSawtooth_le_one _)

/-- Uniform bound `|K(x)| ≤ 3 / 2` for all `x : ℝ`. -/
theorem abs_kawamuraFun_le (x : ℝ) : |kawamuraFun x| ≤ 3 / 2 := by
  have hnorm : Summable fun n : ℕ ↦ ‖(1 / 3 : ℝ) ^ n * phiSawtooth ((3 : ℝ) ^ n * x)‖ := by
    simpa only [Real.norm_eq_abs] using (summable_kawamuraFun_term x).abs
  rw [kawamuraFun_def]
  calc |∑' n : ℕ, (1 / 3 : ℝ) ^ n * phiSawtooth ((3 : ℝ) ^ n * x)|
      ≤ ∑' n : ℕ, |(1 / 3 : ℝ) ^ n * phiSawtooth ((3 : ℝ) ^ n * x)| :=
        norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n : ℕ, (1 / 3 : ℝ) ^ n :=
        (summable_kawamuraFun_term x).abs.tsum_le_tsum (fun n ↦ by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_of_le_one_right (by positivity) (abs_phiSawtooth_le_one _))
          (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    _ = 3 / 2 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num

@[simp, grind =]
theorem kawamuraFun_zero : kawamuraFun 0 = 0 := by
  simp [kawamuraFun_def]

@[simp, grind =]
theorem kawamuraFun_add_one (x : ℝ) : kawamuraFun (x + 1) = kawamuraFun x := by
  rw [kawamuraFun_def, kawamuraFun_def]
  refine tsum_congr fun n ↦ ?_
  have hpow : (3 : ℝ) ^ n * (x + 1) = (3 : ℝ) ^ n * x + ((3 ^ n : ℕ) : ℝ) := by push_cast; ring
  rw [hpow, phiSawtooth_add_natCast]

@[simp, grind =]
theorem kawamuraFun_one : kawamuraFun 1 = 0 := by
  simpa using kawamuraFun_add_one 0

/-- Proposition 2.2 (``): `K(1 - x) = -K(x)` on `ℝ`. -/
theorem kawamuraFun_one_sub (x : ℝ) : kawamuraFun (1 - x) = -kawamuraFun x := by
  rw [kawamuraFun_def, kawamuraFun_def, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  have hpow : (3 : ℝ) ^ n * (1 - x) =
      (1 - (3 : ℝ) ^ n * x) + (((3 ^ n - 1 : ℕ) : ℝ)) := by
    have hm1 : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by norm_num)
    rw [Nat.cast_sub hm1]
    push_cast
    ring
  rw [hpow, phiSawtooth_add_natCast, phiSawtooth_one_sub]
  ring

/-- Proposition 2.2 (``): `K(-x) = -K(x)` on `ℝ`. -/
theorem kawamuraFun_neg (x : ℝ) : kawamuraFun (-x) = -kawamuraFun x := by
  have h : -x + 1 = 1 - x := by ring
  rw [← kawamuraFun_add_one (-x), h, kawamuraFun_one_sub]

/-- Functional equation `\eqref{FE:K}` satisfied by `kawamuraFun` on `[0, 1]`. -/
theorem kawamuraFun_functional_eq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    kawamuraFun x =
      if x ≤ 1 / 3 then kawamuraFun (3 * x) / 3 + 3 * x
      else if x ≤ 2 / 3 then kawamuraFun (3 * x - 1) / 3 + 3 * (1 - 2 * x)
      else kawamuraFun (3 * x - 2) / 3 + 3 * (x - 1) := by
  rw [kawamuraFun_def, (summable_kawamuraFun_term x).tsum_eq_zero_add]
  simp only [pow_zero, one_mul, pow_succ', mul_assoc]
  rw [tsum_mul_left]
  split_ifs with h13 h23
  · rw [phiSawtooth_eq_left hx.1 h13, kawamuraFun_def]
    have hmul : ∀ n : ℕ, (3 : ℝ) * ((3 : ℝ) ^ n * x) = (3 : ℝ) ^ n * (3 * x) := fun n ↦ by ring
    simp_rw [hmul]
    ring
  · push Not at h13
    rw [phiSawtooth_eq_mid h13.le h23, kawamuraFun_def]
    have hshift : ∀ n : ℕ, (3 : ℝ) * ((3 : ℝ) ^ n * x) =
        (3 : ℝ) ^ n * (3 * x - 1) + ((3 ^ n : ℕ) : ℝ) := fun n ↦ by push_cast; ring
    simp_rw [hshift, phiSawtooth_add_natCast]
    ring
  · push Not at h23
    rw [phiSawtooth_eq_right h23.le hx.2, kawamuraFun_def]
    have hshift : ∀ n : ℕ, (3 : ℝ) * ((3 : ℝ) ^ n * x) =
        (3 : ℝ) ^ n * (3 * x - 2) + ((2 * 3 ^ n : ℕ) : ℝ) := fun n ↦ by push_cast; ring
    simp_rw [hshift, phiSawtooth_add_natCast]
    ring

/-- The three subinterval branches of `\eqref{FE:K}`. -/
theorem kawamuraFun_functional_eq_branches :
    (∀ x ∈ Icc (0 : ℝ) (1 / 3), kawamuraFun x = kawamuraFun (3 * x) / 3 + 3 * x) ∧
    (∀ x ∈ Icc (1 / 3 : ℝ) (2 / 3),
      kawamuraFun x = kawamuraFun (3 * x - 1) / 3 + 3 * (1 - 2 * x)) ∧
    (∀ x ∈ Icc (2 / 3 : ℝ) 1,
      kawamuraFun x = kawamuraFun (3 * x - 2) / 3 + 3 * (x - 1)) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [kawamuraFun_functional_eq ⟨hx.1, hx.2.trans (by norm_num)⟩]
    split_ifs with h1 h2 <;> linarith [hx.2]
  · rw [kawamuraFun_functional_eq ⟨(by norm_num : (0 : ℝ) ≤ 1 / 3).trans hx.1,
      hx.2.trans (by norm_num)⟩]
    split_ifs with h1 h2
    · have hx13 : x = 1 / 3 := le_antisymm h1 hx.1
      subst hx13; norm_num
    · rfl
    · linarith [hx.2]
  · rw [kawamuraFun_functional_eq ⟨(by norm_num : (0 : ℝ) ≤ 2 / 3).trans hx.1, hx.2⟩]
    split_ifs with h1 h2
    · linarith [hx.1]
    · have hx23 : x = 2 / 3 := le_antisymm h2 hx.1
      subst hx23; norm_num
    · rfl

end SawtoothAndKawamura

/-! ### 2. Identification `K(x) = ∂_a F_a(x)|_{a=1/3}` and Yamaguti–Hata Theorem -/

section DerivativeAndYamagutiHata

/-- **Equality of `\eqref{expression-K1}` and `\eqref{expression-K2}`**: for every `x ∈ [0, 1]`,
`kawamuraFun x` equals the series `∑' n, 3⁻ⁿ (s(ε_{n+1}(x)) + (n - 3 I_1(1, n; x)) ε_{n+1}(x))`. -/
theorem kawamuraFun_eq_kobayashiDerivSeries {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    kawamuraFun x =
      ∑' n : ℕ, (1 / 3 : ℝ) ^ n *
        (kobayashiS (ternaryDigit x (n + 1)) +
          ((n : ℝ) - 3 * (ternaryOneCount 1 n x : ℝ)) * (ternaryDigit x (n + 1) : ℝ)) := by
  let D : ℝ → ℝ := fun y ↦
    ∑' n : ℕ, (1 / 3 : ℝ) ^ n *
      (kobayashiS (ternaryDigit y (n + 1)) +
        ((n : ℝ) - 3 * (ternaryOneCount 1 n y : ℝ)) * (ternaryDigit y (n + 1) : ℝ))
  have hD_deriv : ∀ y ∈ Icc (0 : ℝ) 1, HasDerivAt (fun a : ℝ ↦ okamotoFun a y) (D y) (1 / 3) :=
    fun y hy ↦ hasDerivAt_okamotoFun_one_third_series hy.1 hy.2
  have hid13 : HasDerivAt (fun a : ℝ ↦ a) 1 (1 / 3 : ℝ) := hasDerivAt_id (1 / 3 : ℝ)
  have hD_fe : ∀ y ∈ Icc (0 : ℝ) 1,
      D y = if y ≤ 1 / 3 then D (3 * y) / 3 + 3 * y
            else if y ≤ 2 / 3 then D (3 * y - 1) / 3 + 3 * (1 - 2 * y)
            else D (3 * y - 2) / 3 + 3 * (y - 1) := by
    intro y hy
    split_ifs with h13 h23
    · have hy3 : 3 * y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith⟩
      have h1 : HasDerivAt (fun a : ℝ ↦ a * okamotoFun a (3 * y))
          (1 * okamotoFun (1 / 3) (3 * y) + (1 / 3 : ℝ) * D (3 * y)) (1 / 3) :=
        HasDerivAt.mul hid13 (hD_deriv (3 * y) hy3)
      have hev : (fun a : ℝ ↦ okamotoFun a y) =ᶠ[𝓝 (1 / 3 : ℝ)]
          fun a : ℝ ↦ a * okamotoFun a (3 * y) := by
        filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)
          (by norm_num : (1 / 3 : ℝ) < 1)] with a ha
        exact (okamotoFun_functional_eq_branches ha.1 ha.2).1 y ⟨hy.1, h13⟩
      have heq := (hD_deriv y hy).unique (h1.congr_of_eventuallyEq hev)
      rw [okamotoFun_one_third] at heq
      linarith
    · push Not at h13
      have hy3 : 3 * y - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have h1 : HasDerivAt (fun a : ℝ ↦ (1 + -(2 * a)) * okamotoFun a (3 * y - 1) + a)
          ((-(2 * (1 : ℝ))) * okamotoFun (1 / 3) (3 * y - 1) +
            (1 + -(2 * (1 / 3 : ℝ))) * D (3 * y - 1) + 1) (1 / 3) :=
        HasDerivAt.add
          (HasDerivAt.mul
            (HasDerivAt.const_add (1 : ℝ) (HasDerivAt.neg (HasDerivAt.const_mul 2 hid13)))
            (hD_deriv (3 * y - 1) hy3))
          hid13
      have hev : (fun a : ℝ ↦ okamotoFun a y) =ᶠ[𝓝 (1 / 3 : ℝ)]
          fun a : ℝ ↦ (1 + -(2 * a)) * okamotoFun a (3 * y - 1) + a := by
        filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)
          (by norm_num : (1 / 3 : ℝ) < 1)] with a ha
        have hbr := (okamotoFun_functional_eq_branches ha.1 ha.2).2.1 y ⟨h13.le, h23⟩
        linarith [show (1 - 2 * a) * okamotoFun a (3 * y - 1) + a =
          (1 + -(2 * a)) * okamotoFun a (3 * y - 1) + a by ring]
      have heq := (hD_deriv y hy).unique (h1.congr_of_eventuallyEq hev)
      rw [okamotoFun_one_third] at heq
      linarith
    · push Not at h23
      have hy3 : 3 * y - 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hy.2]⟩
      have h1 : HasDerivAt (fun a : ℝ ↦ a * okamotoFun a (3 * y - 2) + (1 + -a))
          (1 * okamotoFun (1 / 3) (3 * y - 2) + (1 / 3 : ℝ) * D (3 * y - 2) + -(1 : ℝ)) (1 / 3) :=
        HasDerivAt.add (HasDerivAt.mul hid13 (hD_deriv (3 * y - 2) hy3))
          (HasDerivAt.const_add (1 : ℝ) (HasDerivAt.neg hid13))
      have hev : (fun a : ℝ ↦ okamotoFun a y) =ᶠ[𝓝 (1 / 3 : ℝ)]
          fun a : ℝ ↦ a * okamotoFun a (3 * y - 2) + (1 + -a) := by
        filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)
          (by norm_num : (1 / 3 : ℝ) < 1)] with a ha
        have hbr := (okamotoFun_functional_eq_branches ha.1 ha.2).2.2 y ⟨h23.le, hy.2⟩
        linarith [show a * okamotoFun a (3 * y - 2) + (1 - a) =
          a * okamotoFun a (3 * y - 2) + (1 + -a) by ring]
      have heq := (hD_deriv y hy).unique (h1.congr_of_eventuallyEq hev)
      rw [okamotoFun_one_third] at heq
      linarith
  have hD_bdd : ∀ y : ℝ, |D y| ≤ 15 := by
    intro y
    have hterm_le : ∀ n : ℕ,
        |(1 / 3 : ℝ) ^ n *
          (kobayashiS (ternaryDigit y (n + 1)) +
            ((n : ℝ) - 3 * (ternaryOneCount 1 n y : ℝ)) * (ternaryDigit y (n + 1) : ℝ))| ≤
          5 * (2 / 3 : ℝ) ^ n := by
      intro n
      have hd_lt : ternaryDigit y (n + 1) < 3 := ternaryDigit_lt_three y (n + 1)
      have hs_le : |kobayashiS (ternaryDigit y (n + 1))| ≤ 1 := by
        simp only [kobayashiS_def]
        split_ifs <;> norm_num
      have hk_le : (ternaryOneCount 1 n y : ℝ) ≤ (n : ℝ) :=
        Nat.cast_le.mpr (ternaryOneCount_le n y)
      have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ n := by
        exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
      have hd_le : (ternaryDigit y (n + 1) : ℝ) ≤ 2 := by
        exact_mod_cast (show ternaryDigit y (n + 1) ≤ 2 by omega)
      have hlin : |((n : ℝ) - 3 * (ternaryOneCount 1 n y : ℝ)) *
          (ternaryDigit y (n + 1) : ℝ)| ≤ 4 * (n : ℝ) := by
        have hdigit_nonneg : (0 : ℝ) ≤ (ternaryDigit y (n + 1) : ℝ) := Nat.cast_nonneg _
        rw [abs_mul, abs_of_nonneg hdigit_nonneg]
        have habs_sub : |(n : ℝ) - 3 * (ternaryOneCount 1 n y : ℝ)| ≤ 2 * (n : ℝ) :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hinner : |kobayashiS (ternaryDigit y (n + 1)) +
          ((n : ℝ) - 3 * (ternaryOneCount 1 n y : ℝ)) * (ternaryDigit y (n + 1) : ℝ)| ≤
          5 * (2 : ℝ) ^ n := by
        calc |kobayashiS (ternaryDigit y (n + 1)) +
              ((n : ℝ) - 3 * (ternaryOneCount 1 n y : ℝ)) * (ternaryDigit y (n + 1) : ℝ)|
            ≤ |kobayashiS (ternaryDigit y (n + 1))| +
                |((n : ℝ) - 3 * (ternaryOneCount 1 n y : ℝ)) * (ternaryDigit y (n + 1) : ℝ)| :=
              abs_add_le _ _
          _ ≤ 1 + 4 * (n : ℝ) := add_le_add hs_le hlin
          _ ≤ 1 + 4 * (2 : ℝ) ^ n := by linarith
          _ ≤ 5 * (2 : ℝ) ^ n := by
              have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
              linarith
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc (1 / 3 : ℝ) ^ n *
            |kobayashiS (ternaryDigit y (n + 1)) +
              ((n : ℝ) - 3 * (ternaryOneCount 1 n y : ℝ)) * (ternaryDigit y (n + 1) : ℝ)|
          ≤ (1 / 3 : ℝ) ^ n * (5 * (2 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = 5 * (2 / 3 : ℝ) ^ n := by
            rw [mul_comm 5, ← mul_assoc, ← mul_pow]; norm_num; ring
    have hsum_maj : Summable fun n : ℕ ↦ 5 * (2 / 3 : ℝ) ^ n :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 5
    have hsum_abs : Summable fun n : ℕ ↦
        |(1 / 3 : ℝ) ^ n *
          (kobayashiS (ternaryDigit y (n + 1)) +
            ((n : ℝ) - 3 * (ternaryOneCount 1 n y : ℝ)) * (ternaryDigit y (n + 1) : ℝ))| :=
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm_le hsum_maj
    have hsum_norm : Summable fun n : ℕ ↦
        ‖(1 / 3 : ℝ) ^ n *
          (kobayashiS (ternaryDigit y (n + 1)) +
            ((n : ℝ) - 3 * (ternaryOneCount 1 n y : ℝ)) * (ternaryDigit y (n + 1) : ℝ))‖ := by
      simpa only [Real.norm_eq_abs] using hsum_abs
    calc |D y| ≤ ∑' n : ℕ, |(1 / 3 : ℝ) ^ n *
          (kobayashiS (ternaryDigit y (n + 1)) +
            ((n : ℝ) - 3 * (ternaryOneCount 1 n y : ℝ)) * (ternaryDigit y (n + 1) : ℝ))| :=
          norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' n : ℕ, 5 * (2 / 3 : ℝ) ^ n := hsum_abs.tsum_le_tsum hterm_le hsum_maj
      _ = 15 := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          norm_num
  have hstep : ∀ n : ℕ, ∀ y ∈ Icc (0 : ℝ) 1, |D y - kawamuraFun y| ≤ (1 / 3 : ℝ) ^ n * 17 := by
    intro n
    induction n with
    | zero =>
      intro y _
      simp only [pow_zero, one_mul]
      calc |D y - kawamuraFun y| ≤ |D y| + |kawamuraFun y| := abs_sub _ _
        _ ≤ 15 + 3 / 2 := add_le_add (hD_bdd y) (abs_kawamuraFun_le y)
        _ ≤ 17 := by norm_num
    | succ n ih =>
      intro y hy
      rw [hD_fe y hy, kawamuraFun_functional_eq (x := y) hy]
      split_ifs with h13 h23
      · have hy3 : 3 * y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith⟩
        have hdiff : (D (3 * y) / 3 + 3 * y) - (kawamuraFun (3 * y) / 3 + 3 * y) =
            (1 / 3 : ℝ) * (D (3 * y) - kawamuraFun (3 * y)) := by ring
        rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3), pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left (ih (3 * y) hy3) (by norm_num)
      · push Not at h13
        have hy3 : 3 * y - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have hdiff : (D (3 * y - 1) / 3 + 3 * (1 - 2 * y)) -
            (kawamuraFun (3 * y - 1) / 3 + 3 * (1 - 2 * y)) =
            (1 / 3 : ℝ) * (D (3 * y - 1) - kawamuraFun (3 * y - 1)) := by ring
        rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3), pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left (ih (3 * y - 1) hy3) (by norm_num)
      · push Not at h23
        have hy3 : 3 * y - 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hy.2]⟩
        have hdiff : (D (3 * y - 2) / 3 + 3 * (y - 1)) -
            (kawamuraFun (3 * y - 2) / 3 + 3 * (y - 1)) =
            (1 / 3 : ℝ) * (D (3 * y - 2) - kawamuraFun (3 * y - 2)) := by ring
        rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3), pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left (ih (3 * y - 2) hy3) (by norm_num)
  have htend : Tendsto (fun n : ℕ ↦ (1 / 3 : ℝ) ^ n * 17) atTop (nhds 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num)
        (by norm_num)).mul_const 17
  have hle0 : |D x - kawamuraFun x| ≤ 0 :=
    ge_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ hstep n x hx)
  exact (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _)))).symm

/-- **Main parameter derivative identity**: for every `x ∈ [0, 1]`,
`HasDerivAt (fun a ↦ okamotoFun a x) (kawamuraFun x) (1 / 3)`, i.e.,
`K(x) = ∂_a F_a(x)|_{a=1/3}`. -/
theorem hasDerivAt_okamotoFun_kawamuraFun {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun a : ℝ ↦ okamotoFun a x) (kawamuraFun x) (1 / 3) := by
  rw [kawamuraFun_eq_kobayashiDerivSeries hx]
  exact hasDerivAt_okamotoFun_one_third_series hx.1 hx.2

/-- Yamaguti–Hata series `F(t, x) := ∑' n : ℕ, t ^ n * g (ψ^[n] x)` (`\eqref{FE: general}`). -/
noncomputable def yamagutiHataSeries (t : ℝ) (ψ g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, t ^ n * g ((ψ^[n]) x)

theorem yamagutiHataSeries_def (t : ℝ) (ψ g : ℝ → ℝ) (x : ℝ) :
    yamagutiHataSeries t ψ g x = ∑' n : ℕ, t ^ n * g ((ψ^[n]) x) :=
  rfl

/-- **Yamaguti–Hata fixed-point theorem (``)**:
for `|t| < 1`, a self-map `ψ : [0, 1] → [0, 1]`, and a bounded function `g` on `[0, 1]`,
`yamagutiHataSeries t ψ g` is the unique bounded solution on `[0, 1]` to
`F x - t * F (ψ x) = g x`. -/
theorem yamaguti_hata_unique_bounded_solution {t : ℝ} (ht : |t| < 1) {ψ g : ℝ → ℝ}
    (hψ : MapsTo ψ (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1))
    (hg : ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ M) :
    (∃ B : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, |yamagutiHataSeries t ψ g x| ≤ B) ∧
    (∀ x ∈ Icc (0 : ℝ) 1,
      yamagutiHataSeries t ψ g x - t * yamagutiHataSeries t ψ g (ψ x) = g x) ∧
    (∀ F : ℝ → ℝ, (∃ B : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, |F x| ≤ B) →
      (∀ x ∈ Icc (0 : ℝ) 1, F x - t * F (ψ x) = g x) →
      ∀ x ∈ Icc (0 : ℝ) 1, F x = yamagutiHataSeries t ψ g x) := by
  obtain ⟨M₀, hM₀⟩ := hg
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hψ_iter : ∀ n : ℕ, ∀ x ∈ Icc (0 : ℝ) 1, (ψ^[n]) x ∈ Icc (0 : ℝ) 1 := by
    intro n
    induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih =>
      intro x hx
      rw [Function.iterate_succ_apply']
      exact hψ (ih x hx)
  have hmaj_geom : Summable fun n : ℕ ↦ |t| ^ n * M :=
    (summable_geometric_of_lt_one (abs_nonneg t) ht).mul_right M
  have hterm_bdd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ n : ℕ, |t ^ n * g ((ψ^[n]) x)| ≤ |t| ^ n * M := by
    intro x hx n
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left ((hM₀ ((ψ^[n]) x) (hψ_iter n x hx)).trans (le_max_left _ _))
      (pow_nonneg (abs_nonneg t) n)
  have hsumm_abs : ∀ x ∈ Icc (0 : ℝ) 1, Summable fun n : ℕ ↦ |t ^ n * g ((ψ^[n]) x)| :=
    fun x hx ↦ Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (hterm_bdd x hx) hmaj_geom
  have hsumm : ∀ x ∈ Icc (0 : ℝ) 1, Summable fun n : ℕ ↦ t ^ n * g ((ψ^[n]) x) :=
    fun x hx ↦ (hsumm_abs x hx).of_abs
  have hbdd : ∀ x ∈ Icc (0 : ℝ) 1, |yamagutiHataSeries t ψ g x| ≤ M / (1 - |t|) := by
    intro x hx
    have hnorm : Summable fun n : ℕ ↦ ‖t ^ n * g ((ψ^[n]) x)‖ := by
      simpa only [Real.norm_eq_abs] using hsumm_abs x hx
    rw [yamagutiHataSeries_def]
    calc |∑' n : ℕ, t ^ n * g ((ψ^[n]) x)|
        ≤ ∑' n : ℕ, |t ^ n * g ((ψ^[n]) x)| := norm_tsum_le_tsum_norm hnorm
      _ ≤ ∑' n : ℕ, |t| ^ n * M := (hsumm_abs x hx).tsum_le_tsum (hterm_bdd x hx) hmaj_geom
      _ = M / (1 - |t|) := by
          rw [tsum_mul_right, tsum_geometric_of_lt_one (abs_nonneg t) ht, div_eq_mul_one_div]
          ring
  have hsol : ∀ x ∈ Icc (0 : ℝ) 1,
      yamagutiHataSeries t ψ g x - t * yamagutiHataSeries t ψ g (ψ x) = g x := by
    intro x hx
    rw [yamagutiHataSeries_def, (hsumm x hx).tsum_eq_zero_add]
    have hshift : (∑' n : ℕ, t ^ (n + 1) * g ((ψ^[n + 1]) x)) =
        t * yamagutiHataSeries t ψ g (ψ x) := by
      rw [yamagutiHataSeries_def, ← tsum_mul_left]
      congr 1
      ext n
      rw [pow_succ', Function.iterate_succ_apply, mul_assoc]
    rw [pow_zero, one_mul, Function.iterate_zero_apply, hshift]
    ring
  refine ⟨⟨M / (1 - |t|), hbdd⟩, hsol, fun F hF_bdd hF_fe x hx ↦ ?_⟩
  obtain ⟨B₀, hB₀⟩ := hF_bdd
  let B : ℝ := max B₀ 0 + M / (1 - |t|)
  have hB_nonneg : 0 ≤ B := add_nonneg (le_max_right _ _)
    (div_nonneg hM_nonneg (sub_nonneg.mpr ht.le))
  have hdiff_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |F y - yamagutiHataSeries t ψ g y| ≤ B := by
    intro y hy
    calc |F y - yamagutiHataSeries t ψ g y|
        ≤ |F y| + |yamagutiHataSeries t ψ g y| := abs_sub _ _
      _ ≤ max B₀ 0 + M / (1 - |t|) :=
          add_le_add ((hB₀ y hy).trans (le_max_left _ _)) (hbdd y hy)
      _ = B := rfl
  have hstep : ∀ n : ℕ, ∀ y ∈ Icc (0 : ℝ) 1,
      |F y - yamagutiHataSeries t ψ g y| ≤ |t| ^ n * B := by
    intro n
    induction n with
    | zero => simpa using hdiff_bdd
    | succ n ih =>
      intro y hy
      have h1 := hF_fe y hy
      have h2 := hsol y hy
      have hdiff : F y - yamagutiHataSeries t ψ g y =
          t * (F (ψ y) - yamagutiHataSeries t ψ g (ψ y)) := by linarith
      rw [hdiff, abs_mul, pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih (ψ y) (hψ hy)) (abs_nonneg t)
  have htend : Tendsto (fun n : ℕ ↦ |t| ^ n * B) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg t) ht).mul_const B
  have hle0 : |F x - yamagutiHataSeries t ψ g x| ≤ 0 :=
    ge_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ hstep n x hx)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _)))

/-- Counterexample showing that Theorem 2.1 (``) fails without `|t| < 1`:
for `t = 1`, `ψ = id`, and `g = fun _ ↦ 1` (which is bounded on `[0, 1]`), no function `F : ℝ → ℝ`
satisfies `F x - 1 * F (ψ x) = g x` on `[0, 1]`. -/
theorem not_yamaguti_hata_at_one :
    MapsTo (id : ℝ → ℝ) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) ∧
      (∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, |(1 : ℝ)| ≤ M) ∧
      ¬ ∃ F : ℝ → ℝ, ∀ x ∈ Icc (0 : ℝ) 1, F x - (1 : ℝ) * F (id x) = 1 := by
  refine ⟨mapsTo_id _, ⟨1, fun _ _ ↦ by norm_num⟩, ?_⟩
  rintro ⟨F, hF⟩
  have h0 := hF 0 ⟨le_rfl, zero_le_one⟩
  simp at h0

end DerivativeAndYamagutiHata

/-! ### 3. Continuity and Nowhere Differentiability of `K` (Theorem 2.4) -/

section ContinuityAndNowhereDifferentiability

/-- `n`-th partial sum `K_n(x) := ∑_{k=0}^n 3^{-k} Φ(3^k x)`. -/
noncomputable def kawamuraPartialSum (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (1 / 3 : ℝ) ^ k * phiSawtooth ((3 : ℝ) ^ k * x)

/-- Continuity of each partial sum `kawamuraPartialSum n`. -/
theorem continuous_kawamuraPartialSum (n : ℕ) : Continuous (kawamuraPartialSum n) := by
  unfold kawamuraPartialSum
  induction Finset.range (n + 1) using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert k s _ ih =>
    simp only [Finset.sum_insert ‹k ∉ s›]
    exact (continuous_const.mul
      (continuous_phiSawtooth.comp (continuous_const.mul continuous_id))).add ih

/-- Uniform convergence of `kawamuraPartialSum n` to `kawamuraFun` on `ℝ`. -/
theorem tendstoUniformly_kawamuraPartialSum :
    TendstoUniformly kawamuraPartialSum kawamuraFun atTop := by
  have htail : ∀ n : ℕ, ∀ x : ℝ,
      |kawamuraFun x - kawamuraPartialSum n x| ≤ (3 / 2 : ℝ) * (1 / 3 : ℝ) ^ (n + 1) := by
    intro n x
    have hsplit := (summable_kawamuraFun_term x).sum_add_tsum_nat_add (n + 1)
    rw [kawamuraFun_def, kawamuraPartialSum, ← hsplit, add_sub_cancel_left]
    have hshift_summ : Summable fun m : ℕ ↦
        (1 / 3 : ℝ) ^ (m + (n + 1)) * phiSawtooth ((3 : ℝ) ^ (m + (n + 1)) * x) :=
      (summable_kawamuraFun_term x).comp_injective (add_left_injective (n + 1))
    have hshift_norm : Summable fun m : ℕ ↦
        ‖(1 / 3 : ℝ) ^ (m + (n + 1)) * phiSawtooth ((3 : ℝ) ^ (m + (n + 1)) * x)‖ := by
      simpa only [Real.norm_eq_abs] using hshift_summ.abs
    have hmaj : Summable fun m : ℕ ↦ (1 / 3 : ℝ) ^ (n + 1) * (1 / 3 : ℝ) ^ m :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left ((1 / 3 : ℝ) ^ (n + 1))
    calc |∑' m : ℕ, (1 / 3 : ℝ) ^ (m + (n + 1)) * phiSawtooth ((3 : ℝ) ^ (m + (n + 1)) * x)|
        ≤ ∑' m : ℕ, |(1 / 3 : ℝ) ^ (m + (n + 1)) * phiSawtooth ((3 : ℝ) ^ (m + (n + 1)) * x)| :=
          norm_tsum_le_tsum_norm hshift_norm
      _ ≤ ∑' m : ℕ, (1 / 3 : ℝ) ^ (n + 1) * (1 / 3 : ℝ) ^ m :=
          hshift_summ.abs.tsum_le_tsum (fun m ↦ by
            rw [abs_mul, abs_of_nonneg (by positivity), pow_add, mul_comm ((1 / 3 : ℝ) ^ m)]
            exact mul_le_of_le_one_right
              (mul_nonneg (pow_nonneg (by norm_num) (n + 1)) (pow_nonneg (by norm_num) m))
              (abs_phiSawtooth_le_one _)) hmaj
      _ = (3 / 2 : ℝ) * (1 / 3 : ℝ) ^ (n + 1) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          ring
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have htend0 : Tendsto (fun n : ℕ ↦ (3 / 2 : ℝ) * (1 / 3 : ℝ) ^ (n + 1)) atTop (nhds 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 3 : ℝ) ^ (n + 1)) atTop (nhds 0) :=
      (tendsto_add_atTop_iff_nat 1).mpr
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    simpa using hpow.const_mul (3 / 2 : ℝ)
  have hev : ∀ᶠ n : ℕ in atTop, (3 / 2 : ℝ) * (1 / 3 : ℝ) ^ (n + 1) < ε :=
    htend0.eventually (eventually_lt_nhds hε)
  refine hev.mono fun n hn x ↦ ?_
  rw [Real.dist_eq]
  exact (htail n x).trans_lt hn

/-- **Theorem 2.4 (``, part 1)**: `kawamuraFun` is continuous on `ℝ`.
-/
theorem continuous_kawamuraFun : Continuous kawamuraFun :=
  tendstoUniformly_kawamuraPartialSum.continuous
    (Filter.Frequently.of_forall continuous_kawamuraPartialSum)

/-- Vanishing of the `k`-th sawtooth term at ternary rationals of order `n ≤ k`. -/
theorem phiSawtooth_ternary_grid_eq_zero {k n : ℕ} (hnk : n ≤ k) (m : ℤ) :
    phiSawtooth ((3 : ℝ) ^ k * ((m : ℝ) / (3 : ℝ) ^ n)) = 0 := by
  have h3n : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have hpow : (3 : ℝ) ^ k = (3 : ℝ) ^ (k - n) * (3 : ℝ) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hnk]
  have harg : (3 : ℝ) ^ k * ((m : ℝ) / (3 : ℝ) ^ n) = 0 + (((3 : ℤ) ^ (k - n) * m : ℤ) : ℝ) := by
    rw [hpow, mul_assoc, mul_div_cancel₀ _ h3n.ne']
    push_cast; ring
  rw [harg, phiSawtooth_add_intCast, phiSawtooth_zero]

/-- On each ternary grid interval `[q / 3 ^ (k + 1), (q + 1) / 3 ^ (k + 1)]`, the `k`-th term
`Φ_k(x) := (1 / 3) ^ k * Φ(3 ^ k * x)` has constant difference quotient `3` or `-6`. -/
theorem phiSawtooth_term_grid_slope (k : ℕ) (q : ℤ) :
    let s : ℝ := if q % 3 = 1 then -6 else 3
    (((1 / 3 : ℝ) ^ k * phiSawtooth ((3 : ℝ) ^ k * (((q + 1 : ℤ) : ℝ) / (3 : ℝ) ^ (k + 1)))) -
      ((1 / 3 : ℝ) ^ k * phiSawtooth ((3 : ℝ) ^ k * ((q : ℝ) / (3 : ℝ) ^ (k + 1))))) /
      ((((q + 1 : ℤ) : ℝ) / (3 : ℝ) ^ (k + 1)) - ((q : ℝ) / (3 : ℝ) ^ (k + 1))) = s := by
  intro s
  have h3k : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
  have h3s : (3 : ℝ) ^ (k + 1) = 3 * (3 : ℝ) ^ k := by ring
  let m : ℤ := q / 3
  let r : ℤ := q % 3
  have hq_eq : q = 3 * m + r := (Int.mul_ediv_add_emod q 3).symm
  have hr0 : 0 ≤ r := Int.emod_nonneg q (by norm_num)
  have hr3 : r < 3 := Int.emod_lt_of_pos q (by norm_num)
  have harg0 : (3 : ℝ) ^ k * ((q : ℝ) / (3 : ℝ) ^ (k + 1)) = ((r : ℝ) / 3) + (m : ℝ) := by
    rw [h3s, hq_eq]; push_cast; field_simp [h3k.ne']; ring
  have harg1 : (3 : ℝ) ^ k * (((q + 1 : ℤ) : ℝ) / (3 : ℝ) ^ (k + 1)) =
      (((r : ℝ) + 1) / 3) + (m : ℝ) := by
    rw [h3s, hq_eq]; push_cast; field_simp [h3k.ne']; ring
  have hdx : (((q + 1 : ℤ) : ℝ) / (3 : ℝ) ^ (k + 1)) - ((q : ℝ) / (3 : ℝ) ^ (k + 1)) =
      (1 / 3 : ℝ) ^ (k + 1) := by
    push_cast; rw [one_div, inv_pow]; ring
  rw [harg0, harg1, phiSawtooth_add_intCast, phiSawtooth_add_intCast, hdx]
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr_cases with hr0' | hr1' | hr2'
  · have hs_eq : s = 3 := by dsimp [s, r] at *; simp [hr0']
    rw [hr0', hs_eq]
    simp only [Int.cast_zero, zero_div, zero_add, phiSawtooth_zero, phiSawtooth_one_third]
    rw [pow_succ', one_div, inv_pow]
    field_simp [h3k.ne']
    ring
  · have hs_eq : s = -6 := by dsimp [s, r] at *; simp [hr1']
    rw [hr1', hs_eq]
    have h23 : ((1 : ℤ) + 1 : ℝ) / 3 = 2 / 3 := by norm_num
    rw [h23, phiSawtooth_two_thirds]
    simp only [Int.cast_one, phiSawtooth_one_third]
    rw [pow_succ', one_div, inv_pow]
    field_simp [h3k.ne']
    ring
  · have hs_eq : s = 3 := by dsimp [s, r] at *; simp [hr2']
    rw [hr2', hs_eq]
    have h23 : ((2 : ℤ) : ℝ) / 3 = 2 / 3 := by norm_num
    have h33 : (((2 : ℤ) : ℝ) + 1) / 3 = 1 := by norm_num
    rw [h23, h33, phiSawtooth_two_thirds, phiSawtooth_one]
    rw [pow_succ', one_div, inv_pow]
    field_simp [h3k.ne']
    ring

/-- On every ternary grid interval `[m / 3 ^ n, (m + 1) / 3 ^ n]`, the difference quotient of
`kawamuraFun` equals
`∑ k ∈ Finset.range n, (if ⌊3 ^ (k + 1) * (m / 3 ^ n)⌋ % 3 = 1 then -6 else 3)`. -/
theorem kawamuraFun_grid_diff_quot (n : ℕ) (m : ℤ) :
    let u := (m : ℝ) / (3 : ℝ) ^ n
    let v := ((m + 1 : ℤ) : ℝ) / (3 : ℝ) ^ n
    (kawamuraFun v - kawamuraFun u) / (v - u) =
      ∑ k ∈ Finset.range n,
        if (⌊(3 : ℝ) ^ k * u⌋ * 3 +
            ⌊(3 : ℝ) ^ (k + 1) * u - (⌊(3 : ℝ) ^ k * u⌋ : ℝ) * 3⌋) % 3 = 1
        then (-6 : ℝ) else 3 := by
  intro u v
  have h3n : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have hvu_pos : 0 < v - u := by
    dsimp only [u, v]; push_cast
    rw [← sub_div, add_sub_cancel_left]
    positivity
  have hsplit : kawamuraFun v - kawamuraFun u =
      ∑ k ∈ Finset.range n,
        (((1 / 3 : ℝ) ^ k * phiSawtooth ((3 : ℝ) ^ k * v)) -
          ((1 / 3 : ℝ) ^ k * phiSawtooth ((3 : ℝ) ^ k * u))) := by
    have hsv := (summable_kawamuraFun_term v).sum_add_tsum_nat_add n
    have hsu := (summable_kawamuraFun_term u).sum_add_tsum_nat_add n
    rw [kawamuraFun_def, kawamuraFun_def, ← hsv, ← hsu]
    have htail_v : ∑' j : ℕ, (1 / 3 : ℝ) ^ (j + n) * phiSawtooth ((3 : ℝ) ^ (j + n) * v) = 0 := by
      have h0 : ∀ j : ℕ, (1 / 3 : ℝ) ^ (j + n) * phiSawtooth ((3 : ℝ) ^ (j + n) * v) = 0 :=
        fun j ↦ by rw [phiSawtooth_ternary_grid_eq_zero (by omega : n ≤ j + n) (m + 1), mul_zero]
      simp only [h0, tsum_zero]
    have htail_u : ∑' j : ℕ, (1 / 3 : ℝ) ^ (j + n) * phiSawtooth ((3 : ℝ) ^ (j + n) * u) = 0 := by
      have h0 : ∀ j : ℕ, (1 / 3 : ℝ) ^ (j + n) * phiSawtooth ((3 : ℝ) ^ (j + n) * u) = 0 :=
        fun j ↦ by rw [phiSawtooth_ternary_grid_eq_zero (by omega : n ≤ j + n) m, mul_zero]
      simp only [h0, tsum_zero]
    rw [htail_v, htail_u, add_zero, add_zero, Finset.sum_sub_distrib]
  rw [hsplit, div_eq_mul_inv, Finset.sum_mul]
  simp_rw [← div_eq_mul_inv]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k < n := Finset.mem_range.mp hk
  have h3k1 : (0 : ℝ) < (3 : ℝ) ^ (k + 1) := by positivity
  have hpow_n : (3 : ℝ) ^ n = (3 : ℝ) ^ (n - (k + 1)) * (3 : ℝ) ^ (k + 1) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  let q : ℤ := m / (3 : ℤ) ^ (n - (k + 1))
  let rem : ℤ := m % (3 : ℤ) ^ (n - (k + 1))
  have hpowZ_pos : (0 : ℤ) < (3 : ℤ) ^ (n - (k + 1)) := pow_pos (by norm_num) _
  have hm_eq : m = (3 : ℤ) ^ (n - (k + 1)) * q + rem :=
    (Int.mul_ediv_add_emod m ((3 : ℤ) ^ (n - (k + 1)))).symm
  have hrem0 : 0 ≤ rem := Int.emod_nonneg m hpowZ_pos.ne'
  have hrem_lt : rem < (3 : ℤ) ^ (n - (k + 1)) := Int.emod_lt_of_pos m hpowZ_pos
  have hq_lo : (q : ℝ) / (3 : ℝ) ^ (k + 1) ≤ u := by
    dsimp only [u]
    rw [div_le_div_iff₀ h3k1 h3n, hpow_n]
    have hcast : (((3 : ℤ) ^ (n - (k + 1)) * q : ℤ) : ℝ) ≤ (m : ℝ) :=
      Int.cast_le.mpr (by omega)
    push_cast at hcast; nlinarith
  have hq_hi : v ≤ ((q + 1 : ℤ) : ℝ) / (3 : ℝ) ^ (k + 1) := by
    dsimp only [v]
    rw [div_le_div_iff₀ h3n h3k1, hpow_n]
    have hm1_le : m + 1 ≤ (3 : ℤ) ^ (n - (k + 1)) * (q + 1) := by nlinarith
    have hcast : ((m + 1 : ℤ) : ℝ) ≤ (((3 : ℤ) ^ (n - (k + 1)) * (q + 1) : ℤ) : ℝ) :=
      Int.cast_le.mpr hm1_le
    push_cast at hcast ⊢; nlinarith
  have hu_lt_q1 : u < ((q + 1 : ℤ) : ℝ) / (3 : ℝ) ^ (k + 1) :=
    (show u < v by linarith).trans_le hq_hi
  have hfl_u : ⌊(3 : ℝ) ^ (k + 1) * u⌋ = q := by
    refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
    · have := (div_le_iff₀ h3k1).mp hq_lo; linarith
    · have := (lt_div_iff₀ h3k1).mp hu_lt_q1; push_cast at this ⊢; linarith
  have hq_ident : ⌊(3 : ℝ) ^ k * u⌋ * 3 + ⌊(3 : ℝ) ^ (k + 1) * u - (⌊(3 : ℝ) ^ k * u⌋ : ℝ) * 3⌋ =
      ⌊(3 : ℝ) ^ (k + 1) * u⌋ := by
    have hfl_shift : ⌊(3 : ℝ) ^ (k + 1) * u - (⌊(3 : ℝ) ^ k * u⌋ : ℝ) * 3⌋ =
        ⌊(3 : ℝ) ^ (k + 1) * u⌋ - ⌊(3 : ℝ) ^ k * u⌋ * 3 := by
      have hcast : (((⌊(3 : ℝ) ^ k * u⌋ * 3 : ℤ) : ℝ)) = (⌊(3 : ℝ) ^ k * u⌋ : ℝ) * 3 := by
        push_cast; ring
      rw [← hcast, Int.floor_sub_intCast]
    rw [hfl_shift]; ring
  rw [hq_ident, hfl_u]
  have hslope := phiSawtooth_term_grid_slope k q
  dsimp only at hslope
  set a₀ := (q : ℝ) / (3 : ℝ) ^ (k + 1)
  set a₁ := ((q + 1 : ℤ) : ℝ) / (3 : ℝ) ^ (k + 1)
  set Φk : ℝ → ℝ := fun y ↦ (1 / 3 : ℝ) ^ k * phiSawtooth ((3 : ℝ) ^ k * y)
  have hlin : ∀ y ∈ Icc a₀ a₁,
      Φk y = Φk a₀ + (y - a₀) * ((Φk a₁ - Φk a₀) / (a₁ - a₀)) := by
    intro y hy
    have h3k : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
    have h3s : (3 : ℝ) ^ (k + 1) = 3 * (3 : ℝ) ^ k := by ring
    let m' : ℤ := q / 3
    let r' : ℤ := q % 3
    have hq_eq' : q = 3 * m' + r' := (Int.mul_ediv_add_emod q 3).symm
    have hr0' : 0 ≤ r' := Int.emod_nonneg q (by norm_num)
    have hr3' : r' < 3 := Int.emod_lt_of_pos q (by norm_num)
    have ht_lo : (r' : ℝ) / 3 ≤ (3 : ℝ) ^ k * y - (m' : ℝ) := by
      have := (div_le_iff₀ h3k1).mp hy.1
      rw [h3s, hq_eq'] at this; push_cast at this
      have hdiv : (3 * (m' : ℝ) + (r' : ℝ)) / 3 ≤ (3 : ℝ) ^ k * y := by linarith
      linarith [show (3 * (m' : ℝ) + (r' : ℝ)) / 3 = (m' : ℝ) + (r' : ℝ) / 3 by ring]
    have ht_hi : (3 : ℝ) ^ k * y - (m' : ℝ) ≤ ((r' : ℝ) + 1) / 3 := by
      have := (le_div_iff₀ h3k1).mp hy.2
      rw [h3s, hq_eq'] at this; push_cast at this
      have hdiv : (3 : ℝ) ^ k * y ≤ (3 * (m' : ℝ) + (r' : ℝ) + 1) / 3 := by linarith
      linarith [show (3 * (m' : ℝ) + (r' : ℝ) + 1) / 3 = (m' : ℝ) + ((r' : ℝ) + 1) / 3 by ring]
    have hshift_y : (3 : ℝ) ^ k * y = ((3 : ℝ) ^ k * y - (m' : ℝ)) + (m' : ℝ) := by ring
    have hy_a0 : y - a₀ = ((3 : ℝ) ^ k * y - (m' : ℝ) - (r' : ℝ) / 3) / (3 : ℝ) ^ k := by
      dsimp only [a₀]; rw [h3s, hq_eq']; push_cast; field_simp [h3k.ne']; ring
    rw [hslope]
    dsimp only [Φk]
    rw [hshift_y, phiSawtooth_add_intCast, hy_a0]
    have harg0 : (3 : ℝ) ^ k * a₀ = ((r' : ℝ) / 3) + (m' : ℝ) := by
      dsimp only [a₀]; rw [h3s, hq_eq']; push_cast; field_simp [h3k.ne']; ring
    rw [harg0, phiSawtooth_add_intCast]
    have hr_cases' : r' = 0 ∨ r' = 1 ∨ r' = 2 := by omega
    rcases hr_cases' with h0 | h1 | h2
    · have hs' : (if q % 3 = 1 then (-6 : ℝ) else 3) = 3 := by dsimp [r'] at h0; simp [h0]
      rw [h0, hs', phiSawtooth_eq_left (by simpa [h0] using ht_lo) (by simpa [h0] using ht_hi)]
      simp only [Int.cast_zero, zero_div, sub_zero, phiSawtooth_zero, mul_zero]
      rw [one_div, inv_pow]
      field_simp [h3k.ne']
      ring
    · have hs' : (if q % 3 = 1 then (-6 : ℝ) else 3) = -6 := by dsimp [r'] at h1; simp [h1]
      have ht_hi' : (3 : ℝ) ^ k * y - (m' : ℝ) ≤ 2 / 3 := by
        rw [h1] at ht_hi; push_cast at ht_hi; linarith
      rw [h1, hs', phiSawtooth_eq_mid (by simpa [h1] using ht_lo) ht_hi']
      simp only [Int.cast_one, phiSawtooth_one_third]
      rw [one_div, inv_pow]
      field_simp [h3k.ne']
      ring
    · have hs' : (if q % 3 = 1 then (-6 : ℝ) else 3) = 3 := by dsimp [r'] at h2; simp [h2]
      have ht_hi' : (3 : ℝ) ^ k * y - (m' : ℝ) ≤ 1 := by
        rw [h2] at ht_hi; push_cast at ht_hi; linarith
      rw [h2, hs', phiSawtooth_eq_right (by simpa [h2] using ht_lo) ht_hi']
      have h23 : ((2 : ℤ) : ℝ) / 3 = 2 / 3 := by norm_num
      rw [h23, phiSawtooth_two_thirds, one_div, inv_pow]
      field_simp [h3k.ne']
      ring
  have hu_mem : u ∈ Icc a₀ a₁ := ⟨hq_lo, (show u ≤ v by linarith).trans hq_hi⟩
  have hv_mem : v ∈ Icc a₀ a₁ := ⟨hq_lo.trans (show u ≤ v by linarith), hq_hi⟩
  change (Φk v - Φk u) / (v - u) = _
  rw [hlin v hv_mem, hlin u hu_mem]
  have hnum : (Φk a₀ + (v - a₀) * ((Φk a₁ - Φk a₀) / (a₁ - a₀))) -
      (Φk a₀ + (u - a₀) * ((Φk a₁ - Φk a₀) / (a₁ - a₀))) =
      (v - u) * ((Φk a₁ - Φk a₀) / (a₁ - a₀)) := by ring
  rw [hnum, mul_div_cancel_left₀ _ hvu_pos.ne', hslope]

/-- **Theorem 2.4 (``, part 2 — Billingsley's proof)**:
`kawamuraFun` does not have a finite derivative at any point `x : ℝ`. -/
theorem not_differentiableAt_kawamuraFun (x : ℝ) : ¬ DifferentiableAt ℝ kawamuraFun x := by
  intro hdiff
  let d : ℝ := deriv kawamuraFun x
  have hd : HasDerivAt kawamuraFun d x := hdiff.hasDerivAt
  let u : ℕ → ℝ := fun n ↦ (⌊(3 : ℝ) ^ n * x⌋ : ℝ) / (3 : ℝ) ^ n
  let v : ℕ → ℝ := fun n ↦ ((⌊(3 : ℝ) ^ n * x⌋ + 1 : ℤ) : ℝ) / (3 : ℝ) ^ n
  let s : ℕ → ℝ := fun n ↦ (kawamuraFun (v n) - kawamuraFun (u n)) / (v n - u n)
  have hu_le : ∀ n : ℕ, u n ≤ x := fun n ↦ by
    dsimp only [u]
    rw [div_le_iff₀ (by positivity)]
    have := Int.floor_le ((3 : ℝ) ^ n * x)
    linarith
  have hv_gt : ∀ n : ℕ, x < v n := fun n ↦ by
    dsimp only [v]
    rw [lt_div_iff₀ (by positivity), mul_comm x]; push_cast
    exact Int.lt_floor_add_one ((3 : ℝ) ^ n * x)
  have hvu_pos : ∀ n : ℕ, 0 < v n - u n := fun n ↦ sub_pos.mpr ((hu_le n).trans_lt (hv_gt n))
  have hvu_tend : Tendsto (fun n : ℕ ↦ v n - u n) atTop (nhds 0) := by
    have heq : (fun n : ℕ ↦ v n - u n) = fun n : ℕ ↦ (1 / 3 : ℝ) ^ n := by
      ext n; dsimp only [u, v]; push_cast; rw [← sub_div, add_sub_cancel_left, one_div_pow]
    rw [heq]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hu_tend : Tendsto u atTop (nhds x) := by
    have hlim : Tendsto (fun n : ℕ ↦ x - (v n - u n)) atTop (nhds (x - 0)) :=
      (tendsto_const_nhds (x := x)).sub hvu_tend
    rw [sub_zero] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds
      (fun n ↦ by linarith [hu_le n, hv_gt n]) hu_le
  have hv_tend : Tendsto v atTop (nhds x) := by
    have hlim : Tendsto (fun n : ℕ ↦ x + (v n - u n)) atTop (nhds (x + 0)) :=
      (tendsto_const_nhds (x := x)).add hvu_tend
    rw [add_zero] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n ↦ (hv_gt n).le) (fun n ↦ by linarith [hu_le n, hv_gt n])
  have hd_approx : ∀ ε > 0, ∃ δ > 0, ∀ y : ℝ, |y - x| < δ →
      |(kawamuraFun y - kawamuraFun x) - d * (y - x)| ≤ ε * |y - x| := by
    intro ε hε
    rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds] at hd
    obtain ⟨δ, hδ_pos, hδ⟩ := hd ε hε
    refine ⟨δ, hδ_pos, fun y hy ↦ ?_⟩
    rcases eq_or_ne y x with rfl | hyx
    · simp
    · have ht_ne : y - x ≠ 0 := sub_ne_zero.mpr hyx
      have ht_dist : dist (y - x) 0 < δ := by rwa [Real.dist_eq, sub_zero]
      have hsl := hδ ht_ne ht_dist
      rw [Real.dist_eq, smul_eq_mul, add_sub_cancel] at hsl
      have hyx_pos : 0 < |y - x| := abs_pos.mpr ht_ne
      have hmul := mul_le_mul_of_nonneg_left hsl.le hyx_pos.le
      have hid : |y - x| * |(y - x)⁻¹ * (kawamuraFun y - kawamuraFun x) - d| =
          |(kawamuraFun y - kawamuraFun x) - d * (y - x)| := by
        rw [← abs_mul]
        congr 1
        field_simp [ht_ne]
      rw [hid, mul_comm] at hmul
      rwa [mul_comm |y - x| ε, mul_comm (y - x) d] at hmul
  have hs_tend : Tendsto s atTop (nhds d) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := hd_approx (ε / 2) (half_pos hε)
    filter_upwards [hvu_tend.eventually (gt_mem_nhds hδ_pos)] with n hn
    have hxu_nonneg : 0 ≤ x - u n := sub_nonneg.mpr (hu_le n)
    have hvx_nonneg : 0 ≤ v n - x := sub_nonneg.mpr (hv_gt n).le
    have hxu_lt : |u n - x| < δ := by
      rw [abs_sub_comm, abs_of_nonneg hxu_nonneg]; linarith
    have hvx_lt : |v n - x| < δ := by
      rw [abs_of_nonneg hvx_nonneg]; linarith
    have h1 := hδ (v n) hvx_lt
    have h2 := hδ (u n) hxu_lt
    rw [abs_of_nonneg hvx_nonneg] at h1
    rw [abs_sub_comm (u n) x, abs_of_nonneg hxu_nonneg] at h2
    have hcomb : |(kawamuraFun (v n) - kawamuraFun (u n)) - d * (v n - u n)| ≤
        (ε / 2) * (v n - u n) := by
      calc |(kawamuraFun (v n) - kawamuraFun (u n)) - d * (v n - u n)|
          = |((kawamuraFun (v n) - kawamuraFun x) - d * (v n - x)) -
              ((kawamuraFun (u n) - kawamuraFun x) - d * (u n - x))| := by
            congr 1; ring
        _ ≤ |(kawamuraFun (v n) - kawamuraFun x) - d * (v n - x)| +
              |(kawamuraFun (u n) - kawamuraFun x) - d * (u n - x)| := abs_sub _ _
        _ ≤ (ε / 2) * (v n - x) + (ε / 2) * (x - u n) := add_le_add h1 h2
        _ = (ε / 2) * (v n - u n) := by ring
    rw [Real.dist_eq]
    dsimp only [s]
    have hdiv : |(kawamuraFun (v n) - kawamuraFun (u n)) / (v n - u n) - d| ≤ ε / 2 := by
      rw [div_sub' (hvu_pos n).ne', abs_div, abs_of_pos (hvu_pos n)]
      refine (div_le_iff₀ (hvu_pos n)).mpr ?_
      convert hcomb using 2; ring
    linarith
  have hs_diff_tend : Tendsto (fun n : ℕ ↦ s (n + 1) - s n) atTop (nhds 0) := by
    have hshift : Tendsto (fun n : ℕ ↦ s (n + 1)) atTop (nhds d) :=
      (tendsto_add_atTop_iff_nat 1).mpr hs_tend
    simpa using hshift.sub hs_tend
  have hs_diff_ge : ∀ n : ℕ, 3 ≤ |s (n + 1) - s n| := by
    intro n
    have hs_n : s n = ∑ k ∈ Finset.range n,
        if (⌊(3 : ℝ) ^ k * u n⌋ * 3 +
            ⌊(3 : ℝ) ^ (k + 1) * u n - (⌊(3 : ℝ) ^ k * u n⌋ : ℝ) * 3⌋) % 3 = 1
        then (-6 : ℝ) else 3 := by
      exact kawamuraFun_grid_diff_quot n ⌊(3 : ℝ) ^ n * x⌋
    have hs_n1 : s (n + 1) = ∑ k ∈ Finset.range (n + 1),
        if (⌊(3 : ℝ) ^ k * u (n + 1)⌋ * 3 +
            ⌊(3 : ℝ) ^ (k + 1) * u (n + 1) - (⌊(3 : ℝ) ^ k * u (n + 1)⌋ : ℝ) * 3⌋) % 3 = 1
        then (-6 : ℝ) else 3 := by
      exact kawamuraFun_grid_diff_quot (n + 1) ⌊(3 : ℝ) ^ (n + 1) * x⌋
    have hfl_eq : ∀ j : ℕ, j ≤ n → ⌊(3 : ℝ) ^ j * u (n + 1)⌋ = ⌊(3 : ℝ) ^ j * u n⌋ := by
      intro j hjn
      have h3j : (0 : ℝ) < (3 : ℝ) ^ j := by positivity
      have hun_le_un1 : u n ≤ u (n + 1) := by
        dsimp only [u]
        have h3n : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
        have h3s : (3 : ℝ) ^ (n + 1) = 3 * (3 : ℝ) ^ n := by ring
        have hle1 : (⌊(3 : ℝ) ^ n * x⌋ : ℝ) ≤ (3 : ℝ) ^ n * x := Int.floor_le _
        have hle1' : 3 * (⌊(3 : ℝ) ^ n * x⌋ : ℝ) ≤ (3 : ℝ) ^ (n + 1) * x := by
          rw [h3s]; linarith
        have hle2 : ((3 * ⌊(3 : ℝ) ^ n * x⌋ : ℤ) : ℝ) ≤ (⌊(3 : ℝ) ^ (n + 1) * x⌋ : ℝ) := by
          refine Int.cast_le.mpr (Int.le_floor.mpr ?_)
          push_cast; exact hle1'
        rw [div_le_div_iff₀ h3n (by positivity)]
        push_cast at hle2
        have hmul := mul_le_mul_of_nonneg_right hle2 h3n.le
        linarith [show (⌊(3 : ℝ) ^ n * x⌋ : ℝ) * (3 : ℝ) ^ (n + 1) =
          (3 * (⌊(3 : ℝ) ^ n * x⌋ : ℝ)) * (3 : ℝ) ^ n by rw [h3s]; ring]
      have hlt_x : (3 : ℝ) ^ j * u (n + 1) < (⌊(3 : ℝ) ^ j * x⌋ : ℝ) + 1 := by
        have h1 : (3 : ℝ) ^ j * u (n + 1) ≤ (3 : ℝ) ^ j * x :=
          mul_le_mul_of_nonneg_left (hu_le (n + 1)) h3j.le
        exact h1.trans_lt (Int.lt_floor_add_one _)
      have hle_un : ((⌊(3 : ℝ) ^ j * x⌋ : ℤ) : ℝ) ≤ (3 : ℝ) ^ j * u n := by
        have hpow_n : (3 : ℝ) ^ n = (3 : ℝ) ^ (n - j) * (3 : ℝ) ^ j := by
          rw [← pow_add, Nat.sub_add_cancel hjn]
        have hfl_j := Int.floor_le ((3 : ℝ) ^ j * x)
        have hle_fl : (3 : ℤ) ^ (n - j) * ⌊(3 : ℝ) ^ j * x⌋ ≤ ⌊(3 : ℝ) ^ n * x⌋ := by
          refine Int.le_floor.mpr ?_
          rw [hpow_n]; push_cast
          nlinarith [show (0 : ℝ) < (3 : ℝ) ^ (n - j) by positivity]
        have hcast : (((3 : ℤ) ^ (n - j) * ⌊(3 : ℝ) ^ j * x⌋ : ℤ) : ℝ) ≤ (⌊(3 : ℝ) ^ n * x⌋ : ℝ) :=
          Int.cast_le.mpr hle_fl
        simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at hcast
        dsimp only [u]
        rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_right hcast h3j.le
        linarith [show (⌊(3 : ℝ) ^ j * x⌋ : ℝ) * (3 : ℝ) ^ n =
          ((3 : ℝ) ^ (n - j) * (⌊(3 : ℝ) ^ j * x⌋ : ℝ)) * (3 : ℝ) ^ j by rw [hpow_n]; ring]
      have hfl_un : ⌊(3 : ℝ) ^ j * u n⌋ = ⌊(3 : ℝ) ^ j * x⌋ := by
        refine Int.floor_eq_iff.mpr ⟨hle_un, ?_⟩
        exact (mul_le_mul_of_nonneg_left hun_le_un1 h3j.le).trans_lt hlt_x
      have hfl_un1 : ⌊(3 : ℝ) ^ j * u (n + 1)⌋ = ⌊(3 : ℝ) ^ j * x⌋ := by
        refine Int.floor_eq_iff.mpr
          ⟨hle_un.trans (mul_le_mul_of_nonneg_left hun_le_un1 h3j.le), ?_⟩
        exact hlt_x
      rw [hfl_un1, hfl_un]
    have hfl_sub_eq : ∀ k ∈ Finset.range n,
        ⌊(3 : ℝ) ^ (k + 1) * u (n + 1) - (⌊(3 : ℝ) ^ k * u (n + 1)⌋ : ℝ) * 3⌋ =
        ⌊(3 : ℝ) ^ (k + 1) * u n - (⌊(3 : ℝ) ^ k * u n⌋ : ℝ) * 3⌋ := by
      intro k hk
      have hkn : k < n := Finset.mem_range.mp hk
      have hcast1 : (((⌊(3 : ℝ) ^ k * u (n + 1)⌋ * 3 : ℤ) : ℝ)) =
          (⌊(3 : ℝ) ^ k * u (n + 1)⌋ : ℝ) * 3 := by push_cast; ring
      have hcast2 : (((⌊(3 : ℝ) ^ k * u n⌋ * 3 : ℤ) : ℝ)) =
          (⌊(3 : ℝ) ^ k * u n⌋ : ℝ) * 3 := by push_cast; ring
      simp_rw [← hcast1, ← hcast2, Int.floor_sub_intCast,
        hfl_eq (k + 1) (by omega), hfl_eq k (by omega)]
    rw [hs_n1, Finset.sum_range_succ, hs_n]
    have hsum_eq : ∑ k ∈ Finset.range n,
        (if (⌊(3 : ℝ) ^ k * u (n + 1)⌋ * 3 +
            ⌊(3 : ℝ) ^ (k + 1) * u (n + 1) - (⌊(3 : ℝ) ^ k * u (n + 1)⌋ : ℝ) * 3⌋) % 3 = 1
          then (-6 : ℝ) else 3) =
        ∑ k ∈ Finset.range n,
          (if (⌊(3 : ℝ) ^ k * u n⌋ * 3 +
              ⌊(3 : ℝ) ^ (k + 1) * u n - (⌊(3 : ℝ) ^ k * u n⌋ : ℝ) * 3⌋) % 3 = 1
            then (-6 : ℝ) else 3) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      rw [hfl_sub_eq k hk, hfl_eq k (by omega)]
    rw [hsum_eq, add_sub_cancel_left]
    split_ifs <;> norm_num
  have hlim_abs : Tendsto (fun n : ℕ ↦ |s (n + 1) - s n|) atTop (nhds 0) := by
    simpa using hs_diff_tend.abs
  have hle0 : (3 : ℝ) ≤ 0 :=
    ge_of_tendsto' hlim_abs hs_diff_ge
  linarith

end ContinuityAndNowhereDifferentiability

end Papers.arxiv_2110_11555
