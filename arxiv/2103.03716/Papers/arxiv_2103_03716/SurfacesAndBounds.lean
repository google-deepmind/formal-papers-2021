module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Aldeghi, Florian Häse, Riley J.
   Hickman, Isaac Tamblyn, and Alán Aspuru-Guzik, "Golem: An algorithm for robust experiment and
   process optimization", arXiv:2103.03716 (v2), https://arxiv.org/abs/2103.03716, DOI:
   https://doi.org/10.1039/D1SC01545A. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Analytical Benchmark Surfaces, Input Laws, Boundary Bias, and Cumulative Regret

Formalizes the synthetic benchmark surfaces (`bertsimasPoly`, `bertsimasObj`, `cliff1D`,
`cliffObj`, `sine1D`, `sineObj`, `discreteBertsimasObj`, `discreteCliffObj`), exact derivatives
and joint interior stationary points (`exists_hasFDerivAt_bertsimasPoly_eq_zero`,
`exists_hasFDerivAt_cliffObj_eq_zero`, `exists_hasFDerivAt_sineObj_eq_zero`), discrete global
optimality (`discreteBertsimasObj_twenty_twenty_le`, `discreteCliffObj_five_five_le`), Table S1
input distributions (`reflectedGammaMeasure`, centered uniform support), infinite-sampling boundary
bias (`boundaryBias_eq_exterior_integral`, `exists_boundaryBias_nonzero_of_infinite_sampling`), and
cumulative robust regret (`cumulativeRobustRegret`, `normalizedRegret`) from SI Sections
S.2.A–S.2.C of Aldeghi et al. (`arXiv:2103.03716v2`). Continuous global minimality theorems live in
`Papers.arxiv_2103_03716.GlobalMinima`. All declarations live in `namespace Papers.arxiv_2103_03716`
under standard Lean axioms.
-/

public section

open MeasureTheory ProbabilityTheory Set Finset Real
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2103_03716

/-! ### Exact analytical benchmark functions (SI Section S.2.A, Table S1) -/

section BenchmarkFunctions

/-- The 2D nonconvex degree-6 Bertsimas polynomial (Bertsimas et al. 2009):
$f(x, y) = 2x^6 - 12.2x^5 + 21.2x^4 + 6.2x - 6.4x^3 - 4.7x^2 + y^6 - 11y^5 + 43.3y^4 - 10y
  - 74.8y^3 + 56.9y^2 - 4.1xy - 0.1y^2x^2 + 0.4y^2x + 0.4x^2y$. -/
@[expose] noncomputable def bertsimasPoly (x y : ℝ) : ℝ :=
  2 * x ^ 6 - (122 / 10) * x ^ 5 + (212 / 10) * x ^ 4 + (62 / 10) * x
    - (64 / 10) * x ^ 3 - (47 / 10) * x ^ 2
    + y ^ 6 - 11 * y ^ 5 + (433 / 10) * y ^ 4 - 10 * y
    - (748 / 10) * y ^ 3 + (569 / 10) * y ^ 2
    - (41 / 10) * x * y - (1 / 10) * y ^ 2 * x ^ 2
    + (4 / 10) * y ^ 2 * x + (4 / 10) * x ^ 2 * y

lemma bertsimasPoly_def (x y : ℝ) :
    bertsimasPoly x y =
      2 * x ^ 6 - (122 / 10) * x ^ 5 + (212 / 10) * x ^ 4 + (62 / 10) * x
        - (64 / 10) * x ^ 3 - (47 / 10) * x ^ 2
        + y ^ 6 - 11 * y ^ 5 + (433 / 10) * y ^ 4 - 10 * y
        - (748 / 10) * y ^ 3 + (569 / 10) * y ^ 2
        - (41 / 10) * x * y - (1 / 10) * y ^ 2 * x ^ 2
        + (4 / 10) * y ^ 2 * x + (4 / 10) * x ^ 2 * y := rfl

/-- Capped 2D Bertsimas benchmark objective $\min(f(x, y), 80)$. -/
@[expose] noncomputable def bertsimasObj (x y : ℝ) : ℝ := min (bertsimasPoly x y) 80

lemma bertsimasObj_def (x y : ℝ) : bertsimasObj x y = min (bertsimasPoly x y) 80 := rfl

/-- The capped Bertsimas benchmark objective never exceeds $80$. -/
lemma bertsimasObj_le_eighty (x y : ℝ) : bertsimasObj x y ≤ 80 := min_le_right _ _

/-- Exact evaluation of `bertsimasPoly` at the 1-decimal coordinate $(2.8, 4.0)$ reported in
`supplementary.tex:237`: $f(2.8, 4.0) = -20.794368 < 80$. -/
theorem bertsimasPoly_at_reported_min :
    bertsimasPoly (28 / 10) 4 = -(20794368 / 1000000) := by
  rw [bertsimasPoly_def]; norm_num

/-- Exact evaluation of `bertsimasObj` at $(2.8, 4.0)$: the upper cap at $80$ is inactive and
`bertsimasObj (2.8, 4.0) = -20.794368`. -/
theorem bertsimasObj_at_reported_min :
    bertsimasObj (28 / 10) 4 = -(20794368 / 1000000) := by
  rw [bertsimasObj_def, bertsimasPoly_at_reported_min]; exact min_eq_left (by norm_num)

/-- The 1-decimal point $(2.8, 4.0)$ reported in `supplementary.tex:237` is a rounded
approximation: at $(2.815, 4.009) \in [-1, 3.2] \times [-0.5, 4.4]$, `bertsimasObj` takes a
strictly lower value (approx. $-20.828845 < -20.794368$). -/
theorem bertsimasObj_lt_at_nearby :
    (2815 / 1000 : ℝ) ∈ Icc (-1 : ℝ) (32 / 10) ∧
      (4009 / 1000 : ℝ) ∈ Icc (-(5 / 10) : ℝ) (44 / 10) ∧
      bertsimasObj (2815 / 1000) (4009 / 1000) < bertsimasObj (28 / 10) 4 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [bertsimasObj_def, bertsimasObj_at_reported_min]
  have hval : bertsimasPoly (2815 / 1000) (4009 / 1000) < -(20828 / 1000) := by
    rw [bertsimasPoly_def]; norm_num
  exact (min_le_left _ _).trans_lt (hval.trans (by norm_num))

/-- Partial derivative with respect to $x$ of `bertsimasPoly` at $(x, y)$. -/
theorem hasDerivAt_bertsimasPoly_x (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ bertsimasPoly t y)
      (12 * x ^ 5 - 61 * x ^ 4 + (848 / 10) * x ^ 3 + (62 / 10) - (192 / 10) * x ^ 2 -
        (94 / 10) * x - (41 / 10) * y - (2 / 10) * y ^ 2 * x + (4 / 10) * y ^ 2 +
        (8 / 10) * x * y) x := by
  have hall := (((((((((((hasDerivAt_pow 6 x).const_mul (2 : ℝ)).sub
    ((hasDerivAt_pow 5 x).const_mul (122 / 10 : ℝ))).add
    ((hasDerivAt_pow 4 x).const_mul (212 / 10 : ℝ))).add
    ((hasDerivAt_id x).const_mul (62 / 10 : ℝ))).sub
    ((hasDerivAt_pow 3 x).const_mul (64 / 10 : ℝ))).sub
    ((hasDerivAt_pow 2 x).const_mul (47 / 10 : ℝ))).add_const
    (y ^ 6 - 11 * y ^ 5 + (433 / 10) * y ^ 4 - 10 * y - (748 / 10) * y ^ 3 +
      (569 / 10) * y ^ 2)).sub (((hasDerivAt_id x).mul_const y).const_mul (41 / 10 : ℝ))).sub
    (((hasDerivAt_pow 2 x).const_mul (y ^ 2)).const_mul (1 / 10 : ℝ))).add
    (((hasDerivAt_id x).const_mul (y ^ 2)).const_mul (4 / 10 : ℝ))).add
    (((hasDerivAt_pow 2 x).mul_const y).const_mul (4 / 10 : ℝ))
  convert hall using 1
  · ext t; simp [bertsimasPoly_def]; ring
  · ring

/-- Partial derivative with respect to $y$ of `bertsimasPoly` at $(x, y)$. -/
theorem hasDerivAt_bertsimasPoly_y (x y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ bertsimasPoly x s)
      (6 * y ^ 5 - 55 * y ^ 4 + (1732 / 10) * y ^ 3 - 10 - (2244 / 10) * y ^ 2 +
        (1138 / 10) * y - (41 / 10) * x - (2 / 10) * y * x ^ 2 + (8 / 10) * y * x +
        (4 / 10) * x ^ 2) y := by
  have hc := hasDerivAt_const y (2 * x ^ 6 - (122 / 10) * x ^ 5 + (212 / 10) * x ^ 4 +
    (62 / 10) * x - (64 / 10) * x ^ 3 - (47 / 10) * x ^ 2)
  have h1 := hc.add (hasDerivAt_pow 6 y)
  have h2 := h1.sub ((hasDerivAt_pow 5 y).const_mul (11 : ℝ))
  have h3 := h2.add ((hasDerivAt_pow 4 y).const_mul (433 / 10 : ℝ))
  have h4 := h3.sub ((hasDerivAt_id y).const_mul (10 : ℝ))
  have h5 := h4.sub ((hasDerivAt_pow 3 y).const_mul (748 / 10 : ℝ))
  have h6 := h5.add ((hasDerivAt_pow 2 y).const_mul (569 / 10 : ℝ))
  have h7 := h6.sub (((hasDerivAt_id y).const_mul x).const_mul (41 / 10 : ℝ))
  have h8 := h7.sub (((hasDerivAt_pow 2 y).mul_const (x ^ 2)).const_mul (1 / 10 : ℝ))
  have h9 := h8.add (((hasDerivAt_pow 2 y).mul_const x).const_mul (4 / 10 : ℝ))
  have hall := h9.add (((hasDerivAt_id y).const_mul (x ^ 2)).const_mul (4 / 10 : ℝ))
  convert hall using 1
  · ext s; simp [bertsimasPoly_def]; ring
  · ring

/-- Certified gradient-component sign change on $[2.815, 2.816] \times [4.008, 4.009]$ around the
true global minimum $(2.81527\dots, 4.00889\dots)$ of `bertsimasPoly`. -/
theorem bertsimasPoly_stationary_box_sign :
    (∀ y ∈ Icc (4008 / 1000 : ℝ) (4009 / 1000),
      ∃ t ∈ Ioo (2815 / 1000 : ℝ) (2816 / 1000), HasDerivAt (fun s ↦ bertsimasPoly s y) 0 t) ∧
      (∀ x ∈ Icc (2815 / 1000 : ℝ) (2816 / 1000),
        ∃ s ∈ Ioo (4008 / 1000 : ℝ) (4009 / 1000), HasDerivAt (fun t ↦ bertsimasPoly x t) 0 s) := by
  let dx : ℝ → ℝ → ℝ := fun x y ↦
    12 * x ^ 5 - 61 * x ^ 4 + (848 / 10) * x ^ 3 + (62 / 10) - (192 / 10) * x ^ 2 -
      (94 / 10) * x - (41 / 10) * y - (2 / 10) * y ^ 2 * x + (4 / 10) * y ^ 2 + (8 / 10) * x * y
  let dy : ℝ → ℝ → ℝ := fun x y ↦
    6 * y ^ 5 - 55 * y ^ 4 + (1732 / 10) * y ^ 3 - 10 - (2244 / 10) * y ^ 2 +
      (1138 / 10) * y - (41 / 10) * x - (2 / 10) * y * x ^ 2 + (8 / 10) * y * x + (4 / 10) * x ^ 2
  refine ⟨fun y hy ↦ ?_, fun x hx ↦ ?_⟩
  · have hsq1 : (4008 / 1000 : ℝ) ^ 2 ≤ y ^ 2 := by nlinarith [hy.1]
    have hsq2 : y ^ 2 ≤ (4009 / 1000 : ℝ) ^ 2 := by nlinarith [hy.1, hy.2]
    have hlo : dx (2815 / 1000) y < 0 := by
      dsimp [dx]
      have h0 : dx (2815 / 1000) (4008 / 1000) < 0 := by dsimp [dx]; norm_num
      linarith [hy.1, hy.2, hsq1, hsq2]
    have hhi : 0 < dx (2816 / 1000) y := by
      dsimp [dx]
      have h0 : 0 < dx (2816 / 1000) (4009 / 1000) := by dsimp [dx]; norm_num
      linarith [hy.1, hy.2, hsq1, hsq2]
    obtain ⟨t, ht, hdt⟩ := intermediate_value_Ioo (by norm_num : (2815 / 1000 : ℝ) ≤ 2816 / 1000)
      (by fun_prop : Continuous fun t ↦ dx t y).continuousOn ⟨hlo, hhi⟩
    exact ⟨t, ht, hdt ▸ hasDerivAt_bertsimasPoly_x t y⟩
  · have hsq1 : (2815 / 1000 : ℝ) ^ 2 ≤ x ^ 2 := by nlinarith [hx.1]
    have hsq2 : x ^ 2 ≤ (2816 / 1000 : ℝ) ^ 2 := by nlinarith [hx.1, hx.2]
    have hlo : dy x (4008 / 1000) < 0 := by
      dsimp [dy]
      have h0 : dy (2815 / 1000) (4008 / 1000) < 0 := by dsimp [dy]; norm_num
      linarith [hx.1, hx.2, hsq1, hsq2]
    have hhi : 0 < dy x (4009 / 1000) := by
      dsimp [dy]
      have h0 : 0 < dy (2816 / 1000) (4009 / 1000) := by dsimp [dy]; norm_num
      linarith [hx.1, hx.2, hsq1, hsq2]
    obtain ⟨s, hs, hds⟩ := intermediate_value_Ioo (by norm_num : (4008 / 1000 : ℝ) ≤ 4009 / 1000)
      (by fun_prop : Continuous fun s ↦ dy x s).continuousOn ⟨hlo, hhi⟩
    exact ⟨s, hs, hds ▸ hasDerivAt_bertsimasPoly_y x s⟩

/-- Joint 2D Fréchet derivative of `bertsimasPoly` on $\mathbb{R} \times \mathbb{R}$. -/
theorem hasFDerivAt_bertsimasPoly (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ bertsimasPoly q.1 q.2)
      ((12 * p.1 ^ 5 - 61 * p.1 ^ 4 + (848 / 10) * p.1 ^ 3 + (62 / 10) -
          (192 / 10) * p.1 ^ 2 - (94 / 10) * p.1 - (41 / 10) * p.2 -
          (2 / 10) * p.2 ^ 2 * p.1 + (4 / 10) * p.2 ^ 2 + (8 / 10) * p.1 * p.2) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (6 * p.2 ^ 5 - 55 * p.2 ^ 4 + (1732 / 10) * p.2 ^ 3 - 10 -
          (2244 / 10) * p.2 ^ 2 + (1138 / 10) * p.2 - (41 / 10) * p.1 -
          (2 / 10) * p.2 * p.1 ^ 2 + (8 / 10) * p.2 * p.1 + (4 / 10) * p.1 ^ 2) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have fx : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have fy : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hall := (((((((((((((((((fx.pow 6).const_mul (2 : ℝ)).sub
    ((fx.pow 5).const_mul (122 / 10 : ℝ))).add
    ((fx.pow 4).const_mul (212 / 10 : ℝ))).add
    (fx.const_mul (62 / 10 : ℝ))).sub
    ((fx.pow 3).const_mul (64 / 10 : ℝ))).sub
    ((fx.pow 2).const_mul (47 / 10 : ℝ))).add
    (fy.pow 6)).sub
    ((fy.pow 5).const_mul (11 : ℝ))).add
    ((fy.pow 4).const_mul (433 / 10 : ℝ))).sub
    (fy.const_mul (10 : ℝ))).sub
    ((fy.pow 3).const_mul (748 / 10 : ℝ))).add
    ((fy.pow 2).const_mul (569 / 10 : ℝ))).sub
    ((fx.mul fy).const_mul (41 / 10 : ℝ))).sub
    (((fy.pow 2).mul (fx.pow 2)).const_mul (1 / 10 : ℝ))).add
    (((fy.pow 2).mul fx).const_mul (4 / 10 : ℝ))).add
    (((fx.pow 2).mul fy).const_mul (4 / 10 : ℝ)))
  convert hall using 1
  · ext q; simp [bertsimasPoly_def]; ring
  · apply ContinuousLinearMap.ext; rintro ⟨u, v⟩; simp; ring

private lemma exists_lt_right_of_hasDerivAt_neg {g : ℝ → ℝ} {a b d : ℝ}
    (hab : a < b) (hd : HasDerivAt g d a) (hneg : d < 0) :
    ∃ t ∈ Ioo a b, g t < g a := by
  have h1 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), t⁻¹ * (g (a + t) - g a) < 0 := by
    have htend := hd.tendsto_slope_zero_right
    simpa [slope_def_field, div_eq_inv_mul] using htend.eventually (Iio_mem_nhds hneg)
  have h2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), t ∈ Ioo (0 : ℝ) (b - a) :=
    Ioo_mem_nhdsGT (sub_pos.mpr hab)
  obtain ⟨t, ht1, ht2⟩ := (h1.and h2).exists
  have hdiff : g (a + t) - g a < 0 := by
    have hmul := mul_lt_mul_of_pos_left ht1 ht2.1
    rw [mul_zero, ← mul_assoc, mul_inv_cancel₀ ht2.1.ne', one_mul] at hmul
    exact hmul
  exact ⟨a + t, ⟨by linarith [ht2.1], by linarith [ht2.2]⟩, by linarith⟩

private lemma exists_lt_left_of_hasDerivAt_pos {g : ℝ → ℝ} {a b d : ℝ}
    (hab : a < b) (hd : HasDerivAt g d b) (hpos : 0 < d) :
    ∃ t ∈ Ioo a b, g t < g b := by
  have hd_neg : HasDerivAt (fun s ↦ g (-s)) (-d) (-b) := by
    have hd' : HasDerivAt g d (-(-b)) := by simpa using hd
    convert hd'.comp (-b) (hasDerivAt_neg (-b)) using 1
    · ext s; simp
    · ring
  obtain ⟨s, hs, hlt⟩ :=
    exists_lt_right_of_hasDerivAt_neg (neg_lt_neg hab) hd_neg (neg_lt_zero.mpr hpos)
  exact ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by simpa using hlt⟩

private lemma hasDerivAt_bertsimas_zero_x_y {x y : ℝ}
    (hfd : HasFDerivAt (fun p : ℝ × ℝ ↦ bertsimasPoly p.1 p.2) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (x, y)) :
    HasDerivAt (fun s ↦ bertsimasPoly s y) 0 x ∧
      HasDerivAt (fun t ↦ bertsimasPoly x t) 0 y := by
  have hx : HasDerivAt (fun s ↦ bertsimasPoly s y) 0 x := by
    simpa [Function.comp_def] using (hfd.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) y x))).hasDerivAt
  have hy : HasDerivAt (fun t ↦ bertsimasPoly x t) 0 y := by
    simpa [Function.comp_def] using (hfd.comp y
      ((hasFDerivAt_const (𝕜 := ℝ) x y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y))).hasDerivAt
  exact ⟨hx, hy⟩

private lemma bertsimas_dx_shift (x0 y0 u v : ℝ) :
    12 * (x0 + u) ^ 5 - 61 * (x0 + u) ^ 4 + (848 / 10) * (x0 + u) ^ 3 + (62 / 10) -
      (192 / 10) * (x0 + u) ^ 2 - (94 / 10) * (x0 + u) - (41 / 10) * (y0 + v) -
      (2 / 10) * (y0 + v) ^ 2 * (x0 + u) + (4 / 10) * (y0 + v) ^ 2 +
      (8 / 10) * (x0 + u) * (y0 + v) =
    (12 * x0 ^ 5 - 61 * x0 ^ 4 + (848 / 10) * x0 ^ 3 + (62 / 10) - (192 / 10) * x0 ^ 2 -
        (94 / 10) * x0 - (41 / 10) * y0 - (2 / 10) * y0 ^ 2 * x0 + (4 / 10) * y0 ^ 2 +
        (8 / 10) * x0 * y0) +
      u * ((60 * x0 ^ 4 - 244 * x0 ^ 3 + (2544 / 10) * x0 ^ 2 - (384 / 10) * x0 - (94 / 10) -
          (2 / 10) * y0 ^ 2 + (8 / 10) * y0) +
        (120 * x0 ^ 3 - 366 * x0 ^ 2 + (2544 / 10) * x0 - (192 / 10)) * u +
        (120 * x0 ^ 2 - 244 * x0 + (848 / 10)) * u ^ 2 + (60 * x0 - 61) * u ^ 3 + 12 * u ^ 4) +
      (-(41 / 10) - (4 / 10) * x0 * y0 + (8 / 10) * y0 + (8 / 10) * x0) * v +
      (-(4 / 10) * y0 + (8 / 10)) * u * v + (-(2 / 10) * x0 + (4 / 10)) * v ^ 2 -
      (2 / 10) * u * v ^ 2 := by ring

private lemma bertsimas_dy_shift (x0 y0 u v : ℝ) :
    6 * (y0 + v) ^ 5 - 55 * (y0 + v) ^ 4 + (1732 / 10) * (y0 + v) ^ 3 - 10 -
      (2244 / 10) * (y0 + v) ^ 2 + (1138 / 10) * (y0 + v) - (41 / 10) * (x0 + u) -
      (2 / 10) * (y0 + v) * (x0 + u) ^ 2 + (8 / 10) * (y0 + v) * (x0 + u) +
      (4 / 10) * (x0 + u) ^ 2 =
    (6 * y0 ^ 5 - 55 * y0 ^ 4 + (1732 / 10) * y0 ^ 3 - 10 - (2244 / 10) * y0 ^ 2 +
        (1138 / 10) * y0 - (41 / 10) * x0 - (2 / 10) * y0 * x0 ^ 2 + (8 / 10) * y0 * x0 +
        (4 / 10) * x0 ^ 2) +
      v * ((30 * y0 ^ 4 - 220 * y0 ^ 3 + (5196 / 10) * y0 ^ 2 - (4488 / 10) * y0 + (1138 / 10) -
          (2 / 10) * x0 ^ 2 + (8 / 10) * x0) +
        (60 * y0 ^ 3 - 330 * y0 ^ 2 + (5196 / 10) * y0 - (2244 / 10)) * v +
        (60 * y0 ^ 2 - 220 * y0 + (1732 / 10)) * v ^ 2 + (30 * y0 - 55) * v ^ 3 + 6 * v ^ 4) +
      (-(41 / 10) - (4 / 10) * y0 * x0 + (8 / 10) * y0 + (8 / 10) * x0) * u +
      (-(4 / 10) * x0 + (8 / 10)) * u * v + (-(2 / 10) * y0 + (4 / 10)) * u ^ 2 -
      (2 / 10) * v * u ^ 2 := by ring

private lemma bertsimasPoly_dx_neg_left_strip {x y : ℝ}
    (hx1 : (281 / 100 : ℝ) ≤ x) (hx2 : x ≤ 2815 / 1000)
    (hy1 : (4 : ℝ) ≤ y) (hy2 : y ≤ 402 / 100) :
    12 * x ^ 5 - 61 * x ^ 4 + (848 / 10) * x ^ 3 + (62 / 10) - (192 / 10) * x ^ 2 -
      (94 / 10) * x - (41 / 10) * y - (2 / 10) * y ^ 2 * x + (4 / 10) * y ^ 2 +
      (8 / 10) * x * y < 0 := by
  let u : ℝ := x - 2815 / 1000
  let v : ℝ := y - 401 / 100
  have hu_le : u ≤ 0 := by dsimp [u]; linarith
  have hu_ge : -(5 / 1000 : ℝ) ≤ u := by dsimp [u]; linarith
  have hv_le : v ≤ 1 / 100 := by dsimp [v]; linarith
  have hv_ge : -(1 / 100 : ℝ) ≤ v := by dsimp [v]; linarith
  have hu2 : u ^ 2 ≤ (5 / 1000 : ℝ) ^ 2 := by nlinarith only [hu_le, hu_ge]
  have hu3 : -(5 / 1000 : ℝ) * (5 / 1000) ^ 2 ≤ u ^ 3 := by nlinarith only [hu_le, hu_ge, hu2]
  have hv2 : v ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by nlinarith only [hv_le, hv_ge]
  have h4 : 0 ≤ 12 * u ^ 4 := by positivity
  have hu_nonpos :
      u * ((60 * (2815 / 1000 : ℝ) ^ 4 - 244 * (2815 / 1000) ^ 3 +
          (2544 / 10) * (2815 / 1000) ^ 2 - (384 / 10) * (2815 / 1000) - (94 / 10) -
          (2 / 10) * (401 / 100) ^ 2 + (8 / 10) * (401 / 100)) +
        (120 * (2815 / 1000) ^ 3 - 366 * (2815 / 1000) ^ 2 + (2544 / 10) * (2815 / 1000) -
          (192 / 10)) * u +
        (120 * (2815 / 1000) ^ 2 - 244 * (2815 / 1000) + (848 / 10)) * u ^ 2 +
        (60 * (2815 / 1000) - 61) * u ^ 3 + 12 * u ^ 4) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hu_le (by nlinarith only [hu_le, hu_ge, hu2, hu3, h4])
  have hrem : (-(41 / 10) - (4 / 10) * (2815 / 1000 : ℝ) * (401 / 100) +
        (8 / 10) * (401 / 100) + (8 / 10) * (2815 / 1000)) * v +
      (-(4 / 10) * (401 / 100) + (8 / 10)) * u * v +
      (-(2 / 10) * (2815 / 1000) + (4 / 10)) * v ^ 2 - (2 / 10) * u * v ^ 2 < 4 / 100 := by
    nlinarith only [hu_le, hu_ge, hv_le, hv_ge, hv2]
  rw [show x = 2815 / 1000 + u by dsimp [u]; ring, show y = 401 / 100 + v by dsimp [v]; ring,
    bertsimas_dx_shift]
  linarith [hu_nonpos, hrem, show 12 * (2815 / 1000 : ℝ) ^ 5 - 61 * (2815 / 1000) ^ 4 +
    (848 / 10) * (2815 / 1000) ^ 3 + (62 / 10) - (192 / 10) * (2815 / 1000) ^ 2 -
    (94 / 10) * (2815 / 1000) - (41 / 10) * (401 / 100) -
    (2 / 10) * (401 / 100) ^ 2 * (2815 / 1000) + (4 / 10) * (401 / 100) ^ 2 +
    (8 / 10) * (2815 / 1000) * (401 / 100) < -(5 / 100) by norm_num]

private lemma bertsimasPoly_dx_pos_right_strip {x y : ℝ}
    (hx1 : (2816 / 1000 : ℝ) ≤ x) (hx2 : x ≤ 282 / 100)
    (hy1 : (4 : ℝ) ≤ y) (hy2 : y ≤ 402 / 100) :
    0 < 12 * x ^ 5 - 61 * x ^ 4 + (848 / 10) * x ^ 3 + (62 / 10) - (192 / 10) * x ^ 2 -
      (94 / 10) * x - (41 / 10) * y - (2 / 10) * y ^ 2 * x + (4 / 10) * y ^ 2 +
      (8 / 10) * x * y := by
  let u : ℝ := x - 2816 / 1000
  let v : ℝ := y - 401 / 100
  have hu_ge : 0 ≤ u := by dsimp [u]; linarith
  have hu_le : u ≤ 4 / 1000 := by dsimp [u]; linarith
  have hv_le : v ≤ 1 / 100 := by dsimp [v]; linarith
  have hv_ge : -(1 / 100 : ℝ) ≤ v := by dsimp [v]; linarith
  have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
  have hu3 : 0 ≤ u ^ 3 := pow_nonneg hu_ge 3
  have hv2 : v ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by nlinarith only [hv_le, hv_ge]
  have h4 : 0 ≤ 12 * u ^ 4 := by positivity
  have hu_nonneg :
      0 ≤ u * ((60 * (2816 / 1000 : ℝ) ^ 4 - 244 * (2816 / 1000) ^ 3 +
          (2544 / 10) * (2816 / 1000) ^ 2 - (384 / 10) * (2816 / 1000) - (94 / 10) -
          (2 / 10) * (401 / 100) ^ 2 + (8 / 10) * (401 / 100)) +
        (120 * (2816 / 1000) ^ 3 - 366 * (2816 / 1000) ^ 2 + (2544 / 10) * (2816 / 1000) -
          (192 / 10)) * u +
        (120 * (2816 / 1000) ^ 2 - 244 * (2816 / 1000) + (848 / 10)) * u ^ 2 +
        (60 * (2816 / 1000) - 61) * u ^ 3 + 12 * u ^ 4) :=
    mul_nonneg hu_ge (by nlinarith only [hu_ge, hu_le, hu2, hu3, h4])
  have hrem : -(4 / 100 : ℝ) < (-(41 / 10) - (4 / 10) * (2816 / 1000 : ℝ) * (401 / 100) +
        (8 / 10) * (401 / 100) + (8 / 10) * (2816 / 1000)) * v +
      (-(4 / 10) * (401 / 100) + (8 / 10)) * u * v +
      (-(2 / 10) * (2816 / 1000) + (4 / 10)) * v ^ 2 - (2 / 10) * u * v ^ 2 := by
    nlinarith only [hu_ge, hu_le, hv_le, hv_ge, hv2]
  rw [show x = 2816 / 1000 + u by dsimp [u]; ring, show y = 401 / 100 + v by dsimp [v]; ring,
    bertsimas_dx_shift]
  linarith [hu_nonneg, hrem, show (15 / 100 : ℝ) < 12 * (2816 / 1000 : ℝ) ^ 5 -
    61 * (2816 / 1000) ^ 4 + (848 / 10) * (2816 / 1000) ^ 3 + (62 / 10) -
    (192 / 10) * (2816 / 1000) ^ 2 - (94 / 10) * (2816 / 1000) - (41 / 10) * (401 / 100) -
    (2 / 10) * (401 / 100) ^ 2 * (2816 / 1000) + (4 / 10) * (401 / 100) ^ 2 +
    (8 / 10) * (2816 / 1000) * (401 / 100) by norm_num]

private lemma bertsimasPoly_dy_neg_bot_strip {x y : ℝ}
    (hx1 : (281 / 100 : ℝ) ≤ x) (hx2 : x ≤ 282 / 100)
    (hy1 : (4 : ℝ) ≤ y) (hy2 : y ≤ 4008 / 1000) :
    6 * y ^ 5 - 55 * y ^ 4 + (1732 / 10) * y ^ 3 - 10 - (2244 / 10) * y ^ 2 +
      (1138 / 10) * y - (41 / 10) * x - (2 / 10) * y * x ^ 2 + (8 / 10) * y * x +
      (4 / 10) * x ^ 2 < 0 := by
  let u : ℝ := x - 2815 / 1000
  let v : ℝ := y - 4008 / 1000
  have hv_le : v ≤ 0 := by dsimp [v]; linarith
  have hv_ge : -(8 / 1000 : ℝ) ≤ v := by dsimp [v]; linarith
  have hu_le : u ≤ 5 / 1000 := by dsimp [u]; linarith
  have hu_ge : -(5 / 1000 : ℝ) ≤ u := by dsimp [u]; linarith
  have hv2 : v ^ 2 ≤ (8 / 1000 : ℝ) ^ 2 := by nlinarith only [hv_le, hv_ge]
  have hv3 : -(8 / 1000 : ℝ) * (8 / 1000) ^ 2 ≤ v ^ 3 := by nlinarith only [hv_le, hv_ge, hv2]
  have hu2 : u ^ 2 ≤ (5 / 1000 : ℝ) ^ 2 := by nlinarith only [hu_le, hu_ge]
  have h4 : 0 ≤ 6 * v ^ 4 := by positivity
  have hv_nonpos :
      v * ((30 * (4008 / 1000 : ℝ) ^ 4 - 220 * (4008 / 1000) ^ 3 +
          (5196 / 10) * (4008 / 1000) ^ 2 - (4488 / 10) * (4008 / 1000) + (1138 / 10) -
          (2 / 10) * (2815 / 1000) ^ 2 + (8 / 10) * (2815 / 1000)) +
        (60 * (4008 / 1000) ^ 3 - 330 * (4008 / 1000) ^ 2 + (5196 / 10) * (4008 / 1000) -
          (2244 / 10)) * v +
        (60 * (4008 / 1000) ^ 2 - 220 * (4008 / 1000) + (1732 / 10)) * v ^ 2 +
        (30 * (4008 / 1000) - 55) * v ^ 3 + 6 * v ^ 4) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hv_le (by nlinarith only [hv_le, hv_ge, hv2, hv3, h4])
  have hrem : (-(41 / 10) - (4 / 10) * (4008 / 1000 : ℝ) * (2815 / 1000) +
        (8 / 10) * (4008 / 1000) + (8 / 10) * (2815 / 1000)) * u +
      (-(4 / 10) * (2815 / 1000) + (8 / 10)) * u * v +
      (-(2 / 10) * (4008 / 1000) + (4 / 10)) * u ^ 2 - (2 / 10) * v * u ^ 2 < 5 / 100 := by
    nlinarith only [hu_le, hu_ge, hv_le, hv_ge, hu2]
  rw [show x = 2815 / 1000 + u by dsimp [u]; ring, show y = 4008 / 1000 + v by dsimp [v]; ring,
    bertsimas_dy_shift]
  linarith [hv_nonpos, hrem, show 6 * (4008 / 1000 : ℝ) ^ 5 - 55 * (4008 / 1000) ^ 4 +
    (1732 / 10) * (4008 / 1000) ^ 3 - 10 - (2244 / 10) * (4008 / 1000) ^ 2 +
    (1138 / 10) * (4008 / 1000) - (41 / 10) * (2815 / 1000) -
    (2 / 10) * (4008 / 1000) * (2815 / 1000) ^ 2 +
    (8 / 10) * (4008 / 1000) * (2815 / 1000) + (4 / 10) * (2815 / 1000) ^ 2 < -(20 / 100) by
    norm_num]

private lemma bertsimasPoly_dy_pos_top_strip {x y : ℝ}
    (hx1 : (281 / 100 : ℝ) ≤ x) (hx2 : x ≤ 282 / 100)
    (hy1 : (4009 / 1000 : ℝ) ≤ y) (hy2 : y ≤ 402 / 100) :
    0 < 6 * y ^ 5 - 55 * y ^ 4 + (1732 / 10) * y ^ 3 - 10 - (2244 / 10) * y ^ 2 +
      (1138 / 10) * y - (41 / 10) * x - (2 / 10) * y * x ^ 2 + (8 / 10) * y * x +
      (4 / 10) * x ^ 2 := by
  let u : ℝ := x - 2815 / 1000
  let v : ℝ := y - 4009 / 1000
  have hv_ge : 0 ≤ v := by dsimp [v]; linarith
  have hv_le : v ≤ 11 / 1000 := by dsimp [v]; linarith
  have hu_le : u ≤ 5 / 1000 := by dsimp [u]; linarith
  have hu_ge : -(5 / 1000 : ℝ) ≤ u := by dsimp [u]; linarith
  have hv2 : 0 ≤ v ^ 2 := sq_nonneg v
  have hv3 : 0 ≤ v ^ 3 := pow_nonneg hv_ge 3
  have hu2 : u ^ 2 ≤ (5 / 1000 : ℝ) ^ 2 := by nlinarith only [hu_le, hu_ge]
  have h4 : 0 ≤ 6 * v ^ 4 := by positivity
  have hv_nonneg :
      0 ≤ v * ((30 * (4009 / 1000 : ℝ) ^ 4 - 220 * (4009 / 1000) ^ 3 +
          (5196 / 10) * (4009 / 1000) ^ 2 - (4488 / 10) * (4009 / 1000) + (1138 / 10) -
          (2 / 10) * (2815 / 1000) ^ 2 + (8 / 10) * (2815 / 1000)) +
        (60 * (4009 / 1000) ^ 3 - 330 * (4009 / 1000) ^ 2 + (5196 / 10) * (4009 / 1000) -
          (2244 / 10)) * v +
        (60 * (4009 / 1000) ^ 2 - 220 * (4009 / 1000) + (1732 / 10)) * v ^ 2 +
        (30 * (4009 / 1000) - 55) * v ^ 3 + 6 * v ^ 4) :=
    mul_nonneg hv_ge (by nlinarith only [hv_ge, hv_le, hv2, hv3, h4])
  have hrem : -(2 / 100 : ℝ) < (-(41 / 10) - (4 / 10) * (4009 / 1000 : ℝ) * (2815 / 1000) +
        (8 / 10) * (4009 / 1000) + (8 / 10) * (2815 / 1000)) * u +
      (-(4 / 10) * (2815 / 1000) + (8 / 10)) * u * v +
      (-(2 / 10) * (4009 / 1000) + (4 / 10)) * u ^ 2 - (2 / 10) * v * u ^ 2 := by
    nlinarith only [hu_le, hu_ge, hv_ge, hv_le, hu2]
  rw [show x = 2815 / 1000 + u by dsimp [u]; ring, show y = 4009 / 1000 + v by dsimp [v]; ring,
    bertsimas_dy_shift]
  linarith [hv_nonneg, hrem, show (25 / 1000 : ℝ) < 6 * (4009 / 1000 : ℝ) ^ 5 -
    55 * (4009 / 1000) ^ 4 + (1732 / 10) * (4009 / 1000) ^ 3 - 10 -
    (2244 / 10) * (4009 / 1000) ^ 2 + (1138 / 10) * (4009 / 1000) -
    (41 / 10) * (2815 / 1000) - (2 / 10) * (4009 / 1000) * (2815 / 1000) ^ 2 +
    (8 / 10) * (4009 / 1000) * (2815 / 1000) + (4 / 10) * (2815 / 1000) ^ 2 by norm_num]

/-- Joint 2D interior stationary point of `bertsimasPoly` in
$(2.815, 2.816) \times (4.008, 4.009)$: both partial derivatives and the full Fréchet
derivative vanish simultaneously at the same point $(x^*, y^*)$. -/
theorem exists_hasFDerivAt_bertsimasPoly_eq_zero :
    ∃ x ∈ Ioo (2815 / 1000 : ℝ) (2816 / 1000),
      ∃ y ∈ Ioo (4008 / 1000 : ℝ) (4009 / 1000),
        HasFDerivAt (fun p : ℝ × ℝ ↦ bertsimasPoly p.1 p.2) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (x, y) ∧
          HasDerivAt (fun s ↦ bertsimasPoly s y) 0 x ∧
          HasDerivAt (fun t ↦ bertsimasPoly x t) 0 y := by
  let R : Set (ℝ × ℝ) :=
    Icc (2815 / 1000 : ℝ) (2816 / 1000) ×ˢ Icc (4008 / 1000 : ℝ) (4009 / 1000)
  let f : ℝ × ℝ → ℝ := fun p ↦ bertsimasPoly p.1 p.2
  have hcomp : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hne : R.Nonempty := ⟨(2815 / 1000, 4008 / 1000), by norm_num, by norm_num⟩
  have hcont : ContinuousOn f R :=
    (continuous_iff_continuousAt.mpr fun p ↦
      (hasFDerivAt_bertsimasPoly p).continuousAt).continuousOn
  obtain ⟨⟨x, y⟩, hxy, hmin⟩ := hcomp.exists_isMinOn hne hcont
  have hx_mem : x ∈ Icc (2815 / 1000 : ℝ) (2816 / 1000) := hxy.1
  have hy_mem : y ∈ Icc (4008 / 1000 : ℝ) (4009 / 1000) := hxy.2
  have hx_ne_lo : x ≠ 2815 / 1000 := by
    intro hxeq
    have hd_neg := bertsimasPoly_dx_neg_left_strip (x := 2815 / 1000) (y := y)
      (by norm_num) le_rfl (by linarith [hy_mem.1]) (by linarith [hy_mem.2])
    obtain ⟨s, hs, hlt⟩ := exists_lt_right_of_hasDerivAt_neg
      (by norm_num : (2815 / 1000 : ℝ) < 2816 / 1000)
      (hasDerivAt_bertsimasPoly_x (2815 / 1000) y) hd_neg
    have hge := hmin (show (s, y) ∈ R from ⟨Ioo_subset_Icc_self hs, hy_mem⟩)
    dsimp [f] at hge; rw [hxeq] at hge; linarith
  have hx_ne_hi : x ≠ 2816 / 1000 := by
    intro hxeq
    have hd_pos := bertsimasPoly_dx_pos_right_strip (x := 2816 / 1000) (y := y)
      le_rfl (by norm_num) (by linarith [hy_mem.1]) (by linarith [hy_mem.2])
    obtain ⟨s, hs, hlt⟩ := exists_lt_left_of_hasDerivAt_pos
      (by norm_num : (2815 / 1000 : ℝ) < 2816 / 1000)
      (hasDerivAt_bertsimasPoly_x (2816 / 1000) y) hd_pos
    have hge := hmin (show (s, y) ∈ R from ⟨Ioo_subset_Icc_self hs, hy_mem⟩)
    dsimp [f] at hge; rw [hxeq] at hge; linarith
  have hy_ne_lo : y ≠ 4008 / 1000 := by
    intro hyeq
    have hd_neg := bertsimasPoly_dy_neg_bot_strip (x := x) (y := 4008 / 1000)
      (by linarith [hx_mem.1]) (by linarith [hx_mem.2]) (by norm_num) le_rfl
    obtain ⟨t, ht, hlt⟩ := exists_lt_right_of_hasDerivAt_neg
      (by norm_num : (4008 / 1000 : ℝ) < 4009 / 1000)
      (hasDerivAt_bertsimasPoly_y x (4008 / 1000)) hd_neg
    have hge := hmin (show (x, t) ∈ R from ⟨hx_mem, Ioo_subset_Icc_self ht⟩)
    dsimp [f] at hge; rw [hyeq] at hge; linarith
  have hy_ne_hi : y ≠ 4009 / 1000 := by
    intro hyeq
    have hd_pos := bertsimasPoly_dy_pos_top_strip (x := x) (y := 4009 / 1000)
      (by linarith [hx_mem.1]) (by linarith [hx_mem.2]) le_rfl (by norm_num)
    obtain ⟨t, ht, hlt⟩ := exists_lt_left_of_hasDerivAt_pos
      (by norm_num : (4008 / 1000 : ℝ) < 4009 / 1000)
      (hasDerivAt_bertsimasPoly_y x (4009 / 1000)) hd_pos
    have hge := hmin (show (x, t) ∈ R from ⟨hx_mem, Ioo_subset_Icc_self ht⟩)
    dsimp [f] at hge; rw [hyeq] at hge; linarith
  have hx_ioo : x ∈ Ioo (2815 / 1000 : ℝ) (2816 / 1000) :=
    ⟨lt_of_le_of_ne hx_mem.1 hx_ne_lo.symm, lt_of_le_of_ne hx_mem.2 hx_ne_hi⟩
  have hy_ioo : y ∈ Ioo (4008 / 1000 : ℝ) (4009 / 1000) :=
    ⟨lt_of_le_of_ne hy_mem.1 hy_ne_lo.symm, lt_of_le_of_ne hy_mem.2 hy_ne_hi⟩
  have hmem_open : (x, y) ∈ Ioo (2815 / 1000 : ℝ) (2816 / 1000) ×ˢ
      Ioo (4008 / 1000 : ℝ) (4009 / 1000) := ⟨hx_ioo, hy_ioo⟩
  have hloc : IsLocalMin f (x, y) := hmin.isLocalMin <|
    Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hmem_open)
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hfd : HasFDerivAt f (0 : (ℝ × ℝ) →L[ℝ] ℝ) (x, y) := by
    have h0 := hloc.hasFDerivAt_eq_zero (hasFDerivAt_bertsimasPoly (x, y))
    exact h0 ▸ hasFDerivAt_bertsimasPoly (x, y)
  exact ⟨x, hx_ioo, y, hy_ioo, hfd, hasDerivAt_bertsimas_zero_x_y hfd⟩

lemma bertsimasPoly_mem_box_of_hasDerivAt_zero {x y : ℝ}
    (hx1 : (281 / 100 : ℝ) ≤ x) (hx2 : x ≤ 282 / 100)
    (hy1 : (4 : ℝ) ≤ y) (hy2 : y ≤ 402 / 100)
    (hfd : HasFDerivAt (fun p : ℝ × ℝ ↦ bertsimasPoly p.1 p.2) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (x, y)) :
    x ∈ Ioo (2815 / 1000 : ℝ) (2816 / 1000) ∧
      y ∈ Ioo (4008 / 1000 : ℝ) (4009 / 1000) := by
  obtain ⟨hdx0, hdy0⟩ := hasDerivAt_bertsimas_zero_x_y hfd
  have hdx_eq := (hasDerivAt_bertsimasPoly_x x y).unique hdx0
  have hdy_eq := (hasDerivAt_bertsimasPoly_y x y).unique hdy0
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · by_contra hle; linarith [bertsimasPoly_dx_neg_left_strip hx1 (not_lt.mp hle) hy1 hy2]
  · by_contra hle; linarith [bertsimasPoly_dx_pos_right_strip (not_lt.mp hle) hx2 hy1 hy2]
  · by_contra hle; linarith [bertsimasPoly_dy_neg_bot_strip hx1 hx2 hy1 (not_lt.mp hle)]
  · by_contra hle; linarith [bertsimasPoly_dy_pos_top_strip hx1 hx2 (not_lt.mp hle) hy2]

/-- One-dimensional *Cliff* summand $\frac{10}{1 + 0.3 e^{6 x}} + 0.2 x^2$. -/
@[expose] noncomputable def cliff1D (x : ℝ) : ℝ :=
  10 / (1 + (3 / 10) * Real.exp (6 * x)) + (2 / 10) * x ^ 2

lemma cliff1D_def (x : ℝ) :
    cliff1D x = 10 / (1 + (3 / 10) * Real.exp (6 * x)) + (2 / 10) * x ^ 2 := rfl

/-- $D$-dimensional *Cliff* benchmark function
$f(\bm{x}) = \sum_{d=1}^D \mathrm{cliff}_{1D}(x_d)$. -/
@[expose] noncomputable def cliffObj {D : ℕ} (x : Fin D → ℝ) : ℝ := ∑ d : Fin D, cliff1D (x d)

lemma cliffObj_def {D : ℕ} (x : Fin D → ℝ) : cliffObj x = ∑ d : Fin D, cliff1D (x d) := rfl

private lemma cliff1D_denom_pos (x : ℝ) : 0 < 1 + (3 / 10 : ℝ) * Real.exp (6 * x) := by
  have := Real.exp_pos (6 * x); linarith

/-- The 1D Cliff function is strictly positive everywhere on $\mathbb{R}$. -/
theorem cliff1D_pos (x : ℝ) : 0 < cliff1D x := by
  rw [cliff1D_def]
  have h1 : 0 < 10 / (1 + (3 / 10 : ℝ) * Real.exp (6 * x)) :=
    div_pos (by norm_num) (cliff1D_denom_pos x)
  have h2 : 0 ≤ (2 / 10 : ℝ) * x ^ 2 := by positivity
  linarith

/-- Exact derivative of the 1D Cliff function:
$\mathrm{cliff}_{1D}'(x) = -\frac{18 e^{6x}}{(1 + 0.3 e^{6x})^2} + 0.4 x$. -/
theorem hasDerivAt_cliff1D (x : ℝ) :
    HasDerivAt cliff1D
      (-(18 * Real.exp (6 * x)) / (1 + (3 / 10) * Real.exp (6 * x)) ^ 2 + (4 / 10) * x) x := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (6 * t)) (Real.exp (6 * x) * 6) x := by
    simpa using ((hasDerivAt_id x).const_mul (6 : ℝ)).exp
  have hden := (hexp.const_mul (3 / 10 : ℝ)).const_add 1
  have hinv := (hasDerivAt_const x (10 : ℝ)).div hden (cliff1D_denom_pos x).ne'
  have hquad := (hasDerivAt_pow 2 x).const_mul (2 / 10 : ℝ)
  convert hinv.add hquad using 1
  · ext t; simp [cliff1D_def]
  · ring

private lemma cliff1D_deriv_rewrite (x e : ℝ) (he : 1 + (3 / 10 : ℝ) * e ≠ 0) :
    -(18 * e) / (1 + (3 / 10) * e) ^ 2 + (4 / 10) * x =
      (-(18 * e) + (4 / 10) * x * (1 + (3 / 10) * e) ^ 2) / (1 + (3 / 10) * e) ^ 2 := by
  rw [add_div, mul_div_cancel_right₀ _ (pow_ne_zero 2 he)]

private lemma exp_pow_lt_of_lt_pow {q : ℝ} {m k : ℕ} (hq : Real.exp 1 < q) {b : ℝ}
    (hb : 0 ≤ b) (hpow : q ^ m < b ^ k) : Real.exp ((m : ℝ) / k) < b := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [pow_zero] at hpow
    rcases eq_or_ne m 0 with rfl | hm
    · simp at hpow
    · have : 1 < q ^ m := one_lt_pow₀ (by linarith [Real.add_one_lt_exp one_ne_zero]) hm; linarith
  have h1 : (Real.exp ((m : ℝ) / k)) ^ k = Real.exp m := by
    rw [← Real.exp_nat_mul]; congr 1; field_simp
  have h2 : Real.exp m ≤ q ^ m := by
    rw [show (m : ℝ) = (m : ℕ) * 1 by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le hq.le m
  exact lt_of_pow_lt_pow_left₀ k hb (by linarith)

private lemma lt_exp_pow_of_pow_lt {q : ℝ} {m k : ℕ} (hq : q < Real.exp 1) (hq0 : 0 ≤ q)
    {a : ℝ} (hk : k ≠ 0) (hpow : a ^ k < q ^ m) : a < Real.exp ((m : ℝ) / k) := by
  have h1 : (Real.exp ((m : ℝ) / k)) ^ k = Real.exp m := by
    rw [← Real.exp_nat_mul]; congr 1; field_simp
  have h2 : q ^ m ≤ (Real.exp 1) ^ m := pow_le_pow_left₀ hq0 hq.le m
  have h3 : (Real.exp 1) ^ m = Real.exp m := by rw [← Real.exp_nat_mul, mul_one]
  exact lt_of_pow_lt_pow_left₀ k (Real.exp_pos _).le (by linarith)

/-- The derivative of the 1D Cliff function is strictly negative at $x = 1/2$. -/
theorem cliff1D_deriv_neg_at_half :
    -(18 * Real.exp (6 * (1 / 2 : ℝ))) / (1 + (3 / 10) * Real.exp (6 * (1 / 2 : ℝ))) ^ 2 +
      (4 / 10) * (1 / 2 : ℝ) < 0 := by
  have he3_lo : (20 : ℝ) < Real.exp (3 / 1 : ℝ) := by
    simpa using lt_exp_pow_of_pow_lt (m := 3) (k := 1) (a := 20) Real.exp_one_gt_d9
      (by norm_num) one_ne_zero (by norm_num)
  have he3_hi : Real.exp (3 / 1 : ℝ) < 21 := by
    simpa using exp_pow_lt_of_lt_pow (m := 3) (k := 1) (b := 21) Real.exp_one_lt_d9
      (by norm_num) (by norm_num)
  norm_num at he3_lo he3_hi
  rw [show (6 * (1 / 2 : ℝ)) = 3 by norm_num,
    cliff1D_deriv_rewrite (1 / 2) (Real.exp 3) (by linarith)]
  exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)

/-- The derivative of the 1D Cliff function is strictly positive at $x = 2$. -/
theorem cliff1D_deriv_pos_at_two :
    0 < -(18 * Real.exp (6 * (2 : ℝ))) / (1 + (3 / 10) * Real.exp (6 * (2 : ℝ))) ^ 2 +
      (4 / 10) * (2 : ℝ) := by
  have he12_lo : (1000 : ℝ) < Real.exp (12 / 1 : ℝ) := by
    simpa using lt_exp_pow_of_pow_lt (m := 12) (k := 1) (a := 1000) Real.exp_one_gt_d9
      (by norm_num) one_ne_zero (by norm_num)
  norm_num at he12_lo
  rw [show (6 * (2 : ℝ)) = 12 by norm_num, cliff1D_deriv_rewrite 2 (Real.exp 12) (by linarith)]
  exact div_pos (by nlinarith) (by positivity)

/-- Tight interior stationary-point localization for `cliff1D` inside
$(37/36, 31/30) \subseteq (1.0277, 1.0334)$ around the reported optimum $x^* \approx 1.02874$. -/
theorem exists_hasDerivAt_cliff1D_eq_zero_tight :
    ∃ x ∈ Ioo (37 / 36 : ℝ) (31 / 30), HasDerivAt cliff1D 0 x := by
  let d : ℝ → ℝ :=
    fun x ↦ -(18 * Real.exp (6 * x)) / (1 + (3 / 10) * Real.exp (6 * x)) ^ 2 + (4 / 10) * x
  have hcont : Continuous d := by
    refine Continuous.add ?_ (continuous_const.mul continuous_id)
    exact Continuous.div (Continuous.neg (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))))
      ((continuous_const.add (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).pow 2)
      fun x ↦ pow_ne_zero 2 (cliff1D_denom_pos x).ne'
  have hlo : d (37 / 36) < 0 := by
    have he_hi : Real.exp (37 / 6 : ℝ) < 477 := by
      simpa using exp_pow_lt_of_lt_pow (m := 37) (k := 6) Real.exp_one_lt_d9 (by norm_num)
        (by norm_num)
    have he_lo : (400 : ℝ) < Real.exp (37 / 6 : ℝ) := by
      simpa using lt_exp_pow_of_pow_lt (m := 37) (k := 6) Real.exp_one_gt_d9 (by norm_num)
        (by norm_num) (by norm_num)
    dsimp [d]; rw [show (6 * (37 / 36 : ℝ)) = 37 / 6 by norm_num,
      cliff1D_deriv_rewrite (37 / 36) (Real.exp (37 / 6)) (by linarith)]
    exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
  have hhi : 0 < d (31 / 30) := by
    have he_lo : (490 : ℝ) < Real.exp (31 / 5 : ℝ) := by
      simpa using lt_exp_pow_of_pow_lt (m := 31) (k := 5) Real.exp_one_gt_d9 (by norm_num)
        (by norm_num) (by norm_num)
    dsimp [d]; rw [show (6 * (31 / 30 : ℝ)) = 31 / 5 by norm_num,
      cliff1D_deriv_rewrite (31 / 30) (Real.exp (31 / 5)) (by linarith)]
    exact div_pos (by nlinarith) (by positivity)
  obtain ⟨x, hx, hdx⟩ :=
    intermediate_value_Ioo (by norm_num : (37 / 36 : ℝ) ≤ 31 / 30) hcont.continuousOn ⟨hlo, hhi⟩
  exact ⟨x, hx, hdx ▸ hasDerivAt_cliff1D x⟩

/-- By the intermediate value theorem applied to $\mathrm{cliff}_{1D}'$, the 1D Cliff function
has an interior stationary point $x^* \in (1/2, 2)$. -/
theorem exists_hasDerivAt_cliff1D_eq_zero :
    ∃ x ∈ Ioo (1 / 2 : ℝ) 2, HasDerivAt cliff1D 0 x := by
  obtain ⟨x, hx, hdx⟩ := exists_hasDerivAt_cliff1D_eq_zero_tight
  exact ⟨x, ⟨by linarith [hx.1], by linarith [hx.2]⟩, hdx⟩

/-- Multivariate Fréchet derivative of `cliffObj` on $\mathbb{R}^D$. -/
theorem hasFDerivAt_cliffObj {D : ℕ} (x : Fin D → ℝ) :
    HasFDerivAt cliffObj
      (∑ d : Fin D,
        ((-(18 * Real.exp (6 * x d)) / (1 + (3 / 10) * Real.exp (6 * x d)) ^ 2 +
          (4 / 10) * x d) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin D ↦ ℝ) d)) x := by
  let proj : Fin D → (Fin D → ℝ) →L[ℝ] ℝ :=
    fun d ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin D ↦ ℝ) d
  have hterm : ∀ d ∈ (Finset.univ : Finset (Fin D)), HasFDerivAt (fun y : Fin D → ℝ ↦ cliff1D (y d))
      ((-(18 * Real.exp (6 * x d)) / (1 + (3 / 10) * Real.exp (6 * x d)) ^ 2 +
        (4 / 10) * x d) • proj d) x := fun d _ ↦ by
    have hcomp : HasFDerivAt (cliff1D ∘ fun y : Fin D → ℝ ↦ (proj d) y) _ x :=
      (hasDerivAt_cliff1D (x d)).comp_hasFDerivAt x (proj d).hasFDerivAt
    exact hcomp
  convert HasFDerivAt.sum hterm using 1; ext y; simp [cliffObj_def]

/-- Existence of an interior stationary point $\bm{x}^* \in (0, 5)^D$ of `cliffObj` where
`HasFDerivAt cliffObj 0 x*`. -/
theorem exists_hasFDerivAt_cliffObj_eq_zero (D : ℕ) :
    ∃ x ∈ Set.pi Set.univ (fun _ : Fin D ↦ Ioo (0 : ℝ) 5),
      HasFDerivAt cliffObj (0 : (Fin D → ℝ) →L[ℝ] ℝ) x := by
  obtain ⟨x₀, hx₀, hd⟩ := exists_hasDerivAt_cliff1D_eq_zero_tight
  refine ⟨fun _ ↦ x₀, fun _ _ ↦ ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩, ?_⟩
  have heq := (hasDerivAt_cliff1D x₀).unique hd
  convert hasFDerivAt_cliffObj (fun _ : Fin D ↦ x₀) using 1
  simp [heq]

/-- One-dimensional *Sine* summand $\sin(2 \pi x^2) + x^2 + 0.2 x$. -/
@[expose] noncomputable def sine1D (x : ℝ) : ℝ :=
  Real.sin (2 * Real.pi * x ^ 2) + x ^ 2 + (2 / 10) * x

lemma sine1D_def (x : ℝ) : sine1D x = Real.sin (2 * Real.pi * x ^ 2) + x ^ 2 + (2 / 10) * x := rfl

/-- $D$-dimensional *Sine* benchmark function $f(\bm{x}) = \sum_{d=1}^D \mathrm{sine}_{1D}(x_d)$. -/
@[expose] noncomputable def sineObj {D : ℕ} (x : Fin D → ℝ) : ℝ := ∑ d : Fin D, sine1D (x d)

lemma sineObj_def {D : ℕ} (x : Fin D → ℝ) : sineObj x = ∑ d : Fin D, sine1D (x d) := rfl

/-- Exact derivative of the 1D Sine benchmark function:
$\mathrm{sine}_{1D}'(x) = 4 \pi x \cos(2 \pi x^2) + 2 x + 0.2$. -/
theorem hasDerivAt_sine1D (x : ℝ) :
    HasDerivAt sine1D (4 * Real.pi * x * Real.cos (2 * Real.pi * x ^ 2) + 2 * x + 2 / 10) x := by
  have harg : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t ^ 2) (4 * Real.pi * x) x := by
    convert (hasDerivAt_pow 2 x).const_mul (2 * Real.pi) using 1; ring
  have hsum := (harg.sin.add (by simpa using hasDerivAt_pow 2 x)).add
    (by simpa using (hasDerivAt_id x).const_mul (2 / 10 : ℝ))
  convert hsum using 1
  · ext t; simp [sine1D_def]
  · ring

/-- Exact evaluation of `sine1D` at $x = -\sqrt{3/4}$, showing it takes the value
$-1/4 - 0.2\sqrt{3/4}$. -/
theorem sine1D_at_neg_sqrt_three_fourths :
    sine1D (-Real.sqrt (3 / 4)) = -(1 / 4) - (2 / 10) * Real.sqrt (3 / 4) := by
  rw [sine1D_def, show (-Real.sqrt (3 / 4 : ℝ)) ^ 2 =
    3 / 4 by rw [neg_sq, Real.sq_sqrt (by norm_num)]]
  have hsin : Real.sin (2 * Real.pi * (3 / 4)) = -1 := by
    rw [show 2 * Real.pi * (3 / 4 : ℝ) = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
  rw [hsin]; ring

/-- Tight localization of the interior global minimum / stationary point of `sine1D` inside
$(-0.854, -0.852)$ around the reported optimum $x^* \approx -0.85297$ (`supplementary.tex:237`). -/
theorem exists_hasDerivAt_sine1D_eq_zero_near :
    ∃ x ∈ Ioo (-(854 / 1000) : ℝ) (-(852 / 1000)), HasDerivAt sine1D 0 x := by
  let d : ℝ → ℝ := fun x ↦ 4 * Real.pi * x * Real.cos (2 * Real.pi * x ^ 2) + 2 * x + 2 / 10
  have hcos_eq : ∀ u : ℝ, Real.cos (3 * Real.pi / 2 - u) = -Real.sin u := fun u ↦ by
    rw [show 3 * Real.pi / 2 - u = (Real.pi / 2 - u) + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_two_sub]
  have hpi_lo := Real.pi_gt_d4
  have hpi_hi := Real.pi_lt_d4
  have hlo : d (-(854 / 1000)) < 0 := by
    let u : ℝ := (3 / 2 - 2 * (854 / 1000 : ℝ) ^ 2) * Real.pi
    have hu_pos : 0 < u := by dsimp [u]; nlinarith
    have hsin_lt : Real.sin u < u := Real.sin_lt hu_pos
    have hcos : Real.cos (2 * Real.pi * (-(854 / 1000 : ℝ)) ^ 2) = -Real.sin u := by
      rw [show 2 * Real.pi * (-(854 / 1000 : ℝ)) ^ 2 = 3 * Real.pi / 2 - u by dsimp [u]; ring]
      exact hcos_eq u
    dsimp [d]; rw [hcos]
    have hpi_sq : Real.pi ^ 2 < 3.1416 ^ 2 := by nlinarith
    have hmain : 4 * Real.pi * (854 / 1000 : ℝ) * Real.sin u < 4 * Real.pi * (854 / 1000) * u :=
      mul_lt_mul_of_pos_left hsin_lt (by positivity)
    have hu_bound : 4 * Real.pi * (854 / 1000 : ℝ) * u < 14 / 10 := by
      dsimp [u]
      rw [show 4 * Real.pi * (854 / 1000 : ℝ) * ((3 / 2 - 2 * (854 / 1000 : ℝ) ^ 2) * Real.pi) =
        (4 * (854 / 1000) * (3 / 2 - 2 * (854 / 1000) ^ 2)) * Real.pi ^ 2 by ring]; nlinarith
    linarith
  have hhi : 0 < d (-(852 / 1000)) := by
    let u : ℝ := (3 / 2 - 2 * (852 / 1000 : ℝ) ^ 2) * Real.pi
    have hu_pos : 0 < u := by dsimp [u]; nlinarith
    have hu_bounds : (151 : ℝ) / 1000 < u ∧ u < 152 / 1000 := by
      dsimp [u]; constructor <;> nlinarith
    have hsin_gt := Real.sin_gt_sub_cube hu_pos
    have hsin_lo : (15 / 100 : ℝ) < Real.sin u := by
      have hu3 : u ^ 3 < (152 / 1000 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ hu_bounds.2 hu_pos.le (by norm_num)
      linarith [hu_bounds.1]
    have hcos : Real.cos (2 * Real.pi * (-(852 / 1000 : ℝ)) ^ 2) = -Real.sin u := by
      rw [show 2 * Real.pi * (-(852 / 1000 : ℝ)) ^ 2 = 3 * Real.pi / 2 - u by dsimp [u]; ring]
      exact hcos_eq u
    dsimp [d]; rw [hcos]
    have hprod : 4 * 3.1415 * (852 / 1000 : ℝ) * (15 / 100) <
        4 * Real.pi * (852 / 1000 : ℝ) * Real.sin u := by
      have : (4 * 3.1415 * (852 / 1000 : ℝ)) < 4 * Real.pi * (852 / 1000 : ℝ) := by linarith
      nlinarith
    linarith
  obtain ⟨x, hx, hdx⟩ := intermediate_value_Ioo (by norm_num : -(854 / 1000 : ℝ) ≤ -(852 / 1000))
    (by fun_prop : Continuous d).continuousOn ⟨hlo, hhi⟩
  exact ⟨x, hx, hdx ▸ hasDerivAt_sine1D x⟩

/-- The 1D Sine benchmark function has an interior stationary point
$x^* \in (-\sqrt{3/4}, -\sqrt{1/2})$. -/
theorem exists_hasDerivAt_sine1D_eq_zero :
    ∃ x ∈ Ioo (-Real.sqrt (3 / 4)) (-Real.sqrt (1 / 2)), HasDerivAt sine1D 0 x := by
  obtain ⟨x, hx, hdx⟩ := exists_hasDerivAt_sine1D_eq_zero_near
  have h1 : -Real.sqrt (3 / 4 : ℝ) < -(854 / 1000 : ℝ) := by
    rw [neg_lt_neg_iff, Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : -(852 / 1000 : ℝ) < -Real.sqrt (1 / 2 : ℝ) := by
    rw [neg_lt_neg_iff, Real.sqrt_lt' (by norm_num)]; norm_num
  exact ⟨x, ⟨h1.trans hx.1, hx.2.trans h2⟩, hdx⟩

/-- Multivariate Fréchet derivative of `sineObj` on $\mathbb{R}^D$. -/
theorem hasFDerivAt_sineObj {D : ℕ} (x : Fin D → ℝ) :
    HasFDerivAt sineObj
      (∑ d : Fin D,
        ((4 * Real.pi * x d * Real.cos (2 * Real.pi * (x d) ^ 2) + 2 * x d + 2 / 10) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin D ↦ ℝ) d)) x := by
  let proj : Fin D → (Fin D → ℝ) →L[ℝ] ℝ :=
    fun d ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin D ↦ ℝ) d
  have hterm : ∀ d ∈ (Finset.univ : Finset (Fin D)), HasFDerivAt (fun y : Fin D → ℝ ↦ sine1D (y d))
      ((4 * Real.pi * x d * Real.cos (2 * Real.pi * (x d) ^ 2) + 2 * x d + 2 / 10) • proj d) x :=
    fun d _ ↦ by
      have hcomp : HasFDerivAt (sine1D ∘ fun y : Fin D → ℝ ↦ (proj d) y) _ x :=
        (hasDerivAt_sine1D (x d)).comp_hasFDerivAt x (proj d).hasFDerivAt
      exact hcomp
  convert HasFDerivAt.sum hterm using 1; ext y; simp [sineObj_def]

/-- Existence of an interior stationary point $\bm{x}^* \in (-1, 1)^D$ of `sineObj` where
`HasFDerivAt sineObj 0 x*`. -/
theorem exists_hasFDerivAt_sineObj_eq_zero (D : ℕ) :
    ∃ x ∈ Set.pi Set.univ (fun _ : Fin D ↦ Ioo (-1 : ℝ) 1),
      HasFDerivAt sineObj (0 : (Fin D → ℝ) →L[ℝ] ℝ) x := by
  obtain ⟨x₀, hx₀, hd⟩ := exists_hasDerivAt_sine1D_eq_zero_near
  refine ⟨fun _ ↦ x₀, fun _ _ ↦ ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩, ?_⟩
  have heq := (hasDerivAt_sine1D x₀).unique hd
  convert hasFDerivAt_sineObj (fun _ : Fin D ↦ x₀) using 1
  simp [heq]

/-- Affine coordinate discretization mapping grid index $n \in \{1, \dots, 22\}$ onto $[a, b]$. -/
@[expose] noncomputable def discretizeCoord (a b : ℝ) (n : ℕ) : ℝ :=
  a + ((n : ℝ) - 1) / 21 * (b - a)

@[simp] lemma discretizeCoord_one (a b : ℝ) : discretizeCoord a b 1 = a := by simp [discretizeCoord]

@[simp] lemma discretizeCoord_twentytwo (a b : ℝ) : discretizeCoord a b 22 = b := by
  simp [discretizeCoord]; ring

/-- Discrete *Cliff* benchmark objective on $\{1, \dots, 22\}^2$ scaled to $[0, 5]^2$. -/
@[expose] noncomputable def discreteCliffObj (x y : ℕ) : ℝ :=
  cliff1D (discretizeCoord 0 5 x) + cliff1D (discretizeCoord 0 5 y)

lemma discreteCliffObj_def (x y : ℕ) :
    discreteCliffObj x y = cliff1D (discretizeCoord 0 5 x) + cliff1D (discretizeCoord 0 5 y) := rfl

/-- Discrete *Bertsimas* benchmark objective on $\{1, \dots, 22\}^2$ scaled to
$[-1, 3.2] \times [-0.5, 4.4]$. -/
@[expose] noncomputable def discreteBertsimasObj (x y : ℕ) : ℝ :=
  bertsimasObj (discretizeCoord (-1) (32 / 10) x) (discretizeCoord (-5 / 10) (44 / 10) y)

lemma discreteBertsimasObj_def (x y : ℕ) :
    discreteBertsimasObj x y =
      bertsimasObj (discretizeCoord (-1) (32 / 10) x) (discretizeCoord (-5 / 10) (44 / 10) y) := rfl

/-- At grid index $x = 20$ on $[-1, 3.2]$, the discretized $x$-coordinate equals $2.8$ exactly. -/
theorem discretizeCoord_bertsimas_x_twenty : discretizeCoord (-1) (32 / 10) 20 = 28 / 10 := by
  unfold discretizeCoord; norm_num

/-- Exact evaluation of `discreteBertsimasObj` at grid point $(20, 20)$. -/
theorem discreteBertsimasObj_at_twenty_twenty :
    discreteBertsimasObj 20 20 = bertsimasObj (28 / 10) (118 / 30) := by
  unfold discreteBertsimasObj discretizeCoord; norm_num

/-- At grid index $5$ on $[0, 5]$, the discretized coordinate equals $20/21$. -/
theorem discretizeCoord_cliff_five : discretizeCoord 0 5 5 = 20 / 21 := by
  unfold discretizeCoord; norm_num

private def bertsimasPolyScaled (u v : ℤ) : ℤ :=
  (((((20 * u - 3660) * u + 190800) * u - 1728000) * u - 38070000) * u + 1506600000) * u
    + (((((10 * v - 3300) * v + 389700) * v - 20196000) * v + 460890000) * v - 2430000000) * v
    - 33210000 * u * v - 900 * u ^ 2 * v ^ 2 + 108000 * u * v ^ 2 + 108000 * u ^ 2 * v

private lemma bertsimasPoly_eq_scaled (u v : ℤ) :
    bertsimasPoly ((u : ℝ) / 30) ((v : ℝ) / 30) =
      (bertsimasPolyScaled u v : ℝ) / (10 * 30 ^ 6) := by
  simp only [bertsimasPoly_def, bertsimasPolyScaled]; push_cast; ring

private lemma discretizeCoord_bertsimas_x_eq (n : ℕ) :
    discretizeCoord (-1) (32 / 10) n = (((6 * (n : ℤ) - 36 : ℤ) : ℝ) / 30) := by
  unfold discretizeCoord; push_cast; ring

private lemma discretizeCoord_bertsimas_y_eq (n : ℕ) :
    discretizeCoord (-5 / 10) (44 / 10) n = (((7 * (n : ℤ) - 22 : ℤ) : ℝ) / 30) := by
  unfold discretizeCoord; push_cast; ring

private def checkBertsimasGridMin : Bool :=
  (List.range 22).all fun i ↦ (List.range 22).all fun j ↦
    bertsimasPolyScaled 84 118 ≤
      min (bertsimasPolyScaled (6 * ((i : ℤ) + 1) - 36) (7 * ((j : ℤ) + 1) - 22))
        (80 * 10 * 30 ^ 6)

private lemma checkBertsimasGridMin_eq_true : checkBertsimasGridMin = true := by decide

/-- **Global optimality on the $22 \times 22$ Discrete Bertsimas grid (`supplementary.tex:239`)**:
$(20, 20)$ achieves the global minimum of `discreteBertsimasObj` over all $(x,
  y) \in \{1,\dots,22\}^2$. -/
theorem discreteBertsimasObj_twenty_twenty_le {x y : ℕ} (hx1 : 1 ≤ x) (hx22 : x ≤ 22)
    (hy1 : 1 ≤ y) (hy22 : y ≤ 22) :
    discreteBertsimasObj 20 20 ≤ discreteBertsimasObj x y := by
  have hdec := List.all_eq_true.mp (List.all_eq_true.mp checkBertsimasGridMin_eq_true (x - 1)
    (List.mem_range.mpr (by omega))) (y - 1) (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq, show (((x - 1 : ℕ) : ℤ) + 1) = (x : ℤ) by omega,
    show (((y - 1 : ℕ) : ℤ) + 1) = (y : ℤ) by omega] at hdec
  have hreal : (bertsimasPolyScaled 84 118 : ℝ) ≤
      min (bertsimasPolyScaled (6 * (x : ℤ) - 36) (7 * (y : ℤ) - 22) : ℝ)
        ((80 * 10 * 30 ^ 6 : ℤ) : ℝ) := by exact_mod_cast hdec
  have hpos : (0 : ℝ) < 10 * 30 ^ 6 := by positivity
  rcases le_min_iff.mp hreal with ⟨h1, h2⟩
  have hdiv : (bertsimasPolyScaled 84 118 : ℝ) / (10 * 30 ^ 6) ≤
      min ((bertsimasPolyScaled (6 * (x : ℤ) - 36) (7 * (y : ℤ) - 22) : ℝ) / (10 * 30 ^ 6)) 80 := by
    refine le_min (div_le_div_of_nonneg_right h1 hpos.le) ((div_le_iff₀ hpos).mpr ?_)
    have : ((80 * 10 * 30 ^ 6 : ℤ) : ℝ) = 80 * (10 * 30 ^ 6) := by norm_num
    linarith
  rw [discreteBertsimasObj_def, discreteBertsimasObj_def, discretizeCoord_bertsimas_x_eq 20,
    discretizeCoord_bertsimas_y_eq 20, discretizeCoord_bertsimas_x_eq x,
    discretizeCoord_bertsimas_y_eq y, show (((6 * ((20 : ℕ) : ℤ) - 36 : ℤ) : ℝ)) = 84 by norm_num,
    show (((7 * ((20 : ℕ) : ℤ) - 22 : ℤ) : ℝ)) = 118 by norm_num, bertsimasObj_def,
    bertsimasObj_def, show (84 : ℝ) = ((84 : ℤ) : ℝ) by norm_num,
    show (118 : ℝ) = ((118 : ℤ) : ℝ) by norm_num, bertsimasPoly_eq_scaled 84 118,
    bertsimasPoly_eq_scaled (6 * (x : ℤ) - 36) (7 * (y : ℤ) - 22)]
  exact (min_le_left _ _).trans hdiv

private lemma cliff1D_coord_five_lt : cliff1D (discretizeCoord 0 5 5) < 294 / 1000 := by
  have he : (295 : ℝ) < Real.exp (40 / 7 : ℝ) := by
    simpa using lt_exp_pow_of_pow_lt (m := 40) (k := 7) Real.exp_one_gt_d9 (by norm_num)
      (by norm_num) (by norm_num)
  rw [discretizeCoord_cliff_five, cliff1D_def]
  have h1 : 10 / (1 + (3 / 10 : ℝ) * Real.exp (6 * (20 / 21 : ℝ))) < 10 / (895 / 10) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num)
      (by rw [show 6 * (20 / 21 : ℝ) = 40 / 7 by ring]; linarith)
  linarith

private lemma cliff1D_coord_five_le_1d {n : ℕ} (hn22 : n ≤ 22) :
    cliff1D (discretizeCoord 0 5 5) ≤ cliff1D (discretizeCoord 0 5 n) := by
  have h5 := cliff1D_coord_five_lt
  by_cases hge7 : 7 ≤ n
  · have hc : (30 / 21 : ℝ) ≤ discretizeCoord 0 5 n := by
      unfold discretizeCoord
      have hn : (7 : ℝ) ≤ n := by exact_mod_cast hge7
      have : (6 : ℝ) ≤ (n : ℝ) - 1 := by linarith
      nlinarith
    have hq : (20 / 49 : ℝ) ≤ (2 / 10) * (discretizeCoord 0 5 n) ^ 2 := by nlinarith
    have hpos : 0 < 10 / (1 + (3 / 10 : ℝ) * Real.exp (6 * discretizeCoord 0 5 n)) :=
      div_pos (by norm_num) (cliff1D_denom_pos _)
    rw [cliff1D_def (discretizeCoord 0 5 n)]; linarith
  · by_cases hle4 : n ≤ 4
    · have hc : discretizeCoord 0 5 n ≤ 5 / 7 := by
        unfold discretizeCoord
        have hn : (n : ℝ) ≤ 4 := by exact_mod_cast hle4
        have : (n : ℝ) - 1 ≤ 3 := by linarith
        nlinarith
      have hexp30 : Real.exp (30 / 7 : ℝ) < 73 := by
        simpa using exp_pow_lt_of_lt_pow (m := 30) (k := 7) Real.exp_one_lt_d9 (by norm_num)
          (by norm_num)
      have hexp : Real.exp (6 * discretizeCoord 0 5 n) < 73 :=
        (Real.exp_le_exp.mpr (by linarith)).trans_lt hexp30
      have hdiv : 10 / (1 + (3 / 10 : ℝ) * 73) <
          10 / (1 + (3 / 10 : ℝ) * Real.exp (6 * discretizeCoord 0 5 n)) :=
        div_lt_div_of_pos_left (by norm_num) (cliff1D_denom_pos _) (by linarith)
      have hsq : 0 ≤ (2 / 10 : ℝ) * (discretizeCoord 0 5 n) ^ 2 := by positivity
      rw [cliff1D_def (discretizeCoord 0 5 n)]; linarith
    · have h56 : n = 5 ∨ n = 6 := by omega
      rcases h56 with rfl | rfl
      · exact le_rfl
      · have hc6 : discretizeCoord 0 5 6 = 25 / 21 := by unfold discretizeCoord; norm_num
        rw [cliff1D_def (discretizeCoord 0 5 6), hc6]
        have hexp : Real.exp (6 * (25 / 21 : ℝ)) < 1500 := by
          rw [show 6 * (25 / 21 : ℝ) = 50 / 7 by norm_num]
          simpa using exp_pow_lt_of_lt_pow (m := 50) (k := 7) Real.exp_one_lt_d9 (by norm_num)
            (by norm_num)
        have hdiv : 10 / (1 + (3 / 10 : ℝ) * 1500) <
            10 / (1 + (3 / 10 : ℝ) * Real.exp (6 * (25 / 21 : ℝ))) :=
          div_lt_div_of_pos_left (by norm_num) (cliff1D_denom_pos _) (by linarith)
        norm_num at hdiv h5 ⊢; linarith

/-- **Global optimality on the $22 \times 22$ Discrete Cliff grid (`supplementary.tex:239`)**:
$(5, 5)$ achieves the global minimum of `discreteCliffObj` over all $(x,
  y) \in \{1,\dots,22\}^2$. -/
theorem discreteCliffObj_five_five_le {x y : ℕ} (hx22 : x ≤ 22) (hy22 : y ≤ 22) :
    discreteCliffObj 5 5 ≤ discreteCliffObj x y := by
  rw [discreteCliffObj_def, discreteCliffObj_def]
  exact add_le_add (cliff1D_coord_five_le_1d hx22) (cliff1D_coord_five_le_1d hy22)

end BenchmarkFunctions

/-! ### Table S1 benchmark input distributions (S1–S8) -/

section BenchmarkDistributions

/-- Upper-bounded Gamma uncertainty law on $(-\infty, b]$ obtained by reflecting
`gammaMeasure a r` at `b` ($x \mapsto b - x$), matching benchmark S2 in Table S1
(`supplementary.tex:241, 254`). -/
@[expose] noncomputable def reflectedGammaMeasure (b a r : ℝ) : Measure ℝ :=
  (gammaMeasure a r).map (fun x : ℝ ↦ b - x)

lemma reflectedGammaMeasure_def (b a r : ℝ) :
    reflectedGammaMeasure b a r = (gammaMeasure a r).map (fun x : ℝ ↦ b - x) := rfl

/-- When $a > 0$ and $r > 0$, `reflectedGammaMeasure b a r` is a probability measure. -/
theorem isProbabilityMeasure_reflectedGammaMeasure (b : ℝ) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IsProbabilityMeasure (reflectedGammaMeasure b a r) := by
  have : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  exact (Measure.isProbabilityMeasure_map_iff (measurable_const.sub measurable_id).aemeasurable).mpr
    inferInstance

/-- `reflectedGammaMeasure b a r` assigns probability $0$ to $(b, \infty)$. -/
theorem reflectedGammaMeasure_Ioi_zero (b a r : ℝ) :
    reflectedGammaMeasure b a r (Ioi b) = 0 := by
  rw [reflectedGammaMeasure_def, Measure.map_apply (by fun_prop) measurableSet_Ioi]
  have hsub : (fun x : ℝ ↦ b - x) ⁻¹' Ioi b = Set.Iio 0 := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
    constructor <;> intro h <;> linarith
  rw [hsub]
  exact measure_mono_null (s := Set.Iio 0) (t := (Set.Ioi (0 : ℝ))ᶜ)
    (fun x hx hmem ↦ not_lt_of_gt hx hmem)
    (ae_iff.mp (TauCeti.Probability.ae_pos_gammaMeasure a r))

/-- Under `reflectedGammaMeasure b ((b - m)^2 / σ^2) ((b - m) / σ^2)` (Table S1 benchmark S2
with $b = 5$, scale $\sigma = 2$, and mean $m < b$), the expectation equals $m$. -/
theorem integral_id_reflectedGammaMeasure (b m σ : ℝ) (hm : m < b) (hσ : 0 < σ) :
    ∫ x, x ∂(reflectedGammaMeasure b ((b - m) ^ 2 / σ ^ 2) ((b - m) / σ ^ 2)) = m := by
  have ha : 0 < (b - m) ^ 2 / σ ^ 2 := div_pos (sq_pos_of_pos (sub_pos.mpr hm)) (sq_pos_of_pos hσ)
  have hr : 0 < (b - m) / σ ^ 2 := div_pos (sub_pos.mpr hm) (sq_pos_of_pos hσ)
  have : IsProbabilityMeasure (gammaMeasure ((b - m) ^ 2 / σ ^ 2) ((b - m) / σ ^ 2)) :=
    isProbabilityMeasure_gammaMeasure ha hr
  have hint_id : Integrable (fun x : ℝ ↦ x)
      (gammaMeasure ((b - m) ^ 2 / σ ^ 2) ((b - m) / σ ^ 2)) :=
    (TauCeti.Probability.integrable_pow_gammaMeasure ha hr 1).congr (ae_of_all _ fun x ↦ by simp)
  have hmap := integral_map
    (μ := gammaMeasure ((b - m) ^ 2 / σ ^ 2) ((b - m) / σ ^ 2))
    (φ := fun x : ℝ ↦ b - x) (measurable_const.sub measurable_id).aemeasurable
    (f := fun x : ℝ ↦ x) measurable_id.aestronglyMeasurable
  rw [reflectedGammaMeasure_def, hmap, integral_sub (integrable_const b) hint_id, integral_const,
    probReal_univ, smul_eq_mul, one_mul, TauCeti.Probability.integral_id_gammaMeasure ha hr]
  field_simp; ring

/-- Variance of `reflectedGammaMeasure b a r` equals the Gamma variance $a / r^2$. -/
theorem variance_id_reflectedGammaMeasure_eq (b a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    Var[id; reflectedGammaMeasure b a r] = a / r ^ 2 := by
  have : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  rw [reflectedGammaMeasure_def, variance_map measurable_id.aemeasurable (by fun_prop),
    show (id ∘ fun x : ℝ ↦ b - x) = (fun x : ℝ ↦ b - id x) from rfl,
    variance_const_sub (X := id) measurable_id.aestronglyMeasurable b]
  exact TauCeti.Probability.variance_id_gammaMeasure ha hr

/-- Under `reflectedGammaMeasure b ((b - m)^2 / σ^2) ((b - m) / σ^2)` (Table S1 benchmark S2),
the variance equals $\sigma^2$ (matching scale $\sigma$). -/
theorem variance_id_reflectedGammaMeasure (b m σ : ℝ) (hm : m < b) (hσ : 0 < σ) :
    Var[id; reflectedGammaMeasure b ((b - m) ^ 2 / σ ^ 2) ((b - m) / σ ^ 2)] = σ ^ 2 := by
  have ha : 0 < (b - m) ^ 2 / σ ^ 2 := div_pos (sq_pos_of_pos (sub_pos.mpr hm)) (sq_pos_of_pos hσ)
  have hr : 0 < (b - m) / σ ^ 2 := div_pos (sub_pos.mpr hm) (sq_pos_of_pos hσ)
  rw [variance_id_reflectedGammaMeasure_eq b _ _ ha hr]
  field_simp

/-- Table S1 S3 / S5 support check: uniform noise centered at $x \in [l, u]$ with range $w > 0$
is a probability measure almost surely supported in $[l - w / 2, u + w / 2]$. -/
theorem isProbabilityMeasure_and_ae_mem_Icc_uniformMeasure_centered {l u x w : ℝ}
    (hx : x ∈ Icc l u) (hw : 0 < w) :
    IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (x - w / 2) (x + w / 2)) ∧
      ∀ᵐ y ∂TauCeti.Probability.uniformMeasure (x - w / 2) (x + w / 2),
        y ∈ Icc (l - w / 2) (u + w / 2) := by
  refine ⟨TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith), ?_⟩
  filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := x - w / 2) (b := x + w / 2)]
    with y hy
  exact ⟨by linarith [hy.1, hx.1], by linarith [hy.2, hx.2]⟩

end BenchmarkDistributions

/-! ### Boundary-effect bias in the infinite-sampling limit (SI Section S.2.B) -/

section BoundaryBias

/-- **Boundary-effect bias identity**: if $\hat{f}$ agrees with $f$ on $\mathcal{X}$, then
$\mathbb{E}[\hat{f}] - \mathbb{E}[f] = \int_{\mathcal{X}^c} (\hat{f} - f)\,\mathrm{d}\mu$. -/
theorem boundaryBias_eq_exterior_integral {E : Type*} [MeasurableSpace E]
    {X : Set E} (hX : MeasurableSet X) {f fhat : E → ℝ} {μ : Measure E}
    (hagree : EqOn fhat f X) (hf : Integrable f μ) (hfhat : Integrable fhat μ) :
    (∫ y, fhat y ∂μ) - (∫ y, f y ∂μ) = ∫ y in Xᶜ, (fhat y - f y) ∂μ := by
  rw [← integral_sub hfhat hf]
  have hsub : (∫ y, (fhat - f) y ∂μ) = (∫ y in X, (fhat y - f y) ∂μ) +
      ∫ y in Xᶜ, (fhat y - f y) ∂μ := by
    simpa [Pi.sub_apply] using (integral_add_compl hX (hfhat.sub hf)).symm
  have heq : EqOn (fun y ↦ fhat y - f y) (fun _ ↦ (0 : ℝ)) X := fun y hy ↦ by simp [hagree hy]
  rw [show (∫ y, fhat y - f y ∂μ) = ∫ y, (fhat - f) y ∂μ from rfl, hsub,
    setIntegral_congr_fun hX heq, setIntegral_const, smul_zero, zero_add]

/-- **Non-vanishing boundary bias witness**: even when $\hat{f} = f$ identically on $[0, 1]$,
unbounded Gaussian noise $\mathcal{N}(0, 1)$ yields strictly nonzero asymptotic bias. -/
theorem exists_boundaryBias_nonzero_of_infinite_sampling :
    ∃ (f fhat : ℝ → ℝ),
      EqOn fhat f (Icc (0 : ℝ) 1) ∧
      Integrable f (gaussianReal 0 1) ∧
      Integrable fhat (gaussianReal 0 1) ∧
      ∫ y, fhat y ∂(gaussianReal 0 1) ≠ ∫ y, f y ∂(gaussianReal 0 1) := by
  let X : Set ℝ := Icc 0 1
  let f : ℝ → ℝ := fun y ↦ if y ∈ X then 0 else 1
  let fhat : ℝ → ℝ := fun _ ↦ 0
  let μ : Measure ℝ := gaussianReal 0 1
  have hintf : Integrable f μ := Integrable.of_bound
    (Measurable.ite measurableSet_Icc measurable_const measurable_const).aestronglyMeasurable 1
    (ae_of_all _ fun y ↦ by by_cases hy : y ∈ X <;> simp [f, hy])
  have hagree : EqOn fhat f X := fun y hy ↦ by simp [f, fhat, hy]
  refine ⟨f, fhat, hagree, hintf, integrable_const 0, ?_⟩
  have hbias :=
    boundaryBias_eq_exterior_integral measurableSet_Icc hagree hintf (integrable_const 0)
  have hcongr : EqOn (fun y ↦ fhat y - f y) (fun _ ↦ (-1 : ℝ)) Xᶜ := fun y hy ↦ by
    have : y ∉ X := hy; simp [f, fhat, this]
  rw [setIntegral_congr_fun measurableSet_Icc.compl hcongr, setIntegral_const, smul_eq_mul]
    at hbias
  have hpos : 0 < μ.real Xᶜ := by
    rw [measureReal_def]; refine ENNReal.toReal_pos ?_ (measure_ne_top μ _)
    intro h0
    have hvol : volume (Set.Iio (0 : ℝ)) = 0 :=
      (gaussianReal_absolutelyContinuous' 0 one_ne_zero)
        (measure_mono_null (s := Set.Iio (0 : ℝ)) (t := Xᶜ)
          (fun y hy hmem ↦ not_le_of_gt hy hmem.1) h0)
    rw [Real.volume_Iio] at hvol; exact ENNReal.top_ne_zero hvol
  intro heq; rw [heq, sub_self] at hbias; linarith

end BoundaryBias

/-! ### Cumulative robust regret (SI Section S.2.C) -/

section CumulativeRegret

/-- Deterministic index of the first minimizer of `ghat` over `{0, ..., k}`. -/
@[expose] noncomputable def prefixArgmin {E : Type*} (samples : ℕ → E) (ghat : E → ℝ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let prev := prefixArgmin samples ghat k
    if ghat (samples (k + 1)) < ghat (samples prev) then k + 1 else prev

private lemma prefixArgmin_le {E : Type*} (samples : ℕ → E) (ghat : E → ℝ) :
    ∀ k : ℕ, prefixArgmin samples ghat k ≤ k
  | 0 => le_rfl
  | k + 1 => by
    dsimp only [prefixArgmin]; split_ifs
    · exact le_rfl
    · exact (prefixArgmin_le samples ghat k).trans (Nat.le_succ k)

/-- `prefixArgmin` achieves the minimum of `ghat` over all samples collected up to iteration $k$. -/
theorem ghat_prefixArgmin_le {E : Type*} (samples : ℕ → E) (ghat : E → ℝ) :
    ∀ k j : ℕ, j ≤ k → ghat (samples (prefixArgmin samples ghat k)) ≤ ghat (samples j)
  | 0, j, hj => by obtain rfl := Nat.eq_zero_of_le_zero hj; rfl
  | k + 1, j, hj => by
    dsimp only [prefixArgmin]
    by_cases hcmp : ghat (samples (k + 1)) < ghat (samples (prefixArgmin samples ghat k))
    · rw [ite_eq_left hcmp]; rcases Nat.lt_or_eq_of_le hj with hlt | rfl
      · exact hcmp.le.trans (ghat_prefixArgmin_le samples ghat k j (Nat.lt_succ_iff.mp hlt))
      · exact le_rfl
    · rw [ite_eq_right hcmp]; rcases Nat.lt_or_eq_of_le hj with hlt | rfl
      · exact ghat_prefixArgmin_le samples ghat k j (Nat.lt_succ_iff.mp hlt)
      · exact not_lt.mp hcmp

/-- Cumulative robust regret $\sum_{k=0}^{K-1} g(\arg\min_{x \in x_{0:k}} \hat{g}_k(x))$. -/
@[expose] noncomputable def cumulativeRobustRegret {E : Type*} (K : ℕ) (samples : ℕ → E)
    (g : E → ℝ) (ghat : ℕ → E → ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, g (samples (prefixArgmin samples (ghat k) k))

lemma cumulativeRobustRegret_def {E : Type*} (K : ℕ) (samples : ℕ → E)
    (g : E → ℝ) (ghat : ℕ → E → ℝ) :
    cumulativeRobustRegret K samples g ghat =
      ∑ k ∈ Finset.range K, g (samples (prefixArgmin samples (ghat k) k)) := rfl

/-- Oracle optimality of true robust merits: $\hat{g}_k = g$ minimizes cumulative robust regret. -/
theorem cumulativeRobustRegret_oracle_le {E : Type*} (K : ℕ) (samples : ℕ → E)
    (g : E → ℝ) (ghat : ℕ → E → ℝ) :
    cumulativeRobustRegret K samples g (fun _ ↦ g) ≤
      cumulativeRobustRegret K samples g ghat := by
  rw [cumulativeRobustRegret_def, cumulativeRobustRegret_def]
  exact Finset.sum_le_sum fun k _ ↦ ghat_prefixArgmin_le samples g k _ (prefixArgmin_le _ _ k)

/-- Global lower bound: if $g^* \le g(x_j)$ for all $j < K$, then $K \cdot g^* \le R_K$. -/
theorem cumulativeRobustRegret_ge_mul_min {E : Type*} (K : ℕ) (samples : ℕ → E)
    (g : E → ℝ) (ghat : ℕ → E → ℝ) {gStar : ℝ} (hmin : ∀ j < K, gStar ≤ g (samples j)) :
    (K : ℝ) * gStar ≤ cumulativeRobustRegret K samples g ghat := by
  rw [cumulativeRobustRegret_def]
  calc (K : ℝ) * gStar = ∑ _k ∈ Finset.range K, gStar := by simp
    _ ≤ ∑ k ∈ Finset.range K, g (samples (prefixArgmin samples (ghat k) k)) :=
      Finset.sum_le_sum fun k hk ↦
        hmin _ ((prefixArgmin_le samples (ghat k) k).trans_lt (Finset.mem_range.mp hk))

/-- Min–max normalized cumulative regret $(r - r_{\min}) / (r_{\max} - r_{\min})$. -/
@[expose] noncomputable def normalizedRegret (rMin rMax r : ℝ) : ℝ := (r - rMin) / (rMax - rMin)

lemma normalizedRegret_def (rMin rMax r : ℝ) :
    normalizedRegret rMin rMax r = (r - rMin) / (rMax - rMin) := rfl

/-- Whenever $r_{\min} \le r \le r_{\max}$ and $r_{\min} < r_{\max}$, normalized regret lies in
$[0, 1]$. -/
theorem normalizedRegret_mem_Icc {rMin rMax r : ℝ} (hlt : rMin < rMax)
    (hlo : rMin ≤ r) (hhi : r ≤ rMax) :
    normalizedRegret rMin rMax r ∈ Icc (0 : ℝ) 1 := by
  rw [normalizedRegret_def]; have hpos : 0 < rMax - rMin := sub_pos.mpr hlt
  exact ⟨div_nonneg (sub_nonneg.mpr hlo) hpos.le, (div_le_one hpos).mpr (by linarith)⟩

/-- Min–max normalized regret evaluates to $0$ at $r_{\min}$ when $r_{\min} \ne r_{\max}$. -/
theorem normalizedRegret_min {rMin rMax : ℝ} (hne : rMin ≠ rMax) :
    normalizedRegret rMin rMax rMin = 0 := by
  have _ := hne
  rw [normalizedRegret_def, sub_self, zero_div]

/-- Min–max normalized regret evaluates to $1$ at $r_{\max}$ when $r_{\min} \ne r_{\max}$. -/
theorem normalizedRegret_max {rMin rMax : ℝ} (hne : rMin ≠ rMax) :
    normalizedRegret rMin rMax rMax = 1 := by
  rw [normalizedRegret_def]; exact div_self (sub_ne_zero.mpr hne.symm)

end CumulativeRegret

end Papers.arxiv_2103_03716
