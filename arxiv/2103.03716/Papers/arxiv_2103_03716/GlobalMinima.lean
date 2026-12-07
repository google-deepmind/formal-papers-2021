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

public import Papers.arxiv_2103_03716.SurfacesAndBounds

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Global Optimality on Continuous Benchmark Domains (`arXiv:2103.03716v2`)

Proves global minimality at interior joint Fréchet stationary points over the full continuous
optimization domains specified in SI Section S.2.A (`supplementary.tex:218–237`, Table S1) for all
three continuous synthetic benchmarks:

- `exists_isMinOn_bertsimasObj_Icc`: *Bertsimas* on $[-1, 3.2] \times [-0.5, 4.4]$ with a
  global minimizer inside $(2.815, 2.816) \times (4.008, 4.009)$.
- `exists_isMinOn_cliff1D_Icc` and `exists_isMinOn_cliffObj_Icc`: *Cliff* on $[0, 5]^D$ with
  global minimizer inside $(37/36, 31/30)^D$.
- `exists_isMinOn_sine1D_Icc` and `exists_isMinOn_sineObj_Icc`: *Sine* on $[-1, 1]^D$ with
  global minimizer inside $(-0.854, -0.852)^D$.

All declarations live inside `namespace Papers.arxiv_2103_03716` under standard Lean axioms.
-/

public section

open MeasureTheory Set Finset Real

namespace Papers.arxiv_2103_03716

/-! ### Continuous Bertsimas global optimality on $[-1, 3.2] \times [-0.5, 4.4]$ -/

private def iabs (z : ℤ) : ℤ := if z < 0 then -z else z

private lemma iabs_cast (z : ℤ) : (iabs z : ℝ) = |(z : ℝ)| := by
  unfold iabs; split_ifs with hz
  · have h : (z : ℝ) < 0 := by exact_mod_cast hz
    rw [Int.cast_neg, abs_of_neg h]
  · have h : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast not_lt.mp hz
    rw [abs_of_nonneg h]

private def bC00 (d x y : ℤ) : ℤ :=
  let d2 := d * d; let d3 := d2 * d; let d4 := d2 * d2; let d5 := d4 * d
  let x2 := x * x; let x3 := x2 * x; let x4 := x2 * x2; let x5 := x4 * x; let x6 := x4 * x2
  let y2 := y * y; let y3 := y2 * y; let y4 := y2 * y2; let y5 := y4 * y; let y6 := y4 * y2
  (20 * x6 - 122 * d * x5 + 212 * d2 * x4 - 64 * d3 * x3 - 47 * d4 * x2 + 62 * d5 * x) +
  (10 * y6 - 110 * d * y5 + 433 * d2 * y4 - 748 * d3 * y3 + 569 * d4 * y2 - 100 * d5 * y) +
  (-41 * d4 * x * y - d2 * x2 * y2 + 4 * d3 * x * y2 + 4 * d3 * x2 * y)

private def bC10 (d x y : ℤ) : ℤ :=
  let d2 := d * d; let d3 := d2 * d; let d4 := d2 * d2; let d5 := d4 * d
  let x2 := x * x; let x3 := x2 * x; let x4 := x2 * x2; let x5 := x4 * x
  let y2 := y * y
  (120 * x5 - 610 * d * x4 + 848 * d2 * x3 - 192 * d3 * x2 - 94 * d4 * x + 62 * d5) +
  (-41 * d4 * y - 2 * d2 * x * y2 + 4 * d3 * y2 + 8 * d3 * x * y)

private def bC01 (d x y : ℤ) : ℤ :=
  let d2 := d * d; let d3 := d2 * d; let d4 := d2 * d2; let d5 := d4 * d
  let x2 := x * x
  let y2 := y * y; let y3 := y2 * y; let y4 := y2 * y2; let y5 := y4 * y
  (60 * y5 - 550 * d * y4 + 1732 * d2 * y3 - 2244 * d3 * y2 + 1138 * d4 * y - 100 * d5) +
  (-41 * d4 * x - 2 * d2 * x2 * y + 8 * d3 * x * y + 4 * d3 * x2)

private def bC20 (d x y : ℤ) : ℤ :=
  let d2 := d * d; let d3 := d2 * d; let d4 := d2 * d2
  let x2 := x * x; let x3 := x2 * x; let x4 := x2 * x2
  let y2 := y * y
  (300 * x4 - 1220 * d * x3 + 1272 * d2 * x2 - 192 * d3 * x - 47 * d4) + (-d2 * y2 + 4 * d3 * y)

private def bC11 (d x y : ℤ) : ℤ :=
  let d2 := d * d; let d3 := d2 * d; let d4 := d2 * d2;
  (-41) * d4 - 4 * d2 * x * y + 8 * d3 * y + 8 * d3 * x

private def bC02 (d x y : ℤ) : ℤ :=
  let d2 := d * d; let d3 := d2 * d; let d4 := d2 * d2
  let x2 := x * x
  let y2 := y * y; let y3 := y2 * y; let y4 := y2 * y2
  (150 * y4 - 1100 * d * y3 + 2598 * d2 * y2 - 2244 * d3 * y + 569 * d4) + (-d2 * x2 + 4 * d3 * x)

private def bC30 (d x : ℤ) : ℤ :=
  let d2 := d * d; let d3 := d2 * d; let x2 := x * x; let x3 := x2 * x
  400 * x3 - 1220 * d * x2 + 848 * d2 * x - 64 * d3

private def bC21 (d y : ℤ) : ℤ := -2 * (d * d) * y + 4 * (d * d * d)
private def bC12 (d x : ℤ) : ℤ := -2 * (d * d) * x + 4 * (d * d * d)

private def bC03 (d y : ℤ) : ℤ :=
  let d2 := d * d; let d3 := d2 * d; let y2 := y * y; let y3 := y2 * y
  200 * y3 - 1100 * d * y2 + 1732 * d2 * y - 748 * d3

private def bC40 (d x : ℤ) : ℤ := 300 * (x * x) - 610 * d * x + 212 * (d * d)
private def bC04 (d y : ℤ) : ℤ := 150 * (y * y) - 550 * d * y + 433 * (d * d)
private def bC50 (d x : ℤ) : ℤ := 120 * x - 122 * d
private def bC05 (d y : ℤ) : ℤ := 60 * y - 110 * d

private lemma bC00_cast (d x y : ℤ) :
    (bC00 d x y : ℝ) =
      (20 * (x : ℝ) ^ 6 - 122 * (d : ℝ) * (x : ℝ) ^ 5 + 212 * (d : ℝ) ^ 2 * (x : ℝ) ^ 4 -
        64 * (d : ℝ) ^ 3 * (x : ℝ) ^ 3 - 47 * (d : ℝ) ^ 4 * (x : ℝ) ^ 2 +
        62 * (d : ℝ) ^ 5 * (x : ℝ)) +
      (10 * (y : ℝ) ^ 6 - 110 * (d : ℝ) * (y : ℝ) ^ 5 + 433 * (d : ℝ) ^ 2 * (y : ℝ) ^ 4 -
        748 * (d : ℝ) ^ 3 * (y : ℝ) ^ 3 + 569 * (d : ℝ) ^ 4 * (y : ℝ) ^ 2 -
        100 * (d : ℝ) ^ 5 * (y : ℝ)) +
      (-41 * (d : ℝ) ^ 4 * (x : ℝ) * (y : ℝ) - (d : ℝ) ^ 2 * (x : ℝ) ^ 2 * (y : ℝ) ^ 2 +
        4 * (d : ℝ) ^ 3 * (x : ℝ) * (y : ℝ) ^ 2 + 4 * (d : ℝ) ^ 3 * (x : ℝ) ^ 2 * (y : ℝ)) := by
  unfold bC00; push_cast; ring

private lemma bC10_cast (d x y : ℤ) :
    (bC10 d x y : ℝ) =
      (120 * (x : ℝ) ^ 5 - 610 * (d : ℝ) * (x : ℝ) ^ 4 + 848 * (d : ℝ) ^ 2 * (x : ℝ) ^ 3 -
        192 * (d : ℝ) ^ 3 * (x : ℝ) ^ 2 - 94 * (d : ℝ) ^ 4 * (x : ℝ) + 62 * (d : ℝ) ^ 5) +
      (-41 * (d : ℝ) ^ 4 * (y : ℝ) - 2 * (d : ℝ) ^ 2 * (x : ℝ) * (y : ℝ) ^ 2 +
        4 * (d : ℝ) ^ 3 * (y : ℝ) ^ 2 + 8 * (d : ℝ) ^ 3 * (x : ℝ) * (y : ℝ)) := by
  unfold bC10; push_cast; ring

private lemma bC01_cast (d x y : ℤ) :
    (bC01 d x y : ℝ) =
      (60 * (y : ℝ) ^ 5 - 550 * (d : ℝ) * (y : ℝ) ^ 4 + 1732 * (d : ℝ) ^ 2 * (y : ℝ) ^ 3 -
        2244 * (d : ℝ) ^ 3 * (y : ℝ) ^ 2 + 1138 * (d : ℝ) ^ 4 * (y : ℝ) - 100 * (d : ℝ) ^ 5) +
      (-41 * (d : ℝ) ^ 4 * (x : ℝ) - 2 * (d : ℝ) ^ 2 * (x : ℝ) ^ 2 * (y : ℝ) +
        8 * (d : ℝ) ^ 3 * (x : ℝ) * (y : ℝ) + 4 * (d : ℝ) ^ 3 * (x : ℝ) ^ 2) := by
  unfold bC01; push_cast; ring

private lemma bC20_cast (d x y : ℤ) :
    (bC20 d x y : ℝ) =
      (300 * (x : ℝ) ^ 4 - 1220 * (d : ℝ) * (x : ℝ) ^ 3 + 1272 * (d : ℝ) ^ 2 * (x : ℝ) ^ 2 -
        192 * (d : ℝ) ^ 3 * (x : ℝ) - 47 * (d : ℝ) ^ 4) +
      (-(d : ℝ) ^ 2 * (y : ℝ) ^ 2 + 4 * (d : ℝ) ^ 3 * (y : ℝ)) := by
  unfold bC20; push_cast; ring

private lemma bC11_cast (d x y : ℤ) :
    (bC11 d x y : ℝ) =
      -41 * (d : ℝ) ^ 4 - 4 * (d : ℝ) ^ 2 * (x : ℝ) * (y : ℝ) +
        8 * (d : ℝ) ^ 3 * (y : ℝ) + 8 * (d : ℝ) ^ 3 * (x : ℝ) := by
  unfold bC11; push_cast; ring

private lemma bC02_cast (d x y : ℤ) :
    (bC02 d x y : ℝ) =
      (150 * (y : ℝ) ^ 4 - 1100 * (d : ℝ) * (y : ℝ) ^ 3 + 2598 * (d : ℝ) ^ 2 * (y : ℝ) ^ 2 -
        2244 * (d : ℝ) ^ 3 * (y : ℝ) + 569 * (d : ℝ) ^ 4) +
      (-(d : ℝ) ^ 2 * (x : ℝ) ^ 2 + 4 * (d : ℝ) ^ 3 * (x : ℝ)) := by
  unfold bC02; push_cast; ring

private lemma bC30_cast (d x : ℤ) :
    (bC30 d x : ℝ) =
      400 * (x : ℝ) ^ 3 - 1220 * (d : ℝ) * (x : ℝ) ^ 2 + 848 * (d : ℝ) ^ 2 * (x : ℝ) -
        64 * (d : ℝ) ^ 3 := by
  unfold bC30; push_cast; ring

private lemma bC21_cast (d y : ℤ) :
    (bC21 d y : ℝ) = -2 * (d : ℝ) ^ 2 * (y : ℝ) + 4 * (d : ℝ) ^ 3 := by
  unfold bC21; push_cast; ring

private lemma bC12_cast (d x : ℤ) :
    (bC12 d x : ℝ) = -2 * (d : ℝ) ^ 2 * (x : ℝ) + 4 * (d : ℝ) ^ 3 := by
  unfold bC12; push_cast; ring

private lemma bC03_cast (d y : ℤ) :
    (bC03 d y : ℝ) =
      200 * (y : ℝ) ^ 3 - 1100 * (d : ℝ) * (y : ℝ) ^ 2 + 1732 * (d : ℝ) ^ 2 * (y : ℝ) -
        748 * (d : ℝ) ^ 3 := by
  unfold bC03; push_cast; ring

private lemma bC40_cast (d x : ℤ) :
    (bC40 d x : ℝ) = 300 * (x : ℝ) ^ 2 - 610 * (d : ℝ) * (x : ℝ) + 212 * (d : ℝ) ^ 2 := by
  unfold bC40; push_cast; ring

private lemma bC04_cast (d y : ℤ) :
    (bC04 d y : ℝ) = 150 * (y : ℝ) ^ 2 - 550 * (d : ℝ) * (y : ℝ) + 433 * (d : ℝ) ^ 2 := by
  unfold bC04; push_cast; ring

private lemma bC50_cast (d x : ℤ) : (bC50 d x : ℝ) = 120 * (x : ℝ) - 122 * (d : ℝ) := by
  unfold bC50; push_cast; ring

private lemma bC05_cast (d y : ℤ) : (bC05 d y : ℝ) = 60 * (y : ℝ) - 110 * (d : ℝ) := by
  unfold bC05; push_cast; ring

private def bertsimasTaylorLBInt (m : ℕ) (ix1 ix2 iy1 iy2 : ℤ) : ℤ :=
  let d : ℤ := 2 * (m : ℤ)
  let d2 := d * d
  let ix0 := ix1 + ix2; let irx := ix2 - ix1
  let rx2 := irx * irx; let rx3 := rx2 * irx; let rx4 := rx2 * rx2; let rx5 := rx4 * irx
  let iy0 := iy1 + iy2; let iry := iy2 - iy1
  let ry2 := iry * iry; let ry3 := ry2 * iry; let ry4 := ry2 * ry2; let ry5 := ry4 * iry
  bC00 d ix0 iy0 - (iabs (bC10 d ix0 iy0) * irx + iabs (bC01 d ix0 iy0) * iry +
    iabs (bC20 d ix0 iy0) * rx2 + iabs (bC11 d ix0 iy0) * irx * iry +
    iabs (bC02 d ix0 iy0) * ry2 + iabs (bC30 d ix0) * rx3 +
    iabs (bC21 d iy0) * rx2 * iry + iabs (bC12 d ix0) * irx * ry2 +
    iabs (bC03 d iy0) * ry3 + iabs (bC40 d ix0) * rx4 + d2 * rx2 * ry2 +
    iabs (bC04 d iy0) * ry4 + iabs (bC50 d ix0) * rx5 + iabs (bC05 d iy0) * ry5)

private lemma neg_abs_mul_pow_le {c u v rx ry : ℝ} (i j : ℕ) (hu : |u| ≤ rx) (hv : |v| ≤ ry) :
    -(|c| * rx ^ i * ry ^ j) ≤ c * u ^ i * v ^ j := by
  have hrx : 0 ≤ rx := (abs_nonneg _).trans hu
  have hry : 0 ≤ ry := (abs_nonneg _).trans hv
  have h1 : |c * u ^ i * v ^ j| ≤ |c| * rx ^ i * ry ^ j := by
    rw [abs_mul, abs_mul, abs_pow, abs_pow]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hu i)
      (abs_nonneg _)) (pow_le_pow_left₀ (abs_nonneg _) hv j) (by positivity) (by positivity)
  linarith [neg_abs_le (c * u ^ i * v ^ j)]

private lemma abs_scale_sub_le {m : ℕ} (hm : 0 < m) {a b : ℤ} {z : ℝ}
    (ha : (a : ℝ) / m ≤ z) (hb : z ≤ (b : ℝ) / m) :
    |(2 * (m : ℝ)) * z - ((a + b : ℤ) : ℝ)| ≤ ((b - a : ℤ) : ℝ) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1 := mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ 2 * m)
  have h2 := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 2 * m)
  have ha' : 2 * (m : ℝ) * ((a : ℝ) / m) = 2 * a := by field_simp
  have hb' : 2 * (m : ℝ) * ((b : ℝ) / m) = 2 * b := by field_simp
  rw [ha'] at h1; rw [hb'] at h2
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩ <;> push_cast <;> linarith

private lemma bertsimas_x_expand (d x ix0 U : ℝ) (hx : d * x = ix0 + U) :
    10 * d ^ 6 * (2 * x ^ 6 - (122 / 10) * x ^ 5 + (212 / 10) * x ^ 4 + (62 / 10) * x -
      (64 / 10) * x ^ 3 - (47 / 10) * x ^ 2) =
    (20 * ix0 ^ 6 - 122 * d * ix0 ^ 5 + 212 * d ^ 2 * ix0 ^ 4 - 64 * d ^ 3 * ix0 ^ 3 -
      47 * d ^ 4 * ix0 ^ 2 + 62 * d ^ 5 * ix0) +
    (120 * ix0 ^ 5 - 610 * d * ix0 ^ 4 + 848 * d ^ 2 * ix0 ^ 3 - 192 * d ^ 3 * ix0 ^ 2 -
      94 * d ^ 4 * ix0 + 62 * d ^ 5) * U +
    (300 * ix0 ^ 4 - 1220 * d * ix0 ^ 3 + 1272 * d ^ 2 * ix0 ^ 2 - 192 * d ^ 3 * ix0 -
      47 * d ^ 4) * U ^ 2 +
    (400 * ix0 ^ 3 - 1220 * d * ix0 ^ 2 + 848 * d ^ 2 * ix0 - 64 * d ^ 3) * U ^ 3 +
    (300 * ix0 ^ 2 - 610 * d * ix0 + 212 * d ^ 2) * U ^ 4 +
    (120 * ix0 - 122 * d) * U ^ 5 + 20 * U ^ 6 := by
  have h0 : 10 * d ^ 6 * (2 * x ^ 6 - (122 / 10) * x ^ 5 + (212 / 10) * x ^ 4 + (62 / 10) * x -
      (64 / 10) * x ^ 3 - (47 / 10) * x ^ 2) =
      20 * (d * x) ^ 6 - 122 * d * (d * x) ^ 5 + 212 * d ^ 2 * (d * x) ^ 4 +
        62 * d ^ 5 * (d * x) - 64 * d ^ 3 * (d * x) ^ 3 - 47 * d ^ 4 * (d * x) ^ 2 := by ring
  rw [h0, hx]; ring

private lemma bertsimas_y_expand (d y iy0 V : ℝ) (hy : d * y = iy0 + V) :
    10 * d ^ 6 * (y ^ 6 - 11 * y ^ 5 + (433 / 10) * y ^ 4 - 10 * y -
      (748 / 10) * y ^ 3 + (569 / 10) * y ^ 2) =
    (10 * iy0 ^ 6 - 110 * d * iy0 ^ 5 + 433 * d ^ 2 * iy0 ^ 4 - 748 * d ^ 3 * iy0 ^ 3 +
      569 * d ^ 4 * iy0 ^ 2 - 100 * d ^ 5 * iy0) +
    (60 * iy0 ^ 5 - 550 * d * iy0 ^ 4 + 1732 * d ^ 2 * iy0 ^ 3 - 2244 * d ^ 3 * iy0 ^ 2 +
      1138 * d ^ 4 * iy0 - 100 * d ^ 5) * V +
    (150 * iy0 ^ 4 - 1100 * d * iy0 ^ 3 + 2598 * d ^ 2 * iy0 ^ 2 - 2244 * d ^ 3 * iy0 +
      569 * d ^ 4) * V ^ 2 +
    (200 * iy0 ^ 3 - 1100 * d * iy0 ^ 2 + 1732 * d ^ 2 * iy0 - 748 * d ^ 3) * V ^ 3 +
    (150 * iy0 ^ 2 - 550 * d * iy0 + 433 * d ^ 2) * V ^ 4 +
    (60 * iy0 - 110 * d) * V ^ 5 + 10 * V ^ 6 := by
  have h0 : 10 * d ^ 6 * (y ^ 6 - 11 * y ^ 5 + (433 / 10) * y ^ 4 - 10 * y -
      (748 / 10) * y ^ 3 + (569 / 10) * y ^ 2) =
      10 * (d * y) ^ 6 - 110 * d * (d * y) ^ 5 + 433 * d ^ 2 * (d * y) ^ 4 -
        100 * d ^ 5 * (d * y) - 748 * d ^ 3 * (d * y) ^ 3 + 569 * d ^ 4 * (d * y) ^ 2 := by ring
  rw [h0, hy]; ring

private lemma bertsimas_xy_expand (d x y ix0 iy0 U V : ℝ)
    (hx : d * x = ix0 + U) (hy : d * y = iy0 + V) :
    10 * d ^ 6 * (-(41 / 10) * x * y - (1 / 10) * y ^ 2 * x ^ 2 +
      (4 / 10) * y ^ 2 * x + (4 / 10) * x ^ 2 * y) =
    (-41 * d ^ 4 * ix0 * iy0 - d ^ 2 * ix0 ^ 2 * iy0 ^ 2 + 4 * d ^ 3 * ix0 * iy0 ^ 2 +
      4 * d ^ 3 * ix0 ^ 2 * iy0) +
    (-41 * d ^ 4 * iy0 - 2 * d ^ 2 * ix0 * iy0 ^ 2 + 4 * d ^ 3 * iy0 ^ 2 +
      8 * d ^ 3 * ix0 * iy0) * U +
    (-41 * d ^ 4 * ix0 - 2 * d ^ 2 * ix0 ^ 2 * iy0 + 8 * d ^ 3 * ix0 * iy0 +
      4 * d ^ 3 * ix0 ^ 2) * V +
    (-d ^ 2 * iy0 ^ 2 + 4 * d ^ 3 * iy0) * U ^ 2 +
    (-41 * d ^ 4 - 4 * d ^ 2 * ix0 * iy0 + 8 * d ^ 3 * iy0 + 8 * d ^ 3 * ix0) * U * V +
    (-d ^ 2 * ix0 ^ 2 + 4 * d ^ 3 * ix0) * V ^ 2 +
    (-2 * d ^ 2 * iy0 + 4 * d ^ 3) * U ^ 2 * V +
    (-2 * d ^ 2 * ix0 + 4 * d ^ 3) * U * V ^ 2 +
    (-(d ^ 2)) * U ^ 2 * V ^ 2 := by
  have h0 : 10 * d ^ 6 * (-(41 / 10) * x * y - (1 / 10) * y ^ 2 * x ^ 2 +
      (4 / 10) * y ^ 2 * x + (4 / 10) * x ^ 2 * y) =
      -41 * d ^ 4 * (d * x) * (d * y) - d ^ 2 * (d * y) ^ 2 * (d * x) ^ 2 +
        4 * d ^ 3 * (d * y) ^ 2 * (d * x) + 4 * d ^ 3 * (d * x) ^ 2 * (d * y) := by ring
  rw [h0, hx, hy]; ring

private lemma bertsimasTaylorLBInt_le {m : ℕ} (hm : 0 < m) {ix1 ix2 iy1 iy2 : ℤ} {x y : ℝ}
    (hx1 : (ix1 : ℝ) / m ≤ x) (hx2 : x ≤ (ix2 : ℝ) / m)
    (hy1 : (iy1 : ℝ) / m ≤ y) (hy2 : y ≤ (iy2 : ℝ) / m) :
    (bertsimasTaylorLBInt m ix1 ix2 iy1 iy2 : ℝ) ≤
      10 * (2 * (m : ℝ)) ^ 6 * bertsimasPoly x y := by
  let dZ : ℤ := 2 * (m : ℤ)
  let ix0Z : ℤ := ix1 + ix2
  let iy0Z : ℤ := iy1 + iy2
  let d : ℝ := (dZ : ℝ)
  let ix0 : ℝ := (ix0Z : ℝ)
  let irx : ℝ := ((ix2 - ix1 : ℤ) : ℝ)
  let iy0 : ℝ := (iy0Z : ℝ)
  let iry : ℝ := ((iy2 - iy1 : ℤ) : ℝ)
  let U : ℝ := d * x - ix0
  let V : ℝ := d * y - iy0
  have hd_cast : d = 2 * (m : ℝ) := by dsimp [d, dZ]; push_cast; ring
  have hU : |U| ≤ irx := by
    have h0 := abs_scale_sub_le hm hx1 hx2
    rwa [← hd_cast] at h0
  have hV : |V| ≤ iry := by
    have h0 := abs_scale_sub_le hm hy1 hy2
    rwa [← hd_cast] at h0
  let c00 : ℝ := (bC00 dZ ix0Z iy0Z : ℝ)
  let c10 : ℝ := (bC10 dZ ix0Z iy0Z : ℝ)
  let c01 : ℝ := (bC01 dZ ix0Z iy0Z : ℝ)
  let c20 : ℝ := (bC20 dZ ix0Z iy0Z : ℝ)
  let c11 : ℝ := (bC11 dZ ix0Z iy0Z : ℝ)
  let c02 : ℝ := (bC02 dZ ix0Z iy0Z : ℝ)
  let c30 : ℝ := (bC30 dZ ix0Z : ℝ)
  let c21 : ℝ := (bC21 dZ iy0Z : ℝ)
  let c12 : ℝ := (bC12 dZ ix0Z : ℝ)
  let c03 : ℝ := (bC03 dZ iy0Z : ℝ)
  let c40 : ℝ := (bC40 dZ ix0Z : ℝ)
  let c04 : ℝ := (bC04 dZ iy0Z : ℝ)
  let c50 : ℝ := (bC50 dZ ix0Z : ℝ)
  let c05 : ℝ := (bC05 dZ iy0Z : ℝ)
  have hexp :
      10 * d ^ 6 * bertsimasPoly x y =
        c00 + c10 * U ^ 1 * V ^ 0 + c01 * U ^ 0 * V ^ 1 + c20 * U ^ 2 * V ^ 0 +
          c11 * U ^ 1 * V ^ 1 + c02 * U ^ 0 * V ^ 2 + c30 * U ^ 3 * V ^ 0 +
          c21 * U ^ 2 * V ^ 1 + c12 * U ^ 1 * V ^ 2 + c03 * U ^ 0 * V ^ 3 +
          c40 * U ^ 4 * V ^ 0 + (-(d ^ 2)) * U ^ 2 * V ^ 2 + c04 * U ^ 0 * V ^ 4 +
          c50 * U ^ 5 * V ^ 0 + c05 * U ^ 0 * V ^ 5 + (20 * U ^ 6 + 10 * V ^ 6) := by
    have hx_sub : d * x = ix0 + U := by dsimp [U]; ring
    have hy_sub : d * y = iy0 + V := by dsimp [V]; ring
    have hsplit :
        10 * d ^ 6 * bertsimasPoly x y =
          10 * d ^ 6 * (2 * x ^ 6 - (122 / 10) * x ^ 5 + (212 / 10) * x ^ 4 + (62 / 10) * x -
            (64 / 10) * x ^ 3 - (47 / 10) * x ^ 2) +
          10 * d ^ 6 * (y ^ 6 - 11 * y ^ 5 + (433 / 10) * y ^ 4 - 10 * y -
            (748 / 10) * y ^ 3 + (569 / 10) * y ^ 2) +
          10 * d ^ 6 * (-(41 / 10) * x * y - (1 / 10) * y ^ 2 * x ^ 2 +
            (4 / 10) * y ^ 2 * x + (4 / 10) * x ^ 2 * y) := by
      rw [bertsimasPoly_def]; ring
    rw [hsplit, bertsimas_x_expand d x ix0 U hx_sub,
      bertsimas_y_expand d y iy0 V hy_sub, bertsimas_xy_expand d x y ix0 iy0 U V hx_sub hy_sub]
    dsimp only [c00, c10, c01, c20, c11, c02, c30, c21, c12, c03, c40, c04, c50, c05]
    rw [bC00_cast, bC10_cast, bC01_cast, bC20_cast, bC11_cast, bC02_cast, bC30_cast,
      bC21_cast, bC12_cast, bC03_cast, bC40_cast, bC04_cast, bC50_cast, bC05_cast]
    ring
  have h10 := neg_abs_mul_pow_le (c := c10) 1 0 hU hV
  have h01 := neg_abs_mul_pow_le (c := c01) 0 1 hU hV
  have h20 := neg_abs_mul_pow_le (c := c20) 2 0 hU hV
  have h11 := neg_abs_mul_pow_le (c := c11) 1 1 hU hV
  have h02 := neg_abs_mul_pow_le (c := c02) 0 2 hU hV
  have h30 := neg_abs_mul_pow_le (c := c30) 3 0 hU hV
  have h21 := neg_abs_mul_pow_le (c := c21) 2 1 hU hV
  have h12 := neg_abs_mul_pow_le (c := c12) 1 2 hU hV
  have h03 := neg_abs_mul_pow_le (c := c03) 0 3 hU hV
  have h40 := neg_abs_mul_pow_le (c := c40) 4 0 hU hV
  have h22 : -(d ^ 2 * irx ^ 2 * iry ^ 2) ≤ (-(d ^ 2)) * U ^ 2 * V ^ 2 := by
    have := neg_abs_mul_pow_le (c := -(d ^ 2)) 2 2 hU hV
    rwa [abs_neg, abs_of_nonneg (sq_nonneg d)] at this
  have h04 := neg_abs_mul_pow_le (c := c04) 0 4 hU hV
  have h50 := neg_abs_mul_pow_le (c := c50) 5 0 hU hV
  have h05 := neg_abs_mul_pow_le (c := c05) 0 5 hU hV
  have h6 : 0 ≤ 20 * U ^ 6 + 10 * V ^ 6 := by positivity
  have hcast : (bertsimasTaylorLBInt m ix1 ix2 iy1 iy2 : ℝ) =
      c00 - (|c10| * irx ^ 1 * iry ^ 0 + |c01| * irx ^ 0 * iry ^ 1 +
        |c20| * irx ^ 2 * iry ^ 0 + |c11| * irx ^ 1 * iry ^ 1 + |c02| * irx ^ 0 * iry ^ 2 +
        |c30| * irx ^ 3 * iry ^ 0 + |c21| * irx ^ 2 * iry ^ 1 + |c12| * irx ^ 1 * iry ^ 2 +
        |c03| * irx ^ 0 * iry ^ 3 + |c40| * irx ^ 4 * iry ^ 0 + d ^ 2 * irx ^ 2 * iry ^ 2 +
        |c04| * irx ^ 0 * iry ^ 4 + |c50| * irx ^ 5 * iry ^ 0 + |c05| * irx ^ 0 * iry ^ 5) := by
    unfold bertsimasTaylorLBInt
    dsimp only
    push_cast
    simp only [iabs_cast, pow_zero, pow_one, mul_one]
    dsimp only [c00, c10, c01, c20, c11, c02, c30, c21, c12, c03, c40, c04, c50, c05,
      d, irx, iry, dZ, ix0Z, iy0Z]
    push_cast; ring
  rw [← hd_cast, hexp, hcast]
  linarith only [h10, h01, h20, h11, h02, h30, h21, h12, h03, h40, h22, h04, h50, h05, h6]

private def checkBertsimasStep (m : ℕ) (ix1 ix2 iy1 iy2 : ℤ) : Bool :=
  let d : ℤ := 2 * (m : ℤ)
  let d2 := d * d; let d6 := d2 * d2 * d2
  decide (-208280 * d6 < 1000 * bertsimasTaylorLBInt m ix1 ix2 iy1 iy2)

private lemma checkBertsimasStep_sound {m : ℕ} {ix1 ix2 iy1 iy2 : ℤ}
    (hm : 0 < m) (hchk : checkBertsimasStep m ix1 ix2 iy1 iy2 = true)
    {x y : ℝ} (hx1 : (ix1 : ℝ) / m ≤ x) (hx2 : x ≤ (ix2 : ℝ) / m)
    (hy1 : (iy1 : ℝ) / m ≤ y) (hy2 : y ≤ (iy2 : ℝ) / m) :
    -(20828 / 1000 : ℝ) < bertsimasPoly x y := by
  unfold checkBertsimasStep at hchk
  dsimp only at hchk
  have hdec := of_decide_eq_true hchk
  have h' : (-208280 : ℤ) * (2 * (m : ℤ)) ^ 6 <
      1000 * bertsimasTaylorLBInt m ix1 ix2 iy1 iy2 := by
    convert hdec using 2; ring
  have hreal : (-208280 : ℝ) * (2 * (m : ℝ)) ^ 6 <
      1000 * (bertsimasTaylorLBInt m ix1 ix2 iy1 iy2 : ℝ) := by exact_mod_cast h'
  have hpoly := bertsimasTaylorLBInt_le hm hx1 hx2 hy1 hy2
  have hpos : (0 : ℝ) < 10000 * (2 * (m : ℝ)) ^ 6 := by positivity
  have hmul : 10000 * (2 * (m : ℝ)) ^ 6 * -(20828 / 1000 : ℝ) <
      10000 * (2 * (m : ℝ)) ^ 6 * bertsimasPoly x y := by linarith
  exact lt_of_mul_lt_mul_left hmul hpos.le

private def checkBertsimasOutBox : ℕ → ℕ → ℤ → ℤ → ℤ → ℤ → Bool
  | 0, m, ix1, ix2, iy1, iy2 => checkBertsimasStep m ix1 ix2 iy1 iy2
  | k + 1, m, ix1, ix2, iy1, iy2 =>
    if checkBertsimasStep m ix1 ix2 iy1 iy2 then true
    else if ix2 - ix1 ≥ iy2 - iy1 then
      if ix2 - ix1 ≥ 2 then
        let xm := (ix1 + ix2) / 2
        checkBertsimasOutBox k m ix1 xm iy1 iy2 && checkBertsimasOutBox k m xm ix2 iy1 iy2
      else
        checkBertsimasOutBox k (2 * m) (2 * ix1) (ix1 + ix2) (2 * iy1) (2 * iy2) &&
          checkBertsimasOutBox k (2 * m) (ix1 + ix2) (2 * ix2) (2 * iy1) (2 * iy2)
    else
      if iy2 - iy1 ≥ 2 then
        let ym := (iy1 + iy2) / 2
        checkBertsimasOutBox k m ix1 ix2 iy1 ym && checkBertsimasOutBox k m ix1 ix2 ym iy2
      else
        checkBertsimasOutBox k (2 * m) (2 * ix1) (2 * ix2) (2 * iy1) (iy1 + iy2) &&
          checkBertsimasOutBox k (2 * m) (2 * ix1) (2 * ix2) (iy1 + iy2) (2 * iy2)

private lemma scale_double_div {m : ℕ} (hm : 0 < m) (a : ℤ) :
    ((2 * a : ℤ) : ℝ) / ((2 * m : ℕ) : ℝ) = (a : ℝ) / m := by
  have hm0 : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  push_cast; field_simp

private lemma checkBertsimasOutBox_sound : ∀ (fuel m : ℕ) (ix1 ix2 iy1 iy2 : ℤ),
    0 < m → checkBertsimasOutBox fuel m ix1 ix2 iy1 iy2 = true →
    ∀ {x y : ℝ}, (ix1 : ℝ) / m ≤ x → x ≤ (ix2 : ℝ) / m →
      (iy1 : ℝ) / m ≤ y → y ≤ (iy2 : ℝ) / m →
      -(20828 / 1000 : ℝ) < bertsimasPoly x y
  | 0, m, ix1, ix2, iy1, iy2, hm, hchk, _x, _y, hx1, hx2, hy1, hy2 =>
    checkBertsimasStep_sound hm hchk hx1 hx2 hy1 hy2
  | k + 1, m, ix1, ix2, iy1, iy2, hm, hchk, x, y, hx1, hx2, hy1, hy2 => by
    unfold checkBertsimasOutBox at hchk
    by_cases hstep : checkBertsimasStep m ix1 ix2 iy1 iy2 = true
    · exact checkBertsimasStep_sound hm hstep hx1 hx2 hy1 hy2
    · simp only [hstep, Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases hdir : ix2 - ix1 ≥ iy2 - iy1
      · simp only [hdir, ↓reduceIte] at hchk
        by_cases hxw : ix2 - ix1 ≥ 2
        · simp only [hxw, ↓reduceIte, Bool.and_eq_true] at hchk
          let xm := (ix1 + ix2) / 2
          by_cases hle : x ≤ (xm : ℝ) / m
          · exact checkBertsimasOutBox_sound k m ix1 xm iy1 iy2 hm hchk.1 hx1 hle hy1 hy2
          · exact checkBertsimasOutBox_sound k m xm ix2 iy1 iy2 hm hchk.2
              (le_of_not_ge hle) hx2 hy1 hy2
        · simp only [hxw, ↓reduceIte, Bool.and_eq_true] at hchk
          have hm2 : 0 < 2 * m := by positivity
          rw [← scale_double_div hm ix1] at hx1; rw [← scale_double_div hm ix2] at hx2
          rw [← scale_double_div hm iy1] at hy1; rw [← scale_double_div hm iy2] at hy2
          by_cases hle : x ≤ ((ix1 + ix2 : ℤ) : ℝ) / ((2 * m : ℕ) : ℝ)
          · exact checkBertsimasOutBox_sound k (2 * m) (2 * ix1) (ix1 + ix2) (2 * iy1) (2 * iy2)
              hm2 hchk.1 hx1 hle hy1 hy2
          · exact checkBertsimasOutBox_sound k (2 * m) (ix1 + ix2) (2 * ix2) (2 * iy1) (2 * iy2)
              hm2 hchk.2 (le_of_not_ge hle) hx2 hy1 hy2
      · simp only [hdir, ↓reduceIte] at hchk
        by_cases hyw : iy2 - iy1 ≥ 2
        · simp only [hyw, ↓reduceIte, Bool.and_eq_true] at hchk
          let ym := (iy1 + iy2) / 2
          by_cases hle : y ≤ (ym : ℝ) / m
          · exact checkBertsimasOutBox_sound k m ix1 ix2 iy1 ym hm hchk.1 hx1 hx2 hy1 hle
          · exact checkBertsimasOutBox_sound k m ix1 ix2 ym iy2 hm hchk.2
              hx1 hx2 (le_of_not_ge hle) hy2
        · simp only [hyw, ↓reduceIte, Bool.and_eq_true] at hchk
          have hm2 : 0 < 2 * m := by positivity
          rw [← scale_double_div hm ix1] at hx1; rw [← scale_double_div hm ix2] at hx2
          rw [← scale_double_div hm iy1] at hy1; rw [← scale_double_div hm iy2] at hy2
          by_cases hle : y ≤ ((iy1 + iy2 : ℤ) : ℝ) / ((2 * m : ℕ) : ℝ)
          · exact checkBertsimasOutBox_sound k (2 * m) (2 * ix1) (2 * ix2) (2 * iy1) (iy1 + iy2)
              hm2 hchk.1 hx1 hx2 hy1 hle
          · exact checkBertsimasOutBox_sound k (2 * m) (2 * ix1) (2 * ix2) (iy1 + iy2) (2 * iy2)
              hm2 hchk.2 hx1 hx2 (le_of_not_ge hle) hy2

private lemma checkBertsimasOut_all_eq_true :
    (checkBertsimasOutBox 12 10 (-10) 27 (-5) 44 &&
     checkBertsimasOutBox 12 10 27 29 (-5) 39 &&
     checkBertsimasOutBox 12 10 27 29 41 44 &&
     checkBertsimasOutBox 12 10 29 32 (-5) 44 &&
     checkBertsimasOutBox 12 100 270 281 390 400 &&
     checkBertsimasOutBox 12 100 270 281 400 402 &&
     checkBertsimasOutBox 12 100 270 281 402 410 &&
     checkBertsimasOutBox 12 100 281 282 390 400 &&
     checkBertsimasOutBox 12 100 281 282 402 410 &&
     checkBertsimasOutBox 12 100 282 290 390 400 &&
     checkBertsimasOutBox 12 100 282 290 400 402 &&
     checkBertsimasOutBox 12 100 282 290 402 410) = true := by decide

private lemma bertsimasPoly_gt_outside_box {x y : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) (32 / 10)) (hy : y ∈ Icc (-(5 / 10) : ℝ) (44 / 10))
    (hout : ¬ (x ∈ Icc (281 / 100 : ℝ) (282 / 100) ∧ y ∈ Icc (4 : ℝ) (402 / 100))) :
    -(20828 / 1000 : ℝ) < bertsimasPoly x y := by
  have hchk := checkBertsimasOut_all_eq_true
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
  have hm1 : (0 : ℕ) < 10 := by norm_num
  have hm2 : (0 : ℕ) < 100 := by norm_num
  rcases le_or_gt x (27 / 10) with hx1 | hx1
  · exact checkBertsimasOutBox_sound 12 10 (-10) 27 (-5) 44 hm1 h1
      (by norm_num; linarith [hx.1]) (by norm_num; linarith)
      (by norm_num; linarith [hy.1]) (by norm_num; linarith [hy.2])
  · rcases le_or_gt (29 / 10) x with hx2 | hx2
    · exact checkBertsimasOutBox_sound 12 10 29 32 (-5) 44 hm1 h4
        (by norm_num; linarith) (by norm_num; linarith [hx.2])
        (by norm_num; linarith [hy.1]) (by norm_num; linarith [hy.2])
    · rcases le_or_gt y (39 / 10) with hy1 | hy1
      · exact checkBertsimasOutBox_sound 12 10 27 29 (-5) 39 hm1 h2
          (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num; linarith [hy.1]) (by norm_num; linarith)
      · rcases le_or_gt (41 / 10) y with hy2 | hy2
        · exact checkBertsimasOutBox_sound 12 10 27 29 41 44 hm1 h3
            (by norm_num; linarith) (by norm_num; linarith)
            (by norm_num; linarith) (by norm_num; linarith [hy.2])
        · rcases lt_or_ge x (281 / 100) with hxL | hxL
          · rcases le_or_gt y 4 with hyB | hyB
            · exact checkBertsimasOutBox_sound 12 100 270 281 390 400 hm2 h5
                (by norm_num; linarith) (by norm_num; linarith)
                (by norm_num; linarith) (by norm_num; linarith)
            · rcases le_or_gt y (402 / 100) with hyM | hyM
              · exact checkBertsimasOutBox_sound 12 100 270 281 400 402 hm2 h6
                  (by norm_num; linarith) (by norm_num; linarith)
                  (by norm_num; linarith) (by norm_num; linarith)
              · exact checkBertsimasOutBox_sound 12 100 270 281 402 410 hm2 h7
                  (by norm_num; linarith) (by norm_num; linarith)
                  (by norm_num; linarith) (by norm_num; linarith)
          · rcases lt_or_ge (282 / 100) x with hxR | hxR
            · rcases le_or_gt y 4 with hyB | hyB
              · exact checkBertsimasOutBox_sound 12 100 282 290 390 400 hm2 h10
                  (by norm_num; linarith) (by norm_num; linarith)
                  (by norm_num; linarith) (by norm_num; linarith)
              · rcases le_or_gt y (402 / 100) with hyM | hyM
                · exact checkBertsimasOutBox_sound 12 100 282 290 400 402 hm2 h11
                    (by norm_num; linarith) (by norm_num; linarith)
                    (by norm_num; linarith) (by norm_num; linarith)
                · exact checkBertsimasOutBox_sound 12 100 282 290 402 410 hm2 h12
                    (by norm_num; linarith) (by norm_num; linarith)
                    (by norm_num; linarith) (by norm_num; linarith)
            · rcases lt_or_ge y 4 with hyB | hyB
              · exact checkBertsimasOutBox_sound 12 100 281 282 390 400 hm2 h8
                  (by norm_num; linarith) (by norm_num; linarith)
                  (by norm_num; linarith) (by norm_num; linarith)
              · rcases lt_or_ge (402 / 100) y with hyT | hyT
                · exact checkBertsimasOutBox_sound 12 100 281 282 402 410 hm2 h9
                    (by norm_num; linarith) (by norm_num; linarith)
                    (by norm_num; linarith) (by norm_num; linarith)
                · exact absurd ⟨⟨hxL, hxR⟩, ⟨hyB, hyT⟩⟩ hout

/-- **Global optimality on the continuous Bertsimas domain** (`supplementary.tex:237`):
`bertsimasPoly` and `bertsimasObj` attain their global minimum over $[-1, 3.2] \times [-0.5, 4.4]$
at an interior joint stationary point $(x^*, y^*) \in (2.815, 2.816) \times (4.008, 4.009)$. -/
theorem exists_isMinOn_bertsimasObj_Icc :
    ∃ xstar ∈ Ioo (2815 / 1000 : ℝ) (2816 / 1000),
      ∃ ystar ∈ Ioo (4008 / 1000 : ℝ) (4009 / 1000),
        HasFDerivAt (fun p : ℝ × ℝ ↦ bertsimasPoly p.1 p.2) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (xstar, ystar) ∧
          (∀ x ∈ Icc (-1 : ℝ) (32 / 10), ∀ y ∈ Icc (-(5 / 10) : ℝ) (44 / 10),
            bertsimasPoly xstar ystar ≤ bertsimasPoly x y ∧
              bertsimasObj xstar ystar ≤ bertsimasObj x y) := by
  let D : Set (ℝ × ℝ) := Icc (-1 : ℝ) (32 / 10) ×ˢ Icc (-(5 / 10) : ℝ) (44 / 10)
  let f : ℝ × ℝ → ℝ := fun p ↦ bertsimasPoly p.1 p.2
  have hcomp : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have hne : D.Nonempty := ⟨(2815 / 1000, 4009 / 1000), by norm_num, by norm_num⟩
  have hcont : ContinuousOn f D :=
    (continuous_iff_continuousAt.mpr fun p ↦
      (hasFDerivAt_bertsimasPoly p).continuousAt).continuousOn
  obtain ⟨⟨xstar, ystar⟩, hxy, hmin⟩ := hcomp.exists_isMinOn hne hcont
  have hwitness : bertsimasPoly (2815 / 1000) (4009 / 1000) < -(20828 / 1000) := by
    rw [bertsimasPoly_def]; norm_num
  have hmin_le_wit : f (xstar, ystar) ≤ f (2815 / 1000, 4009 / 1000) :=
    hmin (show ((2815 / 1000 : ℝ), (4009 / 1000 : ℝ)) ∈ D from ⟨by norm_num, by norm_num⟩)
  dsimp only [f] at hmin_le_wit
  have hmin_lt : bertsimasPoly xstar ystar < -(20828 / 1000) := hmin_le_wit.trans_lt hwitness
  have hbox : xstar ∈ Icc (281 / 100 : ℝ) (282 / 100) ∧ ystar ∈ Icc (4 : ℝ) (402 / 100) := by
    by_contra hout
    have hgt := bertsimasPoly_gt_outside_box hxy.1 hxy.2 hout
    linarith
  have hmem_open : (xstar, ystar) ∈ Ioo (-1 : ℝ) (32 / 10) ×ˢ Ioo (-(5 / 10) : ℝ) (44 / 10) :=
    ⟨⟨by linarith [hbox.1.1], by linarith [hbox.1.2]⟩,
     ⟨by linarith [hbox.2.1], by linarith [hbox.2.2]⟩⟩
  have hloc : IsLocalMin f (xstar, ystar) := hmin.isLocalMin <|
    Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hmem_open)
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hfd : HasFDerivAt f (0 : (ℝ × ℝ) →L[ℝ] ℝ) (xstar, ystar) := by
    have h0 := hloc.hasFDerivAt_eq_zero (hasFDerivAt_bertsimasPoly (xstar, ystar))
    exact h0 ▸ hasFDerivAt_bertsimasPoly (xstar, ystar)
  obtain ⟨hx_ioo, hy_ioo⟩ :=
    bertsimasPoly_mem_box_of_hasDerivAt_zero hbox.1.1 hbox.1.2 hbox.2.1 hbox.2.2 hfd
  refine ⟨xstar, hx_ioo, ystar, hy_ioo, hfd, fun x hx y hy ↦ ?_⟩
  have hpoly : f (xstar, ystar) ≤ f (x, y) := hmin (show (x, y) ∈ D from ⟨hx, hy⟩)
  dsimp only [f] at hpoly
  exact ⟨hpoly, min_le_min hpoly le_rfl⟩

/-! ### Continuous Cliff global optimality on $[0, 5]^D$ -/

private lemma cliff1D_denom_pos' (x : ℝ) : 0 < 1 + (3 / 10 : ℝ) * Real.exp (6 * x) := by
  have := Real.exp_pos (6 * x); linarith

private lemma exp_pow_lt_of_lt_pow' {q : ℝ} {m k : ℕ} (hq : Real.exp 1 < q) {b : ℝ}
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

private lemma lt_exp_pow_of_pow_lt' {q : ℝ} {m k : ℕ} (hq : q < Real.exp 1) (hq0 : 0 ≤ q)
    {a : ℝ} (hk : k ≠ 0) (hpow : a ^ k < q ^ m) : a < Real.exp ((m : ℝ) / k) := by
  have h1 : (Real.exp ((m : ℝ) / k)) ^ k = Real.exp m := by
    rw [← Real.exp_nat_mul]; congr 1; field_simp
  have h2 : q ^ m ≤ (Real.exp 1) ^ m := pow_le_pow_left₀ hq0 hq.le m
  have h3 : (Real.exp 1) ^ m = Real.exp m := by rw [← Real.exp_nat_mul, mul_one]
  exact lt_of_pow_lt_pow_left₀ k (Real.exp_pos _).le (by linarith)

private lemma cliff1D_deriv_strictMono_half {a b : ℝ} (ha : 1 / 2 ≤ a) (hab : a < b) :
    -(18 * Real.exp (6 * a)) / (1 + (3 / 10) * Real.exp (6 * a)) ^ 2 + (4 / 10) * a <
      -(18 * Real.exp (6 * b)) / (1 + (3 / 10) * Real.exp (6 * b)) ^ 2 + (4 / 10) * b := by
  have he3_lo : (20 : ℝ) < Real.exp (3 / 1 : ℝ) := by
    simpa using lt_exp_pow_of_pow_lt' (m := 3) (k := 1) (a := 20) Real.exp_one_gt_d9
      (by norm_num) one_ne_zero (by norm_num)
  norm_num at he3_lo
  have hea_lo : 20 < Real.exp (6 * a) :=
    he3_lo.trans_le (Real.exp_le_exp.mpr (by linarith))
  have he_lt : Real.exp (6 * a) < Real.exp (6 * b) := Real.exp_lt_exp.mpr (by linarith)
  have hda : 0 < 1 + (3 / 10 : ℝ) * Real.exp (6 * a) := cliff1D_denom_pos' a
  have hdb : 0 < 1 + (3 / 10 : ℝ) * Real.exp (6 * b) := cliff1D_denom_pos' b
  have hfrac :
      (18 * Real.exp (6 * b)) / (1 + (3 / 10) * Real.exp (6 * b)) ^ 2 <
        (18 * Real.exp (6 * a)) / (1 + (3 / 10) * Real.exp (6 * a)) ^ 2 := by
    rw [div_lt_div_iff₀ (sq_pos_of_pos hdb) (sq_pos_of_pos hda)]
    have hid :
        18 * Real.exp (6 * a) * (1 + (3 / 10) * Real.exp (6 * b)) ^ 2 -
          18 * Real.exp (6 * b) * (1 + (3 / 10) * Real.exp (6 * a)) ^ 2 =
        18 * (Real.exp (6 * b) - Real.exp (6 * a)) *
          ((9 / 100) * Real.exp (6 * a) * Real.exp (6 * b) - 1) := by ring
    have hpos : 0 < 18 * (Real.exp (6 * b) - Real.exp (6 * a)) *
        ((9 / 100) * Real.exp (6 * a) * Real.exp (6 * b) - 1) := by
      have h1 : 0 < Real.exp (6 * b) - Real.exp (6 * a) := sub_pos.mpr he_lt
      have h2 : 0 < (9 / 100 : ℝ) * Real.exp (6 * a) * Real.exp (6 * b) - 1 := by nlinarith
      positivity
    linarith
  simp only [neg_div]
  linarith

private lemma cliff1D_deriv_rewrite' (x e : ℝ) (he : 1 + (3 / 10 : ℝ) * e ≠ 0) :
    -(18 * e) / (1 + (3 / 10) * e) ^ 2 + (4 / 10) * x =
      (-(18 * e) + (4 / 10) * x * (1 + (3 / 10) * e) ^ 2) / (1 + (3 / 10) * e) ^ 2 := by
  rw [add_div, mul_div_cancel_right₀ _ (pow_ne_zero 2 he)]

/-- **Global optimality on the 1D continuous Cliff domain** (`supplementary.tex:225–237`):
`cliff1D` attains its global minimum over $[0, 5]$ at an interior stationary point
$x^* \in (37/36, 31/30)$. -/
theorem exists_isMinOn_cliff1D_Icc :
    ∃ xstar ∈ Ioo (37 / 36 : ℝ) (31 / 30),
      HasDerivAt cliff1D 0 xstar ∧
        ∀ x ∈ Icc (0 : ℝ) 5, cliff1D xstar ≤ cliff1D x := by
  have hcomp : IsCompact (Icc (0 : ℝ) 5) := isCompact_Icc
  have hne : (Icc (0 : ℝ) 5).Nonempty := ⟨31 / 30, by norm_num, by norm_num⟩
  have hcont : ContinuousOn cliff1D (Icc (0 : ℝ) 5) :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_cliff1D x).continuousAt).continuousOn
  obtain ⟨xstar, hxstar, hmin⟩ := hcomp.exists_isMinOn hne hcont
  have he31_lo : (490 : ℝ) < Real.exp (31 / 5 : ℝ) := by
    simpa using lt_exp_pow_of_pow_lt' (m := 31) (k := 5) Real.exp_one_gt_d9 (by norm_num)
      (by norm_num) (by norm_num)
  have hwitness : cliff1D (31 / 30) < 3 / 10 := by
    rw [cliff1D_def]
    have hden : 1 + (3 / 10 : ℝ) * 490 < 1 + (3 / 10) * Real.exp (6 * (31 / 30)) := by
      rw [show 6 * (31 / 30 : ℝ) = 31 / 5 by norm_num]; linarith
    have h1 : 10 / (1 + (3 / 10 : ℝ) * Real.exp (6 * (31 / 30))) < 10 / (1 + (3 / 10) * 490) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hden
    norm_num at h1; linarith
  have hmin_le_wit : cliff1D xstar ≤ cliff1D (31 / 30) :=
    hmin (show (31 / 30 : ℝ) ∈ Icc (0 : ℝ) 5 from ⟨by norm_num, by norm_num⟩)
  have hmin_lt : cliff1D xstar < 3 / 10 := hmin_le_wit.trans_lt hwitness
  have hx_lo : 1 / 2 < xstar := by
    by_contra hle
    have hx_le : xstar ≤ 1 / 2 := not_lt.mp hle
    have he3_hi : Real.exp (3 / 1 : ℝ) < 21 := by
      simpa using exp_pow_lt_of_lt_pow' (m := 3) (k := 1) (b := 21) Real.exp_one_lt_d9
        (by norm_num) (by norm_num)
    norm_num at he3_hi
    have hexp : Real.exp (6 * xstar) < 21 :=
      (Real.exp_le_exp.mpr (by linarith)).trans_lt he3_hi
    have h1 : 10 / (1 + (3 / 10 : ℝ) * 21) <
        10 / (1 + (3 / 10) * Real.exp (6 * xstar)) :=
      div_lt_div_of_pos_left (by norm_num) (cliff1D_denom_pos' xstar) (by linarith)
    have h2 : 0 ≤ (2 / 10 : ℝ) * xstar ^ 2 := by positivity
    rw [cliff1D_def] at hmin_lt; norm_num at h1; linarith
  have hx_hi : xstar < 5 / 4 := by
    have h1 : 0 < 10 / (1 + (3 / 10 : ℝ) * Real.exp (6 * xstar)) :=
      div_pos (by norm_num) (cliff1D_denom_pos' xstar)
    rw [cliff1D_def] at hmin_lt
    have hsq : xstar ^ 2 < 25 / 16 := by linarith
    nlinarith [hxstar.1]
  have hmem_open : xstar ∈ Ioo (0 : ℝ) 5 := ⟨by linarith, by linarith⟩
  have hloc : IsLocalMin cliff1D xstar := hmin.isLocalMin (Icc_mem_nhds hmem_open.1 hmem_open.2)
  have hdx : HasDerivAt cliff1D 0 xstar :=
    (hloc.hasDerivAt_eq_zero (hasDerivAt_cliff1D xstar)) ▸ hasDerivAt_cliff1D xstar
  have hd0 : -(18 * Real.exp (6 * xstar)) / (1 + (3 / 10) * Real.exp (6 * xstar)) ^ 2 +
      (4 / 10) * xstar = 0 := (hasDerivAt_cliff1D xstar).unique hdx
  have hd_lo : -(18 * Real.exp (6 * (37 / 36 : ℝ))) /
      (1 + (3 / 10) * Real.exp (6 * (37 / 36))) ^ 2 + (4 / 10) * (37 / 36) < 0 := by
    have he_hi : Real.exp (37 / 6 : ℝ) < 477 := by
      simpa using exp_pow_lt_of_lt_pow' (m := 37) (k := 6) Real.exp_one_lt_d9 (by norm_num)
        (by norm_num)
    have he_lo : (400 : ℝ) < Real.exp (37 / 6 : ℝ) := by
      simpa using lt_exp_pow_of_pow_lt' (m := 37) (k := 6) Real.exp_one_gt_d9 (by norm_num)
        (by norm_num) (by norm_num)
    rw [show 6 * (37 / 36 : ℝ) = 37 / 6 by norm_num,
      cliff1D_deriv_rewrite' (37 / 36) (Real.exp (37 / 6)) (by linarith)]
    exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
  have hd_hi : 0 < -(18 * Real.exp (6 * (31 / 30 : ℝ))) /
      (1 + (3 / 10) * Real.exp (6 * (31 / 30))) ^ 2 + (4 / 10) * (31 / 30) := by
    rw [show 6 * (31 / 30 : ℝ) = 31 / 5 by norm_num,
      cliff1D_deriv_rewrite' (31 / 30) (Real.exp (31 / 5)) (by linarith)]
    exact div_pos (by nlinarith) (by positivity)
  have hx_gt : (37 / 36 : ℝ) < xstar := by
    by_contra hle
    rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hlt
    · linarith
    · have hmono := cliff1D_deriv_strictMono_half hx_lo.le hlt
      linarith
  have hx_lt : xstar < 31 / 30 := by
    by_contra hle
    rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hlt
    · linarith
    · have hmono := cliff1D_deriv_strictMono_half (by norm_num) hlt
      linarith
  exact ⟨xstar, ⟨hx_gt, hx_lt⟩, hdx, hmin⟩

/-- **Global optimality on the $D$-dimensional continuous Cliff domain**
(`supplementary.tex:225–237`): `cliffObj` attains its global minimum over $[0, 5]^D$ at an
interior stationary point $\bm{x}^* \in (37/36, 31/30)^D$ with `HasFDerivAt cliffObj 0 x*`. -/
theorem exists_isMinOn_cliffObj_Icc (D : ℕ) :
    ∃ xstar ∈ Set.pi Set.univ (fun _ : Fin D ↦ Ioo (37 / 36 : ℝ) (31 / 30)),
      HasFDerivAt cliffObj (0 : (Fin D → ℝ) →L[ℝ] ℝ) xstar ∧
        ∀ x ∈ Set.pi Set.univ (fun _ : Fin D ↦ Icc (0 : ℝ) 5),
          cliffObj xstar ≤ cliffObj x := by
  obtain ⟨x₀, hx₀, hd₀, hmin₀⟩ := exists_isMinOn_cliff1D_Icc
  refine ⟨fun _ ↦ x₀, fun _ _ ↦ hx₀, ?_, fun x hx ↦ ?_⟩
  · have heq := (hasDerivAt_cliff1D x₀).unique hd₀
    convert hasFDerivAt_cliffObj (fun _ : Fin D ↦ x₀) using 1
    simp [heq]
  · rw [cliffObj_def, cliffObj_def]
    exact Finset.sum_le_sum fun d _ ↦ hmin₀ (x d) (hx d (Set.mem_univ d))

/-! ### Continuous Sine global optimality on $[-1, 1]^D$ -/

/-- **Global optimality on the 1D continuous Sine domain** (`supplementary.tex:228–237`):
`sine1D` attains its global minimum over $[-1, 1]$ at an interior stationary point
$x^* \in (-0.854, -0.852)$. -/
theorem exists_isMinOn_sine1D_Icc :
    ∃ xstar ∈ Ioo (-(854 / 1000) : ℝ) (-(852 / 1000)),
      HasDerivAt sine1D 0 xstar ∧
        ∀ x ∈ Icc (-1 : ℝ) 1, sine1D xstar ≤ sine1D x := by
  have hcomp : IsCompact (Icc (-1 : ℝ) 1) := isCompact_Icc
  have hsqrt_le : Real.sqrt (3 / 4 : ℝ) ≤ 1 := by
    rw [Real.sqrt_le_one]; norm_num
  have hsqrt_gt : (86 / 100 : ℝ) < Real.sqrt (3 / 4) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hwitness_mem : -Real.sqrt (3 / 4 : ℝ) ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith, by linarith [Real.sqrt_nonneg (3 / 4 : ℝ)]⟩
  have hcont : ContinuousOn sine1D (Icc (-1 : ℝ) 1) :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_sine1D x).continuousAt).continuousOn
  obtain ⟨xstar, hxstar, hmin⟩ := hcomp.exists_isMinOn ⟨_, hwitness_mem⟩ hcont
  have hmin_lt : sine1D xstar < -(42 / 100) := by
    have h1 : sine1D xstar ≤ sine1D (-Real.sqrt (3 / 4)) := hmin hwitness_mem
    rw [sine1D_at_neg_sqrt_three_fourths] at h1
    linarith
  have hx_sq : 1 / 2 < xstar ^ 2 := by
    by_contra hle
    have hle' : xstar ^ 2 ≤ 1 / 2 := not_lt.mp hle
    have harg_nn : 0 ≤ 2 * Real.pi * xstar ^ 2 := by positivity
    have harg_le : 2 * Real.pi * xstar ^ 2 ≤ Real.pi := by nlinarith [Real.pi_pos]
    have hsin : 0 ≤ Real.sin (2 * Real.pi * xstar ^ 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi harg_nn harg_le
    have hquad : -(1 / 100 : ℝ) ≤ xstar ^ 2 + (2 / 10) * xstar := by
      nlinarith [sq_nonneg (xstar + 1 / 10)]
    rw [sine1D_def] at hmin_lt
    linarith
  have hx_neg : xstar < 0 := by
    by_contra hge
    have hnn : 0 ≤ xstar := not_lt.mp hge
    have hgt : (7 / 10 : ℝ) < xstar := by nlinarith
    have hsin : -1 ≤ Real.sin (2 * Real.pi * xstar ^ 2) := Real.neg_one_le_sin _
    rw [sine1D_def] at hmin_lt
    linarith
  have hne_neg1 : xstar ≠ -1 := by
    intro heq
    have hval : sine1D (-1) = 8 / 10 := by
      rw [sine1D_def]; norm_num [Real.sin_two_pi]
    rw [heq, hval] at hmin_lt
    norm_num at hmin_lt
  have hmem_open : xstar ∈ Ioo (-1 : ℝ) 1 := ⟨lt_of_le_of_ne hxstar.1 hne_neg1.symm, by linarith⟩
  have hloc : IsLocalMin sine1D xstar := hmin.isLocalMin (Icc_mem_nhds hmem_open.1 hmem_open.2)
  have hdx : HasDerivAt sine1D 0 xstar :=
    (hloc.hasDerivAt_eq_zero (hasDerivAt_sine1D xstar)) ▸ hasDerivAt_sine1D xstar
  have hd0 : 4 * Real.pi * xstar * Real.cos (2 * Real.pi * xstar ^ 2) +
      2 * xstar + 2 / 10 = 0 := (hasDerivAt_sine1D xstar).unique hdx
  have hcos_eq : ∀ u : ℝ, Real.cos (3 * Real.pi / 2 - u) = -Real.sin u := fun u ↦ by
    rw [show 3 * Real.pi / 2 - u = (Real.pi / 2 - u) + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_two_sub]
  have hpi_lo := Real.pi_gt_d4
  have hpi_hi := Real.pi_lt_d4
  have hx_gt : -(854 / 1000 : ℝ) < xstar := by
    by_contra hle
    have hx_le : xstar ≤ -(854 / 1000) := not_lt.mp hle
    by_cases hsq_case : xstar ≤ -Real.sqrt (3 / 4)
    · have h34 : 3 / 4 ≤ xstar ^ 2 := by
        have hsq34 : (-Real.sqrt (3 / 4 : ℝ)) ^ 2 = 3 / 4 := by
          rw [neg_sq, Real.sq_sqrt (by norm_num)]
        nlinarith
      have hx_sq_le1 : xstar ^ 2 ≤ 1 := by nlinarith [hxstar.1, hx_neg]
      have hcos_nn : 0 ≤ Real.cos (2 * Real.pi * xstar ^ 2) := by
        rw [← Real.cos_sub_two_pi]
        apply Real.cos_nonneg_of_mem_Icc
        exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      have hterm1 : 4 * Real.pi * xstar * Real.cos (2 * Real.pi * xstar ^ 2) ≤ 0 := by
        have hpx : 4 * Real.pi * xstar < 0 := mul_neg_of_pos_of_neg (by positivity) hx_neg
        nlinarith
      linarith
    · have hx_gt_sqrt : -Real.sqrt (3 / 4) < xstar := lt_of_not_ge hsq_case
      have hx_sq_lt : xstar ^ 2 < 3 / 4 := by
        have hsq34 : (-Real.sqrt (3 / 4 : ℝ)) ^ 2 = 3 / 4 := by
          rw [neg_sq, Real.sq_sqrt (by norm_num)]
        nlinarith
      let u : ℝ := (3 / 2 - 2 * xstar ^ 2) * Real.pi
      have hu_pos : 0 < u := by dsimp [u]; nlinarith [Real.pi_pos]
      have hsin_lt : Real.sin u < u := Real.sin_lt hu_pos
      have hcos : Real.cos (2 * Real.pi * xstar ^ 2) = -Real.sin u := by
        rw [show 2 * Real.pi * xstar ^ 2 = 3 * Real.pi / 2 - u by dsimp [u]; ring]
        exact hcos_eq u
      have hmain : 4 * Real.pi * (-xstar) * Real.sin u < 4 * Real.pi * (-xstar) * u :=
        mul_lt_mul_of_pos_left hsin_lt (by have : 0 < -xstar := neg_pos.mpr hx_neg; positivity)
      have hcubic : (-xstar) * (3 - 4 * xstar ^ 2) ≤
          (854 / 1000 : ℝ) * (3 - 4 * (854 / 1000 : ℝ) ^ 2) := by
        have h0 : 0 ≤ (-xstar - 854 / 1000) *
            (4 * xstar ^ 2 - 4 * (854 / 1000) * xstar + 4 * (854 / 1000) ^ 2 - 3) := by
          have ha : 0 ≤ -xstar - 854 / 1000 := by linarith
          have hb : 0 ≤ 4 * xstar ^ 2 - 4 * (854 / 1000) * xstar +
              4 * (854 / 1000) ^ 2 - 3 := by nlinarith
          exact mul_nonneg ha hb
        linarith
      have hpi_sq : Real.pi ^ 2 < 3.1416 ^ 2 := by nlinarith
      have hu_eq : 4 * Real.pi * (-xstar) * u =
          2 * ((-xstar) * (3 - 4 * xstar ^ 2)) * Real.pi ^ 2 := by
        dsimp [u]; ring
      have hu_bound : 4 * Real.pi * (-xstar) * u < 14 / 10 := by
        rw [hu_eq]
        have h1 : 2 * ((-xstar) * (3 - 4 * xstar ^ 2)) * Real.pi ^ 2 ≤
            2 * ((854 / 1000 : ℝ) * (3 - 4 * (854 / 1000 : ℝ) ^ 2)) * Real.pi ^ 2 := by
          nlinarith [sq_nonneg Real.pi]
        nlinarith
      rw [hcos] at hd0
      linarith
  have hx_lt : xstar < -(852 / 1000) := by
    by_contra hge
    have hx_ge : -(852 / 1000) ≤ xstar := not_lt.mp hge
    have hx_sq_le : xstar ^ 2 ≤ (852 / 1000 : ℝ) ^ 2 := by nlinarith
    let u : ℝ := (3 / 2 - 2 * xstar ^ 2) * Real.pi
    have hu_lo : (151 / 1000 : ℝ) ≤ u := by dsimp [u]; nlinarith
    have hu_hi : u ≤ Real.pi / 2 := by dsimp [u]; nlinarith [Real.pi_pos]
    have hsin_mono : Real.sin (151 / 1000) ≤ Real.sin u :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], hu_hi⟩ hu_lo
    have hsin_151 := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 151 / 1000)
    have hsin_lo : (147 / 1000 : ℝ) < Real.sin u := by norm_num at hsin_151; linarith
    have hcos : Real.cos (2 * Real.pi * xstar ^ 2) = -Real.sin u := by
      rw [show 2 * Real.pi * xstar ^ 2 = 3 * Real.pi / 2 - u by dsimp [u]; ring]
      exact hcos_eq u
    have hprod : 4 * 3.1415 * (147 / 1000 : ℝ) * (-xstar) <
        4 * Real.pi * (-xstar) * Real.sin u := by
      have h1 : 4 * 3.1415 * (147 / 1000 : ℝ) < 4 * Real.pi * Real.sin u := by nlinarith
      nlinarith
    rw [hcos] at hd0
    linarith
  exact ⟨xstar, ⟨hx_gt, hx_lt⟩, hdx, hmin⟩

/-- **Global optimality on the $D$-dimensional continuous Sine domain**
(`supplementary.tex:228–237`): `sineObj` attains its global minimum over $[-1, 1]^D$ at an
interior stationary point $\bm{x}^* \in (-0.854, -0.852)^D$ with `HasFDerivAt sineObj 0 x*`. -/
theorem exists_isMinOn_sineObj_Icc (D : ℕ) :
    ∃ xstar ∈ Set.pi Set.univ (fun _ : Fin D ↦ Ioo (-(854 / 1000) : ℝ) (-(852 / 1000))),
      HasFDerivAt sineObj (0 : (Fin D → ℝ) →L[ℝ] ℝ) xstar ∧
        ∀ x ∈ Set.pi Set.univ (fun _ : Fin D ↦ Icc (-1 : ℝ) 1),
          sineObj xstar ≤ sineObj x := by
  obtain ⟨x₀, hx₀, hd₀, hmin₀⟩ := exists_isMinOn_sine1D_Icc
  refine ⟨fun _ ↦ x₀, fun _ _ ↦ hx₀, ?_, fun x hx ↦ ?_⟩
  · have heq := (hasDerivAt_sine1D x₀).unique hd₀
    convert hasFDerivAt_sineObj (fun _ : Fin D ↦ x₀) using 1
    simp [heq]
  · rw [sineObj_def, sineObj_def]
    exact Finset.sum_le_sum fun d _ ↦ hmin₀ (x d) (hx d (Set.mem_univ d))

end Papers.arxiv_2103_03716
