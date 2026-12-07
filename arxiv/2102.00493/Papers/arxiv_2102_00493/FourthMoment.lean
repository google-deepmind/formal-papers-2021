/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edmund Weitz, "Hausdorff's forgotten proof
   that almost all numbers are normal", arXiv:2102.00493v5, https://arxiv.org/abs/2102.00493v5,
   DOI: https://doi.org/10.1007/s00591-021-00303-w. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Hausdorff's Fourth-Moment Bound for Normal Numbers

Formalization of Section 4 ("The main lemma") of Edmund Weitz, *Hausdorff's forgotten proof that
almost all numbers are normal* (`main.tex`, `arXiv:2102.00493v5`),
proving the binomial fourth-moment estimate generalizing Hausdorff's 1914 base-2 computation to
every integer base $r > 1$.

## Main declarations

* `Papers.«arxiv-2102.00493».hausdorffPoly`, `Papers.«arxiv-2102.00493».hausdorffPoly_def`,
  `Papers.«arxiv-2102.00493».hausdorffPoly_zero`, `Papers.«arxiv-2102.00493».hausdorffPoly_succ`:
  the bivariate polynomial family $f_k(x, y)$ defined recursively by
  $f_0(x, y) = \sum_{p=0}^n \binom{n}{p} x^{sp} y^{n-p}$ and
  $f_{k+1} = x \partial_x f_k - y \partial_y f_k$.
* `Papers.«arxiv-2102.00493».hausdorffPoly_eq_sum`,
  `Papers.«arxiv-2102.00493».hausdorffPoly_zero_eq_pow`: closed-form sum formula
  $f_k(x, y) = \sum_{p=0}^n \binom{n}{p} ((s+1)p - n)^k x^{sp} y^{n-p}$ and the binomial identity
  $f_0(x, y) = (x^s + y)^n$.
* `Papers.«arxiv-2102.00493».hausdorffQuarticFactor`,
  `Papers.«arxiv-2102.00493».hausdorffQuarticFactor_def`,
  `Papers.«arxiv-2102.00493».hausdorffPoly_four_eq_of_le`,
  `Papers.«arxiv-2102.00493».hausdorffPoly_four_eq_zpow`: the quartic factor $Q$ and closed forms
  for $f_4(x, y)$ (using natural powers for $n \ge 4$ on all of $\mathbb{R}^2$, and integer powers
  for all $n \in \mathbb{N}$ whenever $x^s + y \ne 0$).
* `Papers.«arxiv-2102.00493».hausdorffPoly_four_specialized`,
  `Papers.«arxiv-2102.00493».sum_choose_fourth_central_moment_eq`,
  `Papers.«arxiv-2102.00493».sum_choose_fourth_central_moment_eq_int`: specialization at
  $r = s + 1$, $x = r^{-1/s}$, $y = (r - 1)/r$ and the exact fourth central moment identity
  $\sum_{p=0}^n \binom{n}{p} \frac{(r-1)^{n-p}}{r^n} (rp - n)^4 =
    3(r-1)^2 n^2 + (r^3 - 7r^2 + 12r - 6)n$.
* `Papers.«arxiv-2102.00493».hausdorffFourthMomentConst`,
  `Papers.«arxiv-2102.00493».hausdorffFourthMomentConst_def`,
  `Papers.«arxiv-2102.00493».hausdorffFourthMomentConst_pos`,
  `Papers.«arxiv-2102.00493».hausdorffFourthMomentConst_two`,
  `Papers.«arxiv-2102.00493».sum_choose_fourth_moment_le_hausdorffFourthMomentConst`,
  `Papers.«arxiv-2102.00493».exists_fourth_moment_bound`,
  `Papers.«arxiv-2102.00493».exists_fourth_moment_bound_int`,
  `Papers.«arxiv-2102.00493».sum_choose_fourth_moment_two_le`: explicit sharp constant witness
  $D(r)$, Lemma 4.1 for natural and integer bases $r > 1$, and Hausdorff's base-2 benchmark
  ($D = 3/16$).

## Source correspondence

* `main.tex`, Section 4 ("The main lemma", lines 307–350):
  - lines 320–321: `Papers.«arxiv-2102.00493».hausdorffPoly`,
    `Papers.«arxiv-2102.00493».hausdorffPoly_def`, `Papers.«arxiv-2102.00493».hausdorffPoly_zero`,
    `Papers.«arxiv-2102.00493».hausdorffPoly_succ`.
  - Equation (3) (`\label{binom}`, line 323): `Papers.«arxiv-2102.00493».hausdorffPoly_eq_sum`.
  - line 328: `Papers.«arxiv-2102.00493».hausdorffPoly_zero_eq_pow`.
  - lines 331–335: `Papers.«arxiv-2102.00493».hausdorffQuarticFactor`,
    `Papers.«arxiv-2102.00493».hausdorffQuarticFactor_def`,
    `Papers.«arxiv-2102.00493».hausdorffPoly_four_eq_of_le`,
    `Papers.«arxiv-2102.00493».hausdorffPoly_four_eq_zpow`.
  - lines 337–348: `Papers.«arxiv-2102.00493».hausdorffPoly_four_specialized`,
    `Papers.«arxiv-2102.00493».sum_choose_fourth_central_moment_eq`.
  - Lemma 4.1 (`\label{lem-main}`, lines 312–316, 349):
    `Papers.«arxiv-2102.00493».hausdorffFourthMomentConst`,
    `Papers.«arxiv-2102.00493».hausdorffFourthMomentConst_pos`,
    `Papers.«arxiv-2102.00493».sum_choose_fourth_moment_le_hausdorffFourthMomentConst`,
    `Papers.«arxiv-2102.00493».exists_fourth_moment_bound`,
    `Papers.«arxiv-2102.00493».exists_fourth_moment_bound_int`,
    `Papers.«arxiv-2102.00493».sum_choose_fourth_moment_two_le`.
-/

@[expose] public section

namespace Papers.arxiv_2102_00493

/-! ### 1. Recursive bivariate polynomial family and Equation (3) -/

/-- Recursive bivariate polynomial family `f_k(x, y)` used in Hausdorff's fourth-moment
computation, starting from `f_0(x, y) = ∑ p ≤ n, (n.choose p) * x ^ (s * p) * y ^ (n - p)` and
iterating the Euler-type differential operator `x ∂_x - y ∂_y`. -/
noncomputable def hausdorffPoly (s n : ℕ) : ℕ → ℝ → ℝ → ℝ
  | 0, x, y => ∑ p ∈ Finset.range (n + 1), (n.choose p : ℝ) * x ^ (s * p) * y ^ (n - p)
  | k + 1, x, y =>
      x * deriv (fun x' ↦ hausdorffPoly s n k x' y) x -
        y * deriv (fun y' ↦ hausdorffPoly s n k x y') y

/-- Definitional equation for `Papers.«arxiv-2102.00493».hausdorffPoly`. -/
theorem hausdorffPoly_def (s n k : ℕ) (x y : ℝ) :
    hausdorffPoly s n k x y =
      match k with
      | 0 => ∑ p ∈ Finset.range (n + 1), (n.choose p : ℝ) * x ^ (s * p) * y ^ (n - p)
      | j + 1 =>
          x * deriv (fun x' ↦ hausdorffPoly s n j x' y) x -
            y * deriv (fun y' ↦ hausdorffPoly s n j x y') y := by
  cases k <;> rfl

/-- Base case `k = 0` of `Papers.«arxiv-2102.00493».hausdorffPoly`. -/
@[simp, grind =]
theorem hausdorffPoly_zero (s n : ℕ) (x y : ℝ) :
    hausdorffPoly s n 0 x y =
      ∑ p ∈ Finset.range (n + 1), (n.choose p : ℝ) * x ^ (s * p) * y ^ (n - p) :=
  rfl

/-- Successor step of `Papers.«arxiv-2102.00493».hausdorffPoly`. -/
@[simp, grind =]
theorem hausdorffPoly_succ (s n k : ℕ) (x y : ℝ) :
    hausdorffPoly s n (k + 1) x y =
      x * deriv (fun x' ↦ hausdorffPoly s n k x' y) x -
        y * deriv (fun y' ↦ hausdorffPoly s n k x y') y :=
  rfl

private lemma mul_natCast_pow_sub_one (x : ℝ) (m : ℕ) :
    x * ((m : ℝ) * x ^ (m - 1)) = (m : ℝ) * x ^ m := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel, pow_succ]
    ring

/-- Closed-form sum representation of `Papers.«arxiv-2102.00493».hausdorffPoly` for every
order `k`. -/
theorem hausdorffPoly_eq_sum (s n k : ℕ) (x y : ℝ) :
    hausdorffPoly s n k x y =
      ∑ p ∈ Finset.range (n + 1),
        (n.choose p : ℝ) * (((s + 1 : ℕ) * p : ℝ) - (n : ℝ)) ^ k *
          x ^ (s * p) * y ^ (n - p) := by
  induction k generalizing x y with
  | zero =>
    simp [hausdorffPoly_zero]
  | succ k ih =>
    rw [hausdorffPoly_succ]
    have hfx :
        (fun x' ↦ hausdorffPoly s n k x' y) =
          fun x' ↦ ∑ p ∈ Finset.range (n + 1),
            (n.choose p : ℝ) * (((s + 1 : ℕ) * p : ℝ) - (n : ℝ)) ^ k *
              x' ^ (s * p) * y ^ (n - p) :=
      funext fun x' ↦ ih x' y
    have hfy :
        (fun y' ↦ hausdorffPoly s n k x y') =
          fun y' ↦ ∑ p ∈ Finset.range (n + 1),
            (n.choose p : ℝ) * (((s + 1 : ℕ) * p : ℝ) - (n : ℝ)) ^ k *
              x ^ (s * p) * y' ^ (n - p) :=
      funext fun y' ↦ ih x y'
    have hdx :
        HasDerivAt (fun x' ↦ hausdorffPoly s n k x' y)
          (∑ p ∈ Finset.range (n + 1),
            (n.choose p : ℝ) * (((s + 1 : ℕ) * p : ℝ) - (n : ℝ)) ^ k *
              (((s * p : ℕ) : ℝ) * x ^ (s * p - 1)) * y ^ (n - p)) x := by
      rw [hfx]
      refine HasDerivAt.fun_sum fun p _ ↦ ?_
      exact HasDerivAt.congr_deriv
        (HasDerivAt.mul_const (HasDerivAt.const_mul _ (hasDerivAt_pow (s * p) x)) _) (by ring)
    have hdy :
        HasDerivAt (fun y' ↦ hausdorffPoly s n k x y')
          (∑ p ∈ Finset.range (n + 1),
            (n.choose p : ℝ) * (((s + 1 : ℕ) * p : ℝ) - (n : ℝ)) ^ k *
              x ^ (s * p) * (((n - p : ℕ) : ℝ) * y ^ (n - p - 1))) y := by
      rw [hfy]
      refine HasDerivAt.fun_sum fun p _ ↦ ?_
      exact HasDerivAt.const_mul _ (hasDerivAt_pow (n - p) y)
    rw [hdx.deriv, hdy.deriv, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpn : p ≤ n := Finset.mem_range_succ_iff.mp hp
    have hsub : ((n - p : ℕ) : ℝ) = (n : ℝ) - (p : ℝ) := Nat.cast_sub hpn
    have hx_pow : x * (((s * p : ℕ) : ℝ) * x ^ (s * p - 1)) = ((s * p : ℕ) : ℝ) * x ^ (s * p) :=
      mul_natCast_pow_sub_one x (s * p)
    have hy_pow : y * (((n - p : ℕ) : ℝ) * y ^ (n - p - 1)) = ((n - p : ℕ) : ℝ) * y ^ (n - p) :=
      mul_natCast_pow_sub_one y (n - p)
    calc
      x * ((n.choose p : ℝ) * (((s + 1 : ℕ) * p : ℝ) - (n : ℝ)) ^ k *
          (((s * p : ℕ) : ℝ) * x ^ (s * p - 1)) * y ^ (n - p)) -
        y * ((n.choose p : ℝ) * (((s + 1 : ℕ) * p : ℝ) - (n : ℝ)) ^ k *
          x ^ (s * p) * (((n - p : ℕ) : ℝ) * y ^ (n - p - 1)))
        = (n.choose p : ℝ) * (((s + 1 : ℕ) * p : ℝ) - (n : ℝ)) ^ k *
            ((x * (((s * p : ℕ) : ℝ) * x ^ (s * p - 1))) * y ^ (n - p) -
              x ^ (s * p) * (y * (((n - p : ℕ) : ℝ) * y ^ (n - p - 1)))) := by ring
      _ = (n.choose p : ℝ) * (((s + 1 : ℕ) * p : ℝ) - (n : ℝ)) ^ k *
            ((((s * p : ℕ) : ℝ) - ((n - p : ℕ) : ℝ)) * x ^ (s * p) * y ^ (n - p)) := by
          rw [hx_pow, hy_pow]
          ring
      _ = (n.choose p : ℝ) * (((s + 1 : ℕ) * p : ℝ) - (n : ℝ)) ^ (k + 1) *
            x ^ (s * p) * y ^ (n - p) := by
          rw [hsub, pow_succ]
          push_cast
          ring

/-- Binomial identity `hausdorffPoly s n 0 x y = (x ^ s + y) ^ n`. -/
theorem hausdorffPoly_zero_eq_pow (s n : ℕ) (x y : ℝ) :
    hausdorffPoly s n 0 x y = (x ^ s + y) ^ n := by
  rw [hausdorffPoly_zero, add_pow]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← pow_mul]
  ring

/-! ### 2. Quartic factor Q and closed forms for f_4 -/

/-- The quartic factor `Q` appearing in `f_4(x, y) = n * (x ^ s + y) ^ (n - 4) * Q`. -/
noncomputable def hausdorffQuarticFactor (s n : ℕ) (x y : ℝ) : ℝ :=
  6 * (n : ℝ) ^ 2 * ((s : ℝ) + 1) ^ 2 * x ^ s * y * ((s : ℝ) * x ^ s - y) ^ 2 +
    (n : ℝ) ^ 3 * ((s : ℝ) * x ^ s - y) ^ 4 +
    ((s : ℝ) + 1) ^ 4 * x ^ s * y * (x ^ (2 * s) - 4 * x ^ s * y + y ^ 2) +
    (n : ℝ) * ((s : ℝ) + 1) ^ 3 * x ^ s * y *
      (7 * ((s : ℝ) + 1) * x ^ s * y - 4 * (s : ℝ) * x ^ (2 * s) - 4 * y ^ 2)

/-- Definitional equation for `Papers.«arxiv-2102.00493».hausdorffQuarticFactor`. -/
theorem hausdorffQuarticFactor_def (s n : ℕ) (x y : ℝ) :
    hausdorffQuarticFactor s n x y =
      6 * (n : ℝ) ^ 2 * ((s : ℝ) + 1) ^ 2 * x ^ s * y * ((s : ℝ) * x ^ s - y) ^ 2 +
        (n : ℝ) ^ 3 * ((s : ℝ) * x ^ s - y) ^ 4 +
        ((s : ℝ) + 1) ^ 4 * x ^ s * y * (x ^ (2 * s) - 4 * x ^ s * y + y ^ 2) +
        (n : ℝ) * ((s : ℝ) + 1) ^ 3 * x ^ s * y *
          (7 * ((s : ℝ) + 1) * x ^ s * y - 4 * (s : ℝ) * x ^ (2 * s) - 4 * y ^ 2) :=
  rfl

private lemma hausdorff_step {s m : ℕ} {f g : ℝ → ℝ → ℝ}
    {G Gu Gv : ℝ → ℝ → ℝ}
    (hf : ∀ x y : ℝ, f x y = (x ^ s + y) ^ (m + 1) * G (x ^ s) y)
    (hGu : ∀ u v : ℝ, HasDerivAt (fun u' ↦ G u' v) (Gu u v) u)
    (hGv : ∀ u v : ℝ, HasDerivAt (fun v' ↦ G u v') (Gv u v) v)
    (hg : ∀ u v : ℝ,
      g u v = ((m + 1 : ℕ) : ℝ) * ((s : ℝ) * u - v) * G u v +
        (u + v) * ((s : ℝ) * u * Gu u v - v * Gv u v))
    (x y : ℝ) :
    x * deriv (fun x' ↦ f x' y) x - y * deriv (fun y' ↦ f x y') y =
      (x ^ s + y) ^ m * g (x ^ s) y := by
  have hfx : (fun x' ↦ f x' y) = fun x' ↦ (x' ^ s + y) ^ (m + 1) * G (x' ^ s) y :=
    funext fun x' ↦ hf x' y
  have hfy : (fun y' ↦ f x y') = fun y' ↦ (x ^ s + y') ^ (m + 1) * G (x ^ s) y' :=
    funext fun y' ↦ hf x y'
  have hxs : HasDerivAt (fun x' ↦ x' ^ s) ((s : ℝ) * x ^ (s - 1)) x := hasDerivAt_pow s x
  have hpow_x :
      HasDerivAt (fun x' ↦ (x' ^ s + y) ^ (m + 1))
        (((m + 1 : ℕ) : ℝ) * (x ^ s + y) ^ m * ((s : ℝ) * x ^ (s - 1))) x := by
    have hcomp :=
      HasDerivAt.comp x (hasDerivAt_pow (m + 1) (x ^ s + y)) (HasDerivAt.add_const y hxs)
    rwa [Nat.add_sub_cancel] at hcomp
  have hG_x : HasDerivAt (fun x' ↦ G (x' ^ s) y) (Gu (x ^ s) y * ((s : ℝ) * x ^ (s - 1))) x :=
    HasDerivAt.comp x (hGu (x ^ s) y) hxs
  have hdx :
      HasDerivAt (fun x' ↦ f x' y)
        (((m + 1 : ℕ) : ℝ) * (x ^ s + y) ^ m * ((s : ℝ) * x ^ (s - 1)) * G (x ^ s) y +
          (x ^ s + y) ^ (m + 1) * (Gu (x ^ s) y * ((s : ℝ) * x ^ (s - 1)))) x := by
    rw [hfx]
    exact HasDerivAt.mul hpow_x hG_x
  have hy_add : HasDerivAt (fun y' ↦ x ^ s + y') 1 y :=
    HasDerivAt.const_add (x ^ s) (hasDerivAt_id y)
  have hpow_y :
      HasDerivAt (fun y' ↦ (x ^ s + y') ^ (m + 1))
        (((m + 1 : ℕ) : ℝ) * (x ^ s + y) ^ m * 1) y := by
    have hcomp := HasDerivAt.comp y (hasDerivAt_pow (m + 1) (x ^ s + y)) hy_add
    rwa [Nat.add_sub_cancel] at hcomp
  have hdy :
      HasDerivAt (fun y' ↦ f x y')
        (((m + 1 : ℕ) : ℝ) * (x ^ s + y) ^ m * 1 * G (x ^ s) y +
          (x ^ s + y) ^ (m + 1) * Gv (x ^ s) y) y := by
    rw [hfy]
    exact HasDerivAt.mul hpow_y (hGv (x ^ s) y)
  have hxs_mul : x * ((s : ℝ) * x ^ (s - 1)) = (s : ℝ) * x ^ s :=
    mul_natCast_pow_sub_one x s
  rw [hdx.deriv, hdy.deriv, hg (x ^ s) y]
  calc
    x * (((m + 1 : ℕ) : ℝ) * (x ^ s + y) ^ m * ((s : ℝ) * x ^ (s - 1)) * G (x ^ s) y +
        (x ^ s + y) ^ (m + 1) * (Gu (x ^ s) y * ((s : ℝ) * x ^ (s - 1)))) -
      y * (((m + 1 : ℕ) : ℝ) * (x ^ s + y) ^ m * 1 * G (x ^ s) y +
        (x ^ s + y) ^ (m + 1) * Gv (x ^ s) y)
      = ((m + 1 : ℕ) : ℝ) * (x ^ s + y) ^ m * (x * ((s : ℝ) * x ^ (s - 1))) * G (x ^ s) y +
          (x ^ s + y) ^ (m + 1) * (Gu (x ^ s) y * (x * ((s : ℝ) * x ^ (s - 1)))) -
          ((m + 1 : ℕ) : ℝ) * (x ^ s + y) ^ m * y * G (x ^ s) y -
          (x ^ s + y) ^ (m + 1) * (y * Gv (x ^ s) y) := by ring
    _ = (x ^ s + y) ^ m *
          (((m + 1 : ℕ) : ℝ) * ((s : ℝ) * x ^ s - y) * G (x ^ s) y +
            (x ^ s + y) * ((s : ℝ) * x ^ s * Gu (x ^ s) y - y * Gv (x ^ s) y)) := by
        rw [hxs_mul, pow_succ]
        ring

private noncomputable def quarticG1 (s n u v : ℝ) : ℝ := n * (s * u - v)

private noncomputable def quarticG2 (s n u v : ℝ) : ℝ :=
  n ^ 2 * (s * u - v) ^ 2 + n * (s + 1) ^ 2 * u * v

private noncomputable def quarticG3 (s n u v : ℝ) : ℝ :=
  n ^ 3 * (s * u - v) ^ 3 + 3 * n ^ 2 * (s + 1) ^ 2 * u * v * (s * u - v) +
    n * (s + 1) ^ 3 * u * v * (v - u)

private lemma hasDerivAt_quarticG1_u (s n u v : ℝ) :
    HasDerivAt (fun u' ↦ quarticG1 s n u' v) (n * s) u := by
  unfold quarticG1
  have hlin := HasDerivAt.sub_const v (HasDerivAt.const_mul s (hasDerivAt_id' u))
  exact HasDerivAt.congr_deriv (HasDerivAt.const_mul n hlin) (by ring)

private lemma hasDerivAt_quarticG1_v (s n u v : ℝ) :
    HasDerivAt (fun v' ↦ quarticG1 s n u v') (-n) v := by
  unfold quarticG1
  have hlin := HasDerivAt.const_sub (s * u) (hasDerivAt_id' v)
  exact HasDerivAt.congr_deriv (HasDerivAt.const_mul n hlin) (by ring)

private lemma hasDerivAt_quarticG2_u (s n u v : ℝ) :
    HasDerivAt (fun u' ↦ quarticG2 s n u' v)
      (2 * n ^ 2 * s * (s * u - v) + n * (s + 1) ^ 2 * v) u := by
  unfold quarticG2
  have hlin := HasDerivAt.sub_const v (HasDerivAt.const_mul s (hasDerivAt_id' u))
  have h1 := HasDerivAt.const_mul (n ^ 2) (HasDerivAt.pow hlin 2)
  have h2 := HasDerivAt.mul_const (HasDerivAt.const_mul (n * (s + 1) ^ 2) (hasDerivAt_id' u)) v
  exact HasDerivAt.congr_deriv (HasDerivAt.add h1 h2) (by ring)

private lemma hasDerivAt_quarticG2_v (s n u v : ℝ) :
    HasDerivAt (fun v' ↦ quarticG2 s n u v')
      (-2 * n ^ 2 * (s * u - v) + n * (s + 1) ^ 2 * u) v := by
  unfold quarticG2
  have hlin := HasDerivAt.const_sub (s * u) (hasDerivAt_id' v)
  have h1 := HasDerivAt.const_mul (n ^ 2) (HasDerivAt.pow hlin 2)
  have h2 := HasDerivAt.const_mul (n * (s + 1) ^ 2 * u) (hasDerivAt_id' v)
  exact HasDerivAt.congr_deriv (HasDerivAt.add h1 h2) (by ring)

private lemma hasDerivAt_quarticG3_u (s n u v : ℝ) :
    HasDerivAt (fun u' ↦ quarticG3 s n u' v)
      (3 * n ^ 3 * s * (s * u - v) ^ 2 + 3 * n ^ 2 * (s + 1) ^ 2 * v * (2 * s * u - v) +
        n * (s + 1) ^ 3 * v * (v - 2 * u)) u := by
  unfold quarticG3
  have hlin : HasDerivAt (fun u' ↦ s * u' - v) s u :=
    HasDerivAt.congr_deriv (HasDerivAt.sub_const v (HasDerivAt.const_mul s (hasDerivAt_id' u)))
      (by ring)
  have h1 := HasDerivAt.const_mul (n ^ 3) (HasDerivAt.pow hlin 3)
  have h2 := HasDerivAt.mul
    (HasDerivAt.mul_const (HasDerivAt.const_mul (3 * n ^ 2 * (s + 1) ^ 2) (hasDerivAt_id' u)) v)
    hlin
  have h3 := HasDerivAt.mul
    (HasDerivAt.mul_const (HasDerivAt.const_mul (n * (s + 1) ^ 3) (hasDerivAt_id' u)) v)
    (HasDerivAt.const_sub v (hasDerivAt_id' u))
  exact HasDerivAt.congr_deriv (HasDerivAt.add (HasDerivAt.add h1 h2) h3) (by ring)

private lemma hasDerivAt_quarticG3_v (s n u v : ℝ) :
    HasDerivAt (fun v' ↦ quarticG3 s n u v')
      (-3 * n ^ 3 * (s * u - v) ^ 2 + 3 * n ^ 2 * (s + 1) ^ 2 * u * (s * u - 2 * v) +
        n * (s + 1) ^ 3 * u * (2 * v - u)) v := by
  unfold quarticG3
  have hlin : HasDerivAt (fun v' ↦ s * u - v') (-1) v :=
    HasDerivAt.congr_deriv (HasDerivAt.const_sub (s * u) (hasDerivAt_id' v)) (by ring)
  have h1 := HasDerivAt.const_mul (n ^ 3) (HasDerivAt.pow hlin 3)
  have h2 := HasDerivAt.mul
    (HasDerivAt.const_mul (3 * n ^ 2 * (s + 1) ^ 2 * u) (hasDerivAt_id' v)) hlin
  have h3 := HasDerivAt.mul
    (HasDerivAt.const_mul (n * (s + 1) ^ 3 * u) (hasDerivAt_id' v))
    (HasDerivAt.sub_const u (hasDerivAt_id' v))
  exact HasDerivAt.congr_deriv (HasDerivAt.add (HasDerivAt.add h1 h2) h3) (by ring)

/-- Closed form for `hausdorffPoly s n 4 x y` using natural powers when `4 ≤ n`. -/
theorem hausdorffPoly_four_eq_of_le (s n : ℕ) (hn : 4 ≤ n) (x y : ℝ) :
    hausdorffPoly s n 4 x y =
      (n : ℝ) * (x ^ s + y) ^ (n - 4) * hausdorffQuarticFactor s n x y := by
  have hm0 : n - 1 + 1 = n := by omega
  have hm1 : n - 2 + 1 = n - 1 := by omega
  have hm2 : n - 3 + 1 = n - 2 := by omega
  have hm3 : n - 4 + 1 = n - 3 := by omega
  have hf0 : ∀ x' y' : ℝ, hausdorffPoly s n 0 x' y' = (x' ^ s + y') ^ (n - 1 + 1) * 1 := by
    intro x' y'
    rw [hm0, hausdorffPoly_zero_eq_pow, mul_one]
  have hf1 : ∀ x' y' : ℝ,
      hausdorffPoly s n 1 x' y' = (x' ^ s + y') ^ (n - 1) * quarticG1 s n (x' ^ s) y' := by
    intro x' y'
    rw [hausdorffPoly_succ]
    refine hausdorff_step (G := fun _ _ ↦ 1) (Gu := fun _ _ ↦ 0) (Gv := fun _ _ ↦ 0)
      hf0 (fun _ _ ↦ hasDerivAt_const _ _) (fun _ _ ↦ hasDerivAt_const _ _) (fun u v ↦ ?_) x' y'
    rw [hm0, quarticG1]
    ring
  have hf2 : ∀ x' y' : ℝ,
      hausdorffPoly s n 2 x' y' = (x' ^ s + y') ^ (n - 2) * quarticG2 s n (x' ^ s) y' := by
    intro x' y'
    rw [hausdorffPoly_succ]
    refine hausdorff_step
      (fun a b ↦ by rw [hm1]; exact hf1 a b)
      (hasDerivAt_quarticG1_u s n) (hasDerivAt_quarticG1_v s n) (fun u v ↦ ?_) x' y'
    have hcast : ((n - 2 + 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [hm1, Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hcast, quarticG1, quarticG2]
    ring
  have hf3 : ∀ x' y' : ℝ,
      hausdorffPoly s n 3 x' y' = (x' ^ s + y') ^ (n - 3) * quarticG3 s n (x' ^ s) y' := by
    intro x' y'
    rw [hausdorffPoly_succ]
    refine hausdorff_step
      (fun a b ↦ by rw [hm2]; exact hf2 a b)
      (hasDerivAt_quarticG2_u s n) (hasDerivAt_quarticG2_v s n) (fun u v ↦ ?_) x' y'
    have hcast : ((n - 3 + 1 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      rw [hm2, Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hcast, quarticG2, quarticG3]
    ring
  rw [hausdorffPoly_succ]
  have h4 :
      x * deriv (fun x' ↦ hausdorffPoly s n 3 x' y) x -
          y * deriv (fun y' ↦ hausdorffPoly s n 3 x y') y =
        (x ^ s + y) ^ (n - 4) *
          ((n : ℝ) *
            (6 * (n : ℝ) ^ 2 * ((s : ℝ) + 1) ^ 2 * x ^ s * y * ((s : ℝ) * x ^ s - y) ^ 2 +
              (n : ℝ) ^ 3 * ((s : ℝ) * x ^ s - y) ^ 4 +
              ((s : ℝ) + 1) ^ 4 * x ^ s * y * ((x ^ s) ^ 2 - 4 * x ^ s * y + y ^ 2) +
              (n : ℝ) * ((s : ℝ) + 1) ^ 3 * x ^ s * y *
                (7 * ((s : ℝ) + 1) * x ^ s * y - 4 * (s : ℝ) * (x ^ s) ^ 2 - 4 * y ^ 2))) := by
    refine hausdorff_step (m := n - 4)
      (f := fun a b ↦ hausdorffPoly s n 3 a b)
      (g := fun u v ↦
        (n : ℝ) *
          (6 * (n : ℝ) ^ 2 * ((s : ℝ) + 1) ^ 2 * u * v * ((s : ℝ) * u - v) ^ 2 +
            (n : ℝ) ^ 3 * ((s : ℝ) * u - v) ^ 4 +
            ((s : ℝ) + 1) ^ 4 * u * v * (u ^ 2 - 4 * u * v + v ^ 2) +
            (n : ℝ) * ((s : ℝ) + 1) ^ 3 * u * v *
              (7 * ((s : ℝ) + 1) * u * v - 4 * (s : ℝ) * u ^ 2 - 4 * v ^ 2)))
      (G := quarticG3 s n)
      (Gu := fun u v ↦
        3 * (n : ℝ) ^ 3 * (s : ℝ) * ((s : ℝ) * u - v) ^ 2 +
          3 * (n : ℝ) ^ 2 * ((s : ℝ) + 1) ^ 2 * v * (2 * (s : ℝ) * u - v) +
          (n : ℝ) * ((s : ℝ) + 1) ^ 3 * v * (v - 2 * u))
      (Gv := fun u v ↦
        -3 * (n : ℝ) ^ 3 * ((s : ℝ) * u - v) ^ 2 +
          3 * (n : ℝ) ^ 2 * ((s : ℝ) + 1) ^ 2 * u * ((s : ℝ) * u - 2 * v) +
          (n : ℝ) * ((s : ℝ) + 1) ^ 3 * u * (2 * v - u))
      (fun a b ↦ hm3 ▸ hf3 a b)
      (hasDerivAt_quarticG3_u s n) (hasDerivAt_quarticG3_v s n) (fun u v ↦ ?_) x y
    have hcast : ((n - 4 + 1 : ℕ) : ℝ) = (n : ℝ) - 3 := by
      rw [hm3, Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hcast, quarticG3]
    ring
  rw [h4, hausdorffQuarticFactor_def, show x ^ (2 * s) = (x ^ s) ^ 2 by rw [← pow_mul, mul_comm]]
  ring

private lemma hausdorffPoly_four_eq_zpow_aux {s n : ℕ} (hn : n < 4) (x y : ℝ)
    (hxy : x ^ s + y ≠ 0) :
    hausdorffPoly s n 4 x y =
      (n : ℝ) * (x ^ s + y) ^ ((n : ℤ) - 4) * hausdorffQuarticFactor s n x y := by
  have hx2 : x ^ (2 * s) = (x ^ s) ^ 2 := by rw [← pow_mul, mul_comm]
  match n with
  | 0 => simp [hausdorffPoly_eq_sum]
  | 1 =>
    have hpow_ne : (x ^ s + y) ^ 3 ≠ 0 := pow_ne_zero 3 hxy
    rw [show ((1 : ℕ) : ℤ) - 4 = -(3 : ℕ) by norm_num, zpow_neg, zpow_natCast, mul_right_comm]
    refine (eq_mul_inv_iff_mul_eq₀ hpow_ne).mpr ?_
    rw [hausdorffPoly_eq_sum, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, mul_zero, pow_zero,
      Nat.sub_zero, Nat.sub_self, mul_one, one_mul, hausdorffQuarticFactor_def, hx2]
    push_cast
    ring
  | 2 =>
    have hpow_ne : (x ^ s + y) ^ 2 ≠ 0 := pow_ne_zero 2 hxy
    rw [show ((2 : ℕ) : ℤ) - 4 = -(2 : ℕ) by norm_num, zpow_neg, zpow_natCast, mul_right_comm]
    refine (eq_mul_inv_iff_mul_eq₀ hpow_ne).mpr ?_
    rw [hausdorffPoly_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hx2s : x ^ (s * 2) = (x ^ s) ^ 2 := by rw [← pow_mul]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, mul_zero, mul_one, pow_zero, pow_one, Nat.sub_zero,
      Nat.sub_self, show (2 - 1 : ℕ) = 1 from rfl, one_mul, hausdorffQuarticFactor_def, hx2, hx2s]
    push_cast
    ring
  | 3 =>
    have hpow_ne : (x ^ s + y) ^ 1 ≠ 0 := pow_ne_zero 1 hxy
    rw [show ((3 : ℕ) : ℤ) - 4 = -(1 : ℕ) by norm_num, zpow_neg, zpow_natCast, mul_right_comm]
    refine (eq_mul_inv_iff_mul_eq₀ hpow_ne).mpr ?_
    rw [hausdorffPoly_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    have hx2s : x ^ (s * 2) = (x ^ s) ^ 2 := by rw [← pow_mul]
    have hx3s : x ^ (s * 3) = (x ^ s) ^ 3 := by rw [← pow_mul]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
      show Nat.choose 3 2 = 3 by decide, Nat.cast_one, Nat.cast_ofNat, mul_zero, mul_one,
      pow_zero, pow_one, Nat.sub_zero, Nat.sub_self, show (3 - 1 : ℕ) = 2 from rfl,
      show (3 - 2 : ℕ) = 1 from rfl, one_mul, hausdorffQuarticFactor_def, hx2, hx2s, hx3s]
    push_cast
    ring
  | k + 4 => omega

/-- Closed form for `hausdorffPoly s n 4 x y` for every `n : ℕ` whenever `x ^ s + y ≠ 0`. -/
theorem hausdorffPoly_four_eq_zpow (s n : ℕ) (x y : ℝ) (hxy : x ^ s + y ≠ 0) :
    hausdorffPoly s n 4 x y =
      (n : ℝ) * (x ^ s + y) ^ ((n : ℤ) - 4) * hausdorffQuarticFactor s n x y := by
  by_cases hn : 4 ≤ n
  · rw [hausdorffPoly_four_eq_of_le s n hn x y]
    have hcast : ((n : ℤ) - 4) = ((n - 4 : ℕ) : ℤ) := by omega
    rw [hcast, zpow_natCast]
  · exact hausdorffPoly_four_eq_zpow_aux (by omega) x y hxy

/-! ### 3. Specialization at `r = s + 1`, `x = (r ^ s⁻¹)⁻¹`, `y = (r - 1) / r` -/

/-- Exact value of `hausdorffPoly s n 4 x y` at `r = s + 1`, `x = ((r : ℝ) ^ ((s : ℝ)⁻¹))⁻¹`,
and `y = ((r : ℝ) - 1) / (r : ℝ)`. -/
theorem hausdorffPoly_four_specialized {s r : ℕ} (hs : 0 < s) (hr : r = s + 1) (n : ℕ) :
    hausdorffPoly s n 4 ((r : ℝ) ^ ((s : ℝ)⁻¹))⁻¹ (((r : ℝ) - 1) / (r : ℝ)) =
      3 * ((r : ℝ) - 1) ^ 2 * (n : ℝ) ^ 2 +
        ((r : ℝ) ^ 3 - 7 * (r : ℝ) ^ 2 + 12 * (r : ℝ) - 6) * (n : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    subst hr
    positivity
  have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  set x : ℝ := ((r : ℝ) ^ ((s : ℝ)⁻¹))⁻¹
  set y : ℝ := ((r : ℝ) - 1) / (r : ℝ)
  have hxs : x ^ s = (r : ℝ)⁻¹ := by
    dsimp [x]
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le, inv_mul_cancel₀ hs_ne,
      Real.rpow_one]
  have hx2s : x ^ (2 * s) = ((r : ℝ) ^ 2)⁻¹ := by
    rw [show 2 * s = s * 2 by ring, pow_mul, hxs, inv_pow]
  have hxy_sum : x ^ s + y = 1 := by
    rw [hxs]
    dsimp [y]
    field_simp
    ring
  have hxy_ne : x ^ s + y ≠ 0 := by
    rw [hxy_sum]
    exact one_ne_zero
  rw [hausdorffPoly_four_eq_zpow s n x y hxy_ne, hxy_sum, one_zpow, mul_one,
    hausdorffQuarticFactor_def, hxs, hx2s]
  have hs_eq : (s : ℝ) = (r : ℝ) - 1 := by
    rw [hr]
    push_cast
    ring
  rw [hs_eq]
  dsimp [y]
  field_simp
  ring

/-- Exact fourth central moment of the binomial distribution `Binomial(n, 1 / r)` scaled by
`(r * n) ^ 4`. -/
theorem sum_choose_fourth_central_moment_eq {r : ℕ} (hr : 1 < r) (n : ℕ) :
    ∑ p ∈ Finset.range (n + 1),
      (n.choose p : ℝ) * (((r : ℝ) - 1) ^ (n - p) / (r : ℝ) ^ n) *
        ((r : ℝ) * (p : ℝ) - (n : ℝ)) ^ 4 =
      3 * ((r : ℝ) - 1) ^ 2 * (n : ℝ) ^ 2 +
        ((r : ℝ) ^ 3 - 7 * (r : ℝ) ^ 2 + 12 * (r : ℝ) - 6) * (n : ℝ) := by
  set s : ℕ := r - 1
  have hs : 0 < s := by omega
  have hr_eq : r = s + 1 := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
  set x : ℝ := ((r : ℝ) ^ ((s : ℝ)⁻¹))⁻¹
  set y : ℝ := ((r : ℝ) - 1) / (r : ℝ)
  have hxs : x ^ s = (r : ℝ)⁻¹ := by
    dsimp [x]
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hs.ne'), Real.rpow_one]
  have hspec := hausdorffPoly_four_specialized hs hr_eq n
  rw [hausdorffPoly_eq_sum] at hspec
  rw [← hspec]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpn : p ≤ n := Finset.mem_range_succ_iff.mp hp
  have hs1 : ((s + 1 : ℕ) : ℝ) = (r : ℝ) := by exact_mod_cast hr_eq.symm
  have hxp : x ^ (s * p) = (r : ℝ)⁻¹ ^ p := by
    rw [pow_mul, hxs]
  have hyp : y ^ (n - p) = ((r : ℝ) - 1) ^ (n - p) / (r : ℝ) ^ (n - p) := by
    dsimp [y]
    rw [div_pow]
  have hrn : (r : ℝ) ^ p * (r : ℝ) ^ (n - p) = (r : ℝ) ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hpn]
  rw [hs1, hxp, hyp, inv_pow]
  field_simp
  rw [show (n.choose p : ℝ) * ((r : ℝ) - 1) ^ (n - p) * ((r : ℝ) * (p : ℝ) - (n : ℝ)) ^ 4 *
        (r : ℝ) ^ p * (r : ℝ) ^ (n - p) =
      (n.choose p : ℝ) * ((r : ℝ) - 1) ^ (n - p) * ((r : ℝ) * (p : ℝ) - (n : ℝ)) ^ 4 *
        ((r : ℝ) ^ p * (r : ℝ) ^ (n - p)) by ring, hrn]
  ring

/-- Integer-base version of `Papers.«arxiv-2102.00493».sum_choose_fourth_central_moment_eq`
for `r > 1`. -/
theorem sum_choose_fourth_central_moment_eq_int {r : ℤ} (hr : 1 < r) (n : ℕ) :
    ∑ p ∈ Finset.range (n + 1),
      (n.choose p : ℝ) * (((r : ℝ) - 1) ^ (n - p) / (r : ℝ) ^ n) *
        ((r : ℝ) * (p : ℝ) - (n : ℝ)) ^ 4 =
      3 * ((r : ℝ) - 1) ^ 2 * (n : ℝ) ^ 2 +
        ((r : ℝ) ^ 3 - 7 * (r : ℝ) ^ 2 + 12 * (r : ℝ) - 6) * (n : ℝ) := by
  lift r to ℕ using (by omega)
  exact_mod_cast sum_choose_fourth_central_moment_eq (by omega) n

/-! ### 4. Explicit constant and Lemma 4.1 -/

/-- Explicit sharp constant witness `D(r)` for Hausdorff's fourth-moment inequality in base `r`. -/
noncomputable def hausdorffFourthMomentConst (r : ℕ) : ℝ :=
  (3 * ((r : ℝ) - 1) ^ 2 + max ((r : ℝ) ^ 3 - 7 * (r : ℝ) ^ 2 + 12 * (r : ℝ) - 6) 0) /
    (r : ℝ) ^ 4

/-- Definitional equation for `Papers.«arxiv-2102.00493».hausdorffFourthMomentConst`. -/
theorem hausdorffFourthMomentConst_def (r : ℕ) :
    hausdorffFourthMomentConst r =
      (3 * ((r : ℝ) - 1) ^ 2 + max ((r : ℝ) ^ 3 - 7 * (r : ℝ) ^ 2 + 12 * (r : ℝ) - 6) 0) /
        (r : ℝ) ^ 4 :=
  rfl

/-- Positivity of `Papers.«arxiv-2102.00493».hausdorffFourthMomentConst r` for every base
`r > 1`. -/
theorem hausdorffFourthMomentConst_pos {r : ℕ} (hr : 1 < r) :
    0 < hausdorffFourthMomentConst r := by
  rw [hausdorffFourthMomentConst_def]
  have hr1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hsub : 0 < (r : ℝ) - 1 := sub_pos.mpr hr1
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith
  have hmax : 0 ≤ max ((r : ℝ) ^ 3 - 7 * (r : ℝ) ^ 2 + 12 * (r : ℝ) - 6) 0 := le_max_right _ _
  positivity

/-- At base `r = 2`, `Papers.«arxiv-2102.00493».hausdorffFourthMomentConst 2` equals Hausdorff's
sharp constant `3 / 16`. -/
@[simp]
theorem hausdorffFourthMomentConst_two : hausdorffFourthMomentConst 2 = 3 / 16 := by
  rw [hausdorffFourthMomentConst_def]
  norm_num

/-- Explicit fourth-moment inequality with constant
`Papers.«arxiv-2102.00493».hausdorffFourthMomentConst r` for all `r > 1` and `n > 0`. -/
theorem sum_choose_fourth_moment_le_hausdorffFourthMomentConst {r : ℕ} (hr : 1 < r)
    {n : ℕ} (hn : 0 < n) :
    ∑ p ∈ Finset.range (n + 1),
      (n.choose p : ℝ) * (((r : ℝ) - 1) ^ (n - p) / (r : ℝ) ^ n) *
        ((p : ℝ) / (n : ℝ) - 1 / (r : ℝ)) ^ 4 ≤
      hausdorffFourthMomentConst r / (n : ℝ) ^ 2 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hden_pos : 0 < ((r : ℝ) * (n : ℝ)) ^ 4 := by positivity
  have hsum :
      ∑ p ∈ Finset.range (n + 1),
        (n.choose p : ℝ) * (((r : ℝ) - 1) ^ (n - p) / (r : ℝ) ^ n) *
          ((p : ℝ) / (n : ℝ) - 1 / (r : ℝ)) ^ 4 =
      (3 * ((r : ℝ) - 1) ^ 2 * (n : ℝ) ^ 2 +
          ((r : ℝ) ^ 3 - 7 * (r : ℝ) ^ 2 + 12 * (r : ℝ) - 6) * (n : ℝ)) /
        ((r : ℝ) * (n : ℝ)) ^ 4 := by
    rw [← sum_choose_fourth_central_moment_eq hr n, eq_div_iff hden_pos.ne', Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hdiff :
        (p : ℝ) / (n : ℝ) - 1 / (r : ℝ) =
          ((r : ℝ) * (p : ℝ) - (n : ℝ)) / ((r : ℝ) * (n : ℝ)) := by
      field_simp
    rw [hdiff, div_pow]
    field_simp
  rw [hsum, hausdorffFourthMomentConst_def]
  have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hpoly_le :
      3 * ((r : ℝ) - 1) ^ 2 * (n : ℝ) ^ 2 +
          ((r : ℝ) ^ 3 - 7 * (r : ℝ) ^ 2 + 12 * (r : ℝ) - 6) * (n : ℝ) ≤
        (3 * ((r : ℝ) - 1) ^ 2 + max ((r : ℝ) ^ 3 - 7 * (r : ℝ) ^ 2 + 12 * (r : ℝ) - 6) 0) *
          (n : ℝ) ^ 2 := by
    set B : ℝ := (r : ℝ) ^ 3 - 7 * (r : ℝ) ^ 2 + 12 * (r : ℝ) - 6
    have hB1 : B * (n : ℝ) ≤ max B 0 * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left B 0) hn_pos.le
    have hB2 : max B 0 * (n : ℝ) ≤ max B 0 * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hn_le_sq (le_max_right B 0)
    nlinarith
  calc
    (3 * ((r : ℝ) - 1) ^ 2 * (n : ℝ) ^ 2 +
        ((r : ℝ) ^ 3 - 7 * (r : ℝ) ^ 2 + 12 * (r : ℝ) - 6) * (n : ℝ)) /
      ((r : ℝ) * (n : ℝ)) ^ 4
      ≤ ((3 * ((r : ℝ) - 1) ^ 2 + max ((r : ℝ) ^ 3 - 7 * (r : ℝ) ^ 2 + 12 * (r : ℝ) - 6) 0) *
          (n : ℝ) ^ 2) / ((r : ℝ) * (n : ℝ)) ^ 4 :=
        div_le_div_of_nonneg_right hpoly_le hden_pos.le
    _ = ((3 * ((r : ℝ) - 1) ^ 2 + max ((r : ℝ) ^ 3 - 7 * (r : ℝ) ^ 2 + 12 * (r : ℝ) - 6) 0) /
          (r : ℝ) ^ 4) / (n : ℝ) ^ 2 := by
        field_simp

/-- Existence of a positive constant `D` bounding the fourth central moment of the relative
frequency `p / n` around `1 / r` by `D / n ^ 2` for every base `r > 1` and all `n > 0`. -/
theorem exists_fourth_moment_bound {r : ℕ} (hr : 1 < r) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 0 < n →
      ∑ p ∈ Finset.range (n + 1),
        (n.choose p : ℝ) * (((r : ℝ) - 1) ^ (n - p) / (r : ℝ) ^ n) *
          ((p : ℝ) / (n : ℝ) - 1 / (r : ℝ)) ^ 4 ≤ D / (n : ℝ) ^ 2 :=
  ⟨hausdorffFourthMomentConst r, hausdorffFourthMomentConst_pos hr,
    fun _ hn ↦ sum_choose_fourth_moment_le_hausdorffFourthMomentConst hr hn⟩

/-- Integer-base version of `Papers.«arxiv-2102.00493».exists_fourth_moment_bound` for every
integer `r > 1`. -/
theorem exists_fourth_moment_bound_int {r : ℤ} (hr : 1 < r) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 0 < n →
      ∑ p ∈ Finset.range (n + 1),
        (n.choose p : ℝ) * (((r : ℝ) - 1) ^ (n - p) / (r : ℝ) ^ n) *
          ((p : ℝ) / (n : ℝ) - 1 / (r : ℝ)) ^ 4 ≤ D / (n : ℝ) ^ 2 := by
  lift r to ℕ using (by omega) with k hk
  obtain ⟨D, hD, hbound⟩ := exists_fourth_moment_bound (by omega : 1 < k)
  exact ⟨D, hD, fun n hn ↦ by simpa using hbound n hn⟩

/-- Hausdorff's 1914 base-2 benchmark: `D = 3 / 16` satisfies the fourth-moment bound for every
`n > 0`. -/
theorem sum_choose_fourth_moment_two_le {n : ℕ} (hn : 0 < n) :
    ∑ p ∈ Finset.range (n + 1),
      (n.choose p : ℝ) / (2 : ℝ) ^ n * ((p : ℝ) / (n : ℝ) - 1 / 2) ^ 4 ≤
      (3 / 16 : ℝ) / (n : ℝ) ^ 2 := by
  have h := sum_choose_fourth_moment_le_hausdorffFourthMomentConst (r := 2) one_lt_two hn
  rw [hausdorffFourthMomentConst_two] at h
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num, show (2 : ℝ) - 1 = 1 by norm_num, one_pow,
    one_div, div_eq_mul_inv]
  ring

end Papers.arxiv_2102_00493
