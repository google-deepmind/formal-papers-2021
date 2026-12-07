module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir García-Morales, "A constructive
   theory of shape", arXiv:2106.13709, https://arxiv.org/abs/2106.13709, DOI:
   https://doi.org/10.1016/j.chaos.2021.111426. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Sign
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Boxcar, Hyperbolic-Tangent, and Periodic Smoothing Kernels

This module develops under standard Lean axioms the discrete, piecewise-constant, hyperbolic
smoothing, and periodic smoothing kernels underlying constructive shape embeddings: the integer
Kronecker delta, the unsmoothed boxcar $\mathcal{B}$-function, the smooth hyperbolic-tangent
$\mathcal{B}_\kappa$-function, and the periodic $\Pi_\kappa$-function. All algebraic symmetries,
positivity and unimodality properties, telescoping finite-sum identities, smoothness properties,
asymptotic limits as $\kappa \to 0^+$ and $\kappa \to \infty$, and scaling identities are proved
here so downstream shape and dynamical-systems modules never unfold the kernel definitions.

## Main declarations

* **Kronecker delta & discrete convolution**: `Papers.arxiv_2106_13709.kroneckerDelta`,
  `Papers.arxiv_2106_13709.kroneckerDelta_def`, `Papers.arxiv_2106_13709.kroneckerDelta_apply`,
  `Papers.arxiv_2106_13709.kroneckerDelta_self`, `Papers.arxiv_2106_13709.kroneckerDelta_of_ne`,
  `Papers.arxiv_2106_13709.kroneckerDelta_comm`, `Papers.arxiv_2106_13709.kroneckerDelta_nonneg`,
  `Papers.arxiv_2106_13709.kroneckerDelta_le_one`, `Papers.arxiv_2106_13709.sum_kroneckerDelta_fin`,
  `Papers.arxiv_2106_13709.sum_kroneckerDelta_smul`,
  `Papers.arxiv_2106_13709.div_sum_kroneckerDelta_smul`.
* **Unsmoothed boxcar $\mathcal{B}$-function**: `Papers.arxiv_2106_13709.bFunction`,
  `Papers.arxiv_2106_13709.bFunction_def`, `Papers.arxiv_2106_13709.bFunction_apply`,
  `Papers.arxiv_2106_13709.bFunction_eq_div_abs`,
  `Papers.arxiv_2106_13709.bFunction_eq_div_abs_of_ne_zero`,
  `Papers.arxiv_2106_13709.bFunction_of_abs_lt`, `Papers.arxiv_2106_13709.bFunction_of_abs_eq`,
  `Papers.arxiv_2106_13709.bFunction_of_abs_gt`, `Papers.arxiv_2106_13709.bFunction_zero_right`,
  `Papers.arxiv_2106_13709.bFunction_piecewise`, `Papers.arxiv_2106_13709.bFunction_neg_left`,
  `Papers.arxiv_2106_13709.bFunction_neg_right`,
  `Papers.arxiv_2106_13709.bFunction_nonneg_of_nonneg`,
  `Papers.arxiv_2106_13709.bFunction_sub_half_eq_kroneckerDelta`,
  `Papers.arxiv_2106_13709.sum_bFunction_sub_half`,
  `Papers.arxiv_2106_13709.bFunction_sub_nat_add_of_abs_lt_half`,
  `Papers.arxiv_2106_13709.sum_bFunction_eq_one_of_mem_Ioo`,
  `Papers.arxiv_2106_13709.sum_bFunction_pos_of_mem_Icc`.
* **Smoothed $\mathcal{B}_\kappa$-function**: `Papers.arxiv_2106_13709.bKappa`,
  `Papers.arxiv_2106_13709.bKappa_def`, `Papers.arxiv_2106_13709.bKappa_apply`,
  `Papers.arxiv_2106_13709.bKappa_neg_left`, `Papers.arxiv_2106_13709.bKappa_neg_right`,
  `Papers.arxiv_2106_13709.bKappa_neg_kappa`, `Papers.arxiv_2106_13709.bKappa_zero_right`,
  `Papers.arxiv_2106_13709.bKappa_zero_left`, `Papers.arxiv_2106_13709.bKappa_abs_left`,
  `Papers.arxiv_2106_13709.bKappa_pos`, `Papers.arxiv_2106_13709.bKappa_nonneg`,
  `Papers.arxiv_2106_13709.bKappa_strictAntiOn_Ici`, `Papers.arxiv_2106_13709.bKappa_le_tanh`,
  `Papers.arxiv_2106_13709.bKappa_lt_one`, `Papers.arxiv_2106_13709.bKappa_lt_bKappa_iff_abs_lt`,
  `Papers.arxiv_2106_13709.bKappa_eq_bKappa_iff_abs_eq`,
  `Papers.arxiv_2106_13709.sum_bKappa_sub_half`,
  `Papers.arxiv_2106_13709.sum_bKappa_sub_half_pos`,
  `Papers.arxiv_2106_13709.bKappa_sub_one_div_bKappa_two`,
  `Papers.arxiv_2106_13709.contDiff_bKappa_left`,
  `Papers.arxiv_2106_13709.contDiffOn_bKappa_joint`,
  `Papers.arxiv_2106_13709.tendsto_bKappa_nhdsGT_zero`,
  `Papers.arxiv_2106_13709.tendsto_mul_bKappa_atTop`, `Papers.arxiv_2106_13709.bKappa_scale_all`,
  `Papers.arxiv_2106_13709.bKappa_mul_kappa_eq_div`,
  `Papers.arxiv_2106_13709.bKappa_mul_kappa_zero_ne`,
  `Papers.arxiv_2106_13709.bKappa_scale_printed_counterexample`.
* **Periodic $\Pi_\kappa$-function**: `Papers.arxiv_2106_13709.piKappa`,
  `Papers.arxiv_2106_13709.piKappa_def`, `Papers.arxiv_2106_13709.piKappa_apply`,
  `Papers.arxiv_2106_13709.piKappa_neg_left`, `Papers.arxiv_2106_13709.piKappa_zero_right`,
  `Papers.arxiv_2106_13709.piKappa_periodic`, `Papers.arxiv_2106_13709.piKappa_add_zsmul`,
  `Papers.arxiv_2106_13709.piKappa_add_natCast_mul`,
  `Papers.arxiv_2106_13709.sin_pi_div_two_nat_pos`, `Papers.arxiv_2106_13709.piKappa_half_pos`,
  `Papers.arxiv_2106_13709.piKappa_half_nonneg`, `Papers.arxiv_2106_13709.sum_piKappa_half_pos`,
  `Papers.arxiv_2106_13709.contDiff_piKappa_left`,
  `Papers.arxiv_2106_13709.contDiffOn_piKappa_joint`,
  `Papers.arxiv_2106_13709.tendsto_piKappa_nhdsGT_zero`,
  `Papers.arxiv_2106_13709.bFunction_sin_sub_nat_eq_ite`,
  `Papers.arxiv_2106_13709.tendsto_piKappa_sub_nat_nhdsGT_zero`,
  `Papers.arxiv_2106_13709.sum_bFunction_sin_sub_half_eq_one`,
  `Papers.arxiv_2106_13709.tendsto_mul_piKappa_atTop`.

## Source correspondence

Formalizes the kernel foundations of Vladimir García-Morales, *A constructive theory of shape*
(`shapetheory.tex`, `arXiv:2106.13709v2`):

* Section II (lines 108–116, Eqs. (1)–(2)): Kronecker delta convolution identities
  `kroneckerDelta`, `sum_kroneckerDelta_fin`, `sum_kroneckerDelta_smul`, and
  `div_sum_kroneckerDelta_smul`.
* Section II (lines 117–138, Eqs. (3)–(7)): unsmoothed boxcar function `bFunction`, quotient and
  piecewise representations `bFunction_eq_div_abs` and `bFunction_piecewise`, Kronecker delta
  identity `bFunction_sub_half_eq_kroneckerDelta`, and step-window evaluations
  `bFunction_sub_nat_add_of_abs_lt_half` and `sum_bFunction_pos_of_mem_Icc`.
* Section II (lines 139–167, Eqs. (8)–(13)): hyperbolic smoothing kernel `bKappa`, telescoping sum
  `sum_bKappa_sub_half`, positivity, unimodality, smoothness, and the $\kappa \to 0^+$ and
  $\kappa \to \infty$ limits `tendsto_bKappa_nhdsGT_zero` and `tendsto_mul_bKappa_atTop`.
* Section II (lines 168–188, Eqs. (14)–(18)): periodic smoothing kernel `piKappa`, $T$-periodicity
  `piKappa_periodic`, strict positivity `piKappa_half_pos` and `sum_piKappa_half_pos`, smoothness,
  and asymptotic limits `tendsto_piKappa_nhdsGT_zero`, `tendsto_piKappa_sub_nat_nhdsGT_zero`,
  `sum_bFunction_sin_sub_half_eq_one`, and `tendsto_mul_piKappa_atTop`.

## Formalization notes

* **Section V.C, line 615 (`arXiv:2106.13709v2`, Eq. (67))**:
  The compiled source states the scaling relation $\mathcal{B}_{a\kappa}(x, y) =
  \mathcal{B}_\kappa(ax, ay)$. Because $\mathcal{B}_\kappa(x, y) = \frac{1}{2}[\tanh((x+y)/\kappa)
  - \tanh((x-y)/\kappa)]$ divides $x \pm y$ by $\kappa$, multiplying $\kappa$ by a nonzero factor
  $a$ divides the arguments $(x, y)$ by $a$ rather than multiplying them by $a$. This statement
  discrepancy is recorded via the repaired homogeneous scaling law `bKappa_scale_all`
  ($\mathcal{B}_{a\kappa}(ax, ay) = \mathcal{B}_\kappa(x, y)$ for $a \neq 0$) and the repaired
  $\kappa$-rescaling law `bKappa_mul_kappa_eq_div` ($\mathcal{B}_{a\kappa}(x, y) =
  \mathcal{B}_\kappa(x/a, y/a)$ for $a \neq 0$), alongside `bKappa_mul_kappa_zero_ne` showing that
  $\mathcal{B}_{a\kappa}(0, y) \neq \mathcal{B}_\kappa(a \cdot 0, ay)$ for all $\kappa > 0$,
  $y > 0$, and $0 < a \neq 1$, and `bKappa_scale_printed_counterexample` specializing to the
  Section V.C Hilbert-curve scale factor $a = 4$ with $\kappa = 1$, $x = 0$, $y = 1/2$.
-/

@[expose] public section

namespace Papers.arxiv_2106_13709

/-! ### 1. Kronecker delta and finite-sum discrete convolution -/

/-- The real-valued Kronecker delta on integers, taking value $1$ when $n = j$ and $0$
otherwise. -/
def kroneckerDelta (n j : ℤ) : ℝ := if n = j then 1 else 0

/-- Point-free unfolding equation for `kroneckerDelta`. -/
theorem kroneckerDelta_def : kroneckerDelta = fun n j ↦ if n = j then 1 else 0 := rfl

/-- Pointwise evaluation equation for `kroneckerDelta`. -/
@[grind =]
theorem kroneckerDelta_apply (n j : ℤ) : kroneckerDelta n j = if n = j then 1 else 0 := rfl

/-- Diagonal evaluation $\delta_{nn} = 1$. -/
@[simp, grind =]
theorem kroneckerDelta_self (n : ℤ) : kroneckerDelta n n = 1 := by simp [kroneckerDelta]

/-- Off-diagonal evaluation $\delta_{nj} = 0$ whenever $n \neq j$. -/
theorem kroneckerDelta_of_ne {n j : ℤ} (h : n ≠ j) : kroneckerDelta n j = 0 := by
  simp [kroneckerDelta, h]

/-- Symmetry of the Kronecker delta: $\delta_{nj} = \delta_{jn}$. -/
theorem kroneckerDelta_comm (n j : ℤ) : kroneckerDelta n j = kroneckerDelta j n := by
  simp only [kroneckerDelta, eq_comm]

/-- Nonnegativity of the Kronecker delta: $0 \le \delta_{nj}$. -/
theorem kroneckerDelta_nonneg (n j : ℤ) : 0 ≤ kroneckerDelta n j := by
  rw [kroneckerDelta]; split_ifs <;> norm_num

/-- Upper bound on the Kronecker delta: $\delta_{nj} \le 1$. -/
theorem kroneckerDelta_le_one (n j : ℤ) : kroneckerDelta n j ≤ 1 := by
  rw [kroneckerDelta]; split_ifs <;> norm_num

/-- Summing $\delta_{nj}$ over $j \in \{0, \dots, N - 1\}$ for a fixed $n \in \{0, \dots, N - 1\}$
yields $1$. -/
theorem sum_kroneckerDelta_fin {N : ℕ} (n : Fin N) :
    ∑ j : Fin N, kroneckerDelta n j = 1 := by
  have hterm (j : Fin N) : kroneckerDelta n j = if j = n then 1 else 0 := by
    rw [kroneckerDelta_apply]
    have heq : ((n : ℤ) = (j : ℤ)) ↔ j = n := by rw [Nat.cast_inj, Fin.val_inj, eq_comm]
    simp [heq]
  simp [hterm]

section DiscreteConvolution

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ}

/-- Discrete Kronecker-delta sifting of a finite sequence $r : \mathrm{Fin}\,N \to E$ in any real
module: $\sum_{j=0}^{N-1} \delta_{nj} r_j = r_n$. -/
theorem sum_kroneckerDelta_smul (r : Fin N → E) (n : Fin N) :
    ∑ j : Fin N, kroneckerDelta n j • r j = r n := by
  have hterm : ∀ j : Fin N, kroneckerDelta n j • r j = if j = n then r n else 0 := by
    intro j
    by_cases h : j = n
    · subst h
      simp
    · have hne : (n : ℤ) ≠ (j : ℤ) := by
        intro heq
        exact h ((Fin.val_inj.mp (Nat.cast_inj.mp heq)).symm)
      simp [kroneckerDelta_of_ne hne, h]
  simp [hterm]

/-- Normalized discrete Kronecker-delta convolution reproduces the $n$-th landmark:
$\left(\sum_{j=0}^{N-1} \delta_{nj}\right)^{-1} \sum_{j=0}^{N-1} \delta_{nj} r_j = r_n$. -/
theorem div_sum_kroneckerDelta_smul (r : Fin N → E) (n : Fin N) :
    (∑ j : Fin N, kroneckerDelta n j)⁻¹ • ∑ j : Fin N, kroneckerDelta n j • r j = r n := by
  rw [sum_kroneckerDelta_fin, inv_one, one_smul, sum_kroneckerDelta_smul]

end DiscreteConvolution

/-! ### 2. Unsmoothed boxcar $\mathcal{B}$-function -/

/-- Generic telescoping finite sum for any symmetric difference window
$(g(x + y) - g(x - y)) / 2$ shifted across integer nodes $j \in \{0, \dots, N - 1\}$. -/
private lemma sum_window_sub_half (g : ℝ → ℝ) (N : ℕ) (t : ℝ) :
    ∑ j : Fin N, (g (t - j + 1 / 2) - g (t - j - 1 / 2)) / 2 =
      (g (t - ((N : ℝ) - 1) / 2 + (N : ℝ) / 2) -
        g (t - ((N : ℝ) - 1) / 2 - (N : ℝ) / 2)) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (g (t - k + 1 / 2) - g (t - k - 1 / 2)) / 2)]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have ha1 : t - ((N : ℝ) - 1) / 2 + (N : ℝ) / 2 = t + 1 / 2 := by ring
    have ha2 : t - ((N : ℝ) - 1) / 2 - (N : ℝ) / 2 = t - (N : ℝ) + 1 / 2 := by ring
    have hb1 : t - ((N : ℝ) + 1 - 1) / 2 + ((N : ℝ) + 1) / 2 = t + 1 / 2 := by ring
    have hb2 : t - ((N : ℝ) + 1 - 1) / 2 - ((N : ℝ) + 1) / 2 = t - (N : ℝ) - 1 / 2 := by ring
    rw [ha1, ha2, hb1, hb2]
    ring

/-- Real sign written as $u / |u|$ for nonzero $u \in \mathbb{R}$. -/
private lemma sign_eq_div_abs_of_ne_zero {u : ℝ} (hu : u ≠ 0) : Real.sign u = u / |u| := by
  rcases hu.lt_or_gt with hlt | hgt
  · rw [Real.sign_of_neg hlt, abs_of_neg hlt, div_neg, div_self hu]
  · rw [Real.sign_of_pos hgt, abs_of_pos hgt, div_self hu]

/-- Real sign equals $u / |u|$ for all $u \in \mathbb{R}$ under division-by-zero totalization at
$u = 0$. -/
private lemma sign_eq_div_abs (u : ℝ) : Real.sign u = u / |u| := by
  by_cases hu : u = 0
  · subst hu; simp
  · exact sign_eq_div_abs_of_ne_zero hu

/-- The unsmoothed boxcar $\mathcal{B}$-function
$\mathcal{B}(x, y) = \frac{1}{2}(\mathrm{sign}(x + y) - \mathrm{sign}(x - y))$. -/
noncomputable def bFunction (x y : ℝ) : ℝ :=
  (Real.sign (x + y) - Real.sign (x - y)) / 2

/-- Point-free unfolding equation for `bFunction`. -/
theorem bFunction_def :
    bFunction = fun x y ↦ (Real.sign (x + y) - Real.sign (x - y)) / 2 := rfl

/-- Pointwise evaluation equation for `bFunction`. -/
@[grind =]
theorem bFunction_apply (x y : ℝ) :
    bFunction x y = (Real.sign (x + y) - Real.sign (x - y)) / 2 := rfl

/-- Guarded quotient representation of `bFunction` away from the jump points $x \pm y = 0$:
$\mathcal{B}(x, y) = \frac{1}{2}\left(\frac{x+y}{|x+y|} - \frac{x-y}{|x-y|}\right)$. -/
theorem bFunction_eq_div_abs_of_ne_zero {x y : ℝ} (hadd : x + y ≠ 0) (hsub : x - y ≠ 0) :
    bFunction x y = ((x + y) / |x + y| - (x - y) / |x - y|) / 2 := by
  rw [bFunction_apply, sign_eq_div_abs_of_ne_zero hadd, sign_eq_div_abs_of_ne_zero hsub]

/-- Quotient representation of `bFunction` for all real $x, y$:
$\mathcal{B}(x, y) = \frac{1}{2}\left(\frac{x+y}{|x+y|} - \frac{x-y}{|x-y|}\right)$. -/
theorem bFunction_eq_div_abs (x y : ℝ) :
    bFunction x y = ((x + y) / |x + y| - (x - y) / |x - y|) / 2 := by
  rw [bFunction_apply, sign_eq_div_abs (x + y), sign_eq_div_abs (x - y)]

/-- Inside the open interval $|x| < |y|$, $\mathcal{B}(x, y)$ equals $\mathrm{sign}(y)$. -/
theorem bFunction_of_abs_lt {x y : ℝ} (h : |x| < |y|) : bFunction x y = Real.sign y := by
  rw [bFunction_apply]
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [abs_of_neg hy] at h
    have hx := abs_lt.mp h
    rw [Real.sign_of_neg (by linarith : x + y < 0),
      Real.sign_of_pos (by linarith : 0 < x - y), Real.sign_of_neg hy]
    norm_num
  · exact absurd h (by simp [abs_nonneg])
  · rw [abs_of_pos hy] at h
    have hx := abs_lt.mp h
    rw [Real.sign_of_pos (by linarith : 0 < x + y),
      Real.sign_of_neg (by linarith : x - y < 0), Real.sign_of_pos hy]
    norm_num

/-- At the nonzero boundary $|x| = |y|$ with $y \neq 0$, $\mathcal{B}(x, y) = \mathrm{sign}(y) / 2$.
-/
theorem bFunction_of_abs_eq {x y : ℝ} (h : |x| = |y|) (hy : y ≠ 0) :
    bFunction x y = Real.sign y / 2 := by
  rw [bFunction_apply]
  rcases abs_eq_abs.mp h with rfl | rfl
  · rcases hy.lt_or_gt with hlt | hgt
    · rw [sub_self, Real.sign_zero, Real.sign_of_neg (by linarith), Real.sign_of_neg hlt]; ring
    · rw [sub_self, Real.sign_zero, Real.sign_of_pos (by linarith), Real.sign_of_pos hgt]; ring
  · rcases hy.lt_or_gt with hlt | hgt
    · rw [neg_add_cancel, Real.sign_zero, Real.sign_of_pos (by linarith), Real.sign_of_neg hlt]
      ring
    · rw [neg_add_cancel, Real.sign_zero, Real.sign_of_neg (by linarith), Real.sign_of_pos hgt]
      ring

/-- Outside the closed interval ($|y| < |x|$), $\mathcal{B}(x, y) = 0$. -/
theorem bFunction_of_abs_gt {x y : ℝ} (h : |y| < |x|) : bFunction x y = 0 := by
  rw [bFunction_apply]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [abs_of_neg hx] at h; have hy := abs_lt.mp h
    rw [Real.sign_of_neg (by linarith : x + y < 0), Real.sign_of_neg (by linarith : x - y < 0)]
    ring
  · exact absurd (by simpa using h) (not_lt_of_ge (abs_nonneg y))
  · rw [abs_of_pos hx] at h; have hy := abs_lt.mp h
    rw [Real.sign_of_pos (by linarith : 0 < x + y), Real.sign_of_pos (by linarith : 0 < x - y)]
    ring

/-- At zero width $y = 0$, $\mathcal{B}(x, 0) = 0$. -/
@[simp, grind =]
theorem bFunction_zero_right (x : ℝ) : bFunction x 0 = 0 := by simp [bFunction_apply]

/-- Complete three-branch piecewise characterization of $\mathcal{B}(x, y)$. -/
theorem bFunction_piecewise (x y : ℝ) :
    bFunction x y =
      if |x| < |y| then Real.sign y
      else if |x| = |y| ∧ y ≠ 0 then Real.sign y / 2
      else 0 := by
  split_ifs with h1 h2
  · exact bFunction_of_abs_lt h1
  · exact bFunction_of_abs_eq h2.1 h2.2
  · push Not at h1 h2
    rcases h1.eq_or_lt with heq | hgt
    · rw [h2 heq.symm, bFunction_zero_right]
    · exact bFunction_of_abs_gt hgt

/-- Even symmetry of `bFunction` in its first argument: $\mathcal{B}(-x, y) = \mathcal{B}(x, y)$. -/
@[simp, grind =]
theorem bFunction_neg_left (x y : ℝ) : bFunction (-x) y = bFunction x y := by
  rw [bFunction_apply, bFunction_apply]
  have h1 : -x + y = -(x - y) := by ring
  have h2 : -x - y = -(x + y) := by ring
  rw [h1, h2, Real.sign_neg, Real.sign_neg]; ring

/-- Odd symmetry of `bFunction` in its second argument: $\mathcal{B}(x, -y) = -\mathcal{B}(x, y)$.
-/
@[simp, grind =]
theorem bFunction_neg_right (x y : ℝ) : bFunction x (-y) = -bFunction x y := by
  rw [bFunction_apply, bFunction_apply]
  have h1 : x + -y = x - y := by ring
  have h2 : x - -y = x + y := by ring
  rw [h1, h2]; ring

/-- For nonnegative half-width $0 \le y$, $\mathcal{B}(x, y) \ge 0$. -/
theorem bFunction_nonneg_of_nonneg {x y : ℝ} (hy : 0 ≤ y) : 0 ≤ bFunction x y := by
  rcases hy.eq_or_lt with rfl | hy'
  · simp
  · rw [bFunction_piecewise, Real.sign_of_pos hy']; split_ifs <;> norm_num

/-- Boxcar representation of the integer Kronecker delta:
$\mathcal{B}(n - j, 1/2) = \delta_{nj}$ for all $n, j \in \mathbb{Z}$. -/
theorem bFunction_sub_half_eq_kroneckerDelta (n j : ℤ) :
    bFunction ((n : ℝ) - j) (1 / 2) = kroneckerDelta n j := by
  by_cases h : n = j
  · subst h
    rw [sub_self, kroneckerDelta_self, bFunction_of_abs_lt (by norm_num),
      Real.sign_of_pos (by norm_num)]
  · rw [kroneckerDelta_of_ne h]
    have habs_int : (1 : ℤ) ≤ |n - j| := Int.one_le_abs (sub_ne_zero.mpr h)
    have habs_real : (1 : ℝ) ≤ |(n : ℝ) - j| := by
      simpa [Int.cast_abs] using (Int.cast_le.mpr habs_int : ((1 : ℤ) : ℝ) ≤ ((|n - j| : ℤ) : ℝ))
    exact bFunction_of_abs_gt (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith)

/-- Telescoping sum of unit-spaced half-width boxcar functions:
$\sum_{j=0}^{N-1} \mathcal{B}(t - j, 1/2) = \mathcal{B}(t - (N - 1)/2, N/2)$. -/
theorem sum_bFunction_sub_half (N : ℕ) (t : ℝ) :
    ∑ j : Fin N, bFunction (t - j) (1 / 2) =
      bFunction (t - ((N : ℝ) - 1) / 2) ((N : ℝ) / 2) :=
  sum_window_sub_half Real.sign N t

/-- Step-window sifting on open unit cells: for $|\delta| < 1/2$ and $n, j \in \mathbb{N}$,
$\mathcal{B}(n + \delta - j, 1/2)$ equals $1$ when $n = j$ and $0$ otherwise. -/
theorem bFunction_sub_nat_add_of_abs_lt_half {n j : ℕ} {δ : ℝ} (hδ : |δ| < 1 / 2) :
    bFunction ((n : ℝ) + δ - j) (1 / 2) = if n = j then 1 else 0 := by
  have hδ' := abs_lt.mp hδ
  split_ifs with h
  · subst h
    have heq : (n : ℝ) + δ - n = δ := by ring
    rw [heq, bFunction_of_abs_lt (by simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using hδ),
      Real.sign_of_pos (by norm_num)]
  · refine bFunction_of_abs_gt ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), lt_abs]
    rcases Nat.lt_or_gt_of_ne h with hlt | hgt
    · right; linarith [show (n : ℝ) + 1 ≤ j by exact_mod_cast Nat.succ_le_of_lt hlt]
    · left; linarith [show (j : ℝ) + 1 ≤ n by exact_mod_cast Nat.succ_le_of_lt hgt]

/-- On the open time interval $(-1/2, N - 1/2)$ for $N \ge 1$, the sum of unit-spaced boxcar
functions equals $1$. -/
theorem sum_bFunction_eq_one_of_mem_Ioo {N : ℕ} [NeZero N] {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 / 2) ((N : ℝ) - 1 / 2)) :
    ∑ j : Fin N, bFunction (t - j) (1 / 2) = 1 := by
  rw [sum_bFunction_sub_half]
  have hNpos : (0 : ℝ) < (N : ℝ) / 2 := by
    linarith [Nat.cast_pos (α := ℝ).mpr (Nat.pos_of_ne_zero (NeZero.ne N))]
  have habs : |t - ((N : ℝ) - 1) / 2| < |(N : ℝ) / 2| := by
    rw [abs_of_pos hNpos, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [bFunction_of_abs_lt habs, Real.sign_of_pos hNpos]

/-- On the closed time interval $[-1/2, N - 1/2]$ for $N \ge 1$, the sum of unit-spaced boxcar
functions is strictly positive (taking value $1$ on the interior and $1/2$ at the endpoints). -/
theorem sum_bFunction_pos_of_mem_Icc {N : ℕ} [NeZero N] {t : ℝ}
    (ht : t ∈ Set.Icc (-1 / 2) ((N : ℝ) - 1 / 2)) :
    0 < ∑ j : Fin N, bFunction (t - j) (1 / 2) := by
  rw [sum_bFunction_sub_half]
  have hNpos : (0 : ℝ) < (N : ℝ) / 2 := by
    linarith [Nat.cast_pos (α := ℝ).mpr (Nat.pos_of_ne_zero (NeZero.ne N))]
  have habs : |t - ((N : ℝ) - 1) / 2| ≤ |(N : ℝ) / 2| := by
    rw [abs_of_pos hNpos, abs_le]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rcases habs.lt_or_eq with hlt | heq
  · rw [bFunction_of_abs_lt hlt, Real.sign_of_pos hNpos]; norm_num
  · rw [bFunction_of_abs_eq heq hNpos.ne', Real.sign_of_pos hNpos]; norm_num

/-! ### 3. Smoothed $\mathcal{B}_\kappa$-function -/

/-- The hyperbolic-tangent smoothed boxcar $\mathcal{B}_\kappa$-function
$\mathcal{B}_\kappa(x, y) = \frac{1}{2}\left[\tanh\left(\frac{x+y}{\kappa}\right) -
\tanh\left(\frac{x-y}{\kappa}\right)\right]$. -/
noncomputable def bKappa (κ x y : ℝ) : ℝ :=
  (Real.tanh ((x + y) / κ) - Real.tanh ((x - y) / κ)) / 2

/-- Point-free unfolding equation for `bKappa`. -/
theorem bKappa_def :
    bKappa = fun κ x y ↦ (Real.tanh ((x + y) / κ) - Real.tanh ((x - y) / κ)) / 2 := rfl

/-- Pointwise evaluation equation for `bKappa`. -/
@[grind =]
theorem bKappa_apply (κ x y : ℝ) :
    bKappa κ x y = (Real.tanh ((x + y) / κ) - Real.tanh ((x - y) / κ)) / 2 := rfl

/-- Even symmetry of `bKappa` in its spatial argument:
$\mathcal{B}_\kappa(-x, y) = \mathcal{B}_\kappa(x, y)$. -/
@[simp, grind =]
theorem bKappa_neg_left (κ x y : ℝ) : bKappa κ (-x) y = bKappa κ x y := by
  rw [bKappa_apply, bKappa_apply]
  have h1 : (-x + y) / κ = -((x - y) / κ) := by ring
  have h2 : (-x - y) / κ = -((x + y) / κ) := by ring
  rw [h1, h2, Real.tanh_neg, Real.tanh_neg]; ring

/-- Odd symmetry of `bKappa` in its half-width argument:
$\mathcal{B}_\kappa(x, -y) = -\mathcal{B}_\kappa(x, y)$. -/
@[simp, grind =]
theorem bKappa_neg_right (κ x y : ℝ) : bKappa κ x (-y) = -bKappa κ x y := by
  rw [bKappa_apply, bKappa_apply]
  have h1 : (x + -y) / κ = (x - y) / κ := by ring
  have h2 : (x - -y) / κ = (x + y) / κ := by ring
  rw [h1, h2]; ring

/-- Odd symmetry of `bKappa` in its smoothing parameter:
$\mathcal{B}_{-\kappa}(x, y) = -\mathcal{B}_\kappa(x, y)$. -/
@[simp, grind =]
theorem bKappa_neg_kappa (κ x y : ℝ) : bKappa (-κ) x y = -bKappa κ x y := by
  rw [bKappa_apply, bKappa_apply, div_neg, div_neg, Real.tanh_neg, Real.tanh_neg]; ring

/-- Vanishing of `bKappa` at zero half-width: $\mathcal{B}_\kappa(x, 0) = 0$. -/
@[simp, grind =]
theorem bKappa_zero_right (κ x : ℝ) : bKappa κ x 0 = 0 := by simp [bKappa_apply]

/-- Evaluation of `bKappa` at the origin $x = 0$: $\mathcal{B}_\kappa(0, y) = \tanh(y / \kappa)$. -/
theorem bKappa_zero_left (κ y : ℝ) : bKappa κ 0 y = Real.tanh (y / κ) := by
  rw [bKappa_apply, zero_add, zero_sub, neg_div, Real.tanh_neg]; ring

/-- Invariance of `bKappa` under taking the absolute value of its spatial argument:
$\mathcal{B}_\kappa(|x|, y) = \mathcal{B}_\kappa(x, y)$. -/
theorem bKappa_abs_left (κ x y : ℝ) : bKappa κ |x| y = bKappa κ x y := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg hx, bKappa_neg_left]

/-- Strict positivity of $\mathcal{B}_\kappa(x, y)$ for all $x \in \mathbb{R}$ when $\kappa > 0$
and $y > 0$. -/
theorem bKappa_pos {κ y : ℝ} (hκ : 0 < κ) (hy : 0 < y) (x : ℝ) : 0 < bKappa κ x y := by
  rw [bKappa_apply]
  have hlt : Real.tanh ((x - y) / κ) < Real.tanh ((x + y) / κ) :=
    Real.tanh_strictMono (div_lt_div_of_pos_right (by linarith) hκ)
  linarith

/-- Nonnegativity of $\mathcal{B}_\kappa(x, y)$ for all $x \in \mathbb{R}$ when $\kappa > 0$
and $y \ge 0$. -/
theorem bKappa_nonneg {κ y : ℝ} (hκ : 0 < κ) (hy : 0 ≤ y) (x : ℝ) : 0 ≤ bKappa κ x y := by
  rcases hy.eq_or_lt with rfl | hy'
  · simp
  · exact (bKappa_pos hκ hy' x).le

/-- Strict decrease of $x \mapsto \mathcal{B}_\kappa(x, y)$ on $[0, \infty)$ for $\kappa > 0$ and
$y > 0$. -/
theorem bKappa_strictAntiOn_Ici {κ y : ℝ} (hκ : 0 < κ) (hy : 0 < y) :
    StrictAntiOn (fun x ↦ bKappa κ x y) (Set.Ici 0) := by
  have hcont : ContinuousOn (fun x ↦ bKappa κ x y) (Set.Ici 0) := by
    simp_rw [bKappa_apply]; fun_prop
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) hcont fun x hx ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hx
  have hd1 : HasDerivAt (fun t ↦ Real.tanh ((t + y) / κ))
      (1 / Real.cosh ((x + y) / κ) ^ 2 * κ⁻¹) x := by
    have hlin : HasDerivAt (fun t ↦ (t + y) / κ) κ⁻¹ x := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id x).add_const y).mul_const κ⁻¹
    exact (Real.hasDerivAt_tanh ((x + y) / κ)).comp x hlin
  have hd2 : HasDerivAt (fun t ↦ Real.tanh ((t - y) / κ))
      (1 / Real.cosh ((x - y) / κ) ^ 2 * κ⁻¹) x := by
    have hlin : HasDerivAt (fun t ↦ (t - y) / κ) κ⁻¹ x := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id x).sub_const y).mul_const κ⁻¹
    exact (Real.hasDerivAt_tanh ((x - y) / κ)).comp x hlin
  have hd : HasDerivAt (fun t ↦ bKappa κ t y)
      ((1 / Real.cosh ((x + y) / κ) ^ 2 * κ⁻¹ -
        1 / Real.cosh ((x - y) / κ) ^ 2 * κ⁻¹) / 2) x := by
    simp_rw [bKappa_apply]; exact (hd1.sub hd2).div_const 2
  rw [hd.deriv]
  have habs_lt : |(x - y) / κ| < |(x + y) / κ| := by
    rw [abs_div, abs_div, abs_of_pos hκ]
    exact div_lt_div_of_pos_right (by rw [← sq_lt_sq]; nlinarith) hκ
  have hsq_lt : Real.cosh ((x - y) / κ) ^ 2 < Real.cosh ((x + y) / κ) ^ 2 :=
    pow_lt_pow_left₀ (Real.cosh_lt_cosh.mpr habs_lt) (Real.cosh_pos _).le two_ne_zero
  have hinv_lt : 1 / Real.cosh ((x + y) / κ) ^ 2 < 1 / Real.cosh ((x - y) / κ) ^ 2 :=
    one_div_lt_one_div_of_lt (pow_pos (Real.cosh_pos _) 2) hsq_lt
  linarith [mul_lt_mul_of_pos_right hinv_lt (inv_pos.mpr hκ)]

/-- Sharp unimodal peak bound: for $\kappa > 0$ and $y > 0$, $\mathcal{B}_\kappa(x, y)$ achieves
its global maximum $\tanh(y / \kappa)$ at $x = 0$. -/
theorem bKappa_le_tanh {κ y : ℝ} (hκ : 0 < κ) (hy : 0 < y) (x : ℝ) :
    bKappa κ x y ≤ Real.tanh (y / κ) := by
  rw [← bKappa_abs_left, ← bKappa_zero_left]
  exact (bKappa_strictAntiOn_Ici hκ hy).antitoneOn (le_refl (0 : ℝ)) (abs_nonneg x) (abs_nonneg x)

/-- Strict upper bound $\mathcal{B}_\kappa(x, y) < 1$ for $\kappa > 0$ and $y > 0$. -/
theorem bKappa_lt_one {κ y : ℝ} (hκ : 0 < κ) (hy : 0 < y) (x : ℝ) : bKappa κ x y < 1 :=
  (bKappa_le_tanh hκ hy x).trans_lt (Real.tanh_lt_one (y / κ))

/-- Strict radial unimodality of `bKappa`: for $\kappa > 0$ and $y > 0$,
$\mathcal{B}_\kappa(x_1, y) < \mathcal{B}_\kappa(x_2, y)$ if and only if $|x_2| < |x_1|$. -/
theorem bKappa_lt_bKappa_iff_abs_lt {κ y : ℝ} (hκ : 0 < κ) (hy : 0 < y) {x₁ x₂ : ℝ} :
    bKappa κ x₁ y < bKappa κ x₂ y ↔ |x₂| < |x₁| := by
  rw [← bKappa_abs_left κ x₁ y, ← bKappa_abs_left κ x₂ y]
  exact (bKappa_strictAntiOn_Ici hκ hy).lt_iff_gt (abs_nonneg x₁) (abs_nonneg x₂)

/-- Radial injectivity of `bKappa`: for $\kappa > 0$ and $y > 0$,
$\mathcal{B}_\kappa(x_1, y) = \mathcal{B}_\kappa(x_2, y)$ if and only if $|x_1| = |x_2|$. -/
theorem bKappa_eq_bKappa_iff_abs_eq {κ y : ℝ} (hκ : 0 < κ) (hy : 0 < y) {x₁ x₂ : ℝ} :
    bKappa κ x₁ y = bKappa κ x₂ y ↔ |x₁| = |x₂| := by
  rw [← bKappa_abs_left κ x₁ y, ← bKappa_abs_left κ x₂ y]
  exact (bKappa_strictAntiOn_Ici hκ hy).injOn.eq_iff (abs_nonneg x₁) (abs_nonneg x₂)

/-- Telescoping finite sum of unit-spaced half-width $\mathcal{B}_\kappa$-functions:
$\sum_{j=0}^{N-1} \mathcal{B}_\kappa(t - j, 1/2) = \mathcal{B}_\kappa(t - (N - 1)/2, N/2)$. -/
theorem sum_bKappa_sub_half (N : ℕ) (κ t : ℝ) :
    ∑ j : Fin N, bKappa κ (t - j) (1 / 2) =
      bKappa κ (t - ((N : ℝ) - 1) / 2) ((N : ℝ) / 2) :=
  sum_window_sub_half (fun u ↦ Real.tanh (u / κ)) N t

/-- Strict positivity of the normalizing denominator $\sum_{j=0}^{N-1} \mathcal{B}_\kappa(t - j,
1/2)$ for $N \ge 1$ and $\kappa > 0$. -/
theorem sum_bKappa_sub_half_pos {N : ℕ} [NeZero N] {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    0 < ∑ j : Fin N, bKappa κ (t - j) (1 / 2) := by
  rw [sum_bKappa_sub_half]
  exact bKappa_pos hκ
    (by linarith [Nat.cast_pos (α := ℝ).mpr (Nat.pos_of_ne_zero (NeZero.ne N))]) _

/-- Closed-form hyperbolic-tangent product identity for the two-landmark interpolation weight:
for $\kappa > 0$, $\mathcal{B}_\kappa(t - 1, 1/2) / \mathcal{B}_\kappa(t - 1/2, 1) =
\frac{1}{2}[1 + \tanh(1/\kappa)\tanh((t - 1/2)/\kappa)]$. -/
theorem bKappa_sub_one_div_bKappa_two {κ t : ℝ} (hκ : 0 < κ) :
    bKappa κ (t - 1) (1 / 2) / bKappa κ (t - 1 / 2) 1 =
      (1 + Real.tanh (1 / κ) * Real.tanh ((t - 1 / 2) / κ)) / 2 := by
  set u : ℝ := (t - 1 / 2) / κ
  set w : ℝ := 1 / κ
  have ha1 : (t - 1 + 1 / 2) / κ = u := by simp [u]; ring
  have ha2 : (t - 1 - 1 / 2) / κ = u + (-w) := by simp [u, w]; ring
  have hb1 : (t - 1 / 2 + 1) / κ = u + w := by simp [u, w]; ring
  have hb2 : (t - 1 / 2 - 1) / κ = u + (-w) := by simp [u, w]; ring
  rw [bKappa_apply, bKappa_apply, ha1, ha2, hb1, hb2, Real.tanh_add u w, Real.tanh_add u (-w),
    Real.tanh_neg]
  set A : ℝ := Real.tanh u
  set B : ℝ := Real.tanh w
  have hBpos : 0 < B := by
    simpa [B, w, Real.tanh_zero] using Real.tanh_strictMono (one_div_pos.mpr hκ)
  have hBne : B ≠ 0 := hBpos.ne'
  have hA2 : 1 - A ^ 2 ≠ 0 := sub_ne_zero.mpr (Real.tanh_sq_lt_one u).ne'
  have hAB : -1 < A * B ∧ A * B < 1 := abs_lt.mp <| by
    rw [abs_mul, ← mul_one (1 : ℝ)]
    exact mul_lt_mul'' (Real.abs_tanh_lt_one u) (Real.abs_tanh_lt_one w)
      (abs_nonneg A) (abs_nonneg B)
  have hden1 : 1 + A * B ≠ 0 := by linarith
  have hsub_ne : 1 - A * B ≠ 0 := by linarith
  have hsub_ne' : 1 - B * A ≠ 0 := by linarith
  have hneg_mul : 1 + A * -B = 1 - A * B := by ring
  have hadd_neg : A + -B = A - B := by ring
  rw [hneg_mul, hadd_neg]
  have hnum : (A - (A - B) / (1 - A * B)) / 2 = B * (1 - A ^ 2) / (2 * (1 - A * B)) := by
    field_simp [hsub_ne]; ring
  have hden : ((A + B) / (1 + A * B) - (A - B) / (1 - A * B)) / 2 =
      B * (1 - A ^ 2) / ((1 + A * B) * (1 - A * B)) := by
    field_simp [hden1, hsub_ne]; ring
  have hcomm : 1 + B * A = 1 + A * B := by ring
  rw [hnum, hden, hcomm]
  field_simp [hBne, hA2, hden1, hsub_ne, hsub_ne']

/-- Smoothness ($C^\infty$) of $x \mapsto \mathcal{B}_\kappa(x, y)$ for any nonzero smoothing
parameter $\kappa \neq 0$. -/
theorem contDiff_bKappa_left {κ : ℝ} (hκ : κ ≠ 0) (y : ℝ) :
    ContDiff ℝ ⊤ (fun x ↦ bKappa κ x y) := by
  simp_rw [bKappa_apply]
  have h1 : ContDiff ℝ ⊤ (fun x ↦ (x + y) / κ) :=
    (contDiff_id.add contDiff_const).div contDiff_const fun _ ↦ hκ
  have h2 : ContDiff ℝ ⊤ (fun x ↦ (x - y) / κ) :=
    (contDiff_id.sub contDiff_const).div contDiff_const fun _ ↦ hκ
  exact ((Real.contDiff_tanh.comp h1).sub (Real.contDiff_tanh.comp h2)).div_const 2

/-- Joint smoothness ($C^\infty$) of $(\kappa, x) \mapsto \mathcal{B}_\kappa(x, y)$ on the open
right half-plane $\{(\kappa, x) \in \mathbb{R}^2 \mid 0 < \kappa\}$. -/
theorem contDiffOn_bKappa_joint (y : ℝ) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ bKappa p.1 p.2 y) {p : ℝ × ℝ | 0 < p.1} := by
  simp_rw [bKappa_apply]
  have h1 : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ (p.2 + y) / p.1) {p : ℝ × ℝ | 0 < p.1} :=
    (contDiff_snd.add contDiff_const).contDiffOn.div contDiff_fst.contDiffOn fun _ hp ↦ ne_of_gt hp
  have h2 : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ (p.2 - y) / p.1) {p : ℝ × ℝ | 0 < p.1} :=
    (contDiff_snd.sub contDiff_const).contDiffOn.div contDiff_fst.contDiffOn fun _ hp ↦ ne_of_gt hp
  exact ((Real.contDiff_tanh.comp_contDiffOn h1).sub
    (Real.contDiff_tanh.comp_contDiffOn h2)).div_const 2

/-- Right-hand limit of $\tanh(u / \kappa)$ as $\kappa \to 0^+$ equals $\mathrm{sign}(u)$ for every
real $u$. -/
private lemma tendsto_tanh_div_nhdsGT_zero (u : ℝ) :
    Filter.Tendsto (fun κ : ℝ ↦ Real.tanh (u / κ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sign u)) := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [Real.sign_of_neg hu]
    have htop := Filter.Tendsto.const_mul_atTop (neg_pos.mpr hu) tendsto_inv_nhdsGT_zero
    simpa only [Function.comp_def, ← div_eq_mul_inv, neg_div, Real.tanh_neg, neg_neg] using
      (Real.tendsto_tanh_atTop.comp htop).neg
  · simp only [zero_div, Real.tanh_zero, Real.sign_zero]; exact tendsto_const_nhds
  · rw [Real.sign_of_pos hu]
    have htop := Filter.Tendsto.const_mul_atTop hu tendsto_inv_nhdsGT_zero
    simpa only [Function.comp_def, ← div_eq_mul_inv] using Real.tendsto_tanh_atTop.comp htop

/-- Sharp zero-smoothing limit: as $\kappa \to 0^+$, $\mathcal{B}_\kappa(x, y)$ converges to the
unsmoothed boxcar value $\mathcal{B}(x, y)$ for all $x, y \in \mathbb{R}$. -/
theorem tendsto_bKappa_nhdsGT_zero (x y : ℝ) :
    Filter.Tendsto (fun κ ↦ bKappa κ x y)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (bFunction x y)) := by
  simp_rw [bKappa_apply, bFunction_apply]
  exact ((tendsto_tanh_div_nhdsGT_zero (x + y)).sub
    (tendsto_tanh_div_nhdsGT_zero (x - y))).div_const 2

/-- Large-$\kappa$ linear asymptotic $\kappa \tanh(u / \kappa) \to u$ as $\kappa \to +\infty$. -/
private lemma tendsto_mul_tanh_div_atTop (u : ℝ) :
    Filter.Tendsto (fun κ : ℝ ↦ κ * Real.tanh (u / κ)) Filter.atTop (nhds u) := by
  by_cases hu : u = 0
  · subst hu; simp only [zero_div, Real.tanh_zero, mul_zero]; exact tendsto_const_nhds
  · have hderiv : HasDerivAt Real.tanh 1 0 := by simpa using Real.hasDerivAt_tanh 0
    have hslope : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * Real.tanh t) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
      simpa [Real.tanh_zero, smul_eq_mul] using hderiv.tendsto_slope_zero
    have hdiv0 : Filter.Tendsto (fun κ : ℝ ↦ u / κ) Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := u)).mul tendsto_inv_atTop_zero
    have hdiv_ne : Filter.Tendsto (fun κ : ℝ ↦ u / κ) Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdiv0 ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with κ hκ using div_ne_zero hu hκ.ne'
    have hmul := (tendsto_const_nhds (x := u)).mul (hslope.comp hdiv_ne)
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with κ hκ
    dsimp only [Function.comp_apply]
    have hκ0 : κ ≠ 0 := hκ.ne'
    field_simp [hu, hκ0]

/-- Large-smoothing asymptotic: as $\kappa \to +\infty$, $\kappa \mathcal{B}_\kappa(x, y) \to y$
for all $x, y \in \mathbb{R}$. -/
theorem tendsto_mul_bKappa_atTop (x y : ℝ) :
    Filter.Tendsto (fun κ ↦ κ * bKappa κ x y) Filter.atTop (nhds y) := by
  have heq : (fun κ : ℝ ↦ κ * bKappa κ x y) =
      fun κ : ℝ ↦ (κ * Real.tanh ((x + y) / κ) - κ * Real.tanh ((x - y) / κ)) / 2 := by
    funext κ; rw [bKappa_apply]; ring
  rw [heq]
  convert ((tendsto_mul_tanh_div_atTop (x + y)).sub
    (tendsto_mul_tanh_div_atTop (x - y))).div_const 2 using 2
  ring

/-- Simultaneous homogeneous scaling invariance of `bKappa`: for $a \neq 0$,
$\mathcal{B}_{a\kappa}(ax, ay) = \mathcal{B}_\kappa(x, y)$. -/
theorem bKappa_scale_all {a : ℝ} (ha : a ≠ 0) (κ x y : ℝ) :
    bKappa (a * κ) (a * x) (a * y) = bKappa κ x y := by
  rw [bKappa_apply, bKappa_apply]
  have h1 : (a * x + a * y) / (a * κ) = (x + y) / κ := by
    rw [← mul_add, mul_div_mul_left (x + y) κ ha]
  have h2 : (a * x - a * y) / (a * κ) = (x - y) / κ := by
    rw [← mul_sub, mul_div_mul_left (x - y) κ ha]
  rw [h1, h2]

/-- Smoothing-parameter rescaling identity for `bKappa`: for $a \neq 0$,
$\mathcal{B}_{a\kappa}(x, y) = \mathcal{B}_\kappa(x / a, y / a)$. -/
theorem bKappa_mul_kappa_eq_div {a : ℝ} (ha : a ≠ 0) (κ x y : ℝ) :
    bKappa (a * κ) x y = bKappa κ (x / a) (y / a) := by
  rw [← bKappa_scale_all ha κ (x / a) (y / a), mul_div_cancel₀ x ha, mul_div_cancel₀ y ha]

/-- Refutation of the reversed scaling equation $\mathcal{B}_{a\kappa}(x, y) =
\mathcal{B}_\kappa(ax, ay)$ at $x = 0$ for every $\kappa > 0$, $y > 0$, and $0 < a \neq 1$. -/
theorem bKappa_mul_kappa_zero_ne {κ y a : ℝ} (hκ : 0 < κ) (hy : 0 < y)
    (ha : 0 < a) (ha1 : a ≠ 1) :
    bKappa (a * κ) 0 y ≠ bKappa κ (a * 0) (a * y) := by
  rw [mul_zero, bKappa_zero_left, bKappa_zero_left]
  intro heq
  have hinj := Real.tanh_injective heq
  have ha0 : a ≠ 0 := ha.ne'
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hsq : a * a = 1 := by field_simp [ha0, hκ0] at hinj; nlinarith
  rcases lt_or_gt_of_ne ha1 with hlt | hgt <;> nlinarith

/-- Concrete counterexample refuting $\mathcal{B}_{a\kappa}(x, y) = \mathcal{B}_\kappa(ax, ay)$
at the fourfold scale factor $a = 4$ with $\kappa = 1$, $x = 0$, and $y = 1 / 2$. -/
theorem bKappa_scale_printed_counterexample :
    bKappa (4 * 1) 0 (1 / 2) ≠ bKappa 1 (4 * 0) (4 * (1 / 2)) :=
  bKappa_mul_kappa_zero_ne zero_lt_one (by norm_num) (by norm_num) (by norm_num)

/-! ### 4. Periodic $\Pi_\kappa$-function -/

/-- The periodic $\Pi_\kappa$-function of period $T$, defined by composing $\mathcal{B}_\kappa$
with $\sin(\pi \cdot / T)$ in both spatial and half-width arguments:
$\Pi_\kappa(x, y; T) = \mathcal{B}_\kappa(\sin(\pi x / T), \sin(\pi y / T))$. -/
noncomputable def piKappa (κ x y T : ℝ) : ℝ :=
  bKappa κ (Real.sin (Real.pi * x / T)) (Real.sin (Real.pi * y / T))

/-- Point-free unfolding equation for `piKappa`. -/
theorem piKappa_def :
    piKappa = fun κ x y T ↦ bKappa κ (Real.sin (Real.pi * x / T)) (Real.sin (Real.pi * y / T)) :=
  rfl

/-- Pointwise evaluation equation for `piKappa`. -/
@[grind =]
theorem piKappa_apply (κ x y T : ℝ) :
    piKappa κ x y T = bKappa κ (Real.sin (Real.pi * x / T)) (Real.sin (Real.pi * y / T)) := rfl

/-- Even symmetry of `piKappa` in its spatial argument:
$\Pi_\kappa(-x, y; T) = \Pi_\kappa(x, y; T)$. -/
@[simp, grind =]
theorem piKappa_neg_left (κ x y T : ℝ) : piKappa κ (-x) y T = piKappa κ x y T := by
  rw [piKappa_apply, piKappa_apply]
  have h : Real.pi * -x / T = -(Real.pi * x / T) := by ring
  rw [h, Real.sin_neg, bKappa_neg_left]

/-- Vanishing of `piKappa` at zero half-width: $\Pi_\kappa(x, 0; T) = 0$. -/
@[simp, grind =]
theorem piKappa_zero_right (κ x T : ℝ) : piKappa κ x 0 T = 0 := by simp [piKappa_apply]

/-- Periodicity of $x \mapsto \Pi_\kappa(x, y; T)$ with period $T$, arising from the
anti-periodicity $\sin(\pi(x + T)/T) = -\sin(\pi x / T)$ combined with evenness of
$\mathcal{B}_\kappa$ in its first argument. -/
theorem piKappa_periodic (κ y T : ℝ) : Function.Periodic (fun x ↦ piKappa κ x y T) T := by
  intro x; dsimp only
  by_cases hT : T = 0
  · subst hT; simp
  · rw [piKappa_apply, piKappa_apply]
    have h : Real.pi * (x + T) / T = Real.pi * x / T + Real.pi := by field_simp [hT]
    rw [h, Real.sin_add_pi, bKappa_neg_left]

/-- Integer-multiple shift invariance of `piKappa`:
$\Pi_\kappa(x + k T, y; T) = \Pi_\kappa(x, y; T)$ for all $k \in \mathbb{Z}$. -/
theorem piKappa_add_zsmul (κ x y T : ℝ) (k : ℤ) :
    piKappa κ (x + k * T) y T = piKappa κ x y T :=
  (piKappa_periodic κ y T).int_mul k x

/-- Natural-multiple shift invariance of `piKappa`:
$\Pi_\kappa(x + k T, y; T) = \Pi_\kappa(x, y; T)$ for all $k \in \mathbb{N}$. -/
theorem piKappa_add_natCast_mul (κ x y T : ℝ) (k : ℕ) :
    piKappa κ (x + k * T) y T = piKappa κ x y T :=
  (piKappa_periodic κ y T).nat_mul k x

/-- Strict positivity $\sin(\pi (1/2) / N) > 0$ for every positive integer $N \ge 1$. -/
theorem sin_pi_div_two_nat_pos (N : ℕ) [NeZero N] :
    0 < Real.sin (Real.pi * (1 / 2) / N) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hNpos : (0 : ℝ) < N := by linarith
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  calc
    Real.pi * (1 / 2) / N ≤ Real.pi * (1 / 2) / 1 :=
      div_le_div_of_nonneg_left (by positivity) zero_lt_one hN1
    _ < Real.pi := by linarith [Real.pi_pos]

/-- Strict positivity of the unit-cell periodic kernel $\Pi_\kappa(x, 1/2; N) > 0$ for every
$N \ge 1$, $\kappa > 0$, and $x \in \mathbb{R}$. -/
theorem piKappa_half_pos (N : ℕ) [NeZero N] {κ : ℝ} (hκ : 0 < κ) (x : ℝ) :
    0 < piKappa κ x (1 / 2) N := by
  rw [piKappa_apply]
  exact bKappa_pos hκ (sin_pi_div_two_nat_pos N) _

/-- Nonnegativity of $\Pi_\kappa(x, 1/2; N)$ for $N \ge 1$ and $\kappa > 0$. -/
theorem piKappa_half_nonneg (N : ℕ) [NeZero N] {κ : ℝ} (hκ : 0 < κ) (x : ℝ) :
    0 ≤ piKappa κ x (1 / 2) N :=
  (piKappa_half_pos N hκ x).le

/-- Strict positivity of the periodic normalizing denominator
$\sum_{j=0}^{N-1} \Pi_\kappa(t - j, 1/2; N) > 0$ for $N \ge 1$ and $\kappa > 0$. -/
theorem sum_piKappa_half_pos (N : ℕ) [NeZero N] {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    0 < ∑ j : Fin N, piKappa κ (t - j) (1 / 2) N :=
  Finset.sum_pos (fun j _ ↦ piKappa_half_pos N hκ (t - j)) Finset.univ_nonempty

/-- Smoothness ($C^\infty$) of $x \mapsto \Pi_\kappa(x, y; T)$ for $\kappa \neq 0$. -/
theorem contDiff_piKappa_left {κ : ℝ} (hκ : κ ≠ 0) (y T : ℝ) :
    ContDiff ℝ ⊤ (fun x ↦ piKappa κ x y T) := by
  simp_rw [piKappa_apply]
  exact (contDiff_bKappa_left hκ (Real.sin (Real.pi * y / T))).comp
    (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const T))

/-- Joint smoothness ($C^\infty$) of $(\kappa, x) \mapsto \Pi_\kappa(x, y; T)$ on the open right
half-plane $\{(\kappa, x) \in \mathbb{R}^2 \mid 0 < \kappa\}$. -/
theorem contDiffOn_piKappa_joint (y T : ℝ) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ piKappa p.1 p.2 y T) {p : ℝ × ℝ | 0 < p.1} := by
  simp_rw [piKappa_apply, bKappa_apply]
  have hsin : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.sin (Real.pi * p.2 / T))
      {p : ℝ × ℝ | 0 < p.1} :=
    (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_snd).div_const T)).contDiffOn
  have h1 : ContDiffOn ℝ ⊤
      (fun p : ℝ × ℝ ↦ (Real.sin (Real.pi * p.2 / T) + Real.sin (Real.pi * y / T)) / p.1)
      {p : ℝ × ℝ | 0 < p.1} :=
    (hsin.add contDiff_const.contDiffOn).div contDiff_fst.contDiffOn fun _ hp ↦ ne_of_gt hp
  have h2 : ContDiffOn ℝ ⊤
      (fun p : ℝ × ℝ ↦ (Real.sin (Real.pi * p.2 / T) - Real.sin (Real.pi * y / T)) / p.1)
      {p : ℝ × ℝ | 0 < p.1} :=
    (hsin.sub contDiff_const.contDiffOn).div contDiff_fst.contDiffOn fun _ hp ↦ ne_of_gt hp
  exact ((Real.contDiff_tanh.comp_contDiffOn h1).sub
    (Real.contDiff_tanh.comp_contDiffOn h2)).div_const 2

/-- Sharp zero-smoothing limit of `piKappa`: as $\kappa \to 0^+$, $\Pi_\kappa(x, y; T)$ converges
to $\mathcal{B}(\sin(\pi x / T), \sin(\pi y / T))$. -/
theorem tendsto_piKappa_nhdsGT_zero (x y T : ℝ) :
    Filter.Tendsto (fun κ ↦ piKappa κ x y T) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (bFunction (Real.sin (Real.pi * x / T)) (Real.sin (Real.pi * y / T)))) := by
  simp_rw [piKappa_apply]
  exact tendsto_bKappa_nhdsGT_zero _ _

/-- For an angle $\theta \in (\alpha, \pi - \alpha)$ with $0 \le \alpha$, $\sin(\alpha) <
\sin(\theta)$. -/
private lemma sin_lt_sin_of_mem_Ioo_pi_sub {α θ : ℝ} (hα0 : 0 ≤ α)
    (h1 : α < θ) (h2 : θ < Real.pi - α) :
    Real.sin α < Real.sin θ := by
  have hα_lt : α < Real.pi / 2 := by linarith
  rcases le_or_gt θ (Real.pi / 2) with hle | hgt
  · exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hα_lt.le⟩
      ⟨by linarith [Real.pi_pos], hle⟩ h1
  · rw [← Real.sin_pi_sub θ]
    exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hα_lt.le⟩
      ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith)

/-- Whenever $1/2 < |u| < N - 1/2$ for $N \ge 1$, the unsmoothed periodic boxcar kernel vanishes
at $u$. -/
private lemma bFunction_sin_eq_zero_of_abs_mem_Ioo {N : ℕ} [NeZero N] {u : ℝ}
    (hlo : 1 / 2 < |u|) (hhi : |u| < (N : ℝ) - 1 / 2) :
    bFunction (Real.sin (Real.pi * u / N)) (Real.sin (Real.pi * (1 / 2) / N)) = 0 := by
  have hsin_pos : 0 < Real.sin (Real.pi * (1 / 2) / N) := sin_pi_div_two_nat_pos N
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have htheta_pos : 0 < Real.pi * |u| / N := by positivity
  have htheta_lt : Real.pi * |u| / N < Real.pi := by
    calc
      Real.pi * |u| / N < Real.pi * (N : ℝ) / N :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) Real.pi_pos) hNpos
      _ = Real.pi := mul_div_cancel_right₀ Real.pi hNpos.ne'
  have hpos_abs : 0 < Real.sin (Real.pi * |u| / N) :=
    Real.sin_pos_of_pos_of_lt_pi htheta_pos htheta_lt
  have hlt_sin : Real.sin (Real.pi * (1 / 2) / N) < Real.sin (Real.pi * |u| / N) := by
    refine sin_lt_sin_of_mem_Ioo_pi_sub (by positivity)
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlo Real.pi_pos) hNpos) ?_
    have hpi : Real.pi - Real.pi * (1 / 2) / N = Real.pi * ((N : ℝ) - 1 / 2) / N := by
      field_simp [hNpos.ne']
    rw [hpi]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hhi Real.pi_pos) hNpos
  rcases le_or_gt 0 u with hu0 | hu0
  · rw [abs_of_nonneg hu0] at hpos_abs hlt_sin
    exact bFunction_of_abs_gt (by rwa [abs_of_pos hsin_pos, abs_of_pos hpos_abs])
  · have hneg : u = -|u| := by rw [abs_of_neg hu0, neg_neg]
    rw [hneg]
    have harg : Real.pi * -|u| / N = -(Real.pi * |u| / N) := by ring
    rw [harg, Real.sin_neg, bFunction_neg_left]
    exact bFunction_of_abs_gt (by rwa [abs_of_pos hsin_pos, abs_of_pos hpos_abs])

/-- Exact discrete Kronecker-delta sifting of the unsmoothed periodic kernel at landmark indices
$n, j \in \mathrm{Fin}\,N$ for $N \ge 1$. -/
theorem bFunction_sin_sub_nat_eq_ite {N : ℕ} [NeZero N] (n j : Fin N) :
    bFunction (Real.sin (Real.pi * ((n : ℝ) - j) / N)) (Real.sin (Real.pi * (1 / 2) / N)) =
      if n = j then 1 else 0 := by
  have hsin_pos : 0 < Real.sin (Real.pi * (1 / 2) / N) := sin_pi_div_two_nat_pos N
  split_ifs with h
  · subst h
    rw [sub_self, mul_zero, zero_div, Real.sin_zero,
      bFunction_of_abs_lt (by rw [abs_zero, abs_of_pos hsin_pos]; exact hsin_pos),
      Real.sign_of_pos hsin_pos]
  · refine bFunction_sin_eq_zero_of_abs_mem_Ioo ?_ ?_
    · rw [lt_abs]
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt | hgt
      · right
        have hle : (n : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith
      · left
        have hle : (j : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hgt
        linarith
    · have hn : (n : ℝ) + 1 ≤ N := by exact_mod_cast n.isLt
      have hj : (j : ℝ) + 1 ≤ N := by exact_mod_cast j.isLt
      have hn0 : (0 : ℝ) ≤ (n : ℕ) := Nat.cast_nonneg _
      have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
      exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Landmark-sifting limit for the periodic kernel: for $N \ge 1$ and $n, j \in \mathrm{Fin}\,N$,
$\lim_{\kappa \to 0^+} \Pi_\kappa(n - j, 1/2; N)$ equals $1$ if $n = j$ and $0$ otherwise. -/
theorem tendsto_piKappa_sub_nat_nhdsGT_zero {N : ℕ} [NeZero N] (n j : Fin N) :
    Filter.Tendsto (fun κ ↦ piKappa κ ((n : ℝ) - j) (1 / 2) N)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (if n = j then 1 else 0)) := by
  rw [← bFunction_sin_sub_nat_eq_ite n j]
  exact tendsto_piKappa_nhdsGT_zero ((n : ℝ) - j) (1 / 2) N

/-- Whenever $|\delta| < 1/2$ and $N \ge 2$, the unsmoothed periodic boxcar kernel evaluates to
$1$ at $\delta$. -/
private lemma bFunction_sin_eq_one_of_abs_lt_half {N : ℕ} (hN : 2 ≤ N) {δ : ℝ}
    (habs_δ : |δ| < 1 / 2) :
    bFunction (Real.sin (Real.pi * δ / N)) (Real.sin (Real.pi * (1 / 2) / N)) = 1 := by
  have hNeZero : NeZero N := ⟨by omega⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hy_pos : 0 < Real.sin (Real.pi * (1 / 2) / N) := sin_pi_div_two_nat_pos N
  have hhalf_le : Real.pi * (1 / 2) / N ≤ Real.pi / 2 := by
    calc
      Real.pi * (1 / 2) / N ≤ Real.pi * (1 / 2) / 2 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hN2
      _ ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have harg_lt : Real.pi * |δ| / N < Real.pi * (1 / 2) / N :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left habs_δ Real.pi_pos) hNpos
  have habs_sin : |Real.sin (Real.pi * δ / N)| = Real.sin (Real.pi * |δ| / N) := by
    rcases le_or_gt 0 δ with hδ0 | hδ0
    · have hsin_nn : 0 ≤ Real.sin (Real.pi * δ / N) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
          (by rw [← abs_of_nonneg hδ0]; linarith [Real.pi_pos])
      rw [abs_of_nonneg hδ0, abs_of_nonneg hsin_nn]
    · have heq_neg : Real.pi * |δ| / N = -(Real.pi * δ / N) := by rw [abs_of_neg hδ0]; ring
      have harg_pos : 0 < Real.pi * |δ| / N := by
        have habs_pos : 0 < |δ| := abs_pos.mpr hδ0.ne; positivity
      have hsin_pos : 0 < Real.sin (Real.pi * |δ| / N) :=
        Real.sin_pos_of_pos_of_lt_pi harg_pos (by linarith [Real.pi_pos])
      rw [heq_neg] at hsin_pos ⊢; rw [Real.sin_neg] at hsin_pos ⊢
      rw [abs_of_neg (neg_pos.mp hsin_pos)]
  have hnn1 : 0 ≤ Real.pi * |δ| / N := by positivity
  have hnn2 : 0 ≤ Real.pi * (1 / 2) / N := by positivity
  have hsin_lt : |Real.sin (Real.pi * δ / N)| < |Real.sin (Real.pi * (1 / 2) / N)| := by
    rw [habs_sin, abs_of_pos hy_pos]
    exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], harg_lt.le.trans hhalf_le⟩
      ⟨by linarith [Real.pi_pos], hhalf_le⟩ harg_lt
  rw [bFunction_of_abs_lt hsin_lt, Real.sign_of_pos hy_pos]

/-- Exact partition of unity for the unsmoothed periodic boxcar kernel: for every integer
$N \ge 2$ and every $t \in \mathbb{R}$,
$\sum_{j=0}^{N-1} \mathcal{B}(\sin(\pi(t - j)/N), \sin(\pi(1/2)/N)) = 1$. -/
theorem sum_bFunction_sin_sub_half_eq_one {N : ℕ} (hN : 2 ≤ N) (t : ℝ) :
    ∑ j : Fin N,
      bFunction (Real.sin (Real.pi * (t - j) / N)) (Real.sin (Real.pi * (1 / 2) / N)) = 1 := by
  have hNeZero : NeZero N := ⟨by omega⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set y : ℝ := Real.sin (Real.pi * (1 / 2) / N)
  have hy_pos : 0 < y := sin_pi_div_two_nat_pos N
  let f : ℝ → ℝ := fun x ↦ bFunction (Real.sin (Real.pi * x / N)) y
  have hf_even (x : ℝ) : f (-x) = f x := by
    have hneg : Real.pi * -x / N = -(Real.pi * x / N) := by ring
    simp only [f, hneg, Real.sin_neg, bFunction_neg_left]
  have hf_perN (x : ℝ) : f (x + N) = f x := by
    have hadd : Real.pi * (x + N) / N = Real.pi * x / N + Real.pi := by field_simp [hNpos.ne']
    simp only [f, hadd, Real.sin_add_pi, bFunction_neg_left]
  let S : ℝ → ℝ := fun u ↦ ∑ j : Fin N, f (u - j)
  have hS_per : Function.Periodic S 1 := fun u ↦ by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    dsimp only [S]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ f (u + 1 - k)),
      Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ f (u - k)), Finset.sum_range_succ']
    have hshift (k : ℕ) : f (u + 1 - ↑(k + 1)) = f (u - k) := by push_cast; ring_nf
    simp_rw [hshift]
    have harg : u + 1 - (0 : ℕ) = (u - M) + ((M + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [harg, hf_perN (u - M), ← Finset.sum_range_succ]
  set m : ℤ := ⌊t + 1 / 2⌋
  set δ : ℝ := t - m
  have ht_eq : t = δ + m * 1 := by simp [δ]
  change S t = 1; rw [ht_eq, hS_per.int_mul m δ]
  have hδ_lo : -1 / 2 ≤ δ := by linarith [Int.floor_le (t + 1 / 2), show δ = t - m from rfl]
  have hδ_hi : δ < 1 / 2 := by linarith [Int.lt_floor_add_one (t + 1 / 2), show δ = t - m from rfl]
  rcases hδ_lo.eq_or_lt with hδ_eq | hδ_gt
  · obtain ⟨K, rfl⟩ : ∃ K, N = K + 2 := ⟨N - 2, by omega⟩
    dsimp only [S]
    rw [← hδ_eq, Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ f (-1 / 2 - j)),
      Finset.sum_range_succ', Finset.sum_range_succ]
    have h0 : f (-1 / 2 - (0 : ℕ)) = 1 / 2 := by
      have heq_arg : (-1 / 2 : ℝ) - (0 : ℕ) = -(1 / 2) := by norm_num
      rw [heq_arg, hf_even]; simp only [f]
      rw [bFunction_of_abs_eq rfl hy_pos.ne', Real.sign_of_pos hy_pos]
    have hlast : f (-1 / 2 - ↑(K + 1)) = 1 / 2 := by
      have heq_arg : (-1 / 2 : ℝ) - ↑(K + 1) = -(((K + 2 : ℕ) : ℝ) - 1 / 2) := by push_cast; ring
      rw [heq_arg, hf_even]; simp only [f]
      have hsin_eq : Real.sin (Real.pi * (((K + 2 : ℕ) : ℝ) - 1 / 2) / ↑(K + 2)) = y := by
        have hpi : Real.pi * (((K + 2 : ℕ) : ℝ) - 1 / 2) / ↑(K + 2) =
            Real.pi - Real.pi * (1 / 2) / ↑(K + 2) := by field_simp [hNpos.ne']
        rw [hpi, Real.sin_pi_sub]
      rw [hsin_eq, bFunction_of_abs_eq rfl hy_pos.ne', Real.sign_of_pos hy_pos]
    have hmid : ∀ k ∈ Finset.range K, f (-1 / 2 - ↑(k + 1)) = 0 := by
      intro k hk
      have hk_le : (k : ℝ) + 1 ≤ K := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      refine bFunction_sin_eq_zero_of_abs_mem_Ioo ?_ ?_
      · rw [lt_abs]; right; push_cast; linarith
      · exact abs_lt.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [Finset.sum_eq_zero hmid, h0, hlast]; ring
  · obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    dsimp only [S]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ f (δ - j)), Finset.sum_range_succ']
    have h0 : f (δ - (0 : ℕ)) = 1 := by
      simpa only [Nat.cast_zero, sub_zero, f] using
        bFunction_sin_eq_one_of_abs_lt_half hN (abs_lt.mpr ⟨by linarith, hδ_hi⟩)
    have hrest : ∀ k ∈ Finset.range M, f (δ - ↑(k + 1)) = 0 := by
      intro k hk
      have hk_le : (k : ℝ) + 1 ≤ M := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      refine bFunction_sin_eq_zero_of_abs_mem_Ioo ?_ ?_
      · rw [lt_abs]; right; push_cast; linarith
      · exact abs_lt.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [Finset.sum_eq_zero hrest, zero_add, h0]

/-- Large-smoothing asymptotic for `piKappa`: as $\kappa \to +\infty$,
$\kappa \Pi_\kappa(x, y; T) \to \sin(\pi y / T)$ for all $x, y, T \in \mathbb{R}$. -/
theorem tendsto_mul_piKappa_atTop (x y T : ℝ) :
    Filter.Tendsto (fun κ ↦ κ * piKappa κ x y T) Filter.atTop
      (nhds (Real.sin (Real.pi * y / T))) := by
  simp_rw [piKappa_apply]
  exact tendsto_mul_bKappa_atTop _ _

end Papers.arxiv_2106_13709
