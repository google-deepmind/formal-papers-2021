module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uyen Le, Dmitry E. Pelinovsky, "Green's
   function for the fractional KdV equation on the periodic domain via Mittag-Leffler's
   function", arXiv:2101.02269 (v2), https://arxiv.org/abs/2101.02269, DOI:
   https://doi.org/10.1515/fca-2021-0063. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLefflerLaplace
public import Papers.arxiv_2101_02269.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 3: Integral Representation of the Periodic Green's Function $G_{\mathbb{T}}$

Formalizes Section 3 (`GreenFunction.tex` L360–460) of Uyen Le and Dmitry E. Pelinovsky, *Green's
function for the fractional KdV equation on the periodic domain via Mittag-Leffler's function*
(`arXiv:2101.02269v2`), under standard Lean axioms:

- **Poisson–cosine kernel (`poissonCosKernel`)**:
  $$P(x, t) = \frac{\mathrm{e}^t \cos x - 1}{1 - 2\mathrm{e}^t \cos x + \mathrm{e}^{2t}}
    = \sum_{n=1}^{\infty} \mathrm{e}^{-nt} \cos(nx) \qquad (t > 0),$$
  together with exact finite partial-sum identities and uniform $\mathrm{e}^{-t}$ /
  $(\mathrm{e}^t - 1)^{-1}$ domination estimates.
- **Repaired Proposition 3.1 (`prop_3_1_repaired`, `\label{prop-1}`)**: for every $c > 0$ and
  $\alpha \in (0, 2]$,
  $$G_{\mathbb{T}}(c, \alpha, x)
    = \frac{1}{2\pi c} + \frac{1}{\pi} \int_0^\infty
      \frac{\mathrm{e}^t \cos x - 1}{1 - 2\mathrm{e}^t \cos x + \mathrm{e}^{2t}}\,
      t^{\alpha - 1} E_{\alpha, \alpha}(-c t^\alpha)\,\mathrm{d}t$$
  for all $x \notin 2\pi\mathbb{Z}$ (in particular every $x \in [-\pi, \pi] \setminus \{0\}$), and
  for all $x \in \mathbb{R}$ (including $x = 0$) whenever $\alpha \in (1, 2]$.
- **Statement discrepancy (Eq. 3.1) for Proposition 3.1 (`not_prop_3_1_as_printed`)**: disproves
  the printed prefactor $\frac{1}{\pi c}$ before the integral in Eq. (3.1) (`\label{G-int}`) at
  $(c = 2, \alpha = 1, x = \pi)$.
- **Repaired Proposition 3.2 (`prop_3_2_repaired`, `\label{prop-2}`)**: for every $\alpha > 2$,
  $c_\alpha = (\cos(\pi / \alpha))^{-\alpha} > 0$, $c \in (0, c_\alpha)$, and every
  $x \in \mathbb{R}$, the same $\frac{1}{\pi}$-prefactor integral representation holds.
- **Statement discrepancy (Eq. 3.1) for Proposition 3.2 (`not_prop_3_2_as_printed`)**: disproves
  the printed prefactor $\frac{1}{\pi c}$ for $\alpha > 2, c \in (0, c_\alpha)$ at
  $(\alpha = 4, c = 2 \in (0, 4), x = 0)$.
- **Remark 3.1 (`rem_3_1_supercritical_bounded`, `rem_3_1_not_integrable_supercritical`,
  `GreenFunction.tex` L457–460)**: for $\alpha > 2$ and $c \ge c_\alpha$,
  $G_{\mathbb{T}}(c, \alpha, \cdot)$ remains continuous and uniformly bounded on $\mathbb{R}$ via
  its absolutely convergent Fourier series, whereas for $c > c_\alpha$ both the Eq. (3.1) integrand
  (whenever $\cos x \neq 0$) and the Eq. (5.2) integrand fail to be integrable on $(0, \infty)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_02269

open Filter MeasureTheory Set
open scoped BigOperators Real Topology

/-! ### Poisson–Cosine Kernel and Uniform Partial-Sum Bounds -/

/-- The Poisson–cosine kernel appearing in the integral representation of $G_{\mathbb{T}}(x)$:
$$P(x, t) = \frac{\mathrm{e}^t \cos x - 1}{1 - 2\mathrm{e}^t \cos x + \mathrm{e}^{2t}}$$
(`GreenFunction.tex` Eq. 3.1). -/
def poissonCosKernel (x t : ℝ) : ℝ :=
  (Real.exp t * Real.cos x - 1) / (1 - 2 * Real.exp t * Real.cos x + Real.exp (2 * t))

/-- Unfolding formula for `poissonCosKernel`. -/
theorem poissonCosKernel_def (x t : ℝ) :
    poissonCosKernel x t =
      (Real.exp t * Real.cos x - 1) /
        (1 - 2 * Real.exp t * Real.cos x + Real.exp (2 * t)) :=
  (rfl)

private lemma exp_two_mul_eq_sq (t : ℝ) :
    Real.exp (2 * t) = Real.exp t ^ 2 := by
  rw [mul_comm, Real.exp_mul, Real.rpow_two]

/-- Algebraic positivity lower bound $1 - 2\mathrm{e}^t\cos x + \mathrm{e}^{2t} \ge
(\mathrm{e}^t - 1)^2$ for all $t \ge 0$ and $x \in \mathbb{R}$. -/
theorem poissonDenom_ge_exp_sub_one_sq (x : ℝ) {t : ℝ} (_ht : 0 ≤ t) :
    (Real.exp t - 1) ^ 2 ≤ 1 - 2 * Real.exp t * Real.cos x + Real.exp (2 * t) := by
  rw [exp_two_mul_eq_sq]
  have h1 : 0 ≤ Real.exp t := (Real.exp_pos t).le
  have hcos : Real.cos x ≤ 1 := Real.cos_le_one x
  nlinarith

/-- Strict positivity $1 - 2\mathrm{e}^t\cos x + \mathrm{e}^{2t} > 0$ for all $t > 0$ and
$x \in \mathbb{R}$. -/
theorem poissonDenom_pos (x : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < 1 - 2 * Real.exp t * Real.cos x + Real.exp (2 * t) := by
  have hgt : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
  exact lt_of_lt_of_le (sq_pos_of_pos (sub_pos.mpr hgt)) (poissonDenom_ge_exp_sub_one_sq x ht.le)

/-- Uniform quadratic lower bound for $t \ge 0$:
$$\frac{1 - \cos x}{2}(1 + \mathrm{e}^{2t}) \le 1 - 2\mathrm{e}^t\cos x + \mathrm{e}^{2t}.$$ -/
theorem poissonDenom_ge_one_sub_cos_mul (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ((1 - Real.cos x) / 2) * (1 + Real.exp (2 * t)) ≤
      1 - 2 * Real.exp t * Real.cos x + Real.exp (2 * t) := by
  rw [exp_two_mul_eq_sq]
  have hu : 1 ≤ Real.exp t := Real.one_le_exp ht
  have hc1 : Real.cos x ≤ 1 := Real.cos_le_one x
  have hc2 : -1 ≤ Real.cos x := Real.neg_one_le_cos x
  have hid : (1 - 2 * Real.exp t * Real.cos x + Real.exp t ^ 2) -
      ((1 - Real.cos x) / 2) * (1 + Real.exp t ^ 2) =
      (1 - Real.cos x) + (Real.exp t - 1) * (1 - Real.cos x) +
        ((1 + Real.cos x) / 2) * (Real.exp t - 1) ^ 2 := by ring
  have hnn1 : 0 ≤ (Real.exp t - 1) * (1 - Real.cos x) :=
    mul_nonneg (by linarith) (by linarith)
  have hnn2 : 0 ≤ ((1 + Real.cos x) / 2) * (Real.exp t - 1) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- Exact telescoping identity for finite damped cosine sums:
$$(1 - 2\mathrm{e}^t\cos x + \mathrm{e}^{2t}) \sum_{n=1}^{N} \mathrm{e}^{-nt}\cos(nx)
  = (\mathrm{e}^t\cos x - 1) - \mathrm{e}^{-Nt}\bigl(\mathrm{e}^t\cos((N+1)x) - \cos(Nx)\bigr).$$
-/
theorem mul_sum_exp_neg_mul_cos (x t : ℝ) (N : ℕ) :
    (1 - 2 * Real.exp t * Real.cos x + Real.exp (2 * t)) *
      (∑ n ∈ Finset.Icc 1 N, Real.exp (-(n : ℝ) * t) * Real.cos ((n : ℝ) * x)) =
      (Real.exp t * Real.cos x - 1) -
        Real.exp (-(N : ℝ) * t) *
          (Real.exp t * Real.cos (((N + 1 : ℕ) : ℝ) * x) - Real.cos ((N : ℝ) * x)) := by
  induction N with
  | zero =>
    simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hsplit, Finset.sum_insert hnot, mul_add, ih]
    have hexp_m : Real.exp (-(m : ℝ) * t) =
        Real.exp (-((m + 1 : ℕ) : ℝ) * t) * Real.exp t := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have hexp_2t : Real.exp (2 * t) = Real.exp t ^ 2 := exp_two_mul_eq_sq t
    have hcos_sum : Real.cos ((m : ℝ) * x) + Real.cos (((m + 1 + 1 : ℕ) : ℝ) * x) =
        2 * Real.cos x * Real.cos (((m + 1 : ℕ) : ℝ) * x) := by
      have h1 : (m : ℝ) * x = ((m + 1 : ℕ) : ℝ) * x - x := by push_cast; ring
      have h2 : ((m + 1 + 1 : ℕ) : ℝ) * x = ((m + 1 : ℕ) : ℝ) * x + x := by push_cast; ring
      rw [h1, h2, Real.cos_sub, Real.cos_add]; ring
    rw [hexp_m, hexp_2t]
    linear_combination Real.exp (-((m + 1 : ℕ) : ℝ) * t) * Real.exp t * hcos_sum

/-- Pointwise convergence of the damped cosine partial sums to `poissonCosKernel x t` for all
$t > 0$ and $x \in \mathbb{R}$. -/
theorem tendsto_sum_exp_neg_mul_cos (x : ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, Real.exp (-(n : ℝ) * t) * Real.cos ((n : ℝ) * x))
      atTop (𝓝 (poissonCosKernel x t)) := by
  have hden : 0 < 1 - 2 * Real.exp t * Real.cos x + Real.exp (2 * t) := poissonDenom_pos x ht
  have hrem : Tendsto (fun N : ℕ ↦ Real.exp (-(N : ℝ) * t) *
      (Real.exp t * Real.cos (((N + 1 : ℕ) : ℝ) * x) - Real.cos ((N : ℝ) * x)))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm'
      (a := fun N : ℕ ↦ (Real.exp t + 1) * Real.exp (-t * (N : ℝ))) ?_ ?_
    · exact Eventually.of_forall fun N ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
          show -(N : ℝ) * t = -t * (N : ℝ) by ring]
        have htri : |Real.exp t * Real.cos (((N + 1 : ℕ) : ℝ) * x) - Real.cos ((N : ℝ) * x)| ≤
            Real.exp t + 1 := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos t)]
          nlinarith [Real.abs_cos_le_one (((N + 1 : ℕ) : ℝ) * x),
            Real.abs_cos_le_one ((N : ℝ) * x), Real.exp_pos t]
        calc Real.exp (-t * (N : ℝ)) *
              |Real.exp t * Real.cos (((N + 1 : ℕ) : ℝ) * x) - Real.cos ((N : ℝ) * x)|
            ≤ Real.exp (-t * (N : ℝ)) * (Real.exp t + 1) :=
              mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le
          _ = (Real.exp t + 1) * Real.exp (-t * (N : ℝ)) := mul_comm _ _
    · have h0 := (Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos ht)
          tendsto_natCast_atTop_atTop)).const_mul (Real.exp t + 1)
      rw [mul_zero] at h0
      exact h0.congr fun _ ↦ rfl
  have hquot := ((tendsto_const_nhds (x := Real.exp t * Real.cos x - 1)).sub hrem).div_const
    (1 - 2 * Real.exp t * Real.cos x + Real.exp (2 * t))
  rw [sub_zero, ← poissonCosKernel_def] at hquot
  refine hquot.congr fun N ↦ ?_
  rw [← mul_sum_exp_neg_mul_cos x t N, mul_div_cancel_left₀ _ hden.ne']

/-- Uniform $\mathrm{e}^{-t}$ bound on all damped cosine partial sums whenever $\cos x < 1$:
for all $t \ge 0$ and $N \in \mathbb{N}$,
$$\left|\sum_{n=1}^{N} \mathrm{e}^{-nt}\cos(nx)\right| \le \frac{8}{1 - \cos x} \mathrm{e}^{-t}.$$
-/
theorem abs_sum_exp_neg_mul_cos_le_of_cos_lt_one {x : ℝ} (hcos : Real.cos x < 1)
    {t : ℝ} (ht : 0 ≤ t) (N : ℕ) :
    |∑ n ∈ Finset.Icc 1 N, Real.exp (-(n : ℝ) * t) * Real.cos ((n : ℝ) * x)| ≤
      (8 / (1 - Real.cos x)) * Real.exp (-t) := by
  have h1c : 0 < 1 - Real.cos x := sub_pos.mpr hcos
  cases N with
  | zero =>
    simp only [Nat.zero_lt_one, Finset.Icc_eq_empty_of_lt, Finset.sum_empty, abs_zero]
    positivity
  | succ m =>
    have hden_ge : ((1 - Real.cos x) / 2) * Real.exp (2 * t) ≤
        1 - 2 * Real.exp t * Real.cos x + Real.exp (2 * t) := by
      have h0 := poissonDenom_ge_one_sub_cos_mul x ht
      have h1 : ((1 - Real.cos x) / 2) * Real.exp (2 * t) ≤
          ((1 - Real.cos x) / 2) * (1 + Real.exp (2 * t)) := by nlinarith
      exact h1.trans h0
    have hden_pos : 0 < 1 - 2 * Real.exp t * Real.cos x + Real.exp (2 * t) :=
      lt_of_lt_of_le (by positivity) hden_ge
    have hid := congrArg abs (mul_sum_exp_neg_mul_cos x t (m + 1))
    rw [abs_mul, abs_of_pos hden_pos] at hid
    have hnum_le : |(Real.exp t * Real.cos x - 1) -
        Real.exp (-((m + 1 : ℕ) : ℝ) * t) *
          (Real.exp t * Real.cos (((m + 1 + 1 : ℕ) : ℝ) * x) -
            Real.cos (((m + 1 : ℕ) : ℝ) * x))| ≤ 4 * Real.exp t := by
      have hrew : Real.exp (-((m + 1 : ℕ) : ℝ) * t) *
          (Real.exp t * Real.cos (((m + 1 + 1 : ℕ) : ℝ) * x) -
            Real.cos (((m + 1 : ℕ) : ℝ) * x)) =
          Real.exp (-(m : ℝ) * t) * Real.cos (((m + 1 + 1 : ℕ) : ℝ) * x) -
            Real.exp (-((m + 1 : ℕ) : ℝ) * t) * Real.cos (((m + 1 : ℕ) : ℝ) * x) := by
        have hm_exp : Real.exp (-((m + 1 : ℕ) : ℝ) * t) * Real.exp t =
            Real.exp (-(m : ℝ) * t) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        calc Real.exp (-((m + 1 : ℕ) : ℝ) * t) *
                (Real.exp t * Real.cos (((m + 1 + 1 : ℕ) : ℝ) * x) -
                  Real.cos (((m + 1 : ℕ) : ℝ) * x))
            = (Real.exp (-((m + 1 : ℕ) : ℝ) * t) * Real.exp t) *
                Real.cos (((m + 1 + 1 : ℕ) : ℝ) * x) -
                Real.exp (-((m + 1 : ℕ) : ℝ) * t) * Real.cos (((m + 1 : ℕ) : ℝ) * x) := by ring
          _ = _ := by rw [hm_exp]
      rw [hrew]
      have he1 : Real.exp (-(m : ℝ) * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
      have he2 : Real.exp (-((m + 1 : ℕ) : ℝ) * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (m + 1)])
      have he_ge1 : 1 ≤ Real.exp t := Real.one_le_exp ht
      have hb1 : |Real.exp t * Real.cos x - 1| ≤ Real.exp t + 1 := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_pos (Real.exp_pos t), abs_one]
        nlinarith [Real.abs_cos_le_one x, Real.exp_pos t]
      have hb2 : |Real.exp (-(m : ℝ) * t) * Real.cos (((m + 1 + 1 : ℕ) : ℝ) * x) -
          Real.exp (-((m + 1 : ℕ) : ℝ) * t) * Real.cos (((m + 1 : ℕ) : ℝ) * x)| ≤ 2 := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        have hc_a := Real.abs_cos_le_one (((m + 1 + 1 : ℕ) : ℝ) * x)
        have hc_b := Real.abs_cos_le_one (((m + 1 : ℕ) : ℝ) * x)
        nlinarith [Real.exp_pos (-(m : ℝ) * t), Real.exp_pos (-((m + 1 : ℕ) : ℝ) * t)]
      calc _ ≤ |Real.exp t * Real.cos x - 1| +
              |Real.exp (-(m : ℝ) * t) * Real.cos (((m + 1 + 1 : ℕ) : ℝ) * x) -
                Real.exp (-((m + 1 : ℕ) : ℝ) * t) * Real.cos (((m + 1 : ℕ) : ℝ) * x)| :=
            abs_sub _ _
        _ ≤ (Real.exp t + 1) + 2 := add_le_add hb1 hb2
        _ ≤ 4 * Real.exp t := by linarith
    rw [← hid, ← le_div_iff₀' hden_pos] at hnum_le
    refine hnum_le.trans ?_
    calc 4 * Real.exp t / (1 - 2 * Real.exp t * Real.cos x + Real.exp (2 * t))
        ≤ 4 * Real.exp t / (((1 - Real.cos x) / 2) * Real.exp (2 * t)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      _ = (8 / (1 - Real.cos x)) * Real.exp (-t) := by
          rw [exp_two_mul_eq_sq, Real.exp_neg]
          field_simp [h1c.ne', (Real.exp_pos t).ne']
          ring

/-- Uniform $(\mathrm{e}^t - 1)^{-1}$ bound on all damped cosine partial sums for EVERY
$x \in \mathbb{R}$ and $t > 0$. -/
theorem abs_sum_exp_neg_mul_cos_le_inv_exp_sub_one (x : ℝ) {t : ℝ} (ht : 0 < t) (N : ℕ) :
    |∑ n ∈ Finset.Icc 1 N, Real.exp (-(n : ℝ) * t) * Real.cos ((n : ℝ) * x)| ≤
      1 / (Real.exp t - 1) := by
  have he_sub : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  have hsum_zero : (∑ n ∈ Finset.Icc 1 N, Real.exp (-(n : ℝ) * t)) ≤
      1 / (Real.exp t - 1) := by
    have hid0 := mul_sum_exp_neg_mul_cos 0 t N
    simp only [Real.cos_zero, mul_one, mul_zero] at hid0
    have hden0 : 1 - 2 * Real.exp t + Real.exp (2 * t) = (Real.exp t - 1) ^ 2 := by
      rw [exp_two_mul_eq_sq]; ring
    rw [hden0] at hid0
    have h1 : (Real.exp t - 1) ^ 2 * (∑ n ∈ Finset.Icc 1 N, Real.exp (-(n : ℝ) * t)) ≤
        Real.exp t - 1 := by
      have hnn : 0 ≤ Real.exp (-(N : ℝ) * t) * (Real.exp t - 1) :=
        mul_nonneg (Real.exp_pos _).le he_sub.le
      linarith
    calc ∑ n ∈ Finset.Icc 1 N, Real.exp (-(n : ℝ) * t)
        ≤ (Real.exp t - 1) / (Real.exp t - 1) ^ 2 :=
          (le_div_iff₀' (sq_pos_of_pos he_sub)).mpr h1
      _ = 1 / (Real.exp t - 1) := by field_simp [he_sub.ne']
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun n _ ↦ ?_) hsum_zero)
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

/-- Pointwise bounds on `poissonCosKernel x t` inherited from the partial sums. -/
theorem abs_poissonCosKernel_le {x t : ℝ} (ht : 0 < t) :
    |poissonCosKernel x t| ≤ 1 / (Real.exp t - 1) ∧
    (Real.cos x < 1 → |poissonCosKernel x t| ≤ (8 / (1 - Real.cos x)) * Real.exp (-t)) := by
  have htend := (tendsto_sum_exp_neg_mul_cos x ht).abs
  refine ⟨le_of_tendsto htend (Eventually.of_forall fun N ↦
      abs_sum_exp_neg_mul_cos_le_inv_exp_sub_one x ht N),
    fun hcos ↦ le_of_tendsto htend (Eventually.of_forall fun N ↦
      abs_sum_exp_neg_mul_cos_le_of_cos_lt_one hcos ht.le N)⟩

/-! ### Shared Dominated Convergence Engine for Propositions 3.1 and 3.2 -/

private lemma partial_sum_eq_laplace_integral {c α : ℝ} (hc : 0 < c) (hα0 : 0 < α)
    (hlap_int : ∀ n : ℕ, 1 ≤ n →
      IntegrableOn
        (fun t : ℝ ↦ Real.exp (-(n : ℝ) * t) * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)))
        (Set.Ioi 0))
    (hlap_val : ∀ n : ℕ, 1 ≤ n →
      (∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-(n : ℝ) * t) * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α))) =
        1 / ((n : ℝ) ^ α + c))
    (x : ℝ) (N : ℕ) :
    greenPartialSum c α N x =
      1 / (2 * Real.pi * c) +
        (1 / Real.pi) *
          ∫ t in Set.Ioi (0 : ℝ),
            (∑ n ∈ Finset.Icc 1 N, Real.exp (-(n : ℝ) * t) * Real.cos ((n : ℝ) * x)) *
              (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)) := by
  rw [greenPartialSum_eq_Icc_nat hα0]
  have hsum_int : (∫ t in Set.Ioi (0 : ℝ),
      (∑ n ∈ Finset.Icc 1 N, Real.exp (-(n : ℝ) * t) * Real.cos ((n : ℝ) * x)) *
        (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α))) =
      ∑ n ∈ Finset.Icc 1 N, Real.cos ((n : ℝ) * x) / (c + (n : ℝ) ^ α) := by
    have hrew : (fun t : ℝ ↦
        (∑ n ∈ Finset.Icc 1 N, Real.exp (-(n : ℝ) * t) * Real.cos ((n : ℝ) * x)) *
          (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α))) =
        fun t : ℝ ↦ ∑ n ∈ Finset.Icc 1 N,
          Real.cos ((n : ℝ) * x) *
            (Real.exp (-(n : ℝ) * t) * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α))) := by
      ext t
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    have hint_fsum : (∫ t in Set.Ioi (0 : ℝ),
        ∑ n ∈ Finset.Icc 1 N,
          Real.cos ((n : ℝ) * x) *
            (Real.exp (-(n : ℝ) * t) * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)))) =
        ∑ n ∈ Finset.Icc 1 N,
          ∫ t in Set.Ioi (0 : ℝ),
            Real.cos ((n : ℝ) * x) *
              (Real.exp (-(n : ℝ) * t) * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α))) := by
      have hmem_int : ∀ n ∈ Finset.Icc 1 N, IntegrableOn
          (fun t : ℝ ↦ Real.cos ((n : ℝ) * x) *
            (Real.exp (-(n : ℝ) * t) * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α))))
          (Set.Ioi 0) :=
        fun n hn ↦ (hlap_int n (Finset.mem_Icc.mp hn).1).const_mul _
      revert hmem_int
      refine Finset.induction_on (Finset.Icc 1 N) (by simp) fun a s ha ih hmem ↦ ?_
      simp_rw [Finset.sum_insert ha]
      have ha_int : IntegrableOn
          (fun t : ℝ ↦ Real.cos ((a : ℝ) * x) *
            (Real.exp (-(a : ℝ) * t) * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α))))
          (Set.Ioi 0) := hmem a (Finset.mem_insert_self a s)
      have hs_int : IntegrableOn
          (fun t : ℝ ↦ ∑ n ∈ s, Real.cos ((n : ℝ) * x) *
            (Real.exp (-(n : ℝ) * t) * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α))))
          (Set.Ioi 0) := by
        have hsub : ∀ n ∈ s, IntegrableOn
            (fun t : ℝ ↦ Real.cos ((n : ℝ) * x) *
              (Real.exp (-(n : ℝ) * t) * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α))))
            (Set.Ioi 0) := fun n hn ↦ hmem n (Finset.mem_insert_of_mem hn)
        clear ih ha hmem ha_int
        induction s using Finset.induction_on with
        | empty => simp
        | insert b t hb iht =>
          simp_rw [Finset.sum_insert hb]
          exact (hsub b (Finset.mem_insert_self b t)).add
            (iht fun n hn ↦ hsub n (Finset.mem_insert_of_mem hn))
      rw [integral_add ha_int hs_int, ih (fun n hn ↦ hmem n (Finset.mem_insert_of_mem hn))]
    rw [hrew, hint_fsum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [integral_const_mul, hlap_val n (Finset.mem_Icc.mp hn).1, add_comm ((n : ℝ) ^ α) c]
    ring
  rw [hsum_int]
  set S := ∑ n ∈ Finset.Icc 1 N, Real.cos ((n : ℝ) * x) / (c + (n : ℝ) ^ α)
  field_simp [Real.pi_ne_zero, hc.ne']

private lemma integrableOn_inv_exp_sub_one_mul_mittagLeffler {c α : ℝ} (_hc : 0 < c) (hα1 : 1 < α)
    (hlap1 : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-1 * t) * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)))
      (Set.Ioi 0)) :
    IntegrableOn
      (fun t : ℝ ↦
        (1 / (Real.exp t - 1)) * (t ^ (α - 1) * |Real.mittagLeffler α α (-c * t ^ α)|))
      (Set.Ioi 0) := by
  have hα0 : 0 < α := by linarith
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · -- Near t = 0: |E_{α,α}(-c t^α)| is bounded on [0, 1] and (e^t - 1)⁻¹ t^{α-1} ≤ t^{α-2}
    have hcont_ml : Continuous fun u : ℝ ↦ |Real.mittagLeffler α α (-c * u)| :=
      continuous_abs.comp ((Real.contDiff_mittagLeffler hα0 α).continuous.comp
        (continuous_const.mul continuous_id))
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.image hcont_ml).bddAbove
    set B₀ := max 1 M₀
    have hB₀_pos : 0 < B₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hrpow_int : IntegrableOn (fun t : ℝ ↦ B₀ * t ^ (α - 2)) (Set.Ioc 0 1) :=
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith)).1).const_mul B₀
    refine hrpow_int.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      refine (ContinuousOn.div continuousOn_const
        (Real.continuous_exp.continuousOn.sub continuousOn_const)
        fun t (ht : t ∈ Set.Ioc (0 : ℝ) 1) ↦
          sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr ht.1).ne').mul ?_
      refine (ContinuousOn.rpow_const continuousOn_id
        fun t (ht : t ∈ Set.Ioc (0 : ℝ) 1) ↦ Or.inl ht.1.ne').mul ?_
      exact continuous_abs.comp_continuousOn
        ((Real.contDiff_mittagLeffler hα0 α).continuous.comp_continuousOn
          (continuousOn_const.mul
            (ContinuousOn.rpow_const continuousOn_id
              fun t (ht : t ∈ Set.Ioc (0 : ℝ) 1) ↦ Or.inl ht.1.ne')))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 < t := ht.1
      have ht1 : t ≤ 1 := ht.2
      have hexp_ge : t ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
      have htα_mem : t ^ α ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(Real.rpow_pos_of_pos ht0 α).le, Real.rpow_le_one ht0.le ht1 hα0.le⟩
      have hml_le : |Real.mittagLeffler α α (-c * t ^ α)| ≤ B₀ :=
        le_trans (hM₀ ⟨t ^ α, htα_mem, rfl⟩) (le_max_right _ _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.mpr (by linarith)),
        abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _), abs_abs]
      have hpow_split : (1 / t) * t ^ (α - 1) = t ^ (α - 2) := by
        rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add ht0]
        congr 1; ring
      calc (1 / (Real.exp t - 1)) * (t ^ (α - 1) * |Real.mittagLeffler α α (-c * t ^ α)|)
          ≤ (1 / t) * (t ^ (α - 1) * B₀) :=
            mul_le_mul (one_div_le_one_div_of_le ht0 hexp_ge)
              (mul_le_mul_of_nonneg_left hml_le (Real.rpow_pos_of_pos ht0 _).le)
              (by positivity) (by positivity)
        _ = B₀ * ((1 / t) * t ^ (α - 1)) := by ring
        _ = B₀ * t ^ (α - 2) := by rw [hpow_split]
  · -- For t > 1: (e^t - 1)⁻¹ ≤ (1 - e⁻¹)⁻¹ e^{-t}
    have h1e : 0 < 1 - Real.exp (-1) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    have hdom : IntegrableOn
        (fun t : ℝ ↦ (1 - Real.exp (-1))⁻¹ *
          ‖Real.exp (-1 * t) * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α))‖)
        (Set.Ioi 1) :=
      ((hlap1.mono_set (Set.Ioi_subset_Ioi zero_le_one)).norm).const_mul (1 - Real.exp (-1))⁻¹
    refine hdom.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine (ContinuousOn.div continuousOn_const
        (Real.continuous_exp.continuousOn.sub continuousOn_const)
        fun t ht ↦ sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (zero_lt_one.trans ht)).ne').mul ?_
      refine (ContinuousOn.rpow_const continuousOn_id
        fun t ht ↦ Or.inl (zero_lt_one.trans ht).ne').mul ?_
      exact continuous_abs.comp_continuousOn
        ((Real.contDiff_mittagLeffler hα0 α).continuous.comp_continuousOn
          (continuousOn_const.mul
            (ContinuousOn.rpow_const continuousOn_id
              fun t ht ↦ Or.inl (zero_lt_one.trans ht).ne')))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : 1 < t := mem_Ioi.mp ht
      have ht0 : 0 < t := zero_lt_one.trans ht1
      have hexp_sub : Real.exp t * (1 - Real.exp (-1)) ≤ Real.exp t - 1 := by
        have he_le : Real.exp (-t) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
        have hprod : Real.exp t * Real.exp (-t) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        nlinarith [Real.exp_pos t]
      have hinv_le : 1 / (Real.exp t - 1) ≤ (1 - Real.exp (-1))⁻¹ * Real.exp (-1 * t) := by
        calc 1 / (Real.exp t - 1)
            ≤ 1 / (Real.exp t * (1 - Real.exp (-1))) :=
              one_div_le_one_div_of_le (by positivity) hexp_sub
          _ = (1 - Real.exp (-1))⁻¹ * Real.exp (-1 * t) := by
              rw [one_div, mul_inv, mul_comm, ← Real.exp_neg t, show -t = -1 * t by ring]
      have he_sub_pos : 0 < 1 / (Real.exp t - 1) :=
        one_div_pos.mpr (by linarith [Real.one_lt_exp_iff.mpr ht0])
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos he_sub_pos,
        abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _), abs_abs,
        Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
      calc (1 / (Real.exp t - 1)) * (t ^ (α - 1) * |Real.mittagLeffler α α (-c * t ^ α)|)
          ≤ ((1 - Real.exp (-1))⁻¹ * Real.exp (-1 * t)) *
              (t ^ (α - 1) * |Real.mittagLeffler α α (-c * t ^ α)|) :=
            mul_le_mul_of_nonneg_right hinv_le (by positivity)
        _ = (1 - Real.exp (-1))⁻¹ *
              (Real.exp (-1 * t) * (t ^ (α - 1) * |Real.mittagLeffler α α (-c * t ^ α)|)) := by
            ring

private lemma cos_lt_one_of_sin_half_ne_zero {x : ℝ} (hx : Real.sin (x / 2) ≠ 0) :
    Real.cos x < 1 := by
  have h1 : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have h2 : x = 2 * (x / 2) := by ring
    conv_lhs => rw [h2, Real.cos_two_mul']
    linear_combination -(Real.sin_sq_add_cos_sq (x / 2))
  have hpos : 0 < 2 * Real.sin (x / 2) ^ 2 := mul_pos two_pos (sq_pos_of_ne_zero hx)
  linarith

/-! ### Proposition 3.1 (`\label{prop-1}`) and Statement Discrepancy (Eq. 3.1) -/

/-- **Proposition 3.1 (`\label{prop-1}`, repaired Eq. 3.1 `\label{G-int}`)**: for every $c > 0$
and $\alpha \in (0, 2]$, the periodic Green's function admits the convergent Mittag-Leffler
integral representation with prefactor $\frac{1}{\pi}$ (Statement discrepancy (Eq. 3.1): replacing
the printed prefactor $\frac{1}{\pi c}$ with $\frac{1}{\pi}$):
$$G_{\mathbb{T}}(c, \alpha, x)
  = \frac{1}{2\pi c} + \frac{1}{\pi} \int_0^\infty
    \frac{\mathrm{e}^t \cos x - 1}{1 - 2\mathrm{e}^t \cos x + \mathrm{e}^{2t}}\,
    t^{\alpha - 1} E_{\alpha, \alpha}(-c t^\alpha)\,\mathrm{d}t$$
for all $x \in \mathbb{R}$ with $\sin(x / 2) \neq 0$ (in particular every
$x \in [-\pi, \pi] \setminus \{0\}$), and for all $x \in \mathbb{R}$ (including $x = 0$) whenever
$\alpha \in (1, 2]$. -/
theorem prop_3_1_repaired {c α : ℝ} (hc : 0 < c) (hα0 : 0 < α) (hα2 : α ≤ 2) :
    (∀ x : ℝ, Real.sin (x / 2) ≠ 0 →
      IntegrableOn
        (fun t : ℝ ↦ poissonCosKernel x t * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)))
        (Set.Ioi 0) ∧
      greenPeriodic c α x =
        1 / (2 * Real.pi * c) +
          (1 / Real.pi) *
            ∫ t in Set.Ioi (0 : ℝ),
              poissonCosKernel x t * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α))) ∧
    (1 < α → ∀ x : ℝ,
      IntegrableOn
        (fun t : ℝ ↦ poissonCosKernel x t * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)))
        (Set.Ioi 0) ∧
      greenPeriodic c α x =
        1 / (2 * Real.pi * c) +
          (1 / Real.pi) *
            ∫ t in Set.Ioi (0 : ℝ),
              poissonCosKernel x t * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α))) := by
  have hlap_int : ∀ n : ℕ, 1 ≤ n →
      IntegrableOn
        (fun t : ℝ ↦ Real.exp (-(n : ℝ) * t) * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)))
        (Set.Ioi 0) :=
    fun n hn ↦ Real.integrableOn_exp_neg_mul_rpow_mul_mittagLeffler_self_of_le_two hα0 hα2 hc
      (by exact_mod_cast (Nat.pos_of_ne_zero (by omega)))
  have hlap_val : ∀ n : ℕ, 1 ≤ n →
      (∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-(n : ℝ) * t) * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α))) =
        1 / ((n : ℝ) ^ α + c) :=
    fun n hn ↦ Real.integral_exp_neg_mul_rpow_mul_mittagLeffler_self_of_le_two hα0 hα2 hc
      (by exact_mod_cast (Nat.pos_of_ne_zero (by omega)))
  refine ⟨fun x hx ↦ ?_, fun hα1 x ↦ ?_⟩
  · have hcos : Real.cos x < 1 := cos_lt_one_of_sin_half_ne_zero hx
    have h1c : 0 < 1 - Real.cos x := sub_pos.mpr hcos
    let bound : ℝ → ℝ := fun t ↦
      (8 / (1 - Real.cos x)) *
        ‖Real.exp (-1 * t) * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α))‖
    have hbound_int : IntegrableOn bound (Set.Ioi 0) :=
      (hlap_int 1 le_rfl |>.congr_fun (fun t _ ↦ by simp) measurableSet_Ioi).norm.const_mul _
    have hint_lim : IntegrableOn
        (fun t : ℝ ↦ poissonCosKernel x t * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)))
        (Set.Ioi 0) := by
      refine hbound_int.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        refine (ContinuousOn.div (by fun_prop) (by fun_prop)
          fun t ht ↦ (poissonDenom_pos x (mem_Ioi.mp ht)).ne').mul ?_
        refine (ContinuousOn.rpow_const continuousOn_id
          fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne').mul ?_
        exact (Real.contDiff_mittagLeffler hα0 α).continuous.comp_continuousOn
          (continuousOn_const.mul
            (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne'))
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := mem_Ioi.mp ht
        dsimp only [bound]
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul (poissonCosKernel x t),
          abs_mul (Real.exp (-1 * t)), abs_of_pos (Real.exp_pos _), neg_one_mul]
        calc |poissonCosKernel x t| * |t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)|
            ≤ ((8 / (1 - Real.cos x)) * Real.exp (-t)) *
                |t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)| :=
              mul_le_mul_of_nonneg_right ((abs_poissonCosKernel_le ht0).2 hcos) (abs_nonneg _)
          _ = _ := by ring
    refine ⟨hint_lim, ?_⟩
    have hdct : Tendsto (fun N : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ),
        (∑ n ∈ Finset.Icc 1 N, Real.exp (-(n : ℝ) * t) * Real.cos ((n : ℝ) * x)) *
          (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)))
        atTop
        (𝓝 (∫ t in Set.Ioi (0 : ℝ),
          poissonCosKernel x t * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)))) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_
        hbound_int ?_
      · refine Eventually.of_forall fun N ↦ ?_
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        refine (Continuous.continuousOn (by fun_prop)).mul ?_
        refine (ContinuousOn.rpow_const continuousOn_id
          fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne').mul ?_
        exact (Real.contDiff_mittagLeffler hα0 α).continuous.comp_continuousOn
          (continuousOn_const.mul
            (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne'))
      · refine Eventually.of_forall fun N ↦ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := mem_Ioi.mp ht
        dsimp only [bound]
        rw [Real.norm_eq_abs, Real.norm_eq_abs,
          abs_mul (∑ n ∈ Finset.Icc 1 N, Real.exp (-(n : ℝ) * t) * Real.cos ((n : ℝ) * x)),
          abs_mul (Real.exp (-1 * t)), abs_of_pos (Real.exp_pos _), neg_one_mul]
        calc |∑ n ∈ Finset.Icc 1 N, Real.exp (-(n : ℝ) * t) * Real.cos ((n : ℝ) * x)| *
              |t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)|
            ≤ ((8 / (1 - Real.cos x)) * Real.exp (-t)) *
                |t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)| :=
              mul_le_mul_of_nonneg_right
                (abs_sum_exp_neg_mul_cos_le_of_cos_lt_one hcos ht0.le N) (abs_nonneg _)
          _ = _ := by ring
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact (tendsto_sum_exp_neg_mul_cos x (mem_Ioi.mp ht)).mul_const _
    have hrhs := (tendsto_const_nhds.add (tendsto_const_nhds.mul hdct)).congr fun N ↦
      (partial_sum_eq_laplace_integral hc hα0 hlap_int hlap_val x N).symm
    exact tendsto_nhds_unique (tendsto_greenPartialSum_of_sin_half_ne_zero hc hα0 hx) hrhs
  · let bound : ℝ → ℝ := fun t ↦
      (1 / (Real.exp t - 1)) * (t ^ (α - 1) * |Real.mittagLeffler α α (-c * t ^ α)|)
    have hbound_int : IntegrableOn bound (Set.Ioi 0) :=
      integrableOn_inv_exp_sub_one_mul_mittagLeffler hc hα1
        ((hlap_int 1 le_rfl).congr_fun (fun t _ ↦ by simp) measurableSet_Ioi)
    have hint_lim : IntegrableOn
        (fun t : ℝ ↦ poissonCosKernel x t * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)))
        (Set.Ioi 0) := by
      refine hbound_int.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        refine (ContinuousOn.div (by fun_prop) (by fun_prop)
          fun t ht ↦ (poissonDenom_pos x (mem_Ioi.mp ht)).ne').mul ?_
        refine (ContinuousOn.rpow_const continuousOn_id
          fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne').mul ?_
        exact (Real.contDiff_mittagLeffler hα0 α).continuous.comp_continuousOn
          (continuousOn_const.mul
            (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne'))
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := mem_Ioi.mp ht
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
        exact mul_le_mul_of_nonneg_right (abs_poissonCosKernel_le ht0).1 (by positivity)
    refine ⟨hint_lim, ?_⟩
    have hdct : Tendsto (fun N : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ),
        (∑ n ∈ Finset.Icc 1 N, Real.exp (-(n : ℝ) * t) * Real.cos ((n : ℝ) * x)) *
          (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)))
        atTop
        (𝓝 (∫ t in Set.Ioi (0 : ℝ),
          poissonCosKernel x t * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)))) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_
        hbound_int ?_
      · refine Eventually.of_forall fun N ↦ ?_
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        refine (Continuous.continuousOn (by fun_prop)).mul ?_
        refine (ContinuousOn.rpow_const continuousOn_id
          fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne').mul ?_
        exact (Real.contDiff_mittagLeffler hα0 α).continuous.comp_continuousOn
          (continuousOn_const.mul
            (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne'))
      · refine Eventually.of_forall fun N ↦ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := mem_Ioi.mp ht
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
        exact mul_le_mul_of_nonneg_right
          (abs_sum_exp_neg_mul_cos_le_inv_exp_sub_one x ht0 N) (by positivity)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact (tendsto_sum_exp_neg_mul_cos x (mem_Ioi.mp ht)).mul_const _
    have hrhs := (tendsto_const_nhds.add (tendsto_const_nhds.mul hdct)).congr fun N ↦
      (partial_sum_eq_laplace_integral hc hα0 hlap_int hlap_val x N).symm
    exact tendsto_nhds_unique (hasSum_and_tendsto_greenPeriodic_of_one_lt hc hα1 x).1 hrhs

/-- **Divergence of the Eq. (3.1) integral at $x = 0$ for $\alpha \in (0, 1]$**
(`GreenFunction.tex` L422–423): for every $c > 0$ and $\alpha \in (0, 1]$, the integrand
$P(0, t)\, t^{\alpha - 1} E_{\alpha, \alpha}(-c t^\alpha)$ fails to be integrable on $(0, \infty)$
because $P(0, t) = (\mathrm{e}^t - 1)^{-1} \sim t^{-1}$ as $t \to 0^+$ while $t^{\alpha - 1} \ge 1$
and $E_{\alpha, \alpha}(-c t^\alpha) \ge m_c > 0$ on $(0, 1]$. -/
theorem not_integrableOn_prop_3_1_at_zero_of_le_one {c α : ℝ} (hc : 0 < c) (hα0 : 0 < α)
    (hα1 : α ≤ 1) :
    ¬ IntegrableOn
      (fun t : ℝ ↦ poissonCosKernel 0 t * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)))
      (Set.Ioi 0) := by
  intro hint
  have hint_Ioc : IntegrableOn
      (fun t : ℝ ↦ poissonCosKernel 0 t * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)))
      (Set.Ioc 0 1) :=
    hint.mono_set Set.Ioc_subset_Ioi_self
  let g : ℝ → ℝ := fun u ↦ Real.mittagLeffler α α (-c * u)
  have hg_cont : Continuous g :=
    (Real.contDiff_mittagLeffler hα0 α).continuous.comp (continuous_const.mul continuous_id)
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one) hg_cont.continuousOn
  set m_c : ℝ := g u₀
  have hm_pos : 0 < m_c := by
    have hcu_nn : 0 ≤ c * u₀ := mul_nonneg hc.le hu₀_mem.1
    simpa [m_c, g, neg_mul] using Real.mittagLeffler_self_neg_pos hα0 hα1 (c * u₀)
  have hmc4_pos : 0 < m_c / 4 := by positivity
  have hlower : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      (m_c / 4) * t⁻¹ ≤
        poissonCosKernel 0 t * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have hexp_gt : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht0
    have hexp_sub_pos : 0 < Real.exp t - 1 := sub_pos.mpr hexp_gt
    have hp0 : poissonCosKernel 0 t = 1 / (Real.exp t - 1) := by
      rw [poissonCosKernel_def, Real.cos_zero, mul_one, mul_one, exp_two_mul_eq_sq]
      have hden : 1 - 2 * Real.exp t + Real.exp t ^ 2 = (Real.exp t - 1) ^ 2 := by ring
      rw [hden]
      field_simp [hexp_sub_pos.ne']
    have hexp_le : Real.exp t - 1 ≤ 4 * t := by
      rcases le_or_gt t (1 / 2) with hhalf | hhalf
      · have h1t_pos : 0 < 1 - t := by linarith
        have hexp_neg : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
        have hexp_inv : Real.exp t ≤ (1 - t)⁻¹ := by
          rw [Real.exp_neg] at hexp_neg
          have hprod : Real.exp t * (1 - t) ≤ 1 := by
            have h := mul_le_mul_of_nonneg_left hexp_neg (Real.exp_pos t).le
            rwa [mul_inv_cancel₀ (Real.exp_pos t).ne'] at h
          rw [inv_eq_one_div, le_div_iff₀ h1t_pos]
          exact hprod
        have hinv_le : (1 - t)⁻¹ ≤ 1 + 4 * t := by
          rw [inv_eq_one_div, div_le_iff₀ h1t_pos]
          nlinarith
        linarith
      · have hexp_three : Real.exp t ≤ 3 :=
          (Real.exp_le_exp.mpr ht1).trans Real.exp_one_lt_three.le
        linarith
    have hp_ge : 1 / (4 * t) ≤ poissonCosKernel 0 t := by
      rw [hp0]
      exact one_div_le_one_div_of_le hexp_sub_pos hexp_le
    have hrpow_ge : 1 ≤ t ^ (α - 1) := by
      simpa [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith : α - 1 ≤
        0)
    have htα_mem : t ^ α ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(Real.rpow_pos_of_pos ht0 α).le, Real.rpow_le_one ht0.le ht1 hα0.le⟩
    have hml_ge : m_c ≤ Real.mittagLeffler α α (-c * t ^ α) := hu₀_min htα_mem
    have hprod_ge : (1 / (4 * t)) * (1 * m_c) ≤
        poissonCosKernel 0 t * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)) :=
      mul_le_mul hp_ge (mul_le_mul hrpow_ge hml_ge hm_pos.le (zero_le_one.trans hrpow_ge))
        (mul_nonneg zero_le_one hm_pos.le) (le_trans (by positivity) hp_ge)
    have hrew : (m_c / 4) * t⁻¹ = (1 / (4 * t)) * (1 * m_c) := by ring
    rwa [hrew]
  have hinv_scaled : IntegrableOn (fun t : ℝ ↦ (m_c / 4) * t⁻¹) (Set.Ioc 0 1) := by
    refine hint_Ioc.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      exact continuousOn_const.mul
        (continuousOn_id.inv₀ fun _ (ht : _ ∈ Set.Ioc (0 : ℝ) 1) ↦ ht.1.ne')
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 < t := ht.1
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos hmc4_pos (inv_pos.mpr ht0))]
      exact hlower t ht
  have hinv_int : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Set.Ioc 0 1) := by
    have h : IntegrableOn (fun t : ℝ ↦ (m_c / 4)⁻¹ * ((m_c / 4) * t⁻¹)) (Set.Ioc 0 1) :=
      hinv_scaled.const_mul (m_c / 4)⁻¹
    refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioc
    field_simp [hm_pos.ne']
  have hinterval : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hinv_int
  rcases intervalIntegrable_inv_iff.mp hinterval with h01 | hnot
  · norm_num at h01
  · exact hnot (Set.left_mem_uIcc)

/-- **Statement discrepancy (Eq. 3.1) disproof for Proposition 3.1 (`GreenFunction.tex` Eq. 3.1,
L371–373)**: the printed prefactor $\frac{1}{\pi c}$ before the integral fails at
$(c = 2, \alpha = 1, x = \pi)$. -/
theorem not_prop_3_1_as_printed :
    ¬ (∀ c > 0, ∀ α ∈ Set.Ioc (0 : ℝ) 2, ∀ x ∈ Set.Icc (-Real.pi) Real.pi, x ≠ 0 →
      greenPeriodic c α x =
        1 / (2 * Real.pi * c) +
          (1 / (Real.pi * c)) *
            ∫ t in Set.Ioi (0 : ℝ),
              poissonCosKernel x t * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α))) := by
  intro hall
  have hpi_mem : Real.pi ∈ Set.Icc (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], le_rfl⟩
  have hsin_pi : Real.sin (Real.pi / 2) ≠ 0 := by rw [Real.sin_pi_div_two]; norm_num
  have hprinted := hall 2 two_pos 1 ⟨zero_lt_one, one_le_two⟩ Real.pi hpi_mem Real.pi_ne_zero
  obtain ⟨hint, htrue⟩ := (prop_3_1_repaired (c := 2) (α := 1) two_pos zero_lt_one one_le_two).1
    Real.pi hsin_pi
  set I := ∫ t in Set.Ioi (0 : ℝ),
    poissonCosKernel Real.pi t * (t ^ ((1 : ℝ) - 1) * Real.mittagLeffler 1 1 (-2 * t ^ (1 : ℝ)))
  have hI_zero : I = 0 := by
    have hdiff : (1 / Real.pi - 1 / (Real.pi * 2)) * I = 0 := by linarith [hprinted, htrue]
    have hcoef : 1 / Real.pi - 1 / (Real.pi * 2) ≠ 0 := by
      have : 1 / Real.pi - 1 / (Real.pi * 2) = 1 / (2 * Real.pi) := by
        field_simp [Real.pi_ne_zero]; ring
      rw [this]; positivity
    exact (mul_eq_zero.mp hdiff).resolve_left hcoef
  -- Yet on (0, 1) ⊆ (0, ∞), the integrand at (c = 2, α = 1, x = π) is -e^{-2t} / (1 + e^t) < 0
  have hneg_integrand : ∀ t : ℝ, 0 < t →
      poissonCosKernel Real.pi t *
        (t ^ ((1 : ℝ) - 1) * Real.mittagLeffler 1 1 (-2 * t ^ (1 : ℝ))) =
        -(Real.exp (-2 * t) / (1 + Real.exp t)) := by
    intro t _
    rw [poissonCosKernel_def, Real.cos_pi, sub_self, Real.rpow_zero, Real.rpow_one, one_mul,
      ← Real.mittagLefflerOne_def, Real.mittagLefflerOne_one, exp_two_mul_eq_sq]
    have hden : 1 - 2 * Real.exp t * (-1) + Real.exp t ^ 2 = (1 + Real.exp t) ^ 2 := by ring
    rw [hden]
    have h1e : 1 + Real.exp t ≠ 0 := by positivity
    field_simp [h1e]; ring
  have hI_le : I ≤ ∫ t in Set.Ioc (0 : ℝ) 1, -(Real.exp (-2 * t) / (1 + Real.exp t)) := by
    have hsplit : I =
        (∫ t in Set.Ioc (0 : ℝ) 1,
          poissonCosKernel Real.pi t *
            (t ^ ((1 : ℝ) - 1) * Real.mittagLeffler 1 1 (-2 * t ^ (1 : ℝ)))) +
        (∫ t in Set.Ioi (1 : ℝ),
          poissonCosKernel Real.pi t *
            (t ^ ((1 : ℝ) - 1) * Real.mittagLeffler 1 1 (-2 * t ^ (1 : ℝ)))) := by
      dsimp only [I]
      rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
        setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          (hint.mono_set Set.Ioc_subset_Ioi_self)
          (hint.mono_set (Set.Ioi_subset_Ioi zero_le_one))]
    have htail_le : (∫ t in Set.Ioi (1 : ℝ),
        poissonCosKernel Real.pi t *
          (t ^ ((1 : ℝ) - 1) * Real.mittagLeffler 1 1 (-2 * t ^ (1 : ℝ)))) ≤ 0 := by
      refine setIntegral_nonpos measurableSet_Ioi fun t ht ↦ ?_
      rw [hneg_integrand t (zero_lt_one.trans ht)]
      exact neg_nonpos.mpr (by positivity)
    have hhead_eq : (∫ t in Set.Ioc (0 : ℝ) 1,
        poissonCosKernel Real.pi t *
          (t ^ ((1 : ℝ) - 1) * Real.mittagLeffler 1 1 (-2 * t ^ (1 : ℝ)))) =
        ∫ t in Set.Ioc (0 : ℝ) 1, -(Real.exp (-2 * t) / (1 + Real.exp t)) :=
      setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ hneg_integrand t ht.1
    rw [hsplit, hhead_eq]
    exact add_le_of_nonpos_right htail_le
  have hhead_lt : (∫ t in Set.Ioc (0 : ℝ) 1, -(Real.exp (-2 * t) / (1 + Real.exp t))) < 0 := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hcont : Continuous fun t : ℝ ↦ -(Real.exp (-2 * t) / (1 + Real.exp t)) :=
      (Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity).neg
    have hpos : 0 < ∫ t in (0 : ℝ)..1, Real.exp (-2 * t) / (1 + Real.exp t) :=
      intervalIntegral.integral_pos zero_lt_one
        (Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity).continuousOn
        (fun t _ ↦ by positivity)
        ⟨1 / 2, by norm_num, by positivity⟩
    have hneg_eq : (∫ t in (0 : ℝ)..1, -(Real.exp (-2 * t) / (1 + Real.exp t))) =
        -(∫ t in (0 : ℝ)..1, Real.exp (-2 * t) / (1 + Real.exp t)) :=
      intervalIntegral.integral_neg
    linarith
  linarith

/-! ### Proposition 3.2 (`\label{prop-2}`), Statement Discrepancy (Eq. 3.1), and Remark 3.1 -/

/-- **Proposition 3.2 (`\label{prop-2}`, repaired Eq. 3.1 for $\alpha > 2$)**: for every
$\alpha > 2$, $c_\alpha = (\cos(\pi / \alpha))^{-\alpha} > 0$, every $c \in (0, c_\alpha)$, and
every $x \in \mathbb{R}$, the Mittag-Leffler integral converges absolutely and
$$G_{\mathbb{T}}(c, \alpha, x)
  = \frac{1}{2\pi c} + \frac{1}{\pi} \int_0^\infty
    \frac{\mathrm{e}^t \cos x - 1}{1 - 2\mathrm{e}^t \cos x + \mathrm{e}^{2t}}\,
    t^{\alpha - 1} E_{\alpha, \alpha}(-c t^\alpha)\,\mathrm{d}t.$$ -/
theorem prop_3_2_repaired {α : ℝ} (hα2 : 2 < α) :
    0 < criticalSpeed α ∧
    ∀ c ∈ Set.Ioo 0 (criticalSpeed α), ∀ x : ℝ,
      IntegrableOn
        (fun t : ℝ ↦ poissonCosKernel x t * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)))
        (Set.Ioi 0) ∧
      greenPeriodic c α x =
        1 / (2 * Real.pi * c) +
          (1 / Real.pi) *
            ∫ t in Set.Ioi (0 : ℝ),
              poissonCosKernel x t * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)) := by
  have hα0 : 0 < α := by linarith
  have hα1 : 1 < α := by linarith
  have hcα_gt1 : 1 < criticalSpeed α := criticalSpeed_gt_one hα2
  refine ⟨ zero_lt_one.trans hcα_gt1, fun c ⟨hc0, hc_lt⟩ x ↦ ?_⟩
  have hcos_pos : 0 < Real.cos (Real.pi / α) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · linarith [div_pos Real.pi_pos hα0, Real.pi_pos]
    · rw [div_lt_div_iff₀ hα0 two_pos]; nlinarith [Real.pi_pos]
  have hsigma_lt1 : c ^ (1 / α) * Real.cos (Real.pi / α) < 1 := by
    have h1 : c ^ (1 / α) < (criticalSpeed α) ^ (1 / α) :=
      Real.rpow_lt_rpow hc0.le hc_lt (one_div_pos.mpr hα0)
    have h2 : (criticalSpeed α) ^ (1 / α) = (Real.cos (Real.pi / α))⁻¹ := by
      rw [criticalSpeed_def, ← Real.rpow_mul hcos_pos.le,
        show -α * (1 / α) = -1 by field_simp [hα0.ne'], Real.rpow_neg_one]
    rw [h2] at h1
    calc c ^ (1 / α) * Real.cos (Real.pi / α)
        < (Real.cos (Real.pi / α))⁻¹ * Real.cos (Real.pi / α) :=
          mul_lt_mul_of_pos_right h1 hcos_pos
      _ = 1 := inv_mul_cancel₀ hcos_pos.ne'
  have hlap_int : ∀ n : ℕ, 1 ≤ n →
      IntegrableOn
        (fun t : ℝ ↦ Real.exp (-(n : ℝ) * t) * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)))
        (Set.Ioi 0) :=
    fun n hn ↦ Real.integrableOn_exp_neg_mul_rpow_mul_mittagLeffler_self_of_two_lt hα2 hc0
      (hsigma_lt1.trans_le (by exact_mod_cast hn))
  have hlap_val : ∀ n : ℕ, 1 ≤ n →
      (∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-(n : ℝ) * t) * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α))) =
        1 / ((n : ℝ) ^ α + c) :=
    fun n hn ↦ Real.integral_exp_neg_mul_rpow_mul_mittagLeffler_self_of_two_lt hα2 hc0
      (hsigma_lt1.trans_le (by exact_mod_cast hn))
  let bound : ℝ → ℝ := fun t ↦
    (1 / (Real.exp t - 1)) * (t ^ (α - 1) * |Real.mittagLeffler α α (-c * t ^ α)|)
  have hbound_int : IntegrableOn bound (Set.Ioi 0) :=
    integrableOn_inv_exp_sub_one_mul_mittagLeffler hc0 hα1
      ((hlap_int 1 le_rfl).congr_fun (fun t _ ↦ by simp) measurableSet_Ioi)
  have hint_lim : IntegrableOn
      (fun t : ℝ ↦ poissonCosKernel x t * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)))
      (Set.Ioi 0) := by
    refine hbound_int.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine (ContinuousOn.div (by fun_prop) (by fun_prop)
        fun t ht ↦ (poissonDenom_pos x (mem_Ioi.mp ht)).ne').mul ?_
      refine (ContinuousOn.rpow_const continuousOn_id
        fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne').mul ?_
      exact (Real.contDiff_mittagLeffler hα0 α).continuous.comp_continuousOn
        (continuousOn_const.mul
          (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne'))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := mem_Ioi.mp ht
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
      exact mul_le_mul_of_nonneg_right (abs_poissonCosKernel_le ht0).1 (by positivity)
  refine ⟨hint_lim, ?_⟩
  have hdct : Tendsto (fun N : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ),
      (∑ n ∈ Finset.Icc 1 N, Real.exp (-(n : ℝ) * t) * Real.cos ((n : ℝ) * x)) *
        (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)))
      atTop
      (𝓝 (∫ t in Set.Ioi (0 : ℝ),
        poissonCosKernel x t * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_
      hbound_int ?_
    · refine Eventually.of_forall fun N ↦ ?_
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine (Continuous.continuousOn (by fun_prop)).mul ?_
      refine (ContinuousOn.rpow_const continuousOn_id
        fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne').mul ?_
      exact (Real.contDiff_mittagLeffler hα0 α).continuous.comp_continuousOn
        (continuousOn_const.mul
          (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne'))
    · refine Eventually.of_forall fun N ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := mem_Ioi.mp ht
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
      exact mul_le_mul_of_nonneg_right
        (abs_sum_exp_neg_mul_cos_le_inv_exp_sub_one x ht0 N) (by positivity)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (tendsto_sum_exp_neg_mul_cos x (mem_Ioi.mp ht)).mul_const _
  have hrhs := (tendsto_const_nhds.add (tendsto_const_nhds.mul hdct)).congr fun N ↦
    (partial_sum_eq_laplace_integral hc0 hα0 hlap_int hlap_val x N).symm
  exact tendsto_nhds_unique (hasSum_and_tendsto_greenPeriodic_of_one_lt hc0 hα1 x).1 hrhs

/-- **Statement discrepancy (Eq. 3.1) disproof for Proposition 3.2 (`GreenFunction.tex` L434–443)**:
the printed prefactor $\frac{1}{\pi c}$ before the integral also fails for $\alpha > 2$ and
$c \in (0, c_\alpha)$, witnessed at $(\alpha = 4, c = 2 \in (0, c_4 = 4), x = 0)$. -/
theorem not_prop_3_2_as_printed :
    ¬ (∀ α > 2, ∀ c ∈ Set.Ioo 0 (criticalSpeed α), ∀ x ∈ Set.Icc (-Real.pi) Real.pi,
      greenPeriodic c α x =
        1 / (2 * Real.pi * c) +
          (1 / (Real.pi * c)) *
            ∫ t in Set.Ioi (0 : ℝ),
              poissonCosKernel x t * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α))) := by
  intro hall
  have hc_mem : (2 : ℝ) ∈ Set.Ioo 0 (criticalSpeed 4) := by
    rw [criticalSpeed_four]; norm_num
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  have hprinted := hall 4 (by norm_num) 2 hc_mem 0 h0_mem
  have htrue := ((prop_3_2_repaired (α := 4) (by norm_num)).2 2 hc_mem 0).2
  set I := ∫ t in Set.Ioi (0 : ℝ),
    poissonCosKernel 0 t * (t ^ ((4 : ℝ) - 1) * Real.mittagLeffler 4 4 (-2 * t ^ (4 : ℝ)))
  have hI_zero : I = 0 := by
    have hdiff : (1 / Real.pi - 1 / (Real.pi * 2)) * I = 0 := by linarith [hprinted, htrue]
    have hcoef : 1 / Real.pi - 1 / (Real.pi * 2) ≠ 0 := by
      have : 1 / Real.pi - 1 / (Real.pi * 2) = 1 / (2 * Real.pi) := by
        field_simp [Real.pi_ne_zero]; ring
      rw [this]; positivity
    exact (mul_eq_zero.mp hdiff).resolve_left hcoef
  rw [hI_zero, mul_zero, add_zero] at htrue
  -- Yet from the Fourier series at x = 0, greenPeriodic 2 4 0 > 1 / (4 π)
  have hser := (hasSum_and_tendsto_greenPeriodic_of_one_lt
    (c := 2) (α := 4) two_pos (by norm_num) 0).2.2
  have hsum_pos : 0 < ∑' n : ℕ,
      Real.cos (((n + 1 : ℕ) : ℝ) * 0) / (2 + ((n + 1 : ℕ) : ℝ) ^ (4 : ℝ)) := by
    have hsumm : Summable fun n : ℕ ↦
        Real.cos (((n + 1 : ℕ) : ℝ) * 0) / (2 + ((n + 1 : ℕ) : ℝ) ^ (4 : ℝ)) := by
      refine (summable_inv_add_rpow_succ (c := 2) (α := 4) two_pos (by norm_num)).congr fun n ↦ ?_
      rw [mul_zero, Real.cos_zero]
    have hle := hsumm.sum_le_tsum ({0} : Finset ℕ) fun n _ ↦ by
      rw [mul_zero, Real.cos_zero]; positivity
    simp only [Finset.sum_singleton, Nat.zero_add, Nat.cast_one, Real.one_rpow] at hle
    rw [one_mul, Real.cos_zero] at hle
    linarith
  have hgt : 1 / (2 * Real.pi * 2) < greenPeriodic 2 4 0 := by
    rw [hser]
    have h1 : (1 / (2 * Real.pi)) * (1 / 2) = 1 / (2 * Real.pi * 2) := by
      field_simp [Real.pi_ne_zero]
    have h2 : 0 < (1 / (2 * Real.pi)) *
        (2 * ∑' n : ℕ, Real.cos (((n + 1 : ℕ) : ℝ) * 0) / (2 + ((n + 1 : ℕ) : ℝ) ^ (4 : ℝ))) := by
      positivity
    linarith
  linarith

/-- **Remark 3.1 (`GreenFunction.tex` L457–460)**: for $\alpha > 2$ and supercritical speeds
$c \ge c_\alpha$, although the Mittag-Leffler integral loses absolute convergence, the Fourier
series representation defines a continuous, uniformly bounded function
$G_{\mathbb{T}}(c, \alpha, x)$ on all of $\mathbb{R}$. -/
theorem rem_3_1_supercritical_bounded {α c : ℝ} (hα2 : 2 < α) (hc : criticalSpeed α ≤ c) :
    Continuous (greenPeriodic c α) ∧ ∃ M > 0, ∀ x : ℝ, |greenPeriodic c α x| ≤ M := by
  have hc0 : 0 < c := (zero_lt_one.trans (criticalSpeed_gt_one hα2)).trans_le hc
  have hα1 : 1 < α := by linarith
  have hcont := continuous_greenPeriodic_of_one_lt hc0 hα1
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := -Real.pi) (b := Real.pi) |>.image
    (continuous_abs.comp hcont)).bddAbove
  refine ⟨hcont, max 1 M₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x ↦ ?_⟩
  let k : ℤ := ⌊(x + Real.pi) / (2 * Real.pi)⌋
  let r : ℝ := x - (k : ℝ) * (2 * Real.pi)
  have hr_mem : r ∈ Set.Icc (-Real.pi) Real.pi := by
    have hlo := Int.floor_le ((x + Real.pi) / (2 * Real.pi))
    have hhi := Int.lt_floor_add_one ((x + Real.pi) / (2 * Real.pi))
    rw [le_div_iff₀ Real.two_pi_pos] at hlo
    rw [div_lt_iff₀ Real.two_pi_pos] at hhi
    dsimp only [r, k] at *
    exact ⟨by linarith, by linarith⟩
  have hper_eq : greenPeriodic c α x = greenPeriodic c α r := by
    have hx_eq : x = r + (k : ℝ) * (2 * Real.pi) := by dsimp only [r]; ring
    rw [hx_eq]
    exact (greenPeriodic_periodic c α).int_mul k r
  rw [hper_eq]
  exact le_trans (hM₀ ⟨r, hr_mem, rfl⟩) (le_max_right _ _)

private lemma mittagLefflerOne_neg_rpow_lower_bound_cos {α : ℝ} (hα2 : 2 < α) :
    ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ y : ℝ, Y₀ ≤ y →
      1 / 2 ≤ Real.cos (y * Real.sin (Real.pi / α)) →
        (1 / (2 * α)) * Real.exp (y * Real.cos (Real.pi / α)) ≤
          Real.mittagLefflerOne α (-(y ^ α)) ∧
        (Real.cos (y * Real.sin (Real.pi / α)) = 1 →
          (1 / α) * Real.exp (y * Real.cos (Real.pi / α)) ≤
            Real.mittagLefflerOne α (-(y ^ α))) := by
  have hα0 : 0 < α := by linarith
  set θ : ℝ := Real.pi / α
  have hθ_pos : 0 < θ := div_pos Real.pi_pos hα0
  have hθ_lt : θ < Real.pi / 2 := by
    rw [show θ = Real.pi / α from rfl, div_lt_div_iff₀ hα0 two_pos]; nlinarith [Real.pi_pos]
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩
  set N : ℕ := Nat.floor ((α + 2) / 4)
  have hN1 : 1 ≤ N := Nat.le_floor (by linarith : ((1 : ℕ) : ℝ) ≤ (α + 2) / 4)
  have hN_le : (N : ℝ) ≤ (α + 2) / 4 := Nat.floor_le (by linarith)
  set S : Finset ℤ := Finset.Icc (1 - (N : ℤ)) (N : ℤ)
  set Srem : Finset ℤ := (S.erase 1).erase 0
  let φ : ℤ → ℝ := fun n ↦ (2 * (n : ℝ) - 1) * θ
  let ζ : ℤ → ℂ := fun n ↦ Complex.exp (Complex.I * Real.pi * (2 * (n : ℂ) - 1) / (α : ℂ))
  have hζ_eq : ∀ n : ℤ,
      ζ n = ((Real.cos (φ n) : ℝ) : ℂ) + ((Real.sin (φ n) : ℝ) : ℂ) * Complex.I := fun n ↦ by
    have harg : Complex.I * Real.pi * (2 * (n : ℂ) - 1) / (α : ℂ) =
        ((φ n : ℝ) : ℂ) * Complex.I := by simp only [φ, θ]; push_cast; ring
    dsimp only [ζ]; rw [harg, Complex.exp_ofReal_mul_I]
  have hmul_re : ∀ n : ℤ, ∀ y : ℝ, (ζ n * (y : ℂ)).re = y * Real.cos (φ n) := fun n y ↦ by
    rw [hζ_eq n]; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  have hmul_im : ∀ n : ℤ, ∀ y : ℝ, (ζ n * (y : ℂ)).im = y * Real.sin (φ n) := fun n y ↦ by
    rw [hζ_eq n]; simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  have hexp_norm : ∀ n : ℤ, ∀ y : ℝ,
      ‖Complex.exp (ζ n * (y : ℂ))‖ = Real.exp (y * Real.cos (φ n)) := fun n y ↦ by
    rw [Complex.norm_exp, hmul_re]
  have hexp_re : ∀ n : ℤ, ∀ y : ℝ, (Complex.exp (ζ n * (y : ℂ))).re =
      Real.exp (y * Real.cos (φ n)) * Real.cos (y * Real.sin (φ n)) := fun n y ↦ by
    rw [Complex.exp_re, hmul_re, hmul_im]
  have h1_mem : (1 : ℤ) ∈ S := by simp only [S, Finset.mem_Icc]; omega
  have h0_mem : (0 : ℤ) ∈ S.erase 1 :=
    Finset.mem_erase.mpr ⟨by omega, by simp only [S, Finset.mem_Icc]; omega⟩
  have hsum_split : ∀ y : ℝ,
      (∑ n ∈ S, Complex.exp (ζ n * (y : ℂ))).re =
        2 * Real.exp (y * Real.cos θ) * Real.cos (y * Real.sin θ) +
          (∑ n ∈ Srem, Complex.exp (ζ n * (y : ℂ))).re := fun y ↦ by
    have hsplit1 := Finset.add_sum_erase S (fun n ↦ Complex.exp (ζ n * (y : ℂ))) h1_mem
    have hsplit0 := Finset.add_sum_erase (S.erase 1)
      (fun n ↦ Complex.exp (ζ n * (y : ℂ))) h0_mem
    rw [← hsplit1, ← hsplit0]; simp only [Complex.add_re]
    have h1_re : (Complex.exp (ζ 1 * (y : ℂ))).re =
        Real.exp (y * Real.cos θ) * Real.cos (y * Real.sin θ) := by
      rw [hexp_re]; simp only [φ, Int.cast_one, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, one_mul]
    have h0_re : (Complex.exp (ζ 0 * (y : ℂ))).re =
        Real.exp (y * Real.cos θ) * Real.cos (y * Real.sin θ) := by
      rw [hexp_re]; have hφ0 : φ 0 = -θ := by simp [φ]
      rw [hφ0, Real.cos_neg, Real.sin_neg, mul_neg, Real.cos_neg]
    rw [h1_re, h0_re]; ring
  have hev_rem : ∀ᶠ y : ℝ in atTop,
      (1 / α) * ‖∑ n ∈ Srem, Complex.exp (ζ n * (y : ℂ))‖ ≤
        (1 / (4 * α)) * Real.exp (y * Real.cos θ) := by
    by_cases hne : Srem.Nonempty
    · obtain ⟨n₀, hn₀⟩ := hne
      have hN2 : 2 ≤ N := by
        simp only [Srem, S, Finset.mem_erase, Finset.mem_Icc] at hn₀; omega
      have hα6 : 6 ≤ α := by
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
        linarith
      have h3θ_le : 3 * θ ≤ Real.pi / 2 := by
        rw [show θ = Real.pi / α from rfl, mul_div_assoc', div_le_div_iff₀ hα0 two_pos]
        nlinarith [Real.pi_pos]
      have hcos_3θ_lt : Real.cos (3 * θ) < Real.cos θ :=
        Real.strictAntiOn_cos ⟨hθ_pos.le, by linarith⟩ ⟨by positivity, by linarith⟩ (by linarith)
      have hcos_rem_le : ∀ n ∈ Srem, Real.cos (φ n) ≤ Real.cos (3 * θ) := fun n hn ↦ by
        simp only [Srem, S, Finset.mem_erase, Finset.mem_Icc] at hn
        have h_abs : 3 ≤ |2 * (n : ℝ) - 1| ∧ |2 * (n : ℝ) - 1| ≤ α / 2 := by
          rcases le_or_gt n 0 with hn_le | hn_gt
          · have h1 : -(N : ℝ) + 1 ≤ (n : ℝ) := by
              exact_mod_cast (by omega : -(N : ℤ) + 1 ≤ n)
            have h2 : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
            rw [abs_of_nonpos (by linarith)]; constructor <;> linarith
          · have h1 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
            have h2 : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn.2.2.2
            rw [abs_of_nonneg (by linarith)]; constructor <;> linarith
        have habs_eq : |φ n| = |2 * (n : ℝ) - 1| * θ := by
          dsimp only [φ]; rw [abs_mul, abs_of_pos hθ_pos]
        have hφ_hi : |φ n| ≤ Real.pi / 2 := by
          calc |φ n| = |2 * (n : ℝ) - 1| * θ := habs_eq
            _ ≤ (α / 2) * θ := mul_le_mul_of_nonneg_right h_abs.2 hθ_pos.le
            _ = Real.pi / 2 := by dsimp only [θ]; field_simp [hα0.ne']
        rw [← Real.cos_abs (φ n)]
        exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith⟩
          ⟨by positivity, by linarith⟩ (by rw [habs_eq]; nlinarith)
      have htend_zero : Tendsto
          (fun y : ℝ ↦ (Srem.card : ℝ) * Real.exp (y * (Real.cos (3 * θ) - Real.cos θ)))
          atTop (𝓝 0) := by
        have h0 := (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr hcos_3θ_lt))).const_mul (Srem.card : ℝ)
        rw [mul_zero] at h0
        exact h0.congr fun y ↦ by dsimp; rw [mul_comm (Real.cos (3 * θ) - Real.cos θ) y]
      have hev_quarter := htend_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
      filter_upwards [hev_quarter, eventually_ge_atTop (0 : ℝ)] with y hy_q hy0
      have hsum_norm : ‖∑ n ∈ Srem, Complex.exp (ζ n * (y : ℂ))‖ ≤
          (Srem.card : ℝ) * Real.exp (y * Real.cos (3 * θ)) := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ n ∈ Srem, ‖Complex.exp (ζ n * (y : ℂ))‖
            ≤ ∑ _n ∈ Srem, Real.exp (y * Real.cos (3 * θ)) := Finset.sum_le_sum fun n hn ↦ by
              rw [hexp_norm]
              exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hcos_rem_le n hn) hy0)
          _ = (Srem.card : ℝ) * Real.exp (y * Real.cos (3 * θ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hexp_split : Real.exp (y * Real.cos (3 * θ)) =
          Real.exp (y * (Real.cos (3 * θ) - Real.cos θ)) * Real.exp (y * Real.cos θ) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (1 / α) * ‖∑ n ∈ Srem, Complex.exp (ζ n * (y : ℂ))‖
          ≤ (1 / α) * ((Srem.card : ℝ) * Real.exp (y * Real.cos (3 * θ))) :=
            mul_le_mul_of_nonneg_left hsum_norm (by positivity)
        _ = (1 / α) * ((Srem.card : ℝ) * Real.exp (y * (Real.cos (3 * θ) - Real.cos θ))) *
              Real.exp (y * Real.cos θ) := by rw [hexp_split]; ring
        _ ≤ (1 / α) * (1 / 4) * Real.exp (y * Real.cos θ) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hy_q (by positivity)) (Real.exp_pos _).le
        _ = (1 / (4 * α)) * Real.exp (y * Real.cos θ) := by ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact Eventually.of_forall fun y ↦ by
        simp only [hne, Finset.sum_empty, norm_zero, mul_zero]; positivity
  obtain ⟨C₀, hC₀⟩ := Asymptotics.isBigO_iff.mp (lem_2_3_asymptotics_ge_two hα2.le)
  set C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hev_err_exp : ∀ᶠ y in atTop, C ≤ (1 / (4 * α)) * Real.exp (y * Real.cos θ) :=
    ((Real.tendsto_exp_atTop.comp ((tendsto_id.const_mul_atTop hcos_pos).congr fun y ↦ by
      dsimp; rw [mul_comm])).const_mul_atTop (by positivity)).eventually_ge_atTop C
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (1 : ℝ)).and (hC₀.and (hev_rem.and hev_err_exp)))
  refine ⟨max 1 Y₀, le_max_left _ _, fun y hy hcos_ge ↦ ?_⟩
  obtain ⟨hy1, hbig, hrem_bd, hC_bd⟩ := hY₀ y ((le_max_right 1 Y₀).trans hy)
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  have hrpow_le_one : ‖|y| ^ (-α)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _),
      abs_of_pos hy_pos, Real.rpow_neg hy_pos.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hy1 hα0.le)
  have hre_err : |Real.mittagLefflerOne α (-(y ^ α)) -
      (1 / α) * (∑ n ∈ S, Complex.exp (ζ n * (y : ℂ))).re| ≤ C := by
    have h1 : ((Real.mittagLefflerOne α (-(y ^ α)) : ℂ) -
        (1 / (α : ℂ)) * ∑ n ∈ S, Complex.exp (ζ n * (y : ℂ))).re =
        Real.mittagLefflerOne α (-(y ^ α)) -
          (1 / α) * (∑ n ∈ S, Complex.exp (ζ n * (y : ℂ))).re := by
      have hdiv : (1 : ℂ) / (α : ℂ) = ((1 / α : ℝ) : ℂ) := by push_cast; rfl
      rw [hdiv, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul]
    rw [← h1]
    refine (Complex.abs_re_le_norm _).trans (hbig.trans ?_)
    calc C₀ * ‖|y| ^ (-α)‖ ≤ C * ‖|y| ^ (-α)‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left hrpow_le_one hC_pos.le
      _ = C := mul_one C
  have hrem_re_le : |(1 / α) * (∑ n ∈ Srem, Complex.exp (ζ n * (y : ℂ))).re| ≤
      (1 / (4 * α)) * Real.exp (y * Real.cos θ) := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hα0)]
    exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)).trans hrem_bd
  have hlower_comb : (2 / α) * Real.exp (y * Real.cos θ) * Real.cos (y * Real.sin θ) -
      (1 / (2 * α)) * Real.exp (y * Real.cos θ) ≤ Real.mittagLefflerOne α (-(y ^ α)) := by
    have hre1 : (1 / α) * (∑ n ∈ S, Complex.exp (ζ n * (y : ℂ))).re =
        (2 / α) * Real.exp (y * Real.cos θ) * Real.cos (y * Real.sin θ) +
          (1 / α) * (∑ n ∈ Srem, Complex.exp (ζ n * (y : ℂ))).re := by
      rw [hsum_split y]; ring
    have h1 := (abs_le.mp hre_err).1
    have h2 := (abs_le.mp hrem_re_le).1
    have hhalf : (1 / (4 * α)) * Real.exp (y * Real.cos θ) +
        (1 / (4 * α)) * Real.exp (y * Real.cos θ) =
        (1 / (2 * α)) * Real.exp (y * Real.cos θ) := by ring
    linarith
  refine ⟨?_, fun hcos1 ↦ ?_⟩
  · have hmain : (1 / α) * Real.exp (y * Real.cos θ) ≤
        (2 / α) * Real.exp (y * Real.cos θ) * Real.cos (y * Real.sin θ) := by
      calc (1 / α) * Real.exp (y * Real.cos θ) = (1 / α) * Real.exp (y * Real.cos θ) * 1 := by ring
        _ ≤ (1 / α) * Real.exp (y * Real.cos θ) * (2 * Real.cos (y * Real.sin θ)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (2 / α) * Real.exp (y * Real.cos θ) * Real.cos (y * Real.sin θ) := by ring
    have hsub : (1 / α) * Real.exp (y * Real.cos θ) - (1 / (2 * α)) * Real.exp (y * Real.cos θ) =
        (1 / (2 * α)) * Real.exp (y * Real.cos θ) := by ring
    linarith
  · rw [hcos1, mul_one] at hlower_comb
    have hsub : (2 / α) * Real.exp (y * Real.cos θ) - (1 / (2 * α)) * Real.exp (y * Real.cos θ) =
        (1 / α) * Real.exp (y * Real.cos θ) + (1 / (2 * α)) * Real.exp (y * Real.cos θ) := by ring
    have hnn : 0 ≤ (1 / (2 * α)) * Real.exp (y * Real.cos θ) := by positivity
    linarith

private lemma abs_poissonCosKernel_ge_of_cos_ne_zero {x : ℝ} (hcos : Real.cos x ≠ 0) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t →
      (|Real.cos x| / 8) * Real.exp (-t) ≤ |poissonCosKernel x t| := by
  have hcos_pos : 0 < |Real.cos x| := abs_pos.mpr hcos
  refine ⟨max 1 (Real.log (4 / |Real.cos x|)), le_max_left _ _, fun t ht ↦ ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans ht)
  have hexp_ge : 4 / |Real.cos x| ≤ Real.exp t := by
    rw [← Real.exp_log (div_pos (by norm_num) hcos_pos)]
    exact Real.exp_le_exp.mpr ((le_max_right _ _).trans ht)
  have hexp_mul_ge : 4 ≤ Real.exp t * |Real.cos x| := (div_le_iff₀ hcos_pos).mp hexp_ge
  have hnum_ge : (1 / 2) * Real.exp t * |Real.cos x| ≤ |Real.exp t * Real.cos x - 1| := by
    have h := abs_add_le (Real.exp t * Real.cos x - 1) 1
    simp only [sub_add_cancel, abs_one, abs_mul, abs_of_pos (Real.exp_pos t)] at h
    linarith
  have hden_pos : 0 < 1 - 2 * Real.exp t * Real.cos x + Real.exp (2 * t) :=
    poissonDenom_pos x ht0
  have hden_le : 1 - 2 * Real.exp t * Real.cos x + Real.exp (2 * t) ≤ 4 * Real.exp (2 * t) := by
    have h1 : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
    have h2 : Real.exp t ≤ Real.exp (2 * t) := Real.exp_le_exp.mpr (by linarith)
    have h3 : -2 * Real.exp t * Real.cos x ≤ 2 * Real.exp t := by
      nlinarith [Real.exp_pos t, Real.neg_one_le_cos x]
    linarith
  rw [poissonCosKernel_def, abs_div, abs_of_pos hden_pos]
  calc (|Real.cos x| / 8) * Real.exp (-t)
      = ((1 / 2) * Real.exp t * |Real.cos x|) / (4 * Real.exp (2 * t)) := by
        rw [exp_two_mul_eq_sq, Real.exp_neg]; field_simp [(Real.exp_pos t).ne']; ring
    _ ≤ |Real.exp t * Real.cos x - 1| / (4 * Real.exp (2 * t)) :=
        div_le_div_of_nonneg_right hnum_ge (by positivity)
    _ ≤ |Real.exp t * Real.cos x - 1| / (1 - 2 * Real.exp t * Real.cos x + Real.exp (2 * t)) :=
        div_le_div_of_nonneg_left (abs_nonneg _) hden_pos hden_le

private lemma abs_mittagLefflerOne_sub_one_le_exp_mul_integral {α c : ℝ} (hα2 : 2 < α)
    (hc : 0 < c)
    (hint : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * |t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)|)
      (Set.Ioi 0))
    {T : ℝ} (hT : 0 ≤ T) :
    |Real.mittagLefflerOne α (-c * T ^ α) - 1| ≤
      c * Real.exp T *
        ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-t) * |t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)| := by
  have hα0 : 0 < α := by linarith
  have hα1_nn : 0 ≤ α - 1 := by linarith
  let F : ℝ → ℝ := fun t ↦ Real.mittagLefflerOne α (-c * t ^ α)
  let F' : ℝ → ℝ := fun t ↦ -c * t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)
  have hF_cont : Continuous F := (Real.contDiff_mittagLefflerOne hα0).continuous.comp
    (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hα0.le))
  have hF'_cont : Continuous F' :=
    (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hα1_nn)).mul
      ((Real.contDiff_mittagLeffler hα0 α).continuous.comp
        (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hα0.le)))
  have hF0 : F 0 = 1 := by
    dsimp only [F]; rw [Real.zero_rpow hα0.ne', mul_zero, Real.mittagLefflerOne_zero]
  have hftc : (∫ t in (0 : ℝ)..T, F' t) = F T - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hF_cont.continuousOn
      (fun t ht ↦ Real.hasDerivAt_mittagLefflerOne_mul_rpow hα0 (-c) ht.1)
      (hF'_cont.intervalIntegrable 0 T)
  rw [hF0] at hftc
  let h : ℝ → ℝ := fun t ↦ Real.exp (-t) * |t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)|
  have hh_cont : Continuous h := (Real.continuous_exp.comp continuous_neg).mul
    (continuous_abs.comp ((continuous_id.rpow_const fun _ ↦ Or.inr hα1_nn).mul
      ((Real.contDiff_mittagLeffler hα0 α).continuous.comp
        (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hα0.le)))))
  have hbound_Icc : ∀ t ∈ Set.Icc (0 : ℝ) T, |F' t| ≤ c * Real.exp T * h t := fun t ht ↦ by
    have hexp_ge : 1 ≤ Real.exp T * Real.exp (-t) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [ht.2])
    have hrew : |F' t| = c * |t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)| := by
      dsimp only [F']
      rw [show -c * t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α) =
          (-c) * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)) by ring,
        abs_mul, abs_neg, abs_of_pos hc]
    calc |F' t| = c * |t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)| := hrew
      _ ≤ c * ((Real.exp T * Real.exp (-t)) *
            |t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)|) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (abs_nonneg _) hexp_ge) hc.le
      _ = c * Real.exp T * h t := by dsimp only [h]; ring
  calc |Real.mittagLefflerOne α (-c * T ^ α) - 1|
      = |∫ t in (0 : ℝ)..T, F' t| := by rw [← hftc]
    _ ≤ ∫ t in (0 : ℝ)..T, |F' t| := intervalIntegral.abs_integral_le_integral_abs hT
    _ ≤ ∫ t in (0 : ℝ)..T, c * Real.exp T * h t := intervalIntegral.integral_mono_on hT
        ((continuous_abs.comp hF'_cont).intervalIntegrable 0 T)
        ((hh_cont.const_mul _).intervalIntegrable 0 T) hbound_Icc
    _ = c * Real.exp T * ∫ t in (0 : ℝ)..T, h t := intervalIntegral.integral_const_mul _ _
    _ ≤ c * Real.exp T * ∫ t in Set.Ioi (0 : ℝ), h t := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [intervalIntegral.integral_of_le hT]
        exact setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ by positivity)
          (Eventually.of_forall fun _ ht ↦ ht.1)

/-- **Remark 3.1 (`GreenFunction.tex:457–460`) and Section 5 (`GreenFunction.tex:650–652`)**:
for every $\alpha > 2$ and every supercritical speed $c > c_\alpha = (\cos(\pi /
\alpha))^{-\alpha}$, both the Eq. (3.1) Poisson–Mittag-Leffler integrand (for every $x$ with
$\cos x \neq 0$, in particular $x = \pi$ and $x = 0$) and the Eq. (5.2) integrand
$\frac{\mathrm{e}^t}{(1 + \mathrm{e}^t)^2} E_\alpha(-c t^\alpha)$ fail to be integrable on
$(0, \infty)$. -/
theorem rem_3_1_not_integrable_supercritical {α c : ℝ} (hα2 : 2 < α) (hc : criticalSpeed α < c) :
    (∀ x : ℝ, Real.cos x ≠ 0 →
      ¬ IntegrableOn
        (fun t : ℝ ↦ poissonCosKernel x t * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)))
        (Set.Ioi 0)) ∧
    ¬ IntegrableOn
      (fun t : ℝ ↦ Real.exp t / (1 + Real.exp t) ^ 2 * Real.mittagLefflerOne α (-c * t ^ α))
      (Set.Ioi 0) := by
  have hα0 : 0 < α := by linarith
  have hc0 : 0 < c := (zero_lt_one.trans (criticalSpeed_gt_one hα2)).trans hc
  set θ : ℝ := Real.pi / α
  have hθ_pos : 0 < θ := div_pos Real.pi_pos hα0
  have hθ_lt : θ < Real.pi / 2 := by
    rw [show θ = Real.pi / α from rfl, div_lt_div_iff₀ hα0 two_pos]; nlinarith [Real.pi_pos]
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  set γ : ℝ := c ^ (1 / α)
  have hγ_pos : 0 < γ := Real.rpow_pos_of_pos hc0 _
  set ω : ℝ := γ * Real.sin θ
  set σ : ℝ := γ * Real.cos θ
  have hω_pos : 0 < ω := mul_pos hγ_pos hsin_pos
  have hσ_gt1 : 1 < σ := by
    have h1 : (criticalSpeed α) ^ (1 / α) < γ :=
      Real.rpow_lt_rpow (zero_lt_one.trans (criticalSpeed_gt_one hα2)).le hc (one_div_pos.mpr hα0)
    have h2 : (criticalSpeed α) ^ (1 / α) = (Real.cos θ)⁻¹ := by
      rw [criticalSpeed_def, ← Real.rpow_mul hcos_pos.le,
        show -α * (1 / α) = -1 by field_simp [hα0.ne'], Real.rpow_neg_one]
    rw [h2] at h1
    calc (1 : ℝ) = (Real.cos θ)⁻¹ * Real.cos θ := (inv_mul_cancel₀ hcos_pos.ne').symm
      _ < γ * Real.cos θ := mul_lt_mul_of_pos_right h1 hcos_pos
  have hσ1_pos : 0 < σ - 1 := sub_pos.mpr hσ_gt1
  have hγ_rpow : ∀ t : ℝ, 0 ≤ t → c * t ^ α = (γ * t) ^ α := fun t ht ↦ by
    rw [Real.mul_rpow hγ_pos.le ht, ← Real.rpow_mul hc0.le, one_div_mul_cancel hα0.ne',
      Real.rpow_one]
  obtain ⟨Y₀, hY₀_ge1, hml_lb⟩ := mittagLefflerOne_neg_rpow_lower_bound_cos hα2
  let Tseq : ℕ → ℝ := fun k ↦ 2 * Real.pi * (k : ℝ) / ω
  have hTseq_nn : ∀ k : ℕ, 0 ≤ Tseq k := fun k ↦ by dsimp only [Tseq]; positivity
  have hTseq_tend : Tendsto Tseq atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < 2 * Real.pi)).atTop_div_const
      hω_pos
  refine ⟨fun x hcosx hf_int ↦ ?_, fun hg_int ↦ ?_⟩
  · obtain ⟨T₀, hT₀_ge1, hk_lb⟩ := abs_poissonCosKernel_ge_of_cos_ne_zero hcosx
    let h : ℝ → ℝ := fun t ↦ Real.exp (-t) * |t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)|
    have hh_cont : Continuous h := (Real.continuous_exp.comp continuous_neg).mul
      (continuous_abs.comp ((continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).mul
        ((Real.contDiff_mittagLeffler hα0 α).continuous.comp
          (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hα0.le)))))
    have hh_int_tail : IntegrableOn h (Set.Ioi T₀) := by
      have hdom : IntegrableOn
          (fun t : ℝ ↦ (8 / |Real.cos x|) *
            ‖poissonCosKernel x t * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α))‖)
          (Set.Ioi T₀) :=
        ((hf_int.mono_set (Set.Ioi_subset_Ioi (by linarith : 0 ≤ T₀))).norm).const_mul _
      refine hdom.mono' (hh_cont.continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hpos : 0 < |Real.cos x| := abs_pos.mpr hcosx
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs, abs_mul]
      calc h t = (8 / |Real.cos x|) * ((|Real.cos x| / 8) * Real.exp (-t)) *
              |t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)| := by
            dsimp only [h]; field_simp [hpos.ne']
        _ ≤ (8 / |Real.cos x|) * |poissonCosKernel x t| *
              |t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hk_lb t (mem_Ioi.mp ht).le) (by positivity))
              (abs_nonneg _)
        _ = _ := by ring
    have hh_int : IntegrableOn h (Set.Ioi 0) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi (by linarith : 0 ≤ T₀)]
      exact ((hh_cont.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self).union
        hh_int_tail
    set K : ℝ := c * ∫ t in Set.Ioi (0 : ℝ), h t
    have htend_exp : Tendsto (fun k : ℕ ↦ (1 / α) * Real.exp ((σ - 1) * Tseq k))
        atTop atTop :=
      (Real.tendsto_exp_atTop.comp
        ((hTseq_tend.const_mul_atTop hσ1_pos).congr fun _ ↦ by dsimp)).const_mul_atTop
        (by positivity)
    obtain ⟨k, hk_Y₀, hk_gt⟩ := (((hTseq_tend.const_mul_atTop hγ_pos).eventually_ge_atTop Y₀).and
      (htend_exp.eventually_gt_atTop (1 + K))).exists
    have hk_cos1 : Real.cos (γ * Tseq k * Real.sin θ) = 1 := by
      have harg : γ * Tseq k * Real.sin θ = (k : ℝ) * (2 * Real.pi) := by
        dsimp only [Tseq, ω]; field_simp [hγ_pos.ne', hsin_pos.ne']
      rw [harg, Real.cos_nat_mul_two_pi]
    have hlb := (hml_lb (γ * Tseq k) hk_Y₀ (by rw [hk_cos1]; norm_num)).2 hk_cos1
    rw [show γ * Tseq k * Real.cos θ = σ * Tseq k by dsimp only [σ]; ring,
      show -((γ * Tseq k) ^ α) = -c * Tseq k ^ α by rw [neg_mul, hγ_rpow (Tseq k) (hTseq_nn k)]]
      at hlb
    have hftc := abs_mittagLefflerOne_sub_one_le_exp_mul_integral hα2 hc0 hh_int (hTseq_nn k)
    have hub : Real.mittagLefflerOne α (-c * Tseq k ^ α) ≤ (1 + K) * Real.exp (Tseq k) := by
      have hexp1 : 1 ≤ Real.exp (Tseq k) := Real.one_le_exp (hTseq_nn k)
      nlinarith [(abs_le.mp hftc).2]
    have hcontra : (1 + K) * Real.exp (Tseq k) < (1 / α) * Real.exp (σ * Tseq k) := by
      calc (1 + K) * Real.exp (Tseq k)
          < ((1 / α) * Real.exp ((σ - 1) * Tseq k)) * Real.exp (Tseq k) :=
            mul_lt_mul_of_pos_right hk_gt (Real.exp_pos _)
        _ = (1 / α) * Real.exp (σ * Tseq k) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    linarith
  · let g : ℝ → ℝ :=
    fun t ↦ Real.exp t / (1 + Real.exp t) ^ 2 * Real.mittagLefflerOne α (-c * t ^ α)
    set M : ℝ := ∫ t in Set.Ioi (0 : ℝ), |g t|
    set δ : ℝ := Real.pi / (4 * ω)
    have hδ_pos : 0 < δ := by positivity
    have hTsub_tend : Tendsto (fun k : ℕ ↦ Tseq k - δ) atTop atTop :=
      hTseq_tend.atTop_add tendsto_const_nhds
    have htend_lb : Tendsto
        (fun k : ℕ ↦ (2 * δ) * (1 / (8 * α)) * Real.exp ((σ - 1) * (Tseq k - δ)))
        atTop atTop :=
      (Real.tendsto_exp_atTop.comp (hTsub_tend.const_mul_atTop hσ1_pos)).const_mul_atTop
        (by positivity)
    obtain ⟨k, hk1, hk_Y₀, hk_gt⟩ := ((hTsub_tend.eventually_ge_atTop 1).and
      (((hTsub_tend.const_mul_atTop hγ_pos).eventually_ge_atTop Y₀).and
        (htend_lb.eventually_gt_atTop M))).exists
    set a : ℝ := Tseq k - δ
    set b : ℝ := Tseq k + δ
    have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one hk1
    have hab : a ≤ b := by dsimp only [a, b]; linarith
    have hg_cont : ContinuousOn g (Set.Icc a b) := Continuous.continuousOn <|
      ((Real.continuous_exp.div ((continuous_const.add Real.continuous_exp).pow 2)
        fun _ ↦ by dsimp; positivity)).mul
        ((Real.contDiff_mittagLefflerOne hα0).continuous.comp
          (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hα0.le)))
    have hlow_on : ∀ t ∈ Set.Icc a b, (1 / (8 * α)) * Real.exp ((σ - 1) * a) ≤ |g t| := by
      intro t ht
      have ht0 : 0 ≤ t := (ha_pos.trans_le ht.1).le
      have hdiff_mem : ω * t - (k : ℝ) * (2 * Real.pi) ∈
          Set.Icc (-(Real.pi / 4)) (Real.pi / 4) := by
        have h1 : ω * a = (k : ℝ) * (2 * Real.pi) - Real.pi / 4 := by
          dsimp only [a, Tseq, δ]; field_simp [hω_pos.ne']
        have h2 : ω * b = (k : ℝ) * (2 * Real.pi) + Real.pi / 4 := by
          dsimp only [b, Tseq, δ]; field_simp [hω_pos.ne']
        have hlo := mul_le_mul_of_nonneg_left ht.1 hω_pos.le
        have hhi := mul_le_mul_of_nonneg_left ht.2 hω_pos.le
        exact ⟨by linarith, by linarith⟩
      have hcos_half : 1 / 2 ≤ Real.cos (γ * t * Real.sin θ) := by
        have harg2 : ω * t = (ω * t - (k : ℝ) * (2 * Real.pi)) + (k : ℝ) * (2 * Real.pi) := by ring
        rw [show γ * t * Real.sin θ = ω * t by dsimp only [ω]; ring, harg2,
          Real.cos_periodic.nat_mul k]
        have hcos_pi4 : Real.cos (Real.pi / 4) ≤ Real.cos (ω * t - (k : ℝ) * (2 * Real.pi)) := by
          rw [← Real.cos_abs (ω * t - (k : ℝ) * (2 * Real.pi))]
          exact Real.strictAntiOn_cos.antitoneOn
            ⟨abs_nonneg _, by linarith [abs_le.mpr hdiff_mem, Real.pi_pos]⟩
            ⟨by positivity, by linarith [Real.pi_pos]⟩ (abs_le.mpr hdiff_mem)
        have hsq : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
        linarith [Real.cos_pi_div_four]
      have hml_ge : (1 / (2 * α)) * Real.exp (σ * t) ≤ Real.mittagLefflerOne α (-c * t ^ α) := by
        have h0 := (hml_lb (γ * t) (hk_Y₀.trans (mul_le_mul_of_nonneg_left ht.1 hγ_pos.le))
          hcos_half).1
        rwa [show γ * t * Real.cos θ = σ * t by dsimp only [σ]; ring,
          show -((γ * t) ^ α) = -c * t ^ α by rw [neg_mul, hγ_rpow t ht0]] at h0
      have hden_le : (1 + Real.exp t) ^ 2 ≤ 4 * Real.exp (2 * t) := by
        have hexp1 : 1 ≤ Real.exp t := Real.one_le_exp ht0
        rw [exp_two_mul_eq_sq]; nlinarith
      have hfac_ge : (1 / 4) * Real.exp (-t) ≤ Real.exp t / (1 + Real.exp t) ^ 2 := by
        calc (1 / 4) * Real.exp (-t)
            = Real.exp t / (4 * Real.exp (2 * t)) := by
              rw [exp_two_mul_eq_sq, Real.exp_neg]; field_simp [(Real.exp_pos t).ne']
          _ ≤ Real.exp t / (1 + Real.exp t) ^ 2 :=
              div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hden_le
      have hprod_ge : (1 / (8 * α)) * Real.exp ((σ - 1) * a) ≤ g t := by
        calc (1 / (8 * α)) * Real.exp ((σ - 1) * a)
            ≤ (1 / (8 * α)) * Real.exp ((σ - 1) * t) :=
              mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.1 hσ1_pos.le)) (by positivity)
          _ = ((1 / 4) * Real.exp (-t)) * ((1 / (2 * α)) * Real.exp (σ * t)) := by
              rw [show (σ - 1) * t = -t + σ * t by ring, Real.exp_add]; ring
          _ ≤ (Real.exp t / (1 + Real.exp t) ^ 2) * Real.mittagLefflerOne α (-c * t ^ α) :=
              mul_le_mul hfac_ge hml_ge (by positivity) (by positivity)
      exact hprod_ge.trans (le_abs_self _)
    have hint_mono : (2 * δ) * ((1 / (8 * α)) * Real.exp ((σ - 1) * a)) ≤
        ∫ t in a..b, |g t| := by
      have hconst := intervalIntegral.integral_const (a := a) (b := b)
        ((1 / (8 * α)) * Real.exp ((σ - 1) * a))
      rw [smul_eq_mul, show b - a = 2 * δ by dsimp only [a, b]; ring] at hconst
      rw [← hconst]
      exact intervalIntegral.integral_mono_on hab
        (continuousOn_const.intervalIntegrable_of_Icc hab)
        ((continuous_abs.comp_continuousOn hg_cont).intervalIntegrable_of_Icc hab) hlow_on
    have hint_le_M : (∫ t in a..b, |g t|) ≤ M := by
      rw [intervalIntegral.integral_of_le hab]
      exact setIntegral_mono_set hg_int.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall fun t ht ↦ ha_pos.trans ht.1)
    linarith

end Papers.arxiv_2101_02269
