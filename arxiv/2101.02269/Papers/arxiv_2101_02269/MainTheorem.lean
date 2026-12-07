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

public import Papers.arxiv_2101_02269.AppendixB
public import Papers.arxiv_2101_02269.Section4Subcritical

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Section 4 (Part II) & Theorem 1: Variational Rearrangement and Main Positivity/Monotonicity

Formalizes the variational and rearrangement arguments of Section 4 (`GreenFunction.tex` L554–618)
and the paper's main theorem (**Theorem 1**, `\label{main}`, `GreenFunction.tex` L142–146) under
standard Lean axioms:

- **Variational framework on $H^{\alpha/2}_{\mathrm{per}}(\mathbb{T})$ (`greenEnergyFunctional`,
  `greenVariationalObjective`, `greenCircleSobolev`, `greenEnergyFunctional_equiv_norm_sq`,
  `variational_minimizer_greenCircleSobolev`)**: for every $c > 0$ and every $\alpha > 1$,
  $B_c(u) = \pi \sum_{n \in \mathbb{Z}} (c + |n|^\alpha) \|u_n\|^2$ is equivalent to the squared
  $H^{\alpha/2}_{\mathrm{per}}(\mathbb{T})$ norm, and `greenCircleSobolev` is the unique global
  minimizer of $B_c(u) - \mathrm{Re}(u(0))$ on `TauCeti.CircleSobolev (α / 2) ℂ`, with
  $G_{\mathbb{T}}(c, \alpha, \pi) < G_{\mathbb{T}}(c, \alpha, 0)$ and
  $\widetilde{G}_{\mathbb{T}}(c, \alpha, 0) = G_{\mathbb{T}}(c, \alpha, 0)$.
- **Remark 4.2 (`rem_4_2_dirac_delta_sobolev_duality`, `GreenFunction.tex` L578–586)**: the Dirac
  delta belongs to $H^{-\alpha/2}_{\mathrm{per}}(\mathbb{T})$ iff $\alpha > 1$ (and diverges for
  $\alpha \in (0, 1]$).
- **Definition 4.1 (`def_4_1_properties`, `\label{def-sym}`, `GreenFunction.tex` L591–604)**:
  defining formula and properties (i)–(iii) of the periodic symmetric decreasing rearrangement
  `MeasureTheory.periodicSymmRearr`.
- **Lemma 4.1 (`lem_4_1_repaired`, `\label{Polya}`) and Statement discrepancy disproof
  (`not_lem_4_1_as_printed`)**: fractional Pólya–Szegő seminorm and energy inequality for
  $\alpha \in (1, 2]$, together with a rigorous disproof of the printed $\forall \alpha > 1$
  quantifier at $\alpha = 4, c = 81 / 4$ via `variational_minimizer_greenCircleSobolev` and
  `deriv_greenPeriodic_four_pos_counterexample`.
- **Proposition 4.3 (`prop_4_3`, `\label{prop-5}`, `GreenFunction.tex` L554–558)**: for every
  $c > 0$ and $\alpha \in (1, 2)$, $G_{\mathbb{T}}(c, \alpha, \cdot)$ coincides with its symmetric
  decreasing rearrangement, is antitone on $[0, \pi]$, and is differentiable on $(0, \pi)$ with
  $G_{\mathbb{T}}'(c, \alpha, x) \le 0$.
- **Theorem 1 (`thm_main`, `\label{main}`, `GreenFunction.tex` L142–146)**: for every $c > 0$ and
  every $\alpha \in (0, 2]$, $G_{\mathbb{T}}(c, \alpha, \cdot)$ is even, $2\pi$-periodic, strictly
  positive on $\mathbb{T}$ (continuous and everywhere positive for $\alpha \in (1, 2]$, blowing up
  to $+\infty$ at $0$ for $\alpha \in (0, 1]$), and monotonically decreasing on $(0, \pi]$ with
  $G_{\mathbb{T}}'(c, \alpha, x) \le 0$ on $(0, \pi)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_02269

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Real Topology

local instance instFactTwoPiPosMainTheorem : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

/-! ### Step 1 of Proposition 4.3: Variational Energy and Unique Minimizer for All $\alpha > 1$ -/

private lemma summable_norm_sq_coeff_of_pos {α : ℝ} (hα0 : 0 < α)
    (u : TauCeti.CircleSobolev (α / 2) ℂ) :
    Summable (fun n : ℤ ↦ ‖u.coeff n‖ ^ 2) ∧
    Summable (fun n : ℤ ↦ |(n : ℝ)| ^ α * ‖u.coeff n‖ ^ 2) := by
  have hw := (TauCeti.CircleSobolev.memℓp_weight_smul_iff u.coeff).mp u.memℓp_weight_smul_coeff
  have h1 : Summable fun n : ℤ ↦ ‖u.coeff n‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hw
    rw [mul_pow]
    have hw1 : (1 : ℝ) ^ 2 ≤ (TauCeti.CircleSobolev.weight (α / 2) n) ^ 2 :=
      pow_le_pow_left₀ zero_le_one
        (TauCeti.CircleSobolev.one_le_weight (by positivity) n) 2
    rw [one_pow] at hw1
    calc ‖u.coeff n‖ ^ 2 = 1 * ‖u.coeff n‖ ^ 2 := (one_mul _).symm
      _ ≤ (TauCeti.CircleSobolev.weight (α / 2) n) ^ 2 * ‖u.coeff n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hw1 (sq_nonneg _)
  have h2 : Summable fun n : ℤ ↦ |(n : ℝ)| ^ α * ‖u.coeff n‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hw
    rw [mul_pow, TauCeti.CircleSobolev.weight_def,
      ← Real.rpow_natCast ((1 + |(n : ℝ)|) ^ (α / 2)) 2,
      ← Real.rpow_mul (by positivity : 0 ≤ 1 + |(n : ℝ)|),
      show α / 2 * (2 : ℕ) = α by push_cast; ring]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (abs_nonneg _) (by linarith) hα0.le) (sq_nonneg _)
  exact ⟨h1, h2⟩

/-- Quadratic energy functional
$B_c(u) = \frac{1}{2} \int_{\mathbb{T}} (|D^{\alpha/2} u|^2 + c|u|^2)\,\mathrm{d}x
  = \pi \sum_{n \in \mathbb{Z}} (c + |n|^\alpha) \|u_n\|^2$
on `TauCeti.CircleSobolev (α / 2) ℂ` (`GreenFunction.tex` Eq. 4.9 `\label{bilinear}`). -/
def greenEnergyFunctional (c α : ℝ) (u : TauCeti.CircleSobolev (α / 2) ℂ) : ℝ :=
  Real.pi * ∑' n : ℤ, (c + |(n : ℝ)| ^ α) * ‖u.coeff n‖ ^ 2

/-- Unfolding formula for `greenEnergyFunctional`. -/
theorem greenEnergyFunctional_def (c α : ℝ) (u : TauCeti.CircleSobolev (α / 2) ℂ) :
    greenEnergyFunctional c α u =
      Real.pi * ∑' n : ℤ, (c + |(n : ℝ)| ^ α) * ‖u.coeff n‖ ^ 2 :=
  (rfl)

/-- **Equivalence of $B_c(u)$ with the squared $H^{\alpha/2}_{\mathrm{per}}(\mathbb{T})$ norm**
(`GreenFunction.tex` L574–577): for every $c > 0$, $\alpha > 0$, and
$u \in H^{\alpha/2}_{\mathrm{per}}(\mathbb{T})$,
$$\frac{1}{2} \min(1, c) \Bigl(2\pi \sum_{n \in \mathbb{Z}} (1 + |n|^\alpha) \|u_n\|^2\Bigr)
  \le B_c(u)
  \le \frac{1}{2} \max(1, c) \Bigl(2\pi \sum_{n \in \mathbb{Z}} (1 + |n|^\alpha) \|u_n\|^2\Bigr),$$
and $B_c(u)$ satisfies two-sided positive bounds against `‖u‖ ^ 2` on
`TauCeti.CircleSobolev (α / 2) ℂ`. -/
theorem greenEnergyFunctional_equiv_norm_sq {c α : ℝ} (hc : 0 < c) (hα0 : 0 < α)
    (u : TauCeti.CircleSobolev (α / 2) ℂ) :
    (1 / 2) * min 1 c * (2 * Real.pi * ∑' n : ℤ, (1 + |(n : ℝ)| ^ α) * ‖u.coeff n‖ ^ 2) ≤
      greenEnergyFunctional c α u ∧
    greenEnergyFunctional c α u ≤
      (1 / 2) * max 1 c * (2 * Real.pi * ∑' n : ℤ, (1 + |(n : ℝ)| ^ α) * ‖u.coeff n‖ ^ 2) ∧
    Real.pi * (2 : ℝ) ^ (-α) * min 1 c * ‖u‖ ^ 2 ≤ greenEnergyFunctional c α u ∧
    greenEnergyFunctional c α u ≤ 2 * Real.pi * max 1 c * ‖u‖ ^ 2 := by
  obtain ⟨hs0, hsα⟩ := summable_norm_sq_coeff_of_pos hα0 u
  have hsum_1α : Summable fun n : ℤ ↦ (1 + |(n : ℝ)| ^ α) * ‖u.coeff n‖ ^ 2 :=
    (hs0.add hsα).congr fun _ ↦ by ring
  have hsum_cα : Summable fun n : ℤ ↦ (c + |(n : ℝ)| ^ α) * ‖u.coeff n‖ ^ 2 :=
    ((hs0.mul_left c).add hsα).congr fun _ ↦ by ring
  have hsum_sob := (TauCeti.CircleSobolev.hasSum_norm_sq u).summable
  have hmin_pos : 0 < min 1 c := lt_min zero_lt_one hc
  have hmax_pos : 0 < max 1 c := lt_of_lt_of_le zero_lt_one (le_max_left 1 c)
  have hlo1 : (1 / 2) * min 1 c *
      (2 * Real.pi * ∑' n : ℤ, (1 + |(n : ℝ)| ^ α) * ‖u.coeff n‖ ^ 2) ≤
      greenEnergyFunctional c α u := by
    rw [greenEnergyFunctional_def,
      show (1 / 2) * min 1 c * (2 * Real.pi * ∑' n : ℤ, (1 + |(n : ℝ)| ^ α) * ‖u.coeff n‖ ^ 2) =
        Real.pi * ∑' n : ℤ, min 1 c * ((1 + |(n : ℝ)| ^ α) * ‖u.coeff n‖ ^ 2) by
          rw [tsum_mul_left]; ring]
    refine mul_le_mul_of_nonneg_left ((hsum_1α.mul_left (min 1 c)).tsum_le_tsum (fun n ↦ ?_)
      hsum_cα) Real.pi_pos.le
    have hm1 : min 1 c ≤ 1 := min_le_left 1 c
    have hmc : min 1 c ≤ c := min_le_right 1 c
    have hr_nn : 0 ≤ |(n : ℝ)| ^ α := Real.rpow_nonneg (abs_nonneg _) α
    have h1 : min 1 c * (1 + |(n : ℝ)| ^ α) ≤ c + |(n : ℝ)| ^ α := by nlinarith
    calc min 1 c * ((1 + |(n : ℝ)| ^ α) * ‖u.coeff n‖ ^ 2)
        = (min 1 c * (1 + |(n : ℝ)| ^ α)) * ‖u.coeff n‖ ^ 2 := by ring
      _ ≤ (c + |(n : ℝ)| ^ α) * ‖u.coeff n‖ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have hhi1 : greenEnergyFunctional c α u ≤
      (1 / 2) * max 1 c *
        (2 * Real.pi * ∑' n : ℤ, (1 + |(n : ℝ)| ^ α) * ‖u.coeff n‖ ^ 2) := by
    rw [greenEnergyFunctional_def,
      show (1 / 2) * max 1 c * (2 * Real.pi * ∑' n : ℤ, (1 + |(n : ℝ)| ^ α) * ‖u.coeff n‖ ^ 2) =
        Real.pi * ∑' n : ℤ, max 1 c * ((1 + |(n : ℝ)| ^ α) * ‖u.coeff n‖ ^ 2) by
          rw [tsum_mul_left]; ring]
    refine mul_le_mul_of_nonneg_left (hsum_cα.tsum_le_tsum (fun n ↦ ?_)
      (hsum_1α.mul_left (max 1 c))) Real.pi_pos.le
    have hm1 : 1 ≤ max 1 c := le_max_left 1 c
    have hmc : c ≤ max 1 c := le_max_right 1 c
    have hr_nn : 0 ≤ |(n : ℝ)| ^ α := Real.rpow_nonneg (abs_nonneg _) α
    have h1 : c + |(n : ℝ)| ^ α ≤ max 1 c * (1 + |(n : ℝ)| ^ α) := by nlinarith
    calc (c + |(n : ℝ)| ^ α) * ‖u.coeff n‖ ^ 2
        ≤ (max 1 c * (1 + |(n : ℝ)| ^ α)) * ‖u.coeff n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = max 1 c * ((1 + |(n : ℝ)| ^ α) * ‖u.coeff n‖ ^ 2) := by ring
  have hw_eq : ∀ n : ℤ, TauCeti.CircleSobolev.weight (2 * (α / 2)) n = (1 + |(n : ℝ)|) ^ α := by
    intro n
    rw [TauCeti.CircleSobolev.weight_def, show 2 * (α / 2) = α by ring]
  have h1n_upper : ∀ n : ℤ, (1 + |(n : ℝ)|) ^ α ≤ (2 : ℝ) ^ α * (1 + |(n : ℝ)| ^ α) := by
    intro n
    by_cases h1 : |(n : ℝ)| ≤ 1
    · calc (1 + |(n : ℝ)|) ^ α ≤ (2 : ℝ) ^ α :=
            Real.rpow_le_rpow (by positivity) (by linarith) hα0.le
        _ ≤ (2 : ℝ) ^ α * (1 + |(n : ℝ)| ^ α) := by
            nlinarith [Real.rpow_pos_of_pos two_pos α, Real.rpow_nonneg (abs_nonneg (n : ℝ)) α]
    · push Not at h1
      calc (1 + |(n : ℝ)|) ^ α ≤ (2 * |(n : ℝ)|) ^ α :=
            Real.rpow_le_rpow (by positivity) (by linarith) hα0.le
        _ = (2 : ℝ) ^ α * |(n : ℝ)| ^ α := Real.mul_rpow two_pos.le (abs_nonneg _)
        _ ≤ (2 : ℝ) ^ α * (1 + |(n : ℝ)| ^ α) := by
            nlinarith [Real.rpow_pos_of_pos two_pos α]
  have hlo2 : Real.pi * (2 : ℝ) ^ (-α) * min 1 c * ‖u‖ ^ 2 ≤ greenEnergyFunctional c α u := by
    refine le_trans ?_ hlo1
    rw [TauCeti.CircleSobolev.norm_sq_eq_tsum u]
    have hts : (∑' n : ℤ, TauCeti.CircleSobolev.weight (2 * (α / 2)) n * ‖u.coeff n‖ ^ 2) ≤
        (2 : ℝ) ^ α * ∑' n : ℤ, (1 + |(n : ℝ)| ^ α) * ‖u.coeff n‖ ^ 2 := by
      rw [← tsum_mul_left]
      refine hsum_sob.tsum_le_tsum (fun n ↦ ?_) (hsum_1α.mul_left ((2 : ℝ) ^ α))
      rw [hw_eq n]
      calc (1 + |(n : ℝ)|) ^ α * ‖u.coeff n‖ ^ 2
          ≤ ((2 : ℝ) ^ α * (1 + |(n : ℝ)| ^ α)) * ‖u.coeff n‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (h1n_upper n) (sq_nonneg _)
        _ = (2 : ℝ) ^ α * ((1 + |(n : ℝ)| ^ α) * ‖u.coeff n‖ ^ 2) := by ring
    have hmul := mul_le_mul_of_nonneg_left hts
      (by positivity : 0 ≤ Real.pi * (2 : ℝ) ^ (-α) * min 1 c)
    refine hmul.trans_eq ?_
    have h2pow : (2 : ℝ) ^ (-α) * (2 : ℝ) ^ α = 1 := by
      rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
    set S := ∑' n : ℤ, (1 + |(n : ℝ)| ^ α) * ‖u.coeff n‖ ^ 2
    linear_combination Real.pi * min 1 c * S * h2pow
  have hhi2 : greenEnergyFunctional c α u ≤ 2 * Real.pi * max 1 c * ‖u‖ ^ 2 := by
    rw [TauCeti.CircleSobolev.norm_sq_eq_tsum u]
    have hts : (∑' n : ℤ, (1 + |(n : ℝ)| ^ α) * ‖u.coeff n‖ ^ 2) ≤
        2 * ∑' n : ℤ, TauCeti.CircleSobolev.weight (2 * (α / 2)) n * ‖u.coeff n‖ ^ 2 := by
      rw [← tsum_mul_left]
      refine hsum_1α.tsum_le_tsum (fun n ↦ ?_) (hsum_sob.mul_left 2)
      rw [hw_eq n]
      have h1 : (1 : ℝ) ≤ (1 + |(n : ℝ)|) ^ α :=
        Real.one_le_rpow (by linarith [abs_nonneg (n : ℝ)]) hα0.le
      have h2 : |(n : ℝ)| ^ α ≤ (1 + |(n : ℝ)|) ^ α :=
        Real.rpow_le_rpow (abs_nonneg _) (by linarith) hα0.le
      calc (1 + |(n : ℝ)| ^ α) * ‖u.coeff n‖ ^ 2
          ≤ (2 * (1 + |(n : ℝ)|) ^ α) * ‖u.coeff n‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = 2 * ((1 + |(n : ℝ)|) ^ α * ‖u.coeff n‖ ^ 2) := by ring
    calc greenEnergyFunctional c α u
        ≤ (1 / 2) * max 1 c *
            (2 * Real.pi * ∑' n : ℤ, (1 + |(n : ℝ)| ^ α) * ‖u.coeff n‖ ^ 2) := hhi1
      _ = Real.pi * max 1 c * ∑' n : ℤ, (1 + |(n : ℝ)| ^ α) * ‖u.coeff n‖ ^ 2 := by ring
      _ ≤ Real.pi * max 1 c *
            (2 * ∑' n : ℤ, TauCeti.CircleSobolev.weight (2 * (α / 2)) n * ‖u.coeff n‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hts (by positivity)
      _ = 2 * Real.pi * max 1 c *
            ∑' n : ℤ, TauCeti.CircleSobolev.weight (2 * (α / 2)) n * ‖u.coeff n‖ ^ 2 := by ring
  exact ⟨hlo1, hhi1, hlo2, hhi2⟩

/-- Variational objective functional $B_c(u) - \mathrm{Re}(u(0))$ on
`TauCeti.CircleSobolev (α / 2) ℂ` for $\alpha > 1$ (`GreenFunction.tex` Eq. 4.8
`\label{minimizer}`). -/
def greenVariationalObjective (c : ℝ) {α : ℝ} (hα1 : 1 < α)
    (u : TauCeti.CircleSobolev (α / 2) ℂ) : ℝ :=
  greenEnergyFunctional c α u -
    (TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) u 0).re

/-- Unfolding formula for `greenVariationalObjective`. -/
theorem greenVariationalObjective_def (c : ℝ) {α : ℝ} (hα1 : 1 < α)
    (u : TauCeti.CircleSobolev (α / 2) ℂ) :
    greenVariationalObjective c hα1 u =
      greenEnergyFunctional c α u -
        (TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) u 0).re :=
  (rfl)

/-- Bundled periodic Green's function $G_{\mathbb{T}}(c, \alpha, \cdot)$ as an element of
`TauCeti.CircleSobolev (α / 2) ℂ` for every $c > 0$ and $\alpha > 1$, with Fourier coefficients
$(2\pi (c + |n|^\alpha))^{-1}$. -/
def greenCircleSobolev {c α : ℝ} (hc : 0 < c) (hα1 : 1 < α) :
    TauCeti.CircleSobolev (α / 2) ℂ where
  coeff n := (((2 * Real.pi * (c + |(n : ℝ)| ^ α))⁻¹ : ℝ) : ℂ)
  memℓp_weight_smul_coeff := by
    have hα0 : 0 < α := by linarith
    rw [TauCeti.CircleSobolev.memℓp_weight_smul_iff]
    have hinv_sum : Summable fun n : ℤ ↦ 1 / (c + |(n : ℝ)| ^ α) := by
      refine (summable_greenTerm_int hc hα1 0).congr fun n ↦ ?_
      rw [mul_zero, Real.cos_zero]
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
      (hinv_sum.mul_left ((2 : ℝ) ^ α * (1 + c⁻¹) / (4 * Real.pi ^ 2)))
    rw [mul_pow, TauCeti.CircleSobolev.weight_def,
      ← Real.rpow_natCast ((1 + |(n : ℝ)|) ^ (α / 2)) 2,
      ← Real.rpow_mul (by positivity : 0 ≤ 1 + |(n : ℝ)|),
      show α / 2 * (2 : ℕ) = α by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have h1n : (1 + |(n : ℝ)|) ^ α ≤ (2 : ℝ) ^ α * (1 + |(n : ℝ)| ^ α) := by
      by_cases h1 : |(n : ℝ)| ≤ 1
      · calc (1 + |(n : ℝ)|) ^ α ≤ (2 : ℝ) ^ α :=
              Real.rpow_le_rpow (by positivity) (by linarith) hα0.le
          _ ≤ (2 : ℝ) ^ α * (1 + |(n : ℝ)| ^ α) := by
              nlinarith [Real.rpow_pos_of_pos two_pos α, Real.rpow_nonneg (abs_nonneg (n : ℝ)) α]
      · push Not at h1
        calc (1 + |(n : ℝ)|) ^ α ≤ (2 * |(n : ℝ)|) ^ α :=
              Real.rpow_le_rpow (by positivity) (by linarith) hα0.le
          _ = (2 : ℝ) ^ α * |(n : ℝ)| ^ α := Real.mul_rpow two_pos.le (abs_nonneg _)
          _ ≤ (2 : ℝ) ^ α * (1 + |(n : ℝ)| ^ α) := by
              nlinarith [Real.rpow_pos_of_pos two_pos α]
    have hc_dom : 1 + |(n : ℝ)| ^ α ≤ (1 + c⁻¹) * (c + |(n : ℝ)| ^ α) := by
      have hprod : c⁻¹ * c = 1 := inv_mul_cancel₀ hc.ne'
      have hcy : 0 ≤ c + c⁻¹ * |(n : ℝ)| ^ α := by positivity
      calc 1 + |(n : ℝ)| ^ α
          = c⁻¹ * c + |(n : ℝ)| ^ α := by rw [hprod]
        _ ≤ c⁻¹ * c + |(n : ℝ)| ^ α + (c + c⁻¹ * |(n : ℝ)| ^ α) := le_add_of_nonneg_right hcy
        _ = (1 + c⁻¹) * (c + |(n : ℝ)| ^ α) := by ring
    have hden_pos : 0 < c + |(n : ℝ)| ^ α := by positivity
    calc (1 + |(n : ℝ)|) ^ α * ((2 * Real.pi * (c + |(n : ℝ)| ^ α))⁻¹) ^ 2
        ≤ ((2 : ℝ) ^ α * ((1 + c⁻¹) * (c + |(n : ℝ)| ^ α))) *
            ((2 * Real.pi * (c + |(n : ℝ)| ^ α))⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (h1n.trans (mul_le_mul_of_nonneg_left hc_dom (by positivity))) (sq_nonneg _)
      _ = ((2 : ℝ) ^ α * (1 + c⁻¹) / (4 * Real.pi ^ 2)) * (1 / (c + |(n : ℝ)| ^ α)) := by
          field_simp [Real.pi_ne_zero, hden_pos.ne']
          ring

/-- Fourier coefficients of `greenCircleSobolev`. -/
@[simp]
theorem coeff_greenCircleSobolev {c α : ℝ} (hc : 0 < c) (hα1 : 1 < α) (n : ℤ) :
    (greenCircleSobolev hc hα1).coeff n = (((2 * Real.pi * (c + |(n : ℝ)| ^ α))⁻¹ : ℝ) : ℂ) :=
  (rfl)

private lemma fourier_two_pi_coe_main (n : ℤ) (x : ℝ) :
    @fourier (2 * Real.pi) n (x : AddCircle (2 * Real.pi)) =
      Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

private lemma re_toContinuousMap_zero_eq_tsum {α : ℝ} (hα1 : 1 < α)
    (u : TauCeti.CircleSobolev (α / 2) ℂ) :
    (TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) u 0).re =
      ∑' n : ℤ, (u.coeff n).re := by
  have hs_coeff : Summable u.coeff :=
    (TauCeti.CircleSobolev.summable_norm_coeff (by linarith) u).of_norm
  rw [TauCeti.CircleSobolev.toContinuousMap_apply]
  have hzero : (0 : AddCircle (2 * Real.pi)) = ((0 : ℝ) : AddCircle (2 * Real.pi)) := by
    rw [← QuotientAddGroup.mk_zero]
  have hterm : ∀ n : ℤ,
      @fourier (2 * Real.pi) n (0 : AddCircle (2 * Real.pi)) • u.coeff n = u.coeff n := by
    intro n
    rw [hzero, fourier_two_pi_coe_main]
    simp
  simp_rw [hterm]
  exact Complex.reCLM.map_tsum hs_coeff

/-- The continuous representative of `greenCircleSobolev hc hα1` on `AddCircle (2 * π)` agrees
pointwise with `greenPeriodic c α` and has zero imaginary part everywhere. -/
theorem toContinuousMap_greenCircleSobolev {c α : ℝ} (hc : 0 < c) (hα1 : 1 < α) :
    (∀ x : ℝ,
      TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith)
        (greenCircleSobolev hc hα1) (x : AddCircle (2 * Real.pi)) =
        (greenPeriodic c α x : ℂ)) ∧
    (∀ z : AddCircle (2 * Real.pi),
      (TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith)
        (greenCircleSobolev hc hα1) z).im = 0) ∧
    (TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith)
      (greenCircleSobolev hc hα1) 0).re = greenPeriodic c α 0 := by
  set g := greenCircleSobolev hc hα1
  have hpt : ∀ x : ℝ,
      TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) g
        (x : AddCircle (2 * Real.pi)) = (greenPeriodic c α x : ℂ) := by
    intro x
    rw [TauCeti.CircleSobolev.toContinuousMap_apply]
    have hsum_term : Summable fun n : ℤ ↦
        @fourier (2 * Real.pi) n (x : AddCircle (2 * Real.pi)) • g.coeff n := by
      refine Summable.of_norm ?_
      refine (TauCeti.CircleSobolev.summable_norm_coeff (by linarith) g).congr fun n ↦ ?_
      rw [norm_smul, fourier_two_pi_coe_main,
        show Complex.I * (n : ℂ) * (x : ℂ) = ((((n : ℝ) * x : ℝ) : ℂ) * Complex.I) by
          push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    apply Complex.ext
    · rw [Complex.ofReal_re]
      exact (Complex.reCLM.map_tsum hsum_term).trans (by
        change (∑' n : ℤ,
          (@fourier (2 * Real.pi) n (x : AddCircle (2 * Real.pi)) • g.coeff n).re) =
          greenPeriodic c α x
        rw [(hasSum_and_tendsto_greenPeriodic_of_one_lt hc hα1 x).2.1, ← tsum_mul_left]
        refine tsum_congr fun n ↦ ?_
        rw [fourier_two_pi_coe_main, coeff_greenCircleSobolev, smul_eq_mul]
        have harg : Complex.I * (n : ℂ) * (x : ℂ) = ((((n : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [harg, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        have hc_den : c + |(n : ℝ)| ^ α ≠ 0 := by positivity
        field_simp [Real.pi_ne_zero, hc_den])
    · rw [Complex.ofReal_im]
      exact (Complex.imCLM.map_tsum hsum_term).trans (by
        change (∑' n : ℤ,
          (@fourier (2 * Real.pi) n (x : AddCircle (2 * Real.pi)) • g.coeff n).im) = 0
        let sTerm : ℤ → ℝ := fun n ↦
          (@fourier (2 * Real.pi) n (x : AddCircle (2 * Real.pi)) • g.coeff n).im
        have hs_eval : ∀ n : ℤ,
            sTerm n = (2 * Real.pi * (c + |(n : ℝ)| ^ α))⁻¹ * Real.sin ((n : ℝ) * x) := by
          intro n
          dsimp only [sTerm]
          rw [fourier_two_pi_coe_main, coeff_greenCircleSobolev, smul_eq_mul]
          have harg : Complex.I * (n : ℂ) * (x : ℂ) = ((((n : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
            push_cast; ring
          rw [harg, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
            Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, mul_comm]
        have hs_odd : ∀ n : ℤ, sTerm (-n) = -sTerm n := by
          intro n
          rw [hs_eval (-n), hs_eval n]
          simp only [Int.cast_neg, abs_neg, neg_mul, Real.sin_neg, mul_neg]
        have hs_neg : (∑' n : ℤ, sTerm (-n)) = ∑' n : ℤ, sTerm n :=
          (Equiv.neg ℤ).tsum_eq sTerm
        simp_rw [hs_odd] at hs_neg
        rw [tsum_neg] at hs_neg
        change ∑' n : ℤ, sTerm n = 0
        linarith)
  refine ⟨hpt, fun z ↦ ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [hpt x, Complex.ofReal_im]
  · have hzero : (0 : AddCircle (2 * Real.pi)) = ((0 : ℝ) : AddCircle (2 * Real.pi)) := by
      rw [← QuotientAddGroup.mk_zero]
    rw [hzero, hpt 0, Complex.ofReal_re]

/-- **Step 1 of Proposition 4.3 (`GreenFunction.tex` Eqs. 4.8–4.9, L563–583)**: for **every**
$c > 0$ and **every** $\alpha > 1$ (valid across all $\alpha > 1$, including $\alpha = 4$),
`greenCircleSobolev hc hα1` satisfies the exact quadratic identity
$$(B_c(u) - \mathrm{Re} u(0)) - (B_c(G_{\mathbb{T}}) - G_{\mathbb{T}}(0))
  = B_c(u - G_{\mathbb{T}}),$$
is the strict unique global minimizer of `greenVariationalObjective c hα1` on
`TauCeti.CircleSobolev (α / 2) ℂ`, is non-constant with $G_{\mathbb{T}}(c, \alpha, \pi) <
G_{\mathbb{T}}(c, \alpha, 0)$, attains its global maximum on $\mathbb{R}$ at $x = 0$, and satisfies
$\widetilde{G}_{\mathbb{T}}(c, \alpha, 0) = G_{\mathbb{T}}(c, \alpha, 0)$. -/
theorem variational_minimizer_greenCircleSobolev {c α : ℝ} (hc : 0 < c) (hα1 : 1 < α) :
    let g := greenCircleSobolev hc hα1
    (∀ u : TauCeti.CircleSobolev (α / 2) ℂ,
      greenVariationalObjective c hα1 u - greenVariationalObjective c hα1 g =
        greenEnergyFunctional c α (u - g)) ∧
    (∀ u : TauCeti.CircleSobolev (α / 2) ℂ,
      greenVariationalObjective c hα1 g ≤ greenVariationalObjective c hα1 u) ∧
    (∀ u : TauCeti.CircleSobolev (α / 2) ℂ,
      greenVariationalObjective c hα1 u ≤ greenVariationalObjective c hα1 g → u = g) ∧
    greenPeriodic c α Real.pi < greenPeriodic c α 0 ∧
    (∀ x : ℝ, greenPeriodic c α x ≤ greenPeriodic c α 0) ∧
    MeasureTheory.periodicSymmRearr (greenPeriodic c α) 0 = greenPeriodic c α 0 := by
  have hα0 : 0 < α := by linarith
  dsimp only
  set g := greenCircleSobolev hc hα1
  have hquad : ∀ u : TauCeti.CircleSobolev (α / 2) ℂ,
      greenVariationalObjective c hα1 u - greenVariationalObjective c hα1 g =
        greenEnergyFunctional c α (u - g) := by
    intro u
    rw [greenVariationalObjective_def, greenVariationalObjective_def,
      re_toContinuousMap_zero_eq_tsum hα1 u, re_toContinuousMap_zero_eq_tsum hα1 g,
      greenEnergyFunctional_def, greenEnergyFunctional_def, greenEnergyFunctional_def]
    obtain ⟨hu0, huα⟩ := summable_norm_sq_coeff_of_pos hα0 u
    obtain ⟨hg0, hgα⟩ := summable_norm_sq_coeff_of_pos hα0 g
    have hsu_E : Summable fun n : ℤ ↦
        Real.pi * ((c + |(n : ℝ)| ^ α) * ‖u.coeff n‖ ^ 2) :=
      (((hu0.mul_left c).add huα).congr fun _ ↦ by ring).mul_left Real.pi
    have hsg_E : Summable fun n : ℤ ↦
        Real.pi * ((c + |(n : ℝ)| ^ α) * ‖g.coeff n‖ ^ 2) :=
      (((hg0.mul_left c).add hgα).congr fun _ ↦ by ring).mul_left Real.pi
    have hsu_re : Summable fun n : ℤ ↦ (u.coeff n).re :=
      Complex.reCLM.summable
        ((TauCeti.CircleSobolev.summable_norm_coeff (by linarith) u).of_norm)
    have hsg_re : Summable fun n : ℤ ↦ (g.coeff n).re :=
      Complex.reCLM.summable
        ((TauCeti.CircleSobolev.summable_norm_coeff (by linarith) g).of_norm)
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
      ← hsu_E.tsum_sub hsu_re, ← hsg_E.tsum_sub hsg_re,
      ← (hsu_E.sub hsu_re).tsum_sub (hsg_E.sub hsg_re)]
    refine tsum_congr fun n ↦ ?_
    rw [TauCeti.CircleSobolev.coeff_sub, Pi.sub_apply, coeff_greenCircleSobolev]
    set w := c + |(n : ℝ)| ^ α
    have hw_pos : 0 < w := by dsimp only [w]; positivity
    set r := (2 * Real.pi * w)⁻¹
    have hr_rel : 2 * Real.pi * w * r = 1 := by
      dsimp only [r]; field_simp [Real.pi_ne_zero, hw_pos.ne']
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero,
      mul_zero, add_zero]
    linear_combination ((u.coeff n).re - r) * hr_rel
  have hmin : ∀ u : TauCeti.CircleSobolev (α / 2) ℂ,
      greenVariationalObjective c hα1 g ≤ greenVariationalObjective c hα1 u := by
    intro u
    have hge0 : 0 ≤ greenEnergyFunctional c α (u - g) := by
      rw [greenEnergyFunctional_def]
      exact mul_nonneg Real.pi_pos.le (tsum_nonneg fun _ ↦ by positivity)
    linarith [hquad u]
  have huniq : ∀ u : TauCeti.CircleSobolev (α / 2) ℂ,
      greenVariationalObjective c hα1 u ≤ greenVariationalObjective c hα1 g → u = g := by
    intro u hle
    have hE_le : greenEnergyFunctional c α (u - g) ≤ 0 := by linarith [hquad u]
    have hlo := (greenEnergyFunctional_equiv_norm_sq hc hα0 (u - g)).2.2.1
    have hcoef_pos : 0 < Real.pi * (2 : ℝ) ^ (-α) * min 1 c :=
      mul_pos (mul_pos Real.pi_pos (Real.rpow_pos_of_pos two_pos _)) (lt_min zero_lt_one hc)
    have hnorm_sq_le : ‖u - g‖ ^ 2 ≤ 0 := by nlinarith
    have hnorm_zero : ‖u - g‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hnorm_sq_le (sq_nonneg _))
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)
  have hle_zero : ∀ x : ℝ, greenPeriodic c α x ≤ greenPeriodic c α 0 := by
    intro x
    rw [(hasSum_and_tendsto_greenPeriodic_of_one_lt hc hα1 x).2.2,
      (hasSum_and_tendsto_greenPeriodic_of_one_lt hc hα1 0).2.2]
    have hsx : Summable fun n : ℕ ↦
        Real.cos (((n + 1 : ℕ) : ℝ) * x) / (c + ((n + 1 : ℕ) : ℝ) ^ α) := by
      refine Summable.of_norm_bounded (summable_inv_add_rpow_succ hc hα1) fun n ↦ ?_
      have hd : 0 < c + ((n + 1 : ℕ) : ℝ) ^ α := by positivity
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hd]
      exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hd.le
    have hs0 : Summable fun n : ℕ ↦
        Real.cos (((n + 1 : ℕ) : ℝ) * 0) / (c + ((n + 1 : ℕ) : ℝ) ^ α) := by
      refine (summable_inv_add_rpow_succ hc hα1).congr fun n ↦ ?_
      rw [mul_zero, Real.cos_zero]
    have hts := hsx.tsum_le_tsum (fun n ↦ by
      rw [mul_zero, Real.cos_zero]
      exact div_le_div_of_nonneg_right (Real.cos_le_one _) (by positivity)) hs0
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hpi_lt_zero : greenPeriodic c α Real.pi < greenPeriodic c α 0 := by
    rw [(hasSum_and_tendsto_greenPeriodic_of_one_lt hc hα1 Real.pi).2.2,
      (hasSum_and_tendsto_greenPeriodic_of_one_lt hc hα1 0).2.2]
    let d : ℕ → ℝ := fun n ↦
      (Real.cos (((n + 1 : ℕ) : ℝ) * 0) - Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi)) /
        (c + ((n + 1 : ℕ) : ℝ) ^ α)
    have hsp : Summable fun n : ℕ ↦
        Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi) / (c + ((n + 1 : ℕ) : ℝ) ^ α) := by
      refine Summable.of_norm_bounded (summable_inv_add_rpow_succ hc hα1) fun n ↦ ?_
      have hd : 0 < c + ((n + 1 : ℕ) : ℝ) ^ α := by positivity
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hd]
      exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hd.le
    have hs0 : Summable fun n : ℕ ↦
        Real.cos (((n + 1 : ℕ) : ℝ) * 0) / (c + ((n + 1 : ℕ) : ℝ) ^ α) := by
      refine (summable_inv_add_rpow_succ hc hα1).congr fun n ↦ ?_
      rw [mul_zero, Real.cos_zero]
    have hsd : Summable d := (hs0.sub hsp).congr fun _ ↦ (sub_div _ _ _).symm
    have hd_nn : ∀ n : ℕ, 0 ≤ d n := fun n ↦ by
      dsimp only [d]
      rw [mul_zero, Real.cos_zero]
      exact div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (by positivity)
    have hd0_le : d 0 ≤ ∑' n : ℕ, d n := by
      simpa using hsd.sum_le_tsum ({0} : Finset ℕ) (fun n _ ↦ hd_nn n)
    have hd0_pos : 0 < d 0 := by
      dsimp only [d]
      norm_num [Real.cos_pi]
      positivity
    have hdiff_pos : 0 < (∑' n : ℕ,
        Real.cos (((n + 1 : ℕ) : ℝ) * 0) / (c + ((n + 1 : ℕ) : ℝ) ^ α)) -
        ∑' n : ℕ, Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi) / (c + ((n + 1 : ℕ) : ℝ) ^ α) := by
      have heq : (∑' n : ℕ,
          Real.cos (((n + 1 : ℕ) : ℝ) * 0) / (c + ((n + 1 : ℕ) : ℝ) ^ α)) -
          (∑' n : ℕ,
            Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi) / (c + ((n + 1 : ℕ) : ℝ) ^ α)) =
          ∑' n : ℕ, d n := by
        rw [← hs0.tsum_sub hsp]
        exact tsum_congr fun _ ↦ (sub_div _ _ _).symm
      linarith
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have hrearr_zero : MeasureTheory.periodicSymmRearr (greenPeriodic c α) 0 =
      greenPeriodic c α 0 := by
    have hcont := continuous_greenPeriodic_of_one_lt hc hα1
    rw [MeasureTheory.periodicSymmRearr_zero hcont]
    have hcomp : IsCompact (greenPeriodic c α '' Set.Icc (-Real.pi) Real.pi) :=
      isCompact_Icc.image hcont
    have h0_in : greenPeriodic c α 0 ∈ greenPeriodic c α '' Set.Icc (-Real.pi) Real.pi :=
      ⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, rfl⟩
    refine le_antisymm
      (csSup_le ⟨greenPeriodic c α 0, h0_in⟩ (by rintro _ ⟨x, _, rfl⟩; exact hle_zero x))
      (le_csSup hcomp.bddAbove h0_in)
  exact ⟨hquad, hmin, huniq, hpi_lt_zero, hle_zero, hrearr_zero⟩

/-- Symmetric bilinear form associated with `greenEnergyFunctional`:
$$B_c(u, v) = \pi \sum_{n \in \mathbb{Z}} (c + |n|^\alpha) \mathrm{Re}(u_n \overline{v_n})$$
on `TauCeti.CircleSobolev (α / 2) ℂ` (`GreenFunction.tex` L581–583), satisfying
$B_c(u + t v) = B_c(u) + 2 t B_c(u, v) + t^2 B_c(v)$. -/
def greenBilinearForm (c α : ℝ) (u v : TauCeti.CircleSobolev (α / 2) ℂ) : ℝ :=
  Real.pi * ∑' n : ℤ, (c + |(n : ℝ)| ^ α) * (u.coeff n * star (v.coeff n)).re

/-- Unfolding formula for `greenBilinearForm`. -/
theorem greenBilinearForm_def (c α : ℝ) (u v : TauCeti.CircleSobolev (α / 2) ℂ) :
    greenBilinearForm c α u v =
      Real.pi * ∑' n : ℤ, (c + |(n : ℝ)| ^ α) * (u.coeff n * star (v.coeff n)).re :=
  (rfl)

/-- Diagonal specialization `greenBilinearForm c α u u = greenEnergyFunctional c α u`. -/
theorem greenBilinearForm_self_eq {c α : ℝ} (u : TauCeti.CircleSobolev (α / 2) ℂ) :
    greenBilinearForm c α u u = greenEnergyFunctional c α u := by
  rw [greenBilinearForm_def, greenEnergyFunctional_def]
  refine congrArg (Real.pi * ·) (tsum_congr fun n ↦ congrArg _ ?_)
  change (u.coeff n * starRingEnd ℂ (u.coeff n)).re = ‖u.coeff n‖ ^ 2
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

private lemma summable_greenBilinearForm_term {c α : ℝ} (hc : 0 < c) (hα0 : 0 < α)
    (u v : TauCeti.CircleSobolev (α / 2) ℂ) :
    Summable (fun n : ℤ ↦ (c + |(n : ℝ)| ^ α) * (u.coeff n * star (v.coeff n)).re) := by
  obtain ⟨hu0, huα⟩ := summable_norm_sq_coeff_of_pos hα0 u
  obtain ⟨hv0, hvα⟩ := summable_norm_sq_coeff_of_pos hα0 v
  have hsu : Summable fun n : ℤ ↦ (c + |(n : ℝ)| ^ α) * ‖u.coeff n‖ ^ 2 :=
    ((hu0.mul_left c).add huα).congr fun _ ↦ by ring
  have hsv : Summable fun n : ℤ ↦ (c + |(n : ℝ)| ^ α) * ‖v.coeff n‖ ^ 2 :=
    ((hv0.mul_left c).add hvα).congr fun _ ↦ by ring
  refine Summable.of_norm_bounded ((hsu.add hsv).mul_left (1 / 2)) fun n ↦ ?_
  have hw_pos : 0 < c + |(n : ℝ)| ^ α := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos]
  have hre : |(u.coeff n * star (v.coeff n)).re| ≤ ‖u.coeff n‖ * ‖v.coeff n‖ := by
    calc |(u.coeff n * star (v.coeff n)).re|
        ≤ ‖u.coeff n * star (v.coeff n)‖ := Complex.abs_re_le_norm _
      _ = ‖u.coeff n‖ * ‖v.coeff n‖ := by rw [norm_mul, norm_star]
  have hamgm : ‖u.coeff n‖ * ‖v.coeff n‖ ≤ (‖u.coeff n‖ ^ 2 + ‖v.coeff n‖ ^ 2) / 2 := by
    linarith [two_mul_le_add_sq ‖u.coeff n‖ ‖v.coeff n‖]
  calc (c + |(n : ℝ)| ^ α) * |(u.coeff n * star (v.coeff n)).re|
      ≤ (c + |(n : ℝ)| ^ α) * ((‖u.coeff n‖ ^ 2 + ‖v.coeff n‖ ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left (hre.trans hamgm) hw_pos.le
    _ = (1 / 2) * ((c + |(n : ℝ)| ^ α) * ‖u.coeff n‖ ^ 2 +
          (c + |(n : ℝ)| ^ α) * ‖v.coeff n‖ ^ 2) := by ring

/-- **Euler–Lagrange characterization (`GreenFunction.tex` L581–583)**: for every $c > 0$ and
$\alpha > 1$, an element $u \in H^{\alpha/2}_{\mathrm{per}}(\mathbb{T})$ satisfies the weak
variational Euler–Lagrange equation $2 B_c(u, v) = \mathrm{Re}(v(0))$ for all
$v \in H^{\alpha/2}_{\mathrm{per}}(\mathbb{T})$ if and only if $u = G_{\mathbb{T}}(c, \alpha,
\cdot)$.
-/
theorem variational_euler_lagrange_iff {c α : ℝ} (hc : 0 < c) (hα1 : 1 < α)
    (u : TauCeti.CircleSobolev (α / 2) ℂ) :
    (∀ v : TauCeti.CircleSobolev (α / 2) ℂ,
      2 * greenBilinearForm c α u v =
        (TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) v 0).re) ↔
      u = greenCircleSobolev hc hα1 := by
  have hα0 : 0 < α := by linarith
  set g := greenCircleSobolev hc hα1
  have hg_sol : ∀ v : TauCeti.CircleSobolev (α / 2) ℂ,
      2 * greenBilinearForm c α g v =
        (TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) v 0).re := by
    intro v
    rw [greenBilinearForm_def, re_toContinuousMap_zero_eq_tsum hα1 v, ← mul_assoc, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [coeff_greenCircleSobolev]
    have hw_pos : 0 < c + |(n : ℝ)| ^ α := by positivity
    change 2 * Real.pi * ((c + |(n : ℝ)| ^ α) *
      ((((2 * Real.pi * (c + |(n : ℝ)| ^ α))⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (v.coeff n)).re) =
      (v.coeff n).re
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.conj_re]
    field_simp [Real.pi_ne_zero, hw_pos.ne']
  refine ⟨fun hEL ↦ ?_, fun h_eq ↦ h_eq ▸ hg_sol⟩
  have hdiff_zero : greenEnergyFunctional c α (u - g) = 0 := by
    have hsub : greenBilinearForm c α (u - g) (u - g) =
        greenBilinearForm c α u (u - g) - greenBilinearForm c α g (u - g) := by
      rw [greenBilinearForm_def, greenBilinearForm_def, greenBilinearForm_def, ← mul_sub]
      congr 1
      have hsu := summable_greenBilinearForm_term hc hα0 u (u - g)
      have hsg := summable_greenBilinearForm_term hc hα0 g (u - g)
      rw [← hsu.tsum_sub hsg]
      refine tsum_congr fun n ↦ ?_
      rw [TauCeti.CircleSobolev.coeff_sub, Pi.sub_apply, sub_mul, Complex.sub_re, mul_sub]
    rw [← greenBilinearForm_self_eq (u - g), hsub]
    linarith [hEL (u - g), hg_sol (u - g)]
  have hlo := (greenEnergyFunctional_equiv_norm_sq hc hα0 (u - g)).2.2.1
  have hcoef_pos : 0 < Real.pi * (2 : ℝ) ^ (-α) * min 1 c :=
    mul_pos (mul_pos Real.pi_pos (Real.rpow_pos_of_pos two_pos _)) (lt_min zero_lt_one hc)
  have hnorm_sq_le : ‖u - g‖ ^ 2 ≤ 0 := by nlinarith
  have hnorm_zero : ‖u - g‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hnorm_sq_le (sq_nonneg _))
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)

/-! ### Remark 4.2 (`GreenFunction.tex` L578–586): Dirac Delta Sobolev Duality Threshold -/

/-- **Remark 4.2 (`GreenFunction.tex` L578–586)**: the squared dual Sobolev norm series of the
periodic Dirac delta $\sum_{\xi \in \mathbb{Z}} (1 + |\xi|^2)^{-\alpha/2}$ converges (and the
constant Fourier sequence $n \mapsto (2\pi)^{-1}$ belongs to `TauCeti.CircleSobolev (-α / 2) ℂ`)
for every $\alpha > 1$, whereas both diverge for every $\alpha \in (0, 1]$. -/
theorem rem_4_2_dirac_delta_sobolev_duality :
    (∀ α > 1,
      Summable (fun n : ℤ ↦ 1 / (1 + (n : ℝ) ^ 2) ^ (α / 2)) ∧
      Memℓp (fun n : ℤ ↦
        TauCeti.CircleSobolev.weight (-α / 2) n • (((2 * Real.pi)⁻¹ : ℝ) : ℂ)) 2) ∧
    (∀ α ∈ Set.Ioc (0 : ℝ) 1,
      ¬ Summable (fun n : ℤ ↦ 1 / (1 + (n : ℝ) ^ 2) ^ (α / 2)) ∧
      ¬ Memℓp (fun n : ℤ ↦
        TauCeti.CircleSobolev.weight (-α / 2) n • (((2 * Real.pi)⁻¹ : ℝ) : ℂ)) 2) := by
  refine ⟨fun α hα1 ↦ ?_, fun α ⟨_hα0, hα1⟩ ↦ ?_⟩
  · have hw_sum : Summable (TauCeti.CircleSobolev.weight (-α)) :=
      TauCeti.CircleSobolev.summable_weight (by linarith)
    have h1 : Summable (fun n : ℤ ↦ 1 / (1 + (n : ℝ) ^ 2) ^ (α / 2)) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
        (hw_sum.mul_left ((2 : ℝ) ^ (α / 2)))
      rw [TauCeti.CircleSobolev.weight_def, Real.rpow_neg (by positivity)]
      have hsq : (1 + |(n : ℝ)|) ^ 2 ≤ 2 * (1 + (n : ℝ) ^ 2) := by
        rw [← sq_abs (n : ℝ)]
        have : 0 ≤ (1 - |(n : ℝ)|) ^ 2 := sq_nonneg _
        linarith
      have hr : (1 + |(n : ℝ)|) ^ α ≤ (2 : ℝ) ^ (α / 2) * (1 + (n : ℝ) ^ 2) ^ (α / 2) := by
        calc (1 + |(n : ℝ)|) ^ α
            = ((1 + |(n : ℝ)|) ^ (2 : ℕ)) ^ (α / 2) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
              congr 1; ring
          _ ≤ (2 * (1 + (n : ℝ) ^ 2)) ^ (α / 2) :=
              Real.rpow_le_rpow (by positivity) hsq (by positivity)
          _ = (2 : ℝ) ^ (α / 2) * (1 + (n : ℝ) ^ 2) ^ (α / 2) :=
              Real.mul_rpow two_pos.le (by positivity)
      have hpos1 : 0 < (1 + (n : ℝ) ^ 2) ^ (α / 2) := by positivity
      have hpos2 : 0 < (1 + |(n : ℝ)|) ^ α := by positivity
      rw [div_le_iff₀ hpos1]
      calc (1 : ℝ) = ((1 + |(n : ℝ)|) ^ α)⁻¹ * (1 + |(n : ℝ)|) ^ α :=
            (inv_mul_cancel₀ hpos2.ne').symm
        _ ≤ ((1 + |(n : ℝ)|) ^ α)⁻¹ * ((2 : ℝ) ^ (α / 2) * (1 + (n : ℝ) ^ 2) ^ (α / 2)) :=
            mul_le_mul_of_nonneg_left hr (by positivity)
        _ = (2 : ℝ) ^ (α / 2) * ((1 + |(n : ℝ)|) ^ α)⁻¹ * (1 + (n : ℝ) ^ 2) ^ (α / 2) := by ring
    refine ⟨h1, ?_⟩
    rw [TauCeti.CircleSobolev.memℓp_weight_smul_iff]
    refine (hw_sum.mul_right (((2 * Real.pi)⁻¹) ^ 2)).congr fun n ↦ ?_
    rw [mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      TauCeti.CircleSobolev.weight_def, TauCeti.CircleSobolev.weight_def,
      ← Real.rpow_natCast ((1 + |(n : ℝ)|) ^ (-α / 2)) 2,
      ← Real.rpow_mul (by positivity), show (-α / 2) * (2 : ℕ) = -α by push_cast; ring]
  · have hnot_harm2 : ¬ Summable (fun k : ℕ ↦ 1 / ((k + 2 : ℕ) : ℝ)) := by
      rw [summable_nat_add_iff (f := fun m : ℕ ↦ 1 / (m : ℝ)) 2]
      simpa [one_div] using Real.not_summable_natCast_inv
    have hinj : Function.Injective (fun k : ℕ ↦ ((k + 1 : ℕ) : ℤ)) :=
      Nat.cast_injective.comp Nat.succ_injective
    refine ⟨?_, ?_⟩
    · intro hsum
      have hnat : Summable (fun k : ℕ ↦ 1 / (1 + (((k + 1 : ℕ) : ℝ)) ^ 2) ^ (α / 2)) :=
        (hsum.comp_injective hinj).congr fun k ↦ by
          dsimp only [Function.comp_apply]
          push_cast
          rfl
      refine hnot_harm2 (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hnat)
      have hsq : 1 + (((k + 1 : ℕ) : ℝ)) ^ 2 ≤ (1 + ((k + 1 : ℕ) : ℝ)) ^ 2 := by
        nlinarith [show (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by positivity]
      have hub : (1 + (((k + 1 : ℕ) : ℝ)) ^ 2) ^ (α / 2) ≤ ((k + 2 : ℕ) : ℝ) := by
        calc (1 + (((k + 1 : ℕ) : ℝ)) ^ 2) ^ (α / 2)
            ≤ ((1 + ((k + 1 : ℕ) : ℝ)) ^ (2 : ℕ)) ^ (α / 2) :=
              Real.rpow_le_rpow (by positivity) hsq (by positivity)
          _ = (1 + ((k + 1 : ℕ) : ℝ)) ^ α := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
          _ ≤ (1 + ((k + 1 : ℕ) : ℝ)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le
                (by linarith [show (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by positivity]) hα1
          _ = ((k + 2 : ℕ) : ℝ) := by rw [Real.rpow_one]; push_cast; ring
      exact one_div_le_one_div_of_le (by positivity) hub
    · intro hmem
      rw [TauCeti.CircleSobolev.memℓp_weight_smul_iff] at hmem
      have hnat : Summable (fun k : ℕ ↦
          (TauCeti.CircleSobolev.weight (-α / 2) ((k + 1 : ℕ) : ℤ) *
            ‖(((2 * Real.pi)⁻¹ : ℝ) : ℂ)‖) ^ 2) :=
        hmem.comp_injective hinj
      have hscaled := hnat.mul_left (1 / (((2 * Real.pi)⁻¹) ^ 2))
      refine hnot_harm2 (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hscaled)
      rw [mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        TauCeti.CircleSobolev.weight_def, Int.cast_natCast,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)),
        ← Real.rpow_natCast ((1 + ((k + 1 : ℕ) : ℝ)) ^ (-α / 2)) 2,
        ← Real.rpow_mul (by positivity), show (-α / 2) * (2 : ℕ) = -α by push_cast; ring,
        Real.rpow_neg (by positivity)]
      have hub : (1 + ((k + 1 : ℕ) : ℝ)) ^ α ≤ ((k + 2 : ℕ) : ℝ) := by
        calc (1 + ((k + 1 : ℕ) : ℝ)) ^ α
            ≤ (1 + ((k + 1 : ℕ) : ℝ)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le
                (by linarith [show (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by positivity]) hα1
          _ = ((k + 2 : ℕ) : ℝ) := by rw [Real.rpow_one]; push_cast; ring
      have h1 : 1 / ((k + 2 : ℕ) : ℝ) ≤ ((1 + ((k + 1 : ℕ) : ℝ)) ^ α)⁻¹ := by
        rw [← one_div]
        exact one_div_le_one_div_of_le (by positivity) hub
      have h2 : (1 / (((2 * Real.pi)⁻¹) ^ 2)) *
          (((1 + ((k + 1 : ℕ) : ℝ)) ^ α)⁻¹ * ((2 * Real.pi)⁻¹) ^ 2) =
          ((1 + ((k + 1 : ℕ) : ℝ)) ^ α)⁻¹ := by
        field_simp [Real.pi_ne_zero]
      rwa [h2]

/-! ### Definition 4.1 (`\label{def-sym}`), Lemma 4.1 (`\label{Polya}`),
  and Statement discrepancy -/

/-- **Definition 4.1 and properties (i)–(iii) (`\label{def-sym}`, `GreenFunction.tex` L591–604)**:
for every continuous $2\pi$-periodic function $f : \mathbb{R} \to \mathbb{R}$, its symmetric
decreasing rearrangement $\tilde{f} = \text{periodicSymmRearr } f$ satisfies Eq. (4.10) on
$(-\pi, \pi)$, is $2\pi$-periodic, even, and antitone on $[0, \pi]$ with $\tilde{f}'(x) \le 0$ on
$(0, \pi)$, satisfies $\tilde{f}(0) = \max_{x \in [-\pi, \pi]} f(x)$, and preserves the
$L^2([-\pi, \pi])$ norm. -/
theorem def_4_1_properties {f : ℝ → ℝ} (hf : Continuous f)
    (_hper : Function.Periodic f (2 * Real.pi)) :
    (∀ x ∈ Set.Ioo (-Real.pi) Real.pi,
      MeasureTheory.periodicSymmRearr f x =
        sInf {t : ℝ | volume {z ∈ Set.Icc (-Real.pi) Real.pi | t < f z} ≤
          ENNReal.ofReal (2 * |x|)}) ∧
    Function.Periodic (MeasureTheory.periodicSymmRearr f) (2 * Real.pi) ∧
    (∀ x : ℝ, MeasureTheory.periodicSymmRearr f (-x) = MeasureTheory.periodicSymmRearr f x) ∧
    AntitoneOn (MeasureTheory.periodicSymmRearr f) (Set.Icc 0 Real.pi) ∧
    (∀ x ∈ Set.Ioo 0 Real.pi, deriv (MeasureTheory.periodicSymmRearr f) x ≤ 0) ∧
    MeasureTheory.periodicSymmRearr f 0 = sSup (f '' Set.Icc (-Real.pi) Real.pi) ∧
    (∫ x in Set.Icc (-Real.pi) Real.pi, (MeasureTheory.periodicSymmRearr f x) ^ 2) =
      ∫ x in Set.Icc (-Real.pi) Real.pi, (f x) ^ 2 := by
  have hcomp : IsCompact (f '' Set.Icc (-Real.pi) Real.pi) := isCompact_Icc.image hf
  have hanti := MeasureTheory.periodicSymmRearr_antitoneOn f hcomp.bddBelow hcomp.bddAbove
  refine ⟨fun x hx ↦ MeasureTheory.periodicSymmRearr_eq_of_mem_Ioo f hcomp.bddBelow hx,
    MeasureTheory.periodicSymmRearr_periodic f,
    MeasureTheory.periodicSymmRearr_neg f,
    hanti,
    fun x hx ↦ ?_,
    MeasureTheory.periodicSymmRearr_zero hf,
    MeasureTheory.integral_sq_periodicSymmRearr hf⟩
  rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
  exact hanti.derivWithin_nonpos

/-- Endpoint-inclusive Definition 4.1 formula (`\label{def-sym}`, `GreenFunction.tex` L591–598)
on the closed fundamental domain $[-\pi, \pi]$, including the endpoints $x = \pm \pi$ via the
lower cutoff $\inf_{[-\pi, \pi]} f \le t$. -/
theorem def_4_1_eq_on_Icc (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Set.Icc (-Real.pi) Real.pi) :
    MeasureTheory.periodicSymmRearr f x =
      sInf {t : ℝ | sInf (f '' Set.Icc (-Real.pi) Real.pi) ≤ t ∧
        volume {z ∈ Set.Icc (-Real.pi) Real.pi | t < f z} ≤
          ENNReal.ofReal (2 * |x|)} :=
  MeasureTheory.periodicSymmRearr_eq_of_mem_Icc f hx

/-- **Repaired Lemma 4.1 (`\label{Polya}`, Eq. 4.11 `\label{lem-PS}`, `GreenFunction.tex`
L606–612, with upper bound $\alpha \le 2$ from Claasen–Johnson 2019)**: for every
$\alpha \in (1, 2]$ and every real-valued $u \in H^{\alpha/2}_{\mathrm{per}}(\mathbb{T})$,
symmetric decreasing rearrangement does not increase the fractional Sobolev seminorm
$\sum_{n \in \mathbb{Z}} |n|^\alpha \|u_n\|^2$ nor the quadratic energy $B_c(u)$ ($c > 0$). -/
theorem lem_4_1_repaired {α : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2)
    (u : TauCeti.CircleSobolev (α / 2) ℂ)
    (hreal : ∀ z : AddCircle (2 * Real.pi),
      (TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) u z).im = 0) :
    (∑' n : ℤ, |(n : ℝ)| ^ α * ‖(MeasureTheory.symmRearrCircleSobolev hα1 hα2 u).coeff n‖ ^ 2) ≤
      (∑' n : ℤ, |(n : ℝ)| ^ α * ‖u.coeff n‖ ^ 2) ∧
    ∀ c > 0,
      greenEnergyFunctional c α (MeasureTheory.symmRearrCircleSobolev hα1 hα2 u) ≤
        greenEnergyFunctional c α u := by
  have hα0 : 0 < α := by linarith
  set v := MeasureTheory.symmRearrCircleSobolev hα1 hα2 u
  have hsemi := MeasureTheory.fractionalPolyaSzego_circleSobolev_le hα1 hα2 u hreal
  have hL2 := MeasureTheory.tsum_norm_sq_coeff_symmRearrCircleSobolev hα1 hα2 u hreal
  refine ⟨hsemi, fun c hc ↦ ?_⟩
  obtain ⟨hu0, huα⟩ := summable_norm_sq_coeff_of_pos hα0 u
  obtain ⟨hv0, hvα⟩ := summable_norm_sq_coeff_of_pos hα0 v
  have hsplit : ∀ w : TauCeti.CircleSobolev (α / 2) ℂ,
      greenEnergyFunctional c α w =
        Real.pi * (c * (∑' n : ℤ, ‖w.coeff n‖ ^ 2) +
          ∑' n : ℤ, |(n : ℝ)| ^ α * ‖w.coeff n‖ ^ 2) := by
    intro w
    obtain ⟨hw0, hwα⟩ := summable_norm_sq_coeff_of_pos hα0 w
    rw [greenEnergyFunctional_def]
    congr 1
    rw [← tsum_mul_left, ← (hw0.mul_left c).tsum_add hwα]
    exact tsum_congr fun _ ↦ by ring
  rw [hsplit v, hsplit u, hL2]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hsemi) Real.pi_pos.le

private lemma hasSum_sq_fourierCoeff_lift {g : ℝ → ℝ} (hg : Continuous g)
    (hper : Function.Periodic g (2 * Real.pi)) :
    HasSum (fun n : ℤ ↦ ‖fourierCoeff (MeasureTheory.periodicLiftComplex hg hper) n‖ ^ 2)
      ((2 * Real.pi)⁻¹ * ∫ x in Set.Icc (-Real.pi) Real.pi, (g x) ^ 2) := by
  set G := MeasureTheory.periodicLiftComplex hg hper
  have hL2 := hasSum_sq_fourierCoeff
    (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ G)
  simp_rw [fourierCoeff_toLp] at hL2
  convert hL2 using 1
  have hpre := AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi)
    (fun z : AddCircle (2 * Real.pi) ↦ ‖G z‖ ^ 2)
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, AddCircle.volume_eq_smul_haarAddCircle,
    integral_smul_measure, ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul] at hpre
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hint : (∫ x in (-Real.pi)..Real.pi, ‖G (x : AddCircle (2 * Real.pi))‖ ^ 2) =
      ∫ x in Set.Icc (-Real.pi) Real.pi, (g x) ^ 2 := by
    rw [intervalIntegral.integral_of_le hle, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
    rw [MeasureTheory.periodicLiftComplex_coe, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [← hint, hpre]
  have hae : (∫ x : AddCircle (2 * Real.pi), ‖G x‖ ^ 2 ∂AddCircle.haarAddCircle) =
      ∫ t : AddCircle (2 * Real.pi),
        ‖(ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ G) t‖ ^ 2
        ∂AddCircle.haarAddCircle :=
    (integral_congr_ae
      ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle G).fun_comp
        (fun w : ℂ ↦ ‖w‖ ^ 2))).symm
  rw [← hae]
  field_simp [Real.pi_ne_zero]

private lemma l2_tsum_symmRearr_green_four :
    let hc : (0 : ℝ) < 81 / 4 := by norm_num
    let hα1 : (1 : ℝ) < 4 := by norm_num
    let u := greenCircleSobolev hc hα1
    let f : ℝ → ℝ := fun x ↦
      (TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) u
        (x : AddCircle (2 * Real.pi))).re
    let hf : Continuous f := Complex.continuous_re.comp
      ((TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) u).continuous.comp
        QuotientAddGroup.continuous_mk)
    let fs := MeasureTheory.periodicLiftComplex
      (MeasureTheory.periodicSymmRearr_continuous hf)
      (MeasureTheory.periodicSymmRearr_periodic f)
    Summable (fun n : ℤ ↦ ‖fourierCoeff fs n‖ ^ 2) ∧
    (∑' n : ℤ, ‖fourierCoeff fs n‖ ^ 2) = ∑' n : ℤ, ‖u.coeff n‖ ^ 2 := by
  have hc : (0 : ℝ) < 81 / 4 := by norm_num
  have hα1 : (1 : ℝ) < 4 := by norm_num
  set u := greenCircleSobolev hc hα1
  have hreal_u := (toContinuousMap_greenCircleSobolev hc hα1).2.1
  set f : ℝ → ℝ := fun x ↦
    (TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) u
      (x : AddCircle (2 * Real.pi))).re
  have hf_eq : f = greenPeriodic (81 / 4) 4 := by
    ext x
    dsimp only [f]
    rw [(toContinuousMap_greenCircleSobolev hc hα1).1 x, Complex.ofReal_re]
  have hf : Continuous f := Complex.continuous_re.comp
    ((TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) u).continuous.comp
      QuotientAddGroup.continuous_mk)
  have hper_f : Function.Periodic f (2 * Real.pi) := by
    rw [hf_eq]; exact greenPeriodic_periodic (81 / 4) 4
  have hU_eq : MeasureTheory.periodicLiftComplex hf hper_f =
      TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) u := by
    ext z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    apply Complex.ext
    · rw [MeasureTheory.periodicLiftComplex_coe, Complex.ofReal_re]
    · rw [MeasureTheory.periodicLiftComplex_coe, Complex.ofReal_im, hreal_u]
  have hfc_u : ∀ n : ℤ, fourierCoeff (MeasureTheory.periodicLiftComplex hf hper_f) n = u.coeff n :=
    fun n ↦ by
      rw [hU_eq]
      exact TauCeti.CircleSobolev.fourierCoeff_toContinuousMap (2 * Real.pi) (by linarith) u n
  have hp_u := hasSum_sq_fourierCoeff_lift hf hper_f
  have hp_fs := hasSum_sq_fourierCoeff_lift
    (MeasureTheory.periodicSymmRearr_continuous hf) (MeasureTheory.periodicSymmRearr_periodic f)
  simp_rw [hfc_u] at hp_u
  refine ⟨hp_fs.summable, ?_⟩
  change (∑' n : ℤ, ‖fourierCoeff (MeasureTheory.periodicLiftComplex
    (MeasureTheory.periodicSymmRearr_continuous hf)
    (MeasureTheory.periodicSymmRearr_periodic f)) n‖ ^ 2) = _
  rw [hp_fs.tsum_eq, hp_u.tsum_eq, MeasureTheory.integral_sq_periodicSymmRearr hf]

private lemma false_of_homogeneous_polyaSzego_four
    (h4 :
      let hc : (0 : ℝ) < 81 / 4 := by norm_num
      let hα1 : (1 : ℝ) < 4 := by norm_num
      let u := greenCircleSobolev hc hα1
      let f : ℝ → ℝ := fun x ↦
        (TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) u
          (x : AddCircle (2 * Real.pi))).re
      let hf : Continuous f := Complex.continuous_re.comp
        ((TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) u).continuous.comp
          QuotientAddGroup.continuous_mk)
      let fs := MeasureTheory.periodicLiftComplex
        (MeasureTheory.periodicSymmRearr_continuous hf)
        (MeasureTheory.periodicSymmRearr_periodic f)
      (∑' n : ℤ, ENNReal.ofReal (|(n : ℝ)| ^ (4 : ℝ) * ‖fourierCoeff fs n‖ ^ 2)) ≤
        ∑' n : ℤ, ENNReal.ofReal (|(n : ℝ)| ^ (4 : ℝ) * ‖u.coeff n‖ ^ 2)) :
    False := by
  have hc : (0 : ℝ) < 81 / 4 := by norm_num
  have hα1 : (1 : ℝ) < 4 := by norm_num
  have hα0 : (0 : ℝ) < 4 := by norm_num
  set u := greenCircleSobolev hc hα1
  dsimp only at h4
  set f : ℝ → ℝ := fun x ↦
    (TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) u
      (x : AddCircle (2 * Real.pi))).re
  have hf_eq : f = greenPeriodic (81 / 4) 4 := by
    ext x
    dsimp only [f]
    rw [(toContinuousMap_greenCircleSobolev hc hα1).1 x, Complex.ofReal_re]
  have hf : Continuous f := Complex.continuous_re.comp
    ((TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) u).continuous.comp
      QuotientAddGroup.continuous_mk)
  set fs := MeasureTheory.periodicLiftComplex
    (MeasureTheory.periodicSymmRearr_continuous hf)
    (MeasureTheory.periodicSymmRearr_periodic f)
  obtain ⟨hu0, hu4⟩ := summable_norm_sq_coeff_of_pos hα0 u
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hu4] at h4
  have hlt_top : (∑' n : ℤ, ENNReal.ofReal (|(n : ℝ)| ^ (4 : ℝ) * ‖fourierCoeff fs n‖ ^ 2)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h4
  have hfs4_sum : Summable (fun n : ℤ ↦ |(n : ℝ)| ^ (4 : ℝ) * ‖fourierCoeff fs n‖ ^ 2) := by
    have hnn : ∀ n : ℤ, 0 ≤ |(n : ℝ)| ^ (4 : ℝ) * ‖fourierCoeff fs n‖ ^ 2 :=
      fun _ ↦ by positivity
    let B : ℝ :=
      (∑' n : ℤ, ENNReal.ofReal (|(n : ℝ)| ^ (4 : ℝ) * ‖fourierCoeff fs n‖ ^ 2)).toReal
    refine summable_of_sum_le (c := B) hnn fun s ↦ ?_
    have hle_s : ENNReal.ofReal
        (∑ n ∈ s, |(n : ℝ)| ^ (4 : ℝ) * ‖fourierCoeff fs n‖ ^ 2) ≤
        ∑' n : ℤ, ENNReal.ofReal (|(n : ℝ)| ^ (4 : ℝ) * ‖fourierCoeff fs n‖ ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hnn n]
      exact sum_le_tsum s
    have htr := ENNReal.toReal_mono hlt_top hle_s
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun n _ ↦ hnn n)] at htr
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hfs4_sum] at h4
  have hsemi_le : (∑' n : ℤ, |(n : ℝ)| ^ (4 : ℝ) * ‖fourierCoeff fs n‖ ^ 2) ≤
      ∑' n : ℤ, |(n : ℝ)| ^ (4 : ℝ) * ‖u.coeff n‖ ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun _ ↦ by positivity)).mp h4
  obtain ⟨hfs2_sum, hL2_eq⟩ := l2_tsum_symmRearr_green_four
  have hv_mem : Memℓp
      (fun n : ℤ ↦ TauCeti.CircleSobolev.weight ((4 : ℝ) / 2) n • fourierCoeff fs n) 2 := by
    rw [TauCeti.CircleSobolev.memℓp_weight_smul_iff]
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
      ((hfs2_sum.add hfs4_sum).mul_left 16)
    rw [mul_pow, TauCeti.CircleSobolev.weight_def,
      ← Real.rpow_natCast ((1 + |(n : ℝ)|) ^ ((4 : ℝ) / 2)) 2,
      ← Real.rpow_mul (by positivity : 0 ≤ 1 + |(n : ℝ)|),
      show (4 : ℝ) / 2 * (2 : ℕ) = (4 : ℝ) by push_cast; ring]
    have h1n : (1 + |(n : ℝ)|) ^ (4 : ℝ) ≤ 16 * (1 + |(n : ℝ)| ^ (4 : ℝ)) := by
      by_cases h1 : |(n : ℝ)| ≤ 1
      · calc (1 + |(n : ℝ)|) ^ (4 : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ) :=
              Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
          _ = 16 := by norm_num
          _ ≤ 16 * (1 + |(n : ℝ)| ^ (4 : ℝ)) := by
              nlinarith [Real.rpow_nonneg (abs_nonneg (n : ℝ)) (4 : ℝ)]
      · push Not at h1
        calc (1 + |(n : ℝ)|) ^ (4 : ℝ) ≤ (2 * |(n : ℝ)|) ^ (4 : ℝ) :=
              Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
          _ = 16 * |(n : ℝ)| ^ (4 : ℝ) := by
              rw [Real.mul_rpow two_pos.le (abs_nonneg _)]; norm_num
          _ ≤ 16 * (1 + |(n : ℝ)| ^ (4 : ℝ)) := by linarith
    calc (1 + |(n : ℝ)|) ^ (4 : ℝ) * ‖fourierCoeff fs n‖ ^ 2
        ≤ (16 * (1 + |(n : ℝ)| ^ (4 : ℝ))) * ‖fourierCoeff fs n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1n (sq_nonneg _)
      _ = 16 * (‖fourierCoeff fs n‖ ^ 2 + |(n : ℝ)| ^ (4 : ℝ) * ‖fourierCoeff fs n‖ ^ 2) := by ring
  let v : TauCeti.CircleSobolev ((4 : ℝ) / 2) ℂ := ⟨fourierCoeff fs, hv_mem⟩
  have hv_cont_eq : TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num) v = fs := by
    have hfc_v : fourierCoeff
        (TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num) v) =
        fourierCoeff fs := by
      ext n
      exact TauCeti.CircleSobolev.fourierCoeff_toContinuousMap (2 * Real.pi) (by norm_num) v n
    have hsum_fs : Summable (fourierCoeff fs) :=
      (TauCeti.CircleSobolev.summable_norm_coeff (by norm_num) v).of_norm
    have h1 := hasSum_fourier_series_of_summable (f := fs) hsum_fs
    have h2 := hasSum_fourier_series_of_summable
      (f := TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num) v)
      (by rwa [hfc_v])
    simp_rw [hfc_v] at h2
    exact h2.unique h1
  have hv0_eq : (TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) v 0).re =
      (TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) u 0).re := by
    have hzero : (0 : AddCircle (2 * Real.pi)) = ((0 : ℝ) : AddCircle (2 * Real.pi)) := by
      rw [← QuotientAddGroup.mk_zero]
    rw [hv_cont_eq, hzero, MeasureTheory.periodicLiftComplex_coe, Complex.ofReal_re, hf_eq,
      (variational_minimizer_greenCircleSobolev hc hα1).2.2.2.2.2,
      ← hzero, (toContinuousMap_greenCircleSobolev hc hα1).2.2]
  have hE_le : greenEnergyFunctional (81 / 4) 4 v ≤ greenEnergyFunctional (81 / 4) 4 u := by
    have hsplit : ∀ w : TauCeti.CircleSobolev ((4 : ℝ) / 2) ℂ,
        greenEnergyFunctional (81 / 4) 4 w =
          Real.pi * ((81 / 4) * (∑' n : ℤ, ‖w.coeff n‖ ^ 2) +
            ∑' n : ℤ, |(n : ℝ)| ^ (4 : ℝ) * ‖w.coeff n‖ ^ 2) := by
      intro w
      obtain ⟨hw0, hw4⟩ := summable_norm_sq_coeff_of_pos hα0 w
      rw [greenEnergyFunctional_def]
      congr 1
      rw [← tsum_mul_left, ← (hw0.mul_left (81 / 4)).tsum_add hw4]
      exact tsum_congr fun _ ↦ by ring
    rw [hsplit v, hsplit u]
    change Real.pi * ((81 / 4) * (∑' n : ℤ, ‖fourierCoeff fs n‖ ^ 2) +
        ∑' n : ℤ, |(n : ℝ)| ^ (4 : ℝ) * ‖fourierCoeff fs n‖ ^ 2) ≤ _
    rw [hL2_eq]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hsemi_le) Real.pi_pos.le
  have hobj_le : greenVariationalObjective (81 / 4) hα1 v ≤
      greenVariationalObjective (81 / 4) hα1 u := by
    rw [greenVariationalObjective_def, greenVariationalObjective_def, hv0_eq]
    linarith
  have hv_eq_u : v = u := (variational_minimizer_greenCircleSobolev hc hα1).2.2.1 v hobj_le
  have hrearr_eq : ∀ x : ℝ,
      MeasureTheory.periodicSymmRearr (greenPeriodic (81 / 4) 4) x =
        greenPeriodic (81 / 4) 4 x := by
    intro x
    have h := congrArg (fun w ↦
      (TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num) w
        (x : AddCircle (2 * Real.pi))).re) hv_eq_u
    rw [hv_cont_eq, MeasureTheory.periodicLiftComplex_coe, Complex.ofReal_re, hf_eq,
      (toContinuousMap_greenCircleSobolev hc hα1).1 x, Complex.ofReal_re] at h
    exact h
  have hcomp_g : IsCompact (greenPeriodic (81 / 4) 4 '' Set.Icc (-Real.pi) Real.pi) :=
    isCompact_Icc.image (continuous_greenPeriodic_of_one_lt hc hα1)
  have hanti_g : AntitoneOn (greenPeriodic (81 / 4) 4) (Set.Icc 0 Real.pi) := by
    have h := MeasureTheory.periodicSymmRearr_antitoneOn (greenPeriodic (81 / 4) 4)
      hcomp_g.bddBelow hcomp_g.bddAbove
    simpa only [funext hrearr_eq] using h
  have hx₀ : 5 * Real.pi / 6 ∈ Set.Ioo 0 Real.pi :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hderiv_le : deriv (greenPeriodic (81 / 4) 4) (5 * Real.pi / 6) ≤ 0 := by
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx₀.1 hx₀.2)]
    exact hanti_g.derivWithin_nonpos
  linarith [deriv_greenPeriodic_four_pos_counterexample]

/-- **Statement discrepancy disproof (`GreenFunction.tex` Lemma 4.1, L606–612)**: the literal
quantifier "For every $\alpha > 1$ and every $f \in H^{\alpha/2}_{\mathrm{per}}(\mathbb{T})$"
(omitting $\alpha \le 2$) is **false**: at $\alpha = 4 > 2$ and $c = 81 / 4$, if the fractional
Pólya–Szegő inequality held for $G_{\mathbb{T}}(81/4, 4, \cdot) \in H^2_{\mathrm{per}}(\mathbb{T})$,
the unique variational minimization of `variational_minimizer_greenCircleSobolev` would force
$G_{\mathbb{T}}(81/4, 4, \cdot)$ to be antitone on $[0, \pi]$, contradicting
`deriv_greenPeriodic_four_pos_counterexample` ($G_{\mathbb{T}}'(81/4, 4, 5\pi/6) > 0$). -/
theorem not_lem_4_1_as_printed :
    ¬ (∀ (α : ℝ) (hα1 : 1 < α) (u : TauCeti.CircleSobolev (α / 2) ℂ),
      (∀ z : AddCircle (2 * Real.pi),
        (TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) u z).im = 0) →
      let f : ℝ → ℝ := fun x ↦
        (TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) u
          (x : AddCircle (2 * Real.pi))).re
      let hf : Continuous f := Complex.continuous_re.comp
        ((TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) u).continuous.comp
          QuotientAddGroup.continuous_mk)
      let fs := MeasureTheory.periodicLiftComplex
        (MeasureTheory.periodicSymmRearr_continuous hf)
        (MeasureTheory.periodicSymmRearr_periodic f)
      (∑' n : ℤ, ENNReal.ofReal (|(n : ℝ)| ^ α * ‖fourierCoeff fs n‖ ^ 2)) ≤
        ∑' n : ℤ, ENNReal.ofReal (|(n : ℝ)| ^ α * ‖u.coeff n‖ ^ 2)) := by
  intro hall
  have hc : (0 : ℝ) < 81 / 4 := by norm_num
  have hα1 : (1 : ℝ) < 4 := by norm_num
  exact false_of_homogeneous_polyaSzego_four
    (hall 4 hα1 (greenCircleSobolev hc hα1) (toContinuousMap_greenCircleSobolev hc hα1).2.1)

/-- **Statement discrepancy (inhomogeneous) disproof (`GreenFunction.tex` Lemma 4.1, L606–612)**:
the printed inhomogeneous $H^{\alpha/2}_{\mathrm{per}}(\mathbb{T})$ norm inequality
$\|\tilde{f}\|_{H^{\alpha/2}}^2 \le \|f\|_{H^{\alpha/2}}^2$ for all $\alpha > 1$ is likewise
**false** at $\alpha = 4, c = 81 / 4$, following from `l2_tsum_symmRearr_green_four` ($L^2$ norm
preservation) and `false_of_homogeneous_polyaSzego_four`. -/
theorem not_lem_4_1_inhomogeneous_as_printed :
    ¬ (∀ (α : ℝ) (hα1 : 1 < α) (u : TauCeti.CircleSobolev (α / 2) ℂ),
      (∀ z : AddCircle (2 * Real.pi),
        (TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) u z).im = 0) →
      let f : ℝ → ℝ := fun x ↦
        (TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) u
          (x : AddCircle (2 * Real.pi))).re
      let hf : Continuous f := Complex.continuous_re.comp
        ((TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) u).continuous.comp
          QuotientAddGroup.continuous_mk)
      let fs := MeasureTheory.periodicLiftComplex
        (MeasureTheory.periodicSymmRearr_continuous hf)
        (MeasureTheory.periodicSymmRearr_periodic f)
      (∑' n : ℤ, ENNReal.ofReal ((1 + |(n : ℝ)| ^ α) * ‖fourierCoeff fs n‖ ^ 2)) ≤
        ∑' n : ℤ, ENNReal.ofReal ((1 + |(n : ℝ)| ^ α) * ‖u.coeff n‖ ^ 2)) := by
  intro hall
  have hc : (0 : ℝ) < 81 / 4 := by norm_num
  have hα1 : (1 : ℝ) < 4 := by norm_num
  set u := greenCircleSobolev hc hα1
  have h4 := hall 4 hα1 u (toContinuousMap_greenCircleSobolev hc hα1).2.1
  dsimp only at h4
  set f : ℝ → ℝ := fun x ↦
    (TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) u
      (x : AddCircle (2 * Real.pi))).re
  have hf : Continuous f := Complex.continuous_re.comp
    ((TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) u).continuous.comp
      QuotientAddGroup.continuous_mk)
  set fs := MeasureTheory.periodicLiftComplex
    (MeasureTheory.periodicSymmRearr_continuous hf)
    (MeasureTheory.periodicSymmRearr_periodic f)
  obtain ⟨hfs2_sum, hL2_eq⟩ := l2_tsum_symmRearr_green_four
  have hsplit_fs :
      (∑' n : ℤ, ENNReal.ofReal ((1 + |(n : ℝ)| ^ (4 : ℝ)) * ‖fourierCoeff fs n‖ ^ 2)) =
        (∑' n : ℤ, ENNReal.ofReal (‖fourierCoeff fs n‖ ^ 2)) +
          ∑' n : ℤ, ENNReal.ofReal (|(n : ℝ)| ^ (4 : ℝ) * ‖fourierCoeff fs n‖ ^ 2) := by
    rw [← tsum_add]
    refine tsum_congr fun n ↦ ?_
    rw [add_mul, one_mul, ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
  have hsplit_u :
      (∑' n : ℤ, ENNReal.ofReal ((1 + |(n : ℝ)| ^ (4 : ℝ)) * ‖u.coeff n‖ ^ 2)) =
        (∑' n : ℤ, ENNReal.ofReal (‖u.coeff n‖ ^ 2)) +
          ∑' n : ℤ, ENNReal.ofReal (|(n : ℝ)| ^ (4 : ℝ) * ‖u.coeff n‖ ^ 2) := by
    rw [← tsum_add]
    refine tsum_congr fun n ↦ ?_
    rw [add_mul, one_mul, ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
  rw [hsplit_fs, hsplit_u] at h4
  have hu2_sum : Summable (fun n : ℤ ↦ ‖u.coeff n‖ ^ 2) :=
    (summable_norm_sq_coeff_of_pos (by norm_num : (0 : ℝ) < 4) u).1
  have hL2_enn :
      (∑' n : ℤ, ENNReal.ofReal (‖fourierCoeff fs n‖ ^ 2)) =
        ∑' n : ℤ, ENNReal.ofReal (‖u.coeff n‖ ^ 2) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hfs2_sum,
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hu2_sum, hL2_eq]
  have hL2_ne_top : (∑' n : ℤ, ENNReal.ofReal (‖u.coeff n‖ ^ 2)) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hu2_sum]
    exact ENNReal.ofReal_ne_top
  rw [hL2_enn] at h4
  exact false_of_homogeneous_polyaSzego_four ((ENNReal.add_le_add_iff_left hL2_ne_top).mp h4)

/-! ### Proposition 4.3 (`\label{prop-5}`) and Theorem 1 (`\label{main}`) -/

/-- Monotonicity and rearrangement fixed-point theorem for all $\alpha \in (1, 2]$ (covering both
Proposition 4.3 for $\alpha \in (1, 2)$ and the critical endpoint $\alpha = 2$). -/
theorem prop_4_3_le_two {c α : ℝ} (hc : 0 < c) (hα1 : 1 < α) (hα2 : α ≤ 2) :
    (∀ x : ℝ, MeasureTheory.periodicSymmRearr (greenPeriodic c α) x = greenPeriodic c α x) ∧
    AntitoneOn (greenPeriodic c α) (Set.Icc 0 Real.pi) ∧
    (∀ x ∈ Set.Ioo 0 Real.pi,
      DifferentiableAt ℝ (greenPeriodic c α) x ∧ deriv (greenPeriodic c α) x ≤ 0) := by
  have hα0 : 0 < α := by linarith
  set g := greenCircleSobolev hc hα1
  have hreal_g := (toContinuousMap_greenCircleSobolev hc hα1).2.1
  set v := MeasureTheory.symmRearrCircleSobolev hα1 hα2 g
  have hE_le := (lem_4_1_repaired hα1 hα2 g hreal_g).2 c hc
  have hf_eq : (fun y : ℝ ↦
      (TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) g
        (y : AddCircle (2 * Real.pi))).re) = greenPeriodic c α := by
    ext y
    rw [(toContinuousMap_greenCircleSobolev hc hα1).1 y, Complex.ofReal_re]
  have hv0_eq : (TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) v 0).re =
      (TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) g 0).re := by
    have hzero : (0 : AddCircle (2 * Real.pi)) = ((0 : ℝ) : AddCircle (2 * Real.pi)) := by
      rw [← QuotientAddGroup.mk_zero]
    rw [hzero, MeasureTheory.toContinuousMap_symmRearrCircleSobolev hα1 hα2 g 0,
      hf_eq, Complex.ofReal_re, (variational_minimizer_greenCircleSobolev hc hα1).2.2.2.2.2,
      ← hzero, (toContinuousMap_greenCircleSobolev hc hα1).2.2]
  have hobj_le : greenVariationalObjective c hα1 v ≤ greenVariationalObjective c hα1 g := by
    rw [greenVariationalObjective_def, greenVariationalObjective_def, hv0_eq]
    linarith
  have hv_eq_g : v = g := (variational_minimizer_greenCircleSobolev hc hα1).2.2.1 v hobj_le
  have hrearr : ∀ x : ℝ,
      MeasureTheory.periodicSymmRearr (greenPeriodic c α) x = greenPeriodic c α x := by
    intro x
    have h := congrArg (fun w ↦
      (TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by linarith) w
        (x : AddCircle (2 * Real.pi))).re) hv_eq_g
    rw [MeasureTheory.toContinuousMap_symmRearrCircleSobolev hα1 hα2 g x, hf_eq,
      Complex.ofReal_re, (toContinuousMap_greenCircleSobolev hc hα1).1 x, Complex.ofReal_re] at h
    exact h
  have hcomp : IsCompact (greenPeriodic c α '' Set.Icc (-Real.pi) Real.pi) :=
    isCompact_Icc.image (continuous_greenPeriodic_of_one_lt hc hα1)
  have hanti : AntitoneOn (greenPeriodic c α) (Set.Icc 0 Real.pi) := by
    have h := MeasureTheory.periodicSymmRearr_antitoneOn (greenPeriodic c α)
      hcomp.bddBelow hcomp.bddAbove
    simpa only [funext hrearr] using h
  refine ⟨hrearr, hanti, fun x hx ↦ ?_⟩
  have hx2 : x ∈ Set.Ioo 0 (2 * Real.pi) := ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩
  refine ⟨(hasDerivAt_greenPeriodic_Ioo hc hα0 hα2 hx2).2.differentiableAt, ?_⟩
  rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
  exact hanti.derivWithin_nonpos

/-- **Proposition 4.3 (`\label{prop-5}`, `GreenFunction.tex` L554–558)**: for every $c > 0$ and
every $\alpha \in (1, 2)$, $G_{\mathbb{T}}(c, \alpha, \cdot)$ coincides everywhere with its
symmetric decreasing rearrangement, is antitone on $[0, \pi]$, and is differentiable on $(0, \pi)$
with $G_{\mathbb{T}}'(c, \alpha, x) \le 0$ for every $x \in (0, \pi)$. -/
theorem prop_4_3 {c α : ℝ} (hc : 0 < c) (hα1 : 1 < α) (hα2 : α < 2) :
    (∀ x : ℝ, MeasureTheory.periodicSymmRearr (greenPeriodic c α) x = greenPeriodic c α x) ∧
    AntitoneOn (greenPeriodic c α) (Set.Icc 0 Real.pi) ∧
    (∀ x ∈ Set.Ioo 0 Real.pi,
      DifferentiableAt ℝ (greenPeriodic c α) x ∧ deriv (greenPeriodic c α) x ≤ 0) :=
  prop_4_3_le_two hc hα1 hα2.le

/-- **Theorem 1 (`\label{main}`, `GreenFunction.tex` L142–146)**: for every $c > 0$ and every
$\alpha \in (0, 2]$, the periodic Green's function $G_{\mathbb{T}}(c, \alpha, \cdot)$ is:
1. Even (`greenPeriodic c α (-x) = greenPeriodic c α x`) and $2\pi$-periodic;
2. Strictly positive on $\mathbb{T} \setminus \{0\}$ (`∀ x ∈ [-π, π], x ≠ 0 → 0 < G_T(x)`), with
   $\lim_{x \to 0, x \neq 0} G_{\mathbb{T}}(c, \alpha, x) = +\infty$ when $\alpha \in (0, 1]$ and
   continuity plus strict positivity everywhere on $\mathbb{R}$ (including $x = 0$) when
   $\alpha \in (1, 2]$;
3. Monotonically decreasing (`AntitoneOn`) on $(0, \pi]$ and differentiable on $(0, \pi)$ with
   $G_{\mathbb{T}}'(c, \alpha, x) \le 0$ for every $x \in (0, \pi)$. -/
theorem thm_main {c α : ℝ} (hc : 0 < c) (hα0 : 0 < α) (hα2 : α ≤ 2) :
    (∀ x : ℝ, greenPeriodic c α (-x) = greenPeriodic c α x) ∧
    Function.Periodic (greenPeriodic c α) (2 * Real.pi) ∧
    (∀ x ∈ Set.Icc (-Real.pi) Real.pi, x ≠ 0 → 0 < greenPeriodic c α x) ∧
    (α ≤ 1 → Tendsto (greenPeriodic c α) (𝓝[≠] 0) atTop) ∧
    (1 < α → Continuous (greenPeriodic c α) ∧ ∀ x : ℝ, 0 < greenPeriodic c α x) ∧
    AntitoneOn (greenPeriodic c α) (Set.Ioc 0 Real.pi) ∧
    (∀ x ∈ Set.Ioo 0 Real.pi,
      DifferentiableAt ℝ (greenPeriodic c α) x ∧ deriv (greenPeriodic c α) x ≤ 0) := by
  have hg_pi_pos : 0 < greenPeriodic c α Real.pi := by
    rcases lt_or_eq_of_le hα2 with hlt2 | rfl
    · exact (prop_4_1 hc hα0 hlt2).2.2
    · exact (greenPeriodic_two_pi hc).2.2
  have hanti_ioc : AntitoneOn (greenPeriodic c α) (Set.Ioc 0 Real.pi) := by
    rcases le_or_gt α 1 with hle1 | hgt1
    · exact (prop_4_2 hc hα0 hle1).2.antitoneOn
    · exact (prop_4_3_le_two hc hgt1 hα2).2.1.mono Set.Ioc_subset_Icc_self
  have hderiv : ∀ x ∈ Set.Ioo 0 Real.pi,
      DifferentiableAt ℝ (greenPeriodic c α) x ∧ deriv (greenPeriodic c α) x ≤ 0 := by
    rcases le_or_gt α 1 with hle1 | hgt1
    · intro x hx
      obtain ⟨hd, hneg⟩ := (prop_4_2 hc hα0 hle1).1 x hx
      exact ⟨hd, hneg.le⟩
    · exact (prop_4_3_le_two hc hgt1 hα2).2.2
  have hpos_ne : ∀ x ∈ Set.Icc (-Real.pi) Real.pi, x ≠ 0 → 0 < greenPeriodic c α x := by
    intro x hx hx0
    have habs_mem : |x| ∈ Set.Ioc 0 Real.pi := ⟨abs_pos.mpr hx0, abs_le.mpr hx⟩
    have hev : greenPeriodic c α x = greenPeriodic c α |x| := by
      rcases le_or_gt 0 x with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_neg h0, greenPeriodic_neg]
    rw [hev]
    exact lt_of_lt_of_le hg_pi_pos (hanti_ioc habs_mem ⟨Real.pi_pos, le_rfl⟩ habs_mem.2)
  refine ⟨greenPeriodic_neg c α,
    greenPeriodic_periodic c α,
    hpos_ne,
    fun hle1 ↦ tendsto_greenPeriodic_nhdsWithin_zero_atTop hc hα0 hle1,
    fun hgt1 ↦ ⟨continuous_greenPeriodic_of_one_lt hc hgt1, fun x ↦ ?_⟩,
    hanti_ioc,
    hderiv⟩
  have hanti_icc := (prop_4_3_le_two hc hgt1 hα2).2.1
  rw [MeasureTheory.even_periodic_eq_arccos_cos
    (greenPeriodic_periodic c α) (greenPeriodic_neg c α) x]
  have harc : Real.arccos (Real.cos x) ∈ Set.Icc 0 Real.pi :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  exact lt_of_lt_of_le hg_pi_pos (hanti_icc harc ⟨Real.pi_pos.le, le_rfl⟩ harc.2)

/-! ### Concrete Non-Vacuity Witnesses Across Sub-Regimes $\alpha = 1/2, 3/2, 2$ -/

/-- Concrete witness of Theorem 1 in the subcritical regime $\alpha = 1 / 2 \in (0, 1]$, $c = 1$:
$G_{\mathbb{T}}(1, 1/2, \pi) > 0$, $G_{\mathbb{T}}'(1, 1/2, \pi / 2) < 0$, and
$\lim_{x \to 0, x \neq 0} G_{\mathbb{T}}(1, 1/2, x) = +\infty$. -/
theorem witness_thm_main_half :
    0 < greenPeriodic 1 (1 / 2) Real.pi ∧
    deriv (greenPeriodic 1 (1 / 2)) (Real.pi / 2) < 0 ∧
    Tendsto (greenPeriodic 1 (1 / 2)) (𝓝[≠] 0) atTop :=
  ⟨(prop_4_1 zero_lt_one (by norm_num) (by norm_num)).2.2,
   ((prop_4_2 zero_lt_one (by norm_num) (by norm_num)).1 (Real.pi / 2)
     ⟨by positivity, by linarith [Real.pi_pos]⟩).2,
   tendsto_greenPeriodic_nhdsWithin_zero_atTop zero_lt_one (by norm_num) (by norm_num)⟩

/-- Concrete witness of Theorem 1 and Proposition 4.3 in the variational regime
$\alpha = 3 / 2 \in (1, 2)$, $c = 1$: $G_{\mathbb{T}}(1, 3/2, \cdot)$ is everywhere strictly
positive on $\mathbb{R}$ and differentiable with nonpositive derivative on $(0, \pi)$. -/
theorem witness_thm_main_three_halves :
    (∀ x : ℝ, 0 < greenPeriodic 1 (3 / 2) x) ∧
    (∀ x ∈ Set.Ioo 0 Real.pi,
      DifferentiableAt ℝ (greenPeriodic 1 (3 / 2)) x ∧
      deriv (greenPeriodic 1 (3 / 2)) x ≤ 0) :=
  ⟨((thm_main zero_lt_one (by norm_num) (by norm_num)).2.2.2.2.1 (by norm_num)).2,
   (prop_4_3 zero_lt_one (by norm_num) (by norm_num)).2.2⟩

/-- Concrete witness of Theorem 1 and Proposition A.1 at the critical endpoint $\alpha = 2$,
$c = 1$: $G_{\mathbb{T}}(1, 2, \cdot)$ is everywhere strictly positive on $\mathbb{R}$ with
$G_{\mathbb{T}}'(1, 2, \pi / 2) < 0$. -/
theorem witness_thm_main_two :
    (∀ x : ℝ, 0 < greenPeriodic 1 2 x) ∧
    deriv (greenPeriodic 1 2) (Real.pi / 2) < 0 :=
  ⟨((thm_main zero_lt_one two_pos le_rfl).2.2.2.2.1 one_lt_two).2,
   (prop_appendix_a zero_lt_one).2.2.2 (Real.pi / 2)
     ⟨by positivity, by linarith [Real.pi_pos]⟩⟩

end Papers.arxiv_2101_02269

