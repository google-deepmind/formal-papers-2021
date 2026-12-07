module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R B Paris, "The asymptotic expansion of a
   Mathieu-exponential series", arXiv:2111.09623 (v2), https://arxiv.org/abs/2111.09623. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09623.BesselSums

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2111_09623.BesselSumsPolar
import Papers.arxiv_2111_09623.PoissonBessel

/-!
# Holomorphy and Poisson–Bessel Integral Identities for Two-Branch Bessel Sums

This module establishes in Lean with standard Lean axioms:

1. Holomorphy on the open right half-plane sector $\Sigma_{\pi / 2} = \{a : |\arg a| < \pi / 2\}$
   of the holomorphic two-branch Bessel sums `besselSumMinusHol` and `besselSumPlusHol` for all
   $\mu, \lambda \in \mathbb{R}$.
2. Exact Poisson–Bessel series-integral identities on $(1, \infty)$ relating `besselSumMinusHol`
   and `besselSumPlusHol` at positive real $a = x > 0$ to hyperbolic integrals for $\mu < 1$.

## Main declarations

* `Papers.arxiv_2111_09623.analyticOnNhd_besselSumMinusHol`,
  `Papers.arxiv_2111_09623.analyticOnNhd_besselSumPlusHol`: holomorphy on $\Sigma_{\pi / 2}$.
* `Papers.arxiv_2111_09623.besselSumMinusHol_ofReal_eq_integral`,
  `Papers.arxiv_2111_09623.besselSumPlusHol_ofReal_eq_integral`: exact integral representations
  of the two-branch Bessel sums for $\mu < 1$ and $x > 0$.

## Source correspondence

* `main.tex` (`arXiv:2111.09623v2`), Sections 2.2 and 3
  (``, lines 253–264, 279, 336–342, 356).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real

namespace Papers.arxiv_2111_09623

private lemma norm_besselKSlit_div_cpow_uniform {μ : ℝ} {X : ℂ} (hX : 1 ≤ X.re) :
    ‖besselKSlit (1 / 2 - μ) X / X ^ ((1 / 2 - μ : ℝ) : ℂ)‖ ≤
      Real.sqrt (2 * Real.pi) * Real.exp ((1 / 2 - μ) ^ 2 / 2) *
        max 1 (‖X‖ ^ (μ - 1 / 2)) * Real.exp (-X.re) := by
  have hX_pos : 0 < X.re := by linarith
  rw [norm_div, besselKSlit_eq_besselK (1 / 2 - μ) hX_pos, Complex.norm_cpow_real,
    div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg X), show -(1 / 2 - μ) = μ - 1 / 2 by ring]
  have hK := (Complex.norm_besselK_le (1 / 2 - μ) X).trans
    (Real.besselK_le_sqrt_two_mul_pi_div_mul_exp (1 / 2 - μ) hX_pos)
  have hsqrt := Real.sqrt_le_sqrt (div_le_self (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hX)
  have hexp : Real.exp (-X.re + (1 / 2 - μ) ^ 2 / (2 * X.re)) ≤
      Real.exp ((1 / 2 - μ) ^ 2 / 2) * Real.exp (-X.re) := by
    have hdiv := div_le_div_of_nonneg_left (sq_nonneg (1 / 2 - μ)) two_pos
      (by linarith : 2 ≤ 2 * X.re)
    exact (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_add _ _)
  have hpow : ‖X‖ ^ (μ - 1 / 2) ≤ max 1 (‖X‖ ^ (μ - 1 / 2)) := le_max_right _ _
  calc ‖Complex.besselK (1 / 2 - μ) X‖ * ‖X‖ ^ (μ - 1 / 2)
      ≤ (Real.sqrt (2 * Real.pi / X.re) *
          Real.exp (-X.re + (1 / 2 - μ) ^ 2 / (2 * X.re))) * max 1 (‖X‖ ^ (μ - 1 / 2)) := by
        gcongr
    _ ≤ (Real.sqrt (2 * Real.pi) * (Real.exp ((1 / 2 - μ) ^ 2 / 2) * Real.exp (-X.re))) *
          max 1 (‖X‖ ^ (μ - 1 / 2)) := by gcongr
    _ = Real.sqrt (2 * Real.pi) * Real.exp ((1 / 2 - μ) ^ 2 / 2) *
          max 1 (‖X‖ ^ (μ - 1 / 2)) * Real.exp (-X.re) := by ring

private lemma summable_rpow_add_one_mul_exp_neg_of_pos (p c : ℝ) (hc : 0 < c) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ p * Real.exp (-c * (k : ℝ))) := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p (c / 2) (by positivity)
  have ht_nat : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ p * Real.exp (-(c / 2) * ((k : ℝ) + 1)))
      atTop (𝓝 0) :=
    ht.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht_nat.eventually (eventually_le_nhds zero_lt_one))
  rw [← summable_nat_add_iff N]
  have hgeom : Summable (fun k : ℕ ↦ Real.exp c * (Real.exp (-(c / 2))) ^ (k + N)) :=
    ((summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (by linarith))).comp_injective (add_left_injective N)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hgeom
  have hexp : Real.exp (-c * ((k + N : ℕ) : ℝ)) =
      Real.exp c * Real.exp (-(c / 2) * (((k + N : ℕ) : ℝ) + 1)) *
        Real.exp (-(c / 2) * (((k + N : ℕ) : ℝ) + 1)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h1 := hN (k + N) (Nat.le_add_left N k)
  have h2 : Real.exp (-(c / 2) * (((k + N : ℕ) : ℝ) + 1)) ≤
      Real.exp (-(c / 2) * ((k + N : ℕ) : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) (k + N)])
  calc (((k + N : ℕ) : ℝ) + 1) ^ p * Real.exp (-c * ((k + N : ℕ) : ℝ))
      = (Real.exp c * ((((k + N : ℕ) : ℝ) + 1) ^ p *
          Real.exp (-(c / 2) * (((k + N : ℕ) : ℝ) + 1)))) *
          Real.exp (-(c / 2) * (((k + N : ℕ) : ℝ) + 1)) := by rw [hexp]; ring
    _ ≤ (Real.exp c * 1) * Real.exp (-(c / 2) * ((k + N : ℕ) : ℝ)) := by gcongr
    _ = Real.exp c * (Real.exp (-(c / 2))) ^ (k + N) := by
        rw [mul_one, ← Real.exp_nat_mul]; congr 2; ring

private lemma analyticOnNhd_besselSumHol_aux (μ lam : ℝ) (d : ℕ) (hd1 : 1 ≤ d) (hd2 : d ≤ 2) :
    AnalyticOnNhd ℂ
      (fun a : ℂ ↦ (Real.Gamma (1 - μ) : ℂ) /
          ((Real.sqrt Real.pi : ℂ) * (2 : ℂ) ^ ((μ - 1 / 2 : ℝ) : ℂ)) *
          a ^ ((1 - 2 * μ : ℝ) : ℂ) *
        ∑' k : ℕ,
          (Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
            (besselKSlit (1 / 2 - μ)
                (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * a + Complex.I * (lam : ℂ) * a) /
              (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * a + Complex.I * (lam : ℂ) * a) ^
                ((1 / 2 - μ : ℝ) : ℂ)) -
          Complex.I * Complex.exp (Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
            (besselKSlit (1 / 2 - μ)
                (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * a - Complex.I * (lam : ℂ) * a) /
              (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * a - Complex.I * (lam : ℂ) * a) ^
                ((1 / 2 - μ : ℝ) : ℂ))))
      (Complex.openSector (Real.pi / 2)) := by
  let term : ℕ → ℂ → ℂ := fun k w ↦
    Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
      (besselKSlit (1 / 2 - μ)
          (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * w + Complex.I * (lam : ℂ) * w) /
        (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * w + Complex.I * (lam : ℂ) * w) ^
          ((1 / 2 - μ : ℝ) : ℂ)) -
    Complex.I * Complex.exp (Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
      (besselKSlit (1 / 2 - μ)
          (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * w - Complex.I * (lam : ℂ) * w) /
        (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * w - Complex.I * (lam : ℂ) * w) ^
          ((1 / 2 - μ : ℝ) : ℂ))
  have harg_sp : ∀ (k : ℕ) (s : ℝ) (hs : s = 1 ∨ s = -1) {w : ℂ},
      w ∈ Complex.openSector (Real.pi / 2) →
      ((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * w + (s : ℂ) * Complex.I * (lam : ℂ) * w ∈
        Complex.slitPlane := by
    intro k s hs w hw
    have hw_mul : (((((2 * k + d : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) +
        Complex.I * ((s * lam : ℝ) : ℂ)) * w ∈ Complex.slitPlane := by
      have h1 : (((((2 * k + d : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) +
          Complex.I * ((s * lam : ℝ) : ℂ)) ∈ Complex.openSector (Real.pi / 2) := by
        rw [Complex.mem_openSector_pi_div_two_iff]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
          Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero]
        have hk_pos : (0 : ℝ) < ((2 * k + d : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < 2 * k + d)
        positivity
      have hm := Complex.mul_mem_openSector_add h1 hw (by linarith [Real.pi_pos])
      rw [add_halves] at hm
      exact Complex.openSector_subset_slitPlane le_rfl hm
    convert hw_mul using 1
    push_cast; ring
  have hterm_ana : ∀ k : ℕ, AnalyticOnNhd ℂ (term k) (Complex.openSector (Real.pi / 2)) := by
    intro k w hw
    have hsp1 := harg_sp k 1 (Or.inl rfl) hw
    have hsp2 := harg_sp k (-1) (Or.inr rfl) hw
    have hsp1' : ((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * w + Complex.I * (lam : ℂ) * w ∈
        Complex.slitPlane := by simpa using hsp1
    have hsp2' : ((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * w - Complex.I * (lam : ℂ) * w ∈
        Complex.slitPlane := by
      convert hsp2 using 1; simp [sub_eq_add_neg]
    have hf1 : AnalyticAt ℂ
        (fun z : ℂ ↦ ((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * z + Complex.I * (lam : ℂ) * z)
        w :=
      (analyticAt_const.mul analyticAt_id).add (analyticAt_const.mul analyticAt_id)
    have hf2 : AnalyticAt ℂ
        (fun z : ℂ ↦ ((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * z - Complex.I * (lam : ℂ) * z)
        w :=
      (analyticAt_const.mul analyticAt_id).sub (analyticAt_const.mul analyticAt_id)
    have hne1 : (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * w + Complex.I * (lam : ℂ) * w) ^
        ((1 / 2 - μ : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hsp1')]
      exact Complex.exp_ne_zero _
    have hne2 : (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * w - Complex.I * (lam : ℂ) * w) ^
        ((1 / 2 - μ : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hsp2')]
      exact Complex.exp_ne_zero _
    have ha1 : AnalyticAt ℂ (fun z : ℂ ↦ besselKSlit (1 / 2 - μ)
        (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * z + Complex.I * (lam : ℂ) * z)) w :=
      AnalyticAt.comp
        (f := fun z : ℂ ↦ ((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * z + Complex.I * (lam : ℂ) * z)
        (g := besselKSlit (1 / 2 - μ))
        (analyticOnNhd_besselKSlit (1 / 2 - μ) _ hsp1') hf1
    have ha1d := ha1.div (hf1.cpow analyticAt_const hsp1') hne1
    have ha2 : AnalyticAt ℂ (fun z : ℂ ↦ besselKSlit (1 / 2 - μ)
        (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * z - Complex.I * (lam : ℂ) * z)) w :=
      AnalyticAt.comp
        (f := fun z : ℂ ↦ ((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * z - Complex.I * (lam : ℂ) * z)
        (g := besselKSlit (1 / 2 - μ))
        (analyticOnNhd_besselKSlit (1 / 2 - μ) _ hsp2') hf2
    have ha2d := ha2.div (hf2.cpow analyticAt_const hsp2') hne2
    exact (analyticAt_const.mul ha1d).sub (analyticAt_const.mul ha2d)
  have hsum_diff : DifferentiableOn ℂ (fun a : ℂ ↦ ∑' k : ℕ, term k a)
      (Complex.openSector (Real.pi / 2)) := by
    intro a₀ ha₀
    have ha₀_re : 0 < a₀.re := Complex.mem_openSector_pi_div_two_iff.mp ha₀
    let r : ℝ := a₀.re / 4
    have hr : 0 < r := by dsimp [r]; linarith
    let R : ℝ := ‖a₀‖ + r
    have hR : 0 < R := by positivity
    have hcball_sec : ∀ w ∈ Metric.closedBall a₀ r, w ∈ Complex.openSector (Real.pi / 2) := by
      intro w hw
      rw [Complex.mem_openSector_pi_div_two_iff]
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      have hdre : |w.re - a₀.re| ≤ r := (Complex.abs_re_le_norm (w - a₀)).trans hw
      have h1 := (abs_le.mp hdre).1
      dsimp [r] at h1 ⊢; linarith
    have hcball_bounds : ∀ w ∈ Metric.closedBall a₀ r, r ≤ w.re ∧ ‖w‖ ≤ R := fun w hw ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      have hdre : |w.re - a₀.re| ≤ r := (Complex.abs_re_le_norm (w - a₀)).trans hw
      have h1 := (abs_le.mp hdre).1
      have hw_re : r ≤ w.re := by dsimp [r] at h1 ⊢; linarith
      have hw_norm : ‖w‖ ≤ R := by
        have ht := norm_add_le (w - a₀) a₀
        rw [sub_add_cancel] at ht
        dsimp [R]; linarith
      exact ⟨hw_re, hw_norm⟩
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((|lam| * R + 1) / (Real.pi * r))
    let C₁ : ℝ := (2 * Real.pi + |lam|) * R
    have hC₁ : 0 < C₁ := by positivity
    let p : ℝ := max 0 (μ - 1 / 2)
    have hp0 : 0 ≤ p := le_max_left _ _
    let B₁ : ℝ := max 1 (C₁ ^ p)
    let K_const : ℝ := Real.sqrt (2 * Real.pi) * Real.exp ((1 / 2 - μ) ^ 2 / 2)
    let tail : ℕ → ℝ := fun k ↦
      2 * (K_const * B₁ * (((k : ℝ) + 1) ^ p * Real.exp (-(Real.pi * r) * (k : ℝ))))
    have htail_sum : Summable tail :=
      ((summable_rpow_add_one_mul_exp_neg_of_pos p (Real.pi * r) (by positivity)).mul_left
        (K_const * B₁)).mul_left 2
    have hM_fin : ∀ k : ℕ, ∃ M : ℝ, ∀ w ∈ Metric.closedBall a₀ r, ‖term k w‖ ≤ M := fun k ↦ by
      have hcont_term : ContinuousOn (term k) (Metric.closedBall a₀ r) := fun w hw ↦
        (hterm_ana k w (hcball_sec w hw)).differentiableAt.continuousAt.continuousWithinAt
      have hcont : ContinuousOn (fun w : ℂ ↦ ‖term k w‖) (Metric.closedBall a₀ r) :=
        hcont_term.norm
      obtain ⟨w₀, _, hw₀⟩ := (isCompact_closedBall a₀ r).exists_isMaxOn
        ⟨a₀, Metric.mem_closedBall_self hr.le⟩ hcont
      exact ⟨‖term k w₀‖, fun w hw ↦ hw₀ hw⟩
    choose Mf hMf using hM_fin
    let u : ℕ → ℝ := fun k ↦ if k < K₀ then Mf k else tail k
    have hu_sum : Summable u := by
      rw [← summable_nat_add_iff K₀]
      refine htail_sum.comp_injective (add_left_injective K₀) |>.congr fun k ↦ ?_
      dsimp [u]; simp [Nat.not_lt.mpr (Nat.le_add_left K₀ k)]
    have hu_bd : ∀ (k : ℕ), ∀ w ∈ Metric.ball a₀ r, ‖term k w‖ ≤ u k := by
      intro k w hw
      have hwc : w ∈ Metric.closedBall a₀ r := Metric.ball_subset_closedBall hw
      by_cases hk : k < K₀
      · simp only [u, hk, ↓reduceIte]; exact hMf k w hwc
      · simp only [u, hk, ↓reduceIte]
        have hkK : K₀ ≤ k := Nat.not_lt.mp hk
        have ⟨hw_re, hw_norm⟩ := hcball_bounds w hwc
        have hre_lb : Real.pi * r * (k : ℝ) + 1 ≤
            ((2 * k + d : ℕ) : ℝ) * Real.pi * w.re - |lam| * ‖w‖ := by
          have hk_gt : (|lam| * R + 1) / (Real.pi * r) < (k : ℝ) + 1 :=
            hK₀.trans_le (by exact_mod_cast (by omega : K₀ ≤ k + 1))
          have hk_mul : |lam| * R + 1 < ((k : ℝ) + 1) * (Real.pi * r) :=
            (div_lt_iff₀ (by positivity)).mp hk_gt
          have h2k : ((2 * k + d : ℕ) : ℝ) ≥ 2 * (k : ℝ) + 1 := by
            have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
            push_cast; linarith
          have h1 : Real.pi * r * (k : ℝ) + ((k : ℝ) + 1) * (Real.pi * r) ≤
              ((2 * k + d : ℕ) : ℝ) * Real.pi * w.re := by
            have hleft : Real.pi * r * (k : ℝ) + ((k : ℝ) + 1) * (Real.pi * r) =
                (2 * (k : ℝ) + 1) * Real.pi * r := by ring
            rw [hleft]
            exact mul_le_mul (mul_le_mul_of_nonneg_right h2k Real.pi_pos.le) hw_re hr.le
              (by positivity)
          have h2 : |lam| * ‖w‖ ≤ |lam| * R := mul_le_mul_of_nonneg_left hw_norm (abs_nonneg lam)
          linarith
        have hre_p : 1 ≤ (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * w +
            Complex.I * (lam : ℂ) * w).re ∧
            Real.pi * r * (k : ℝ) ≤ (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * w +
              Complex.I * (lam : ℂ) * w).re := by
          have hre_eq : (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * w +
              Complex.I * (lam : ℂ) * w).re =
              ((2 * k + d : ℕ) : ℝ) * Real.pi * w.re - lam * w.im := by
            simp [Complex.mul_re, sub_eq_add_neg]
          have habs : lam * w.im ≤ |lam| * ‖w‖ := by
            calc lam * w.im ≤ |lam * w.im| := le_abs_self _
              _ = |lam| * |w.im| := abs_mul lam w.im
              _ ≤ |lam| * ‖w‖ := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm w)
                    (abs_nonneg lam)
          have hk0 : 0 ≤ Real.pi * r * (k : ℝ) := by positivity
          rw [hre_eq]; exact ⟨by linarith, by linarith⟩
        have hre_m : 1 ≤ (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * w -
            Complex.I * (lam : ℂ) * w).re ∧
            Real.pi * r * (k : ℝ) ≤ (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * w -
              Complex.I * (lam : ℂ) * w).re := by
          have hre_eq : (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * w -
              Complex.I * (lam : ℂ) * w).re =
              ((2 * k + d : ℕ) : ℝ) * Real.pi * w.re + lam * w.im := by
            simp [Complex.mul_re]
          have habs : -lam * w.im ≤ |lam| * ‖w‖ := by
            calc -lam * w.im ≤ |(-lam) * w.im| := by simpa using le_abs_self (-lam * w.im)
              _ = |lam| * |w.im| := by rw [abs_mul, abs_neg]
              _ ≤ |lam| * ‖w‖ := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm w)
                    (abs_nonneg lam)
          have hk0 : 0 ≤ Real.pi * r * (k : ℝ) := by positivity
          rw [hre_eq]; exact ⟨by linarith, by linarith⟩
        have hnorm_p : ‖((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * w +
            Complex.I * (lam : ℂ) * w‖ ≤ C₁ * ((k : ℝ) + 1) := by
          have htri := norm_add_le (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * w)
            (Complex.I * (lam : ℂ) * w)
          have h1 : ‖((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * w‖ =
              ((2 * k + d : ℕ) : ℝ) * Real.pi * ‖w‖ := by
            have hc : ((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) =
                ((((2 * k + d : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) := by push_cast; ring
            rw [hc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          have h2 : ‖Complex.I * (lam : ℂ) * w‖ = |lam| * ‖w‖ := by simp
          have h3 : ((2 * k + d : ℕ) : ℝ) * Real.pi + |lam| ≤
              (2 * Real.pi + |lam|) * ((k : ℝ) + 1) := by
            have hd_r : (d : ℝ) ≤ 2 := by exact_mod_cast hd2
            push_cast; nlinarith [Real.pi_pos, abs_nonneg lam, Nat.cast_nonneg (α := ℝ) k]
          have h4 := mul_le_mul_of_nonneg_right h3 (norm_nonneg w)
          have h5 : (2 * Real.pi + |lam|) * ((k : ℝ) + 1) * ‖w‖ ≤ C₁ * ((k : ℝ) + 1) := by
            dsimp [C₁]
            have : (2 * Real.pi + |lam|) * ((k : ℝ) + 1) * ‖w‖ =
                (2 * Real.pi + |lam|) * ‖w‖ * ((k : ℝ) + 1) := by ring
            rw [this]; gcongr
          linarith
        have hnorm_m : ‖((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * w -
            Complex.I * (lam : ℂ) * w‖ ≤ C₁ * ((k : ℝ) + 1) := by
          have htri := norm_sub_le (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * w)
            (Complex.I * (lam : ℂ) * w)
          have h1 : ‖((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * w‖ =
              ((2 * k + d : ℕ) : ℝ) * Real.pi * ‖w‖ := by
            have hc : ((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) =
                ((((2 * k + d : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) := by push_cast; ring
            rw [hc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          have h2 : ‖Complex.I * (lam : ℂ) * w‖ = |lam| * ‖w‖ := by simp
          have h3 : ((2 * k + d : ℕ) : ℝ) * Real.pi + |lam| ≤
              (2 * Real.pi + |lam|) * ((k : ℝ) + 1) := by
            have hd_r : (d : ℝ) ≤ 2 := by exact_mod_cast hd2
            push_cast; nlinarith [Real.pi_pos, abs_nonneg lam, Nat.cast_nonneg (α := ℝ) k]
          have h4 := mul_le_mul_of_nonneg_right h3 (norm_nonneg w)
          have h5 : (2 * Real.pi + |lam|) * ((k : ℝ) + 1) * ‖w‖ ≤ C₁ * ((k : ℝ) + 1) := by
            dsimp [C₁]
            have : (2 * Real.pi + |lam|) * ((k : ℝ) + 1) * ‖w‖ =
                (2 * Real.pi + |lam|) * ‖w‖ * ((k : ℝ) + 1) := by ring
            rw [this]; gcongr
          linarith
        have hbd_branch : ∀ {X : ℂ}, 1 ≤ X.re → Real.pi * r * (k : ℝ) ≤ X.re →
            ‖X‖ ≤ C₁ * ((k : ℝ) + 1) →
            ‖besselKSlit (1 / 2 - μ) X / X ^ ((1 / 2 - μ : ℝ) : ℂ)‖ ≤
              K_const * B₁ * (((k : ℝ) + 1) ^ p * Real.exp (-(Real.pi * r) * (k : ℝ))) := by
          intro X hX1 hXre hXn
          have hXn1 : 1 ≤ ‖X‖ := hX1.trans (Complex.re_le_norm _)
          have hpow1 := Real.rpow_le_rpow_of_exponent_le hXn1 (le_max_right _ _ : μ - 1 / 2 ≤ p)
          have hpow2 : ‖X‖ ^ p ≤ (C₁ * ((k : ℝ) + 1)) ^ p :=
            Real.rpow_le_rpow (norm_nonneg _) hXn hp0
          rw [Real.mul_rpow hC₁.le (by positivity)] at hpow2
          have hpow2' := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (C₁ ^ p))
            (by positivity : 0 ≤ ((k : ℝ) + 1) ^ p)
          have hpow_le : max 1 (‖X‖ ^ (μ - 1 / 2)) ≤ B₁ * ((k : ℝ) + 1) ^ p :=
            max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _)
              (Real.one_le_rpow (by linarith) hp0)) (hpow1.trans (hpow2.trans hpow2'))
          have hexp : Real.exp (-X.re) ≤ Real.exp (-(Real.pi * r) * (k : ℝ)) :=
            Real.exp_le_exp.mpr (by linarith)
          have hb := norm_besselKSlit_div_cpow_uniform (μ := μ) hX1
          calc ‖besselKSlit (1 / 2 - μ) X / X ^ ((1 / 2 - μ : ℝ) : ℂ)‖
              ≤ K_const * max 1 (‖X‖ ^ (μ - 1 / 2)) * Real.exp (-X.re) := hb
            _ ≤ K_const * (B₁ * ((k : ℝ) + 1) ^ p) * Real.exp (-(Real.pi * r) * (k : ℝ)) := by
              gcongr
            _ = K_const * B₁ * (((k : ℝ) + 1) ^ p * Real.exp (-(Real.pi * r) * (k : ℝ))) := by ring
        have hp1 := hbd_branch hre_p.1 hre_p.2 hnorm_p
        have hm1 := hbd_branch hre_m.1 hre_m.2 hnorm_m
        have hpref1 : ‖Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ))‖ = 1 := by
          simp [Complex.norm_exp]
        have hpref2 : ‖Complex.I * Complex.exp (Complex.I * (Real.pi : ℂ) * (μ : ℂ))‖ = 1 := by
          simp [Complex.norm_exp]
        dsimp only [term, tail]
        have hsub := norm_sub_le
          (Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
            (besselKSlit (1 / 2 - μ)
              (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * w + Complex.I * (lam : ℂ) * w) /
            (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * w + Complex.I * (lam : ℂ) * w) ^
              ((1 / 2 - μ : ℝ) : ℂ)))
          (Complex.I * Complex.exp (Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
            (besselKSlit (1 / 2 - μ)
              (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * w - Complex.I * (lam : ℂ) * w) /
            (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * w - Complex.I * (lam : ℂ) * w) ^
              ((1 / 2 - μ : ℝ) : ℂ)))
        rw [norm_mul, hpref1, one_mul, norm_mul, hpref2, one_mul] at hsub
        linarith
    have hdiff_ball : DifferentiableOn ℂ (fun w : ℂ ↦ ∑' k : ℕ, term k w) (Metric.ball a₀ r) :=
      Complex.differentiableOn_tsum_of_summable_norm hu_sum
        (fun k w hw ↦
          (hterm_ana k w (hcball_sec w (Metric.ball_subset_closedBall hw))).differentiableAt
          |>.differentiableWithinAt)
        Metric.isOpen_ball hu_bd
    exact (hdiff_ball.differentiableAt (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self hr))).differentiableWithinAt
  have hsum_ana : AnalyticOnNhd ℂ (fun a : ℂ ↦ ∑' k : ℕ, term k a)
      (Complex.openSector (Real.pi / 2)) :=
    hsum_diff.analyticOnNhd (Complex.isOpen_openSector (Real.pi / 2))
  have hpow_ana : AnalyticOnNhd ℂ (fun a : ℂ ↦
      (Real.Gamma (1 - μ) : ℂ) /
        ((Real.sqrt Real.pi : ℂ) * (2 : ℂ) ^ ((μ - 1 / 2 : ℝ) : ℂ)) *
        a ^ ((1 - 2 * μ : ℝ) : ℂ)) (Complex.openSector (Real.pi / 2)) := fun w hw ↦
    analyticAt_const.mul (analyticAt_id.cpow analyticAt_const
      (Complex.openSector_subset_slitPlane
        (by linarith [Real.pi_pos] : Real.pi / 2 ≤ Real.pi) hw))
  exact (hpow_ana.mul hsum_ana).congr (Complex.isOpen_openSector (Real.pi / 2)) fun w _ ↦ rfl

/-- Holomorphy of $a \mapsto \mathrm{besselSumMinusHol}\;\mu\;a\;\lambda$ on $\Sigma_{\pi / 2}$
for all $\mu, \lambda \in \mathbb{R}$. -/
@[fun_prop]
theorem analyticOnNhd_besselSumMinusHol (μ lam : ℝ) :
    AnalyticOnNhd ℂ (fun a : ℂ ↦ besselSumMinusHol μ a lam)
      (Complex.openSector (Real.pi / 2)) := by
  refine (analyticOnNhd_besselSumHol_aux μ lam 1 le_rfl (by omega)).congr
    (Complex.isOpen_openSector (Real.pi / 2)) fun a _ ↦ ?_
  rw [besselSumMinusHol_def]
  congr 1; refine tsum_congr fun k ↦ ?_
  rw [besselSumMinusHolTerm_def, besselArgMinusPlus_def, besselArgMinusMinus_def]

/-- Holomorphy of $a \mapsto \mathrm{besselSumPlusHol}\;\mu\;a\;\lambda$ on $\Sigma_{\pi / 2}$
for all $\mu, \lambda \in \mathbb{R}$. -/
@[fun_prop]
theorem analyticOnNhd_besselSumPlusHol (μ lam : ℝ) :
    AnalyticOnNhd ℂ (fun a : ℂ ↦ besselSumPlusHol μ a lam)
      (Complex.openSector (Real.pi / 2)) := by
  refine (analyticOnNhd_besselSumHol_aux μ lam 2 (by omega) le_rfl).congr
    (Complex.isOpen_openSector (Real.pi / 2)) fun a _ ↦ ?_
  rw [besselSumPlusHol_def]
  congr 1; refine tsum_congr fun k ↦ ?_
  rw [besselSumPlusHolTerm_def, besselArgPlusPlus_def, besselArgPlusMinus_def]

/-! ### 2. Poisson–Bessel Series-Integral Identity on $(1, \infty)$ for $\mu < 1$ -/

private lemma inv_sinh_eq_two_tsum_exp {r : ℝ} (hr : 0 < r) :
    (Real.sinh r)⁻¹ = 2 * ∑' k : ℕ, Real.exp (-(((2 * k + 1 : ℕ) : ℝ) * r)) := by
  have hexp_lt : Real.exp (-2 * r) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : ∑' k : ℕ, Real.exp (-(((2 * k + 1 : ℕ) : ℝ) * r)) =
      Real.exp (-r) * (1 - Real.exp (-2 * r))⁻¹ := by
    have heq : (fun k : ℕ ↦ Real.exp (-(((2 * k + 1 : ℕ) : ℝ) * r))) =
        fun k : ℕ ↦ Real.exp (-r) * (Real.exp (-2 * r)) ^ k := by
      ext k
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; push_cast; ring
    rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hexp_lt]
  have h2 : Real.exp (-2 * r) = Real.exp (-r) * Real.exp (-r) := by
    rw [← Real.exp_add]; congr 1; ring
  have hsh_eq : Real.sinh r = (1 - Real.exp (-2 * r)) / (2 * Real.exp (-r)) := by
    rw [Real.sinh_eq, h2]
    have hmul : Real.exp r * Real.exp (-r) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have he_ne : Real.exp (-r) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [he_ne]
    linear_combination hmul
  rw [hgeom, hsh_eq, inv_div]
  have h1_ne : 1 - Real.exp (-2 * r) ≠ 0 := sub_ne_zero.mpr hexp_lt.ne'
  field_simp [h1_ne]

private lemma besselSumHol_ofReal_eq_integral_aux {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    {μ x : ℝ} (hμ : μ < 1) (hx : 0 < x) (lam : ℝ) :
    (Real.Gamma (1 - μ) : ℂ) /
        ((Real.sqrt Real.pi : ℂ) * (2 : ℂ) ^ ((μ - 1 / 2 : ℝ) : ℂ)) *
        (x : ℂ) ^ ((1 - 2 * μ : ℝ) : ℂ) *
        ∑' k : ℕ,
          (Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
              (besselKSlit (1 / 2 - μ)
                  (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * (x : ℂ) +
                    Complex.I * (lam : ℂ) * (x : ℂ)) /
                (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * (x : ℂ) +
                  Complex.I * (lam : ℂ) * (x : ℂ)) ^ ((1 / 2 - μ : ℝ) : ℂ)) -
            Complex.I * Complex.exp (Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
              (besselKSlit (1 / 2 - μ)
                  (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * (x : ℂ) -
                    Complex.I * (lam : ℂ) * (x : ℂ)) /
                (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * (x : ℂ) -
                  Complex.I * (lam : ℂ) * (x : ℂ)) ^ ((1 / 2 - μ : ℝ) : ℂ))) =
      (((2 * (((x ^ (1 - 2 * μ) : ℝ) : ℂ) *
        (Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
          ∫ t in Ioi (1 : ℝ),
            Complex.exp (-(((d - 1 : ℕ) : ℂ) * (Real.pi : ℂ) + Complex.I * (lam : ℂ)) *
                (x : ℂ) * (t : ℂ)) /
              (2 * (Real.sinh (Real.pi * x * t) : ℂ) *
                (((t ^ 2 - 1) ^ μ : ℝ) : ℂ))))).re : ℝ) : ℂ) := by
  have hx_sec : (x : ℂ) ∈ Complex.openSector (Real.pi / 2) :=
    Complex.ofReal_mem_openSector hx (by positivity)
  let Xp : ℕ → ℂ := fun k ↦
    ((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * (x : ℂ) + Complex.I * (lam : ℂ) * (x : ℂ)
  let Xm : ℕ → ℂ := fun k ↦
    ((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * (x : ℂ) - Complex.I * (lam : ℂ) * (x : ℂ)
  have hXp_re : ∀ k : ℕ, 0 < (Xp k).re := fun k ↦ by
    have hk_pos : (0 : ℝ) < ((2 * k + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * k + d)
    have hre : (Xp k).re = ((2 * k + d : ℕ) : ℝ) * Real.pi * x := by simp [Xp]
    rw [hre]; positivity
  have hXp_sp : ∀ k : ℕ, Xp k ∈ Complex.slitPlane := fun k ↦
    Complex.mem_slitPlane_iff.mpr (Or.inl (hXp_re k))
  have hXm_conj : ∀ k : ℕ, Xm k = star (Xp k) := fun k ↦ by
    rw [Complex.star_def]
    simp only [Xp, Xm, map_add, map_mul, map_natCast, Complex.conj_ofReal, Complex.conj_I]
    ring
  let term_p : ℕ → ℂ := fun k ↦
    Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
      (besselKSlit (1 / 2 - μ) (Xp k) / (Xp k) ^ ((1 / 2 - μ : ℝ) : ℂ))
  have hterm_conj : ∀ k : ℕ,
      Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
          (besselKSlit (1 / 2 - μ) (Xp k) / (Xp k) ^ ((1 / 2 - μ : ℝ) : ℂ)) -
        Complex.I * Complex.exp (Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
          (besselKSlit (1 / 2 - μ) (Xm k) / (Xm k) ^ ((1 / 2 - μ : ℝ) : ℂ)) =
        term_p k + star (term_p k) := fun k ↦ by
    have hconj_K : besselKSlit (1 / 2 - μ) (Xm k) = star (besselKSlit (1 / 2 - μ) (Xp k)) := by
      rw [hXm_conj k]; exact besselKSlit_conj (1 / 2 - μ) (hXp_sp k)
    have hconj_pow : (Xm k) ^ ((1 / 2 - μ : ℝ) : ℂ) =
        star ((Xp k) ^ ((1 / 2 - μ : ℝ) : ℂ)) := by
      have hc := Complex.conj_cpow (Xp k) ((1 / 2 - μ : ℝ) : ℂ)
        (Complex.slitPlane_arg_ne_pi (hXp_sp k))
      rw [Complex.conj_ofReal] at hc
      simpa only [Complex.star_def, hXm_conj k] using hc
    have hpref_star : star (Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ))) =
        -Complex.I * Complex.exp (Complex.I * (Real.pi : ℂ) * (μ : ℂ)) := by
      rw [Complex.star_def, map_mul, Complex.conj_I, ← Complex.exp_conj]
      simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
    dsimp only [term_p]
    simp only [Complex.star_def] at hpref_star hconj_K hconj_pow ⊢
    rw [map_mul, map_div₀, hpref_star, ← hconj_K, ← hconj_pow]
    ring
  have hsum_p : Summable term_p := by
    have hre_ev : ∀ᶠ k : ℕ in atTop,
        Real.pi * x * (k : ℝ) ≤ (Xp k).re := Eventually.of_forall fun k ↦ by
      have hre : (Xp k).re = ((2 * k + d : ℕ) : ℝ) * Real.pi * x := by simp [Xp]
      have hk1 : (k : ℝ) ≤ ((2 * k + d : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * k + d)
      rw [hre]
      calc Real.pi * x * (k : ℝ) ≤ Real.pi * x * ((2 * k + d : ℕ) : ℝ) := by gcongr
        _ = ((2 * k + d : ℕ) : ℝ) * Real.pi * x := by ring
    have hre_1 : ∀ᶠ k : ℕ in atTop, 1 ≤ (Xp k).re := by
      obtain ⟨K, hK⟩ := exists_nat_gt (1 / (Real.pi * x))
      filter_upwards [eventually_ge_atTop K] with k hk
      have hk1 : 1 / (Real.pi * x) < (k : ℝ) := hK.trans_le (by exact_mod_cast hk)
      have h1 : 1 ≤ Real.pi * x * (k : ℝ) := ((div_lt_iff₀' (mul_pos Real.pi_pos hx)).mp hk1).le
      exact h1.trans (by
        have hre : (Xp k).re = ((2 * k + d : ℕ) : ℝ) * Real.pi * x := by simp [Xp]
        have hk2 : (k : ℝ) ≤ ((2 * k + d : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * k + d)
        rw [hre]
        calc Real.pi * x * (k : ℝ) ≤ Real.pi * x * ((2 * k + d : ℕ) : ℝ) := by gcongr
          _ = ((2 * k + d : ℕ) : ℝ) * Real.pi * x := by ring)
    let C₁ : ℝ := (2 * Real.pi + |lam|) * x
    have hC₁ : 0 < C₁ := by positivity
    let p : ℝ := max 0 (μ - 1 / 2)
    have hp0 : 0 ≤ p := le_max_left _ _
    let B₁ : ℝ := max 1 (C₁ ^ p)
    let K₀ : ℝ := Real.sqrt (2 * Real.pi) * Real.exp ((1 / 2 - μ) ^ 2 / 2)
    have hnorm_sum : Summable (fun k : ℕ ↦ ‖term_p k‖) := by
      have hall : ∀ᶠ k : ℕ in atTop,
          ‖term_p k‖ ≤ (K₀ * B₁) * (((k : ℝ) + 1) ^ p * Real.exp (-(Real.pi * x) * (k : ℝ))) := by
        filter_upwards [hre_1, hre_ev] with k hk1 hk_re
        have hXn : ‖Xp k‖ ≤ C₁ * ((k : ℝ) + 1) := by
          have htri := norm_add_le (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * (x : ℂ))
            (Complex.I * (lam : ℂ) * (x : ℂ))
          have h1 : ‖((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * (x : ℂ)‖ =
              ((2 * k + d : ℕ) : ℝ) * Real.pi * x := by
            have hc : ((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * (x : ℂ) =
                ((((2 * k + d : ℕ) : ℝ) * Real.pi * x : ℝ) : ℂ) := by push_cast; ring
            rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          have h2 : ‖Complex.I * (lam : ℂ) * (x : ℂ)‖ = |lam| * x := by
            simp [Complex.norm_real, abs_of_pos hx]
          have h3 : ((2 * k + d : ℕ) : ℝ) * Real.pi + |lam| ≤
              (2 * Real.pi + |lam|) * ((k : ℝ) + 1) := by
            have hd_r : (d : ℝ) ≤ 2 := by exact_mod_cast hd2
            push_cast; nlinarith [Real.pi_pos, abs_nonneg lam, Nat.cast_nonneg (α := ℝ) k]
          have h4 := mul_le_mul_of_nonneg_right h3 hx.le
          dsimp [Xp]
          linarith [show (2 * Real.pi + |lam|) * ((k : ℝ) + 1) * x = C₁ * ((k : ℝ) + 1) by
            dsimp [C₁]; ring]
        have hXn1 : 1 ≤ ‖Xp k‖ := hk1.trans (Complex.re_le_norm _)
        have hpow1 := Real.rpow_le_rpow_of_exponent_le hXn1 (le_max_right _ _ : μ - 1 / 2 ≤ p)
        have hpow2 : ‖Xp k‖ ^ p ≤ (C₁ * ((k : ℝ) + 1)) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) hXn hp0
        rw [Real.mul_rpow hC₁.le (by positivity)] at hpow2
        have hpow2' := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (C₁ ^ p))
          (by positivity : 0 ≤ ((k : ℝ) + 1) ^ p)
        have hpow_le : max 1 (‖Xp k‖ ^ (μ - 1 / 2)) ≤ B₁ * ((k : ℝ) + 1) ^ p :=
          max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _)
            (Real.one_le_rpow (by linarith) hp0)) (hpow1.trans (hpow2.trans hpow2'))
        have hexp : Real.exp (-(Xp k).re) ≤ Real.exp (-(Real.pi * x) * (k : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith)
        have hb := norm_besselKSlit_div_cpow_uniform (μ := μ) hk1
        have hpref : ‖Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ))‖ = 1 := by
          simp [Complex.norm_exp]
        dsimp only [term_p]
        rw [norm_mul, hpref, one_mul]
        calc ‖besselKSlit (1 / 2 - μ) (Xp k) / (Xp k) ^ ((1 / 2 - μ : ℝ) : ℂ)‖
            ≤ K₀ * max 1 (‖Xp k‖ ^ (μ - 1 / 2)) * Real.exp (-(Xp k).re) := hb
          _ ≤ K₀ * (B₁ * ((k : ℝ) + 1) ^ p) * Real.exp (-(Real.pi * x) * (k : ℝ)) := by gcongr
          _ = (K₀ * B₁) * (((k : ℝ) + 1) ^ p * Real.exp (-(Real.pi * x) * (k : ℝ))) := by ring
      obtain ⟨N, hN⟩ := eventually_atTop.mp hall
      rw [← summable_nat_add_iff N]
      exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun k ↦ hN (k + N) (Nat.le_add_left N k))
        (((summable_rpow_add_one_mul_exp_neg_of_pos p (Real.pi * x)
          (mul_pos Real.pi_pos hx)).mul_left (K₀ * B₁)).comp_injective (add_left_injective N))
    exact Summable.of_norm hnorm_sum
  have hsum_star : Summable (fun k : ℕ ↦ star (term_p k)) :=
    Complex.conjCLE.summable.mpr hsum_p
  let c₀ : ℂ := (Real.Gamma (1 - μ) : ℂ) /
    ((Real.sqrt Real.pi : ℂ) * (2 : ℂ) ^ ((μ - 1 / 2 : ℝ) : ℂ)) *
    (x : ℂ) ^ ((1 - 2 * μ : ℝ) : ℂ)
  let Z : ℂ := c₀ * ∑' k : ℕ, term_p k
  have hc₀_real : ∃ c_r : ℝ, c₀ = (c_r : ℂ) := by
    refine ⟨Real.Gamma (1 - μ) / (Real.sqrt Real.pi * (2 : ℝ) ^ (μ - 1 / 2)) * x ^ (1 - 2 * μ),
      ?_⟩
    dsimp [c₀]
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow zero_le_two,
      ← Complex.ofReal_cpow hx.le]
    push_cast; rfl
  have hlhs_re : c₀ * ∑' k : ℕ, (term_p k + star (term_p k)) = ((2 * Z.re : ℝ) : ℂ) := by
    obtain ⟨c_r, hc_r⟩ := hc₀_real
    have htsum_star : ∑' k : ℕ, star (term_p k) = star (∑' k : ℕ, term_p k) :=
      (Complex.conjCLE.map_tsum (f := term_p)).symm
    rw [hsum_p.tsum_add hsum_star, htsum_star, mul_add, hc_r]
    simp only [Complex.star_def]
    have hmul_star : (c_r : ℂ) * starRingEnd ℂ (∑' k : ℕ, term_p k) =
        starRingEnd ℂ ((c_r : ℂ) * ∑' k : ℕ, term_p k) := by
      simp [map_mul, Complex.conj_ofReal]
    rw [hmul_star, ← hc_r, show c₀ * ∑' k : ℕ, term_p k = Z from rfl, Complex.add_conj]
  have htsum_Z : Z = ((x ^ (1 - 2 * μ) : ℝ) : ℂ) *
      (Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
        ∫ t in Ioi (1 : ℝ),
          Complex.exp (-(((d - 1 : ℕ) : ℂ) * (Real.pi : ℂ) + Complex.I * (lam : ℂ)) *
              (x : ℂ) * (t : ℂ)) /
            (2 * (Real.sinh (Real.pi * x * t) : ℂ) * (((t ^ 2 - 1) ^ μ : ℝ) : ℂ))) := by
    let f : ℕ → ℝ → ℂ := fun k t ↦
      Complex.exp (-Xp k * (t : ℂ)) / (((t ^ 2 - 1) ^ μ : ℝ) : ℂ)
    have hf_int : ∀ k : ℕ, Integrable (f k) (volume.restrict (Ioi (1 : ℝ))) := fun k ↦
      integrableOn_exp_neg_mul_sq_sub_one_rpow hμ (hXp_re k)
    have hsum_norm : Summable (fun k : ℕ ↦ ∫ t in Ioi (1 : ℝ), ‖f k t‖) := by
      have hgeom : Summable (fun k : ℕ ↦
          (∫ t in Ioi (1 : ℝ), Real.exp (-(Real.pi * x * t)) / (t ^ 2 - 1) ^ μ) *
            (Real.exp (-2 * Real.pi * x)) ^ k) :=
        (summable_geometric_of_lt_one (Real.exp_pos _).le
          (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, hx]))).mul_left _
      have hint_base : IntegrableOn
          (fun t : ℝ ↦ Real.exp (-(Real.pi * x * t)) / (t ^ 2 - 1) ^ μ) (Ioi 1) := by
        have hb := (integrableOn_exp_neg_mul_sq_sub_one_rpow (X := ((Real.pi * x : ℝ) : ℂ)) hμ
          (by simp [Real.pi_pos, hx])).norm
        refine IntegrableOn.congr_fun hb (fun t (ht : 1 < t) ↦ ?_) measurableSet_Ioi
        have hpos : 0 < (t ^ 2 - 1) ^ μ := Real.rpow_pos_of_pos (by nlinarith) μ
        rw [norm_div, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hpos.le]
        simp
      refine hgeom.of_nonneg_of_le (fun k ↦ setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
        norm_nonneg _) fun k ↦ ?_
      have hpt : ∀ t ∈ Ioi (1 : ℝ),
          ‖f k t‖ ≤ (Real.exp (-2 * Real.pi * x)) ^ k *
            (Real.exp (-(Real.pi * x * t)) / (t ^ 2 - 1) ^ μ) := fun t (ht : 1 < t) ↦ by
        have hpos : 0 < (t ^ 2 - 1) ^ μ := Real.rpow_pos_of_pos (by nlinarith) μ
        dsimp [f]
        rw [norm_div, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hpos.le,
          ← Real.exp_nat_mul, mul_div_assoc', ← Real.exp_add]
        refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) hpos.le
        have hre : (-Xp k * (t : ℂ)).re = -(((2 * k + d : ℕ) : ℝ) * Real.pi * x * t) := by
          simp [Xp]
        rw [hre]
        have hk1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        have hd0 : 0 ≤ (d : ℝ) - 1 := sub_nonneg.mpr hk1
        have ht0 : 0 < t - 1 := sub_pos.mpr ht
        have hexp_le : (k : ℝ) * (-2 * Real.pi * x) - Real.pi * x * t ≥
            -(((2 * k + d : ℕ) : ℝ) * Real.pi * x * t) := by
          push_cast
          have : 0 ≤ 2 * (k : ℝ) * Real.pi * x * (t - 1) + ((d : ℝ) - 1) * Real.pi * x * t := by
            positivity
          linarith
        linarith
      calc ∫ t in Ioi (1 : ℝ), ‖f k t‖
          ≤ ∫ t in Ioi (1 : ℝ), (Real.exp (-2 * Real.pi * x)) ^ k *
              (Real.exp (-(Real.pi * x * t)) / (t ^ 2 - 1) ^ μ) :=
            setIntegral_mono_on (hf_int k).norm (hint_base.const_mul _) measurableSet_Ioi hpt
        _ = (∫ t in Ioi (1 : ℝ), Real.exp (-(Real.pi * x * t)) / (t ^ 2 - 1) ^ μ) *
              (Real.exp (-2 * Real.pi * x)) ^ k := by
            rw [integral_const_mul, mul_comm]
    have hdom := hasSum_integral_of_summable_integral_norm hf_int hsum_norm
    have hpoint : ∀ᵐ t ∂(volume.restrict (Ioi (1 : ℝ))),
        ∑' k : ℕ, f k t =
          Complex.exp (-(((d - 1 : ℕ) : ℂ) * (Real.pi : ℂ) + Complex.I * (lam : ℂ)) *
              (x : ℂ) * (t : ℂ)) /
            (2 * (Real.sinh (Real.pi * x * t) : ℂ) * (((t ^ 2 - 1) ^ μ : ℝ) : ℂ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
      have hsh_inv := inv_sinh_eq_two_tsum_exp
        (mul_pos (mul_pos Real.pi_pos hx) (zero_lt_one.trans ht))
      have hsum_real : HasSum
          (fun k : ℕ ↦ Real.exp (-(((2 * k + 1 : ℕ) : ℝ) * (Real.pi * x * t))))
          ((2 * Real.sinh (Real.pi * x * t))⁻¹) := by
        have hsumm_r : Summable
            (fun k : ℕ ↦ Real.exp (-(((2 * k + 1 : ℕ) : ℝ) * (Real.pi * x * t)))) := by
          have heq : (fun k : ℕ ↦ Real.exp (-(((2 * k + 1 : ℕ) : ℝ) * (Real.pi * x * t)))) =
              fun k : ℕ ↦
                Real.exp (-(Real.pi * x * t)) * (Real.exp (-2 * (Real.pi * x * t))) ^ k := by
            ext k; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
          rw [heq]
          have hpos_pxt : 0 < Real.pi * x * t := by positivity
          exact (summable_geometric_of_lt_one (Real.exp_pos _).le
            (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _
        have htsum_eq : ∑' k : ℕ, Real.exp (-(((2 * k + 1 : ℕ) : ℝ) * (Real.pi * x * t))) =
            (2 * Real.sinh (Real.pi * x * t))⁻¹ := by
          rw [mul_inv, hsh_inv]; ring
        exact htsum_eq ▸ hsumm_r.hasSum
      let pref : ℂ := Complex.exp
        (-(((d - 1 : ℕ) : ℂ) * (Real.pi : ℂ) + Complex.I * (lam : ℂ)) * (x : ℂ) * (t : ℂ)) /
        (((t ^ 2 - 1) ^ μ : ℝ) : ℂ)
      have hsum_c : HasSum (fun k : ℕ ↦
          ((Real.exp (-(((2 * k + 1 : ℕ) : ℝ) * (Real.pi * x * t))) : ℝ) : ℂ) * pref)
          ((((2 * Real.sinh (Real.pi * x * t))⁻¹ : ℝ) : ℂ) * pref) :=
        (Complex.hasSum_ofReal.mpr hsum_real).mul_right pref
      have hcongr_k : ∀ k : ℕ,
          ((Real.exp (-(((2 * k + 1 : ℕ) : ℝ) * (Real.pi * x * t))) : ℝ) : ℂ) * pref = f k t := by
        intro k
        dsimp [pref, f, Xp]
        rw [Complex.ofReal_exp, ← mul_div_assoc, ← Complex.exp_add]
        congr 2
        have hd_cast : ((d : ℕ) : ℂ) = ((d - 1 : ℕ) : ℂ) + 1 := by
          have : d = d - 1 + 1 := by omega
          exact_mod_cast this
        simp_rw [Nat.cast_add]; rw [hd_cast]; push_cast; ring
      have hrhs_eq : (((2 * Real.sinh (Real.pi * x * t))⁻¹ : ℝ) : ℂ) * pref =
          Complex.exp (-(((d - 1 : ℕ) : ℂ) * (Real.pi : ℂ) + Complex.I * (lam : ℂ)) *
              (x : ℂ) * (t : ℂ)) /
            (2 * (Real.sinh (Real.pi * x * t) : ℂ) * (((t ^ 2 - 1) ^ μ : ℝ) : ℂ)) := by
        dsimp [pref]; push_cast; ring
      exact (hsum_c.congr_fun (fun k ↦ (hcongr_k k).symm)).tsum_eq.trans hrhs_eq
    rw [integral_congr_ae hpoint] at hdom
    have htsum_term_p : ∑' k : ℕ, term_p k =
        (Real.sqrt Real.pi : ℂ) * (2 : ℂ) ^ ((μ - 1 / 2 : ℝ) : ℂ) / (Real.Gamma (1 - μ) : ℂ) *
          (Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
            ∑' k : ℕ, ∫ t in Ioi (1 : ℝ), f k t) := by
      have hfac : ∀ k : ℕ, term_p k =
          ((Real.sqrt Real.pi : ℂ) * (2 : ℂ) ^ ((μ - 1 / 2 : ℝ) : ℂ) /
            (Real.Gamma (1 - μ) : ℂ)) *
            (Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
              ∫ t in Ioi (1 : ℝ), f k t) := fun k ↦ by
        have hint_ev := integral_exp_neg_mul_sq_sub_one_rpow_eq_besselK hμ (hXp_re k)
        dsimp [f] at hint_ev ⊢
        rw [← besselKSlit_eq_besselK (1 / 2 - μ) (hXp_re k)] at hint_ev
        rw [hint_ev]
        have hG_ne : (Real.Gamma (1 - μ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by linarith)).ne'
        have hsp_ne : (Real.sqrt Real.pi : ℂ) * (2 : ℂ) ^ ((μ - 1 / 2 : ℝ) : ℂ) ≠ 0 := by
          refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne') ?_
          rw [Complex.cpow_def_of_ne_zero two_ne_zero]; exact Complex.exp_ne_zero _
        dsimp only [term_p]
        field_simp [hG_ne, hsp_ne]
      rw [tsum_congr hfac, tsum_mul_left, tsum_mul_left]
    rw [show Z = c₀ * ∑' k : ℕ, term_p k from rfl, htsum_term_p, hdom.tsum_eq]
    dsimp [c₀]
    have hG_ne : (Real.Gamma (1 - μ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hsp_ne : (Real.sqrt Real.pi : ℂ) * (2 : ℂ) ^ ((μ - 1 / 2 : ℝ) : ℂ) ≠ 0 := by
      refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne') ?_
      rw [Complex.cpow_def_of_ne_zero two_ne_zero]; exact Complex.exp_ne_zero _
    rw [← Complex.ofReal_cpow hx.le]
    field_simp [hG_ne, hsp_ne]
  rw [tsum_congr hterm_conj, hlhs_re, htsum_Z]
  congr 1
  simp [Complex.mul_re]

/-- Exact integral representation of `besselSumMinusHol μ (x : ℂ) lam` for all $\mu < 1$,
real $x > 0$, and $\lambda \in \mathbb{R}$. -/
theorem besselSumMinusHol_ofReal_eq_integral {μ x : ℝ} (hμ : μ < 1) (hx : 0 < x) (lam : ℝ) :
    besselSumMinusHol μ (x : ℂ) lam =
      (((2 * (((x ^ (1 - 2 * μ) : ℝ) : ℂ) *
        (Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
          ∫ t in Ioi (1 : ℝ),
            Complex.exp (-Complex.I * (lam : ℂ) * (x : ℂ) * (t : ℂ)) /
              (2 * (Real.sinh (Real.pi * x * t) : ℂ) *
                (((t ^ 2 - 1) ^ μ : ℝ) : ℂ))))).re : ℝ) : ℂ) := by
  have h := besselSumHol_ofReal_eq_integral_aux le_rfl (by omega) hμ hx lam
  rw [besselSumMinusHol_def]
  simp_rw [besselSumMinusHolTerm_def, besselArgMinusPlus_def, besselArgMinusMinus_def]
  convert h using 5
  simp [neg_mul]

/-- Exact integral representation of `besselSumPlusHol μ (x : ℂ) lam` for all $\mu < 1$,
real $x > 0$, and $\lambda \in \mathbb{R}$. -/
theorem besselSumPlusHol_ofReal_eq_integral {μ x : ℝ} (hμ : μ < 1) (hx : 0 < x) (lam : ℝ) :
    besselSumPlusHol μ (x : ℂ) lam =
      (((2 * (((x ^ (1 - 2 * μ) : ℝ) : ℂ) *
        (Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) *
          ∫ t in Ioi (1 : ℝ),
            Complex.exp (-((Real.pi : ℂ) + Complex.I * (lam : ℂ)) * (x : ℂ) * (t : ℂ)) /
              (2 * (Real.sinh (Real.pi * x * t) : ℂ) *
                (((t ^ 2 - 1) ^ μ : ℝ) : ℂ))))).re : ℝ) : ℂ) := by
  have h := besselSumHol_ofReal_eq_integral_aux (by omega) le_rfl hμ hx lam
  rw [besselSumPlusHol_def]
  simp_rw [besselSumPlusHolTerm_def, besselArgPlusPlus_def, besselArgPlusMinus_def]
  convert h using 5
  norm_num


end Papers.arxiv_2111_09623

end
