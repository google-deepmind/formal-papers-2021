module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasilii Novitskii, Alexander Gasnikov,
   "Improved Exploiting Higher Order Smoothness in Derivative-free Optimization and Continuous
   Bandit", arXiv:2101.03821v2, https://arxiv.org/abs/2101.03821. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03821.StronglyConvex
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Convergence Rate in the Convex Case (`Theorem 2` of `arXiv:2101.03821v2`)

Formalizes Section 3 Theorem 2 and the Section 4 quadratic test function
instantiation of Vasilii Novitskii and Alexander Gasnikov, *Improved Exploiting Higher Order
Smoothness in Derivative-free Optimization and Continuous Bandit* (`arXiv:2101.03821v2`, 2021).

## Main declarations

* **Logarithmic and regularization estimates (`Theorem 2` Steps 1–2)**:
  `Papers.arxiv_2101_03821.one_add_log_le_mul_rpow`,
  `Papers.arxiv_2101_03821.regularizedLipschitzConst`,
  `Papers.arxiv_2101_03821.lipschitzOn_regularizedObj_cthickening`,
  `Papers.arxiv_2101_03821.regularizedObj_sub_min_le`.
* **Iteration complexity threshold and main theorem (`Theorem 2`)**:
  `Papers.arxiv_2101_03821.theorem2IterationBound`,
  `Papers.arxiv_2101_03821.theorem_2`,
  `Papers.arxiv_2101_03821.theorem_2_legendreKernel`.
* **Discrepancy counterexamples and intended-domain non-vacuity check**:
  `Papers.arxiv_2101_03821.theorem2_unadjusted_intermediate_bound_counterexample`,
  `Papers.arxiv_2101_03821.regularizedObj_zero_not_zero_lipschitz`,
  `Papers.arxiv_2101_03821.theorem2_gamma_lt_counterexample`,
  `Papers.arxiv_2101_03821.section4QuadraticObj`,
  `Papers.arxiv_2101_03821.section4QuadraticObj_joint_hypotheses`.

## Source correspondence

* `main.tex` (`arXiv:2101.03821v2`):
  - Theorem 2 (lines 585–601) and proof Steps 1–2 (`eqs. (37)–(39)`,
    lines 603–639): `theorem2IterationBound`, `theorem_2`, `theorem_2_legendreKernel`.
  - Section 4 quadratic objective (lines 644–648): `section4QuadraticObj`,
    `section4QuadraticObj_joint_hypotheses`.

## Formalization notes

* In Theorem 2 (`main.tex` lines 597 and 622–635), bounding each of the two terms in
  `eq. (38)` by `γ ε / 2` gives a sum bounded by `γ ε` rather than `γ ε / 2`, and applying
  Theorem 1 to `f_γ(x) = f(x) + (γ / 2) ‖x - x₀‖^2` on `Metric.cthickening τ₁ Q` requires the
  regularized Lipschitz constant `G_γ = G + γ (diam(Q) + τ₁)` rather than `G`. Replacing the
  factor `2` under the square roots in `N(ε)` by `4` and `G` by `G_γ` yields
  `𝔼[f(\overline{x}_N) - f(x^*)] ≤ ε` with explicit constant `c' = (ρ + 1) / ρ`. Moreover,
  `Theorem 2` fixes `γ = ε / R^2` (as used in proof Steps 1–2, lines 605 and 625) rather than
  allowing arbitrarily small `0 < γ < ε / R^2`. See `theorem2IterationBound`,
  `theorem2_unadjusted_intermediate_bound_counterexample`,
  `regularizedObj_zero_not_zero_lipschitz`, and `theorem2_gamma_lt_counterexample`.
-/

noncomputable section

open Finset MeasureTheory Metric Module Real Set
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2101_03821

public section

section ConvexRegularizationHelpers

/-- Explicit logarithmic-polynomial upper bound (`Step 2` of `Theorem 2`, `main.tex` line 632):
for every `N ≥ 1` and `ρ > 0`, `1 + ln N ≤ ((ρ + 1) / ρ) * N ^ (ρ / (ρ + 1))`. -/
theorem one_add_log_le_mul_rpow {N : ℕ} (hN : 1 ≤ N) {ρ : ℝ} (hρ : 0 < ρ) :
    1 + Real.log (N : ℝ) ≤ ((ρ + 1) / ρ) * (N : ℝ) ^ (ρ / (ρ + 1)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hρ1_pos : 0 < ρ + 1 := by linarith
  set q : ℝ := ρ / (ρ + 1)
  have hq_pos : 0 < q := div_pos hρ hρ1_pos
  have hNq_pos : 0 < (N : ℝ) ^ q := rpow_pos_of_pos hN_pos q
  have hlog_q : Real.log ((N : ℝ) ^ q) ≤ (N : ℝ) ^ q - 1 := Real.log_le_sub_one_of_pos hNq_pos
  rw [Real.log_rpow hN_pos] at hlog_q
  have hc_pos : 0 < (ρ + 1) / ρ := div_pos hρ1_pos hρ
  have hmul : ((ρ + 1) / ρ) * (q * Real.log (N : ℝ)) ≤ ((ρ + 1) / ρ) * ((N : ℝ) ^ q - 1) :=
    mul_le_mul_of_nonneg_left hlog_q hc_pos.le
  have hcancel : ((ρ + 1) / ρ) * (q * Real.log (N : ℝ)) = Real.log (N : ℝ) := by
    dsimp only [q]
    field_simp [hρ.ne', hρ1_pos.ne']
  rw [hcancel] at hmul
  have hrhs : ((ρ + 1) / ρ) * ((N : ℝ) ^ q - 1) + 1 =
      ((ρ + 1) / ρ) * (N : ℝ) ^ q - 1 / ρ := by
    field_simp [hρ.ne']
    ring
  have hinv_nn : 0 ≤ 1 / ρ := by positivity
  linarith

/-- Lipschitz constant `G_γ = G + γ (diam(Q) + τ₁)` of `regularizedObj f γ x₀` on
`Metric.cthickening τ₁ Q` when `f` is `G`-Lipschitz on `Metric.cthickening τ₁ Q`. -/
@[expose] def regularizedLipschitzConst {E : Type*} [PseudoMetricSpace E]
    (Q : Set E) (G γ τ₁ : ℝ) : ℝ :=
  G + γ * (Metric.diam Q + τ₁)

/-- Nonnegativity of `regularizedLipschitzConst Q G γ τ₁` for `0 ≤ G, γ, τ₁`. -/
theorem regularizedLipschitzConst_nonneg {E : Type*} [PseudoMetricSpace E] (Q : Set E)
    {G γ τ₁ : ℝ} (hG : 0 ≤ G) (hγ : 0 ≤ γ) (hτ₁ : 0 ≤ τ₁) :
    0 ≤ regularizedLipschitzConst Q G γ τ₁ := by
  have hd : 0 ≤ Metric.diam Q := Metric.diam_nonneg
  unfold regularizedLipschitzConst
  positivity

/-- If `f` is `G`-Lipschitz on `Metric.cthickening τ₁ Q` (`Q` compact, `x₀ ∈ Q`, `0 ≤ γ`,
`0 ≤ τ₁`), then `regularizedObj f γ x₀` is `(regularizedLipschitzConst Q G γ τ₁)`-Lipschitz on
`Metric.cthickening τ₁ Q`. -/
theorem lipschitzOn_regularizedObj_cthickening {E : Type*} [NormedAddCommGroup E]
    {Q : Set E} (hQ_compact : IsCompact Q)
    {f : E → ℝ} {G : ℝ} {γ τ₁ : ℝ} (hγ : 0 ≤ γ) (hτ₁ : 0 ≤ τ₁)
    (hf_lip : ∀ y ∈ Metric.cthickening τ₁ Q, ∀ w ∈ Metric.cthickening τ₁ Q,
      |f y - f w| ≤ G * ‖y - w‖)
    {x₀ : E} (hx₀ : x₀ ∈ Q) :
    ∀ y ∈ Metric.cthickening τ₁ Q, ∀ w ∈ Metric.cthickening τ₁ Q,
      |regularizedObj f γ x₀ y - regularizedObj f γ x₀ w| ≤
        regularizedLipschitzConst Q G γ τ₁ * ‖y - w‖ := by
  intro y hy w hw
  have hnorm_bound : ∀ z ∈ Metric.cthickening τ₁ Q, ‖z - x₀‖ ≤ Metric.diam Q + τ₁ := by
    intro z hz
    obtain ⟨qz, hqz, hdist_eq⟩ := hQ_compact.exists_infEDist_eq_edist ⟨x₀, hx₀⟩ z
    have hzq : ‖z - qz‖ ≤ τ₁ := by
      rw [← dist_eq_norm]
      have hed : ENNReal.ofReal (dist z qz) ≤ ENNReal.ofReal τ₁ := by
        rw [← edist_dist, ← hdist_eq]
        exact Metric.mem_cthickening_iff.mp hz
      exact (ENNReal.ofReal_le_ofReal_iff hτ₁).mp hed
    have hqd : ‖qz - x₀‖ ≤ Metric.diam Q := by
      simpa [dist_eq_norm] using Metric.dist_le_diam_of_mem hQ_compact.isBounded hqz hx₀
    calc ‖z - x₀‖ = ‖(z - qz) + (qz - x₀)‖ := by congr 1; abel
      _ ≤ ‖z - qz‖ + ‖qz - x₀‖ := norm_add_le _ _
      _ ≤ τ₁ + Metric.diam Q := add_le_add hzq hqd
      _ = Metric.diam Q + τ₁ := add_comm _ _
  have hy_b : ‖y - x₀‖ ≤ Metric.diam Q + τ₁ := hnorm_bound y hy
  have hw_b : ‖w - x₀‖ ≤ Metric.diam Q + τ₁ := hnorm_bound w hw
  have hquad_diff :
      |(γ / 2) * ‖y - x₀‖ ^ 2 - (γ / 2) * ‖w - x₀‖ ^ 2| ≤
        γ * (Metric.diam Q + τ₁) * ‖y - w‖ := by
    have hfac : (γ / 2) * ‖y - x₀‖ ^ 2 - (γ / 2) * ‖w - x₀‖ ^ 2 =
        (γ / 2) * ((‖y - x₀‖ - ‖w - x₀‖) * (‖y - x₀‖ + ‖w - x₀‖)) := by ring
    rw [hfac, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ γ / 2),
      abs_of_nonneg (by positivity : 0 ≤ ‖y - x₀‖ + ‖w - x₀‖)]
    have hrev : |‖y - x₀‖ - ‖w - x₀‖| ≤ ‖y - w‖ := by
      simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (y - x₀) (w - x₀)
    have hsum : ‖y - x₀‖ + ‖w - x₀‖ ≤ 2 * (Metric.diam Q + τ₁) := by linarith
    calc (γ / 2) * (|‖y - x₀‖ - ‖w - x₀‖| * (‖y - x₀‖ + ‖w - x₀‖))
        ≤ (γ / 2) * (‖y - w‖ * (2 * (Metric.diam Q + τ₁))) := by
          gcongr
      _ = γ * (Metric.diam Q + τ₁) * ‖y - w‖ := by ring
  have hsplit : regularizedObj f γ x₀ y - regularizedObj f γ x₀ w =
      (f y - f w) + ((γ / 2) * ‖y - x₀‖ ^ 2 - (γ / 2) * ‖w - x₀‖ ^ 2) := by
    simp only [regularizedObj_apply]
    ring
  rw [hsplit]
  calc |(f y - f w) + ((γ / 2) * ‖y - x₀‖ ^ 2 - (γ / 2) * ‖w - x₀‖ ^ 2)|
      ≤ |f y - f w| + |(γ / 2) * ‖y - x₀‖ ^ 2 - (γ / 2) * ‖w - x₀‖ ^ 2| := abs_add_le _ _
    _ ≤ G * ‖y - w‖ + γ * (Metric.diam Q + τ₁) * ‖y - w‖ :=
        add_le_add (hf_lip y hy w hw) hquad_diff
    _ = regularizedLipschitzConst Q G γ τ₁ * ‖y - w‖ := by
        unfold regularizedLipschitzConst
        ring

/-- Deterministic regularization comparison (`Step 1`, `eq. (37)` of `arXiv:2101.03821v2`):
if `0 ≤ γ` and `f_γ(x_γ^*) ≤ f_γ(x^*)`, then for every `z`,
`f(z) - f(x^*) ≤ (f_γ(z) - f_γ(x_γ^*)) + (γ / 2) ‖x₀ - x^*‖^2`. -/
theorem regularizedObj_sub_min_le {E : Type*} [NormedAddCommGroup E]
    {f : E → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) {x₀ xStar xγStar : E}
    (hxγ_min : regularizedObj f γ x₀ xγStar ≤ regularizedObj f γ x₀ xStar) (z : E) :
    f z - f xStar ≤
      (regularizedObj f γ x₀ z - regularizedObj f γ x₀ xγStar) + (γ / 2) * ‖x₀ - xStar‖ ^ 2 := by
  have hquad_nn : 0 ≤ (γ / 2) * ‖z - x₀‖ ^ 2 := by positivity
  have hnorm_symm : ‖xStar - x₀‖ = ‖x₀ - xStar‖ := norm_sub_rev xStar x₀
  simp only [regularizedObj_apply] at hxγ_min ⊢
  rw [hnorm_symm] at hxγ_min
  linarith

end ConvexRegularizationHelpers

section Theorem2Complexity

/-- Iteration complexity threshold `N(ε)` in Theorem 2 (`arXiv:2101.03821v2`),
using `γ = ε / R ^ 2`, regularized Lipschitz constant `G_γ = G + γ (diam(Q) + τ₁)`, explicit
logarithmic constant `c' = (ρ + 1) / ρ`, and factor `4` under the square roots so each of the
two error terms is bounded by `γ ε / 4`. -/
@[expose] def theorem2IterationBound {E : Type*} [PseudoMetricSpace E] (Q : Set E) (K : ℝ → ℝ)
    (β L G σ R ε ρ : ℝ) (n : ℕ) : ℝ :=
  let γ := ε / R ^ 2
  let τ₁ := theorem1Tau K β L σ n 1
  let Gγ := regularizedLipschitzConst Q G γ τ₁
  let A₁ := theorem1ConstA1 K β L σ
  let A₂ := theorem1ConstA2 K Gγ
  let c' := (ρ + 1) / ρ
  max
    ((R * Real.sqrt (4 * A₁)) ^ ((2 * β) / (β - 1)) *
      ((n : ℝ) ^ (2 + 1 / (β - 1)) / ε ^ (2 + 2 / (β - 1))))
    ((R * Real.sqrt (4 * c' * A₂)) ^ (2 * (1 + ρ)) *
      ((n : ℝ) ^ (1 + ρ) / ε ^ (2 * (1 + ρ))))

/-- First-branch inequality (`eq. (39)`, first component): when `N ≥ theorem2IterationBound ...`,
`n ^ (2 - 1 / β) * A₁ / N ^ ((β - 1) / β) ≤ ε ^ 2 / (4 * R ^ 2)`. -/
theorem theorem2_first_term_le {E : Type*} [PseudoMetricSpace E] {Q : Set E} {K : ℝ → ℝ}
    {β L G σ R ε ρ : ℝ} (hβ : 2 < β) (hL : 0 < L) (hσ : 0 < σ) (hR : 0 < R) (hε : 0 < ε)
    (hK : IsPolyakTsybakovKernel β K) {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hN_ge : theorem2IterationBound Q K β L G σ R ε ρ n ≤ (N : ℝ)) :
    (n : ℝ) ^ (2 - 1 / β) * theorem1ConstA1 K β L σ / (N : ℝ) ^ ((β - 1) / β) ≤
      ε ^ 2 / (4 * R ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hβ_pos : 0 < β := by linarith
  have hβ1_pos : 0 < β - 1 := by linarith
  have hκ : 0 < Polynomial.polyakTsybakovKappaSq K := hK.polyakTsybakovKappaSq_pos
  have hκβ : 0 < Polynomial.polyakTsybakovKappaBeta β K :=
    hK.polyakTsybakovKappaBeta_pos hβ_pos
  have hA₁_pos : 0 < theorem1ConstA1 K β L σ := theorem1ConstA1_pos hβ hL hσ hK
  have hbase_pos : 0 < R * Real.sqrt (4 * theorem1ConstA1 K β L σ) := by positivity
  have hbranch1 :
      (R * Real.sqrt (4 * theorem1ConstA1 K β L σ)) ^ ((2 * β) / (β - 1)) *
        ((n : ℝ) ^ (2 + 1 / (β - 1)) / ε ^ (2 + 2 / (β - 1))) ≤ (N : ℝ) :=
    (le_max_left _ _).trans hN_ge
  have hexp_pos : 0 < (β - 1) / β := div_pos hβ1_pos hβ_pos
  have hrpow := rpow_le_rpow (by positivity) hbranch1 hexp_pos.le
  rw [mul_rpow (rpow_nonneg hbase_pos.le _) (by positivity),
    div_rpow (rpow_nonneg hn_pos.le _) (rpow_nonneg hε.le _),
    ← rpow_mul hbase_pos.le, ← rpow_mul hn_pos.le, ← rpow_mul hε.le] at hrpow
  have he1 : ((2 * β) / (β - 1)) * ((β - 1) / β) = (2 : ℕ) := by
    push_cast; field_simp [hβ_pos.ne', hβ1_pos.ne']
  have he2 : (2 + 1 / (β - 1)) * ((β - 1) / β) = 2 - 1 / β := by
    field_simp [hβ_pos.ne', hβ1_pos.ne']; ring
  have he3 : (2 + 2 / (β - 1)) * ((β - 1) / β) = (2 : ℕ) := by
    push_cast; field_simp [hβ_pos.ne', hβ1_pos.ne']; ring
  rw [he1, he2, he3, rpow_natCast, rpow_natCast] at hrpow
  have hsq_base : (R * Real.sqrt (4 * theorem1ConstA1 K β L σ)) ^ (2 : ℕ) =
      4 * R ^ 2 * theorem1ConstA1 K β L σ := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [hsq_base] at hrpow
  have hN_rpow_pos : 0 < (N : ℝ) ^ ((β - 1) / β) := rpow_pos_of_pos hN_pos _
  rw [div_le_div_iff₀ hN_rpow_pos (by positivity : 0 < 4 * R ^ 2)]
  have hmul_ε : 4 * R ^ 2 * theorem1ConstA1 K β L σ * (n : ℝ) ^ (2 - 1 / β) ≤
      (N : ℝ) ^ ((β - 1) / β) * ε ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hrpow (sq_nonneg ε)
    have hlhs : 4 * R ^ 2 * theorem1ConstA1 K β L σ *
        ((n : ℝ) ^ (2 - 1 / β) / ε ^ 2) * ε ^ 2 =
        4 * R ^ 2 * theorem1ConstA1 K β L σ * (n : ℝ) ^ (2 - 1 / β) := by
      field_simp [hε.ne']
    linarith
  linarith

/-- Second-branch inequality (`eq. (39)`, second component): when `N ≥ theorem2IterationBound ...`,
`A₂(G_γ) * (n * (1 + ln N) / N) ≤ ε ^ 2 / (4 * R ^ 2)`. -/
theorem theorem2_second_term_le {E : Type*} [PseudoMetricSpace E] {Q : Set E} {K : ℝ → ℝ}
    {β L G σ R ε ρ : ℝ} (hR : 0 < R) (hε : 0 < ε) (hρ : 0 < ρ)
    {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hN_ge : theorem2IterationBound Q K β L G σ R ε ρ n ≤ (N : ℝ)) :
    let γ := ε / R ^ 2
    let τ₁ := theorem1Tau K β L σ n 1
    let Gγ := regularizedLipschitzConst Q G γ τ₁
    theorem1ConstA2 K Gγ * ((n : ℝ) * (1 + Real.log (N : ℝ)) / (N : ℝ)) ≤
      ε ^ 2 / (4 * R ^ 2) := by
  intro γ τ₁ Gγ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hρ1_pos : 0 < ρ + 1 := by linarith
  have h1ρ_pos : 0 < 1 + ρ := by linarith
  set c' : ℝ := (ρ + 1) / ρ
  have hc'_pos : 0 < c' := div_pos hρ1_pos hρ
  have hA₂_nn : 0 ≤ theorem1ConstA2 K Gγ := theorem1ConstA2_nonneg K Gγ
  rcases eq_or_lt_of_le hA₂_nn with hA₂_zero | hA₂_pos
  · rw [← hA₂_zero, zero_mul]
    positivity
  · have hbase_pos : 0 < R * Real.sqrt (4 * c' * theorem1ConstA2 K Gγ) := by positivity
    have hbranch2 :
        (R * Real.sqrt (4 * c' * theorem1ConstA2 K Gγ)) ^ (2 * (1 + ρ)) *
          ((n : ℝ) ^ (1 + ρ) / ε ^ (2 * (1 + ρ))) ≤ (N : ℝ) :=
      (le_max_right _ _).trans hN_ge
    have hexp_pos : 0 < 1 / (1 + ρ) := div_pos zero_lt_one h1ρ_pos
    have hrpow := rpow_le_rpow (by positivity) hbranch2 hexp_pos.le
    rw [mul_rpow (rpow_nonneg hbase_pos.le _) (by positivity),
      div_rpow (rpow_nonneg hn_pos.le _) (rpow_nonneg hε.le _),
      ← rpow_mul hbase_pos.le, ← rpow_mul hn_pos.le, ← rpow_mul hε.le] at hrpow
    have he1 : (2 * (1 + ρ)) * (1 / (1 + ρ)) = (2 : ℕ) := by
      push_cast; field_simp [h1ρ_pos.ne']
    have he2 : (1 + ρ) * (1 / (1 + ρ)) = (1 : ℕ) := by
      push_cast; field_simp [h1ρ_pos.ne']
    rw [he1, he2, rpow_natCast, rpow_natCast, pow_one] at hrpow
    have hsq_base : (R * Real.sqrt (4 * c' * theorem1ConstA2 K Gγ)) ^ (2 : ℕ) =
        4 * R ^ 2 * c' * theorem1ConstA2 K Gγ := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    rw [hsq_base] at hrpow
    have hlog := one_add_log_le_mul_rpow hN hρ
    have hN_split : (N : ℝ) ^ (ρ / (ρ + 1)) / (N : ℝ) = 1 / (N : ℝ) ^ (1 / (1 + ρ)) := by
      rw [div_eq_mul_inv, one_div, ← rpow_neg hN_pos.le, ← rpow_neg_one, ← rpow_add hN_pos]
      congr 1
      field_simp [hρ1_pos.ne', h1ρ_pos.ne']
      ring
    have hstep1 : theorem1ConstA2 K Gγ * ((n : ℝ) * (1 + Real.log (N : ℝ)) / (N : ℝ)) ≤
        (theorem1ConstA2 K Gγ * c' * (n : ℝ)) / (N : ℝ) ^ (1 / (1 + ρ)) := by
      calc theorem1ConstA2 K Gγ * ((n : ℝ) * (1 + Real.log (N : ℝ)) / (N : ℝ))
          ≤ theorem1ConstA2 K Gγ *
              ((n : ℝ) * (c' * (N : ℝ) ^ (ρ / (ρ + 1))) / (N : ℝ)) := by
            gcongr
        _ = theorem1ConstA2 K Gγ * c' * (n : ℝ) *
              ((N : ℝ) ^ (ρ / (ρ + 1)) / (N : ℝ)) := by ring
        _ = (theorem1ConstA2 K Gγ * c' * (n : ℝ)) / (N : ℝ) ^ (1 / (1 + ρ)) := by
            rw [hN_split, mul_one_div]
    have hNr_pos : 0 < (N : ℝ) ^ (1 / (1 + ρ)) := rpow_pos_of_pos hN_pos _
    have hstep2 : (theorem1ConstA2 K Gγ * c' * (n : ℝ)) / (N : ℝ) ^ (1 / (1 + ρ)) ≤
        ε ^ 2 / (4 * R ^ 2) := by
      rw [div_le_div_iff₀ hNr_pos (by positivity : 0 < 4 * R ^ 2)]
      rw [rpow_natCast] at hrpow
      have h1 := mul_le_mul_of_nonneg_right hrpow (sq_nonneg ε)
      have hlhs : 4 * R ^ 2 * c' * theorem1ConstA2 K Gγ * ((n : ℝ) / ε ^ 2) * ε ^ 2 =
          4 * R ^ 2 * c' * theorem1ConstA2 K Gγ * (n : ℝ) := by
        field_simp [hε.ne']
      linarith
    exact hstep1.trans hstep2

end Theorem2Complexity

section Theorem2Main

/-- **Theorem 2 (`arXiv:2101.03821v2`)**:
Let `f ∈ \mathcal{F}_\beta(L)` (`L > 0`, `β > 2`) be convex on a nonempty convex compact set
`Q ⊂ E`, `C^l` on an open neighborhood `V ⊇ Metric.cthickening τ₁ Q`, and `G`-Lipschitz on
`Metric.cthickening τ₁ Q`. Let `x₀ ∈ Q` with `‖x₀ - xStar‖ ≤ R` (`R > 0`), and set
`γ = ε / R ^ 2` (`ε > 0`). Running Algorithm 1 on the regularized objective
`regularizedObj f γ x₀` under `AdversarialNoiseAssumptions` (`σ > 0`) for any `N ≥ 1` with
`theorem2IterationBound Q K β L G σ R ε ρ (finrank ℝ E) ≤ N` (`ρ > 0`) achieves
`𝔼[f(\overline{x}_N) - f(x^*)] ≤ ε`. -/
theorem theorem_2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hn : 1 ≤ finrank ℝ E) {Q V : Set E} (hQ_ne : Q.Nonempty) (hQ_compact : IsCompact Q)
    (hQ_conv : Convex ℝ Q) (hV_open : IsOpen V)
    {β L G σ R ε ρ : ℝ} (hβ : 2 < β) (hL : 0 < L)
    (hG : 0 ≤ G) (hσ : 0 < σ) (hR : 0 < R) (hε : 0 < ε) (hρ : 0 < ρ)
    {K : ℝ → ℝ} (hK : IsPolyakTsybakovKernel β K)
    {f : E → ℝ} (hf_conv : ConvexOn ℝ Q f)
    (hUV : Metric.cthickening (theorem1Tau K β L σ (finrank ℝ E) 1) Q ⊆ V)
    (hfV : ContDiffOn ℝ (⌈β⌉₊ - 1) f V)
    (hf_smooth : IsHigherOrderHolderSmoothOn
      (Metric.cthickening (theorem1Tau K β L σ (finrank ℝ E) 1) Q) β L f)
    (hf_lip : ∀ y ∈ Metric.cthickening (theorem1Tau K β L σ (finrank ℝ E) 1) Q,
      ∀ w ∈ Metric.cthickening (theorem1Tau K β L σ (finrank ℝ E) 1) Q,
      |f y - f w| ≤ G * ‖y - w‖)
    {x₀ xStar : E} (hx₀ : x₀ ∈ Q) (hxStar : xStar ∈ Q) (hR_dist : ‖x₀ - xStar‖ ≤ R)
    {r ξ ξ' : ℕ → Ω → ℝ} {e : ℕ → Ω → sphere (0 : E) 1} {x₁ : Ω → E}
    (hx₁ : ∀ ω, x₁ ω ∈ Q)
    (hnoise : AdversarialNoiseAssumptions P
      (algorithm1Iterate hQ_ne hQ_compact.isClosed hQ_conv (finrank ℝ E)
        (regularizedObj f (ε / R ^ 2) x₀) K
        (theorem1Alpha (ε / R ^ 2)) (theorem1Tau K β L σ (finrank ℝ E)) r ξ ξ' e x₁)
      r ξ ξ' e σ)
    {N : ℕ} (hN : 1 ≤ N)
    (hN_ge : theorem2IterationBound Q K β L G σ R ε ρ (finrank ℝ E) ≤ (N : ℝ)) :
    let n := finrank ℝ E
    let γ := ε / R ^ 2
    let x := algorithm1Iterate hQ_ne hQ_compact.isClosed hQ_conv n (regularizedObj f γ x₀) K
      (theorem1Alpha γ) (theorem1Tau K β L σ n) r ξ ξ' e x₁
    ∫ ω, (f (averagedIterate x N ω) - f xStar) ∂P ≤ ε := by
  intro n γ x
  have hγ_pos : 0 < γ := div_pos hε (sq_pos_of_pos hR)
  set τ₁ : ℝ := theorem1Tau K β L σ n 1
  have hτ₁_pos : 0 < τ₁ := theorem1Tau_pos hβ hL hσ hK hn le_rfl
  -- Regularized properties of `f_γ = regularizedObj f γ x₀`
  have hfγ_sc : StrongConvexOn Q γ (regularizedObj f γ x₀) :=
    strongConvexOn_regularizedObj hQ_conv hf_conv hγ_pos.le x₀
  have hfγ_smooth : IsHigherOrderHolderSmoothOn (Metric.cthickening τ₁ Q) β L
      (regularizedObj f γ x₀) :=
    isHigherOrderHolderSmoothOn_regularizedObj_of_contDiffOn hV_open hUV hβ hf_smooth hfV γ x₀
  set Gγ : ℝ := regularizedLipschitzConst Q G γ τ₁
  have hGγ_nn : 0 ≤ Gγ := regularizedLipschitzConst_nonneg Q hG hγ_pos.le hτ₁_pos.le
  have hfγ_lip : ∀ y ∈ Metric.cthickening τ₁ Q, ∀ w ∈ Metric.cthickening τ₁ Q,
      |regularizedObj f γ x₀ y - regularizedObj f γ x₀ w| ≤ Gγ * ‖y - w‖ :=
    lipschitzOn_regularizedObj_cthickening hQ_compact hγ_pos.le hτ₁_pos.le hf_lip hx₀
  -- Existence of a minimizer `xγStar ∈ Q` of `regularizedObj f γ x₀` on `Q`
  have hfγ_cont_Q : ContinuousOn (regularizedObj f γ x₀) Q :=
    hfγ_smooth.1.continuousOn.mono (Metric.self_subset_cthickening Q)
  obtain ⟨xγStar, hxγStar_mem, hxγStar_min⟩ := hQ_compact.exists_isMinOn hQ_ne hfγ_cont_Q
  -- Apply Theorem 1 to `regularizedObj f γ x₀` at `xγStar ∈ Q`
  have hthm1 := theorem_1 hn hQ_ne hQ_compact hQ_conv hγ_pos hβ hL hGγ_nn hσ hK
    hfγ_sc hfγ_smooth hfγ_lip hx₁ hnoise hxγStar_mem hN
  -- Bound the Theorem 1 RHS by `ε / 2` using the two branches of `theorem2IterationBound`
  have ht1 := theorem2_first_term_le hβ hL hσ hR hε hK hn hN hN_ge
  have ht2 := theorem2_second_term_le (Q := Q) (K := K) (β := β) (L := L) (G := G) (σ := σ)
    hR hε hρ hn hN hN_ge
  have hthm1_half :
      ∫ ω, (regularizedObj f γ x₀ (averagedIterate x N ω) -
        regularizedObj f γ x₀ xγStar) ∂P ≤ ε / 2 := by
    have hsum_le :
        (n : ℝ) ^ (2 - 1 / β) * theorem1ConstA1 K β L σ / (N : ℝ) ^ ((β - 1) / β) +
          theorem1ConstA2 K Gγ * ((n : ℝ) * (1 + Real.log (N : ℝ)) / (N : ℝ)) ≤
        ε ^ 2 / (4 * R ^ 2) + ε ^ 2 / (4 * R ^ 2) := add_le_add ht1 ht2
    have hdiv_γ : (1 / γ) * (ε ^ 2 / (4 * R ^ 2) + ε ^ 2 / (4 * R ^ 2)) = ε / 2 := by
      dsimp only [γ]
      field_simp [hε.ne', hR.ne']
      ring
    calc ∫ ω, (regularizedObj f γ x₀ (averagedIterate x N ω) -
            regularizedObj f γ x₀ xγStar) ∂P
        ≤ (1 / γ) *
            ((n : ℝ) ^ (2 - 1 / β) * theorem1ConstA1 K β L σ / (N : ℝ) ^ ((β - 1) / β) +
              theorem1ConstA2 K Gγ * ((n : ℝ) * (1 + Real.log (N : ℝ)) / (N : ℝ))) := hthm1
      _ ≤ (1 / γ) * (ε ^ 2 / (4 * R ^ 2) + ε ^ 2 / (4 * R ^ 2)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ε / 2 := hdiv_γ
  -- Combine Step 1 (`regularizedObj_sub_min_le`) with `hthm1_half`
  have hquad_gap : (γ / 2) * ‖x₀ - xStar‖ ^ 2 ≤ ε / 2 := by
    have hsq : ‖x₀ - xStar‖ ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hR_dist 2
    calc (γ / 2) * ‖x₀ - xStar‖ ^ 2 ≤ (γ / 2) * R ^ 2 := by gcongr
      _ = ε / 2 := by
          dsimp only [γ]
          field_simp [hR.ne']
  have hx_mem : ∀ j ω, x j ω ∈ Q := fun j ω ↦
    algorithm1Iterate_mem hQ_ne hQ_compact.isClosed hQ_conv n (regularizedObj f γ x₀) K
      (theorem1Alpha γ) (theorem1Tau K β L σ n) r ξ ξ' e x₁ (hx₁ ω) j
  have hf_cont_Q : ContinuousOn f Q :=
    hf_smooth.1.continuousOn.mono (Metric.self_subset_cthickening Q)
  have havg_meas : Measurable (averagedIterate x N) :=
    measurable_const.smul
      (Finset.measurable_fun_sum (Finset.range N) fun m _ ↦ hnoise.measurable_x m)
  have havg_mem : ∀ ω, averagedIterate x N ω ∈ Q := fun ω ↦
    averagedIterate_mem hQ_conv hN fun m _ ↦ hx_mem m ω
  have havg_Q : Measurable (fun ω ↦ (⟨averagedIterate x N ω, havg_mem ω⟩ : Q)) :=
    havg_meas.subtype_mk
  have havg_int : Integrable (fun ω ↦ f (averagedIterate x N ω) - f xStar) P := by
    obtain ⟨M0, hM0⟩ := hQ_compact.exists_bound_of_continuousOn hf_cont_Q
    set M : ℝ := max M0 0
    have haesm : AEStronglyMeasurable (fun ω ↦ f (averagedIterate x N ω) - f xStar) P :=
      (((hf_cont_Q.domRestrict.measurable).comp havg_Q).sub
        measurable_const).aestronglyMeasurable
    refine (integrable_const (M + |f xStar|)).mono' haesm (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    have hfz : |f (averagedIterate x N ω)| ≤ M := by
      simpa [Real.norm_eq_abs, M] using (hM0 _ (havg_mem ω)).trans (le_max_left M0 0)
    calc |f (averagedIterate x N ω) - f xStar|
        ≤ |f (averagedIterate x N ω)| + |f xStar| := abs_sub _ _
      _ ≤ M + |f xStar| := by gcongr
  have havg_reg_int : Integrable
      (fun ω ↦ regularizedObj f γ x₀ (averagedIterate x N ω) -
        regularizedObj f γ x₀ xγStar) P := by
    obtain ⟨M0, hM0⟩ := hQ_compact.exists_bound_of_continuousOn hfγ_cont_Q
    set M : ℝ := max M0 0
    have haesm : AEStronglyMeasurable
        (fun ω ↦ regularizedObj f γ x₀ (averagedIterate x N ω) -
          regularizedObj f γ x₀ xγStar) P :=
      (((hfγ_cont_Q.domRestrict.measurable).comp havg_Q).sub
        measurable_const).aestronglyMeasurable
    refine (integrable_const (M + |regularizedObj f γ x₀ xγStar|)).mono' haesm
      (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    have hfz : |regularizedObj f γ x₀ (averagedIterate x N ω)| ≤ M := by
      simpa [Real.norm_eq_abs, M] using (hM0 _ (havg_mem ω)).trans (le_max_left M0 0)
    calc |regularizedObj f γ x₀ (averagedIterate x N ω) - regularizedObj f γ x₀ xγStar|
        ≤ |regularizedObj f γ x₀ (averagedIterate x N ω)| +
            |regularizedObj f γ x₀ xγStar| := abs_sub _ _
      _ ≤ M + |regularizedObj f γ x₀ xγStar| := by gcongr
  have hpt : ∀ ω, f (averagedIterate x N ω) - f xStar ≤
      (regularizedObj f γ x₀ (averagedIterate x N ω) - regularizedObj f γ x₀ xγStar) +
        (γ / 2) * ‖x₀ - xStar‖ ^ 2 := fun ω ↦
    regularizedObj_sub_min_le hγ_pos.le (hxγStar_min hxStar) (averagedIterate x N ω)
  calc ∫ ω, (f (averagedIterate x N ω) - f xStar) ∂P
      ≤ ∫ ω, ((regularizedObj f γ x₀ (averagedIterate x N ω) -
          regularizedObj f γ x₀ xγStar) + (γ / 2) * ‖x₀ - xStar‖ ^ 2) ∂P :=
        integral_mono havg_int (havg_reg_int.add (integrable_const _)) hpt
    _ = (∫ ω, (regularizedObj f γ x₀ (averagedIterate x N ω) -
          regularizedObj f γ x₀ xγStar) ∂P) + (γ / 2) * ‖x₀ - xStar‖ ^ 2 := by
        rw [integral_add havg_reg_int (integrable_const _), integral_const, probReal_univ,
          one_smul]
    _ ≤ ε / 2 + ε / 2 := add_le_add hthm1_half hquad_gap
    _ = ε := add_halves ε

/-- Specialization of `theorem_2` to the canonical Legendre-polynomial Polyak–Tsybakov
smoothing kernel `Polynomial.polyakTsybakovKernel β` (`eq. (3)` of `arXiv:2101.03821v2`). -/
theorem theorem_2_legendreKernel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hn : 1 ≤ finrank ℝ E) {Q V : Set E} (hQ_ne : Q.Nonempty) (hQ_compact : IsCompact Q)
    (hQ_conv : Convex ℝ Q) (hV_open : IsOpen V)
    {β L G σ R ε ρ : ℝ} (hβ : 2 < β) (hL : 0 < L)
    (hG : 0 ≤ G) (hσ : 0 < σ) (hR : 0 < R) (hε : 0 < ε) (hρ : 0 < ρ)
    {f : E → ℝ} (hf_conv : ConvexOn ℝ Q f)
    (hUV : Metric.cthickening
      (theorem1Tau (Polynomial.polyakTsybakovKernel β) β L σ (finrank ℝ E) 1) Q ⊆ V)
    (hfV : ContDiffOn ℝ (⌈β⌉₊ - 1) f V)
    (hf_smooth : IsHigherOrderHolderSmoothOn
      (Metric.cthickening
        (theorem1Tau (Polynomial.polyakTsybakovKernel β) β L σ (finrank ℝ E) 1) Q) β L f)
    (hf_lip : ∀ y ∈ Metric.cthickening
        (theorem1Tau (Polynomial.polyakTsybakovKernel β) β L σ (finrank ℝ E) 1) Q,
      ∀ w ∈ Metric.cthickening
        (theorem1Tau (Polynomial.polyakTsybakovKernel β) β L σ (finrank ℝ E) 1) Q,
      |f y - f w| ≤ G * ‖y - w‖)
    {x₀ xStar : E} (hx₀ : x₀ ∈ Q) (hxStar : xStar ∈ Q) (hR_dist : ‖x₀ - xStar‖ ≤ R)
    {r ξ ξ' : ℕ → Ω → ℝ} {e : ℕ → Ω → sphere (0 : E) 1} {x₁ : Ω → E}
    (hx₁ : ∀ ω, x₁ ω ∈ Q)
    (hnoise : AdversarialNoiseAssumptions P
      (algorithm1Iterate hQ_ne hQ_compact.isClosed hQ_conv (finrank ℝ E)
        (regularizedObj f (ε / R ^ 2) x₀) (Polynomial.polyakTsybakovKernel β)
        (theorem1Alpha (ε / R ^ 2))
        (theorem1Tau (Polynomial.polyakTsybakovKernel β) β L σ (finrank ℝ E)) r ξ ξ' e x₁)
      r ξ ξ' e σ)
    {N : ℕ} (hN : 1 ≤ N)
    (hN_ge : theorem2IterationBound Q (Polynomial.polyakTsybakovKernel β)
      β L G σ R ε ρ (finrank ℝ E) ≤ (N : ℝ)) :
    let n := finrank ℝ E
    let K := Polynomial.polyakTsybakovKernel β
    let γ := ε / R ^ 2
    let x := algorithm1Iterate hQ_ne hQ_compact.isClosed hQ_conv n (regularizedObj f γ x₀) K
      (theorem1Alpha γ) (theorem1Tau K β L σ n) r ξ ξ' e x₁
    ∫ ω, (f (averagedIterate x N ω) - f xStar) ∂P ≤ ε :=
  theorem_2 hn hQ_ne hQ_compact hQ_conv hV_open hβ hL hG hσ hR hε hρ
    (isPolyakTsybakovKernel_polyakTsybakovKernel (by linarith))
    hf_conv hUV hfV hf_smooth hf_lip hx₀ hxStar hR_dist hx₁ hnoise hN hN_ge

end Theorem2Main

section DiscrepancyWitnessesAndNonVacuity

/-- **Discrepancy witness for `Theorem 2` (`main.tex` lines 597 and 622–635)**:
when `N_1 = (R √(2 A_1))^{2β/(β-1)} n^{2 + 1/(β-1)} / ε^{2 + 2/(β-1)}` (with factor `2` rather
than `4`) and `γ = ε / R^2`, the first error term in `(1 / γ) (first + second)` already equals
`ε / 2`, so for every `N_1 ≥ 1` and `G ≥ 0` the combined two-term bound is strictly greater than
`ε / 2` (hence exceeds `γ ε / 2` before dividing by `γ`). -/
theorem theorem2_unadjusted_intermediate_bound_counterexample {E : Type*} [PseudoMetricSpace E]
    (Q : Set E) {K : ℝ → ℝ} {β L G σ R ε : ℝ} (hβ : 2 < β) (hL : 0 < L) (hG : 0 ≤ G)
    (hσ : 0 < σ) (hR : 0 < R) (hε : 0 < ε) (hK : IsPolyakTsybakovKernel β K)
    {n : ℕ} (hn : 1 ≤ n) :
    let γ := ε / R ^ 2
    let τ₁ := theorem1Tau K β L σ n 1
    let Gγ := regularizedLipschitzConst Q G γ τ₁
    let A₁ := theorem1ConstA1 K β L σ
    let A₂ := theorem1ConstA2 K Gγ
    let N₁ := (R * Real.sqrt (2 * A₁)) ^ ((2 * β) / (β - 1)) *
      ((n : ℝ) ^ (2 + 1 / (β - 1)) / ε ^ (2 + 2 / (β - 1)))
    (1 / γ) * ((n : ℝ) ^ (2 - 1 / β) * A₁ / N₁ ^ ((β - 1) / β)) = ε / 2 ∧
      (1 ≤ N₁ →
        ε / 2 < (1 / γ) *
          ((n : ℝ) ^ (2 - 1 / β) * A₁ / N₁ ^ ((β - 1) / β) +
            A₂ * ((n : ℝ) * (1 + Real.log N₁) / N₁))) := by
  intro γ τ₁ Gγ A₁ A₂ N₁
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hβ_pos : 0 < β := by linarith
  have hβ1_pos : 0 < β - 1 := by linarith
  have hγ_pos : 0 < γ := div_pos hε (sq_pos_of_pos hR)
  have hτ₁_pos : 0 < τ₁ := theorem1Tau_pos hβ hL hσ hK hn le_rfl
  have hκ : 0 < Polynomial.polyakTsybakovKappaSq K := hK.polyakTsybakovKappaSq_pos
  have hκβ : 0 < Polynomial.polyakTsybakovKappaBeta β K :=
    hK.polyakTsybakovKappaBeta_pos hβ_pos
  have hA₁_pos : 0 < A₁ := theorem1ConstA1_pos hβ hL hσ hK
  have hbase_pos : 0 < R * Real.sqrt (2 * A₁) := by positivity
  have hN₁_pow : N₁ ^ ((β - 1) / β) =
      2 * R ^ 2 * A₁ * ((n : ℝ) ^ (2 - 1 / β) / ε ^ 2) := by
    dsimp only [N₁]
    rw [mul_rpow (rpow_nonneg hbase_pos.le _) (by positivity),
      div_rpow (rpow_nonneg hn_pos.le _) (rpow_nonneg hε.le _),
      ← rpow_mul hbase_pos.le, ← rpow_mul hn_pos.le, ← rpow_mul hε.le]
    have he1 : ((2 * β) / (β - 1)) * ((β - 1) / β) = (2 : ℕ) := by
      push_cast; field_simp [hβ_pos.ne', hβ1_pos.ne']
    have he2 : (2 + 1 / (β - 1)) * ((β - 1) / β) = 2 - 1 / β := by
      field_simp [hβ_pos.ne', hβ1_pos.ne']; ring
    have he3 : (2 + 2 / (β - 1)) * ((β - 1) / β) = (2 : ℕ) := by
      push_cast; field_simp [hβ_pos.ne', hβ1_pos.ne']; ring
    rw [he1, he2, he3, rpow_natCast, rpow_natCast, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hval : (1 / γ) * ((n : ℝ) ^ (2 - 1 / β) * A₁ / N₁ ^ ((β - 1) / β)) = ε / 2 := by
    rw [hN₁_pow]
    dsimp only [γ]
    field_simp [hε.ne', hR.ne', hA₁_pos.ne', (rpow_pos_of_pos hn_pos (2 - 1 / β)).ne']
  refine ⟨hval, fun hN₁_ge1 ↦ ?_⟩
  have hN₁_pos : 0 < N₁ := by linarith
  have hlog_pos : 0 < 1 + Real.log N₁ := by
    linarith [Real.log_nonneg hN₁_ge1]
  have hd_nn : 0 ≤ Metric.diam Q := Metric.diam_nonneg
  have hGγ_pos : 0 < Gγ := by
    dsimp only [Gγ, regularizedLipschitzConst]
    positivity
  have hc_pos : 0 < shamirConstantStar := shamirConstantStar_pos
  have hA₂_pos : 0 < A₂ := by
    dsimp only [A₂]
    rw [theorem1ConstA2_def]
    positivity
  have hsecond_pos : 0 < (1 / γ) * (A₂ * ((n : ℝ) * (1 + Real.log N₁) / N₁)) := by
    positivity
  rw [mul_add, hval]
  linarith

/-- **Discrepancy witness for regularized Lipschitz constant (`main.tex` lines 609–615)**:
the constant function `f ≡ 0` on `Q = [0, 1]` is `0`-Lipschitz, yet its quadratic regularization
`regularizedObj f 1 0 x = (1 / 2) x^2` is not `0`-Lipschitz on `Q`. -/
theorem regularizedObj_zero_not_zero_lipschitz :
    let f : ℝ → ℝ := fun _ ↦ 0
    let Q : Set ℝ := Icc 0 1
    (∀ y w : ℝ, |f y - f w| ≤ 0 * ‖y - w‖) ∧
      (0 : ℝ) ∈ Q ∧ (1 : ℝ) ∈ Q ∧
      0 * ‖(1 : ℝ) - 0‖ < |regularizedObj f 1 0 1 - regularizedObj f 1 0 0| := by
  intro f Q
  refine ⟨fun _ _ ↦ by simp [f], left_mem_Icc.mpr zero_le_one,
    right_mem_Icc.mpr zero_le_one, ?_⟩
  simp [f, regularizedObj_apply]

/-- **Discrepancy witness for `γ = ε / R^2` in `Theorem 2` (`main.tex` lines 594, 605, 625)**:
on `Q = [0, 1]` with `f(x) = x`, `x₀ = 1`, `x^* = 0`, `R = 1`, `ε = 1 / 16`, `β = 3`, `L = 1`,
`G = 1`, `σ = 100`, `ρ = 1`, `K = polyakTsybakovKernel 3`, and `N ≥ theorem2IterationBound ...`,
choosing `0 < γ < ε / R^2` sufficiently small causes the `α_k = 2 / (γ k)` step sizes to drive
iterates to `1` with probability at least `1 / 8` per step, so `𝔼[f(\overline{x}_N) - f(x^*)] > ε`
even though `γ ≤ ε / R^2` and all other hypotheses of `theorem_2` hold. -/
theorem theorem2_gamma_lt_counterexample :
    let E := ℝ
    let Q : Set E := Icc 0 1
    let V : Set E := univ
    let K := Polynomial.polyakTsybakovKernel 3
    let f : E → ℝ := fun x ↦ x
    let β : ℝ := 3
    let L : ℝ := 1
    let G : ℝ := 1
    let σ : ℝ := 100
    let R : ℝ := 1
    let ε : ℝ := 1 / 16
    let ρ : ℝ := 1
    let τ := theorem1Tau K β L σ (finrank ℝ E)
    let N : ℕ := Nat.ceil (theorem2IterationBound Q K β L G σ R ε ρ (finrank ℝ E)) + 1
    let γ : ℝ := min (1 / 32 : ℝ) (τ 1 / (200 * (N : ℝ)))
    let α := theorem1Alpha γ
    let Ω := ℕ → ℝ × sphere (0 : E) 1
    let P : Measure Ω :=
      Measure.infinitePi (fun _ ↦
        (TauCeti.Probability.uniformMeasure (-1) 1).prod
          (TauCeti.Probability.uniformSphereMeasure E))
    let r : ℕ → Ω → ℝ := fun k ω ↦ (ω k).1
    let e : ℕ → Ω → sphere (0 : E) 1 := fun k ω ↦ (ω k).2
    let ξ : ℕ → Ω → ℝ := fun _ _ ↦ 100
    let ξ' : ℕ → Ω → ℝ := fun _ _ ↦ 0
    let x₁ : Ω → E := fun _ ↦ 1
    let x := algorithm1Iterate
      (show Q.Nonempty from ⟨0, left_mem_Icc.mpr zero_le_one⟩)
      isCompact_Icc.isClosed (convex_Icc 0 1) (finrank ℝ E) (regularizedObj f γ 1) K α τ r ξ ξ' e x₁
    IsProbabilityMeasure P ∧
      1 ≤ finrank ℝ E ∧ Q.Nonempty ∧ IsCompact Q ∧ Convex ℝ Q ∧ IsOpen V ∧
      0 < γ ∧ γ < ε / R ^ 2 ∧
      ConvexOn ℝ Q f ∧
      Metric.cthickening (τ 1) Q ⊆ V ∧
      ContDiffOn ℝ (⌈β⌉₊ - 1) f V ∧
      IsHigherOrderHolderSmoothOn (Metric.cthickening (τ 1) Q) β L f ∧
      (∀ y ∈ Metric.cthickening (τ 1) Q, ∀ w ∈ Metric.cthickening (τ 1) Q,
        |f y - f w| ≤ G * ‖y - w‖) ∧
      (1 : ℝ) ∈ Q ∧ (0 : ℝ) ∈ Q ∧ ‖(1 : ℝ) - 0‖ ≤ R ∧
      (∀ ω, x₁ ω ∈ Q) ∧
      AdversarialNoiseAssumptions P x r ξ ξ' e σ ∧
      1 ≤ N ∧
      theorem2IterationBound Q K β L G σ R ε ρ (finrank ℝ E) ≤ (N : ℝ) ∧
      ε < ∫ ω, (f (averagedIterate x N ω) - f 0) ∂P := by
  intro E Q V K f β L G σ R ε ρ τ N γ α Ω P r e ξ ξ' x₁ x
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1 : ℝ) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have : IsProbabilityMeasure
      ((TauCeti.Probability.uniformMeasure (-1 : ℝ) 1).prod
        (TauCeti.Probability.uniformSphereMeasure E)) := inferInstance
  have : IsProbabilityMeasure P := inferInstance
  have hQ_ne : Q.Nonempty := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have hQ_compact : IsCompact Q := isCompact_Icc
  have hQ_conv : Convex ℝ Q := convex_Icc 0 1
  have hK : IsPolyakTsybakovKernel β K :=
    isPolyakTsybakovKernel_polyakTsybakovKernel (by norm_num : (1 : ℝ) < β)
  have hτ₁_pos : 0 < τ 1 :=
    theorem1Tau_pos (by norm_num : (2 : ℝ) < β) (by norm_num : (0 : ℝ) < L)
      (by norm_num : (0 : ℝ) < σ) hK (by dsimp only [E]; simp) le_rfl
  have hx₁_mem : ∀ ω, x₁ ω ∈ Q := fun _ ↦ by
    dsimp only [x₁]
    exact Set.right_mem_Icc.mpr zero_le_one
  have hN_ge1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ge_bound : theorem2IterationBound Q K β L G σ R ε ρ (finrank ℝ E) ≤ (N : ℝ) := by
    have h1 := Nat.le_ceil (theorem2IterationBound Q K β L G σ R ε ρ (finrank ℝ E))
    have h2 : (Nat.ceil (theorem2IterationBound Q K β L G σ R ε ρ (finrank ℝ E)) : ℝ) ≤ (N : ℝ) :=
      Nat.cast_le.mpr (by omega)
    exact h1.trans h2
  have hγ_pos : 0 < γ := lt_min (by norm_num) (by positivity)
  have hγ_le_32 : γ ≤ 1 / 32 := min_le_left _ _
  have hγ_lt : γ < ε / R ^ 2 := lt_of_le_of_lt hγ_le_32 (by norm_num [ε, R])
  have hf_conv : ConvexOn ℝ Q f := convexOn_id hQ_conv
  have hfV : ContDiffOn ℝ (⌈β⌉₊ - 1) f V := contDiff_id.contDiffOn
  have hl_eq : ⌈β⌉₊ - 1 = 2 := by
    have hceil : ⌈(3 : ℝ)⌉₊ = 3 := by rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
    dsimp only [β]
    omega
  have hf_smooth : IsHigherOrderHolderSmoothOn (Metric.cthickening (τ 1) Q) β L f := by
    refine ⟨hfV.mono (subset_univ _), fun u _ v _ ↦ ?_⟩
    rw [hl_eq]
    have h0 : iteratedFDeriv ℝ 0 f u (fun _ : Fin 0 ↦ v - u) = u := by
      simp [f, iteratedFDeriv_zero_apply]
    have h1 : iteratedFDeriv ℝ 1 f u (fun _ : Fin 1 ↦ v - u) = v - u := by
      rw [iteratedFDeriv_one_apply]
      change fderiv ℝ (id : ℝ → ℝ) u (v - u) = v - u
      simp
    have h1_fn : iteratedFDeriv ℝ 1 f =
        fun _ : ℝ ↦ (continuousMultilinearCurryFin1 ℝ ℝ ℝ).symm (ContinuousLinearMap.id ℝ ℝ) := by
      funext w
      apply ContinuousMultilinearMap.ext
      intro z
      rw [iteratedFDeriv_one_apply]
      change fderiv ℝ (id : ℝ → ℝ) w (z 0) = z 0
      simp
    have h2 : iteratedFDeriv ℝ 2 f u (fun _ : Fin 2 ↦ v - u) = 0 := by
      rw [iteratedFDeriv_succ_apply_left, h1_fn, (hasFDerivAt_const _ u).fderiv]
      simp
    have hsum : ∑ j ∈ Finset.range 3, (1 / (j.factorial : ℝ)) *
        iteratedFDeriv ℝ j f u (fun _ : Fin j ↦ v - u) = v := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat]
      rw [h0, h1, h2]
      ring
    rw [hsum, sub_self, abs_zero]
    positivity
  have hf_lip : ∀ y ∈ Metric.cthickening (τ 1) Q, ∀ w ∈ Metric.cthickening (τ 1) Q,
      |f y - f w| ≤ G * ‖y - w‖ := by
    intro y _ w _
    dsimp only [E] at y w ⊢
    simp [f, G, Real.norm_eq_abs]
  have hmap_eval : ∀ k : ℕ,
      P.map (fun ω ↦ ω k) =
        (TauCeti.Probability.uniformMeasure (-1) 1).prod
          (TauCeti.Probability.uniformSphereMeasure E) :=
    fun k ↦ Measure.infinitePi_map_eval _ k
  have hr_meas : ∀ k : ℕ, Measurable (r k) := fun k ↦ measurable_fst.comp (measurable_pi_apply k)
  have he_meas : ∀ k : ℕ, Measurable (e k) := fun k ↦ measurable_snd.comp (measurable_pi_apply k)
  let stepMap (k : ℕ) (p : ℝ × (ℝ × sphere (0 : E) 1)) : ℝ :=
    let δ := (τ (k + 1) * p.2.1) • (p.2.2 : E)
    let y := regularizedObj f γ 1 (p.1 + δ) + 100
    let y' := regularizedObj f γ 1 (p.1 - δ) + 0
    let g := gradientEstimator (finrank ℝ E) K (τ (k + 1)) p.2.1 p.2.2 y y'
    GameTheory.hilbertProjection Q hQ_ne hQ_compact.isClosed.isComplete hQ_conv
      (p.1 - α (k + 1) • g)
  have hstep_meas : ∀ k : ℕ, Measurable (stepMap k) := by
    intro k
    refine (GameTheory.continuous_hilbertProjection Q hQ_ne hQ_compact.isClosed.isComplete
      hQ_conv).measurable.comp ?_
    have hcont_reg : Continuous (regularizedObj f γ 1) := by
      have : regularizedObj f γ 1 = fun z : ℝ ↦ z + (γ / 2) * (z - 1) ^ 2 := by
        ext z
        dsimp only [E, f]
        rw [regularizedObj_apply, Real.norm_eq_abs, sq_abs]
      rw [this]
      fun_prop
    have hcont_K : Continuous K := Polynomial.continuous_polyakTsybakovKernel 3
    have hcont_coe : Continuous (fun u : sphere (0 : E) 1 ↦ (u : E)) := continuous_subtype_val
    have hp1 : Measurable (fun p : ℝ × (ℝ × sphere (0 : E) 1) ↦ p.1) := measurable_fst
    have hp21 : Measurable (fun p : ℝ × (ℝ × sphere (0 : E) 1) ↦ p.2.1) :=
      measurable_fst.comp measurable_snd
    have hp22 : Measurable (fun p : ℝ × (ℝ × sphere (0 : E) 1) ↦ (p.2.2 : E)) :=
      hcont_coe.measurable.comp (measurable_snd.comp measurable_snd)
    have hδ : Measurable (fun p : ℝ × (ℝ × sphere (0 : E) 1) ↦
        (τ (k + 1) * p.2.1) • (p.2.2 : E)) :=
      (measurable_const.mul hp21).smul hp22
    have hy : Measurable (fun p : ℝ × (ℝ × sphere (0 : E) 1) ↦
        regularizedObj f γ 1 (p.1 + (τ (k + 1) * p.2.1) • (p.2.2 : E)) + 100) :=
      (hcont_reg.measurable.comp (hp1.add hδ)).add measurable_const
    have hy' : Measurable (fun p : ℝ × (ℝ × sphere (0 : E) 1) ↦
        regularizedObj f γ 1 (p.1 - (τ (k + 1) * p.2.1) • (p.2.2 : E)) + 0) :=
      (hcont_reg.measurable.comp (hp1.sub hδ)).add measurable_const
    have hg : Measurable (fun p : ℝ × (ℝ × sphere (0 : E) 1) ↦
        gradientEstimator (finrank ℝ E) K (τ (k + 1)) p.2.1 p.2.2
          (regularizedObj f γ 1 (p.1 + (τ (k + 1) * p.2.1) • (p.2.2 : E)) + 100)
          (regularizedObj f γ 1 (p.1 - (τ (k + 1) * p.2.1) • (p.2.2 : E)) + 0)) := by
      simp only [gradientEstimator_def]
      exact ((measurable_const.mul (hy.sub hy')).mul (hcont_K.measurable.comp hp21)).smul hp22
    exact hp1.sub (hg.const_smul (α (k + 1)))
  have hx_meas : ∀ m : ℕ, Measurable (x m) := by
    intro m
    induction m with
    | zero =>
      have : x 0 = fun _ ↦ (1 : ℝ) := by ext ω; simp [x, x₁]
      rw [this]
      exact measurable_const
    | succ m ihm =>
      have hfn : x (m + 1) = fun ω ↦ stepMap m (x m ω, ω (m + 1)) := by
        ext ω
        dsimp only [x, stepMap]
        rw [algorithm1Iterate_succ]
      rw [hfn]
      exact (hstep_meas m).comp (ihm.prodMk (measurable_pi_apply (m + 1)))
  let prefixIter (k : ℕ) : ℕ → (Π _ : Finset.range k, ℝ × sphere (0 : E) 1) → ℝ :=
    Nat.rec (fun _ ↦ 1) (fun m prev g ↦
      if hm : m + 1 < k then
        stepMap m (prev g, g ⟨m + 1, Finset.mem_range.mpr hm⟩)
      else 0)
  have hprefix_meas : ∀ (k m : ℕ), Measurable (prefixIter k m) := by
    intro k m
    induction m with
    | zero => exact measurable_const
    | succ m ihm =>
      by_cases hm : m + 1 < k
      · have hfn : prefixIter k (m + 1) = fun g ↦
            stepMap m (prefixIter k m g, g ⟨m + 1, Finset.mem_range.mpr hm⟩) := by
          ext g; dsimp only [prefixIter]; split_ifs; rfl
        rw [hfn]
        exact (hstep_meas m).comp
          (ihm.prodMk (measurable_pi_apply (⟨m + 1, Finset.mem_range.mpr hm⟩ : Finset.range k)))
      · have hfn : prefixIter k (m + 1) = fun _ ↦ 0 := by
          ext g; dsimp only [prefixIter]; split_ifs; rfl
        rw [hfn]
        exact measurable_const
  have hprefix_eq : ∀ (k m : ℕ), m < k → ∀ (ω : Ω),
      x m ω = prefixIter k m (fun j ↦ ω j.1) := by
    intro k m
    induction m with
    | zero => intro _ _; simp [x, x₁, prefixIter]
    | succ m ihm =>
      intro hm ω
      have h1 : x (m + 1) ω = stepMap m (x m ω, ω (m + 1)) := by
        dsimp only [x, stepMap]
        rw [algorithm1Iterate_succ]
      rw [h1, ihm (Nat.lt_of_succ_lt hm) ω]
      dsimp only [prefixIter]
      split_ifs
      rfl
  have hnoise : AdversarialNoiseAssumptions P x r ξ ξ' e σ := by
    refine ⟨by norm_num [σ], ?_, ?_, hx_meas, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k _
      refine ⟨(hr_meas k).aemeasurable, ?_⟩
      change P.map (Prod.fst ∘ fun ω ↦ ω k) = _
      rw [← Measure.map_map measurable_fst (measurable_pi_apply k), hmap_eval k,
        Measure.map_fst_prod, measure_univ, one_smul]
    · intro k _
      refine ⟨(he_meas k).aemeasurable, ?_⟩
      change P.map (Prod.snd ∘ fun ω ↦ ω k) = _
      rw [← Measure.map_map measurable_snd (measurable_pi_apply k), hmap_eval k,
        Measure.map_snd_prod, measure_univ, one_smul]
    · intro k _; exact memLp_const 100
    · intro k _; exact memLp_const 0
    · intro k _; norm_num [ξ, σ]
    · intro k _; norm_num [ξ', σ]
    · intro k hk
      have hind :=
        (ProbabilityTheory.iIndepFun_infinitePi
          (P := fun _ ↦
            (TauCeti.Probability.uniformMeasure (-1 : ℝ) 1).prod
              (TauCeti.Probability.uniformSphereMeasure E))
          (fun _ ↦ measurable_id)).indepFun_finset
          {k} (Finset.range k) (Finset.disjoint_singleton_left.mpr (by simp))
          (fun _ ↦ measurable_pi_apply _)
      have hkm : k - 1 < k := Nat.sub_lt (by omega) zero_lt_one
      have hhist_eq : (fun ω ↦ (x (k - 1) ω, ξ k ω, ξ' k ω)) =
          (fun g : Π _ : Finset.range k, ℝ × sphere (0 : E) 1 ↦
            (prefixIter k (k - 1) g, (100 : ℝ), (0 : ℝ))) ∘
            (fun ω (j : Finset.range k) ↦ ω j.1) := by
        ext ω <;> simp [hprefix_eq k (k - 1) hkm ω, ξ, ξ']
      have hre_eq : (fun ω ↦ (r k ω, e k ω)) =
          (fun g : Π _ : ({k} : Finset ℕ), ℝ × sphere (0 : E) 1 ↦
            g ⟨k, Finset.mem_singleton_self k⟩) ∘
            (fun ω (j : ({k} : Finset ℕ)) ↦ ω j.1) := by
        ext ω <;> rfl
      rw [hre_eq, hhist_eq]
      exact hind.comp
        (measurable_pi_apply (⟨k, Finset.mem_singleton_self k⟩ : ({k} : Finset ℕ)))
        ((hprefix_meas k (k - 1)).prodMk (measurable_const.prodMk measurable_const))
    · intro k _
      refine (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
        (hr_meas k).aemeasurable (he_meas k).aemeasurable).mpr ?_
      have hr_map : P.map (r k) = TauCeti.Probability.uniformMeasure (-1) 1 := by
        change P.map (Prod.fst ∘ fun ω ↦ ω k) = _
        rw [← Measure.map_map measurable_fst (measurable_pi_apply k), hmap_eval k,
          Measure.map_fst_prod, measure_univ, one_smul]
      have he_map : P.map (e k) = TauCeti.Probability.uniformSphereMeasure E := by
        change P.map (Prod.snd ∘ fun ω ↦ ω k) = _
        rw [← Measure.map_map measurable_snd (measurable_pi_apply k), hmap_eval k,
          Measure.map_snd_prod, measure_univ, one_smul]
      rw [hr_map, he_map]
      exact hmap_eval k
  have hK_eq : ∀ u : ℝ, K u = 3 * u := fun u ↦
    Polynomial.polyakTsybakovKernel_eq_of_mem_Icc_two_three (by norm_num [β] : β ∈ Set.Icc 2 3) u
  have hκ_eq : Polynomial.polyakTsybakovKappaSq K = 6 :=
    Polynomial.polyakTsybakovKappaSq_polyakTsybakovKernel_of_mem_Icc_two_three
      (by norm_num [β] : β ∈ Set.Icc 2 3)
  have hκβ_eq : Polynomial.polyakTsybakovKappaBeta β K = 6 / 5 := by
    rw [Polynomial.polyakTsybakovKappaBeta_def]
    have hfun : (fun u : ℝ ↦ |u| ^ β * |K u|) = fun u : ℝ ↦ (3 : ℝ) * u ^ 4 := by
      ext u
      rw [hK_eq u, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      have hβ3 : β = (3 : ℕ) := by norm_num [β]
      rw [hβ3, rpow_natCast]
      have hu4 : |u| ^ 3 * (3 * |u|) = 3 * |u| ^ 4 := by ring
      rw [hu4]
      have habs4 : |u| ^ 4 = u ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      rw [habs4]
    rw [hfun, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  have hτ₁_lt6 : τ 1 < 6 := by
    have hτ₁_val : τ 1 = (31250 : ℝ) ^ (1 / 6 : ℝ) := by
      dsimp only [τ, E]
      rw [theorem1Tau_def, hκ_eq, hκβ_eq, finrank_self]
      norm_num [β, L, σ]
    rw [hτ₁_val]
    have hpow : (31250 : ℝ) ^ (1 / 6 : ℝ) < ((6 : ℝ) ^ (6 : ℕ)) ^ (1 / 6 : ℝ) := by
      refine Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
    have h6 : ((6 : ℝ) ^ (6 : ℕ)) ^ (1 / 6 : ℝ) = 6 := by
      rw [← rpow_natCast (6 : ℝ) 6, ← rpow_mul (by norm_num)]
      norm_num
    linarith
  have hgood_step : ∀ (k : ℕ) (hk : k < N) (ω : Ω),
      r (k + 1) ω ∈ Icc (1 / 2 : ℝ) 1 → (e (k + 1) ω).1 = -1 → x (k + 1) ω = 1 := by
    intro k hk ω hr_mem he_eq
    have hx_mem : x k ω ∈ Q := algorithm1Iterate_mem hQ_ne hQ_compact.isClosed hQ_conv
      (finrank ℝ E) (regularizedObj f γ 1) K α τ r ξ ξ' e x₁ (hx₁_mem ω) k
    have hτk_pos : 0 < τ (k + 1) :=
      theorem1Tau_pos (by norm_num [β]) (by norm_num [L]) (by norm_num [σ]) hK
        (by dsimp only [E]; simp) (Nat.succ_le_succ (Nat.zero_le k))
    have hτk_le : τ (k + 1) ≤ τ 1 :=
      theorem1Tau_antitone (by norm_num [β]) K (finrank ℝ E) le_rfl
        (Nat.succ_le_succ (Nat.zero_le k))
    have hτk_lt6 : τ (k + 1) < 6 := lt_of_le_of_lt hτk_le hτ₁_lt6
    set z := x k ω
    set δ := τ (k + 1) * r (k + 1) ω * (-1 : ℝ)
    have hδ_abs : |δ| < 6 := by
      have hr_abs : |r (k + 1) ω| ≤ 1 := abs_le.mpr ⟨by linarith [hr_mem.1], hr_mem.2⟩
      rw [show δ = -(τ (k + 1) * r (k + 1) ω) by ring, abs_neg, abs_mul,
        abs_of_pos hτk_pos]
      calc τ (k + 1) * |r (k + 1) ω| ≤ τ (k + 1) * 1 := by gcongr
        _ < 6 := by linarith
    have hz0 : 0 ≤ z := hx_mem.1
    have hz1 : z ≤ 1 := hx_mem.2
    have h1γz : 0 ≤ 1 + γ * (z - 1) ∧ 1 + γ * (z - 1) ≤ 1 := by
      constructor
      · have : -1 ≤ z - 1 := by linarith
        nlinarith [hγ_pos, hγ_le_32]
      · have : z - 1 ≤ 0 := by linarith
        nlinarith [hγ_pos]
    have hdiff_reg : regularizedObj f γ 1 (z + δ) - regularizedObj f γ 1 (z - δ) =
        2 * δ * (1 + γ * (z - 1)) := by
      dsimp only [E] at z δ ⊢
      simp only [regularizedObj_apply, f, Real.norm_eq_abs, sq_abs]
      ring
    have hdiff_abs : |regularizedObj f γ 1 (z + δ) - regularizedObj f γ 1 (z - δ)| < 12 := by
      rw [hdiff_reg, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg h1γz.1]
      nlinarith [hδ_abs, h1γz.1, h1γz.2, abs_nonneg δ]
    have hy_diff : 88 < (regularizedObj f γ 1 (z + δ) + 100) -
        (regularizedObj f γ 1 (z - δ) + 0) := by
      have hlt := abs_lt.mp hdiff_abs
      linarith [hlt.1]
    have hK_ge : 3 / 2 ≤ K (r (k + 1) ω) := by
      rw [hK_eq]
      linarith [hr_mem.1]
    have hg_le : gradientEstimator (finrank ℝ E) K (τ (k + 1)) (r (k + 1) ω) (e (k + 1) ω)
        (regularizedObj f γ 1 (z + δ) + 100) (regularizedObj f γ 1 (z - δ) + 0) ≤ -11 := by
      rw [gradientEstimator_def, finrank_self, smul_eq_mul, he_eq, mul_neg_one]
      have hden_pos : 0 < 2 * τ (k + 1) := by positivity
      have hnum_ge : 88 * (3 / 2 : ℝ) ≤
          ((1 : ℕ) : ℝ) * ((regularizedObj f γ 1 (z + δ) + 100) -
            (regularizedObj f γ 1 (z - δ) + 0)) * K (r (k + 1) ω) := by
        rw [Nat.cast_one, one_mul]
        calc (88 : ℝ) * (3 / 2 : ℝ) ≤
              ((regularizedObj f γ 1 (z + δ) + 100) -
                (regularizedObj f γ 1 (z - δ) + 0)) * (3 / 2 : ℝ) := by gcongr
          _ ≤ ((regularizedObj f γ 1 (z + δ) + 100) -
                (regularizedObj f γ 1 (z - δ) + 0)) * K (r (k + 1) ω) := by gcongr
      have hdiv_ge : 88 * (3 / 2 : ℝ) / (2 * τ (k + 1)) ≤
          ((1 : ℕ) : ℝ) / (2 * τ (k + 1)) *
            ((regularizedObj f γ 1 (z + δ) + 100) - (regularizedObj f γ 1 (z - δ) + 0)) *
            K (r (k + 1) ω) := by
        rw [div_eq_mul_inv] at ⊢
        calc 88 * (3 / 2 : ℝ) * (2 * τ (k + 1))⁻¹
            ≤ ((1 : ℕ) : ℝ) * ((regularizedObj f γ 1 (z + δ) + 100) -
                (regularizedObj f γ 1 (z - δ) + 0)) * K (r (k + 1) ω) * (2 * τ (k + 1))⁻¹ := by
              gcongr
          _ = ((1 : ℕ) : ℝ) * (2 * τ (k + 1))⁻¹ *
                ((regularizedObj f γ 1 (z + δ) + 100) - (regularizedObj f γ 1 (z - δ) + 0)) *
                K (r (k + 1) ω) := by ring
      have h11 : (11 : ℝ) ≤ 88 * (3 / 2 : ℝ) / (2 * τ (k + 1)) := by
        rw [le_div_iff₀ hden_pos]
        linarith [hτk_lt6]
      linarith
    have hα_ge2 : 2 < α (k + 1) := by
      dsimp only [α]
      rw [theorem1Alpha_def]
      have hγk_pos : 0 < γ * ((k + 1 : ℕ) : ℝ) := by positivity
      have hγk_lt1 : γ * ((k + 1 : ℕ) : ℝ) < 1 := by
        have hkN : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by omega)
        have hγ_le2 : γ ≤ τ 1 / (200 * (N : ℝ)) := min_le_right _ _
        calc γ * ((k + 1 : ℕ) : ℝ) ≤ (τ 1 / (200 * (N : ℝ))) * (N : ℝ) := by gcongr
          _ = τ 1 / 200 := by field_simp [hN_pos.ne']
          _ < 6 / 200 := by linarith
          _ < 1 := by norm_num
      exact (lt_div_iff₀ hγk_pos).mpr (by linarith)
    have hz'_ge1 : 1 ≤ z - α (k + 1) •
        gradientEstimator (finrank ℝ E) K (τ (k + 1)) (r (k + 1) ω) (e (k + 1) ω)
          (regularizedObj f γ 1 (z + δ) + 100) (regularizedObj f γ 1 (z - δ) + 0) := by
      rw [smul_eq_mul]
      nlinarith [hz0, hg_le, hα_ge2]
    dsimp only [x]
    rw [algorithm1Iterate_succ]
    have hδ_eq : (τ (k + 1) * r (k + 1) ω) • (e (k + 1) ω : E) = δ := by
      rw [smul_eq_mul, he_eq]
    simp only [hδ_eq]
    symm
    refine (GameTheory.eq_hilbertProjection_iff hQ_ne hQ_compact.isClosed.isComplete hQ_conv).mpr
      ⟨Set.right_mem_Icc.mpr zero_le_one, fun w hw ↦ ?_⟩
    dsimp only [E] at w ⊢
    rw [RCLike.inner_apply, conj_trivial]
    have hw1 : w - 1 ≤ 0 := by linarith [hw.2]
    change 1 ≤ _ at hz'_ge1
    exact mul_nonpos_of_nonpos_of_nonneg hw1 (by linarith [hz'_ge1])
  have hsphere_neg : TauCeti.Probability.uniformSphereMeasure E {u : sphere (0 : E) 1 | u.1 = -1} =
      1 / 2 := by
    let negIso : E ≃ₗᵢ[ℝ] E :=
      { toFun := Neg.neg
        invFun := Neg.neg
        left_inv := neg_neg
        right_inv := neg_neg
        map_add' := neg_add
        map_smul' := fun c u ↦ by simp
        norm_map' := norm_neg }
    have hmap_neg := negIso.map_uniformSphereMeasure
    let Spos : Set (sphere (0 : E) 1) := {u | u.1 = 1}
    let Sneg : Set (sphere (0 : E) 1) := {u | u.1 = -1}
    have hSneg_meas : MeasurableSet Sneg :=
      (measurableSet_singleton (-1 : ℝ)).preimage continuous_subtype_val.measurable
    have hpre : (Subtype.map negIso fun _ h ↦ by simpa [negIso] using h :
        sphere (0 : E) 1 → sphere (0 : E) 1) ⁻¹' Sneg = Spos := by
      ext u
      change -u.1 = -1 ↔ u.1 = 1
      constructor <;> intro h <;> linarith
    have hSpos_eq_Sneg : TauCeti.Probability.uniformSphereMeasure E Spos =
        TauCeti.Probability.uniformSphereMeasure E Sneg := by
      have h0 := congrArg (fun μ : Measure (sphere (0 : E) 1) ↦ μ Sneg) hmap_neg
      rw [Measure.map_apply (Continuous.measurable (by fun_prop)) hSneg_meas, hpre] at h0
      exact h0
    have huniv : Spos ∪ Sneg = Set.univ := by
      ext u
      simp only [Set.mem_union, Set.mem_univ, iff_true]
      have hu : |u.1| = 1 := by
        dsimp only [E] at u
        rw [← Real.norm_eq_abs]
        exact mem_sphere_zero_iff_norm.mp u.2
      exact abs_eq zero_le_one |>.mp hu
    have hdisj : Disjoint Spos Sneg := by
      rw [Set.disjoint_iff]
      intro u ⟨h1, h2⟩
      change (u : ℝ) = 1 at h1
      change (u : ℝ) = -1 at h2
      linarith
    have hsum : TauCeti.Probability.uniformSphereMeasure E Spos +
        TauCeti.Probability.uniformSphereMeasure E Sneg = 1 := by
      rw [← measure_union hdisj hSneg_meas, huniv, measure_univ]
    rw [hSpos_eq_Sneg] at hsum
    have h2 : (2 : ℝ≥0∞) * TauCeti.Probability.uniformSphereMeasure E Sneg = 1 := by
      rw [two_mul]; exact hsum
    calc TauCeti.Probability.uniformSphereMeasure E Sneg
        = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * TauCeti.Probability.uniformSphereMeasure E Sneg) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
      _ = (2 : ℝ≥0∞)⁻¹ * 1 := by rw [h2]
      _ = 1 / 2 := by rw [mul_one, one_div]
  have hu_ge : ENNReal.ofReal (1 / 4 : ℝ) ≤
      TauCeti.Probability.uniformMeasure (-1 : ℝ) 1 (Set.Icc (1 / 2) 1) := by
    have hIci := TauCeti.Probability.uniformMeasure_Ici (a := (-1 : ℝ)) (b := 1) (t := 1 / 2)
      (by norm_num) (by norm_num)
    have hval : ((1 : ℝ) - 1 / 2) / (1 - (-1)) = 1 / 4 := by norm_num
    rw [hval] at hIci
    rw [← hIci]
    have hae : TauCeti.Probability.uniformMeasure (-1 : ℝ) 1 (Ici (1 / 2)) =
        TauCeti.Probability.uniformMeasure (-1 : ℝ) 1 (Ici (1 / 2) ∩ Ioc (-1) 1) := by
      refine measure_congr ?_
      filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := (-1 : ℝ)) (b := 1)]
        with u hu
      exact ⟨fun h ↦ ⟨h, hu⟩, fun h ↦ h.1⟩
    rw [hae]
    refine measure_mono fun u ⟨hu1, hu2⟩ ↦ ⟨hu1, hu2.2⟩
  have hx_int_ge : ∀ m ∈ Finset.range N, 1 / 8 ≤ ∫ ω, x m ω ∂P := by
    intro m hm
    have hm_lt : m < N := Finset.mem_range.mp hm
    cases m with
    | zero =>
      have hx0 : ∀ ω, x 0 ω = 1 := fun _ ↦ by simp [x, x₁]
      simp_rw [hx0]
      rw [integral_const, probReal_univ, one_smul]
      norm_num
    | succ k =>
      let A : Set Ω := {ω : Ω | r (k + 1) ω ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ (e (k + 1) ω).1 = -1}
      have hA_eq : A = (fun ω ↦ ω (k + 1)) ⁻¹'
          (Set.Icc (1 / 2 : ℝ) 1 ×ˢ {u : sphere (0 : E) 1 | u.1 = -1}) := rfl
      have hS_meas : MeasurableSet
          (Set.Icc (1 / 2 : ℝ) 1 ×ˢ {u : sphere (0 : E) 1 | u.1 = -1}) :=
        measurableSet_Icc.prod
          ((measurableSet_singleton (-1 : ℝ)).preimage continuous_subtype_val.measurable)
      have hA_meas : MeasurableSet A := by
        rw [hA_eq]
        exact hS_meas.preimage (measurable_pi_apply (k + 1))
      have hPA_ge : (1 / 8 : ℝ) ≤ P.real A := by
        have hPA_eq : P A =
            TauCeti.Probability.uniformMeasure (-1 : ℝ) 1 (Set.Icc (1 / 2) 1) *
              TauCeti.Probability.uniformSphereMeasure E {u : sphere (0 : E) 1 | u.1 = -1} := by
          rw [hA_eq, ← Measure.map_apply (measurable_pi_apply (k + 1)) hS_meas, hmap_eval (k + 1),
            Measure.prod_prod]
        have hPA_enn : ENNReal.ofReal (1 / 8 : ℝ) ≤ P A := by
          rw [hPA_eq, hsphere_neg]
          have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
            rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
              ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat, one_div]
          have h18 : ENNReal.ofReal (1 / 8 : ℝ) = ENNReal.ofReal (1 / 4 : ℝ) * (1 / 2 : ℝ≥0∞) := by
            rw [hhalf, ← ENNReal.ofReal_mul (by norm_num)]
            norm_num
          rw [h18]
          gcongr
        calc (1 / 8 : ℝ) = (ENNReal.ofReal (1 / 8 : ℝ)).toReal := by norm_num
          _ ≤ (P A).toReal := ENNReal.toReal_mono (measure_ne_top P A) hPA_enn
      have hx_mem_k1 : ∀ ω, x (k + 1) ω ∈ Q := fun ω ↦
        algorithm1Iterate_mem hQ_ne hQ_compact.isClosed hQ_conv (finrank ℝ E)
          (regularizedObj f γ 1) K α τ r ξ ξ' e x₁ (hx₁_mem ω) (k + 1)
      have hx_int : Integrable (x (k + 1)) P :=
        Integrable.of_bound (hx_meas (k + 1)).aestronglyMeasurable 1
          (ae_of_all P fun ω ↦ by
            dsimp only [E]
            rw [Real.norm_eq_abs]
            exact abs_le.mpr ⟨by linarith [(hx_mem_k1 ω).1], (hx_mem_k1 ω).2⟩)
      have hg_int : Integrable (A.indicator (fun _ ↦ (1 : ℝ))) P :=
        (integrable_const (1 : ℝ)).indicator hA_meas
      have hg_le : ∀ ω, A.indicator (fun _ ↦ (1 : ℝ)) ω ≤ x (k + 1) ω := by
        intro ω
        by_cases hω : ω ∈ A
        · simp only [Set.indicator_of_mem hω]
          rw [hgood_step k (by omega) ω hω.1 hω.2]
        · simp only [Set.indicator_of_notMem hω]
          exact (hx_mem_k1 ω).1
      have hint_le : ∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂P ≤ ∫ ω, x (k + 1) ω ∂P :=
        integral_mono hg_int hx_int hg_le
      rw [show (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω) = A.indicator 1 from rfl,
        integral_indicator_one hA_meas] at hint_le
      exact hPA_ge.trans hint_le
  have hx_all_int : ∀ m : ℕ, Integrable (x m) P := by
    intro m
    refine Integrable.of_bound (hx_meas m).aestronglyMeasurable 1 (ae_of_all P fun ω ↦ ?_)
    have hm_mem : x m ω ∈ Q := algorithm1Iterate_mem hQ_ne hQ_compact.isClosed hQ_conv
      (finrank ℝ E) (regularizedObj f γ 1) K α τ r ξ ξ' e x₁ (hx₁_mem ω) m
    dsimp only [E]
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hm_mem.1], hm_mem.2⟩
  have hsum_range_int : ∀ M : ℕ, Integrable (fun ω ↦ ∑ m ∈ Finset.range M, x m ω) P := by
    intro M
    induction M with
    | zero => simp
    | succ k ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (hx_all_int k)
  have hsum_range_integral : ∀ M : ℕ,
      (∫ ω, (∑ m ∈ Finset.range M, x m ω) ∂P) = ∑ m ∈ Finset.range M, ∫ ω, x m ω ∂P := by
    intro M
    induction M with
    | zero => simp
    | succ k ih =>
      simp only [Finset.sum_range_succ]
      rw [integral_add (hsum_range_int k) (hx_all_int k), ih]
  have hsum_ge : (N : ℝ) * (1 / 8 : ℝ) ≤ ∑ m ∈ Finset.range N, ∫ ω, x m ω ∂P := by
    calc (N : ℝ) * (1 / 8 : ℝ)
        = ∑ _ ∈ Finset.range N, (1 / 8 : ℝ) := by simp
      _ ≤ ∑ m ∈ Finset.range N, ∫ ω, x m ω ∂P := Finset.sum_le_sum hx_int_ge
  have hLHS_ge : (1 / 8 : ℝ) ≤ ∫ ω, (f (averagedIterate x N ω) - f 0) ∂P := by
    have hfun : (fun ω ↦ f (averagedIterate x N ω) - f 0) =
        fun ω ↦ (1 / (N : ℝ)) * ∑ m ∈ Finset.range N, x m ω := by
      ext ω
      simp [f, averagedIterate_def, smul_eq_mul]
    rw [hfun, integral_const_mul, hsum_range_integral N]
    calc (1 / 8 : ℝ) = (1 / (N : ℝ)) * ((N : ℝ) * (1 / 8 : ℝ)) := by
          field_simp [hN_pos.ne']
      _ ≤ (1 / (N : ℝ)) * ∑ m ∈ Finset.range N, ∫ ω, x m ω ∂P := by
          gcongr
  refine ⟨inferInstance, by dsimp only [E]; simp, hQ_ne, hQ_compact, hQ_conv, isOpen_univ,
    hγ_pos, hγ_lt, hf_conv, subset_univ _, hfV, hf_smooth, hf_lip,
    Set.right_mem_Icc.mpr zero_le_one, Set.left_mem_Icc.mpr zero_le_one, by norm_num [R],
    hx₁_mem, hnoise, hN_ge1, hN_ge_bound,
    by dsimp only [ε]; linarith [hLHS_ge]⟩

/-- The quadratic test objective `f(x) = (1/4) x₁² + x₂² + 4 x₃²` on `EuclideanSpace ℝ (Fin 3)`
from Section 4 (`main.tex` line 646). -/
@[expose] noncomputable def section4QuadraticObj (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 4 : ℝ) * x 0 ^ 2 + x 1 ^ 2 + 4 * x 2 ^ 2

/-- Non-vacuity check on the Section 4 quadratic objective `section4QuadraticObj` on the unit
Euclidean ball `closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1` with the degree-2 Legendre kernel
`Polynomial.polyakTsybakovKernel 3`: all domain, strong-convexity, higher-order smoothness,
Lipschitz, and kernel admissibility hypotheses hold jointly. -/
theorem section4QuadraticObj_joint_hypotheses :
    let Q : Set (EuclideanSpace ℝ (Fin 3)) := closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1
    let K := Polynomial.polyakTsybakovKernel 3
    let τ₁ := theorem1Tau K 3 1 1 3 1
    1 ≤ finrank ℝ (EuclideanSpace ℝ (Fin 3)) ∧ Q.Nonempty ∧ IsCompact Q ∧ Convex ℝ Q ∧
      StrongConvexOn Q (1 / 2 : ℝ) section4QuadraticObj ∧
      IsHigherOrderHolderSmoothOn (Metric.cthickening τ₁ Q) 3 1 section4QuadraticObj ∧
      (∀ y ∈ Metric.cthickening τ₁ Q, ∀ w ∈ Metric.cthickening τ₁ Q,
        |section4QuadraticObj y - section4QuadraticObj w| ≤ 11 * (1 + τ₁) * ‖y - w‖) ∧
      IsPolyakTsybakovKernel 3 K := by
  intro Q K τ₁
  have hQ_ne : Q.Nonempty := ⟨0, mem_closedBall_self zero_le_one⟩
  have hQ_comp : IsCompact Q := isCompact_closedBall 0 1
  have hK : IsPolyakTsybakovKernel 3 K :=
    isPolyakTsybakovKernel_polyakTsybakovKernel (by norm_num)
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hτ₁_pos : 0 < τ₁ := theorem1Tau_pos (by norm_num) zero_lt_one zero_lt_one hK
    (by omega) le_rfl
  refine ⟨by omega, hQ_ne, hQ_comp, convex_closedBall 0 1, ?_, ?_, ?_, hK⟩
  · -- `(1/2)`-strong convexity via the exact quadratic parallelogram identity
    refine ⟨convex_closedBall 0 1, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hquad_id : ∀ t s : ℝ,
        (a * t + b * s) ^ 2 = a * t ^ 2 + b * s ^ 2 - a * b * (t - s) ^ 2 := by
      intro t s
      calc (a * t + b * s) ^ 2
          = (a + b) * (a * t ^ 2 + b * s ^ 2) - a * b * (t - s) ^ 2 := by ring
        _ = 1 * (a * t ^ 2 + b * s ^ 2) - a * b * (t - s) ^ 2 := by rw [hab]
        _ = a * t ^ 2 + b * s ^ 2 - a * b * (t - s) ^ 2 := by ring
    have hnorm_xy : ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    simp only [smul_eq_mul, section4QuadraticObj, PiLp.add_apply, PiLp.smul_apply]
    rw [hquad_id (x 0) (y 0), hquad_id (x 1) (y 1), hquad_id (x 2) (y 2), hnorm_xy]
    have hab_nn : 0 ≤ a * b := mul_nonneg ha hb
    have h0_nn : 0 ≤ (x 0 - y 0) ^ 2 := sq_nonneg _
    have h1_nn : 0 ≤ (x 1 - y 1) ^ 2 := sq_nonneg _
    have h2_nn : 0 ≤ (x 2 - y 2) ^ 2 := sq_nonneg _
    nlinarith
  · -- Quadratic polynomial has vanishing 3rd derivatives, hence belongs to `\mathcal{F}_3(1)`
    have hcoord_cd : ∀ (i : Fin 3) (c : ℝ),
        ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin 3) ↦
          c * (EuclideanSpace.proj i y) ^ 2) := by
      intro i c
      fun_prop
    have hsmooth : ContDiff ℝ (⊤ : ℕ∞) section4QuadraticObj := by
      have heq : section4QuadraticObj = fun y : EuclideanSpace ℝ (Fin 3) ↦
          (1 / 4 : ℝ) * (EuclideanSpace.proj (0 : Fin 3) y) ^ 2 +
          (EuclideanSpace.proj (1 : Fin 3) y) ^ 2 +
          4 * (EuclideanSpace.proj (2 : Fin 3) y) ^ 2 := by
        ext y; simp [section4QuadraticObj]
      rw [heq]
      exact ((hcoord_cd 0 (1 / 4)).add (by simpa using hcoord_cd 1 1)).add (hcoord_cd 2 4)
    have hl_eq : ⌈(3 : ℝ)⌉₊ - 1 = 2 := by
      have hc : ⌈(3 : ℝ)⌉₊ = 3 := by
        rw [Nat.ceil_eq_iff (by norm_num)]
        norm_num
      omega
    refine ⟨(hsmooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn, fun x _ z _ ↦ ?_⟩
    rw [hl_eq]
    let E := EuclideanSpace ℝ (Fin 3)
    have hrem0 : section4QuadraticObj z -
        ∑ j ∈ Finset.range 3,
          (1 / (j.factorial : ℝ)) *
            iteratedFDeriv ℝ j section4QuadraticObj x (fun _ : Fin j ↦ z - x) = 0 := by
      have hcoord_exact : ∀ (i : Fin 3) (c : ℝ),
          c * z i ^ 2 = ∑ j ∈ Finset.range 3,
            (1 / (j.factorial : ℝ)) *
              iteratedFDeriv ℝ j (fun y : E ↦ c * (EuclideanSpace.proj i y) ^ 2) x
                (fun _ : Fin j ↦ z - x) := by
        intro i c
        let L : E →L[ℝ] ℝ := EuclideanSpace.proj i
        have hcomp : (fun y : E ↦ c * (EuclideanSpace.proj i y) ^ 2) =
            (fun t : ℝ ↦ c * t ^ 2) ∘ L := rfl
        have h1d : ∀ j : ℕ,
            iteratedFDeriv ℝ j (fun y : E ↦ c * (EuclideanSpace.proj i y) ^ 2) x
              (fun _ : Fin j ↦ z - x) =
            iteratedDeriv j (fun t : ℝ ↦ c * t ^ 2) (L x) * (L (z - x)) ^ j := by
          intro j
          rw [hcomp, L.iteratedFDeriv_comp_right
              (by fun_prop : ContDiff ℝ ⊤ fun t : ℝ ↦ c * t ^ 2) x (i := j) le_top,
            ContinuousMultilinearMap.compContinuousLinearMap_apply]
          have hsmul : (fun _ : Fin j ↦ L (z - x)) = fun _ : Fin j ↦ (L (z - x)) • (1 : ℝ) := by
            ext; simp
          rw [hsmul, ContinuousMultilinearMap.map_smul_univ, iteratedDeriv_eq_iteratedFDeriv]
          simp [smul_eq_mul, mul_comm]
        simp_rw [h1d, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        have hd0 : iteratedDeriv 0 (fun t : ℝ ↦ c * t ^ 2) (L x) = c * (L x) ^ 2 := rfl
        have hd1 : iteratedDeriv 1 (fun t : ℝ ↦ c * t ^ 2) (L x) = 2 * c * L x := by
          rw [iteratedDeriv_one]
          have hd : HasDerivAt (fun t : ℝ ↦ c * t ^ 2) (2 * c * L x) (L x) := by
            simpa [mul_assoc, mul_comm, mul_left_comm] using
              ((hasDerivAt_pow 2 (L x)).const_mul c)
          exact hd.deriv
        have hd2 : iteratedDeriv 2 (fun t : ℝ ↦ c * t ^ 2) (L x) = 2 * c := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
          have hfn : deriv (fun t : ℝ ↦ c * t ^ 2) = fun t : ℝ ↦ 2 * c * t := by
            ext t
            have hd : HasDerivAt (fun s : ℝ ↦ c * s ^ 2) (2 * c * t) t := by
              simpa [mul_assoc, mul_comm, mul_left_comm] using
                ((hasDerivAt_pow 2 t).const_mul c)
            exact hd.deriv
          rw [hfn]
          have hd : HasDerivAt (fun t : ℝ ↦ 2 * c * t) (2 * c) (L x) := by
            simpa using (hasDerivAt_id (L x)).const_mul (2 * c)
          exact hd.deriv
        rw [hd0, hd1, hd2]
        have hLx : L (z - x) = z i - x i := map_sub L z x
        change c * z i ^ 2 =
          (1 / (0 : ℕ).factorial) * (c * x i ^ 2 * (z i - x i) ^ 0) +
          (1 / (1 : ℕ).factorial) * (2 * c * x i * (z i - x i) ^ 1) +
          (1 / (2 : ℕ).factorial) * (2 * c * (z i - x i) ^ 2)
        norm_num
        ring
      have h0 := hcoord_exact 0 (1 / 4 : ℝ)
      have h1 := hcoord_exact 1 1
      have h2 := hcoord_exact 2 4
      have hsum3 : ∀ j ∈ Finset.range 3,
          iteratedFDeriv ℝ j section4QuadraticObj x =
            iteratedFDeriv ℝ j
              (fun y : E ↦ (1 / 4 : ℝ) * (EuclideanSpace.proj (0 : Fin 3) y) ^ 2) x +
            iteratedFDeriv ℝ j
              (fun y : E ↦ (1 : ℝ) * (EuclideanSpace.proj (1 : Fin 3) y) ^ 2) x +
            iteratedFDeriv ℝ j
              (fun y : E ↦ (4 : ℝ) * (EuclideanSpace.proj (2 : Fin 3) y) ^ 2) x := by
        intro j _
        have hfn_eq : section4QuadraticObj =
            (fun y : E ↦ (1 / 4 : ℝ) * (EuclideanSpace.proj (0 : Fin 3) y) ^ 2) +
            ((fun y : E ↦ (1 : ℝ) * (EuclideanSpace.proj (1 : Fin 3) y) ^ 2) +
              (fun y : E ↦ (4 : ℝ) * (EuclideanSpace.proj (2 : Fin 3) y) ^ 2)) := by
          ext y; simp [section4QuadraticObj, add_assoc]
        have h0cd : ContDiffAt ℝ (↑j)
            (fun y : E ↦ (1 / 4 : ℝ) * (EuclideanSpace.proj (0 : Fin 3) y) ^ 2) x :=
          (hcoord_cd 0 (1 / 4)).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
        have h1cd : ContDiffAt ℝ (↑j)
            (fun y : E ↦ (1 : ℝ) * (EuclideanSpace.proj (1 : Fin 3) y) ^ 2) x :=
          (hcoord_cd 1 1).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
        have h2cd : ContDiffAt ℝ (↑j)
            (fun y : E ↦ (4 : ℝ) * (EuclideanSpace.proj (2 : Fin 3) y) ^ 2) x :=
          (hcoord_cd 2 4).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
        have h12 : iteratedFDeriv ℝ j
            (fun x : E ↦ (1 : ℝ) * (EuclideanSpace.proj (1 : Fin 3) x) ^ 2 +
              (4 : ℝ) * (EuclideanSpace.proj (2 : Fin 3) x) ^ 2) x =
            iteratedFDeriv ℝ j (fun y : E ↦ (1 : ℝ) * (EuclideanSpace.proj (1 : Fin 3) y) ^ 2) x +
            iteratedFDeriv ℝ j (fun y : E ↦ (4 : ℝ) * (EuclideanSpace.proj (2 : Fin 3) y) ^ 2) x :=
          iteratedFDeriv_add_apply h1cd h2cd
        rw [hfn_eq]
        exact (iteratedFDeriv_add_apply h0cd (h1cd.add h2cd)).trans (by rw [h12, add_assoc])
      calc section4QuadraticObj z -
            ∑ j ∈ Finset.range 3,
              (1 / (j.factorial : ℝ)) *
                iteratedFDeriv ℝ j section4QuadraticObj x (fun _ : Fin j ↦ z - x)
          = ((1 / 4 : ℝ) * z 0 ^ 2 + (1 : ℝ) * z 1 ^ 2 + (4 : ℝ) * z 2 ^ 2) -
              ((∑ j ∈ Finset.range 3, (1 / (j.factorial : ℝ)) *
                  iteratedFDeriv ℝ j
                    (fun y : E ↦ (1 / 4 : ℝ) * (EuclideanSpace.proj (0 : Fin 3) y) ^ 2) x
                    (fun _ : Fin j ↦ z - x)) +
               (∑ j ∈ Finset.range 3, (1 / (j.factorial : ℝ)) *
                  iteratedFDeriv ℝ j
                    (fun y : E ↦ (1 : ℝ) * (EuclideanSpace.proj (1 : Fin 3) y) ^ 2) x
                    (fun _ : Fin j ↦ z - x)) +
               (∑ j ∈ Finset.range 3, (1 / (j.factorial : ℝ)) *
                  iteratedFDeriv ℝ j
                    (fun y : E ↦ (4 : ℝ) * (EuclideanSpace.proj (2 : Fin 3) y) ^ 2) x
                    (fun _ : Fin j ↦ z - x))) := by
              congr 1
              · simp [section4QuadraticObj]
              · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                rw [hsum3 j hj]
                simp only [add_apply]
                ring
        _ = 0 := by linarith
    rw [hrem0, abs_zero]
    positivity
  · -- Explicit `11 * (1 + τ₁)`-Lipschitz bound on `Metric.cthickening τ₁ Q`
    intro y hy w hw
    have hnorm_le : ∀ z ∈ Metric.cthickening τ₁ Q, ‖z‖ ≤ 1 + τ₁ := by
      intro z hz
      obtain ⟨qz, hqz, hdist_eq⟩ := hQ_comp.exists_infEDist_eq_edist hQ_ne z
      have hzq : ‖z - qz‖ ≤ τ₁ := by
        rw [← dist_eq_norm]
        have hed : ENNReal.ofReal (dist z qz) ≤ ENNReal.ofReal τ₁ := by
          rw [← edist_dist, ← hdist_eq]
          exact Metric.mem_cthickening_iff.mp hz
        exact (ENNReal.ofReal_le_ofReal_iff hτ₁_pos.le).mp hed
      have hqz_norm : ‖qz‖ ≤ 1 := by simpa [Q] using hqz
      calc ‖z‖ = ‖(z - qz) + qz‖ := by congr 1; abel
        _ ≤ ‖z - qz‖ + ‖qz‖ := norm_add_le _ _
        _ ≤ τ₁ + 1 := add_le_add hzq hqz_norm
        _ = 1 + τ₁ := add_comm _ _
    have hy_norm : ‖y‖ ≤ 1 + τ₁ := hnorm_le y hy
    have hw_norm : ‖w‖ ≤ 1 + τ₁ := hnorm_le w hw
    have hcoord_sq : ∀ (i : Fin 3) (c : ℝ), 0 ≤ c →
        |c * y i ^ 2 - c * w i ^ 2| ≤ 2 * c * (1 + τ₁) * ‖y - w‖ := by
      intro i c hc
      have hyi : |y i| ≤ 1 + τ₁ :=
        (Real.norm_eq_abs (y i) ▸ PiLp.norm_apply_le y i).trans hy_norm
      have hwi : |w i| ≤ 1 + τ₁ :=
        (Real.norm_eq_abs (w i) ▸ PiLp.norm_apply_le w i).trans hw_norm
      have hdiffi : |y i - w i| ≤ ‖y - w‖ := by
        have h := PiLp.norm_apply_le (y - w) i
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using h
      have hfac : c * y i ^ 2 - c * w i ^ 2 = c * ((y i - w i) * (y i + w i)) := by ring
      rw [hfac, abs_mul, abs_mul, abs_of_nonneg hc]
      have hsumi : |y i + w i| ≤ 2 * (1 + τ₁) := by
        calc |y i + w i| ≤ |y i| + |w i| := abs_add_le _ _
          _ ≤ (1 + τ₁) + (1 + τ₁) := add_le_add hyi hwi
          _ = 2 * (1 + τ₁) := by ring
      calc c * (|y i - w i| * |y i + w i|)
          ≤ c * (‖y - w‖ * (2 * (1 + τ₁))) := by gcongr
        _ = 2 * c * (1 + τ₁) * ‖y - w‖ := by ring
    have h0 := hcoord_sq 0 (1 / 4 : ℝ) (by norm_num)
    have h1 := hcoord_sq 1 1 zero_le_one
    have h2 := hcoord_sq 2 4 (by norm_num)
    have hsplit : section4QuadraticObj y - section4QuadraticObj w =
        ((1 / 4 : ℝ) * y 0 ^ 2 - (1 / 4 : ℝ) * w 0 ^ 2) +
        ((1 : ℝ) * y 1 ^ 2 - (1 : ℝ) * w 1 ^ 2) +
        ((4 : ℝ) * y 2 ^ 2 - (4 : ℝ) * w 2 ^ 2) := by
      dsimp only [section4QuadraticObj]; ring
    rw [hsplit]
    calc |((1 / 4 : ℝ) * y 0 ^ 2 - (1 / 4 : ℝ) * w 0 ^ 2) +
            ((1 : ℝ) * y 1 ^ 2 - (1 : ℝ) * w 1 ^ 2) +
            ((4 : ℝ) * y 2 ^ 2 - (4 : ℝ) * w 2 ^ 2)|
        ≤ |((1 / 4 : ℝ) * y 0 ^ 2 - (1 / 4 : ℝ) * w 0 ^ 2) +
              ((1 : ℝ) * y 1 ^ 2 - (1 : ℝ) * w 1 ^ 2)| +
            |(4 : ℝ) * y 2 ^ 2 - (4 : ℝ) * w 2 ^ 2| := abs_add_le _ _
      _ ≤ |(1 / 4 : ℝ) * y 0 ^ 2 - (1 / 4 : ℝ) * w 0 ^ 2| +
            |(1 : ℝ) * y 1 ^ 2 - (1 : ℝ) * w 1 ^ 2| +
            |(4 : ℝ) * y 2 ^ 2 - (4 : ℝ) * w 2 ^ 2| := by gcongr; exact abs_add_le _ _
      _ ≤ 2 * (1 / 4 : ℝ) * (1 + τ₁) * ‖y - w‖ +
            2 * (1 : ℝ) * (1 + τ₁) * ‖y - w‖ +
            2 * (4 : ℝ) * (1 + τ₁) * ‖y - w‖ := by linarith
      _ = (21 / 2 : ℝ) * (1 + τ₁) * ‖y - w‖ := by ring
      _ ≤ 11 * (1 + τ₁) * ‖y - w‖ := by
          have : 0 ≤ (1 + τ₁) * ‖y - w‖ := by positivity
          linarith

end DiscrepancyWitnessesAndNonVacuity

end

end Papers.arxiv_2101_03821
