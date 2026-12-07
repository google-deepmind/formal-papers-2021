module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabdolla Akishev, "On exact estimates of
   the order of approximation of functions of several variables in the anisotropic
   Lorentz-Zygmund space", arXiv:2106.07188, https://arxiv.org/abs/2106.07188, DOI:
   https://doi.org/10.62918/hjma.v4i1.51. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Holder
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Mixed-Norm Sequence Spaces $\ell_{\bar{\theta}}(\mathbb{Z}_+^m)$

This module formalizes the mixed-norm sequence spaces $\ell_{\bar{\theta}}(\mathbb{Z}_+^m)$
from the Introduction of Gabdolla Akishev, *"On exact estimates of the order of approximation of
functions of several variables in the anisotropic Lorentz-Zygmund space"*, `arXiv:2106.07188v2`,
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2106.07188».eSeqNorm1D`, `Papers.«arxiv-2106.07188».eMixedSeqNorm`,
  `Papers.«arxiv-2106.07188».mixedSeqNorm`, `Papers.«arxiv-2106.07188».MemMixedSeq`:
  iterated mixed $\ell_{\bar{\theta}}(\mathbb{Z}_+^m)$ quasi-norms with coordinate `0` innermost
  and coordinate `m - 1` outermost, covering $0 < \theta_j \le \infty$.
* `Papers.«arxiv-2106.07188».dualGapExponent`,
  `Papers.«arxiv-2106.07188».eMixedSeqNorm_mul_le_dualGap`,
  `Papers.«arxiv-2106.07188».eMixedSeqNorm_schurProd_le`:
  coordinatewise generalized Hölder / monotonicity inequality and separable Schur operator bound
  on mixed sequence spaces.

## Source correspondence

* Mixed sequence norm $\ell_{\bar{p}}(\mathbb{Z}_+^m)$ (Introduction, pp. 2–3, lines 140–159, 204):
  `eSeqNorm1D`, `eMixedSeqNorm`, `mixedSeqNorm`, `MemMixedSeq`, `eMixedSeqNorm_top`,
  `eMixedSeqNorm_succ_ofReal`.
-/

public section

open scoped ENNReal NNReal

namespace Papers.arxiv_2106_07188

/-! ### Mixed-Norm Sequence Space API -/

/-- One-dimensional sequence quasi-norm on `ℕ` with exponent `θ ∈ [0, ∞]`, defined via
`MeasureTheory.eLpNorm` with respect to counting measure. -/
noncomputable def eSeqNorm1D (θ : ℝ≥0∞) (u : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  MeasureTheory.eLpNorm u θ MeasureTheory.Measure.count

/-- Unfolding lemma for `eSeqNorm1D`. -/
theorem eSeqNorm1D_def (θ : ℝ≥0∞) (u : ℕ → ℝ≥0∞) :
    eSeqNorm1D θ u = MeasureTheory.eLpNorm u θ MeasureTheory.Measure.count := by
  rfl

/-- Iterated mixed sequence quasi-norm on `Fin m → ℕ` with exponent tuple `θ : Fin m → ℝ≥0∞`,
evaluating coordinate `0` innermost and coordinate `m - 1` outermost. -/
noncomputable def eMixedSeqNorm : ∀ {m : ℕ}, (Fin m → ℝ≥0∞) → ((Fin m → ℕ) → ℝ≥0∞) → ℝ≥0∞
  | 0, _, a => a Fin.elim0
  | m + 1, θ, a =>
      eSeqNorm1D (θ (Fin.last m)) fun sLast ↦
        eMixedSeqNorm (Fin.init θ) (fun sInit ↦ a (Fin.snoc sInit sLast))

/-- Base-dimension evaluation of `eMixedSeqNorm`. -/
@[simp, grind =]
theorem eMixedSeqNorm_fin_zero (θ : Fin 0 → ℝ≥0∞) (a : (Fin 0 → ℕ) → ℝ≥0∞) :
    eMixedSeqNorm θ a = a Fin.elim0 := by
  rfl

/-- Recursive step of `eMixedSeqNorm` peeling off the outermost coordinate `Fin.last m`. -/
@[simp, grind =]
theorem eMixedSeqNorm_succ {m : ℕ} (θ : Fin (m + 1) → ℝ≥0∞) (a : (Fin (m + 1) → ℕ) → ℝ≥0∞) :
    eMixedSeqNorm θ a =
      eSeqNorm1D (θ (Fin.last m)) fun sLast ↦
        eMixedSeqNorm (Fin.init θ) (fun sInit ↦ a (Fin.snoc sInit sLast)) := by
  rfl

/-- Real-valued mixed sequence quasi-norm of `a : (Fin m → ℕ) → ℝ` with exponents `θ`. -/
noncomputable def mixedSeqNorm {m : ℕ} (θ : Fin m → ℝ≥0∞) (a : (Fin m → ℕ) → ℝ) : ℝ :=
  (eMixedSeqNorm θ (fun s ↦ ‖a s‖ₑ)).toReal

/-- Unfolding lemma for `mixedSeqNorm`. -/
theorem mixedSeqNorm_def {m : ℕ} (θ : Fin m → ℝ≥0∞) (a : (Fin m → ℕ) → ℝ) :
    mixedSeqNorm θ a = (eMixedSeqNorm θ (fun s ↦ ‖a s‖ₑ)).toReal := by
  rfl

/-- Membership predicate for the mixed-norm sequence space $\ell_{\bar{\theta}}(\mathbb{Z}_+^m)$. -/
def MemMixedSeq {m : ℕ} (θ : Fin m → ℝ≥0∞) (a : (Fin m → ℕ) → ℝ) : Prop :=
  eMixedSeqNorm θ (fun s ↦ ‖a s‖ₑ) < ∞

/-- Unfolding equivalence for `MemMixedSeq`. -/
@[simp, grind =]
theorem memMixedSeq_iff {m : ℕ} (θ : Fin m → ℝ≥0∞) (a : (Fin m → ℕ) → ℝ) :
    MemMixedSeq θ a ↔ eMixedSeqNorm θ (fun s ↦ ‖a s‖ₑ) < ∞ := by
  rfl

private theorem aestronglyMeasurable_count (u : ℕ → ℝ≥0∞) :
    MeasureTheory.AEStronglyMeasurable u MeasureTheory.Measure.count :=
  Measurable.of_discrete.aestronglyMeasurable

/-- The 1D sequence norm of the zero sequence is zero. -/
@[simp, grind =]
theorem eSeqNorm1D_zero (θ : ℝ≥0∞) : eSeqNorm1D θ 0 = 0 := by
  simp [eSeqNorm1D]

/-- The 1D sequence norm of `fun _ ↦ 0` is zero. -/
@[simp, grind =]
theorem eSeqNorm1D_zero' (θ : ℝ≥0∞) : eSeqNorm1D θ (fun _ ↦ 0) = 0 :=
  eSeqNorm1D_zero θ

/-- At exponent `0`, `eSeqNorm1D` vanishes identically. -/
@[simp, grind =]
theorem eSeqNorm1D_exponent_zero (u : ℕ → ℝ≥0∞) : eSeqNorm1D 0 u = 0 := by
  rw [eSeqNorm1D, MeasureTheory.eLpNorm_exponent_zero (aestronglyMeasurable_count u)]

/-- At exponent `∞`, `eSeqNorm1D` is the supremum over `ℕ`. -/
@[simp, grind =]
theorem eSeqNorm1D_top (u : ℕ → ℝ≥0∞) : eSeqNorm1D ∞ u = ⨆ n, u n := by
  rw [eSeqNorm1D, MeasureTheory.eLpNorm_exponent_top (aestronglyMeasurable_count u),
    MeasureTheory.eLpNormEssSup_count]
  simp

/-- Series representation of `eSeqNorm1D` for finite positive exponent `θ`. -/
theorem eSeqNorm1D_eq_tsum_rpow {θ : ℝ≥0∞} (h0 : θ ≠ 0) (htop : θ ≠ ∞) (u : ℕ → ℝ≥0∞) :
    eSeqNorm1D θ u = (∑' n, u n ^ θ.toReal) ^ (1 / θ.toReal) := by
  rw [eSeqNorm1D,
    MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal h0 htop (aestronglyMeasurable_count u),
    MeasureTheory.lintegral_count]
  simp

/-- Series representation of `eSeqNorm1D (ENNReal.ofReal p)` for `0 < p`. -/
theorem eSeqNorm1D_ofReal_eq_tsum {p : ℝ} (hp : 0 < p) (u : ℕ → ℝ≥0∞) :
    eSeqNorm1D (ENNReal.ofReal p) u = (∑' n, u n ^ p) ^ (1 / p) := by
  have h0 : ENNReal.ofReal p ≠ 0 := by positivity
  rw [eSeqNorm1D_eq_tsum_rpow h0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]

/-- At exponent `1`, `eSeqNorm1D` is the `tsum` over `ℕ`. -/
@[simp, grind =]
theorem eSeqNorm1D_one (u : ℕ → ℝ≥0∞) : eSeqNorm1D 1 u = ∑' n, u n := by
  rw [eSeqNorm1D_eq_tsum_rpow one_ne_zero ENNReal.one_ne_top]
  simp

/-- Pointwise monotonicity of `eSeqNorm1D`. -/
theorem eSeqNorm1D_mono {θ : ℝ≥0∞} {u v : ℕ → ℝ≥0∞} (h : ∀ n, u n ≤ v n) :
    eSeqNorm1D θ u ≤ eSeqNorm1D θ v :=
  MeasureTheory.eLpNorm_mono_eNorm (aestronglyMeasurable_count u) (fun n ↦ by simpa using h n)

/-- Every coordinate value is bounded by `eSeqNorm1D θ u` when `θ ≠ 0`. -/
theorem le_eSeqNorm1D_of_ne_zero {θ : ℝ≥0∞} (hθ : θ ≠ 0) (u : ℕ → ℝ≥0∞) (n : ℕ) :
    u n ≤ eSeqNorm1D θ u := by
  simpa [eSeqNorm1D] using MeasureTheory.eNorm_le_eLpNorm_count u n hθ

/-- Constant-factor homogeneity of `eSeqNorm1D` for all `θ, c : ℝ≥0∞`. -/
theorem eSeqNorm1D_const_mul (θ c : ℝ≥0∞) (u : ℕ → ℝ≥0∞) :
    eSeqNorm1D θ (fun n ↦ c * u n) = c * eSeqNorm1D θ u := by
  rcases eq_or_ne θ 0 with rfl | hθ
  · simp
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  rcases eq_or_ne c ∞ with rfl | hctop
  · by_cases hu : ∀ n, u n = 0
    · have hu0 : u = 0 := funext hu
      simp [hu0]
    · push Not at hu
      obtain ⟨n₀, hn₀⟩ := hu
      have h1 : ∞ ≤ eSeqNorm1D θ (fun n ↦ ∞ * u n) := by
        calc ∞ = (fun n ↦ ∞ * u n) n₀ := (ENNReal.top_mul hn₀).symm
          _ ≤ eSeqNorm1D θ (fun n ↦ ∞ * u n) := le_eSeqNorm1D_of_ne_zero hθ (fun n ↦ ∞ * u n) n₀
      have h2 : u n₀ ≤ eSeqNorm1D θ u := le_eSeqNorm1D_of_ne_zero hθ u n₀
      have h3 : eSeqNorm1D θ u ≠ 0 := fun h0 ↦ hn₀ (le_antisymm (h0 ▸ h2) zero_le)
      rw [top_unique h1, ENNReal.top_mul h3]
  · refine le_antisymm ?_ ?_
    · exact MeasureTheory.eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' θ
        (aestronglyMeasurable_count _) (Filter.Eventually.of_forall fun n ↦ by simp)
    · have hinv : eSeqNorm1D θ u ≤ c⁻¹ * eSeqNorm1D θ (fun n ↦ c * u n) :=
        MeasureTheory.eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' θ
          (aestronglyMeasurable_count u) (Filter.Eventually.of_forall fun n ↦ by
            simp [← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop])
      calc c * eSeqNorm1D θ u ≤ c * (c⁻¹ * eSeqNorm1D θ (fun n ↦ c * u n)) := by gcongr
        _ = eSeqNorm1D θ (fun n ↦ c * u n) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hctop, one_mul]

/-- Power-scaling identity for `eSeqNorm1D` with `0 < r`. -/
theorem eSeqNorm1D_rpow (θ : ℝ≥0∞) (u : ℕ → ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    eSeqNorm1D (θ / ENNReal.ofReal r) (fun n ↦ u n ^ r) = eSeqNorm1D θ u ^ r := by
  have hr0 : ENNReal.ofReal r ≠ 0 := by positivity
  have hmul : θ / ENNReal.ofReal r * ENNReal.ofReal r = θ :=
    ENNReal.div_mul_cancel hr0 ENNReal.ofReal_ne_top
  have h := MeasureTheory.eLpNorm_eNorm_rpow (p := θ / ENNReal.ofReal r) u
    (aestronglyMeasurable_count u) hr
  simpa [eSeqNorm1D, hmul] using h

/-- Embedding monotonicity `ℓ_θ ↪ ℓ_τ` for `0 < θ ≤ τ` on `ℕ`. -/
theorem eSeqNorm1D_le_of_le {θ τ : ℝ≥0∞} (hθ : 0 < θ) (hθτ : θ ≤ τ) (u : ℕ → ℝ≥0∞) :
    eSeqNorm1D τ u ≤ eSeqNorm1D θ u := by
  rcases eq_or_lt_of_le hθτ with rfl | hlt
  · exact le_rfl
  by_cases hS : eSeqNorm1D θ u = ∞
  · rw [hS]; exact le_top
  rcases eq_or_ne τ ∞ with rfl | hτtop
  · rw [eSeqNorm1D_top]
    exact iSup_le fun n ↦ le_eSeqNorm1D_of_ne_zero hθ.ne' u n
  · have hθtop : θ ≠ ∞ := (hlt.trans_le le_top).ne
    have hp : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' hθtop
    have hq : 0 < τ.toReal := ENNReal.toReal_pos (hθ.trans hlt).ne' hτtop
    have hpq : θ.toReal < τ.toReal := (ENNReal.toReal_lt_toReal hθtop hτtop).mpr hlt
    have hd : 0 < τ.toReal - θ.toReal := sub_pos.mpr hpq
    rw [eSeqNorm1D_eq_tsum_rpow (hθ.trans hlt).ne' hτtop]
    have hsum : ∑' n, u n ^ τ.toReal ≤ eSeqNorm1D θ u ^ τ.toReal := by
      have hterm : ∀ n, u n ^ τ.toReal ≤ u n ^ θ.toReal * eSeqNorm1D θ u ^ (τ.toReal - θ.toReal) :=
        fun n ↦ by
          calc u n ^ τ.toReal
              = u n ^ (θ.toReal + (τ.toReal - θ.toReal)) := by rw [add_sub_cancel]
            _ = u n ^ θ.toReal * u n ^ (τ.toReal - θ.toReal) :=
                ENNReal.rpow_add_of_nonneg _ _ hp.le hd.le
            _ ≤ u n ^ θ.toReal * eSeqNorm1D θ u ^ (τ.toReal - θ.toReal) := by
                gcongr
                exact le_eSeqNorm1D_of_ne_zero hθ.ne' u n
      have htsum_θ : ∑' n, u n ^ θ.toReal = eSeqNorm1D θ u ^ θ.toReal := by
        rw [eSeqNorm1D_eq_tsum_rpow hθ.ne' hθtop, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp.ne', ENNReal.rpow_one]
      calc ∑' n, u n ^ τ.toReal
          ≤ ∑' n, u n ^ θ.toReal * eSeqNorm1D θ u ^ (τ.toReal - θ.toReal) :=
            tsum_le_tsum hterm
        _ = (∑' n, u n ^ θ.toReal) * eSeqNorm1D θ u ^ (τ.toReal - θ.toReal) :=
            ENNReal.tsum_mul_right
        _ = eSeqNorm1D θ u ^ θ.toReal * eSeqNorm1D θ u ^ (τ.toReal - θ.toReal) := by
            rw [htsum_θ]
        _ = eSeqNorm1D θ u ^ τ.toReal := by
            rw [← ENNReal.rpow_add_of_nonneg _ _ hp.le hd.le, add_sub_cancel]
    calc (∑' n, u n ^ τ.toReal) ^ (1 / τ.toReal)
        ≤ (eSeqNorm1D θ u ^ τ.toReal) ^ (1 / τ.toReal) :=
          ENNReal.rpow_le_rpow hsum (by positivity)
      _ = eSeqNorm1D θ u := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]

/-- Countable Minkowski inequality for `eSeqNorm1D` when `1 ≤ θ`. -/
theorem eSeqNorm1D_tsum_le {θ : ℝ≥0∞} (hθ : 1 ≤ θ) (F : ℕ → ℕ → ℝ≥0∞) :
    eSeqNorm1D θ (fun k ↦ ∑' s, F s k) ≤ ∑' s, eSeqNorm1D θ (F s) := by
  rcases eq_or_ne θ ∞ with rfl | hθtop
  · rw [eSeqNorm1D_top]
    refine iSup_le fun k ↦ tsum_le_tsum fun s ↦ ?_
    rw [eSeqNorm1D_top]
    exact le_iSup (F s) k
  · have hθ0 : θ ≠ 0 := (zero_lt_one.trans_le hθ).ne'
    have hp : 0 < θ.toReal := ENNReal.toReal_pos hθ0 hθtop
    rw [eSeqNorm1D_eq_tsum_rpow hθ0 hθtop]
    have hsup_pow : ∀ k, (∑' s, F s k) ^ θ.toReal =
        ⨆ N : ℕ, (∑ s ∈ Finset.range N, F s k) ^ θ.toReal := fun k ↦ by
      rw [ENNReal.tsum_eq_iSup_nat]
      have hcont : Continuous (fun x : ℝ≥0∞ ↦ x ^ θ.toReal) := ENNReal.continuous_rpow_const
      exact Monotone.map_iSup_of_continuousAt hcont.continuousAt
        (fun a b hab ↦ ENNReal.rpow_le_rpow hab hp.le) (ENNReal.zero_rpow_of_pos hp)
    have hlint : ∑' k, (∑' s, F s k) ^ θ.toReal =
        ∫⁻ k, (⨆ N : ℕ, (∑ s ∈ Finset.range N, F s k) ^ θ.toReal) ∂MeasureTheory.Measure.count := by
      rw [MeasureTheory.lintegral_count]
      exact tsum_congr hsup_pow
    rw [hlint]
    have hmono : Monotone (fun N k ↦ (∑ s ∈ Finset.range N, F s k) ^ θ.toReal) :=
      fun M N hMN k ↦ ENNReal.rpow_le_rpow
        (Finset.sum_le_sum_of_subset (Finset.range_mono hMN)) hp.le
    rw [MeasureTheory.lintegral_iSup (fun _ ↦ Measurable.of_discrete) hmono]
    have hcont_inv : Continuous (fun x : ℝ≥0∞ ↦ x ^ (1 / θ.toReal)) :=
      ENNReal.continuous_rpow_const
    rw [Monotone.map_iSup_of_continuousAt hcont_inv.continuousAt
      (fun a b hab ↦ ENNReal.rpow_le_rpow hab (by positivity))
      (ENNReal.zero_rpow_of_pos (by positivity))]
    refine iSup_le fun N ↦ ?_
    have hN : (∫⁻ k, (∑ s ∈ Finset.range N, F s k) ^ θ.toReal ∂MeasureTheory.Measure.count) ^
        (1 / θ.toReal) = eSeqNorm1D θ (∑ s ∈ Finset.range N, F s) := by
      rw [eSeqNorm1D_eq_tsum_rpow hθ0 hθtop, MeasureTheory.lintegral_count]
      simp [Finset.sum_apply]
    rw [hN]
    calc eSeqNorm1D θ (∑ s ∈ Finset.range N, F s)
        ≤ ∑ s ∈ Finset.range N, eSeqNorm1D θ (F s) :=
          MeasureTheory.eLpNorm_sum_le hθ
      _ ≤ ∑' s, eSeqNorm1D θ (F s) :=
          sum_le_tsum (Finset.range N)

/-- The mixed sequence norm of the zero sequence is zero. -/
@[simp, grind =]
theorem eMixedSeqNorm_zero {m : ℕ} (θ : Fin m → ℝ≥0∞) : eMixedSeqNorm θ 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [eMixedSeqNorm_succ]
    have h0 : (fun sLast ↦ eMixedSeqNorm (Fin.init θ)
        (fun sInit ↦ (0 : (Fin (m + 1) → ℕ) → ℝ≥0∞) (Fin.snoc sInit sLast))) = 0 :=
      funext fun _ ↦ ih (Fin.init θ)
    rw [h0, eSeqNorm1D_zero]

/-- The mixed sequence norm of `fun _ ↦ 0` is zero. -/
@[simp, grind =]
theorem eMixedSeqNorm_zero' {m : ℕ} (θ : Fin m → ℝ≥0∞) :
    eMixedSeqNorm θ (fun _ ↦ 0) = 0 :=
  eMixedSeqNorm_zero θ

/-- Pointwise monotonicity of `eMixedSeqNorm`. -/
theorem eMixedSeqNorm_mono {m : ℕ} {θ : Fin m → ℝ≥0∞} {a b : (Fin m → ℕ) → ℝ≥0∞}
    (h : ∀ s, a s ≤ b s) : eMixedSeqNorm θ a ≤ eMixedSeqNorm θ b := by
  induction m with
  | zero => exact h Fin.elim0
  | succ m ih =>
    exact eSeqNorm1D_mono fun sLast ↦ ih fun sInit ↦ h (Fin.snoc sInit sLast)

/-- Monotonicity of `eMixedSeqNorm` with respect to indicator sets. -/
theorem eMixedSeqNorm_indicator_mono {m : ℕ} (θ : Fin m → ℝ≥0∞) {S T : Set (Fin m → ℕ)}
    (hST : S ⊆ T) (a : (Fin m → ℕ) → ℝ≥0∞) :
    eMixedSeqNorm θ (Set.indicator S a) ≤ eMixedSeqNorm θ (Set.indicator T a) :=
  eMixedSeqNorm_mono fun s ↦ Set.indicator_le_indicator_of_subset hST (fun _ ↦ zero_le) s

/-- Constant-factor homogeneity of `eMixedSeqNorm`. -/
theorem eMixedSeqNorm_const_mul {m : ℕ} (θ : Fin m → ℝ≥0∞) (c : ℝ≥0∞)
    (a : (Fin m → ℕ) → ℝ≥0∞) :
    eMixedSeqNorm θ (fun s ↦ c * a s) = c * eMixedSeqNorm θ a := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [eMixedSeqNorm_succ, ih, eSeqNorm1D_const_mul]

/-- Power-scaling identity for `eMixedSeqNorm` with `0 < r`. -/
theorem eMixedSeqNorm_rpow {m : ℕ} (θ : Fin m → ℝ≥0∞) (a : (Fin m → ℕ) → ℝ≥0∞) {r : ℝ}
    (hr : 0 < r) :
    eMixedSeqNorm (fun j ↦ θ j / ENNReal.ofReal r) (fun s ↦ a s ^ r) =
      eMixedSeqNorm θ a ^ r := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [eMixedSeqNorm_succ]
    have hstep : ∀ sLast : ℕ,
        eMixedSeqNorm (Fin.init fun j : Fin (m + 1) ↦ θ j / ENNReal.ofReal r)
          (fun sInit ↦ a (Fin.snoc sInit sLast) ^ r) =
        eMixedSeqNorm (Fin.init θ) (fun sInit ↦ a (Fin.snoc sInit sLast)) ^ r :=
      fun sLast ↦ ih (Fin.init θ) (fun sInit ↦ a (Fin.snoc sInit sLast))
    simp_rw [hstep]
    exact eSeqNorm1D_rpow (θ (Fin.last m)) _ hr

/-- Pointwise bound by `eMixedSeqNorm` whenever all coordinate exponents are nonzero. -/
theorem le_eMixedSeqNorm_of_ne_zero {m : ℕ} {θ : Fin m → ℝ≥0∞} (hθ : ∀ j, θ j ≠ 0)
    (a : (Fin m → ℕ) → ℝ≥0∞) (s : Fin m → ℕ) :
    a s ≤ eMixedSeqNorm θ a := by
  induction m with
  | zero =>
    rw [Subsingleton.elim s Fin.elim0]
    exact le_rfl
  | succ m ih =>
    rw [eMixedSeqNorm_succ, ← Fin.snoc_init_self s]
    have h1 : a (Fin.snoc (Fin.init s) (s (Fin.last m))) ≤
        eMixedSeqNorm (Fin.init θ) (fun sInit ↦ a (Fin.snoc sInit (s (Fin.last m)))) :=
      ih (fun j ↦ hθ j.castSucc) (fun sInit ↦ a (Fin.snoc sInit (s (Fin.last m)))) (Fin.init s)
    refine h1.trans ?_
    exact le_eSeqNorm1D_of_ne_zero (hθ (Fin.last m))
      (fun sLast ↦ eMixedSeqNorm (Fin.init θ) (fun sInit ↦ a (Fin.snoc sInit sLast)))
      (s (Fin.last m))

/-- At exponent `∞` in every coordinate, `eMixedSeqNorm` is the supremum over `Fin m → ℕ`. -/
@[simp, grind =]
theorem eMixedSeqNorm_top {m : ℕ} (a : (Fin m → ℕ) → ℝ≥0∞) :
    eMixedSeqNorm (fun _ ↦ ∞) a = ⨆ s, a s := by
  induction m with
  | zero =>
    symm
    exact ciSup_unique
  | succ m ih =>
    rw [eMixedSeqNorm_succ]
    have hinit : Fin.init (fun _ : Fin (m + 1) ↦ (∞ : ℝ≥0∞)) = fun _ ↦ ∞ := rfl
    simp_rw [hinit, ih, eSeqNorm1D_top]
    refine le_antisymm (iSup_le fun sLast ↦ iSup_le fun sInit ↦ le_iSup a (Fin.snoc sInit sLast))
      (iSup_le fun s ↦ ?_)
    rw [← Fin.snoc_init_self s]
    exact le_iSup_of_le (s (Fin.last m))
      (le_iSup (fun sInit ↦ a (Fin.snoc sInit (s (Fin.last m)))) (Fin.init s))

/-- Outer `tsum` recurrence for `eMixedSeqNorm` with positive finite real exponents. -/
theorem eMixedSeqNorm_succ_ofReal {m : ℕ} (p : Fin (m + 1) → ℝ) (hp : ∀ j, 0 < p j)
    (a : (Fin (m + 1) → ℕ) → ℝ≥0∞) :
    eMixedSeqNorm (fun j ↦ ENNReal.ofReal (p j)) a =
      (∑' sLast : ℕ, eMixedSeqNorm (fun j : Fin m ↦ ENNReal.ofReal (Fin.init p j))
        (fun sInit ↦ a (Fin.snoc sInit sLast)) ^ p (Fin.last m)) ^ (1 / p (Fin.last m)) := by
  rw [eMixedSeqNorm_succ, eSeqNorm1D_ofReal_eq_tsum (hp (Fin.last m))]
  rfl

/-- Multiplicativity of `eMixedSeqNorm` on separable tensor-product sequences. -/
theorem eMixedSeqNorm_prod_fn {m : ℕ} (θ : Fin m → ℝ≥0∞) (u : Fin m → ℕ → ℝ≥0∞) :
    eMixedSeqNorm θ (fun s ↦ ∏ j, u j (s j)) = ∏ j, eSeqNorm1D (θ j) (u j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [eMixedSeqNorm_succ, Fin.prod_univ_castSucc]
    have hinner : ∀ sLast : ℕ,
        eMixedSeqNorm (Fin.init θ)
          (fun sInit ↦ ∏ j : Fin (m + 1), u j ((Fin.snoc sInit sLast : Fin (m + 1) → ℕ) j)) =
        u (Fin.last m) sLast *
          ∏ j : Fin m, eSeqNorm1D (θ j.castSucc) (u j.castSucc) := fun sLast ↦ by
      have hsplit :
          (fun sInit : Fin m → ℕ ↦
            ∏ j : Fin (m + 1), u j ((Fin.snoc sInit sLast : Fin (m + 1) → ℕ) j)) =
          fun sInit ↦ u (Fin.last m) sLast * ∏ j : Fin m, u j.castSucc (sInit j) := by
        ext sInit
        rw [Fin.prod_univ_castSucc, mul_comm]
        simp
      rw [hsplit, eMixedSeqNorm_const_mul, ih]
      rfl
    simp_rw [hinner, mul_comm (u (Fin.last m) _), eSeqNorm1D_const_mul]

/-- Multiplicativity of `eMixedSeqNorm` for any sequence pointwise equal to a coordinatewise
product. -/
theorem eMixedSeqNorm_prod {m : ℕ} (θ : Fin m → ℝ≥0∞) {a : (Fin m → ℕ) → ℝ≥0∞}
    {u : Fin m → ℕ → ℝ≥0∞} (ha : ∀ s, a s = ∏ j, u j (s j)) :
    eMixedSeqNorm θ a = ∏ j, eSeqNorm1D (θ j) (u j) := by
  rw [funext ha, eMixedSeqNorm_prod_fn]

/-- Coordinatewise embedding monotonicity `ℓ_θ ↪ ℓ_τ` for `0 < θ j ≤ τ j`. -/
theorem eMixedSeqNorm_le_of_le {m : ℕ} {θ τ : Fin m → ℝ≥0∞} (hθ : ∀ j, 0 < θ j)
    (hθτ : ∀ j, θ j ≤ τ j) (a : (Fin m → ℕ) → ℝ≥0∞) :
    eMixedSeqNorm τ a ≤ eMixedSeqNorm θ a := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [eMixedSeqNorm_succ, eMixedSeqNorm_succ]
    refine (eSeqNorm1D_mono fun sLast ↦
      ih (fun j ↦ hθ j.castSucc) (fun j ↦ hθτ j.castSucc) _).trans ?_
    exact eSeqNorm1D_le_of_le (hθ (Fin.last m)) (hθτ (Fin.last m)) _

/-- Countable Minkowski inequality for `eMixedSeqNorm` when `1 ≤ θ j` for all `j`. -/
theorem eMixedSeqNorm_tsum_le {m : ℕ} {θ : Fin m → ℝ≥0∞} (hθ : ∀ j, 1 ≤ θ j)
    (F : ℕ → (Fin m → ℕ) → ℝ≥0∞) :
    eMixedSeqNorm θ (fun s ↦ ∑' n, F n s) ≤ ∑' n, eMixedSeqNorm θ (F n) := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [eMixedSeqNorm_succ]
    refine (eSeqNorm1D_mono fun sLast ↦
      ih (fun j ↦ hθ j.castSucc) (fun n sInit ↦ F n (Fin.snoc sInit sLast))).trans ?_
    exact eSeqNorm1D_tsum_le (hθ (Fin.last m)) _

/-- Coordinatewise Hölder inequality on `eMixedSeqNorm` for `ENNReal.HolderTriple` exponents. -/
theorem eMixedSeqNorm_mul_le {m : ℕ} {p q r : Fin m → ℝ≥0∞} (hr : ∀ j, 0 < r j)
    [hpqr : ∀ j, ENNReal.HolderTriple (p j) (q j) (r j)] (a b : (Fin m → ℕ) → ℝ≥0∞) :
    eMixedSeqNorm r (fun s ↦ a s * b s) ≤ eMixedSeqNorm p a * eMixedSeqNorm q b := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [eMixedSeqNorm_succ, eMixedSeqNorm_succ, eMixedSeqNorm_succ]
    have hstep : ∀ sLast : ℕ,
        eMixedSeqNorm (Fin.init r) (fun sInit ↦
          a (Fin.snoc sInit sLast) * b (Fin.snoc sInit sLast)) ≤
        eMixedSeqNorm (Fin.init p) (fun sInit ↦ a (Fin.snoc sInit sLast)) *
          eMixedSeqNorm (Fin.init q) (fun sInit ↦ b (Fin.snoc sInit sLast)) :=
      fun sLast ↦ ih (fun j ↦ hr j.castSucc) (hpqr := fun j ↦ hpqr j.castSucc) _ _
    refine (eSeqNorm1D_mono hstep).trans ?_
    exact MeasureTheory.eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal_of_pos (hr (Fin.last m))

/-- Dual-gap exponent realising `(dualGapExponent τ θ)⁻¹ = max (τ⁻¹ - θ⁻¹) 0` for mixed sequence
Hölder / embedding inequalities. -/
noncomputable def dualGapExponent (τ θ : ℝ≥0∞) : ℝ≥0∞ :=
  if θ ≤ τ then ∞ else ENNReal.ofReal ((1 / τ.toReal - 1 / θ.toReal)⁻¹)

/-- Unfolding lemma for `dualGapExponent`. -/
theorem dualGapExponent_def (τ θ : ℝ≥0∞) :
    dualGapExponent τ θ =
      if θ ≤ τ then ∞ else ENNReal.ofReal ((1 / τ.toReal - 1 / θ.toReal)⁻¹) := by
  rfl

/-- Positivity of `dualGapExponent τ θ` for `0 < τ < ∞` and `0 < θ`. -/
theorem dualGapExponent_pos {τ θ : ℝ≥0∞} (hτ0 : 0 < τ) (hτtop : τ < ∞) (hθ : 0 < θ) :
    0 < dualGapExponent τ θ := by
  rw [dualGapExponent]
  split_ifs with hle
  · exact ENNReal.zero_lt_top
  · push Not at hle
    have hτr : 0 < τ.toReal := ENNReal.toReal_pos hτ0.ne' hτtop.ne
    rcases eq_or_ne θ ∞ with rfl | hθtop
    · simp [hτr]
    · have hθr : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' hθtop
      have hlt : τ.toReal < θ.toReal := (ENNReal.toReal_lt_toReal hτtop.ne hθtop).mpr hle
      have hdiff : 0 < 1 / τ.toReal - 1 / θ.toReal :=
        sub_pos.mpr (one_div_lt_one_div_of_lt hτr hlt)
      exact ENNReal.ofReal_pos.mpr (inv_pos.mpr hdiff)

/-- Reciprocal `toReal` formula for `dualGapExponent τ θ`. -/
theorem inv_dualGapExponent_toReal {τ θ : ℝ≥0∞} (hτ0 : 0 < τ) (hτtop : τ < ∞) (hθ : 0 < θ) :
    (dualGapExponent τ θ)⁻¹.toReal = max (1 / τ.toReal - 1 / θ.toReal) 0 := by
  have hτr : 0 < τ.toReal := ENNReal.toReal_pos hτ0.ne' hτtop.ne
  rw [dualGapExponent]
  split_ifs with hle
  · have hθtop : θ ≠ ∞ := (hle.trans_lt hτtop).ne
    have hθr : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' hθtop
    have hle_r : θ.toReal ≤ τ.toReal := (ENNReal.toReal_le_toReal hθtop hτtop.ne).mpr hle
    have hsub : 1 / τ.toReal - 1 / θ.toReal ≤ 0 :=
      sub_nonpos.mpr (one_div_le_one_div_of_le hθr hle_r)
    rw [ENNReal.inv_top, ENNReal.toReal_zero, max_eq_right hsub]
  · push Not at hle
    rcases eq_or_ne θ ∞ with rfl | hθtop
    · have hpos : 0 ≤ 1 / τ.toReal := by positivity
      rw [ENNReal.toReal_top, div_zero, sub_zero, max_eq_left hpos, one_div, inv_inv,
        ENNReal.ofReal_toReal hτtop.ne, ENNReal.toReal_inv]
    · have hθr : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' hθtop
      have hlt : τ.toReal < θ.toReal := (ENNReal.toReal_lt_toReal hτtop.ne hθtop).mpr hle
      have hdiff : 0 < 1 / τ.toReal - 1 / θ.toReal :=
        sub_pos.mpr (one_div_lt_one_div_of_lt hτr hlt)
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (inv_nonneg.mpr hdiff.le), inv_inv,
        max_eq_left hdiff.le]

/-- Reciprocal `toReal` formula for `dualGapExponent (ENNReal.ofReal t) θ` with `0 < t`. -/
theorem inv_dualGapExponent_ofReal_toReal {t : ℝ} (ht : 0 < t) {θ : ℝ≥0∞} (hθ : 0 < θ) :
    (dualGapExponent (ENNReal.ofReal t) θ)⁻¹.toReal = max (1 / t - (θ⁻¹).toReal) 0 := by
  have hτ0 : 0 < ENNReal.ofReal t := ENNReal.ofReal_pos.mpr ht
  rw [inv_dualGapExponent_toReal hτ0 ENNReal.ofReal_lt_top hθ, ENNReal.toReal_ofReal ht.le,
    ENNReal.toReal_inv, one_div θ.toReal]

/-- One-dimensional generalized Hölder / monotonicity inequality with `dualGapExponent`. -/
theorem eSeqNorm1D_mul_le_dualGap {τ θ : ℝ≥0∞} (hτ0 : 0 < τ) (hτtop : τ < ∞) (hθ : 0 < θ)
    (u v : ℕ → ℝ≥0∞) :
    eSeqNorm1D τ (fun n ↦ u n * v n) ≤ eSeqNorm1D (dualGapExponent τ θ) u * eSeqNorm1D θ v := by
  rw [dualGapExponent]
  split_ifs with hle
  · refine (eSeqNorm1D_le_of_le hθ hle _).trans ?_
    have hpqr : ENNReal.HolderTriple ∞ θ θ := ⟨by simp⟩
    exact MeasureTheory.eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal_of_pos hθ
  · push Not at hle
    have hτr : 0 < τ.toReal := ENNReal.toReal_pos hτ0.ne' hτtop.ne
    rcases eq_or_ne θ ∞ with rfl | hθtop
    · simp only [ENNReal.toReal_top, div_zero, sub_zero, one_div, inv_inv,
        ENNReal.ofReal_toReal hτtop.ne]
      have hpqr : ENNReal.HolderTriple τ ∞ τ := ⟨by simp⟩
      exact MeasureTheory.eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal_of_pos hτ0
    · have hθr : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' hθtop
      have hlt : τ.toReal < θ.toReal := (ENNReal.toReal_lt_toReal hτtop.ne hθtop).mpr hle
      have hdiff : 0 < 1 / τ.toReal - 1 / θ.toReal :=
        sub_pos.mpr (one_div_lt_one_div_of_lt hτr hlt)
      have hpqr : ENNReal.HolderTriple (ENNReal.ofReal (1 / τ.toReal - 1 / θ.toReal)⁻¹) θ τ := by
        refine ⟨?_⟩
        rw [← ENNReal.ofReal_inv_of_pos (inv_pos.mpr hdiff), inv_inv]
        have hθ_eq : θ⁻¹ = ENNReal.ofReal (1 / θ.toReal) := by
          rw [one_div, ENNReal.ofReal_inv_of_pos hθr, ENNReal.ofReal_toReal hθtop]
        have hτ_eq : τ⁻¹ = ENNReal.ofReal (1 / τ.toReal) := by
          rw [one_div, ENNReal.ofReal_inv_of_pos hτr, ENNReal.ofReal_toReal hτtop.ne]
        rw [hθ_eq, hτ_eq, ← ENNReal.ofReal_add hdiff.le (by positivity), sub_add_cancel]
      exact MeasureTheory.eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal_of_pos hτ0

/-- Coordinatewise generalized Hölder / monotonicity inequality on mixed sequence spaces using
`dualGapExponent`. -/
theorem eMixedSeqNorm_mul_le_dualGap {m : ℕ} {τ θ : Fin m → ℝ≥0∞}
    (hτ : ∀ j, 0 < τ j ∧ τ j < ∞) (hθ : ∀ j, 0 < θ j) (a b : (Fin m → ℕ) → ℝ≥0∞) :
    eMixedSeqNorm τ (fun s ↦ a s * b s) ≤
      eMixedSeqNorm (fun j ↦ dualGapExponent (τ j) (θ j)) a * eMixedSeqNorm θ b := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [eMixedSeqNorm_succ, eMixedSeqNorm_succ, eMixedSeqNorm_succ]
    have hstep : ∀ sLast : ℕ,
        eMixedSeqNorm (Fin.init τ) (fun sInit ↦
          a (Fin.snoc sInit sLast) * b (Fin.snoc sInit sLast)) ≤
        eMixedSeqNorm (Fin.init fun j ↦ dualGapExponent (τ j) (θ j))
          (fun sInit ↦ a (Fin.snoc sInit sLast)) *
          eMixedSeqNorm (Fin.init θ) (fun sInit ↦ b (Fin.snoc sInit sLast)) :=
      fun sLast ↦ ih (fun j ↦ hτ j.castSucc) (fun j ↦ hθ j.castSucc) _ _
    refine (eSeqNorm1D_mono hstep).trans ?_
    exact eSeqNorm1D_mul_le_dualGap (hτ (Fin.last m)).1 (hτ (Fin.last m)).2 (hθ (Fin.last m)) _ _

/-- One-dimensional Schur test on `ℓ_p(ℕ)` for `1 ≤ p`. -/
theorem eSeqNorm1D_schur_le {p : ℝ} (hp : 1 ≤ p) {K : ℕ → ℕ → ℝ≥0∞} {M : ℝ≥0∞}
    (hrow : ∀ k, ∑' s, K k s ≤ M) (hcol : ∀ s, ∑' k, K k s ≤ M) (u : ℕ → ℝ≥0∞) :
    eSeqNorm1D (ENNReal.ofReal p) (fun k ↦ ∑' s, K k s * u s) ≤
      M * eSeqNorm1D (ENNReal.ofReal p) u := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rcases eq_or_lt_of_le hp with rfl | hp1
  · simp only [ENNReal.ofReal_one, eSeqNorm1D_one]
    calc ∑' k, ∑' s, K k s * u s
        = ∑' s, ∑' k, K k s * u s := tsum_comm
      _ = ∑' s, (∑' k, K k s) * u s := by simp_rw [ENNReal.tsum_mul_right]
      _ ≤ ∑' s, M * u s := tsum_le_tsum fun s ↦ by gcongr; exact hcol s
      _ = M * ∑' s, u s := ENNReal.tsum_mul_left
  · by_cases hM : M = ∞
    · subst hM
      by_cases hu : ∀ s, u s = 0
      · have hu0 : u = 0 := funext hu
        simp [hu0]
      · push Not at hu
        obtain ⟨s₀, hs₀⟩ := hu
        have hpos : eSeqNorm1D (ENNReal.ofReal p) u ≠ 0 := by
          intro h0
          have hp_ne : ENNReal.ofReal p ≠ 0 := by positivity
          have hle : u s₀ ≤ eSeqNorm1D (ENNReal.ofReal p) u :=
            le_eSeqNorm1D_of_ne_zero hp_ne u s₀
          exact hs₀ (le_antisymm (h0 ▸ hle) zero_le)
        rw [ENNReal.top_mul hpos]
        exact le_top
    · rw [eSeqNorm1D_ofReal_eq_tsum hp0, eSeqNorm1D_ofReal_eq_tsum hp0]
      have hq_pos : 0 < 1 - 1 / p := by
        rw [sub_pos, div_lt_one hp0]
        exact hp1
      have hpq_sum : (1 - 1 / p) + 1 / p = 1 := sub_add_cancel 1 (1 / p)
      have hrow_pow : ∀ k, (∑' s, K k s * u s) ^ p ≤
          M ^ (p - 1) * ∑' s, K k s * u s ^ p := fun k ↦ by
        have hsplit : ∀ s, K k s * u s =
            K k s ^ (1 - 1 / p) * (K k s * u s ^ p) ^ (1 / p) := fun s ↦ by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hp0.ne', ENNReal.rpow_one, ← mul_assoc,
            ← ENNReal.rpow_add_of_nonneg _ _ hq_pos.le (by positivity), hpq_sum, ENNReal.rpow_one]
        simp_rw [hsplit]
        have hhold := ENNReal.lintegral_mul_norm_pow_le (μ := MeasureTheory.Measure.count)
          (f := fun s ↦ K k s) (g := fun s ↦ K k s * u s ^ p)
          Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
          hq_pos.le (by positivity) hpq_sum
        simp only [MeasureTheory.lintegral_count] at hhold
        calc (∑' s, K k s ^ (1 - 1 / p) * (K k s * u s ^ p) ^ (1 / p)) ^ p
            ≤ ((∑' s, K k s) ^ (1 - 1 / p) * (∑' s, K k s * u s ^ p) ^ (1 / p)) ^ p :=
              ENNReal.rpow_le_rpow hhold hp0.le
          _ ≤ (M ^ (1 - 1 / p) * (∑' s, K k s * u s ^ p) ^ (1 / p)) ^ p := by
              gcongr
              exact hrow k
          _ = M ^ (p - 1) * ∑' s, K k s * u s ^ p := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
                one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
              have hexp : (1 - 1 / p) * p = p - 1 := by field_simp
              rw [hexp]
      have htot : ∑' k, (∑' s, K k s * u s) ^ p ≤ M ^ p * ∑' s, u s ^ p := by
        calc ∑' k, (∑' s, K k s * u s) ^ p
            ≤ ∑' k, M ^ (p - 1) * ∑' s, K k s * u s ^ p := tsum_le_tsum hrow_pow
          _ = M ^ (p - 1) * ∑' k, ∑' s, K k s * u s ^ p := ENNReal.tsum_mul_left
          _ = M ^ (p - 1) * ∑' s, (∑' k, K k s) * u s ^ p := by
              rw [tsum_comm]
              simp_rw [ENNReal.tsum_mul_right]
          _ ≤ M ^ (p - 1) * ∑' s, M * u s ^ p := by
              gcongr with s
              exact hcol s
          _ = M ^ (p - 1) * (M * ∑' s, u s ^ p) := by rw [ENNReal.tsum_mul_left]
          _ = (M ^ (p - 1) * M ^ (1 : ℝ)) * ∑' s, u s ^ p := by rw [ENNReal.rpow_one, mul_assoc]
          _ = M ^ p * ∑' s, u s ^ p := by
              rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_pos.mpr hp1).le zero_le_one,
                sub_add_cancel]
      calc (∑' k, (∑' s, K k s * u s) ^ p) ^ (1 / p)
          ≤ (M ^ p * ∑' s, u s ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow htot (by positivity)
        _ = M * (∑' s, u s ^ p) ^ (1 / p) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
              mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

/-- Separable Schur operator bound on mixed sequence spaces $\ell_{\bar{\tau}}(\mathbb{Z}_+^m)$ for
`1 ≤ τ j`. -/
theorem eMixedSeqNorm_schurProd_le {m : ℕ} {τ : Fin m → ℝ} (hτ : ∀ j, 1 ≤ τ j)
    {K : Fin m → ℕ → ℕ → ℝ≥0∞} {M : Fin m → ℝ≥0∞}
    (hrow : ∀ j k, ∑' s, K j k s ≤ M j) (hcol : ∀ j s, ∑' k, K j k s ≤ M j)
    (b : (Fin m → ℕ) → ℝ≥0∞) :
    eMixedSeqNorm (fun j ↦ ENNReal.ofReal (τ j))
      (fun k ↦ ∑' s, (∏ j, K j (k j) (s j)) * b s) ≤
    (∏ j, M j) * eMixedSeqNorm (fun j ↦ ENNReal.ofReal (τ j)) b := by
  induction m with
  | zero =>
    rw [eMixedSeqNorm_fin_zero, eMixedSeqNorm_fin_zero, tsum_fintype]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Finset.univ_unique,
      Finset.sum_singleton]
    exact le_of_eq (congrArg b (Subsingleton.elim _ _))
  | succ m ih =>
    rw [eMixedSeqNorm_succ, eMixedSeqNorm_succ, Fin.prod_univ_castSucc]
    have hθ1 : ∀ j : Fin m, 1 ≤ ENNReal.ofReal (τ j.castSucc) :=
      fun j ↦ ENNReal.one_le_ofReal.mpr (hτ j.castSucc)
    have htsum_split : ∀ (kInit : Fin m → ℕ) (kLast : ℕ),
        (∑' s : Fin (m + 1) → ℕ,
          (∏ j : Fin (m + 1), K j ((Fin.snoc kInit kLast : Fin (m + 1) → ℕ) j) (s j)) * b s) =
        ∑' sLast : ℕ, K (Fin.last m) kLast sLast *
          ∑' sInit : Fin m → ℕ, (∏ j : Fin m, K j.castSucc (kInit j) (sInit j)) *
            b (Fin.snoc sInit sLast) := fun kInit kLast ↦ by
      let e : (Fin m → ℕ) × ℕ ≃ (Fin (m + 1) → ℕ) :=
        { toFun := fun p ↦ @Fin.snoc m (fun _ ↦ ℕ) p.1 p.2
          invFun := fun s ↦ (Fin.init s, s (Fin.last m))
          left_inv := fun p ↦ Prod.ext
            (@Fin.init_snoc m (fun _ ↦ ℕ) p.2 p.1)
            (@Fin.snoc_last m (fun _ ↦ ℕ) p.2 p.1)
          right_inv := fun s ↦ Fin.snoc_init_self s }
      rw [← e.tsum_eq, tsum_prod', tsum_comm]
      refine tsum_congr fun sLast ↦ ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun sInit ↦ ?_
      simp [e, Fin.prod_univ_castSucc, mul_left_comm, mul_assoc]
    have hinner : ∀ kLast : ℕ,
        eMixedSeqNorm (Fin.init fun j ↦ ENNReal.ofReal (τ j))
          (fun kInit ↦ ∑' s : Fin (m + 1) → ℕ,
            (∏ j : Fin (m + 1), K j ((Fin.snoc kInit kLast : Fin (m + 1) → ℕ) j) (s j)) * b s) ≤
        (∏ j : Fin m, M j.castSucc) * ∑' sLast : ℕ, K (Fin.last m) kLast sLast *
          eMixedSeqNorm (Fin.init fun j ↦ ENNReal.ofReal (τ j))
            (fun sInit ↦ b (Fin.snoc sInit sLast)) := fun kLast ↦ by
      simp_rw [htsum_split _ kLast]
      refine (eMixedSeqNorm_tsum_le hθ1 _).trans ?_
      simp_rw [eMixedSeqNorm_const_mul]
      calc ∑' sLast : ℕ, K (Fin.last m) kLast sLast *
            eMixedSeqNorm (Fin.init fun j ↦ ENNReal.ofReal (τ j))
              (fun kInit ↦ ∑' sInit : Fin m → ℕ,
                (∏ j : Fin m, K j.castSucc (kInit j) (sInit j)) * b (Fin.snoc sInit sLast))
          ≤ ∑' sLast : ℕ, K (Fin.last m) kLast sLast *
            ((∏ j : Fin m, M j.castSucc) *
              eMixedSeqNorm (Fin.init fun j ↦ ENNReal.ofReal (τ j))
                (fun sInit ↦ b (Fin.snoc sInit sLast))) :=
            tsum_le_tsum fun sLast ↦ by
              gcongr
              exact ih (fun j ↦ hτ j.castSucc) (fun j ↦ hrow j.castSucc)
                (fun j ↦ hcol j.castSucc) (fun sInit ↦ b (Fin.snoc sInit sLast))
        _ = (∏ j : Fin m, M j.castSucc) * ∑' sLast : ℕ, K (Fin.last m) kLast sLast *
            eMixedSeqNorm (Fin.init fun j ↦ ENNReal.ofReal (τ j))
              (fun sInit ↦ b (Fin.snoc sInit sLast)) := by
            simp_rw [mul_left_comm (K (Fin.last m) kLast _)]
            exact ENNReal.tsum_mul_left
    refine (eSeqNorm1D_mono hinner).trans ?_
    rw [eSeqNorm1D_const_mul, mul_assoc]
    gcongr
    exact eSeqNorm1D_schur_le (hτ (Fin.last m)) (hrow (Fin.last m)) (hcol (Fin.last m)) _

end Papers.arxiv_2106_07188
