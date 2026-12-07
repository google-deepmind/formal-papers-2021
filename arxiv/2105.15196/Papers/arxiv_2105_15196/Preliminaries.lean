module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Tuan Hoang, "A novel second-order
   nonstandard finite difference method for solving one-dimensional autonomous dynamical
   systems", arXiv:2105.15196, https://arxiv.org/abs/2105.15196, DOI:
   https://doi.org/10.1016/j.cnsns.2022.106654. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Dynamics.DifferenceEquation.Stability

import PaperLib.Analysis.ODE.LyapunovComparison
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Preliminaries for One-Dimensional Nonstandard Finite Difference Schemes

Foundational definitions and qualitative stability theorems for scalar autonomous ordinary
differential equations $y' = f(y)$ and one-step finite difference schemes, formalizing Section 2
of Hoang (`arXiv:2105.15196v3`).

## Main declarations

* **Positive invariance on `[0, ∞)`**:
  `Papers.«arxiv-2105.15196».IsLocallyPositivelyInvariant`,
  `Papers.«arxiv-2105.15196».IsLocallyPositivelyInvariant.isPositivelyInvariant`,
  `Papers.«arxiv-2105.15196».isLocallyPositivelyInvariant_Ici_zero_iff`,
  `Papers.«arxiv-2105.15196».isLocallyPositivelyInvariant_Ici_zero_iff_of_contDiff_two`,
  `Papers.«arxiv-2105.15196».isPositivelyInvariant_Ici_zero_of_nonneg`,
  `Papers.«arxiv-2105.15196».isPositivelyInvariant_Ici_zero_iff_of_exists_global`.
* **Continuous 1D equilibrium stability & Lyapunov indirect method**:
  `Papers.«arxiv-2105.15196».IsLyapunovStableOn`,
  `Papers.«arxiv-2105.15196».IsLocallyAsymptoticallyStableOn`,
  `Papers.«arxiv-2105.15196».IsLyapunovUnstableOn`,
  `Papers.«arxiv-2105.15196».IsLyapunovUnstable`,
  `Papers.«arxiv-2105.15196».isLocallyAsymptoticallyStable_of_deriv_neg`,
  `Papers.«arxiv-2105.15196».isLyapunovUnstable_of_deriv_pos`,
  `Papers.«arxiv-2105.15196».isLocallyAsymptoticallyStableOn_Ici_of_derivWithin_neg`,
  `Papers.«arxiv-2105.15196».isLyapunovUnstableOn_Ici_of_derivWithin_pos`.
* **Positivity-preserving, elementary stable, and nonstandard schemes**:
  `Papers.«arxiv-2105.15196».IsPositivityPreserving`,
  `Papers.«arxiv-2105.15196».isPositivityPreserving_iff_step_nonneg`,
  `Papers.«arxiv-2105.15196».DiscreteIsLyapunovStableOn`,
  `Papers.«arxiv-2105.15196».DiscreteIsLocallyAsymptoticallyStableOn`,
  `Papers.«arxiv-2105.15196».DiscreteIsLyapunovUnstableOn`,
  `Papers.«arxiv-2105.15196».DiscreteIsLyapunovUnstable` (built on canonical
  `Dynamics.IsDiscreteLyapunovStable` and `Dynamics.IsDiscreteLocallyAsymptoticallyStable`),
  `Papers.«arxiv-2105.15196».discreteIsLocallyAsymptoticallyStableOn_Ici_of_abs_lt_one`,
  `Papers.«arxiv-2105.15196».discreteIsLyapunovUnstableOn_Ici_of_one_lt_abs`,
  `Papers.«arxiv-2105.15196».discreteIsLocallyAsymptoticallyStable_of_abs_lt_one`,
  `Papers.«arxiv-2105.15196».discreteIsLyapunovUnstable_of_one_lt_abs`,
  `Papers.«arxiv-2105.15196».IsElementaryStableOn`,
  `Papers.«arxiv-2105.15196».IsElementaryStable`,
  `Papers.«arxiv-2105.15196».isElementaryStableOn_Ici_of_hyperbolic`,
  `Papers.«arxiv-2105.15196».isElementaryStable_of_hyperbolic`,
  `Papers.«arxiv-2105.15196».IsNonstandardDenominator`,
  `Papers.«arxiv-2105.15196».IsNonstandardScheme`.
* **Benchmark witnesses**:
  `Papers.«arxiv-2105.15196».eulerDenominator`,
  `Papers.«arxiv-2105.15196».not_isNonstandardScheme_explicitEuler`,
  `Papers.«arxiv-2105.15196».not_isPositivityPreserving_explicitEuler_linearDecay`,
  `Papers.«arxiv-2105.15196».linearDecayRHS`,
  `Papers.«arxiv-2105.15196».mickensDecayApprox`,
  `Papers.«arxiv-2105.15196».mickensDecayStep`,
  `Papers.«arxiv-2105.15196».isNonstandardScheme_mickensDecay`,
  `Papers.«arxiv-2105.15196».isPositivityPreserving_mickensDecayStep`,
  `Papers.«arxiv-2105.15196».isElementaryStableOn_mickensDecayStep`.

## Source correspondence

- `TuanHM_ver2.tex`, Section 2 (`\label{sec2}`):
  - Autonomous scalar ODE `\label{eq:1}` and general one-step difference scheme `\label{eq:1a}`.
  - Definition 1 (positivity-preserving numerical schemes):
    `Papers.«arxiv-2105.15196».IsPositivityPreserving`,
    `Papers.«arxiv-2105.15196».isPositivityPreserving_iff_step_nonneg`.
  - Definition 2 (elementary stable numerical schemes):
    `Papers.«arxiv-2105.15196».IsElementaryStableOn`,
    `Papers.«arxiv-2105.15196».IsElementaryStable`,
    `Papers.«arxiv-2105.15196».isElementaryStableOn_Ici_of_hyperbolic`, together
    with continuous and discrete 1D nonlinear indirect Lyapunov stability/instability theorems
    targeting `Dynamics.IsDiscreteLyapunovStable` and
    `Dynamics.IsDiscreteLocallyAsymptoticallyStable`.
  - Definition 3 (nonstandard finite difference schemes):
    `Papers.«arxiv-2105.15196».IsNonstandardDenominator`,
    `Papers.«arxiv-2105.15196».IsNonstandardScheme`, and explicit Euler vs. Mickens decay
    contrast witnesses.
  - Lemma 1 (`\label{plemma}`, positive invariance of $\mathbb{R}^+$):
    `Papers.«arxiv-2105.15196».isLocallyPositivelyInvariant_Ici_zero_iff`,
    `Papers.«arxiv-2105.15196».isLocallyPositivelyInvariant_Ici_zero_iff_of_contDiff_two`,
    `Papers.«arxiv-2105.15196».isPositivelyInvariant_Ici_zero_of_nonneg`,
    `Papers.«arxiv-2105.15196».isPositivelyInvariant_Ici_zero_iff_of_exists_global`.

## Source discrepancies

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_15196

open Filter Function Metric Set Topology
open scoped NNReal

/-! ### 1. Positive Invariance of `[0, ∞)` for Scalar Autonomous ODEs -/

private lemma locallyLipschitzOn_univ_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    LocallyLipschitzOn univ f := fun z _ ↦
  let ⟨K, U, hU, hK⟩ := (hf.contDiffAt (x := z)).exists_lipschitzOnWith
  ⟨K, U, mem_nhdsWithin_of_mem_nhds hU, hK⟩

private lemma hasDerivAt_sq_min_zero (u : ℝ) :
    HasDerivAt (fun w : ℝ ↦ (min w 0) ^ 2) (2 * min u 0) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have heq : (fun w : ℝ ↦ (min w 0) ^ 2) =ᶠ[𝓝 u] fun w ↦ w ^ 2 := by
      filter_upwards [Iio_mem_nhds hu] with w (hw : w < 0) using by rw [min_eq_left hw.le]
    rw [min_eq_left hu.le]
    exact (((hasDerivAt_id' u).pow 2).congr_deriv (by ring)).congr_of_eventuallyEq heq
  · rw [min_self, mul_zero, hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with w hw
    have hw_lt : |w| < c := by simpa [Real.dist_eq] using hw
    have hmin : |min w 0| ≤ |w| := by
      rcases le_or_gt w 0 with hle | hgt
      · rw [min_eq_left hle]
      · rw [min_eq_right hgt.le, abs_zero]; exact abs_nonneg w
    simp only [min_self, zero_pow two_ne_zero, sub_zero, smul_zero, Real.norm_eq_abs, abs_pow]
    nlinarith [abs_nonneg (min w 0), abs_nonneg w]
  · have heq : (fun w : ℝ ↦ (min w 0) ^ 2) =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hu] with w (hw : 0 < w) using by simp [min_eq_right hw.le]
    rw [min_eq_right hu.le, mul_zero]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq heq

private lemma nonneg_of_hasDerivWithinAt_Ici_zero {y : ℝ → ℝ} {d δ : ℝ} (hδ : 0 < δ)
    (hy0 : y 0 = 0) (hnn : ∀ t ∈ Ioo 0 δ, 0 ≤ y t) (hd : HasDerivWithinAt y d (Ici 0) 0) :
    0 ≤ d := by
  have hslope : Tendsto (slope y 0) (𝓝[>] 0) (𝓝 d) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono 0 fun s (hs : 0 < s) ↦ ⟨hs.le, hs.ne'⟩)
  refine ge_of_tendsto hslope ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  rw [slope_def_field, hy0, sub_zero, sub_zero]
  exact div_nonneg (hnn t ht) ht.1.le

/-- A subset `S ⊆ ℝ` is **locally positively invariant** for the scalar autonomous ODE `y' = f y`
if every local forward solution on `[0, T]` (`T ≥ 0`) starting in `S` remains in `S` throughout
`[0, T]`. -/
def IsLocallyPositivelyInvariant (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ T ≥ 0, ∀ y : ℝ → ℝ,
    ODE.IsLocalForwardODESol f univ (y 0) T y → y 0 ∈ S → ∀ t ∈ Icc 0 T, y t ∈ S

theorem isLocallyPositivelyInvariant_def (f : ℝ → ℝ) (S : Set ℝ) :
    IsLocallyPositivelyInvariant f S = (∀ T ≥ 0, ∀ y : ℝ → ℝ,
      ODE.IsLocalForwardODESol f univ (y 0) T y → y 0 ∈ S → ∀ t ∈ Icc 0 T, y t ∈ S) := rfl

@[grind =] theorem isLocallyPositivelyInvariant_iff {f : ℝ → ℝ} {S : Set ℝ} :
    IsLocallyPositivelyInvariant f S ↔ ∀ T ≥ 0, ∀ y : ℝ → ℝ,
      ODE.IsLocalForwardODESol f univ (y 0) T y → y 0 ∈ S → ∀ t ∈ Icc 0 T, y t ∈ S := Iff.rfl

@[simp] theorem isLocallyPositivelyInvariant_univ (f : ℝ → ℝ) :
    IsLocallyPositivelyInvariant f univ := fun _ _ _ _ _ _ _ ↦ mem_univ _

@[simp] theorem isLocallyPositivelyInvariant_empty (f : ℝ → ℝ) :
    IsLocallyPositivelyInvariant f ∅ := fun _ _ _ _ h0 _ _ ↦ False.elim h0

/-- Local positive invariance implies global positive invariance on `[0, ∞)`. -/
theorem IsLocallyPositivelyInvariant.isPositivelyInvariant {f : ℝ → ℝ} {S : Set ℝ}
    (h : IsLocallyPositivelyInvariant f S) : ODE.IsPositivelyInvariant f S := by
  rw [ODE.isPositivelyInvariant_iff]
  exact fun y hy hy0 t ht ↦ h t ht y (hy.restrict_Icc ht) hy0 t ⟨ht, le_rfl⟩

/-- For a `C¹` scalar vector field `f : ℝ → ℝ`, the nonnegative half-line `[0, ∞)` is locally
positively invariant for `y' = f y` if and only if `0 ≤ f 0`. -/
theorem isLocallyPositivelyInvariant_Ici_zero_iff {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    IsLocallyPositivelyInvariant f (Ici 0) ↔ 0 ≤ f 0 := by
  have hlip := locallyLipschitzOn_univ_of_contDiff hf
  refine ⟨fun hinv ↦ ?_, fun hf0 T hT y hy hy0 t ht ↦ ?_⟩
  · obtain ⟨δ, hδ, y, hy⟩ := ODE.exists_localForwardODESol isOpen_univ hlip (mem_univ (0 : ℝ))
    have hnn := hinv δ hδ.le y (by rwa [hy.apply_zero]) (by rw [hy.apply_zero]; exact le_rfl)
    have hd0 : HasDerivWithinAt y (f 0) (Ici 0) 0 := by
      simpa only [hy.apply_zero] using hy.hasDerivWithinAt_Ici ⟨le_rfl, hδ⟩
    exact nonneg_of_hasDerivWithinAt_Ici_zero hδ hy.apply_zero
      (fun t ht ↦ hnn t (Ioo_subset_Icc_self ht)) hd0
  · let Kset : Set ℝ := insert 0 (y '' Icc 0 T)
    obtain ⟨L, hL⟩ := (hlip.mono (subset_univ Kset)).exists_lipschitzOnWith_of_compact
      ((isCompact_Icc.image_of_continuousOn hy.continuousOn).insert 0)
    let E : ℝ → ℝ := fun s ↦ (min (y s) 0) ^ 2
    have hE_cont : ContinuousOn E (Icc 0 T) :=
      (continuous_iff_continuousAt.mpr fun u ↦
        (hasDerivAt_sq_min_zero u).continuousAt).comp_continuousOn hy.continuousOn
    have hE_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt E (2 * min (y s) 0 * f (y s)) s := fun s hs ↦
      (hasDerivAt_sq_min_zero (y s)).comp s (hy.hasDerivAt hs)
    have hE_zero := TauCeti.eq_zero_on_interval_of_deriv_le_mul (C := 2 * (L : ℝ)) hE_cont
      (fun s hs ↦ (hE_deriv s hs).differentiableAt)
      (by dsimp [E]; rw [min_eq_right hy0, zero_pow two_ne_zero]) (fun _ _ ↦ sq_nonneg _)
      (fun s hs ↦ by
        rw [(hE_deriv s hs).deriv]
        rcases le_or_gt 0 (y s) with hys | hys
        · dsimp [E]; rw [min_eq_right hys]; simp
        · have hdist : |f (y s) - f 0| ≤ (L : ℝ) * |y s - 0| := by
            simpa only [Real.dist_eq] using
              hL.dist_le_mul (y s) (mem_insert_of_mem 0 ⟨s, Ioo_subset_Icc_self hs, rfl⟩)
                0 (mem_insert 0 _)
          rw [sub_zero, abs_of_neg hys] at hdist
          have hf_low : (L : ℝ) * y s ≤ f (y s) := by linarith [(abs_le.mp hdist).1]
          dsimp [E]; rw [min_eq_left hys.le]
          nlinarith [mul_le_mul_of_nonpos_left hf_low (by linarith : 2 * y s ≤ 0)]) ht
    exact min_eq_right_iff.mp (sq_eq_zero_iff.mp hE_zero)

/-- For a `C²` scalar vector field `f : ℝ → ℝ`, the nonnegative half-line `[0, ∞)` is locally
positively invariant for `y' = f y` if and only if `0 ≤ f 0`. -/
theorem isLocallyPositivelyInvariant_Ici_zero_iff_of_contDiff_two {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) : IsLocallyPositivelyInvariant f (Ici 0) ↔ 0 ≤ f 0 :=
  isLocallyPositivelyInvariant_Ici_zero_iff (hf.of_le one_le_two)

/-- If `f : ℝ → ℝ` is `C¹` with `0 ≤ f 0`, then `[0, ∞)` is globally positively invariant for
`y' = f y`. -/
theorem isPositivelyInvariant_Ici_zero_of_nonneg {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hf0 : 0 ≤ f 0) : ODE.IsPositivelyInvariant f (Ici 0) :=
  ((isLocallyPositivelyInvariant_Ici_zero_iff hf).mpr hf0).isPositivelyInvariant

/-- For a `C¹` scalar vector field `f : ℝ → ℝ` admitting a global forward solution from `0`,
global positive invariance of `[0, ∞)` holds if and only if `0 ≤ f 0`. -/
theorem isPositivelyInvariant_Ici_zero_iff_of_exists_global {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hex : ∃ y : ℝ → ℝ, ODE.IsGlobalForwardODESol f univ 0 y) :
    ODE.IsPositivelyInvariant f (Ici 0) ↔ 0 ≤ f 0 := by
  refine ⟨fun hinv ↦ ?_, isPositivelyInvariant_Ici_zero_of_nonneg hf⟩
  obtain ⟨y, hy⟩ := hex
  rw [ODE.isPositivelyInvariant_iff] at hinv
  have hnn : ∀ t ≥ 0, 0 ≤ y t :=
    hinv y (by rwa [hy.apply_zero]) (by rw [hy.apply_zero]; exact le_rfl)
  have hd0 : HasDerivWithinAt y (f 0) (Ici 0) 0 := by
    simpa only [hy.apply_zero] using hy.hasDerivWithinAt le_rfl
  exact nonneg_of_hasDerivWithinAt_Ici_zero zero_lt_one hy.apply_zero
    (fun t ht ↦ hnn t ht.1.le) hd0

/-! ### 2. Continuous 1D Nonlinear Equilibrium Stability and Indirect Lyapunov Method -/

/-- An equilibrium `yStar ∈ S` (`f yStar = 0`) is **Lyapunov stable relative to `S`** for
`y' = f y` if for every `ε > 0` there exists `δ > 0` such that every local forward solution in `S`
starting within `δ` of `yStar` stays within `ε` of `yStar` throughout `[0, T]`. -/
def IsLyapunovStableOn (f : ℝ → ℝ) (S : Set ℝ) (yStar : ℝ) : Prop :=
  yStar ∈ S ∧ f yStar = 0 ∧ ∀ ε > 0, ∃ δ > 0, ∀ T ≥ 0, ∀ y : ℝ → ℝ,
    ODE.IsLocalForwardODESol f S (y 0) T y → |y 0 - yStar| < δ → ∀ t ∈ Icc 0 T, |y t - yStar| < ε

theorem isLyapunovStableOn_def (f : ℝ → ℝ) (S : Set ℝ) (yStar : ℝ) :
    IsLyapunovStableOn f S yStar = (yStar ∈ S ∧ f yStar = 0 ∧
      ∀ ε > 0, ∃ δ > 0, ∀ T ≥ 0, ∀ y : ℝ → ℝ,
        ODE.IsLocalForwardODESol f S (y 0) T y → |y 0 - yStar| < δ →
        ∀ t ∈ Icc 0 T, |y t - yStar| < ε) := rfl
@[grind =] theorem isLyapunovStableOn_iff {f : ℝ → ℝ} {S : Set ℝ} {yStar : ℝ} :
    IsLyapunovStableOn f S yStar ↔ yStar ∈ S ∧ f yStar = 0 ∧
      ∀ ε > 0, ∃ δ > 0, ∀ T ≥ 0, ∀ y : ℝ → ℝ,
        ODE.IsLocalForwardODESol f S (y 0) T y → |y 0 - yStar| < δ →
        ∀ t ∈ Icc 0 T, |y t - yStar| < ε := Iff.rfl
theorem IsLyapunovStableOn.mem {f : ℝ → ℝ} {S : Set ℝ} {yStar : ℝ}
    (h : IsLyapunovStableOn f S yStar) : yStar ∈ S := h.1
theorem IsLyapunovStableOn.apply_eq_zero {f : ℝ → ℝ} {S : Set ℝ} {yStar : ℝ}
    (h : IsLyapunovStableOn f S yStar) : f yStar = 0 := h.2.1

@[simp] theorem isLyapunovStableOn_univ_iff {f : ℝ → ℝ} {yStar : ℝ} :
    IsLyapunovStableOn f univ yStar ↔ ODE.IsLyapunovStable f yStar := by
  rw [isLyapunovStableOn_iff, ODE.isLyapunovStable_iff]
  simp only [mem_univ, true_and, Real.norm_eq_abs]

/-- An equilibrium `yStar ∈ S` is **locally asymptotically stable relative to `S`** for `y' = f y`
if it is Lyapunov stable relative to `S` and there exists `δ > 0` such that every initial state
`y₀ ∈ S` within `δ` of `yStar` admits a global forward solution in `S` and every global forward
solution in `S` starting at `y₀` converges to `yStar` as `t → +∞`. -/
def IsLocallyAsymptoticallyStableOn (f : ℝ → ℝ) (S : Set ℝ) (yStar : ℝ) : Prop :=
  IsLyapunovStableOn f S yStar ∧ ∃ δ > 0, ∀ y₀ ∈ S, |y₀ - yStar| < δ →
    (∃ y : ℝ → ℝ, ODE.IsGlobalForwardODESol f S y₀ y) ∧
    ∀ y : ℝ → ℝ, ODE.IsGlobalForwardODESol f S y₀ y → Tendsto y atTop (𝓝 yStar)

theorem isLocallyAsymptoticallyStableOn_def (f : ℝ → ℝ) (S : Set ℝ) (yStar : ℝ) :
    IsLocallyAsymptoticallyStableOn f S yStar =
      (IsLyapunovStableOn f S yStar ∧ ∃ δ > 0, ∀ y₀ ∈ S, |y₀ - yStar| < δ →
        (∃ y : ℝ → ℝ, ODE.IsGlobalForwardODESol f S y₀ y) ∧
        ∀ y : ℝ → ℝ, ODE.IsGlobalForwardODESol f S y₀ y → Tendsto y atTop (𝓝 yStar)) := rfl
@[grind =] theorem isLocallyAsymptoticallyStableOn_iff {f : ℝ → ℝ} {S : Set ℝ} {yStar : ℝ} :
    IsLocallyAsymptoticallyStableOn f S yStar ↔
      IsLyapunovStableOn f S yStar ∧ ∃ δ > 0, ∀ y₀ ∈ S, |y₀ - yStar| < δ →
        (∃ y : ℝ → ℝ, ODE.IsGlobalForwardODESol f S y₀ y) ∧
        ∀ y : ℝ → ℝ, ODE.IsGlobalForwardODESol f S y₀ y → Tendsto y atTop (𝓝 yStar) := Iff.rfl
theorem IsLocallyAsymptoticallyStableOn.isLyapunovStableOn {f : ℝ → ℝ} {S : Set ℝ} {yStar : ℝ}
    (h : IsLocallyAsymptoticallyStableOn f S yStar) : IsLyapunovStableOn f S yStar := h.1
theorem IsLocallyAsymptoticallyStableOn.mem {f : ℝ → ℝ} {S : Set ℝ} {yStar : ℝ}
    (h : IsLocallyAsymptoticallyStableOn f S yStar) : yStar ∈ S := h.1.mem
theorem IsLocallyAsymptoticallyStableOn.apply_eq_zero {f : ℝ → ℝ} {S : Set ℝ} {yStar : ℝ}
    (h : IsLocallyAsymptoticallyStableOn f S yStar) : f yStar = 0 := h.1.apply_eq_zero

/-- Domain-relative local asymptotic stability on `Set.univ` implies
`ODE.IsLocallyAsymptoticallyStable`. -/
theorem IsLocallyAsymptoticallyStableOn.isLocallyAsymptoticallyStable {f : ℝ → ℝ} {yStar : ℝ}
    (h : IsLocallyAsymptoticallyStableOn f univ yStar) :
    ODE.IsLocallyAsymptoticallyStable f yStar := by
  rw [ODE.isLocallyAsymptoticallyStable_iff]
  obtain ⟨hstab, δ, hδ, hattr⟩ := h
  refine ⟨isLyapunovStableOn_univ_iff.mp hstab, δ, hδ, fun y hy h0 ↦ ?_⟩
  rw [Real.norm_eq_abs] at h0; exact (hattr (y 0) (mem_univ _) h0).2 y hy

/-- For a `C¹` scalar vector field `f : ℝ → ℝ`, `IsLocallyAsymptoticallyStableOn f Set.univ yStar`
is equivalent to `ODE.IsLocallyAsymptoticallyStable f yStar`. -/
theorem isLocallyAsymptoticallyStableOn_univ_iff_of_contDiff {f : ℝ → ℝ} {yStar : ℝ}
    (hf : ContDiff ℝ 1 f) :
    IsLocallyAsymptoticallyStableOn f univ yStar ↔ ODE.IsLocallyAsymptoticallyStable f yStar := by
  refine ⟨IsLocallyAsymptoticallyStableOn.isLocallyAsymptoticallyStable, fun h ↦ ?_⟩
  rw [ODE.isLocallyAsymptoticallyStable_iff] at h
  obtain ⟨hstab, δ₂, hδ₂, hattr⟩ := h
  have hstab_on : IsLyapunovStableOn f univ yStar := isLyapunovStableOn_univ_iff.mpr hstab
  obtain ⟨δ₁, hδ₁, htrap⟩ := hstab_on.2.2 1 zero_lt_one
  refine ⟨hstab_on, min (min δ₁ δ₂) 1, lt_min (lt_min hδ₁ hδ₂) zero_lt_one,
    fun y₀ _ hy₀ ↦ ⟨?_, fun y hy ↦ ?_⟩⟩
  · have hy₀_1 : |y₀ - yStar| < δ₁ := hy₀.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hy₀_le1 : |y₀ - yStar| ≤ 1 := (hy₀.trans_le (min_le_right _ _)).le
    obtain ⟨y, hy, _⟩ := ODE.exists_globalForwardODESol_of_compact_trap (x₀ := y₀) isOpen_univ
      (locallyLipschitzOn_univ_of_contDiff hf) (isCompact_closedBall yStar 1) (subset_univ _)
      (by rwa [Metric.mem_closedBall, Real.dist_eq])
      (fun T hT y hy t ht ↦ by
        rw [Metric.mem_closedBall, Real.dist_eq]
        exact (htrap T hT y (by rwa [hy.apply_zero]) (by rwa [hy.apply_zero]) t ht).le)
    exact ⟨y, hy⟩
  · exact hattr y (by rwa [hy.apply_zero]) (by
      rw [Real.norm_eq_abs, hy.apply_zero]
      exact hy₀.trans_le ((min_le_left _ _).trans (min_le_right _ _)))

/-- An equilibrium `yStar ∈ S` (`f yStar = 0`) is **Lyapunov unstable relative to `S`** if it is
not Lyapunov stable relative to `S`. -/
def IsLyapunovUnstableOn (f : ℝ → ℝ) (S : Set ℝ) (yStar : ℝ) : Prop :=
  yStar ∈ S ∧ f yStar = 0 ∧ ¬ IsLyapunovStableOn f S yStar

theorem isLyapunovUnstableOn_def (f : ℝ → ℝ) (S : Set ℝ) (yStar : ℝ) :
    IsLyapunovUnstableOn f S yStar =
      (yStar ∈ S ∧ f yStar = 0 ∧ ¬ IsLyapunovStableOn f S yStar) := rfl
@[grind =] theorem isLyapunovUnstableOn_iff {f : ℝ → ℝ} {S : Set ℝ} {yStar : ℝ} :
    IsLyapunovUnstableOn f S yStar ↔
      yStar ∈ S ∧ f yStar = 0 ∧ ¬ IsLyapunovStableOn f S yStar := Iff.rfl
theorem IsLyapunovUnstableOn.mem {f : ℝ → ℝ} {S : Set ℝ} {yStar : ℝ}
    (h : IsLyapunovUnstableOn f S yStar) : yStar ∈ S := h.1
theorem IsLyapunovUnstableOn.apply_eq_zero {f : ℝ → ℝ} {S : Set ℝ} {yStar : ℝ}
    (h : IsLyapunovUnstableOn f S yStar) : f yStar = 0 := h.2.1
theorem IsLyapunovUnstableOn.not_isLyapunovStableOn {f : ℝ → ℝ} {S : Set ℝ} {yStar : ℝ}
    (h : IsLyapunovUnstableOn f S yStar) : ¬ IsLyapunovStableOn f S yStar := h.2.2

/-- An equilibrium `yStar : ℝ` (`f yStar = 0`) is **Lyapunov unstable** on `ℝ` if it is not
Lyapunov stable. -/
def IsLyapunovUnstable (f : ℝ → ℝ) (yStar : ℝ) : Prop :=
  f yStar = 0 ∧ ¬ ODE.IsLyapunovStable f yStar

theorem isLyapunovUnstable_def (f : ℝ → ℝ) (yStar : ℝ) :
    IsLyapunovUnstable f yStar = (f yStar = 0 ∧ ¬ ODE.IsLyapunovStable f yStar) := rfl
@[grind =] theorem isLyapunovUnstable_iff {f : ℝ → ℝ} {yStar : ℝ} :
    IsLyapunovUnstable f yStar ↔ f yStar = 0 ∧ ¬ ODE.IsLyapunovStable f yStar := Iff.rfl
theorem IsLyapunovUnstable.apply_eq_zero {f : ℝ → ℝ} {yStar : ℝ}
    (h : IsLyapunovUnstable f yStar) : f yStar = 0 := h.1
theorem IsLyapunovUnstable.not_isLyapunovStable {f : ℝ → ℝ} {yStar : ℝ}
    (h : IsLyapunovUnstable f yStar) : ¬ ODE.IsLyapunovStable f yStar := h.2

@[simp] theorem isLyapunovUnstableOn_univ_iff {f : ℝ → ℝ} {yStar : ℝ} :
    IsLyapunovUnstableOn f univ yStar ↔ IsLyapunovUnstable f yStar := by
  rw [isLyapunovUnstableOn_iff, isLyapunovUnstable_iff, isLyapunovStableOn_univ_iff]; simp

private noncomputable def extendC1FromIciZero (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  if 0 ≤ y then f y else f 0 + derivWithin f (Ici 0) 0 * y

private lemma extendC1FromIciZero_of_nonneg (f : ℝ → ℝ) {y : ℝ} (hy : 0 ≤ y) :
    extendC1FromIciZero f y = f y := ite_eq_left hy

private lemma hasDerivAt_extendC1FromIciZero {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ici 0)) (y : ℝ) :
    HasDerivAt (extendC1FromIciZero f)
      (if 0 ≤ y then derivWithin f (Ici 0) y else derivWithin f (Ici 0) 0) y := by
  let d₀ := derivWithin f (Ici 0) 0
  have hdiff : DifferentiableOn ℝ f (Ici 0) := hf.differentiableOn one_ne_zero
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [ite_eq_right (not_le.mpr hy)]
    have heq : extendC1FromIciZero f =ᶠ[𝓝 y] fun w ↦ f 0 + d₀ * w := by
      filter_upwards [Iio_mem_nhds hy] with w (hw : w < 0) using ite_eq_right (not_le.mpr hw)
    exact ((((hasDerivAt_id y).const_mul d₀).const_add (f 0)).congr_deriv
      (by simp [d₀])).congr_of_eventuallyEq heq
  · rw [ite_eq_left le_rfl, ← hasDerivWithinAt_univ, ← Ici_union_Iic (a := (0 : ℝ))]
    have hd_right : HasDerivWithinAt (extendC1FromIciZero f) d₀ (Ici 0) 0 :=
      (hdiff 0 (le_rfl : (0 : ℝ) ∈ Ici 0)).hasDerivWithinAt.congr
        (fun _ hw ↦ ite_eq_left hw) (ite_eq_left le_rfl)
    have hd_left : HasDerivWithinAt (extendC1FromIciZero f) d₀ (Iic 0) 0 := by
      have haff : HasDerivWithinAt (fun w : ℝ ↦ f 0 + d₀ * w) d₀ (Iic 0) 0 :=
        (((hasDerivAt_id (0 : ℝ)).const_mul d₀).const_add (f 0)).congr_deriv
          (by simp) |>.hasDerivWithinAt
      refine haff.congr (fun w (hw : w ≤ 0) ↦ ?_) (by simp [extendC1FromIciZero])
      exact hw.eq_or_lt.elim (fun h ↦ by simp [h, extendC1FromIciZero])
        (fun hlt ↦ ite_eq_right (not_le.mpr hlt))
    exact hd_right.union hd_left
  · rw [ite_eq_left hy.le]
    have hd_in : HasDerivAt f (derivWithin f (Ici 0) y) y :=
      (hdiff y hy.le).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hy)
    have heq : extendC1FromIciZero f =ᶠ[𝓝 y] f := by
      filter_upwards [Ioi_mem_nhds hy] with w (hw : 0 < w) using ite_eq_left hw.le
    exact hd_in.congr_of_eventuallyEq heq

private lemma contDiff_extendC1FromIciZero {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ici 0)) :
    ContDiff ℝ 1 (extendC1FromIciZero f) := by
  let F' : ℝ → ℝ := fun y ↦ if 0 ≤ y then derivWithin f (Ici 0) y else derivWithin f (Ici 0) 0
  have hhd := hasDerivAt_extendC1FromIciZero hf
  have hF'_cont : Continuous F' := by
    rw [← continuousOn_univ, ← Ici_union_Iic (a := (0 : ℝ))]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Ici isClosed_Iic
    · exact (hf.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).congr
        fun _ (hy : 0 ≤ _) ↦ ite_eq_left hy
    · refine (continuousOn_const :
          ContinuousOn (fun _ : ℝ ↦ derivWithin f (Ici 0) 0) (Iic 0)).congr fun y (hy : y ≤ 0) ↦ ?_
      rcases hy.eq_or_lt with rfl | hlt
      · exact ite_eq_left le_rfl
      · exact ite_eq_right (not_le.mpr hlt)
  exact contDiff_one_iff_deriv.mpr ⟨fun y ↦ (hhd y).differentiableAt,
    by simpa only [show deriv (extendC1FromIciZero f) = F' from funext fun y ↦ (hhd y).deriv]⟩

private lemma deriv_extendC1FromIciZero_of_nonneg {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ici 0))
    {y : ℝ} (hy : 0 ≤ y) : deriv (extendC1FromIciZero f) y = derivWithin f (Ici 0) y := by
  rw [(hasDerivAt_extendC1FromIciZero hf y).deriv, ite_eq_left hy]

private lemma isLocalForwardODESol_extendC1_iff {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ici 0))
    (hf0 : 0 ≤ f 0) {T : ℝ} {y : ℝ → ℝ} :
    ODE.IsLocalForwardODESol f (Ici 0) (y 0) T y ↔
      y 0 ∈ Ici 0 ∧ ODE.IsLocalForwardODESol (extendC1FromIciZero f) univ (y 0) T y := by
  refine ⟨fun hy ↦ ⟨hy.mem_domain ⟨le_rfl, hy.nonneg⟩, hy.nonneg, rfl, fun _ _ ↦ mem_univ _,
    fun t ht ↦ ?_⟩, fun ⟨hy0, hy⟩ ↦ ?_⟩
  · rw [extendC1FromIciZero_of_nonneg f (hy.mem_domain ht)]; exact hy.hasDerivWithinAt ht
  · have hinv := (isLocallyPositivelyInvariant_Ici_zero_iff (contDiff_extendC1FromIciZero hf)).mpr
      (by rwa [extendC1FromIciZero_of_nonneg f le_rfl])
    have hmem : ∀ t ∈ Icc 0 T, y t ∈ Ici 0 := hinv T hy.nonneg y hy hy0
    refine ⟨hy.nonneg, rfl, hmem, fun t ht ↦ ?_⟩
    rw [← extendC1FromIciZero_of_nonneg f (hmem t ht)]; exact hy.hasDerivWithinAt ht

private lemma isGlobalForwardODESol_extendC1_iff {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ici 0))
    (hf0 : 0 ≤ f 0) {y₀ : ℝ} (hy₀ : y₀ ∈ Ici 0) {y : ℝ → ℝ} :
    ODE.IsGlobalForwardODESol f (Ici 0) y₀ y ↔
      ODE.IsGlobalForwardODESol (extendC1FromIciZero f) univ y₀ y := by
  refine ⟨fun hy ↦ ⟨hy.apply_zero, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩, fun hy ↦ ?_⟩
  · rw [extendC1FromIciZero_of_nonneg f (hy.mem_domain ht)]; exact hy.hasDerivWithinAt ht
  · have hinv := isPositivelyInvariant_Ici_zero_of_nonneg (contDiff_extendC1FromIciZero hf)
      (by rwa [extendC1FromIciZero_of_nonneg f le_rfl])
    rw [ODE.isPositivelyInvariant_iff] at hinv
    have hmem : ∀ t ∈ Ici 0, y t ∈ Ici 0 :=
      hinv y (by rwa [hy.apply_zero]) (by rwa [hy.apply_zero])
    refine ⟨hy.apply_zero, hmem, fun t ht ↦ ?_⟩
    rw [← extendC1FromIciZero_of_nonneg f (hmem t ht)]; exact hy.hasDerivWithinAt ht

private lemma lt_barrier_Icc {V V' : ℝ → ℝ} {T B : ℝ}
    (hV : ContinuousOn V (Icc 0 T)) (hVd : ∀ s ∈ Ico 0 T, HasDerivWithinAt V (V' s) (Ici s) s)
    (hV0 : V 0 < B) (hdec : ∀ s ∈ Ico 0 T, V s ≤ B → V' s ≤ 0) :
    ∀ t ∈ Icc 0 T, V t < B := fun t ht ↦ by
  by_contra hnot; push Not at hnot
  let S : Set ℝ := {s ∈ Icc 0 t | B ≤ V s}
  have hV_sub : ContinuousOn V (Icc 0 t) := hV.mono (Icc_subset_Icc_right ht.2)
  have hmem : sInf S ∈ S :=
    (hV_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
      ⟨t, ⟨ht.1, le_rfl⟩, hnot⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
    (hV_sub.mono (Icc_subset_Icc_right hmem.1.2))
    (fun s hs ↦ hVd s ⟨hs.1, hs.2.trans_le (hmem.1.2.trans ht.2)⟩)
    (fun s hs ↦ by
      have hlt : V s < B := by
        by_contra hge; push Not at hge
        exact not_le_of_gt hs.2
          (csInf_le ⟨0, fun _ hr ↦ hr.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, hge⟩)
      simpa using hdec s ⟨hs.1, hs.2.trans_le (hmem.1.2.trans ht.2)⟩ hlt.le)
    ⟨hmem.1.1, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hle; linarith [hmem.2]

/-- **1D Continuous Indirect Lyapunov Stability on `Set.univ`**: if `f : ℝ → ℝ` is `C¹` with
`f yStar = 0` and `deriv f yStar < 0`, then `yStar` is locally asymptotically stable on `Set.univ`
(including global forward existence for all initial states near `yStar`). -/
theorem isLocallyAsymptoticallyStableOn_univ_of_deriv_neg {f : ℝ → ℝ} {yStar : ℝ}
    (hf : ContDiff ℝ 1 f) (heq : f yStar = 0) (hd : deriv f yStar < 0) :
    IsLocallyAsymptoticallyStableOn f univ yStar := by
  let μ : ℝ := -deriv f yStar
  have hμ : 0 < μ := neg_pos.mpr hd
  have hfd : HasDerivAt f (-μ) yStar := by
    simpa only [μ, neg_neg] using (hf.differentiable one_ne_zero yStar).hasDerivAt
  obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.eventually_nhds_iff.mp
    ((Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hfd)) (half_pos hμ))
  have hquad : ∀ u : ℝ, |u - yStar| < ρ → 2 * (u - yStar) * f u ≤ -μ * (u - yStar) ^ 2 := by
    intro u hu
    have hrem : |f u + μ * (u - yStar)| ≤ (μ / 2) * |u - yStar| := by
      have h0 := hρ_ball (y := u) (by rwa [Real.dist_eq])
      simp only [heq, sub_zero, smul_eq_mul, Real.norm_eq_abs] at h0; convert h0 using 2; ring
    have hprod : |(u - yStar) * (f u + μ * (u - yStar))| ≤ (μ / 2) * (u - yStar) ^ 2 := by
      rw [abs_mul, ← sq_abs]; nlinarith [mul_le_mul_of_nonneg_left hrem (abs_nonneg (u - yStar))]
    linarith [(abs_le.mp hprod).2]
  have hsq_cont : ∀ {y : ℝ → ℝ} {s : Set ℝ}, ContinuousOn y s →
      ContinuousOn (fun t ↦ (y t - yStar) ^ 2) s := fun hyc ↦
    ((continuous_id'.sub continuous_const).pow 2).comp_continuousOn hyc
  have hsq_deriv : ∀ {y : ℝ → ℝ} {s : ℝ}, HasDerivWithinAt y (f (y s)) (Ici s) s →
      HasDerivWithinAt (fun t ↦ (y t - yStar) ^ 2) (2 * (y s - yStar) * f (y s)) (Ici s) s :=
    fun {y s} hyd ↦ by
      have hd1 : HasDerivWithinAt (fun t ↦ y t - yStar) (f (y s)) (Ici s) s := hyd.sub_const yStar
      exact ((hd1.fun_mul hd1).congr_deriv (by ring)).congr
        (fun t _ ↦ sq (y t - yStar)) (sq (y s - yStar))
  have hstab_r : ∀ {r T : ℝ} {y : ℝ → ℝ}, 0 < r → r < ρ →
      ODE.IsLocalForwardODESol f univ (y 0) T y → |y 0 - yStar| < r →
      ∀ t ∈ Icc 0 T, |y t - yStar| < r := fun {r T y} hr hrρ hy hy0 t ht ↦ by
    have hVt := lt_barrier_Icc (V := fun s ↦ (y s - yStar) ^ 2)
      (V' := fun s ↦ 2 * (y s - yStar) * f (y s)) (B := r ^ 2)
      (hsq_cont hy.continuousOn) (fun s hs ↦ hsq_deriv (hy.hasDerivWithinAt_Ici hs))
      (sq_lt_sq.mpr (by rwa [abs_of_pos hr]))
      (fun s _ hVs ↦ (hquad (y s) ((abs_le.mpr (abs_le_of_sq_le_sq' hVs hr.le)).trans_lt
        hrρ)).trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))) t ht
    exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hVt hr.le)
  refine ⟨⟨mem_univ _, heq, fun ε hε ↦ ?_⟩, ρ / 2, half_pos hρ, fun y₀ _ hy₀ ↦ ⟨?_, fun y hy ↦ ?_⟩⟩
  · exact ⟨min ε (ρ / 2), lt_min hε (half_pos hρ), fun T _ y hy h0 t ht ↦ (hstab_r
      (lt_min hε (half_pos hρ)) ((min_le_right _ _).trans_lt (half_lt_self hρ)) hy h0 t
      ht).trans_le (min_le_left _ _)⟩
  · obtain ⟨y, hy, _⟩ := ODE.exists_globalForwardODESol_of_compact_trap (x₀ := y₀) isOpen_univ
      (locallyLipschitzOn_univ_of_contDiff hf) (isCompact_closedBall yStar (ρ / 2)) (subset_univ _)
      (by rw [Metric.mem_closedBall, Real.dist_eq]; exact hy₀.le)
      (fun T _ y hy t ht ↦ by
        rw [Metric.mem_closedBall, Real.dist_eq]
        exact (hstab_r (half_pos hρ) (half_lt_self hρ)
          (by rwa [hy.apply_zero]) (by rwa [hy.apply_zero]) t ht).le)
    exact ⟨y, hy⟩
  · have hstay : ∀ s ∈ Ici (0 : ℝ), |y s - yStar| < ρ := fun s hs ↦
      (hstab_r (half_pos hρ) (half_lt_self hρ) (by rw [hy.apply_zero]; exact hy.restrict_Icc hs)
        (by rwa [hy.apply_zero]) s ⟨hs, le_rfl⟩).trans (half_lt_self hρ)
    have hlim_sq : Tendsto (fun t : ℝ ↦ (y t - yStar) ^ 2) atTop (𝓝 0) := by
      have htop : Tendsto (fun t : ℝ ↦ (y 0 - yStar) ^ 2 * Real.exp (-μ * t)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, id_eq, mul_zero, neg_mul] using
          tendsto_const_nhds (x := (y 0 - yStar) ^ 2) |>.mul
            (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hμ))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
        (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hdec := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
        (V := fun s ↦ (y s - yStar) ^ 2) (V' := fun s ↦ 2 * (y s - yStar) * f (y s))
        (a := 0) (lam := μ) (hsq_cont hy.continuousOn)
        (fun s hs ↦ hsq_deriv (hy.hasDerivWithinAt_Ici hs))
        (fun s hs ↦ hquad (y s) (hstay s hs)) ht
      rw [sub_zero] at hdec; exact hdec
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Function.comp_def, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hlim_sq

/-- **1D Continuous Indirect Lyapunov Stability on `ℝ`**: if `f : ℝ → ℝ` is `C¹` with
`f yStar = 0` and `deriv f yStar < 0`, then `yStar` is locally asymptotically stable. -/
theorem isLocallyAsymptoticallyStable_of_deriv_neg {f : ℝ → ℝ} {yStar : ℝ}
    (hf : ContDiff ℝ 1 f) (heq : f yStar = 0) (hd : deriv f yStar < 0) :
    ODE.IsLocallyAsymptoticallyStable f yStar :=
  (isLocallyAsymptoticallyStableOn_univ_of_deriv_neg hf heq hd).isLocallyAsymptoticallyStable

/-- **1D Continuous Indirect Lyapunov Stability on `[0, ∞)`**: if `f : ℝ → ℝ` is `C¹` on `[0, ∞)`
with `0 ≤ f 0`, `yStar ∈ [0, ∞)`, `f yStar = 0`, and `derivWithin f (Set.Ici 0) yStar < 0`, then
`yStar` is locally asymptotically stable relative to `[0, ∞)`. -/
theorem isLocallyAsymptoticallyStableOn_Ici_of_derivWithin_neg {f : ℝ → ℝ} {yStar : ℝ}
    (hf : ContDiffOn ℝ 1 f (Ici 0)) (hf0 : 0 ≤ f 0) (hy : yStar ∈ Ici 0)
    (heq : f yStar = 0) (hd : derivWithin f (Ici 0) yStar < 0) :
    IsLocallyAsymptoticallyStableOn f (Ici 0) yStar := by
  obtain ⟨hF_stab, δ, hδ, hF_attr⟩ := isLocallyAsymptoticallyStableOn_univ_of_deriv_neg
    (contDiff_extendC1FromIciZero hf) (by rwa [extendC1FromIciZero_of_nonneg f hy])
    (by rwa [deriv_extendC1FromIciZero_of_nonneg hf hy])
  refine ⟨⟨hy, heq, fun ε hε ↦ ?_⟩, δ, hδ, fun y₀ hy₀ hdist ↦ ?_⟩
  · obtain ⟨δ', hδ', hstab'⟩ := hF_stab.2.2 ε hε
    exact ⟨δ', hδ', fun T hT y hy_sol h0 t ht ↦
      hstab' T hT y ((isLocalForwardODESol_extendC1_iff hf hf0).mp hy_sol).2 h0 t ht⟩
  · obtain ⟨⟨y_ex, hy_ex⟩, hattr⟩ := hF_attr y₀ (mem_univ _) hdist
    exact ⟨⟨y_ex, (isGlobalForwardODESol_extendC1_iff hf hf0 hy₀).mpr hy_ex⟩,
      fun y hy_sol ↦ hattr y ((isGlobalForwardODESol_extendC1_iff hf hf0 hy₀).mp hy_sol)⟩

private lemma exists_right_escape_of_deriv_pos {f : ℝ → ℝ} {yStar : ℝ}
    (hf : ContDiff ℝ 1 f) (heq : f yStar = 0) (hd : 0 < deriv f yStar) :
    ∃ ε₀ > 0, ∀ δ > 0, ∃ y₀ : ℝ, yStar < y₀ ∧ |y₀ - yStar| < δ ∧
      ∃ T ≥ 0, ∃ y : ℝ → ℝ, ODE.IsLocalForwardODESol f univ y₀ T y ∧ ε₀ ≤ |y T - yStar| := by
  let d : ℝ := deriv f yStar
  have hfd : HasDerivAt f d yStar := (hf.differentiable one_ne_zero yStar).hasDerivAt
  obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.eventually_nhds_iff.mp
    ((Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hfd)) (half_pos hd))
  have hf_low : ∀ u : ℝ, yStar < u → u - yStar ≤ ρ / 2 → (d / 2) * (u - yStar) ≤ f u := by
    intro u hu_gt hu_le
    have hpos : 0 < u - yStar := sub_pos.mpr hu_gt
    have h0 := hρ_ball (y := u)
      (by rw [Real.dist_eq, abs_of_pos hpos]; exact hu_le.trans_lt (half_lt_self hρ))
    simp only [heq, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_of_pos hpos] at h0
    have hrem : |f u - d * (u - yStar)| ≤ (d / 2) * (u - yStar) := by convert h0 using 2; ring
    linarith [(abs_le.mp hrem).1]
  let ε₀ : ℝ := ρ / 2
  have hε₀ : 0 < ε₀ := half_pos hρ
  refine ⟨ε₀, hε₀, fun δ hδ ↦ ?_⟩
  let s : ℝ := min (δ / 2) (ε₀ / 2)
  have hs : 0 < s := lt_min (half_pos hδ) (half_pos hε₀)
  let y₀ : ℝ := yStar + s
  have hy₀_dist : |y₀ - yStar| < δ := by
    rw [show y₀ - yStar = s by ring, abs_of_pos hs]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  refine ⟨y₀, lt_add_of_pos_right yStar hs, hy₀_dist, ?_⟩
  by_contra hno; push Not at hno
  obtain ⟨y, hy_sol, hy_ball⟩ := ODE.exists_globalForwardODESol_of_compact_trap isOpen_univ
    (locallyLipschitzOn_univ_of_contDiff hf) (isCompact_closedBall yStar ε₀) (subset_univ _)
    (by
      rw [Metric.mem_closedBall, Real.dist_eq, show y₀ - yStar = s by ring, abs_of_pos hs]
      exact (min_le_right _ _).trans (half_le_self hε₀.le))
    (fun T _ y hy t ht ↦ by
      rw [Metric.mem_closedBall, Real.dist_eq]
      exact (hno t ht.1 y (hy.restrict_Icc ht.1 ht.2)).le)
  have hy_ub : ∀ τ ≥ 0, y τ - yStar ≤ ε₀ := fun τ hτ ↦
    (le_abs_self _).trans (by simpa [Metric.mem_closedBall, Real.dist_eq] using hy_ball τ hτ)
  have hy_gt : ∀ t ≥ 0, yStar < y t := fun t ht ↦ by
    by_contra hle; push Not at hle
    let Sbad : Set ℝ := {τ ∈ Icc 0 t | y τ ≤ yStar}
    have hy_icc : ContinuousOn y (Icc 0 t) := hy_sol.continuousOn.mono Icc_subset_Ici_self
    have hmem : sInf Sbad ∈ Sbad :=
      (hy_icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csInf_mem
        ⟨t, ⟨ht, le_rfl⟩, hle⟩ ⟨0, fun _ hτ ↦ hτ.1.1⟩
    have ht₁_pos : 0 < sInf Sbad := lt_of_le_of_ne hmem.1.1 fun h0 ↦ by
      have h0le : y 0 ≤ yStar := h0 ▸ hmem.2; rw [hy_sol.apply_zero] at h0le; linarith
    have hmono : MonotoneOn y (Icc 0 (sInf Sbad)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun τ ↦ f (y τ))
        (convex_Icc 0 (sInf Sbad)) (hy_icc.mono (Icc_subset_Icc_right hmem.1.2))
        (fun τ hτ ↦ ?_) (fun τ hτ ↦ ?_)
      · have hτ' : τ ∈ Ioo 0 (sInf Sbad) := by simpa only [interior_Icc] using hτ
        exact (hy_sol.hasDerivAt hτ'.1).hasDerivWithinAt
      · have hτ' : τ ∈ Ioo 0 (sInf Sbad) := by simpa only [interior_Icc] using hτ
        have hgt_τ : yStar < y τ := by
          by_contra hle_τ; push Not at hle_τ
          exact not_le_of_gt hτ'.2
            (csInf_le ⟨0, fun _ hr ↦ hr.1.1⟩ ⟨⟨hτ'.1.le, hτ'.2.le.trans hmem.1.2⟩, hle_τ⟩)
        exact (mul_pos (half_pos hd) (sub_pos.mpr hgt_τ)).le.trans
          (hf_low (y τ) hgt_τ (hy_ub τ hτ'.1.le))
    have h0_le : y 0 ≤ y (sInf Sbad) := hmono ⟨le_rfl, ht₁_pos.le⟩ ⟨ht₁_pos.le, le_rfl⟩ ht₁_pos.le
    rw [hy_sol.apply_zero] at h0_le; linarith [hmem.2]
  let T_esc : ℝ := (2 / d) * (ε₀ / s)
  have hT_esc : 0 ≤ T_esc := by positivity
  have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (V := fun τ ↦ -(y τ - yStar))
    (V' := fun τ ↦ -f (y τ)) (a := 0) (lam := -(d / 2))
    ((hy_sol.continuousOn.sub continuousOn_const).neg)
    (fun τ hτ ↦ ((hy_sol.hasDerivWithinAt_Ici hτ).sub_const yStar).neg)
    (fun τ hτ ↦ by linarith [hf_low (y τ) (hy_gt τ hτ) (hy_ub τ hτ)]) hT_esc
  have hd_ne : d ≠ 0 := hd.ne'
  have hexp : s + ε₀ ≤ s * Real.exp ((d / 2) * T_esc) := by
    rw [show s + ε₀ = s * (1 + (d / 2) * T_esc) by dsimp [T_esc]; field_simp [hd_ne, hs.ne']]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((d / 2) * T_esc)]) hs.le
  have hWT := hy_ub T_esc hT_esc
  rw [hy_sol.apply_zero, show y₀ - yStar = s by ring, sub_zero, neg_neg] at hgron
  linarith

/-- **1D Continuous Indirect Lyapunov Instability on `ℝ`**: if `f : ℝ → ℝ` is `C¹` with
`f yStar = 0` and `0 < deriv f yStar`, then `yStar` is Lyapunov unstable. -/
theorem isLyapunovUnstable_of_deriv_pos {f : ℝ → ℝ} {yStar : ℝ}
    (hf : ContDiff ℝ 1 f) (heq : f yStar = 0) (hd : 0 < deriv f yStar) :
    IsLyapunovUnstable f yStar := by
  refine ⟨heq, fun hstab ↦ ?_⟩
  obtain ⟨ε₀, hε₀, hesc⟩ := exists_right_escape_of_deriv_pos hf heq hd
  obtain ⟨δ, hδ, hδ_stab⟩ := (isLyapunovStableOn_univ_iff.mpr hstab).2.2 ε₀ hε₀
  obtain ⟨y₀, _, hy₀_dist, T, hT, y, hy, hge⟩ := hesc δ hδ
  linarith [hδ_stab T hT y (by rwa [hy.apply_zero]) (by rwa [hy.apply_zero]) T ⟨hT, le_rfl⟩]

/-- **1D Continuous Indirect Lyapunov Instability on `[0, ∞)`**: if `f : ℝ → ℝ` is `C¹` on
`[0, ∞)` with `0 ≤ f 0`, `yStar ∈ [0, ∞)`, `f yStar = 0`, and `0 < derivWithin f (Set.Ici 0) yStar`,
then `yStar` is Lyapunov unstable relative to `[0, ∞)`. -/
theorem isLyapunovUnstableOn_Ici_of_derivWithin_pos {f : ℝ → ℝ} {yStar : ℝ}
    (hf : ContDiffOn ℝ 1 f (Ici 0)) (hf0 : 0 ≤ f 0) (hy : yStar ∈ Ici 0)
    (heq : f yStar = 0) (hd : 0 < derivWithin f (Ici 0) yStar) :
    IsLyapunovUnstableOn f (Ici 0) yStar := by
  refine ⟨hy, heq, fun hstab ↦ ?_⟩
  obtain ⟨ε₀, hε₀, hesc⟩ := exists_right_escape_of_deriv_pos (contDiff_extendC1FromIciZero hf)
    (by rwa [extendC1FromIciZero_of_nonneg f hy])
    (by rwa [deriv_extendC1FromIciZero_of_nonneg hf hy])
  obtain ⟨δ, hδ, hδ_stab⟩ := hstab.2.2 ε₀ hε₀
  obtain ⟨y₀, hy₀_gt, hy₀_dist, T, hT, y, hy_F, hge⟩ := hesc δ hδ
  have hy₀_mem : y₀ ∈ Ici 0 := le_trans hy hy₀_gt.le
  have hy_f : ODE.IsLocalForwardODESol f (Ici 0) (y 0) T y :=
    (isLocalForwardODESol_extendC1_iff hf hf0).mpr
      ⟨by rwa [hy_F.apply_zero], by rwa [hy_F.apply_zero]⟩
  linarith [hδ_stab T hT y hy_f (by rwa [hy_F.apply_zero]) T ⟨hT, le_rfl⟩]

/-! ### 3. Positivity-Preserving Schemes and Discrete 1D Nonlinear Stability -/

/-- A one-step numerical scheme `y_{n+1} = step h y_n` is **positivity-preserving** if for every
step size `h > 0` and initial state `y₀ ≥ 0`, all iterates `(step h)^[n] y₀` remain nonnegative. -/
def IsPositivityPreserving (step : ℝ → ℝ → ℝ) : Prop :=
  ∀ h > 0, ∀ y₀ ≥ 0, ∀ n : ℕ, 0 ≤ (step h)^[n] y₀

theorem isPositivityPreserving_def (step : ℝ → ℝ → ℝ) :
    IsPositivityPreserving step = (∀ h > 0, ∀ y₀ ≥ 0, ∀ n : ℕ, 0 ≤ (step h)^[n] y₀) := rfl
@[grind =] theorem isPositivityPreserving_iff {step : ℝ → ℝ → ℝ} :
    IsPositivityPreserving step ↔ ∀ h > 0, ∀ y₀ ≥ 0, ∀ n : ℕ, 0 ≤ (step h)^[n] y₀ := Iff.rfl

/-- A one-step scheme `step` preserves positivity across all iterates if and only if a single step
maps `[0, ∞)` into `[0, ∞)` for every `h > 0`. -/
theorem isPositivityPreserving_iff_step_nonneg {step : ℝ → ℝ → ℝ} :
    IsPositivityPreserving step ↔ ∀ h > 0, ∀ y ≥ 0, 0 ≤ step h y := by
  refine ⟨fun hpos h hh y hy ↦ by simpa using hpos h hh y hy 1, fun hstep h hh y₀ hy₀ n ↦ ?_⟩
  induction n with
  | zero => simpa using hy₀
  | succ _ ih => rw [Function.iterate_succ_apply']; exact hstep h hh _ ih

/-- Every positive step size of a positivity-preserving scheme maps `[0, ∞)` into itself. -/
theorem IsPositivityPreserving.mapsTo_Ici {step : ℝ → ℝ → ℝ} (hpos : IsPositivityPreserving step)
    {h : ℝ} (hh : 0 < h) : MapsTo (step h) (Ici 0) (Ici 0) :=
  fun _ hy ↦ isPositivityPreserving_iff_step_nonneg.mp hpos h hh _ hy

/-- A fixed point `yStar ∈ S` of `G : ℝ → ℝ` is **Lyapunov stable relative to `S`** if for every
`ε > 0` there exists `δ > 0` such that every `y₀ ∈ S` within `δ` of `yStar` has all forward
iterates `G^[n] y₀` remaining in `S` and within `ε` of `yStar`. -/
def DiscreteIsLyapunovStableOn (G : ℝ → ℝ) (S : Set ℝ) (yStar : ℝ) : Prop :=
  yStar ∈ S ∧ IsFixedPt G yStar ∧ ∀ ε > 0, ∃ δ > 0, ∀ y₀ ∈ S, |y₀ - yStar| < δ →
    ∀ n : ℕ, G^[n] y₀ ∈ S ∧ |G^[n] y₀ - yStar| < ε

theorem discreteIsLyapunovStableOn_def (G : ℝ → ℝ) (S : Set ℝ) (yStar : ℝ) :
    DiscreteIsLyapunovStableOn G S yStar =
      (yStar ∈ S ∧ IsFixedPt G yStar ∧ ∀ ε > 0, ∃ δ > 0, ∀ y₀ ∈ S, |y₀ - yStar| < δ →
        ∀ n : ℕ, G^[n] y₀ ∈ S ∧ |G^[n] y₀ - yStar| < ε) := rfl
@[grind =] theorem discreteIsLyapunovStableOn_iff {G : ℝ → ℝ} {S : Set ℝ} {yStar : ℝ} :
    DiscreteIsLyapunovStableOn G S yStar ↔
      yStar ∈ S ∧ IsFixedPt G yStar ∧ ∀ ε > 0, ∃ δ > 0, ∀ y₀ ∈ S, |y₀ - yStar| < δ →
        ∀ n : ℕ, G^[n] y₀ ∈ S ∧ |G^[n] y₀ - yStar| < ε := Iff.rfl
theorem DiscreteIsLyapunovStableOn.mem {G : ℝ → ℝ} {S : Set ℝ} {yStar : ℝ}
    (h : DiscreteIsLyapunovStableOn G S yStar) : yStar ∈ S := h.1
theorem DiscreteIsLyapunovStableOn.isFixedPt {G : ℝ → ℝ} {S : Set ℝ} {yStar : ℝ}
    (h : DiscreteIsLyapunovStableOn G S yStar) : IsFixedPt G yStar := h.2.1

/-- A fixed point `yStar ∈ S` of `G : ℝ → ℝ` is **locally asymptotically stable relative to `S`**
if it is Lyapunov stable relative to `S` and attracts all initial states `y₀ ∈ S` sufficiently
close to `yStar`. -/
def DiscreteIsLocallyAsymptoticallyStableOn (G : ℝ → ℝ) (S : Set ℝ) (yStar : ℝ) : Prop :=
  DiscreteIsLyapunovStableOn G S yStar ∧ ∃ δ > 0, ∀ y₀ ∈ S, |y₀ - yStar| < δ →
    Tendsto (fun n : ℕ ↦ G^[n] y₀) atTop (𝓝 yStar)

theorem discreteIsLocallyAsymptoticallyStableOn_def (G : ℝ → ℝ) (S : Set ℝ) (yStar : ℝ) :
    DiscreteIsLocallyAsymptoticallyStableOn G S yStar =
      (DiscreteIsLyapunovStableOn G S yStar ∧ ∃ δ > 0, ∀ y₀ ∈ S, |y₀ - yStar| < δ →
        Tendsto (fun n : ℕ ↦ G^[n] y₀) atTop (𝓝 yStar)) := rfl
@[grind =] theorem discreteIsLocallyAsymptoticallyStableOn_iff {G : ℝ → ℝ} {S : Set ℝ} {yStar : ℝ} :
    DiscreteIsLocallyAsymptoticallyStableOn G S yStar ↔
      DiscreteIsLyapunovStableOn G S yStar ∧ ∃ δ > 0, ∀ y₀ ∈ S, |y₀ - yStar| < δ →
        Tendsto (fun n : ℕ ↦ G^[n] y₀) atTop (𝓝 yStar) := Iff.rfl
theorem DiscreteIsLocallyAsymptoticallyStableOn.discreteIsLyapunovStableOn {G : ℝ → ℝ} {S : Set ℝ}
    {yStar : ℝ} (h : DiscreteIsLocallyAsymptoticallyStableOn G S yStar) :
    DiscreteIsLyapunovStableOn G S yStar := h.1

/-- A fixed point `yStar ∈ S` of `G : ℝ → ℝ` is **Lyapunov unstable relative to `S`** if it is not
Lyapunov stable relative to `S`. -/
def DiscreteIsLyapunovUnstableOn (G : ℝ → ℝ) (S : Set ℝ) (yStar : ℝ) : Prop :=
  yStar ∈ S ∧ IsFixedPt G yStar ∧ ¬ DiscreteIsLyapunovStableOn G S yStar

theorem discreteIsLyapunovUnstableOn_def (G : ℝ → ℝ) (S : Set ℝ) (yStar : ℝ) :
    DiscreteIsLyapunovUnstableOn G S yStar =
      (yStar ∈ S ∧ IsFixedPt G yStar ∧ ¬ DiscreteIsLyapunovStableOn G S yStar) := rfl
@[grind =] theorem discreteIsLyapunovUnstableOn_iff {G : ℝ → ℝ} {S : Set ℝ} {yStar : ℝ} :
    DiscreteIsLyapunovUnstableOn G S yStar ↔
      yStar ∈ S ∧ IsFixedPt G yStar ∧ ¬ DiscreteIsLyapunovStableOn G S yStar := Iff.rfl

/-- A fixed point `yStar : ℝ` of `G : ℝ → ℝ` is **Lyapunov unstable** on `ℝ` if it is not Lyapunov
stable. -/
def DiscreteIsLyapunovUnstable (G : ℝ → ℝ) (yStar : ℝ) : Prop :=
  IsFixedPt G yStar ∧ ¬ Dynamics.IsDiscreteLyapunovStable G yStar

theorem discreteIsLyapunovUnstable_def (G : ℝ → ℝ) (yStar : ℝ) :
    DiscreteIsLyapunovUnstable G yStar =
      (IsFixedPt G yStar ∧ ¬ Dynamics.IsDiscreteLyapunovStable G yStar) := rfl
@[grind =] theorem discreteIsLyapunovUnstable_iff {G : ℝ → ℝ} {yStar : ℝ} :
    DiscreteIsLyapunovUnstable G yStar ↔
      IsFixedPt G yStar ∧ ¬ Dynamics.IsDiscreteLyapunovStable G yStar := Iff.rfl

@[simp] theorem discreteIsLyapunovStableOn_univ_iff {G : ℝ → ℝ} {yStar : ℝ} :
    DiscreteIsLyapunovStableOn G univ yStar ↔ Dynamics.IsDiscreteLyapunovStable G yStar := by
  rw [discreteIsLyapunovStableOn_iff]
  refine ⟨fun ⟨_, _, h⟩ ↦ Dynamics.isDiscreteLyapunovStable_iff_norm.mpr fun ε hε ↦ ?_,
    fun h ↦ ⟨mem_univ _, h.isFixedPt, fun ε hε ↦ ?_⟩⟩
  · obtain ⟨δ, hδ, hstab⟩ := h ε hε
    exact ⟨δ, hδ, fun y₀ hy₀ n ↦ by
      rw [Real.norm_eq_abs] at hy₀ ⊢
      exact (hstab y₀ (mem_univ _) hy₀ n).2⟩
  · obtain ⟨δ, hδ, hstab⟩ := (Dynamics.isDiscreteLyapunovStable_iff_norm.mp h) ε hε
    exact ⟨δ, hδ, fun y₀ _ hy₀ n ↦ ⟨mem_univ _, by
      rw [← Real.norm_eq_abs] at hy₀ ⊢
      exact hstab y₀ hy₀ n⟩⟩

@[simp] theorem discreteIsLocallyAsymptoticallyStableOn_univ_iff {G : ℝ → ℝ} {yStar : ℝ} :
    DiscreteIsLocallyAsymptoticallyStableOn G univ yStar ↔
      Dynamics.IsDiscreteLocallyAsymptoticallyStable G yStar := by
  rw [discreteIsLocallyAsymptoticallyStableOn_iff,
    Dynamics.isDiscreteLocallyAsymptoticallyStable_iff_lyapunov_and_attr,
    discreteIsLyapunovStableOn_univ_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨δ, hδ, hattr⟩ ↦ ?_, fun ⟨W, hW, hattr⟩ ↦ ?_⟩
  · refine ⟨Metric.ball yStar δ, Metric.ball_mem_nhds yStar hδ, fun y₀ hy₀ ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hy₀
    exact hattr y₀ (mem_univ _) hy₀
  · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hW
    exact ⟨δ, hδ, fun y₀ _ hy₀ ↦ hattr y₀ (hball (by rwa [Metric.mem_ball, Real.dist_eq]))⟩

@[simp] theorem discreteIsLyapunovUnstableOn_univ_iff {G : ℝ → ℝ} {yStar : ℝ} :
    DiscreteIsLyapunovUnstableOn G univ yStar ↔ DiscreteIsLyapunovUnstable G yStar := by
  rw [discreteIsLyapunovUnstableOn_iff, discreteIsLyapunovUnstable_iff,
    discreteIsLyapunovStableOn_univ_iff]; simp

private lemma discreteIsLocallyAsymptoticallyStableOn_of_abs_lt_one {G : ℝ → ℝ} {S : Set ℝ}
    {yStar J : ℝ} (hmaps : MapsTo G S S) (hy : yStar ∈ S) (hfix : IsFixedPt G yStar)
    (hderiv : HasDerivWithinAt G J S yStar) (hJ : |J| < 1) :
    DiscreteIsLocallyAsymptoticallyStableOn G S yStar := by
  let c : ℝ := (1 - |J|) / 2
  let q : ℝ := (|J| + 1) / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hq_nn : 0 ≤ q := by dsimp [q]; positivity
  have hq_lt : q < 1 := by dsimp [q]; linarith
  obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.mem_nhdsWithin_iff.mp
    ((Asymptotics.isLittleO_iff.mp (hasDerivWithinAt_iff_isLittleO.mp hderiv)) hc)
  have hstep : ∀ u ∈ S, |u - yStar| < ρ → |G u - yStar| ≤ q * |u - yStar| := fun u hu hdist ↦ by
    have h0 : ‖G u - G yStar - (u - yStar) • J‖ ≤ c * ‖u - yStar‖ :=
      hρ_ball ⟨by rwa [Metric.mem_ball, Real.dist_eq], hu⟩
    have hrem : |G u - yStar - (u - yStar) * J| ≤ c * |u - yStar| := by
      simpa only [hfix.eq, smul_eq_mul, Real.norm_eq_abs] using h0
    have htri := abs_add_le (G u - yStar - (u - yStar) * J) ((u - yStar) * J)
    rw [sub_add_cancel, abs_mul] at htri
    calc |G u - yStar| ≤ c * |u - yStar| + |u - yStar| * |J| := htri.trans (by linarith)
      _ = q * |u - yStar| := by dsimp [c, q]; ring
  have hiter : ∀ {y₀ : ℝ}, y₀ ∈ S → |y₀ - yStar| < ρ → ∀ n : ℕ,
      G^[n] y₀ ∈ S ∧ |G^[n] y₀ - yStar| ≤ q ^ n * |y₀ - yStar| := fun {y₀} hy₀ h0 n ↦ by
    induction n with
    | zero => simp [hy₀]
    | succ k ih =>
      have hk_lt : |G^[k] y₀ - yStar| < ρ := ih.2.trans_lt <|
        (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hq_nn hq_lt.le)).trans_lt h0
      refine ⟨by rw [Function.iterate_succ_apply']; exact hmaps ih.1, ?_⟩
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (hstep _ ih.1 hk_lt).trans (mul_le_mul_of_nonneg_left ih.2 hq_nn)
  refine ⟨⟨hy, hfix, fun ε hε ↦ ⟨min ε ρ, lt_min hε hρ, fun y₀ hy₀ h0 n ↦ ?_⟩⟩,
    ρ, hρ, fun y₀ hy₀ h0 ↦ ?_⟩
  · obtain ⟨hmem, hbd⟩ := hiter hy₀ (h0.trans_le (min_le_right _ _)) n
    exact ⟨hmem, hbd.trans_lt ((mul_le_of_le_one_left (abs_nonneg _)
      (pow_le_one₀ hq_nn hq_lt.le)).trans_lt (h0.trans_le (min_le_left _ _)))⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).mul_const |y₀ - yStar|)
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun n ↦ by rw [Real.norm_eq_abs]; exact (hiter hy₀ h0 n).2)

/-- **1D Discrete Indirect Lyapunov Stability on `[0, ∞)`**: if `G` maps `[0, ∞)` into itself,
`yStar ∈ [0, ∞)` is a fixed point of `G`, and `G` has derivative `J` within `[0, ∞)` at `yStar`
satisfying `|J| < 1`, then `yStar` is locally asymptotically stable relative to `[0, ∞)`. -/
theorem discreteIsLocallyAsymptoticallyStableOn_Ici_of_abs_lt_one {G : ℝ → ℝ} {yStar J : ℝ}
    (hmaps : MapsTo G (Ici 0) (Ici 0)) (hy : yStar ∈ Ici 0) (hfix : IsFixedPt G yStar)
    (hderiv : HasDerivWithinAt G J (Ici 0) yStar) (hJ : |J| < 1) :
    DiscreteIsLocallyAsymptoticallyStableOn G (Ici 0) yStar :=
  discreteIsLocallyAsymptoticallyStableOn_of_abs_lt_one hmaps hy hfix hderiv hJ

/-- **1D Discrete Indirect Lyapunov Stability on `ℝ`**: if `yStar` is a fixed point of `G` with
`HasDerivAt G J yStar` and `|J| < 1`, then `yStar` is locally asymptotically stable on `ℝ`. -/
theorem discreteIsLocallyAsymptoticallyStable_of_abs_lt_one {G : ℝ → ℝ} {yStar J : ℝ}
    (hfix : IsFixedPt G yStar) (hderiv : HasDerivAt G J yStar) (hJ : |J| < 1) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable G yStar :=
  discreteIsLocallyAsymptoticallyStableOn_univ_iff.mp <|
    discreteIsLocallyAsymptoticallyStableOn_of_abs_lt_one (mapsTo_univ G _) (mem_univ yStar)
      hfix hderiv.hasDerivWithinAt hJ

private lemma exists_iterate_escape_of_one_lt_abs {G : ℝ → ℝ} {S : Set ℝ} {yStar J : ℝ}
    (hmaps : MapsTo G S S) (hray : Ici yStar ⊆ S) (hfix : IsFixedPt G yStar)
    (hderiv : HasDerivWithinAt G J S yStar) (hJ : 1 < |J|) :
    ∃ ε₀ > 0, ∀ δ > 0, ∃ y₀ ∈ S, |y₀ - yStar| < δ ∧ ∃ n : ℕ, ε₀ ≤ |G^[n] y₀ - yStar| := by
  let c : ℝ := (|J| - 1) / 2
  let q : ℝ := (|J| + 1) / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hq_gt : 1 < q := by dsimp [q]; linarith
  obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.mem_nhdsWithin_iff.mp
    ((Asymptotics.isLittleO_iff.mp (hasDerivWithinAt_iff_isLittleO.mp hderiv)) hc)
  have hexp_step : ∀ u ∈ S, |u - yStar| < ρ → q * |u - yStar| ≤ |G u - yStar| := by
    intro u hu hdist
    have h0 : ‖G u - G yStar - (u - yStar) • J‖ ≤ c * ‖u - yStar‖ :=
      hρ_ball ⟨by rwa [Metric.mem_ball, Real.dist_eq], hu⟩
    have hrem : |G u - yStar - (u - yStar) * J| ≤ c * |u - yStar| := by
      simpa only [hfix.eq, smul_eq_mul, Real.norm_eq_abs] using h0
    have htri := abs_add_le (G u - yStar) ((u - yStar) * J - (G u - yStar))
    rw [add_sub_cancel, abs_sub_comm ((u - yStar) * J) (G u - yStar), abs_mul] at htri
    have h1 : |u - yStar| * |J| ≤ |G u - yStar| + c * |u - yStar| := htri.trans (by linarith)
    simpa only [show |J| - c = q by dsimp [c, q]; ring] using
      (show (|J| - c) * |u - yStar| ≤ |G u - yStar| by linarith)
  let ε₀ : ℝ := ρ / 2
  have hε₀ : 0 < ε₀ := half_pos hρ
  refine ⟨ε₀, hε₀, fun δ hδ ↦ ?_⟩
  let s : ℝ := min (δ / 2) (ε₀ / 2)
  have hs : 0 < s := lt_min (half_pos hδ) (half_pos hε₀)
  let y₀ : ℝ := yStar + s
  have hy₀_mem : y₀ ∈ S := hray (le_add_of_nonneg_right hs.le)
  have hy₀_dist : |y₀ - yStar| < δ := by
    rw [show y₀ - yStar = s by ring, abs_of_pos hs]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  refine ⟨y₀, hy₀_mem, hy₀_dist, ?_⟩
  by_contra hstay; push Not at hstay
  have hgrow : ∀ n : ℕ, q ^ n * s ≤ |G^[n] y₀ - yStar| := fun n ↦ by
    induction n with
    | zero => simp [y₀, abs_of_pos hs]
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans
        (hexp_step _ (hmaps.iterate k hy₀_mem) ((hstay k).trans (half_lt_self hρ)))
  obtain ⟨N, hN⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hq_gt).eventually_ge_atTop (ε₀ / s)).exists
  linarith [(div_le_iff₀ hs).mp hN, hgrow N, hstay N]

/-- **1D Discrete Indirect Lyapunov Instability on `[0, ∞)`**: if `G` maps `[0, ∞)` into itself,
`yStar ∈ [0, ∞)` is a fixed point of `G`, and `G` has derivative `J` within `[0, ∞)` at `yStar`
satisfying `1 < |J|`, then `yStar` is Lyapunov unstable relative to `[0, ∞)`. -/
theorem discreteIsLyapunovUnstableOn_Ici_of_one_lt_abs {G : ℝ → ℝ} {yStar J : ℝ}
    (hmaps : MapsTo G (Ici 0) (Ici 0)) (hy : yStar ∈ Ici 0) (hfix : IsFixedPt G yStar)
    (hderiv : HasDerivWithinAt G J (Ici 0) yStar) (hJ : 1 < |J|) :
    DiscreteIsLyapunovUnstableOn G (Ici 0) yStar := by
  refine ⟨hy, hfix, fun hstab ↦ ?_⟩
  obtain ⟨ε₀, hε₀, hesc⟩ :=
    exists_iterate_escape_of_one_lt_abs hmaps (Ici_subset_Ici.mpr hy) hfix hderiv hJ
  obtain ⟨δ, hδ, hδ_stab⟩ := hstab.2.2 ε₀ hε₀
  obtain ⟨y₀, hy₀_mem, hy₀_dist, n, hge⟩ := hesc δ hδ
  linarith [(hδ_stab y₀ hy₀_mem hy₀_dist n).2]

/-- **1D Discrete Indirect Lyapunov Instability on `ℝ`**: if `yStar` is a fixed point of `G` with
`HasDerivAt G J yStar` and `1 < |J|`, then `yStar` is Lyapunov unstable on `ℝ`. -/
theorem discreteIsLyapunovUnstable_of_one_lt_abs {G : ℝ → ℝ} {yStar J : ℝ}
    (hfix : IsFixedPt G yStar) (hderiv : HasDerivAt G J yStar) (hJ : 1 < |J|) :
    DiscreteIsLyapunovUnstable G yStar := by
  refine ⟨hfix, fun hstab ↦ ?_⟩
  obtain ⟨ε₀, hε₀, hesc⟩ := exists_iterate_escape_of_one_lt_abs (mapsTo_univ G _)
    (subset_univ _) hfix hderiv.hasDerivWithinAt hJ
  obtain ⟨δ, hδ, hδ_stab⟩ := (Dynamics.isDiscreteLyapunovStable_iff_norm.mp hstab) ε₀ hε₀
  obtain ⟨y₀, _, hy₀_dist, n, hge⟩ := hesc δ hδ
  have hlt := hδ_stab y₀ (by rwa [Real.norm_eq_abs]) n
  rw [Real.norm_eq_abs] at hlt
  linarith

/-! ### 4. Elementary Stability and Hyperbolic Linearization Bridge -/

/-- A one-step scheme `step : ℝ → ℝ → ℝ` for `y' = f y` is **elementary stable relative to `S`**
if for every step size `h > 0`, the fixed points of `step h` in `S` coincide with the equilibria of
`f` in `S`, and each equilibrium in `S` has identical local asymptotic stability, Lyapunov
stability, and Lyapunov instability properties for the continuous ODE and the discrete map. -/
def IsElementaryStableOn (f : ℝ → ℝ) (step : ℝ → ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ h > 0,
    {y ∈ S | IsFixedPt (step h) y} = {y ∈ S | f y = 0} ∧
    ∀ yStar ∈ S, f yStar = 0 →
      (IsLocallyAsymptoticallyStableOn f S yStar ↔
        DiscreteIsLocallyAsymptoticallyStableOn (step h) S yStar) ∧
      (IsLyapunovStableOn f S yStar ↔ DiscreteIsLyapunovStableOn (step h) S yStar) ∧
      (IsLyapunovUnstableOn f S yStar ↔ DiscreteIsLyapunovUnstableOn (step h) S yStar)

theorem isElementaryStableOn_def (f : ℝ → ℝ) (step : ℝ → ℝ → ℝ) (S : Set ℝ) :
    IsElementaryStableOn f step S = (∀ h > 0,
      {y ∈ S | IsFixedPt (step h) y} = {y ∈ S | f y = 0} ∧
      ∀ yStar ∈ S, f yStar = 0 →
        (IsLocallyAsymptoticallyStableOn f S yStar ↔
          DiscreteIsLocallyAsymptoticallyStableOn (step h) S yStar) ∧
        (IsLyapunovStableOn f S yStar ↔ DiscreteIsLyapunovStableOn (step h) S yStar) ∧
        (IsLyapunovUnstableOn f S yStar ↔ DiscreteIsLyapunovUnstableOn (step h) S yStar)) := rfl
@[grind =] theorem isElementaryStableOn_iff {f : ℝ → ℝ} {step : ℝ → ℝ → ℝ} {S : Set ℝ} :
    IsElementaryStableOn f step S ↔ ∀ h > 0,
      {y ∈ S | IsFixedPt (step h) y} = {y ∈ S | f y = 0} ∧
      ∀ yStar ∈ S, f yStar = 0 →
        (IsLocallyAsymptoticallyStableOn f S yStar ↔
          DiscreteIsLocallyAsymptoticallyStableOn (step h) S yStar) ∧
        (IsLyapunovStableOn f S yStar ↔ DiscreteIsLyapunovStableOn (step h) S yStar) ∧
        (IsLyapunovUnstableOn f S yStar ↔ DiscreteIsLyapunovUnstableOn (step h) S yStar) := Iff.rfl

/-- A one-step scheme `step : ℝ → ℝ → ℝ` for `y' = f y` is **elementary stable** on `ℝ` if it is
elementary stable relative to `Set.univ`. -/
def IsElementaryStable (f : ℝ → ℝ) (step : ℝ → ℝ → ℝ) : Prop :=
  IsElementaryStableOn f step univ

theorem isElementaryStable_def (f : ℝ → ℝ) (step : ℝ → ℝ → ℝ) :
    IsElementaryStable f step = IsElementaryStableOn f step univ := rfl
@[grind =] theorem isElementaryStable_iff {f : ℝ → ℝ} {step : ℝ → ℝ → ℝ} :
    IsElementaryStable f step ↔ IsElementaryStableOn f step univ := Iff.rfl

private lemma elementaryStable_equiv_of_dichotomy {f G : ℝ → ℝ} {S : Set ℝ} {yStar : ℝ}
    (h : (IsLocallyAsymptoticallyStableOn f S yStar ∧
        DiscreteIsLocallyAsymptoticallyStableOn G S yStar) ∨
      (IsLyapunovUnstableOn f S yStar ∧ DiscreteIsLyapunovUnstableOn G S yStar)) :
    (IsLocallyAsymptoticallyStableOn f S yStar ↔
      DiscreteIsLocallyAsymptoticallyStableOn G S yStar) ∧
    (IsLyapunovStableOn f S yStar ↔ DiscreteIsLyapunovStableOn G S yStar) ∧
    (IsLyapunovUnstableOn f S yStar ↔ DiscreteIsLyapunovUnstableOn G S yStar) := by
  rcases h with ⟨hlas_c, hlas_d⟩ | ⟨hun_c, hun_d⟩
  · exact ⟨⟨fun _ ↦ hlas_d, fun _ ↦ hlas_c⟩, ⟨fun _ ↦ hlas_d.1, fun _ ↦ hlas_c.1⟩,
      ⟨fun hu ↦ False.elim (hu.2.2 hlas_c.1), fun hu ↦ False.elim (hu.2.2 hlas_d.1)⟩⟩
  · exact ⟨⟨fun hc ↦ False.elim (hun_c.2.2 hc.1), fun hd ↦ False.elim (hun_d.2.2 hd.1)⟩,
      ⟨fun hc ↦ False.elim (hun_c.2.2 hc), fun hd ↦ False.elim (hun_d.2.2 hd)⟩,
      ⟨fun _ ↦ hun_d, fun _ ↦ hun_c⟩⟩

/-- **Hyperbolic Elementary Stability Criterion on `[0, ∞)`**: if `f` is `C¹` on `[0, ∞)` with
`0 ≤ f 0` and all equilibria in `[0, ∞)` hyperbolic (`derivWithin f (Set.Ici 0) yStar ≠ 0`), and
`step` is positivity-preserving, shares the exact equilibrium set of `f` on `[0, ∞)` for every
`h > 0`, and has discrete multiplier `J` satisfying `|J| < 1` at stable equilibria
(`derivWithin f (Set.Ici 0) yStar < 0`) and `1 < |J|` at unstable equilibria
(`0 < derivWithin f (Set.Ici 0) yStar`), then `step` is elementary stable relative to `[0, ∞)`. -/
theorem isElementaryStableOn_Ici_of_hyperbolic {f : ℝ → ℝ} {step : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ici 0)) (hf0 : 0 ≤ f 0) (hpos : IsPositivityPreserving step)
    (hhyp : ∀ yStar ∈ Ici 0, f yStar = 0 → derivWithin f (Ici 0) yStar ≠ 0)
    (hfix : ∀ h > 0, {y ∈ Ici 0 | IsFixedPt (step h) y} = {y ∈ Ici 0 | f y = 0})
    (hjac : ∀ h > 0, ∀ yStar ∈ Ici 0, f yStar = 0 →
      ∃ J : ℝ, HasDerivWithinAt (step h) J (Ici 0) yStar ∧
        (derivWithin f (Ici 0) yStar < 0 → |J| < 1) ∧
        (0 < derivWithin f (Ici 0) yStar → 1 < |J|)) :
    IsElementaryStableOn f step (Ici 0) := fun h hh ↦ by
  refine ⟨hfix h hh, fun yStar hyStar heq ↦ elementaryStable_equiv_of_dichotomy ?_⟩
  have hfp : IsFixedPt (step h) yStar := by
    have hmem : yStar ∈ {y ∈ Ici 0 | f y = 0} := ⟨hyStar, heq⟩
    rw [← hfix h hh] at hmem; exact hmem.2
  obtain ⟨J, hdJ, hlt1, hgt1⟩ := hjac h hh yStar hyStar heq
  rcases lt_or_gt_of_ne (hhyp yStar hyStar heq) with hd_neg | hd_pos
  · exact Or.inl ⟨isLocallyAsymptoticallyStableOn_Ici_of_derivWithin_neg hf hf0 hyStar heq hd_neg,
      discreteIsLocallyAsymptoticallyStableOn_Ici_of_abs_lt_one (hpos.mapsTo_Ici hh) hyStar hfp hdJ
        (hlt1 hd_neg)⟩
  · exact Or.inr ⟨isLyapunovUnstableOn_Ici_of_derivWithin_pos hf hf0 hyStar heq hd_pos,
      discreteIsLyapunovUnstableOn_Ici_of_one_lt_abs (hpos.mapsTo_Ici hh) hyStar hfp hdJ
        (hgt1 hd_pos)⟩

/-- **Hyperbolic Elementary Stability Criterion on `ℝ`**: if `f : ℝ → ℝ` is `C¹` with all
equilibria hyperbolic (`deriv f yStar ≠ 0`), and for every `h > 0`, `step h` has the exact fixed
point set `{y | f y = 0}` with multiplier `|J| < 1` when `deriv f yStar < 0` and `1 < |J|` when
`0 < deriv f yStar`, then `step` is elementary stable on `ℝ`. -/
theorem isElementaryStable_of_hyperbolic {f : ℝ → ℝ} {step : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hhyp : ∀ yStar : ℝ, f yStar = 0 → deriv f yStar ≠ 0)
    (hfix : ∀ h > 0, {y : ℝ | IsFixedPt (step h) y} = {y : ℝ | f y = 0})
    (hjac : ∀ h > 0, ∀ yStar : ℝ, f yStar = 0 →
      ∃ J : ℝ, HasDerivAt (step h) J yStar ∧
        (deriv f yStar < 0 → |J| < 1) ∧ (0 < deriv f yStar → 1 < |J|)) :
    IsElementaryStable f step := fun h hh ↦ by
  refine ⟨by simpa using hfix h hh, fun yStar _ heq ↦ elementaryStable_equiv_of_dichotomy ?_⟩
  have hfp : IsFixedPt (step h) yStar := by
    have hmem : yStar ∈ {y : ℝ | f y = 0} := heq
    rw [← hfix h hh] at hmem; exact hmem
  obtain ⟨J, hdJ, hlt1, hgt1⟩ := hjac h hh yStar heq
  rcases lt_or_gt_of_ne (hhyp yStar heq) with hd_neg | hd_pos
  · exact Or.inl ⟨isLocallyAsymptoticallyStableOn_univ_of_deriv_neg hf heq hd_neg,
      discreteIsLocallyAsymptoticallyStableOn_univ_iff.mpr
        (discreteIsLocallyAsymptoticallyStable_of_abs_lt_one hfp hdJ (hlt1 hd_neg))⟩
  · exact Or.inr ⟨isLyapunovUnstableOn_univ_iff.mpr (isLyapunovUnstable_of_deriv_pos hf heq hd_pos),
      discreteIsLyapunovUnstableOn_univ_iff.mpr
        (discreteIsLyapunovUnstable_of_one_lt_abs hfp hdJ (hgt1 hd_pos))⟩

/-! ### 5. Nonstandard Finite Difference Denominators, Schemes, and Contrast Witnesses -/

/-- A function `φ : ℝ → ℝ → ℝ` is a **nonstandard denominator function** on `[0, ∞)` if
`0 ≤ φ h y` for all `h > 0` and `y ≥ 0`, and `φ h y - h = O(h ^ 2)` as `h → 0⁺` for each fixed
`y ≥ 0`. -/
def IsNonstandardDenominator (φ : ℝ → ℝ → ℝ) : Prop :=
  (∀ h > 0, ∀ y ≥ 0, 0 ≤ φ h y) ∧
    ∀ y ≥ 0, Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (fun h ↦ φ h y - h) (fun h ↦ h ^ 2)

theorem isNonstandardDenominator_def (φ : ℝ → ℝ → ℝ) :
    IsNonstandardDenominator φ = ((∀ h > 0, ∀ y ≥ 0, 0 ≤ φ h y) ∧
      ∀ y ≥ 0, Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (fun h ↦ φ h y - h) (fun h ↦ h ^ 2)) := rfl
@[grind =] theorem isNonstandardDenominator_iff {φ : ℝ → ℝ → ℝ} :
    IsNonstandardDenominator φ ↔ (∀ h > 0, ∀ y ≥ 0, 0 ≤ φ h y) ∧
      ∀ y ≥ 0, Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (fun h ↦ φ h y - h) (fun h ↦ h ^ 2) := Iff.rfl
theorem IsNonstandardDenominator.nonneg {φ : ℝ → ℝ → ℝ} (hφ : IsNonstandardDenominator φ)
    {h y : ℝ} (hh : 0 < h) (hy : 0 ≤ y) : 0 ≤ φ h y := hφ.1 h hh y hy
theorem IsNonstandardDenominator.isBigO {φ : ℝ → ℝ → ℝ} (hφ : IsNonstandardDenominator φ)
    {y : ℝ} (hy : 0 ≤ y) :
    Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (fun h ↦ φ h y - h) (fun h ↦ h ^ 2) := hφ.2 y hy

/-- A one-step finite difference discretization `(y_{n+1} - y_n) / φ h y_n = g y_n y_{n+1} h` for
`y' = f y` on `[0, ∞)` is a **nonstandard finite difference scheme** if `φ` is a nonstandard
denominator function, `g` is consistent with `f` along the diagonal at `h = 0` (`g y y 0 = f y` for
`y ≥ 0`), and either `φ` is nontrivial (`φ h y ≠ h`) or `g` is genuinely non-local / step-dependent
(`g y₀ y₁ h ≠ f y₀`) at some positive step size on `[0, ∞)`. -/
def IsNonstandardScheme (f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ → ℝ) : Prop :=
  IsNonstandardDenominator φ ∧ (∀ y ≥ 0, g y y 0 = f y) ∧
    ((∃ h > 0, ∃ y ≥ 0, φ h y ≠ h) ∨ (∃ h > 0, ∃ y₀ ≥ 0, ∃ y₁ ≥ 0, g y₀ y₁ h ≠ f y₀))

theorem isNonstandardScheme_def (f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ → ℝ) :
    IsNonstandardScheme f φ g = (IsNonstandardDenominator φ ∧ (∀ y ≥ 0, g y y 0 = f y) ∧
      ((∃ h > 0, ∃ y ≥ 0, φ h y ≠ h) ∨ (∃ h > 0, ∃ y₀ ≥ 0, ∃ y₁ ≥ 0, g y₀ y₁ h ≠ f y₀))) := rfl
@[grind =] theorem isNonstandardScheme_iff {f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {g : ℝ → ℝ → ℝ → ℝ} :
    IsNonstandardScheme f φ g ↔ IsNonstandardDenominator φ ∧ (∀ y ≥ 0, g y y 0 = f y) ∧
      ((∃ h > 0, ∃ y ≥ 0, φ h y ≠ h) ∨ (∃ h > 0, ∃ y₀ ≥ 0, ∃ y₁ ≥ 0, g y₀ y₁ h ≠ f y₀)) :=
  Iff.rfl

/-- The standard step-size denominator `eulerDenominator h y = h`. -/
def eulerDenominator (h _y : ℝ) : ℝ := h

theorem eulerDenominator_def (h y : ℝ) : eulerDenominator h y = h := rfl
@[simp, grind =] theorem eulerDenominator_apply (h y : ℝ) : eulerDenominator h y = h := rfl

/-- The standard denominator `φ(h, y) = h` satisfies `IsNonstandardDenominator`. -/
theorem isNonstandardDenominator_eulerDenominator : IsNonstandardDenominator eulerDenominator :=
  ⟨fun _ hh _ _ ↦ hh.le, fun _ _ ↦ by simpa using Asymptotics.isBigO_zero (fun h : ℝ ↦ h ^ 2) _⟩

/-- Standard explicit Euler (`φ(h, y) = h`, `g(y₀, y₁, h) = f(y₀)`) is not a nonstandard finite
difference scheme for any vector field `f`. -/
theorem not_isNonstandardScheme_explicitEuler (f : ℝ → ℝ) :
    ¬ IsNonstandardScheme f eulerDenominator (fun y₀ _y₁ _h ↦ f y₀) := by
  rintro ⟨_, _, ⟨_, _, _, _, hne⟩ | ⟨_, _, _, _, _, _, hne⟩⟩ <;> exact hne rfl

/-- Right-hand side `f(y) = -y` of the linear decay equation `y' = -y`. -/
def linearDecayRHS (y : ℝ) : ℝ := -y

theorem linearDecayRHS_def (y : ℝ) : linearDecayRHS y = -y := rfl
@[simp, grind =] theorem linearDecayRHS_apply (y : ℝ) : linearDecayRHS y = -y := rfl

/-- Standard explicit Euler `y_{n+1} = y_n - h y_n` for `y' = -y` fails to be positivity-preserving
(taking `h = 2`, `y₀ = 1`, `n = 1` gives `y₁ = -1 < 0`). -/
theorem not_isPositivityPreserving_explicitEuler_linearDecay :
    ¬ IsPositivityPreserving (fun h y ↦ y + h * linearDecayRHS y) := by
  intro hpos
  have h1 := hpos 2 zero_lt_two 1 zero_le_one 1
  simp only [Function.iterate_one, linearDecayRHS_apply] at h1; norm_num at h1

/-- Non-local right-hand side approximation `g(y₀, y₁, h) = -y₁` for Mickens' implicit linear
decay discretization `(y_{n+1} - y_n) / h = -y_{n+1}`. -/
def mickensDecayApprox (_y₀ y₁ _h : ℝ) : ℝ := -y₁

theorem mickensDecayApprox_def (y₀ y₁ h : ℝ) : mickensDecayApprox y₀ y₁ h = -y₁ := rfl
@[simp, grind =] theorem mickensDecayApprox_apply (y₀ y₁ h : ℝ) :
    mickensDecayApprox y₀ y₁ h = -y₁ := rfl

/-- Explicit step map `y_{n+1} = y_n / (1 + h)` solving Mickens' linear decay scheme
`(y_{n+1} - y_n) / h = -y_{n+1}`. -/
noncomputable def mickensDecayStep (h y : ℝ) : ℝ := y / (1 + h)

theorem mickensDecayStep_def (h y : ℝ) : mickensDecayStep h y = y / (1 + h) := rfl
@[simp, grind =] theorem mickensDecayStep_apply (h y : ℝ) : mickensDecayStep h y = y / (1 + h) :=
  rfl

/-- For every `h > 0`, `mickensDecayStep h y` satisfies the implicit difference relation
`(y_{n+1} - y_n) / h = -y_{n+1}`. -/
theorem mickensDecayStep_sub_div_eq {h : ℝ} (hh : 0 < h) (y : ℝ) :
    (mickensDecayStep h y - y) / eulerDenominator h y =
      mickensDecayApprox y (mickensDecayStep h y) h := by
  have hden : 1 + h ≠ 0 := by linarith
  simp only [mickensDecayStep_apply, eulerDenominator_apply, mickensDecayApprox_apply]
  field_simp [hh.ne', hden]; ring

/-- Mickens' implicit linear decay discretization `(y_{n+1} - y_n) / h = -y_{n+1}` is a genuine
nonstandard finite difference scheme via its non-local right-hand side `-y_{n+1}`. -/
theorem isNonstandardScheme_mickensDecay :
    IsNonstandardScheme linearDecayRHS eulerDenominator mickensDecayApprox :=
  ⟨isNonstandardDenominator_eulerDenominator, fun _ _ ↦ rfl,
    Or.inr ⟨1, zero_lt_one, 0, le_rfl, 1, zero_le_one, by norm_num⟩⟩

/-- Mickens' linear decay scheme `y_{n+1} = y_n / (1 + h)` is unconditionally
positivity-preserving. -/
theorem isPositivityPreserving_mickensDecayStep : IsPositivityPreserving mickensDecayStep :=
  isPositivityPreserving_iff_step_nonneg.mpr fun _ hh _ hy ↦ div_nonneg hy (by linarith)

/-- Mickens' linear decay scheme `y_{n+1} = y_n / (1 + h)` is unconditionally elementary stable
relative to `[0, ∞)` for `y' = -y`. -/
theorem isElementaryStableOn_mickensDecayStep :
    IsElementaryStableOn linearDecayRHS mickensDecayStep (Ici 0) := by
  have hderiv_f : ∀ y ∈ Ici (0 : ℝ), derivWithin linearDecayRHS (Ici 0) y = -1 := fun y hy ↦
    ((hasDerivAt_id y).neg.hasDerivWithinAt).derivWithin (uniqueDiffOn_Ici 0 y hy)
  refine isElementaryStableOn_Ici_of_hyperbolic (contDiff_id.neg.contDiffOn) (by simp)
    isPositivityPreserving_mickensDecayStep (fun y hy _ ↦ by rw [hderiv_f y hy]; norm_num)
    (fun h hh ↦ ?_) (fun h hh yStar hyStar _ ↦ ?_)
  · ext y
    simp only [mem_sep_iff, IsFixedPt, mickensDecayStep_apply, linearDecayRHS_apply, neg_eq_zero]
    refine ⟨fun ⟨hy, hfp⟩ ↦ ⟨hy, ?_⟩, fun ⟨hy, hy0⟩ ↦ ⟨hy, by simp [hy0]⟩⟩
    have heq : y = y * (1 + h) := (div_eq_iff (by linarith : 1 + h ≠ 0)).mp hfp
    nlinarith
  · exact ⟨1 / (1 + h), ((hasDerivAt_id' yStar).div_const (1 + h)).hasDerivWithinAt,
      fun _ ↦ by rw [abs_of_pos (by positivity), div_lt_one (by positivity)]; linarith,
      fun hpos ↦ by rw [hderiv_f yStar hyStar] at hpos; linarith⟩

end Papers.arxiv_2105_15196
