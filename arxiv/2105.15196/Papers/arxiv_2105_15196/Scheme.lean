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

public import Papers.arxiv_2105_15196.Decomposition
public import Papers.arxiv_2105_15196.Preliminaries

import Mathlib.Analysis.Calculus.Taylor

/-!
# Construction and Analysis of the Second-Order NSFD Scheme

Formalization of Subsection 3.2 ("Main results", up to Theorem 2 / `\label{Maintheorem}`) of Manh
Tuan Hoang, *A novel second-order nonstandard finite difference method for solving one-dimensional
autonomous dynamical systems* (`TuanHM_ver2.tex`,
`arXiv:2105.15196v3`). Proposition 1's exponential nonstandard denominator, unconditional scheme
existence, and source discrepancy witnesses for `(H1)` and `(H2)` are formalized in
`Papers.«arxiv-2105.15196».ExpDenominator`.

## Main declarations

* **Truncation accuracy and solution regularity**:
  `Papers.«arxiv-2105.15196».IsOrderAccurateOn`,
  `Papers.«arxiv-2105.15196».IsOrderAccurateOn.of_le`,
  `Papers.«arxiv-2105.15196».IsOrderAccurateOn.mono`,
  `Papers.«arxiv-2105.15196».exists_localForwardODESol_Ici_zero`,
  `Papers.«arxiv-2105.15196».taylor_two_localForwardODESol_Ici_zero`.
* **NSFD discretization**:
  `Papers.«arxiv-2105.15196».nsfdRHSApprox`, `Papers.«arxiv-2105.15196».nsfdStep`,
  `Papers.«arxiv-2105.15196».one_le_nsfdStep_denom`,
  `Papers.«arxiv-2105.15196».nsfdRHSApprox_eq_iff_nsfdStep`,
  `Papers.«arxiv-2105.15196».nsfdStep_eq_add_div`.
* **Core dynamical and accuracy theorems**:
  `Papers.«arxiv-2105.15196».isPositivityPreserving_nsfdStep`,
  `Papers.«arxiv-2105.15196».nsfdStep_iterate_nonneg`,
  `Papers.«arxiv-2105.15196».hasDerivWithinAt_nsfdStep_of_eq_zero`,
  `Papers.«arxiv-2105.15196».isElementaryStableOn_nsfdStep`,
  `Papers.«arxiv-2105.15196».isElementaryStableOn_nsfdStep_of_lt_div`,
  `Papers.«arxiv-2105.15196».isOrderAccurateOn_one_nsfdStep`,
  `Papers.«arxiv-2105.15196».isOrderAccurateOn_two_nsfdStep`,
  `Papers.«arxiv-2105.15196».eq_zero_of_mul_sq_isBigO_cube`,
  `Papers.«arxiv-2105.15196».iteratedDerivWithin_two_eq_of_isOrderAccurateOn_two`,
  `Papers.«arxiv-2105.15196».nsfdStep_pos_elementaryStable_secondOrder`.

## Source correspondence

* `TuanHM_ver2.tex`, Section 3 (`\label{sec3}`), Subsection 3.2
  (lines 287–443):
  - Standing assumptions `(A1)`, `(A2)` and multiplicative-negative form `\eqref{eq:2}`.
  - Implicit NSFD scheme `\eqref{eq:3}`, denominator asymptotic `\eqref{eq:4}`, weight constraints
    `\eqref{eq:5}`, explicit form `\eqref{eq:6}`, residual form `\eqref{eq:7}`:
    `Papers.«arxiv-2105.15196».nsfdRHSApprox`, `Papers.«arxiv-2105.15196».nsfdStep`,
    `Papers.«arxiv-2105.15196».nsfdRHSApprox_eq_iff_nsfdStep`,
    `Papers.«arxiv-2105.15196».nsfdStep_eq_add_div`.
  - Lemma 3 (`\label{Maintheorem1}`, Positivity):
    `Papers.«arxiv-2105.15196».isPositivityPreserving_nsfdStep`,
    `Papers.«arxiv-2105.15196».nsfdStep_iterate_nonneg`.
  - Lemma 4 (`\label{Maintheorem2}`, Elementary stability, `\eqref{eq:8}`, `\eqref{eq:9}`):
    `Papers.«arxiv-2105.15196».hasDerivWithinAt_nsfdStep_of_eq_zero`,
    `Papers.«arxiv-2105.15196».isElementaryStableOn_nsfdStep`,
    `Papers.«arxiv-2105.15196».isElementaryStableOn_nsfdStep_of_lt_div`.
  - Lemma 5 (`\label{Maintheorem3}`, Second-order accuracy, `\eqref{eq:10}`–`\eqref{eq:12}`):
    `Papers.«arxiv-2105.15196».IsOrderAccurateOn`,
    `Papers.«arxiv-2105.15196».taylor_two_localForwardODESol_Ici_zero`,
    `Papers.«arxiv-2105.15196».isOrderAccurateOn_one_nsfdStep`,
    `Papers.«arxiv-2105.15196».isOrderAccurateOn_two_nsfdStep`,
    `Papers.«arxiv-2105.15196».eq_zero_of_mul_sq_isBigO_cube`,
    `Papers.«arxiv-2105.15196».iteratedDerivWithin_two_eq_of_isOrderAccurateOn_two`.
  - Theorem 2 (`\label{Maintheorem}`, `\eqref{eq:16}`):
    `Papers.«arxiv-2105.15196».nsfdStep_pos_elementaryStable_secondOrder`.

## Source discrepancies

* In `arXiv:2105.15196v3` (`TuanHM_ver2.tex`, lines 304–308, 340, and 435, Eq. `\eqref{eq:4}` and
  condition `(H1)` in Theorem `\ref{Maintheorem}`), the text requires only `\varphi(h, y) \ge 0`
  and omits regularity of `y \mapsto \varphi(h, y)`. Strict positivity `\varphi(h, y) > 0` for
  `h > 0, y \ge 0` (together with continuity of `y \mapsto \varphi(h, y)` for differentiability of
  the step map) is necessary for elementary stability (witnessed by
  `Papers.«arxiv-2105.15196».not_isElementaryStableOn_cubicVanishDenom` in
  `Papers.«arxiv-2105.15196».ExpDenominator`).
* In `arXiv:2105.15196v3` (`TuanHM_ver2.tex`, lines 413 and 419, proof of Lemma 5
  (`\label{Maintheorem3}`) and Eq. `\eqref{eq:12}`), the displayed formula for
  `\frac{\partial^2 G}{\partial h^2}(0, y)` omits the factor `f(y)` multiplying
  `\frac{\partial^2 \varphi}{\partial h^2}(0, y) + 2\beta f^-(y)`. The statement of Lemma 5
  (`\label{Maintheorem3}`) holds as stated.
* In `arXiv:2105.15196v3` (`TuanHM_ver2.tex`, lines 359, 384–386, and 437, Lemma 4
  (`\label{Maintheorem2}`), Eq. `\eqref{eq:9}`, and condition `(H2)` in
  Theorem `\ref{Maintheorem}`),
  the paper divides by `2\beta f^-(y^*) - f'(y^*)` and assumes `\lambda(y^*) > 0` for all
  `y^* \in \Omega^s`. Because `2\beta f^-(y^*) - f'(y^*)` can be negative or zero, the
  cleared-denominator inequality `\varphi(h, y^*)(2\beta f^-(y^*) - f'(y^*)) < 2` is the exact
  condition for `J(y^*) > -1` (witnessed by
  `Papers.«arxiv-2105.15196».logisticNegativeRate_counterexample` in
  `Papers.«arxiv-2105.15196».ExpDenominator`).
-/

@[expose] public section

namespace Papers.arxiv_2105_15196

open Filter Set Topology
open scoped ContDiff

/-! ### 1. Truncation Order on Genuine ODE Trajectories and `C³` Taylor Expansion -/

/-- A one-step numerical scheme `step : ℝ → ℝ → ℝ` for `y' = f y` is **accurate of order `p` on
`S`** if for every horizon `T > 0`, every local forward ODE solution `y` of `y' = f y` in `S` on
`[0, T]`, and every `t ∈ [0, T)`, the local truncation error `y (t + h) - step h (y t)` is
`O(h ^ (p + 1))` as `h → 0⁺`. -/
def IsOrderAccurateOn (p : ℕ) (f : ℝ → ℝ) (step : ℝ → ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ T > 0, ∀ y : ℝ → ℝ, ODE.IsLocalForwardODESol f S (y 0) T y → ∀ t ∈ Ico 0 T,
    Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (fun h ↦ y (t + h) - step h (y t)) (fun h ↦ h ^ (p + 1))

theorem isOrderAccurateOn_def (p : ℕ) (f : ℝ → ℝ) (step : ℝ → ℝ → ℝ) (S : Set ℝ) :
    IsOrderAccurateOn p f step S =
      (∀ T > 0, ∀ y : ℝ → ℝ, ODE.IsLocalForwardODESol f S (y 0) T y → ∀ t ∈ Ico 0 T,
        Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
          (fun h ↦ y (t + h) - step h (y t)) (fun h ↦ h ^ (p + 1))) := rfl

@[grind =]
theorem isOrderAccurateOn_iff {p : ℕ} {f : ℝ → ℝ} {step : ℝ → ℝ → ℝ} {S : Set ℝ} :
    IsOrderAccurateOn p f step S ↔
      ∀ T > 0, ∀ y : ℝ → ℝ, ODE.IsLocalForwardODESol f S (y 0) T y → ∀ t ∈ Ico 0 T,
        Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
          (fun h ↦ y (t + h) - step h (y t)) (fun h ↦ h ^ (p + 1)) := Iff.rfl

/-- Lowering accuracy order preserves `IsOrderAccurateOn`. -/
theorem IsOrderAccurateOn.of_le {p q : ℕ} (hpq : p ≤ q) {f : ℝ → ℝ} {step : ℝ → ℝ → ℝ}
    {S : Set ℝ} (hq : IsOrderAccurateOn q f step S) : IsOrderAccurateOn p f step S := by
  intro T hT y hy t ht
  have hpow : Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (fun h : ℝ ↦ h ^ (q + 1))
      (fun h : ℝ ↦ h ^ (p + 1)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one)] with h hh
    simp only [Real.norm_eq_abs, abs_pow, abs_of_pos hh.1, one_mul]
    exact pow_le_pow_of_le_one hh.1.le hh.2.le (by omega)
  exact (hq T hT y hy t ht).trans hpow

/-- Restricting the state domain preserves `IsOrderAccurateOn`. -/
theorem IsOrderAccurateOn.mono {p : ℕ} {f : ℝ → ℝ} {step : ℝ → ℝ → ℝ} {S T : Set ℝ}
    (hsub : S ⊆ T) (hT : IsOrderAccurateOn p f step T) : IsOrderAccurateOn p f step S :=
  fun U hU y hy t ht ↦ hT U hU y (hy.mono_domain hsub) t ht

private noncomputable def extendC1PosHalfLine (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  if 0 ≤ y then f y else f 0 + derivWithin f (Ici 0) 0 * y

private lemma extendC1PosHalfLine_of_nonneg (f : ℝ → ℝ) {y : ℝ} (hy : 0 ≤ y) :
    extendC1PosHalfLine f y = f y := ite_eq_left hy

private lemma hasDerivAt_extendC1PosHalfLine {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ici 0))
    (y : ℝ) :
    HasDerivAt (extendC1PosHalfLine f)
      (if 0 ≤ y then derivWithin f (Ici 0) y else derivWithin f (Ici 0) 0) y := by
  let d₀ := derivWithin f (Ici 0) 0
  have hdiff : DifferentiableOn ℝ f (Ici 0) := hf.differentiableOn one_ne_zero
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [ite_eq_right (not_le.mpr hy)]
    have heq : extendC1PosHalfLine f =ᶠ[𝓝 y] fun w ↦ f 0 + d₀ * w := by
      filter_upwards [Iio_mem_nhds hy] with w (hw : w < 0) using ite_eq_right (not_le.mpr hw)
    exact ((((hasDerivAt_id y).const_mul d₀).const_add (f 0)).congr_deriv
      (by simp [d₀])).congr_of_eventuallyEq heq
  · rw [ite_eq_left le_rfl, ← hasDerivWithinAt_univ, ← Ici_union_Iic (a := (0 : ℝ))]
    have hd_right : HasDerivWithinAt (extendC1PosHalfLine f) d₀ (Ici 0) 0 :=
      (hdiff 0 (le_rfl : (0 : ℝ) ∈ Ici 0)).hasDerivWithinAt.congr
        (fun _ hw ↦ ite_eq_left hw) (ite_eq_left le_rfl)
    have hd_left : HasDerivWithinAt (extendC1PosHalfLine f) d₀ (Iic 0) 0 := by
      have haff : HasDerivWithinAt (fun w : ℝ ↦ f 0 + d₀ * w) d₀ (Iic 0) 0 :=
        (((hasDerivAt_id (0 : ℝ)).const_mul d₀).const_add (f 0)).congr_deriv
          (by simp) |>.hasDerivWithinAt
      refine haff.congr (fun w (hw : w ≤ 0) ↦ ?_) (by simp [extendC1PosHalfLine])
      exact hw.eq_or_lt.elim (fun h ↦ by simp [h, extendC1PosHalfLine])
        (fun hlt ↦ ite_eq_right (not_le.mpr hlt))
    exact hd_right.union hd_left
  · rw [ite_eq_left hy.le]
    have hd_in : HasDerivAt f (derivWithin f (Ici 0) y) y :=
      (hdiff y hy.le).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hy)
    have heq : extendC1PosHalfLine f =ᶠ[𝓝 y] f := by
      filter_upwards [Ioi_mem_nhds hy] with w (hw : 0 < w) using ite_eq_left hw.le
    exact hd_in.congr_of_eventuallyEq heq

private lemma contDiff_extendC1PosHalfLine {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ici 0)) :
    ContDiff ℝ 1 (extendC1PosHalfLine f) := by
  let F' : ℝ → ℝ := fun y ↦ if 0 ≤ y then derivWithin f (Ici 0) y else derivWithin f (Ici 0) 0
  have hhd := hasDerivAt_extendC1PosHalfLine hf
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
    by simpa only [show deriv (extendC1PosHalfLine f) = F' from funext fun y ↦ (hhd y).deriv]⟩

/-- For any `C¹` vector field `f` on `[0, ∞)` with `0 ≤ f 0`, every initial point `y₀ ∈ [0, ∞)`
admits a positive horizon `δ > 0` and a local forward ODE solution on `[0, δ]` staying in
`[0, ∞)`. -/
theorem exists_localForwardODESol_Ici_zero {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ici 0))
    (hf0 : 0 ≤ f 0) {y₀ : ℝ} (hy₀ : y₀ ∈ Ici 0) :
    ∃ δ > (0 : ℝ), ∃ y : ℝ → ℝ, ODE.IsLocalForwardODESol f (Ici 0) y₀ δ y := by
  let F : ℝ → ℝ := extendC1PosHalfLine f
  have hF_cd : ContDiff ℝ 1 F := contDiff_extendC1PosHalfLine hf
  have hF_lip : LocallyLipschitzOn univ F := fun z _ ↦
    let ⟨K, U, hU, hK⟩ := (hF_cd.contDiffAt (x := z)).exists_lipschitzOnWith
    ⟨K, U, mem_nhdsWithin_of_mem_nhds hU, hK⟩
  obtain ⟨δ, hδ, y, hy⟩ := ODE.exists_localForwardODESol isOpen_univ hF_lip (mem_univ y₀)
  have hinv := (isLocallyPositivelyInvariant_Ici_zero_iff hF_cd).mpr
    (by change 0 ≤ extendC1PosHalfLine f 0; rwa [extendC1PosHalfLine_of_nonneg f le_rfl])
  have hmem : ∀ t ∈ Icc 0 δ, y t ∈ Ici 0 :=
    hinv δ hδ.le y (by rwa [hy.apply_zero]) (by rwa [hy.apply_zero])
  refine ⟨δ, hδ, y, hy.nonneg, hy.apply_zero, hmem, fun t ht ↦ ?_⟩
  rw [← extendC1PosHalfLine_of_nonneg f (hmem t ht)]
  exact hy.hasDerivWithinAt ht

private lemma localForwardODESol_c2_Icc {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ici 0))
    {T : ℝ} (hT : 0 < T) {y : ℝ → ℝ} (hy : ODE.IsLocalForwardODESol f (Ici 0) (y 0) T y) :
    ContDiffOn ℝ 2 y (Icc 0 T) := by
  have huT : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have hy_deriv : ∀ s ∈ Icc 0 T, derivWithin y (Icc 0 T) s = f (y s) := fun s hs ↦
    (hy.hasDerivWithinAt hs).derivWithin (huT s hs)
  have hy_diff : DifferentiableOn ℝ y (Icc 0 T) := fun s hs ↦
    (hy.hasDerivWithinAt hs).differentiableWithinAt
  have hy_c1 : ContDiffOn ℝ 1 y (Icc 0 T) := by
    rw [contDiffOn_one_iff_derivWithin huT]
    exact ⟨hy_diff, (hf.continuousOn.comp hy.continuousOn fun s hs ↦ hy.mem_domain hs).congr
      fun s hs ↦ hy_deriv s hs⟩
  have hfy_c1 : ContDiffOn ℝ 1 (fun s ↦ f (y s)) (Icc 0 T) :=
    hf.comp hy_c1 fun s hs ↦ hy.mem_domain hs
  rw [show (2 : ℕ∞ω) = ((1 : ℕ∞ω) + 1) by norm_num, contDiffOn_succ_iff_derivWithin huT]
  exact ⟨hy_diff, fun h ↦ by simp at h, hfy_c1.congr fun s hs ↦ hy_deriv s hs⟩

private lemma tendsto_add_nhdsGT_Icc {t T : ℝ} (ht : t ∈ Ico 0 T) :
    Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] (0 : ℝ)) (𝓝[Icc 0 T] t) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have ht0 : Tendsto (fun h : ℝ ↦ t + h) (𝓝 (0 : ℝ)) (𝓝 (t + 0)) :=
      (continuous_const.add continuous_id).tendsto 0
    rw [add_zero] at ht0
    exact ht0.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht.2)] with h hh
    exact ⟨by linarith [ht.1, hh.1], by linarith [hh.2]⟩

/-- Along any local forward ODE solution `y` of `y' = f y` in `[0, ∞)` on `[0, T]` (`T > 0`) with
`ContDiffOn ℝ 2 f (Ici 0)`, `y` admits a second-order Taylor expansion at every `t ∈ [0, T)` as
`h → 0⁺`: `y (t + h) - (y t + h * f (y t) + h ^ 2 / 2 * (derivWithin f (Ici 0) (y t) * f (y t)))`
is `O(h ^ 3)`. -/
theorem taylor_two_localForwardODESol_Ici_zero {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ici 0))
    {T : ℝ} (hT : 0 < T) {y : ℝ → ℝ} (hy : ODE.IsLocalForwardODESol f (Ici 0) (y 0) T y)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
      (fun h ↦ y (t + h) - (y t + h * f (y t) +
        h ^ 2 / 2 * (derivWithin f (Ici 0) (y t) * f (y t))))
      (fun h ↦ h ^ 3) := by
  have huT : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have hy_deriv : ∀ s ∈ Icc 0 T, derivWithin y (Icc 0 T) s = f (y s) := fun s hs ↦
    (hy.hasDerivWithinAt hs).derivWithin (huT s hs)
  have hy_diff : DifferentiableOn ℝ y (Icc 0 T) := fun s hs ↦
    (hy.hasDerivWithinAt hs).differentiableWithinAt
  have hy_c2 := localForwardODESol_c2_Icc (hf.of_le one_le_two) hT hy
  have hfy_c2 : ContDiffOn ℝ 2 (fun s ↦ f (y s)) (Icc 0 T) :=
    hf.comp hy_c2 fun s hs ↦ hy.mem_domain hs
  have hy_c3 : ContDiffOn ℝ 3 y (Icc 0 T) := by
    rw [show (3 : ℕ∞ω) = ((2 : ℕ∞ω) + 1) by norm_num, contDiffOn_succ_iff_derivWithin huT]
    exact ⟨hy_diff, fun h ↦ by simp at h, hfy_c2.congr fun s hs ↦ hy_deriv s hs⟩
  have hd1 : iteratedDerivWithin 1 y (Icc 0 T) t = f (y t) := by
    rw [iteratedDerivWithin_one]; exact hy_deriv t (Ico_subset_Icc_self ht)
  have hd2 : iteratedDerivWithin 2 y (Icc 0 T) t = derivWithin f (Ici 0) (y t) * f (y t) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ]
    have heq : EqOn (iteratedDerivWithin 1 y (Icc 0 T)) (fun s ↦ f (y s)) (Icc 0 T) := fun s hs ↦ by
      rw [iteratedDerivWithin_one]; exact hy_deriv s hs
    have htv := hy_deriv t (Ico_subset_Icc_self ht)
    rw [derivWithin_congr heq (by rw [iteratedDerivWithin_one]; exact htv)]
    have hf_d : HasDerivWithinAt f (derivWithin f (Ici 0) (y t)) (Ici 0) (y t) :=
      ((hf.differentiableOn (by norm_num)) (y t)
        (hy.mem_domain (Ico_subset_Icc_self ht))).hasDerivWithinAt
    exact (hf_d.comp t (hy.hasDerivWithinAt (Ico_subset_Icc_self ht)) fun s hs ↦
      hy.mem_domain hs).derivWithin (huT t (Ico_subset_Icc_self ht))
  have hlittle := (taylor_isLittleO (convex_Icc 0 T) (Ico_subset_Icc_self ht)
    (hy_c3.of_le (by norm_num) : ContDiffOn ℝ 3 y (Icc 0 T))).isBigO.comp_tendsto
    (tendsto_add_nhdsGT_Icc ht)
  have h3term : (fun h : ℝ ↦ (6 : ℝ)⁻¹ * h ^ 3 *
      iteratedDerivWithin 3 y (Icc 0 T) t) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 3 := by
    refine Asymptotics.IsBigO.of_bound |(6 : ℝ)⁻¹ * iteratedDerivWithin 3 y (Icc 0 T) t| ?_
    filter_upwards with h
    simp only [Real.norm_eq_abs]
    rw [show (6 : ℝ)⁻¹ * h ^ 3 * iteratedDerivWithin 3 y (Icc 0 T) t =
      ((6 : ℝ)⁻¹ * iteratedDerivWithin 3 y (Icc 0 T) t) * h ^ 3 by ring, abs_mul]
  have hcomb := (hlittle.congr' (Eventually.of_forall fun _ ↦ rfl)
    (Eventually.of_forall fun _ ↦ by simp)).add h3term
  refine hcomb.congr' (Eventually.of_forall fun h ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp [Function.comp_def]
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
    iteratedDerivWithin_zero, smul_eq_mul, add_sub_cancel_left, Nat.factorial_one, pow_one,
    Nat.factorial_two, Nat.cast_ofNat, hd1, hd2]
  norm_num [Nat.factorial]
  ring

/-! ### 2. NSFD Discretization (`\eqref{eq:3}`, `\eqref{eq:6}`, `\eqref{eq:7}`) -/

/-- Nonlocal right-hand side approximation `fPos y₀ + α * y₀ * fNeg y₀ + β * y₁ * fNeg y₀`
associated with a decomposition `f(y) = fPos(y) + y * fNeg(y)` and weights `α, β`. -/
def nsfdRHSApprox (fPos fNeg : ℝ → ℝ) (α β y₀ y₁ : ℝ) : ℝ :=
  fPos y₀ + α * y₀ * fNeg y₀ + β * y₁ * fNeg y₀

theorem nsfdRHSApprox_def (fPos fNeg : ℝ → ℝ) (α β y₀ y₁ : ℝ) :
    nsfdRHSApprox fPos fNeg α β y₀ y₁ = fPos y₀ + α * y₀ * fNeg y₀ + β * y₁ * fNeg y₀ := rfl

@[simp, grind =]
theorem nsfdRHSApprox_apply (fPos fNeg : ℝ → ℝ) (α β y₀ y₁ : ℝ) :
    nsfdRHSApprox fPos fNeg α β y₀ y₁ = fPos y₀ + α * y₀ * fNeg y₀ + β * y₁ * fNeg y₀ := rfl

/-- Explicit one-step NSFD update map
`(y + φ h y * fPos y + φ h y * α * y * fNeg y) / (1 - φ h y * β * fNeg y)`. -/
noncomputable def nsfdStep (fPos fNeg : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (α β h y : ℝ) : ℝ :=
  (y + φ h y * fPos y + φ h y * α * y * fNeg y) / (1 - φ h y * β * fNeg y)

theorem nsfdStep_def (fPos fNeg : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (α β h y : ℝ) :
    nsfdStep fPos fNeg φ α β h y =
      (y + φ h y * fPos y + φ h y * α * y * fNeg y) / (1 - φ h y * β * fNeg y) := rfl

@[simp, grind =]
theorem nsfdStep_apply (fPos fNeg : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (α β h y : ℝ) :
    nsfdStep fPos fNeg φ α β h y =
      (y + φ h y * fPos y + φ h y * α * y * fNeg y) / (1 - φ h y * β * fNeg y) := rfl

/-- Under `0 ≤ φ h y`, `0 ≤ β`, `fNeg ∈ nonposCone`, and `y ∈ [0, ∞)`, the denominator
`1 - φ h y * β * fNeg y` of `nsfdStep` is at least `1`. -/
theorem one_le_nsfdStep_denom {fNeg : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {β h y : ℝ}
    (hφ : 0 ≤ φ h y) (hβ : 0 ≤ β) (hfNeg : fNeg ∈ nonposCone) (hy : y ∈ Ici 0) :
    1 ≤ 1 - φ h y * β * fNeg y := by
  have hneg : fNeg y ≤ 0 := hfNeg y hy
  have hmul : φ h y * β * fNeg y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hφ hβ) hneg
  linarith

/-- Equivalence between `(y₁ - y) / φ h y = nsfdRHSApprox fPos fNeg α β y y₁` and the explicit
update `y₁ = nsfdStep fPos fNeg φ α β h y` whenever `φ h y ≠ 0` and `1 - φ h y * β * fNeg y ≠ 0`. -/
theorem nsfdRHSApprox_eq_iff_nsfdStep {fPos fNeg : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {α β h y y₁ : ℝ}
    (hφ : φ h y ≠ 0) (hden : 1 - φ h y * β * fNeg y ≠ 0) :
    (y₁ - y) / φ h y = nsfdRHSApprox fPos fNeg α β y y₁ ↔
      y₁ = nsfdStep fPos fNeg φ α β h y := by
  simp only [nsfdRHSApprox_apply, nsfdStep_apply]
  constructor
  · intro heq
    have hmul : y₁ - y = (fPos y + α * y * fNeg y + β * y₁ * fNeg y) * φ h y :=
      (div_eq_iff hφ).mp heq
    have hlin : y₁ * (1 - φ h y * β * fNeg y) = y + φ h y * fPos y + φ h y * α * y * fNeg y := by
      linarith
    exact (eq_div_iff hden).mpr hlin
  · intro hy₁
    have hlin : y₁ * (1 - φ h y * β * fNeg y) = y + φ h y * fPos y + φ h y * α * y * fNeg y :=
      (eq_div_iff hden).mp hy₁
    have hmul : y₁ - y = (fPos y + α * y * fNeg y + β * y₁ * fNeg y) * φ h y := by linarith
    exact (div_eq_iff hφ).mpr hmul

/-- Residual representation of `nsfdStep`: when `IsPosMulNegDecomp f fPos fNeg`, `α + β = 1`,
`y ∈ [0, ∞)`, and `1 - φ h y * β * fNeg y ≠ 0`,
`nsfdStep fPos fNeg φ α β h y = y + φ h y * f y / (1 - φ h y * β * fNeg y)`. -/
theorem nsfdStep_eq_add_div {f fPos fNeg : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {α β h y : ℝ}
    (hdec : IsPosMulNegDecomp f fPos fNeg) (hαβ : α + β = 1) (hy : y ∈ Ici 0)
    (hden : 1 - φ h y * β * fNeg y ≠ 0) :
    nsfdStep fPos fNeg φ α β h y = y + φ h y * f y / (1 - φ h y * β * fNeg y) := by
  have hfy : f y = fPos y + y * fNeg y := hdec.eq_add_mul hy
  have hα : α = 1 - β := by linarith
  simp only [nsfdStep_apply]
  rw [eq_comm, add_div' _ _ _ hden]
  congr 1
  rw [hfy, hα]
  ring

/-! ### 3. Positivity and Elementary Stability (Lemmas 3 and 4) -/

/-- **Positivity of `nsfdStep`**: if `fPos ∈ nonnegCone`, `fNeg ∈ nonposCone`,
`φ h y ≥ 0` for all `h > 0, y ≥ 0`, `α ≤ 0`, and `0 ≤ β`, then `nsfdStep fPos fNeg φ α β` is
positivity-preserving. -/
theorem isPositivityPreserving_nsfdStep {fPos fNeg : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {α β : ℝ}
    (hfPos : fPos ∈ nonnegCone) (hfNeg : fNeg ∈ nonposCone)
    (hφ : ∀ h > 0, ∀ y ≥ 0, 0 ≤ φ h y) (hα : α ≤ 0) (hβ : 0 ≤ β) :
    IsPositivityPreserving (nsfdStep fPos fNeg φ α β) := by
  rw [isPositivityPreserving_iff_step_nonneg]
  intro h hh y hy
  have hφy : 0 ≤ φ h y := hφ h hh y hy
  have hden : 0 < 1 - φ h y * β * fNeg y := by
    linarith [one_le_nsfdStep_denom hφy hβ hfNeg hy]
  have h1 : 0 ≤ φ h y * fPos y := mul_nonneg hφy (hfPos y hy)
  have h2 : 0 ≤ φ h y * α * y * fNeg y := by
    have hαn : 0 ≤ α * fNeg y := mul_nonneg_of_nonpos_of_nonpos hα (hfNeg y hy)
    rw [show φ h y * α * y * fNeg y = φ h y * y * (α * fNeg y) by ring]
    exact mul_nonneg (mul_nonneg hφy hy) hαn
  exact div_nonneg (by linarith) hden.le

/-- Under the hypotheses of `isPositivityPreserving_nsfdStep`, every iterate
`(nsfdStep fPos fNeg φ α β h)^[n] y₀` is nonnegative for `h > 0` and `y₀ ≥ 0`. -/
theorem nsfdStep_iterate_nonneg {fPos fNeg : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {α β h y₀ : ℝ}
    (hfPos : fPos ∈ nonnegCone) (hfNeg : fNeg ∈ nonposCone)
    (hφ : ∀ h > 0, ∀ y ≥ 0, 0 ≤ φ h y) (hα : α ≤ 0) (hβ : 0 ≤ β)
    (hh : 0 < h) (hy₀ : 0 ≤ y₀) (n : ℕ) :
    0 ≤ (nsfdStep fPos fNeg φ α β h)^[n] y₀ :=
  isPositivityPreserving_nsfdStep hfPos hfNeg hφ hα hβ h hh y₀ hy₀ n

/-- **Equilibrium Jacobian formula**: at any equilibrium `yStar ∈ [0, ∞)` (`f yStar = 0`), if
`IsPosMulNegDecomp f fPos fNeg`, `α + β = 1`, `0 ≤ β`, `0 ≤ φ h yStar`, and `φ h` is continuous
within `[0, ∞)` at `yStar`, then `nsfdStep fPos fNeg φ α β h` has derivative
`1 + φ h yStar * derivWithin f (Ici 0) yStar / (1 - φ h yStar * β * fNeg yStar)` within `[0, ∞)` at
`yStar`. -/
theorem hasDerivWithinAt_nsfdStep_of_eq_zero {f fPos fNeg : ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {α β h yStar : ℝ} (hdec : IsPosMulNegDecomp f fPos fNeg) (hαβ : α + β = 1) (hβ : 0 ≤ β)
    (hyStar : yStar ∈ Ici 0) (heq : f yStar = 0) (hφ_nn : 0 ≤ φ h yStar)
    (hφ_cont : ContinuousWithinAt (φ h) (Ici 0) yStar) :
    HasDerivWithinAt (nsfdStep fPos fNeg φ α β h)
      (1 + φ h yStar * derivWithin f (Ici 0) yStar / (1 - φ h yStar * β * fNeg yStar))
      (Ici 0) yStar := by
  let D : ℝ → ℝ := fun y ↦ 1 - φ h y * β * fNeg y
  have hD_pos : 0 < D yStar := by
    linarith [one_le_nsfdStep_denom hφ_nn hβ hdec.neg_mem_nonposCone hyStar]
  have hfNeg_cont : ContinuousWithinAt fNeg (Ici 0) yStar :=
    hdec.contDiffOn_neg.continuousOn.continuousWithinAt hyStar
  have hD_cont : ContinuousWithinAt D (Ici 0) yStar :=
    continuousWithinAt_const.sub ((hφ_cont.mul continuousWithinAt_const).mul hfNeg_cont)
  have hstep_eq : (nsfdStep fPos fNeg φ α β h) =ᶠ[𝓝[Ici 0] yStar]
      fun y ↦ y + (φ h y / D y) * f y := by
    filter_upwards [self_mem_nhdsWithin, hD_cont.eventually_ne hD_pos.ne'] with y hy hDy
    rw [nsfdStep_eq_add_div hdec hαβ hy hDy]; ring
  have hf_diff : HasDerivWithinAt f (derivWithin f (Ici 0) yStar) (Ici 0) yStar :=
    ((hdec.contDiffOn.differentiableOn one_ne_zero) yStar hyStar).hasDerivWithinAt
  have hQ_cont : ContinuousWithinAt (fun y ↦ φ h y / D y) (Ici 0) yStar :=
    hφ_cont.div hD_cont hD_pos.ne'
  have hprod_d : HasDerivWithinAt (fun y ↦ (φ h y / D y) * f y)
      ((φ h yStar / D yStar) * derivWithin f (Ici 0) yStar) (Ici 0) yStar := by
    rw [hasDerivWithinAt_iff_isLittleO]
    have h0 : (fun y ↦ f y - (y - yStar) * derivWithin f (Ici 0) yStar) =o[𝓝[Ici 0] yStar]
        (fun y ↦ y - yStar) := by
      simpa [heq] using hasDerivWithinAt_iff_isLittleO.mp hf_diff
    have h2 : (fun y ↦ (φ h y / D y) * (f y - (y - yStar) * derivWithin f (Ici 0) yStar))
        =o[𝓝[Ici 0] yStar] (fun y ↦ y - yStar) := by
      simpa using (hQ_cont.tendsto.isBigO_one ℝ).mul_isLittleO h0
    have h3 : (fun y ↦ (φ h y / D y - φ h yStar / D yStar) * derivWithin f (Ici 0) yStar)
        =o[𝓝[Ici 0] yStar] (fun _ ↦ (1 : ℝ)) := by
      rw [Asymptotics.isLittleO_one_iff]
      have ht : ContinuousWithinAt
          (fun y ↦ (φ h y / D y - φ h yStar / D yStar) * derivWithin f (Ici 0) yStar)
          (Ici 0) yStar :=
        (hQ_cont.sub continuousWithinAt_const).mul continuousWithinAt_const
      simpa using ht.tendsto
    have h4 : (fun y ↦ (y - yStar) * ((φ h y / D y - φ h yStar / D yStar) *
        derivWithin f (Ici 0) yStar)) =o[𝓝[Ici 0] yStar] (fun y ↦ y - yStar) := by
      simpa using (Asymptotics.isBigO_refl (fun y ↦ y - yStar) (𝓝[Ici 0] yStar)).mul_isLittleO h3
    simpa [heq, mul_zero, sub_zero, smul_eq_mul] using
      (h2.add h4).congr' (Eventually.of_forall fun y ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)
  have hsum : HasDerivWithinAt (fun y ↦ y + (φ h y / D y) * f y)
      (1 + φ h yStar * derivWithin f (Ici 0) yStar / D yStar) (Ici 0) yStar := by
    refine ((hasDerivWithinAt_id yStar (Ici 0)).fun_add hprod_d).congr_deriv ?_
    ring
  refine hsum.congr_of_eventuallyEq hstep_eq ?_
  rw [nsfdStep_eq_add_div hdec hαβ hyStar hD_pos.ne', heq, mul_zero, zero_div, add_zero]
  simp

/-- **Elementary stability of `nsfdStep` (cleared-denominator form)**:
if `IsPosMulNegDecomp f fPos fNeg`, every equilibrium of `f` in `[0, ∞)` is hyperbolic,
`α + β = 1`, `α ≤ 0`, `0 ≤ β`, `φ h` is strictly positive and continuous on `[0, ∞)` for every
`h > 0`, and `φ h yStar * (2 * β * fNeg yStar - derivWithin f (Ici 0) yStar) < 2` holds for `h > 0`
at every equilibrium `yStar ∈ [0, ∞)` with `derivWithin f (Ici 0) yStar < 0`, then
`nsfdStep fPos fNeg φ α β` is elementary stable relative to `[0, ∞)`. -/
theorem isElementaryStableOn_nsfdStep {f fPos fNeg : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {α β : ℝ}
    (hdec : IsPosMulNegDecomp f fPos fNeg)
    (hhyp : ∀ yStar ∈ Ici 0, f yStar = 0 → derivWithin f (Ici 0) yStar ≠ 0)
    (hαβ : α + β = 1) (hα : α ≤ 0) (hβ : 0 ≤ β)
    (hφ_pos : ∀ h > 0, ∀ y ∈ Ici 0, 0 < φ h y)
    (hφ_cont : ∀ h > 0, ContinuousOn (φ h) (Ici 0))
    (hstab : ∀ h > 0, ∀ yStar ∈ Ici 0, f yStar = 0 → derivWithin f (Ici 0) yStar < 0 →
      φ h yStar * (2 * β * fNeg yStar - derivWithin f (Ici 0) yStar) < 2) :
    IsElementaryStableOn f (nsfdStep fPos fNeg φ α β) (Ici 0) := by
  have hpos : IsPositivityPreserving (nsfdStep fPos fNeg φ α β) :=
    isPositivityPreserving_nsfdStep hdec.pos_mem_nonnegCone hdec.neg_mem_nonposCone
      (fun h hh y hy ↦ (hφ_pos h hh y hy).le) hα hβ
  refine isElementaryStableOn_Ici_of_hyperbolic hdec.contDiffOn
    (apply_zero_nonneg_of_isPosMulNegDecomp hdec) hpos hhyp (fun h hh ↦ ?_)
    (fun h hh yStar hyStar heq ↦ ?_)
  · ext y
    simp only [mem_sep_iff, Function.IsFixedPt]
    refine ⟨fun ⟨hy, hfp⟩ ↦ ⟨hy, ?_⟩, fun ⟨hy, hfy⟩ ↦ ⟨hy, ?_⟩⟩
    · have hden : 1 - φ h y * β * fNeg y ≠ 0 :=
        (by linarith [one_le_nsfdStep_denom (hφ_pos h hh y hy).le hβ hdec.neg_mem_nonposCone hy] :
          0 < 1 - φ h y * β * fNeg y).ne'
      change nsfdStep fPos fNeg φ α β h y = y at hfp
      rw [nsfdStep_eq_add_div hdec hαβ hy hden] at hfp
      have hdiv : φ h y * f y / (1 - φ h y * β * fNeg y) = 0 := by linarith
      exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hdiv).resolve_right hden)).resolve_left
        (hφ_pos h hh y hy).ne'
    · have hden : 1 - φ h y * β * fNeg y ≠ 0 :=
        (by linarith [one_le_nsfdStep_denom (hφ_pos h hh y hy).le hβ hdec.neg_mem_nonposCone hy] :
          0 < 1 - φ h y * β * fNeg y).ne'
      change nsfdStep fPos fNeg φ α β h y = y
      rw [nsfdStep_eq_add_div hdec hαβ hy hden, hfy, mul_zero, zero_div, add_zero]
  · let J : ℝ := 1 + φ h yStar * derivWithin f (Ici 0) yStar / (1 - φ h yStar * β * fNeg yStar)
    have hφy : 0 < φ h yStar := hφ_pos h hh yStar hyStar
    have hden : 0 < 1 - φ h yStar * β * fNeg yStar := by
      linarith [one_le_nsfdStep_denom hφy.le hβ hdec.neg_mem_nonposCone hyStar]
    refine ⟨J, hasDerivWithinAt_nsfdStep_of_eq_zero hdec hαβ hβ hyStar heq hφy.le
      ((hφ_cont h hh).continuousWithinAt hyStar), fun hd_neg ↦ ?_, fun hd_pos ↦ ?_⟩
    · have hlt1 : J < 1 := by
        have hq : φ h yStar * derivWithin f (Ici 0) yStar / (1 - φ h yStar * β * fNeg yStar) < 0 :=
          div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hφy hd_neg) hden
        dsimp [J]; linarith
      have hgt : -1 < J := by
        have hbd := hstab h hh yStar hyStar heq hd_neg
        have hnum :
            -2 < φ h yStar * derivWithin f (Ici 0) yStar / (1 - φ h yStar * β * fNeg yStar) :=
          (lt_div_iff₀ hden).mpr (by linarith)
        dsimp [J]; linarith
      exact abs_lt.mpr ⟨hgt, hlt1⟩
    · have hgt1 : 1 < J := by
        have hq : 0 < φ h yStar * derivWithin f (Ici 0) yStar / (1 - φ h yStar * β * fNeg yStar) :=
          div_pos (mul_pos hφy hd_pos) hden
        dsimp [J]; linarith
      exact hgt1.trans_le (le_abs_self J)

/-- Quotient-bound form of `isElementaryStableOn_nsfdStep` when the effective rate
`2 * β * fNeg yStar - derivWithin f (Ici 0) yStar` is strictly positive and
`φ h yStar < 2 / (2 * β * fNeg yStar - derivWithin f (Ici 0) yStar)` at every equilibrium
`yStar ∈ [0, ∞)` with `derivWithin f (Ici 0) yStar < 0`. -/
theorem isElementaryStableOn_nsfdStep_of_lt_div {f fPos fNeg : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {α β : ℝ}
    (hdec : IsPosMulNegDecomp f fPos fNeg)
    (hhyp : ∀ yStar ∈ Ici 0, f yStar = 0 → derivWithin f (Ici 0) yStar ≠ 0)
    (hαβ : α + β = 1) (hα : α ≤ 0) (hβ : 0 ≤ β)
    (hφ_pos : ∀ h > 0, ∀ y ∈ Ici 0, 0 < φ h y)
    (hφ_cont : ∀ h > 0, ContinuousOn (φ h) (Ici 0))
    (hrate_pos : ∀ yStar ∈ Ici 0, f yStar = 0 → derivWithin f (Ici 0) yStar < 0 →
      0 < 2 * β * fNeg yStar - derivWithin f (Ici 0) yStar)
    (hstab : ∀ h > 0, ∀ yStar ∈ Ici 0, f yStar = 0 → derivWithin f (Ici 0) yStar < 0 →
      φ h yStar < 2 / (2 * β * fNeg yStar - derivWithin f (Ici 0) yStar)) :
    IsElementaryStableOn f (nsfdStep fPos fNeg φ α β) (Ici 0) :=
  isElementaryStableOn_nsfdStep hdec hhyp hαβ hα hβ hφ_pos hφ_cont fun h hh yStar hyStar heq hd ↦
    (lt_div_iff₀ (hrate_pos yStar hyStar heq hd)).mp (hstab h hh yStar hyStar heq hd)

/-! ### 4. Second-Order Accuracy and Necessity of `(H3)` (Lemma 5) -/

private lemma nsfdStep_aux_c2_values {f fPos fNeg : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {α β y : ℝ}
    (hdec : IsPosMulNegDecomp f fPos fNeg) (hαβ : α + β = 1) (hβ : 0 ≤ β) (hy : y ∈ Ici 0)
    (hφ_nn : ∀ h > 0, 0 ≤ φ h y) (hφ_c2 : ContDiffOn ℝ 2 (fun h ↦ φ h y) (Ici 0))
    (hφ_0 : φ 0 y = 0) (hφ_d1 : derivWithin (fun h ↦ φ h y) (Ici 0) 0 = 1) :
    let ψ : ℝ → ℝ := fun h ↦ φ h y
    let c : ℝ := β * fNeg y
    let G : ℝ → ℝ := fun h ↦ y + ψ h * f y / (1 - c * ψ h)
    (∀ h ∈ Ici (0 : ℝ), 1 - c * ψ h ≠ 0) ∧
      ContDiffOn ℝ 2 G (Ici 0) ∧
      G 0 = y ∧
      iteratedDerivWithin 1 G (Ici 0) 0 = f y ∧
      (∀ h ∈ Ioi (0 : ℝ), nsfdStep fPos fNeg φ α β h y = G h) := by
  let ψ : ℝ → ℝ := fun h ↦ φ h y
  let c : ℝ := β * fNeg y
  let G : ℝ → ℝ := fun h ↦ y + ψ h * f y / (1 - c * ψ h)
  have hden_ne : ∀ h ∈ Ici (0 : ℝ), 1 - c * ψ h ≠ 0 := fun h hh ↦ by
    rcases hh.eq_or_lt with rfl | hh_pos
    · simp [ψ, hφ_0]
    · have := one_le_nsfdStep_denom (hφ_nn h hh_pos) hβ hdec.neg_mem_nonposCone hy
      dsimp [c, ψ]; linarith
  have hinv_c2 : ContDiffOn ℝ 2 (fun h ↦ (1 - c * ψ h)⁻¹) (Ici 0) :=
    (contDiffOn_const.sub (contDiffOn_const.mul hφ_c2)).inv hden_ne
  have hG_c2 : ContDiffOn ℝ 2 G (Ici 0) :=
    contDiffOn_const.add ((hφ_c2.mul contDiffOn_const).div
      (contDiffOn_const.sub (contDiffOn_const.mul hφ_c2)) hden_ne)
  have hQ_c2 : ContDiffOn ℝ 2 (fun h ↦ ψ h * (1 - c * ψ h)⁻¹) (Ici 0) := hφ_c2.mul hinv_c2
  have hQ1 : derivWithin (fun h ↦ ψ h * (1 - c * ψ h)⁻¹) (Ici 0) 0 = 1 := by
    have hψd : HasDerivWithinAt ψ 1 (Ici 0) 0 := by
      have hd0 := (hφ_c2.differentiableOn (by norm_num) 0 le_rfl).hasDerivWithinAt
      rwa [hφ_d1] at hd0
    have hinvd : HasDerivWithinAt (fun t ↦ (1 - c * ψ t)⁻¹) c (Ici 0) 0 := by
      have h1 : HasDerivWithinAt (fun t ↦ 1 - c * ψ t) (-c * 1) (Ici 0) 0 := by
        simpa using (hasDerivWithinAt_const (0 : ℝ) (Ici 0) 1).fun_sub (hψd.const_mul c)
      have h1' := h1.inv (hden_ne 0 le_rfl)
      refine h1'.congr_deriv ?_
      simp [ψ, hφ_0]
    rw [(hψd.fun_mul hinvd).derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)]
    simp [ψ, hφ_0]
  have hG1 : iteratedDerivWithin 1 G (Ici 0) 0 = f y := by
    have hGe : G = fun h ↦ y + f y * (ψ h * (1 - c * ψ h)⁻¹) := by ext h; dsimp [G]; ring
    rw [hGe, iteratedDerivWithin_one, derivWithin_const_add,
      derivWithin_const_mul _ ((hQ_c2.differentiableOn (by norm_num)) 0 le_rfl), hQ1, mul_one]
  have hstep : ∀ h ∈ Ioi (0 : ℝ), nsfdStep fPos fNeg φ α β h y = G h := fun h hh ↦ by
    have hden' : 1 - φ h y * β * fNeg y ≠ 0 := by
      have hne := hden_ne h (mem_Ioi.mp hh).le
      dsimp [c, ψ] at hne; intro heq; apply hne; linarith
    rw [nsfdStep_eq_add_div hdec hαβ hy hden']; dsimp [G, ψ, c]; ring_nf
  have hG0 : G 0 = y := by simp [G, ψ, hφ_0]
  exact ⟨hden_ne, hG_c2, hG0, hG1, hstep⟩

private lemma nsfdStep_taylor_two {f fPos fNeg : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {α β y : ℝ}
    (hdec : IsPosMulNegDecomp f fPos fNeg) (hαβ : α + β = 1) (hβ : 0 ≤ β) (hy : y ∈ Ici 0)
    (hφ_nn : ∀ h > 0, 0 ≤ φ h y) (hφ_c3 : ContDiffOn ℝ 3 (fun h ↦ φ h y) (Ici 0))
    (hφ_0 : φ 0 y = 0) (hφ_d1 : derivWithin (fun h ↦ φ h y) (Ici 0) 0 = 1) :
    Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
      (fun h ↦ nsfdStep fPos fNeg φ α β h y - (y + h * f y +
        h ^ 2 / 2 * ((iteratedDerivWithin 2 (fun h ↦ φ h y) (Ici 0) 0 +
          2 * β * fNeg y) * f y)))
      (fun h ↦ h ^ 3) := by
  let ψ : ℝ → ℝ := fun h ↦ φ h y
  let c : ℝ := β * fNeg y
  let G : ℝ → ℝ := fun h ↦ y + ψ h * f y / (1 - c * ψ h)
  obtain ⟨hden_ne, -, hG0, hG1, hstep_G⟩ :=
    nsfdStep_aux_c2_values hdec hαβ hβ hy hφ_nn (hφ_c3.of_le (by norm_num)) hφ_0 hφ_d1
  have hinv_c3 : ContDiffOn ℝ 3 (fun h ↦ (1 - c * ψ h)⁻¹) (Ici 0) :=
    (contDiffOn_const.sub (contDiffOn_const.mul hφ_c3)).inv hden_ne
  have hG_c3 : ContDiffOn ℝ 3 G (Ici 0) :=
    contDiffOn_const.add ((hφ_c3.mul contDiffOn_const).div
      (contDiffOn_const.sub (contDiffOn_const.mul hφ_c3)) hden_ne)
  have hu0 : UniqueDiffOn ℝ (Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  have hψ_diff : DifferentiableOn ℝ ψ (Ici 0) := hφ_c3.differentiableOn (by norm_num)
  have hψ_d1_c1 : ContDiffOn ℝ 1 (derivWithin ψ (Ici 0)) (Ici 0) := by
    have h2 : ContDiffOn ℝ ((1 : ℕ) + 1) ψ (Ici 0) := hφ_c3.of_le (by norm_num)
    exact ((contDiffOn_succ_iff_derivWithin hu0).mp h2).2.2
  have hQ_c3 : ContDiffOn ℝ 3 (fun h ↦ ψ h * (1 - c * ψ h)⁻¹) (Ici 0) := hφ_c3.mul hinv_c3
  have hQ_deriv : ∀ h ∈ Ici (0 : ℝ),
      derivWithin (fun h ↦ ψ h * (1 - c * ψ h)⁻¹) (Ici 0) h =
        derivWithin ψ (Ici 0) h * (1 - c * ψ h)⁻¹ ^ 2 := fun h hh ↦ by
    have hψh : HasDerivWithinAt ψ (derivWithin ψ (Ici 0) h) (Ici 0) h :=
      (hψ_diff h hh).hasDerivWithinAt
    have hdenh :
        HasDerivWithinAt (fun t ↦ 1 - c * ψ t) (-c * derivWithin ψ (Ici 0) h) (Ici 0) h := by
      simpa using (hasDerivWithinAt_const h (Ici 0) 1).fun_sub (hψh.const_mul c)
    have hinvh : HasDerivWithinAt (fun t ↦ (1 - c * ψ t)⁻¹)
        (-(-c * derivWithin ψ (Ici 0) h) / (1 - c * ψ h) ^ 2) (Ici 0) h :=
      hdenh.inv (hden_ne h hh)
    rw [(hψh.fun_mul hinvh).derivWithin (hu0 h hh)]
    have hne := hden_ne h hh
    field_simp [hne]; ring
  have hQ2 : iteratedDerivWithin 2 (fun h ↦ ψ h * (1 - c * ψ h)⁻¹) (Ici 0) 0 =
      iteratedDerivWithin 2 ψ (Ici 0) 0 + 2 * c := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
    have heq : EqOn (derivWithin (fun h ↦ ψ h * (1 - c * ψ h)⁻¹) (Ici 0))
        (fun h ↦ derivWithin ψ (Ici 0) h * (1 - c * ψ h)⁻¹ ^ 2) (Ici 0) := hQ_deriv
    rw [derivWithin_congr heq (hQ_deriv 0 le_rfl)]
    have hd_ψ1 : HasDerivWithinAt (derivWithin ψ (Ici 0))
        (iteratedDerivWithin 2 ψ (Ici 0) 0) (Ici 0) 0 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ']
      simpa only [iteratedDerivWithin_one] using
        (hψ_d1_c1.differentiableOn one_ne_zero 0 le_rfl).hasDerivWithinAt
    have hd_ψ0 : HasDerivWithinAt ψ 1 (Ici 0) 0 := by
      have hd0 := (hψ_diff 0 le_rfl).hasDerivWithinAt; rwa [hφ_d1] at hd0
    have hd_inv : HasDerivWithinAt (fun t ↦ (1 - c * ψ t)⁻¹) c (Ici 0) 0 := by
      have h1 : HasDerivWithinAt (fun t ↦ 1 - c * ψ t) (-c * 1) (Ici 0) 0 := by
        simpa using (hasDerivWithinAt_const 0 (Ici 0) 1).fun_sub (hd_ψ0.const_mul c)
      refine (h1.inv (hden_ne 0 le_rfl)).congr_deriv ?_
      simp [ψ, hφ_0]
    have hd_inv2 : HasDerivWithinAt (fun t ↦ (1 - c * ψ t)⁻¹ ^ 2) (2 * c) (Ici 0) 0 := by
      simpa [ψ, hφ_0] using hd_inv.fun_pow 2
    rw [(hd_ψ1.fun_mul hd_inv2).derivWithin (hu0 0 le_rfl)]
    simp [ψ, hφ_0, hφ_d1]
  have hG2 : iteratedDerivWithin 2 G (Ici 0) 0 =
      (iteratedDerivWithin 2 ψ (Ici 0) 0 + 2 * β * fNeg y) * f y := by
    have hGe : G = fun h ↦ y + f y * (ψ h * (1 - c * ψ h)⁻¹) := by ext h; dsimp [G]; ring
    rw [hGe, iteratedDerivWithin_const_add (by norm_num : 0 < 2),
      iteratedDerivWithin_const_mul (le_rfl : (0 : ℝ) ∈ Ici 0) hu0 (f y)
        (hQ_c3.of_le (by norm_num) 0 le_rfl), hQ2]
    dsimp [c]; ring
  have hG_big : (fun h ↦ G h - taylorWithinEval G 3 (Ici 0) 0 h) =O[𝓝[>] (0 : ℝ)]
      fun h ↦ h ^ 3 :=
    ((taylor_isLittleO (convex_Ici 0) (le_rfl : (0 : ℝ) ∈ Ici 0)
      hG_c3).isBigO.mono (nhdsWithin_mono 0 fun _ hh ↦ (mem_Ioi.mp hh).le)).congr'
      (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun _ ↦ by simp only [sub_zero])
  have h3term : (fun h : ℝ ↦ (6 : ℝ)⁻¹ * h ^ 3 *
      iteratedDerivWithin 3 G (Ici 0) 0) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 3 := by
    refine Asymptotics.IsBigO.of_bound |(6 : ℝ)⁻¹ * iteratedDerivWithin 3 G (Ici 0) 0| ?_
    filter_upwards with h
    simp only [Real.norm_eq_abs]
    rw [show (6 : ℝ)⁻¹ * h ^ 3 * iteratedDerivWithin 3 G (Ici 0) 0 =
      ((6 : ℝ)⁻¹ * iteratedDerivWithin 3 G (Ici 0) 0) * h ^ 3 by ring, abs_mul]
  refine (hG_big.add h3term).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hstep' := hstep_G h hh
  change nsfdStep fPos fNeg φ α β h y = G h at hstep'
  rw [hstep']
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [sub_zero, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
    iteratedDerivWithin_zero, smul_eq_mul, Nat.factorial_one, pow_one, Nat.factorial_two,
    Nat.cast_ofNat]
  rw [show G 0 = y from hG0, show iteratedDerivWithin 1 G (Ici 0) 0 = f y from hG1, hG2]
  norm_num [Nat.factorial]
  ring

/-- **First-order accuracy of `nsfdStep`**: if `IsPosMulNegDecomp f fPos fNeg`, `α + β = 1`,
`0 ≤ β`, `0 ≤ φ h y` for all `h > 0` and `y ∈ [0, ∞)`, and for every `y ∈ [0, ∞)` the map
`h ↦ φ h y` is `C²` on `[0, ∞)` with `φ 0 y = 0` and `derivWithin (fun h ↦ φ h y) (Ici 0) 0 = 1`,
then `nsfdStep fPos fNeg φ α β` is accurate of order `1` on `[0, ∞)`. -/
theorem isOrderAccurateOn_one_nsfdStep {f fPos fNeg : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {α β : ℝ}
    (hdec : IsPosMulNegDecomp f fPos fNeg) (hαβ : α + β = 1) (hβ : 0 ≤ β)
    (hφ_nn : ∀ h > 0, ∀ y ∈ Ici 0, 0 ≤ φ h y)
    (hφ_c2 : ∀ y ∈ Ici 0, ContDiffOn ℝ 2 (fun h ↦ φ h y) (Ici 0))
    (hφ_0 : ∀ y ∈ Ici 0, φ 0 y = 0)
    (hφ_d1 : ∀ y ∈ Ici 0, derivWithin (fun h ↦ φ h y) (Ici 0) 0 = 1) :
    IsOrderAccurateOn 1 f (nsfdStep fPos fNeg φ α β) (Ici 0) := by
  intro T hT y hy t ht
  have hyt : y t ∈ Ici 0 := hy.mem_domain (Ico_subset_Icc_self ht)
  have huT : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have hy_deriv : ∀ s ∈ Icc 0 T, derivWithin y (Icc 0 T) s = f (y s) := fun s hs ↦
    (hy.hasDerivWithinAt hs).derivWithin (huT s hs)
  have hy_c2 := localForwardODESol_c2_Icc hdec.contDiffOn hT hy
  have hy_taylor : (fun h ↦ y (t + h) - taylorWithinEval y 2 (Icc 0 T) t (t + h))
      =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 2 :=
    ((taylor_isLittleO (convex_Icc 0 T) (Ico_subset_Icc_self ht)
      hy_c2).isBigO.comp_tendsto (tendsto_add_nhdsGT_Icc ht)).congr'
      (Eventually.of_forall fun _ ↦ rfl)
      (Eventually.of_forall fun _ ↦ by simp only [Function.comp_apply, add_sub_cancel_left])
  have hy2 : (fun h : ℝ ↦ (2 : ℝ)⁻¹ * h ^ 2 *
      iteratedDerivWithin 2 y (Icc 0 T) t) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 2 := by
    refine Asymptotics.IsBigO.of_bound |(2 : ℝ)⁻¹ * iteratedDerivWithin 2 y (Icc 0 T) t| ?_
    filter_upwards with h
    simp only [Real.norm_eq_abs]
    rw [show (2 : ℝ)⁻¹ * h ^ 2 * iteratedDerivWithin 2 y (Icc 0 T) t =
      ((2 : ℝ)⁻¹ * iteratedDerivWithin 2 y (Icc 0 T) t) * h ^ 2 by ring, abs_mul]
  have hy_exp : (fun h ↦ y (t + h) - (y t + h * f (y t))) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 2 := by
    refine (hy_taylor.add hy2).congr' (Eventually.of_forall fun h ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    dsimp [Function.comp_def]
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
      iteratedDerivWithin_zero, smul_eq_mul, add_sub_cancel_left, Nat.factorial_one, pow_one,
      iteratedDerivWithin_one, hy_deriv t (Ico_subset_Icc_self ht), Nat.factorial_two,
      Nat.cast_ofNat]
    ring
  let ψ : ℝ → ℝ := fun h ↦ φ h (y t)
  let c : ℝ := β * fNeg (y t)
  let G : ℝ → ℝ := fun h ↦ y t + ψ h * f (y t) / (1 - c * ψ h)
  obtain ⟨_, hG_c2, hG0, hG1, hstep_G⟩ :=
    nsfdStep_aux_c2_values hdec hαβ hβ hyt (fun h hh ↦ hφ_nn h hh _ hyt)
      (hφ_c2 _ hyt) (hφ_0 _ hyt) (hφ_d1 _ hyt)
  have hG_taylor : (fun h ↦ G h - taylorWithinEval G 2 (Ici 0) 0 h)
      =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 2 :=
    ((taylor_isLittleO (convex_Ici 0) (le_rfl : (0 : ℝ) ∈ Ici 0)
      hG_c2).isBigO.mono (nhdsWithin_mono 0 fun _ hh ↦ (mem_Ioi.mp hh).le)).congr'
      (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun _ ↦ by simp only [sub_zero])
  have hG2 : (fun h : ℝ ↦ (2 : ℝ)⁻¹ * h ^ 2 *
      iteratedDerivWithin 2 G (Ici 0) 0) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 2 := by
    refine Asymptotics.IsBigO.of_bound |(2 : ℝ)⁻¹ * iteratedDerivWithin 2 G (Ici 0) 0| ?_
    filter_upwards with h
    simp only [Real.norm_eq_abs]
    rw [show (2 : ℝ)⁻¹ * h ^ 2 * iteratedDerivWithin 2 G (Ici 0) 0 =
      ((2 : ℝ)⁻¹ * iteratedDerivWithin 2 G (Ici 0) 0) * h ^ 2 by ring, abs_mul]
  have hG_exp : (fun h ↦ nsfdStep fPos fNeg φ α β h (y t) - (y t + h * f (y t)))
      =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 2 := by
    refine (hG_taylor.add hG2).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hstep' := hstep_G h hh
    change nsfdStep fPos fNeg φ α β h (y t) = G h at hstep'
    rw [hstep']
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [sub_zero, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
      iteratedDerivWithin_zero, smul_eq_mul, Nat.factorial_one, pow_one, Nat.factorial_two,
      Nat.cast_ofNat]
    rw [show G 0 = y t from hG0, show iteratedDerivWithin 1 G (Ici 0) 0 = f (y t) from hG1]
    ring
  simpa only [sub_sub_sub_cancel_right] using hy_exp.sub hG_exp

/-- **Second-order accuracy of `nsfdStep`**:
if `ContDiffOn ℝ 2 f (Ici 0)`, `IsPosMulNegDecomp f fPos fNeg`, `α + β = 1`, `0 ≤ β`,
`0 ≤ φ h y` for all `h > 0` and `y ∈ [0, ∞)`, and for every `y ∈ [0, ∞)` the map `h ↦ φ h y` is
`C³` on `[0, ∞)` with `φ 0 y = 0`, `derivWithin (fun h ↦ φ h y) (Ici 0) 0 = 1`, and
`iteratedDerivWithin 2 (fun h ↦ φ h y) (Ici 0) 0 = derivWithin f (Ici 0) y - 2 * β * fNeg y`,
then `nsfdStep fPos fNeg φ α β` is accurate of order `2` on `[0, ∞)`. -/
theorem isOrderAccurateOn_two_nsfdStep {f fPos fNeg : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {α β : ℝ}
    (hf : ContDiffOn ℝ 2 f (Ici 0)) (hdec : IsPosMulNegDecomp f fPos fNeg)
    (hαβ : α + β = 1) (hβ : 0 ≤ β) (hφ_nn : ∀ h > 0, ∀ y ∈ Ici 0, 0 ≤ φ h y)
    (hφ_c3 : ∀ y ∈ Ici 0, ContDiffOn ℝ 3 (fun h ↦ φ h y) (Ici 0))
    (hφ_0 : ∀ y ∈ Ici 0, φ 0 y = 0)
    (hφ_d1 : ∀ y ∈ Ici 0, derivWithin (fun h ↦ φ h y) (Ici 0) 0 = 1)
    (hφ_d2 : ∀ y ∈ Ici 0,
      iteratedDerivWithin 2 (fun h ↦ φ h y) (Ici 0) 0 = derivWithin f (Ici 0) y - 2 * β * fNeg y) :
    IsOrderAccurateOn 2 f (nsfdStep fPos fNeg φ α β) (Ici 0) := by
  intro T hT y hy t ht
  have hyt : y t ∈ Ici 0 := hy.mem_domain (Ico_subset_Icc_self ht)
  have hy_exp := taylor_two_localForwardODESol_Ici_zero hf hT hy ht
  have hstep_exp := nsfdStep_taylor_two hdec hαβ hβ hyt (fun h hh ↦ hφ_nn h hh (y t) hyt)
    (hφ_c3 (y t) hyt) (hφ_0 (y t) hyt) (hφ_d1 (y t) hyt)
  rw [hφ_d2 (y t) hyt, sub_add_cancel] at hstep_exp
  simpa only [sub_sub_sub_cancel_right] using hy_exp.sub hstep_exp

/-- If `h ↦ h ^ 2 / 2 * d` is `O(h ^ 3)` as `h → 0⁺`, then `d = 0`. -/
theorem eq_zero_of_mul_sq_isBigO_cube {d : ℝ}
    (hquad : (fun h : ℝ ↦ h ^ 2 / 2 * d) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 3) : d = 0 := by
  by_contra hd_ne
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hquad
  have hlim : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), |d| / 2 ≤ |C| * h := by
    filter_upwards [hC, self_mem_nhdsWithin] with h hbd (hh : 0 < h)
    have hbd' : |h ^ 2 / 2 * d| ≤ C * |h ^ 3| := by simpa only [Real.norm_eq_abs] using hbd
    have hbd1 : (|d| / 2) * h ^ 2 ≤ (|C| * h) * h ^ 2 := by
      rw [show h ^ 2 / 2 * d = h ^ 2 * (d / 2) by ring, abs_mul,
        abs_of_pos (sq_pos_of_pos hh), abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2),
        show h ^ 3 = h * h ^ 2 by ring, abs_mul, abs_of_pos hh,
        abs_of_pos (sq_pos_of_pos hh)] at hbd'
      have hmul : C * (h * h ^ 2) ≤ |C| * (h * h ^ 2) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (mul_pos hh (sq_pos_of_pos hh)).le
      nlinarith
    exact (mul_le_mul_iff_left₀ (sq_pos_of_pos hh)).mp hbd1
  have hmem : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), |C| * h < |d| / 2 := by
    have ht : Tendsto (fun h : ℝ ↦ |C| * h) (𝓝[>] (0 : ℝ)) (𝓝 (|C| * 0)) :=
      ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [mul_zero] at ht
    exact ht.eventually (Iio_mem_nhds (half_pos (abs_pos.mpr hd_ne)))
  obtain ⟨h, hh1, hh2⟩ := (hlim.and hmem).exists
  linarith

/-- **Necessary second-derivative condition for second-order accuracy of `nsfdStep`**:
under `ContDiffOn ℝ 2 f (Ici 0)`, `0 ≤ f 0`, `IsPosMulNegDecomp f fPos fNeg`, `α + β = 1`, `0 ≤ β`,
`0 ≤ φ h y` for all `h > 0` and `y ∈ [0, ∞)`, and `ContDiffOn ℝ 3 (fun h ↦ φ h y) (Ici 0)` with
`φ 0 y = 0` and `derivWithin (fun h ↦ φ h y) (Ici 0) 0 = 1` for `y ∈ [0, ∞)`, if
`nsfdStep fPos fNeg φ α β` is accurate of order `2` on `[0, ∞)`, then
`iteratedDerivWithin 2 (fun h ↦ φ h y₀) (Ici 0) 0 = derivWithin f (Ici 0) y₀ - 2 * β * fNeg y₀`
at every `y₀ ∈ [0, ∞)` with `f y₀ ≠ 0`. -/
theorem iteratedDerivWithin_two_eq_of_isOrderAccurateOn_two {f fPos fNeg : ℝ → ℝ}
    {φ : ℝ → ℝ → ℝ} {α β : ℝ} (hf : ContDiffOn ℝ 2 f (Ici 0)) (hf0 : 0 ≤ f 0)
    (hdec : IsPosMulNegDecomp f fPos fNeg) (hαβ : α + β = 1) (hβ : 0 ≤ β)
    (hφ_nn : ∀ h > 0, ∀ y ∈ Ici 0, 0 ≤ φ h y)
    (hφ_c3 : ∀ y ∈ Ici 0, ContDiffOn ℝ 3 (fun h ↦ φ h y) (Ici 0))
    (hφ_0 : ∀ y ∈ Ici 0, φ 0 y = 0)
    (hφ_d1 : ∀ y ∈ Ici 0, derivWithin (fun h ↦ φ h y) (Ici 0) 0 = 1)
    (hacc : IsOrderAccurateOn 2 f (nsfdStep fPos fNeg φ α β) (Ici 0))
    {y₀ : ℝ} (hy₀ : y₀ ∈ Ici 0) (hfy₀ : f y₀ ≠ 0) :
    iteratedDerivWithin 2 (fun h ↦ φ h y₀) (Ici 0) 0 =
      derivWithin f (Ici 0) y₀ - 2 * β * fNeg y₀ := by
  obtain ⟨δ, hδ, y, hy⟩ := exists_localForwardODESol_Ici_zero (hf.of_le (by norm_num)) hf0 hy₀
  have hy0_eq : y 0 = y₀ := hy.apply_zero
  have hy_sol : ODE.IsLocalForwardODESol f (Ici 0) (y 0) δ y := by rwa [hy0_eq]
  have hy_exp := taylor_two_localForwardODESol_Ici_zero hf hδ hy_sol ⟨le_rfl, hδ⟩
  have hstep_exp := nsfdStep_taylor_two hdec hαβ hβ hy₀ (fun h hh ↦ hφ_nn h hh y₀ hy₀)
    (hφ_c3 y₀ hy₀) (hφ_0 y₀ hy₀) (hφ_d1 y₀ hy₀)
  have hacc_0 := hacc δ hδ y hy_sol 0 ⟨le_rfl, hδ⟩
  rw [hy0_eq] at hy_exp hacc_0
  simp only [zero_add] at hy_exp hacc_0
  let d : ℝ := (derivWithin f (Ici 0) y₀ -
    (iteratedDerivWithin 2 (fun h ↦ φ h y₀) (Ici 0) 0 + 2 * β * fNeg y₀)) * f y₀
  have hd0 : d = 0 := eq_zero_of_mul_sq_isBigO_cube <| by
    have hdiff := hstep_exp.sub (hy_exp.sub hacc_0)
    refine hdiff.congr' (Eventually.of_forall fun h ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    dsimp [d]; ring
  have hfac := (mul_eq_zero.mp hd0).resolve_right hfy₀
  linarith

/-! ### 5. Combined Positivity, Elementary Stability, and Second-Order Accuracy (Theorem 2) -/

/-- **Combined positivity, elementary stability, and second-order accuracy of `nsfdStep`**:
if `ContDiffOn ℝ 2 f (Ici 0)`, `IsPosMulNegDecomp f fPos fNeg`, every equilibrium of `f` in
`[0, ∞)` is hyperbolic, `α + β = 1`, `α ≤ 0`, `0 ≤ β`, `φ h` is strictly positive and continuous on
`[0, ∞)` for `h > 0`, `h ↦ φ h y` is `C³` on `[0, ∞)` with `φ 0 y = 0`,
`derivWithin (fun h ↦ φ h y) (Ici 0) 0 = 1`, and
`iteratedDerivWithin 2 (fun h ↦ φ h y) (Ici 0) 0 = derivWithin f (Ici 0) y - 2 * β * fNeg y` for
`y ∈ [0, ∞)`, and `φ h yStar * (2 * β * fNeg yStar - derivWithin f (Ici 0) yStar) < 2` holds for
`h > 0` at every equilibrium `yStar ∈ [0, ∞)` with `derivWithin f (Ici 0) yStar < 0`, then
`nsfdStep fPos fNeg φ α β` is positivity-preserving, elementary stable relative to `[0, ∞)`, and
accurate of order `2` on `[0, ∞)`. -/
theorem nsfdStep_pos_elementaryStable_secondOrder {f fPos fNeg : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {α β : ℝ}
    (hf : ContDiffOn ℝ 2 f (Ici 0)) (hdec : IsPosMulNegDecomp f fPos fNeg)
    (hhyp : ∀ yStar ∈ Ici 0, f yStar = 0 → derivWithin f (Ici 0) yStar ≠ 0)
    (hαβ : α + β = 1) (hα : α ≤ 0) (hβ : 0 ≤ β)
    (hφ_pos : ∀ h > 0, ∀ y ∈ Ici 0, 0 < φ h y)
    (hφ_cont : ∀ h > 0, ContinuousOn (φ h) (Ici 0))
    (hφ_c3 : ∀ y ∈ Ici 0, ContDiffOn ℝ 3 (fun h ↦ φ h y) (Ici 0))
    (hφ_0 : ∀ y ∈ Ici 0, φ 0 y = 0)
    (hφ_d1 : ∀ y ∈ Ici 0, derivWithin (fun h ↦ φ h y) (Ici 0) 0 = 1)
    (hstab : ∀ h > 0, ∀ yStar ∈ Ici 0, f yStar = 0 → derivWithin f (Ici 0) yStar < 0 →
      φ h yStar * (2 * β * fNeg yStar - derivWithin f (Ici 0) yStar) < 2)
    (hφ_d2 : ∀ y ∈ Ici 0,
      iteratedDerivWithin 2 (fun h ↦ φ h y) (Ici 0) 0 = derivWithin f (Ici 0) y - 2 * β * fNeg y) :
    IsPositivityPreserving (nsfdStep fPos fNeg φ α β) ∧
      IsElementaryStableOn f (nsfdStep fPos fNeg φ α β) (Ici 0) ∧
      IsOrderAccurateOn 2 f (nsfdStep fPos fNeg φ α β) (Ici 0) :=
  ⟨isPositivityPreserving_nsfdStep hdec.pos_mem_nonnegCone hdec.neg_mem_nonposCone
      (fun h hh y hy ↦ (hφ_pos h hh y hy).le) hα hβ,
    isElementaryStableOn_nsfdStep hdec hhyp hαβ hα hβ hφ_pos hφ_cont hstab,
    isOrderAccurateOn_two_nsfdStep hf hdec hαβ hβ
      (fun h hh y hy ↦ (hφ_pos h hh y hy).le) hφ_c3 hφ_0 hφ_d1 hφ_d2⟩

end Papers.arxiv_2105_15196
