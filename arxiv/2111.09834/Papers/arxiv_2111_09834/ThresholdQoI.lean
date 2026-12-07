module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehanzeb Chaudhry, Don Estep, Trevor
   Giannini, Zachary Stevens, Simon Tavener, "Error estimation for the time to a threshold value
   in evolutionary partial differential equations", arXiv:2111.09834v3,
   https://arxiv.org/abs/2111.09834, DOI: https://doi.org/10.1007/s10543-023-00947-1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Time-to-Threshold Quantities of Interest and Linear Functional Evaluation

Formalization of the time-to-event quantity of interest (QoI), the time-dependent linear spatial
functional $G(u; t)$, the crossing time functional $H(u, \tau)$, the QoI error $e_Q$, and the
effectivity ratio $\rho_{\mathrm{eff}}$ from Chaudhry, Estep, Giannini, Stevens, and Tavener,
*Error estimation for the time to a threshold value in evolutionary partial differential equations*
(`PDE_NSQOI_BIT.tex`).

## Main declarations

* Linear functional QoI (`eq:G`):
  `linearQoI`, `linearQoI_def`, `linearQoI_eq_setIntegral`, `linearQoI_add`, `linearQoI_sub`,
  `linearQoI_smul`, `linearQoI_zero`, `continuousOn_linearQoI`, `hasDerivAt_linearQoI`.
* Crossing set and threshold time (`eq:defn_H`, `eq:QoI_time_to_event`):
  `crossingSet`, `crossingSet_def`, `mem_crossingSet_iff`, `bddBelow_crossingSet`,
  `thresholdTime`, `thresholdTime_def`, `tau_le_thresholdTime_of_nonempty`,
  `thresholdTime_le_T_of_nonempty`, `thresholdTime_le_of_mem`, `le_thresholdTime_of_nonempty`,
  `thresholdTime_mem_Icc_and_eq_of_continuousOn`,
  `thresholdTime_mem_crossingSet_of_continuousOn`,
  `nonempty_crossingSet_of_intermediate`, `thresholdTime_eq_of_mem_Ico`.
* QoI error and effectivity ratio (`def:t_t`, `def:t_c`, `eq:error`, `eq:effectivity`):
  `qoiError`, `qoiError_def`, `effectivityRatio`, `effectivityRatio_def`,
  `effectivityRatio_mul_qoiError`.
* Concrete multi-event `Lp` witness:
  `thresholdTime_multi_event_lp_witness`.

## Source correspondence

* `PDE_NSQOI_BIT.tex`:
  * Section 1, Eq. (3) (lines 88–95):
    `crossingSet`, `thresholdTime`, domain-guarded infimum bounds, continuity attainment,
    IVT existence, and multi-event invariance `thresholdTime_eq_of_mem_Ico` (lines 92–93).
  * Section 3, Eq. (9) (lines 166–170): `linearQoI` and `linearQoI_eq_setIntegral`.
  * Section 3, Eq. (13) (lines 170–186): `qoiError`, `effectivityRatio`,
    `effectivityRatio_mul_qoiError`.

## Formalization Notes

None. Note that `thresholdTime` uses Mathlib's totalized real `sInf` (`sInf ∅ = 0`) and
`effectivityRatio` uses real division (`ν / 0 = 0`); all bounds and attainment theorems include
explicit nonemptiness or nonvanishing hypotheses to guard against those defaults.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_09834

open MeasureTheory TopologicalSpace
open scoped InnerProductSpace

/-! ### 1. Time-Dependent Linear Spatial Functional `G(u; t)` -/

section LinearQoI

variable {E F : Type*} [TopologicalSpace E] [MeasurableSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {μ : Measure E} {Ω : Opens E}

/-- The time-dependent linear spatial functional `G(u; t) = (w, u(t))_{L^2(Ω)}` evaluated as
the real inner product in `Lp F 2 (μ.restrict Ω)`. -/
def linearQoI (w : Lp F 2 (μ.restrict Ω)) (u : ℝ → Lp F 2 (μ.restrict Ω)) (t : ℝ) : ℝ :=
  ⟪w, u t⟫_ℝ

/-- Definitional unfolding of `linearQoI`. -/
theorem linearQoI_def (w : Lp F 2 (μ.restrict Ω)) (u : ℝ → Lp F 2 (μ.restrict Ω)) (t : ℝ) :
    linearQoI w u t = ⟪w, u t⟫_ℝ := by rfl

/-- Set-integral representation of `linearQoI` over `Ω` via `L2.inner_def`. -/
theorem linearQoI_eq_setIntegral (w : Lp F 2 (μ.restrict Ω))
    (u : ℝ → Lp F 2 (μ.restrict Ω)) (t : ℝ) :
    linearQoI w u t = ∫ x in Ω, ⟪w x, u t x⟫_ℝ ∂μ := by
  rw [linearQoI_def, MeasureTheory.L2.inner_def]

/-- Additivity of `linearQoI` in the trajectory `u`. -/
@[simp, grind =]
theorem linearQoI_add {w : Lp F 2 (μ.restrict Ω)} {u v : ℝ → Lp F 2 (μ.restrict Ω)} {t : ℝ} :
    linearQoI w (u + v) t = linearQoI w u t + linearQoI w v t := by
  simp only [linearQoI_def, Pi.add_apply, inner_add_right]

/-- Linearity with respect to subtraction of trajectories `u - v`. -/
@[simp, grind =]
theorem linearQoI_sub {w : Lp F 2 (μ.restrict Ω)} {u v : ℝ → Lp F 2 (μ.restrict Ω)} {t : ℝ} :
    linearQoI w (u - v) t = linearQoI w u t - linearQoI w v t := by
  simp only [linearQoI_def, Pi.sub_apply, inner_sub_right]

/-- Scalar homogeneity of `linearQoI` in the trajectory `u`. -/
@[simp, grind =]
theorem linearQoI_smul {w : Lp F 2 (μ.restrict Ω)} {c : ℝ}
    {u : ℝ → Lp F 2 (μ.restrict Ω)} {t : ℝ} :
    linearQoI w (c • u) t = c * linearQoI w u t := by
  simp only [linearQoI_def, Pi.smul_apply, inner_smul_right]

/-- Evaluation of `linearQoI` on the zero trajectory vanishes identically. -/
@[simp, grind =]
theorem linearQoI_zero {w : Lp F 2 (μ.restrict Ω)} {t : ℝ} :
    linearQoI w 0 t = 0 := by
  simp only [linearQoI_def, Pi.zero_apply, inner_zero_right]

/-- Continuity on `s ⊆ ℝ` of `t ↦ linearQoI w u t` whenever `u` is continuous on `s`. -/
theorem continuousOn_linearQoI (w : Lp F 2 (μ.restrict Ω))
    {u : ℝ → Lp F 2 (μ.restrict Ω)} {s : Set ℝ} (hu : ContinuousOn u s) :
    ContinuousOn (linearQoI w u) s := by
  have hfn : linearQoI w u = fun t ↦ ⟪w, u t⟫_ℝ := funext (linearQoI_def w u)
  rw [hfn]
  exact continuousOn_const.inner hu

/-- Time derivative of `t ↦ linearQoI w u t` at `t` when `u` has derivative `u'` at `t`. -/
theorem hasDerivAt_linearQoI (w : Lp F 2 (μ.restrict Ω))
    {u : ℝ → Lp F 2 (μ.restrict Ω)} {u' : Lp F 2 (μ.restrict Ω)} {t : ℝ}
    (hu : HasDerivAt u u' t) :
    HasDerivAt (linearQoI w u) ⟪w, u'⟫_ℝ t := by
  have hfn : linearQoI w u = fun s ↦ ⟪w, u s⟫_ℝ := funext (linearQoI_def w u)
  rw [hfn]
  have h := (hasDerivAt_const t w).inner ℝ hu
  simpa only [inner_zero_left, add_zero] using h

end LinearQoI

/-! ### 2. Crossing Set and Time-to-Threshold QoI `H(u, τ)` -/

section ThresholdTime

variable {V : Type*}

/-- The set of times `t ∈ (τ, T]` at which `G u t = R`. -/
def crossingSet (G : (ℝ → V) → ℝ → ℝ) (u : ℝ → V) (R τ T : ℝ) : Set ℝ :=
  {t ∈ Set.Ioc τ T | G u t = R}

/-- Definitional unfolding of `crossingSet`. -/
theorem crossingSet_def (G : (ℝ → V) → ℝ → ℝ) (u : ℝ → V) (R τ T : ℝ) :
    crossingSet G u R τ T = {t ∈ Set.Ioc τ T | G u t = R} := by rfl

/-- Membership characterization for `crossingSet`. -/
@[simp, grind =]
theorem mem_crossingSet_iff (G : (ℝ → V) → ℝ → ℝ) (u : ℝ → V) (R τ T t : ℝ) :
    t ∈ crossingSet G u R τ T ↔ τ < t ∧ t ≤ T ∧ G u t = R := by
  simp only [crossingSet_def, Set.mem_ofPred_eq, Set.mem_Ioc, and_assoc]

/-- `crossingSet G u R τ T` is bounded below by `τ`. -/
theorem bddBelow_crossingSet (G : (ℝ → V) → ℝ → ℝ) (u : ℝ → V) (R τ T : ℝ) :
    BddBelow (crossingSet G u R τ T) :=
  ⟨τ, fun _ ht ↦ ((mem_crossingSet_iff G u R τ T _).mp ht).1.le⟩

/-- The first crossing time `H(u, τ) = inf {t ∈ (τ, T] | G(u; t) = R}`. Note that on `ℝ`,
`sInf ∅ = 0`; domain lemmas require `(crossingSet G u R τ T).Nonempty`. -/
def thresholdTime (G : (ℝ → V) → ℝ → ℝ) (u : ℝ → V) (R τ T : ℝ) : ℝ :=
  sInf (crossingSet G u R τ T)

/-- Definitional unfolding of `thresholdTime`. -/
theorem thresholdTime_def (G : (ℝ → V) → ℝ → ℝ) (u : ℝ → V) (R τ T : ℝ) :
    thresholdTime G u R τ T = sInf (crossingSet G u R τ T) := by rfl

/-- Lower bound `τ ≤ H(u, τ)` whenever `crossingSet G u R τ T` is nonempty. -/
theorem tau_le_thresholdTime_of_nonempty {G : (ℝ → V) → ℝ → ℝ} {u : ℝ → V} {R τ T : ℝ}
    (hne : (crossingSet G u R τ T).Nonempty) :
    τ ≤ thresholdTime G u R τ T := by
  rw [thresholdTime_def]
  exact le_csInf hne fun _ ht ↦ ((mem_crossingSet_iff G u R τ T _).mp ht).1.le

/-- Upper bound `H(u, τ) ≤ T` whenever `crossingSet G u R τ T` is nonempty. -/
theorem thresholdTime_le_T_of_nonempty {G : (ℝ → V) → ℝ → ℝ} {u : ℝ → V} {R τ T : ℝ}
    (hne : (crossingSet G u R τ T).Nonempty) :
    thresholdTime G u R τ T ≤ T := by
  rcases hne with ⟨t, ht⟩
  rw [thresholdTime_def]
  exact (csInf_le (bddBelow_crossingSet G u R τ T) ht).trans
    ((mem_crossingSet_iff G u R τ T t).mp ht).2.1

/-- `H(u, τ) ≤ t` for any crossing time `t ∈ crossingSet G u R τ T`. -/
theorem thresholdTime_le_of_mem {G : (ℝ → V) → ℝ → ℝ} {u : ℝ → V} {R τ T t : ℝ}
    (ht : t ∈ crossingSet G u R τ T) :
    thresholdTime G u R τ T ≤ t := by
  rw [thresholdTime_def]
  exact csInf_le (bddBelow_crossingSet G u R τ T) ht

/-- General lower bound `s ≤ H(u, τ)` when `crossingSet G u R τ T` is nonempty and bounded below
by `s`. -/
theorem le_thresholdTime_of_nonempty {G : (ℝ → V) → ℝ → ℝ} {u : ℝ → V} {R τ T s : ℝ}
    (hne : (crossingSet G u R τ T).Nonempty) (hs : ∀ t ∈ crossingSet G u R τ T, s ≤ t) :
    s ≤ thresholdTime G u R τ T := by
  rw [thresholdTime_def]
  exact le_csInf hne hs

/-- If `G u` is continuous on `[τ, T]` and `crossingSet G u R τ T` is nonempty, then
`thresholdTime G u R τ T ∈ [τ, T]` and `G u (thresholdTime G u R τ T) = R`. -/
theorem thresholdTime_mem_Icc_and_eq_of_continuousOn {G : (ℝ → V) → ℝ → ℝ} {u : ℝ → V}
    {R τ T : ℝ} (hcont : ContinuousOn (G u) (Set.Icc τ T))
    (hne : (crossingSet G u R τ T).Nonempty) :
    thresholdTime G u R τ T ∈ Set.Icc τ T ∧ G u (thresholdTime G u R τ T) = R := by
  have hclosed : IsClosed (Set.Icc τ T ∩ G u ⁻¹' {R}) :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hsub : crossingSet G u R τ T ⊆ Set.Icc τ T ∩ G u ⁻¹' {R} := fun t ht ↦ by
    rcases (mem_crossingSet_iff G u R τ T t).mp ht with ⟨hτ, hT, hG⟩
    exact ⟨⟨hτ.le, hT⟩, hG⟩
  have hmem_cl : thresholdTime G u R τ T ∈ closure (crossingSet G u R τ T) := by
    rw [thresholdTime_def]
    exact csInf_mem_closure hne (bddBelow_crossingSet G u R τ T)
  exact hclosed.closure_subset_iff.mpr hsub hmem_cl

/-- If `G u` is continuous on `[τ, T]`, `crossingSet G u R τ T` is nonempty, and `G u τ ≠ R`,
then `thresholdTime G u R τ T` itself belongs to `crossingSet G u R τ T` (in particular,
`τ < thresholdTime G u R τ T ≤ T` and `G u (thresholdTime G u R τ T) = R`). -/
theorem thresholdTime_mem_crossingSet_of_continuousOn {G : (ℝ → V) → ℝ → ℝ} {u : ℝ → V}
    {R τ T : ℝ} (hcont : ContinuousOn (G u) (Set.Icc τ T))
    (hne : (crossingSet G u R τ T).Nonempty) (hτ : G u τ ≠ R) :
    thresholdTime G u R τ T ∈ crossingSet G u R τ T := by
  rcases thresholdTime_mem_Icc_and_eq_of_continuousOn hcont hne with ⟨hIcc, hG⟩
  have hne_tau : thresholdTime G u R τ T ≠ τ := fun heq ↦ by
    rw [heq] at hG
    exact hτ hG
  exact (mem_crossingSet_iff G u R τ T _).mpr
    ⟨lt_of_le_of_ne hIcc.1 hne_tau.symm, hIcc.2, hG⟩

/-- Intermediate-value existence of a crossing time on `(τ, T]` assuming `τ < T`, continuity of
`G u` on `[τ, T]`, `G u τ ≠ R`, and that `R` lies between `G u τ` and `G u T`. -/
theorem nonempty_crossingSet_of_intermediate {G : (ℝ → V) → ℝ → ℝ} {u : ℝ → V} {R τ T : ℝ}
    (hτT : τ < T) (hcont : ContinuousOn (G u) (Set.Icc τ T)) (hτ : G u τ ≠ R)
    (hbetween : (G u τ ≤ R ∧ R ≤ G u T) ∨ (G u T ≤ R ∧ R ≤ G u τ)) :
    (crossingSet G u R τ T).Nonempty := by
  have hex : ∃ t ∈ Set.Icc τ T, G u t = R := by
    rcases hbetween with h | h
    · exact intermediate_value_Icc hτT.le hcont h
    · exact intermediate_value_Icc' hτT.le hcont h
  rcases hex with ⟨t, htIcc, hGt⟩
  have hne : t ≠ τ := fun heq ↦ by
    rw [heq] at hGt
    exact hτ hGt
  exact ⟨t, (mem_crossingSet_iff G u R τ T t).mpr
    ⟨lt_of_le_of_ne htIcc.1 hne.symm, htIcc.2, hGt⟩⟩

/-- Multi-event shift invariance: if `t₂` is the threshold time starting from `t₁` and belongs to
`crossingSet G u R t₁ T`, then for every `τ ∈ [t₁, t₂)`, the threshold time starting from `τ`
still equals `t₂`. -/
theorem thresholdTime_eq_of_mem_Ico {G : (ℝ → V) → ℝ → ℝ} {u : ℝ → V} {R t₁ t₂ τ T : ℝ}
    (ht₁τ : t₁ ≤ τ) (hτt₂ : τ < t₂) (ht₂_eq : t₂ = thresholdTime G u R t₁ T)
    (ht₂_mem : t₂ ∈ crossingSet G u R t₁ T) :
    thresholdTime G u R τ T = t₂ := by
  rcases (mem_crossingSet_iff G u R t₁ T t₂).mp ht₂_mem with ⟨_, ht₂T, hGt₂⟩
  have ht₂_tau : t₂ ∈ crossingSet G u R τ T :=
    (mem_crossingSet_iff G u R τ T t₂).mpr ⟨hτt₂, ht₂T, hGt₂⟩
  refine le_antisymm (thresholdTime_le_of_mem ht₂_tau) ?_
  refine le_thresholdTime_of_nonempty ⟨t₂, ht₂_tau⟩ fun t ht ↦ ?_
  rcases (mem_crossingSet_iff G u R τ T t).mp ht with ⟨hτt, htT, hGt⟩
  have ht_t₁ : t ∈ crossingSet G u R t₁ T :=
    (mem_crossingSet_iff G u R t₁ T t).mpr ⟨lt_of_le_of_lt ht₁τ hτt, htT, hGt⟩
  rw [ht₂_eq]
  exact thresholdTime_le_of_mem ht_t₁

end ThresholdTime

/-! ### 3. QoI Error `e_Q` and Effectivity Ratio `ρ_eff` -/

section ErrorMetrics

/-- Error in the time-to-event quantity of interest: `e_Q = t_t - t_c`. -/
def qoiError (t_t t_c : ℝ) : ℝ :=
  t_t - t_c

/-- Definitional unfolding of `qoiError`. -/
theorem qoiError_def (t_t t_c : ℝ) : qoiError t_t t_c = t_t - t_c := by rfl

/-- Effectivity ratio of a computable error estimate `ν` relative to the true error `e_Q`:
`ρ_eff = ν / e_Q`. Note that real division satisfies `ν / 0 = 0`; use `he : e_Q ≠ 0` when
inverting. -/
def effectivityRatio (ν e_Q : ℝ) : ℝ :=
  ν / e_Q

/-- Definitional unfolding of `effectivityRatio`. -/
theorem effectivityRatio_def (ν e_Q : ℝ) : effectivityRatio ν e_Q = ν / e_Q := by rfl

/-- Multiplying the effectivity ratio by a nonzero QoI error `e_Q` recovers the estimator `ν`. -/
theorem effectivityRatio_mul_qoiError {ν e_Q : ℝ} (he : e_Q ≠ 0) :
    effectivityRatio ν e_Q * e_Q = ν := by
  rw [effectivityRatio_def, div_mul_cancel₀ _ he]

end ErrorMetrics

/-! ### 4. Concrete Multi-Event `Lp` Witness -/

section Witness

/-- Concrete multi-event `Lp` witness on `Ω = (0, 1)` with constant weight `w = 1`,
trajectory `u t = (Real.sin t) • w` on `[0, π]`, and threshold `R = 1 / 2`: the first crossing
occurs at `π / 6`, the second crossing occurs at `5 * π / 6`, and `H(u, τ) = 5 * π / 6` for
every `τ ∈ [π / 6, 5 * π / 6)`. -/
theorem thresholdTime_multi_event_lp_witness :
    let Ω : Opens ℝ := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
    let w : Lp ℝ 2 (volume.restrict (Ω : Set ℝ)) :=
      Lp.const 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) (1 : ℝ)
    let u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set ℝ)) := fun t ↦ (Real.sin t) • w
    thresholdTime (linearQoI w) u (1 / 2) 0 Real.pi = Real.pi / 6 ∧
      thresholdTime (linearQoI w) u (1 / 2) (Real.pi / 6) Real.pi = 5 * Real.pi / 6 ∧
      ∀ τ ∈ Set.Ico (Real.pi / 6) (5 * Real.pi / 6),
        thresholdTime (linearQoI w) u (1 / 2) τ Real.pi = 5 * Real.pi / 6 := by
  intro Ω w u
  have hw_sq : ⟪w, w⟫_ℝ = 1 := by
    have hconst : w =
        indicatorConstLp 2 MeasurableSet.univ
          (measure_ne_top (volume.restrict (Set.Ioo (0 : ℝ) 1)) _) (1 : ℝ) := by
      simpa only [w] using
        (indicatorConstLp_univ (p := 2)
          (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) (1 : ℝ)).symm
    rw [hconst, MeasureTheory.L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
      MeasurableSet.univ MeasurableSet.univ]
    simp only [Set.inter_self, Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioo,
      sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]
  have hG : ∀ t : ℝ, linearQoI w u t = Real.sin t := fun t ↦ by
    rw [linearQoI_def]
    change ⟪w, (Real.sin t) • w⟫_ℝ = Real.sin t
    rw [inner_smul_right, hw_sq, mul_one]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hmem1 : Real.pi / 6 ∈ crossingSet (linearQoI w) u (1 / 2) 0 Real.pi := by
    refine (mem_crossingSet_iff (linearQoI w) u (1 / 2) 0 Real.pi (Real.pi / 6)).mpr ?_
    refine ⟨by linarith, by linarith, ?_⟩
    rw [hG, Real.sin_pi_div_six]
  have hmem2 :
      5 * Real.pi / 6 ∈ crossingSet (linearQoI w) u (1 / 2) (Real.pi / 6) Real.pi := by
    refine (mem_crossingSet_iff (linearQoI w) u (1 / 2)
      (Real.pi / 6) Real.pi (5 * Real.pi / 6)).mpr ?_
    refine ⟨by linarith, by linarith, ?_⟩
    have harg : (5 * Real.pi / 6 : ℝ) = Real.pi - Real.pi / 6 := by ring
    rw [hG, harg, Real.sin_pi_sub, Real.sin_pi_div_six]
  have hroots : ∀ t : ℝ, t ∈ Set.Ioc 0 Real.pi → Real.sin t = 1 / 2 →
      t = Real.pi / 6 ∨ t = 5 * Real.pi / 6 := by
    intro t ht hsin
    rcases le_or_gt t (Real.pi / 2) with hle | hgt
    · left
      exact Real.injOn_sin ⟨by linarith [ht.1], hle⟩
        ⟨by linarith, by linarith⟩ (by rw [hsin, Real.sin_pi_div_six])
    · right
      have hsub : Real.pi - t = Real.pi / 6 :=
        Real.injOn_sin ⟨by linarith [ht.2], by linarith⟩
          ⟨by linarith, by linarith⟩
          (by rw [Real.sin_pi_sub, hsin, Real.sin_pi_div_six])
      linarith
  have h1 : thresholdTime (linearQoI w) u (1 / 2) 0 Real.pi = Real.pi / 6 := by
    refine le_antisymm (thresholdTime_le_of_mem hmem1) ?_
    refine le_thresholdTime_of_nonempty ⟨Real.pi / 6, hmem1⟩ fun t ht ↦ ?_
    rcases (mem_crossingSet_iff (linearQoI w) u (1 / 2) 0 Real.pi t).mp ht with ⟨ht0, htpi, hGt⟩
    rw [hG] at hGt
    rcases hroots t ⟨ht0, htpi⟩ hGt with rfl | rfl <;> linarith
  have h2 : thresholdTime (linearQoI w) u (1 / 2) (Real.pi / 6) Real.pi = 5 * Real.pi / 6 := by
    refine le_antisymm (thresholdTime_le_of_mem hmem2) ?_
    refine le_thresholdTime_of_nonempty ⟨5 * Real.pi / 6, hmem2⟩ fun t ht ↦ ?_
    rcases (mem_crossingSet_iff (linearQoI w) u (1 / 2) (Real.pi / 6) Real.pi t).mp ht with
      ⟨ht1, htpi, hGt⟩
    rw [hG] at hGt
    rcases hroots t ⟨by linarith, htpi⟩ hGt with rfl | rfl
    · exact False.elim (lt_irrefl _ ht1)
    · exact le_rfl
  refine ⟨h1, h2, fun τ hτ ↦ ?_⟩
  exact thresholdTime_eq_of_mem_Ico hτ.1 hτ.2 h2.symm hmem2

end Witness

end Papers.arxiv_2111_09834

end
