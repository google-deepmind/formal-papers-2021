module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro F. da Silva Júnior, "On the
   Integrability of Pfaffian Forms on ${\mathbb R}^{n}$", arXiv:2110.08337 (v3),
   https://arxiv.org/abs/2110.08337. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_08337.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Pfaff Equations, Horizontal Solution Curves, Reachability, and Carathéodory Inaccessibility

This module formalizes `C¹` horizontal solution curves of Pfaff equations `δξ = 0`, the horizontal
reachability equivalence relation (via smooth Hermite reparametrization and concatenation), exact
and integrable Pfaff equations and constancy of potentials along solution curves, and Carathéodory's
local and ambient horizontal-inaccessibility predicates on open subsets of `ℝⁿ`, under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2110.08337».IsPfaffSolutionCurve` / `pfaffEquationSolutions`: `C¹` horizontal
  solution paths of `δξ = 0` inside `M ⊆ ℝⁿ`.
* `Papers.«arxiv-2110.08337».IsPfaffReachable`: horizontal reachability between points in `M`,
  together with `isPfaffReachable_refl`, `IsPfaffReachable.symm`, `IsPfaffReachable.trans`, and
  `isPfaffReachable_iff_exists_contDiffOn_Icc`.
* `Papers.«arxiv-2110.08337».IsExactPfaffEquationOn` / `IsIntegrablePfaffEquationOn`: exact and
  integrable Pfaff equations and constancy of potentials (`integrable_constant_on_pfaffSolution`,
  `exact_constant_on_pfaffSolution`).
* `Papers.«arxiv-2110.08337».HasCaratheodoryInaccessibilityOn` /
  `HasAmbientCaratheodoryInaccessibilityOn`: Carathéodory horizontal-inaccessibility predicates.

## Source correspondence

* `arXiv:2110.08337v3`, Definition 1.3 (`main.tex:90-94`):
  `IsPfaffSolutionCurve`, `pfaffEquationSolutions`, `IsPfaffReachable`.
* `arXiv:2110.08337v3`, Definition 1.4 (`main.tex:98-103`):
  `IsExactPfaffEquationOn`, `IsIntegrablePfaffEquationOn`, `exact_constant_on_pfaffSolution`,
  `integrable_constant_on_pfaffSolution`.
* `arXiv:2110.08337v3`, Theorem 4 (`main.tex:376-377`, predicates):
  `HasCaratheodoryInaccessibilityOn`, `HasAmbientCaratheodoryInaccessibilityOn`.
-/

public section

namespace Papers.arxiv_2110_08337

open Set
open scoped Topology

/-! ### Pfaff equations, horizontal solution curves, and reachability -/

/-- A `C¹` curve `γ : ℝ → ℝⁿ` solves the Pfaff equation `δξ = 0` inside `M` on `[0, 1]` if `γ`
maps `[0, 1]` into `M` and `ω(γ(t))(γ'(t)) = 0` for all `t ∈ [0, 1]`. -/
def IsPfaffSolutionCurve {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (M : Set (EuclideanSpace ℝ (Fin n)))
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContDiff ℝ 1 γ ∧ (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ M) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ω (γ t) (fun _ ↦ deriv γ t) = 0

@[simp]
theorem isPfaffSolutionCurve_iff {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (M : Set (EuclideanSpace ℝ (Fin n)))
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsPfaffSolutionCurve ω M γ ↔
      ContDiff ℝ 1 γ ∧ (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ M) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ω (γ t) (fun _ ↦ deriv γ t) = 0 := by
  rfl

/-- The set of `C¹` solution paths on `[0, 1]` of the Pfaff equation `δξ = 0` in `M`. -/
def pfaffEquationSolutions {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (M : Set (EuclideanSpace ℝ (Fin n))) :
    Set (ℝ → EuclideanSpace ℝ (Fin n)) :=
  {γ | IsPfaffSolutionCurve ω M γ}

theorem pfaffEquationSolutions_def {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (M : Set (EuclideanSpace ℝ (Fin n))) :
    pfaffEquationSolutions ω M = {γ | IsPfaffSolutionCurve ω M γ} := by
  rfl

@[simp]
theorem mem_pfaffEquationSolutions_iff {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (M : Set (EuclideanSpace ℝ (Fin n)))
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    γ ∈ pfaffEquationSolutions ω M ↔ IsPfaffSolutionCurve ω M γ := by
  rfl

/-- Coordinate form `∑ i, F_i(γ(t)) γ'_i(t) = 0` of the Pfaff equation along a curve. -/
theorem isPfaffSolutionCurve_iff_sum_components {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {M : Set (EuclideanSpace ℝ (Fin n))}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsPfaffSolutionCurve ω M γ ↔
      ContDiff ℝ 1 γ ∧ (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ M) ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          ∑ i : Fin n, pfaffianComponent ω i (γ t) * (deriv γ t i) = 0 := by
  simp only [isPfaffSolutionCurve_iff, oneForm_apply_eq_sum_pfaffianComponent]

/-- Point `q` is reachable from `p` inside `M` by a solution curve of `δξ = 0` if there exists a
`C¹` Pfaff solution curve `γ` in `M` with `γ 0 = p` and `γ 1 = q`. -/
def IsPfaffReachable {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (M : Set (EuclideanSpace ℝ (Fin n)))
    (p q : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
    IsPfaffSolutionCurve ω M γ ∧ γ 0 = p ∧ γ 1 = q

@[simp]
theorem isPfaffReachable_iff {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (M : Set (EuclideanSpace ℝ (Fin n)))
    (p q : EuclideanSpace ℝ (Fin n)) :
    IsPfaffReachable ω M p q ↔
      ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
        IsPfaffSolutionCurve ω M γ ∧ γ 0 = p ∧ γ 1 = q := by
  rfl

/-- Cubic Hermite transition `s ↦ 3 u² - 2 u³` with `u = max 0 (min 1 s)`, globally `C¹` on `ℝ`
with vanishing derivative outside `(0, 1)`. -/
private noncomputable def smoothStep (s : ℝ) : ℝ :=
  3 * (max 0 (min 1 s)) ^ 2 - 2 * (max 0 (min 1 s)) ^ 3

private theorem smoothStep_of_le_zero {s : ℝ} (hs : s ≤ 0) : smoothStep s = 0 := by
  have hm : max (0 : ℝ) (min 1 s) = 0 := max_eq_left (le_trans (min_le_right 1 s) hs)
  simp [smoothStep, hm]

private theorem smoothStep_of_ge_one {s : ℝ} (hs : 1 ≤ s) : smoothStep s = 1 := by
  have hm : max (0 : ℝ) (min 1 s) = 1 := by
    rw [min_eq_left hs, max_eq_right zero_le_one]
  rw [smoothStep, hm]
  norm_num

private theorem smoothStep_of_mem_Icc {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    smoothStep s = 3 * s ^ 2 - 2 * s ^ 3 := by
  have hm : max (0 : ℝ) (min 1 s) = s := by
    rw [min_eq_right hs1, max_eq_right hs0]
  rw [smoothStep, hm]

private theorem smoothStep_mem_Icc (s : ℝ) : smoothStep s ∈ Icc (0 : ℝ) 1 := by
  have hu0 : 0 ≤ max (0 : ℝ) (min 1 s) := le_max_left _ _
  have hu1 : max (0 : ℝ) (min 1 s) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  refine ⟨?_, ?_⟩
  · dsimp [smoothStep]
    nlinarith [sq_nonneg (max (0 : ℝ) (min 1 s))]
  · dsimp [smoothStep]
    nlinarith [sq_nonneg (max (0 : ℝ) (min 1 s) - 1)]

private noncomputable def smoothStepDeriv (s : ℝ) : ℝ :=
  6 * max 0 (min 1 s) * (1 - max 0 (min 1 s))

private theorem continuous_smoothStepDeriv : Continuous smoothStepDeriv := by
  unfold smoothStepDeriv
  fun_prop

private theorem smoothStepDeriv_of_le_zero {s : ℝ} (hs : s ≤ 0) : smoothStepDeriv s = 0 := by
  have hm : max (0 : ℝ) (min 1 s) = 0 := max_eq_left (le_trans (min_le_right 1 s) hs)
  simp [smoothStepDeriv, hm]

private theorem smoothStepDeriv_of_ge_one {s : ℝ} (hs : 1 ≤ s) : smoothStepDeriv s = 0 := by
  have hm : max (0 : ℝ) (min 1 s) = 1 := by
    rw [min_eq_left hs, max_eq_right zero_le_one]
  simp [smoothStepDeriv, hm]

private theorem smoothStepDeriv_of_mem_Icc {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    smoothStepDeriv s = 6 * s - 6 * s ^ 2 := by
  have hm : max (0 : ℝ) (min 1 s) = s := by
    rw [min_eq_right hs1, max_eq_right hs0]
  rw [smoothStepDeriv, hm]
  ring

private theorem hasDerivAt_smoothStep (s : ℝ) : HasDerivAt smoothStep (smoothStepDeriv s) s := by
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · have hEq : smoothStep =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hs0] with t ht
      exact smoothStep_of_le_zero (le_of_lt ht)
    rw [smoothStepDeriv_of_le_zero (le_of_lt hs0)]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hEq
  · rw [smoothStepDeriv_of_le_zero le_rfl, hasDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hδ : 0 < min (1 : ℝ) (c / 3) := by positivity
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    have hh1 : h ≤ 1 := by linarith [lt_of_lt_of_le hh (min_le_left _ _), le_abs_self h]
    have hhc : |h| < c / 3 := lt_of_lt_of_le hh (min_le_right _ _)
    rw [zero_add, smoothStep_of_le_zero le_rfl, smul_zero, sub_zero, sub_zero,
      Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hh0 : h ≤ 0
    · rw [smoothStep_of_le_zero hh0, abs_zero]
      positivity
    · push Not at hh0
      rw [smoothStep_of_mem_Icc (le_of_lt hh0) hh1]
      have hpos : 0 ≤ 3 * h ^ 2 - 2 * h ^ 3 := by nlinarith
      have hle : 3 * h ^ 2 - 2 * h ^ 3 ≤ 3 * h ^ 2 := by nlinarith [pow_pos hh0 3]
      rw [abs_of_nonneg hpos, abs_of_pos hh0] at *
      nlinarith
  · rcases lt_trichotomy s 1 with hs1 | rfl | hs1
    · have hEq : smoothStep =ᶠ[𝓝 s] fun t ↦ 3 * t ^ 2 - 2 * t ^ 3 := by
        filter_upwards [Ioo_mem_nhds hs0 hs1] with t ht
        exact smoothStep_of_mem_Icc (le_of_lt ht.1) (le_of_lt ht.2)
      rw [smoothStepDeriv_of_mem_Icc (le_of_lt hs0) (le_of_lt hs1)]
      have hp : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2 - 2 * t ^ 3) (6 * s - 6 * s ^ 2) s := by
        convert ((hasDerivAt_pow 2 s).const_mul 3).sub ((hasDerivAt_pow 3 s).const_mul 2) using 1
        ring
      exact hp.congr_of_eventuallyEq hEq
    · rw [smoothStepDeriv_of_ge_one le_rfl, hasDerivAt_iff_isLittleO_nhds_zero]
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      have hδ : 0 < min (1 / 2 : ℝ) (c / 5) := by positivity
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
      simp only [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
      have hhhalf : |h| < 1 / 2 := lt_of_lt_of_le hh (min_le_left _ _)
      have hhc : |h| < c / 5 := lt_of_lt_of_le hh (min_le_right _ _)
      rw [smoothStep_of_ge_one le_rfl, smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hh0 : 0 ≤ h
      · rw [smoothStep_of_ge_one (by linarith), sub_self, abs_zero]
        positivity
      · push Not at hh0
        have hpos : 0 ≤ 1 + h := by linarith [neg_lt_of_abs_lt hhhalf]
        have hle1 : 1 + h ≤ 1 := by linarith
        rw [smoothStep_of_mem_Icc hpos hle1]
        have hid : 3 * (1 + h) ^ 2 - 2 * (1 + h) ^ 3 - 1 = -h ^ 2 * (3 + 2 * h) := by ring
        rw [hid]
        have h32 : 0 ≤ 3 + 2 * h := by linarith [neg_lt_of_abs_lt hhhalf]
        have h32le : 3 + 2 * h ≤ 5 := by linarith
        have habs : |-h ^ 2 * (3 + 2 * h)| = h ^ 2 * (3 + 2 * h) := by
          rw [neg_mul, abs_neg, abs_of_nonneg (mul_nonneg (sq_nonneg h) h32)]
        rw [habs]
        have habsh : |h| = -h := abs_of_neg hh0
        nlinarith [sq_nonneg h]
    · have hEq : smoothStep =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hs1] with t ht
        exact smoothStep_of_ge_one (le_of_lt ht)
      rw [smoothStepDeriv_of_ge_one (le_of_lt hs1)]
      exact (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hEq

private theorem contDiff_smoothStep : ContDiff ℝ 1 smoothStep :=
  contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hasDerivAt_smoothStep s).differentiableAt, by
    have hEq : deriv smoothStep = smoothStepDeriv := funext fun s ↦ (hasDerivAt_smoothStep s).deriv
    rw [hEq]
    exact continuous_smoothStepDeriv⟩

private theorem oneForm_apply_zero_vec {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ω x (fun _ ↦ 0) = 0 := by
  rw [oneForm_apply_eq_sum_pfaffianComponent]
  simp

private theorem oneForm_apply_neg_vec {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
    ω x (fun _ ↦ -v) = -ω x (fun _ ↦ v) := by
  rw [oneForm_apply_eq_sum_pfaffianComponent, oneForm_apply_eq_sum_pfaffianComponent,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

private theorem oneForm_apply_smul_vec {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (c : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ω x (fun _ ↦ c • v) = c * ω x (fun _ ↦ v) := by
  rw [oneForm_apply_eq_sum_pfaffianComponent, oneForm_apply_eq_sum_pfaffianComponent,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_left_comm]

/-- Any curve `γ` that is `C¹` on `[a, b]` (`a < b`) and satisfies the Pfaff equation with
`derivWithin` reparametrizes to a globally `C¹` `IsPfaffSolutionCurve` on `[0, 1]`. -/
theorem isPfaffReachable_of_contDiffOn_Icc {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {M : Set (EuclideanSpace ℝ (Fin n))}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ} (hab : a < b)
    (hγ : ContDiffOn ℝ 1 γ (Icc a b))
    (hM : ∀ t ∈ Icc a b, γ t ∈ M)
    (hω : ∀ t ∈ Icc a b, ω (γ t) (fun _ ↦ derivWithin γ (Icc a b) t) = 0) :
    IsPfaffReachable ω M (γ a) (γ b) := by
  let φ : ℝ → ℝ := fun s ↦ (1 - smoothStep s) * a + smoothStep s * b
  have hφ_mem : ∀ s : ℝ, φ s ∈ Icc a b := by
    intro s
    have hs := smoothStep_mem_Icc s
    refine ⟨?_, ?_⟩ <;> nlinarith [hs.1, hs.2, hab]
  have hφ_c1 : ContDiff ℝ 1 φ :=
    ((contDiff_const.sub contDiff_smoothStep).mul contDiff_const).add
      (contDiff_smoothStep.mul contDiff_const)
  have hcomp_on : ContDiffOn ℝ 1 (γ ∘ φ) univ :=
    hγ.comp hφ_c1.contDiffOn fun s _ ↦ hφ_mem s
  refine ⟨γ ∘ φ, ⟨contDiffOn_univ.mp hcomp_on, fun s _ ↦ hM (φ s) (hφ_mem s), ?_⟩, ?_, ?_⟩
  · intro s _
    have hdγ : HasDerivWithinAt γ (derivWithin γ (Icc a b) (φ s)) (Icc a b) (φ s) :=
      (hγ.differentiableOn (by simp) (φ s) (hφ_mem s)).hasDerivWithinAt
    have hdφ : HasDerivAt φ ((b - a) * smoothStepDeriv s) s := by
      have h1 := hasDerivAt_smoothStep s
      convert (((hasDerivAt_const s (1 : ℝ)).sub h1).mul_const a).add (h1.mul_const b) using 1
      ring
    have hdc : HasDerivAt (γ ∘ φ) (((b - a) * smoothStepDeriv s) •
        derivWithin γ (Icc a b) (φ s)) s :=
      hdγ.scomp_hasDerivAt s hdφ hφ_mem
    rw [hdc.deriv, oneForm_apply_smul_vec]
    dsimp only [Function.comp_apply]
    rw [hω (φ s) (hφ_mem s), mul_zero]
  · simp [φ, smoothStep_of_le_zero le_rfl]
  · simp [φ, smoothStep_of_ge_one le_rfl]

/-- Equivalence of `IsPfaffReachable` with `C¹` horizontal curves on arbitrary nondegenerate
closed intervals `[a, b]` (`a < b`). -/
theorem isPfaffReachable_iff_exists_contDiffOn_Icc {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {M : Set (EuclideanSpace ℝ (Fin n))}
    {p q : EuclideanSpace ℝ (Fin n)} :
    IsPfaffReachable ω M p q ↔
      ∃ (a b : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)),
        a < b ∧ ContDiffOn ℝ 1 γ (Icc a b) ∧ (∀ t ∈ Icc a b, γ t ∈ M) ∧
        (∀ t ∈ Icc a b, ω (γ t) (fun _ ↦ derivWithin γ (Icc a b) t) = 0) ∧
        γ a = p ∧ γ b = q := by
  constructor
  · rintro ⟨γ, ⟨hγ, hM, hω⟩, rfl, rfl⟩
    refine ⟨0, 1, γ, zero_lt_one, hγ.contDiffOn, hM, ?_, rfl, rfl⟩
    intro t ht
    rw [(hγ.differentiable (by simp) t).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
    exact hω t ht
  · rintro ⟨a, b, γ, hab, hγ, hM, hω, rfl, rfl⟩
    exact isPfaffReachable_of_contDiffOn_Icc hab hγ hM hω

/-- Horizontal reachability in `M` is reflexive at every point `p ∈ M`. -/
theorem isPfaffReachable_refl {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {M : Set (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ M) :
    IsPfaffReachable ω M p p := by
  refine ⟨fun _ ↦ p, ⟨contDiff_const, fun _ _ ↦ hp, fun t _ ↦ ?_⟩, rfl, rfl⟩
  rw [deriv_const, oneForm_apply_zero_vec]

/-- Horizontal reachability in `M` is symmetric (via time reversal `t ↦ 1 - t`). -/
theorem IsPfaffReachable.symm {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {M : Set (EuclideanSpace ℝ (Fin n))} {p q : EuclideanSpace ℝ (Fin n)}
    (h : IsPfaffReachable ω M p q) :
    IsPfaffReachable ω M q p := by
  rcases h with ⟨γ, ⟨hγ, hM, hω⟩, rfl, rfl⟩
  let φ : ℝ → ℝ := fun s ↦ 1 - s
  let γ' : ℝ → EuclideanSpace ℝ (Fin n) := γ ∘ φ
  refine ⟨γ', ⟨hγ.comp (contDiff_const.sub contDiff_id), ?_, ?_⟩,
    by simp [γ', φ], by simp [γ', φ]⟩
  · intro t ht
    exact hM (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · intro t ht
    have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hd : HasDerivAt γ' (-deriv γ (1 - t)) t := by
      have h1 : HasDerivAt γ (deriv γ (φ t)) (φ t) :=
        (hγ.differentiable (by simp) (φ t)).hasDerivAt
      have h2 : HasDerivAt φ (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv (by ring)
      convert h1.scomp t h2 using 1
      simp [φ]
    rw [hd.deriv, oneForm_apply_neg_vec, neg_eq_zero]
    exact hω (1 - t) ht'

/-- Horizontal reachability in `M` is transitive (via smooth-step concatenation). -/
theorem IsPfaffReachable.trans {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {M : Set (EuclideanSpace ℝ (Fin n))} {p q r : EuclideanSpace ℝ (Fin n)}
    (hpq : IsPfaffReachable ω M p q) (hqr : IsPfaffReachable ω M q r) :
    IsPfaffReachable ω M p r := by
  rcases hpq with ⟨γ₁, ⟨hγ₁, hM₁, hω₁⟩, h0₁, h1₁⟩
  rcases hqr with ⟨γ₂, ⟨hγ₂, hM₂, hω₂⟩, h0₂, h1₂⟩
  let φ₁ : ℝ → ℝ := fun u ↦ smoothStep (2 * u)
  let φ₂ : ℝ → ℝ := fun u ↦ smoothStep (2 * u - 1)
  let α₁ : ℝ → EuclideanSpace ℝ (Fin n) := γ₁ ∘ φ₁
  let α₂ : ℝ → EuclideanSpace ℝ (Fin n) := γ₂ ∘ φ₂
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ α₁ t + α₂ t - q
  have hα₁_c1 : ContDiff ℝ 1 α₁ :=
    hγ₁.comp (contDiff_smoothStep.comp (contDiff_const.mul contDiff_id))
  have hα₂_c1 : ContDiff ℝ 1 α₂ :=
    hγ₂.comp (contDiff_smoothStep.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  have hdφ₁ : ∀ s : ℝ, HasDerivAt φ₁ (2 * smoothStepDeriv (2 * s)) s := fun s ↦ by
    have hl : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 s :=
      ((hasDerivAt_id' s).const_mul (2 : ℝ)).congr_deriv (by ring)
    exact ((hasDerivAt_smoothStep (2 * s)).comp s hl).congr_deriv (by ring)
  have hdφ₂ : ∀ s : ℝ, HasDerivAt φ₂ (2 * smoothStepDeriv (2 * s - 1)) s := fun s ↦ by
    have hl : HasDerivAt (fun u : ℝ ↦ 2 * u - 1) 2 s := by
      refine (((hasDerivAt_id' s).const_mul (2 : ℝ)).sub_const (1 : ℝ)).congr_deriv ?_
      ring
    refine ((hasDerivAt_smoothStep (2 * s - 1)).comp s hl).congr_deriv ?_
    ring
  refine ⟨γ, ⟨(hα₁_c1.add hα₂_c1).sub contDiff_const, ?_, ?_⟩, ?_, ?_⟩
  · intro t _
    by_cases hhalf : t ≤ 1 / 2
    · have h2 : α₂ t = q := by
        dsimp [α₂, φ₂]
        rw [smoothStep_of_le_zero (by linarith), h0₂]
      simp only [γ, h2, add_sub_cancel_right]
      exact hM₁ _ (smoothStep_mem_Icc _)
    · push Not at hhalf
      have h1 : α₁ t = q := by
        dsimp [α₁, φ₁]
        rw [smoothStep_of_ge_one (by linarith), h1₁]
      simp only [γ, h1, add_comm q, add_sub_cancel_right]
      exact hM₂ _ (smoothStep_mem_Icc _)
  · intro t _
    rcases lt_trichotomy t (1 / 2) with hlt | rfl | hgt
    · have hEq : γ =ᶠ[𝓝 t] α₁ := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        simp only [mem_Iio] at hs
        have h2 : α₂ s = q := by
          dsimp [α₂, φ₂]
          rw [smoothStep_of_le_zero (by linarith), h0₂]
        simp [γ, h2]
      have hd1 : HasDerivAt α₁ ((2 * smoothStepDeriv (2 * t)) •
          deriv γ₁ (φ₁ t)) t :=
        ((hγ₁.differentiable (by simp) (φ₁ t)).hasDerivAt).scomp t (hdφ₁ t)
      have hd : HasDerivAt γ ((2 * smoothStepDeriv (2 * t)) •
          deriv γ₁ (φ₁ t)) t := hd1.congr_of_eventuallyEq hEq
      have hval : γ t = γ₁ (φ₁ t) := hEq.self_of_nhds
      rw [hd.deriv, hval, oneForm_apply_smul_vec, hω₁ _ (smoothStep_mem_Icc _), mul_zero]
    · have hd1 : HasDerivAt α₁ 0 (1 / 2) := by
        have hc := ((hγ₁.differentiable (by simp) (φ₁ (1 / 2))).hasDerivAt).scomp
          (1 / 2 : ℝ) (hdφ₁ (1 / 2))
        have hsd : smoothStepDeriv (2 * (1 / 2 : ℝ)) = 0 :=
          smoothStepDeriv_of_ge_one (by norm_num)
        convert hc using 1
        rw [hsd, mul_zero, zero_smul]
      have hd2 : HasDerivAt α₂ 0 (1 / 2) := by
        have hc := ((hγ₂.differentiable (by simp) (φ₂ (1 / 2))).hasDerivAt).scomp
          (1 / 2 : ℝ) (hdφ₂ (1 / 2))
        have hsd : smoothStepDeriv (2 * (1 / 2 : ℝ) - 1) = 0 :=
          smoothStepDeriv_of_le_zero (by norm_num)
        convert hc using 1
        rw [hsd, mul_zero, zero_smul]
      have hd : HasDerivAt γ 0 (1 / 2) := by
        convert (hd1.add hd2).sub_const q using 1
        simp
      rw [hd.deriv, oneForm_apply_zero_vec]
    · have hEq : γ =ᶠ[𝓝 t] α₂ := by
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        simp only [mem_Ioi] at hs
        have h1 : α₁ s = q := by
          dsimp [α₁, φ₁]
          rw [smoothStep_of_ge_one (by linarith), h1₁]
        simp [γ, h1, add_comm q]
      have hd2 : HasDerivAt α₂ ((2 * smoothStepDeriv (2 * t - 1)) •
          deriv γ₂ (φ₂ t)) t :=
        ((hγ₂.differentiable (by simp) (φ₂ t)).hasDerivAt).scomp t (hdφ₂ t)
      have hd : HasDerivAt γ ((2 * smoothStepDeriv (2 * t - 1)) •
          deriv γ₂ (φ₂ t)) t := hd2.congr_of_eventuallyEq hEq
      have hval : γ t = γ₂ (φ₂ t) := hEq.self_of_nhds
      rw [hd.deriv, hval, oneForm_apply_smul_vec, hω₂ _ (smoothStep_mem_Icc _), mul_zero]
  · have h1 : α₁ 0 = p := by
      dsimp [α₁, φ₁]
      rw [mul_zero, smoothStep_of_le_zero le_rfl, h0₁]
    have h2 : α₂ 0 = q := by
      dsimp [α₂, φ₂]
      rw [smoothStep_of_le_zero (by norm_num), h0₂]
    simp [γ, h1, h2]
  · have h1 : α₁ 1 = q := by
      dsimp [α₁, φ₁]
      rw [smoothStep_of_ge_one (by norm_num), h1₁]
    have h2 : α₂ 1 = r := by
      dsimp [α₂, φ₂]
      rw [smoothStep_of_ge_one (by norm_num), h1₂]
    simp [γ, h1, h2, add_comm q]

/-- Enlarging the ambient domain `M₁ ⊆ M₂` preserves horizontal reachability. -/
theorem IsPfaffReachable.mono {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {M₁ M₂ : Set (EuclideanSpace ℝ (Fin n))}
    {p q : EuclideanSpace ℝ (Fin n)}
    (h : IsPfaffReachable ω M₁ p q) (hsub : M₁ ⊆ M₂) :
    IsPfaffReachable ω M₂ p q := by
  rcases h with ⟨γ, ⟨hγ, hM, hω⟩, hp, hq⟩
  exact ⟨γ, ⟨hγ, fun t ht ↦ hsub (hM t ht), hω⟩, hp, hq⟩

/-- The Pfaff equation `δξ = 0` on `B` is exact if and only if `ω` is exact on `B`. -/
def IsExactPfaffEquationOn {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (B : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsExactOn ω B

@[simp]
theorem isExactPfaffEquationOn_iff {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (B : Set (EuclideanSpace ℝ (Fin n))) :
    IsExactPfaffEquationOn ω B ↔ IsExactOn ω B := by
  rfl

/-- The Pfaff equation `δξ = 0` on `A` is integrable if and only if `ω` is integrable on `A`. -/
def IsIntegrablePfaffEquationOn {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (A : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsIntegrableOn ω A

@[simp]
theorem isIntegrablePfaffEquationOn_iff {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    IsIntegrablePfaffEquationOn ω A ↔ IsIntegrableOn ω A := by
  rfl

/-- If `ω = μ dψ` with `μ ≠ 0` on `A`, then `ω` and `dψ` have the exact same Pfaff solution curves
in `A`. -/
theorem pfaffEquationSolutions_eq_of_isIntegratingFactorOn {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {μ ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {A : Set (EuclideanSpace ℝ (Fin n))}
    (h : IsIntegratingFactorOn ω μ ψ A) :
    pfaffEquationSolutions ω A = pfaffEquationSolutions (TauCeti.differentialOneForm ℝ ψ) A := by
  rcases isIntegratingFactorOn_iff _ _ _ _ |>.mp h with ⟨_, _, hμ0, hω⟩
  ext γ
  simp only [mem_pfaffEquationSolutions_iff, isPfaffSolutionCurve_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hγA ↦ forall₂_congr fun t ht ↦ ?_
  rw [hω (γ t) (hγA t ht)]
  simp [hμ0 (γ t) (hγA t ht)]

/-- Along any Pfaff solution curve `γ` in an open set `A` where `ω = μ dψ` (`μ ≠ 0`), the
potential `ψ` is constant on `[0, 1]`. -/
theorem integrable_constant_on_pfaffSolution {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {μ ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : IsOpen A)
    (h : IsIntegratingFactorOn ω μ ψ A)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : IsPfaffSolutionCurve ω A γ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ψ (γ t) = ψ (γ 0) := by
  rcases isIntegratingFactorOn_iff _ _ _ _ |>.mp h with ⟨_, hψ, hμ0, hω⟩
  rcases hγ with ⟨hγc1, hγA, hγω⟩
  have hderiv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (ψ ∘ γ) 0 s := by
    intro s hs
    have hψd : DifferentiableAt ℝ ψ (γ s) :=
      (hψ.contDiffAt (hA.mem_nhds (hγA s hs))).differentiableAt (by simp)
    have hγd : HasDerivAt γ (deriv γ s) s := (hγc1.differentiable (by simp) s).hasDerivAt
    have hc : HasDerivAt (ψ ∘ γ) (fderiv ℝ ψ (γ s) (deriv γ s)) s :=
      hψd.hasFDerivAt.comp_hasDerivAt s hγd
    have hzero : fderiv ℝ ψ (γ s) (deriv γ s) = 0 := by
      have h1 := hγω s hs
      rw [hω (γ s) (hγA s hs)] at h1
      simp only [ContinuousAlternatingMap.smul_apply, TauCeti.differentialOneForm_apply,
        smul_eq_mul, mul_eq_zero] at h1
      exact h1.resolve_left (hμ0 (γ s) (hγA s hs))
    rwa [hzero] at hc
  have hdiffOn : DifferentiableOn ℝ (ψ ∘ γ) (Icc (0 : ℝ) 1) := fun s hs ↦
    (hderiv s hs).differentiableAt.differentiableWithinAt
  have hfderiv0 : ∀ s ∈ Icc (0 : ℝ) 1, fderivWithin ℝ (ψ ∘ γ) (Icc (0 : ℝ) 1) s = 0 := by
    intro s hs
    have hd0 : HasFDerivWithinAt (ψ ∘ γ) (0 : ℝ →L[ℝ] ℝ) (Icc (0 : ℝ) 1) s := by
      simpa using (hderiv s hs).hasDerivWithinAt (s := Icc (0 : ℝ) 1) |>.hasFDerivWithinAt
    exact hd0.fderivWithin (uniqueDiffOn_Icc zero_lt_one s hs)
  exact Convex.is_const_of_fderivWithin_eq_zero (f := ψ ∘ γ) (convex_Icc (0 : ℝ) 1) hdiffOn
    hfderiv0 ht ⟨le_rfl, zero_le_one⟩

/-- Along any Pfaff solution curve `γ` in an open set `A` where `ω = dξ`, `ξ` is constant on
`[0, 1]`. -/
theorem exact_constant_on_pfaffSolution {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → ℝ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : IsOpen A)
    (hξ : ContDiffOn ℝ (⊤ : ℕ∞) ξ A)
    (hω : ∀ x ∈ A, ω x = TauCeti.differentialOneForm ℝ ξ x)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : IsPfaffSolutionCurve ω A γ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ξ (γ t) = ξ (γ 0) :=
  integrable_constant_on_pfaffSolution hA ((isIntegratingFactorOn_iff _ _ _ _).mpr
    ⟨contDiffOn_const, hξ, fun _ _ ↦ one_ne_zero, fun x hx ↦ by simp [hω x hx]⟩) hγ ht

/-! ### Carathéodory horizontal-inaccessibility predicates -/

/-- Carathéodory's local horizontal-inaccessibility condition on `B`: in every open neighborhood
`M ⊆ B` of any point `p ∈ B`, there exists a point `q ∈ M` unreachable from `p` by Pfaff solution
curves in `M`. -/
def HasCaratheodoryInaccessibilityOn {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (B : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ p ∈ B, ∀ M ⊆ B, IsOpen M → p ∈ M → ∃ q ∈ M, ¬ IsPfaffReachable ω M p q

@[simp]
theorem hasCaratheodoryInaccessibilityOn_iff {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (B : Set (EuclideanSpace ℝ (Fin n))) :
    HasCaratheodoryInaccessibilityOn ω B ↔
      ∀ p ∈ B, ∀ M ⊆ B, IsOpen M → p ∈ M → ∃ q ∈ M, ¬ IsPfaffReachable ω M p q := by
  rfl

/-- Ambient Carathéodory horizontal-inaccessibility condition on `B`: in every open neighborhood
`M ⊆ B` of any point `p ∈ B`, there exists a point `q ∈ M` unreachable from `p` even by Pfaff
solution curves ranging in all of `B`. -/
def HasAmbientCaratheodoryInaccessibilityOn {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (B : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ p ∈ B, ∀ M ⊆ B, IsOpen M → p ∈ M → ∃ q ∈ M, ¬ IsPfaffReachable ω B p q

@[simp]
theorem hasAmbientCaratheodoryInaccessibilityOn_iff {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (B : Set (EuclideanSpace ℝ (Fin n))) :
    HasAmbientCaratheodoryInaccessibilityOn ω B ↔
      ∀ p ∈ B, ∀ M ⊆ B, IsOpen M → p ∈ M → ∃ q ∈ M, ¬ IsPfaffReachable ω B p q := by
  rfl

/-- Ambient Carathéodory inaccessibility implies neighborhood-restricted Carathéodory
inaccessibility. -/
theorem HasAmbientCaratheodoryInaccessibilityOn.hasCaratheodoryInaccessibilityOn {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {B : Set (EuclideanSpace ℝ (Fin n))}
    (h : HasAmbientCaratheodoryInaccessibilityOn ω B) :
    HasCaratheodoryInaccessibilityOn ω B := by
  intro p hp M hMB hMo hpM
  obtain ⟨q, hqM, hq⟩ := h p hp M hMB hMo hpM
  exact ⟨q, hqM, fun hreach ↦ hq (hreach.mono hMB)⟩

end Papers.arxiv_2110_08337
