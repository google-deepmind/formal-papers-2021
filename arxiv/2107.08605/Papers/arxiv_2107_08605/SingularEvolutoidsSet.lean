module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Zwierzyński, "The Singular Evolutoids
   Set and the Extended Evolutoids Front", arXiv:2107.08605, https://arxiv.org/abs/2107.08605.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_08605.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-!
# The Singular Evolutoids Set

This module formalizes Section 3 (Definition 3.1, parameterization equation (3.1), and
Theorem 3.2(i)–(iv) including the repaired cusp parameterization formula (3.2)) of
Michał Zwierzyński, *The Singular Evolutoids Set and the Extended Evolutoids Front*
(`arXiv:2107.08605v2`).

## Main declarations

- `evolutoid_arccot_eq_sesParam`, `existsUnique_singular_evolutoid_angle`,
  `singularEvolutoidsSet_eq_range_sesParam`, `sesParamRational_eq_sesParam`: eq. (3.1), its
  identification with `singularEvolutoidsSet`, and agreement with `sesParamRational`.
- `contDiffAt_sesParam_of_curvature_ne_zero`,
  `exists_smooth_ses_extension_at_finiteOrderCurvatureZero`, `exists_smooth_ses_extension_at`:
  Theorem 3.2(i) smoothness at regular non-inflection points, finite-order curvature zeros, and
  ordinary cusps.
- `deriv_sesParam`, `sesParam_singular_iff`, `sesParam_isCuspAt_iff`:
  Theorem 3.2(ii) characterization of singular points ($\rho''(s) = 0$) and ordinary cusps
  ($\rho'''(s) \neq 0$) of `sesParam`.
- `cuspModel`, `cuspModelSES`, `isCuspAt_cuspModel`, `sesParamRational_cuspModel`,
  `isCuspAt_cuspModelSES`, `isCuspAt_ses_of_isCuspAt`: Theorem 3.2(iii) explicit formula for
  $t \mapsto (t^2, t^3)$ (with the corrected denominator $4 + 81 t^2 + 324 t^4$ in the second
  coordinate) and the general cusp theorem.
- `planarCross_deriv_sesParam_second`, `sesParam_isInflectionOrUndulationAt_iff`,
  `sesParam_isNonDegenerateInflectionAt_iff`, `IsNonDegenerateInflectionAt.isInflectionAt`:
  Theorem 3.2(iv) characterization of inflection/undulation and non-degenerate inflection points.

## Source correspondence

- `Z_SES_and_EEF_2021.tex` Section 3 (``, ``,
  ``(i)–(iv), ``).

## Formalization Notes

- In Theorem 3.2(i), smoothness across zero-curvature points requires finite-order vanishing
  (`HasFiniteOrderCurvatureZeroAt`), matching the Taylor-expansion proof.
- In eq. (3.2), the denominator of the second coordinate is $4 + 81 t^2 + 324 t^4$ (printed as
  $4 + 81 t^2 + 324 t^2$).
-/

public section

open Filter Topology MeasureTheory EuclideanGeometry
open scoped ContDiff Real InnerProductSpace EuclideanSpace

namespace Papers.arxiv_2107_08605

/-! ### Private Calculus and Frenet Helpers -/

section Helpers

private lemma norm_deriv_eq_one_of_unitSpeed {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (h : IsUnitSpeedAt f s) : ‖deriv f s‖ = 1 :=
  (isUnitSpeedAt_iff f s).mp h

private lemma deriv_ne_zero_of_unitSpeed {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (h : IsUnitSpeedAt f s) : deriv f s ≠ 0 :=
  (isRegularAt_iff f s).mp h.isRegularAt

private lemma contDiffAt_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {m n : ℕ∞ω} {t : ℝ} (hg : ContDiffAt ℝ n g t) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (deriv g) t :=
  hg.derivWithin hmn

private lemma contDiffAt_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {t : ℝ} (k : ℕ) {m n : ℕ∞ω} (hg : ContDiffAt ℝ n g t)
    (hmn : m + (k : ℕ∞ω) ≤ n) : ContDiffAt ℝ m (iteratedDeriv k g) t := by
  induction k generalizing m with
  | zero => simpa [iteratedDeriv_zero] using hg.of_le (by simpa using hmn)
  | succ k ih =>
    rw [iteratedDeriv_succ]
    refine (ih (m := m + 1) ?_).derivWithin le_rfl
    simpa [Nat.cast_add, add_assoc, add_comm, add_left_comm] using hmn

private lemma hasDerivAt_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {t : ℝ} (k : ℕ) {n : ℕ∞ω} (hg : ContDiffAt ℝ n g t)
    (hkn : ((k + 1 : ℕ) : ℕ∞ω) ≤ n) :
    HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g t) t := by
  rw [iteratedDeriv_succ]
  exact ((contDiffAt_iteratedDeriv k hg (by simpa [add_comm] using hkn)).differentiableAt
    one_ne_zero).hasDerivAt

private lemma eventually_differentiableAt_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} {n : ℕ∞ω} {t : ℝ} (hg : ContDiffAt ℝ n g t) (hn : 1 ≤ n) :
    ∀ᶠ u in 𝓝 t, DifferentiableAt ℝ g u :=
  ((hg.of_le hn).eventually (by simp)).mono fun _ hu ↦ hu.differentiableAt one_ne_zero

private lemma contDiffAt_planarCross {u v : ℝ → EuclideanSpace ℝ (Fin 2)} {n : ℕ∞ω} {t : ℝ}
    (hu : ContDiffAt ℝ n u t) (hv : ContDiffAt ℝ n v t) :
    ContDiffAt ℝ n (fun s ↦ planarCross (u s) (v s)) t := by
  rw [show (fun s ↦ planarCross (u s) (v s)) = fun s ↦ inner ℝ (rot90CLM (u s)) (v s) from
    funext fun s ↦ by rw [planarCross_eq_inner_rot90, rot90CLM_apply]]
  exact (rot90CLM.contDiff.contDiffAt.comp t hu).inner ℝ hv

private lemma hasDerivAt_planarCross {u v : ℝ → EuclideanSpace ℝ (Fin 2)}
    {u' v' : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ planarCross (u s) (v s))
      (planarCross u' (v t) + planarCross (u t) v') t := by
  rw [show (fun s ↦ planarCross (u s) (v s)) = fun s ↦ inner ℝ ((⇑rot90CLM ∘ u) s) (v s) from
    funext fun s ↦ by simp [planarCross_eq_inner_rot90, rot90CLM_apply]]
  convert (rot90CLM.hasFDerivAt.comp_hasDerivAt t hu).inner ℝ hv using 1
  simp only [Function.comp_apply, planarCross_eq_inner_rot90, rot90CLM_apply, add_comm]

private lemma contDiffAt_rot90 {u : ℝ → EuclideanSpace ℝ (Fin 2)} {n : ℕ∞ω} {t : ℝ}
    (hu : ContDiffAt ℝ n u t) : ContDiffAt ℝ n (fun s ↦ rot90 (u s)) t := by
  rw [show (fun s ↦ rot90 (u s)) = fun s ↦ rot90CLM (u s) from
    funext fun s ↦ (rot90CLM_apply (u s)).symm]
  exact rot90CLM.contDiff.contDiffAt.comp t hu

private lemma contDiffAt_planarUnitTangent_of_unitSpeed
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {m n : ℕ∞ω} {s : ℝ}
    (hf : ContDiffAt ℝ n f s) (hmn : m + 1 ≤ n) (hunit : ∀ᶠ u in 𝓝 s, IsUnitSpeedAt f u) :
    ContDiffAt ℝ m (planarUnitTangent f) s :=
  (contDiffAt_deriv hf hmn).congr_of_eventuallyEq <| hunit.mono fun _ hu ↦
    planarUnitTangent_of_norm_deriv_eq_one (norm_deriv_eq_one_of_unitSpeed hu)

private lemma contDiffAt_planarUnitNormal_of_unitSpeed
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {m n : ℕ∞ω} {s : ℝ}
    (hf : ContDiffAt ℝ n f s) (hmn : m + 1 ≤ n) (hunit : ∀ᶠ u in 𝓝 s, IsUnitSpeedAt f u) :
    ContDiffAt ℝ m (planarUnitNormal f) s := by
  rw [show planarUnitNormal f = fun u ↦ rot90 (planarUnitTangent f u) from
    funext (planarUnitNormal_def f)]
  exact contDiffAt_rot90 (contDiffAt_planarUnitTangent_of_unitSpeed hf hmn hunit)

private lemma contDiffAt_planarSignedCurvature_of_unitSpeed
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {m n : ℕ∞ω} {s : ℝ}
    (hf : ContDiffAt ℝ n f s) (hmn : m + 2 ≤ n) (hunit : ∀ᶠ u in 𝓝 s, IsUnitSpeedAt f u) :
    ContDiffAt ℝ m (planarSignedCurvature f) s := by
  have h1 := contDiffAt_deriv hf (le_trans (add_le_add_right (by norm_num) m) hmn)
  have h2 := contDiffAt_iteratedDeriv 2 hf hmn
  refine (contDiffAt_planarCross h1 h2).congr_of_eventuallyEq <| hunit.mono fun u hu ↦ ?_
  rw [planarSignedCurvature_of_norm_deriv_eq_one (norm_deriv_eq_one_of_unitSpeed hu),
    iteratedDeriv_succ, iteratedDeriv_one]

private lemma contDiffAt_radiusOfCurvature_of_unitSpeed
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {m n : ℕ∞ω} {s : ℝ}
    (hf : ContDiffAt ℝ n f s) (hmn : m + 2 ≤ n) (hunit : ∀ᶠ u in 𝓝 s, IsUnitSpeedAt f u)
    (hκ : planarSignedCurvature f s ≠ 0) :
    ContDiffAt ℝ m (radiusOfCurvature f) s := by
  rw [show radiusOfCurvature f = fun u ↦ (planarSignedCurvature f u)⁻¹ from
    funext (radiusOfCurvature_def f)]
  exact (contDiffAt_planarSignedCurvature_of_unitSpeed hf hmn hunit).inv hκ

private lemma inner_deriv_second_eq_zero_of_unitSpeed
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hf : ContDiffAt ℝ 2 f s) (hunit : ∀ᶠ u in 𝓝 s, IsUnitSpeedAt f u) :
    inner ℝ (deriv f s) (iteratedDeriv 2 f s) = 0 := by
  have hd1 : HasDerivAt (deriv f) (iteratedDeriv 2 f s) s := by
    simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv 1 hf le_rfl
  have hconst : (fun u ↦ inner ℝ (deriv f u) (deriv f u)) =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) :=
    hunit.mono fun _ hu ↦ by
      dsimp only; rw [real_inner_self_eq_norm_sq, norm_deriv_eq_one_of_unitSpeed hu, one_pow]
  have heq := (hd1.inner ℝ hd1).unique ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hconst)
  linarith [real_inner_comm (iteratedDeriv 2 f s) (deriv f s)]

private lemma lincomb_tangent_normal_eq_zero_iff {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (h : deriv f s ≠ 0) (a b : ℝ) :
    a • planarUnitTangent f s + b • planarUnitNormal f s = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h0
    have hsq : ‖a • planarUnitTangent f s + b • planarUnitNormal f s‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
      simp only [conj_trivial, inner_planarUnitTangent_planarUnitNormal,
        inner_planarUnitNormal_planarUnitTangent, mul_zero, add_zero, zero_add,
        real_inner_self_eq_norm_sq, norm_planarUnitTangent h, norm_planarUnitNormal h]
      ring
    rw [h0, norm_zero, sq, mul_zero] at hsq
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨rfl, rfl⟩; simp

private lemma planarCross_lincomb_tangent_normal {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (h : deriv f s ≠ 0) (a₁ b₁ a₂ b₂ : ℝ) :
    planarCross (a₁ • planarUnitTangent f s + b₁ • planarUnitNormal f s)
      (a₂ • planarUnitTangent f s + b₂ • planarUnitNormal f s) = a₁ * b₂ - b₁ * a₂ := by
  rw [planarCross_add_left, planarCross_add_right, planarCross_add_right,
    planarCross_smul_left, planarCross_smul_right, planarCross_smul_left, planarCross_smul_right,
    planarCross_smul_left, planarCross_smul_right, planarCross_smul_left, planarCross_smul_right,
    planarCross_self, planarCross_self, planarCross_antisymm (planarUnitNormal f s),
    planarCross_planarUnitTangent_planarUnitNormal h]
  ring

/-- Local Hadamard integral division: if `g` is `C^∞` at `x₀` and `g x₀ = 0`, there is a `C^∞`
function `q` near `x₀` with `g x = (x - x₀) • q x` near `x₀` and
`iteratedDeriv (k + 1) g x₀ = (k + 1) • iteratedDeriv k q x₀`. -/
private lemma exists_hadamard_factor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g : ℝ → E} {x₀ : ℝ} (hg : ContDiffAt ℝ ∞ g x₀) (hg0 : g x₀ = 0) :
    ∃ q : ℝ → E, ContDiffAt ℝ ∞ q x₀ ∧
      (∀ᶠ x in 𝓝 x₀, g x = (x - x₀) • q x) ∧
      (∀ k : ℕ, iteratedDeriv (k + 1) g x₀ = ((k + 1 : ℕ) : ℝ) • iteratedDeriv k q x₀) := by
  let q : ℝ → E := fun x ↦ ∫ u in (0 : ℝ)..1, deriv g (x₀ + u * (x - x₀))
  have hball_seg : ∀ {δ x u : ℝ}, x ∈ Metric.ball x₀ δ → u ∈ Set.uIcc (0 : ℝ) 1 →
      x₀ + u * (x - x₀) ∈ Metric.ball x₀ δ := by
    intro δ x u hx hu
    rw [Metric.mem_ball, Real.dist_eq] at hx ⊢
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    rw [show x₀ + u * (x - x₀) - x₀ = u * (x - x₀) by ring, abs_mul, abs_of_nonneg hu.1]
    calc u * |x - x₀| ≤ 1 * |x - x₀| := mul_le_mul_of_nonneg_right hu.2 (abs_nonneg _)
      _ = |x - x₀| := one_mul _
      _ < δ := hx
  have hqAt : ContDiffAt ℝ ∞ q x₀ := by
    rw [contDiffAt_infty]; intro N
    obtain ⟨U, hU_nhds, hUN⟩ :=
      (contDiffAt_deriv (m := ∞) hg (by simp)).contDiffOn (m := (N : ℕ∞ω)) (by simp) (by simp)
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
    have hF : ContDiffOn ℝ (N : ℕ∞)
        (Function.uncurry fun x u : ℝ ↦ deriv g (x₀ + u * (x - x₀)))
        (Metric.ball x₀ δ ×ˢ Set.uIcc (0 : ℝ) 1) :=
      hUN.comp (by fun_prop) (fun p hp ↦ hball (hball_seg hp.1 hp.2))
    exact (hF.parametric_intervalIntegral Metric.isOpen_ball).contDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))
  have heq : ∀ᶠ x in 𝓝 x₀, g x = (x - x₀) • q x := by
    obtain ⟨U, hU_nhds, hgU⟩ := hg.contDiffOn (m := (1 : ℕ∞ω)) (by simp) (by simp)
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
    filter_upwards [Metric.ball_mem_nhds x₀ hδ_pos] with x hx
    have hgB : ContDiffOn ℝ (1 : ℕ∞ω) g (Metric.ball x₀ δ) := hgU.mono hball
    have hseg : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t ↦ g (x₀ + t * (x - x₀)))
          ((x - x₀) • deriv g (x₀ + u * (x - x₀))) u := fun u hu ↦
      ((hgB.contDiffAt (Metric.isOpen_ball.mem_nhds (hball_seg hx hu))).differentiableAt
        one_ne_zero).hasDerivAt.scomp u
        (by simpa [zero_add, one_mul] using ((hasDerivAt_id u).mul_const (x - x₀)).const_add x₀)
    have hcont : ContinuousOn (fun u ↦ (x - x₀) • deriv g (x₀ + u * (x - x₀)))
        (Set.uIcc (0 : ℝ) 1) :=
      continuousOn_const.smul ((hgB.continuousOn_deriv_of_isOpen Metric.isOpen_ball le_rfl).comp
        (by fun_prop) (fun u hu ↦ hball_seg hx hu))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hseg hcont.intervalIntegrable
    rw [intervalIntegral.integral_smul, show x₀ + (1 : ℝ) * (x - x₀) = x by ring,
      show x₀ + (0 : ℝ) * (x - x₀) = x₀ by ring, hg0, sub_zero] at hftc
    exact hftc.symm
  refine ⟨q, hqAt, heq, fun k ↦ ?_⟩
  rw [Filter.EventuallyEq.iteratedDeriv_eq (k + 1) heq]
  have hleib := iteratedDerivWithin_smul (s := Set.univ) (Set.mem_univ x₀) uniqueDiffOn_univ
    (f := fun x : ℝ ↦ x - x₀) (g := q) (n := k + 1)
    (by fun_prop) (hqAt.of_le (by simp)).contDiffWithinAt
  simp only [iteratedDerivWithin_univ] at hleib
  change iteratedDeriv (k + 1) ((fun x : ℝ ↦ x - x₀) • q) x₀ = _
  rw [hleib]
  have hid : ∀ i : ℕ, iteratedDeriv i (fun x : ℝ ↦ x - x₀) x₀ = if i = 1 then 1 else 0 := fun i ↦ by
    rw [congr_fun (iteratedDeriv_comp_sub_const i (fun z : ℝ ↦ z) x₀) x₀, sub_self,
      iteratedDeriv_fun_id_zero]
  rw [Finset.sum_eq_single 1]
  · simp [hid, Nat.choose_one_right, ← Nat.cast_smul_eq_nsmul ℝ]
  · intro i _ hi1; simp [hid, hi1]
  · intro h1; simp at h1

/-- Iterated Hadamard division: if `g` is `C^∞` at `x₀` and `iteratedDeriv j g x₀ = 0` for all
`j < m`, there is a `C^∞` function `h` near `x₀` with `g x = (x - x₀)^m • h x` near `x₀` and
`iteratedDeriv m g x₀ = m! • h x₀`. -/
private lemma exists_hadamard_pow_factor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g : ℝ → E} {x₀ : ℝ} (m : ℕ)
    (hg : ContDiffAt ℝ ∞ g x₀) (hzero : ∀ j < m, iteratedDeriv j g x₀ = 0) :
    ∃ h : ℝ → E, ContDiffAt ℝ ∞ h x₀ ∧
      (∀ᶠ x in 𝓝 x₀, g x = ((x - x₀) ^ m) • h x) ∧
      iteratedDeriv m g x₀ = (m.factorial : ℝ) • h x₀ := by
  induction m generalizing g with
  | zero => exact ⟨g, hg, Eventually.of_forall fun _ ↦ by simp, by simp⟩
  | succ m ih =>
    have hg0 : g x₀ = 0 := by simpa [iteratedDeriv_zero] using hzero 0 (Nat.zero_lt_succ m)
    obtain ⟨q, hqAt, hqEq, hqDeriv⟩ := exists_hadamard_factor hg hg0
    have hqZero : ∀ j < m, iteratedDeriv j q x₀ = 0 := fun j hj ↦ by
      have h1 := hqDeriv j
      rw [hzero (j + 1) (Nat.succ_lt_succ hj)] at h1
      exact (smul_eq_zero.mp h1.symm).resolve_left (by positivity)
    obtain ⟨h, hhAt, hhEq, hhDeriv⟩ := ih hqAt hqZero
    refine ⟨h, hhAt, ?_, ?_⟩
    · filter_upwards [hqEq, hhEq] with x hx1 hx2; rw [hx1, hx2, smul_smul, pow_succ']
    · rw [hqDeriv m, hhDeriv, smul_smul, Nat.factorial_succ, Nat.cast_mul]

end Helpers

/-! ### Section 1: Parameterization of the Singular Evolutoids Set (Eq. (3.1)) -/

section Parameterization

/-- Derivative formula for `evolutoid α f` on a `C³` unit-speed curve with nonzero curvature:
`deriv (evolutoid α f) s = (cos α + ρ'(s) sin α) • planarRot α (planarUnitTangent f s)`. -/
private lemma hasDerivAt_evolutoid_of_unitSpeed
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {α s : ℝ}
    (hf : ContDiffAt ℝ 3 f s) (hunit : ∀ᶠ u in 𝓝 s, IsUnitSpeedAt f u)
    (hκ : planarSignedCurvature f s ≠ 0) :
    HasDerivAt (evolutoid α f)
      ((Real.cos α + deriv (radiusOfCurvature f) s * Real.sin α) •
        planarRot α (planarUnitTangent f s)) s := by
  have hs_unit : ‖deriv f s‖ = 1 := norm_deriv_eq_one_of_unitSpeed hunit.self_of_nhds
  have hf' : HasDerivAt f (deriv f s) s := (hf.differentiableAt (by norm_num)).hasDerivAt
  have hρ' : HasDerivAt (radiusOfCurvature f) (deriv (radiusOfCurvature f) s) s :=
    ((contDiffAt_radiusOfCurvature_of_unitSpeed hf (by norm_num) hunit hκ).differentiableAt
      one_ne_zero).hasDerivAt
  have ht' := hasDerivAt_planarUnitTangent_of_norm_deriv_eq_one (hf.of_le (by norm_num)) hs_unit
  have hrot' : HasDerivAt (fun u ↦ planarRot α (planarUnitTangent f u))
      (planarRot α (planarSignedCurvature f s • planarUnitNormal f s)) s :=
    (planarRot α).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s ht'
  rw [show evolutoid α f = fun u ↦ f u +
      (radiusOfCurvature f u * Real.sin α) • planarRot α (planarUnitTangent f u) from
    funext (evolutoid_def α f)]
  convert hf'.add ((hρ'.mul_const (Real.sin α)).smul hrot') using 1
  have ht_eq : deriv f s = planarUnitTangent f s :=
    (planarUnitTangent_of_norm_deriv_eq_one hs_unit).symm
  have hρk : radiusOfCurvature f s * planarSignedCurvature f s = 1 := by
    rw [radiusOfCurvature_def, inv_mul_cancel₀ hκ]
  have hrot_n : planarRot α (planarUnitNormal f s) =
      (-Real.sin α) • planarUnitTangent f s + Real.cos α • planarUnitNormal f s := by
    rw [planarRot_apply, planarUnitNormal_def, rot90_rot90, smul_neg, ← neg_smul, add_comm]
  have hcoeff : radiusOfCurvature f s * Real.sin α * planarSignedCurvature f s = Real.sin α := by
    calc _ = (radiusOfCurvature f s * planarSignedCurvature f s) * Real.sin α := by ring
      _ = Real.sin α := by rw [hρk, one_mul]
  rw [map_smul, smul_smul, hcoeff, ht_eq, hrot_n, planarRot_apply, planarUnitNormal_def]
  have hcos2 : 1 - Real.sin α ^ 2 = Real.cos α ^ 2 := by linarith [Real.cos_sq_add_sin_sq α]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linarith [congr_arg (· * planarUnitTangent f s i) hcos2]

/-- Parameterization formula (eq. (3.1)): for any curve `f` and parameter `s`, the angle
$\alpha(s) = \frac{\pi}{2} + \arctan(\rho'(s)) \in (0, \pi)$ satisfies
$\cot\alpha(s) = -\rho'(s)$ and `evolutoid α f s = sesParam f s`. -/
theorem evolutoid_arccot_eq_sesParam (f : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    let α := Real.pi / 2 + Real.arctan (deriv (radiusOfCurvature f) s)
    α ∈ Set.Ioo (0 : ℝ) Real.pi ∧
      Real.cos α / Real.sin α = -deriv (radiusOfCurvature f) s ∧
      evolutoid α f s = sesParam f s := by
  set r' := deriv (radiusOfCurvature f) s
  set α := Real.pi / 2 + Real.arctan r' with hα_def
  have hsin : Real.sin α = 1 / Real.sqrt (1 + r' ^ 2) := by
    rw [hα_def, Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two, one_mul, zero_mul,
      add_zero, Real.cos_arctan]
  have hcos : Real.cos α = -(r' / Real.sqrt (1 + r' ^ 2)) := by
    rw [hα_def, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul,
      zero_sub, Real.sin_arctan]
  have hden : 0 < 1 + r' ^ 2 := by positivity
  have hsqrt_ne : Real.sqrt (1 + r' ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hden).ne'
  have hsq : Real.sqrt (1 + r' ^ 2) ^ 2 = 1 + r' ^ 2 := Real.sq_sqrt hden.le
  refine ⟨?_, ?_, ?_⟩
  · rw [hα_def]; constructor <;> linarith [Real.neg_pi_div_two_lt_arctan r',
      Real.arctan_lt_pi_div_two r']
  · rw [hcos, hsin]; field_simp [hsqrt_ne]
  · rw [evolutoid_eq_tangent_normal, sesParam_def, hsin, hcos]
    congr 1
    · congr 1; congr 1
      calc radiusOfCurvature f s * (1 / Real.sqrt (1 + r' ^ 2)) * -(r' / Real.sqrt (1 + r' ^ 2))
          = -(radiusOfCurvature f s * r') / Real.sqrt (1 + r' ^ 2) ^ 2 := by ring
        _ = -(radiusOfCurvature f s * r') / (1 + r' ^ 2) := by rw [hsq]
    · congr 1; rw [div_pow, one_pow, hsq]; ring

/-- On a `C³` unit-speed curve `f` at a point `s` with nonzero curvature, there is a unique
angle `α ∈ (0, π)` such that `deriv (evolutoid α f) s = 0`, namely
`α = π / 2 + arctan (ρ'(s))`. -/
theorem existsUnique_singular_evolutoid_angle
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hf : ContDiffAt ℝ 3 f s) (hunit : ∀ᶠ u in 𝓝 s, IsUnitSpeedAt f u)
    (hκ : planarSignedCurvature f s ≠ 0) :
    ∃! α : ℝ, α ∈ Set.Ioo (0 : ℝ) Real.pi ∧ deriv (evolutoid α f) s = 0 := by
  set r' := deriv (radiusOfCurvature f) s
  set α₀ := Real.pi / 2 + Real.arctan r' with hα₀_def
  have hα₀ := evolutoid_arccot_eq_sesParam f s
  have hf'_ne : deriv f s ≠ 0 := deriv_ne_zero_of_unitSpeed hunit.self_of_nhds
  have hderiv_zero_iff : ∀ α ∈ Set.Ioo (0 : ℝ) Real.pi,
      deriv (evolutoid α f) s = 0 ↔ Real.cos α / Real.sin α = -r' := by
    intro α hα
    rw [(hasDerivAt_evolutoid_of_unitSpeed (α := α) hf hunit hκ).deriv, smul_eq_zero]
    have hrot_ne : planarRot α (planarUnitTangent f s) ≠ 0 := fun h0 ↦ by
      have hnorm : ‖planarRot α (planarUnitTangent f s)‖ = 0 := by rw [h0, norm_zero]
      rw [LinearIsometryEquiv.norm_map, norm_planarUnitTangent hf'_ne] at hnorm
      norm_num at hnorm
    have hsin_ne : Real.sin α ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2).ne'
    simp only [hrot_ne, or_false]
    constructor <;> intro h <;> [rw [div_eq_iff hsin_ne]; rw [div_eq_iff hsin_ne] at h] <;> linarith
  refine ⟨α₀, ⟨hα₀.1, (hderiv_zero_iff α₀ hα₀.1).mpr hα₀.2.1⟩, fun α ⟨hα_mem, hα_deriv⟩ ↦ ?_⟩
  have hcot : Real.cos α / Real.sin α = -r' := (hderiv_zero_iff α hα_mem).mp hα_deriv
  have htan : Real.tan (α - Real.pi / 2) = r' := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_sub, Real.cos_sub, Real.sin_pi_div_two,
      Real.cos_pi_div_two, show Real.sin α * 0 - Real.cos α * 1 = -Real.cos α by ring,
      show Real.cos α * 0 + Real.sin α * 1 = Real.sin α by ring, neg_div, hcot, neg_neg]
  have harc : Real.arctan r' = α - Real.pi / 2 := by
    rw [← htan, Real.arctan_tan (by linarith [hα_mem.1]) (by linarith [hα_mem.2])]
  rw [hα₀_def]; linarith

/-- Identification of Definition 3.1 (`singularEvolutoidsSet`) with `Set.range (sesParam f)`
(eq. (3.1)) on a `C³` unit-speed curve with nonvanishing curvature. -/
theorem singularEvolutoidsSet_eq_range_sesParam
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} (hf : ContDiff ℝ 3 f)
    (hunit : ∀ s : ℝ, IsUnitSpeedAt f s) (hκ : ∀ s : ℝ, planarSignedCurvature f s ≠ 0) :
    singularEvolutoidsSet f = Set.range (sesParam f) := by
  have hα₀_deriv : ∀ s : ℝ,
      deriv (evolutoid (Real.pi / 2 + Real.arctan (deriv (radiusOfCurvature f) s)) f) s = 0 := by
    intro s
    have hα₀ := evolutoid_arccot_eq_sesParam f s
    set α₀ := Real.pi / 2 + Real.arctan (deriv (radiusOfCurvature f) s)
    have hsin_ne : Real.sin α₀ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hα₀.1.1 hα₀.1.2).ne'
    have hsum : Real.cos α₀ + deriv (radiusOfCurvature f) s * Real.sin α₀ = 0 := by
      have := hα₀.2.1; rw [div_eq_iff hsin_ne] at this; linarith
    rw [(hasDerivAt_evolutoid_of_unitSpeed (α := α₀) (hf.contDiffAt (x := s))
      (Eventually.of_forall hunit) (hκ s)).deriv, hsum, zero_smul]
  ext x
  rw [singularEvolutoidsSet_def, Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro (⟨α, hα, s, _, hderiv, rfl⟩ | ⟨s, h0, _⟩)
    · have huniq := existsUnique_singular_evolutoid_angle
        (hf.contDiffAt (x := s)) (Eventually.of_forall hunit) (hκ s)
      have hα₀ := evolutoid_arccot_eq_sesParam f s
      exact ⟨s, by rw [huniq.unique ⟨hα, hderiv⟩ ⟨hα₀.1, hα₀_deriv s⟩, hα₀.2.2]⟩
    · exact (deriv_ne_zero_of_unitSpeed (hunit s) h0).elim
  · rintro ⟨s, rfl⟩
    have hα₀ := evolutoid_arccot_eq_sesParam f s
    exact Or.inl ⟨_, hα₀.1, s, hκ s, hα₀_deriv s, hα₀.2.2.symm⟩

/-- Equivalence of `sesParamRational` and `sesParam` on a `C³` unit-speed curve wherever the
signed curvature is nonzero. -/
theorem sesParamRational_eq_sesParam
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hf : ContDiffAt ℝ 3 f s) (hunit : ∀ᶠ u in 𝓝 s, IsUnitSpeedAt f u)
    (hκ : planarSignedCurvature f s ≠ 0) :
    sesParamRational f s = sesParam f s := by
  have hunit_s : ‖deriv f s‖ = 1 := norm_deriv_eq_one_of_unitSpeed hunit.self_of_nhds
  have hv : ‖deriv f s‖ ^ 2 = 1 := by rw [hunit_s, one_pow]
  have hv' := inner_deriv_second_eq_zero_of_unitSpeed (hf.of_le (by norm_num)) hunit
  have hD : planarCross (deriv f s) (iteratedDeriv 2 f s) = planarSignedCurvature f s := by
    rw [planarSignedCurvature_of_norm_deriv_eq_one hunit_s, iteratedDeriv_succ, iteratedDeriv_one]
  have hD' : planarCross (deriv f s) (iteratedDeriv 3 f s) = deriv (planarSignedCurvature f) s := by
    have hd1 : HasDerivAt (deriv f) (iteratedDeriv 2 f s) s := by
      simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv 1 hf (by norm_num)
    have hcr := hasDerivAt_planarCross hd1 (hasDerivAt_iteratedDeriv 2 hf le_rfl)
    rw [planarCross_self, zero_add] at hcr
    have hloc : planarSignedCurvature f =ᶠ[𝓝 s]
        fun u ↦ planarCross (deriv f u) (iteratedDeriv 2 f u) :=
      hunit.mono fun u hu ↦ by
        rw [planarSignedCurvature_of_norm_deriv_eq_one (norm_deriv_eq_one_of_unitSpeed hu),
          iteratedDeriv_succ, iteratedDeriv_one]
    exact (hcr.congr_of_eventuallyEq hloc).deriv.symm
  have hκ_diff : DifferentiableAt ℝ (planarSignedCurvature f) s :=
    (contDiffAt_planarSignedCurvature_of_unitSpeed hf (m := 1) (by norm_num) hunit).differentiableAt
      one_ne_zero
  have hρ' : deriv (radiusOfCurvature f) s =
      -deriv (planarSignedCurvature f) s / planarSignedCurvature f s ^ 2 := by
    rw [show radiusOfCurvature f = (planarSignedCurvature f)⁻¹ from
      funext (radiusOfCurvature_def f), (hκ_diff.hasDerivAt.inv hκ).deriv]
  set κ := planarSignedCurvature f s; set κ' := deriv (planarSignedCurvature f) s
  rw [sesParamRational_def, sesParam_def]
  simp only [hv, hv', mul_zero, zero_mul, zero_sub, one_mul, hD, hD', neg_neg,
    planarUnitTangent_of_norm_deriv_eq_one hunit_s, planarUnitNormal_def, radiusOfCurvature_def,
    hρ']
  rw [smul_add, smul_smul, smul_smul, ← add_assoc, neg_sq]
  have hden_ne : κ ^ 4 + κ' ^ 2 ≠ 0 := by positivity
  have hden2_ne : 1 + (-κ' / κ ^ 2) ^ 2 ≠ 0 := by positivity
  have hc1 : κ / (κ ^ 4 + κ' ^ 2) * κ' = -(κ⁻¹ * (-κ' / κ ^ 2)) / (1 + (-κ' / κ ^ 2) ^ 2) := by
    field_simp [hκ, hden_ne, hden2_ne]
  have hc2 : κ / (κ ^ 4 + κ' ^ 2) * κ ^ 2 = κ⁻¹ / (1 + (-κ' / κ ^ 2) ^ 2) := by
    field_simp [hκ, hden_ne, hden2_ne]
  change f s + (κ / (κ ^ 4 + κ' ^ 2) * κ') • deriv f s +
      (κ / (κ ^ 4 + κ' ^ 2) * κ ^ 2) • rot90 (deriv f s) =
    f s + (-(κ⁻¹ * (-κ' / κ ^ 2)) / (1 + (-κ' / κ ^ 2) ^ 2)) • deriv f s +
      (κ⁻¹ / (1 + (-κ' / κ ^ 2) ^ 2)) • rot90 (deriv f s)
  rw [hc1, hc2]

end Parameterization

/-! ### Section 2: Theorem 3.2(i) — Smoothness of the Singular Evolutoids Set -/

section Smoothness

/-- Smoothness of `sesParam f` of order `m` on a `C^n` unit-speed curve (`m + 3 ≤ n`) with
nonzero curvature. -/
private lemma contDiffAt_sesParam_of_le
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {m n : ℕ∞ω} {s : ℝ}
    (hf : ContDiffAt ℝ n f s) (hmn : m + 3 ≤ n)
    (hunit : ∀ᶠ u in 𝓝 s, IsUnitSpeedAt f u) (hκ : planarSignedCurvature f s ≠ 0) :
    ContDiffAt ℝ m (sesParam f) s := by
  have hρ1 := contDiffAt_radiusOfCurvature_of_unitSpeed hf
    (by rwa [add_assoc, show (1 : ℕ∞ω) + 2 = 3 from by norm_num]) hunit hκ
  have hρ := hρ1.of_le le_self_add; have hρ' := contDiffAt_deriv hρ1 le_rfl
  have hm1 : m + 1 ≤ n := le_trans (add_le_add_right (by norm_num) m) hmn
  have ht := contDiffAt_planarUnitTangent_of_unitSpeed hf hm1 hunit
  have hn := contDiffAt_planarUnitNormal_of_unitSpeed hf hm1 hunit
  have hden : ContDiffAt ℝ m (fun u ↦ 1 + deriv (radiusOfCurvature f) u ^ 2) s :=
    contDiffAt_const.add (hρ'.pow 2)
  have hden_ne : (1 : ℝ) + deriv (radiusOfCurvature f) s ^ 2 ≠ 0 := by positivity
  rw [show sesParam f = fun u ↦
      f u + (-(radiusOfCurvature f u * deriv (radiusOfCurvature f) u) /
          (1 + deriv (radiusOfCurvature f) u ^ 2)) • planarUnitTangent f u +
        (radiusOfCurvature f u / (1 + deriv (radiusOfCurvature f) u ^ 2)) •
          planarUnitNormal f u from funext (sesParam_def f)]
  exact ((hf.of_le (le_trans le_self_add hmn)).add
    ((((hρ.mul hρ').neg).div hden hden_ne).smul ht)).add ((hρ.div hden hden_ne).smul hn)

/-- Theorem 3.2(i) at regular non-inflection points: if `f` is `C^∞` and unit-speed near `s`
with nonzero curvature at `s`, then `sesParam f` is `C^∞` at `s`. -/
theorem contDiffAt_sesParam_of_curvature_ne_zero
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hf : ContDiffAt ℝ ∞ f s) (hunit : ∀ᶠ u in 𝓝 s, IsUnitSpeedAt f u)
    (hκ : planarSignedCurvature f s ≠ 0) :
    ContDiffAt ℝ ∞ (sesParam f) s :=
  contDiffAt_sesParam_of_le hf (by simp) hunit hκ

/-- Local factorization of a finite-order curvature zero: produces `m ≥ 1` and a `C^∞` function
`h` with `h s₀ ≠ 0` such that `κ s = (s - s₀)^m * h s` near `s₀`. -/
private lemma exists_curvature_factor_of_finiteOrder
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ}
    (hf : ContDiffAt ℝ ∞ f s₀) (hunit : ∀ᶠ u in 𝓝 s₀, IsUnitSpeedAt f u)
    (hfin : HasFiniteOrderCurvatureZeroAt f s₀) :
    ∃ (m : ℕ) (h : ℝ → ℝ), 1 ≤ m ∧ ContDiffAt ℝ ∞ h s₀ ∧ h s₀ ≠ 0 ∧
      (∀ᶠ s in 𝓝 s₀, planarSignedCurvature f s = (s - s₀) ^ m * h s) := by
  classical
  set κ := planarSignedCurvature f
  have hκC : ContDiffAt ℝ ∞ κ s₀ :=
    contDiffAt_planarSignedCurvature_of_unitSpeed hf (by simp) hunit
  obtain ⟨hκ0, m₀, hm₀_pos, hm₀_ne⟩ := (hasFiniteOrderCurvatureZeroAt_def f s₀).mp hfin
  have hex : ∃ m : ℕ, 1 ≤ m ∧ iteratedDeriv m κ s₀ ≠ 0 := ⟨m₀, hm₀_pos, hm₀_ne⟩
  set m := Nat.find hex; have hm_spec := Nat.find_spec hex
  have hzero : ∀ j < m, iteratedDeriv j κ s₀ = 0 := fun j hj ↦ by
    by_cases hj0 : j = 0
    · simpa [hj0, iteratedDeriv_zero] using hκ0
    · by_contra hne; have := Nat.find_min' hex ⟨Nat.pos_of_ne_zero hj0, hne⟩; omega
  obtain ⟨h, hhC, hhEq, hhVal⟩ := exists_hadamard_pow_factor m hκC hzero
  refine ⟨m, h, hm_spec.1, hhC, fun h0 ↦ hm_spec.2 (by rwa [h0, smul_zero] at hhVal),
    hhEq.mono fun _ hs ↦ by simpa [smul_eq_mul] using hs⟩

/-- Theorem 3.2(i) at finite-order inflection/undulation points (repaired sharp version
matching the Taylor-expansion proof): if `f` is `C^∞` and unit-speed near `s₀` and has a
finite-order curvature zero at `s₀`, then `sesParam f` extends to a `C^∞` curve `γ` near `s₀`
with `γ s₀ = f s₀` and `γ s = sesParam f s` on a punctured neighborhood of `s₀`. -/
theorem exists_smooth_ses_extension_at_finiteOrderCurvatureZero
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ}
    (hf : ContDiffAt ℝ ∞ f s₀) (hunit : ∀ᶠ u in 𝓝 s₀, IsUnitSpeedAt f u)
    (hfin : HasFiniteOrderCurvatureZeroAt f s₀) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
      ContDiffAt ℝ ∞ γ s₀ ∧ γ s₀ = f s₀ ∧ (∀ᶠ s in 𝓝[≠] s₀, γ s = sesParam f s) := by
  have hκC : ContDiffAt ℝ ∞ (planarSignedCurvature f) s₀ :=
    contDiffAt_planarSignedCurvature_of_unitSpeed hf (by simp) hunit
  obtain ⟨m, h, hm_pos, hhC, hh0_ne, hκ_eq⟩ :=
    exists_curvature_factor_of_finiteOrder hf hunit hfin
  have hh'C : ContDiffAt ℝ ∞ (deriv h) s₀ := contDiffAt_deriv hhC (by simp)
  have hf'C : ContDiffAt ℝ ∞ (deriv f) s₀ := contDiffAt_deriv hf (by simp)
  let Q : ℝ → ℝ := fun s ↦ (m : ℝ) * h s + (s - s₀) * deriv h s
  let D : ℝ → ℝ := fun s ↦ (s - s₀) ^ (2 * m + 2) * h s ^ 4 + Q s ^ 2
  let A : ℝ → ℝ := fun s ↦ (s - s₀) * h s * Q s / D s
  let B : ℝ → ℝ := fun s ↦ (s - s₀) ^ (m + 2) * h s ^ 3 / D s
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ f s + A s • deriv f s + B s • rot90 (deriv f s)
  have hD0_ne : D s₀ ≠ 0 := by
    have hQ0_ne : Q s₀ ≠ 0 := by
      rw [show Q s₀ = (m : ℝ) * h s₀ by simp [Q]]
      exact mul_ne_zero (by exact_mod_cast (by omega : m ≠ 0)) hh0_ne
    exact (show 0 < D s₀ by
      simp only [D, sub_self, zero_pow (by omega : 2 * m + 2 ≠ 0), zero_mul, zero_add]
      positivity).ne'
  have hQC : ContDiffAt ℝ ∞ Q s₀ :=
    (contDiffAt_const.mul hhC).add ((contDiffAt_id.sub contDiffAt_const).mul hh'C)
  have hDC : ContDiffAt ℝ ∞ D s₀ :=
    (((contDiffAt_id.sub contDiffAt_const).pow (2 * m + 2)).mul (hhC.pow 4)).add (hQC.pow 2)
  have hγC : ContDiffAt ℝ ∞ γ s₀ :=
    (hf.add ((((contDiffAt_id.sub contDiffAt_const).mul hhC).mul hQC).div hDC hD0_ne |>.smul
      hf'C)).add ((((contDiffAt_id.sub contDiffAt_const).pow (m + 2)).mul (hhC.pow 3)).div
        hDC hD0_ne |>.smul (contDiffAt_rot90 hf'C))
  have hκ'_eq : ∀ᶠ s in 𝓝 s₀, deriv (planarSignedCurvature f) s = (s - s₀) ^ (m - 1) * Q s := by
    filter_upwards [hκ_eq.eventually_nhds,
      eventually_differentiableAt_of_contDiffAt hhC (by simp)] with s hs_eq hs_diff
    have hpow : HasDerivAt (fun u : ℝ ↦ (u - s₀) ^ m) ((m : ℝ) * (s - s₀) ^ (m - 1)) s := by
      have h1 : HasDerivAt (fun u : ℝ ↦ u - s₀) 1 s := (hasDerivAt_id s).sub_const s₀
      convert h1.pow m using 1; ring
    rw [((hpow.mul hs_diff.hasDerivAt).congr_of_eventuallyEq hs_eq).deriv]
    have hmul : (s - s₀) ^ m = (s - s₀) ^ (m - 1) * (s - s₀) := by
      rw [← pow_succ, Nat.sub_add_cancel hm_pos]
    dsimp only [Q]; rw [hmul]; ring
  have hagree : ∀ᶠ s in 𝓝[≠] s₀, γ s = sesParam f s := by
    have hnhds := hunit.and (hκ_eq.and (hκ'_eq.and ((hhC.continuousAt.eventually_ne hh0_ne).and
      (eventually_differentiableAt_of_contDiffAt hκC (by simp)))))
    filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with s
      ⟨hunit_s, hκ_s, hκ'_s, hh_s, hκd_s⟩ hne
    have hsub_ne : s - s₀ ≠ 0 := sub_ne_zero.mpr hne
    have hκ_ne : planarSignedCurvature f s ≠ 0 := by
      rw [hκ_s]; exact mul_ne_zero (pow_ne_zero m hsub_ne) hh_s
    have hρ' : deriv (radiusOfCurvature f) s =
        -deriv (planarSignedCurvature f) s / planarSignedCurvature f s ^ 2 := by
      rw [show radiusOfCurvature f = (planarSignedCurvature f)⁻¹ from
        funext (radiusOfCurvature_def f), (hκd_s.hasDerivAt.inv hκ_ne).deriv]
    have hunit_s' := norm_deriv_eq_one_of_unitSpeed hunit_s
    rw [sesParam_def, planarUnitTangent_of_norm_deriv_eq_one hunit_s', planarUnitNormal_def,
      planarUnitTangent_of_norm_deriv_eq_one hunit_s', radiusOfCurvature_def, hρ']
    dsimp only [γ, A, B, D]
    set ks := planarSignedCurvature f s; set ks' := deriv (planarSignedCurvature f) s
    have hden1_ne : 1 + (-ks' / ks ^ 2) ^ 2 ≠ 0 := by positivity
    have hne_d : ks ^ 4 + ks' ^ 2 ≠ 0 := by positivity
    have hsub_m1_ne : (s - s₀) ^ (2 * m - 2) ≠ 0 := pow_ne_zero _ hsub_ne
    have hden_fac : ((s - s₀) ^ m * h s) ^ 4 + ((s - s₀) ^ (m - 1) * Q s) ^ 2 =
        (s - s₀) ^ (2 * m - 2) * ((s - s₀) ^ (2 * m + 2) * h s ^ 4 + Q s ^ 2) := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul,
        show m * 4 = (2 * m - 2) + (2 * m + 2) by omega,
        show (m - 1) * 2 = 2 * m - 2 by omega, pow_add]; ring
    congr 1
    · congr 1; congr 1
      have hstep : -(ks⁻¹ * (-ks' / ks ^ 2)) / (1 + (-ks' / ks ^ 2) ^ 2) =
          ks * ks' / (ks ^ 4 + ks' ^ 2) := by field_simp [hκ_ne, hden1_ne, hne_d]
      have hnum : (s - s₀) ^ m * h s * ((s - s₀) ^ (m - 1) * Q s) =
          (s - s₀) ^ (2 * m - 2) * ((s - s₀) * h s * Q s) := by
        have hp : (s - s₀) ^ m * (s - s₀) ^ (m - 1) = (s - s₀) ^ (2 * m - 2) * (s - s₀) := by
          rw [← pow_add, ← pow_succ]; congr 1; omega
        calc _ = ((s - s₀) ^ m * (s - s₀) ^ (m - 1)) * (h s * Q s) := by ring
          _ = _ := by rw [hp]; ring
      rw [hstep, hκ_s, hκ'_s, hden_fac, hnum, mul_div_mul_left _ _ hsub_m1_ne]
    · congr 1
      have hstep : ks⁻¹ / (1 + (-ks' / ks ^ 2) ^ 2) = ks ^ 3 / (ks ^ 4 + ks' ^ 2) := by
        field_simp [hκ_ne, hden1_ne, hne_d]
      have hnum : ((s - s₀) ^ m * h s) ^ 3 =
          (s - s₀) ^ (2 * m - 2) * ((s - s₀) ^ (m + 2) * h s ^ 3) := by
        rw [mul_pow, ← pow_mul, show m * 3 = (2 * m - 2) + (m + 2) by omega, pow_add]; ring
      rw [hstep, hκ_s, hκ'_s, hden_fac, hnum, mul_div_mul_left _ _ hsub_m1_ne]
  exact ⟨γ, hγC, by simp [γ, A, B, zero_pow (by omega : m + 2 ≠ 0)], hagree⟩

end Smoothness

/-! ### Section 3: Theorem 3.2(ii) — Singular Points and Cusps of `sesParam` -/

section SingularPointsAndCusps

/-- Vector field `W(u)` factoring `deriv (sesParam f) u = ρ''(u) • W(u)` on a unit-speed curve. -/
private noncomputable def sesVelocityFactor (f : ℝ → EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  let ρ := radiusOfCurvature f u
  let ρ' := deriv (radiusOfCurvature f) u
  (ρ / (1 + ρ' ^ 2) ^ 2) •
    ((ρ' ^ 2 - 1) • planarUnitTangent f u - (2 * ρ') • planarUnitNormal f u)

private lemma sesVelocityFactor_eq_lincomb (f : ℝ → EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    sesVelocityFactor f u =
      ((radiusOfCurvature f u / (1 + deriv (radiusOfCurvature f) u ^ 2) ^ 2) *
          (deriv (radiusOfCurvature f) u ^ 2 - 1)) • planarUnitTangent f u +
        ((radiusOfCurvature f u / (1 + deriv (radiusOfCurvature f) u ^ 2) ^ 2) *
          (-2 * deriv (radiusOfCurvature f) u)) • planarUnitNormal f u := by
  dsimp only [sesVelocityFactor]
  rw [smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]; congr 2; ring

/-- Exact Frenet derivative of `sesParam f`: `deriv (sesParam f) s = ρ''(s) • W(s)`. -/
private lemma hasDerivAt_sesParam_factor
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hf : ContDiffAt ℝ 4 f s) (hunit : ∀ᶠ u in 𝓝 s, IsUnitSpeedAt f u)
    (hκ : planarSignedCurvature f s ≠ 0) :
    HasDerivAt (sesParam f) (deriv (deriv (radiusOfCurvature f)) s • sesVelocityFactor f s) s := by
  have hs_unit := norm_deriv_eq_one_of_unitSpeed hunit.self_of_nhds
  have hf2 : ContDiffAt ℝ 2 f s := hf.of_le (by norm_num)
  have hf' : HasDerivAt f (deriv f s) s := (hf.differentiableAt (by norm_num)).hasDerivAt
  have hρC := contDiffAt_radiusOfCurvature_of_unitSpeed hf (m := 2) (by norm_num) hunit hκ
  have hρ_d := (hρC.differentiableAt (by norm_num)).hasDerivAt
  have hρ'_d := ((contDiffAt_deriv hρC (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have ht_d := hasDerivAt_planarUnitTangent_of_norm_deriv_eq_one hf2 hs_unit
  have hn_d := hasDerivAt_planarUnitNormal_of_norm_deriv_eq_one hf2 hs_unit
  set ρ := radiusOfCurvature f s; set ρ' := deriv (radiusOfCurvature f) s
  set ρ'' := deriv (deriv (radiusOfCurvature f)) s; set κ := planarSignedCurvature f s
  set t := planarUnitTangent f s; set n := planarUnitNormal f s
  have hden_ne : 1 + ρ' ^ 2 ≠ 0 := by positivity
  have hden_d : HasDerivAt (fun u ↦ 1 + deriv (radiusOfCurvature f) u ^ 2) (2 * ρ' * ρ'') s := by
    convert (hρ'_d.pow 2).const_add (1 : ℝ) using 1; ring
  rw [show sesParam f = fun u ↦
      f u + (-(radiusOfCurvature f u * deriv (radiusOfCurvature f) u) /
          (1 + deriv (radiusOfCurvature f) u ^ 2)) • planarUnitTangent f u +
        (radiusOfCurvature f u / (1 + deriv (radiusOfCurvature f) u ^ 2)) •
          planarUnitNormal f u from funext (sesParam_def f)]
  convert (hf'.add ((((hρ_d.mul hρ'_d).neg).div hden_d hden_ne).smul ht_d)).add
    ((hρ_d.div hden_d hden_ne).smul hn_d) using 1
  have hρk : ρ * κ = 1 := by
    change radiusOfCurvature f s * κ = 1; rw [radiusOfCurvature_def, inv_mul_cancel₀ hκ]
  rw [(planarUnitTangent_of_norm_deriv_eq_one hs_unit).symm, sesVelocityFactor_eq_lincomb]
  have hcoeff_t :
      1 + (-(ρ' * ρ' + ρ * ρ'') * (1 + ρ' ^ 2) - -(ρ * ρ') * (2 * ρ' * ρ'')) /
          (1 + ρ' ^ 2) ^ 2 + ρ / (1 + ρ' ^ 2) * (-κ) =
      ρ'' * (ρ / (1 + ρ' ^ 2) ^ 2 * (ρ' ^ 2 - 1)) := by
    have h1 : ρ / (1 + ρ' ^ 2) * (-κ) = -(1 / (1 + ρ' ^ 2)) := by
      calc _ = -(ρ * κ) / (1 + ρ' ^ 2) := by ring
        _ = _ := by rw [hρk, neg_div]
    rw [h1]; field_simp [hden_ne]; ring
  have hcoeff_n :
      -(ρ * ρ') / (1 + ρ' ^ 2) * κ +
        (ρ' * (1 + ρ' ^ 2) - ρ * (2 * ρ' * ρ'')) / (1 + ρ' ^ 2) ^ 2 =
      ρ'' * (ρ / (1 + ρ' ^ 2) ^ 2 * (-2 * ρ')) := by
    have h2 : -(ρ * ρ') / (1 + ρ' ^ 2) * κ = -ρ' / (1 + ρ' ^ 2) := by
      calc _ = -((ρ * κ) * ρ') / (1 + ρ' ^ 2) := by ring
        _ = _ := by rw [hρk, one_mul]
    rw [h2]; field_simp [hden_ne]; ring
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, Pi.div_apply, Pi.neg_apply, Pi.mul_apply, smul_eq_mul]
  linarith [congr_arg (· * t i) hcoeff_t, congr_arg (· * n i) hcoeff_n]

/-- Exact derivative formula for `sesParam f` in the Frenet frame on a `C⁴` unit-speed curve
with nonzero curvature:
$$\gamma_{\mathrm{SES}}'(s) = \frac{\rho(s)\rho''(s)}{(1 + \rho'(s)^2)^2}
  \big((\rho'(s)^2 - 1)\,\mathbbm{t}(s) - 2\rho'(s)\,\mathbbm{n}(s)\big).$$ -/
theorem deriv_sesParam
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hf : ContDiffAt ℝ 4 f s) (hunit : ∀ᶠ u in 𝓝 s, IsUnitSpeedAt f u)
    (hκ : planarSignedCurvature f s ≠ 0) :
    deriv (sesParam f) s =
      (radiusOfCurvature f s * deriv (deriv (radiusOfCurvature f)) s /
        (1 + deriv (radiusOfCurvature f) s ^ 2) ^ 2) •
        ((deriv (radiusOfCurvature f) s ^ 2 - 1) • planarUnitTangent f s -
          (2 * deriv (radiusOfCurvature f) s) • planarUnitNormal f s) := by
  rw [(hasDerivAt_sesParam_factor hf hunit hκ).deriv, sesVelocityFactor, smul_smul]; congr 1; ring

/-- Theorem 3.2(ii), first part: at a regular point `s` of a `C⁴` unit-speed curve with nonzero
curvature, `sesParam f` is singular at `s` if and only if $\rho''(s) = 0$. -/
theorem sesParam_singular_iff
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hf : ContDiffAt ℝ 4 f s) (hunit : ∀ᶠ u in 𝓝 s, IsUnitSpeedAt f u)
    (hκ : planarSignedCurvature f s ≠ 0) :
    deriv (sesParam f) s = 0 ↔ deriv (deriv (radiusOfCurvature f)) s = 0 := by
  rw [deriv_sesParam hf hunit hκ, smul_eq_zero]
  have hf'_ne := deriv_ne_zero_of_unitSpeed hunit.self_of_nhds
  have hvec_ne : (deriv (radiusOfCurvature f) s ^ 2 - 1) • planarUnitTangent f s -
      (2 * deriv (radiusOfCurvature f) s) • planarUnitNormal f s ≠ 0 := fun h0 ↦ by
    have h0' : (deriv (radiusOfCurvature f) s ^ 2 - 1) • planarUnitTangent f s +
        (-(2 * deriv (radiusOfCurvature f) s)) • planarUnitNormal f s = 0 := by
      simpa [sub_eq_add_neg, neg_smul] using h0
    obtain ⟨h1, h2⟩ := (lincomb_tangent_normal_eq_zero_iff hf'_ne _ _).mp h0'
    nlinarith
  have hρ_ne : radiusOfCurvature f s ≠ 0 := by rw [radiusOfCurvature_def]; exact inv_ne_zero hκ
  have hden_ne : (1 + deriv (radiusOfCurvature f) s ^ 2) ^ 2 ≠ 0 := by positivity
  simp only [hvec_ne, or_false, div_eq_zero_iff, hden_ne, mul_eq_zero, hρ_ne, false_or]

/-- Derivative of `sesVelocityFactor f` on a `C⁵` unit-speed curve with nonzero curvature. -/
private lemma hasDerivAt_sesVelocityFactor
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hf : ContDiffAt ℝ 5 f s) (hunit : ∀ᶠ u in 𝓝 s, IsUnitSpeedAt f u)
    (hκ : planarSignedCurvature f s ≠ 0) :
    let ρ := radiusOfCurvature f s
    let ρ' := deriv (radiusOfCurvature f) s
    let ρ'' := deriv (deriv (radiusOfCurvature f)) s
    let κ := planarSignedCurvature f s
    let D := 1 + ρ' ^ 2
    let c' := (ρ' * D - 4 * ρ * ρ' * ρ'') / D ^ 3
    HasDerivAt (sesVelocityFactor f)
      ((c' * (ρ' ^ 2 - 1) + (ρ / D ^ 2) * (2 * ρ' * ρ'' + 2 * ρ' * κ)) •
          planarUnitTangent f s +
        (c' * (-2 * ρ') + (ρ / D ^ 2) * ((ρ' ^ 2 - 1) * κ - 2 * ρ'')) •
          planarUnitNormal f s) s := by
  have hs_unit := norm_deriv_eq_one_of_unitSpeed hunit.self_of_nhds
  have hf2 : ContDiffAt ℝ 2 f s := hf.of_le (by norm_num)
  have hρC := contDiffAt_radiusOfCurvature_of_unitSpeed hf (m := 3) (by norm_num) hunit hκ
  have hρ_d := (hρC.differentiableAt (by norm_num)).hasDerivAt
  have hρ'_d := ((contDiffAt_deriv (m := 2) hρC (by norm_num)).differentiableAt
    (by norm_num)).hasDerivAt
  have ht_d := hasDerivAt_planarUnitTangent_of_norm_deriv_eq_one hf2 hs_unit
  have hn_d := hasDerivAt_planarUnitNormal_of_norm_deriv_eq_one hf2 hs_unit
  set ρ := radiusOfCurvature f s; set ρ' := deriv (radiusOfCurvature f) s
  set ρ'' := deriv (deriv (radiusOfCurvature f)) s; set D := 1 + ρ' ^ 2
  have hD_ne : D ≠ 0 := by positivity
  have hD_d : HasDerivAt (fun u ↦ 1 + deriv (radiusOfCurvature f) u ^ 2) (2 * ρ' * ρ'') s := by
    convert (hρ'_d.pow 2).const_add (1 : ℝ) using 1; ring
  have hD2_d : HasDerivAt (fun u ↦ (1 + deriv (radiusOfCurvature f) u ^ 2) ^ 2)
      (2 * D * (2 * ρ' * ρ'')) s := by convert hD_d.pow 2 using 1; ring
  have hc_d : HasDerivAt
      (fun u ↦ radiusOfCurvature f u / (1 + deriv (radiusOfCurvature f) u ^ 2) ^ 2)
      ((ρ' * D - 4 * ρ * ρ' * ρ'') / D ^ 3) s := by
    convert hρ_d.div hD2_d (pow_ne_zero 2 hD_ne) using 1; field_simp [hD_ne]; ring
  have ha_d : HasDerivAt (fun u ↦ deriv (radiusOfCurvature f) u ^ 2 - 1) (2 * ρ' * ρ'') s := by
    convert (hρ'_d.pow 2).sub_const 1 using 1; ring
  have hprod : HasDerivAt (sesVelocityFactor f) _ s :=
    hc_d.smul ((ha_d.smul ht_d).sub ((hρ'_d.const_mul 2).smul hn_d))
  convert hprod using 1
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Local equality `deriv (sesParam f) =ᶠ[𝓝 s] fun u ↦ ρ''(u) • sesVelocityFactor f u`. -/
private lemma deriv_sesParam_eventuallyEq
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hf : ContDiffAt ℝ 5 f s) (hunit : ∀ᶠ u in 𝓝 s, IsUnitSpeedAt f u)
    (hκ : planarSignedCurvature f s ≠ 0) :
    deriv (sesParam f) =ᶠ[𝓝 s]
      fun u ↦ deriv (deriv (radiusOfCurvature f)) u • sesVelocityFactor f u := by
  have hf_nhds := (hf.of_le (by norm_num : (4 : ℕ∞ω) ≤ 5)).eventually (by simp)
  have hκC := contDiffAt_planarSignedCurvature_of_unitSpeed hf (m := 3) (by norm_num) hunit
  filter_upwards [hf_nhds, hunit.eventually_nhds, hκC.continuousAt.eventually_ne hκ] with
    u hfu hu_unit huκ
  exact (hasDerivAt_sesParam_factor hfu hu_unit huκ).deriv

/-- Cross-product formula for `sesVelocityFactor f s` and its derivative `W'`:
`planarCross W W' = ρ * (1 + ρ'^2 + 2ρρ'') / (1 + ρ'^2)^3`. -/
private lemma planarCross_sesVelocityFactor_deriv
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hf : ContDiffAt ℝ 5 f s) (hunit : ∀ᶠ u in 𝓝 s, IsUnitSpeedAt f u)
    (hκ : planarSignedCurvature f s ≠ 0) :
    planarCross (sesVelocityFactor f s) (deriv (sesVelocityFactor f) s) =
      radiusOfCurvature f s *
        (1 + deriv (radiusOfCurvature f) s ^ 2 +
          2 * radiusOfCurvature f s * deriv (deriv (radiusOfCurvature f)) s) /
        (1 + deriv (radiusOfCurvature f) s ^ 2) ^ 3 := by
  rw [sesVelocityFactor_eq_lincomb, (hasDerivAt_sesVelocityFactor hf hunit hκ).deriv,
    planarCross_lincomb_tangent_normal (deriv_ne_zero_of_unitSpeed hunit.self_of_nhds)]
  set ρ := radiusOfCurvature f s; set ρ' := deriv (radiusOfCurvature f) s
  set ρ'' := deriv (deriv (radiusOfCurvature f)) s; set κ := planarSignedCurvature f s
  set D := 1 + ρ' ^ 2
  have hD_ne : D ≠ 0 := by positivity
  have hρk : ρ * κ = 1 := by
    change radiusOfCurvature f s * κ = 1; rw [radiusOfCurvature_def, inv_mul_cancel₀ hκ]
  have hstep :
      ρ / D ^ 2 * (ρ' ^ 2 - 1) *
          ((ρ' * D - 4 * ρ * ρ' * ρ'') / D ^ 3 * (-2 * ρ') +
            ρ / D ^ 2 * ((ρ' ^ 2 - 1) * κ - 2 * ρ'')) -
        ρ / D ^ 2 * (-2 * ρ') *
          ((ρ' * D - 4 * ρ * ρ' * ρ'') / D ^ 3 * (ρ' ^ 2 - 1) +
            ρ / D ^ 2 * (2 * ρ' * ρ'' + 2 * ρ' * κ)) =
      ρ * ((ρ * κ) * ((ρ' ^ 2 - 1) ^ 2 + 4 * ρ' ^ 2) + 2 * ρ * ρ'' * D) / D ^ 4 := by
    dsimp only [D]; field_simp [hD_ne]; ring
  rw [hstep, hρk, one_mul, show (ρ' ^ 2 - 1) ^ 2 + 4 * ρ' ^ 2 = D ^ 2 by dsimp only [D]; ring]
  field_simp [hD_ne]

/-- Smoothness of `sesVelocityFactor f` of order `m` when `f` is `C^{m+3}` and unit-speed. -/
private lemma contDiffAt_sesVelocityFactor
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {m n : ℕ∞ω} {s : ℝ}
    (hf : ContDiffAt ℝ n f s) (hmn : m + 3 ≤ n)
    (hunit : ∀ᶠ u in 𝓝 s, IsUnitSpeedAt f u) (hκ : planarSignedCurvature f s ≠ 0) :
    ContDiffAt ℝ m (sesVelocityFactor f) s := by
  have hρ1 := contDiffAt_radiusOfCurvature_of_unitSpeed hf
    (by rwa [add_assoc, show (1 : ℕ∞ω) + 2 = 3 from by norm_num]) hunit hκ
  have hρ' := contDiffAt_deriv hρ1 le_rfl
  have hm1 : m + 1 ≤ n := le_trans (add_le_add_right (by norm_num) m) hmn
  have hden : ContDiffAt ℝ m (fun u ↦ (1 + deriv (radiusOfCurvature f) u ^ 2) ^ 2) s :=
    (contDiffAt_const.add (hρ'.pow 2)).pow 2
  exact ((hρ1.of_le le_self_add).div hden (by positivity)).smul
    ((((hρ'.pow 2).sub contDiffAt_const).smul
        (contDiffAt_planarUnitTangent_of_unitSpeed hf hm1 hunit)).sub
      ((contDiffAt_const.mul hρ').smul (contDiffAt_planarUnitNormal_of_unitSpeed hf hm1 hunit)))

/-- Exact cross-product formula at a singular point (`ρ''(s) = 0`) of `sesParam f`:
`planarCross (sesParam'' s) (sesParam''' s) = 2 * ρ(s) * ρ'''(s)^2 / (1 + ρ'(s)^2)^2`. -/
private lemma planarCross_sesParam_second_third_of_singular
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hf : ContDiffAt ℝ 6 f s) (hunit : ∀ᶠ u in 𝓝 s, IsUnitSpeedAt f u)
    (hκ : planarSignedCurvature f s ≠ 0) (hρ'' : deriv (deriv (radiusOfCurvature f)) s = 0) :
    planarCross (iteratedDeriv 2 (sesParam f) s) (iteratedDeriv 3 (sesParam f) s) =
      2 * radiusOfCurvature f s * iteratedDeriv 3 (radiusOfCurvature f) s ^ 2 /
        (1 + deriv (radiusOfCurvature f) s ^ 2) ^ 2 := by
  have hρC := contDiffAt_radiusOfCurvature_of_unitSpeed hf (m := 4) (by norm_num) hunit hκ
  have hr2C : ContDiffAt ℝ 2 (deriv (deriv (radiusOfCurvature f))) s := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using
      contDiffAt_iteratedDeriv 2 hρC (m := 2) (by norm_num)
  have hWC := contDiffAt_sesVelocityFactor hf (m := 2) (by norm_num) hunit hκ
  have hg' := deriv_sesParam_eventuallyEq (hf.of_le (by norm_num)) hunit hκ
  have hg2_eq : iteratedDeriv 2 (sesParam f) =ᶠ[𝓝 s] fun u ↦
      deriv (deriv (deriv (radiusOfCurvature f))) u • sesVelocityFactor f u +
        deriv (deriv (radiusOfCurvature f)) u • deriv (sesVelocityFactor f) u := by
    filter_upwards [hg'.eventually_nhds,
      eventually_differentiableAt_of_contDiffAt hr2C (by norm_num),
      eventually_differentiableAt_of_contDiffAt hWC (by norm_num)] with u hu hru hWu
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      ((hru.hasDerivAt.smul hWu.hasDerivAt).congr_of_eventuallyEq hu).deriv, add_comm]
  have hr3 : HasDerivAt (deriv (deriv (radiusOfCurvature f)))
      (iteratedDeriv 3 (radiusOfCurvature f) s) s := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hasDerivAt_iteratedDeriv 2 hρC (by norm_num)
  have hr4 : HasDerivAt (deriv (deriv (deriv (radiusOfCurvature f))))
      (iteratedDeriv 4 (radiusOfCurvature f) s) s := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hasDerivAt_iteratedDeriv 3 hρC (by norm_num)
  have hW_d := (hWC.differentiableAt (by norm_num)).hasDerivAt
  have hW'_d : HasDerivAt (deriv (sesVelocityFactor f))
      (iteratedDeriv 2 (sesVelocityFactor f) s) s := by
    simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv 1 hWC le_rfl
  have h2 : iteratedDeriv 2 (sesParam f) s =
      iteratedDeriv 3 (radiusOfCurvature f) s • sesVelocityFactor f s := by
    have h := hg2_eq.self_of_nhds; dsimp only at h
    rw [h, hr3.deriv, hρ'', zero_smul, add_zero]
  have h3 : iteratedDeriv 3 (sesParam f) s =
      iteratedDeriv 4 (radiusOfCurvature f) s • sesVelocityFactor f s +
        (2 * iteratedDeriv 3 (radiusOfCurvature f) s) • deriv (sesVelocityFactor f) s := by
    rw [iteratedDeriv_succ,
      (((hr4.smul hW_d).add (hr3.smul hW'_d)).congr_of_eventuallyEq hg2_eq).deriv,
      hr3.deriv, hρ'', zero_smul, zero_add]
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [h2, h3, planarCross_add_right, planarCross_smul_left, planarCross_smul_right,
    planarCross_self, mul_zero, mul_zero, zero_add, planarCross_smul_left, planarCross_smul_right,
    planarCross_sesVelocityFactor_deriv (hf.of_le (by norm_num)) hunit hκ, hρ'']
  have hden_ne : 1 + deriv (radiusOfCurvature f) s ^ 2 ≠ 0 := by positivity
  field_simp [hden_ne]; ring

/-- Theorem 3.2(ii), second part: at a regular point `s` of a `C⁶` unit-speed curve with nonzero
curvature, `sesParam f` has an ordinary cusp at `s` if and only if
$\rho''(s) = 0$ and $\rho'''(s) \neq 0$. -/
theorem sesParam_isCuspAt_iff
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hf : ContDiffAt ℝ 6 f s) (hunit : ∀ᶠ u in 𝓝 s, IsUnitSpeedAt f u)
    (hκ : planarSignedCurvature f s ≠ 0) :
    IsCuspAt (sesParam f) s ↔
      deriv (deriv (radiusOfCurvature f)) s = 0 ∧
        iteratedDeriv 3 (radiusOfCurvature f) s ≠ 0 := by
  rw [isCuspAt_iff, sesParam_singular_iff (hf.of_le (by norm_num)) hunit hκ]
  constructor
  · rintro ⟨hρ'', hcross⟩; refine ⟨hρ'', fun h3 ↦ ?_⟩
    rw [planarCross_sesParam_second_third_of_singular hf hunit hκ hρ'', h3] at hcross
    simp at hcross
  · rintro ⟨hρ'', h3⟩; refine ⟨hρ'', ?_⟩
    rw [planarCross_sesParam_second_third_of_singular hf hunit hκ hρ'']
    have hρ_ne : radiusOfCurvature f s ≠ 0 := by rw [radiusOfCurvature_def]; exact inv_ne_zero hκ
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hρ_ne) (pow_ne_zero 2 h3))
      (by positivity)

end SingularPointsAndCusps

/-! ### Section 4: Theorem 3.2(iii) — Ordinary Cusps of `f` and Eq. (3.2) -/

section CuspBehavior

/-- The canonical ordinary cusp curve $t \mapsto (t^2, t^3)$. -/
def cuspModel (t : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t ^ 2, t ^ 3]

/-- Definitional unfolding of `cuspModel`. -/
theorem cuspModel_def (t : ℝ) : cuspModel t = WithLp.toLp 2 ![t ^ 2, t ^ 3] := by rfl

/-- The explicit smooth parameterization of the singular evolutoids set of `cuspModel`,
repairing the denominator typo in eq. (3.2) ($4 + 81 t^2 + 324 t^4$ in the second coordinate):
$$t \mapsto \left(t^2 \cdot \frac{-8 - 54 t^2 + 243 t^4}{8 + 162 t^2 + 648 t^4},\;
  t^3 \cdot \frac{4 - 27 t^2 + 81 t^4}{4 + 81 t^2 + 324 t^4}\right).$$ -/
noncomputable def cuspModelSES (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![t ^ 2 * (-8 - 54 * t ^ 2 + 243 * t ^ 4) / (8 + 162 * t ^ 2 + 648 * t ^ 4),
      t ^ 3 * (4 - 27 * t ^ 2 + 81 * t ^ 4) / (4 + 81 * t ^ 2 + 324 * t ^ 4)]

/-- Definitional unfolding of `cuspModelSES`. -/
theorem cuspModelSES_def (t : ℝ) :
    cuspModelSES t =
      WithLp.toLp 2
        ![t ^ 2 * (-8 - 54 * t ^ 2 + 243 * t ^ 4) / (8 + 162 * t ^ 2 + 648 * t ^ 4),
          t ^ 3 * (4 - 27 * t ^ 2 + 81 * t ^ 4) / (4 + 81 * t ^ 2 + 324 * t ^ 4)] := by rfl

private lemma hasDerivAt_toLp2 {a b : ℝ → ℝ} {a' b' t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 ![a s, b s]) (WithLp.toLp 2 ![a', b']) t := by
  have hfun : (fun s ↦ WithLp.toLp 2 ![a s, b s]) =
      fun s ↦ a s • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        b s • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext s i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  have hval : WithLp.toLp 2 ![a', b'] =
      a' • EuclideanSpace.basisFun (Fin 2) ℝ 0 + b' • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  rw [hfun, hval]; exact (ha.smul_const _).add (hb.smul_const _)

private lemma deriv_cuspModel (t : ℝ) :
    deriv cuspModel t = WithLp.toLp 2 ![2 * t, 3 * t ^ 2] :=
  (hasDerivAt_toLp2 (by simpa using hasDerivAt_pow 2 t)
    (by simpa using hasDerivAt_pow 3 t)).deriv

private lemma iteratedDeriv_two_cuspModel (t : ℝ) :
    iteratedDeriv 2 cuspModel t = WithLp.toLp 2 ![2, 6 * t] := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv cuspModel = _ from funext deriv_cuspModel]
  exact (hasDerivAt_toLp2 (by simpa using (hasDerivAt_id t).const_mul 2)
    (by convert (hasDerivAt_pow 2 t).const_mul (3 : ℝ) using 1; ring)).deriv

private lemma iteratedDeriv_three_cuspModel (t : ℝ) :
    iteratedDeriv 3 cuspModel t = WithLp.toLp 2 ![0, 6] := by
  rw [iteratedDeriv_succ,
    show iteratedDeriv 2 cuspModel = _ from funext iteratedDeriv_two_cuspModel]
  exact (hasDerivAt_toLp2 (hasDerivAt_const t 2)
    (by simpa using (hasDerivAt_id t).const_mul 6)).deriv

/-- The canonical cusp `cuspModel` has an ordinary cusp at `t = 0`. -/
theorem isCuspAt_cuspModel : IsCuspAt cuspModel 0 := by
  rw [isCuspAt_iff, deriv_cuspModel, iteratedDeriv_two_cuspModel, iteratedDeriv_three_cuspModel,
    planarCross_def]
  exact ⟨by ext i; fin_cases i <;> simp, by norm_num⟩

/-- Repaired equation (3.2): for all `t ≠ 0`, `sesParamRational cuspModel t = cuspModelSES t`. -/
theorem sesParamRational_cuspModel {t : ℝ} (ht : t ≠ 0) :
    sesParamRational cuspModel t = cuspModelSES t := by
  rw [sesParamRational_def, cuspModelSES_def, cuspModel_def, deriv_cuspModel,
    iteratedDeriv_two_cuspModel, iteratedDeriv_three_cuspModel]
  have hnorm : ‖WithLp.toLp 2 ![2 * t, 3 * t ^ 2]‖ ^ 2 = 4 * t ^ 2 + 9 * t ^ 4 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two]; ring
  have hcross1 : planarCross (WithLp.toLp 2 ![2 * t, 3 * t ^ 2])
      (WithLp.toLp 2 ![2, 6 * t]) = 6 * t ^ 2 := by rw [planarCross_def]; simp; ring
  have hcross2 : planarCross (WithLp.toLp 2 ![2 * t, 3 * t ^ 2])
      (WithLp.toLp 2 ![0, 6]) = 12 * t := by rw [planarCross_def]; simp; ring
  have hinner : inner ℝ (WithLp.toLp 2 ![2 * t, 3 * t ^ 2]) (WithLp.toLp 2 ![2, 6 * t]) =
      4 * t + 18 * t ^ 3 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_two]; ring
  have hrot : rot90 (WithLp.toLp 2 ![2 * t, 3 * t ^ 2]) = WithLp.toLp 2 ![-(3 * t ^ 2), 2 * t] := by
    ext i; fin_cases i <;> simp [rot90_apply_zero, rot90_apply_one]
  dsimp only; rw [hnorm, hcross1, hcross2, hinner, hrot]
  have hd1 : (6 * t ^ 2) ^ 4 +
      (3 / 2 * (2 * (4 * t + 18 * t ^ 3)) * (6 * t ^ 2) - (4 * t ^ 2 + 9 * t ^ 4) * (12 * t)) ^ 2 =
      144 * t ^ 6 * (4 + 81 * t ^ 2 + 324 * t ^ 4) := by ring
  have hd2_ne : 4 + 81 * t ^ 2 + 324 * t ^ 4 ≠ 0 := by positivity
  have hd3_ne : 8 + 162 * t ^ 2 + 648 * t ^ 4 ≠ 0 := by positivity
  have ht6 : t ^ 6 ≠ 0 := pow_ne_zero 6 ht
  ext i; fin_cases i
  · change t ^ 2 + _ * (_ * (2 * t) + _ * -(3 * t ^ 2)) =
      t ^ 2 * (-8 - 54 * t ^ 2 + 243 * t ^ 4) / (8 + 162 * t ^ 2 + 648 * t ^ 4)
    rw [hd1]; field_simp [ht6, hd2_ne, hd3_ne]; ring
  · change t ^ 3 + _ * (_ * (3 * t ^ 2) + _ * (2 * t)) =
      t ^ 3 * (4 - 27 * t ^ 2 + 81 * t ^ 4) / (4 + 81 * t ^ 2 + 324 * t ^ 4)
    rw [hd1]; field_simp [ht6, hd2_ne]; ring

/-- The explicit SES curve `cuspModelSES` of the canonical cusp is `C^∞` everywhere, passes
through the origin at `t = 0`, and has an ordinary cusp at `t = 0`. -/
theorem isCuspAt_cuspModelSES :
    ContDiff ℝ ∞ cuspModelSES ∧ cuspModelSES 0 = cuspModel 0 ∧ IsCuspAt cuspModelSES 0 := by
  let p : ℝ → ℝ := fun t ↦ (-8 - 54 * t ^ 2 + 243 * t ^ 4) / (8 + 162 * t ^ 2 + 648 * t ^ 4)
  let q : ℝ → ℝ := fun t ↦ (4 - 27 * t ^ 2 + 81 * t ^ 4) / (4 + 81 * t ^ 2 + 324 * t ^ 4)
  have hpC : ContDiff ℝ ∞ p := ContDiff.div (by fun_prop) (by fun_prop) (fun _ ↦ by positivity)
  have hqC : ContDiff ℝ ∞ q := ContDiff.div (by fun_prop) (by fun_prop) (fun _ ↦ by positivity)
  let x : ℝ → ℝ := (fun t : ℝ ↦ t ^ 2) * p; let y : ℝ → ℝ := (fun t : ℝ ↦ t ^ 3) * q
  have hxC : ContDiff ℝ ∞ x := (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ ↦ t ^ 2)).mul hpC
  have hyC : ContDiff ℝ ∞ y := (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ ↦ t ^ 3)).mul hqC
  have hfun : cuspModelSES =
      fun t ↦ x t • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        y t • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext t i; fin_cases i <;>
      simp [cuspModelSES_def, x, y, p, q, mul_div_assoc, EuclideanSpace.basisFun_apply]
  have hpow0 : ∀ k m : ℕ, iteratedDeriv k (fun t : ℝ ↦ t ^ m) (0 : ℝ) =
      if k = m then (m.factorial : ℝ) else 0 := fun k m ↦ by
    rw [iteratedDeriv_fun_pow_zero]; split_ifs <;> simp
  have hx1 : deriv x 0 = 0 := by
    rw [← iteratedDeriv_one, iteratedDeriv_mul (by fun_prop) (hpC.contDiffAt.of_le (by simp))]
    simp [hpow0]
  have hy1 : deriv y 0 = 0 := by
    rw [← iteratedDeriv_one, iteratedDeriv_mul (by fun_prop) (hqC.contDiffAt.of_le (by simp))]
    simp [hpow0]
  have hx2 : iteratedDeriv 2 x 0 = -2 := by
    rw [iteratedDeriv_mul (by fun_prop) (hpC.contDiffAt.of_le (by simp))]; simp [hpow0, p]
  have hy2 : iteratedDeriv 2 y 0 = 0 := by
    rw [iteratedDeriv_mul (by fun_prop) (hqC.contDiffAt.of_le (by simp))]; simp [hpow0]
  have hy3 : iteratedDeriv 3 y 0 = 6 := by
    rw [iteratedDeriv_mul (by fun_prop) (hqC.contDiffAt.of_le (by simp))]; simp [hpow0, q]; norm_num
  have hiter_coord : ∀ k : ℕ, iteratedDeriv k cuspModelSES 0 =
      iteratedDeriv k x 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        iteratedDeriv k y 0 • EuclideanSpace.basisFun (Fin 2) ℝ 1 := fun k ↦ by
    have hx_k : ContDiffAt ℝ k (fun t ↦ x t • EuclideanSpace.basisFun (Fin 2) ℝ 0) 0 :=
      (hxC.contDiffAt.of_le (by simp)).smul contDiffAt_const
    have hy_k : ContDiffAt ℝ k (fun t ↦ y t • EuclideanSpace.basisFun (Fin 2) ℝ 1) 0 :=
      (hyC.contDiffAt.of_le (by simp)).smul contDiffAt_const
    rw [hfun, iteratedDeriv_fun_add hx_k hy_k,
      iteratedDeriv_smul_const (hxC.contDiffAt.of_le (by simp)),
      iteratedDeriv_smul_const (hyC.contDiffAt.of_le (by simp))]
  refine ⟨by rw [hfun]; exact (hxC.smul contDiff_const).add (hyC.smul contDiff_const),
    by ext i; fin_cases i <;> simp [cuspModelSES_def, cuspModel_def],
    (isCuspAt_iff _ _).mpr ⟨?_, ?_⟩⟩
  · rw [← iteratedDeriv_one, hiter_coord 1, iteratedDeriv_one, iteratedDeriv_one, hx1, hy1]; simp
  · rw [hiter_coord 2, hiter_coord 3, hx2, hy2, hy3, planarCross_def]
    simp [EuclideanSpace.basisFun_apply]

/-- Helper computing `iteratedDeriv k (fun t ↦ (t - t₀)^2 • g t) t₀` for `k = 1, 2, 3`. -/
private lemma iteratedDeriv_sq_smul_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {t₀ : ℝ} (hg : ContDiffAt ℝ 3 g t₀) :
    deriv (fun t ↦ (t - t₀) ^ 2 • g t) t₀ = 0 ∧
    iteratedDeriv 2 (fun t ↦ (t - t₀) ^ 2 • g t) t₀ = (2 : ℝ) • g t₀ ∧
    iteratedDeriv 3 (fun t ↦ (t - t₀) ^ 2 • g t) t₀ = (6 : ℝ) • deriv g t₀ := by
  have hpow : ∀ k : ℕ, iteratedDeriv k (fun t : ℝ ↦ (t - t₀) ^ 2) t₀ =
      if k = 2 then (2 : ℝ) else 0 := fun k ↦ by
    rw [congr_fun (iteratedDeriv_comp_sub_const k (fun z : ℝ ↦ z ^ 2) t₀) t₀, sub_self,
      iteratedDeriv_fun_pow_zero]; split_ifs <;> simp [Nat.factorial]
  have hleib : ∀ k ≤ 3, iteratedDeriv k (fun t ↦ (t - t₀) ^ 2 • g t) t₀ =
      ∑ i ∈ Finset.range (k + 1),
        k.choose i • iteratedDeriv i (fun t : ℝ ↦ (t - t₀) ^ 2) t₀ •
          iteratedDeriv (k - i) g t₀ := fun k hk ↦ by
    have h1 := iteratedDerivWithin_smul (s := Set.univ) (Set.mem_univ t₀) uniqueDiffOn_univ
      (f := fun t : ℝ ↦ (t - t₀) ^ 2) (g := g) (n := k) (by fun_prop)
      (hg.of_le (by exact_mod_cast hk)).contDiffWithinAt
    simp only [iteratedDerivWithin_univ] at h1; exact h1
  refine ⟨by rw [← iteratedDeriv_one, hleib 1 (by norm_num)]; simp [hpow],
    by rw [hleib 2 (by norm_num)]; simp [hpow, iteratedDeriv_zero], ?_⟩
  rw [hleib 3 (by norm_num), Finset.sum_eq_single 2]
  · simp only [hpow, ite_true, Nat.reduceSub, iteratedDeriv_one, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul]; norm_num
  · intro i _ hi2; simp [hpow, hi2]
  · intro h2; simp at h2

/-- Theorem 3.2(iii) in full generality: if `f` is `C^∞` at `t₀` and has an ordinary cusp at
`t₀`, then `sesParamRational f` extends smoothly across `t₀` to a `C^∞` curve `γ` satisfying
`γ t₀ = f t₀`, `γ t = sesParamRational f t` on a punctured neighborhood of `t₀`, and
`IsCuspAt γ t₀` (with `planarCross (γ'' t₀) (γ''' t₀) = -planarCross (f'' t₀) (f''' t₀)`). -/
theorem isCuspAt_ses_of_isCuspAt
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ}
    (hf : ContDiffAt ℝ ∞ f t₀) (hcusp : IsCuspAt f t₀) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
      ContDiffAt ℝ ∞ γ t₀ ∧ γ t₀ = f t₀ ∧
      (∀ᶠ t in 𝓝[≠] t₀, γ t = sesParamRational f t) ∧ IsCuspAt γ t₀ := by
  obtain ⟨hf'0, hcross0⟩ := (isCuspAt_iff f t₀).mp hcusp
  obtain ⟨u, huC, huEq, huDeriv⟩ := exists_hadamard_factor (contDiffAt_deriv hf (by simp)) hf'0
  have hu0 : u t₀ = iteratedDeriv 2 f t₀ := by
    have h := huDeriv 0; rw [iteratedDeriv_succ', iteratedDeriv_zero, iteratedDeriv_zero] at h
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using h.symm
  have hu'0 : (2 : ℝ) • deriv u t₀ = iteratedDeriv 3 f t₀ := by
    have h := huDeriv 1; rw [← iteratedDeriv_succ', iteratedDeriv_one] at h; simpa using h.symm
  have hu'C : ContDiffAt ℝ ∞ (deriv u) t₀ := contDiffAt_deriv huC (by simp)
  have hu''C : ContDiffAt ℝ ∞ (iteratedDeriv 2 u) t₀ := contDiffAt_iteratedDeriv 2 huC (by simp)
  let V₀ : ℝ → ℝ := fun t ↦ inner ℝ (u t) (u t)
  let D₀ : ℝ → ℝ := fun t ↦ planarCross (u t) (deriv u t)
  let V₁ : ℝ → ℝ := fun t ↦ 2 * (V₀ t + (t - t₀) * inner ℝ (u t) (deriv u t))
  let D₁ : ℝ → ℝ := fun t ↦ 2 * D₀ t + (t - t₀) * planarCross (u t) (iteratedDeriv 2 u t)
  let N₀ : ℝ → ℝ := fun t ↦ (3 / 2 : ℝ) * V₁ t * D₀ t - V₀ t * D₁ t
  let denom₀ : ℝ → ℝ := fun t ↦ (t - t₀) ^ 2 * D₀ t ^ 4 + N₀ t ^ 2
  let c : ℝ → ℝ := fun t ↦ V₀ t * D₀ t * N₀ t / denom₀ t
  let d : ℝ → ℝ := fun t ↦ V₀ t * D₀ t ^ 3 / denom₀ t
  let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ -(c t) • u t + ((t - t₀) * d t) • rot90 (u t)
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ f t + (t - t₀) ^ 2 • g t
  have hD0_val : 2 * D₀ t₀ = planarCross (iteratedDeriv 2 f t₀) (iteratedDeriv 3 f t₀) := by
    dsimp only [D₀]; rw [← hu0, ← hu'0, planarCross_smul_right]
  have hD0_ne : D₀ t₀ ≠ 0 := fun h0 ↦ hcross0 (by rw [← hD0_val, h0, mul_zero])
  have hu0_ne : u t₀ ≠ 0 := fun h0 ↦ hD0_ne (by dsimp [D₀]; rw [h0, planarCross_zero_left])
  have hV0_ne : V₀ t₀ ≠ 0 := by
    dsimp only [V₀]; rw [real_inner_self_eq_norm_sq]
    exact (sq_pos_of_pos (norm_pos_iff.mpr hu0_ne)).ne'
  have hN0_val : N₀ t₀ = V₀ t₀ * D₀ t₀ := by dsimp only [N₀, V₁, D₁]; ring
  have hdenom0_val : denom₀ t₀ = N₀ t₀ ^ 2 := by dsimp only [denom₀]; ring
  have hdenom0_ne : denom₀ t₀ ≠ 0 := by
    rw [hdenom0_val, hN0_val]; exact pow_ne_zero 2 (mul_ne_zero hV0_ne hD0_ne)
  have hV0C : ContDiffAt ℝ ∞ V₀ t₀ := huC.inner ℝ huC
  have hD0C : ContDiffAt ℝ ∞ D₀ t₀ := contDiffAt_planarCross huC hu'C
  have hV1C : ContDiffAt ℝ ∞ V₁ t₀ :=
    contDiffAt_const.mul (hV0C.add ((contDiffAt_id.sub contDiffAt_const).mul (huC.inner ℝ hu'C)))
  have hD1C : ContDiffAt ℝ ∞ D₁ t₀ :=
    (contDiffAt_const.mul hD0C).add
      ((contDiffAt_id.sub contDiffAt_const).mul (contDiffAt_planarCross huC hu''C))
  have hN0C : ContDiffAt ℝ ∞ N₀ t₀ :=
    ((contDiffAt_const.mul hV1C).mul hD0C).sub (hV0C.mul hD1C)
  have hdenom0C : ContDiffAt ℝ ∞ denom₀ t₀ :=
    (((contDiffAt_id.sub contDiffAt_const).pow 2).mul (hD0C.pow 4)).add (hN0C.pow 2)
  have hcC : ContDiffAt ℝ ∞ c t₀ := ((hV0C.mul hD0C).mul hN0C).div hdenom0C hdenom0_ne
  have hdC : ContDiffAt ℝ ∞ d t₀ := (hV0C.mul (hD0C.pow 3)).div hdenom0C hdenom0_ne
  have hrotuC := contDiffAt_rot90 huC
  have hgC : ContDiffAt ℝ ∞ g t₀ :=
    (hcC.neg.smul huC).add (((contDiffAt_id.sub contDiffAt_const).mul hdC).smul hrotuC)
  have hγC : ContDiffAt ℝ ∞ γ t₀ := hf.add (((contDiffAt_id.sub contDiffAt_const).pow 2).smul hgC)
  have hagree : ∀ᶠ t in 𝓝[≠] t₀, γ t = sesParamRational f t := by
    have huDiff := eventually_differentiableAt_of_contDiffAt huC (by simp)
    have hf2_eq : ∀ᶠ t in 𝓝 t₀, iteratedDeriv 2 f t = u t + (t - t₀) • deriv u t := by
      filter_upwards [huEq.eventually_nhds, huDiff] with t ht_eq ht_diff
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      simpa [add_comm] using
        ((((hasDerivAt_id t).sub_const t₀).smul ht_diff.hasDerivAt).congr_of_eventuallyEq
          ht_eq).deriv
    have hf3_eq : ∀ᶠ t in 𝓝 t₀,
        iteratedDeriv 3 f t = (2 : ℝ) • deriv u t + (t - t₀) • iteratedDeriv 2 u t := by
      filter_upwards [hf2_eq.eventually_nhds, huDiff,
        eventually_differentiableAt_of_contDiffAt hu'C (by simp)] with t ht_eq hdu hdu'
      rw [iteratedDeriv_succ]
      have h1' : HasDerivAt (iteratedDeriv 2 f) _ t :=
        (hdu.hasDerivAt.add (((hasDerivAt_id t).sub_const t₀).smul
          hdu'.hasDerivAt)).congr_of_eventuallyEq ht_eq
      rw [h1'.deriv, iteratedDeriv_succ, iteratedDeriv_one]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, id_eq]; ring
    have hnhds := huEq.and
      (hf2_eq.and (hf3_eq.and (hdenom0C.continuousAt.eventually_ne hdenom0_ne)))
    filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with t
      ⟨hf1, hf2, hf3, hden0_ne⟩ hne
    set τ := t - t₀
    have hτ6_ne : τ ^ 6 ≠ 0 := pow_ne_zero 6 (sub_ne_zero.mpr hne)
    rw [sesParamRational_def]; dsimp only [γ, g, c, d]
    have hv_eq : ‖deriv f t‖ ^ 2 = τ ^ 2 * V₀ t := by
      rw [hf1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq]
    have hD_eq : planarCross (deriv f t) (iteratedDeriv 2 f t) = τ ^ 2 * D₀ t := by
      rw [hf1, hf2, planarCross_add_right, planarCross_smul_left, planarCross_self, mul_zero,
        zero_add, planarCross_smul_left, planarCross_smul_right]; ring
    have hv'_eq : 2 * inner ℝ (deriv f t) (iteratedDeriv 2 f t) = τ * V₁ t := by
      rw [hf1, hf2, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right]
      simp only [conj_trivial]; dsimp only [V₁, V₀]; ring
    have hD'_eq : planarCross (deriv f t) (iteratedDeriv 3 f t) = τ * D₁ t := by
      rw [hf1, hf3, planarCross_add_right, planarCross_smul_left, planarCross_smul_right,
        planarCross_smul_left, planarCross_smul_right]; dsimp only [D₁, D₀]; ring
    have hN_eq : (3 / 2 : ℝ) * (2 * inner ℝ (deriv f t) (iteratedDeriv 2 f t)) *
        planarCross (deriv f t) (iteratedDeriv 2 f t) -
        ‖deriv f t‖ ^ 2 * planarCross (deriv f t) (iteratedDeriv 3 f t) = τ ^ 3 * N₀ t := by
      rw [hv_eq, hD_eq, hv'_eq, hD'_eq]; dsimp only [N₀]; ring
    have hden_eq : planarCross (deriv f t) (iteratedDeriv 2 f t) ^ 4 +
        ((3 / 2 : ℝ) * (2 * inner ℝ (deriv f t) (iteratedDeriv 2 f t)) *
          planarCross (deriv f t) (iteratedDeriv 2 f t) -
          ‖deriv f t‖ ^ 2 * planarCross (deriv f t) (iteratedDeriv 3 f t)) ^ 2 =
        τ ^ 6 * denom₀ t := by rw [hN_eq, hD_eq]; dsimp only [denom₀]; ring
    rw [hden_eq, hN_eq, hv_eq, hD_eq, hf1, rot90_smul]
    congr 1; rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul,
      smul_smul]
    congr 1 <;> [skip; skip] <;> (congr 1; field_simp [hτ6_ne, hden0_ne]; ring)
  have hc0 : c t₀ = 1 := by
    dsimp only [c]; rw [hdenom0_val, hN0_val]; field_simp [hV0_ne, hD0_ne]
  have hd0 : d t₀ = D₀ t₀ / V₀ t₀ := by
    dsimp only [d]; rw [hdenom0_val, hN0_val]; field_simp [hV0_ne, hD0_ne]
  have hg0 : g t₀ = -u t₀ := by
    dsimp only [g]; rw [hc0, sub_self, zero_mul, zero_smul, add_zero, neg_smul, one_smul]
  have hg'_val : deriv g t₀ = (-deriv c t₀) • u t₀ - deriv u t₀ + d t₀ • rot90 (u t₀) := by
    have hsum : HasDerivAt g _ t₀ :=
      ((hcC.differentiableAt (by simp)).hasDerivAt.neg.smul
        (huC.differentiableAt (by simp)).hasDerivAt).add
        ((((hasDerivAt_id t₀).sub_const t₀).mul
          (hdC.differentiableAt (by simp)).hasDerivAt).smul
          (hrotuC.differentiableAt (by simp)).hasDerivAt)
    rw [hsum.deriv]; simp only [Pi.neg_apply, Pi.mul_apply, id_eq, sub_self, hc0]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  obtain ⟨hsq1, hsq2, hsq3⟩ := iteratedDeriv_sq_smul_at (hgC.of_le (by simp))
  have hsqC : ContDiffAt ℝ 3 (fun t ↦ (t - t₀) ^ 2 • g t) t₀ :=
    ((contDiffAt_id.sub contDiffAt_const).pow 2).smul (hgC.of_le (by simp))
  have hγ1 : deriv γ t₀ = 0 := by
    have h : HasDerivAt γ (deriv f t₀ + deriv (fun t ↦ (t - t₀) ^ 2 • g t) t₀) t₀ :=
      (hf.differentiableAt (by simp)).hasDerivAt.add
        (hsqC.differentiableAt (by norm_num)).hasDerivAt
    rw [h.deriv, hf'0, hsq1, add_zero]
  have hγ2 : iteratedDeriv 2 γ t₀ = -u t₀ := by
    change iteratedDeriv 2 (fun t ↦ f t + (t - t₀) ^ 2 • g t) t₀ = _
    rw [iteratedDeriv_fun_add (hf.of_le (by simp)) (hsqC.of_le (by norm_num)) (n := 2), hsq2, hg0,
      ← hu0, smul_neg]
    ext i; simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hγ3 : iteratedDeriv 3 γ t₀ = iteratedDeriv 3 f t₀ + (6 : ℝ) • deriv g t₀ := by
    change iteratedDeriv 3 (fun t ↦ f t + (t - t₀) ^ 2 • g t) t₀ = _
    rw [iteratedDeriv_fun_add (hf.of_le (by simp)) hsqC (n := 3), hsq3]
  have hγ_cross : planarCross (iteratedDeriv 2 γ t₀) (iteratedDeriv 3 γ t₀) =
      -planarCross (iteratedDeriv 2 f t₀) (iteratedDeriv 3 f t₀) := by
    rw [← hD0_val, hγ2, hγ3, ← hu'0, hg'_val,
      show ∀ a b : EuclideanSpace ℝ (Fin 2), planarCross (-a) b = -planarCross a b from fun a b ↦ by
        rw [← neg_one_smul ℝ a, planarCross_smul_left]; ring,
      planarCross_add_right, planarCross_smul_right, planarCross_smul_right,
      planarCross_add_right, planarCross_sub_right, planarCross_smul_right, planarCross_self,
      mul_zero, zero_sub, planarCross_smul_right, planarCross_self_rot90, hd0,
      ← real_inner_self_eq_norm_sq]
    change -(2 * D₀ t₀ + 6 * (-D₀ t₀ + D₀ t₀ / V₀ t₀ * V₀ t₀)) = -(2 * D₀ t₀)
    rw [div_mul_cancel₀ _ hV0_ne]; ring
  exact ⟨γ, hγC, by simp [γ], hagree, (isCuspAt_iff _ _).mpr
    ⟨hγ1, by rw [hγ_cross]; exact neg_ne_zero.mpr hcross0⟩⟩

/-- Unified Theorem 3.2(i): at any point `t₀` of a `C^∞` curve `f` which is either
(a) locally unit-speed with nonzero curvature,
(b) locally unit-speed with a finite-order curvature zero, or
(c) an ordinary cusp,
the singular evolutoids set admits a `C^∞` local parameterization `γ` at `t₀` agreeing with
`sesParamRational f` on a punctured neighborhood of `t₀`. -/
theorem exists_smooth_ses_extension_at
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ} (hf : ContDiffAt ℝ ∞ f t₀)
    (hcase : ((∀ᶠ u in 𝓝 t₀, IsUnitSpeedAt f u) ∧
        (planarSignedCurvature f t₀ ≠ 0 ∨ HasFiniteOrderCurvatureZeroAt f t₀)) ∨
      IsCuspAt f t₀) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
      ContDiffAt ℝ ∞ γ t₀ ∧ (∀ᶠ t in 𝓝[≠] t₀, γ t = sesParamRational f t) := by
  rcases hcase with ⟨hunit, hκ | hfin⟩ | hcusp
  · refine ⟨sesParam f, contDiffAt_sesParam_of_curvature_ne_zero hf hunit hκ, ?_⟩
    have hκC : ContDiffAt ℝ ∞ (planarSignedCurvature f) t₀ :=
      contDiffAt_planarSignedCurvature_of_unitSpeed hf (by simp) hunit
    have hf_nhds := (hf.of_le (by simp : (3 : ℕ∞ω) ≤ ∞)).eventually (by simp)
    filter_upwards [nhdsWithin_le_nhds
      (hf_nhds.and (hunit.eventually_nhds.and (hκC.continuousAt.eventually_ne hκ)))]
      with t ⟨hft, ht_unit, htκ⟩
    exact (sesParamRational_eq_sesParam hft ht_unit htκ).symm
  · obtain ⟨γ, hγC, _, hγEq⟩ :=
      exists_smooth_ses_extension_at_finiteOrderCurvatureZero hf hunit hfin
    obtain ⟨m, h, _, hhC, hh0_ne, hκ_eq⟩ := exists_curvature_factor_of_finiteOrder hf hunit hfin
    have hκ_ne_punc : ∀ᶠ t in 𝓝[≠] t₀, planarSignedCurvature f t ≠ 0 := by
      filter_upwards [nhdsWithin_le_nhds (hκ_eq.and (hhC.continuousAt.eventually_ne hh0_ne)),
        self_mem_nhdsWithin] with t ⟨hteq, hht⟩ hne
      rw [hteq]; exact mul_ne_zero (pow_ne_zero m (sub_ne_zero.mpr hne)) hht
    have hf_nhds := (hf.of_le (by simp : (3 : ℕ∞ω) ≤ ∞)).eventually (by simp)
    refine ⟨γ, hγC, ?_⟩
    filter_upwards [hγEq, hκ_ne_punc, nhdsWithin_le_nhds (hf_nhds.and hunit.eventually_nhds)]
      with t htγ htκ ⟨hft, ht_unit⟩
    rw [htγ, sesParamRational_eq_sesParam hft ht_unit htκ]
  · obtain ⟨γ, hγC, _, hγEq, _⟩ := isCuspAt_ses_of_isCuspAt hf hcusp
    exact ⟨γ, hγC, hγEq⟩

end CuspBehavior

/-! ### Section 5: Theorem 3.2(iv) — Inflection and Undulation Points of `sesParam` -/

section InflectionAndUndulation

/-- Exact determinant formula `det(γ_SES'(s), γ_SES''(s))` on a `C⁵` unit-speed curve with
nonzero curvature:
$$\det\big(\gamma_{\mathrm{SES}}'(s), \gamma_{\mathrm{SES}}''(s)\big) =
  \frac{\rho(s)\,\rho''(s)^2\,(1 + \rho'(s)^2 + 2\rho(s)\rho''(s))}{(1 + \rho'(s)^2)^3}.$$ -/
theorem planarCross_deriv_sesParam_second
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hf : ContDiffAt ℝ 5 f s) (hunit : ∀ᶠ u in 𝓝 s, IsUnitSpeedAt f u)
    (hκ : planarSignedCurvature f s ≠ 0) :
    planarCross (deriv (sesParam f) s) (iteratedDeriv 2 (sesParam f) s) =
      radiusOfCurvature f s * deriv (deriv (radiusOfCurvature f)) s ^ 2 *
        (1 + deriv (radiusOfCurvature f) s ^ 2 +
          2 * radiusOfCurvature f s * deriv (deriv (radiusOfCurvature f)) s) /
        (1 + deriv (radiusOfCurvature f) s ^ 2) ^ 3 := by
  have hρC := contDiffAt_radiusOfCurvature_of_unitSpeed hf (m := 3) (by norm_num) hunit hκ
  have hr3 : HasDerivAt (deriv (deriv (radiusOfCurvature f)))
      (iteratedDeriv 3 (radiusOfCurvature f) s) s := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hasDerivAt_iteratedDeriv 2 hρC (by norm_num)
  have hW' := hasDerivAt_sesVelocityFactor hf hunit hκ
  have hg' := deriv_sesParam_eventuallyEq hf hunit hκ
  have hg2 : iteratedDeriv 2 (sesParam f) s =
      iteratedDeriv 3 (radiusOfCurvature f) s • sesVelocityFactor f s +
        deriv (deriv (radiusOfCurvature f)) s • deriv (sesVelocityFactor f) s := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, ((hr3.smul hW').congr_of_eventuallyEq hg').deriv,
      hW'.deriv, add_comm]
  rw [hg'.self_of_nhds, hg2, planarCross_add_right, planarCross_smul_left, planarCross_smul_right,
    planarCross_self, mul_zero, mul_zero, zero_add, planarCross_smul_left, planarCross_smul_right,
    planarCross_sesVelocityFactor_deriv hf hunit hκ]
  ring

/-- Theorem 3.2(iv), first part: on a `C⁵` unit-speed curve with nonzero curvature, `sesParam f`
has an inflection or undulation point at `s` if and only if
$1 + \rho'(s)^2 + 2\rho(s)\rho''(s) = 0$. -/
theorem sesParam_isInflectionOrUndulationAt_iff
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hf : ContDiffAt ℝ 5 f s) (hunit : ∀ᶠ u in 𝓝 s, IsUnitSpeedAt f u)
    (hκ : planarSignedCurvature f s ≠ 0) :
    IsInflectionOrUndulationAt (sesParam f) s ↔
      1 + deriv (radiusOfCurvature f) s ^ 2 +
        2 * radiusOfCurvature f s * deriv (deriv (radiusOfCurvature f)) s = 0 := by
  have hρ_ne : radiusOfCurvature f s ≠ 0 := by rw [radiusOfCurvature_def]; exact inv_ne_zero hκ
  have hden_ne : (1 + deriv (radiusOfCurvature f) s ^ 2) ^ 3 ≠ 0 := by positivity
  have hcross_eq := planarCross_deriv_sesParam_second hf hunit hκ
  have h2 : deriv (deriv (sesParam f)) s = iteratedDeriv 2 (sesParam f) s := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  refine ⟨fun hio ↦ ?_, fun hinf ↦ ?_⟩
  · obtain ⟨hreg, hκ_ses⟩ := (isInflectionOrUndulationAt_iff _ _).mp hio
    have hreg' : deriv (sesParam f) s ≠ 0 := (isRegularAt_iff _ _).mp hreg
    have hρ''_ne : deriv (deriv (radiusOfCurvature f)) s ≠ 0 := fun h0 ↦
      hreg' ((sesParam_singular_iff (hf.of_le (by norm_num)) hunit hκ).mpr h0)
    rw [planarSignedCurvature_def, div_eq_zero_iff, h2, hcross_eq, div_eq_zero_iff] at hκ_ses
    simpa [pow_ne_zero 3 (norm_ne_zero_iff.mpr hreg'), hden_ne, hρ_ne, hρ''_ne] using hκ_ses
  · have hρ''_ne : deriv (deriv (radiusOfCurvature f)) s ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero, add_zero] at hinf; nlinarith [sq_nonneg (deriv (radiusOfCurvature f) s)]
    refine (isInflectionOrUndulationAt_iff _ _).mpr ⟨(isRegularAt_iff _ _).mpr fun h0 ↦
      hρ''_ne ((sesParam_singular_iff (hf.of_le (by norm_num)) hunit hκ).mp h0), ?_⟩
    rw [planarSignedCurvature_def, h2, hcross_eq, hinf, mul_zero, zero_div, zero_div]

/-- Exact third-derivative cross product `det(γ_SES'(s), γ_SES'''(s))` at a zero-curvature point
(`1 + ρ'^2 + 2ρρ'' = 0`), obtained by differentiating `planarCross_deriv_sesParam_second`. -/
private lemma planarCross_deriv_sesParam_third_of_zero_curv
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hf : ContDiffAt ℝ 6 f s) (hunit : ∀ᶠ u in 𝓝 s, IsUnitSpeedAt f u)
    (hκ : planarSignedCurvature f s ≠ 0)
    (hinf : 1 + deriv (radiusOfCurvature f) s ^ 2 +
      2 * radiusOfCurvature f s * deriv (deriv (radiusOfCurvature f)) s = 0) :
    planarCross (deriv (sesParam f) s) (iteratedDeriv 3 (sesParam f) s) =
      -(2 * radiusOfCurvature f s * deriv (deriv (radiusOfCurvature f)) s ^ 2 *
          (deriv (radiusOfCurvature f) s + deriv (radiusOfCurvature f) s ^ 3 -
            radiusOfCurvature f s ^ 2 * iteratedDeriv 3 (radiusOfCurvature f) s) /
        (radiusOfCurvature f s * (1 + deriv (radiusOfCurvature f) s ^ 2) ^ 3)) := by
  have hρC := contDiffAt_radiusOfCurvature_of_unitSpeed hf (m := 4) (by norm_num) hunit hκ
  have hρ_d := (hρC.differentiableAt (by norm_num)).hasDerivAt
  have hρ'_d := ((contDiffAt_deriv (m := 3) hρC (by norm_num)).differentiableAt
    (by norm_num)).hasDerivAt
  have hρ''_d : HasDerivAt (deriv (deriv (radiusOfCurvature f)))
      (iteratedDeriv 3 (radiusOfCurvature f) s) s := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hasDerivAt_iteratedDeriv 2 hρC (by norm_num)
  have hsesC := contDiffAt_sesParam_of_le hf (m := 3) (by norm_num) hunit hκ
  have hd1 : HasDerivAt (deriv (sesParam f)) (iteratedDeriv 2 (sesParam f) s) s := by
    simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv 1 hsesC (by norm_num)
  have hLHS : HasDerivAt
      (fun u ↦ planarCross (deriv (sesParam f) u) (iteratedDeriv 2 (sesParam f) u))
      (planarCross (deriv (sesParam f) s) (iteratedDeriv 3 (sesParam f) s)) s := by
    have h := hasDerivAt_planarCross hd1 (hasDerivAt_iteratedDeriv 2 hsesC le_rfl)
    rwa [planarCross_self, zero_add] at h
  let Q : ℝ → ℝ := fun u ↦ radiusOfCurvature f u * deriv (deriv (radiusOfCurvature f)) u ^ 2 /
      (1 + deriv (radiusOfCurvature f) u ^ 2) ^ 3
  let P : ℝ → ℝ := fun u ↦ 1 + deriv (radiusOfCurvature f) u ^ 2 +
      2 * radiusOfCurvature f u * deriv (deriv (radiusOfCurvature f)) u
  have hQ_diff : DifferentiableAt ℝ Q s :=
    (hρ_d.differentiableAt.mul (hρ''_d.differentiableAt.pow 2)).div
      (((differentiableAt_const (1 : ℝ)).add (hρ'_d.differentiableAt.pow 2)).pow 3) (by positivity)
  have hP_d : HasDerivAt P
      (4 * deriv (radiusOfCurvature f) s * deriv (deriv (radiusOfCurvature f)) s +
        2 * radiusOfCurvature f s * iteratedDeriv 3 (radiusOfCurvature f) s) s := by
    have h1 : HasDerivAt (fun u ↦ 1 + deriv (radiusOfCurvature f) u ^ 2)
        (2 * deriv (radiusOfCurvature f) s * deriv (deriv (radiusOfCurvature f)) s) s := by
      convert (hρ'_d.pow 2).const_add (1 : ℝ) using 1; ring
    convert h1.add ((hρ_d.const_mul 2).mul hρ''_d) using 1; ring
  have hRHS_d : HasDerivAt (fun u ↦ Q u * P u)
      (Q s * (4 * deriv (radiusOfCurvature f) s * deriv (deriv (radiusOfCurvature f)) s +
        2 * radiusOfCurvature f s * iteratedDeriv 3 (radiusOfCurvature f) s)) s := by
    convert hQ_diff.hasDerivAt.mul hP_d using 1; rw [show P s = 0 from hinf, mul_zero, zero_add]
  have heq_nhds : (fun u ↦ planarCross (deriv (sesParam f) u) (iteratedDeriv 2 (sesParam f) u))
      =ᶠ[𝓝 s] fun u ↦ Q u * P u := by
    have hf_nhds := (hf.of_le (by norm_num : (5 : ℕ∞ω) ≤ 6)).eventually (by simp)
    have hκC := contDiffAt_planarSignedCurvature_of_unitSpeed hf (m := 4) (by norm_num) hunit
    filter_upwards [hf_nhds, hunit.eventually_nhds, hκC.continuousAt.eventually_ne hκ] with
      u hfu hu_unit huκ
    rw [planarCross_deriv_sesParam_second hfu hu_unit huκ]; dsimp only [Q, P]; ring
  rw [hLHS.unique (hRHS_d.congr_of_eventuallyEq heq_nhds)]; dsimp only [Q]
  have hρ_ne : radiusOfCurvature f s ≠ 0 := by rw [radiusOfCurvature_def]; exact inv_ne_zero hκ
  set ρ := radiusOfCurvature f s; set ρ' := deriv (radiusOfCurvature f) s
  set ρ'' := deriv (deriv (radiusOfCurvature f)) s
  set ρ''' := iteratedDeriv 3 (radiusOfCurvature f) s
  have hden_ne : (1 + ρ' ^ 2) ^ 3 ≠ 0 := by positivity
  have hkey : ρ * (4 * ρ' * ρ'' + 2 * ρ * ρ''') = -2 * (ρ' + ρ' ^ 3 - ρ ^ 2 * ρ''') := by
    calc _ = 2 * ρ' * (2 * ρ * ρ'') + 2 * ρ ^ 2 * ρ''' := by ring
      _ = 2 * ρ' * (-(1 + ρ' ^ 2)) + 2 * ρ ^ 2 * ρ''' := by rw [show 2 * ρ * ρ'' = -(1 + ρ' ^ 2) by
            linarith [hinf]]
      _ = _ := by ring
  rw [← neg_div, eq_div_iff (mul_ne_zero hρ_ne hden_ne)]
  calc _ = ρ * ρ'' ^ 2 * (ρ * (4 * ρ' * ρ'' + 2 * ρ * ρ''')) *
          ((1 + ρ' ^ 2) ^ 3 / (1 + ρ' ^ 2) ^ 3) := by ring
    _ = ρ * ρ'' ^ 2 * (-2 * (ρ' + ρ' ^ 3 - ρ ^ 2 * ρ''')) * 1 := by rw [hkey, div_self hden_ne]
    _ = _ := by ring

/-- Theorem 3.2(iv), second part: at a zero-curvature point of `sesParam f` on a `C⁶` unit-speed
curve with nonzero curvature, the inflection point is non-degenerate if and only if
$\rho'(s) + \rho'(s)^3 - \rho(s)^2 \rho'''(s) \neq 0$. -/
theorem sesParam_isNonDegenerateInflectionAt_iff
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hf : ContDiffAt ℝ 6 f s) (hunit : ∀ᶠ u in 𝓝 s, IsUnitSpeedAt f u)
    (hκ : planarSignedCurvature f s ≠ 0)
    (hinf : 1 + deriv (radiusOfCurvature f) s ^ 2 +
      2 * radiusOfCurvature f s * deriv (deriv (radiusOfCurvature f)) s = 0) :
    IsNonDegenerateInflectionAt (sesParam f) s ↔
      deriv (radiusOfCurvature f) s + deriv (radiusOfCurvature f) s ^ 3 -
        radiusOfCurvature f s ^ 2 * iteratedDeriv 3 (radiusOfCurvature f) s ≠ 0 := by
  have hρ''_ne : deriv (deriv (radiusOfCurvature f)) s ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero, add_zero] at hinf; nlinarith [sq_nonneg (deriv (radiusOfCurvature f) s)]
  have hreg : IsRegularAt (sesParam f) s := (isRegularAt_iff _ _).mpr fun h0 ↦
    hρ''_ne ((sesParam_singular_iff (hf.of_le (by norm_num)) hunit hκ).mp h0)
  have hρ_ne : radiusOfCurvature f s ≠ 0 := by rw [radiusOfCurvature_def]; exact inv_ne_zero hκ
  have hden_ne : radiusOfCurvature f s * (1 + deriv (radiusOfCurvature f) s ^ 2) ^ 3 ≠ 0 :=
    mul_ne_zero hρ_ne (by positivity)
  have hcross2 : planarCross (deriv (sesParam f) s) (iteratedDeriv 2 (sesParam f) s) = 0 := by
    rw [planarCross_deriv_sesParam_second (hf.of_le (by norm_num)) hunit hκ, hinf, mul_zero,
      zero_div]
  rw [isNonDegenerateInflectionAt_iff, and_iff_right hreg, and_iff_right hcross2,
    planarCross_deriv_sesParam_third_of_zero_curv hf hunit hκ hinf, neg_ne_zero, div_ne_zero_iff]
  simp only [hden_ne, and_true, mul_ne_zero_iff, two_ne_zero, hρ_ne,
    pow_ne_zero 2 hρ''_ne, ne_eq, not_false_eq_true, true_and]

/-- A non-degenerate inflection point of a `C³` planar curve is genuinely an inflection point
(`IsInflectionAt`), i.e., its signed curvature changes sign across `s`. -/
theorem IsNonDegenerateInflectionAt.isInflectionAt
    {g : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hg : ContDiffAt ℝ 3 g s) (hnd : IsNonDegenerateInflectionAt g s) :
    IsInflectionAt g s := by
  obtain ⟨hreg, hcross2, hcross3⟩ := (isNonDegenerateInflectionAt_iff g s).mp hnd
  have hg'_ne : deriv g s ≠ 0 := (isRegularAt_iff g s).mp hreg
  let φ : ℝ → ℝ := fun u ↦ planarCross (deriv g u) (iteratedDeriv 2 g u)
  have hd1 : HasDerivAt (deriv g) (iteratedDeriv 2 g s) s := by
    simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv 1 hg (by norm_num)
  have hφ_d : HasDerivAt φ (planarCross (deriv g s) (iteratedDeriv 3 g s)) s := by
    have h := hasDerivAt_planarCross hd1 (hasDerivAt_iteratedDeriv 2 hg le_rfl)
    rwa [planarCross_self, zero_add] at h
  have hnorm_nhds : ∀ᶠ u in 𝓝 s, 0 < ‖deriv g u‖ ^ 3 :=
    (hd1.continuousAt.norm.pow 3).eventually (Ioi_mem_nhds (pow_pos (norm_pos_iff.mpr hg'_ne) 3))
  have hκ_eq : ∀ u, planarSignedCurvature g u = φ u / ‖deriv g u‖ ^ 3 := fun u ↦ by
    rw [planarSignedCurvature_def,
      show deriv (deriv g) u = iteratedDeriv 2 g u by rw [iteratedDeriv_succ, iteratedDeriv_one]]
  have hslope : Tendsto (fun u ↦ φ u / (u - s)) (𝓝[≠] s)
      (𝓝 (planarCross (deriv g s) (iteratedDeriv 3 g s))) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hφ_d).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u _
    simp [slope, show φ s = 0 from hcross2, div_eq_inv_mul]
  have hlt_sub : Set.Iio s ⊆ {s}ᶜ := fun _ hu ↦ ne_of_lt hu
  have hgt_sub : Set.Ioi s ⊆ {s}ᶜ := fun _ hu ↦ ne_of_gt hu
  rw [isInflectionAt_def]
  refine ⟨hreg, by rw [hκ_eq, show φ s = 0 from hcross2, zero_div], ?_⟩
  rcases lt_or_gt_of_ne hcross3 with hneg | hpos
  · right; have hs := hslope.eventually (Iio_mem_nhds hneg)
    refine ⟨?_, ?_⟩
    · filter_upwards [nhdsWithin_mono s hlt_sub hs, nhdsWithin_le_nhds hnorm_nhds,
        self_mem_nhdsWithin] with u hu hnu (hlt : u < s)
      have hsub := sub_neg.mpr hlt; rw [hκ_eq]; refine div_pos ?_ hnu
      have := mul_pos_of_neg_of_neg hu hsub; rwa [div_mul_cancel₀ _ hsub.ne] at this
    · filter_upwards [nhdsWithin_mono s hgt_sub hs, nhdsWithin_le_nhds hnorm_nhds,
        self_mem_nhdsWithin] with u hu hnu (hgt : s < u)
      have hsub := sub_pos.mpr hgt; rw [hκ_eq]; refine div_neg_of_neg_of_pos ?_ hnu
      have := mul_neg_of_neg_of_pos hu hsub; rwa [div_mul_cancel₀ _ hsub.ne'] at this
  · left; have hs := hslope.eventually (Ioi_mem_nhds hpos)
    refine ⟨?_, ?_⟩
    · filter_upwards [nhdsWithin_mono s hlt_sub hs, nhdsWithin_le_nhds hnorm_nhds,
        self_mem_nhdsWithin] with u hu hnu (hlt : u < s)
      have hsub := sub_neg.mpr hlt; rw [hκ_eq]; refine div_neg_of_neg_of_pos ?_ hnu
      have := mul_neg_of_pos_of_neg hu hsub; rwa [div_mul_cancel₀ _ hsub.ne] at this
    · filter_upwards [nhdsWithin_mono s hgt_sub hs, nhdsWithin_le_nhds hnorm_nhds,
        self_mem_nhdsWithin] with u hu hnu (hgt : s < u)
      have hsub := sub_pos.mpr hgt; rw [hκ_eq]; refine div_pos ?_ hnu
      have := mul_pos hu hsub; rwa [div_mul_cancel₀ _ hsub.ne'] at this

end InflectionAndUndulation

end Papers.arxiv_2107_08605
