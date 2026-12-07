module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhituo Wang, "On the sector counting
   lemma", arXiv:2109.02135 (v3), https://arxiv.org/abs/2109.02135, DOI:
   https://doi.org/10.1007/s11005-021-01463-5. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02135.FermiCurveExamples
public import Papers.arxiv_2109_02135.OscillatoryCurves

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.DiscreteSubset

/-!
# Oscillatory Support-Parametrized Fermi Curves (`D₃` Quasi-Symmetric and `C²` Quasi-Asymmetric)

This module constructs two genuine strictly convex support-parametrized Fermi curves from the
wave-packet series in `Papers.arxiv_2109_02135.OscillatoryCurves` under standard Lean axioms:

1. `oscillatorySymmetricCurve`: a `C^∞` strictly convex Fermi curve whose Euclidean isometry
   stabilizer is isomorphic to `DihedralGroup 3` (`IsQuasiSymmetric r` for every `r ≥ 1`), with
   support function `1 + symEta ψ` on `(0, 1/2)` and `1` on `(π - 1/2, π + 1/2)`.
2. `oscillatoryAsymmetricCurve`: a `C²` strictly convex Fermi curve satisfying `IsQuasiAsymmetric 2`
   (antipodal signed curvatures differ at `μHE[1]`-almost every point), with support function
   `1 + asymEta ψ` on `(1/20, 3/20)` and `1` on `(π, 2π)`.

Both curves instantiate all standing hypotheses of Section 3 (`\label{main1}`) and Section 4.1
(`\label{sec2b}`, `\label{main3}`) of Zhituo Wang, *"On the sector counting lemma"*
(`arXiv:2109.02135v3`), and serve as the geometric witnesses for the refutations in
`Papers.arxiv_2109_02135.ParallelogramDisproofs`.

## Main declarations

* Centered periodization: `periodizeCentered`, `periodizeCentered_def`.
* `C^∞` `D₃`-quasi-symmetric curve: `symEtaEven`, `oscSymSupportFun`, `oscSymSupportCurve`,
  `oscillatorySymmetricCurve`, `oscillatorySymmetricCurve_isCr`,
  `oscillatorySymmetricCurve_isStrictlyConvex`, `oscillatorySymmetricCurve_isQuasiSymmetric`.
* `C²` quasi-asymmetric curve: `quarticBump`, `gapBump`, `asymHalf`, `oscAsymSupportFun`,
  `oscAsymSupportCurve`, `oscillatoryAsymmetricCurve`, `oscillatoryAsymmetricCurve_isCr_two`,
  `oscillatoryAsymmetricCurve_isStrictlyConvex`, `oscillatoryAsymmetricCurve_isQuasiAsymmetric`.

## Source correspondence

* `LMPrevised1.tex`, Section 2.1 (`\label{fs3}`, `\label{fs4}`,
  lines 291–306), Section 3 (`\label{main1}`, lines 372–382), and Section 4.1 (`\label{sec2b}`,
  lines 439–451).

-/

public section

namespace Papers.arxiv_2109_02135

open Filter Function Geometry MeasureTheory Metric Set Topology EuclideanGeometry
open scoped Real InnerProductSpace ContDiff

/-! ### Section 1: Centered Periodization of Compactly Supported Perturbations -/

/-- Centered `P`-periodization sending `ψ` to `f (ψ - ⌊(ψ + P / 2) / P⌋ * P)`. -/
noncomputable def periodizeCentered (P : ℝ) (f : ℝ → ℝ) (ψ : ℝ) : ℝ :=
  f (ψ - (⌊(ψ + P / 2) / P⌋ : ℝ) * P)

/-- Unapplied definitional equality for `periodizeCentered`. -/
theorem periodizeCentered_def (P : ℝ) (f : ℝ → ℝ) :
    periodizeCentered P f = fun ψ : ℝ ↦ f (ψ - (⌊(ψ + P / 2) / P⌋ : ℝ) * P) := by rfl

@[simp]
theorem periodizeCentered_apply (P : ℝ) (f : ℝ → ℝ) (ψ : ℝ) :
    periodizeCentered P f ψ = f (ψ - (⌊(ψ + P / 2) / P⌋ : ℝ) * P) := by rfl

theorem periodizeCentered_periodic {P : ℝ} (hP : 0 < P) (f : ℝ → ℝ) :
    Function.Periodic (periodizeCentered P f) P := fun ψ ↦ by
  simp only [periodizeCentered_apply]
  have hdiv : (ψ + P + P / 2) / P = (ψ + P / 2) / P + 1 := by field_simp [hP.ne']; ring
  rw [hdiv, Int.floor_add_one, Int.cast_add, Int.cast_one]
  congr 1; ring

theorem periodizeCentered_eq_self {P : ℝ} (hP : 0 < P) (f : ℝ → ℝ) {ψ : ℝ}
    (hψ : ψ ∈ Ioo (-P / 2) (P / 2)) :
    periodizeCentered P f ψ = f ψ := by
  have hfl : ⌊(ψ + P / 2) / P⌋ = 0 := by
    rw [Int.floor_eq_iff, Int.cast_zero, zero_add]
    exact ⟨div_nonneg (by linarith [hψ.1]) hP.le, (div_lt_one hP).mpr (by linarith [hψ.2])⟩
  simp [periodizeCentered_apply, hfl]

theorem periodizeCentered_eq_shift {P : ℝ} (hP : 0 < P) (f : ℝ → ℝ) (m : ℤ) {ψ : ℝ}
    (hψ : ψ ∈ Ioo ((m : ℝ) * P - P / 2) ((m : ℝ) * P + P / 2)) :
    periodizeCentered P f ψ = f (ψ - (m : ℝ) * P) := by
  have hfl : ⌊(ψ + P / 2) / P⌋ = m := by
    rw [Int.floor_eq_iff]
    exact ⟨(le_div_iff₀ hP).mpr (by linarith [hψ.1]), (div_lt_iff₀ hP).mpr (by linarith [hψ.2])⟩
  simp [periodizeCentered_apply, hfl]

theorem periodizeCentered_eq_zero_of_forall_dist {P r : ℝ} {f : ℝ → ℝ}
    (hsupp : ∀ u, r < |u| → f u = 0) {ψ : ℝ}
    (hdist : ∀ m : ℤ, r < |ψ - (m : ℝ) * P|) :
    periodizeCentered P f ψ = 0 :=
  hsupp _ (hdist _)

private theorem periodizeCentered_eventuallyEq {P r : ℝ} (hP : 0 < P) (_hr0 : 0 < r)
    (hrP : r < P / 2) {f : ℝ → ℝ} (hsupp : ∀ u, r < |u| → f u = 0) (ψ₀ : ℝ) :
    (∃ m : ℤ, periodizeCentered P f =ᶠ[𝓝 ψ₀] fun ψ ↦ f (ψ - (m : ℝ) * P)) ∨
      periodizeCentered P f =ᶠ[𝓝 ψ₀] 0 := by
  by_cases hex : ∃ m : ℤ, ψ₀ ∈ Ioo ((m : ℝ) * P - P / 2) ((m : ℝ) * P + P / 2)
  · obtain ⟨m, hm⟩ := hex
    refine Or.inl ⟨m, ?_⟩
    filter_upwards [Ioo_mem_nhds hm.1 hm.2] with ψ hψ
    exact periodizeCentered_eq_shift hP f m hψ
  · refine Or.inr ?_
    let m₀ : ℤ := ⌊(ψ₀ + P / 2) / P⌋
    have hlo : (m₀ : ℝ) * P - P / 2 ≤ ψ₀ := by
      have h1 := (le_div_iff₀ hP).mp (Int.floor_le ((ψ₀ + P / 2) / P))
      linarith
    have hhi : ψ₀ < (m₀ : ℝ) * P + P / 2 := by
      have h1 := (div_lt_iff₀ hP).mp (Int.lt_floor_add_one ((ψ₀ + P / 2) / P))
      linarith
    have hψ₀_eq : ψ₀ = (m₀ : ℝ) * P - P / 2 := by
      rcases eq_or_lt_of_le hlo with heq | hlt
      · exact heq.symm
      · exact absurd ⟨m₀, hlt, hhi⟩ hex
    let δ : ℝ := (P / 2 - r) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    filter_upwards [Ioo_mem_nhds (show ψ₀ - δ < ψ₀ by linarith)
      (show ψ₀ < ψ₀ + δ by linarith)] with ψ hψ
    refine periodizeCentered_eq_zero_of_forall_dist hsupp fun m ↦ ?_
    by_cases hm : m ≤ m₀ - 1
    · have hm' : (m : ℝ) * P ≤ (m₀ - 1 : ℝ) * P :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hP.le
      have hpos : r < ψ - (m : ℝ) * P := by
        dsimp [δ] at hψ; linarith [hψ.1]
      exact lt_of_lt_of_le hpos (le_abs_self _)
    · have hm1 : m₀ ≤ m := by omega
      have hm' : (m₀ : ℝ) * P ≤ (m : ℝ) * P :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hm1) hP.le
      have hneg : ψ - (m : ℝ) * P < -r := by
        dsimp [δ] at hψ; linarith [hψ.2]
      exact lt_of_lt_of_le (by linarith : r < -(ψ - (m : ℝ) * P)) (neg_le_abs _)

private theorem contDiff_periodizeCentered {P r : ℝ} {N : WithTop ℕ∞}
    (hP : 0 < P) (hr0 : 0 < r) (hrP : r < P / 2) {f : ℝ → ℝ}
    (hf : ContDiff ℝ N f) (hsupp : ∀ u, r < |u| → f u = 0) :
    ContDiff ℝ N (periodizeCentered P f) := by
  rw [contDiff_iff_contDiffAt]
  intro ψ₀
  rcases periodizeCentered_eventuallyEq hP hr0 hrP hsupp ψ₀ with ⟨m, heq⟩ | heq
  · exact ((hf.comp (contDiff_id.sub contDiff_const)).contDiffAt).congr_of_eventuallyEq heq
  · exact (contDiff_const (c := (0 : ℝ))).contDiffAt.congr_of_eventuallyEq heq

private theorem deriv_deriv_shift {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (c u : ℝ) :
    deriv (deriv (fun x ↦ f (x - c))) u = deriv (deriv f) (u - c) := by
  have hd1 : ∀ x, HasDerivAt (fun y ↦ f (y - c)) (deriv f (x - c)) x := fun x ↦ by
    have hc0 := ((hf.differentiable (by norm_num) (x - c)).hasDerivAt).scomp x
      ((hasDerivAt_id x).sub_const c)
    rw [Function.comp_def, one_smul] at hc0
    exact hc0
  have hdf : Differentiable ℝ (deriv f) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2.differentiable one_ne_zero
  rw [show deriv (fun y ↦ f (y - c)) = fun x ↦ deriv f (x - c) from funext fun x ↦ (hd1 x).deriv]
  have hc1 := ((hdf (u - c)).hasDerivAt).scomp u ((hasDerivAt_id u).sub_const c)
  rw [Function.comp_def, one_smul] at hc1
  exact hc1.deriv

private theorem abs_periodizeCentered_add_deriv_deriv_le {P r B : ℝ}
    (hP : 0 < P) (hr0 : 0 < r) (hrP : r < P / 2) (hB : 0 ≤ B) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hsupp : ∀ u, r < |u| → f u = 0)
    (hbd : ∀ u, |f u + deriv (deriv f) u| ≤ B) (ψ : ℝ) :
    |periodizeCentered P f ψ + deriv (deriv (periodizeCentered P f)) ψ| ≤ B := by
  rcases periodizeCentered_eventuallyEq hP hr0 hrP hsupp ψ with ⟨m, heq⟩ | heq
  · rw [heq.self_of_nhds, heq.deriv.deriv.self_of_nhds, deriv_deriv_shift hf]
    exact hbd (ψ - (m : ℝ) * P)
  · rw [heq.self_of_nhds, heq.deriv.deriv.self_of_nhds]
    simpa using hB

/-! ### Section 2: `C^∞` `D₃`-Quasi-Symmetric Oscillatory Fermi Curve -/

/-- Even `C^∞` oscillatory perturbation `symEta u + symEta (-u)` supported in
`[-3/20, -1/20] ∪ [1/20, 3/20]`. -/
noncomputable def symEtaEven (u : ℝ) : ℝ :=
  symEta u + symEta (-u)

/-- Unapplied definitional equality for `symEtaEven`. -/
theorem symEtaEven_def : symEtaEven = fun u : ℝ ↦ symEta u + symEta (-u) := by rfl

@[simp]
theorem symEtaEven_apply (u : ℝ) : symEtaEven u = symEta u + symEta (-u) := by rfl

theorem contDiff_symEtaEven : ContDiff ℝ (⊤ : ℕ∞) symEtaEven := by
  rw [symEtaEven_def]
  exact contDiff_symEta.add (contDiff_symEta.comp contDiff_id.neg)

theorem symEtaEven_neg (u : ℝ) : symEtaEven (-u) = symEtaEven u := by
  rw [symEtaEven_apply, symEtaEven_apply, neg_neg, add_comm]

theorem symEtaEven_eq_symEta_of_nonneg {u : ℝ} (hu : 0 ≤ u) : symEtaEven u = symEta u := by
  rw [symEtaEven_apply, symEta_eq_zero_of_not_mem (u := -u) (fun h ↦ by linarith [h.1]), add_zero]

theorem symEtaEven_eq_zero_of_abs_ge {u : ℝ} (hu : 3 / 20 ≤ |u|) : symEtaEven u = 0 := by
  have h1 : symEta u = 0 := symEta_eq_zero_of_not_mem fun h ↦ by
    rcases le_or_gt 0 u with h0 | h0
    · rw [abs_of_nonneg h0] at hu; linarith [h.2]
    · linarith [h.1]
  have h2 : symEta (-u) = 0 := symEta_eq_zero_of_not_mem fun h ↦ by
    rcases le_or_gt 0 u with h0 | h0
    · linarith [h.1]
    · rw [abs_of_neg h0] at hu; linarith [h.2]
  rw [symEtaEven_apply, h1, h2, add_zero]

private theorem abs_symEtaEven_add_deriv_deriv_le (u : ℝ) :
    |symEtaEven u + deriv (deriv symEtaEven) u| ≤ 1 / 256 := by
  have hcd2 : ContDiff ℝ 2 symEta := contDiff_symEta.of_le (WithTop.coe_le_coe.mpr le_top)
  have hdf : Differentiable ℝ symEta := hcd2.differentiable (by norm_num)
  have hddf : Differentiable ℝ (deriv symEta) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hcd2).2.2.differentiable one_ne_zero
  have hd_neg1 : ∀ x, HasDerivAt (fun y ↦ symEta (-y)) (-deriv symEta (-x)) x := fun x ↦ by
    have hc0 := ((hdf (-x)).hasDerivAt).scomp x (hasDerivAt_id x).neg
    rw [Function.comp_def, neg_one_smul] at hc0
    exact hc0
  have hd_neg2 : HasDerivAt (deriv (fun y ↦ symEta (-y))) (deriv (deriv symEta) (-u)) u := by
    rw [show deriv (fun y ↦ symEta (-y)) = fun x ↦ -deriv symEta (-x) from
      funext fun x ↦ (hd_neg1 x).deriv]
    have hc0 := ((hddf (-u)).hasDerivAt).scomp u (hasDerivAt_id u).neg
    rw [Function.comp_def, neg_one_smul] at hc0
    exact hc0.neg.congr_deriv (neg_neg _)
  have hd_sum1 : ∀ x, HasDerivAt symEtaEven (deriv symEta x - deriv symEta (-x)) x := fun x ↦ by
    have h := (hdf x).hasDerivAt.add (hd_neg1 x)
    change HasDerivAt symEtaEven (deriv symEta x + -deriv symEta (-x)) x at h
    exact h.congr_deriv (sub_eq_add_neg _ _).symm
  have hd_sum2 : deriv (deriv symEtaEven) u =
      deriv (deriv symEta) u + deriv (deriv symEta) (-u) := by
    rw [show deriv symEtaEven = fun x ↦ deriv symEta x + deriv (fun y ↦ symEta (-y)) x from
      funext fun x ↦ by rw [(hd_sum1 x).deriv, (hd_neg1 x).deriv]; ring]
    exact ((hddf u).hasDerivAt.add hd_neg2).deriv
  rw [symEtaEven_apply, hd_sum2,
    show symEta u + symEta (-u) + (deriv (deriv symEta) u + deriv (deriv symEta) (-u)) =
      (symEta u + deriv (deriv symEta) u) + (symEta (-u) + deriv (deriv symEta) (-u)) by ring]
  linarith [abs_add_le (symEta u + deriv (deriv symEta) u)
    (symEta (-u) + deriv (deriv symEta) (-u)),
    abs_symEta_add_deriv_deriv_le u, abs_symEta_add_deriv_deriv_le (-u)]

/-- Support function `1 + periodizeCentered (2π / 3) symEtaEven ψ` of
`oscillatorySymmetricCurve`. -/
noncomputable def oscSymSupportFun (ψ : ℝ) : ℝ :=
  1 + periodizeCentered (2 * Real.pi / 3) symEtaEven ψ

/-- Unapplied definitional equality for `oscSymSupportFun`. -/
theorem oscSymSupportFun_def :
    oscSymSupportFun = fun ψ : ℝ ↦ 1 + periodizeCentered (2 * Real.pi / 3) symEtaEven ψ := by rfl

@[simp]
theorem oscSymSupportFun_apply (ψ : ℝ) :
    oscSymSupportFun ψ = 1 + periodizeCentered (2 * Real.pi / 3) symEtaEven ψ := by rfl

theorem contDiff_oscSymSupportFun {N : ℕ∞} : ContDiff ℝ N oscSymSupportFun := by
  have hP : (0 : ℝ) < 2 * Real.pi / 3 := by positivity
  have hrP : (3 / 20 : ℝ) < (2 * Real.pi / 3) / 2 := by linarith [Real.pi_gt_three]
  rw [oscSymSupportFun_def]
  exact contDiff_const.add (contDiff_periodizeCentered hP (by norm_num) hrP
    (contDiff_symEtaEven.of_le (WithTop.coe_le_coe.mpr le_top))
    fun _ hu ↦ symEtaEven_eq_zero_of_abs_ge hu.le)

theorem oscSymSupportFun_periodic_third :
    Function.Periodic oscSymSupportFun (2 * Real.pi / 3) := fun ψ ↦ by
  simp only [oscSymSupportFun_apply,
    periodizeCentered_periodic (by positivity : (0 : ℝ) < 2 * Real.pi / 3) symEtaEven ψ]

theorem oscSymSupportFun_periodic : Function.Periodic oscSymSupportFun (2 * Real.pi) := fun ψ ↦ by
  have h3 := oscSymSupportFun_periodic_third.nat_mul 3 ψ
  simpa [show (3 : ℝ) * (2 * Real.pi / 3) = 2 * Real.pi by ring] using h3

theorem oscSymSupportFun_neg (ψ : ℝ) : oscSymSupportFun (-ψ) = oscSymSupportFun ψ := by
  let P : ℝ := 2 * Real.pi / 3
  have hP : 0 < P := by positivity
  have hrP : (3 / 20 : ℝ) < P / 2 := by dsimp [P]; linarith [Real.pi_gt_three]
  simp only [oscSymSupportFun_apply, add_right_inj]
  by_cases hex : ∃ m : ℤ, |ψ - (m : ℝ) * P| ≤ 3 / 20
  · obtain ⟨m, hm⟩ := hex
    have h1 : ψ ∈ Ioo ((m : ℝ) * P - P / 2) ((m : ℝ) * P + P / 2) := by
      rw [abs_le] at hm; exact ⟨by linarith, by linarith⟩
    have h2 : -ψ ∈ Ioo (((-m : ℤ) : ℝ) * P - P / 2) (((-m : ℤ) : ℝ) * P + P / 2) := by
      rw [abs_le] at hm; push_cast; exact ⟨by linarith, by linarith⟩
    rw [periodizeCentered_eq_shift hP symEtaEven m h1,
      periodizeCentered_eq_shift hP symEtaEven (-m) h2]
    push_cast
    rw [show -ψ - -(m : ℝ) * P = -(ψ - (m : ℝ) * P) by ring, symEtaEven_neg]
  · push Not at hex
    have hex' : ∀ m : ℤ, 3 / 20 < |-ψ - (m : ℝ) * P| := fun m ↦ by
      have h := hex (-m)
      rwa [Int.cast_neg, show ψ - -(m : ℝ) * P = -(-ψ - (m : ℝ) * P) by ring, abs_neg] at h
    rw [periodizeCentered_eq_zero_of_forall_dist
        (fun _ hu ↦ symEtaEven_eq_zero_of_abs_ge hu.le) hex,
      periodizeCentered_eq_zero_of_forall_dist
        (fun _ hu ↦ symEtaEven_eq_zero_of_abs_ge hu.le) hex']

private theorem oscSymSupportFun_radiusOfCurvature_pos (ψ : ℝ) :
    0 < oscSymSupportFun ψ + deriv (deriv oscSymSupportFun) ψ := by
  let P : ℝ := 2 * Real.pi / 3
  let g := periodizeCentered P symEtaEven
  have hP : 0 < P := by positivity
  have hrP : (3 / 20 : ℝ) < P / 2 := by dsimp [P]; linarith [Real.pi_gt_three]
  have hg_cd : ContDiff ℝ 2 g := contDiff_periodizeCentered hP (by norm_num) hrP
    (contDiff_symEtaEven.of_le (WithTop.coe_le_coe.mpr le_top))
    (fun _ hu ↦ symEtaEven_eq_zero_of_abs_ge hu.le)
  have hd1 : deriv oscSymSupportFun = deriv g := funext fun x ↦ by
    rw [oscSymSupportFun_def]
    exact (((hg_cd.differentiable (by norm_num) x).hasDerivAt).const_add 1).deriv
  have hbd := abs_periodizeCentered_add_deriv_deriv_le hP (by norm_num) hrP (by norm_num)
    (contDiff_symEtaEven.of_le (WithTop.coe_le_coe.mpr le_top))
    (fun _ hu ↦ symEtaEven_eq_zero_of_abs_ge hu.le) abs_symEtaEven_add_deriv_deriv_le ψ
  rw [oscSymSupportFun_apply, hd1]
  linarith [(abs_le.mp hbd).1]

/-- Support-parametrized convex curve with support function `oscSymSupportFun`. -/
noncomputable def oscSymSupportCurve : Geometry.SupportConvexCurve where
  h := oscSymSupportFun
  contDiff_h := contDiff_oscSymSupportFun (N := 2)
  periodic_h := oscSymSupportFun_periodic
  radiusOfCurvature_pos := oscSymSupportFun_radiusOfCurvature_pos

@[simp]
theorem oscSymSupportCurve_h (ψ : ℝ) : oscSymSupportCurve.h ψ = oscSymSupportFun ψ := by rfl

theorem oscSymSupportCurve_h_eq_one_add_symEta {ψ : ℝ} (hψ : ψ ∈ Ioo (0 : ℝ) (1 / 2)) :
    oscSymSupportCurve.h ψ = 1 + symEta ψ := by
  have hP : (0 : ℝ) < 2 * Real.pi / 3 := by positivity
  have hmem : ψ ∈ Ioo (-(2 * Real.pi / 3) / 2) ((2 * Real.pi / 3) / 2) :=
    ⟨by linarith [hψ.1, Real.pi_gt_three], by linarith [hψ.2, Real.pi_gt_three]⟩
  rw [oscSymSupportCurve_h, oscSymSupportFun_apply,
    periodizeCentered_eq_self hP symEtaEven hmem, symEtaEven_eq_symEta_of_nonneg hψ.1.le]

theorem oscSymSupportCurve_h_eq_one_on_opposite {ψ : ℝ}
    (hψ : ψ ∈ Ioo (Real.pi - 1 / 2) (Real.pi + 1 / 2)) :
    oscSymSupportCurve.h ψ = 1 := by
  let P : ℝ := 2 * Real.pi / 3
  rw [oscSymSupportCurve_h, oscSymSupportFun_apply,
    periodizeCentered_eq_zero_of_forall_dist (fun _ hu ↦ symEtaEven_eq_zero_of_abs_ge hu.le),
    add_zero]
  intro m
  by_cases hm : m ≤ 1
  · have hm' : (m : ℝ) * P ≤ 1 * P :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by dsimp [P]; positivity)
    have hpos : 3 / 20 < ψ - (m : ℝ) * P := by dsimp [P] at hm' ⊢; linarith [hψ.1, Real.pi_gt_three]
    exact lt_of_lt_of_le hpos (le_abs_self _)
  · have hm2 : 2 ≤ m := by omega
    have hm' : 2 * P ≤ (m : ℝ) * P :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hm2) (by dsimp [P]; positivity)
    have hneg : ψ - (m : ℝ) * P < -(3 / 20) := by
      dsimp [P] at hm' ⊢; linarith [hψ.2, Real.pi_gt_three]
    exact lt_of_lt_of_le (by linarith : (3 / 20 : ℝ) < -(ψ - (m : ℝ) * P)) (neg_le_abs _)

theorem oscSymSupportCurve_point_eq_unitOuterNormal {ψ : ℝ}
    (hψ : ψ ∈ Ioo (Real.pi - 1 / 2) (Real.pi + 1 / 2)) :
    oscSymSupportCurve.point ψ = Geometry.unitOuterNormal ψ := by
  have heq : oscSymSupportCurve.h =ᶠ[𝓝 ψ] fun _ ↦ (1 : ℝ) := by
    filter_upwards [Ioo_mem_nhds hψ.1 hψ.2] with t ht
    exact oscSymSupportCurve_h_eq_one_on_opposite ht
  have hd : deriv oscSymSupportCurve.h ψ = 0 := by
    rw [heq.deriv.self_of_nhds, deriv_const]
  rw [oscSymSupportCurve.point_apply, oscSymSupportCurve_h_eq_one_on_opposite hψ, hd,
    one_smul, zero_smul, add_zero]

/-- Smooth `C^∞` `D₃`-quasi-symmetric strictly convex Fermi curve built from
`oscSymSupportCurve`. -/
noncomputable def oscillatorySymmetricCurve : FermiCurve :=
  supportCurveToFermiCurve oscSymSupportCurve
    (by rw [funext oscSymSupportCurve_h]; exact contDiff_oscSymSupportFun (N := 3))

/-- Definitional equality for `oscillatorySymmetricCurve`. -/
theorem oscillatorySymmetricCurve_def :
    oscillatorySymmetricCurve =
      supportCurveToFermiCurve oscSymSupportCurve
        (by rw [funext oscSymSupportCurve_h]; exact contDiff_oscSymSupportFun (N := 3)) := by rfl

@[simp]
theorem oscillatorySymmetricCurve_carrier :
    ((oscillatorySymmetricCurve : FermiCurve) : Set Plane) =
      Set.range oscSymSupportCurve.point := by
  rw [oscillatorySymmetricCurve_def, supportCurveToFermiCurve_carrier]

@[simp]
theorem mem_oscillatorySymmetricCurve {k : Plane} :
    k ∈ oscillatorySymmetricCurve ↔ k ∈ Set.range oscSymSupportCurve.point := by
  rw [oscillatorySymmetricCurve_def, mem_supportCurveToFermiCurve]

/-- `oscillatorySymmetricCurve` is `C^r` for every `r ≥ 1`. -/
theorem oscillatorySymmetricCurve_isCr (r : ℕ) (hr : 1 ≤ r) :
    oscillatorySymmetricCurve.IsCr r :=
  supportCurveToFermiCurve_isCr_of_contDiff oscSymSupportCurve
    (by rw [funext oscSymSupportCurve_h]; exact contDiff_oscSymSupportFun (N := 3)) hr
    (by rw [funext oscSymSupportCurve_h]; exact contDiff_oscSymSupportFun (N := (r + 2 : ℕ)))

/-- `oscillatorySymmetricCurve` is strictly convex. -/
theorem oscillatorySymmetricCurve_isStrictlyConvex :
    oscillatorySymmetricCurve.IsStrictlyConvex :=
  supportCurveToFermiCurve_isStrictlyConvex oscSymSupportCurve
    (by rw [funext oscSymSupportCurve_h]; exact contDiff_oscSymSupportFun (N := 3))

private theorem oscSymSupportCurve_radiusOfCurvature_eq_one_of_forall_dist {ψ : ℝ}
    (hdist : ∀ m : ℤ, 3 / 20 < |ψ - (m : ℝ) * (2 * Real.pi / 3)|) :
    oscSymSupportCurve.radiusOfCurvature ψ = 1 := by
  let P : ℝ := 2 * Real.pi / 3
  have hP : 0 < P := by positivity
  have hrP : (3 / 20 : ℝ) < P / 2 := by dsimp [P]; linarith [Real.pi_gt_three]
  have hev : oscSymSupportCurve.h =ᶠ[𝓝 ψ] fun _ ↦ (1 : ℝ) := by
    rcases periodizeCentered_eventuallyEq hP (by norm_num : (0 : ℝ) < 3 / 20) hrP
        (fun _ hu ↦ symEtaEven_eq_zero_of_abs_ge hu.le) ψ with ⟨m, heq⟩ | heq
    · have hm := hdist m
      let ε := |ψ - (m : ℝ) * P| - 3 / 20
      have hε : 0 < ε := sub_pos.mpr hm
      filter_upwards [heq, Metric.ball_mem_nhds ψ hε] with t ht hball
      rw [oscSymSupportCurve_h, oscSymSupportFun_apply, ht]
      have htri : |ψ - (m : ℝ) * P| ≤ |ψ - t| + |t - (m : ℝ) * P| := by
        simpa [sub_add_sub_cancel] using abs_add_le (ψ - t) (t - (m : ℝ) * P)
      have hlt : |t - ψ| < ε := by simpa [Real.dist_eq] using Metric.mem_ball.mp hball
      rw [abs_sub_comm] at hlt
      rw [symEtaEven_eq_zero_of_abs_ge (by dsimp [ε] at hlt; linarith), add_zero]
    · filter_upwards [heq] with t ht
      rw [oscSymSupportCurve_h, oscSymSupportFun_apply, ht]
      simp
  rw [oscSymSupportCurve.radiusOfCurvature_apply, hev.self_of_nhds,
    hev.deriv.deriv.self_of_nhds]
  simp [deriv_const']

private theorem oscSymSupportCurve_radiusOfCurvature_pktMid_ne_one (n : ℕ) :
    oscSymSupportCurve.radiusOfCurvature (pktStart n + pktLen n / 2) ≠ 1 := by
  let u₀ := pktStart n + pktLen n / 2
  have hL := pktLen_pos n
  have hlo : pktStart n + pktLen n / 4 < u₀ := by dsimp [u₀]; linarith
  have hhi : u₀ < pktStart n + 3 * pktLen n / 4 := by dsimp [u₀]; linarith
  have hev : oscSymSupportCurve.h =ᶠ[𝓝 u₀]
      fun u ↦ 1 + pktAmp n * Real.cos (pktFreq n * (u - pktStart n)) := by
    filter_upwards [Ioo_mem_nhds hlo hhi] with u hu
    have hu_sub : u ∈ Ioo (0 : ℝ) (1 / 2) := by
      have h1 := (pktStart_mem_Ico n).1
      have h2 := (pktStart_mem_Ico (n + 1)).2
      rw [pktStart_succ] at h2
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [oscSymSupportCurve_h_eq_one_add_symEta hu_sub,
      symEta_eq_cos_on_core ⟨hu.1.le, hu.2.le⟩]
  let g : ℝ → ℝ := fun u ↦ 1 + pktAmp n * Real.cos (pktFreq n * (u - pktStart n))
  have hd1 : ∀ u, HasDerivAt g (-(pktAmp n * pktFreq n) * Real.sin (pktFreq n * (u - pktStart n)))
      u := fun u ↦ by
    have hin : HasDerivAt (fun x ↦ pktFreq n * (x - pktStart n)) (pktFreq n) u :=
      (((hasDerivAt_id u).sub_const (pktStart n)).const_mul (pktFreq n)).congr_deriv (by ring)
    exact ((((Real.hasDerivAt_cos _).comp u hin).const_mul (pktAmp n)).const_add 1).congr_deriv
      (by ring)
  have hd2 : HasDerivAt (deriv g)
      (-(pktAmp n * pktFreq n ^ 2) * Real.cos (pktFreq n * (u₀ - pktStart n))) u₀ := by
    rw [show deriv g = fun u ↦ -(pktAmp n * pktFreq n) * Real.sin (pktFreq n * (u - pktStart n))
      from funext fun u ↦ (hd1 u).deriv]
    have hin : HasDerivAt (fun x ↦ pktFreq n * (x - pktStart n)) (pktFreq n) u₀ :=
      (((hasDerivAt_id u₀).sub_const (pktStart n)).const_mul (pktFreq n)).congr_deriv (by ring)
    exact (((Real.hasDerivAt_sin _).comp u₀ hin).const_mul (-(pktAmp n * pktFreq n))).congr_deriv
      (by ring)
  have hcos : Real.cos (pktFreq n * (u₀ - pktStart n)) = 1 := by
    dsimp [u₀]
    rw [show pktStart n + pktLen n / 2 - pktStart n = pktLen n / 2 by ring,
      show pktFreq n * (pktLen n / 2) = (pktFreq n * pktLen n) / 2 by ring,
      pktFreq_mul_pktLen,
      show (8 * Real.pi * ((n + 1 : ℕ) : ℝ)) / 2 = ((2 * (n + 1) : ℕ) : ℝ) * (2 * Real.pi) by
        push_cast; ring,
      ← Int.cast_natCast, Real.cos_int_mul_two_pi]
  rw [oscSymSupportCurve.radiusOfCurvature_apply, hev.self_of_nhds,
    hev.deriv.deriv.self_of_nhds, hd2.deriv]
  dsimp [g]
  rw [hcos, mul_one, mul_one]
  have hA : 0 < pktAmp n := pktAmp_pos n
  have hω : 2 ≤ pktFreq n := by
    rw [pktFreq_apply]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hlen : pktLen n ≤ 1 / 20 := pktLen_le n
    rw [le_div_iff₀ hL]; nlinarith
  have hω2 : 4 ≤ pktFreq n ^ 2 := by nlinarith
  have hprod : 4 * pktAmp n ≤ pktAmp n * pktFreq n ^ 2 := by
    have := mul_le_mul_of_nonneg_left hω2 hA.le; linarith
  linarith

/-- `oscillatorySymmetricCurve` is `C^r` quasi-symmetric with dihedral stabilizer `D₃` (`n = 1`)
for every `r ≥ 1`. -/
theorem oscillatorySymmetricCurve_isQuasiSymmetric (r : ℕ) (hr : 1 ≤ r) :
    oscillatorySymmetricCurve.IsQuasiSymmetric r := by
  refine supportCurveToFermiCurve_isQuasiSymmetric_of_dihedralThree oscSymSupportCurve
    (by rw [funext oscSymSupportCurve_h]; exact contDiff_oscSymSupportFun (N := 3))
    (oscillatorySymmetricCurve_isCr r hr)
    oscSymSupportFun_neg oscSymSupportFun_periodic_third fun σ φ hσ hrad ↦ ?_
  let P : ℝ := 2 * Real.pi / 3
  have hP_gt_two : 2 < P := by dsimp [P]; linarith [Real.pi_gt_three]
  have hrad_even : ∀ t : ℝ,
      oscSymSupportCurve.radiusOfCurvature (-t) = oscSymSupportCurve.radiusOfCurvature t := by
    intro t
    have hcd2 : ContDiff ℝ 2 oscSymSupportCurve.h := oscSymSupportCurve.contDiff_h
    have hdf : Differentiable ℝ oscSymSupportCurve.h := hcd2.differentiable (by norm_num)
    have hddf : Differentiable ℝ (deriv oscSymSupportCurve.h) :=
      ((contDiff_succ_iff_deriv (n := 1)).mp hcd2).2.2.differentiable one_ne_zero
    have hd1 : ∀ x, HasDerivAt (fun y ↦ oscSymSupportCurve.h (-y))
        (-deriv oscSymSupportCurve.h (-x)) x := fun x ↦ by
      have hc0 := ((hdf (-x)).hasDerivAt).scomp x (hasDerivAt_id x).neg
      rw [Function.comp_def, neg_one_smul] at hc0
      exact hc0
    have hd2 : HasDerivAt (deriv (fun y ↦ oscSymSupportCurve.h (-y)))
        (deriv (deriv oscSymSupportCurve.h) (-t)) t := by
      rw [show deriv (fun y ↦ oscSymSupportCurve.h (-y)) = fun x ↦ -deriv oscSymSupportCurve.h (-x)
        from funext fun x ↦ (hd1 x).deriv]
      have hc0 := ((hddf (-t)).hasDerivAt).scomp t (hasDerivAt_id t).neg
      rw [Function.comp_def, neg_one_smul] at hc0
      exact hc0.neg.congr_deriv (neg_neg _)
    have heq_fn : (fun y ↦ oscSymSupportCurve.h (-y)) = oscSymSupportCurve.h :=
      funext oscSymSupportFun_neg
    have hdd_eq : deriv (deriv oscSymSupportCurve.h) (-t) =
        deriv (deriv oscSymSupportCurve.h) t := by
      have h := hd2.deriv.symm
      rwa [heq_fn] at h
    rw [oscSymSupportCurve.radiusOfCurvature_apply, oscSymSupportCurve.radiusOfCurvature_apply,
      oscSymSupportCurve_h, oscSymSupportCurve_h, oscSymSupportFun_neg, hdd_eq]
  have hmem_of_ne : ∀ α : ℝ, oscSymSupportCurve.radiusOfCurvature α ≠ 1 →
      ∃ m : ℤ, |α - (m : ℝ) * P| ≤ 3 / 20 := fun α hne ↦ by
    by_contra hall; push Not at hall
    exact hne (oscSymSupportCurve_radiusOfCurvature_eq_one_of_forall_dist hall)
  have hstep : ∀ n : ℕ, ∃ m : ℤ, |φ - (m : ℝ) * P| ≤ (3 / 40 : ℝ) * (1 / 2 : ℝ) ^ n := fun n ↦ by
    let ψ_n := pktStart n + pktLen n / 2
    have hψ_eq : ψ_n = 3 / 20 - (3 / 40 : ℝ) * (1 / 2 : ℝ) ^ n := by
      dsimp [ψ_n]; rw [pktStart_apply, pktLen_apply, pow_succ]; ring
    have hψ_ge : 3 / 40 ≤ ψ_n := by
      rw [hψ_eq]
      have h1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have hψ_le : ψ_n ≤ 3 / 20 := by
      rw [hψ_eq]; have h1 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
      linarith
    have hne_pos : oscSymSupportCurve.radiusOfCurvature (φ + ψ_n) ≠ 1 := by
      rcases hσ with rfl | rfl
      · have h := hrad ψ_n; rw [one_mul, add_comm] at h
        rw [← h]; exact oscSymSupportCurve_radiusOfCurvature_pktMid_ne_one n
      · have h := hrad (-ψ_n)
        rw [show (-1 : ℝ) * -ψ_n + φ = φ + ψ_n by ring, hrad_even] at h
        rw [← h]; exact oscSymSupportCurve_radiusOfCurvature_pktMid_ne_one n
    have hne_neg : oscSymSupportCurve.radiusOfCurvature (φ - ψ_n) ≠ 1 := by
      rcases hσ with rfl | rfl
      · have h := hrad (-ψ_n)
        rw [show (1 : ℝ) * -ψ_n + φ = φ - ψ_n by ring, hrad_even] at h
        rw [← h]; exact oscSymSupportCurve_radiusOfCurvature_pktMid_ne_one n
      · have h := hrad ψ_n
        rw [show (-1 : ℝ) * ψ_n + φ = φ - ψ_n by ring] at h
        rw [← h]; exact oscSymSupportCurve_radiusOfCurvature_pktMid_ne_one n
    obtain ⟨m₁, hm₁⟩ := hmem_of_ne (φ + ψ_n) hne_pos
    obtain ⟨m₂, hm₂⟩ := hmem_of_ne (φ - ψ_n) hne_neg
    rw [abs_le] at hm₁ hm₂
    have hdiff : |(m₁ - m₂ : ℝ) * P| < 1 * P := by
      rw [abs_lt]; constructor <;> linarith
    have hm_eq : m₁ = m₂ := by
      have h2 : |(m₁ - m₂ : ℝ)| < 1 := by
        nlinarith [abs_mul (m₁ - m₂ : ℝ) P, abs_of_pos (by linarith : 0 < P)]
      have hlo : (-1 : ℤ) < m₁ - m₂ := by exact_mod_cast (abs_lt.mp h2).1
      have hhi : m₁ - m₂ < (1 : ℤ) := by exact_mod_cast (abs_lt.mp h2).2
      omega
    subst hm_eq
    refine ⟨m₁, abs_le.mpr ⟨?_, ?_⟩⟩ <;> linarith
  obtain ⟨m₀, hm₀⟩ := hstep 0
  refine ⟨m₀, ?_⟩
  have hall : ∀ n : ℕ, |φ - (m₀ : ℝ) * P| ≤ (3 / 40 : ℝ) * (1 / 2 : ℝ) ^ n := fun n ↦ by
    obtain ⟨m, hm⟩ := hstep n
    have h1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hdiff : |(m - m₀ : ℝ) * P| < 1 * P := by
      rw [abs_le] at hm hm₀; rw [abs_lt]; constructor <;> linarith
    have hm_eq : m = m₀ := by
      have h2 : |(m - m₀ : ℝ)| < 1 := by
        nlinarith [abs_mul (m - m₀ : ℝ) P, abs_of_pos (by linarith : 0 < P)]
      have hlo : (-1 : ℤ) < m - m₀ := by exact_mod_cast (abs_lt.mp h2).1
      have hhi : m - m₀ < (1 : ℤ) := by exact_mod_cast (abs_lt.mp h2).2
      omega
    rwa [hm_eq] at hm
  by_contra hne
  have hpos : 0 < |φ - (m₀ : ℝ) * P| / (3 / 40) :=
    div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
  linarith [hall n, (lt_div_iff₀ (by norm_num : (0 : ℝ) < 3 / 40)).mp hn]

/-! ### Section 3: `C²` Quasi-Asymmetric Oscillatory Fermi Curve -/

/-- `C³` piecewise-degree-`8` bump `t⁴ (1 - t)⁴` on `[0, 1]` and `0` outside `[0, 1]`. -/
noncomputable def quarticBump (t : ℝ) : ℝ :=
  if 0 ≤ t ∧ t ≤ 1 then t ^ 4 * (1 - t) ^ 4 else 0

/-- Definitional equality for `quarticBump`. -/
theorem quarticBump_def (t : ℝ) :
    quarticBump t = if 0 ≤ t ∧ t ≤ 1 then t ^ 4 * (1 - t) ^ 4 else 0 := by rfl

private theorem hasDerivAt_quarticPoly (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x ^ 4 * (1 - x) ^ 4)
      (4 * t ^ 3 * (1 - t) ^ 3 * (1 - 2 * t)) t := by
  have heq : (fun x : ℝ ↦ x ^ 4 * (1 - x) ^ 4) =
      fun x : ℝ ↦ x ^ 4 - 4 * x ^ 5 + 6 * x ^ 6 - 4 * x ^ 7 + x ^ 8 := funext fun x ↦ by ring
  rw [heq]
  exact ((((((hasDerivAt_pow 4 t).sub ((hasDerivAt_pow 5 t).const_mul 4)).add
    ((hasDerivAt_pow 6 t).const_mul 6)).sub ((hasDerivAt_pow 7 t).const_mul 4)).add
    (hasDerivAt_pow 8 t))).congr_deriv (by ring)

private theorem hasDerivAt_quarticPoly_d1 (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 4 * x ^ 3 * (1 - x) ^ 3 * (1 - 2 * x))
      (4 * t ^ 2 * (1 - t) ^ 2 * (3 - 14 * t + 14 * t ^ 2)) t := by
  have heq : (fun x : ℝ ↦ 4 * x ^ 3 * (1 - x) ^ 3 * (1 - 2 * x)) =
      fun x : ℝ ↦ 4 * x ^ 3 - 20 * x ^ 4 + 36 * x ^ 5 - 28 * x ^ 6 + 8 * x ^ 7 :=
    funext fun x ↦ by ring
  rw [heq]
  exact ((((((hasDerivAt_pow 3 t).const_mul 4).sub ((hasDerivAt_pow 4 t).const_mul 20)).add
    ((hasDerivAt_pow 5 t).const_mul 36)).sub ((hasDerivAt_pow 6 t).const_mul 28)).add
    ((hasDerivAt_pow 7 t).const_mul 8)).congr_deriv (by ring)

private theorem hasDerivAt_quarticPoly_d2 (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 4 * x ^ 2 * (1 - x) ^ 2 * (3 - 14 * x + 14 * x ^ 2))
      (24 * t * (1 - t) * (1 - 2 * t) * (1 - 7 * t + 7 * t ^ 2)) t := by
  have heq : (fun x : ℝ ↦ 4 * x ^ 2 * (1 - x) ^ 2 * (3 - 14 * x + 14 * x ^ 2)) =
      fun x : ℝ ↦ 12 * x ^ 2 - 80 * x ^ 3 + 180 * x ^ 4 - 168 * x ^ 5 + 56 * x ^ 6 :=
    funext fun x ↦ by ring
  rw [heq]
  exact ((((((hasDerivAt_pow 2 t).const_mul 12).sub ((hasDerivAt_pow 3 t).const_mul 80)).add
    ((hasDerivAt_pow 4 t).const_mul 180)).sub ((hasDerivAt_pow 5 t).const_mul 168)).add
    ((hasDerivAt_pow 6 t).const_mul 56)).congr_deriv (by ring)

theorem contDiff_quarticBump : ContDiff ℝ 3 quarticBump := by
  have hd0 := hasDerivAt_piecewise_Icc (zero_lt_one (α := ℝ)) hasDerivAt_quarticPoly
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hd1 := hasDerivAt_piecewise_Icc (zero_lt_one (α := ℝ)) hasDerivAt_quarticPoly_d1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hd2 := hasDerivAt_piecewise_Icc (zero_lt_one (α := ℝ)) hasDerivAt_quarticPoly_d2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show quarticBump = fun t : ℝ ↦ if 0 ≤ t ∧ t ≤ 1 then t ^ 4 * (1 - t) ^ 4 else 0
    from funext quarticBump_def]
  rw [show (3 : WithTop ℕ∞) = ((2 : ℕ) : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hd0 x).differentiableAt, by simp, ?_⟩
  rw [show deriv (fun t : ℝ ↦ if 0 ≤ t ∧ t ≤ 1 then t ^ 4 * (1 - t) ^ 4 else 0) =
      fun t : ℝ ↦ if 0 ≤ t ∧ t ≤ 1 then 4 * t ^ 3 * (1 - t) ^ 3 * (1 - 2 * t) else 0
      from funext fun x ↦ (hd0 x).deriv]
  rw [show ((2 : ℕ) : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hd1 x).differentiableAt, by simp, ?_⟩
  rw [show deriv (fun t : ℝ ↦
        if 0 ≤ t ∧ t ≤ 1 then 4 * t ^ 3 * (1 - t) ^ 3 * (1 - 2 * t) else 0) =
      fun t : ℝ ↦ if 0 ≤ t ∧ t ≤ 1 then 4 * t ^ 2 * (1 - t) ^ 2 * (3 - 14 * t + 14 * t ^ 2) else 0
      from funext fun x ↦ (hd1 x).deriv]
  rw [show ((1 : ℕ) : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hd2 x).differentiableAt, by simp, ?_⟩
  rw [show deriv (fun t : ℝ ↦
        if 0 ≤ t ∧ t ≤ 1 then 4 * t ^ 2 * (1 - t) ^ 2 * (3 - 14 * t + 14 * t ^ 2) else 0) =
      fun t : ℝ ↦
        if 0 ≤ t ∧ t ≤ 1 then 24 * t * (1 - t) * (1 - 2 * t) * (1 - 7 * t + 7 * t ^ 2) else 0
      from funext fun x ↦ (hd2 x).deriv, Nat.cast_zero, contDiff_zero]
  have hcont_piece : Continuous (fun t : ℝ ↦
      if 0 ≤ t ∧ t ≤ 1 then 24 * t * (1 - t) * (1 - 2 * t) * (1 - 7 * t + 7 * t ^ 2) else 0) := by
    let p : ℝ → ℝ := fun s ↦ 24 * s * (1 - s) * (1 - 2 * s) * (1 - 7 * s + 7 * s ^ 2)
    have heq : (fun t : ℝ ↦ if 0 ≤ t ∧ t ≤ 1 then p t else 0) =
        fun t ↦ p (max 0 (min 1 t)) := funext fun t ↦ by
      by_cases ht0 : t < 0
      · have hnc : ¬ (0 ≤ t ∧ t ≤ 1) := fun h ↦ by linarith [h.1]
        simp only [hnc, ↓reduceIte, min_eq_right (by linarith : t ≤ 1), max_eq_left ht0.le]
        dsimp [p]; ring
      · by_cases ht1 : 1 < t
        · have hnc : ¬ (0 ≤ t ∧ t ≤ 1) := fun h ↦ by linarith [h.2]
          simp only [hnc, ↓reduceIte, min_eq_left ht1.le, max_eq_right (zero_le_one' ℝ)]
          dsimp [p]; ring
        · have hc : 0 ≤ t ∧ t ≤ 1 := ⟨not_lt.mp ht0, not_lt.mp ht1⟩
          simp only [hc, and_self, ↓reduceIte, min_eq_right hc.2, max_eq_right hc.1]
    rw [heq]; dsimp [p]; fun_prop
  exact hcont_piece

private theorem abs_quarticBump_le_one (t : ℝ) : |quarticBump t| ≤ 1 := by
  rw [quarticBump_def]
  split_ifs with h
  · have ht1 : 0 ≤ t * (1 - t) := mul_nonneg h.1 (by linarith [h.2])
    have ht2 : t * (1 - t) ≤ 1 := by nlinarith [h.1, h.2]
    rw [show t ^ 4 * (1 - t) ^ 4 = (t * (1 - t)) ^ 4 by ring, abs_of_nonneg (pow_nonneg ht1 4)]
    exact pow_le_one₀ ht1 ht2
  · norm_num

private theorem abs_deriv_deriv_quarticBump_le (t : ℝ) :
    |deriv (deriv quarticBump) t| ≤ 24 := by
  have hd0 := hasDerivAt_piecewise_Icc (zero_lt_one (α := ℝ)) hasDerivAt_quarticPoly
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hd1 := hasDerivAt_piecewise_Icc (zero_lt_one (α := ℝ)) hasDerivAt_quarticPoly_d1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq1 : deriv quarticBump =
      fun x : ℝ ↦ if 0 ≤ x ∧ x ≤ 1 then 4 * x ^ 3 * (1 - x) ^ 3 * (1 - 2 * x) else 0 :=
    funext fun x ↦ by rw [funext quarticBump_def]; exact (hd0 x).deriv
  rw [heq1, (hd1 t).deriv]
  split_ifs with h
  · have h1 : 0 ≤ t ^ 2 * (1 - t) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have h2 : t ^ 2 * (1 - t) ^ 2 ≤ 1 := by
      have ha : 0 ≤ t * (1 - t) := mul_nonneg h.1 (by linarith [h.2])
      have hb : t * (1 - t) ≤ 1 := by nlinarith [h.1, h.2]
      calc t ^ 2 * (1 - t) ^ 2 = (t * (1 - t)) ^ 2 := by ring
        _ ≤ 1 := pow_le_one₀ ha hb
    have h3 : |3 - 14 * t + 14 * t ^ 2| ≤ 4 := by
      rw [abs_le]
      exact ⟨by nlinarith [sq_nonneg (t - 1 / 2)], by nlinarith [h.1, h.2]⟩
    rw [show 4 * t ^ 2 * (1 - t) ^ 2 * (3 - 14 * t + 14 * t ^ 2) =
        (4 * (t ^ 2 * (1 - t) ^ 2)) * (3 - 14 * t + 14 * t ^ 2) by ring,
      abs_mul, abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) h1)]
    have h4 : 4 * (t ^ 2 * (1 - t) ^ 2) ≤ 4 := by linarith
    have hmul : (4 * (t ^ 2 * (1 - t) ^ 2)) * |3 - 14 * t + 14 * t ^ 2| ≤ 4 * 4 :=
      mul_le_mul h4 h3 (abs_nonneg _) (by norm_num)
    linarith
  · norm_num

/-- Scaled `quarticBump` supported on `[a, b]` with amplitude `1 / 100000`. -/
noncomputable def gapBump (a b u : ℝ) : ℝ :=
  (1 / 100000 : ℝ) * quarticBump ((u - a) / (b - a))

/-- Unapplied definitional equality for `gapBump`. -/
theorem gapBump_def (a b : ℝ) :
    gapBump a b = fun u : ℝ ↦ (1 / 100000 : ℝ) * quarticBump ((u - a) / (b - a)) := by rfl

@[simp]
theorem gapBump_apply (a b u : ℝ) :
    gapBump a b u = (1 / 100000 : ℝ) * quarticBump ((u - a) / (b - a)) := by rfl

private theorem contDiff_gapBump (a b : ℝ) : ContDiff ℝ 3 (gapBump a b) := by
  rw [gapBump_def]
  exact contDiff_const.mul (contDiff_quarticBump.comp
    ((contDiff_id.sub contDiff_const).div_const (b - a)))

private theorem gapBump_eq_zero_of_not_mem {a b u : ℝ} (hab : a < b) (hu : u ∉ Ioo a b) :
    gapBump a b u = 0 := by
  have hL : 0 < b - a := sub_pos.mpr hab
  rw [gapBump_apply, quarticBump_def]
  rcases not_and_or.mp hu with h1 | h2
  · rcases eq_or_lt_of_le (not_lt.mp h1) with rfl | hlt
    · simp
    · have hneg : ¬ (0 ≤ (u - a) / (b - a) ∧ (u - a) / (b - a) ≤ 1) := fun h ↦ by
        linarith [(le_div_iff₀ hL).mp h.1]
      simp [hneg]
  · rcases eq_or_lt_of_le (not_lt.mp h2) with rfl | hgt
    · simp [div_self hL.ne']
    · have hneg : ¬ (0 ≤ (u - a) / (b - a) ∧ (u - a) / (b - a) ≤ 1) := fun h ↦ by
        linarith [(div_le_iff₀ hL).mp h.2]
      simp [hneg]

private theorem abs_gapBump_add_deriv_deriv_le {a b : ℝ} (hab : a < b)
    (hLinv : (b - a)⁻¹ ≤ 20) (u : ℝ) :
    |gapBump a b u + deriv (deriv (gapBump a b)) u| ≤ 1 / 10 := by
  let L := b - a
  have hL : 0 < L := sub_pos.mpr hab
  have hqb_cd : ContDiff ℝ 2 quarticBump := contDiff_quarticBump.of_le (by norm_num)
  have hd1 : ∀ x, HasDerivAt (gapBump a b)
      ((1 / 100000 : ℝ) * (L⁻¹ * deriv quarticBump ((x - a) / L))) x := fun x ↦ by
    have hin : HasDerivAt (fun y ↦ (y - a) / L) L⁻¹ x :=
      (((hasDerivAt_id x).sub_const a).div_const L).congr_deriv (by ring)
    have hc0 := ((hqb_cd.differentiable (by norm_num) _).hasDerivAt).scomp x hin
    rw [Function.comp_def, smul_eq_mul] at hc0
    exact hc0.const_mul (1 / 100000 : ℝ)
  have hd2 : HasDerivAt (deriv (gapBump a b))
      ((1 / 100000 : ℝ) * (L⁻¹ ^ 2 * deriv (deriv quarticBump) ((u - a) / L))) u := by
    rw [show deriv (gapBump a b) =
        fun x ↦ (1 / 100000 : ℝ) * (L⁻¹ * deriv quarticBump ((x - a) / L))
      from funext fun x ↦ (hd1 x).deriv]
    have hdb : Differentiable ℝ (deriv quarticBump) :=
      ((contDiff_succ_iff_deriv (n := 1)).mp hqb_cd).2.2.differentiable one_ne_zero
    have hin : HasDerivAt (fun y ↦ (y - a) / L) L⁻¹ u :=
      (((hasDerivAt_id u).sub_const a).div_const L).congr_deriv (by ring)
    have hc0 := ((hdb _).hasDerivAt).scomp u hin
    rw [Function.comp_def, smul_eq_mul] at hc0
    exact ((hc0.const_mul L⁻¹).const_mul (1 / 100000 : ℝ)).congr_deriv (by ring)
  rw [gapBump_apply, hd2.deriv]
  set t := (u - a) / L
  have hL2 : L⁻¹ ^ 2 ≤ 400 := by
    calc L⁻¹ ^ 2 ≤ 20 ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr hL.le) hLinv 2
      _ = 400 := by norm_num
  have hb0 := abs_quarticBump_le_one t
  have hb2 := abs_deriv_deriv_quarticBump_le t
  have hprod : L⁻¹ ^ 2 * |deriv (deriv quarticBump) t| ≤ 400 * 24 :=
    mul_le_mul hL2 hb2 (abs_nonneg _) (by norm_num)
  have htri := abs_add_le ((1 / 100000 : ℝ) * quarticBump t)
    ((1 / 100000 : ℝ) * (L⁻¹ ^ 2 * deriv (deriv quarticBump) t))
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100000),
    abs_of_nonneg (sq_nonneg L⁻¹)] at htri
  linarith

/-- Combined `C³` perturbation `gapBump 0 (1/20) u + asymEta u + gapBump (3/20) π u` supported in
`[0, π]`. -/
noncomputable def asymHalf (u : ℝ) : ℝ :=
  gapBump 0 (1 / 20) u + asymEta u + gapBump (3 / 20) Real.pi u

/-- Unapplied definitional equality for `asymHalf`. -/
theorem asymHalf_def :
    asymHalf = fun u : ℝ ↦ gapBump 0 (1 / 20) u + asymEta u + gapBump (3 / 20) Real.pi u := by rfl

@[simp]
theorem asymHalf_apply (u : ℝ) :
    asymHalf u = gapBump 0 (1 / 20) u + asymEta u + gapBump (3 / 20) Real.pi u := by rfl

theorem contDiff_asymHalf : ContDiff ℝ 3 asymHalf := by
  rw [asymHalf_def]
  exact ((contDiff_gapBump 0 (1 / 20)).add contDiff_asymEta).add
    (contDiff_gapBump (3 / 20) Real.pi)

theorem asymHalf_eq_zero_of_not_mem {u : ℝ} (hu : u ∉ Icc (0 : ℝ) Real.pi) : asymHalf u = 0 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  rw [asymHalf_apply,
    gapBump_eq_zero_of_not_mem (by norm_num) (fun h ↦ hu ⟨h.1.le, by linarith [h.2]⟩),
    asymEta_eq_zero_of_not_mem (fun h ↦ hu ⟨by linarith [h.1], by linarith [h.2]⟩),
    gapBump_eq_zero_of_not_mem (by linarith) (fun h ↦ hu ⟨by linarith [h.1], h.2.le⟩)]
  norm_num

theorem asymHalf_eq_asymEta_on_Ioo {u : ℝ} (hu : u ∈ Ioo (1 / 20 : ℝ) (3 / 20)) :
    asymHalf u = asymEta u := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  rw [asymHalf_apply,
    gapBump_eq_zero_of_not_mem (by norm_num) (fun h ↦ by linarith [hu.1, h.2]),
    gapBump_eq_zero_of_not_mem (by linarith) (fun h ↦ by linarith [hu.2, h.1]),
    zero_add, add_zero]

private theorem abs_asymHalf_add_deriv_deriv_le (u : ℝ) :
    |asymHalf u + deriv (deriv asymHalf) u| ≤ 1 / 2 := by
  let g₁ := gapBump 0 (1 / 20)
  let g₂ := asymEta
  let g₃ := gapBump (3 / 20) Real.pi
  have hc₁ : ContDiff ℝ 2 g₁ := (contDiff_gapBump 0 (1 / 20)).of_le (by norm_num)
  have hc₂ : ContDiff ℝ 2 g₂ := contDiff_asymEta.of_le (by norm_num)
  have hc₃ : ContDiff ℝ 2 g₃ := (contDiff_gapBump (3 / 20) Real.pi).of_le (by norm_num)
  have hd1 : deriv asymHalf = fun x ↦ deriv g₁ x + deriv g₂ x + deriv g₃ x := funext fun x ↦ by
    rw [asymHalf_def]
    exact (((hc₁.differentiable (by norm_num) x).hasDerivAt.add
      (hc₂.differentiable (by norm_num) x).hasDerivAt).add
      (hc₃.differentiable (by norm_num) x).hasDerivAt).deriv
  have hdd : deriv (deriv asymHalf) u =
      deriv (deriv g₁) u + deriv (deriv g₂) u + deriv (deriv g₃) u := by
    rw [hd1]
    have hd₁ : Differentiable ℝ (deriv g₁) :=
      ((contDiff_succ_iff_deriv (n := 1)).mp hc₁).2.2.differentiable one_ne_zero
    have hd₂ : Differentiable ℝ (deriv g₂) :=
      ((contDiff_succ_iff_deriv (n := 1)).mp hc₂).2.2.differentiable one_ne_zero
    have hd₃ : Differentiable ℝ (deriv g₃) :=
      ((contDiff_succ_iff_deriv (n := 1)).mp hc₃).2.2.differentiable one_ne_zero
    exact (((hd₁ u).hasDerivAt.add (hd₂ u).hasDerivAt).add (hd₃ u).hasDerivAt).deriv
  have hb₁ : |g₁ u + deriv (deriv g₁) u| ≤ 1 / 10 :=
    abs_gapBump_add_deriv_deriv_le (by norm_num) (by norm_num) u
  have hb₂ : |g₂ u + deriv (deriv g₂) u| ≤ 1 / 512 := abs_asymEta_add_deriv_deriv_le u
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hLinv : (Real.pi - 3 / 20)⁻¹ ≤ 20 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hb₃ : |g₃ u + deriv (deriv g₃) u| ≤ 1 / 10 :=
    abs_gapBump_add_deriv_deriv_le (by linarith) hLinv u
  rw [asymHalf_apply, hdd,
    show g₁ u + g₂ u + g₃ u + (deriv (deriv g₁) u + deriv (deriv g₂) u + deriv (deriv g₃) u) =
      (g₁ u + deriv (deriv g₁) u) + (g₂ u + deriv (deriv g₂) u) + (g₃ u + deriv (deriv g₃) u)
      by ring]
  have htri1 := abs_add_le ((g₁ u + deriv (deriv g₁) u) + (g₂ u + deriv (deriv g₂) u))
    (g₃ u + deriv (deriv g₃) u)
  have htri2 := abs_add_le (g₁ u + deriv (deriv g₁) u) (g₂ u + deriv (deriv g₂) u)
  linarith

/-- Support function `1 + periodizeCentered (2π) (fun u ↦ asymHalf (u + π / 2)) (ψ - π / 2)` of
`oscillatoryAsymmetricCurve`. -/
noncomputable def oscAsymSupportFun (ψ : ℝ) : ℝ :=
  1 + periodizeCentered (2 * Real.pi) (fun u ↦ asymHalf (u + Real.pi / 2)) (ψ - Real.pi / 2)

/-- Unapplied definitional equality for `oscAsymSupportFun`. -/
theorem oscAsymSupportFun_def :
    oscAsymSupportFun = fun ψ : ℝ ↦
      1 + periodizeCentered (2 * Real.pi) (fun u ↦ asymHalf (u + Real.pi / 2))
        (ψ - Real.pi / 2) := by rfl

@[simp]
theorem oscAsymSupportFun_apply (ψ : ℝ) :
    oscAsymSupportFun ψ =
      1 + periodizeCentered (2 * Real.pi) (fun u ↦ asymHalf (u + Real.pi / 2))
        (ψ - Real.pi / 2) := by rfl

private theorem asymHalf_shift_eq_zero_of_gt {u : ℝ} (hu : Real.pi / 2 < |u|) :
    asymHalf (u + Real.pi / 2) = 0 :=
  asymHalf_eq_zero_of_not_mem fun h ↦ by
    rcases le_or_gt 0 u with h0 | h0
    · rw [abs_of_nonneg h0] at hu; linarith [h.2]
    · rw [abs_of_neg h0] at hu; linarith [h.1]

theorem contDiff_oscAsymSupportFun : ContDiff ℝ 3 oscAsymSupportFun := by
  have hP : (0 : ℝ) < 2 * Real.pi := by positivity
  have hr0 : (0 : ℝ) < Real.pi / 2 := by positivity
  have hrP : Real.pi / 2 < (2 * Real.pi) / 2 := by linarith [Real.pi_pos]
  have hf_cd : ContDiff ℝ 3 (fun u : ℝ ↦ asymHalf (u + Real.pi / 2)) :=
    contDiff_asymHalf.comp (contDiff_id.add contDiff_const)
  rw [oscAsymSupportFun_def]
  exact contDiff_const.add ((contDiff_periodizeCentered hP hr0 hrP hf_cd
    fun _ ↦ asymHalf_shift_eq_zero_of_gt).comp (contDiff_id.sub contDiff_const))

theorem oscAsymSupportFun_periodic : Function.Periodic oscAsymSupportFun (2 * Real.pi) := fun ψ ↦ by
  rw [oscAsymSupportFun_apply, oscAsymSupportFun_apply,
    show ψ + 2 * Real.pi - Real.pi / 2 = (ψ - Real.pi / 2) + 2 * Real.pi by ring,
    periodizeCentered_periodic (by positivity : (0 : ℝ) < 2 * Real.pi)]

private theorem oscAsymSupportFun_radiusOfCurvature_pos (ψ : ℝ) :
    0 < oscAsymSupportFun ψ + deriv (deriv oscAsymSupportFun) ψ := by
  let P : ℝ := 2 * Real.pi
  let g₀ : ℝ → ℝ := fun u ↦ asymHalf (u + Real.pi / 2)
  let g : ℝ → ℝ := periodizeCentered P g₀
  have hP : 0 < P := by positivity
  have hr0 : (0 : ℝ) < Real.pi / 2 := by positivity
  have hrP : Real.pi / 2 < P / 2 := by dsimp [P]; linarith [Real.pi_pos]
  have hg₀_cd : ContDiff ℝ 2 g₀ :=
    (contDiff_asymHalf.of_le (by norm_num)).comp (contDiff_id.add contDiff_const)
  have hg₀_bd : ∀ u, |g₀ u + deriv (deriv g₀) u| ≤ 1 / 2 := fun u ↦ by
    have hd0 := deriv_deriv_shift (contDiff_asymHalf.of_le (by norm_num)) (-(Real.pi / 2)) u
    have hg₀_eq : g₀ = fun x ↦ asymHalf (x - -(Real.pi / 2)) :=
      funext fun x ↦ by dsimp [g₀]; rw [sub_neg_eq_add]
    have hd : deriv (deriv g₀) u = deriv (deriv asymHalf) (u + Real.pi / 2) := by
      rw [hg₀_eq, hd0, sub_neg_eq_add]
    rw [hd]; exact abs_asymHalf_add_deriv_deriv_le (u + Real.pi / 2)
  have hg_cd : ContDiff ℝ 2 g := contDiff_periodizeCentered hP hr0 hrP hg₀_cd
    (fun _ ↦ asymHalf_shift_eq_zero_of_gt)
  have hgs_cd : ContDiff ℝ 2 (fun x ↦ g (x - Real.pi / 2)) :=
    hg_cd.comp (contDiff_id.sub contDiff_const)
  have hd1 : deriv oscAsymSupportFun = deriv (fun x ↦ g (x - Real.pi / 2)) := funext fun x ↦ by
    rw [oscAsymSupportFun_def]
    exact (((hgs_cd.differentiable (by norm_num) x).hasDerivAt).const_add 1).deriv
  rw [oscAsymSupportFun_apply, hd1, deriv_deriv_shift hg_cd]
  have hbd := abs_periodizeCentered_add_deriv_deriv_le hP hr0 hrP (by norm_num) hg₀_cd
    (fun _ ↦ asymHalf_shift_eq_zero_of_gt) hg₀_bd (ψ - Real.pi / 2)
  linarith [(abs_le.mp hbd).1]

/-- Support-parametrized `C²` strictly convex curve with support function `oscAsymSupportFun`. -/
noncomputable def oscAsymSupportCurve : Geometry.SupportConvexCurve where
  h := oscAsymSupportFun
  contDiff_h := contDiff_oscAsymSupportFun.of_le (by norm_num)
  periodic_h := oscAsymSupportFun_periodic
  radiusOfCurvature_pos := oscAsymSupportFun_radiusOfCurvature_pos

@[simp]
theorem oscAsymSupportCurve_h (ψ : ℝ) : oscAsymSupportCurve.h ψ = oscAsymSupportFun ψ := by rfl

theorem oscAsymSupportCurve_h_eq_one_add_asymHalf {ψ : ℝ}
    (hψ : ψ ∈ Ioo (-Real.pi / 2) (3 * Real.pi / 2)) :
    oscAsymSupportCurve.h ψ = 1 + asymHalf ψ := by
  have hP : (0 : ℝ) < 2 * Real.pi := by positivity
  have hmem : ψ - Real.pi / 2 ∈ Ioo (-(2 * Real.pi) / 2) ((2 * Real.pi) / 2) :=
    ⟨by linarith [hψ.1], by linarith [hψ.2]⟩
  rw [oscAsymSupportCurve_h, oscAsymSupportFun_apply,
    periodizeCentered_eq_self hP _ hmem, sub_add_cancel]

theorem oscAsymSupportCurve_h_eq_one_add_asymEta {ψ : ℝ}
    (hψ : ψ ∈ Ioo (1 / 20 : ℝ) (3 / 20)) :
    oscAsymSupportCurve.h ψ = 1 + asymEta ψ := by
  have hmem : ψ ∈ Ioo (-Real.pi / 2) (3 * Real.pi / 2) :=
    ⟨by linarith [hψ.1, Real.pi_pos], by linarith [hψ.2, Real.pi_gt_three]⟩
  rw [oscAsymSupportCurve_h_eq_one_add_asymHalf hmem, asymHalf_eq_asymEta_on_Ioo hψ]

theorem oscAsymSupportCurve_h_eq_one_on_opposite {ψ : ℝ}
    (hψ : ψ ∈ Ioo Real.pi (2 * Real.pi)) :
    oscAsymSupportCurve.h ψ = 1 := by
  let P : ℝ := 2 * Real.pi
  rw [oscAsymSupportCurve_h, oscAsymSupportFun_apply,
    periodizeCentered_eq_zero_of_forall_dist (fun _ ↦ asymHalf_shift_eq_zero_of_gt), add_zero]
  intro m
  by_cases hm : m ≤ 0
  · have hm' : (m : ℝ) * P ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hm) (by dsimp [P]; positivity)
    have hpos : Real.pi / 2 < ψ - Real.pi / 2 - (m : ℝ) * P := by linarith [hψ.1]
    exact lt_of_lt_of_le hpos (le_abs_self _)
  · have hm1 : 1 ≤ m := by omega
    have hm' : 1 * P ≤ (m : ℝ) * P :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hm1) (by dsimp [P]; positivity)
    have hneg : ψ - Real.pi / 2 - (m : ℝ) * P < -(Real.pi / 2) := by
      dsimp [P] at hm'; linarith [hψ.2]
    exact lt_of_lt_of_le (by linarith : Real.pi / 2 < -(ψ - Real.pi / 2 - (m : ℝ) * P))
      (neg_le_abs _)

theorem oscAsymSupportCurve_point_eq_unitOuterNormal {ψ : ℝ}
    (hψ : ψ ∈ Ioo Real.pi (2 * Real.pi)) :
    oscAsymSupportCurve.point ψ = Geometry.unitOuterNormal ψ := by
  have heq : oscAsymSupportCurve.h =ᶠ[𝓝 ψ] fun _ ↦ (1 : ℝ) := by
    filter_upwards [Ioo_mem_nhds hψ.1 hψ.2] with t ht
    exact oscAsymSupportCurve_h_eq_one_on_opposite ht
  have hd : deriv oscAsymSupportCurve.h ψ = 0 := by
    rw [heq.deriv.self_of_nhds, deriv_const]
  rw [oscAsymSupportCurve.point_apply, oscAsymSupportCurve_h_eq_one_on_opposite hψ, hd,
    one_smul, zero_smul, add_zero]

/-- `C²` strictly convex quasi-asymmetric Fermi curve built from `oscAsymSupportCurve`. -/
noncomputable def oscillatoryAsymmetricCurve : FermiCurve :=
  supportCurveToFermiCurve oscAsymSupportCurve
    (by rw [funext oscAsymSupportCurve_h]; exact contDiff_oscAsymSupportFun)

/-- Definitional equality for `oscillatoryAsymmetricCurve`. -/
theorem oscillatoryAsymmetricCurve_def :
    oscillatoryAsymmetricCurve =
      supportCurveToFermiCurve oscAsymSupportCurve
        (by rw [funext oscAsymSupportCurve_h]; exact contDiff_oscAsymSupportFun) := by rfl

@[simp]
theorem oscillatoryAsymmetricCurve_carrier :
    ((oscillatoryAsymmetricCurve : FermiCurve) : Set Plane) =
      Set.range oscAsymSupportCurve.point := by
  rw [oscillatoryAsymmetricCurve_def, supportCurveToFermiCurve_carrier]

@[simp]
theorem mem_oscillatoryAsymmetricCurve {k : Plane} :
    k ∈ oscillatoryAsymmetricCurve ↔ k ∈ Set.range oscAsymSupportCurve.point := by
  rw [oscillatoryAsymmetricCurve_def, mem_supportCurveToFermiCurve]

/-- `oscillatoryAsymmetricCurve` is `C²`. -/
theorem oscillatoryAsymmetricCurve_isCr_two : oscillatoryAsymmetricCurve.IsCr 2 :=
  supportCurveToFermiCurve_isCr_two oscAsymSupportCurve
    (by rw [funext oscAsymSupportCurve_h]; exact contDiff_oscAsymSupportFun)

/-- `oscillatoryAsymmetricCurve` is strictly convex. -/
theorem oscillatoryAsymmetricCurve_isStrictlyConvex :
    oscillatoryAsymmetricCurve.IsStrictlyConvex :=
  supportCurveToFermiCurve_isStrictlyConvex oscAsymSupportCurve
    (by rw [funext oscAsymSupportCurve_h]; exact contDiff_oscAsymSupportFun)

/-! ### Section 4: Proof of `IsQuasiAsymmetric 2` for `oscillatoryAsymmetricCurve` -/

private theorem countable_zeroSet_Ioo_of_analytic {g f : ℝ → ℝ} {a b : ℝ}
    (hf : AnalyticOnNhd ℝ f Set.univ) (heq : Set.EqOn g f (Ioo a b))
    (hne : ∃ x₀ ∈ Ioo a b, g x₀ + deriv (deriv g) x₀ ≠ 0) :
    {x ∈ Ioo a b | g x + deriv (deriv g) x = 0}.Countable := by
  let Φ : ℝ → ℝ := fun x ↦ f x + deriv (deriv f) x
  have hΦ_an : AnalyticOnNhd ℝ Φ (Ioo a b) :=
    (hf.add hf.deriv.deriv).mono (subset_univ _)
  have hΦ_eq : ∀ x ∈ Ioo a b, g x + deriv (deriv g) x = Φ x := fun x hx ↦ by
    have hev : g =ᶠ[𝓝 x] f := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact heq hy
    rw [hev.self_of_nhds, hev.deriv.deriv.self_of_nhds]
  obtain ⟨x₀, hx₀, hgx₀⟩ := hne
  have hnot_eq0 : ¬ Set.EqOn Φ 0 (Ioo a b) := fun h0 ↦
    hgx₀ ((hΦ_eq x₀ hx₀).trans (h0 hx₀))
  have hcod : {x : ℝ | Φ x = 0}ᶜ ∈ Filter.codiscreteWithin (Ioo a b) :=
    (hΦ_an.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_Ioo).resolve_left hnot_eq0
  have hdisc : IsDiscrete ({x : ℝ | Φ x = 0} ∩ Ioo a b) := isDiscrete_of_codiscreteWithin hcod
  have : DiscreteTopology ({x : ℝ | Φ x = 0} ∩ Ioo a b : Set ℝ) :=
    isDiscrete_iff_discreteTopology.mp hdisc
  have hcnt : ({x : ℝ | Φ x = 0} ∩ Ioo a b).Countable :=
    Set.countable_coe_iff.mp (TopologicalSpace.separableSpace_iff_countable.mp inferInstance)
  refine hcnt.mono fun x hx ↦ ?_
  exact ⟨(hΦ_eq x hx.1).symm.trans hx.2, hx.1⟩

private theorem exists_mem_Ioo_ne_zero_of_left {h : ℝ → ℝ} {a b : ℝ}
    (hh : Continuous h) (hab : a < b) (ha : h a ≠ 0) :
    ∃ x₀ ∈ Ioo a b, h x₀ ≠ 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_ne_fun hh continuous_const) a ha
  let δ := min (ε / 2) ((b - a) / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hab))
  refine ⟨a + δ, ⟨by linarith, by linarith [min_le_right (ε / 2) ((b - a) / 2)]⟩, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq]
  have hle : δ ≤ ε / 2 := min_le_left _ _
  rw [show a + δ - a = δ by ring, abs_of_pos hδ]; linarith

private theorem exists_mem_Ioo_ne_zero_of_right {h : ℝ → ℝ} {a b : ℝ}
    (hh : Continuous h) (hab : a < b) (hb : h b ≠ 0) :
    ∃ x₀ ∈ Ioo a b, h x₀ ≠ 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_ne_fun hh continuous_const) b hb
  let δ := min (ε / 2) ((b - a) / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hab))
  refine ⟨b - δ, ⟨by linarith [min_le_right (ε / 2) ((b - a) / 2)], by linarith⟩, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq]
  have hle : δ ≤ ε / 2 := min_le_left _ _
  rw [show b - δ - b = -δ by ring, abs_neg, abs_of_pos hδ]; linarith

private theorem analyticOnNhd_quarticScale (a b : ℝ) :
    AnalyticOnNhd ℝ (fun x : ℝ ↦ (1 / 100000 : ℝ) *
      (((x - a) / (b - a)) ^ 4 * (1 - (x - a) / (b - a)) ^ 4)) Set.univ := by
  have ht : AnalyticOnNhd ℝ (fun x : ℝ ↦ (x - a) * (b - a)⁻¹) Set.univ :=
    (analyticOnNhd_id.sub analyticOnNhd_const).mul analyticOnNhd_const
  simpa [div_eq_mul_inv] using
    analyticOnNhd_const.mul ((ht.pow 4).mul ((analyticOnNhd_const.sub ht).pow 4))

private theorem countable_zeroSet_gap_Ioo {a b : ℝ} (hab : a < b)
    (hLinv : 1 / 4 ≤ (b - a)⁻¹)
    (heq_g : Set.EqOn asymHalf (gapBump a b) (Ioo a b)) :
    {u ∈ Ioo a b | asymHalf u + deriv (deriv asymHalf) u = 0}.Countable := by
  let f : ℝ → ℝ := fun x ↦ (1 / 100000 : ℝ) *
    (((x - a) / (b - a)) ^ 4 * (1 - (x - a) / (b - a)) ^ 4)
  have heq : Set.EqOn asymHalf f (Ioo a b) := fun u hu ↦ by
    have hL : 0 < b - a := sub_pos.mpr hab
    have ht : 0 ≤ (u - a) / (b - a) ∧ (u - a) / (b - a) ≤ 1 :=
      ⟨div_nonneg (by linarith [hu.1]) hL.le, (div_le_iff₀ hL).mpr (by linarith [hu.2])⟩
    rw [heq_g hu, gapBump_apply, quarticBump_def]
    simp [ht, f]
  refine countable_zeroSet_Ioo_of_analytic (analyticOnNhd_quarticScale a b) heq ?_
  let um := (a + b) / 2
  have hum : um ∈ Ioo a b := ⟨by dsimp [um]; linarith, by dsimp [um]; linarith⟩
  refine ⟨um, hum, ?_⟩
  have hev : asymHalf =ᶠ[𝓝 um] f := by
    filter_upwards [Ioo_mem_nhds hum.1 hum.2] with x hx using heq hx
  rw [hev.self_of_nhds, hev.deriv.deriv.self_of_nhds]
  let L := b - a
  have hL : 0 < L := sub_pos.mpr hab
  have hd1 : ∀ x, HasDerivAt f
      ((1 / 100000 : ℝ) * (L⁻¹ * (4 * ((x - a) / L) ^ 3 * (1 - (x - a) / L) ^ 3 *
        (1 - 2 * ((x - a) / L))))) x := fun x ↦ by
    have hin : HasDerivAt (fun y ↦ (y - a) / L) L⁻¹ x :=
      (((hasDerivAt_id x).sub_const a).div_const L).congr_deriv (by ring)
    exact (((hasDerivAt_quarticPoly ((x - a) / L)).comp x hin).const_mul
      (1 / 100000 : ℝ)).congr_deriv (by ring)
  have hd2 : HasDerivAt (deriv f)
      ((1 / 100000 : ℝ) * (L⁻¹ ^ 2 * (4 * ((um - a) / L) ^ 2 * (1 - (um - a) / L) ^ 2 *
        (3 - 14 * ((um - a) / L) + 14 * ((um - a) / L) ^ 2)))) um := by
    rw [show deriv f = fun x ↦ (1 / 100000 : ℝ) *
        (L⁻¹ * (4 * ((x - a) / L) ^ 3 * (1 - (x - a) / L) ^ 3 * (1 - 2 * ((x - a) / L))))
      from funext fun x ↦ (hd1 x).deriv]
    have hin : HasDerivAt (fun y ↦ (y - a) / L) L⁻¹ um :=
      (((hasDerivAt_id um).sub_const a).div_const L).congr_deriv (by ring)
    exact ((((hasDerivAt_quarticPoly_d1 ((um - a) / L)).comp um hin).const_mul L⁻¹).const_mul
      (1 / 100000 : ℝ)).congr_deriv (by ring)
  have hmid_t : (um - a) / L = 1 / 2 := by
    dsimp [um, L]; field_simp [hL.ne']; ring
  rw [hd2.deriv]
  dsimp only [f]
  change (1 / 100000 : ℝ) * (((um - a) / L) ^ 4 * (1 - (um - a) / L) ^ 4) +
    (1 / 100000 : ℝ) * (L⁻¹ ^ 2 * (4 * ((um - a) / L) ^ 2 * (1 - (um - a) / L) ^ 2 *
      (3 - 14 * ((um - a) / L) + 14 * ((um - a) / L) ^ 2))) ≠ 0
  rw [hmid_t]
  have hL2 : (1 / 16 : ℝ) ≤ L⁻¹ ^ 2 := by
    calc (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2 := by norm_num
      _ ≤ L⁻¹ ^ 2 := pow_le_pow_left₀ (by norm_num) hLinv 2
  nlinarith

private theorem analyticOnNhd_hermiteCos (c α β a freq : ℝ) :
    AnalyticOnNhd ℝ (fun x : ℝ ↦
      c * hermitePoly (α * x + β) * Real.cos (freq * (x - a))) Set.univ := by
  have ht : AnalyticOnNhd ℝ (fun x : ℝ ↦ α * x + β) Set.univ :=
    (analyticOnNhd_const.mul analyticOnNhd_id).add analyticOnNhd_const
  have hp : AnalyticOnNhd ℝ (fun x : ℝ ↦ hermitePoly (α * x + β)) Set.univ := by
    rw [show (fun x : ℝ ↦ hermitePoly (α * x + β)) =
      fun x : ℝ ↦ 35 * (α * x + β) ^ 4 - 84 * (α * x + β) ^ 5 +
        70 * (α * x + β) ^ 6 - 20 * (α * x + β) ^ 7 from funext fun x ↦ hermitePoly_def _]
    exact ((((analyticOnNhd_const.mul (ht.pow 4)).sub
      (analyticOnNhd_const.mul (ht.pow 5))).add
      (analyticOnNhd_const.mul (ht.pow 6))).sub
      (analyticOnNhd_const.mul (ht.pow 7)))
  have hc : AnalyticOnNhd ℝ (fun x : ℝ ↦ Real.cos (freq * (x - a))) Set.univ :=
    Real.analyticOnNhd_cos.comp
      (analyticOnNhd_const.mul (analyticOnNhd_id.sub analyticOnNhd_const)) (mapsTo_univ _ _)
  exact (analyticOnNhd_const.mul hp).mul hc

private theorem countable_zeroSet_packet (n : ℕ) :
    {u ∈ Ioo (pktStart n) (pktStart (n + 1)) |
      asymHalf u + deriv (deriv asymHalf) u = 0}.Countable := by
  let a := pktStart n
  let L := pktLen n
  let freq := pktFreq n
  let A := pktAmp n
  have hL : 0 < L := pktLen_pos n
  have hA : 0 < A := pktAmp_pos n
  have hfreq : 2 ≤ freq := by
    dsimp [freq]; rw [pktFreq_apply]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hlen : pktLen n ≤ 1 / 20 := pktLen_le n
    rw [le_div_iff₀ hL]; nlinarith
  have hfreq2 : 4 ≤ freq ^ 2 := by nlinarith
  let u₁ := a + L / 4
  let u₂ := a + 3 * L / 4
  let u₃ := a + L
  have ha_sub : Ioo a u₃ ⊆ Ioo (1 / 20 : ℝ) (3 / 20) := fun u hu ↦ by
    have h1 := (pktStart_mem_Ico n).1
    have h2 := (pktStart_mem_Ico (n + 1)).2
    rw [pktStart_succ] at h2
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  let hcurv : ℝ → ℝ := fun x ↦ asymHalf x + deriv (deriv asymHalf) x
  have hhcurv_cont : Continuous hcurv := by
    have hcd2 : ContDiff ℝ 2 asymHalf := contDiff_asymHalf.of_le (by norm_num)
    have hdf_cd : ContDiff ℝ 1 (deriv asymHalf) := ((contDiff_succ_iff_deriv (n := 1)).mp hcd2).2.2
    exact hcd2.continuous.add (hdf_cd.continuous_deriv le_rfl)
  -- Middle piece `(u₁, u₂)` and values at `u₁`, `u₂`
  let f_mid : ℝ → ℝ := fun x ↦ A * Real.cos (freq * (x - a))
  have heq_mid : Set.EqOn asymHalf f_mid (Ioo u₁ u₂) := fun x hx ↦ by
    rw [asymHalf_eq_asymEta_on_Ioo (ha_sub ⟨by dsimp [u₁] at hx; linarith [hx.1],
      by dsimp [u₂, u₃] at hx ⊢; linarith [hx.2]⟩),
      asymEta_eq_cos_on_core ⟨hx.1.le, hx.2.le⟩]
  have hf_mid_d2 : ∀ x, f_mid x + deriv (deriv f_mid) x =
      A * (1 - freq ^ 2) * Real.cos (freq * (x - a)) := fun x ↦ by
    have hd1 : ∀ y, HasDerivAt f_mid (-(A * freq) * Real.sin (freq * (y - a))) y := fun y ↦ by
      have hin : HasDerivAt (fun z ↦ freq * (z - a)) freq y :=
        (((hasDerivAt_id y).sub_const a).const_mul freq).congr_deriv (by ring)
      exact (((Real.hasDerivAt_cos _).comp y hin).const_mul A).congr_deriv (by ring)
    have hd2 : HasDerivAt (deriv f_mid) (-(A * freq ^ 2) * Real.cos (freq * (x - a))) x := by
      rw [show deriv f_mid = fun y ↦ -(A * freq) * Real.sin (freq * (y - a)) from
        funext fun y ↦ (hd1 y).deriv]
      have hin : HasDerivAt (fun z ↦ freq * (z - a)) freq x :=
        (((hasDerivAt_id x).sub_const a).const_mul freq).congr_deriv (by ring)
      exact (((Real.hasDerivAt_sin _).comp x hin).const_mul (-(A * freq))).congr_deriv (by ring)
    rw [hd2.deriv]; dsimp [f_mid]; ring
  have hcurv_on_mid : ∀ x ∈ Ioo u₁ u₂, hcurv x = A * (1 - freq ^ 2) * Real.cos (freq * (x - a)) :=
    fun x hx ↦ by
      have hev : asymHalf =ᶠ[𝓝 x] f_mid := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using heq_mid hy
      dsimp [hcurv]
      rw [hev.self_of_nhds, hev.deriv.deriv.self_of_nhds, hf_mid_d2 x]
  have hu₁_ne : hcurv u₁ ≠ 0 := by
    have : Filter.NeBot (𝓝[Ioo u₁ u₂] u₁) :=
      mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo (by dsimp [u₁, u₂]; linarith : u₁ ≠ u₂) ▸
        left_mem_Icc.mpr (by dsimp [u₁, u₂]; linarith))
    have ht1 : Tendsto hcurv (𝓝[Ioo u₁ u₂] u₁) (𝓝 (hcurv u₁)) :=
      hhcurv_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun x ↦ A * (1 - freq ^ 2) * Real.cos (freq * (x - a)))
        (𝓝[Ioo u₁ u₂] u₁) (𝓝 (A * (1 - freq ^ 2) * Real.cos (freq * (u₁ - a)))) :=
      (by fun_prop : Continuous _).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht2' : Tendsto hcurv (𝓝[Ioo u₁ u₂] u₁)
        (𝓝 (A * (1 - freq ^ 2) * Real.cos (freq * (u₁ - a)))) :=
      ht2.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ (hcurv_on_mid x hx).symm)
    have hval := tendsto_nhds_unique ht1 ht2'
    have hcos1 : Real.cos (freq * (u₁ - a)) = 1 := by
      dsimp [u₁, a, freq, L]
      rw [show pktStart n + pktLen n / 4 - pktStart n = pktLen n / 4 by ring,
        show pktFreq n * (pktLen n / 4) = (pktFreq n * pktLen n) / 4 by ring,
        pktFreq_mul_pktLen,
        show (8 * Real.pi * ((n + 1 : ℕ) : ℝ)) / 4 = (((n + 1 : ℕ) : ℤ) : ℝ) * (2 * Real.pi) by
          push_cast; ring,
        Real.cos_int_mul_two_pi]
    rw [hval, hcos1, mul_one]
    exact mul_ne_zero hA.ne' (by linarith)
  have hu₂_ne : hcurv u₂ ≠ 0 := by
    have : Filter.NeBot (𝓝[Ioo u₁ u₂] u₂) :=
      mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo (by dsimp [u₁, u₂]; linarith : u₁ ≠ u₂) ▸
        right_mem_Icc.mpr (by dsimp [u₁, u₂]; linarith))
    have ht1 : Tendsto hcurv (𝓝[Ioo u₁ u₂] u₂) (𝓝 (hcurv u₂)) :=
      hhcurv_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun x ↦ A * (1 - freq ^ 2) * Real.cos (freq * (x - a)))
        (𝓝[Ioo u₁ u₂] u₂) (𝓝 (A * (1 - freq ^ 2) * Real.cos (freq * (u₂ - a)))) :=
      (by fun_prop : Continuous _).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht2' : Tendsto hcurv (𝓝[Ioo u₁ u₂] u₂)
        (𝓝 (A * (1 - freq ^ 2) * Real.cos (freq * (u₂ - a)))) :=
      ht2.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ (hcurv_on_mid x hx).symm)
    have hval := tendsto_nhds_unique ht1 ht2'
    have hcos2 : Real.cos (freq * (u₂ - a)) = 1 := by
      dsimp [u₂, a, freq, L]
      rw [show pktStart n + 3 * pktLen n / 4 - pktStart n = 3 * pktLen n / 4 by ring,
        show pktFreq n * (3 * pktLen n / 4) = 3 * (pktFreq n * pktLen n) / 4 by ring,
        pktFreq_mul_pktLen,
        show 3 * (8 * Real.pi * ((n + 1 : ℕ) : ℝ)) / 4 =
          ((3 * (n + 1) : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
        ← Int.cast_natCast, Real.cos_int_mul_two_pi]
    rw [hval, hcos2, mul_one]
    exact mul_ne_zero hA.ne' (by linarith)
  -- Analyticity on the 3 open subintervals
  have hcnt_mid : {u ∈ Ioo u₁ u₂ | hcurv u = 0}.Countable := by
    have hf_an : AnalyticOnNhd ℝ f_mid Set.univ :=
      analyticOnNhd_const.mul (Real.analyticOnNhd_cos.comp
        (analyticOnNhd_const.mul (analyticOnNhd_id.sub analyticOnNhd_const)) (mapsTo_univ _ _))
    exact countable_zeroSet_Ioo_of_analytic hf_an heq_mid
      (exists_mem_Ioo_ne_zero_of_left hhcurv_cont (by dsimp [u₁, u₂]; linarith) hu₁_ne)
  have hasym_on_pkt : ∀ x ∈ Ioo (pktStart n) (pktStart (n + 1)),
      asymEta x = A * hermiteUnitBump ((x - a) / L) * Real.cos (freq * (x - a)) :=
    fun x hx_pkt ↦ by
      rw [asymEta_apply]
      refine tsum_eq_single n fun m hmn ↦ ?_
      have hnot : x ∉ Ioo (pktStart m) (pktStart (m + 1)) := fun hm ↦
        disjoint_left.mp (pktStart_Ioo_disjoint hmn) hm hx_pkt
      rw [pktStart_succ] at hnot
      rcases not_and_or.mp hnot with h1 | h2
      · rw [hermiteUnitBump_eq_zero_of_le_zero
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (pktLen_pos m).le), mul_zero, zero_mul]
      · rw [hermiteUnitBump_eq_zero_of_one_le ((one_le_div (pktLen_pos m)).mpr (by linarith)),
          mul_zero, zero_mul]
  have hcnt_left : {u ∈ Ioo a u₁ | hcurv u = 0}.Countable := by
    let f_L : ℝ → ℝ := fun x ↦ A * hermitePoly ((4 * L⁻¹) * x + (-4 * a * L⁻¹)) *
      Real.cos (freq * (x - a))
    have heq_L : Set.EqOn asymHalf f_L (Ioo a u₁) := fun x hx ↦ by
      have hx_pkt : x ∈ Ioo (pktStart n) (pktStart (n + 1)) := by
        rw [pktStart_succ]; exact ⟨hx.1, by dsimp [u₁, a, L] at hx; linarith [hx.2]⟩
      rw [asymHalf_eq_asymEta_on_Ioo (ha_sub ⟨hx.1, by dsimp [u₁, u₃] at hx ⊢; linarith [hx.2]⟩),
        hasym_on_pkt x hx_pkt, hermiteUnitBump_apply]
      have ht_pos : ¬ (4 * ((x - a) / L) ≤ 0) := by
        have := div_pos (sub_pos.mpr hx.1) hL; linarith
      have ht_le : 4 * ((x - a) / L) ≤ 1 := by
        have : (x - a) / L < 1 / 4 := (div_lt_iff₀ hL).mpr (by dsimp [u₁] at hx; linarith [hx.2])
        linarith
      have hr1 : hermiteRamp (4 * ((x - a) / L)) = hermitePoly (4 * ((x - a) / L)) := by
        simp [hermiteRamp_def, ht_pos, ht_le]
      have h2a : ¬ (4 * (1 - (x - a) / L) ≤ 0) := by linarith
      have h2b : ¬ (4 * (1 - (x - a) / L) ≤ 1) := by linarith
      have hr2 : hermiteRamp (4 * (1 - (x - a) / L)) = 1 := by
        simp [hermiteRamp_def, h2a, h2b]
      rw [hr1, hr2, mul_one, show 4 * ((x - a) / L) = 4 * L⁻¹ * x + -4 * a * L⁻¹ by ring]
    exact countable_zeroSet_Ioo_of_analytic
      (analyticOnNhd_hermiteCos A (4 * L⁻¹) (-4 * a * L⁻¹) a freq) heq_L
      (exists_mem_Ioo_ne_zero_of_right hhcurv_cont (by dsimp [u₁]; linarith) hu₁_ne)
  have hcnt_right : {u ∈ Ioo u₂ u₃ | hcurv u = 0}.Countable := by
    let f_R : ℝ → ℝ := fun x ↦ A * hermitePoly ((-4 * L⁻¹) * x + (4 + 4 * a * L⁻¹)) *
      Real.cos (freq * (x - a))
    have heq_R : Set.EqOn asymHalf f_R (Ioo u₂ u₃) := fun x hx ↦ by
      have hx_pkt : x ∈ Ioo (pktStart n) (pktStart (n + 1)) := by
        rw [pktStart_succ]; exact ⟨by dsimp [u₂, a, L] at hx; linarith [hx.1], hx.2⟩
      rw [asymHalf_eq_asymEta_on_Ioo (ha_sub ⟨by dsimp [u₂] at hx; linarith [hx.1], hx.2⟩),
        hasym_on_pkt x hx_pkt, hermiteUnitBump_apply]
      have ht_gt : 3 / 4 < (x - a) / L :=
        (lt_div_iff₀ hL).mpr (by dsimp [u₂] at hx; linarith [hx.1])
      have ht_lt1 : (x - a) / L < 1 :=
        (div_lt_one hL).mpr (by dsimp [u₃] at hx; linarith [hx.2])
      have h1a : ¬ (4 * ((x - a) / L) ≤ 0) := by linarith
      have h1b : ¬ (4 * ((x - a) / L) ≤ 1) := by linarith
      have hr1 : hermiteRamp (4 * ((x - a) / L)) = 1 := by
        simp [hermiteRamp_def, h1a, h1b]
      have h2a : ¬ (4 * (1 - (x - a) / L) ≤ 0) := by linarith
      have h2b : 4 * (1 - (x - a) / L) ≤ 1 := by linarith
      have hr2 : hermiteRamp (4 * (1 - (x - a) / L)) = hermitePoly (4 * (1 - (x - a) / L)) := by
        simp [hermiteRamp_def, h2a, h2b]
      rw [hr1, one_mul, hr2,
        show 4 * (1 - (x - a) / L) = (-4 * L⁻¹) * x + (4 + 4 * a * L⁻¹) by ring]
    exact countable_zeroSet_Ioo_of_analytic
      (analyticOnNhd_hermiteCos A (-4 * L⁻¹) (4 + 4 * a * L⁻¹) a freq) heq_R
      (exists_mem_Ioo_ne_zero_of_left hhcurv_cont (by dsimp [u₂, u₃]; linarith) hu₂_ne)
  have hsub : {u ∈ Ioo (pktStart n) (pktStart (n + 1)) | hcurv u = 0} ⊆
      ({u₁} ∪ {u₂}) ∪ {u ∈ Ioo a u₁ | hcurv u = 0} ∪
        {u ∈ Ioo u₁ u₂ | hcurv u = 0} ∪ {u ∈ Ioo u₂ u₃ | hcurv u = 0} := by
    intro u ⟨hu_mem, hu0⟩
    rw [pktStart_succ] at hu_mem
    rcases lt_trichotomy u u₁ with hlt1 | rfl | hgt1
    · exact Or.inl (Or.inl (Or.inr ⟨⟨hu_mem.1, hlt1⟩, hu0⟩))
    · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
    · rcases lt_trichotomy u u₂ with hlt2 | rfl | hgt2
      · exact Or.inl (Or.inr ⟨⟨hgt1, hlt2⟩, hu0⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))
      · exact Or.inr ⟨⟨hgt2, hu_mem.2⟩, hu0⟩
  exact (((((Set.countable_singleton u₁).union (Set.countable_singleton u₂)).union hcnt_left).union
    hcnt_mid).union hcnt_right).mono hsub

private theorem countable_asymHalf_curv_zero_Ioo :
    {u ∈ Ioo (0 : ℝ) Real.pi | asymHalf u + deriv (deriv asymHalf) u = 0}.Countable := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hc1 : {u ∈ Ioo (0 : ℝ) (1 / 20) |
      asymHalf u + deriv (deriv asymHalf) u = 0}.Countable :=
    countable_zeroSet_gap_Ioo (by norm_num) (by norm_num) fun u hu ↦ by
      rw [asymHalf_apply,
        asymEta_eq_zero_of_not_mem (fun h ↦ by linarith [hu.2, h.1]),
        gapBump_eq_zero_of_not_mem (a := 3 / 20) (b := Real.pi) (by linarith)
          (fun h ↦ by linarith [hu.2, h.1])]
      ring
  have hc2 : {u ∈ Ioo (3 / 20 : ℝ) Real.pi |
      asymHalf u + deriv (deriv asymHalf) u = 0}.Countable :=
    countable_zeroSet_gap_Ioo (by linarith)
      (by rw [le_inv_comm₀ (by norm_num) (by linarith)]; linarith) fun u hu ↦ by
      rw [asymHalf_apply,
        gapBump_eq_zero_of_not_mem (a := 0) (b := 1 / 20) (by norm_num)
          (fun h ↦ by linarith [hu.1, h.2]),
        asymEta_eq_zero_of_not_mem (fun h ↦ by linarith [hu.1, h.2])]
      ring
  have hc_pkts : (⋃ n : ℕ, {u ∈ Ioo (pktStart n) (pktStart (n + 1)) |
      asymHalf u + deriv (deriv asymHalf) u = 0}).Countable :=
    Set.countable_iUnion countable_zeroSet_packet
  have hsub : {u ∈ Ioo (0 : ℝ) Real.pi | asymHalf u + deriv (deriv asymHalf) u = 0} ⊆
      ({1 / 20, 3 / 20} : Set ℝ) ∪ Set.range pktStart ∪
        {u ∈ Ioo (0 : ℝ) (1 / 20) | asymHalf u + deriv (deriv asymHalf) u = 0} ∪
        {u ∈ Ioo (3 / 20 : ℝ) Real.pi | asymHalf u + deriv (deriv asymHalf) u = 0} ∪
        ⋃ n : ℕ, {u ∈ Ioo (pktStart n) (pktStart (n + 1)) |
          asymHalf u + deriv (deriv asymHalf) u = 0} := by
    intro u ⟨hu, hu0⟩
    rcases lt_trichotomy u (1 / 20) with hlt1 | rfl | hgt1
    · exact Or.inl (Or.inl (Or.inr ⟨⟨hu.1, hlt1⟩, hu0⟩))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl))))
    · rcases lt_trichotomy u (3 / 20) with hlt2 | rfl | hgt2
      · have hu_ico : u ∈ ⋃ n : ℕ, Ico (pktStart n) (pktStart (n + 1)) := by
          rw [iUnion_pktStart_Ico]; exact ⟨hgt1.le, hlt2⟩
        obtain ⟨n, hn⟩ := mem_iUnion.mp hu_ico
        rcases eq_or_lt_of_le hn.1 with heq | hlt_n
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨n, heq⟩)))
        · exact Or.inr (mem_iUnion.mpr ⟨n, ⟨hlt_n, hn.2⟩, hu0⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))
      · exact Or.inl (Or.inr ⟨⟨hgt2, hu.2⟩, hu0⟩)
  have hpair : ({(1 / 20 : ℝ), 3 / 20} : Set ℝ).Countable :=
    (Set.countable_singleton _).insert _
  exact ((((hpair.union (Set.countable_range pktStart)).union hc1).union hc2).union hc_pkts).mono
    hsub

/-- `oscillatoryAsymmetricCurve` is `C²` quasi-asymmetric (`n₀ = 2`). -/
theorem oscillatoryAsymmetricCurve_isQuasiAsymmetric :
    oscillatoryAsymmetricCurve.IsQuasiAsymmetric 2 := by
  let F := oscillatoryAsymmetricCurve
  have hconv : F.IsStrictlyConvex := oscillatoryAsymmetricCurve_isStrictlyConvex
  rw [FermiCurve.isQuasiAsymmetric_iff]
  refine ⟨oscillatoryAsymmetricCurve_isCr_two, 2, le_rfl, ?_⟩
  let Z₀ := {u ∈ Ioo (0 : ℝ) Real.pi | asymHalf u + deriv (deriv asymHalf) u = 0}
  let Z : Set ℝ := ({0, Real.pi} : Set ℝ) ∪ Z₀ ∪ ((fun u ↦ u + Real.pi) '' Z₀)
  have hZ_cnt : Z.Countable :=
    (((Set.countable_singleton Real.pi).insert (0 : ℝ)).union
      countable_asymHalf_curv_zero_Ioo).union (countable_asymHalf_curv_zero_Ioo.image _)
  let badSet : Set Plane := {k ∈ (F : Set Plane) |
    ¬∃ k', F.IsAntipodal k k' ∧
      ∃ p ≤ 2, iteratedDeriv p (F.localGraph k) 0 ≠ iteratedDeriv p (F.localGraph k') 0}
  have hbad_sub : badSet ⊆ oscAsymSupportCurve.point '' Z := by
    intro k ⟨hkF, hnot⟩
    rw [oscillatoryAsymmetricCurve_carrier] at hkF
    obtain ⟨ψ₀, rfl⟩ := hkF
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    let m : ℤ := ⌊ψ₀ / (2 * Real.pi)⌋
    let ψ : ℝ := ψ₀ - (m : ℝ) * (2 * Real.pi)
    have hψ_mem : ψ ∈ Ico 0 (2 * Real.pi) :=
      ⟨by linarith [(le_div_iff₀ h2pi).mp (Int.floor_le (ψ₀ / (2 * Real.pi)))],
       by linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (ψ₀ / (2 * Real.pi)))]⟩
    have hpt_eq : oscAsymSupportCurve.point ψ₀ = oscAsymSupportCurve.point ψ := by
      conv_lhs => rw [show ψ₀ = ψ + (m : ℝ) * (2 * Real.pi) by dsimp [ψ]; ring]
      exact oscAsymSupportCurve.periodic_point.int_mul m ψ
    rw [hpt_eq] at hnot ⊢
    have hcurv_eq : oscAsymSupportCurve.curvature ψ =
        oscAsymSupportCurve.curvature (ψ + Real.pi) := by
      by_contra hne
      apply hnot
      have hmem_F : oscAsymSupportCurve.point ψ ∈ F :=
        mem_oscillatoryAsymmetricCurve.mpr (mem_range_self ψ)
      refine ⟨F.antipodal (oscAsymSupportCurve.point ψ),
        F.isAntipodal_antipodal hconv hmem_F, 2, le_rfl, ?_⟩
      dsimp only [F]
      rw [oscillatoryAsymmetricCurve_def, supportCurveToFermiCurve_antipodal_point,
        supportCurveToFermiCurve_iteratedDeriv_two_localGraph_point,
        supportCurveToFermiCurve_iteratedDeriv_two_localGraph_point]
      exact hne
    have hrad_eq : oscAsymSupportCurve.radiusOfCurvature ψ =
        oscAsymSupportCurve.radiusOfCurvature (ψ + Real.pi) := by
      rw [oscAsymSupportCurve.curvature_apply, oscAsymSupportCurve.curvature_apply, inv_inj]
        at hcurv_eq
      exact hcurv_eq
    have hrad_on_first : ∀ u ∈ Ioo (0 : ℝ) Real.pi,
        oscAsymSupportCurve.radiusOfCurvature u = 1 + (asymHalf u + deriv (deriv asymHalf) u) := by
      intro u hu
      have hev : oscAsymSupportCurve.h =ᶠ[𝓝 u] fun x ↦ 1 + asymHalf x := by
        filter_upwards [Ioo_mem_nhds hu.1 hu.2] with x hx
        exact oscAsymSupportCurve_h_eq_one_add_asymHalf
          ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩
      have hc2 : ContDiff ℝ 2 asymHalf := contDiff_asymHalf.of_le (by norm_num)
      have hd1 : deriv (fun x ↦ 1 + asymHalf x) = deriv asymHalf := funext fun x ↦
        (((hc2.differentiable (by norm_num) x).hasDerivAt).const_add 1).deriv
      rw [oscAsymSupportCurve.radiusOfCurvature_apply, hev.self_of_nhds,
        hev.deriv.deriv.self_of_nhds, hd1]
      ring
    have hrad_on_second : ∀ u ∈ Ioo Real.pi (2 * Real.pi),
        oscAsymSupportCurve.radiusOfCurvature u = 1 := by
      intro u hu
      have hev : oscAsymSupportCurve.h =ᶠ[𝓝 u] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Ioo_mem_nhds hu.1 hu.2] with x hx
        exact oscAsymSupportCurve_h_eq_one_on_opposite hx
      rw [oscAsymSupportCurve.radiusOfCurvature_apply, hev.self_of_nhds,
        hev.deriv.deriv.self_of_nhds]
      simp [deriv_const']
    refine ⟨ψ, ?_, rfl⟩
    rcases eq_or_lt_of_le hψ_mem.1 with h0 | hpos
    · exact Or.inl (Or.inl (by simp [← h0]))
    · rcases lt_trichotomy ψ Real.pi with hlt_pi | hpsi_eq | hgt_pi
      · have h1 := hrad_on_first ψ ⟨hpos, hlt_pi⟩
        have h2 := hrad_on_second (ψ + Real.pi) ⟨by linarith, by linarith⟩
        exact Or.inl (Or.inr ⟨⟨hpos, hlt_pi⟩, by linarith⟩)
      · exact Or.inl (Or.inl (by simp [hpsi_eq]))
      · have hu_mem : ψ - Real.pi ∈ Ioo 0 Real.pi := ⟨by linarith, by linarith [hψ_mem.2]⟩
        have hper : oscAsymSupportCurve.radiusOfCurvature (ψ + Real.pi) =
            oscAsymSupportCurve.radiusOfCurvature (ψ - Real.pi) := by
          conv_lhs => rw [show ψ + Real.pi = (ψ - Real.pi) + 2 * Real.pi by ring]
          exact oscAsymSupportCurve.periodic_radiusOfCurvature (ψ - Real.pi)
        have h1 := hrad_on_second ψ ⟨hgt_pi, hψ_mem.2⟩
        have h2 := hrad_on_first (ψ - Real.pi) hu_mem
        rw [hper, h1, h2] at hrad_eq
        exact Or.inr ⟨ψ - Real.pi, ⟨hu_mem, by linarith⟩, by ring⟩
  let S : Set Plane := (oscAsymSupportCurve.point '' Z) ∩ (F : Set Plane)
  have hS_cnt : S.Countable := (hZ_cnt.image _).mono inter_subset_left
  let T : Set ℝ := Ico 0 F.length ∩ F.param ⁻¹' S
  have hT_cnt : T.Countable := by
    have : Countable S := hS_cnt.to_subtype
    have hinj : Function.Injective (fun x : T ↦ (⟨F.param x.1, x.2.2⟩ : S)) :=
      fun x y h ↦ Subtype.ext (F.injOn_Ico x.2.1 y.2.1 (congrArg Subtype.val h))
    exact Set.countable_coe_iff.mp (Function.Injective.countable hinj)
  have hS_eq : S = F.param '' T := by
    ext x; constructor
    · intro hx
      refine ⟨F.arcParam x, ⟨F.arcParam_mem_Ico x, ?_⟩, F.param_arcParam hx.2⟩
      simpa [F.param_arcParam hx.2] using hx
    · rintro ⟨s, hs, rfl⟩; exact hs.2
  have hS_zero : μHE[1] S = 0 := by
    rw [hS_eq, F.euclideanHausdorffMeasure_param_image hT_cnt.measurableSet
      (F.injOn_Ico.mono inter_subset_left)]
    exact hT_cnt.measure_zero volume
  refine measure_mono_null (fun k (hk : k ∈ badSet) ↦ ?_) hS_zero
  exact ⟨hbad_sub hk, hk.1⟩

end Papers.arxiv_2109_02135
