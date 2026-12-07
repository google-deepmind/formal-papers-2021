module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Guadalupe Romero, Bowen Yi, "Immersion
   and invariance orbital stabilization of underactuated mechanical systems with collocated
   pre-feedback", arXiv:2109.06724 (v2), https://arxiv.org/abs/2109.06724. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_2109_06724.ConservativePeriodicOrbits
public import Papers.arxiv_2109_06724.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Dynamics.Flow.TimeDependent

/-!
# Section 4: Port-Hamiltonian Example 1, Boundedness Refutation, and Bounded-Potential Contrast

This module formalizes Section 4 and Example 1 (`\eqref{pH:example}`)
of Romero and Yi (`arXiv:2109.06724v2`), proves the uniform boundedness refutation (**Example 1
boundedness refutation**) of the paper's unboundedness claim for the perturbed system together with
unconditional global `[0, ∞)` solution existence, and establishes the contrasting global escape
phenomenon when the logarithmic potential is replaced by a bounded potential well.

## Main declarations

- `example1Hamiltonian`, `example1ConservativeField`, `example1PerturbedField`: Example 1
  Hamiltonian `ℋ(ξ) = ½ ln(ξ₁² + 1) + ½ ξ₂²` and its conservative and perturbed vector fields.
- `example1_conservative_hamiltonian_const`, `example1_periodic_orbits`: conservation of
  `example1Hamiltonian` and non-trivial periodic orbits through every `ξ₀ ≠ 0`.
- `example1_perturbed_hamiltonian_deriv`, `example1_perturbed_uniform_bounded`,
  `example1_perturbed_at_neg1_1_bounded`, `exists_example1_perturbed_global_sol`,
  `exists_example1_perturbed_at_neg1_1_global_bounded`: explicit energy derivative, global `[0, ∞)`
  solution existence, and uniform global bound refuting the unboundedness claim at `(-1, 1)ᵀ`
  (Example 1 boundedness refutation).
- `boundedPotHamiltonian`, `boundedPotConservativeField`, `boundedPotPerturbedField`,
  `boundedPot_conservative_periodic_orbits`, `bounded_potential_perturbed_escape`,
  `exists_bounded_potential_perturbed_global_escape`: bounded-potential model retaining periodic
  orbits for `ℋ < 0` while admitting a global `[0, ∞)` solution with `‖ξ(t)‖ → ∞` under an
  exponentially decaying perturbation.

## Source correspondence

- Section 4, Example 1 (`\eqref{pH:example}`, `arxiv_v6.tex` lines
  919–941), and Figure `figfuruta/fig_1.pdf` of `arXiv:2109.06724v2`.

## Formalization Notes

- Section 4 Example 1 discrepancy (`arxiv_v6.tex` line 929 & `figfuruta/fig_1.pdf`): the paper
  claims that the perturbed port-Hamiltonian system `\eqref{pH:example}` with
  `ε_t = [exp(-t/5), -2 exp(-t/5)]ᵀ` admits an unbounded solution from `(-1, 1)ᵀ`. In fact,
  global `[0, ∞)` solutions exist from every initial state (`exists_example1_perturbed_global_sol`),
  and `W(t) = √(ℋ(ξ(t)) + 1)` has integrable growth `W'(t) ≤ (1/4 + √2) exp(-t/5)`, so every
  forward trajectory is uniformly bounded (`example1_perturbed_uniform_bounded`,
  `example1_perturbed_at_neg1_1_bounded`, and `exists_example1_perturbed_at_neg1_1_global_bounded`).
  See `Papers/arxiv_2109_06724/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2109_06724

open Filter Topology

section Definitions

/-- Example 1 Hamiltonian `ℋ(ξ) = ½ ln(ξ₁² + 1) + ½ ξ₂²` (`arxiv_v6.tex` line 927). -/
noncomputable def example1Hamiltonian (ξ : StateVec 2) : ℝ :=
  (1 / 2) * Real.log ((ξ 0) ^ 2 + 1) + (1 / 2) * (ξ 1) ^ 2

theorem example1Hamiltonian_def (ξ : StateVec 2) :
    example1Hamiltonian ξ = (1 / 2) * Real.log ((ξ 0) ^ 2 + 1) + (1 / 2) * (ξ 1) ^ 2 := by
  rfl

/-- Conservative vector field `J ∇ℋ(ξ) = (ξ₂, -ξ₁ / (ξ₁² + 1))ᵀ` of Example 1
(`\eqref{pH:example}` with `ε_t = 0`). -/
noncomputable def example1ConservativeField (ξ : StateVec 2) : StateVec 2 :=
  statePt2 (ξ 1) (-(ξ 0 / ((ξ 0) ^ 2 + 1)))

theorem example1ConservativeField_def (ξ : StateVec 2) :
    example1ConservativeField ξ = statePt2 (ξ 1) (-(ξ 0 / ((ξ 0) ^ 2 + 1))) := by rfl

@[simp]
theorem example1ConservativeField_apply_0 (ξ : StateVec 2) :
    example1ConservativeField ξ 0 = ξ 1 :=
  statePt2_apply_0 _ _

@[simp]
theorem example1ConservativeField_apply_1 (ξ : StateVec 2) :
    example1ConservativeField ξ 1 = -(ξ 0 / ((ξ 0) ^ 2 + 1)) :=
  statePt2_apply_1 _ _

/-- Perturbed non-autonomous vector field `J ∇ℋ(ξ) + [exp(-t/5), -2 exp(-t/5)]ᵀ` of Example 1
(`\eqref{pH:example}`). -/
noncomputable def example1PerturbedField (t : ℝ) (ξ : StateVec 2) : StateVec 2 :=
  statePt2 (ξ 1 + Real.exp (-(1 / 5) * t))
    (-(ξ 0 / ((ξ 0) ^ 2 + 1)) - 2 * Real.exp (-(1 / 5) * t))

theorem example1PerturbedField_def (t : ℝ) (ξ : StateVec 2) :
    example1PerturbedField t ξ =
      statePt2 (ξ 1 + Real.exp (-(1 / 5) * t))
        (-(ξ 0 / ((ξ 0) ^ 2 + 1)) - 2 * Real.exp (-(1 / 5) * t)) := by rfl

@[simp]
theorem example1PerturbedField_apply_0 (t : ℝ) (ξ : StateVec 2) :
    example1PerturbedField t ξ 0 = ξ 1 + Real.exp (-(1 / 5) * t) :=
  statePt2_apply_0 _ _

@[simp]
theorem example1PerturbedField_apply_1 (t : ℝ) (ξ : StateVec 2) :
    example1PerturbedField t ξ 1 =
      -(ξ 0 / ((ξ 0) ^ 2 + 1)) - 2 * Real.exp (-(1 / 5) * t) :=
  statePt2_apply_1 _ _

/-- Bounded-potential Hamiltonian `ℋ_bdd(ξ) = -(ξ₁² + 1)⁻¹ + ½ ξ₂²`. -/
noncomputable def boundedPotHamiltonian (ξ : StateVec 2) : ℝ :=
  -(1 / ((ξ 0) ^ 2 + 1)) + (1 / 2) * (ξ 1) ^ 2

theorem boundedPotHamiltonian_def (ξ : StateVec 2) :
    boundedPotHamiltonian ξ = -(1 / ((ξ 0) ^ 2 + 1)) + (1 / 2) * (ξ 1) ^ 2 := by rfl

/-- Conservative vector field `J ∇ℋ_bdd(ξ) = (ξ₂, -2 ξ₁ / (ξ₁² + 1)²)ᵀ`. -/
noncomputable def boundedPotConservativeField (ξ : StateVec 2) : StateVec 2 :=
  statePt2 (ξ 1) (-(2 * ξ 0 / ((ξ 0) ^ 2 + 1) ^ 2))

theorem boundedPotConservativeField_def (ξ : StateVec 2) :
    boundedPotConservativeField ξ = statePt2 (ξ 1) (-(2 * ξ 0 / ((ξ 0) ^ 2 + 1) ^ 2)) := by rfl

@[simp]
theorem boundedPotConservativeField_apply_0 (ξ : StateVec 2) :
    boundedPotConservativeField ξ 0 = ξ 1 :=
  statePt2_apply_0 _ _

@[simp]
theorem boundedPotConservativeField_apply_1 (ξ : StateVec 2) :
    boundedPotConservativeField ξ 1 = -(2 * ξ 0 / ((ξ 0) ^ 2 + 1) ^ 2) :=
  statePt2_apply_1 _ _

/-- Perturbed bounded-potential vector field `J ∇ℋ_bdd(ξ) + [0, 3 exp(-t/5)]ᵀ`. -/
noncomputable def boundedPotPerturbedField (t : ℝ) (ξ : StateVec 2) : StateVec 2 :=
  statePt2 (ξ 1) (-(2 * ξ 0 / ((ξ 0) ^ 2 + 1) ^ 2) + 3 * Real.exp (-(1 / 5) * t))

theorem boundedPotPerturbedField_def (t : ℝ) (ξ : StateVec 2) :
    boundedPotPerturbedField t ξ =
      statePt2 (ξ 1)
        (-(2 * ξ 0 / ((ξ 0) ^ 2 + 1) ^ 2) + 3 * Real.exp (-(1 / 5) * t)) := by rfl

@[simp]
theorem boundedPotPerturbedField_apply_0 (t : ℝ) (ξ : StateVec 2) :
    boundedPotPerturbedField t ξ 0 = ξ 1 :=
  statePt2_apply_0 _ _

@[simp]
theorem boundedPotPerturbedField_apply_1 (t : ℝ) (ξ : StateVec 2) :
    boundedPotPerturbedField t ξ 1 =
      -(2 * ξ 0 / ((ξ 0) ^ 2 + 1) ^ 2) + 3 * Real.exp (-(1 / 5) * t) :=
  statePt2_apply_1 _ _

end Definitions

section Example1Results

private lemma hasDerivAt_example1Hamiltonian {ξ : ℝ → StateVec 2} {v₀ v₁ t : ℝ}
    (h0 : HasDerivAt (fun s => ξ s 0) v₀ t)
    (h1 : HasDerivAt (fun s => ξ s 1) v₁ t) :
    HasDerivAt (fun s => example1Hamiltonian (ξ s))
      ((ξ t 0 / ((ξ t 0) ^ 2 + 1)) * v₀ + ξ t 1 * v₁) t := by
  have hsq0 : HasDerivAt (fun s => (ξ s 0) ^ 2 + 1) (2 * ξ t 0 * v₀) t := by
    have h := (h0.fun_mul h0).add_const 1
    convert h using 1
    · ext s; ring
    · ring
  have hlog : HasDerivAt (fun s => Real.log ((ξ s 0) ^ 2 + 1))
      ((2 * ξ t 0 * v₀) / ((ξ t 0) ^ 2 + 1)) t :=
    hsq0.log (by positivity)
  have hsq1 : HasDerivAt (fun s => (ξ s 1) ^ 2) (2 * ξ t 1 * v₁) t := by
    have h := h1.fun_mul h1
    convert h using 1
    · ext s; ring
    · ring
  have hsum := (hlog.const_mul (1 / 2)).fun_add (hsq1.const_mul (1 / 2))
  convert hsum using 1
  · ext s; rw [example1Hamiltonian_def]
  · ring

private lemma example1Hamiltonian_nonneg (ξ : StateVec 2) : 0 ≤ example1Hamiltonian ξ := by
  rw [example1Hamiltonian_def]
  have hlog : 0 ≤ Real.log ((ξ 0) ^ 2 + 1) :=
    Real.log_nonneg (by nlinarith [sq_nonneg (ξ 0)])
  have hsq : 0 ≤ (ξ 1) ^ 2 := sq_nonneg _
  positivity

private lemma example1Hamiltonian_pos_of_ne_zero {ξ : StateVec 2} (hξ : ξ ≠ 0) :
    0 < example1Hamiltonian ξ := by
  refine lt_of_le_of_ne (example1Hamiltonian_nonneg ξ) (fun heq => hξ ?_)
  have h0 : 0 ≤ (1 / 2 : ℝ) * Real.log ((ξ 0) ^ 2 + 1) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by nlinarith [sq_nonneg (ξ 0)]))
  have h1 : 0 ≤ (1 / 2 : ℝ) * (ξ 1) ^ 2 := by positivity
  rw [example1Hamiltonian_def] at heq
  have hlog0 : Real.log ((ξ 0) ^ 2 + 1) = 0 := by linarith
  have hsq1 : (ξ 1) ^ 2 = 0 := by linarith
  have hξ0 : ξ 0 = 0 := by
    have hexp := congrArg Real.exp hlog0
    rw [Real.exp_log (by positivity), Real.exp_zero] at hexp
    nlinarith [sq_nonneg (ξ 0)]
  have hξ1 : ξ 1 = 0 := sq_eq_zero_iff.mp hsq1
  ext i
  fin_cases i <;> simp [hξ0, hξ1]

/-- Energy conservation along trajectories of the conservative Example 1 system. -/
theorem example1_conservative_hamiltonian_const {ξ : ℝ → StateVec 2} {t : ℝ}
    (hξ : HasDerivAt ξ (example1ConservativeField (ξ t)) t) :
    HasDerivAt (fun s => example1Hamiltonian (ξ s)) 0 t := by
  have hd := hasDerivAt_stateVec_iff.mp hξ
  have h0 : HasDerivAt (fun s => ξ s 0) (ξ t 1) t := by
    simpa [example1ConservativeField_apply_0] using hd 0
  have h1 : HasDerivAt (fun s => ξ s 1) (-(ξ t 0 / ((ξ t 0) ^ 2 + 1))) t := by
    simpa [example1ConservativeField_apply_1] using hd 1
  convert hasDerivAt_example1Hamiltonian h0 h1 using 1
  ring

/-- Existence of a non-trivial periodic orbit for the conservative Example 1 system passing
through any nonzero initial state `ξ₀ ≠ 0`, with constant Hamiltonian value. -/
theorem example1_periodic_orbits {ξ₀ : StateVec 2} (hξ₀ : ξ₀ ≠ 0) :
    ∃ (X : ℝ → StateVec 2) (T : ℝ),
      X 0 = ξ₀ ∧
      IsNonTrivialPeriodicOrbit example1ConservativeField X T ∧
      (∀ t : ℝ, example1Hamiltonian (X t) = example1Hamiltonian ξ₀) := by
  let c := example1Hamiltonian ξ₀
  have hc_pos : 0 < c := example1Hamiltonian_pos_of_ne_zero hξ₀
  let a := Real.exp (2 * c + 1)
  have ha_gt_one : 1 < a := Real.one_lt_exp_iff.mpr (by linarith)
  have ha_pos : 0 < a := lt_trans zero_lt_one ha_gt_one
  let m : ℝ → ℝ := fun _ => 1
  let U : ℝ → ℝ := fun x => (1 / 2) * Real.log (x ^ 2 + 1)
  let rho : ℝ → ℝ := fun x => -(x / (x ^ 2 + 1))
  let beta : ℝ → ℝ := fun _ => 0
  have hU_deriv : ∀ x ∈ (Set.univ : Set ℝ), HasDerivAt U (-rho x * m x) x := by
    intro x _
    have hsq : HasDerivAt (fun y : ℝ => y ^ 2 + 1) (2 * x) x := by
      simpa [pow_one] using ((hasDerivAt_id x).pow 2).add_const 1
    have hlog := (hsq.log (by positivity)).const_mul (1 / 2)
    convert hlog using 1
    dsimp [rho, m]
    ring
  have hρ_c1 : ContDiffOn ℝ 1 rho Set.univ := by
    have hnum : ContDiff ℝ 1 (fun x : ℝ => x) := contDiff_id
    have hden : ContDiff ℝ 1 (fun x : ℝ => x ^ 2 + 1) :=
      (contDiff_id.pow 2).add contDiff_const
    exact (hnum.div hden (fun x => by positivity)).neg.contDiffOn
  have hξ₀_Icc : ξ₀ 0 ∈ Set.Icc (-a) a := by
    have hlog_le : Real.log ((ξ₀ 0) ^ 2 + 1) ≤ 2 * c := by
      have hsq1 : 0 ≤ (1 / 2 : ℝ) * (ξ₀ 1) ^ 2 := by positivity
      dsimp [c]
      rw [example1Hamiltonian_def]
      linarith
    have hexp_le : (ξ₀ 0) ^ 2 + 1 ≤ a := by
      calc
        (ξ₀ 0) ^ 2 + 1 = Real.exp (Real.log ((ξ₀ 0) ^ 2 + 1)) :=
          (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (2 * c) := Real.exp_le_exp.mpr hlog_le
        _ ≤ a := Real.exp_le_exp.mpr (by linarith)
    have habs_le : |ξ₀ 0| ≤ (ξ₀ 0) ^ 2 + 1 := by
      nlinarith [abs_nonneg (ξ₀ 0), sq_abs (ξ₀ 0), sq_nonneg (|ξ₀ 0| - 1)]
    exact abs_le.mp (habs_le.trans hexp_le)
  have hc_mem : targetHamiltonianVal m U (ξ₀ 0) (ξ₀ 1) ∈
      Set.Ioo (U 0) (min (U (-a)) (U a)) := by
    have hval : targetHamiltonianVal m U (ξ₀ 0) (ξ₀ 1) = c := by
      rw [targetHamiltonianVal_def]
      dsimp [c, m, U]
      rw [example1Hamiltonian_def]
      ring
    have hU0 : U 0 = 0 := by simp [U]
    have hUa_eq : U (-a) = U a := by simp [U]
    have hlt_a : a < a ^ 2 + 1 := by nlinarith
    have hlog_gt : 2 * c + 1 < Real.log (a ^ 2 + 1) := by
      calc
        2 * c + 1 = Real.log a := (Real.log_exp _).symm
        _ < Real.log (a ^ 2 + 1) := Real.log_lt_log ha_pos hlt_a
    have hUa_gt : c < U a := by dsimp [U]; linarith
    rw [hval, hU0, hUa_eq, min_self]
    exact ⟨hc_pos, hUa_gt⟩
  obtain ⟨X, T, hX0, hper, _, _, _, hH⟩ :=
    conservative_1dof_periodic_orbit_through (beta := beta)
      isOpen_univ (Set.subset_univ _) (by linarith) ha_pos
      (fun _ _ => zero_lt_one) (fun x _ => by simpa [beta, m] using hasDerivAt_const x (1 : ℝ))
      hU_deriv hρ_c1 contDiffOn_const
      (fun x hx => by
        have hx0 : x < 0 := hx.2
        dsimp [rho, m]
        have hden : 0 < x ^ 2 + 1 := by positivity
        linarith [show x / (x ^ 2 + 1) < 0 from div_neg_of_neg_of_pos hx0 hden])
      (fun x hx => by
        have hx0 : 0 < x := hx.1
        dsimp [rho, m]
        have hden : 0 < x ^ 2 + 1 := by positivity
        linarith [show 0 < x / (x ^ 2 + 1) from div_pos hx0 hden])
      hξ₀_Icc hc_mem
  have hvf : conservativeTargetVF rho beta = example1ConservativeField := by
    ext ξ i
    fin_cases i <;> simp [rho, beta]
  refine ⟨X, T, hX0, hvf ▸ hper, fun t => ?_⟩
  have ht := hH t
  rw [targetHamiltonianVal_def, targetHamiltonianVal_def] at ht
  dsimp [m, U] at ht
  rw [example1Hamiltonian_def, example1Hamiltonian_def]
  linarith

/-- Time derivative of `example1Hamiltonian` along trajectories of the perturbed Example 1
system `\eqref{pH:example}`. -/
theorem example1_perturbed_hamiltonian_deriv {ξ : ℝ → StateVec 2} {t : ℝ}
    (hξ : HasDerivAt ξ (example1PerturbedField t (ξ t)) t) :
    HasDerivAt (fun s => example1Hamiltonian (ξ s))
      ((ξ t 0 / ((ξ t 0) ^ 2 + 1)) * Real.exp (-(1 / 5) * t) -
        2 * ξ t 1 * Real.exp (-(1 / 5) * t)) t := by
  have hd := hasDerivAt_stateVec_iff.mp hξ
  have h0 : HasDerivAt (fun s => ξ s 0) (ξ t 1 + Real.exp (-(1 / 5) * t)) t := by
    simpa [example1PerturbedField_apply_0] using hd 0
  have h1 : HasDerivAt (fun s => ξ s 1)
      (-(ξ t 0 / ((ξ t 0) ^ 2 + 1)) - 2 * Real.exp (-(1 / 5) * t)) t := by
    simpa [example1PerturbedField_apply_1] using hd 1
  convert hasDerivAt_example1Hamiltonian h0 h1 using 1
  ring

end Example1Results

section Example1UniformBoundedness

private lemma abs_div_sq_add_one_le_half (x : ℝ) : |x / (x ^ 2 + 1)| ≤ 1 / 2 := by
  have hpos : 0 < x ^ 2 + 1 := by positivity
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  nlinarith [sq_nonneg (|x| - 1), sq_abs x]

/-- **Example 1 boundedness refutation** (`arxiv_v6.tex` line 929 & `figfuruta/fig_1.pdf`): every
forward trajectory of the perturbed port-Hamiltonian system `\eqref{pH:example}` is uniformly
bounded on `[0, ∞)` with explicit bounds on energy, coordinates, and Euclidean norm. -/
theorem example1_perturbed_uniform_bounded {ξ : ℝ → StateVec 2}
    (hξ : ∀ t ≥ 0, HasDerivAt ξ (example1PerturbedField t (ξ t)) t) :
    ∀ t ≥ 0,
      let W₀ := Real.sqrt (example1Hamiltonian (ξ 0) + 1)
      let B_W := W₀ + 5 * (1 / 4 + Real.sqrt 2)
      let H_max := B_W ^ 2 - 1
      example1Hamiltonian (ξ t) ≤ H_max ∧
        |ξ t 1| ≤ Real.sqrt (2 * H_max) ∧
        |ξ t 0| ≤ Real.sqrt (Real.exp (2 * H_max) - 1) ∧
        ‖ξ t‖ ≤ Real.sqrt (Real.exp (2 * H_max) - 1) + Real.sqrt (2 * H_max) := by
  dsimp only
  intro t ht
  let W : ℝ → ℝ := fun s => Real.sqrt (example1Hamiltonian (ξ s) + 1)
  let W' : ℝ → ℝ := fun s =>
    ((ξ s 0 / ((ξ s 0) ^ 2 + 1)) * Real.exp (-(1 / 5) * s) -
      2 * ξ s 1 * Real.exp (-(1 / 5) * s)) / (2 * W s)
  have hW_ge_one : ∀ s : ℝ, 1 ≤ W s := fun s => by
    have hH : 0 ≤ example1Hamiltonian (ξ s) := example1Hamiltonian_nonneg (ξ s)
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (example1Hamiltonian (ξ s) + 1) := Real.sqrt_le_sqrt (by linarith)
  have hW_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt W (W' s) s := by
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    have hH_deriv := (example1_perturbed_hamiltonian_deriv (hξ s hs.1)).add_const 1
    have hne : example1Hamiltonian (ξ s) + 1 ≠ 0 := by
      linarith [example1Hamiltonian_nonneg (ξ s)]
    exact hH_deriv.sqrt hne
  have hW'_cont : ContinuousOn W' (Set.Icc 0 t) := by
    have h0_cont : ContinuousOn (fun s => ξ s 0) (Set.Icc 0 t) := fun s hs =>
      (hasDerivAt_stateVec_iff.mp (hξ s hs.1) 0).continuousAt.continuousWithinAt
    have h1_cont : ContinuousOn (fun s => ξ s 1) (Set.Icc 0 t) := fun s hs =>
      (hasDerivAt_stateVec_iff.mp (hξ s hs.1) 1).continuousAt.continuousWithinAt
    have hsq0_cont : ContinuousOn (fun s => (ξ s 0) ^ 2 + 1) (Set.Icc 0 t) :=
      (h0_cont.pow 2).add continuousOn_const
    have hlog_cont : ContinuousOn (fun s => Real.log ((ξ s 0) ^ 2 + 1)) (Set.Icc 0 t) :=
      hsq0_cont.log (fun s _ => by positivity)
    have hH_cont : ContinuousOn (fun s => example1Hamiltonian (ξ s) + 1) (Set.Icc 0 t) := by
      have heq : (fun s => example1Hamiltonian (ξ s) + 1) =
          (fun s => (1 / 2) * Real.log ((ξ s 0) ^ 2 + 1) + (1 / 2) * (ξ s 1) ^ 2 + 1) := by
        ext s; rw [example1Hamiltonian_def]
      rw [heq]
      exact ((continuousOn_const.mul hlog_cont).add
        (continuousOn_const.mul (h1_cont.pow 2))).add continuousOn_const
    have hW_cont : ContinuousOn W (Set.Icc 0 t) := hH_cont.sqrt
    have hexp_cont : ContinuousOn (fun s : ℝ => Real.exp (-(1 / 5) * s)) (Set.Icc 0 t) :=
      Continuous.continuousOn (by fun_prop)
    have hnum_cont : ContinuousOn
        (fun s => (ξ s 0 / ((ξ s 0) ^ 2 + 1)) * Real.exp (-(1 / 5) * s) -
          2 * ξ s 1 * Real.exp (-(1 / 5) * s)) (Set.Icc 0 t) :=
      ((h0_cont.div hsq0_cont (fun s _ => by positivity)).mul hexp_cont).sub
        ((continuousOn_const.mul h1_cont).mul hexp_cont)
    exact hnum_cont.div (continuousOn_const.mul hW_cont)
      (fun s _ => by linarith [hW_ge_one s])
  have hW'_int : IntervalIntegrable W' MeasureTheory.volume 0 t :=
    hW'_cont.intervalIntegrable_of_Icc ht
  let C_g := (1 / 4 + Real.sqrt 2 : ℝ)
  let g : ℝ → ℝ := fun s => C_g * Real.exp (-(1 / 5) * s)
  have hg_int : IntervalIntegrable g MeasureTheory.volume 0 t :=
    (Continuous.intervalIntegrable (by fun_prop) 0 t)
  have hle_pt : ∀ s ∈ Set.Icc (0 : ℝ) t, W' s ≤ g s := by
    intro s _
    have hW1 : 1 ≤ W s := hW_ge_one s
    have hW_pos : 0 < W s := lt_of_lt_of_le zero_lt_one hW1
    have hterm1 : ξ s 0 / ((ξ s 0) ^ 2 + 1) ≤ 1 / 2 :=
      (le_abs_self _).trans (abs_div_sq_add_one_le_half (ξ s 0))
    have hvel_sq : (ξ s 1) ^ 2 ≤ 2 * (W s) ^ 2 := by
      have hlog_nn : 0 ≤ (1 / 2 : ℝ) * Real.log ((ξ s 0) ^ 2 + 1) :=
        mul_nonneg (by positivity) (Real.log_nonneg (by nlinarith [sq_nonneg (ξ s 0)]))
      have hWsq : (W s) ^ 2 = example1Hamiltonian (ξ s) + 1 :=
        Real.sq_sqrt (by linarith [example1Hamiltonian_nonneg (ξ s)])
      rw [hWsq, example1Hamiltonian_def]
      linarith
    have hvel_abs : |ξ s 1| ≤ Real.sqrt 2 * W s := by
      have h1 := Real.sqrt_le_sqrt hvel_sq
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by positivity),
        Real.sqrt_sq hW_pos.le] at h1
      exact h1
    have hneg_vel : -ξ s 1 ≤ Real.sqrt 2 * W s := (neg_le_abs (ξ s 1)).trans hvel_abs
    have hnum_le :
        (ξ s 0 / ((ξ s 0) ^ 2 + 1)) * Real.exp (-(1 / 5) * s) -
          2 * ξ s 1 * Real.exp (-(1 / 5) * s) ≤
        (2 * W s) * (C_g * Real.exp (-(1 / 5) * s)) := by
      have h1 : ξ s 0 / ((ξ s 0) ^ 2 + 1) - 2 * ξ s 1 ≤ 2 * W s * C_g := by
        dsimp [C_g]
        linarith
      have hexp_nn : 0 ≤ Real.exp (-(1 / 5) * s) := Real.exp_nonneg _
      have h2 := mul_le_mul_of_nonneg_right h1 hexp_nn
      linarith
    exact (div_le_iff₀ (by positivity : 0 < 2 * W s)).mpr (by linarith)
  have hint_W : ∫ s in (0 : ℝ)..t, W' s = W t - W 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hW_deriv hW'_int
  have hG_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun τ => -5 * C_g * Real.exp (-(1 / 5) * τ)) (g s) s := by
    intro s _
    have hlin : HasDerivAt (fun τ => -(1 / 5 : ℝ) * τ) (-(1 / 5)) s := by
      simpa using (hasDerivAt_id s).const_mul (-(1 / 5 : ℝ))
    convert (hlin.exp).const_mul (-5 * C_g) using 1
    dsimp [g]
    ring
  have hint_g : ∫ s in (0 : ℝ)..t, g s =
      (-5 * C_g * Real.exp (-(1 / 5) * t)) - (-5 * C_g * Real.exp (-(1 / 5) * 0)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hg_int
  have hmono := intervalIntegral.integral_mono_on ht hW'_int hg_int hle_pt
  have hW_bound : W t ≤ W 0 + 5 * C_g := by
    have hexp0 : (-5 * C_g * Real.exp (-(1 / 5) * 0)) = -5 * C_g := by simp
    have hC_nn : 0 ≤ C_g := by positivity
    have hexpt_nn : 0 ≤ 5 * C_g * Real.exp (-(1 / 5) * t) := by positivity
    linarith
  have hWsq_bound : (W t) ^ 2 ≤ (W 0 + 5 * C_g) ^ 2 := by
    have hW_nn : 0 ≤ W t := Real.sqrt_nonneg _
    nlinarith
  have hWt_sq : (W t) ^ 2 = example1Hamiltonian (ξ t) + 1 :=
    Real.sq_sqrt (by linarith [example1Hamiltonian_nonneg (ξ t)])
  have hH_le : example1Hamiltonian (ξ t) ≤ (W 0 + 5 * C_g) ^ 2 - 1 := by linarith
  have hlog_nn : 0 ≤ (1 / 2 : ℝ) * Real.log ((ξ t 0) ^ 2 + 1) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by nlinarith [sq_nonneg (ξ t 0)]))
  have hvel_bound : |ξ t 1| ≤ Real.sqrt (2 * ((W 0 + 5 * C_g) ^ 2 - 1)) := by
    have hsq1 : (ξ t 1) ^ 2 ≤ 2 * ((W 0 + 5 * C_g) ^ 2 - 1) := by
      rw [example1Hamiltonian_def] at hH_le
      linarith
    have h1 := Real.sqrt_le_sqrt hsq1
    rwa [Real.sqrt_sq_eq_abs] at h1
  have hpos_bound : |ξ t 0| ≤ Real.sqrt (Real.exp (2 * ((W 0 + 5 * C_g) ^ 2 - 1)) - 1) := by
    have hlog_le : Real.log ((ξ t 0) ^ 2 + 1) ≤ 2 * ((W 0 + 5 * C_g) ^ 2 - 1) := by
      have hsq1_nn : 0 ≤ (1 / 2 : ℝ) * (ξ t 1) ^ 2 := by positivity
      rw [example1Hamiltonian_def] at hH_le
      linarith
    have hexp_le : (ξ t 0) ^ 2 ≤ Real.exp (2 * ((W 0 + 5 * C_g) ^ 2 - 1)) - 1 := by
      have h1 : (ξ t 0) ^ 2 + 1 ≤ Real.exp (2 * ((W 0 + 5 * C_g) ^ 2 - 1)) := by
        calc
          (ξ t 0) ^ 2 + 1 = Real.exp (Real.log ((ξ t 0) ^ 2 + 1)) :=
            (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp (2 * ((W 0 + 5 * C_g) ^ 2 - 1)) := Real.exp_le_exp.mpr hlog_le
      linarith
    have h1 := Real.sqrt_le_sqrt hexp_le
    rwa [Real.sqrt_sq_eq_abs] at h1
  have hnorm_bound : ‖ξ t‖ ≤
      Real.sqrt (Real.exp (2 * ((W 0 + 5 * C_g) ^ 2 - 1)) - 1) +
        Real.sqrt (2 * ((W 0 + 5 * C_g) ^ 2 - 1)) :=
    (norm_stateVec2_le (ξ t)).trans (add_le_add hpos_bound hvel_bound)
  exact ⟨hH_le, hvel_bound, hpos_bound, hnorm_bound⟩

/-- Explicit corollary refuting the unboundedness claim at `ξ(0) = (-1, 1)ᵀ`
(`arxiv_v6.tex` line 929 & `figfuruta/fig_1.pdf`). -/
theorem example1_perturbed_at_neg1_1_bounded {ξ : ℝ → StateVec 2}
    (h0 : ξ 0 = statePt2 (-1) 1)
    (hξ : ∀ t ≥ 0, HasDerivAt ξ (example1PerturbedField t (ξ t)) t) :
    ∃ B : ℝ, ∀ t ≥ 0, ‖ξ t‖ ≤ B := by
  let W₀ := Real.sqrt ((1 / 2) * Real.log 2 + 1 / 2 + 1)
  let B_W := W₀ + 5 * (1 / 4 + Real.sqrt 2)
  let H_max := B_W ^ 2 - 1
  refine ⟨Real.sqrt (Real.exp (2 * H_max) - 1) + Real.sqrt (2 * H_max), fun t ht => ?_⟩
  have h_unif := example1_perturbed_uniform_bounded hξ t ht
  have h_ic : example1Hamiltonian (ξ 0) = (1 / 2) * Real.log 2 + 1 / 2 := by
    rw [h0, example1Hamiltonian_def, statePt2_apply_0, statePt2_apply_1]
    norm_num
  simpa [W₀, B_W, H_max, h_ic] using h_unif.2.2.2

private noncomputable def clampedExp (t : ℝ) : ℝ :=
  Real.exp (-(1 / 5) * max t 0)

private lemma clampedExp_sub_le_of_le {s t : ℝ} (hst : s ≤ t) :
    clampedExp s - clampedExp t ≤ t - s := by
  let u := -(1 / 5 : ℝ) * max s 0
  let v := -(1 / 5 : ℝ) * max t 0
  have hmax_le : max s 0 ≤ max t 0 := max_le_max_right 0 hst
  have hmax_diff : max t 0 - max s 0 ≤ t - s := by
    rcases le_total t 0 with ht | ht
    · simp only [max_eq_right (hst.trans ht), max_eq_right ht]; linarith
    · rw [max_eq_left ht]; linarith [le_max_left s 0]
  have hu_le : u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by norm_num) (le_max_right s 0)
  have hvu : v ≤ u := by dsimp [u, v]; linarith
  have hexp_u : Real.exp u ≤ 1 := by simpa using Real.exp_le_exp.mpr hu_le
  have hexp_d : Real.exp (v - u) ≤ 1 := by
    simpa using Real.exp_le_exp.mpr (sub_nonpos.mpr hvu)
  have hfac : Real.exp u - Real.exp v = Real.exp u * (1 - Real.exp (v - u)) := by
    have hadd : Real.exp u * Real.exp (v - u) = Real.exp v := by
      rw [← Real.exp_add, add_sub_cancel]
    linarith
  have hmul := mul_le_mul_of_nonneg_right hexp_u (by linarith : 0 ≤ 1 - Real.exp (v - u))
  have h1 := Real.add_one_le_exp (v - u)
  have huv : u - v = (1 / 5 : ℝ) * (max t 0 - max s 0) := by dsimp [u, v]; ring
  change Real.exp u - Real.exp v ≤ t - s
  linarith

private lemma abs_clampedExp_sub_le (s t : ℝ) : |clampedExp s - clampedExp t| ≤ |s - t| := by
  rcases le_total s t with hst | hts
  · have hge : clampedExp t ≤ clampedExp s :=
      Real.exp_le_exp.mpr (by linarith [max_le_max_right 0 hst])
    rw [abs_of_nonneg (sub_nonneg.mpr hge), abs_of_nonpos (sub_nonpos.mpr hst)]
    linarith [clampedExp_sub_le_of_le hst]
  · have hge : clampedExp s ≤ clampedExp t :=
      Real.exp_le_exp.mpr (by linarith [max_le_max_right 0 hts])
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hge), abs_of_nonneg (sub_nonneg.mpr hts)]
    exact clampedExp_sub_le_of_le hts

private lemma abs_div_sq_add_one_sub_le (x y : ℝ) :
    |x / (x ^ 2 + 1) - y / (y ^ 2 + 1)| ≤ |x - y| := by
  have dx : 0 < x ^ 2 + 1 := by positivity
  have dy : 0 < y ^ 2 + 1 := by positivity
  have h_eq : x / (x ^ 2 + 1) - y / (y ^ 2 + 1) =
      (x - y) * ((1 - x * y) / ((x ^ 2 + 1) * (y ^ 2 + 1))) := by
    field_simp
    ring
  have hnum : |1 - x * y| ≤ (x ^ 2 + 1) * (y ^ 2 + 1) := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x + y), sq_nonneg (x - y), sq_nonneg (x * y)]
  have hfrac : |(1 - x * y) / ((x ^ 2 + 1) * (y ^ 2 + 1))| ≤ 1 := by
    rw [abs_div, abs_of_pos (mul_pos dx dy), div_le_one (mul_pos dx dy)]
    exact hnum
  rw [h_eq, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) hfrac

private lemma abs_coord_le_norm_stateVec2 (ξ : StateVec 2) (i : Fin 2) : |ξ i| ≤ ‖ξ‖ := by
  have hsq : (ξ i) ^ 2 ≤ ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    fin_cases i
    · simp only [Fin.isValue, Fin.zero_eta, Real.norm_eq_abs, sq_abs, le_add_iff_nonneg_right]
      exact sq_nonneg (ξ 1)
    · simp only [Fin.isValue, Fin.mk_one, Real.norm_eq_abs, sq_abs, le_add_iff_nonneg_left]
      exact sq_nonneg (ξ 0)
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] at h1

private lemma exists_clamped_perturbed_sol (f : ℝ → StateVec 2 → StateVec 2)
    (φ : ℝ → ℝ) (L c₀ c₁ : ℝ) (K : NNReal)
    (hf : ∀ t ξ, f (max t 0) ξ =
      statePt2 (ξ 1 + c₀ * clampedExp t) (φ (ξ 0) + c₁ * clampedExp t))
    (hL : 0 ≤ L) (hφ : ∀ x y : ℝ, |φ x - φ y| ≤ L * |x - y|)
    (hK : 1 + |c₀| + L + |c₁| ≤ (K : ℝ)) (ξ₀ : StateVec 2) :
    ∃ ξ : ℝ → StateVec 2, ξ 0 = ξ₀ ∧ ∀ t ≥ 0, HasDerivAt ξ (f t (ξ t)) t := by
  let v : ℝ → StateVec 2 → StateVec 2 := fun t ξ ↦ f (max t 0) ξ
  have hv : LipschitzWith K (TauCeti.timeDependentSuspension v) := by
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    rw [TauCeti.timeDependentSuspension_apply, TauCeti.timeDependentSuspension_apply,
      Prod.dist_eq, dist_self, dist_eq_norm, max_eq_right (norm_nonneg _)]
    have hD : 0 ≤ dist p q := dist_nonneg
    have ht : |clampedExp p.1 - clampedExp q.1| ≤ dist p q :=
      (abs_clampedExp_sub_le p.1 q.1).trans
        (by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _)
    have hcoord (i : Fin 2) : |p.2 i - q.2 i| ≤ dist p q := by
      have h1 := abs_coord_le_norm_stateVec2 (p.2 - q.2) i
      rw [Prod.dist_eq, dist_eq_norm p.2 q.2]
      exact h1.trans (le_max_right _ _)
    have hc0 : |v p.1 p.2 0 - v q.1 q.2 0| ≤ (1 + |c₀|) * dist p q := by
      have heq : v p.1 p.2 0 - v q.1 q.2 0 =
          (p.2 1 - q.2 1) + c₀ * (clampedExp p.1 - clampedExp q.1) := by
        simp only [v, hf, statePt2_apply_0]; ring
      have htri := abs_add_le (p.2 1 - q.2 1) (c₀ * (clampedExp p.1 - clampedExp q.1))
      rw [abs_mul] at htri; rw [heq]
      nlinarith [hcoord 1, abs_nonneg c₀]
    have hc1 : |v p.1 p.2 1 - v q.1 q.2 1| ≤ (L + |c₁|) * dist p q := by
      have heq : v p.1 p.2 1 - v q.1 q.2 1 =
          (φ (p.2 0) - φ (q.2 0)) + c₁ * (clampedExp p.1 - clampedExp q.1) := by
        simp only [v, hf, statePt2_apply_1]; ring
      have htri := abs_add_le (φ (p.2 0) - φ (q.2 0)) (c₁ * (clampedExp p.1 - clampedExp q.1))
      rw [abs_mul] at htri; rw [heq]
      nlinarith [hφ (p.2 0) (q.2 0), hcoord 0, abs_nonneg c₁]
    calc ‖v p.1 p.2 - v q.1 q.2‖
        ≤ |v p.1 p.2 0 - v q.1 q.2 0| + |v p.1 p.2 1 - v q.1 q.2 1| :=
          norm_stateVec2_le (v p.1 p.2 - v q.1 q.2)
      _ ≤ (1 + |c₀|) * dist p q + (L + |c₁|) * dist p q := add_le_add hc0 hc1
      _ = (1 + |c₀| + L + |c₁|) * dist p q := by ring
      _ ≤ (K : ℝ) * dist p q := mul_le_mul_of_nonneg_right hK hD
  refine ⟨fun t ↦ TauCeti.timeDependentFlow v hv 0 t ξ₀,
    TauCeti.timeDependentFlow_self v hv 0 ξ₀, fun t ht_nn ↦ ?_⟩
  simpa [v, max_eq_left ht_nn] using TauCeti.hasDerivAt_timeDependentFlow v hv 0 t ξ₀

/-- Global `[0, ∞)` solution existence for the perturbed Example 1 port-Hamiltonian system
`\eqref{pH:example}` from any initial state `ξ₀ ∈ ℝ²`. -/
theorem exists_example1_perturbed_global_sol (ξ₀ : StateVec 2) :
    ∃ ξ : ℝ → StateVec 2,
      ξ 0 = ξ₀ ∧ ∀ t ≥ 0, HasDerivAt ξ (example1PerturbedField t (ξ t)) t :=
  exists_clamped_perturbed_sol example1PerturbedField (fun x ↦ -(x / (x ^ 2 + 1))) 1 1 (-2) 5
    (fun t ξ ↦ by ext i; fin_cases i <;> simp [clampedExp]; ring) (by norm_num)
    (fun x y ↦ by
      rw [show -(x / (x ^ 2 + 1)) - -(y / (y ^ 2 + 1)) = -(x / (x ^ 2 + 1) - y / (y ^ 2 + 1)) by
        ring, abs_neg, one_mul]
      exact abs_div_sq_add_one_sub_le x y)
    (by norm_num) ξ₀

/-- **Example 1 boundedness refutation** (unconditional, `arxiv_v6.tex` line 929 &
`figfuruta/fig_1.pdf`): there exists a global `[0, ∞)` solution of the perturbed Example 1 system
`\eqref{pH:example}` starting from `ξ(0) = (-1, 1)ᵀ`, and its Euclidean norm is uniformly bounded
on `[0, ∞)`. -/
theorem exists_example1_perturbed_at_neg1_1_global_bounded :
    ∃ ξ : ℝ → StateVec 2,
      ξ 0 = statePt2 (-1) 1 ∧
      (∀ t ≥ 0, HasDerivAt ξ (example1PerturbedField t (ξ t)) t) ∧
      ∃ B : ℝ, ∀ t ≥ 0, ‖ξ t‖ ≤ B := by
  obtain ⟨ξ, h0, hξ⟩ := exists_example1_perturbed_global_sol (statePt2 (-1) 1)
  exact ⟨ξ, h0, hξ, example1_perturbed_at_neg1_1_bounded h0 hξ⟩

/-- Explicit negation of the Section 4 Example 1 discrepancy unboundedness claim (`arxiv_v6.tex`
line 929 & `figfuruta/fig_1.pdf`): no `[0, ∞)` solution of `\eqref{pH:example}` starting from
`(-1, 1)ᵀ` is unbounded or diverges to `+∞`. -/
theorem example1_perturbed_no_unbounded_solution :
    ¬ ∃ ξ : ℝ → StateVec 2,
      ξ 0 = statePt2 (-1) 1 ∧
      (∀ t ≥ 0, HasDerivAt ξ (example1PerturbedField t (ξ t)) t) ∧
      (¬ (∃ B : ℝ, ∀ t ≥ 0, ‖ξ t‖ ≤ B) ∨ Tendsto (fun t ↦ ‖ξ t‖) atTop atTop) := by
  rintro ⟨ξ, h0, hξ, hunb | htend⟩
  · exact hunb (example1_perturbed_at_neg1_1_bounded h0 hξ)
  · obtain ⟨B, hB⟩ := example1_perturbed_at_neg1_1_bounded h0 hξ
    obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp htend (B + 1))
    linarith [hB (max N 0) (le_max_right _ _), hN (max N 0) (le_max_left _ _)]

end Example1UniformBoundedness

section BoundedPotentialContrast

private lemma boundedPotHamiltonian_gt_neg_one {ξ : StateVec 2} (hξ : ξ ≠ 0) :
    -1 < boundedPotHamiltonian ξ := by
  have hden_ge : 1 ≤ (ξ 0) ^ 2 + 1 := by nlinarith [sq_nonneg (ξ 0)]
  have hfrac_le : 1 / ((ξ 0) ^ 2 + 1) ≤ 1 := div_le_one_of_le₀ hden_ge (by positivity)
  have hsq_nn : 0 ≤ (1 / 2 : ℝ) * (ξ 1) ^ 2 := by positivity
  have hge : -1 ≤ boundedPotHamiltonian ξ := by
    rw [boundedPotHamiltonian_def]
    linarith
  refine lt_of_le_of_ne hge (fun heq => hξ ?_)
  rw [boundedPotHamiltonian_def] at heq
  have hfrac_eq : 1 / ((ξ 0) ^ 2 + 1) = 1 := by linarith
  have hsq1_eq : (ξ 1) ^ 2 = 0 := by linarith
  have hden_eq : (ξ 0) ^ 2 + 1 = 1 := by
    have h1 := (div_eq_one_iff_eq (by positivity : (ξ 0) ^ 2 + 1 ≠ 0)).mp hfrac_eq
    exact h1.symm
  have hξ0 : ξ 0 = 0 := by nlinarith [sq_nonneg (ξ 0)]
  have hξ1 : ξ 1 = 0 := sq_eq_zero_iff.mp hsq1_eq
  ext i
  fin_cases i <;> simp [hξ0, hξ1]

/-- Periodic orbits for the conservative bounded-potential system at any negative energy level
`ℋ_bdd(ξ₀) < 0` with `ξ₀ ≠ 0`. -/
theorem boundedPot_conservative_periodic_orbits {ξ₀ : StateVec 2}
    (hξ₀ : ξ₀ ≠ 0) (hc_neg : boundedPotHamiltonian ξ₀ < 0) :
    ∃ (X : ℝ → StateVec 2) (T : ℝ),
      X 0 = ξ₀ ∧ IsNonTrivialPeriodicOrbit boundedPotConservativeField X T := by
  let c := boundedPotHamiltonian ξ₀
  have hc_gt : -1 < c := boundedPotHamiltonian_gt_neg_one hξ₀
  let M : ℝ := Real.sqrt (-1 / (c / 2)) + 1
  have hM_val_pos : 0 < -1 / (c / 2) := div_pos_of_neg_of_neg (by norm_num) (by linarith)
  have hM_pos : 0 < M := by positivity
  let m : ℝ → ℝ := fun _ => 1
  let U : ℝ → ℝ := fun x => -(1 / (x ^ 2 + 1))
  let rho : ℝ → ℝ := fun x => -(2 * x / (x ^ 2 + 1) ^ 2)
  let beta : ℝ → ℝ := fun _ => 0
  have hU_deriv : ∀ x ∈ (Set.univ : Set ℝ), HasDerivAt U (-rho x * m x) x := by
    intro x _
    have hsq : HasDerivAt (fun y : ℝ => y ^ 2 + 1) (2 * x) x := by
      simpa [pow_one] using ((hasDerivAt_id x).pow 2).add_const 1
    have hinv := (hsq.inv (by positivity : x ^ 2 + 1 ≠ 0)).fun_neg
    convert hinv using 1
    · ext y; simp [U, one_div]
    · dsimp [rho, m]; ring
  have hρ_c1 : ContDiffOn ℝ 1 rho Set.univ := by
    have hnum : ContDiff ℝ 1 (fun x : ℝ => 2 * x) := contDiff_const.mul contDiff_id
    have hden : ContDiff ℝ 1 (fun x : ℝ => (x ^ 2 + 1) ^ 2) :=
      ((contDiff_id.pow 2).add contDiff_const).pow 2
    exact (hnum.div hden (fun x => by positivity)).neg.contDiffOn
  have hM_sq_gt : -1 / (c / 2) < M ^ 2 := by
    have h1 : Real.sqrt (-1 / (c / 2)) < M := by dsimp [M]; linarith
    have h2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (-1 / (c / 2))]) h1
    rwa [Real.sq_sqrt hM_val_pos.le] at h2
  have hξ₀_Icc : ξ₀ 0 ∈ Set.Icc (-M) M := by
    have hpot_le : -(1 / ((ξ₀ 0) ^ 2 + 1)) ≤ c := by
      have hsq1 : 0 ≤ (1 / 2 : ℝ) * (ξ₀ 1) ^ 2 := by positivity
      dsimp [c]
      rw [boundedPotHamiltonian_def]
      linarith
    have hpos_c : 0 < -c := by linarith
    have h1 : -c ≤ 1 / ((ξ₀ 0) ^ 2 + 1) := by linarith
    have hden_le : (ξ₀ 0) ^ 2 + 1 ≤ -1 / c := by
      rw [le_div_iff₀ (by positivity : 0 < (ξ₀ 0) ^ 2 + 1)] at h1
      have h_eq : -1 / c = 1 / (-c) := by ring
      rw [h_eq, le_div_iff₀ hpos_c]
      linarith
    have hlt_Msq : (ξ₀ 0) ^ 2 < M ^ 2 := by
      have hcmp : -1 / c < -1 / (c / 2) := by
        have h1' : -1 / c = 1 / (-c) := by ring
        have h2' : -1 / (c / 2) = 2 / (-c) := by ring
        rw [h1', h2']
        exact div_lt_div_of_pos_right (by norm_num) hpos_c
      linarith
    have habs : |ξ₀ 0| ≤ M := by
      have h1 := Real.sqrt_le_sqrt hlt_Msq.le
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hM_pos.le] at h1
    exact abs_le.mp habs
  have hc_mem : targetHamiltonianVal m U (ξ₀ 0) (ξ₀ 1) ∈
      Set.Ioo (U 0) (min (U (-M)) (U M)) := by
    have hval : targetHamiltonianVal m U (ξ₀ 0) (ξ₀ 1) = c := by
      rw [targetHamiltonianVal_def]
      dsimp [c, m, U]
      rw [boundedPotHamiltonian_def]
      ring
    have hU0 : U 0 = -1 := by simp [U]
    have hUM_eq : U (-M) = U M := by simp [U]
    have hUM_gt : c < U M := by
      have hden_gt : -1 / (c / 2) < M ^ 2 + 1 := by linarith
      have hrecip : 1 / (M ^ 2 + 1) < -c / 2 := by
        rw [div_lt_iff₀ (by positivity : 0 < M ^ 2 + 1)]
        have hmul := mul_lt_mul_of_pos_right hden_gt (by linarith : 0 < -c / 2)
        have hcancel : (-1 / (c / 2)) * (-c / 2) = 1 := by
          have hc_ne : c ≠ 0 := hc_neg.ne
          field_simp [hc_ne]
        linarith
      dsimp [U]
      linarith
    rw [hval, hU0, hUM_eq, min_self]
    exact ⟨hc_gt, hUM_gt⟩
  obtain ⟨X, T, hX0, hper, _, _, _, _⟩ :=
    conservative_1dof_periodic_orbit_through (beta := beta)
      isOpen_univ (Set.subset_univ _) (by linarith) hM_pos
      (fun _ _ => zero_lt_one) (fun x _ => by simpa [beta, m] using hasDerivAt_const x (1 : ℝ))
      hU_deriv hρ_c1 contDiffOn_const
    (fun x hx => by
      have hx0 : x < 0 := hx.2
      dsimp [rho, m]
      have hden : 0 < (x ^ 2 + 1) ^ 2 := by positivity
      linarith [show 2 * x / (x ^ 2 + 1) ^ 2 < 0 from div_neg_of_neg_of_pos (by linarith) hden])
    (fun x hx => by
      have hx0 : 0 < x := hx.1
      dsimp [rho, m]
      have hden : 0 < (x ^ 2 + 1) ^ 2 := by positivity
      linarith [show 0 < 2 * x / (x ^ 2 + 1) ^ 2 from div_pos (by linarith) hden])
    hξ₀_Icc hc_mem
  have hvf : conservativeTargetVF rho beta = boundedPotConservativeField := by
    ext ξ i
    fin_cases i <;> simp [rho, beta]
  exact ⟨X, T, hX0, hvf ▸ hper⟩

private lemma hasDerivAt_boundedPotHamiltonian {ξ : ℝ → StateVec 2} {v₀ v₁ t : ℝ}
    (h0 : HasDerivAt (fun s => ξ s 0) v₀ t)
    (h1 : HasDerivAt (fun s => ξ s 1) v₁ t) :
    HasDerivAt (fun s => boundedPotHamiltonian (ξ s))
      ((2 * ξ t 0 / ((ξ t 0) ^ 2 + 1) ^ 2) * v₀ + ξ t 1 * v₁) t := by
  have hsq0 : HasDerivAt (fun s => (ξ s 0) ^ 2 + 1) (2 * ξ t 0 * v₀) t := by
    have h := (h0.fun_mul h0).add_const 1
    convert h using 1
    · ext s; ring
    · ring
  have hinv := (hsq0.inv (by positivity : (ξ t 0) ^ 2 + 1 ≠ 0)).fun_neg
  have hsq1 : HasDerivAt (fun s => (ξ s 1) ^ 2) (2 * ξ t 1 * v₁) t := by
    have h := h1.fun_mul h1
    convert h using 1
    · ext s; ring
    · ring
  have hsum := hinv.fun_add (hsq1.const_mul (1 / 2))
  convert hsum using 1
  · ext s; simp [boundedPotHamiltonian_def, one_div]
  · ring

private lemma abs_two_mul_div_sq_add_one_sq_le_one (x : ℝ) :
    |2 * x / (x ^ 2 + 1) ^ 2| ≤ 1 := by
  have hpos : 0 < (x ^ 2 + 1) ^ 2 := by positivity
  rw [abs_div, abs_of_pos hpos, div_le_one hpos, abs_mul, abs_of_pos (by norm_num)]
  nlinarith [sq_nonneg (|x| - 1), sq_nonneg (x ^ 2), sq_abs x]

/-- Perturbed bounded-potential contrast: starting from `(0, 1)ᵀ` under perturbation
`[0, 3 exp(-t/5)]ᵀ`, velocity satisfies `1 < ξ₂(t)` for all `t ≥ 1` and `‖ξ(t)‖ → +∞`. -/
theorem bounded_potential_perturbed_escape {ξ : ℝ → StateVec 2}
    (h0 : ξ 0 = statePt2 0 1)
    (hξ : ∀ t ≥ 0, HasDerivAt ξ (boundedPotPerturbedField t (ξ t)) t) :
    (∀ t : ℝ, 1 ≤ t → 1 < ξ t 1) ∧ Tendsto (fun t => ‖ξ t‖) atTop atTop := by
  have h1_deriv : ∀ s ≥ 0, HasDerivAt (fun r => ξ r 1)
      (-(2 * ξ s 0 / ((ξ s 0) ^ 2 + 1) ^ 2) + 3 * Real.exp (-(1 / 5) * s)) s := by
    intro s hs
    simpa [boundedPotPerturbedField_apply_1] using hasDerivAt_stateVec_iff.mp (hξ s hs) 1
  have h0_deriv : ∀ s ≥ 0, HasDerivAt (fun r => ξ r 0) (ξ s 1) s := by
    intro s hs
    simpa [boundedPotPerturbedField_apply_0] using hasDerivAt_stateVec_iff.mp (hξ s hs) 0
  have h_xi1_at_1 : 12 / 5 ≤ ξ 1 1 := by
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun s => ξ s 1)
      (fun s => -(2 * ξ s 0 / ((ξ s 0) ^ 2 + 1) ^ 2) + 3 * Real.exp (-(1 / 5) * s))
      zero_lt_one
      (fun s hs => (h1_deriv s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => h1_deriv s hs.1.le)
    have hexp_ge : 4 / 5 ≤ Real.exp (-(1 / 5) * c) := by
      have h1 : (4 / 5 : ℝ) ≤ Real.exp (-(1 / 5)) := by
        linarith [Real.add_one_le_exp (-(1 / 5 : ℝ))]
      have h2 : Real.exp (-(1 / 5)) ≤ Real.exp (-(1 / 5) * c) :=
        Real.exp_le_exp.mpr (by nlinarith [hc_mem.2])
      exact h1.trans h2
    have hpot_ge : -1 ≤ -(2 * ξ c 0 / ((ξ c 0) ^ 2 + 1) ^ 2) := by
      have h := abs_le.mp (abs_two_mul_div_sq_add_one_sq_le_one (ξ c 0))
      linarith
    have h0_val : ξ 0 1 = 1 := by simp [h0]
    rw [sub_zero, div_one, h0_val] at hc_eq
    linarith
  have hH_at_1 : 47 / 25 ≤ boundedPotHamiltonian (ξ 1) := by
    have hden_ge : 1 ≤ (ξ 1 0) ^ 2 + 1 := by nlinarith [sq_nonneg (ξ 1 0)]
    have hfrac_le : 1 / ((ξ 1 0) ^ 2 + 1) ≤ 1 := div_le_one_of_le₀ hden_ge (by positivity)
    rw [boundedPotHamiltonian_def]
    nlinarith
  have hvel_gt : ∀ t : ℝ, 1 ≤ t → 1 < ξ t 1 := by
    intro t ht
    by_contra hle
    push Not at hle
    let S : Set ℝ := {s : ℝ | 1 ≤ s ∧ ξ s 1 ≤ 1}
    have hS_ne : S.Nonempty := ⟨t, ht, hle⟩
    have hS_bdd : BddBelow S := ⟨1, fun _ hs => hs.1⟩
    let T := sInf S
    have hT_ge_one : 1 ≤ T := le_csInf hS_ne (fun _ hs => hs.1)
    have hT_nonneg : 0 ≤ T := by linarith
    have hT_cont : ContinuousAt (fun s => ξ s 1) T := (h1_deriv T hT_nonneg).continuousAt
    have hT_le : ξ T 1 ≤ 1 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨η, hη_pos, hη⟩ :=
        Metric.continuousAt_iff.mp hT_cont ((ξ T 1 - 1) / 2) (by linarith)
      obtain ⟨s, hs_mem, hs_lt⟩ := exists_lt_of_csInf_lt hS_ne (by linarith : T < T + η)
      have hdist : dist s T < η := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hS_bdd hs_mem))]
        linarith
      have h1 := hη hdist
      rw [Real.dist_eq, abs_lt] at h1
      linarith [hs_mem.2]
    have hT_gt_one : 1 < T := lt_of_le_of_ne hT_ge_one (fun h_eq => by
      have : ξ 1 1 ≤ 1 := h_eq ▸ hT_le
      linarith)
    have hIco_gt : ∀ s ∈ Set.Ico 1 T, 1 < ξ s 1 := fun s hs => by
      by_contra hs_le
      push Not at hs_le
      exact not_lt_of_ge (csInf_le hS_bdd ⟨hs.1, hs_le⟩) hs.2
    have hT_ge : 1 ≤ ξ T 1 := by
      by_contra hlt
      push Not at hlt
      obtain ⟨η, hη_pos, hη⟩ :=
        Metric.continuousAt_iff.mp hT_cont ((1 - ξ T 1) / 2) (by linarith)
      let s := max 1 (T - η / 2)
      have hs_mem : s ∈ Set.Ico 1 T := ⟨le_max_left _ _, max_lt hT_gt_one (by linarith)⟩
      have hdist : dist s T < η := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_mem.2)]
        have : T - η / 2 ≤ s := le_max_right _ _
        linarith
      have h1 := hη hdist
      rw [Real.dist_eq, abs_lt] at h1
      linarith [hIco_gt s hs_mem]
    have hT_eq : ξ T 1 = 1 := le_antisymm hT_le hT_ge
    have hH_deriv : ∀ s ≥ 0, HasDerivAt (fun r => boundedPotHamiltonian (ξ r))
        (3 * ξ s 1 * Real.exp (-(1 / 5) * s)) s := by
      intro s hs
      convert hasDerivAt_boundedPotHamiltonian (h0_deriv s hs) (h1_deriv s hs) using 1
      ring
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope
      (fun s => boundedPotHamiltonian (ξ s))
      (fun s => 3 * ξ s 1 * Real.exp (-(1 / 5) * s)) hT_gt_one
      (fun s hs => (hH_deriv s (by linarith [hs.1])).continuousAt.continuousWithinAt)
      (fun s hs => hH_deriv s (by linarith [hs.1]))
    have hc_gt : 1 < ξ c 1 := hIco_gt c ⟨hc_mem.1.le, hc_mem.2⟩
    have hderiv_pos : 0 < 3 * ξ c 1 * Real.exp (-(1 / 5) * c) :=
      mul_pos (by linarith) (Real.exp_pos _)
    have hH1_lt_HT : boundedPotHamiltonian (ξ 1) < boundedPotHamiltonian (ξ T) := by
      have hdiv_pos : 0 < (boundedPotHamiltonian (ξ T) - boundedPotHamiltonian (ξ 1)) /
          (T - 1) := by linarith
      have := mul_pos hdiv_pos (sub_pos.mpr hT_gt_one)
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hT_gt_one.ne')] at this
      linarith
    have hHT_lt : boundedPotHamiltonian (ξ T) < 1 / 2 := by
      rw [boundedPotHamiltonian_def, hT_eq]
      have hfrac_pos : 0 < 1 / ((ξ T 0) ^ 2 + 1) := by positivity
      linarith
    linarith
  refine ⟨hvel_gt, ?_⟩
  have hnorm_ge : ∀ t ≥ 1, t + (ξ 1 0 - 1) ≤ ‖ξ t‖ := by
    intro t ht
    have hx0_ge : t + (ξ 1 0 - 1) ≤ ξ t 0 := by
      rcases eq_or_lt_of_le ht with rfl | h1_lt_t
      · linarith
      · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun s => ξ s 0)
          (fun s => ξ s 1) h1_lt_t
          (fun s hs => (h0_deriv s (by linarith [hs.1])).continuousAt.continuousWithinAt)
          (fun s hs => h0_deriv s (by linarith [hs.1]))
        have hc_gt : 1 < ξ c 1 := hvel_gt c hc_mem.1.le
        have hdiff_gt : t - 1 < ξ t 0 - ξ 1 0 := by
          have := (lt_div_iff₀ (sub_pos.mpr h1_lt_t)).mp
            (by linarith : 1 < (ξ t 0 - ξ 1 0) / (t - 1))
          linarith
        linarith
    have hcoord_le_norm : ξ t 0 ≤ ‖ξ t‖ :=
      (le_abs_self _).trans (abs_coord_le_norm_stateVec2 (ξ t) 0)
    exact hx0_ge.trans hcoord_le_norm
  have htend_lin : Tendsto (fun t : ℝ => t + (ξ 1 0 - 1)) atTop atTop :=
    tendsto_id.atTop_add (tendsto_const_nhds)
  exact tendsto_atTop_mono' atTop
    (eventually_ge_atTop (1 : ℝ) |>.mono fun t ht => hnorm_ge t ht) htend_lin

private lemma abs_two_mul_div_sq_add_one_sq_sub_le (x y : ℝ) :
    |2 * x / (x ^ 2 + 1) ^ 2 - 2 * y / (y ^ 2 + 1) ^ 2| ≤ 3 * |x - y| := by
  have dx : 0 < x ^ 2 + 1 := by positivity
  have dy : 0 < y ^ 2 + 1 := by positivity
  have hinv : |1 / (x ^ 2 + 1) - 1 / (y ^ 2 + 1)| ≤ |x - y| := by
    have heq : 1 / (x ^ 2 + 1) - 1 / (y ^ 2 + 1) =
        (y - x) * ((x + y) / ((x ^ 2 + 1) * (y ^ 2 + 1))) := by field_simp; ring
    have hnum : |x + y| ≤ (x ^ 2 + 1) * (y ^ 2 + 1) := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (x - 1), sq_nonneg (y - 1), sq_nonneg (x + 1),
        sq_nonneg (y + 1), sq_nonneg (x * y)]
    have hf : |(x + y) / ((x ^ 2 + 1) * (y ^ 2 + 1))| ≤ 1 := by
      rwa [abs_div, abs_of_pos (mul_pos dx dy), div_le_one (mul_pos dx dy)]
    rw [heq, abs_mul, abs_sub_comm]
    exact mul_le_of_le_one_right (abs_nonneg _) hf
  have hsplit : 2 * x / (x ^ 2 + 1) ^ 2 - 2 * y / (y ^ 2 + 1) ^ 2 =
      2 * (x / (x ^ 2 + 1) - y / (y ^ 2 + 1)) * (1 / (x ^ 2 + 1)) +
        2 * (y / (y ^ 2 + 1)) * (1 / (x ^ 2 + 1) - 1 / (y ^ 2 + 1)) := by field_simp; ring
  have hx_le : |1 / (x ^ 2 + 1)| ≤ 1 := by
    rw [abs_of_pos (by positivity)]
    exact div_le_one_of_le₀ (by nlinarith [sq_nonneg x]) dx.le
  have htri := abs_add_le (2 * (x / (x ^ 2 + 1) - y / (y ^ 2 + 1)) * (1 / (x ^ 2 + 1)))
    (2 * (y / (y ^ 2 + 1)) * (1 / (x ^ 2 + 1) - 1 / (y ^ 2 + 1)))
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
  rw [hsplit]
  nlinarith [abs_div_sq_add_one_sub_le x y, abs_div_sq_add_one_le_half y,
    abs_nonneg (x / (x ^ 2 + 1) - y / (y ^ 2 + 1)),
    abs_nonneg (1 / (x ^ 2 + 1) - 1 / (y ^ 2 + 1))]

/-- Unconditional bounded-potential escape contrast: there exists a global `[0, ∞)` solution of
the perturbed bounded-potential system starting from `ξ(0) = (0, 1)ᵀ` whose velocity satisfies
`1 < ξ₂(t)` for all `t ≥ 1` and whose Euclidean norm diverges (`‖ξ(t)‖ → +∞`). -/
theorem exists_bounded_potential_perturbed_global_escape :
    ∃ ξ : ℝ → StateVec 2,
      ξ 0 = statePt2 0 1 ∧
      (∀ t ≥ 0, HasDerivAt ξ (boundedPotPerturbedField t (ξ t)) t) ∧
      (∀ t : ℝ, 1 ≤ t → 1 < ξ t 1) ∧
      Tendsto (fun t => ‖ξ t‖) atTop atTop := by
  obtain ⟨ξ, h0, hξ⟩ :=
    exists_clamped_perturbed_sol boundedPotPerturbedField
      (fun x ↦ -(2 * x / (x ^ 2 + 1) ^ 2)) 3 0 3 7
      (fun t ξ ↦ by ext i; fin_cases i <;> simp [clampedExp]) (by norm_num)
      (fun x y ↦ by
        rw [show -(2 * x / (x ^ 2 + 1) ^ 2) - -(2 * y / (y ^ 2 + 1) ^ 2) =
          -(2 * x / (x ^ 2 + 1) ^ 2 - 2 * y / (y ^ 2 + 1) ^ 2) by ring, abs_neg]
        exact abs_two_mul_div_sq_add_one_sq_sub_le x y)
      (by norm_num) (statePt2 0 1)
  obtain ⟨hvel, htend⟩ := bounded_potential_perturbed_escape h0 hξ
  exact ⟨ξ, h0, hξ, hvel, htend⟩

end BoundedPotentialContrast

end Papers.arxiv_2109_06724
