module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bijan Bagchi, Achal Vinod, "Ermakov-Pinney
   equation for time-varying mass systems", arXiv:2103.10662 (v3),
   https://arxiv.org/abs/2103.10662. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.ODE.Ermakov
public import PaperLib.RingTheory.WeylAlgebra.Presentation
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Foundations, Classical Ermakov–Pinney Equations, and Schwartz-Space Operators

Foundational definitions, canonical quantum-mechanical operators on `𝓢(ℝ, ℂ)`, classical
Ermakov–Pinney results from Section 1, and shared differential-equation predicates for
Bijan Bagchi and Achal Vinod, *Ermakov-Pinney equation for time-varying mass systems*,
`arXiv:2103.10662v3`.

## Main declarations

* `Papers.arxiv_2103_10662.classicalErmakov_iff`,
  `Papers.arxiv_2103_10662.pinney_solution_repaired`,
  `Papers.arxiv_2103_10662.pinney_harmonic_witness`,
  `Papers.arxiv_2103_10662.pinney_linear_wronskian_counterexample`: Section 1 classical
  Ermakov–Pinney equation `(1.1)`, repaired Pinney superposition `(1.2)`
  (`A C - B ^ 2 = λ ^ 2 / W ^ 2`), explicit trigonometric harmonic-oscillator witness, and
  counterexample to the literal `A C - B ^ 2 = λ ^ 2 / W` constraint when `W ≠ 1`.
* `Papers.arxiv_2103_10662.posOp`, `Papers.arxiv_2103_10662.momOp`,
  `Papers.arxiv_2103_10662.commOp`, `Papers.arxiv_2103_10662.anticommOp`,
  `Papers.arxiv_2103_10662.commOp_posOp_momOp`,
  `Papers.arxiv_2103_10662.weylAlgebraSchwartzHom`,
  `Papers.arxiv_2103_10662.l2Inner_posOp_symm`,
  `Papers.arxiv_2103_10662.l2Inner_momOp_symm`,
  `Papers.arxiv_2103_10662.linearIndependent_quadBasisOps`: canonical position and momentum
  operators on `𝓢(ℝ, ℂ)`, canonical commutation relation `[x, p] = i ħ`, Weyl algebra
  representation, `L^2` symmetry, and linear independence of `{1, x, p, x², {x, p}, p²}`.
* `Papers.arxiv_2103_10662.IsTDSESol1D`, `Papers.arxiv_2103_10662.IsInvariantCoeffs`,
  `Papers.arxiv_2103_10662.IsModifiedErmakovSol`,
  `Papers.arxiv_2103_10662.IsFringTenneySol`: pointwise 1D time-dependent Schrödinger PDE
  `(2.1)`, coefficient constraint system `(2.8)`–`(2.12)`, modified dissipative Ermakov–Pinney
  ODE `(3.5)`, and Fring–Tenney equation `(3.7)`.

## Source correspondence

- `main.tex:85-95` (Eqs. `(1.1)`–`(1.2)`): classical EP equation and Pinney superposition.
- `main.tex:112-166` (Eqs. `(2.1)`, `(2.5)`–`(2.12)`): TDSE predicate, position/momentum
  operators, and coefficient constraint predicates.
- `main.tex:189-203` (Eqs. `(3.5)`, `(3.7)`): modified dissipative EP and Fring–Tenney predicates.

## Formalization Notes

- `main.tex:95` (Eq. `(1.2)`): states the Pinney constraint `AC - B^2 = h^2 / W` (with `W` in place
  of `W^2` and undefined `h`); formalized with counterexample
  `pinney_linear_wronskian_counterexample` and sharp repair `pinney_solution_repaired`.
-/

public section

namespace Papers.arxiv_2103_10662

open PaperLib MeasureTheory Complex
open scoped SchwartzMap

/-! ### 1. Classical Ermakov–Pinney Equation and Pinney's Representation (Section 1) -/

/-- The classical constant-frequency Ermakov–Pinney equation `(1.1)` (`x'' + ω^2 x = λ^2 / x^3`)
reduces directly to `ODE.IsErmakovSol (fun _ ↦ ω ^ 2) (λ ^ 2) x`. -/
theorem classicalErmakov_iff (ω lam : ℝ) (x : ℝ → ℝ) :
    ODE.IsErmakovSol (fun _ ↦ ω ^ 2) (lam ^ 2) x ↔
      ∀ t : ℝ, x t ≠ 0 ∧ DifferentiableAt ℝ x t ∧ DifferentiableAt ℝ (deriv x) t ∧
        deriv (deriv x) t + ω ^ 2 * x t = lam ^ 2 / x t ^ 3 :=
  ODE.isErmakovSol_iff_div_pow_three

/-- **Repaired Pinney superposition `(1.2)`** (`main.tex:92-95`): if `r, s` satisfy the harmonic
oscillator ODE `r'' + ω^2 r = 0` and `s'' + ω^2 s = 0` with nonzero Wronskian `W = r s' - r' s` at
`0`, and `A > 0`, `λ > 0`, `A * C - B ^ 2 = λ ^ 2 / W ^ 2`, then
`t ↦ (A r(t)^2 + 2 B r(t) s(t) + C s(t)^2)^{1/2}` is smooth, strictly positive, and solves `(1.1)`.
-/
theorem pinney_solution_repaired {ω lam A B C : ℝ} {r s : ℝ → ℝ}
    (hr : ODE.IsHillLinearSol (fun _ ↦ ω ^ 2) r)
    (hs : ODE.IsHillLinearSol (fun _ ↦ ω ^ 2) s)
    (hA : 0 < A) (hlam : 0 < lam)
    (hW : r 0 * deriv s 0 - deriv r 0 * s 0 ≠ 0)
    (hdet : A * C - B ^ 2 = lam ^ 2 / (r 0 * deriv s 0 - deriv r 0 * s 0) ^ 2) :
    (∀ t : ℝ, 0 < ODE.ermakovSuperposition A B C r s t) ∧
      ODE.IsErmakovSol (fun _ ↦ ω ^ 2) (lam ^ 2) (ODE.ermakovSuperposition A B C r s) := by
  have hk : 0 < lam ^ 2 := sq_pos_of_pos hlam
  have hdet_pos : 0 < A * C - B ^ 2 := by
    rw [hdet]
    exact div_pos hk (sq_pos_of_ne_zero hW)
  refine ⟨fun t ↦ ?_, ODE.isErmakovSol_ermakovSuperposition_of_pos_of_wronskian hr hs hA hk hW hdet⟩
  have hW_t : r t * deriv s t - deriv r t * s t ≠ 0 := by
    rw [ODE.wronskian_eq_of_isHillLinearSol hr hs t 0]
    exact hW
  have hrs : r t ≠ 0 ∨ s t ≠ 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨hr0, hs0⟩
    apply hW_t
    simp [hr0, hs0]
  exact ODE.ermakovSuperposition_pos hA hdet_pos hrs

/-- Concrete harmonic-oscillator witness for `pinney_solution_repaired`: for `ω > 0`, `λ > 0`,
taking `r(t) = cos (ω t)` and `s(t) = sin (ω t)` (`W = ω`), `A = 1, B = 0, C = λ^2 / ω^2` yields
a global positive solution to `(1.1)`. -/
theorem pinney_harmonic_witness {ω lam : ℝ} (hω : 0 < ω) (hlam : 0 < lam) :
    let r : ℝ → ℝ := fun t ↦ Real.cos (ω * t)
    let s : ℝ → ℝ := fun t ↦ Real.sin (ω * t)
    (∀ t : ℝ, 0 < ODE.ermakovSuperposition 1 0 (lam ^ 2 / ω ^ 2) r s t) ∧
      ODE.IsErmakovSol (fun _ ↦ ω ^ 2) (lam ^ 2)
        (ODE.ermakovSuperposition 1 0 (lam ^ 2 / ω ^ 2) r s) := by
  intro r s
  have hcos_d : ∀ t : ℝ, HasDerivAt r (-ω * Real.sin (ω * t)) t := fun t ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ ω * u) ω t := by
      simpa using (hasDerivAt_id' t).const_mul ω
    have hcomp : HasDerivAt (Real.cos ∘ fun u : ℝ ↦ ω * u) (-Real.sin (ω * t) * ω) t :=
      (Real.hasDerivAt_cos (ω * t)).comp t hlin
    simpa [r, Function.comp_def, mul_comm] using hcomp
  have hsin_d : ∀ t : ℝ, HasDerivAt s (ω * Real.cos (ω * t)) t := fun t ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ ω * u) ω t := by
      simpa using (hasDerivAt_id' t).const_mul ω
    have hcomp : HasDerivAt (Real.sin ∘ fun u : ℝ ↦ ω * u) (Real.cos (ω * t) * ω) t :=
      (Real.hasDerivAt_sin (ω * t)).comp t hlin
    simpa [s, Function.comp_def, mul_comm] using hcomp
  have hr_deriv : deriv r = fun t ↦ -ω * Real.sin (ω * t) := funext fun t ↦ (hcos_d t).deriv
  have hs_deriv : deriv s = fun t ↦ ω * Real.cos (ω * t) := funext fun t ↦ (hsin_d t).deriv
  have hr_sol : ODE.IsHillLinearSol (fun _ ↦ ω ^ 2) r := fun t ↦ by
    refine ⟨(hcos_d t).differentiableAt, ?_, ?_⟩
    · rw [hr_deriv]
      exact (hsin_d t).differentiableAt.const_mul (-ω)
    · rw [hr_deriv]
      have hd2 : HasDerivAt (fun u ↦ -ω * s u) (-ω * (ω * Real.cos (ω * t))) t :=
        (hsin_d t).const_mul (-ω)
      rw [hd2.deriv]
      dsimp only [r]
      ring
  have hs_sol : ODE.IsHillLinearSol (fun _ ↦ ω ^ 2) s := fun t ↦ by
    refine ⟨(hsin_d t).differentiableAt, ?_, ?_⟩
    · rw [hs_deriv]
      exact (hcos_d t).differentiableAt.const_mul ω
    · rw [hs_deriv]
      have hd2 : HasDerivAt (fun u ↦ ω * r u) (ω * (-ω * Real.sin (ω * t))) t :=
        (hcos_d t).const_mul ω
      rw [hd2.deriv]
      dsimp only [s]
      ring
  have hW_val : r 0 * deriv s 0 - deriv r 0 * s 0 = ω := by
    rw [hr_deriv, hs_deriv]
    simp [r, s]
  have hW : r 0 * deriv s 0 - deriv r 0 * s 0 ≠ 0 := by rw [hW_val]; exact hω.ne'
  have hdet : 1 * (lam ^ 2 / ω ^ 2) - 0 ^ 2 =
      lam ^ 2 / (r 0 * deriv s 0 - deriv r 0 * s 0) ^ 2 := by
    rw [hW_val]
    ring
  exact pinney_solution_repaired hr_sol hs_sol zero_lt_one hlam hW hdet

/-- **Counterexample to literal Eq. `(1.2)` (`main.tex:95`)**: with `ω = 1`, `λ = 1`,
`r(t) = cos t`, `s(t) = 2 sin t` (linearly independent solutions of `x'' + x = 0` with Wronskian
`W = 2 ≠ 0`), and `A = 1, B = 0, C = 1/2`, the literal constraint `A C - B^2 = λ^2 / W` holds,
yet `x(t) = (A r^2 + 2 B r s + C s^2)^{1/2}` fails `x'' + x = 1 / x^3`. -/
theorem pinney_linear_wronskian_counterexample :
    let r : ℝ → ℝ := fun t ↦ Real.cos t
    let s : ℝ → ℝ := fun t ↦ 2 * Real.sin t
    let W := r 0 * deriv s 0 - deriv r 0 * s 0
    ODE.IsHillLinearSol (fun _ ↦ (1 : ℝ)) r ∧
      ODE.IsHillLinearSol (fun _ ↦ (1 : ℝ)) s ∧
      W ≠ 0 ∧
      (1 : ℝ) * (1 / 2) - 0 ^ 2 = (1 : ℝ) ^ 2 / W ∧
      ¬ ODE.IsErmakovSol (fun _ ↦ (1 : ℝ)) 1 (ODE.ermakovSuperposition 1 0 (1 / 2) r s) := by
  intro r s W
  have hr_d : deriv r = fun t ↦ -Real.sin t := funext fun t ↦ (Real.hasDerivAt_cos t).deriv
  have hs_d : deriv s = fun t ↦ 2 * Real.cos t :=
    funext fun t ↦ ((Real.hasDerivAt_sin t).const_mul 2).deriv
  have hr_sol : ODE.IsHillLinearSol (fun _ ↦ (1 : ℝ)) r := fun t ↦ by
    refine ⟨(Real.hasDerivAt_cos t).differentiableAt, ?_, ?_⟩
    · rw [hr_d]
      exact (Real.hasDerivAt_sin t).differentiableAt.neg
    · rw [hr_d]
      have hd2 : HasDerivAt (fun u ↦ -Real.sin u) (-Real.cos t) t := (Real.hasDerivAt_sin t).neg
      rw [hd2.deriv]
      dsimp only [r]
      ring
  have hs_sol : ODE.IsHillLinearSol (fun _ ↦ (1 : ℝ)) s := fun t ↦ by
    refine ⟨((Real.hasDerivAt_sin t).const_mul 2).differentiableAt, ?_, ?_⟩
    · rw [hs_d]
      exact (Real.hasDerivAt_cos t).differentiableAt.const_mul 2
    · rw [hs_d]
      have hd2 : HasDerivAt (fun u ↦ 2 * Real.cos u) (2 * -Real.sin t) t :=
        (Real.hasDerivAt_cos t).const_mul 2
      rw [hd2.deriv]
      dsimp only [s]
      ring
  have hW_val : W = 2 := by
    dsimp only [W]
    rw [hr_d, hs_d]
    simp [r, s]
  refine ⟨hr_sol, hs_sol, by rw [hW_val]; norm_num, by rw [hW_val]; norm_num, ?_⟩
  refine ODE.not_isErmakovSol_ermakovSuperposition_of_det_mul_wronskian_sq_ne
    (z₀ := 0) hr_sol hs_sol ?_ ?_
  · simp [ODE.ermakovQuadForm_apply, r, s]
  · have hW0 : r 0 * deriv s 0 - deriv r 0 * s 0 = 2 := hW_val
    rw [hW0]
    norm_num

/-! ### 2. Canonical Quantum Position and Momentum Operators on `𝓢(ℝ, ℂ)` -/

private theorem hasTemperateGrowth_ofReal :
    Function.HasTemperateGrowth (fun x : ℝ ↦ (x : ℂ)) :=
  Complex.ofRealCLM.hasTemperateGrowth

/-- Position multiplication operator `x̂ : ψ ↦ (x ↦ x * ψ x)` on `𝓢(ℝ, ℂ)`. -/
@[expose] noncomputable def posOp : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ))

/-- Definitional unfolding of `posOp`. -/
theorem posOp_def :
    posOp = SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) := rfl

/-- Pointwise evaluation of `posOp`. -/
@[simp, grind =]
theorem posOp_apply (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) : posOp ψ x = (x : ℂ) * ψ x := by
  rw [posOp_def, SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_ofReal, smul_eq_mul]

/-- Momentum operator `p̂ = -i ħ d/dx` on `𝓢(ℝ, ℂ)`. -/
@[expose] noncomputable def momOp (ℏ : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (-I * (ℏ : ℂ)) • SchwartzMap.derivCLM ℂ ℂ

/-- Definitional unfolding of `momOp`. -/
theorem momOp_def (ℏ : ℝ) :
    momOp ℏ = (-I * (ℏ : ℂ)) • SchwartzMap.derivCLM ℂ ℂ := rfl

/-- Pointwise evaluation of `momOp`. -/
@[simp, grind =]
theorem momOp_apply (ℏ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    momOp ℏ ψ x = -I * (ℏ : ℂ) * deriv ψ x := by
  rw [momOp_def, smul_apply, smul_apply, SchwartzMap.derivCLM_apply, smul_eq_mul, mul_assoc]

/-- Operator commutator `[A, B] = A B - B A` on continuous `ℂ`-linear endomorphisms. -/
@[expose] def commOp {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] (A B : E →L[ℂ] E) : E →L[ℂ] E :=
  A.comp B - B.comp A

/-- Definitional unfolding of `commOp`. -/
theorem commOp_def {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] (A B : E →L[ℂ] E) :
    commOp A B = A.comp B - B.comp A := rfl

/-- Pointwise application of `commOp`. -/
@[simp, grind =]
theorem commOp_apply {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] (A B : E →L[ℂ] E) (v : E) :
    commOp A B v = A (B v) - B (A v) := rfl

/-- Operator anticommutator `{A, B} = A B + B A` on continuous `ℂ`-linear endomorphisms. -/
@[expose] def anticommOp {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [ContinuousAdd E] (A B : E →L[ℂ] E) : E →L[ℂ] E :=
  A.comp B + B.comp A

/-- Definitional unfolding of `anticommOp`. -/
theorem anticommOp_def {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [ContinuousAdd E] (A B : E →L[ℂ] E) :
    anticommOp A B = A.comp B + B.comp A := rfl

/-- Pointwise application of `anticommOp`. -/
@[simp, grind =]
theorem anticommOp_apply {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [ContinuousAdd E] (A B : E →L[ℂ] E) (v : E) :
    anticommOp A B v = A (B v) + B (A v) := rfl

private theorem hasDerivAt_ofReal (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (y : ℂ)) (1 : ℂ) x :=
  (Complex.ofRealCLM.hasFDerivAt.hasDerivAt)

private theorem hasDerivAt_mul_ofReal_apply (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (y : ℂ) * ψ y) (ψ x + (x : ℂ) * deriv ψ x) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id' x
  have h2 : HasDerivAt (fun y : ℝ ↦ ψ y) (deriv ψ x) x := ψ.differentiableAt.hasDerivAt
  refine ((h1.smul h2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by simp [Complex.real_smul])).congr_deriv ?_
  rw [one_smul, Complex.real_smul, add_comm]

/-- `[d/dx, x̂] = 1` on `𝓢(ℝ, ℂ)`. -/
theorem commOp_derivCLM_posOp :
    commOp (SchwartzMap.derivCLM ℂ ℂ) posOp = ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
  ext ψ x
  simp only [commOp_apply, ContinuousLinearMap.id_apply, sub_apply, SchwartzMap.derivCLM_apply]
  have heq : ⇑(posOp ψ) = fun y : ℝ ↦ (y : ℂ) * ψ y := by
    ext y
    exact posOp_apply ψ y
  rw [heq, (hasDerivAt_mul_ofReal_apply ψ x).deriv, posOp_apply, SchwartzMap.derivCLM_apply]
  ring

/-- Canonical commutation relation `[x̂, p̂] = i ħ · I` on `𝓢(ℝ, ℂ)`. -/
theorem commOp_posOp_momOp (ℏ : ℝ) :
    commOp posOp (momOp ℏ) = (I * (ℏ : ℂ)) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
  ext ψ x
  simp only [commOp_apply, sub_apply, momOp_apply, smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul]
  have heq : ⇑(posOp ψ) = fun y : ℝ ↦ (y : ℂ) * ψ y := by
    ext y
    exact posOp_apply ψ y
  rw [heq, (hasDerivAt_mul_ofReal_apply ψ x).deriv, posOp_apply, momOp_apply]
  ring

/-- `posOp` and `SchwartzMap.derivCLM ℂ ℂ` form a canonical Weyl pair in `𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)`. -/
theorem isWeylPair_posOp_derivCLM :
    IsWeylPair (fun _ : Unit ↦ posOp) (fun _ : Unit ↦ SchwartzMap.derivCLM ℂ ℂ) := by
  rw [isWeylPair_iff]
  refine ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun {i j} hij ↦ (hij (Subsingleton.elim i j)).elim, ?_⟩
  intro _
  ext ψ x
  have hpt := congr_arg (fun T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) ↦ T ψ x) commOp_derivCLM_posOp
  simp only [commOp_apply, ContinuousLinearMap.id_apply, sub_apply] at hpt
  change (SchwartzMap.derivCLM ℂ ℂ (posOp ψ)) x =
    (posOp (SchwartzMap.derivCLM ℂ ℂ ψ) + ψ) x
  rw [add_apply]
  linear_combination hpt

/-- Canonical `ℂ`-algebra homomorphism from the rank-1 Weyl algebra (`PaperLib`) to
continuous `ℂ`-linear endomorphisms of `𝓢(ℝ, ℂ)`. -/
noncomputable def weylAlgebraSchwartzHom :
    WeylAlgebra ℂ Unit →ₐ[ℂ] (𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) :=
  WeylAlgebra.lift ℂ ⟨(fun _ ↦ posOp, fun _ ↦ SchwartzMap.derivCLM ℂ ℂ),
    isWeylPair_posOp_derivCLM⟩

/-- The Weyl generator `X ()` maps to `posOp`. -/
@[simp]
theorem weylAlgebraSchwartzHom_X :
    weylAlgebraSchwartzHom (WeylAlgebra.X ℂ ()) = posOp :=
  WeylAlgebra.lift_X _ ()

/-- The Weyl generator `D ()` maps to `SchwartzMap.derivCLM ℂ ℂ`. -/
@[simp]
theorem weylAlgebraSchwartzHom_D :
    weylAlgebraSchwartzHom (WeylAlgebra.D ℂ ()) = SchwartzMap.derivCLM ℂ ℂ :=
  WeylAlgebra.lift_D _ ()

/-- Scaling `D ()` gives the momentum operator `momOp ℏ`. -/
theorem weylAlgebraSchwartzHom_momOp (ℏ : ℝ) :
    weylAlgebraSchwartzHom ((-I * (ℏ : ℂ)) • WeylAlgebra.D ℂ ()) = momOp ℏ := by
  rw [map_smul, weylAlgebraSchwartzHom_D, momOp_def]

/-! ### 3. `L^2` Symmetry and Linear Independence of the Quadratic Basis on `𝓢(ℝ, ℂ)` -/

section L2Symmetry

open scoped InnerProductSpace

/-- `posOp` is symmetric with respect to the `L^2(ℝ, ℂ)` inner product on `𝓢(ℝ, ℂ)`. -/
theorem l2Inner_posOp_symm (f g : 𝓢(ℝ, ℂ)) :
    ⟪(posOp f).toLp 2, g.toLp 2⟫_ℂ = ⟪f.toLp 2, (posOp g).toLp 2⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(posOp f).coeFn_toLp 2 volume, g.coeFn_toLp 2 volume,
    f.coeFn_toLp 2 volume, (posOp g).coeFn_toLp 2 volume] with x hpf hg hf hpg
  rw [hpf, hg, hf, hpg]
  simp only [RCLike.inner_apply, Complex.conj_ofReal, posOp_apply, map_mul]
  ring

private theorem deriv_postcompCLM_conj (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    deriv (f.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)) x =
      starRingEnd ℂ (deriv f x) := by
  have hd : HasDerivAt (fun y : ℝ ↦ Complex.conjCLE (f y))
      (Complex.conjCLE (deriv f x)) x :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt x f.differentiableAt.hasDerivAt
  have hfun : ⇑(f.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)) =
      fun y : ℝ ↦ Complex.conjCLE (f y) := by
    ext y
    rfl
  rw [hfun, hd.deriv]
  rfl

/-- `momOp ℏ` is symmetric with respect to the `L^2(ℝ, ℂ)` inner product on `𝓢(ℝ, ℂ)`. -/
theorem l2Inner_momOp_symm (ℏ : ℝ) (f g : 𝓢(ℝ, ℂ)) :
    ⟪(momOp ℏ f).toLp 2, g.toLp 2⟫_ℂ = ⟪f.toLp 2, (momOp ℏ g).toLp 2⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  have hL : (∫ x : ℝ, ⟪((momOp ℏ f).toLp 2 : ℝ → ℂ) x, (g.toLp 2 : ℝ → ℂ) x⟫_ℂ) =
      ∫ x : ℝ, (I * (ℏ : ℂ)) * (starRingEnd ℂ (deriv f x) * g x) := by
    refine integral_congr_ae ?_
    filter_upwards [(momOp ℏ f).coeFn_toLp 2 volume, g.coeFn_toLp 2 volume] with x hmf hg
    rw [hmf, hg]
    simp only [RCLike.inner_apply, momOp_apply, map_mul, map_neg, Complex.conj_I,
      Complex.conj_ofReal]
    ring
  have hR : (∫ x : ℝ, ⟪(f.toLp 2 : ℝ → ℂ) x, ((momOp ℏ g).toLp 2 : ℝ → ℂ) x⟫_ℂ) =
      ∫ x : ℝ, (-I * (ℏ : ℂ)) * (starRingEnd ℂ (f x) * deriv g x) := by
    refine integral_congr_ae ?_
    filter_upwards [f.coeFn_toLp 2 volume, (momOp ℏ g).coeFn_toLp 2 volume] with x hf hmg
    rw [hf, hmg]
    simp only [RCLike.inner_apply, momOp_apply]
    ring
  rw [hL, hR, integral_const_mul, integral_const_mul]
  let fconj : 𝓢(ℝ, ℂ) := f.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hibp : ∫ x : ℝ, fconj x * deriv g x = -∫ x : ℝ, deriv fconj x * g x :=
    SchwartzMap.integral_mul_deriv_eq_neg_deriv_mul fconj g
  have hfconj_apply : ∀ x : ℝ, fconj x = starRingEnd ℂ (f x) := fun x ↦ by
    simp [fconj, SchwartzMap.postcompCLM_apply]
  have hdfconj : ∀ x : ℝ, deriv fconj x = starRingEnd ℂ (deriv f x) :=
    fun x ↦ deriv_postcompCLM_conj f x
  simp_rw [hfconj_apply, hdfconj] at hibp
  rw [hibp]
  ring

end L2Symmetry

private noncomputable def scaledGroundHermite (a : ℝ) (ha : 0 < a) : 𝓢(ℝ, ℂ) :=
  let e : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun x ↦ a * x
      invFun := fun x ↦ a⁻¹ * x
      left_inv := fun x ↦ by simp [ha.ne']
      right_inv := fun x ↦ by simp [ha.ne']
      map_add' := fun x y ↦ mul_add a x y
      map_smul' := fun c x ↦ by simp [smul_eq_mul]; ring
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e
    ((TauCeti.hermiteSchwartzMap 0).postcompCLM (Complex.ofRealCLM : ℝ →L[ℝ] ℂ)))

private theorem scaledGroundHermite_apply (a : ℝ) (ha : 0 < a) (x : ℝ) :
    scaledGroundHermite a ha x = ((TauCeti.hermiteFunction 0 (a * x) : ℝ) : ℂ) := by
  simp [scaledGroundHermite, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    SchwartzMap.postcompCLM_apply]

private theorem scaledGroundHermite_eq_const_exp (a : ℝ) (ha : 0 < a) (x : ℝ) :
    scaledGroundHermite a ha x =
      ((Real.sqrt (Real.sqrt Real.pi))⁻¹ : ℝ) *
        Complex.exp (-((a : ℂ) ^ 2 * (x : ℂ) ^ 2 / 2)) := by
  rw [scaledGroundHermite_apply, TauCeti.hermiteFunction_zero, Complex.ofReal_div,
    Complex.ofReal_exp, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm]
  congr 1
  congr 1
  push_cast
  ring

private theorem scaledGroundHermite_ne_zero (a : ℝ) (ha : 0 < a) (x : ℝ) :
    scaledGroundHermite a ha x ≠ 0 := by
  rw [scaledGroundHermite_eq_const_exp a ha x]
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  exact Complex.ofReal_ne_zero.mpr
    (inv_ne_zero (Real.sqrt_ne_zero'.mpr (Real.sqrt_pos.mpr Real.pi_pos)))

private theorem deriv_scaledGroundHermite (a : ℝ) (ha : 0 < a) (x : ℝ) :
    deriv (scaledGroundHermite a ha) x =
      -(a : ℂ) ^ 2 * (x : ℂ) * scaledGroundHermite a ha x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ -((a : ℂ) ^ 2 * (y : ℂ) ^ 2 / 2))
      (-(a : ℂ) ^ 2 * (x : ℂ)) x := by
    have hsq_real : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x)
    have hsq : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ 2) (2 * (x : ℂ)) x := by
      refine ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hsq_real).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by simp)).congr_deriv ?_
      simp
    convert (((hsq.const_mul ((a : ℂ) ^ 2)).div_const 2).neg) using 1
    ring
  have hd : HasDerivAt (fun y : ℝ ↦ ((Real.sqrt (Real.sqrt Real.pi))⁻¹ : ℝ) *
        Complex.exp (-((a : ℂ) ^ 2 * (y : ℂ) ^ 2 / 2)))
      (((Real.sqrt (Real.sqrt Real.pi))⁻¹ : ℝ) *
        (Complex.exp (-((a : ℂ) ^ 2 * (x : ℂ) ^ 2 / 2)) * (-(a : ℂ) ^ 2 * (x : ℂ)))) x :=
    (hlin.cexp).const_mul _
  have hd' : HasDerivAt (scaledGroundHermite a ha)
      (((Real.sqrt (Real.sqrt Real.pi))⁻¹ : ℝ) *
        (Complex.exp (-((a : ℂ) ^ 2 * (x : ℂ) ^ 2 / 2)) * (-(a : ℂ) ^ 2 * (x : ℂ)))) x :=
    hd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ scaledGroundHermite_eq_const_exp a ha y)
  rw [hd'.deriv, scaledGroundHermite_eq_const_exp a ha x]
  ring

private theorem deriv_deriv_scaledGroundHermite (a : ℝ) (ha : 0 < a) (x : ℝ) :
    deriv (deriv (scaledGroundHermite a ha)) x =
      ((a : ℂ) ^ 4 * (x : ℂ) ^ 2 - (a : ℂ) ^ 2) * scaledGroundHermite a ha x := by
  have hd_fun : deriv (scaledGroundHermite a ha) = fun y : ℝ ↦
      -(a : ℂ) ^ 2 * (y : ℂ) * scaledGroundHermite a ha y :=
    funext fun y ↦ deriv_scaledGroundHermite a ha y
  have hx : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) (1 : ℂ) x := hasDerivAt_ofReal x
  have hpsi : HasDerivAt (scaledGroundHermite a ha)
      (-(a : ℂ) ^ 2 * (x : ℂ) * scaledGroundHermite a ha x) x := by
    rw [← deriv_scaledGroundHermite a ha x]
    exact (scaledGroundHermite a ha).differentiableAt.hasDerivAt
  have hprod : HasDerivAt (fun y : ℝ ↦ -(a : ℂ) ^ 2 * (y : ℂ) * scaledGroundHermite a ha y)
      ((-(a : ℂ) ^ 2 * 1) * scaledGroundHermite a ha x +
        (-(a : ℂ) ^ 2 * (x : ℂ)) * (-(a : ℂ) ^ 2 * (x : ℂ) * scaledGroundHermite a ha x)) x :=
    (hx.const_mul (-(a : ℂ) ^ 2)).mul hpsi
  rw [hd_fun, hprod.deriv]
  ring

private theorem momOp_scaledGroundHermite (ℏ a : ℝ) (ha : 0 < a) (x : ℝ) :
    momOp ℏ (scaledGroundHermite a ha) x =
      (I * (ℏ : ℂ) * (a : ℂ) ^ 2) * (x : ℂ) * scaledGroundHermite a ha x := by
  rw [momOp_apply, deriv_scaledGroundHermite a ha x]
  ring

private theorem momOp_sq_scaledGroundHermite (ℏ a : ℝ) (ha : 0 < a) (x : ℝ) :
    (momOp ℏ).comp (momOp ℏ) (scaledGroundHermite a ha) x =
      (-(ℏ : ℂ) ^ 2 * (a : ℂ) ^ 4 * (x : ℂ) ^ 2 + (ℏ : ℂ) ^ 2 * (a : ℂ) ^ 2) *
        scaledGroundHermite a ha x := by
  have h1 : ⇑(momOp ℏ (scaledGroundHermite a ha)) = fun y : ℝ ↦
      (-I * (ℏ : ℂ)) * deriv (scaledGroundHermite a ha) y := by
    ext y
    rw [momOp_apply, mul_assoc]
  have hd_psi : DifferentiableAt ℝ (deriv (scaledGroundHermite a ha)) x :=
    (SchwartzMap.derivCLM ℂ ℂ (scaledGroundHermite a ha)).differentiableAt
  have hd_mom : deriv (momOp ℏ (scaledGroundHermite a ha)) x =
      (-I * (ℏ : ℂ)) * deriv (deriv (scaledGroundHermite a ha)) x := by
    rw [h1]
    exact (hd_psi.hasDerivAt.const_mul (-I * (ℏ : ℂ))).deriv
  change momOp ℏ (momOp ℏ (scaledGroundHermite a ha)) x = _
  rw [momOp_apply, hd_mom, deriv_deriv_scaledGroundHermite a ha x]
  have hi2 : I * I = -1 := I_mul_I
  calc -I * (ℏ : ℂ) * ((-I * (ℏ : ℂ)) *
          (((a : ℂ) ^ 4 * (x : ℂ) ^ 2 - (a : ℂ) ^ 2) * scaledGroundHermite a ha x))
      = (I * I) * (ℏ : ℂ) ^ 2 *
          (((a : ℂ) ^ 4 * (x : ℂ) ^ 2 - (a : ℂ) ^ 2) * scaledGroundHermite a ha x) := by ring
    _ = (-(ℏ : ℂ) ^ 2 * (a : ℂ) ^ 4 * (x : ℂ) ^ 2 + (ℏ : ℂ) ^ 2 * (a : ℂ) ^ 2) *
          scaledGroundHermite a ha x := by rw [hi2]; ring

private theorem anticommOp_posOp_momOp_scaledGroundHermite (ℏ a : ℝ) (ha : 0 < a) (x : ℝ) :
    anticommOp posOp (momOp ℏ) (scaledGroundHermite a ha) x =
      (2 * I * (ℏ : ℂ) * (a : ℂ) ^ 2 * (x : ℂ) ^ 2 - I * (ℏ : ℂ)) *
        scaledGroundHermite a ha x := by
  have heq : anticommOp posOp (momOp ℏ) =
      (2 : ℂ) • posOp.comp (momOp ℏ) - (I * (ℏ : ℂ)) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
    have hcomm := commOp_posOp_momOp ℏ
    rw [commOp_def] at hcomm
    rw [anticommOp_def]
    calc posOp.comp (momOp ℏ) + (momOp ℏ).comp posOp
        = (2 : ℂ) • posOp.comp (momOp ℏ) -
            (posOp.comp (momOp ℏ) - (momOp ℏ).comp posOp) := by
            rw [two_smul]; abel
      _ = (2 : ℂ) • posOp.comp (momOp ℏ) -
            (I * (ℏ : ℂ)) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
            rw [hcomm]
  rw [heq]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  change (2 : ℂ) * posOp (momOp ℏ (scaledGroundHermite a ha)) x -
      I * (ℏ : ℂ) * scaledGroundHermite a ha x = _
  rw [posOp_apply, momOp_scaledGroundHermite ℏ a ha x]
  ring

/-- The 6-element quadratic operator family `{1, x̂, p̂, x̂², {x̂, p̂}, p̂²}` is `ℂ`-linearly
independent in `𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)` whenever `ℏ ≠ 0`. -/
theorem linearIndependent_quadBasisOps {ℏ : ℝ} (hℏ : ℏ ≠ 0) :
    LinearIndependent ℂ
      ![ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ),
        posOp,
        momOp ℏ,
        posOp.comp posOp,
        anticommOp posOp (momOp ℏ),
        (momOp ℏ).comp (momOp ℏ)] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have eval_at : ∀ (a : ℝ) (ha : 0 < a) (x : ℝ),
      c 0 + c 1 * (x : ℂ) + c 2 * (I * (ℏ : ℂ) * (a : ℂ) ^ 2 * (x : ℂ)) +
        c 3 * (x : ℂ) ^ 2 + c 4 * (2 * I * (ℏ : ℂ) * (a : ℂ) ^ 2 * (x : ℂ) ^ 2 - I * (ℏ : ℂ)) +
        c 5 * (-(ℏ : ℂ) ^ 2 * (a : ℂ) ^ 4 * (x : ℂ) ^ 2 + (ℏ : ℂ) ^ 2 * (a : ℂ) ^ 2) = 0 := by
    intro a ha x
    have hpt := congr_arg (fun T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) ↦ T (scaledGroundHermite a ha) x) hc
    simp only [Fin.sum_univ_six, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, zero_apply, add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.id_apply, posOp_apply,
      momOp_scaledGroundHermite ℏ a ha x,
      anticommOp_posOp_momOp_scaledGroundHermite ℏ a ha x] at hpt
    have hcomp1 : (posOp.comp posOp) (scaledGroundHermite a ha) x =
        (x : ℂ) ^ 2 * scaledGroundHermite a ha x := by
      change posOp (posOp (scaledGroundHermite a ha)) x = _
      rw [posOp_apply, posOp_apply]
      ring
    have hcomp2 : ((momOp ℏ).comp (momOp ℏ)) (scaledGroundHermite a ha) x =
        (-(ℏ : ℂ) ^ 2 * (a : ℂ) ^ 4 * (x : ℂ) ^ 2 + (ℏ : ℂ) ^ 2 * (a : ℂ) ^ 2) *
          scaledGroundHermite a ha x :=
      momOp_sq_scaledGroundHermite ℏ a ha x
    rw [hcomp1, hcomp2] at hpt
    have hne : scaledGroundHermite a ha x ≠ 0 := scaledGroundHermite_ne_zero a ha x
    apply mul_right_cancel₀ hne
    rw [zero_mul, ← hpt]
    ring
  have hzero_node : ∀ (a : ℝ) (ha : 0 < a),
      c 0 - I * (ℏ : ℂ) * c 4 + (ℏ : ℂ) ^ 2 * (a : ℂ) ^ 2 * c 5 = 0 := fun a ha ↦ by
    have h0 := eval_at a ha 0
    simp only [ofReal_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, zero_sub] at h0
    linear_combination h0
  have hlin_node : ∀ (a : ℝ) (ha : 0 < a), c 1 + I * (ℏ : ℂ) * (a : ℂ) ^ 2 * c 2 = 0 :=
    fun a ha ↦ by
      have hp := eval_at a ha 1
      have hm := eval_at a ha (-1)
      simp only [ofReal_one, mul_one, one_pow, ofReal_neg, mul_neg, neg_sq] at hp hm
      have hdiff : 2 * (c 1 + I * (ℏ : ℂ) * (a : ℂ) ^ 2 * c 2) = 0 := by
        linear_combination hp - hm
      exact (mul_eq_zero.mp hdiff).resolve_left (by norm_num)
  have hquad_node : ∀ (a : ℝ) (ha : 0 < a),
      c 3 + 2 * I * (ℏ : ℂ) * (a : ℂ) ^ 2 * c 4 - (ℏ : ℂ) ^ 2 * (a : ℂ) ^ 4 * c 5 = 0 :=
    fun a ha ↦ by
      have h0 := eval_at a ha 0
      have hp := eval_at a ha 1
      have hm := eval_at a ha (-1)
      simp only [ofReal_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero, zero_sub, ofReal_one, mul_one, one_pow, ofReal_neg, mul_neg, neg_sq] at h0 hp hm
      have hsum : 2 * (c 3 + 2 * I * (ℏ : ℂ) * (a : ℂ) ^ 2 * c 4 -
          (ℏ : ℂ) ^ 2 * (a : ℂ) ^ 4 * c 5) = 0 := by
        linear_combination hp + hm - 2 * h0
      exact (mul_eq_zero.mp hsum).resolve_left (by norm_num)
  have hl1 := hlin_node 1 (by norm_num)
  have hl2 := hlin_node 2 (by norm_num)
  have hq1 := hquad_node 1 (by norm_num)
  have hq2 := hquad_node 2 (by norm_num)
  have hq3 := hquad_node 3 (by norm_num)
  have hz1 := hzero_node 1 (by norm_num)
  norm_num at hl1 hl2 hq1 hq2 hq3 hz1
  have hc2_scaled : (I * (ℏ : ℂ)) * c 2 = 0 := by linear_combination (hl2 - hl1) / 3
  have hIhbar_ne : I * (ℏ : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hℏ)
  have hhbar2_ne : (ℏ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hℏ)
  have hc2 : c 2 = 0 := (mul_eq_zero.mp hc2_scaled).resolve_left hIhbar_ne
  have hc1 : c 1 = 0 := by
    rw [hc2, mul_zero, add_zero] at hl1
    exact hl1
  have hc5_scaled : (ℏ : ℂ) ^ 2 * c 5 = 0 := by
    linear_combination (-5 * hq1 + 8 * hq2 - 3 * hq3) / 120
  have hc5 : c 5 = 0 := (mul_eq_zero.mp hc5_scaled).resolve_left hhbar2_ne
  have hc4_scaled : (I * (ℏ : ℂ)) * c 4 = 0 := by
    rw [hc5, mul_zero, sub_zero] at hq1 hq2
    linear_combination (hq2 - hq1) / 6
  have hc4 : c 4 = 0 := (mul_eq_zero.mp hc4_scaled).resolve_left hIhbar_ne
  have hc3 : c 3 = 0 := by
    rw [hc4, hc5, mul_zero, mul_zero, add_zero, sub_zero] at hq1
    exact hq1
  have hc0 : c 0 = 0 := by
    rw [hc4, hc5] at hz1
    linear_combination hz1
  intro i
  fin_cases i <;> assumption

/-! ### 4. Shared PDE, Constraint, and Modified Ermakov–Pinney Predicates -/

/-- Pointwise 1D time-dependent Schrödinger equation `(2.1)` (`main.tex:112-114`):
`i ∂_t ψ(x, t) = -(1 / (2 m(t))) ∂_x^2 ψ(x, t) + V(x, t) ψ(x, t)`. -/
@[expose] def IsTDSESol1D (m : ℝ → ℝ) (V : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℂ) : Prop :=
  ∀ x t : ℝ, m t ≠ 0 ∧
    DifferentiableAt ℝ (fun s ↦ ψ x s) t ∧
    DifferentiableAt ℝ (fun y ↦ ψ y t) x ∧
    DifferentiableAt ℝ (deriv (fun y ↦ ψ y t)) x ∧
    I * deriv (fun s ↦ ψ x s) t =
      -(1 / (2 * (m t : ℂ))) * deriv (deriv (fun y ↦ ψ y t)) x + (V x t : ℂ) * ψ x t

/-- Definitional unfolding of `IsTDSESol1D`. -/
theorem isTDSESol1D_def (m : ℝ → ℝ) (V : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℂ) :
    IsTDSESol1D m V ψ = (∀ x t : ℝ, m t ≠ 0 ∧
      DifferentiableAt ℝ (fun s ↦ ψ x s) t ∧
      DifferentiableAt ℝ (fun y ↦ ψ y t) x ∧
      DifferentiableAt ℝ (deriv (fun y ↦ ψ y t)) x ∧
      I * deriv (fun s ↦ ψ x s) t =
        -(1 / (2 * (m t : ℂ))) * deriv (deriv (fun y ↦ ψ y t)) x + (V x t : ℂ) * ψ x t) := rfl

/-- Pointwise characterization of `IsTDSESol1D`. -/
@[simp, grind =]
theorem isTDSESol1D_iff {m : ℝ → ℝ} {V : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ → ℂ} :
    IsTDSESol1D m V ψ ↔ ∀ x t : ℝ, m t ≠ 0 ∧
      DifferentiableAt ℝ (fun s ↦ ψ x s) t ∧
      DifferentiableAt ℝ (fun y ↦ ψ y t) x ∧
      DifferentiableAt ℝ (deriv (fun y ↦ ψ y t)) x ∧
      I * deriv (fun s ↦ ψ x s) t =
        -(1 / (2 * (m t : ℂ))) * deriv (deriv (fun y ↦ ψ y t)) x + (V x t : ℂ) * ψ x t := Iff.rfl

/-- Coupled consistency ODE/algebraic system `(2.8)`–`(2.12)` (`main.tex:157-166`) for the
time-dependent invariant coefficient functions `(α, γ, δ, ε)` associated with mass `m`, constant
frequency `ω`, and electric field `E`. -/
@[expose] def IsInvariantCoeffs (ω : ℝ) (m E α γ δ ε : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, m t ≠ 0 ∧
    DifferentiableAt ℝ α t ∧ DifferentiableAt ℝ δ t ∧
    DifferentiableAt ℝ ε t ∧ DifferentiableAt ℝ γ t ∧
    deriv α t = -2 * δ t / m t ∧
    deriv δ t = α t * m t * ω ^ 2 - ε t / m t ∧
    deriv ε t = 2 * δ t * m t * ω ^ 2 ∧
    deriv γ t = 2 * δ t * E t ∧
    γ t = 2 * m t * α t * E t

/-- Definitional unfolding of `IsInvariantCoeffs`. -/
theorem isInvariantCoeffs_def (ω : ℝ) (m E α γ δ ε : ℝ → ℝ) :
    IsInvariantCoeffs ω m E α γ δ ε = (∀ t : ℝ, m t ≠ 0 ∧
      DifferentiableAt ℝ α t ∧ DifferentiableAt ℝ δ t ∧
      DifferentiableAt ℝ ε t ∧ DifferentiableAt ℝ γ t ∧
      deriv α t = -2 * δ t / m t ∧
      deriv δ t = α t * m t * ω ^ 2 - ε t / m t ∧
      deriv ε t = 2 * δ t * m t * ω ^ 2 ∧
      deriv γ t = 2 * δ t * E t ∧
      γ t = 2 * m t * α t * E t) := rfl

/-- Pointwise characterization of `IsInvariantCoeffs`. -/
@[simp, grind =]
theorem isInvariantCoeffs_iff {ω : ℝ} {m E α γ δ ε : ℝ → ℝ} :
    IsInvariantCoeffs ω m E α γ δ ε ↔ ∀ t : ℝ, m t ≠ 0 ∧
      DifferentiableAt ℝ α t ∧ DifferentiableAt ℝ δ t ∧
      DifferentiableAt ℝ ε t ∧ DifferentiableAt ℝ γ t ∧
      deriv α t = -2 * δ t / m t ∧
      deriv δ t = α t * m t * ω ^ 2 - ε t / m t ∧
      deriv ε t = 2 * δ t * m t * ω ^ 2 ∧
      deriv γ t = 2 * δ t * E t ∧
      γ t = 2 * m t * α t * E t := Iff.rfl

/-- Modified dissipative Ermakov–Pinney equation `(3.5)` (`main.tex:189-191`) for time-varying
mass `m(t)` and coupling `τ_t(t)`:
`σ'' + ω^2 σ + (m' / m) σ' = τ_t / σ^3`. -/
@[expose] def IsModifiedErmakovSol (ω : ℝ) (m τt σ : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, m t ≠ 0 ∧ σ t ≠ 0 ∧
    DifferentiableAt ℝ m t ∧ DifferentiableAt ℝ σ t ∧ DifferentiableAt ℝ (deriv σ) t ∧
    deriv (deriv σ) t + ω ^ 2 * σ t + (deriv m t / m t) * deriv σ t = τt t / σ t ^ 3

/-- Definitional unfolding of `IsModifiedErmakovSol`. -/
theorem isModifiedErmakovSol_def (ω : ℝ) (m τt σ : ℝ → ℝ) :
    IsModifiedErmakovSol ω m τt σ = (∀ t : ℝ, m t ≠ 0 ∧ σ t ≠ 0 ∧
      DifferentiableAt ℝ m t ∧ DifferentiableAt ℝ σ t ∧ DifferentiableAt ℝ (deriv σ) t ∧
      deriv (deriv σ) t + ω ^ 2 * σ t + (deriv m t / m t) * deriv σ t = τt t / σ t ^ 3) := rfl

/-- Pointwise characterization of `IsModifiedErmakovSol`. -/
@[simp, grind =]
theorem isModifiedErmakovSol_iff {ω : ℝ} {m τt σ : ℝ → ℝ} :
    IsModifiedErmakovSol ω m τt σ ↔ ∀ t : ℝ, m t ≠ 0 ∧ σ t ≠ 0 ∧
      DifferentiableAt ℝ m t ∧ DifferentiableAt ℝ σ t ∧ DifferentiableAt ℝ (deriv σ) t ∧
      deriv (deriv σ) t + ω ^ 2 * σ t + (deriv m t / m t) * deriv σ t = τt t / σ t ^ 3 :=
  Iff.rfl

/-- Fring–Tenney dissipative Ermakov–Pinney equation `(3.7)` (`main.tex:201-203`):
`χ'' + f^2 χ - (f' / f) χ' = f^2 / χ^3`. -/
@[expose] def IsFringTenneySol (f χ : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, f t ≠ 0 ∧ χ t ≠ 0 ∧
    DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ χ t ∧ DifferentiableAt ℝ (deriv χ) t ∧
    deriv (deriv χ) t + f t ^ 2 * χ t - (deriv f t / f t) * deriv χ t = f t ^ 2 / χ t ^ 3

/-- Definitional unfolding of `IsFringTenneySol`. -/
theorem isFringTenneySol_def (f χ : ℝ → ℝ) :
    IsFringTenneySol f χ = (∀ t : ℝ, f t ≠ 0 ∧ χ t ≠ 0 ∧
      DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ χ t ∧ DifferentiableAt ℝ (deriv χ) t ∧
      deriv (deriv χ) t + f t ^ 2 * χ t - (deriv f t / f t) * deriv χ t = f t ^ 2 / χ t ^ 3) :=
  rfl

/-- Pointwise characterization of `IsFringTenneySol`. -/
@[simp, grind =]
theorem isFringTenneySol_iff {f χ : ℝ → ℝ} :
    IsFringTenneySol f χ ↔ ∀ t : ℝ, f t ≠ 0 ∧ χ t ≠ 0 ∧
      DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ χ t ∧ DifferentiableAt ℝ (deriv χ) t ∧
      deriv (deriv χ) t + f t ^ 2 * χ t - (deriv f t / f t) * deriv χ t = f t ^ 2 / χ t ^ 3 :=
  Iff.rfl

end Papers.arxiv_2103_10662
