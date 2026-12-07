module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Guo, Felix Dietrich, Tom Bertalan,
   Danimir T. Doncevic, Manuel Dahmen, Ioannis G. Kevrekidis, Qianxiao Li, "Personalized
   Algorithm Generation: A Case Study in Learning ODE Integrators", arXiv:2105.01303 (v3),
   https://arxiv.org/abs/2105.01303, DOI: https://doi.org/10.1137/21M1418629. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.AutonomousTaylor
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Abstract Problem Operators, Residual Orders, and Autonomization (`arXiv:2105.01303v3`, §§1–2.1)

Formalization under standard Lean axioms of Section 1 (*Introduction*) and the non-autonomous to
autonomous initial value problem reduction of Section 2.1 (*Ordinary Differential Equations and
Integrators*) from *Personalized Algorithm Generation: A Case Study in Learning ODE Integrators* by
Yue Guo, Felix Dietrich, Tom Bertalan, Danimir T. Doncevic, Manuel Dahmen, Ioannis G. Kevrekidis,
and Qianxiao Li (`introduction.tex` and
`formulation.tex`, `arXiv:2105.01303v3`).

## Main declarations

- **Abstract problem operators and exact solution operators**
  (`namespace Papers.arxiv_2105_01303`):
  - `IsExactSolutionOperator`, `exists_isExactSolutionOperator_and_not`: abstract operator equation
    $L(A(F), F) = 0$ and exact solution operators.
  - `algResidual`, `algResidual_eq_zero_iff`, `isExactSolutionOperator_algResidual_iff`: algebraic
    root-finding realization $L(y, f) = f(y) = 0$.
  - `optResidual`, `optResidual_nonneg`, `optResidual_eq_zero_iff_isLeast`,
    `optResidual_eq_zero_iff_forall_le`: optimization optimality-gap realization
    $L(y, f) = f(y) - \inf_z f(z) = 0$.
  - `odeIntegralResidual`, `odeIntegralResidual_eq_zero_on_Icc_iff`,
    `odeIntegralResidual_flowOfLipschitz`, `isExactSolutionOperator_flowOfLipschitz`: Picard
    integral ODE residual $y(t) - y_0 - \int_0^t f(y(s))\,\mathrm{d}s$ and equivalence with the
    differential initial value problem on $[0, T]$.
- **Consistent solvers and worst-case vs. average residual orders**:
  - `IsConsistentSolver`, `exists_isConsistentSolver_and_not`, `parametricSolverSet`: consistent
    approximate solvers $\lim_{h \to 0^+} \hat{A}(F, h) = A(F)$ and parameterized solver classes
    $\mathcal{A}(\Theta)$.
  - `HasWorstCaseResidualOrder`, `HasAverageResidualOrder`,
    `HasWorstCaseResidualOrder.hasAverageResidualOrder`, `personalizedWitnessSolver`,
    `hasAverageResidualOrder_personalizedWitnessSolver`,
    `not_hasWorstCaseResidualOrder_personalizedWitnessSolver`,
    `exists_averageResidualOrder_and_not_worstCaseResidualOrder`: supremum worst-case order
    $\mathcal{O}(h^\alpha)$ versus $\mu$-expected order
    $\mathbb{E}_\mu[\|L(\hat{A}(F, h), F)\|] = \mathcal{O}(h^\alpha)$ and strict separation.
- **Autonomization of non-autonomous ODEs**:
  - `autonomizeField`, `hasDerivWithinAt_autonomizeField_iff`, `hasDerivAt_autonomizeField_iff`,
    `eq_id_of_hasDerivAt_one_of_zero`, `autonomized_ivp_iff`, `lipschitzWith_autonomizeField_iff`,
    `LipschitzWith.autonomizeField`: reduction of $\dot{y} = f(t, y)$ to autonomous systems on
    $\mathbb{R} \times E$ and joint Lipschitz equivalence.

## Source correspondence

- `introduction.tex` (Section 1):
  - Abstract operator equations and realizations: `IsExactSolutionOperator`, `algResidual`,
    `optResidual`, `optResidual_eq_zero_iff_isLeast`, `odeIntegralResidual`,
    `odeIntegralResidual_eq_zero_on_Icc_iff`, `odeIntegralResidual_flowOfLipschitz`,
    `IsConsistentSolver`, `parametricSolverSet`.
  - Eqs. (2) and (3): `HasWorstCaseResidualOrder`,
    `HasAverageResidualOrder`, `HasWorstCaseResidualOrder.hasAverageResidualOrder`,
    `exists_averageResidualOrder_and_not_worstCaseResidualOrder`.
- `formulation.tex` (Section 2.1, Eq. (4)): `autonomizeField`,
  `hasDerivWithinAt_autonomizeField_iff`, `autonomized_ivp_iff`,
  `lipschitzWith_autonomizeField_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_01303

open Filter Set Topology MeasureTheory
open scoped NNReal

/-! ### Section 1: Abstract Problem Operators, Solvers, and Residual Orders -/

section AbstractOperators
variable {F Y X : Type*}

section ExactSolution
variable [Zero X]
/-- An operator `A : F → Y` is an exact solution operator for the problem operator
`L : Y → F → X` if `L (A inst) inst = 0` for every problem instance `inst : F`. -/
def IsExactSolutionOperator (L : Y → F → X) (A : F → Y) : Prop := ∀ inst : F, L (A inst) inst = 0
/-- Definitional unfolding of `IsExactSolutionOperator`. -/
lemma isExactSolutionOperator_def (L : Y → F → X) (A : F → Y) :
    IsExactSolutionOperator L A = ∀ inst : F, L (A inst) inst = 0 := by rfl
/-- Pointwise residual characterization of `IsExactSolutionOperator`. -/
@[grind =] lemma isExactSolutionOperator_iff {L : Y → F → X} {A : F → Y} :
    IsExactSolutionOperator L A ↔ ∀ inst : F, L (A inst) inst = 0 := Iff.rfl
end ExactSolution

/-- Separation witness for `IsExactSolutionOperator` on any nontrivial additive group `X`. -/
theorem exists_isExactSolutionOperator_and_not [AddGroup X] [Nontrivial X] :
    (∃ A : X → X, IsExactSolutionOperator (fun y x ↦ y - x) A) ∧
      (∃ A : X → X, ¬ IsExactSolutionOperator (fun y x ↦ y - x) A) := by
  refine ⟨⟨id, fun x ↦ sub_self x⟩, ⟨fun _ ↦ 0, fun h ↦ ?_⟩⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hx0 : (0 : X) - x = 0 := h x
  rw [zero_sub, neg_eq_zero] at hx0
  exact hx hx0

/-- Algebraic root-finding problem operator `algResidual y f = f y`. -/
def algResidual (y : Y) (f : Y → X) : X := f y
/-- Definitional unfolding of `algResidual`. -/
lemma algResidual_def : algResidual (Y := Y) (X := X) = fun y f ↦ f y := by rfl
/-- Evaluation formula for `algResidual`. -/
@[simp, grind =] lemma algResidual_apply (y : Y) (f : Y → X) : algResidual y f = f y := by rfl
/-- Vanishing of `algResidual y f` is equivalent to `y` solving the equation `f y = 0`. -/
theorem algResidual_eq_zero_iff [Zero X] (y : Y) (f : Y → X) :
    algResidual y f = 0 ↔ f y = 0 := Iff.rfl
/-- An operator `A : (Y → X) → Y` is an exact solution operator for `algResidual` if and only if
`f (A f) = 0` for every `f : Y → X`. -/
theorem isExactSolutionOperator_algResidual_iff [Zero X] {A : (Y → X) → Y} :
    IsExactSolutionOperator algResidual A ↔ ∀ f : Y → X, f (A f) = 0 := Iff.rfl

/-- Optimization optimality-gap residual `optResidual f y = f y - sInf (Set.range f)`. -/
noncomputable def optResidual (f : Y → ℝ) (y : Y) : ℝ := f y - sInf (Set.range f)
/-- Definitional unfolding of `optResidual`. -/
lemma optResidual_def (f : Y → ℝ) : optResidual f = fun y ↦ f y - sInf (Set.range f) := by rfl
/-- Evaluation formula for `optResidual`. -/
@[simp, grind =] lemma optResidual_apply (f : Y → ℝ) (y : Y) :
    optResidual f y = f y - sInf (Set.range f) := by rfl

/-- When `Set.range f` is bounded below, the optimization residual `optResidual f y` is
non-negative at every candidate `y : Y`. -/
theorem optResidual_nonneg {f : Y → ℝ} (hbdd : BddBelow (Set.range f)) (y : Y) :
    0 ≤ optResidual f y :=
  sub_nonneg.mpr (csInf_le hbdd (Set.mem_range_self y))

/-- When `Set.range f` is bounded below, `optResidual f y = 0` if and only if `f y` is the least
element of `Set.range f`. -/
theorem optResidual_eq_zero_iff_isLeast {f : Y → ℝ} (hbdd : BddBelow (Set.range f)) (y : Y) :
    optResidual f y = 0 ↔ IsLeast (Set.range f) (f y) := by
  rw [optResidual_apply, sub_eq_zero]
  refine ⟨fun heq ↦ ⟨Set.mem_range_self y, ?_⟩, fun hleast ↦ ?_⟩
  · rintro _ ⟨z, rfl⟩
    rw [heq]
    exact csInf_le hbdd (Set.mem_range_self z)
  · exact le_antisymm (csInf_le hbdd (Set.mem_range_self y)).ge
      (le_csInf ⟨f y, Set.mem_range_self y⟩ hleast.2) |>.symm

/-- When `Set.range f` is bounded below, `optResidual f y = 0` if and only if `y` globally
minimizes `f` over `Y`. -/
theorem optResidual_eq_zero_iff_forall_le {f : Y → ℝ} (hbdd : BddBelow (Set.range f)) (y : Y) :
    optResidual f y = 0 ↔ ∀ z : Y, f y ≤ f z := by
  rw [optResidual_eq_zero_iff_isLeast hbdd]
  refine ⟨fun h z ↦ h.2 (Set.mem_range_self z), fun h ↦ ⟨Set.mem_range_self y, ?_⟩⟩
  rintro _ ⟨z, rfl⟩
  exact h z

end AbstractOperators

section ODEIntegralResidual
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integral formulation residual `y t - y₀ - ∫ s in 0..t, f (y s)` of the autonomous initial
value problem `y' = f ∘ y`, `y 0 = y₀`. -/
noncomputable def odeIntegralResidual (f : E → E) (y₀ : E) (y : ℝ → E) (t : ℝ) : E :=
  y t - y₀ - ∫ s in (0 : ℝ)..t, f (y s)
/-- Definitional unfolding of `odeIntegralResidual`. -/
lemma odeIntegralResidual_def (f : E → E) (y₀ : E) (y : ℝ → E) :
    odeIntegralResidual f y₀ y = fun t ↦ y t - y₀ - ∫ s in (0 : ℝ)..t, f (y s) := by rfl
/-- Evaluation formula for `odeIntegralResidual`. -/
@[simp, grind =] lemma odeIntegralResidual_apply (f : E → E) (y₀ : E) (y : ℝ → E) (t : ℝ) :
    odeIntegralResidual f y₀ y t = y t - y₀ - ∫ s in (0 : ℝ)..t, f (y s) := by rfl
/-- At initial time `t = 0`, `odeIntegralResidual f y₀ y 0` reduces to `y 0 - y₀`. -/
lemma odeIntegralResidual_zero (f : E → E) (y₀ : E) (y : ℝ → E) :
    odeIntegralResidual f y₀ y 0 = y 0 - y₀ := by simp [odeIntegralResidual_apply]

section Complete
variable [CompleteSpace E]

/-- On `[0, T]` (`0 ≤ T`), for continuous `f : E → E` and continuous `y : ℝ → E` on a Banach
space `E`, vanishing of `odeIntegralResidual f y₀ y` on `[0, T]` is equivalent to the differential
initial value problem `y 0 = y₀` and `HasDerivWithinAt y (f (y t)) (Set.Icc 0 T) t` on `[0, T]`. -/
theorem odeIntegralResidual_eq_zero_on_Icc_iff {f : E → E} {y : ℝ → E} {y₀ : E} {T : ℝ}
    (hT : 0 ≤ T) (hf : Continuous f) (hy : Continuous y) :
    (∀ t ∈ Set.Icc 0 T, odeIntegralResidual f y₀ y t = 0) ↔
      y 0 = y₀ ∧ ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt y (f (y t)) (Set.Icc 0 T) t := by
  have hg : Continuous (fun s ↦ f (y s)) := hf.comp hy
  refine ⟨fun hres ↦ ?_, fun ⟨hy0, hderiv⟩ t ht ↦ ?_⟩
  · have hy0 : y 0 = y₀ := by
      have h0 := hres 0 ⟨le_rfl, hT⟩
      rwa [odeIntegralResidual_zero, sub_eq_zero] at h0
    refine ⟨hy0, fun t ht ↦ ?_⟩
    have hint_deriv : HasDerivAt (fun u ↦ y₀ + ∫ s in (0 : ℝ)..u, f (y s)) (f (y t)) t := by
      simpa using (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
        hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_add y₀
    have heq : ∀ u ∈ Set.Icc 0 T, y u = y₀ + ∫ s in (0 : ℝ)..u, f (y s) := fun u hu ↦ by
      have hu0 := hres u hu
      rw [odeIntegralResidual_apply, sub_eq_zero, sub_eq_iff_eq_add'] at hu0
      exact hu0
    exact hint_deriv.hasDerivWithinAt.congr heq (heq t ht)
  · have hftc : ∫ s in (0 : ℝ)..t, f (y s) = y t - y 0 :=
      intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hy.continuousOn
        (fun x hx ↦ ((hderiv x ⟨hx.1.le, hx.2.le.trans ht.2⟩).hasDerivAt
          (Icc_mem_nhds hx.1 (hx.2.trans_le ht.2))).hasDerivWithinAt)
        (hg.intervalIntegrable 0 t)
    rw [odeIntegralResidual_apply, hftc, hy0, sub_self]

/-- Every orbit of `TauCeti.flowOfLipschitz v hv` identically annihilates `odeIntegralResidual`
for all times `t : ℝ`. -/
theorem odeIntegralResidual_flowOfLipschitz {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    (y₀ : E) (t : ℝ) :
    odeIntegralResidual v y₀ (fun s ↦ TauCeti.flowOfLipschitz v hv s y₀) t = 0 := by
  rw [odeIntegralResidual_apply, TauCeti.flowOfLipschitz_eq_add_integral hv y₀ t]
  abel

/-- For any globally Lipschitz vector field `v`, the orbit map sending `y₀` to
`fun s ↦ TauCeti.flowOfLipschitz v hv s y₀` is an exact solution operator for
`odeIntegralResidual v`. -/
theorem isExactSolutionOperator_flowOfLipschitz {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) :
    IsExactSolutionOperator (fun (y : ℝ → E) (y₀ : E) t ↦ odeIntegralResidual v y₀ y t)
      (fun y₀ s ↦ TauCeti.flowOfLipschitz v hv s y₀) := by
  intro y₀
  ext t
  exact odeIntegralResidual_flowOfLipschitz hv y₀ t

end Complete
end ODEIntegralResidual

section SolversAndResidualOrders

/-- An approximate solver `approx : F → ℝ → Y` is consistent with an exact solution operator
`A : F → Y` if `approx inst h → A inst` as `h → 0⁺` for every problem instance `inst : F`. -/
def IsConsistentSolver {F Y : Type*} [TopologicalSpace Y] (A : F → Y)
    (approx : F → ℝ → Y) : Prop :=
  ∀ inst : F, Tendsto (fun h ↦ approx inst h) (𝓝[>] 0) (𝓝 (A inst))
/-- Definitional unfolding of `IsConsistentSolver`. -/
lemma isConsistentSolver_def {F Y : Type*} [TopologicalSpace Y] (A : F → Y)
    (approx : F → ℝ → Y) :
    IsConsistentSolver A approx =
      ∀ inst : F, Tendsto (fun h ↦ approx inst h) (𝓝[>] 0) (𝓝 (A inst)) := by rfl
/-- Pointwise right-limit characterization of `IsConsistentSolver`. -/
@[grind =] lemma isConsistentSolver_iff {F Y : Type*} [TopologicalSpace Y] {A : F → Y}
    {approx : F → ℝ → Y} :
    IsConsistentSolver A approx ↔
      ∀ inst : F, Tendsto (fun h ↦ approx inst h) (𝓝[>] 0) (𝓝 (A inst)) := Iff.rfl

/-- Separation witness for `IsConsistentSolver` on any nontrivial real normed space `Y`. -/
theorem exists_isConsistentSolver_and_not {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Nontrivial Y] :
    (∃ approx : Y → ℝ → Y, IsConsistentSolver id approx) ∧
      (∃ approx : Y → ℝ → Y, ¬ IsConsistentSolver id approx) := by
  refine ⟨⟨fun y h ↦ y + h • y, fun y ↦ ?_⟩, ⟨fun _ _ ↦ 0, fun hcons ↦ ?_⟩⟩
  · have hcont : Continuous (fun h : ℝ ↦ y + h • y) := by fun_prop
    have h0 : Tendsto (fun h : ℝ ↦ y + h • y) (𝓝 0) (𝓝 (y + (0 : ℝ) • y)) :=
      hcont.continuousAt.tendsto
    simpa using h0.mono_left nhdsWithin_le_nhds
  · obtain ⟨y, hy⟩ := exists_ne (0 : Y)
    have hlim : Tendsto (fun _ : ℝ ↦ (0 : Y)) (𝓝[>] 0) (𝓝 y) := hcons y
    have hc : Tendsto (fun _ : ℝ ↦ (0 : Y)) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_const_nhds
    exact hy (tendsto_nhds_unique hlim hc)

/-- The parameterized family of approximate solvers
`𝒜(S) = { (inst, h) ↦ approx inst h θ | θ ∈ S }` indexed by `S : Set Θ`. -/
def parametricSolverSet {F Θ Y : Type*} (approx : F → ℝ → Θ → Y) (S : Set Θ) :
    Set (F → ℝ → Y) := (fun θ inst h ↦ approx inst h θ) '' S
/-- Definitional unfolding of `parametricSolverSet`. -/
lemma parametricSolverSet_def {F Θ Y : Type*} (approx : F → ℝ → Θ → Y) (S : Set Θ) :
    parametricSolverSet approx S = (fun θ inst h ↦ approx inst h θ) '' S := by rfl
/-- Membership characterization for `parametricSolverSet`. -/
@[grind =] lemma mem_parametricSolverSet_iff {F Θ Y : Type*} {approx : F → ℝ → Θ → Y}
    {S : Set Θ} {solver : F → ℝ → Y} :
    solver ∈ parametricSolverSet approx S ↔
      ∃ θ ∈ S, (fun inst h ↦ approx inst h θ) = solver := Iff.rfl

/-- An approximate solver `approx : F → ℝ → Y` achieves worst-case residual order `α` over
`S : Set F` if the residual norms `{ ‖L (approx inst h) inst‖ | inst ∈ S }` are eventually bounded
above as `h → 0⁺` and their supremum is `O(h ^ α)` on `𝓝[>] 0`. -/
def HasWorstCaseResidualOrder {F Y X : Type*} [NormedAddCommGroup X]
    (L : Y → F → X) (approx : F → ℝ → Y) (S : Set F) (α : ℝ) : Prop :=
  (∀ᶠ h in 𝓝[>] (0 : ℝ), BddAbove ((fun inst ↦ ‖L (approx inst h) inst‖) '' S)) ∧
    (fun h ↦ sSup ((fun inst ↦ ‖L (approx inst h) inst‖) '' S)) =O[𝓝[>] (0 : ℝ)]
      (fun h ↦ h ^ α)
/-- Definitional unfolding of `HasWorstCaseResidualOrder`. -/
lemma hasWorstCaseResidualOrder_def {F Y X : Type*} [NormedAddCommGroup X]
    (L : Y → F → X) (approx : F → ℝ → Y) (S : Set F) (α : ℝ) :
    HasWorstCaseResidualOrder L approx S α =
      ((∀ᶠ h in 𝓝[>] (0 : ℝ), BddAbove ((fun inst ↦ ‖L (approx inst h) inst‖) '' S)) ∧
        (fun h ↦ sSup ((fun inst ↦ ‖L (approx inst h) inst‖) '' S)) =O[𝓝[>] (0 : ℝ)]
          (fun h ↦ h ^ α)) := by rfl
/-- Characterization of `HasWorstCaseResidualOrder`. -/
@[grind =] lemma hasWorstCaseResidualOrder_iff {F Y X : Type*} [NormedAddCommGroup X]
    {L : Y → F → X} {approx : F → ℝ → Y} {S : Set F} {α : ℝ} :
    HasWorstCaseResidualOrder L approx S α ↔
      (∀ᶠ h in 𝓝[>] (0 : ℝ), BddAbove ((fun inst ↦ ‖L (approx inst h) inst‖) '' S)) ∧
        (fun h ↦ sSup ((fun inst ↦ ‖L (approx inst h) inst‖) '' S)) =O[𝓝[>] (0 : ℝ)]
          (fun h ↦ h ^ α) := Iff.rfl

/-- An approximate solver `approx : F → ℝ → Y` achieves `μ`-average residual order `α` if
`inst ↦ ‖L (approx inst h) inst‖` is eventually `μ`-integrable as `h → 0⁺` and its expectation
`∫ inst, ‖L (approx inst h) inst‖ ∂μ` is `O(h ^ α)` on `𝓝[>] 0`. -/
def HasAverageResidualOrder {F Y X : Type*} [MeasurableSpace F] [NormedAddCommGroup X]
    (L : Y → F → X) (approx : F → ℝ → Y) (μ : Measure F) (α : ℝ) : Prop :=
  (∀ᶠ h in 𝓝[>] (0 : ℝ), Integrable (fun inst ↦ ‖L (approx inst h) inst‖) μ) ∧
    (fun h ↦ ∫ inst, ‖L (approx inst h) inst‖ ∂μ) =O[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ α)
/-- Definitional unfolding of `HasAverageResidualOrder`. -/
lemma hasAverageResidualOrder_def {F Y X : Type*} [MeasurableSpace F] [NormedAddCommGroup X]
    (L : Y → F → X) (approx : F → ℝ → Y) (μ : Measure F) (α : ℝ) :
    HasAverageResidualOrder L approx μ α =
      ((∀ᶠ h in 𝓝[>] (0 : ℝ), Integrable (fun inst ↦ ‖L (approx inst h) inst‖) μ) ∧
        (fun h ↦ ∫ inst, ‖L (approx inst h) inst‖ ∂μ) =O[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ α)) := by rfl
/-- Characterization of `HasAverageResidualOrder`. -/
@[grind =] lemma hasAverageResidualOrder_iff {F Y X : Type*} [MeasurableSpace F]
    [NormedAddCommGroup X] {L : Y → F → X} {approx : F → ℝ → Y} {μ : Measure F} {α : ℝ} :
    HasAverageResidualOrder L approx μ α ↔
      (∀ᶠ h in 𝓝[>] (0 : ℝ), Integrable (fun inst ↦ ‖L (approx inst h) inst‖) μ) ∧
        (fun h ↦ ∫ inst, ‖L (approx inst h) inst‖ ∂μ) =O[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ α) := Iff.rfl

/-- Worst-case residual order `α` over `Set.univ` implies `μ`-average residual order `α` for every
probability measure `μ` on a nonempty task space `F` under eventual strong measurability of the
residual map. -/
theorem HasWorstCaseResidualOrder.hasAverageResidualOrder {F Y X : Type*}
    [MeasurableSpace F] [Nonempty F] [NormedAddCommGroup X] {L : Y → F → X}
    {approx : F → ℝ → Y} {μ : Measure F} [IsProbabilityMeasure μ] {α : ℝ}
    (hworst : HasWorstCaseResidualOrder L approx Set.univ α)
    (hmeas : ∀ᶠ h in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (fun inst ↦ L (approx inst h) inst) μ) :
    HasAverageResidualOrder L approx μ α := by
  rcases hworst with ⟨hbdd, hbigO⟩
  have hint_and_le : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      Integrable (fun inst ↦ ‖L (approx inst h) inst‖) μ ∧
        ‖∫ inst, ‖L (approx inst h) inst‖ ∂μ‖ ≤
          ‖sSup ((fun inst ↦ ‖L (approx inst h) inst‖) '' Set.univ)‖ := by
    filter_upwards [hbdd, hmeas] with h hbdd_h hmeas_h
    let M : ℝ := sSup ((fun inst ↦ ‖L (approx inst h) inst‖) '' Set.univ)
    have hle : ∀ inst : F, ‖L (approx inst h) inst‖ ≤ M := fun inst ↦
      le_csSup hbdd_h ⟨inst, Set.mem_univ inst, rfl⟩
    let ⟨inst₀⟩ := ‹Nonempty F›
    have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hle inst₀)
    have hint : Integrable (fun inst ↦ ‖L (approx inst h) inst‖) μ :=
      Integrable.of_bound hmeas_h.norm M (ae_of_all μ fun inst ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hle inst)
    refine ⟨hint, ?_⟩
    have hint_nn : 0 ≤ ∫ inst, ‖L (approx inst h) inst‖ ∂μ :=
      integral_nonneg fun inst ↦ norm_nonneg _
    have hint_le : (∫ inst, ‖L (approx inst h) inst‖ ∂μ) ≤ M := by
      calc
        (∫ inst, ‖L (approx inst h) inst‖ ∂μ) ≤ ∫ _, M ∂μ :=
          integral_mono hint (integrable_const M) hle
        _ = M := by simp
    rw [Real.norm_of_nonneg hint_nn, Real.norm_of_nonneg hM_nn]
    exact hint_le
  refine ⟨hint_and_le.mono fun _ h ↦ h.1, ?_⟩
  exact (Asymptotics.IsBigO.of_bound 1 (hint_and_le.mono fun _ h ↦ by simpa using h.2)).trans hbigO

/-- Continuous task-adapted solver `personalizedWitnessSolver a h = a + h + min |a| 1` on `ℝ`,
which achieves first-order residual accuracy at task `a = 0` while incurring bounded `O(1)` error
away from `0`. -/
def personalizedWitnessSolver (a h : ℝ) : ℝ := a + h + min |a| 1
/-- Definitional unfolding of `personalizedWitnessSolver`. -/
lemma personalizedWitnessSolver_def :
    personalizedWitnessSolver = fun a h : ℝ ↦ a + h + min |a| 1 := by rfl
/-- Evaluation formula for `personalizedWitnessSolver`. -/
@[simp, grind =] lemma personalizedWitnessSolver_apply (a h : ℝ) :
    personalizedWitnessSolver a h = a + h + min |a| 1 := by rfl

/-- Under `μ = Measure.dirac 0`, `personalizedWitnessSolver` achieves `μ`-average residual order
`1` for `L y a = y - a`. -/
theorem hasAverageResidualOrder_personalizedWitnessSolver :
    HasAverageResidualOrder (fun y a : ℝ ↦ y - a) personalizedWitnessSolver
      (Measure.dirac (0 : ℝ)) 1 := by
  refine ⟨Eventually.of_forall fun h ↦ integrable_dirac (by simp), ?_⟩
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh_pos : 0 < h := hh
  rw [integral_dirac]
  simp [Real.rpow_one, abs_of_pos hh_pos]

/-- Over `Set.univ : Set ℝ`, `personalizedWitnessSolver` fails to achieve worst-case residual
order `1` for `L y a = y - a` despite having bounded residuals for every step size `h`. -/
theorem not_hasWorstCaseResidualOrder_personalizedWitnessSolver :
    ¬ HasWorstCaseResidualOrder (fun y a : ℝ ↦ y - a) personalizedWitnessSolver Set.univ 1 := by
  rintro ⟨hbdd, hbigO⟩
  rw [Asymptotics.isBigO_iff] at hbigO
  rcases hbigO with ⟨C, hC⟩
  let δ : ℝ := 1 / (2 * max C 1)
  have hδ_pos : 0 < δ := by positivity
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      h ∈ Set.Ioo 0 δ ∧
        BddAbove ((fun a : ℝ ↦ ‖personalizedWitnessSolver a h - a‖) '' Set.univ) ∧
        ‖sSup ((fun a : ℝ ↦ ‖personalizedWitnessSolver a h - a‖) '' Set.univ)‖ ≤
          C * ‖h ^ (1 : ℝ)‖ := by
    filter_upwards [Ioo_mem_nhdsGT hδ_pos, hbdd, hC] with h h1 h2 h3 using ⟨h1, h2, h3⟩
  rcases hev.exists with ⟨h, hh_Ioo, hbdd_h, hbound_h⟩
  have h1_le : 1 ≤ ‖personalizedWitnessSolver 1 h - 1‖ := by
    have hval : personalizedWitnessSolver 1 h - 1 = h + 1 := by
      simp [personalizedWitnessSolver_apply]
      ring
    rw [hval, Real.norm_eq_abs, abs_of_pos (by linarith [hh_Ioo.1])]
    linarith [hh_Ioo.1]
  have hsup_ge : 1 ≤ sSup ((fun a : ℝ ↦ ‖personalizedWitnessSolver a h - a‖) '' Set.univ) :=
    h1_le.trans (le_csSup hbdd_h ⟨1, Set.mem_univ 1, rfl⟩)
  have hsup_le : sSup ((fun a : ℝ ↦ ‖personalizedWitnessSolver a h - a‖) '' Set.univ) ≤
      max C 1 * h := by
    have h1 := (le_abs_self _).trans hbound_h
    rw [Real.rpow_one, Real.norm_eq_abs, abs_of_pos hh_Ioo.1] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) hh_Ioo.1.le)
  have hlt_half : max C 1 * h < 1 / 2 := by
    have hm_pos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    calc
      max C 1 * h < max C 1 * δ := mul_lt_mul_of_pos_left hh_Ioo.2 hm_pos
      _ = 1 / 2 := by
        dsimp only [δ]
        field_simp [hm_pos.ne']
  linarith

/-- Sharpness and personalized-adaptation witness on the nontrivial task space `ℝ`: there exist a
probability measure `μ` on `ℝ` and a continuous solver achieving `μ`-average residual order `1`
while failing worst-case residual order `1` on `Set.univ`. -/
theorem exists_averageResidualOrder_and_not_worstCaseResidualOrder :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (approx : ℝ → ℝ → ℝ),
      HasAverageResidualOrder (fun y a : ℝ ↦ y - a) approx μ 1 ∧
        ¬ HasWorstCaseResidualOrder (fun y a : ℝ ↦ y - a) approx Set.univ 1 :=
  ⟨Measure.dirac 0, inferInstance, personalizedWitnessSolver,
    hasAverageResidualOrder_personalizedWitnessSolver,
    not_hasWorstCaseResidualOrder_personalizedWitnessSolver⟩

end SolversAndResidualOrders

/-! ### Section 2.1: Autonomous IVPs, Autonomization, Truncation Errors, and Convergence -/

section Autonomization
variable {E : Type*}

/-- Autonomous lift `autonomizeField f (τ, y) = (1, f τ y)` converting a non-autonomous vector
field `f : ℝ → E → E` into an autonomous vector field on `ℝ × E`. -/
def autonomizeField (f : ℝ → E → E) (p : ℝ × E) : ℝ × E := (1, f p.1 p.2)
/-- Definitional unfolding of `autonomizeField`. -/
lemma autonomizeField_def (f : ℝ → E → E) :
    autonomizeField f = fun p : ℝ × E ↦ (1, f p.1 p.2) := by rfl
/-- Evaluation formula for `autonomizeField`. -/
@[simp, grind =] lemma autonomizeField_apply (f : ℝ → E → E) (p : ℝ × E) :
    autonomizeField f p = (1, f p.1 p.2) := by rfl
/-- First coordinate of `autonomizeField f p`. -/
@[grind =] lemma autonomizeField_fst (f : ℝ → E → E) (p : ℝ × E) :
    (autonomizeField f p).1 = 1 := by rfl
/-- Second coordinate of `autonomizeField f p`. -/
@[grind =] lemma autonomizeField_snd (f : ℝ → E → E) (p : ℝ × E) :
    (autonomizeField f p).2 = f p.1 p.2 := by rfl

section Calculus
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Within any time set `s : Set ℝ`, `(τ, y)` solves the autonomous lifted equation driven by
`autonomizeField f` if and only if `τ' = 1` and `y' = f(τ, y)` within `s`. -/
theorem hasDerivWithinAt_autonomizeField_iff {f : ℝ → E → E} {τ : ℝ → ℝ} {y : ℝ → E}
    {s : Set ℝ} :
    (∀ t ∈ s, HasDerivWithinAt τ 1 s t ∧ HasDerivWithinAt y (f (τ t) (y t)) s t) ↔
      ∀ t ∈ s, HasDerivWithinAt (fun u ↦ (τ u, y u)) (autonomizeField f (τ t, y t)) s t := by
  refine ⟨fun h t ht ↦ (h t ht).1.prodMk (h t ht).2, fun h t ht ↦ ?_⟩
  have hp := h t ht
  exact ⟨(ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivWithinAt t hp,
    (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivWithinAt t hp⟩

/-- Global derivative equivalence for `autonomizeField f` on all of `ℝ`. -/
theorem hasDerivAt_autonomizeField_iff {f : ℝ → E → E} {τ : ℝ → ℝ} {y : ℝ → E} :
    (∀ t : ℝ, HasDerivAt τ 1 t ∧ HasDerivAt y (f (τ t) (y t)) t) ↔
      ∀ t : ℝ, HasDerivAt (fun u ↦ (τ u, y u)) (autonomizeField f (τ t, y t)) t := by
  refine ⟨fun h t ↦ (h t).1.prodMk (h t).2, fun h t ↦ ?_⟩
  have hp := h t
  exact ⟨(ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt t hp,
    (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivAt t hp⟩

/-- Any clock variable `τ : ℝ → ℝ` satisfying `τ 0 = 0` and `τ'(t) = 1` for all `t` equals the
identity `τ t = t`. -/
theorem eq_id_of_hasDerivAt_one_of_zero {τ : ℝ → ℝ} (hτ0 : τ 0 = 0)
    (hτ : ∀ t : ℝ, HasDerivAt τ 1 t) (t : ℝ) : τ t = t := by
  have hzero : ∀ s : ℝ, HasDerivAt (fun u ↦ τ u - u) 0 s := fun s ↦
    ((hτ s).fun_sub (hasDerivAt_id s)).congr_deriv (sub_self 1)
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hzero s).differentiableAt)
    (fun s ↦ (hzero s).deriv) t 0
  linarith

/-- Full initial-value equivalence between the autonomized system on `ℝ × E` with `(τ 0, y 0) =
(0, y₀)` and the non-autonomous ODE `y'(t) = f(t, y(t))`, `y(0) = y₀`. -/
theorem autonomized_ivp_iff {f : ℝ → E → E} {τ : ℝ → ℝ} {y : ℝ → E} {y₀ : E} :
    (τ 0 = 0 ∧ y 0 = y₀ ∧
        ∀ t : ℝ, HasDerivAt (fun u ↦ (τ u, y u)) (autonomizeField f (τ t, y t)) t) ↔
      (∀ t : ℝ, τ t = t) ∧ y 0 = y₀ ∧ ∀ t : ℝ, HasDerivAt y (f t (y t)) t := by
  rw [← hasDerivAt_autonomizeField_iff]
  refine ⟨fun ⟨hτ0, hy0, hderiv⟩ ↦ ?_, fun ⟨hτid, hy0, hy⟩ ↦ ?_⟩
  · have hτid : ∀ t : ℝ, τ t = t := eq_id_of_hasDerivAt_one_of_zero hτ0 (fun t ↦ (hderiv t).1)
    refine ⟨hτid, hy0, fun t ↦ ?_⟩
    have hyt := (hderiv t).2
    rwa [hτid t] at hyt
  · refine ⟨hτid 0, hy0, fun t ↦ ⟨?_, ?_⟩⟩
    · have hid : τ = id := funext hτid
      rw [hid]
      exact hasDerivAt_id t
    · rw [hτid t]
      exact hy t

end Calculus

section Lipschitz
variable [PseudoEMetricSpace E]

/-- `autonomizeField f` is `K`-Lipschitz on `ℝ × E` if and only if `Function.uncurry f` is
jointly `K`-Lipschitz in `(t, y)`, capturing both sufficiency and necessity of Lipschitz
dependence on `t`. -/
theorem lipschitzWith_autonomizeField_iff {f : ℝ → E → E} {K : ℝ≥0} :
    LipschitzWith K (autonomizeField f) ↔ LipschitzWith K (Function.uncurry f) := by
  simp [LipschitzWith, autonomizeField_apply, Prod.edist_eq]

/-- If `Function.uncurry f` is `K`-Lipschitz on `ℝ × E`, then `autonomizeField f` is
`K`-Lipschitz on `ℝ × E`. -/
theorem LipschitzWith.autonomizeField {f : ℝ → E → E} {K : ℝ≥0}
    (hf : LipschitzWith K (Function.uncurry f)) :
    LipschitzWith K (autonomizeField f) :=
  lipschitzWith_autonomizeField_iff.mpr hf

end Lipschitz
end Autonomization

end Papers.arxiv_2105_01303
