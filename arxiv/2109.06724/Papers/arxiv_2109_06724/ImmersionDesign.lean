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

public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2109_06724.ConservativePeriodicOrbits
public import Papers.arxiv_2109_06724.Defs
public import Papers.arxiv_2109_06724.ImmersionInvariance
public import Papers.arxiv_2109_06724.TargetPotentialWell
public import Papers.arxiv_2109_06724.UnderactuatedMechanical

/-!
# Constructive I&I Design, FBI Equation, and Closed-Loop Energy-Rate Identity

This module establishes the foundational Section 3 identities and I&I
verification steps **Y1–Y3** for `IIOrbitalDesign` from Romero and Yi (`arXiv:2109.06724v2`):
differential verification of `\eqref{m}` and `\eqref{pote}`, port-Hamiltonian form
`\eqref{tsyst_H}`, Fréchet calculus and the FBI immersion equation (`\eqref{beta2}`–
`\eqref{controlc}`), implicit manifold equivalence (`\eqref{impman}`), target periodic orbit
existence (**Y1**) and lifting, off-manifold error dynamics (`\eqref{fsys}`), closed-loop energy
derivative identity (`\eqref{dotH}`, `\eqref{dot_Hx}`), and the Fundamental Theorem of Calculus
Lipschitz estimate on `∇_u V_u` from `∂²V_u / ∂x₂ ∂x₁`.

## Main declarations

- `integralTarget_satisfies_deriv_on`, `integralTarget_satisfies_deriv`: ODE verification of
  `\eqref{m}` and `\eqref{pote}`.
- `IIOrbitalDesign.targetSymplecticMat_skew`, `IIOrbitalDesign.hasFDerivAt_targetHamiltonian`,
  `IIOrbitalDesign.target_hamiltonian_representation`,
  `IIOrbitalDesign.target_hamiltonian_fderiv_representation`:
  Fréchet gradient of `ℋ` and port-Hamiltonian structure `\eqref{tsyst_H}`.
- `IIOrbitalDesign.hasFDerivAt_immersionMap`, `IIOrbitalDesign.target_fbi_equation`,
  `IIOrbitalDesign.isFBISolution_target`, `IIOrbitalDesign.isImplicitManifold_target`:
  verification of **Y2** and **Y3**.
- `IIOrbitalDesign.target_periodic_orbits_in_well`, `IIOrbitalDesign.lift_target_periodic_orbit`:
  target periodic orbits (**Y1**) and lifted closed-loop periodic orbits on `ℳ`.
- `IIOrbitalDesign.closedLoop_z_dynamics`, `IIOrbitalDesign.closedLoop_energy_deriv_eq`,
  `IIOrbitalDesign.gradU_V_sub_eq_integral`, `IIOrbitalDesign.gradU_V_lipschitz_of_bound`:
  closed-loop `(z, x)` equations and energy-rate decomposition.

## Source correspondence

- Section 3, Assumptions **A2** and **A3**, and equations `\eqref{maths}`–
  `\eqref{dot_Hx}` of `arXiv:2109.06724v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_06724

open Filter Topology
open scoped Matrix

section IntegralFormulas

/-- On any open interval `(a, b)` containing `0`, the integral formulas `\eqref{m}` and
`\eqref{pote}` satisfy `0 < m(x₁)`, `m'(x₁) = -2 β(x₁) m(x₁)`, and `U'(x₁) = -ρ(x₁) m(x₁)` for
functions `β, ρ` continuous on `(a, b)`. -/
theorem integralTarget_satisfies_deriv_on {a b : ℝ} (h0 : (0 : ℝ) ∈ Set.Ioo a b)
    {β ρ : ℝ → ℝ} (hβ_cont : ContinuousOn β (Set.Ioo a b))
    (hρ_cont : ContinuousOn ρ (Set.Ioo a b)) {x₁ : ℝ} (hx₁ : x₁ ∈ Set.Ioo a b) :
    let m := fun x => Real.exp (-2 * ∫ s in (0 : ℝ)..x, β s)
    let U := fun x => -∫ s in (0 : ℝ)..x, ρ s * m s
    0 < m x₁ ∧ HasDerivAt m (-2 * β x₁ * m x₁) x₁ ∧ HasDerivAt U (-ρ x₁ * m x₁) x₁ := by
  intro m U
  have hIoo_mem : Set.Ioo a b ∈ 𝓝 x₁ := isOpen_Ioo.mem_nhds hx₁
  have hsub : Set.uIcc (0 : ℝ) x₁ ⊆ Set.Ioo a b := fun y hy =>
    ⟨lt_of_lt_of_le (lt_min h0.1 hx₁.1) hy.1, lt_of_le_of_lt hy.2 (max_lt h0.2 hx₁.2)⟩
  have hβ_int : IntervalIntegrable β MeasureTheory.volume 0 x₁ :=
    (hβ_cont.mono hsub).intervalIntegrable
  have hβ_at : ContinuousAt β x₁ := (hβ_cont x₁ hx₁).continuousAt hIoo_mem
  have hint_β : HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, β s) (β x₁) x₁ :=
    intervalIntegral.integral_hasDerivAt_right hβ_int
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hβ_cont x₁ hx₁) hβ_at
  have hm_deriv : HasDerivAt m (-2 * β x₁ * m x₁) x₁ := by
    have hmul : HasDerivAt (fun x => -2 * ∫ s in (0 : ℝ)..x, β s) (-2 * β x₁) x₁ :=
      hint_β.const_mul (-2)
    convert hmul.exp using 1
    dsimp [m]
    ring
  have hm_contOn : ContinuousOn m (Set.Ioo a b) := by
    intro y hy
    have hsub_y : Set.uIcc (0 : ℝ) y ⊆ Set.Ioo a b := fun w hw =>
      ⟨lt_of_lt_of_le (lt_min h0.1 hy.1) hw.1, lt_of_le_of_lt hw.2 (max_lt h0.2 hy.2)⟩
    have hβ_inty : IntervalIntegrable β MeasureTheory.volume 0 y :=
      (hβ_cont.mono hsub_y).intervalIntegrable
    have hβ_aty : ContinuousAt β y := (hβ_cont y hy).continuousAt (isOpen_Ioo.mem_nhds hy)
    have hdy := intervalIntegral.integral_hasDerivAt_right hβ_inty
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hβ_cont y hy) hβ_aty
    have hmy : HasDerivAt m (-2 * β y * m y) y := by
      convert (hdy.const_mul (-2)).exp using 1
      dsimp [m]; ring
    exact hmy.continuousAt.continuousWithinAt
  have hprod_contOn : ContinuousOn (fun s => ρ s * m s) (Set.Ioo a b) :=
    hρ_cont.mul hm_contOn
  have hprod_int : IntervalIntegrable (fun s => ρ s * m s) MeasureTheory.volume 0 x₁ :=
    (hprod_contOn.mono hsub).intervalIntegrable
  have hprod_at : ContinuousAt (fun s => ρ s * m s) x₁ :=
    (hprod_contOn x₁ hx₁).continuousAt hIoo_mem
  have hint_U : HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, ρ s * m s) (ρ x₁ * m x₁) x₁ :=
    intervalIntegral.integral_hasDerivAt_right hprod_int
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hprod_contOn x₁ hx₁)
      hprod_at
  have hU_deriv : HasDerivAt U (-ρ x₁ * m x₁) x₁ := by
    convert hint_U.fun_neg using 1
    ring
  exact ⟨Real.exp_pos _, hm_deriv, hU_deriv⟩

/-- Global continuous version of `integralTarget_satisfies_deriv_on` for `\eqref{m}` and
`\eqref{pote}`. -/
theorem integralTarget_satisfies_deriv {β ρ : ℝ → ℝ}
    (hβ_cont : Continuous β) (hρ_cont : Continuous ρ) (x₁ : ℝ) :
    let m := fun x => Real.exp (-2 * ∫ s in (0 : ℝ)..x, β s)
    let U := fun x => -∫ s in (0 : ℝ)..x, ρ s * m s
    0 < m x₁ ∧ HasDerivAt m (-2 * β x₁ * m x₁) x₁ ∧ HasDerivAt U (-ρ x₁ * m x₁) x₁ := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (min (0 : ℝ) x₁ - 1) (max (0 : ℝ) x₁ + 1) :=
    ⟨by linarith [min_le_left (0 : ℝ) x₁], by linarith [le_max_left (0 : ℝ) x₁]⟩
  have hx : x₁ ∈ Set.Ioo (min (0 : ℝ) x₁ - 1) (max (0 : ℝ) x₁ + 1) :=
    ⟨by linarith [min_le_right (0 : ℝ) x₁], by linarith [le_max_right (0 : ℝ) x₁]⟩
  exact integralTarget_satisfies_deriv_on h0 hβ_cont.continuousOn hρ_cont.continuousOn hx

end IntegralFormulas

namespace IIOrbitalDesign

variable {sys : Underactuated2DOFSystem} (design : IIOrbitalDesign sys)

section AlgebraicAndHamiltonian

/-- Equivalence `𝔰(x₁) = m_{uu}(x₁) + m_{au}(x₁) 𝒦'(x₁)` from **A3(a)** (`\eqref{maths}`). -/
theorem s_eq_muu_add_mau_mul_dK {x₁ : ℝ} (hx₁ : x₁ ∈ design.dom) :
    design.s_fn x₁ = sys.m_uu x₁ + sys.m_au x₁ * design.dK_fn x₁ := by
  have hmau : sys.m_au x₁ ≠ 0 := design.m_au_ne_zero x₁ hx₁
  rw [design.dK_eq x₁ hx₁]
  field_simp [hmau]
  ring

/-- Algebraic equivalence `u(x) = v(x, φ(x))` between `\eqref{controlu}` and `\eqref{controlv}`. -/
theorem orbitalController_eq_augmentedControl (γ₁ γ₂ : ℝ) (x : StateVec 4) :
    design.orbitalController γ₁ γ₂ x =
      design.augmentedControl γ₁ γ₂ x (design.manifoldMap x) := by
  rw [orbitalController_def, augmentedControl_def]
  ring

/-- Vector-valued wrapper `StateVec 4 → StateVec 2 → StateVec 1` of `augmentedControl` for
embedding into `ImmersionInvariance.lean`. -/
noncomputable def augmentedControlVec (γ₁ γ₂ : ℝ) (x : StateVec 4) (z : StateVec 2) :
    StateVec 1 :=
  (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ => design.augmentedControl γ₁ γ₂ x z

@[simp]
theorem augmentedControlVec_apply (γ₁ γ₂ : ℝ) (x : StateVec 4) (z : StateVec 2) (i : Fin 1) :
    design.augmentedControlVec γ₁ γ₂ x z i = design.augmentedControl γ₁ γ₂ x z := by rfl

/-- Exact match between `closedLoopField` and `closedLoopVectorField`. -/
theorem closedLoopField_eq_closedLoopVectorField (γ₁ γ₂ : ℝ) (x : StateVec 4) :
    design.closedLoopField γ₁ γ₂ x =
      closedLoopVectorField sys.preFeedbackDrift sys.preFeedbackInputMat
        (design.augmentedControlVec γ₁ γ₂) design.manifoldMap x := by
  rw [closedLoopField_def, closedLoopVectorField_apply,
    sys.mulVecState_preFeedbackInputMat x
      (design.augmentedControlVec γ₁ γ₂ x (design.manifoldMap x)),
    augmentedControlVec_apply, design.orbitalController_eq_augmentedControl]

/-- Skew-symmetry `J(ξ)ᵀ = -J(ξ)` of the target interconnection matrix `\eqref{tsyst_H}`. -/
theorem targetSymplecticMat_skew (ξ : StateVec 2) :
    (design.targetSymplecticMat ξ)ᵀ = -design.targetSymplecticMat ξ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Equivalence `targetVectorField = conservativeTargetVF rho beta`. -/
theorem targetVectorField_eq_conservativeTargetVF :
    design.targetVectorField = conservativeTargetVF design.rho design.beta := by
  ext ξ i
  fin_cases i <;> simp [conservativeTargetVF_apply_0, conservativeTargetVF_apply_1]

/-- Equivalence `targetHamiltonian ξ = targetHamiltonianVal m U (ξ 0) (ξ 1)`. -/
theorem targetHamiltonian_eq_val (ξ : StateVec 2) :
    design.targetHamiltonian ξ = targetHamiltonianVal design.m_fn design.U_fn (ξ 0) (ξ 1) := by
  rw [targetHamiltonian_def, targetHamiltonianVal_def]

/-- Exact Fréchet gradient of the target Hamiltonian `ℋ(ξ) = ½ m(ξ₁) ξ₂² + U(ξ₁)` on `dom`. -/
theorem hasFDerivAt_targetHamiltonian {ξ : StateVec 2} (hdom : ξ 0 ∈ design.dom) :
    HasFDerivAt design.targetHamiltonian
      (innerSL ℝ (statePt2
        (-design.m_fn (ξ 0) * (design.beta (ξ 0) * (ξ 1) ^ 2 + design.rho (ξ 0)))
        (design.m_fn (ξ 0) * ξ 1))) ξ := by
  have hp0 : HasFDerivAt (fun η : StateVec 2 => η 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ξ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hp1 : HasFDerivAt (fun η : StateVec 2 => η 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ξ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hm0 : HasDerivAt design.m_fn (-2 * design.beta (ξ 0) * design.m_fn (ξ 0)) (ξ 0) := by
    rw [beta_def]; exact design.hasDerivAt_m (ξ 0) hdom
  have hU0 : HasDerivAt design.U_fn (-design.rho (ξ 0) * design.m_fn (ξ 0)) (ξ 0) := by
    rw [rho_def, neg_neg]; exact design.hasDerivAt_U (ξ 0) hdom
  have hm : HasFDerivAt (fun η : StateVec 2 => design.m_fn (η 0))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (-2 * design.beta (ξ 0) * design.m_fn (ξ 0))).comp
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) ξ :=
    hm0.hasFDerivAt.comp ξ hp0
  have hU : HasFDerivAt (fun η : StateVec 2 => design.U_fn (η 0))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (-design.rho (ξ 0) * design.m_fn (ξ 0))).comp
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) ξ :=
    hU0.hasFDerivAt.comp ξ hp0
  have hfull := ((hm.const_mul (1 / 2 : ℝ)).mul (hp1.mul hp1)).add hU
  have heq : design.targetHamiltonian =
      fun η : StateVec 2 => (1 / 2 : ℝ) * design.m_fn (η 0) * (η 1 * η 1) + design.U_fn (η 0) := by
    ext η
    rw [targetHamiltonian_def, sq]
  rw [heq]
  refine hfull.congr_fderiv ?_
  ext v
  simp [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- Exact port-Hamiltonian representation `α(ξ) = J(ξ) ∇ℋ(ξ)` of the target system
(`\eqref{tsyst_H}`, lines 592–605) on `dom`. -/
theorem target_hamiltonian_representation {ξ : StateVec 2} (hdom : ξ 0 ∈ design.dom) :
    let gradH : StateVec 2 := statePt2
      (-design.m_fn (ξ 0) * (design.beta (ξ 0) * (ξ 1) ^ 2 + design.rho (ξ 0)))
      (design.m_fn (ξ 0) * ξ 1)
    design.targetVectorField ξ = mulVecState (design.targetSymplecticMat ξ) gradH := by
  intro gradH
  have hm_ne : design.m_fn (ξ 0) ≠ 0 := (design.m_pos (ξ 0) hdom).ne'
  ext i
  fin_cases i
  · simp [mulVecState_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, gradH]
    field_simp [hm_ne]
  · simp [mulVecState_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, gradH]
    field_simp [hm_ne]
    ring

/-- Fréchet-gradient port-Hamiltonian representation `α(ξ) = J(ξ) ∇ℋ(ξ)` of the target system
on `dom`, pairing the true Fréchet gradient of `ℋ` with the skew-symmetric interconnection
matrix `J(ξ)`. -/
theorem target_hamiltonian_fderiv_representation {ξ : StateVec 2} (hdom : ξ 0 ∈ design.dom) :
    ∃ gradH : StateVec 2,
      HasFDerivAt design.targetHamiltonian (innerSL ℝ gradH) ξ ∧
      design.targetVectorField ξ = mulVecState (design.targetSymplecticMat ξ) gradH :=
  ⟨statePt2
      (-design.m_fn (ξ 0) * (design.beta (ξ 0) * (ξ 1) ^ 2 + design.rho (ξ 0)))
      (design.m_fn (ξ 0) * ξ 1),
    design.hasFDerivAt_targetHamiltonian hdom,
    design.target_hamiltonian_representation hdom⟩

/-- Conservation of target energy `dℋ(ξ(t))/dt = 0` along trajectories of `\eqref{tsys}`. -/
theorem targetHamiltonian_const_along_target {ξ : ℝ → StateVec 2} {t : ℝ}
    (hdom : ξ t 0 ∈ design.dom)
    (hξ : HasDerivAt ξ (design.targetVectorField (ξ t)) t) :
    HasDerivAt (fun s => design.targetHamiltonian (ξ s)) 0 t := by
  have h0 : HasDerivAt (fun s => ξ s 0) (ξ t 1) t := by
    simpa [targetVectorField_apply_0] using (hasDerivAt_stateVec_iff.mp hξ) 0
  have h1 : HasDerivAt (fun s => ξ s 1)
      (design.rho (ξ t 0) + design.beta (ξ t 0) * (ξ t 1) ^ 2) t := by
    simpa [targetVectorField_apply_1] using (hasDerivAt_stateVec_iff.mp hξ) 1
  have hm : HasDerivAt design.m_fn (-2 * design.beta (ξ t 0) * design.m_fn (ξ t 0)) (ξ t 0) := by
    rw [beta_def]; exact design.hasDerivAt_m (ξ t 0) hdom
  have hU : HasDerivAt design.U_fn (-design.rho (ξ t 0) * design.m_fn (ξ t 0)) (ξ t 0) := by
    rw [rho_def, neg_neg]; exact design.hasDerivAt_U (ξ t 0) hdom
  convert conservative_1dof_energy_const (m := design.m_fn) (U := design.U_fn)
    (rho := design.rho) (beta := design.beta)
    (ξ₁ := fun s => ξ s 0) (ξ₂ := fun s => ξ s 1) hm hU h0 h1 using 1
  ext s; exact design.targetHamiltonian_eq_val (ξ s)

end AlgebraicAndHamiltonian

section ImmersionAndManifold

/-- Linear map representing the Fréchet derivative `Dπ(ξ) : ℝ² →L[ℝ] ℝ⁴` of the immersion. -/
noncomputable def immersionFDerivFun (ξ : StateVec 2) : StateVec 2 →L[ℝ] StateVec 4 :=
  ((EuclideanSpace.equiv (Fin 4) ℝ).symm : (Fin 4 → ℝ) →L[ℝ] StateVec 4).comp
    (ContinuousLinearMap.pi fun i : Fin 4 =>
      match i with
      | 0 => EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
      | 1 => design.dK_fn (ξ 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
      | 2 => EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
      | 3 => (ξ 1 * design.d2K_fn (ξ 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          design.dK_fn (ξ 0) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))

/-- Explicit Fréchet derivative of `π(ξ)` on `{ξ | ξ 0 ∈ dom}`. -/
theorem hasFDerivAt_immersionMap {ξ : StateVec 2} (hdom : ξ 0 ∈ design.dom) :
    HasFDerivAt design.immersionMap (design.immersionFDerivFun ξ) ξ := by
  have hp0 : HasFDerivAt (fun η : StateVec 2 => η 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ξ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hp1 : HasFDerivAt (fun η : StateVec 2 => η 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ξ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hK : HasFDerivAt (fun η : StateVec 2 => design.K_fn (η 0))
      (design.dK_fn (ξ 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ξ := by
    refine ((design.hasDerivAt_K (ξ 0) hdom).hasFDerivAt.comp ξ hp0).congr_fderiv ?_
    ext v; simp; ring
  have hdK : HasFDerivAt (fun η : StateVec 2 => design.dK_fn (η 0))
      (design.d2K_fn (ξ 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ξ := by
    refine ((design.hasDerivAt_dK (ξ 0) hdom).hasFDerivAt.comp ξ hp0).congr_fderiv ?_
    ext v; simp; ring
  have hprod : HasFDerivAt (fun η : StateVec 2 => design.dK_fn (η 0) * η 1)
      ((ξ 1 * design.d2K_fn (ξ 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        design.dK_fn (ξ 0) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ξ := by
    refine (hdK.mul hp1).congr_fderiv ?_
    ext v
    simp
    ring
  have hpi : HasFDerivAt (fun η : StateVec 2 => fun i : Fin 4 => design.immersionMap η i)
      (ContinuousLinearMap.pi fun i : Fin 4 =>
        match i with
        | 0 => EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
        | 1 => design.dK_fn (ξ 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
        | 2 => EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
        | 3 => (ξ 1 * design.d2K_fn (ξ 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
            design.dK_fn (ξ 0) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ξ := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · convert hp0 using 1
      ext η; simp [immersionMap_apply_0]
    · convert hK using 1
      ext η; simp [immersionMap_apply_1]
    · convert hp1 using 1
      ext η; simp [immersionMap_apply_2]
    · convert hprod using 1
      ext η; simp [immersionMap_apply_3]
  have heq : design.immersionMap =
      (fun η : StateVec 2 =>
        (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun i => design.immersionMap η i)) := by
    ext η i; rfl
  rw [heq]
  exact ((EuclideanSpace.equiv (Fin 4) ℝ).symm : (Fin 4 → ℝ) →L[ℝ] StateVec 4).hasFDerivAt.comp
    ξ hpi

/-- Differentiability of `π` at every point with `ξ 0 ∈ dom`. -/
theorem differentiableAt_immersionMap {ξ : StateVec 2} (hdom : ξ 0 ∈ design.dom) :
    DifferentiableAt ℝ design.immersionMap ξ :=
  (design.hasFDerivAt_immersionMap hdom).differentiableAt

/-- Evaluation of `Dπ(ξ) α(ξ)` for `ξ 0 ∈ dom`. -/
theorem fderiv_immersionMap_targetVectorField {ξ : StateVec 2} (hdom : ξ 0 ∈ design.dom) :
    fderiv ℝ design.immersionMap ξ (design.targetVectorField ξ) =
      (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i =>
        match i with
        | 0 => ξ 1
        | 1 => design.dK_fn (ξ 0) * ξ 1
        | 2 => design.rho (ξ 0) + design.beta (ξ 0) * (ξ 1) ^ 2
        | 3 => design.d2K_fn (ξ 0) * (ξ 1) ^ 2 +
            design.dK_fn (ξ 0) * (design.rho (ξ 0) + design.beta (ξ 0) * (ξ 1) ^ 2) := by
  rw [(design.hasFDerivAt_immersionMap hdom).fderiv]
  ext i
  fin_cases i
  · change design.targetVectorField ξ 0 = ξ 1
    exact design.targetVectorField_apply_0 ξ
  · change (design.dK_fn (ξ 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
      (design.targetVectorField ξ) = design.dK_fn (ξ 0) * ξ 1
    simp [smul_eq_mul]
  · change design.targetVectorField ξ 1 = design.rho (ξ 0) + design.beta (ξ 0) * (ξ 1) ^ 2
    exact design.targetVectorField_apply_1 ξ
  · change ((ξ 1 * design.d2K_fn (ξ 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        design.dK_fn (ξ 0) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
      (design.targetVectorField ξ) =
      design.d2K_fn (ξ 0) * (ξ 1) ^ 2 +
        design.dK_fn (ξ 0) * (design.rho (ξ 0) + design.beta (ξ 0) * (ξ 1) ^ 2)
    simp only [add_apply, smul_apply, smul_eq_mul]
    change (ξ 1 * design.d2K_fn (ξ 0)) * design.targetVectorField ξ 0 +
      design.dK_fn (ξ 0) * design.targetVectorField ξ 1 = _
    rw [targetVectorField_apply_0, targetVectorField_apply_1]
    ring

/-- Differentiability of `φ` at every point with `x 0 ∈ dom`. -/
theorem differentiableAt_manifoldMap {x : StateVec 4} (hdom : x 0 ∈ design.dom) :
    DifferentiableAt ℝ design.manifoldMap x := by
  have hp0 : DifferentiableAt ℝ (fun y : StateVec 4 => y 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).differentiableAt
  have hp1 : DifferentiableAt ℝ (fun y : StateVec 4 => y 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).differentiableAt
  have hp2 : DifferentiableAt ℝ (fun y : StateVec 4 => y 2) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).differentiableAt
  have hp3 : DifferentiableAt ℝ (fun y : StateVec 4 => y 3) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).differentiableAt
  have hK : DifferentiableAt ℝ (fun y : StateVec 4 => design.K_fn (y 0)) x :=
    (design.hasDerivAt_K (x 0) hdom).differentiableAt.comp x hp0
  have hdK : DifferentiableAt ℝ (fun y : StateVec 4 => design.dK_fn (y 0)) x :=
    (design.hasDerivAt_dK (x 0) hdom).differentiableAt.comp x hp0
  have hpi :
      DifferentiableAt ℝ (fun y : StateVec 4 => fun i : Fin 2 => design.manifoldMap y i) x := by
    rw [differentiableAt_pi]
    intro i
    fin_cases i
    · convert hp1.sub hK using 1
      ext y; simp [manifoldMap_apply_0]
    · convert hp3.sub (hdK.mul hp2) using 1
      ext y; simp [manifoldMap_apply_1]
  have heq : design.manifoldMap =
      (fun y : StateVec 4 =>
        (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i => design.manifoldMap y i)) := by
    ext y i; rfl
  rw [heq]
  exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) →L[ℝ] StateVec 2).differentiableAt.comp
    x hpi

/-- Continuity of `φ` on `{x : StateVec 4 | x 0 ∈ dom}`. -/
theorem continuousOn_manifoldMap :
    ContinuousOn design.manifoldMap {x : StateVec 4 | x 0 ∈ design.dom} := fun _ hx =>
  (design.differentiableAt_manifoldMap hx).continuousAt.continuousWithinAt

/-- Global continuity of `φ` when `dom = Set.univ`. -/
theorem continuous_manifoldMap (hdom_univ : design.dom = Set.univ) :
    Continuous design.manifoldMap := by
  rw [continuous_iff_continuousAt]
  intro x
  exact (design.differentiableAt_manifoldMap (by rw [hdom_univ]; trivial)).continuousAt

/-- Verification of the FBI immersion PDE (**Y2**, `\eqref{beta2}`–`\eqref{controlc}`),
canonical boundary control `canonicalImmersionControl = immersionBoundaryControl`, and boundary
constraint `v(π(ξ), 0) = c(π(ξ))` (`\eqref{concon}`) for `ξ 0 ∈ dom`. -/
theorem target_fbi_equation (γ₁ γ₂ : ℝ) {ξ : StateVec 2} (hdom : ξ 0 ∈ design.dom) :
    sys.annihilatorMap (design.immersionMap ξ)
        (fbiResidual sys.preFeedbackDrift design.targetVectorField design.immersionMap ξ) = 0 ∧
      sys.preFeedbackDrift (design.immersionMap ξ) +
        design.immersionBoundaryControl ξ •
          sys.preFeedbackInputVec (design.immersionMap ξ) =
        fderiv ℝ design.immersionMap ξ (design.targetVectorField ξ) ∧
      design.augmentedControl γ₁ γ₂ (design.immersionMap ξ) 0 =
        design.immersionBoundaryControl ξ ∧
      canonicalImmersionControl sys.preFeedbackDrift sys.preFeedbackInputMat
          design.targetVectorField design.immersionMap ξ 0 =
        design.immersionBoundaryControl ξ := by
  have hmu : sys.m_uu (ξ 0) ≠ 0 := (sys.m_uu_pos (ξ 0)).ne'
  have hs : design.s_fn (ξ 0) ≠ 0 := design.s_ne_zero (ξ 0) hdom
  have hs_eq : design.s_fn (ξ 0) = sys.m_uu (ξ 0) + sys.m_au (ξ 0) * design.dK_fn (ξ 0) :=
    design.s_eq_muu_add_mau_mul_dK hdom
  have hs' : sys.m_uu (ξ 0) + sys.m_au (ξ 0) * design.dK_fn (ξ 0) ≠ 0 := hs_eq ▸ hs
  have hfd := design.fderiv_immersionMap_targetVectorField hdom
  have hfbi0 :
      fbiResidual sys.preFeedbackDrift design.targetVectorField design.immersionMap ξ 0 = 0 := by
    rw [fbiResidual_def, hfd]; simp
  have hfbi1 :
      fbiResidual sys.preFeedbackDrift design.targetVectorField design.immersionMap ξ 1 = 0 := by
    rw [fbiResidual_def, hfd]; simp
  have hfbi23 :
      fbiResidual sys.preFeedbackDrift design.targetVectorField design.immersionMap ξ 2 +
        (sys.m_au (design.immersionMap ξ 0) / sys.m_uu (design.immersionMap ξ 0)) *
          fbiResidual sys.preFeedbackDrift design.targetVectorField
            design.immersionMap ξ 3 = 0 := by
    rw [fbiResidual_def, hfd, PiLp.sub_apply, PiLp.sub_apply]
    simp only [immersionMap_apply_0, immersionMap_apply_1, immersionMap_apply_2,
      immersionMap_apply_3, Underactuated2DOFSystem.preFeedbackDrift_apply_2,
      Underactuated2DOFSystem.preFeedbackDrift_apply_3, WithLp.equiv_symm_apply, zero_sub]
    rw [beta_def, rho_def]
    field_simp [hmu, hs]
    rw [hs_eq]
    ring
  have hfbi : sys.annihilatorMap (design.immersionMap ξ)
      (fbiResidual sys.preFeedbackDrift design.targetVectorField design.immersionMap ξ) = 0 := by
    ext i
    fin_cases i
    · simpa using hfbi0
    · simpa using hfbi1
    · simpa using hfbi23
  have hcan_eq_imb :
      sys.preFeedbackDrift (design.immersionMap ξ) +
        design.immersionBoundaryControl ξ • sys.preFeedbackInputVec (design.immersionMap ξ) =
      fderiv ℝ design.immersionMap ξ (design.targetVectorField ξ) := by
    rw [hfd]
    ext i
    fin_cases i
    · simp
    · simp
    · change sys.preFeedbackDrift (design.immersionMap ξ) 2 +
        design.immersionBoundaryControl ξ * sys.preFeedbackInputVec (design.immersionMap ξ) 2 =
        design.rho (ξ 0) + design.beta (ξ 0) * (ξ 1) ^ 2
      rw [sys.preFeedbackDrift_apply_2, sys.preFeedbackInputVec_apply_2,
        immersionMap_apply_0, immersionMap_apply_1, immersionMap_apply_2, immersionMap_apply_3,
        immersionBoundaryControl_def, beta_def, rho_def]
      field_simp [hmu, hs]
      rw [hs_eq]
      ring
    · change sys.preFeedbackDrift (design.immersionMap ξ) 3 +
        design.immersionBoundaryControl ξ * sys.preFeedbackInputVec (design.immersionMap ξ) 3 =
        design.d2K_fn (ξ 0) * (ξ 1) ^ 2 +
          design.dK_fn (ξ 0) * (design.rho (ξ 0) + design.beta (ξ 0) * (ξ 1) ^ 2)
      rw [sys.preFeedbackDrift_apply_3, sys.preFeedbackInputVec_apply_3,
        immersionBoundaryControl_def, beta_def, rho_def]
      field_simp [hs]
      rw [hs_eq]
      ring
  have hcon_eq :
      design.augmentedControl γ₁ γ₂ (design.immersionMap ξ) 0 =
        design.immersionBoundaryControl ξ := by
    rw [augmentedControl_def, immersionBoundaryControl_def]
    simp only [immersionMap_apply_0, immersionMap_apply_1, immersionMap_apply_2,
      immersionMap_apply_3, PiLp.zero_apply, mul_zero, add_zero, zero_div, sub_zero]
    ring
  have hcanon :
      canonicalImmersionControl sys.preFeedbackDrift sys.preFeedbackInputMat
        design.targetVectorField design.immersionMap ξ 0 = design.immersionBoundaryControl ξ := by
    have hcancel := fbi_cancel_by_canonicalImmersionControl hfbi
      (sys.ker_annihilatorMap_le_range_inputMat (design.immersionMap ξ))
      (sys.gram_inputMat_isUnit (design.immersionMap ξ))
    rw [sys.mulVecState_preFeedbackInputMat] at hcancel
    have hdiff : (canonicalImmersionControl sys.preFeedbackDrift sys.preFeedbackInputMat
        design.targetVectorField design.immersionMap ξ 0 -
        design.immersionBoundaryControl ξ) •
        sys.preFeedbackInputVec (design.immersionMap ξ) = 0 := by
      rw [sub_smul]
      have heq1 : sys.preFeedbackDrift (design.immersionMap ξ) +
          canonicalImmersionControl sys.preFeedbackDrift sys.preFeedbackInputMat
            design.targetVectorField design.immersionMap ξ 0 •
            sys.preFeedbackInputVec (design.immersionMap ξ) =
          sys.preFeedbackDrift (design.immersionMap ξ) +
            design.immersionBoundaryControl ξ •
              sys.preFeedbackInputVec (design.immersionMap ξ) := hcancel.trans hcan_eq_imb.symm
      exact sub_eq_zero.mpr (add_left_cancel heq1)
    have h3 := congrArg (fun w : StateVec 4 => w 3) hdiff
    simp only [PiLp.smul_apply, smul_eq_mul, Underactuated2DOFSystem.preFeedbackInputVec_apply_3,
      mul_one, PiLp.zero_apply] at h3
    exact sub_eq_zero.mp h3
  exact ⟨hfbi, hcan_eq_imb, hcon_eq, hcanon⟩

/-- Global FBI property (**Y2**) when `dom = Set.univ`. -/
theorem isFBISolution_target (hdom_univ : design.dom = Set.univ) :
    IsFBISolution sys.preFeedbackDrift sys.annihilatorMap
      design.targetVectorField design.immersionMap := by
  rw [isFBISolution_iff]
  intro ξ
  exact (design.target_fbi_equation 0 0 (by rw [hdom_univ]; trivial)).1

/-- Implicit manifold property (**Y3**, `\eqref{impman}`): `φ(x) = 0 ↔ x ∈ range π`. -/
theorem manifoldMap_eq_zero_iff (x : StateVec 4) :
    design.manifoldMap x = 0 ↔ x ∈ Set.range design.immersionMap := by
  constructor
  · intro hφ
    have h0 : x 1 - design.K_fn (x 0) = 0 := by
      simpa [manifoldMap_apply_0] using congrArg (fun w : StateVec 2 => w 0) hφ
    have h1 : x 3 - design.dK_fn (x 0) * x 2 = 0 := by
      simpa [manifoldMap_apply_1] using congrArg (fun w : StateVec 2 => w 1) hφ
    refine ⟨statePt2 (x 0) (x 2), ?_⟩
    ext i
    fin_cases i
    · simp
    · simp [sub_eq_zero.mp h0]
    · simp
    · simp [sub_eq_zero.mp h1]
  · rintro ⟨ξ, rfl⟩
    ext i
    fin_cases i <;> simp

/-- `IsImplicitManifold` formulation of `\eqref{impman}` (**Y3**). -/
theorem isImplicitManifold_target :
    IsImplicitManifold design.immersionMap design.manifoldMap := by
  rw [isImplicitManifold_iff]
  ext x
  exact design.manifoldMap_eq_zero_iff x

/-- Injectivity of the immersion `π(ξ)`. -/
theorem immersionMap_injective : Function.Injective design.immersionMap := by
  intro ξ η h
  have h0 : ξ 0 = η 0 := by simpa using congrArg (fun w : StateVec 4 => w 0) h
  have h1 : ξ 1 = η 1 := by simpa using congrArg (fun w : StateVec 4 => w 2) h
  ext i
  fin_cases i <;> assumption

end ImmersionAndManifold

section PeriodicOrbitsAndLifting

/-- Verification of **Y1**: for any point `ξ₀` in the potential well with
`ξ₀₁ ∈ [a_min, b_min]` and `ℋ(ξ₀) ∈ (U(ξ₁*), min(U(a_min), U(b_min)))`, the target system
`\eqref{tsys}` has a non-trivial periodic orbit `X` through `X(0) = ξ₀` staying inside
`(a_min, b_min) × ℝ ⊆ dom × ℝ`. -/
theorem target_periodic_orbits_in_well {ξ₀ : StateVec 2}
    (hξ₀_Icc : ξ₀ 0 ∈ Set.Icc design.a_min design.b_min)
    (hc : design.targetHamiltonian ξ₀ ∈
      Set.Ioo (design.U_fn design.ξ₁_star)
        (min (design.U_fn design.a_min) (design.U_fn design.b_min))) :
    ∃ (X : ℝ → StateVec 2) (T : ℝ),
      X 0 = ξ₀ ∧
      IsNonTrivialPeriodicOrbit design.targetVectorField X T ∧
      (∀ t : ℝ, X t 0 ∈ Set.Ioo design.a_min design.b_min) ∧
      (∀ t : ℝ, X t 0 ∈ design.dom) ∧
      (∀ t : ℝ, design.targetHamiltonian (X t) = design.targetHamiltonian ξ₀) := by
  have hm_deriv : ∀ x ∈ design.dom,
      HasDerivAt design.m_fn (-2 * design.beta x * design.m_fn x) x := fun x hx => by
    rw [beta_def]; exact design.hasDerivAt_m x hx
  have hU_deriv : ∀ x ∈ design.dom,
      HasDerivAt design.U_fn (-design.rho x * design.m_fn x) x := fun x hx => by
    rw [rho_def, neg_neg]; exact design.hasDerivAt_U x hx
  have hρ_c1 : ContDiffOn ℝ 1 design.rho design.dom := by
    have heq : design.rho = fun x₁ => -(sys.gradU_V x₁ (design.K_fn x₁) / design.s_fn x₁) := by
      ext x₁; exact design.rho_def x₁
    rw [heq]; exact design.contDiff_rho
  have hβ_c1 : ContDiffOn ℝ 1 design.beta design.dom := by
    have heq : design.beta = fun x₁ => -((sys.c_bar_u x₁ * (design.dK_fn x₁) ^ 2 + sys.c_a x₁ +
        sys.m_au x₁ * design.d2K_fn x₁) / design.s_fn x₁) := by
      ext x₁; exact design.beta_def x₁
    rw [heq]; exact design.contDiff_beta
  have hU_neg : ∀ x ∈ Set.Ioo design.a_min design.ξ₁_star, -design.rho x * design.m_fn x < 0 := by
    intro x hx; rw [rho_def, neg_neg]; exact design.U_deriv_neg_left x hx
  have hU_pos : ∀ x ∈ Set.Ioo design.ξ₁_star design.b_min, 0 < -design.rho x * design.m_fn x := by
    intro x hx; rw [rho_def, neg_neg]; exact design.U_deriv_pos_right x hx
  rw [targetHamiltonian_eq_val] at hc
  obtain ⟨X, T, hX0, hX_per, hX_Ioo, _, _, hX_H⟩ := conservative_1dof_periodic_orbit_through
    design.dom_open design.Icc_sub_dom design.a_min_lt design.lt_b_min design.m_pos
    hm_deriv hU_deriv hρ_c1 hβ_c1 hU_neg hU_pos hξ₀_Icc hc
  refine ⟨X, T, hX0, ?_, hX_Ioo,
    fun t => design.Icc_sub_dom ⟨(hX_Ioo t).1.le, (hX_Ioo t).2.le⟩, ?_⟩
  · rwa [targetVectorField_eq_conservativeTargetVF]
  · intro t
    rw [design.targetHamiltonian_eq_val, design.targetHamiltonian_eq_val]
    exact hX_H t

/-- Lifting any non-trivial periodic orbit `X` of `targetVectorField` staying in `dom` along `π`
produces a non-trivial periodic orbit `π ∘ X` of the closed-loop system `closedLoopField γ₁ γ₂`
lying on `ℳ = {x | φ(x) = 0}`. Works for arbitrary open `dom`. -/
theorem lift_target_periodic_orbit (γ₁ γ₂ : ℝ) {X : ℝ → StateVec 2} {T : ℝ}
    (hX_dom : ∀ t : ℝ, X t 0 ∈ design.dom)
    (hX_per : IsNonTrivialPeriodicOrbit design.targetVectorField X T) :
    IsNonTrivialPeriodicOrbit (design.closedLoopField γ₁ γ₂) (design.immersionMap ∘ X) T ∧
      ∀ t : ℝ, design.manifoldMap ((design.immersionMap ∘ X) t) = 0 := by
  rw [isNonTrivialPeriodicOrbit_iff, isTrajectoryOf_iff] at hX_per ⊢
  rcases hX_per with ⟨hT, ⟨t₁, t₂, ht₁, ht₂, hne⟩, htraj, hper⟩
  refine ⟨⟨hT, ⟨t₁, t₂, ht₁, ht₂, fun h => hne (design.immersionMap_injective h)⟩, ?_, ?_⟩, ?_⟩
  · intro t ht
    have hcomp : HasDerivAt (design.immersionMap ∘ X)
        (fderiv ℝ design.immersionMap (X t) (design.targetVectorField (X t))) t := by
      simpa using ((design.differentiableAt_immersionMap (hX_dom t)).hasFDerivAt.comp t
        (htraj t ht).hasFDerivAt).hasDerivAt
    have hfbi := design.target_fbi_equation γ₁ γ₂ (hX_dom t)
    have hcl : design.closedLoopField γ₁ γ₂ (design.immersionMap (X t)) =
        fderiv ℝ design.immersionMap (X t) (design.targetVectorField (X t)) := by
      rw [closedLoopField_eq_closedLoopVectorField, closedLoopVectorField_apply,
        (design.manifoldMap_eq_zero_iff (design.immersionMap (X t))).mpr ⟨X t, rfl⟩,
        sys.mulVecState_preFeedbackInputMat, augmentedControlVec_apply, hfbi.2.2.1]
      exact hfbi.2.1
    rwa [Function.comp_apply, hcl]
  · intro t ht
    simp only [Function.comp_apply, hper t ht]
  · intro t
    exact (design.manifoldMap_eq_zero_iff (design.immersionMap (X t))).mpr ⟨X t, rfl⟩

end PeriodicOrbitsAndLifting

section ClosedLoopAnalysis

/-- Off-manifold linear error dynamics (`\eqref{fsys}`, lines 714–715): along any trajectory `x(t)`
of `ẋ = f(x) + g(x) u(x)` with `x₁(t) ∈ dom`, `z(t) := φ(x(t))` satisfies `ż₁ = z₂` and
`ż₂ = -γ₁ z₁ - γ₂ z₂`. -/
theorem closedLoop_z_dynamics (γ₁ γ₂ : ℝ) {x : ℝ → StateVec 4} {t : ℝ}
    (hdom : x t 0 ∈ design.dom)
    (hx : HasDerivAt x (design.closedLoopField γ₁ γ₂ (x t)) t) :
    HasDerivAt (fun s => design.manifoldMap (x s) 0) (design.manifoldMap (x t) 1) t ∧
      HasDerivAt (fun s => design.manifoldMap (x s) 1)
        (-γ₁ * design.manifoldMap (x t) 0 - γ₂ * design.manifoldMap (x t) 1) t := by
  rw [closedLoopField_def] at hx
  have hx0 : HasDerivAt (fun s => x s 0) (x t 2) t := by
    simpa [Underactuated2DOFSystem.preFeedbackDrift_apply_0,
      Underactuated2DOFSystem.preFeedbackInputVec_apply_0] using (hasDerivAt_stateVec_iff.mp hx) 0
  have hx1 : HasDerivAt (fun s => x s 1) (x t 3) t := by
    simpa [Underactuated2DOFSystem.preFeedbackDrift_apply_1,
      Underactuated2DOFSystem.preFeedbackInputVec_apply_1] using (hasDerivAt_stateVec_iff.mp hx) 1
  have hx2 : HasDerivAt (fun s => x s 2)
      (-(1 / sys.m_uu (x t 0)) * (sys.c_bar_u (x t 0) * (x t 3) ^ 2 +
        sys.c_a (x t 0) * (x t 2) ^ 2 + sys.gradU_V (x t 0) (x t 1)) +
        design.orbitalController γ₁ γ₂ (x t) * (-(sys.m_au (x t 0) / sys.m_uu (x t 0)))) t := by
    simpa [Underactuated2DOFSystem.preFeedbackDrift_apply_2,
      Underactuated2DOFSystem.preFeedbackInputVec_apply_2] using (hasDerivAt_stateVec_iff.mp hx) 2
  have hx3 : HasDerivAt (fun s => x s 3) (design.orbitalController γ₁ γ₂ (x t)) t := by
    simpa [Underactuated2DOFSystem.preFeedbackDrift_apply_3,
      Underactuated2DOFSystem.preFeedbackInputVec_apply_3] using (hasDerivAt_stateVec_iff.mp hx) 3
  have hK : HasDerivAt (fun s => design.K_fn (x s 0)) (design.dK_fn (x t 0) * x t 2) t :=
    (design.hasDerivAt_K (x t 0) hdom).comp t hx0
  have hdK : HasDerivAt (fun s => design.dK_fn (x s 0)) (design.d2K_fn (x t 0) * x t 2) t :=
    (design.hasDerivAt_dK (x t 0) hdom).comp t hx0
  have hmu : sys.m_uu (x t 0) ≠ 0 := (sys.m_uu_pos (x t 0)).ne'
  have hs : design.s_fn (x t 0) ≠ 0 := design.s_ne_zero (x t 0) hdom
  have hs_eq := design.s_eq_muu_add_mau_mul_dK hdom
  refine ⟨?_, ?_⟩
  · convert hx1.fun_sub hK using 1
    · ext s; simp
    · simp
  · convert hx3.fun_sub (hdK.fun_mul hx2) using 1
    · ext s; simp
    · rw [manifoldMap_apply_0, manifoldMap_apply_1, orbitalController_def, manifoldMap_apply_0,
        manifoldMap_apply_1]
      field_simp [hmu, hs]
      rw [hs_eq]
      ring

/-- Closed-loop energy derivative identity `dℋ_x/dt = ε₁(x, z) x₃² + ε₂(x, z) x₃`
(`\eqref{dotH}`, `\eqref{dot_Hx}`). -/
theorem closedLoop_energy_deriv_eq (γ₁ γ₂ : ℝ) {x : ℝ → StateVec 4} {t : ℝ}
    (hdom : x t 0 ∈ design.dom)
    (hx : HasDerivAt x (design.closedLoopField γ₁ γ₂ (x t)) t) :
    let z := design.manifoldMap (x t)
    HasDerivAt (fun s => targetHamiltonianVal design.m_fn design.U_fn (x s 0) (x s 2))
      (design.energyPerturbEps1 (x t) z * (x t 2) ^ 2 +
        design.energyPerturbEps2 γ₁ γ₂ (x t) z * (x t 2)) t := by
  intro z
  rw [closedLoopField_def] at hx
  have hmu : sys.m_uu (x t 0) ≠ 0 := (sys.m_uu_pos (x t 0)).ne'
  have hs : design.s_fn (x t 0) ≠ 0 := design.s_ne_zero (x t 0) hdom
  have hs_eq := design.s_eq_muu_add_mau_mul_dK hdom
  have hx0 : HasDerivAt (fun s => x s 0) (x t 2) t := by
    simpa [Underactuated2DOFSystem.preFeedbackDrift_apply_0,
      Underactuated2DOFSystem.preFeedbackInputVec_apply_0] using (hasDerivAt_stateVec_iff.mp hx) 0
  have hx2_raw : HasDerivAt (fun s => x s 2)
      (-(1 / sys.m_uu (x t 0)) * (sys.c_bar_u (x t 0) * (x t 3) ^ 2 +
        sys.c_a (x t 0) * (x t 2) ^ 2 + sys.gradU_V (x t 0) (x t 1)) +
        design.orbitalController γ₁ γ₂ (x t) * (-(sys.m_au (x t 0) / sys.m_uu (x t 0)))) t := by
    simpa [Underactuated2DOFSystem.preFeedbackDrift_apply_2,
      Underactuated2DOFSystem.preFeedbackInputVec_apply_2] using (hasDerivAt_stateVec_iff.mp hx) 2
  have hx1_eq : x t 1 = design.K_fn (x t 0) + z 0 := by simp [z]
  have hx3_eq : x t 3 = design.dK_fn (x t 0) * x t 2 + z 1 := by simp [z]
  let dx2 : ℝ := design.beta (x t 0) * (x t 2) ^ 2 -
    sys.gradU_V (x t 0) (design.K_fn (x t 0) + z 0) / design.s_fn (x t 0) -
    (sys.c_bar_u (x t 0) * (z 1 + 2 * design.dK_fn (x t 0) * x t 2) * z 1) /
      design.s_fn (x t 0) +
    (sys.m_au (x t 0) / design.s_fn (x t 0)) * (γ₁ * z 0 + γ₂ * z 1)
  have hx2_eq :
      (-(1 / sys.m_uu (x t 0)) * (sys.c_bar_u (x t 0) * (x t 3) ^ 2 +
        sys.c_a (x t 0) * (x t 2) ^ 2 + sys.gradU_V (x t 0) (x t 1)) +
        design.orbitalController γ₁ γ₂ (x t) * (-(sys.m_au (x t 0) / sys.m_uu (x t 0)))) =
      dx2 := by
    dsimp [dx2]
    have hz0 : design.manifoldMap (x t) 0 = z 0 := rfl
    have hz1 : design.manifoldMap (x t) 1 = z 1 := rfl
    rw [orbitalController_def, beta_def, hz0, hz1, hx1_eq, hx3_eq]
    field_simp [hmu, hs]
    rw [hs_eq]
    ring
  have hx2 : HasDerivAt (fun s => x s 2) dx2 t := hx2_eq ▸ hx2_raw
  have hm_t : HasDerivAt (fun s => design.m_fn (x s 0))
      ((-2 * design.beta (x t 0) * design.m_fn (x t 0)) * x t 2) t := by
    have hm' := (design.hasDerivAt_m (x t 0) hdom).comp t hx0
    rw [beta_def]
    exact hm'
  have hU_t : HasDerivAt (fun s => design.U_fn (x s 0))
      ((-design.rho (x t 0) * design.m_fn (x t 0)) * x t 2) t := by
    have hU' := (design.hasDerivAt_U (x t 0) hdom).comp t hx0
    rw [rho_def, neg_neg]
    exact hU'
  have hsq_t : HasDerivAt (fun s => (x s 2) ^ 2) (dx2 * x t 2 + x t 2 * dx2) t := by
    simpa [sq] using hx2.fun_mul hx2
  have hkin : HasDerivAt (fun s => (1 / 2) * design.m_fn (x s 0) * (x s 2) ^ 2)
      ((1 / 2) * (((-2 * design.beta (x t 0) * design.m_fn (x t 0)) * x t 2) * (x t 2) ^ 2 +
        design.m_fn (x t 0) * (dx2 * x t 2 + x t 2 * dx2))) t := by
    convert (hm_t.fun_mul hsq_t).const_mul (1 / 2) using 1
    ext s; ring
  convert hkin.fun_add hU_t using 1
  · ext s; exact targetHamiltonianVal_def design.m_fn design.U_fn (x s 0) (x s 2)
  · rw [energyPerturbEps1_def, energyPerturbEps2_def, rho_def]
    dsimp [dx2]
    field_simp [hs]
    ring

/-- Exact Fundamental Theorem of Calculus representation of the off-manifold potential gradient
difference (lines 768–777 of `arXiv:2109.06724v2`):
`∇_u V_u(x₁, 𝒦(x₁) + z₁) - ∇_u V_u(x₁, 𝒦(x₁)) = z₁ ∫₀¹ (∂²V_u / ∂x₂ ∂x₁)(x₁, 𝒦(x₁) + s z₁) ds`. -/
theorem gradU_V_sub_eq_integral {x₁ z₁ : ℝ} (hx₁ : x₁ ∈ design.dom) :
    sys.gradU_V x₁ (design.K_fn x₁ + z₁) - sys.gradU_V x₁ (design.K_fn x₁) =
      z₁ * ∫ s in (0 : ℝ)..1, design.gradA_gradU_V x₁ (design.K_fn x₁ + s * z₁) := by
  let g : ℝ → ℝ := fun s => sys.gradU_V x₁ (design.K_fn x₁ + s * z₁)
  let g' : ℝ → ℝ := fun s => design.gradA_gradU_V x₁ (design.K_fn x₁ + s * z₁) * z₁
  have hg_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' s) s := fun s _ => by
    have hlin : HasDerivAt (fun u => design.K_fn x₁ + u * z₁) z₁ s := by
      simpa [one_mul] using ((hasDerivAt_id s).mul_const z₁).const_add (design.K_fn x₁)
    exact (design.hasDerivAt_gradU_V x₁ hx₁ (design.K_fn x₁ + s * z₁)).comp s hlin
  have hcont_g' : Continuous g' := by
    have hslice : Continuous (fun y : ℝ => design.gradA_gradU_V x₁ y) := by
      rw [continuous_iff_continuousAt]
      intro y
      have hmem : design.dom ×ˢ (Set.univ : Set ℝ) ∈ 𝓝 (x₁, y) :=
        (design.dom_open.prod isOpen_univ).mem_nhds ⟨hx₁, trivial⟩
      have hcat : ContinuousAt (Function.uncurry design.gradA_gradU_V) (x₁, y) :=
        (design.cont_gradA_gradU_V (x₁, y) ⟨hx₁, trivial⟩).continuousAt hmem
      exact hcat.comp (continuousAt_const.prodMk continuousAt_id)
    have haff : Continuous (fun s : ℝ => design.K_fn x₁ + s * z₁) :=
      continuous_const.add (continuous_id.mul continuous_const)
    exact (hslice.comp haff).mul continuous_const
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv
    (hcont_g'.intervalIntegrable 0 1)
  dsimp [g, g'] at hint
  simp only [zero_mul, add_zero, one_mul] at hint
  rw [intervalIntegral.integral_mul_const] at hint
  linarith

/-- Uniform Lipschitz bound on `|∇_u V_u(x₁, 𝒦(x₁)) - ∇_u V_u(x₁, 𝒦(x₁) + z₁)|` whenever
`gradA_gradU_V(x₁, 𝒦(x₁) + s z₁)` is bounded by `M` for `s ∈ [0, 1]`. -/
theorem gradU_V_lipschitz_of_bound {x₁ z₁ M : ℝ} (hx₁ : x₁ ∈ design.dom)
    (hM : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |design.gradA_gradU_V x₁ (design.K_fn x₁ + s * z₁)| ≤ M) :
    |sys.gradU_V x₁ (design.K_fn x₁) - sys.gradU_V x₁ (design.K_fn x₁ + z₁)| ≤ M * |z₁| := by
  have heq :
      sys.gradU_V x₁ (design.K_fn x₁) - sys.gradU_V x₁ (design.K_fn x₁ + z₁) =
        -(z₁ * ∫ s in (0 : ℝ)..1, design.gradA_gradU_V x₁ (design.K_fn x₁ + s * z₁)) := by
    linarith [design.gradU_V_sub_eq_integral (x₁ := x₁) (z₁ := z₁) hx₁]
  rw [heq, abs_neg, abs_mul, mul_comm M |z₁|]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg z₁)
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun s => design.gradA_gradU_V x₁ (design.K_fn x₁ + s * z₁)) (C := M)
    (fun s hs => by
      rw [Real.norm_eq_abs]
      rw [Set.uIoc_of_le zero_le_one] at hs
      exact hM s ⟨hs.1.le, hs.2⟩)
  simpa [Real.norm_eq_abs, abs_of_pos zero_lt_one] using hnorm

end ClosedLoopAnalysis

end IIOrbitalDesign

end Papers.arxiv_2109_06724
