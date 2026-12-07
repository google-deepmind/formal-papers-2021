module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Hennings, Milena Petkovic, Tom
   Streubel, "On the Numerical Treatment of Interlaced Target Values -- Modeling, Optimization
   and Simulation of Regulating Valves in Gas Networks", arXiv:2112.09622,
   https://arxiv.org/abs/2112.09622. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Prototype Target-Chasing ODE and High-Gain Limit

Formalizes the scalar prototype target-chasing ODE `x'(t) = α * (c(t) - x(t))` (`x(t₀) = x₀`),
its integrating-factor closed-form integral formula `prototypeSol`, ODE existence and uniqueness,
exponential convergence to constant targets, and the high-gain limit `x_α(t) → c(t)` as `α → +∞`.

## Main declarations

- `IsPrototypeSolOn`, `prototypeSol`, `prototypeSol_at_init`, `prototypeSol_eq_exp_mul`,
  `hasDerivAt_prototypeSol`, `isPrototypeSolOn_prototypeSol`, `isPrototypeSolOn_prototypeSol_Icc`,
  `eq_of_isPrototypeSolOn`, `eq_prototypeSol_of_isPrototypeSolOn`, `prototypeSol_const_eq`,
  `tendsto_prototypeSol_const`, `derivWithin_div_of_hasDerivWithinAt`, `prototype_highGain_limit`,
  `prototype_witness`.

## Source correspondence

Corresponds to Section 4 (Equation `(10)`, lines 448--457) of `main_arxiv.tex`
(`arXiv:2112.09622v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_09622

/-! ### Prototype Chasing ODE -/

section PrototypeODE

/-- Solution predicate for the prototype chasing ODE `x'(t) = α * (c(t) - x(t))` on `I` with
initial value `x t₀ = x₀`. -/
def IsPrototypeSolOn (α : ℝ) (c : ℝ → ℝ) (t₀ x₀ : ℝ) (I : Set ℝ) (x : ℝ → ℝ) : Prop :=
  x t₀ = x₀ ∧ ∀ t ∈ I, HasDerivWithinAt x (α * (c t - x t)) I t

/-- Unfolding lemma for `IsPrototypeSolOn`. -/
lemma isPrototypeSolOn_def (α : ℝ) (c : ℝ → ℝ) (t₀ x₀ : ℝ) (I : Set ℝ) (x : ℝ → ℝ) :
    IsPrototypeSolOn α c t₀ x₀ I x =
      (x t₀ = x₀ ∧ ∀ t ∈ I, HasDerivWithinAt x (α * (c t - x t)) I t) := by rfl

/-- Equivalence characterization of `IsPrototypeSolOn`. -/
@[simp, grind =]
lemma isPrototypeSolOn_iff (α : ℝ) (c : ℝ → ℝ) (t₀ x₀ : ℝ) (I : Set ℝ) (x : ℝ → ℝ) :
    IsPrototypeSolOn α c t₀ x₀ I x ↔
      x t₀ = x₀ ∧ ∀ t ∈ I, HasDerivWithinAt x (α * (c t - x t)) I t := Iff.rfl

/-- Restriction of a prototype ODE solution to a subset `J ⊆ I`. -/
theorem IsPrototypeSolOn.mono {α : ℝ} {c : ℝ → ℝ} {t₀ x₀ : ℝ} {I J : Set ℝ} {x : ℝ → ℝ}
    (hx : IsPrototypeSolOn α c t₀ x₀ I x) (hsub : J ⊆ I) :
    IsPrototypeSolOn α c t₀ x₀ J x :=
  ⟨hx.1, fun t ht ↦ (hx.2 t (hsub ht)).mono hsub⟩

/-- Variation-of-constants solution formula for the prototype chasing ODE:
`exp (t₀ - t) ^ α * x₀ + α * ∫ s in t₀..t, exp (s - t) ^ α * c s`. -/
noncomputable def prototypeSol (α : ℝ) (c : ℝ → ℝ) (t₀ x₀ t : ℝ) : ℝ :=
  (Real.exp (t₀ - t)) ^ α * x₀ + α * ∫ s in t₀..t, (Real.exp (s - t)) ^ α * c s

/-- Unfolding lemma for `prototypeSol`. -/
lemma prototypeSol_def (α : ℝ) (c : ℝ → ℝ) (t₀ x₀ t : ℝ) : prototypeSol α c t₀ x₀ t =
    (Real.exp (t₀ - t)) ^ α * x₀ + α * ∫ s in t₀..t, (Real.exp (s - t)) ^ α * c s := by rfl

/-- Evaluation of `prototypeSol` at the initial time `t₀`. -/
@[simp, grind =] theorem prototypeSol_at_init (α : ℝ) (c : ℝ → ℝ) (t₀ x₀ : ℝ) :
    prototypeSol α c t₀ x₀ t₀ = x₀ := by simp [prototypeSol_def]

private lemma exp_sub_rpow_eq (a b α : ℝ) :
    (Real.exp (a - b)) ^ α = Real.exp (-α * b) * Real.exp (α * a) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_add]
  congr 1; ring

/-- Factorized exponential-integrating-factor form of `prototypeSol`. -/
theorem prototypeSol_eq_exp_mul (α : ℝ) (c : ℝ → ℝ) (t₀ x₀ t : ℝ) :
    prototypeSol α c t₀ x₀ t = Real.exp (-α * t) *
      (Real.exp (α * t₀) * x₀ + α * ∫ s in t₀..t, Real.exp (α * s) * c s) := by
  rw [prototypeSol_def, exp_sub_rpow_eq t₀ t α]
  have hint :
      (∫ s in t₀..t, (Real.exp (s - t)) ^ α * c s) =
        Real.exp (-α * t) * ∫ s in t₀..t, Real.exp (α * s) * c s := by
    have hfun :
        (fun s ↦ (Real.exp (s - t)) ^ α * c s) =
          fun s ↦ Real.exp (-α * t) * (Real.exp (α * s) * c s) := by
      ext s; rw [exp_sub_rpow_eq s t α, mul_assoc]
    rw [hfun, intervalIntegral.integral_const_mul]
  rw [hint]; ring

/-- Everywhere differentiability of `prototypeSol` when `c` is continuous. -/
theorem hasDerivAt_prototypeSol {α : ℝ} {c : ℝ → ℝ} (hc : Continuous c) (t₀ x₀ t : ℝ) :
    HasDerivAt (prototypeSol α c t₀ x₀) (α * (c t - prototypeSol α c t₀ x₀ t)) t := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (α * s) * c s
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hc
  let F : ℝ → ℝ := fun r ↦ Real.exp (α * t₀) * x₀ + α * ∫ s in t₀..r, g s
  have hF : HasDerivAt F (α * g t) t := by
    have hint : HasDerivAt (fun r ↦ ∫ s in t₀..r, g s) (g t) t :=
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable t₀ t)
        hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
    exact (hint.const_mul α).const_add (Real.exp (α * t₀) * x₀)
  have hexp : HasDerivAt (fun r ↦ Real.exp (-α * r)) (-α * Real.exp (-α * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-α)).exp
  have hprod : HasDerivAt (fun r ↦ Real.exp (-α * r) * F r)
      ((-α * Real.exp (-α * t)) * F t + Real.exp (-α * t) * (α * g t)) t := hexp.mul hF
  have hfun : (fun r ↦ Real.exp (-α * r) * F r) = prototypeSol α c t₀ x₀ := by
    ext r; exact (prototypeSol_eq_exp_mul α c t₀ x₀ r).symm
  have hprod' : HasDerivAt (prototypeSol α c t₀ x₀)
      ((-α * Real.exp (-α * t)) * F t + Real.exp (-α * t) * (α * g t)) t := hfun ▸ hprod
  refine hprod'.congr_deriv ?_
  have hsol : prototypeSol α c t₀ x₀ t = Real.exp (-α * t) * F t :=
    prototypeSol_eq_exp_mul α c t₀ x₀ t
  have hcancel : Real.exp (-α * t) * Real.exp (α * t) = 1 := by
    rw [← Real.exp_add]; simp
  calc (-α * Real.exp (-α * t)) * F t + Real.exp (-α * t) * (α * g t)
      = -α * (Real.exp (-α * t) * F t) + α * (Real.exp (-α * t) * Real.exp (α * t)) * c t := by
          dsimp [g]; ring
    _ = -α * prototypeSol α c t₀ x₀ t + α * 1 * c t := by rw [hsol, hcancel]
    _ = α * (c t - prototypeSol α c t₀ x₀ t) := by ring

/-- When `c` is continuous, `prototypeSol α c t₀ x₀` solves the prototype chasing ODE on `ℝ`. -/
theorem isPrototypeSolOn_prototypeSol {α : ℝ} {c : ℝ → ℝ} (hc : Continuous c) (t₀ x₀ : ℝ) :
    IsPrototypeSolOn α c t₀ x₀ Set.univ (prototypeSol α c t₀ x₀) :=
  ⟨prototypeSol_at_init α c t₀ x₀, fun t _ ↦ (hasDerivAt_prototypeSol hc t₀ x₀ t).hasDerivWithinAt⟩

/-- When `c` is continuous, `prototypeSol α c t₀ x₀` solves the prototype chasing ODE on
`Set.Icc t₀ T`. -/
theorem isPrototypeSolOn_prototypeSol_Icc {α : ℝ} {c : ℝ → ℝ} (hc : Continuous c)
    (t₀ x₀ T : ℝ) : IsPrototypeSolOn α c t₀ x₀ (Set.Icc t₀ T) (prototypeSol α c t₀ x₀) :=
  (isPrototypeSolOn_prototypeSol hc t₀ x₀).mono (Set.subset_univ _)

/-- Uniqueness of solutions to `IsPrototypeSolOn` on any order-connected set `I` containing `t₀`,
proved via the integrating factor `exp (α * s) * (x₁ s - x₂ s)`. -/
theorem eq_of_isPrototypeSolOn {α : ℝ} {c : ℝ → ℝ} {t₀ x₀ : ℝ} {I : Set ℝ} {x₁ x₂ : ℝ → ℝ}
    (hI : I.OrdConnected) (ht₀ : t₀ ∈ I)
    (hx₁ : IsPrototypeSolOn α c t₀ x₀ I x₁) (hx₂ : IsPrototypeSolOn α c t₀ x₀ I x₂)
    {t : ℝ} (ht : t ∈ I) : x₁ t = x₂ t := by
  let u : ℝ → ℝ := fun s ↦ Real.exp (α * s) * (x₁ s - x₂ s)
  have hu_deriv : ∀ s ∈ I, HasDerivWithinAt u 0 I s := fun s hs ↦ by
    have hexpAt : HasDerivAt (fun r ↦ Real.exp (α * r)) (α * Real.exp (α * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul α).exp
    have hdiff : HasDerivWithinAt (fun r ↦ x₁ r - x₂ r)
        (α * (c s - x₁ s) - α * (c s - x₂ s)) I s :=
      (hx₁.2 s hs).sub (hx₂.2 s hs)
    refine (hexpAt.hasDerivWithinAt.mul hdiff).congr_deriv ?_
    ring
  have hnorm : ‖u t - u t₀‖ ≤ (0 : ℝ) * ‖t - t₀‖ :=
    (convex_iff_ordConnected.mpr hI).norm_image_sub_le_of_norm_hasDerivWithin_le
      hu_deriv (fun _ _ ↦ by simp) ht₀ ht
  have hut₀ : u t₀ = 0 := by simp [u, hx₁.1, hx₂.1]
  rw [hut₀, sub_zero, zero_mul, norm_le_zero_iff] at hnorm
  have hmul : Real.exp (α * t) * (x₁ t - x₂ t) = 0 := hnorm
  rcases mul_eq_zero.mp hmul with hexp0 | hdiff0
  · exact absurd hexp0 (Real.exp_pos _).ne'
  · exact sub_eq_zero.mp hdiff0

/-- Uniqueness identifying any solution `x` of `IsPrototypeSolOn` on an order-connected set `I`
with `prototypeSol α c t₀ x₀`. -/
theorem eq_prototypeSol_of_isPrototypeSolOn {α : ℝ} {c : ℝ → ℝ} (hc : Continuous c)
    {t₀ x₀ : ℝ} {I : Set ℝ} {x : ℝ → ℝ} (hI : I.OrdConnected) (ht₀ : t₀ ∈ I)
    (hx : IsPrototypeSolOn α c t₀ x₀ I x) {t : ℝ} (ht : t ∈ I) :
    x t = prototypeSol α c t₀ x₀ t :=
  eq_of_isPrototypeSolOn hI ht₀ hx
    ((isPrototypeSolOn_prototypeSol hc t₀ x₀).mono (Set.subset_univ _)) ht

/-- Uniqueness of `IsPrototypeSolOn` on a compact interval `Set.Icc t₀ T` (`t₀ ≤ T`). -/
theorem eq_prototypeSol_of_isPrototypeSolOn_Icc {α : ℝ} {c : ℝ → ℝ} (hc : Continuous c)
    {t₀ x₀ T : ℝ} {x : ℝ → ℝ} (hT : t₀ ≤ T) (hx : IsPrototypeSolOn α c t₀ x₀ (Set.Icc t₀ T) x)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) : x t = prototypeSol α c t₀ x₀ t :=
  eq_prototypeSol_of_isPrototypeSolOn hc Set.ordConnected_Icc ⟨le_rfl, hT⟩ hx ht

/-- Closed-form expression for `prototypeSol` with constant target `c ≡ c₀`. -/
theorem prototypeSol_const_eq (α c₀ t₀ x₀ t : ℝ) :
    prototypeSol α (fun _ ↦ c₀) t₀ x₀ t = c₀ + Real.exp (-α * (t - t₀)) * (x₀ - c₀) := by
  let y : ℝ → ℝ := fun r ↦ c₀ + Real.exp (-α * (r - t₀)) * (x₀ - c₀)
  have hy_sol : IsPrototypeSolOn α (fun _ ↦ c₀) t₀ x₀ Set.univ y := by
    refine ⟨by simp [y], fun r _ ↦ ?_⟩
    have hexp : HasDerivAt (fun s ↦ Real.exp (-α * (s - t₀)))
        (-α * Real.exp (-α * (r - t₀))) r := by
      have hid : HasDerivAt (fun s ↦ -α * (s - t₀)) (-α) r := by
        simpa using ((hasDerivAt_id r).sub_const t₀).const_mul (-α)
      simpa [mul_comm] using hid.exp
    have hy_deriv : HasDerivAt y ((-α * Real.exp (-α * (r - t₀))) * (x₀ - c₀)) r :=
      (hexp.mul_const (x₀ - c₀)).const_add c₀
    exact (hy_deriv.congr_deriv (by dsimp [y]; ring)).hasDerivWithinAt
  exact (eq_prototypeSol_of_isPrototypeSolOn continuous_const Set.ordConnected_univ
    (Set.mem_univ t₀) hy_sol (Set.mem_univ t)).symm

/-- For `0 < α` and constant target `c₀`, `prototypeSol α (fun _ ↦ c₀) t₀ x₀ t → c₀` as
`t → +∞`. -/
theorem tendsto_prototypeSol_const {α : ℝ} (hα : 0 < α) (c₀ t₀ x₀ : ℝ) :
    Filter.Tendsto (prototypeSol α (fun _ ↦ c₀) t₀ x₀) Filter.atTop (nhds c₀) := by
  have hfun : prototypeSol α (fun _ ↦ c₀) t₀ x₀ =
      fun t ↦ c₀ + Real.exp (-α * (t - t₀)) * (x₀ - c₀) := by
    ext t; exact prototypeSol_const_eq α c₀ t₀ x₀ t
  rw [hfun]
  have hsub : Filter.Tendsto (fun t : ℝ ↦ t - t₀) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + t₀, fun t ht ↦ by linarith⟩
  have hneg : Filter.Tendsto (fun t : ℝ ↦ -α * (t - t₀)) Filter.atTop Filter.atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) hsub
  have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-α * (t - t₀))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hneg
  simpa using tendsto_const_nhds.add (hexp.mul_const (x₀ - c₀))

/-- Dividing the derivative of a prototype chasing trajectory by `α ≠ 0` recovers `c t - x t`. -/
theorem derivWithin_div_of_hasDerivWithinAt {α : ℝ} {c : ℝ → ℝ} {I : Set ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hI : UniqueDiffWithinAt ℝ I t) (hx : HasDerivWithinAt x (α * (c t - x t)) I t)
    (hα : α ≠ 0) : derivWithin x I t / α = c t - x t := by
  rw [hx.derivWithin hI, mul_div_cancel_left₀ _ hα]

/-- High-gain limit for the prototype chasing ODE: if `x α` satisfies
`HasDerivWithinAt (x α) (α * (c t - x α t)) I t` eventually as `α → +∞` and
`derivWithin (x α) I t / α → 0`, then `x α t → c t`. -/
theorem prototype_highGain_limit {c : ℝ → ℝ} {I : Set ℝ} {x : ℝ → ℝ → ℝ} {t : ℝ}
    (hI : UniqueDiffWithinAt ℝ I t)
    (hx : ∀ᶠ α in Filter.atTop, HasDerivWithinAt (x α) (α * (c t - x α t)) I t)
    (hlim : Filter.Tendsto (fun α ↦ derivWithin (x α) I t / α) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun α ↦ x α t) Filter.atTop (nhds (c t)) := by
  have heq : (fun α ↦ c t - derivWithin (x α) I t / α) =ᶠ[Filter.atTop] fun α ↦ x α t := by
    filter_upwards [hx, Filter.eventually_ne_atTop 0] with α hα_sol hα_ne
    rw [derivWithin_div_of_hasDerivWithinAt hI hα_sol hα_ne]
    ring
  have htend :
      Filter.Tendsto (fun α ↦ c t - derivWithin (x α) I t / α) Filter.atTop (nhds (c t)) := by
    simpa using tendsto_const_nhds.sub hlim
  exact htend.congr' heq

end PrototypeODE

/-! ### Non-Vacuity Witness -/

section Witnesses

/-- Non-vacuity witness for the prototype chasing ODE: constant-target chasing with closed-form
exponential decay to `c₀ = 10`, time-varying linear target chasing, and high-gain limit as
`α → +∞`. -/
theorem prototype_witness :
    let x := prototypeSol (2 : ℝ) (fun _ ↦ (10 : ℝ)) 0 4
    let cLin : ℝ → ℝ := fun t ↦ 10 + t
    let xLin := prototypeSol (2 : ℝ) cLin 0 4
    IsPrototypeSolOn 2 (fun _ ↦ 10) 0 4 Set.univ x ∧
      x 0 = 4 ∧ x 1 = 10 + Real.exp (-2) * (-6) ∧ 4 < x 1 ∧ x 1 < 10 ∧
      Filter.Tendsto x Filter.atTop (nhds 10) ∧
      IsPrototypeSolOn 2 cLin 0 4 Set.univ xLin ∧ xLin 0 = 4 ∧
      Filter.Tendsto (fun α ↦ prototypeSol α (fun _ ↦ (10 : ℝ)) 0 4 1) Filter.atTop (nhds 10) := by
  intro x cLin xLin
  have hx1 : x 1 = 10 + Real.exp (-2) * (-6) := by
    dsimp [x]; rw [prototypeSol_const_eq]; ring_nf
  have hexp_lt : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hexp_pos : 0 < Real.exp (-2) := Real.exp_pos _
  have hcLin : Continuous cLin := by fun_prop
  have hhg : Filter.Tendsto
      (fun α ↦ prototypeSol α (fun _ ↦ (10 : ℝ)) 0 4 1) Filter.atTop (nhds 10) := by
    refine prototype_highGain_limit (c := fun _ ↦ (10 : ℝ))
      (x := fun α ↦ prototypeSol α (fun _ ↦ (10 : ℝ)) 0 4) (t := 1) uniqueDiffWithinAt_univ
      (Filter.Eventually.of_forall fun α ↦
        (isPrototypeSolOn_prototypeSol continuous_const 0 4).2 1 (Set.mem_univ 1)) ?_
    have heq : (fun α ↦ derivWithin (prototypeSol α (fun _ ↦ (10 : ℝ)) 0 4) Set.univ 1 / α) =ᶠ[
        Filter.atTop] fun α ↦ 6 * Real.exp (-α) := by
      filter_upwards [Filter.eventually_ne_atTop 0] with α hα
      rw [derivWithin_div_of_hasDerivWithinAt (c := fun _ ↦ (10 : ℝ)) uniqueDiffWithinAt_univ
        ((isPrototypeSolOn_prototypeSol continuous_const 0 4).2 1 (Set.mem_univ 1)) hα,
        prototypeSol_const_eq]
      ring_nf
    have hexp_lim : Filter.Tendsto (fun α : ℝ ↦ 6 * Real.exp (-α)) Filter.atTop (nhds 0) := by
      simpa using (Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot).const_mul 6
    exact hexp_lim.congr' heq.symm
  refine ⟨isPrototypeSolOn_prototypeSol continuous_const 0 4, prototypeSol_at_init 2 _ 0 4,
    hx1, ?_, ?_, tendsto_prototypeSol_const (by norm_num) 10 0 4,
    isPrototypeSolOn_prototypeSol hcLin 0 4, prototypeSol_at_init 2 cLin 0 4, hhg⟩ <;> linarith


end Witnesses

end Papers.arxiv_2112_09622

end
