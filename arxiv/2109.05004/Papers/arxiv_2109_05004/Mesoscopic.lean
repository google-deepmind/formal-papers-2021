module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nima Moini,
   "Kinetic interaction Morawetz and concentration estimates",
   arXiv:2109.05004 (v1), https://arxiv.org/abs/2109.05004.
   Original paper copyright (c) 2021 Nima Moini, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Bornology.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Mesoscopic Kinetic Evolutions and Single-Particle Conservation Laws

Formalization of Section 1 of `main.tex` (`arXiv:2109.05004v1`) on
`EuclideanSpace ℝ (Fin n)` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_05004.IsMesoscopicInteraction`, `isMesoscopicInteraction_iff` (Def. 1.1)
* `Papers.arxiv_2109_05004.IsClassicalKineticPDE`, `IsCharacteristicODE`,
  `IsClassicalKineticPDE.isCharacteristicODE`, `IsCharacteristicODE.integral_eq` (Eqs. 1.1–1.2)
* `Papers.arxiv_2109_05004.totalMass`, `totalEnergy`, `totalMomentum`, `IsMesoscopicSolution`,
  `IsMesoscopicSolution.totalMass_eq`, `totalEnergy_eq`, `totalMomentum_eq` (Eq. 1.3)
* `Papers.arxiv_2109_05004.HasSpatialLocalization`, `singleAngularMomentum`, `singleUncertainty`,
  `singleRelAngularNorm`, `IsMesoscopicSolution.singleAngularMomentum_eq`,
  `singleRelAngularNorm_le`, `tendsto_singleUncertainty_atTop` (Eqs. 1.4–1.6)
* `Papers.arxiv_2109_05004.IsMesoscopicSolution.integrableOn_localEnergy_Ioi` (Eq. 1.7)
-/

public section

open Filter MeasureTheory

namespace Papers.arxiv_2109_05004

private abbrev RVec (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Phase (n : ℕ) := RVec n × RVec n
private abbrev KOp (n : ℕ) := (RVec n → RVec n → ℝ → ℝ) → RVec n → RVec n → ℝ → ℝ

/-! ### Mesoscopic interaction operators and characteristic reformulation -/

section MesoscopicDefinition

/-- An interaction operator `I` acting on a phase-space distribution `f` is mesoscopic if at
every spatial point `x` and non-negative time `t`, its velocity integrals against `1`, `‖ξ‖²`,
and every velocity coordinate `ξ i` vanish. -/
@[expose] def IsMesoscopicInteraction {n : ℕ}
    (I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 ≤ t →
    Integrable (fun ξ ↦ I f x ξ t) volume ∧
    (∫ ξ : EuclideanSpace ℝ (Fin n), I f x ξ t) = 0 ∧
    Integrable (fun ξ ↦ I f x ξ t * ‖ξ‖ ^ 2) volume ∧
    (∫ ξ : EuclideanSpace ℝ (Fin n), I f x ξ t * ‖ξ‖ ^ 2) = 0 ∧
    ∀ i : Fin n,
      Integrable (fun ξ ↦ I f x ξ t * ξ i) volume ∧
      (∫ ξ : EuclideanSpace ℝ (Fin n), I f x ξ t * ξ i) = 0

/-- Unfolding characterization of `IsMesoscopicInteraction`. -/
@[simp, grind =]
theorem isMesoscopicInteraction_iff {n : ℕ}
    (I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    IsMesoscopicInteraction I f ↔
      ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 ≤ t →
        Integrable (fun ξ ↦ I f x ξ t) volume ∧
        (∫ ξ : EuclideanSpace ℝ (Fin n), I f x ξ t) = 0 ∧
        Integrable (fun ξ ↦ I f x ξ t * ‖ξ‖ ^ 2) volume ∧
        (∫ ξ : EuclideanSpace ℝ (Fin n), I f x ξ t * ‖ξ‖ ^ 2) = 0 ∧
        ∀ i : Fin n,
          Integrable (fun ξ ↦ I f x ξ t * ξ i) volume ∧
          (∫ ξ : EuclideanSpace ℝ (Fin n), I f x ξ t * ξ i) = 0 := Iff.rfl

/-- Velocity integrability of a mesoscopic interaction. -/
theorem IsMesoscopicInteraction.integrable_mass {n : ℕ} {I} {f}
    (hI : IsMesoscopicInteraction I f) (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ξ ↦ I f x ξ t) volume := (hI x t ht).1

/-- Zero total velocity integral of a mesoscopic interaction. -/
theorem IsMesoscopicInteraction.integral_mass_eq_zero {n : ℕ} {I} {f}
    (hI : IsMesoscopicInteraction I f) (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    (∫ ξ : EuclideanSpace ℝ (Fin n), I f x ξ t) = 0 := (hI x t ht).2.1

/-- Velocity integrability of the kinetic-energy moment of a mesoscopic interaction. -/
theorem IsMesoscopicInteraction.integrable_energy {n : ℕ} {I} {f}
    (hI : IsMesoscopicInteraction I f) (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ξ ↦ I f x ξ t * ‖ξ‖ ^ 2) volume := (hI x t ht).2.2.1

/-- Zero kinetic-energy velocity moment of a mesoscopic interaction. -/
theorem IsMesoscopicInteraction.integral_energy_eq_zero {n : ℕ} {I} {f}
    (hI : IsMesoscopicInteraction I f) (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    (∫ ξ : EuclideanSpace ℝ (Fin n), I f x ξ t * ‖ξ‖ ^ 2) = 0 := (hI x t ht).2.2.2.1

/-- Velocity integrability of the `i`-th momentum moment of a mesoscopic interaction. -/
theorem IsMesoscopicInteraction.integrable_momentum {n : ℕ} {I} {f}
    (hI : IsMesoscopicInteraction I f) (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin n) : Integrable (fun ξ ↦ I f x ξ t * ξ i) volume := ((hI x t ht).2.2.2.2 i).1

/-- Zero `i`-th momentum velocity moment of a mesoscopic interaction. -/
theorem IsMesoscopicInteraction.integral_momentum_eq_zero {n : ℕ} {I} {f}
    (hI : IsMesoscopicInteraction I f) (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin n) : (∫ ξ : EuclideanSpace ℝ (Fin n), I f x ξ t * ξ i) = 0 :=
  ((hI x t ht).2.2.2.2 i).2

private lemma inner_moment_expand {n : ℕ} (I : KOp n) (f : RVec n → RVec n → ℝ → ℝ)
    (x v ξ : RVec n) (t : ℝ) : I f x ξ t * inner ℝ v ξ = ∑ i : Fin n, v i * (I f x ξ t * ξ i) := by
  rw [PiLp.inner_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [RCLike.inner_apply, conj_trivial]; ring

/-- Velocity integrability of `ξ ↦ I f x ξ t * ⟪v, ξ⟫` for any vector `v`. -/
theorem IsMesoscopicInteraction.integrable_inner {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hI : IsMesoscopicInteraction I f) (x v : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ξ ↦ I f x ξ t * inner ℝ v ξ) volume := by
  simp_rw [inner_moment_expand I f x v _ t]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]; exact ((hI.integrable_momentum x ht i).const_mul (v i)).add ih

/-- Zero velocity integral of `ξ ↦ I f x ξ t * ⟪v, ξ⟫` for any vector `v`. -/
theorem IsMesoscopicInteraction.integral_inner_eq_zero {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hI : IsMesoscopicInteraction I f) (x v : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    (∫ ξ : EuclideanSpace ℝ (Fin n), I f x ξ t * inner ℝ v ξ) = 0 := by
  simp_rw [inner_moment_expand I f x v _ t]
  have h_sum : ∀ s : Finset (Fin n), Integrable (fun ξ ↦ ∑ i ∈ s, v i * (I f x ξ t * ξ i)) volume ∧
      (∫ ξ, ∑ i ∈ s, v i * (I f x ξ t * ξ i)) = 0 := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]; have h_i := (hI.integrable_momentum x ht i).const_mul (v i)
      exact ⟨h_i.add ih.1, by rw [integral_add h_i ih.1, integral_const_mul,
        hI.integral_momentum_eq_zero x ht i, ih.2, mul_zero, add_zero]⟩
  exact (h_sum Finset.univ).2

/-- Classical differentiability and pointwise transport-interaction PDE
`∂ₜ f(x, ξ, t) + Dₓ f(x, ξ, t)[ξ] = I(f, x, ξ, t)` for `t ≥ 0`. -/
@[expose] def IsClassicalKineticPDE {n : ℕ}
    (I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  ∀ (x ξ : EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 ≤ t →
    DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ f p.1 ξ p.2) (x, t) ∧
    fderiv ℝ (fun t' ↦ f x ξ t') t 1 + fderiv ℝ (fun x' ↦ f x' ξ t) x ξ = I f x ξ t

/-- Unfolding characterization of `IsClassicalKineticPDE`. -/
@[simp, grind =]
theorem isClassicalKineticPDE_iff {n : ℕ}
    (I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    IsClassicalKineticPDE I f ↔
      ∀ (x ξ : EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 ≤ t →
        DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ f p.1 ξ p.2) (x, t) ∧
        fderiv ℝ (fun t' ↦ f x ξ t') t 1 + fderiv ℝ (fun x' ↦ f x' ξ t) x ξ = I f x ξ t := Iff.rfl

/-- Characteristic ODE formulation `d/dt f(x + t • ξ, ξ, t) = I(f, x + t • ξ, ξ, t)` for
`t ≥ 0`. -/
@[expose] def IsCharacteristicODE {n : ℕ}
    (I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  ∀ (x ξ : EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 ≤ t →
    HasDerivAt (fun s ↦ f (x + s • ξ) ξ s) (I f (x + t • ξ) ξ t) t

/-- Unfolding characterization of `IsCharacteristicODE`. -/
@[simp, grind =]
theorem isCharacteristicODE_iff {n : ℕ}
    (I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    IsCharacteristicODE I f ↔
      ∀ (x ξ : EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 ≤ t →
        HasDerivAt (fun s ↦ f (x + s • ξ) ξ s) (I f (x + t • ξ) ξ t) t := Iff.rfl

/-- Every classical solution of the kinetic transport-interaction PDE satisfies the characteristic
ODE along straight-line trajectories `s ↦ (x + s • ξ, ξ, s)`. -/
theorem IsClassicalKineticPDE.isCharacteristicODE {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hpde : IsClassicalKineticPDE I f) : IsCharacteristicODE I f := by
  intro x ξ t ht; set y : RVec n := x + t • ξ; obtain ⟨hdiff, hpde_eq⟩ := hpde y ξ t ht
  set g : RVec n × ℝ → ℝ := fun p ↦ f p.1 ξ p.2
  have h_comp := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (x + s • ξ, s)) t
    hdiff.hasFDerivAt ((by simpa [one_smul] using ((hasDerivAt_id t).smul_const ξ).const_add x :
      HasDerivAt (fun s : ℝ ↦ x + s • ξ) ξ t).prodMk (hasDerivAt_id t))
  have h_dx : fderiv ℝ (fun x' ↦ f x' ξ t) y ξ = fderiv ℝ g (y, t) (ξ, 0) := by
    change fderiv ℝ (g ∘ fun x' : RVec n ↦ (x', t)) y ξ = _
    rw [(hdiff.hasFDerivAt.comp y ((hasFDerivAt_id y).prodMk (hasFDerivAt_const t y))).fderiv]; simp
  have h_dt : fderiv ℝ (fun t' ↦ f y ξ t') t 1 = fderiv ℝ g (y, t) (0, 1) := by
    change fderiv ℝ (g ∘ fun t' : ℝ ↦ (y, t')) t 1 = _
    rw [(hdiff.hasFDerivAt.comp t ((hasFDerivAt_const y t).prodMk (hasFDerivAt_id t))).fderiv]; simp
  rw [show (ξ, (1 : ℝ)) = (0, (1 : ℝ)) + (ξ, (0 : ℝ)) by ext <;> simp, map_add, ← h_dt, ← h_dx,
    hpde_eq] at h_comp; exact h_comp

/-- Integrated characteristic formula
`f(x + t • ξ, ξ, t) = f(x, ξ, 0) + ∫₀ᵗ I(f, x + s • ξ, ξ, s) ds` for `t ≥ 0` whenever the
interaction is interval-integrable along the characteristic. -/
theorem IsCharacteristicODE.integral_eq {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hode : IsCharacteristicODE I f) (x ξ : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t)
    (hint : IntervalIntegrable (fun s ↦ I f (x + s • ξ) ξ s) volume 0 t) :
    f (x + t • ξ) ξ t = f x ξ 0 + ∫ s in (0 : ℝ)..t, I f (x + s • ξ) ξ s := by
  have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ by rw [Set.uIcc_of_le ht] at hs; exact hode x ξ s hs.1) hint
  simp only [zero_smul, add_zero] at h_ftc; linarith

end MesoscopicDefinition

/-! ### Phase-space observables and global conservation laws -/

section MacroscopicObservables

/-- Total macroscopic mass `M(t) = ∬ f(x, ξ, t) dx dξ`. -/
@[expose] noncomputable def totalMass {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), f p.1 p.2 t

/-- Unfolding identity for `totalMass`. -/
theorem totalMass_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t : ℝ) :
    totalMass f t = ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), f p.1 p.2 t := rfl

/-- Total macroscopic kinetic energy `E(t) = ∬ f(x, ξ, t) ‖ξ‖² dx dξ`. -/
@[expose] noncomputable def totalEnergy {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), f p.1 p.2 t * ‖p.2‖ ^ 2

/-- Unfolding identity for `totalEnergy`. -/
theorem totalEnergy_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t : ℝ) :
    totalEnergy f t =
      ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), f p.1 p.2 t * ‖p.2‖ ^ 2 := rfl

/-- `i`-th component of total macroscopic momentum `Vᵢ(t) = ∬ f(x, ξ, t) ξᵢ dx dξ`. -/
@[expose] noncomputable def totalMomentum {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t : ℝ) (i : Fin n) : ℝ :=
  ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), f p.1 p.2 t * p.2 i

/-- Unfolding identity for `totalMomentum`. -/
theorem totalMomentum_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t : ℝ) (i : Fin n) :
    totalMomentum f t i =
      ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), f p.1 p.2 t * p.2 i := rfl

/-- A non-negative phase-space distribution `f` evolving along characteristics of a mesoscopic
interaction `I` with finite initial mass and energy and locally time-uniform integrable
characteristic bounds. -/
@[expose] def IsMesoscopicSolution {n : ℕ}
    (I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  (∀ (x ξ : EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 ≤ t → 0 ≤ f x ξ t) ∧
  IsMesoscopicInteraction I f ∧
  IsCharacteristicODE I f ∧
  Measurable (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ ↦
    I f (q.1.1 + q.2 • q.1.2) q.1.2 q.2) ∧
  (∀ T : ℝ, 0 ≤ T → ∃ G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ,
    Integrable G volume ∧
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      G p * ‖p.2‖ ^ 2) volume ∧
    ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), ∀ s ∈ Set.Icc (0 : ℝ) T,
      |I f (p.1 + s • p.2) p.2 s| ≤ G p) ∧
  Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ f p.1 p.2 0) volume ∧
  Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
    f p.1 p.2 0 * ‖p.2‖ ^ 2) volume

/-- Unfolding characterization of `IsMesoscopicSolution`. -/
@[simp, grind =]
theorem isMesoscopicSolution_iff {n : ℕ}
    (I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    IsMesoscopicSolution I f ↔
      (∀ (x ξ : EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 ≤ t → 0 ≤ f x ξ t) ∧
      IsMesoscopicInteraction I f ∧
      IsCharacteristicODE I f ∧
      Measurable (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ ↦
        I f (q.1.1 + q.2 • q.1.2) q.1.2 q.2) ∧
      (∀ T : ℝ, 0 ≤ T → ∃ G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ,
        Integrable G volume ∧
        Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          G p * ‖p.2‖ ^ 2) volume ∧
        ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), ∀ s ∈ Set.Icc (0 : ℝ) T,
          |I f (p.1 + s • p.2) p.2 s| ≤ G p) ∧
      Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ f p.1 p.2 0)
        volume ∧
      Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        f p.1 p.2 0 * ‖p.2‖ ^ 2) volume := Iff.rfl

private def charShiftHomeomorph {n : ℕ} (t : ℝ) : Phase n ≃ₜ Phase n where
  toFun p := (p.1 + t • p.2, p.2)
  invFun p := (p.1 + (-t) • p.2, p.2)
  left_inv p := by ext <;> simp [add_assoc]
  right_inv p := by ext <;> simp [add_assoc]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def charShift {n : ℕ} (t : ℝ) : Phase n → Phase n := charShiftHomeomorph t

private lemma measurePreserving_charShift {n : ℕ} (t : ℝ) :
    MeasurePreserving (charShift t) (volume : Measure (Phase n)) volume := by
  rw [Measure.volume_eq_prod]
  exact (Measure.measurePreserving_swap (μ := (volume : Measure (RVec n)))
    (ν := (volume : Measure (RVec n)))).comp
    (((MeasurePreserving.id volume).skew_product (g := fun ξ x ↦ x + t • ξ) (by fun_prop)
      (Filter.Eventually.of_forall fun ξ ↦
        (measurePreserving_add_right volume (t • ξ)).map_eq)).comp
      (Measure.measurePreserving_swap (μ := (volume : Measure (RVec n)))
        (ν := (volume : Measure (RVec n)))))

private lemma integrable_comp_charShift_iff {n : ℕ} (t : ℝ) {g : Phase n → ℝ} :
    Integrable (fun p : Phase n ↦ g (p.1 + t • p.2, p.2)) volume ↔ Integrable g volume :=
  (measurePreserving_charShift t).integrable_comp_emb (charShiftHomeomorph t).measurableEmbedding

private lemma integral_comp_charShift {n : ℕ} (t : ℝ) (g : Phase n → ℝ) :
    (∫ p : Phase n, g (p.1 + t • p.2, p.2)) = ∫ p : Phase n, g p :=
  (measurePreserving_charShift t).integral_comp (charShiftHomeomorph t).measurableEmbedding g

private lemma char_intervalIntegrable {n : ℕ} {I : KOp n} {f : RVec n → RVec n → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) {T : ℝ} (hT : 0 ≤ T) {G : Phase n → ℝ}
    (hG_bound : ∀ p, ∀ s ∈ Set.Icc (0 : ℝ) T, |I f (p.1 + s • p.2) p.2 s| ≤ G p) (p : Phase n) :
    IntervalIntegrable (fun s ↦ I f (p.1 + s • p.2) p.2 s) volume 0 T := by
  refine IntervalIntegrable.mono_fun' (g := fun _ ↦ G p) intervalIntegrable_const
    (hsol.2.2.2.1.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
  change ∀ᵐ s ∂volume.restrict (Set.uIoc 0 T), ‖I f (p.1 + s • p.2) p.2 s‖ ≤ G p
  rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hT]
  exact Filter.Eventually.of_forall fun s hs ↦ by
    rw [Real.norm_eq_abs]; exact hG_bound p s (Set.Ioc_subset_Icc_self hs)

private lemma char_integral_eq_of_bound {n : ℕ} {I : KOp n} {f : RVec n → RVec n → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) {t : ℝ} (ht : 0 ≤ t) {G : Phase n → ℝ}
    (hG_bound : ∀ p, ∀ s ∈ Set.Icc (0 : ℝ) t, |I f (p.1 + s • p.2) p.2 s| ≤ G p) (p : Phase n) :
    f (p.1 + t • p.2) p.2 t = f p.1 p.2 0 + ∫ s in (0 : ℝ)..t, I f (p.1 + s • p.2) p.2 s :=
  hsol.2.2.1.integral_eq p.1 p.2 ht (char_intervalIntegrable hsol ht hG_bound p)

private lemma integrable_char_timeIntegral_weight {n : ℕ} {I : KOp n}
    {f : RVec n → RVec n → ℝ → ℝ} (hsol : IsMesoscopicSolution I f) {t : ℝ} (ht : 0 ≤ t)
    {G : Phase n → ℝ} (hG_bound : ∀ p, ∀ s ∈ Set.Icc (0 : ℝ) t, |I f (p.1 + s • p.2) p.2 s| ≤ G p)
    {w : Phase n → ℝ} (hw_meas : Measurable w) (hw_dom : Integrable (fun p ↦ G p * |w p|) volume) :
    Integrable (fun p ↦ (∫ s in (0 : ℝ)..t, I f (p.1 + s • p.2) p.2 s) * w p) volume := by
  refine (hw_dom.const_mul t).mono' (((by
    simp_rw [intervalIntegral.integral_of_le ht]
    exact hsol.2.2.2.1.stronglyMeasurable.integral_prod_right' :
      StronglyMeasurable fun p : Phase n ↦ ∫ s in (0 : ℝ)..t, I f (p.1 + s • p.2) p.2 s)).mul
      hw_meas.stronglyMeasurable).aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
  have h_norm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
    (C := G p) fun s hs ↦ by
      rw [Set.uIoc_of_le ht] at hs; rw [Real.norm_eq_abs]
      exact hG_bound p s (Set.Ioc_subset_Icc_self hs)
  rw [sub_zero, abs_of_nonneg ht] at h_norm; rw [norm_mul, Real.norm_eq_abs (w p)]
  exact (mul_le_mul_of_nonneg_right h_norm (abs_nonneg _)).trans_eq (by ring)

private lemma integral_charInteraction_weight_eq_zero {n : ℕ} {I : KOp n}
    {f : RVec n → RVec n → ℝ → ℝ} (hsol : IsMesoscopicSolution I f) {t : ℝ} (ht : 0 ≤ t)
    {w D : Phase n → ℝ} (hw_meas : Measurable w) (hD_int : Integrable D volume)
    (hw_bound : ∀ p, ∀ s ∈ Set.Icc (0 : ℝ) t, |I f (p.1 + s • p.2) p.2 s| * |w p| ≤ D p)
    (hw_zero : ∀ x (s : ℝ), 0 ≤ s → (∫ ξ, I f x ξ s * w (x + (-s) • ξ, ξ)) = 0) :
    (∫ p, (∫ s in (0 : ℝ)..t, I f (p.1 + s • p.2) p.2 s) * w p) = 0 := by
  rw [show (fun p : Phase n ↦ (∫ s in (0 : ℝ)..t, I f (p.1 + s • p.2) p.2 s) * w p) =
      fun p ↦ ∫ s in Set.Ioc (0 : ℝ) t, I f (p.1 + s • p.2) p.2 s * w p from
    funext fun p ↦ by rw [intervalIntegral.integral_of_le ht, ← integral_mul_const]]
  have h_joint_int : Integrable (fun q : Phase n × ℝ ↦ I f (q.1.1 + q.2 • q.1.2) q.1.2 q.2 * w q.1)
      (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) t))) := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) t)) := ⟨by simp [Real.volume_Ioc]⟩
    refine (hD_int.mul_prod (integrable_const (1 : ℝ))).mono'
      (hsol.2.2.2.1.mul (hw_meas.comp measurable_fst)).aestronglyMeasurable
      ((Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)).mono
        fun q hs ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_one]
    exact hw_bound q.1 q.2 (Set.Ioc_subset_Icc_self hs)
  rw [integral_integral_swap h_joint_int]
  refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
  rw [show (fun p : Phase n ↦ I f (p.1 + s • p.2) p.2 s * w p) =
      fun p : Phase n ↦ I f (p.1 + s • p.2) p.2 s * w ((p.1 + s • p.2) + (-s) • p.2, p.2) from
      funext fun p ↦ by simp [neg_smul, add_assoc],
    integral_comp_charShift s (fun p ↦ I f p.1 p.2 s * w (p.1 + (-s) • p.2, p.2)),
    Measure.volume_eq_prod, integral_prod _ (by
      refine (integrable_comp_charShift_iff s).mp ?_
      rw [show (fun p : Phase n ↦
          I f (p.1 + s • p.2) p.2 s * w ((p.1 + s • p.2) + (-s) • p.2, p.2)) =
          fun p ↦ I f (p.1 + s • p.2) p.2 s * w p from
          funext fun p ↦ by simp [neg_smul, add_assoc]]
      refine hD_int.mono' ((hsol.2.2.2.1.comp (measurable_id.prodMk measurable_const)).mul
        hw_meas).aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact hw_bound p s (Set.Ioc_subset_Icc_self hs))]
  exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x ↦ hw_zero x s hs.1.le)

/-- Non-negativity of total mass at every `t ≥ 0`. -/
theorem IsMesoscopicSolution.nonneg_totalMass {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ totalMass f t :=
  integral_nonneg fun p ↦ hsol.1 p.1 p.2 t ht

/-- Non-negativity of total kinetic energy at every `t ≥ 0`. -/
theorem IsMesoscopicSolution.nonneg_totalEnergy {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ totalEnergy f t :=
  integral_nonneg fun p ↦ mul_nonneg (hsol.1 p.1 p.2 t ht) (sq_nonneg _)

/-- Phase-space integrability of `p ↦ f p.1 p.2 t` at every `t ≥ 0`. -/
theorem IsMesoscopicSolution.integrable_timeSlice {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ f p.1 p.2 t)
      volume := by
  obtain ⟨G, hG, _, hG_bound⟩ := hsol.2.2.2.2.1 t ht
  rw [← integrable_comp_charShift_iff t, show (fun p : Phase n ↦ f (p.1 + t • p.2) p.2 t) =
      fun p ↦ f p.1 p.2 0 + ∫ s in (0 : ℝ)..t, I f (p.1 + s • p.2) p.2 s from
      funext fun p ↦ char_integral_eq_of_bound hsol ht hG_bound p]
  have h_int := integrable_char_timeIntegral_weight hsol ht hG_bound (w := fun _ ↦ (1 : ℝ))
    measurable_const (by simpa using hG)
  simp only [mul_one] at h_int; exact hsol.2.2.2.2.2.1.add h_int

/-- Phase-space integrability of `p ↦ f p.1 p.2 t * ‖p.2‖ ^ 2` at every `t ≥ 0`. -/
theorem IsMesoscopicSolution.integrable_timeSlice_energy {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      f p.1 p.2 t * ‖p.2‖ ^ 2) volume := by
  obtain ⟨G, _, hG_en, hG_bound⟩ := hsol.2.2.2.2.1 t ht
  rw [← integrable_comp_charShift_iff t,
    show (fun p : Phase n ↦ f (p.1 + t • p.2) p.2 t * ‖p.2‖ ^ 2) = fun p ↦
      f p.1 p.2 0 * ‖p.2‖ ^ 2 + (∫ s in (0 : ℝ)..t, I f (p.1 + s • p.2) p.2 s) * ‖p.2‖ ^ 2 from
      funext fun p ↦ by rw [char_integral_eq_of_bound hsol ht hG_bound p, add_mul]]
  exact hsol.2.2.2.2.2.2.add (integrable_char_timeIntegral_weight hsol ht hG_bound
    (continuous_snd.norm.pow 2).measurable
    (by simpa [fun p : Phase n ↦ abs_of_nonneg (sq_nonneg ‖p.2‖)] using hG_en))

/-- Phase-space integrability of `p ↦ f p.1 p.2 t * p.2 i` at every `t ≥ 0`. -/
theorem IsMesoscopicSolution.integrable_timeSlice_momentum {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) {t : ℝ} (ht : 0 ≤ t) (i : Fin n) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      f p.1 p.2 t * p.2 i) volume := by
  have hf := hsol.integrable_timeSlice ht; have hf_en := hsol.integrable_timeSlice_energy ht
  refine (hf.add hf_en).mono' (hf.aestronglyMeasurable.mul
    ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp continuous_snd).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p ↦ ?_)
  have hf_nn := hsol.1 p.1 p.2 t ht
  have h_coord : |p.2 i| ≤ ‖p.2‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p.2 i
  have h_norm : ‖p.2‖ ≤ 1 + ‖p.2‖ ^ 2 := by nlinarith [sq_nonneg (‖p.2‖ - 1)]
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hf_nn, Real.norm_eq_abs]; dsimp only [Pi.add_apply]
  exact (mul_le_mul_of_nonneg_left (h_coord.trans h_norm) hf_nn).trans_eq (by ring)

private lemma conserved_velocity_moment {n : ℕ} {I : KOp n} {f : RVec n → RVec n → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) {t : ℝ} (ht : 0 ≤ t) {φ : RVec n → ℝ}
    (hφ_meas : Measurable φ) (hφ_init : Integrable (fun p : Phase n ↦ f p.1 p.2 0 * φ p.2) volume)
    {G : Phase n → ℝ} (hG_dom : Integrable (fun p ↦ G p * |φ p.2|) volume)
    (hG_bound : ∀ p, ∀ s ∈ Set.Icc (0 : ℝ) t, |I f (p.1 + s • p.2) p.2 s| ≤ G p)
    (hφ_zero : ∀ x (s : ℝ), 0 ≤ s → (∫ ξ, I f x ξ s * φ ξ) = 0) :
    (∫ p : Phase n, f p.1 p.2 t * φ p.2) = ∫ p : Phase n, f p.1 p.2 0 * φ p.2 := by
  rw [← integral_comp_charShift t (fun p ↦ f p.1 p.2 t * φ p.2)]
  have h_eq : (fun p : Phase n ↦ f (p.1 + t • p.2) p.2 t * φ p.2) =
      fun p ↦ f p.1 p.2 0 * φ p.2 + (∫ s in (0 : ℝ)..t, I f (p.1 + s • p.2) p.2 s) * φ p.2 :=
    funext fun p ↦ by rw [char_integral_eq_of_bound hsol ht hG_bound p, add_mul]
  have h_err_int : Integrable (fun p : Phase n ↦
      (∫ s in (0 : ℝ)..t, I f (p.1 + s • p.2) p.2 s) * φ p.2) volume :=
    integrable_char_timeIntegral_weight hsol ht hG_bound (hφ_meas.comp measurable_snd) hG_dom
  rw [h_eq, integral_add hφ_init h_err_int, integral_charInteraction_weight_eq_zero hsol ht
    (w := fun p ↦ φ p.2) (D := fun p ↦ G p * |φ p.2|) (hφ_meas.comp measurable_snd) hG_dom
    (fun p s hs ↦ mul_le_mul_of_nonneg_right (hG_bound p s hs) (abs_nonneg _)) hφ_zero, add_zero]

/-- Conservation of total mass `M(t) = M(0)` for `t ≥ 0`. -/
theorem IsMesoscopicSolution.totalMass_eq {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) {t : ℝ} (ht : 0 ≤ t) : totalMass f t = totalMass f 0 := by
  obtain ⟨G, hG, _, hG_bound⟩ := hsol.2.2.2.2.1 t ht
  simpa [totalMass] using conserved_velocity_moment hsol ht (φ := fun _ ↦ (1 : ℝ)) measurable_const
    (by simpa using hsol.2.2.2.2.2.1) (by simpa using hG) hG_bound
    (fun x s hs ↦ by simpa using hsol.2.1.integral_mass_eq_zero x hs)

/-- Conservation of total kinetic energy `E(t) = E(0)` for `t ≥ 0`. -/
theorem IsMesoscopicSolution.totalEnergy_eq {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) {t : ℝ} (ht : 0 ≤ t) :
    totalEnergy f t = totalEnergy f 0 := by
  obtain ⟨G, _, hG_en, hG_bound⟩ := hsol.2.2.2.2.1 t ht
  simpa [totalEnergy] using conserved_velocity_moment hsol ht
    (φ := fun ξ : RVec n ↦ ‖ξ‖ ^ 2) (continuous_norm.pow 2).measurable hsol.2.2.2.2.2.2
    (by simpa [fun p : Phase n ↦ abs_of_nonneg (sq_nonneg ‖p.2‖)] using hG_en)
    hG_bound (fun x s hs ↦ hsol.2.1.integral_energy_eq_zero x hs)

/-- Conservation of `i`-th total momentum `Vᵢ(t) = Vᵢ(0)` for `t ≥ 0`. -/
theorem IsMesoscopicSolution.totalMomentum_eq {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) {t : ℝ} (ht : 0 ≤ t) (i : Fin n) :
    totalMomentum f t i = totalMomentum f 0 i := by
  obtain ⟨G, hG, hG_en, hG_bound⟩ := hsol.2.2.2.2.1 t ht
  have hG_mom : Integrable (fun p : Phase n ↦ G p * |p.2 i|) volume := by
    refine (hG.add hG_en).mono' (hG.aestronglyMeasurable.mul
      ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp
        continuous_snd).norm.aestronglyMeasurable) (Filter.Eventually.of_forall fun p ↦ ?_)
    have hG_nn : 0 ≤ G p := (abs_nonneg _).trans (hG_bound p 0 ⟨le_rfl, ht⟩)
    have h_coord : |p.2 i| ≤ ‖p.2‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p.2 i
    have h_norm : ‖p.2‖ ≤ 1 + ‖p.2‖ ^ 2 := by nlinarith [sq_nonneg (‖p.2‖ - 1)]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hG_nn (abs_nonneg _))]
    dsimp only [Pi.add_apply]
    exact (mul_le_mul_of_nonneg_left (h_coord.trans h_norm) hG_nn).trans_eq (by ring)
  simpa [totalMomentum] using conserved_velocity_moment hsol ht
    (φ := fun ξ : RVec n ↦ ξ i) (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable
    (hsol.integrable_timeSlice_momentum le_rfl i) hG_mom hG_bound
    (fun x s hs ↦ hsol.2.1.integral_momentum_eq_zero x hs i)

end MacroscopicObservables

/-! ### Spatial localization and single-particle uncertainty estimates -/

section SpatialLocalization

/-- Finite second spatial moment at time `0` together with locally time-uniform integrable
spatial-weighted characteristic bounds on the interaction operator. -/
@[expose] def HasSpatialLocalization {n : ℕ}
    (I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
    f p.1 p.2 0 * ‖p.1‖ ^ 2) volume ∧
  ∀ T : ℝ, 0 ≤ T → ∃ G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ,
    Integrable G volume ∧
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      G p * ‖p.1‖ ^ 2) volume ∧
    ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), ∀ s ∈ Set.Icc (0 : ℝ) T,
      |I f (p.1 + s • p.2) p.2 s| ≤ G p

/-- Unfolding characterization of `HasSpatialLocalization`. -/
@[simp, grind =]
theorem hasSpatialLocalization_iff {n : ℕ}
    (I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    HasSpatialLocalization I f ↔
      Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        f p.1 p.2 0 * ‖p.1‖ ^ 2) volume ∧
      ∀ T : ℝ, 0 ≤ T → ∃ G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ,
        Integrable G volume ∧
        Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          G p * ‖p.1‖ ^ 2) volume ∧
        ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), ∀ s ∈ Set.Icc (0 : ℝ) T,
          |I f (p.1 + s • p.2) p.2 s| ≤ G p := Iff.rfl

private lemma abs_inner_le_norm_sq_add {n : ℕ} (x ξ : RVec n) :
    |inner ℝ x ξ| ≤ ‖x‖ ^ 2 + ‖ξ‖ ^ 2 := by
  have h₁ := abs_real_inner_le_norm x ξ; nlinarith [sq_nonneg (‖x‖ - ‖ξ‖)]

private lemma norm_mul_norm_le_norm_sq_add {n : ℕ} (x ξ : RVec n) :
    ‖x‖ * ‖ξ‖ ≤ ‖x‖ ^ 2 + ‖ξ‖ ^ 2 := by
  nlinarith [sq_nonneg (‖x‖ - ‖ξ‖), norm_nonneg x, norm_nonneg ξ]

private lemma norm_le_one_add_sq {n : ℕ} (ξ : RVec n) : ‖ξ‖ ≤ 1 + ‖ξ‖ ^ 2 := by
  nlinarith [sq_nonneg (‖ξ‖ - 1)]

private lemma quadForm_abs_le {n : ℕ} (x ξ : RVec n) (a b c : ℝ) :
    |a * ‖x‖ ^ 2 + b * ‖ξ‖ ^ 2 + c * inner ℝ x ξ| ≤
      (|a| + |c|) * ‖x‖ ^ 2 + (|b| + |c|) * ‖ξ‖ ^ 2 := by
  have h2 := abs_add_le (a * ‖x‖ ^ 2) (b * ‖ξ‖ ^ 2)
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖x‖), abs_of_nonneg (sq_nonneg ‖ξ‖)] at h2
  have h3 := (abs_mul c (inner ℝ x ξ)).trans_le
    (mul_le_mul_of_nonneg_left (abs_inner_le_norm_sq_add x ξ) (abs_nonneg c))
  linarith [abs_add_le (a * ‖x‖ ^ 2 + b * ‖ξ‖ ^ 2) (c * inner ℝ x ξ)]

private lemma norm_add_smul_sq_le {n : ℕ} (x ξ : RVec n) (t : ℝ) :
    ‖x + t • ξ‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * t ^ 2 * ‖ξ‖ ^ 2 := by
  have h₂ := pow_le_pow_left₀ (norm_nonneg (x + t • ξ))
    ((norm_add_le x (t • ξ)).trans_eq (by rw [norm_smul, Real.norm_eq_abs])) 2
  nlinarith [sq_nonneg (‖x‖ - |t| * ‖ξ‖), sq_abs t]

private lemma integrable_linear_comb {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (a b : ℝ) :
    Integrable (fun p ↦ a * f p + b * g p) μ := (hf.const_mul a).add (hg.const_mul b)

private lemma integrable_add_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    Integrable (fun p ↦ f p + g p - h p) μ := (hf.add hg).sub hh

/-- Phase-space integrability of `p ↦ f p.1 p.2 t * ‖p.1‖ ^ 2` at every `t ≥ 0` under spatial
localization. -/
theorem IsMesoscopicSolution.integrable_timeSlice_space_sq {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) (hloc : HasSpatialLocalization I f) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      f p.1 p.2 t * ‖p.1‖ ^ 2) volume := by
  obtain ⟨G₁, _, _, hG₁_bound⟩ := hsol.2.2.2.2.1 t ht
  obtain ⟨G₂, _, hG₂_sp, hG₂_bound⟩ := hloc.2 t ht
  refine (integrable_comp_charShift_iff t).mp ?_
  have h_base : Integrable (fun p : Phase n ↦ f (p.1 + t • p.2) p.2 t * ‖p.1‖ ^ 2) volume := by
    rw [show (fun p : Phase n ↦ f (p.1 + t • p.2) p.2 t * ‖p.1‖ ^ 2) = fun p ↦
      f p.1 p.2 0 * ‖p.1‖ ^ 2 + (∫ s in (0 : ℝ)..t, I f (p.1 + s • p.2) p.2 s) * ‖p.1‖ ^ 2 from
      funext fun p ↦ by rw [char_integral_eq_of_bound hsol ht hG₁_bound p, add_mul]]
    exact hloc.1.add (integrable_char_timeIntegral_weight hsol ht hG₂_bound
      (continuous_fst.norm.pow 2).measurable (hG₂_sp.congr (Filter.Eventually.of_forall fun p ↦ by
        dsimp only; rw [abs_of_nonneg (sq_nonneg ‖p.1‖)])))
  refine (integrable_linear_comb h_base
    ((integrable_comp_charShift_iff t).mpr (hsol.integrable_timeSlice_energy ht))
    2 (2 * t ^ 2)).mono' (((integrable_comp_charShift_iff t).mpr
      (hsol.integrable_timeSlice ht)).aestronglyMeasurable.mul
      (by fun_prop : Measurable (fun p : Phase n ↦ ‖p.1 + t • p.2‖ ^ 2)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p ↦ ?_)
  have hf_nn := hsol.1 (p.1 + t • p.2) p.2 t ht
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hf_nn, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg ‖p.1 + t • p.2‖)]
  exact (mul_le_mul_of_nonneg_left (norm_add_smul_sq_le p.1 p.2 t) hf_nn).trans_eq (by ring)

/-- Phase-space integrability of `p ↦ f p.1 p.2 t * ⟪p.1, p.2⟫` at every `t ≥ 0` under spatial
localization. -/
theorem IsMesoscopicSolution.integrable_timeSlice_angularMomentum {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) (hloc : HasSpatialLocalization I f) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      f p.1 p.2 t * inner ℝ p.1 p.2) volume := by
  refine (integrable_linear_comb (hsol.integrable_timeSlice_space_sq hloc ht)
    (hsol.integrable_timeSlice_energy ht) 1 1).mono'
    ((hsol.integrable_timeSlice ht).aestronglyMeasurable.mul
      isBoundedBilinearMap_inner.continuous.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p ↦ ?_)
  have hf_nn := hsol.1 p.1 p.2 t ht
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hf_nn, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (abs_inner_le_norm_sq_add p.1 p.2) hf_nn).trans_eq (by ring)

/-- Phase-space integrability of `p ↦ f p.1 p.2 t * (‖p.1‖ * ‖p.2‖)` at every `t ≥ 0` under
spatial localization. -/
theorem IsMesoscopicSolution.integrable_timeSlice_uncertainty {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) (hloc : HasSpatialLocalization I f) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      f p.1 p.2 t * (‖p.1‖ * ‖p.2‖)) volume := by
  refine (integrable_linear_comb (hsol.integrable_timeSlice_space_sq hloc ht)
    (hsol.integrable_timeSlice_energy ht) 1 1).mono'
    ((hsol.integrable_timeSlice ht).aestronglyMeasurable.mul
      (continuous_fst.norm.mul continuous_snd.norm).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p ↦ ?_)
  have hf_nn := hsol.1 p.1 p.2 t ht
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hf_nn, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact (mul_le_mul_of_nonneg_left (norm_mul_norm_le_norm_sq_add p.1 p.2) hf_nn).trans_eq (by ring)

/-- Single-particle angular momentum `A(t) = ∬ f(x, ξ, t) ⟪x, ξ⟫ dx dξ`. -/
@[expose] noncomputable def singleAngularMomentum {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), f p.1 p.2 t * inner ℝ p.1 p.2

/-- Unfolding identity for `singleAngularMomentum`. -/
theorem singleAngularMomentum_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t : ℝ) :
    singleAngularMomentum f t = ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      f p.1 p.2 t * inner ℝ p.1 p.2 := rfl

/-- Single-particle uncertainty `U(t) = ∬ f(x, ξ, t) ‖x‖ ‖ξ‖ dx dξ`. -/
@[expose] noncomputable def singleUncertainty {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), f p.1 p.2 t * (‖p.1‖ * ‖p.2‖)

/-- Unfolding identity for `singleUncertainty`. -/
theorem singleUncertainty_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t : ℝ) :
    singleUncertainty f t = ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      f p.1 p.2 t * (‖p.1‖ * ‖p.2‖) := rfl

/-- Single-particle relative angular norm `‖f‖_G = sup_{t ≥ 0} (U(t) - A(t))`. -/
@[expose] noncomputable def singleRelAngularNorm {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ t : ℝ, 0 ≤ t ∧ r = singleUncertainty f t - singleAngularMomentum f t}

/-- Unfolding identity for `singleRelAngularNorm`. -/
theorem singleRelAngularNorm_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    singleRelAngularNorm f = sSup {r : ℝ | ∃ t : ℝ, 0 ≤ t ∧
      r = singleUncertainty f t - singleAngularMomentum f t} := rfl

private lemma measurable_quadForm {n : ℕ} (a b c : ℝ) :
    Measurable (fun p : Phase n ↦ a * ‖p.1‖ ^ 2 + b * ‖p.2‖ ^ 2 + c * inner ℝ p.1 p.2) := by
  fun_prop

private lemma integrable_charInteraction_quadratic {n : ℕ} {I : KOp n}
    {f : RVec n → RVec n → ℝ → ℝ} (hsol : IsMesoscopicSolution I f)
    (hloc : HasSpatialLocalization I f) {t : ℝ} (ht : 0 ≤ t) (a b c : ℝ) :
    Integrable (fun p : Phase n ↦ (∫ s in (0 : ℝ)..t, I f (p.1 + s • p.2) p.2 s) *
      (a * ‖p.1‖ ^ 2 + b * ‖p.2‖ ^ 2 + c * inner ℝ p.1 p.2)) volume := by
  obtain ⟨G₁, _, hG₁_en, hG₁_bound⟩ := hsol.2.2.2.2.1 t ht
  obtain ⟨G₂, _, hG₂_sp, hG₂_bound⟩ := hloc.2 t ht
  refine (integrable_linear_comb hG₂_sp hG₁_en (t * (|a| + |c|)) (t * (|b| + |c|))).mono'
    (((by simp_rw [intervalIntegral.integral_of_le ht]
          exact hsol.2.2.2.1.stronglyMeasurable.integral_prod_right' :
        StronglyMeasurable fun p : Phase n ↦ ∫ s in (0 : ℝ)..t, I f (p.1 + s • p.2) p.2 s)).mul
      (measurable_quadForm a b c).stronglyMeasurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ ?_)
  have h_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
    (C := min (G₂ p) (G₁ p)) fun s hs ↦ by
      rw [Set.uIoc_of_le ht] at hs; rw [Real.norm_eq_abs]
      exact le_min (hG₂_bound p s (Set.Ioc_subset_Icc_self hs))
        (hG₁_bound p s (Set.Ioc_subset_Icc_self hs))
  rw [sub_zero, abs_of_nonneg ht, Real.norm_eq_abs] at h_le; simp only [norm_mul, Real.norm_eq_abs]
  linarith [mul_le_mul h_le (quadForm_abs_le p.1 p.2 a b c) (abs_nonneg _)
      (mul_nonneg ((abs_nonneg _).trans (le_min (hG₂_bound p 0 ⟨le_rfl, ht⟩)
        (hG₁_bound p 0 ⟨le_rfl, ht⟩))) ht),
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_left (G₂ p) (G₁ p))
      (sq_nonneg ‖p.1‖)) (show 0 ≤ t * (|a| + |c|) by positivity),
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_right (G₂ p) (G₁ p))
      (sq_nonneg ‖p.2‖)) (show 0 ≤ t * (|b| + |c|) by positivity)]

private lemma integral_charInteraction_quadratic_eq_zero {n : ℕ} {I : KOp n}
    {f : RVec n → RVec n → ℝ → ℝ} (hsol : IsMesoscopicSolution I f)
    (hloc : HasSpatialLocalization I f) {t : ℝ} (ht : 0 ≤ t) (a b c : ℝ) :
    (∫ p : Phase n, (∫ s in (0 : ℝ)..t, I f (p.1 + s • p.2) p.2 s) *
      (a * ‖p.1‖ ^ 2 + b * ‖p.2‖ ^ 2 + c * inner ℝ p.1 p.2)) = 0 := by
  obtain ⟨G₁, _, hG₁_en, hG₁_bound⟩ := hsol.2.2.2.2.1 t ht
  obtain ⟨G₂, _, hG₂_sp, hG₂_bound⟩ := hloc.2 t ht
  refine integral_charInteraction_weight_eq_zero hsol ht (measurable_quadForm a b c)
    (integrable_linear_comb hG₂_sp hG₁_en (|a| + |c|) (|b| + |c|)) (fun p s hs ↦ ?_)
    (fun x s hs_s ↦ ?_)
  · linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hG₂_bound p s hs)
        (sq_nonneg ‖p.1‖)) (show 0 ≤ |a| + |c| by positivity),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hG₁_bound p s hs)
        (sq_nonneg ‖p.2‖)) (show 0 ≤ |b| + |c| by positivity),
      mul_le_mul_of_nonneg_left (quadForm_abs_le p.1 p.2 a b c)
        (abs_nonneg (I f (p.1 + s • p.2) p.2 s))]
  · rw [show (fun ξ : RVec n ↦
        I f x ξ s * (a * ‖x + (-s) • ξ‖ ^ 2 + b * ‖ξ‖ ^ 2 + c * inner ℝ (x + (-s) • ξ) ξ)) =
        fun ξ ↦ (a * ‖x‖ ^ 2) * I f x ξ s + (a * s ^ 2 + b - c * s) * (I f x ξ s * ‖ξ‖ ^ 2) +
          (c - 2 * a * s) * (I f x ξ s * inner ℝ x ξ) from funext fun ξ ↦ by
      have h_norm : ‖x + (-s) • ξ‖ ^ 2 = ‖x‖ ^ 2 - 2 * s * inner ℝ x ξ + s ^ 2 * ‖ξ‖ ^ 2 := by
        rw [neg_smul, ← sub_eq_add_neg, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
          real_inner_smul_right]; nlinarith [sq_abs s]
      have h_inn : inner ℝ (x + (-s) • ξ) ξ = inner ℝ x ξ - s * ‖ξ‖ ^ 2 := by
        rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
      rw [h_norm, h_inn]; ring]
    have hI := hsol.2.1
    have h_m := (hI.integrable_mass x hs_s).const_mul (a * ‖x‖ ^ 2)
    have h_e := (hI.integrable_energy x hs_s).const_mul (a * s ^ 2 + b - c * s)
    have h_me : Integrable (fun ξ ↦ (a * ‖x‖ ^ 2) * I f x ξ s +
        (a * s ^ 2 + b - c * s) * (I f x ξ s * ‖ξ‖ ^ 2)) volume := h_m.add h_e
    have h_in := (hI.integrable_inner x x hs_s).const_mul (c - 2 * a * s)
    have h_sum12 : (∫ ξ : RVec n, (a * ‖x‖ ^ 2) * I f x ξ s +
        (a * s ^ 2 + b - c * s) * (I f x ξ s * ‖ξ‖ ^ 2)) = 0 := by
      rw [integral_add h_m h_e, integral_const_mul, integral_const_mul,
        hI.integral_mass_eq_zero x hs_s, hI.integral_energy_eq_zero x hs_s]; ring
    rw [integral_add h_me h_in, h_sum12, zero_add, integral_const_mul,
      hI.integral_inner_eq_zero x x hs_s, mul_zero]

/-- Linear evolution of single-particle angular momentum `A(t) = A(0) + t E(0)` for `t ≥ 0`. -/
theorem IsMesoscopicSolution.singleAngularMomentum_eq {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) (hloc : HasSpatialLocalization I f)
    {t : ℝ} (ht : 0 ≤ t) :
    singleAngularMomentum f t = singleAngularMomentum f 0 + t * totalEnergy f 0 := by
  obtain ⟨G₁, _, _, hG₁_bound⟩ := hsol.2.2.2.2.1 t ht
  rw [singleAngularMomentum, ← integral_comp_charShift (n := n) t]
  have h_split : (fun p : Phase n ↦ f (p.1 + t • p.2) p.2 t * inner ℝ (p.1 + t • p.2) p.2) =
      fun p ↦ f (p.1 + t • p.2) p.2 t * inner ℝ p.1 p.2 +
        t * (f (p.1 + t • p.2) p.2 t * ‖p.2‖ ^ 2) :=
    funext fun p ↦ by rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
  have h_char_eq : (fun p : Phase n ↦ f (p.1 + t • p.2) p.2 t * inner ℝ p.1 p.2) =
      fun p ↦ f p.1 p.2 0 * inner ℝ p.1 p.2 +
        (∫ s in (0 : ℝ)..t, I f (p.1 + s • p.2) p.2 s) * inner ℝ p.1 p.2 :=
    funext fun p ↦ by rw [char_integral_eq_of_bound hsol ht hG₁_bound p, add_mul]
  have h_err_int : Integrable (fun p : Phase n ↦
      (∫ s in (0 : ℝ)..t, I f (p.1 + s • p.2) p.2 s) * inner ℝ p.1 p.2) volume := by
    simpa only [zero_mul, zero_add, one_mul] using
      integrable_charInteraction_quadratic hsol hloc ht 0 0 1
  have h_ang0 := hsol.integrable_timeSlice_angularMomentum hloc le_rfl
  rw [h_split, integral_add (by rw [h_char_eq]; exact h_ang0.add h_err_int)
      (((integrable_comp_charShift_iff (n := n) t).mpr
        (hsol.integrable_timeSlice_energy ht)).const_mul t), integral_const_mul,
    integral_comp_charShift (n := n) t (fun p ↦ f p.1 p.2 t * ‖p.2‖ ^ 2),
    ← totalEnergy_def, hsol.totalEnergy_eq ht, h_char_eq, integral_add h_ang0 h_err_int,
    show (∫ p : Phase n, (∫ s in (0 : ℝ)..t, I f (p.1 + s • p.2) p.2 s) * inner ℝ p.1 p.2) = 0 by
      simpa only [zero_mul, zero_add, one_mul] using
        integral_charInteraction_quadratic_eq_zero hsol hloc ht 0 0 1,
    add_zero, singleAngularMomentum_def]

/-- Single-particle relative angular norm a priori bound:
`‖f‖_G ≤ ∬ f(x, ξ, 0) ‖x‖² dx dξ + E(0) - A(0)`. -/
theorem IsMesoscopicSolution.singleRelAngularNorm_le {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) (hloc : HasSpatialLocalization I f) :
    singleRelAngularNorm f ≤
      (∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), f p.1 p.2 0 * ‖p.1‖ ^ 2) +
        totalEnergy f 0 - singleAngularMomentum f 0 := by
  refine csSup_le ⟨singleUncertainty f 0 - singleAngularMomentum f 0, 0, le_rfl, rfl⟩ ?_
  rintro r ⟨t, ht, rfl⟩; obtain ⟨G₁, _, _, hG₁_bound⟩ := hsol.2.2.2.2.1 t ht
  let Q : Phase n → ℝ := fun p ↦ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 - inner ℝ p.1 p.2
  have hQ_eq : Q = fun p ↦ 1 * ‖p.1‖ ^ 2 + 1 * ‖p.2‖ ^ 2 + (-1) * inner ℝ p.1 p.2 :=
    funext fun p ↦ by dsimp [Q]; ring
  have h_eq0 : (fun p : Phase n ↦ f p.1 p.2 0 * Q p) =
      fun p ↦ f p.1 p.2 0 * ‖p.1‖ ^ 2 + f p.1 p.2 0 * ‖p.2‖ ^ 2 - f p.1 p.2 0 * inner ℝ p.1 p.2 :=
    funext fun p ↦ by dsimp [Q]; ring
  have h12_0 : Integrable (fun p : Phase n ↦
      f p.1 p.2 0 * ‖p.1‖ ^ 2 + f p.1 p.2 0 * ‖p.2‖ ^ 2) volume := hloc.1.add hsol.2.2.2.2.2.2
  have h_rhs0_int : Integrable (fun p : Phase n ↦ f p.1 p.2 0 * Q p) volume := by
    rw [h_eq0]; exact integrable_add_sub hloc.1 hsol.2.2.2.2.2.2
      (hsol.integrable_timeSlice_angularMomentum hloc le_rfl)
  have h_err_int : Integrable (fun p : Phase n ↦
      (∫ s in (0 : ℝ)..t, I f (p.1 + s • p.2) p.2 s) * Q p) volume := by
    rw [hQ_eq]; exact integrable_charInteraction_quadratic hsol hloc ht 1 1 (-1)
  have h_eq : (fun p : Phase n ↦ f (p.1 + t • p.2) p.2 t * Q p) =
      fun p ↦ f p.1 p.2 0 * Q p + (∫ s in (0 : ℝ)..t, I f (p.1 + s • p.2) p.2 s) * Q p :=
    funext fun p ↦ by rw [char_integral_eq_of_bound hsol ht hG₁_bound p, add_mul]
  have h_rhs_int : Integrable (fun p : Phase n ↦ f (p.1 + t • p.2) p.2 t * Q p) volume := by
    rw [h_eq]; exact h_rhs0_int.add h_err_int
  have h_lhs_int : Integrable (fun p : Phase n ↦
      f (p.1 + t • p.2) p.2 t * (‖p.1 + t • p.2‖ * ‖p.2‖ - inner ℝ (p.1 + t • p.2) p.2)) volume :=
    (integrable_comp_charShift_iff
      (g := fun p : Phase n ↦ f p.1 p.2 t * (‖p.1‖ * ‖p.2‖ - inner ℝ p.1 p.2)) t).mpr
      (((hsol.integrable_timeSlice_uncertainty hloc ht).sub
        (hsol.integrable_timeSlice_angularMomentum hloc ht)).congr
        (Filter.Eventually.of_forall fun p ↦ by simp only [Pi.sub_apply]; ring))
  rw [singleUncertainty, singleAngularMomentum,
    ← integral_sub (hsol.integrable_timeSlice_uncertainty hloc ht)
      (hsol.integrable_timeSlice_angularMomentum hloc ht), ← integral_comp_charShift t]
  refine (integral_mono (h_lhs_int.congr (Filter.Eventually.of_forall fun p ↦ mul_sub _ _ _))
    h_rhs_int fun p ↦ (mul_le_mul_of_nonneg_left ?_
      (hsol.1 (p.1 + t • p.2) p.2 t ht)).trans_eq' (mul_sub _ _ _)).trans_eq ?_
  · have h_tri := (norm_add_le p.1 (t • p.2)).trans_eq
      (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht])
    have h_inn : inner ℝ (p.1 + t • p.2) p.2 = inner ℝ p.1 p.2 + t * ‖p.2‖ ^ 2 := by
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have h_amgm := norm_mul_norm_le_norm_sq_add p.1 p.2; dsimp [Q]; nlinarith [norm_nonneg p.2]
  · rw [h_eq, integral_add h_rhs0_int h_err_int,
      show (∫ p : Phase n, (∫ s in (0 : ℝ)..t, I f (p.1 + s • p.2) p.2 s) * Q p) = 0 by
        rw [hQ_eq]; exact integral_charInteraction_quadratic_eq_zero hsol hloc ht 1 1 (-1),
      add_zero, h_eq0, integral_sub h12_0 (hsol.integrable_timeSlice_angularMomentum hloc le_rfl),
      integral_add hloc.1 hsol.2.2.2.2.2.2, totalEnergy_def, singleAngularMomentum_def]

/-- Divergence of single-particle uncertainty `U(t) → +∞` as `t → +∞` whenever initial kinetic
energy `E(0)` is strictly positive. -/
theorem IsMesoscopicSolution.tendsto_singleUncertainty_atTop {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) (hloc : HasSpatialLocalization I f)
    (hE : 0 < totalEnergy f 0) : Tendsto (singleUncertainty f) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_left atTop
    (singleAngularMomentum f 0) (tendsto_id.atTop_mul_const hE))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  dsimp only [id_eq]; rw [← hsol.singleAngularMomentum_eq hloc ht]
  exact integral_mono (hsol.integrable_timeSlice_angularMomentum hloc ht)
    (hsol.integrable_timeSlice_uncertainty hloc ht) fun p ↦
      mul_le_mul_of_nonneg_left (real_inner_le_norm p.1 p.2) (hsol.1 p.1 p.2 t ht)

end SpatialLocalization

/-! ### Single-particle kinetic Morawetz estimate -/

section KineticMorawetz

private lemma aestronglyMeasurable_charShift_prod {n : ℕ} {I : KOp n}
    {f : RVec n → RVec n → ℝ → ℝ} (hsol : IsMesoscopicSolution I f) {T : ℝ} (hT : 0 ≤ T) :
    AEStronglyMeasurable (fun q : Phase n × ℝ ↦ f (q.1.1 + q.2 • q.1.2) q.1.2 q.2)
      (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) T))) := by
  obtain ⟨G₁, _, _, hG₁_bound⟩ := hsol.2.2.2.2.1 T hT
  have h_ind_meas : Measurable (fun r : (Phase n × ℝ) × ℝ ↦
      (Set.Ioc (0 : ℝ) r.1.2).indicator (fun s ↦ I f (r.1.1.1 + s • r.1.1.2) r.1.1.2 s) r.2) :=
    (hsol.2.2.2.1.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).indicator
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst)))
  refine (hsol.2.2.2.2.2.1.aestronglyMeasurable.comp_fst.add
    (h_ind_meas.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable).congr
    ((Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)).mono fun q hq ↦ ?_)
  dsimp only [Pi.add_apply]; rw [char_integral_eq_of_bound hsol hq.1.le
    (fun p s hs ↦ hG₁_bound p s ⟨hs.1, hs.2.trans hq.2⟩) q.1,
    intervalIntegral.integral_of_le hq.1.le, integral_indicator measurableSet_Ioc]

private lemma aestronglyMeasurable_eval_prod {n : ℕ} {I : KOp n} {f : RVec n → RVec n → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) {T : ℝ} (hT : 0 ≤ T) :
    AEStronglyMeasurable (fun q : Phase n × ℝ ↦ f q.1.1 q.1.2 q.2)
      (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) T))) := by
  let φ : Phase n × ℝ → Phase n × ℝ := fun q ↦ ((q.1.1 + (-q.2) • q.1.2, q.1.2), q.2)
  have hφ_meas : Measurable φ := by fun_prop
  have hφ_mp : MeasurePreserving φ (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) T)))
      (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) T))) := by
    refine ⟨hφ_meas, (Measure.prod_eq (μ := (volume : Measure (Phase n)))
      (ν := volume.restrict (Set.Ioc (0 : ℝ) T)) fun A B hA hB ↦ ?_).symm⟩
    rw [Measure.map_apply hφ_meas (hA.prod hB), Measure.prod_apply_symm (hφ_meas (hA.prod hB))]
    simp_rw [show ∀ t : ℝ,
        volume ((fun p : Phase n ↦ (p, t)) ⁻¹' (φ ⁻¹' (A ×ˢ B))) = B.indicator 1 t * volume A from
      fun t ↦ by
        by_cases htB : t ∈ B
        · rw [show ((fun p : Phase n ↦ (p, t)) ⁻¹' (φ ⁻¹' (A ×ˢ B))) = charShift (-t) ⁻¹' A by
              ext p; simp [φ, charShift, charShiftHomeomorph, htB],
            (measurePreserving_charShift (-t)).measure_preimage hA.nullMeasurableSet,
            Set.indicator_of_mem htB, Pi.one_apply, one_mul]
        · rw [show ((fun p : Phase n ↦ (p, t)) ⁻¹' (φ ⁻¹' (A ×ˢ B))) = ∅ by ext p; simp [φ, htB],
            measure_empty, Set.indicator_of_notMem htB, zero_mul]]
    rw [show (fun t : ℝ ↦ B.indicator (1 : ℝ → ENNReal) t * volume A) =
        B.indicator (fun _ ↦ volume A) from
      funext fun t ↦ by by_cases ht : t ∈ B <;> simp [ht],
      lintegral_indicator hB, setLIntegral_const, mul_comm]
  exact ((aestronglyMeasurable_charShift_prod hsol hT).comp_measurePreserving hφ_mp).congr
    (Filter.Eventually.of_forall fun q ↦ by simp [φ, neg_smul])

private lemma aestronglyMeasurable_time_phase_energy {n : ℕ} {I : KOp n}
    {f : RVec n → RVec n → ℝ → ℝ} (hsol : IsMesoscopicSolution I f) {T : ℝ} (hT : 0 ≤ T) :
    AEStronglyMeasurable (fun r : ℝ × Phase n ↦ f r.2.1 r.2.2 r.1 * ‖r.2.2‖ ^ 2)
      ((volume.restrict (Set.Ioc (0 : ℝ) T)).prod volume) :=
  ((aestronglyMeasurable_eval_prod hsol hT).comp_measurePreserving
    (Measure.measurePreserving_swap (μ := volume.restrict (Set.Ioc (0 : ℝ) T))
      (ν := (volume : Measure (Phase n))))).mul
    ((continuous_snd.norm.pow 2).measurable.comp measurable_snd).aestronglyMeasurable

private noncomputable def regRadialInner₁ {n : ℕ} (R : ℝ) (u w : RVec n) : ℝ :=
  (√(‖u‖ ^ 2 + R ^ 2))⁻¹ * inner ℝ u w

private noncomputable def regDerivWeight₁ {n : ℕ} (R : ℝ) (u w : RVec n) : ℝ :=
  (‖u‖ ^ 2 * ‖w‖ ^ 2 - inner ℝ u w ^ 2 + R ^ 2 * ‖w‖ ^ 2) / (√(‖u‖ ^ 2 + R ^ 2)) ^ 3

private lemma abs_regRadialInner₁_le {n : ℕ} {R : ℝ} (hR : 0 < R) (u w : RVec n) :
    |regRadialInner₁ R u w| ≤ ‖w‖ := by
  have hr_pos : 0 < √(‖u‖ ^ 2 + R ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hu_le : ‖u‖ ≤ √(‖u‖ ^ 2 + R ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg R])
  dsimp only [regRadialInner₁]
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hr_pos.le)]
  exact ((mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u w) (inv_nonneg.mpr hr_pos.le)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu_le (norm_nonneg w))
      (inv_nonneg.mpr hr_pos.le))).trans_eq (by field_simp [hr_pos.ne'])

private lemma regDerivWeight₁_nonneg {n : ℕ} (R : ℝ) (u w : RVec n) :
    0 ≤ regDerivWeight₁ R u w := by
  have hcs := real_inner_mul_inner_self_le u w
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← sq] at hcs
  exact div_nonneg (by linarith [mul_nonneg (sq_nonneg R) (sq_nonneg ‖w‖)])
    (pow_nonneg (Real.sqrt_nonneg _) 3)

private lemma regDerivWeight₁_le {n : ℕ} {R : ℝ} (hR : 0 < R) (u w : RVec n) :
    regDerivWeight₁ R u w ≤ R⁻¹ * ‖w‖ ^ 2 := by
  have hr_pos : 0 < √(‖u‖ ^ 2 + R ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hR_le : R ≤ √(‖u‖ ^ 2 + R ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖u‖])
  have hr_sq : √(‖u‖ ^ 2 + R ^ 2) ^ 2 = ‖u‖ ^ 2 + R ^ 2 := Real.sq_sqrt (by positivity)
  have h_num : ‖u‖ ^ 2 * ‖w‖ ^ 2 - inner ℝ u w ^ 2 + R ^ 2 * ‖w‖ ^ 2 ≤
      √(‖u‖ ^ 2 + R ^ 2) ^ 2 * ‖w‖ ^ 2 := by
    rw [hr_sq]; nlinarith [sq_nonneg (inner ℝ u w)]
  exact ((div_le_div_of_nonneg_right h_num (pow_nonneg hr_pos.le 3)).trans_eq
    (by field_simp [hr_pos.ne'])).trans
    (mul_le_mul_of_nonneg_right (inv_anti₀ hR hR_le) (sq_nonneg ‖w‖))

private lemma regDerivWeight₁_ball_le {n : ℕ} {R : ℝ} (hR : 0 < R) {u : RVec n}
    (hu : u ∈ Metric.ball (0 : RVec n) R) (w : RVec n) :
    (8 * R)⁻¹ * ‖w‖ ^ 2 ≤ regDerivWeight₁ R u w := by
  have hu_lt : ‖u‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hu
  have hr_le : √(‖u‖ ^ 2 + R ^ 2) ≤ 2 * R := by
    have h_u2 : ‖u‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg u) hu_lt.le 2
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [sq_nonneg R]
  have hr_pos : 0 < √(‖u‖ ^ 2 + R ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hr_cube : √(‖u‖ ^ 2 + R ^ 2) ^ 3 ≤ 8 * R ^ 3 := by
    calc √(‖u‖ ^ 2 + R ^ 2) ^ 3 ≤ (2 * R) ^ 3 := pow_le_pow_left₀ hr_pos.le hr_le 3
      _ = 8 * R ^ 3 := by ring
  have hcs := real_inner_mul_inner_self_le u w
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← sq] at hcs
  have h_num : R ^ 2 * ‖w‖ ^ 2 ≤ ‖u‖ ^ 2 * ‖w‖ ^ 2 - inner ℝ u w ^ 2 + R ^ 2 * ‖w‖ ^ 2 := by
    linarith
  calc (8 * R)⁻¹ * ‖w‖ ^ 2 = R ^ 2 * ‖w‖ ^ 2 / (8 * R ^ 3) := by field_simp [hR.ne']
    _ ≤ R ^ 2 * ‖w‖ ^ 2 / √(‖u‖ ^ 2 + R ^ 2) ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hr_pos 3) hr_cube
    _ ≤ regDerivWeight₁ R u w := div_le_div_of_nonneg_right h_num (pow_nonneg hr_pos.le 3)

private lemma hasDerivAt_regRadialInner₁ {n : ℕ} {R : ℝ} (hR : 0 < R) (u w : RVec n) (t : ℝ) :
    HasDerivAt (fun s ↦ regRadialInner₁ R (u + s • w) w) (regDerivWeight₁ R (u + t • w) w) t := by
  set g : ℝ → RVec n := fun s ↦ u + s • w; set r : ℝ → ℝ := fun s ↦ √(‖g s‖ ^ 2 + R ^ 2)
  have hr_pos : 0 < r t := Real.sqrt_pos.mpr (by positivity)
  have hg_deriv : HasDerivAt g w t := by
    simpa [g, one_smul] using ((hasDerivAt_id t).smul_const w).const_add u
  have h_r : HasDerivAt r (inner ℝ (g t) w / r t) t := by
    convert (hg_deriv.norm_sq.add_const (R ^ 2)).sqrt (by positivity) using 1
    dsimp only [r]; field_simp [hr_pos.ne']
  have h_inn : HasDerivAt (fun s ↦ inner ℝ (g s) w) (‖w‖ ^ 2) t := by
    convert hg_deriv.inner ℝ (hasDerivAt_const t w) using 1; simp
  have h_prod := (h_r.inv hr_pos.ne').mul h_inn
  change HasDerivAt (fun s ↦ (r s)⁻¹ * inner ℝ (g s) w) (regDerivWeight₁ R (g t) w) t
  convert h_prod using 1
  have hr_sq : r t ^ 2 = ‖g t‖ ^ 2 + R ^ 2 := Real.sq_sqrt (by positivity)
  dsimp only [regDerivWeight₁]
  calc (‖g t‖ ^ 2 * ‖w‖ ^ 2 - inner ℝ (g t) w ^ 2 + R ^ 2 * ‖w‖ ^ 2) / r t ^ 3
      = (r t ^ 2 * ‖w‖ ^ 2 - inner ℝ (g t) w ^ 2) / r t ^ 3 := by rw [hr_sq]; ring
    _ = -(inner ℝ (g t) w / r t) / r t ^ 2 * inner ℝ (g t) w + (r t)⁻¹ * ‖w‖ ^ 2 := by
        field_simp [hr_pos.ne']; ring

private lemma regMorawetz_localEnergy_Ioc_bound {n : ℕ} {I : KOp n}
    {f : RVec n → RVec n → ℝ → ℝ} (hsol : IsMesoscopicSolution I f)
    {D : Set (RVec n)} {R T : ℝ} (hR : 0 < R) (hD_ball : D ⊆ Metric.ball (0 : RVec n) R)
    (hT : 0 < T) :
    (∫ t in Set.Ioc (0 : ℝ) T, ∫ p : Phase n in D ×ˢ Set.univ, f p.1 p.2 t * ‖p.2‖ ^ 2) ≤
      16 * R * (totalMass f 0 + totalEnergy f 0) := by
  let flux : Phase n → ℝ → ℝ := fun p s ↦
    f (p.1 + s • p.2) p.2 s * regRadialInner₁ R (p.1 + s • p.2) p.2
  let inter : Phase n → ℝ → ℝ := fun p s ↦
    I f (p.1 + s • p.2) p.2 s * regRadialInner₁ R (p.1 + s • p.2) p.2
  let bulk : Phase n → ℝ → ℝ := fun p s ↦
    f (p.1 + s • p.2) p.2 s * regDerivWeight₁ R (p.1 + s • p.2) p.2
  have h_reg_inner_meas : Measurable (fun q : Phase n × ℝ ↦
      regRadialInner₁ R (q.1.1 + q.2 • q.1.2) q.1.2) :=
    (Real.continuous_sqrt.measurable.comp
      (((by fun_prop : Measurable fun q : Phase n × ℝ ↦ ‖q.1.1 + q.2 • q.1.2‖).pow_const
        2).add measurable_const)).inv.mul
      (isBoundedBilinearMap_inner.continuous.measurable.comp
        (by fun_prop : Measurable fun q : Phase n × ℝ ↦ (q.1.1 + q.2 • q.1.2, q.1.2)))
  have h_reg_wt_meas : Measurable (fun q : Phase n × ℝ ↦
      regDerivWeight₁ R (q.1.1 + q.2 • q.1.2) q.1.2) := by
    have hu : Measurable fun q : Phase n × ℝ ↦ q.1.1 + q.2 • q.1.2 := by fun_prop
    have hw : Measurable fun q : Phase n × ℝ ↦ q.1.2 := measurable_snd.comp measurable_fst
    exact (((hu.norm.pow_const 2).mul (hw.norm.pow_const 2)).sub
      ((isBoundedBilinearMap_inner.continuous.measurable.comp (hu.prodMk hw)).pow_const 2) |>.add
        (measurable_const.mul (hw.norm.pow_const 2))).div
      ((Real.continuous_sqrt.measurable.comp
        ((hu.norm.pow_const 2).add measurable_const)).pow_const 3)
  obtain ⟨G₁, hG₁, hG₁_en, hG₁_bound⟩ := hsol.2.2.2.2.1 T hT.le
  have h_flux_bound : ∀ {s : ℝ} (hs : 0 ≤ s),
      Integrable (fun p ↦ flux p s) volume ∧
        |∫ p, flux p s| ≤ totalMass f 0 + totalEnergy f 0 := fun {s} hs ↦ by
    have hf_sh := (integrable_comp_charShift_iff (n := n) s).mpr (hsol.integrable_timeSlice hs)
    have hfen_sh :=
      (integrable_comp_charShift_iff (n := n) s).mpr (hsol.integrable_timeSlice_energy hs)
    have h_dom := integrable_linear_comb hf_sh hfen_sh 1 1
    have h_pt : ∀ p : Phase n, ‖flux p s‖ ≤
        1 * f (p.1 + s • p.2) p.2 s + 1 * (f (p.1 + s • p.2) p.2 s * ‖p.2‖ ^ 2) := fun p ↦ by
      have hf_nn := hsol.1 (p.1 + s • p.2) p.2 s hs
      dsimp only [flux]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hf_nn]
      exact (mul_le_mul_of_nonneg_left ((abs_regRadialInner₁_le hR _ _).trans
        (norm_le_one_add_sq p.2)) hf_nn).trans_eq (by ring)
    have h_int := h_dom.mono' (hf_sh.aestronglyMeasurable.mul
      (h_reg_inner_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      (Filter.Eventually.of_forall h_pt)
    refine ⟨h_int, ?_⟩; rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono h_int.norm h_dom h_pt).trans_eq ?_)
    rw [integral_add (hf_sh.const_mul 1) (hfen_sh.const_mul 1), integral_const_mul,
      integral_const_mul, one_mul, one_mul,
      integral_comp_charShift (n := n) s (fun p ↦ f p.1 p.2 s),
      integral_comp_charShift (n := n) s (fun p ↦ f p.1 p.2 s * ‖p.2‖ ^ 2),
      ← totalMass_def, ← totalEnergy_def, hsol.totalMass_eq hs, hsol.totalEnergy_eq hs]
  have hΦT := h_flux_bound hT.le; have hΦ0 := h_flux_bound le_rfl
  have h_domA := integrable_linear_comb hG₁ hG₁_en 1 1
  have hA_pt : ∀ (p : Phase n) (s : ℝ), s ∈ Set.Ioc (0 : ℝ) T →
      ‖inter p s‖ ≤ 1 * G₁ p + 1 * (G₁ p * ‖p.2‖ ^ 2) := fun p s hs ↦ by
    dsimp only [inter]; rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hG₁_bound p s (Set.Ioc_subset_Icc_self hs))
      ((abs_regRadialInner₁_le hR _ _).trans (norm_le_one_add_sq p.2)) (abs_nonneg _)
      ((abs_nonneg _).trans (hG₁_bound p s (Set.Ioc_subset_Icc_self hs)))).trans_eq (by ring)
  have hA_joint : Integrable (fun q : Phase n × ℝ ↦ inter q.1 q.2)
      (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) T))) := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) T)) := ⟨by simp [Real.volume_Ioc]⟩
    refine (h_domA.mul_prod (integrable_const (1 : ℝ))).mono'
      (hsol.2.2.2.1.mul h_reg_inner_meas).aestronglyMeasurable
      ((Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)).mono
        fun q hs ↦ by rw [mul_one]; exact hA_pt q.1 q.2 hs)
  have hA_zero : (∫ p : Phase n, ∫ s in Set.Ioc (0 : ℝ) T, inter p s) = 0 := by
    rw [integral_integral_swap (f := inter) hA_joint]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
    change (∫ p : Phase n, I f (p.1 + s • p.2) p.2 s * regRadialInner₁ R (p.1 + s • p.2) p.2) = 0
    rw [integral_comp_charShift s (fun p ↦ I f p.1 p.2 s * regRadialInner₁ R p.1 p.2)]
    have h_sl : Integrable (fun p : Phase n ↦ I f p.1 p.2 s * regRadialInner₁ R p.1 p.2)
        volume := by
      refine (integrable_comp_charShift_iff (n := n) s).mp ?_
      exact h_domA.mono' ((hsol.2.2.2.1.comp (measurable_id.prodMk measurable_const)).mul
        (h_reg_inner_meas.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ hA_pt p s hs)
    rw [Measure.volume_eq_prod, integral_prod _ h_sl]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp_rw [regRadialInner₁, show ∀ ξ : RVec n, I f x ξ s * ((√(‖x‖ ^ 2 + R ^ 2))⁻¹ *
        inner ℝ x ξ) = (√(‖x‖ ^ 2 + R ^ 2))⁻¹ * (I f x ξ s * inner ℝ x ξ) by intro ξ; ring]
    rw [integral_const_mul, hsol.2.1.integral_inner_eq_zero x x hs.1.le, mul_zero, Pi.zero_apply]
  let H : Phase n → ℝ := fun p ↦ (f p.1 p.2 0 + T * G₁ p) * ‖p.2‖ ^ 2
  have hH_int : Integrable H volume :=
    ((hsol.2.2.2.2.2.2.add (hG₁_en.const_mul T)).congr
      (Filter.Eventually.of_forall fun p ↦ by simp only [H, Pi.add_apply]; ring))
  have hB_joint : Integrable (fun q : Phase n × ℝ ↦ bulk q.1 q.2)
      (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) T))) := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) T)) := ⟨by simp [Real.volume_Ioc]⟩
    refine ((hH_int.const_mul R⁻¹).mul_prod (integrable_const (1 : ℝ))).mono'
      ((aestronglyMeasurable_charShift_prod hsol hT.le).mul h_reg_wt_meas.aestronglyMeasurable)
      ((Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)).mono
        fun q hs ↦ ?_)
    have hf_nn := hsol.1 (q.1.1 + q.2 • q.1.2) q.1.2 q.2 hs.1.le
    have hf_le : f (q.1.1 + q.2 • q.1.2) q.1.2 q.2 ≤ f q.1.1 q.1.2 0 + T * G₁ q.1 := by
      rw [char_integral_eq_of_bound hsol hs.1.le (fun p s hs' ↦
        hG₁_bound p s ⟨hs'.1, hs'.2.trans hs.2⟩) q.1]
      have h_int_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
        (b := q.2) (C := G₁ q.1) fun s hs' ↦ by
          rw [Set.uIoc_of_le hs.1.le] at hs'; rw [Real.norm_eq_abs]
          exact hG₁_bound q.1 s ⟨hs'.1.le, hs'.2.trans hs.2⟩
      rw [sub_zero, abs_of_nonneg hs.1.le] at h_int_le
      have hG_nn : 0 ≤ G₁ q.1 :=
        (abs_nonneg _).trans (hG₁_bound q.1 0 ⟨le_rfl, hT.le⟩)
      linarith [(le_abs_self _).trans h_int_le,
        mul_le_mul_of_nonneg_right hs.2 hG_nn]
    dsimp only [bulk]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hf_nn,
      abs_of_nonneg (regDerivWeight₁_nonneg _ _ _), mul_one]
    exact (mul_le_mul hf_le (regDerivWeight₁_le hR _ _) (regDerivWeight₁_nonneg _ _ _)
      (hf_nn.trans hf_le)).trans_eq (by dsimp only [H]; ring)
  have h_ftc : ∀ p : Phase n,
      (∫ s in Set.Ioc (0 : ℝ) T, bulk p s) =
        (flux p T - flux p 0) - ∫ s in Set.Ioc (0 : ℝ) T, inter p s := by
    intro p
    have hA_ii : IntervalIntegrable (inter p) volume 0 T := by
      refine IntervalIntegrable.mono_fun' (g := fun _ ↦ G₁ p * ‖p.2‖) intervalIntegrable_const
        ((hsol.2.2.2.1.comp (measurable_const.prodMk measurable_id)).mul
          (h_reg_inner_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
      rw [Set.uIoc_of_le hT.le] at hs
      dsimp only [inter]; rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hG₁_bound p s (Set.Ioc_subset_Icc_self hs))
        (abs_regRadialInner₁_le hR _ _) (abs_nonneg _)
        ((abs_nonneg _).trans (hG₁_bound p s (Set.Ioc_subset_Icc_self hs)))
    have hB_ii : IntervalIntegrable (bulk p) volume 0 T := by
      have hf_cont : ContinuousOn (fun s ↦ f (p.1 + s • p.2) p.2 s) (Set.Icc (0 : ℝ) T) :=
        fun s hs ↦ (hsol.2.2.1 p.1 p.2 s hs.1).continuousAt.continuousWithinAt
      obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
      refine IntervalIntegrable.mono_fun' (g := fun _ ↦ C₁ * (R⁻¹ * ‖p.2‖ ^ 2))
        intervalIntegrable_const (by
          rw [Set.uIoc_of_le hT.le]
          exact ((hf_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
            (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)).mul
            (h_reg_wt_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
      rw [Set.uIoc_of_le hT.le] at hs
      have h1 := hC₁ s (Set.Ioc_subset_Icc_self hs); rw [Real.norm_eq_abs] at h1
      dsimp only [bulk]; rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (regDerivWeight₁_nonneg _ _ _)]
      exact mul_le_mul h1 (regDerivWeight₁_le hR _ _) (regDerivWeight₁_nonneg _ _ _)
        ((abs_nonneg _).trans h1)
    have h_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ by
      rw [Set.uIcc_of_le hT.le] at hs
      simpa only [inter, bulk] using (hsol.2.2.1 p.1 p.2 s hs.1).mul
        (hasDerivAt_regRadialInner₁ hR p.1 p.2 s)) (hA_ii.add hB_ii)
    rw [intervalIntegral.integral_add hA_ii hB_ii, intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_of_le hT.le] at h_eq
    dsimp only [flux, Pi.mul_apply] at h_eq ⊢; linarith
  have hB_le : (∫ s in Set.Ioc (0 : ℝ) T, ∫ p : Phase n, bulk p s) ≤
      2 * (totalMass f 0 + totalEnergy f 0) := by
    rw [← integral_integral_swap (f := bulk) hB_joint]
    simp_rw [h_ftc]
    have hΦ_diff : Integrable (fun p : Phase n ↦ flux p T - flux p 0) volume := hΦT.1.sub hΦ0.1
    rw [integral_sub hΦ_diff hA_joint.integral_prod_left, integral_sub hΦT.1 hΦ0.1,
      hA_zero, sub_zero]
    linarith [(abs_le.mp hΦT.2).2, (abs_le.mp hΦ0.2).1]
  have h_slice_le : ∀ s ∈ Set.Ioc (0 : ℝ) T,
      (8 * R)⁻¹ * (∫ p : Phase n in D ×ˢ Set.univ, f p.1 p.2 s * ‖p.2‖ ^ 2) ≤
        ∫ p : Phase n, bulk p s := fun s hs ↦ by
    have h_en := hsol.integrable_timeSlice_energy hs.1.le
    have h_wt0 : Measurable (fun p : Phase n ↦ regDerivWeight₁ R p.1 p.2) := by
      have h_eq0 : (fun p : Phase n ↦ regDerivWeight₁ R p.1 p.2) =
          (fun q : Phase n × ℝ ↦ regDerivWeight₁ R (q.1.1 + q.2 • q.1.2) q.1.2) ∘
            fun p : Phase n ↦ (p, (0 : ℝ)) := by
        ext p; simp
      exact h_eq0 ▸ h_reg_wt_meas.comp (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))
    have h_bulk_int : Integrable (fun p : Phase n ↦ f p.1 p.2 s * regDerivWeight₁ R p.1 p.2)
        volume := by
      refine (h_en.const_mul R⁻¹).mono'
        ((hsol.integrable_timeSlice hs.1.le).aestronglyMeasurable.mul h_wt0.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun p ↦ ?_)
      have hf_nn := hsol.1 p.1 p.2 s hs.1.le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hf_nn,
        abs_of_nonneg (regDerivWeight₁_nonneg _ _ _)]
      exact (mul_le_mul_of_nonneg_left (regDerivWeight₁_le hR _ _) hf_nn).trans_eq (by ring)
    have h_ball_set : (∫ p : Phase n in D ×ˢ Set.univ, f p.1 p.2 s * ‖p.2‖ ^ 2) ≤
        ∫ p : Phase n in Metric.ball (0 : RVec n) R ×ˢ Set.univ,
          f p.1 p.2 s * ‖p.2‖ ^ 2 :=
      setIntegral_mono_set h_en.integrableOn (Filter.Eventually.of_forall fun p ↦
        mul_nonneg (hsol.1 p.1 p.2 s hs.1.le) (sq_nonneg _))
        (Filter.Eventually.of_forall (Set.prod_mono hD_ball Set.Subset.rfl))
    have h_dom_set : (∫ p : Phase n in Metric.ball (0 : RVec n) R ×ˢ Set.univ,
          (8 * R)⁻¹ * (f p.1 p.2 s * ‖p.2‖ ^ 2)) ≤
        ∫ p : Phase n in Metric.ball (0 : RVec n) R ×ˢ Set.univ,
          f p.1 p.2 s * regDerivWeight₁ R p.1 p.2 :=
      setIntegral_mono_on (h_en.integrableOn.const_mul _) h_bulk_int.integrableOn
        (measurableSet_ball.prod MeasurableSet.univ) fun p hp ↦
          (mul_le_mul_of_nonneg_left (regDerivWeight₁_ball_le hR hp.1 p.2)
            (hsol.1 p.1 p.2 s hs.1.le)).trans_eq' (by ring)
    have h_set_tot : (∫ p : Phase n in Metric.ball (0 : RVec n) R ×ˢ Set.univ,
          f p.1 p.2 s * regDerivWeight₁ R p.1 p.2) ≤
        ∫ p : Phase n, f p.1 p.2 s * regDerivWeight₁ R p.1 p.2 :=
      setIntegral_le_integral h_bulk_int (Filter.Eventually.of_forall fun p ↦
        mul_nonneg (hsol.1 p.1 p.2 s hs.1.le) (regDerivWeight₁_nonneg _ _ _))
    rw [integral_const_mul] at h_dom_set
    refine (mul_le_mul_of_nonneg_left h_ball_set (by positivity)).trans
      ((h_dom_set.trans h_set_tot).trans_eq ?_)
    rw [← integral_comp_charShift s (fun p ↦ f p.1 p.2 s * regDerivWeight₁ R p.1 p.2)]
  have hg_int : IntegrableOn (fun t ↦ ∫ p : Phase n in D ×ˢ Set.univ, f p.1 p.2 t * ‖p.2‖ ^ 2)
      (Set.Ioc (0 : ℝ) T) volume := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) T)) := ⟨by simp [Real.volume_Ioc]⟩
    refine (integrableOn_const (hs := by simp [Real.volume_Ioc]) (C := totalEnergy f 0)).mono'
      (((aestronglyMeasurable_time_phase_energy hsol hT.le).mono_measure
        (Measure.prod_mono le_rfl Measure.restrict_le_self)).integral_prod_right')
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_)
    have h_nn : 0 ≤ ∫ p : Phase n in D ×ˢ Set.univ, f p.1 p.2 t * ‖p.2‖ ^ 2 :=
      setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun p ↦
        mul_nonneg (hsol.1 p.1 p.2 t ht.1.le) (sq_nonneg _))
    rw [Real.norm_eq_abs, abs_of_nonneg h_nn]
    exact (setIntegral_le_integral (hsol.integrable_timeSlice_energy ht.1.le)
      (Filter.Eventually.of_forall fun p ↦
        mul_nonneg (hsol.1 p.1 p.2 t ht.1.le) (sq_nonneg _))).trans_eq
      (by rw [← totalEnergy_def, hsol.totalEnergy_eq ht.1.le])
  have h_int_mono := integral_mono_ae (hg_int.const_mul (8 * R)⁻¹) hB_joint.integral_prod_right
    ((ae_restrict_mem measurableSet_Ioc).mono h_slice_le)
  rw [integral_const_mul] at h_int_mono
  have h8R : (0 : ℝ) < 8 * R := by positivity
  calc (∫ t in Set.Ioc (0 : ℝ) T, ∫ p : Phase n in D ×ˢ Set.univ, f p.1 p.2 t * ‖p.2‖ ^ 2)
      = (8 * R) * ((8 * R)⁻¹ * ∫ t in Set.Ioc (0 : ℝ) T,
          ∫ p : Phase n in D ×ˢ Set.univ, f p.1 p.2 t * ‖p.2‖ ^ 2) := by
        field_simp [hR.ne']
    _ ≤ (8 * R) * (2 * (totalMass f 0 + totalEnergy f 0)) :=
        mul_le_mul_of_nonneg_left (h_int_mono.trans hB_le) h8R.le
    _ = 16 * R * (totalMass f 0 + totalEnergy f 0) := by ring

private lemma integrableOn_localEnergy_Ioi_of_Ioc_bound {n : ℕ} {I : KOp n}
    {f : RVec n → RVec n → ℝ → ℝ} (hsol : IsMesoscopicSolution I f)
    {D : Set (RVec n)} (M_bound : ℝ)
    (h_Ioc : ∀ T : ℝ, 0 < T →
      (∫ t in Set.Ioc (0 : ℝ) T,
        ∫ p : Phase n in D ×ˢ Set.univ, f p.1 p.2 t * ‖p.2‖ ^ 2) ≤ M_bound) :
    IntegrableOn (fun t : ℝ ↦
        ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) in D ×ˢ Set.univ,
          f p.1 p.2 t * ‖p.2‖ ^ 2)
      (Set.Ioi (0 : ℝ)) volume := by
  let g : ℝ → ℝ := fun t ↦ ∫ p : Phase n in D ×ˢ Set.univ, f p.1 p.2 t * ‖p.2‖ ^ 2
  have hg_nn : ∀ t : ℝ, 0 < t → 0 ≤ g t := fun t ht ↦ setIntegral_nonneg_of_ae
    (Filter.Eventually.of_forall fun p ↦ mul_nonneg (hsol.1 p.1 p.2 t ht.le) (sq_nonneg _))
  have hg_meas_Ioc : ∀ T : ℝ, 0 < T →
      AEStronglyMeasurable g (volume.restrict (Set.Ioc (0 : ℝ) T)) := fun T hT ↦
    ((aestronglyMeasurable_time_phase_energy hsol hT.le).mono_measure
      (Measure.prod_mono le_rfl Measure.restrict_le_self)).integral_prod_right'
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))) := by
    rw [← show (⋃ k : ℕ, Set.Ioc (0 : ℝ) ((k : ℝ) + 1)) = Set.Ioi (0 : ℝ) by
      ext t; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
      exact ⟨fun ⟨_, ht, _⟩ ↦ ht, fun ht ↦ let ⟨k, hk⟩ := exists_nat_gt t; ⟨k, ht, by linarith⟩⟩,
      aestronglyMeasurable_iUnion_iff]
    exact fun k ↦ hg_meas_Ioc ((k : ℝ) + 1) (by positivity)
  refine ⟨hg_meas, ?_⟩
  let g_m : ℝ → ℝ := hg_meas.mk g
  let fn : ℕ → ℝ → ENNReal := fun k ↦
    (Set.Ioc (0 : ℝ) ((k : ℝ) + 1)).indicator (fun s ↦ ENNReal.ofReal (g_m s))
  have h_sup : (⨆ k : ℕ, fn k) = (Set.Ioi (0 : ℝ)).indicator (fun s ↦ ENNReal.ofReal (g_m s)) := by
    ext t; rw [iSup_apply]; by_cases ht : 0 < t
    · obtain ⟨k, hk⟩ := exists_nat_gt t
      refine le_antisymm (iSup_le fun m ↦ ?_)
        (le_iSup_of_le k (by simp [fn, ht, show t ≤ (k : ℝ) + 1 by linarith]))
      by_cases hm : t ∈ Set.Ioc (0 : ℝ) ((m : ℝ) + 1) <;> simp [fn, ht, hm]
    · simp [fn, ht, fun m : ℕ ↦ (show ¬t ∈ Set.Ioc (0 : ℝ) ((m : ℝ) + 1) from fun h ↦ ht h.1)]
  change (∫⁻ t in Set.Ioi (0 : ℝ), ‖g t‖ₑ) < ⊤
  rw [lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
      Real.eNorm_of_nonneg (hg_nn t ht)),
    lintegral_congr_ae (hg_meas.ae_eq_mk.mono fun t ht ↦ by rw [ht]),
    show (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g_m t)) = ∫⁻ t, ⨆ k : ℕ, fn k t by
      rw [← lintegral_indicator measurableSet_Ioi]; congr 1; ext t; rw [← iSup_apply, h_sup]]
  dsimp only [fn]; rw [lintegral_iSup
    (fun k ↦ hg_meas.stronglyMeasurable_mk.measurable.ennreal_ofReal.indicator measurableSet_Ioc)
    (fun k l hkl t ↦ by
      by_cases ht : t ∈ Set.Ioc (0 : ℝ) ((k : ℝ) + 1)
      · have hkl' : (k : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr hkl
        rw [Set.indicator_of_mem ht,
          Set.indicator_of_mem (⟨ht.1, by linarith [ht.2]⟩ : t ∈ Set.Ioc (0 : ℝ) ((l : ℝ) + 1))]
      · rw [Set.indicator_of_notMem ht]; exact bot_le)]
  refine lt_of_le_of_lt (iSup_le fun k ↦ ?_) (ENNReal.ofReal_lt_top (r := M_bound))
  let T : ℝ := (k : ℝ) + 1; have hT : 0 < T := by positivity
  have hg_intOn : IntegrableOn g (Set.Ioc (0 : ℝ) T) volume := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) T)) := ⟨by simp [Real.volume_Ioc]⟩
    refine (integrableOn_const (hs := by simp [Real.volume_Ioc]) (C := totalEnergy f 0)).mono'
      (hg_meas_Ioc T hT) ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn t ht.1)]
    exact (setIntegral_le_integral (hsol.integrable_timeSlice_energy ht.1.le)
      (Filter.Eventually.of_forall fun p ↦
        mul_nonneg (hsol.1 p.1 p.2 t ht.1.le) (sq_nonneg _))).trans_eq
      (by rw [← totalEnergy_def, hsol.totalEnergy_eq ht.1.le])
  have h_gm_eq : g_m =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) T)] g :=
    ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Ioi_self hg_meas.ae_eq_mk.symm
  rw [lintegral_indicator measurableSet_Ioc,
    lintegral_congr_ae (h_gm_eq.mono fun _ ht ↦ congrArg ENNReal.ofReal ht),
    ← ofReal_integral_eq_lintegral_ofReal hg_intOn
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ hg_nn t ht.1)]
  exact ENNReal.ofReal_le_ofReal (h_Ioc T hT)

/-- Single-particle kinetic Morawetz estimate: for any bounded spatial region `D`, the local
kinetic energy `∬_{D × ℝⁿ} f(x, ξ, t) ‖ξ‖² dx dξ` is Lebesgue integrable on `(0, ∞)`. -/
theorem IsMesoscopicSolution.integrableOn_localEnergy_Ioi {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : Bornology.IsBounded D) :
    IntegrableOn (fun t : ℝ ↦
        ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) in D ×ˢ Set.univ,
          f p.1 p.2 t * ‖p.2‖ ^ 2)
      (Set.Ioi (0 : ℝ)) volume := by
  obtain ⟨R₀, hR₀⟩ := hD.subset_ball (0 : RVec n)
  let R : ℝ := max R₀ 1; have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hD_ball : D ⊆ Metric.ball (0 : RVec n) R :=
    hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1))
  exact integrableOn_localEnergy_Ioi_of_Ioc_bound hsol
    (16 * R * (totalMass f 0 + totalEnergy f 0)) fun T hT ↦
      regMorawetz_localEnergy_Ioc_bound hsol hR hD_ball hT

end KineticMorawetz

end Papers.arxiv_2109_05004
