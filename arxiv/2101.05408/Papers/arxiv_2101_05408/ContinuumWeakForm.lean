module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ed Bueler, "The full approximation storage
   multigrid scheme: A 1D finite element example", arXiv:2101.05408 (v3),
   https://arxiv.org/abs/2101.05408. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.UnitIntervalP1
public import PaperLib.Analysis.Sobolev.H1Domain.Interval1D

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Liouville–Bratu Boundary Value Problem and Continuum `H₀¹[0, 1]` Weak Formulation

Formalizes Section 1 and the continuum Sobolev weak formulation in Section 2 (`fas.tex:81-110`)
of Ed Bueler, *The full approximation storage multigrid scheme: A 1D finite element example*
(`arXiv:2101.05408v3`): strong BVP `-u'' - λ exp(u) = g` on `[0, 1]` with `u(0) = u(1) = 0`,
method-of-manufactured-solutions witness `u(x) = sin(3 π x)`, the dual weak operator
`continuumWeakFunctional lam u : StrongDual ℝ UnitIntervalH01` on `UnitIntervalH01 :=
SobolevH1.IntervalH1Zero 0 1`, right-hand side functional `continuumRhsFunctional g`, and the
integration-by-parts bridge from classical `C²` solutions.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2101_05408

/-! ### Section 1: Liouville–Bratu BVP and Method of Manufactured Solutions -/

/-- Strong residual `-u''(x) - λ exp(u(x)) - g(x)` of the 1D Liouville–Bratu equation. -/
def liouvilleBratuResidual (lam : ℝ) (g u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (deriv u) x - lam * Real.exp (u x) - g x

/-- Definitional unfolding of `liouvilleBratuResidual`. -/
theorem liouvilleBratuResidual_def (lam : ℝ) (g u : ℝ → ℝ) (x : ℝ) :
    liouvilleBratuResidual lam g u x = -deriv (deriv u) x - lam * Real.exp (u x) - g x := rfl

/-- Classical `C²` solution on `[0, 1]` of `-u'' - λ e^u = g`, `u(0) = u(1) = 0`. -/
structure IsClassicalLiouvilleBratuSol (lam : ℝ) (g u : ℝ → ℝ) : Prop where
  /-- `u` is twice continuously differentiable on `ℝ`. -/
  contDiff_u : ContDiff ℝ 2 u
  /-- The differential equation `-u''(x) - λ e^{u(x)} = g(x)` holds for all `x ∈ [0, 1]`. -/
  eq_on_Icc : ∀ x ∈ Icc (0 : ℝ) 1, -deriv (deriv u) x - lam * Real.exp (u x) = g x
  /-- Homogeneous Dirichlet condition at `x = 0`. -/
  boundary_zero : u 0 = 0
  /-- Homogeneous Dirichlet condition at `x = 1`. -/
  boundary_one : u 1 = 0

/-- Method-of-manufactured-solutions (`-mms`) exact solution `u(x) = sin(3 π x)`. -/
def mmsExactSol (x : ℝ) : ℝ :=
  Real.sin (3 * Real.pi * x)

/-- Definitional unfolding of `mmsExactSol`. -/
theorem mmsExactSol_def (x : ℝ) : mmsExactSol x = Real.sin (3 * Real.pi * x) := rfl

/-- Method-of-manufactured-solutions (`-mms`) source term
`g(x) = 9 π² sin(3 π x) - λ exp(sin(3 π x))`. -/
def mmsSourceTerm (lam : ℝ) (x : ℝ) : ℝ :=
  9 * Real.pi ^ 2 * Real.sin (3 * Real.pi * x) - lam * Real.exp (Real.sin (3 * Real.pi * x))

/-- Definitional unfolding of `mmsSourceTerm`. -/
theorem mmsSourceTerm_def (lam : ℝ) (x : ℝ) :
    mmsSourceTerm lam x =
      9 * Real.pi ^ 2 * Real.sin (3 * Real.pi * x) - lam * Real.exp (Real.sin (3 * Real.pi * x)) :=
  rfl

/-- First derivative `u'(x) = 3 π cos(3 π x)` of `mmsExactSol`. -/
theorem deriv_mmsExactSol (x : ℝ) :
    deriv mmsExactSol x = 3 * Real.pi * Real.cos (3 * Real.pi * x) := by
  have hd : HasDerivAt (fun t ↦ Real.sin (3 * Real.pi * t))
      (Real.cos (3 * Real.pi * x) * (3 * Real.pi * 1)) x :=
    ((hasDerivAt_id' x).const_mul (3 * Real.pi)).sin
  change deriv (fun t ↦ Real.sin (3 * Real.pi * t)) x = _
  rw [hd.deriv]; ring

/-- Second derivative `u''(x) = -9 π² sin(3 π x)` of `mmsExactSol`. -/
theorem deriv_deriv_mmsExactSol (x : ℝ) :
    deriv (deriv mmsExactSol) x = -(9 * Real.pi ^ 2 * Real.sin (3 * Real.pi * x)) := by
  have heq : deriv mmsExactSol = fun t ↦ 3 * Real.pi * Real.cos (3 * Real.pi * t) :=
    funext deriv_mmsExactSol
  have hd : HasDerivAt (fun t ↦ 3 * Real.pi * Real.cos (3 * Real.pi * t))
      (3 * Real.pi * (-Real.sin (3 * Real.pi * x) * (3 * Real.pi * 1))) x := by
    simpa using (((hasDerivAt_id' x).const_mul (3 * Real.pi)).cos).const_mul (3 * Real.pi)
  rw [heq, hd.deriv]; ring

/-- `mmsExactSol` is a classical `C²` solution of the Liouville–Bratu BVP on `[0, 1]` with
right-hand side `mmsSourceTerm lam` for every `lam : ℝ`. -/
theorem isClassicalLiouvilleBratuSol_mmsExactSol (lam : ℝ) :
    IsClassicalLiouvilleBratuSol lam (mmsSourceTerm lam) mmsExactSol where
  contDiff_u := by unfold mmsExactSol; fun_prop
  eq_on_Icc x _ := by rw [deriv_deriv_mmsExactSol, mmsExactSol_def, mmsSourceTerm_def]; ring
  boundary_zero := by simp [mmsExactSol_def]
  boundary_one := by rw [mmsExactSol_def, mul_one]; simpa using Real.sin_nat_mul_pi 3

/-! ### Section 2: Continuum Sobolev Space `H₀¹[0, 1]` and Weak Formulation -/

/-- Canonical Sobolev Hilbert space `ℋ = H₀¹[0, 1]` (`SobolevH1.IntervalH1Zero 0 1`). -/
abbrev UnitIntervalH01 : Type :=
  SobolevH1.IntervalH1Zero 0 1

/-- Continuous representative on `ℝ` (constant outside `[0, 1]`) of `u : UnitIntervalH01`. -/
def unitIntervalH01Cont (u : UnitIntervalH01) : ℝ → ℝ :=
  SobolevH1.intervalContRep zero_lt_one (u : SobolevH1.IntervalH1 0 1)

/-- Every `u : UnitIntervalH01` vanishes at `x = 0`. -/
@[simp]
theorem unitIntervalH01Cont_zero (u : UnitIntervalH01) :
    unitIntervalH01Cont u 0 = 0 :=
  SobolevH1.intervalContRep_left_eq_zero zero_lt_one u

/-- Every `u : UnitIntervalH01` vanishes at `x = 1`. -/
@[simp]
theorem unitIntervalH01Cont_one (u : UnitIntervalH01) :
    unitIntervalH01Cont u 1 = 0 :=
  SobolevH1.intervalContRep_right_eq_zero zero_lt_one u

private theorem h01Val_norm_le_wirtinger (u : UnitIntervalH01) :
    ‖TauCeti.W1p.value (u : SobolevH1.IntervalH1 0 1)‖ ≤ (1 / Real.pi) * ‖u‖ := by
  have hw := SobolevH1.intervalH1Zero_norm_value_le_wirtinger zero_lt_one u
  rw [sub_zero] at hw
  exact hw.trans (mul_le_mul_of_nonneg_left
    (TauCeti.W1p.norm_gradient_le (u : SobolevH1.IntervalH1 0 1)) (by positivity))

private theorem norm_expLp_le (u : UnitIntervalH01)
    (hmem : MemLp (fun x ↦ Real.exp (unitIntervalH01Cont u x)) 2
      (volume.restrict (SobolevH1.intervalOpen 0 1 : Set ℝ))) :
    ‖hmem.toLp (fun x ↦ Real.exp (unitIntervalH01Cont u x))‖ ≤
      Real.exp ((1 / 2) * ‖TauCeti.W1p.gradient (u : SobolevH1.IntervalH1 0 1)‖) := by
  have : IsFiniteMeasure (volume.restrict (SobolevH1.intervalOpen 0 1 : Set ℝ)) := by
    rw [SobolevH1.coe_intervalOpen]; exact isFiniteMeasure_restrict.2 (by simp [Real.volume_Ioo])
  have hae : ∀ᵐ x ∂volume.restrict (SobolevH1.intervalOpen 0 1 : Set ℝ),
      ‖hmem.toLp (fun x ↦ Real.exp (unitIntervalH01Cont u x)) x‖ ≤
        Real.exp ((1 / 2) * ‖TauCeti.W1p.gradient (u : SobolevH1.IntervalH1 0 1)‖) := by
    have hpt : ∀ᵐ x ∂volume.restrict (SobolevH1.intervalOpen 0 1 : Set ℝ),
        x ∈ (SobolevH1.intervalOpen 0 1 : Set ℝ) :=
      ae_restrict_mem (by rw [SobolevH1.coe_intervalOpen]; exact measurableSet_Ioo)
    filter_upwards [hpt, hmem.coeFn_toLp] with x hx hxeq
    rw [SobolevH1.coe_intervalOpen] at hx
    rw [hxeq, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ?_
    have hinf := SobolevH1.abs_intervalContRep_le_of_mem_intervalH1Zero zero_lt_one u.property
      (Ioo_subset_Icc_self hx)
    rw [sub_zero, Real.sqrt_one] at hinf
    exact (le_abs_self _).trans hinf
  have hbound := Lp.norm_le_of_ae_bound (by positivity) hae
  have hvol : measureUnivNNReal (volume.restrict (SobolevH1.intervalOpen 0 1 : Set ℝ)) = 1 := by
    ext; simp [measureUnivNNReal, SobolevH1.coe_intervalOpen, Real.volume_Ioo]
  rw [hvol] at hbound; simpa using hbound

/-- Continuum semilinear weak form operator `F(u) ∈ ℋ'` acting on `v ∈ H₀¹[0, 1]` by
`F(u)[v] = ∫₀¹ (u'(x) v'(x) - λ exp(u(x)) v(x)) dx`. -/
def continuumWeakFunctional (lam : ℝ) (u : UnitIntervalH01) : StrongDual ℝ UnitIntervalH01 :=
  let hexpMem : MemLp (fun x ↦ Real.exp (unitIntervalH01Cont u x)) 2
      (volume.restrict (SobolevH1.intervalOpen 0 1 : Set ℝ)) := by
    rw [SobolevH1.coe_intervalOpen]
    exact memLp_unitInterval_of_continuousOn
      (Real.continuous_exp.comp
        (SobolevH1.continuous_intervalContRep zero_lt_one _)).continuousOn
  let expL2 := hexpMem.toLp (fun x ↦ Real.exp (unitIntervalH01Cont u x))
  LinearMap.mkContinuous
    { toFun := fun v ↦
        ⟪TauCeti.W1p.gradient (u : SobolevH1.IntervalH1 0 1),
            TauCeti.W1p.gradient (v : SobolevH1.IntervalH1 0 1)⟫ -
          ⟪lam • expL2, TauCeti.W1p.value (v : SobolevH1.IntervalH1 0 1)⟫
      map_add' := fun v₁ v₂ ↦ by
        simp only [Submodule.coe_add, ← TauCeti.W1p.gradientL_apply, ← TauCeti.W1p.valueL_apply,
          map_add, inner_add_right]; ring
      map_smul' := fun c v ↦ by
        simp only [Submodule.coe_smul, ← TauCeti.W1p.gradientL_apply, ← TauCeti.W1p.valueL_apply,
          map_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul]; ring }
    (‖TauCeti.W1p.gradient (u : SobolevH1.IntervalH1 0 1)‖ +
      |lam| * Real.exp ((1 / 2) * ‖TauCeti.W1p.gradient (u : SobolevH1.IntervalH1 0 1)‖) / Real.pi)
    fun v ↦ by
      have h1 : |⟪TauCeti.W1p.gradient (u : SobolevH1.IntervalH1 0 1),
            TauCeti.W1p.gradient (v : SobolevH1.IntervalH1 0 1)⟫| ≤
          ‖TauCeti.W1p.gradient (u : SobolevH1.IntervalH1 0 1)‖ * ‖v‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left
            (TauCeti.W1p.norm_gradient_le (v : SobolevH1.IntervalH1 0 1)) (norm_nonneg _))
      have h2 : |⟪lam • expL2, TauCeti.W1p.value (v : SobolevH1.IntervalH1 0 1)⟫| ≤
          (|lam| * Real.exp ((1 / 2) * ‖TauCeti.W1p.gradient (u : SobolevH1.IntervalH1 0 1)‖) /
            Real.pi) * ‖v‖ := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs]
        calc |lam| * ‖expL2‖ * ‖TauCeti.W1p.value (v : SobolevH1.IntervalH1 0 1)‖
            ≤ (|lam| * Real.exp ((1 / 2) *
                ‖TauCeti.W1p.gradient (u : SobolevH1.IntervalH1 0 1)‖)) * ((1 / Real.pi) * ‖v‖)
                  := by
              gcongr; exacts [norm_expLp_le u hexpMem, h01Val_norm_le_wirtinger v]
          _ = (|lam| * Real.exp ((1 / 2) *
                ‖TauCeti.W1p.gradient (u : SobolevH1.IntervalH1 0 1)‖) / Real.pi) * ‖v‖ := by ring
      calc ‖⟪TauCeti.W1p.gradient (u : SobolevH1.IntervalH1 0 1),
              TauCeti.W1p.gradient (v : SobolevH1.IntervalH1 0 1)⟫ -
            ⟪lam • expL2, TauCeti.W1p.value (v : SobolevH1.IntervalH1 0 1)⟫‖
          ≤ |⟪TauCeti.W1p.gradient (u : SobolevH1.IntervalH1 0 1),
                TauCeti.W1p.gradient (v : SobolevH1.IntervalH1 0 1)⟫| +
              |⟪lam • expL2, TauCeti.W1p.value (v : SobolevH1.IntervalH1 0 1)⟫| := by
            rw [Real.norm_eq_abs]; exact abs_sub _ _
        _ ≤ _ := by linarith

/-- Paired evaluation `F(u)[v]` of the continuum Liouville–Bratu weak operator. -/
def continuumWeakOp (lam : ℝ) (u v : UnitIntervalH01) : ℝ :=
  continuumWeakFunctional lam u v

private theorem ae_exp_smul_val (lam : ℝ) (u v : UnitIntervalH01)
    (hexpMem : MemLp (fun x ↦ Real.exp (unitIntervalH01Cont u x)) 2
      (volume.restrict (SobolevH1.intervalOpen 0 1 : Set ℝ))) :
    (fun x ↦ (⟪(lam • hexpMem.toLp (fun y ↦ Real.exp (unitIntervalH01Cont u y))) x,
        TauCeti.W1p.value (v : SobolevH1.IntervalH1 0 1) x⟫ : ℝ))
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ lam * Real.exp (TauCeti.W1p.value (u : SobolevH1.IntervalH1 0 1) x) *
        TauCeti.W1p.value (v : SobolevH1.IntervalH1 0 1) x := by
  have hsmul : ⇑(lam • hexpMem.toLp _) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      lam • ⇑(hexpMem.toLp _) := by
    simpa only [SobolevH1.coe_intervalOpen] using Lp.coeFn_smul lam (hexpMem.toLp _)
  have hexp : ⇑(hexpMem.toLp _) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ Real.exp (unitIntervalH01Cont u x) := by
    simpa only [SobolevH1.coe_intervalOpen] using hexpMem.coeFn_toLp
  have hval := SobolevH1.value_ae_eq_intervalContRep zero_lt_one (u : SobolevH1.IntervalH1 0 1)
  filter_upwards [hsmul, hexp, hval] with x hx1 hx2 hx3
  change TauCeti.W1p.value (v : SobolevH1.IntervalH1 0 1) x * (lam • hexpMem.toLp _) x = _
  rw [hx1, Pi.smul_apply, smul_eq_mul, hx2, unitIntervalH01Cont, ← hx3]; ring

private theorem integrable_grad_mul_grad (u v : UnitIntervalH01) :
    Integrable
      (fun x ↦ TauCeti.W1p.gradient (u : SobolevH1.IntervalH1 0 1) x *
        TauCeti.W1p.gradient (v : SobolevH1.IntervalH1 0 1) x)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have h := L2.integrable_inner (𝕜 := ℝ) (TauCeti.W1p.gradient (u : SobolevH1.IntervalH1 0 1))
    (TauCeti.W1p.gradient (v : SobolevH1.IntervalH1 0 1))
  simp only [SobolevH1.coe_intervalOpen] at h; simpa [mul_comm] using h

private theorem integrable_exp_mul_value (lam : ℝ) (u v : UnitIntervalH01) :
    Integrable
      (fun x ↦ lam * Real.exp (TauCeti.W1p.value (u : SobolevH1.IntervalH1 0 1) x) *
        TauCeti.W1p.value (v : SobolevH1.IntervalH1 0 1) x)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hexpMem : MemLp (fun x ↦ Real.exp (unitIntervalH01Cont u x)) 2
      (volume.restrict (SobolevH1.intervalOpen 0 1 : Set ℝ)) := by
    rw [SobolevH1.coe_intervalOpen]
    exact memLp_unitInterval_of_continuousOn
      (Real.continuous_exp.comp
        (SobolevH1.continuous_intervalContRep zero_lt_one _)).continuousOn
  have h := L2.integrable_inner (𝕜 := ℝ) (lam • hexpMem.toLp _)
    (TauCeti.W1p.value (v : SobolevH1.IntervalH1 0 1))
  simp only [SobolevH1.coe_intervalOpen] at h
  exact h.congr (ae_exp_smul_val lam u v hexpMem)

/-- Interval-integral formula `F(u)[v] = ∫₀¹ (u'(x) v'(x) - λ exp(u(x)) v(x)) dx`. -/
theorem continuumWeakOp_def (lam : ℝ) (u v : UnitIntervalH01) :
    continuumWeakOp lam u v =
      ∫ x in (0 : ℝ)..1,
        (TauCeti.W1p.gradient (u : SobolevH1.IntervalH1 0 1) x *
            TauCeti.W1p.gradient (v : SobolevH1.IntervalH1 0 1) x -
          lam * Real.exp (TauCeti.W1p.value (u : SobolevH1.IntervalH1 0 1) x) *
            TauCeti.W1p.value (v : SobolevH1.IntervalH1 0 1) x) := by
  let hexpMem : MemLp (fun x ↦ Real.exp (unitIntervalH01Cont u x)) 2
      (volume.restrict (SobolevH1.intervalOpen 0 1 : Set ℝ)) := by
    rw [SobolevH1.coe_intervalOpen]
    exact memLp_unitInterval_of_continuousOn
      (Real.continuous_exp.comp
        (SobolevH1.continuous_intervalContRep zero_lt_one _)).continuousOn
  let expL2 := hexpMem.toLp (fun x ↦ Real.exp (unitIntervalH01Cont u x))
  have hval_eval : continuumWeakOp lam u v =
      ⟪TauCeti.W1p.gradient (u : SobolevH1.IntervalH1 0 1),
          TauCeti.W1p.gradient (v : SobolevH1.IntervalH1 0 1)⟫ -
        ⟪lam • expL2, TauCeti.W1p.value (v : SobolevH1.IntervalH1 0 1)⟫ := rfl
  rw [hval_eval, L2.inner_def, L2.inner_def]
  simp only [SobolevH1.coe_intervalOpen]
  rw [integral_congr_ae (ae_exp_smul_val lam u v hexpMem),
    ← integral_sub _ (integrable_exp_mul_value lam u v),
    restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  · refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x _ ↦ ?_)
    simp [mul_comm]
  · simpa [mul_comm] using integrable_grad_mul_grad u v

/-- Additivity of `F(u)[v]` in the test function `v ∈ H₀¹[0, 1]`. -/
theorem continuumWeakOp_add_right (lam : ℝ) (u v₁ v₂ : UnitIntervalH01) :
    continuumWeakOp lam u (v₁ + v₂) = continuumWeakOp lam u v₁ + continuumWeakOp lam u v₂ :=
  map_add (continuumWeakFunctional lam u) v₁ v₂

/-- Scalar homogeneity of `F(u)[v]` in the test function `v ∈ H₀¹[0, 1]`. -/
theorem continuumWeakOp_smul_right (lam c : ℝ) (u v : UnitIntervalH01) :
    continuumWeakOp lam u (c • v) = c * continuumWeakOp lam u v :=
  map_smul (continuumWeakFunctional lam u) c v

/-- Nonlinearity of `u ↦ F(u)` in `u` whenever `λ ≠ 0`: `F(0 + 0) ≠ F(0) + F(0)`. -/
theorem continuumWeakFunctional_not_add_left {lam : ℝ} (hlam : lam ≠ 0) :
    ∃ u₁ u₂ : UnitIntervalH01,
      continuumWeakFunctional lam (u₁ + u₂) ≠
        continuumWeakFunctional lam u₁ + continuumWeakFunctional lam u₂ := by
  refine ⟨0, 0, fun heq ↦ ?_⟩
  let s : UnitIntervalH01 := SobolevH1.intervalSineMode zero_lt_one
  have hs := congrArg (fun f : StrongDual ℝ UnitIntervalH01 ↦ f s) heq
  simp only [add_zero, add_apply] at hs
  have h0val : continuumWeakFunctional lam 0 s = -(lam * (2 / Real.pi)) := by
    change continuumWeakOp lam 0 s = _
    rw [continuumWeakOp_def]
    have hae : (fun x ↦
          TauCeti.W1p.gradient ((0 : UnitIntervalH01) : SobolevH1.IntervalH1 0 1) x *
              TauCeti.W1p.gradient (s : SobolevH1.IntervalH1 0 1) x -
            lam * Real.exp
                (TauCeti.W1p.value ((0 : UnitIntervalH01) : SobolevH1.IntervalH1 0 1) x) *
              TauCeti.W1p.value (s : SobolevH1.IntervalH1 0 1) x)
        =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ -(lam * Real.sin (Real.pi * x)) := by
      have hg0 : ⇑(TauCeti.W1p.gradient ((0 : UnitIntervalH01) : SobolevH1.IntervalH1 0 1))
          =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
        have h0 : TauCeti.W1p.gradient ((0 : UnitIntervalH01) : SobolevH1.IntervalH1 0 1) = 0 := by
          change TauCeti.W1p.gradient (0 : SobolevH1.IntervalH1 0 1) = 0
          rw [← TauCeti.W1p.gradientL_apply, map_zero]
        rw [h0]
        simpa only [SobolevH1.coe_intervalOpen] using
          (Lp.coeFn_zero ℝ 2 (volume.restrict (SobolevH1.intervalOpen 0 1 : Set ℝ)))
      have hv0 := SobolevH1.value_ae_eq_intervalContRep zero_lt_one
        ((0 : UnitIntervalH01) : SobolevH1.IntervalH1 0 1)
      have hvs := SobolevH1.value_ae_eq_intervalContRep zero_lt_one
        (s : SobolevH1.IntervalH1 0 1)
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hg0, hv0, hvs] with x hx hxg0 hxv0 hxvs
      have hc0 : SobolevH1.intervalContRep zero_lt_one
          ((0 : UnitIntervalH01) : SobolevH1.IntervalH1 0 1) x = 0 :=
        SobolevH1.intervalContRep_zero zero_lt_one x
      have hcs : SobolevH1.intervalContRep zero_lt_one (s : SobolevH1.IntervalH1 0 1) x =
          Real.sin (Real.pi * x) := by
        simpa [s, sub_zero, div_one] using
          SobolevH1.intervalContRep_intervalSineMode zero_lt_one (Ioo_subset_Icc_self hx)
      rw [hxg0, Pi.zero_apply, zero_mul, zero_sub, hxv0, hc0, Real.exp_zero, mul_one, hxvs, hcs]
    rw [intervalIntegral.integral_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc,
      integral_congr_ae hae, restrict_Ioo_eq_restrict_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_neg,
      intervalIntegral.integral_const_mul]
    congr 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x ↦ -Real.cos (Real.pi * x) / Real.pi)
      (f' := fun x ↦ Real.sin (Real.pi * x)) (a := 0) (b := 1)
      (fun x _ ↦ by
        have hd : HasDerivAt (fun t ↦ -Real.cos (Real.pi * t) / Real.pi)
            (-(-Real.sin (Real.pi * x) * (Real.pi * 1)) / Real.pi) x :=
          ((((hasDerivAt_id' x).const_mul Real.pi).cos).neg).div_const Real.pi
        convert hd using 1; field_simp [Real.pi_ne_zero])
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)
    rw [hftc, mul_one, mul_zero, Real.cos_pi, Real.cos_zero]; ring
  rw [h0val] at hs
  rcases mul_eq_zero.1 (by linarith : lam * (2 / Real.pi) = 0) with h1 | h2
  · exact hlam h1
  · exact div_ne_zero two_ne_zero Real.pi_ne_zero h2

/-- Continuum right-hand side functional `ℓ ∈ ℋ'` built from `g ∈ L²(0, 1)`, acting by
`ℓ[v] = ⟪g, v⟫_{L²} = ∫₀¹ g(x) v(x) dx`. -/
def continuumRhsFunctional (g : UnitIntervalL2) : StrongDual ℝ UnitIntervalH01 :=
  let hgMem : MemLp (g : ℝ → ℝ) 2 (volume.restrict (SobolevH1.intervalOpen 0 1 : Set ℝ)) := by
    rw [SobolevH1.coe_intervalOpen]; exact Lp.memLp g
  let gOpen := hgMem.toLp g
  LinearMap.mkContinuous
    { toFun := fun v ↦ ⟪gOpen, TauCeti.W1p.value (v : SobolevH1.IntervalH1 0 1)⟫
      map_add' := fun v₁ v₂ ↦ by
        simp only [Submodule.coe_add, ← TauCeti.W1p.valueL_apply, map_add, inner_add_right]
      map_smul' := fun c v ↦ by
        simp only [Submodule.coe_smul, ← TauCeti.W1p.valueL_apply, map_smul, inner_smul_right,
          RingHom.id_apply, smul_eq_mul] }
    (‖g‖ * (1 / Real.pi))
    fun v ↦ by
      rw [Real.norm_eq_abs]
      refine (abs_real_inner_le_norm gOpen _).trans ?_
      have hgnorm : ‖gOpen‖ = ‖g‖ := by
        rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hgMem.coeFn_toLp, SobolevH1.coe_intervalOpen]
      rw [hgnorm]
      calc ‖g‖ * ‖TauCeti.W1p.value (v : SobolevH1.IntervalH1 0 1)‖
          ≤ ‖g‖ * ((1 / Real.pi) * ‖v‖) :=
            mul_le_mul_of_nonneg_left (h01Val_norm_le_wirtinger v) (norm_nonneg g)
        _ = (‖g‖ * (1 / Real.pi)) * ‖v‖ := by ring

/-- Integral formula `ℓ[v] = ∫₀¹ g(x) v(x) dx` for `continuumRhsFunctional`. -/
theorem continuumRhsFunctional_apply (g : UnitIntervalL2) (v : UnitIntervalH01) :
    continuumRhsFunctional g v =
      ∫ x in (0 : ℝ)..1, g x * TauCeti.W1p.value (v : SobolevH1.IntervalH1 0 1) x := by
  let hgMem : MemLp (g : ℝ → ℝ) 2 (volume.restrict (SobolevH1.intervalOpen 0 1 : Set ℝ)) := by
    rw [SobolevH1.coe_intervalOpen]; exact Lp.memLp g
  have hae : ⇑(hgMem.toLp g) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] g := by
    simpa only [SobolevH1.coe_intervalOpen] using hgMem.coeFn_toLp
  have hval : continuumRhsFunctional g v =
      ⟪hgMem.toLp g, TauCeti.W1p.value (v : SobolevH1.IntervalH1 0 1)⟫ := rfl
  rw [hval, L2.inner_def]
  simp only [SobolevH1.coe_intervalOpen]
  conv_rhs => rw [intervalIntegral.integral_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [hae] with x hx
  simp [hx, mul_comm]

/-- Continuum weak formulation of the 1D Liouville–Bratu BVP on `ℋ = H₀¹[0, 1]`:
`F(u) = ℓ` in `ℋ'`. -/
def IsWeakLiouvilleBratuSol (lam : ℝ) (g : UnitIntervalL2) (u : UnitIntervalH01) : Prop :=
  continuumWeakFunctional lam u = continuumRhsFunctional g

/-- Pointwise test-function characterization `∀ v ∈ H₀¹[0, 1], F(u)[v] = ℓ[v]`. -/
theorem isWeakLiouvilleBratuSol_iff (lam : ℝ) (g : UnitIntervalL2) (u : UnitIntervalH01) :
    IsWeakLiouvilleBratuSol lam g u ↔
      ∀ v : UnitIntervalH01, continuumWeakOp lam u v = continuumRhsFunctional g v :=
  ContinuousLinearMap.ext_iff

/-! ### Integration-by-Parts Bridge from Classical `C²` Solutions to `H₀¹[0, 1]` -/

private theorem memIntervalH1_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    SobolevH1.MemIntervalH1 0 1 f := by
  rw [SobolevH1.memIntervalH1_def]
  refine SobolevH1.memDomainH1_of_contDiffOn hf.contDiffOn ?_ ?_
  · rw [SobolevH1.coe_intervalOpen]
    exact memLp_unitInterval_of_continuousOn hf.continuous.continuousOn
  · rw [SobolevH1.coe_intervalOpen]
    exact (memLp_unitInterval_of_continuousOn (hf.continuous_deriv le_rfl).continuousOn).ae_eq
      (Filter.Eventually.of_forall fun _ ↦ gradient_eq_deriv'.symm)

private theorem gradient_toIntervalH1_of_contDiff_ae {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    TauCeti.W1p.gradient (memIntervalH1_of_contDiff hf).toIntervalH1
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] deriv f := by
  have hmem_v : MemLp f 2 (volume.restrict (SobolevH1.intervalOpen 0 1 : Set ℝ)) := by
    rw [SobolevH1.coe_intervalOpen]
    exact memLp_unitInterval_of_continuousOn hf.continuous.continuousOn
  have hmem_g : MemLp (gradient f) 2 (volume.restrict (SobolevH1.intervalOpen 0 1 : Set ℝ)) := by
    rw [SobolevH1.coe_intervalOpen]
    exact (memLp_unitInterval_of_continuousOn (hf.continuous_deriv le_rfl).continuousOn).ae_eq
      (Filter.Eventually.of_forall fun _ ↦ gradient_eq_deriv'.symm)
  obtain ⟨w, hwv, hwg⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn
    (Omega := SobolevH1.intervalOpen 0 1) hf.contDiffOn hmem_v hmem_g
  simp only [SobolevH1.coe_intervalOpen] at hwv hwg
  rw [← (memIntervalH1_of_contDiff hf).eq_toIntervalH1 hwv]
  filter_upwards [hwg] with x hx
  rwa [gradient_eq_deriv'] at hx

/-- Canonical lift of a classical `C²` solution of the Liouville–Bratu BVP to `H₀¹[0, 1]`. -/
def classicalSolToH01 {lam : ℝ} {g u : ℝ → ℝ}
    (hu : IsClassicalLiouvilleBratuSol lam g u) : UnitIntervalH01 :=
  let hu1 : ContDiff ℝ 1 u := hu.contDiff_u.of_le (by norm_num)
  let hmem : SobolevH1.MemIntervalH1 0 1 u :=
    (SobolevH1.memIntervalH1_def 0 1 u).2
      (SobolevH1.memDomainH1_of_contDiffOn hu1.contDiffOn
        (by rw [SobolevH1.coe_intervalOpen]
            exact memLp_unitInterval_of_continuousOn hu1.continuous.continuousOn)
        (by rw [SobolevH1.coe_intervalOpen]
            exact (memLp_unitInterval_of_continuousOn
              (hu1.continuous_deriv le_rfl).continuousOn).ae_eq
              (Filter.Eventually.of_forall fun _ ↦ gradient_eq_deriv'.symm)))
  ⟨hmem.toIntervalH1, by
    change hmem.toIntervalH1 ∈ SobolevH1.intervalH1ZeroSubmodule 0 1
    rw [SobolevH1.mem_intervalH1Zero_iff_endpoints_eq_zero zero_lt_one]
    refine ⟨?_, ?_⟩
    · rw [SobolevH1.intervalContRep_eq_of_continuousOn zero_lt_one _ hu1.continuous.continuousOn
        hmem.value_toIntervalH1_ae (left_mem_Icc.2 zero_le_one), hu.boundary_zero]
    · rw [SobolevH1.intervalContRep_eq_of_continuousOn zero_lt_one _ hu1.continuous.continuousOn
        hmem.value_toIntervalH1_ae (right_mem_Icc.2 zero_le_one), hu.boundary_one]⟩

/-- Canonical `L²(0, 1)` lift of the source term `g` of a classical `C²` solution. -/
def classicalSolRhsL2 {lam : ℝ} {g u : ℝ → ℝ}
    (hu : IsClassicalLiouvilleBratuSol lam g u) : UnitIntervalL2 :=
  let hu' : ContDiff ℝ 1 (deriv u) := (contDiff_succ_iff_deriv.1 hu.contDiff_u).2.2
  let hgMem : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    memLp_unitInterval_of_continuousOn
      (((hu'.continuous_deriv le_rfl).neg.sub
        (continuous_const.mul
          (Real.continuous_exp.comp hu.contDiff_u.continuous))).continuousOn.congr
        fun x hx ↦ (hu.eq_on_Icc x hx).symm)
  hgMem.toLp g

/-- **Integration by parts for the continuum Liouville–Bratu weak form**: every classical `C²`
solution `u` of `-u'' - λ e^u = g` on `[0, 1]` with `u(0) = u(1) = 0` is a weak solution in
`ℋ = H₀¹[0, 1]`. -/
theorem isWeakLiouvilleBratuSol_of_isClassical {lam : ℝ} {g u : ℝ → ℝ}
    (hu : IsClassicalLiouvilleBratuSol lam g u) :
    IsWeakLiouvilleBratuSol lam (classicalSolRhsL2 hu) (classicalSolToH01 hu) := by
  rw [isWeakLiouvilleBratuSol_iff]
  intro v
  have hu1 : ContDiff ℝ 1 u := hu.contDiff_u.of_le (by norm_num)
  have hu' : ContDiff ℝ 1 (deriv u) := (contDiff_succ_iff_deriv.1 hu.contDiff_u).2.2
  let uH1 : SobolevH1.IntervalH1 0 1 := (memIntervalH1_of_contDiff hu1).toIntervalH1
  let duH1 : SobolevH1.IntervalH1 0 1 := (memIntervalH1_of_contDiff hu').toIntervalH1
  have huH1_eq : (classicalSolToH01 hu : SobolevH1.IntervalH1 0 1) = uH1 := rfl
  have hibp :=
    SobolevH1.intervalH1_integration_by_parts_of_right_mem_zero zero_lt_one duH1 v.property
  have hgrad_eq :
      ∫ x in (0 : ℝ)..1,
        TauCeti.W1p.gradient uH1 x * TauCeti.W1p.gradient (v : SobolevH1.IntervalH1 0 1) x =
      ∫ x in (0 : ℝ)..1,
        TauCeti.W1p.value duH1 x * TauCeti.W1p.gradient (v : SobolevH1.IntervalH1 0 1) x := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      ← restrict_Ioo_eq_restrict_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [gradient_toIntervalH1_of_contDiff_ae hu1,
      (memIntervalH1_of_contDiff hu').value_toIntervalH1_ae] with x hgx hvx
    rw [hgx, hvx]
  have hhess_eq :
      ∫ x in (0 : ℝ)..1,
        TauCeti.W1p.gradient duH1 x * TauCeti.W1p.value (v : SobolevH1.IntervalH1 0 1) x =
      ∫ x in (0 : ℝ)..1,
        deriv (deriv u) x * TauCeti.W1p.value (v : SobolevH1.IntervalH1 0 1) x := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      ← restrict_Ioo_eq_restrict_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [gradient_toIntervalH1_of_contDiff_ae hu'] with x hx
    rw [hx]
  have hint_l : Integrable
      (fun x ↦ -(deriv (deriv u) x * TauCeti.W1p.value (v : SobolevH1.IntervalH1 0 1) x))
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have h := L2.integrable_inner (𝕜 := ℝ) (TauCeti.W1p.gradient duH1)
      (TauCeti.W1p.value (v : SobolevH1.IntervalH1 0 1))
    simp only [SobolevH1.coe_intervalOpen] at h
    refine h.neg.congr ?_
    filter_upwards [gradient_toIntervalH1_of_contDiff_ae hu'] with x hx
    change -(TauCeti.W1p.value (v : SobolevH1.IntervalH1 0 1) x * TauCeti.W1p.gradient duH1 x) = _
    rw [hx, mul_comm]
  have hint_e := integrable_exp_mul_value lam (classicalSolToH01 hu) v
  rw [huH1_eq] at hint_e
  rw [continuumWeakOp_def, continuumRhsFunctional_apply, huH1_eq,
    intervalIntegral.integral_sub
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one |>.2
        (huH1_eq ▸ integrable_grad_mul_grad (classicalSolToH01 hu) v))
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one |>.2 hint_e),
    hgrad_eq, hibp, hhess_eq,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc,
    ← integral_neg, ← integral_sub hint_l hint_e]
  refine integral_congr_ae ?_
  have hval_u : TauCeti.W1p.value uH1 =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] u :=
    (memIntervalH1_of_contDiff hu1).value_toIntervalH1_ae
  have hgMem : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    memLp_unitInterval_of_continuousOn
      (((hu'.continuous_deriv le_rfl).neg.sub
        (continuous_const.mul
          (Real.continuous_exp.comp hu.contDiff_u.continuous))).continuousOn.congr
        fun x hx ↦ (hu.eq_on_Icc x hx).symm)
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hval_u, hgMem.coeFn_toLp] with x hx hxu hxg
  change -(deriv (deriv u) x * _) - lam * Real.exp (TauCeti.W1p.value uH1 x) * _ =
    (classicalSolRhsL2 hu : ℝ → ℝ) x * _
  rw [classicalSolRhsL2, hxu, hxg, ← hu.eq_on_Icc x (Ioo_subset_Icc_self hx)]
  ring

/-- Non-vacuity witness: for every `λ : ℝ`, the manufactured solution `u(x) = sin(3 π x)` yields a
genuine weak solution in `ℋ = H₀¹[0, 1]`. -/
theorem exists_isWeakLiouvilleBratuSol_mms (lam : ℝ) :
    ∃ (g : UnitIntervalL2) (u : UnitIntervalH01), IsWeakLiouvilleBratuSol lam g u :=
  ⟨classicalSolRhsL2 (isClassicalLiouvilleBratuSol_mmsExactSol lam),
    classicalSolToH01 (isClassicalLiouvilleBratuSol_mmsExactSol lam),
    isWeakLiouvilleBratuSol_of_isClassical (isClassicalLiouvilleBratuSol_mmsExactSol lam)⟩

end Papers.arxiv_2101_05408
