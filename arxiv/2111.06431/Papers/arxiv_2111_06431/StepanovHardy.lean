module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fathi Hassine, "Stabilization for
   Euler-Bernoulli beam equation with a local degenerated Kelvin-Voigt damping",
   arXiv:2111.06431 (v1), https://arxiv.org/abs/2111.06431. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.ComplexInterval.SecondOrder
public import PaperLib.Analysis.Sobolev.IntervalComplex
public import PaperLib.MeasureTheory.Integral.TwoWeightHardy.FiniteInterval

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# `H²(a, b; ℂ)` Sobolev Spaces and Stepanov Weighted Hardy Inequality

Formalization of `H²` interval predicates and Stepanov's Muckenhoupt-type weighted Hardy
inequality (`Lemma 3.1`, `(3.1)`) from Section 3 of Fathi
Hassine, *Stabilization for Euler-Bernoulli beam equation with a local degenerated Kelvin-Voigt
damping* (`arXiv:2111.06431v1`, `Beam_KV.tex`), together with
canonical bridges to `Sobolev.W22Complex` and `TwoWeightHardy.FiniteInterval`.

## Main declarations

* `Papers.«arxiv-2111.06431».IsInH2Interval`: membership in `H²(a, b; ℂ)` (`f` and `deriv f` in
  `TauCeti.IsInH1Interval a b`), with `_def`, `_iff`, interior differentiability, closure, and
  `Sobolev.W22Complex` bridges (`exists_w22Complex_of_isInH2Interval`,
  `isInH2Interval_iff_exists_w22Complex`, `exists_isInH2Interval_of_w22Complex`,
  `IsInH2Interval.of_eqOn`).
* `Papers.«arxiv-2111.06431».stepanov_hardy_necessary`, `stepanov_hardy_sufficient`,
  `stepanov_hardy_sufficient_dual`, `stepanov_two_mul_counterexample`,
  `stepanov_swapped_limits_counterexample` (`Lemma 3.1`, `(3.1)`): necessity and
  sufficiency (`C ≤ 4 * K`) of the Muckenhoupt condition on `(0, L)`, explicit counterexamples
  against `C ≤ 2 * K` (`ρ₁ x = x ^ (-2 : ℝ)`, `ρ₂ x = 1`, `f s = s ^ (-2 / 5 : ℝ)`) and against
  the swapped integration limits `(0, L - x)` vs `(L - x, L)` (`ρ₁ = 1`, `ρ₂ x = x ^ 2`), together
  with bridges to `MeasureTheory.conjHardyBradleyConstIoo`,
  `MeasureTheory.hardyBradleyConstIoo`, `MeasureTheory.lintegral_eConjHardyOp_sq_mul_le_Ioo`, and
  `MeasureTheory.lintegral_eHardyOp_sq_mul_le_Ioo`.

## Formalization notes

* Lemma 3.1 (`arXiv:2111.06431v1`, Section 3, `Beam_KV.tex:312`) states `K ≤ C ≤ 2K`
  instead of the sharp Muckenhoupt bound `K ≤ C ≤ 4K` (disproved by
  `stepanov_two_mul_counterexample`) and writes the swapped integration limits
  `(∫_0^{L-x} ρ₁) (∫_{L-x}^L ρ₂⁻¹)` for `Tf(x) = ∫_0^x f(s) ds` instead of
  `(∫_x^L ρ₁) (∫_0^x ρ₂⁻¹)` (disproved by `stepanov_swapped_limits_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2111_06431

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal Interval Topology

/-! ### Second-order interval Sobolev space `H²(a, b; ℂ)` -/

section H2Interval

variable {a b : ℝ} {f g : ℝ → ℂ}

/-- Membership predicate for the complex second-order Sobolev space `H²(a, b; ℂ)`: both `f` and
its classical derivative `deriv f` belong to `TauCeti.IsInH1Interval a b`. -/
@[expose] def IsInH2Interval (a b : ℝ) (f : ℝ → ℂ) : Prop :=
  TauCeti.IsInH1Interval a b f ∧ TauCeti.IsInH1Interval a b (deriv f)

theorem isInH2Interval_def (a b : ℝ) (f : ℝ → ℂ) :
    IsInH2Interval a b f = (TauCeti.IsInH1Interval a b f ∧ TauCeti.IsInH1Interval a b (deriv f)) :=
  rfl

@[grind =] theorem isInH2Interval_iff :
    IsInH2Interval a b f ↔ TauCeti.IsInH1Interval a b f ∧ TauCeti.IsInH1Interval a b (deriv f) :=
  Iff.rfl

theorem IsInH2Interval.isInH1Interval (hf : IsInH2Interval a b f) : TauCeti.IsInH1Interval a b f :=
  hf.1
theorem IsInH2Interval.isInH1Interval_deriv (hf : IsInH2Interval a b f) :
    TauCeti.IsInH1Interval a b (deriv f) := hf.2
theorem IsInH2Interval.isInL2Interval (hf : IsInH2Interval a b f) : TauCeti.IsInL2Interval a b f :=
  hf.1.isInL2Interval
theorem IsInH2Interval.isInL2Interval_deriv (hf : IsInH2Interval a b f) :
    TauCeti.IsInL2Interval a b (deriv f) := hf.2.isInL2Interval
theorem IsInH2Interval.memLp_deriv_deriv (hf : IsInH2Interval a b f) :
    MemLp (deriv (deriv f)) 2 (volume.restrict (Ioo a b)) := hf.2.memLp_deriv
theorem IsInH2Interval.continuousOn (hf : IsInH2Interval a b f) : ContinuousOn f (Icc a b) :=
  hf.1.continuousOn
theorem IsInH2Interval.continuousOn_deriv (hf : IsInH2Interval a b f) :
    ContinuousOn (deriv f) (Icc a b) := hf.2.continuousOn

/-- Every function in `H²(a, b; ℂ)` is classically differentiable at every interior point
`x ∈ Ioo a b` when `a < b`. -/
theorem IsInH2Interval.differentiableAt (hab : a < b) (hf : IsInH2Interval a b f)
    {x : ℝ} (hx : x ∈ Ioo a b) : DifferentiableAt ℝ f x := by
  have hint : IntervalIntegrable (deriv f) volume a b := hf.1.intervalIntegrable_deriv hab.le
  have hcont : ContinuousAt (deriv f) x :=
    (hf.2.continuousOn.mono Ioo_subset_Icc_self).continuousAt (Ioo_mem_nhds hx.1 hx.2)
  have hmeas : StronglyMeasurableAtFilter (deriv f) (𝓝 x) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
      (hf.2.continuousOn.mono Ioo_subset_Icc_self) x hx
  have hderiv : HasDerivAt (fun t ↦ f a + ∫ s in a..t, deriv f s) (deriv f x) x :=
    (integral_hasDerivAt_right (hint.mono_set (by
      rw [uIcc_of_le hab.le, uIcc_of_le hx.1.le]; exact Icc_subset_Icc_right hx.2.le))
      hmeas hcont).const_add (f a)
  have heq : (fun t ↦ f a + ∫ s in a..t, deriv f s) =ᶠ[𝓝 x] f := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    rw [hf.1.integral_deriv_eq_sub (left_mem_Icc.2 hab.le) (Ioo_subset_Icc_self ht), add_sub_cancel]
  exact (hderiv.congr_of_eventuallyEq heq.symm).differentiableAt

theorem isInH2Interval_zero (a b : ℝ) : IsInH2Interval a b 0 :=
  ⟨TauCeti.isInH1Interval_zero a b, by
    rw [show deriv (0 : ℝ → ℂ) = 0 from funext fun _ ↦ deriv_const _ 0]
    exact TauCeti.isInH1Interval_zero a b⟩

theorem isInH2Interval_const (a b : ℝ) (c : ℂ) : IsInH2Interval a b (fun _ ↦ c) :=
  ⟨TauCeti.isInH1Interval_const a b c, by
    rw [show deriv (fun _ : ℝ ↦ c) = 0 from funext fun _ ↦ deriv_const _ c]
    exact TauCeti.isInH1Interval_zero a b⟩

theorem IsInH2Interval.neg (hf : IsInH2Interval a b f) : IsInH2Interval a b (-f) :=
  ⟨hf.1.neg, by rw [show deriv (-f) = -deriv f from funext fun _ ↦ deriv.neg]; exact hf.2.neg⟩

theorem IsInH2Interval.const_smul (hf : IsInH2Interval a b f) (c : ℂ) :
    IsInH2Interval a b (c • f) := by
  refine ⟨hf.1.const_smul c, ?_⟩
  rw [show deriv (c • f) = c • deriv f from funext fun _ ↦ deriv_const_smul_field c f]
  exact hf.2.const_smul c

theorem IsInH2Interval.add_of_differentiableAt_endpoints (hab : a < b)
    (hf : IsInH2Interval a b f) (hg : IsInH2Interval a b g)
    (hfa : DifferentiableAt ℝ f a) (hfb : DifferentiableAt ℝ f b)
    (hga : DifferentiableAt ℝ g a) (hgb : DifferentiableAt ℝ g b) :
    IsInH2Interval a b (f + g) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  have heq : EqOn (deriv (f + g)) (deriv f + deriv g) (Icc a b) := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.1 with rfl | hax
    · exact deriv_add hfa hga
    · rcases eq_or_lt_of_le hx.2 with rfl | hxb
      · exact deriv_add hfb hgb
      · exact deriv_add (hf.differentiableAt hab ⟨hax, hxb⟩) (hg.differentiableAt hab ⟨hax, hxb⟩)
  rw [TauCeti.isInH1Interval_iff]
  refine ⟨(hf.2.continuousOn.add hg.2.continuousOn).congr heq, ?_⟩
  obtain ⟨f'', hf'', hlp_f⟩ := (TauCeti.isInH1Interval_iff.1 hf.2).2
  obtain ⟨g'', hg'', hlp_g⟩ := (TauCeti.isInH1Interval_iff.1 hg.2).2
  refine ⟨f'' + g'', (hf''.add hg'').congr_ae
    (ae_restrict_of_forall_mem isOpen_Ioo.measurableSet fun x hx ↦
      (heq (Ioo_subset_Icc_self hx)).symm), hlp_f.add hlp_g⟩

theorem isInH2Interval_of_contDiff (hf : ContDiff ℝ 2 f) : IsInH2Interval a b f :=
  ⟨TauCeti.isInH1Interval_of_contDiff (hf.of_le one_le_two),
    TauCeti.isInH1Interval_of_contDiff
      (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f from hf)).2.2⟩

private lemma isInH1Interval_of_eqOn {a b : ℝ} {f g : ℝ → ℂ}
    (hg : TauCeti.IsInH1Interval a b g) (hfg : EqOn f g (Icc a b)) :
    TauCeti.IsInH1Interval a b f := by
  rw [TauCeti.isInH1Interval_iff] at hg ⊢
  obtain ⟨hg_cont, g', hg_weak, hg_lp⟩ := hg
  refine ⟨hg_cont.congr hfg, g', hg_weak.congr_ae ?_, hg_lp⟩
  exact (ae_restrict_iff' measurableSet_Ioo).2
    (Eventually.of_forall fun t ht ↦ (hfg (Ioo_subset_Icc_self ht)).symm)

/-- Congruence of `IsInH2Interval a b` under agreement on `[a, b]` for both the function and its
classical derivative. -/
theorem IsInH2Interval.of_eqOn {a b : ℝ} {f g : ℝ → ℂ} (hg : IsInH2Interval a b g)
    (hfg : EqOn f g (Icc a b)) (hdfg : EqOn (deriv f) (deriv g) (Icc a b)) :
    IsInH2Interval a b f :=
  ⟨isInH1Interval_of_eqOn hg.1 hfg, isInH1Interval_of_eqOn hg.2 hdfg⟩

/-- Every `f ∈ H²(a, b; ℂ)` (`a < b`) is represented on `[a, b]` by an element
`U ∈ Sobolev.W22Complex volume ⟨Ioo a b, isOpen_Ioo⟩` whose `lowerOrder`,
`derivIntervalRepresentative`, and `secondDeriv` match `f`, `deriv f`, and `deriv (deriv f)`. -/
theorem exists_w22Complex_of_isInH2Interval {a b : ℝ} (hab : a < b) {f : ℝ → ℂ}
    (hf : IsInH2Interval a b f) :
    ∃ U : Sobolev.W22Complex volume ⟨Ioo a b, isOpen_Ioo⟩,
      (∀ t : Icc a b,
        f t = TauCeti.W12Complex.intervalRepresentative hab
          (Sobolev.W22Complex.lowerOrder U) t) ∧
      (deriv f =ᵐ[volume.restrict (Ioo a b)]
        fun t ↦ Sobolev.W22Complex.derivIntervalRepresentative hab U
          (projIcc a b hab.le t)) ∧
      (deriv (deriv f) =ᵐ[volume.restrict (Ioo a b)]
        Sobolev.W22Complex.secondDeriv U) := by
  obtain ⟨u, _, h_grad_u, h_rep_u⟩ :=
    TauCeti.W12Complex.exists_of_isInH1Interval hab hf.isInH1Interval
  obtain ⟨v, h_val_v, h_grad_v, _⟩ :=
    TauCeti.W12Complex.exists_of_isInH1Interval hab hf.isInH1Interval_deriv
  have hweak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (TauCeti.W12Complex.grad u) (TauCeti.W12Complex.grad v) 1 :=
    (TauCeti.W12Complex.hasWeakLineDerivOn v).congr_ae (h_val_v.trans h_grad_u.symm)
  obtain ⟨U, hU_lo, hU_sd⟩ :=
    Sobolev.W22Complex.exists_of_grad_hasWeakLineDerivOn u (TauCeti.W12Complex.grad v) hweak
  refine ⟨U, ?_, ?_, ?_⟩
  · intro t; rw [hU_lo]; exact (h_rep_u t).symm
  · have h_grad_rep := Sobolev.W22Complex.grad_lowerOrder_ae_eq_derivIntervalRepresentative hab U
    rw [hU_lo] at h_grad_rep
    exact h_grad_u.symm.trans h_grad_rep
  · rw [hU_sd]; exact h_grad_v.symm

/-- Equivalence between `IsInH2Interval a b f` (`a < b`) and `ContinuousOn (deriv f) [a, b]`
together with representation on `[a, b]` by an element of
`Sobolev.W22Complex volume ⟨Ioo a b, isOpen_Ioo⟩`. -/
theorem isInH2Interval_iff_exists_w22Complex {a b : ℝ} (hab : a < b) {f : ℝ → ℂ} :
    IsInH2Interval a b f ↔ ContinuousOn (deriv f) (Icc a b) ∧
      ∃ U : Sobolev.W22Complex volume ⟨Ioo a b, isOpen_Ioo⟩,
        ∀ t : Icc a b,
          f t = TauCeti.W12Complex.intervalRepresentative hab
            (Sobolev.W22Complex.lowerOrder U) t := by
  refine ⟨fun hf ↦ ?_, fun ⟨hd_cont, U, hU⟩ ↦ ?_⟩
  · obtain ⟨U, hU, _⟩ := exists_w22Complex_of_isInH2Interval hab hf
    exact ⟨hf.continuousOn_deriv, U, hU⟩
  · let g : ℝ → ℂ := fun t ↦
      TauCeti.W12Complex.intervalRepresentative hab
        (Sobolev.W22Complex.lowerOrder U) (projIcc a b hab.le t)
    have hg_h1 : TauCeti.IsInH1Interval a b g :=
      TauCeti.W12Complex.isInH1Interval_intervalRepresentative hab
        (Sobolev.W22Complex.lowerOrder U)
    have hfg : EqOn f g (Icc a b) := fun t ht ↦ by
      dsimp only [g]
      rw [projIcc_of_mem hab.le ht]
      exact hU ⟨t, ht⟩
    have hf_h1 : TauCeti.IsInH1Interval a b f := isInH1Interval_of_eqOn hg_h1 hfg
    let h : ℝ → ℂ := fun t ↦
      Sobolev.W22Complex.derivIntervalRepresentative hab U (projIcc a b hab.le t)
    have hh_h1 : TauCeti.IsInH1Interval a b h :=
      TauCeti.W12Complex.isInH1Interval_intervalRepresentative hab
        (Sobolev.W22Complex.derivW12L a b U)
    have hdf_Ioo : EqOn (deriv f) h (Ioo a b) := fun t ht ↦ by
      have hdg : HasDerivAt g (h t) t := by
        simpa only [g, h, projIcc_of_mem hab.le (Ioo_subset_Icc_self ht)] using
          Sobolev.W22Complex.hasDerivAt_intervalRepresentative hab U ht
      have hfg_nhds : f =ᶠ[𝓝 t] g := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        exact hfg (Ioo_subset_Icc_self hs)
      exact (hdg.congr_of_eventuallyEq hfg_nhds).deriv
    have hdf_Icc : EqOn (deriv f) h (Icc a b) :=
      hdf_Ioo.of_subset_closure hd_cont hh_h1.continuousOn
        Ioo_subset_Icc_self (closure_Ioo hab.ne).ge
    exact ⟨hf_h1, isInH1Interval_of_eqOn hh_h1 hdf_Icc⟩

/-- Every `U ∈ Sobolev.W22Complex volume ⟨Ioo a b, isOpen_Ioo⟩` (`a < b`) is realized on `[a, b]`
by a function in `IsInH2Interval a b` whose classical first and second derivatives match
`derivIntervalRepresentative hab U` and `secondDeriv U`. -/
theorem exists_isInH2Interval_of_w22Complex {a b : ℝ} (hab : a < b)
    (U : Sobolev.W22Complex volume ⟨Ioo a b, isOpen_Ioo⟩) :
    ∃ f : ℝ → ℂ, IsInH2Interval a b f ∧
      (∀ t : Icc a b,
        f t = TauCeti.W12Complex.intervalRepresentative hab
          (Sobolev.W22Complex.lowerOrder U) t) ∧
      (∀ t : Icc a b,
        deriv f t = Sobolev.W22Complex.derivIntervalRepresentative hab U t) ∧
      (deriv (deriv f) =ᵐ[volume.restrict (Ioo a b)]
        Sobolev.W22Complex.secondDeriv U) := by
  let g₀ : ℝ → ℂ := fun t ↦
    TauCeti.W12Complex.intervalRepresentative hab
      (Sobolev.W22Complex.lowerOrder U) (projIcc a b hab.le t)
  let h : ℝ → ℂ := fun t ↦
    Sobolev.W22Complex.derivIntervalRepresentative hab U (projIcc a b hab.le t)
  let f : ℝ → ℂ := fun t ↦ g₀ a + ∫ s in a..t, h s
  have hh_cont : Continuous h :=
    (Sobolev.W22Complex.derivIntervalRepresentative hab U).continuous.comp continuous_projIcc
  have hdf : ∀ t : ℝ, HasDerivAt f (h t) t := fun t ↦
    (intervalIntegral.integral_hasDerivAt_right (hh_cont.intervalIntegrable a t)
      (hh_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hh_cont.continuousAt).const_add (g₀ a)
  have hdf_eq : deriv f = h := funext fun t ↦ (hdf t).deriv
  have hg₀_h1 : TauCeti.IsInH1Interval a b g₀ :=
    TauCeti.W12Complex.isInH1Interval_intervalRepresentative hab
      (Sobolev.W22Complex.lowerOrder U)
  have hh_h1 : TauCeti.IsInH1Interval a b h :=
    TauCeti.W12Complex.isInH1Interval_intervalRepresentative hab
      (Sobolev.W22Complex.derivW12L a b U)
  have hfg₀_eq : ∀ t ∈ Icc a b, f t = g₀ t := fun t ht ↦ by
    have hae : deriv g₀ =ᵐ[volume.restrict (Ioo a b)] h :=
      (TauCeti.W12Complex.grad_ae_eq_deriv_intervalRepresentative hab
        (Sobolev.W22Complex.lowerOrder U)).symm.trans
        (Sobolev.W22Complex.grad_lowerOrder_ae_eq_derivIntervalRepresentative hab U)
    have hint : ∫ s in a..t, h s = ∫ s in a..t, deriv g₀ s := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le ht.1]
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hae, volume.ae_ne b] with s hs hsb hI
      exact (hs ⟨hI.1, lt_of_le_of_ne (hI.2.trans ht.2) hsb⟩).symm
    dsimp only [f]
    rw [hint, hg₀_h1.integral_deriv_eq_sub (left_mem_Icc.2 hab.le) ht, add_sub_cancel]
  have hf_h2 : IsInH2Interval a b f :=
    ⟨isInH1Interval_of_eqOn hg₀_h1 hfg₀_eq, hdf_eq ▸ hh_h1⟩
  refine ⟨f, hf_h2, fun t ↦ ?_, fun t ↦ ?_, ?_⟩
  · rw [hfg₀_eq t.val t.property]
    simp only [g₀, projIcc_of_mem hab.le t.property]
  · rw [hdf_eq]
    simp only [h, projIcc_of_mem hab.le t.property]
  · rw [hdf_eq, ← Sobolev.W22Complex.grad_derivW12L a b U]
    exact (TauCeti.W12Complex.grad_ae_eq_deriv_intervalRepresentative hab
      (Sobolev.W22Complex.derivW12L a b U)).symm

end H2Interval

/-! ### Stepanov / Muckenhoupt weighted Hardy inequality -/

section StepanovHardy

private lemma intervalIntegral_eq_setIntegral_Ioo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {a b : ℝ} (hab : a ≤ b) :
    ∫ x in a..b, f x = ∫ x in Ioo a b, f x := by
  rw [intervalIntegral.integral_of_le hab, ← setIntegral_congr_set Ioo_ae_eq_Ioc]

private lemma integrableOn_Ioc_of_Ioo {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntegrableOn f (Ioo a b) volume) : IntegrableOn f (Ioc a b) volume :=
  (integrableOn_Ioc_iff_integrableOn_Ioo).2 hf

private lemma intervalIntegrable_of_integrableOn_Ioo {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hf : IntegrableOn f (Ioo a b) volume) :
    IntervalIntegrable f volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hf

private lemma integrableOn_Ioo_indicator_of_subset {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {a b c d : ℝ} (hsub : Ioo c d ⊆ Ioo a b)
    (hg : IntegrableOn g (Ioo c d) volume) :
    IntegrableOn ((Ioo c d).indicator g) (Ioo a b) volume := by
  rwa [IntegrableOn, integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
    Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.2 hsub]

private lemma setIntegral_Ioo_mono_set {f : ℝ → ℝ} {a b c d : ℝ}
    (hf : IntegrableOn f (Ioo a b) volume) (hnonneg : ∀ x ∈ Ioo a b, 0 ≤ f x)
    (hac : a ≤ c) (hdb : d ≤ b) :
    ∫ x in Ioo c d, f x ≤ ∫ x in Ioo a b, f x :=
  setIntegral_mono_set hf ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hnonneg))
    (Eventually.of_forall fun _ hx ↦ Ioo_subset_Ioo hac hdb hx)

private lemma setIntegral_Ioo_pos {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_int : IntegrableOn f (Ioo a b) volume) (hf_pos : ∀ x ∈ Ioo a b, 0 < f x) :
    0 < ∫ x in Ioo a b, f x := by
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun x hx ↦ (hf_pos x hx).le))
    hf_int]
  exact lt_of_lt_of_le (by simp [hab]) (measure_mono (fun x hx ↦
    ⟨Function.mem_support.2 (hf_pos x hx).ne', hx⟩ : Ioo a b ⊆ Function.support f ∩ Ioo a b))

/-- Necessity in Stepanov's weighted Hardy inequality:
if the weighted Hardy inequality holds for all measurable test functions for which the right-hand
side is integrable, then for every `a ∈ Ioo 0 L`, `ρ₁` is integrable on `Ioo a L`, `(ρ₂ ·)⁻¹` is
integrable on `Ioo 0 a`, and `(∫ t in a..L, ρ₁ t) * (∫ s in (0:ℝ)..a, (ρ₂ s)⁻¹) ≤ C`. -/
theorem stepanov_hardy_necessary {L C : ℝ} {ρ₁ ρ₂ : ℝ → ℝ}
    (hL : 0 < L)
    (hρ₂_meas : AEStronglyMeasurable ρ₂ (volume.restrict (Ioo 0 L)))
    (hρ₁_pos : ∀ x ∈ Ioo 0 L, 0 < ρ₁ x)
    (hρ₂_pos : ∀ x ∈ Ioo 0 L, 0 < ρ₂ x)
    (h_ineq : ∀ f : ℝ → ℂ,
      AEStronglyMeasurable f (volume.restrict (Ioo 0 L)) →
      (∀ x ∈ Ioo 0 L, IntervalIntegrable f volume 0 x) →
      IntegrableOn (fun x ↦ ρ₂ x * ‖f x‖ ^ 2) (Ioo 0 L) volume →
      IntegrableOn (fun x ↦ ρ₁ x * ‖∫ s in (0 : ℝ)..x, f s‖ ^ 2) (Ioo 0 L) volume ∧
        ∫ x in (0 : ℝ)..L, ρ₁ x * ‖∫ s in (0 : ℝ)..x, f s‖ ^ 2 ≤
          C * ∫ x in (0 : ℝ)..L, ρ₂ x * ‖f x‖ ^ 2)
    {a : ℝ} (ha : a ∈ Ioo 0 L) :
    IntegrableOn ρ₁ (Ioo a L) volume ∧
      IntegrableOn (fun s ↦ (ρ₂ s)⁻¹) (Ioo 0 a) volume ∧
      (∫ t in a..L, ρ₁ t) * (∫ s in (0 : ℝ)..a, (ρ₂ s)⁻¹) ≤ C := by
  let ρ₂' : ℝ → ℝ := hρ₂_meas.mk ρ₂
  have hρ₂'_meas : Measurable ρ₂' := hρ₂_meas.stronglyMeasurable_mk.measurable
  have hρ₂'_ae : ρ₂ =ᵐ[volume.restrict (Ioo 0 L)] ρ₂' := hρ₂_meas.ae_eq_mk
  let S : ℕ → Set ℝ := fun n ↦ Ioo 0 a ∩ {s | 0 < ρ₂' s ∧ (ρ₂' s)⁻¹ ≤ (n : ℝ) + 1}
  have hS_meas : ∀ n : ℕ, MeasurableSet (S n) := fun n ↦
    measurableSet_Ioo.inter ((measurableSet_lt measurable_const hρ₂'_meas).inter
      (measurableSet_le hρ₂'_meas.inv measurable_const))
  have hS_sub_0a : ∀ n : ℕ, S n ⊆ Ioo 0 a := fun _ ↦ inter_subset_left
  have hS_sub_0L : ∀ n : ℕ, S n ⊆ Ioo 0 L := fun n ↦
    (hS_sub_0a n).trans (Ioo_subset_Ioo_right ha.2.le)
  let g : ℕ → ℝ → ℝ := fun n ↦ (S n).indicator fun s ↦ (ρ₂' s)⁻¹
  have hg_meas : ∀ n : ℕ, Measurable (g n) := fun n ↦ hρ₂'_meas.inv.indicator (hS_meas n)
  have hg_nonneg : ∀ n : ℕ, ∀ s : ℝ, 0 ≤ g n s := fun n s ↦ by
    dsimp only [g]
    by_cases hs : s ∈ S n
    · rw [Set.indicator_of_mem hs]; exact inv_nonneg.2 hs.2.1.le
    · rw [Set.indicator_of_notMem hs]
  have hg_le : ∀ n : ℕ, ∀ s : ℝ, g n s ≤ (n : ℝ) + 1 := fun n s ↦ by
    dsimp only [g]
    by_cases hs : s ∈ S n
    · rw [Set.indicator_of_mem hs]; exact hs.2.2
    · rw [Set.indicator_of_notMem hs]; positivity
  have hg_mono : ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ s : ℝ, g m s ≤ g n s := fun m n hmn s ↦ by
    dsimp only [g]
    by_cases hsm : s ∈ S m
    · have hsn : s ∈ S n := ⟨hsm.1, hsm.2.1, by linarith [hsm.2.2, Nat.cast_le (α := ℝ).2 hmn]⟩
      rw [Set.indicator_of_mem hsm, Set.indicator_of_mem hsn]
    · rw [Set.indicator_of_notMem hsm]; exact hg_nonneg n s
  have hg_int_0L : ∀ n : ℕ, IntegrableOn (g n) (Ioo 0 L) volume := fun n ↦
    IntegrableOn.of_bound (by simp) (hg_meas n).aestronglyMeasurable ((n : ℝ) + 1)
      (Eventually.of_forall fun s ↦ by rw [Real.norm_of_nonneg (hg_nonneg n s)]; exact hg_le n s)
  have hg_int_0a : ∀ n : ℕ, IntegrableOn (g n) (Ioo 0 a) volume := fun n ↦
    (hg_int_0L n).mono_set (Ioo_subset_Ioo_right ha.2.le)
  let M : ℕ → ℝ := fun n ↦ ∫ s in Ioo 0 a, g n s
  have hM_nonneg : ∀ n : ℕ, 0 ≤ M n := fun n ↦
    setIntegral_nonneg measurableSet_Ioo fun s _ ↦ hg_nonneg n s
  let f : ℕ → ℝ → ℂ := fun n ↦ (S n).indicator fun s ↦ (((ρ₂' s)⁻¹ : ℝ) : ℂ)
  have hf_meas : ∀ n : ℕ, AEStronglyMeasurable (f n) (volume.restrict (Ioo 0 L)) := fun n ↦
    ((Complex.continuous_ofReal.measurable.comp hρ₂'_meas.inv).indicator
      (hS_meas n)).aestronglyMeasurable
  have hf_bound : ∀ n : ℕ, ∀ s : ℝ, ‖f n s‖ ≤ (n : ℝ) + 1 := fun n s ↦ by
    dsimp only [f]
    by_cases hs : s ∈ S n
    · rw [Set.indicator_of_mem hs, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hs.2.1.le)]
      exact hs.2.2
    · rw [Set.indicator_of_notMem hs, norm_zero]; positivity
  have hf_iv : ∀ n : ℕ, ∀ x ∈ Ioo 0 L, IntervalIntegrable (f n) volume 0 x := fun n x hx ↦
    intervalIntegrable_of_integrableOn_Ioo hx.1.le
      (IntegrableOn.of_bound (by simp) ((Complex.continuous_ofReal.measurable.comp
        hρ₂'_meas.inv).indicator (hS_meas n)).aestronglyMeasurable ((n : ℝ) + 1)
        (Eventually.of_forall (hf_bound n)))
  have h_rhs_ae : ∀ n : ℕ,
      (fun x ↦ ρ₂ x * ‖f n x‖ ^ 2) =ᵐ[volume.restrict (Ioo 0 L)] g n := fun n ↦ by
    filter_upwards [hρ₂'_ae] with x hx
    by_cases hxs : x ∈ S n
    · simp only [f, g, Set.indicator_of_mem hxs, Complex.norm_real, Real.norm_eq_abs, sq_abs, hx]
      field_simp [hxs.2.1.ne']
    · simp [f, g, hxs]
  have h_rhs_int : ∀ n : ℕ,
      IntegrableOn (fun x ↦ ρ₂ x * ‖f n x‖ ^ 2) (Ioo 0 L) volume := fun n ↦
    (hg_int_0L n).congr_fun_ae (h_rhs_ae n).symm
  have h_rhs_eq : ∀ n : ℕ, ∫ x in (0 : ℝ)..L, ρ₂ x * ‖f n x‖ ^ 2 = M n := fun n ↦ by
    rw [intervalIntegral_eq_setIntegral_Ioo hL.le, integral_congr_ae (h_rhs_ae n)]
    dsimp only [g, M]
    rw [setIntegral_indicator (hS_meas n), inter_eq_right.2 (hS_sub_0L n),
      setIntegral_indicator (hS_meas n), inter_eq_right.2 (hS_sub_0a n)]
  have hTf_aL : ∀ n : ℕ, ∀ x ∈ Ioo a L, ∫ s in (0 : ℝ)..x, f n s = (M n : ℂ) := fun n x hx ↦ by
    have hax : a ≤ x := hx.1.le
    rw [intervalIntegral_eq_setIntegral_Ioo (ha.1.le.trans hax)]
    have h_sub_0x : S n ⊆ Ioo 0 x := (hS_sub_0a n).trans (Ioo_subset_Ioo_right hax)
    have h_int_Sn : IntegrableOn (fun s ↦ (ρ₂' s)⁻¹) (S n) volume :=
      ((hg_int_0a n).mono_set (hS_sub_0a n)).congr_fun
        (fun s hs ↦ Set.indicator_of_mem hs _) (hS_meas n)
    dsimp only [f, M, g]
    rw [setIntegral_indicator (hS_meas n), inter_eq_right.2 h_sub_0x,
      setIntegral_indicator (hS_meas n), inter_eq_right.2 (hS_sub_0a n)]
    simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm h_int_Sn
  have hρ₂'_ae_0a : ρ₂ =ᵐ[volume.restrict (Ioo 0 a)] ρ₂' :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ha.2.le) hρ₂'_ae
  have hex_S : ∀ᵐ s ∂volume.restrict (Ioo 0 a), ∃ n : ℕ, s ∈ S n := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hρ₂'_ae_0a] with s hs heq
    have hs_pos : 0 < ρ₂' s := heq ▸ hρ₂_pos s ⟨hs.1, hs.2.trans ha.2⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (ρ₂' s)⁻¹
    exact ⟨n, hs, hs_pos, by linarith⟩
  have hn₀ : ∃ n₀ : ℕ, 0 < M n₀ := by
    by_contra! h_le0
    have h_zero : ∀ n : ℕ, M n = 0 := fun n ↦ le_antisymm (h_le0 n) (hM_nonneg n)
    have h_ae_notMem : ∀ n : ℕ, ∀ᵐ s ∂volume.restrict (Ioo 0 a), s ∉ S n := fun n ↦ by
      have h_lint0 : ∫⁻ s in Ioo 0 a, ENNReal.ofReal (g n s) = 0 := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hg_int_0a n)
          (Eventually.of_forall (hg_nonneg n)), show ∫ s in Ioo 0 a, g n s = M n from rfl,
          h_zero n, ENNReal.ofReal_zero]
      have hae0 := (lintegral_eq_zero_iff'
        (ENNReal.measurable_ofReal.comp (hg_meas n)).aemeasurable).1 h_lint0
      filter_upwards [hae0] with s hs hsm
      have hpos : 0 < g n s := by
        dsimp only [g]; rw [Set.indicator_of_mem hsm]; exact inv_pos.2 hsm.2.1
      exact (ENNReal.ofReal_pos.2 hpos).ne' hs
    have h_ae_false : ∀ᵐ _ ∂volume.restrict (Ioo 0 a), False := by
      filter_upwards [hex_S, ae_all_iff.2 h_ae_notMem] with s ⟨n, hn⟩ hnot
      exact hnot n hn
    have hne_bot : (ae (volume.restrict (Ioo 0 a))).NeBot :=
      ae_neBot.2 fun h0 ↦ by
        have h1 : (volume.restrict (Ioo 0 a)) univ = 0 := by rw [h0]; rfl
        rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo,
          ENNReal.ofReal_eq_zero, sub_zero] at h1
        exact ha.1.not_ge h1
    obtain ⟨_, hfalse⟩ := h_ae_false.exists
    exact hfalse
  obtain ⟨n₀, hn₀_pos⟩ := hn₀
  have h_app_n₀ := h_ineq (f n₀) (hf_meas n₀) (hf_iv n₀) (h_rhs_int n₀)
  have hρ₁_int_aL : IntegrableOn ρ₁ (Ioo a L) volume := by
    have h1 : IntegrableOn (fun x ↦ ρ₁ x * ‖∫ s in (0 : ℝ)..x, f n₀ s‖ ^ 2) (Ioo a L) volume :=
      h_app_n₀.1.mono_set (Ioo_subset_Ioo_left ha.1.le)
    have h2 : IntegrableOn (fun x ↦ (M n₀ ^ 2)⁻¹ * (ρ₁ x * ‖∫ s in (0 : ℝ)..x, f n₀ s‖ ^ 2))
        (Ioo a L) volume := h1.const_mul (M n₀ ^ 2)⁻¹
    refine h2.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [hTf_aL n₀ x hx, Complex.norm_real, Real.norm_of_nonneg hn₀_pos.le]
    field_simp [hn₀_pos.ne']
  let I₁ : ℝ := ∫ t in a..L, ρ₁ t
  have hI₁_pos : 0 < I₁ := by
    dsimp only [I₁]; rw [intervalIntegral_eq_setIntegral_Ioo ha.2.le]
    exact setIntegral_Ioo_pos ha.2 hρ₁_int_aL fun t ht ↦ hρ₁_pos t ⟨ha.1.trans ht.1, ht.2⟩
  have h_quad : ∀ k : ℕ, I₁ * M k ^ 2 ≤ C * M k := fun k ↦ by
    have hk := h_ineq (f k) (hf_meas k) (hf_iv k) (h_rhs_int k)
    have h_lhs_ge : I₁ * M k ^ 2 ≤
        ∫ x in (0 : ℝ)..L, ρ₁ x * ‖∫ s in (0 : ℝ)..x, f k s‖ ^ 2 := by
      rw [intervalIntegral_eq_setIntegral_Ioo hL.le]
      have hcongr : ∫ x in Ioo a L, ρ₁ x * ‖∫ s in (0 : ℝ)..x, f k s‖ ^ 2 = I₁ * M k ^ 2 := by
        dsimp only [I₁]
        rw [intervalIntegral_eq_setIntegral_Ioo ha.2.le, ← MeasureTheory.integral_mul_const]
        refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
        rw [hTf_aL k x hx, Complex.norm_real, Real.norm_of_nonneg (hM_nonneg k)]
      rw [← hcongr]
      exact setIntegral_Ioo_mono_set hk.1
        (fun x hx ↦ mul_nonneg (hρ₁_pos x hx).le (sq_nonneg _)) ha.1.le le_rfl
    have hk2 := hk.2
    rw [h_rhs_eq k] at hk2
    linarith
  have hC_nonneg : 0 ≤ C := by
    have h1 : 0 < I₁ * M n₀ ^ 2 := mul_pos hI₁_pos (sq_pos_of_pos hn₀_pos)
    have h2 : 0 < C * M n₀ := lt_of_lt_of_le h1 (h_quad n₀)
    exact (pos_of_mul_pos_left h2 (hM_nonneg n₀)).le
  have hM_le : ∀ k : ℕ, M k ≤ C / I₁ := fun k ↦ by
    rcases (hM_nonneg k).eq_or_lt with hk0 | hk_pos
    · rw [← hk0]; exact div_nonneg hC_nonneg hI₁_pos.le
    · rw [le_div_iff₀ hI₁_pos, mul_comm]
      have h1 : (I₁ * M k) * M k ≤ C * M k := by
        have hq := h_quad k
        nlinarith [show (I₁ * M k) * M k = I₁ * M k ^ 2 by ring]
      exact (mul_le_mul_iff_of_pos_right hk_pos).1 h1
  have h_lint_le :
      ∫⁻ s in Ioo 0 a, ENNReal.ofReal (ρ₂ s)⁻¹ ≤ ENNReal.ofReal (C / I₁) := by
    let G : ℕ → ℝ → ℝ≥0∞ := fun n s ↦ ENNReal.ofReal (g n s)
    have hG_meas : ∀ n : ℕ, AEMeasurable (G n) (volume.restrict (Ioo 0 a)) := fun n ↦
      (ENNReal.measurable_ofReal.comp (hg_meas n)).aemeasurable
    have hG_mono : ∀ᵐ s ∂volume.restrict (Ioo 0 a), Monotone fun n ↦ G n s :=
      Eventually.of_forall fun s _ _ hmn ↦ ENNReal.ofReal_le_ofReal (hg_mono hmn s)
    have hG_sup : (fun s ↦ ⨆ n : ℕ, G n s) =ᵐ[volume.restrict (Ioo 0 a)]
        fun s ↦ ENNReal.ofReal (ρ₂ s)⁻¹ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hρ₂'_ae_0a] with s hs heq
      have hs_pos : 0 < ρ₂' s := heq ▸ hρ₂_pos s ⟨hs.1, hs.2.trans ha.2⟩
      obtain ⟨n, hn⟩ := exists_nat_ge (ρ₂' s)⁻¹
      have hsn : s ∈ S n := ⟨hs, hs_pos, by linarith⟩
      refine le_antisymm (iSup_le fun m ↦ ?_) ?_
      · rw [heq]; exact ENNReal.ofReal_le_ofReal (by
          dsimp only [g]
          by_cases hsm : s ∈ S m
          · rw [Set.indicator_of_mem hsm]
          · rw [Set.indicator_of_notMem hsm]; exact inv_nonneg.2 hs_pos.le)
      · exact le_iSup_of_le n (by simp [G, g, Set.indicator_of_mem hsn, heq])
    rw [← lintegral_congr_ae hG_sup, lintegral_iSup' hG_meas hG_mono]
    refine iSup_le fun n ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hg_int_0a n) (Eventually.of_forall (hg_nonneg n))]
    exact ENNReal.ofReal_le_ofReal (hM_le n)
  have hρ₂_int_0a : IntegrableOn (fun s ↦ (ρ₂ s)⁻¹) (Ioo 0 a) volume := by
    refine ⟨(hρ₂_meas.mono_measure (Measure.restrict_mono_set volume
      (Ioo_subset_Ioo_right ha.2.le))).aemeasurable.inv.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun s hs ↦ inv_nonneg.2 (hρ₂_pos s ⟨hs.1, hs.2.trans ha.2⟩).le))]
    exact lt_of_le_of_lt h_lint_le ENNReal.ofReal_lt_top
  refine ⟨hρ₁_int_aL, hρ₂_int_0a, ?_⟩
  have hI₂_le : ∫ s in (0 : ℝ)..a, (ρ₂ s)⁻¹ ≤ C / I₁ := by
    rw [intervalIntegral_eq_setIntegral_Ioo ha.1.le]
    have h_ofReal : ENNReal.ofReal (∫ s in Ioo 0 a, (ρ₂ s)⁻¹) ≤ ENNReal.ofReal (C / I₁) := by
      rw [ofReal_integral_eq_lintegral_ofReal hρ₂_int_0a ((ae_restrict_iff' measurableSet_Ioo).2
        (Eventually.of_forall fun s hs ↦ inv_nonneg.2 (hρ₂_pos s ⟨hs.1, hs.2.trans ha.2⟩).le))]
      exact h_lint_le
    exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg hC_nonneg hI₁_pos.le)).1 h_ofReal
  rw [mul_comm]
  exact (le_div_iff₀ hI₁_pos).1 hI₂_le

private lemma subLeft_preimage_Ioo (L u v : ℝ) :
    (Homeomorph.subLeft L) ⁻¹' Ioo u v = Ioo (L - v) (L - u) := by
  ext x; simp only [mem_preimage, mem_Ioo, Homeomorph.subLeft_apply]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- Weighted `L²` Cauchy-Schwarz inequality on `(0, x)` in `ℝ≥0∞`. -/
private lemma lintegral_ofReal_norm_le_cs {x : ℝ} {w : ℝ → ℝ} {f : ℝ → ℂ}
    (hw_meas : AEMeasurable w (volume.restrict (Ioo 0 x)))
    (hw_pos : ∀ s ∈ Ioo 0 x, 0 < w s)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo 0 x))) :
    ∫⁻ s in Ioo 0 x, ENNReal.ofReal ‖f s‖ ≤
      (∫⁻ s in Ioo 0 x, ENNReal.ofReal (w s * ‖f s‖ ^ 2)) ^ (1 / 2 : ℝ) *
        (∫⁻ s in Ioo 0 x, ENNReal.ofReal (w s)⁻¹) ^ (1 / 2 : ℝ) := by
  let μx : Measure ℝ := volume.restrict (Ioo 0 x)
  let A : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (Real.sqrt (w s) * ‖f s‖)
  let B : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal ((Real.sqrt (w s))⁻¹)
  have hA_meas : AEMeasurable A μx := ENNReal.measurable_ofReal.comp_aemeasurable
    ((Real.continuous_sqrt.measurable.comp_aemeasurable hw_meas).mul hf_meas.norm.aemeasurable)
  have hB_meas : AEMeasurable B μx := ENNReal.measurable_ofReal.comp_aemeasurable
    (Real.continuous_sqrt.measurable.comp_aemeasurable hw_meas).inv
  have hAB : (fun s ↦ ENNReal.ofReal ‖f s‖) =ᵐ[μx] A * B := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun s hs ↦ ?_
    dsimp only [A, B, Pi.mul_apply]; rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp [(Real.sqrt_pos.2 (hw_pos s hs)).ne']
  have hA2 : (fun s ↦ A s ^ (2 : ℝ)) =ᵐ[μx] fun s ↦ ENNReal.ofReal (w s * ‖f s‖ ^ 2) := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun s hs ↦ ?_
    dsimp only [A]; rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity), mul_pow,
      Real.sq_sqrt (hw_pos s hs).le]
  have hB2 : (fun s ↦ B s ^ (2 : ℝ)) =ᵐ[μx] fun s ↦ ENNReal.ofReal (w s)⁻¹ := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun s hs ↦ ?_
    dsimp only [B]; rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity), inv_pow,
      Real.sq_sqrt (hw_pos s hs).le]
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μx Real.HolderConjugate.two_two hA_meas hB_meas
  rwa [← lintegral_congr_ae hAB, lintegral_congr_ae hA2, lintegral_congr_ae hB2] at hcs

/-! ### Bridges to `PaperLib.MeasureTheory.Integral.TwoWeightHardy.FiniteInterval` -/

private lemma sq_le_of_le_rpow_half_stepanov {B M : ℝ≥0∞} (hle : B ≤ M ^ (1 / (2 : ℝ))) :
    B ^ 2 ≤ M := by
  have hsq := ENNReal.rpow_le_rpow hle zero_le_two
  rwa [ENNReal.rpow_two, ← ENNReal.rpow_mul, show (1 / (2 : ℝ)) * 2 = 1 by norm_num,
    ENNReal.rpow_one] at hsq

/-- Bridge between `MeasureTheory.conjHardyBradleyConstIoo` (from `TwoWeightHardy.FiniteInterval`)
and the finite-interval Stepanov–Bradley condition
`∀ a ∈ Ioo 0 L, (∫ t in a..L, ρ₁ t) * (∫ s in (0:ℝ)..a, (ρ₂ s)⁻¹) ≤ K`. -/
theorem conjHardyBradleyConstIoo_two_sq_le_of_stepanov {L K : ℝ} {ρ₁ ρ₂ : ℝ → ℝ}
    (hρ₁_pos : ∀ x ∈ Ioo 0 L, 0 < ρ₁ x)
    (hρ₂_pos : ∀ x ∈ Ioo 0 L, 0 < ρ₂ x)
    (hρ₁_int : ∀ a ∈ Ioo 0 L, IntegrableOn ρ₁ (Ioo a L) volume)
    (hρ₂_int : ∀ a ∈ Ioo 0 L, IntegrableOn (fun s ↦ (ρ₂ s)⁻¹) (Ioo 0 a) volume)
    (hK : ∀ a ∈ Ioo 0 L,
      (∫ t in a..L, ρ₁ t) * (∫ s in (0 : ℝ)..a, (ρ₂ s)⁻¹) ≤ K) :
    conjHardyBradleyConstIoo 2 2 L
      (fun s ↦ ENNReal.ofReal (ρ₂ s)⁻¹) (fun t ↦ ENNReal.ofReal (ρ₁ t)⁻¹) ^ 2 ≤
      ENNReal.ofReal K := by
  refine sq_le_of_le_rpow_half_stepanov ?_
  rw [conjHardyBradleyConstIoo_le_iff]
  intro a ha0 haL
  have hI1 : ∫⁻ s in Ioo 0 a, ENNReal.ofReal (ρ₂ s)⁻¹ =
      ENNReal.ofReal (∫ s in (0 : ℝ)..a, (ρ₂ s)⁻¹) := by
    rw [intervalIntegral_eq_setIntegral_Ioo ha0.le,
      ← ofReal_integral_eq_lintegral_ofReal (hρ₂_int a ⟨ha0, haL⟩)
        ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs ↦
          inv_nonneg.2 (hρ₂_pos s ⟨hs.1, hs.2.trans haL⟩).le))]
  have hI2 : ∫⁻ t in Ioo a L,
      dualPowerWeightENNReal 2 (fun u ↦ ENNReal.ofReal (ρ₁ u)⁻¹) t =
      ENNReal.ofReal (∫ t in a..L, ρ₁ t) := by
    have hae : (fun t ↦ dualPowerWeightENNReal 2 (fun u ↦ ENNReal.ofReal (ρ₁ u)⁻¹) t) =ᵐ[
        volume.restrict (Ioo a L)] fun t ↦ ENNReal.ofReal (ρ₁ t) := by
      refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ ?_)
      dsimp only
      rw [dualPowerWeightENNReal_def, show -(1 / ((2 : ℝ) - 1)) = -1 by norm_num,
        ENNReal.rpow_neg_one, ← ENNReal.ofReal_inv_of_pos
          (inv_pos.2 (hρ₁_pos t ⟨ha0.trans ht.1, ht.2⟩)), inv_inv]
    rw [lintegral_congr_ae hae, intervalIntegral_eq_setIntegral_Ioo haL.le,
      ← ofReal_integral_eq_lintegral_ofReal (hρ₁_int a ⟨ha0, haL⟩)
        ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦
          (hρ₁_pos t ⟨ha0.trans ht.1, ht.2⟩).le))]
  rw [hI1, hI2, show (1 - 1 / (2 : ℝ)) = 1 / (2 : ℝ) by norm_num,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..a, (ρ₂ s)⁻¹ := by
    rw [intervalIntegral_eq_setIntegral_Ioo ha0.le]
    exact setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      inv_nonneg.2 (hρ₂_pos s ⟨hs.1, hs.2.trans haL⟩).le
  rw [← ENNReal.ofReal_mul hnonneg, mul_comm]
  exact ENNReal.ofReal_le_ofReal (hK a ⟨ha0, haL⟩)

/-- Bridge between `MeasureTheory.hardyBradleyConstIoo` (from `TwoWeightHardy.FiniteInterval`)
and the finite-interval Stepanov–Bradley condition
`∀ a ∈ Ioo 0 L, (∫ t in a..L, ρ₁ t) * (∫ s in (0:ℝ)..a, (ρ₂ s)⁻¹) ≤ K`. -/
theorem hardyBradleyConstIoo_two_sq_le_of_stepanov {L K : ℝ} {ρ₁ ρ₂ : ℝ → ℝ}
    (hρ₁_nonneg : ∀ x ∈ Ioo 0 L, 0 ≤ ρ₁ x)
    (hρ₂_pos : ∀ x ∈ Ioo 0 L, 0 < ρ₂ x)
    (hρ₁_int : ∀ a ∈ Ioo 0 L, IntegrableOn ρ₁ (Ioo a L) volume)
    (hρ₂_int : ∀ a ∈ Ioo 0 L, IntegrableOn (fun s ↦ (ρ₂ s)⁻¹) (Ioo 0 a) volume)
    (hK : ∀ a ∈ Ioo 0 L,
      (∫ t in a..L, ρ₁ t) * (∫ s in (0 : ℝ)..a, (ρ₂ s)⁻¹) ≤ K) :
    hardyBradleyConstIoo 2 2 L
      (fun t ↦ ENNReal.ofReal (ρ₁ t)) (fun s ↦ ENNReal.ofReal (ρ₂ s)) ^ 2 ≤
      ENNReal.ofReal K := by
  refine sq_le_of_le_rpow_half_stepanov ?_
  rw [hardyBradleyConstIoo_le_iff]
  intro a ha0 haL
  have hI1 : ∫⁻ t in Ioo a L, ENNReal.ofReal (ρ₁ t) = ENNReal.ofReal (∫ t in a..L, ρ₁ t) := by
    rw [intervalIntegral_eq_setIntegral_Ioo haL.le,
      ← ofReal_integral_eq_lintegral_ofReal (hρ₁_int a ⟨ha0, haL⟩)
        ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦
          hρ₁_nonneg t ⟨ha0.trans ht.1, ht.2⟩))]
  have hI2 : ∫⁻ s in Ioo 0 a,
      dualPowerWeightENNReal 2 (fun u ↦ ENNReal.ofReal (ρ₂ u)) s =
      ENNReal.ofReal (∫ s in (0 : ℝ)..a, (ρ₂ s)⁻¹) := by
    have hae : (fun s ↦ dualPowerWeightENNReal 2 (fun u ↦ ENNReal.ofReal (ρ₂ u)) s) =ᵐ[
        volume.restrict (Ioo 0 a)] fun s ↦ ENNReal.ofReal (ρ₂ s)⁻¹ := by
      refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs ↦ ?_)
      dsimp only
      rw [dualPowerWeightENNReal_def, show -(1 / ((2 : ℝ) - 1)) = -1 by norm_num,
        ENNReal.rpow_neg_one, ← ENNReal.ofReal_inv_of_pos (hρ₂_pos s ⟨hs.1, hs.2.trans haL⟩)]
    rw [lintegral_congr_ae hae, intervalIntegral_eq_setIntegral_Ioo ha0.le,
      ← ofReal_integral_eq_lintegral_ofReal (hρ₂_int a ⟨ha0, haL⟩)
        ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs ↦
          inv_nonneg.2 (hρ₂_pos s ⟨hs.1, hs.2.trans haL⟩).le))]
  rw [hI1, hI2, show (1 - 1 / (2 : ℝ)) = 1 / (2 : ℝ) by norm_num,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have hnonneg : 0 ≤ ∫ t in a..L, ρ₁ t := by
    rw [intervalIntegral_eq_setIntegral_Ioo haL.le]
    exact setIntegral_nonneg measurableSet_Ioo fun t ht ↦
      hρ₁_nonneg t ⟨ha0.trans ht.1, ht.2⟩
  rw [← ENNReal.ofReal_mul hnonneg]
  exact ENNReal.ofReal_le_ofReal (hK a ⟨ha0, haL⟩)

/-- Bridge between `MeasureTheory.conjHardyBradleyConstIoo` (from `TwoWeightHardy.FiniteInterval`)
and the dual finite-interval Stepanov–Bradley condition
`∀ a ∈ Ioo 0 L, (∫ t in (0:ℝ)..a, ρ₁ t) * (∫ s in a..L, (ρ₂ s)⁻¹) ≤ K`. -/
theorem conjHardyBradleyConstIoo_two_sq_le_of_stepanov_dual {L K : ℝ} {ρ₁ ρ₂ : ℝ → ℝ}
    (hρ₁_nonneg : ∀ x ∈ Ioo 0 L, 0 ≤ ρ₁ x)
    (hρ₂_pos : ∀ x ∈ Ioo 0 L, 0 < ρ₂ x)
    (hρ₁_int : ∀ a ∈ Ioo 0 L, IntegrableOn ρ₁ (Ioo 0 a) volume)
    (hρ₂_int : ∀ a ∈ Ioo 0 L, IntegrableOn (fun s ↦ (ρ₂ s)⁻¹) (Ioo a L) volume)
    (hK : ∀ a ∈ Ioo 0 L,
      (∫ t in (0 : ℝ)..a, ρ₁ t) * (∫ s in a..L, (ρ₂ s)⁻¹) ≤ K) :
    conjHardyBradleyConstIoo 2 2 L
      (fun t ↦ ENNReal.ofReal (ρ₁ t)) (fun s ↦ ENNReal.ofReal (ρ₂ s)) ^ 2 ≤
      ENNReal.ofReal K := by
  refine sq_le_of_le_rpow_half_stepanov ?_
  rw [conjHardyBradleyConstIoo_le_iff]
  intro a ha0 haL
  have hI1 : ∫⁻ t in Ioo 0 a, ENNReal.ofReal (ρ₁ t) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..a, ρ₁ t) := by
    rw [intervalIntegral_eq_setIntegral_Ioo ha0.le,
      ← ofReal_integral_eq_lintegral_ofReal (hρ₁_int a ⟨ha0, haL⟩)
        ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦
          hρ₁_nonneg t ⟨ht.1, ht.2.trans haL⟩))]
  have hI2 : ∫⁻ s in Ioo a L,
      dualPowerWeightENNReal 2 (fun u ↦ ENNReal.ofReal (ρ₂ u)) s =
      ENNReal.ofReal (∫ s in a..L, (ρ₂ s)⁻¹) := by
    have hae : (fun s ↦ dualPowerWeightENNReal 2 (fun u ↦ ENNReal.ofReal (ρ₂ u)) s) =ᵐ[
        volume.restrict (Ioo a L)] fun s ↦ ENNReal.ofReal (ρ₂ s)⁻¹ := by
      refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs ↦ ?_)
      dsimp only
      rw [dualPowerWeightENNReal_def, show -(1 / ((2 : ℝ) - 1)) = -1 by norm_num,
        ENNReal.rpow_neg_one, ← ENNReal.ofReal_inv_of_pos (hρ₂_pos s ⟨ha0.trans hs.1, hs.2⟩)]
    rw [lintegral_congr_ae hae, intervalIntegral_eq_setIntegral_Ioo haL.le,
      ← ofReal_integral_eq_lintegral_ofReal (hρ₂_int a ⟨ha0, haL⟩)
        ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs ↦
          inv_nonneg.2 (hρ₂_pos s ⟨ha0.trans hs.1, hs.2⟩).le))]
  rw [hI1, hI2, show (1 - 1 / (2 : ℝ)) = 1 / (2 : ℝ) by norm_num,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..a, ρ₁ t := by
    rw [intervalIntegral_eq_setIntegral_Ioo ha0.le]
    exact setIntegral_nonneg measurableSet_Ioo fun t ht ↦
      hρ₁_nonneg t ⟨ht.1, ht.2.trans haL⟩
  rw [← ENNReal.ofReal_mul hnonneg]
  exact ENNReal.ofReal_le_ofReal (hK a ⟨ha0, haL⟩)

/-- Application of `MeasureTheory.lintegral_eConjHardyOp_sq_mul_le_Ioo` under the forward
finite-interval Stepanov–Bradley condition
`(∫ t in a..L, ρ₁ t) * (∫ s in (0:ℝ)..a, (ρ₂ s)⁻¹) ≤ K`. -/
theorem lintegral_eConjHardyOp_sq_mul_le_of_stepanov {L K : ℝ} {ρ₁ ρ₂ : ℝ → ℝ}
    (hρ₁_meas : AEStronglyMeasurable ρ₁ (volume.restrict (Ioo 0 L)))
    (hρ₂_meas : AEStronglyMeasurable ρ₂ (volume.restrict (Ioo 0 L)))
    (hρ₁_pos : ∀ x ∈ Ioo 0 L, 0 < ρ₁ x)
    (hρ₂_pos : ∀ x ∈ Ioo 0 L, 0 < ρ₂ x)
    (hρ₁_int : ∀ a ∈ Ioo 0 L, IntegrableOn ρ₁ (Ioo a L) volume)
    (hρ₂_int : ∀ a ∈ Ioo 0 L, IntegrableOn (fun s ↦ (ρ₂ s)⁻¹) (Ioo 0 a) volume)
    (hK : ∀ a ∈ Ioo 0 L,
      (∫ t in a..L, ρ₁ t) * (∫ s in (0 : ℝ)..a, (ρ₂ s)⁻¹) ≤ K)
    {g : ℝ → ℝ≥0∞} (hg : AEMeasurable g (volume.restrict (Ioo 0 L)))
    (hg_fin : ∫⁻ t in Ioo 0 L, ENNReal.ofReal (ρ₁ t)⁻¹ * g t ^ 2 < ⊤) :
    ∫⁻ t in Ioo 0 L, ENNReal.ofReal (ρ₂ t)⁻¹ * eConjHardyOpIoo L g t ^ 2 ≤
      4 * ENNReal.ofReal K *
        ∫⁻ t in Ioo 0 L, ENNReal.ofReal (ρ₁ t)⁻¹ * g t ^ 2 := by
  have hB2 := conjHardyBradleyConstIoo_two_sq_le_of_stepanov hρ₁_pos hρ₂_pos hρ₁_int hρ₂_int hK
  have hB_lt :
      conjHardyBradleyConstIoo 2 2 L
        (fun s ↦ ENNReal.ofReal (ρ₂ s)⁻¹) (fun t ↦ ENNReal.ofReal (ρ₁ t)⁻¹) < ⊤ :=
    lt_top_iff_ne_top.2 fun htop ↦ by simp [htop] at hB2
  have hh : AEMeasurable (fun s ↦ ENNReal.ofReal (ρ₂ s)⁻¹) (volume.restrict (Ioo 0 L)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hρ₂_meas.aemeasurable.inv
  have hω : AEMeasurable (fun t ↦ ENNReal.ofReal (ρ₁ t)⁻¹) (volume.restrict (Ioo 0 L)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hρ₁_meas.aemeasurable.inv
  exact (MeasureTheory.lintegral_eConjHardyOp_sq_mul_le_Ioo hh hω hg hB_lt hg_fin).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB2 zero_le) zero_le)

/-- Application of `MeasureTheory.lintegral_eHardyOp_sq_mul_le_Ioo` under the forward
finite-interval Stepanov–Bradley condition
`(∫ t in a..L, ρ₁ t) * (∫ s in (0:ℝ)..a, (ρ₂ s)⁻¹) ≤ K`. -/
theorem lintegral_eHardyOp_sq_mul_le_of_stepanov {L K : ℝ} {ρ₁ ρ₂ : ℝ → ℝ}
    (hρ₁_meas : AEStronglyMeasurable ρ₁ (volume.restrict (Ioo 0 L)))
    (hρ₂_meas : AEStronglyMeasurable ρ₂ (volume.restrict (Ioo 0 L)))
    (hρ₁_nonneg : ∀ x ∈ Ioo 0 L, 0 ≤ ρ₁ x)
    (hρ₂_pos : ∀ x ∈ Ioo 0 L, 0 < ρ₂ x)
    (hρ₁_int : ∀ a ∈ Ioo 0 L, IntegrableOn ρ₁ (Ioo a L) volume)
    (hρ₂_int : ∀ a ∈ Ioo 0 L, IntegrableOn (fun s ↦ (ρ₂ s)⁻¹) (Ioo 0 a) volume)
    (hK : ∀ a ∈ Ioo 0 L,
      (∫ t in a..L, ρ₁ t) * (∫ s in (0 : ℝ)..a, (ρ₂ s)⁻¹) ≤ K)
    {g : ℝ → ℝ≥0∞} (hg : AEMeasurable g (volume.restrict (Ioo 0 L)))
    (hg_fin : ∫⁻ t in Ioo 0 L, ENNReal.ofReal (ρ₂ t) * g t ^ 2 < ⊤) :
    ∫⁻ t in Ioo 0 L, ENNReal.ofReal (ρ₁ t) * eHardyOp g t ^ 2 ≤
      4 * ENNReal.ofReal K *
        ∫⁻ t in Ioo 0 L, ENNReal.ofReal (ρ₂ t) * g t ^ 2 := by
  have hB2 := hardyBradleyConstIoo_two_sq_le_of_stepanov hρ₁_nonneg hρ₂_pos hρ₁_int hρ₂_int hK
  have hB_lt :
      hardyBradleyConstIoo 2 2 L
        (fun t ↦ ENNReal.ofReal (ρ₁ t)) (fun s ↦ ENNReal.ofReal (ρ₂ s)) < ⊤ :=
    lt_top_iff_ne_top.2 fun htop ↦ by simp [htop] at hB2
  have hh : AEMeasurable (fun t ↦ ENNReal.ofReal (ρ₁ t)) (volume.restrict (Ioo 0 L)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hρ₁_meas.aemeasurable
  have hω : AEMeasurable (fun s ↦ ENNReal.ofReal (ρ₂ s)) (volume.restrict (Ioo 0 L)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hρ₂_meas.aemeasurable
  exact (MeasureTheory.lintegral_eHardyOp_sq_mul_le_Ioo hh hω hg hB_lt hg_fin).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB2 zero_le) zero_le)

/-- Application of `MeasureTheory.lintegral_eConjHardyOp_sq_mul_le_Ioo` under the dual
finite-interval Stepanov–Bradley condition
`(∫ t in (0:ℝ)..a, ρ₁ t) * (∫ s in a..L, (ρ₂ s)⁻¹) ≤ K`. -/
theorem lintegral_eConjHardyOp_sq_mul_le_of_stepanov_dual {L K : ℝ} {ρ₁ ρ₂ : ℝ → ℝ}
    (hρ₁_meas : AEStronglyMeasurable ρ₁ (volume.restrict (Ioo 0 L)))
    (hρ₂_meas : AEStronglyMeasurable ρ₂ (volume.restrict (Ioo 0 L)))
    (hρ₁_nonneg : ∀ x ∈ Ioo 0 L, 0 ≤ ρ₁ x)
    (hρ₂_pos : ∀ x ∈ Ioo 0 L, 0 < ρ₂ x)
    (hρ₁_int : ∀ a ∈ Ioo 0 L, IntegrableOn ρ₁ (Ioo 0 a) volume)
    (hρ₂_int : ∀ a ∈ Ioo 0 L, IntegrableOn (fun s ↦ (ρ₂ s)⁻¹) (Ioo a L) volume)
    (hK : ∀ a ∈ Ioo 0 L,
      (∫ t in (0 : ℝ)..a, ρ₁ t) * (∫ s in a..L, (ρ₂ s)⁻¹) ≤ K)
    {g : ℝ → ℝ≥0∞} (hg : AEMeasurable g (volume.restrict (Ioo 0 L)))
    (hg_fin : ∫⁻ t in Ioo 0 L, ENNReal.ofReal (ρ₂ t) * g t ^ 2 < ⊤) :
    ∫⁻ t in Ioo 0 L, ENNReal.ofReal (ρ₁ t) * eConjHardyOpIoo L g t ^ 2 ≤
      4 * ENNReal.ofReal K *
        ∫⁻ t in Ioo 0 L, ENNReal.ofReal (ρ₂ t) * g t ^ 2 := by
  have hB2 :=
    conjHardyBradleyConstIoo_two_sq_le_of_stepanov_dual hρ₁_nonneg hρ₂_pos hρ₁_int hρ₂_int hK
  have hB_lt :
      conjHardyBradleyConstIoo 2 2 L
        (fun t ↦ ENNReal.ofReal (ρ₁ t)) (fun s ↦ ENNReal.ofReal (ρ₂ s)) < ⊤ :=
    lt_top_iff_ne_top.2 fun htop ↦ by simp [htop] at hB2
  have hh : AEMeasurable (fun t ↦ ENNReal.ofReal (ρ₁ t)) (volume.restrict (Ioo 0 L)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hρ₁_meas.aemeasurable
  have hω : AEMeasurable (fun s ↦ ENNReal.ofReal (ρ₂ s)) (volume.restrict (Ioo 0 L)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hρ₂_meas.aemeasurable
  exact (MeasureTheory.lintegral_eConjHardyOp_sq_mul_le_Ioo hh hω hg hB_lt hg_fin).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB2 zero_le) zero_le)

/-- Sufficiency in Stepanov's weighted Hardy inequality:
if `(∫ t in a..L, ρ₁ t) * (∫ s in (0:ℝ)..a, (ρ₂ s)⁻¹) ≤ K` for all `a ∈ Ioo 0 L`, then for every
measurable `f : ℝ → ℂ` with `ρ₂ * ‖f‖ ^ 2 ∈ L¹(0, L)`, `ρ₁ * ‖∫ s in (0:ℝ)..x, f s‖ ^ 2` is
integrable on `(0, L)` and its integral is bounded by
`4 * K * ∫ x in (0:ℝ)..L, ρ₂ x * ‖f x‖ ^ 2`. -/
theorem stepanov_hardy_sufficient {L K : ℝ} {ρ₁ ρ₂ : ℝ → ℝ}
    (hL : 0 < L)
    (hρ₁_meas : AEStronglyMeasurable ρ₁ (volume.restrict (Ioo 0 L)))
    (hρ₂_meas : AEStronglyMeasurable ρ₂ (volume.restrict (Ioo 0 L)))
    (hρ₁_pos : ∀ x ∈ Ioo 0 L, 0 < ρ₁ x)
    (hρ₂_pos : ∀ x ∈ Ioo 0 L, 0 < ρ₂ x)
    (hρ₁_int : ∀ a ∈ Ioo 0 L, IntegrableOn ρ₁ (Ioo a L) volume)
    (hρ₂_int : ∀ a ∈ Ioo 0 L, IntegrableOn (fun s ↦ (ρ₂ s)⁻¹) (Ioo 0 a) volume)
    (hK_nonneg : 0 ≤ K)
    (hK : ∀ a ∈ Ioo 0 L, (∫ t in a..L, ρ₁ t) * (∫ s in (0 : ℝ)..a, (ρ₂ s)⁻¹) ≤ K)
    {f : ℝ → ℂ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo 0 L)))
    (hf_int : IntegrableOn (fun x ↦ ρ₂ x * ‖f x‖ ^ 2) (Ioo 0 L) volume) :
    IntegrableOn (fun x ↦ ρ₁ x * ‖∫ s in (0 : ℝ)..x, f s‖ ^ 2) (Ioo 0 L) volume ∧
      ∫ x in (0 : ℝ)..L, ρ₁ x * ‖∫ s in (0 : ℝ)..x, f s‖ ^ 2 ≤
        4 * K * ∫ x in (0 : ℝ)..L, ρ₂ x * ‖f x‖ ^ 2 := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 L)
  have hf_int_0x : ∀ x ∈ Ioo 0 L, IntegrableOn f (Ioo 0 x) volume := fun x hx ↦ by
    have hsub : Ioo 0 x ⊆ Ioo 0 L := Ioo_subset_Ioo_right hx.2.le
    refine ⟨hf_meas.mono_measure (Measure.restrict_mono_set volume hsub), ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have h1_lt : ∫⁻ s in Ioo 0 x, ENNReal.ofReal (ρ₂ s * ‖f s‖ ^ 2) < ⊤ := by
      have heq : (fun s ↦ ENNReal.ofReal (ρ₂ s * ‖f s‖ ^ 2)) =ᵐ[volume.restrict (Ioo 0 x)]
          fun s ↦ ‖ρ₂ s * ‖f s‖ ^ 2‖ₑ :=
        (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs ↦
          (Real.eNorm_eq_ofReal (mul_nonneg (hρ₂_pos s (hsub hs)).le (sq_nonneg _))).symm)
      rw [lintegral_congr_ae heq]; exact (hf_int.mono_set hsub).2
    have h2_lt : ∫⁻ s in Ioo 0 x, ENNReal.ofReal (ρ₂ s)⁻¹ < ⊤ := by
      have heq : (fun s ↦ ENNReal.ofReal (ρ₂ s)⁻¹) =ᵐ[volume.restrict (Ioo 0 x)]
          fun s ↦ ‖(ρ₂ s)⁻¹‖ₑ :=
        (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs ↦
          (Real.eNorm_eq_ofReal (inv_nonneg.2 (hρ₂_pos s (hsub hs)).le)).symm)
      rw [lintegral_congr_ae heq]; exact (hρ₂_int x hx).2
    exact lt_of_le_of_lt (lintegral_ofReal_norm_le_cs
      (hρ₂_meas.mono_measure (Measure.restrict_mono_set volume hsub)).aemeasurable
      (fun s hs ↦ hρ₂_pos s (hsub hs))
      (hf_meas.mono_measure (Measure.restrict_mono_set volume hsub)))
      (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) h1_lt.ne)
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) h2_lt.ne))
  let g : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal ‖f s‖
  have hg_meas : AEMeasurable g μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf_meas.norm.aemeasurable
  have hrhs_ae : (fun s ↦ ENNReal.ofReal (ρ₂ s) * g s ^ 2) =ᵐ[μ]
      fun s ↦ ENNReal.ofReal (ρ₂ s * ‖f s‖ ^ 2) :=
    (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs ↦ by
      dsimp only [g]
      rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (hρ₂_pos s hs).le])
  have hrhs_lt_top : ∫⁻ s in Ioo 0 L, ENNReal.ofReal (ρ₂ s * ‖f s‖ ^ 2) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int
      ((ae_restrict_iff' measurableSet_Ioo).2
        (Eventually.of_forall fun x hx ↦ mul_nonneg (hρ₂_pos x hx).le (sq_nonneg _)))]
    exact ENNReal.ofReal_lt_top
  have hg_fin : ∫⁻ s in Ioo 0 L, ENNReal.ofReal (ρ₂ s) * g s ^ 2 < ⊤ := by
    rw [lintegral_congr_ae hrhs_ae]; exact hrhs_lt_top
  have hbridge := lintegral_eHardyOp_sq_mul_le_of_stepanov hρ₁_meas hρ₂_meas
    (fun x hx ↦ (hρ₁_pos x hx).le) hρ₂_pos hρ₁_int hρ₂_int hK hg_meas hg_fin
  have hpt : ∀ x ∈ Ioo 0 L,
      ENNReal.ofReal (ρ₁ x * ‖∫ s in (0 : ℝ)..x, f s‖ ^ 2) ≤
        ENNReal.ofReal (ρ₁ x) * eHardyOp g x ^ 2 := fun x hx ↦ by
    have hnorm_le : ENNReal.ofReal ‖∫ s in (0 : ℝ)..x, f s‖ ≤ eHardyOp g x := by
      rw [MeasureTheory.eHardyOp_def,
        ← ofReal_integral_eq_lintegral_ofReal (hf_int_0x x hx).norm
          (Eventually.of_forall fun _ ↦ norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [intervalIntegral_eq_setIntegral_Ioo hx.1.le]
      exact norm_integral_le_integral_norm _
    rw [ENNReal.ofReal_mul (hρ₁_pos x hx).le, ENNReal.ofReal_pow (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left' hnorm_le 2) zero_le
  have hlint_bound :
      ∫⁻ x in Ioo 0 L, ENNReal.ofReal (ρ₁ x * ‖∫ s in (0 : ℝ)..x, f s‖ ^ 2) ≤
        ENNReal.ofReal (4 * K) * ∫⁻ s in Ioo 0 L, ENNReal.ofReal (ρ₂ s * ‖f s‖ ^ 2) := by
    calc ∫⁻ x in Ioo 0 L, ENNReal.ofReal (ρ₁ x * ‖∫ s in (0 : ℝ)..x, f s‖ ^ 2)
        ≤ ∫⁻ x in Ioo 0 L, ENNReal.ofReal (ρ₁ x) * eHardyOp g x ^ 2 :=
          lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hpt))
      _ ≤ 4 * ENNReal.ofReal K * ∫⁻ s in Ioo 0 L, ENNReal.ofReal (ρ₂ s) * g s ^ 2 := hbridge
      _ = ENNReal.ofReal (4 * K) * ∫⁻ s in Ioo 0 L, ENNReal.ofReal (ρ₂ s * ‖f s‖ ^ 2) := by
          rw [lintegral_congr_ae hrhs_ae, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]
  have hTf_meas : AEStronglyMeasurable (fun x ↦ ∫ s in (0 : ℝ)..x, f s) μ := by
    let b : ℕ → ℝ := fun n ↦ L - L / (n + 2 : ℝ)
    have hb : ∀ n : ℕ, b n ∈ Ioo 0 L := fun n ↦ by
      have h1 : 0 < L / (n + 2 : ℝ) := div_pos hL (by positivity)
      have h2 : L / (n + 2 : ℝ) < L := div_lt_self hL (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact ⟨sub_pos.2 h2, sub_lt_self L h1⟩
    have hU : (⋃ n : ℕ, Ioo 0 (b n)) = Ioo 0 L := by
      ext x; simp only [mem_iUnion, mem_Ioo]
      refine ⟨fun ⟨n, hx0, hxb⟩ ↦ ⟨hx0, hxb.trans (hb n).2⟩, fun ⟨hx0, hxL⟩ ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (L / (L - x))
      refine ⟨n, hx0, ?_⟩
      dsimp only [b]
      rw [lt_sub_iff_add_lt, add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ (sub_pos.2 hxL)] at hn
      nlinarith [Nat.cast_nonneg (α := ℝ) n, sub_pos.2 hxL]
    rw [show μ = volume.restrict (Ioo 0 L) from rfl, ← hU, aestronglyMeasurable_iUnion_iff]
    intro n
    have hcont : ContinuousOn (fun x ↦ ∫ s in (0 : ℝ)..x, f s) (Icc 0 (b n)) := by
      have hp := intervalIntegral.continuousOn_primitive_interval' (a := 0) (b₁ := 0) (b₂ := b n)
        (intervalIntegrable_of_integrableOn_Ioo (hb n).1.le (hf_int_0x (b n) (hb n))) left_mem_uIcc
      rwa [uIcc_of_le (hb n).1.le] at hp
    exact (hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have h_lhs_meas : AEStronglyMeasurable
      (fun x ↦ ρ₁ x * ‖∫ s in (0 : ℝ)..x, f s‖ ^ 2) μ :=
    hρ₁_meas.mul (hTf_meas.norm.pow 2)
  have h_lhs_fin : HasFiniteIntegral (fun x ↦ ρ₁ x * ‖∫ s in (0 : ℝ)..x, f s‖ ^ 2) μ := by
    rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun x hx ↦ mul_nonneg (hρ₁_pos x hx).le (sq_nonneg _)))]
    exact lt_of_le_of_lt hlint_bound (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hrhs_lt_top)
  have h_lhs_int : IntegrableOn (fun x ↦ ρ₁ x * ‖∫ s in (0 : ℝ)..x, f s‖ ^ 2) (Ioo 0 L) volume :=
    ⟨h_lhs_meas, h_lhs_fin⟩
  refine ⟨h_lhs_int, ?_⟩
  rw [intervalIntegral_eq_setIntegral_Ioo hL.le, intervalIntegral_eq_setIntegral_Ioo hL.le]
  rw [← ofReal_integral_eq_lintegral_ofReal h_lhs_int
    ((ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun x hx ↦ mul_nonneg (hρ₁_pos x hx).le (sq_nonneg _))),
    ← ofReal_integral_eq_lintegral_ofReal hf_int
    ((ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun x hx ↦ mul_nonneg (hρ₂_pos x hx).le (sq_nonneg _))),
    ← ENNReal.ofReal_mul (by positivity)] at hlint_bound
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
    (setIntegral_nonneg measurableSet_Ioo fun x hx ↦
      mul_nonneg (hρ₂_pos x hx).le (sq_nonneg _)))).1 hlint_bound

/-- **Dual Stepanov weighted Hardy inequality** for the right-endpoint Hardy operator
`x ↦ ∫ s in x..L, f s`: if `(∫ t in (0:ℝ)..a, ρ₁ t) * (∫ s in a..L, (ρ₂ s)⁻¹) ≤ K` on `Ioo 0 L`,
then `∫ x in (0:ℝ)..L, ρ₁ x * ‖∫ s in x..L, f s‖ ^ 2 ≤ 4 * K * ∫ x in (0:ℝ)..L, ρ₂ x * ‖f x‖ ^ 2`.
-/
theorem stepanov_hardy_sufficient_dual {L K : ℝ} {ρ₁ ρ₂ : ℝ → ℝ}
    (hL : 0 < L)
    (hρ₁_meas : AEStronglyMeasurable ρ₁ (volume.restrict (Ioo 0 L)))
    (hρ₂_meas : AEStronglyMeasurable ρ₂ (volume.restrict (Ioo 0 L)))
    (hρ₁_pos : ∀ x ∈ Ioo 0 L, 0 < ρ₁ x)
    (hρ₂_pos : ∀ x ∈ Ioo 0 L, 0 < ρ₂ x)
    (hρ₁_int : ∀ a ∈ Ioo 0 L, IntegrableOn ρ₁ (Ioo 0 a) volume)
    (hρ₂_int : ∀ a ∈ Ioo 0 L, IntegrableOn (fun s ↦ (ρ₂ s)⁻¹) (Ioo a L) volume)
    (hK_nonneg : 0 ≤ K)
    (hK : ∀ a ∈ Ioo 0 L, (∫ t in (0 : ℝ)..a, ρ₁ t) * (∫ s in a..L, (ρ₂ s)⁻¹) ≤ K)
    {f : ℝ → ℂ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo 0 L)))
    (hf_int : IntegrableOn (fun x ↦ ρ₂ x * ‖f x‖ ^ 2) (Ioo 0 L) volume) :
    IntegrableOn (fun x ↦ ρ₁ x * ‖∫ s in x..L, f s‖ ^ 2) (Ioo 0 L) volume ∧
      ∫ x in (0 : ℝ)..L, ρ₁ x * ‖∫ s in x..L, f s‖ ^ 2 ≤
        4 * K * ∫ x in (0 : ℝ)..L, ρ₂ x * ‖f x‖ ^ 2 := by
  let e : ℝ ≃ₜ ℝ := Homeomorph.subLeft L
  have he_mp : MeasurePreserving e (volume : Measure ℝ) volume :=
    Measure.measurePreserving_sub_left (volume : Measure ℝ) L
  have he_emb : MeasurableEmbedding e := e.measurableEmbedding
  have he_pre : e ⁻¹' Ioo 0 L = Ioo 0 L := by rw [subLeft_preimage_Ioo]; simp
  have he_mp_Ioo : MeasurePreserving e (volume.restrict (Ioo 0 L)) (volume.restrict (Ioo 0 L)) := by
    have h1 := he_mp.restrict_preimage (s := Ioo 0 L) measurableSet_Ioo; rwa [he_pre] at h1
  let ρ₁' : ℝ → ℝ := fun x ↦ ρ₁ (e x)
  let ρ₂' : ℝ → ℝ := fun x ↦ ρ₂ (e x)
  let f' : ℝ → ℂ := fun x ↦ f (e x)
  have h1 : IntegrableOn (fun x ↦ ρ₁' x * ‖∫ s in (0 : ℝ)..x, f' s‖ ^ 2) (Ioo 0 L) volume ∧
      ∫ x in (0 : ℝ)..L, ρ₁' x * ‖∫ s in (0 : ℝ)..x, f' s‖ ^ 2 ≤
        4 * K * ∫ x in (0 : ℝ)..L, ρ₂' x * ‖f' x‖ ^ 2 :=
    stepanov_hardy_sufficient hL
      (hρ₁_meas.comp_measurePreserving he_mp_Ioo) (hρ₂_meas.comp_measurePreserving he_mp_Ioo)
      (fun x hx ↦ hρ₁_pos (e x) (by rw [← he_pre] at hx; exact hx))
      (fun x hx ↦ hρ₂_pos (e x) (by rw [← he_pre] at hx; exact hx))
      (fun a ha ↦ by
        rw [← (show e ⁻¹' Ioo 0 (L - a) = Ioo a L by
          rw [subLeft_preimage_Ioo]; simp [sub_sub_cancel])]
        exact (he_mp.integrableOn_comp_preimage he_emb).2
          (hρ₁_int (L - a) ⟨sub_pos.2 ha.2, sub_lt_self L ha.1⟩))
      (fun a ha ↦ by
        rw [← (show e ⁻¹' Ioo (L - a) L = Ioo 0 a by
          rw [subLeft_preimage_Ioo]; simp [sub_sub_cancel])]
        exact (he_mp.integrableOn_comp_preimage he_emb).2
          (hρ₂_int (L - a) ⟨sub_pos.2 ha.2, sub_lt_self L ha.1⟩))
      hK_nonneg
      (fun a ha ↦ by
        have hI1 : ∫ t in a..L, ρ₁' t = ∫ t in (0 : ℝ)..(L - a), ρ₁ t := by
          simp [ρ₁', e, Homeomorph.subLeft_apply]
        have hI2 : ∫ s in (0 : ℝ)..a, (ρ₂' s)⁻¹ = ∫ s in (L - a)..L, (ρ₂ s)⁻¹ := by
          simpa [ρ₂', e, Homeomorph.subLeft_apply] using
            intervalIntegral.integral_comp_sub_left (fun u ↦ (ρ₂ u)⁻¹) L (a := 0) (b := a)
        dsimp only [Function.comp_def]; rw [hI1, hI2]
        exact hK (L - a) ⟨sub_pos.2 ha.2, sub_lt_self L ha.1⟩)
      (hf_meas.comp_measurePreserving he_mp_Ioo)
      (by rw [← he_pre]; exact (he_mp.integrableOn_comp_preimage he_emb).2 hf_int)
  have hcongr_lhs : (fun x ↦ ρ₁' x * ‖∫ s in (0 : ℝ)..x, f' s‖ ^ 2) =
      (fun y ↦ ρ₁ y * ‖∫ s in y..L, f s‖ ^ 2) ∘ e := by
    ext x; simp [ρ₁', f', e, Homeomorph.subLeft_apply]
  refine ⟨?_, ?_⟩
  · have hint' := h1.1; rw [hcongr_lhs, ← he_pre] at hint'
    exact (he_mp.integrableOn_comp_preimage he_emb).1 hint'
  · have h_int_lhs : ∫ x in (0 : ℝ)..L, ρ₁' x * ‖∫ s in (0 : ℝ)..x, f' s‖ ^ 2 =
        ∫ x in (0 : ℝ)..L, ρ₁ x * ‖∫ s in x..L, f s‖ ^ 2 := by
      rw [intervalIntegral_eq_setIntegral_Ioo hL.le, intervalIntegral_eq_setIntegral_Ioo hL.le,
        hcongr_lhs]; conv_lhs => rw [← he_pre]
      exact he_mp.setIntegral_preimage_emb he_emb (fun y ↦ ρ₁ y * ‖∫ s in y..L, f s‖ ^ 2) (Ioo 0 L)
    have h_int_rhs : ∫ x in (0 : ℝ)..L, ρ₂' x * ‖f' x‖ ^ 2 =
        ∫ x in (0 : ℝ)..L, ρ₂ x * ‖f x‖ ^ 2 := by
      rw [intervalIntegral_eq_setIntegral_Ioo hL.le, intervalIntegral_eq_setIntegral_Ioo hL.le]
      conv_lhs => rw [← he_pre]
      exact he_mp.setIntegral_preimage_emb he_emb (fun y ↦ ρ₂ y * ‖f y‖ ^ 2) (Ioo 0 L)
    have h12 := h1.2; rw [h_int_lhs, h_int_rhs] at h12; exact h12

/-- Sharpness counterexample against `C ≤ 2 * K` in Stepanov's weighted Hardy inequality: on
`(0, 1)` with `ρ₁ x = x ^ (-2 : ℝ)`, `ρ₂ x = 1`, and `f s = (s ^ (-2 / 5 : ℝ) : ℂ)`, the
Muckenhoupt constant satisfies `K ≤ 1`
(`(∫ t in a..1, t ^ (-2 : ℝ)) * (∫ s in (0:ℝ)..a, 1) = 1 - a ≤ 1`), whereas
`∫ x in (0:ℝ)..1, x ^ (-2 : ℝ) * ‖∫ s in (0:ℝ)..x, f s‖ ^ 2 = 125 / 9 > 2 * 1 * 5`. -/
theorem stepanov_two_mul_counterexample :
    let ρ₁ : ℝ → ℝ := fun x ↦ x ^ (-2 : ℝ)
    let ρ₂ : ℝ → ℝ := fun _ ↦ 1
    let f : ℝ → ℂ := fun s ↦ ((s ^ (-2 / 5 : ℝ) : ℝ) : ℂ)
    (∀ x ∈ Ioo (0 : ℝ) 1, 0 < ρ₁ x ∧ 0 < ρ₂ x) ∧
    (∀ a ∈ Ioo (0 : ℝ) 1,
      (∫ t in a..1, ρ₁ t) * (∫ s in (0 : ℝ)..a, (ρ₂ s)⁻¹) ≤ 1) ∧
    IntegrableOn (fun x ↦ ρ₂ x * ‖f x‖ ^ 2) (Ioo 0 1) volume ∧
    IntegrableOn (fun x ↦ ρ₁ x * ‖∫ s in (0 : ℝ)..x, f s‖ ^ 2) (Ioo 0 1) volume ∧
    2 * 1 * (∫ x in (0 : ℝ)..1, ρ₂ x * ‖f x‖ ^ 2) <
      ∫ x in (0 : ℝ)..1, ρ₁ x * ‖∫ s in (0 : ℝ)..x, f s‖ ^ 2 := by
  refine ⟨fun x hx ↦ ⟨Real.rpow_pos_of_pos hx.1 _, zero_lt_one⟩, fun a ha ↦ ?_, ?_, ?_, ?_⟩
  · have h1 : ∫ t in a..1, t ^ (-2 : ℝ) = a⁻¹ - 1 := by
      rw [integral_rpow (Or.inr ⟨by norm_num, fun hmem ↦ by
        rw [uIcc_of_le ha.2.le] at hmem; linarith [hmem.1, ha.1]⟩)]
      norm_num [Real.rpow_neg_one]; ring
    rw [h1]
    simp only [inv_one, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
    have : (a⁻¹ - 1) * a = 1 - a := by field_simp [ha.1.ne']
    linarith [ha.1]
  · have heq : EqOn (fun x : ℝ ↦ (1 : ℝ) * ‖((x ^ (-2 / 5 : ℝ) : ℝ) : ℂ)‖ ^ 2)
        (fun x : ℝ ↦ x ^ (-4 / 5 : ℝ)) (Ioo 0 1) := fun x hx ↦ by
      dsimp only; rw [one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        ← Real.rpow_natCast, ← Real.rpow_mul hx.1.le]; norm_num
    have hint : IntegrableOn (fun x : ℝ ↦ x ^ (-4 / 5 : ℝ)) (Ioo 0 1) volume := by
      rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
        ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    exact hint.congr_fun heq.symm measurableSet_Ioo
  · have hinner : ∀ x ∈ Ioo (0 : ℝ) 1,
        ∫ s in (0 : ℝ)..x, ((s ^ (-2 / 5 : ℝ) : ℝ) : ℂ) =
          (((5 / 3 : ℝ) * x ^ (3 / 5 : ℝ) : ℝ) : ℂ) := fun x _ ↦ by
      rw [intervalIntegral.integral_ofReal, integral_rpow (Or.inl (by norm_num))]
      congr 1; rw [Real.zero_rpow (by norm_num)]; norm_num; ring
    have heq : EqOn
        (fun x : ℝ ↦ x ^ (-2 : ℝ) * ‖∫ s in (0 : ℝ)..x, ((s ^ (-2 / 5 : ℝ) : ℝ) : ℂ)‖ ^ 2)
        (fun x : ℝ ↦ (25 / 9 : ℝ) * x ^ (-4 / 5 : ℝ)) (Ioo 0 1) := fun x hx ↦ by
      dsimp only; rw [hinner x hx, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
        ← Real.rpow_natCast (x ^ (3 / 5 : ℝ)) 2, ← Real.rpow_mul hx.1.le,
        mul_left_comm, ← Real.rpow_add hx.1]; norm_num
    have hint : IntegrableOn (fun x : ℝ ↦ (25 / 9 : ℝ) * x ^ (-4 / 5 : ℝ)) (Ioo 0 1) volume := by
      rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
        ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul (25 / 9 : ℝ)
    exact hint.congr_fun heq.symm measurableSet_Ioo
  · have hrhs : ∫ x in (0 : ℝ)..1, (1 : ℝ) * ‖((x ^ (-2 / 5 : ℝ) : ℝ) : ℂ)‖ ^ 2 = 5 := by
      have heq : EqOn (fun x : ℝ ↦ (1 : ℝ) * ‖((x ^ (-2 / 5 : ℝ) : ℝ) : ℂ)‖ ^ 2)
          (fun x : ℝ ↦ x ^ (-4 / 5 : ℝ)) (Ioo 0 1) := fun x hx ↦ by
        dsimp only; rw [one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          ← Real.rpow_natCast, ← Real.rpow_mul hx.1.le]; norm_num
      rw [intervalIntegral_eq_setIntegral_Ioo zero_le_one,
        setIntegral_congr_fun measurableSet_Ioo heq,
        ← intervalIntegral_eq_setIntegral_Ioo zero_le_one, integral_rpow (Or.inl (by norm_num))]
      norm_num
    have hinner : ∀ x ∈ Ioo (0 : ℝ) 1,
        ∫ s in (0 : ℝ)..x, ((s ^ (-2 / 5 : ℝ) : ℝ) : ℂ) =
          (((5 / 3 : ℝ) * x ^ (3 / 5 : ℝ) : ℝ) : ℂ) := fun x _ ↦ by
      rw [intervalIntegral.integral_ofReal, integral_rpow (Or.inl (by norm_num))]
      congr 1; rw [Real.zero_rpow (by norm_num)]; norm_num; ring
    have hlhs : ∫ x in (0 : ℝ)..1,
        x ^ (-2 : ℝ) * ‖∫ s in (0 : ℝ)..x, ((s ^ (-2 / 5 : ℝ) : ℝ) : ℂ)‖ ^ 2 = 125 / 9 := by
      have heq : EqOn
          (fun x : ℝ ↦ x ^ (-2 : ℝ) * ‖∫ s in (0 : ℝ)..x, ((s ^ (-2 / 5 : ℝ) : ℝ) : ℂ)‖ ^ 2)
          (fun x : ℝ ↦ (25 / 9 : ℝ) * x ^ (-4 / 5 : ℝ)) (Ioo 0 1) := fun x hx ↦ by
        dsimp only; rw [hinner x hx, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
          ← Real.rpow_natCast (x ^ (3 / 5 : ℝ)) 2, ← Real.rpow_mul hx.1.le,
          mul_left_comm, ← Real.rpow_add hx.1]; norm_num
      rw [intervalIntegral_eq_setIntegral_Ioo zero_le_one,
        setIntegral_congr_fun measurableSet_Ioo heq,
        ← intervalIntegral_eq_setIntegral_Ioo zero_le_one,
        intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
      norm_num
    rw [hrhs, hlhs]; norm_num

/-- Counterexample against the swapped integration limits in the Muckenhoupt condition: for the
forward Hardy operator `Tf(x) = ∫_0^x f(s) ds`, using the swapped product
`K = sup_{x ∈ (0, L)} (∫_0^{L-x} ρ₁)(∫_{L-x}^L ρ₂⁻¹)` on `(0, 1)` with `ρ₁ = 1` and
`ρ₂ x = x ^ 2` yields `(∫_0^{1-x} 1)(∫_{1-x}^1 s⁻²) = x ≤ 1`, yet no `C : ℝ` bounds
`∫_0^1 ‖∫_0^x f(s) ds‖² dx ≤ C ∫_0^1 x² ‖f(x)‖² dx` on `ContDiff ℝ ⊤` functions `f : ℝ → ℂ`. -/
theorem stepanov_swapped_limits_counterexample :
    let ρ₁ : ℝ → ℝ := fun _ ↦ 1
    let ρ₂ : ℝ → ℝ := fun x ↦ x ^ 2
    (∀ x ∈ Ioo (0 : ℝ) 1, 0 < ρ₁ x ∧ 0 < ρ₂ x) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1,
      (∫ t in (0 : ℝ)..(1 - x), ρ₁ t) * (∫ s in (1 - x)..1, (ρ₂ s)⁻¹) ≤ 1) ∧
    (∀ C : ℝ, ∃ f : ℝ → ℂ,
      ContDiff ℝ ⊤ f ∧
      IntegrableOn (fun x ↦ ρ₂ x * ‖f x‖ ^ 2) (Ioo 0 1) volume ∧
      IntegrableOn (fun x ↦ ρ₁ x * ‖∫ s in (0 : ℝ)..x, f s‖ ^ 2) (Ioo 0 1) volume ∧
      C * (∫ x in (0 : ℝ)..1, ρ₂ x * ‖f x‖ ^ 2) <
        ∫ x in (0 : ℝ)..1, ρ₁ x * ‖∫ s in (0 : ℝ)..x, f s‖ ^ 2) := by
  refine ⟨fun x hx ↦ ⟨zero_lt_one, sq_pos_of_pos hx.1⟩, fun x hx ↦ ?_, fun C ↦ ?_⟩
  · have h1x : 1 - x ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.2 hx.2, sub_lt_self 1 hx.1⟩
    have hd : ∀ s ∈ uIcc (1 - x) 1, HasDerivAt (fun u : ℝ ↦ -u⁻¹) (s ^ 2)⁻¹ s := fun s hs ↦ by
      rw [uIcc_of_le h1x.2.le] at hs
      exact (hasDerivAt_inv (lt_of_lt_of_le h1x.1 hs.1).ne').neg.congr_deriv (neg_neg _)
    have hint : IntervalIntegrable (fun s : ℝ ↦ (s ^ 2)⁻¹) volume (1 - x) 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      refine ContinuousOn.inv₀ (continuousOn_pow 2) fun s hs ↦ ?_
      rw [uIcc_of_le h1x.2.le] at hs
      exact pow_ne_zero 2 (lt_of_lt_of_le h1x.1 hs.1).ne'
    have h2 : ∫ s in (1 - x)..1, (s ^ 2)⁻¹ = (1 - x)⁻¹ - 1 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]; norm_num; ring
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one, h2]
    have hmul : (1 - x) * ((1 - x)⁻¹ - 1) = x := by field_simp [h1x.1.ne']; ring
    linarith [hx.2, hmul]
  · set M : ℝ := Real.sqrt (2 * (max C 0 + 1))
    have hM_sq : M ^ 2 = 2 * (max C 0 + 1) := Real.sq_sqrt (by positivity)
    have hM_nonneg : 0 ≤ M := Real.sqrt_nonneg _
    set δ : ℝ := (2 * Real.exp M)⁻¹
    have hδ_pos : 0 < δ := by positivity
    let g : ℝ → ℝ := fun s ↦ (s ^ 2 + δ ^ 2) ^ (-(1 / 2 : ℝ))
    let f : ℝ → ℂ := fun s ↦ (g s : ℂ)
    have hpos : ∀ s : ℝ, 0 < s ^ 2 + δ ^ 2 := fun s ↦ by positivity
    have hg_cd : ContDiff ℝ ⊤ g :=
      ((contDiff_id.pow 2).add contDiff_const).rpow contDiff_const fun s ↦ (hpos s).ne'
    have hf_cd : ContDiff ℝ ⊤ f := Complex.ofRealCLM.contDiff.comp hg_cd
    have hf_cont : Continuous f := hf_cd.continuous
    have hrhs_cont : Continuous (fun x : ℝ ↦ x ^ 2 * ‖f x‖ ^ 2) :=
      (continuous_pow 2).mul (hf_cont.norm.pow 2)
    have hTf_cont : Continuous (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, f s) :=
      intervalIntegral.continuous_primitive (fun a b ↦ hf_cont.intervalIntegrable a b) 0
    have hlhs_cont : Continuous (fun x : ℝ ↦ (1 : ℝ) * ‖∫ s in (0 : ℝ)..x, f s‖ ^ 2) :=
      continuous_const.mul (hTf_cont.norm.pow 2)
    have hrhs_int : IntegrableOn (fun x ↦ x ^ 2 * ‖f x‖ ^ 2) (Ioo 0 1) volume :=
      hrhs_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hlhs_int : IntegrableOn (fun x ↦ (1 : ℝ) * ‖∫ s in (0 : ℝ)..x,
      f s‖ ^ 2) (Ioo 0 1) volume :=
      hlhs_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    refine ⟨f, hf_cd, hrhs_int, hlhs_int, ?_⟩
    have hrhs_nonneg : 0 ≤ ∫ x in (0 : ℝ)..1, x ^ 2 * ‖f x‖ ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ by positivity
    have hrhs_le_one : ∫ x in (0 : ℝ)..1, x ^ 2 * ‖f x‖ ^ 2 ≤ 1 := by
      have hpt : ∀ x ∈ Icc (0 : ℝ) 1, x ^ 2 * ‖f x‖ ^ 2 ≤ (1 : ℝ) := fun x _ ↦ by
        have hgsq : g x ^ 2 = (x ^ 2 + δ ^ 2)⁻¹ := by
          dsimp only [g]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos x).le]
          norm_num [Real.rpow_neg_one]
        rw [show ‖f x‖ ^ 2 = g x ^ 2 by
          simp only [f, Complex.norm_real, Real.norm_eq_abs, sq_abs], hgsq, ← div_eq_mul_inv]
        exact div_le_one_of_le₀ (by linarith [sq_nonneg δ]) (hpos x).le
      calc ∫ x in (0 : ℝ)..1, x ^ 2 * ‖f x‖ ^ 2
          ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
            intervalIntegral.integral_mono_on zero_le_one (hrhs_cont.intervalIntegrable 0 1)
              intervalIntegrable_const hpt
        _ = 1 := by simp
    have hC_bound : C * (∫ x in (0 : ℝ)..1, x ^ 2 * ‖f x‖ ^ 2) ≤ max C 0 := by
      by_cases hC : C ≤ 0
      · exact (mul_nonpos_of_nonpos_of_nonneg hC hrhs_nonneg).trans (le_max_right C 0)
      · push Not at hC
        exact (mul_le_mul_of_nonneg_left hrhs_le_one hC.le).trans
          ((mul_one C).le.trans (le_max_left C 0))
    have hlhs_pt : ∀ x ∈ Icc (1 / 2 : ℝ) 1,
        M ^ 2 ≤ (1 : ℝ) * ‖∫ s in (0 : ℝ)..x, f s‖ ^ 2 := fun x hx ↦ by
      have hx_nonneg : 0 ≤ x := by linarith [hx.1]
      have hsub_ge : ∫ s in (0 : ℝ)..x, (s + δ)⁻¹ ≤ ∫ s in (0 : ℝ)..x, g s := by
        refine intervalIntegral.integral_mono_on hx_nonneg
          ((ContinuousOn.inv₀ (continuousOn_id.add continuousOn_const) fun s hs ↦ by
            rw [uIcc_of_le hx_nonneg] at hs
            have hs0 : 0 ≤ s := hs.1
            change s + δ ≠ 0
            positivity).intervalIntegrable)
          (hg_cd.continuous.intervalIntegrable 0 x) fun s hs ↦ ?_
        have hs_pos : 0 < s + δ := by linarith [hs.1]
        have hsqrt_le : Real.sqrt (s ^ 2 + δ ^ 2) ≤ s + δ :=
          Real.sqrt_le_iff.2 ⟨hs_pos.le, by nlinarith [hs.1]⟩
        have hinv_le : (s + δ)⁻¹ ≤ (Real.sqrt (s ^ 2 + δ ^ 2))⁻¹ :=
          inv_anti₀ (Real.sqrt_pos.2 (hpos s)) hsqrt_le
        refine hinv_le.trans_eq ?_
        dsimp only [g]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (hpos s).le]
      have hlog_eq : ∫ s in (0 : ℝ)..x, (s + δ)⁻¹ = Real.log ((x + δ) / δ) := by
        have hd : ∀ s ∈ uIcc 0 x, HasDerivAt (fun u : ℝ ↦ Real.log (u + δ)) (s + δ)⁻¹ s := by
          intro s hs
          rw [uIcc_of_le hx_nonneg] at hs
          have hsd : s + δ ≠ 0 := by linarith [hs.1]
          have hd' := (Real.hasDerivAt_log hsd).comp s ((hasDerivAt_id s).add_const δ)
          simpa only [Function.comp_def, id_eq, mul_one] using hd'
        have hint : IntervalIntegrable (fun s : ℝ ↦ (s + δ)⁻¹) volume 0 x :=
          ContinuousOn.intervalIntegrable (ContinuousOn.inv₀
            (continuousOn_id.add continuousOn_const) fun s hs ↦ by
              rw [uIcc_of_le hx_nonneg] at hs
              have hs0 : 0 ≤ s := hs.1
              change s + δ ≠ 0
              positivity)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, zero_add,
          Real.log_div (by linarith [hx_nonneg]) hδ_pos.ne']
      have hM_le_int : M ≤ ∫ s in (0 : ℝ)..x, g s := by
        have hexp_le : Real.exp M ≤ (x + δ) / δ := by
          rw [le_div_iff₀ hδ_pos]
          have hmul : Real.exp M * δ = 1 / 2 := by dsimp only [δ]; field_simp
          linarith [hx.1, hδ_pos]
        have hlog_ge : M ≤ Real.log ((x + δ) / δ) := by
          calc M = Real.log (Real.exp M) := (Real.log_exp M).symm
            _ ≤ Real.log ((x + δ) / δ) := Real.log_le_log (Real.exp_pos M) hexp_le
        linarith [hsub_ge, hlog_eq, hlog_ge]
      have hint_ofReal : ∫ s in (0 : ℝ)..x, f s = ((∫ s in (0 : ℝ)..x, g s : ℝ) : ℂ) :=
        intervalIntegral.integral_ofReal
      rw [one_mul, hint_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact pow_le_pow_left₀ hM_nonneg hM_le_int 2
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hlhs_cont.intervalIntegrable (μ := volume) 0 (1 / 2))
      (hlhs_cont.intervalIntegrable (μ := volume) (1 / 2) 1)
    have h0_12 : 0 ≤ ∫ x in (0 : ℝ)..(1 / 2), (1 : ℝ) * ‖∫ s in (0 : ℝ)..x, f s‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ by positivity
    have h12_1 : (1 / 2 : ℝ) * M ^ 2 ≤
        ∫ x in (1 / 2 : ℝ)..1, (1 : ℝ) * ‖∫ s in (0 : ℝ)..x, f s‖ ^ 2 := by
      have hmono := intervalIntegral.integral_mono_on (by norm_num : (1 / 2 : ℝ) ≤ 1)
        intervalIntegrable_const (hlhs_cont.intervalIntegrable (μ := volume) (1 / 2) 1) hlhs_pt
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      linarith
    linarith [hC_bound, hadj, h0_12, h12_1, hM_sq]

end StepanovHardy

end Papers.arxiv_2111_06431
