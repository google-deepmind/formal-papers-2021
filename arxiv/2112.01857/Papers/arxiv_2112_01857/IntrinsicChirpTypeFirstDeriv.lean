module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyu Chen, Hau-Tieng Wu, "Disentangling
   modes with crossover instantaneous frequencies by synchrosqueezed chirplet transforms, from
   theory to application", arXiv:2112.01857 (v2), https://arxiv.org/abs/2112.01857, DOI:
   https://doi.org/10.1016/j.acha.2022.08.004. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2112_01857.ChirpletTransform
public import Papers.arxiv_2112_01857.IntrinsicChirpType
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# First-Order Time-Derivative Approximation on Resonant Zones

This module formalizes first- and second-order time differentiation of chirplet transforms of
$\epsilon$-intrinsic chirp type ($\epsilon$-ICT) components and proves Appendix Lemma 3
(`norm_deriv_t_chirpletTransform_approx`) on resonant zones $Z_k$ under standard Lean axioms.

## Main declarations

* `hasDerivAt_chirpletTransform_ictComponent_t`,
  `iteratedDeriv_two_chirpletTransform_ictComponent_t`: first and second time derivatives of
  `chirpletTransform` for an $\epsilon$-ICT component.
* `norm_deriv_t_component_approx`: component-wise first-order time-derivative remainder bound.
* `ictBoundB1`: first-order derivative approximation bound `B_{k, 1}(t)`.
* `norm_deriv_t_chirpletTransform_approx`: Appendix Lemma 3 (`arxiv.tex:1278-1319`).

## Source correspondence

* `arxiv.tex` (`arXiv:2112.01857v2`), Appendix A.2
  (`\label{section:supp}`, `arxiv.tex:1278-1319`): Lemma 3 (`\label{lemma:3}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2112_01857

open Complex Filter MeasureTheory SchwartzMap Topology
open scoped Real

/-! ### Time derivatives of chirplet transforms of ICT components -/

/-- Canonical tempered distribution in `𝓢'(ℝ, ℂ)` associated with a bounded continuous function. -/
private theorem memLp_bddCont {u : ℝ → ℂ} (hu_cont : Continuous u)
    (hu_bdd : ∃ M : ℝ, ∀ x : ℝ, ‖u x‖ ≤ M) : MemLp u ⊤ volume :=
  MeasureTheory.memLp_top_of_bound hu_cont.aestronglyMeasurable hu_bdd.choose
    (Filter.Eventually.of_forall hu_bdd.choose_spec)

private def bddContToTemperedDistribution {u : ℝ → ℂ} (hu_cont : Continuous u)
    (hu_bdd : ∃ M : ℝ, ∀ x : ℝ, ‖u x‖ ≤ M) : 𝓢'(ℝ, ℂ) :=
  MeasureTheory.Lp.toTemperedDistribution ((memLp_bddCont hu_cont hu_bdd).toLp u)

/-- Integral representation of `chirpletTransform` on `bddContToTemperedDistribution`. -/
private theorem chirpletTransform_bddCont_apply {u : ℝ → ℂ} (hu_cont : Continuous u)
    (hu_bdd : ∃ M : ℝ, ∀ x : ℝ, ‖u x‖ ≤ M) (ψ : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ) :
    chirpletTransform (bddContToTemperedDistribution hu_cont hu_bdd) ψ t ξ lam =
      ∫ x : ℝ, u x * star (ψ (x - t)) *
        Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
          Real.pi * Complex.I * lam * (x - t) ^ 2) := by
  rw [chirpletTransform_apply, bddContToTemperedDistribution,
    MeasureTheory.Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [(MeasureTheory.memLp_top_of_bound hu_cont.aestronglyMeasurable hu_bdd.choose
    (Filter.Eventually.of_forall hu_bdd.choose_spec)).coeFn_toLp] with x hx
  rw [hx, chirpletAtom_apply, smul_eq_mul]
  ring

/-- Differentiation under the integral sign with respect to `t` for `chirpletTransform` of a
bounded `C^1` function with bounded continuous derivative. -/
private theorem hasDerivAt_chirpletTransform_bddCont_t {u u' : ℝ → ℂ}
    (hu_deriv : ∀ x : ℝ, HasDerivAt u (u' x) x)
    (hu_cont : Continuous u) (hu_bdd : ∃ M : ℝ, ∀ x : ℝ, ‖u x‖ ≤ M)
    (hu'_cont : Continuous u') (hu'_bdd : ∃ M' : ℝ, ∀ x : ℝ, ‖u' x‖ ≤ M')
    (ψ : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ) :
    HasDerivAt (fun s : ℝ ↦
      chirpletTransform (bddContToTemperedDistribution hu_cont hu_bdd) ψ s ξ lam)
      (chirpletTransform (bddContToTemperedDistribution hu'_cont hu'_bdd) ψ t ξ lam) t := by
  let M := hu_bdd.choose
  have hM : ∀ x : ℝ, ‖u x‖ ≤ M := hu_bdd.choose_spec
  let M' := hu'_bdd.choose
  have hM' : ∀ x : ℝ, ‖u' x‖ ≤ M' := hu'_bdd.choose_spec
  let W₀ : ℝ → ℂ := fun y : ℝ ↦ star (ψ y) *
    Complex.exp (-2 * Real.pi * Complex.I * ξ * y - Real.pi * Complex.I * lam * y ^ 2)
  have hW₀_cont : Continuous W₀ := by
    unfold W₀
    fun_prop
  have hW₀_norm : ∀ y : ℝ, ‖W₀ y‖ = ‖ψ y‖ := by
    intro y
    dsimp only [W₀]
    rw [norm_mul, norm_star, norm_chirpMod_eq_one ξ lam y, mul_one]
  have hrew : (fun s : ℝ ↦
      chirpletTransform (bddContToTemperedDistribution hu_cont hu_bdd) ψ s ξ lam) =
      fun s : ℝ ↦ ∫ y : ℝ, u (y + s) * W₀ y := by
    ext s
    rw [chirpletTransform_bddCont_apply, ← MeasureTheory.integral_add_right_eq_self _ s]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [W₀]
    simp only [Complex.ofReal_add, add_sub_cancel_right, mul_assoc]
  have hrew_rhs :
      chirpletTransform (bddContToTemperedDistribution hu'_cont hu'_bdd) ψ t ξ lam =
        ∫ y : ℝ, u' (y + t) * W₀ y := by
    rw [chirpletTransform_bddCont_apply, ← MeasureTheory.integral_add_right_eq_self _ t]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [W₀]
    simp only [Complex.ofReal_add, add_sub_cancel_right, mul_assoc]
  rw [hrew, hrew_rhs]
  have hint_ψ : Integrable (fun y : ℝ ↦ ‖ψ y‖) volume := (ψ.integrable (μ := volume)).norm
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s y ↦ u (y + s) * W₀ y) (F' := fun s y ↦ u' (y + s) * W₀ y)
    (Filter.univ_mem)
    (Filter.Eventually.of_forall fun s ↦
      ((hu_cont.comp (continuous_id.add continuous_const)).mul hW₀_cont).aestronglyMeasurable)
    (by
      refine (hint_ψ.const_mul (max M 0)).mono'
        (((hu_cont.comp (continuous_id.add continuous_const)).mul hW₀_cont).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y ↦ ?_)
      rw [norm_mul, hW₀_norm]
      exact mul_le_mul_of_nonneg_right ((hM _).trans (le_max_left _ _)) (norm_nonneg _))
    (((hu'_cont.comp (continuous_id.add continuous_const)).mul hW₀_cont).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y s _ ↦ ?_)
    (hint_ψ.const_mul (max M' 0))
    (Filter.Eventually.of_forall fun y s _ ↦ ?_)).2
  · rw [norm_mul, hW₀_norm]
    exact mul_le_mul_of_nonneg_right ((hM' _).trans (le_max_left _ _)) (norm_nonneg _)
  · exact (((hu_deriv (y + s)).scomp s ((hasDerivAt_id s).const_add y)).mul_const
      (W₀ y)).congr_deriv (by simp)

/-- First derivative `f'(x) = (A'(x) + 2π i φ'(x) A(x)) exp(2π i φ(x))` of an `ε`-ICT component. -/
def ictComponentDeriv (A φ : ℝ → ℝ) (x : ℝ) : ℂ :=
  (((deriv A x : ℝ) : ℂ) + 2 * Real.pi * Complex.I * ((deriv φ x : ℝ) : ℂ) * (A x : ℂ)) *
    Complex.exp (2 * Real.pi * Complex.I * φ x)

/-- Pointwise evaluation of `ictComponentDeriv`. -/
@[simp]
theorem ictComponentDeriv_apply (A φ : ℝ → ℝ) (x : ℝ) :
    ictComponentDeriv A φ x =
      (((deriv A x : ℝ) : ℂ) + 2 * Real.pi * Complex.I * ((deriv φ x : ℝ) : ℂ) * (A x : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * φ x) := by
  rw [ictComponentDeriv]

/-- Second derivative
`f''(x) = (A''(x) + 4π i φ'(x) A'(x) + 2π i φ''(x) A(x) - 4π^2 φ'(x)^2 A(x)) exp(2π i φ(x))`
of an `ε`-ICT component. -/
def ictComponentSecondDeriv (A φ : ℝ → ℝ) (x : ℝ) : ℂ :=
  (((iteratedDeriv 2 A x : ℝ) : ℂ) +
    4 * Real.pi * Complex.I * ((deriv φ x : ℝ) : ℂ) * ((deriv A x : ℝ) : ℂ) +
    2 * Real.pi * Complex.I * ((iteratedDeriv 2 φ x : ℝ) : ℂ) * (A x : ℂ) -
    4 * (Real.pi : ℂ) ^ 2 * ((deriv φ x : ℝ) : ℂ) ^ 2 * (A x : ℂ)) *
    Complex.exp (2 * Real.pi * Complex.I * φ x)

/-- Pointwise evaluation of `ictComponentSecondDeriv`. -/
@[simp]
theorem ictComponentSecondDeriv_apply (A φ : ℝ → ℝ) (x : ℝ) :
    ictComponentSecondDeriv A φ x =
      (((iteratedDeriv 2 A x : ℝ) : ℂ) +
        4 * Real.pi * Complex.I * ((deriv φ x : ℝ) : ℂ) * ((deriv A x : ℝ) : ℂ) +
        2 * Real.pi * Complex.I * ((iteratedDeriv 2 φ x : ℝ) : ℂ) * (A x : ℂ) -
        4 * (Real.pi : ℂ) ^ 2 * ((deriv φ x : ℝ) : ℂ) ^ 2 * (A x : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * φ x) := by
  rw [ictComponentSecondDeriv]

private theorem hasDerivAt_ictComponent {ε : ℝ} {A φ : ℝ → ℝ} (hICT : IsEpsICT ε A φ) (x : ℝ) :
    HasDerivAt (ictComponent A φ) (ictComponentDeriv A φ x) x := by
  have hA1 : Differentiable ℝ A := (hICT.contDiff_A.of_le (by norm_num)).differentiable one_ne_zero
  have hφ1 : Differentiable ℝ φ :=
    (hICT.contDiff_phi.of_le (by norm_num)).differentiable one_ne_zero
  have hdA : HasDerivAt (fun y : ℝ ↦ (A y : ℂ)) ((deriv A x : ℝ) : ℂ) x :=
    (hA1 x).hasDerivAt.ofReal_comp
  have hdφ : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * Complex.I * (φ y : ℂ))
      (2 * Real.pi * Complex.I * ((deriv φ x : ℝ) : ℂ)) x :=
    (hφ1 x).hasDerivAt.ofReal_comp.const_mul (2 * Real.pi * Complex.I)
  rw [ictComponent_def]
  refine (hdA.mul hdφ.cexp).congr_deriv ?_
  rw [ictComponentDeriv_apply]
  ring

private theorem hasDerivAt_ictComponentDeriv {ε : ℝ} {A φ : ℝ → ℝ}
    (hICT : IsEpsICT ε A φ) (x : ℝ) :
    HasDerivAt (ictComponentDeriv A φ) (ictComponentSecondDeriv A φ x) x := by
  have hA1 : Differentiable ℝ A := (hICT.contDiff_A.of_le (by norm_num)).differentiable one_ne_zero
  have hφ1 : Differentiable ℝ φ :=
    (hICT.contDiff_phi.of_le (by norm_num)).differentiable one_ne_zero
  have hdA_diff : Differentiable ℝ (deriv A) := hICT.contDiff_A.differentiable_deriv_two
  have hdφ_diff : Differentiable ℝ (deriv φ) :=
    (hICT.contDiff_phi.of_le (m := 2) (by norm_num)).differentiable_deriv_two
  have hdA : HasDerivAt (fun y : ℝ ↦ (A y : ℂ)) ((deriv A x : ℝ) : ℂ) x :=
    (hA1 x).hasDerivAt.ofReal_comp
  have hdA' : HasDerivAt (fun y : ℝ ↦ ((deriv A y : ℝ) : ℂ)) ((iteratedDeriv 2 A x : ℝ) : ℂ) x := by
    have heq : deriv (deriv A) x = iteratedDeriv 2 A x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [← heq]
    exact (hdA_diff x).hasDerivAt.ofReal_comp
  have hdφ' : HasDerivAt (fun y : ℝ ↦ ((deriv φ y : ℝ) : ℂ)) ((iteratedDeriv 2 φ x : ℝ) : ℂ) x := by
    have heq : deriv (deriv φ) x = iteratedDeriv 2 φ x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [← heq]
    exact (hdφ_diff x).hasDerivAt.ofReal_comp
  have hdφ : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * Complex.I * (φ y : ℂ))
      (2 * Real.pi * Complex.I * ((deriv φ x : ℝ) : ℂ)) x :=
    (hφ1 x).hasDerivAt.ofReal_comp.const_mul (2 * Real.pi * Complex.I)
  have hpref : HasDerivAt
      (fun y : ℝ ↦
        ((deriv A y : ℝ) : ℂ) + 2 * Real.pi * Complex.I * ((deriv φ y : ℝ) : ℂ) * (A y : ℂ))
      (((iteratedDeriv 2 A x : ℝ) : ℂ) +
        2 * Real.pi * Complex.I *
          (((iteratedDeriv 2 φ x : ℝ) : ℂ) * (A x : ℂ) +
            ((deriv φ x : ℝ) : ℂ) * ((deriv A x : ℝ) : ℂ))) x := by
    refine (hdA'.add ((hdφ'.mul hdA).const_mul (2 * Real.pi * Complex.I))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  refine ((hpref.mul hdφ.cexp).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
  · rw [ictComponentDeriv_apply]; rfl
  · rw [ictComponentSecondDeriv_apply]
    have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
    calc (((iteratedDeriv 2 A x : ℝ) : ℂ) +
            2 * Real.pi * Complex.I *
              (((iteratedDeriv 2 φ x : ℝ) : ℂ) * (A x : ℂ) +
                ((deriv φ x : ℝ) : ℂ) * ((deriv A x : ℝ) : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I * φ x) +
        (((deriv A x : ℝ) : ℂ) + 2 * Real.pi * Complex.I * ((deriv φ x : ℝ) : ℂ) * (A x : ℂ)) *
          (Complex.exp (2 * Real.pi * Complex.I * φ x) *
            (2 * Real.pi * Complex.I * ((deriv φ x : ℝ) : ℂ)))
        = (((iteratedDeriv 2 A x : ℝ) : ℂ) +
            4 * Real.pi * Complex.I * ((deriv φ x : ℝ) : ℂ) * ((deriv A x : ℝ) : ℂ) +
            2 * Real.pi * Complex.I * ((iteratedDeriv 2 φ x : ℝ) : ℂ) * (A x : ℂ) +
            4 * (Real.pi : ℂ) ^ 2 * Complex.I ^ 2 * ((deriv φ x : ℝ) : ℂ) ^ 2 * (A x : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * φ x) := by ring
      _ = _ := by rw [hI2]; ring

/-- Continuity of `ictComponentDeriv A φ` for an `ε`-ICT component. -/
theorem continuous_ictComponentDeriv {ε : ℝ} {A φ : ℝ → ℝ} (hICT : IsEpsICT ε A φ) :
    Continuous (ictComponentDeriv A φ) := by
  have hdA : Continuous (deriv A) := hICT.contDiff_A.continuous_deriv (by norm_num)
  have hdφ : Continuous (deriv φ) := hICT.contDiff_phi.continuous_deriv (by norm_num)
  have hA : Continuous A := hICT.contDiff_A.continuous
  have hφ : Continuous φ := hICT.contDiff_phi.continuous
  unfold ictComponentDeriv
  fun_prop

/-- Uniform boundedness of `ictComponentDeriv A φ` for an `ε`-ICT component. -/
theorem bdd_ictComponentDeriv {ε : ℝ} {A φ : ℝ → ℝ} (hICT : IsEpsICT ε A φ) :
    ∃ M : ℝ, ∀ x : ℝ, ‖ictComponentDeriv A φ x‖ ≤ M := by
  rcases hICT.bdd_deriv_A with ⟨M_A', hM_A'⟩
  rcases hICT.bdd_deriv_phi with ⟨M_φ', hM_φ'⟩
  rcases hICT.bdd_A with ⟨M_A, hM_A⟩
  have hM_A'_nn : 0 ≤ M_A' := (abs_nonneg _).trans (hM_A' 0)
  have hM_φ'_nn : 0 ≤ M_φ' := (abs_nonneg _).trans (hM_φ' 0)
  have hM_A_nn : 0 ≤ M_A := (abs_nonneg _).trans (hM_A 0)
  refine ⟨M_A' + 2 * Real.pi * M_φ' * M_A, fun x ↦ ?_⟩
  rw [ictComponentDeriv, norm_mul, norm_exp_two_pi_I_mul_real, mul_one]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Real.norm_eq_abs]
  have hprod : 2 * Real.pi * |deriv φ x| * |A x| ≤ 2 * Real.pi * M_φ' * M_A := by
    have h1 := hM_φ' x
    have h2 := hM_A x
    gcongr
  linarith [hM_A' x]

/-- Continuity of `ictComponentSecondDeriv A φ` for an `ε`-ICT component. -/
theorem continuous_ictComponentSecondDeriv {ε : ℝ} {A φ : ℝ → ℝ}
    (hICT : IsEpsICT ε A φ) : Continuous (ictComponentSecondDeriv A φ) := by
  have hdA : Continuous (deriv A) := hICT.contDiff_A.continuous_deriv (by norm_num)
  have hd2A : Continuous (iteratedDeriv 2 A) :=
    hICT.contDiff_A.continuous_iteratedDeriv (m := 2) le_rfl
  have hdφ : Continuous (deriv φ) := hICT.contDiff_phi.continuous_deriv (by norm_num)
  have hd2φ : Continuous (iteratedDeriv 2 φ) :=
    hICT.contDiff_phi.continuous_iteratedDeriv (m := 2) (by norm_num)
  have hA : Continuous A := hICT.contDiff_A.continuous
  have hφ : Continuous φ := hICT.contDiff_phi.continuous
  unfold ictComponentSecondDeriv
  fun_prop

/-- Uniform boundedness of `ictComponentSecondDeriv A φ` for an `ε`-ICT component. -/
theorem bdd_ictComponentSecondDeriv {ε : ℝ} {A φ : ℝ → ℝ} (hICT : IsEpsICT ε A φ) :
    ∃ M : ℝ, ∀ x : ℝ, ‖ictComponentSecondDeriv A φ x‖ ≤ M := by
  rcases hICT.bdd_iteratedDeriv_two_A with ⟨M_A'', hM_A''⟩
  rcases hICT.bdd_deriv_A with ⟨M_A', hM_A'⟩
  rcases hICT.bdd_deriv_phi with ⟨M_φ', hM_φ'⟩
  rcases hICT.bdd_iteratedDeriv_two_phi with ⟨M_φ'', hM_φ''⟩
  rcases hICT.bdd_A with ⟨M_A, hM_A⟩
  have hM_φ'_nn : 0 ≤ M_φ' := (abs_nonneg _).trans (hM_φ' 0)
  have hM_A'_nn : 0 ≤ M_A' := (abs_nonneg _).trans (hM_A' 0)
  have hM_φ''_nn : 0 ≤ M_φ'' := (abs_nonneg _).trans (hM_φ'' 0)
  have hM_A_nn : 0 ≤ M_A := (abs_nonneg _).trans (hM_A 0)
  refine ⟨M_A'' + 4 * Real.pi * M_φ' * M_A' + 2 * Real.pi * M_φ'' * M_A +
      4 * Real.pi ^ 2 * M_φ' ^ 2 * M_A, fun x ↦ ?_⟩
  rw [ictComponentSecondDeriv, norm_mul, norm_exp_two_pi_I_mul_real, mul_one]
  have htri : ‖((iteratedDeriv 2 A x : ℝ) : ℂ) +
      4 * Real.pi * Complex.I * ((deriv φ x : ℝ) : ℂ) * ((deriv A x : ℝ) : ℂ) +
      2 * Real.pi * Complex.I * ((iteratedDeriv 2 φ x : ℝ) : ℂ) * (A x : ℂ) -
      4 * (Real.pi : ℂ) ^ 2 * ((deriv φ x : ℝ) : ℂ) ^ 2 * (A x : ℂ)‖ ≤
      ‖((iteratedDeriv 2 A x : ℝ) : ℂ)‖ +
      ‖4 * Real.pi * Complex.I * ((deriv φ x : ℝ) : ℂ) * ((deriv A x : ℝ) : ℂ)‖ +
      ‖2 * Real.pi * Complex.I * ((iteratedDeriv 2 φ x : ℝ) : ℂ) * (A x : ℂ)‖ +
      ‖4 * (Real.pi : ℂ) ^ 2 * ((deriv φ x : ℝ) : ℂ) ^ 2 * (A x : ℂ)‖ := by
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  have hn0 : ‖((iteratedDeriv 2 A x : ℝ) : ℂ)‖ ≤ M_A'' := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hM_A'' x
  have hn1 : ‖4 * Real.pi * Complex.I * ((deriv φ x : ℝ) : ℂ) * ((deriv A x : ℝ) : ℂ)‖ ≤
      4 * Real.pi * M_φ' * M_A' := by
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Real.norm_eq_abs]
    have h1 := hM_φ' x
    have h2 := hM_A' x
    gcongr
  have hn2 : ‖2 * Real.pi * Complex.I * ((iteratedDeriv 2 φ x : ℝ) : ℂ) * (A x : ℂ)‖ ≤
      2 * Real.pi * M_φ'' * M_A := by
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Real.norm_eq_abs]
    have h1 := hM_φ'' x
    have h2 := hM_A x
    gcongr
  have hn3 : ‖4 * (Real.pi : ℂ) ^ 2 * ((deriv φ x : ℝ) : ℂ) ^ 2 * (A x : ℂ)‖ ≤
      4 * Real.pi ^ 2 * M_φ' ^ 2 * M_A := by
    simp only [norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
    have h1 : |deriv φ x| ^ 2 ≤ M_φ' ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (hM_φ' x) 2
    have h2 := hM_A x
    gcongr
  linarith

/-- First time derivative of `chirpletTransform (ictComponentDistribution hICT) ψ t ξ lam`. -/
theorem hasDerivAt_chirpletTransform_ictComponent_t {ε : ℝ} {A φ : ℝ → ℝ}
    (hICT : IsEpsICT ε A φ) (ψ : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ) :
    HasDerivAt (fun s : ℝ ↦ chirpletTransform (ictComponentDistribution hICT) ψ s ξ lam)
      (∫ x : ℝ, ictComponentDeriv A φ x * star (ψ (x - t)) *
        Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
          Real.pi * Complex.I * lam * (x - t) ^ 2)) t := by
  have hbnd : ∃ M : ℝ, ∀ x : ℝ, ‖ictComponent A φ x‖ ≤ M := by
    rcases hICT.bdd_A with ⟨M_A, hM_A⟩
    refine ⟨M_A, fun x ↦ ?_⟩
    rw [norm_ictComponent_of_pos (hICT.A_pos x)]
    exact (le_abs_self _).trans (hM_A x)
  have heq : (fun s : ℝ ↦ chirpletTransform (ictComponentDistribution hICT) ψ s ξ lam) =
      fun s : ℝ ↦
        chirpletTransform (bddContToTemperedDistribution (continuous_ictComponent hICT) hbnd)
          ψ s ξ lam := by
    ext s
    rw [chirpletTransform_ictComponentDistribution_apply, chirpletTransform_bddCont_apply]
  rw [heq, ← chirpletTransform_bddCont_apply (continuous_ictComponentDeriv hICT)
    (bdd_ictComponentDeriv hICT)]
  exact hasDerivAt_chirpletTransform_bddCont_t (hasDerivAt_ictComponent hICT)
    (continuous_ictComponent hICT) hbnd (continuous_ictComponentDeriv hICT)
    (bdd_ictComponentDeriv hICT) ψ t ξ lam

/-- Differentiability and derivative value of the first time derivative of
`chirpletTransform (ictComponentDistribution hICT) g`. -/
theorem hasDerivAt_deriv_t_chirpletTransform_ictComponent {ε : ℝ} {A φ : ℝ → ℝ}
    (hICT : IsEpsICT ε A φ) (g : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ) :
    HasDerivAt (fun s : ℝ ↦
        deriv (fun u : ℝ ↦ chirpletTransform (ictComponentDistribution hICT) g u ξ lam) s)
      (∫ x : ℝ, ictComponentSecondDeriv A φ x * star (g (x - t)) *
        Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
          Real.pi * Complex.I * lam * (x - t) ^ 2)) t := by
  have hfun : (fun s : ℝ ↦
        deriv (fun u : ℝ ↦ chirpletTransform (ictComponentDistribution hICT) g u ξ lam) s) =
      fun s : ℝ ↦
        chirpletTransform
          (bddContToTemperedDistribution (continuous_ictComponentDeriv hICT)
            (bdd_ictComponentDeriv hICT)) g s ξ lam := by
    ext s
    rw [(hasDerivAt_chirpletTransform_ictComponent_t hICT g s ξ lam).deriv,
      chirpletTransform_bddCont_apply]
  rw [hfun, ← chirpletTransform_bddCont_apply (continuous_ictComponentSecondDeriv hICT)
    (bdd_ictComponentSecondDeriv hICT)]
  exact hasDerivAt_chirpletTransform_bddCont_t (hasDerivAt_ictComponentDeriv hICT)
    (continuous_ictComponentDeriv hICT) (bdd_ictComponentDeriv hICT)
    (continuous_ictComponentSecondDeriv hICT) (bdd_ictComponentSecondDeriv hICT)
    g t ξ lam

/-- Second time derivative of `chirpletTransform (ictComponentDistribution hICT) g t ξ lam`. -/
theorem iteratedDeriv_two_chirpletTransform_ictComponent_t {ε : ℝ} {A φ : ℝ → ℝ}
    (hICT : IsEpsICT ε A φ) (g : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ chirpletTransform (ictComponentDistribution hICT) g s ξ lam) t =
      ∫ x : ℝ, ictComponentSecondDeriv A φ x * star (g (x - t)) *
        Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
          Real.pi * Complex.I * lam * (x - t) ^ 2) := by
  rw [iteratedDeriv_succ', iteratedDeriv_one]
  exact (hasDerivAt_deriv_t_chirpletTransform_ictComponent hICT g t ξ lam).deriv

/-! ### Appendix Lemma 3: First time-derivative approximation on $Z_k$ -/

/-- The first-order derivative approximation bound `B_{k, 1}(t)` (`arxiv.tex:1285-1286`). -/
def ictBoundB1 {K : ℕ} (g : 𝓢(ℝ, ℂ)) (G : Fin 3 → ℝ) (A φ : Fin K → ℝ → ℝ)
    (k : Fin K) (t : ℝ) : ℝ :=
  (∑ j : Fin K, supNormReal (deriv (φ j)) *
      (windowMoment g 0 + Real.pi * supNormReal (A j) * windowMoment g 2)) +
    2 * Real.pi * ∑ l ∈ Finset.univ.erase k,
      (deriv (φ l) t * ictErrorE g G (A l) (φ l) 0 t +
        |iteratedDeriv 2 (φ l) t| * ictErrorE g G (A l) (φ l) 1 t) +
    2 * Real.pi *
      (deriv (φ k) t * ∑ l ∈ Finset.univ.erase k, ictErrorE g G (A l) (φ l) 0 t +
        |iteratedDeriv 2 (φ k) t| * ∑ l ∈ Finset.univ.erase k, ictErrorE g G (A l) (φ l) 1 t)

/-- Definitional equation for `ictBoundB1`. -/
theorem ictBoundB1_def {K : ℕ} (g : 𝓢(ℝ, ℂ)) (G : Fin 3 → ℝ) (A φ : Fin K → ℝ → ℝ)
    (k : Fin K) (t : ℝ) :
    ictBoundB1 g G A φ k t =
      (∑ j : Fin K, supNormReal (deriv (φ j)) *
          (windowMoment g 0 + Real.pi * supNormReal (A j) * windowMoment g 2)) +
        2 * Real.pi * ∑ l ∈ Finset.univ.erase k,
          (deriv (φ l) t * ictErrorE g G (A l) (φ l) 0 t +
            |iteratedDeriv 2 (φ l) t| * ictErrorE g G (A l) (φ l) 1 t) +
        2 * Real.pi *
          (deriv (φ k) t * ∑ l ∈ Finset.univ.erase k, ictErrorE g G (A l) (φ l) 0 t +
            |iteratedDeriv 2 (φ k) t| *
              ∑ l ∈ Finset.univ.erase k, ictErrorE g G (A l) (φ l) 1 t) := by
  rw [ictBoundB1]

/-- Nonnegativity of `ictBoundB1`. -/
theorem ictBoundB1_nonneg {K : ℕ} {ε Δ : ℝ} {A φ : Fin K → ℝ → ℝ}
    (hWS : IsWellSeparatedICTSuperposition ε Δ A φ) {g : 𝓢(ℝ, ℂ)} {G : Fin 3 → ℝ}
    (hG : HasWindowDecay g G) (k : Fin K) (t : ℝ) :
    0 ≤ ictBoundB1 g G A φ k t := by
  rw [ictBoundB1_def]
  have hs1 : 0 ≤ ∑ j : Fin K, supNormReal (deriv (φ j)) *
      (windowMoment g 0 + Real.pi * supNormReal (A j) * windowMoment g 2) := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have h1 := supNormReal_nonneg (deriv (φ j))
    have h2 := windowMoment_nonneg g 0
    have h3 := supNormReal_nonneg (A j)
    have h4 := windowMoment_nonneg g 2
    positivity
  have hs2 : 0 ≤ ∑ l ∈ Finset.univ.erase k,
      (deriv (φ l) t * ictErrorE g G (A l) (φ l) 0 t +
        |iteratedDeriv 2 (φ l) t| * ictErrorE g G (A l) (φ l) 1 t) := by
    refine Finset.sum_nonneg fun l _ ↦ ?_
    have h1 := ((hWS.ict l).deriv_phi_pos t).le
    have h2 := ictErrorE_nonneg (hWS.ict l) hG 0 t
    have h3 := ictErrorE_nonneg (hWS.ict l) hG 1 t
    positivity
  have hs3 : 0 ≤ ∑ l ∈ Finset.univ.erase k, ictErrorE g G (A l) (φ l) 0 t :=
    Finset.sum_nonneg fun l _ ↦ ictErrorE_nonneg (hWS.ict l) hG 0 t
  have hs4 : 0 ≤ ∑ l ∈ Finset.univ.erase k, ictErrorE g G (A l) (φ l) 1 t :=
    Finset.sum_nonneg fun l _ ↦ ictErrorE_nonneg (hWS.ict l) hG 1 t
  have hk1 := ((hWS.ict k).deriv_phi_pos t).le
  positivity

/-- Uniform upper bound on `ictBoundB1 g G A φ k t` independent of `t`. -/
theorem ictBoundB1_bdd {K : ℕ} {ε Δ : ℝ} {A φ : Fin K → ℝ → ℝ}
    (hWS : IsWellSeparatedICTSuperposition ε Δ A φ) {g : 𝓢(ℝ, ℂ)} {G : Fin 3 → ℝ}
    (hG : HasWindowDecay g G) (k : Fin K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ictBoundB1 g G A φ k t ≤ M := by
  choose ME0 hME0_nn hME0 using fun l : Fin K ↦ ictErrorE_bdd (hWS.ict l) hG 0
  choose ME1 hME1_nn hME1 using fun l : Fin K ↦ ictErrorE_bdd (hWS.ict l) hG 1
  choose Mφ2 hMφ2 using fun l : Fin K ↦ (hWS.ict l).bdd_iteratedDeriv_two_phi
  let M : ℝ :=
    (∑ j : Fin K, supNormReal (deriv (φ j)) *
        (windowMoment g 0 + Real.pi * supNormReal (A j) * windowMoment g 2)) +
      2 * Real.pi * ∑ l ∈ Finset.univ.erase k,
        (supNormReal (deriv (φ l)) * ME0 l + max (Mφ2 l) 0 * ME1 l) +
      2 * Real.pi *
        (supNormReal (deriv (φ k)) * ∑ l ∈ Finset.univ.erase k, ME0 l +
          max (Mφ2 k) 0 * ∑ l ∈ Finset.univ.erase k, ME1 l)
  refine ⟨M, ?_, fun t ↦ ?_⟩
  · have hs1 : 0 ≤ ∑ j : Fin K, supNormReal (deriv (φ j)) *
        (windowMoment g 0 + Real.pi * supNormReal (A j) * windowMoment g 2) := by
      refine Finset.sum_nonneg fun j _ ↦ ?_
      have h1 := supNormReal_nonneg (deriv (φ j))
      have h2 := windowMoment_nonneg g 0
      have h3 := supNormReal_nonneg (A j)
      have h4 := windowMoment_nonneg g 2
      positivity
    have hs2 : 0 ≤ ∑ l ∈ Finset.univ.erase k,
        (supNormReal (deriv (φ l)) * ME0 l + max (Mφ2 l) 0 * ME1 l) := by
      refine Finset.sum_nonneg fun l _ ↦ ?_
      have h1 := supNormReal_nonneg (deriv (φ l))
      have h2 := hME0_nn l
      have h3 := hME1_nn l
      positivity
    have hs3 : 0 ≤ ∑ l ∈ Finset.univ.erase k, ME0 l :=
      Finset.sum_nonneg fun l _ ↦ hME0_nn l
    have hs4 : 0 ≤ ∑ l ∈ Finset.univ.erase k, ME1 l :=
      Finset.sum_nonneg fun l _ ↦ hME1_nn l
    have hk1 := supNormReal_nonneg (deriv (φ k))
    positivity
  · rw [ictBoundB1_def]
    have hsum1 : ∑ l ∈ Finset.univ.erase k,
        (deriv (φ l) t * ictErrorE g G (A l) (φ l) 0 t +
          |iteratedDeriv 2 (φ l) t| * ictErrorE g G (A l) (φ l) 1 t) ≤
        ∑ l ∈ Finset.univ.erase k,
          (supNormReal (deriv (φ l)) * ME0 l + max (Mφ2 l) 0 * ME1 l) := by
      refine Finset.sum_le_sum fun l _ ↦ ?_
      have hφl : deriv (φ l) t ≤ supNormReal (deriv (φ l)) :=
        (le_abs_self _).trans (abs_le_supNormReal (hWS.ict l).bdd_deriv_phi t)
      have hφ2l : |iteratedDeriv 2 (φ l) t| ≤ max (Mφ2 l) 0 :=
        (hMφ2 l t).trans (le_max_left _ _)
      have he0 := hME0 l t
      have he1 := hME1 l t
      have he0_nn := ictErrorE_nonneg (hWS.ict l) hG 0 t
      have he1_nn := ictErrorE_nonneg (hWS.ict l) hG 1 t
      have hφl_nn := ((hWS.ict l).deriv_phi_pos t).le
      exact add_le_add (mul_le_mul hφl he0 he0_nn (supNormReal_nonneg _))
        (mul_le_mul hφ2l he1 he1_nn (le_max_right _ _))
    have hsum0 : ∑ l ∈ Finset.univ.erase k, ictErrorE g G (A l) (φ l) 0 t ≤
        ∑ l ∈ Finset.univ.erase k, ME0 l :=
      Finset.sum_le_sum fun l _ ↦ hME0 l t
    have hsum1' : ∑ l ∈ Finset.univ.erase k, ictErrorE g G (A l) (φ l) 1 t ≤
        ∑ l ∈ Finset.univ.erase k, ME1 l :=
      Finset.sum_le_sum fun l _ ↦ hME1 l t
    have hφk : deriv (φ k) t ≤ supNormReal (deriv (φ k)) :=
      (le_abs_self _).trans (abs_le_supNormReal (hWS.ict k).bdd_deriv_phi t)
    have hφ2k : |iteratedDeriv 2 (φ k) t| ≤ max (Mφ2 k) 0 :=
      (hMφ2 k t).trans (le_max_left _ _)
    have hs0_nn : 0 ≤ ∑ l ∈ Finset.univ.erase k, ictErrorE g G (A l) (φ l) 0 t :=
      Finset.sum_nonneg fun l _ ↦ ictErrorE_nonneg (hWS.ict l) hG 0 t
    have hs1_nn : 0 ≤ ∑ l ∈ Finset.univ.erase k, ictErrorE g G (A l) (φ l) 1 t :=
      Finset.sum_nonneg fun l _ ↦ ictErrorE_nonneg (hWS.ict l) hG 1 t
    have hφk_nn := ((hWS.ict k).deriv_phi_pos t).le
    have hmul0 : deriv (φ k) t * ∑ l ∈ Finset.univ.erase k, ictErrorE g G (A l) (φ l) 0 t ≤
        supNormReal (deriv (φ k)) * ∑ l ∈ Finset.univ.erase k, ME0 l :=
      mul_le_mul hφk hsum0 hs0_nn (supNormReal_nonneg _)
    have hmul1 : |iteratedDeriv 2 (φ k) t| *
        ∑ l ∈ Finset.univ.erase k, ictErrorE g G (A l) (φ l) 1 t ≤
        max (Mφ2 k) 0 * ∑ l ∈ Finset.univ.erase k, ME1 l :=
      mul_le_mul hφ2k hsum1' hs1_nn (le_max_right _ _)
    have h2pi1 : 2 * Real.pi * ∑ l ∈ Finset.univ.erase k,
        (deriv (φ l) t * ictErrorE g G (A l) (φ l) 0 t +
          |iteratedDeriv 2 (φ l) t| * ictErrorE g G (A l) (φ l) 1 t) ≤
        2 * Real.pi * ∑ l ∈ Finset.univ.erase k,
          (supNormReal (deriv (φ l)) * ME0 l + max (Mφ2 l) 0 * ME1 l) :=
      mul_le_mul_of_nonneg_left hsum1 (by positivity)
    have h2pi2 : 2 * Real.pi *
        (deriv (φ k) t * ∑ l ∈ Finset.univ.erase k, ictErrorE g G (A l) (φ l) 0 t +
          |iteratedDeriv 2 (φ k) t| *
            ∑ l ∈ Finset.univ.erase k, ictErrorE g G (A l) (φ l) 1 t) ≤
        2 * Real.pi *
          (supNormReal (deriv (φ k)) * ∑ l ∈ Finset.univ.erase k, ME0 l +
            max (Mφ2 k) 0 * ∑ l ∈ Finset.univ.erase k, ME1 l) :=
      mul_le_mul_of_nonneg_left (add_le_add hmul0 hmul1) (by positivity)
    dsimp only [M]
    linarith

/-- Component-wise first-order time-derivative remainder estimate for `m = 0, 1`:
`‖∂_t T_{f_j}^{(x^m g)} - 2π i (φ_j'(t) T_{f_j}^{(x^m g)} + φ_j''(t) T_{f_j}^{(x^{m+1} g)})‖`
`≤ ε * ‖φ_j'‖_{L^∞} * (I_m + π ‖A_j‖_{L^∞} I_{m+2})`. -/
theorem norm_deriv_t_component_approx {ε : ℝ} {A φ : ℝ → ℝ} (hICT : IsEpsICT ε A φ)
    (g : 𝓢(ℝ, ℂ)) (m : ℕ) (t ξ lam : ℝ) :
    ‖deriv (fun s : ℝ ↦
        chirpletTransform (ictComponentDistribution hICT) (ictMulXSchwartz m g) s ξ lam) t -
      2 * Real.pi * Complex.I *
        (((deriv φ t : ℝ) : ℂ) *
            chirpletTransform (ictComponentDistribution hICT) (ictMulXSchwartz m g) t ξ lam +
          ((iteratedDeriv 2 φ t : ℝ) : ℂ) *
            chirpletTransform (ictComponentDistribution hICT)
              (ictMulXSchwartz (m + 1) g) t ξ lam)‖ ≤
      ε * supNormReal (deriv φ) *
        (windowMoment g m + Real.pi * supNormReal A * windowMoment g (m + 2)) := by
  rw [(hasDerivAt_chirpletTransform_ictComponent_t hICT (ictMulXSchwartz m g) t ξ lam).deriv,
    chirpletTransform_ictComponentDistribution_apply,
    chirpletTransform_ictComponentDistribution_apply]
  have hA_cont : Continuous A := hICT.contDiff_A.continuous
  have hφ_cont : Continuous φ := hICT.contDiff_phi.continuous
  have hφ3 : ContDiff ℝ (2 + 1) φ := by
    rw [show (2 + 1 : WithTop ℕ∞) = 3 by norm_num]
    exact hICT.contDiff_phi
  have hdφ : ContDiff ℝ 2 (deriv φ) := hφ3.deriv'
  have hdφ_cont : Continuous (deriv φ) := hdφ.continuous
  have hdA_cont : Continuous (deriv A) := hICT.contDiff_A.continuous_deriv (by norm_num)
  let H : ℝ → ℂ := fun x : ℝ ↦
    (((deriv A x : ℝ) : ℂ) + 2 * Real.pi * Complex.I *
      ((deriv φ x - deriv φ t - iteratedDeriv 2 φ t * (x - t) : ℝ) : ℂ) * (A x : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * φ x)
  have hH_cont : Continuous H := by
    unfold H
    fun_prop
  have hH_bnd : ∀ x : ℝ,
      ‖H x‖ ≤ (ε * supNormReal (deriv φ)) * |x - t| ^ 0 +
        (ε * Real.pi * supNormReal (deriv φ) * supNormReal A) * |x - t| ^ 2 := by
    intro x
    dsimp only [H]
    rw [norm_mul]
    rw [norm_exp_two_pi_I_mul_real, mul_one, pow_zero, mul_one]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Complex.norm_real, Real.norm_eq_abs]
      exact (hICT.abs_deriv_A_le x).trans (mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (abs_le_supNormReal hICT.bdd_deriv_phi x)) hICT.eps_pos.le)
    · simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Real.norm_eq_abs,
        Real.norm_of_nonneg (hICT.A_pos x).le]
      have hdφ3 : ∀ y : ℝ, |iteratedDeriv 2 (deriv φ) y| ≤ ε * supNormReal (deriv φ) := by
        intro y
        rw [← iteratedDeriv_succ']
        exact (hICT.abs_iteratedDeriv_three_phi_le y).trans (mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (abs_le_supNormReal hICT.bdd_deriv_phi y)) hICT.eps_pos.le)
      have htay := abs_sub_sub_deriv_mul_le hdφ hdφ3 t x
      have heq_d2 : deriv (deriv φ) t = iteratedDeriv 2 φ t := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [heq_d2] at htay
      have hAx : A x ≤ supNormReal A := (le_abs_self _).trans (abs_le_supNormReal hICT.bdd_A x)
      calc 2 * Real.pi * |deriv φ x - deriv φ t - iteratedDeriv 2 φ t * (x - t)| * A x
          ≤ 2 * Real.pi * (ε * supNormReal (deriv φ) / 2 * |x - t| ^ 2) * supNormReal A := by
            have hnn1 : 0 ≤ ε * supNormReal (deriv φ) / 2 * |x - t| ^ 2 := by
              have h1 := hICT.eps_pos.le
              have h2 := supNormReal_nonneg (deriv φ)
              positivity
            have h2 := mul_le_mul_of_nonneg_left htay (by positivity : 0 ≤ 2 * Real.pi)
            exact mul_le_mul h2 hAx (hICT.A_pos x).le (by positivity)
        _ = ε * Real.pi * supNormReal (deriv φ) * supNormReal A * |x - t| ^ 2 := by ring
  let H₁ : ℝ → ℂ := fun x : ℝ ↦
    ((deriv A x : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * φ x)
  let H₂ : ℝ → ℂ := fun x : ℝ ↦
    2 * Real.pi * Complex.I *
      ((deriv φ x - deriv φ t - iteratedDeriv 2 φ t * (x - t) : ℝ) : ℂ) * (A x : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * φ x)
  have hH₁_cont : Continuous H₁ := by unfold H₁; fun_prop
  have hH₂_cont : Continuous H₂ := by unfold H₂; fun_prop
  have hH₁_bnd : ∀ x : ℝ, ‖H₁ x‖ ≤ (ε * supNormReal (deriv φ)) * |x - t| ^ 0 := by
    intro x
    dsimp only [H₁]
    rw [norm_mul]
    rw [norm_exp_two_pi_I_mul_real, mul_one, pow_zero, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact (hICT.abs_deriv_A_le x).trans (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (abs_le_supNormReal hICT.bdd_deriv_phi x)) hICT.eps_pos.le)
  have hH₂_bnd : ∀ x : ℝ,
      ‖H₂ x‖ ≤ (ε * Real.pi * supNormReal (deriv φ) * supNormReal A) * |x - t| ^ 2 := by
    intro x
    dsimp only [H₂]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_exp_two_pi_I_mul_real, mul_one]
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Real.norm_eq_abs,
      Real.norm_of_nonneg (hICT.A_pos x).le]
    have hdφ3 : ∀ y : ℝ, |iteratedDeriv 2 (deriv φ) y| ≤ ε * supNormReal (deriv φ) := by
      intro y
      rw [← iteratedDeriv_succ']
      exact (hICT.abs_iteratedDeriv_three_phi_le y).trans (mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (abs_le_supNormReal hICT.bdd_deriv_phi y)) hICT.eps_pos.le)
    have htay := abs_sub_sub_deriv_mul_le hdφ hdφ3 t x
    have heq_d2 : deriv (deriv φ) t = iteratedDeriv 2 φ t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [heq_d2] at htay
    have hAx : A x ≤ supNormReal A := (le_abs_self _).trans (abs_le_supNormReal hICT.bdd_A x)
    calc 2 * Real.pi * |deriv φ x - deriv φ t - iteratedDeriv 2 φ t * (x - t)| * A x
        ≤ 2 * Real.pi * (ε * supNormReal (deriv φ) / 2 * |x - t| ^ 2) * supNormReal A := by
          have hnn1 : 0 ≤ ε * supNormReal (deriv φ) / 2 * |x - t| ^ 2 := by
            have h1 := hICT.eps_pos.le
            have h2 := supNormReal_nonneg (deriv φ)
            positivity
          have h2 := mul_le_mul_of_nonneg_left htay (by positivity : 0 ≤ 2 * Real.pi)
          exact mul_le_mul h2 hAx (hICT.A_pos x).le (by positivity)
      _ = ε * Real.pi * supNormReal (deriv φ) * supNormReal A * |x - t| ^ 2 := by ring
  let W : ℝ → ℂ := fun x : ℝ ↦ star (ictMulXSchwartz m g (x - t)) *
    Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
      Real.pi * Complex.I * lam * (x - t) ^ 2)
  have hm0 : ictMulXSchwartz 0 (ictMulXSchwartz m g) = ictMulXSchwartz m g := by
    ext x; simp [ictMulXSchwartz_apply]
  have hm1 : ictMulXSchwartz 0 (ictMulXSchwartz (m + 1) g) = ictMulXSchwartz (m + 1) g := by
    ext x; simp [ictMulXSchwartz_apply]
  have hint0 : Integrable (fun x : ℝ ↦
      ictComponentDeriv A φ x * star (ictMulXSchwartz m g (x - t)) *
        Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
          Real.pi * Complex.I * lam * (x - t) ^ 2)) volume := by
    have h := integrable_mul_chirpWindow_of_bound (continuous_ictComponentDeriv hICT)
      t (fun x ↦ by
        rw [pow_zero, mul_one]
        exact (bdd_ictComponentDeriv hICT).choose_spec x) (ictMulXSchwartz m g) 0 ξ lam
    rwa [hm0] at h
  have hint_a : Integrable (fun x : ℝ ↦
      ictComponent A φ x * star (ictMulXSchwartz m g (x - t)) *
        Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
          Real.pi * Complex.I * lam * (x - t) ^ 2)) volume := by
    rcases hICT.bdd_A with ⟨M_A, hM_A⟩
    have h := integrable_mul_chirpWindow_of_bound (continuous_ictComponent hICT) t
      (fun x ↦ by
        rw [norm_ictComponent_of_pos (hICT.A_pos x), pow_zero, mul_one]
        exact (le_abs_self _).trans (hM_A x)) (ictMulXSchwartz m g) 0 ξ lam
    rwa [hm0] at h
  have hint_b : Integrable (fun x : ℝ ↦
      ictComponent A φ x * star (ictMulXSchwartz (m + 1) g (x - t)) *
        Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
          Real.pi * Complex.I * lam * (x - t) ^ 2)) volume := by
    rcases hICT.bdd_A with ⟨M_A, hM_A⟩
    have h := integrable_mul_chirpWindow_of_bound (continuous_ictComponent hICT) t
      (fun x ↦ by
        rw [norm_ictComponent_of_pos (hICT.A_pos x), pow_zero, mul_one]
        exact (le_abs_self _).trans (hM_A x)) (ictMulXSchwartz (m + 1) g) 0 ξ lam
    rwa [hm1] at h
  have hint_H₁ : Integrable (fun x : ℝ ↦ H₁ x * W x) volume := by
    dsimp only [W]; simp_rw [← mul_assoc]
    exact integrable_mul_chirpWindow_of_bound hH₁_cont t hH₁_bnd g m ξ lam
  have hint_H₂ : Integrable (fun x : ℝ ↦ H₂ x * W x) volume := by
    dsimp only [W]; simp_rw [← mul_assoc]
    exact integrable_mul_chirpWindow_of_bound hH₂_cont t hH₂_bnd g m ξ lam
  have hdiff_eq :
      (∫ x : ℝ, ictComponentDeriv A φ x * star (ictMulXSchwartz m g (x - t)) *
          Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
            Real.pi * Complex.I * lam * (x - t) ^ 2)) -
        2 * Real.pi * Complex.I *
          (((deriv φ t : ℝ) : ℂ) *
              (∫ x : ℝ, ictComponent A φ x * star (ictMulXSchwartz m g (x - t)) *
                Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
                  Real.pi * Complex.I * lam * (x - t) ^ 2)) +
            ((iteratedDeriv 2 φ t : ℝ) : ℂ) *
              (∫ x : ℝ, ictComponent A φ x * star (ictMulXSchwartz (m + 1) g (x - t)) *
                Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
                  Real.pi * Complex.I * lam * (x - t) ^ 2))) =
      (∫ x : ℝ, H₁ x * W x) + (∫ x : ℝ, H₂ x * W x) := by
    have hlin : 2 * Real.pi * Complex.I *
          (((deriv φ t : ℝ) : ℂ) *
              (∫ x : ℝ, ictComponent A φ x * star (ictMulXSchwartz m g (x - t)) *
                Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
                  Real.pi * Complex.I * lam * (x - t) ^ 2)) +
            ((iteratedDeriv 2 φ t : ℝ) : ℂ) *
              (∫ x : ℝ, ictComponent A φ x * star (ictMulXSchwartz (m + 1) g (x - t)) *
                Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
                  Real.pi * Complex.I * lam * (x - t) ^ 2))) =
        ∫ x : ℝ, 2 * Real.pi * Complex.I *
          (((deriv φ t : ℝ) : ℂ) *
              (ictComponent A φ x * star (ictMulXSchwartz m g (x - t)) *
                Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
                  Real.pi * Complex.I * lam * (x - t) ^ 2)) +
            ((iteratedDeriv 2 φ t : ℝ) : ℂ) *
              (ictComponent A φ x * star (ictMulXSchwartz (m + 1) g (x - t)) *
                Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
                  Real.pi * Complex.I * lam * (x - t) ^ 2))) := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hint_a.const_mul _) (hint_b.const_mul _), ← integral_const_mul]
    have hint_rhs : Integrable (fun x : ℝ ↦ 2 * Real.pi * Complex.I *
          (((deriv φ t : ℝ) : ℂ) *
              (ictComponent A φ x * star (ictMulXSchwartz m g (x - t)) *
                Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
                  Real.pi * Complex.I * lam * (x - t) ^ 2)) +
            ((iteratedDeriv 2 φ t : ℝ) : ℂ) *
              (ictComponent A φ x * star (ictMulXSchwartz (m + 1) g (x - t)) *
                Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
                  Real.pi * Complex.I * lam * (x - t) ^ 2)))) volume :=
      ((hint_a.const_mul _).add (hint_b.const_mul _)).const_mul _
    rw [hlin, ← integral_sub hint0 hint_rhs, ← integral_add hint_H₁ hint_H₂]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [H₁, H₂, W]
    simp only [ictComponentDeriv, ictComponent_apply, ictMulXSchwartz_apply,
      Complex.ofReal_sub, Complex.ofReal_mul, star_mul, Complex.star_def, map_sub, map_pow,
      Complex.conj_ofReal, pow_succ]
    ring
  rw [hdiff_eq]
  simp only [W, ← mul_assoc]
  have hb1 := norm_integral_mul_chirpWindow_le hH₁_cont t hH₁_bnd g m ξ lam
  have hb2 := norm_integral_mul_chirpWindow_le hH₂_cont t hH₂_bnd g m ξ lam
  refine (norm_add_le _ _).trans ?_
  linarith [show ε * supNormReal (deriv φ) *
      (windowMoment g m + Real.pi * supNormReal A * windowMoment g (m + 2)) =
    (ε * supNormReal (deriv φ)) * windowMoment g (m + 0) +
      (ε * Real.pi * supNormReal (deriv φ) * supNormReal A) * windowMoment g (m + 2) by
    rw [add_zero]; ring]

/-- Appendix Lemma 3 (`arxiv.tex:1278-1319`): for `(t, ξ, λ) ∈ Z_k` and `√Δ = ε⁻¹`,
`‖∂_t T_f^{(g)}(t, ξ, λ) - 2π i (φ_k'(t) T_f^{(g)}(t, ξ, λ) + φ_k''(t) T_f^{(xg)}(t, ξ, λ))‖`
`≤ ε * B_{k, 1}(t)`. -/
theorem norm_deriv_t_chirpletTransform_approx {K : ℕ} {ε Δ : ℝ}
    {A φ : Fin K → ℝ → ℝ} (hWS : IsWellSeparatedICTSuperposition ε Δ A φ)
    {g : 𝓢(ℝ, ℂ)} {G : Fin 3 → ℝ} (hG : HasWindowDecay g G)
    (hΔ : Real.sqrt Δ = ε⁻¹) {k : Fin K} {t ξ lam : ℝ}
    (hin : (t, ξ, lam) ∈ resonantZone (φ k) Δ) :
    ‖deriv (fun s : ℝ ↦ chirpletTransform (ictSuperpositionDistribution hWS) g s ξ lam) t -
        2 * Real.pi * Complex.I *
          (((deriv (φ k) t : ℝ) : ℂ) *
              chirpletTransform (ictSuperpositionDistribution hWS) g t ξ lam +
            ((iteratedDeriv 2 (φ k) t : ℝ) : ℂ) *
              chirpletTransform (ictSuperpositionDistribution hWS)
                (ictMulXSchwartz 1 g) t ξ lam)‖ ≤
      ε * ictBoundB1 g G A φ k t := by
  have hg0 : ictMulXSchwartz 0 g = g := by
    ext x; simp [ictMulXSchwartz_apply]
  have hderiv_sum :
      deriv (fun s : ℝ ↦ chirpletTransform (ictSuperpositionDistribution hWS) g s ξ lam) t =
        ∑ j : Fin K, deriv (fun s : ℝ ↦
          chirpletTransform (ictComponentDistribution (hWS.ict j)) g s ξ lam) t := by
    have hfun : (fun s : ℝ ↦ chirpletTransform (ictSuperpositionDistribution hWS) g s ξ lam) =
        ∑ j : Fin K, fun s : ℝ ↦
          chirpletTransform (ictComponentDistribution (hWS.ict j)) g s ξ lam := by
      ext s; rw [chirpletTransform_ictSuperpositionDistribution_eq_sum, Finset.sum_apply]
    rw [hfun]
    exact deriv_sum fun j _ ↦
      (hasDerivAt_chirpletTransform_ictComponent_t (hWS.ict j) g t ξ lam).differentiableAt
  let T_all : ℂ :=
    deriv (fun s : ℝ ↦ chirpletTransform (ictSuperpositionDistribution hWS) g s ξ lam) t -
    2 * Real.pi * Complex.I *
      ∑ j : Fin K, (((deriv (φ j) t : ℝ) : ℂ) *
          chirpletTransform (ictComponentDistribution (hWS.ict j)) g t ξ lam +
        ((iteratedDeriv 2 (φ j) t : ℝ) : ℂ) *
          chirpletTransform (ictComponentDistribution (hWS.ict j))
            (ictMulXSchwartz 1 g) t ξ lam)
  let T_off : ℂ := 2 * Real.pi * Complex.I *
    ∑ l ∈ Finset.univ.erase k, (((deriv (φ l) t : ℝ) : ℂ) *
        chirpletTransform (ictComponentDistribution (hWS.ict l)) g t ξ lam +
      ((iteratedDeriv 2 (φ l) t : ℝ) : ℂ) *
        chirpletTransform (ictComponentDistribution (hWS.ict l))
          (ictMulXSchwartz 1 g) t ξ lam)
  let T_tail : ℂ := 2 * Real.pi * Complex.I *
    (((deriv (φ k) t : ℝ) : ℂ) *
        (chirpletTransform (ictComponentDistribution (hWS.ict k)) g t ξ lam -
          chirpletTransform (ictSuperpositionDistribution hWS) g t ξ lam) +
      ((iteratedDeriv 2 (φ k) t : ℝ) : ℂ) *
        (chirpletTransform (ictComponentDistribution (hWS.ict k)) (ictMulXSchwartz 1 g) t ξ lam -
          chirpletTransform (ictSuperpositionDistribution hWS) (ictMulXSchwartz 1 g) t ξ lam))
  have hsplit :
      deriv (fun s : ℝ ↦ chirpletTransform (ictSuperpositionDistribution hWS) g s ξ lam) t -
        2 * Real.pi * Complex.I *
          (((deriv (φ k) t : ℝ) : ℂ) *
              chirpletTransform (ictSuperpositionDistribution hWS) g t ξ lam +
            ((iteratedDeriv 2 (φ k) t : ℝ) : ℂ) *
              chirpletTransform (ictSuperpositionDistribution hWS)
                (ictMulXSchwartz 1 g) t ξ lam) =
      T_all + T_off + T_tail := by
    dsimp only [T_all, T_off, T_tail]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    ring
  have hb_all : ‖T_all‖ ≤ ε * ∑ j : Fin K, supNormReal (deriv (φ j)) *
      (windowMoment g 0 + Real.pi * supNormReal (A j) * windowMoment g 2) := by
    dsimp only [T_all]
    rw [hderiv_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have hcomp := norm_deriv_t_component_approx (hWS.ict j) g 0 t ξ lam
    rw [hg0, zero_add] at hcomp
    exact hcomp.trans_eq (mul_assoc _ _ _)
  have hε : 0 ≤ ε := hWS.eps_pos.le
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hb_off : ‖T_off‖ ≤ ε * (2 * Real.pi * ∑ l ∈ Finset.univ.erase k,
      (deriv (φ l) t * ictErrorE g G (A l) (φ l) 0 t +
        |iteratedDeriv 2 (φ l) t| * ictErrorE g G (A l) (φ l) 1 t)) := by
    dsimp only [T_off]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
      mul_left_comm ε (2 * Real.pi), Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl ↦ ?_))
      h2pi
    have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
    have hoff : (t, ξ, lam) ∉ resonantZone (φ l) Δ :=
      Set.disjoint_left.mp (resonantZone_disjoint hWS hlk.symm) hin
    have he0 := norm_chirpletTransform_ictComponent_off_zone (hWS.ict l) hG hΔ 0 hoff
    have he1 := norm_chirpletTransform_ictComponent_off_zone (hWS.ict l) hG hΔ 1 hoff
    simp only [Fin.val_zero] at he0
    simp only [Fin.val_one] at he1
    rw [hg0] at he0
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ((hWS.ict l).deriv_phi_pos t).le,
      Complex.norm_real, Real.norm_eq_abs]
    have h1 := mul_le_mul_of_nonneg_left he0 ((hWS.ict l).deriv_phi_pos t).le
    have h2 := mul_le_mul_of_nonneg_left he1 (abs_nonneg (iteratedDeriv 2 (φ l) t))
    linarith [show ε * (deriv (φ l) t * ictErrorE g G (A l) (φ l) 0 t +
        |iteratedDeriv 2 (φ l) t| * ictErrorE g G (A l) (φ l) 1 t) =
      deriv (φ l) t * (ε * ictErrorE g G (A l) (φ l) 0 t) +
        |iteratedDeriv 2 (φ l) t| * (ε * ictErrorE g G (A l) (φ l) 1 t) by ring]
  have hb_tail : ‖T_tail‖ ≤ ε * (2 * Real.pi *
      (deriv (φ k) t * ∑ l ∈ Finset.univ.erase k, ictErrorE g G (A l) (φ l) 0 t +
        |iteratedDeriv 2 (φ k) t| * ∑ l ∈ Finset.univ.erase k, ictErrorE g G (A l) (φ l) 1 t)) := by
    dsimp only [T_tail]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
      mul_left_comm ε (2 * Real.pi)]
    have hsub0 := norm_chirpletTransform_ictSuperposition_sub_component hWS hG hΔ 0 hin
    have hsub1 := norm_chirpletTransform_ictSuperposition_sub_component hWS hG hΔ 1 hin
    simp only [Fin.val_zero] at hsub0
    simp only [Fin.val_one] at hsub1
    rw [hg0, norm_sub_rev] at hsub0
    rw [norm_sub_rev] at hsub1
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) h2pi
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ((hWS.ict k).deriv_phi_pos t).le,
      Complex.norm_real, Real.norm_eq_abs]
    have h1 := mul_le_mul_of_nonneg_left hsub0 ((hWS.ict k).deriv_phi_pos t).le
    have h2 := mul_le_mul_of_nonneg_left hsub1 (abs_nonneg (iteratedDeriv 2 (φ k) t))
    linarith [show ε * (deriv (φ k) t * ∑ l ∈ Finset.univ.erase k, ictErrorE g G (A l) (φ l) 0 t +
        |iteratedDeriv 2 (φ k) t| * ∑ l ∈ Finset.univ.erase k, ictErrorE g G (A l) (φ l) 1 t) =
      deriv (φ k) t * (ε * ∑ l ∈ Finset.univ.erase k, ictErrorE g G (A l) (φ l) 0 t) +
        |iteratedDeriv 2 (φ k) t| *
          (ε * ∑ l ∈ Finset.univ.erase k, ictErrorE g G (A l) (φ l) 1 t) by
      ring]
  rw [hsplit, ictBoundB1_def]
  have htri : ‖T_all + T_off + T_tail‖ ≤ ‖T_all‖ + ‖T_off‖ + ‖T_tail‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith


end Papers.arxiv_2112_01857
