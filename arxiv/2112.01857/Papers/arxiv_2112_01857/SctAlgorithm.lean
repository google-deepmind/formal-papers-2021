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

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Papers.arxiv_2112_01857.ChirpletTransform
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Synchrosqueezed Chirplet Transform and Derivative-Free Reassignment

This module formalizes the synchrosqueezed chirplet transform (SCT), the partial derivatives of the
chirplet transform in time and frequency, exact reassignment recovery on pure linear chirps, and
the derivative-free algebraic representations of the chirp-rate and frequency reassignment
operators under standard Lean axioms.

## Main declarations

* `mulXSchwartz`, `derivSchwartz`, `secondDerivSchwartz`: polynomial multiplication and
  differentiation operators on `𝓢(ℝ, ℂ)`.
* `hasDerivAt_chirpletTransform_xi`, `hasDerivAt_chirpletTransform_t`,
  `hasDerivAt_deriv_t_chirpletTransform_t`: first and second partial derivatives of the chirplet
  transform in frequency and time.
* `hasDerivAt_chirpletTransform_linearChirp_t`, `linearChirp_chirpRate_formula`,
  `linearChirp_freq_formula`: exact time-derivative and reassignment recovery identities on pure
  linear chirps.
* `chirpRateReassign`, `freqReassign`, `sctNumerM1`, `sctDenomM2`,
  `chirpRateReassign_eq_derivativeFree`, `freqReassign_eq_derivativeFree`,
  `chirpRateReassign_denom_eq_logDeriv`, `chirpRateReassign_eq_logDeriv`: chirp-rate and
  frequency reassignment operators and their derivative-free and log-derivative forms.
* `approxDelta`, `approxDelta_integral`, `sctTransform`, `tfRepresentationSCT`: approximate delta
  kernel, integral preservation, continuous SCT `S_f^{(g, α)}(t, ξ, λ)`, and its projection
  `𝔖_f^{(g, α)}(t, ξ)`.

## Source correspondence

* `arxiv.tex` (`arXiv:2112.01857v2`), Section 3
  (`\label{section:SCT}`): Eqs. (2)–(5) (`\label{partial_t}`, `\label{partialxi}`), Definition 4,
  and the derivative-free formulas (`M_1`, `M_2`, `arxiv.tex:466-490`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2112_01857

open Complex Filter MeasureTheory SchwartzMap Topology
open scoped Real

/-! ### Schwartz window multipliers and derivatives -/

/-- Temperate growth of the monomial `x ↦ (x : ℂ) ^ n`. -/
private theorem hasTemperateGrowth_ofReal_pow (n : ℕ) :
    (fun x : ℝ ↦ (x : ℂ) ^ n).HasTemperateGrowth := by
  fun_prop

/-- Multiplication of a Schwartz window `g : 𝓢(ℝ, ℂ)` by the monomial `x ↦ (x : ℂ) ^ n`. -/
def mulXSchwartz (n : ℕ) (g : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ) ^ n) g

/-- Definitional equation for `mulXSchwartz`. -/
theorem mulXSchwartz_def (n : ℕ) (g : 𝓢(ℝ, ℂ)) :
    mulXSchwartz n g = SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ) ^ n) g := by
  rw [mulXSchwartz]

/-- Pointwise evaluation of `mulXSchwartz`. -/
@[simp]
theorem mulXSchwartz_apply (n : ℕ) (g : 𝓢(ℝ, ℂ)) (x : ℝ) :
    mulXSchwartz n g x = (x : ℂ) ^ n * g x := by
  rw [mulXSchwartz_def,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_ofReal_pow n), smul_eq_mul]

/-- Associativity identity `x * (x * g(x)) = x^2 * g(x)` for `mulXSchwartz`. -/
private theorem mulXSchwartz_one_mulXSchwartz_one (g : 𝓢(ℝ, ℂ)) :
    mulXSchwartz 1 (mulXSchwartz 1 g) = mulXSchwartz 2 g := by
  ext x; simp [mulXSchwartz_apply, sq, mul_assoc]

/-- The first derivative `g'` of a Schwartz window `g : 𝓢(ℝ, ℂ)` as a Schwartz function. -/
def derivSchwartz (g : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.derivCLM ℂ ℂ g

/-- Definitional equation for `derivSchwartz`. -/
theorem derivSchwartz_def (g : 𝓢(ℝ, ℂ)) : derivSchwartz g = SchwartzMap.derivCLM ℂ ℂ g := by
  rw [derivSchwartz]

/-- Pointwise evaluation of `derivSchwartz`. -/
@[simp]
theorem derivSchwartz_apply (g : 𝓢(ℝ, ℂ)) (x : ℝ) : derivSchwartz g x = deriv g x := by
  rw [derivSchwartz_def, SchwartzMap.derivCLM_apply]

/-- The second derivative `g''` of a Schwartz window `g : 𝓢(ℝ, ℂ)` as a Schwartz function. -/
def secondDerivSchwartz (g : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  derivSchwartz (derivSchwartz g)

/-- Definitional equation for `secondDerivSchwartz`. -/
theorem secondDerivSchwartz_def (g : 𝓢(ℝ, ℂ)) :
    secondDerivSchwartz g = derivSchwartz (derivSchwartz g) := by
  rw [secondDerivSchwartz]

/-- Pointwise evaluation of `secondDerivSchwartz`. -/
@[simp]
theorem secondDerivSchwartz_apply (g : 𝓢(ℝ, ℂ)) (x : ℝ) :
    secondDerivSchwartz g x = deriv (deriv g) x := by
  have h : (⇑(derivSchwartz g)) = deriv g := by ext y; exact derivSchwartz_apply g y
  rw [secondDerivSchwartz_def, derivSchwartz_apply, h]

/-- Product rule for `derivSchwartz (mulXSchwartz 1 g)`. -/
private theorem derivSchwartz_mulXSchwartz_one (g : 𝓢(ℝ, ℂ)) :
    derivSchwartz (mulXSchwartz 1 g) = g + mulXSchwartz 1 (derivSchwartz g) := by
  ext x
  simp only [derivSchwartz_apply, mulXSchwartz_apply, pow_one, add_apply]
  have hx : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have hmul : HasDerivAt (fun y : ℝ ↦ (y : ℂ) * g y)
      (1 * g x + (x : ℂ) * deriv g x) x := hx.mul (g.hasDerivAt x)
  have hfun : (⇑(mulXSchwartz 1 g)) = fun y : ℝ ↦ (y : ℂ) * g y := by ext y; simp
  rw [hfun, hmul.deriv, one_mul]

/-- Additivity of `chirpletTransform` in the Schwartz window argument. -/
theorem chirpletTransform_window_add (f : 𝓢'(ℝ, ℂ)) (g₁ g₂ : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ) :
    chirpletTransform f (g₁ + g₂) t ξ lam =
      chirpletTransform f g₁ t ξ lam + chirpletTransform f g₂ t ξ lam := by
  have hatom : chirpletAtom (g₁ + g₂) t ξ lam =
      chirpletAtom g₁ t ξ lam + chirpletAtom g₂ t ξ lam := by
    ext x; simp only [chirpletAtom_apply, add_apply, star_add]; ring
  rw [chirpletTransform_apply, hatom, map_add, chirpletTransform_apply, chirpletTransform_apply]

/-! ### Partial derivatives of the chirplet transform -/

/-- General seminorm-bound criterion for `HasDerivAt γ γ' 0` in `𝓢(ℝ, ℂ)`. -/
private theorem hasDerivAt_schwartz_zero_of_bound (γ : ℝ → 𝓢(ℝ, ℂ)) (γ' : 𝓢(ℝ, ℂ))
    (hbnd : ∀ k n : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ h : ℝ, h ≠ 0 → |h| ≤ 1 →
      ∀ x : ℝ, ‖x‖ ^ k * ‖iteratedDeriv n (h⁻¹ • (γ h - γ 0) - γ') x‖ ≤ |h| * B) :
    HasDerivAt γ γ' 0 := by
  change HasFDerivAt γ (ContinuousLinearMap.toSpanSingleton ℝ γ') 0
  rw [hasFDerivAt_iff_isLittleOTVS,
    Asymptotics.isLittleOTVS_iff_tendsto_inv_smul (Filter.Eventually.of_forall fun h hh ↦ by
      simp [sub_eq_zero.mp hh]),
    (schwartz_withSeminorms ℝ ℝ ℂ).tendsto_nhds _ 0]
  intro ⟨k, n⟩ ε hε
  obtain ⟨B, hB_nonneg, hB⟩ := hbnd k n
  rw [Filter.Eventually, Metric.mem_nhds_iff]
  refine ⟨min 1 (ε / (B + 1)), lt_min zero_lt_one (div_pos hε (by linarith)), fun h hhlt ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hhlt
  simp only [Set.mem_ofPred_eq, sub_zero, ContinuousLinearMap.toSpanSingleton_apply]
  by_cases hh0 : h = 0
  · subst hh0; simpa using hε
  · have hh_le_one : |h| ≤ 1 := (lt_of_lt_of_le hhlt (min_le_left _ _)).le
    have hrew : h⁻¹ • (γ h - γ 0 - h • γ') = h⁻¹ • (γ h - γ 0) - γ' := by
      rw [smul_sub, inv_smul_smul₀ hh0]
    rw [hrew]
    have hsem := SchwartzMap.seminorm_le_bound ℝ k n (h⁻¹ • (γ h - γ 0) - γ')
      (mul_nonneg (abs_nonneg h) hB_nonneg) fun x ↦ by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        exact hB h hh0 hh_le_one x
    calc SchwartzMap.seminorm ℝ k n (h⁻¹ • (γ h - γ 0) - γ') ≤ |h| * B := hsem
      _ ≤ |h| * (B + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg h)
      _ < (ε / (B + 1)) * (B + 1) :=
          mul_lt_mul_of_pos_right (lt_of_lt_of_le hhlt (min_le_right _ _)) (by linarith)
      _ = ε := div_mul_cancel₀ ε (by linarith)

/-- Translation of a differentiable curve `ℝ → 𝓢(ℝ, ℂ)` from `0` to `t`. -/
private theorem hasDerivAt_schwartz_shift {γ : ℝ → 𝓢(ℝ, ℂ)} {γ' : 𝓢(ℝ, ℂ)}
    (h0 : HasDerivAt γ γ' 0) (t : ℝ) :
    HasDerivAt (fun t' : ℝ ↦ γ (t' - t)) γ' t := by
  have hsub0 : HasDerivAt (fun t' : ℝ ↦ t' - t) 1 t := (hasDerivAt_id t).sub_const t
  have h0' : HasFDerivAtFilter γ (ContinuousLinearMap.toSpanSingleton ℝ γ')
      (𝓝 ((fun t' : ℝ ↦ t' - t) t) ×ˢ pure ((fun t' : ℝ ↦ t' - t) t)) := by
    simpa [sub_self] using h0.hasFDerivAtFilter
  have hcomp := h0'.comp hsub0.hasFDerivAtFilter
    (hsub0.continuousAt.tendsto.prodMap (tendsto_pure_pure _ _))
  have hlin : (ContinuousLinearMap.toSpanSingleton ℝ γ').comp
      (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)) =
      ContinuousLinearMap.toSpanSingleton ℝ γ' := by
    ext x; simp
  rw [hlin] at hcomp
  rw [HasDerivAt, hasDerivAtFilter_iff_hasFDerivAtFilter]
  convert hcomp; rfl

/-- Post-composition of a differentiable curve `ℝ → 𝓢(ℝ, ℂ)` with an `ℝ`-linear continuous
functional `L : 𝓢(ℝ, ℂ) →L[ℝ] ℂ`. -/
private theorem hasDerivAt_clm_comp {γ : ℝ → 𝓢(ℝ, ℂ)} {γ' : 𝓢(ℝ, ℂ)} {t : ℝ}
    (L : 𝓢(ℝ, ℂ) →L[ℝ] ℂ) (hγ : HasDerivAt γ γ' t) :
    HasDerivAt (fun s : ℝ ↦ L (γ s)) (L γ') t := by
  change HasFDerivAt (L ∘ γ) (ContinuousLinearMap.toSpanSingleton ℝ (L γ')) t
  rw [hasFDerivAt_iff_isLittleOTVS]
  have h1 := (L.isBigOTVS_comp
    (f := fun s : ℝ ↦ γ s - γ t - (ContinuousLinearMap.toSpanSingleton ℝ γ') (s - t))
    (l := 𝓝 t)).trans_isLittleOTVS hγ.hasFDerivAt.isLittleOTVS
  refine h1.congr_left fun s ↦ ?_
  simp [map_sub, map_smul]

/-- Auxiliary norm bound on a `uIoc 0 h` interval. -/
private theorem abs_le_abs_of_mem_uIoc {h s : ℝ} (hs : s ∈ Set.uIoc 0 h) : |s| ≤ |h| := by
  rcases le_total 0 h with hh | hh
  · rw [Set.uIoc_of_le hh] at hs; rw [abs_of_pos hs.1, abs_of_nonneg hh]; exact hs.2
  · rw [Set.uIoc_of_ge hh] at hs; rw [abs_of_nonpos hs.2, abs_of_nonpos hh]; linarith [hs.1]

/-- Pointwise Schwartz seminorm bound `‖x‖^k * ‖iteratedDeriv n Φ x‖ ≤ 2^k * sup_{(k, n)} Φ`. -/
private theorem pow_norm_le_two_pow_seminorm {k n : ℕ} (Φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    ‖x‖ ^ k * ‖iteratedDeriv n Φ x‖ ≤
      2 ^ k * (Finset.sup (Finset.Iic (k, n)) (schwartzSeminormFamily ℝ ℝ ℂ) Φ) := by
  have hsem := SchwartzMap.one_add_le_sup_seminorm_apply
    (𝕜 := ℝ) (m := (k, n)) (k := k) (n := n) le_rfl le_rfl Φ x
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hsem
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_nonneg x]) k)
    (norm_nonneg _)).trans hsem

/-- Auxiliary identity expressing `chirpletAtom g t ξ lam` as a translation of the atom at `0`. -/
private theorem chirpletAtom_eq_compSubConst (g : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ) :
    chirpletAtom g t ξ lam = SchwartzMap.compSubConstCLM ℂ t (chirpletAtom g 0 ξ lam) := by
  ext x; simp [chirpletAtom_apply, SchwartzMap.compSubConstCLM_apply]

/-- Derivative of `chirpletAtom g 0 ξ lam` as a Schwartz function. -/
private theorem derivSchwartz_chirpletAtom_zero (g : 𝓢(ℝ, ℂ)) (ξ lam : ℝ) :
    derivSchwartz (chirpletAtom g 0 ξ lam) =
      chirpletAtom (derivSchwartz g) 0 ξ lam -
        (2 * Real.pi * Complex.I * ξ) • chirpletAtom g 0 ξ lam -
        (2 * Real.pi * Complex.I * lam) • chirpletAtom (mulXSchwartz 1 g) 0 ξ lam := by
  ext x
  simp only [derivSchwartz_apply, sub_apply, smul_apply, smul_eq_mul, chirpletAtom_apply, sub_zero,
    Complex.ofReal_zero, mulXSchwartz_apply, pow_one]
  have hstar : HasDerivAt (fun y : ℝ ↦ star (g y)) (star (deriv g x)) x := by
    simpa [Function.comp_def, Complex.conjCLE_apply] using
      (Complex.conjCLE.hasFDerivAt (x := g x)).comp_hasDerivAt x (g.hasDerivAt x)
  have hlin : HasDerivAt
      (fun y : ℝ ↦ -2 * Real.pi * Complex.I * ξ * y - Real.pi * Complex.I * lam * y ^ 2)
      (-2 * Real.pi * Complex.I * ξ - 2 * Real.pi * Complex.I * lam * x) x := by
    have hy : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    convert (hy.const_mul (-2 * Real.pi * Complex.I * ξ)).sub
      ((hy.pow 2).const_mul (Real.pi * Complex.I * lam)) using 1
    simp only [Nat.cast_ofNat]; ring
  have hprod := hstar.mul hlin.cexp
  have hfun : (⇑(chirpletAtom g 0 ξ lam)) =
      (fun y : ℝ ↦ star (g y)) *
        (fun y : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * ξ * y -
          Real.pi * Complex.I * lam * y ^ 2)) := by
    ext y; simp [chirpletAtom_apply]
  rw [hfun, hprod.deriv]
  have hstar_x : star ((x : ℂ) * g x) = (x : ℂ) * star (g x) := by simp
  rw [hstar_x]; ring

/-- Translation commutes with `iteratedDeriv n` on `ℝ → ℂ`. -/
private theorem iteratedDeriv_comp_sub_const (f : ℝ → ℂ) (h : ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun y : ℝ ↦ f (y - h)) x = iteratedDeriv n f (x - h) := by
  induction n generalizing f x with
  | zero => simp
  | succ n ih =>
    have hderiv : deriv (fun y : ℝ ↦ f (y - h)) = fun y : ℝ ↦ deriv f (y - h) := by
      ext y
      have hsub : HasDerivAt (fun z : ℝ ↦ z - h) 1 y := (hasDerivAt_id y).sub_const h
      by_cases hdiff : DifferentiableAt ℝ f (y - h)
      · simpa [Function.comp_def] using (hdiff.hasDerivAt.scomp y hsub).deriv
      · rw [deriv_zero_of_not_differentiableAt hdiff]
        refine deriv_zero_of_not_differentiableAt fun hcon ↦ hdiff ?_
        have hcon' : DifferentiableAt ℝ (fun z : ℝ ↦ f (z - h)) (y - h + h) := by
          rwa [sub_add_cancel]
        have hcomp := hcon'.comp (y - h) ((hasDerivAt_id (y - h)).add_const h).differentiableAt
        have heq : ((fun z : ℝ ↦ f (z - h)) ∘ fun x : ℝ ↦ id x + h) = f := by ext z; simp
        rwa [heq] at hcomp
    rw [iteratedDeriv_succ', iteratedDeriv_succ', hderiv, ih]

/-- Iteration of `SchwartzMap.derivCLM ℝ ℂ` matches `iteratedDeriv n`. -/
private theorem iterate_derivCLM_apply (n : ℕ) (ψ : 𝓢(ℝ, ℂ)) (y : ℝ) :
    ((SchwartzMap.derivCLM ℝ ℂ)^[n] ψ) y = iteratedDeriv n ψ y := by
  induction n generalizing ψ y with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', SchwartzMap.derivCLM_apply]
    have h : (⇑((SchwartzMap.derivCLM ℝ ℂ)^[n] ψ)) = iteratedDeriv n ψ := by
      ext z; exact ih ψ z
    rw [h, ← iteratedDeriv_succ]

/-- Derivative of `t' ↦ compSubConstCLM ℂ t' ψ` in `𝓢(ℝ, ℂ)` at `t = 0`. -/
private theorem hasDerivAt_compSubConstCLM_zero (ψ : 𝓢(ℝ, ℂ)) :
    HasDerivAt (fun h : ℝ ↦ SchwartzMap.compSubConstCLM ℂ h ψ) (-(derivSchwartz ψ)) 0 := by
  refine hasDerivAt_schwartz_zero_of_bound _ _ fun k n ↦ ?_
  let η : 𝓢(ℝ, ℂ) := (SchwartzMap.derivCLM ℝ ℂ)^[n] ψ
  have hη_eq : ∀ y : ℝ, η y = iteratedDeriv n ψ y := iterate_derivCLM_apply n ψ
  let S : ℝ := 2 * 2 ^ k * (Finset.sup (Finset.Iic (k, n + 2)) (schwartzSeminormFamily ℝ ℝ ℂ) ψ)
  refine ⟨S, by positivity, fun h hh_ne hh_le_one x ↦ ?_⟩
  let Δ : 𝓢(ℝ, ℂ) := h⁻¹ • (SchwartzMap.compSubConstCLM ℂ h ψ -
    SchwartzMap.compSubConstCLM ℂ 0 ψ) - -(derivSchwartz ψ)
  change ‖x‖ ^ k * ‖iteratedDeriv n Δ x‖ ≤ |h| * S
  have hΔ_deriv : iteratedDeriv n Δ x =
      (h⁻¹ : ℝ) • (iteratedDeriv n ψ (x - h) - iteratedDeriv n ψ x) +
        iteratedDeriv (n + 1) ψ x := by
    let f₁ : ℝ → ℂ := fun y : ℝ ↦ (h⁻¹ : ℝ) • (ψ (y - h) - ψ y)
    let f₂ : ℝ → ℂ := fun y : ℝ ↦ deriv ψ y
    have hlin : (⇑Δ) = f₁ + f₂ := by
      ext y
      simp [Δ, f₁, f₂, sub_neg_eq_add, SchwartzMap.compSubConstCLM_apply, derivSchwartz_apply]
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ ↦ ψ (y - h)) :=
      (ψ.smooth ⊤).comp (contDiff_id.sub contDiff_const)
    have hf₂_eq : f₂ = ⇑(derivSchwartz ψ) := by ext y; simp [f₂, derivSchwartz_apply]
    have hf₂_smooth : ContDiff ℝ (⊤ : ℕ∞) f₂ := hf₂_eq ▸ (derivSchwartz ψ).smooth ⊤
    have hle : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
    rw [hlin, iteratedDeriv_add (n := n) (((h1.sub (ψ.smooth ⊤)).const_smul _).contDiffAt.of_le hle)
      (hf₂_smooth.contDiffAt.of_le hle)]
    change iteratedDeriv n ((h⁻¹ : ℝ) • fun y : ℝ ↦ ψ (y - h) - ψ y) x + iteratedDeriv n f₂ x = _
    rw [iteratedDeriv_const_smul_field]
    change (h⁻¹ : ℝ) • iteratedDeriv n ((fun y : ℝ ↦ ψ (y - h)) - ⇑ψ) x + iteratedDeriv n f₂ x = _
    rw [iteratedDeriv_sub (h1.contDiffAt.of_le hle) ((ψ.smooth ⊤).contDiffAt.of_le hle)]
    change (h⁻¹ : ℝ) • (iteratedDeriv n (fun y : ℝ ↦ ψ (y - h)) x - iteratedDeriv n ψ x) +
      iteratedDeriv n (deriv ψ) x = _
    rw [iteratedDeriv_comp_sub_const, ← iteratedDeriv_succ']
  rw [hΔ_deriv]
  have hderiv_s : ∀ s ∈ Set.uIcc (0 : ℝ) h,
      HasDerivAt (fun u : ℝ ↦ iteratedDeriv n ψ (x - u))
        (-deriv (iteratedDeriv n ψ) (x - s)) s := by
    intro s _
    have hsub : HasDerivAt (fun u : ℝ ↦ x - u) (0 - 1) s :=
      (hasDerivAt_const s x).sub (hasDerivAt_id s)
    rw [zero_sub] at hsub
    have hcomp := (η.hasDerivAt (x - s)).scomp s hsub
    have hfun1 : (⇑η ∘ fun u : ℝ ↦ x - u) = fun u : ℝ ↦ iteratedDeriv n ψ (x - u) := by
      ext u; exact hη_eq (x - u)
    have hfun2 : deriv (⇑η) (x - s) = deriv (iteratedDeriv n ψ) (x - s) := by
      congr 1; ext u; exact hη_eq u
    rw [hfun1, hfun2, neg_one_smul] at hcomp; exact hcomp
  have hcont_deriv : Continuous (fun s : ℝ ↦ deriv (iteratedDeriv n ψ) (x - s)) := by
    have heq : (fun s : ℝ ↦ deriv (iteratedDeriv n ψ) (x - s)) =
        (fun s : ℝ ↦ deriv (⇑η) (x - s)) := by ext s; congr 1; ext u; exact (hη_eq u).symm
    rw [heq]; exact (derivSchwartz η).continuous.comp (continuous_const.sub continuous_id)
  have hftc : iteratedDeriv n ψ (x - h) - iteratedDeriv n ψ x =
      ∫ s in (0 : ℝ)..h, -deriv (iteratedDeriv n ψ) (x - s) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_s
      (hcont_deriv.neg.intervalIntegrable (0 : ℝ) h)]; simp
  have hconst : iteratedDeriv (n + 1) ψ x =
      (h⁻¹ : ℝ) • ∫ _s in (0 : ℝ)..h, deriv (iteratedDeriv n ψ) x := by
    rw [intervalIntegral.integral_const, sub_zero, smul_smul, inv_mul_cancel₀ hh_ne, one_smul,
      iteratedDeriv_succ]
  have hint_add : (∫ s in (0 : ℝ)..h, -deriv (iteratedDeriv n ψ) (x - s)) +
      (∫ _s in (0 : ℝ)..h, deriv (iteratedDeriv n ψ) x) =
      ∫ s in (0 : ℝ)..h, (deriv (iteratedDeriv n ψ) x - deriv (iteratedDeriv n ψ) (x - s)) := by
    refine (intervalIntegral.integral_add (hcont_deriv.neg.intervalIntegrable (0 : ℝ) h)
      (continuous_const.intervalIntegrable (0 : ℝ) h)).symm.trans ?_
    congr 1; ext s; dsimp; ring
  rw [hftc, hconst, ← smul_add, hint_add, norm_smul, Real.norm_eq_abs (h⁻¹), abs_inv]
  have hint_bound : ‖∫ s in (0 : ℝ)..h,
      (deriv (iteratedDeriv n ψ) x - deriv (iteratedDeriv n ψ) (x - s))‖ ≤
      (|h| * (S / (‖x‖ ^ k + 1))) * |h - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    have hs_abs : |s| ≤ |h| := abs_le_abs_of_mem_uIoc hs
    have hs_le_one : |s| ≤ 1 := hs_abs.trans hh_le_one
    have hmvt : ‖deriv (iteratedDeriv n ψ) x - deriv (iteratedDeriv n ψ) (x - s)‖ ≤
        (S / (‖x‖ ^ k + 1)) * ‖x - (x - s)‖ := by
      refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := deriv (iteratedDeriv n ψ)) (f' := deriv (deriv (iteratedDeriv n ψ)))
        (s := Set.Icc (x - 1) (x + 1)) (fun u _ ↦ ?_) (fun u hu ↦ ?_) (convex_Icc _ _)
        ⟨by linarith [(abs_le.mp hs_le_one).2], by linarith [(abs_le.mp hs_le_one).1]⟩
        ⟨by linarith, by linarith⟩
      · have heq : deriv (⇑η) = deriv (iteratedDeriv n ψ) := by
          ext z; congr 1; ext w; exact hη_eq w
        rw [← heq]; exact ((derivSchwartz η).hasDerivAt u).hasDerivWithinAt
      · rw [le_div_iff₀ (by positivity)]
        have hx_le : ‖x‖ ≤ 1 + ‖u‖ := by
          have hu1 : |u - x| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
          have htri : |x| ≤ |u| + |x - u| := by simpa [sub_eq_add_neg] using abs_add_le u (x - u)
          rw [Real.norm_eq_abs x, Real.norm_eq_abs u]
          rw [abs_sub_comm] at hu1
          linarith
        have hpow_le : ‖x‖ ^ k + 1 ≤ 2 * (1 + ‖u‖) ^ k := by
          have h1 : ‖x‖ ^ k ≤ (1 + ‖u‖) ^ k := pow_le_pow_left₀ (norm_nonneg _) hx_le k
          have h2 : (1 : ℝ) ≤ (1 + ‖u‖) ^ k := one_le_pow₀ (by linarith [norm_nonneg u])
          linarith
        have hsem := SchwartzMap.one_add_le_sup_seminorm_apply
          (𝕜 := ℝ) (m := (k, n + 2)) (k := k) (n := n + 2) le_rfl le_rfl ψ u
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hsem
        have hiter : deriv (deriv (iteratedDeriv n ψ)) u = iteratedDeriv (n + 2) ψ u := by
          rw [iteratedDeriv_succ, iteratedDeriv_succ]
        rw [hiter]
        calc ‖iteratedDeriv (n + 2) ψ u‖ * (‖x‖ ^ k + 1)
            ≤ ‖iteratedDeriv (n + 2) ψ u‖ * (2 * (1 + ‖u‖) ^ k) :=
              mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)
          _ = 2 * ((1 + ‖u‖) ^ k * ‖iteratedDeriv (n + 2) ψ u‖) := by ring
          _ ≤ 2 * (2 ^ k * (Finset.sup (Finset.Iic (k, n + 2))
                (schwartzSeminormFamily ℝ ℝ ℂ) ψ)) :=
              mul_le_mul_of_nonneg_left hsem (by positivity)
          _ = S := by simp only [S, mul_assoc]
    refine hmvt.trans ?_
    have hnorm_s : ‖x - (x - s)‖ = |s| := by rw [sub_sub_cancel, Real.norm_eq_abs]
    rw [hnorm_s, mul_comm]; exact mul_le_mul_of_nonneg_right hs_abs (by positivity)
  rw [sub_zero] at hint_bound
  calc ‖x‖ ^ k * (|h|⁻¹ * ‖∫ s in (0 : ℝ)..h,
          (deriv (iteratedDeriv n ψ) x - deriv (iteratedDeriv n ψ) (x - s))‖)
      ≤ (‖x‖ ^ k + 1) * (|h|⁻¹ * ((|h| * (S / (‖x‖ ^ k + 1))) * |h|)) := by gcongr; linarith
    _ = (|h|⁻¹ * |h|) * ((‖x‖ ^ k + 1) / (‖x‖ ^ k + 1)) * (|h| * S) := by ring
    _ = |h| * S := by
        rw [inv_mul_cancel₀ (abs_ne_zero.mpr hh_ne),
          div_self (by positivity : (‖x‖ ^ k + 1 : ℝ) ≠ 0), one_mul, one_mul]

/-- Derivative of `t' ↦ compSubConstCLM ℂ t' φ` in `𝓢(ℝ, ℂ)` at an arbitrary `t : ℝ`. -/
private theorem hasDerivAt_compSubConstCLM (φ : 𝓢(ℝ, ℂ)) (t : ℝ) :
    HasDerivAt (fun t' : ℝ ↦ SchwartzMap.compSubConstCLM ℂ t' φ)
      (-(SchwartzMap.compSubConstCLM ℂ t (derivSchwartz φ))) t := by
  let ψ : 𝓢(ℝ, ℂ) := SchwartzMap.compSubConstCLM ℂ t φ
  have hcomp := hasDerivAt_schwartz_shift (hasDerivAt_compSubConstCLM_zero ψ) t
  have hfun : (fun t' : ℝ ↦ SchwartzMap.compSubConstCLM ℂ (t' - t) ψ) =
      fun t' : ℝ ↦ SchwartzMap.compSubConstCLM ℂ t' φ := by
    ext t' x; simp [ψ, SchwartzMap.compSubConstCLM_apply]
  have hderiv : derivSchwartz ψ = SchwartzMap.compSubConstCLM ℂ t (derivSchwartz φ) := by
    ext x
    simp only [derivSchwartz_apply, SchwartzMap.compSubConstCLM_apply, ψ]
    have hsub : HasDerivAt (fun y : ℝ ↦ y - t) 1 x := (hasDerivAt_id x).sub_const t
    have hfun' : (⇑(SchwartzMap.compSubConstCLM ℂ t φ)) = (⇑φ ∘ fun y : ℝ ↦ y - t) := by
      ext y; simp [SchwartzMap.compSubConstCLM_apply]
    rw [hfun']
    simpa using ((φ.hasDerivAt (x - t)).scomp x hsub).deriv
  rw [hfun, hderiv] at hcomp; exact hcomp

/-- Temperate growth of `x ↦ Complex.exp (Complex.I * p x)` for a temperate real polynomial `p`. -/
private theorem hasTemperateGrowth_cexp_I_mul_real {p : ℝ → ℝ} (hp : p.HasTemperateGrowth) :
    (fun x : ℝ ↦ Complex.exp (Complex.I * (p x : ℂ))).HasTemperateGrowth := by
  have heq : (fun x : ℝ ↦ Complex.exp (Complex.I * (p x : ℂ))) =
      (fun x : ℝ ↦ Complex.exp ((p x : ℂ) * Complex.I)) := by ext x; rw [mul_comm]
  rw [heq]; exact Complex.hasTemperateGrowth_exp_mul_I.comp hp

/-- Temperate growth of `x ↦ Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t))`. -/
private theorem hasTemperateGrowth_xiMod (t ξ : ℝ) :
    (fun x : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t))).HasTemperateGrowth := by
  have heq : (fun x : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t))) =
      fun x : ℝ ↦ Complex.exp (Complex.I * ((-2 * Real.pi * ξ * (x - t) : ℝ) : ℂ)) := by
    ext x; congr 1; push_cast; ring
  rw [heq]
  exact hasTemperateGrowth_cexp_I_mul_real (by fun_prop)

/-- Norm bound `‖Complex.exp (I * θ) - 1‖ ≤ |θ|` for real `θ`. -/
private theorem norm_cexp_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)))
    (f' := fun s : ℝ ↦ Complex.I * Complex.exp (Complex.I * (s : ℂ)))
    (s := Set.univ)
    (fun s _ ↦ by
      have hs : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
      convert ((hs.const_mul Complex.I).cexp).hasDerivWithinAt using 1; ring)
    (fun s _ ↦ by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]
      have hre : (Complex.I * (s : ℂ)).re = 0 := by simp
      rw [hre, Real.exp_zero])
    convex_univ (Set.mem_univ 0) (Set.mem_univ θ)
  simpa [Real.norm_eq_abs] using hmvt

/-- Uniform seminorm bound on the exponential modulation difference quotient slope in `𝓢(ℝ, ℂ)`. -/
private theorem xiMod_slope_seminorm_bound (t : ℝ) (k n : ℕ) (Φ : 𝓢(ℝ, ℂ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ h : ℝ, h ≠ 0 → |h| ≤ 1 → ∀ x : ℝ,
      ‖x‖ ^ k * ‖iteratedDeriv n
        ((fun y : ℝ ↦ ((h : ℂ)⁻¹ *
          (Complex.exp (-2 * Real.pi * Complex.I * h * (y - t)) - 1) -
            (-2 * Real.pi * Complex.I * ((y - t : ℝ) : ℂ))) * Φ y)) x‖ ≤ |h| * B := by
  let c : ℂ := -2 * Real.pi * Complex.I
  have hc_norm : ‖c‖ = 2 * Real.pi := by simp [c, Real.norm_of_nonneg Real.pi_pos.le]
  let E : ℝ → ℝ → ℂ := fun h y : ℝ ↦
    (h : ℂ)⁻¹ * (Complex.exp (c * (h : ℂ) * ((y - t : ℝ) : ℂ)) - 1) -
      c * ((y - t : ℝ) : ℂ)
  induction n generalizing Φ with
  | zero =>
    let B₀ : ℝ := (2 * Real.pi) ^ 2 * (1 + |t|) ^ 2 *
      (2 ^ (k + 2) * (Finset.sup (Finset.Iic (k + 2, 0)) (schwartzSeminormFamily ℝ ℝ ℂ) Φ))
    refine ⟨B₀, by positivity, fun h hh_ne _ x ↦ ?_⟩
    rw [iteratedDeriv_zero]
    have hexp_sub_norm : ∀ s : ℝ,
        ‖Complex.exp (c * (s : ℂ) * ((x - t : ℝ) : ℂ)) - 1‖ ≤ 2 * Real.pi * |s| * |x - t| := by
      intro s
      have harg : c * (s : ℂ) * ((x - t : ℝ) : ℂ) =
          Complex.I * ((-2 * Real.pi * s * (x - t) : ℝ) : ℂ) := by
        simp only [c]; push_cast; ring
      rw [harg]
      refine (norm_cexp_I_mul_sub_one_le _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos Real.pi_pos]
    have hftc : Complex.exp (c * (h : ℂ) * ((x - t : ℝ) : ℂ)) - 1 =
        ∫ s in (0 : ℝ)..h, c * ((x - t : ℝ) : ℂ) *
          Complex.exp (c * (s : ℂ) * ((x - t : ℝ) : ℂ)) := by
      have hd : ∀ s ∈ Set.uIcc (0 : ℝ) h,
          HasDerivAt (fun u : ℝ ↦ Complex.exp (c * (u : ℂ) * ((x - t : ℝ) : ℂ)))
            (c * ((x - t : ℝ) : ℂ) * Complex.exp (c * (s : ℂ) * ((x - t : ℝ) : ℂ))) s := by
        intro s _
        have hs : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
        have hlin : HasDerivAt (fun u : ℝ ↦ c * (u : ℂ) * ((x - t : ℝ) : ℂ))
            (c * ((x - t : ℝ) : ℂ)) s := by
          convert (hs.const_mul c).mul_const ((x - t : ℝ) : ℂ) using 1; ring
        convert hlin.cexp using 1; ring
      have hcont : Continuous (fun s : ℝ ↦ c * ((x - t : ℝ) : ℂ) *
          Complex.exp (c * (s : ℂ) * ((x - t : ℝ) : ℂ))) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable (0 : ℝ) h)]
      simp
    have hconst : c * ((x - t : ℝ) : ℂ) =
        (h : ℂ)⁻¹ * ∫ _s in (0 : ℝ)..h, c * ((x - t : ℝ) : ℂ) := by
      rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul,
        ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hh_ne), one_mul]
    have hE0 : (h : ℂ)⁻¹ * (Complex.exp (-2 * Real.pi * Complex.I * h * (x - t)) - 1) -
        (-2 * Real.pi * Complex.I * ((x - t : ℝ) : ℂ)) =
        (h : ℂ)⁻¹ * ∫ s in (0 : ℝ)..h,
          (c * ((x - t : ℝ) : ℂ) *
            (Complex.exp (c * (s : ℂ) * ((x - t : ℝ) : ℂ)) - 1)) := by
      have harg : -2 * Real.pi * Complex.I * (h : ℂ) * ((x : ℂ) - (t : ℂ)) =
          c * (h : ℂ) * ((x - t : ℝ) : ℂ) := by simp only [c]; push_cast; ring
      rw [harg]; change E h x = _; simp only [E]
      rw [hftc]; nth_rw 2 [hconst]
      rw [← mul_sub,
        ← intervalIntegral.integral_sub ((by fun_prop : Continuous (fun s : ℝ ↦
            c * ((x - t : ℝ) : ℂ) *
              Complex.exp (c * (s : ℂ) * ((x - t : ℝ) : ℂ)))).intervalIntegrable (0 : ℝ) h)
          (continuous_const.intervalIntegrable (0 : ℝ) h)]
      congr 2; ext s; ring
    have hint_le : ‖∫ s in (0 : ℝ)..h,
        (c * ((x - t : ℝ) : ℂ) *
          (Complex.exp (c * (s : ℂ) * ((x - t : ℝ) : ℂ)) - 1))‖ ≤
        (2 * Real.pi * |x - t| * (2 * Real.pi * |h| * |x - t|)) * |h - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      have hs_abs : |s| ≤ |h| := abs_le_abs_of_mem_uIoc hs
      rw [norm_mul, norm_mul, hc_norm, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ((hexp_sub_norm s).trans ?_) (by positivity)
      gcongr
    rw [sub_zero] at hint_le
    have hE_norm : ‖(h : ℂ)⁻¹ * (Complex.exp (-2 * Real.pi * Complex.I * h * (x - t)) - 1) -
        (-2 * Real.pi * Complex.I * ((x - t : ℝ) : ℂ))‖ ≤
        |h| * (2 * Real.pi) ^ 2 * (1 + |t|) ^ 2 * (1 + ‖x‖) ^ 2 := by
      rw [hE0, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      have hxt : |x - t| ≤ (1 + |t|) * (1 + ‖x‖) := by
        have h1 : |x - t| ≤ |x| + |t| := by simpa [sub_eq_add_neg] using abs_add_le x (-t)
        rw [Real.norm_eq_abs]; nlinarith [abs_nonneg x, abs_nonneg t]
      have hxt_sq : |x - t| ^ 2 ≤ (1 + |t|) ^ 2 * (1 + ‖x‖) ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hxt 2
      calc |h|⁻¹ * ‖∫ s in (0 : ℝ)..h,
              (c * ((x - t : ℝ) : ℂ) *
                (Complex.exp (c * (s : ℂ) * ((x - t : ℝ) : ℂ)) - 1))‖
          ≤ |h|⁻¹ * ((2 * Real.pi * |x - t| * (2 * Real.pi * |h| * |x - t|)) * |h|) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = (|h|⁻¹ * |h|) * ((2 * Real.pi) ^ 2 * |x - t| ^ 2 * |h|) := by ring
        _ = (|h| * (2 * Real.pi) ^ 2) * |x - t| ^ 2 := by
            rw [inv_mul_cancel₀ (abs_ne_zero.mpr hh_ne), one_mul]; ring
        _ ≤ (|h| * (2 * Real.pi) ^ 2) * ((1 + |t|) ^ 2 * (1 + ‖x‖) ^ 2) :=
            mul_le_mul_of_nonneg_left hxt_sq (by positivity)
        _ = |h| * (2 * Real.pi) ^ 2 * (1 + |t|) ^ 2 * (1 + ‖x‖) ^ 2 := by ring
    have hsem := SchwartzMap.one_add_le_sup_seminorm_apply
      (𝕜 := ℝ) (m := (k + 2, 0)) (k := k + 2) (n := 0) le_rfl le_rfl Φ x
    rw [norm_iteratedFDeriv_zero] at hsem
    have hxk2 : ‖x‖ ^ k * (1 + ‖x‖) ^ 2 ≤ (1 + ‖x‖) ^ (k + 2) := by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_nonneg x]) k) (by positivity)
    rw [norm_mul]
    calc ‖x‖ ^ k * (‖_‖ * ‖Φ x‖)
        ≤ ‖x‖ ^ k * ((|h| * (2 * Real.pi) ^ 2 * (1 + |t|) ^ 2 * (1 + ‖x‖) ^ 2) * ‖Φ x‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hE_norm (norm_nonneg _))
            (by positivity)
      _ = |h| * (2 * Real.pi) ^ 2 * (1 + |t|) ^ 2 * ((‖x‖ ^ k * (1 + ‖x‖) ^ 2) * ‖Φ x‖) := by ring
      _ ≤ |h| * (2 * Real.pi) ^ 2 * (1 + |t|) ^ 2 * ((1 + ‖x‖) ^ (k + 2) * ‖Φ x‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hxk2 (norm_nonneg _)) (by positivity)
      _ ≤ |h| * B₀ := by
          have hmul := mul_le_mul_of_nonneg_left hsem
            (by positivity : 0 ≤ |h| * (2 * Real.pi) ^ 2 * (1 + |t|) ^ 2)
          have heq :
              Finset.sup (Finset.Iic (k + 2, 0)) (schwartzSeminormFamily ℝ ℝ ℂ) Φ =
                Finset.sup (Finset.Iic (k + 2, 0))
                  (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) Φ := rfl
          dsimp only [B₀]
          rw [heq]
          simpa [Real.norm_eq_abs, mul_assoc] using hmul
  | succ n ih =>
    let Φ₁ : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ ((y - t : ℝ) : ℂ)) Φ
    obtain ⟨B₁, hB₁_nonneg, hB₁⟩ := ih Φ
    obtain ⟨B₂, hB₂_nonneg, hB₂⟩ := ih (derivSchwartz Φ)
    let S₁ : ℝ := 2 ^ k * (Finset.sup (Finset.Iic (k, n)) (schwartzSeminormFamily ℝ ℝ ℂ) Φ₁)
    refine ⟨2 * Real.pi * B₁ + (2 * Real.pi) ^ 2 * S₁ + B₂, by positivity,
      fun h hh_ne hh_le_one x ↦ ?_⟩
    rw [iteratedDeriv_succ']
    have hE_temp : (E h).HasTemperateGrowth := by
      have hexp :
          (fun y : ℝ ↦ Complex.exp (c * (h : ℂ) * ((y - t : ℝ) : ℂ))).HasTemperateGrowth := by
        convert hasTemperateGrowth_xiMod t h using 2 with y
        simp only [c]; push_cast; ring
      have h1 : (fun y : ℝ ↦ (h : ℂ)⁻¹ *
          (Complex.exp (c * (h : ℂ) * ((y - t : ℝ) : ℂ)) - 1)).HasTemperateGrowth :=
        (Function.HasTemperateGrowth.const _).mul (hexp.sub (Function.HasTemperateGrowth.const 1))
      exact h1.sub (by fun_prop : (fun y : ℝ ↦ c * ((y - t : ℝ) : ℂ)).HasTemperateGrowth)
    have hderiv_eq : deriv (fun y : ℝ ↦ ((h : ℂ)⁻¹ *
        (Complex.exp (-2 * Real.pi * Complex.I * h * (y - t)) - 1) -
          (-2 * Real.pi * Complex.I * ((y - t : ℝ) : ℂ))) * Φ y) =
        fun y : ℝ ↦ (c * (h : ℂ)) * (E h y * Φ y) + (c ^ 2 * (h : ℂ)) * Φ₁ y +
          E h y * derivSchwartz Φ y := by
      ext y
      have harg : ∀ z : ℝ, ((h : ℂ)⁻¹ *
          (Complex.exp (-2 * Real.pi * Complex.I * h * (z - t)) - 1) -
            (-2 * Real.pi * Complex.I * ((z - t : ℝ) : ℂ))) = E h z := by
        intro z; simp only [E, c]; push_cast; ring
      simp_rw [harg]
      have hy : HasDerivAt (fun z : ℝ ↦ ((z - t : ℝ) : ℂ)) 1 y := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).sub_const (t : ℂ)
      have h1 : HasDerivAt
          (fun z : ℝ ↦ (h : ℂ)⁻¹ * (Complex.exp (c * (h : ℂ) * ((z - t : ℝ) : ℂ)) - 1))
          ((h : ℂ)⁻¹ * (Complex.exp (c * (h : ℂ) * ((y - t : ℝ) : ℂ)) * (c * (h : ℂ)))) y := by
        convert (((hy.const_mul (c * (h : ℂ))).cexp).sub_const 1).const_mul ((h : ℂ)⁻¹) using 1
        ring
      have h2 : HasDerivAt (fun z : ℝ ↦ c * ((z - t : ℝ) : ℂ)) c y := by
        simpa using hy.const_mul c
      have hprod := (h1.sub h2).mul (Φ.hasDerivAt y)
      have hfunE : (((fun z : ℝ ↦ (h : ℂ)⁻¹ *
          (Complex.exp (c * (h : ℂ) * ((z - t : ℝ) : ℂ)) - 1)) -
          fun z : ℝ ↦ c * ((z - t : ℝ) : ℂ)) * ⇑Φ) = fun z : ℝ ↦ E h z * Φ z := rfl
      rw [hfunE] at hprod
      rw [hprod.deriv, derivSchwartz_apply]
      have hΦ₁ : Φ₁ y = ((y - t : ℝ) : ℂ) * Φ y := by
        rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop), smul_eq_mul]
      rw [hΦ₁]
      have hh_c : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh_ne
      dsimp only [E]
      have hterm : (h : ℂ)⁻¹ *
          (Complex.exp (c * (h : ℂ) * ((y - t : ℝ) : ℂ)) * (c * (h : ℂ))) =
          c * Complex.exp (c * (h : ℂ) * ((y - t : ℝ) : ℂ)) := by field_simp [hh_c]
      rw [hterm]
      have hcancel : (h : ℂ) * (h : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hh_c
      calc (c * Complex.exp (c * (h : ℂ) * ((y - t : ℝ) : ℂ)) - c) * Φ y +
            ((h : ℂ)⁻¹ * (Complex.exp (c * (h : ℂ) * ((y - t : ℝ) : ℂ)) - 1) -
              c * ((y - t : ℝ) : ℂ)) * deriv (⇑Φ) y
          = (c * ((h : ℂ) * (h : ℂ)⁻¹) *
              (Complex.exp (c * (h : ℂ) * ((y - t : ℝ) : ℂ)) - 1)) * Φ y +
            ((h : ℂ)⁻¹ * (Complex.exp (c * (h : ℂ) * ((y - t : ℝ) : ℂ)) - 1) -
              c * ((y - t : ℝ) : ℂ)) * deriv (⇑Φ) y := by rw [hcancel]; ring
        _ = (c * (h : ℂ)) *
              (((h : ℂ)⁻¹ * (Complex.exp (c * (h : ℂ) * ((y - t : ℝ) : ℂ)) - 1) -
                c * ((y - t : ℝ) : ℂ)) * Φ y) +
            (c ^ 2 * (h : ℂ)) * (((y - t : ℝ) : ℂ) * Φ y) +
            ((h : ℂ)⁻¹ * (Complex.exp (c * (h : ℂ) * ((y - t : ℝ) : ℂ)) - 1) -
              c * ((y - t : ℝ) : ℂ)) * deriv (⇑Φ) y := by ring
    rw [hderiv_eq]
    let g₁ : ℝ → ℂ := fun y : ℝ ↦ (c * (h : ℂ)) * (E h y * Φ y)
    let g₂ : ℝ → ℂ := fun y : ℝ ↦ (c ^ 2 * (h : ℂ)) * Φ₁ y
    let g₃ : ℝ → ℂ := fun y : ℝ ↦ E h y * derivSchwartz Φ y
    have hs1 : ContDiff ℝ (⊤ : ℕ∞) g₁ := by
      have heq : g₁ = ⇑((c * (h : ℂ)) • SchwartzMap.smulLeftCLM ℂ (E h) Φ) := by
        ext y; simp [g₁, SchwartzMap.smulLeftCLM_apply_apply hE_temp]
      rw [heq]; exact ((c * (h : ℂ)) • SchwartzMap.smulLeftCLM ℂ (E h) Φ).smooth ⊤
    have hs2 : ContDiff ℝ (⊤ : ℕ∞) g₂ := by
      have heq : g₂ = ⇑((c ^ 2 * (h : ℂ)) • Φ₁) := by ext y; simp [g₂]
      rw [heq]; exact ((c ^ 2 * (h : ℂ)) • Φ₁).smooth ⊤
    have hs3 : ContDiff ℝ (⊤ : ℕ∞) g₃ := by
      have heq : g₃ = ⇑(SchwartzMap.smulLeftCLM ℂ (E h) (derivSchwartz Φ)) := by
        ext y; simp [g₃, SchwartzMap.smulLeftCLM_apply_apply hE_temp]
      rw [heq]; exact (SchwartzMap.smulLeftCLM ℂ (E h) (derivSchwartz Φ)).smooth ⊤
    have hsum_fn : (fun y : ℝ ↦ (c * (h : ℂ)) * (E h y * Φ y) +
        (c ^ 2 * (h : ℂ)) * Φ₁ y + E h y * derivSchwartz Φ y) = (g₁ + g₂) + g₃ := rfl
    have hle : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
    have h123 : iteratedDeriv n ((g₁ + g₂) + g₃) x =
        iteratedDeriv n (g₁ + g₂) x + iteratedDeriv n g₃ x :=
      iteratedDeriv_add (((hs1.add hs2).contDiffAt).of_le hle) ((hs3.contDiffAt).of_le hle)
    have h12 : iteratedDeriv n (g₁ + g₂) x = iteratedDeriv n g₁ x + iteratedDeriv n g₂ x :=
      iteratedDeriv_add ((hs1.contDiffAt).of_le hle) ((hs2.contDiffAt).of_le hle)
    rw [hsum_fn, h123, h12]
    dsimp only [g₁, g₂, g₃]
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
    have hb1 : ‖x‖ ^ k * ‖(c * (h : ℂ)) * iteratedDeriv n (fun y : ℝ ↦ E h y * Φ y) x‖ ≤
        |h| * (2 * Real.pi * B₁) := by
      rw [norm_mul, norm_mul, hc_norm, Complex.norm_real, Real.norm_eq_abs]
      have harg : (fun y : ℝ ↦ E h y * Φ y) = fun y : ℝ ↦
          ((h : ℂ)⁻¹ * (Complex.exp (-2 * Real.pi * Complex.I * h * (y - t)) - 1) -
            (-2 * Real.pi * Complex.I * ((y - t : ℝ) : ℂ))) * Φ y := by
        ext y; simp only [E, c]; push_cast; ring
      rw [harg]
      calc ‖x‖ ^ k * (2 * Real.pi * |h| * ‖iteratedDeriv n _ x‖)
          = (2 * Real.pi * |h|) * (‖x‖ ^ k * ‖iteratedDeriv n _ x‖) := by ring
        _ ≤ (2 * Real.pi * 1) * (|h| * B₁) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hh_le_one (by positivity))
              (hB₁ h hh_ne hh_le_one x) (by positivity) (by positivity)
        _ = |h| * (2 * Real.pi * B₁) := by ring
    have hb2 : ‖x‖ ^ k * ‖(c ^ 2 * (h : ℂ)) * iteratedDeriv n (⇑Φ₁) x‖ ≤
        |h| * ((2 * Real.pi) ^ 2 * S₁) := by
      rw [norm_mul, norm_mul, norm_pow, hc_norm, Complex.norm_real, Real.norm_eq_abs]
      have hxk := pow_norm_le_two_pow_seminorm (k := k) (n := n) Φ₁ x
      calc ‖x‖ ^ k * ((2 * Real.pi) ^ 2 * |h| * ‖iteratedDeriv n (⇑Φ₁) x‖)
          = |h| * (2 * Real.pi) ^ 2 * (‖x‖ ^ k * ‖iteratedDeriv n (⇑Φ₁) x‖) := by ring
        _ ≤ |h| * (2 * Real.pi) ^ 2 * S₁ := mul_le_mul_of_nonneg_left hxk (by positivity)
        _ = |h| * ((2 * Real.pi) ^ 2 * S₁) := by ring
    have hb3 : ‖x‖ ^ k * ‖iteratedDeriv n (fun y : ℝ ↦ E h y * derivSchwartz Φ y) x‖ ≤
        |h| * B₂ := by
      have harg : (fun y : ℝ ↦ E h y * derivSchwartz Φ y) = fun y : ℝ ↦
          ((h : ℂ)⁻¹ * (Complex.exp (-2 * Real.pi * Complex.I * h * (y - t)) - 1) -
            (-2 * Real.pi * Complex.I * ((y - t : ℝ) : ℂ))) * derivSchwartz Φ y := by
        ext y; simp only [E, c]; push_cast; ring
      rw [harg]; exact hB₂ h hh_ne hh_le_one x
    calc ‖x‖ ^ k * ‖_ + _ + _‖
        ≤ ‖x‖ ^ k * (‖_ + _‖ + ‖_‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ ≤ ‖x‖ ^ k * (‖_‖ + ‖_‖ + ‖_‖) := by gcongr; exact norm_add_le _ _
      _ = ‖x‖ ^ k * ‖_‖ + ‖x‖ ^ k * ‖_‖ + ‖x‖ ^ k * ‖_‖ := by ring
      _ ≤ |h| * (2 * Real.pi * B₁) + |h| * ((2 * Real.pi) ^ 2 * S₁) + |h| * B₂ :=
          add_le_add (add_le_add hb1 hb2) hb3
      _ = |h| * (2 * Real.pi * B₁ + (2 * Real.pi) ^ 2 * S₁ + B₂) := by ring

/-- Derivative of frequency modulation at `ξ = 0` in `𝓢(ℝ, ℂ)`. -/
private theorem hasDerivAt_smulLeftCLM_xiMod_zero (Φ : 𝓢(ℝ, ℂ)) (t : ℝ) :
    HasDerivAt
      (fun h : ℝ ↦ SchwartzMap.smulLeftCLM ℂ
        (fun x : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * h * (x - t))) Φ)
      (SchwartzMap.smulLeftCLM ℂ
        (fun x : ℝ ↦ -2 * Real.pi * Complex.I * ((x - t : ℝ) : ℂ)) Φ) 0 := by
  refine hasDerivAt_schwartz_zero_of_bound _ _ fun k n ↦ ?_
  obtain ⟨B, hB_nonneg, hB⟩ := xiMod_slope_seminorm_bound t k n Φ
  refine ⟨B, hB_nonneg, fun h _ _ x ↦ ?_⟩
  have hfun : (⇑(h⁻¹ •
      (SchwartzMap.smulLeftCLM ℂ
        (fun y : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * h * (y - t))) Φ -
      SchwartzMap.smulLeftCLM ℂ
        (fun y : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (0 : ℝ) * (y - t))) Φ) -
      SchwartzMap.smulLeftCLM ℂ
        (fun y : ℝ ↦ -2 * Real.pi * Complex.I * ((y - t : ℝ) : ℂ)) Φ)) =
      fun y : ℝ ↦ ((h : ℂ)⁻¹ *
        (Complex.exp (-2 * Real.pi * Complex.I * h * (y - t)) - 1) -
          (-2 * Real.pi * Complex.I * ((y - t : ℝ) : ℂ))) * Φ y := by
    ext y
    rw [sub_apply, smul_apply, sub_apply,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_xiMod t 0)]
    simp only [Complex.real_smul, smul_eq_mul,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_xiMod t h),
      SchwartzMap.smulLeftCLM_apply_apply (by fun_prop :
        (fun y : ℝ ↦ -2 * Real.pi * Complex.I * ((y - t : ℝ) : ℂ)).HasTemperateGrowth),
      Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul, Complex.ofReal_inv]
    push_cast; ring
  rw [hfun]; exact hB h ‹_› ‹_› x

/-- Partial derivative of `chirpletTransform f g t ξ lam` with respect to frequency `ξ`. -/
theorem hasDerivAt_chirpletTransform_xi (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ) :
    HasDerivAt (fun ξ' : ℝ ↦ chirpletTransform f g t ξ' lam)
      (-2 * Real.pi * Complex.I * chirpletTransform f (mulXSchwartz 1 g) t ξ lam) ξ := by
  let Φ : 𝓢(ℝ, ℂ) := chirpletAtom g t ξ lam
  have hcomp := hasDerivAt_schwartz_shift (hasDerivAt_smulLeftCLM_xiMod_zero Φ t) ξ
  have hfun : (fun ξ' : ℝ ↦ SchwartzMap.smulLeftCLM ℂ
      (fun x : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * ((ξ' - ξ : ℝ) : ℂ) * (x - t))) Φ) =
      fun ξ' : ℝ ↦ chirpletAtom g t ξ' lam := by
    ext ξ' x
    dsimp only [Φ]
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_xiMod t (ξ' - ξ))]
    simp only [chirpletAtom_apply, smul_eq_mul]
    rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hderiv : SchwartzMap.smulLeftCLM ℂ
      (fun x : ℝ ↦ -2 * Real.pi * Complex.I * ((x - t : ℝ) : ℂ)) Φ =
      (-2 * Real.pi * Complex.I) • chirpletAtom (mulXSchwartz 1 g) t ξ lam := by
    ext x
    have htemp : (fun x : ℝ ↦ -2 * Real.pi * Complex.I * ((x - t : ℝ) : ℂ)).HasTemperateGrowth := by
      fun_prop
    simp only [Φ, SchwartzMap.smulLeftCLM_apply_apply htemp, smul_apply, smul_eq_mul,
      chirpletAtom_apply, mulXSchwartz_apply, pow_one]
    have hstar : star (((x - t : ℝ) : ℂ) * g (x - t)) =
        ((x - t : ℝ) : ℂ) * star (g (x - t)) := by simp
    rw [hstar]; ring
  have hcomp' : HasDerivAt (fun ξ' : ℝ ↦ chirpletAtom g t ξ' lam)
      ((-2 * Real.pi * Complex.I) • chirpletAtom (mulXSchwartz 1 g) t ξ lam) ξ := by
    convert hcomp using 1
    · exact hfun.symm
    · exact hderiv.symm
  have hf := hasDerivAt_clm_comp (f.restrictScalars ℝ) hcomp'
  change HasDerivAt (fun ξ' : ℝ ↦ f (chirpletAtom g t ξ' lam))
    (f ((-2 * Real.pi * Complex.I) • chirpletAtom (mulXSchwartz 1 g) t ξ lam)) ξ at hf
  simpa [map_smul, smul_eq_mul, chirpletTransform_apply] using hf

/-- `deriv` form of `hasDerivAt_chirpletTransform_xi`. -/
theorem deriv_chirpletTransform_xi (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ) :
    deriv (fun ξ' : ℝ ↦ chirpletTransform f g t ξ' lam) ξ =
      -2 * Real.pi * Complex.I * chirpletTransform f (mulXSchwartz 1 g) t ξ lam :=
  (hasDerivAt_chirpletTransform_xi f g t ξ lam).deriv

/-- Partial derivative of `chirpletTransform f g t ξ lam` with respect to time `t`. -/
theorem hasDerivAt_chirpletTransform_t (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ) :
    HasDerivAt (fun t' : ℝ ↦ chirpletTransform f g t' ξ lam)
      (-chirpletTransform f (derivSchwartz g) t ξ lam +
        2 * Real.pi * Complex.I * ξ * chirpletTransform f g t ξ lam +
        2 * Real.pi * Complex.I * lam * chirpletTransform f (mulXSchwartz 1 g) t ξ lam) t := by
  have hatom : HasDerivAt (fun t' : ℝ ↦ chirpletAtom g t' ξ lam)
      (-(chirpletAtom (derivSchwartz g) t ξ lam -
        (2 * Real.pi * Complex.I * ξ) • chirpletAtom g t ξ lam -
        (2 * Real.pi * Complex.I * lam) • chirpletAtom (mulXSchwartz 1 g) t ξ lam)) t := by
    have h0 := hasDerivAt_compSubConstCLM (chirpletAtom g 0 ξ lam) t
    have hfun : (fun t' : ℝ ↦ SchwartzMap.compSubConstCLM ℂ t' (chirpletAtom g 0 ξ lam)) =
        fun t' : ℝ ↦ chirpletAtom g t' ξ lam := by
      ext t' x; exact (chirpletAtom_eq_compSubConst g t' ξ lam).symm ▸ rfl
    rw [hfun, derivSchwartz_chirpletAtom_zero, map_sub, map_sub, map_smul, map_smul] at h0
    convert h0 using 2
    rw [chirpletAtom_eq_compSubConst (derivSchwartz g), chirpletAtom_eq_compSubConst g,
      chirpletAtom_eq_compSubConst (mulXSchwartz 1 g)]
  have hf := hasDerivAt_clm_comp (f.restrictScalars ℝ) hatom
  change HasDerivAt (fun t' : ℝ ↦ f (chirpletAtom g t' ξ lam))
    (f (-(chirpletAtom (derivSchwartz g) t ξ lam -
      (2 * Real.pi * Complex.I * ξ) • chirpletAtom g t ξ lam -
      (2 * Real.pi * Complex.I * lam) • chirpletAtom (mulXSchwartz 1 g) t ξ lam))) t at hf
  simp only [map_neg, map_sub, map_smul, smul_eq_mul] at hf
  simp only [chirpletTransform_apply]
  convert hf using 1
  ring

/-- `deriv` form of `hasDerivAt_chirpletTransform_t`. -/
theorem deriv_chirpletTransform_t (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ) :
    deriv (fun t' : ℝ ↦ chirpletTransform f g t' ξ lam) t =
      -chirpletTransform f (derivSchwartz g) t ξ lam +
        2 * Real.pi * Complex.I * ξ * chirpletTransform f g t ξ lam +
        2 * Real.pi * Complex.I * lam * chirpletTransform f (mulXSchwartz 1 g) t ξ lam :=
  (hasDerivAt_chirpletTransform_t f g t ξ lam).deriv

/-- Second partial derivative of `chirpletTransform f g t ξ lam` with respect to time `t`. -/
theorem hasDerivAt_deriv_t_chirpletTransform_t (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ) :
    HasDerivAt (fun t' : ℝ ↦ deriv (fun s : ℝ ↦ chirpletTransform f g s ξ lam) t')
      (chirpletTransform f (secondDerivSchwartz g) t ξ lam -
        4 * Real.pi * Complex.I * ξ * chirpletTransform f (derivSchwartz g) t ξ lam -
        2 * Real.pi * Complex.I * lam *
          chirpletTransform f (mulXSchwartz 1 (derivSchwartz g)) t ξ lam +
        (2 * Real.pi * Complex.I * ξ) ^ 2 * chirpletTransform f g t ξ lam +
        2 * (2 * Real.pi * Complex.I * ξ) * (2 * Real.pi * Complex.I * lam) *
          chirpletTransform f (mulXSchwartz 1 g) t ξ lam -
        2 * Real.pi * Complex.I * lam *
          chirpletTransform f (g + mulXSchwartz 1 (derivSchwartz g)) t ξ lam +
        (2 * Real.pi * Complex.I * lam) ^ 2 *
          chirpletTransform f (mulXSchwartz 2 g) t ξ lam) t := by
  have hfun : (fun t' : ℝ ↦ deriv (fun s : ℝ ↦ chirpletTransform f g s ξ lam) t') =
      fun t' : ℝ ↦ -chirpletTransform f (derivSchwartz g) t' ξ lam +
        2 * Real.pi * Complex.I * ξ * chirpletTransform f g t' ξ lam +
        2 * Real.pi * Complex.I * lam * chirpletTransform f (mulXSchwartz 1 g) t' ξ lam := by
    ext t'; exact deriv_chirpletTransform_t f g t' ξ lam
  rw [hfun]
  have hd1 := (hasDerivAt_chirpletTransform_t f (derivSchwartz g) t ξ lam).neg
  have hd2 := (hasDerivAt_chirpletTransform_t f g t ξ lam).const_mul (2 * Real.pi * Complex.I * ξ)
  have hd3 := (hasDerivAt_chirpletTransform_t f (mulXSchwartz 1 g) t ξ lam).const_mul
    (2 * Real.pi * Complex.I * lam)
  have hsum := (hd1.add hd2).add hd3
  rw [derivSchwartz_mulXSchwartz_one, mulXSchwartz_one_mulXSchwartz_one] at hsum
  convert hsum using 1
  simp only [secondDerivSchwartz_def]; ring

/-- `iteratedDeriv 2` in time of `chirpletTransform f g t ξ lam`. -/
theorem iteratedDeriv_two_chirpletTransform_t (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ chirpletTransform f g s ξ lam) t =
      chirpletTransform f (secondDerivSchwartz g) t ξ lam -
        4 * Real.pi * Complex.I * ξ * chirpletTransform f (derivSchwartz g) t ξ lam -
        2 * Real.pi * Complex.I * lam *
          chirpletTransform f (mulXSchwartz 1 (derivSchwartz g)) t ξ lam +
        (2 * Real.pi * Complex.I * ξ) ^ 2 * chirpletTransform f g t ξ lam +
        2 * (2 * Real.pi * Complex.I * ξ) * (2 * Real.pi * Complex.I * lam) *
          chirpletTransform f (mulXSchwartz 1 g) t ξ lam -
        2 * Real.pi * Complex.I * lam *
          chirpletTransform f (g + mulXSchwartz 1 (derivSchwartz g)) t ξ lam +
        (2 * Real.pi * Complex.I * lam) ^ 2 *
          chirpletTransform f (mulXSchwartz 2 g) t ξ lam := by
  rw [iteratedDeriv_succ', iteratedDeriv_one]
  exact (hasDerivAt_deriv_t_chirpletTransform_t f g t ξ lam).deriv

/-! ### Linear chirp derivative and reassignment identities -/

/-- Integrability of the product of a temperate-growth function and a Schwartz function. -/
private theorem integrable_mul_schwartz {w : ℝ → ℂ} (hw : w.HasTemperateGrowth) (φ : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦ w x * φ x) volume := by
  convert (SchwartzMap.smulLeftCLM ℂ w φ).integrable (μ := volume) using 1
  ext x; simp [SchwartzMap.smulLeftCLM_apply_apply hw]

/-- Integral of the derivative of any Schwartz function over `ℝ` is zero. -/
private theorem integral_deriv_schwartz_eq_zero (Φ : 𝓢(ℝ, ℂ)) :
    ∫ x : ℝ, deriv (⇑Φ) x = 0 := by
  have hbnd : ∀ x : ℝ, x ≠ 0 → ‖Φ x‖ ≤ SchwartzMap.seminorm ℝ 1 0 Φ * |x|⁻¹ := by
    intro x hx
    have h1 := SchwartzMap.le_seminorm ℝ 1 0 Φ x
    rw [norm_iteratedFDeriv_zero, pow_one, Real.norm_eq_abs] at h1
    calc ‖Φ x‖ = (|x| * ‖Φ x‖) * |x|⁻¹ := by
          rw [mul_comm |x|, mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hx), mul_one]
      _ ≤ SchwartzMap.seminorm ℝ 1 0 Φ * |x|⁻¹ := mul_le_mul_of_nonneg_right h1 (by positivity)
  have hzero_top : Tendsto (fun x : ℝ ↦ SchwartzMap.seminorm ℝ 1 0 Φ * |x|⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_abs_atTop_atTop).const_mul
      (SchwartzMap.seminorm ℝ 1 0 Φ)
  have hzero_bot : Tendsto (fun x : ℝ ↦ SchwartzMap.seminorm ℝ 1 0 Φ * |x|⁻¹) atBot (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_abs_atBot_atTop).const_mul
      (SchwartzMap.seminorm ℝ 1 0 Φ)
  have hlim_top : Tendsto (⇑Φ) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hzero_top
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx; exact hbnd x hx
  have hlim_bot : Tendsto (⇑Φ) atBot (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hzero_bot
    filter_upwards [eventually_ne_atBot (0 : ℝ)] with x hx; exact hbnd x hx
  simpa [derivSchwartz_apply] using MeasureTheory.integral_of_hasDerivAt_of_tendsto
    (fun x ↦ Φ.hasDerivAt x) ((derivSchwartz Φ).integrable (μ := volume)) hlim_bot hlim_top

/-- Integration-by-parts identity for the chirplet transform of a pure linear chirp paired with
`derivSchwartz g`. -/
private theorem chirpletTransform_linearChirp_derivSchwartz (g : 𝓢(ℝ, ℂ)) (ξ₀ lam₀ t ξ lam : ℝ) :
    chirpletTransform (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution
      (derivSchwartz g) t ξ lam =
      -(2 * Real.pi * Complex.I * (ξ₀ + lam₀ * t - ξ) *
          chirpletTransform (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution
            g t ξ lam +
        2 * Real.pi * Complex.I * (lam₀ - lam) *
          chirpletTransform (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution
            (mulXSchwartz 1 g) t ξ lam) := by
  rw [chirpletTransform_hasTemperateGrowth_apply, chirpletTransform_hasTemperateGrowth_apply,
    chirpletTransform_hasTemperateGrowth_apply]
  let φ : 𝓢(ℝ, ℂ) := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap
    (SchwartzMap.compSubConstCLM ℂ t g)
  let E : ℝ → ℂ := fun x : ℝ ↦ linearChirp ξ₀ lam₀ x *
    Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
      Real.pi * Complex.I * lam * (x - t) ^ 2)
  have h1 : (∫ x : ℝ, linearChirp ξ₀ lam₀ x * star (derivSchwartz g (x - t)) *
      Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
        Real.pi * Complex.I * lam * (x - t) ^ 2)) =
      ∫ x : ℝ, E x * deriv (⇑φ) x := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [E]
    have hφ_deriv : deriv (⇑φ) x = star (deriv g (x - t)) := by
      have hg : HasDerivAt (fun y : ℝ ↦ g y) (deriv (⇑g) (x - t)) (x - t) := g.hasDerivAt (x - t)
      have hsub : HasDerivAt (fun y : ℝ ↦ y - t) 1 x := (hasDerivAt_id x).sub_const t
      have hcomp := hg.scomp x hsub
      have hconj := Complex.conjCLE.hasFDerivAt (x := g (x - t))
      have hfun : (⇑φ) = fun y : ℝ ↦ star (g (y - t)) := by
        ext y; simp [φ, SchwartzMap.postcompCLM_apply, SchwartzMap.compSubConstCLM_apply]
      rw [hfun]
      have hd : HasDerivAt (fun y : ℝ ↦ star (g (y - t))) (star (deriv (⇑g) (x - t))) x := by
        simpa [Function.comp_def, Complex.conjCLE_apply] using hconj.comp_hasDerivAt x hcomp
      exact hd.deriv
    rw [hφ_deriv, derivSchwartz_apply]; ring
  have hE_deriv : ∀ x : ℝ, HasDerivAt E
      ((2 * Real.pi * Complex.I * (ξ₀ + lam₀ * t - ξ) +
        2 * Real.pi * Complex.I * (lam₀ - lam) * ((x - t : ℝ) : ℂ)) * E x) x := by
    intro x
    have hx : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have hxt : HasDerivAt (fun y : ℝ ↦ ((y - t : ℝ) : ℂ)) 1 x := by
      simpa using hx.sub_const (t : ℂ)
    have h1' : HasDerivAt
        (fun y : ℝ ↦ 2 * Real.pi * Complex.I * ξ₀ * y + Real.pi * Complex.I * lam₀ * y ^ 2)
        (2 * Real.pi * Complex.I * ξ₀ * 1 +
          Real.pi * Complex.I * lam₀ * (2 * (x : ℂ) ^ 1 * 1)) x :=
      (hx.const_mul (2 * Real.pi * Complex.I * ξ₀)).add
        ((hx.pow 2).const_mul (Real.pi * Complex.I * lam₀))
    have h2' : HasDerivAt
        (fun y : ℝ ↦ -2 * Real.pi * Complex.I * ξ * ((y - t : ℝ) : ℂ) -
          Real.pi * Complex.I * lam * ((y - t : ℝ) : ℂ) ^ 2)
        (-2 * Real.pi * Complex.I * ξ * 1 -
          Real.pi * Complex.I * lam * (2 * ((x - t : ℝ) : ℂ) ^ 1 * 1)) x :=
      (hxt.const_mul (-2 * Real.pi * Complex.I * ξ)).sub
        ((hxt.pow 2).const_mul (Real.pi * Complex.I * lam))
    have hprod := h1'.cexp.mul h2'.cexp
    have hE_eq : E = (fun y : ℝ ↦ Complex.exp
        (2 * Real.pi * Complex.I * ξ₀ * y + Real.pi * Complex.I * lam₀ * y ^ 2)) *
        (fun y : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * ξ * ((y - t : ℝ) : ℂ) -
          Real.pi * Complex.I * lam * ((y - t : ℝ) : ℂ) ^ 2)) := by
      ext y; simp [E, linearChirp_apply]
    rw [hE_eq]
    convert hprod using 1
    simp only [Pi.mul_apply, Complex.ofReal_sub]; ring
  have hE_temp : E.HasTemperateGrowth := by
    have hchirp_mod : (fun x : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
        Real.pi * Complex.I * lam * (x - t) ^ 2)).HasTemperateGrowth := by
      have heq : (fun x : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
          Real.pi * Complex.I * lam * (x - t) ^ 2)) =
          fun x : ℝ ↦ Complex.exp (Complex.I *
            ((-2 * Real.pi * ξ * (x - t) - Real.pi * lam * (x - t) ^ 2 : ℝ) : ℂ)) := by
        ext x; congr 1; push_cast; ring
      rw [heq]
      exact hasTemperateGrowth_cexp_I_mul_real (by fun_prop)
    exact (hasTemperateGrowth_linearChirp ξ₀ lam₀).mul hchirp_mod
  let Φ₁ : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ E φ
  let coeff : ℝ → ℂ := fun x : ℝ ↦
    (2 * Real.pi * Complex.I * (ξ₀ + lam₀ * t - ξ) +
      2 * Real.pi * Complex.I * (lam₀ - lam) * ((x - t : ℝ) : ℂ)) * E x
  have hsum_int : (∫ x : ℝ, coeff x * φ x) + (∫ x : ℝ, E x * deriv (⇑φ) x) = 0 := by
    have hint1 : Integrable (fun x : ℝ ↦ coeff x * φ x) volume :=
      integrable_mul_schwartz (by dsimp only [coeff]; fun_prop) φ
    have hint2 : Integrable (fun x : ℝ ↦ E x * deriv (⇑φ) x) volume := by
      simpa [derivSchwartz_apply] using integrable_mul_schwartz hE_temp (derivSchwartz φ)
    rw [← integral_add hint1 hint2]
    have hderiv_eq : (fun x : ℝ ↦ coeff x * φ x + E x * deriv (⇑φ) x) = deriv (⇑Φ₁) := by
      ext x
      have hfun : (⇑Φ₁) = E * ⇑φ := by
        ext y; simp [Φ₁, SchwartzMap.smulLeftCLM_apply_apply hE_temp]
      have hd := (hE_deriv x).mul (φ.hasDerivAt x)
      rw [← hfun] at hd; exact hd.deriv.symm
    rw [hderiv_eq, integral_deriv_schwartz_eq_zero Φ₁]
  rw [h1, eq_neg_of_add_eq_zero_right hsum_int]
  congr 1
  have hint_a : Integrable (fun x : ℝ ↦
      (2 * Real.pi * Complex.I * (ξ₀ + lam₀ * t - ξ)) *
        (linearChirp ξ₀ lam₀ x * star (g (x - t)) *
          Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
            Real.pi * Complex.I * lam * (x - t) ^ 2))) volume := by
    convert (integrable_mul_schwartz hE_temp φ).const_mul
      (2 * Real.pi * Complex.I * (ξ₀ + lam₀ * t - ξ)) using 1
    ext x
    simp only [E, φ, SchwartzMap.postcompCLM_apply, SchwartzMap.compSubConstCLM_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.star_def]
    ring
  have hint_b : Integrable (fun x : ℝ ↦
      (2 * Real.pi * Complex.I * (lam₀ - lam)) *
        (linearChirp ξ₀ lam₀ x * star (mulXSchwartz 1 g (x - t)) *
          Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
            Real.pi * Complex.I * lam * (x - t) ^ 2))) volume := by
    let φx : 𝓢(ℝ, ℂ) := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap
      (SchwartzMap.compSubConstCLM ℂ t (mulXSchwartz 1 g))
    convert (integrable_mul_schwartz hE_temp φx).const_mul
      (2 * Real.pi * Complex.I * (lam₀ - lam)) using 1
    ext x
    simp only [E, φx, SchwartzMap.postcompCLM_apply, SchwartzMap.compSubConstCLM_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.star_def]
    ring
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hint_a hint_b]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [coeff, E]
  have hφx : φ x = star (g (x - t)) := by
    simp [φ, SchwartzMap.postcompCLM_apply, SchwartzMap.compSubConstCLM_apply]
  have hstar_x : star (mulXSchwartz 1 g (x - t)) = ((x - t : ℝ) : ℂ) * star (g (x - t)) := by
    simp [mulXSchwartz_apply]
  rw [hφx, hstar_x]; ring

/-- Helper `2 * Real.pi * Complex.I ≠ 0`. -/
private theorem two_pi_I_ne_zero : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

/-- Time derivative of the chirplet transform of a pure linear chirp (`arxiv.tex:413`). -/
theorem hasDerivAt_chirpletTransform_linearChirp_t (g : 𝓢(ℝ, ℂ)) (ξ₀ lam₀ t ξ lam : ℝ) :
    HasDerivAt
      (fun t' : ℝ ↦ chirpletTransform
        (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution g t' ξ lam)
      ((2 * Real.pi * Complex.I * ξ₀ + 2 * Real.pi * Complex.I * lam₀ * t) *
          chirpletTransform
            (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution g t ξ lam +
        2 * Real.pi * Complex.I * lam₀ *
          chirpletTransform
            (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution
            (mulXSchwartz 1 g) t ξ lam) t := by
  have hd := hasDerivAt_chirpletTransform_t
    (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution g t ξ lam
  rw [chirpletTransform_linearChirp_derivSchwartz] at hd
  convert hd using 1
  ring

/-- Exact chirp-rate quotient identity for a pure linear chirp (`arxiv.tex:427`). -/
theorem linearChirp_chirpRate_formula (g : 𝓢(ℝ, ℂ)) (ξ₀ lam₀ t ξ lam : ℝ)
    (hT : chirpletTransform
      (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution g t ξ lam ≠ 0)
    (hden : (2 * Real.pi * Complex.I -
      deriv (fun s : ℝ ↦
        deriv (fun ξ' : ℝ ↦ chirpletTransform
          (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution g s ξ' lam) ξ /
        chirpletTransform
          (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution g s ξ lam) t) ≠ 0) :
    (lam₀ : ℂ) =
      deriv (fun s : ℝ ↦
        deriv (fun r : ℝ ↦ chirpletTransform
          (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution g r ξ lam) s /
        chirpletTransform
          (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution g s ξ lam) t /
      (2 * Real.pi * Complex.I -
        deriv (fun s : ℝ ↦
          deriv (fun ξ' : ℝ ↦ chirpletTransform
            (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution g s ξ' lam) ξ /
          chirpletTransform
            (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution g s ξ lam) t) := by
  let f₀ : 𝓢'(ℝ, ℂ) := (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution
  have hev_T : ∀ᶠ s in 𝓝 t, chirpletTransform f₀ g s ξ lam ≠ 0 :=
    (hasDerivAt_chirpletTransform_t f₀ g t ξ lam).continuousAt.eventually_ne hT
  have h1_ev : (fun s : ℝ ↦ deriv (fun r : ℝ ↦ chirpletTransform f₀ g r ξ lam) s /
      chirpletTransform f₀ g s ξ lam) =ᶠ[𝓝 t]
      fun s : ℝ ↦ (2 * Real.pi * Complex.I * ξ₀ + 2 * Real.pi * Complex.I * lam₀ * s) +
        (2 * Real.pi * Complex.I * lam₀) *
          (chirpletTransform f₀ (mulXSchwartz 1 g) s ξ lam / chirpletTransform f₀ g s ξ lam) := by
    filter_upwards [hev_T] with s hs
    rw [(hasDerivAt_chirpletTransform_linearChirp_t g ξ₀ lam₀ s ξ lam).deriv]
    dsimp only [f₀] at hs ⊢
    rw [add_div, mul_div_cancel_right₀ _ hs, mul_div_assoc]
  have h2 : (fun s : ℝ ↦ deriv (fun ξ' : ℝ ↦ chirpletTransform f₀ g s ξ' lam) ξ /
      chirpletTransform f₀ g s ξ lam) =
      fun s : ℝ ↦ (-2 * Real.pi * Complex.I) *
        (chirpletTransform f₀ (mulXSchwartz 1 g) s ξ lam / chirpletTransform f₀ g s ξ lam) := by
    ext s; rw [deriv_chirpletTransform_xi]; ring
  have hdiff_ratio : DifferentiableAt ℝ
      (fun s : ℝ ↦ chirpletTransform f₀ (mulXSchwartz 1 g) s ξ lam /
        chirpletTransform f₀ g s ξ lam) t :=
    (hasDerivAt_chirpletTransform_t f₀ (mulXSchwartz 1 g) t ξ lam).differentiableAt.div
      (hasDerivAt_chirpletTransform_t f₀ g t ξ lam).differentiableAt hT
  have hd_lin : HasDerivAt
      (fun s : ℝ ↦ (2 * Real.pi * Complex.I * ξ₀ + 2 * Real.pi * Complex.I * lam₀ * s))
      (2 * Real.pi * Complex.I * lam₀) t := by
    have ht : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    convert (ht.const_mul (2 * Real.pi * Complex.I * lam₀)).const_add
      (2 * Real.pi * Complex.I * ξ₀) using 1; ring
  have hd_num : deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ chirpletTransform f₀ g r ξ lam) s /
      chirpletTransform f₀ g s ξ lam) t =
      2 * Real.pi * Complex.I * lam₀ *
        (1 + deriv (fun s : ℝ ↦ chirpletTransform f₀ (mulXSchwartz 1 g) s ξ lam /
          chirpletTransform f₀ g s ξ lam) t) := by
    rw [h1_ev.deriv_eq]
    have hd_all := hd_lin.add (hdiff_ratio.hasDerivAt.const_mul (2 * Real.pi * Complex.I * lam₀))
    change deriv ((fun s : ℝ ↦ (2 * Real.pi * Complex.I * ξ₀ +
        2 * Real.pi * Complex.I * lam₀ * s)) +
      fun s : ℝ ↦ (2 * Real.pi * Complex.I * lam₀) *
        (chirpletTransform f₀ (mulXSchwartz 1 g) s ξ lam / chirpletTransform f₀ g s ξ lam)) t = _
    rw [hd_all.deriv]; ring
  have hd_den : 2 * Real.pi * Complex.I -
      deriv (fun s : ℝ ↦ deriv (fun ξ' : ℝ ↦ chirpletTransform f₀ g s ξ' lam) ξ /
        chirpletTransform f₀ g s ξ lam) t =
      2 * Real.pi * Complex.I *
        (1 + deriv (fun s : ℝ ↦ chirpletTransform f₀ (mulXSchwartz 1 g) s ξ lam /
          chirpletTransform f₀ g s ξ lam) t) := by
    rw [h2, (hdiff_ratio.hasDerivAt.const_mul (-2 * Real.pi * Complex.I)).deriv]; ring
  change _ = deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ chirpletTransform f₀ g r ξ lam) s /
      chirpletTransform f₀ g s ξ lam) t /
    (2 * Real.pi * Complex.I -
      deriv (fun s : ℝ ↦ deriv (fun ξ' : ℝ ↦ chirpletTransform f₀ g s ξ' lam) ξ /
        chirpletTransform f₀ g s ξ lam) t)
  rw [eq_div_iff hden, hd_num, hd_den]; ring

/-- Exact instantaneous-frequency formula for a pure linear chirp (`arxiv.tex:432`). -/
theorem linearChirp_freq_formula (g : 𝓢(ℝ, ℂ)) (ξ₀ lam₀ t ξ lam : ℝ)
    (hT : chirpletTransform
      (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution g t ξ lam ≠ 0) :
    ((ξ₀ + lam₀ * t : ℝ) : ℂ) =
      (deriv (fun s : ℝ ↦ chirpletTransform
          (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution g s ξ lam) t -
        2 * Real.pi * Complex.I * lam₀ *
          chirpletTransform
            (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution
            (mulXSchwartz 1 g) t ξ lam) /
      (2 * Real.pi * Complex.I *
        chirpletTransform
          (hasTemperateGrowth_linearChirp ξ₀ lam₀).toTemperedDistribution g t ξ lam) := by
  rw [(hasDerivAt_chirpletTransform_linearChirp_t g ξ₀ lam₀ t ξ lam).deriv,
    eq_div_iff (mul_ne_zero two_pi_I_ne_zero hT)]
  push_cast; ring

/-! ### Reassignment operators and synchrosqueezed chirplet transform (Definition 4) -/

/-- The chirp-rate reassignment operator `μ_f^{(g)}(t, ξ, λ)` (`arxiv.tex:445`). -/
def chirpRateReassign (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ) : ℝ :=
  ((chirpletTransform f g t ξ lam *
      iteratedDeriv 2 (fun s : ℝ ↦ chirpletTransform f g s ξ lam) t -
    deriv (fun s : ℝ ↦ chirpletTransform f g s ξ lam) t ^ 2) /
    (2 * Real.pi * Complex.I * chirpletTransform f g t ξ lam ^ 2 +
      2 * Real.pi * Complex.I *
        (chirpletTransform f g t ξ lam *
          deriv (fun s : ℝ ↦ chirpletTransform f (mulXSchwartz 1 g) s ξ lam) t -
        chirpletTransform f (mulXSchwartz 1 g) t ξ lam *
          deriv (fun s : ℝ ↦ chirpletTransform f g s ξ lam) t))).re

/-- Definitional equation for `chirpRateReassign`. -/
theorem chirpRateReassign_def (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ) :
    chirpRateReassign f g t ξ lam =
      ((chirpletTransform f g t ξ lam *
          iteratedDeriv 2 (fun s : ℝ ↦ chirpletTransform f g s ξ lam) t -
        deriv (fun s : ℝ ↦ chirpletTransform f g s ξ lam) t ^ 2) /
        (2 * Real.pi * Complex.I * chirpletTransform f g t ξ lam ^ 2 +
          2 * Real.pi * Complex.I *
            (chirpletTransform f g t ξ lam *
              deriv (fun s : ℝ ↦ chirpletTransform f (mulXSchwartz 1 g) s ξ lam) t -
            chirpletTransform f (mulXSchwartz 1 g) t ξ lam *
              deriv (fun s : ℝ ↦ chirpletTransform f g s ξ lam) t))).re := by
  rw [chirpRateReassign]

/-- The frequency reassignment operator `ω_f^{(g)}(t, ξ, λ)` (`arxiv.tex:440`). -/
def freqReassign (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ) : ℝ :=
  ((deriv (fun s : ℝ ↦ chirpletTransform f g s ξ lam) t -
      2 * Real.pi * Complex.I * chirpRateReassign f g t ξ lam *
        chirpletTransform f (mulXSchwartz 1 g) t ξ lam) /
    (2 * Real.pi * Complex.I * chirpletTransform f g t ξ lam)).re

/-- Definitional equation for `freqReassign`. -/
theorem freqReassign_def (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ) :
    freqReassign f g t ξ lam =
      ((deriv (fun s : ℝ ↦ chirpletTransform f g s ξ lam) t -
          2 * Real.pi * Complex.I * chirpRateReassign f g t ξ lam *
            chirpletTransform f (mulXSchwartz 1 g) t ξ lam) /
        (2 * Real.pi * Complex.I * chirpletTransform f g t ξ lam)).re := by
  rw [freqReassign]

/-- The derivative-free numerator `M_1` for `μ_f^{(g)}(t, ξ, λ)` (`arxiv.tex:481`). -/
def sctNumerM1 (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ) : ℂ :=
  chirpletTransform f g t ξ lam * chirpletTransform f (secondDerivSchwartz g) t ξ lam -
    4 * Real.pi * Complex.I * lam * chirpletTransform f g t ξ lam *
      chirpletTransform f (mulXSchwartz 1 (derivSchwartz g)) t ξ lam -
    2 * Real.pi * Complex.I * lam * chirpletTransform f g t ξ lam ^ 2 +
    (2 * Real.pi * Complex.I * lam) ^ 2 * chirpletTransform f g t ξ lam *
      chirpletTransform f (mulXSchwartz 2 g) t ξ lam -
    chirpletTransform f (derivSchwartz g) t ξ lam ^ 2 -
    (2 * Real.pi * Complex.I * lam) ^ 2 * chirpletTransform f (mulXSchwartz 1 g) t ξ lam ^ 2 +
    4 * Real.pi * Complex.I * lam * chirpletTransform f (derivSchwartz g) t ξ lam *
      chirpletTransform f (mulXSchwartz 1 g) t ξ lam

/-- Definitional equation for `sctNumerM1`. -/
theorem sctNumerM1_def (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ) :
    sctNumerM1 f g t ξ lam =
      chirpletTransform f g t ξ lam * chirpletTransform f (secondDerivSchwartz g) t ξ lam -
        4 * Real.pi * Complex.I * lam * chirpletTransform f g t ξ lam *
          chirpletTransform f (mulXSchwartz 1 (derivSchwartz g)) t ξ lam -
        2 * Real.pi * Complex.I * lam * chirpletTransform f g t ξ lam ^ 2 +
        (2 * Real.pi * Complex.I * lam) ^ 2 * chirpletTransform f g t ξ lam *
          chirpletTransform f (mulXSchwartz 2 g) t ξ lam -
        chirpletTransform f (derivSchwartz g) t ξ lam ^ 2 -
        (2 * Real.pi * Complex.I * lam) ^ 2 *
          chirpletTransform f (mulXSchwartz 1 g) t ξ lam ^ 2 +
        4 * Real.pi * Complex.I * lam * chirpletTransform f (derivSchwartz g) t ξ lam *
          chirpletTransform f (mulXSchwartz 1 g) t ξ lam := by
  rw [sctNumerM1]

/-- The derivative-free denominator `M_2` for `μ_f^{(g)}(t, ξ, λ)` (`arxiv.tex:484`). -/
def sctDenomM2 (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ) : ℂ :=
  -2 * Real.pi * Complex.I * chirpletTransform f g t ξ lam *
      chirpletTransform f (mulXSchwartz 1 (derivSchwartz g)) t ξ lam +
    (2 * Real.pi * Complex.I) ^ 2 * lam * chirpletTransform f g t ξ lam *
      chirpletTransform f (mulXSchwartz 2 g) t ξ lam +
    2 * Real.pi * Complex.I * chirpletTransform f (mulXSchwartz 1 g) t ξ lam *
      chirpletTransform f (derivSchwartz g) t ξ lam -
    (2 * Real.pi * Complex.I) ^ 2 * lam * chirpletTransform f (mulXSchwartz 1 g) t ξ lam ^ 2

/-- Definitional equation for `sctDenomM2`. -/
theorem sctDenomM2_def (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ) :
    sctDenomM2 f g t ξ lam =
      -2 * Real.pi * Complex.I * chirpletTransform f g t ξ lam *
          chirpletTransform f (mulXSchwartz 1 (derivSchwartz g)) t ξ lam +
        (2 * Real.pi * Complex.I) ^ 2 * lam * chirpletTransform f g t ξ lam *
          chirpletTransform f (mulXSchwartz 2 g) t ξ lam +
        2 * Real.pi * Complex.I * chirpletTransform f (mulXSchwartz 1 g) t ξ lam *
          chirpletTransform f (derivSchwartz g) t ξ lam -
        (2 * Real.pi * Complex.I) ^ 2 * lam *
          chirpletTransform f (mulXSchwartz 1 g) t ξ lam ^ 2 := by
  rw [sctDenomM2]

/-- Derivative-free algebraic representation of the chirp-rate reassignment operator
`μ_f^{(g)}(t, ξ, λ) = Re(M_1 / M_2)` (`arxiv.tex:477`). -/
theorem chirpRateReassign_eq_derivativeFree (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ) :
    chirpRateReassign f g t ξ lam = (sctNumerM1 f g t ξ lam / sctDenomM2 f g t ξ lam).re := by
  rw [chirpRateReassign_def, sctNumerM1_def, sctDenomM2_def]
  simp only [deriv_chirpletTransform_t, iteratedDeriv_two_chirpletTransform_t]
  rw [derivSchwartz_mulXSchwartz_one, mulXSchwartz_one_mulXSchwartz_one,
    chirpletTransform_window_add]
  congr 2 <;> ring

/-- Derivative-free algebraic representation of the frequency reassignment operator
`ω_f^{(g)}(t, ξ, λ)` (`arxiv.tex:488`). -/
theorem freqReassign_eq_derivativeFree (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ)
    (hT : chirpletTransform f g t ξ lam ≠ 0) :
    freqReassign f g t ξ lam =
      ((ξ : ℂ) +
        (-chirpletTransform f (derivSchwartz g) t ξ lam +
          2 * Real.pi * Complex.I * lam * chirpletTransform f (mulXSchwartz 1 g) t ξ lam -
          2 * Real.pi * Complex.I * chirpRateReassign f g t ξ lam *
            chirpletTransform f (mulXSchwartz 1 g) t ξ lam) /
        (2 * Real.pi * Complex.I * chirpletTransform f g t ξ lam)).re := by
  rw [freqReassign_def, deriv_chirpletTransform_t]
  congr 1
  have hden := mul_ne_zero two_pi_I_ne_zero hT
  symm
  rw [eq_div_iff hden, add_mul, div_mul_cancel₀ _ hden]
  ring

/-- Equivalence between the denominator of `chirpRateReassign` and the logarithmic-derivative
form `2πi (1 + ∂_t (T^{(xg)} / T^{(g)})) (T^{(g)})²` (`arxiv.tex:1422-1424`). -/
theorem chirpRateReassign_denom_eq_logDeriv (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ)
    (hT : chirpletTransform f g t ξ lam ≠ 0) :
    2 * Real.pi * Complex.I * chirpletTransform f g t ξ lam ^ 2 +
      2 * Real.pi * Complex.I *
        (chirpletTransform f g t ξ lam *
          deriv (fun s : ℝ ↦ chirpletTransform f (mulXSchwartz 1 g) s ξ lam) t -
        chirpletTransform f (mulXSchwartz 1 g) t ξ lam *
          deriv (fun s : ℝ ↦ chirpletTransform f g s ξ lam) t) =
      2 * Real.pi * Complex.I *
        (1 + deriv (fun s : ℝ ↦ chirpletTransform f (mulXSchwartz 1 g) s ξ lam /
          chirpletTransform f g s ξ lam) t) *
        chirpletTransform f g t ξ lam ^ 2 := by
  have hT_d := hasDerivAt_chirpletTransform_t f g t ξ lam
  have hTx_d := hasDerivAt_chirpletTransform_t f (mulXSchwartz 1 g) t ξ lam
  have hratio := hTx_d.fun_div hT_d hT
  rw [hratio.deriv, hT_d.deriv, hTx_d.deriv]
  have hT2 : chirpletTransform f g t ξ lam ^ 2 ≠ 0 := pow_ne_zero 2 hT
  field_simp

/-- Logarithmic-derivative representation of the chirp-rate reassignment operator
`μ_f^{(g)}(t, ξ, λ)` (`arxiv.tex:437`). -/
theorem chirpRateReassign_eq_logDeriv (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ)
    (hT : chirpletTransform f g t ξ lam ≠ 0)
    (hden : 2 * Real.pi * Complex.I -
      deriv (fun s : ℝ ↦
        deriv (fun ξ' : ℝ ↦ chirpletTransform f g s ξ' lam) ξ /
        chirpletTransform f g s ξ lam) t ≠ 0) :
    chirpRateReassign f g t ξ lam =
      (deriv (fun s : ℝ ↦
        deriv (fun r : ℝ ↦ chirpletTransform f g r ξ lam) s /
        chirpletTransform f g s ξ lam) t /
      (2 * Real.pi * Complex.I -
        deriv (fun s : ℝ ↦
          deriv (fun ξ' : ℝ ↦ chirpletTransform f g s ξ' lam) ξ /
          chirpletTransform f g s ξ lam) t)).re := by
  rw [chirpRateReassign_def]
  congr 1
  have hT_d := hasDerivAt_chirpletTransform_t f g t ξ lam
  have hTx_d := hasDerivAt_chirpletTransform_t f (mulXSchwartz 1 g) t ξ lam
  have hTt_d := hasDerivAt_deriv_t_chirpletTransform_t f g t ξ lam
  have hnum_d := hTt_d.fun_div hT_d hT
  have hnum_eq : deriv (fun s : ℝ ↦
      deriv (fun r : ℝ ↦ chirpletTransform f g r ξ lam) s /
      chirpletTransform f g s ξ lam) t =
      (chirpletTransform f g t ξ lam *
        iteratedDeriv 2 (fun s : ℝ ↦ chirpletTransform f g s ξ lam) t -
      deriv (fun s : ℝ ↦ chirpletTransform f g s ξ lam) t ^ 2) /
      chirpletTransform f g t ξ lam ^ 2 := by
    rw [hnum_d.deriv, hT_d.deriv, iteratedDeriv_two_chirpletTransform_t]
    ring
  have hxi_eq : (fun s : ℝ ↦
      deriv (fun ξ' : ℝ ↦ chirpletTransform f g s ξ' lam) ξ /
      chirpletTransform f g s ξ lam) =
      fun s : ℝ ↦ (-2 * Real.pi * Complex.I) *
        (chirpletTransform f (mulXSchwartz 1 g) s ξ lam /
          chirpletTransform f g s ξ lam) := by
    ext s; rw [deriv_chirpletTransform_xi]; ring
  have hdiff_ratio : DifferentiableAt ℝ
      (fun s : ℝ ↦ chirpletTransform f (mulXSchwartz 1 g) s ξ lam /
        chirpletTransform f g s ξ lam) t :=
    hTx_d.differentiableAt.div hT_d.differentiableAt hT
  have hden_log : 2 * Real.pi * Complex.I -
      deriv (fun s : ℝ ↦
        deriv (fun ξ' : ℝ ↦ chirpletTransform f g s ξ' lam) ξ /
        chirpletTransform f g s ξ lam) t =
      2 * Real.pi * Complex.I *
        (1 + deriv (fun s : ℝ ↦
          chirpletTransform f (mulXSchwartz 1 g) s ξ lam /
          chirpletTransform f g s ξ lam) t) := by
    rw [hxi_eq, (hdiff_ratio.hasDerivAt.const_mul (-2 * Real.pi * Complex.I)).deriv]
    ring
  have hden_mul := chirpRateReassign_denom_eq_logDeriv f g t ξ lam hT
  rw [← hden_log] at hden_mul
  have hT2 : chirpletTransform f g t ξ lam ^ 2 ≠ 0 := pow_ne_zero 2 hT
  have hden_lhs : 2 * Real.pi * Complex.I * chirpletTransform f g t ξ lam ^ 2 +
      2 * Real.pi * Complex.I *
        (chirpletTransform f g t ξ lam *
          deriv (fun s : ℝ ↦ chirpletTransform f (mulXSchwartz 1 g) s ξ lam) t -
        chirpletTransform f (mulXSchwartz 1 g) t ξ lam *
          deriv (fun s : ℝ ↦ chirpletTransform f g s ξ lam) t) ≠ 0 := by
    rw [hden_mul]; exact mul_ne_zero hden hT2
  rw [div_eq_iff hden_lhs, hden_mul, ← mul_assoc, div_mul_cancel₀ _ hden, hnum_eq,
    div_mul_cancel₀ _ hT2]

/-- The rescaled approximate delta kernel `h_α(t) = α⁻¹ h(t / α)` (`arxiv.tex:456`). -/
def approxDelta (h : 𝓢(ℝ, ℂ)) (α t : ℝ) : ℂ := ((α : ℂ))⁻¹ * h (t / α)

/-- Pointwise evaluation of `approxDelta`. -/
@[simp]
theorem approxDelta_apply (h : 𝓢(ℝ, ℂ)) (α t : ℝ) :
    approxDelta h α t = ((α : ℂ))⁻¹ * h (t / α) := by rw [approxDelta]

/-- Integral preservation of `approxDelta` for `0 < α` (`arxiv.tex:456`). -/
theorem approxDelta_integral (h : 𝓢(ℝ, ℂ)) {α : ℝ} (hα : 0 < α) :
    ∫ t : ℝ, approxDelta h α t = ∫ t : ℝ, h t := by
  simp_rw [approxDelta_apply]
  rw [integral_const_mul, Measure.integral_comp_div (⇑h) α, abs_of_pos hα, Complex.real_smul,
    ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hα.ne'), one_mul]

/-- The synchrosqueezed chirplet transform (SCT) `S_f^{(g, α)}(t, ξ, λ)` with resolution `α`
(`Definition 4`, `arxiv.tex:454`). -/
def sctTransform (f : 𝓢'(ℝ, ℂ)) (g h : 𝓢(ℝ, ℂ)) (α t ξ lam : ℝ) : ℂ :=
  ∫ p : ℝ × ℝ, chirpletTransform f g t p.1 p.2 *
    approxDelta h α (ξ - freqReassign f g t p.1 p.2) *
    approxDelta h α (lam - chirpRateReassign f g t p.1 p.2)

/-- Definitional equation for `sctTransform`. -/
theorem sctTransform_def (f : 𝓢'(ℝ, ℂ)) (g h : 𝓢(ℝ, ℂ)) (α t ξ lam : ℝ) :
    sctTransform f g h α t ξ lam =
      ∫ p : ℝ × ℝ, chirpletTransform f g t p.1 p.2 *
        approxDelta h α (ξ - freqReassign f g t p.1 p.2) *
        approxDelta h α (lam - chirpRateReassign f g t p.1 p.2) := by rw [sctTransform]

/-- The time-frequency representation `𝔖_f^{(g, α)}(t, ξ)` associated with SCT via projection
along the chirp-rate axis (`Definition 4`, `arxiv.tex:460`). -/
def tfRepresentationSCT (f : 𝓢'(ℝ, ℂ)) (g h : 𝓢(ℝ, ℂ)) (α t ξ : ℝ) : ℝ :=
  ∫ lam : ℝ, ‖sctTransform f g h α t ξ lam‖

/-- Definitional equation for `tfRepresentationSCT`. -/
theorem tfRepresentationSCT_def (f : 𝓢'(ℝ, ℂ)) (g h : 𝓢(ℝ, ℂ)) (α t ξ : ℝ) :
    tfRepresentationSCT f g h α t ξ = ∫ lam : ℝ, ‖sctTransform f g h α t ξ lam‖ := by
  rw [tfRepresentationSCT]

/-- Nonnegativity of `tfRepresentationSCT`. -/
theorem tfRepresentationSCT_nonneg (f : 𝓢'(ℝ, ℂ)) (g h : 𝓢(ℝ, ℂ)) (α t ξ : ℝ) :
    0 ≤ tfRepresentationSCT f g h α t ξ := integral_nonneg fun _ ↦ norm_nonneg _

end Papers.arxiv_2112_01857
