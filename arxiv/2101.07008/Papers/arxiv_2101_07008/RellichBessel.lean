module

/- Source paper attribution (adapted work):
   Adapted from: Michael Ruzhansky and Bolys Sabitbek, "Hardy and Rellich inequalities with Bessel
   pairs", arXiv:2101.07008 (2021-01-18), https://arxiv.org/abs/2101.07008; published in
   Proc. Edinb. Math. Soc. 68 (2025), 825-842, DOI: 10.1017/S0013091524000051.
   Copyright (c) 2021-2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/ and
   https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5 of CC BY 4.0).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2101_07008.SecondOrderPicone

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral

/-!
# Rellich Inequalities with Bessel Pairs

Formalization of Section 3 of Michael Ruzhansky and Bolys Sabitbek, *"Hardy and Rellich
inequalities with Bessel pairs"* (`arXiv:2101.07008`), establishing weighted `L^p` Rellich
inequalities with Bessel pairs `(W, H)` via the second-order Picone identity and Green's second
identity, together with the `p = 2` corollary, the classical `L^2` Rellich inequality, and the
weighted `L^p` Mitidieri–Okazawa Rellich inequalities.

## Main declarations

* `Papers.arxiv_2101_07008.integral_laplacian_mul_eq_integral_mul_laplacian`: Green's second
  identity for a `C^2` function on an open set `Ω` against a `C^2` compactly supported test
  function `φ : 𝓓^{2}(Ω, ℝ)`.
* `Papers.arxiv_2101_07008.rellich_bessel`: Theorem 3.1, weighted `L^p` Rellich
  inequality `∫ x in Ω, H x * ‖u x‖ ^ p ∂μ ≤ ∫ x in Ω, W x * ‖Δ u x‖ ^ p ∂μ` for all
  `u : 𝓓^{2}(Ω, ℂ)` without nonvanishing assumptions on `u`.
* `Papers.arxiv_2101_07008.rellich_bessel_lintegral`: Theorem 3.1 in the literal `|Δ |u||^p`
  form via the extended Lebesgue integral `∫⁻`, valid unconditionally for all `u : 𝓓^{2}(Ω, ℂ)`.
* `Papers.arxiv_2101_07008.rellich_bessel_abs_of_integrableOn` and
  `Papers.arxiv_2101_07008.rellich_bessel_abs`: Bochner-integral `|Δ |u||^p` formulations of
  Theorem 3.1 under `IntegrableOn` (respectively `ContDiffOn ℝ 2 (fun y ↦ ‖u y‖) Ω`).
* `Papers.arxiv_2101_07008.rellich_bessel_sq`,
  `Papers.arxiv_2101_07008.rellich_bessel_sq_lintegral`,
  `Papers.arxiv_2101_07008.rellich_bessel_sq_abs_of_integrableOn`, and
  `Papers.arxiv_2101_07008.rellich_bessel_sq_abs`: Corollary 3.2 (`p = 2`) in both `‖Δ u‖^2` and
  `|Δ |u||^2` forms.
* `Papers.arxiv_2101_07008.rellich_mitidieri` and `Papers.arxiv_2101_07008.rellich_okazawa`:
  Corollary 3.5, weighted `L^p` Mitidieri Rellich inequality (3.9) and
  unweighted `L^p` Okazawa Rellich inequality (3.10) with optimal constants.
* `Papers.arxiv_2101_07008.rellich_classical`,
  `Papers.arxiv_2101_07008.rellich_classical_lintegral`,
  `Papers.arxiv_2101_07008.rellich_classical_abs_of_integrable`, and
  `Papers.arxiv_2101_07008.rellich_classical_abs`: Classical `L^2` Rellich inequality
  (Corollary 3.4) on `E \ {0}` for `dim E ≥ 5` in both `‖Δ u‖^2` and `|Δ |u||^2` forms.
* `Papers.arxiv_2101_07008.rellich_witness_five`: concrete non-vacuity witness on
  `EuclideanSpace ℝ (Fin 5)`.

## Source correspondence

* `main.tex`, Section 3, lines 559–677:
  Theorem 3.1 (`rellich_bessel_lintegral`, `rellich_bessel_abs_of_integrableOn`,
  `rellich_bessel_abs`, `rellich_bessel`), Corollary 3.2 (`rellich_bessel_sq_lintegral`,
  `rellich_bessel_sq_abs_of_integrableOn`, `rellich_bessel_sq_abs`, `rellich_bessel_sq`),
  Classical Rellich inequality / Corollary 3.4 (`rellich_classical_lintegral`,
  `rellich_classical_abs_of_integrable`, `rellich_classical_abs`, `rellich_classical`),
  and Corollary 3.5 (`rellich_mitidieri`, `rellich_okazawa`).

## Formalization Notes

* Theorem 3.1, Corollary 3.2, and Corollary 3.4 in `main.tex` state `|Δ |u||^p` (or `|Δ |u||^2`) on
  the left-hand side while Theorem 3.1 assumes `W ∈ C^2(Ω)` and `v ∈ C^2(Ω)` and applies `Δ` to
  `W |Δ v|^{p-2} Δ v`. For general complex-valued `u ∈ C^2_0(Ω)`, `|u|` need not be `C^2` at zeros
  of `u` (and `|Δ |u||^p` may have infinite integral when `p ≥ 2` and `{u = 0}` has codimension
  `2`). Using the extended nonnegative Lebesgue integral `∫⁻`, `rellich_bessel_lintegral`,
  `rellich_bessel_sq_lintegral`, and `rellich_classical_lintegral` prove the literal `|Δ |u||^p`
  / `|Δ |u||^2` inequalities unconditionally for all `u : 𝓓^{2}(Ω, ℂ)` (requiring only
  `ContDiffOn ℝ 2 (fun y ↦ W y * |Δ v y| ^ (p - 2) * Δ v y) Ω` in Theorem 3.1 / Corollary 3.2);
  `rellich_bessel_abs_of_integrableOn`, `rellich_bessel_sq_abs_of_integrableOn`, and
  `rellich_classical_abs_of_integrable` give the Bochner-integral `|Δ |u||^p` / `|Δ |u||^2` forms
  whenever the RHS is integrable (subsuming `rellich_bessel_abs`, `rellich_bessel_sq_abs`, and
  `rellich_classical_abs`), while `rellich_bessel`, `rellich_bessel_sq`, and `rellich_classical`
  give the unconditional Bochner-integral `‖Δ u‖^p` / `‖Δ u‖^2` forms (matching Corollary 3.5).
* In Corollary 3.5, the proof in `main.tex` writes `a` for `γ` on line 659 and omits
  the negative sign on `W |Δ v|^{p-2} Δ v` on line 663; `rellich_mitidieri` and `rellich_okazawa`
  verify the exact identity and inequalities.
-/

@[expose] public section

namespace Papers.arxiv_2101_07008

open Filter InnerProductSpace Laplacian MeasureTheory Set Topology
open scoped ContDiff Distributions Gradient Topology

section GreensIdentity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Green's second identity** for `v ∈ C^2(Ω)` against a `C^2` compactly supported test function
`φ : 𝓓^{2}(Ω, ℝ)`: `∫ x, Δ φ x * v x ∂μ = ∫ x, φ x * Δ v x ∂μ`. -/
theorem integral_laplacian_mul_eq_integral_mul_laplacian {Ω : TopologicalSpace.Opens E}
    {v : E → ℝ} (hv : ContDiffOn ℝ 2 v Ω) (φ : 𝓓^{2}(Ω, ℝ)) :
    ∫ x, Δ (φ : E → ℝ) x * v x ∂μ = ∫ x, (φ : E → ℝ) x * Δ v x ∂μ := by
  have hK : IsCompact (tsupport (φ : E → ℝ)) := φ.hasCompactSupport.isCompact
  obtain ⟨χ, hχ, -, hχ1, hχc, hχΩ⟩ :=
    hK.exists_contDiff_cutoff_eventuallyEq_one Ω.isOpen φ.tsupport_subset
  let V : E → ℝ := fun x ↦ χ x * v x
  have hV : ContDiff ℝ 2 V := by
    simpa only [V, smul_eq_mul] using
      hv.contDiff_smul_of_tsupport_subset Ω.isOpen (hχ.of_le (by simp)).contDiffOn hχΩ
  have hVc : HasCompactSupport V := hχc.mul_right
  have hφ : ContDiff ℝ 2 (φ : E → ℝ) := φ.contDiff
  have hφ1 : ContDiff ℝ 1 (φ : E → ℝ) := hφ.of_le (by norm_num)
  have hV1 : ContDiff ℝ 1 V := hV.of_le (by norm_num)
  have hg1 := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := μ) hV hφ1
    φ.hasCompactSupport
  have hg2 := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := μ) hφ hV1 hVc
  have hcomm : ∫ x, ⟪∇ V x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ = ∫ x, ⟪∇ (φ : E → ℝ) x, ∇ V x⟫_ℝ ∂μ :=
    integral_congr_ae (ae_of_all _ fun x ↦ real_inner_comm _ _)
  have hV_eq : ∀ x, Δ (φ : E → ℝ) x * V x = Δ (φ : E → ℝ) x * v x := fun x ↦ by
    by_cases hx : x ∈ tsupport (φ : E → ℝ)
    · have hVnear : V =ᶠ[𝓝 x] v := (hχ1 x hx).mono fun y hy ↦ by simp [V, hy]
      rw [hVnear.eq_of_nhds]
    · have hΔ0 : Δ (φ : E → ℝ) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hx (TauCeti.tsupport_laplacian_subset _ h)
      simp [hΔ0]
  have hΔV_eq : ∀ x, (φ : E → ℝ) x * Δ V x = (φ : E → ℝ) x * Δ v x := fun x ↦ by
    by_cases hx : x ∈ tsupport (φ : E → ℝ)
    · have hVnear : V =ᶠ[𝓝 x] v := (hχ1 x hx).mono fun y hy ↦ by simp [V, hy]
      rw [(laplacian_congr_nhds hVnear).eq_of_nhds]
    · have hφ0 : (φ : E → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [hφ0]
  have h_eq : ∫ x, Δ (φ : E → ℝ) x * V x ∂μ = ∫ x, (φ : E → ℝ) x * Δ V x ∂μ := by
    have h1 : ∫ x, V x * Δ (φ : E → ℝ) x ∂μ = ∫ x, (φ : E → ℝ) x * Δ V x ∂μ := by
      linarith [hg1, hg2, hcomm]
    simpa only [mul_comm] using h1
  simpa only [hV_eq, hΔV_eq] using h_eq

/-- Set-integral form of Green's second identity over `Ω` for `v ∈ C^2(Ω)` and
`φ : 𝓓^{2}(Ω, ℝ)`. -/
theorem setIntegral_laplacian_mul_eq_integral_mul_laplacian {Ω : TopologicalSpace.Opens E}
    {v : E → ℝ} (hv : ContDiffOn ℝ 2 v Ω) (φ : 𝓓^{2}(Ω, ℝ)) :
    ∫ x in (Ω : Set E), Δ (φ : E → ℝ) x * v x ∂μ =
      ∫ x in (Ω : Set E), (φ : E → ℝ) x * Δ v x ∂μ := by
  have hlhs : ∫ x in (Ω : Set E), Δ (φ : E → ℝ) x * v x ∂μ =
      ∫ x, Δ (φ : E → ℝ) x * v x ∂μ := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have hΔ0 : Δ (φ : E → ℝ) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦
        hx (φ.tsupport_subset (TauCeti.tsupport_laplacian_subset _ h))
    simp [hΔ0]
  have hrhs : ∫ x in (Ω : Set E), (φ : E → ℝ) x * Δ v x ∂μ =
      ∫ x, (φ : E → ℝ) x * Δ v x ∂μ := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have hφ0 : (φ : E → ℝ) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h)
    simp [hφ0]
  rw [hlhs, hrhs]
  exact integral_laplacian_mul_eq_integral_mul_laplacian hv φ

end GreensIdentity

section RellichBessel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma integrable_restrict_of_support_subset {μ : Measure E} {s t : Set E}
    (hst : s ⊆ t) (hs : MeasurableSet s) {f : E → ℝ}
    (hsupp : Function.support f ⊆ s) (hf : IntegrableOn f s μ) :
    Integrable f (μ.restrict t) := by
  rw [← integrableOn_iff_integrable_of_support_subset hsupp, IntegrableOn,
    Measure.restrict_restrict hs, Set.inter_eq_self_of_subset_left hst]
  exact hf

/-- Shared core for weighted `L^p` Rellich inequalities: given any nonnegative integrable majorant
`G` on `Ω` satisfying the regularized second-order Picone bound against `W * |Δ v|^{p-2} Δ v`,
we have `∫ x in Ω, H x * ‖u x‖ ^ p ∂μ ≤ ∫ x in Ω, G x ∂μ`. -/
private theorem rellich_bessel_of_bound [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : TopologicalSpace.Opens E} {W H v G : E → ℝ} {p : ℝ} (hp : 1 < p)
    (hW_cont : ContinuousOn W Ω)
    (hH_loc : LocallyIntegrableOn H Ω μ) (hH_nn : ∀ x ∈ Ω, 0 ≤ H x)
    (hv : ContDiffOn ℝ 2 v Ω) (hv_pos : ∀ x ∈ Ω, 0 < v x)
    (hΔv : ∀ᵐ x ∂(μ.restrict Ω), Δ v x < 0)
    (hq_cd : ContDiffOn ℝ 2 (fun y ↦ W y * |Δ v y| ^ (p - 2) * Δ v y) Ω)
    (hpde : ∀ x ∈ Ω, H x * v x ^ (p - 1) ≤ Δ (fun y ↦ W y * |Δ v y| ^ (p - 2) * Δ v y) x)
    (u : 𝓓^{2}(Ω, ℂ)) (hG_int : Integrable G (μ.restrict Ω)) (hG_nn : ∀ x ∈ Ω, 0 ≤ G x)
    (hG_lb : ∀ (ε : ℝ), 0 < ε → ∀ x ∈ Ω, Δ v x < 0 →
      -(W x * (ε ^ p * |Δ v x| ^ (p - 1) * Δ (fun y ↦ v y ^ (-(p - 1))) x)) ≤
        G x - Δ (fun y ↦ ((regMod ε u y) ^ p - ε ^ p) / v y ^ (p - 1)) x *
          (W x * |Δ v x| ^ (p - 2) * Δ v x)) :
    ∫ x in (Ω : Set E), H x * ‖u x‖ ^ p ∂μ ≤ ∫ x in (Ω : Set E), G x ∂μ := by
  classical
  let K : Set E := tsupport (u : E → ℂ)
  have hK_comp : IsCompact K := u.hasCompactSupport.isCompact
  have hK_sub : K ⊆ Ω := u.tsupport_subset
  have hp0 : 0 ≤ p := zero_le_one.trans hp.le
  let q : E → ℝ := fun y ↦ W y * |Δ v y| ^ (p - 2) * Δ v y
  have hv_rpow_cd : ContDiffOn ℝ 2 (fun y ↦ v y ^ (-(p - 1))) Ω :=
    hv.rpow_const_of_ne fun x hx ↦ (hv_pos x hx).ne'
  have hΔv_cont : ContinuousOn (Δ v) Ω := hv.continuousOn_laplacian Ω.isOpen
  have hΔvp_cont : ContinuousOn (fun y ↦ Δ (fun z ↦ v z ^ (-(p - 1))) y) Ω :=
    hv_rpow_cd.continuousOn_laplacian Ω.isOpen
  let err : E → ℝ := fun x ↦ ‖W x * |Δ v x| ^ (p - 1) * Δ (fun y ↦ v y ^ (-(p - 1))) x‖
  have herr_cont : ContinuousOn err Ω := ContinuousOn.norm <|
    (hW_cont.mul ((hΔv_cont.abs).rpow_const fun _ _ ↦ Or.inr (sub_pos.mpr hp).le)).mul hΔvp_cont
  have herr_int : IntegrableOn err K μ := (herr_cont.mono hK_sub).integrableOn_compact hK_comp
  let C_v : ℝ := ∫ x in K, err x ∂μ
  have hstep : ∀ k : ℕ,
      let ε : ℝ := (1 : ℝ) / (k + 1 : ℝ)
      ∫ x in (Ω : Set E), H x * ((regMod ε u x) ^ p - ε ^ p) ∂μ ≤
        ∫ x in (Ω : Set E), G x ∂μ + ε ^ p * C_v := by
    intro k ε
    have hε : 0 < ε := by positivity
    let φ : 𝓓^{2}(Ω, ℝ) :=
      regModQuotTestFunction p ε hε u.contDiff.contDiffOn u.hasCompactSupport u.tsupport_subset
        hv hv_pos
    have hgreen := setIntegral_laplacian_mul_eq_integral_mul_laplacian (μ := μ) hq_cd φ
    have hΔφ_int : Integrable (fun x ↦ Δ (φ : E → ℝ) x * q x) (μ.restrict Ω) := by
      have hcont : ContinuousOn (fun x ↦ Δ (φ : E → ℝ) x * q x) (tsupport (φ : E → ℝ)) :=
        (φ.contDiff.continuous_laplacian.continuousOn.mono φ.tsupport_subset).mul
          (hq_cd.continuousOn.mono φ.tsupport_subset)
      have hsupp : Function.support (fun x ↦ Δ (φ : E → ℝ) x * q x) ⊆ tsupport (φ : E → ℝ) := by
        intro x hx
        rw [Function.mem_support, ne_eq] at hx
        by_contra hxn
        have hΔ0 : Δ (φ : E → ℝ) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦ hxn (TauCeti.tsupport_laplacian_subset _ h)
        exact hx (by simp [hΔ0])
      exact integrable_restrict_of_support_subset φ.tsupport_subset
        φ.hasCompactSupport.isCompact.measurableSet hsupp
        (hcont.integrableOn_compact φ.hasCompactSupport.isCompact)
    let lb : E → ℝ := K.indicator fun x ↦ -(ε ^ p * err x)
    have hlb_int : Integrable lb (μ.restrict Ω) := by
      have h1 : Integrable (fun x ↦ -(ε ^ p * err x)) (μ.restrict K) :=
        (herr_int.const_mul (ε ^ p)).neg
      have h2 : Integrable lb μ := (integrable_indicator_iff hK_comp.measurableSet).mpr h1
      exact h2.mono_measure Measure.restrict_le_self
    have hlb_eval : ∫ x in (Ω : Set E), lb x ∂μ = -(ε ^ p * C_v) := by
      rw [setIntegral_indicator hK_comp.measurableSet, Set.inter_eq_right.mpr hK_sub,
        integral_neg, integral_const_mul]
    have hae : ∀ᵐ x ∂(μ.restrict Ω), lb x ≤ G x - Δ (φ : E → ℝ) x * q x := by
      refine (ae_restrict_iff' Ω.isOpen.measurableSet).mpr ?_
      filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp hΔv] with x hΔvx hxΩ
      by_cases hxK : x ∈ K
      · dsimp only [lb]
        rw [Set.indicator_of_mem hxK]
        have h1 := hG_lb ε hε x hxΩ (hΔvx hxΩ)
        have h2 : -(ε ^ p * err x) ≤
            -(W x * (ε ^ p * |Δ v x| ^ (p - 1) * Δ (fun y ↦ v y ^ (-(p - 1))) x)) := by
          have habs : W x * |Δ v x| ^ (p - 1) * Δ (fun y ↦ v y ^ (-(p - 1))) x ≤ err x := by
            dsimp [err]
            exact le_abs_self _
          have hmul := mul_le_mul_of_nonneg_left habs (Real.rpow_nonneg hε.le p)
          linarith
        exact h2.trans h1
      · dsimp only [lb]
        rw [Set.indicator_of_notMem hxK]
        have hΔφ0 : Δ (φ : E → ℝ) x = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro h
          exact hxK (tsupport_regMod_quot_subset p hε.le u v
            (TauCeti.tsupport_laplacian_subset _ h))
        rw [hΔφ0, zero_mul, sub_zero]
        exact hG_nn x hxΩ
    have h_err_lb : -(ε ^ p * C_v) ≤
        ∫ x in (Ω : Set E), G x ∂μ - ∫ x in (Ω : Set E), (φ : E → ℝ) x * Δ q x ∂μ := by
      calc -(ε ^ p * C_v)
          = ∫ x in (Ω : Set E), lb x ∂μ := hlb_eval.symm
        _ ≤ ∫ x in (Ω : Set E), (G x - Δ (φ : E → ℝ) x * q x) ∂μ :=
            integral_mono_ae hlb_int (hG_int.sub hΔφ_int) hae
        _ = ∫ x in (Ω : Set E), G x ∂μ - ∫ x in (Ω : Set E), Δ (φ : E → ℝ) x * q x ∂μ :=
            integral_sub hG_int hΔφ_int
        _ = ∫ x in (Ω : Set E), G x ∂μ - ∫ x in (Ω : Set E), (φ : E → ℝ) x * Δ q x ∂μ := by
            rw [hgreen]
    have hφ_ge : ∫ x in (Ω : Set E), H x * ((regMod ε u x) ^ p - ε ^ p) ∂μ ≤
        ∫ x in (Ω : Set E), (φ : E → ℝ) x * Δ q x ∂μ := by
      have hHε_int : Integrable (fun x ↦ H x * ((regMod ε u x) ^ p - ε ^ p)) (μ.restrict Ω) := by
        have hH_K : IntegrableOn H K μ := (hH_loc.mono_set hK_sub).integrableOn_isCompact hK_comp
        obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn
          ((((u.contDiff.continuous.norm.pow 2).add (continuous_const (y := ε ^ 2))).sqrt.rpow_const
            fun _ ↦ Or.inr hp0).sub (continuous_const (y := ε ^ p))).continuousOn
        have hK_int_mul : Integrable (fun x ↦ ((regMod ε u x) ^ p - ε ^ p) * H x)
            (μ.restrict K) := by
          refine hH_K.bdd_mul (c := M) ?_
            (ae_restrict_of_forall_mem hK_comp.measurableSet fun x hx ↦ ?_)
          · exact ((((u.contDiff.continuous.norm.pow 2).add
              (continuous_const (y := ε ^ 2))).sqrt.rpow_const
              fun _ ↦ Or.inr hp0).sub (continuous_const (y := ε ^ p))).aestronglyMeasurable
          · simpa [regMod_apply, regModSq_apply] using hM x hx
        have hK_int : Integrable (fun x ↦ H x * ((regMod ε u x) ^ p - ε ^ p)) (μ.restrict K) := by
          simpa only [mul_comm] using hK_int_mul
        have hsupp : Function.support (fun x ↦ H x * ((regMod ε u x) ^ p - ε ^ p)) ⊆ K := by
          intro x hx
          rw [Function.mem_support, ne_eq] at hx
          by_contra hxK
          have hu0 : u x = 0 := image_eq_zero_of_notMem_tsupport hxK
          apply hx
          simp [hu0, Real.sqrt_sq hε.le]
        exact integrable_restrict_of_support_subset hK_sub hK_comp.measurableSet hsupp hK_int
      have hφΔ_int : Integrable (fun x ↦ (φ : E → ℝ) x * Δ q x) (μ.restrict Ω) := by
        have hcont : ContinuousOn (fun x ↦ (φ : E → ℝ) x * Δ q x) (tsupport (φ : E → ℝ)) :=
          (φ.contDiff.continuous.continuousOn).mul
            ((hq_cd.continuousOn_laplacian Ω.isOpen).mono φ.tsupport_subset)
        have hsupp : Function.support (fun x ↦ (φ : E → ℝ) x * Δ q x) ⊆ tsupport (φ : E → ℝ) := by
          intro x hx
          rw [Function.mem_support, ne_eq] at hx
          by_contra hxn
          exact hx (by simp [image_eq_zero_of_notMem_tsupport hxn])
        exact integrable_restrict_of_support_subset φ.tsupport_subset
          φ.hasCompactSupport.isCompact.measurableSet hsupp
          (hcont.integrableOn_compact φ.hasCompactSupport.isCompact)
      refine integral_mono_ae hHε_int hφΔ_int ?_
      refine (ae_restrict_iff' Ω.isOpen.measurableSet).mpr (ae_of_all _ fun x hxΩ ↦ ?_)
      dsimp only
      have hφ_nn : 0 ≤ (φ : E → ℝ) x := by
        rw [regModQuotTestFunction_apply]
        refine div_nonneg (sub_nonneg.mpr ?_) (Real.rpow_nonneg (hv_pos x hxΩ).le _)
        have hle : ε ≤ regMod ε u x := by
          rw [regMod_apply, regModSq_apply]
          exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
        exact Real.rpow_le_rpow hε.le hle hp0
      have hcalc : H x * ((regMod ε u x) ^ p - ε ^ p) = (φ : E → ℝ) x * (H x * v x ^ (p - 1)) := by
        rw [regModQuotTestFunction_apply]
        have hvp : v x ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos (hv_pos x hxΩ) _).ne'
        field_simp
      rw [hcalc]
      exact mul_le_mul_of_nonneg_left (hpde x hxΩ) hφ_nn
    linarith [h_err_lb, hφ_ge]
  have hRHS_lim : Tendsto (fun k : ℕ ↦
      ∫ x in (Ω : Set E), G x ∂μ + ((1 : ℝ) / (k + 1 : ℝ)) ^ p * C_v)
      atTop (𝓝 (∫ x in (Ω : Set E), G x ∂μ)) := by
    have hε0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hp_lim : Tendsto (fun k : ℕ ↦ ((1 : ℝ) / (k + 1 : ℝ)) ^ p) atTop (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ ↦ t ^ p) 0 :=
        Real.continuousAt_rpow_const 0 p (Or.inr hp0)
      simpa [Function.comp_def, Real.zero_rpow (zero_lt_one.trans hp).ne'] using hc.tendsto.comp hε0
    simpa using tendsto_const_nhds.add (hp_lim.mul_const C_v)
  have hLHS_lim : Tendsto (fun k : ℕ ↦
      ∫ x in (Ω : Set E), H x * ((regMod ((1 : ℝ) / (k + 1 : ℝ)) u x) ^ p -
        ((1 : ℝ) / (k + 1 : ℝ)) ^ p) ∂μ)
      atTop (𝓝 (∫ x in (Ω : Set E), H x * ‖u x‖ ^ p ∂μ)) := by
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn
      ((((u.contDiff.continuous.norm.pow 2).add
        (continuous_const (y := (1 : ℝ)))).sqrt.rpow_const fun _ ↦ Or.inr hp0)).continuousOn
    let F : ℕ → E → ℝ := fun k x ↦
      H x * ((regMod ((1 : ℝ) / (k + 1 : ℝ)) u x) ^ p - ((1 : ℝ) / (k + 1 : ℝ)) ^ p)
    have hF_int : ∀ k : ℕ, Integrable (F k) (μ.restrict Ω) := fun k ↦ by
      let ε : ℝ := (1 : ℝ) / (k + 1 : ℝ)
      have hε : 0 < ε := by positivity
      have hH_K : IntegrableOn H K μ := (hH_loc.mono_set hK_sub).integrableOn_isCompact hK_comp
      have hsupp : Function.support (F k) ⊆ K := by
        intro x hx
        rw [Function.mem_support, ne_eq] at hx
        by_contra hxK
        have hu0 : u x = 0 := image_eq_zero_of_notMem_tsupport hxK
        apply hx
        have hreg0 : regMod ε u x = ε := regMod_of_eq_zero hε.le hu0
        change H x * ((regMod ε u x) ^ p - ε ^ p) = 0
        rw [hreg0, sub_self, mul_zero]
      have hK_mul : Integrable (fun x ↦ ((regMod ε u x) ^ p - ε ^ p) * H x) (μ.restrict K) := by
        obtain ⟨Mₖ, hMₖ⟩ := hK_comp.exists_bound_of_continuousOn
          ((((u.contDiff.continuous.norm.pow 2).add
            (continuous_const (y := ε ^ 2))).sqrt.rpow_const
            fun _ ↦ Or.inr hp0).sub (continuous_const (y := ε ^ p))).continuousOn
        refine hH_K.bdd_mul (c := Mₖ) ?_ ?_
        · exact ((((u.contDiff.continuous.norm.pow 2).add
            (continuous_const (y := ε ^ 2))).sqrt.rpow_const
            fun _ ↦ Or.inr hp0).sub (continuous_const (y := ε ^ p))).aestronglyMeasurable
        · exact ae_restrict_of_forall_mem hK_comp.measurableSet fun x hx ↦ by
            simpa [regMod_apply, regModSq_apply] using hMₖ x hx
      have hK_int : Integrable (F k) (μ.restrict K) := by
        simpa only [F, mul_comm] using hK_mul
      exact integrable_restrict_of_support_subset hK_sub hK_comp.measurableSet hsupp hK_int
    let bound : E → ℝ := K.indicator fun x ↦ H x * M
    have hbound_int : Integrable bound (μ.restrict Ω) := by
      have hH_K : IntegrableOn H K μ := (hH_loc.mono_set hK_sub).integrableOn_isCompact hK_comp
      have h1 : Integrable (fun x ↦ H x * M) (μ.restrict K) := hH_K.mul_const M
      have h2 : Integrable (K.indicator fun x ↦ H x * M) μ :=
        (integrable_indicator_iff hK_comp.measurableSet).mpr h1
      exact h2.mono_measure Measure.restrict_le_self
    refine tendsto_integral_of_dominated_convergence bound
      (fun k ↦ (hF_int k).aestronglyMeasurable) hbound_int ?_ ?_
    · intro k
      refine (ae_restrict_iff' Ω.isOpen.measurableSet).mpr (ae_of_all _ fun x hxΩ ↦ ?_)
      have hε : 0 < (1 : ℝ) / (k + 1 : ℝ) := by positivity
      have hε1 : (1 : ℝ) / (k + 1 : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      by_cases hxK : x ∈ K
      · have hHx : 0 ≤ H x := hH_nn x hxΩ
        have hle_reg : (1 : ℝ) / (k + 1 : ℝ) ≤ regMod ((1 : ℝ) / (k + 1 : ℝ)) u x := by
          rw [regMod_apply, regModSq_apply]
          exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
        have hdiff_nn : 0 ≤ (regMod ((1 : ℝ) / (k + 1 : ℝ)) u x) ^ p -
            ((1 : ℝ) / (k + 1 : ℝ)) ^ p :=
          sub_nonneg.mpr (Real.rpow_le_rpow hε.le hle_reg hp0)
        have hreg_le : (regMod ((1 : ℝ) / (k + 1 : ℝ)) u x) ^ p ≤ M := by
          have h1 : regMod ((1 : ℝ) / (k + 1 : ℝ)) u x ≤ regMod 1 u x := by
            rw [regMod_apply, regMod_apply, regModSq_apply, regModSq_apply]
            refine Real.sqrt_le_sqrt ?_
            nlinarith
          have h2 : (regMod ((1 : ℝ) / (k + 1 : ℝ)) u x) ^ p ≤ (regMod 1 u x) ^ p :=
            Real.rpow_le_rpow (regMod_nonneg _ u x) h1 hp0
          have h3 : (regMod 1 u x) ^ p ≤ M := by
            have := hM x hxK
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _)] at this
            simpa [regMod_apply, regModSq_apply] using this
          exact h2.trans h3
        have hdiff_le : (regMod ((1 : ℝ) / (k + 1 : ℝ)) u x) ^ p -
            ((1 : ℝ) / (k + 1 : ℝ)) ^ p ≤ M := by
          linarith [Real.rpow_nonneg hε.le p]
        have hprod_nn : 0 ≤ F k x := mul_nonneg hHx hdiff_nn
        change ‖F k x‖ ≤ bound x
        rw [Real.norm_eq_abs, abs_of_nonneg hprod_nn]
        simpa [F, bound, Set.indicator_of_mem hxK] using mul_le_mul_of_nonneg_left hdiff_le hHx
      · have hu0 : u x = 0 := image_eq_zero_of_notMem_tsupport hxK
        have hreg0 : regMod ((1 : ℝ) / (k + 1 : ℝ)) u x = (1 : ℝ) / (k + 1 : ℝ) :=
          regMod_of_eq_zero hε.le hu0
        have hF0 : H x * ((regMod ((1 : ℝ) / (k + 1 : ℝ)) u x) ^ p -
            ((1 : ℝ) / (k + 1 : ℝ)) ^ p) = 0 := by
          rw [hreg0, sub_self, mul_zero]
        rw [hF0, norm_zero, show bound x = 0 by simp [bound, Set.indicator_of_notMem hxK]]
    · refine ae_of_all _ fun x ↦ ?_
      have hε0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k + 1 : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hsq : Tendsto (fun k : ℕ ↦ ‖u x‖ ^ 2 + ((1 : ℝ) / (k + 1 : ℝ)) ^ 2) atTop
          (𝓝 (‖u x‖ ^ 2)) := by
        simpa using tendsto_const_nhds.add (hε0.pow 2)
      have hsqrt : Tendsto (fun k : ℕ ↦ regMod ((1 : ℝ) / (k + 1 : ℝ)) u x) atTop (𝓝 ‖u x‖) := by
        simpa [Function.comp_def, regMod_apply, regModSq_apply, Real.sqrt_sq (norm_nonneg (u x))]
          using Real.continuous_sqrt.continuousAt.tendsto.comp hsq
      have hrp1 : Tendsto (fun k : ℕ ↦ (regMod ((1 : ℝ) / (k + 1 : ℝ)) u x) ^ p) atTop
          (𝓝 (‖u x‖ ^ p)) := by
        simpa [Function.comp_def] using
          (Real.continuousAt_rpow_const _ _ (Or.inr hp0)).tendsto.comp hsqrt
      have hrp2 : Tendsto (fun k : ℕ ↦ ((1 : ℝ) / (k + 1 : ℝ)) ^ p) atTop (𝓝 0) := by
        simpa [Function.comp_def, Real.zero_rpow (zero_lt_one.trans hp).ne'] using
          (Real.continuousAt_rpow_const 0 p (Or.inr hp0)).tendsto.comp hε0
      simpa [F] using tendsto_const_nhds.mul (hrp1.sub hrp2)
  exact le_of_tendsto_of_tendsto hLHS_lim hRHS_lim (Eventually.of_forall hstep)

omit [FiniteDimensional ℝ E] in
/-- Integrability of `H x * ‖u x‖ ^ p` on `Ω` for `H ∈ L^1_{loc}(Ω)` and `u : 𝓓^{2}(Ω, ℂ)`. -/
private lemma integrable_H_mul_norm_rpow [BorelSpace E] {μ : Measure E}
    {Ω : TopologicalSpace.Opens E} {H : E → ℝ} {p : ℝ} (hp : 1 < p)
    (hH_loc : LocallyIntegrableOn H Ω μ) (u : 𝓓^{2}(Ω, ℂ)) :
    Integrable (fun x ↦ H x * ‖u x‖ ^ p) (μ.restrict Ω) := by
  let K : Set E := tsupport (u : E → ℂ)
  have hK_comp : IsCompact K := u.hasCompactSupport.isCompact
  have hK_sub : K ⊆ Ω := u.tsupport_subset
  have hp0 : 0 ≤ p := zero_le_one.trans hp.le
  have hH_K : IntegrableOn H K μ := (hH_loc.mono_set hK_sub).integrableOn_isCompact hK_comp
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn
    (u.contDiff.continuous.norm.rpow_const fun _ ↦ Or.inr hp0).continuousOn
  have hK_mul : Integrable (fun x ↦ ‖u x‖ ^ p * H x) (μ.restrict K) :=
    hH_K.bdd_mul (c := M)
      (u.contDiff.continuous.norm.rpow_const fun _ ↦ Or.inr hp0).aestronglyMeasurable
      (ae_restrict_of_forall_mem hK_comp.measurableSet hM)
  have hK_int : Integrable (fun x ↦ H x * ‖u x‖ ^ p) (μ.restrict K) := by
    simpa only [mul_comm] using hK_mul
  have hsupp : Function.support (fun x ↦ H x * ‖u x‖ ^ p) ⊆ K := by
    intro x hx
    rw [Function.mem_support, ne_eq] at hx
    by_contra hxK
    have hu0 : u x = 0 := image_eq_zero_of_notMem_tsupport hxK
    exact hx (by simp [hu0, Real.zero_rpow (zero_lt_one.trans hp).ne'])
  exact integrable_restrict_of_support_subset hK_sub hK_comp.measurableSet hsupp hK_int

/-- **Theorem 3.1 (Weighted `L^p` Rellich inequality with Bessel pair `(W, H)`)**.
If `1 < p`, `W` is continuous and nonnegative on `Ω`, `H ∈ L^1_{loc}(Ω)` is nonnegative on `Ω`,
`v ∈ C^2(Ω)` is positive with `-Δ v > 0` a.e. in `Ω`, and `W |Δ v|^{p-2} Δ v ∈ C^2(Ω)` satisfies
`Δ (W |Δ v|^{p-2} Δ v) ≥ H v^{p-1}` on `Ω`, then for all `u ∈ C^2_0(Ω, ℂ)` (`u : 𝓓^{2}(Ω, ℂ)`),
`∫ x in Ω, H x * ‖u x‖ ^ p ∂μ ≤ ∫ x in Ω, W x * ‖Δ u x‖ ^ p ∂μ`. -/
theorem rellich_bessel [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : TopologicalSpace.Opens E} {W H v : E → ℝ} {p : ℝ} (hp : 1 < p)
    (hW_cont : ContinuousOn W Ω) (hW_nn : ∀ x ∈ Ω, 0 ≤ W x)
    (hH_loc : LocallyIntegrableOn H Ω μ) (hH_nn : ∀ x ∈ Ω, 0 ≤ H x)
    (hv : ContDiffOn ℝ 2 v Ω) (hv_pos : ∀ x ∈ Ω, 0 < v x)
    (hΔv : ∀ᵐ x ∂(μ.restrict Ω), Δ v x < 0)
    (hq_cd : ContDiffOn ℝ 2 (fun y ↦ W y * |Δ v y| ^ (p - 2) * Δ v y) Ω)
    (hpde : ∀ x ∈ Ω, H x * v x ^ (p - 1) ≤ Δ (fun y ↦ W y * |Δ v y| ^ (p - 2) * Δ v y) x)
    (u : 𝓓^{2}(Ω, ℂ)) :
    ∫ x in (Ω : Set E), H x * ‖u x‖ ^ p ∂μ ≤
      ∫ x in (Ω : Set E), W x * ‖Δ (u : E → ℂ) x‖ ^ p ∂μ := by
  let K : Set E := tsupport (u : E → ℂ)
  have hK_comp : IsCompact K := u.hasCompactSupport.isCompact
  have hK_sub : K ⊆ Ω := u.tsupport_subset
  have hp0 : 0 ≤ p := zero_le_one.trans hp.le
  have hWΔu_int : Integrable (fun x ↦ W x * ‖Δ (u : E → ℂ) x‖ ^ p) (μ.restrict Ω) := by
    have hcont : ContinuousOn (fun x ↦ W x * ‖Δ (u : E → ℂ) x‖ ^ p) K :=
      (hW_cont.mono hK_sub).mul
        (u.contDiff.continuous_laplacian.norm.rpow_const fun _ ↦ Or.inr hp0).continuousOn
    have hsupp : Function.support (fun x ↦ W x * ‖Δ (u : E → ℂ) x‖ ^ p) ⊆ K := by
      intro x hx
      rw [Function.mem_support, ne_eq] at hx
      by_contra hxK
      have hΔ0 : Δ (u : E → ℂ) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hxK (TauCeti.tsupport_laplacian_subset _ h)
      apply hx
      simp [hΔ0, Real.zero_rpow (zero_lt_one.trans hp).ne']
    exact integrable_restrict_of_support_subset hK_sub hK_comp.measurableSet hsupp
      (hcont.integrableOn_compact hK_comp)
  refine rellich_bessel_of_bound hp hW_cont hH_loc hH_nn hv hv_pos hΔv hq_cd hpde u
    hWΔu_int (fun x hx ↦ mul_nonneg (hW_nn x hx) (Real.rpow_nonneg (norm_nonneg _) _))
    fun ε hε x hxΩ hΔvx ↦ ?_
  have hge := piconeSecondRegR_ge hp hε (u.contDiff.contDiffAt (x := x))
    (hv.contDiffAt (Ω.isOpen.mem_nhds hxΩ)) (hv_pos x hxΩ) hΔvx
  have hmul := mul_le_mul_of_nonneg_left hge (hW_nn x hxΩ)
  rw [piconeSecondRegR_apply] at hmul
  linarith

/-- **Theorem 3.1 (Literal `|Δ |u||^p` formulation via extended Lebesgue integral `∫⁻`)**:
valid unconditionally for all complex-valued `u ∈ C^2_0(Ω)` (`u : 𝓓^{2}(Ω, ℂ)`) without
requiring `‖u‖` to be `C^2` or `W * |Δ |u||^p` to be integrable. -/
theorem rellich_bessel_lintegral [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : TopologicalSpace.Opens E} {W H v : E → ℝ} {p : ℝ} (hp : 1 < p)
    (hW_cont : ContinuousOn W Ω) (hW_nn : ∀ x ∈ Ω, 0 ≤ W x)
    (hH_loc : LocallyIntegrableOn H Ω μ) (hH_nn : ∀ x ∈ Ω, 0 ≤ H x)
    (hv : ContDiffOn ℝ 2 v Ω) (hv_pos : ∀ x ∈ Ω, 0 < v x)
    (hΔv : ∀ᵐ x ∂(μ.restrict Ω), Δ v x < 0)
    (hq_cd : ContDiffOn ℝ 2 (fun y ↦ W y * |Δ v y| ^ (p - 2) * Δ v y) Ω)
    (hpde : ∀ x ∈ Ω, H x * v x ^ (p - 1) ≤ Δ (fun y ↦ W y * |Δ v y| ^ (p - 2) * Δ v y) x)
    (u : 𝓓^{2}(Ω, ℂ)) :
    ∫⁻ x in (Ω : Set E), ENNReal.ofReal (H x * ‖u x‖ ^ p) ∂μ ≤
      ∫⁻ x in (Ω : Set E), ENNReal.ofReal (W x * |Δ (fun y ↦ ‖u y‖) x| ^ p) ∂μ := by
  classical
  have hp0 : 0 ≤ p := zero_le_one.trans hp.le
  let g : E → ℝ := fun x ↦ if u x ≠ 0 then W x * |Δ (fun y ↦ ‖u y‖) x| ^ p else 0
  have hg_nn : ∀ x ∈ Ω, 0 ≤ g x := fun x hx ↦ by
    dsimp [g]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hW_nn x hx) (Real.rpow_nonneg (abs_nonneg _) _)
  have hg_le_rhs :
      ∫⁻ x in (Ω : Set E), ENNReal.ofReal (g x) ∂μ ≤
        ∫⁻ x in (Ω : Set E), ENNReal.ofReal (W x * |Δ (fun y ↦ ‖u y‖) x| ^ p) ∂μ := by
    refine lintegral_mono_ae ?_
    refine (ae_restrict_iff' Ω.isOpen.measurableSet).mpr (ae_of_all _ fun x hx ↦ ?_)
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp [g]
    split_ifs
    · exact mul_nonneg (hW_nn x hx) (Real.rpow_nonneg (abs_nonneg _) _)
    · exact le_rfl
  by_cases htop : ∫⁻ x in (Ω : Set E), ENNReal.ofReal (g x) ∂μ = ⊤
  · exact le_trans le_top (htop.symm.trans_le hg_le_rhs)
  · have hg_meas : AEStronglyMeasurable g (μ.restrict Ω) := by
      let U : Set E := {x | u x ≠ 0}
      have hU_open : IsOpen U := isOpen_ne_fun u.contDiff.continuous continuous_const
      have hΩU_open : IsOpen ((Ω : Set E) ∩ U) := Ω.isOpen.inter hU_open
      have hnorm_cd : ContDiffOn ℝ 2 (fun y ↦ ‖u y‖) ((Ω : Set E) ∩ U) := by
        rw [hΩU_open.contDiffOn_iff]
        intro x hx
        have hnsq : ContDiffAt ℝ 2 (fun y ↦ ‖u y‖ ^ 2) x := u.contDiff.contDiffAt.norm_sq ℝ
        have hsqrt : ContDiffAt ℝ 2 (fun y ↦ Real.sqrt (‖u y‖ ^ 2)) x :=
          hnsq.sqrt (sq_pos_of_pos (norm_pos_iff.mpr hx.2)).ne'
        refine hsqrt.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
        exact (Real.sqrt_sq (norm_nonneg (u y))).symm
      have hf_cont : ContinuousOn (fun x ↦ W x * |Δ (fun y ↦ ‖u y‖) x| ^ p) ((Ω : Set E) ∩ U) :=
        (hW_cont.mono Set.inter_subset_left).mul
          ((hnorm_cd.continuousOn_laplacian hΩU_open).abs.rpow_const fun _ _ ↦ Or.inr hp0)
      have hind_meas : AEStronglyMeasurable
          (((Ω : Set E) ∩ U).indicator fun x ↦ W x * |Δ (fun y ↦ ‖u y‖) x| ^ p)
          (μ.restrict Ω) := by
        rw [aestronglyMeasurable_indicator_iff hΩU_open.measurableSet,
          Measure.restrict_restrict hΩU_open.measurableSet,
          Set.inter_eq_left.mpr Set.inter_subset_left]
        exact hf_cont.aestronglyMeasurable hΩU_open.measurableSet
      refine hind_meas.congr ?_
      refine (ae_restrict_iff' Ω.isOpen.measurableSet).mpr (ae_of_all _ fun x hx ↦ ?_)
      by_cases hux : u x ≠ 0
      · have hxmem : x ∈ (Ω : Set E) ∩ U := ⟨hx, hux⟩
        simp [g, hxmem, hux]
      · have hxnmem : x ∉ (Ω : Set E) ∩ U := fun h ↦ hux h.2
        simp [g, hxnmem, hux]
    have hg_fin : HasFiniteIntegral g (μ.restrict Ω) := by
      rw [HasFiniteIntegral]
      have hcongr : ∫⁻ x in (Ω : Set E), ‖g x‖ₑ ∂μ =
          ∫⁻ x in (Ω : Set E), ENNReal.ofReal (g x) ∂μ := by
        refine lintegral_congr_ae ?_
        refine (ae_restrict_iff' Ω.isOpen.measurableSet).mpr (ae_of_all _ fun x hx ↦ ?_)
        exact Real.eNorm_eq_ofReal (hg_nn x hx)
      rw [hcongr]
      exact lt_top_iff_ne_top.mpr htop
    have hg_int : Integrable g (μ.restrict Ω) := ⟨hg_meas, hg_fin⟩
    have hineq : ∫ x in (Ω : Set E), H x * ‖u x‖ ^ p ∂μ ≤ ∫ x in (Ω : Set E), g x ∂μ := by
      refine rellich_bessel_of_bound hp hW_cont hH_loc hH_nn hv hv_pos hΔv hq_cd hpde u
        hg_int hg_nn fun ε hε x hxΩ hΔvx ↦ ?_
      have hge := piconeSecondRegAbs_ge hp hε (u.contDiff.contDiffAt (x := x))
        (hv.contDiffAt (Ω.isOpen.mem_nhds hxΩ)) (hv_pos x hxΩ) hΔvx
      have hmul := mul_le_mul_of_nonneg_left hge (hW_nn x hxΩ)
      have hWg : W x * (if u x ≠ 0 then |Δ (fun y ↦ ‖u y‖) x| ^ p else 0) = g x := by
        dsimp [g]
        split_ifs <;> ring
      linarith
    have hLHS_int := integrable_H_mul_norm_rpow hp hH_loc u
    calc ∫⁻ x in (Ω : Set E), ENNReal.ofReal (H x * ‖u x‖ ^ p) ∂μ
        = ENNReal.ofReal (∫ x in (Ω : Set E), H x * ‖u x‖ ^ p ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hLHS_int
            (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx ↦
              mul_nonneg (hH_nn x hx) (Real.rpow_nonneg (norm_nonneg _) _))).symm
      _ ≤ ENNReal.ofReal (∫ x in (Ω : Set E), g x ∂μ) :=
          ENNReal.ofReal_le_ofReal hineq
      _ = ∫⁻ x in (Ω : Set E), ENNReal.ofReal (g x) ∂μ :=
          ofReal_integral_eq_lintegral_ofReal hg_int
            (ae_restrict_of_forall_mem Ω.isOpen.measurableSet hg_nn)
      _ ≤ ∫⁻ x in (Ω : Set E), ENNReal.ofReal (W x * |Δ (fun y ↦ ‖u y‖) x| ^ p) ∂μ :=
          hg_le_rhs

/-- Bochner-integral `|Δ |u||^p` formulation of Theorem 3.1 requiring only integrability of the
right-hand side (without assuming `‖u‖` is `C^2` on `Ω`). -/
theorem rellich_bessel_abs_of_integrableOn [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : TopologicalSpace.Opens E} {W H v : E → ℝ} {p : ℝ} (hp : 1 < p)
    (hW_cont : ContinuousOn W Ω) (hW_nn : ∀ x ∈ Ω, 0 ≤ W x)
    (hH_loc : LocallyIntegrableOn H Ω μ) (hH_nn : ∀ x ∈ Ω, 0 ≤ H x)
    (hv : ContDiffOn ℝ 2 v Ω) (hv_pos : ∀ x ∈ Ω, 0 < v x)
    (hΔv : ∀ᵐ x ∂(μ.restrict Ω), Δ v x < 0)
    (hq_cd : ContDiffOn ℝ 2 (fun y ↦ W y * |Δ v y| ^ (p - 2) * Δ v y) Ω)
    (hpde : ∀ x ∈ Ω, H x * v x ^ (p - 1) ≤ Δ (fun y ↦ W y * |Δ v y| ^ (p - 2) * Δ v y) x)
    (u : 𝓓^{2}(Ω, ℂ))
    (hint : IntegrableOn (fun x ↦ W x * |Δ (fun y ↦ ‖u y‖) x| ^ p) Ω μ) :
    ∫ x in (Ω : Set E), H x * ‖u x‖ ^ p ∂μ ≤
      ∫ x in (Ω : Set E), W x * |Δ (fun y ↦ ‖u y‖) x| ^ p ∂μ := by
  have hlin := rellich_bessel_lintegral hp hW_cont hW_nn hH_loc hH_nn hv hv_pos hΔv hq_cd hpde u
  have hLHS_int := integrable_H_mul_norm_rpow hp hH_loc u
  have hL_eq : ∫⁻ x in (Ω : Set E), ENNReal.ofReal (H x * ‖u x‖ ^ p) ∂μ =
      ENNReal.ofReal (∫ x in (Ω : Set E), H x * ‖u x‖ ^ p ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hLHS_int
      (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx ↦
        mul_nonneg (hH_nn x hx) (Real.rpow_nonneg (norm_nonneg _) _))).symm
  have hR_eq : ∫⁻ x in (Ω : Set E), ENNReal.ofReal (W x * |Δ (fun y ↦ ‖u y‖) x| ^ p) ∂μ =
      ENNReal.ofReal (∫ x in (Ω : Set E), W x * |Δ (fun y ↦ ‖u y‖) x| ^ p ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx ↦
        mul_nonneg (hW_nn x hx) (Real.rpow_nonneg (abs_nonneg _) _))).symm
  rw [hL_eq, hR_eq] at hlin
  have hR_nn : 0 ≤ ∫ x in (Ω : Set E), W x * |Δ (fun y ↦ ‖u y‖) x| ^ p ∂μ :=
    setIntegral_nonneg Ω.isOpen.measurableSet fun x hx ↦
      mul_nonneg (hW_nn x hx) (Real.rpow_nonneg (abs_nonneg _) _)
  exact (ENNReal.ofReal_le_ofReal_iff hR_nn).mp hlin

/-- Companion `|Δ |u||^p` formulation of Theorem 3.1 when `y ↦ ‖u y‖` is `C^2`
on `Ω` (in particular for nonnegative real-valued `u ∈ C^2_0(Ω)`). -/
theorem rellich_bessel_abs [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : TopologicalSpace.Opens E} {W H v : E → ℝ} {p : ℝ} (hp : 1 < p)
    (hW_cont : ContinuousOn W Ω) (hW_nn : ∀ x ∈ Ω, 0 ≤ W x)
    (hH_loc : LocallyIntegrableOn H Ω μ) (hH_nn : ∀ x ∈ Ω, 0 ≤ H x)
    (hv : ContDiffOn ℝ 2 v Ω) (hv_pos : ∀ x ∈ Ω, 0 < v x)
    (hΔv : ∀ᵐ x ∂(μ.restrict Ω), Δ v x < 0)
    (hq_cd : ContDiffOn ℝ 2 (fun y ↦ W y * |Δ v y| ^ (p - 2) * Δ v y) Ω)
    (hpde : ∀ x ∈ Ω, H x * v x ^ (p - 1) ≤ Δ (fun y ↦ W y * |Δ v y| ^ (p - 2) * Δ v y) x)
    (u : 𝓓^{2}(Ω, ℂ)) (hnorm_cd : ContDiffOn ℝ 2 (fun y ↦ ‖u y‖) Ω) :
    ∫ x in (Ω : Set E), H x * ‖u x‖ ^ p ∂μ ≤
      ∫ x in (Ω : Set E), W x * |Δ (fun y ↦ ‖u y‖) x| ^ p ∂μ := by
  let wFun : E → ℂ := fun y ↦ (‖u y‖ : ℂ)
  have hw_cd : ContDiff ℝ 2 wFun := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Ω
    · exact (Complex.ofRealCLM.contDiff.contDiffOn.comp hnorm_cd (mapsTo_univ _ _)).contDiffAt
        (Ω.isOpen.mem_nhds hx)
    · have hnx : x ∈ (tsupport (u : E → ℂ))ᶜ := fun h ↦ hx (u.tsupport_subset h)
      have heq : wFun =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport (u : E → ℂ)).isOpen_compl.mem_nhds hnx] with y hy
        simp [wFun, image_eq_zero_of_notMem_tsupport hy]
      exact contDiffAt_const.congr_of_eventuallyEq heq
  have hw_supp : tsupport wFun ⊆ tsupport (u : E → ℂ) := by
    refine closure_minimal (Set.Subset.trans ?_ subset_closure)
      (isClosed_tsupport (u : E → ℂ))
    intro y hy
    simpa [wFun] using hy
  let w : 𝓓^{2}(Ω, ℂ) :=
    ⟨wFun, hw_cd, u.hasCompactSupport.mono' ((subset_tsupport _).trans hw_supp),
      hw_supp.trans u.tsupport_subset⟩
  have hres := rellich_bessel hp hW_cont hW_nn hH_loc hH_nn hv hv_pos hΔv hq_cd hpde w
  have hLHS : (fun x ↦ H x * ‖w x‖ ^ p) = fun x ↦ H x * ‖u x‖ ^ p := by
    ext x
    simp [w, wFun]
  have hRHS : ∫ x in (Ω : Set E), W x * ‖Δ (w : E → ℂ) x‖ ^ p ∂μ =
      ∫ x in (Ω : Set E), W x * |Δ (fun y ↦ ‖u y‖) x| ^ p ∂μ := by
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
    have hnorm_at : ContDiffAt ℝ 2 (fun y ↦ ‖u y‖) x := hnorm_cd.contDiffAt (Ω.isOpen.mem_nhds hx)
    have hΔw : Δ (w : E → ℂ) x = (Δ (fun y ↦ ‖u y‖) x : ℂ) := by
      change Δ (Complex.ofRealCLM ∘ fun y ↦ ‖u y‖) x =
        (Complex.ofRealCLM ∘ Δ fun y ↦ ‖u y‖) x
      exact hnorm_at.laplacian_CLM_comp_left (l := Complex.ofRealCLM)
    rw [hΔw, Complex.norm_real, Real.norm_eq_abs]
  rw [hLHS, hRHS] at hres
  exact hres

omit [MeasurableSpace E] in
/-- Reduction of `p = 2` hypotheses (`W * Δ v`, `H * v`) to the general-`p` form. -/
private lemma rellich_bessel_sq_hyp {Ω : TopologicalSpace.Opens E} {W H v : E → ℝ}
    (hq_cd : ContDiffOn ℝ 2 (fun y ↦ W y * Δ v y) Ω)
    (hpde : ∀ x ∈ Ω, H x * v x ≤ Δ (fun y ↦ W y * Δ v y) x) :
    ContDiffOn ℝ 2 (fun y ↦ W y * |Δ v y| ^ ((2 : ℝ) - 2) * Δ v y) Ω ∧
      ∀ x ∈ Ω, H x * v x ^ ((2 : ℝ) - 1) ≤
        Δ (fun y ↦ W y * |Δ v y| ^ ((2 : ℝ) - 2) * Δ v y) x :=
  ⟨by simpa [sub_self, Real.rpow_zero] using hq_cd, fun x hx ↦ by
    simpa [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, sub_self, Real.rpow_zero] using
      hpde x hx⟩

/-- **Corollary 3.2 (`p = 2` weighted Rellich inequality with Bessel pair
`(W, H)`)**. -/
theorem rellich_bessel_sq [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : TopologicalSpace.Opens E} {W H v : E → ℝ}
    (hW_cont : ContinuousOn W Ω) (hW_nn : ∀ x ∈ Ω, 0 ≤ W x)
    (hH_loc : LocallyIntegrableOn H Ω μ) (hH_nn : ∀ x ∈ Ω, 0 ≤ H x)
    (hv : ContDiffOn ℝ 2 v Ω) (hv_pos : ∀ x ∈ Ω, 0 < v x)
    (hΔv : ∀ᵐ x ∂(μ.restrict Ω), Δ v x < 0)
    (hq_cd : ContDiffOn ℝ 2 (fun y ↦ W y * Δ v y) Ω)
    (hpde : ∀ x ∈ Ω, H x * v x ≤ Δ (fun y ↦ W y * Δ v y) x)
    (u : 𝓓^{2}(Ω, ℂ)) :
    ∫ x in (Ω : Set E), H x * ‖u x‖ ^ 2 ∂μ ≤
      ∫ x in (Ω : Set E), W x * ‖Δ (u : E → ℂ) x‖ ^ 2 ∂μ := by
  obtain ⟨hq_cd', hpde'⟩ := rellich_bessel_sq_hyp hq_cd hpde
  simpa using rellich_bessel (by norm_num : (1 : ℝ) < 2) hW_cont hW_nn hH_loc hH_nn hv hv_pos
    hΔv hq_cd' hpde' u

/-- **Corollary 3.2 (Literal `|Δ |u||^2` formulation via extended Lebesgue integral `∫⁻`)**:
valid unconditionally for all complex-valued `u ∈ C^2_0(Ω)` (`u : 𝓓^{2}(Ω, ℂ)`). -/
theorem rellich_bessel_sq_lintegral [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : TopologicalSpace.Opens E} {W H v : E → ℝ}
    (hW_cont : ContinuousOn W Ω) (hW_nn : ∀ x ∈ Ω, 0 ≤ W x)
    (hH_loc : LocallyIntegrableOn H Ω μ) (hH_nn : ∀ x ∈ Ω, 0 ≤ H x)
    (hv : ContDiffOn ℝ 2 v Ω) (hv_pos : ∀ x ∈ Ω, 0 < v x)
    (hΔv : ∀ᵐ x ∂(μ.restrict Ω), Δ v x < 0)
    (hq_cd : ContDiffOn ℝ 2 (fun y ↦ W y * Δ v y) Ω)
    (hpde : ∀ x ∈ Ω, H x * v x ≤ Δ (fun y ↦ W y * Δ v y) x)
    (u : 𝓓^{2}(Ω, ℂ)) :
    ∫⁻ x in (Ω : Set E), ENNReal.ofReal (H x * ‖u x‖ ^ 2) ∂μ ≤
      ∫⁻ x in (Ω : Set E), ENNReal.ofReal (W x * |Δ (fun y ↦ ‖u y‖) x| ^ 2) ∂μ := by
  obtain ⟨hq_cd', hpde'⟩ := rellich_bessel_sq_hyp hq_cd hpde
  simpa using rellich_bessel_lintegral (by norm_num : (1 : ℝ) < 2) hW_cont hW_nn hH_loc hH_nn hv
    hv_pos hΔv hq_cd' hpde' u

/-- Bochner-integral `|Δ |u||^2` formulation of Corollary 3.2 requiring only integrability of the
right-hand side (without assuming `‖u‖` is `C^2` on `Ω`). -/
theorem rellich_bessel_sq_abs_of_integrableOn [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : TopologicalSpace.Opens E} {W H v : E → ℝ}
    (hW_cont : ContinuousOn W Ω) (hW_nn : ∀ x ∈ Ω, 0 ≤ W x)
    (hH_loc : LocallyIntegrableOn H Ω μ) (hH_nn : ∀ x ∈ Ω, 0 ≤ H x)
    (hv : ContDiffOn ℝ 2 v Ω) (hv_pos : ∀ x ∈ Ω, 0 < v x)
    (hΔv : ∀ᵐ x ∂(μ.restrict Ω), Δ v x < 0)
    (hq_cd : ContDiffOn ℝ 2 (fun y ↦ W y * Δ v y) Ω)
    (hpde : ∀ x ∈ Ω, H x * v x ≤ Δ (fun y ↦ W y * Δ v y) x)
    (u : 𝓓^{2}(Ω, ℂ))
    (hint : IntegrableOn (fun x ↦ W x * |Δ (fun y ↦ ‖u y‖) x| ^ 2) Ω μ) :
    ∫ x in (Ω : Set E), H x * ‖u x‖ ^ 2 ∂μ ≤
      ∫ x in (Ω : Set E), W x * |Δ (fun y ↦ ‖u y‖) x| ^ 2 ∂μ := by
  obtain ⟨hq_cd', hpde'⟩ := rellich_bessel_sq_hyp hq_cd hpde
  have hint' : IntegrableOn (fun x ↦ W x * |Δ (fun y ↦ ‖u y‖) x| ^ (2 : ℝ)) Ω μ := by
    simpa only [Real.rpow_two] using hint
  simpa only [Real.rpow_two] using
    rellich_bessel_abs_of_integrableOn (by norm_num : (1 : ℝ) < 2) hW_cont hW_nn hH_loc hH_nn hv
      hv_pos hΔv hq_cd' hpde' u hint'

/-- Companion `|Δ |u||^2` formulation of Corollary 3.2 when `y ↦ ‖u y‖` is `C^2` on `Ω`. -/
theorem rellich_bessel_sq_abs [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : TopologicalSpace.Opens E} {W H v : E → ℝ}
    (hW_cont : ContinuousOn W Ω) (hW_nn : ∀ x ∈ Ω, 0 ≤ W x)
    (hH_loc : LocallyIntegrableOn H Ω μ) (hH_nn : ∀ x ∈ Ω, 0 ≤ H x)
    (hv : ContDiffOn ℝ 2 v Ω) (hv_pos : ∀ x ∈ Ω, 0 < v x)
    (hΔv : ∀ᵐ x ∂(μ.restrict Ω), Δ v x < 0)
    (hq_cd : ContDiffOn ℝ 2 (fun y ↦ W y * Δ v y) Ω)
    (hpde : ∀ x ∈ Ω, H x * v x ≤ Δ (fun y ↦ W y * Δ v y) x)
    (u : 𝓓^{2}(Ω, ℂ)) (hnorm_cd : ContDiffOn ℝ 2 (fun y ↦ ‖u y‖) Ω) :
    ∫ x in (Ω : Set E), H x * ‖u x‖ ^ 2 ∂μ ≤
      ∫ x in (Ω : Set E), W x * |Δ (fun y ↦ ‖u y‖) x| ^ 2 ∂μ := by
  obtain ⟨hq_cd', hpde'⟩ := rellich_bessel_sq_hyp hq_cd hpde
  simpa using rellich_bessel_abs (by norm_num : (1 : ℝ) < 2) hW_cont hW_nn hH_loc hH_nn hv hv_pos
    hΔv hq_cd' hpde' u hnorm_cd

end RellichBessel

section MitidieriOkazawa

/-- Punctured space `E \ {0}` as an open subset of `E`. -/
def complZero (E : Type*) [NormedAddCommGroup E] : TopologicalSpace.Opens E :=
  ⟨{x : E | x ≠ 0}, isOpen_ne⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem contDiffOn_norm_rpow_complZero (β : ℝ) :
    ContDiffOn ℝ 2 (fun y : E ↦ ‖y‖ ^ β) (complZero E) := by
  rw [(complZero E).isOpen.contDiffOn_iff]
  intro x hx
  have hx2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hF : ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ (β / 2)) (‖x‖ ^ 2) :=
    Real.contDiffAt_rpow_const_of_ne hx2
  have hcomp : ContDiffAt ℝ 2 (fun y : E ↦ (‖y‖ ^ 2) ^ (β / 2)) x :=
    hF.comp x (contDiff_norm_sq ℝ).contDiffAt
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul (norm_nonneg y)]
  congr 1; push_cast; ring

private theorem laplacian_norm_rpow {β : ℝ} {x : E} (hx : x ≠ 0) :
    Δ (fun y : E ↦ ‖y‖ ^ β) x =
      β * (β + (Module.finrank ℝ E : ℝ) - 2) * ‖x‖ ^ (β - 2) := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hx2_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hx_pos
  let F : ℝ → ℝ := fun t ↦ t ^ (β / 2)
  let q : E → ℝ := fun y ↦ ‖y‖ ^ 2
  have hF : ContDiffAt ℝ 2 F (q x) := Real.contDiffAt_rpow_const_of_ne hx2_pos.ne'
  have hq : ContDiffAt ℝ 2 q x := (contDiff_norm_sq ℝ).contDiffAt
  have hfun : (fun y : E ↦ ‖y‖ ^ β) = F ∘ q := by
    ext y
    dsimp [F, q]
    rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul (norm_nonneg y)]
    congr 1; push_cast; ring
  have hd1 : deriv F =ᶠ[𝓝 (q x)] fun t ↦ (β / 2) * t ^ (β / 2 - 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx2_pos] with t ht
    exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht))).deriv
  have hd2 : deriv (deriv F) (q x) = (β / 2) * (β / 2 - 1) * (q x) ^ (β / 2 - 2) := by
    rw [hd1.deriv_eq]
    have h := (Real.hasDerivAt_rpow_const (p := β / 2 - 1) (Or.inl hx2_pos.ne')).const_mul (β / 2)
    simpa [q, mul_assoc, show β / 2 - 1 - 1 = β / 2 - 2 by ring] using h.deriv
  have hgrad_q : ‖gradient q x‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
    have hg : gradient q x = (2 : ℝ) • x := by
      have hfd := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
      rw [gradient, hfd.fderiv]
      apply (InnerProductSpace.toDual ℝ E).injective
      ext w
      simp [InnerProductSpace.toDual_apply_apply]
    rw [hg, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]
    ring
  have hΔq : Δ q x = 2 * (Module.finrank ℝ E : ℝ) := TauCeti.laplacian_norm_sq x
  rw [hfun, hF.laplacian_comp hq, hd2, hd1.eq_of_nhds, hgrad_q, hΔq]
  have hpow1 : (q x) ^ (β / 2 - 2) * ‖x‖ ^ 2 = ‖x‖ ^ (β - 2) := by
    dsimp [q]
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x), ← Real.rpow_add hx_pos]
    congr 1; push_cast; ring
  have hpow2 : (q x) ^ (β / 2 - 1) = ‖x‖ ^ (β - 2) := by
    dsimp [q]
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x)]
    congr 1; push_cast; ring
  calc (β / 2) * (β / 2 - 1) * (q x) ^ (β / 2 - 2) * (4 * ‖x‖ ^ 2) +
        (β / 2) * (q x) ^ (β / 2 - 1) * (2 * (Module.finrank ℝ E : ℝ))
      = 4 * (β / 2) * (β / 2 - 1) * ((q x) ^ (β / 2 - 2) * ‖x‖ ^ 2) +
          2 * (β / 2) * (Module.finrank ℝ E : ℝ) * (q x) ^ (β / 2 - 1) := by ring
    _ = (β * (β - 2) + β * (Module.finrank ℝ E : ℝ)) * ‖x‖ ^ (β - 2) := by
        rw [hpow1, hpow2]; ring
    _ = β * (β + (Module.finrank ℝ E : ℝ) - 2) * ‖x‖ ^ (β - 2) := by ring

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Corollary 3.5 (Mitidieri weighted `L^p` Rellich inequality (3.9))**.
For `dim E ≥ 3`, `1 < p`, `2 - dim E / p < γ < dim E * (p - 1) / p`, and all
`u ∈ C^2_0(E \ {0}, ℂ)`: `((dim E / p - 2 + γ) ^ p * (dim E * (p - 1) / p - γ) ^ p) *`
`∫ x, ‖x‖ ^ ((γ - 2) * p) * ‖u x‖ ^ p ∂μ ≤ ∫ x, ‖x‖ ^ (γ * p) * ‖Δ u x‖ ^ p ∂μ`. -/
theorem rellich_mitidieri {p γ : ℝ} (_hn : 3 ≤ Module.finrank ℝ E) (hp : 1 < p)
    (hγ1 : 2 - (Module.finrank ℝ E : ℝ) / p < γ)
    (hγ2 : γ < (Module.finrank ℝ E : ℝ) * (p - 1) / p)
    (u : 𝓓^{2}(complZero E, ℂ)) :
    ((Module.finrank ℝ E : ℝ) / p - 2 + γ) ^ p *
        ((Module.finrank ℝ E : ℝ) * (p - 1) / p - γ) ^ p *
        ∫ x, ‖x‖ ^ ((γ - 2) * p) * ‖u x‖ ^ p ∂μ ≤
      ∫ x, ‖x‖ ^ (γ * p) * ‖Δ (u : E → ℂ) x‖ ^ p ∂μ := by
  let n : ℝ := (Module.finrank ℝ E : ℝ)
  have hp_pos : 0 < p := zero_lt_one.trans hp
  let α : ℝ := 2 - n / p - γ
  let c₁ : ℝ := -(α * (α + n - 2))
  have hα_neg : α < 0 := by dsimp [α, n]; linarith
  have hαn_pos : 0 < α + n - 2 := by
    have hdiv : n - n / p = n * (p - 1) / p := by field_simp
    dsimp [α, n] at hγ2 ⊢
    linarith
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; nlinarith
  let W : E → ℝ := fun x ↦ ‖x‖ ^ (γ * p)
  let v : E → ℝ := fun x ↦ ‖x‖ ^ α
  let C : ℝ := (n / p - 2 + γ) ^ p * (n * (p - 1) / p - γ) ^ p
  let H : E → ℝ := fun x ↦ C * ‖x‖ ^ ((γ - 2) * p)
  have hW_cont : ContinuousOn W (complZero E) :=
    (contDiffOn_norm_rpow_complZero (γ * p)).continuousOn
  have hW_nn : ∀ x ∈ complZero E, 0 ≤ W x := fun x _ ↦ Real.rpow_nonneg (norm_nonneg x) _
  have hH_cont : ContinuousOn H (complZero E) :=
    continuousOn_const.mul (contDiffOn_norm_rpow_complZero ((γ - 2) * p)).continuousOn
  have hH_loc : LocallyIntegrableOn H (complZero E) μ :=
    hH_cont.locallyIntegrableOn (complZero E).isOpen.measurableSet
  have hC_nn : 0 ≤ C := by
    refine mul_nonneg (Real.rpow_nonneg ?_ p) (Real.rpow_nonneg ?_ p)
    · dsimp [n] at hγ1 ⊢; linarith
    · dsimp [n] at hγ2 ⊢; linarith
  have hH_nn : ∀ x ∈ complZero E, 0 ≤ H x := fun x _ ↦
    mul_nonneg hC_nn (Real.rpow_nonneg (norm_nonneg x) _)
  have hv_cd : ContDiffOn ℝ 2 v (complZero E) := contDiffOn_norm_rpow_complZero α
  have hv_pos : ∀ x ∈ complZero E, 0 < v x := fun x hx ↦
    Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _
  have hΔv_eq : ∀ x ∈ complZero E, Δ v x = -c₁ * ‖x‖ ^ (α - 2) := fun x hx ↦ by
    rw [laplacian_norm_rpow hx]
    dsimp [c₁, n]
    ring
  have hΔv_lt : ∀ᵐ x ∂(μ.restrict (complZero E)), Δ v x < 0 := by
    refine (ae_restrict_iff' (complZero E).isOpen.measurableSet).mpr (ae_of_all _ fun x hx ↦ ?_)
    rw [hΔv_eq x hx]
    have hx_pos : 0 < ‖x‖ ^ (α - 2) := Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _
    nlinarith
  let β : ℝ := γ * p + (α - 2) * (p - 1)
  have hq_eq : EqOn (fun y ↦ W y * |Δ v y| ^ (p - 2) * Δ v y)
      (fun y ↦ -(c₁ ^ (p - 1)) * ‖y‖ ^ β) (complZero E) := by
    intro y hy
    dsimp only
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    rw [hΔv_eq y hy]
    have habs : |-c₁ * ‖y‖ ^ (α - 2)| = c₁ * ‖y‖ ^ (α - 2) := by
      rw [abs_mul, abs_neg, abs_of_pos hc₁_pos,
        abs_of_pos (Real.rpow_pos_of_pos hy_pos _)]
    rw [habs, Real.mul_rpow hc₁_pos.le (Real.rpow_nonneg hy_pos.le _)]
    have hc1_pow : c₁ ^ (p - 2) * c₁ = c₁ ^ (p - 1) := by
      rw [← Real.rpow_add_one hc₁_pos.ne' (p - 2)]
      congr 1; ring
    have hnorm_pow : ‖y‖ ^ (γ * p) * (‖y‖ ^ (α - 2)) ^ (p - 2) * ‖y‖ ^ (α - 2) = ‖y‖ ^ β := by
      rw [← Real.rpow_mul hy_pos.le, ← Real.rpow_add hy_pos, ← Real.rpow_add hy_pos]
      congr 1; dsimp [β]; ring
    calc W y * (c₁ ^ (p - 2) * (‖y‖ ^ (α - 2)) ^ (p - 2)) * (-c₁ * ‖y‖ ^ (α - 2))
        = -(c₁ ^ (p - 2) * c₁) * (‖y‖ ^ (γ * p) * (‖y‖ ^ (α - 2)) ^ (p - 2) * ‖y‖ ^ (α - 2)) := by
          dsimp [W]; ring
      _ = -(c₁ ^ (p - 1)) * ‖y‖ ^ β := by rw [hc1_pow, hnorm_pow]
  have hq_cd : ContDiffOn ℝ 2 (fun y ↦ W y * |Δ v y| ^ (p - 2) * Δ v y) (complZero E) :=
    ((contDiffOn_norm_rpow_complZero β).const_smul (-(c₁ ^ (p - 1)))).congr hq_eq
  have hpde : ∀ x ∈ complZero E,
      H x * v x ^ (p - 1) ≤ Δ (fun y ↦ W y * |Δ v y| ^ (p - 2) * Δ v y) x := by
    intro x hx
    have hnear : (fun y ↦ W y * |Δ v y| ^ (p - 2) * Δ v y) =ᶠ[𝓝 x]
        fun y ↦ -(c₁ ^ (p - 1)) * ‖y‖ ^ β := by
      filter_upwards [(complZero E).isOpen.mem_nhds hx] with y hy
      exact hq_eq hy
    rw [(laplacian_congr_nhds hnear).eq_of_nhds,
      show (fun y ↦ -(c₁ ^ (p - 1)) * ‖y‖ ^ β) = (-(c₁ ^ (p - 1))) • fun y ↦ ‖y‖ ^ β from rfl,
      laplacian_smul (𝕜 := ℝ) (-(c₁ ^ (p - 1)))
        ((contDiffOn_norm_rpow_complZero β).contDiffAt ((complZero E).isOpen.mem_nhds hx)),
      smul_eq_mul, laplacian_norm_rpow hx]
    have hconst_eq : -(c₁ ^ (p - 1)) * (β * (β + n - 2)) = C := by
      have hβ1 : β = -(α + n - 2) := by dsimp [β, α, n]; field_simp; ring
      have hmul : c₁ ^ (p - 1) * c₁ = c₁ ^ p := by
        rw [← Real.rpow_add_one hc₁_pos.ne' (p - 1)]; congr 1; ring
      have hc1_fac : c₁ = (-α) * (α + n - 2) := by dsimp [c₁]; ring
      have hpow_fac : c₁ ^ p = (-α) ^ p * (α + n - 2) ^ p := by
        rw [hc1_fac, Real.mul_rpow (by linarith) hαn_pos.le]
      have hneg_α : -α = n / p - 2 + γ := by dsimp [α, n]; ring
      have hαn_eq : α + n - 2 = n * (p - 1) / p - γ := by dsimp [α, n]; field_simp; ring
      calc -(c₁ ^ (p - 1)) * (β * (β + n - 2))
          = c₁ ^ (p - 1) * (-(β * (β + n - 2))) := by ring
        _ = c₁ ^ (p - 1) * c₁ := by rw [hβ1]; dsimp [c₁]; ring
        _ = c₁ ^ p := hmul
        _ = (-α) ^ p * (α + n - 2) ^ p := hpow_fac
        _ = C := by rw [hneg_α, hαn_eq]
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hpow_eq : ‖x‖ ^ (β - 2) = ‖x‖ ^ ((γ - 2) * p) * (‖x‖ ^ α) ^ (p - 1) := by
      rw [← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]; congr 1; dsimp [β]; ring
    have h_eq : H x * v x ^ (p - 1) =
        -(c₁ ^ (p - 1)) * (β * (β + (Module.finrank ℝ E : ℝ) - 2) * ‖x‖ ^ (β - 2)) := by
      dsimp [H, v]
      change C * ‖x‖ ^ ((γ - 2) * p) * (‖x‖ ^ α) ^ (p - 1) =
        -(c₁ ^ (p - 1)) * (β * (β + n - 2) * ‖x‖ ^ (β - 2))
      rw [← hconst_eq, hpow_eq]; ring
    exact le_of_eq h_eq
  have hineq := rellich_bessel hp hW_cont hW_nn hH_loc hH_nn hv_cd hv_pos hΔv_lt hq_cd hpde u
  have hL : ∫ x in (complZero E : Set E), H x * ‖u x‖ ^ p ∂μ =
      C * ∫ x, ‖x‖ ^ ((γ - 2) * p) * ‖u x‖ ^ p ∂μ := by
    have hset : ∫ x in (complZero E : Set E), H x * ‖u x‖ ^ p ∂μ = ∫ x, H x * ‖u x‖ ^ p ∂μ := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      have hu0 : u x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (u.tsupport_subset h)
      simp [hu0, Real.zero_rpow hp_pos.ne']
    rw [hset]
    simp_rw [H, mul_assoc]
    exact integral_const_mul C _
  have hR : ∫ x in (complZero E : Set E), W x * ‖Δ (u : E → ℂ) x‖ ^ p ∂μ =
      ∫ x, ‖x‖ ^ (γ * p) * ‖Δ (u : E → ℂ) x‖ ^ p ∂μ := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have hΔ0 : Δ (u : E → ℂ) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦
        hx (u.tsupport_subset (TauCeti.tsupport_laplacian_subset _ h))
    simp [hΔ0, Real.zero_rpow hp_pos.ne']
  rw [hL, hR] at hineq
  exact hineq

/-- **Corollary 3.5 (Okazawa unweighted `L^p` Rellich inequality (3.10))**.
For `dim E ≥ 3`, `1 < p < dim E / 2`, and all `u ∈ C^2_0(E \ {0}, ℂ)`,
`((dim E / p - 2) ^ p * (dim E * (p - 1) / p) ^ p) * ∫ x, ‖x‖ ^ (-2 * p) * ‖u x‖ ^ p ∂μ ≤`
`∫ x, ‖Δ u x‖ ^ p ∂μ`. -/
theorem rellich_okazawa {p : ℝ} (hn : 3 ≤ Module.finrank ℝ E) (hp1 : 1 < p)
    (hp2 : p < (Module.finrank ℝ E : ℝ) / 2) (u : 𝓓^{2}(complZero E, ℂ)) :
    ((Module.finrank ℝ E : ℝ) / p - 2) ^ p * ((Module.finrank ℝ E : ℝ) * (p - 1) / p) ^ p *
        ∫ x, ‖x‖ ^ (-2 * p) * ‖u x‖ ^ p ∂μ ≤
      ∫ x, ‖Δ (u : E → ℂ) x‖ ^ p ∂μ := by
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hγ1 : 2 - (Module.finrank ℝ E : ℝ) / p < 0 := by
    rw [sub_lt_zero, lt_div_iff₀ hp_pos]; linarith
  have hγ2 : 0 < (Module.finrank ℝ E : ℝ) * (p - 1) / p := by
    have hn_pos : (0 : ℝ) < Module.finrank ℝ E := by
      exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
    exact div_pos (mul_pos hn_pos (sub_pos.mpr hp1)) hp_pos
  have h := rellich_mitidieri (μ := μ) hn hp1 hγ1 hγ2 u
  simpa [zero_mul, sub_zero, add_zero, Real.zero_rpow hp_pos.ne'] using h

/-- **Classical `L^2` Rellich inequality** for `dim E ≥ 5` and `u ∈ C^2_0(E \ {0}, ℂ)`:
`(n ^ 2 * (n - 4) ^ 2 / 16) * ∫ x, ‖x‖ ^ (-4 : ℝ) * ‖u x‖ ^ 2 ∂μ ≤ ∫ x, ‖Δ u x‖ ^ 2 ∂μ`. -/
theorem rellich_classical (hn : 5 ≤ Module.finrank ℝ E) (u : 𝓓^{2}(complZero E, ℂ)) :
    ((Module.finrank ℝ E : ℝ) ^ 2 * ((Module.finrank ℝ E : ℝ) - 4) ^ 2 / 16) *
        ∫ x, ‖x‖ ^ (-4 : ℝ) * ‖u x‖ ^ 2 ∂μ ≤
      ∫ x, ‖Δ (u : E → ℂ) x‖ ^ 2 ∂μ := by
  have hn3 : 3 ≤ Module.finrank ℝ E := by omega
  have hp1 : (1 : ℝ) < 2 := by norm_num
  have hp2 : (2 : ℝ) < (Module.finrank ℝ E : ℝ) / 2 := by
    have : (5 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
    linarith
  have h := rellich_okazawa (μ := μ) hn3 hp1 hp2 u
  have hconst : ((Module.finrank ℝ E : ℝ) / 2 - 2) ^ (2 : ℝ) *
      ((Module.finrank ℝ E : ℝ) * (2 - 1) / 2) ^ (2 : ℝ) =
      (Module.finrank ℝ E : ℝ) ^ 2 * ((Module.finrank ℝ E : ℝ) - 4) ^ 2 / 16 := by
    norm_num; ring
  have hpow : ∀ x : E, ‖x‖ ^ (-2 * (2 : ℝ)) = ‖x‖ ^ (-4 : ℝ) := fun x ↦ by norm_num
  rw [hconst] at h
  simpa only [hpow, Real.rpow_two] using h

/-- **Classical `L^2` Rellich inequality (Corollary 3.4, literal `|Δ |u||^2` formulation via
extended Lebesgue integral `∫⁻`)**: valid unconditionally for all `u ∈ C^2_0(E \ {0}, ℂ)` with
`dim E ≥ 5`, without requiring `‖u‖` to be `C^2` or `|Δ |u||^2` to be integrable. -/
theorem rellich_classical_lintegral (hn : 5 ≤ Module.finrank ℝ E)
    (u : 𝓓^{2}(complZero E, ℂ)) :
    ENNReal.ofReal ((Module.finrank ℝ E : ℝ) ^ 2 * ((Module.finrank ℝ E : ℝ) - 4) ^ 2 / 16) *
        ∫⁻ x, ENNReal.ofReal (‖x‖ ^ (-4 : ℝ) * ‖u x‖ ^ 2) ∂μ ≤
      ∫⁻ x, ENNReal.ofReal (|Δ (fun y ↦ ‖u y‖) x| ^ 2) ∂μ := by
  let n : ℝ := (Module.finrank ℝ E : ℝ)
  have hn5 : (5 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast hn
  let C : ℝ := n ^ 2 * (n - 4) ^ 2 / 16
  have hC_nn : 0 ≤ C := by positivity
  let β : ℝ := -(n - 4) / 2
  let v : E → ℝ := fun x ↦ ‖x‖ ^ β
  let H : E → ℝ := fun x ↦ C * ‖x‖ ^ (-4 : ℝ)
  have hv_cd : ContDiffOn ℝ 2 v (complZero E) := contDiffOn_norm_rpow_complZero β
  have hv_pos : ∀ x ∈ complZero E, 0 < v x := fun x hx ↦
    Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _
  have hΔv_eq : ∀ x ∈ complZero E, Δ v x = -(n * (n - 4) / 4) * ‖x‖ ^ (β - 2) := fun x hx ↦ by
    rw [laplacian_norm_rpow hx]
    have hcoeff : β * (β + n - 2) = -(n * (n - 4) / 4) := by dsimp [β]; ring
    rw [hcoeff]
  have hΔv_lt : ∀ᵐ x ∂(μ.restrict (complZero E)), Δ v x < 0 := by
    refine (ae_restrict_iff' (complZero E).isOpen.measurableSet).mpr (ae_of_all _ fun x hx ↦ ?_)
    rw [hΔv_eq x hx]
    have h1 : 0 < n * (n - 4) / 4 := by nlinarith
    have h2 : 0 < ‖x‖ ^ (β - 2) := Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _
    nlinarith
  have hq_eq : EqOn (fun y ↦ (1 : ℝ) * Δ v y)
      (fun y ↦ -(n * (n - 4) / 4) * ‖y‖ ^ (β - 2)) (complZero E) := fun y hy ↦ by
    simp [hΔv_eq y hy]
  have hq_cd : ContDiffOn ℝ 2 (fun y ↦ (1 : ℝ) * Δ v y) (complZero E) :=
    (contDiffOn_const.mul (contDiffOn_norm_rpow_complZero (β - 2))).congr hq_eq
  have hpde : ∀ x ∈ complZero E, H x * v x ≤ Δ (fun y ↦ (1 : ℝ) * Δ v y) x := fun x hx ↦ by
    have hnear : (fun y ↦ (1 : ℝ) * Δ v y) =ᶠ[𝓝 x]
        fun y ↦ -(n * (n - 4) / 4) * ‖y‖ ^ (β - 2) :=
      Eventually.mono ((complZero E).isOpen.mem_nhds hx) fun y hy ↦ hq_eq hy
    rw [(laplacian_congr_nhds hnear).eq_of_nhds]
    have hcd_at : ContDiffAt ℝ 2 (fun y : E ↦ ‖y‖ ^ (β - 2)) x :=
      (contDiffOn_norm_rpow_complZero (β - 2)).contDiffAt ((complZero E).isOpen.mem_nhds hx)
    change _ ≤ Δ ((-(n * (n - 4) / 4)) • fun y : E ↦ ‖y‖ ^ (β - 2)) x
    rw [laplacian_smul (𝕜 := ℝ) (-(n * (n - 4) / 4)) hcd_at, smul_eq_mul, laplacian_norm_rpow hx]
    have hcoeff : -(n * (n - 4) / 4) * ((β - 2) * (β - 2 + n - 2)) = C := by
      dsimp [β, C]; ring
    have hexp : ‖x‖ ^ (-4 : ℝ) * ‖x‖ ^ β = ‖x‖ ^ (β - 2 - 2) := by
      rw [← Real.rpow_add (norm_pos_iff.mpr hx)]
      congr 1; ring
    dsimp [H, v]
    rw [mul_assoc, hexp, ← mul_assoc, hcoeff]
  have hH_loc : LocallyIntegrableOn H (complZero E) μ :=
    ((continuousOn_const.mul ((continuous_norm.continuousOn.rpow_const fun x hx ↦
      Or.inl (norm_pos_iff.mpr hx).ne'))).locallyIntegrableOn (complZero E).isOpen.measurableSet)
  have hH_nn : ∀ x ∈ complZero E, 0 ≤ H x := fun x _ ↦
    mul_nonneg hC_nn (Real.rpow_nonneg (norm_nonneg _) _)
  have hineq := rellich_bessel_sq_lintegral (μ := μ) (Ω := complZero E)
    (W := fun _ ↦ 1) (H := H) (v := v) continuousOn_const (fun _ _ ↦ zero_le_one)
    hH_loc hH_nn hv_cd hv_pos hΔv_lt hq_cd hpde u
  have hL_ind :
      ∫⁻ x in (complZero E : Set E), ENNReal.ofReal (H x * ‖u x‖ ^ 2) ∂μ =
        ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (‖x‖ ^ (-4 : ℝ) * ‖u x‖ ^ 2) ∂μ := by
    have hmul_eq : ∀ x : E,
        ENNReal.ofReal (H x * ‖u x‖ ^ 2) =
          ENNReal.ofReal C * ENNReal.ofReal (‖x‖ ^ (-4 : ℝ) * ‖u x‖ ^ 2) := fun x ↦ by
      dsimp [H]
      rw [mul_assoc, ENNReal.ofReal_mul hC_nn]
    simp_rw [hmul_eq]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    rw [← lintegral_indicator (complZero E).isOpen.measurableSet]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ complZero E
    · simp [Set.indicator_of_mem hx]
    · have hnx : x ∉ tsupport (u : E → ℂ) := fun h ↦ hx (u.tsupport_subset h)
      have hu0 : (u : E → ℂ) x = 0 := image_eq_zero_of_notMem_tsupport hnx
      simp [Set.indicator_of_notMem hx, hu0]
  have hR_ind :
      ∫⁻ x in (complZero E : Set E), ENNReal.ofReal ((1 : ℝ) * |Δ (fun y ↦ ‖u y‖) x| ^ 2) ∂μ =
        ∫⁻ x, ENNReal.ofReal (|Δ (fun y ↦ ‖u y‖) x| ^ 2) ∂μ := by
    simp_rw [one_mul]
    rw [← lintegral_indicator (complZero E).isOpen.measurableSet]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ complZero E
    · simp [Set.indicator_of_mem hx]
    · have hnx : x ∈ (tsupport (u : E → ℂ))ᶜ := fun h ↦ hx (u.tsupport_subset h)
      have heq_norm : (fun y ↦ ‖u y‖) =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport (u : E → ℂ)).isOpen_compl.mem_nhds hnx] with y hy
        simp [image_eq_zero_of_notMem_tsupport hy]
      have hΔ0 : Δ (fun y ↦ ‖u y‖) x = 0 := by
        rw [(laplacian_congr_nhds heq_norm).eq_of_nhds]
        simp [show (0 : E → ℝ) = fun _ ↦ 0 from rfl]
      simp [Set.indicator_of_notMem hx, hΔ0]
  rw [hL_ind, hR_ind] at hineq
  exact hineq

/-- Bochner-integral `|Δ |u||^2` formulation of the classical `L^2` Rellich inequality
(Corollary 3.4) requiring only integrability of `|Δ |u||^2` (without assuming `‖u‖` is `C^2`). -/
theorem rellich_classical_abs_of_integrable (hn : 5 ≤ Module.finrank ℝ E)
    (u : 𝓓^{2}(complZero E, ℂ))
    (hint : Integrable (fun x ↦ |Δ (fun y ↦ ‖u y‖) x| ^ 2) μ) :
    ((Module.finrank ℝ E : ℝ) ^ 2 * ((Module.finrank ℝ E : ℝ) - 4) ^ 2 / 16) *
        ∫ x, ‖x‖ ^ (-4 : ℝ) * ‖u x‖ ^ 2 ∂μ ≤
      ∫ x, |Δ (fun y ↦ ‖u y‖) x| ^ 2 ∂μ := by
  have hlin := rellich_classical_lintegral (μ := μ) hn u
  let C : ℝ := (Module.finrank ℝ E : ℝ) ^ 2 * ((Module.finrank ℝ E : ℝ) - 4) ^ 2 / 16
  have hC_nn : 0 ≤ C := by positivity
  have hLHS_int : Integrable (fun x ↦ ‖x‖ ^ (-4 : ℝ) * ‖u x‖ ^ 2) μ := by
    let K : Set E := tsupport (u : E → ℂ)
    have hK_comp : IsCompact K := u.hasCompactSupport.isCompact
    have hcont : ContinuousOn (fun x ↦ ‖x‖ ^ (-4 : ℝ) * ‖u x‖ ^ 2) K :=
      ((continuous_norm.continuousOn.rpow_const fun x hx ↦
        Or.inl (norm_pos_iff.mpr (u.tsupport_subset hx)).ne').mul
        (u.contDiff.continuous.norm.pow 2).continuousOn)
    have hsupp : Function.support (fun x ↦ ‖x‖ ^ (-4 : ℝ) * ‖u x‖ ^ 2) ⊆ K := fun x hx ↦ by
      rw [Function.mem_support, ne_eq] at hx
      by_contra hnx
      exact hx (by simp [image_eq_zero_of_notMem_tsupport hnx])
    exact (integrableOn_iff_integrable_of_support_subset hsupp).mp
      (hcont.integrableOn_compact hK_comp)
  have hL_eq : ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (‖x‖ ^ (-4 : ℝ) * ‖u x‖ ^ 2) ∂μ =
      ENNReal.ofReal (C * ∫ x, ‖x‖ ^ (-4 : ℝ) * ‖u x‖ ^ 2 ∂μ) := by
    rw [(ofReal_integral_eq_lintegral_ofReal hLHS_int (ae_of_all _ fun x ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))).symm,
      ENNReal.ofReal_mul hC_nn]
  have hR_eq : ∫⁻ x, ENNReal.ofReal (|Δ (fun y ↦ ‖u y‖) x| ^ 2) ∂μ =
      ENNReal.ofReal (∫ x, |Δ (fun y ↦ ‖u y‖) x| ^ 2 ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
  rw [hL_eq, hR_eq] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).mp hlin

/-- Companion `|Δ |u||^2` formulation of the classical `L^2` Rellich inequality (Corollary 3.4)
when `y ↦ ‖u y‖` is `C^2` on `E \ {0}`. -/
theorem rellich_classical_abs (hn : 5 ≤ Module.finrank ℝ E) (u : 𝓓^{2}(complZero E, ℂ))
    (hnorm_cd : ContDiffOn ℝ 2 (fun y ↦ ‖u y‖) (complZero E)) :
    ((Module.finrank ℝ E : ℝ) ^ 2 * ((Module.finrank ℝ E : ℝ) - 4) ^ 2 / 16) *
        ∫ x, ‖x‖ ^ (-4 : ℝ) * ‖u x‖ ^ 2 ∂μ ≤
      ∫ x, |Δ (fun y ↦ ‖u y‖) x| ^ 2 ∂μ := by
  let wFun : E → ℂ := fun y ↦ (‖u y‖ : ℂ)
  have hw_cd : ContDiff ℝ 2 wFun := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ complZero E
    · exact (Complex.ofRealCLM.contDiff.contDiffOn.comp hnorm_cd (mapsTo_univ _ _)).contDiffAt
        ((complZero E).isOpen.mem_nhds hx)
    · have hnx : x ∈ (tsupport (u : E → ℂ))ᶜ := fun h ↦ hx (u.tsupport_subset h)
      have heq : wFun =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport (u : E → ℂ)).isOpen_compl.mem_nhds hnx] with y hy
        simp [wFun, image_eq_zero_of_notMem_tsupport hy]
      exact contDiffAt_const.congr_of_eventuallyEq heq
  have hw_supp : tsupport wFun ⊆ tsupport (u : E → ℂ) := by
    refine closure_minimal (Set.Subset.trans ?_ subset_closure)
      (isClosed_tsupport (u : E → ℂ))
    intro y hy
    simpa [wFun] using hy
  let w : 𝓓^{2}(complZero E, ℂ) :=
    ⟨wFun, hw_cd, u.hasCompactSupport.mono' ((subset_tsupport _).trans hw_supp),
      hw_supp.trans u.tsupport_subset⟩
  have hres := rellich_classical (μ := μ) hn w
  have hLHS : (fun x ↦ ‖x‖ ^ (-4 : ℝ) * ‖w x‖ ^ 2) = fun x ↦ ‖x‖ ^ (-4 : ℝ) * ‖u x‖ ^ 2 := by
    ext x
    simp [w, wFun]
  have hRHS : (fun x ↦ ‖Δ (w : E → ℂ) x‖ ^ 2) = fun x ↦ |Δ (fun y ↦ ‖u y‖) x| ^ 2 := by
    ext x
    by_cases hx : x ∈ complZero E
    · have hnorm_at : ContDiffAt ℝ 2 (fun y ↦ ‖u y‖) x :=
        hnorm_cd.contDiffAt ((complZero E).isOpen.mem_nhds hx)
      have hΔw : Δ (w : E → ℂ) x = (Δ (fun y ↦ ‖u y‖) x : ℂ) := by
        change Δ (Complex.ofRealCLM ∘ fun y ↦ ‖u y‖) x =
          (Complex.ofRealCLM ∘ Δ fun y ↦ ‖u y‖) x
        exact hnorm_at.laplacian_CLM_comp_left (l := Complex.ofRealCLM)
      rw [hΔw, Complex.norm_real, Real.norm_eq_abs]
    · have hnx : x ∈ (tsupport (u : E → ℂ))ᶜ := fun h ↦ hx (u.tsupport_subset h)
      have heq_w : (w : E → ℂ) =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport (u : E → ℂ)).isOpen_compl.mem_nhds hnx] with y hy
        simp [w, wFun, image_eq_zero_of_notMem_tsupport hy]
      have heq_norm : (fun y ↦ ‖u y‖) =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport (u : E → ℂ)).isOpen_compl.mem_nhds hnx] with y hy
        simp [image_eq_zero_of_notMem_tsupport hy]
      rw [(laplacian_congr_nhds heq_w).eq_of_nhds, (laplacian_congr_nhds heq_norm).eq_of_nhds]
      simp [show (0 : E → ℂ) = fun _ ↦ 0 from rfl, show (0 : E → ℝ) = fun _ ↦ 0 from rfl]
  rw [hLHS, hRHS] at hres
  exact hres

end MitidieriOkazawa

section Witness

/-- Concrete non-vacuity witness for the Rellich inequalities on `EuclideanSpace ℝ (Fin 5)` with
a nontrivial radial bump `u ∈ 𝓓^{2}(complZero _, ℂ)` supported inside `{x | 1 ≤ ‖x‖ ≤ 2}` and
`u x₀ = 1` at `x₀ = (3/2, 0, 0, 0, 0)`: `0 < ∫ x, ‖x‖ ^ (-4 : ℝ) * ‖u x‖ ^ 2 ∂μ` and
`(25 / 16) * ∫ x, ‖x‖ ^ (-4 : ℝ) * ‖u x‖ ^ 2 ∂μ ≤ ∫ x, ‖Δ u x‖ ^ 2 ∂μ`. -/
theorem rellich_witness_five
    (μ : Measure (EuclideanSpace ℝ (Fin 5))) [μ.IsAddHaarMeasure] :
    ∃ u : 𝓓^{2}(complZero (EuclideanSpace ℝ (Fin 5)), ℂ),
      0 < ∫ x, ‖x‖ ^ (-4 : ℝ) * ‖u x‖ ^ 2 ∂μ ∧
        (25 : ℝ) / 16 * ∫ x, ‖x‖ ^ (-4 : ℝ) * ‖u x‖ ^ 2 ∂μ ≤
          ∫ x, ‖Δ (u : _ → ℂ) x‖ ^ 2 ∂μ := by
  let uFun : EuclideanSpace ℝ (Fin 5) → ℂ := fun x ↦
    (Real.smoothTransition (1 / 4 - (‖x‖ ^ 2 - 9 / 4) ^ 2) : ℂ)
  have hu_cd : ContDiff ℝ 2 uFun :=
    Complex.ofRealCLM.contDiff.comp
      (Real.smoothTransition.contDiff.comp
        (contDiff_const.sub (((contDiff_norm_sq ℝ).sub contDiff_const).pow 2)))
  have hsupp_sub : Function.support uFun ⊆ Metric.closedBall 0 2 ∩ (Metric.ball 0 1)ᶜ := by
    intro x hx
    rw [Function.mem_support, ne_eq] at hx
    have hpos : 0 < 1 / 4 - (‖x‖ ^ 2 - 9 / 4) ^ 2 := by
      by_contra hle
      have hle' : 1 / 4 - (‖x‖ ^ 2 - 9 / 4) ^ 2 ≤ 0 := not_lt.mp hle
      have h0 : Real.smoothTransition (1 / 4 - (‖x‖ ^ 2 - 9 / 4) ^ 2) = 0 :=
        Real.smoothTransition.zero_of_nonpos hle'
      exact hx (by dsimp [uFun]; rw [h0, Complex.ofReal_zero])
    have hsq_lt : (‖x‖ ^ 2 - 9 / 4) ^ 2 < (1 / 2 : ℝ) ^ 2 := by linarith
    have habs : |‖x‖ ^ 2 - 9 / 4| < 1 / 2 := by
      rw [← sq_abs] at hsq_lt
      nlinarith [abs_nonneg (‖x‖ ^ 2 - 9 / 4)]
    rw [abs_sub_lt_iff] at habs
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      nlinarith [norm_nonneg x]
    · rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]
      nlinarith [norm_nonneg x]
  have hclosed_ring : IsClosed (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 5)) 2 ∩
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 5)) 1)ᶜ) :=
    Metric.isClosed_closedBall.inter Metric.isOpen_ball.isClosed_compl
  have hts_ring : tsupport uFun ⊆ Metric.closedBall 0 2 ∩ (Metric.ball 0 1)ᶜ :=
    closure_minimal hsupp_sub hclosed_ring
  have huc : HasCompactSupport uFun :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2)
      (hsupp_sub.trans Set.inter_subset_left)
  have hts_sub : tsupport uFun ⊆ (complZero (EuclideanSpace ℝ (Fin 5)) : Set _) := by
    intro x hx
    have hmem := (hts_ring hx).2
    rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hmem
    intro h0
    simp [h0] at hmem
    linarith
  let u : 𝓓^{2}(complZero (EuclideanSpace ℝ (Fin 5)), ℂ) := ⟨uFun, hu_cd, huc, hts_sub⟩
  have hn5 : 5 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) := by simp
  have hcl := rellich_classical (μ := μ) hn5 u
  have hconst_eq : ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) : ℝ) ^ 2 *
      ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) : ℝ) - 4) ^ 2 / 16) = (25 : ℝ) / 16 := by
    simp
    norm_num
  rw [hconst_eq] at hcl
  refine ⟨u, ?_, hcl⟩
  have hcont_all : Continuous (fun x : EuclideanSpace ℝ (Fin 5) ↦ ‖x‖ ^ (-4 : ℝ) * ‖u x‖ ^ 2) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 5)) 1
    · have hev : (fun y : EuclideanSpace ℝ (Fin 5) ↦ ‖y‖ ^ (-4 : ℝ) * ‖u y‖ ^ 2) =ᶠ[𝓝 x] 0 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
        have hny : y ∉ tsupport uFun := fun h ↦ (hts_ring h).2 hy
        simp [u, image_eq_zero_of_notMem_tsupport hny]
      exact continuousAt_const.congr hev.symm
    · have hne0 : ‖x‖ ≠ 0 := by
        rw [Metric.mem_ball, dist_zero_right, not_lt] at hx
        linarith
      exact ((continuous_norm.continuousAt.rpow_const (Or.inl hne0)).mul
        (u.contDiff.continuous.continuousAt.norm.pow 2))
  have hsupp_prod : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin 5) ↦
      ‖x‖ ^ (-4 : ℝ) * ‖u x‖ ^ 2) := by
    refine huc.mono fun x hx ↦ ?_
    rw [Function.mem_support, ne_eq] at hx ⊢
    intro h0
    apply hx
    simp [u, h0]
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 5) ↦ ‖x‖ ^ (-4 : ℝ) * ‖u x‖ ^ 2) μ :=
    hcont_all.integrable_of_hasCompactSupport hsupp_prod
  rw [integral_pos_iff_support_of_nonneg (fun x ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (sq_nonneg _)) hint]
  let x₀ : EuclideanSpace ℝ (Fin 5) := EuclideanSpace.single 0 (3 / 2 : ℝ)
  have hx₀_norm : ‖x₀‖ = 3 / 2 := by
    simp only [x₀, PiLp.norm_single]
    norm_num
  have hx₀_pos : 0 < ‖x₀‖ ^ (-4 : ℝ) * ‖u x₀‖ ^ 2 := by
    have hst : 0 < Real.smoothTransition (1 / 4 - (‖x₀‖ ^ 2 - 9 / 4) ^ 2) := by
      rw [hx₀_norm]
      apply Real.smoothTransition.pos_of_pos
      norm_num
    have hu_pos : 0 < ‖u x₀‖ := by
      change 0 < ‖(Real.smoothTransition (1 / 4 - (‖x₀‖ ^ 2 - 9 / 4) ^ 2) : ℂ)‖
      rw [Complex.norm_real, Real.norm_of_nonneg hst.le]
      exact hst
    exact mul_pos (Real.rpow_pos_of_pos (by rw [hx₀_norm]; norm_num) _) (sq_pos_of_pos hu_pos)
  have hopen_supp : IsOpen (Function.support fun x : EuclideanSpace ℝ (Fin 5) ↦
      ‖x‖ ^ (-4 : ℝ) * ‖u x‖ ^ 2) :=
    hcont_all.isOpen_support
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.isOpen_iff.mp hopen_supp x₀ (Function.mem_support.mpr hx₀_pos.ne')
  exact lt_of_lt_of_le (Metric.measure_ball_pos μ x₀ hr_pos) (measure_mono hr_sub)

end Witness

end Papers.arxiv_2101_07008
