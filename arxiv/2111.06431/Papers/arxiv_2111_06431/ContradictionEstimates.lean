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

public import Papers.arxiv_2111_06431.BeamOperator

import Papers.arxiv_2111_06431.BeamRegularity
import Papers.arxiv_2111_06431.BeamSemigroup
import Papers.arxiv_2111_06431.DecayRateOptimization
import Papers.arxiv_2111_06431.HardyInterpolation
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Spectral and Energy Estimates Along the Imaginary Axis (`Section 4`)

This module formalizes the first half of `Section 4` in Fathi Hassine,
*Stabilization for Euler-Bernoulli beam equation with a local degenerated Kelvin-Voigt damping*
(`arXiv:2111.06431v1`, `Beam_KV.tex`):

1. **Complex-conjugation frequency symmetry**:
   `conjBeamDomain` maps `(u, v) ∈ 𝒟(𝒜)` to `(ū, v̄) ∈ 𝒟(𝒜)` with equal energy norm and
   `‖(-iω I - 𝒜) (ū, v̄)‖ = ‖(iω I - 𝒜) (u, v)‖`, reducing `ω < 0` to `ω > 0`.
2. **Damping dissipation & energy equipartition bounds (`(4.5)`–`(4.20)`)**:
   - `damping_v_secondDeriv_sq_le` (`(4.6)`) and `damping_u_secondDeriv_sq_le` (`(4.16)`),
   - `left_energy_le_interface_terms` (`(4.17)`): multiplier bound on `(-1, 0)` in terms
     of `|v(0)|`, `|M(0)|`, `|M'(0)|`, and `|u'(0)|`,
   - `norm_sq_v_sub_norm_sq_u_le` (`(4.18)`–`(4.20)`): equipartition of kinetic
     and bending energy.
3. **Hardy weight bounds & simultaneous interior interface selection (`(4.27)`–`(4.37)`,
   `(4.39)`, `(4.52)`, `(4.78)`)**:
   - `hardy_deriv_bound_of_isFirstDerivHardyExponent` and
     `hardy_fun_bound_of_isHardyExponentPair`,
   - `exists_interface_point_bound` (`(4.39)`): selects `ξ ∈ [r / 2, r]` simultaneously
     controlling `‖v ξ‖`, `‖v' ξ‖`, `‖M ξ‖`, and `‖M' ξ‖`,
   - `right_u_secondDeriv_tail_sq_le` (`(4.77)`),
   - `right_u_secondDeriv_head_sq_le` (`(4.78)`–`(4.82)`).

## Source correspondence

* `Beam_KV.tex` (`arXiv:2111.06431v1`, `Section 4`):
  - `(4.5)`–`(4.20)`: energy & multiplier bounds.
  - `(4.27)`–`(4.37)`, `(4.39)`: weighted Hardy & trace estimates.
  - `(4.77)`, `(4.78)`–`(4.83)`: right-interval `u''` estimates.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_06431

open Complex Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval NNReal Topology InnerProductSpace

/-! ### Section 1: Complex-conjugation frequency symmetry (`lam ↦ -lam`) -/

section ConjugationSymmetry

private lemma deriv_star_ae_eq {c d : ℝ} {f : ℝ → ℂ} (hf : TauCeti.IsInH1Interval c d f) :
    (fun x ↦ deriv (fun t ↦ star (f t)) x) =ᵐ[volume.restrict (Ioo c d)]
      fun x ↦ star (deriv f x) :=
  (hf.deriv_star_ae_eq hf.hasWeakLineDerivOn_deriv).symm

private def conjBeamL2 (g : BeamL2) : BeamL2 :=
  MemLp.toLp (fun x : ℝ ↦ star (g x)) (Lp.memLp g).star

private lemma conjBeamL2_ae_eq (g : BeamL2) :
    (conjBeamL2 g : ℝ → ℂ) =ᵐ[beamMeasure] fun x ↦ star (g x) :=
  MemLp.coeFn_toLp _

private lemma norm_conjBeamL2 (g : BeamL2) : ‖conjBeamL2 g‖ = ‖g‖ := by
  have hsq : ‖conjBeamL2 g‖ ^ 2 = ‖g‖ ^ 2 := by
    rw [beamL2_norm_sq, beamL2_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [conjBeamL2_ae_eq g] with x hx
    rw [hx, norm_star]
  nlinarith [norm_nonneg (conjBeamL2 g), norm_nonneg g]

private def conjBeamH2Zero (u : BeamH2Zero) : BeamH2Zero :=
  ⟨conjBeamL2 u.1, by
    refine Submodule.mem_inf.mpr ⟨LinearMap.mem_ker.mpr ?_, LinearMap.mem_ker.mpr ?_⟩
    · rw [ContinuousLinearMap.coe_coe, beamMomentZeroCLM_apply]
      have h0 : ∫ x in Ioo (-1 : ℝ) 1, (u.1 : BeamL2) x = 0 := by
        simpa [beamMomentZeroCLM_apply] using
          LinearMap.mem_ker.mp (Submodule.mem_inf.mp u.2).1
      have hae : (fun x : ℝ ↦ (conjBeamL2 u.1 : BeamL2) x) =ᵐ[beamMeasure]
          fun x ↦ starRingEnd ℂ ((u.1 : BeamL2) x) := conjBeamL2_ae_eq u.1
      rw [integral_congr_ae hae, _root_.integral_conj, h0, map_zero]
    · rw [ContinuousLinearMap.coe_coe, beamMomentOneCLM_apply]
      have h1 : ∫ x in Ioo (-1 : ℝ) 1, (x : ℂ) * (u.1 : BeamL2) x = 0 := by
        simpa [beamMomentOneCLM_apply] using
          LinearMap.mem_ker.mp (Submodule.mem_inf.mp u.2).2
      have hae : (fun x : ℝ ↦ (x : ℂ) * (conjBeamL2 u.1 : BeamL2) x) =ᵐ[beamMeasure]
          fun x ↦ starRingEnd ℂ ((x : ℂ) * (u.1 : BeamL2) x) := by
        filter_upwards [conjBeamL2_ae_eq u.1] with x hx
        rw [hx, Complex.star_def, map_mul, Complex.conj_ofReal, mul_comm]
      rw [integral_congr_ae hae, _root_.integral_conj, h1, map_zero]⟩

private lemma norm_conjBeamH2Zero (u : BeamH2Zero) : ‖conjBeamH2Zero u‖ = ‖u‖ :=
  norm_conjBeamL2 u.1

private lemma intervalIntegral_conj_beam (a b : ℝ) (f : ℝ → ℂ) :
    ∫ s in a..b, star (f s) = star (∫ s in a..b, f s) := by
  simp only [Complex.star_def]
  rcases le_total a b with hab | hba
  · rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      _root_.integral_conj]
  · rw [intervalIntegral.integral_symm, intervalIntegral.integral_symm (a := b),
      intervalIntegral.integral_of_le hba, intervalIntegral.integral_of_le hba,
      map_neg, _root_.integral_conj]

private lemma conjBeamH2Zero_toFun (u : BeamH2Zero) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    (conjBeamH2Zero u).toFun x = star (u.toFun x) := by
  have hae_int : ∀ᵐ (t : ℝ) ∂volume, t ∈ uIoc (-1 : ℝ) x →
      ∫ s in (-1 : ℝ)..t, ((conjBeamH2Zero u).1 : BeamL2) s =
        star (∫ s in (-1 : ℝ)..t, (u.1 : BeamL2) s) := by
    refine Eventually.of_forall fun t ht ↦ ?_
    rw [uIoc_of_le hx.1] at ht
    have hae_s : ∀ᵐ (s : ℝ) ∂volume, s ∈ uIoc (-1 : ℝ) t →
        ((conjBeamH2Zero u).1 : BeamL2) s = star ((u.1 : BeamL2) s) := by
      rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le ht.1.le]
      have hle : volume.restrict (Ioc (-1 : ℝ) t) ≤ beamMeasure := by
        rw [beamMeasure_def, Measure.restrict_congr_set Ioo_ae_eq_Icc]
        exact Measure.restrict_mono_set volume
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (ht.2.trans hx.2)))
      exact (conjBeamL2_ae_eq u.1).filter_mono (Measure.ae_mono' hle.absolutelyContinuous)
    rw [intervalIntegral.integral_congr_ae hae_s, intervalIntegral_conj_beam]
  simp only [BeamH2Zero.toFun_def, BeamH2Zero.derivFun_def]
  rw [intervalIntegral.integral_congr_ae hae_int, intervalIntegral_conj_beam]

private lemma conjBeamH2Zero_toBeamL2_ae_eq (u : BeamH2Zero) :
    ((conjBeamH2Zero u).toBeamL2 : ℝ → ℂ) =ᵐ[beamMeasure] fun x ↦ star (u.toBeamL2 x) := by
  filter_upwards [(conjBeamH2Zero u).toBeamL2_ae_eq, u.toBeamL2_ae_eq,
    ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hxIoo
  rw [hx1, hx2, conjBeamH2Zero_toFun u (Ioo_subset_Icc_self hxIoo)]

private lemma isBeamH2Pair_star {M M' : ℝ → ℂ} (hp : IsBeamH2Pair M M') :
    IsBeamH2Pair (fun x ↦ star (M x)) (fun x ↦ star (M' x)) := by
  refine ⟨fun x hx ↦ ?_, hp.2.star⟩
  dsimp only
  rw [hp.1 x hx, star_add, intervalIntegral_conj_beam]

/-- Complex conjugation preserves `(beamGenerator a).domain`, preserves energy norms, and maps
`i lam U - 𝒜 U` to `(-i lam) (conj U) - 𝒜 (conj U)` for every real `lam`. -/
theorem exists_conj_beamDomain_norm_eq {a : ℝ → ℝ} (U : (beamGenerator a).domain) (lam : ℝ) :
    ∃ Ubar : (beamGenerator a).domain,
      ‖(Ubar : BeamEnergySpace)‖ = ‖(U : BeamEnergySpace)‖ ∧
      ‖(((-lam : ℝ) : ℂ) * I) • (Ubar : BeamEnergySpace) - beamGenerator a Ubar‖ =
        ‖((lam : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U‖ := by
  obtain ⟨vH, M, M', hvH, hp, hM_ae⟩ := mem_beamGenerator_domain_iff.mp U.2
  set u : BeamH2Zero := (WithLp.ofLp (U : BeamEnergySpace)).1
  set v : BeamL2 := (WithLp.ofLp (U : BeamEnergySpace)).2
  set uBar : BeamH2Zero := conjBeamH2Zero u
  set vBar : BeamL2 := conjBeamL2 v
  set U0 : BeamEnergySpace := WithLp.toLp 2 (uBar, vBar)
  have hvBar_ae : ((conjBeamH2Zero vH).toBeamL2 : ℝ → ℂ) =ᵐ[beamMeasure] (vBar : ℝ → ℂ) := by
    filter_upwards [conjBeamH2Zero_toBeamL2_ae_eq vH, conjBeamL2_ae_eq v, hvH] with x h1 h2 h3
    rw [h1, h2, h3]
  have hMBar_ae : (fun x ↦ star (M x)) =ᵐ[beamMeasure] fun x ↦
      ((WithLp.ofLp U0).1.1 : BeamL2) x +
        (dampingCoeff a x : ℂ) * ((conjBeamH2Zero vH).1 : BeamL2) x := by
    filter_upwards [hM_ae, conjBeamL2_ae_eq u.1, conjBeamL2_ae_eq vH.1] with x h1 h2 h3
    rw [h1, star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
    change star ((u.1 : BeamL2) x) + (dampingCoeff a x : ℂ) * star ((vH.1 : BeamL2) x) =
      (conjBeamL2 u.1 : BeamL2) x + (dampingCoeff a x : ℂ) * (conjBeamL2 vH.1 : BeamL2) x
    rw [h2, h3]
  have hU0_mem : U0 ∈ (beamGenerator a).domain := by
    rw [mem_beamGenerator_domain_iff]
    exact ⟨conjBeamH2Zero vH, fun x ↦ star (M x), fun x ↦ star (M' x),
      hvBar_ae, isBeamH2Pair_star hp, hMBar_ae⟩
  refine ⟨⟨U0, hU0_mem⟩, ?_, ?_⟩
  · have hsq : ‖U0‖ ^ 2 = ‖(U : BeamEnergySpace)‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      simp only [U0, WithLp.fst, WithLp.snd, uBar, vBar, u, v,
        norm_conjBeamH2Zero, norm_conjBeamL2]
    nlinarith [norm_nonneg U0, norm_nonneg (U : BeamEnergySpace)]
  · rw [beamGenerator_apply_eq ⟨U0, hU0_mem⟩ hvBar_ae (isBeamH2Pair_star hp) hMBar_ae,
      beamGenerator_apply_eq U hvH hp hM_ae]
    have hsq : ‖(((-lam : ℝ) : ℂ) * I) • U0 -
          WithLp.toLp 2 (conjBeamH2Zero vH,
            -MemLp.toLp (deriv fun x ↦ star (M' x)) (isBeamH2Pair_star hp).2.memLp_deriv)‖ ^ 2 =
        ‖((lam : ℂ) * I) • (U : BeamEnergySpace) -
          WithLp.toLp 2 (vH, -MemLp.toLp (deriv M') hp.2.memLp_deriv)‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      have h1_eq : ‖(((WithLp.ofLp ((((-lam : ℝ) : ℂ) * I) • U0 -
            WithLp.toLp 2 (conjBeamH2Zero vH,
              -MemLp.toLp (deriv fun x ↦ star (M' x))
                (isBeamH2Pair_star hp).2.memLp_deriv))).1).1 : BeamL2)‖ ^ 2 =
          ‖(((WithLp.ofLp (((lam : ℂ) * I) • (U : BeamEnergySpace) -
            WithLp.toLp 2 (vH, -MemLp.toLp (deriv M') hp.2.memLp_deriv))).1).1 : BeamL2)‖ ^ 2 := by
        rw [beamL2_norm_sq, beamL2_norm_sq]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub ((((-lam : ℝ) : ℂ) * I) • uBar.1) (conjBeamH2Zero vH).1,
          Lp.coeFn_smul (((-lam : ℝ) : ℂ) * I) uBar.1, conjBeamL2_ae_eq u.1,
          conjBeamL2_ae_eq vH.1,
          Lp.coeFn_sub (((lam : ℂ) * I) • u.1) vH.1,
          Lp.coeFn_smul ((lam : ℂ) * I) u.1] with x h1 h2 h3 h4 h5 h6
        change ‖((((-lam : ℝ) : ℂ) * I) • uBar.1 - (conjBeamH2Zero vH).1 : BeamL2) x‖ ^ 2 =
          ‖(((lam : ℂ) * I) • u.1 - vH.1 : BeamL2) x‖ ^ 2
        rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul]
        change ‖(((-lam : ℝ) : ℂ) * I) * (conjBeamL2 u.1 : BeamL2) x -
            (conjBeamL2 vH.1 : BeamL2) x‖ ^ 2 =
          ‖(((lam : ℂ) * I) • u.1 - vH.1 : BeamL2) x‖ ^ 2
        rw [h3, h4, h5, Pi.sub_apply, h6, Pi.smul_apply, smul_eq_mul]
        have hconj_val : (((-lam : ℝ) : ℂ) * I) * star ((u.1 : BeamL2) x) -
            star ((vH.1 : BeamL2) x) =
            star (((lam : ℂ) * I) * (u.1 : BeamL2) x - (vH.1 : BeamL2) x) := by
          rw [star_sub, star_mul', star_mul', Complex.star_def, Complex.conj_ofReal,
            Complex.conj_I]
          push_cast; ring
        rw [hconj_val, norm_star]
      have h2_eq : ‖(WithLp.ofLp ((((-lam : ℝ) : ℂ) * I) • U0 -
            WithLp.toLp 2 (conjBeamH2Zero vH,
              -MemLp.toLp (deriv fun x ↦ star (M' x))
                (isBeamH2Pair_star hp).2.memLp_deriv))).2‖ ^ 2 =
          ‖(WithLp.ofLp (((lam : ℂ) * I) • (U : BeamEnergySpace) -
            WithLp.toLp 2 (vH, -MemLp.toLp (deriv M') hp.2.memLp_deriv))).2‖ ^ 2 := by
        rw [beamL2_norm_sq, beamL2_norm_sq]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub ((((-lam : ℝ) : ℂ) * I) • vBar)
            (-MemLp.toLp (deriv fun x ↦ star (M' x)) (isBeamH2Pair_star hp).2.memLp_deriv),
          Lp.coeFn_smul (((-lam : ℝ) : ℂ) * I) vBar, conjBeamL2_ae_eq v,
          Lp.coeFn_neg (MemLp.toLp (deriv fun x ↦ star (M' x))
            (isBeamH2Pair_star hp).2.memLp_deriv),
          MemLp.coeFn_toLp (isBeamH2Pair_star hp).2.memLp_deriv,
          deriv_star_ae_eq hp.2,
          Lp.coeFn_sub (((lam : ℂ) * I) • v) (-MemLp.toLp (deriv M') hp.2.memLp_deriv),
          Lp.coeFn_smul ((lam : ℂ) * I) v,
          Lp.coeFn_neg (MemLp.toLp (deriv M') hp.2.memLp_deriv),
          MemLp.coeFn_toLp hp.2.memLp_deriv] with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
        change ‖((((-lam : ℝ) : ℂ) * I) • vBar -
            -MemLp.toLp (deriv fun x ↦ star (M' x))
              (isBeamH2Pair_star hp).2.memLp_deriv : BeamL2) x‖ ^ 2 =
          ‖(((lam : ℂ) * I) • v - -MemLp.toLp (deriv M') hp.2.memLp_deriv : BeamL2) x‖ ^ 2
        rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Pi.neg_apply, h5, h6,
          h7, Pi.sub_apply, h8, Pi.smul_apply, smul_eq_mul, h9, Pi.neg_apply, h10]
        have hconj_val : (((-lam : ℝ) : ℂ) * I) * star (v x) - -star (deriv M' x) =
            star (((lam : ℂ) * I) * v x - -deriv M' x) := by
          rw [star_sub, star_neg, star_mul', star_mul', Complex.star_def, Complex.conj_ofReal,
            Complex.conj_I]
          push_cast; ring
        rw [hconj_val, norm_star]
      change ‖(((WithLp.ofLp ((((-lam : ℝ) : ℂ) * I) • U0 -
            WithLp.toLp 2 (conjBeamH2Zero vH,
              -MemLp.toLp (deriv fun x ↦ star (M' x))
                (isBeamH2Pair_star hp).2.memLp_deriv))).1).1 : BeamL2)‖ ^ 2 +
          ‖(WithLp.ofLp ((((-lam : ℝ) : ℂ) * I) • U0 -
            WithLp.toLp 2 (conjBeamH2Zero vH,
              -MemLp.toLp (deriv fun x ↦ star (M' x))
                (isBeamH2Pair_star hp).2.memLp_deriv))).2‖ ^ 2 =
        ‖(((WithLp.ofLp (((lam : ℂ) * I) • (U : BeamEnergySpace) -
            WithLp.toLp 2 (vH, -MemLp.toLp (deriv M') hp.2.memLp_deriv))).1).1 : BeamL2)‖ ^ 2 +
          ‖(WithLp.ofLp (((lam : ℂ) * I) • (U : BeamEnergySpace) -
            WithLp.toLp 2 (vH, -MemLp.toLp (deriv M') hp.2.memLp_deriv))).2‖ ^ 2
      rw [h1_eq, h2_eq]
    nlinarith [norm_nonneg ((((-lam : ℝ) : ℂ) * I) • U0 -
        WithLp.toLp 2 (conjBeamH2Zero vH,
          -MemLp.toLp (deriv fun x ↦ star (M' x)) (isBeamH2Pair_star hp).2.memLp_deriv)),
      norm_nonneg (((lam : ℂ) * I) • (U : BeamEnergySpace) -
        WithLp.toLp 2 (vH, -MemLp.toLp (deriv M') hp.2.memLp_deriv))]

end ConjugationSymmetry

/-! ### Section 2: Energy dissipation & equipartition (`(4.5)`–`(4.20)`) -/

section EnergyBounds

/-- Damping dissipation bound on `v''`:
`∫_0^1 a(x) ‖v''(x)‖^2 dx ≤ ‖(i lam - 𝒜) U‖ * ‖U‖`. -/
theorem damping_v_secondDeriv_sq_le {a : ℝ → ℝ}
    (ha_nn : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ a x) (ha_cont : ContinuousOn a (Ico (0 : ℝ) 1))
    (U : (beamGenerator a).domain) (lam : ℝ) {vH : BeamH2Zero}
    (hv : (vH.toBeamL2 : ℝ → ℂ) =ᵐ[beamMeasure]
      ((WithLp.ofLp (U : BeamEnergySpace)).2 : ℝ → ℂ)) :
    ∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2 ≤
      ‖((lam : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U‖ *
        ‖(U : BeamEnergySpace)‖ := by
  set F : BeamEnergySpace := ((lam : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U
  have hre : (⟪F, (U : BeamEnergySpace)⟫_ℂ).re =
      ∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2 := by
    dsimp only [F]
    rw [inner_sub_left, Complex.sub_re, inner_smul_left, inner_self_eq_norm_sq_to_K,
      re_inner_beamGenerator_self ha_nn ha_cont U hv]
    simp only [Complex.coe_algebraMap]
    have him : (starRingEnd ℂ ((lam : ℂ) * I) *
        (‖(U : BeamEnergySpace)‖ : ℂ) ^ 2).re = 0 := by
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.ofReal_pow,
        mul_neg, neg_mul, Complex.neg_re, mul_right_comm (lam : ℂ) I,
        ← Complex.ofReal_mul, Complex.mul_I_re, Complex.ofReal_im, neg_zero, neg_zero]
    linarith
  rw [← hre]
  exact (Complex.re_le_norm _).trans (norm_inner_le_norm F (U : BeamEnergySpace))

/-- Coupled damping bound on `u''`:
for `lam > 0`, `lam^2 ∫_0^1 a(x) ‖u''(x)‖^2 dx ≤ 2 ∫_0^1 a(x) ‖v''(x)‖^2 dx +
2 max M_a 0 * ‖(i lam - 𝒜) U‖^2`. -/
theorem damping_u_secondDeriv_sq_le {a : ℝ → ℝ}
    (ha_nn : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ a x) (ha_cont : ContinuousOn a (Ico (0 : ℝ) 1))
    {M_a : ℝ} (ha_bdd : ∀ x ∈ Ico (0 : ℝ) 1, a x ≤ M_a)
    (U : (beamGenerator a).domain) {lam : ℝ} (hlam : 0 < lam) {vH : BeamH2Zero}
    (hv : (vH.toBeamL2 : ℝ → ℂ) =ᵐ[beamMeasure]
      ((WithLp.ofLp (U : BeamEnergySpace)).2 : ℝ → ℂ)) :
    lam ^ 2 * ∫ x in Ioo (0 : ℝ) 1,
        a x * ‖(((WithLp.ofLp (U : BeamEnergySpace)).1).1 : BeamL2) x‖ ^ 2 ≤
      2 * (∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2) +
        2 * max M_a 0 *
          ‖((lam : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U‖ ^ 2 := by
  obtain ⟨v₀, M, M', hv₀, hp, hM_ae⟩ := mem_beamGenerator_domain_iff.mp U.2
  have hv_eq : v₀ = vH := BeamH2Zero.eq_of_toBeamL2_ae_eq (hv₀.trans hv.symm)
  subst v₀
  set u : BeamH2Zero := (WithLp.ofLp (U : BeamEnergySpace)).1
  set F : BeamEnergySpace := ((lam : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U
  set fH : BeamH2Zero := (WithLp.ofLp F).1
  have hf_norm : ‖(fH.1 : BeamL2)‖ ≤ ‖F‖ := by
    have hsq : ‖(fH.1 : BeamL2)‖ ^ 2 ≤ ‖F‖ ^ 2 := by
      have hprod := WithLp.prod_norm_sq_eq_of_L2 F
      change ‖F‖ ^ 2 = ‖(fH.1 : BeamL2)‖ ^ 2 + ‖(WithLp.ofLp F).2‖ ^ 2 at hprod
      nlinarith [sq_nonneg ‖(WithLp.ofLp F).2‖]
    nlinarith [norm_nonneg (fH.1 : BeamL2), norm_nonneg F]
  have hf_eq : (fH.1 : BeamL2) = ((lam : ℂ) * I) • u.1 - vH.1 := by
    dsimp only [fH, F]
    rw [beamGenerator_apply_eq U hv₀ hp hM_ae]
    rfl
  have hae : (fun x : ℝ ↦ lam ^ 2 * (a x * ‖(u.1 : BeamL2) x‖ ^ 2)) ≤ᵐ[volume.restrict (Ioo 0 1)]
      fun x ↦ 2 * (a x * ‖(vH.1 : BeamL2) x‖ ^ 2) + 2 * (a x * ‖(fH.1 : BeamL2) x‖ ^ 2) := by
    have hsub_ae : (((lam : ℂ) * I) • u.1 - vH.1 : BeamL2) =ᵐ[volume.restrict (Ioo 0 1)]
        fun x ↦ (((lam : ℂ) * I) • u.1 : BeamL2) x - (vH.1 : BeamL2) x :=
      (Lp.coeFn_sub (((lam : ℂ) * I) • u.1) vH.1).filter_mono
        (Measure.ae_mono'
          (Measure.restrict_mono_set volume
            (Ioo_subset_Ioo_left (by norm_num : (-1 : ℝ) ≤ 0))).absolutelyContinuous)
    have hsmul_ae : (((lam : ℂ) * I) • u.1 : BeamL2) =ᵐ[volume.restrict (Ioo 0 1)]
        fun x ↦ ((lam : ℂ) * I) * (u.1 : BeamL2) x :=
      (Lp.coeFn_smul ((lam : ℂ) * I) u.1).filter_mono
        (Measure.ae_mono'
          (Measure.restrict_mono_set volume
            (Ioo_subset_Ioo_left (by norm_num : (-1 : ℝ) ≤ 0))).absolutelyContinuous)
    filter_upwards [hsub_ae, hsmul_ae, ae_restrict_mem measurableSet_Ioo] with x h1 h2 hx
    have hpt : (fH.1 : BeamL2) x = ((lam : ℂ) * I) * (u.1 : BeamL2) x - (vH.1 : BeamL2) x := by
      rw [hf_eq, h1, h2]
    have hmul_pt : ((lam : ℂ) * I) * (u.1 : BeamL2) x = (vH.1 : BeamL2) x + (fH.1 : BeamL2) x := by
      rw [hpt]; ring
    have hnorm_lhs : ‖((lam : ℂ) * I) * (u.1 : BeamL2) x‖ = lam * ‖(u.1 : BeamL2) x‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le, Complex.norm_I,
        mul_one]
    have htri : lam * ‖(u.1 : BeamL2) x‖ ≤ ‖(vH.1 : BeamL2) x‖ + ‖(fH.1 : BeamL2) x‖ := by
      rw [← hnorm_lhs, hmul_pt]; exact norm_add_le _ _
    have hsq1 : (lam * ‖(u.1 : BeamL2) x‖) ^ 2 ≤ (‖(vH.1 : BeamL2) x‖ + ‖(fH.1 : BeamL2) x‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) htri 2
    have hsq_pt : lam ^ 2 * ‖(u.1 : BeamL2) x‖ ^ 2 ≤
        2 * ‖(vH.1 : BeamL2) x‖ ^ 2 + 2 * ‖(fH.1 : BeamL2) x‖ ^ 2 := by
      nlinarith [sq_nonneg (‖(vH.1 : BeamL2) x‖ - ‖(fH.1 : BeamL2) x‖)]
    have hmul := mul_le_mul_of_nonneg_left hsq_pt (ha_nn x ⟨hx.1.le, hx.2⟩)
    rw [mul_left_comm (a x), mul_add, mul_left_comm (a x) 2, mul_left_comm (a x) 2] at hmul
    exact hmul
  have ha_meas : AEStronglyMeasurable a (volume.restrict (Ioo 0 1)) :=
    (ha_cont.aestronglyMeasurable measurableSet_Ico).mono_set Ioo_subset_Ico_self
  have ha_ae_bdd : ∀ᵐ x ∂(volume.restrict (Ioo 0 1)), ‖a x‖ ≤ max M_a 0 := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun x hx ↦ by
      rw [Real.norm_of_nonneg (ha_nn x ⟨hx.1.le, hx.2⟩)]
      exact (ha_bdd x ⟨hx.1.le, hx.2⟩).trans (le_max_left M_a 0)
  have hsq_v : IntegrableOn (fun x : ℝ ↦ ‖(vH.1 : BeamL2) x‖ ^ 2) (Ioo 0 1) volume :=
    IntegrableOn.mono_set
      ((memLp_two_iff_integrable_sq_norm (Lp.memLp vH.1).aestronglyMeasurable).mp (Lp.memLp vH.1))
      (Ioo_subset_Ioo_left (by norm_num : (-1 : ℝ) ≤ 0))
  have hsq_f : IntegrableOn (fun x : ℝ ↦ ‖(fH.1 : BeamL2) x‖ ^ 2) (Ioo 0 1) volume :=
    IntegrableOn.mono_set
      ((memLp_two_iff_integrable_sq_norm (Lp.memLp fH.1).aestronglyMeasurable).mp (Lp.memLp fH.1))
      (Ioo_subset_Ioo_left (by norm_num : (-1 : ℝ) ≤ 0))
  have hsq_u : IntegrableOn (fun x : ℝ ↦ ‖(u.1 : BeamL2) x‖ ^ 2) (Ioo 0 1) volume :=
    IntegrableOn.mono_set
      ((memLp_two_iff_integrable_sq_norm (Lp.memLp u.1).aestronglyMeasurable).mp (Lp.memLp u.1))
      (Ioo_subset_Ioo_left (by norm_num : (-1 : ℝ) ≤ 0))
  have hi_v : IntegrableOn (fun x : ℝ ↦ a x * ‖(vH.1 : BeamL2) x‖ ^ 2) (Ioo 0 1) volume :=
    hsq_v.bdd_mul ha_meas ha_ae_bdd
  have hi_f : IntegrableOn (fun x : ℝ ↦ a x * ‖(fH.1 : BeamL2) x‖ ^ 2) (Ioo 0 1) volume :=
    hsq_f.bdd_mul ha_meas ha_ae_bdd
  have hi_u : IntegrableOn (fun x : ℝ ↦ a x * ‖(u.1 : BeamL2) x‖ ^ 2) (Ioo 0 1) volume :=
    hsq_u.bdd_mul ha_meas ha_ae_bdd
  have hmono : lam ^ 2 * ∫ x in Ioo (0 : ℝ) 1, a x * ‖(u.1 : BeamL2) x‖ ^ 2 ≤
      2 * (∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2) +
        2 * (∫ x in Ioo (0 : ℝ) 1, a x * ‖(fH.1 : BeamL2) x‖ ^ 2) := by
    have h1 := MeasureTheory.integral_mono_ae
      (hi_u.const_mul (lam ^ 2)) ((hi_v.const_mul 2).add (hi_f.const_mul 2)) hae
    dsimp only [Pi.add_apply] at h1
    rw [MeasureTheory.integral_const_mul (lam ^ 2),
      MeasureTheory.integral_add (hi_v.const_mul 2) (hi_f.const_mul 2),
      MeasureTheory.integral_const_mul (2 : ℝ),
      MeasureTheory.integral_const_mul (2 : ℝ)] at h1
    exact h1
  have hf_int_le : ∫ x in Ioo (0 : ℝ) 1, a x * ‖(fH.1 : BeamL2) x‖ ^ 2 ≤
      max M_a 0 * ‖F‖ ^ 2 := by
    have h1 : ∫ x in Ioo (0 : ℝ) 1, a x * ‖(fH.1 : BeamL2) x‖ ^ 2 ≤
        ∫ x in Ioo (0 : ℝ) 1, max M_a 0 * ‖(fH.1 : BeamL2) x‖ ^ 2 := by
      refine setIntegral_mono_on hi_f (hsq_f.const_mul _) measurableSet_Ioo fun x hx ↦ ?_
      exact mul_le_mul_of_nonneg_right
        ((ha_bdd x ⟨hx.1.le, hx.2⟩).trans (le_max_left M_a 0)) (sq_nonneg _)
    have h2 : ∫ x in Ioo (0 : ℝ) 1, ‖(fH.1 : BeamL2) x‖ ^ 2 ≤ ‖(fH.1 : BeamL2)‖ ^ 2 := by
      rw [beamL2_norm_sq]
      exact setIntegral_mono_set
        ((memLp_two_iff_integrable_sq_norm (Lp.memLp fH.1).aestronglyMeasurable).mp (Lp.memLp fH.1))
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun _ hx ↦ Ioo_subset_Ioo_left (by norm_num : (-1 : ℝ) ≤ 0) hx)
    rw [MeasureTheory.integral_const_mul] at h1
    calc ∫ x in Ioo (0 : ℝ) 1, a x * ‖(fH.1 : BeamL2) x‖ ^ 2
        ≤ max M_a 0 * ∫ x in Ioo (0 : ℝ) 1, ‖(fH.1 : BeamL2) x‖ ^ 2 := h1
      _ ≤ max M_a 0 * ‖(fH.1 : BeamL2)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (le_max_right M_a 0)
      _ ≤ max M_a 0 * ‖F‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hf_norm 2) (le_max_right M_a 0)
  dsimp only [u] at hmono ⊢
  calc lam ^ 2 * ∫ x in Ioo (0 : ℝ) 1,
          a x * ‖(((WithLp.ofLp (U : BeamEnergySpace)).1).1 : BeamL2) x‖ ^ 2
      ≤ 2 * (∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2) +
          2 * (∫ x in Ioo (0 : ℝ) 1, a x * ‖(fH.1 : BeamL2) x‖ ^ 2) := hmono
    _ ≤ 2 * (∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2) +
          2 * (max M_a 0 * ‖F‖ ^ 2) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hf_int_le (by norm_num : (0 : ℝ) ≤ 2)) _
    _ = 2 * (∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2) +
          2 * max M_a 0 * ‖F‖ ^ 2 := by ring

/-- Equipartition of kinetic and potential energy:
for `lam > 0`, `lam * |‖v‖_{L²(-1,1)}² - ‖u‖_{H₀²(-1,1)}²| ≤ ‖(i lam - 𝒜) U‖ * ‖U‖`. -/
theorem norm_sq_v_sub_norm_sq_u_le {a : ℝ → ℝ}
    (ha_nn : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ a x) (ha_cont : ContinuousOn a (Ico (0 : ℝ) 1))
    {M_a : ℝ} (ha_bdd : ∀ x ∈ Ico (0 : ℝ) 1, a x ≤ M_a)
    (U : (beamGenerator a).domain) {lam : ℝ} (hlam : 0 < lam) :
    lam * |‖(WithLp.ofLp (U : BeamEnergySpace)).2‖ ^ 2 -
        ‖(WithLp.ofLp (U : BeamEnergySpace)).1‖ ^ 2| ≤
      ‖((lam : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U‖ *
        ‖(U : BeamEnergySpace)‖ := by
  obtain ⟨vH, M, M', hvH, hp, hM_ae⟩ := mem_beamGenerator_domain_iff.mp U.2
  set u : BeamH2Zero := (WithLp.ofLp (U : BeamEnergySpace)).1
  set v : BeamL2 := (WithLp.ofLp (U : BeamEnergySpace)).2
  set F : BeamEnergySpace := ((lam : ℂ) * I) • (U : BeamEnergySpace) - beamGenerator a U
  set fH : BeamH2Zero := (WithLp.ofLp F).1
  set gL2 : BeamL2 := (WithLp.ofLp F).2
  have hF_gen : beamGenerator a U =
      WithLp.toLp 2 (vH, -MemLp.toLp (deriv M') hp.2.memLp_deriv) :=
    beamGenerator_apply_eq U hvH hp hM_ae
  have hf_eq : fH = ((lam : ℂ) * I) • u - vH := by
    dsimp only [fH, F]
    rw [hF_gen]; rfl
  have hg_eq : gL2 = ((lam : ℂ) * I) • v + MemLp.toLp (deriv M') hp.2.memLp_deriv := by
    dsimp only [gL2, F]
    rw [hF_gen]
    exact sub_neg_eq_add _ _
  have him_zero : (⟪MemLp.toLp (deriv M') hp.2.memLp_deriv, v⟫_ℂ + ⟪vH, u⟫_ℂ).im = 0 := by
    have hinner_M : ⟪MemLp.toLp (deriv M') hp.2.memLp_deriv, v⟫_ℂ =
        ⟪u, vH⟫_ℂ + ((∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2 : ℝ) : ℂ) := by
      simp only [L2.inner_def, RCLike.inner_apply, starRingEnd_apply]
      have hae1 : (fun x : ℝ ↦ v x *
          star ((MemLp.toLp (deriv M') hp.2.memLp_deriv : BeamL2) x)) =ᵐ[beamMeasure]
          fun x ↦ vH.toFun x * star (deriv M' x) := by
        filter_upwards [hvH, vH.toBeamL2_ae_eq, MemLp.coeFn_toLp hp.2.memLp_deriv] with x h1 h2 h3
        rw [← h1, h2, h3]
      rw [integral_congr_ae hae1, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      have hibp1 := TauCeti.integral_deriv_mul_star_of_h1Zero (a := (-1 : ℝ)) (b := 1)
        (by norm_num) hp.2 vH.isInH1ZeroInterval_toFun
      have hibp2 := TauCeti.integral_deriv_mul_star_of_h1Zero (a := (-1 : ℝ)) (b := 1)
        (by norm_num) hp.isInH1Interval vH.isInH1ZeroInterval_derivFun
      have hstep1 : ∫ t in (-1 : ℝ)..1, vH.toFun t * star (deriv M' t) =
          -∫ t in (-1 : ℝ)..1, vH.derivFun t * star (M' t) := by
        have hc := congrArg Star.star hibp1
        simp only [star_neg] at hc
        have hlhs : star (∫ t in (-1 : ℝ)..1, deriv M' t * star (vH.toFun t)) =
            ∫ t in (-1 : ℝ)..1, vH.toFun t * star (deriv M' t) := by
          simp only [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
            Complex.star_def, ← _root_.integral_conj]
          refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
          simp [mul_comm]
        have hrhs : star (∫ t in (-1 : ℝ)..1, M' t * star (deriv vH.toFun t)) =
            ∫ t in (-1 : ℝ)..1, vH.derivFun t * star (M' t) := by
          simp only [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
            Complex.star_def, ← _root_.integral_conj, integral_Ioc_eq_integral_Ioo]
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          rw [(vH.hasDerivAt_toFun ht).deriv]; simp [mul_comm]
        rw [hlhs, hrhs] at hc; exact hc
      have hstep2 : ∫ t in (-1 : ℝ)..1, vH.derivFun t * star (M' t) =
          -∫ t in (-1 : ℝ)..1, (vH.1 : BeamL2) t * star (M t) := by
        have hc := congrArg Star.star hibp2
        simp only [star_neg] at hc
        have hlhs : star (∫ t in (-1 : ℝ)..1, deriv M t * star (vH.derivFun t)) =
            ∫ t in (-1 : ℝ)..1, vH.derivFun t * star (M' t) := by
          simp only [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
            Complex.star_def, ← _root_.integral_conj, integral_Ioc_eq_integral_Ioo]
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          rw [hp.deriv_eq_on_Ioo ht]; simp [mul_comm]
        have hrhs : star (∫ t in (-1 : ℝ)..1, M t * star (deriv vH.derivFun t)) =
            ∫ t in (-1 : ℝ)..1, (vH.1 : BeamL2) t * star (M t) := by
          simp only [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
            Complex.star_def, ← _root_.integral_conj, integral_Ioc_eq_integral_Ioo]
          refine integral_congr_ae ?_
          filter_upwards [vH.deriv_derivFun_ae_eq] with t ht
          rw [ht]; simp [mul_comm]
        rw [hlhs, hrhs] at hc; exact hc
      rw [hstep1, hstep2, neg_neg, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        integral_Ioc_eq_integral_Ioo]
      have hae : (fun x : ℝ ↦ (vH.1 : BeamL2) x * star (M x)) =ᵐ[beamMeasure]
          fun x ↦ (vH.1 : BeamL2) x * star ((u.1 : BeamL2) x) +
            ((dampingCoeff a x * ‖(vH.1 : BeamL2) x‖ ^ 2 : ℝ) : ℂ) := by
        filter_upwards [hM_ae] with x hx
        rw [hx, star_add, star_mul', Complex.star_def, Complex.conj_ofReal, mul_add]
        congr 1
        rw [← mul_assoc, mul_comm ((vH.1 : BeamL2) x), mul_assoc,
          Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]
      have hi1 : Integrable (fun x : ℝ ↦ (vH.1 : BeamL2) x * star ((u.1 : BeamL2) x)) beamMeasure :=
        (Lp.memLp vH.1).integrable_mul (p := 2) (q := 2) (Lp.memLp u.1).star
      have hi2_real : IntegrableOn (fun x : ℝ ↦ dampingCoeff a x * ‖(vH.1 : BeamL2) x‖ ^ 2)
          (Ioo (-1 : ℝ) 1) volume := by
        have hsq := (memLp_two_iff_integrable_sq_norm (Lp.memLp vH.1).aestronglyMeasurable).mp
          (Lp.memLp vH.1)
        refine hsq.bdd_mul (c := max M_a 0) (aestronglyMeasurable_dampingCoeff ha_cont) ?_
        rw [ae_restrict_iff' measurableSet_Ioo]
        refine Eventually.of_forall fun x hx ↦ ?_
        rw [Real.norm_eq_abs, abs_le]
        by_cases hpos : 0 < x
        · rw [dampingCoeff_of_pos a hpos]
          exact ⟨by linarith [ha_nn x ⟨hpos.le, hx.2⟩, le_max_right M_a 0],
            (ha_bdd x ⟨hpos.le, hx.2⟩).trans (le_max_left M_a 0)⟩
        · rw [dampingCoeff_of_nonpos a (not_lt.mp hpos)]
          exact ⟨by linarith [le_max_right M_a 0], le_max_right M_a 0⟩
      have hi2 : Integrable (fun x : ℝ ↦
          ((dampingCoeff a x * ‖(vH.1 : BeamL2) x‖ ^ 2 : ℝ) : ℂ)) beamMeasure :=
        Complex.ofRealCLM.integrable_comp hi2_real
      have hcomm := Complex.ofRealCLM.integral_comp_comm hi2_real
      simp only [Complex.ofRealCLM_apply] at hcomm
      rw [integral_congr_ae hae, integral_add hi1 hi2, hcomm]
      congr 2
      have hzero_left : ∫ x in Ioo (-1 : ℝ) 0, dampingCoeff a x * ‖(vH.1 : BeamL2) x‖ ^ 2 = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
          rw [dampingCoeff_of_nonpos a hx.2.le, zero_mul]
      have hdisj : Disjoint (Ioo (-1 : ℝ) 0) (Ioo 0 1) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_gt h1.2 h2.1
      have hIoo_ae : Ioo (-1 : ℝ) 1 =ᵐ[volume] Ioo (-1 : ℝ) 0 ∪ Ioo 0 1 := by
        rw [ae_eq_set]
        refine ⟨measure_mono_null (fun x hx ↦ ?_) (measure_singleton 0),
          measure_mono_null (fun x hx ↦ ?_) measure_empty⟩
        · simp only [Set.mem_sdiff, mem_Ioo, mem_union, not_or, not_and, not_lt] at hx
          exact le_antisymm (not_lt.mp fun hlt ↦ not_lt_of_ge (hx.2.2 hlt) hx.1.2)
            (hx.2.1 hx.1.1)
        · simp only [Set.mem_sdiff, mem_union, mem_Ioo, not_and, not_lt] at hx
          rcases hx.1 with h1 | h2
          · exact False.elim (not_lt_of_ge (hx.2 h1.1) (h1.2.trans zero_lt_one))
          · exact False.elim (not_lt_of_ge (hx.2 (by linarith [h2.1])) h2.2)
      rw [setIntegral_congr_set hIoo_ae,
        setIntegral_union hdisj measurableSet_Ioo
          (hi2_real.mono_set (Ioo_subset_Ioo_right zero_le_one))
          (hi2_real.mono_set (Ioo_subset_Ioo_left (by norm_num))),
        hzero_left, zero_add]
      exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by rw [dampingCoeff_of_pos a hx.1]
    rw [hinner_M, Complex.add_im, Complex.add_im, Complex.ofReal_im, add_zero,
      ← inner_conj_symm u vH, Complex.conj_im]
    ring
  let U_alt : BeamEnergySpace := WithLp.toLp 2 (-u, v)
  have hU_alt_norm : ‖U_alt‖ = ‖(U : BeamEnergySpace)‖ := by
    have hsq : ‖U_alt‖ ^ 2 = ‖(U : BeamEnergySpace)‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      simp only [U_alt, WithLp.fst, WithLp.snd, norm_neg, u, v]
    nlinarith [norm_nonneg U_alt, norm_nonneg (U : BeamEnergySpace)]
  have hinner_alt : ⟪F, U_alt⟫_ℂ =
      ((lam : ℂ) * I) * ((‖u‖ ^ 2 : ℝ) - (‖v‖ ^ 2 : ℝ)) +
        (⟪MemLp.toLp (deriv M') hp.2.memLp_deriv, v⟫_ℂ + ⟪vH, u⟫_ℂ) := by
    rw [WithLp.prod_inner_apply]
    change ⟪fH, -u⟫_ℂ + ⟪gL2, v⟫_ℂ = _
    rw [hf_eq, hg_eq, inner_neg_right, inner_sub_left, inner_smul_left,
      inner_add_left, inner_smul_left, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    simp only [Complex.conj_I, map_mul, Complex.conj_ofReal, Complex.coe_algebraMap,
      Complex.ofReal_pow]
    ring
  have him_eq : (⟪F, U_alt⟫_ℂ).im = lam * (‖u‖ ^ 2 - ‖v‖ ^ 2) := by
    rw [hinner_alt, Complex.add_im, him_zero, add_zero, ← Complex.ofReal_sub,
      mul_right_comm (lam : ℂ) I, ← Complex.ofReal_mul, Complex.mul_I_im, Complex.ofReal_re]
  have habs_im : lam * |‖v‖ ^ 2 - ‖u‖ ^ 2| = |(⟪F, U_alt⟫_ℂ).im| := by
    rw [him_eq, abs_mul, abs_of_pos hlam, abs_sub_comm]
  rw [habs_im, ← hU_alt_norm]
  exact (Complex.abs_im_le_norm _).trans (norm_inner_le_norm F U_alt)

end EnergyBounds

end Papers.arxiv_2111_06431
