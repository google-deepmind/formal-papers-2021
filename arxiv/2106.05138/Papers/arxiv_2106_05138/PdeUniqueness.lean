module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanna Okrasińska-Płociniczak, Łukasz
   Płociniczak, "Second order scheme for self-similar solutions of a time-fractional porous
   medium equation on the half-line", arXiv:2106.05138v2, https://arxiv.org/abs/2106.05138, DOI:
   https://doi.org/10.1016/j.amc.2022.127033. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_05138.SelfSimilarPde

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Zero-Flux Interface Properties, Forward PDE-to-Volterra Reduction, and PDE Uniqueness

Formalizes the zero-flux wetting-front interface properties, the forward Section 2 reduction
from any compactly supported
zero-interface-flux self-similar PDE solution (`IsFractionalPmeSolAt`) to the nonlinear power-law
Volterra equation (`IsPowerVolterraSolOn`), and PDE-level Theorem 1 uniqueness for Dirichlet,
Neumann, and Robin boundary conditions from Sections 1–2 of Okrasińska-Płociniczak and Płociniczak
(`arXiv:2106.05138v2`).

## Main declarations

* `Papers.arxiv_2106_05138.tendsto_flux_pmeVolterraProfile_zero`: vanishing right-hand
  flux limit $\lim_{z \to 0^+} y(z)^m y'(z) = 0$ for `pmeVolterraProfile`.
* `Papers.arxiv_2106_05138.flux_selfSimilarProfileU_zero_of_gt`,
  `Papers.arxiv_2106_05138.tendsto_flux_selfSimilarProfileU_wettingFront`: zero spatial
  flux of `selfSimilarProfileU` for $\eta > \eta^*$ and left-hand interface limit
  $\lim_{\eta \to (\eta^*)^-} U(\eta)^m U'(\eta) = 0$.
* `Papers.arxiv_2106_05138.isPowerVolterraSolOn_of_selfSimilarPdeSol`: forward PDE-to-Volterra
  reduction proving that for any compactly supported profile $U$ on $[0, \infty)$ with wetting front
  $\eta^* > 0$, positivity on $(0, \eta^*)$, zero interface flux at $(\eta^*)^-$, and PDE
  satisfaction off $x = \eta^* t^b$, the rescaled profile $y'(z) = (\eta^*)^{-2/m} U(\eta^*(1 - z))$
  solves `IsPowerVolterraSolOn (fractionalPmeKernel ...) m 1 y'`, is strictly positive on $(0, 1]$,
  and coincides with `pmeVolterraProfile` on $[0, 1]$.
* `Papers.arxiv_2106_05138.theorem1_unique_selfSimilar_profile`,
  `Papers.arxiv_2106_05138.theorem1_dirichlet_unique`,
  `Papers.arxiv_2106_05138.theorem1_neumann_unique`,
  `Papers.arxiv_2106_05138.theorem1_robin_unique`: PDE-level Theorem 1 uniqueness of the
  self-similar profile $U$, wetting front $\eta^*$, and half-line solution $u(x, t)$ without
  assuming `IsPowerVolterraSolOn`.
* `Papers.arxiv_2106_05138.dirichletPmeSol_unique_witness`,
  `Papers.arxiv_2106_05138.neumannPmeSol_unique_witness`,
  `Papers.arxiv_2106_05138.robinPmeSol_unique_witness`: joint non-vacuity verifications
  confirming that the constructed Dirichlet, Neumann, and Robin self-similar profiles and
  wetting fronts satisfy all hypotheses of `theorem1_dirichlet_unique`,
  `theorem1_neumann_unique`, and `theorem1_robin_unique`.

## Source correspondence

* `arXiv:2106.05138v2` (`main3.tex`, Section 2):
  - `\label{eqn:InitialConditionY}`: `tendsto_flux_pmeVolterraProfile_zero`.
  - `\label{eqn:CompactSupportFlux}`: `flux_selfSimilarProfileU_zero_of_gt`,
    `tendsto_flux_selfSimilarProfileU_wettingFront`.
  - `\label{eqn:SelfSimilarEq}`, `\label{eqn:VolterraRobin}` (forward reduction):
    `isPowerVolterraSolOn_of_selfSimilarPdeSol`.
  - Theorem 1 uniqueness: `theorem1_unique_selfSimilar_profile`,
    `theorem1_dirichlet_unique`, `theorem1_neumann_unique`, `theorem1_robin_unique`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_05138

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Interval

/-! ### 1. Zero-Flux Interface Properties -/

private lemma exists_continuous_gAlphaOp_ext (α a b : ℝ) {y : ℝ → ℝ}
    (hα1 : α < 1) (ha : -1 < a) (hb0 : 0 < b) (hy : ContinuousOn y (Icc 0 1)) :
    ∃ Gext : ℝ → ℝ, Continuous Gext ∧ EqOn Gext (gAlphaOp α a b y) (Icc 0 1) := by
  have hG_cont : ContinuousOn (gAlphaOp α a b y) (Icc 0 1) :=
    continuousOn_gAlphaOp hα1 ha hb0 hy
  let proj := Set.projIcc (0 : ℝ) 1 zero_le_one
  refine ⟨fun s ↦ gAlphaOp α a b y (proj s),
    hG_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun s ↦ (proj s).2,
    fun s hs ↦ ?_⟩
  simp [proj, Set.projIcc_of_mem zero_le_one hs]

/-- Right-hand zero-flux endpoint limit $\lim_{z \to 0^+} y(z)^m y'(z) = 0$ for
`pmeVolterraProfile`. -/
theorem tendsto_flux_pmeVolterraProfile_zero {α a b m A B : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 < B) :
    Tendsto (fun z ↦ pmeVolterraProfile α a b m A B z ^ m *
      deriv (pmeVolterraProfile α a b m A B) z) (𝓝[>] 0) (𝓝 0) := by
  let y := pmeVolterraProfile α a b m A B
  let G := gAlphaOp α a b y
  have hy := isPowerVolterraSolOn_pmeVolterraProfile hα0 hα1 ha hb0 hb1 hm hA hB
  obtain ⟨Gext, hGext_cont, hGext_eq⟩ :=
    exists_continuous_gAlphaOp_ext α a b hα1 (by linarith) hb0 hy.continuousOn
  let F : ℝ → ℝ := fun z ↦ B * (1 - z) * Gext z + (A + B) * ∫ s in (0 : ℝ)..z, Gext s
  have hF_cont : ContinuousAt F 0 := by
    have h1 : ContinuousAt (fun z : ℝ ↦ B * (1 - z) * Gext z) 0 :=
      (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).mul hGext_cont.continuousAt
    have h2 : ContinuousAt (fun z : ℝ ↦ (A + B) * ∫ s in (0 : ℝ)..z, Gext s) 0 :=
      ((hGext_cont.integral_hasStrictDerivAt 0 0).hasDerivAt.const_mul (A + B)).continuousAt
    exact h1.add h2
  have hF0 : F 0 = 0 := by
    dsimp only [F]
    rw [hGext_eq ⟨le_rfl, zero_le_one⟩, gAlphaOp_zero, intervalIntegral.integral_same]
    ring
  have hlim : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := (hF_cont.continuousWithinAt (s := Ioi 0)).tendsto
    rwa [hF0] at ht
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with z hz
  dsimp only [F]
  have hI : ∫ s in (0 : ℝ)..z, G s = ∫ s in (0 : ℝ)..z, Gext s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hz.1.le] at hs
    exact (hGext_eq ⟨hs.1, hs.2.trans hz.2.le⟩).symm
  rw [pmeVolterraProfile_flux_eq hα0 hα1 ha hb0 hb1 hm hA hB hz,
    hGext_eq ⟨hz.1.le, hz.2.le⟩, hI]

/-- Vanishing spatial flux $U(\eta)^m U'(\eta) = 0$ of `selfSimilarProfileU` outside the support
$\eta > \eta^*$. -/
theorem flux_selfSimilarProfileU_zero_of_gt {ηstar m η : ℝ} (y : ℝ → ℝ) (hη : ηstar < η) :
    selfSimilarProfileU ηstar m y η ^ m * deriv (selfSimilarProfileU ηstar m y) η = 0 := by
  have hev : selfSimilarProfileU ηstar m y =ᶠ[𝓝 η] 0 := by
    filter_upwards [Ioi_mem_nhds hη] with ξ hξ
    exact selfSimilarProfileU_of_gt hξ
  have hd : deriv (selfSimilarProfileU ηstar m y) η = 0 :=
    ((hasDerivAt_const η (0 : ℝ)).congr_of_eventuallyEq hev).deriv
  rw [hd, mul_zero]

/-- Left-hand zero-flux wetting-front limit
$\lim_{\eta \to (\eta^*)^-} U(\eta)^m U'(\eta) = 0$ for `selfSimilarProfileU` built from
`pmeVolterraProfile`. -/
theorem tendsto_flux_selfSimilarProfileU_wettingFront {α a b m A B ηstar : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 < B) (hηstar : 0 < ηstar) :
    Tendsto (fun η ↦
      selfSimilarProfileU ηstar m (pmeVolterraProfile α a b m A B) η ^ m *
        deriv (selfSimilarProfileU ηstar m (pmeVolterraProfile α a b m A B)) η)
      (𝓝[<] ηstar) (𝓝 0) := by
  let y := pmeVolterraProfile α a b m A B
  let U := selfSimilarProfileU ηstar m y
  have hy := isPowerVolterraSolOn_pmeVolterraProfile hα0 hα1 ha hb0 hb1 hm hA hB
  have hmap : Tendsto (fun η : ℝ ↦ 1 - η / ηstar) (𝓝[<] ηstar) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun η : ℝ ↦ 1 - η / ηstar) ηstar :=
        continuousAt_const.sub (continuousAt_id.div_const ηstar)
      have h0 : 1 - ηstar / ηstar = 0 := by rw [div_self hηstar.ne', sub_self]
      exact h0 ▸ (hc.continuousWithinAt (s := Iio ηstar)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with η hη
      exact sub_pos.mpr ((div_lt_one hηstar).mpr (mem_Iio.mp hη))
  have hflux_y :=
    (tendsto_flux_pmeVolterraProfile_zero hα0 hα1 ha hb0 hb1 hm hA hB).comp hmap
  have hmul := hflux_y.const_mul (-(ηstar ^ (2 / m + 1)))
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hηstar] with η hη
  have hz : 1 - η / ηstar ∈ Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr ((div_lt_one hηstar).mpr hη.2), sub_lt_self 1 (div_pos hη.1 hηstar)⟩
  have hdy := hasDerivAt_pmeVolterraProfile hα0 hα1 ha hb0 hb1 hm hA hB hz
  have haff : HasDerivAt (fun x : ℝ ↦ 1 - x / ηstar) (-ηstar⁻¹) η :=
    ((hasDerivAt_const η 1).sub ((hasDerivAt_id η).div_const ηstar)).congr_deriv (by ring)
  have hUd : HasDerivAt U (ηstar ^ (2 / m) * (deriv y (1 - η / ηstar) * -ηstar⁻¹)) η := by
    refine (((hdy.differentiableAt.hasDerivAt).comp η haff).const_mul
      (ηstar ^ (2 / m))).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hη.1 hη.2] with ξ hξ
    exact selfSimilarProfileU_of_le hξ.2.le
  have hU_pow : U η ^ m = ηstar ^ (2 : ℝ) * y (1 - η / ηstar) ^ m := by
    dsimp only [U]
    rw [selfSimilarProfileU_of_le hη.2.le,
      Real.mul_rpow (Real.rpow_nonneg hηstar.le _) (hy.nonneg ⟨hz.1.le, hz.2.le⟩),
      ← Real.rpow_mul hηstar.le, show (2 / m) * m = 2 by (field_simp [hm.ne'])]
  have hexp : ηstar ^ (2 : ℝ) * ηstar ^ (2 / m) * ηstar⁻¹ = ηstar ^ (2 / m + 1) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hηstar, ← Real.rpow_add hηstar]
    congr 1; ring
  dsimp only [Function.comp_def]
  change -(ηstar ^ (2 / m + 1)) * (y (1 - η / ηstar) ^ m * deriv y (1 - η / ηstar)) =
    U η ^ m * deriv U η
  rw [hU_pow, hUd.deriv]
  calc -(ηstar ^ (2 / m + 1)) * (y (1 - η / ηstar) ^ m * deriv y (1 - η / ηstar))
      = -(ηstar ^ (2 : ℝ) * ηstar ^ (2 / m) * ηstar⁻¹) *
          (y (1 - η / ηstar) ^ m * deriv y (1 - η / ηstar)) := by rw [hexp]
    _ = (ηstar ^ (2 : ℝ) * y (1 - η / ηstar) ^ m) *
          (ηstar ^ (2 / m) * (deriv y (1 - η / ηstar) * -ηstar⁻¹)) := by ring

/-! ### 2. Forward PDE-to-Volterra Reduction -/

private lemma selfSimilar_pde_implies_similarity_ode {α m ηstar η : ℝ}
    {P : SelfSimilarExponents} {U : ℝ → ℝ}
    (hP : IsSelfSimilarConsistent α m P) (hb0 : 0 < P.b) (hη : η ∈ Ioo 0 ηstar)
    (hpde : ∀ x t, 0 < x → 0 < t → x ≠ ηstar * t ^ P.b →
      IsFractionalPmeSolAt α m (selfSimilarAnsatz P.a P.b U) x t) :
    DifferentiableAt ℝ U η ∧
    DifferentiableAt ℝ (erdelyiKoberIntegral (-1 / P.b) P.a (1 - α) U) η ∧
    HasDerivAt (fun ξ ↦ U ξ ^ m * deriv U ξ)
      (P.A * erdelyiKoberIntegral (-1 / P.b) P.a (1 - α) U η -
        P.B * η * deriv (erdelyiKoberIntegral (-1 / P.b) P.a (1 - α) U) η) η := by
  let u := selfSimilarAnsatz P.a P.b U
  let E := erdelyiKoberIntegral (-1 / P.b) P.a (1 - α) U
  let F := MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ u η s)
  have hne1 : η ≠ ηstar * (1 : ℝ) ^ P.b := by
    rw [Real.one_rpow, mul_one]
    exact hη.2.ne
  obtain ⟨_, hF_diff, hu_loc, hflux_diff, hpde_eq⟩ :=
    isFractionalPmeSolAt_iff.mp (hpde η 1 hη.1 one_pos hne1)
  have hu1_eq : (fun ζ ↦ u ζ 1) = U := by
    ext ζ
    simp [u]
  have hU_diff : DifferentiableAt ℝ U η := by
    rw [← hu1_eq]
    exact (hu_loc.self_of_nhds).2
  have hflux_fn : (fun ξ ↦ u ξ 1 ^ m * deriv (fun ζ ↦ u ζ 1) ξ) =
      fun ξ ↦ U ξ ^ m * deriv U ξ := by
    ext ξ
    rw [congrFun hu1_eq ξ, hu1_eq]
  rw [hflux_fn] at hflux_diff hpde_eq
  let τ_inv : ℝ → ℝ := fun ξ ↦ (ξ / η) ^ (-1 / P.b)
  have hτ_eta : τ_inv η = 1 := by
    dsimp only [τ_inv]
    rw [div_self hη.1.ne', Real.one_rpow]
  have hτ_diff : DifferentiableAt ℝ τ_inv η := by
    have hd_div : DifferentiableAt ℝ (fun ξ : ℝ ↦ ξ / η) η := differentiableAt_id.div_const η
    have hpos : (η / η : ℝ) ≠ 0 := by rw [div_self hη.1.ne']; exact one_ne_zero
    exact hd_div.rpow_const (Or.inl hpos)
  have hE_diff : DifferentiableAt ℝ E η := by
    have hF_at : DifferentiableAt ℝ F (τ_inv η) := by
      rw [hτ_eta]
      exact hF_diff
    have hF_comp : DifferentiableAt ℝ (F ∘ τ_inv) η := hF_at.comp η hτ_diff
    have hpow_comp : DifferentiableAt ℝ (fun ξ ↦ (τ_inv ξ) ^ (-(P.a - α + 1))) η :=
      hτ_diff.rpow_const (Or.inl (by rw [hτ_eta]; exact one_ne_zero))
    refine (hpow_comp.mul hF_comp).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hη.1] with ξ hξ
    have hξ_pos : 0 < ξ := hξ
    have hquot : 0 < ξ / η := div_pos hξ_pos hη.1
    have hτ_pos : 0 < τ_inv ξ := Real.rpow_pos_of_pos hquot _
    have harg_inv : η * (τ_inv ξ) ^ (-P.b) = ξ := by
      dsimp only [τ_inv]
      rw [← Real.rpow_mul hquot.le, show (-1 / P.b) * (-P.b) = 1 by (field_simp [hb0.ne']),
        Real.rpow_one, mul_div_cancel₀ _ hη.1.ne']
    have hF_val : F (τ_inv ξ) = (τ_inv ξ) ^ (P.a - α + 1) * E ξ := by
      have hrl := riemannLiouvilleIntegral_selfSimilarProfile (α := α) (a := P.a) (U := U)
        (x := η) hb0 hτ_pos
      rwa [harg_inv] at hrl
    dsimp only [Pi.mul_apply, Function.comp_def]
    rw [hF_val, ← mul_assoc, ← Real.rpow_add hτ_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  have hd_pow : HasDerivAt (fun τ : ℝ ↦ τ ^ (P.a - α + 1)) (P.a - α + 1) 1 := by
    simpa using Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := P.a - α + 1) (Or.inl one_ne_zero)
  have hd_arg : HasDerivAt (fun τ : ℝ ↦ η * τ ^ (-P.b)) (-P.b * η) 1 := by
    have hd0 := (Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := -P.b)
      (Or.inl one_ne_zero)).const_mul η
    exact hd0.congr_deriv (by rw [Real.one_rpow]; ring)
  have hE_at : HasDerivAt E (deriv E η) (η * (1 : ℝ) ^ (-P.b)) := by
    simpa using hE_diff.hasDerivAt
  have hd_E : HasDerivAt (E ∘ fun τ : ℝ ↦ η * τ ^ (-P.b)) (deriv E η * (-P.b * η)) 1 :=
    hE_at.comp 1 hd_arg
  have hd_prod : HasDerivAt (fun τ : ℝ ↦ τ ^ (P.a - α + 1) * E (η * τ ^ (-P.b)))
      ((P.a - α + 1) * E (η * (1 : ℝ) ^ (-P.b)) +
        (1 : ℝ) ^ (P.a - α + 1) * (deriv E η * (-P.b * η))) 1 :=
    hd_pow.mul hd_E
  have hev_F : F =ᶠ[𝓝 (1 : ℝ)] fun τ ↦ τ ^ (P.a - α + 1) * E (η * τ ^ (-P.b)) := by
    filter_upwards [Ioi_mem_nhds one_pos] with τ hτ
    exact riemannLiouvilleIntegral_selfSimilarProfile hb0 hτ
  have hd_F := hd_prod.congr_of_eventuallyEq hev_F
  have hlhs : MeasureTheory.riemannLiouvilleDeriv α 0 (fun s ↦ u η s) 1 =
      P.A * E η - P.B * η * deriv E η := by
    rw [MeasureTheory.riemannLiouvilleDeriv_def, hd_F.deriv, Real.one_rpow, mul_one,
      Real.one_rpow, one_mul]
    have hA_eq : P.a - α + 1 = P.A := by linarith [hP.2.1]
    rw [hA_eq, ← hP.2.2]
    ring
  refine ⟨hU_diff, hE_diff, ?_⟩
  have hd_flux := hflux_diff.hasDerivAt
  rwa [← hpde_eq, hlhs] at hd_flux

private lemma const_zero_on_Ioo_of_deriv_zero_tendsto {Ψ : ℝ → ℝ}
    (hderiv : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt Ψ 0 z)
    (hlim : Tendsto Ψ (𝓝[>] 0) (𝓝 0)) :
    ∀ z ∈ Ioo (0 : ℝ) 1, Ψ z = 0 := by
  intro z hz
  have hev_const : (fun ε ↦ Ψ ε) =ᶠ[𝓝[>] 0] fun _ ↦ Ψ z := by
    filter_upwards [Ioo_mem_nhdsGT hz.1] with ε hε
    have hcont : ContinuousOn Ψ (Icc ε z) := fun x hx ↦
      (hderiv x ⟨hε.1.trans_le hx.1, hx.2.trans_lt hz.2⟩).continuousAt.continuousWithinAt
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Ψ (fun _ ↦ 0) hε.2 hcont
      fun x hx ↦ hderiv x ⟨hε.1.trans hx.1, hx.2.trans hz.2⟩
    have hsub : Ψ z - Ψ ε = 0 :=
      (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hε.2.ne')
    linarith
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev_const.symm) hlim

private lemma eqOn_pmeVolterraProfile_of_pos_on_Ioo {α a b m A B : ℝ} {y' : ℝ → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 < B)
    (hy' : MeasureTheory.IsPowerVolterraSolOn (fractionalPmeKernel α a b m A B) m 1 y')
    (hy'_pos : ∀ z ∈ Ioo (0 : ℝ) 1, 0 < y' z) :
    EqOn y' (pmeVolterraProfile α a b m A B) (Icc 0 1) := by
  let y := pmeVolterraProfile α a b m A B
  have hy := isPowerVolterraSolOn_pmeVolterraProfile hα0 hα1 ha hb0 hb1 hm hA hB
  have heq_Ico : ∀ z ∈ Ico (0 : ℝ) 1, y' z = y z := by
    intro z hz
    let X : ℝ := (z + 1) / 2
    have hX0 : 0 < X := by dsimp only [X]; linarith [hz.1]
    have hX1 : X < 1 := by dsimp only [X]; linarith [hz.2]
    have hzX : z ≤ X := by dsimp only [X]; linarith [hz.2]
    have hK_cont : ContinuousOn (Function.uncurry (fractionalPmeKernel α a b m A B))
        (Icc 0 X ×ˢ Icc 0 X) :=
      (continuousOn_fractionalPmeKernel hα1 ha hb0 hm hA hB.le).mono
        (prod_mono (Icc_subset_Icc_right hX1.le) (Icc_subset_Icc_right hX1.le))
    have hKm : 0 < pmeKernelLowerPaper α a b m B X := pmeKernelLowerPaper_pos hα1 hm hB hX1
    have hKmp : pmeKernelLowerPaper α a b m B X ≤ pmeKernelUpperPaper α b m A B X := by
      have hlo := fractionalPmeKernel_ge_paper hα1 ha hb0 hb1 hm hA hB.le hX1 le_rfl hX0.le le_rfl
        (α := α) (a := a) (b := b) (m := m) (A := A) (B := B)
      have hhi := fractionalPmeKernel_le_paper hα1 ha hb0 hb1 hm hA hB.le hX1 le_rfl hX0.le le_rfl
        (α := α) (a := a) (b := b) (m := m) (A := A) (B := B)
      exact le_of_mul_le_mul_right (hlo.trans hhi) (Real.rpow_pos_of_pos (sub_pos.mpr hX0) _)
    have hK_lo : ∀ w ∈ Icc 0 X, ∀ s ∈ Icc 0 w,
        pmeKernelLowerPaper α a b m B X * (w - s) ^ (1 - α) ≤
          fractionalPmeKernel α a b m A B w s :=
      fun _ hw _ hs ↦ fractionalPmeKernel_ge_paper hα1 ha hb0 hb1 hm hA hB.le hX1 hs.1 hs.2 hw.2
    have hK_hi : ∀ w ∈ Icc 0 X, ∀ s ∈ Icc 0 w,
        fractionalPmeKernel α a b m A B w s ≤
          pmeKernelUpperPaper α b m A B X * (w - s) ^ (1 - α) :=
      fun _ hw _ hs ↦ fractionalPmeKernel_le_paper hα1 ha hb0 hb1 hm hA hB.le hX1 hs.1 hs.2 hw.2
    have hy'X := hy'.mono_right hX1.le
    have hyX := hy.mono_right hX1.le
    have hy'X_pos : ∀ w ∈ Ioc (0 : ℝ) X, 0 < y' w := fun w hw ↦
      hy'_pos w ⟨hw.1, hw.2.trans_lt hX1⟩
    have hyX_pos : ∀ w ∈ Ioc (0 : ℝ) X, 0 < y w := fun w hw ↦
      pmeVolterraProfile_pos hα0 hα1 ha hb0 hb1 hm hA hB w ⟨hw.1, hw.2.trans hX1.le⟩
    exact hy'X.eqOn_of_pos hyX hX0 hm (sub_nonneg.mpr hα1.le)
      hKm hKmp hK_cont hK_lo hK_hi hy'X_pos hyX_pos ⟨hz.1, hzX⟩
  intro z hz
  rcases lt_or_eq_of_le hz.2 with hz_lt | rfl
  · exact heq_Ico z ⟨hz.1, hz_lt⟩
  · have hnhds : Ico (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ico_mem_nhdsLT zero_lt_one
    have hsub : 𝓝[<] (1 : ℝ) ≤ 𝓝[Icc 0 1] 1 :=
      nhdsWithin_le_iff.mpr (Filter.mem_of_superset hnhds Ico_subset_Icc_self)
    have hlim_y' : Tendsto y' (𝓝[<] 1) (𝓝 (y' 1)) :=
      (hy'.continuousOn 1 ⟨zero_le_one, le_rfl⟩).tendsto.mono_left hsub
    have hlim_y : Tendsto y (𝓝[<] 1) (𝓝 (y 1)) :=
      (hy.continuousOn 1 ⟨zero_le_one, le_rfl⟩).tendsto.mono_left hsub
    exact tendsto_nhds_unique hlim_y'
      (hlim_y.congr' (Filter.eventually_of_mem hnhds fun w hw ↦ (heq_Ico w hw).symm))

/-- Forward PDE-to-Volterra reduction: if $U$ is continuous on $[0, \infty)$, strictly positive on
$(0, \eta^*)$, vanishes on $(\eta^*, \infty)$, has vanishing interface flux
$\lim_{\eta \to (\eta^*)^-} U(\eta)^m U'(\eta) = 0$, and `selfSimilarAnsatz P.a P.b U` solves
`IsFractionalPmeSolAt α m` off the free boundary $x = \eta^* t^b$, then
$y'(z) = (\eta^*)^{-2/m} U(\eta^*(1 - z))$ solves `IsPowerVolterraSolOn` with kernel
`fractionalPmeKernel α P.a P.b m P.A P.B` on $[0, 1]$, is strictly positive on $(0, 1]$, and
coincides with `pmeVolterraProfile` on $[0, 1]$. -/
theorem isPowerVolterraSolOn_of_selfSimilarPdeSol {α m ηstar : ℝ} {P : SelfSimilarExponents}
    {U : ℝ → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hm : 0 < m)
    (hP : IsSelfSimilarConsistent α m P)
    (hA : 0 ≤ P.A) (hB0 : 0 < P.B) (hB1 : P.B ≤ 1) (ha : 0 ≤ P.a)
    (hηstar : 0 < ηstar)
    (hU_cont : ContinuousOn U (Ici 0))
    (hU_pos : ∀ η ∈ Ioo 0 ηstar, 0 < U η)
    (hU_supp : ∀ η > ηstar, U η = 0)
    (hU_flux : Tendsto (fun η ↦ U η ^ m * deriv U η) (𝓝[<] ηstar) (𝓝 0))
    (hpde : ∀ x t, 0 < x → 0 < t → x ≠ ηstar * t ^ P.b →
      IsFractionalPmeSolAt α m (selfSimilarAnsatz P.a P.b U) x t) :
    let y' : ℝ → ℝ := fun z ↦ ηstar ^ (-(2 / m)) * U (ηstar * (1 - z))
    MeasureTheory.IsPowerVolterraSolOn (fractionalPmeKernel α P.a P.b m P.A P.B) m 1 y' ∧
      (∀ z ∈ Ioc (0 : ℝ) 1, 0 < y' z) ∧
      EqOn y' (pmeVolterraProfile α P.a P.b m P.A P.B) (Icc 0 1) := by
  intro y'
  have hb0 : 0 < P.b := hP.2.2 ▸ hB0
  have hb1 : P.b ≤ 1 := hP.2.2 ▸ hB1
  have hy'_cont : ContinuousOn y' (Icc 0 1) := by
    have hmap : MapsTo (fun z : ℝ ↦ ηstar * (1 - z)) (Icc 0 1) (Ici 0) := fun z hz ↦
      mul_nonneg hηstar.le (sub_nonneg.mpr hz.2)
    exact continuousOn_const.mul (hU_cont.comp (by fun_prop) hmap)
  have hU_eta : U ηstar = 0 := by
    have hgt : Ioi ηstar ∈ 𝓝[>] ηstar := self_mem_nhdsWithin
    have hsub : 𝓝[>] ηstar ≤ 𝓝[Ici 0] ηstar :=
      nhdsWithin_le_iff.mpr
        (Filter.mem_of_superset hgt fun ξ hξ ↦ hηstar.le.trans (mem_Ioi.mp hξ).le)
    have hlim1 : Tendsto U (𝓝[>] ηstar) (𝓝 (U ηstar)) :=
      (hU_cont ηstar hηstar.le).tendsto.mono_left hsub
    have hlim0 : Tendsto U (𝓝[>] ηstar) (𝓝 0) :=
      tendsto_const_nhds.congr' (Filter.eventually_of_mem hgt fun ξ hξ ↦ (hU_supp ξ hξ).symm)
    exact tendsto_nhds_unique hlim1 hlim0
  have hy'0 : y' 0 = 0 := by
    dsimp only [y']
    rw [sub_zero, mul_one, hU_eta, mul_zero]
  have hy'_pos_oo : ∀ z ∈ Ioo (0 : ℝ) 1, 0 < y' z := fun z hz ↦ by
    have harg : ηstar * (1 - z) ∈ Ioo 0 ηstar :=
      ⟨mul_pos hηstar (sub_pos.mpr hz.2), mul_lt_of_lt_one_right hηstar (sub_lt_self 1 hz.1)⟩
    exact mul_pos (Real.rpow_pos_of_pos hηstar _) (hU_pos _ harg)
  have hy'_nn : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ y' z := by
    intro z hz
    rcases eq_or_lt_of_le hz.1 with rfl | hz0
    · exact hy'0.symm.le
    · rcases lt_or_eq_of_le hz.2 with hz1 | rfl
      · exact (hy'_pos_oo z ⟨hz0, hz1⟩).le
      · have hnhds : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
        have hsub : 𝓝[<] (1 : ℝ) ≤ 𝓝[Icc 0 1] 1 :=
          nhdsWithin_le_iff.mpr (Filter.mem_of_superset hnhds Ioo_subset_Icc_self)
        have hlim : Tendsto y' (𝓝[<] 1) (𝓝 (y' 1)) :=
          (hy'_cont 1 ⟨zero_le_one, le_rfl⟩).tendsto.mono_left hsub
        exact ge_of_tendsto hlim (Filter.eventually_of_mem hnhds fun w hw ↦ (hy'_pos_oo w hw).le)
  have hU_rep : ∀ η ∈ Icc 0 ηstar, U η = ηstar ^ (2 / m) * y' (1 - η / ηstar) := fun η hη ↦ by
    dsimp only [y']
    have h1 : ηstar * (1 - (1 - η / ηstar)) = η := by field_simp [hηstar.ne']; ring
    rw [h1, ← mul_assoc, ← Real.rpow_add hηstar, add_neg_cancel, Real.rpow_zero, one_mul]
  let E := erdelyiKoberIntegral (-1 / P.b) P.a (1 - α) U
  let G := gAlphaOp α P.a P.b y'
  have hEG : ∀ z ∈ Icc (0 : ℝ) 1, G z = ηstar ^ (-(2 / m)) * E (ηstar * (1 - z)) := fun z hz ↦ by
    have hred := erdelyiKoberIntegral_selfSimilarProfile (C := ηstar ^ (2 / m))
      hα1 (by linarith : -1 < P.a) hb0 hηstar hz.1 hz.2 hy'_cont hU_supp hU_rep
    change G z =
      ηstar ^ (-(2 / m)) * erdelyiKoberIntegral (-1 / P.b) P.a (1 - α) U (ηstar * (1 - z))
    rw [hred, ← mul_assoc, ← Real.rpow_add hηstar, neg_add_cancel, Real.rpow_zero, one_mul]
  have hy'_flux_rel : ∀ z ∈ Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ y' z ∧
      y' z ^ m * deriv y' z =
        -(ηstar ^ (-1 - 2 / m)) * (U (ηstar * (1 - z)) ^ m * deriv U (ηstar * (1 - z))) := by
    intro z hz
    have hη_mem : ηstar * (1 - z) ∈ Ioo 0 ηstar :=
      ⟨mul_pos hηstar (sub_pos.mpr hz.2), mul_lt_of_lt_one_right hηstar (sub_lt_self 1 hz.1)⟩
    obtain ⟨hU_d, _, _⟩ := selfSimilar_pde_implies_similarity_ode hP hb0 hη_mem hpde
    have haff : HasDerivAt (fun w : ℝ ↦ ηstar * (1 - w)) (-ηstar) z :=
      (((hasDerivAt_const z 1).sub (hasDerivAt_id z)).const_mul ηstar).congr_deriv (by ring)
    have hy'_d : HasDerivAt y'
        (ηstar ^ (-(2 / m)) * (deriv U (ηstar * (1 - z)) * (-ηstar))) z :=
      ((hU_d.hasDerivAt.comp z haff).const_mul (ηstar ^ (-(2 / m))))
    have hpow_m : y' z ^ m = ηstar ^ (-2 : ℝ) * U (ηstar * (1 - z)) ^ m := by
      dsimp only [y']
      rw [Real.mul_rpow (Real.rpow_nonneg hηstar.le _) (hU_pos _ hη_mem).le,
        ← Real.rpow_mul hηstar.le, show -(2 / m) * m = -2 by (field_simp [hm.ne'])]
    have hexp : ηstar ^ (-2 : ℝ) * ηstar ^ (-(2 / m)) * ηstar = ηstar ^ (-1 - 2 / m) := by
      calc ηstar ^ (-2 : ℝ) * ηstar ^ (-(2 / m)) * ηstar
          = ηstar ^ (-2 : ℝ) * ηstar ^ (-(2 / m)) * ηstar ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = ηstar ^ (-1 - 2 / m) := by
          rw [← Real.rpow_add hηstar, ← Real.rpow_add hηstar]; congr 1; ring
    refine ⟨hy'_d.differentiableAt, ?_⟩
    rw [hpow_m, hy'_d.deriv]
    calc (ηstar ^ (-2 : ℝ) * U (ηstar * (1 - z)) ^ m) *
          (ηstar ^ (-(2 / m)) * (deriv U (ηstar * (1 - z)) * -ηstar))
        = -(ηstar ^ (-2 : ℝ) * ηstar ^ (-(2 / m)) * ηstar) *
            (U (ηstar * (1 - z)) ^ m * deriv U (ηstar * (1 - z))) := by ring
      _ = -(ηstar ^ (-1 - 2 / m)) * (U (ηstar * (1 - z)) ^ m * deriv U (ηstar * (1 - z))) := by
          rw [hexp]
  obtain ⟨Gext, hGext_cont, hGext_eq⟩ :=
    exists_continuous_gAlphaOp_ext α P.a P.b hα1 (by linarith) hb0 hy'_cont
  let Ψ : ℝ → ℝ := fun z ↦
    y' z ^ m * deriv y' z - P.B * (1 - z) * G z - (P.A + P.B) * ∫ s in (0 : ℝ)..z, Gext s
  have hΨ_deriv : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt Ψ 0 z := by
    intro z hz
    let η := ηstar * (1 - z)
    have hη_mem : η ∈ Ioo 0 ηstar :=
      ⟨mul_pos hηstar (sub_pos.mpr hz.2), mul_lt_of_lt_one_right hηstar (sub_lt_self 1 hz.1)⟩
    obtain ⟨_, hE_d, hU_ode⟩ := selfSimilar_pde_implies_similarity_ode hP hb0 hη_mem hpde
    have haff : HasDerivAt (fun w : ℝ ↦ ηstar * (1 - w)) (-ηstar) z :=
      (((hasDerivAt_const z 1).sub (hasDerivAt_id z)).const_mul ηstar).congr_deriv (by ring)
    have hd_G : HasDerivAt G (ηstar ^ (-(2 / m)) * (deriv E η * (-ηstar))) z := by
      refine (((hE_d.hasDerivAt.comp z haff).const_mul (ηstar ^ (-(2 / m)))).congr_of_eventuallyEq
        ?_)
      filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw
      exact hEG w ⟨hw.1.le, hw.2.le⟩
    have hd_flux_comp := ((hU_ode.comp z haff).const_mul (-(ηstar ^ (-1 - 2 / m))))
    have hd_flux_y' : HasDerivAt (fun w ↦ y' w ^ m * deriv y' w)
        (P.A * G z + P.B * (1 - z) * (ηstar ^ (-(2 / m)) * (deriv E η * (-ηstar)))) z := by
      refine (hd_flux_comp.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw
        exact (hy'_flux_rel w hw).2
      · have hexp : -(ηstar ^ (-1 - 2 / m)) * (-ηstar) = ηstar ^ (-(2 / m)) := by
          calc -(ηstar ^ (-1 - 2 / m)) * (-ηstar)
              = ηstar ^ (-1 - 2 / m) * ηstar ^ (1 : ℝ) := by rw [Real.rpow_one]; ring
            _ = ηstar ^ (-(2 / m)) := by rw [← Real.rpow_add hηstar]; congr 1; ring
        have hGz : G z = ηstar ^ (-(2 / m)) * E η := hEG z ⟨hz.1.le, hz.2.le⟩
        calc -(ηstar ^ (-1 - 2 / m)) * ((P.A * E η - P.B * η * deriv E η) * -ηstar)
            = (-(ηstar ^ (-1 - 2 / m)) * -ηstar) * (P.A * E η - P.B * η * deriv E η) := by ring
          _ = ηstar ^ (-(2 / m)) * (P.A * E η - P.B * η * deriv E η) := by rw [hexp]
          _ = P.A * (ηstar ^ (-(2 / m)) * E η) +
                P.B * (1 - z) * (ηstar ^ (-(2 / m)) * (deriv E η * -ηstar)) := by
              dsimp only [η]; ring
          _ = P.A * G z + P.B * (1 - z) * (ηstar ^ (-(2 / m)) * (deriv E η * -ηstar)) := by
              rw [hGz]
    have hd_lin : HasDerivAt (fun w : ℝ ↦ P.B * (1 - w)) (-P.B) z :=
      (((hasDerivAt_const z 1).sub (hasDerivAt_id z)).const_mul P.B).congr_deriv (by ring)
    have hd_BG := hd_lin.mul hd_G
    have hd_int := (hGext_cont.integral_hasStrictDerivAt 0 z).hasDerivAt.const_mul (P.A + P.B)
    refine ((hd_flux_y'.sub hd_BG).sub hd_int).congr_deriv ?_
    rw [hGext_eq ⟨hz.1.le, hz.2.le⟩]
    ring
  have hΨ_lim : Tendsto Ψ (𝓝[>] 0) (𝓝 0) := by
    have hmap : Tendsto (fun z : ℝ ↦ ηstar * (1 - z)) (𝓝[>] 0) (𝓝[<] ηstar) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun z : ℝ ↦ ηstar * (1 - z)) 0 :=
          continuousAt_const.mul (continuousAt_const.sub continuousAt_id)
        have h0 : ηstar * (1 - 0) = ηstar := by ring
        have ht : Tendsto (fun z : ℝ ↦ ηstar * (1 - z)) (𝓝[>] 0) (𝓝 (ηstar * (1 - 0))) :=
          (hc.continuousWithinAt (s := Ioi 0)).tendsto
        rwa [h0] at ht
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact mul_lt_of_lt_one_right hηstar (sub_lt_self 1 (mem_Ioi.mp hz))
    have h1 : Tendsto (fun z ↦ y' z ^ m * deriv y' z) (𝓝[>] 0) (𝓝 0) := by
      have hm0 := (hU_flux.comp hmap).const_mul (-(ηstar ^ (-1 - 2 / m)))
      rw [mul_zero] at hm0
      refine hm0.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with z hz
      exact (hy'_flux_rel z hz).2.symm
    let R : ℝ → ℝ := fun z ↦ P.B * (1 - z) * Gext z + (P.A + P.B) * ∫ s in (0 : ℝ)..z, Gext s
    have hR_cont : ContinuousAt R 0 :=
      ((continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).mul
        hGext_cont.continuousAt).add
        ((hGext_cont.integral_hasStrictDerivAt 0 0).hasDerivAt.const_mul (P.A + P.B)).continuousAt
    have hR0 : R 0 = 0 := by
      dsimp only [R]
      rw [hGext_eq ⟨le_rfl, zero_le_one⟩, gAlphaOp_zero, intervalIntegral.integral_same]
      ring
    have h2 : Tendsto R (𝓝[>] 0) (𝓝 0) := by
      have ht : Tendsto R (𝓝[>] 0) (𝓝 (R 0)) := (hR_cont.continuousWithinAt (s := Ioi 0)).tendsto
      rwa [hR0] at ht
    have hdiff := h1.sub h2
    rw [sub_zero] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with z hz
    dsimp only [Ψ, R]
    rw [hGext_eq ⟨hz.1.le, hz.2.le⟩]
    ring
  have hΨ_zero := const_zero_on_Ioo_of_deriv_zero_tendsto hΨ_deriv hΨ_lim
  let g₁ : ℝ → ℝ := fun s ↦ (m + 1) * (P.B * (1 - s) - (P.A + P.B) * s) * Gext s
  let g₂ : ℝ → ℝ := fun s ↦ (m + 1) * (P.A + P.B) * Gext s
  have hg₁_cont : Continuous g₁ := by dsimp only [g₁]; fun_prop
  have hg₂_cont : Continuous g₂ := by dsimp only [g₂]; fun_prop
  let H : ℝ → ℝ := fun z ↦ (∫ s in (0 : ℝ)..z, g₁ s) + z * ∫ s in (0 : ℝ)..z, g₂ s
  let Φ : ℝ → ℝ := fun z ↦ y' z ^ (m + 1) - H z
  have hH_cont : Continuous H :=
    (intervalIntegral.continuous_primitive (fun a b ↦ hg₁_cont.intervalIntegrable a b) 0).add
      (continuous_id.mul
        (intervalIntegral.continuous_primitive (fun a b ↦ hg₂_cont.intervalIntegrable a b) 0))
  have hΦ_cont : ContinuousOn Φ (Icc 0 1) :=
    (hy'_cont.rpow_const fun _ _ ↦ Or.inr (by linarith : 0 ≤ m + 1)).sub hH_cont.continuousOn
  have hΦ0 : Φ 0 = 0 := by
    dsimp only [Φ, H]
    rw [hy'0, Real.zero_rpow (by linarith : m + 1 ≠ 0), intervalIntegral.integral_same,
      zero_mul, add_zero, sub_self]
  have hΦ_deriv : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt Φ 0 z := by
    intro z hz
    have hy'z_pos : 0 < y' z := hy'_pos_oo z hz
    have hy'_d : HasDerivAt y' (deriv y' z) z := (hy'_flux_rel z hz).1.hasDerivAt
    have hd_pow : HasDerivAt (fun w ↦ y' w ^ (m + 1)) ((m + 1) * y' z ^ m * deriv y' z) z := by
      have hd0 := (Real.hasDerivAt_rpow_const (p := m + 1) (Or.inl hy'z_pos.ne')).comp z hy'_d
      exact hd0.congr_deriv (by rw [add_sub_cancel_right])
    have hd₁ := (hg₁_cont.integral_hasStrictDerivAt 0 z).hasDerivAt
    have hd₂ := (hg₂_cont.integral_hasStrictDerivAt 0 z).hasDerivAt
    have hd_H : HasDerivAt H
        ((m + 1) * (P.B * (1 - z) * G z + (P.A + P.B) * ∫ s in (0 : ℝ)..z, Gext s)) z := by
      refine (hd₁.add ((hasDerivAt_id z).mul hd₂)).congr_deriv ?_
      have hint_eq : ∫ s in (0 : ℝ)..z, g₂ s =
          (m + 1) * (P.A + P.B) * ∫ s in (0 : ℝ)..z, Gext s := by
        dsimp only [g₂]
        exact intervalIntegral.integral_const_mul _ _
      dsimp only [g₁, g₂, id_eq]
      rw [hGext_eq ⟨hz.1.le, hz.2.le⟩, one_mul, hint_eq]
      ring
    have hflux_eq : y' z ^ m * deriv y' z =
        P.B * (1 - z) * G z + (P.A + P.B) * ∫ s in (0 : ℝ)..z, Gext s := by
      linarith [hΨ_zero z hz]
    exact (hd_pow.sub hd_H).congr_deriv (by linear_combination (m + 1) * hflux_eq)
  have hΦ_eq_zero : ∀ z ∈ Icc (0 : ℝ) 1, Φ z = 0 := by
    intro z hz
    rcases eq_or_lt_of_le hz.1 with rfl | hz0
    · exact hΦ0
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Φ (fun _ ↦ 0) hz0
        (hΦ_cont.mono (Icc_subset_Icc_right hz.2))
        fun x hx ↦ hΦ_deriv x ⟨hx.1, hx.2.trans_le hz.2⟩
      have hsub : Φ z - Φ 0 = 0 :=
        (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hz0.ne')
      linarith [hΦ0]
  have hy'_sol : MeasureTheory.IsPowerVolterraSolOn
      (fractionalPmeKernel α P.a P.b m P.A P.B) m 1 y' := by
    refine ⟨hy'_cont, hy'_nn, fun z hz ↦ ?_⟩
    have h1 : y' z ^ (m + 1) = H z := sub_eq_zero.mp (hΦ_eq_zero z hz)
    have hH_eq : H z = ∫ s in (0 : ℝ)..z, volterraFKernel m P.A P.B z s * G s := by
      have hint₁ : IntervalIntegrable g₁ volume 0 z := hg₁_cont.intervalIntegrable 0 z
      have hint₂ : IntervalIntegrable g₂ volume 0 z := hg₂_cont.intervalIntegrable 0 z
      dsimp only [H]
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add hint₁ (hint₂.const_mul z)]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hz.1] at hs
      rw [volterraFKernel_def]
      dsimp only [g₁, g₂]
      rw [hGext_eq ⟨hs.1, hs.2.trans hz.2⟩]
      ring
    rw [h1, hH_eq]
    exact integral_volterraFKernel_mul_gAlphaOp_eq hα1 ha hb0 hy'_cont hz
  have hy'_eq : EqOn y' (pmeVolterraProfile α P.a P.b m P.A P.B) (Icc 0 1) :=
    eqOn_pmeVolterraProfile_of_pos_on_Ioo hα0 hα1 ha hb0 hb1 hm hA hB0 hy'_sol hy'_pos_oo
  refine ⟨hy'_sol, fun z hz ↦ ?_, hy'_eq⟩
  rw [hy'_eq ⟨hz.1.le, hz.2⟩]
  exact pmeVolterraProfile_pos hα0 hα1 ha hb0 hb1 hm hA hB0 z hz

/-! ### 3. PDE-Level Uniqueness of Self-Similar Profiles and Wetting Fronts -/

/-- PDE-level uniqueness of the self-similar profile and half-line solution for a fixed wetting
front $\eta^* > 0$: any continuous profile $U$ on $[0, \infty)$ that is positive on $(0, \eta^*)$,
vanishes on $(\eta^*, \infty)$, has zero interface flux at $(\eta^*)^-$, and solves
`IsFractionalPmeSolAt α m` off $x = \eta^* t^b$ coincides with
`selfSimilarProfileU ηstar m (pmeVolterraProfile ...)` on $[0, \infty)$ and yields the constructed
PDE solution `selfSimilarPmeSol` for all $x \ge 0$ and $t \in \mathbb{R}$. -/
theorem theorem1_unique_selfSimilar_profile {α m ηstar : ℝ} {P : SelfSimilarExponents}
    {U : ℝ → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hm : 0 < m)
    (hP : IsSelfSimilarConsistent α m P)
    (hA : 0 ≤ P.A) (hB0 : 0 < P.B) (hB1 : P.B ≤ 1) (ha : 0 ≤ P.a)
    (hηstar : 0 < ηstar)
    (hU_cont : ContinuousOn U (Ici 0))
    (hU_pos : ∀ η ∈ Ioo 0 ηstar, 0 < U η)
    (hU_supp : ∀ η > ηstar, U η = 0)
    (hU_flux : Tendsto (fun η ↦ U η ^ m * deriv U η) (𝓝[<] ηstar) (𝓝 0))
    (hpde : ∀ x t, 0 < x → 0 < t → x ≠ ηstar * t ^ P.b →
      IsFractionalPmeSolAt α m (selfSimilarAnsatz P.a P.b U) x t) :
    EqOn U (selfSimilarProfileU ηstar m (pmeVolterraProfile α P.a P.b m P.A P.B)) (Ici 0) ∧
    ∀ x ≥ 0, ∀ t : ℝ,
      selfSimilarAnsatz P.a P.b U x t =
        selfSimilarPmeSol P ηstar m (pmeVolterraProfile α P.a P.b m P.A P.B) x t := by
  obtain ⟨_, _, hy'_eq⟩ := isPowerVolterraSolOn_of_selfSimilarPdeSol hα0 hα1 hm hP hA hB0 hB1 ha
    hηstar hU_cont hU_pos hU_supp hU_flux hpde
  have hU_eq : EqOn U
      (selfSimilarProfileU ηstar m (pmeVolterraProfile α P.a P.b m P.A P.B)) (Ici 0) := by
    intro η hη
    rcases le_or_gt η ηstar with hle | hgt
    · have hz : 1 - η / ηstar ∈ Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr ((div_le_one hηstar).mpr hle),
          sub_le_self 1 (div_nonneg (mem_Ici.mp hη) hηstar.le)⟩
      have harg : ηstar * (1 - (1 - η / ηstar)) = η := by field_simp [hηstar.ne']; ring
      have hyz : ηstar ^ (-(2 / m)) * U (ηstar * (1 - (1 - η / ηstar))) =
          pmeVolterraProfile α P.a P.b m P.A P.B (1 - η / ηstar) :=
        hy'_eq hz
      rw [harg] at hyz
      rw [selfSimilarProfileU_of_le hle, ← hyz, ← mul_assoc, ← Real.rpow_add hηstar,
        add_neg_cancel, Real.rpow_zero, one_mul]
    · rw [hU_supp η hgt, selfSimilarProfileU_of_gt hgt]
  refine ⟨hU_eq, fun x hx t ↦ ?_⟩
  rcases le_or_gt t 0 with ht | ht
  · rw [selfSimilarAnsatz_of_nonpos ht, selfSimilarPmeSol_of_nonpos ht]
  · have hη : x * t ^ (-P.b) ∈ Ici (0 : ℝ) :=
      mul_nonneg hx (Real.rpow_pos_of_pos ht _).le
    rw [selfSimilarAnsatz_of_pos ht, selfSimilarPmeSol_of_pos ht, hU_eq hη]

/-- PDE-level uniqueness for the Dirichlet problem: any compactly supported zero-interface-flux
self-similar profile $U$ with wetting front $\eta^* > 0$ solving `IsFractionalPmeSolAt` off
$x = \eta^* t^{\alpha/2}$ and `DirichletBC` satisfies
`ηstar = dirichletWettingFront α m` and `selfSimilarAnsatz ... U x t = dirichletPmeSol α m x t`
for all $x \ge 0$ and $t \in \mathbb{R}$. -/
theorem theorem1_dirichlet_unique {α m ηstar : ℝ} {U : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hm : 0 < m) (hηstar : 0 < ηstar)
    (hU_cont : ContinuousOn U (Ici 0))
    (hU_pos : ∀ η ∈ Ioo 0 ηstar, 0 < U η)
    (hU_supp : ∀ η > ηstar, U η = 0)
    (hU_flux : Tendsto (fun η ↦ U η ^ m * deriv U η) (𝓝[<] ηstar) (𝓝 0))
    (hpde : ∀ x t, 0 < x → 0 < t → x ≠ ηstar * t ^ (dirichletExponents α m).b →
      IsFractionalPmeSolAt α m
        (selfSimilarAnsatz (dirichletExponents α m).a (dirichletExponents α m).b U) x t)
    (hbc : DirichletBC
      (selfSimilarAnsatz (dirichletExponents α m).a (dirichletExponents α m).b U)) :
    ηstar = dirichletWettingFront α m ∧
    EqOn U (selfSimilarProfileU (dirichletWettingFront α m) m
      (pmeVolterraProfile α (dirichletExponents α m).a (dirichletExponents α m).b m
        (dirichletExponents α m).A (dirichletExponents α m).B)) (Ici 0) ∧
    ∀ x ≥ 0, ∀ t : ℝ,
      selfSimilarAnsatz (dirichletExponents α m).a (dirichletExponents α m).b U x t =
        dirichletPmeSol α m x t := by
  let P := dirichletExponents α m
  let y := pmeVolterraProfile α P.a P.b m P.A P.B
  have hP := isSelfSimilarConsistent_dirichletExponents α m
  obtain ⟨hA, hB0, hB1⟩ := dirichletExponents_bounds (m := m) hα0 hα1
  have ha : 0 ≤ P.a := dirichletExponents_a α m ▸ le_rfl
  have hb0 : 0 < P.b := hP.2.2 ▸ hB0
  have hb1 : P.b ≤ 1 := hP.2.2 ▸ hB1.le
  obtain ⟨hU_eq, hu_eq⟩ := theorem1_unique_selfSimilar_profile hα0.le hα1 hm hP hA hB0 hB1.le ha
    hηstar hU_cont hU_pos hU_supp hU_flux hpde
  have hbc0 : DirichletBC (selfSimilarAnsatz 0 P.b U) := by
    simpa only [P, dirichletExponents_a] using hbc
  have hU0 : U 0 = 1 := (dirichletBC_selfSimilarAnsatz (b := P.b) (U := U)).mp hbc0
  have hUy0 : selfSimilarProfileU ηstar m y 0 = 1 := by
    rw [← hU_eq (mem_Ici.mpr le_rfl)]
    exact hU0
  have hy1 : 0 < y 1 := pmeVolterraProfile_pos hα0.le hα1 ha hb0 hb1 hm hA hB0 1
    ⟨zero_lt_one, le_rfl⟩
  have hfront : ηstar = dirichletWettingFront α m := by
    rw [selfSimilarProfileU_of_le hηstar.le, zero_div, sub_zero] at hUy0
    exact (dirichlet_wettingFront_bc hm hηstar hy1).mp hUy0
  refine ⟨hfront, hfront ▸ hU_eq, fun x hx t ↦ ?_⟩
  rw [hu_eq x hx t, hfront, dirichletPmeSol_def]

/-- PDE-level uniqueness for the Neumann problem: any compactly supported zero-interface-flux
self-similar profile $U$ with wetting front $\eta^* > 0$ solving `IsFractionalPmeSolAt` off
$x = \eta^* t^b$ and `NeumannBC m` satisfies `ηstar = neumannWettingFront α m`
and `selfSimilarAnsatz ... U x t = neumannPmeSol α m x t` for all $x \ge 0$, $t \in \mathbb{R}$. -/
theorem theorem1_neumann_unique {α m ηstar : ℝ} {U : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hm : 0 < m) (hηstar : 0 < ηstar)
    (hU_cont : ContinuousOn U (Ici 0))
    (hU_pos : ∀ η ∈ Ioo 0 ηstar, 0 < U η)
    (hU_supp : ∀ η > ηstar, U η = 0)
    (hU_flux : Tendsto (fun η ↦ U η ^ m * deriv U η) (𝓝[<] ηstar) (𝓝 0))
    (hpde : ∀ x t, 0 < x → 0 < t → x ≠ ηstar * t ^ (neumannExponents α m).b →
      IsFractionalPmeSolAt α m
        (selfSimilarAnsatz (neumannExponents α m).a (neumannExponents α m).b U) x t)
    (hbc : NeumannBC m
      (selfSimilarAnsatz (neumannExponents α m).a (neumannExponents α m).b U)) :
    ηstar = neumannWettingFront α m ∧
    EqOn U (selfSimilarProfileU (neumannWettingFront α m) m
      (pmeVolterraProfile α (neumannExponents α m).a (neumannExponents α m).b m
        (neumannExponents α m).A (neumannExponents α m).B)) (Ici 0) ∧
    ∀ x ≥ 0, ∀ t : ℝ,
      selfSimilarAnsatz (neumannExponents α m).a (neumannExponents α m).b U x t =
        neumannPmeSol α m x t := by
  let P := neumannExponents α m
  let y := pmeVolterraProfile α P.a P.b m P.A P.B
  have hm2 : m + 2 ≠ 0 := by linarith
  have hP := isSelfSimilarConsistent_neumannExponents (α := α) hm2
  obtain ⟨hA, hB0, hB1, ha⟩ := neumannExponents_bounds_pos hα0 hα1 hm
  have hb0 : 0 < P.b := hP.2.2 ▸ hB0
  have hb1 : P.b ≤ 1 := hP.2.2 ▸ hB1.le
  obtain ⟨hU_eq, hu_eq⟩ := theorem1_unique_selfSimilar_profile hα0.le hα1 hm hP hA hB0 hB1.le ha
    hηstar hU_cont hU_pos hU_supp hU_flux hpde
  have hy := isPowerVolterraSolOn_pmeVolterraProfile hα0.le hα1 ha hb0 hb1 hm hA hB0
  have hy1 : 0 < y 1 := pmeVolterraProfile_pos hα0.le hα1 ha hb0 hb1 hm hA hB0 1
    ⟨zero_lt_one, le_rfl⟩
  have hy'1_pos := derivWithin_pmeVolterraProfile_one_pos hα0.le hα1 ha hb0 hb1 hm hA hB0
  have hy_deriv := hasDerivWithinAt_pmeVolterraProfile_one hα0.le hα1 ha hb0 hb1 hm hA hB0
  have hUy_deriv := hasDerivWithinAt_selfSimilarProfileU_zero (m := m) hηstar hy_deriv
  let y'1 : ℝ := ((P.A + P.B) * ∫ s in (0 : ℝ)..1, gAlphaOp α P.a P.b y s) / y 1 ^ m
  have hU_deriv : HasDerivWithinAt U (ηstar ^ (2 / m) * (y'1 * (-ηstar⁻¹))) (Ici 0) 0 :=
    hUy_deriv.congr (fun η hη ↦ hU_eq hη) (hU_eq (mem_Ici.mpr le_rfl))
  have hU0_nn : 0 ≤ U 0 := by
    rw [hU_eq (mem_Ici.mpr le_rfl)]
    exact selfSimilarProfileU_nonneg hηstar (fun w hw ↦ hy.nonneg hw) le_rfl
  have hflux_val : U 0 ^ m * (ηstar ^ (2 / m) * (y'1 * (-ηstar⁻¹))) = -1 :=
    (neumannBC_selfSimilarAnsatz hm2 hU0_nn hU_deriv).mp hbc
  have hflux_Uy : selfSimilarProfileU ηstar m y 0 ^ m *
      derivWithin (selfSimilarProfileU ηstar m y) (Ici 0) 0 = -1 := by
    rw [hUy_deriv.derivWithin (uniqueDiffWithinAt_Ici 0), ← hU_eq (mem_Ici.mpr le_rfl)]
    exact hflux_val
  have hfront : ηstar = neumannWettingFront α m :=
    (neumann_wettingFront_bc hm hηstar hy1 hy'1_pos rfl hy_deriv
      (fun η hη ↦ selfSimilarProfileU_of_le hη.2)).mp hflux_Uy
  refine ⟨hfront, hfront ▸ hU_eq, fun x hx t ↦ ?_⟩
  rw [hu_eq x hx t, hfront, neumannPmeSol_def]

/-- PDE-level uniqueness for the Robin problem: any compactly supported zero-interface-flux
self-similar profile $U$ with wetting front $\eta^* > 0$ solving `IsFractionalPmeSolAt` off
$x = \eta^* t^b$ and `RobinBC m` satisfies `ηstar = robinWettingFront α m`
and `selfSimilarAnsatz ... U x t = robinPmeSol α m x t` for all $x \ge 0$, $t \in \mathbb{R}$. -/
theorem theorem1_robin_unique {α m ηstar : ℝ} {U : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hm : 0 < m) (hηstar : 0 < ηstar)
    (hU_cont : ContinuousOn U (Ici 0))
    (hU_pos : ∀ η ∈ Ioo 0 ηstar, 0 < U η)
    (hU_supp : ∀ η > ηstar, U η = 0)
    (hU_flux : Tendsto (fun η ↦ U η ^ m * deriv U η) (𝓝[<] ηstar) (𝓝 0))
    (hpde : ∀ x t, 0 < x → 0 < t → x ≠ ηstar * t ^ (robinExponents α m).b →
      IsFractionalPmeSolAt α m
        (selfSimilarAnsatz (robinExponents α m).a (robinExponents α m).b U) x t)
    (hbc : RobinBC m
      (selfSimilarAnsatz (robinExponents α m).a (robinExponents α m).b U)) :
    ηstar = robinWettingFront α m ∧
    EqOn U (selfSimilarProfileU (robinWettingFront α m) m
      (pmeVolterraProfile α (robinExponents α m).a (robinExponents α m).b m
        (robinExponents α m).A (robinExponents α m).B)) (Ici 0) ∧
    ∀ x ≥ 0, ∀ t : ℝ,
      selfSimilarAnsatz (robinExponents α m).a (robinExponents α m).b U x t =
        robinPmeSol α m x t := by
  let P := robinExponents α m
  let y := pmeVolterraProfile α P.a P.b m P.A P.B
  have hP := isSelfSimilarConsistent_robinExponents (α := α) hm.ne'
  obtain ⟨hA, hB0, hB1, ha⟩ := robinExponents_bounds_pos hα0 hα1 hm
  have hb0 : 0 < P.b := hP.2.2 ▸ hB0
  have hb1 : P.b ≤ 1 := hP.2.2 ▸ hB1.le
  obtain ⟨hU_eq, hu_eq⟩ := theorem1_unique_selfSimilar_profile hα0.le hα1 hm hP hA hB0 hB1.le ha
    hηstar hU_cont hU_pos hU_supp hU_flux hpde
  have hy := isPowerVolterraSolOn_pmeVolterraProfile hα0.le hα1 ha hb0 hb1 hm hA hB0
  have hy1 : 0 < y 1 := pmeVolterraProfile_pos hα0.le hα1 ha hb0 hb1 hm hA hB0 1
    ⟨zero_lt_one, le_rfl⟩
  have hy'1_pos := derivWithin_pmeVolterraProfile_one_pos hα0.le hα1 ha hb0 hb1 hm hA hB0
  have hy_deriv := hasDerivWithinAt_pmeVolterraProfile_one hα0.le hα1 ha hb0 hb1 hm hA hB0
  have hUy_deriv := hasDerivWithinAt_selfSimilarProfileU_zero (m := m) hηstar hy_deriv
  let y'1 : ℝ := ((P.A + P.B) * ∫ s in (0 : ℝ)..1, gAlphaOp α P.a P.b y s) / y 1 ^ m
  have hU_deriv : HasDerivWithinAt U (ηstar ^ (2 / m) * (y'1 * (-ηstar⁻¹))) (Ici 0) 0 :=
    hUy_deriv.congr (fun η hη ↦ hU_eq hη) (hU_eq (mem_Ici.mpr le_rfl))
  have hU0_nn : 0 ≤ U 0 := by
    rw [hU_eq (mem_Ici.mpr le_rfl)]
    exact selfSimilarProfileU_nonneg hηstar (fun w hw ↦ hy.nonneg hw) le_rfl
  have hflux_val : U 0 ^ m * (ηstar ^ (2 / m) * (y'1 * (-ηstar⁻¹))) = -U 0 :=
    (robinBC_selfSimilarAnsatz hm.ne' hU0_nn hU_deriv).mp hbc
  have hflux_Uy : selfSimilarProfileU ηstar m y 0 ^ m *
      derivWithin (selfSimilarProfileU ηstar m y) (Ici 0) 0 =
        -selfSimilarProfileU ηstar m y 0 := by
    rw [hUy_deriv.derivWithin (uniqueDiffWithinAt_Ici 0), ← hU_eq (mem_Ici.mpr le_rfl)]
    exact hflux_val
  have hfront : ηstar = robinWettingFront α m :=
    (robin_wettingFront_bc hm hηstar hy1 hy'1_pos rfl hy_deriv
      (fun η hη ↦ selfSimilarProfileU_of_le hη.2)).mp hflux_Uy
  refine ⟨hfront, hfront ▸ hU_eq, fun x hx t ↦ ?_⟩
  rw [hu_eq x hx t, hfront, robinPmeSol_def]

private lemma selfSimilarPmeSol_unique_witness_core {α m ηstar : ℝ} {P : SelfSimilarExponents}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hm : 0 < m) (hP : IsSelfSimilarConsistent α m P)
    (hA : 0 ≤ P.A) (hB0 : 0 < P.B) (hB1 : P.B ≤ 1) (ha : 0 ≤ P.a) (hηstar : 0 < ηstar) :
    let y := pmeVolterraProfile α P.a P.b m P.A P.B
    let U := selfSimilarProfileU ηstar m y
    0 < ηstar ∧ ContinuousOn U (Ici 0) ∧ (∀ η ∈ Ioo 0 ηstar, 0 < U η) ∧ (∀ η > ηstar, U η = 0) ∧
      Tendsto (fun η ↦ U η ^ m * deriv U η) (𝓝[<] ηstar) (𝓝 0) := by
  let y := pmeVolterraProfile α P.a P.b m P.A P.B
  let U := selfSimilarProfileU ηstar m y
  have hb0 : 0 < P.b := hP.2.2 ▸ hB0
  have hb1 : P.b ≤ 1 := hP.2.2 ▸ hB1
  have hy := isPowerVolterraSolOn_pmeVolterraProfile hα0 hα1 ha hb0 hb1 hm hA hB0
  refine ⟨hηstar,
    selfSimilarProfileU_continuousOn hηstar hy.continuousOn (pmeVolterraProfile_zero _ _ _ _ _ _),
    fun η hη ↦ ?_, fun η hη ↦ selfSimilarProfileU_of_gt hη,
    tendsto_flux_selfSimilarProfileU_wettingFront hα0 hα1 ha hb0 hb1 hm hA hB0 hηstar⟩
  rw [selfSimilarProfileU_of_le hη.2.le]
  have hz : 1 - η / ηstar ∈ Ioc (0 : ℝ) 1 :=
    ⟨sub_pos.mpr ((div_lt_one hηstar).mpr hη.2), (sub_lt_self 1 (div_pos hη.1 hηstar)).le⟩
  exact mul_pos (Real.rpow_pos_of_pos hηstar _)
    (pmeVolterraProfile_pos hα0 hα1 ha hb0 hb1 hm hA hB0 _ hz)

/-- Joint non-vacuity witness confirming that for every $0 < \alpha < 1$ and $m > 0$, the
constructed Dirichlet self-similar profile and wetting front jointly satisfy every hypothesis of
`theorem1_dirichlet_unique`. -/
theorem dirichletPmeSol_unique_witness {α m : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hm : 0 < m) :
    let P := dirichletExponents α m
    let ηstar := dirichletWettingFront α m
    let U := selfSimilarProfileU ηstar m (pmeVolterraProfile α P.a P.b m P.A P.B)
    0 < ηstar ∧ ContinuousOn U (Ici 0) ∧ (∀ η ∈ Ioo 0 ηstar, 0 < U η) ∧ (∀ η > ηstar, U η = 0) ∧
      Tendsto (fun η ↦ U η ^ m * deriv U η) (𝓝[<] ηstar) (𝓝 0) ∧
      (∀ x t, 0 < x → 0 < t → x ≠ ηstar * t ^ P.b →
        IsFractionalPmeSolAt α m (selfSimilarAnsatz P.a P.b U) x t) ∧
      DirichletBC (selfSimilarAnsatz P.a P.b U) := by
  let P := dirichletExponents α m
  let ηstar := dirichletWettingFront α m
  let U := selfSimilarProfileU ηstar m (pmeVolterraProfile α P.a P.b m P.A P.B)
  have hP := isSelfSimilarConsistent_dirichletExponents α m
  obtain ⟨hA, hB0, hB1⟩ := dirichletExponents_bounds (m := m) hα0 hα1
  have ha : 0 ≤ P.a := dirichletExponents_a α m ▸ le_rfl
  obtain ⟨hηstar, hcont, hpos, hsupp, hflux⟩ := selfSimilarPmeSol_unique_witness_core
    hα0.le hα1 hm hP hA hB0 hB1.le ha (dirichletWettingFront_pos hα0 hα1 hm)
  obtain ⟨hbc, _, hpde, _, _⟩ := dirichletPmeSol_theorem1 hα0 hα1 hm
  have hu_eq : selfSimilarAnsatz P.a P.b U = dirichletPmeSol α m := by
    ext x t; rw [dirichletPmeSol_def, selfSimilarPmeSol_def]
  exact ⟨hηstar, hcont, hpos, hsupp, hflux,
    fun x t hx ht hne ↦ hu_eq ▸ hpde x t hx ht hne, hu_eq ▸ hbc⟩

/-- Joint non-vacuity witness confirming that for every $0 < \alpha < 1$ and $m > 0$, the
constructed Neumann self-similar profile and wetting front jointly satisfy every hypothesis of
`theorem1_neumann_unique`. -/
theorem neumannPmeSol_unique_witness {α m : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hm : 0 < m) :
    let P := neumannExponents α m
    let ηstar := neumannWettingFront α m
    let U := selfSimilarProfileU ηstar m (pmeVolterraProfile α P.a P.b m P.A P.B)
    0 < ηstar ∧ ContinuousOn U (Ici 0) ∧
      (∀ η ∈ Ioo 0 ηstar, 0 < U η) ∧ (∀ η > ηstar, U η = 0) ∧
      Tendsto (fun η ↦ U η ^ m * deriv U η) (𝓝[<] ηstar) (𝓝 0) ∧
      (∀ x t, 0 < x → 0 < t → x ≠ ηstar * t ^ P.b →
        IsFractionalPmeSolAt α m (selfSimilarAnsatz P.a P.b U) x t) ∧
      NeumannBC m (selfSimilarAnsatz P.a P.b U) := by
  let P := neumannExponents α m
  let ηstar := neumannWettingFront α m
  let U := selfSimilarProfileU ηstar m (pmeVolterraProfile α P.a P.b m P.A P.B)
  have hP := isSelfSimilarConsistent_neumannExponents (α := α) (by linarith : m + 2 ≠ 0)
  obtain ⟨hA, hB0, hB1, ha⟩ := neumannExponents_bounds_pos hα0 hα1 hm
  obtain ⟨hηstar, hcont, hpos, hsupp, hflux⟩ := selfSimilarPmeSol_unique_witness_core
    hα0.le hα1 hm hP hA hB0 hB1.le ha (neumannWettingFront_pos hα0 hα1 hm)
  obtain ⟨hbc, _, hpde, _⟩ := neumannPmeSol_theorem1 hα0 hα1 hm
  have hu_eq : selfSimilarAnsatz P.a P.b U = neumannPmeSol α m := by
    ext x t; rw [neumannPmeSol_def, selfSimilarPmeSol_def]
  exact ⟨hηstar, hcont, hpos, hsupp, hflux,
    fun x t hx ht hne ↦ hu_eq ▸ hpde x t hx ht hne, hu_eq ▸ hbc⟩

/-- Joint non-vacuity witness confirming that for every $0 < \alpha < 1$ and $m > 0$, the
constructed Robin self-similar profile and wetting front jointly satisfy every hypothesis of
`theorem1_robin_unique`. -/
theorem robinPmeSol_unique_witness {α m : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hm : 0 < m) :
    let P := robinExponents α m
    let ηstar := robinWettingFront α m
    let U := selfSimilarProfileU ηstar m (pmeVolterraProfile α P.a P.b m P.A P.B)
    0 < ηstar ∧ ContinuousOn U (Ici 0) ∧ (∀ η ∈ Ioo 0 ηstar, 0 < U η) ∧
      (∀ η > ηstar, U η = 0) ∧
      Tendsto (fun η ↦ U η ^ m * deriv U η) (𝓝[<] ηstar) (𝓝 0) ∧
      (∀ x t, 0 < x → 0 < t →
        x ≠ ηstar * t ^ P.b → IsFractionalPmeSolAt α m (selfSimilarAnsatz P.a P.b U) x t) ∧
      RobinBC m (selfSimilarAnsatz P.a P.b U) := by
  let P := robinExponents α m
  let ηstar := robinWettingFront α m
  let U := selfSimilarProfileU ηstar m (pmeVolterraProfile α P.a P.b m P.A P.B)
  have hP := isSelfSimilarConsistent_robinExponents (α := α) hm.ne'
  obtain ⟨hA, hB0, hB1, ha⟩ := robinExponents_bounds_pos hα0 hα1 hm
  obtain ⟨hηstar, hcont, hpos, hsupp, hflux⟩ := selfSimilarPmeSol_unique_witness_core
    hα0.le hα1 hm hP hA hB0 hB1.le ha (robinWettingFront_pos hα0 hα1 hm)
  obtain ⟨hbc, _, hpde, _⟩ := robinPmeSol_theorem1 hα0 hα1 hm
  have hu_eq : selfSimilarAnsatz P.a P.b U = robinPmeSol α m := by
    ext x t; rw [robinPmeSol_def, selfSimilarPmeSol_def]
  exact ⟨hηstar, hcont, hpos, hsupp, hflux,
    fun x t hx ht hne ↦ hu_eq ▸ hpde x t hx ht hne, hu_eq ▸ hbc⟩

end Papers.arxiv_2106_05138
