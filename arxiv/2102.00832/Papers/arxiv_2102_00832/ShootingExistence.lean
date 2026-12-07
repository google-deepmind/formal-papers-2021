module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hermann Karcher, Ekkehard-H. Tjaden,
   "ccc-Autoevolutes", arXiv:2102.00832 (v2), https://arxiv.org/abs/2102.00832. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2102_00832.DihedralClosure
public import Papers.arxiv_2102_00832.Existence

import PaperLib.Topology.FixedPoint.AcuteAngleZero
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Unconditional Existence of Non-Planar Closed ccc-Autoevolutes

This module completes the unconditional existence proof under standard Lean axioms for
non-planar closed `ccc`-autoevolutes from Hermann Karcher and Ekkehard-H. Tjaden,
*ccc-Autoevolutes*, `arXiv:2102.00832v2`:

1. **Parametric continuity of the shooting map**: `continuous_parametric_modifiedFrenetFrame` and
   `continuous_parametric_modifiedFrenetCurve` establish joint continuity of the modified Frenet
   frame and integrated space curve with respect to $(\kappa, v)$, yielding continuity of the
   coplanarity and quarter-angle shooting functions `shootH` and `shootK`.
2. **Uniform perturbation stability from the limiting helix**: `abs_shoot_sub_helixShoot_le` bounds
   `|shootK ε θ ψ - helixShootK θ ψ|` and `|shootH ε θ ψ - helixShootH θ ψ|` uniformly on compact
   boxes $[\theta_1, \theta_2] \times [\psi_1, \psi_2]$ via the Lyapunov frame bound and
   two-interval curve estimate from `Papers.«arxiv-2102.00832».Existence`.
3. **Universal existence for all $K_0 \in (0, 1)$ and odd-$n$ / even-$k$ closure**:
   `exists_coplanar_and_quarter_angle_eq` constructs an enclosing rectangle around the limiting
   helix solution for arbitrary target cosine $K_0 \in (0, 1)$ and solves the perturbed shooting
   equations via the two-dimensional Poincaré–Miranda theorem
   (`exists_zero_poincare_miranda_unitCube`). Combining this with
   `isCccAutoevolute_modifiedFrenetCurve_of_quarterSymmetry` gives
   `exists_isCccAutoevolute_odd_even` for every odd $n \ge 3$ and even $0 < k < n$ (in particular
   trefoils $(3, 2)$, $(5, 2)$, $(5, 4)$, etc.).

## Main declarations

- `Papers.«arxiv-2102.00832».continuous_parametric_modifiedFrenetFrame`,
  `Papers.«arxiv-2102.00832».continuous_parametric_modifiedFrenetCurve`: parametric continuity of
  modified Frenet frames and curves.
- `Papers.«arxiv-2102.00832».shootH`, `Papers.«arxiv-2102.00832».shootK`,
  `Papers.«arxiv-2102.00832».abs_shoot_sub_helixShoot_le`: shooting functions and uniform
  perturbation stability around the limiting helix.
- `Papers.«arxiv-2102.00832».exists_coplanar_and_quarter_angle_eq`,
  `Papers.«arxiv-2102.00832».exists_isCccAutoevolute_odd_even`: unconditional existence of
  non-planar closed `ccc`-autoevolutes for every odd $n \ge 3$ and even $0 < k < n$.

## Source correspondence

- `autoevolute3.tex`, lines 67–68, 182–188, 222–223: `shootH`, `shootK`,
  `abs_shoot_sub_helixShoot_le`, `exists_coplanar_and_quarter_angle_eq`,
  `exists_isCccAutoevolute_odd_even`.

## Formalization notes

None.
-/

@[expose] public section

open Filter InnerProductGeometry Metric Set Topology
open scoped ContDiff EuclideanSpace RealInnerProductSpace

namespace Papers.arxiv_2102_00832

/-! ### Section 4: Continuity of Modified Frenet Solutions and the Shooting Map -/

section ShootingContinuity

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma continuous_frenetLinearGen :
    Continuous fun p : ℝ × ℝ ↦ frenetLinearGen p.1 p.2 := by
  have heq : (fun p : ℝ × ℝ ↦ frenetLinearGen p.1 p.2) =
      fun p ↦ p.1 • frenetLinearGen 1 0 + p.2 • frenetLinearGen 0 1 := by
    ext p X i k; fin_cases i <;> simp [frenetLinearGen_apply, Fin.sum_univ_three]
  rw [heq]
  exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)

/-- Joint continuity of `modifiedFrenetFrame` in the parameter `p : P` (through curvature
`κ : P → ℝ` and velocity `v : P → ℝ → ℝ`) and parameter `t : ℝ`. -/
theorem continuous_parametric_modifiedFrenetFrame {P : Type*} [TopologicalSpace P]
    {κ : P → ℝ} (hκ : Continuous κ) {v : P → ℝ → ℝ}
    (hv : Continuous (Function.uncurry v)) (hne : ∀ p t, v p t ≠ 0) (t₀ : ℝ)
    (X₀ : Fin 3 → ℝ³) :
    Continuous fun q : P × ℝ ↦ modifiedFrenetFrame (κ q.1) (v q.1) t₀ X₀ q.2 := by
  have hgen : Continuous (Function.uncurry fun p s ↦ modifiedFrenetGen (κ p) (v p) (t₀ + s)) := by
    have hmap : (Function.uncurry fun p s ↦ modifiedFrenetGen (κ p) (v p) (t₀ + s)) =
        fun q : P × ℝ ↦ frenetLinearGen (κ q.1 * v q.1 (t₀ + q.2))
          (κ q.1 / v q.1 (t₀ + q.2)) := by
      ext ⟨p, s⟩ X i k; rfl
    rw [hmap]
    have hv_sh : Continuous fun q : P × ℝ ↦ v q.1 (t₀ + q.2) :=
      hv.comp (continuous_fst.prodMk (continuous_const.add continuous_snd))
    exact continuous_frenetLinearGen.comp
      (((hκ.comp continuous_fst).mul hv_sh).prodMk
        ((hκ.comp continuous_fst).div hv_sh fun q ↦ hne q.1 (t₀ + q.2)))
  have hdys := TauCeti.continuous_parametric_dysonSeriesLeft hgen
  have hsub : Continuous fun q : P × ℝ ↦ (q.1, q.2 - t₀) :=
    continuous_fst.prodMk (continuous_snd.sub continuous_const)
  have hcomp : Continuous fun q : P × ℝ ↦
      TauCeti.dysonSeriesLeft (fun s ↦ modifiedFrenetGen (κ q.1) (v q.1) (t₀ + s)) (q.2 - t₀) :=
    hdys.comp hsub
  have happly : Continuous fun q : P × ℝ ↦
      (TauCeti.dysonSeriesLeft (fun s ↦ modifiedFrenetGen (κ q.1) (v q.1) (t₀ + s))
        (q.2 - t₀)) X₀ :=
    hcomp.clm_apply continuous_const
  simpa [modifiedFrenetFrame_def] using happly

/-- Joint continuity of `modifiedFrenetFrame` evaluated at a fixed parameter `t₁` with respect to
the parameter `p : P`. -/
theorem continuous_parametric_modifiedFrenetFrame_at {P : Type*} [TopologicalSpace P]
    {κ : P → ℝ} (hκ : Continuous κ) {v : P → ℝ → ℝ}
    (hv : Continuous (Function.uncurry v)) (hne : ∀ p t, v p t ≠ 0) (t₀ t₁ : ℝ)
    (X₀ : Fin 3 → ℝ³) :
    Continuous fun p : P ↦ modifiedFrenetFrame (κ p) (v p) t₀ X₀ t₁ := by
  have h1 := continuous_parametric_modifiedFrenetFrame hκ hv hne t₀ X₀
  have h2 : Continuous fun p : P ↦ (p, t₁) := continuous_id.prodMk continuous_const
  simpa only [Function.comp_def] using h1.comp h2

/-- Joint continuity of `modifiedFrenetCurve` at a fixed endpoint `t₁` with respect to a
parameter `p : P` on any locally compact first-countable topological space `P`. -/
theorem continuous_parametric_modifiedFrenetCurve {P : Type*} [TopologicalSpace P]
    [LocallyCompactSpace P] [FirstCountableTopology P] {κ : P → ℝ} (hκ : Continuous κ)
    {v : P → ℝ → ℝ} (hv : Continuous (Function.uncurry v)) (hne : ∀ p t, v p t ≠ 0)
    (t₀ t₁ : ℝ) (c₀ : ℝ³) (X₀ : Fin 3 → ℝ³) :
    Continuous fun p : P ↦ modifiedFrenetCurve (κ p) (v p) t₀ c₀ X₀ t₁ := by
  rw [continuous_iff_continuousAt]
  intro p₀
  obtain ⟨U, hU_comp, hU_nhds⟩ := exists_compact_mem_nhds p₀
  have hU_ne : U.Nonempty := ⟨p₀, mem_of_mem_nhds hU_nhds⟩
  let f : P × ℝ → ℝ³ := fun q ↦ v q.1 q.2 • modifiedFrenetFrame (κ q.1) (v q.1) t₀ X₀ q.2 0
  have hF_cont : Continuous f := by
    have hfr := continuous_parametric_modifiedFrenetFrame hκ hv hne t₀ X₀
    have hfr0 : Continuous fun q : P × ℝ ↦ modifiedFrenetFrame (κ q.1) (v q.1) t₀ X₀ q.2 0 :=
      (continuous_apply 0).comp hfr
    exact hv.smul hfr0
  have hK_comp : IsCompact (U ×ˢ uIcc t₀ t₁) := hU_comp.prod isCompact_uIcc
  have hK_ne : (U ×ˢ uIcc t₀ t₁).Nonempty := hU_ne.prod nonempty_uIcc
  obtain ⟨qmax, _, hqmax⟩ := hK_comp.exists_isMaxOn hK_ne hF_cont.norm.continuousOn
  let B : ℝ := ‖f qmax‖
  have hint_cont : ContinuousAt (fun p ↦ ∫ s in t₀..t₁, f (p, s)) p₀ := by
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ B) ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards with p
      have hp : Continuous fun s : ℝ ↦ (p, s) := (continuous_const (y := p)).prodMk continuous_id
      exact (hF_cont.comp hp).aestronglyMeasurable
    · filter_upwards [hU_nhds] with p hp
      refine Filter.Eventually.of_forall fun s hs ↦ ?_
      exact hqmax (Set.mk_mem_prod hp (Set.uIoc_subset_uIcc hs))
    · refine Filter.Eventually.of_forall fun s _ ↦ ?_
      have hs : Continuous fun p : P ↦ (p, s) := continuous_id.prodMk (continuous_const (y := s))
      exact (hF_cont.comp hs).continuousAt
  have heq : (fun p ↦ modifiedFrenetCurve (κ p) (v p) t₀ c₀ X₀ t₁) =
      fun p ↦ c₀ + ∫ s in t₀..t₁, f (p, s) := by
    ext p; rw [modifiedFrenetCurve_def]
  rw [heq]
  exact continuousAt_const.add hint_cont

/-- Shooting function $H_{\varepsilon}(\theta, \psi)$ (coplanarity triple product) for the
smoothed exponential velocity `smoothedExpVelocity ε (helixLam ψ)`. -/
noncomputable def shootH (ε θ ψ : ℝ) : ℝ :=
  let κ := helixKappa θ ψ
  let v := smoothedExpVelocity ε (helixLam ψ)
  let c := modifiedFrenetCurve κ v (Real.pi / 2) 0 stdFrame3
  let X := modifiedFrenetFrame κ v (Real.pi / 2) stdFrame3
  tripleProduct3 (c Real.pi + (2 * κ)⁻¹ • X Real.pi 1)
    (stdFrame3 1) ((√2)⁻¹ • (X Real.pi 0 - X Real.pi 2))

/-- Shooting function $K_{\varepsilon}(\theta, \psi)$ (inner product $\langle N_0, e_\pi \rangle$)
for the smoothed exponential velocity `smoothedExpVelocity ε (helixLam ψ)`. -/
noncomputable def shootK (ε θ ψ : ℝ) : ℝ :=
  let κ := helixKappa θ ψ
  let v := smoothedExpVelocity ε (helixLam ψ)
  let X := modifiedFrenetFrame κ v (Real.pi / 2) stdFrame3
  ⟪stdFrame3 1, (√2)⁻¹ • (X Real.pi 0 - X Real.pi 2)⟫

theorem shootH_eq_zero_imp_coplanar {ε θ ψ : ℝ} (hε : 0 < ε) (hθ : 0 < θ)
    (hψ0 : 0 < ψ) (hψ1 : ψ < Real.pi / 4) (hH : shootH ε θ ψ = 0) :
    let κ := helixKappa θ ψ
    let v := smoothedExpVelocity ε (helixLam ψ)
    let c := modifiedFrenetCurve κ v (Real.pi / 2) 0 stdFrame3
    let X := modifiedFrenetFrame κ v (Real.pi / 2) stdFrame3
    tripleProduct3 (midpointCurve c Real.pi - midpointCurve c (Real.pi / 2))
      (X (Real.pi / 2) 1) ((√2)⁻¹ • (X Real.pi 0 - X Real.pi 2)) = 0 := by
  intro κ v c X
  have hκ : 0 < κ := helixKappa_pos hθ hψ0 hψ1
  have hlam : 0 < helixLam ψ := lt_trans zero_lt_one (one_lt_helixLam hψ0 hψ1)
  have hv := isAutoevoluteVelocity_smoothedExpVelocity hε hlam
  have hκ_c : ∀ t, frenetCurvature c t = κ := fun t ↦
    frenetCurvature_modifiedFrenetCurve hκ hv.contDiff_one hv.pos (Real.pi / 2) 0
      isRightHandedFrame3_stdFrame3 t
  have hm_pi : midpointCurve c Real.pi = c Real.pi + (2 * κ)⁻¹ • X Real.pi 1 := by
    rw [midpointCurve_eq_add_smul_principalNormal (hκ_c Real.pi),
      principalNormal_modifiedFrenetCurve hκ hv.contDiff_one hv.pos (Real.pi / 2) 0
        isRightHandedFrame3_stdFrame3 Real.pi]
  have hm_half : midpointCurve c (Real.pi / 2) = (2 * κ)⁻¹ • stdFrame3 1 := by
    rw [midpointCurve_eq_add_smul_principalNormal (hκ_c (Real.pi / 2)),
      principalNormal_modifiedFrenetCurve hκ hv.contDiff_one hv.pos (Real.pi / 2) 0
        isRightHandedFrame3_stdFrame3 (Real.pi / 2)]
    dsimp [c, X]
    rw [modifiedFrenetCurve_self, modifiedFrenetFrame_self, zero_add]
  have hX0 : X (Real.pi / 2) 1 = stdFrame3 1 := by
    dsimp [X]; rw [modifiedFrenetFrame_self]
  rw [hm_pi, hm_half, hX0]
  have htp_sub :
      tripleProduct3 ((c Real.pi + (2 * κ)⁻¹ • X Real.pi 1) - (2 * κ)⁻¹ • stdFrame3 1)
        (stdFrame3 1) ((√2)⁻¹ • (X Real.pi 0 - X Real.pi 2)) = shootH ε θ ψ := by
    rw [tripleProduct3_def, inner_sub_left, real_inner_smul_left,
      inner_self_cross3, mul_zero, sub_zero, ← tripleProduct3_def]
    rfl
  rw [htp_sub, hH]

theorem shootK_eq_inner {ε θ ψ : ℝ} :
    let κ := helixKappa θ ψ
    let v := smoothedExpVelocity ε (helixLam ψ)
    let X := modifiedFrenetFrame κ v (Real.pi / 2) stdFrame3
    ⟪X (Real.pi / 2) 1, (√2)⁻¹ • (X Real.pi 0 - X Real.pi 2)⟫ = shootK ε θ ψ := by
  intro κ v X
  have hX0 : X (Real.pi / 2) 1 = stdFrame3 1 := by dsimp [X]; rw [modifiedFrenetFrame_self]
  rw [hX0]
  rfl

end ShootingContinuity

/-! ### Section 5: Uniform Perturbation Stability Between Smoothed and Helix Shooting -/

section ShootingPerturbation

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma norm_cross3_le (u v : ℝ³) : ‖cross3 u v‖ ≤ ‖u‖ * ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_cross3_sq]
  nlinarith [sq_nonneg ⟪u, v⟫]

theorem helixKappa_upper_le {θ ψ : ℝ} (_hθ0 : 0 < θ) (hθ1 : θ ≤ Real.pi)
    (hψ0 : 0 < ψ) (hψ1 : ψ < Real.pi / 4) :
    helixKappa θ ψ ≤ √2 := by
  have hsγ := sin_helixGamma_pos hψ0 hψ1
  have hcγ := cos_helixGamma_pos hψ0 hψ1
  have hsc : Real.sin (helixGamma ψ) * Real.cos (helixGamma ψ) ≤ 1 / 2 := by
    nlinarith [sq_nonneg (Real.sin (helixGamma ψ) - Real.cos (helixGamma ψ)),
      Real.sin_sq_add_cos_sq (helixGamma ψ)]
  have hsq : √(Real.sin (helixGamma ψ) * Real.cos (helixGamma ψ)) ≤ 1 / √2 := by
    rw [one_div, ← Real.sqrt_inv, Real.sqrt_le_sqrt_iff (by positivity)]
    simpa [one_div] using hsc
  have hω : helixOmega θ ≤ 2 := by
    rw [helixOmega_def, div_le_iff₀ Real.pi_pos]
    linarith
  calc
    helixKappa θ ψ = helixOmega θ * √(Real.sin (helixGamma ψ) * Real.cos (helixGamma ψ)) :=
      helixKappa_def θ ψ
    _ ≤ 2 * (1 / √2) := mul_le_mul hω hsq (Real.sqrt_nonneg _) (by positivity)
    _ = √2 := by
        have h2sq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
        field_simp; linarith

/-- Explicit uniform perturbation bound on both shooting components `|shootK - helixShootK|` and
`|shootH - helixShootH|` controlled purely by `κ_min ≤ helixKappa θ ψ`,
`helixLam ψ ≤ lam_max`, `σ ∈ (0, π / 4]`, and `ε > 0`. -/
theorem abs_shoot_sub_helixShoot_le {ε σ θ ψ κ_min lam_max : ℝ}
    (hε : 0 < ε) (hσ0 : 0 < σ) (hσ : σ ≤ Real.pi / 4)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ Real.pi) (hψ0 : 0 < ψ) (hψ1 : ψ < Real.pi / 4)
    (hκ_min_pos : 0 < κ_min) (hκ_min : κ_min ≤ helixKappa θ ψ)
    (hlam_max : helixLam ψ ≤ lam_max) :
    let δ : ℝ := lam_max ^ 2 * ε / Real.sin σ
    let C₁ : ℝ := 2 * (1 + 1) * δ
    let C₂ : ℝ := 2 * lam_max + 2
    let E_F : ℝ := √(2 * (C₁ * Real.pi + 2 * C₂ * σ))
    let M₁ : ℝ := δ + lam_max * E_F
    let M₂ : ℝ := lam_max + 2 * lam_max
    let E_c : ℝ := M₁ * (Real.pi / 2) + M₂ * σ
    |shootK ε θ ψ - helixShootK θ ψ| ≤ 2 * E_F ∧
      |shootH ε θ ψ - helixShootH θ ψ| ≤
        (E_c + (2 * κ_min)⁻¹ * E_F) + (lam_max * (Real.pi / 2) + (2 * κ_min)⁻¹) * (2 * E_F) := by
  intro δ C₁ C₂ E_F M₁ M₂ E_c
  set κ := helixKappa θ ψ
  set lam := helixLam ψ
  set v₁ := smoothedExpVelocity ε lam
  set v₂ : ℝ → ℝ := fun _ ↦ lam
  have hκ_pos : 0 < κ := helixKappa_pos hθ0 hψ0 hψ1
  have hκ_le : κ ≤ √2 := helixKappa_upper_le hθ0 hθ1 hψ0 hψ1
  have hlam_gt1 : 1 < lam := one_lt_helixLam hψ0 hψ1
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam_gt1
  have hlam_max_pos : 0 < lam_max := lt_of_lt_of_le hlam_pos hlam_max
  have hv₁_auth := isAutoevoluteVelocity_smoothedExpVelocity hε hlam_pos
  have hv₁_cont : Continuous v₁ := hv₁_auth.continuous
  have hv₁_pos : ∀ t, 0 < v₁ t := hv₁_auth.pos
  have hv₂_cont : Continuous v₂ := continuous_const
  have hv₂_pos : ∀ t, 0 < v₂ t := fun _ ↦ hlam_pos
  have hsinσ_pos : 0 < Real.sin σ :=
    Real.sin_pos_of_pos_of_lt_pi hσ0 (by linarith [Real.pi_pos])
  have hv₁_bounds : ∀ t ∈ Icc (Real.pi / 2) Real.pi, 1 ≤ v₁ t ∧ v₁ t ≤ lam := fun t ht ↦
    ⟨one_le_smoothedExpVelocity_of_mem hlam_gt1.le ht, smoothedExpVelocity_le_of_mem hlam_gt1.le ht⟩
  have hlog_le : Real.log lam ≤ lam := by
    linarith [Real.log_le_sub_one_of_pos hlam_pos]
  have hδ_bound : ∀ t ∈ Icc (Real.pi / 2) (Real.pi - σ), |v₁ t - lam| ≤ δ := by
    intro t ht
    have hsub := abs_smoothedExpVelocity_sub_le hε.le hlam_gt1.le hσ0 hσ ht
    calc
      |v₁ t - lam| ≤ lam * Real.log lam * (ε / Real.sin σ) := hsub
      _ ≤ lam * lam * (ε / Real.sin σ) := by gcongr
      _ ≤ lam_max * lam_max * (ε / Real.sin σ) := by gcongr
      _ = δ := by dsimp [δ]; ring
  have hκ_mul_le : √2 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hκ_le2 : κ ≤ 2 := hκ_le.trans hκ_mul_le
  have hC1_bound : ∀ t ∈ Icc (Real.pi / 2) (Real.pi - σ),
      |κ * v₁ t - κ * v₂ t| + |κ / v₁ t - κ / v₂ t| ≤ C₁ := by
    intro t ht
    have ht_full : t ∈ Icc (Real.pi / 2) Real.pi := ⟨ht.1, by linarith [ht.2, hσ0]⟩
    have hv1_ge1 : 1 ≤ v₁ t := (hv₁_bounds t ht_full).1
    have hv_sub := hδ_bound t ht
    have h1 : |κ * v₁ t - κ * v₂ t| ≤ 2 * δ := by
      rw [← mul_sub, abs_mul, abs_of_pos hκ_pos]
      exact mul_le_mul hκ_le2 hv_sub (abs_nonneg _) (by norm_num)
    have h2 : |κ / v₁ t - κ / v₂ t| ≤ 2 * δ := by
      have hdiv_eq : κ / v₁ t - κ / lam = κ * (lam - v₁ t) / (v₁ t * lam) := by
        have h1ne := (hv₁_pos t).ne'
        have h2ne := hlam_pos.ne'
        field_simp [h1ne, h2ne]
      rw [show v₂ t = lam from rfl, hdiv_eq, abs_div, abs_mul, abs_of_pos hκ_pos,
        abs_of_pos (mul_pos (hv₁_pos t) hlam_pos), abs_sub_comm]
      have hden : 1 ≤ v₁ t * lam := one_le_mul_of_one_le_of_one_le hv1_ge1 hlam_gt1.le
      calc
        κ * |v₁ t - lam| / (v₁ t * lam) ≤ (2 * δ) / 1 := by gcongr
        _ = 2 * δ := div_one _
    calc
      |κ * v₁ t - κ * v₂ t| + |κ / v₁ t - κ / v₂ t| ≤ 2 * δ + 2 * δ := add_le_add h1 h2
      _ = C₁ := by dsimp [C₁]; ring
  have hC2_bound : ∀ t ∈ Icc (Real.pi - σ) Real.pi,
      |κ * v₁ t - κ * v₂ t| + |κ / v₁ t - κ / v₂ t| ≤ C₂ := by
    intro t ht
    have ht_full : t ∈ Icc (Real.pi / 2) Real.pi := ⟨by linarith [ht.1, hσ, Real.pi_pos], ht.2⟩
    have hv1_b := hv₁_bounds t ht_full
    have h1 : |κ * v₁ t - κ * v₂ t| ≤ 2 * lam_max := by
      change |κ * v₁ t - κ * lam| ≤ 2 * lam_max
      rw [← mul_sub, abs_mul, abs_of_pos hκ_pos, abs_sub_comm (v₁ t),
        abs_of_nonneg (by linarith [hv1_b.2])]
      calc
        κ * (lam - v₁ t) ≤ 2 * lam := by
          exact mul_le_mul hκ_le2 (by linarith [hv1_b.1]) (by linarith [hv1_b.2]) (by norm_num)
        _ ≤ 2 * lam_max := by gcongr
    have h2 : |κ / v₁ t - κ / v₂ t| ≤ 2 := by
      have hdiv_eq : κ / v₁ t - κ / lam = κ * (lam - v₁ t) / (v₁ t * lam) := by
        have h1ne := (hv₁_pos t).ne'
        have h2ne := hlam_pos.ne'
        field_simp [h1ne, h2ne]
      rw [show v₂ t = lam from rfl, hdiv_eq, abs_div, abs_mul, abs_of_pos hκ_pos,
        abs_of_pos (mul_pos (hv₁_pos t) hlam_pos), abs_of_nonneg (by linarith [hv1_b.2])]
      have hnum : κ * (lam - v₁ t) ≤ 2 * lam :=
        mul_le_mul hκ_le2 (by linarith [hv1_b.1]) (by linarith [hv1_b.2]) (by norm_num)
      have hden : lam ≤ v₁ t * lam := le_mul_of_one_le_left hlam_pos.le hv1_b.1
      calc
        κ * (lam - v₁ t) / (v₁ t * lam) ≤ (2 * lam) / lam := by
          exact div_le_div₀ (by positivity) hnum hlam_pos hden
        _ = 2 := by field_simp [hlam_pos.ne']
    calc
      |κ * v₁ t - κ * v₂ t| + |κ / v₁ t - κ / v₂ t| ≤ 2 * lam_max + 2 := add_le_add h1 h2
      _ = C₂ := rfl
  set X₁ := modifiedFrenetFrame κ v₁ (Real.pi / 2) stdFrame3
  set X₂ := modifiedFrenetFrame κ v₂ (Real.pi / 2) stdFrame3
  set c₁ := modifiedFrenetCurve κ v₁ (Real.pi / 2) 0 stdFrame3
  set c₂ := modifiedFrenetCurve κ v₂ (Real.pi / 2) 0 stdFrame3
  have hEF_all : ∀ t ∈ Icc (Real.pi / 2) Real.pi, ∀ i : Fin 3, ‖X₁ t i - X₂ t i‖ ≤ E_F := by
    intro t ht i
    have hly := frameLyapunov_two_interval_bound κ κ hv₁_cont hv₁_pos hv₂_cont hv₂_pos
      hσ0 hσ hC1_bound hC2_bound ht
    have hnorm := norm_frame_sub_sq_le_frameLyapunov
      (isRightHandedFrame3_modifiedFrenetFrame κ hv₁_cont (fun s ↦ (hv₁_pos s).ne')
        (Real.pi / 2) isRightHandedFrame3_stdFrame3 t)
      (isRightHandedFrame3_modifiedFrenetFrame κ hv₂_cont (fun s ↦ (hv₂_pos s).ne')
        (Real.pi / 2) isRightHandedFrame3_stdFrame3 t) i
    have hsq : ‖X₁ t i - X₂ t i‖ ^ 2 ≤ 2 * (C₁ * Real.pi + 2 * C₂ * σ) :=
      hnorm.trans (mul_le_mul_of_nonneg_left hly two_pos.le)
    rw [← Real.sqrt_sq (norm_nonneg (X₁ t i - X₂ t i))]
    exact Real.sqrt_le_sqrt hsq
  have hEF_pi : ∀ i : Fin 3, ‖X₁ Real.pi i - X₂ Real.pi i‖ ≤ E_F :=
    hEF_all Real.pi (right_mem_Icc.mpr (by linarith [Real.pi_pos]))
  have hM1 : ∀ t ∈ Icc (Real.pi / 2) (Real.pi - σ),
      ‖v₁ t • X₁ t 0 - v₂ t • X₂ t 0‖ ≤ M₁ := by
    intro t ht
    have ht_full : t ∈ Icc (Real.pi / 2) Real.pi := ⟨ht.1, by linarith [ht.2, hσ0]⟩
    have hfr2_norm : ‖X₂ t 0‖ = 1 :=
      (isRightHandedFrame3_modifiedFrenetFrame κ hv₂_cont (fun s ↦ (hv₂_pos s).ne')
        (Real.pi / 2) isRightHandedFrame3_stdFrame3 t).norm_t
    have hsplit : v₁ t • X₁ t 0 - v₂ t • X₂ t 0 =
        v₁ t • (X₁ t 0 - X₂ t 0) + (v₁ t - lam) • X₂ t 0 := by
      change v₁ t • X₁ t 0 - lam • X₂ t 0 = v₁ t • (X₁ t 0 - X₂ t 0) + (v₁ t - lam) • X₂ t 0
      module
    rw [hsplit]
    calc
      ‖v₁ t • (X₁ t 0 - X₂ t 0) + (v₁ t - lam) • X₂ t 0‖
        ≤ ‖v₁ t • (X₁ t 0 - X₂ t 0)‖ + ‖(v₁ t - lam) • X₂ t 0‖ := norm_add_le _ _
      _ = |v₁ t| * ‖X₁ t 0 - X₂ t 0‖ + |v₁ t - lam| * ‖X₂ t 0‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ lam_max * E_F + δ * 1 := by
          rw [abs_of_pos (hv₁_pos t), hfr2_norm]
          have hEF0 : ‖X₁ t 0 - X₂ t 0‖ ≤ E_F := hEF_all t ht_full 0
          have hv1_le : v₁ t ≤ lam_max := (hv₁_bounds t ht_full).2.trans hlam_max
          have hδ_le : |v₁ t - lam| ≤ δ := hδ_bound t ht
          exact add_le_add (mul_le_mul hv1_le hEF0 (norm_nonneg _) hlam_max_pos.le)
            (mul_le_mul_of_nonneg_right hδ_le zero_le_one)
      _ = M₁ := by dsimp [M₁]; ring
  have hM2 : ∀ t ∈ Icc (Real.pi - σ) Real.pi,
      ‖v₁ t • X₁ t 0 - v₂ t • X₂ t 0‖ ≤ M₂ := by
    intro t ht
    have ht_full : t ∈ Icc (Real.pi / 2) Real.pi := ⟨by linarith [ht.1, hσ, Real.pi_pos], ht.2⟩
    have hfr1_norm : ‖X₁ t 0‖ = 1 :=
      (isRightHandedFrame3_modifiedFrenetFrame κ hv₁_cont (fun s ↦ (hv₁_pos s).ne')
        (Real.pi / 2) isRightHandedFrame3_stdFrame3 t).norm_t
    have hfr2_norm : ‖X₂ t 0‖ = 1 :=
      (isRightHandedFrame3_modifiedFrenetFrame κ hv₂_cont (fun s ↦ (hv₂_pos s).ne')
        (Real.pi / 2) isRightHandedFrame3_stdFrame3 t).norm_t
    calc
      ‖v₁ t • X₁ t 0 - v₂ t • X₂ t 0‖ ≤ ‖v₁ t • X₁ t 0‖ + ‖v₂ t • X₂ t 0‖ := norm_sub_le _ _
      _ = |v₁ t| * ‖X₁ t 0‖ + |lam| * ‖X₂ t 0‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ lam_max * 1 + 2 * lam_max * 1 := by
          rw [abs_of_pos (hv₁_pos t), abs_of_pos hlam_pos, hfr1_norm, hfr2_norm]
          have h1 : v₁ t ≤ lam_max := (hv₁_bounds t ht_full).2.trans hlam_max
          linarith [hlam_max]
      _ = M₂ := by dsimp [M₂]; ring
  have hEc_pi : ‖c₁ Real.pi - c₂ Real.pi‖ ≤ E_c :=
    curve_pi_sub_norm_le κ κ hv₁_cont hv₁_pos hv₂_cont hv₂_pos hσ0 hσ hM1 hM2
  have he1_norm : ‖stdFrame3 1‖ = 1 := isRightHandedFrame3_stdFrame3.norm_n
  set w₁ : ℝ³ := (√2)⁻¹ • (X₁ Real.pi 0 - X₁ Real.pi 2)
  set w₂ : ℝ³ := (√2)⁻¹ • (X₂ Real.pi 0 - X₂ Real.pi 2)
  have hw_sub : ‖w₁ - w₂‖ ≤ 2 * E_F := by
    have heq : w₁ - w₂ = (√2)⁻¹ • ((X₁ Real.pi 0 - X₂ Real.pi 0) -
        (X₁ Real.pi 2 - X₂ Real.pi 2)) := by
      dsimp [w₁, w₂]; module
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have htri : ‖(X₁ Real.pi 0 - X₂ Real.pi 0) - (X₁ Real.pi 2 - X₂ Real.pi 2)‖ ≤ 2 * E_F := by
      calc
        ‖(X₁ Real.pi 0 - X₂ Real.pi 0) - (X₁ Real.pi 2 - X₂ Real.pi 2)‖
          ≤ ‖X₁ Real.pi 0 - X₂ Real.pi 0‖ + ‖X₁ Real.pi 2 - X₂ Real.pi 2‖ := norm_sub_le _ _
        _ ≤ E_F + E_F := add_le_add (hEF_pi 0) (hEF_pi 2)
        _ = 2 * E_F := by ring
    have hinv_le1 : (√2)⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]
      right; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    calc
      (√2)⁻¹ * ‖(X₁ Real.pi 0 - X₂ Real.pi 0) - (X₁ Real.pi 2 - X₂ Real.pi 2)‖
        ≤ 1 * (2 * E_F) := mul_le_mul hinv_le1 htri (norm_nonneg _) zero_le_one
      _ = 2 * E_F := one_mul _
  have hw₁_norm : ‖w₁‖ = 1 := by
    have hf1 := isRightHandedFrame3_modifiedFrenetFrame κ hv₁_cont (fun s ↦ (hv₁_pos s).ne')
      (Real.pi / 2) isRightHandedFrame3_stdFrame3 Real.pi
    dsimp [w₁]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hsq2 : ‖X₁ Real.pi 0 - X₁ Real.pi 2‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, hf1.norm_t, hf1.norm_b, hf1.inner_t_b]; ring
    have hn : ‖X₁ Real.pi 0 - X₁ Real.pi 2‖ = √2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), hsq2]
    rw [hn, inv_mul_cancel₀ (by positivity)]
  have hK_eq₁ : shootK ε θ ψ = ⟪stdFrame3 1, w₁⟫ := rfl
  have hK_eq₂ : helixShootK θ ψ = ⟪stdFrame3 1, w₂⟫ :=
    (helixShootK_eq_inner hθ0 hψ0 hψ1).symm
  have hK_bound : |shootK ε θ ψ - helixShootK θ ψ| ≤ 2 * E_F := by
    rw [hK_eq₁, hK_eq₂, ← inner_sub_right]
    calc
      |⟪stdFrame3 1, w₁ - w₂⟫| ≤ ‖stdFrame3 1‖ * ‖w₁ - w₂‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * (2 * E_F) := by rw [he1_norm]; exact mul_le_mul_of_nonneg_left hw_sub zero_le_one
      _ = 2 * E_F := one_mul _
  set m₁ : ℝ³ := c₁ Real.pi + (2 * κ)⁻¹ • X₁ Real.pi 1
  set m₂ : ℝ³ := c₂ Real.pi + (2 * κ)⁻¹ • X₂ Real.pi 1
  have hm_sub : ‖m₁ - m₂‖ ≤ E_c + (2 * κ_min)⁻¹ * E_F := by
    have heq : m₁ - m₂ = (c₁ Real.pi - c₂ Real.pi) + (2 * κ)⁻¹ • (X₁ Real.pi 1 - X₂ Real.pi 1) := by
      dsimp [m₁, m₂]; module
    rw [heq]
    have hkap_le : (2 * κ)⁻¹ ≤ (2 * κ_min)⁻¹ := by gcongr
    calc
      ‖(c₁ Real.pi - c₂ Real.pi) + (2 * κ)⁻¹ • (X₁ Real.pi 1 - X₂ Real.pi 1)‖
        ≤ ‖c₁ Real.pi - c₂ Real.pi‖ + ‖(2 * κ)⁻¹ • (X₁ Real.pi 1 - X₂ Real.pi 1)‖ :=
          norm_add_le _ _
      _ = ‖c₁ Real.pi - c₂ Real.pi‖ + (2 * κ)⁻¹ * ‖X₁ Real.pi 1 - X₂ Real.pi 1‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      _ ≤ E_c + (2 * κ_min)⁻¹ * E_F := add_le_add hEc_pi (mul_le_mul hkap_le (hEF_pi 1)
          (norm_nonneg _) (by positivity))
  have hc₂_norm : ‖c₂ Real.pi‖ ≤ lam * (Real.pi / 2) := by
    have hdiff : ∀ s ∈ Icc (Real.pi / 2) Real.pi, DifferentiableAt ℝ c₂ s := fun s _ ↦
      (hasDerivAt_modifiedFrenetCurve κ hv₂_cont (fun r ↦ (hv₂_pos r).ne')
        (Real.pi / 2) 0 stdFrame3 s).differentiableAt
    have hderiv : ∀ s ∈ Icc (Real.pi / 2) Real.pi, ‖deriv c₂ s‖ ≤ lam := fun s _ ↦ by
      have hd := (hasDerivAt_modifiedFrenetCurve κ hv₂_cont (fun r ↦ (hv₂_pos r).ne')
        (Real.pi / 2) 0 stdFrame3 s).deriv
      have hf2 := isRightHandedFrame3_modifiedFrenetFrame κ hv₂_cont (fun r ↦ (hv₂_pos r).ne')
        (Real.pi / 2) isRightHandedFrame3_stdFrame3 s
      rw [hd, norm_smul, Real.norm_eq_abs, abs_of_pos hlam_pos, hf2.norm_t, mul_one]
    have hmv := (convex_Icc (Real.pi / 2) Real.pi).norm_image_sub_le_of_norm_deriv_le hdiff
      hderiv (left_mem_Icc.mpr (by linarith [Real.pi_pos]))
      (right_mem_Icc.mpr (by linarith [Real.pi_pos]))
    have hc0 : c₂ (Real.pi / 2) = 0 := modifiedFrenetCurve_self _ _ _ _ _
    rw [hc0, sub_zero, Real.norm_eq_abs, abs_of_nonneg (by linarith [Real.pi_pos])] at hmv
    simpa [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] using hmv
  have hm₂_norm : ‖m₂‖ ≤ lam_max * (Real.pi / 2) + (2 * κ_min)⁻¹ := by
    have hf2 := isRightHandedFrame3_modifiedFrenetFrame κ hv₂_cont (fun r ↦ (hv₂_pos r).ne')
      (Real.pi / 2) isRightHandedFrame3_stdFrame3 Real.pi
    have hkap_le : (2 * κ)⁻¹ ≤ (2 * κ_min)⁻¹ := by gcongr
    calc
      ‖m₂‖ ≤ ‖c₂ Real.pi‖ + ‖(2 * κ)⁻¹ • X₂ Real.pi 1‖ := norm_add_le _ _
      _ = ‖c₂ Real.pi‖ + (2 * κ)⁻¹ * 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hf2.norm_n]
      _ ≤ lam_max * (Real.pi / 2) + (2 * κ_min)⁻¹ := by
          have h1 : lam * (Real.pi / 2) ≤ lam_max * (Real.pi / 2) := by gcongr
          linarith [hc₂_norm, hkap_le]
  have hH_eq₁ : shootH ε θ ψ = tripleProduct3 m₁ (stdFrame3 1) w₁ := rfl
  have hH_eq₂ : helixShootH θ ψ = tripleProduct3 m₂ (stdFrame3 1) w₂ :=
    (helixShootH_eq_tripleProduct3 hθ0 hψ0 hψ1).symm
  have hH_bound : |shootH ε θ ψ - helixShootH θ ψ| ≤
      (E_c + (2 * κ_min)⁻¹ * E_F) + (lam_max * (Real.pi / 2) + (2 * κ_min)⁻¹) * (2 * E_F) := by
    rw [hH_eq₁, hH_eq₂, tripleProduct3_def, tripleProduct3_def]
    have hsplit : ⟪m₁, cross3 (stdFrame3 1) w₁⟫ - ⟪m₂, cross3 (stdFrame3 1) w₂⟫ =
        ⟪m₁ - m₂, cross3 (stdFrame3 1) w₁⟫ + ⟪m₂, cross3 (stdFrame3 1) (w₁ - w₂)⟫ := by
      rw [inner_sub_left, cross3_sub_right, inner_sub_right]
      ring
    rw [hsplit]
    have hcr1 : ‖cross3 (stdFrame3 1) w₁‖ ≤ 1 := by
      have h := norm_cross3_le (stdFrame3 1) w₁
      rwa [he1_norm, hw₁_norm, mul_one] at h
    have hcr_sub : ‖cross3 (stdFrame3 1) (w₁ - w₂)‖ ≤ 2 * E_F := by
      have h := norm_cross3_le (stdFrame3 1) (w₁ - w₂)
      rw [he1_norm, one_mul] at h
      exact h.trans hw_sub
    have hm12_nn : 0 ≤ E_c + (2 * κ_min)⁻¹ * E_F := (norm_nonneg (m₁ - m₂)).trans hm_sub
    have hm2_nn : 0 ≤ lam_max * (Real.pi / 2) + (2 * κ_min)⁻¹ := (norm_nonneg m₂).trans hm₂_norm
    calc
      |⟪m₁ - m₂, cross3 (stdFrame3 1) w₁⟫ + ⟪m₂, cross3 (stdFrame3 1) (w₁ - w₂)⟫|
        ≤ |⟪m₁ - m₂, cross3 (stdFrame3 1) w₁⟫| + |⟪m₂, cross3 (stdFrame3 1) (w₁ - w₂)⟫| :=
          abs_add_le _ _
      _ ≤ ‖m₁ - m₂‖ * ‖cross3 (stdFrame3 1) w₁‖ +
            ‖m₂‖ * ‖cross3 (stdFrame3 1) (w₁ - w₂)‖ :=
          add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ ≤ (E_c + (2 * κ_min)⁻¹ * E_F) * 1 +
            (lam_max * (Real.pi / 2) + (2 * κ_min)⁻¹) * (2 * E_F) :=
          add_le_add
            (mul_le_mul hm_sub hcr1 (norm_nonneg _) hm12_nn)
            (mul_le_mul hm₂_norm hcr_sub (norm_nonneg _) hm2_nn)
      _ = (E_c + (2 * κ_min)⁻¹ * E_F) + (lam_max * (Real.pi / 2) + (2 * κ_min)⁻¹) * (2 * E_F) := by
          ring
  exact ⟨hK_bound, hH_bound⟩

end ShootingPerturbation

/-! ### Section 6: Universal Existence for Arbitrary $K_0 \in (0, 1)$ and Odd-$n$ / Even-$k$
Closure -/

section ExistenceMain

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma sin_strictAntiOn_pi_div_two_pi :
    StrictAntiOn Real.sin (Icc (Real.pi / 2) Real.pi) := fun x hx y hy hxy ↦ by
  rw [← Real.sin_pi_sub x, ← Real.sin_pi_sub y]
  exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hy.2, Real.pi_pos])
    (by linarith [hx.1]) (by linarith)

private lemma one_half_lt_sq_of_inv_sqrt_two_lt {x : ℝ} (hx : (√2)⁻¹ < x) : 1 / 2 < x ^ 2 := by
  have hs := mul_self_lt_mul_self (by positivity) hx
  have h2 : (√2)⁻¹ * (√2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  rw [h2, ← sq] at hs
  exact hs

private lemma arccos_mem_Ioo_pi_div_four {x : ℝ} (h1 : (√2)⁻¹ < x) (h2 : x < 1) :
    0 < Real.arccos x ∧ Real.arccos x < Real.pi / 4 := by
  refine ⟨Real.arccos_pos.mpr h2, ?_⟩
  rw [← Real.arccos_cos (x := Real.pi / 4) (by positivity) (by linarith [Real.pi_pos])]
  refine Real.arccos_lt_arccos (Real.neg_one_le_cos (Real.pi / 4)) ?_
    (by linarith [Real.cos_le_one (Real.pi / 4)])
  rw [Real.cos_pi_div_four]
  have hsq : √2 / 2 = (√2)⁻¹ := by
    have hsq2 := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    field_simp; linarith
  linarith

private lemma exists_helixShoot_box {K0 : ℝ} (hK0_pos : 0 < K0) (hK0_lt : K0 < 1) :
    ∃ θ₁ θ₂ K₁ K₂ η : ℝ,
      Real.pi / 2 ≤ θ₁ ∧ θ₁ < θ₂ ∧ θ₂ < Real.pi ∧
      0 < K₁ ∧ K₁ < K0 ∧ K0 < K₂ ∧ K₂ < 1 ∧ 0 < η ∧
      (∀ θ ∈ Icc θ₁ θ₂, ∀ K ∈ Icc K₁ K₂,
        (√2)⁻¹ < K / Real.sin θ ∧ K / Real.sin θ < 1) ∧
      (∀ K ∈ Icc K₁ K₂, helixShootH θ₁ (Real.arccos (K / Real.sin θ₁)) ≤ -η) ∧
      (∀ K ∈ Icc K₁ K₂, η ≤ helixShootH θ₂ (Real.arccos (K / Real.sin θ₂))) ∧
      η ≤ K0 - K₁ ∧ η ≤ K₂ - K0 := by
  let θ_end := Real.pi - Real.arcsin K0
  have h_arc_pos : 0 < Real.arcsin K0 := Real.arcsin_pos.mpr hK0_pos
  have h_arc_lt : Real.arcsin K0 < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hK0_lt
  have hθ_end_gt : Real.pi / 2 < θ_end := by dsimp [θ_end]; linarith
  have hθ_end_lt : θ_end < Real.pi := by dsimp [θ_end]; linarith
  have hsin_end : Real.sin θ_end = K0 := by
    dsimp [θ_end]; rw [Real.sin_pi_sub, Real.sin_arcsin (by linarith) (by linarith)]
  have hcos_end_neg : Real.cos θ_end < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hθ_end_gt (by linarith [Real.pi_pos, hθ_end_lt])
  let θ_start := if (√2)⁻¹ < K0 then Real.pi / 2 else Real.pi - Real.arcsin (√2 * K0)
  have hθ_start_ge : Real.pi / 2 ≤ θ_start := by
    dsimp [θ_start]
    split_ifs with h
    · exact le_rfl
    · push Not at h
      have hsq2_le : √2 * K0 ≤ 1 := by
        calc
          √2 * K0 ≤ √2 * (√2)⁻¹ := mul_le_mul_of_nonneg_left h (by positivity)
          _ = 1 := mul_inv_cancel₀ (by positivity)
      linarith [Real.arcsin_le_pi_div_two (√2 * K0)]
  have hθ_start_lt_end : θ_start < θ_end := by
    dsimp [θ_start, θ_end]
    split_ifs with h
    · exact hθ_end_gt
    · have hlt : K0 < √2 * K0 := by
        have : 1 < √2 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
        exact lt_mul_of_one_lt_left hK0_pos this
      push Not at h
      have hsq2_le : √2 * K0 ≤ 1 := by
        calc
          √2 * K0 ≤ √2 * (√2)⁻¹ := mul_le_mul_of_nonneg_left h (by positivity)
          _ = 1 := mul_inv_cancel₀ (by positivity)
      have harc_lt := Real.strictMonoOn_arcsin ⟨by linarith, hK0_lt.le⟩
        ⟨by linarith [mul_pos (by positivity : 0 < √2) hK0_pos], hsq2_le⟩ hlt
      linarith
  have hsin_start_gt : ∀ θ, θ_start < θ → θ < θ_end → (√2)⁻¹ < K0 / Real.sin θ := by
    intro θ h1 h2
    have hθ_ge : Real.pi / 2 ≤ θ := le_trans hθ_start_ge h1.le
    have hsin_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hθ_ge]) (by linarith)
    rw [lt_div_iff₀ hsin_pos]
    dsimp [θ_start] at h1
    split_ifs at h1 with hk
    · calc
        (√2)⁻¹ * Real.sin θ ≤ (√2)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (Real.sin_le_one θ) (by positivity)
        _ = (√2)⁻¹ := mul_one _
        _ < K0 := hk
    · push Not at hk
      have hsq2_le : √2 * K0 ≤ 1 := by
        calc
          √2 * K0 ≤ √2 * (√2)⁻¹ := mul_le_mul_of_nonneg_left hk (by positivity)
          _ = 1 := mul_inv_cancel₀ (by positivity)
      have hsin_st : Real.sin (Real.pi - Real.arcsin (√2 * K0)) = √2 * K0 := by
        rw [Real.sin_pi_sub,
          Real.sin_arcsin (by linarith [mul_pos (by positivity : 0 < √2) hK0_pos]) hsq2_le]
      have hsin_lt : Real.sin θ < √2 * K0 := by
        rw [← hsin_st]
        exact sin_strictAntiOn_pi_div_two_pi
          ⟨by linarith [Real.arcsin_le_pi_div_two (√2 * K0)],
            by linarith [Real.arcsin_nonneg.mpr (by positivity : 0 ≤ √2 * K0)]⟩
          ⟨hθ_ge, by linarith [hθ_end_lt]⟩ h1
      calc
        (√2)⁻¹ * Real.sin θ < (√2)⁻¹ * (√2 * K0) :=
          mul_lt_mul_of_pos_left hsin_lt (by positivity)
        _ = K0 := by rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hlim_end : Filter.Tendsto (fun θ ↦ helixShootH θ (Real.arccos (K0 / Real.sin θ)))
      (𝓝[<] θ_end) (𝓝 ((Real.pi / (2 * √2)) * (-Real.cos θ_end))) := by
    have hsin_ten : Filter.Tendsto (fun θ ↦ K0 / Real.sin θ) (𝓝[<] θ_end) (𝓝 1) := by
      have hsin_at : Filter.Tendsto Real.sin (𝓝[<] θ_end) (𝓝 (Real.sin θ_end)) :=
        Real.continuous_sin.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rw [hsin_end] at hsin_at
      simpa [div_eq_mul_inv, mul_inv_cancel₀ hK0_pos.ne'] using
        (tendsto_const_nhds (x := K0)).mul (hsin_at.inv₀ hK0_pos.ne')
    have hps_ten : Filter.Tendsto (fun θ ↦ Real.arccos (K0 / Real.sin θ)) (𝓝[<] θ_end) (𝓝 0) := by
      simpa [Function.comp_def, Real.arccos_one] using
        Real.continuous_arccos.continuousAt.tendsto.comp hsin_ten
    have hcos2_ten : Filter.Tendsto
        (fun θ ↦ √(Real.cos (2 * Real.arccos (K0 / Real.sin θ)))) (𝓝[<] θ_end) (𝓝 1) := by
      have h1 : Filter.Tendsto (fun θ ↦ Real.cos (2 * Real.arccos (K0 / Real.sin θ)))
          (𝓝[<] θ_end) (𝓝 1) := by
        simpa [Function.comp_def] using (Real.continuous_cos.comp
          (continuous_id.const_mul (2 : ℝ))).continuousAt.tendsto.comp hps_ten
      simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp h1
    have hcos_ten : Filter.Tendsto
        (fun θ ↦ Real.cos (Real.arccos (K0 / Real.sin θ))) (𝓝[<] θ_end) (𝓝 1) := by
      simpa [Function.comp_def] using Real.continuous_cos.continuousAt.tendsto.comp hps_ten
    have hsin2_ten : Filter.Tendsto
        (fun θ ↦ Real.sin (2 * Real.arccos (K0 / Real.sin θ))) (𝓝[<] θ_end) (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sin.comp
        (continuous_id.const_mul (2 : ℝ))).continuousAt.tendsto.comp hps_ten
    have hsinp_ten : Filter.Tendsto
        (fun θ ↦ Real.sin (Real.arccos (K0 / Real.sin θ))) (𝓝[<] θ_end) (𝓝 0) := by
      simpa [Function.comp_def] using Real.continuous_sin.continuousAt.tendsto.comp hps_ten
    have hid_ten : Filter.Tendsto (fun θ : ℝ ↦ θ) (𝓝[<] θ_end) (𝓝 θ_end) :=
      continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
    have hsinθ_ten : Filter.Tendsto Real.sin (𝓝[<] θ_end) (𝓝 (Real.sin θ_end)) :=
      Real.continuous_sin.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hcosθ_ten : Filter.Tendsto Real.cos (𝓝[<] θ_end) (𝓝 (Real.cos θ_end)) :=
      Real.continuous_cos.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hterm1 : Filter.Tendsto
        (fun θ ↦ -(Real.sin (2 * Real.arccos (K0 / Real.sin θ)) *
            Real.sin (Real.arccos (K0 / Real.sin θ))) /
          (θ * √(Real.cos (2 * Real.arccos (K0 / Real.sin θ)))) * Real.sin θ)
        (𝓝[<] θ_end) (𝓝 0) := by
      have hnum := (hsin2_ten.mul hsinp_ten).neg
      have hden := hid_ten.mul hcos2_ten
      have hdiv := hnum.div hden (by linarith [hθ_end_gt, Real.pi_pos])
      simpa using hdiv.mul hsinθ_ten
    have hterm2 : Filter.Tendsto
        (fun θ ↦ √(Real.cos (2 * Real.arccos (K0 / Real.sin θ))) *
            Real.cos (Real.arccos (K0 / Real.sin θ)) * Real.cos θ)
        (𝓝[<] θ_end) (𝓝 (Real.cos θ_end)) := by
      simpa using (hcos2_ten.mul hcos_ten).mul hcosθ_ten
    have hdiff := hterm1.sub hterm2
    have hfun : (fun θ ↦ helixShootH θ (Real.arccos (K0 / Real.sin θ))) =
        fun θ ↦ (Real.pi / (2 * √2)) *
          (-(Real.sin (2 * Real.arccos (K0 / Real.sin θ)) *
              Real.sin (Real.arccos (K0 / Real.sin θ))) /
            (θ * √(Real.cos (2 * Real.arccos (K0 / Real.sin θ)))) * Real.sin θ -
          √(Real.cos (2 * Real.arccos (K0 / Real.sin θ))) *
            Real.cos (Real.arccos (K0 / Real.sin θ)) * Real.cos θ) := by
      ext θ; exact helixShootH_def θ _
    rw [hfun]
    simpa using (tendsto_const_nhds (x := Real.pi / (2 * √2))).mul hdiff
  have hlim_pos : 0 < (Real.pi / (2 * √2)) * (-Real.cos θ_end) :=
    mul_pos (by positivity) (neg_pos.mpr hcos_end_neg)
  have hev2 := (hlim_end.eventually (Ioi_mem_nhds hlim_pos)).and
    (Ioo_mem_nhdsLT hθ_start_lt_end)
  obtain ⟨θ₂, hH2_pos, hθ2_gt, hθ2_lt⟩ := hev2.exists
  have hex_θ₁ : ∃ θ₁, Real.pi / 2 ≤ θ₁ ∧ θ₁ < θ₂ ∧
      (√2)⁻¹ < K0 / Real.sin θ₁ ∧ K0 / Real.sin θ₁ < 1 ∧
      helixShootH θ₁ (Real.arccos (K0 / Real.sin θ₁)) < 0 := by
    by_cases hk : (√2)⁻¹ < K0
    · refine ⟨Real.pi / 2, le_rfl,
          lt_of_le_of_lt hθ_start_ge (by simpa [θ_start, hk] using hθ2_gt), ?_, ?_, ?_⟩
      · simpa [Real.sin_pi_div_two] using hk
      · simpa [Real.sin_pi_div_two] using hK0_lt
      · obtain ⟨hps_gt, hps_lt⟩ := arccos_mem_Ioo_pi_div_four hk hK0_lt
        have hsin2 : 0 < Real.sin (2 * Real.arccos K0) :=
          Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
        have hsinp : 0 < Real.sin (Real.arccos K0) :=
          Real.sin_pos_of_pos_of_lt_pi hps_gt (by linarith [Real.pi_pos])
        have hcos2 : 0 < Real.cos (2 * Real.arccos K0) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
        rw [helixShootH_def, Real.sin_pi_div_two, Real.cos_pi_div_two, div_one, mul_zero,
          sub_zero, mul_one]
        have hneg : -(Real.sin (2 * Real.arccos K0) * Real.sin (Real.arccos K0)) /
            (Real.pi / 2 * √(Real.cos (2 * Real.arccos K0))) < 0 := by
          rw [neg_div, neg_lt_zero]
          exact div_pos (mul_pos hsin2 hsinp)
            (mul_pos (by positivity) (Real.sqrt_pos.mpr hcos2))
        exact mul_neg_of_pos_of_neg (by positivity) hneg
    · push Not at hk
      have hsq2_le : √2 * K0 ≤ 1 := by
        calc
          √2 * K0 ≤ √2 * (√2)⁻¹ := mul_le_mul_of_nonneg_left hk (by positivity)
          _ = 1 := mul_inv_cancel₀ (by positivity)
      have hθst_eq : θ_start = Real.pi - Real.arcsin (√2 * K0) := by
        dsimp [θ_start]; simp [not_lt.mpr hk]
      have hsin_st : Real.sin θ_start = √2 * K0 := by
        rw [hθst_eq, Real.sin_pi_sub,
          Real.sin_arcsin (by linarith [mul_pos (by positivity : 0 < √2) hK0_pos]) hsq2_le]
      have hsin_ten : Filter.Tendsto (fun θ ↦ K0 / Real.sin θ) (𝓝[>] θ_start) (𝓝 (√2)⁻¹) := by
        have hsin_at : Filter.Tendsto Real.sin (𝓝[>] θ_start) (𝓝 (Real.sin θ_start)) :=
          Real.continuous_sin.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        rw [hsin_st] at hsin_at
        have hne : √2 * K0 ≠ 0 := by positivity
        have heq : K0 / (√2 * K0) = (√2)⁻¹ := by field_simp [hK0_pos.ne']
        rw [← heq]
        exact tendsto_const_nhds.div hsin_at hne
      have hps_ten : Filter.Tendsto (fun θ ↦ Real.arccos (K0 / Real.sin θ))
          (𝓝[>] θ_start) (𝓝 (Real.pi / 4)) := by
        have harc_eq : Real.arccos (√2)⁻¹ = Real.pi / 4 := by
          refine Real.arccos_eq_of_eq_cos (by positivity) (by linarith [Real.pi_pos]) ?_
          rw [Real.cos_pi_div_four]
          have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
          field_simp; linarith
        rw [← harc_eq]
        exact Real.continuous_arccos.continuousAt.tendsto.comp hsin_ten
      have hcos2_ten : Filter.Tendsto
          (fun θ ↦ Real.cos (2 * Real.arccos (K0 / Real.sin θ))) (𝓝[>] θ_start) (𝓝 0) := by
        have hc := (Real.continuous_cos.comp
          (continuous_id.const_mul (2 : ℝ))).continuousAt.tendsto.comp hps_ten
        simpa [Function.comp_def, show 2 * (Real.pi / 4) = Real.pi / 2 by ring,
          Real.cos_pi_div_two] using hc
      have hcos2_pos_ev : ∀ᶠ θ in 𝓝[>] θ_start,
          0 < Real.cos (2 * Real.arccos (K0 / Real.sin θ)) := by
        filter_upwards [Ioo_mem_nhdsGT hθ_start_lt_end] with θ hθ
        have hlow := hsin_start_gt θ hθ.1 hθ.2
        have hsin_pos : 0 < Real.sin θ :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hθ_start_ge, hθ.1])
            (by linarith [hθ.2, hθ_end_lt])
        have hsin_lt : K0 / Real.sin θ < 1 := by
          rw [div_lt_one hsin_pos, ← hsin_end]
          exact sin_strictAntiOn_pi_div_two_pi
            ⟨by linarith [hθ_start_ge, hθ.1], hθ.2.le.trans hθ_end_lt.le⟩
            ⟨by linarith [hθ_end_gt], hθ_end_lt.le⟩ hθ.2
        have hlow_sq := one_half_lt_sq_of_inv_sqrt_two_lt hlow
        have hcos_eq : Real.cos (Real.arccos (K0 / Real.sin θ)) = K0 / Real.sin θ :=
          Real.cos_arccos (by linarith [div_nonneg hK0_pos.le hsin_pos.le]) hsin_lt.le
        rw [Real.cos_two_mul, hcos_eq]
        linarith
      have hsqrt_cos2_ten : Filter.Tendsto
          (fun θ ↦ √(Real.cos (2 * Real.arccos (K0 / Real.sin θ)))) (𝓝[>] θ_start) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa [Function.comp_def] using
            Real.continuous_sqrt.continuousAt.tendsto.comp hcos2_ten)
          (hcos2_pos_ev.mono fun _ h ↦ Real.sqrt_pos.mpr h)
      have hinv_ten : Filter.Tendsto
          (fun θ ↦ (√(Real.cos (2 * Real.arccos (K0 / Real.sin θ))))⁻¹)
          (𝓝[>] θ_start) Filter.atTop :=
        tendsto_inv_nhdsGT_zero.comp hsqrt_cos2_ten
      have hpref_ten : Filter.Tendsto
          (fun θ ↦ (Real.sin (2 * Real.arccos (K0 / Real.sin θ)) *
              Real.sin (Real.arccos (K0 / Real.sin θ))) / θ * Real.sin θ)
          (𝓝[>] θ_start) (𝓝 ((1 * (√2)⁻¹) / θ_start * Real.sin θ_start)) := by
        have hs2 : Filter.Tendsto (fun θ ↦ Real.sin (2 * Real.arccos (K0 / Real.sin θ)))
            (𝓝[>] θ_start) (𝓝 1) := by
          simpa [Function.comp_def, show 2 * (Real.pi / 4) = Real.pi / 2 by ring,
            Real.sin_pi_div_two] using
            (Real.continuous_sin.comp
              (continuous_id.const_mul (2 : ℝ))).continuousAt.tendsto.comp hps_ten
        have hsp : Filter.Tendsto (fun θ ↦ Real.sin (Real.arccos (K0 / Real.sin θ)))
            (𝓝[>] θ_start) (𝓝 (√2)⁻¹) := by
          have hs : Filter.Tendsto (fun θ ↦ Real.sin (Real.arccos (K0 / Real.sin θ)))
              (𝓝[>] θ_start) (𝓝 (Real.sin (Real.pi / 4))) := by
            simpa [Function.comp_def] using Real.continuous_sin.continuousAt.tendsto.comp hps_ten
          rw [Real.sin_pi_div_four] at hs
          have hsq : √2 / 2 = (√2)⁻¹ := by
            have h2 := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
            field_simp; linarith
          rwa [hsq] at hs
        have hid : Filter.Tendsto (fun θ : ℝ ↦ θ) (𝓝[>] θ_start) (𝓝 θ_start) :=
          continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
        have hst : Filter.Tendsto Real.sin (𝓝[>] θ_start) (𝓝 (Real.sin θ_start)) :=
          Real.continuous_sin.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        exact ((hs2.mul hsp).div hid (by linarith [Real.pi_pos, hθ_start_ge])).mul hst
      have hlim_pref_pos : 0 < (1 * (√2)⁻¹) / θ_start * Real.sin θ_start :=
        mul_pos (div_pos (by positivity) (by linarith [Real.pi_pos, hθ_start_ge]))
          (by rw [hsin_st]; positivity)
      have hterm1_ten : Filter.Tendsto
          (fun θ ↦ (Real.sin (2 * Real.arccos (K0 / Real.sin θ)) *
              Real.sin (Real.arccos (K0 / Real.sin θ))) /
            (θ * √(Real.cos (2 * Real.arccos (K0 / Real.sin θ)))) * Real.sin θ)
          (𝓝[>] θ_start) Filter.atTop := by
        have heq : (fun θ ↦ (Real.sin (2 * Real.arccos (K0 / Real.sin θ)) *
              Real.sin (Real.arccos (K0 / Real.sin θ))) /
            (θ * √(Real.cos (2 * Real.arccos (K0 / Real.sin θ)))) * Real.sin θ) =
            fun θ ↦ ((Real.sin (2 * Real.arccos (K0 / Real.sin θ)) *
              Real.sin (Real.arccos (K0 / Real.sin θ))) / θ * Real.sin θ) *
              (√(Real.cos (2 * Real.arccos (K0 / Real.sin θ))))⁻¹ := by
          ext θ; ring
        rw [heq]
        exact Filter.Tendsto.pos_mul_atTop hlim_pref_pos hpref_ten hinv_ten
      have hterm2_ten : Filter.Tendsto
          (fun θ ↦ √(Real.cos (2 * Real.arccos (K0 / Real.sin θ))) *
              Real.cos (Real.arccos (K0 / Real.sin θ)) * Real.cos θ)
          (𝓝[>] θ_start) (𝓝 0) := by
        have hc2 : Filter.Tendsto (fun θ ↦ √(Real.cos (2 * Real.arccos (K0 / Real.sin θ))))
            (𝓝[>] θ_start) (𝓝 0) := by
          simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hcos2_ten
        have hc : Filter.Tendsto (fun θ ↦ Real.cos (Real.arccos (K0 / Real.sin θ)))
            (𝓝[>] θ_start) (𝓝 (√2)⁻¹) := by
          have hs := Real.continuous_cos.continuousAt.tendsto.comp hps_ten
          rw [Real.cos_pi_div_four] at hs
          have hsq : √2 / 2 = (√2)⁻¹ := by
            have h2 := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
            field_simp; linarith
          simpa [Function.comp_def, hsq] using hs
        have hcθ : Filter.Tendsto Real.cos (𝓝[>] θ_start) (𝓝 (Real.cos θ_start)) :=
          Real.continuous_cos.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa [zero_mul] using (hc2.mul hc).mul hcθ
      have hbig := hterm1_ten.eventually_gt_atTop 1
      have hsmall := hterm2_ten.eventually
        (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
      have hev1 := hbig.and (hsmall.and (Ioo_mem_nhdsGT hθ2_gt))
      obtain ⟨θ₁, hbig1, hsmall1, hθ1_gt, hθ1_lt⟩ := hev1.exists
      have hθ1_lt_end : θ₁ < θ_end := hθ1_lt.trans hθ2_lt
      have hsin_pos : 0 < Real.sin θ₁ :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hθ_start_ge, hθ1_gt])
          (by linarith [hθ1_lt_end, hθ_end_lt])
      refine ⟨θ₁, by linarith [hθ_start_ge, hθ1_gt], hθ1_lt, hsin_start_gt θ₁ hθ1_gt hθ1_lt_end,
          ?_, ?_⟩
      · rw [div_lt_one hsin_pos, ← hsin_end]
        exact sin_strictAntiOn_pi_div_two_pi
          ⟨by linarith [hθ_start_ge, hθ1_gt], hθ1_lt_end.le.trans hθ_end_lt.le⟩
          ⟨by linarith [hθ_end_gt], hθ_end_lt.le⟩ hθ1_lt_end
      · rw [helixShootH_def]
        have hneg_in : -(Real.sin (2 * Real.arccos (K0 / Real.sin θ₁)) *
            Real.sin (Real.arccos (K0 / Real.sin θ₁))) /
          (θ₁ * √(Real.cos (2 * Real.arccos (K0 / Real.sin θ₁)))) * Real.sin θ₁ -
          √(Real.cos (2 * Real.arccos (K0 / Real.sin θ₁))) *
            Real.cos (Real.arccos (K0 / Real.sin θ₁)) * Real.cos θ₁ < 0 := by
          have hneg1 : -(Real.sin (2 * Real.arccos (K0 / Real.sin θ₁)) *
              Real.sin (Real.arccos (K0 / Real.sin θ₁))) /
            (θ₁ * √(Real.cos (2 * Real.arccos (K0 / Real.sin θ₁)))) * Real.sin θ₁ < -1 := by
            have heq : -(Real.sin (2 * Real.arccos (K0 / Real.sin θ₁)) *
                  Real.sin (Real.arccos (K0 / Real.sin θ₁))) /
                (θ₁ * √(Real.cos (2 * Real.arccos (K0 / Real.sin θ₁)))) * Real.sin θ₁ =
                -(Real.sin (2 * Real.arccos (K0 / Real.sin θ₁)) *
                  Real.sin (Real.arccos (K0 / Real.sin θ₁)) /
                  (θ₁ * √(Real.cos (2 * Real.arccos (K0 / Real.sin θ₁)))) * Real.sin θ₁) := by
              ring
            rw [heq]
            linarith [hbig1]
          linarith [hsmall1.1]
        exact mul_neg_of_pos_of_neg (by positivity) hneg_in
  obtain ⟨θ₁, hθ1_ge, hθ1_lt2, hlow1, hhi1, hH1_neg⟩ := hex_θ₁
  have hsin1_pos : 0 < Real.sin θ₁ :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hθ1_ge])
      (by linarith [hθ2_lt, hθ_end_lt])
  have hsin2_pos : 0 < Real.sin θ₂ :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hθ1_ge, hθ1_lt2])
      (by linarith [hθ2_lt, hθ_end_lt])
  have hhi2 : K0 / Real.sin θ₂ < 1 := by
    rw [div_lt_one hsin2_pos, ← hsin_end]
    exact sin_strictAntiOn_pi_div_two_pi
      ⟨by linarith [hθ1_ge, hθ1_lt2], hθ2_lt.le.trans hθ_end_lt.le⟩
      ⟨by linarith [hθ_end_gt], hθ_end_lt.le⟩ hθ2_lt
  have hlow2 : (√2)⁻¹ < K0 / Real.sin θ₂ := hsin_start_gt θ₂ hθ2_gt hθ2_lt
  have hcont_K1 : ContinuousAt (fun K ↦ helixShootH θ₁ (Real.arccos (K / Real.sin θ₁))) K0 := by
    have hcos2 : 0 < Real.cos (2 * Real.arccos (K0 / Real.sin θ₁)) := by
      have hlow_sq := one_half_lt_sq_of_inv_sqrt_two_lt hlow1
      have hcos_eq : Real.cos (Real.arccos (K0 / Real.sin θ₁)) = K0 / Real.sin θ₁ :=
        Real.cos_arccos (by linarith [div_nonneg hK0_pos.le hsin1_pos.le]) hhi1.le
      rw [Real.cos_two_mul, hcos_eq]; linarith
    have hps : ContinuousAt (fun K ↦ Real.arccos (K / Real.sin θ₁)) K0 :=
      Real.continuous_arccos.continuousAt.comp (continuousAt_id.div_const _)
    have hfun : (fun K ↦ helixShootH θ₁ (Real.arccos (K / Real.sin θ₁))) =
        fun K ↦ (Real.pi / (2 * √2)) *
          (-(Real.sin (2 * Real.arccos (K / Real.sin θ₁)) *
              Real.sin (Real.arccos (K / Real.sin θ₁))) /
            (θ₁ * √(Real.cos (2 * Real.arccos (K / Real.sin θ₁)))) * Real.sin θ₁ -
          √(Real.cos (2 * Real.arccos (K / Real.sin θ₁))) *
            Real.cos (Real.arccos (K / Real.sin θ₁)) * Real.cos θ₁) := by
      ext K; exact helixShootH_def θ₁ _
    rw [hfun]
    refine continuousAt_const.mul (ContinuousAt.sub ?_ ?_)
    · refine ((ContinuousAt.neg ((Real.continuous_sin.continuousAt.comp
          (continuousAt_const.mul hps)).mul
          (Real.continuous_sin.continuousAt.comp hps))).div
        (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp
          (Real.continuous_cos.continuousAt.comp (continuousAt_const.mul hps))))
        (mul_pos (by linarith [Real.pi_pos, hθ1_ge]) (Real.sqrt_pos.mpr hcos2)).ne').mul
        continuousAt_const
    · exact ((Real.continuous_sqrt.continuousAt.comp
          (Real.continuous_cos.continuousAt.comp (continuousAt_const.mul hps))).mul
        (Real.continuous_cos.continuousAt.comp hps)).mul continuousAt_const
  have hcont_K2 : ContinuousAt (fun K ↦ helixShootH θ₂ (Real.arccos (K / Real.sin θ₂))) K0 := by
    have hcos2 : 0 < Real.cos (2 * Real.arccos (K0 / Real.sin θ₂)) := by
      have hlow_sq := one_half_lt_sq_of_inv_sqrt_two_lt hlow2
      have hcos_eq : Real.cos (Real.arccos (K0 / Real.sin θ₂)) = K0 / Real.sin θ₂ :=
        Real.cos_arccos (by linarith [div_nonneg hK0_pos.le hsin2_pos.le]) hhi2.le
      rw [Real.cos_two_mul, hcos_eq]; linarith
    have hps : ContinuousAt (fun K ↦ Real.arccos (K / Real.sin θ₂)) K0 :=
      Real.continuous_arccos.continuousAt.comp (continuousAt_id.div_const _)
    have hfun : (fun K ↦ helixShootH θ₂ (Real.arccos (K / Real.sin θ₂))) =
        fun K ↦ (Real.pi / (2 * √2)) *
          (-(Real.sin (2 * Real.arccos (K / Real.sin θ₂)) *
              Real.sin (Real.arccos (K / Real.sin θ₂))) /
            (θ₂ * √(Real.cos (2 * Real.arccos (K / Real.sin θ₂)))) * Real.sin θ₂ -
          √(Real.cos (2 * Real.arccos (K / Real.sin θ₂))) *
            Real.cos (Real.arccos (K / Real.sin θ₂)) * Real.cos θ₂) := by
      ext K; exact helixShootH_def θ₂ _
    rw [hfun]
    refine continuousAt_const.mul (ContinuousAt.sub ?_ ?_)
    · refine ((ContinuousAt.neg ((Real.continuous_sin.continuousAt.comp
          (continuousAt_const.mul hps)).mul
          (Real.continuous_sin.continuousAt.comp hps))).div
        (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp
          (Real.continuous_cos.continuousAt.comp (continuousAt_const.mul hps))))
        (mul_pos (by linarith [Real.pi_pos, hθ1_ge, hθ1_lt2])
          (Real.sqrt_pos.mpr hcos2)).ne').mul continuousAt_const
    · exact ((Real.continuous_sqrt.continuousAt.comp
          (Real.continuous_cos.continuousAt.comp (continuousAt_const.mul hps))).mul
        (Real.continuous_cos.continuousAt.comp hps)).mul continuousAt_const
  have hev_nhds := (hcont_K1.eventually (Iio_mem_nhds (by linarith :
        helixShootH θ₁ (Real.arccos (K0 / Real.sin θ₁)) <
          helixShootH θ₁ (Real.arccos (K0 / Real.sin θ₁)) / 2))).and
      (hcont_K2.eventually (Ioi_mem_nhds (by linarith :
        helixShootH θ₂ (Real.arccos (K0 / Real.sin θ₂)) / 2 <
          helixShootH θ₂ (Real.arccos (K0 / Real.sin θ₂)))))
  rw [Metric.eventually_nhds_iff] at hev_nhds
  obtain ⟨r, hr_pos, hr⟩ := hev_nhds
  let d := min (min (r / 2) (K0 / 2)) (min ((1 - K0) / 2)
    (min ((K0 - (√2)⁻¹ * Real.sin θ₁) / 2) ((Real.sin θ₂ - K0) / 2)))
  have hd_pos : 0 < d := by
    have h1 : 0 < K0 - (√2)⁻¹ * Real.sin θ₁ := by
      have := (lt_div_iff₀ hsin1_pos).mp hlow1; linarith
    have h2 : 0 < Real.sin θ₂ - K0 := by
      have := (div_lt_one hsin2_pos).mp hhi2; linarith
    exact lt_min (lt_min (by positivity) (by positivity))
      (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  let K₁ := K0 - d
  let K₂ := K0 + d
  let η := min (min (-(helixShootH θ₁ (Real.arccos (K0 / Real.sin θ₁))) / 2)
      (helixShootH θ₂ (Real.arccos (K0 / Real.sin θ₂)) / 2)) d
  have hη_pos : 0 < η := lt_min (lt_min (by linarith) (by linarith)) hd_pos
  have hd_K0 : d ≤ K0 / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hd_1K0 : d ≤ (1 - K0) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hη_d : η ≤ d := min_le_right _ _
  refine ⟨θ₁, θ₂, K₁, K₂, η, hθ1_ge, hθ1_lt2, by linarith [hθ2_lt, hθ_end_lt],
    by dsimp [K₁]; linarith, by dsimp [K₁]; linarith,
    by dsimp [K₂]; linarith, by dsimp [K₂]; linarith,
    hη_pos, ?_, ?_, ?_,
    by dsimp [K₁]; linarith,
    by dsimp [K₂]; linarith⟩
  · intro θ hθ K hK
    have hθ_pi : θ ≤ Real.pi := by linarith [hθ.2, hθ2_lt, hθ_end_lt]
    have hsin_θ_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hθ1_ge, hθ.1])
        (by linarith [hθ.2, hθ2_lt, hθ_end_lt])
    have hsin_le1 : Real.sin θ ≤ Real.sin θ₁ :=
      sin_strictAntiOn_pi_div_two_pi.antitoneOn
        ⟨by linarith [hθ1_ge], by linarith [hθ2_lt, hθ_end_lt]⟩
        ⟨by linarith [hθ1_ge, hθ.1], hθ_pi⟩ hθ.1
    have hsin_ge2 : Real.sin θ₂ ≤ Real.sin θ :=
      sin_strictAntiOn_pi_div_two_pi.antitoneOn ⟨by linarith [hθ1_ge, hθ.1], hθ_pi⟩
        ⟨by linarith [hθ1_ge, hθ1_lt2], by linarith [hθ2_lt, hθ_end_lt]⟩ hθ.2
    have hd_a : d ≤ (K0 - (√2)⁻¹ * Real.sin θ₁) / 2 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hd_b : d ≤ (Real.sin θ₂ - K0) / 2 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    constructor
    · rw [lt_div_iff₀ hsin_θ_pos]
      have : (√2)⁻¹ * Real.sin θ ≤ (√2)⁻¹ * Real.sin θ₁ :=
        mul_le_mul_of_nonneg_left hsin_le1 (by positivity)
      linarith [hK.1]
    · rw [div_lt_one hsin_θ_pos]
      linarith [hK.2]
  · intro K hK
    have hdist : dist K K0 < r := by
      rw [Real.dist_eq]
      have hd_r : d ≤ r / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
      rw [abs_lt]; constructor <;> linarith [hK.1, hK.2]
    have hη_le : η ≤ -(helixShootH θ₁ (Real.arccos (K0 / Real.sin θ₁))) / 2 :=
      le_trans (min_le_left _ _) (min_le_left _ _)
    linarith [(hr hdist).1]
  · intro K hK
    have hdist : dist K K0 < r := by
      rw [Real.dist_eq]
      have hd_r : d ≤ r / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
      rw [abs_lt]; constructor <;> linarith [hK.1, hK.2]
    have hη_le : η ≤ helixShootH θ₂ (Real.arccos (K0 / Real.sin θ₂)) / 2 :=
      le_trans (min_le_left _ _) (min_le_right _ _)
    linarith [(hr hdist).2]

private lemma continuous_shootH_and_shootK_of_parametric {P : Type*} [TopologicalSpace P]
    [LocallyCompactSpace P] [FirstCountableTopology P]
    {κ : P → ℝ} (hκ : Continuous κ) (hκ_pos : ∀ p, 0 < κ p)
    {v : P → ℝ → ℝ} (hv : Continuous (Function.uncurry v)) (hne : ∀ p t, v p t ≠ 0) :
    Continuous (fun p ↦
      let c := modifiedFrenetCurve (κ p) (v p) (Real.pi / 2) 0 stdFrame3
      let X := modifiedFrenetFrame (κ p) (v p) (Real.pi / 2) stdFrame3
      tripleProduct3 (c Real.pi + (2 * κ p)⁻¹ • X Real.pi 1)
        (stdFrame3 1) ((√2)⁻¹ • (X Real.pi 0 - X Real.pi 2))) ∧
    Continuous (fun p ↦
      let X := modifiedFrenetFrame (κ p) (v p) (Real.pi / 2) stdFrame3
      ⟪stdFrame3 1, (√2)⁻¹ • (X Real.pi 0 - X Real.pi 2)⟫) := by
  have hX := continuous_parametric_modifiedFrenetFrame_at hκ hv hne (Real.pi / 2) Real.pi stdFrame3
  have hc := continuous_parametric_modifiedFrenetCurve hκ hv hne (Real.pi / 2) Real.pi 0 stdFrame3
  have hcross_std : Continuous (cross3 (stdFrame3 1)) := by
    have hlip : ∀ x y : ℝ³, dist (cross3 (stdFrame3 1) x) (cross3 (stdFrame3 1) y) ≤
        ((1 : NNReal) : ℝ) * dist x y := fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← cross3_sub_right, NNReal.coe_one, one_mul]
      have hle := norm_cross3_le (stdFrame3 1) (x - y)
      rwa [isRightHandedFrame3_stdFrame3.norm_n, one_mul] at hle
    exact (LipschitzWith.of_dist_le_mul hlip).continuous
  have hw : Continuous fun p ↦
      (√2)⁻¹ • (modifiedFrenetFrame (κ p) (v p) (Real.pi / 2) stdFrame3 Real.pi 0 -
        modifiedFrenetFrame (κ p) (v p) (Real.pi / 2) stdFrame3 Real.pi 2) :=
    (((continuous_apply 0).comp hX).sub ((continuous_apply 2).comp hX)).const_smul (√2)⁻¹
  have hm : Continuous fun p ↦
      modifiedFrenetCurve (κ p) (v p) (Real.pi / 2) 0 stdFrame3 Real.pi +
      (2 * κ p)⁻¹ • modifiedFrenetFrame (κ p) (v p) (Real.pi / 2) stdFrame3 Real.pi 1 :=
    hc.add (((hκ.const_mul (2 : ℝ)).inv₀ fun p ↦ (mul_pos two_pos (hκ_pos p)).ne').smul
      ((continuous_apply 1).comp hX))
  have hH : Continuous fun p ↦
      tripleProduct3 (modifiedFrenetCurve (κ p) (v p) (Real.pi / 2) 0 stdFrame3 Real.pi +
        (2 * κ p)⁻¹ • modifiedFrenetFrame (κ p) (v p) (Real.pi / 2) stdFrame3 Real.pi 1)
        (stdFrame3 1) ((√2)⁻¹ • (modifiedFrenetFrame (κ p) (v p) (Real.pi / 2) stdFrame3
          Real.pi 0 - modifiedFrenetFrame (κ p) (v p) (Real.pi / 2) stdFrame3 Real.pi 2)) := by
    simpa only [tripleProduct3_def, Function.comp_def] using hm.inner (hcross_std.comp hw)
  have hK : Continuous fun p ↦
      ⟪stdFrame3 1, (√2)⁻¹ • (modifiedFrenetFrame (κ p) (v p) (Real.pi / 2) stdFrame3 Real.pi 0 -
        modifiedFrenetFrame (κ p) (v p) (Real.pi / 2) stdFrame3 Real.pi 2)⟫ :=
    (continuous_const (y := stdFrame3 1)).inner hw
  exact ⟨hH, hK⟩

private lemma continuous_shootH_and_shootK_of_continuous {ε : ℝ} (hε : 0 < ε)
    {θ ψ : (Fin 2 → ℝ) → ℝ} (hθ : Continuous θ) (hψ : Continuous ψ)
    (hθ_pos : ∀ y, 0 < θ y) (hψ_mem : ∀ y, 0 < ψ y ∧ ψ y < Real.pi / 4) :
    Continuous (fun y ↦ shootH ε (θ y) (ψ y)) ∧
      Continuous (fun y ↦ shootK ε (θ y) (ψ y)) := by
  have hκ_cont : Continuous fun y ↦ helixKappa (θ y) (ψ y) := by
    have hfun : (fun y ↦ helixKappa (θ y) (ψ y)) = fun y ↦ (2 * θ y / Real.pi) *
        √(Real.sin (Real.pi / 4 + ψ y) * Real.cos (Real.pi / 4 + ψ y)) := by
      ext y; rw [helixKappa_def, helixOmega_def, helixGamma_def]
    rw [hfun]
    have hs := Real.continuous_sin.comp (hψ.const_add (Real.pi / 4))
    have hc := Real.continuous_cos.comp (hψ.const_add (Real.pi / 4))
    exact ((hθ.const_mul (2 : ℝ)).div_const Real.pi).mul (hs.mul hc).sqrt
  have hlam_cont : Continuous fun y ↦ helixLam (ψ y) := by
    have hfun : (fun y ↦ helixLam (ψ y)) =
        fun y ↦ √(Real.sin (Real.pi / 4 + ψ y) / Real.cos (Real.pi / 4 + ψ y)) := by
      ext y; rw [helixLam_def, helixGamma_def]
    rw [hfun]
    have hs := Real.continuous_sin.comp (hψ.const_add (Real.pi / 4))
    have hc := Real.continuous_cos.comp (hψ.const_add (Real.pi / 4))
    exact (hs.div hc fun y ↦ (cos_helixGamma_pos (hψ_mem y).1 (hψ_mem y).2).ne').sqrt
  have hlam_pos : ∀ y, 0 < helixLam (ψ y) := fun y ↦
    lt_trans zero_lt_one (one_lt_helixLam (hψ_mem y).1 (hψ_mem y).2)
  have hv_cont : Continuous (Function.uncurry fun y t ↦
      smoothedExpVelocity ε (helixLam (ψ y)) t) := by
    have hfun : (Function.uncurry fun y t ↦ smoothedExpVelocity ε (helixLam (ψ y)) t) =
        fun p : (Fin 2 → ℝ) × ℝ ↦
          Real.exp (Real.log (helixLam (ψ p.1)) * Real.sin p.2 /
            √(ε ^ 2 + Real.sin p.2 ^ 2)) := by
      ext p; exact smoothedExpVelocity_def ε (helixLam (ψ p.1)) p.2
    rw [hfun]
    have hlog : Continuous fun p : (Fin 2 → ℝ) × ℝ ↦ Real.log (helixLam (ψ p.1)) :=
      (hlam_cont.comp continuous_fst).log fun p ↦ (hlam_pos p.1).ne'
    have hsin : Continuous fun p : (Fin 2 → ℝ) × ℝ ↦ Real.sin p.2 :=
      Real.continuous_sin.comp continuous_snd
    have hden : Continuous fun p : (Fin 2 → ℝ) × ℝ ↦ √(ε ^ 2 + Real.sin p.2 ^ 2) :=
      ((hsin.pow 2).const_add (ε ^ 2)).sqrt
    exact Real.continuous_exp.comp
      ((hlog.mul hsin).div hden fun p ↦ (Real.sqrt_pos.mpr (by positivity)).ne')
  have hne : ∀ y t, smoothedExpVelocity ε (helixLam (ψ y)) t ≠ 0 := fun y t ↦
    ((isAutoevoluteVelocity_smoothedExpVelocity hε (hlam_pos y)).pos t).ne'
  have hκ_pos : ∀ y, 0 < helixKappa (θ y) (ψ y) := fun y ↦
    helixKappa_pos (hθ_pos y) (hψ_mem y).1 (hψ_mem y).2
  exact continuous_shootH_and_shootK_of_parametric hκ_cont hκ_pos hv_cont hne

private lemma continuousOn_shoot_unitCube {θ₁ θ₂ K₁ K₂ : ℝ} (hθ1 : Real.pi / 2 ≤ θ₁)
    (hθ12 : θ₁ ≤ θ₂) (hθ2 : θ₂ < Real.pi) (hK12 : K₁ ≤ K₂)
    (hbox : ∀ θ ∈ Icc θ₁ θ₂, ∀ K ∈ Icc K₁ K₂, (√2)⁻¹ < K / Real.sin θ ∧ K / Real.sin θ < 1)
    (ε K0 : ℝ) (hε : 0 < ε) :
    let θ_of : (Fin 2 → ℝ) → ℝ := fun y ↦ ((1 - y 0) * θ₁ + (1 + y 0) * θ₂) / 2
    let K_of : (Fin 2 → ℝ) → ℝ := fun y ↦ ((1 - y 1) * K₁ + (1 + y 1) * K₂) / 2
    let ψ_of : (Fin 2 → ℝ) → ℝ := fun y ↦ Real.arccos (K_of y / Real.sin (θ_of y))
    ContinuousOn (fun y (i : Fin 2) ↦ if i = 0 then shootH ε (θ_of y) (ψ_of y)
      else shootK ε (θ_of y) (ψ_of y) - K0) (unitCube 2) := by
  intro θ_of K_of ψ_of
  let θ_cl : (Fin 2 → ℝ) → ℝ := fun y ↦ max θ₁ (min θ₂ (θ_of y))
  let K_cl : (Fin 2 → ℝ) → ℝ := fun y ↦ max K₁ (min K₂ (K_of y))
  let ψ_cl : (Fin 2 → ℝ) → ℝ := fun y ↦ Real.arccos (K_cl y / Real.sin (θ_cl y))
  have hθ_cl_mem : ∀ y, θ_cl y ∈ Icc θ₁ θ₂ := fun y ↦
    ⟨le_max_left _ _, max_le hθ12 (min_le_left _ _)⟩
  have hK_cl_mem : ∀ y, K_cl y ∈ Icc K₁ K₂ := fun y ↦
    ⟨le_max_left _ _, max_le hK12 (min_le_left _ _)⟩
  have hsin_cl_pos : ∀ y, 0 < Real.sin (θ_cl y) := fun y ↦
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hθ1, (hθ_cl_mem y).1])
      (by linarith [(hθ_cl_mem y).2, hθ2])
  have hψ_cl_mem : ∀ y, 0 < ψ_cl y ∧ ψ_cl y < Real.pi / 4 := fun y ↦ by
    have hb := hbox (θ_cl y) (hθ_cl_mem y) (K_cl y) (hK_cl_mem y)
    exact arccos_mem_Ioo_pi_div_four hb.1 hb.2
  have hθ_cl_cont : Continuous θ_cl := by fun_prop
  have hK_cl_cont : Continuous K_cl := by fun_prop
  have hψ_cl_cont : Continuous ψ_cl :=
    Real.continuous_arccos.comp (hK_cl_cont.div (Real.continuous_sin.comp hθ_cl_cont)
      fun y ↦ (hsin_cl_pos y).ne')
  obtain ⟨hH_cl, hK_cl0⟩ := continuous_shootH_and_shootK_of_continuous hε hθ_cl_cont hψ_cl_cont
    (fun y ↦ by linarith [Real.pi_pos, hθ1, (hθ_cl_mem y).1]) hψ_cl_mem
  have hK_cl : Continuous fun y ↦ shootK ε (θ_cl y) (ψ_cl y) - K0 := hK_cl0.sub continuous_const
  have hF_cl : Continuous fun y (i : Fin 2) ↦
      if i = 0 then shootH ε (θ_cl y) (ψ_cl y) else shootK ε (θ_cl y) (ψ_cl y) - K0 :=
    continuous_pi fun i ↦ by by_cases hi : i = 0 <;> simp [hi, hH_cl, hK_cl]
  refine hF_cl.continuousOn.congr fun y hy ↦ ?_
  have hy0 := (mem_unitCube.mp hy) 0
  have hy1 := (mem_unitCube.mp hy) 1
  have hθ_eq : θ_cl y = θ_of y := by
    dsimp [θ_cl, θ_of]
    rw [min_eq_right (by nlinarith), max_eq_right (by nlinarith)]
  have hK_eq : K_cl y = K_of y := by
    dsimp [K_cl, K_of]
    rw [min_eq_right (by nlinarith), max_eq_right (by nlinarith)]
  have hψ_eq : ψ_cl y = ψ_of y := by dsimp [ψ_cl, ψ_of]; rw [hθ_eq, hK_eq]
  ext i
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte, hθ_eq, hψ_eq]
  · simp only [hi, ↓reduceIte, hθ_eq, hψ_eq]

/-- **Main universal existence theorem for any target angle cosine $K_0 \in (0, 1)$**:
there exist curvature $\kappa > 0$ and a smoothed exponential autoevolute velocity
`v = smoothedExpVelocity ε lam` (`IsAutoevoluteVelocity v`) such that the modified Frenet curve
with initial `stdFrame3` at $t_0 = \pi / 2$ has coplanar symmetry normals and
$\langle N_0, e_\pi \rangle = K_0$. -/
theorem exists_coplanar_and_quarter_angle_eq {K0 : ℝ} (hK0_pos : 0 < K0) (hK0_lt : K0 < 1) :
    ∃ (κ ε lam : ℝ) (_ : 0 < κ) (_ : 0 < ε) (_ : 1 < lam),
      let v := smoothedExpVelocity ε lam
      let c := modifiedFrenetCurve κ v (Real.pi / 2) 0 stdFrame3
      let X := modifiedFrenetFrame κ v (Real.pi / 2) stdFrame3
      tripleProduct3 (midpointCurve c Real.pi - midpointCurve c (Real.pi / 2))
        (X (Real.pi / 2) 1) ((√2)⁻¹ • (X Real.pi 0 - X Real.pi 2)) = 0 ∧
      ⟪X (Real.pi / 2) 1, (√2)⁻¹ • (X Real.pi 0 - X Real.pi 2)⟫ = K0 := by
  obtain ⟨θ₁, θ₂, K₁, K₂, η, hθ1_ge, hθ1_lt2, hθ2_lt, _, _, _, _,
    hη_pos, hbox, hH1_bound, hH2_bound, hη_K1, hη_K2⟩ := exists_helixShoot_box hK0_pos hK0_lt
  let θ_of : (Fin 2 → ℝ) → ℝ := fun y ↦ ((1 - y 0) * θ₁ + (1 + y 0) * θ₂) / 2
  let K_of : (Fin 2 → ℝ) → ℝ := fun y ↦ ((1 - y 1) * K₁ + (1 + y 1) * K₂) / 2
  let ψ_of : (Fin 2 → ℝ) → ℝ := fun y ↦ Real.arccos (K_of y / Real.sin (θ_of y))
  have hθ_mem : ∀ y ∈ unitCube 2, θ_of y ∈ Icc θ₁ θ₂ := fun y hy ↦ by
    have hy0 := (mem_unitCube.mp hy) 0
    dsimp [θ_of]
    constructor <;> nlinarith
  have hK_mem : ∀ y ∈ unitCube 2, K_of y ∈ Icc K₁ K₂ := fun y hy ↦ by
    have hy1 := (mem_unitCube.mp hy) 1
    dsimp [K_of]
    constructor <;> nlinarith
  have hsin_pos : ∀ y ∈ unitCube 2, 0 < Real.sin (θ_of y) := fun y hy ↦
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hθ1_ge, (hθ_mem y hy).1])
      (by linarith [(hθ_mem y hy).2, hθ2_lt])
  have hψ_mem : ∀ y ∈ unitCube 2, 0 < ψ_of y ∧ ψ_of y < Real.pi / 4 := fun y hy ↦ by
    have hb := hbox (θ_of y) (hθ_mem y hy) (K_of y) (hK_mem y hy)
    exact arccos_mem_Ioo_pi_div_four hb.1 hb.2
  have hθ_cont : Continuous θ_of := by fun_prop
  have hK_cont : Continuous K_of := by fun_prop
  have hψ_cont : ContinuousOn ψ_of (unitCube 2) := by
    refine Real.continuous_arccos.comp_continuousOn ?_
    exact hK_cont.continuousOn.div (Real.continuous_sin.comp hθ_cont).continuousOn
      fun y hy ↦ (hsin_pos y hy).ne'
  have hκ_cont : ContinuousOn (fun y ↦ helixKappa (θ_of y) (ψ_of y)) (unitCube 2) := by
    have hfun : (fun y ↦ helixKappa (θ_of y) (ψ_of y)) =
        fun y ↦ (2 * θ_of y / Real.pi) *
          √(Real.sin (Real.pi / 4 + ψ_of y) * Real.cos (Real.pi / 4 + ψ_of y)) := by
      ext y; rw [helixKappa_def, helixOmega_def, helixGamma_def]
    rw [hfun]
    have hs := (Real.continuous_sin.comp_continuousOn (hψ_cont.const_add (Real.pi / 4)))
    have hc := (Real.continuous_cos.comp_continuousOn (hψ_cont.const_add (Real.pi / 4)))
    exact ((hθ_cont.continuousOn.const_mul (2 : ℝ)).div_const Real.pi).mul (hs.mul hc).sqrt
  have hlam_cont : ContinuousOn (fun y ↦ helixLam (ψ_of y)) (unitCube 2) := by
    have hfun : (fun y ↦ helixLam (ψ_of y)) =
        fun y ↦ √(Real.sin (Real.pi / 4 + ψ_of y) / Real.cos (Real.pi / 4 + ψ_of y)) := by
      ext y; rw [helixLam_def, helixGamma_def]
    rw [hfun]
    have hs := (Real.continuous_sin.comp_continuousOn (hψ_cont.const_add (Real.pi / 4)))
    have hc := (Real.continuous_cos.comp_continuousOn (hψ_cont.const_add (Real.pi / 4)))
    refine (hs.div hc fun y hy ↦ ?_).sqrt
    exact (cos_helixGamma_pos (hψ_mem y hy).1 (hψ_mem y hy).2).ne'
  have hcomp_uc := isCompact_unitCube 2
  have hne_uc : (unitCube 2).Nonempty := unitCube_nonempty 2
  obtain ⟨y_κ, hy_κ, hy_κ_min⟩ := hcomp_uc.exists_isMinOn hne_uc hκ_cont
  obtain ⟨y_lam, hy_lam, hy_lam_max⟩ := hcomp_uc.exists_isMaxOn hne_uc hlam_cont
  let κ_min := helixKappa (θ_of y_κ) (ψ_of y_κ)
  let lam_max := helixLam (ψ_of y_lam)
  have hκ_min_pos : 0 < κ_min :=
    helixKappa_pos (by linarith [Real.pi_pos, hθ1_ge, (hθ_mem y_κ hy_κ).1])
      (hψ_mem y_κ hy_κ).1 (hψ_mem y_κ hy_κ).2
  have hlam_max_pos : 1 < lam_max :=
    one_lt_helixLam (hψ_mem y_lam hy_lam).1 (hψ_mem y_lam hy_lam).2
  let C₂ : ℝ := 2 * lam_max + 2
  let M₂ : ℝ := lam_max + 2 * lam_max
  let A_κ := (2 * κ_min)⁻¹
  let B_κ := lam_max * (Real.pi / 2) + (2 * κ_min)⁻¹
  let K_err : ℝ := max 2 ((Real.pi / 2) * lam_max + A_κ + 2 * B_κ)
  let η₁ : ℝ := η / (4 * K_err + 1)
  have hη1_pos : 0 < η₁ := div_pos hη_pos (by
    have : 0 ≤ K_err := le_trans zero_le_two (le_max_left _ _); positivity)
  let σ : ℝ := min (Real.pi / 4) (min (η / (4 * M₂ + 1)) (η₁ ^ 2 / (16 * C₂ + 1)))
  have hσ0 : 0 < σ := by positivity
  have hσ_pi4 : σ ≤ Real.pi / 4 := min_le_left _ _
  have hsinσ_pos : 0 < Real.sin σ := Real.sin_pos_of_pos_of_lt_pi hσ0 (by linarith [Real.pi_pos])
  let δ_target : ℝ := min (η / (4 * (Real.pi / 2) + 1)) (η₁ ^ 2 / (16 * Real.pi + 1))
  let ε : ℝ := (Real.sin σ / lam_max ^ 2) * δ_target
  have hε : 0 < ε := by positivity
  let F : (Fin 2 → ℝ) → Fin 2 → ℝ := fun y i ↦
    if i = 0 then shootH ε (θ_of y) (ψ_of y) else shootK ε (θ_of y) (ψ_of y) - K0
  have hF_cont : ContinuousOn F (unitCube 2) :=
    continuousOn_shoot_unitCube hθ1_ge hθ1_lt2.le hθ2_lt (by linarith [hη_pos, hη_K1, hη_K2])
      hbox ε K0 hε
  have herr : ∀ y ∈ unitCube 2,
      |shootK ε (θ_of y) (ψ_of y) - helixShootK (θ_of y) (ψ_of y)| < η ∧
      |shootH ε (θ_of y) (ψ_of y) - helixShootH (θ_of y) (ψ_of y)| < η := by
    intro y hy
    have hκ_le : κ_min ≤ helixKappa (θ_of y) (ψ_of y) := hy_κ_min hy
    have hlam_le : helixLam (ψ_of y) ≤ lam_max := hy_lam_max hy
    have hb := abs_shoot_sub_helixShoot_le hε hσ0 hσ_pi4
      (by linarith [Real.pi_pos, hθ1_ge, (hθ_mem y hy).1]) (by linarith [(hθ_mem y hy).2, hθ2_lt])
      (hψ_mem y hy).1 (hψ_mem y hy).2 hκ_min_pos hκ_le hlam_le
    dsimp only at hb
    set δ : ℝ := lam_max ^ 2 * ε / Real.sin σ
    set C₁ : ℝ := 2 * (1 + 1) * δ
    set E_F : ℝ := √(2 * (C₁ * Real.pi + 2 * C₂ * σ))
    set M₁ : ℝ := δ + lam_max * E_F
    set E_c : ℝ := M₁ * (Real.pi / 2) + M₂ * σ
    have hδ_eq : δ = δ_target := by
      dsimp [δ, ε]
      have hlam_ne : lam_max ^ 2 ≠ 0 := by positivity
      have hsin_ne : Real.sin σ ≠ 0 := hsinσ_pos.ne'
      field_simp [hlam_ne, hsin_ne]
    have hδ_lt : δ * (Real.pi / 2) < η / 4 := by
      rw [hδ_eq]
      have h1 : δ_target ≤ η / (4 * (Real.pi / 2) + 1) := min_le_left _ _
      calc
        δ_target * (Real.pi / 2) ≤ (η / (4 * (Real.pi / 2) + 1)) * (Real.pi / 2) := by gcongr
        _ < η / 4 := by
            rw [mul_comm, ← mul_div_assoc]
            have hpos_d : 0 < 4 * (Real.pi / 2) + 1 := by positivity
            rw [div_lt_div_iff₀ hpos_d (by norm_num)]
            linarith [Real.pi_pos, hη_pos]
    have hM2_lt : M₂ * σ < η / 4 := by
      have h1 : σ ≤ η / (4 * M₂ + 1) := le_trans (min_le_right _ _) (min_le_left _ _)
      calc
        M₂ * σ ≤ M₂ * (η / (4 * M₂ + 1)) := by gcongr
        _ < η / 4 := by
            have hpos_d : 0 < 4 * M₂ + 1 := by positivity
            rw [mul_div_assoc', div_lt_div_iff₀ hpos_d (by norm_num)]
            linarith [hη_pos]
    have hEF_lt : E_F < η₁ := by
      have h1 : δ * (8 * Real.pi) ≤ η₁ ^ 2 / 2 := by
        rw [hδ_eq]
        have hd2 : δ_target ≤ η₁ ^ 2 / (16 * Real.pi + 1) := min_le_right _ _
        calc
          δ_target * (8 * Real.pi) ≤ (η₁ ^ 2 / (16 * Real.pi + 1)) * (8 * Real.pi) := by gcongr
          _ ≤ η₁ ^ 2 / 2 := by
              have hpos_d : 0 < 16 * Real.pi + 1 := by positivity
              rw [div_mul_eq_mul_div, div_le_div_iff₀ hpos_d two_pos]
              nlinarith [sq_nonneg η₁, Real.pi_pos]
      have h2 : 4 * C₂ * σ ≤ η₁ ^ 2 / 4 := by
        have hs2 : σ ≤ η₁ ^ 2 / (16 * C₂ + 1) :=
          le_trans (min_le_right _ _) (min_le_right _ _)
        calc
          4 * C₂ * σ ≤ 4 * C₂ * (η₁ ^ 2 / (16 * C₂ + 1)) := by gcongr
          _ ≤ η₁ ^ 2 / 4 := by
              have hpos_d : 0 < 16 * C₂ + 1 := by positivity
              rw [mul_div_assoc', div_le_div_iff₀ hpos_d (by norm_num)]
              nlinarith [sq_nonneg η₁]
      have harg_lt : 2 * (C₁ * Real.pi + 2 * C₂ * σ) < η₁ ^ 2 := by
        have heq : 2 * (C₁ * Real.pi + 2 * C₂ * σ) = δ * (8 * Real.pi) + 4 * C₂ * σ := by
          dsimp [C₁]; ring
        rw [heq]
        linarith [sq_pos_of_pos hη1_pos]
      rw [← Real.sqrt_sq hη1_pos.le]
      exact Real.sqrt_lt_sqrt (by positivity) harg_lt
    have hEF_nn : 0 ≤ E_F := Real.sqrt_nonneg _
    have hK_lt : 2 * E_F < η := by
      have h1 : 2 ≤ K_err := le_max_left _ _
      calc
        2 * E_F ≤ K_err * E_F := mul_le_mul_of_nonneg_right h1 hEF_nn
        _ < K_err * η₁ := mul_lt_mul_of_pos_left hEF_lt (by linarith [h1])
        _ < η := by
            dsimp [η₁]
            have hpos_d : 0 < 4 * K_err + 1 := by linarith [h1]
            rw [mul_div_assoc', div_lt_iff₀ hpos_d]
            nlinarith [hη_pos]
    have hH_lt : (E_c + A_κ * E_F) + B_κ * (2 * E_F) < η := by
      have hlin : (E_c + A_κ * E_F) + B_κ * (2 * E_F) =
          δ * (Real.pi / 2) + M₂ * σ +
            ((Real.pi / 2) * lam_max + A_κ + 2 * B_κ) * E_F := by
        dsimp [E_c, M₁]; ring
      rw [hlin]
      have hK2 : (Real.pi / 2) * lam_max + A_κ + 2 * B_κ ≤ K_err := le_max_right _ _
      have h3 : ((Real.pi / 2) * lam_max + A_κ + 2 * B_κ) * E_F < η / 4 := by
        have hKerr_pos : 0 < K_err := lt_of_lt_of_le (by norm_num) (le_max_left 2 _)
        calc
          ((Real.pi / 2) * lam_max + A_κ + 2 * B_κ) * E_F ≤ K_err * E_F :=
            mul_le_mul_of_nonneg_right hK2 hEF_nn
          _ < K_err * η₁ := mul_lt_mul_of_pos_left hEF_lt hKerr_pos
          _ < η / 4 := by
              dsimp [η₁]
              have hpos_d : 0 < 4 * K_err + 1 := by linarith
              rw [mul_div_assoc', div_lt_div_iff₀ hpos_d (by norm_num)]
              nlinarith [hη_pos]
      linarith
    exact ⟨hb.1.trans_lt hK_lt, hb.2.trans_lt hH_lt⟩
  obtain ⟨yStar, hyStar, hF_zero⟩ := exists_zero_poincare_miranda_unitCube hF_cont
    (fun y hy i hyi ↦ by
      by_cases hi : i = 0
      · subst hi; simp only [F, ↓reduceIte]
        have hθ_eq : θ_of y = θ₁ := by dsimp [θ_of]; rw [hyi]; ring
        have h1 := hH1_bound (K_of y) (hK_mem y hy)
        have h2 := (herr y hy).2
        rw [abs_sub_lt_iff] at h2
        dsimp [ψ_of] at h2 ⊢
        rw [hθ_eq] at h2 ⊢
        linarith
      · have hi1 : i = 1 := by omega
        subst hi1; simp only [F, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        have hK_eq : K_of y = K₁ := by dsimp [K_of]; rw [hyi]; ring
        have hcos_eq : helixShootK (θ_of y) (ψ_of y) = K₁ := by
          have hb := hbox (θ_of y) (hθ_mem y hy) (K_of y) (hK_mem y hy)
          rw [helixShootK_def]
          dsimp [ψ_of]
          rw [Real.cos_arccos (by linarith [hb.1, inv_nonneg.mpr (Real.sqrt_nonneg 2)]) hb.2.le,
            div_mul_cancel₀ _ (hsin_pos y hy).ne', hK_eq]
        have h2 := (herr y hy).1
        rw [abs_sub_lt_iff, hcos_eq] at h2
        linarith)
    (fun y hy i hyi ↦ by
      by_cases hi : i = 0
      · subst hi; simp only [F, ↓reduceIte]
        have hθ_eq : θ_of y = θ₂ := by dsimp [θ_of]; rw [hyi]; ring
        have h1 := hH2_bound (K_of y) (hK_mem y hy)
        have h2 := (herr y hy).2
        rw [abs_sub_lt_iff] at h2
        dsimp [ψ_of] at h2 ⊢
        rw [hθ_eq] at h2 ⊢
        linarith
      · have hi1 : i = 1 := by omega
        subst hi1; simp only [F, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        have hK_eq : K_of y = K₂ := by dsimp [K_of]; rw [hyi]; ring
        have hcos_eq : helixShootK (θ_of y) (ψ_of y) = K₂ := by
          have hb := hbox (θ_of y) (hθ_mem y hy) (K_of y) (hK_mem y hy)
          rw [helixShootK_def]
          dsimp [ψ_of]
          rw [Real.cos_arccos (by linarith [hb.1, inv_nonneg.mpr (Real.sqrt_nonneg 2)]) hb.2.le,
            div_mul_cancel₀ _ (hsin_pos y hy).ne', hK_eq]
        have h2 := (herr y hy).1
        rw [abs_sub_lt_iff, hcos_eq] at h2
        linarith)
  have hθstar_pos : 0 < θ_of yStar := by
    linarith [Real.pi_pos, hθ1_ge, (hθ_mem yStar hyStar).1]
  have hψstar := hψ_mem yStar hyStar
  have hκstar_pos : 0 < helixKappa (θ_of yStar) (ψ_of yStar) :=
    helixKappa_pos hθstar_pos hψstar.1 hψstar.2
  have hlamstar_gt1 : 1 < helixLam (ψ_of yStar) := one_lt_helixLam hψstar.1 hψstar.2
  have hH_zero : shootH ε (θ_of yStar) (ψ_of yStar) = 0 := by
    simpa [F] using congrFun hF_zero 0
  have hK_zero : shootK ε (θ_of yStar) (ψ_of yStar) = K0 := by
    have h1 := congrFun hF_zero 1
    simp only [F, Fin.isValue, Fin.reduceEq, ↓reduceIte, Pi.zero_apply] at h1
    linarith
  refine ⟨helixKappa (θ_of yStar) (ψ_of yStar), ε, helixLam (ψ_of yStar),
    hκstar_pos, hε, hlamstar_gt1,
    shootH_eq_zero_imp_coplanar hε hθstar_pos hψstar.1 hψstar.2 hH_zero, ?_⟩
  rw [shootK_eq_inner, hK_zero]

/-- **Headline Existence Theorem (all odd $n \ge 3$ and even $0 < k < n$, including $(3, 2)$
trefoils, $(5, 2)$, $(5, 4)$, etc.)**: for every odd $n \ge 3$ and even $0 < k < n$, there exist
curvature $\kappa > 0$ and a genuine $C^\infty$ autoevolute velocity $v$ (`IsAutoevoluteVelocity v`,
specifically `smoothedExpVelocity ε lam`) such that `modifiedFrenetCurve κ v (π / 2) 0 stdFrame3`
is a genuine non-planar, non-helical closed `IsCccAutoevolute` of period $2 n \pi$ with strictly
positive non-constant torsion satisfying $\tilde{c}(t + n \pi) = c(t)$ for all $t \in \mathbb{R}$.
-/
theorem exists_isCccAutoevolute_odd_even {n k : ℕ}
    (hn_odd : Odd n) (hn : 3 ≤ n) (hk_even : Even k) (hk_pos : 0 < k) (hkn : k < n) :
    ∃ (κ : ℝ) (v : ℝ → ℝ) (_ : 0 < κ) (_ : IsAutoevoluteVelocity v),
      let c := modifiedFrenetCurve κ v (Real.pi / 2) 0 stdFrame3
      IsCccAutoevolute c κ ∧
        Function.Periodic c (2 * (n : ℝ) * Real.pi) ∧
        (∀ t : ℝ, curveEvolute c (t + (n : ℝ) * Real.pi) = c t) ∧
        (∀ t : ℝ, 0 < frenetTorsion c t) ∧
        frenetTorsion c 0 ≠ frenetTorsion c (Real.pi / 2) := by
  let α : ℝ := (k : ℝ) * Real.pi / (2 * (n : ℝ))
  have hα_pos : 0 < α := div_pos (mul_pos (Nat.cast_pos.mpr hk_pos) Real.pi_pos) (by positivity)
  have hα_lt_pi2 : α < Real.pi / 2 := by
    dsimp [α]
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    have hk_lt : (k : ℝ) < n := by exact_mod_cast hkn
    nlinarith [Real.pi_pos]
  have hcos_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα_lt_pi2⟩
  have hcos_lt : Real.cos α < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hα_pos.le, by linarith [Real.pi_pos]⟩ hα_pos
  obtain ⟨κ, ε, lam, hκ_pos, hε_pos, hlam_gt1, hcopl, hang⟩ :=
    exists_coplanar_and_quarter_angle_eq hcos_pos hcos_lt
  have hv := isAutoevoluteVelocity_smoothedExpVelocity hε_pos (lt_trans zero_lt_one hlam_gt1)
  refine ⟨κ, smoothedExpVelocity ε lam, hκ_pos, hv, ?_⟩
  obtain ⟨hccc, hper, hevol⟩ := isCccAutoevolute_modifiedFrenetCurve_of_quarterSymmetry
    hκ_pos hv hn_odd hn hk_even hk_pos hkn (Real.pi / 2) 0 isRightHandedFrame3_stdFrame3
    hcopl hang
  refine ⟨hccc, hper, hevol, fun t ↦ ?_, fun htor ↦ ?_⟩
  · rw [frenetTorsion_modifiedFrenetCurve hκ_pos hv.contDiff_one hv.pos (Real.pi / 2) 0
      isRightHandedFrame3_stdFrame3]
    exact div_pos hκ_pos (sq_pos_of_pos (hv.pos t))
  · rw [frenetTorsion_modifiedFrenetCurve hκ_pos hv.contDiff_one hv.pos (Real.pi / 2) 0
        isRightHandedFrame3_stdFrame3,
      frenetTorsion_modifiedFrenetCurve hκ_pos hv.contDiff_one hv.pos (Real.pi / 2) 0
        isRightHandedFrame3_stdFrame3] at htor
    have hvsq : smoothedExpVelocity ε lam 0 ^ 2 = smoothedExpVelocity ε lam (Real.pi / 2) ^ 2 := by
      have h0 := (hv.pos 0).ne'
      have hp := (hv.pos (Real.pi / 2)).ne'
      have hκne := hκ_pos.ne'
      field_simp [h0, hp, hκne] at htor
      exact htor.symm
    have hveq : smoothedExpVelocity ε lam 0 = smoothedExpVelocity ε lam (Real.pi / 2) :=
      (sq_eq_sq₀ (hv.pos 0).le (hv.pos (Real.pi / 2)).le).mp hvsq
    exact smoothedExpVelocity_zero_ne_pi_div_two hε_pos hlam_gt1 hveq

end ExistenceMain

end Papers.arxiv_2102_00832
