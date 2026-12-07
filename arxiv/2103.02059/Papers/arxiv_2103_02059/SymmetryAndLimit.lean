module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Yalçın Kaya, "Observer Path Planning for
   Maximum Information", arXiv:2103.02059v2, https://arxiv.org/abs/2103.02059, DOI:
   https://doi.org/10.1080/02331934.2021.2011868. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02059.Optimality

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Switching Sign Transitions, `(P2)` Initial-Course Necessity, `(P3) → (P1)` Limit, and Symmetry

This module proves switching-time control transitions across sign changes of `λ_θ`, initial-course
optimality necessity for Problem `(P2)` at `t = 0`, convergence of the `(P3)` optimal Mayer value
to `(P1)` as the curvature bound `a → ∞`, and `x`-axis reflection symmetry of admissible and
optimal trajectories for `(P3)` and `(P1)` from C. Yalçın Kaya,
*Observer Path Planning for Maximum Information* (`arXiv:2103.02059v2`, Sections 2 and 3.2).

## Main declarations

* `Papers.arxiv_2103_02059.optimalControlP3_switch_of_sign_change`: sign-change switching
  transitions between `-v a` and `+v a`.
* `Papers.arxiv_2103_02059.optimalControlP2_initial_course_necessary`: initial-course necessity
  for Problem `(P2)` at `t = 0`.
* `Papers.arxiv_2103_02059.isAdmissibleP3_of_isAdmissibleP2_ge`,
  `Papers.arxiv_2103_02059.approx_P3_of_isAdmissibleP1`,
  `Papers.arxiv_2103_02059.tendsto_inf_mayerObjective_P3_atTop`,
  `Papers.arxiv_2103_02059.tendsto_inf_mayerObjective_P3_free_theta0_atTop`,
  `Papers.arxiv_2103_02059.tendsto_inf_mayerObjective_P3_atTop_of_lt_initial_range`: reduction
  of `(P3)` to `(P1)` as `a → ∞`.
* `Papers.arxiv_2103_02059.reflectXAxisStateP3`,
  `Papers.arxiv_2103_02059.reflectXAxisStateP1`,
  `Papers.arxiv_2103_02059.isAdmissibleP3_reflectXAxis`,
  `Papers.arxiv_2103_02059.isOptimalP3_reflectXAxis`,
  `Papers.arxiv_2103_02059.isAdmissibleP1_reflectXAxis`,
  `Papers.arxiv_2103_02059.isOptimalP1_reflectXAxis`: `x`-axis reflection symmetry.

## Source correspondence

* `bot6.tex`, Section 2 (Problem `(P2)` initial-course discussion
  and reduction of Problem `(P3)` to Problem `(P1)` when `θ(0)` is free and `a → ∞`):
  `optimalControlP2_initial_course_necessary`, `isAdmissibleP3_of_isAdmissibleP2_ge`,
  `approx_P3_of_isAdmissibleP1`, `tendsto_inf_mayerObjective_P3_atTop`,
  `tendsto_inf_mayerObjective_P3_free_theta0_atTop`,
  `tendsto_inf_mayerObjective_P3_atTop_of_lt_initial_range`.
* `bot6.tex`, Section 2.1 (switching-time sign transitions):
  `optimalControlP3_switch_of_sign_change`.
* `bot6.tex`, Section 3.2 (`x`-axis reflection symmetry):
  `reflectXAxisStateP3`, `reflectXAxisStateP1`, `isAdmissibleP3_reflectXAxis`,
  `isOptimalP3_reflectXAxis`, `isAdmissibleP1_reflectXAxis`, `isOptimalP1_reflectXAxis`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2103_02059

/-! ### Switching sign transitions, `(P2)` initial-course necessity, `(P3)` limit, and symmetry -/

section SwitchingLimitAndSymmetry

/-- Across a switching time `t₁` where the switching function `λ_θ` changes sign from positive on
`(r', t₁)` to negative on `(t₁, r'')` (or vice versa), an optimal control switches between `-v a`
and `+v a` almost everywhere on the respective intervals. -/
theorem optimalControlP3_switch_of_sign_change {tf v x0 y0 θ0 a : ℝ}
    {s : Fin 6 → W12Interval tf} {u : LinfInterval tf}
    (hopt : IsOptimalP3 tf v x0 y0 θ0 a s u) :
    ∃ lam : Fin 6 → W12Interval tf,
      IsAdjointP3 tf v s lam ∧
      ∀ {r' t₁ r'' : ℝ}, 0 ≤ r' → r' ≤ t₁ → t₁ ≤ r'' → r'' ≤ tf →
        ((∀ t ∈ Ioo r' t₁, 0 < w12VecRep hopt.1.1.1 lam t 2) ∧
          (∀ t ∈ Ioo t₁ r'', w12VecRep hopt.1.1.1 lam t 2 < 0) →
          (∀ᵐ t ∂volume.restrict (Ioo r' t₁), (u t : ℝ) = -v * a) ∧
            (∀ᵐ t ∂volume.restrict (Ioo t₁ r''), (u t : ℝ) = v * a)) ∧
        ((∀ t ∈ Ioo r' t₁, w12VecRep hopt.1.1.1 lam t 2 < 0) ∧
          (∀ t ∈ Ioo t₁ r'', 0 < w12VecRep hopt.1.1.1 lam t 2) →
          (∀ᵐ t ∂volume.restrict (Ioo r' t₁), (u t : ℝ) = v * a) ∧
            (∀ᵐ t ∂volume.restrict (Ioo t₁ r''), (u t : ℝ) = -v * a)) := by
  obtain ⟨lam, hadj, -, hae⟩ := optimalControlP3_of_switching hopt
  refine ⟨lam, hadj, fun {r' t₁ r''} hr' hrt htr hr'' ↦ ?_⟩
  have hsub1 : Ioo r' t₁ ⊆ Icc 0 tf := fun _ hx ↦
    ⟨hr'.trans hx.1.le, hx.2.le.trans (htr.trans hr'')⟩
  have hsub2 : Ioo t₁ r'' ⊆ Icc 0 tf := fun _ hx ↦
    ⟨(hr'.trans hrt).trans hx.1.le, hx.2.le.trans hr''⟩
  have hae1 := ae_mono (Measure.restrict_mono hsub1 le_rfl) hae
  have hae2 := ae_mono (Measure.restrict_mono hsub2 le_rfl) hae
  refine ⟨fun ⟨hpos, hneg⟩ ↦ ⟨?_, ?_⟩, fun ⟨hneg, hpos⟩ ↦ ⟨?_, ?_⟩⟩
  · filter_upwards [hae1, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    exact ht.2.1 (hpos t hmem)
  · filter_upwards [hae2, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    exact ht.1 (hneg t hmem)
  · filter_upwards [hae1, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    exact ht.1 (hneg t hmem)
  · filter_upwards [hae2, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    exact ht.2.1 (hpos t hmem)

/-- **Initial-course necessity for Problem `(P2)`**: if `(s, u)` is optimal for `(P2)` with
prescribed initial heading `θ0`, then there exist a `(P1)`-optimal pair `(st, θ)`, a continuous
representative `θc` on `[0, tf]` with `θc 0 = θ0` and `θ =ᵐ θc`, and a nonvanishing `(P1)`
adjoint `lamt` satisfying the exact minimizer and stationarity equations at `t = 0`:
`λ_x(0) cos θ0 + λ_y(0) sin θ0 = -√(λ_x(0)² + λ_y(0)²)` and
`λ_x(0) sin θ0 - λ_y(0) cos θ0 = 0`. -/
theorem optimalControlP2_initial_course_necessary {tf v x0 y0 θ0 : ℝ}
    {s : Fin 6 → W12Interval tf} {u : LinfInterval tf}
    (hopt : IsOptimalP2 tf v x0 y0 θ0 s u) :
    ∃ (st : Fin 5 → W12Interval tf) (θ : L2Interval tf) (θc : ℝ → ℝ)
      (lamt : Fin 5 → W12Interval tf),
      IsOptimalP1 tf v x0 y0 st θ ∧
      IsAdjointP1 tf v st lamt ∧
      ContinuousOn θc (Icc 0 tf) ∧
      θc 0 = θ0 ∧
      (θ =ᵐ[volume.restrict (Icc 0 tf)] θc) ∧
      let lx0 := w12VecRep hopt.1.1 lamt 0 0
      let ly0 := w12VecRep hopt.1.1 lamt 0 1
      lx0 * Real.cos θ0 + ly0 * Real.sin θ0 = -√(lx0 ^ 2 + ly0 ^ 2) ∧
      lx0 * Real.sin θ0 - ly0 * Real.cos θ0 = 0 := by
  obtain ⟨st, θ, θc, hst_opt, hθc_cont, hθ0, hθ_ae⟩ := exists_optimal_P1_of_optimal_P2 hopt
  obtain ⟨lamt, hadj, -, hae⟩ := optimalControlP1_minimizer_eq hst_opt
  have htf := hopt.1.1
  set rep := w12VecRep htf lamt
  have hrep_c := w12VecRep_continuousOn htf lamt
  have hlx_c : ContinuousOn (fun t ↦ rep t 0) (Icc 0 tf) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)).continuous.comp_continuousOn hrep_c
  have hly_c : ContinuousOn (fun t ↦ rep t 1) (Icc 0 tf) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 5)).continuous.comp_continuousOn hrep_c
  let φ₁ : ℝ → ℝ := fun t ↦
    rep t 0 * Real.cos (θc t) + rep t 1 * Real.sin (θc t) + √(rep t 0 ^ 2 + rep t 1 ^ 2)
  let φ₂ : ℝ → ℝ := fun t ↦
    rep t 0 * Real.sin (θc t) - rep t 1 * Real.cos (θc t)
  have hφ₁_c : ContinuousOn φ₁ (Icc 0 tf) :=
    ((hlx_c.mul (Real.continuous_cos.comp_continuousOn hθc_cont)).add
      (hly_c.mul (Real.continuous_sin.comp_continuousOn hθc_cont))).add
      (((hlx_c.pow 2).add (hly_c.pow 2)).sqrt)
  have hφ₂_c : ContinuousOn φ₂ (Icc 0 tf) :=
    (hlx_c.mul (Real.continuous_sin.comp_continuousOn hθc_cont)).sub
      (hly_c.mul (Real.continuous_cos.comp_continuousOn hθc_cont))
  have hφ₁_ae : ∀ᵐ t ∂volume.restrict (Icc 0 tf), φ₁ t = 0 := by
    filter_upwards [hae, hθ_ae] with t ht hθt
    dsimp only [φ₁]
    rw [← hθt]
    linarith [ht.1]
  have hφ₂_ae : ∀ᵐ t ∂volume.restrict (Icc 0 tf), φ₂ t = 0 := by
    filter_upwards [hae, hθ_ae] with t ht hθt
    dsimp only [φ₂]
    rw [← hθt]
    exact ht.2.1
  have h0_mem : (0 : ℝ) ∈ Icc 0 tf := left_mem_Icc.mpr htf.le
  have hφ₁0 := eq_zero_on_Icc_of_ae_eq_zero htf hφ₁_c hφ₁_ae 0 h0_mem
  have hφ₂0 := eq_zero_on_Icc_of_ae_eq_zero htf hφ₂_c hφ₂_ae 0 h0_mem
  dsimp only [φ₁, φ₂] at hφ₁0 hφ₂0
  rw [hθ0] at hφ₁0 hφ₂0
  refine ⟨st, θ, θc, lamt, hst_opt, hadj, hθc_cont, hθ0, hθ_ae, ?_, hφ₂0⟩
  linarith

/-- Any `(P2)`-admissible pair `(s, u)` is `(P3)`-admissible for every curvature bound
`a ≥ ‖u‖ / v`. -/
theorem isAdmissibleP3_of_isAdmissibleP2_ge {tf v x0 y0 θ0 a : ℝ}
    {s : Fin 6 → W12Interval tf} {u : LinfInterval tf}
    (hs : IsAdmissibleP2 tf v x0 y0 θ0 s u) (ha : ‖u‖ / v ≤ a) :
    IsAdmissibleP3 tf v x0 y0 θ0 a s u := by
  have hv := hs.2.1
  have ha0 : 0 ≤ a := le_trans (div_nonneg (norm_nonneg u) hv.le) ha
  refine ⟨hs, ha0, ?_⟩
  have h_ess : ∀ᵐ t ∂volume.restrict (Icc 0 tf), ‖u t‖ₑ ≤ eLpNormEssSup u _ :=
    ae_le_eLpNormEssSup
  have h_top : eLpNormEssSup (u : ℝ → ℝ) (volume.restrict (Icc 0 tf)) = ‖u‖ₑ := by
    rw [Lp.eNorm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable u)]
  filter_upwards [h_ess] with t ht
  rw [h_top, ← ofReal_norm, ← ofReal_norm,
    ENNReal.ofReal_le_ofReal_iff (norm_nonneg u)] at ht
  rw [Real.norm_eq_abs] at ht
  have hmul : ‖u‖ ≤ v * a := (div_le_iff₀' hv).mp ha
  exact ht.trans hmul

/-- **Reduction of `(P3)` to `(P1)` in the curvature-unbounded limit (`a → ∞`)**: every
`(P1)`-admissible pair `(st, θ)` can be approximated arbitrarily closely in Mayer objective by a
`(P3)`-admissible pair `(s, u)` for all sufficiently large curvature bounds `a ≥ a₀`. -/
theorem approx_P3_of_isAdmissibleP1 {tf v x0 y0 θ0 : ℝ} {st : Fin 5 → W12Interval tf}
    {θ : L2Interval tf} (h : IsAdmissibleP1 tf v x0 y0 st θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (a₀ : ℝ) (s : Fin 6 → W12Interval tf) (u : LinfInterval tf),
      0 ≤ a₀ ∧
      (∀ a : ℝ, a₀ ≤ a → IsAdmissibleP3 tf v x0 y0 θ0 a s u) ∧
      |mayerObjectiveP3 tf s - mayerObjectiveP1 tf st| < ε := by
  obtain ⟨s, u, hs2, hclose⟩ := approx_P2_of_isAdmissibleP1 (θ0 := θ0) h hε
  refine ⟨‖u‖ / v, s, u, div_nonneg (norm_nonneg u) hs2.2.1.le, ?_, hclose⟩
  intro a ha
  exact isAdmissibleP3_of_isAdmissibleP2_ge hs2 ha

/-- Convergence of the `(P3)` optimal Mayer infimum to the `(P1)` optimal Mayer infimum as
`a → ∞` whenever the `(P1)` objective set is nonempty and bounded below. -/
theorem tendsto_inf_mayerObjective_P3_atTop (tf v x0 y0 θ0 : ℝ)
    (hne1 :
      {r : ℝ | ∃ st θ, IsAdmissibleP1 tf v x0 y0 st θ ∧ r = mayerObjectiveP1 tf st}.Nonempty)
    (hbdd1 : BddBelow
      {r : ℝ | ∃ st θ, IsAdmissibleP1 tf v x0 y0 st θ ∧ r = mayerObjectiveP1 tf st}) :
    Tendsto
      (fun a : ℝ ↦
        sInf {r : ℝ | ∃ s u, IsAdmissibleP3 tf v x0 y0 θ0 a s u ∧ r = mayerObjectiveP3 tf s})
      atTop
      (𝓝 (sInf {r : ℝ | ∃ st θ,
        IsAdmissibleP1 tf v x0 y0 st θ ∧ r = mayerObjectiveP1 tf st})) := by
  set S1 : Set ℝ :=
    {r : ℝ | ∃ st θ, IsAdmissibleP1 tf v x0 y0 st θ ∧ r = mayerObjectiveP1 tf st}
  set S3 : ℝ → Set ℝ := fun a ↦
    {r : ℝ | ∃ s u, IsAdmissibleP3 tf v x0 y0 θ0 a s u ∧ r = mayerObjectiveP3 tf s}
  have hsub1 : ∀ a : ℝ, S3 a ⊆ S1 := by
    rintro a r ⟨s, u, hs, rfl⟩
    obtain ⟨st, θ, hst, heq, -⟩ := isAdmissibleP1_of_isAdmissibleP2 hs.1
    exact ⟨st, θ, hst, heq.symm⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlt : sInf S1 < sInf S1 + ε / 2 := lt_add_of_pos_right _ (half_pos hε)
  obtain ⟨r1, ⟨st, θ, hst, rfl⟩, hr1⟩ := exists_lt_of_csInf_lt hne1 hlt
  obtain ⟨a₀, s, u, -, hs3, hclose⟩ := approx_P3_of_isAdmissibleP1 (θ0 := θ0) hst (half_pos hε)
  refine ⟨a₀, fun a ha ↦ ?_⟩
  have hne3 : (S3 a).Nonempty := ⟨mayerObjectiveP3 tf s, s, u, hs3 a ha, rfl⟩
  have hle_low : sInf S1 ≤ sInf (S3 a) := csInf_le_csInf hbdd1 hne3 (hsub1 a)
  have hle_up : sInf (S3 a) ≤ mayerObjectiveP3 tf s :=
    csInf_le (hbdd1.mono (hsub1 a)) ⟨s, u, hs3 a ha, rfl⟩
  have hclose_up : mayerObjectiveP3 tf s < sInf S1 + ε := by
    linarith [(abs_lt.mp hclose).2]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- When the initial heading `θ0` is left free and the curvature bound satisfies `a → ∞`, the
infimum of the Mayer objective of Problem `(P3)` converges to the infimum of Problem `(P1)`. -/
theorem tendsto_inf_mayerObjective_P3_free_theta0_atTop (tf v x0 y0 : ℝ)
    (hne1 :
      {r : ℝ | ∃ st θ, IsAdmissibleP1 tf v x0 y0 st θ ∧ r = mayerObjectiveP1 tf st}.Nonempty)
    (hbdd1 : BddBelow
      {r : ℝ | ∃ st θ, IsAdmissibleP1 tf v x0 y0 st θ ∧ r = mayerObjectiveP1 tf st}) :
    Tendsto
      (fun a : ℝ ↦
        sInf {r : ℝ | ∃ θ0 s u,
          IsAdmissibleP3 tf v x0 y0 θ0 a s u ∧ r = mayerObjectiveP3 tf s})
      atTop
      (𝓝 (sInf {r : ℝ | ∃ st θ,
        IsAdmissibleP1 tf v x0 y0 st θ ∧ r = mayerObjectiveP1 tf st})) := by
  set S1 : Set ℝ :=
    {r : ℝ | ∃ st θ, IsAdmissibleP1 tf v x0 y0 st θ ∧ r = mayerObjectiveP1 tf st}
  set S3Free : ℝ → Set ℝ := fun a ↦
    {r : ℝ | ∃ θ0 s u, IsAdmissibleP3 tf v x0 y0 θ0 a s u ∧ r = mayerObjectiveP3 tf s}
  set S3Zero : ℝ → Set ℝ := fun a ↦
    {r : ℝ | ∃ s u, IsAdmissibleP3 tf v x0 y0 0 a s u ∧ r = mayerObjectiveP3 tf s}
  have hsub_free : ∀ a : ℝ, S3Free a ⊆ S1 := by
    rintro a r ⟨θ0, s, u, hs, rfl⟩
    obtain ⟨st, θ, hst, heq, -⟩ := isAdmissibleP1_of_isAdmissibleP2 hs.1
    exact ⟨st, θ, hst, heq.symm⟩
  have hsub_zero : ∀ a : ℝ, S3Zero a ⊆ S3Free a := by
    rintro a r ⟨s, u, hs, rfl⟩
    exact ⟨0, s, u, hs, rfl⟩
  have hne1' := hne1
  obtain ⟨-, st0, θ0', hst0, -⟩ := hne1'
  obtain ⟨a₀, s0, u0, -, hs30, -⟩ := approx_P3_of_isAdmissibleP1 (θ0 := 0) hst0 one_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_inf_mayerObjective_P3_atTop tf v x0 y0 0 hne1 hbdd1)
    (eventually_atTop.mpr ⟨a₀, fun a ha ↦ ?_⟩)
    (eventually_atTop.mpr ⟨a₀, fun a ha ↦ ?_⟩)
  · exact csInf_le_csInf hbdd1 ⟨mayerObjectiveP3 tf s0, 0, s0, u0, hs30 a ha, rfl⟩ (hsub_free a)
  · exact csInf_le_csInf (hbdd1.mono (hsub_free a))
      ⟨mayerObjectiveP3 tf s0, s0, u0, hs30 a ha, rfl⟩ (hsub_zero a)

/-- Whenever `0 < tf`, `0 < v`, and the maximum travel distance `v * tf` is strictly smaller than
the initial range `√(x0 ^ 2 + y0 ^ 2)`, the `(P3)` optimal Mayer infimum converges unconditionally
to the `(P1)` optimal Mayer infimum as `a → ∞`. -/
theorem tendsto_inf_mayerObjective_P3_atTop_of_lt_initial_range {tf v x0 y0 θ0 : ℝ}
    (htf : 0 < tf) (hv : 0 < v) (hr : v * tf < √(x0 ^ 2 + y0 ^ 2)) :
    Tendsto
      (fun a : ℝ ↦
        sInf {r : ℝ | ∃ s u, IsAdmissibleP3 tf v x0 y0 θ0 a s u ∧ r = mayerObjectiveP3 tf s})
      atTop
      (𝓝 (sInf {r : ℝ | ∃ st θ,
        IsAdmissibleP1 tf v x0 y0 st θ ∧ r = mayerObjectiveP1 tf st})) := by
  obtain ⟨st, θ, hst⟩ := nonempty_admissible_P1_of_lt_initial_range htf hv hr
  exact tendsto_inf_mayerObjective_P3_atTop tf v x0 y0 θ0
    ⟨mayerObjectiveP1 tf st, st, θ, hst, rfl⟩
    (bddBelow_mayerObjectiveP1_of_lt_initial_range htf hv hr)

/-- Reflection of a `(P3)` state tuple across the `x`-axis:
`(x, y, θ, z₁, z₂, z₃) ↦ (x, -y, -θ, z₁, z₂, -z₃)`. -/
def reflectXAxisStateP3 {tf : ℝ} (s : Fin 6 → W12Interval tf) : Fin 6 → W12Interval tf :=
  ![s 0, -s 1, -s 2, s 3, s 4, -s 5]

/-- Reflection of a `(P1)` state tuple across the `x`-axis:
`(x, y, z₁, z₂, z₃) ↦ (x, -y, z₁, z₂, -z₃)`. -/
def reflectXAxisStateP1 {tf : ℝ} (st : Fin 5 → W12Interval tf) : Fin 5 → W12Interval tf :=
  ![st 0, -st 1, st 2, st 3, -st 4]

/-- Coordinates of `reflectXAxisStateP3 s`. -/
@[simp]
theorem w12VecRep_reflectXAxisStateP3 {tf : ℝ} (htf : 0 < tf) (s : Fin 6 → W12Interval tf)
    (t : ℝ) :
    w12VecRep htf (reflectXAxisStateP3 s) t =
      !₂[w12VecRep htf s t 0, -w12VecRep htf s t 1, -w12VecRep htf s t 2,
         w12VecRep htf s t 3, w12VecRep htf s t 4, -w12VecRep htf s t 5] := by
  ext i
  fin_cases i <;> simp [w12VecRep_apply, reflectXAxisStateP3]

/-- Coordinates of `reflectXAxisStateP1 st`. -/
@[simp]
theorem w12VecRep_reflectXAxisStateP1 {tf : ℝ} (htf : 0 < tf) (st : Fin 5 → W12Interval tf)
    (t : ℝ) :
    w12VecRep htf (reflectXAxisStateP1 st) t =
      !₂[w12VecRep htf st t 0, -w12VecRep htf st t 1,
         w12VecRep htf st t 2, w12VecRep htf st t 3, -w12VecRep htf st t 4] := by
  ext i
  fin_cases i <;> simp [w12VecRep_apply, reflectXAxisStateP1]

/-- Reflection across the `x`-axis preserves `mayerObjectiveP3`. -/
@[simp]
theorem mayerObjectiveP3_reflectXAxisStateP3 (tf : ℝ) (s : Fin 6 → W12Interval tf) :
    mayerObjectiveP3 tf (reflectXAxisStateP3 s) = mayerObjectiveP3 tf s := by
  by_cases htf : 0 < tf
  · simp [mayerObjectiveP3_of_pos htf, mayerObjective_def]
  · simp [mayerObjectiveP3_of_nonpos htf]

/-- Reflection across the `x`-axis preserves `mayerObjectiveP1`. -/
@[simp]
theorem mayerObjectiveP1_reflectXAxisStateP1 (tf : ℝ) (st : Fin 5 → W12Interval tf) :
    mayerObjectiveP1 tf (reflectXAxisStateP1 st) = mayerObjectiveP1 tf st := by
  by_cases htf : 0 < tf
  · simp [mayerObjectiveP1_of_pos htf, mayerObjective_def]
  · simp [mayerObjectiveP1_of_nonpos htf]

/-- Reflection symmetry across the `x`-axis for `(P3)` admissibility: when `y0 = 0` and `θ0 = 0`,
reflecting `(s, u) ↦ (reflectXAxisStateP3 s, -u)` preserves `(P3)` admissibility. -/
theorem isAdmissibleP3_reflectXAxis {tf v x0 a : ℝ} {s : Fin 6 → W12Interval tf}
    {u : LinfInterval tf} (hs : IsAdmissibleP3 tf v x0 0 0 a s u) :
    IsAdmissibleP3 tf v x0 0 0 a (reflectXAxisStateP3 s) (-u) := by
  obtain ⟨⟨htf, hv, h0, hnc, hode⟩, ha, hu_bnd⟩ := hs
  refine ⟨⟨htf, hv, ?_, ?_, ?_⟩, ha, ?_⟩
  · rw [w12VecRep_reflectXAxisStateP3, h0]
    ext i; fin_cases i <;> simp
  · intro t ht
    simpa [w12VecRep_reflectXAxisStateP3] using hnc t ht
  · filter_upwards [hode, Lp.coeFn_neg u] with t ht hneg
    have hcomp := hasDerivAt_euclideanSpace_iff.mp ht
    rw [hasDerivAt_euclideanSpace_iff]
    intro i
    have hfun : ∀ j : Fin 6,
        (fun r ↦ w12VecRep htf (reflectXAxisStateP3 s) r j) =
          ![fun r ↦ w12VecRep htf s r 0, fun r ↦ -w12VecRep htf s r 1,
            fun r ↦ -w12VecRep htf s r 2, fun r ↦ w12VecRep htf s r 3,
            fun r ↦ w12VecRep htf s r 4, fun r ↦ -w12VecRep htf s r 5] j := fun j ↦ by
      ext r; fin_cases j <;> simp
    rw [hfun i, w12VecRep_reflectXAxisStateP3]
    have hneg_t : ((-u : LinfInterval tf) t : ℝ) = -(u t : ℝ) := hneg
    fin_cases i
    · simpa [dynP3_0] using hcomp 0
    · refine ((hcomp 1).neg).congr_deriv ?_
      change -(v * Real.sin (w12VecRep htf s t 2)) =
        v * Real.sin (-w12VecRep htf s t 2)
      rw [Real.sin_neg, mul_neg]
    · refine ((hcomp 2).neg).congr_deriv ?_
      change -(u t / v) = ((-u : LinfInterval tf) t : ℝ) / v
      rw [hneg_t, neg_div]
    · simpa [dynP3_3] using hcomp 3
    · simpa [dynP3_4] using hcomp 4
    · refine ((hcomp 5).neg).congr_deriv ?_
      change -(w12VecRep htf s t 0 * w12VecRep htf s t 1 /
          (w12VecRep htf s t 0 ^ 2 + w12VecRep htf s t 1 ^ 2) ^ 2) =
        w12VecRep htf s t 0 * (-w12VecRep htf s t 1) /
          (w12VecRep htf s t 0 ^ 2 + (-w12VecRep htf s t 1) ^ 2) ^ 2
      ring
  · filter_upwards [hu_bnd, Lp.coeFn_neg u] with t hbd hneg
    have hneg_t : ((-u : LinfInterval tf) t : ℝ) = -(u t : ℝ) := hneg
    rwa [hneg_t, abs_neg]

/-- Reflection across the `x`-axis preserves `(P3)` optimality when `y0 = 0` and `θ0 = 0`. -/
theorem isOptimalP3_reflectXAxis {tf v x0 a : ℝ} {s : Fin 6 → W12Interval tf}
    {u : LinfInterval tf} (hopt : IsOptimalP3 tf v x0 0 0 a s u) :
    IsOptimalP3 tf v x0 0 0 a (reflectXAxisStateP3 s) (-u) := by
  refine ⟨isAdmissibleP3_reflectXAxis hopt.1, fun s' u' hs' ↦ ?_⟩
  rw [mayerObjectiveP3_reflectXAxisStateP3]
  exact hopt.2 s' u' hs'

/-- **`x`-axis reflection symmetry for `(P1)`**: when `y0 = 0`, reflecting
`(st, θ) ↦ (reflectXAxisStateP1 st, -θ)` preserves `(P1)` admissibility and optimality. -/
theorem isAdmissibleP1_reflectXAxis {tf v x0 : ℝ} {st : Fin 5 → W12Interval tf}
    {θ : L2Interval tf} (hs : IsAdmissibleP1 tf v x0 0 st θ) :
    IsAdmissibleP1 tf v x0 0 (reflectXAxisStateP1 st) (-θ) := by
  obtain ⟨htf, hv, h0, hnc, hode⟩ := hs
  refine ⟨htf, hv, ?_, ?_, ?_⟩
  · rw [w12VecRep_reflectXAxisStateP1, h0]
    ext i; fin_cases i <;> simp
  · intro t ht
    simpa [w12VecRep_reflectXAxisStateP1] using hnc t ht
  · filter_upwards [hode, Lp.coeFn_neg θ] with t ht hneg
    have hcomp := hasDerivAt_euclideanSpace_iff.mp ht
    rw [hasDerivAt_euclideanSpace_iff]
    intro i
    have hfun : ∀ j : Fin 5,
        (fun r ↦ w12VecRep htf (reflectXAxisStateP1 st) r j) =
          ![fun r ↦ w12VecRep htf st r 0, fun r ↦ -w12VecRep htf st r 1,
            fun r ↦ w12VecRep htf st r 2, fun r ↦ w12VecRep htf st r 3,
            fun r ↦ -w12VecRep htf st r 4] j := fun j ↦ by
      ext r; fin_cases j <;> simp
    rw [hfun i, w12VecRep_reflectXAxisStateP1]
    have hneg_t : ((-θ : L2Interval tf) t : ℝ) = -(θ t : ℝ) := hneg
    fin_cases i
    · refine (hcomp 0).congr_deriv ?_
      change v * Real.cos (θ t) = v * Real.cos ((-θ : L2Interval tf) t : ℝ)
      rw [hneg_t, Real.cos_neg]
    · refine ((hcomp 1).neg).congr_deriv ?_
      change -(v * Real.sin (θ t)) = v * Real.sin ((-θ : L2Interval tf) t : ℝ)
      rw [hneg_t, Real.sin_neg, mul_neg]
    · simpa [dynP1_2] using hcomp 2
    · simpa [dynP1_3] using hcomp 3
    · refine ((hcomp 4).neg).congr_deriv ?_
      change -(w12VecRep htf st t 0 * w12VecRep htf st t 1 /
          (w12VecRep htf st t 0 ^ 2 + w12VecRep htf st t 1 ^ 2) ^ 2) =
        w12VecRep htf st t 0 * (-w12VecRep htf st t 1) /
          (w12VecRep htf st t 0 ^ 2 + (-w12VecRep htf st t 1) ^ 2) ^ 2
      ring

/-- Reflection across the `x`-axis preserves `(P1)` optimality when `y0 = 0`. -/
theorem isOptimalP1_reflectXAxis {tf v x0 : ℝ} {st : Fin 5 → W12Interval tf}
    {θ : L2Interval tf} (hopt : IsOptimalP1 tf v x0 0 st θ) :
    IsOptimalP1 tf v x0 0 (reflectXAxisStateP1 st) (-θ) := by
  refine ⟨isAdmissibleP1_reflectXAxis hopt.1, fun st' θ' hst' ↦ ?_⟩
  rw [mayerObjectiveP1_reflectXAxisStateP1]
  exact hopt.2 st' θ' hst'

end SwitchingLimitAndSymmetry

end Papers.arxiv_2103_02059
