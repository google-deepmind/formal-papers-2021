module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyadarshan N. Patil, Rydell Walthall,
   Stephen D. Boyles, "Budget-constrained rail electrification modeling using symmetric traffic
   assignment -- a North American case study", arXiv:2110.03832,
   https://arxiv.org/abs/2110.03832, DOI: https://doi.org/10.1061/(ASCE)IS.1943-555X.0000682.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2110_03832.JacobianMonotonicity

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Beckmann Potential and Algorithm B Flow-Shift Optimality

Formalizes the coordinate-path Beckmann potential decomposition, the Leibniz-rule and
Fundamental Theorem of Calculus derivation of the Algorithm B flow-shift directional
derivative for symmetric pairwise-interacting link costs, route-cost equalization at
stationary flow shifts, convex minimizer characterization, and specialization to the
parallel diesel-electric rail network model from Section 5 of Patil, Walthall, and Boyles
(`arXiv:2110.03832v2`, `Revised_manuscript_v1.tex`).

## Main declarations

- `beckmannPotential`: coordinate-axis line integral potential `F(x)` over the partitioned
  arc set `A = A₁ ⊔ A₂ ⊔ A₃` (Section 5).
- `IsSymmetricPairwiseCost`: symmetry condition `∂₂c_{j(i)}(s, u) = ∂₂c_i(u, s)` on
  pairwise-interacting link pairs.
- `hasDerivAt_beckmannPotential_shift`: main theorem proving
  `d/dδ F(x + δ I) = ∑_a c_a(x + δ I) I_a` via the Leibniz integral rule and the
  Fundamental Theorem of Calculus (Section 5).
- `hasDerivAt_beckmannPotential_coord`: partial derivatives `∂F/∂x_a(x) = c_a(x)`.
- `routeShiftDirection`, `hasDerivAt_beckmannPotential_routeShift`,
  `beckmannPotential_routeShift_deriv_eq_zero_iff`,
  `beckmannPotential_shift_isMinOn_of_monotone`: route-cost difference formula, equal-cost
  stationarity condition, and optimality of flow shifts under monotonicity.
- `dieselElectric_hasDerivAt_beckmannPotential_shift`,
  `dieselElectricWithSeparable_hasDerivAt_beckmannPotential_shift`: specialization to parallel
  diesel-electric rail links (and with additional separable links `S`).

## Source correspondence

`Revised_manuscript_v1.tex` (`arXiv:2110.03832v2`), Section 5.

## Formalization Notes

Includes counterexamples (`errata_unshifted_third_sum_deriv_ne` and
`errata_swapped_partial_slot_counterexample`) documenting two display typos in Section 5;
see `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2110_03832

/-- Coordinate-path Beckmann potential function `F(x) = ∮_0^x c(s) · ds` evaluated along
the piecewise-linear coordinate path across the partitioned arc set `A = A₁ ⊔ A₂ ⊔ A₃`
(Section 5). -/
noncomputable def beckmannPotential {I A₁ A₂ A₃ : Type*}
    [Fintype A₁] [Fintype A₂] [Fintype A₃]
    (sys : PairwiseLinkSystem I A₁ A₂ A₃) (x : I → ℝ) : ℝ :=
  (∑ i : A₁, ∫ s in (0 : ℝ)..(x (sys.partition.symm (.inl (.inl i)))),
    sys.cost₁ i s 0) +
  (∑ j : A₂, ∫ s in (0 : ℝ)..(x (sys.partition.symm (.inl (.inr j)))),
    sys.cost₂ j s (x (sys.partition.symm (.inl (.inl (sys.pairEquiv.symm j)))))) +
  (∑ k : A₃, ∫ s in (0 : ℝ)..(x (sys.partition.symm (.inr k))),
    sys.cost₃ k s)

/-- Symmetry condition for a `PairwiseLinkSystem`: for every coupled pair `(i, j(i))`,
the partial derivative of `c_{j(i)}(s, u)` with respect to `u` equals the partial
derivative of `c_i(u, s)` with respect to `s` (`∂c_j/∂x_{i(j)} = ∂c_i/∂x_{j(i)}`). -/
def IsSymmetricPairwiseCost {I A₁ A₂ A₃ : Type*}
    (sys : PairwiseLinkSystem I A₁ A₂ A₃)
    (dc₁_2 : A₁ → ℝ → ℝ → ℝ) (dc₂_2 : A₂ → ℝ → ℝ → ℝ) : Prop :=
  (∀ i : A₁, ∀ u s : ℝ, HasDerivAt (fun t ↦ sys.cost₁ i u t) (dc₁_2 i u s) s) ∧
  (∀ j : A₂, ∀ s u : ℝ, HasDerivAt (fun t ↦ sys.cost₂ j s t) (dc₂_2 j s u) u) ∧
  (∀ i : A₁, ∀ s u : ℝ, dc₂_2 (sys.pairEquiv i) s u = dc₁_2 i u s)

/-- Leibniz integral rule for `δ ↦ ∫ s in 0..(b δ), g s δ` when `g` is `C¹` on `ℝ × ℝ`
and `b` is differentiable at `δ₀`. -/
private theorem hasDerivAt_integral_upper_param
    {g : ℝ → ℝ → ℝ} (hg : ContDiff ℝ 1 (Function.uncurry g))
    {dg_2 : ℝ → ℝ → ℝ} (hdg : ∀ s δ : ℝ, HasDerivAt (fun t ↦ g s t) (dg_2 s δ) δ)
    {b : ℝ → ℝ} {b' δ₀ : ℝ} (hb : HasDerivAt b b' δ₀) :
    HasDerivAt (fun δ ↦ ∫ s in (0 : ℝ)..(b δ), g s δ)
      (g (b δ₀) δ₀ * b' + ∫ s in (0 : ℝ)..(b δ₀), dg_2 s δ₀) δ₀ := by
  have hg_cont : Continuous (Function.uncurry g) := hg.continuous
  have hg_swap : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ g p.2 p.1) :=
    hg.comp (contDiff_snd.prodMk contDiff_fst)
  have h1 : HasDerivAt (fun δ ↦ ∫ s in (0 : ℝ)..(b δ₀), g s δ)
      (∫ s in (0 : ℝ)..(b δ₀), dg_2 s δ₀) δ₀ := by
    let f : ℝ → ℝ → ℝ := fun δ s ↦ g s δ
    have hf_cd : ContDiffOn ℝ 1 (Function.uncurry f)
        (Set.univ ×ˢ Set.uIcc (0 : ℝ) (b δ₀)) := hg_swap.contDiffOn
    have hf_deriv := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
      (μ := MeasureTheory.volume) (x₀ := δ₀) (u := Set.univ) Filter.univ_mem
      (a := (0 : ℝ)) (b := b δ₀) hf_cd
    have h1d : HasDerivAt (fun δ ↦ ∫ s in (0 : ℝ)..(b δ₀), g s δ)
        ((∫ s in (0 : ℝ)..(b δ₀), fderiv ℝ (fun δ ↦ g s δ) δ₀) 1) δ₀ :=
      hf_deriv.hasDerivAt
    have hcongr : (∫ s in (0 : ℝ)..(b δ₀), fderiv ℝ (fun δ ↦ g s δ) δ₀) 1 =
        ∫ s in (0 : ℝ)..(b δ₀), dg_2 s δ₀ := by
      have hint_eq : (∫ s in (0 : ℝ)..(b δ₀), fderiv ℝ (fun δ ↦ g s δ) δ₀) 1 =
          ∫ s in (0 : ℝ)..(b δ₀), (fderiv ℝ (fun δ ↦ g s δ) δ₀ 1) := by
        have hint : IntervalIntegrable (fun s ↦ fderiv ℝ (fun δ ↦ g s δ) δ₀)
            MeasureTheory.volume 0 (b δ₀) := by
          have h2' := hg_swap.continuous_fderiv one_ne_zero
          have h3' : Continuous (fun s ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ g p.2 p.1) (δ₀, s)) :=
            h2'.comp (continuous_const.prodMk continuous_id)
          have h4' : Continuous (fun s ↦ (fderiv ℝ (fun p : ℝ × ℝ ↦ g p.2 p.1) (δ₀, s)).comp
              (ContinuousLinearMap.inl ℝ ℝ ℝ)) :=
            ((ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ).flip
              (ContinuousLinearMap.inl ℝ ℝ ℝ)).continuous.comp h3'
          have hcd_s : Continuous (fun s ↦ fderiv ℝ (fun δ ↦ g s δ) δ₀) := by
            refine h4'.congr fun s ↦ ?_
            ext
            have hcomp_fd : HasFDerivAt ((fun p : ℝ × ℝ ↦ g p.2 p.1) ∘ fun δ ↦ (δ, s))
                ((fderiv ℝ (fun p : ℝ × ℝ ↦ g p.2 p.1) (δ₀, s)).comp
                  (ContinuousLinearMap.inl ℝ ℝ ℝ)) δ₀ :=
              ((hg_swap.differentiable one_ne_zero (δ₀, s)).hasFDerivAt).comp δ₀
                ((hasFDerivAt_id δ₀).prodMk (hasFDerivAt_const s δ₀))
            have h1_eq :
                ((fderiv ℝ (fun p : ℝ × ℝ ↦ g p.2 p.1) (δ₀, s)).comp
                  (ContinuousLinearMap.inl ℝ ℝ ℝ)) 1 =
                fderiv ℝ (fun δ ↦ g s δ) δ₀ 1 :=
              congrFun (congrArg DFunLike.coe hcomp_fd.fderiv.symm) 1
            simpa using h1_eq
          exact hcd_s.intervalIntegrable 0 (b δ₀)
        exact ContinuousLinearMap.intervalIntegral_apply hint 1
      rw [hint_eq]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [(hdg s δ₀).hasFDerivAt.fderiv]
      simp
    rwa [hcongr] at h1d
  have h2 : HasDerivAt (fun δ ↦ ∫ s in (b δ₀)..(b δ), g s δ) (g (b δ₀) δ₀ * b') δ₀ := by
    rw [hasDerivAt_iff_isLittleO]
    have hlin : HasDerivAt (fun δ ↦ g (b δ₀) δ₀ * (b δ - b δ₀)) (g (b δ₀) δ₀ * b') δ₀ := by
      simpa using (hb.sub_const (b δ₀)).const_mul (g (b δ₀) δ₀)
    have hlin_o := hasDerivAt_iff_isLittleO.mp hlin
    have hrem : ∀ δ : ℝ, (∫ s in (b δ₀)..(b δ), g s δ) - g (b δ₀) δ₀ * (b δ - b δ₀) =
        ∫ s in (b δ₀)..(b δ), (g s δ - g (b δ₀) δ₀) := by
      intro δ
      have hint_g : IntervalIntegrable (fun s ↦ g s δ) MeasureTheory.volume (b δ₀) (b δ) :=
        (hg_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
      have hint_c : IntervalIntegrable (fun _ : ℝ ↦ g (b δ₀) δ₀)
          MeasureTheory.volume (b δ₀) (b δ) :=
        intervalIntegrable_const
      rw [intervalIntegral.integral_sub hint_g hint_c, intervalIntegral.integral_const,
        smul_eq_mul, mul_comm]
    have hdiff_o : (fun δ ↦ ∫ s in (b δ₀)..(b δ), (g s δ - g (b δ₀) δ₀)) =o[nhds δ₀]
        fun δ ↦ δ - δ₀ := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      have huc : UniformContinuousOn (Function.uncurry g)
          (Set.Icc (b δ₀ - 1) (b δ₀ + 1) ×ˢ Set.Icc (δ₀ - 1) (δ₀ + 1)) :=
        (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hg_cont.continuousOn
      rcases Metric.uniformContinuousOn_iff.mp huc (c / (|b'| + 1))
        (div_pos hc (by positivity)) with ⟨η, hη_pos, hη⟩
      have hb_cont : ContinuousAt b δ₀ := hb.continuousAt
      have hev1 : ∀ᶠ δ in nhds δ₀, dist (b δ) (b δ₀) < min η 1 :=
        hb_cont.tendsto.eventually (Metric.ball_mem_nhds _ (lt_min hη_pos zero_lt_one))
      have hev2 : ∀ᶠ δ in nhds δ₀, dist δ δ₀ < min η 1 :=
        Metric.ball_mem_nhds _ (lt_min hη_pos zero_lt_one)
      have hev3 : ∀ᶠ δ in nhds δ₀, ‖b δ - b δ₀‖ ≤ (|b'| + 1) * ‖δ - δ₀‖ := by
        have hbo := hasDerivAt_iff_isLittleO.mp hb
        filter_upwards [Asymptotics.isLittleO_iff.mp hbo zero_lt_one] with δ hδ
        have htri : ‖b δ - b δ₀‖ ≤ ‖b δ - b δ₀ - (δ - δ₀) • b'‖ + ‖(δ - δ₀) • b'‖ := by
          simpa using norm_add_le (b δ - b δ₀ - (δ - δ₀) • b') ((δ - δ₀) • b')
        have hsmul : ‖(δ - δ₀) • b'‖ = |b'| * ‖δ - δ₀‖ := by
          simp only [norm_smul, Real.norm_eq_abs, mul_comm]
        linarith
      filter_upwards [hev1, hev2, hev3] with δ hδ1 hδ2 hδ3
      have hle_int : ‖∫ s in (b δ₀)..(b δ), (g s δ - g (b δ₀) δ₀)‖ ≤
          (c / (|b'| + 1)) * |b δ - b δ₀| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
        have hs_dist : dist s (b δ₀) ≤ dist (b δ) (b δ₀) := by
          rw [Real.dist_eq, Real.dist_eq]
          rcases Set.mem_uIoc.mp hs with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
          · rw [abs_of_nonneg (sub_nonneg.mpr hlo.le),
              abs_of_nonneg (sub_nonneg.mpr (hlo.le.trans hhi))]
            linarith
          · rw [abs_of_nonpos (sub_nonpos.mpr hhi),
              abs_of_nonpos (sub_nonpos.mpr (hlo.le.trans hhi))]
            linarith
        have hs_lt_eta : dist s (b δ₀) < η :=
          lt_of_le_of_lt hs_dist (lt_of_lt_of_le hδ1 (min_le_left _ _))
        have hs_lt_one : dist s (b δ₀) < 1 :=
          lt_of_le_of_lt hs_dist (lt_of_lt_of_le hδ1 (min_le_right _ _))
        have hδ_lt_eta : dist δ δ₀ < η := lt_of_lt_of_le hδ2 (min_le_left _ _)
        have hδ_lt_one : dist δ δ₀ < 1 := lt_of_lt_of_le hδ2 (min_le_right _ _)
        have hs_mem : s ∈ Set.Icc (b δ₀ - 1) (b δ₀ + 1) := by
          rw [Real.dist_eq, abs_lt] at hs_lt_one
          exact ⟨by linarith, by linarith⟩
        have hδ_mem : δ ∈ Set.Icc (δ₀ - 1) (δ₀ + 1) := by
          rw [Real.dist_eq, abs_lt] at hδ_lt_one
          exact ⟨by linarith, by linarith⟩
        have hb₀_mem : b δ₀ ∈ Set.Icc (b δ₀ - 1) (b δ₀ + 1) := ⟨by linarith, by linarith⟩
        have hδ₀_mem : δ₀ ∈ Set.Icc (δ₀ - 1) (δ₀ + 1) := ⟨by linarith, by linarith⟩
        have hprod_dist : dist (s, δ) (b δ₀, δ₀) < η :=
          max_lt hs_lt_eta hδ_lt_eta
        exact (hη (s, δ) ⟨hs_mem, hδ_mem⟩ (b δ₀, δ₀) ⟨hb₀_mem, hδ₀_mem⟩ hprod_dist).le
      calc ‖∫ s in (b δ₀)..(b δ), (g s δ - g (b δ₀) δ₀)‖
          ≤ (c / (|b'| + 1)) * |b δ - b δ₀| := hle_int
        _ = (c / (|b'| + 1)) * ‖b δ - b δ₀‖ := by rw [Real.norm_eq_abs]
        _ ≤ (c / (|b'| + 1)) * ((|b'| + 1) * ‖δ - δ₀‖) := by
            gcongr
        _ = c * ‖δ - δ₀‖ := by
            field_simp
    have htot := hdiff_o.add hlin_o
    have hcongr_fn : (fun δ ↦ (∫ s in (b δ₀)..(b δ), (g s δ - g (b δ₀) δ₀)) +
        (g (b δ₀) δ₀ * (b δ - b δ₀) - g (b δ₀) δ₀ * (b δ₀ - b δ₀) -
          (δ - δ₀) • (g (b δ₀) δ₀ * b'))) =
        fun δ ↦ ((∫ s in (b δ₀)..(b δ), g s δ) - ∫ s in (b δ₀)..(b δ₀), g s δ₀) -
          (δ - δ₀) • (g (b δ₀) δ₀ * b') := by
      ext δ
      have hsub := hrem δ
      simp only [intervalIntegral.integral_same, sub_self, mul_zero, sub_zero,
        smul_eq_mul] at hsub ⊢
      linarith
    simpa only [hcongr_fn] using htot
  have hsum := h2.add h1
  have hsplit :
      ((fun δ ↦ ∫ s in (b δ₀)..(b δ), g s δ) + fun δ ↦ ∫ s in (0 : ℝ)..(b δ₀), g s δ) =
      fun δ ↦ ∫ s in (0 : ℝ)..(b δ), g s δ := by
    ext δ
    simp only [Pi.add_apply]
    have hint1 : IntervalIntegrable (fun s ↦ g s δ) MeasureTheory.volume 0 (b δ₀) :=
      (hg_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun s ↦ g s δ) MeasureTheory.volume (b δ₀) (b δ) :=
      (hg_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    rw [add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  rwa [hsplit] at hsum

/-- **Main Theorem (Section 5)**: Under symmetry of the
pairwise link cost derivatives `∂₂c_{j(i)}(s, u) = ∂₂c_i(u, s)`, shifting flow from
`x` along any direction vector `dir` (such as `I_a ∈ {-1, 0, +1}` in Algorithm B) has
directional derivative
`d/dδ F(x + δ I) = ∑_{a ∈ A} c_a(x + δ I) I_a`. -/
theorem hasDerivAt_beckmannPotential_shift {I A₁ A₂ A₃ : Type*}
    [Fintype I] [Fintype A₁] [Fintype A₂] [Fintype A₃]
    (sys : PairwiseLinkSystem I A₁ A₂ A₃)
    {dc₁_2 : A₁ → ℝ → ℝ → ℝ} {dc₂_2 : A₂ → ℝ → ℝ → ℝ}
    (hSymm : IsSymmetricPairwiseCost sys dc₁_2 dc₂_2)
    (hCont₁ : ∀ i : A₁, Continuous (fun s ↦ sys.cost₁ i s 0))
    (hCd₂ : ∀ j : A₂, ContDiff ℝ 1 (Function.uncurry (sys.cost₂ j)))
    (hCont₃ : ∀ k : A₃, Continuous (sys.cost₃ k))
    (x dir : I → ℝ) (δ₀ : ℝ) :
    HasDerivAt
      (fun δ ↦ beckmannPotential sys (fun a ↦ x a + dir a * δ))
      (∑ a : I, fullCost sys (fun b ↦ x b + dir b * δ₀) a * dir a)
      δ₀ := by
  let xδ : ℝ → I → ℝ := fun δ a ↦ x a + dir a * δ
  let idx₁ : A₁ → I := fun i ↦ sys.partition.symm (.inl (.inl i))
  let idx₂ : A₂ → I := fun j ↦ sys.partition.symm (.inl (.inr j))
  let idx₃ : A₃ → I := fun k ↦ sys.partition.symm (.inr k)
  have hshift_deriv : ∀ a : I, HasDerivAt (fun δ ↦ xδ δ a) (dir a) δ₀ := by
    intro a
    simpa [xδ] using ((hasDerivAt_id' δ₀).const_mul (dir a)).const_add (x a)
  -- Term 1: derivative of the `A₁` sum via FTC + chain rule
  have hterm₁ : HasDerivAt
      (fun δ ↦ ∑ i : A₁, ∫ s in (0 : ℝ)..(xδ δ (idx₁ i)), sys.cost₁ i s 0)
      (∑ i : A₁, sys.cost₁ i (xδ δ₀ (idx₁ i)) 0 * dir (idx₁ i)) δ₀ := by
    exact HasDerivAt.fun_sum fun i _ ↦ by
      have hint : IntervalIntegrable (fun s ↦ sys.cost₁ i s 0)
          MeasureTheory.volume 0 (xδ δ₀ (idx₁ i)) :=
        (hCont₁ i).intervalIntegrable _ _
      have hftc : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, sys.cost₁ i s 0)
          (sys.cost₁ i (xδ δ₀ (idx₁ i)) 0) (xδ δ₀ (idx₁ i)) :=
        intervalIntegral.integral_hasDerivAt_right hint
          ((hCont₁ i).stronglyMeasurableAtFilter _ _) (hCont₁ i).continuousAt
      simpa only [Function.comp_def] using hftc.comp δ₀ (hshift_deriv (idx₁ i))
  -- Term 2: derivative of the `A₂` sum via Leibniz integral rule
  have hterm₂ : HasDerivAt
      (fun δ ↦ ∑ j : A₂, ∫ s in (0 : ℝ)..(xδ δ (idx₂ j)),
        sys.cost₂ j s (xδ δ (idx₁ (sys.pairEquiv.symm j))))
      (∑ j : A₂,
        (sys.cost₂ j (xδ δ₀ (idx₂ j)) (xδ δ₀ (idx₁ (sys.pairEquiv.symm j))) * dir (idx₂ j) +
          (∫ s in (0 : ℝ)..(xδ δ₀ (idx₂ j)),
            dc₂_2 j s (xδ δ₀ (idx₁ (sys.pairEquiv.symm j)))) *
            dir (idx₁ (sys.pairEquiv.symm j)))) δ₀ := by
    exact HasDerivAt.fun_sum fun j _ ↦ by
      let i := sys.pairEquiv.symm j
      let g : ℝ → ℝ → ℝ := fun s δ ↦ sys.cost₂ j s (xδ δ (idx₁ i))
      have hg_cd : ContDiff ℝ 1 (Function.uncurry g) := by
        have hmap : Function.uncurry g =
            Function.uncurry (sys.cost₂ j) ∘ fun p : ℝ × ℝ ↦ (p.1, xδ p.2 (idx₁ i)) := rfl
        rw [hmap]
        refine (hCd₂ j).comp (contDiff_fst.prodMk ?_)
        exact contDiff_const.add (contDiff_const.mul contDiff_snd)
      have hdg : ∀ s δ : ℝ, HasDerivAt (fun t ↦ g s t)
          (dc₂_2 j s (xδ δ (idx₁ i)) * dir (idx₁ i)) δ := by
        intro s δ
        have hinner : HasDerivAt (fun t ↦ xδ t (idx₁ i)) (dir (idx₁ i)) δ := by
          simpa [xδ] using ((hasDerivAt_id' δ).const_mul (dir (idx₁ i))).const_add (x (idx₁ i))
        simpa only [g, Function.comp_def] using (hSymm.2.1 j s (xδ δ (idx₁ i))).comp δ hinner
      have hleib := hasDerivAt_integral_upper_param hg_cd hdg (hshift_deriv (idx₂ j))
      have hsimp_int :
          (∫ s in (0 : ℝ)..(xδ δ₀ (idx₂ j)), dc₂_2 j s (xδ δ₀ (idx₁ i)) * dir (idx₁ i)) =
          (∫ s in (0 : ℝ)..(xδ δ₀ (idx₂ j)), dc₂_2 j s (xδ δ₀ (idx₁ i))) * dir (idx₁ i) :=
        intervalIntegral.integral_mul_const (dir (idx₁ i)) _
      simpa only [g, hsimp_int] using hleib
  -- Term 3: derivative of the `A₃` sum via FTC + chain rule
  have hterm₃ : HasDerivAt
      (fun δ ↦ ∑ k : A₃, ∫ s in (0 : ℝ)..(xδ δ (idx₃ k)), sys.cost₃ k s)
      (∑ k : A₃, sys.cost₃ k (xδ δ₀ (idx₃ k)) * dir (idx₃ k)) δ₀ := by
    exact HasDerivAt.fun_sum fun k _ ↦ by
      have hint : IntervalIntegrable (fun s ↦ sys.cost₃ k s)
          MeasureTheory.volume 0 (xδ δ₀ (idx₃ k)) :=
        (hCont₃ k).intervalIntegrable _ _
      have hftc : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, sys.cost₃ k s)
          (sys.cost₃ k (xδ δ₀ (idx₃ k))) (xδ δ₀ (idx₃ k)) :=
        intervalIntegral.integral_hasDerivAt_right hint
          ((hCont₃ k).stronglyMeasurableAtFilter _ _) (hCont₃ k).continuousAt
      simpa only [Function.comp_def] using hftc.comp δ₀ (hshift_deriv (idx₃ k))
  have htot := (hterm₁.add hterm₂).add hterm₃
  -- Combine `A₁` boundary term with `A₂` cross-derivative integral via symmetry + FTC
  have hftc_pair :
      (∑ i : A₁, sys.cost₁ i (xδ δ₀ (idx₁ i)) 0 * dir (idx₁ i)) +
        (∑ j : A₂,
          (∫ s in (0 : ℝ)..(xδ δ₀ (idx₂ j)),
            dc₂_2 j s (xδ δ₀ (idx₁ (sys.pairEquiv.symm j)))) *
            dir (idx₁ (sys.pairEquiv.symm j))) =
      ∑ i : A₁, sys.cost₁ i (xδ δ₀ (idx₁ i)) (xδ δ₀ (idx₂ (sys.pairEquiv i))) *
        dir (idx₁ i) := by
    rw [← Equiv.sum_comp sys.pairEquiv]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Equiv.symm_apply_apply]
    let u := xδ δ₀ (idx₁ i)
    let v := xδ δ₀ (idx₂ (sys.pairEquiv i))
    have hcongr_symm :
        (∫ s in (0 : ℝ)..v, dc₂_2 (sys.pairEquiv i) s u) =
        ∫ s in (0 : ℝ)..v, dc₁_2 i u s :=
      intervalIntegral.integral_congr fun s _ ↦ hSymm.2.2 i s u
    have hderiv_v : ∀ s ∈ Set.uIcc (0 : ℝ) v,
        HasDerivAt (fun t ↦ sys.cost₁ i u t) (dc₁_2 i u s) s :=
      fun s _ ↦ hSymm.1 i u s
    have hint_dc : IntervalIntegrable (fun s ↦ dc₁_2 i u s) MeasureTheory.volume 0 v := by
      have hcd2 := hCd₂ (sys.pairEquiv i)
      have hcont_dc : Continuous (fun s ↦ dc₁_2 i u s) := by
        have h_eq : (fun s ↦ dc₁_2 i u s) =
            fun s ↦ fderiv ℝ (Function.uncurry (sys.cost₂ (sys.pairEquiv i))) (s, u) (0, 1) := by
          ext s
          have hpair_d : HasFDerivAt
              ((Function.uncurry (sys.cost₂ (sys.pairEquiv i))) ∘ fun t ↦ (s, t))
              ((fderiv ℝ (Function.uncurry (sys.cost₂ (sys.pairEquiv i))) (s, u)).comp
                (ContinuousLinearMap.inr ℝ ℝ ℝ)) u :=
            ((hcd2.differentiable one_ne_zero (s, u)).hasFDerivAt).comp u
              ((hasFDerivAt_const s u).prodMk (hasFDerivAt_id u))
          have h1d := hpair_d.hasDerivAt
          have huniq := h1d.unique (hSymm.2.1 (sys.pairEquiv i) s u)
          rw [← hSymm.2.2 i s u, ← huniq]
          simp
        rw [h_eq]
        exact ((hcd2.continuous_fderiv one_ne_zero).comp
          (continuous_id.prodMk continuous_const)).clm_apply continuous_const
      exact hcont_dc.intervalIntegrable 0 v
    have hftc_i : (∫ s in (0 : ℝ)..v, dc₁_2 i u s) = sys.cost₁ i u v - sys.cost₁ i u 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_v hint_dc
    rw [hcongr_symm, hftc_i]
    ring
  -- Reindex the total sum over `(A₁ ⊕ A₂) ⊕ A₃` back to `I` via `sys.partition`
  have hsum_I :
      (∑ i : A₁, sys.cost₁ i (xδ δ₀ (idx₁ i)) (xδ δ₀ (idx₂ (sys.pairEquiv i))) *
        dir (idx₁ i)) +
      (∑ j : A₂, sys.cost₂ j (xδ δ₀ (idx₂ j)) (xδ δ₀ (idx₁ (sys.pairEquiv.symm j))) *
        dir (idx₂ j)) +
      (∑ k : A₃, sys.cost₃ k (xδ δ₀ (idx₃ k)) * dir (idx₃ k)) =
      ∑ a : I, fullCost sys (xδ δ₀) a * dir a := by
    rw [← Equiv.sum_comp sys.partition.symm, Fintype.sum_sum_type, Fintype.sum_sum_type]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [idx₁, idx₂]
        rw [fullCost_inl_inl]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [idx₁, idx₂]
        rw [fullCost_inl_inr]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [idx₃]
      rw [fullCost_inr]
  have hderiv_eq :
      (∑ i : A₁, sys.cost₁ i (xδ δ₀ (idx₁ i)) 0 * dir (idx₁ i)) +
      (∑ j : A₂,
        (sys.cost₂ j (xδ δ₀ (idx₂ j)) (xδ δ₀ (idx₁ (sys.pairEquiv.symm j))) * dir (idx₂ j) +
          (∫ s in (0 : ℝ)..(xδ δ₀ (idx₂ j)),
            dc₂_2 j s (xδ δ₀ (idx₁ (sys.pairEquiv.symm j)))) *
            dir (idx₁ (sys.pairEquiv.symm j)))) +
      (∑ k : A₃, sys.cost₃ k (xδ δ₀ (idx₃ k)) * dir (idx₃ k)) =
      ∑ a : I, fullCost sys (xδ δ₀) a * dir a := by
    have hsplit_sum :
        (∑ j : A₂,
          (sys.cost₂ j (xδ δ₀ (idx₂ j)) (xδ δ₀ (idx₁ (sys.pairEquiv.symm j))) * dir (idx₂ j) +
            (∫ s in (0 : ℝ)..(xδ δ₀ (idx₂ j)),
              dc₂_2 j s (xδ δ₀ (idx₁ (sys.pairEquiv.symm j)))) *
              dir (idx₁ (sys.pairEquiv.symm j)))) =
        (∑ j : A₂, sys.cost₂ j (xδ δ₀ (idx₂ j)) (xδ δ₀ (idx₁ (sys.pairEquiv.symm j))) *
          dir (idx₂ j)) +
        (∑ j : A₂,
          (∫ s in (0 : ℝ)..(xδ δ₀ (idx₂ j)),
            dc₂_2 j s (xδ δ₀ (idx₁ (sys.pairEquiv.symm j)))) *
            dir (idx₁ (sys.pairEquiv.symm j))) :=
      Finset.sum_add_distrib
    rw [hsplit_sum, ← add_assoc, add_right_comm
      (∑ i : A₁, sys.cost₁ i (xδ δ₀ (idx₁ i)) 0 * dir (idx₁ i)), hftc_pair, hsum_I]
  rw [hderiv_eq] at htot
  exact htot

/-- Coordinate partial derivatives of the Beckmann potential satisfy
`∂F/∂x_a(x) = c_a(x)` (`\nabla F(x) = C(x)`). -/
theorem hasDerivAt_beckmannPotential_coord {I A₁ A₂ A₃ : Type*}
    [Finite I] [Fintype A₁] [Fintype A₂] [Fintype A₃] [DecidableEq I]
    (sys : PairwiseLinkSystem I A₁ A₂ A₃)
    {dc₁_2 : A₁ → ℝ → ℝ → ℝ} {dc₂_2 : A₂ → ℝ → ℝ → ℝ}
    (hSymm : IsSymmetricPairwiseCost sys dc₁_2 dc₂_2)
    (hCont₁ : ∀ i : A₁, Continuous (fun s ↦ sys.cost₁ i s 0))
    (hCd₂ : ∀ j : A₂, ContDiff ℝ 1 (Function.uncurry (sys.cost₂ j)))
    (hCont₃ : ∀ k : A₃, Continuous (sys.cost₃ k))
    (x : I → ℝ) (a : I) :
    HasDerivAt (fun t ↦ beckmannPotential sys (Function.update x a t))
      (fullCost sys x a) (x a) := by
  have := Fintype.ofFinite I
  let dir : I → ℝ := fun b ↦ if b = a then 1 else 0
  have hshift := hasDerivAt_beckmannPotential_shift sys hSymm hCont₁ hCd₂ hCont₃ x dir 0
  have hfn : (fun t ↦ beckmannPotential sys (Function.update x a t)) =
      (fun δ ↦ beckmannPotential sys (fun b ↦ x b + dir b * δ)) ∘ fun t ↦ t - x a := by
    ext t
    simp only [Function.comp_def]
    congr 1
    ext b
    by_cases hba : b = a
    · subst hba
      simp [dir, Function.update]
    · simp [dir, Function.update, hba]
  have hinner : HasDerivAt (fun t ↦ t - x a) 1 (x a) := (hasDerivAt_id' (x a)).sub_const (x a)
  have hcomp := hshift.comp_of_eq (x a) hinner (sub_self (x a)).symm
  change HasDerivAt
    ((fun δ ↦ beckmannPotential sys (fun b ↦ x b + dir b * δ)) ∘ fun t ↦ t - x a)
    ((∑ b : I, fullCost sys (fun c ↦ x c + dir c * 0) b * dir b) * 1) (x a) at hcomp
  have hval : (∑ b : I, fullCost sys (fun c ↦ x c + dir c * 0) b * dir b) * 1 =
      fullCost sys x a := by
    simp [dir]
  rw [← hfn, hval] at hcomp
  exact hcomp

/-- Algorithm B path-pair flow-shift indicator vector `I_a ∈ {-1, 0, +1}`: `+1` on links
exclusive to the lower-cost path `π_L`, `-1` on links exclusive to the higher-cost path
`π_U`, and `0` elsewhere (Section 5). -/
def routeShiftDirection {I : Type*} [DecidableEq I] (πL πU : Finset I) (a : I) : ℝ :=
  (if a ∈ πL then (1 : ℝ) else 0) - (if a ∈ πU then (1 : ℝ) else 0)

/-- Directional derivative along a path-pair flow shift `I = I_{π_L} - I_{π_U}` equals the
route-cost difference `∑_{a ∈ π_L} c_a(x + δ I) - ∑_{a ∈ π_U} c_a(x + δ I)`. -/
theorem hasDerivAt_beckmannPotential_routeShift {I A₁ A₂ A₃ : Type*}
    [Finite I] [Fintype A₁] [Fintype A₂] [Fintype A₃] [DecidableEq I]
    (sys : PairwiseLinkSystem I A₁ A₂ A₃)
    {dc₁_2 : A₁ → ℝ → ℝ → ℝ} {dc₂_2 : A₂ → ℝ → ℝ → ℝ}
    (hSymm : IsSymmetricPairwiseCost sys dc₁_2 dc₂_2)
    (hCont₁ : ∀ i : A₁, Continuous (fun s ↦ sys.cost₁ i s 0))
    (hCd₂ : ∀ j : A₂, ContDiff ℝ 1 (Function.uncurry (sys.cost₂ j)))
    (hCont₃ : ∀ k : A₃, Continuous (sys.cost₃ k))
    (x : I → ℝ) (πL πU : Finset I) (δ₀ : ℝ) :
    HasDerivAt
      (fun δ ↦ beckmannPotential sys (fun a ↦ x a + routeShiftDirection πL πU a * δ))
      ((∑ a ∈ πL, fullCost sys (fun b ↦ x b + routeShiftDirection πL πU b * δ₀) a) -
        (∑ a ∈ πU, fullCost sys (fun b ↦ x b + routeShiftDirection πL πU b * δ₀) a))
      δ₀ := by
  have := Fintype.ofFinite I
  have h := hasDerivAt_beckmannPotential_shift sys hSymm hCont₁ hCd₂ hCont₃
    x (routeShiftDirection πL πU) δ₀
  have hsum :
      (∑ a : I, fullCost sys (fun b ↦ x b + routeShiftDirection πL πU b * δ₀) a *
        routeShiftDirection πL πU a) =
      (∑ a ∈ πL, fullCost sys (fun b ↦ x b + routeShiftDirection πL πU b * δ₀) a) -
        (∑ a ∈ πU, fullCost sys (fun b ↦ x b + routeShiftDirection πL πU b * δ₀) a) := by
    simp only [routeShiftDirection, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_mem, Finset.univ_inter]
  rwa [hsum] at h

/-- **Algorithm B Optimality Condition (Section 5)**:
A flow shift `δ` between `π_L` and `π_U` is a stationary point of the Beckmann potential
`dF/dδ = 0` if and only if the total costs of `π_L` and `π_U` are equalized. -/
theorem beckmannPotential_routeShift_deriv_eq_zero_iff {I A₁ A₂ A₃ : Type*}
    [Finite I] [Fintype A₁] [Fintype A₂] [Fintype A₃] [DecidableEq I]
    (sys : PairwiseLinkSystem I A₁ A₂ A₃)
    {dc₁_2 : A₁ → ℝ → ℝ → ℝ} {dc₂_2 : A₂ → ℝ → ℝ → ℝ}
    (hSymm : IsSymmetricPairwiseCost sys dc₁_2 dc₂_2)
    (hCont₁ : ∀ i : A₁, Continuous (fun s ↦ sys.cost₁ i s 0))
    (hCd₂ : ∀ j : A₂, ContDiff ℝ 1 (Function.uncurry (sys.cost₂ j)))
    (hCont₃ : ∀ k : A₃, Continuous (sys.cost₃ k))
    (x : I → ℝ) (πL πU : Finset I) (δ₀ : ℝ) :
    deriv (fun δ ↦ beckmannPotential sys (fun a ↦ x a + routeShiftDirection πL πU a * δ)) δ₀ = 0 ↔
      (∑ a ∈ πL, fullCost sys (fun b ↦ x b + routeShiftDirection πL πU b * δ₀) a) =
        (∑ a ∈ πU, fullCost sys (fun b ↦ x b + routeShiftDirection πL πU b * δ₀) a) := by
  rw [(hasDerivAt_beckmannPotential_routeShift sys hSymm hCont₁ hCd₂ hCont₃ x πL πU δ₀).deriv,
    sub_eq_zero]

/-- If the directional slope `φ'(δ) = ⟨C(x + δ dir), dir⟩` is non-decreasing along a
feasible shift interval `[a, b]` (which holds whenever `C` is monotone), then any
stationary shift `δ* ∈ [a, b]` with `φ'(δ*) = 0` globally minimizes the Beckmann
potential along the shift segment (`IsMinOn`). -/
theorem beckmannPotential_shift_isMinOn_of_monotone {φ φ' : ℝ → ℝ} {a b δStar : ℝ}
    (hderiv : ∀ δ ∈ Set.Icc a b, HasDerivAt φ (φ' δ) δ)
    (hmono : MonotoneOn φ' (Set.Icc a b))
    (hδStar : δStar ∈ Set.Icc a b) (hstat : φ' δStar = 0) :
    IsMinOn φ (Set.Icc a b) δStar := by
  intro δ hδ
  rcases le_total δStar δ with hle | hle
  · have hsub : Set.Icc δStar δ ⊆ Set.Icc a b := Set.Icc_subset_Icc hδStar.1 hδ.2
    have hnonneg : ∀ t ∈ Set.Icc δStar δ, 0 ≤ φ' t := fun t ht ↦ by
      rw [← hstat]
      exact hmono hδStar (hsub ht) ht.1
    have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc δStar δ)
      (fun t ht ↦ (hderiv t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (hsub (interior_subset ht))).hasDerivWithinAt)
      (fun t ht ↦ hnonneg t (interior_subset ht))
    exact hm (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle) hle
  · have hsub : Set.Icc δ δStar ⊆ Set.Icc a b := Set.Icc_subset_Icc hδ.1 hδStar.2
    have hnonpos : ∀ t ∈ Set.Icc δ δStar, φ' t ≤ 0 := fun t ht ↦ by
      rw [← hstat]
      exact hmono (hsub ht) hδStar ht.2
    have ha := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc δ δStar)
      (fun t ht ↦ (hderiv t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (hsub (interior_subset ht))).hasDerivWithinAt)
      (fun t ht ↦ hnonpos t (interior_subset ht))
    exact ha (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle) hle

/-- Specialization of the Algorithm B flow-shift derivative theorem to the parallel
diesel-electric rail network system (Section 5). -/
theorem dieselElectric_hasDerivAt_beckmannPotential_shift {A : Type*} [Fintype A]
    {cShared cDiesel cElec dcShared : A → ℝ → ℝ}
    (hcCd : ∀ i : A, ContDiff ℝ 1 (cShared i))
    (hcDeriv : ∀ i : A, ∀ z : ℝ, HasDerivAt (cShared i) (dcShared i z) z)
    (hdCont : ∀ i : A, Continuous (cDiesel i))
    (heCd : ∀ i : A, ContDiff ℝ 1 (cElec i))
    (x dir : SplitLink A → ℝ) (δ₀ : ℝ) :
    HasDerivAt
      (fun δ ↦ beckmannPotential (dieselElectricSystem cShared cDiesel cElec)
        (fun a ↦ x a + dir a * δ))
      (∑ a : SplitLink A,
        fullCost (dieselElectricSystem cShared cDiesel cElec)
          (fun b ↦ x b + dir b * δ₀) a * dir a)
      δ₀ := by
  refine hasDerivAt_beckmannPotential_shift
    (dieselElectricSystem cShared cDiesel cElec)
    (dc₁_2 := fun i u s ↦ dcShared i (u + s))
    (dc₂_2 := fun i s u ↦ dcShared i (u + s))
    ?_ ?_ ?_ ?_ x dir δ₀
  · refine ⟨?_, ?_, ?_⟩
    · intro i u s
      simp only [dieselElectricSystem_cost₁]
      exact hasDerivAt_dieselCost_electric (hcDeriv i (u + s))
    · intro i s u
      simp only [dieselElectricSystem_cost₂]
      exact hasDerivAt_electricCost_diesel (hcDeriv i (u + s))
    · intro i s u
      simp
  · intro i
    have hfn : (fun s ↦ (dieselElectricSystem cShared cDiesel cElec).cost₁ i s 0) =
        fun s ↦ cShared i (s + 0) + cDiesel i s := by
      ext s
      rw [dieselElectricSystem_cost₁, dieselSublinkCost_def]
    rw [hfn]
    exact ((hcCd i).continuous.comp (continuous_id.add continuous_const)).add (hdCont i)
  · intro i
    have hmap : Function.uncurry ((dieselElectricSystem cShared cDiesel cElec).cost₂ i) =
        fun p : ℝ × ℝ ↦ cShared i (p.2 + p.1) + cElec i p.1 := by
      ext ⟨xE, xD⟩
      rw [Function.uncurry_apply_pair, dieselElectricSystem_cost₂, electricSublinkCost_def]
    rw [hmap]
    exact ((hcCd i).comp (contDiff_snd.add contDiff_fst)).add ((heCd i).comp contDiff_fst)
  · intro k
    exact Empty.elim k

/-- Specialization of the Algorithm B flow-shift derivative theorem to parallel
diesel-electric sub-links together with separable links `S` (Section 5). -/
theorem dieselElectricWithSeparable_hasDerivAt_beckmannPotential_shift
    {A S : Type*} [Fintype A] [Fintype S]
    {cShared cDiesel cElec dcShared : A → ℝ → ℝ} {cSep : S → ℝ → ℝ}
    (hcCd : ∀ i : A, ContDiff ℝ 1 (cShared i))
    (hcDeriv : ∀ i : A, ∀ z : ℝ, HasDerivAt (cShared i) (dcShared i z) z)
    (hdCont : ∀ i : A, Continuous (cDiesel i))
    (heCd : ∀ i : A, ContDiff ℝ 1 (cElec i))
    (hsCont : ∀ k : S, Continuous (cSep k))
    (x dir : SplitLink A ⊕ S → ℝ) (δ₀ : ℝ) :
    HasDerivAt
      (fun δ ↦ beckmannPotential
        (dieselElectricWithSeparableSystem cShared cDiesel cElec cSep)
        (fun a ↦ x a + dir a * δ))
      (∑ a : SplitLink A ⊕ S,
        fullCost (dieselElectricWithSeparableSystem cShared cDiesel cElec cSep)
          (fun b ↦ x b + dir b * δ₀) a * dir a)
      δ₀ := by
  refine hasDerivAt_beckmannPotential_shift
    (dieselElectricWithSeparableSystem cShared cDiesel cElec cSep)
    (dc₁_2 := fun i u s ↦ dcShared i (u + s))
    (dc₂_2 := fun i s u ↦ dcShared i (u + s))
    ?_ ?_ ?_ ?_ x dir δ₀
  · refine ⟨?_, ?_, ?_⟩
    · intro i u s
      simp only [dieselElectricWithSeparableSystem_cost₁]
      exact hasDerivAt_dieselCost_electric (hcDeriv i (u + s))
    · intro i s u
      simp only [dieselElectricWithSeparableSystem_cost₂]
      exact hasDerivAt_electricCost_diesel (hcDeriv i (u + s))
    · intro i s u
      simp
  · intro i
    have hfn : (fun s ↦
        (dieselElectricWithSeparableSystem cShared cDiesel cElec cSep).cost₁ i s 0) =
        fun s ↦ cShared i (s + 0) + cDiesel i s := by
      ext s
      rw [dieselElectricWithSeparableSystem_cost₁, dieselSublinkCost_def]
    rw [hfn]
    exact ((hcCd i).continuous.comp (continuous_id.add continuous_const)).add (hdCont i)
  · intro i
    have hmap : Function.uncurry
        ((dieselElectricWithSeparableSystem cShared cDiesel cElec cSep).cost₂ i) =
        fun p : ℝ × ℝ ↦ cShared i (p.2 + p.1) + cElec i p.1 := by
      ext ⟨xE, xD⟩
      rw [Function.uncurry_apply_pair, dieselElectricWithSeparableSystem_cost₂,
        electricSublinkCost_def]
    rw [hmap]
    exact ((hcCd i).comp (contDiff_snd.add contDiff_fst)).add ((heCd i).comp contDiff_fst)
  · intro k
    have hfn : (dieselElectricWithSeparableSystem cShared cDiesel cElec cSep).cost₃ k =
        cSep k := by
      ext s
      rw [dieselElectricWithSeparableSystem_cost₃]
    rw [hfn]
    exact hsCont k

/-- Section 5 display discrepancy counterexample 1 (`Revised_manuscript_v1.tex`, Sec. 5,
unnumbered display for `F(Δx)`): omitting `+ Δx_k` in the upper limit of the separable `A₃`
integral `∫_0^{x_k} c_k(s) ds` yields derivative `0` with respect to `Δx`, disagreeing with
`c_k(x_k + Δx_k) I_k`. -/
theorem errata_unshifted_third_sum_deriv_ne :
    let c : ℝ → ℝ := fun _ ↦ 1
    let x₀ : ℝ := 0
    let dir : ℝ := 1
    deriv (fun _ : ℝ ↦ ∫ s in (0 : ℝ)..x₀, c s) 0 ≠ c (x₀ + dir * 0) * dir := by
  dsimp only
  rw [deriv_const]
  norm_num

/-- Section 5 display discrepancy counterexample 2 (`Revised_manuscript_v1.tex`, Sec. 5,
eq. after line 399): for `c₁(u, v) = u^2 * v` and `c₂(v, u) = (1/3) * u^3`, the Jacobian
symmetry `∂₂c₂(v, u) = u^2 = ∂₂c₁(u, v)` holds, yet evaluating the integral with swapped
arguments `∫_0^v ∂₂c₁(s, u) ds` gives `v^3 / 3` rather than `c₁(u, v) - c₁(u, 0) = u^2 * v`. -/
theorem errata_swapped_partial_slot_counterexample :
    let c₁ : ℝ → ℝ → ℝ := fun u v ↦ u ^ 2 * v
    let dc₁_2 : ℝ → ℝ → ℝ := fun u _ ↦ u ^ 2
    (∫ s in (0 : ℝ)..(2 : ℝ), dc₁_2 s 1) ≠ c₁ 1 2 - c₁ 1 0 := by
  dsimp only
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 2, HasDerivAt (fun t ↦ t ^ 3 / 3) (s ^ 2) s := by
    intro s _
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 3) (((3 : ℕ) : ℝ) * s ^ (3 - 1) * 1) s :=
      (hasDerivAt_id' s).pow 3
    convert hp.div_const 3 using 1
    norm_num
  have hint : IntervalIntegrable (fun s : ℝ ↦ s ^ 2) MeasureTheory.volume 0 2 :=
    (continuous_pow 2).intervalIntegrable 0 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

end Papers.arxiv_2110_03832
