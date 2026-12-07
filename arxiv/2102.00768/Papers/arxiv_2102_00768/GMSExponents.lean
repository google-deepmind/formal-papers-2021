module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ali Hamza, Hatem Zaag, "The Blow-Up
   Rate for a Non-Scaling Invariant Semilinear Heat Equation", arXiv:2102.00768v2,
   https://arxiv.org/abs/2102.00768, DOI: https://doi.org/10.1007/s00205-022-01760-w. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.NonlinearParabolicRegularity.HeatMaximalMixedLp.MaximalRegularity
public import Papers.arxiv_2102_00768.LocalEnergy

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Single-Step GMS Maximal-Regularity Exponent Package and $H^1$ Slab Bootstrap

Establishes the open-slab similarity continuity bridge, Euclidean-ball and time-interval Hölder
inequalities, the Giga–Matsui–Sasayama (GMS) exponent selection lemma, and the single-step
$L^{2q}_{\mathrm{loc}} \to L^{2\tilde q}_{\mathrm{loc}}$ gradient bootstrap estimate for
similarity solutions of $\partial_t u = \Delta u + |u|^{p-1} u \log^a(2 + u^2)$.

## Main declarations

- `continuousOn_similarityTransform_Ioo`: open-slab continuity and `ContDiff ℝ 2` / `HasDerivAt`
  hypotheses required by `PDE.exists_localized_heat_timeDeriv_mixedLp_le`.
- `setIntegral_mul_le_rpow_ball`, `setIntegral_rpow_le_ball_of_le`,
  `setIntegral_mul_le_rpow_Icc`: Hölder and $L^{r_2} \hookrightarrow L^{r_1}$ inequalities on
  Euclidean balls and compact time intervals.
- `exists_gms_step_exponents`: existence of the GMS bootstrap exponent tuple
  $(\varepsilon_0, \lambda, \theta, m, \alpha, \alpha')$ for any step
  $q \le q' \le q + 1 / (p + 1)$ with $q \ge 2$.
- `gms_grad_l2_slab_step`: single-step $L^{2q}_{\mathrm{loc}}(B_{4R}) \to
  L^{2q'}_{\mathrm{loc}}(B_R)$ unit-slab gradient bootstrap preserving polynomial rate
  $\gamma = 0 \implies \mu_{\mathrm{in}} = 0 \implies \mu_{\mathrm{out}} = 0$.

## Source correspondence

Formalizes the single-step GMS maximal-regularity bootstrap of Section 2.2 (`\label{19dec3bis1}`,
`\eqref{equ:keyintWbis}`–`\eqref{116jan44iii1}`) in `main.tex`
(`arXiv:2102.00768v2`).

## Formalization notes

None.
-/

public section
noncomputable section

open Filter Gradient InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2102_00768

/-! ### Part 1: Open-slab regularity and Hölder / ball / interval integral inequalities -/

private lemma continuousAt_similarityTransform_subslab {N : ℕ} {p a T : ℝ} (hp : 1 < p)
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsSemilinearHeatBlowUpSol N p a T u)
    (x₀ : EuclideanSpace ℝ (Fin N)) {s_lo s_hi : ℝ} (hs_lo : 0 ≤ s_lo)
    (hsT : -Real.log T ≤ s_lo) {q : ℝ × EuclideanSpace ℝ (Fin N)}
    (hq : q ∈ Ioo s_lo s_hi ×ˢ univ) :
    let w := similarityTransform p a T x₀ u
    ContinuousAt (Function.uncurry w) q ∧
    ContinuousAt (Function.uncurry fun τ y ↦ deriv (fun r ↦ w r y) τ) q ∧
    ContinuousAt (Function.uncurry fun τ y ↦ ∇ (w τ) y) q ∧
    ContinuousAt (Function.uncurry fun τ y ↦ Δ (w τ) y) q := by
  intro w
  let a' : ℝ := (s_lo + q.1) / 2
  let b' : ℝ := (q.1 + s_hi) / 2
  have ⟨ha'_lt, hb'_gt, ha'0, ha'T⟩ : a' < q.1 ∧ q.1 < b' ∧ 0 < a' ∧ -Real.log T < a' := by
    dsimp only [a', b']; exact ⟨by linarith only [hq.1.1], by linarith only [hq.1.2],
      by linarith only [hs_lo, hq.1.1], by linarith only [hsT, hq.1.1]⟩
  obtain ⟨_, _, hsub_bd⟩ :=
    exists_subslab_bounds_similarityTransform hp hu ha'0 ha'T (ha'_lt.trans hb'_gt).le
  obtain ⟨_, hcw, hcgw, hclw, hcdw⟩ := hsub_bd x₀
  have hmem : Ioo a' b' ×ˢ univ ∈ 𝓝 q :=
    (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨ha'_lt, hb'_gt⟩, trivial⟩
  exact ⟨(hcw.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)).continuousAt hmem,
    (hcdw.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)).continuousAt hmem,
    (hcgw.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)).continuousAt hmem,
    (hclw.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)).continuousAt hmem⟩

/-- Continuity and classical regularity of `w = similarityTransform p a T x₀ u` on any open slab
`Ioo s_lo s_hi ×ˢ univ` with `0 ≤ s_lo` and `-Real.log T ≤ s_lo`, supplying all six regularity
hypotheses of `PDE.exists_localized_heat_timeDeriv_mixedLp_le`. -/
theorem continuousOn_similarityTransform_Ioo {N : ℕ} {p a T : ℝ} (hp : 1 < p)
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsSemilinearHeatBlowUpSol N p a T u)
    (x₀ : EuclideanSpace ℝ (Fin N)) {s_lo s_hi : ℝ} (hs_lo : 0 ≤ s_lo)
    (hsT : -Real.log T ≤ s_lo) (hsub : s_lo ≤ s_hi) :
    let w := similarityTransform p a T x₀ u
    ContinuousOn (Function.uncurry w) (Ioo s_lo s_hi ×ˢ univ) ∧
    ContinuousOn (Function.uncurry fun τ y ↦ deriv (fun r ↦ w r y) τ) (Ioo s_lo s_hi ×ˢ univ) ∧
    ContinuousOn (Function.uncurry fun τ y ↦ ∇ (w τ) y) (Ioo s_lo s_hi ×ˢ univ) ∧
    ContinuousOn (Function.uncurry fun τ y ↦ Δ (w τ) y) (Ioo s_lo s_hi ×ˢ univ) ∧
    (∀ τ ∈ Ioo s_lo s_hi, ContDiff ℝ 2 (w τ)) ∧
    (∀ τ ∈ Ioo s_lo s_hi, ∀ y, HasDerivAt (fun r ↦ w r y) (deriv (fun r ↦ w r y) τ) τ) := by
  intro w
  rcases eq_or_lt_of_le hsub with rfl | _
  · simp
  · have hopen : IsOpen (Ioo s_lo s_hi ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N)))) :=
      isOpen_Ioo.prod isOpen_univ
    have hs_at (q : ℝ × EuclideanSpace ℝ (Fin N)) (hq : q ∈ Ioo s_lo s_hi ×ˢ univ) :=
      continuousAt_similarityTransform_subslab hp hu x₀ hs_lo hsT hq
    refine ⟨hopen.continuousOn_iff.mpr fun q hq ↦ (hs_at q hq).1,
      hopen.continuousOn_iff.mpr fun q hq ↦ (hs_at q hq).2.1,
      hopen.continuousOn_iff.mpr fun q hq ↦ (hs_at q hq).2.2.1,
      hopen.continuousOn_iff.mpr fun q hq ↦ (hs_at q hq).2.2.2,
      fun τ hτ ↦ (contDiff_three_similarityTransform hp x₀ hu (hsT.trans_lt hτ.1)).of_le
        (by norm_num : (2 : WithTop ℕ∞) ≤ 3),
      fun τ hτ y ↦ (hasDerivAt_similarityTransform hp x₀ hu (hs_lo.trans_lt hτ.1)
        (hsT.trans_lt hτ.1) y).differentiableAt.hasDerivAt⟩

private lemma rpow_two_add_le {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    (a + b) ^ r ≤ 2 ^ r * (a ^ r + b ^ r) := by
  have h1 : a + b ≤ 2 * max a b := by linarith only [le_max_left a b, le_max_right a b]
  have h2 := Real.rpow_le_rpow (add_nonneg ha hb) h1 hr
  rw [Real.mul_rpow zero_le_two (le_max_of_le_left ha)] at h2
  have h3 : (max a b) ^ r ≤ a ^ r + b ^ r := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; linarith only [Real.rpow_nonneg ha r]
    · rw [max_eq_left hba]; linarith only [Real.rpow_nonneg hb r]
  exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))

private lemma rpow_four_add_le {a b c d r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hr : 0 ≤ r) :
    (a + b + c + d) ^ r ≤ 4 ^ r * (a ^ r + b ^ r + c ^ r + d ^ r) := by
  have h1 : (a + b + c + d) ^ r ≤ 2 ^ r * ((a + b) ^ r + (c + d) ^ r) := by
    rw [show a + b + c + d = (a + b) + (c + d) by ring]
    exact rpow_two_add_le (add_nonneg ha hb) (add_nonneg hc hd) hr
  refine h1.trans ((mul_le_mul_of_nonneg_left (add_le_add (rpow_two_add_le ha hb hr)
    (rpow_two_add_le hc hd hr)) (by positivity)).trans_eq ?_)
  rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow zero_le_two zero_le_two]; ring

private lemma rpow_le_one_add_rpow {x ρ q : ℝ} (hx : 0 ≤ x) (hρ0 : 0 ≤ ρ) (hρq : ρ ≤ q) :
    x ^ ρ ≤ 1 + x ^ q := by
  by_cases hx1 : x ≤ 1
  · linarith only [Real.rpow_le_one hx hx1 hρ0, Real.rpow_nonneg hx q]
  · linarith only [Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx1) hρq]

private lemma rpow_pow_le_two_mul_rpow {γ ρ q τ s : ℝ} (hγ : 0 ≤ γ) (hρ0 : 0 ≤ ρ) (hρq : ρ ≤ q)
    (hs1 : 1 ≤ s) (hτ0 : 0 < τ) (hτ2s : τ ≤ 2 * s) :
    (τ ^ γ) ^ ρ ≤ 2 ^ (γ * q) * s ^ (γ * q) := by
  rw [← Real.rpow_mul hτ0.le]
  exact ((Real.rpow_le_rpow hτ0.le hτ2s (mul_nonneg hγ hρ0)).trans_eq
    (Real.mul_rpow zero_le_two (zero_lt_one.trans_le hs1).le)).trans (mul_le_mul
    (Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_left hρq hγ))
    (Real.rpow_le_rpow_of_exponent_le hs1 (mul_le_mul_of_nonneg_left hρq hγ))
    (by positivity) (by positivity))

private lemma integrableOn_ball_of_continuous {N : ℕ} {R : ℝ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : Continuous f) : IntegrableOn f (Metric.ball 0 R) volume :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
    Metric.ball_subset_closedBall

private lemma continuousOn_setIntegral_ball_of_continuousOn {N : ℕ} {a b R : ℝ}
    {F : ℝ × EuclideanSpace ℝ (Fin N) → ℝ}
    (hF : ContinuousOn F (Icc a b ×ˢ Metric.closedBall 0 R)) :
    ContinuousOn (fun τ ↦ ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R, F (τ, y))
      (Icc a b) := by
  let B : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball 0 R
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) R)
    ).exists_bound_of_continuousOn hF
  intro s hs
  change Tendsto (fun τ ↦ ∫ y in B, F (τ, y)) (𝓝[Icc a b] s) (𝓝 (∫ y in B, F (s, y)))
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ max 0 M₀) ?_ ?_
    (integrableOn_const measure_ball_lt_top.ne) ?_
  · exact eventually_nhdsWithin_of_forall fun τ hτ ↦
      (hF.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy ↦ ⟨hτ, Metric.ball_subset_closedBall hy⟩).aestronglyMeasurable measurableSet_ball
  · refine eventually_nhdsWithin_of_forall fun τ hτ ↦ ?_
    rw [ae_restrict_iff' measurableSet_ball]
    exact ae_of_all _ fun y hy ↦
      (hM₀ (τ, y) ⟨hτ, Metric.ball_subset_closedBall hy⟩).trans (le_max_right 0 M₀)
  · rw [ae_restrict_iff' measurableSet_ball]
    exact ae_of_all _ fun y hy ↦
      (hF.comp (continuous_id.prodMk continuous_const).continuousOn
        fun τ hτ ↦ ⟨hτ, Metric.ball_subset_closedBall hy⟩) s hs

private lemma continuousOn_ball_rpow_rpow {N : ℕ} {a b R α β : ℝ}
    {F : ℝ × EuclideanSpace ℝ (Fin N) → ℝ}
    (hF : ContinuousOn F (Icc a b ×ˢ Metric.closedBall 0 R)) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ContinuousOn (fun τ ↦
      (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R, (F (τ, y)) ^ α) ^ β) (Icc a b) :=
  (continuousOn_setIntegral_ball_of_continuousOn
    (hF.rpow_const fun _ _ ↦ Or.inr hα)).rpow_const fun _ _ ↦ Or.inr hβ

private lemma continuousOn_ball_sq_rpow {N : ℕ} {a b R β : ℝ}
    {F : ℝ × EuclideanSpace ℝ (Fin N) → ℝ}
    (hF : ContinuousOn F (Icc a b ×ˢ Metric.closedBall 0 R)) (hβ : 0 ≤ β) :
    ContinuousOn (fun τ ↦
      (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R, (F (τ, y)) ^ 2) ^ β) (Icc a b) :=
  (continuousOn_setIntegral_ball_of_continuousOn (hF.pow 2)).rpow_const fun _ _ ↦ Or.inr hβ

private lemma setIntegral_Icc_split3 {f : ℝ → ℝ} {s : ℝ}
    (hc : ContinuousOn f (Icc (s - 1) (s + 2))) :
    ∫ τ in Icc (s - 1) (s + 2), f τ =
      (∫ τ in Icc (s - 1) s, f τ) + (∫ τ in Icc s (s + 1), f τ) +
        (∫ τ in Icc (s + 1) (s + 2), f τ) := by
  have hsub (a b : ℝ) (hab : a ≤ b) (hs : Icc a b ⊆ Icc (s - 1) (s + 2)) :
      IntervalIntegrable f volume a b := (hc.mono (by rwa [uIcc_of_le hab])).intervalIntegrable
  have hi1 := hsub (s - 1) s (by linarith only) (Icc_subset_Icc_right (by linarith only))
  have hi2 := hsub s (s + 1) (by linarith only)
    (Icc_subset_Icc (by linarith only) (by linarith only))
  have hi3 := hsub (s + 1) (s + 2) (by linarith only) (Icc_subset_Icc_left (by linarith only))
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith only : s - 1 ≤ s + 2),
    ← intervalIntegral.integral_add_adjacent_intervals hi1 (hi2.trans hi3),
    ← intervalIntegral.integral_add_adjacent_intervals hi2 hi3,
    intervalIntegral.integral_of_le (by linarith only : s - 1 ≤ s),
    intervalIntegral.integral_of_le (by linarith only : s ≤ s + 1),
    intervalIntegral.integral_of_le (by linarith only : s + 1 ≤ s + 2)]
  simp_rw [← MeasureTheory.integral_Icc_eq_integral_Ioc]; ring

/-- Hölder's inequality on `Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R` for nonnegative
functions continuous on `Metric.closedBall 0 R`. -/
theorem setIntegral_mul_le_rpow_ball {N : ℕ} {R p₁ p₂ : ℝ} (hpq : p₁.HolderConjugate p₂)
    {f g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_nn : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R, 0 ≤ f y)
    (hg_nn : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R, 0 ≤ g y)
    (hf_cont : ContinuousOn f (Metric.closedBall 0 R))
    (hg_cont : ContinuousOn g (Metric.closedBall 0 R)) :
    ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R, f y * g y ≤
      (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R, (f y) ^ p₁) ^ (1 / p₁) *
        (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R, (g y) ^ p₂) ^ (1 / p₂) :=
  integral_mul_le_Lp_mul_Lq_of_nonneg hpq ((ae_restrict_mem measurableSet_ball).mono hf_nn)
    ((ae_restrict_mem measurableSet_ball).mono hg_nn)
    (hf_cont.memLp_restrict_of_subset_isCompact (isCompact_closedBall 0 R)
      measurableSet_ball Metric.ball_subset_closedBall _)
    (hg_cont.memLp_restrict_of_subset_isCompact (isCompact_closedBall 0 R)
      measurableSet_ball Metric.ball_subset_closedBall _)

/-- $L^{r_2}(B_R) \hookrightarrow L^{r_1}(B_R)$ embedding for $0 < r_1 \le r_2$ on Euclidean
balls for nonnegative functions continuous on `Metric.closedBall 0 R`. -/
theorem setIntegral_rpow_le_ball_of_le {N : ℕ} {R r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂)
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_nn : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R, 0 ≤ f y)
    (hf_cont : ContinuousOn f (Metric.closedBall 0 R)) :
    ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R, (f y) ^ r₁ ≤
      (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R)) ^ (1 - r₁ / r₂) *
        (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R, (f y) ^ r₂) ^ (r₁ / r₂) := by
  let B : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball 0 R
  rcases eq_or_lt_of_le hr with rfl | hlt
  · rw [div_self hr₁.ne', sub_self, Real.rpow_zero, one_mul, Real.rpow_one]
  · have hr₂ : 0 < r₂ := hr₁.trans hlt
    have hdiff : 0 < r₂ - r₁ := sub_pos.mpr hlt
    let p₁ : ℝ := r₂ / r₁
    let p₂ : ℝ := r₂ / (r₂ - r₁)
    have hpq : p₁.HolderConjugate p₂ :=
      { inv_add_inv_eq_inv := by
          dsimp only [p₁, p₂]; field_simp [hr₁.ne', hdiff.ne', hr₂.ne']; ring
        left_pos := div_pos hr₂ hr₁
        right_pos := div_pos hr₂ hdiff }
    have hholder := setIntegral_mul_le_rpow_ball hpq
      (f := fun y ↦ (f y) ^ r₁) (g := fun _ ↦ (1 : ℝ))
      (fun y hy ↦ Real.rpow_nonneg (hf_nn y hy) r₁) (fun _ _ ↦ zero_le_one)
      (hf_cont.rpow_const fun _ _ ↦ Or.inr hr₁.le) continuousOn_const
    have hf_pow : ∫ y in B, ((f y) ^ r₁) ^ p₁ = ∫ y in B, (f y) ^ r₂ := by
      refine setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
      rw [← Real.rpow_mul (hf_nn y hy)]; congr 1; dsimp only [p₁]; field_simp [hr₁.ne']
    have hg_pow : ∫ _ in B, (1 : ℝ) ^ p₂ = volume.real B := by
      simp_rw [Real.one_rpow]; rw [setIntegral_const, smul_eq_mul, mul_one]
    have hp₁_eq : 1 / p₁ = r₁ / r₂ := by dsimp only [p₁]; field_simp [hr₁.ne', hr₂.ne']
    have hp₂_eq : 1 / p₂ = 1 - r₁ / r₂ := by dsimp only [p₂]; field_simp [hdiff.ne', hr₂.ne']
    simp_rw [mul_one] at hholder
    rw [hf_pow, hg_pow, hp₁_eq, hp₂_eq, mul_comm] at hholder; exact hholder

/-- Hölder's inequality on `Icc a b` for nonnegative continuous functions on `Icc a b`. -/
theorem setIntegral_mul_le_rpow_Icc {a b p₁ p₂ : ℝ} (hpq : p₁.HolderConjugate p₂)
    {f g : ℝ → ℝ} (hf_nn : ∀ τ ∈ Icc a b, 0 ≤ f τ) (hg_nn : ∀ τ ∈ Icc a b, 0 ≤ g τ)
    (hf_cont : ContinuousOn f (Icc a b)) (hg_cont : ContinuousOn g (Icc a b)) :
    ∫ τ in Icc a b, f τ * g τ ≤
      (∫ τ in Icc a b, (f τ) ^ p₁) ^ (1 / p₁) *
        (∫ τ in Icc a b, (g τ) ^ p₂) ^ (1 / p₂) :=
  integral_mul_le_Lp_mul_Lq_of_nonneg hpq ((ae_restrict_mem measurableSet_Icc).mono hf_nn)
    ((ae_restrict_mem measurableSet_Icc).mono hg_nn)
    (hf_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Icc Subset.rfl _)
    (hg_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Icc Subset.rfl _)

/-! ### Part 2: GMS single-step exponent selection -/

/-- Existence of the GMS single-step maximal-regularity exponent tuple
`(ε₀, lam, θ, m, α, α')` for `1 < p`, `2 ≤ q`, and `q ≤ q' ≤ q + 1 / (p + 1)`. -/
theorem exists_gms_step_exponents {p q q' : ℝ} (hp : 1 < p) (hq : 2 ≤ q) (hq' : q ≤ q')
    (hq'_hi : q' ≤ q + 1 / (p + 1)) :
    ∃ ε₀ lam θ m α α' : ℝ,
      ε₀ ∈ Ioo 0 (min (1 / p) ((p - 1) / 2)) ∧
      let β := p + 1 - ε₀
      let r := (p + 1 - ε₀ * p) / p
      let ε' := p * (p - 1) * ε₀ / (p + 1 - ε₀ * p)
      let lam' := lam / (lam - 1)
      (1 < r ∧ r < 2 ∧ r < β ∧ 2 < β ∧ ε' ∈ Ioo 0 (p - 1) ∧ (p + ε') * r = β) ∧
      (2 ≤ lam ∧ lam < β - (β - 2) / (q + 1) ∧ 1 < lam' ∧ r < lam' ∧ lam' < 2 ∧
        1 / lam + 1 / lam' = 1) ∧
      (θ ∈ Ioo 0 1 ∧ 1 / lam' = (1 - θ) / 2 + θ / r) ∧
      (1 < α ∧ 1 < α' ∧ 1 / α + 1 / α' = 1 ∧ q' * (1 - θ) * α = 2 ∧ q' * θ * α' = m) ∧
      (1 < m ∧ m / 2 < q ∧ m / β < q ∧ p * m / (p + 1 - ε₀ * p) < q) := by
  have ⟨hp0, hp1, hpm, hq0, hq1, hq'0⟩ :
      0 < p ∧ 0 < p + 1 ∧ 0 < p - 1 ∧ 0 < q ∧ 0 < q + 1 ∧ 0 < q' :=
    ⟨by linarith only [hp], by linarith only [hp], sub_pos.mpr hp,
      by linarith only [hq], by linarith only [hq], by linarith only [hq, hq']⟩
  have hp1_inv_lt : 1 / (p + 1) < 1 / 2 := by
    rw [one_div, one_div, inv_lt_inv₀ hp1 two_pos]; linarith only [hp]
  have hq'_lt_q1 : q' < q + 1 := by linarith only [hq'_hi, hp1_inv_lt]
  have hden0 : 0 < p * q + q + 2 - q' := by
    have hpq_ge : q < p * q := lt_mul_of_one_lt_left hq0 hp
    linarith only [hpq_ge, hq'_lt_q1, hq0]
  have ⟨hpq1_pos, hpqq2_pos⟩ : 0 < p * q + 1 ∧ 0 < p * q + q + 2 :=
    ⟨by nlinarith only [hp, hq], by nlinarith only [hp, hq]⟩
  let β_fn : ℝ → ℝ := fun ε ↦ p + 1 - ε
  let r_fn : ℝ → ℝ := fun ε ↦ (p + 1 - ε * p) / p
  let lam_fn : ℝ → ℝ := fun ε ↦ (q * (p + 1 - ε) + 2) / (q + 1) - ε
  let lam'_fn : ℝ → ℝ := fun ε ↦ lam_fn ε / (lam_fn ε - 1)
  let θ_fn : ℝ → ℝ := fun ε ↦ (1 / lam'_fn ε - 1 / 2) / (1 / r_fn ε - 1 / 2)
  let α_fn : ℝ → ℝ := fun ε ↦ 2 / (q' * (1 - θ_fn ε))
  let α'_fn : ℝ → ℝ := fun ε ↦ α_fn ε / (α_fn ε - 1)
  let m_fn : ℝ → ℝ := fun ε ↦ q' * θ_fn ε * α'_fn ε
  have hβ0 : β_fn 0 = p + 1 := by dsimp only [β_fn]; ring
  have hr0 : r_fn 0 = (p + 1) / p := by dsimp only [r_fn]; ring
  have hlam0 : lam_fn 0 = (p * q + q + 2) / (q + 1) := by dsimp only [lam_fn]; ring
  have hlam0_sub1 : lam_fn 0 - 1 = (p * q + 1) / (q + 1) := by
    rw [hlam0]; field_simp [hq1.ne']; ring
  have hlam'0 : lam'_fn 0 = (p * q + q + 2) / (p * q + 1) := by
    dsimp only [lam'_fn]; rw [hlam0_sub1, hlam0]; field_simp [hq1.ne', hpq1_pos.ne']
  have hr0_sub : 1 / r_fn 0 - 1 / 2 = (p - 1) / (2 * (p + 1)) := by
    rw [hr0]; field_simp [hp0.ne', hp1.ne']; ring
  have hθ0 : θ_fn 0 = q * (p + 1) / (p * q + q + 2) := by
    dsimp only [θ_fn]; rw [hlam'0, hr0_sub]
    field_simp [hpq1_pos.ne', hpqq2_pos.ne', hpm.ne', hp1.ne']; ring
  have hθ0_sub1 : 1 - θ_fn 0 = 2 / (p * q + q + 2) := by
    rw [hθ0]; field_simp [hpqq2_pos.ne']; ring
  have hα0 : α_fn 0 = (p * q + q + 2) / q' := by
    dsimp only [α_fn]; rw [hθ0_sub1]; field_simp [hq'0.ne', hpqq2_pos.ne']
  have hα0_sub1 : α_fn 0 - 1 = (p * q + q + 2 - q') / q' := by rw [hα0]; field_simp [hq'0.ne']
  have hα'0 : α'_fn 0 = (p * q + q + 2) / (p * q + q + 2 - q') := by
    dsimp only [α'_fn]; rw [hα0_sub1, hα0]; field_simp [hq'0.ne', hden0.ne']
  have hm0 : m_fn 0 = q * q' * (p + 1) / (p * q + q + 2 - q') := by
    dsimp only [m_fn]; rw [hθ0, hα'0]; field_simp [hpqq2_pos.ne', hden0.ne']
  have hc_β : ContinuousAt β_fn 0 := continuousAt_const.sub continuousAt_id
  have hc_r : ContinuousAt r_fn 0 :=
    (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).div_const p
  have hc_lam : ContinuousAt lam_fn 0 :=
    (((continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).add
      continuousAt_const).div_const (q + 1)).sub continuousAt_id
  have hc_lam' : ContinuousAt lam'_fn 0 :=
    hc_lam.div (hc_lam.sub continuousAt_const) (by rw [hlam0_sub1]; positivity)
  have hc_θ : ContinuousAt θ_fn 0 :=
    ((continuousAt_const.div hc_lam' (by rw [hlam'0]; positivity)).sub continuousAt_const).div
      ((continuousAt_const.div hc_r (by rw [hr0]; positivity)).sub continuousAt_const)
      (by rw [hr0_sub]; positivity)
  have hc_α : ContinuousAt α_fn 0 :=
    continuousAt_const.div (continuousAt_const.mul (continuousAt_const.sub hc_θ))
      (by rw [hθ0_sub1]; positivity)
  have hc_α' : ContinuousAt α'_fn 0 :=
    hc_α.div (hc_α.sub continuousAt_const) (by rw [hα0_sub1]; positivity)
  have hc_m : ContinuousAt m_fn 0 := (continuousAt_const.mul hc_θ).mul hc_α'
  have hc_m_β : ContinuousAt (fun ε ↦ m_fn ε / β_fn ε) 0 :=
    hc_m.div hc_β (by rw [hβ0]; positivity)
  have hc_pm_r : ContinuousAt (fun ε ↦ p * m_fn ε / (p + 1 - ε * p)) 0 :=
    (continuousAt_const.mul hc_m).div
      (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)) (by norm_num; positivity)
  have hq'p1 : q' * (p + 1) ≤ q * (p + 1) + 1 := by
    have h1 := mul_le_mul_of_nonneg_right hq'_hi hp1.le
    rwa [add_mul, one_div_mul_cancel hp1.ne'] at h1
  have h2q' : 2 * q' < 2 * q + 1 := by linarith only [hq'_hi, hp1_inv_lt]
  have hm0_gt1 : 1 < m_fn 0 := by
    rw [hm0, one_lt_div hden0]
    nlinarith only [hp, hq, hq', mul_le_mul_of_nonneg_right (by nlinarith only [hq, hq'] :
      2 * q ≤ q * q') hp1.le]
  have hm0_half : m_fn 0 / 2 < q := by
    rw [hm0, div_lt_iff₀ two_pos, div_lt_iff₀ hden0]
    have h_pq : 2 * q < 2 * (p * q) := by nlinarith only [hp, hq]
    nlinarith only [hq0, hq'p1, h2q', h_pq, (by ring : q * q' * (p + 1) = q * (q' * (p + 1))),
      (by ring : 2 * q * (p * q + q + 2 - q') = q * (2 * (p * q) + 2 * q + 4 - 2 * q'))]
  have hm0_β : m_fn 0 / β_fn 0 < q := by
    rw [hm0, hβ0, div_div, mul_div_mul_right _ _ hp1.ne', div_lt_iff₀ hden0]
    nlinarith only [hq0, h2q', (by nlinarith only [hp, hq] : q < p * q)]
  have hpm0_r : p * m_fn 0 / (p + 1 - 0 * p) < q := by
    rw [zero_mul, sub_zero, hm0, div_lt_iff₀ hp1, mul_div_assoc', div_lt_iff₀ hden0]
    have hA := mul_le_mul_of_nonneg_left hq'p1 (by positivity : 0 ≤ p * q)
    have hB := mul_le_mul_of_nonneg_left hq'p1 hq0.le
    nlinarith only [hp0, hq0, hp, hq, hA, hB,
      (by ring : p * (q * q' * (p + 1)) = p * q * (q' * (p + 1))),
      (by ring : q * (p + 1) * (p * q + q + 2 - q') =
        p * q * (p * q + q + 2) + q * (p * q + q + 2) - q * (q' * (p + 1)))]
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ),
      (1 < r_fn ε ∧ r_fn ε < 2 ∧ r_fn ε < β_fn ε ∧ 2 < β_fn ε) ∧
      (2 < lam_fn ε ∧ 1 < lam'_fn ε ∧ r_fn ε < lam'_fn ε ∧ lam'_fn ε < 2) ∧
      (0 < θ_fn ε ∧ θ_fn ε < 1 ∧ 1 < α_fn ε) ∧
      (1 < m_fn ε ∧ m_fn ε / 2 < q ∧ m_fn ε / β_fn ε < q ∧
        p * m_fn ε / (p + 1 - ε * p) < q) := by
    filter_upwards
      [hc_r.eventually (Ioi_mem_nhds
        (by rw [hr0, one_lt_div hp0]; linarith only [hp] : 1 < r_fn 0)),
       hc_r.eventually (Iio_mem_nhds
        (by rw [hr0, div_lt_iff₀ hp0]; linarith only [hp] : r_fn 0 < 2)),
       (hc_r.prodMk hc_β).eventually ((isOpen_lt continuous_fst continuous_snd).mem_nhds
        (by change r_fn 0 < β_fn 0; rw [hr0, hβ0, div_lt_iff₀ hp0]; nlinarith only [hp])),
       hc_β.eventually (Ioi_mem_nhds (by rw [hβ0]; linarith only [hp] : 2 < β_fn 0)),
       hc_lam.eventually (Ioi_mem_nhds
        (by rw [hlam0, lt_div_iff₀ hq1]; nlinarith only [hp, hq] : 2 < lam_fn 0)),
       hc_lam'.eventually (Ioi_mem_nhds
        (by rw [hlam'0, one_lt_div hpq1_pos]; linarith only [hq0] : 1 < lam'_fn 0)),
       (hc_r.prodMk hc_lam').eventually ((isOpen_lt continuous_fst continuous_snd).mem_nhds
        (by change r_fn 0 < lam'_fn 0
            rw [hr0, hlam'0, div_lt_div_iff₀ hp0 hpq1_pos]; nlinarith only [hp])),
       hc_lam'.eventually (Iio_mem_nhds
        (by rw [hlam'0, div_lt_iff₀ hpq1_pos]; nlinarith only [hp, hq] : lam'_fn 0 < 2)),
       hc_θ.eventually (Ioi_mem_nhds (by rw [hθ0]; positivity : 0 < θ_fn 0)),
       hc_θ.eventually (Iio_mem_nhds
        (by rw [hθ0, div_lt_one hpqq2_pos]; linarith only [hp, hq] : θ_fn 0 < 1)),
       hc_α.eventually (Ioi_mem_nhds (by
        change 1 < α_fn 0
        rw [hα0, one_lt_div hq'0]
        have : 1 < p * q := by nlinarith only [hp, hq]
        linarith only [hq'_lt_q1, this])),
       hc_m.eventually (Ioi_mem_nhds hm0_gt1),
       (hc_m.div_const 2).eventually (Iio_mem_nhds hm0_half),
       hc_m_β.eventually (Iio_mem_nhds hm0_β),
       hc_pm_r.eventually (Iio_mem_nhds hpm0_r)]
      with ε h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    exact ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7, h8⟩, ⟨h9, h10, h11⟩, ⟨h12, h13, h14, h15⟩⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  let ε_cap : ℝ := min (1 / p) ((p - 1) / 2)
  have hε_cap_pos : 0 < ε_cap := lt_min (one_div_pos.mpr hp0) (half_pos hpm)
  let ε₀ : ℝ := min (δ / 2) (ε_cap / 2)
  have ⟨hε₀_pos, hε₀_cap⟩ : 0 < ε₀ ∧ ε₀ < ε_cap :=
    ⟨lt_min (half_pos hδ_pos) (half_pos hε_cap_pos),
      (min_le_right _ _).trans_lt (half_lt_self hε_cap_pos)⟩
  obtain ⟨⟨hr_gt1, hr_lt2, hr_ltβ, hβ_gt2⟩, ⟨hlam_gt2, hlam'_gt1, hr_ltlam', hlam'_lt2⟩,
    ⟨hθ_pos, hθ_lt1, hα_gt1⟩, ⟨hm_gt1, hm_half, hm_β, hpm_r⟩⟩ :=
    hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hε₀_pos]
           exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos))
  refine ⟨ε₀, lam_fn ε₀, θ_fn ε₀, m_fn ε₀, α_fn ε₀, α'_fn ε₀, ⟨hε₀_pos, hε₀_cap⟩, ?_⟩
  intro β r ε' lam'
  have hεp_lt1 : ε₀ * p < 1 := (lt_div_iff₀ hp0).mp (hε₀_cap.trans_le (min_le_left _ _))
  have hden_r : 0 < p + 1 - ε₀ * p := by linarith only [hp, hεp_lt1]
  have hε'_lt : ε' < p - 1 := by
    dsimp only [ε']; rw [div_lt_iff₀ hden_r]
    nlinarith only [hpm, (by linarith only [hp, hεp_lt1] : p * ε₀ < p + 1 - ε₀ * p)]
  have hprod_eq : (p + ε') * r = β := by
    dsimp only [ε', r, β]
    conv_lhs => lhs; lhs; rw [← mul_div_cancel_right₀ p hden_r.ne']
    rw [← add_div, div_mul_div_cancel₀ hden_r.ne', div_eq_iff hp0.ne']; ring
  have hlam_lt : lam_fn ε₀ < β - (β - 2) / (q + 1) := by
    dsimp only [lam_fn, β]
    have hid : (q * (p + 1 - ε₀) + 2) / (q + 1) =
        (p + 1 - ε₀) - ((p + 1 - ε₀) - 2) / (q + 1) := by field_simp [hq1.ne']; ring
    linarith only [hid, hε₀_pos]
  have hlam_conj : 1 / lam_fn ε₀ + 1 / lam' = 1 := by
    dsimp only [lam']
    field_simp [(sub_pos.mpr (by linarith only [hlam_gt2] : 1 < lam_fn ε₀)).ne',
      (by linarith only [hlam_gt2] : lam_fn ε₀ ≠ 0)]; ring
  have hθ_interp : 1 / lam' = (1 - θ_fn ε₀) / 2 + θ_fn ε₀ / r := by
    have h1 : 1 / r - 1 / 2 ≠ 0 :=
      sub_ne_zero.mpr ((one_div_lt_one_div two_pos (by linarith only [hr_gt1])).mpr hr_lt2).ne'
    dsimp only [θ_fn]
    rw [show (1 - (1 / lam' - 1 / 2) / (1 / r - 1 / 2)) / 2 +
        ((1 / lam' - 1 / 2) / (1 / r - 1 / 2)) / r =
        1 / 2 + ((1 / lam' - 1 / 2) / (1 / r - 1 / 2)) * (1 / r - 1 / 2) by ring,
      div_mul_cancel₀ _ h1]; ring
  have hα'_gt1 : 1 < α'_fn ε₀ := by
    dsimp only [α'_fn]; rw [one_lt_div (sub_pos.mpr hα_gt1)]; linarith only [hα_gt1]
  have hα_conj : 1 / α_fn ε₀ + 1 / α'_fn ε₀ = 1 := by
    dsimp only [α'_fn]
    field_simp [(sub_pos.mpr hα_gt1).ne', (by linarith only [hα_gt1] : α_fn ε₀ ≠ 0)]; ring
  have hα_eq : q' * (1 - θ_fn ε₀) * α_fn ε₀ = 2 := by
    dsimp only [α_fn]; field_simp [mul_ne_zero hq'0.ne' (sub_pos.mpr hθ_lt1).ne']
  exact ⟨⟨hr_gt1, hr_lt2, hr_ltβ, hβ_gt2, ⟨by dsimp only [ε']; positivity, hε'_lt⟩, hprod_eq⟩,
    ⟨hlam_gt2.le, hlam_lt, hlam'_gt1, hr_ltlam', hlam'_lt2, hlam_conj⟩,
    ⟨⟨hθ_pos, hθ_lt1⟩, hθ_interp⟩,
    ⟨hα_gt1, hα'_gt1, hα_conj, hα_eq, rfl⟩, ⟨hm_gt1, hm_half, hm_β, hpm_r⟩⟩

/-! ### Part 3: Auxiliary slab bounds and single-step GMS bootstrap -/

private lemma similarityTransform_ball_deriv_sq_slab_le {N : ℕ} {p a T γ S₀ K R s : ℝ}
    (hp : 1 < p) (hS₀ : 1 ≤ S₀)
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsSemilinearHeatBlowUpSol N p a T u)
    (hbds : HasGlobalSimilarityBounds N p a T γ S₀ K u)
    (hs : max (1 - Real.log T) S₀ ≤ s) :
    let w := similarityTransform p a T
    ∀ x₀ : EuclideanSpace ℝ (Fin N),
      ∫ τ in Icc s (s + 1),
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (2 * R),
          (deriv (fun r ↦ w x₀ u r y) τ) ^ 2 ≤ Real.exp (R ^ 2) * K * s ^ γ := by
  intro w x₀
  have hs1 : 1 ≤ s := hS₀.trans ((le_max_right (1 - Real.log T) S₀).trans hs)
  have ⟨hs0, hsT⟩ : 0 < s ∧ -Real.log T < s :=
    ⟨by linarith only [hs1], by linarith only [le_max_left (1 - Real.log T) S₀, hs]⟩
  obtain ⟨_, _, hsub_bd⟩ :=
    exists_subslab_bounds_similarityTransform hp hu hs0 hsT (le_add_of_nonneg_right zero_le_one)
  obtain ⟨_, _, _, _, hdt_c⟩ := hsub_bd x₀
  have hdt_sq_c := continuousOn_ball_sq_rpow
    (hdt_c.mono (prod_mono Subset.rfl (subset_univ _))) (R := 2 * R) one_pos.le
  have hsum_c : ContinuousOn (fun τ ↦
      Real.exp (R ^ 2) * ∫ y, (‖∇ (w x₀ u τ) y‖ ^ 2 +
        (deriv (fun r ↦ w x₀ u r y) τ) ^ 2 + (w x₀ u τ y) ^ 2) * gaussianWeight y)
      (Icc s (s + 1)) := by
    have hs_le : s ≤ s + 1 := le_add_of_nonneg_right zero_le_one
    refine ((continuousOn_const (c := Real.exp (R ^ 2))).mul
      (((continuousOn_integral_grad_w_sq_gaussianWeight hp x₀ hu hs0 hsT hs_le).add
        (continuousOn_integral_deriv_w_sq_gaussianWeight hp x₀ hu hs0 hsT hs_le)).add
        (continuousOn_integral_w_sq_gaussianWeight hp x₀ hu hs0 hsT hs_le))).congr
      fun τ hτ ↦ ?_
    have ⟨hτ0, hτT⟩ : 0 < τ ∧ -Real.log T < τ := ⟨hs0.trans_le hτ.1, hsT.trans_le hτ.1⟩
    have hi1 := integrable_grad_w_sq_gaussianWeight hp x₀ hu hτ0 hτT
    have hi2 := integrable_deriv_w_sq_gaussianWeight hp x₀ hu hτ0 hτT
    have hi3 := integrable_w_sq_gaussianWeight hp x₀ hu hτ0 hτT
    have h12 := integral_add hi1 hi2
    have h123 := integral_add (hi1.add hi2) hi3
    dsimp only [Pi.mul_apply, Pi.add_apply] at h123 ⊢
    rw [← h12, ← h123]; congr 1
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only [w]; ring
  have hpt : ∀ τ ∈ Icc s (s + 1),
      (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (2 * R),
        (deriv (fun r ↦ w x₀ u r y) τ) ^ 2) ≤
      Real.exp (R ^ 2) * ∫ y, (‖∇ (w x₀ u τ) y‖ ^ 2 +
        (deriv (fun r ↦ w x₀ u r y) τ) ^ 2 + (w x₀ u τ y) ^ 2) * gaussianWeight y := by
    intro τ hτ
    have ⟨hτ0, hτT⟩ : 0 < τ ∧ -Real.log T < τ := ⟨hs0.trans_le hτ.1, hsT.trans_le hτ.1⟩
    have hi_dt := integrable_deriv_w_sq_gaussianWeight hp x₀ hu hτ0 hτT
    have hi_sum : Integrable (fun y ↦ (‖∇ (w x₀ u τ) y‖ ^ 2 +
        (deriv (fun r ↦ w x₀ u r y) τ) ^ 2 + (w x₀ u τ y) ^ 2) * gaussianWeight y) :=
      (((integrable_grad_w_sq_gaussianWeight hp x₀ hu hτ0 hτT).add hi_dt).add
        (integrable_w_sq_gaussianWeight hp x₀ hu hτ0 hτT)).congr
        (ae_of_all _ fun y ↦ by dsimp only [Pi.add_apply]; ring)
    have h1 : ∫ y in Metric.ball 0 (2 * R), (deriv (fun r ↦ w x₀ u r y) τ) ^ 2 ≤
        ∫ y in Metric.ball 0 (2 * R),
          Real.exp (R ^ 2) * ((deriv (fun r ↦ w x₀ u r y) τ) ^ 2 * gaussianWeight y) := by
      refine setIntegral_mono_on (integrableOn_ball_of_continuous (R := 2 * R)
        ((contDiff_one_deriv_similarityTransform hp x₀ hu hτ0 hτT).continuous.pow 2))
        (hi_dt.const_mul _).integrableOn measurableSet_ball fun y hy ↦ ?_
      rw [mem_ball_zero_iff] at hy
      have hgw : 1 ≤ Real.exp (R ^ 2) * gaussianWeight y := by
        rw [gaussianWeight_def, ← Real.exp_add, Real.one_le_exp_iff]
        linarith only [pow_le_pow_left₀ (norm_nonneg _) hy.le 2]
      linarith only [mul_le_mul_of_nonneg_left hgw (sq_nonneg (deriv (fun r ↦ w x₀ u r y) τ))]
    have h2 : ∫ y in Metric.ball 0 (2 * R),
          Real.exp (R ^ 2) * ((deriv (fun r ↦ w x₀ u r y) τ) ^ 2 * gaussianWeight y) ≤
        Real.exp (R ^ 2) * ∫ y, (deriv (fun r ↦ w x₀ u r y) τ) ^ 2 * gaussianWeight y := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hi_dt (ae_of_all _ fun y ↦
        mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le)) (Real.exp_pos _).le
    refine h1.trans (h2.trans (mul_le_mul_of_nonneg_left (integral_mono hi_dt hi_sum fun y ↦
      mul_le_mul_of_nonneg_right ?_ (gaussianWeight_pos y).le) (Real.exp_pos _).le))
    linarith only [sq_nonneg ‖∇ (w x₀ u τ) y‖, sq_nonneg (w x₀ u τ y)]
  simp_rw [Real.rpow_one] at hdt_sq_c
  have hmono := setIntegral_mono_on (hdt_sq_c.integrableOn_Icc (μ := volume))
    (hsum_c.integrableOn_Icc (μ := volume)) measurableSet_Icc hpt
  rw [integral_const_mul] at hmono
  obtain ⟨_, _, hgb⟩ := (hasGlobalSimilarityBounds_iff N p a T γ S₀ K u).mp hbds
  obtain ⟨_, _, hgb3, _, _, _⟩ := hgb x₀ hs
  have hmul := mul_le_mul_of_nonneg_left hgb3 (Real.exp_pos (R ^ 2)).le
  dsimp only [w] at hmono hmul ⊢; linarith only [hmono, hmul]

private lemma ball_lbeta_rpow_le_of_h14 {N : ℕ} {p a T γ R β K₁₄ ρ q s τ : ℝ}
    (hγ : 0 ≤ γ) (hK₁₄ : 0 < K₁₄) (hρ0 : 0 ≤ ρ) (hρq : ρ ≤ q)
    (hs1 : 1 ≤ s) (hτ0 : 0 < τ) (hτ2s : τ ≤ 2 * s)
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (x₀ : EuclideanSpace ℝ (Fin N))
    (h_14 : let w := similarityTransform p a T x₀ u
      ∫ y in Metric.ball 0 (2 * R), |w τ y| ^ β ≤
        K₁₄ * ((∫ y in Metric.ball 0 (4 * R), ‖∇ (w τ) y‖ ^ 2) + τ ^ γ)) :
    let w := similarityTransform p a T x₀ u
    (∫ y in Metric.ball 0 (2 * R), |w τ y| ^ β) ^ ρ ≤
      (2 * K₁₄) ^ ρ * ((∫ y in Metric.ball 0 (4 * R), ‖∇ (w τ) y‖ ^ 2) ^ ρ +
        2 ^ (γ * q) * s ^ (γ * q)) := by
  intro w
  have hnn_g : 0 ≤ ∫ y in Metric.ball 0 (4 * R), ‖∇ (w τ) y‖ ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
  have hp1 := Real.rpow_le_rpow
    (setIntegral_nonneg measurableSet_ball fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) β) h_14 hρ0
  rw [Real.mul_rpow hK₁₄.le (add_nonneg hnn_g (Real.rpow_nonneg hτ0.le γ))] at hp1
  have hp2 := rpow_two_add_le hnn_g (Real.rpow_nonneg hτ0.le γ) hρ0
  have hτs := rpow_pow_le_two_mul_rpow hγ hρ0 hρq hs1 hτ0 hτ2s
  have hp3 := hp1.trans (mul_le_mul_of_nonneg_left hp2 (Real.rpow_nonneg hK₁₄.le ρ))
  rw [← mul_assoc, ← Real.mul_rpow hK₁₄.le zero_le_two, mul_comm K₁₄ 2] at hp3
  exact hp3.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hτs) (by positivity))

private lemma similarityTransform_cazenaveLions_ball_le {N : ℕ}
    {p a T γ S₀ K q R β lam C_CL K_prev K₁₄ S_27 c_in S_in μ_in : ℝ}
    (hp : 1 < p) (hγ : 0 ≤ γ) (hS₀ : 1 ≤ S₀) (hq : 2 ≤ q) (hβ : 2 < β)
    (hc_in : 1 ≤ c_in) (hS_in : S₀ ≤ S_in) (hμ_in : 0 ≤ μ_in)
    (hC_CL : 0 < C_CL) (hK_prev : 0 < K_prev) (hK₁₄ : 0 < K₁₄) (hK : 0 < K)
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsSemilinearHeatBlowUpSol N p a T u)
    (hbds : HasGlobalSimilarityBounds N p a T γ S₀ K u)
    (hCL : ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s₀ : ℝ}, 0 < s₀ → -Real.log T < s₀ →
      ∀ {t : ℝ}, t ∈ Icc s₀ (s₀ + 1) →
        let w := similarityTransform p a T x₀ u
        (∫ y in Metric.ball 0 (2 * R), |w t y| ^ lam) ^ (1 / lam) ≤
          C_CL * ((∫ τ in Icc s₀ (s₀ + 1),
                (∫ y in Metric.ball 0 (2 * R), |w τ y| ^ β) ^ q) ^ (1 / (β * q)) +
              (∫ τ in Icc s₀ (s₀ + 1),
                ∫ y in Metric.ball 0 (2 * R), (deriv (fun r ↦ w r y) τ) ^ 2) ^ (1 / 2 : ℝ)))
    (h14 : ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ}, max (1 - Real.log T) S_27 ≤ s →
      let w := similarityTransform p a T x₀ u
      ∫ y in Metric.ball 0 (2 * R), |w s y| ^ β ≤
        K₁₄ * ((∫ y in Metric.ball 0 (4 * R), ‖∇ (w s) y‖ ^ 2) + s ^ γ))
    (hprev : ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ}, max (c_in - Real.log T) S_in ≤ s →
      let w := similarityTransform p a T x₀ u
      ∫ τ in Icc s (s + 1),
        (∫ y in Metric.ball 0 (4 * R), ‖∇ (w τ) y‖ ^ 2) ^ q ≤ K_prev * s ^ μ_in)
    (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ}
    (hs_in : max (c_in - Real.log T) S_in ≤ s) (hs_27 : max (1 - Real.log T) S_27 ≤ s)
    {τ : ℝ} (hτ : τ ∈ Icc s (s + 1)) :
    let w := similarityTransform p a T x₀ u
    let A_t : ℝ := (2 * K₁₄) ^ q * (K_prev + 2 ^ (γ * q))
    let B_t : ℝ := Real.exp (R ^ 2) * K
    let C_w : ℝ := C_CL * (A_t ^ (1 / (β * q)) + B_t ^ (1 / 2 : ℝ))
    (∫ y in Metric.ball 0 (2 * R), |w τ y| ^ lam) ^ (1 / lam) ≤
      C_w * s ^ ((μ_in + γ * q) / (β * q) + γ / 2) := by
  intro w A_t B_t C_w
  have ⟨hq0, hβ0, hA_pos, hB_pos⟩ : 0 < q ∧ 0 < β ∧ 0 < A_t ∧ 0 < B_t := by
    refine ⟨by linarith only [hq], by linarith only [hβ], ?_, ?_⟩ <;>
      dsimp only [A_t, B_t] <;> positivity
  have hs_S₀ : max (1 - Real.log T) S₀ ≤ s :=
    max_le (by linarith only [hc_in, le_max_left (c_in - Real.log T) S_in, hs_in])
      (hS_in.trans ((le_max_right _ _).trans hs_in))
  have hs1 : 1 ≤ s := hS₀.trans ((le_max_right _ _).trans hs_S₀)
  have ⟨hs0, hsT⟩ : 0 < s ∧ -Real.log T < s :=
    ⟨by linarith only [hs1], by linarith only [le_max_left (1 - Real.log T) S₀, hs_S₀]⟩
  obtain ⟨_, _, hsub_bd⟩ :=
    exists_subslab_bounds_similarityTransform hp hu hs0 hsT (le_add_of_nonneg_right zero_le_one)
  obtain ⟨_, hw_c, hgw_c, _, _⟩ := hsub_bd x₀
  have h_wβ_c := continuousOn_ball_rpow_rpow
    ((hw_c.mono (prod_mono Subset.rfl (subset_univ _))).abs) hβ0.le hq0.le (R := 2 * R)
  have h_g2_c := continuousOn_ball_sq_rpow
    ((hgw_c.mono (prod_mono Subset.rfl (subset_univ _))).norm) hq0.le (R := 4 * R)
  have h_rhs_c : ContinuousOn (fun σ ↦ (2 * K₁₄) ^ q *
      ((∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (4 * R), ‖∇ (w σ) y‖ ^ 2) ^ q +
        2 ^ (γ * q) * s ^ (γ * q))) (Icc s (s + 1)) :=
    ((continuousOn_const (c := (2 * K₁₄) ^ q)).mul
      (h_g2_c.add (continuousOn_const (c := 2 ^ (γ * q) * s ^ (γ * q))))).congr
      fun _ _ ↦ by dsimp only [Pi.mul_apply, Pi.add_apply]
  have hmono_β := setIntegral_mono_on (h_wβ_c.integrableOn_Icc (μ := volume))
    (h_rhs_c.integrableOn_Icc (μ := volume)) measurableSet_Icc fun σ hσ ↦
      ball_lbeta_rpow_le_of_h14 hγ hK₁₄ hq0.le le_rfl hs1 (hs0.trans_le hσ.1)
        (by linarith only [hs1, hσ.2]) x₀ (h14 x₀ (hs_27.trans hσ.1))
  have ha_split := integral_add (h_g2_c.integrableOn_Icc (μ := volume))
    ((continuousOn_const (c := 2 ^ (γ * q) * s ^ (γ * q))).integrableOn_Icc (μ := volume))
  dsimp only [Pi.add_apply] at ha_split
  rw [integral_const_mul, ha_split, setIntegral_const, Measure.real, Real.volume_Icc,
    add_sub_cancel_left, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul] at hmono_β
  have h_int_β : ∫ σ in Icc s (s + 1), (∫ y in Metric.ball 0 (2 * R), |w σ y| ^ β) ^ q ≤
      A_t * s ^ (μ_in + γ * q) := by
    have hK_le := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hs1
      (by linarith only [mul_nonneg hγ hq0.le] : μ_in ≤ μ_in + γ * q)) hK_prev.le
    have h2_le := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hs1
      (by linarith only [hμ_in] : γ * q ≤ μ_in + γ * q)) (by positivity : 0 ≤ (2 : ℝ) ^ (γ * q))
    have h_prev_s := hprev x₀ hs_in; dsimp only [w] at h_prev_s
    exact hmono_β.trans ((mul_le_mul_of_nonneg_left (by linarith only [h_prev_s, hK_le, h2_le] :
      _ ≤ (K_prev + 2 ^ (γ * q)) * s ^ (μ_in + γ * q)) (by positivity : 0 ≤ (2 * K₁₄) ^ q)
      ).trans_eq (by dsimp only [A_t]; ring))
  have hterm1 : (∫ σ in Icc s (s + 1),
        (∫ y in Metric.ball 0 (2 * R), |w σ y| ^ β) ^ q) ^ (1 / (β * q)) ≤
      A_t ^ (1 / (β * q)) * s ^ ((μ_in + γ * q) / (β * q)) := by
    have hnn : 0 ≤ ∫ σ in Icc s (s + 1), (∫ y in Metric.ball 0 (2 * R), |w σ y| ^ β) ^ q :=
      setIntegral_nonneg measurableSet_Icc fun _ _ ↦ Real.rpow_nonneg
        (setIntegral_nonneg measurableSet_ball fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) β) q
    have hp_le := Real.rpow_le_rpow hnn h_int_β (by positivity : 0 ≤ 1 / (β * q))
    rwa [Real.mul_rpow hA_pos.le (Real.rpow_nonneg hs0.le _), ← Real.rpow_mul hs0.le,
      mul_one_div] at hp_le
  have hterm2 : (∫ σ in Icc s (s + 1),
        ∫ y in Metric.ball 0 (2 * R), (deriv (fun r ↦ w r y) σ) ^ 2) ^ (1 / 2 : ℝ) ≤
      B_t ^ (1 / 2 : ℝ) * s ^ (γ / 2) := by
    have hnn : 0 ≤ ∫ σ in Icc s (s + 1),
        ∫ y in Metric.ball 0 (2 * R), (deriv (fun r ↦ w r y) σ) ^ 2 :=
      setIntegral_nonneg measurableSet_Icc fun _ _ ↦
        setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
    have hp2 := Real.rpow_le_rpow hnn
      (similarityTransform_ball_deriv_sq_slab_le hp hS₀ hu hbds hs_S₀ x₀)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    change _ ≤ (B_t * s ^ γ) ^ (1 / 2 : ℝ) at hp2
    rwa [Real.mul_rpow hB_pos.le (Real.rpow_nonneg hs0.le γ), ← Real.rpow_mul hs0.le,
      mul_one_div] at hp2
  have h1 := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hs1 (by linarith only [hγ] :
      (μ_in + γ * q) / (β * q) ≤ (μ_in + γ * q) / (β * q) + γ / 2))
    (Real.rpow_nonneg hA_pos.le (1 / (β * q)))
  have h2 := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hs1
      (le_add_of_nonneg_left (by positivity) : γ / 2 ≤ (μ_in + γ * q) / (β * q) + γ / 2))
    (Real.rpow_nonneg hB_pos.le (1 / 2 : ℝ))
  exact (hCL x₀ hs0 hsT hτ).trans ((mul_le_mul_of_nonneg_left
    ((add_le_add hterm1 hterm2).trans (add_le_add h1 h2)) hC_CL.le).trans_eq
    (by dsimp only [C_w]; ring))

private lemma similarityTransform_heat_forcing_rpow_le
    {N : ℕ} {p a T R r m β ε' C_nl C_nl_ε τ : ℝ}
    (hp : 1 < p) (hR : 0 < R) (hr : 1 < r) (hm : 1 < m) (hβ0 : 0 < β)
    (hC_nl : 0 < C_nl) (hC_ε : 0 < C_nl_ε) (hprod : (p + ε') * r = β)
    (hnl_pt : ∀ s ≥ (1 : ℝ), ∀ z : ℝ,
      Real.exp (-p * s / (p - 1)) * s ^ (a / (p - 1)) *
          |nonlinearity p a (scalingPhi p a s * z)| ≤ C_nl_ε + C_nl * |z| ^ (p + ε'))
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsSemilinearHeatBlowUpSol N p a T u)
    (x₀ : EuclideanSpace ℝ (Fin N)) (hτ1 : 1 ≤ τ) (hτT : -Real.log T < τ) :
    let w := similarityTransform p a T x₀ u
    let B₂ := Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (2 * R)
    let C_f : ℝ := (4 * 4) ^ m * (max (R ^ m) (max ((1 / (p - 1) * (1 + |a|)) ^ m)
      (max (C_nl ^ m) ((volume.real B₂) ^ (m / r) * C_nl_ε ^ m))))
    (∫ y in B₂, |deriv (fun q ↦ w q y) τ - Δ (w τ) y| ^ r) ^ (m / r) ≤
      C_f * ((∫ y in B₂, ‖∇ (w τ) y‖ ^ r) ^ (m / r) + (∫ y in B₂, |w τ y| ^ r) ^ (m / r) +
        (∫ y in B₂, |w τ y| ^ β) ^ (m / r) + 1) := by
  intro w B₂ C_f
  have ⟨hτ0, hpm, hr0, hm0, hmr_pos⟩ :
      0 < τ ∧ 0 < p - 1 ∧ 0 < r ∧ 0 < m ∧ 0 < m / r := by
    refine ⟨by linarith only [hτ1], sub_pos.mpr hp, zero_lt_one.trans hr,
      zero_lt_one.trans hm, ?_⟩; positivity
  have hw3 := contDiff_three_similarityTransform hp x₀ hu hτT
  have hw2 : ContDiff ℝ 2 (w τ) := hw3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  let K_lin : ℝ := 1 / (p - 1) * (1 + |a|)
  have hK_lin_nn : 0 ≤ K_lin := by dsimp only [K_lin]; positivity
  have hint_lhs : IntegrableOn (fun y ↦ |deriv (fun q ↦ w q y) τ - Δ (w τ) y| ^ r) B₂ volume :=
    integrableOn_ball_of_continuous
      (((contDiff_one_deriv_similarityTransform hp x₀ hu hτ0 hτT).continuous.sub
        (hw3.laplacian (m := 0) (by norm_num)).continuous).abs.rpow_const fun _ ↦ Or.inr hr0.le)
  have hi1 := (integrableOn_ball_of_continuous (R := 2 * R) (((toDual ℝ _).symm.continuous.comp
    (hw2.continuous_fderiv (by norm_num))).norm.rpow_const fun _ ↦ Or.inr hr0.le)).const_mul
    (R ^ r)
  have hi2 := (integrableOn_ball_of_continuous (R := 2 * R)
    (hw3.continuous.abs.rpow_const fun _ ↦ Or.inr hr0.le)).const_mul (K_lin ^ r)
  have hi3 := (integrableOn_ball_of_continuous (R := 2 * R)
    (hw3.continuous.abs.rpow_const fun _ ↦ Or.inr hβ0.le)).const_mul (C_nl ^ r)
  have hint_c : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin N) ↦ C_nl_ε ^ r) B₂ volume :=
    integrableOn_const measure_ball_lt_top.ne
  have hpt : ∀ y ∈ B₂, |deriv (fun q ↦ w q y) τ - Δ (w τ) y| ^ r ≤
      4 ^ r * (R ^ r * ‖∇ (w τ) y‖ ^ r + K_lin ^ r * |w τ y| ^ r +
        C_nl ^ r * |w τ y| ^ β + C_nl_ε ^ r) := by
    intro y hy; rw [mem_ball_zero_iff] at hy
    have hdeq := deriv_similarityTransform_eq hp x₀ hu hτ0 hτT y
    have hdiff_eq : deriv (fun q ↦ w q y) τ - Δ (w τ) y =
        -(1 / 2 * ⟪y, ∇ (w τ) y⟫_ℝ) - 1 / (p - 1) * (1 - a / τ) * w τ y +
          Real.exp (-p * τ / (p - 1)) * τ ^ (a / (p - 1)) *
            nonlinearity p a (scalingPhi p a τ * w τ y) := by
      dsimp only [w] at hdeq ⊢; rw [hdeq]; ring
    have h_inner : |1 / 2 * ⟪y, ∇ (w τ) y⟫_ℝ| ≤ R * ‖∇ (w τ) y‖ := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith only [(abs_real_inner_le_norm y (∇ (w τ) y)).trans
        (mul_le_mul_of_nonneg_right hy.le (norm_nonneg _))]
    have h_lin : |1 / (p - 1) * (1 - a / τ) * w τ y| ≤ K_lin * |w τ y| := by
      rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hpm)]
      have haτ : |a / τ| ≤ |a| := by
        rw [abs_div, abs_of_pos hτ0]; exact div_le_self (abs_nonneg a) hτ1
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((abs_sub _ _).trans (by rw [abs_one]; linarith only [haτ])) (by positivity))
        (abs_nonneg _)
    have h_nl : |Real.exp (-p * τ / (p - 1)) * τ ^ (a / (p - 1)) *
          nonlinearity p a (scalingPhi p a τ * w τ y)| ≤ C_nl_ε + C_nl * |w τ y| ^ (p + ε') := by
      rw [abs_mul, abs_of_pos (by positivity :
        0 < Real.exp (-p * τ / (p - 1)) * τ ^ (a / (p - 1)))]
      exact hnl_pt τ hτ1 (w τ y)
    have htri : |deriv (fun q ↦ w q y) τ - Δ (w τ) y| ≤
        R * ‖∇ (w τ) y‖ + K_lin * |w τ y| + C_nl * |w τ y| ^ (p + ε') + C_nl_ε := by
      rw [hdiff_eq]
      have h1 := abs_add_le (-(1 / 2 * ⟪y, ∇ (w τ) y⟫_ℝ) - 1 / (p - 1) * (1 - a / τ) * w τ y)
        (Real.exp (-p * τ / (p - 1)) * τ ^ (a / (p - 1)) *
          nonlinearity p a (scalingPhi p a τ * w τ y))
      have h2 := abs_sub (-(1 / 2 * ⟪y, ∇ (w τ) y⟫_ℝ)) (1 / (p - 1) * (1 - a / τ) * w τ y)
      rw [abs_neg] at h2; linarith only [h1, h2, h_inner, h_lin, h_nl]
    have hpow := (Real.rpow_le_rpow (abs_nonneg _) htri hr0.le).trans
      (rpow_four_add_le (by positivity) (by positivity) (by positivity) hC_ε.le hr0.le)
    rw [Real.mul_rpow hR.le (norm_nonneg _), Real.mul_rpow hK_lin_nn (abs_nonneg _),
      Real.mul_rpow hC_nl.le (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _), hprod] at hpow
    exact hpow
  have hmono := setIntegral_mono_on hint_lhs (((hi1.add hi2).add hi3).add hint_c |>.const_mul
    (4 ^ r)) measurableSet_ball hpt
  have ha1 := integral_add ((hi1.add hi2).add hi3) hint_c
  have ha2 := integral_add (hi1.add hi2) hi3
  have ha3 := integral_add hi1 hi2
  dsimp only [Pi.add_apply] at hmono ha1 ha2 ha3
  rw [integral_const_mul, ha1, ha2, ha3, integral_const_mul, integral_const_mul,
    integral_const_mul, setIntegral_const, smul_eq_mul] at hmono
  have hnn_lhs : 0 ≤ ∫ y in B₂, |deriv (fun q ↦ w q y) τ - Δ (w τ) y| ^ r :=
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) r
  have hnn_g : 0 ≤ ∫ y in B₂, ‖∇ (w τ) y‖ ^ r :=
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) r
  have hnn_w : 0 ≤ ∫ y in B₂, |w τ y| ^ r :=
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) r
  have hnn_β : 0 ≤ ∫ y in B₂, |w τ y| ^ β :=
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) β
  have hpow := Real.rpow_le_rpow hnn_lhs hmono hmr_pos.le
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
    show r * (m / r) = m by field_simp [hr0.ne']] at hpow
  have hpow4 := rpow_four_add_le (mul_nonneg (Real.rpow_nonneg hR.le r) hnn_g)
    (mul_nonneg (Real.rpow_nonneg hK_lin_nn r) hnn_w)
    (mul_nonneg (Real.rpow_nonneg hC_nl.le r) hnn_β)
    (mul_nonneg (ENNReal.toReal_nonneg : 0 ≤ volume.real B₂) (Real.rpow_nonneg hC_ε.le r))
    hmr_pos.le
  rw [Real.mul_rpow (Real.rpow_nonneg hR.le r) hnn_g,
    Real.mul_rpow (Real.rpow_nonneg hK_lin_nn r) hnn_w,
    Real.mul_rpow (Real.rpow_nonneg hC_nl.le r) hnn_β,
    Real.mul_rpow (ENNReal.toReal_nonneg : 0 ≤ volume.real B₂) (Real.rpow_nonneg hC_ε.le r),
    ← Real.rpow_mul hR.le, ← Real.rpow_mul hK_lin_nn, ← Real.rpow_mul hC_nl.le,
    ← Real.rpow_mul hC_ε.le, show r * (m / r) = m by field_simp [hr0.ne']] at hpow4
  have h4_comb : (4 : ℝ) ^ m * (4 : ℝ) ^ (m / r) ≤ (4 * 4) ^ m := by
    rw [Real.mul_rpow zero_le_four zero_le_four]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_self hm0.le hr.le)) (by positivity)
  let M_cf : ℝ := max (R ^ m) (max (K_lin ^ m) (max (C_nl ^ m) (volume.real B₂ ^ (m / r) *
    C_nl_ε ^ m)))
  have ⟨hc1, hc2, hc3, hc4⟩ : R ^ m ≤ M_cf ∧ K_lin ^ m ≤ M_cf ∧ C_nl ^ m ≤ M_cf ∧
      volume.real B₂ ^ (m / r) * C_nl_ε ^ m ≤ M_cf :=
    ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  have hsum_le : R ^ m * (∫ y in B₂, ‖∇ (w τ) y‖ ^ r) ^ (m / r) +
        K_lin ^ m * (∫ y in B₂, |w τ y| ^ r) ^ (m / r) +
        C_nl ^ m * (∫ y in B₂, |w τ y| ^ β) ^ (m / r) +
        volume.real B₂ ^ (m / r) * C_nl_ε ^ m ≤
      M_cf * ((∫ y in B₂, ‖∇ (w τ) y‖ ^ r) ^ (m / r) + (∫ y in B₂, |w τ y| ^ r) ^ (m / r) +
        (∫ y in B₂, |w τ y| ^ β) ^ (m / r) + 1) := by
    linarith only [mul_le_mul_of_nonneg_right hc1 (Real.rpow_nonneg hnn_g (m / r)),
      mul_le_mul_of_nonneg_right hc2 (Real.rpow_nonneg hnn_w (m / r)),
      mul_le_mul_of_nonneg_right hc3 (Real.rpow_nonneg hnn_β (m / r)), hc4]
  have hZ_nn : 0 ≤ M_cf * ((∫ y in B₂, ‖∇ (w τ) y‖ ^ r) ^ (m / r) +
      (∫ y in B₂, |w τ y| ^ r) ^ (m / r) + (∫ y in B₂, |w τ y| ^ β) ^ (m / r) + 1) := by
    dsimp only [M_cf]; positivity
  exact ((hpow.trans (mul_le_mul_of_nonneg_left (hpow4.trans (mul_le_mul_of_nonneg_left hsum_le
    (by positivity))) (by positivity))).trans ((mul_le_mul_of_nonneg_right h4_comb hZ_nn
    ).trans_eq' (by rw [mul_assoc]))).trans_eq (by dsimp only [C_f, M_cf, K_lin]; ring)

private lemma similarityTransform_maxreg_rhs_slab_le {N : ℕ}
    {p a γ S₀ q R β r m ε' K_prev K₁₄ C_nl C_nl_ε S_27 c_in S_in μ_in : ℝ}
    (hp : 1 < p) (hγ : 0 ≤ γ) (hS₀ : 1 ≤ S₀) (hR : 0 < R) (hq : 2 ≤ q) (hβ : 2 < β)
    (hr1 : 1 < r) (hm1 : 1 < m) (hr_lt2 : r < 2) (hr_ltβ : r < β)
    (hprod : (p + ε') * r = β) (hm_half : m / 2 < q) (hm_β : m / β < q) (hm_r : m / r < q)
    (hK_prev : 0 < K_prev) (hK₁₄ : 0 < K₁₄) (hC_nl : 0 < C_nl) (hC_ε : 0 < C_nl_ε)
    (hc_in : 1 ≤ c_in) (hS_in : S₀ ≤ S_in) (hμ_in : 0 ≤ μ_in)
    (hnl_pt : ∀ s ≥ (1 : ℝ), ∀ z : ℝ,
      Real.exp (-p * s / (p - 1)) * s ^ (a / (p - 1)) *
          |nonlinearity p a (scalingPhi p a s * z)| ≤ C_nl_ε + C_nl * |z| ^ (p + ε'))
    {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsSemilinearHeatBlowUpSol N p a T u)
    (h14 : ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ}, max (1 - Real.log T) S_27 ≤ s →
      let w := similarityTransform p a T x₀ u
      ∫ y in Metric.ball 0 (2 * R), |w s y| ^ β ≤
        K₁₄ * ((∫ y in Metric.ball 0 (4 * R), ‖∇ (w s) y‖ ^ 2) + s ^ γ))
    (hprev : ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ}, max (c_in - Real.log T) S_in ≤ s →
      let w := similarityTransform p a T x₀ u
      ∫ τ in Icc s (s + 1),
        (∫ y in Metric.ball 0 (4 * R), ‖∇ (w τ) y‖ ^ 2) ^ q ≤ K_prev * s ^ μ_in)
    (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ}
    (hs_in : max (c_in - Real.log T) S_in ≤ s - 1)
    (hs_27 : max (1 - Real.log T) S_27 ≤ s - 1) :
    let w := similarityTransform p a T x₀ u
    let B₂ := Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (2 * R)
    let V₂ : ℝ := volume.real B₂
    let C_f : ℝ := (4 * 4) ^ m * (max (R ^ m) (max ((1 / (p - 1) * (1 + |a|)) ^ m)
      (max (C_nl ^ m) (V₂ ^ (m / r) * C_nl_ε ^ m))))
    let C_gr : ℝ := V₂ ^ (m / r - m / 2)
    let C_wr : ℝ := V₂ ^ (m / r - m / β) * (2 * K₁₄) ^ (m / β)
    let C_wβ : ℝ := (2 * K₁₄) ^ (m / r)
    let K_mr : ℝ := (C_f + 1) * (C_gr + C_wr + C_wβ + 1) *
      (K_prev * (2 + 2 ^ μ_in) + 2 * 2 ^ (γ * q) + 2)
    (∫ τ in Icc (s - 1 / 2) (s + 3 / 2),
        (∫ y in B₂, |deriv (fun q ↦ w q y) τ - Δ (w τ) y| ^ r) ^ (m / r)) +
      (∫ τ in Icc (s - 1 / 2) (s + 3 / 2), (∫ y in B₂, ‖∇ (w τ) y‖ ^ r) ^ (m / r)) +
      (∫ τ in Icc (s - 1 / 2) (s + 3 / 2), (∫ y in B₂, |w τ y| ^ r) ^ (m / r)) ≤
      K_mr * s ^ (μ_in + γ * q) := by
  intro w B₂ V₂ C_f C_gr C_wr C_wβ K_mr
  let B₄ : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball 0 (4 * R)
  have ⟨hβ0, hr0, hm0, hq0, hmr_pos, hmβ_pos, hm2_pos⟩ :
      0 < β ∧ 0 < r ∧ 0 < m ∧ 0 < q ∧ 0 < m / r ∧ 0 < m / β ∧ 0 < m / 2 := by
    refine ⟨by linarith only [hβ], zero_lt_one.trans hr1, zero_lt_one.trans hm1,
      by linarith only [hq], ?_, ?_, ?_⟩ <;> positivity
  have hs1_ge1 : 1 ≤ s - 1 := hS₀.trans (hS_in.trans ((le_max_right _ _).trans hs_in))
  have ⟨hs1_pos, hs1_T, hs_ge2, hs_ge1, hs_pos⟩ :
      0 < s - 1 ∧ -Real.log T < s - 1 ∧ 2 ≤ s ∧ 1 ≤ s ∧ 0 < s :=
    ⟨by linarith only [hs1_ge1],
      by linarith only [hc_in, le_max_left (c_in - Real.log T) S_in, hs_in],
      by linarith only [hs1_ge1], by linarith only [hs1_ge1], by linarith only [hs1_ge1]⟩
  have hV₂_pos : 0 < V₂ :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by positivity)).ne'
      measure_ball_lt_top.ne
  have hC_f_pos : 0 < C_f := by
    dsimp only [C_f]; have : 0 < R ^ m := Real.rpow_pos_of_pos hR m; positivity
  have hC_gr_pos : 0 < C_gr := Real.rpow_pos_of_pos hV₂_pos _
  obtain ⟨_, _, hsub_bd⟩ := exists_subslab_bounds_similarityTransform hp hu hs1_pos hs1_T
    (by linarith only : s - 1 ≤ s + 2)
  obtain ⟨_, hw_c, hgw_c, hlw_c, hdt_c⟩ := hsub_bd x₀
  have hc_for := continuousOn_ball_rpow_rpow
    (((hdt_c.sub hlw_c).mono (prod_mono Subset.rfl (subset_univ _))).abs) hr0.le hmr_pos.le
    (R := 2 * R)
  have hc_gr := continuousOn_ball_rpow_rpow
    ((hgw_c.mono (prod_mono Subset.rfl (subset_univ _))).norm) hr0.le hmr_pos.le (R := 2 * R)
  have hc_wr := continuousOn_ball_rpow_rpow
    ((hw_c.mono (prod_mono Subset.rfl (subset_univ _))).abs) hr0.le hmr_pos.le (R := 2 * R)
  have hc_G := continuousOn_ball_sq_rpow
    ((hgw_c.mono (prod_mono Subset.rfl (subset_univ _))).norm) hq0.le (R := 4 * R)
  let C_in_sum : ℝ := (C_f + 1) * (C_gr + C_wr + C_wβ + 1)
  have hC_in_pos : 0 < C_in_sum := by dsimp only [C_in_sum, C_wr, C_wβ]; positivity
  have h_pt_all : ∀ τ ∈ Icc (s - 1 / 2) (s + 3 / 2),
      (∫ y in B₂, |deriv (fun q ↦ w q y) τ - Δ (w τ) y| ^ r) ^ (m / r) +
      (∫ y in B₂, ‖∇ (w τ) y‖ ^ r) ^ (m / r) + (∫ y in B₂, |w τ y| ^ r) ^ (m / r) ≤
        C_in_sum * ((∫ y in B₄, ‖∇ (w τ) y‖ ^ 2) ^ q + (2 ^ (γ * q) * s ^ (γ * q) + 1)) := by
    intro τ hτ
    have hτ1 : 1 ≤ τ := by linarith only [hs1_ge1, hτ.1]
    have ⟨hτ0, hτT⟩ : 0 < τ ∧ -Real.log T < τ :=
      ⟨by linarith only [hτ1], by linarith only [hs1_T, hτ.1]⟩
    have hw3 := contDiff_three_similarityTransform hp x₀ hu hτT
    have hgw_cont : Continuous (fun y ↦ ‖∇ (w τ) y‖) :=
      ((toDual ℝ _).symm.continuous.comp
        ((hw3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).continuous_fderiv (by norm_num))).norm
    have h_gr_mono : ∫ y in B₂, ‖∇ (w τ) y‖ ^ 2 ≤ ∫ y in B₄, ‖∇ (w τ) y‖ ^ 2 :=
      setIntegral_mono_set (integrableOn_ball_of_continuous (R := 4 * R) (hgw_cont.pow 2))
        ((ae_restrict_mem measurableSet_ball).mono fun _ _ ↦ sq_nonneg _)
        (Metric.ball_subset_ball (by linarith only [hR])).eventuallySubset
    have hnn_g2 := setIntegral_nonneg measurableSet_ball (μ := volume) (s := B₂)
      fun y _ ↦ sq_nonneg ‖∇ (w τ) y‖
    have hnn_g4 := setIntegral_nonneg measurableSet_ball (μ := volume) (s := B₄)
      fun y _ ↦ sq_nonneg ‖∇ (w τ) y‖
    have hnn_wβ := setIntegral_nonneg measurableSet_ball (μ := volume) (s := B₂)
      fun y _ ↦ Real.rpow_nonneg (abs_nonneg (w τ y)) β
    have hnn_gr := setIntegral_nonneg measurableSet_ball (μ := volume) (s := B₂)
      fun y _ ↦ Real.rpow_nonneg (norm_nonneg (∇ (w τ) y)) r
    have hnn_wr := setIntegral_nonneg measurableSet_ball (μ := volume) (s := B₂)
      fun y _ ↦ Real.rpow_nonneg (abs_nonneg (w τ y)) r
    let S_rhs : ℝ := (∫ y in B₄, ‖∇ (w τ) y‖ ^ 2) ^ q + 2 ^ (γ * q) * s ^ (γ * q) + 1
    have h_gr_mr : (∫ y in B₂, ‖∇ (w τ) y‖ ^ r) ^ (m / r) ≤ C_gr * S_rhs := by
      have hp1 := Real.rpow_le_rpow hnn_gr (setIntegral_rpow_le_ball_of_le (N := N) (R := 2 * R)
        hr0 hr_lt2.le (f := fun y ↦ ‖∇ (w τ) y‖) (fun _ _ ↦ norm_nonneg _) hgw_cont.continuousOn)
        hmr_pos.le
      simp_rw [Real.rpow_two] at hp1
      change (∫ y in B₂, ‖∇ (w τ) y‖ ^ r) ^ (m / r) ≤
        (V₂ ^ (1 - r / 2) * (∫ y in B₂, ‖∇ (w τ) y‖ ^ 2) ^ (r / 2)) ^ (m / r) at hp1
      rw [Real.mul_rpow (Real.rpow_nonneg hV₂_pos.le _) (Real.rpow_nonneg hnn_g2 _),
        ← Real.rpow_mul hV₂_pos.le, ← Real.rpow_mul hnn_g2,
        show (1 - r / 2) * (m / r) = m / r - m / 2 by field_simp [hr0.ne'],
        show (r / 2) * (m / r) = m / 2 by field_simp [hr0.ne']] at hp1
      have h_g_q := (Real.rpow_le_rpow hnn_g2 h_gr_mono hm2_pos.le).trans
        (rpow_le_one_add_rpow hnn_g4 hm2_pos.le hm_half.le)
      exact hp1.trans (mul_le_mul_of_nonneg_left (by
        dsimp only [S_rhs]
        linarith only [h_g_q, (by positivity : 0 ≤ 2 ^ (γ * q) * s ^ (γ * q))]) hC_gr_pos.le)
    have h_lbeta_gen : ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ q →
        (∫ y in B₂, |w τ y| ^ β) ^ ρ ≤ (2 * K₁₄) ^ ρ * S_rhs := by
      intro ρ hρ0 hρq
      have hb := ball_lbeta_rpow_le_of_h14 hγ hK₁₄ hρ0.le hρq hs_ge1 hτ0
        (by linarith only [hs_ge2, hτ.2]) x₀ (h14 x₀ (hs_27.trans (by linarith only [hτ.1])))
      have h_g_q := rpow_le_one_add_rpow hnn_g4 hρ0.le hρq
      exact hb.trans (mul_le_mul_of_nonneg_left (by dsimp only [S_rhs]; linarith only [h_g_q])
        (by positivity))
    have h_wβ_mr := h_lbeta_gen hmr_pos hm_r.le
    have h_wr_mr : (∫ y in B₂, |w τ y| ^ r) ^ (m / r) ≤ C_wr * S_rhs := by
      have hp1 := Real.rpow_le_rpow hnn_wr (setIntegral_rpow_le_ball_of_le (N := N) (R := 2 * R)
        hr0 hr_ltβ.le (f := fun y ↦ |w τ y|) (fun _ _ ↦ abs_nonneg _)
        hw3.continuous.abs.continuousOn) hmr_pos.le
      change (∫ y in B₂, |w τ y| ^ r) ^ (m / r) ≤
        (V₂ ^ (1 - r / β) * (∫ y in B₂, |w τ y| ^ β) ^ (r / β)) ^ (m / r) at hp1
      rw [Real.mul_rpow (Real.rpow_nonneg hV₂_pos.le _) (Real.rpow_nonneg hnn_wβ _),
        ← Real.rpow_mul hV₂_pos.le, ← Real.rpow_mul hnn_wβ,
        show (1 - r / β) * (m / r) = m / r - m / β by field_simp [hr0.ne', hβ0.ne'],
        show (r / β) * (m / r) = m / β by field_simp [hr0.ne', hβ0.ne']] at hp1
      exact hp1.trans ((mul_le_mul_of_nonneg_left (h_lbeta_gen hmβ_pos hm_β.le)
        (by positivity)).trans_eq (by dsimp only [C_wr]; ring))
    have h1 : 1 ≤ S_rhs := by dsimp only [S_rhs]; linarith only [Real.rpow_nonneg hnn_g4 q,
      (by positivity : 0 ≤ 2 ^ (γ * q) * s ^ (γ * q))]
    have hsum_3 : (∫ y in B₂, ‖∇ (w τ) y‖ ^ r) ^ (m / r) + (∫ y in B₂, |w τ y| ^ r) ^ (m / r) +
          (∫ y in B₂, |w τ y| ^ β) ^ (m / r) + 1 ≤
        (C_gr + C_wr + C_wβ + 1) * S_rhs := by linarith only [h_gr_mr, h_wr_mr, h_wβ_mr, h1]
    have h_for' := (similarityTransform_heat_forcing_rpow_le hp hR hr1 hm1 hβ0 hC_nl hC_ε
      hprod hnl_pt hu x₀ hτ1 hτT).trans (mul_le_mul_of_nonneg_left hsum_3 hC_f_pos.le)
    have h_gr_wr : (∫ y in B₂, ‖∇ (w τ) y‖ ^ r) ^ (m / r) + (∫ y in B₂, |w τ y| ^ r) ^ (m / r) ≤
        (C_gr + C_wr + C_wβ + 1) * S_rhs := by
      linarith only [hsum_3, Real.rpow_nonneg hnn_wβ (m / r)]
    change _ ≤ C_f * ((C_gr + C_wr + C_wβ + 1) * S_rhs) at h_for'; rw [add_assoc]
    exact (add_le_add h_for' h_gr_wr).trans_eq (by dsimp only [C_in_sum, S_rhs]; ring)
  have hsub_slab : Icc (s - 1 / 2) (s + 3 / 2) ⊆ Icc (s - 1) (s + 2) :=
    Icc_subset_Icc (by linarith only) (by linarith only)
  have hi1 := (hc_for.mono hsub_slab).integrableOn_Icc (μ := volume)
  have hi2 := (hc_gr.mono hsub_slab).integrableOn_Icc (μ := volume)
  have hi3 := (hc_wr.mono hsub_slab).integrableOn_Icc (μ := volume)
  have hc_rhs_sum : ContinuousOn (fun τ ↦ C_in_sum *
      ((∫ y in B₄, ‖∇ (w τ) y‖ ^ 2) ^ q + (2 ^ (γ * q) * s ^ (γ * q) + 1)))
      (Icc (s - 1 / 2) (s + 3 / 2)) :=
    ((continuousOn_const (c := C_in_sum)).mul ((hc_G.mono hsub_slab).add
      (continuousOn_const (c := 2 ^ (γ * q) * s ^ (γ * q) + 1)))).congr
      fun _ _ ↦ by dsimp only [Pi.mul_apply, Pi.add_apply, B₄, w]
  have hmono_int := setIntegral_mono_on ((hi1.add hi2).add hi3)
    (hc_rhs_sum.integrableOn_Icc (μ := volume)) measurableSet_Icc h_pt_all
  have ha1 := integral_add (hi1.add hi2) hi3
  have ha2 := integral_add hi1 hi2
  have ha_rhs := integral_add ((hc_G.mono hsub_slab).integrableOn_Icc (μ := volume))
    ((continuousOn_const (c := 2 ^ (γ * q) * s ^ (γ * q) + 1)).integrableOn_Icc (μ := volume))
  dsimp only [Pi.add_apply] at hmono_int ha1 ha2 ha_rhs
  rw [ha1, ha2, integral_const_mul, ha_rhs, setIntegral_const, Measure.real, Real.volume_Icc,
    show s + 3 / 2 - (s - 1 / 2) = 2 by ring, ENNReal.ofReal_ofNat, ENNReal.toReal_ofNat,
    smul_eq_mul] at hmono_int
  have hG_slab : ∫ τ in Icc (s - 1 / 2) (s + 3 / 2), (∫ y in B₄, ‖∇ (w τ) y‖ ^ 2) ^ q ≤
      K_prev * (2 + 2 ^ μ_in) * s ^ μ_in := by
    have h_sub := setIntegral_mono_set (hc_G.integrableOn_Icc (μ := volume))
      ((ae_restrict_mem measurableSet_Icc).mono fun τ _ ↦ Real.rpow_nonneg
        (setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _) q)
      hsub_slab.eventuallySubset
    have hb1 := hprev x₀ hs_in
    have hb2 := hprev x₀ (hs_in.trans (by linarith only : s - 1 ≤ s))
    have hb3 := hprev x₀ (hs_in.trans (by linarith only : s - 1 ≤ s + 1))
    rw [show s - 1 + 1 = s by ring] at hb1; rw [show s + 1 + 1 = s + 2 by ring] at hb3
    have hmul1 := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hs1_pos.le (by linarith only : s - 1 ≤ s) hμ_in) hK_prev.le
    have hmul3 := mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (by positivity)
      (by linarith only [hs_ge1] : s + 1 ≤ 2 * s) hμ_in).trans_eq
      (Real.mul_rpow zero_le_two hs_pos.le)) hK_prev.le
    have hsplit := setIntegral_Icc_split3 hc_G
    dsimp only [w, B₄] at h_sub hsplit hb1 hb2 hb3 ⊢
    linarith only [h_sub, hsplit, hb1, hb2, hb3, hmul1, hmul3]
  have h1 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hs_ge1
    (by linarith only [mul_nonneg hγ hq0.le] : μ_in ≤ μ_in + γ * q))
    (by positivity : 0 ≤ K_prev * (2 + 2 ^ μ_in))
  have h2 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hs_ge1
    (by linarith only [hμ_in] : γ * q ≤ μ_in + γ * q))
    (by positivity : 0 ≤ (2 : ℝ) * 2 ^ (γ * q))
  have hsum_s : (∫ τ in Icc (s - 1 / 2) (s + 3 / 2), (∫ y in B₄, ‖∇ (w τ) y‖ ^ 2) ^ q) +
        2 * (2 ^ (γ * q) * s ^ (γ * q) + 1) ≤
      (K_prev * (2 + 2 ^ μ_in) + 2 * 2 ^ (γ * q) + 2) * s ^ (μ_in + γ * q) := by
    linarith only [hG_slab, h1, h2,
      (Real.one_le_rpow hs_ge1 (by positivity) : (1 : ℝ) ≤ s ^ (μ_in + γ * q))]
  refine hmono_int.trans ((mul_le_mul_of_nonneg_left hsum_s hC_in_pos.le).trans_eq
    (by dsimp only [K_mr, C_in_sum]; ring))

private lemma similarityTransform_ball_grad_pt_le {N : ℕ}
    {p a T γ S₀ K q q' R β r lam lam' θ C_CL K_prev K₁₄ K₁₆ S_27 S_28 c_in S_in μ_in s τ :
      ℝ}
    (hp : 1 < p) (hγ : 0 ≤ γ) (hS₀ : 1 ≤ S₀) (hR : 0 < R) (hq : 2 ≤ q) (hq' : q ≤ q')
    (hβ2 : 2 < β) (hr0 : 0 < r) (hlam0 : 0 < lam) (hlam'0 : 0 < lam')
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hlam_conj : 1 / lam + 1 / lam' = 1)
    (hθ_eq : 1 / lam' = (1 - θ) / 2 + θ / r)
    (hc_in : 1 ≤ c_in) (hS_in : S₀ ≤ S_in) (hμ_in : 0 ≤ μ_in)
    (hC_CL : 0 < C_CL) (hK_prev : 0 < K_prev) (hK₁₄ : 0 < K₁₄) (hK₁₆ : 0 < K₁₆) (hK : 0 < K)
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsSemilinearHeatBlowUpSol N p a T u)
    (hbds : HasGlobalSimilarityBounds N p a T γ S₀ K u)
    (hCL : ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s₀ : ℝ}, 0 < s₀ → -Real.log T < s₀ →
      ∀ {t : ℝ}, t ∈ Icc s₀ (s₀ + 1) →
        let w := similarityTransform p a T x₀ u
        (∫ y in Metric.ball 0 (2 * R), |w t y| ^ lam) ^ (1 / lam) ≤
          C_CL * ((∫ τ in Icc s₀ (s₀ + 1),
                (∫ y in Metric.ball 0 (2 * R), |w τ y| ^ β) ^ q) ^ (1 / (β * q)) +
              (∫ τ in Icc s₀ (s₀ + 1),
                ∫ y in Metric.ball 0 (2 * R), (deriv (fun r ↦ w r y) τ) ^ 2) ^ (1 / 2 : ℝ)))
    (h14 : ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ}, max (1 - Real.log T) S_27 ≤ s →
      let w := similarityTransform p a T x₀ u
      ∫ y in Metric.ball 0 (2 * R), |w s y| ^ β ≤
        K₁₄ * ((∫ y in Metric.ball 0 (4 * R), ‖∇ (w s) y‖ ^ 2) + s ^ γ))
    (h16 : ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ}, max (1 - Real.log T) S_28 ≤ s →
      let w := similarityTransform p a T x₀ u
      ∫ y in Metric.ball 0 R, ‖∇ (w s) y‖ ^ 2 ≤
        K₁₆ * ((∫ y in Metric.ball 0 (2 * R),
          |w s y * deriv (fun τ ↦ w τ y) s * (radialCutoff R y) ^ 2|) + s ^ γ))
    (hprev : ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ}, max (c_in - Real.log T) S_in ≤ s →
      let w := similarityTransform p a T x₀ u
      ∫ τ in Icc s (s + 1),
        (∫ y in Metric.ball 0 (4 * R), ‖∇ (w τ) y‖ ^ 2) ^ q ≤ K_prev * s ^ μ_in)
    (x₀ : EuclideanSpace ℝ (Fin N))
    (hs_in : max (c_in - Real.log T) S_in ≤ s) (hs_27 : max (1 - Real.log T) S_27 ≤ s)
    (hs_28 : max (1 - Real.log T) S_28 ≤ s) (hs_S₀ : max (1 - Real.log T) S₀ ≤ s)
    (hs_ge2 : 2 ≤ s) (hτ : τ ∈ Icc s (s + 1)) :
    let w := similarityTransform p a T x₀ u
    let ψ := radialCutoff (N := N) R
    let B₂ := Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (2 * R)
    let μ_CL : ℝ := (μ_in + γ * q) / (β * q) + γ / 2
    let A_t : ℝ := (2 * K₁₄) ^ q * (K_prev + 2 ^ (γ * q))
    let B_t : ℝ := Real.exp (R ^ 2) * K
    let C_w : ℝ := C_CL * (A_t ^ (1 / (β * q)) + B_t ^ (1 / 2 : ℝ))
    (∫ y in Metric.ball 0 R, ‖∇ (w τ) y‖ ^ 2) ^ q' ≤
      2 ^ q' * ((K₁₆ * C_w) ^ q' * s ^ (μ_CL * q') *
        ((∫ y in B₂, |ψ y * deriv (fun r ↦ w r y) τ| ^ 2) ^ (q' * (1 - θ) / 2) *
         (∫ y in B₂, |ψ y * deriv (fun r ↦ w r y) τ| ^ r) ^ (q' * θ / r)) +
        (K₁₆ * 2 ^ γ) ^ q' * s ^ (γ * q')) := by
  intro w ψ B₂ μ_CL A_t B_t C_w
  have ⟨hs0, hsT, hτ0, hτT, hq'0⟩ :
      0 < s ∧ -Real.log T < s ∧ 0 < τ ∧ -Real.log T < τ ∧ 0 < q' := by
    have hs0 : 0 < s := by linarith only [hs_ge2]
    have hsT : -Real.log T < s := by linarith only [le_max_left (1 - Real.log T) S₀, hs_S₀]
    exact ⟨hs0, hsT, hs0.trans_le hτ.1, hsT.trans_le hτ.1, by linarith only [hq, hq']⟩
  have hC_w_pos : 0 < C_w := by dsimp only [C_w, A_t, B_t]; positivity
  have hw3 := contDiff_three_similarityTransform hp x₀ hu hτT
  have hdt_c := (contDiff_one_deriv_similarityTransform hp x₀ hu hτ0 hτT).continuous
  have hψ_c := (contDiff_radialCutoff (N := N) hR).continuous
  have h_lam_conj : lam.HolderConjugate lam' :=
    ⟨by simpa only [one_div, inv_one] using hlam_conj, hlam0, hlam'0⟩
  have h_sp_conj : (2 / ((1 - θ) * lam')).HolderConjugate (r / (θ * lam')) :=
    { inv_add_inv_eq_inv := by
        rw [inv_div, inv_div, inv_one,
          show ((1 - θ) * lam') / 2 + (θ * lam') / r = lam' * ((1 - θ) / 2 + θ / r) by ring,
          ← hθ_eq, mul_one_div_cancel hlam'0.ne']
      left_pos := div_pos two_pos (mul_pos (sub_pos.mpr hθ1) hlam'0)
      right_pos := div_pos hr0 (mul_pos hθ0 hlam'0) }
  have h_prod_le : ∫ y in B₂, |w τ y * deriv (fun r ↦ w r y) τ * (ψ y) ^ 2| ≤
      ∫ y in B₂, |w τ y| * |ψ y * deriv (fun r ↦ w r y) τ| := by
    refine setIntegral_mono_on
      (integrableOn_ball_of_continuous (R := 2 * R)
        ((hw3.continuous.mul hdt_c).mul (hψ_c.pow 2)).abs)
      (integrableOn_ball_of_continuous (R := 2 * R)
        (hw3.continuous.abs.mul (hψ_c.mul hdt_c).abs))
      measurableSet_ball fun y _ ↦ ?_
    rw [abs_mul, abs_mul, abs_mul, show |(ψ y) ^ 2| = |ψ y| * |ψ y| by rw [sq, abs_mul]]
    have hψ1 : |ψ y| ≤ 1 := by
      dsimp only [ψ]; rw [abs_of_nonneg (radialCutoff_nonneg R y)]; exact radialCutoff_le_one R y
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hψ1 (abs_nonneg _))
      (by positivity)).trans_eq (by ring)
  have h_hol1 := setIntegral_mul_le_rpow_ball (N := N) (R := 2 * R) h_lam_conj
    (f := fun y ↦ |w τ y|) (g := fun y ↦ |ψ y * deriv (fun r ↦ w r y) τ|)
    (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ abs_nonneg _)
    hw3.continuous.abs.continuousOn (hψ_c.mul hdt_c).abs.continuousOn
  have h_cl := similarityTransform_cazenaveLions_ball_le hp hγ hS₀ hq hβ2 hc_in hS_in hμ_in
    hC_CL hK_prev hK₁₄ hK hu hbds hCL h14 hprev x₀ hs_in hs_27 hτ
  change (∫ y in B₂, |w τ y| ^ lam) ^ (1 / lam) ≤ C_w * s ^ μ_CL at h_cl
  have h_split_exp : (fun y ↦ |ψ y * deriv (fun r ↦ w r y) τ| ^ lam') =
      fun y ↦ |ψ y * deriv (fun r ↦ w r y) τ| ^ ((1 - θ) * lam') *
        |ψ y * deriv (fun r ↦ w r y) τ| ^ (θ * lam') := funext fun y ↦ by
    rcases eq_or_lt_of_le (abs_nonneg (ψ y * deriv (fun r ↦ w r y) τ)) with h0 | hpos
    · rw [← h0, Real.zero_rpow hlam'0.ne',
        Real.zero_rpow (mul_pos (sub_pos.mpr hθ1) hlam'0).ne', zero_mul]
    · rw [← Real.rpow_add hpos, show (1 - θ) * lam' + θ * lam' = lam' by ring]
  have h_hol2 := setIntegral_mul_le_rpow_ball (N := N) (R := 2 * R) h_sp_conj
    (f := fun y ↦ |ψ y * deriv (fun r ↦ w r y) τ| ^ ((1 - θ) * lam'))
    (g := fun y ↦ |ψ y * deriv (fun r ↦ w r y) τ| ^ (θ * lam'))
    (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (((hψ_c.mul hdt_c).abs).rpow_const fun _ ↦ Or.inr (by positivity)).continuousOn
    (((hψ_c.mul hdt_c).abs).rpow_const fun _ ↦ Or.inr (by positivity)).continuousOn
  have hnn_2 : 0 ≤ ∫ y in B₂, |ψ y * deriv (fun r ↦ w r y) τ| ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
  have hnn_r := setIntegral_nonneg measurableSet_ball (μ := volume) (s := B₂)
    fun y _ ↦ Real.rpow_nonneg (abs_nonneg (ψ y * deriv (fun r ↦ w r y) τ)) r
  have hnn_lam' := setIntegral_nonneg measurableSet_ball (μ := volume) (s := B₂)
    fun y _ ↦ Real.rpow_nonneg (abs_nonneg (ψ y * deriv (fun r ↦ w r y) τ)) lam'
  have h_lam'_interp : (∫ y in B₂, |ψ y * deriv (fun r ↦ w r y) τ| ^ lam') ^ (1 / lam') ≤
      (∫ y in B₂, |ψ y * deriv (fun r ↦ w r y) τ| ^ 2) ^ ((1 - θ) / 2) *
        (∫ y in B₂, |ψ y * deriv (fun r ↦ w r y) τ| ^ r) ^ (θ / r) := by
    have h_eq1 : ∫ y in B₂, (|ψ y * deriv (fun r ↦ w r y) τ| ^ ((1 - θ) * lam')) ^
          (2 / ((1 - θ) * lam')) = ∫ y in B₂, |ψ y * deriv (fun r ↦ w r y) τ| ^ 2 :=
      setIntegral_congr_fun measurableSet_ball fun y _ ↦ by
        rw [← Real.rpow_mul (abs_nonneg _),
          mul_div_cancel₀ _ (mul_pos (sub_pos.mpr hθ1) hlam'0).ne', Real.rpow_two]
    have h_eq2 : ∫ y in B₂, (|ψ y * deriv (fun r ↦ w r y) τ| ^ (θ * lam')) ^ (r / (θ * lam')) =
        ∫ y in B₂, |ψ y * deriv (fun r ↦ w r y) τ| ^ r :=
      setIntegral_congr_fun measurableSet_ball fun y _ ↦ by
        rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ (mul_pos hθ0 hlam'0).ne']
    have hp_rpow := Real.rpow_le_rpow hnn_lam' (h_split_exp ▸ h_hol2) (one_div_pos.mpr hlam'0).le
    rw [h_eq1, h_eq2, Real.mul_rpow (Real.rpow_nonneg hnn_2 _) (Real.rpow_nonneg hnn_r _),
      ← Real.rpow_mul hnn_2, ← Real.rpow_mul hnn_r,
      show 1 / (2 / ((1 - θ) * lam')) * (1 / lam') = (1 - θ) / 2 by field_simp [hlam'0.ne'],
      show 1 / (r / (θ * lam')) * (1 / lam') = θ / r by field_simp [hr0.ne', hlam'0.ne']]
      at hp_rpow
    exact hp_rpow
  have h_mul_cl := mul_le_mul h_cl h_lam'_interp (Real.rpow_nonneg hnn_lam' (1 / lam'))
    (mul_nonneg hC_w_pos.le (Real.rpow_nonneg hs0.le μ_CL))
  have h_τγ : τ ^ γ ≤ 2 ^ γ * s ^ γ :=
    (Real.rpow_le_rpow hτ0.le (by linarith only [hs_ge2, hτ.2] : τ ≤ 2 * s) hγ).trans_eq
      (Real.mul_rpow zero_le_two hs0.le)
  have h_grad_1 : ∫ y in Metric.ball 0 R, ‖∇ (w τ) y‖ ^ 2 ≤
      K₁₆ * (C_w * s ^ μ_CL * ((∫ y in B₂, |ψ y * deriv (fun r ↦ w r y) τ| ^ 2) ^ ((1 - θ) / 2) *
        (∫ y in B₂, |ψ y * deriv (fun r ↦ w r y) τ| ^ r) ^ (θ / r)) + 2 ^ γ * s ^ γ) := by
    dsimp only [w, ψ, B₂]
    exact (h16 x₀ (hs_28.trans hτ.1)).trans (mul_le_mul_of_nonneg_left
      (add_le_add ((h_prod_le.trans h_hol1).trans h_mul_cl) h_τγ) hK₁₆.le)
  have hnn_grad := setIntegral_nonneg measurableSet_ball (μ := volume) (s := Metric.ball 0 R)
    fun y _ ↦ sq_nonneg ‖∇ (w τ) y‖
  have hT₁_nn : 0 ≤ C_w * s ^ μ_CL *
      ((∫ y in B₂, |ψ y * deriv (fun r ↦ w r y) τ| ^ 2) ^ ((1 - θ) / 2) *
        (∫ y in B₂, |ψ y * deriv (fun r ↦ w r y) τ| ^ r) ^ (θ / r)) := by positivity
  have hp_q' := Real.rpow_le_rpow hnn_grad h_grad_1 hq'0.le
  rw [Real.mul_rpow hK₁₆.le (add_nonneg hT₁_nn (by positivity))] at hp_q'
  have hp2 := rpow_two_add_le hT₁_nn (by positivity : 0 ≤ (2 : ℝ) ^ γ * s ^ γ) hq'0.le
  have hterm_a : (C_w * s ^ μ_CL *
        ((∫ y in B₂, |ψ y * deriv (fun r ↦ w r y) τ| ^ 2) ^ ((1 - θ) / 2) *
          (∫ y in B₂, |ψ y * deriv (fun r ↦ w r y) τ| ^ r) ^ (θ / r))) ^ q' =
      C_w ^ q' * s ^ (μ_CL * q') *
        ((∫ y in B₂, |ψ y * deriv (fun r ↦ w r y) τ| ^ 2) ^ (q' * (1 - θ) / 2) *
          (∫ y in B₂, |ψ y * deriv (fun r ↦ w r y) τ| ^ r) ^ (q' * θ / r)) := by
    rw [Real.mul_rpow (mul_nonneg hC_w_pos.le (Real.rpow_nonneg hs0.le _))
          (mul_nonneg (Real.rpow_nonneg hnn_2 _) (Real.rpow_nonneg hnn_r _)),
      Real.mul_rpow hC_w_pos.le (Real.rpow_nonneg hs0.le _),
      Real.mul_rpow (Real.rpow_nonneg hnn_2 _) (Real.rpow_nonneg hnn_r _),
      ← Real.rpow_mul hs0.le, ← Real.rpow_mul hnn_2, ← Real.rpow_mul hnn_r,
      show (1 - θ) / 2 * q' = q' * (1 - θ) / 2 by ring,
      show θ / r * q' = q' * θ / r by ring]
  rw [hterm_a, Real.mul_rpow (by positivity) (Real.rpow_nonneg hs0.le γ),
    ← Real.rpow_mul hs0.le] at hp2
  refine (hp_q'.trans (mul_le_mul_of_nonneg_left hp2 (by positivity))).trans_eq ?_
  rw [Real.mul_rpow hK₁₆.le hC_w_pos.le, Real.mul_rpow hK₁₆.le (by positivity)]; ring

/-- Single-step GMS maximal-regularity bootstrap: if the unit-slab $L^{2q}(B_{4R})$ gradient
integral satisfies $K_{\mathrm{prev}} s^{\mu_{\mathrm{in}}}$ for
$s \ge \max(c_{\mathrm{in}} - \log T, S_{\mathrm{in}})$ ($q \ge 2$), then for any
$q' \in [q, q + 1 / (p + 1)]$, the unit-slab $L^{2q'}(B_R)$ gradient integral satisfies
$K_{\mathrm{out}} s^{\mu_{\mathrm{out}}}$ for
$s \ge \max(c_{\mathrm{out}} - \log T, S_{\mathrm{out}})$ with
$\gamma = 0 \implies \mu_{\mathrm{in}} = 0 \implies \mu_{\mathrm{out}} = 0$. -/
theorem gms_grad_l2_slab_step {N : ℕ} {p a γ S₀ q q' R c_in S_in μ_in : ℝ}
    (hp : 1 < p) (hγ : 0 ≤ γ) (hS₀ : 1 ≤ S₀) (hR : 0 < R)
    (hq : 2 ≤ q) (hq' : q ≤ q') (hq'_hi : q' ≤ q + 1 / (p + 1))
    (hc_in : 1 ≤ c_in) (hS_in : S₀ ≤ S_in) (hμ_in : 0 ≤ μ_in)
    (h_prev : ∀ {T K : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
      IsSemilinearHeatBlowUpSol N p a T u →
      HasGlobalSimilarityBounds N p a T γ S₀ K u →
      ∃ K_prev > (0 : ℝ), ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ},
        max (c_in - Real.log T) S_in ≤ s →
        let w := similarityTransform p a T x₀ u
        ∫ τ in Icc s (s + 1),
          (∫ y in Metric.ball 0 (4 * R), ‖∇ (w τ) y‖ ^ 2) ^ q ≤ K_prev * s ^ μ_in) :
    ∃ c_out ≥ (1 : ℝ), ∃ S_out ≥ S₀, ∃ μ_out ≥ (0 : ℝ),
      (γ = 0 → μ_in = 0 → μ_out = 0) ∧
      ∀ {T K : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
        IsSemilinearHeatBlowUpSol N p a T u →
        HasGlobalSimilarityBounds N p a T γ S₀ K u →
        ∃ K_out > (0 : ℝ), ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ},
          max (c_out - Real.log T) S_out ≤ s →
          let w := similarityTransform p a T x₀ u
          ∫ τ in Icc s (s + 1),
            (∫ y in Metric.ball 0 R, ‖∇ (w τ) y‖ ^ 2) ^ q' ≤ K_out * s ^ μ_out := by
  obtain ⟨ε₀, lam, θ, m, α, α', hε₀, hexp1, hexp2, hexp3, hexp4, hexp5⟩ :=
    exists_gms_step_exponents hp hq hq' hq'_hi
  let β : ℝ := p + 1 - ε₀
  let r : ℝ := (p + 1 - ε₀ * p) / p
  let ε' : ℝ := p * (p - 1) * ε₀ / (p + 1 - ε₀ * p)
  let lam' : ℝ := lam / (lam - 1)
  obtain ⟨hr1, hr2, hrβ, hβ2, hε'_mem, hprod⟩ := hexp1
  obtain ⟨hlam2, hlam_lt, hlam'1, _, _, hlam_conj⟩ := hexp2
  obtain ⟨⟨hθ0, hθ1⟩, hθ_eq⟩ := hexp3
  obtain ⟨hα1, hα'1, hα_conj, hα_eq, hm_eq⟩ := hexp4
  obtain ⟨hm1, hm_half, hm_β, hpm_r⟩ := hexp5
  have hε₀_27 : ε₀ ∈ Ioo 0 (p - 1) :=
    ⟨hε₀.1, hε₀.2.trans_le ((min_le_right _ _).trans (by linarith only [hp]))⟩
  have hβ_eq : β = p - ε₀ + 1 := by dsimp only [β]; ring
  have hm_r : m / r < q := by
    rwa [show m / r = p * m / (p + 1 - ε₀ * p) by
      dsimp only [r]; rw [div_div_eq_mul_div, mul_comm]]
  have ⟨hq0, hq'0, hβ0, hr0, hm0, hα0, hα'0, hlam0, hlam'0⟩ :
      0 < q ∧ 0 < q' ∧ 0 < β ∧ 0 < r ∧ 0 < m ∧ 0 < α ∧ 0 < α' ∧ 0 < lam ∧ 0 < lam' :=
    ⟨by linarith only [hq], by linarith only [hq, hq'], by linarith only [hβ2],
      zero_lt_one.trans hr1, zero_lt_one.trans hm1, zero_lt_one.trans hα1,
      zero_lt_one.trans hα'1, by linarith only [hlam2], zero_lt_one.trans hlam'1⟩
  obtain ⟨C_CL, hC_CL, hCL⟩ := exists_similarity_cazenaveLions_ball (N := N) hp a
    (by positivity : 0 < 2 * R) hq hβ2 hlam2 hlam_lt
  obtain ⟨S_27, hS_27, h27⟩ := exists_ball_lp_le_grad_add_pow_of_globalBounds (N := N) (a := a) hp
    hγ hS₀ (by positivity : 0 < 2 * R) hε₀_27
  obtain ⟨S_28, hS_28, h28⟩ := exists_ball_grad_sq_le_mul_deriv_of_globalBounds (N := N) (a := a)
    hp hγ hS₀ hR
  obtain ⟨C_nl, hC_nl, hnl_all⟩ := exists_scaled_nonlinearity_upper hp a
  obtain ⟨C_nl_ε, hC_nl_ε, hnl_pt⟩ := hnl_all ε' hε'_mem
  let ψ := radialCutoff (N := N) R
  have hψ_cd2 : ContDiff ℝ 2 ψ := (contDiff_radialCutoff hR).of_le (by simp)
  obtain ⟨C_MR, hC_MR, hMR⟩ := PDE.exists_localized_heat_timeDeriv_mixedLp_le (N := N) hr1 hm1 hR
    hψ_cd2 fun y hy ↦ radialCutoff_eq_zero_of_notMem_ball hR hy
  let μ_CL : ℝ := (μ_in + γ * q) / (β * q) + γ / 2
  let μ_out : ℝ := μ_CL * q' + γ / α + (μ_in + γ * q) / α' + γ * q'
  have hμ_CL_nn : 0 ≤ μ_CL := by dsimp only [μ_CL]; positivity
  refine ⟨c_in + 1, by linarith only [hc_in], max S_in (max S_27 S_28) + 1,
    by linarith only [hS_in, le_max_left S_in (max S_27 S_28)], μ_out,
    by dsimp only [μ_out]; positivity, ?_, ?_⟩
  · rintro rfl rfl; dsimp only [μ_out, μ_CL]; ring
  intro T K u hu hbds
  obtain ⟨K_prev, hK_prev, hprev⟩ := h_prev hu hbds
  obtain ⟨K₁₄, hK₁₄, h14_raw⟩ := h27 hu hbds
  obtain ⟨K₁₆, hK₁₆, h16⟩ := h28 hu hbds
  obtain ⟨_, hK, _⟩ := (hasGlobalSimilarityBounds_iff N p a T γ S₀ K u).mp hbds
  have h14 : ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ}, max (1 - Real.log T) S_27 ≤ s →
      let w := similarityTransform p a T x₀ u
      ∫ y in Metric.ball 0 (2 * R), |w s y| ^ β ≤
        K₁₄ * ((∫ y in Metric.ball 0 (4 * R), ‖∇ (w s) y‖ ^ 2) + s ^ γ) := fun x₀ s hs_s ↦ by
    have h := h14_raw x₀ hs_s; rwa [show 2 * (2 * R) = 4 * R by ring, ← hβ_eq] at h
  let A_t : ℝ := (2 * K₁₄) ^ q * (K_prev + 2 ^ (γ * q))
  let B_t : ℝ := Real.exp (R ^ 2) * K
  let C_w : ℝ := C_CL * (A_t ^ (1 / (β * q)) + B_t ^ (1 / 2 : ℝ))
  let B₂ : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball 0 (2 * R)
  let V₂ : ℝ := volume.real B₂
  let C_f : ℝ := (4 * 4) ^ m * (max (R ^ m) (max ((1 / (p - 1) * (1 + |a|)) ^ m)
    (max (C_nl ^ m) (V₂ ^ (m / r) * C_nl_ε ^ m))))
  let C_gr : ℝ := V₂ ^ (m / r - m / 2)
  let C_wr : ℝ := V₂ ^ (m / r - m / β) * (2 * K₁₄) ^ (m / β)
  let C_wβ : ℝ := (2 * K₁₄) ^ (m / r)
  let K_mr : ℝ := (C_f + 1) * (C_gr + C_wr + C_wβ + 1) *
    (K_prev * (2 + 2 ^ μ_in) + 2 * 2 ^ (γ * q) + 2)
  let K_out : ℝ := 2 ^ q' * ((K₁₆ * C_w) ^ q' *
    (Real.exp (R ^ 2) * K) ^ (1 / α) * (C_MR * K_mr) ^ (1 / α') + (K₁₆ * 2 ^ γ) ^ q')
  have hC_w_pos : 0 < C_w := by dsimp only [C_w, A_t, B_t]; positivity
  have hV₂_pos : 0 < V₂ :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by positivity)).ne'
      measure_ball_lt_top.ne
  have hC_f_pos : 0 < C_f := by
    dsimp only [C_f]; have : 0 < R ^ m := Real.rpow_pos_of_pos hR m; positivity
  have hK_mr_pos : 0 < K_mr := by dsimp only [K_mr, C_gr, C_wr, C_wβ]; positivity
  refine ⟨K_out, by dsimp only [K_out]; positivity, fun x₀ {s} hs ↦ ?_⟩
  intro w
  obtain ⟨hs_l, hs_r⟩ := max_le_iff.mp hs
  have hs_in : max (c_in - Real.log T) S_in ≤ s - 1 :=
    max_le (by linarith only [hs_l]) (by linarith only [le_max_left S_in (max S_27 S_28), hs_r])
  have hs_27 : max (1 - Real.log T) S_27 ≤ s - 1 :=
    max_le (by linarith only [hc_in, hs_l])
      (by linarith only [(le_max_left S_27 S_28).trans (le_max_right S_in _), hs_r])
  have hs_28 : max (1 - Real.log T) S_28 ≤ s :=
    max_le (by linarith only [hc_in, hs_l])
      (by linarith only [(le_max_right S_27 S_28).trans (le_max_right S_in _), hs_r])
  have hs_S₀ : max (1 - Real.log T) S₀ ≤ s :=
    max_le ((le_max_left _ _).trans hs_28) (hS_28.trans ((le_max_right _ _).trans hs_28))
  have hs1_ge1 : 1 ≤ s - 1 := hS₀.trans (hS_in.trans ((le_max_right _ _).trans hs_in))
  have ⟨hs_ge2, hs_ge1, hs0, hsT⟩ : 2 ≤ s ∧ 1 ≤ s ∧ 0 < s ∧ -Real.log T < s :=
    ⟨by linarith only [hs1_ge1], by linarith only [hs1_ge1], by linarith only [hs1_ge1],
      by linarith only [le_max_left (1 - Real.log T) S₀, hs_S₀]⟩
  obtain ⟨_, _, hsub_bd⟩ :=
    exists_subslab_bounds_similarityTransform hp hu hs0 hsT (le_add_of_nonneg_right zero_le_one)
  obtain ⟨_, _, hgw_c, _, hdt_c⟩ := hsub_bd x₀
  have hψ_c := (contDiff_radialCutoff (N := N) hR).continuous
  have hc_grad_q' := continuousOn_ball_sq_rpow
    ((hgw_c.mono (prod_mono Subset.rfl (subset_univ _))).norm) hq'0.le (R := R)
  have hc_psi_dt : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
      ψ q.2 * deriv (fun r ↦ w r q.2) q.1) (Icc s (s + 1) ×ˢ Metric.closedBall 0 (2 * R)) :=
    (hψ_c.comp continuous_snd).continuousOn.mul
      (hdt_c.mono (prod_mono Subset.rfl (subset_univ _)))
  have hc_f_time := continuousOn_ball_rpow_rpow hc_psi_dt.abs zero_le_two
    (β := q' * (1 - θ) / 2) (by positivity) (R := 2 * R)
  simp_rw [Real.rpow_two] at hc_f_time
  have hc_g_time := continuousOn_ball_rpow_rpow hc_psi_dt.abs hr0.le
    (β := q' * θ / r) (by positivity) (R := 2 * R)
  have hc_rhs_time : ContinuousOn (fun τ ↦ 2 ^ q' * ((K₁₆ * C_w) ^ q' * s ^ (μ_CL * q') *
      ((∫ y in B₂, |ψ y * deriv (fun r ↦ w r y) τ| ^ 2) ^ (q' * (1 - θ) / 2) *
        (∫ y in B₂, |ψ y * deriv (fun r ↦ w r y) τ| ^ r) ^ (q' * θ / r)) +
      (K₁₆ * 2 ^ γ) ^ q' * s ^ (γ * q'))) (Icc s (s + 1)) :=
    ((continuousOn_const (c := 2 ^ q')).mul
      (((continuousOn_const (c := (K₁₆ * C_w) ^ q' * s ^ (μ_CL * q'))).mul
        (hc_f_time.mul hc_g_time)).add
        (continuousOn_const (c := (K₁₆ * 2 ^ γ) ^ q' * s ^ (γ * q'))))).congr
      fun _ _ ↦ by dsimp only [Pi.mul_apply, Pi.add_apply]
  have h_mono_time := setIntegral_mono_on (hc_grad_q'.integrableOn_Icc (μ := volume))
    (hc_rhs_time.integrableOn_Icc (μ := volume)) measurableSet_Icc fun τ hτ ↦
      similarityTransform_ball_grad_pt_le hp hγ hS₀ hR hq hq' hβ2 hr0 hlam0 hlam'0 hθ0 hθ1
        hlam_conj hθ_eq hc_in hS_in hμ_in hC_CL hK_prev hK₁₄ hK₁₆ hK hu hbds
        (fun x₀ {s₀} hs0' hsT' {t} ht ↦ hCL hu x₀ hs0' hsT' ht) h14 h16 hprev x₀
        (hs_in.trans (by linarith only)) (hs_27.trans (by linarith only)) hs_28 hs_S₀ hs_ge2 hτ
  have ha_time := integral_add
    (((continuousOn_const (c := (K₁₆ * C_w) ^ q' * s ^ (μ_CL * q'))).mul
      (hc_f_time.mul hc_g_time)).integrableOn_Icc (μ := volume))
    ((continuousOn_const (c := (K₁₆ * 2 ^ γ) ^ q' * s ^ (γ * q'))).integrableOn_Icc
      (μ := volume))
  dsimp only [Pi.mul_apply, Pi.add_apply] at ha_time
  rw [integral_const_mul, ha_time, integral_const_mul, setIntegral_const, Measure.real,
    Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
    at h_mono_time
  have h_time_hol := setIntegral_mul_le_rpow_Icc
    ⟨by simpa only [one_div, inv_one] using hα_conj, hα0, hα'0⟩
    (f := fun τ ↦ (∫ y in B₂, |ψ y * deriv (fun r ↦ w r y) τ| ^ 2) ^ (q' * (1 - θ) / 2))
    (g := fun τ ↦ (∫ y in B₂, |ψ y * deriv (fun r ↦ w r y) τ| ^ r) ^ (q' * θ / r))
    (fun _ _ ↦ Real.rpow_nonneg (setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _) _)
    (fun _ _ ↦ Real.rpow_nonneg (setIntegral_nonneg measurableSet_ball fun _ _ ↦
      Real.rpow_nonneg (abs_nonneg _) r) _)
    hc_f_time hc_g_time
  have h_psi_le_dt : ∫ τ in Icc s (s + 1), ∫ y in B₂, |ψ y * deriv (fun r ↦ w r y) τ| ^ 2 ≤
      Real.exp (R ^ 2) * K * s ^ γ := by
    refine (setIntegral_mono_on
      ((continuousOn_setIntegral_ball_of_continuousOn (hc_psi_dt.abs.pow 2)).integrableOn_Icc
        (μ := volume))
      ((continuousOn_setIntegral_ball_of_continuousOn
        ((hdt_c.mono (prod_mono Subset.rfl (subset_univ _))).pow 2)).integrableOn_Icc
          (μ := volume))
      measurableSet_Icc fun τ hτ ↦ ?_).trans
      (similarityTransform_ball_deriv_sq_slab_le hp hS₀ hu hbds hs_S₀ x₀)
    have hdt_cτ := (contDiff_one_deriv_similarityTransform hp x₀ hu
      (hs0.trans_le hτ.1) (hsT.trans_le hτ.1)).continuous
    refine setIntegral_mono_on
      (integrableOn_ball_of_continuous (R := 2 * R) ((hψ_c.mul hdt_cτ).abs.pow 2))
      (integrableOn_ball_of_continuous (R := 2 * R) (hdt_cτ.pow 2)) measurableSet_ball
      fun y _ ↦ ?_
    dsimp only [Pi.pow_apply]; rw [sq_abs, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (radialCutoff_nonneg R y) (radialCutoff_le_one R y))
  have h_t1_bd : (∫ τ in Icc s (s + 1),
        ((∫ y in B₂, |ψ y * deriv (fun r ↦ w r y) τ| ^ 2) ^ (q' * (1 - θ) / 2)) ^ α) ^ (1 / α) ≤
      (Real.exp (R ^ 2) * K) ^ (1 / α) * s ^ (γ / α) := by
    have h_t1_eq : ∫ τ in Icc s (s + 1),
          ((∫ y in B₂, |ψ y * deriv (fun r ↦ w r y) τ| ^ 2) ^ (q' * (1 - θ) / 2)) ^ α =
        ∫ τ in Icc s (s + 1), ∫ y in B₂, |ψ y * deriv (fun r ↦ w r y) τ| ^ 2 :=
      setIntegral_congr_fun measurableSet_Icc fun τ _ ↦ by
        have hnn : 0 ≤ ∫ y in B₂, |ψ y * deriv (fun r ↦ w r y) τ| ^ 2 :=
          setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
        rw [← Real.rpow_mul hnn, show q' * (1 - θ) / 2 * α = 1 by
          rw [div_mul_eq_mul_div, hα_eq]; norm_num, Real.rpow_one]
    rw [h_t1_eq]
    have hnn : 0 ≤ ∫ τ in Icc s (s + 1), ∫ y in B₂, |ψ y * deriv (fun r ↦ w r y) τ| ^ 2 :=
      setIntegral_nonneg measurableSet_Icc fun _ _ ↦
        setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
    have hp_le := Real.rpow_le_rpow hnn h_psi_le_dt (one_div_pos.mpr hα0).le
    rwa [Real.mul_rpow (by positivity) (Real.rpow_nonneg hs0.le γ), ← Real.rpow_mul hs0.le,
      mul_one_div] at hp_le
  obtain ⟨hcw_oo, hcdw_oo, hcgw_oo, hclw_oo, hw_c2, hw_der⟩ :=
    continuousOn_similarityTransform_Ioo hp hu x₀ (s_lo := s - 1) (s_hi := s + 2)
      (by linarith only [hs1_ge1]) (by
        linarith only [hc_in, le_max_left (c_in - Real.log T) S_in, hs_in]) (by linarith only)
  have h_mr_comb : ∫ τ in Icc s (s + 1),
        (∫ y in B₂, |ψ y * deriv (fun r ↦ w r y) τ| ^ r) ^ (m / r) ≤
      (C_MR * K_mr) * s ^ (μ_in + γ * q) := by
    have h1 := (hMR s hcw_oo hcdw_oo hcgw_oo hclw_oo hw_c2 hw_der).trans
      (mul_le_mul_of_nonneg_left (similarityTransform_maxreg_rhs_slab_le hp hγ hS₀ hR hq hβ2 hr1
        hm1 hr2 hrβ hprod hm_half hm_β hm_r hK_prev hK₁₄ hC_nl hC_nl_ε hc_in hS_in hμ_in hnl_pt
        hu h14 hprev x₀ hs_in hs_27) hC_MR.le)
    dsimp only [w, ψ, B₂, V₂, C_f, C_gr, C_wr, C_wβ, K_mr] at h1 ⊢; exact h1.trans_eq (by ring)
  have h_t2_bd : (∫ τ in Icc s (s + 1),
        ((∫ y in B₂, |ψ y * deriv (fun r ↦ w r y) τ| ^ r) ^ (q' * θ / r)) ^ α') ^ (1 / α') ≤
      (C_MR * K_mr) ^ (1 / α') * s ^ ((μ_in + γ * q) / α') := by
    have h_t2_eq : ∫ τ in Icc s (s + 1),
          ((∫ y in B₂, |ψ y * deriv (fun r ↦ w r y) τ| ^ r) ^ (q' * θ / r)) ^ α' =
        ∫ τ in Icc s (s + 1), (∫ y in B₂, |ψ y * deriv (fun r ↦ w r y) τ| ^ r) ^ (m / r) :=
      setIntegral_congr_fun measurableSet_Icc fun τ _ ↦ by
        have hnn : 0 ≤ ∫ y in B₂, |ψ y * deriv (fun r ↦ w r y) τ| ^ r :=
          setIntegral_nonneg measurableSet_ball fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) r
        rw [← Real.rpow_mul hnn, show q' * θ / r * α' = m / r by rw [div_mul_eq_mul_div, hm_eq]]
    rw [h_t2_eq]
    have hnn : 0 ≤ ∫ τ in Icc s (s + 1),
        (∫ y in B₂, |ψ y * deriv (fun r ↦ w r y) τ| ^ r) ^ (m / r) :=
      setIntegral_nonneg measurableSet_Icc fun _ _ ↦ Real.rpow_nonneg
        (setIntegral_nonneg measurableSet_ball fun _ _ ↦
          Real.rpow_nonneg (abs_nonneg _) r) (m / r)
    have hp_le := Real.rpow_le_rpow hnn h_mr_comb (one_div_pos.mpr hα'0).le
    rwa [Real.mul_rpow (mul_pos hC_MR hK_mr_pos).le (Real.rpow_nonneg hs0.le _),
      ← Real.rpow_mul hs0.le, mul_one_div] at hp_le
  have h_time_prod := h_time_hol.trans (mul_le_mul h_t1_bd h_t2_bd
    (Real.rpow_nonneg (setIntegral_nonneg measurableSet_Icc (μ := volume) fun _ _ ↦
      Real.rpow_nonneg (Real.rpow_nonneg (setIntegral_nonneg measurableSet_ball (μ := volume)
        fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) r) _) _) _) (by positivity))
  have hs_pows : s ^ (μ_CL * q') * (s ^ (γ / α) * s ^ ((μ_in + γ * q) / α')) ≤ s ^ μ_out := by
    rw [← Real.rpow_add hs0, ← Real.rpow_add hs0]
    exact Real.rpow_le_rpow_of_exponent_le hs_ge1
      (by dsimp only [μ_out]; linarith only [mul_nonneg hγ hq'0.le])
  have hs_pow2 : s ^ (γ * q') ≤ s ^ μ_out :=
    Real.rpow_le_rpow_of_exponent_le hs_ge1 (by
      dsimp only [μ_out]; linarith only [mul_nonneg hμ_CL_nn hq'0.le,
        (by positivity : 0 ≤ γ / α), (by positivity : 0 ≤ (μ_in + γ * q) / α')])
  have h1 := (mul_le_mul_of_nonneg_left h_time_prod
    (by positivity : 0 ≤ (K₁₆ * C_w) ^ q' * s ^ (μ_CL * q'))).trans
    ((mul_le_mul_of_nonneg_left hs_pows (by positivity :
      0 ≤ (K₁₆ * C_w) ^ q' * (Real.exp (R ^ 2) * K) ^ (1 / α) * (C_MR * K_mr) ^ (1 / α'))
      ).trans_eq' (by ring))
  have h2 := mul_le_mul_of_nonneg_left hs_pow2 (by positivity : 0 ≤ (K₁₆ * 2 ^ γ) ^ q')
  exact h_mono_time.trans ((mul_le_mul_of_nonneg_left (add_le_add h1 h2)
    (by positivity : 0 ≤ (2 : ℝ) ^ q')).trans_eq (by dsimp only [K_out]; ring))

end Papers.arxiv_2102_00768

end
