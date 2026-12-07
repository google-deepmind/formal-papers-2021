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

public import Papers.arxiv_2102_00768.GMSExponents

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# GMS Slab Bootstrap, Proposition 2.5, Lemma 2.9, Proposition 2.1, and Remark 2.1

Completes the Giga–Matsui–Sasayama (GMS) maximal-regularity slab bootstrap and polynomial
$H^1_{\mathrm{loc}}$ / $L^r_{\mathrm{loc}}$ bounds in similarity variables for solutions of
$\partial_t u = \Delta u + |u|^{p-1} u \log^a(2 + u^2)$ from Hamza–Zaag (`arXiv:2102.00768v2`):

- **Parameterized $\gamma \ge 0$ GMS bootstrap**: `exists_grad_l2_slab_pow_of_globalBounds`,
  `exists_lp_slab_of_globalBounds`, `exists_lp_pointwise_of_globalBounds`, and
  `exists_lp_slab_and_pointwise_of_globalBounds`, preserving $\gamma = 0 \implies \mu = 0$ for
  reuse in both Section 2 ($\gamma = b + 1$) and Section 3.3 ($\gamma = 0$).
- **Proposition 2.5 (`\label{19dec3bis1}`)**: `exists_similarity_lp_slab_bounds`, proving the
  unit-slab $L^{p-\varepsilon+1}(\mathbf{B}_R)$ bound $(A_{q, R, \varepsilon})$ for all
  $q \ge 2$ and $\varepsilon \in (0, \varepsilon_1]$.
- **Lemma 2.9 (`\label{lem24}`), Proposition 2.1 (`\label{prop21}`), Remark 2.1
  (`\label{polybound}`)**: `exists_cutoff_nonlinear_sublinear_grad_bound`,
  `exists_ball_h1_poly_bound`, and `exists_ball_sobolev_poly_bound` for every dimension
  $N \ge 0$ and Sobolev-subcritical $p$.

## Main declarations

- `exists_grad_l2_slab_pow_of_globalBounds`: parameterized $\gamma \ge 0$ unit-slab
  $L^{2q}(\mathbf{B}_R)$ gradient bootstrap.
- `exists_lp_slab_of_globalBounds`, `exists_lp_pointwise_of_globalBounds`,
  `exists_lp_slab_and_pointwise_of_globalBounds`: parameterized $\gamma \ge 0$ unit-slab and
  pointwise $L^{p+1-\varepsilon}(\mathbf{B}_R)$ polynomial bounds.
- `exists_similarity_lp_slab_bounds`: Proposition 2.5 (`\label{19dec3bis1}`,
  $(A_{q, R, \varepsilon})$).
- `exists_cutoff_nonlinear_sublinear_grad_bound`: Lemma 2.9 (`\label{lem24}`, `\eqref{s40}`).
- `exists_ball_h1_poly_bound`: Proposition 2.1 (`\label{prop21}`, `\eqref{feb19}`).
- `exists_ball_sobolev_poly_bound`: Remark 2.1 (`\label{polybound}`, `\eqref{16dec5bis}`).

## Source correspondence

Formalizes Section 2 (`\label{prop21}`, `\eqref{feb19}`, `\label{polybound}`, `\eqref{16dec5bis}`,
`\label{19dec3bis1}`, `\eqref{equ:keyintW}`–`\eqref{116jan44iii1}`, `\eqref{equ:tmp2key11}`–
`\eqref{second222}`) in `main.tex` (`arXiv:2102.00768v2`).

## Formalization notes

None.
-/

public section
noncomputable section

open Filter Gradient InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2102_00768

/-! ### Part 1: Continuity, algebraic, and uniform-threshold Lemma 2.7 helpers -/

private lemma rpow_two_add_le' {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    (a + b) ^ r ≤ 2 ^ r * (a ^ r + b ^ r) := by
  have h1 : a + b ≤ 2 * max a b := by linarith only [le_max_left a b, le_max_right a b]
  have h2 := Real.rpow_le_rpow (add_nonneg ha hb) h1 hr
  rw [Real.mul_rpow zero_le_two (le_max_of_le_left ha)] at h2
  have h3 : (max a b) ^ r ≤ a ^ r + b ^ r := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; linarith only [Real.rpow_nonneg ha r]
    · rw [max_eq_left hba]; linarith only [Real.rpow_nonneg hb r]
  exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))

private lemma rpow_le_one_add_rpow' {x ρ q : ℝ} (hx : 0 ≤ x) (hρ0 : 0 ≤ ρ) (hρq : ρ ≤ q) :
    x ^ ρ ≤ 1 + x ^ q := by
  by_cases hx1 : x ≤ 1
  · linarith only [Real.rpow_le_one hx hx1 hρ0, Real.rpow_nonneg hx q]
  · linarith only [Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx1) hρq]

private lemma integrableOn_ball_of_continuous' {N : ℕ} {R : ℝ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : Continuous f) :
    IntegrableOn f (Metric.ball 0 R) volume :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
    Metric.ball_subset_closedBall

private lemma hasCompactSupport_of_zero_outside_ball' {N : ℕ} {E : Type*} [Zero E] (R : ℝ)
    {f : EuclideanSpace ℝ (Fin N) → E} (hf : ∀ y, y ∉ Metric.ball 0 (2 * R) → f y = 0) :
    HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R)) fun y hy ↦ by
    by_contra hnot; exact hy (hf y fun hb ↦ hnot (Metric.ball_subset_closedBall hb))

private lemma continuousOn_setIntegral_ball_of_continuousOn' {N : ℕ} {a b R : ℝ}
    {F : ℝ × EuclideanSpace ℝ (Fin N) → ℝ}
    (hF : ContinuousOn F (Icc a b ×ˢ Metric.closedBall 0 R)) :
    ContinuousOn
      (fun τ ↦ ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R, F (τ, y)) (Icc a b) := by
  let B : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball 0 R
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_Icc.prod
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) R)).exists_bound_of_continuousOn hF
  intro s hs
  change Tendsto (fun τ ↦ ∫ y in B, F (τ, y)) (𝓝[Icc a b] s) (𝓝 (∫ y in B, F (s, y)))
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ max 0 M₀) ?_ ?_
    (integrableOn_const measure_ball_lt_top.ne) ?_
  · exact eventually_nhdsWithin_of_forall fun τ hτ ↦
      (hF.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy ↦ ⟨hτ, Metric.ball_subset_closedBall hy⟩).aestronglyMeasurable
        measurableSet_ball
  · refine eventually_nhdsWithin_of_forall fun τ hτ ↦ ?_
    rw [ae_restrict_iff' measurableSet_ball]
    exact ae_of_all _ fun y hy ↦
      (hM₀ (τ, y) ⟨hτ, Metric.ball_subset_closedBall hy⟩).trans (le_max_right 0 M₀)
  · rw [ae_restrict_iff' measurableSet_ball]
    exact ae_of_all _ fun y hy ↦
      (hF.comp (continuous_id.prodMk continuous_const).continuousOn
        fun τ hτ ↦ ⟨hτ, Metric.ball_subset_closedBall hy⟩) s hs

private lemma continuousOn_ball_rpow_rpow' {N : ℕ} {a b R α β : ℝ}
    {F : ℝ × EuclideanSpace ℝ (Fin N) → ℝ}
    (hF : ContinuousOn F (Icc a b ×ˢ Metric.closedBall 0 R)) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ContinuousOn (fun τ ↦
      (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R, (F (τ, y)) ^ α) ^ β)
      (Icc a b) :=
  (continuousOn_setIntegral_ball_of_continuousOn'
    (hF.rpow_const fun _ _ ↦ Or.inr hα)).rpow_const fun _ _ ↦ Or.inr hβ

private lemma continuousOn_ball_sq_rpow' {N : ℕ} {a b R β : ℝ}
    {F : ℝ × EuclideanSpace ℝ (Fin N) → ℝ}
    (hF : ContinuousOn F (Icc a b ×ˢ Metric.closedBall 0 R)) (hβ : 0 ≤ β) :
    ContinuousOn (fun τ ↦
      (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R, (F (τ, y)) ^ 2) ^ β) (Icc a b) :=
  (continuousOn_setIntegral_ball_of_continuousOn' (hF.pow 2)).rpow_const fun _ _ ↦ Or.inr hβ

private lemma integrable_mul_sq_gw' {N : ℕ} {f ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    {M : ℝ} (hf : Integrable (fun y ↦ f y * gaussianWeight y) volume)
    (hψ : Continuous ψ) (hM : ∀ y, |ψ y| ≤ M) :
    Integrable (fun y ↦ f y * (ψ y) ^ 2 * gaussianWeight y) volume := by
  refine ((hf.abs.const_mul (M ^ 2)).mono'
    ((hf.aestronglyMeasurable.mul (hψ.pow 2).aestronglyMeasurable).congr
      (ae_of_all _ fun y ↦ by dsimp only [Pi.mul_apply, Pi.pow_apply]; ring))
    (ae_of_all _ fun y ↦ ?_))
  have hψ2 : (ψ y) ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM y) 2
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (ψ y)),
    abs_of_pos (gaussianWeight_pos y), abs_mul, abs_of_pos (gaussianWeight_pos y)]
  calc |f y| * (ψ y) ^ 2 * gaussianWeight y
      = (ψ y) ^ 2 * (|f y| * gaussianWeight y) := by ring
    _ ≤ M ^ 2 * (|f y| * gaussianWeight y) :=
        mul_le_mul_of_nonneg_right hψ2 (mul_nonneg (abs_nonneg _) (gaussianWeight_pos y).le)

private lemma similarityTransform_ball_deriv_sq_slab_le_ball {N : ℕ} {p a T γ S₀ K R s : ℝ}
    (hp : 1 < p) (hS₀ : 1 ≤ S₀)
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsSemilinearHeatBlowUpSol N p a T u)
    (hbds : HasGlobalSimilarityBounds N p a T γ S₀ K u)
    (hs : max (1 - Real.log T) S₀ ≤ s) :
    let w := similarityTransform p a T
    ∀ x₀ : EuclideanSpace ℝ (Fin N),
      ∫ τ in Icc s (s + 1),
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
          (deriv (fun r ↦ w x₀ u r y) τ) ^ 2 ≤ Real.exp (R ^ 2 / 4) * K * s ^ γ := by
  intro w x₀
  have hs1 : 1 ≤ s := hS₀.trans ((le_max_right (1 - Real.log T) S₀).trans hs)
  have ⟨hs0, hsT⟩ : 0 < s ∧ -Real.log T < s :=
    ⟨by linarith only [hs1], by linarith only [le_max_left (1 - Real.log T) S₀, hs]⟩
  obtain ⟨_, _, hsub_bd⟩ :=
    exists_subslab_bounds_similarityTransform hp hu hs0 hsT (le_add_of_nonneg_right zero_le_one)
  obtain ⟨_, _, _, _, hdt_c⟩ := hsub_bd x₀
  have hdt_sq_c := continuousOn_ball_sq_rpow'
    (hdt_c.mono (prod_mono Subset.rfl (subset_univ _))) (R := R) one_pos.le
  have hsum_c : ContinuousOn (fun τ ↦
      Real.exp (R ^ 2 / 4) * ∫ y, (‖∇ (w x₀ u τ) y‖ ^ 2 +
        (deriv (fun r ↦ w x₀ u r y) τ) ^ 2 + (w x₀ u τ y) ^ 2) * gaussianWeight y)
      (Icc s (s + 1)) := by
    have hs_le : s ≤ s + 1 := le_add_of_nonneg_right zero_le_one
    refine ((continuousOn_const (c := Real.exp (R ^ 2 / 4))).mul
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
      (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
        (deriv (fun r ↦ w x₀ u r y) τ) ^ 2) ≤
      Real.exp (R ^ 2 / 4) * ∫ y, (‖∇ (w x₀ u τ) y‖ ^ 2 +
        (deriv (fun r ↦ w x₀ u r y) τ) ^ 2 + (w x₀ u τ y) ^ 2) * gaussianWeight y := by
    intro τ hτ
    have ⟨hτ0, hτT⟩ : 0 < τ ∧ -Real.log T < τ := ⟨hs0.trans_le hτ.1, hsT.trans_le hτ.1⟩
    have hi_dt := integrable_deriv_w_sq_gaussianWeight hp x₀ hu hτ0 hτT
    have hi_sum : Integrable (fun y ↦ (‖∇ (w x₀ u τ) y‖ ^ 2 +
        (deriv (fun r ↦ w x₀ u r y) τ) ^ 2 + (w x₀ u τ y) ^ 2) * gaussianWeight y) :=
      (((integrable_grad_w_sq_gaussianWeight hp x₀ hu hτ0 hτT).add hi_dt).add
        (integrable_w_sq_gaussianWeight hp x₀ hu hτ0 hτT)).congr
        (ae_of_all _ fun y ↦ by dsimp only [Pi.add_apply]; ring)
    have h1 : ∫ y in Metric.ball 0 R, (deriv (fun r ↦ w x₀ u r y) τ) ^ 2 ≤
        ∫ y in Metric.ball 0 R,
          Real.exp (R ^ 2 / 4) * ((deriv (fun r ↦ w x₀ u r y) τ) ^ 2 * gaussianWeight y) := by
      refine setIntegral_mono_on (integrableOn_ball_of_continuous' (R := R)
        ((contDiff_one_deriv_similarityTransform hp x₀ hu hτ0 hτT).continuous.pow 2))
        (hi_dt.const_mul _).integrableOn measurableSet_ball fun y hy ↦ ?_
      rw [mem_ball_zero_iff] at hy
      have hgw : 1 ≤ Real.exp (R ^ 2 / 4) * gaussianWeight y := by
        rw [gaussianWeight_def, ← Real.exp_add, Real.one_le_exp_iff]
        linarith only [pow_le_pow_left₀ (norm_nonneg _) hy.le 2]
      linarith only [mul_le_mul_of_nonneg_left hgw (sq_nonneg (deriv (fun r ↦ w x₀ u r y) τ))]
    have h2 : ∫ y in Metric.ball 0 R,
          Real.exp (R ^ 2 / 4) * ((deriv (fun r ↦ w x₀ u r y) τ) ^ 2 * gaussianWeight y) ≤
        Real.exp (R ^ 2 / 4) * ∫ y, (deriv (fun r ↦ w x₀ u r y) τ) ^ 2 * gaussianWeight y := by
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
  have hmul := mul_le_mul_of_nonneg_left hgb3 (Real.exp_pos (R ^ 2 / 4)).le
  dsimp only [w] at hmono hmul ⊢; linarith only [hmono, hmul]

private lemma ball_lp_le_grad_add_pow_uniform_S {N : ℕ} {p a γ S₀ R : ℝ}
    (hp : 1 < p) (hγ : 0 ≤ γ) (hS₀ : 1 ≤ S₀) (hR : 0 < R) :
    ∃ S ≥ S₀, ∀ {T K : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
      IsSemilinearHeatBlowUpSol N p a T u →
      HasGlobalSimilarityBounds N p a T γ S₀ K u →
      ∀ {ε : ℝ}, ε ∈ Ioo 0 (p - 1) →
        ∃ K₁₄ > (0 : ℝ), ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ},
          max (1 - Real.log T) S ≤ s →
          let w := similarityTransform p a T x₀ u
          ∫ y in Metric.ball 0 R, |w s y| ^ (p - ε + 1) ≤
            K₁₄ * ((∫ y in Metric.ball 0 (2 * R), ‖∇ (w s) y‖ ^ 2) + s ^ γ) := by
  have hpm : 0 < p - 1 := sub_pos.mpr hp
  obtain ⟨S, hS, hloc⟩ := exists_abs_localEnergy_le_of_globalBounds (N := N) hp hγ hS₀ hR
  let Mρ : ℝ := max 1 (∫ y : EuclideanSpace ℝ (Fin N), gaussianWeight y)
  let cR : ℝ := Real.exp (-R ^ 2 / 4)
  have hcR : 0 < cR := Real.exp_pos _
  refine ⟨S, hS, fun {T K u} hu hbds {ε} hε ↦ ?_⟩
  have hpε : 0 ≤ p - ε + 1 := by linarith only [hε.2]
  obtain ⟨Q, hQ, hE_bd⟩ := hloc hu hbds
  obtain ⟨_, hK, hgb⟩ := (hasGlobalSimilarityBounds_iff N p a T γ S₀ K u).mp hbds
  obtain ⟨Cε, hCε, hpot_lo⟩ := exists_scaled_potential_lower hp a ε hε
  let K₁₄ : ℝ := cR⁻¹ * max (1 / 2) (K / (2 * (p - 1)) + Q + Cε * Mρ) + 1
  refine ⟨K₁₄, by dsimp only [K₁₄]; positivity, fun x₀ {s} hs ↦ ?_⟩
  intro w
  let ψ := radialCutoff (N := N) R
  have hψ_cd1 : ContDiff ℝ 1 ψ := (contDiff_radialCutoff hR).of_le (by simp)
  have hψ_le1 : ∀ y, |ψ y| ≤ 1 := fun y ↦ by
    rw [abs_of_nonneg (radialCutoff_nonneg R y)]; exact radialCutoff_le_one R y
  have hsS₀ : max (1 - Real.log T) S₀ ≤ s :=
    max_le ((le_max_left (1 - Real.log T) S).trans hs)
      (hS.trans ((le_max_right (1 - Real.log T) S).trans hs))
  have hs1 : 1 ≤ s := hS₀.trans ((le_max_right _ _).trans hsS₀)
  have hs0 : 0 < s := by linarith only [hs1]
  have hsT : -Real.log T < s := by linarith only [le_max_left (1 - Real.log T) S, hs]
  have hsγ_ge1 : 1 ≤ s ^ γ := Real.one_le_rpow hs1 hγ
  have hsp := localEnergy_split hp x₀ hu hψ_cd1.continuous hψ_le1 hs0 hsT
  have hE_lo : -(Q * s ^ γ) ≤ localEnergy p a s ψ (w s) := (abs_le.mp (hE_bd x₀ hs)).1
  obtain ⟨_, hw2_gb, _, _, _, _⟩ := hgb x₀ hsS₀
  have hw2_psi : ∫ y, (w s y) ^ 2 * (ψ y) ^ 2 * gaussianWeight y ≤ K * s ^ γ := by
    have hi_w2 := integrable_w_sq_gaussianWeight hp x₀ hu hs0 hsT
    have hm := integral_mono (integrable_mul_sq_gw' hi_w2 hψ_cd1.continuous hψ_le1) hi_w2
      fun y ↦ mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _)
        (pow_le_one₀ (radialCutoff_nonneg R y) (radialCutoff_le_one R y)))
        (gaussianWeight_pos y).le
    dsimp only [w] at hm hw2_gb ⊢; exact hm.trans hw2_gb
  have hgw_ball : ∫ y, ‖∇ (w s) y‖ ^ 2 * (ψ y) ^ 2 * gaussianWeight y ≤
      ∫ y in Metric.ball 0 (2 * R), ‖∇ (w s) y‖ ^ 2 := by
    have hw2 := (contDiff_three_similarityTransform hp x₀ hu hsT).of_le
      (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
    have hgc : Continuous (fun y ↦ ‖∇ (w s) y‖ ^ 2) :=
      ((toDual ℝ _).symm.continuous.comp (hw2.continuous_fderiv (by norm_num))).norm.pow 2
    have hind_int : Integrable ((Metric.ball 0 (2 * R)).indicator fun y ↦ ‖∇ (w s) y‖ ^ 2) :=
      (integrable_indicator_iff measurableSet_ball).mpr
        (integrableOn_ball_of_continuous' (R := 2 * R) hgc)
    have hi_gw := integrable_mul_sq_gw' (integrable_grad_w_sq_gaussianWeight hp x₀ hu hs0 hsT)
      hψ_cd1.continuous hψ_le1
    have hm := integral_mono hi_gw hind_int fun y ↦ by
      by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (2 * R)
      · rw [indicator_of_mem hy]
        have hψ2 : (ψ y) ^ 2 ≤ 1 :=
          pow_le_one₀ (radialCutoff_nonneg R y) (radialCutoff_le_one R y)
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (sq_nonneg _) hψ2) (gaussianWeight_pos y).le |>.trans
          (mul_le_of_le_one_right (sq_nonneg _) (gaussianWeight_le_one y))
      · rw [indicator_of_notMem hy, show ψ y = 0 from radialCutoff_eq_zero_of_notMem_ball hR hy,
          zero_pow two_ne_zero, mul_zero, zero_mul]
    rwa [MeasureTheory.integral_indicator measurableSet_ball] at hm
  let W : ℝ := Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1))
  have hW_nn : 0 ≤ W := by dsimp only [W]; positivity
  have hpot_hi : W * ∫ y, potential p a (scalingPhi p a s * w s y) * (ψ y) ^ 2 *
      gaussianWeight y ≤ 1 / 2 * (∫ y in Metric.ball 0 (2 * R), ‖∇ (w s) y‖ ^ 2) +
        (K / (2 * (p - 1)) + Q) * s ^ γ := by
    have h1 := mul_le_mul_of_nonneg_left hgw_ball (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h2 := mul_le_mul_of_nonneg_left hw2_psi (by positivity : 0 ≤ 1 / (2 * (p - 1)))
    dsimp only [W, ψ, w] at hsp h1 h2 ⊢
    linarith only [hsp, hE_lo, h1, h2,
      (by ring : 1 / (2 * (p - 1)) * (K * s ^ γ) + Q * s ^ γ =
        (K / (2 * (p - 1)) + Q) * s ^ γ)]
  have hcont_lp : Continuous (fun y ↦ |w s y| ^ (p - ε + 1)) :=
    (contDiff_three_similarityTransform hp x₀ hu hsT).continuous.abs.rpow_const fun _ ↦ Or.inr hpε
  have h_lp_int : IntegrableOn (fun y ↦ |w s y| ^ (p - ε + 1)) (Metric.ball 0 R) volume :=
    integrableOn_ball_of_continuous' hcont_lp
  have h_pot_int : Integrable (fun y ↦ potential p a (scalingPhi p a s * w s y) *
      (ψ y) ^ 2 * gaussianWeight y) :=
    integrable_mul_sq_gw' (integrable_potential_gaussianWeight hp x₀ hu hs0 hsT)
      hψ_cd1.continuous hψ_le1
  have h_psi_int : Integrable (fun y ↦ (ψ y) ^ 2 * gaussianWeight y) :=
    (integrable_mul_sq_gw' (f := fun _ ↦ 1) (integrable_gaussianWeight.congr
      (ae_of_all _ fun _ ↦ (one_mul _).symm)) hψ_cd1.continuous hψ_le1).congr
      (ae_of_all _ fun _ ↦ by dsimp only; ring)
  have h_rhs_int : Integrable (fun y ↦ (W * potential p a (scalingPhi p a s * w s y) + Cε) *
      (ψ y) ^ 2 * gaussianWeight y) :=
    ((h_pot_int.const_mul W).add (h_psi_int.const_mul Cε)).congr
      (ae_of_all _ fun y ↦ by dsimp only [Pi.add_apply]; ring)
  have h_ball_mono : cR * (∫ y in Metric.ball 0 R, |w s y| ^ (p - ε + 1)) ≤
      ∫ y in Metric.ball 0 R, (W * potential p a (scalingPhi p a s * w s y) + Cε) *
        (ψ y) ^ 2 * gaussianWeight y := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (h_lp_int.const_mul cR) h_rhs_int.integrableOn measurableSet_ball
      fun y hy ↦ ?_
    have hψ1 : ψ y = 1 := radialCutoff_eq_one_of_mem_ball hy
    have hcR_le : cR ≤ gaussianWeight y := by
      have hyn : ‖y‖ ^ 2 ≤ R ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg y) (mem_ball_zero_iff.mp hy).le 2
      dsimp only [cR]; rw [gaussianWeight_def, Real.exp_le_exp]; linarith only [hyn]
    have hpt := mul_le_mul (hpot_lo s hs1 (w s y)) hcR_le (by positivity)
      (by have := potential_nonneg p a (scalingPhi p a s * w s y); positivity)
    rw [hψ1, one_pow, mul_one]; dsimp only [W] at hpt ⊢; linarith only [hpt]
  have h_glob_le : ∫ y in Metric.ball 0 R, (W * potential p a (scalingPhi p a s * w s y) + Cε) *
        (ψ y) ^ 2 * gaussianWeight y ≤
      W * (∫ y, potential p a (scalingPhi p a s * w s y) * (ψ y) ^ 2 * gaussianWeight y) +
        Cε * Mρ * s ^ γ := by
    have hle := setIntegral_le_integral (s := Metric.ball 0 R) h_rhs_int
      (ae_of_all _ fun y ↦ mul_nonneg (mul_nonneg
        (by have := potential_nonneg p a (scalingPhi p a s * w s y); positivity) (sq_nonneg _))
        (gaussianWeight_pos y).le)
    have hsplit : ∫ y, (W * potential p a (scalingPhi p a s * w s y) + Cε) *
          (ψ y) ^ 2 * gaussianWeight y =
        W * (∫ y, potential p a (scalingPhi p a s * w s y) * (ψ y) ^ 2 * gaussianWeight y) +
          Cε * ∫ y, (ψ y) ^ 2 * gaussianWeight y := by
      calc ∫ y, (W * potential p a (scalingPhi p a s * w s y) + Cε) *
              (ψ y) ^ 2 * gaussianWeight y
          = ∫ y, (W * (potential p a (scalingPhi p a s * w s y) * (ψ y) ^ 2 *
              gaussianWeight y) + Cε * ((ψ y) ^ 2 * gaussianWeight y)) :=
            integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; ring)
        _ = W * (∫ y, potential p a (scalingPhi p a s * w s y) * (ψ y) ^ 2 * gaussianWeight y) +
              Cε * ∫ y, (ψ y) ^ 2 * gaussianWeight y := by
            rw [integral_add (h_pot_int.const_mul W) (h_psi_int.const_mul Cε),
              integral_const_mul, integral_const_mul]
    have hψ_mass : ∫ y, (ψ y) ^ 2 * gaussianWeight y ≤ Mρ := by
      refine (integral_mono h_psi_int integrable_gaussianWeight fun y ↦ ?_).trans
        (le_max_right 1 _)
      exact mul_le_of_le_one_left (gaussianWeight_pos y).le
        (pow_le_one₀ (radialCutoff_nonneg R y) (radialCutoff_le_one R y))
    have hCε_bd : Cε * ∫ y, (ψ y) ^ 2 * gaussianWeight y ≤ Cε * Mρ * s ^ γ :=
      (mul_le_mul_of_nonneg_left hψ_mass hCε.le).trans
        (le_mul_of_one_le_right (by positivity) hsγ_ge1)
    linarith only [hle, hsplit, hCε_bd]
  have hcomb : cR * (∫ y in Metric.ball 0 R, |w s y| ^ (p - ε + 1)) ≤
      1 / 2 * (∫ y in Metric.ball 0 (2 * R), ‖∇ (w s) y‖ ^ 2) +
        (K / (2 * (p - 1)) + Q + Cε * Mρ) * s ^ γ := by
    linarith only [h_ball_mono, h_glob_le, hpot_hi, (by ring :
      (K / (2 * (p - 1)) + Q) * s ^ γ + Cε * Mρ * s ^ γ =
        (K / (2 * (p - 1)) + Q + Cε * Mρ) * s ^ γ)]
  have h1 : 0 ≤ ∫ y in Metric.ball 0 (2 * R), ‖∇ (w s) y‖ ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ s ^ γ := Real.rpow_nonneg hs0.le γ
  have hmax_le : 1 / 2 * (∫ y in Metric.ball 0 (2 * R), ‖∇ (w s) y‖ ^ 2) +
        (K / (2 * (p - 1)) + Q + Cε * Mρ) * s ^ γ ≤
      max (1 / 2) (K / (2 * (p - 1)) + Q + Cε * Mρ) *
        ((∫ y in Metric.ball 0 (2 * R), ‖∇ (w s) y‖ ^ 2) + s ^ γ) := by
    rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) h1)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) h2)
  have hdiv := mul_le_mul_of_nonneg_left (hcomb.trans hmax_le) (inv_pos.mpr hcR).le
  rw [inv_mul_cancel_left₀ hcR.ne', ← mul_assoc] at hdiv
  exact hdiv.trans (mul_le_mul_of_nonneg_right (by dsimp only [K₁₄]; linarith only)
    (add_nonneg h1 h2))

/-! ### Part 2: Parameterized $\gamma \ge 0$ GMS gradient & $L^{p+1-\varepsilon}$ bounds -/

private lemma exists_grad_l2_slab_pow_step_nat {N : ℕ} {p a γ S₀ : ℝ}
    (hp : 1 < p) (hγ : 0 ≤ γ) (hS₀ : 1 ≤ S₀) :
    ∀ (k : ℕ) {R : ℝ}, 0 < R →
      ∃ c₀ ≥ (1 : ℝ), ∃ S ≥ S₀, ∃ μ ≥ (0 : ℝ), (γ = 0 → μ = 0) ∧
        ∀ {T K : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
          IsSemilinearHeatBlowUpSol N p a T u →
          HasGlobalSimilarityBounds N p a T γ S₀ K u →
          ∃ K_k > (0 : ℝ), ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ},
            max (c₀ - Real.log T) S ≤ s →
            let w := similarityTransform p a T x₀ u
            ∫ τ in Icc s (s + 1),
              (∫ y in Metric.ball 0 R, ‖∇ (w τ) y‖ ^ 2) ^ (2 + (k : ℝ) / (p + 1)) ≤
                K_k * s ^ μ := by
  intro k
  induction k with
  | zero =>
    intro R hR
    refine ⟨1, le_rfl, S₀, le_rfl, 2 * γ, by positivity, fun h ↦ by simp [h], ?_⟩
    intro T K u hu hbds
    obtain ⟨_, hK, hgb⟩ := (hasGlobalSimilarityBounds_iff N p a T γ S₀ K u).mp hbds
    refine ⟨(Real.exp (R ^ 2 / 4)) ^ 2 * K, by positivity, fun x₀ {s} hs ↦ ?_⟩
    intro w
    have hs1 : 1 ≤ s := hS₀.trans ((le_max_right _ _).trans hs)
    have hs0 : 0 < s := by linarith only [hs1]
    have hsT : -Real.log T < s := by linarith only [le_max_left (1 - Real.log T) S₀, hs]
    obtain ⟨_, _, hsub_bd⟩ := exists_subslab_bounds_similarityTransform hp hu hs0 hsT
      (le_add_of_nonneg_right zero_le_one)
    obtain ⟨_, _, hgw_c, _, _⟩ := hsub_bd x₀
    have hc_lhs := continuousOn_ball_sq_rpow'
      ((hgw_c.mono (prod_mono Subset.rfl (subset_univ _))).norm) (R := R) zero_le_two
    have hc_gw := continuousOn_integral_grad_w_sq_gaussianWeight hp x₀ hu hs0 hsT
      (le_add_of_nonneg_right zero_le_one)
    have hc_rhs : ContinuousOn (fun τ ↦ (Real.exp (R ^ 2 / 4)) ^ 2 *
        (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) ^ 2) (Icc s (s + 1)) :=
      continuousOn_const.mul (hc_gw.pow 2)
    have h_pt : ∀ τ ∈ Icc s (s + 1),
        (∫ y in Metric.ball 0 R, ‖∇ (w τ) y‖ ^ 2) ^ (2 + ((0 : ℕ) : ℝ) / (p + 1)) ≤
        (Real.exp (R ^ 2 / 4)) ^ 2 * (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) ^ 2 := by
      intro τ hτ
      have hτ0 : 0 < τ := hs0.trans_le hτ.1
      have hτT : -Real.log T < τ := hsT.trans_le hτ.1
      have hw3 := contDiff_three_similarityTransform hp x₀ hu hτT
      have hgc : Continuous (fun y ↦ ‖∇ (w τ) y‖ ^ 2) :=
        ((toDual ℝ _).symm.continuous.comp
          ((hw3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).continuous_fderiv
            (by norm_num))).norm.pow 2
      have hi_gw := integrable_grad_w_sq_gaussianWeight hp x₀ hu hτ0 hτT
      have h_b : ∫ y in Metric.ball 0 R, ‖∇ (w τ) y‖ ^ 2 ≤
          Real.exp (R ^ 2 / 4) * ∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y := by
        have h1 : ∫ y in Metric.ball 0 R, ‖∇ (w τ) y‖ ^ 2 ≤
            ∫ y in Metric.ball 0 R, Real.exp (R ^ 2 / 4) *
              (‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) := by
          refine setIntegral_mono_on (integrableOn_ball_of_continuous' hgc)
            (hi_gw.const_mul _).integrableOn measurableSet_ball fun y hy ↦ ?_
          rw [mem_ball_zero_iff] at hy
          have hgw : 1 ≤ Real.exp (R ^ 2 / 4) * gaussianWeight y := by
            rw [gaussianWeight_def, ← Real.exp_add, Real.one_le_exp_iff]
            linarith only [pow_le_pow_left₀ (norm_nonneg _) hy.le 2]
          linarith only [mul_le_mul_of_nonneg_left hgw (sq_nonneg ‖∇ (w τ) y‖)]
        rw [integral_const_mul] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (setIntegral_le_integral hi_gw
          (ae_of_all _ fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le))
          (Real.exp_pos _).le)
      have hnn_b : 0 ≤ ∫ y in Metric.ball 0 R, ‖∇ (w τ) y‖ ^ 2 :=
        setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
      have hsq := pow_le_pow_left₀ hnn_b h_b 2
      rw [mul_pow] at hsq
      simpa only [Nat.cast_zero, zero_div, add_zero, Real.rpow_two] using hsq
    have h_lhs_c : ContinuousOn (fun τ ↦
        (∫ y in Metric.ball 0 R, ‖∇ (w τ) y‖ ^ 2) ^ (2 + ((0 : ℕ) : ℝ) / (p + 1)))
        (Icc s (s + 1)) := by
      simpa only [Nat.cast_zero, zero_div, add_zero] using hc_lhs
    have hmono := setIntegral_mono_on (h_lhs_c.integrableOn_Icc (μ := volume))
      (hc_rhs.integrableOn_Icc (μ := volume)) measurableSet_Icc h_pt
    rw [integral_const_mul] at hmono
    obtain ⟨_, _, _, _, hgb5, _⟩ := hgb x₀ hs
    exact hmono.trans ((mul_le_mul_of_nonneg_left hgb5 (by positivity)).trans_eq (by ring))
  | succ k ih =>
    intro R hR
    obtain ⟨c_in, hc_in, S_in, hS_in, μ_in, hμ_in, hμ_in0, hprev⟩ :=
      ih (R := 4 * R) (by positivity)
    let q : ℝ := 2 + (k : ℝ) / (p + 1)
    let q' : ℝ := 2 + ((k + 1 : ℕ) : ℝ) / (p + 1)
    have hq2 : 2 ≤ q := by dsimp only [q]; linarith only [(by positivity : 0 ≤ (k : ℝ) / (p + 1))]
    have hq'_eq : q' = q + 1 / (p + 1) := by dsimp only [q', q]; push_cast; ring
    obtain ⟨c_out, hc_out, S_out, hS_out, μ_out, hμ_out, hμ_out0, h_step⟩ :=
      gms_grad_l2_slab_step hp hγ hS₀ hR hq2 (hq'_eq ▸ le_add_of_nonneg_right (by positivity))
        hq'_eq.le hc_in hS_in hμ_in hprev
    exact ⟨c_out, hc_out, S_out, hS_out, μ_out, hμ_out, fun h ↦ hμ_out0 h (hμ_in0 h), h_step⟩

/-- Parameterized $\gamma \ge 0$ GMS unit-slab gradient bootstrap (`\eqref{equ:keyintW}`): for
any $q \ge 2$ and $R > 0$, bounds
$\int_s^{s+1} \|\nabla w(\tau)\|_{L^2(\mathbf{B}_R)}^{2q}\,d\tau$ by $K_q s^\mu$, preserving
$\gamma = 0 \implies \mu = 0$. -/
theorem exists_grad_l2_slab_pow_of_globalBounds {N : ℕ} {p a γ S₀ q R : ℝ}
    (hp : 1 < p) (hγ : 0 ≤ γ) (hS₀ : 1 ≤ S₀) (hq : 2 ≤ q) (hR : 0 < R) :
    ∃ c₀ ≥ (1 : ℝ), ∃ S ≥ S₀, ∃ μ ≥ (0 : ℝ), (γ = 0 → μ = 0) ∧
      ∀ {T K : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
        IsSemilinearHeatBlowUpSol N p a T u →
        HasGlobalSimilarityBounds N p a T γ S₀ K u →
        ∃ K_q > (0 : ℝ), ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ},
          max (c₀ - Real.log T) S ≤ s →
          let w := similarityTransform p a T x₀ u
          ∫ τ in Icc s (s + 1),
            (∫ y in Metric.ball 0 R, ‖∇ (w τ) y‖ ^ 2) ^ q ≤ K_q * s ^ μ := by
  have hp1 : 0 < p + 1 := by linarith only [hp]
  let k : ℕ := Nat.ceil ((q - 2) * (p + 1))
  let q_k : ℝ := 2 + (k : ℝ) / (p + 1)
  have hq_le : q ≤ q_k := by
    have hceil : (q - 2) * (p + 1) ≤ (k : ℝ) := Nat.le_ceil _
    have hdiv : q - 2 ≤ (k : ℝ) / (p + 1) := (le_div_iff₀ hp1).mpr hceil
    dsimp only [q_k]; linarith only [hdiv]
  have hq0 : 0 ≤ q := by linarith only [hq]
  obtain ⟨c₀, hc₀, S, hS, μ, hμ, hμ0, h_nat⟩ :=
    exists_grad_l2_slab_pow_step_nat (N := N) (p := p) (a := a) hp hγ hS₀ k hR
  refine ⟨c₀, hc₀, S, hS, μ, hμ, hμ0, fun {T K u} hu hbds ↦ ?_⟩
  obtain ⟨K_k, hK_k, h_bd⟩ := h_nat hu hbds
  refine ⟨1 + K_k, by positivity, fun x₀ {s} hs ↦ ?_⟩
  intro w
  have hs1 : 1 ≤ s := hS₀.trans (hS.trans ((le_max_right _ _).trans hs))
  have hs0 : 0 < s := by linarith only [hs1]
  have hsT : -Real.log T < s := by linarith only [hc₀, le_max_left (c₀ - Real.log T) S, hs]
  obtain ⟨_, _, hsub_bd⟩ := exists_subslab_bounds_similarityTransform hp hu hs0 hsT
    (le_add_of_nonneg_right zero_le_one)
  obtain ⟨_, _, hgw_c, _, _⟩ := hsub_bd x₀
  have hc_q := continuousOn_ball_sq_rpow'
    ((hgw_c.mono (prod_mono Subset.rfl (subset_univ _))).norm) (R := R) hq0
  have hc_qk := continuousOn_ball_sq_rpow'
    ((hgw_c.mono (prod_mono Subset.rfl (subset_univ _))).norm) (R := R) (hq0.trans hq_le)
  have hc_rhs : ContinuousOn (fun τ ↦
      (1 : ℝ) + (∫ y in Metric.ball 0 R, ‖∇ (w τ) y‖ ^ 2) ^ q_k) (Icc s (s + 1)) :=
    continuousOn_const.add hc_qk
  have hmono := setIntegral_mono_on (hc_q.integrableOn_Icc (μ := volume))
    (hc_rhs.integrableOn_Icc (μ := volume)) measurableSet_Icc fun τ _ ↦
      rpow_le_one_add_rpow' (setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _)
        hq0 hq_le
  have hadd := integral_add
    ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc s (s + 1))).integrableOn_Icc
      (μ := volume))
    (hc_qk.integrableOn_Icc (μ := volume))
  dsimp only [Pi.add_apply] at hmono hadd
  rw [hadd, setIntegral_const, Measure.real, Real.volume_Icc, add_sub_cancel_left,
    ENNReal.ofReal_one, ENNReal.toReal_one, smul_eq_mul, mul_one] at hmono
  have h1s : 1 ≤ s ^ μ := Real.one_le_rpow hs1 hμ
  have h_nat_s := h_bd x₀ hs
  dsimp only [w] at h_nat_s
  linarith only [hmono, h_nat_s, h1s]

/-- Parameterized $\gamma \ge 0$ unit-slab $L^{p-\varepsilon+1}(\mathbf{B}_R)$ bound with
threshold $(c_0, S, \mu)$ independent of $\varepsilon \in (0, p - 1)$ and $(T, K, u, x_0)$,
preserving $\gamma = 0 \implies \mu = 0$. -/
theorem exists_lp_slab_of_globalBounds {N : ℕ} {p a γ S₀ q R : ℝ}
    (hp : 1 < p) (hγ : 0 ≤ γ) (hS₀ : 1 ≤ S₀) (hq : 2 ≤ q) (hR : 0 < R) :
    ∃ c₀ ≥ (1 : ℝ), ∃ S ≥ S₀, ∃ μ ≥ (0 : ℝ), (γ = 0 → μ = 0) ∧
      ∀ {T K : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
        IsSemilinearHeatBlowUpSol N p a T u →
        HasGlobalSimilarityBounds N p a T γ S₀ K u →
        ∀ {ε : ℝ}, ε ∈ Ioo 0 (p - 1) →
          ∃ K_qε > (0 : ℝ), ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ},
            max (c₀ - Real.log T) S ≤ s →
            let w := similarityTransform p a T x₀ u
            ∫ τ in Icc s (s + 1),
              (∫ y in Metric.ball 0 R, |w τ y| ^ (p - ε + 1)) ^ q ≤ K_qε * s ^ μ := by
  have hq0 : 0 ≤ q := by linarith only [hq]
  obtain ⟨S_27, hS_27, h27⟩ := ball_lp_le_grad_add_pow_uniform_S (N := N) (a := a) hp hγ hS₀ hR
  obtain ⟨c₀, hc₀, S_gr, hS_gr, μ_gr, hμ_gr_nn, hμ_gr0, hgr⟩ :=
    exists_grad_l2_slab_pow_of_globalBounds (N := N) (p := p) (a := a) (γ := γ) (S₀ := S₀)
      (q := q) (R := 2 * R) hp hγ hS₀ hq (by positivity)
  let S : ℝ := max S_27 S_gr
  let μ : ℝ := max μ_gr (γ * q)
  refine ⟨c₀, hc₀, S, hS_27.trans (le_max_left _ _), μ,
    hμ_gr_nn.trans (le_max_left _ _), fun h ↦ by simp [μ, hμ_gr0 h, h], ?_⟩
  intro T K u hu hbds ε hε
  obtain ⟨K₁₄, hK₁₄, h14⟩ := h27 hu hbds hε
  obtain ⟨K_gr, hK_gr, h_gr⟩ := hgr hu hbds
  let K_qε : ℝ := (2 * K₁₄) ^ q * (K_gr + 2 ^ (γ * q))
  refine ⟨K_qε, by dsimp only [K_qε]; positivity, fun x₀ {s} hs ↦ ?_⟩
  intro w
  have hs_27_base : max (1 - Real.log T) S_27 ≤ s :=
    max_le (by linarith only [hc₀, le_max_left (c₀ - Real.log T) S, hs])
      ((le_max_left S_27 S_gr).trans ((le_max_right _ _).trans hs))
  have hs_gr : max (c₀ - Real.log T) S_gr ≤ s :=
    max_le ((le_max_left _ _).trans hs)
      ((le_max_right S_27 S_gr).trans ((le_max_right _ _).trans hs))
  have hs1 : 1 ≤ s := hS₀.trans (hS_27.trans ((le_max_right _ _).trans hs_27_base))
  have hs0 : 0 < s := by linarith only [hs1]
  have hsT : -Real.log T < s := by linarith only [hc₀, le_max_left (c₀ - Real.log T) S, hs]
  have hpε : 0 ≤ p - ε + 1 := by linarith only [hε.2]
  obtain ⟨_, _, hsub_bd⟩ := exists_subslab_bounds_similarityTransform hp hu hs0 hsT
    (le_add_of_nonneg_right zero_le_one)
  obtain ⟨_, hw_c, hgw_c, _, _⟩ := hsub_bd x₀
  have hc_lp := continuousOn_ball_rpow_rpow'
    ((hw_c.mono (prod_mono Subset.rfl (subset_univ _))).abs) hpε hq0 (R := R)
  have hc_gr := continuousOn_ball_sq_rpow'
    ((hgw_c.mono (prod_mono Subset.rfl (subset_univ _))).norm) hq0 (R := 2 * R)
  have hc_rhs : ContinuousOn (fun τ ↦ (2 * K₁₄) ^ q *
      ((∫ y in Metric.ball 0 (2 * R), ‖∇ (w τ) y‖ ^ 2) ^ q + 2 ^ (γ * q) * s ^ (γ * q)))
      (Icc s (s + 1)) :=
    ((continuousOn_const (c := (2 * K₁₄) ^ q)).mul
      (hc_gr.add (continuousOn_const (c := 2 ^ (γ * q) * s ^ (γ * q))))).congr
      fun _ _ ↦ by dsimp only [Pi.mul_apply, Pi.add_apply]
  have hmono := setIntegral_mono_on (hc_lp.integrableOn_Icc (μ := volume))
    (hc_rhs.integrableOn_Icc (μ := volume)) measurableSet_Icc fun τ hτ ↦ by
      have hτ0 : 0 < τ := hs0.trans_le hτ.1
      have h_14 := h14 x₀ (hs_27_base.trans hτ.1)
      have hnn_g : 0 ≤ ∫ y in Metric.ball 0 (2 * R), ‖∇ (w τ) y‖ ^ 2 :=
        setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
      have hp1 := Real.rpow_le_rpow
        (setIntegral_nonneg measurableSet_ball fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        h_14 hq0
      rw [Real.mul_rpow hK₁₄.le (add_nonneg hnn_g (Real.rpow_nonneg hτ0.le γ))] at hp1
      have hp2 := rpow_two_add_le' hnn_g (Real.rpow_nonneg hτ0.le γ) hq0
      have hτ_le : τ ≤ 2 * s := by linarith only [hs1, hτ.2]
      have hτγq : (τ ^ γ) ^ q ≤ 2 ^ (γ * q) * s ^ (γ * q) := by
        rw [← Real.rpow_mul hτ0.le]
        exact (Real.rpow_le_rpow hτ0.le hτ_le (mul_nonneg hγ hq0)).trans_eq
          (Real.mul_rpow zero_le_two hs0.le)
      have hp3 := hp1.trans (mul_le_mul_of_nonneg_left hp2 (Real.rpow_nonneg hK₁₄.le q))
      rw [← mul_assoc, ← Real.mul_rpow hK₁₄.le zero_le_two, mul_comm K₁₄ 2] at hp3
      exact hp3.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hτγq) (by positivity))
  have ha := integral_add (hc_gr.integrableOn_Icc (μ := volume))
    ((continuousOn_const (c := 2 ^ (γ * q) * s ^ (γ * q))).integrableOn_Icc (μ := volume))
  dsimp only [Pi.add_apply] at ha
  rw [integral_const_mul, ha, setIntegral_const, Measure.real, Real.volume_Icc,
    add_sub_cancel_left, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul] at hmono
  have h1 := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hs1 (le_max_left μ_gr (γ * q))) hK_gr.le
  have h2 := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hs1 (le_max_right μ_gr (γ * q)))
    (by positivity : 0 ≤ (2 : ℝ) ^ (γ * q))
  have h_gr_s := h_gr x₀ hs_gr
  dsimp only [w] at h_gr_s
  exact hmono.trans ((mul_le_mul_of_nonneg_left (by linarith only [h_gr_s, h1, h2] :
    _ ≤ (K_gr + 2 ^ (γ * q)) * s ^ μ) (by positivity)).trans_eq (by dsimp only [K_qε]; ring))

/-- Parameterized $\gamma \ge 0$ pointwise $L^{p+1-\varepsilon}(\mathbf{B}_R)$ polynomial bound
(`Cazenave–Lions` + GMS slab bootstrap, `\eqref{s1jan19}`),
preserving $\gamma = 0 \implies \mu = 0$. -/
theorem exists_lp_pointwise_of_globalBounds {N : ℕ} {p a γ S₀ R ε : ℝ}
    (hp : 1 < p) (hγ : 0 ≤ γ) (hS₀ : 1 ≤ S₀) (hR : 0 < R) (hε : ε ∈ Ioo 0 (p - 1)) :
    ∃ c₀ ≥ (1 : ℝ), ∃ S ≥ S₀, ∃ μ ≥ (0 : ℝ), (γ = 0 → μ = 0) ∧
      ∀ {T K : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
        IsSemilinearHeatBlowUpSol N p a T u →
        HasGlobalSimilarityBounds N p a T γ S₀ K u →
        ∃ K_pt > (0 : ℝ), ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ},
          max (c₀ - Real.log T) S ≤ s →
          let w := similarityTransform p a T x₀ u
          ∫ y in Metric.ball 0 R, |w s y| ^ (p + 1 - ε) ≤ K_pt * s ^ μ := by
  let β : ℝ := p + 1 - ε / 2
  let lam : ℝ := p + 1 - ε
  let q : ℝ := max 2 (2 * (p + 1) / ε)
  have hq2 : 2 ≤ q := le_max_left _ _
  have hβ2 : 2 < β := by dsimp only [β]; linarith only [hε.1, hε.2]
  have hlam2 : 2 ≤ lam := by dsimp only [lam]; linarith only [hε.2]
  have hlam_pos : 0 < lam := by linarith only [hlam2]
  have hβ_pos : 0 < β := by linarith only [hβ2]
  have hq_pos : 0 < q := by linarith only [hq2]
  have hlam_lt : lam < β - (β - 2) / (q + 1) := by
    have h1 : 0 < 2 * (p + 1) / ε := div_pos (by linarith only [hp]) hε.1
    have h2 : 2 * (p + 1) / ε < q + 1 :=
      lt_of_le_of_lt (le_max_right _ _) (lt_add_one q)
    have h3 : (β - 2) / (q + 1) < (p + 1) / (2 * (p + 1) / ε) := by
      have h3a : (β - 2) / (q + 1) < (p + 1) / (q + 1) :=
        div_lt_div_of_pos_right
          (by dsimp only [β]; linarith only [hε.1]) (by linarith only [hq2])
      have h3b : (p + 1) / (q + 1) < (p + 1) / (2 * (p + 1) / ε) :=
        (div_lt_div_iff₀ (by linarith only [hq2]) h1).mpr
          (mul_lt_mul_of_pos_left h2 (by linarith only [hp]))
      exact h3a.trans h3b
    have h4 : (p + 1) / (2 * (p + 1) / ε) = ε / 2 := by
      field_simp [(by linarith only [hp] : p + 1 ≠ 0), hε.1.ne']
    dsimp only [lam, β] at h3 ⊢; linarith only [h3, h4]
  obtain ⟨C_CL, hC_CL, hCL⟩ :=
    exists_similarity_cazenaveLions_ball (N := N) hp a hR hq2 hβ2 hlam2 hlam_lt
  obtain ⟨c₀, hc₀, S, hS, μ_slab, hμ_slab_nn, hμ_slab0, hslab⟩ :=
    exists_lp_slab_of_globalBounds (N := N) (p := p) (a := a) (γ := γ) (S₀ := S₀)
      (q := q) (R := R) hp hγ hS₀ hq2 hR
  let μ : ℝ := max (μ_slab / (β * q)) (γ / 2) * lam
  refine ⟨c₀, hc₀, S, hS, μ, by dsimp only [μ]; positivity, ?_, ?_⟩
  · intro h; dsimp only [μ]; simp [h, hμ_slab0 h]
  intro T K u hu hbds
  have hε2 : ε / 2 ∈ Ioo 0 (p - 1) := ⟨half_pos hε.1, by linarith only [hε.1, hε.2]⟩
  obtain ⟨K_slab, hK_slab, h_slab⟩ := hslab hu hbds hε2
  obtain ⟨_, hK, _⟩ := (hasGlobalSimilarityBounds_iff N p a T γ S₀ K u).mp hbds
  let A : ℝ := C_CL * (K_slab ^ (1 / (β * q)) + (Real.exp (R ^ 2 / 4) * K) ^ (1 / 2 : ℝ))
  refine ⟨A ^ lam, by dsimp only [A]; positivity, fun x₀ {s} hs ↦ ?_⟩
  intro w
  have hs_S₀ : max (1 - Real.log T) S₀ ≤ s :=
    max_le (by linarith only [hc₀, le_max_left (c₀ - Real.log T) S, hs])
      (hS.trans ((le_max_right _ _).trans hs))
  have hs1 : 1 ≤ s := hS₀.trans ((le_max_right _ _).trans hs_S₀)
  have hs0 : 0 < s := by linarith only [hs1]
  have hsT : -Real.log T < s := by linarith only [le_max_left (1 - Real.log T) S₀, hs_S₀]
  have hcl := hCL hu x₀ hs0 hsT (t := s) ⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩
  have h_sl : ∫ τ in Icc s (s + 1), (∫ y in Metric.ball 0 R, |w τ y| ^ β) ^ q ≤
      K_slab * s ^ μ_slab := by
    have h := h_slab x₀ hs
    rwa [show p - ε / 2 + 1 = β by dsimp only [β]; ring] at h
  have h_dt : ∫ τ in Icc s (s + 1),
      ∫ y in Metric.ball 0 R, (deriv (fun r ↦ w r y) τ) ^ 2 ≤
      Real.exp (R ^ 2 / 4) * K * s ^ γ :=
    similarityTransform_ball_deriv_sq_slab_le_ball hp hS₀ hu hbds hs_S₀ x₀
  have hnn1 : 0 ≤ ∫ τ in Icc s (s + 1), (∫ y in Metric.ball 0 R, |w τ y| ^ β) ^ q :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ Real.rpow_nonneg
      (setIntegral_nonneg measurableSet_ball fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
  have hnn2 : 0 ≤ ∫ τ in Icc s (s + 1),
      ∫ y in Metric.ball 0 R, (deriv (fun r ↦ w r y) τ) ^ 2 :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦
      setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
  have ht1 : (∫ τ in Icc s (s + 1), (∫ y in Metric.ball 0 R, |w τ y| ^ β) ^ q) ^
      (1 / (β * q)) ≤ K_slab ^ (1 / (β * q)) * s ^ (μ_slab / (β * q)) := by
    have hp1 := Real.rpow_le_rpow hnn1 h_sl (by positivity : 0 ≤ 1 / (β * q))
    rwa [Real.mul_rpow hK_slab.le (Real.rpow_nonneg hs0.le _), ← Real.rpow_mul hs0.le,
      mul_one_div] at hp1
  have ht2 : (∫ τ in Icc s (s + 1),
      ∫ y in Metric.ball 0 R, (deriv (fun r ↦ w r y) τ) ^ 2) ^ (1 / 2 : ℝ) ≤
      (Real.exp (R ^ 2 / 4) * K) ^ (1 / 2 : ℝ) * s ^ (γ / 2) := by
    have hp2 := Real.rpow_le_rpow hnn2 h_dt (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [Real.mul_rpow (by positivity) (Real.rpow_nonneg hs0.le _), ← Real.rpow_mul hs0.le,
      mul_one_div] at hp2
  let M_exp : ℝ := max (μ_slab / (β * q)) (γ / 2)
  have hs_1 : K_slab ^ (1 / (β * q)) * s ^ (μ_slab / (β * q)) ≤
      K_slab ^ (1 / (β * q)) * s ^ M_exp :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hs1 (le_max_left (μ_slab / (β * q)) (γ / 2)))
      (by positivity)
  have hs_2 : (Real.exp (R ^ 2 / 4) * K) ^ (1 / 2 : ℝ) * s ^ (γ / 2) ≤
      (Real.exp (R ^ 2 / 4) * K) ^ (1 / 2 : ℝ) * s ^ M_exp :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hs1 (le_max_right (μ_slab / (β * q)) (γ / 2)))
      (by positivity)
  have hcl_pow : (∫ y in Metric.ball 0 R, |w s y| ^ lam) ^ (1 / lam) ≤ A * s ^ M_exp := by
    refine hcl.trans ((mul_le_mul_of_nonneg_left (by linarith only [ht1, ht2, hs_1, hs_2] :
      _ ≤ (K_slab ^ (1 / (β * q)) + (Real.exp (R ^ 2 / 4) * K) ^ (1 / 2 : ℝ)) * s ^ M_exp)
      hC_CL.le).trans_eq (by dsimp only [A]; ring))
  have hnn_lam : 0 ≤ (∫ y in Metric.ball 0 R, |w s y| ^ lam) ^ (1 / lam) :=
    Real.rpow_nonneg
      (setIntegral_nonneg measurableSet_ball fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
  have hfin := Real.rpow_le_rpow hnn_lam hcl_pow hlam_pos.le
  rw [← Real.rpow_mul
    (setIntegral_nonneg measurableSet_ball fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    one_div_mul_cancel hlam_pos.ne', Real.rpow_one,
    Real.mul_rpow (by dsimp only [A]; positivity) (Real.rpow_nonneg hs0.le _),
    ← Real.rpow_mul hs0.le] at hfin
  dsimp only [M_exp, μ] at hfin ⊢
  exact hfin

/-- Combined parameterized $\gamma \ge 0$ unit-slab and pointwise
$L^{p+1-\varepsilon}(\mathbf{B}_R)$ bounds, preserving $\gamma = 0 \implies \mu = 0$. -/
theorem exists_lp_slab_and_pointwise_of_globalBounds {N : ℕ} {p a γ S₀ q R ε : ℝ}
    (hp : 1 < p) (hγ : 0 ≤ γ) (hS₀ : 1 ≤ S₀) (hq : 2 ≤ q) (hR : 0 < R)
    (hε : ε ∈ Ioo 0 (p - 1)) :
    ∃ c₀ ≥ (1 : ℝ), ∃ S ≥ S₀, ∃ μ ≥ (0 : ℝ), (γ = 0 → μ = 0) ∧
      ∀ {T K : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
        IsSemilinearHeatBlowUpSol N p a T u →
        HasGlobalSimilarityBounds N p a T γ S₀ K u →
        ∃ K_s > (0 : ℝ), ∃ K_pt > (0 : ℝ), ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ},
          max (c₀ - Real.log T) S ≤ s →
          let w := similarityTransform p a T x₀ u
          ∫ τ in Icc s (s + 1),
            (∫ y in Metric.ball 0 R, |w τ y| ^ (p - ε + 1)) ^ q ≤ K_s * s ^ μ ∧
          ∫ y in Metric.ball 0 R, |w s y| ^ (p + 1 - ε) ≤ K_pt * s ^ μ := by
  obtain ⟨c₁, hc₁, S₁, hS₁, μ₁, hμ₁, hμ₁0, h_sl⟩ :=
    exists_lp_slab_of_globalBounds (N := N) (p := p) (a := a) (γ := γ) (S₀ := S₀)
      (q := q) (R := R) hp hγ hS₀ hq hR
  obtain ⟨c₂, hc₂, S₂, hS₂, μ₂, hμ₂, hμ₂0, h_pt⟩ :=
    exists_lp_pointwise_of_globalBounds (N := N) (p := p) (a := a) (γ := γ) (S₀ := S₀)
      (R := R) (ε := ε) hp hγ hS₀ hR hε
  refine ⟨max c₁ c₂, hc₁.trans (le_max_left _ _), max S₁ S₂, hS₁.trans (le_max_left _ _),
    max μ₁ μ₂, hμ₁.trans (le_max_left _ _),
    fun h ↦ by simp [hμ₁0 h, hμ₂0 h], fun {T K u} hu hbds ↦ ?_⟩
  obtain ⟨K_s, hK_s, hsl⟩ := h_sl hu hbds hε
  obtain ⟨K_pt, hK_pt, hpt⟩ := h_pt hu hbds
  refine ⟨K_s, hK_s, K_pt, hK_pt, fun x₀ {s} hs ↦ ?_⟩
  have hs1 : max (c₁ - Real.log T) S₁ ≤ s :=
    max_le (by linarith only [le_max_left c₁ c₂,
      le_max_left (max c₁ c₂ - Real.log T) (max S₁ S₂), hs])
      ((le_max_left S₁ S₂).trans ((le_max_right _ _).trans hs))
  have hs2 : max (c₂ - Real.log T) S₂ ≤ s :=
    max_le (by linarith only [le_max_right c₁ c₂,
      le_max_left (max c₁ c₂ - Real.log T) (max S₁ S₂), hs])
      ((le_max_right S₁ S₂).trans ((le_max_right _ _).trans hs))
  have hs_ge1 : 1 ≤ s := hS₀.trans (hS₁.trans ((le_max_right _ _).trans hs1))
  exact ⟨(hsl x₀ hs1).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hs_ge1 (le_max_left _ _)) hK_s.le),
    (hpt x₀ hs2).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hs_ge1 (le_max_right _ _)) hK_pt.le)⟩

/-! ### Part 3: Proposition 2.5, Lemma 2.9, Proposition 2.1, and Remark 2.1 -/

/-- Proposition 2.5 (`\label{19dec3bis1}`, `(A_{q, R, \varepsilon})`): for every $q \ge 2$ and
$R > 0$, there exist $c_0 \ge 1$, $S_3 \ge 1$, $\mu_1 > 0$, and $\varepsilon_1 \in (0, p - 1)$
such that $\int_s^{s+1} \|w(\tau)\|_{L^{p-\varepsilon+1}(\mathbf{B}_R)}^{(p-\varepsilon+1)q}
\,d\tau \le K_3 s^{\mu_1}$ for all $s \ge \max(c_0 - \log T, S_3)$ and
$\varepsilon \in (0, \varepsilon_1]$. -/
theorem exists_similarity_lp_slab_bounds {N : ℕ} {p a q R : ℝ}
    (hp : 1 < p) (hq : 2 ≤ q) (hR : 0 < R) :
    ∃ c₀ ≥ (1 : ℝ), ∃ S₃ ≥ (1 : ℝ), ∃ μ₁ > (0 : ℝ), ∃ ε₁ ∈ Ioo (0 : ℝ) (p - 1),
      ∀ {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
        IsSemilinearHeatBlowUpSol N p a T u →
        ∀ {ε : ℝ}, ε ∈ Ioc 0 ε₁ →
          ∃ K₃ > (0 : ℝ), ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ},
            max (c₀ - Real.log T) S₃ ≤ s →
            let w := similarityTransform p a T x₀ u
            ∫ τ in Icc s (s + 1),
              (∫ y in Metric.ball 0 R, |w τ y| ^ (p - ε + 1)) ^ q ≤ K₃ * s ^ μ₁ := by
  have hpm : 0 < p - 1 := sub_pos.mpr hp
  obtain ⟨m₀, hm₀, _, _, S₀, hS₀, hglob⟩ :=
    exists_global_similarity_energy_bounds (N := N) hp (a := a)
  let γ : ℝ := m₀ * (p + 3) / 2 + 1
  have hγ : 0 ≤ γ := by dsimp only [γ]; nlinarith only [hm₀, hp]
  obtain ⟨c₀, hc₀, S₃, hS₃, μ, _, _, hslab⟩ :=
    exists_lp_slab_of_globalBounds (N := N) (p := p) (a := a) (γ := γ) (S₀ := S₀)
      (q := q) (R := R) hp hγ hS₀ hq hR
  refine ⟨c₀, hc₀, S₃, hS₀.trans hS₃, max 1 μ, lt_of_lt_of_le one_pos (le_max_left _ _),
    (p - 1) / 2, ⟨half_pos hpm, by linarith only [hpm]⟩, fun {T u} hu {ε} hε ↦ ?_⟩
  obtain ⟨_, _, _, _, hgb, _⟩ := hglob hu
  have hε_mem : ε ∈ Ioo 0 (p - 1) := ⟨hε.1, by linarith only [hpm, hε.2]⟩
  obtain ⟨K₃, hK₃, hbd⟩ := hslab hu hgb hε_mem
  refine ⟨K₃, hK₃, fun x₀ {s} hs ↦ ?_⟩
  have hs1 : 1 ≤ s := (hS₀.trans hS₃).trans ((le_max_right _ _).trans hs)
  exact (hbd x₀ hs).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hs1 (le_max_right _ _)) hK₃.le)

/-- Lemma 2.9 (`\label{lem24}`, `\eqref{s40}`): for every dimension $N \ge 0$, subcritical
$p$, and $R > 0$, there exists $\varepsilon_3 \in (0, (p - 1)/2]$ such that for all
$\varepsilon \in (0, \varepsilon_3]$, $\int \psi_R^2 |w(s)|^{p+1+\varepsilon}$ is controlled
sublinearly by $(\int \psi_R^2 \|\nabla w(s)\|^2)^\beta$ ($\beta \in (0, 1)$) times a
polynomial in $s$. -/
theorem exists_cutoff_nonlinear_sublinear_grad_bound {N : ℕ} {p a R : ℝ}
    (hp : IsSubcritical N p) (hR : 0 < R) :
    ∃ ε₃ ∈ Ioc (0 : ℝ) ((p - 1) / 2), ∀ {ε : ℝ}, ε ∈ Ioc 0 ε₃ →
      ∃ β ∈ Ioo (0 : ℝ) 1, ∃ c₀ ≥ (1 : ℝ), ∃ S ≥ (1 : ℝ), ∃ μ > (0 : ℝ),
        ∀ {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
          IsSemilinearHeatBlowUpSol N p a T u →
          ∃ K₃₁ > (0 : ℝ), ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ},
            max (c₀ - Real.log T) S ≤ s →
            let w := similarityTransform p a T x₀ u
            ∫ y, (radialCutoff R y) ^ 2 * |w s y| ^ (p + 1 + ε) ≤
              K₃₁ * s ^ μ * (∫ y, (radialCutoff R y) ^ 2 * ‖∇ (w s) y‖ ^ 2) ^ β +
              K₃₁ * s ^ μ := by
  have hp1 : 1 < p := (isSubcritical_iff N p).mp hp |>.1
  have hpm : 0 < p - 1 := sub_pos.mpr hp1
  obtain ⟨m₀, hm₀, _, _, S₀, hS₀, hglob⟩ :=
    exists_global_similarity_energy_bounds (N := N) hp1 (a := a)
  let γ : ℝ := m₀ * (p + 3) / 2 + 1
  have hγ : 0 ≤ γ := by dsimp only [γ]; nlinarith only [hm₀, hp1]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨(p - 1) / 2, ⟨half_pos hpm, le_rfl⟩, fun {ε} hε ↦ ?_⟩
    have hε_mem : ε ∈ Ioo 0 (p - 1) := ⟨hε.1, by linarith only [hpm, hε.2]⟩
    obtain ⟨c₀, hc₀, S, hS, μ_pt, hμ_pt, _, hpt⟩ :=
      exists_lp_pointwise_of_globalBounds (N := 0) (p := p) (a := a) (γ := γ) (S₀ := S₀)
        (R := R) (ε := ε) hp1 hγ hS₀ hR hε_mem
    let q_exp : ℝ := (p + 1 + ε) / (p + 1 - ε)
    have hq_exp_pos : 0 < q_exp := by
      dsimp only [q_exp]; exact div_pos (by linarith only [hp1, hε.1])
        (by linarith only [hp1, hε_mem.2])
    let μ : ℝ := μ_pt * q_exp + 1
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, c₀, hc₀, S, hS₀.trans hS, μ,
      by dsimp only [μ]; positivity, fun {T u} hu ↦ ?_⟩
    obtain ⟨_, _, _, _, hgb, _⟩ := hglob hu
    obtain ⟨K_pt, hK_pt, hpt_bd⟩ := hpt hu hgb
    let B0 : Set (EuclideanSpace ℝ (Fin 0)) := Metric.ball 0 R
    have hB0_univ : B0 = Set.univ := by ext y; simp [B0, Subsingleton.elim y 0, hR]
    have hV_pos : 0 < volume.real B0 :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hR).ne' measure_ball_lt_top.ne
    let V : ℝ := volume.real B0
    let K₃₁ : ℝ := V * (K_pt / V) ^ q_exp
    refine ⟨K₃₁, by dsimp only [K₃₁]; positivity, fun x₀ {s} hs ↦ ?_⟩
    intro w
    have hs1 : 1 ≤ s := (hS₀.trans hS).trans ((le_max_right _ _).trans hs)
    have hs0 : 0 < s := by linarith only [hs1]
    have h_b := hpt_bd x₀ hs
    dsimp only [w] at h_b ⊢
    have hw_const : ∀ y : EuclideanSpace ℝ (Fin 0), w s y = w s 0 :=
      fun y ↦ congrArg (w s) (Subsingleton.elim y 0)
    have hψ_const : ∀ y : EuclideanSpace ℝ (Fin 0), radialCutoff R y = 1 := fun y ↦ by
      rw [Subsingleton.elim y 0]
      exact radialCutoff_eq_one_of_mem_ball (Metric.mem_ball_self hR)
    have h_int_lo : ∫ y in B0, |w s y| ^ (p + 1 - ε) = V * |w s 0| ^ (p + 1 - ε) := by
      simp_rw [hw_const]; rw [setIntegral_const, smul_eq_mul]
    rw [h_int_lo] at h_b
    have hw0_lo : |w s 0| ^ (p + 1 - ε) ≤ (K_pt / V) * s ^ μ_pt := by
      have hdiv : |w s 0| ^ (p + 1 - ε) ≤ K_pt * s ^ μ_pt / V := by
        have h := div_le_div_of_nonneg_right h_b hV_pos.le
        rwa [mul_div_cancel_left₀ _ hV_pos.ne'] at h
      exact hdiv.trans_eq (by ring)
    have hw0_hi : |w s 0| ^ (p + 1 + ε) ≤ (K_pt / V) ^ q_exp * s ^ (μ_pt * q_exp) := by
      have hp_lo_nn : 0 ≤ |w s 0| ^ (p + 1 - ε) := Real.rpow_nonneg (abs_nonneg _) _
      have hp_q := Real.rpow_le_rpow hp_lo_nn hw0_lo hq_exp_pos.le
      rw [← Real.rpow_mul (abs_nonneg _),
        show (p + 1 - ε) * q_exp = p + 1 + ε by
          dsimp only [q_exp]; field_simp [(by linarith only [hp1, hε_mem.2] : p + 1 - ε ≠ 0)],
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hs0.le _), ← Real.rpow_mul hs0.le] at hp_q
      exact hp_q
    have h_lhs_eq :
        ∫ y : EuclideanSpace ℝ (Fin 0), (radialCutoff R y) ^ 2 * |w s y| ^ (p + 1 + ε) =
        V * |w s 0| ^ (p + 1 + ε) := by
      simp_rw [hψ_const, hw_const, one_pow, one_mul]
      rw [← setIntegral_univ, ← hB0_univ, setIntegral_const, smul_eq_mul]
    have h_grad_nn : 0 ≤ K₃₁ * s ^ μ *
        (∫ y : EuclideanSpace ℝ (Fin 0),
          (radialCutoff R y) ^ 2 * ‖∇ (w s) y‖ ^ 2) ^ (1 / 2 : ℝ) :=
      mul_nonneg (mul_nonneg (by dsimp only [K₃₁]; positivity) (Real.rpow_nonneg hs0.le _))
        (Real.rpow_nonneg (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) _)
    have hs_le : s ^ (μ_pt * q_exp) ≤ s ^ μ :=
      Real.rpow_le_rpow_of_exponent_le hs1 (by dsimp only [μ]; linarith only)
    have h_fin : V * |w s 0| ^ (p + 1 + ε) ≤ K₃₁ * s ^ μ := by
      have hm := mul_le_mul_of_nonneg_left hw0_hi hV_pos.le
      exact hm.trans
        ((mul_le_mul_of_nonneg_left hs_le (by dsimp only [K₃₁]; positivity)).trans_eq'
          (by dsimp only [K₃₁]; ring))
    linarith only [h_lhs_eq, h_fin, h_grad_nn]
  · obtain ⟨ε₃, hε₃, hGN⟩ := exists_cutoff_gagliardoNirenberg_interp hN hp
    refine ⟨ε₃, hε₃, fun {ε} hε ↦ ?_⟩
    have hε_mem : ε ∈ Ioo 0 (p - 1) := ⟨hε.1, by linarith only [hpm, hε.2, hε₃.2]⟩
    obtain ⟨β, hβ, η, hη, C_GN, hC_GN, h_gn⟩ := hGN hε (R := R) hR
    obtain ⟨c₀, hc₀, S, hS, μ_pt, hμ_pt, _, hpt⟩ :=
      exists_lp_pointwise_of_globalBounds (N := N) (p := p) (a := a) (γ := γ) (S₀ := S₀)
        (R := 2 * R) (ε := ε) hp1 hγ hS₀ (by positivity) hε_mem
    let μ : ℝ := η * μ_pt + β * γ + 1
    have hμ_pos : 0 < μ := by dsimp only [μ]; nlinarith only [hη.1, hμ_pt, hβ.1, hγ]
    refine ⟨β, hβ, c₀, hc₀, S, hS₀.trans hS, μ, hμ_pos, fun {T u} hu ↦ ?_⟩
    obtain ⟨_, _, K, hK, hgb, _⟩ := hglob hu
    obtain ⟨K_pt, hK_pt, hpt_bd⟩ := hpt hu hgb
    obtain ⟨_, _, hgb_fn⟩ := (hasGlobalSimilarityBounds_iff N p a T γ S₀ K u).mp hgb
    let C₁ : ℝ := C_GN * K_pt ^ η
    let C₂ : ℝ := C_GN * K_pt ^ η * (Real.exp (R ^ 2) * K) ^ β
    let K₃₁ : ℝ := max C₁ C₂
    refine ⟨K₃₁, lt_of_lt_of_le (by dsimp only [C₁]; positivity) (le_max_left _ _),
      fun x₀ {s} hs ↦ ?_⟩
    intro w
    have hs_S₀ : max (1 - Real.log T) S₀ ≤ s :=
      max_le (by linarith only [hc₀, le_max_left (c₀ - Real.log T) S, hs])
        (hS.trans ((le_max_right _ _).trans hs))
    have hs1 : 1 ≤ s := hS₀.trans ((le_max_right _ _).trans hs_S₀)
    have hs0 : 0 < s := by linarith only [hs1]
    have hsT : -Real.log T < s := by linarith only [le_max_left (1 - Real.log T) S₀, hs_S₀]
    have hw3 := contDiff_three_similarityTransform hp1 x₀ hu hsT
    have hgn_s := h_gn (w s) (hw3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3))
    have hpt_s := hpt_bd x₀ hs
    dsimp only [w] at hgn_s hpt_s ⊢
    have h_pt_nn : 0 ≤ ∫ y in Metric.ball 0 (2 * R), |w s y| ^ (p + 1 - ε) :=
      setIntegral_nonneg measurableSet_ball fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have h_lp_η : (∫ y in Metric.ball 0 (2 * R), |w s y| ^ (p + 1 - ε)) ^ η ≤
        K_pt ^ η * s ^ (η * μ_pt) := by
      have hp1 := Real.rpow_le_rpow h_pt_nn hpt_s hη.1.le
      rwa [Real.mul_rpow hK_pt.le (Real.rpow_nonneg hs0.le _), ← Real.rpow_mul hs0.le,
        mul_comm μ_pt η] at hp1
    have hw2_ball : ∫ y in Metric.ball 0 (2 * R), (w s y) ^ 2 ≤
        Real.exp (R ^ 2) * K * s ^ γ := by
      have hi_w2 := integrable_w_sq_gaussianWeight hp1 x₀ hu hs0 hsT
      have h1 : ∫ y in Metric.ball 0 (2 * R), (w s y) ^ 2 ≤
          ∫ y in Metric.ball 0 (2 * R), Real.exp (R ^ 2) * ((w s y) ^ 2 * gaussianWeight y) := by
        refine setIntegral_mono_on (integrableOn_ball_of_continuous' (hw3.continuous.pow 2))
          (hi_w2.const_mul _).integrableOn measurableSet_ball fun y hy ↦ ?_
        rw [mem_ball_zero_iff] at hy
        have hgw : 1 ≤ Real.exp (R ^ 2) * gaussianWeight y := by
          rw [gaussianWeight_def, ← Real.exp_add, Real.one_le_exp_iff]
          have hyn : ‖y‖ ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hy.le 2
          linarith only [hyn]
        linarith only [mul_le_mul_of_nonneg_left hgw (sq_nonneg (w s y))]
      rw [integral_const_mul] at h1
      have h2 := setIntegral_le_integral (s := Metric.ball 0 (2 * R)) hi_w2
        (ae_of_all _ fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le)
      obtain ⟨_, hgb2, _, _, _, _⟩ := hgb_fn x₀ hs_S₀
      have hm := mul_le_mul_of_nonneg_left (h2.trans hgb2) (Real.exp_pos (R ^ 2)).le
      linarith only [h1, hm]
    have hnn_w2 : 0 ≤ ∫ y in Metric.ball 0 (2 * R), (w s y) ^ 2 :=
      setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
    have h_w2_β : (∫ y in Metric.ball 0 (2 * R), (w s y) ^ 2) ^ β ≤
        (Real.exp (R ^ 2) * K) ^ β * s ^ (β * γ) := by
      have hp1 := Real.rpow_le_rpow hnn_w2 hw2_ball hβ.1.le
      rwa [Real.mul_rpow (by positivity) (Real.rpow_nonneg hs0.le _), ← Real.rpow_mul hs0.le,
        mul_comm γ β] at hp1
    have h_grad_nn : 0 ≤ (∫ y, (radialCutoff R y) ^ 2 * ‖∇ (w s) y‖ ^ 2) ^ β :=
      Real.rpow_nonneg (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) _
    have h_mul1 := mul_le_mul_of_nonneg_left h_lp_η hC_GN.le
    have h_comb := mul_le_mul h_mul1 (add_le_add le_rfl h_w2_β)
      (add_nonneg h_grad_nn (Real.rpow_nonneg hnn_w2 _)) (by positivity)
    have hβγ : 0 ≤ β * γ := mul_nonneg hβ.1.le hγ
    have h_s1 : s ^ (η * μ_pt) ≤ s ^ μ :=
      Real.rpow_le_rpow_of_exponent_le hs1 (by dsimp only [μ]; linarith only [hβγ])
    have h_s2 : s ^ (η * μ_pt) * s ^ (β * γ) ≤ s ^ μ := by
      rw [← Real.rpow_add hs0]
      exact Real.rpow_le_rpow_of_exponent_le hs1 (by dsimp only [μ]; linarith only)
    have ht1 : C_GN * (K_pt ^ η * s ^ (η * μ_pt)) *
          (∫ y, (radialCutoff R y) ^ 2 * ‖∇ (w s) y‖ ^ 2) ^ β ≤
        K₃₁ * s ^ μ * (∫ y, (radialCutoff R y) ^ 2 * ‖∇ (w s) y‖ ^ 2) ^ β := by
      have hC1 : C₁ ≤ K₃₁ := le_max_left _ _
      have hm := mul_le_mul hC1 h_s1 (Real.rpow_nonneg hs0.le _)
        (by dsimp only [K₃₁, C₁]; positivity)
      exact (mul_le_mul_of_nonneg_right hm h_grad_nn).trans_eq' (by dsimp only [C₁]; ring)
    have ht2 : C_GN * (K_pt ^ η * s ^ (η * μ_pt)) *
          ((Real.exp (R ^ 2) * K) ^ β * s ^ (β * γ)) ≤ K₃₁ * s ^ μ := by
      have hC2 : C₂ ≤ K₃₁ := le_max_right _ _
      have hm := mul_le_mul hC2 h_s2 (by positivity) (by dsimp only [K₃₁, C₁]; positivity)
      exact hm.trans_eq' (by dsimp only [C₂]; ring)
    have h_rhs_eq : C_GN * (K_pt ^ η * s ^ (η * μ_pt)) *
          ((∫ y, (radialCutoff R y) ^ 2 * ‖∇ (w s) y‖ ^ 2) ^ β +
            (Real.exp (R ^ 2) * K) ^ β * s ^ (β * γ)) =
        C_GN * (K_pt ^ η * s ^ (η * μ_pt)) *
          (∫ y, (radialCutoff R y) ^ 2 * ‖∇ (w s) y‖ ^ 2) ^ β +
        C_GN * (K_pt ^ η * s ^ (η * μ_pt)) * ((Real.exp (R ^ 2) * K) ^ β * s ^ (β * γ)) := by
      ring
    linarith only [hgn_s, h_comb, h_rhs_eq, ht1, ht2]

private lemma absorb_sublinear_rpow {G Y β : ℝ} (_hG : 0 ≤ G) (hY : 1 ≤ Y)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hle : G ≤ Y * G ^ β + Y) :
    G ≤ (2 * Y) ^ (1 / (1 - β)) := by
  by_contra hgt
  push Not at hgt
  have h1m : 0 < 1 - β := sub_pos.mpr hβ1
  have h2Y : 2 ≤ 2 * Y := by linarith only [hY]
  have hbase_gt1 : 1 < (2 * Y) ^ (1 / (1 - β)) := by
    have h_one : (1 : ℝ) < 2 * Y := by linarith only [h2Y]
    exact Real.one_lt_rpow h_one (one_div_pos.mpr h1m)
  have hG_gt1 : 1 < G := hbase_gt1.trans hgt
  have hG_pos : 0 < G := zero_lt_one.trans hG_gt1
  have hr1 : 2 * Y < G ^ (1 - β) := by
    have hp := Real.rpow_lt_rpow (by positivity) hgt h1m
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel h1m.ne', Real.rpow_one] at hp
  have h_term1 : Y * G ^ β < G / 2 := by
    have hGβ_pos : 0 < G ^ β := Real.rpow_pos_of_pos hG_pos β
    have hm := mul_lt_mul_of_pos_right hr1 hGβ_pos
    rw [← Real.rpow_add hG_pos, sub_add_cancel, Real.rpow_one] at hm
    linarith only [hm]
  have h_term2 : Y < G / 2 := by
    have hg1 : G ^ (1 - β) ≤ G := by
      conv_rhs => rw [← Real.rpow_one G]
      exact Real.rpow_le_rpow_of_exponent_le hG_gt1.le (by linarith only [hβ0])
    linarith only [hr1, hg1]
  linarith only [hle, h_term1, h_term2]

/-- Proposition 2.1 (`\label{prop21}`, `\eqref{feb19}`): for every dimension $N \ge 0$,
subcritical $p$, and $R > 0$, there exist $c_0 \ge 1$, $S \ge 1$, and $\mu > 0$ such that
$\|w(s)\|_{H^1(\mathbf{B}_R)} \le K_1 s^\mu$ for all $s \ge \max(c_0 - \log T, S)$. -/
theorem exists_ball_h1_poly_bound {N : ℕ} {p a R : ℝ}
    (hp : IsSubcritical N p) (hR : 0 < R) :
    ∃ c₀ ≥ (1 : ℝ), ∃ S ≥ (1 : ℝ), ∃ μ > (0 : ℝ),
      ∀ {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
        IsSemilinearHeatBlowUpSol N p a T u →
        ∃ K₁ > (0 : ℝ), ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ},
          max (c₀ - Real.log T) S ≤ s →
          let w := similarityTransform p a T x₀ u
          Real.sqrt (∫ y in Metric.ball 0 R, (‖∇ (w s) y‖ ^ 2 + (w s y) ^ 2)) ≤ K₁ * s ^ μ := by
  have hp1 : 1 < p := (isSubcritical_iff N p).mp hp |>.1
  have hpm : 0 < p - 1 := sub_pos.mpr hp1
  obtain ⟨m₀, hm₀, _, _, S₀, hS₀, hglob⟩ :=
    exists_global_similarity_energy_bounds (N := N) hp1 (a := a)
  let γ : ℝ := m₀ * (p + 3) / 2 + 1
  have hγ : 0 ≤ γ := by dsimp only [γ]; nlinarith only [hm₀, hp1]
  obtain ⟨ε₃, hε₃, hgn⟩ :=
    exists_cutoff_nonlinear_sublinear_grad_bound (N := N) (p := p) (a := a) (R := R) hp hR
  obtain ⟨β, hβ, c_gn, hc_gn, S_gn, hS_gn, μ_gn, hμ_gn, hgn_bd⟩ :=
    hgn (ε := ε₃) ⟨hε₃.1, le_rfl⟩
  have hε₃_mem : ε₃ ∈ Ioo 0 (p - 1) := ⟨hε₃.1, by linarith only [hpm, hε₃.2]⟩
  obtain ⟨S_loc, hS_loc, hloc⟩ :=
    exists_abs_localEnergy_le_of_globalBounds (N := N) hp1 hγ hS₀ hR
  obtain ⟨C_pot, hC_pot, hpot_all⟩ := exists_scaled_potential_upper hp1 a
  obtain ⟨C_ε, hC_ε, hpot_up⟩ := hpot_all ε₃ hε₃_mem
  let max_μ : ℝ := max γ μ_gn
  have hmax_μ_pos : 0 < max_μ := lt_of_lt_of_le hμ_gn (le_max_right _ _)
  let μ : ℝ := max_μ / (2 * (1 - β))
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ.2
  refine ⟨c_gn, hc_gn, max S_gn S_loc, hS_gn.trans (le_max_left _ _), μ,
    by dsimp only [μ]; positivity, fun {T u} hu ↦ ?_⟩
  obtain ⟨_, _, K, hK, hgb, _⟩ := hglob hu
  obtain ⟨Q, hQ, hE_bd⟩ := hloc hu hgb
  obtain ⟨K₃₁, hK₃₁, h_gn_s⟩ := hgn_bd hu
  obtain ⟨_, _, hgb_fn⟩ := (hasGlobalSimilarityBounds_iff N p a T γ S₀ K u).mp hgb
  let ψ := radialCutoff (N := N) R
  have hψ_cd1 : ContDiff ℝ 1 ψ := (contDiff_radialCutoff hR).of_le (by simp)
  have hψ_le1 : ∀ y, |ψ y| ≤ 1 := fun y ↦ by
    rw [abs_of_nonneg (radialCutoff_nonneg R y)]; exact radialCutoff_le_one R y
  let Mρ : ℝ := ∫ y : EuclideanSpace ℝ (Fin N), gaussianWeight y
  have hMρ_nn : 0 ≤ Mρ := integral_gaussianWeight_pos.le
  let E_R : ℝ := 2 * Real.exp (R ^ 2)
  let A_coef : ℝ := E_R * C_pot * K₃₁
  let B_coef : ℝ := E_R * (Q + C_ε * Mρ + C_pot * K₃₁)
  let M_coef : ℝ := max 1 (max A_coef B_coef)
  let C_g : ℝ := (2 * M_coef) ^ (1 / (1 - β))
  let K₁ : ℝ := Real.sqrt (C_g + Real.exp (R ^ 2 / 4) * K)
  have hK₁_pos : 0 < K₁ := by
    dsimp only [K₁, C_g]
    exact Real.sqrt_pos.mpr (add_pos (Real.rpow_pos_of_pos (by positivity) _) (by positivity))
  refine ⟨K₁, hK₁_pos, fun x₀ {s} hs ↦ ?_⟩
  intro w
  have hs_gn : max (c_gn - Real.log T) S_gn ≤ s :=
    max_le ((le_max_left _ _).trans hs)
      ((le_max_left S_gn S_loc).trans ((le_max_right _ _).trans hs))
  have hs_loc : max (1 - Real.log T) S_loc ≤ s :=
    max_le (by linarith only [hc_gn, le_max_left (c_gn - Real.log T) (max S_gn S_loc), hs])
      ((le_max_right S_gn S_loc).trans ((le_max_right _ _).trans hs))
  have hs_S₀ : max (1 - Real.log T) S₀ ≤ s :=
    max_le ((le_max_left _ _).trans hs_loc) (hS_loc.trans ((le_max_right _ _).trans hs_loc))
  have hs1 : 1 ≤ s := hS₀.trans ((le_max_right _ _).trans hs_S₀)
  have hs0 : 0 < s := by linarith only [hs1]
  have hsT : -Real.log T < s := by linarith only [le_max_left (1 - Real.log T) S₀, hs_S₀]
  have hw3 := contDiff_three_similarityTransform hp1 x₀ hu hsT
  have hw2 : ContDiff ℝ 2 (w s) := hw3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hgc : Continuous (fun y ↦ ‖∇ (w s) y‖ ^ 2) :=
    ((toDual ℝ _).symm.continuous.comp (hw2.continuous_fderiv (by norm_num))).norm.pow 2
  let G : ℝ := ∫ y, (ψ y) ^ 2 * ‖∇ (w s) y‖ ^ 2
  have hG_nn : 0 ≤ G := integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hG_int : Integrable (fun y ↦ (ψ y) ^ 2 * ‖∇ (w s) y‖ ^ 2) volume :=
    ((hψ_cd1.continuous.pow 2).mul hgc).integrable_of_hasCompactSupport
      (hasCompactSupport_of_zero_outside_ball' R fun y hy ↦ by
        simp [ψ, radialCutoff_eq_zero_of_notMem_ball hR hy])
  have hi_gw := integrable_mul_sq_gw' (integrable_grad_w_sq_gaussianWeight hp1 x₀ hu hs0 hsT)
    hψ_cd1.continuous hψ_le1
  have h_gw_lo : Real.exp (-R ^ 2) * G ≤
      ∫ y, ‖∇ (w s) y‖ ^ 2 * (ψ y) ^ 2 * gaussianWeight y := by
    rw [← integral_const_mul]
    refine integral_mono (hG_int.const_mul _) hi_gw fun y ↦ ?_
    by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (2 * R)
    · have hyn : ‖y‖ ^ 2 ≤ (2 * R) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg y) (mem_ball_zero_iff.mp hy).le 2
      have hgw : Real.exp (-R ^ 2) ≤ gaussianWeight y := by
        rw [gaussianWeight_def, Real.exp_le_exp]; linarith only [hyn]
      have hm := mul_le_mul_of_nonneg_left hgw
        (mul_nonneg (sq_nonneg (ψ y)) (sq_nonneg ‖∇ (w s) y‖))
      linarith only [hm]
    · rw [show ψ y = 0 from radialCutoff_eq_zero_of_notMem_ball hR hy, zero_pow two_ne_zero,
        zero_mul, mul_zero, mul_zero, zero_mul]
  have h_E_up : localEnergy p a s ψ (w s) ≤ Q * s ^ γ := (abs_le.mp (hE_bd x₀ hs_loc)).2
  have h_sp := localEnergy_split hp1 x₀ hu hψ_cd1.continuous hψ_le1 hs0 hsT
  have h_w2_nn : 0 ≤ 1 / (2 * (p - 1)) * ∫ y, (w s y) ^ 2 * (ψ y) ^ 2 * gaussianWeight y :=
    mul_nonneg (by positivity) (integral_nonneg fun y ↦
      mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (gaussianWeight_pos y).le)
  have h_pot_int : Integrable (fun y ↦ potential p a (scalingPhi p a s * w s y) *
      (ψ y) ^ 2 * gaussianWeight y) volume :=
    integrable_mul_sq_gw' (integrable_potential_gaussianWeight hp1 x₀ hu hs0 hsT)
      hψ_cd1.continuous hψ_le1
  have h_psi_int : Integrable (fun y ↦ (ψ y) ^ 2 * gaussianWeight y) volume :=
    (integrable_mul_sq_gw' (f := fun _ ↦ 1) (integrable_gaussianWeight.congr
      (ae_of_all _ fun _ ↦ (one_mul _).symm)) hψ_cd1.continuous hψ_le1).congr
      (ae_of_all _ fun _ ↦ by dsimp only; ring)
  have hp_e_nn : 0 ≤ p + 1 + ε₃ := by linarith only [hp1, hε₃.1]
  have h_lp_int : Integrable (fun y ↦ (ψ y) ^ 2 * |w s y| ^ (p + 1 + ε₃)) volume :=
    ((hψ_cd1.continuous.pow 2).mul
      (hw3.continuous.abs.rpow_const fun _ ↦ Or.inr hp_e_nn)).integrable_of_hasCompactSupport
      (hasCompactSupport_of_zero_outside_ball' R fun y hy ↦ by
        simp [ψ, radialCutoff_eq_zero_of_notMem_ball hR hy])
  let W : ℝ := Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1))
  have h_pot_le : W * ∫ y, potential p a (scalingPhi p a s * w s y) * (ψ y) ^ 2 *
        gaussianWeight y ≤
      C_ε * Mρ + C_pot * ∫ y, (ψ y) ^ 2 * |w s y| ^ (p + 1 + ε₃) := by
    rw [← integral_const_mul]
    have hrhs_int : Integrable (fun y ↦ C_ε * ((ψ y) ^ 2 * gaussianWeight y) +
        C_pot * ((ψ y) ^ 2 * |w s y| ^ (p + 1 + ε₃))) volume :=
      (h_psi_int.const_mul C_ε).add (h_lp_int.const_mul C_pot)
    have hmono := integral_mono (h_pot_int.const_mul W) hrhs_int fun y ↦ by
      have h1 := mul_le_mul_of_nonneg_right (hpot_up s hs1 (w s y))
        (mul_nonneg (sq_nonneg (ψ y)) (gaussianWeight_pos y).le)
      have hgw_le1 : |w s y| ^ (p + ε₃ + 1) * ((ψ y) ^ 2 * gaussianWeight y) ≤
          (ψ y) ^ 2 * |w s y| ^ (p + 1 + ε₃) := by
        rw [show p + ε₃ + 1 = p + 1 + ε₃ by ring]
        calc |w s y| ^ (p + 1 + ε₃) * ((ψ y) ^ 2 * gaussianWeight y)
            = (ψ y) ^ 2 * |w s y| ^ (p + 1 + ε₃) * gaussianWeight y := by ring
          _ ≤ (ψ y) ^ 2 * |w s y| ^ (p + 1 + ε₃) :=
              mul_le_of_le_one_right
                (mul_nonneg (sq_nonneg (ψ y)) (Real.rpow_nonneg (abs_nonneg _) _))
                (gaussianWeight_le_one y)
      have h2 := mul_le_mul_of_nonneg_left hgw_le1 hC_pot.le
      dsimp only [Pi.add_apply, W] at h1 h2 ⊢; linarith only [h1, h2]
    have hadd := integral_add (h_psi_int.const_mul C_ε) (h_lp_int.const_mul C_pot)
    rw [integral_const_mul, integral_const_mul] at hadd
    have h_psi_mass : ∫ y, (ψ y) ^ 2 * gaussianWeight y ≤ Mρ :=
      integral_mono h_psi_int integrable_gaussianWeight fun y ↦
        mul_le_of_le_one_left (gaussianWeight_pos y).le
          (pow_le_one₀ (radialCutoff_nonneg R y) (radialCutoff_le_one R y))
    have hCε_le := mul_le_mul_of_nonneg_left h_psi_mass hC_ε.le
    dsimp only [Pi.add_apply, Mρ] at hmono hadd hCε_le ⊢
    linarith only [hmono, hadd, hCε_le]
  have hgn_s_bd := h_gn_s x₀ hs_gn
  dsimp only [w, ψ] at h_sp h_pot_le hgn_s_bd ⊢
  have h_gw_hi : 1 / 2 * Real.exp (-R ^ 2) * G ≤
      (Q + C_ε * Mρ) * s ^ γ + C_pot * (K₃₁ * s ^ μ_gn * G ^ β + K₃₁ * s ^ μ_gn) := by
    have h1 : C_ε * Mρ ≤ C_ε * Mρ * s ^ γ :=
      le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hs1 hγ)
    have h2 := mul_le_mul_of_nonneg_left hgn_s_bd hC_pot.le
    dsimp only [G, W] at h_gw_lo h_sp h_pot_le h2 ⊢
    linarith only [h_gw_lo, h_sp, h_E_up, h_w2_nn, h_pot_le, h1, h2]
  have hG_mul : G ≤ A_coef * s ^ μ_gn * G ^ β + B_coef * s ^ max_μ := by
    have h_mul := mul_le_mul_of_nonneg_left h_gw_hi (by dsimp only [E_R]; positivity : 0 ≤ E_R)
    have h_lhs : E_R * (1 / 2 * Real.exp (-R ^ 2) * G) = G := by
      dsimp only [E_R]
      rw [show (2 : ℝ) * Real.exp (R ^ 2) * (1 / 2 * Real.exp (-R ^ 2) * G) =
        (Real.exp (R ^ 2) * Real.exp (-R ^ 2)) * G by ring,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [h_lhs] at h_mul
    have hs_γ : s ^ γ ≤ s ^ max_μ := Real.rpow_le_rpow_of_exponent_le hs1 (le_max_left _ _)
    have hs_gn : s ^ μ_gn ≤ s ^ max_μ := Real.rpow_le_rpow_of_exponent_le hs1 (le_max_right _ _)
    have hm1 := mul_le_mul_of_nonneg_left hs_γ (by positivity : 0 ≤ E_R * (Q + C_ε * Mρ))
    have hm2 := mul_le_mul_of_nonneg_left hs_gn (by positivity : 0 ≤ E_R * C_pot * K₃₁)
    dsimp only [A_coef, B_coef]
    linarith only [h_mul, hm1, hm2]
  have hs_gn2 : s ^ μ_gn ≤ s ^ max_μ := Real.rpow_le_rpow_of_exponent_le hs1 (le_max_right _ _)
  let Y : ℝ := M_coef * s ^ max_μ
  have hY_ge1 : 1 ≤ Y := one_le_mul_of_one_le_of_one_le (le_max_left _ _)
    (Real.one_le_rpow hs1 hmax_μ_pos.le)
  have hG_Y : G ≤ Y * G ^ β + Y := by
    have hAY : A_coef * s ^ μ_gn ≤ Y := by
      have hA_le : A_coef ≤ M_coef := (le_max_left _ _).trans (le_max_right _ _)
      exact mul_le_mul hA_le hs_gn2 (Real.rpow_nonneg hs0.le _) (by positivity)
    have hBY : B_coef * s ^ max_μ ≤ Y := by
      have hB_le : B_coef ≤ M_coef := (le_max_right _ _).trans (le_max_right _ _)
      exact mul_le_mul_of_nonneg_right hB_le (Real.rpow_nonneg hs0.le _)
    have hm := mul_le_mul_of_nonneg_right hAY (Real.rpow_nonneg hG_nn β)
    linarith only [hG_mul, hm, hBY]
  have hG_abs : G ≤ C_g * s ^ (max_μ / (1 - β)) := by
    have hab := absorb_sublinear_rpow hG_nn hY_ge1 hβ.1 hβ.2 hG_Y
    refine hab.trans_eq ?_
    dsimp only [Y, C_g]
    rw [← mul_assoc, Real.mul_rpow (by positivity) (Real.rpow_nonneg hs0.le _),
      ← Real.rpow_mul hs0.le, mul_one_div]
  have h_grad_ball : ∫ y in Metric.ball 0 R, ‖∇ (w s) y‖ ^ 2 ≤ C_g * s ^ (max_μ / (1 - β)) := by
    have h_eq : ∫ y in Metric.ball 0 R, ‖∇ (w s) y‖ ^ 2 =
        ∫ y in Metric.ball 0 R, (ψ y) ^ 2 * ‖∇ (w s) y‖ ^ 2 := by
      refine setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
      dsimp only [ψ]; rw [radialCutoff_eq_one_of_mem_ball hy, one_pow, one_mul]
    have h_le := setIntegral_le_integral (s := Metric.ball 0 R) hG_int
      (ae_of_all _ fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    dsimp only [G] at hG_abs
    linarith only [h_eq, h_le, hG_abs]
  have h_w2_ball : ∫ y in Metric.ball 0 R, (w s y) ^ 2 ≤ Real.exp (R ^ 2 / 4) * K * s ^ γ := by
    have hi_w2 := integrable_w_sq_gaussianWeight hp1 x₀ hu hs0 hsT
    have h1 : ∫ y in Metric.ball 0 R, (w s y) ^ 2 ≤
        ∫ y in Metric.ball 0 R, Real.exp (R ^ 2 / 4) * ((w s y) ^ 2 * gaussianWeight y) := by
      refine setIntegral_mono_on (integrableOn_ball_of_continuous' (hw3.continuous.pow 2))
        (hi_w2.const_mul _).integrableOn measurableSet_ball fun y hy ↦ ?_
      rw [mem_ball_zero_iff] at hy
      have hgw : 1 ≤ Real.exp (R ^ 2 / 4) * gaussianWeight y := by
        rw [gaussianWeight_def, ← Real.exp_add, Real.one_le_exp_iff]
        linarith only [pow_le_pow_left₀ (norm_nonneg _) hy.le 2]
      linarith only [mul_le_mul_of_nonneg_left hgw (sq_nonneg (w s y))]
    rw [integral_const_mul] at h1
    have h2 := setIntegral_le_integral (s := Metric.ball 0 R) hi_w2
      (ae_of_all _ fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le)
    obtain ⟨_, hgb2, _, _, _, _⟩ := hgb_fn x₀ hs_S₀
    have hm := mul_le_mul_of_nonneg_left (h2.trans hgb2) (Real.exp_pos (R ^ 2 / 4)).le
    linarith only [h1, hm]
  have hγ_le_div : γ ≤ max_μ / (1 - β) := by
    have h_le1 : max_μ ≤ max_μ / (1 - β) :=
      (le_div_iff₀ h1mβ).mpr (mul_le_of_le_one_right hmax_μ_pos.le (by linarith only [hβ.1]))
    exact (le_max_left γ μ_gn).trans h_le1
  have hs_γ_div : s ^ γ ≤ s ^ (max_μ / (1 - β)) :=
    Real.rpow_le_rpow_of_exponent_le hs1 hγ_le_div
  have h_sum_ball : ∫ y in Metric.ball 0 R, (‖∇ (w s) y‖ ^ 2 + (w s y) ^ 2) ≤
      (C_g + Real.exp (R ^ 2 / 4) * K) * s ^ (max_μ / (1 - β)) := by
    have hadd := integral_add (integrableOn_ball_of_continuous' (R := R) hgc)
      (integrableOn_ball_of_continuous' (R := R) (hw3.continuous.pow 2))
    dsimp only [Pi.pow_apply, w] at hadd h_grad_ball h_w2_ball ⊢
    have hm := mul_le_mul_of_nonneg_left hs_γ_div (by positivity : 0 ≤ Real.exp (R ^ 2 / 4) * K)
    linarith only [hadd, h_grad_ball, h_w2_ball, hm]
  have h_sqrt := Real.sqrt_le_sqrt h_sum_ball
  rw [Real.sqrt_mul (by dsimp only [C_g]; positivity),
    show max_μ / (1 - β) = μ * 2 by dsimp only [μ]; field_simp [h1mβ.ne'],
    Real.rpow_mul hs0.le, Real.rpow_two, Real.sqrt_sq (Real.rpow_nonneg hs0.le μ)] at h_sqrt
  exact h_sqrt

/-- Remark 2.1 (`\label{polybound}`, `\eqref{16dec5bis}`): for every dimension $N \ge 0$,
subcritical $p$, and $R > 0$, there exist $c_0 \ge 1$, $S \ge 1$, and $\mu > 0$ such that for
every $r \in [2, 2^*(N))$ (`IsBelowSobolevConj N r`), $\|w(s)\|_{L^r(\mathbf{B}_R)} \le K_2 s^\mu$
for all $s \ge \max(c_0 - \log T, S)$. -/
theorem exists_ball_sobolev_poly_bound {N : ℕ} {p a R : ℝ}
    (hp : IsSubcritical N p) (hR : 0 < R) :
    ∃ c₀ ≥ (1 : ℝ), ∃ S ≥ (1 : ℝ), ∃ μ > (0 : ℝ),
      ∀ {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
        IsSemilinearHeatBlowUpSol N p a T u →
        ∀ {r : ℝ}, IsBelowSobolevConj N r →
          ∃ K₂ > (0 : ℝ), ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ},
            max (c₀ - Real.log T) S ≤ s →
            let w := similarityTransform p a T x₀ u
            (∫ y in Metric.ball 0 R, |w s y| ^ r) ^ (1 / r) ≤ K₂ * s ^ μ := by
  have hp1 : 1 < p := (isSubcritical_iff N p).mp hp |>.1
  obtain ⟨c₀, hc₀, S, hS, μ, hμ, hH1⟩ := exists_ball_h1_poly_bound (N := N) (a := a) hp hR
  refine ⟨c₀, hc₀, S, hS, μ, hμ, fun {T u} hu {r} hr ↦ ?_⟩
  obtain ⟨C, hC, hsob⟩ := exists_ball_h1_sobolev_le (N := N) hR hr
  obtain ⟨K₁, hK₁, hbd⟩ := hH1 hu
  refine ⟨C * K₁, mul_pos hC hK₁, fun x₀ {s} hs ↦ ?_⟩
  have hsT : -Real.log T < s := by linarith only [hc₀, le_max_left (c₀ - Real.log T) S, hs]
  have hw1 : ContDiff ℝ 1 (similarityTransform p a T x₀ u s) :=
    (contDiff_three_similarityTransform hp1 x₀ hu hsT).of_le (by norm_num)
  exact (hsob _ hw1).trans ((mul_le_mul_of_nonneg_left (hbd x₀ hs) hC.le).trans_eq
    (mul_assoc C K₁ _).symm)

end Papers.arxiv_2102_00768

end
