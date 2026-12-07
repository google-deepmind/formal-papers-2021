module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nima Moini,
   "Kinetic interaction Morawetz and concentration estimates",
   arXiv:2109.05004 (v1), https://arxiv.org/abs/2109.05004.
   Original paper copyright (c) 2021 Nima Moini, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannCollision
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Hard-Sphere Boltzmann Collision Operator and 3D Maxwellian Witness

Formalization of the elastic hard-sphere Boltzmann collision kernel and collision operator from
Section 1 of Nima Moini, "Kinetic interaction Morawetz and concentration estimates"
(`arXiv:2109.05004v1`), together with a concrete non-degenerate three-dimensional
Gaussian/Maxwellian phase-space profile on `EuclideanSpace ℝ (Fin 3)` verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2109_05004.hardSphereKernel`,
  `Papers.arxiv_2109_05004.hardSphereKernel_def`,
  `Papers.arxiv_2109_05004.hardSphereKernel_apply`,
  `Papers.arxiv_2109_05004.boltzmannAngularIntegral_hardSphereKernel_le`,
  `Papers.arxiv_2109_05004.isBoltzmannCollisionKernel_hardSphereKernel`:
  the elastic hard-sphere collision kernel $B(z, u) = \lvert \langle z, u \rangle \rvert$
  on `EuclideanSpace ℝ (Fin n)`, linear angular cross-section growth, and verification of
  `MeasureTheory.IsBoltzmannCollisionKernel`.
* `Papers.arxiv_2109_05004.hardSphereCollisionOp`,
  `Papers.arxiv_2109_05004.hardSphereCollisionOp_def`,
  `Papers.arxiv_2109_05004.hardSphereCollisionOp_apply`,
  `Papers.arxiv_2109_05004.hardSphere_weak_symmetrization`,
  `Papers.arxiv_2109_05004.integral_hardSphereCollisionOp_schwartz_eq_zero`,
  `Papers.arxiv_2109_05004.integral_hardSphereCollisionOp_schwartz_mul_coord_eq_zero`,
  `Papers.arxiv_2109_05004.integral_hardSphereCollisionOp_schwartz_mul_norm_sq_eq_zero`:
  the hard-sphere Boltzmann collision operator $Q(f, f)(x, \xi, t)$, Darrozès–Guiraud four-fold
  weak symmetrization, and collisional conservation of mass, momentum, and kinetic energy on
  Schwartz velocity slices.
* `Papers.arxiv_2109_05004.gaussianKineticProfile`,
  `Papers.arxiv_2109_05004.gaussianKineticProfile_pos`,
  `Papers.arxiv_2109_05004.gaussianKineticProfile_characteristic_eq`,
  `Papers.arxiv_2109_05004.hasDerivAt_gaussianKineticProfile_characteristic`,
  `Papers.arxiv_2109_05004.fderiv_gaussianKineticProfile_transport`,
  `Papers.arxiv_2109_05004.gradient_gaussianKineticProfile_transport`,
  `Papers.arxiv_2109_05004.gaussianVelocitySlice`,
  `Papers.arxiv_2109_05004.hardSphereCollisionOp_gaussianKineticProfile_eq_zero`,
  `Papers.arxiv_2109_05004.integral_hardSphereCollisionOp_gaussianKineticProfile_eq_zero`
  and its coordinate-momentum and kinetic-energy counterparts,
  `Papers.arxiv_2109_05004.integrable_gaussianKineticProfile_zero`,
  `Papers.arxiv_2109_05004.integral_gaussianKineticProfile_zero_pos`,
  `Papers.arxiv_2109_05004.integrable_gaussianKineticProfile_zero_mul_norm_sq`,
  `Papers.arxiv_2109_05004.integral_gaussianKineticProfile_zero_mul_norm_sq_pos`,
  `Papers.arxiv_2109_05004.integrable_gaussianKineticProfile_zero_mul_fst_norm_sq`,
  `Papers.arxiv_2109_05004.integral_gaussianKineticProfile_zero_mul_fst_norm_sq_pos`:
  strictly positive 3D travelling Gaussian/Maxwellian kinetic witness
  $f(x, \xi, t) = \exp(-\lVert x - t \xi \rVert^2 - \lVert \xi \rVert^2)$, characteristic invariance
  and classical transport PDE satisfaction, Schwartz velocity slices, vanishing collisional
  moments and pointwise Maxwellian equilibrium, and finite strictly positive initial mass, energy,
  and spatial localization.

## Source correspondence

* `main.tex` (`arXiv:2109.05004v1`):
  - Section 1, lines 83–96: `Papers.arxiv_2109_05004.hardSphereKernel`,
    `Papers.arxiv_2109_05004.hardSphereCollisionOp`,
    `Papers.arxiv_2109_05004.isBoltzmannCollisionKernel_hardSphereKernel`,
    `Papers.arxiv_2109_05004.boltzmannAngularIntegral_hardSphereKernel_le`.
  - Section 1, lines 98–106: `Papers.arxiv_2109_05004.hardSphere_weak_symmetrization`,
    `Papers.arxiv_2109_05004.integral_hardSphereCollisionOp_schwartz_eq_zero`,
    `Papers.arxiv_2109_05004.integral_hardSphereCollisionOp_schwartz_mul_coord_eq_zero`,
    `Papers.arxiv_2109_05004.integral_hardSphereCollisionOp_schwartz_mul_norm_sq_eq_zero`.
  - Section 1, Equation (1.1) and spatial localization (lines 72–75):
    `Papers.arxiv_2109_05004.gaussianKineticProfile`,
    `Papers.arxiv_2109_05004.gaussianVelocitySlice`, and initial phase-space moment bounds.
-/

public section

open MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_2109_05004

/-! ### Elastic Hard-Sphere Boltzmann Collision Kernel and Operator -/

section HardSphereKernel

/-- The elastic hard-sphere Boltzmann collision kernel
$B(z, u) = \lvert \langle z, u \rangle \rvert$ on $\mathbb{R}^n \times \mathbb{R}^n$. -/
@[expose] noncomputable def hardSphereKernel (n : ℕ) (z u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  |inner ℝ z u|

/-- Unfolding identity for `hardSphereKernel`. -/
theorem hardSphereKernel_def (n : ℕ) (z u : EuclideanSpace ℝ (Fin n)) :
    hardSphereKernel n z u = |inner ℝ z u| := rfl

@[simp, grind =]
lemma hardSphereKernel_apply (n : ℕ) (z u : EuclideanSpace ℝ (Fin n)) :
    hardSphereKernel n z u = |inner ℝ z u| := rfl

/-- Pointwise non-negativity of the hard-sphere collision kernel. -/
lemma hardSphereKernel_nonneg (n : ℕ) (z u : EuclideanSpace ℝ (Fin n)) :
    0 ≤ hardSphereKernel n z u :=
  abs_nonneg _

/-- Cauchy–Schwarz bound $\lvert \langle z, u \rangle \rvert \le \lVert z \rVert$ for unit
deflection vectors $u \in \mathbb{S}^{n-1}$. -/
lemma hardSphereKernel_le_norm (n : ℕ) (z : EuclideanSpace ℝ (Fin n))
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    hardSphereKernel n z u ≤ ‖z‖ := by
  simpa [hardSphereKernel_apply, hu] using abs_real_inner_le_norm z u

/-- For every $z \in \mathbb{R}^n$, the hard-sphere kernel $u \mapsto \lvert \langle z, u
\rangle \rvert$ is integrable with respect to `sphereSurfaceMeasure n`. -/
lemma integrable_hardSphereKernel (n : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    Integrable (hardSphereKernel n z) (sphereSurfaceMeasure n) := by
  have haesm : AEStronglyMeasurable (hardSphereKernel n z) (sphereSurfaceMeasure n) :=
    (continuous_const.inner continuous_id).abs.aestronglyMeasurable
  refine (integrable_const ‖z‖).mono' haesm ?_
  filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := n)] with u hu
  rw [Real.norm_of_nonneg (hardSphereKernel_nonneg n z u)]
  exact hardSphereKernel_le_norm n z hu

/-- Linear norm bound $A(z) \le \lvert \mathbb{S}^{n-1} \rvert \lVert z \rVert$ on the angular
cross-section of the hard-sphere collision kernel. -/
lemma boltzmannAngularIntegral_hardSphereKernel_le_mul_norm (n : ℕ)
    (z : EuclideanSpace ℝ (Fin n)) :
    boltzmannAngularIntegral (hardSphereKernel n) z ≤
      (sphereSurfaceMeasure n).real Set.univ * ‖z‖ := by
  rw [boltzmannAngularIntegral_apply]
  have hle : ∫ u, hardSphereKernel n z u ∂sphereSurfaceMeasure n ≤
      ∫ _ : EuclideanSpace ℝ (Fin n), ‖z‖ ∂sphereSurfaceMeasure n := by
    refine integral_mono_ae (integrable_hardSphereKernel n z) (integrable_const ‖z‖) ?_
    filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := n)] with u hu
    exact hardSphereKernel_le_norm n z hu
  simpa [integral_const, smul_eq_mul] using hle

/-- Linear polynomial growth bound
$A(z) \le \lvert \mathbb{S}^{n-1} \rvert (1 + \lVert z \rVert^1)$ for the angular cross-section of
the hard-sphere collision kernel. -/
theorem boltzmannAngularIntegral_hardSphereKernel_le (n : ℕ)
    (z : EuclideanSpace ℝ (Fin n)) :
    boltzmannAngularIntegral (hardSphereKernel n) z ≤
      (sphereSurfaceMeasure n).real Set.univ * (1 + ‖z‖ ^ (1 : ℝ)) := by
  refine (boltzmannAngularIntegral_hardSphereKernel_le_mul_norm n z).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  rw [Real.rpow_one]
  linarith

private lemma tendsto_add_const_div_one_add_sq_atTop (R : ℝ) :
    Filter.Tendsto (fun r : ℝ ↦ (r + R) / (1 + r ^ 2)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun r : ℝ ↦ r / (1 + r ^ 2)) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds tendsto_inv_atTop_zero ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with r hr
      exact div_nonneg hr (by positivity)
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
      have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
      rw [div_le_iff₀ (by positivity : 0 < 1 + r ^ 2), inv_mul_eq_div, le_div_iff₀ hr_pos]
      nlinarith
  have h2 : Filter.Tendsto (fun r : ℝ ↦ R / (1 + r ^ 2)) Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun r : ℝ ↦ 1 + r ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left _ 1 (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hpow).const_mul R
  have hsum := h1.add h2
  rw [zero_add] at hsum
  refine hsum.congr fun r ↦ ?_
  rw [add_div]

/-- The elastic hard-sphere collision kernel $B(z, u) = \lvert \langle z, u \rangle \rvert$
satisfies `MeasureTheory.IsBoltzmannCollisionKernel` in every dimension $n \in \mathbb{N}$. -/
theorem isBoltzmannCollisionKernel_hardSphereKernel (n : ℕ) :
    IsBoltzmannCollisionKernel (hardSphereKernel n) := by
  have hmeas : Measurable (Function.uncurry (hardSphereKernel n)) :=
    continuous_inner.abs.measurable
  have hnonneg : ∀ z u : EuclideanSpace ℝ (Fin n), 0 ≤ hardSphereKernel n z u :=
    hardSphereKernel_nonneg n
  have hinv : ∀ z₁ z₂ u₁ u₂ : EuclideanSpace ℝ (Fin n),
      ‖u₁‖ = 1 → ‖u₂‖ = 1 → ‖z₁‖ = ‖z₂‖ →
        |inner ℝ z₁ u₁| = |inner ℝ z₂ u₂| →
          hardSphereKernel n z₁ u₁ = hardSphereKernel n z₂ u₂ :=
    fun _ _ _ _ _ _ _ h ↦ h
  have hae_int : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      Integrable (hardSphereKernel n z) (sphereSurfaceMeasure n) :=
    Filter.Eventually.of_forall (integrable_hardSphereKernel n)
  have hloc : LocallyIntegrable (boltzmannAngularIntegral (hardSphereKernel n)) volume := by
    have hsm_pair : StronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          hardSphereKernel n p.1 p.2) :=
      continuous_inner.abs.stronglyMeasurable
    have hsm : StronglyMeasurable (boltzmannAngularIntegral (hardSphereKernel n)) :=
      hsm_pair.integral_prod_right'
    have hdom : LocallyIntegrable
        (fun z : EuclideanSpace ℝ (Fin n) ↦ (sphereSurfaceMeasure n).real Set.univ * ‖z‖)
        volume :=
      (continuous_const.mul continuous_norm).locallyIntegrable
    intro x₀
    obtain ⟨s, hs, hdom_s⟩ := hdom x₀
    refine ⟨s, hs, hdom_s.mono' hsm.aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)⟩
    have hA_nonneg : 0 ≤ boltzmannAngularIntegral (hardSphereKernel n) z :=
      integral_nonneg (hnonneg z)
    rw [Real.norm_of_nonneg hA_nonneg]
    exact boltzmannAngularIntegral_hardSphereKernel_le_mul_norm n z
  refine ⟨hmeas, hnonneg, hinv, hae_int, hloc, fun R _ ↦ ?_⟩
  let S : ℝ := (sphereSurfaceMeasure n).real Set.univ
  let V : ℝ := volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
  have hS_nonneg : 0 ≤ S := ENNReal.toReal_nonneg
  have hupper : ∀ z : EuclideanSpace ℝ (Fin n),
      (1 + ‖z‖ ^ 2)⁻¹ * ∫ w in Metric.closedBall z R,
        boltzmannAngularIntegral (hardSphereKernel n) w ≤
      (V * S) * ((‖z‖ + R) / (1 + ‖z‖ ^ 2)) := fun z ↦ by
    have hball_le : ∀ w ∈ Metric.closedBall z R,
        boltzmannAngularIntegral (hardSphereKernel n) w ≤ S * (‖z‖ + R) := fun w hw ↦ by
      have hw_norm : ‖w‖ ≤ ‖z‖ + R := by
        have hdist : ‖w - z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
        calc ‖w‖ = ‖(w - z) + z‖ := by abel_nf
          _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
          _ ≤ R + ‖z‖ := by linarith
          _ = ‖z‖ + R := add_comm _ _
      exact (boltzmannAngularIntegral_hardSphereKernel_le_mul_norm n w).trans
        (mul_le_mul_of_nonneg_left hw_norm hS_nonneg)
    have hint_le : (∫ w in Metric.closedBall z R,
        boltzmannAngularIntegral (hardSphereKernel n) w) ≤ V * (S * (‖z‖ + R)) := by
      have h1 := setIntegral_mono_on
        (hloc.integrableOn_isCompact (isCompact_closedBall z R))
        (integrableOn_const (hs := measure_closedBall_lt_top.ne))
        measurableSet_closedBall hball_le
      have hvol : volume.real (Metric.closedBall z R) = V := by
        have hpre : Metric.closedBall z R =
            (fun w : EuclideanSpace ℝ (Fin n) ↦ w + (-z)) ⁻¹'
              Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
          ext w
          simp [Metric.mem_closedBall, dist_eq_norm, sub_eq_add_neg]
        simp only [V, Measure.real, hpre, measure_preimage_add_right]
      simpa [setIntegral_const, smul_eq_mul, hvol] using h1
    calc
      (1 + ‖z‖ ^ 2)⁻¹ * ∫ w in Metric.closedBall z R,
          boltzmannAngularIntegral (hardSphereKernel n) w
        ≤ (1 + ‖z‖ ^ 2)⁻¹ * (V * (S * (‖z‖ + R))) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = (V * S) * ((‖z‖ + R) / (1 + ‖z‖ ^ 2)) := by ring
  have hlower : ∀ z : EuclideanSpace ℝ (Fin n),
      0 ≤ (1 + ‖z‖ ^ 2)⁻¹ * ∫ w in Metric.closedBall z R,
        boltzmannAngularIntegral (hardSphereKernel n) w := fun z ↦
    mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_closedBall fun w _ ↦
      integral_nonneg (hnonneg w))
  have htend : Filter.Tendsto
      (fun z : EuclideanSpace ℝ (Fin n) ↦ (V * S) * ((‖z‖ + R) / (1 + ‖z‖ ^ 2)))
      (Bornology.cobounded (EuclideanSpace ℝ (Fin n))) (nhds 0) := by
    simpa using ((tendsto_add_const_div_one_add_sq_atTop R).comp
      tendsto_norm_cobounded_atTop).const_mul (V * S)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend hlower hupper

end HardSphereKernel

section HardSphereOperator

/-- The elastic hard-sphere Boltzmann collision operator
$Q(f, f)(x, \xi, t) = \int_{\mathbb{R}^n} \int_{\mathbb{S}^{n-1}}
(f(x, \xi', t) f(x, \xi_*', t) - f(x, \xi, t) f(x, \xi_*, t))
\lvert \langle \xi - \xi_*, u \rangle \rvert \, du \, d\xi_*$. -/
@[expose] noncomputable def hardSphereCollisionOp {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  boltzmannCollisionOp (hardSphereKernel n) (fun v ↦ f x v t) ξ

/-- Unfolding identity for `hardSphereCollisionOp`. -/
theorem hardSphereCollisionOp_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    hardSphereCollisionOp f x ξ t =
      boltzmannCollisionOp (hardSphereKernel n) (fun v ↦ f x v t) ξ := rfl

@[simp, grind =]
lemma hardSphereCollisionOp_apply {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    hardSphereCollisionOp f x ξ t =
      boltzmannCollisionOp (hardSphereKernel n) (fun v ↦ f x v t) ξ := rfl

/-- Four-fold Darrozès–Guiraud weak symmetrization identity for the hard-sphere Boltzmann collision
operator on Schwartz velocity slices $v \mapsto f(x, v, t)$. -/
theorem hardSphere_weak_symmetrization {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (fSlice : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (hfSlice : ∀ ξ, fSlice ξ = f x ξ t)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ_meas : Measurable φ)
    {Cφ m : ℝ} (hCφ : 0 ≤ Cφ) (hm : 0 ≤ m) (hφ : ∀ ξ, |φ ξ| ≤ Cφ * (1 + ‖ξ‖ ^ m)) :
    (∫ ξ, hardSphereCollisionOp f x ξ t * φ ξ) =
      (1 / 4 : ℝ) * ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        ∫ u, hardSphereKernel n (p.1 - p.2) u *
          (f x (elasticPostVel p.1 p.2 u) t *
              f x (elasticPostVelStar p.1 p.2 u) t -
            f x p.1 t * f x p.2 t) *
          (φ p.1 + φ p.2 -
            φ (elasticPostVel p.1 p.2 u) -
            φ (elasticPostVelStar p.1 p.2 u))
          ∂sphereSurfaceMeasure n := by
  have hfun : (fun v ↦ f x v t) = ⇑fSlice := funext fun v ↦ (hfSlice v).symm
  rw [show (∫ ξ, hardSphereCollisionOp f x ξ t * φ ξ) =
      ∫ ξ, boltzmannCollisionOp (hardSphereKernel n) (⇑fSlice) ξ * φ ξ by
    simp only [hardSphereCollisionOp_apply, hfun]]
  simpa only [hfSlice] using integral_boltzmannCollisionOp_schwartz_mul_eq
    (isBoltzmannCollisionKernel_hardSphereKernel n) fSlice ENNReal.toReal_nonneg zero_le_one
    (boltzmannAngularIntegral_hardSphereKernel_le n) hφ_meas hCφ hm hφ

/-- Collisional conservation of mass $\int_{\mathbb{R}^n} Q(f, f)(x, \xi, t) \, d\xi = 0$ for
Schwartz velocity slices. -/
theorem integral_hardSphereCollisionOp_schwartz_eq_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (fSlice : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (hfSlice : ∀ ξ, fSlice ξ = f x ξ t) :
    (∫ ξ, hardSphereCollisionOp f x ξ t) = 0 := by
  have hfun : (fun v ↦ f x v t) = ⇑fSlice := funext fun v ↦ (hfSlice v).symm
  simpa [hardSphereCollisionOp_apply, hfun] using
    integral_boltzmannCollisionOp_schwartz_mul_const
      (isBoltzmannCollisionKernel_hardSphereKernel n) fSlice ENNReal.toReal_nonneg zero_le_one
      (boltzmannAngularIntegral_hardSphereKernel_le n) 1

/-- Collisional conservation of momentum $\int_{\mathbb{R}^n} Q(f, f)(x, \xi, t) \xi_i \, d\xi = 0$
for Schwartz velocity slices and every coordinate $i \in \{1, \dots, n\}$. -/
theorem integral_hardSphereCollisionOp_schwartz_mul_coord_eq_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (fSlice : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (hfSlice : ∀ ξ, fSlice ξ = f x ξ t) (i : Fin n) :
    (∫ ξ, hardSphereCollisionOp f x ξ t * ξ i) = 0 := by
  have hfun : (fun v ↦ f x v t) = ⇑fSlice := funext fun v ↦ (hfSlice v).symm
  simp only [hardSphereCollisionOp_apply, hfun]
  exact integral_boltzmannCollisionOp_schwartz_mul_coord
    (isBoltzmannCollisionKernel_hardSphereKernel n) fSlice ENNReal.toReal_nonneg zero_le_one
    (boltzmannAngularIntegral_hardSphereKernel_le n) i

/-- Collisional conservation of kinetic energy
$\int_{\mathbb{R}^n} Q(f, f)(x, \xi, t) \lVert \xi \rVert^2 \, d\xi = 0$ for Schwartz velocity
slices. -/
theorem integral_hardSphereCollisionOp_schwartz_mul_norm_sq_eq_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (fSlice : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (hfSlice : ∀ ξ, fSlice ξ = f x ξ t) :
    (∫ ξ, hardSphereCollisionOp f x ξ t * ‖ξ‖ ^ 2) = 0 := by
  have hfun : (fun v ↦ f x v t) = ⇑fSlice := funext fun v ↦ (hfSlice v).symm
  simp only [hardSphereCollisionOp_apply, hfun]
  exact integral_boltzmannCollisionOp_schwartz_mul_norm_sq
    (isBoltzmannCollisionKernel_hardSphereKernel n) fSlice ENNReal.toReal_nonneg zero_le_one
    (boltzmannAngularIntegral_hardSphereKernel_le n)

end HardSphereOperator

/-! ### Concrete 3D Travelling Gaussian / Maxwellian Kinetic Witness -/

section GaussianKineticWitness

/-- Concrete three-dimensional travelling Gaussian/Maxwellian kinetic phase-space density
$f(x, \xi, t) = \exp(-\lVert x - t \xi \rVert^2 - \lVert \xi \rVert^2)$ on
$\mathbb{R}^3 \times \mathbb{R}^3 \times \mathbb{R}$. -/
@[expose] noncomputable def gaussianKineticProfile
    (x ξ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  Real.exp (-‖x - t • ξ‖ ^ 2 - ‖ξ‖ ^ 2)

/-- Unfolding identity for `gaussianKineticProfile`. -/
theorem gaussianKineticProfile_def
    (x ξ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    gaussianKineticProfile x ξ t = Real.exp (-‖x - t • ξ‖ ^ 2 - ‖ξ‖ ^ 2) := rfl

@[simp, grind =]
lemma gaussianKineticProfile_apply
    (x ξ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    gaussianKineticProfile x ξ t = Real.exp (-‖x - t • ξ‖ ^ 2 - ‖ξ‖ ^ 2) := rfl

/-- Strict pointwise positivity $f(x, \xi, t) > 0$ of the 3D Gaussian kinetic profile everywhere
in phase space and time. -/
theorem gaussianKineticProfile_pos :
    ∀ (x ξ : EuclideanSpace ℝ (Fin 3)) (t : ℝ), 0 < gaussianKineticProfile x ξ t :=
  fun _ _ _ ↦ Real.exp_pos _

/-- Pointwise non-negativity of `gaussianKineticProfile`. -/
lemma gaussianKineticProfile_nonneg
    (x ξ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    0 ≤ gaussianKineticProfile x ξ t :=
  (gaussianKineticProfile_pos x ξ t).le

/-- Exact invariance $f(x + t \xi, \xi, t) = f(x, \xi, 0)$ along free-transport characteristics. -/
theorem gaussianKineticProfile_characteristic_eq :
    ∀ (x ξ : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
      gaussianKineticProfile (x + t • ξ) ξ t = gaussianKineticProfile x ξ 0 := by
  intro x ξ t
  simp [gaussianKineticProfile]

/-- Vanishing characteristic derivative
$\frac{d}{ds}\big|_{s=t} f(x + s \xi, \xi, s) = 0$ along free-transport characteristics. -/
theorem hasDerivAt_gaussianKineticProfile_characteristic :
    ∀ (x ξ : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
      HasDerivAt (fun s ↦ gaussianKineticProfile (x + s • ξ) ξ s) 0 t := by
  intro x ξ t
  have hconst : (fun s ↦ gaussianKineticProfile (x + s • ξ) ξ s) =
      fun _ ↦ gaussianKineticProfile x ξ 0 :=
    funext fun s ↦ gaussianKineticProfile_characteristic_eq x ξ s
  rw [hconst]
  exact hasDerivAt_const t _

private lemma hasDerivAt_gaussianKineticProfile_time
    (x ξ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (fun t' ↦ gaussianKineticProfile x ξ t')
      (gaussianKineticProfile x ξ t * (2 * inner ℝ (x - t • ξ) ξ)) t := by
  have hline := ((hasDerivAt_id t).smul_const ξ).const_sub x
  have hnorm : HasDerivAt (fun t' : ℝ ↦ ‖x - t' • ξ‖ ^ 2)
      (2 * inner ℝ (x - t • ξ) (-ξ)) t := by
    convert hline.norm_sq using 3 <;> simp
  have hexp : HasDerivAt (fun t' : ℝ ↦ -‖x - t' • ξ‖ ^ 2 - ‖ξ‖ ^ 2)
      (2 * inner ℝ (x - t • ξ) ξ) t := by
    convert (hnorm.neg).sub (hasDerivAt_const t (‖ξ‖ ^ 2)) using 1
    rw [inner_neg_right]
    ring
  simpa [gaussianKineticProfile_apply, mul_comm] using hexp.exp

private lemma hasFDerivAt_gaussianKineticProfile_space
    (x ξ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasFDerivAt (fun x' ↦ gaussianKineticProfile x' ξ t)
      (gaussianKineticProfile x ξ t • (-(2 : ℝ) • innerSL ℝ (x - t • ξ))) x := by
  have hshift : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin 3) ↦ x' - t • ξ)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) x :=
    (hasFDerivAt_id x).sub_const (t • ξ)
  have hnorm : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin 3) ↦ ‖x' - t • ξ‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (x - t • ξ)) x := by
    convert hshift.norm_sq using 1
    ext v
    simp [innerSL_apply_apply]
  have hexp : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin 3) ↦ -‖x' - t • ξ‖ ^ 2 - ‖ξ‖ ^ 2)
      (-(2 : ℝ) • innerSL ℝ (x - t • ξ)) x := by
    rw [neg_smul]
    exact (hnorm.neg).sub_const (‖ξ‖ ^ 2)
  simpa [gaussianKineticProfile_apply] using hexp.exp

/-- Classical free-transport PDE satisfaction in Fréchet derivative form:
$\partial_t f(x, \xi, t) + D_x f(x, \xi, t)[\xi] = 0$. -/
theorem fderiv_gaussianKineticProfile_transport
    (x ξ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    fderiv ℝ (fun t' ↦ gaussianKineticProfile x ξ t') t 1 +
      fderiv ℝ (fun x' ↦ gaussianKineticProfile x' ξ t) x ξ = 0 := by
  rw [(hasDerivAt_gaussianKineticProfile_time x ξ t).hasFDerivAt.fderiv,
    (hasFDerivAt_gaussianKineticProfile_space x ξ t).fderiv]
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_apply,
    innerSL_apply_apply, smul_eq_mul]
  ring

/-- Classical free-transport PDE satisfaction in gradient form:
$\partial_t f(x, \xi, t) + \langle \xi, \nabla_x f(x, \xi, t) \rangle = 0$. -/
theorem gradient_gaussianKineticProfile_transport
    (x ξ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    fderiv ℝ (fun t' ↦ gaussianKineticProfile x ξ t') t 1 +
      inner ℝ ξ (gradient (fun x' ↦ gaussianKineticProfile x' ξ t) x) = 0 := by
  rw [gradient, real_inner_comm, InnerProductSpace.toDual_symm_apply]
  exact fderiv_gaussianKineticProfile_transport x ξ t

private lemma gaussianKineticProfile_quad_split
    (x ξ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    ‖x - t • ξ‖ ^ 2 + ‖ξ‖ ^ 2 =
      (1 + t ^ 2) * ‖ξ - (t / (1 + t ^ 2)) • x‖ ^ 2 + (1 / (1 + t ^ 2)) * ‖x‖ ^ 2 := by
  have ha : 1 + t ^ 2 ≠ 0 := by positivity
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
    inner_smul_right, inner_smul_right, real_inner_comm x ξ]
  field_simp [ha]
  ring

/-- The velocity slice $\xi \mapsto f(x, \xi, t)$ of `gaussianKineticProfile` realized as a
Schwartz function in $\mathcal{S}(\mathbb{R}^3)$ via translated complex-to-real Gaussian
restriction. -/
noncomputable def gaussianVelocitySlice
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℝ :=
  let a : ℝ := 1 + t ^ 2
  let hb : (0 : ℝ) < ((a : ℂ)).re := by
    simp only [Complex.ofReal_re, a]
    positivity
  let c : EuclideanSpace ℝ (Fin 3) := (t / a) • x
  let g0 : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ := SchwartzMap.gaussian hb
  let gShift : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ :=
    SchwartzMap.compCLM ℝ
      (g := fun ξ : EuclideanSpace ℝ (Fin 3) ↦ ξ - c)
      (by fun_prop)
      ⟨1, 1 + ‖c‖, fun ξ ↦ by
        rw [pow_one]
        have htri : ‖ξ‖ ≤ ‖ξ - c‖ + ‖c‖ := by
          calc ‖ξ‖ = ‖(ξ - c) + c‖ := by abel_nf
            _ ≤ ‖ξ - c‖ + ‖c‖ := norm_add_le _ _
        nlinarith [norm_nonneg c, norm_nonneg (ξ - c)]⟩
      g0
  Real.exp (-((1 / a) * ‖x‖ ^ 2)) • gShift.postcompCLM Complex.reCLM

/-- Pointwise evaluation of `gaussianVelocitySlice` recovers `gaussianKineticProfile`. -/
@[simp, grind =]
lemma gaussianVelocitySlice_apply
    (x ξ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (gaussianVelocitySlice x t) ξ = gaussianKineticProfile x ξ t := by
  dsimp only [gaussianVelocitySlice]
  rw [smul_apply, smul_eq_mul, SchwartzMap.postcompCLM_apply,
    Complex.reCLM_apply, SchwartzMap.compCLM_apply, Function.comp_apply,
    SchwartzMap.gaussian_apply]
  have hre : ((-((1 + t ^ 2 : ℝ) : ℂ) * (‖ξ - (t / (1 + t ^ 2)) • x‖ : ℂ) ^ 2)).re =
      -(1 + t ^ 2) * ‖ξ - (t / (1 + t ^ 2)) • x‖ ^ 2 := by
    norm_cast
  have him : ((-((1 + t ^ 2 : ℝ) : ℂ) * (‖ξ - (t / (1 + t ^ 2)) • x‖ : ℂ) ^ 2)).im = 0 := by
    norm_cast
  rw [Complex.exp_re, hre, him, Real.cos_zero, mul_one, ← Real.exp_add,
    gaussianKineticProfile_apply]
  congr 1
  linarith [gaussianKineticProfile_quad_split x ξ t]

/-- Representation of `gaussianKineticProfile` at any $(x, t)$ as a shifted global Maxwellian in
velocity space. -/
theorem gaussianKineticProfile_eq_globalMaxwellian
    (x ξ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    gaussianKineticProfile x ξ t =
      globalMaxwellian
        (Real.exp (-(1 / (1 + t ^ 2)) * ‖x‖ ^ 2) *
          (2 * Real.pi * (2 * (1 + t ^ 2))⁻¹) ^ ((3 : ℝ) / 2))
        ((t / (1 + t ^ 2)) • x)
        (2 * (1 + t ^ 2))⁻¹
        ξ := by
  have ha_pos : 0 < 1 + t ^ 2 := by positivity
  have hT_pos : 0 < 2 * Real.pi * (2 * (1 + t ^ 2))⁻¹ := by positivity
  have hrpow : (2 * Real.pi * (2 * (1 + t ^ 2))⁻¹) ^ ((3 : ℝ) / 2) *
      (2 * Real.pi * (2 * (1 + t ^ 2))⁻¹) ^ (-(3 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hT_pos]
    norm_num
  rw [globalMaxwellian_apply]
  simp only [Nat.cast_ofNat]
  have hreassoc : Real.exp (-(1 / (1 + t ^ 2)) * ‖x‖ ^ 2) *
      (2 * Real.pi * (2 * (1 + t ^ 2))⁻¹) ^ ((3 : ℝ) / 2) *
      (2 * Real.pi * (2 * (1 + t ^ 2))⁻¹) ^ (-(3 : ℝ) / 2) *
      Real.exp (-‖ξ - (t / (1 + t ^ 2)) • x‖ ^ 2 / (2 * (2 * (1 + t ^ 2))⁻¹)) =
      Real.exp (-(1 / (1 + t ^ 2)) * ‖x‖ ^ 2) *
        Real.exp (-‖ξ - (t / (1 + t ^ 2)) • x‖ ^ 2 / (2 * (2 * (1 + t ^ 2))⁻¹)) := by
    rw [mul_assoc (Real.exp _), hrpow, mul_one]
  rw [hreassoc, ← Real.exp_add, gaussianKineticProfile_apply]
  congr 1
  have hdiv : -‖ξ - (t / (1 + t ^ 2)) • x‖ ^ 2 / (2 * (2 * (1 + t ^ 2))⁻¹) =
      -(1 + t ^ 2) * ‖ξ - (t / (1 + t ^ 2)) • x‖ ^ 2 := by
    field_simp [ha_pos.ne']
  rw [hdiv]
  linarith [gaussianKineticProfile_quad_split x ξ t]

/-- Pointwise vanishing $Q(f, f)(x, \xi, t) = 0$ of the hard-sphere Boltzmann collision operator on
the 3D travelling Maxwellian profile. -/
theorem hardSphereCollisionOp_gaussianKineticProfile_eq_zero
    (x ξ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    hardSphereCollisionOp gaussianKineticProfile x ξ t = 0 := by
  have hfun : (fun v ↦ gaussianKineticProfile x v t) =
      globalMaxwellian
        (Real.exp (-(1 / (1 + t ^ 2)) * ‖x‖ ^ 2) *
          (2 * Real.pi * (2 * (1 + t ^ 2))⁻¹) ^ ((3 : ℝ) / 2))
        ((t / (1 + t ^ 2)) • x)
        (2 * (1 + t ^ 2))⁻¹ :=
    funext fun v ↦ gaussianKineticProfile_eq_globalMaxwellian x v t
  rw [hardSphereCollisionOp_apply, hfun]
  exact boltzmannCollisionOp_globalMaxwellian (hardSphereKernel 3) _ _ _ ξ

/-- Zero collisional mass integral $\int_{\mathbb{R}^3} Q(f, f)(x, \xi, t) \, d\xi = 0$ for the 3D
Gaussian kinetic profile at every $(x, t)$. -/
theorem integral_hardSphereCollisionOp_gaussianKineticProfile_eq_zero
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (∫ ξ, hardSphereCollisionOp gaussianKineticProfile x ξ t) = 0 :=
  integral_hardSphereCollisionOp_schwartz_eq_zero
    (gaussianVelocitySlice x t) (fun ξ ↦ gaussianVelocitySlice_apply x ξ t)

/-- Zero collisional momentum integral $\int_{\mathbb{R}^3} Q(f, f)(x, \xi, t) \xi_i \, d\xi = 0$
for the 3D Gaussian kinetic profile at every $(x, t)$ and coordinate $i \in \{0, 1, 2\}$. -/
theorem integral_hardSphereCollisionOp_gaussianKineticProfile_mul_coord_eq_zero
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (i : Fin 3) :
    (∫ ξ, hardSphereCollisionOp gaussianKineticProfile x ξ t * ξ i) = 0 :=
  integral_hardSphereCollisionOp_schwartz_mul_coord_eq_zero
    (gaussianVelocitySlice x t) (fun ξ ↦ gaussianVelocitySlice_apply x ξ t) i

/-- Zero collisional kinetic energy integral
$\int_{\mathbb{R}^3} Q(f, f)(x, \xi, t) \lVert \xi \rVert^2 \, d\xi = 0$ for the 3D Gaussian
kinetic profile at every $(x, t)$. -/
theorem integral_hardSphereCollisionOp_gaussianKineticProfile_mul_norm_sq_eq_zero
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (∫ ξ, hardSphereCollisionOp gaussianKineticProfile x ξ t * ‖ξ‖ ^ 2) = 0 :=
  integral_hardSphereCollisionOp_schwartz_mul_norm_sq_eq_zero
    (gaussianVelocitySlice x t) (fun ξ ↦ gaussianVelocitySlice_apply x ξ t)

private lemma integrable_exp_neg_norm_sq_three :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖v‖ ^ 2)) volume := by
  have h : Integrable ⇑(gaussianVelocitySlice 0 0)
      (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
    (gaussianVelocitySlice 0 0).integrable
  refine h.congr (Filter.Eventually.of_forall fun v ↦ ?_)
  simp [gaussianVelocitySlice_apply, gaussianKineticProfile_apply]

private lemma integrable_exp_neg_norm_sq_mul_norm_sq_three :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖v‖ ^ 2) * ‖v‖ ^ 2) volume := by
  have h : Integrable
      (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖ ^ 2 * ‖(gaussianVelocitySlice 0 0) v‖)
      (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
    (gaussianVelocitySlice 0 0).integrable_pow_mul (volume : Measure (EuclideanSpace ℝ (Fin 3))) 2
  refine h.congr (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [gaussianVelocitySlice_apply, gaussianKineticProfile_apply,
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  simp only [zero_smul, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow]
  rw [neg_zero, zero_sub, mul_comm]

private lemma integral_exp_neg_norm_sq_three_pos :
    0 < ∫ v : EuclideanSpace ℝ (Fin 3), Real.exp (-‖v‖ ^ 2) := by
  rw [integral_pos_iff_support_of_nonneg (fun _ ↦ Real.exp_nonneg _)
    integrable_exp_neg_norm_sq_three]
  have hsupp : Function.support (fun v : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖v‖ ^ 2)) =
      Set.univ := by
    ext v
    simp [(Real.exp_pos _).ne']
  rw [hsupp]
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume 0 zero_lt_one)
    (measure_mono (Set.subset_univ _))

private lemma integral_exp_neg_norm_sq_mul_norm_sq_three_pos :
    0 < ∫ v : EuclideanSpace ℝ (Fin 3), Real.exp (-‖v‖ ^ 2) * ‖v‖ ^ 2 := by
  rw [integral_pos_iff_support_of_nonneg (fun _ ↦ mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))
    integrable_exp_neg_norm_sq_mul_norm_sq_three]
  let v₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  have hv₀ : ‖v₀‖ = 1 := by simp [v₀]
  have hsub : Metric.ball v₀ (1 / 2 : ℝ) ⊆
      Function.support (fun v : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖v‖ ^ 2) * ‖v‖ ^ 2) := by
    intro v hv
    have hd : ‖v - v₀‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hv
    have hnorm_pos : 0 < ‖v‖ := by
      have htri : ‖v₀‖ ≤ ‖v‖ + ‖v - v₀‖ := by
        calc ‖v₀‖ = ‖v - (v - v₀)‖ := by abel_nf
          _ ≤ ‖v‖ + ‖v - v₀‖ := norm_sub_le _ _
      linarith
    simp only [Function.mem_support, ne_eq, mul_eq_zero, sq_eq_zero_iff, norm_eq_zero]
    push Not
    exact ⟨(Real.exp_pos _).ne', norm_ne_zero_iff.mp hnorm_pos.ne'⟩
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume v₀ (by norm_num)) (measure_mono hsub)

/-- Finite initial total mass $\iint_{\mathbb{R}^3 \times \mathbb{R}^3} f(x, \xi, 0) \, dx \, d\xi
< \infty$ of the 3D Gaussian kinetic witness. -/
theorem integrable_gaussianKineticProfile_zero :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        gaussianKineticProfile p.1 p.2 0)
      volume := by
  rw [Measure.volume_eq_prod]
  refine (integrable_exp_neg_norm_sq_three.mul_prod integrable_exp_neg_norm_sq_three).congr
    (Filter.Eventually.of_forall fun p ↦ ?_)
  simp [gaussianKineticProfile_apply, ← Real.exp_add, sub_eq_add_neg]

/-- Strictly positive initial total mass
$0 < \iint_{\mathbb{R}^3 \times \mathbb{R}^3} f(x, \xi, 0) \, dx \, d\xi$ of the 3D Gaussian
kinetic witness. -/
theorem integral_gaussianKineticProfile_zero_pos :
    0 < ∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
      gaussianKineticProfile p.1 p.2 0 := by
  have heq : (∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
      gaussianKineticProfile p.1 p.2 0) =
      (∫ x : EuclideanSpace ℝ (Fin 3), Real.exp (-‖x‖ ^ 2)) *
        (∫ ξ : EuclideanSpace ℝ (Fin 3), Real.exp (-‖ξ‖ ^ 2)) := by
    rw [Measure.volume_eq_prod, ← integral_prod_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    simp [gaussianKineticProfile_apply, ← Real.exp_add, sub_eq_add_neg]
  rw [heq]
  exact mul_pos integral_exp_neg_norm_sq_three_pos integral_exp_neg_norm_sq_three_pos

/-- Finite initial kinetic energy
$\iint_{\mathbb{R}^3 \times \mathbb{R}^3} f(x, \xi, 0) \lVert \xi \rVert^2 \, dx \, d\xi < \infty$
of the 3D Gaussian kinetic witness. -/
theorem integrable_gaussianKineticProfile_zero_mul_norm_sq :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        gaussianKineticProfile p.1 p.2 0 * ‖p.2‖ ^ 2)
      volume := by
  rw [Measure.volume_eq_prod]
  refine (integrable_exp_neg_norm_sq_three.mul_prod
      integrable_exp_neg_norm_sq_mul_norm_sq_three).congr
    (Filter.Eventually.of_forall fun p ↦ ?_)
  simp only [gaussianKineticProfile_apply, zero_smul, sub_zero]
  rw [sub_eq_add_neg, Real.exp_add]
  ring

/-- Strictly positive initial kinetic energy
$0 < \iint_{\mathbb{R}^3 \times \mathbb{R}^3} f(x, \xi, 0) \lVert \xi \rVert^2 \, dx \, d\xi$ of the
3D Gaussian kinetic witness. -/
theorem integral_gaussianKineticProfile_zero_mul_norm_sq_pos :
    0 < ∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
      gaussianKineticProfile p.1 p.2 0 * ‖p.2‖ ^ 2 := by
  have heq : (∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
      gaussianKineticProfile p.1 p.2 0 * ‖p.2‖ ^ 2) =
      (∫ x : EuclideanSpace ℝ (Fin 3), Real.exp (-‖x‖ ^ 2)) *
        (∫ ξ : EuclideanSpace ℝ (Fin 3), Real.exp (-‖ξ‖ ^ 2) * ‖ξ‖ ^ 2) := by
    rw [Measure.volume_eq_prod, ← integral_prod_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    simp only [gaussianKineticProfile_apply, zero_smul, sub_zero]
    rw [sub_eq_add_neg, Real.exp_add]
    ring
  rw [heq]
  exact mul_pos integral_exp_neg_norm_sq_three_pos integral_exp_neg_norm_sq_mul_norm_sq_three_pos

/-- Finite initial spatial localization
$\iint_{\mathbb{R}^3 \times \mathbb{R}^3} f(x, \xi, 0) \lVert x \rVert^2 \, dx \, d\xi < \infty$
of the 3D Gaussian kinetic witness. -/
theorem integrable_gaussianKineticProfile_zero_mul_fst_norm_sq :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        gaussianKineticProfile p.1 p.2 0 * ‖p.1‖ ^ 2)
      volume := by
  rw [Measure.volume_eq_prod]
  refine (integrable_exp_neg_norm_sq_mul_norm_sq_three.mul_prod
      integrable_exp_neg_norm_sq_three).congr
    (Filter.Eventually.of_forall fun p ↦ ?_)
  simp only [gaussianKineticProfile_apply, zero_smul, sub_zero]
  rw [sub_eq_add_neg, Real.exp_add]
  ring

/-- Strictly positive initial spatial localization moment
$0 < \iint_{\mathbb{R}^3 \times \mathbb{R}^3} f(x, \xi, 0) \lVert x \rVert^2 \, dx \, d\xi$ of the
3D Gaussian kinetic witness. -/
theorem integral_gaussianKineticProfile_zero_mul_fst_norm_sq_pos :
    0 < ∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
      gaussianKineticProfile p.1 p.2 0 * ‖p.1‖ ^ 2 := by
  have heq : (∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
      gaussianKineticProfile p.1 p.2 0 * ‖p.1‖ ^ 2) =
      (∫ x : EuclideanSpace ℝ (Fin 3), Real.exp (-‖x‖ ^ 2) * ‖x‖ ^ 2) *
        (∫ ξ : EuclideanSpace ℝ (Fin 3), Real.exp (-‖ξ‖ ^ 2)) := by
    rw [Measure.volume_eq_prod, ← integral_prod_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    simp only [gaussianKineticProfile_apply, zero_smul, sub_zero]
    rw [sub_eq_add_neg, Real.exp_add]
    ring
  rw [heq]
  exact mul_pos integral_exp_neg_norm_sq_mul_norm_sq_three_pos integral_exp_neg_norm_sq_three_pos

end GaussianKineticWitness

end Papers.arxiv_2109_05004
