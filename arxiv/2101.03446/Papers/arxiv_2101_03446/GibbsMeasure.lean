module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Foster, Terry Lyons, Harald
   Oberhauser, "The shifted ODE method for underdamped Langevin MCMC", arXiv:2101.03446 (v2),
   https://arxiv.org/abs/2101.03446. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03446.BrownianBridges
public import PaperLib.Analysis.GibbsMeasuresAs.FreeEnergy
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Stationary Gibbs Measures, Tail Integrability, and `C^2` Gradient Moments

Defines the underdamped Langevin Hamiltonian `uldHamiltonian u f z = f x + (2 u)⁻¹ ‖v‖²` and the
Gibbs probability measures `posGibbs f`, `velGibbs d u`, and `uldGibbs u f` on `Euc d` and
`Euc2 d` via `MeasureTheory.gibbsMeasure`.

Main results:
* Quadratic coercivity and tail Gaussian integrability (`HasC1ULDBounds.quad_lower_bound`,
  `integrable_rpow_norm_mul_exp_neg_sq`, `integrable_rpow_norm_mul_exp_neg_uldHamiltonian`).
* Normalization (`isProbabilityMeasure_posGibbs`, `isProbabilityMeasure_velGibbs`,
  `isProbabilityMeasure_uldGibbs`), exact Gaussian identification
  `velGibbs_eq_multivariateGaussian`, product law `uldGibbs_eq_map_prod`, finite moments
  `memLp_init_of_hasLaw_uldGibbs`, and exact velocity `L_p` norm
  `lpNorm_vel_of_hasLaw_velGibbs` (`eq:global_v_bound`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped InnerProductSpace ENNReal NNReal Real Topology

namespace Papers.arxiv_2101_03446

section GibbsMeasures

/-- Underdamped Langevin Hamiltonian `H(x, v) = f(x) + (2 u)⁻¹ ‖v‖²` (`L206`, `L1753`). -/
noncomputable def uldHamiltonian {d : ℕ} (u : ℝ) (f : Euc d → ℝ) (z : Euc2 d) : ℝ :=
  f (z 0) + (2 * u)⁻¹ * ‖z 1‖ ^ 2

lemma uldHamiltonian_def {d : ℕ} (u : ℝ) (f : Euc d → ℝ) (z : Euc2 d) :
    uldHamiltonian u f z = f (z 0) + (2 * u)⁻¹ * ‖z 1‖ ^ 2 :=
  rfl

/-- Stationary position Gibbs measure `π_x(dx) ∝ exp(-f(x)) dx`. -/
noncomputable def posGibbs {d : ℕ} (f : Euc d → ℝ) : Measure (Euc d) :=
  MeasureTheory.gibbsMeasure volume 1 f

lemma posGibbs_def {d : ℕ} (f : Euc d → ℝ) :
    posGibbs f = MeasureTheory.gibbsMeasure volume 1 f :=
  rfl

/-- Stationary velocity Gibbs measure `π_v(dv) ∝ exp(-(2 u)⁻¹ ‖v‖²) dv`. -/
noncomputable def velGibbs (d : ℕ) (u : ℝ) : Measure (Euc d) :=
  MeasureTheory.gibbsMeasure volume 1 (fun v : Euc d ↦ (2 * u)⁻¹ * ‖v‖ ^ 2)

lemma velGibbs_def (d : ℕ) (u : ℝ) :
    velGibbs d u = MeasureTheory.gibbsMeasure volume 1 (fun v : Euc d ↦ (2 * u)⁻¹ * ‖v‖ ^ 2) :=
  rfl

/-- Joint stationary Gibbs measure `π(dx, dv) ∝ exp(-f(x) - (2 u)⁻¹ ‖v‖²) dx dv` on `Euc2 d`. -/
noncomputable def uldGibbs {d : ℕ} (u : ℝ) (f : Euc d → ℝ) : Measure (Euc2 d) :=
  MeasureTheory.gibbsMeasure volume 1 (uldHamiltonian u f)

lemma uldGibbs_def {d : ℕ} (u : ℝ) (f : Euc d → ℝ) :
    uldGibbs u f = MeasureTheory.gibbsMeasure volume 1 (uldHamiltonian u f) :=
  rfl

end GibbsMeasures

section CoercivityAndTails

lemma HasC1ULDBounds.norm_gradient_le_linear {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) (x : Euc d) :
    ‖gradient f x‖ ≤ ‖gradient f 0‖ + M * ‖x‖ := by
  have hsub := hf.norm_gradient_sub_le x 0
  rw [sub_zero] at hsub
  have htri : ‖gradient f x‖ ≤ ‖gradient f x - gradient f 0‖ + ‖gradient f 0‖ :=
    calc ‖gradient f x‖
        = ‖(gradient f x - gradient f 0) + gradient f 0‖ := by abel_nf
      _ ≤ ‖gradient f x - gradient f 0‖ + ‖gradient f 0‖ := norm_add_le _ _
  linarith

/-- Quadratic lower bound from `m`-strong convexity and `C^1` gradient:
`f 0 + ⟪∇f 0, x⟫ + (m / 2) ‖x‖² ≤ f x`. -/
lemma HasC1ULDBounds.quad_lower_bound_inner {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) (x : Euc d) :
    f 0 + ⟪gradient f 0, x⟫_ℝ + (m / 2) * ‖x‖ ^ 2 ≤ f x := by
  let g : ℝ → ℝ := fun t ↦ f (t • x)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g ⟪gradient f (t • x), x⟫_ℝ t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ s • x) x t := by
      simpa using (hasDerivAt_id t).smul_const x
    have hcomp := (hf.hasFDerivAt_gradient (t • x)).comp_hasDerivAt t hline
    rw [innerSL_apply_apply] at hcomp
    exact hcomp
  have hg'_cont : Continuous (fun t : ℝ ↦ ⟪gradient f (t • x), x⟫_ℝ) :=
    (hf.lipschitzWith_gradient.continuous.comp (continuous_id.smul continuous_const)).inner
      continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hg_deriv t) (hg'_cont.intervalIntegrable 0 1)
  have hdiff : f x - f 0 = ∫ t in (0 : ℝ)..1, ⟪gradient f (t • x), x⟫_ℝ := by
    simpa [g, one_smul, zero_smul] using hftc.symm
  have hmono : ∀ t ∈ Icc (0 : ℝ) 1,
      ⟪gradient f 0, x⟫_ℝ + m * t * ‖x‖ ^ 2 ≤ ⟪gradient f (t • x), x⟫_ℝ := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp
    have hsc := hf.mul_norm_sq_le_inner_grad_sub (t • x) 0
    rw [sub_zero, norm_smul, Real.norm_of_nonneg ht_pos.le, real_inner_smul_right] at hsc
    have hmul : t * (m * t * ‖x‖ ^ 2) ≤ t * ⟪gradient f (t • x) - gradient f 0, x⟫_ℝ := by
      calc t * (m * t * ‖x‖ ^ 2) = m * (t * ‖x‖) ^ 2 := by ring
        _ ≤ t * ⟪gradient f (t • x) - gradient f 0, x⟫_ℝ := hsc
    have hcancel := le_of_mul_le_mul_left hmul ht_pos
    rw [inner_sub_left] at hcancel
    linarith
  have hint_mono : ∫ t in (0 : ℝ)..1, (⟪gradient f 0, x⟫_ℝ + m * t * ‖x‖ ^ 2) ≤
      ∫ t in (0 : ℝ)..1, ⟪gradient f (t • x), x⟫_ℝ :=
    intervalIntegral.integral_mono_on zero_le_one
      (((continuous_const.add ((continuous_const.mul continuous_id).mul
        continuous_const))).intervalIntegrable 0 1)
      (hg'_cont.intervalIntegrable 0 1) hmono
  have hint_eval : ∫ t in (0 : ℝ)..1, (⟪gradient f 0, x⟫_ℝ + m * t * ‖x‖ ^ 2) =
      ⟪gradient f 0, x⟫_ℝ + (m / 2) * ‖x‖ ^ 2 := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ ⟪gradient f 0, x⟫_ℝ * s + (m / 2) * s ^ 2 * ‖x‖ ^ 2)
          (⟪gradient f 0, x⟫_ℝ + m * t * ‖x‖ ^ 2) t := fun t _ ↦ by
      have h1 := (hasDerivAt_id t).const_mul ⟪gradient f 0, x⟫_ℝ
      have h2 := ((hasDerivAt_pow 2 t).const_mul (m / 2)).mul_const (‖x‖ ^ 2)
      convert h1.add h2 using 1
      · ext s
        simp only [Pi.add_apply, id_eq]
      · ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.add ((continuous_const.mul continuous_id).mul
        continuous_const)).intervalIntegrable 0 1)]
    ring
  linarith [hdiff, hint_mono, hint_eval]

/-- Coercive quadratic lower bound `(m / 4) ‖x‖² + (f 0 - ‖∇f 0‖² / m) ≤ f x`. -/
lemma HasC1ULDBounds.quad_lower_bound {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) (x : Euc d) :
    (m / 4) * ‖x‖ ^ 2 + (f 0 - ‖gradient f 0‖ ^ 2 / m) ≤ f x := by
  have hm_pos : 0 < m := hf.hm
  have h1 := hf.quad_lower_bound_inner x
  have hcs : -⟪gradient f 0, x⟫_ℝ ≤ ‖gradient f 0‖ * ‖x‖ := by
    rw [← inner_neg_left]
    exact (real_inner_le_norm (-gradient f 0) x).trans_eq (by rw [norm_neg])
  have ham : ‖gradient f 0‖ * ‖x‖ ≤ ‖gradient f 0‖ ^ 2 / m + (m / 4) * ‖x‖ ^ 2 := by
    have hsq : 0 ≤ (‖gradient f 0‖ / √m - (√m / 2) * ‖x‖) ^ 2 := sq_nonneg _
    have hmul : (‖gradient f 0‖ / √m - (√m / 2) * ‖x‖) ^ 2 =
        ‖gradient f 0‖ ^ 2 / m - ‖gradient f 0‖ * ‖x‖ + (m / 4) * ‖x‖ ^ 2 := by
      have hsqrt_ne : √m ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
      field_simp [hsqrt_ne]
      rw [Real.sq_sqrt hm_pos.le]
      ring
    linarith
  linarith

/-- Quadratic upper bound `f x ≤ f 0 + ⟪∇f 0, x⟫ + (M / 2) ‖x‖²`. -/
lemma HasC1ULDBounds.quad_upper_bound {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) (x : Euc d) :
    f x ≤ f 0 + ⟪gradient f 0, x⟫_ℝ + (M / 2) * ‖x‖ ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ f (t • x)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g ⟪gradient f (t • x), x⟫_ℝ t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ s • x) x t := by
      simpa using (hasDerivAt_id t).smul_const x
    have hcomp := (hf.hasFDerivAt_gradient (t • x)).comp_hasDerivAt t hline
    rw [innerSL_apply_apply] at hcomp
    exact hcomp
  have hg'_cont : Continuous (fun t : ℝ ↦ ⟪gradient f (t • x), x⟫_ℝ) :=
    (hf.lipschitzWith_gradient.continuous.comp (continuous_id.smul continuous_const)).inner
      continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hg_deriv t) (hg'_cont.intervalIntegrable 0 1)
  have hdiff : f x - f 0 = ∫ t in (0 : ℝ)..1, ⟪gradient f (t • x), x⟫_ℝ := by
    simpa [g, one_smul, zero_smul] using hftc.symm
  have hle : ∀ t ∈ Icc (0 : ℝ) 1,
      ⟪gradient f (t • x), x⟫_ℝ ≤ ⟪gradient f 0, x⟫_ℝ + M * t * ‖x‖ ^ 2 := by
    intro t ht
    have h1 : ⟪gradient f (t • x) - gradient f 0, x⟫_ℝ ≤
        ‖gradient f (t • x) - gradient f 0‖ * ‖x‖ := real_inner_le_norm _ _
    have h2 := hf.norm_gradient_sub_le (t • x) 0
    rw [sub_zero, norm_smul, Real.norm_of_nonneg ht.1] at h2
    have h3 : ‖gradient f (t • x) - gradient f 0‖ * ‖x‖ ≤ M * t * ‖x‖ ^ 2 := by
      calc ‖gradient f (t • x) - gradient f 0‖ * ‖x‖
          ≤ (M * (t * ‖x‖)) * ‖x‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg x)
        _ = M * t * ‖x‖ ^ 2 := by ring
    rw [inner_sub_left] at h1
    linarith
  have hint_mono : ∫ t in (0 : ℝ)..1, ⟪gradient f (t • x), x⟫_ℝ ≤
      ∫ t in (0 : ℝ)..1, (⟪gradient f 0, x⟫_ℝ + M * t * ‖x‖ ^ 2) :=
    intervalIntegral.integral_mono_on zero_le_one (hg'_cont.intervalIntegrable 0 1)
      ((continuous_const.add ((continuous_const.mul continuous_id).mul
        continuous_const)).intervalIntegrable 0 1) hle
  have hint_eval : ∫ t in (0 : ℝ)..1, (⟪gradient f 0, x⟫_ℝ + M * t * ‖x‖ ^ 2) =
      ⟪gradient f 0, x⟫_ℝ + (M / 2) * ‖x‖ ^ 2 := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ ⟪gradient f 0, x⟫_ℝ * s + (M / 2) * s ^ 2 * ‖x‖ ^ 2)
          (⟪gradient f 0, x⟫_ℝ + M * t * ‖x‖ ^ 2) t := fun t _ ↦ by
      have h1 := (hasDerivAt_id t).const_mul ⟪gradient f 0, x⟫_ℝ
      have h2 := ((hasDerivAt_pow 2 t).const_mul (M / 2)).mul_const (‖x‖ ^ 2)
      convert h1.add h2 using 1
      · ext s
        simp only [Pi.add_apply, id_eq]
      · ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.add ((continuous_const.mul continuous_id).mul
        continuous_const)).intervalIntegrable 0 1)]
    ring
  linarith [hdiff, hint_mono, hint_eval]

private lemma integrable_exp_neg_mul_norm_sq {d : ℕ} {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : Euc d ↦ Real.exp (-c * ‖x‖ ^ 2)) volume := by
  have hpi : Integrable (fun x : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-c * (x i) ^ 2))
      (Measure.pi fun _ : Fin d ↦ volume) :=
    Integrable.fintype_prod (μ := fun _ : Fin d ↦ (volume : Measure ℝ))
      (fun _ ↦ integrable_exp_neg_mul_sq hc)
  have heq : (fun x : Fin d → ℝ ↦ Real.exp (-c * ‖WithLp.toLp 2 x‖ ^ 2)) =
      fun x : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-c * (x i) ^ 2) := by
    ext x
    have hnorm : ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 := by
      simpa using PiLp.norm_sq_eq_of_L2 (fun _ : Fin d ↦ ℝ) (WithLp.toLp 2 x)
    rw [hnorm, Finset.mul_sum, ← Real.exp_sum]
  have hvol : MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → Euc d)
      (Measure.pi fun _ : Fin d ↦ volume) volume :=
    PiLp.volume_preserving_toLp (Fin d)
  rw [← hvol.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  simp only [Function.comp_def] at heq ⊢
  rwa [heq]

private lemma rpow_mul_exp_neg_sq_bounded {c p : ℝ} (hc : 0 < c) (hp : 0 ≤ p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 ≤ r → r ^ p * Real.exp (-c * r ^ 2) ≤ K := by
  have hlo := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hc p).tendsto_zero_of_tendsto
    (Real.tendsto_exp_atBot.comp <|
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr one_half_pos))
  rw [Metric.tendsto_atTop] at hlo
  obtain ⟨R, hR⟩ := hlo 1 zero_lt_one
  let R' := max R 0
  have hcomp : IsCompact (Icc (0 : ℝ) R') := isCompact_Icc
  have hcont : ContinuousOn (fun r : ℝ ↦ r ^ p * Real.exp (-c * r ^ 2)) (Icc 0 R') :=
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp).mul
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).continuousOn)
  obtain ⟨K₀, hK₀⟩ := hcomp.bddAbove_image hcont
  refine ⟨max K₀ 1, le_trans zero_le_one (le_max_right _ _), fun r hr ↦ ?_⟩
  by_cases hle : r ≤ R'
  · exact (hK₀ ⟨r, ⟨hr, hle⟩, rfl⟩).trans (le_max_left _ _)
  · push Not at hle
    have hrR : R ≤ r := (le_max_left R 0).trans hle.le
    have hlt := hR r hrR
    rw [Real.dist_eq, sub_zero] at hlt
    exact ((le_abs_self _).trans hlt.le).trans (le_max_right _ _)

/-- For `c > 0` and `p ≥ 0`, `‖x‖^p * exp (-c ‖x‖²)` is Lebesgue integrable on `Euc d`. -/
theorem integrable_rpow_norm_mul_exp_neg_sq {d : ℕ} {c p : ℝ} (hc : 0 < c) (hp : 0 ≤ p) :
    Integrable (fun x : Euc d ↦ ‖x‖ ^ p * Real.exp (-c * ‖x‖ ^ 2)) volume := by
  obtain ⟨K, _, hK⟩ := rpow_mul_exp_neg_sq_bounded (show 0 < c / 2 by positivity) hp
  refine Integrable.mono'
    ((integrable_exp_neg_mul_norm_sq (show 0 < c / 2 by positivity)).const_mul K)
    ((continuous_norm.rpow_const fun _ ↦ Or.inr hp).mul
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_norm.pow 2)))).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  have hsplit : Real.exp (-c * ‖x‖ ^ 2) =
      Real.exp (-(c / 2) * ‖x‖ ^ 2) * Real.exp (-(c / 2) * ‖x‖ ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (Real.exp_pos _).le), hsplit, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hK ‖x‖ (norm_nonneg _)) (Real.exp_pos _).le

/-- Linear isometric identification `Euc2 d ≃ₗᵢ[ℝ] Euc (d + d)`. -/
noncomputable def euc2SumEquiv (d : ℕ) : Euc2 d ≃ₗᵢ[ℝ] Euc (d + d) where
  toFun z := WithLp.toLp 2 fun k ↦ Sum.elim (z 0) (z 1) (finSumFinEquiv.symm k)
  invFun w := vec2 (WithLp.toLp 2 fun i ↦ w (finSumFinEquiv (Sum.inl i)))
    (WithLp.toLp 2 fun j ↦ w (finSumFinEquiv (Sum.inr j)))
  left_inv z := by
    apply vec2_ext <;> ext i <;>
      simp only [vec2_zero, vec2_one, PiLp.toLp_apply, Equiv.symm_apply_apply, Sum.elim_inl,
        Sum.elim_inr]
  right_inv w := by
    ext k
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
    cases s <;>
      simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, vec2_zero, vec2_one]
  map_add' z₁ z₂ := by
    ext k
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
    cases s <;> simp only [PiLp.add_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  map_smul' c z := by
    ext k
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
    cases s <;> simp only [PiLp.smul_apply, smul_eq_mul, Equiv.symm_apply_apply, Sum.elim_inl,
      Sum.elim_inr, RingHom.id_apply]
  norm_map' z := by
    change ‖WithLp.toLp 2 fun k ↦ Sum.elim (z 0) (z 1) (finSumFinEquiv.symm k)‖ = ‖z‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have h1 : ‖WithLp.toLp 2 (fun k ↦ Sum.elim (z 0) (z 1) (finSumFinEquiv.symm k))‖ ^ 2 =
        ∑ k : Fin (d + d), Sum.elim (z 0) (z 1) (finSumFinEquiv.symm k) ^ 2 := by
      simpa using PiLp.norm_sq_eq_of_L2 (fun _ : Fin (d + d) ↦ ℝ)
        (WithLp.toLp 2 fun k ↦ Sum.elim (z 0) (z 1) (finSumFinEquiv.symm k))
    have hsum : ∑ k : Fin (d + d), Sum.elim (z 0) (z 1) (finSumFinEquiv.symm k) ^ 2 =
        ∑ i : Fin d, (z 0 i) ^ 2 + ∑ j : Fin d, (z 1 j) ^ 2 := by
      rw [finSumFinEquiv.symm.sum_comp (fun s ↦ Sum.elim (z 0) (z 1) s ^ 2), Fintype.sum_sum_type]
      simp
    have h0 : ‖z 0‖ ^ 2 = ∑ i : Fin d, (z 0 i) ^ 2 := by
      simpa using PiLp.norm_sq_eq_of_L2 (fun _ : Fin d ↦ ℝ) (z 0)
    have h1' : ‖z 1‖ ^ 2 = ∑ j : Fin d, (z 1 j) ^ 2 := by
      simpa using PiLp.norm_sq_eq_of_L2 (fun _ : Fin d ↦ ℝ) (z 1)
    have h2 : ‖z‖ ^ 2 = ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 := by
      simpa [Fin.sum_univ_two] using PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ Euc d) z
    rw [h1, hsum, ← h0, ← h1', ← h2]

@[simp]
lemma euc2SumEquiv_apply {d : ℕ} (z : Euc2 d) (k : Fin (d + d)) :
    euc2SumEquiv d z k = Sum.elim (z 0) (z 1) (finSumFinEquiv.symm k) :=
  rfl

@[simp]
lemma euc2SumEquiv_symm_zero {d : ℕ} (w : Euc (d + d)) (i : Fin d) :
    (euc2SumEquiv d).symm w 0 i = w (finSumFinEquiv (Sum.inl i)) :=
  rfl

@[simp]
lemma euc2SumEquiv_symm_one {d : ℕ} (w : Euc (d + d)) (j : Fin d) :
    (euc2SumEquiv d).symm w 1 j = w (finSumFinEquiv (Sum.inr j)) :=
  rfl

/-- Linear isometric identification `Euc2 d ≃ₗᵢ[ℝ] WithLp 2 (Euc d × Euc d)`. -/
noncomputable def euc2ProdEquiv (d : ℕ) : Euc2 d ≃ₗᵢ[ℝ] WithLp 2 (Euc d × Euc d) where
  toFun z := WithLp.toLp 2 (z 0, z 1)
  invFun p := vec2 p.ofLp.1 p.ofLp.2
  left_inv z := by apply vec2_ext <;> rfl
  right_inv p := by apply WithLp.ofLp_injective; ext <;> rfl
  map_add' z₁ z₂ := by apply WithLp.ofLp_injective; rfl
  map_smul' c z := by apply WithLp.ofLp_injective; rfl
  norm_map' z := by
    change ‖WithLp.toLp 2 (z 0, z 1)‖ = ‖z‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have h1 : ‖WithLp.toLp 2 (z 0, z 1)‖ ^ 2 = ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 := by
      simpa using WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (z 0, z 1))
    have h2 : ‖z‖ ^ 2 = ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 := by
      simpa [Fin.sum_univ_two] using PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ Euc d) z
    rw [h1, h2]

/-- Measurable volume-preserving equivalence `Euc2 d ≃ᵐ Euc d × Euc d`. -/
noncomputable def euc2MeasEquiv (d : ℕ) : Euc2 d ≃ᵐ (Euc d × Euc d) :=
  (euc2ProdEquiv d).toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (Euc d × Euc d)).symm

lemma volume_preserving_euc2MeasEquiv (d : ℕ) :
    MeasurePreserving (euc2MeasEquiv d) volume volume :=
  (euc2ProdEquiv d).measurePreserving.trans (WithLp.volume_preserving_ofLp (Euc d) (Euc d))

@[simp]
lemma euc2MeasEquiv_apply {d : ℕ} (z : Euc2 d) : euc2MeasEquiv d z = (z 0, z 1) := rfl

@[simp]
lemma euc2MeasEquiv_symm_apply {d : ℕ} (p : Euc d × Euc d) :
    (euc2MeasEquiv d).symm p = vec2 p.1 p.2 := rfl

/-- On `Euc2 d`, `‖z‖^p * exp (-c ‖z‖²)` is Lebesgue integrable for `c > 0` and `p ≥ 0`. -/
theorem integrable_rpow_norm_mul_exp_neg_sq_euc2 {d : ℕ} {c p : ℝ} (hc : 0 < c) (hp : 0 ≤ p) :
    Integrable (fun z : Euc2 d ↦ ‖z‖ ^ p * Real.exp (-c * ‖z‖ ^ 2)) volume := by
  have he := integrable_rpow_norm_mul_exp_neg_sq (d := d + d) hc hp
  have hmp : MeasurePreserving (euc2SumEquiv d) volume volume :=
    (euc2SumEquiv d).measurePreserving
  have hcomp := (hmp.integrable_comp_emb (euc2SumEquiv d).toMeasurableEquiv.measurableEmbedding
    (g := fun w : Euc (d + d) ↦ ‖w‖ ^ p * Real.exp (-c * ‖w‖ ^ 2))).mpr he
  refine hcomp.congr (.of_forall fun z ↦ ?_)
  dsimp only [Function.comp_def]
  simp [(euc2SumEquiv d).norm_map]

/-- On `Euc2 d`, `‖z‖^p * exp (-uldHamiltonian u f z)` is Lebesgue integrable whenever `u > 0`
and `HasC1ULDBounds m M f`. -/
theorem integrable_rpow_norm_mul_exp_neg_uldHamiltonian {d : ℕ} {m M u p : ℝ} {f : Euc d → ℝ}
    (hu : 0 < u) (hf : HasC1ULDBounds m M f) (hp : 0 ≤ p) :
    Integrable (fun z : Euc2 d ↦ ‖z‖ ^ p * Real.exp (-uldHamiltonian u f z)) volume := by
  let c : ℝ := min (m / 4) (2 * u)⁻¹
  have hc : 0 < c := lt_min (by linarith [hf.hm]) (inv_pos.mpr (mul_pos two_pos hu))
  let C₀ := f 0 - ‖gradient f 0‖ ^ 2 / m
  have hcont_f : Continuous f := hf.contDiff.continuous
  have hcont_H : Continuous (uldHamiltonian u f) := by
    unfold uldHamiltonian
    exact (hcont_f.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0)).add
      (continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 1).norm.pow 2))
  have hmeas : AEStronglyMeasurable
      (fun z : Euc2 d ↦ ‖z‖ ^ p * Real.exp (-uldHamiltonian u f z)) volume :=
    ((continuous_norm.rpow_const fun _ ↦ Or.inr hp).mul
      (Real.continuous_exp.comp hcont_H.neg)).aestronglyMeasurable
  refine Integrable.mono'
    ((integrable_rpow_norm_mul_exp_neg_sq_euc2 (d := d) hc hp).const_mul (Real.exp (-C₀)))
    hmeas (.of_forall fun z ↦ ?_)
  have hnorm : ‖z‖ ^ 2 = ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 := by
    simpa [Fin.sum_univ_two] using PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ Euc d) z
  have hH : c * ‖z‖ ^ 2 + C₀ ≤ uldHamiltonian u f z := by
    have hfz := hf.quad_lower_bound (z 0)
    have hc0 : c ≤ m / 4 := min_le_left _ _
    have hc1 : c ≤ (2 * u)⁻¹ := min_le_right _ _
    have h0 := mul_le_mul_of_nonneg_right hc0 (sq_nonneg ‖z 0‖)
    have h1 := mul_le_mul_of_nonneg_right hc1 (sq_nonneg ‖z 1‖)
    rw [uldHamiltonian_def, hnorm]
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (Real.exp_pos _).le)]
  calc ‖z‖ ^ p * Real.exp (-uldHamiltonian u f z)
      ≤ ‖z‖ ^ p * Real.exp (-(c * ‖z‖ ^ 2 + C₀)) := by gcongr
    _ = Real.exp (-C₀) * (‖z‖ ^ p * Real.exp (-c * ‖z‖ ^ 2)) := by
        rw [neg_add, Real.exp_add, neg_mul]
        ring

end CoercivityAndTails

section ProbabilityAndProductLaw

theorem integrable_exp_neg_posGibbs {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) :
    Integrable (fun x : Euc d ↦ Real.exp (-f x)) volume := by
  let C₀ := f 0 - ‖gradient f 0‖ ^ 2 / m
  refine Integrable.mono'
    ((integrable_exp_neg_mul_norm_sq (d := d) (show 0 < m / 4 by linarith [hf.hm])).const_mul
      (Real.exp (-C₀)))
    (Real.continuous_exp.comp hf.contDiff.continuous.neg).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h := hf.quad_lower_bound x
  calc Real.exp (-f x) ≤ Real.exp (-((m / 4) * ‖x‖ ^ 2 + C₀)) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (-C₀) * Real.exp (-(m / 4) * ‖x‖ ^ 2) := by
        rw [neg_add, Real.exp_add, neg_mul]
        ring

theorem integrable_exp_neg_velGibbs (d : ℕ) {u : ℝ} (hu : 0 < u) :
    Integrable (fun v : Euc d ↦ Real.exp (-((2 * u)⁻¹ * ‖v‖ ^ 2))) volume := by
  simpa [neg_mul] using integrable_exp_neg_mul_norm_sq (d := d) (inv_pos.mpr (mul_pos two_pos hu))

theorem integrable_exp_neg_uldHamiltonian {d : ℕ} {m M u : ℝ} {f : Euc d → ℝ}
    (hu : 0 < u) (hf : HasC1ULDBounds m M f) :
    Integrable (fun z : Euc2 d ↦ Real.exp (-uldHamiltonian u f z)) volume := by
  simpa using integrable_rpow_norm_mul_exp_neg_uldHamiltonian (d := d) hu hf le_rfl

private instance instNeZeroVolumeEuc (d : ℕ) : NeZero (volume : Measure (Euc d)) :=
  ⟨fun h ↦ (isOpen_univ.measure_pos (volume : Measure (Euc d)) Set.univ_nonempty).ne'
    (by simp [h])⟩

private instance instNeZeroVolumeEuc2 (d : ℕ) : NeZero (volume : Measure (Euc2 d)) :=
  ⟨fun h ↦ (isOpen_univ.measure_pos (volume : Measure (Euc2 d)) Set.univ_nonempty).ne'
    (by simp [h])⟩

theorem isProbabilityMeasure_posGibbs {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) : IsProbabilityMeasure (posGibbs f) :=
  MeasureTheory.isProbabilityMeasure_gibbsMeasure (by simpa using integrable_exp_neg_posGibbs hf)

theorem isProbabilityMeasure_velGibbs (d : ℕ) {u : ℝ} (hu : 0 < u) :
    IsProbabilityMeasure (velGibbs d u) :=
  MeasureTheory.isProbabilityMeasure_gibbsMeasure (by simpa using integrable_exp_neg_velGibbs d hu)

theorem isProbabilityMeasure_uldGibbs {d : ℕ} {m M u : ℝ} {f : Euc d → ℝ}
    (hu : 0 < u) (hf : HasC1ULDBounds m M f) :
    IsProbabilityMeasure (uldGibbs u f) :=
  MeasureTheory.isProbabilityMeasure_gibbsMeasure
    (by simpa using integrable_exp_neg_uldHamiltonian hu hf)

/-- The velocity Gibbs measure `velGibbs d u` equals the centered isotropic multivariate Gaussian
`N(0, u I_d)` (`Section 2.2`, `thm:global_bounds`). -/
theorem velGibbs_eq_multivariateGaussian (d : ℕ) {u : ℝ} (hu : 0 < u) :
    velGibbs d u = multivariateGaussian 0 (u • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  let S : Matrix (Fin d) (Fin d) ℝ := u • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hS_posDef : S.PosDef := by
    refine ⟨?_, fun {x} hx ↦ ?_⟩
    · ext i j
      simp [S, Matrix.one_apply, eq_comm]
    · have h1 := Matrix.PosDef.one.2 hx
      have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * S i j * xj) =
          u * (x.sum fun i xi ↦ x.sum fun j xj ↦
            star xi * (1 : Matrix (Fin d) (Fin d) ℝ) i j * xj) := by
        simp only [Finsupp.sum, S, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum]
      exact mul_pos hu h1
  have hS_inv : S⁻¹ = u⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    simp [S, hu.ne']
  have hpdf_eq : ∀ v : Euc d,
      TauCeti.Probability.multivariateGaussianPDF 0 S v =
        ENNReal.ofReal
          ((2 * π) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
            Real.exp (-((2 * u)⁻¹ * ‖v‖ ^ 2))) := fun v ↦ by
    rw [TauCeti.Probability.multivariateGaussianPDF_def,
      TauCeti.Probability.multivariateGaussianPDFReal_def]
    simp only [sub_zero, hS_inv]
    congr 2
    have hlin : (u⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin v = u⁻¹ • v := by
      ext i
      simp [Matrix.toEuclideanLin]
    rw [hlin, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring_nf
  let c : ℝ := (2 * π) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hc_pos : 0 < c := by
    have := hS_posDef.det_pos
    positivity
  have hint_vel := integrable_exp_neg_velGibbs d hu
  have hZ_pos : 0 < gibbsPartition volume 1 (fun v : Euc d ↦ (2 * u)⁻¹ * ‖v‖ ^ 2) :=
    gibbsPartition_pos (by simpa using hint_vel)
  have hmg_dens := TauCeti.Probability.multivariateGaussian_eq_withDensity hS_posDef (0 : Euc d)
  have h_univ : (1 : ℝ≥0∞) =
      ∫⁻ v : Euc d, ENNReal.ofReal (c * Real.exp (-((2 * u)⁻¹ * ‖v‖ ^ 2))) ∂volume := by
    calc (1 : ℝ≥0∞) = multivariateGaussian (0 : Euc d) S Set.univ := by simp
      _ = ∫⁻ v, TauCeti.Probability.multivariateGaussianPDF 0 S v ∂volume := by
          rw [hmg_dens, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      _ = ∫⁻ v, ENNReal.ofReal (c * Real.exp (-((2 * u)⁻¹ * ‖v‖ ^ 2))) ∂volume := by
          refine lintegral_congr_ae (.of_forall fun v ↦ ?_)
          exact hpdf_eq v
  have h_lint : ∫⁻ v : Euc d, ENNReal.ofReal (c * Real.exp (-((2 * u)⁻¹ * ‖v‖ ^ 2))) ∂volume =
      ENNReal.ofReal (c * gibbsPartition volume 1 (fun v : Euc d ↦ (2 * u)⁻¹ * ‖v‖ ^ 2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_vel.const_mul c)
      (.of_forall fun _ ↦ mul_nonneg hc_pos.le (Real.exp_pos _).le)]
    rw [integral_const_mul, gibbsPartition_def]
    simp_rw [one_mul]
  rw [h_lint] at h_univ
  have hc_prod : c * gibbsPartition volume 1 (fun v : Euc d ↦ (2 * u)⁻¹ * ‖v‖ ^ 2) = 1 := by
    have h := (congrArg ENNReal.toReal h_univ).symm
    rwa [ENNReal.toReal_one, ENNReal.toReal_ofReal (mul_nonneg hc_pos.le hZ_pos.le)] at h
  have hc_inv : c = (gibbsPartition volume 1 (fun v : Euc d ↦ (2 * u)⁻¹ * ‖v‖ ^ 2))⁻¹ :=
    eq_inv_of_mul_eq_one_left hc_prod
  refine Measure.ext fun s hs ↦ ?_
  rw [velGibbs_def, gibbsMeasure_apply' _ _ _ hs, hmg_dens, withDensity_apply _ hs]
  refine setLIntegral_congr_fun hs fun v _ ↦ ?_
  rw [hpdf_eq v]
  congr 1
  change Real.exp (-(1 * ((2 * u)⁻¹ * ‖v‖ ^ 2))) /
      gibbsPartition volume 1 (fun v : Euc d ↦ (2 * u)⁻¹ * ‖v‖ ^ 2) =
    c * Real.exp (-((2 * u)⁻¹ * ‖v‖ ^ 2))
  rw [hc_inv, one_mul, div_eq_inv_mul, mul_comm]

/-- The joint Gibbs measure `uldGibbs u f` is the pushforward of the product
`posGibbs f × velGibbs d u` under `(x, v) ↦ vec2 x v` (`Section 2.2`). -/
theorem uldGibbs_eq_map_prod {d : ℕ} {m M u : ℝ} {f : Euc d → ℝ}
    (hu : 0 < u) (hf : HasC1ULDBounds m M f) :
    uldGibbs u f =
      ((posGibbs f).prod (velGibbs d u)).map (fun p : Euc d × Euc d ↦ vec2 p.1 p.2) := by
  have hint_pos := integrable_exp_neg_posGibbs hf
  have hint_vel := integrable_exp_neg_velGibbs d hu
  let Zp := gibbsPartition volume 1 f
  let Zv := gibbsPartition volume 1 (fun v : Euc d ↦ (2 * u)⁻¹ * ‖v‖ ^ 2)
  let Zu := gibbsPartition volume 1 (uldHamiltonian u f)
  have hZp_pos : 0 < Zp := gibbsPartition_pos (by simpa using hint_pos)
  have hZv_pos : 0 < Zv := gibbsPartition_pos (by simpa using hint_vel)
  have hZu_eq : Zu = Zp * Zv := by
    have hmp := (volume_preserving_euc2MeasEquiv d).symm
    have h1 : Zu = ∫ p : Euc d × Euc d,
        Real.exp (-f p.1) * Real.exp (-((2 * u)⁻¹ * ‖p.2‖ ^ 2)) ∂(volume.prod volume) := by
      rw [show Zu = ∫ z : Euc2 d, Real.exp (-uldHamiltonian u f z) ∂volume by
        simp [Zu, gibbsPartition_def, one_mul]]
      rw [← hmp.integral_comp']
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      dsimp only [Function.comp_def]
      rw [euc2MeasEquiv_symm_apply, uldHamiltonian_def, vec2_zero, vec2_one, neg_add, Real.exp_add]
    have h2 : ∫ p : Euc d × Euc d, Real.exp (-f p.1) *
        Real.exp (-((2 * u)⁻¹ * ‖p.2‖ ^ 2)) ∂(volume.prod volume) = Zp * Zv := by
      rw [integral_prod_mul (f := fun x : Euc d ↦ Real.exp (-f x))
        (g := fun v : Euc d ↦ Real.exp (-((2 * u)⁻¹ * ‖v‖ ^ 2)))]
      simp [Zp, Zv, gibbsPartition_def, one_mul]
    exact h1.trans h2
  have : IsProbabilityMeasure (posGibbs f) := isProbabilityMeasure_posGibbs hf
  have : IsProbabilityMeasure (velGibbs d u) := isProbabilityMeasure_velGibbs d hu
  have : SFinite (velGibbs d u) := inferInstance
  have : SFinite (posGibbs f) := inferInstance
  refine Measure.ext fun s hs ↦ ?_
  let gmap : Euc d × Euc d → Euc2 d := fun p ↦ vec2 p.1 p.2
  have hgmap : Measurable gmap := measurable_vec2
  rw [uldGibbs_def, gibbsMeasure_apply' _ _ _ hs, Measure.map_apply hgmap hs]
  have hmp := volume_preserving_euc2MeasEquiv d
  rw [← lintegral_indicator_one (hgmap hs), lintegral_prod]
  swap
  · exact (measurable_one.indicator (hgmap hs)).aemeasurable
  simp_rw [velGibbs_def, lintegral_gibbsMeasure, posGibbs_def, lintegral_gibbsMeasure]
  have hswap : ∀ x : Euc d,
      ENNReal.ofReal (Real.exp (-(1 * f x)) / Zp) *
        ∫⁻ v : Euc d, ENNReal.ofReal (Real.exp (-(1 * ((2 * u)⁻¹ * ‖v‖ ^ 2))) / Zv) *
          (gmap ⁻¹' s).indicator 1 (x, v) ∂volume =
      ∫⁻ v : Euc d,
        (gmap ⁻¹' s).indicator
          (fun p : Euc d × Euc d ↦
            ENNReal.ofReal (Real.exp (-uldHamiltonian u f (gmap p)) / (Zp * Zv))) (x, v) ∂volume :=
    fun x ↦ by
      rw [← lintegral_const_mul _ (by
        refine (ENNReal.measurable_ofReal.comp ?_).mul
          (measurable_one.indicator ((measurable_const.prodMk measurable_id) (hgmap hs)))
        fun_prop)]
      refine lintegral_congr_ae (.of_forall fun v ↦ ?_)
      dsimp only
      by_cases hv : gmap (x, v) ∈ s
      · simp only [Set.indicator_of_mem (show (x, v) ∈ gmap ⁻¹' s from hv), Pi.one_apply, mul_one]
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp only [gmap, uldHamiltonian_def, vec2_zero, vec2_one, one_mul, neg_add, Real.exp_add]
        field_simp [hZp_pos.ne', hZv_pos.ne']
      · have hnot : (x, v) ∉ gmap ⁻¹' s := hv
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hnot, mul_zero, mul_zero]
  have houter :
      ∫⁻ x : Euc d, ENNReal.ofReal (Real.exp (-(1 * f x)) / Zp) *
        ∫⁻ v : Euc d, ENNReal.ofReal (Real.exp (-(1 * ((2 * u)⁻¹ * ‖v‖ ^ 2))) / Zv) *
          (gmap ⁻¹' s).indicator 1 (x, v) ∂volume ∂volume =
      ∫⁻ x : Euc d, ∫⁻ v : Euc d,
        (gmap ⁻¹' s).indicator
          (fun p : Euc d × Euc d ↦
            ENNReal.ofReal (Real.exp (-uldHamiltonian u f (gmap p)) / (Zp * Zv)))
          (x, v) ∂volume ∂volume :=
    lintegral_congr_ae (.of_forall hswap)
  change _ =
      ∫⁻ x : Euc d, ENNReal.ofReal (Real.exp (-(1 * f x)) / Zp) *
        ∫⁻ v : Euc d, ENNReal.ofReal (Real.exp (-(1 * ((2 * u)⁻¹ * ‖v‖ ^ 2))) / Zv) *
          (gmap ⁻¹' s).indicator 1 (x, v) ∂volume ∂volume
  rw [houter]
  have hmeas_dens : Measurable (fun p : Euc d × Euc d ↦
      ENNReal.ofReal (Real.exp (-uldHamiltonian u f (gmap p)) / (Zp * Zv))) := by
    refine ENNReal.measurable_ofReal.comp ?_
    refine Continuous.measurable ?_
    unfold uldHamiltonian
    exact ((Real.continuous_exp.comp
      ((hf.contDiff.continuous.comp (PiLp.continuous_apply 2 _ 0)).add
        (continuous_const.mul ((PiLp.continuous_apply 2 _ 1).norm.pow 2))).neg).div_const
        (Zp * Zv)).comp continuous_vec2
  rw [← lintegral_prod _ ((hmeas_dens.indicator (hgmap hs)).aemeasurable)]
  have hcomp :
      ∫⁻ z : Euc d × Euc d,
        (gmap ⁻¹' s).indicator
          (fun p : Euc d × Euc d ↦
            ENNReal.ofReal (Real.exp (-uldHamiltonian u f (gmap p)) / (Zp * Zv))) z
          ∂(volume.prod volume) =
      ∫⁻ z : Euc2 d,
        s.indicator
          (fun w : Euc2 d ↦ ENNReal.ofReal (Real.exp (-uldHamiltonian u f w) / (Zp * Zv))) z
          ∂volume := by
    have he := hmp.symm.lintegral_comp_emb (euc2MeasEquiv d).symm.measurableEmbedding
      (s.indicator fun w : Euc2 d ↦
        ENNReal.ofReal (Real.exp (-uldHamiltonian u f w) / (Zp * Zv)))
    refine (Eq.trans ?_ he)
    refine lintegral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only [Function.comp_def]
    rw [euc2MeasEquiv_symm_apply]
    by_cases hp : gmap p ∈ s
    · simp [gmap, hp]
    · simp [gmap, hp]
  rw [hcomp, lintegral_indicator hs]
  refine setLIntegral_congr_fun hs fun z _ ↦ ?_
  simp [one_mul, hZu_eq, Zu]

/-- Every finite moment `p ≠ ⊤` of an initial sample `Z₀ ~ uldGibbs u f` is finite (`L_p`). -/
theorem memLp_init_of_hasLaw_uldGibbs {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m M u : ℝ} {f : Euc d → ℝ} (hu : 0 < u) (hf : HasC1ULDBounds m M f)
    {Z₀ : Ω → Euc2 d} (hZ₀ : HasLaw Z₀ (uldGibbs u f) P) {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    MemLp Z₀ p P ∧ MemLp (fun ω ↦ Z₀ ω 0) p P ∧ MemLp (fun ω ↦ Z₀ ω 1) p P := by
  have : IsProbabilityMeasure (uldGibbs u f) := isProbabilityMeasure_uldGibbs hu hf
  have hZ₀_mem : MemLp Z₀ p P := by
    by_cases hp0 : p = 0
    · subst hp0
      exact memLp_zero_iff_aestronglyMeasurable.mpr hZ₀.aemeasurable.aestronglyMeasurable
    have hq_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
    have hint_gibbs : Integrable (fun z : Euc2 d ↦ ‖z‖ ^ p.toReal) (uldGibbs u f) := by
      rw [uldGibbs_def,
        integrable_gibbsMeasure_iff (by simpa using integrable_exp_neg_uldHamiltonian hu hf)]
      refine (integrable_rpow_norm_mul_exp_neg_uldHamiltonian hu hf hq_pos.le).congr
        (.of_forall fun z ↦ ?_)
      simp [one_mul, smul_eq_mul, mul_comm]
    have hint_P : Integrable (fun ω ↦ ‖Z₀ ω‖ ^ p.toReal) P := by
      have hm : AEStronglyMeasurable (fun z : Euc2 d ↦ ‖z‖ ^ p.toReal) (P.map Z₀) :=
        (continuous_norm.rpow_const fun _ ↦ Or.inr hq_pos.le).aestronglyMeasurable
      have hint_map : Integrable (fun z : Euc2 d ↦ ‖z‖ ^ p.toReal) (P.map Z₀) := by
        rwa [hZ₀.map_eq]
      exact (integrable_map_measure hm hZ₀.aemeasurable).mp hint_map
    have hm_en : MemLp Z₀ (ENNReal.ofReal p.toReal) P :=
      memLp_iff_lpNorm_lt_top hq_pos hZ₀.aemeasurable.aestronglyMeasurable hint_P
    simpa [ENNReal.ofReal_toReal hp] using hm_en
  have h0 : MemLp (fun ω ↦ Z₀ ω 0) p P :=
    hZ₀_mem.mono
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0).measurable.comp_aemeasurable
        hZ₀.aemeasurable |>.aestronglyMeasurable)
      (.of_forall fun ω ↦ norm_fst_le_vec2 (Z₀ ω))
  have h1 : MemLp (fun ω ↦ Z₀ ω 1) p P :=
    hZ₀_mem.mono
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 1).measurable.comp_aemeasurable
        hZ₀.aemeasurable |>.aestronglyMeasurable)
      (.of_forall fun ω ↦ norm_snd_le_vec2 (Z₀ ω))
  exact ⟨hZ₀_mem, h0, h1⟩

/-- Exact `L_p` norm of a stationary velocity sample (`eq:global_v_bound`, `thm:global_bounds`):
`‖v_0‖_{L_p} = C_{|v|}(p) √d = C(p) √u √d` for `p ∈ {2, 4, 8}`. -/
theorem lpNorm_vel_of_hasLaw_velGibbs {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u : ℝ} (hu : 0 < u) {V₀ : Ω → Euc d} (hV₀ : HasLaw V₀ (velGibbs d u) P)
    {p : ℕ} (hp : p = 2 ∨ p = 4 ∨ p = 8) :
    lpNorm P p V₀ = constCAbsV d p u * √(d : ℝ) := by
  have hmg : HasLaw V₀ (multivariateGaussian 0 (u • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
    refine ⟨hV₀.aemeasurable, ?_⟩
    rw [hV₀.map_eq, velGibbs_eq_multivariateGaussian d hu]
  have hnorm := lpNorm_multivariateGaussian_scale hu.le hmg hp
  rw [constCAbsV_def]
  linarith

lemma hasLaw_vel_of_hasLaw_uldGibbs {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m M u : ℝ} {f : Euc d → ℝ} (hu : 0 < u) (hf : HasC1ULDBounds m M f)
    {Z₀ : Ω → Euc2 d} (hZ₀ : HasLaw Z₀ (uldGibbs u f) P) :
    HasLaw (fun ω ↦ Z₀ ω 1) (velGibbs d u) P := by
  have : IsProbabilityMeasure (posGibbs f) := isProbabilityMeasure_posGibbs hf
  have : IsProbabilityMeasure (velGibbs d u) := isProbabilityMeasure_velGibbs d hu
  have hm_snd : Measurable (fun z : Euc2 d ↦ z 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 1).measurable
  refine ⟨hm_snd.comp_aemeasurable hZ₀.aemeasurable, ?_⟩
  change Measure.map ((fun z : Euc2 d ↦ z 1) ∘ Z₀) P = velGibbs d u
  rw [← AEMeasurable.map_map_of_aemeasurable hm_snd.aemeasurable hZ₀.aemeasurable,
    hZ₀.map_eq, uldGibbs_eq_map_prod hu hf,
    Measure.map_map hm_snd measurable_vec2]
  have hcomp : ((fun z : Euc2 d ↦ z 1) ∘ fun p : Euc d × Euc d ↦ vec2 p.1 p.2) = Prod.snd := rfl
  rw [hcomp, Measure.map_snd_prod, measure_univ, one_smul]

end ProbabilityAndProductLaw

end Papers.arxiv_2101_03446

