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

public import Papers.arxiv_2101_03446.GibbsMeasure

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# `C^2` Position-Gibbs Gradient Moments via Coordinate Integration by Parts

Proves the `L^2` and `L^4` gradient moment estimates (`eq:global_fx_bound_1`,
`eq:global_fx_bound_2`) for `C^2` strongly convex potentials `HasULDBounds m M f` under the
stationary position Gibbs measure `posGibbs f`:
* `integrable_rpow_grad_mul_exp_neg_posGibbs`: integrability of `‖∇f‖^k exp(-f)` against
  Lebesgue volume on `Euc d` for any `HasC1ULDBounds m M f` and `k ≥ 0`.
* `integral_grad_sq_posGibbs_of_hasULDBounds`: `∫ ‖∇f‖² ∂(posGibbs f) ≤ M * d`.
* `integral_grad_norm_four_posGibbs_of_hasULDBounds`: `∫ ‖∇f‖⁴ ∂(posGibbs f) ≤ 3 * M² * d²`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped InnerProductSpace ENNReal NNReal Real Topology

namespace Papers.arxiv_2101_03446

section C2GradientMoments

lemma integrable_rpow_grad_mul_exp_neg_posGibbs {d : ℕ} {m M k : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) (hk : 0 ≤ k) :
    Integrable (fun x : Euc d ↦ ‖gradient f x‖ ^ k * Real.exp (-f x)) volume := by
  let a : ℝ := ‖gradient f 0‖
  let C₀ := f 0 - ‖gradient f 0‖ ^ 2 / m
  have ha : 0 ≤ a := norm_nonneg _
  have hM : 0 ≤ M := hf.hM
  have hcont_g : Continuous (gradient f) := hf.lipschitzWith_gradient.continuous
  have hmeas : AEStronglyMeasurable
      (fun x : Euc d ↦ ‖gradient f x‖ ^ k * Real.exp (-f x)) volume :=
    ((hcont_g.norm.rpow_const fun _ ↦ Or.inr hk).mul
      (Real.continuous_exp.comp hf.contDiff.continuous.neg)).aestronglyMeasurable
  have hdom_int : Integrable (fun x : Euc d ↦
      (2 ^ k * Real.exp (-C₀)) *
        (a ^ k * Real.exp (-(m / 4) * ‖x‖ ^ 2) +
          M ^ k * (‖x‖ ^ k * Real.exp (-(m / 4) * ‖x‖ ^ 2)))) volume := by
    have hm4 : 0 < m / 4 := by linarith [hf.hm]
    have h0 : Integrable (fun x : Euc d ↦ Real.exp (-(m / 4) * ‖x‖ ^ 2)) volume := by
      simpa using integrable_rpow_norm_mul_exp_neg_sq (d := d) hm4 le_rfl
    refine ((h0.const_mul _).add
      ((integrable_rpow_norm_mul_exp_neg_sq hm4 hk).const_mul _)).const_mul _
  refine Integrable.mono' hdom_int hmeas (.of_forall fun x ↦ ?_)
  have hgrad := hf.norm_gradient_le_linear x
  have hpow : ‖gradient f x‖ ^ k ≤ 2 ^ k * (a ^ k + M ^ k * ‖x‖ ^ k) := by
    have hmax : a + M * ‖x‖ ≤ 2 * max a (M * ‖x‖) := by
      linarith [le_max_left a (M * ‖x‖), le_max_right a (M * ‖x‖)]
    calc ‖gradient f x‖ ^ k ≤ (a + M * ‖x‖) ^ k :=
          Real.rpow_le_rpow (norm_nonneg _) hgrad hk
      _ ≤ (2 * max a (M * ‖x‖)) ^ k :=
          Real.rpow_le_rpow (by positivity) hmax hk
      _ = 2 ^ k * (max a (M * ‖x‖)) ^ k :=
          Real.mul_rpow zero_le_two (le_max_of_le_left ha)
      _ ≤ 2 ^ k * (a ^ k + (M * ‖x‖) ^ k) := by
          gcongr
          rcases le_total a (M * ‖x‖) with h | h
          · rw [max_eq_right h]
            exact le_add_of_nonneg_left (Real.rpow_nonneg ha _)
          · rw [max_eq_left h]
            exact le_add_of_nonneg_right (Real.rpow_nonneg (mul_nonneg hM (norm_nonneg _)) _)
      _ = 2 ^ k * (a ^ k + M ^ k * ‖x‖ ^ k) := by
          rw [Real.mul_rpow hM (norm_nonneg x)]
  have hexp : Real.exp (-f x) ≤ Real.exp (-C₀) * Real.exp (-(m / 4) * ‖x‖ ^ 2) := by
    calc Real.exp (-f x) ≤ Real.exp (-((m / 4) * ‖x‖ ^ 2 + C₀)) :=
          Real.exp_le_exp.mpr (by linarith [hf.quad_lower_bound x])
      _ = Real.exp (-C₀) * Real.exp (-(m / 4) * ‖x‖ ^ 2) := by
          rw [neg_add, Real.exp_add, neg_mul, mul_comm]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (Real.exp_pos _).le)]
  calc ‖gradient f x‖ ^ k * Real.exp (-f x)
      ≤ (2 ^ k * (a ^ k + M ^ k * ‖x‖ ^ k)) *
          (Real.exp (-C₀) * Real.exp (-(m / 4) * ‖x‖ ^ 2)) :=
        mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)
    _ = (2 ^ k * Real.exp (-C₀)) *
          (a ^ k * Real.exp (-(m / 4) * ‖x‖ ^ 2) +
            M ^ k * (‖x‖ ^ k * Real.exp (-(m / 4) * ‖x‖ ^ 2))) := by ring

private lemma integrable_abs_pow_mul_exp_neg_sq {c : ℝ} (hc : 0 < c) (j : ℕ) :
    Integrable (fun t : ℝ ↦ |t| ^ (j : ℝ) * Real.exp (-c * t ^ 2)) volume := by
  have he := integrable_rpow_norm_mul_exp_neg_sq (d := 1) hc (Nat.cast_nonneg j)
  let e : ℝ ≃ᵐ Euc 1 :=
    (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
  have hmp1 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
      volume (Measure.pi fun _ : Fin 1 ↦ volume) :=
    (volume_preserving_funUnique (Fin 1) ℝ).symm
  have hmp2 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
      (Measure.pi fun _ : Fin 1 ↦ volume) volume :=
    PiLp.volume_preserving_toLp (Fin 1)
  have hmp : MeasurePreserving e volume volume := hmp1.trans hmp2
  have hcomp := (hmp.integrable_comp_emb e.measurableEmbedding).mpr he
  refine hcomp.congr (.of_forall fun t ↦ ?_)
  dsimp only [Function.comp_def]
  have hnorm : ‖e t‖ = |t| := by
    have hsq : ‖e t‖ ^ 2 = t ^ 2 := by
      simpa [e] using PiLp.norm_sq_eq_of_L2 (fun _ : Fin 1 ↦ ℝ) (e t)
    exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg t)).mp (by simpa [sq_abs] using hsq)
  rw [hnorm, sq_abs]

private lemma inner_single_one {n : ℕ} (v : Euc n) (i : Fin n) :
    ⟪v, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = v i := by
  simp [EuclideanSpace.inner_single_right]

private lemma integral_1d_sq_and_pow_four_exp_neg {g g' g'' : ℝ → ℝ} {c m₀ M B : ℝ}
    (hc : 0 < c) (hM : 0 ≤ M)
    (hg' : ∀ t : ℝ, HasDerivAt g (g' t) t)
    (hg'' : ∀ t : ℝ, HasDerivAt g' (g'' t) t)
    (hg''_cont : Continuous g'')
    (hg_low : ∀ t : ℝ, c * t ^ 2 + B ≤ g t)
    (hg'_lin : ∀ t : ℝ, |g' t| ≤ m₀ + M * |t|)
    (hg''_bd : ∀ t : ℝ, |g'' t| ≤ M)
    (hg''_le : ∀ t : ℝ, g'' t ≤ M) :
    (∫ t : ℝ, g' t ^ 2 * Real.exp (-g t) ≤ M * ∫ t : ℝ, Real.exp (-g t)) ∧
    (∫ t : ℝ, g' t ^ 4 * Real.exp (-g t) ≤ 3 * M ^ 2 * ∫ t : ℝ, Real.exp (-g t)) := by
  have hm₀ : 0 ≤ m₀ := le_trans (abs_nonneg (g' 0)) (by simpa using hg'_lin 0)
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun t ↦ (hg' t).continuousAt
  have hg'_cont : Continuous g' := continuous_iff_continuousAt.mpr fun t ↦ (hg'' t).continuousAt
  have hint_exp_poly : ∀ k : ℕ,
      Integrable (fun t : ℝ ↦ (m₀ + M * |t|) ^ k * Real.exp (-g t)) volume := fun k ↦ by
    have hbd : ∀ t : ℝ, (m₀ + M * |t|) ^ k * Real.exp (-g t) ≤
        Real.exp (-B) * (∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℝ) * m₀ ^ (k - j) * M ^ j) *
            (|t| ^ (j : ℝ) * Real.exp (-c * t ^ 2))) := fun t ↦ by
      have hpow : (m₀ + M * |t|) ^ k =
          ∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℝ) * m₀ ^ (k - j) * M ^ j * |t| ^ (j : ℝ) := by
        rw [add_comm m₀ (M * |t|), add_pow]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_pow, Real.rpow_natCast]
        ring
      have hexp : Real.exp (-g t) ≤ Real.exp (-B) * Real.exp (-c * t ^ 2) := by
        calc Real.exp (-g t) ≤ Real.exp (-(c * t ^ 2 + B)) :=
              Real.exp_le_exp.mpr (by linarith [hg_low t])
          _ = Real.exp (-B) * Real.exp (-c * t ^ 2) := by
              rw [neg_add, Real.exp_add, neg_mul, mul_comm]
      calc (m₀ + M * |t|) ^ k * Real.exp (-g t)
          ≤ (m₀ + M * |t|) ^ k * (Real.exp (-B) * Real.exp (-c * t ^ 2)) :=
            mul_le_mul_of_nonneg_left hexp (pow_nonneg (by positivity) _)
        _ = Real.exp (-B) * ((m₀ + M * |t|) ^ k * Real.exp (-c * t ^ 2)) := by ring
        _ = Real.exp (-B) * (∑ j ∈ Finset.range (k + 1),
              ((k.choose j : ℝ) * m₀ ^ (k - j) * M ^ j) *
                (|t| ^ (j : ℝ) * Real.exp (-c * t ^ 2))) := by
            rw [hpow, Finset.sum_mul]
            refine congrArg (Real.exp (-B) * ·) (Finset.sum_congr rfl fun j _ ↦ by ring)
    have hsum_int : Integrable (fun t : ℝ ↦ Real.exp (-B) * (∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * m₀ ^ (k - j) * M ^ j) *
          (|t| ^ (j : ℝ) * Real.exp (-c * t ^ 2)))) volume := by
      refine (integrable_finsetSum _ fun j _ ↦ ?_).const_mul _
      exact (integrable_abs_pow_mul_exp_neg_sq hc j).const_mul _
    refine hsum_int.mono'
      (((continuous_const.add (continuous_const.mul continuous_abs)).pow k).mul
        (Real.continuous_exp.comp hg_cont.neg)).aestronglyMeasurable (.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (by positivity) _)
      (Real.exp_pos _).le)]
    exact hbd t
  have hint_g'k : ∀ k : ℕ, Integrable (fun t : ℝ ↦ g' t ^ k * Real.exp (-g t)) volume := fun k ↦ by
    refine (hint_exp_poly k).mono'
      ((hg'_cont.pow k).mul (Real.continuous_exp.comp hg_cont.neg)).aestronglyMeasurable
      (.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hg'_lin t) k)
      (Real.exp_pos _).le
  have hint_g''_k : ∀ k : ℕ,
      Integrable (fun t : ℝ ↦ g'' t * g' t ^ k * Real.exp (-g t)) volume := fun k ↦ by
    refine ((hint_exp_poly k).const_mul M).mono'
      ((hg''_cont.mul (hg'_cont.pow k)).mul
        (Real.continuous_exp.comp hg_cont.neg)).aestronglyMeasurable
      (.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _), mul_assoc]
    exact mul_le_mul (hg''_bd t) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (hg'_lin t) k) (Real.exp_pos _).le)
      (by positivity) hM
  have hibp1 : ∫ t : ℝ, g' t ^ 2 * Real.exp (-g t) = ∫ t : ℝ, g'' t * Real.exp (-g t) := by
    have huv' : Integrable (g' * fun t ↦ -g' t * Real.exp (-g t)) volume := by
      have heq : (g' * fun t ↦ -g' t * Real.exp (-g t)) =
          fun t ↦ -(g' t ^ 2 * Real.exp (-g t)) := by ext t; simp [pow_two]; ring
      rw [heq]
      exact (hint_g'k 2).neg
    have hu'v : Integrable (g'' * fun t ↦ Real.exp (-g t)) volume :=
      (hint_g''_k 0).congr (.of_forall fun t ↦ by simp [Pi.mul_apply])
    have huv : Integrable (g' * fun t ↦ Real.exp (-g t)) volume :=
      (hint_g'k 1).congr (.of_forall fun t ↦ by simp [Pi.mul_apply])
    have h := integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun t _ ↦ hg'' t) (fun t _ ↦ by
        simpa [mul_comm, mul_neg] using (hg' t).neg.exp)
      huv' hu'v huv
    have hl : (∫ t : ℝ, g' t * (-g' t * Real.exp (-g t))) =
        -(∫ t : ℝ, g' t ^ 2 * Real.exp (-g t)) := by
      rw [← integral_neg]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      ring
    linarith
  have hibp2 : ∫ t : ℝ, g' t ^ 4 * Real.exp (-g t) =
      3 * ∫ t : ℝ, g'' t * g' t ^ 2 * Real.exp (-g t) := by
    let v : ℝ → ℝ := fun t ↦ g' t ^ 2 * Real.exp (-g t)
    let v' : ℝ → ℝ := fun t ↦ (2 * g' t * g'' t - g' t ^ 3) * Real.exp (-g t)
    have hv : ∀ t : ℝ, HasDerivAt v (v' t) t := fun t ↦ by
      have h1 : HasDerivAt (fun s ↦ g' s ^ 2) (2 * g' t * g'' t) t := by
        convert (hg'' t).mul (hg'' t) using 1
        · ext s; simp [pow_two]
        · ring
      have h2 : HasDerivAt (fun s ↦ Real.exp (-g s)) (-g' t * Real.exp (-g t)) t := by
        simpa [mul_comm, mul_neg] using (hg' t).neg.exp
      convert h1.mul h2 using 1
      dsimp [v']
      ring
    have huv' : Integrable (g' * v') volume := by
      have heq : (g' * v') =
          fun t ↦ 2 * (g'' t * g' t ^ 2 * Real.exp (-g t)) - g' t ^ 4 * Real.exp (-g t) := by
        ext t
        simp [v']
        ring
      rw [heq]
      exact ((hint_g''_k 2).const_mul 2).sub (hint_g'k 4)
    have hu'v : Integrable (g'' * v) volume := by
      have heq : (g'' * v) = fun t ↦ g'' t * g' t ^ 2 * Real.exp (-g t) := by
        ext t; simp [v, mul_assoc]
      rw [heq]
      exact hint_g''_k 2
    have huv : Integrable (g' * v) volume := by
      have heq : (g' * v) = fun t ↦ g' t ^ 3 * Real.exp (-g t) := by
        ext t; simp [v]; ring
      rw [heq]
      exact hint_g'k 3
    have h := integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun t _ ↦ hg'' t) (fun t _ ↦ hv t) huv' hu'v huv
    have hl : (∫ t : ℝ, g' t * v' t) =
        2 * (∫ t : ℝ, g'' t * g' t ^ 2 * Real.exp (-g t)) -
          ∫ t : ℝ, g' t ^ 4 * Real.exp (-g t) := by
      have heq : (fun t ↦ g' t * v' t) =
          fun t ↦ 2 * (g'' t * g' t ^ 2 * Real.exp (-g t)) - g' t ^ 4 * Real.exp (-g t) := by
        ext t; simp [v']; ring
      rw [heq, integral_sub ((hint_g''_k 2).const_mul 2) (hint_g'k 4), integral_const_mul]
    have hr : (∫ t : ℝ, g'' t * v t) = ∫ t : ℝ, g'' t * g' t ^ 2 * Real.exp (-g t) := by
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      simp [v, mul_assoc]
    change ∫ x, g' x * v' x = -∫ x, g'' x * v x at h
    rw [hl, hr] at h
    linarith
  have h1 : ∫ t : ℝ, g' t ^ 2 * Real.exp (-g t) ≤ M * ∫ t : ℝ, Real.exp (-g t) := by
    rw [hibp1, ← integral_const_mul]
    refine integral_mono (by simpa using hint_g''_k 0) ((hint_g'k 0).const_mul M |>.congr
      (g := fun t ↦ M * Real.exp (-g t)) (.of_forall fun t ↦ by simp)) fun t ↦ ?_
    exact mul_le_mul_of_nonneg_right (hg''_le t) (Real.exp_pos _).le
  have h2 : ∫ t : ℝ, g' t ^ 4 * Real.exp (-g t) ≤ 3 * M ^ 2 * ∫ t : ℝ, Real.exp (-g t) := by
    have hstep : ∫ t : ℝ, g'' t * g' t ^ 2 * Real.exp (-g t) ≤
        M * ∫ t : ℝ, g' t ^ 2 * Real.exp (-g t) := by
      rw [← integral_const_mul]
      refine integral_mono (hint_g''_k 2) ((hint_g'k 2).const_mul M) fun t ↦ ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (hg''_le t)
        (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    rw [hibp2]
    calc 3 * ∫ t : ℝ, g'' t * g' t ^ 2 * Real.exp (-g t)
        ≤ 3 * (M * ∫ t : ℝ, g' t ^ 2 * Real.exp (-g t)) :=
          mul_le_mul_of_nonneg_left hstep (by norm_num)
      _ ≤ 3 * (M * (M * ∫ t : ℝ, Real.exp (-g t))) := by gcongr
      _ = 3 * M ^ 2 * ∫ t : ℝ, Real.exp (-g t) := by ring
  exact ⟨h1, h2⟩

private lemma integral_grad_coord_sq_and_pow_four_of_hasULDBounds {n : ℕ}
    {m M : ℝ} {f : Euc (n + 1) → ℝ} (hf : HasULDBounds m M f) (i : Fin (n + 1)) :
    (∫ x : Euc (n + 1), (gradient f x i) ^ 2 * Real.exp (-f x) ≤
      M * ∫ x : Euc (n + 1), Real.exp (-f x)) ∧
    (∫ x : Euc (n + 1), (gradient f x i) ^ 4 * Real.exp (-f x) ≤
      3 * M ^ 2 * ∫ x : Euc (n + 1), Real.exp (-f x)) := by
  let Ψ : Euc (n + 1) ≃ᵐ ℝ × (Fin n → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) i)
  have hΨ_mp : MeasurePreserving Ψ volume volume :=
    (PiLp.volume_preserving_ofLp (Fin (n + 1))).trans
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i)
  let eᵢ : Euc (n + 1) := EuclideanSpace.single i (1 : ℝ)
  have heᵢ_norm : ‖eᵢ‖ = 1 := by simp [eᵢ]
  have hslice_eq : ∀ (t : ℝ) (x₀ : Fin n → ℝ),
      Ψ.symm (t, x₀) = WithLp.toLp 2 (i.insertNth 0 x₀) + t • eᵢ := fun t x₀ ↦ by
    ext j
    simp only [Ψ, MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply,
      MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp,
      MeasurableEquiv.piFinSuccAbove_symm_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      eᵢ, EuclideanSpace.single]
    rw [PiLp.toLp_apply, Fin.insertNthEquiv_apply]
    by_cases hj : j = i
    · subst hj
      simp
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      simp [Fin.succAbove_ne]
  have hslice_1d : ∀ x₀ : Fin n → ℝ,
      (∫ t : ℝ, (gradient f (Ψ.symm (t, x₀)) i) ^ 2 * Real.exp (-f (Ψ.symm (t, x₀))) ≤
        M * ∫ t : ℝ, Real.exp (-f (Ψ.symm (t, x₀)))) ∧
      (∫ t : ℝ, (gradient f (Ψ.symm (t, x₀)) i) ^ 4 * Real.exp (-f (Ψ.symm (t, x₀))) ≤
        3 * M ^ 2 * ∫ t : ℝ, Real.exp (-f (Ψ.symm (t, x₀)))) := fun x₀ ↦ by
    let y₀ : Euc (n + 1) := WithLp.toLp 2 (i.insertNth 0 x₀)
    let g : ℝ → ℝ := fun t ↦ f (y₀ + t • eᵢ)
    let g' : ℝ → ℝ := fun t ↦ gradient f (y₀ + t • eᵢ) i
    let g'' : ℝ → ℝ := fun t ↦ ⟪hessianOperator f (y₀ + t • eᵢ) eᵢ, eᵢ⟫_ℝ
    have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ y₀ + s • eᵢ) eᵢ t := fun t ↦ by
      simpa using ((hasDerivAt_id t).smul_const eᵢ).const_add y₀
    have hg' : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
      have hfd := (hf.toHasC1ULDBounds.hasFDerivAt_gradient (y₀ + t • eᵢ)).comp_hasDerivAt t
        (hline t)
      rw [innerSL_apply_apply] at hfd
      have hinn : ⟪gradient f (y₀ + t • eᵢ), eᵢ⟫_ℝ = g' t := inner_single_one _ i
      rwa [hinn] at hfd
    have hg'' : ∀ t : ℝ, HasDerivAt g' (g'' t) t := fun t ↦ by
      have hgrad := (hf.hasFDerivAt_hessian (y₀ + t • eᵢ)).comp_hasDerivAt t (hline t)
      have hinn := hgrad.inner ℝ (hasDerivAt_const t eᵢ)
      have heq_fn : (fun s : ℝ ↦ ⟪(gradient f ∘ fun r ↦ y₀ + r • eᵢ) s, eᵢ⟫_ℝ) = g' := by
        ext s
        exact inner_single_one (gradient f (y₀ + s • eᵢ)) i
      rw [heq_fn] at hinn
      simpa [g''] using hinn
    have hg''_cont : Continuous g'' :=
      ((hf.continuous_hessianOperator.comp
        (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
        continuous_const).inner continuous_const
    have hy₀_orth : ⟪y₀, eᵢ⟫_ℝ = 0 := by
      simp [y₀, eᵢ, EuclideanSpace.inner_single_right]
    have hg_low : ∀ t : ℝ,
        (m / 4) * t ^ 2 + ((m / 4) * ‖y₀‖ ^ 2 + f 0 - ‖gradient f 0‖ ^ 2 / m) ≤ g t := fun t ↦ by
      have hnorm : ‖y₀ + t • eᵢ‖ ^ 2 = ‖y₀‖ ^ 2 + t ^ 2 := by
        rw [norm_add_sq_real, real_inner_smul_right, hy₀_orth, mul_zero, mul_zero, add_zero,
          norm_smul, heᵢ_norm, mul_one, Real.norm_eq_abs, sq_abs]
      have hlow := hf.toHasC1ULDBounds.quad_lower_bound (y₀ + t • eᵢ)
      rw [hnorm] at hlow
      linarith
    have hg'_lin : ∀ t : ℝ, |g' t| ≤ (‖gradient f 0‖ + M * ‖y₀‖) + M * |t| := fun t ↦ by
      have hcoord : |g' t| ≤ ‖gradient f (y₀ + t • eᵢ)‖ := by
        simpa [g', Real.norm_eq_abs] using
          PiLp.norm_apply_le (gradient f (y₀ + t • eᵢ)) i
      have hlin := hf.toHasC1ULDBounds.norm_gradient_le_linear (y₀ + t • eᵢ)
      have htri : ‖y₀ + t • eᵢ‖ ≤ ‖y₀‖ + |t| := by
        calc ‖y₀ + t • eᵢ‖ ≤ ‖y₀‖ + ‖t • eᵢ‖ := norm_add_le _ _
          _ = ‖y₀‖ + |t| := by rw [norm_smul, Real.norm_eq_abs, heᵢ_norm, mul_one]
      have hM : 0 ≤ M := hf.hM
      nlinarith
    have hg''_bd : ∀ t : ℝ, |g'' t| ≤ M := fun t ↦ by
      have hb := hf.inner_hessian_bounds (y₀ + t • eᵢ) eᵢ
      rw [heᵢ_norm, one_pow, mul_one, mul_one] at hb
      exact abs_le.mpr ⟨by linarith [hf.hm], hb.2⟩
    have hg''_le : ∀ t : ℝ, g'' t ≤ M := fun t ↦ (hg''_bd t) |> abs_le.mp |>.2
    have h1d := integral_1d_sq_and_pow_four_exp_neg (show 0 < m / 4 by linarith [hf.hm]) hf.hM
      hg' hg'' hg''_cont hg_low hg'_lin hg''_bd hg''_le
    have heq_f : ∀ t : ℝ, f (Ψ.symm (t, x₀)) = g t := fun t ↦ by rw [hslice_eq t x₀]
    have heq_g : ∀ t : ℝ, gradient f (Ψ.symm (t, x₀)) i = g' t := fun t ↦ by rw [hslice_eq t x₀]
    simpa [heq_f, heq_g] using h1d
  have hint_fn : ∀ k : ℕ,
      Integrable (fun p : ℝ × (Fin n → ℝ) ↦
        gradient f (Ψ.symm p) i ^ k * Real.exp (-f (Ψ.symm p))) volume := fun k ↦ by
    have heuc : Integrable (fun x : Euc (n + 1) ↦ gradient f x i ^ k * Real.exp (-f x)) volume := by
      have hcoord_cont : Continuous (fun x : Euc (n + 1) ↦ gradient f x i) :=
        (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) i).comp hf.continuous_gradient
      refine (integrable_rpow_grad_mul_exp_neg_posGibbs hf.toHasC1ULDBounds
        (Nat.cast_nonneg k)).mono'
        ((hcoord_cont.pow k).mul
          (Real.continuous_exp.comp hf.contDiff.continuous.neg)).aestronglyMeasurable
        (.of_forall fun x ↦ ?_)
      have hcoord : |gradient f x i| ≤ ‖gradient f x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient f x) i
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _), Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hcoord k)
        (Real.exp_pos _).le
    exact (hΨ_mp.symm.integrable_comp_emb Ψ.symm.measurableEmbedding).mpr heuc
  have heq_int : ∀ k : ℕ,
      ∫ x : Euc (n + 1), gradient f x i ^ k * Real.exp (-f x) =
        ∫ x₀ : Fin n → ℝ,
          ∫ t : ℝ, gradient f (Ψ.symm (t, x₀)) i ^ k * Real.exp (-f (Ψ.symm (t, x₀))) :=
    fun k ↦ by
      rw [← hΨ_mp.symm.integral_comp']
      exact integral_prod_symm _ (hint_fn k)
  have heq_0 : ∫ x : Euc (n + 1), Real.exp (-f x) =
      ∫ x₀ : Fin n → ℝ, ∫ t : ℝ, Real.exp (-f (Ψ.symm (t, x₀))) := by
    simpa using heq_int 0
  refine ⟨?_, ?_⟩
  · rw [heq_int 2, heq_0, ← integral_const_mul]
    refine integral_mono ((hint_fn 2).integral_prod_right)
      (((hint_fn 0).congr (g := fun p ↦ Real.exp (-f (Ψ.symm p)))
        (.of_forall fun _ ↦ by simp)).integral_prod_right.const_mul M)
      fun x₀ ↦ (hslice_1d x₀).1
  · rw [heq_int 4, heq_0, ← integral_const_mul]
    refine integral_mono ((hint_fn 4).integral_prod_right)
      (((hint_fn 0).congr (g := fun p ↦ Real.exp (-f (Ψ.symm p)))
        (.of_forall fun _ ↦ by simp)).integral_prod_right.const_mul (3 * M ^ 2))
      fun x₀ ↦ (hslice_1d x₀).2

/-- First `C^2` gradient moment bound (`eq:global_fx_bound_1`):
`∫ ‖∇f‖² ∂(posGibbs f) ≤ M * d`. -/
theorem integral_grad_sq_posGibbs_of_hasULDBounds {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasULDBounds m M f) :
    ∫ x : Euc d, ‖gradient f x‖ ^ 2 ∂(posGibbs f) ≤ M * (d : ℝ) := by
  rcases d with _ | n
  · have h0 : ∀ x : Euc 0, gradient f x = 0 := fun x ↦ Subsingleton.elim _ _
    simp [h0]
  let Z := gibbsPartition volume 1 f
  have hZ_pos : 0 < Z :=
    gibbsPartition_pos (by simpa using integrable_exp_neg_posGibbs hf.toHasC1ULDBounds)
  rw [posGibbs_def, integral_gibbsMeasure]
  simp_rw [one_mul, smul_eq_mul, div_mul_eq_mul_div, integral_div]
  rw [div_le_iff₀ hZ_pos]
  have hnorm_sum : (fun x : Euc (n + 1) ↦ Real.exp (-f x) * ‖gradient f x‖ ^ 2) =
      fun x : Euc (n + 1) ↦ ∑ i : Fin (n + 1), gradient f x i ^ 2 * Real.exp (-f x) := by
    ext x
    have h2 : ‖gradient f x‖ ^ 2 = ∑ i : Fin (n + 1), gradient f x i ^ 2 := by
      simpa using PiLp.norm_sq_eq_of_L2 (fun _ : Fin (n + 1) ↦ ℝ) (gradient f x)
    rw [h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hint_coord : ∀ i : Fin (n + 1),
      Integrable (fun x : Euc (n + 1) ↦ gradient f x i ^ 2 * Real.exp (-f x)) volume := fun i ↦ by
    have hcoord_cont : Continuous (fun x : Euc (n + 1) ↦ gradient f x i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) i).comp hf.continuous_gradient
    refine (integrable_rpow_grad_mul_exp_neg_posGibbs hf.toHasC1ULDBounds
      (by norm_num : (0 : ℝ) ≤ 2)).mono'
      ((hcoord_cont.pow 2).mul
        (Real.continuous_exp.comp hf.contDiff.continuous.neg)).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    have hcoord : |gradient f x i| ≤ ‖gradient f x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient f x) i
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hcoord 2)
      (Real.exp_pos _).le
  rw [hnorm_sum, integral_finsetSum _ fun i _ ↦ hint_coord i]
  have hsum_le : ∑ i : Fin (n + 1), ∫ x : Euc (n + 1), gradient f x i ^ 2 * Real.exp (-f x) ≤
      ∑ _i : Fin (n + 1), M * ∫ x : Euc (n + 1), Real.exp (-f x) :=
    Finset.sum_le_sum fun i _ ↦ (integral_grad_coord_sq_and_pow_four_of_hasULDBounds hf i).1
  simpa [Z, gibbsPartition_def, one_mul, Finset.sum_const, nsmul_eq_mul, mul_assoc, mul_comm,
    mul_left_comm] using hsum_le

/-- Second `C^2` gradient moment bound (`eq:global_fx_bound_2`):
`∫ ‖∇f‖⁴ ∂(posGibbs f) ≤ 3 * M² * d²`. -/
theorem integral_grad_norm_four_posGibbs_of_hasULDBounds {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasULDBounds m M f) :
    ∫ x : Euc d, ‖gradient f x‖ ^ 4 ∂(posGibbs f) ≤ 3 * M ^ 2 * (d : ℝ) ^ 2 := by
  rcases d with _ | n
  · have h0 : ∀ x : Euc 0, gradient f x = 0 := fun x ↦ Subsingleton.elim _ _
    simp [h0]
  let Z := gibbsPartition volume 1 f
  have hZ_pos : 0 < Z :=
    gibbsPartition_pos (by simpa using integrable_exp_neg_posGibbs hf.toHasC1ULDBounds)
  rw [posGibbs_def, integral_gibbsMeasure]
  simp_rw [one_mul, smul_eq_mul, div_mul_eq_mul_div, integral_div]
  rw [div_le_iff₀ hZ_pos]
  have hpt : ∀ x : Euc (n + 1), Real.exp (-f x) * ‖gradient f x‖ ^ 4 ≤
      ((n + 1 : ℕ) : ℝ) * ∑ i : Fin (n + 1), gradient f x i ^ 4 * Real.exp (-f x) := fun x ↦ by
    have h2 : ‖gradient f x‖ ^ 2 = ∑ i : Fin (n + 1), gradient f x i ^ 2 := by
      simpa using PiLp.norm_sq_eq_of_L2 (fun _ : Fin (n + 1) ↦ ℝ) (gradient f x)
    have hcs := norm_sum_rpow_le (fun i : Fin (n + 1) ↦ gradient f x i ^ 2) (p := 2) (by norm_num)
    have h4 : ‖gradient f x‖ ^ 4 ≤
        ((n + 1 : ℕ) : ℝ) * ∑ i : Fin (n + 1), gradient f x i ^ 4 := by
      have hsq : ‖∑ i : Fin (n + 1), gradient f x i ^ 2‖ ^ (2 : ℝ) = ‖gradient f x‖ ^ 4 := by
        rw [← h2, Real.norm_of_nonneg (sq_nonneg _), show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl,
          Real.rpow_natCast]
        ring
      have hsum : ∑ i : Fin (n + 1), ‖gradient f x i ^ 2‖ ^ (2 : ℝ) =
          ∑ i : Fin (n + 1), gradient f x i ^ 4 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.norm_of_nonneg (sq_nonneg _), show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl,
          Real.rpow_natCast]
        ring
      have hr : ((n + 1 : ℕ) : ℝ) ^ ((2 : ℝ) - 1) = ((n + 1 : ℕ) : ℝ) := by norm_num
      rw [hsq, hsum, hr] at hcs
      exact hcs
    calc Real.exp (-f x) * ‖gradient f x‖ ^ 4
        ≤ Real.exp (-f x) * (((n + 1 : ℕ) : ℝ) * ∑ i : Fin (n + 1), gradient f x i ^ 4) :=
          mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
      _ = ((n + 1 : ℕ) : ℝ) * ∑ i : Fin (n + 1), gradient f x i ^ 4 * Real.exp (-f x) := by
          rw [Finset.mul_sum]
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hint_lhs : Integrable (fun x : Euc (n + 1) ↦
      Real.exp (-f x) * ‖gradient f x‖ ^ 4) volume := by
    have h := integrable_rpow_grad_mul_exp_neg_posGibbs hf.toHasC1ULDBounds
      (by norm_num : (0 : ℝ) ≤ 4)
    refine h.congr (.of_forall fun x ↦ ?_)
    dsimp only
    rw [mul_comm, show (4 : ℝ) = ((4 : ℕ) : ℝ) from rfl, Real.rpow_natCast]
  have hint_coord : ∀ i : Fin (n + 1),
      Integrable (fun x : Euc (n + 1) ↦ gradient f x i ^ 4 * Real.exp (-f x)) volume := fun i ↦ by
    have hcoord_cont : Continuous (fun x : Euc (n + 1) ↦ gradient f x i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) i).comp hf.continuous_gradient
    refine (integrable_rpow_grad_mul_exp_neg_posGibbs hf.toHasC1ULDBounds
      (by norm_num : (0 : ℝ) ≤ 4)).mono'
      ((hcoord_cont.pow 4).mul
        (Real.continuous_exp.comp hf.contDiff.continuous.neg)).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    have hcoord : |gradient f x i| ≤ ‖gradient f x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient f x) i
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _),
      show (4 : ℝ) = ((4 : ℕ) : ℝ) from rfl, Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hcoord 4)
      (Real.exp_pos _).le
  have hint_rhs : Integrable (fun x : Euc (n + 1) ↦
      ((n + 1 : ℕ) : ℝ) * ∑ i : Fin (n + 1), gradient f x i ^ 4 * Real.exp (-f x)) volume :=
    (integrable_finsetSum _ fun i _ ↦ hint_coord i).const_mul _
  calc ∫ x : Euc (n + 1), Real.exp (-f x) * ‖gradient f x‖ ^ 4
      ≤ ∫ x : Euc (n + 1), ((n + 1 : ℕ) : ℝ) *
          ∑ i : Fin (n + 1), gradient f x i ^ 4 * Real.exp (-f x) :=
        integral_mono hint_lhs hint_rhs hpt
    _ = ((n + 1 : ℕ) : ℝ) * ∑ i : Fin (n + 1),
          ∫ x : Euc (n + 1), gradient f x i ^ 4 * Real.exp (-f x) := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_coord i]
    _ ≤ ((n + 1 : ℕ) : ℝ) * ∑ _i : Fin (n + 1),
          (3 * M ^ 2 * ∫ x : Euc (n + 1), Real.exp (-f x)) := by
        gcongr
        exact (integral_grad_coord_sq_and_pow_four_of_hasULDBounds hf _).2
    _ = 3 * M ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * Z := by
        simp [Z, gibbsPartition_def, one_mul, Finset.sum_const, nsmul_eq_mul]
        ring

end C2GradientMoments

end Papers.arxiv_2101_03446
