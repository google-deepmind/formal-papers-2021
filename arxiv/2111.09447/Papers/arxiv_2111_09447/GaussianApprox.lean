module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia L. Oliveira, Jing Lei, Ryan J.
   Tibshirani, "Unbiased Risk Estimation in the Normal Means Problem via Coupled Bootstrap
   Techniques", arXiv:2111.09447v1, https://arxiv.org/abs/2111.09447. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09447.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Papers.arxiv_2111_09447.SURE
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Covering.DensityTheorem
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Gaussian Kernel Approximate Identity and Lebesgue-Point Convergence

Rescaled multivariate Gaussian approximate identity `stdGaussianKernel`, Lebesgue-point almost-
everywhere convolution convergence under Gaussian-weighted $L^1$ integrability, lower-variance
density domination, and normal-means noise-perturbation convergence, formalized under standard
Lean axioms.

## Main declarations

- `stdGaussianKernel`, `stdGaussianKernel_eq_exp`, `stdGaussianKernel_eq_pdf`,
  `stdGaussianKernel_pos`, `continuous_stdGaussianKernel`
- `ae_tendsto_stdGaussianKernel_conv`, `integrable_normalMeansLaw_of_var_lt`,
  `normalMeansLaw_eq_volume_withDensity`, `volume_absolutelyContinuous_normalMeansLaw`,
  `volume_absolutelyContinuous_elevatedNormalLaw`, `hasLaw_add_sqrt_smul_normalMeans`,
  `ae_tendsto_integral_add_sqrt_smul`

## Source correspondence

- `arXiv:2111.09447v3` (`paper_revised_toarxiv.tex`): Appendix C.2.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Set TopologicalSpace WithLp Metric
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2111_09447

private lemma isotropicGaussianPDFReal_eq {n : ℕ} (θ : Euc n) {c : ℝ} (hc : 0 < c) (y : Euc n) :
    TauCeti.Probability.multivariateGaussianPDFReal θ (c • (1 : Matrix (Fin n) (Fin n) ℝ)) y =
      (2 * Real.pi * c) ^ (-(n : ℝ) / 2) * Real.exp (-‖y - θ‖ ^ 2 / (2 * c)) := by
  have hinv : (c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) :=
    Matrix.inv_eq_left_inv (by rw [smul_mul_smul_comm, one_mul, inv_mul_cancel₀ hc.ne', one_smul])
  have hone (v : Euc n) : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v = v := by
    ext i; simp [Matrix.toEuclideanLin]
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [Fintype.card_fin, Matrix.det_smul, Matrix.det_one, mul_one, hinv, map_smul,
    LinearMap.smul_apply, hone, inner_smul_right, real_inner_self_eq_norm_sq]
  have hpow : (2 * Real.pi) ^ (-(n : ℝ) / 2) * (c ^ n) ^ (-(1 : ℝ) / 2) =
      (2 * Real.pi * c) ^ (-(n : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity) hc.le, ← Real.rpow_natCast c n, ← Real.rpow_mul hc.le]
    congr 2; ring
  rw [hpow, show -(c⁻¹ * ‖y - θ‖ ^ 2) / 2 = -‖y - θ‖ ^ 2 / (2 * c) by field_simp [hc.ne']]


/-! ### 3. Gaussian-kernel Lebesgue-point convergence -/

/-- Rescaled standard multivariate Gaussian kernel $\phi_t(x) = t^{-n} \phi(x / t)$ on `Euc n`,
where $\phi$ is the standard $N(0, I_n)$ density. -/
def stdGaussianKernel (n : ℕ) (t : ℝ) (x : Euc n) : ℝ :=
  t ^ (-(n : ℝ)) *
    TauCeti.Probability.multivariateGaussianPDFReal 0 (1 : Matrix (Fin n) (Fin n) ℝ) (t⁻¹ • x)
theorem stdGaussianKernel_def (n : ℕ) (t : ℝ) : stdGaussianKernel n t = fun x ↦ t ^ (-(n : ℝ)) *
    TauCeti.Probability.multivariateGaussianPDFReal 0 (1 : Matrix (Fin n) (Fin n) ℝ)
      (t⁻¹ • x) := by rfl
@[simp, grind =] theorem stdGaussianKernel_apply (n : ℕ) (t : ℝ) (x : Euc n) :
    stdGaussianKernel n t x = t ^ (-(n : ℝ)) * TauCeti.Probability.multivariateGaussianPDFReal 0
      (1 : Matrix (Fin n) (Fin n) ℝ) (t⁻¹ • x) := by rfl

/-- Exponential formula for `stdGaussianKernel n t` when `0 < t`. -/
theorem stdGaussianKernel_eq_exp {n : ℕ} {t : ℝ} (ht : 0 < t) (u : Euc n) :
    stdGaussianKernel n t u =
      (2 * Real.pi) ^ (-(n : ℝ) / 2) * (t ^ n)⁻¹ * Real.exp (-‖u‖ ^ 2 / (2 * t ^ 2)) := by
  have h1 := isotropicGaussianPDFReal_eq (0 : Euc n) zero_lt_one (t⁻¹ • u)
  simp only [one_smul, mul_one, sub_zero, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht,
    mul_pow] at h1
  rw [stdGaussianKernel_apply, h1, Real.rpow_neg ht.le, Real.rpow_natCast,
    show -((t⁻¹) ^ 2 * ‖u‖ ^ 2) / 2 = -‖u‖ ^ 2 / (2 * t ^ 2) by field_simp [ht.ne']]; ring

/-- Equivalence between `stdGaussianKernel n t` and the `N(0, t² I_n)` density. -/
theorem stdGaussianKernel_eq_pdf {n : ℕ} {t : ℝ} (ht : 0 < t) (u : Euc n) :
    stdGaussianKernel n t u = TauCeti.Probability.multivariateGaussianPDFReal 0
      ((t ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) u := by
  rw [stdGaussianKernel_eq_exp ht u, isotropicGaussianPDFReal_eq 0 (sq_pos_of_pos ht) u, sub_zero,
    Real.mul_rpow (by positivity) (sq_nonneg t), ← Real.rpow_two t, ← Real.rpow_mul ht.le,
    show (2 : ℝ) * (-(n : ℝ) / 2) = -(n : ℝ) by ring, Real.rpow_neg ht.le, Real.rpow_natCast]

/-- Positivity of `stdGaussianKernel n t` for `0 < t`. -/
theorem stdGaussianKernel_pos {n : ℕ} {t : ℝ} (ht : 0 < t) (u : Euc n) :
    0 < stdGaussianKernel n t u := by rw [stdGaussianKernel_eq_exp ht u]; positivity

/-- Continuity of `stdGaussianKernel n t`. -/
theorem continuous_stdGaussianKernel {n : ℕ} (t : ℝ) :
    Continuous (stdGaussianKernel n t) := by
  rw [stdGaussianKernel_def]; simp only [TauCeti.Probability.multivariateGaussianPDFReal_def]
  fun_prop

private lemma integral_stdGaussianKernel {n : ℕ} {t : ℝ} (ht : 0 < t) :
    ∫ u : Euc n, stdGaussianKernel n t u ∂volume = 1 := by
  simp_rw [stdGaussianKernel_eq_pdf ht]
  have h := integral_normalMeansLaw_eq_volume (0 : Euc n) ht.ne' (fun _ ↦ (1 : ℝ))
  simp only [one_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] at h; exact h.symm

private lemma integrable_stdGaussianKernel {n : ℕ} {t : ℝ} (ht : 0 < t) :
    Integrable (stdGaussianKernel n t) volume :=
  ((integrable_normalMeansLaw_iff_volume (0 : Euc n) ht.ne' (fun _ ↦ (1 : ℝ))).mp
    (integrable_const 1)).congr (.of_forall fun _ ↦ by
      dsimp only; rw [one_mul, stdGaussianKernel_eq_pdf ht])

private lemma setIntegral_compl_closedBall_stdGaussianKernel_le {n : ℕ} {t δ : ℝ} (ht : 0 < t)
    (hδ : 0 < δ) : ∫ u in (closedBall (0 : Euc n) δ)ᶜ, stdGaussianKernel n t u ∂volume ≤
      (n : ℝ) * t ^ 2 / δ ^ 2 := by
  have hnorm_L2 : MemLp (fun u : Euc n ↦ u) 2 (normalMeansLaw 0 t) := IsGaussian.memLp_two_id
  have hsq_vol : Integrable (fun u : Euc n ↦ (‖u‖ ^ 2 / δ ^ 2) * stdGaussianKernel n t u)
      volume := ((integrable_normalMeansLaw_iff_volume (0 : Euc n) ht.ne'
    (fun u : Euc n ↦ ‖u‖ ^ 2 / δ ^ 2)).mp (hnorm_L2.norm.integrable_sq.div_const (δ ^ 2))).congr
    (.of_forall fun _ ↦ by dsimp only; rw [← stdGaussianKernel_eq_pdf ht])
  have hle1 := setIntegral_mono_on (integrable_stdGaussianKernel ht).integrableOn
    hsq_vol.integrableOn measurableSet_closedBall.compl fun u hu ↦ le_mul_of_one_le_left
      (stdGaussianKernel_pos ht u).le ((one_le_div (sq_pos_of_pos hδ)).mpr (by
        have : δ < ‖u‖ := not_le.mp fun hle ↦ hu (mem_closedBall_zero_iff.mpr hle); nlinarith))
  have h2 := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
    (normalMeansLaw (0 : Euc n) t) hnorm_L2 0
  rw [normalMeansLaw_def, integral_id_multivariateGaussian, sub_zero, norm_zero,
    zero_pow two_ne_zero, zero_add, TauCeti.Probability.covMatrix_multivariateGaussian 0
      (Matrix.PosSemidef.one.smul (sq_nonneg t))] at h2
  simp only [Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fin, sub_zero] at h2
  refine (hle1.trans (setIntegral_le_integral hsq_vol (.of_forall fun u ↦
    mul_nonneg (by positivity) (stdGaussianKernel_pos ht u).le))).trans_eq ?_
  calc ∫ x : Euc n, (‖x‖ ^ 2 / δ ^ 2) * stdGaussianKernel n t x ∂volume
    _ = ∫ x, ‖x‖ ^ 2 / δ ^ 2 ∂normalMeansLaw 0 t := (integral_congr_ae (.of_forall fun _ ↦ by
        rw [stdGaussianKernel_eq_pdf ht])).trans (integral_normalMeansLaw_eq_volume _ ht.ne' _).symm
    _ = (n : ℝ) * t ^ 2 / δ ^ 2 := by rw [integral_div, normalMeansLaw_def, h2, mul_comm (t ^ 2)]

private lemma stdGaussianKernel_le_mul_sub_of_gt {n : ℕ} (x u : Euc n) {β δ t : ℝ} (hβ : 0 < β)
    (hδ : 0 < δ) (ht0 : 0 < t) (htβ : t ≤ β / 2) (hu : δ < ‖u‖) : stdGaussianKernel n t u ≤
      ((β / t) ^ n * Real.exp (-δ ^ 2 / (4 * t ^ 2)) * Real.exp (‖x‖ ^ 2 / β ^ 2)) *
        stdGaussianKernel n β (x - u) := by
  rw [stdGaussianKernel_eq_exp ht0 u, stdGaussianKernel_eq_exp hβ (x - u)]
  have hpre : (2 * Real.pi) ^ (-(n : ℝ) / 2) * (t ^ n)⁻¹ =
      (β / t) ^ n * ((2 * Real.pi) ^ (-(n : ℝ) / 2) * (β ^ n)⁻¹) := by
    rw [div_pow]; field_simp [hβ.ne', ht0.ne']
  have hexp_le : Real.exp (-‖u‖ ^ 2 / (2 * t ^ 2)) ≤ Real.exp (-δ ^ 2 / (4 * t ^ 2)) *
      Real.exp (‖x‖ ^ 2 / β ^ 2) * Real.exp (-‖x - u‖ ^ 2 / (2 * β ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have ha : δ ^ 2 / (4 * t ^ 2) ≤ ‖u‖ ^ 2 / (4 * t ^ 2) :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have hb : ‖u‖ ^ 2 / β ^ 2 ≤ ‖u‖ ^ 2 / (4 * t ^ 2) := by
      simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left
        (inv_anti₀ (by positivity) (by nlinarith)) (sq_nonneg ‖u‖)
    have hsq : ‖x - u‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖u‖ ^ 2 := by
      have := norm_sub_le x u; nlinarith [norm_nonneg (x - u), sq_nonneg (‖x‖ - ‖u‖)]
    have hdiv := div_le_div_of_nonneg_right hsq (by positivity : 0 ≤ 2 * β ^ 2)
    have h1 : ‖u‖ ^ 2 / (4 * t ^ 2) + ‖u‖ ^ 2 / (4 * t ^ 2) = ‖u‖ ^ 2 / (2 * t ^ 2) := by ring
    have h2 : (2 * ‖x‖ ^ 2 + 2 * ‖u‖ ^ 2) / (2 * β ^ 2) = ‖x‖ ^ 2 / β ^ 2 + ‖u‖ ^ 2 / β ^ 2 := by
      ring
    simp only [neg_div]; linarith
  exact (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq (by rw [hpre]; ring)

private lemma integrableOn_mul_stdGaussianKernel {n : ℕ} {h : Euc n → ℝ}
    (hh_loc : LocallyIntegrable h volume) {s : Set (Euc n)} (hs : IsCompact s) {t : ℝ}
    (ht : 0 < t) : IntegrableOn (fun u ↦ h u * stdGaussianKernel n t u) s volume :=
  ((hh_loc.integrableOn_isCompact hs).bdd_mul
    (continuous_stdGaussianKernel t).aestronglyMeasurable.restrict
    (ae_restrict_of_forall_mem hs.isClosed.measurableSet fun u _ ↦ by
      rw [Real.norm_of_nonneg (stdGaussianKernel_pos ht u).le, stdGaussianKernel_eq_exp ht u]
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))))).congr
    (ae_restrict_of_forall_mem hs.isClosed.measurableSet fun _ _ ↦ mul_comm _ _)

private lemma integrableOn_closedBall_abs_mul_exp_bound {n : ℕ} {h : Euc n → ℝ} {δ η t : ℝ}
    (hδ : 0 < δ) (hη : 0 ≤ η) (ht : 0 < t)
    (hleb : ∀ r, 0 < r → r ≤ δ → ∫ u in closedBall 0 r, |h u| ∂volume ≤ η * r ^ n) :
    (t ^ n)⁻¹ * Real.exp (-δ ^ 2 / (2 * t ^ 2)) *
        ∫ u in closedBall (0 : Euc n) δ, |h u| ∂volume ≤
      (1 + (n.factorial : ℝ) * (2 : ℝ) ^ n) * η := by
  let K_r : ℝ := (n.factorial : ℝ) * (2 : ℝ) ^ n
  have hv_le {v : ℝ} (hv : 0 ≤ v) : v ^ n * Real.exp (-v ^ 2 / 2) ≤ 1 + K_r := by
    rcases le_or_gt v 1 with h1 | h1
    · have hp : v ^ n * Real.exp (-v ^ 2 / 2) ≤ 1 * 1 := mul_le_mul (pow_le_one₀ hv h1)
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg v))
          zero_le_two)) (Real.exp_nonneg _) zero_le_one
      linarith [show 0 ≤ K_r by dsimp [K_r]; positivity]
    · have hexp := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))).mp
        (Real.pow_div_factorial_le_exp (v ^ 2 / 2) (by positivity) n)
      have hb : (v ^ 2) ^ n * Real.exp (-v ^ 2 / 2) ≤ K_r := by
        rw [show -v ^ 2 / 2 = -(v ^ 2 / 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
          div_le_iff₀ (Real.exp_pos _), show (v ^ 2) ^ n = (v ^ 2 / 2) ^ n * (2 : ℝ) ^ n by
            rw [← mul_pow, div_mul_cancel₀ _ two_ne_zero]] at *
        dsimp [K_r]; nlinarith [pow_pos (zero_lt_two : (0 : ℝ) < 2) n]
      linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv (by nlinarith) n :
        v ^ n ≤ (v ^ 2) ^ n) (Real.exp_nonneg (-v ^ 2 / 2))]
  refine (mul_le_mul_of_nonneg_left (hleb δ hδ le_rfl) (by positivity)).trans ?_
  rw [show (t ^ n)⁻¹ * Real.exp (-δ ^ 2 / (2 * t ^ 2)) * (η * δ ^ n) =
      ((δ / t) ^ n * Real.exp (-(δ / t) ^ 2 / 2)) * η by
    rw [div_pow, div_pow, neg_div, neg_div, div_div]; ring]
  exact mul_le_mul_of_nonneg_right (hv_le (div_nonneg hδ.le ht.le)) hη

private lemma exists_pos_setIntegral_closedBall_mul_stdGaussianKernel_le (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {h : Euc n → ℝ}, LocallyIntegrable h volume →
      ∀ {δ η : ℝ}, 0 < δ → 0 ≤ η →
      (∀ r, 0 < r → r ≤ δ → ∫ u in closedBall 0 r, |h u| ∂volume ≤ η * r ^ n) →
      ∀ {t : ℝ}, 0 < t →
        ∫ u in closedBall 0 δ, |h u| * stdGaussianKernel n t u ∂volume ≤ C * η := by
  classical
  let c_pi : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2)
  let I₀ : ℝ := ∫ v in Ioi (0 : ℝ), v ^ (n + 1) * Real.exp (-v ^ 2 / 2)
  have hI₀_nn : 0 ≤ I₀ := setIntegral_nonneg measurableSet_Ioi fun v hv ↦
    mul_nonneg (pow_nonneg hv.le _) (Real.exp_nonneg _)
  refine ⟨c_pi * (1 + (n.factorial : ℝ) * (2 : ℝ) ^ n + I₀), by dsimp [c_pi]; positivity,
    fun {h} hh_loc {δ η} hδ hη hleb {t} ht ↦ ?_⟩
  let φ_r : ℝ → ℝ := fun s ↦ Real.exp (-s ^ 2 / (2 * t ^ 2))
  let φ' : ℝ → ℝ := fun s ↦ (s / t ^ 2) * Real.exp (-s ^ 2 / (2 * t ^ 2))
  have hφ_deriv (s : ℝ) : HasDerivAt (fun x ↦ -φ_r x) (φ' s) s :=
    (((((hasDerivAt_id s).pow 2).neg.div_const (2 * t ^ 2)).exp).neg).congr_deriv
      (by dsimp [φ']; ring)
  have hφ'_cont : Continuous φ' := by dsimp only [φ']; fun_prop
  have hφ'_nn {s : ℝ} (hs : 0 ≤ s) : 0 ≤ φ' s :=
    mul_nonneg (div_nonneg hs (sq_nonneg t)) (Real.exp_nonneg _)
  have hftc (u : Euc n) (hu : ‖u‖ ≤ δ) :
      Real.exp (-‖u‖ ^ 2 / (2 * t ^ 2)) = φ_r δ + ∫ s in Ioc ‖u‖ δ, φ' s := by
    rw [← intervalIntegral.integral_of_le hu, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hφ_deriv s) (hφ'_cont.intervalIntegrable (μ := volume) ‖u‖ δ)]; dsimp [φ_r]; ring
  have hball_int (r : ℝ) : IntegrableOn (fun u : Euc n ↦ |h u|) (closedBall 0 r) volume :=
    (hh_loc.integrableOn_isCompact (isCompact_closedBall 0 r)).norm
  have h_abs_int := integrableOn_mul_stdGaussianKernel
    (locallyIntegrable_iff.mpr fun K hK ↦ (hh_loc.integrableOn_isCompact hK).norm)
    (isCompact_closedBall 0 δ) ht
  let S : Set (Euc n × ℝ) :=
    {p : Euc n × ℝ | p.1 ∈ closedBall (0 : Euc n) δ ∧ ‖p.1‖ < p.2 ∧ p.2 ≤ δ}
  let K : Euc n × ℝ → ℝ≥0∞ := S.indicator fun p ↦ ENNReal.ofReal (|h p.1| * φ' p.2)
  have h_fint : IntegrableOn (fun u : Euc n ↦ |h u| * ∫ s in Ioc ‖u‖ δ, φ' s)
      (closedBall 0 δ) volume := by
    have h_mul : IntegrableOn (fun u : Euc n ↦ |h u| * Real.exp (-‖u‖ ^ 2 / (2 * t ^ 2)))
        (closedBall 0 δ) volume := by
      refine (h_abs_int.const_mul (c_pi⁻¹ * t ^ n)).congr (.of_forall fun u ↦ ?_)
      dsimp only; rw [stdGaussianKernel_eq_exp ht u, Real.norm_eq_abs]
      have hpi_ne : c_pi ≠ 0 := by dsimp [c_pi]; positivity
      dsimp only [c_pi] at hpi_ne ⊢; field_simp [hpi_ne, ht.ne']
    refine (h_mul.sub ((hball_int δ).mul_const (φ_r δ))).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with u hu
    simp only [Pi.sub_apply]; rw [hftc u (mem_closedBall_zero_iff.mp hu)]; ring
  have hterm2_le :
      (t ^ n)⁻¹ * ∫ u in closedBall 0 δ, |h u| * (∫ s in Ioc ‖u‖ δ, φ' s) ∂volume ≤ I₀ * η := by
    let g_s : ℝ → ℝ := fun s ↦ (s / t) ^ (n + 1) * Real.exp (-(s / t) ^ 2 / 2) * t⁻¹
    have h_int_s : IntegrableOn g_s (Ioi 0) volume := by
      rw [show g_s = fun s ↦ (t⁻¹) ^ (n + 2) * (s ^ (n + 1) * Real.exp (-(2 * t ^ 2)⁻¹ * s ^ 2))
        by ext s; dsimp only [g_s]; rw [div_pow, div_pow, pow_succ']; ring_nf]
      exact ((integrableOn_rpow_mul_exp_neg_mul_sq (b := (2 * t ^ 2)⁻¹) (s := (n + 1 : ℝ))
        (by positivity) (by linarith)).congr_fun
        (fun s _ ↦ by rw [← Nat.cast_one, ← Nat.cast_add, Real.rpow_natCast])
        measurableSet_Ioi).const_mul _
    have hK_int_swap : (∫⁻ s : ℝ, ∫⁻ u : Euc n, K (u, s)) ≤ ENNReal.ofReal (t ^ n * (I₀ * η)) := by
      have h2 : (∫⁻ s : ℝ, ∫⁻ u : Euc n, K (u, s)) ≤
          ∫⁻ s in Ioc (0 : ℝ) δ, ENNReal.ofReal (η * s ^ n * φ' s) := by
        rw [← lintegral_indicator measurableSet_Ioc]; refine lintegral_mono fun s ↦ ?_
        by_cases hs : s ∈ Ioc (0 : ℝ) δ
        · rw [indicator_of_mem hs]
          refine (lintegral_mono (g := (closedBall (0 : Euc n) s).indicator fun u ↦
            ENNReal.ofReal |h u| * ENNReal.ofReal (φ' s)) fun u ↦ ?_).trans ?_
          · dsimp only [K]; by_cases hu : (u, s) ∈ S
            · rw [indicator_of_mem hu, indicator_of_mem (mem_closedBall_zero_iff.mpr hu.2.1.le),
                ENNReal.ofReal_mul (abs_nonneg _)]
            · rw [indicator_of_notMem hu]; exact bot_le
          · rw [lintegral_indicator measurableSet_closedBall, lintegral_mul_const'' _
                (hball_int s).aestronglyMeasurable.aemeasurable.ennreal_ofReal,
              ← ofReal_integral_eq_lintegral_ofReal (hball_int s) (.of_forall fun _ ↦ abs_nonneg _),
              ← ENNReal.ofReal_mul (integral_nonneg fun _ ↦ abs_nonneg _)]
            exact ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_right (hleb s hs.1 hs.2) (hφ'_nn hs.1.le))
        · rw [indicator_of_notMem hs, nonpos_iff_eq_zero]
          exact lintegral_eq_zero_of_ae_eq_zero (.of_forall fun u ↦ indicator_of_notMem
            (fun (h : (u, s) ∈ S) ↦ hs ⟨(norm_nonneg u).trans_lt h.2.1, h.2.2⟩) _)
      refine h2.trans ?_
      rw [show (∫⁻ s in Ioc (0 : ℝ) δ, ENNReal.ofReal (η * s ^ n * φ' s)) =
          ENNReal.ofReal (t ^ n * η) * ∫⁻ s in Ioc (0 : ℝ) δ, ENNReal.ofReal (g_s s) by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
        rw [← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg ht.le _) hη)]
        congr 1; dsimp [φ', g_s]; rw [div_pow, div_pow, pow_succ']; field_simp [ht.ne']; ring,
        show t ^ n * (I₀ * η) = (t ^ n * η) * I₀ by ring,
        ENNReal.ofReal_mul (mul_nonneg (pow_nonneg ht.le _) hη)]
      refine mul_le_mul_of_nonneg_left ((lintegral_mono_set Ioc_subset_Ioi_self).trans_eq ?_)
        (OrderBot.bot_le _)
      have h1 := MeasureTheory.integral_comp_mul_left_Ioi
        (fun v : ℝ ↦ v ^ (n + 1) * Real.exp (-v ^ 2 / 2)) 0 (inv_pos.mpr ht)
      rw [mul_zero, inv_inv, smul_eq_mul] at h1
      rw [← ofReal_integral_eq_lintegral_ofReal h_int_s
          (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ mul_nonneg (mul_nonneg
            (pow_nonneg (div_nonneg hs.le ht.le) _) (Real.exp_nonneg _)) (inv_nonneg.mpr ht.le)),
        show ∫ s in Ioi (0 : ℝ), g_s s = t⁻¹ * ∫ s in Ioi (0 : ℝ),
          ((t⁻¹ * s) ^ (n + 1) * Real.exp (-(t⁻¹ * s) ^ 2 / 2)) by
          rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
            simp [g_s, div_eq_inv_mul]; ring,
        h1]; dsimp only [I₀]; field_simp [ht.ne']
    have h1 : (∫⁻ u in closedBall 0 δ, ENNReal.ofReal (|h u| * ∫ s in Ioc ‖u‖ δ, φ' s)) ≤
        ∫⁻ u : Euc n, ∫⁻ s : ℝ, K (u, s) := by
      rw [← lintegral_indicator measurableSet_closedBall]; refine lintegral_mono fun u ↦ ?_
      by_cases hu : u ∈ closedBall (0 : Euc n) δ
      · rw [indicator_of_mem hu, ENNReal.ofReal_mul (abs_nonneg _),
          ofReal_integral_eq_lintegral_ofReal
            (hφ'_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
            (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
              hφ'_nn ((norm_nonneg u).trans hs.1.le)),
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_Ioc]
        refine lintegral_mono fun s ↦ ?_; dsimp only [K]; by_cases hs : s ∈ Ioc ‖u‖ δ
        · rw [indicator_of_mem hs, indicator_of_mem (show (u, s) ∈ S from ⟨hu, hs.1, hs.2⟩),
            ENNReal.ofReal_mul (abs_nonneg _)]
        · rw [indicator_of_notMem hs,
            indicator_of_notMem (show (u, s) ∉ S from fun h ↦ hs ⟨h.2.1, h.2.2⟩)]
      · rw [indicator_of_notMem hu]; exact bot_le
    have hK_meas : AEMeasurable K (volume.prod volume) :=
      (((hh_loc.aestronglyMeasurable.norm.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).mul (hφ'_cont.aestronglyMeasurable
        |>.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).aemeasurable
        |>.ennreal_ofReal).indicator ((measurableSet_closedBall.preimage measurable_fst).inter
          ((measurableSet_lt measurable_fst.norm measurable_snd).inter
            (measurableSet_le measurable_snd measurable_const)))
    have hle_lint :=
      (h1.trans (lintegral_lintegral_swap (f := fun u s ↦ K (u, s)) hK_meas).le).trans hK_int_swap
    rw [← ofReal_integral_eq_lintegral_ofReal h_fint (ae_restrict_of_forall_mem
      measurableSet_closedBall fun u _ ↦ mul_nonneg (abs_nonneg _)
        (setIntegral_nonneg measurableSet_Ioc fun s hs ↦
          hφ'_nn ((norm_nonneg u).trans hs.1.le)))] at hle_lint
    exact (mul_le_mul_of_nonneg_left ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg
      (pow_nonneg ht.le _) (mul_nonneg hI₀_nn hη))).mp hle_lint)
      (inv_nonneg.mpr (pow_nonneg ht.le n))).trans_eq (by field_simp [pow_ne_zero n ht.ne'])
  have hsplit : ∫ u in closedBall 0 δ, |h u| * stdGaussianKernel n t u ∂volume =
      c_pi * ((t ^ n)⁻¹ * φ_r δ * ∫ u in closedBall 0 δ, |h u| ∂volume +
        (t ^ n)⁻¹ * ∫ u in closedBall 0 δ, |h u| * (∫ s in Ioc ‖u‖ δ, φ' s) ∂volume) := by
    rw [show (t ^ n)⁻¹ * φ_r δ * ∫ u in closedBall 0 δ, |h u| ∂volume =
        (t ^ n)⁻¹ * ∫ u in closedBall 0 δ, |h u| * φ_r δ ∂volume by rw [integral_mul_const]; ring,
      ← mul_add, ← integral_add ((hball_int δ).mul_const _) h_fint, ← integral_const_mul,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_closedBall fun u hu ↦ ?_
    rw [stdGaussianKernel_eq_exp ht u, hftc u (mem_closedBall_zero_iff.mp hu)]; dsimp [c_pi]; ring
  exact hsplit ▸ (mul_le_mul_of_nonneg_left (add_le_add
    (integrableOn_closedBall_abs_mul_exp_bound (h := h) hδ hη ht hleb) hterm2_le)
    (by dsimp [c_pi]; positivity)).trans_eq (by ring)

private lemma integrableOn_subLeft_of_locallyIntegrable {n : ℕ} {f : Euc n → ℝ}
    (hf : LocallyIntegrable f volume) (x : Euc n) {K : Set (Euc n)} (hK : IsCompact K) :
    IntegrableOn (fun u ↦ f (x - u)) K volume := by
  rw [IntegrableOn, ← Set.preimage_image_eq K (Homeomorph.subLeft x).injective]
  exact (((Measure.measurePreserving_sub_left volume x).restrict_preimage_emb
    (Homeomorph.subLeft x).measurableEmbedding _).integrable_comp_emb
    (Homeomorph.subLeft x).measurableEmbedding).mpr
    (hf.integrableOn_isCompact (hK.image (Homeomorph.subLeft x).continuous))

private lemma tendsto_gaussianTail_factor (n : ℕ) (x : Euc n) {β δ L_β : ℝ} (hβ : 0 < β)
    (hδ : 0 < δ) : Tendsto (fun t : ℝ ↦ ((β / t) ^ n * Real.exp (-δ ^ 2 / (4 * t ^ 2)) *
      Real.exp (‖x‖ ^ 2 / β ^ 2)) * L_β) (𝓝[>] 0) (𝓝 0) := by
  have hw_top : Tendsto (fun t : ℝ ↦ δ / (2 * t)) (𝓝[>] 0) atTop := by
    have h2t : Tendsto (fun t : ℝ ↦ 2 * t) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (((by fun_prop : Continuous fun
        t : ℝ ↦ 2 * t).tendsto' 0 0 (mul_zero 2)).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun _ ht ↦ mul_pos zero_lt_two ht)
    simpa only [div_eq_mul_inv, Function.comp_def] using
      Tendsto.const_mul_atTop hδ (tendsto_inv_nhdsGT_zero.comp h2t)
  have hpow_exp : Tendsto (fun w : ℝ ↦ w ^ n * Real.exp (-w ^ 2)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n)
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with _ _; positivity) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with w hw
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
      (pow_nonneg (zero_le_one.trans hw) n)
  have hscale :=
    (hpow_exp.comp hw_top).const_mul ((2 * β / δ) ^ n * Real.exp (‖x‖ ^ 2 / β ^ 2) * L_β)
  rw [mul_zero] at hscale
  refine hscale.congr' ?_; filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  dsimp only [Function.comp_def]
  rw [show -(δ / (2 * t)) ^ 2 = -δ ^ 2 / (4 * t ^ 2) by rw [div_pow]; ring,
    show ((2 * β / δ) ^ n * Real.exp (‖x‖ ^ 2 / β ^ 2) * L_β) *
        ((δ / (2 * t)) ^ n * Real.exp (-δ ^ 2 / (4 * t ^ 2))) = ((2 * β / δ) * (δ / (2 * t))) ^ n *
          Real.exp (-δ ^ 2 / (4 * t ^ 2)) * Real.exp (‖x‖ ^ 2 / β ^ 2) * L_β by rw [mul_pow]; ring,
    show (2 * β / δ) * (δ / (2 * t)) = β / t by field_simp [hδ.ne', ht.ne']]

/-- Gaussian-kernel Lebesgue-point convergence: if `0 < β` and `x ↦ f x * stdGaussianKernel n β x`
is Lebesgue integrable on `Euc n`, then for `volume`-almost every `x : Euc n`,
`∫ u, f (x - u) * stdGaussianKernel n t u ∂volume → f x` as `t → 0⁺`. -/
theorem ae_tendsto_stdGaussianKernel_conv {n : ℕ} {f : Euc n → ℝ} {β : ℝ} (hβ : 0 < β)
    (hf_int : Integrable (fun x ↦ f x * stdGaussianKernel n β x) volume) :
    ∀ᵐ x : Euc n ∂volume,
      Tendsto (fun t : ℝ ↦ ∫ u : Euc n, f (x - u) * stdGaussianKernel n t u ∂volume)
        (𝓝[>] 0) (𝓝 (f x)) := by
  rcases Nat.eq_zero_or_pos n with rfl | _
  · refine .of_forall fun x ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp_rw [show ∀ u : Euc 0, f (x - u) * stdGaussianKernel 0 t u =
      f x * stdGaussianKernel 0 t u from fun u ↦ by rw [Subsingleton.elim (x - u) x],
      integral_const_mul, integral_stdGaussianKernel ht, mul_one]
  have hf_loc : LocallyIntegrable f volume := by
    rw [locallyIntegrable_iff]; intro K hK
    have hinv : Continuous (fun x : Euc n ↦ (stdGaussianKernel n β x)⁻¹) :=
      Continuous.inv₀ (continuous_stdGaussianKernel β) fun x ↦ (stdGaussianKernel_pos hβ x).ne'
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hinv.continuousOn
    exact ((hf_int.integrableOn (s := K)).bdd_mul hinv.aestronglyMeasurable.restrict
      (ae_restrict_of_forall_mem hK.isClosed.measurableSet hB)).congr
      (ae_restrict_of_forall_mem hK.isClosed.measurableSet fun x _ ↦ by
        dsimp only; rw [mul_comm (f x), ← mul_assoc,
          inv_mul_cancel₀ (stdGaussianKernel_pos hβ x).ne', one_mul])
  obtain ⟨C_n, hCn_pos, hball_bound⟩ :=
    exists_pos_setIntegral_closedBall_mul_stdGaussianKernel_le n
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_closedBall_norm_sub volume hf_loc]
    with x hx
  have hmp := Measure.measurePreserving_sub_left (volume : Measure (Euc n)) x
  have hemb := (Homeomorph.subLeft x).measurableEmbedding
  let c_vol : ℝ := (volume (ball (0 : Euc n) 1) / 2 ^ n).toReal * (2 : ℝ) ^ n
  have hc_vol_pos : 0 < c_vol := mul_pos (ENNReal.toReal_pos
    (EuclideanSpace.volume_ball_div_two_pow_ne_zero n)
    (EuclideanSpace.volume_ball_div_two_pow_ne_top n)) (by positivity)
  have hleb_x : Tendsto (fun r : ℝ ↦ (r ^ n)⁻¹ *
      ∫ u in closedBall (0 : Euc n) r, |f (x - u) - f x| ∂volume) (𝓝[>] 0) (𝓝 0) := by
    have hmul := hx.const_mul c_vol; rw [mul_zero] at hmul
    refine hmul.congr' ?_; filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have h1 := ((hmp.restrict_preimage_emb hemb (closedBall x r)).integral_comp hemb
      (fun y ↦ ‖f y - f x‖)).symm
    rw [show (fun t : Euc n ↦ x - t) ⁻¹' closedBall x r = closedBall 0 r by
      ext u; simp [mem_closedBall, dist_eq_norm]] at h1
    have hvol : volume.real (closedBall x r) = c_vol * r ^ n := by
      rw [Measure.real, EuclideanSpace.volume_closedBall_eq_div_mul x hr.le, ENNReal.toReal_mul,
        ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity), Real.rpow_natCast, mul_pow]
      dsimp only [c_vol]; ring
    change c_vol * (⨍ y in closedBall x r, ‖f y - f x‖ ∂volume) = _
    rw [MeasureTheory.setAverage_eq, hvol, smul_eq_mul, h1,
      setIntegral_congr_fun measurableSet_closedBall fun u _ ↦ Real.norm_eq_abs _, mul_inv]
    field_simp [hc_vol_pos.ne']
  have hsub_loc : LocallyIntegrable (fun u ↦ f (x - u) - f x) volume :=
    locallyIntegrable_iff.mpr fun K hK ↦ (integrableOn_subLeft_of_locallyIntegrable hf_loc x
      hK).sub (integrableOn_const hK.measure_lt_top.ne eNorm_lt_top.ne)
  have hf_sub_β : Integrable (fun u ↦ |f (x - u)| * stdGaussianKernel n β (x - u)) volume :=
    ((hmp.integrable_comp_emb hemb).mpr hf_int.norm).congr (.of_forall fun u ↦ by
      dsimp only [Function.comp_def]
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (stdGaussianKernel_pos hβ _).le])
  rw [Metric.tendsto_nhds]; intro ε hε; let η : ℝ := ε / (4 * C_n)
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.mem_nhdsWithin_iff.mp
    ((tendsto_order.mp hleb_x).2 η (by positivity))
  let δ : ℝ := ρ / 2; have hδ_pos : 0 < δ := half_pos hρ_pos
  have hleb_δ (r : ℝ) (hr0 : 0 < r) (hrδ : r ≤ δ) :
      ∫ u in closedBall (0 : Euc n) r, |f (x - u) - f x| ∂volume ≤ η * r ^ n := by
    rw [mul_comm η (r ^ n)]
    exact (inv_mul_le_iff₀ (pow_pos hr0 n)).mp (hρ ⟨by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr0]; dsimp [δ] at hrδ; linarith, hr0⟩).le
  let L_β : ℝ := ∫ u, |f (x - u)| * stdGaussianKernel n β (x - u) ∂volume
  have htail2_lim : Tendsto (fun t : ℝ ↦ |f x| * ((n : ℝ) * t ^ 2 / δ ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((by fun_prop : Continuous fun t : ℝ ↦ |f x| * ((n : ℝ) * t ^ 2 / δ ^ 2)).tendsto
      0).mono_left nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsGT (half_pos hβ),
    (tendsto_order.mp (tendsto_gaussianTail_factor n x hβ hδ_pos (L_β := L_β))).2 (ε / 4)
      (by positivity), (tendsto_order.mp htail2_lim).2 (ε / 4) (by positivity)]
    with t ht_Ioo ht1 ht2
  have ht0 : 0 < t := ht_Ioo.1; have htβ : t ≤ β / 2 := ht_Ioo.2.le
  let M_t : ℝ := (β / t) ^ n * Real.exp (-δ ^ 2 / (4 * t ^ 2)) * Real.exp (‖x‖ ^ 2 / β ^ 2)
  have hf_t_ball := integrableOn_mul_stdGaussianKernel
    (locallyIntegrable_iff.mpr fun K hK ↦ integrableOn_subLeft_of_locallyIntegrable hf_loc x hK)
    (isCompact_closedBall 0 δ) ht0
  have hf_t_compl :
      IntegrableOn (fun u ↦ f (x - u) * stdGaussianKernel n t u) (closedBall 0 δ)ᶜ volume := by
    refine (hf_sub_β.integrableOn.const_mul M_t).mono' ((hf_loc.aestronglyMeasurable
      |>.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving).restrict.mul
        (continuous_stdGaussianKernel t).aestronglyMeasurable.restrict)
      (ae_restrict_of_forall_mem measurableSet_closedBall.compl fun u hu ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (stdGaussianKernel_pos ht0 u).le]
    exact (mul_le_mul_of_nonneg_left (stdGaussianKernel_le_mul_sub_of_gt x u hβ hδ_pos ht0 htβ
      (not_le.mp fun hle ↦ hu (mem_closedBall_zero_iff.mpr hle))) (abs_nonneg _)).trans_eq
      (mul_left_comm _ _ _)
  have hf_t_int : Integrable (fun u ↦ f (x - u) * stdGaussianKernel n t u) volume :=
    integrableOn_univ.mp
      ((union_compl_self (closedBall (0 : Euc n) δ)) ▸ hf_t_ball.union hf_t_compl)
  have hconst_t_int : Integrable (fun u ↦ f x * stdGaussianKernel n t u) volume :=
    (integrable_stdGaussianKernel ht0).const_mul (f x)
  have hdiff_int : Integrable (fun u ↦ (f (x - u) - f x) * stdGaussianKernel n t u) volume :=
    (hf_t_int.sub hconst_t_int).congr (.of_forall fun _ ↦ by simp [sub_mul])
  have hconv_sub : (∫ u, f (x - u) * stdGaussianKernel n t u ∂volume) - f x =
      ∫ u, (f (x - u) - f x) * stdGaussianKernel n t u ∂volume := by
    conv_lhs => rw [show f x = ∫ u, f x * stdGaussianKernel n t u ∂volume by
      rw [integral_const_mul, integral_stdGaussianKernel ht0, mul_one]]
    exact (integral_sub hf_t_int hconst_t_int).symm.trans
      (integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring))
  rw [Real.dist_eq, hconv_sub, ← integral_add_compl (s := closedBall (0 : Euc n) δ)
    measurableSet_closedBall hdiff_int]
  have hI1 :
      |∫ u in closedBall 0 δ, (f (x - u) - f x) * stdGaussianKernel n t u ∂volume| ≤ ε / 4 := by
    refine (abs_integral_le_integral_abs.trans_eq (setIntegral_congr_fun measurableSet_closedBall
      fun u _ ↦ by rw [abs_mul, abs_of_pos (stdGaussianKernel_pos ht0 u)])).trans
      ((hball_bound hsub_loc hδ_pos (by positivity) hleb_δ ht0).trans_eq ?_)
    dsimp only [η]; field_simp [hCn_pos.ne']
  have ha_compl : IntegrableOn (fun u ↦ |f (x - u)| * stdGaussianKernel n t u)
      (closedBall 0 δ)ᶜ volume := hf_t_compl.norm.congr (.of_forall fun u ↦ by
    dsimp only
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (stdGaussianKernel_pos ht0 u).le])
  have hb_compl := ((integrable_stdGaussianKernel ht0).const_mul |f x|).integrableOn
    (s := (closedBall (0 : Euc n) δ)ᶜ)
  have hI2 : |∫ u in (closedBall 0 δ)ᶜ,
      (f (x - u) - f x) * stdGaussianKernel n t u ∂volume| < ε / 2 := by
    have htri : |∫ u in (closedBall 0 δ)ᶜ, (f (x - u) - f x) * stdGaussianKernel n t u ∂volume| ≤
        (∫ u in (closedBall 0 δ)ᶜ, |f (x - u)| * stdGaussianKernel n t u ∂volume) +
          ∫ u in (closedBall 0 δ)ᶜ, |f x| * stdGaussianKernel n t u ∂volume := by
      rw [← integral_add ha_compl hb_compl]
      refine abs_integral_le_integral_abs.trans (setIntegral_mono_on hdiff_int.integrableOn.norm
        (ha_compl.add hb_compl) measurableSet_closedBall.compl fun u _ ↦ ?_)
      rw [abs_mul, abs_of_pos (stdGaussianKernel_pos ht0 u)]
      exact (mul_le_mul_of_nonneg_right (abs_sub _ _) (stdGaussianKernel_pos ht0 u).le).trans_eq
        (add_mul _ _ _)
    have hI21 :
        ∫ u in (closedBall 0 δ)ᶜ, |f (x - u)| * stdGaussianKernel n t u ∂volume ≤ M_t * L_β := by
      refine (setIntegral_mono_on ha_compl (hf_sub_β.integrableOn.const_mul M_t)
        measurableSet_closedBall.compl fun u hu ↦
          (mul_le_mul_of_nonneg_left (stdGaussianKernel_le_mul_sub_of_gt x u hβ hδ_pos ht0 htβ
            (not_le.mp fun hle ↦ hu (mem_closedBall_zero_iff.mpr hle))) (abs_nonneg _)).trans_eq
            (mul_left_comm _ _ _)).trans ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hf_sub_β (.of_forall fun _ ↦
        mul_nonneg (abs_nonneg _) (stdGaussianKernel_pos hβ _).le)) (by dsimp [M_t]; positivity)
    have hI22 : ∫ u in (closedBall 0 δ)ᶜ, |f x| * stdGaussianKernel n t u ∂volume ≤
        |f x| * ((n : ℝ) * t ^ 2 / δ ^ 2) := by
      rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left
        (setIntegral_compl_closedBall_stdGaussianKernel_le ht0 hδ_pos) (abs_nonneg _)
    linarith
  linarith [abs_add_le
    (∫ u in closedBall 0 δ, (f (x - u) - f x) * stdGaussianKernel n t u ∂volume)
    (∫ u in (closedBall 0 δ)ᶜ, (f (x - u) - f x) * stdGaussianKernel n t u ∂volume)]

/-- Lower-variance domination: integrability under `elevatedNormalLaw θ σ β` implies
integrability under `normalMeansLaw y t` when `t² < (1 + β)σ²`. -/
theorem integrable_normalMeansLaw_of_var_lt {n : ℕ} (θ y : Euc n) {σ β t : ℝ}
    (hβ : -1 < β) (hlt : t ^ 2 < (1 + β) * σ ^ 2) {F : Euc n → ℝ}
    (hF : Integrable F (elevatedNormalLaw θ σ β)) : Integrable F (normalMeansLaw y t) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [normalMeansLaw_eq_dirac_zero]; exact integrable_dirac eNorm_lt_top
  have hσ : σ ≠ 0 := fun h0 ↦ by subst h0; nlinarith [sq_pos_of_ne_zero ht]
  let c₁ : ℝ := t ^ 2; let c₂ : ℝ := (1 + β) * σ ^ 2
  have hc₁ : 0 < c₁ := sq_pos_of_ne_zero ht
  have hc₂ : 0 < c₂ := mul_pos (by linarith) (sq_pos_of_ne_zero hσ)
  have hsub_pos : 0 < c₂ - c₁ := sub_pos.mpr hlt
  let pdf₁ := TauCeti.Probability.multivariateGaussianPDFReal y
    (c₁ • (1 : Matrix (Fin n) (Fin n) ℝ))
  let pdf₂ := TauCeti.Probability.multivariateGaussianPDFReal θ
    (c₂ • (1 : Matrix (Fin n) (Fin n) ℝ))
  have hpdf₂_pos (u : Euc n) : 0 < pdf₂ u := by
    dsimp [pdf₂]; rw [isotropicGaussianPDFReal_eq θ hc₂ u]; positivity
  let r : Euc n → ℝ := fun u ↦ pdf₁ u * (pdf₂ u)⁻¹
  have hr_cont : Continuous r := by
    refine Continuous.mul ?_ (Continuous.inv₀ ?_ fun u ↦ (hpdf₂_pos u).ne') <;>
      { dsimp [pdf₁, pdf₂]
        simp only [TauCeti.Probability.multivariateGaussianPDFReal_def]; fun_prop }
  have hr_nn (u : Euc n) : 0 ≤ r u :=
    mul_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)
      (inv_nonneg.mpr (hpdf₂_pos u).le)
  have hr_bd (u : Euc n) : ‖r u‖ ≤ (2 * Real.pi * c₁) ^ (-(n : ℝ) / 2) *
      ((2 * Real.pi * c₂) ^ (-(n : ℝ) / 2))⁻¹ * Real.exp (‖y - θ‖ ^ 2 / (2 * (c₂ - c₁))) := by
    rw [Real.norm_of_nonneg (hr_nn u)]; dsimp only [r, pdf₁, pdf₂]
    rw [isotropicGaussianPDFReal_eq y hc₁ u, isotropicGaussianPDFReal_eq θ hc₂ u, mul_inv]
    let δ : ℝ := (c₂ - c₁) / c₁; have hδ : 0 < δ := div_pos hsub_pos hc₁
    have hsq_u : (‖u - y‖ + ‖y - θ‖) ^ 2 ≤
        (c₂ / c₁) * ‖u - y‖ ^ 2 + (c₂ / (c₂ - c₁)) * ‖y - θ‖ ^ 2 := by
      have hdiff : (c₂ / c₁) * ‖u - y‖ ^ 2 + (c₂ / (c₂ - c₁)) * ‖y - θ‖ ^ 2 -
          (‖u - y‖ + ‖y - θ‖) ^ 2 = (Real.sqrt δ * ‖u - y‖ - (Real.sqrt δ)⁻¹ * ‖y - θ‖) ^ 2 := by
        rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hδ.le, inv_pow, Real.sq_sqrt hδ.le,
          show 2 * (Real.sqrt δ * ‖u - y‖) * ((Real.sqrt δ)⁻¹ * ‖y - θ‖) =
            2 * (Real.sqrt δ * (Real.sqrt δ)⁻¹) * ‖u - y‖ * ‖y - θ‖ by ring,
          mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hδ)]
        dsimp [δ]; field_simp [hc₁.ne', hsub_pos.ne']; ring
      linarith [sq_nonneg (Real.sqrt δ * ‖u - y‖ - (Real.sqrt δ)⁻¹ * ‖y - θ‖)]
    have hexp_le : Real.exp (-‖u - y‖ ^ 2 / (2 * c₁)) * (Real.exp (-‖u - θ‖ ^ 2 / (2 * c₂)))⁻¹ ≤
        Real.exp (‖y - θ‖ ^ 2 / (2 * (c₂ - c₁))) := by
      rw [← div_eq_mul_inv, ← Real.exp_sub, Real.exp_le_exp]
      have hdiv := div_le_div_of_nonneg_right
        (((pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub u y θ) 2)).trans
          hsq_u) (by positivity : 0 ≤ 2 * c₂)
      rw [show ((c₂ / c₁) * ‖u - y‖ ^ 2 + (c₂ / (c₂ - c₁)) * ‖y - θ‖ ^ 2) / (2 * c₂) =
          ‖u - y‖ ^ 2 / (2 * c₁) + ‖y - θ‖ ^ 2 / (2 * (c₂ - c₁)) by
        field_simp [hc₁.ne', hc₂.ne', hsub_pos.ne']] at hdiv
      simp only [neg_div]; linarith
    refine (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq' ?_; ring
  have hwd : normalMeansLaw y t =
      (elevatedNormalLaw θ σ β).withDensity (fun u ↦ ENNReal.ofReal (r u)) := by
    rw [normalMeansLaw_def, elevatedNormalLaw_def,
      TauCeti.Probability.multivariateGaussian_eq_withDensity (Matrix.PosDef.one.smul hc₁) y,
      TauCeti.Probability.multivariateGaussian_eq_withDensity (Matrix.PosDef.one.smul hc₂) θ,
      ← MeasureTheory.withDensity_mul volume
        (TauCeti.Probability.measurable_multivariateGaussianPDF _ _)
        hr_cont.measurable.ennreal_ofReal]
    congr 1; ext u; rw [Pi.mul_apply, TauCeti.Probability.multivariateGaussianPDF_def,
      TauCeti.Probability.multivariateGaussianPDF_def]
    dsimp only
    rw [← ENNReal.ofReal_mul (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)]
    congr 1; dsimp only [r, pdf₁, pdf₂, c₁, c₂]
    exact (by rw [mul_left_comm, mul_inv_cancel₀ (hpdf₂_pos u).ne', mul_one] :
      pdf₂ u * (pdf₁ u * (pdf₂ u)⁻¹) = pdf₁ u).symm
  rw [hwd, MeasureTheory.integrable_withDensity_iff hr_cont.measurable.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact (hF.bdd_mul hr_cont.aestronglyMeasurable (.of_forall hr_bd)).congr
    (.of_forall fun u ↦ by dsimp only; rw [ENNReal.toReal_ofReal (hr_nn u), mul_comm])

private lemma ae_volume_tendsto_integral_add_sqrt_smul {n : ℕ} (θ : Euc n) {σ β : ℝ} (hσ : σ ≠ 0)
    (hβ : -1 < β) {h : Euc n → ℝ} (hh : Integrable h (elevatedNormalLaw θ σ β)) :
    ∀ᵐ y : Euc n ∂volume, Tendsto (fun α : ℝ ↦ ∫ z, h (y + Real.sqrt α • z) ∂normalMeansLaw 0 σ)
      (𝓝[>] 0) (𝓝 (h y)) := by
  let β_std : ℝ := Real.sqrt (1 + β) * |σ| / Real.sqrt 2
  have hβ_std_pos : 0 < β_std := div_pos
    (mul_pos (Real.sqrt_pos.mpr (by linarith)) (abs_pos.mpr hσ)) (Real.sqrt_pos.mpr zero_lt_two)
  have hh_vol : Integrable (fun x ↦ h x * stdGaussianKernel n β_std x) volume := by
    have hlt : β_std ^ 2 < (1 + β) * σ ^ 2 := by
      have hβ2 : β_std ^ 2 = ((1 + β) * σ ^ 2) / 2 := by
        dsimp [β_std]
        rw [div_pow, mul_pow, Real.sq_sqrt (by linarith), sq_abs, Real.sq_sqrt zero_le_two]
      linarith [mul_pos (by linarith : 0 < 1 + β) (sq_pos_of_ne_zero hσ)]
    exact ((integrable_normalMeansLaw_iff_volume 0 hβ_std_pos.ne' h).mp
      (integrable_normalMeansLaw_of_var_lt θ 0 hβ hlt hh)).congr
      (.of_forall fun _ ↦ by dsimp only; rw [stdGaussianKernel_eq_pdf hβ_std_pos])
  filter_upwards [ae_tendsto_stdGaussianKernel_conv hβ_std_pos hh_vol] with y hy
  have ht_tendsto : Tendsto (fun α : ℝ ↦ Real.sqrt α * |σ|) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (((by fun_prop : Continuous fun
      α : ℝ ↦ Real.sqrt α * |σ|).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ hα ↦ mul_pos (Real.sqrt_pos.mpr hα) (abs_pos.mpr hσ))
  refine (hy.comp ht_tendsto).congr' ?_; filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  dsimp only [Function.comp_def]; let t : ℝ := Real.sqrt α * |σ|
  have ht_pos : 0 < t := mul_pos (Real.sqrt_pos.mpr hα) (abs_pos.mpr hσ)
  let φ_α : Euc n ≃ₜ Euc n :=
    Homeomorph.smulOfNeZero (-Real.sqrt α) (neg_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hα))
  have hmap : Measure.map φ_α (normalMeansLaw 0 σ) = normalMeansLaw 0 t := by
    have h0 := TauCeti.Probability.map_add_smul_multivariateGaussian (0 : Euc n)
      (Matrix.PosSemidef.one.smul (sq_nonneg σ)) 0 (-Real.sqrt α)
    simp only [zero_add, smul_zero, smul_smul, neg_sq, Real.sq_sqrt hα.le] at h0
    have ht2 : α * σ ^ 2 = t ^ 2 := by dsimp [t]; rw [mul_pow, Real.sq_sqrt hα.le, sq_abs]
    rw [show (φ_α : Euc n → Euc n) = fun z : Euc n ↦ (-Real.sqrt α) • z from rfl,
      normalMeansLaw_def, normalMeansLaw_def, h0, ht2]
  have hint1 := φ_α.measurableEmbedding.integral_map (μ := normalMeansLaw 0 σ) (fun u ↦ h (y - u))
  rw [hmap, integral_normalMeansLaw_eq_volume 0 ht_pos.ne'] at hint1
  calc ∫ u : Euc n, h (y - u) * stdGaussianKernel n t u ∂volume
    _ = ∫ u : Euc n, h (y - u) * TauCeti.Probability.multivariateGaussianPDFReal 0
          ((t ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) u ∂volume :=
        integral_congr_ae (.of_forall fun _ ↦ by dsimp only; rw [stdGaussianKernel_eq_pdf ht_pos])
    _ = ∫ z : Euc n, h (y + Real.sqrt α • z) ∂normalMeansLaw 0 σ :=
        hint1.trans (integral_congr_ae (.of_forall fun z ↦ by
          change h (y - (-Real.sqrt α) • z) = _; rw [neg_smul, sub_neg_eq_add]))

/-- Normal-means noise-perturbation convergence corollary of `ae_tendsto_stdGaussianKernel_conv`:
if `-1 < β` and `h : Euc n → ℝ` is integrable under `elevatedNormalLaw θ σ β`, then for
`(normalMeansLaw θ σ)`-almost every `y : Euc n`,
`∫ z, h (y + √α • z) ∂normalMeansLaw 0 σ → h y` as `α → 0⁺`. -/
theorem ae_tendsto_integral_add_sqrt_smul {n : ℕ} (θ : Euc n) (σ : ℝ) {β : ℝ} (hβ : -1 < β)
    {h : Euc n → ℝ} (hh : Integrable h (elevatedNormalLaw θ σ β)) :
    ∀ᵐ y : Euc n ∂normalMeansLaw θ σ, Tendsto
      (fun α : ℝ ↦ ∫ z, h (y + Real.sqrt α • z) ∂normalMeansLaw 0 σ) (𝓝[>] 0) (𝓝 (h y)) := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · refine .of_forall fun y ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α _; simp [normalMeansLaw_eq_dirac_zero]
  rw [normalMeansLaw_def θ σ, TauCeti.Probability.multivariateGaussian_eq_withDensity
    (Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ)) θ]
  exact (withDensity_absolutelyContinuous volume _).ae_le
    (ae_volume_tendsto_integral_add_sqrt_smul θ hσ hβ hh)


/-- Volume-density expression for `normalMeansLaw θ σ` when `σ ≠ 0`. -/
theorem normalMeansLaw_eq_volume_withDensity {n : ℕ} (θ : Euc n) {σ : ℝ} (hσ : σ ≠ 0) :
    normalMeansLaw θ σ = volume.withDensity (TauCeti.Probability.multivariateGaussianPDF θ
      ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
  rw [normalMeansLaw_def, TauCeti.Probability.multivariateGaussian_eq_withDensity
    (Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ)) θ]

/-- Lebesgue measure is absolutely continuous wrt `normalMeansLaw θ σ` (`σ ≠ 0`). -/
theorem volume_absolutelyContinuous_normalMeansLaw {n : ℕ} (θ : Euc n) {σ : ℝ}
    (hσ : σ ≠ 0) : (volume : Measure (Euc n)) ≪ normalMeansLaw θ σ := by
  rw [normalMeansLaw_eq_volume_withDensity θ hσ]
  exact withDensity_absolutelyContinuous'
    (TauCeti.Probability.measurable_multivariateGaussianPDF _ _).aemeasurable
    (.of_forall fun _ ↦ (TauCeti.Probability.multivariateGaussianPDF_pos
      (Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ)).det_pos _ _).ne')

/-- Lebesgue measure is absolutely continuous wrt `elevatedNormalLaw θ σ β`
(`σ ≠ 0`, `-1 < β`). -/
theorem volume_absolutelyContinuous_elevatedNormalLaw {n : ℕ} (θ : Euc n) {σ β : ℝ}
    (hσ : σ ≠ 0) (hβ : -1 < β) : (volume : Measure (Euc n)) ≪ elevatedNormalLaw θ σ β := by
  rw [elevatedNormalLaw_eq_normalMeansLaw_sqrt θ σ (by linarith)]
  exact volume_absolutelyContinuous_normalMeansLaw θ
    (mul_ne_zero (Real.sqrt_ne_zero'.mpr (by linarith)) hσ)


/-- Pushforward law of `z ↦ y + √α • z` under `normalMeansLaw 0 σ` (`0 < α`). -/
theorem hasLaw_add_sqrt_smul_normalMeans {n : ℕ} (y : Euc n) (σ : ℝ) {α : ℝ} (hα : 0 < α) :
    HasLaw (fun z : Euc n ↦ y + Real.sqrt α • z) (normalMeansLaw y (Real.sqrt α * |σ|))
      (normalMeansLaw 0 σ) := by
  refine ⟨(measurable_const.add (measurable_const_smul _)).aemeasurable, ?_⟩
  have h0 := TauCeti.Probability.map_add_smul_multivariateGaussian (0 : Euc n)
    (Matrix.PosSemidef.one.smul (sq_nonneg σ)) y (Real.sqrt α)
  simp only [smul_zero, add_zero, smul_smul, Real.sq_sqrt hα.le] at h0
  rw [normalMeansLaw_def, normalMeansLaw_def, h0, mul_pow, Real.sq_sqrt hα.le, sq_abs]


end Papers.arxiv_2111_09447
