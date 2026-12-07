module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyao Cui, Linglong Dai, "Near-Field
   Wideband Beamforming for Extremely Large Antenna Arrays", arXiv:2109.10054 (v4),
   https://arxiv.org/abs/2109.10054. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2109_10054.NearFieldChannel

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Phase-Delay Focusing and Beamforming Gain Analysis

This module formalizes the delay-phase precoding (DPP) architecture and phase-delay focusing
(PDF) wideband near-field beamforming method, optimal time-delay design, two-variable
quadratic Dirichlet-sinc fitting, and analytical wideband and geometry loss decomposition
for extremely large antenna arrays (ELAAs) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_10054.pdfSubBeamformer`, `pdfBeamformer`, `pdfSubInner`, `pdfGain`:
  Sub-array and full-array phase-delay focusing beamforming vectors, sub-array inner product
  and its closed-form Dirichlet-sinc evaluation `pdfSubInner_eq_dirichletSinc`, and normalized
  per-subcarrier beamforming gain `norm_sum_pdfSubInner_eq_pdfGain`.
* `Papers.arxiv_2109_10054.pdfPhaseDesign`, `pdfGainAligned`, `pdfDelayDesign`,
  `pdfAverageObjective`:
  Center-frequency sub-array phase-shifter alignment design $\beta_k' = -\sin\theta_k$,
  aligned per-subcarrier gain, inter-array time-delay compensation design $r_k' = L - r_k$,
  and multi-carrier average beamforming gain objective.
* `Papers.arxiv_2109_10054.pdfDelayDesign_nonneg`, `pdfGainAligned_pdfDelayDesign`,
  `pdfGainAligned_le`, `lemma1_optimal_delay`:
  Feasibility, exact per-subcarrier evaluation, Cauchy-Schwarz / triangle-inequality upper
  bound, and global multi-carrier optimality of the time-delay design $r_k' = L - r_k$
  whenever $|\epsilon_m| \le \frac{2}{P}$ across all sub-carriers.
* `Papers.arxiv_2109_10054.dirichletSincQuadFit`, `dirichletSincQuadFit_interp`,
  `lemma2ApproxGain`, `lemma2_average_gain_approx_eq`:
  Two-variable quadratic fitting of $\Xi_P(a b)$, five-point exact interpolation, and
  factored wideband/near-field approximation of the average beamforming gain.
* `Papers.arxiv_2109_10054.widebandLoss`, `geometryLoss`, `analyticalAverageGain`,
  `sum_subcarrier_offset_sq`, `sum_relFreqOffset_sq_div`,
  `spatial_sin_sq_integral_eq_arctan`, `spatial_sin_sq_integral_eq_geometryLoss`,
  `corollary1_analytical_gain_eq`:
  Closed-form subcarrier frequency sum $\frac{M(M+1)}{3(M-1)}$, closed-form spatial integral
  evaluating to $K \xi(r, \theta, D)$ across both $D < 2r$ and $2r < D$, and the resulting
  analytical average beamforming gain $1 - \gamma(B, f_c, P) \xi(r, \theta, D)$.
* `Papers.arxiv_2109_10054.geometryLoss_neg_theta`, `geometryLoss_le_of_cos_le`,
  `geometryLoss_le_of_abs_theta_le`, `tendsto_geometryLoss_atTop`,
  `dirichletSinc_le_of_le`, `widebandLoss_le_of_le`:
  Symmetry, angular monotonicity, far-field limit $\lim_{r \to +\infty} \xi(r, \theta, D) =
  \sin^2\theta$, and sub-array size monotonicity of the Dirichlet sinc kernel and wideband
  loss factor on the main lobe $P \le \frac{4 f_c}{B}$.

## Source correspondence

* `THz_NF_BF_maintext_single.tex`, Section III-B (lines 707–895):
  `pdfBeamformer` (Eq. (10)), `pdfSubBeamformer` (Eq. (11)), `pdfSubInner`, `pdfGain`
  (Eq. (12)), `pdfPhaseDesign` (Eq. (13)), `pdfGainAligned` (Eqs. (14)–(15)),
  `pdfDelayDesign` (Eq. (16)), Lemma 1 (`pdfDelayDesign_nonneg`,
  `pdfGainAligned_pdfDelayDesign` for Eq. (18), `pdfGainAligned_le` for Eq. (19),
  `lemma1_optimal_delay`).
* `THz_NF_BF_maintext_single.tex`, Section III-C (lines 897–1122):
  Lemma 2 (`dirichletSincQuadFit` for Eq. (22), `dirichletSincQuadFit_interp`,
  `lemma2ApproxGain`, `lemma2_average_gain_approx_eq` for Eq. (20)), Corollary 1
  (`widebandLoss` for Eq. (24), `geometryLoss` for Eq. (25), `analyticalAverageGain` for
  Eq. (23), `sum_subcarrier_offset_sq` and `sum_relFreqOffset_sq_div` for Eq. (26),
  `spatial_sin_sq_integral_eq_arctan` and `spatial_sin_sq_integral_eq_geometryLoss` for
  Eq. (27), `corollary1_analytical_gain_eq`), and post-Corollary 1 properties
  (`geometryLoss_le_of_abs_theta_le`, `tendsto_geometryLoss_atTop`,
  `dirichletSinc_le_of_le`, `widebandLoss_le_of_le`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_10054

open scoped BigOperators Topology
open Filter Set

/-! ### Section III-B: Delay-Phase Precoding Architecture and Phase-Delay Focusing -/

/-- Beamforming sub-vector $\mathbf{w}_m^{(k)} \in \mathbb{C}^P$ of the $k$-th sub-array at
wavenumber $k_m$, generated by one adjustable time-delay unit with distance parameter $r_k'$
and $P$ adjustable phase shifters with phase parameter $\beta_k'$:
$[\mathbf{w}_m^{(k)}]_p = e^{-j k_m r_k'} e^{j \pi \delta_P^{(p)} \beta_k'}$. -/
noncomputable def pdfSubBeamformer (P : ℕ) (k_m r_delay β_phase : ℝ) : Fin P → ℂ :=
  fun p ↦
    Complex.exp (-Complex.I * ((k_m * r_delay : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((Real.pi * delta P p * β_phase : ℝ) : ℂ))

theorem pdfSubBeamformer_def (P : ℕ) (k_m r_delay β_phase : ℝ) :
    pdfSubBeamformer P k_m r_delay β_phase =
      fun (p : Fin P) ↦
        Complex.exp (-Complex.I * ((k_m * r_delay : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((Real.pi * delta P p * β_phase : ℝ) : ℂ)) := by rfl

@[simp, grind =]
theorem pdfSubBeamformer_apply (P : ℕ) (k_m r_delay β_phase : ℝ) (p : Fin P) :
    pdfSubBeamformer P k_m r_delay β_phase p =
      Complex.exp (-Complex.I * ((k_m * r_delay : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Real.pi * delta P p * β_phase : ℝ) : ℂ)) := by rfl

/-- Full wideband phase-delay focusing beamforming vector $\mathbf{w}_m \in \mathbb{C}^{K \times P}$
across $K$ sub-arrays of $P$ antennas each ($N = K P$), with entry
$\frac{1}{\sqrt{K P}} [\mathbf{w}_m^{(k)}]_p$. -/
noncomputable def pdfBeamformer (K P : ℕ) (k_m : ℝ) (r_delay β_phase : Fin K → ℝ) :
    Fin K × Fin P → ℂ :=
  fun kp ↦
    ((1 / Real.sqrt ((K * P : ℕ) : ℝ) : ℝ) : ℂ) *
      pdfSubBeamformer P k_m (r_delay kp.1) (β_phase kp.1) kp.2

theorem pdfBeamformer_def (K P : ℕ) (k_m : ℝ) (r_delay β_phase : Fin K → ℝ) :
    pdfBeamformer K P k_m r_delay β_phase =
      fun kp ↦
        ((1 / Real.sqrt ((K * P : ℕ) : ℝ) : ℝ) : ℂ) *
          pdfSubBeamformer P k_m (r_delay kp.1) (β_phase kp.1) kp.2 := by rfl

@[simp, grind =]
theorem pdfBeamformer_apply (K P : ℕ) (k_m : ℝ) (r_delay β_phase : Fin K → ℝ)
    (kp : Fin K × Fin P) :
    pdfBeamformer K P k_m r_delay β_phase kp =
      ((1 / Real.sqrt ((K * P : ℕ) : ℝ) : ℝ) : ℂ) *
        pdfSubBeamformer P k_m (r_delay kp.1) (β_phase kp.1) kp.2 := by rfl

/-- Sub-array inner product $\tilde{\mathbf{h}}_m^{(k)} \mathbf{w}_m^{(k)}$ between the $k$-th
piecewise-far-field sub-channel (in normalized-frequency form with half-wavelength spacing
$d = \frac{c}{2 f_c}$, wavenumber $k_m = \frac{2\pi f_m}{c}$, and frequency ratio
$\eta_m = \frac{f_m}{f_c}$) and the $k$-th sub-array beamforming vector. -/
noncomputable def pdfSubInner (r θ c f_c f_m : ℝ) (K P k : ℕ) (r_delay β_phase : ℝ) : ℂ :=
  ∑ p : Fin P,
    Complex.exp
        (-Complex.I * ((wavenumber c f_m * subarrayDist r θ (c / (2 * f_c)) K P k : ℝ) : ℂ)) *
      Complex.exp
        (Complex.I *
          ((Real.pi * (f_m / f_c) * delta P p *
            subarraySinTheta r θ (c / (2 * f_c)) K P k : ℝ) : ℂ)) *
      pdfSubBeamformer P (wavenumber c f_m) r_delay β_phase p

theorem pdfSubInner_def (r θ c f_c f_m : ℝ) (K P k : ℕ) (r_delay β_phase : ℝ) :
    pdfSubInner r θ c f_c f_m K P k r_delay β_phase =
      ∑ p : Fin P,
        Complex.exp
            (-Complex.I *
              ((wavenumber c f_m * subarrayDist r θ (c / (2 * f_c)) K P k : ℝ) : ℂ)) *
          Complex.exp
            (Complex.I *
              ((Real.pi * (f_m / f_c) * delta P p *
                subarraySinTheta r θ (c / (2 * f_c)) K P k : ℝ) : ℂ)) *
          pdfSubBeamformer P (wavenumber c f_m) r_delay β_phase p := by rfl

/-- Equivalence of `pdfSubInner` with the inner product against `piecewiseFarFieldSubchannel`
when $c \ne 0$ and $f_c \ne 0$. -/
theorem pdfSubInner_eq_sum_piecewiseFarFieldSubchannel (r θ c f_c f_m : ℝ) (K P k : ℕ)
    (r_delay β_phase : ℝ) (hc : c ≠ 0) (hf_c : f_c ≠ 0) :
    pdfSubInner r θ c f_c f_m K P k r_delay β_phase =
      ∑ p : Fin P,
        piecewiseFarFieldSubchannel r θ (c / (2 * f_c)) (wavenumber c f_m) K P k p *
          pdfSubBeamformer P (wavenumber c f_m) r_delay β_phase p := by
  unfold pdfSubInner
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [piecewiseFarFieldSubchannel_eq_eta r θ c f_c f_m K P k p hc hf_c]

/-- Factored phased-sum representation of the $k$-th sub-array inner product:
$\tilde{\mathbf{h}}_m^{(k)} \mathbf{w}_m^{(k)} =
e^{-j k_m (r_k' + r_k)} \sum_{p=0}^{P-1}
e^{j \delta_P^{(p)} \pi (\beta_k' + \eta_m \sin\theta_k)}$. -/
theorem pdfSubInner_eq_exp_mul_sum (r θ c f_c f_m : ℝ) (K P k : ℕ) (r_delay β_phase : ℝ) :
    pdfSubInner r θ c f_c f_m K P k r_delay β_phase =
      Complex.exp
          (-Complex.I *
            ((wavenumber c f_m *
              (r_delay + subarrayDist r θ (c / (2 * f_c)) K P k) : ℝ) : ℂ)) *
        ∑ p : Fin P,
          Complex.exp
            (Complex.I *
              ((delta P p * Real.pi *
                (β_phase +
                  (f_m / f_c) * subarraySinTheta r θ (c / (2 * f_c)) K P k) : ℝ) : ℂ)) := by
  unfold pdfSubInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [pdfSubBeamformer_apply]
  have h1 :
      Complex.exp
          (-Complex.I *
            ((wavenumber c f_m * subarrayDist r θ (c / (2 * f_c)) K P k : ℝ) : ℂ)) *
        Complex.exp
          (Complex.I *
            ((Real.pi * (f_m / f_c) * delta P p *
              subarraySinTheta r θ (c / (2 * f_c)) K P k : ℝ) : ℂ)) *
        (Complex.exp (-Complex.I * ((wavenumber c f_m * r_delay : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((Real.pi * delta P p * β_phase : ℝ) : ℂ))) =
      (Complex.exp
          (-Complex.I *
            ((wavenumber c f_m * subarrayDist r θ (c / (2 * f_c)) K P k : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((wavenumber c f_m * r_delay : ℝ) : ℂ))) *
      (Complex.exp
          (Complex.I *
            ((Real.pi * (f_m / f_c) * delta P p *
              subarraySinTheta r θ (c / (2 * f_c)) K P k : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Real.pi * delta P p * β_phase : ℝ) : ℂ))) := by ring
  rw [h1, ← Complex.exp_add, ← Complex.exp_add]
  congr 2 <;> · push_cast; ring

/-- Closed-form Dirichlet-sinc evaluation of the $k$-th sub-array inner product: for $0 < P$ and
$|\beta_k' + \eta_m \sin\theta_k| < 2$,
$\tilde{\mathbf{h}}_m^{(k)} \mathbf{w}_m^{(k)} =
P e^{-j k_m (r_k' + r_k)} \Xi_P(\beta_k' + \eta_m \sin\theta_k)$. -/
theorem pdfSubInner_eq_dirichletSinc {P : ℕ} (hP : 0 < P) (r θ c f_c f_m : ℝ) (K k : ℕ)
    (r_delay β_phase : ℝ)
    (hβ : |β_phase + (f_m / f_c) * subarraySinTheta r θ (c / (2 * f_c)) K P k| < 2) :
    pdfSubInner r θ c f_c f_m K P k r_delay β_phase =
      (P : ℂ) *
        Complex.exp
          (-Complex.I *
            ((wavenumber c f_m *
              (r_delay + subarrayDist r θ (c / (2 * f_c)) K P k) : ℝ) : ℂ)) *
        (dirichletSinc P
          (β_phase + (f_m / f_c) * subarraySinTheta r θ (c / (2 * f_c)) K P k) : ℂ) := by
  rw [pdfSubInner_eq_exp_mul_sum]
  have hP_ne : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hP)
  have hsum := sum_cexp_delta_eq_dirichletSinc hP hβ
  have hsum' :
      ∑ p : Fin P,
          Complex.exp
            (Complex.I *
              ((delta P p * Real.pi *
                (β_phase +
                  (f_m / f_c) * subarraySinTheta r θ (c / (2 * f_c)) K P k) : ℝ) : ℂ)) =
        (P : ℂ) *
          (dirichletSinc P
            (β_phase + (f_m / f_c) * subarraySinTheta r θ (c / (2 * f_c)) K P k) : ℂ) := by
    rw [← hsum, ← mul_assoc, mul_inv_cancel₀ hP_ne, one_mul]
  rw [hsum']
  ring

/-- Normalized beamforming gain $G_m = \frac{1}{K} \left|\sum_{k=0}^{K-1} e^{-j k_m (r_k' + r_k)}
\Xi_P(\beta_k' + \eta_m \sin\theta_k)\right|$ achieved by the phase-delay focusing method at
frequency $f_m$. -/
noncomputable def pdfGain (r θ c f_c f_m : ℝ) (K P : ℕ) (r_delay β_phase : Fin K → ℝ) : ℝ :=
  (K : ℝ)⁻¹ *
    ‖∑ k : Fin K,
      Complex.exp
        (-Complex.I *
          ((wavenumber c f_m *
            (r_delay k + subarrayDist r θ (c / (2 * f_c)) K P k) : ℝ) : ℂ)) *
        (dirichletSinc P
          (β_phase k + (f_m / f_c) * subarraySinTheta r θ (c / (2 * f_c)) K P k) : ℂ)‖

theorem pdfGain_def (r θ c f_c f_m : ℝ) (K P : ℕ) (r_delay β_phase : Fin K → ℝ) :
    pdfGain r θ c f_c f_m K P r_delay β_phase =
      (K : ℝ)⁻¹ *
        ‖∑ k : Fin K,
          Complex.exp
            (-Complex.I *
              ((wavenumber c f_m *
                (r_delay k + subarrayDist r θ (c / (2 * f_c)) K P k) : ℝ) : ℂ)) *
            (dirichletSinc P
              (β_phase k + (f_m / f_c) * subarraySinTheta r θ (c / (2 * f_c)) K P k) : ℂ)‖ := by
  rfl

/-- Normalized array gain identity: for $0 < P$ and $|\beta_k' + \eta_m \sin\theta_k| < 2$ across
all sub-arrays $k$, the normalized magnitude $\frac{1}{K P} \left|\sum_{k=0}^{K-1}
\tilde{\mathbf{h}}_m^{(k)} \mathbf{w}_m^{(k)}\right|$ equals `pdfGain`. -/
theorem norm_sum_pdfSubInner_eq_pdfGain {K P : ℕ} (hP : 0 < P) (r θ c f_c f_m : ℝ)
    (r_delay β_phase : Fin K → ℝ)
    (hβ : ∀ k : Fin K,
      |β_phase k + (f_m / f_c) * subarraySinTheta r θ (c / (2 * f_c)) K P k| < 2) :
    ((K * P : ℕ) : ℝ)⁻¹ *
        ‖∑ k : Fin K, pdfSubInner r θ c f_c f_m K P k (r_delay k) (β_phase k)‖ =
      pdfGain r θ c f_c f_m K P r_delay β_phase := by
  unfold pdfGain
  have hP_ne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hP)
  have hsum :
      ∑ k : Fin K, pdfSubInner r θ c f_c f_m K P k (r_delay k) (β_phase k) =
        (P : ℂ) *
          ∑ k : Fin K,
            Complex.exp
              (-Complex.I *
                ((wavenumber c f_m *
                  (r_delay k + subarrayDist r θ (c / (2 * f_c)) K P k) : ℝ) : ℂ)) *
              (dirichletSinc P
                (β_phase k +
                  (f_m / f_c) * subarraySinTheta r θ (c / (2 * f_c)) K P k) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pdfSubInner_eq_dirichletSinc hP r θ c f_c f_m K k (r_delay k) (β_phase k) (hβ k)]
    ring
  rw [hsum, norm_mul, Complex.norm_natCast, Nat.cast_mul, mul_inv]
  have hcancel : (K : ℝ)⁻¹ * (P : ℝ)⁻¹ * (P : ℝ) = (K : ℝ)⁻¹ := by
    rw [mul_assoc, inv_mul_cancel₀ hP_ne, mul_one]
  rw [← mul_assoc, hcancel]

/-- Full channel inner-product decomposition: for $g_m \ne 0$, $0 < K$, $0 < P$, $c \ne 0$, and
$f_c \ne 0$, the normalized magnitude
$\frac{1}{\sqrt{|g_m|^2 K P}} |\tilde{\mathbf{h}}(f_m) \mathbf{w}_m|$ decomposes into the
sub-array sum $\frac{1}{K P} \left|\sum_{k=0}^{K-1} \tilde{\mathbf{h}}_m^{(k)}
\mathbf{w}_m^{(k)}\right|$. -/
theorem norm_piecewiseFarFieldChannel_mul_pdfBeamformer {K P : ℕ} (hK : 0 < K) (hP : 0 < P)
    {g_m : ℂ} (hg : g_m ≠ 0) (r θ c f_c f_m : ℝ) (r_delay β_phase : Fin K → ℝ)
    (hc : c ≠ 0) (hf_c : f_c ≠ 0) :
    (Real.sqrt (‖g_m‖ ^ 2 * ((K * P : ℕ) : ℝ)))⁻¹ *
        ‖∑ kp : Fin K × Fin P,
          piecewiseFarFieldChannel g_m r θ (c / (2 * f_c)) (wavenumber c f_m) K P kp *
            pdfBeamformer K P (wavenumber c f_m) r_delay β_phase kp‖ =
      ((K * P : ℕ) : ℝ)⁻¹ *
        ‖∑ k : Fin K, pdfSubInner r θ c f_c f_m K P k (r_delay k) (β_phase k)‖ := by
  have hKP_pos : (0 : ℝ) < ((K * P : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hK hP
  have hgm_pos : 0 < ‖g_m‖ := norm_pos_iff.mpr hg
  have hsum :
      ∑ kp : Fin K × Fin P,
          piecewiseFarFieldChannel g_m r θ (c / (2 * f_c)) (wavenumber c f_m) K P kp *
            pdfBeamformer K P (wavenumber c f_m) r_delay β_phase kp =
        g_m * ((1 / Real.sqrt ((K * P : ℕ) : ℝ) : ℝ) : ℂ) *
          ∑ k : Fin K, pdfSubInner r θ c f_c f_m K P k (r_delay k) (β_phase k) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pdfSubInner_eq_sum_piecewiseFarFieldSubchannel r θ c f_c f_m K P k
      (r_delay k) (β_phase k) hc hf_c, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [piecewiseFarFieldChannel_apply, pdfBeamformer_apply]
    ring
  rw [hsum, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.sqrt_mul (sq_nonneg ‖g_m‖),
    Real.sqrt_sq (le_of_lt hgm_pos), mul_inv]
  have hcancel :
      ‖g_m‖⁻¹ * (Real.sqrt ((K * P : ℕ) : ℝ))⁻¹ *
        (‖g_m‖ * (1 / Real.sqrt ((K * P : ℕ) : ℝ))) =
        ((K * P : ℕ) : ℝ)⁻¹ := by
    have h1 : ‖g_m‖⁻¹ * ‖g_m‖ = 1 := inv_mul_cancel₀ (ne_of_gt hgm_pos)
    have h2 :
        (Real.sqrt ((K * P : ℕ) : ℝ))⁻¹ * (Real.sqrt ((K * P : ℕ) : ℝ))⁻¹ =
          ((K * P : ℕ) : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hKP_pos)]
    calc ‖g_m‖⁻¹ * (Real.sqrt ((K * P : ℕ) : ℝ))⁻¹ *
          (‖g_m‖ * (1 / Real.sqrt ((K * P : ℕ) : ℝ)))
        = (‖g_m‖⁻¹ * ‖g_m‖) *
            ((Real.sqrt ((K * P : ℕ) : ℝ))⁻¹ * (Real.sqrt ((K * P : ℕ) : ℝ))⁻¹) := by
          rw [one_div]; ring
      _ = ((K * P : ℕ) : ℝ)⁻¹ := by rw [h1, one_mul, h2]
  rw [← mul_assoc, hcancel]

/-! ### Phase-Shifter Alignment $\beta_k' = -\sin\theta_k$ and Time-Delay Design $r_k' = L - r_k$ -/

/-- Center-frequency sub-array phase-shifter alignment design $\beta_k' = -\sin\theta_k$. -/
noncomputable def pdfPhaseDesign (r θ d : ℝ) (K P : ℕ) : Fin K → ℝ :=
  fun k ↦ -subarraySinTheta r θ d K P k

theorem pdfPhaseDesign_def (r θ d : ℝ) (K P : ℕ) :
    pdfPhaseDesign r θ d K P = fun (k : Fin K) ↦ -subarraySinTheta r θ d K P k := by rfl

@[simp, grind =]
theorem pdfPhaseDesign_apply (r θ d : ℝ) (K P : ℕ) (k : Fin K) :
    pdfPhaseDesign r θ d K P k = -subarraySinTheta r θ d K P k := by rfl

/-- Under the center-frequency phase-shifter alignment $\beta_k' = -\sin\theta_k$ and
$f_m = \mathrm{subcarrierFreq}(f_c, B, M, m)$, the Dirichlet-sinc argument
$\beta_k' + \eta_m \sin\theta_k$ simplifies to $\epsilon_m \sin\theta_k$. -/
theorem pdfPhaseDesign_add_eta_mul_subarraySinTheta (r θ c f_c B : ℝ) (M m K P : ℕ) (k : Fin K) :
    pdfPhaseDesign r θ (c / (2 * f_c)) K P k +
        (subcarrierFreq f_c B M m / f_c) * subarraySinTheta r θ (c / (2 * f_c)) K P k =
      relFreqOffset f_c B M m * subarraySinTheta r θ (c / (2 * f_c)) K P k := by
  rw [pdfPhaseDesign_apply, relFreqOffset_def, freqRatio_def]
  ring

/-- Aligned sub-array inner product under $\beta_k' = -\sin\theta_k$: for $0 < P$ and
$|\epsilon_m \sin\theta_k| < 2$,
$\tilde{\mathbf{h}}_m^{(k)} \mathbf{w}_m^{(k)} =
P e^{-j k_m (r_k' + r_k)} \Xi_P(\epsilon_m \sin\theta_k)$. -/
theorem pdfSubInner_pdfPhaseDesign {P : ℕ} (hP : 0 < P) (r θ c f_c B : ℝ) (M m K : ℕ) (k : Fin K)
    (r_delay : ℝ)
    (hε : |relFreqOffset f_c B M m * subarraySinTheta r θ (c / (2 * f_c)) K P k| < 2) :
    pdfSubInner r θ c f_c (subcarrierFreq f_c B M m) K P k r_delay
        (pdfPhaseDesign r θ (c / (2 * f_c)) K P k) =
      (P : ℂ) *
        Complex.exp
          (-Complex.I *
            ((wavenumber c (subcarrierFreq f_c B M m) *
              (r_delay + subarrayDist r θ (c / (2 * f_c)) K P k) : ℝ) : ℂ)) *
        (dirichletSinc P
          (relFreqOffset f_c B M m * subarraySinTheta r θ (c / (2 * f_c)) K P k) : ℂ) := by
  have hβ :
      |pdfPhaseDesign r θ (c / (2 * f_c)) K P k +
          (subcarrierFreq f_c B M m / f_c) * subarraySinTheta r θ (c / (2 * f_c)) K P k| < 2 := by
    rwa [pdfPhaseDesign_add_eta_mul_subarraySinTheta]
  rw [pdfSubInner_eq_dirichletSinc hP r θ c f_c (subcarrierFreq f_c B M m) K k r_delay
    (pdfPhaseDesign r θ (c / (2 * f_c)) K P k) hβ,
    pdfPhaseDesign_add_eta_mul_subarraySinTheta]

/-- Normalized beamforming gain $G_m = \frac{1}{K} \left|\sum_{k=0}^{K-1} e^{-j k_m (r_k' + r_k)}
\Xi_P(\epsilon_m \sin\theta_k)\right|$ at the $m$-th subcarrier after phase-shifter alignment
$\beta_k' = -\sin\theta_k$. -/
noncomputable def pdfGainAligned (r θ c f_c B : ℝ) (M m K P : ℕ) (r_delay : Fin K → ℝ) : ℝ :=
  (K : ℝ)⁻¹ *
    ‖∑ k : Fin K,
      Complex.exp
        (-Complex.I *
          ((wavenumber c (subcarrierFreq f_c B M m) *
            (r_delay k + subarrayDist r θ (c / (2 * f_c)) K P k) : ℝ) : ℂ)) *
        (dirichletSinc P
          (relFreqOffset f_c B M m * subarraySinTheta r θ (c / (2 * f_c)) K P k) : ℂ)‖

theorem pdfGainAligned_def (r θ c f_c B : ℝ) (M m K P : ℕ) (r_delay : Fin K → ℝ) :
    pdfGainAligned r θ c f_c B M m K P r_delay =
      (K : ℝ)⁻¹ *
        ‖∑ k : Fin K,
          Complex.exp
            (-Complex.I *
              ((wavenumber c (subcarrierFreq f_c B M m) *
                (r_delay k + subarrayDist r θ (c / (2 * f_c)) K P k) : ℝ) : ℂ)) *
            (dirichletSinc P
              (relFreqOffset f_c B M m * subarraySinTheta r θ (c / (2 * f_c)) K P k) : ℂ)‖ := by
  rfl

/-- Substituting $\beta_k' = -\sin\theta_k$ into `pdfGain` at $f_m = \mathrm{subcarrierFreq}$
yields `pdfGainAligned`. -/
@[simp, grind =]
theorem pdfGain_pdfPhaseDesign (r θ c f_c B : ℝ) (M m K P : ℕ) (r_delay : Fin K → ℝ) :
    pdfGain r θ c f_c (subcarrierFreq f_c B M m) K P r_delay
        (pdfPhaseDesign r θ (c / (2 * f_c)) K P) =
      pdfGainAligned r θ c f_c B M m K P r_delay := by
  unfold pdfGain pdfGainAligned
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pdfPhaseDesign_add_eta_mul_subarraySinTheta]

/-- Inter-array time-delay distance parameter design $r_k' = L - r_k$, where $L$ is a global
distance parameter chosen so that $r_k' \ge 0$ for all $k$. -/
noncomputable def pdfDelayDesign (L r θ d : ℝ) (K P : ℕ) : Fin K → ℝ :=
  fun k ↦ L - subarrayDist r θ d K P k

theorem pdfDelayDesign_def (L r θ d : ℝ) (K P : ℕ) :
    pdfDelayDesign L r θ d K P = fun (k : Fin K) ↦ L - subarrayDist r θ d K P k := by rfl

@[simp, grind =]
theorem pdfDelayDesign_apply (L r θ d : ℝ) (K P : ℕ) (k : Fin K) :
    pdfDelayDesign L r θ d K P k = L - subarrayDist r θ d K P k := by rfl

@[grind =]
theorem pdfDelayDesign_add_subarrayDist (L r θ d : ℝ) (K P : ℕ) (k : Fin K) :
    pdfDelayDesign L r θ d K P k + subarrayDist r θ d K P k = L := by
  rw [pdfDelayDesign_apply, sub_add_cancel]

/-- Feasibility of the time-delay distance design: $r_k' = L - r_k \ge 0$ for all $k$ if and only
if $r_k \le L$ for all $k$. -/
theorem pdfDelayDesign_nonneg_iff (L r θ d : ℝ) (K P : ℕ) :
    (∀ k : Fin K, 0 ≤ pdfDelayDesign L r θ d K P k) ↔
      ∀ k : Fin K, subarrayDist r θ d K P k ≤ L := by
  simp [pdfDelayDesign_apply, sub_nonneg]

theorem pdfDelayDesign_nonneg {L r θ d : ℝ} {K P : ℕ}
    (hL : ∀ k : Fin K, subarrayDist r θ d K P k ≤ L) (k : Fin K) :
    0 ≤ pdfDelayDesign L r θ d K P k :=
  (pdfDelayDesign_nonneg_iff L r θ d K P).mpr hL k

/-- Under both $\beta_k' = -\sin\theta_k$ and $r_k' = L - r_k$, the $k$-th sub-array inner product
evaluates to $P e^{-j k_m L} \Xi_P(\epsilon_m \sin\theta_k)$ whenever $0 < P$ and
$|\epsilon_m \sin\theta_k| < 2$. -/
theorem pdfSubInner_pdfDelayDesign {P : ℕ} (hP : 0 < P) (L r θ c f_c B : ℝ) (M m K : ℕ)
    (k : Fin K)
    (hε : |relFreqOffset f_c B M m * subarraySinTheta r θ (c / (2 * f_c)) K P k| < 2) :
    pdfSubInner r θ c f_c (subcarrierFreq f_c B M m) K P k
        (pdfDelayDesign L r θ (c / (2 * f_c)) K P k)
        (pdfPhaseDesign r θ (c / (2 * f_c)) K P k) =
      (P : ℂ) *
        Complex.exp (-Complex.I * ((wavenumber c (subcarrierFreq f_c B M m) * L : ℝ) : ℂ)) *
        (dirichletSinc P
          (relFreqOffset f_c B M m * subarraySinTheta r θ (c / (2 * f_c)) K P k) : ℂ) := by
  rw [pdfSubInner_pdfPhaseDesign hP r θ c f_c B M m K k
    (pdfDelayDesign L r θ (c / (2 * f_c)) K P k) hε,
    pdfDelayDesign_add_subarrayDist]

private theorem abs_relFreqOffset_mul_subarraySinTheta_le {f_c B : ℝ} {M m : ℕ}
    (r θ d : ℝ) (K P k : ℕ) {b : ℝ} (hε : |relFreqOffset f_c B M m| ≤ b) :
    |relFreqOffset f_c B M m * subarraySinTheta r θ d K P k| ≤ b := by
  rw [abs_mul]
  calc |relFreqOffset f_c B M m| * |subarraySinTheta r θ d K P k|
      ≤ |relFreqOffset f_c B M m| * 1 :=
        mul_le_mul_of_nonneg_left (abs_subarraySinTheta_le_one r θ d K P k) (abs_nonneg _)
    _ = |relFreqOffset f_c B M m| := mul_one _
    _ ≤ b := hε

private theorem norm_cexp_neg_I_mul_ofReal (x : ℝ) :
    ‖Complex.exp (-Complex.I * (x : ℂ))‖ = 1 := by
  have h : -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Exact per-subcarrier beamforming gain achieved by the time-delay design $r_k' = L - r_k$:
when $0 < P$ and $|\epsilon_m| \le \frac{2}{P}$, all sub-array arguments $\epsilon_m \sin\theta_k$
lie in the main lobe of $\Xi_P$ and
$G_m = \frac{1}{K} \sum_{k=0}^{K-1} \Xi_P(\epsilon_m \sin\theta_k)$. -/
theorem pdfGainAligned_pdfDelayDesign {P : ℕ} (hP : 0 < P) (L r θ c f_c B : ℝ) (M m K : ℕ)
    (hε : |relFreqOffset f_c B M m| ≤ 2 / (P : ℝ)) :
    pdfGainAligned r θ c f_c B M m K P (pdfDelayDesign L r θ (c / (2 * f_c)) K P) =
      (K : ℝ)⁻¹ *
        ∑ k : Fin K,
          dirichletSinc P
            (relFreqOffset f_c B M m * subarraySinTheta r θ (c / (2 * f_c)) K P k) := by
  unfold pdfGainAligned
  have hnonneg :
      ∀ k : Fin K,
        0 ≤ dirichletSinc P
          (relFreqOffset f_c B M m * subarraySinTheta r θ (c / (2 * f_c)) K P k) :=
    fun k ↦ dirichletSinc_nonneg_of_abs_le hP
      (abs_relFreqOffset_mul_subarraySinTheta_le r θ (c / (2 * f_c)) K P k hε)
  have hsum_nonneg :
      0 ≤ ∑ k : Fin K,
        dirichletSinc P
          (relFreqOffset f_c B M m * subarraySinTheta r θ (c / (2 * f_c)) K P k) :=
    Finset.sum_nonneg fun k _ ↦ hnonneg k
  have hsum :
      ∑ k : Fin K,
          Complex.exp
            (-Complex.I *
              ((wavenumber c (subcarrierFreq f_c B M m) *
                (pdfDelayDesign L r θ (c / (2 * f_c)) K P k +
                  subarrayDist r θ (c / (2 * f_c)) K P k) : ℝ) : ℂ)) *
            (dirichletSinc P
              (relFreqOffset f_c B M m * subarraySinTheta r θ (c / (2 * f_c)) K P k) : ℂ) =
        Complex.exp (-Complex.I * ((wavenumber c (subcarrierFreq f_c B M m) * L : ℝ) : ℂ)) *
          ((∑ k : Fin K,
            dirichletSinc P
              (relFreqOffset f_c B M m * subarraySinTheta r θ (c / (2 * f_c)) K P k) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pdfDelayDesign_add_subarrayDist]
  rw [hsum, norm_mul, norm_cexp_neg_I_mul_ofReal, one_mul, Complex.norm_real,
    Real.norm_of_nonneg hsum_nonneg]

/-- Per-subcarrier upper bound on the aligned beamforming gain: when $0 < P$ and
$|\epsilon_m| \le \frac{2}{P}$, for any time-delay parameter vector $r'$,
$G_m(r') \le \frac{1}{K} \sum_{k=0}^{K-1} \Xi_P(\epsilon_m \sin\theta_k)$. -/
theorem pdfGainAligned_le {P : ℕ} (hP : 0 < P) (r θ c f_c B : ℝ) (M m K : ℕ)
    (r_delay : Fin K → ℝ) (hε : |relFreqOffset f_c B M m| ≤ 2 / (P : ℝ)) :
    pdfGainAligned r θ c f_c B M m K P r_delay ≤
      (K : ℝ)⁻¹ *
        ∑ k : Fin K,
          dirichletSinc P
            (relFreqOffset f_c B M m * subarraySinTheta r θ (c / (2 * f_c)) K P k) := by
  unfold pdfGainAligned
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg K))
  calc ‖∑ k : Fin K,
        Complex.exp
          (-Complex.I *
            ((wavenumber c (subcarrierFreq f_c B M m) *
              (r_delay k + subarrayDist r θ (c / (2 * f_c)) K P k) : ℝ) : ℂ)) *
          (dirichletSinc P
            (relFreqOffset f_c B M m * subarraySinTheta r θ (c / (2 * f_c)) K P k) : ℂ)‖
      ≤ ∑ k : Fin K,
          ‖Complex.exp
            (-Complex.I *
              ((wavenumber c (subcarrierFreq f_c B M m) *
                (r_delay k + subarrayDist r θ (c / (2 * f_c)) K P k) : ℝ) : ℂ)) *
            (dirichletSinc P
              (relFreqOffset f_c B M m * subarraySinTheta r θ (c / (2 * f_c)) K P k) : ℂ)‖ :=
        norm_sum_le _ _
    _ = ∑ k : Fin K,
          dirichletSinc P
            (relFreqOffset f_c B M m * subarraySinTheta r θ (c / (2 * f_c)) K P k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hnonneg := dirichletSinc_nonneg_of_abs_le hP
          (abs_relFreqOffset_mul_subarraySinTheta_le r θ (c / (2 * f_c)) K P k hε)
        rw [norm_mul, norm_cexp_neg_I_mul_ofReal, one_mul, Complex.norm_real,
          Real.norm_of_nonneg hnonneg]

/-- Multi-carrier average beamforming gain objective
$\frac{1}{M} \sum_{m=0}^{M-1} G_m(r') =
\frac{1}{M K} \sum_{m=0}^{M-1} \left|\sum_{k=0}^{K-1} e^{-j k_m (r_k' + r_k)}
\Xi_P(\epsilon_m \sin\theta_k)\right|$. -/
noncomputable def pdfAverageObjective (r θ c f_c B : ℝ) (M K P : ℕ)
    (r_delay : Fin K → ℝ) : ℝ :=
  (M : ℝ)⁻¹ * ∑ m : Fin M, pdfGainAligned r θ c f_c B M m K P r_delay

theorem pdfAverageObjective_def (r θ c f_c B : ℝ) (M K P : ℕ) (r_delay : Fin K → ℝ) :
    pdfAverageObjective r θ c f_c B M K P r_delay =
      (M : ℝ)⁻¹ * ∑ m : Fin M, pdfGainAligned r θ c f_c B M m K P r_delay := by rfl

/-- Exact multi-carrier average beamforming gain under the time-delay design $r_k' = L - r_k$ when
$0 < P$ and $|\epsilon_m| \le \frac{2}{P}$ for all $m$:
$\frac{1}{M} \sum_{m=0}^{M-1} G_m =
\frac{1}{M K} \sum_{m=0}^{M-1} \sum_{k=0}^{K-1} \Xi_P(\epsilon_m \sin\theta_k)$. -/
theorem pdfAverageObjective_pdfDelayDesign {P : ℕ} (hP : 0 < P) (L r θ c f_c B : ℝ) (M K : ℕ)
    (hε : ∀ m : Fin M, |relFreqOffset f_c B M m| ≤ 2 / (P : ℝ)) :
    pdfAverageObjective r θ c f_c B M K P (pdfDelayDesign L r θ (c / (2 * f_c)) K P) =
      ((M : ℝ) * (K : ℝ))⁻¹ *
        ∑ m : Fin M, ∑ k : Fin K,
          dirichletSinc P
            (relFreqOffset f_c B M m * subarraySinTheta r θ (c / (2 * f_c)) K P k) := by
  unfold pdfAverageObjective
  have hcongr :
      ∑ m : Fin M,
          pdfGainAligned r θ c f_c B M m K P (pdfDelayDesign L r θ (c / (2 * f_c)) K P) =
        (K : ℝ)⁻¹ *
          ∑ m : Fin M, ∑ k : Fin K,
            dirichletSinc P
              (relFreqOffset f_c B M m * subarraySinTheta r θ (c / (2 * f_c)) K P k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦
      pdfGainAligned_pdfDelayDesign hP L r θ c f_c B M m K (hε m)
  rw [hcongr, ← mul_assoc, mul_inv]

/-- Upper bound on the multi-carrier average beamforming gain across arbitrary delay vectors $r'$
when $0 < P$ and $|\epsilon_m| \le \frac{2}{P}$ for all $m$. -/
theorem pdfAverageObjective_le {P : ℕ} (hP : 0 < P) (r θ c f_c B : ℝ) (M K : ℕ)
    (r_delay : Fin K → ℝ) (hε : ∀ m : Fin M, |relFreqOffset f_c B M m| ≤ 2 / (P : ℝ)) :
    pdfAverageObjective r θ c f_c B M K P r_delay ≤
      ((M : ℝ) * (K : ℝ))⁻¹ *
        ∑ m : Fin M, ∑ k : Fin K,
          dirichletSinc P
            (relFreqOffset f_c B M m * subarraySinTheta r θ (c / (2 * f_c)) K P k) := by
  unfold pdfAverageObjective
  rw [mul_inv, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg M))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun m _ ↦ pdfGainAligned_le hP r θ c f_c B M m K r_delay (hε m)

/-- Global multi-carrier optimality of the frequency-independent time-delay design
$r_k' = L - r_k$: when $0 < P$, $|\epsilon_m| \le \frac{2}{P}$ for all $m$, and $r_k \le L$ for
all $k$, the delay vector $r_k' = L - r_k$ is non-negative, maximizes the multi-carrier average
beamforming gain over all delay vectors, and achieves the optimal value
$\frac{1}{M K} \sum_{m=0}^{M-1} \sum_{k=0}^{K-1} \Xi_P(\epsilon_m \sin\theta_k)$. -/
theorem lemma1_optimal_delay {P : ℕ} (hP : 0 < P) (L r θ c f_c B : ℝ) (M K : ℕ)
    (hε : ∀ m : Fin M, |relFreqOffset f_c B M m| ≤ 2 / (P : ℝ))
    (hL : ∀ k : Fin K, subarrayDist r θ (c / (2 * f_c)) K P k ≤ L) :
    (∀ k : Fin K, 0 ≤ pdfDelayDesign L r θ (c / (2 * f_c)) K P k) ∧
      (∀ r_delay : Fin K → ℝ,
        pdfAverageObjective r θ c f_c B M K P r_delay ≤
          pdfAverageObjective r θ c f_c B M K P
            (pdfDelayDesign L r θ (c / (2 * f_c)) K P)) ∧
      pdfAverageObjective r θ c f_c B M K P (pdfDelayDesign L r θ (c / (2 * f_c)) K P) =
        ((M : ℝ) * (K : ℝ))⁻¹ *
          ∑ m : Fin M, ∑ k : Fin K,
            dirichletSinc P
              (relFreqOffset f_c B M m * subarraySinTheta r θ (c / (2 * f_c)) K P k) := by
  refine ⟨pdfDelayDesign_nonneg hL, fun r_delay ↦ ?_,
    pdfAverageObjective_pdfDelayDesign hP L r θ c f_c B M K hε⟩
  rw [pdfAverageObjective_pdfDelayDesign hP L r θ c f_c B M K hε]
  exact pdfAverageObjective_le hP r θ c f_c B M K r_delay hε

/-! ### Section III-C: Quadratic Fitting of $\Xi_P(a b)$ and Factored Gain Approximation -/

/-- Two-variable quadratic fitting function
$1 - \left(1 - \Xi_P\left(\frac{B}{2 f_c}\right)\right) \frac{a^2}{(B / (2 f_c))^2} b^2$
approximating $\Xi_P(a b)$ for $|a| \le \frac{B}{2 f_c}$ and $|b| \le 1$. -/
noncomputable def dirichletSincQuadFit (P : ℕ) (B f_c a b : ℝ) : ℝ :=
  1 - (1 - dirichletSinc P (B / (2 * f_c))) * (a ^ 2 / (B / (2 * f_c)) ^ 2) * b ^ 2

theorem dirichletSincQuadFit_def (P : ℕ) (B f_c a b : ℝ) :
    dirichletSincQuadFit P B f_c a b =
      1 - (1 - dirichletSinc P (B / (2 * f_c))) * (a ^ 2 / (B / (2 * f_c)) ^ 2) * b ^ 2 := by
  rfl

@[simp, grind =]
theorem dirichletSincQuadFit_zero_left (P : ℕ) (B f_c b : ℝ) :
    dirichletSincQuadFit P B f_c 0 b = 1 := by
  simp [dirichletSincQuadFit]

@[simp, grind =]
theorem dirichletSincQuadFit_zero_right (P : ℕ) (B f_c a : ℝ) :
    dirichletSincQuadFit P B f_c a 0 = 1 := by
  simp [dirichletSincQuadFit]

/-- Five-point exact interpolation property of `dirichletSincQuadFit` on the fitting nodes
$(0, 0)$, $(\frac{B}{2 f_c}, 1)$, $(\frac{B}{2 f_c}, -1)$, $(-\frac{B}{2 f_c}, 1)$, and
$(-\frac{B}{2 f_c}, -1)$ when $B \ne 0$ and $f_c \ne 0$. -/
theorem dirichletSincQuadFit_interp (P : ℕ) {B f_c : ℝ} (hB : B ≠ 0) (hf_c : f_c ≠ 0) :
    dirichletSincQuadFit P B f_c 0 0 = dirichletSinc P (0 * 0) ∧
      dirichletSincQuadFit P B f_c (B / (2 * f_c)) 1 =
        dirichletSinc P ((B / (2 * f_c)) * 1) ∧
      dirichletSincQuadFit P B f_c (B / (2 * f_c)) (-1) =
        dirichletSinc P ((B / (2 * f_c)) * (-1)) ∧
      dirichletSincQuadFit P B f_c (-(B / (2 * f_c))) 1 =
        dirichletSinc P (-(B / (2 * f_c)) * 1) ∧
      dirichletSincQuadFit P B f_c (-(B / (2 * f_c))) (-1) =
        dirichletSinc P (-(B / (2 * f_c)) * (-1)) := by
  have hratio_ne : B / (2 * f_c) ≠ 0 := div_ne_zero hB (mul_ne_zero two_ne_zero hf_c)
  have hsq_ne : (B / (2 * f_c)) ^ 2 ≠ 0 := pow_ne_zero 2 hratio_ne
  refine ⟨by simp, ?_, ?_, ?_, ?_⟩
  · unfold dirichletSincQuadFit; rw [div_self hsq_ne, mul_one (B / (2 * f_c))]; ring
  · unfold dirichletSincQuadFit
    rw [div_self hsq_ne, mul_neg, mul_one (B / (2 * f_c)), dirichletSinc_neg]; ring
  · unfold dirichletSincQuadFit
    rw [neg_sq, div_self hsq_ne, mul_one (-(B / (2 * f_c))), dirichletSinc_neg]; ring
  · unfold dirichletSincQuadFit
    rw [neg_sq, div_self hsq_ne, neg_mul_neg, mul_one (B / (2 * f_c))]; ring

/-- Factored quadratic approximation of the multi-carrier average beamforming gain separating the
wideband frequency sum $\sum_{m=0}^{M-1} \frac{\epsilon_m^2}{(B / (2 f_c))^2}$ from the near-field
spatial direction sum $\sum_{k=0}^{K-1} \sin^2\theta_k$. -/
noncomputable def lemma2ApproxGain (r θ d B f_c : ℝ) (M K P : ℕ) : ℝ :=
  1 -
    (1 - dirichletSinc P (B / (2 * f_c))) / ((M : ℝ) * (K : ℝ)) *
      (∑ m : Fin M, (relFreqOffset f_c B M m) ^ 2 / (B / (2 * f_c)) ^ 2) *
      (∑ k : Fin K, (subarraySinTheta r θ d K P k) ^ 2)

theorem lemma2ApproxGain_def (r θ d B f_c : ℝ) (M K P : ℕ) :
    lemma2ApproxGain r θ d B f_c M K P =
      1 -
        (1 - dirichletSinc P (B / (2 * f_c))) / ((M : ℝ) * (K : ℝ)) *
          (∑ m : Fin M, (relFreqOffset f_c B M m) ^ 2 / (B / (2 * f_c)) ^ 2) *
          (∑ k : Fin K, (subarraySinTheta r θ d K P k) ^ 2) := by rfl

/-- Averaging the two-variable quadratic Dirichlet-sinc approximation over all $M$ sub-carriers
and $K$ sub-arrays yields the factored expression `lemma2ApproxGain` whenever $0 < M$ and
$0 < K$. -/
theorem lemma2_average_gain_approx_eq {M K : ℕ} (hM : 0 < M) (hK : 0 < K)
    (r θ d B f_c : ℝ) (P : ℕ) :
    ((M : ℝ) * (K : ℝ))⁻¹ *
        ∑ m : Fin M, ∑ k : Fin K,
          dirichletSincQuadFit P B f_c
            (relFreqOffset f_c B M m) (subarraySinTheta r θ d K P k) =
      lemma2ApproxGain r θ d B f_c M K P := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  unfold dirichletSincQuadFit lemma2ApproxGain
  have hinner :
      ∀ m : Fin M,
        ∑ k : Fin K,
          (1 -
            (1 - dirichletSinc P (B / (2 * f_c))) *
              ((relFreqOffset f_c B M m) ^ 2 / (B / (2 * f_c)) ^ 2) *
              (subarraySinTheta r θ d K P k) ^ 2) =
          (K : ℝ) -
            (1 - dirichletSinc P (B / (2 * f_c))) *
              ((relFreqOffset f_c B M m) ^ 2 / (B / (2 * f_c)) ^ 2) *
              ∑ k : Fin K, (subarraySinTheta r θ d K P k) ^ 2 := by
    intro m; rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; simp
  rw [Finset.sum_congr rfl fun m _ ↦ hinner m, Finset.sum_sub_distrib]
  have hconst : ∑ _m : Fin M, (K : ℝ) = (M : ℝ) * (K : ℝ) := by simp
  have houter :
      ∑ m : Fin M,
        (1 - dirichletSinc P (B / (2 * f_c))) *
          ((relFreqOffset f_c B M m) ^ 2 / (B / (2 * f_c)) ^ 2) *
          (∑ k : Fin K, (subarraySinTheta r θ d K P k) ^ 2) =
        (1 - dirichletSinc P (B / (2 * f_c))) *
          (∑ m : Fin M, (relFreqOffset f_c B M m) ^ 2 / (B / (2 * f_c)) ^ 2) *
          (∑ k : Fin K, (subarraySinTheta r θ d K P k) ^ 2) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [hconst, houter]
  field_simp

/-! ### Section III-C: Analytical Average Beamforming Gain, Wideband Loss, and Geometry Loss -/

/-- Wideband loss factor $\gamma(B, f_c, P) = \frac{1 - \Xi_P(B / (2 f_c))}{3}$ caused by
frequency-independent phase-shifter beamforming within each $P$-element sub-array. -/
noncomputable def widebandLoss (B f_c : ℝ) (P : ℕ) : ℝ :=
  (1 - dirichletSinc P (B / (2 * f_c))) / 3

theorem widebandLoss_def (B f_c : ℝ) (P : ℕ) :
    widebandLoss B f_c P = (1 - dirichletSinc P (B / (2 * f_c))) / 3 := by rfl

@[simp, grind =]
theorem widebandLoss_zero_left (f_c : ℝ) (P : ℕ) : widebandLoss 0 f_c P = 0 := by
  simp [widebandLoss]

@[simp, grind =]
theorem widebandLoss_one (B f_c : ℝ) : widebandLoss B f_c 1 = 0 := by
  simp [widebandLoss]

/-- Non-negativity of the wideband loss factor $\gamma(B, f_c, P) \ge 0$ when $0 < P$ and
$|B / (2 f_c)| \le \frac{2}{P}$. -/
theorem widebandLoss_nonneg {P : ℕ} (hP : 0 < P) {B f_c : ℝ}
    (hB : |B / (2 * f_c)| ≤ 2 / (P : ℝ)) :
    0 ≤ widebandLoss B f_c P := by
  unfold widebandLoss
  have hle : dirichletSinc P (B / (2 * f_c)) ≤ 1 := dirichletSinc_le_one_of_abs_le hP hB
  linarith

/-- Upper bound $\gamma(B, f_c, P) \le \frac{1}{3}$ on the main lobe $|B / (2 f_c)| \le \frac{2}{P}$
for $0 < P$. -/
theorem widebandLoss_le_one_third {P : ℕ} (hP : 0 < P) {B f_c : ℝ}
    (hB : |B / (2 * f_c)| ≤ 2 / (P : ℝ)) :
    widebandLoss B f_c P ≤ 1 / 3 := by
  unfold widebandLoss
  have hge : 0 ≤ dirichletSinc P (B / (2 * f_c)) := dirichletSinc_nonneg_of_abs_le hP hB
  linarith

/-- Geometry loss factor
$\xi(r, \theta, D) = 1 - \frac{r \cos\theta}{D} \left(\pi \mathbb{I}_{2r \le D} +
\arctan \frac{D r \cos\theta}{r^2 - \frac{1}{4} D^2}\right)$
capturing the near-field and far-field spatial variation of sub-array angles across aperture $D$. -/
noncomputable def geometryLoss (r θ D : ℝ) : ℝ :=
  1 -
    (r * Real.cos θ / D) *
      ((if 2 * r ≤ D then Real.pi else 0) +
        Real.arctan (D * r * Real.cos θ / (r ^ 2 - (1 / 4 : ℝ) * D ^ 2)))

theorem geometryLoss_def (r θ D : ℝ) :
    geometryLoss r θ D =
      1 -
        (r * Real.cos θ / D) *
          ((if 2 * r ≤ D then Real.pi else 0) +
            Real.arctan (D * r * Real.cos θ / (r ^ 2 - (1 / 4 : ℝ) * D ^ 2))) := by rfl

/-- Expression for the geometry loss factor in the outer region $D < 2 r$ ($r > \frac{1}{2} D$). -/
theorem geometryLoss_of_lt {r D : ℝ} (θ : ℝ) (hr : D < 2 * r) :
    geometryLoss r θ D =
      1 -
        (r * Real.cos θ / D) *
          Real.arctan (D * r * Real.cos θ / (r ^ 2 - (1 / 4 : ℝ) * D ^ 2)) := by
  unfold geometryLoss; split_ifs with h; · linarith
  · ring

/-- Expression for the geometry loss factor in the inner region $2 r \le D$
($r \le \frac{1}{2} D$). -/
theorem geometryLoss_of_le {r D : ℝ} (θ : ℝ) (hr : 2 * r ≤ D) :
    geometryLoss r θ D =
      1 -
        (r * Real.cos θ / D) *
          (Real.pi + Real.arctan (D * r * Real.cos θ / (r ^ 2 - (1 / 4 : ℝ) * D ^ 2))) := by
  unfold geometryLoss; split_ifs with h; · rfl
  · exact False.elim (h hr)

/-- Analytical average beamforming gain
$G \approx 1 - \gamma(B, f_c, P) \xi(r, \theta, D)$ for large $M$ and $K$. -/
noncomputable def analyticalAverageGain (B f_c : ℝ) (P : ℕ) (r θ D : ℝ) : ℝ :=
  1 - widebandLoss B f_c P * geometryLoss r θ D

theorem analyticalAverageGain_def (B f_c : ℝ) (P : ℕ) (r θ D : ℝ) :
    analyticalAverageGain B f_c P r θ D = 1 - widebandLoss B f_c P * geometryLoss r θ D := by
  rfl

/-! ### Closed-Form Subcarrier Frequency Sum -/

private theorem sum_range_cast (n : ℕ) :
    ∑ m ∈ Finset.range n, (m : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private theorem sum_range_sq_cast (n : ℕ) :
    ∑ m ∈ Finset.range n, (m : ℝ) ^ 2 =
      (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Closed-form subcarrier grid sum: for $1 < M$,
$\sum_{m=0}^{M-1} \left(\frac{2}{M - 1} m - 1\right)^2 = \frac{M (M + 1)}{3 (M - 1)}$. -/
theorem sum_subcarrier_offset_sq {M : ℕ} (hM : 1 < M) :
    ∑ m : Fin M, (2 / ((M : ℝ) - 1) * (m : ℝ) - 1) ^ 2 =
      (M : ℝ) * ((M : ℝ) + 1) / (3 * ((M : ℝ) - 1)) := by
  have hM_sub : (M : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    linarith
  rw [Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ (2 / ((M : ℝ) - 1) * (m : ℝ) - 1) ^ 2) M]
  have hexpand :
      ∀ m : ℕ,
        (2 / ((M : ℝ) - 1) * (m : ℝ) - 1) ^ 2 =
          (2 / ((M : ℝ) - 1)) ^ 2 * (m : ℝ) ^ 2 -
            2 * (2 / ((M : ℝ) - 1)) * (m : ℝ) + 1 := fun m ↦ by ring
  rw [Finset.sum_congr rfl fun m _ ↦ hexpand m, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, sum_range_sq_cast, sum_range_cast]
  have hconst : ∑ _m ∈ Finset.range M, (1 : ℝ) = (M : ℝ) := by simp
  rw [hconst]
  field_simp
  ring

/-- Closed-form normalized relative frequency offset sum: for $1 < M$, $B \ne 0$, and $f_c \ne 0$,
$\sum_{m=0}^{M-1} \frac{\epsilon_m^2}{(B / (2 f_c))^2} = \frac{M (M + 1)}{3 (M - 1)}$. -/
theorem sum_relFreqOffset_sq_div {f_c B : ℝ} {M : ℕ} (hM : 1 < M) (hB : B ≠ 0) (hf_c : f_c ≠ 0) :
    ∑ m : Fin M, (relFreqOffset f_c B M m) ^ 2 / (B / (2 * f_c)) ^ 2 =
      (M : ℝ) * ((M : ℝ) + 1) / (3 * ((M : ℝ) - 1)) := by
  have hratio_ne : B / (2 * f_c) ≠ 0 := div_ne_zero hB (mul_ne_zero two_ne_zero hf_c)
  have hsq_ne : (B / (2 * f_c)) ^ 2 ≠ 0 := pow_ne_zero 2 hratio_ne
  have hterm :
      ∀ m : Fin M,
        (relFreqOffset f_c B M m) ^ 2 / (B / (2 * f_c)) ^ 2 =
          (2 / ((M : ℝ) - 1) * (m : ℝ) - 1) ^ 2 := by
    intro m
    rw [relFreqOffset_eq hf_c, mul_pow, mul_div_cancel_left₀ _ hsq_ne]
  rw [Finset.sum_congr rfl fun m _ ↦ hterm m, sum_subcarrier_offset_sq hM]

/-- Exact finite-$M$ deviation of the average subcarrier offset square from its large-$M$ limit
$\frac{1}{3}$: for $1 < M$,
$\frac{1}{M} \cdot \frac{M (M + 1)}{3 (M - 1)} - \frac{1}{3} = \frac{2}{3 (M - 1)}$. -/
theorem avg_subcarrier_offset_sq_sub_one_third {M : ℕ} (hM : 1 < M) :
    (M : ℝ)⁻¹ * ((M : ℝ) * ((M : ℝ) + 1) / (3 * ((M : ℝ) - 1))) - 1 / 3 =
      2 / (3 * ((M : ℝ) - 1)) := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM_sub : (M : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    linarith
  field_simp
  ring

/-- Large-$M$ limit of the average normalized subcarrier offset square:
$\lim_{M \to \infty} \frac{1}{M} \cdot \frac{M (M + 1)}{3 (M - 1)} = \frac{1}{3}$. -/
theorem tendsto_avg_subcarrier_offset_sq :
    Tendsto
      (fun M : ℕ ↦ (M : ℝ)⁻¹ * ((M : ℝ) * ((M : ℝ) + 1) / (3 * ((M : ℝ) - 1))))
      atTop (𝓝 (1 / 3 : ℝ)) := by
  have hsub : Tendsto (fun M : ℕ ↦ ((M : ℝ) - 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop)
  have h1 :
      Tendsto (fun M : ℕ ↦ (1 / 3 : ℝ) + (2 / 3 : ℝ) * ((M : ℝ) - 1)⁻¹)
        atTop (𝓝 ((1 / 3 : ℝ) + (2 / 3 : ℝ) * 0)) :=
    tendsto_const_nhds.add ((tendsto_const_nhds (x := (2 / 3 : ℝ))).mul hsub)
  rw [mul_zero, add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with M hM
  have h := avg_subcarrier_offset_sq_sub_one_third hM
  have h2 : 2 / (3 * ((M : ℝ) - 1)) = (2 / 3 : ℝ) * ((M : ℝ) - 1)⁻¹ := by
    rw [div_eq_mul_inv, mul_inv]; ring
  linarith

/-! ### Closed-Form Spatial Direction Integral and Inverse Tangent Identity -/

/-- Exact rational expression for $\sin^2\theta_k$ when $0 < r \cos\theta$:
$\sin^2\theta_k =
\frac{(r \sin\theta - \delta_K^{(k)} P d)^2}{r^2 + (\delta_K^{(k)} P d)^2 -
2 \delta_K^{(k)} P d r \sin\theta}$. -/
theorem subarraySinTheta_sq_eq {r θ : ℝ} (d : ℝ) (K P k : ℕ) (hx : 0 < r * Real.cos θ) :
    (subarraySinTheta r θ d K P k) ^ 2 =
      (r * Real.sin θ - delta K k * (P : ℝ) * d) ^ 2 /
        (r ^ 2 + (delta K k * (P : ℝ) * d) ^ 2 -
          2 * delta K k * (P : ℝ) * d * r * Real.sin θ) := by
  rw [subarraySinTheta_def, subarrayDist_def, div_pow, Real.sq_sqrt]
  have hpos := subarrayDist_pos d K P k hx
  rw [subarrayDist_def] at hpos
  exact le_of_lt (Real.sqrt_pos.mp hpos)

/-- Continuous spatial integrand
$k \mapsto \frac{(r \sin\theta - k P_d)^2}{r^2 + (k P_d)^2 - 2 k P_d r \sin\theta}$
approximating $\sin^2\theta_k$ across $k \in [-K/2, K/2]$, where $P_d = P d$. -/
noncomputable def spatialSinSqIntegrand (r θ P_d k : ℝ) : ℝ :=
  (r * Real.sin θ - k * P_d) ^ 2 / (r ^ 2 + (k * P_d) ^ 2 - 2 * k * P_d * r * Real.sin θ)

theorem spatialSinSqIntegrand_def (r θ P_d k : ℝ) :
    spatialSinSqIntegrand r θ P_d k =
      (r * Real.sin θ - k * P_d) ^ 2 /
        (r ^ 2 + (k * P_d) ^ 2 - 2 * k * P_d * r * Real.sin θ) := by rfl

/-- Explicit antiderivative
$F(k) = k - \frac{r \cos\theta}{P_d} \arctan\left(\frac{k P_d - r \sin\theta}{r \cos\theta}\right)$
of `spatialSinSqIntegrand`. -/
noncomputable def spatialSinSqAntideriv (r θ P_d k : ℝ) : ℝ :=
  k - (r * Real.cos θ / P_d) * Real.arctan ((k * P_d - r * Real.sin θ) / (r * Real.cos θ))

theorem spatialSinSqAntideriv_def (r θ P_d k : ℝ) :
    spatialSinSqAntideriv r θ P_d k =
      k -
        (r * Real.cos θ / P_d) *
          Real.arctan ((k * P_d - r * Real.sin θ) / (r * Real.cos θ)) := by rfl

private theorem spatial_denom_eq_sum_sq (r θ P_d k : ℝ) :
    r ^ 2 + (k * P_d) ^ 2 - 2 * k * P_d * r * Real.sin θ =
      (r * Real.cos θ) ^ 2 + (k * P_d - r * Real.sin θ) ^ 2 := by
  have h := Real.cos_sq_add_sin_sq θ
  calc r ^ 2 + (k * P_d) ^ 2 - 2 * k * P_d * r * Real.sin θ
      = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) + (k * P_d) ^ 2 -
          2 * k * P_d * r * Real.sin θ := by rw [h, mul_one]
    _ = (r * Real.cos θ) ^ 2 + (k * P_d - r * Real.sin θ) ^ 2 := by ring

private theorem spatial_denom_pos {r θ : ℝ} (P_d k : ℝ) (hx : 0 < r * Real.cos θ) :
    0 < r ^ 2 + (k * P_d) ^ 2 - 2 * k * P_d * r * Real.sin θ := by
  rw [spatial_denom_eq_sum_sq]
  have : 0 < (r * Real.cos θ) ^ 2 := sq_pos_of_pos hx
  have : 0 ≤ (k * P_d - r * Real.sin θ) ^ 2 := sq_nonneg _
  linarith

theorem spatialSinSqIntegrand_nonneg {r θ : ℝ} (P_d k : ℝ) (hx : 0 < r * Real.cos θ) :
    0 ≤ spatialSinSqIntegrand r θ P_d k := by
  unfold spatialSinSqIntegrand
  exact div_nonneg (sq_nonneg _) (le_of_lt (spatial_denom_pos P_d k hx))

private theorem spatial_deriv_algebra {X Y P_d : ℝ} (hX : X ≠ 0) (hPd : P_d ≠ 0)
    (hXY : X ^ 2 + Y ^ 2 ≠ 0) :
    1 - (X / P_d) * (1 / (1 + (Y / X) ^ 2) * (P_d / X)) = (-Y) ^ 2 / (X ^ 2 + Y ^ 2) := by
  field_simp
  ring

/-- Pointwise derivative identity: for $0 < r \cos\theta$ and $P_d \ne 0$, the derivative of
`spatialSinSqAntideriv` with respect to $k$ is `spatialSinSqIntegrand`. -/
theorem hasDerivAt_spatialSinSqAntideriv {r θ P_d : ℝ} (hx : 0 < r * Real.cos θ)
    (hPd : P_d ≠ 0) (k : ℝ) :
    HasDerivAt (spatialSinSqAntideriv r θ P_d) (spatialSinSqIntegrand r θ P_d k) k := by
  unfold spatialSinSqAntideriv spatialSinSqIntegrand
  have hx_ne : r * Real.cos θ ≠ 0 := ne_of_gt hx
  have hsum_pos : 0 < (r * Real.cos θ) ^ 2 + (k * P_d - r * Real.sin θ) ^ 2 := by
    rw [← spatial_denom_eq_sum_sq]; exact spatial_denom_pos P_d k hx
  have hlin :
      HasDerivAt (fun x : ℝ ↦ (x * P_d - r * Real.sin θ) / (r * Real.cos θ))
        (P_d / (r * Real.cos θ)) k := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x * P_d - r * Real.sin θ) P_d k := by
      simpa using (hasDerivAt_id k).mul_const P_d |>.sub_const (r * Real.sin θ)
    exact h1.div_const (r * Real.cos θ)
  have hfull := (hasDerivAt_id k).sub (hlin.arctan.const_mul (r * Real.cos θ / P_d))
  refine hfull.congr_deriv ?_
  rw [spatial_denom_eq_sum_sq, spatial_deriv_algebra hx_ne hPd (ne_of_gt hsum_pos)]
  congr 2
  ring

/-- Closed-form arctangent evaluation of the continuous spatial direction integral: for
$0 < r \cos\theta$, $P_d \ne 0$, and $D = K P_d$,
$\int_{-K/2}^{K/2} \frac{(r \sin\theta - k P_d)^2}{r^2 + (k P_d)^2 - 2 k P_d r \sin\theta} \, dk =
K - \frac{r \cos\theta}{P_d} \left(\arctan \frac{\frac{1}{2} D - r \sin\theta}{r \cos\theta} +
\arctan \frac{\frac{1}{2} D + r \sin\theta}{r \cos\theta}\right)$. -/
theorem spatial_sin_sq_integral_eq_arctan {r θ P_d : ℝ} (K : ℝ)
    (hx : 0 < r * Real.cos θ) (hPd : P_d ≠ 0) :
    ∫ k in -(K / 2)..(K / 2), spatialSinSqIntegrand r θ P_d k =
      K -
        (r * Real.cos θ / P_d) *
          (Real.arctan (((1 / 2 : ℝ) * (K * P_d) - r * Real.sin θ) / (r * Real.cos θ)) +
            Real.arctan (((1 / 2 : ℝ) * (K * P_d) + r * Real.sin θ) / (r * Real.cos θ))) := by
  have hderiv := hasDerivAt_spatialSinSqAntideriv hx hPd
  have hcont : ContinuousOn (spatialSinSqAntideriv r θ P_d) (uIcc (-(K / 2)) (K / 2)) :=
    HasDerivAt.continuousOn fun k _ ↦ hderiv k
  have hint := intervalIntegral.intervalIntegrable_deriv_of_nonneg hcont
    (fun k _ ↦ hderiv k) (fun k _ ↦ spatialSinSqIntegrand_nonneg P_d k hx)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun k _ ↦ hderiv k) hint]
  unfold spatialSinSqAntideriv
  have hleft :
      (-(K / 2) * P_d - r * Real.sin θ) / (r * Real.cos θ) =
        -(((1 / 2 : ℝ) * (K * P_d) + r * Real.sin θ) / (r * Real.cos θ)) := by ring
  have hright :
      (K / 2 * P_d - r * Real.sin θ) / (r * Real.cos θ) =
        ((1 / 2 : ℝ) * (K * P_d) - r * Real.sin θ) / (r * Real.cos θ) := by ring
  rw [hleft, hright, Real.arctan_neg]
  ring

/-- Combined arctangent addition identity on both sides of the $A B = 1$ branch boundary:
when $A + B > 0$ and $A B \ne 1$,
$\arctan A + \arctan B = \pi \mathbb{I}_{1 < A B} + \arctan\left(\frac{A + B}{1 - A B}\right)$. -/
theorem arctan_add_arctan_of_add_pos {A B : ℝ} (hsum : 0 < A + B) (hprod : A * B ≠ 1) :
    Real.arctan A + Real.arctan B =
      (if 1 < A * B then Real.pi else 0) + Real.arctan ((A + B) / (1 - A * B)) := by
  split_ifs with hgt
  · have hA_pos : 0 < A := by
      by_contra hA_le
      push Not at hA_le
      have hB_lt : B < 0 := by
        rcases eq_or_lt_of_le hA_le with rfl | hA_neg
        · rw [zero_mul] at hgt; linarith
        · by_contra hB_ge
          push Not at hB_ge
          have : A * B ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hA_le hB_ge
          linarith
      linarith
    rw [Real.arctan_add_eq_add_pi hgt hA_pos, add_comm]
  · rw [zero_add]
    exact Real.arctan_add (lt_of_le_of_ne (not_lt.mp hgt) hprod)

/-- Evaluation of the continuous spatial direction integral in terms of `geometryLoss`:
for $0 < r$, $0 < \cos\theta$, $0 < K$, $0 < P_d$, $D = K P_d$, and $2 r \ne D$,
$\int_{-K/2}^{K/2} \frac{(r \sin\theta - k P_d)^2}{r^2 + (k P_d)^2 - 2 k P_d r \sin\theta} \, dk =
K \xi(r, \theta, D)$. -/
theorem spatial_sin_sq_integral_eq_geometryLoss {r θ P_d K : ℝ}
    (hr : 0 < r) (hcos : 0 < Real.cos θ) (hK : 0 < K) (hPd : 0 < P_d) (hrD : 2 * r ≠ K * P_d) :
    ∫ k in -(K / 2)..(K / 2), spatialSinSqIntegrand r θ P_d k =
      K * geometryLoss r θ (K * P_d) := by
  have hx : 0 < r * Real.cos θ := mul_pos hr hcos
  rw [spatial_sin_sq_integral_eq_arctan K hx (ne_of_gt hPd)]
  set D := K * P_d
  have hD_pos : 0 < D := mul_pos hK hPd
  have hx_ne : r * Real.cos θ ≠ 0 := ne_of_gt hx
  set A := ((1 / 2 : ℝ) * D - r * Real.sin θ) / (r * Real.cos θ)
  set B := ((1 / 2 : ℝ) * D + r * Real.sin θ) / (r * Real.cos θ)
  have hAB_sum : A + B = D / (r * Real.cos θ) := by dsimp [A, B]; ring
  have hAB_sum_pos : 0 < A + B := by rw [hAB_sum]; exact div_pos hD_pos hx
  have h1_sub_AB : 1 - A * B = (r ^ 2 - (1 / 4 : ℝ) * D ^ 2) / (r * Real.cos θ) ^ 2 := by
    dsimp [A, B]
    have htrig := Real.cos_sq_add_sin_sq θ
    have hr_sq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
          = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = r ^ 2 := by rw [htrig, mul_one]
    field_simp
    linarith
  have hdiff_fac :
      r ^ 2 - (1 / 4 : ℝ) * D ^ 2 = (1 / 4 : ℝ) * (2 * r - D) * (2 * r + D) := by ring
  have hsum_pos : 0 < 2 * r + D := by linarith
  have hdiff_ne : r ^ 2 - (1 / 4 : ℝ) * D ^ 2 ≠ 0 := by
    rw [hdiff_fac]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hrD)) (ne_of_gt hsum_pos)
  have hAB_ne_one : A * B ≠ 1 := by
    intro hAB1
    have h0 : 1 - A * B = 0 := by linarith
    rw [h1_sub_AB, div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · exact hdiff_ne h0
    · exact pow_ne_zero 2 hx_ne h0
  have hquot :
      (A + B) / (1 - A * B) = D * r * Real.cos θ / (r ^ 2 - (1 / 4 : ℝ) * D ^ 2) := by
    rw [hAB_sum, h1_sub_AB]; field_simp
  have hbranch : (1 < A * B) ↔ (2 * r ≤ D) := by
    have h1 : 1 < A * B ↔ 1 - A * B < 0 := by constructor <;> intro h <;> linarith
    have h2 : 1 - A * B < 0 ↔ r ^ 2 - (1 / 4 : ℝ) * D ^ 2 < 0 := by
      rw [h1_sub_AB, div_lt_iff₀ (sq_pos_of_pos hx), zero_mul]
    have h3 : r ^ 2 - (1 / 4 : ℝ) * D ^ 2 < 0 ↔ 2 * r < D := by
      rw [hdiff_fac]
      constructor
      · intro hlt
        by_contra hge
        push Not at hge
        have : 0 ≤ (1 / 4 : ℝ) * (2 * r - D) * (2 * r + D) :=
          mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hge)) (le_of_lt hsum_pos)
        linarith
      · intro hlt
        exact mul_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr hlt)) hsum_pos
    have h4 : 2 * r < D ↔ 2 * r ≤ D := ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle hrD⟩
    exact h1.trans (h2.trans (h3.trans h4))
  have harctan := arctan_add_arctan_of_add_pos hAB_sum_pos hAB_ne_one
  have hif : (if 1 < A * B then Real.pi else 0) = (if 2 * r ≤ D then Real.pi else 0) := by
    simp only [hbranch]
  change K - (r * Real.cos θ / P_d) * (Real.arctan A + Real.arctan B) = K * geometryLoss r θ D
  rw [harctan, hif, hquot]
  unfold geometryLoss
  have hK_ne : K ≠ 0 := ne_of_gt hK
  have hPd_ne : P_d ≠ 0 := ne_of_gt hPd
  change K -
      (r * Real.cos θ / P_d) *
        ((if 2 * r ≤ D then Real.pi else 0) +
          Real.arctan (D * r * Real.cos θ / (r ^ 2 - (1 / 4 : ℝ) * D ^ 2))) =
    K *
      (1 -
        (r * Real.cos θ / (K * P_d)) *
          ((if 2 * r ≤ D then Real.pi else 0) +
            Real.arctan (D * r * Real.cos θ / (r ^ 2 - (1 / 4 : ℝ) * D ^ 2))))
  field_simp

/-- Factored product form of `lemma2ApproxGain` separating the normalized subcarrier frequency
average and the normalized sub-array spatial average. -/
theorem lemma2ApproxGain_eq_prod (r θ d B f_c : ℝ) (M K P : ℕ) :
    lemma2ApproxGain r θ d B f_c M K P =
      1 -
        (1 - dirichletSinc P (B / (2 * f_c))) *
          ((M : ℝ)⁻¹ * ∑ m : Fin M, (relFreqOffset f_c B M m) ^ 2 / (B / (2 * f_c)) ^ 2) *
          ((K : ℝ)⁻¹ * ∑ k : Fin K, (subarraySinTheta r θ d K P k) ^ 2) := by
  unfold lemma2ApproxGain
  ring

/-- Substituting the large-$M$ limit $\frac{1}{3}$ for the normalized frequency sum and the
continuous-$K$ spatial integral $\frac{1}{K} \int_{-K/2}^{K/2}
\frac{(r \sin\theta - k P_d)^2}{r^2 + (k P_d)^2 - 2 k P_d r \sin\theta} \, dk$ for the normalized
spatial sum in the factored gain formula yields `analyticalAverageGain`:
$1 - \gamma(B, f_c, P) \xi(r, \theta, D)$ with $D = K P_d$. -/
theorem corollary1_analytical_gain_eq {r θ P_d K : ℝ} (B f_c : ℝ) (P : ℕ)
    (hr : 0 < r) (hcos : 0 < Real.cos θ) (hK : 0 < K) (hPd : 0 < P_d) (hrD : 2 * r ≠ K * P_d) :
    1 -
        (1 - dirichletSinc P (B / (2 * f_c))) * (1 / 3 : ℝ) *
          (K⁻¹ * ∫ k in -(K / 2)..(K / 2), spatialSinSqIntegrand r θ P_d k) =
      analyticalAverageGain B f_c P r θ (K * P_d) := by
  rw [spatial_sin_sq_integral_eq_geometryLoss hr hcos hK hPd hrD,
    inv_mul_cancel_left₀ (ne_of_gt hK)]
  unfold analyticalAverageGain widebandLoss
  ring

/-! ### Post-Corollary 1 Properties: Symmetry, Monotonicity, and Far-Field Limit -/

/-- Even symmetry of the geometry loss factor with respect to the user angle $\theta$:
$\xi(r, -\theta, D) = \xi(r, \theta, D)$. -/
@[simp, grind =]
theorem geometryLoss_neg_theta (r θ D : ℝ) :
    geometryLoss r (-θ) D = geometryLoss r θ D := by
  unfold geometryLoss
  rw [Real.cos_neg]

/-- Upper bound $\xi(r, \theta, D) \le 1$ in the outer region $0 < D < 2 r$ when
$0 \le \cos\theta$. -/
theorem geometryLoss_le_one {r θ D : ℝ} (hD : 0 < D) (hr : D < 2 * r)
    (hcos : 0 ≤ Real.cos θ) :
    geometryLoss r θ D ≤ 1 := by
  rw [geometryLoss_of_lt θ hr]
  have hr_pos : 0 < r := by linarith
  have hdiff_pos : 0 < r ^ 2 - (1 / 4 : ℝ) * D ^ 2 := by
    have hfac : r ^ 2 - (1 / 4 : ℝ) * D ^ 2 = (1 / 4 : ℝ) * (2 * r - D) * (2 * r + D) := by ring
    rw [hfac]
    have : 0 < 2 * r - D := by linarith
    have : 0 < 2 * r + D := by linarith
    positivity
  have h1 : 0 ≤ r * Real.cos θ / D := by positivity
  have h2 : 0 ≤ Real.arctan (D * r * Real.cos θ / (r ^ 2 - (1 / 4 : ℝ) * D ^ 2)) :=
    Real.arctan_nonneg.mpr (by positivity)
  have hprod := mul_nonneg h1 h2
  linarith

/-- Non-negativity $\xi(r, \theta, D) \ge 0$ of the geometry loss factor for $0 < r$,
$0 < \cos\theta$, $0 < D$, and $2 r \ne D$. -/
theorem geometryLoss_nonneg {r θ D : ℝ} (hr : 0 < r) (hcos : 0 < Real.cos θ)
    (hD : 0 < D) (hrD : 2 * r ≠ D) :
    0 ≤ geometryLoss r θ D := by
  have hx : 0 < r * Real.cos θ := mul_pos hr hcos
  have hint_eq :=
    spatial_sin_sq_integral_eq_geometryLoss hr hcos zero_lt_one hD (by simpa using hrD)
  rw [one_mul, one_mul] at hint_eq
  rw [← hint_eq]
  refine intervalIntegral.integral_nonneg (by norm_num) fun k _ ↦ ?_
  exact spatialSinSqIntegrand_nonneg D k hx

/-- Monotonicity of the geometry loss factor with respect to $\cos\theta$ in the outer region
$0 < D < 2 r$: if $0 \le \cos\theta_2 \le \cos\theta_1$, then
$\xi(r, \theta_1, D) \le \xi(r, \theta_2, D)$. -/
theorem geometryLoss_le_of_cos_le {r θ₁ θ₂ D : ℝ} (hD : 0 < D) (hr : D < 2 * r)
    (hcos₂ : 0 ≤ Real.cos θ₂) (hcos : Real.cos θ₂ ≤ Real.cos θ₁) :
    geometryLoss r θ₁ D ≤ geometryLoss r θ₂ D := by
  rw [geometryLoss_of_lt θ₁ hr, geometryLoss_of_lt θ₂ hr]
  have hr_pos : 0 < r := by linarith
  have hdiff_pos : 0 < r ^ 2 - (1 / 4 : ℝ) * D ^ 2 := by
    have hfac : r ^ 2 - (1 / 4 : ℝ) * D ^ 2 = (1 / 4 : ℝ) * (2 * r - D) * (2 * r + D) := by ring
    rw [hfac]
    have : 0 < 2 * r - D := by linarith
    have : 0 < 2 * r + D := by linarith
    positivity
  have hfac1_nonneg : 0 ≤ r * Real.cos θ₂ / D := by positivity
  have hfac1_le : r * Real.cos θ₂ / D ≤ r * Real.cos θ₁ / D :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcos (le_of_lt hr_pos)) (le_of_lt hD)
  have harg_nonneg : 0 ≤ D * r * Real.cos θ₂ / (r ^ 2 - (1 / 4 : ℝ) * D ^ 2) := by positivity
  have harg_le :
      D * r * Real.cos θ₂ / (r ^ 2 - (1 / 4 : ℝ) * D ^ 2) ≤
        D * r * Real.cos θ₁ / (r ^ 2 - (1 / 4 : ℝ) * D ^ 2) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcos (by positivity)) (le_of_lt hdiff_pos)
  have hfac2_nonneg :
      0 ≤ Real.arctan (D * r * Real.cos θ₂ / (r ^ 2 - (1 / 4 : ℝ) * D ^ 2)) :=
    Real.arctan_nonneg.mpr harg_nonneg
  have hfac2_le := Real.arctan_mono harg_le
  have hprod_le :=
    mul_le_mul hfac1_le hfac2_le hfac2_nonneg (le_trans hfac1_nonneg hfac1_le)
  linarith

/-- Monotonicity of the geometry loss factor with respect to $|\theta|$ on $[-\pi/2, \pi/2]$ in
the outer region $0 < D < 2 r$: if $|\theta_1| \le |\theta_2| \le \frac{\pi}{2}$, then
$\xi(r, \theta_1, D) \le \xi(r, \theta_2, D)$. -/
theorem geometryLoss_le_of_abs_theta_le {r θ₁ θ₂ D : ℝ} (hD : 0 < D) (hr : D < 2 * r)
    (hθ : |θ₁| ≤ |θ₂|) (hθ₂ : |θ₂| ≤ Real.pi / 2) :
    geometryLoss r θ₁ D ≤ geometryLoss r θ₂ D := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos₂ : 0 ≤ Real.cos θ₂ := by
    rw [← Real.cos_abs]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg θ₂], hθ₂⟩
  have hcos : Real.cos θ₂ ≤ Real.cos θ₁ := by
    rw [← Real.cos_abs θ₂, ← Real.cos_abs θ₁]
    exact Real.antitoneOn_cos
      ⟨abs_nonneg θ₁, by linarith⟩ ⟨abs_nonneg θ₂, by linarith⟩ hθ
  exact geometryLoss_le_of_cos_le hD hr hcos₂ hcos

/-- Sector worst-case bound for the analytical average beamforming gain: for a user in sector
$|\theta| \le \theta_h \le \frac{\pi}{2}$ with $0 < D < 2 r$, $0 < P$, and
$|B / (2 f_c)| \le \frac{2}{P}$, the analytical average beamforming gain is bounded below by its
value at the sector boundary $\theta_h$. -/
theorem analyticalAverageGain_ge_of_abs_theta_le {P : ℕ} (hP : 0 < P) {B f_c r θ θ_h D : ℝ}
    (hB : |B / (2 * f_c)| ≤ 2 / (P : ℝ)) (hD : 0 < D) (hr : D < 2 * r)
    (hθ : |θ| ≤ θ_h) (hθ_h : θ_h ≤ Real.pi / 2) :
    analyticalAverageGain B f_c P r θ_h D ≤ analyticalAverageGain B f_c P r θ D := by
  unfold analyticalAverageGain
  have hθ_h_nonneg : 0 ≤ θ_h := le_trans (abs_nonneg θ) hθ
  have hxi : geometryLoss r θ D ≤ geometryLoss r θ_h D := by
    refine geometryLoss_le_of_abs_theta_le hD hr ?_ ?_ <;> rwa [abs_of_nonneg hθ_h_nonneg]
  have hmul := mul_le_mul_of_nonneg_left hxi (widebandLoss_nonneg hP hB)
  linarith

private theorem tendsto_arctan_div_nhdsNE_zero :
    Tendsto (fun x : ℝ ↦ Real.arctan x / x) (𝓝[≠] 0) (𝓝 1) :=
  (hasDerivAt_iff_tendsto_slope.mp (by simpa using Real.hasDerivAt_arctan 0)).congr
    fun _ ↦ by simp [slope_def_field]

/-- Far-field limit of the geometry loss factor: for any aperture $D > 0$ and angle $\theta$,
$\lim_{r \to +\infty} \xi(r, \theta, D) = \sin^2\theta$. -/
theorem tendsto_geometryLoss_atTop {D : ℝ} (θ : ℝ) (hD : 0 < D) :
    Tendsto (fun r : ℝ ↦ geometryLoss r θ D) atTop (𝓝 (Real.sin θ ^ 2)) := by
  rw [Real.sin_sq θ]
  by_cases hcos : Real.cos θ = 0
  · have htarget : (1 : ℝ) - Real.cos θ ^ 2 = 1 := by simp [hcos]
    rw [htarget]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (D / 2)] with r hr
    rw [geometryLoss_of_lt θ (by linarith), hcos]
    ring
  · set u : ℝ → ℝ := fun r ↦ D * r * Real.cos θ / (r ^ 2 - (1 / 4 : ℝ) * D ^ 2)
    have hdenom_tendsto :
        Tendsto (fun r : ℝ ↦ (1 : ℝ) - (1 / 4 : ℝ) * D ^ 2 * (r ^ 2)⁻¹) atTop (𝓝 1) := by
      have h0 : Tendsto (fun r : ℝ ↦ (1 / 4 : ℝ) * D ^ 2 * (r ^ 2)⁻¹) atTop (𝓝 0) := by
        have hinv2 : Tendsto (fun r : ℝ ↦ (r ^ 2)⁻¹) atTop (𝓝 0) := by
          simpa [inv_pow] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
        simpa using (tendsto_const_nhds (x := (1 / 4 : ℝ) * D ^ 2)).mul hinv2
      simpa using tendsto_const_nhds.sub h0
    have hu_tendsto_zero : Tendsto u atTop (𝓝 0) := by
      have hnum : Tendsto (fun r : ℝ ↦ D * Real.cos θ * r⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := D * Real.cos θ)).mul tendsto_inv_atTop_zero
      have hform :
          Tendsto
            (fun r : ℝ ↦ (D * Real.cos θ * r⁻¹) / ((1 : ℝ) - (1 / 4 : ℝ) * D ^ 2 * (r ^ 2)⁻¹))
            atTop (𝓝 (0 / 1)) :=
        Tendsto.div hnum hdenom_tendsto one_ne_zero
      rw [zero_div] at hform
      refine hform.congr' ?_
      filter_upwards [eventually_gt_atTop (D / 2)] with r hr
      have hr_ne : r ≠ 0 := ne_of_gt (by linarith)
      dsimp [u]
      rw [← inv_eq_one_div]
      field_simp
    have hu_nhdsNE : Tendsto u atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hu_tendsto_zero, ?_⟩
      filter_upwards [eventually_gt_atTop (D / 2)] with r hr
      have hr_pos : 0 < r := by linarith
      have hdiff_pos : 0 < r ^ 2 - (1 / 4 : ℝ) * D ^ 2 := by
        have hfac :
            r ^ 2 - (1 / 4 : ℝ) * D ^ 2 = (1 / 4 : ℝ) * (2 * r - D) * (2 * r + D) := by ring
        rw [hfac]
        have : 0 < 2 * r - D := by linarith
        have : 0 < 2 * r + D := by linarith
        positivity
      simp only [mem_compl_iff, mem_singleton_iff, u]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_gt hD) (ne_of_gt hr_pos)) hcos)
        (ne_of_gt hdiff_pos)
    have harctan_div : Tendsto (fun r : ℝ ↦ Real.arctan (u r) / u r) atTop (𝓝 1) :=
      tendsto_arctan_div_nhdsNE_zero.comp hu_nhdsNE
    have h1 :
        Tendsto
          (fun r : ℝ ↦ Real.cos θ ^ 2 / ((1 : ℝ) - (1 / 4 : ℝ) * D ^ 2 * (r ^ 2)⁻¹))
          atTop (𝓝 (Real.cos θ ^ 2 / 1)) :=
      Tendsto.div (tendsto_const_nhds (x := Real.cos θ ^ 2)) hdenom_tendsto one_ne_zero
    rw [div_one] at h1
    have hmain :
        Tendsto
          (fun r : ℝ ↦
            (1 : ℝ) -
              (Real.cos θ ^ 2 / ((1 : ℝ) - (1 / 4 : ℝ) * D ^ 2 * (r ^ 2)⁻¹)) *
                (Real.arctan (u r) / u r))
          atTop (𝓝 (1 - Real.cos θ ^ 2 * 1)) :=
      tendsto_const_nhds.sub (h1.mul harctan_div)
    rw [mul_one] at hmain
    refine hmain.congr' ?_
    filter_upwards [eventually_gt_atTop (D / 2)] with r hr
    have hr2 : D < 2 * r := by linarith
    have hr_pos : 0 < r := by linarith
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hD_ne : D ≠ 0 := ne_of_gt hD
    have hdiff_pos : 0 < r ^ 2 - (1 / 4 : ℝ) * D ^ 2 := by
      have hfac :
          r ^ 2 - (1 / 4 : ℝ) * D ^ 2 = (1 / 4 : ℝ) * (2 * r - D) * (2 * r + D) := by ring
      rw [hfac]
      have : 0 < 2 * r - D := by linarith
      have : 0 < 2 * r + D := by linarith
      positivity
    have hdiff_ne : r ^ 2 - (1 / 4 : ℝ) * D ^ 2 ≠ 0 := ne_of_gt hdiff_pos
    have hu_ne : u r ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero hD_ne hr_ne) hcos) hdiff_ne
    rw [geometryLoss_of_lt θ hr2]
    change 1 -
        (Real.cos θ ^ 2 / (1 - (1 / 4 : ℝ) * D ^ 2 * (r ^ 2)⁻¹)) *
          (Real.arctan (u r) / u r) =
      1 - (r * Real.cos θ / D) * Real.arctan (u r)
    congr 1
    have hrat :
        Real.cos θ ^ 2 / (1 - (1 / 4 : ℝ) * D ^ 2 * (r ^ 2)⁻¹) =
          (r * Real.cos θ / D) * u r := by
      dsimp [u]
      field_simp
    rw [hrat, mul_assoc, mul_div_cancel₀ _ hu_ne]

private theorem mul_cos_le_sin_of_mem_Ioc {u : ℝ} (hu0 : 0 < u) (hu_pi : u ≤ Real.pi) :
    u * Real.cos u ≤ Real.sin u := by
  rcases lt_or_ge u (Real.pi / 2) with hlt | hge
  · have hcos_pos : 0 < Real.cos u :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
    have htan : u ≤ Real.tan u := Real.le_tan (le_of_lt hu0) hlt
    rwa [Real.tan_eq_sin_div_cos, le_div_iff₀ hcos_pos] at htan
  · have hcos_nonpos : Real.cos u ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Real.pi_pos])
    have hsin_nonneg : 0 ≤ Real.sin u :=
      Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hu0) hu_pi
    have hmul_nonpos : u * Real.cos u ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hu0) hcos_nonpos
    linarith

private theorem sin_div_self_le_of_le {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hle : u₁ ≤ u₂)
    (hu₂ : u₂ ≤ Real.pi) :
    Real.sin u₂ / u₂ ≤ Real.sin u₁ / u₁ := by
  have hderiv :
      ∀ u ∈ Icc u₁ u₂,
        HasDerivAt (fun x : ℝ ↦ Real.sin x / x)
          ((Real.cos u * u - Real.sin u * 1) / u ^ 2) u := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hu₁ hu.1
    exact (Real.hasDerivAt_sin u).div (hasDerivAt_id u) (ne_of_gt hu_pos)
  have hcont : ContinuousOn (fun x : ℝ ↦ Real.sin x / x) (Icc u₁ u₂) :=
    HasDerivAt.continuousOn hderiv
  have hdiff : DifferentiableOn ℝ (fun x : ℝ ↦ Real.sin x / x) (interior (Icc u₁ u₂)) :=
    fun u hu ↦ (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt
  have hderiv_nonpos :
      ∀ u ∈ interior (Icc u₁ u₂), deriv (fun x : ℝ ↦ Real.sin x / x) u ≤ 0 := by
    intro u hu
    have hu_mem : u ∈ Icc u₁ u₂ := interior_subset hu
    have hu_pos : 0 < u := lt_of_lt_of_le hu₁ hu_mem.1
    have hu_le_pi : u ≤ Real.pi := le_trans hu_mem.2 hu₂
    rw [(hderiv u hu_mem).deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg u)
    have h := mul_cos_le_sin_of_mem_Ioc hu_pos hu_le_pi
    linarith
  have hanti : AntitoneOn (fun x : ℝ ↦ Real.sin x / x) (Icc u₁ u₂) :=
    antitoneOn_of_deriv_nonpos (convex_Icc u₁ u₂) hcont hdiff hderiv_nonpos
  exact hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle

/-- Monotonicity of the Dirichlet sinc kernel $\Xi_P(x)$ with respect to the sub-array size $P$
on the main lobe $|x| \le \frac{2}{P_2}$: for $1 \le P_1 \le P_2$ and $|x| \le \frac{2}{P_2}$,
$\Xi_{P_2}(x) \le \Xi_{P_1}(x)$. -/
theorem dirichletSinc_le_of_le {P₁ P₂ : ℕ} (hP₁ : 0 < P₁) (hP : P₁ ≤ P₂) {x : ℝ}
    (hx : |x| ≤ 2 / (P₂ : ℝ)) :
    dirichletSinc P₂ x ≤ dirichletSinc P₁ x := by
  rcases eq_or_lt_of_le hP with rfl | hP_lt
  · exact le_rfl
  · have hP₂_ge2 : 2 ≤ P₂ := by omega
    have hP₂_pos : (0 : ℝ) < (P₂ : ℝ) := by positivity
    have hpos_case :
        ∀ y : ℝ, 0 < y → y ≤ 2 / (P₂ : ℝ) → dirichletSinc P₂ y ≤ dirichletSinc P₁ y := by
      intro y hy0 hyP
      have hP₂y : (P₂ : ℝ) * y ≤ 2 := by
        rw [mul_comm]; exact (le_div_iff₀ hP₂_pos).mp hyP
      have hy_le1 : y ≤ 1 := by
        have : (2 : ℝ) ≤ (P₂ : ℝ) := by exact_mod_cast hP₂_ge2
        nlinarith
      have hpi : 0 < Real.pi := Real.pi_pos
      set α := Real.pi * y / 2
      have hα_pos : 0 < α := by positivity
      have hα_lt_pi : α < Real.pi := by dsimp [α]; nlinarith
      have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt_pi
      have hsin_ne : Real.sin (Real.pi * y / 2) ≠ 0 := ne_of_gt hsin_pos
      rw [dirichletSinc_of_sin_ne_zero P₂ hsin_ne, dirichletSinc_of_sin_ne_zero P₁ hsin_ne]
      have hP₁_pos : (0 : ℝ) < (P₁ : ℝ) := Nat.cast_pos.mpr hP₁
      have hP_le : (P₁ : ℝ) ≤ (P₂ : ℝ) := by exact_mod_cast hP
      have hu₁ : 0 < (P₁ : ℝ) * α := mul_pos hP₁_pos hα_pos
      have hle : (P₁ : ℝ) * α ≤ (P₂ : ℝ) * α :=
        mul_le_mul_of_nonneg_right hP_le (le_of_lt hα_pos)
      have hu₂ : (P₂ : ℝ) * α ≤ Real.pi := by dsimp [α]; nlinarith
      have hanti := sin_div_self_le_of_le hu₁ hle hu₂
      have hrew :
          ∀ P : ℕ, (P : ℝ) ≠ 0 →
            Real.sin ((P : ℝ) * Real.pi * y / 2) / ((P : ℝ) * Real.sin (Real.pi * y / 2)) =
              (Real.sin ((P : ℝ) * α) / ((P : ℝ) * α)) * (α / Real.sin α) := by
        intro P hP_ne
        dsimp [α]
        have harg : (P : ℝ) * Real.pi * y / 2 = (P : ℝ) * (Real.pi * y / 2) := by ring
        rw [harg]
        have hα_ne : Real.pi * y / 2 ≠ 0 := ne_of_gt hα_pos
        field_simp
      rw [hrew P₂ (ne_of_gt hP₂_pos), hrew P₁ (ne_of_gt hP₁_pos)]
      exact mul_le_mul_of_nonneg_right hanti (by positivity)
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · rw [← dirichletSinc_neg P₂ x, ← dirichletSinc_neg P₁ x]
      refine hpos_case (-x) (neg_pos.mpr hlt) ?_
      rwa [abs_of_neg hlt] at hx
    · simp
    · refine hpos_case x hgt ?_
      rwa [abs_of_pos hgt] at hx

/-- Monotonicity of the wideband loss factor $\gamma(B, f_c, P)$ with respect to the sub-array
size $P$ on the main lobe $|B / (2 f_c)| \le \frac{2}{P_2}$ (equivalently
$P_2 \le \frac{4 f_c}{B}$ for $B > 0, f_c > 0$): for $1 \le P_1 \le P_2$,
$\gamma(B, f_c, P_1) \le \gamma(B, f_c, P_2)$. -/
theorem widebandLoss_le_of_le {P₁ P₂ : ℕ} (hP₁ : 0 < P₁) (hP : P₁ ≤ P₂) {B f_c : ℝ}
    (hB : |B / (2 * f_c)| ≤ 2 / (P₂ : ℝ)) :
    widebandLoss B f_c P₁ ≤ widebandLoss B f_c P₂ := by
  unfold widebandLoss
  have h := dirichletSinc_le_of_le hP₁ hP hB
  linarith

end Papers.arxiv_2109_10054
