module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Michelen, Julian Sahasrabudhe,
   "Anti-concentration of random variables from zero-free regions", arXiv:2102.07699,
   https://arxiv.org/abs/2102.07699. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07699.Defs
public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Holomorphic Cumulant Series and Trigonometric Test Kernels

This module establishes the holomorphic power-series completion of $w \mapsto u(e^w) - u(1)$ on
open disks $B(0, R)$ in terms of the normalized cumulants
$a_j(u) = \frac{1}{j!} \frac{d^j}{dt^j} u(e^t)\big|_{t=0}$ for harmonic conjugate-symmetric
potentials, together with Fourier-analytic trigonometric averages against the nonnegative test
kernels $T_{k,\sigma}(\theta) = (1 - \cos 2\theta)(1 + \sigma \cos k\theta)$ and the finite-cutoff
tail extension bound used in quantitative cumulant domination.

## Main declarations

* `Papers.arxiv_2102_07699.exists_symm_holomorphic_ball` — conjugate-symmetric holomorphic
  completion of $u - u(c)$ on $B(c, R)$ for real centers $c = \bar{c}$.
* `Papers.arxiv_2102_07699.exists_analytic_cumulant_series` — holomorphic completion $G$ of
  $w \mapsto u(e^w) - u(1)$ on $B(0, R)$ with Taylor coefficients `normalizedCumulant u j`,
  convergent real-part power series, and absolute summability on compact subdisks.
* `Papers.arxiv_2102_07699.trigAvg` and `Papers.arxiv_2102_07699.besTestKernel` — normalized
  $[0, 2\pi]$ trigonometric average and nonnegative Fourier test kernel for cumulant isolation.
* `Papers.arxiv_2102_07699.bes_term_two_avg_bounds`,
  `Papers.arxiv_2102_07699.bes_term_ne_avg_abs_le`,
  `Papers.arxiv_2102_07699.bes_term_diag_avg_le`, and
  `Papers.arxiv_2102_07699.tail_domination_from_head` — diagonal and off-diagonal trigonometric
  moment bounds and head-to-tail cumulant domination transfer.

## Source correspondence

Formalizes the holomorphic cumulant series expansion (Eq. (4)) and the Fourier kernel estimates
underlying quantitative cumulant domination (Lemma 9) in Section 3 of Michelen and Sahasrabudhe,
*Anti-concentration of random variables from zero-free regions*, `arXiv:2102.07699`
(*Discrete Analysis* 2022:13, `DOI: 10.19086/da.38590`).

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2102_07699

/-! ### Holomorphic Cumulant Power Series -/

private lemma analyticOnNhd_conj_comp_conj {c : ℂ} {R : ℝ} {f : ℂ → ℂ} (hc : starRingEnd ℂ c = c)
    (hf : AnalyticOnNhd ℂ f (Metric.ball c R)) :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ starRingEnd ℂ (f (starRingEnd ℂ w))) (Metric.ball c R) := by
  rw [Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball]
  refine fun w hw ↦ DifferentiableAt.differentiableWithinAt ?_
  have hw' : starRingEnd ℂ w ∈ Metric.ball c R := by
    rw [Metric.mem_ball, dist_eq_norm, ← hc, ← map_sub, Complex.norm_conj]
    simpa [Metric.mem_ball, dist_eq_norm] using hw
  exact differentiableAt_conj_conj_iff.mpr (hf _ hw').differentiableAt

private lemma analyticOnNhd_iteratedDeriv {U : Set ℂ} {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F U) (j : ℕ) : AnalyticOnNhd ℂ (iteratedDeriv j F) U := by
  rw [iteratedDeriv_eq_iterate]
  exact hF.iterated_deriv j

/-- Any conjugate-symmetric harmonic function $u$ on an open disk $B(c, R)$ centered on the real
axis admits a conjugate-symmetric holomorphic completion $F$ vanishing at $c$ with
$\mathrm{Re}\,F(w) = u(w) - u(c)$ on $B(c, R)$. -/
theorem exists_symm_holomorphic_ball {c : ℂ} {R : ℝ} {u : ℂ → ℝ} (hc : starRingEnd ℂ c = c)
    (hR : 0 < R) (hharm : InnerProductSpace.HarmonicOnNhd u (Metric.ball c R))
    (hsym : ∀ w ∈ Metric.ball c R, u (starRingEnd ℂ w) = u w) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (Metric.ball c R) ∧ F c = 0 ∧
      (∀ w : ℂ, F (starRingEnd ℂ w) = starRingEnd ℂ (F w)) ∧
      (∀ w ∈ Metric.ball c R, (F w).re = u w - u c) := by
  obtain ⟨F₀, hF₀_ana, hF₀_re⟩ :=
    InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
      (fun w hw ↦ (hharm w hw).sub (InnerProductSpace.harmonicAt_const (u c)))
  have hF₀_c : (F₀ c).re = 0 := by simpa using hF₀_re (Metric.mem_ball_self hR)
  let H : ℂ → ℂ := fun w ↦ F₀ w - F₀ c
  have hH_ana : AnalyticOnNhd ℂ H (Metric.ball c R) :=
    fun w hw ↦ (hF₀_ana w hw).sub analyticAt_const
  refine ⟨fun w ↦ (H w + starRingEnd ℂ (H (starRingEnd ℂ w))) / 2,
    fun w hw ↦ ((hH_ana w hw).add (analyticOnNhd_conj_comp_conj hc hH_ana w hw)).div
      analyticAt_const (by norm_num),
    by simp [H, hc],
    fun w ↦ by
      simp only [map_div₀, map_add, RingHomCompTriple.comp_apply, RingHom.id_apply, map_ofNat]
      rw [add_comm],
    fun w hw ↦ ?_⟩
  have hw' : starRingEnd ℂ w ∈ Metric.ball c R := by
    rw [Metric.mem_ball, dist_eq_norm, ← hc, ← map_sub, Complex.norm_conj]
    simpa [Metric.mem_ball, dist_eq_norm] using hw
  have h1 : (H w).re = u w - u c := by simp [H, hF₀_re hw, hF₀_c]
  have h2 : (starRingEnd ℂ (H (starRingEnd ℂ w))).re = u w - u c := by
    rw [Complex.conj_re]
    simp [H, hF₀_re hw', hF₀_c, hsym w hw]
  simp only [Complex.div_ofNat_re, Complex.add_re, h1, h2]
  ring

private lemma iteratedDeriv_re_of_analytic_real {R : ℝ} {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 R)) :
    ∀ (j : ℕ) {t : ℝ}, |t| < R →
      iteratedDeriv j (fun s : ℝ ↦ (F (s : ℂ)).re) t = (iteratedDeriv j F (t : ℂ)).re ∧
      iteratedDeriv j (fun s : ℝ ↦ (F (s : ℂ)).im) t = (iteratedDeriv j F (t : ℂ)).im
  | 0, _, _ => ⟨rfl, rfl⟩
  | j + 1, t, ht => by
      have hnhd : Set.Ioo (-R) R ∈ 𝓝 t := Ioo_mem_nhds (neg_lt_of_abs_lt ht) (lt_of_abs_lt ht)
      have ht_ball : (t : ℂ) ∈ Metric.ball (0 : ℂ) R := by
        simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real] using ht
      have hd :=
        ((analyticOnNhd_iteratedDeriv hF j) _ ht_ball).differentiableAt.hasDerivAt.comp_ofReal
      have hre : (fun s : ℝ ↦ iteratedDeriv j (fun u : ℝ ↦ (F (u : ℂ)).re) s) =ᶠ[𝓝 t]
          fun s ↦ (iteratedDeriv j F (s : ℂ)).re :=
        Filter.Eventually.mono hnhd fun s hs ↦
          (iteratedDeriv_re_of_analytic_real hF j (abs_lt.mpr hs)).1
      have him : (fun s : ℝ ↦ iteratedDeriv j (fun u : ℝ ↦ (F (u : ℂ)).im) s) =ᶠ[𝓝 t]
          fun s ↦ (iteratedDeriv j F (s : ℂ)).im :=
        Filter.Eventually.mono hnhd fun s hs ↦
          (iteratedDeriv_re_of_analytic_real hF j (abs_lt.mpr hs)).2
      exact ⟨by
          rw [iteratedDeriv_succ, iteratedDeriv_succ, hre.deriv_eq]
          exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd).deriv,
        by
          rw [iteratedDeriv_succ, iteratedDeriv_succ, him.deriv_eq]
          exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd).deriv⟩

/-- For a conjugate-symmetric analytic function $G$ on $B(0, R)$ with
$\mathrm{Re}\,G(w) = u(e^w) - u(1)$, the $j$-th Taylor coefficient $G^{(j)}(0) / j!$ ($j \geq 1$)
equals `normalizedCumulant u j`. -/
theorem iteratedDeriv_eq_normalizedCumulant {R : ℝ} {u : ℂ → ℝ} {G : ℂ → ℂ} (hR : 0 < R)
    (hG_ana : AnalyticOnNhd ℂ G (Metric.ball 0 R))
    (hG_conj : ∀ w : ℂ, G (starRingEnd ℂ w) = starRingEnd ℂ (G w))
    (hG_re : ∀ w ∈ Metric.ball (0 : ℂ) R, (G w).re = u (Complex.exp w) - u 1)
    {j : ℕ} (hj : 1 ≤ j) :
    iteratedDeriv j G 0 / (j.factorial : ℂ) = ((normalizedCumulant u j : ℝ) : ℂ) := by
  obtain ⟨hre_j, him_j⟩ :=
    iteratedDeriv_re_of_analytic_real hG_ana j (t := 0) (by simpa using hR)
  simp only [Complex.ofReal_zero] at hre_j him_j
  have hnhd : Set.Ioo (-R) R ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hR) hR
  have him_zero : (iteratedDeriv j G 0).im = 0 := by
    have heq : (fun s : ℝ ↦ (G (s : ℂ)).im) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) :=
      Filter.Eventually.mono hnhd fun s _ ↦
        Complex.conj_eq_iff_im.mp (by simpa [Complex.conj_ofReal] using (hG_conj (s : ℂ)).symm)
    rw [← him_j, heq.iteratedDeriv_eq j, iteratedDeriv_const]
    simp [Nat.pos_iff_ne_zero.mp hj]
  have hre_eq :
      (iteratedDeriv j G 0).re = iteratedDeriv j (fun s : ℝ ↦ u (Real.exp s : ℂ)) 0 := by
    have heq : (fun s : ℝ ↦ (G (s : ℂ)).re) =ᶠ[𝓝 (0 : ℝ)] fun s ↦ u (Real.exp s : ℂ) - u 1 :=
      Filter.Eventually.mono hnhd fun s hs ↦ by
        dsimp only
        rw [hG_re (s : ℂ) (by simpa [Metric.mem_ball, dist_zero_right] using abs_lt.mpr hs),
          Complex.ofReal_exp]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [← hre_j, heq.iteratedDeriv_eq, iteratedDeriv_succ', iteratedDeriv_succ']
    congr 1
    ext s
    exact deriv_sub_const (f := fun x : ℝ ↦ u (Real.exp x : ℂ)) (u 1)
  have hiter : iteratedDeriv j G 0 =
      ((iteratedDeriv j (fun s : ℝ ↦ u (Real.exp s : ℂ)) 0 : ℝ) : ℂ) :=
    Complex.ext (by simp [hre_eq]) (by simp [him_zero])
  rw [hiter, normalizedCumulant_def, Complex.ofReal_div, Complex.ofReal_natCast]

/-- Pointwise Taylor power-series representation at $0$ for any function analytic on $B(0, R)$. -/
theorem analyticOnNhd_hasSum_taylor {R : ℝ} {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 R)) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) R) :
    HasSum (fun n : ℕ ↦ (iteratedDeriv n F 0 / (n.factorial : ℂ)) * w ^ n) (F w) := by
  have hw_norm : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hw
  set ρ : ℝ := (‖w‖ + R) / 2
  have hρ_pos : 0 < ρ := by simp only [ρ]; linarith [norm_nonneg w]
  let ρ_nn : ℝ≥0 := ⟨ρ, hρ_pos.le⟩
  have hρ_coe : (ρ_nn : ℝ) = ρ := rfl
  have hp : HasFPowerSeriesOnBall F (cauchyPowerSeries F 0 ρ_nn) 0 ρ_nn :=
    (hF.differentiableOn.mono (Metric.closedBall_subset_ball
      (by rw [hρ_coe]; simp only [ρ]; linarith))).hasFPowerSeriesOnBall
      (Subtype.mk_lt_mk.mpr hρ_pos)
  have hw_eb : w ∈ Metric.eball (0 : ℂ) ρ_nn := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe,
      ← NNReal.coe_lt_coe, coe_nnNorm, hρ_coe]
    simp only [ρ]
    linarith
  have hsum : HasSum (fun n : ℕ ↦ (cauchyPowerSeries F 0 ρ_nn n) (fun _ ↦ w)) (F w) := by
    simpa [sub_zero] using hp.hasSum_sub hw_eb
  refine hsum.congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]
  congr 1
  have hfac := hp.factorial_smul (1 : ℂ) n
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, one_pow, one_smul, nsmul_eq_mul,
    ← iteratedDeriv_eq_iteratedFDeriv] at hfac
  exact (eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    (mul_comm _ _ |>.trans hfac)).symm

/-- Absolute summability of the Taylor series norms at radius $r \in [0, R)$ for any function
analytic on $B(0, R)$. -/
theorem analyticOnNhd_summable_taylor_norm {R r : ℝ} {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 R)) (hr0 : 0 ≤ r) (hrR : r < R) :
    Summable (fun n : ℕ ↦ ‖iteratedDeriv n F 0 / (n.factorial : ℂ)‖ * r ^ n) := by
  set ρ : ℝ := (r + R) / 2
  have hρ_pos : 0 < ρ := by simp only [ρ]; linarith
  have hρ_lt : ρ < R := by simp only [ρ]; linarith
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) ρ).bddAbove_image
    (hF.continuousOn.mono (Metric.sphere_subset_ball hρ_lt)).norm
  have hdiff_cl : DiffContOnCl ℂ F (Metric.ball 0 ρ) :=
    hF.differentiableOn.diffContOnCl_ball (Metric.closedBall_subset_ball hρ_lt)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (div_nonneg hr0 hρ_pos.le)
      ((div_lt_one hρ_pos).mpr (by simp only [ρ]; linarith))).mul_left M)
  have hbd := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρ_pos hdiff_cl
    fun z hz ↦ hM ⟨z, hz, rfl⟩
  rw [norm_div, Complex.norm_natCast, div_pow, div_mul_eq_mul_div,
    div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))]
  calc ‖iteratedDeriv n F 0‖ * r ^ n
      ≤ ((n.factorial : ℝ) * M / ρ ^ n) * r ^ n :=
        mul_le_mul_of_nonneg_right hbd (pow_nonneg hr0 _)
    _ = M * (r ^ n / ρ ^ n) * (n.factorial : ℝ) := by ring

/-- Holomorphic power-series completion of $w \mapsto u(e^w) - u(1)$ on $B(0, R)$ for a harmonic
conjugate-symmetric potential $u(e^w)$, expressing its Taylor coefficients at $0$ via
`normalizedCumulant u`. -/
theorem exists_analytic_cumulant_series {R : ℝ} {u : ℂ → ℝ} (hR : 0 < R)
    (hharm : InnerProductSpace.HarmonicOnNhd (fun w : ℂ ↦ u (Complex.exp w)) (Metric.ball 0 R))
    (hsym : ∀ w ∈ Metric.ball (0 : ℂ) R,
      u (Complex.exp (starRingEnd ℂ w)) = u (Complex.exp w)) :
    ∃ G : ℂ → ℂ,
      AnalyticOnNhd ℂ G (Metric.ball 0 R) ∧
      G 0 = 0 ∧
      (∀ w : ℂ, G (starRingEnd ℂ w) = starRingEnd ℂ (G w)) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) R, (G w).re = u (Complex.exp w) - u 1) ∧
      (∀ j : ℕ, 1 ≤ j →
        iteratedDeriv j G 0 / (j.factorial : ℂ) = ((normalizedCumulant u j : ℝ) : ℂ)) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) R,
        HasSum (fun j : ℕ ↦ ((normalizedCumulant u (j + 1) : ℝ) : ℂ) * w ^ (j + 1)) (G w)) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) R,
        HasSum (fun j : ℕ ↦ normalizedCumulant u (j + 1) * (w ^ (j + 1)).re)
          (u (Complex.exp w) - u 1)) ∧
      (∀ r : ℝ, 0 ≤ r → r < R →
        Summable (fun j : ℕ ↦ |normalizedCumulant u (j + 1)| * r ^ (j + 1))) := by
  obtain ⟨G, hG_ana, hG_zero, hG_conj, hG_re0⟩ :=
    exists_symm_holomorphic_ball (c := 0) (map_zero _) hR hharm hsym
  have hG_re : ∀ w ∈ Metric.ball (0 : ℂ) R, (G w).re = u (Complex.exp w) - u 1 := fun w hw ↦ by
    simpa [Complex.exp_zero] using hG_re0 w hw
  have hG_coeff : ∀ j : ℕ, 1 ≤ j →
      iteratedDeriv j G 0 / (j.factorial : ℂ) = ((normalizedCumulant u j : ℝ) : ℂ) :=
    fun _ hj ↦ iteratedDeriv_eq_normalizedCumulant hR hG_ana hG_conj hG_re hj
  have hG_hasSum : ∀ w ∈ Metric.ball (0 : ℂ) R,
      HasSum (fun j : ℕ ↦ ((normalizedCumulant u (j + 1) : ℝ) : ℂ) * w ^ (j + 1)) (G w) := by
    intro w hw
    have hshift := (hasSum_nat_add_iff' 1).mpr (analyticOnNhd_hasSum_taylor hG_ana hw)
    have h0 : (iteratedDeriv 0 G 0 / ((0 : ℕ).factorial : ℂ)) * w ^ 0 = 0 := by simp [hG_zero]
    simp only [Finset.sum_range_one, h0, sub_zero] at hshift
    exact hshift.congr_fun fun j ↦ by rw [hG_coeff (j + 1) (by omega)]
  refine ⟨G, hG_ana, hG_zero, hG_conj, hG_re, hG_coeff, hG_hasSum,
    fun w hw ↦ ?_, fun r hr0 hrR ↦ ?_⟩
  · have h1 := Complex.reCLM.hasSum (hG_hasSum w hw)
    rw [Complex.reCLM_apply, hG_re w hw] at h1
    exact h1.congr_fun fun j ↦ by simp [Complex.mul_re]
  · exact ((summable_nat_add_iff 1).mpr
      (analyticOnNhd_summable_taylor_norm hG_ana hr0 hrR)).congr fun j ↦ by
        rw [hG_coeff (j + 1) (by omega), Complex.norm_real, Real.norm_eq_abs]

/-! ### Trigonometric Averages and Nonnegative Test Kernels -/

/-- Normalized average $\frac{1}{2\pi} \int_0^{2\pi} f(\theta)\,d\theta$ over one period. -/
def trigAvg (f : ℝ → ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ

theorem trigAvg_def (f : ℝ → ℝ) :
    trigAvg f = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ := by
  rfl

private lemma trigAvg_const (c : ℝ) : trigAvg (fun _ : ℝ ↦ c) = c := by
  simp only [trigAvg, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [Real.pi_pos.ne']

private lemma trigAvg_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    trigAvg (fun θ ↦ f θ + g θ) = trigAvg f + trigAvg g := by
  simp only [trigAvg]
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  ring

private lemma trigAvg_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    trigAvg (fun θ ↦ f θ - g θ) = trigAvg f - trigAvg g := by
  simp only [trigAvg]
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  ring

/-- Scalar linearity of `trigAvg` under left multiplication by a real constant. -/
theorem trigAvg_const_mul (c : ℝ) (f : ℝ → ℝ) :
    trigAvg (fun θ ↦ c * f θ) = c * trigAvg f := by
  simp only [trigAvg, intervalIntegral.integral_const_mul]
  ring

private lemma trigAvg_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ θ : ℝ, f θ ≤ g θ) : trigAvg f ≤ trigAvg g :=
  mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on Real.two_pi_pos.le
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) fun θ _ ↦ hle θ)
    (inv_nonneg.mpr Real.two_pi_pos.le)

/-- Absolute-value domination for `trigAvg` of continuous functions on $\mathbb{R}$. -/
theorem trigAvg_abs_le {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hbd : ∀ θ : ℝ, |f θ| ≤ g θ) : |trigAvg f| ≤ trigAvg g := by
  rw [abs_le]
  exact ⟨by
      have hlo := trigAvg_mono (f := fun θ ↦ (-1 : ℝ) * g θ) (continuous_const.mul hg) hf
        fun θ ↦ by linarith [(abs_le.mp (hbd θ)).1]
      rw [trigAvg_const_mul] at hlo
      linarith,
    trigAvg_mono hf hg fun θ ↦ (abs_le.mp (hbd θ)).2⟩

private lemma trigAvg_cos_int (n : ℤ) :
    trigAvg (fun θ : ℝ ↦ Real.cos ((n : ℝ) * θ)) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn
    simpa using trigAvg_const 1
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hn h)]
    simp only [trigAvg]
    have hn_r : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun θ : ℝ ↦ Real.sin ((n : ℝ) * θ) / (n : ℝ)) (Real.cos ((n : ℝ) * x)) x :=
      fun x _ ↦ by
        have h1 : HasDerivAt (fun θ : ℝ ↦ (n : ℝ) * θ) (n : ℝ) x := by
          simpa using (hasDerivAt_id x).const_mul (n : ℝ)
        have h2 := ((Real.hasDerivAt_sin ((n : ℝ) * x)).comp x h1).div_const (n : ℝ)
        rwa [mul_div_cancel_right₀ _ hn_r] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    have h2pi : Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := by
      rw [show (n : ℝ) * (2 * Real.pi) = 0 + (n : ℝ) * (2 * Real.pi) by ring,
        Real.sin_add_int_mul_two_pi, Real.sin_zero]
    simp [h2pi]

private lemma trigAvg_cos_mul_cos (m n : ℤ) :
    trigAvg (fun θ : ℝ ↦ Real.cos ((m : ℝ) * θ) * Real.cos ((n : ℝ) * θ)) =
      (1 / 2) * (if m + n = 0 then 1 else 0) + (1 / 2) * (if m - n = 0 then 1 else 0) := by
  have hfn : (fun θ : ℝ ↦ Real.cos ((m : ℝ) * θ) * Real.cos ((n : ℝ) * θ)) =
      fun θ : ℝ ↦ (1 / 2) * Real.cos (((m + n : ℤ) : ℝ) * θ) +
        (1 / 2) * Real.cos (((m - n : ℤ) : ℝ) * θ) := by
    ext θ
    simp only [Int.cast_add, Int.cast_sub]
    rw [show ((m : ℝ) + (n : ℝ)) * θ = (m : ℝ) * θ + (n : ℝ) * θ by ring,
      show ((m : ℝ) - (n : ℝ)) * θ = (m : ℝ) * θ - (n : ℝ) * θ by ring,
      Real.cos_add, Real.cos_sub]
    ring
  rw [hfn, trigAvg_add (by fun_prop) (by fun_prop), trigAvg_const_mul, trigAvg_const_mul,
    trigAvg_cos_int, trigAvg_cos_int]

/-- Nonnegative trigonometric test kernel
$T_{k,\sigma}(\theta) = (1 - \cos 2\theta)(1 + \sigma \cos k\theta)$ used to isolate the $k$-th
cumulant mode. -/
def besTestKernel (k : ℕ) (σ θ : ℝ) : ℝ :=
  (1 - Real.cos (2 * θ)) * (1 + σ * Real.cos ((k : ℝ) * θ))

/-- Continuity of `besTestKernel k σ` on $\mathbb{R}$. -/
theorem continuous_besTestKernel (k : ℕ) (σ : ℝ) : Continuous (besTestKernel k σ) := by
  change Continuous fun θ : ℝ ↦ (1 - Real.cos (2 * θ)) * (1 + σ * Real.cos ((k : ℝ) * θ))
  fun_prop

private lemma abs_mul_cos_le_one {σ : ℝ} (hσ : |σ| ≤ 1) (x : ℝ) : |σ * Real.cos x| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul hσ (Real.abs_cos_le_one x) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- Pointwise nonnegativity of `besTestKernel k σ` when $|\sigma| \leq 1$. -/
theorem besTestKernel_nonneg (k : ℕ) {σ : ℝ} (hσ : |σ| ≤ 1) (θ : ℝ) :
    0 ≤ besTestKernel k σ θ := by
  exact mul_nonneg (by linarith [Real.cos_le_one (2 * θ)])
    (by linarith [(abs_le.mp (abs_mul_cos_le_one hσ ((k : ℝ) * θ))).1])

/-- Pointwise upper bound `besTestKernel k σ θ ≤ 4` when $|\sigma| \leq 1$. -/
theorem besTestKernel_le_four (k : ℕ) {σ : ℝ} (hσ : |σ| ≤ 1) (θ : ℝ) :
    besTestKernel k σ θ ≤ 4 := by
  simp only [besTestKernel]
  have h1 : 1 - Real.cos (2 * θ) ≤ 2 := by linarith [Real.neg_one_le_cos (2 * θ)]
  have h2 := abs_le.mp (abs_mul_cos_le_one hσ ((k : ℝ) * θ))
  nlinarith [Real.cos_le_one (2 * θ)]

private lemma trigAvg_cos_mul_one_add (k : ℕ) (σ : ℝ) (m : ℤ) :
    trigAvg (fun θ : ℝ ↦ Real.cos ((m : ℝ) * θ) * (1 + σ * Real.cos ((k : ℝ) * θ))) =
      (if m = 0 then 1 else 0) +
        (σ / 2) * ((if m + (k : ℤ) = 0 then 1 else 0) + (if m - (k : ℤ) = 0 then 1 else 0)) := by
  have hfn : (fun θ : ℝ ↦ Real.cos ((m : ℝ) * θ) * (1 + σ * Real.cos ((k : ℝ) * θ))) =
      fun θ : ℝ ↦ Real.cos ((m : ℝ) * θ) +
        σ * (Real.cos ((m : ℝ) * θ) * Real.cos (((k : ℤ) : ℝ) * θ)) := by
    ext θ
    simp only [Int.cast_natCast]
    ring
  rw [hfn, trigAvg_add (by fun_prop) (by fun_prop), trigAvg_const_mul, trigAvg_cos_int,
    trigAvg_cos_mul_cos]
  ring

/-- Unit trigonometric average of `besTestKernel k σ` for every $k \geq 3$. -/
theorem trigAvg_besTestKernel {k : ℕ} (hk : 3 ≤ k) (σ : ℝ) :
    trigAvg (besTestKernel k σ) = 1 := by
  have hfn : besTestKernel k σ = fun θ : ℝ ↦
      Real.cos (((0 : ℤ) : ℝ) * θ) * (1 + σ * Real.cos ((k : ℝ) * θ)) -
      Real.cos (((2 : ℤ) : ℝ) * θ) * (1 + σ * Real.cos ((k : ℝ) * θ)) := by
    ext θ
    simp only [besTestKernel, Int.cast_zero, zero_mul, Real.cos_zero, Int.cast_ofNat]
    ring
  rw [hfn, trigAvg_sub (by fun_prop) (by fun_prop), trigAvg_cos_mul_one_add,
    trigAvg_cos_mul_one_add]
  have hk0 : (0 : ℤ) + (k : ℤ) ≠ 0 := by omega
  have hk0' : (0 : ℤ) - (k : ℤ) ≠ 0 := by omega
  have h2 : (2 : ℤ) + (k : ℤ) ≠ 0 := by omega
  have h3 : (2 : ℤ) - (k : ℤ) ≠ 0 := by omega
  simp only [hk0, hk0', h2, h3, ↓reduceIte, show (2 : ℤ) ≠ 0 by omega]
  ring

private lemma trigAvg_cos_mul_besTestKernel {j k : ℕ} (hj : 3 ≤ j) (hk : 3 ≤ k) (σ : ℝ) :
    trigAvg (fun θ : ℝ ↦ Real.cos ((j : ℝ) * θ) * besTestKernel k σ θ) =
      (σ / 2) * (if j = k then 1 else 0) -
        (σ / 4) * ((if (j : ℤ) - (k : ℤ) + 2 = 0 then 1 else 0) +
          (if (j : ℤ) - (k : ℤ) - 2 = 0 then 1 else 0)) := by
  have hfn : (fun θ : ℝ ↦ Real.cos ((j : ℝ) * θ) * besTestKernel k σ θ) = fun θ : ℝ ↦
      Real.cos (((j : ℤ) : ℝ) * θ) * (1 + σ * Real.cos ((k : ℝ) * θ)) -
      ((1 / 2) * (Real.cos ((((j : ℤ) + 2 : ℤ) : ℝ) * θ) * (1 + σ * Real.cos ((k : ℝ) * θ))) +
       (1 / 2) *
        (Real.cos ((((j : ℤ) - 2 : ℤ) : ℝ) * θ) * (1 + σ * Real.cos ((k : ℝ) * θ)))) := by
    ext θ
    simp only [besTestKernel, Int.cast_natCast, Int.cast_add, Int.cast_sub, Int.cast_ofNat]
    rw [show ((j : ℝ) + 2) * θ = (j : ℝ) * θ + 2 * θ by ring,
      show ((j : ℝ) - 2) * θ = (j : ℝ) * θ - 2 * θ by ring, Real.cos_add, Real.cos_sub]
    ring
  rw [hfn, trigAvg_sub (by fun_prop) (by fun_prop), trigAvg_add (by fun_prop) (by fun_prop),
    trigAvg_const_mul, trigAvg_const_mul, trigAvg_cos_mul_one_add, trigAvg_cos_mul_one_add,
    trigAvg_cos_mul_one_add]
  have h1 : (j : ℤ) ≠ 0 := by omega
  have h2 : (j : ℤ) + (k : ℤ) ≠ 0 := by omega
  have h3 : (j : ℤ) + 2 ≠ 0 := by omega
  have h4 : (j : ℤ) + 2 + (k : ℤ) ≠ 0 := by omega
  have h5 : (j : ℤ) - 2 ≠ 0 := by omega
  have h6 : (j : ℤ) - 2 + (k : ℤ) ≠ 0 := by omega
  have hjk : ((j : ℤ) - (k : ℤ) = 0) ↔ j = k := by omega
  have hp : ((j : ℤ) + 2 - (k : ℤ) = 0) ↔ (j : ℤ) - (k : ℤ) + 2 = 0 := by omega
  have hm : ((j : ℤ) - 2 - (k : ℤ) = 0) ↔ (j : ℤ) - (k : ℤ) - 2 = 0 := by omega
  simp only [h1, h2, h3, h4, h5, h6, hjk, hp, hm, ↓reduceIte]
  ring

private lemma trigAvg_cos_pow_two_besTestKernel {k : ℕ} (hk : 3 ≤ k) (σ : ℝ) :
    trigAvg (fun θ : ℝ ↦ Real.cos θ ^ 2 * besTestKernel k σ θ) =
      1 / 4 - (σ / 8) * (if k = 4 then 1 else 0) := by
  have hfn : (fun θ : ℝ ↦ Real.cos θ ^ 2 * besTestKernel k σ θ) = fun θ : ℝ ↦
      (1 / 4) * (Real.cos (((0 : ℤ) : ℝ) * θ) * (1 + σ * Real.cos ((k : ℝ) * θ))) -
      (1 / 4) * (Real.cos (((4 : ℤ) : ℝ) * θ) * (1 + σ * Real.cos ((k : ℝ) * θ))) := by
    ext θ
    simp only [besTestKernel, Int.cast_zero, zero_mul, Real.cos_zero, Int.cast_ofNat]
    have hc4 : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
      simpa [show (4 : ℝ) * θ = 2 * (2 * θ) by ring] using Real.cos_two_mul (2 * θ)
    rw [hc4, Real.cos_two_mul θ]
    ring
  rw [hfn, trigAvg_sub (by fun_prop) (by fun_prop), trigAvg_const_mul, trigAvg_const_mul,
    trigAvg_cos_mul_one_add, trigAvg_cos_mul_one_add]
  have hk0 : (0 : ℤ) + (k : ℤ) ≠ 0 := by omega
  have hk0' : (0 : ℤ) - (k : ℤ) ≠ 0 := by omega
  have h2 : (4 : ℤ) + (k : ℤ) ≠ 0 := by omega
  have h3 : ((4 : ℤ) - (k : ℤ) = 0) ↔ k = 4 := by omega
  simp only [hk0, hk0', h2, h3, ↓reduceIte, show (4 : ℤ) ≠ 0 by omega]
  ring

/-- Two-sided bounds $0 \leq \mathrm{trigAvg}((\cos^2\theta - \cos 2\theta) T_{k,\sigma}) \leq
7/8$ for the quadratic mode ($j = 2$) against $T_{k,\sigma}$ when $k \geq 3$ and
$|\sigma| \leq 1$. -/
theorem bes_term_two_avg_bounds {k : ℕ} (hk : 3 ≤ k) {σ : ℝ} (hσ : |σ| ≤ 1) :
    0 ≤ trigAvg (fun θ : ℝ ↦ (Real.cos θ ^ 2 - Real.cos (2 * θ)) * besTestKernel k σ θ) ∧
    trigAvg (fun θ : ℝ ↦ (Real.cos θ ^ 2 - Real.cos (2 * θ)) * besTestKernel k σ θ) ≤ 7 / 8 := by
  have hker := continuous_besTestKernel k σ
  constructor
  · rw [← trigAvg_const 0]
    refine trigAvg_mono continuous_const (((Real.continuous_cos.pow 2).sub
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul hker) fun θ ↦
      mul_nonneg (by rw [Real.cos_two_mul]; nlinarith [Real.cos_le_one θ, Real.neg_one_le_cos θ])
        (besTestKernel_nonneg k hσ θ)
  · have hfn : (fun θ : ℝ ↦ (Real.cos θ ^ 2 - Real.cos (2 * θ)) * besTestKernel k σ θ) =
        fun θ : ℝ ↦
          ((3 / 4) * (Real.cos (((0 : ℤ) : ℝ) * θ) * (1 + σ * Real.cos ((k : ℝ) * θ))) -
           Real.cos (((2 : ℤ) : ℝ) * θ) * (1 + σ * Real.cos ((k : ℝ) * θ))) +
          (1 / 4) * (Real.cos (((4 : ℤ) : ℝ) * θ) * (1 + σ * Real.cos ((k : ℝ) * θ))) := by
      ext θ
      simp only [besTestKernel, Int.cast_zero, zero_mul, Real.cos_zero, Int.cast_ofNat]
      have hc4 : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
        simpa [show (4 : ℝ) * θ = 2 * (2 * θ) by ring] using Real.cos_two_mul (2 * θ)
      rw [hc4, Real.cos_two_mul θ]
      ring
    rw [hfn, trigAvg_add (by fun_prop) (by fun_prop), trigAvg_sub (by fun_prop) (by fun_prop),
      trigAvg_const_mul, trigAvg_const_mul, trigAvg_cos_mul_one_add, trigAvg_cos_mul_one_add,
      trigAvg_cos_mul_one_add]
    have hk0 : (0 : ℤ) + (k : ℤ) ≠ 0 := by omega
    have hk0' : (0 : ℤ) - (k : ℤ) ≠ 0 := by omega
    have h2 : (2 : ℤ) + (k : ℤ) ≠ 0 := by omega
    have h3 : (2 : ℤ) - (k : ℤ) ≠ 0 := by omega
    have h4 : (4 : ℤ) + (k : ℤ) ≠ 0 := by omega
    simp only [hk0, hk0', h2, h3, h4, ↓reduceIte, show (2 : ℤ) ≠ 0 by omega,
      show (4 : ℤ) ≠ 0 by omega]
    by_cases hk4 : (4 : ℤ) - (k : ℤ) = 0
    · simp only [hk4, ↓reduceIte]
      linarith [(abs_le.mp hσ).2]
    · simp only [hk4, ↓reduceIte]
      norm_num

/-- Off-diagonal trigonometric moment bound
$|\mathrm{trigAvg}((\cos^j\theta - \cos j\theta) T_{k,\sigma})| \leq 5/8$ for all $j, k \geq 3$
with $j \neq k$ and $|\sigma| \leq 1$. -/
theorem bes_term_ne_avg_abs_le {j k : ℕ} (hj : 3 ≤ j) (hk : 3 ≤ k) (hjk : j ≠ k)
    {σ : ℝ} (hσ : |σ| ≤ 1) :
    |trigAvg (fun θ : ℝ ↦
      (Real.cos θ ^ j - Real.cos ((j : ℝ) * θ)) * besTestKernel k σ θ)| ≤ 5 / 8 := by
  have hker := continuous_besTestKernel k σ
  have hc1 : Continuous (fun θ : ℝ ↦ Real.cos θ ^ j * besTestKernel k σ θ) :=
    (Real.continuous_cos.pow j).mul hker
  have hc2 : Continuous (fun θ : ℝ ↦ Real.cos ((j : ℝ) * θ) * besTestKernel k σ θ) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hker
  have hsplit : (fun θ : ℝ ↦ (Real.cos θ ^ j - Real.cos ((j : ℝ) * θ)) * besTestKernel k σ θ) =
      fun θ : ℝ ↦ Real.cos θ ^ j * besTestKernel k σ θ -
        Real.cos ((j : ℝ) * θ) * besTestKernel k σ θ := by ext θ; ring
  rw [hsplit, trigAvg_sub hc1 hc2]
  have hpart1 : |trigAvg (fun θ : ℝ ↦ Real.cos θ ^ j * besTestKernel k σ θ)| ≤ 3 / 8 := by
    have hle := trigAvg_abs_le hc1 (g := fun θ : ℝ ↦ Real.cos θ ^ 2 * besTestKernel k σ θ)
      ((Real.continuous_cos.pow 2).mul hker) fun θ ↦ by
      rw [abs_mul, abs_pow, abs_of_nonneg (besTestKernel_nonneg k hσ θ)]
      refine mul_le_mul_of_nonneg_right ?_ (besTestKernel_nonneg k hσ θ)
      rw [← sq_abs]
      exact pow_le_pow_of_le_one (abs_nonneg _) (Real.abs_cos_le_one θ) (by omega)
    refine hle.trans (by
      rw [trigAvg_cos_pow_two_besTestKernel hk σ]
      by_cases hk4 : k = 4
      · simp only [hk4, ↓reduceIte, mul_one]
        linarith [(abs_le.mp hσ).1]
      · simp only [hk4, ↓reduceIte, mul_zero]
        norm_num)
  have hpart2 : |trigAvg (fun θ : ℝ ↦ Real.cos ((j : ℝ) * θ) * besTestKernel k σ θ)| ≤ 1 / 4 := by
    rw [trigAvg_cos_mul_besTestKernel hj hk σ, ite_eq_right_iff.mpr fun h ↦ False.elim (hjk h)]
    simp only [mul_zero, zero_sub, abs_neg, abs_mul, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hind : |(if (j : ℤ) - (k : ℤ) + 2 = 0 then (1 : ℝ) else 0) +
        (if (j : ℤ) - (k : ℤ) - 2 = 0 then 1 else 0)| ≤ 1 := by
      by_cases h1 : (j : ℤ) - (k : ℤ) + 2 = 0
      · have h2 : (j : ℤ) - (k : ℤ) - 2 ≠ 0 := by omega
        simp [h1, h2]
      · by_cases h2 : (j : ℤ) - (k : ℤ) - 2 = 0 <;> simp [h1, h2]
    exact (mul_le_mul (div_le_div_of_nonneg_right hσ (by norm_num)) hind (abs_nonneg _)
      (by norm_num)).trans_eq (mul_one _)
  exact (abs_sub _ _).trans (by linarith)

private lemma trigAvg_cos_pow_four_besTestKernel {k : ℕ} (hk : 3 ≤ k) (σ : ℝ) :
    trigAvg (fun θ : ℝ ↦ Real.cos θ ^ 4 * besTestKernel k σ θ) =
      1 / 8 - (σ / 16) * (if k = 4 then 1 else 0) - (σ / 32) * (if k = 6 then 1 else 0) := by
  have hfn : (fun θ : ℝ ↦ Real.cos θ ^ 4 * besTestKernel k σ θ) = fun θ : ℝ ↦
      ((1 / 8) * (Real.cos (((0 : ℤ) : ℝ) * θ) * (1 + σ * Real.cos ((k : ℝ) * θ))) +
       (1 / 16) * (Real.cos (((2 : ℤ) : ℝ) * θ) * (1 + σ * Real.cos ((k : ℝ) * θ)))) -
      ((1 / 8) * (Real.cos (((4 : ℤ) : ℝ) * θ) * (1 + σ * Real.cos ((k : ℝ) * θ))) +
       (1 / 16) * (Real.cos (((6 : ℤ) : ℝ) * θ) * (1 + σ * Real.cos ((k : ℝ) * θ)))) := by
    ext θ
    simp only [besTestKernel, Int.cast_zero, zero_mul, Real.cos_zero, Int.cast_ofNat]
    have hc4 : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
      simpa [show (4 : ℝ) * θ = 2 * (2 * θ) by ring] using Real.cos_two_mul (2 * θ)
    have hc6 : Real.cos (6 * θ) = 4 * Real.cos (2 * θ) ^ 3 - 3 * Real.cos (2 * θ) := by
      simpa [show (6 : ℝ) * θ = 3 * (2 * θ) by ring] using Real.cos_three_mul (2 * θ)
    rw [hc6, hc4, Real.cos_two_mul θ]
    ring
  rw [hfn, trigAvg_sub (by fun_prop) (by fun_prop), trigAvg_add (by fun_prop) (by fun_prop),
    trigAvg_add (by fun_prop) (by fun_prop), trigAvg_const_mul, trigAvg_const_mul,
    trigAvg_const_mul, trigAvg_const_mul, trigAvg_cos_mul_one_add, trigAvg_cos_mul_one_add,
    trigAvg_cos_mul_one_add, trigAvg_cos_mul_one_add]
  have hk0 : (0 : ℤ) + (k : ℤ) ≠ 0 := by omega
  have hk0' : (0 : ℤ) - (k : ℤ) ≠ 0 := by omega
  have h2 : (2 : ℤ) + (k : ℤ) ≠ 0 := by omega
  have h3 : (2 : ℤ) - (k : ℤ) ≠ 0 := by omega
  have h4 : (4 : ℤ) + (k : ℤ) ≠ 0 := by omega
  have h5 : (6 : ℤ) + (k : ℤ) ≠ 0 := by omega
  have hk4 : ((4 : ℤ) - (k : ℤ) = 0) ↔ k = 4 := by omega
  have hk6 : ((6 : ℤ) - (k : ℤ) = 0) ↔ k = 6 := by omega
  simp only [hk0, hk0', h2, h3, h4, h5, hk4, hk6, ↓reduceIte, show (2 : ℤ) ≠ 0 by omega,
    show (4 : ℤ) ≠ 0 by omega, show (6 : ℤ) ≠ 0 by omega]
  ring

/-- Diagonal negative-drift bound
$a_k \cdot \mathrm{trigAvg}((\cos^k\theta - \cos k\theta) T_{k,\sigma}) \leq -\frac{11}{32}|a_k|$
for $k \geq 3$ with sign choice $\sigma = \mathrm{sgn}(a_k) \in \{\pm 1\}$. -/
theorem bes_term_diag_avg_le {k : ℕ} (hk : 3 ≤ k) (ak : ℝ) :
    let σ : ℝ := if 0 ≤ ak then 1 else -1
    ak * trigAvg (fun θ : ℝ ↦
      (Real.cos θ ^ k - Real.cos ((k : ℝ) * θ)) * besTestKernel k σ θ) ≤ -(11 / 32) * |ak| := by
  intro σ
  have hσ_abs : |σ| = 1 := by simp only [σ]; split_ifs <;> norm_num
  have hσ_sq : σ ^ 2 = 1 := by simp only [σ]; split_ifs <;> norm_num
  have hak_eq : ak = σ * |ak| := by
    simp only [σ]
    split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · push Not at h
      rw [abs_of_neg h]
      ring
  have hker := continuous_besTestKernel k σ
  have hc1 : Continuous (fun θ : ℝ ↦ Real.cos θ ^ k * besTestKernel k σ θ) :=
    (Real.continuous_cos.pow k).mul hker
  have hc2 : Continuous (fun θ : ℝ ↦ Real.cos ((k : ℝ) * θ) * besTestKernel k σ θ) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hker
  have hsplit : (fun θ : ℝ ↦ (Real.cos θ ^ k - Real.cos ((k : ℝ) * θ)) * besTestKernel k σ θ) =
      fun θ : ℝ ↦ Real.cos θ ^ k * besTestKernel k σ θ -
        Real.cos ((k : ℝ) * θ) * besTestKernel k σ θ := by ext θ; ring
  rw [hsplit, trigAvg_sub hc1 hc2, trigAvg_cos_mul_besTestKernel hk hk σ]
  simp only [↓reduceIte, mul_one, sub_self, zero_add, zero_sub,
    show (2 : ℤ) ≠ 0 by omega, show (-2 : ℤ) ≠ 0 by omega, add_zero, mul_zero, sub_zero]
  have hfirst : ak * trigAvg (fun θ : ℝ ↦ Real.cos θ ^ k * besTestKernel k σ θ) ≤
      (5 / 32) * |ak| := by
    by_cases hk3 : k = 3
    · subst hk3
      have htrig : ∀ θ : ℝ, Real.cos θ ^ 3 * (1 - Real.cos (2 * θ)) =
          (1 / 4) * Real.cos θ - (1 / 8) * Real.cos (3 * θ) - (1 / 8) * Real.cos (5 * θ) :=
        fun θ ↦ by
          have hc5 : Real.cos (5 * θ) = Real.cos (2 * θ) * Real.cos (3 * θ) -
              Real.sin (2 * θ) * Real.sin (3 * θ) := by
            simpa [show (5 : ℝ) * θ = 2 * θ + 3 * θ by ring] using Real.cos_add (2 * θ) (3 * θ)
          rw [hc5, Real.sin_two_mul, Real.sin_three_mul, Real.cos_two_mul, Real.cos_three_mul]
          have hs2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
            linarith [Real.sin_sq_add_cos_sq θ]
          calc Real.cos θ ^ 3 * (1 - (2 * Real.cos θ ^ 2 - 1))
              = (1 / 4) * Real.cos θ - (1 / 8) * (4 * Real.cos θ ^ 3 - 3 * Real.cos θ) -
                  (1 / 8) * ((2 * Real.cos θ ^ 2 - 1) * (4 * Real.cos θ ^ 3 - 3 * Real.cos θ) -
                    2 * Real.cos θ * (1 - Real.cos θ ^ 2) *
                      (3 - 4 * (1 - Real.cos θ ^ 2))) := by ring
            _ = (1 / 4) * Real.cos θ - (1 / 8) * (4 * Real.cos θ ^ 3 - 3 * Real.cos θ) -
                  (1 / 8) * ((2 * Real.cos θ ^ 2 - 1) * (4 * Real.cos θ ^ 3 - 3 * Real.cos θ) -
                    2 * Real.sin θ * Real.cos θ * (3 * Real.sin θ - 4 * Real.sin θ ^ 3)) := by
                  rw [← hs2]
                  ring
      have hfn : (fun θ : ℝ ↦ Real.cos θ ^ 3 * besTestKernel 3 σ θ) = fun θ : ℝ ↦
          (1 / 4) * (Real.cos (((1 : ℤ) : ℝ) * θ) * (1 + σ * Real.cos (((3 : ℕ) : ℝ) * θ))) -
          ((1 / 8) * (Real.cos (((3 : ℤ) : ℝ) * θ) * (1 + σ * Real.cos (((3 : ℕ) : ℝ) * θ))) +
           (1 / 8) * (Real.cos (((5 : ℤ) : ℝ) * θ) *
            (1 + σ * Real.cos (((3 : ℕ) : ℝ) * θ)))) := by
        ext θ
        simp only [besTestKernel, ← mul_assoc, htrig θ, Int.cast_one, one_mul, Int.cast_ofNat]
        ring
      have hval : trigAvg (fun θ : ℝ ↦ Real.cos θ ^ 3 * besTestKernel 3 σ θ) = -(σ / 16) := by
        rw [hfn, trigAvg_sub (by fun_prop) (by fun_prop), trigAvg_add (by fun_prop) (by fun_prop),
          trigAvg_const_mul, trigAvg_const_mul, trigAvg_const_mul, trigAvg_cos_mul_one_add,
          trigAvg_cos_mul_one_add, trigAvg_cos_mul_one_add]
        norm_num
        ring
      rw [hval]
      conv_lhs => rw [hak_eq]
      rw [show σ * |ak| * -(σ / 16) = -(1 / 16) * (σ ^ 2 * |ak|) by ring, hσ_sq]
      linarith [abs_nonneg ak]
    · by_cases hk4 : k = 4
      · subst hk4
        rw [trigAvg_cos_pow_four_besTestKernel (by omega) σ]
        simp only [↓reduceIte, show (4 : ℕ) ≠ 6 by omega, mul_one, mul_zero, sub_zero]
        conv_lhs => rw [hak_eq]
        rw [show σ * |ak| * (1 / 8 - σ / 16) = (σ / 8 - σ ^ 2 / 16) * |ak| by ring, hσ_sq]
        exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hσ_abs.le).2]) (abs_nonneg ak)
      · have havg4 : trigAvg (fun θ : ℝ ↦ Real.cos θ ^ 4 * besTestKernel k σ θ) ≤ 5 / 32 := by
          rw [trigAvg_cos_pow_four_besTestKernel hk σ]
          simp only [hk4, ↓reduceIte, mul_zero, sub_zero]
          by_cases hk6 : k = 6
          · simp only [hk6, ↓reduceIte, mul_one]
            linarith [(abs_le.mp hσ_abs.le).1]
          · simp only [hk6, ↓reduceIte, mul_zero]
            norm_num
        have habs_le : |trigAvg (fun θ : ℝ ↦ Real.cos θ ^ k * besTestKernel k σ θ)| ≤ 5 / 32 :=
          (trigAvg_abs_le hc1 (g := fun θ : ℝ ↦ Real.cos θ ^ 4 * besTestKernel k σ θ)
            ((Real.continuous_cos.pow 4).mul hker) fun θ ↦ by
            rw [abs_mul, abs_pow, abs_of_nonneg (besTestKernel_nonneg k hσ_abs.le θ)]
            refine mul_le_mul_of_nonneg_right ?_ (besTestKernel_nonneg k hσ_abs.le θ)
            have h4 : |Real.cos θ| ^ k ≤ |Real.cos θ| ^ 4 :=
              pow_le_pow_of_le_one (abs_nonneg _) (Real.abs_cos_le_one θ) (by omega)
            exact h4.trans_eq (Even.pow_abs (by decide) _)).trans havg4
        calc ak * trigAvg (fun θ : ℝ ↦ Real.cos θ ^ k * besTestKernel k σ θ)
            ≤ |ak * trigAvg (fun θ : ℝ ↦ Real.cos θ ^ k * besTestKernel k σ θ)| := le_abs_self _
          _ = |ak| * |trigAvg _| := abs_mul _ _
          _ ≤ |ak| * (5 / 32) := mul_le_mul_of_nonneg_left habs_le (abs_nonneg _)
          _ = (5 / 32) * |ak| := mul_comm _ _
  have hmain : ak * (σ / 2) = (1 / 2) * |ak| := by
    conv_lhs => rw [hak_eq]
    rw [show σ * |ak| * (σ / 2) = σ ^ 2 * ((1 / 2) * |ak|) by ring, hσ_sq, one_mul]
  linarith

/-! ### Head-to-Tail Cumulant Domination Extension -/

/-- Transfers cumulant domination $r_*^{m-2} |a_m| \leq |a_2|$ from the finite head
$2 \leq m \leq L$ to all $j \geq 2$ whenever $r_* \leq s / (64 L)$ and the tail beyond $L$ at
scale $s$ is bounded by the head sum. -/
theorem tail_domination_from_head {s rStar : ℝ} {L : ℕ} {a : ℕ → ℝ}
    (hs : 0 < s) (hL : 2 < L) (hr_pos : 0 < rStar) (hr_le : rStar ≤ s / (64 * (L : ℝ)))
    (hsumm : Summable (fun j : ℕ ↦ |a (j + (L + 1))| * s ^ (j + (L + 1))))
    (hcut : (∑' j : ℕ, |a (j + (L + 1))| * s ^ (j + (L + 1))) ≤
      ∑ m ∈ Finset.Icc 2 L, |a m| * s ^ m)
    (hhead : ∀ m ∈ Finset.Icc 2 L, rStar ^ (m - 2) * |a m| ≤ |a 2|) :
    ∀ j : ℕ, 2 ≤ j → rStar ^ (j - 2) * |a j| ≤ |a 2| := by
  intro j hj2
  by_cases hjL : j ≤ L
  · exact hhead j (Finset.mem_Icc.mpr ⟨hj2, hjL⟩)
  · push Not at hjL
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr_le_s : rStar ≤ s := le_trans hr_le (div_le_self hs.le (by
      have : (3 : ℝ) ≤ (L : ℝ) := Nat.ofNat_le_cast.mpr hL
      linarith))
    have hsingle : |a j| * s ^ j ≤ ∑' i : ℕ, |a (i + (L + 1))| * s ^ (i + (L + 1)) := by
      rw [show j = (j - (L + 1)) + (L + 1) by omega]
      exact hsumm.le_tsum (j - (L + 1)) fun i _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hs.le _)
    have hsum_head :
        rStar ^ (L - 2) * (∑ m ∈ Finset.Icc 2 L, |a m| * s ^ m) ≤ (L : ℝ) * |a 2| * s ^ L := by
      rw [Finset.mul_sum]
      calc (∑ m ∈ Finset.Icc 2 L, rStar ^ (L - 2) * (|a m| * s ^ m))
          ≤ ∑ _ ∈ Finset.Icc 2 L, |a 2| * s ^ L := Finset.sum_le_sum fun m hm ↦ by
            obtain ⟨hm2, hmL⟩ := Finset.mem_Icc.mp hm
            have hpow_s : rStar ^ (L - m) * s ^ m ≤ s ^ L :=
              (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr_pos.le hr_le_s _)
                (pow_nonneg hs.le _)).trans_eq (by rw [← pow_add, Nat.sub_add_cancel hmL])
            calc rStar ^ (L - 2) * (|a m| * s ^ m)
                  = (rStar ^ (m - 2) * |a m|) * (rStar ^ (L - m) * s ^ m) := by
                      rw [show L - 2 = (m - 2) + (L - m) by omega, pow_add]
                      ring
              _ ≤ |a 2| * s ^ L := mul_le_mul (hhead m hm) hpow_s (by positivity) (abs_nonneg _)
        _ = ((Finset.Icc 2 L).card : ℝ) * (|a 2| * s ^ L) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (L : ℝ) * (|a 2| * s ^ L) := mul_le_mul_of_nonneg_right
              (by rw [Nat.card_Icc]; exact Nat.cast_le.mpr (by omega)) (by positivity)
        _ = (L : ℝ) * |a 2| * s ^ L := by ring
    have hj_bd : rStar ^ (L - 2) * (|a j| * s ^ j) ≤ (L : ℝ) * |a 2| * s ^ L :=
      (mul_le_mul_of_nonneg_left (hsingle.trans hcut) (pow_nonneg hr_pos.le _)).trans hsum_head
    have hr_jL : rStar ^ (j - L) ≤ (s / (64 * (L : ℝ))) * s ^ (j - L - 1) := by
      rw [show rStar ^ (j - L) = rStar * rStar ^ (j - L - 1) by
        rw [← pow_succ', show j - L - 1 + 1 = j - L by omega]]
      exact mul_le_mul hr_le (pow_le_pow_left₀ hr_pos.le hr_le_s _)
        (pow_nonneg hr_pos.le _) (by positivity)
    have hprod_le : (rStar ^ (j - 2) * |a j|) * s ^ j ≤ |a 2| * s ^ j := by
      have hs_join : s * s ^ (j - L - 1) * s ^ L = s ^ j := by
        rw [← pow_succ', show j - L - 1 + 1 = j - L by omega, ← pow_add,
          Nat.sub_add_cancel (le_of_lt hjL)]
      calc (rStar ^ (j - 2) * |a j|) * s ^ j
          = rStar ^ (j - L) * (rStar ^ (L - 2) * (|a j| * s ^ j)) := by
              rw [show j - 2 = (j - L) + (L - 2) by omega, pow_add]
              ring
        _ ≤ ((s / (64 * (L : ℝ))) * s ^ (j - L - 1)) * ((L : ℝ) * |a 2| * s ^ L) :=
              mul_le_mul hr_jL hj_bd (by positivity) (by positivity)
        _ = (1 / 64) * |a 2| * (s * s ^ (j - L - 1) * s ^ L) := by field_simp [hL_pos.ne']
        _ = (1 / 64) * |a 2| * s ^ j := by rw [hs_join]
        _ ≤ |a 2| * s ^ j := by nlinarith [mul_nonneg (abs_nonneg (a 2)) (pow_nonneg hs.le j)]
    exact le_of_mul_le_mul_right hprod_le (pow_pos hs j)

end Papers.arxiv_2102_07699

end

end
