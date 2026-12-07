module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianxiong Wang, Mihai-Alin Badiu, Gaojie
   Chen, Justin P. Coon, "Performance Analysis of IOS-Assisted NOMA System with Channel
   Correlation and Phase Errors", arXiv:2112.11512 (v2), https://arxiv.org/abs/2112.11512.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2112_11512.GaussianChannelMoments

/-!
# End-to-End Planar Channel Hardening & Asymptotic Rate Equivalences on Gaussian Laws

Zero-callback end-to-end formalization under standard Lean axioms of planar channel hardening
(Proposition 3, Remark 4), large-array rate equivalences (Propositions 5–6), and user-$R$ / OMA
asymptotic limits (Remarks 7–8) of Wang, Badiu, Chen, and Coon (`arXiv:2112.11512v2`) on
`singleUserGaussianLaw`, `twoUserLaw`, `uncorrTwoUserLaw`, `twoUserProcessLaw`, and
`uncorrTwoUserProcessLaw`.

## Main declarations

* `singleUser_l2_planar_tendsto_zero`, `singleUser_scaled_var_tendsto_zero`: planar $L^2$ channel
  hardening and fourth/sixth-moment scaled variance convergence.
* `prop3_twoUserLaw_channelHardening_prob`, `prop3_uncorrTwoUserLaw_channelHardening_prob`,
  `prop3_twoUserProcessLaw_channelHardening_prob`,
  `prop3_uncorrTwoUserProcessLaw_channelHardening_prob`: Proposition 3 and Remark 4.
* `prop5_twoUserLaw_rateT_asymp_upperBound`, `prop5_twoUserLaw_rateT_asymp_largeArray`,
  `prop5_uncorrTwoUserLaw_rateT_asymp_largeArray`, `prop5_twoUserProcessLaw_rateT_asymp_upperBound`,
  `prop5_twoUserProcessLaw_rateT_asymp_largeArray`: Proposition 5.
* `remark7_twoUserLaw_rateR_tendsto`, `remark7_twoUserProcessLaw_rateR_tendsto`: Remark 7.
* `prop6_twoUserLaw_rateT_asymp_uncorrelated`, `prop6_twoUserProcessLaw_rateT_asymp_uncorrelated`:
  Proposition 6.
* `remark8_twoUserLaw_omaRateT_asymp_largeArray`, `remark8_twoUserLaw_omaRateR_asymp_largeArray`,
  `remark8_twoUserLaw_omaRateT_asymp_uncorrelated`,
  `remark8_twoUserProcessLaw_omaRateT_asymp_largeArray`,
  `remark8_twoUserProcessLaw_omaRateR_asymp_largeArray`,
  `remark8_twoUserProcessLaw_omaRateT_asymp_uncorrelated`: Remark 8.

## Source correspondence

* `irs.tex`: Section IV-A (Proposition 3, Remark 4), Section IV-C
  (Propositions 5–6, Remarks 7–8), and Appendices D–F.

## Formalization Notes

None (for the Remark 6 uniform-phase erratum, see `UniformPhaseAsymptotics.lean`,
`UniformPhaseGap.lean`, `UniformPhaseRateEquivalence.lean`, and `README.md`
(`## Formalization Notes`)).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Complex Matrix Filter Set
open scoped Topology Real Matrix ComplexConjugate ComplexOrder

namespace Papers.arxiv_2112_11512
open TauCeti.Probability
open scoped Papers.arxiv_2112_11512

/-! ### Section 3: Planar Channel Hardening, Props 3–6 & Remarks 4, 7–8 on Concrete Laws -/

private theorem integrable_sub_sq_of_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {H : Ω → ℝ} (hH2 : Integrable (fun ω ↦ H ω ^ 2) μ)
    (hH : Integrable H μ) (c : ℝ) : Integrable (fun ω ↦ (H ω - c) ^ 2) μ :=
  ((hH2.sub (hH.const_mul (2 * c))).add (integrable_const (c ^ 2))).congr
    (.of_forall fun ω ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring)

private theorem singleUser_planar_cov_props (N_h N : ℕ) (l w l_0 lam : ℝ)
    {ν : Measure ℝ} {ε_u : ℝ} (hν : IsSymmetricPhaseMeasure ν ε_u) :
    let C := spatialCorrMatrixComplex N_h l w l_0 lam N
    let R := spatialCorrMatrix N_h l w l_0 lam N
    let μ := singleUserGaussianLaw C C (phaseVecLaw ν N)
    let W : Fin N → SingleUserSample N → ℂ := fun m p ↦
      ((‖p.1 m‖ * ‖p.2.1 m‖ : ℝ) : ℂ) * Complex.exp (I * (p.2.2 m : ℂ))
    let a : ℂ := (((Real.pi / 4) * ε_u : ℝ) : ℂ)
    (∀ m, Integrable (fun p ↦ ((W m p).re - a.re) ^ 2) μ) ∧
    (∀ m n, Integrable (fun p ↦ ((W m p).re - a.re) * ((W n p).re - a.re)) μ) ∧
    (∀ m, ∫ p, ((W m p).re - a.re) ^ 2 ∂μ ≤ 1) ∧
    (∀ m n : Fin N, m ≠ n → |∫ p, ((W m p).re - a.re) * ((W n p).re - a.re) ∂μ| ≤
      |(envelopeCorr (R m n ^ 2)) ^ 2 - Real.pi ^ 2 / 16| * 1) ∧
    (∀ m, Integrable (fun p ↦ ((W m p).im - a.im) ^ 2) μ) ∧
    (∀ m n, Integrable (fun p ↦ ((W m p).im - a.im) * ((W n p).im - a.im)) μ) ∧
    (∀ m, ∫ p, ((W m p).im - a.im) ^ 2 ∂μ ≤ 1) ∧
    (∀ m n : Fin N, m ≠ n → |∫ p, ((W m p).im - a.im) * ((W n p).im - a.im) ∂μ| ≤
      |(envelopeCorr (R m n ^ 2)) ^ 2 - Real.pi ^ 2 / 16| * 1) := by
  have := hν.toIsProbabilityMeasure; intro C R μ W a
  let μ_G := properComplexGaussianMeasure 0 C; let μ_phi := phaseVecLaw ν N
  have hC : C.PosSemidef := posSemidef_spatialCorrMatrixComplex N_h l w l_0 lam N
  have hdiag : ∀ m : Fin N, C m m = 1 := fun m ↦ by simp [C]
  have hW_re m p : (W m p).re = ‖p.1 m‖ * ‖p.2.1 m‖ * Real.cos (p.2.2 m) := by
    dsimp [W]; rw [Complex.re_ofReal_mul, mul_comm I, Complex.exp_ofReal_mul_I_re]
  have hW_im m p : (W m p).im = ‖p.1 m‖ * ‖p.2.1 m‖ * Real.sin (p.2.2 m) := by
    dsimp [W]; rw [Complex.im_ofReal_mul, mul_comm I, Complex.exp_ofReal_mul_I_im]
  have hG1 (m : Fin N) : Integrable (fun w : Fin N → ℂ ↦ ‖w m‖) μ_G :=
    (integrable_norm_pow_properComplexGaussianMeasure C m one_ne_zero).congr
      (.of_forall fun _ ↦ by simp)
  have hG2 (m n : Fin N) : Integrable (fun w : Fin N → ℂ ↦ ‖w m‖ * ‖w n‖) μ_G :=
    ((memLp_apply_properComplexGaussianMeasure 0 C m 2 (by simp)).norm).integrable_mul
      ((memLp_apply_properComplexGaussianMeasure 0 C n 2 (by simp)).norm)
  have h1trig {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hb : ∀ θ, |ψ θ| ≤ 1) (m : Fin N) :
      Integrable (fun p : SingleUserSample N ↦ ‖p.1 m‖ * ‖p.2.1 m‖ * ψ (p.2.2 m)) μ :=
    ((hG1 m).mul_prod ((hG1 m).mul_prod ((integrable_const (1 : ℝ)).mono'
      (hψ.comp (continuous_apply m)).aestronglyMeasurable
      (.of_forall fun _ ↦ (Real.norm_eq_abs _).trans_le (hb _))))).congr
      (.of_forall fun _ ↦ (mul_assoc _ _ _).symm)
  have hint2 {g : (Fin N → ℝ) → ℝ} (hg : Continuous g) (hb : ∀ φ, |g φ| ≤ 1) (m n : Fin N) :
      Integrable (fun p : SingleUserSample N ↦
        (‖p.1 m‖ * ‖p.2.1 m‖) * (‖p.1 n‖ * ‖p.2.1 n‖) * g p.2.2) μ :=
    ((hG2 m n).mul_prod ((hG2 m n).mul_prod ((integrable_const (1 : ℝ)).mono'
      hg.aestronglyMeasurable (.of_forall fun φ ↦ (Real.norm_eq_abs _).trans_le (hb φ))))).congr
      (.of_forall fun _ ↦ by simp only; ring)
  have h2trig {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hb : ∀ θ, |ψ θ| ≤ 1) (m n : Fin N) :
      Integrable (fun p : SingleUserSample N ↦
        (‖p.1 m‖ * ‖p.2.1 m‖ * ψ (p.2.2 m)) * (‖p.1 n‖ * ‖p.2.1 n‖ * ψ (p.2.2 n))) μ :=
    (hint2 (g := fun φ ↦ ψ (φ m) * ψ (φ n)) (by fun_prop) (fun _ ↦ by
      rw [abs_mul]; exact (mul_le_mul (hb _) (hb _) (abs_nonneg _) zero_le_one).trans_eq
        (mul_one 1)) m n).congr (.of_forall fun _ ↦ by ring)
  have hμ : μ = μ_G.prod (μ_G.prod μ_phi) := rfl
  have hI1 (f : (Fin N → ℝ) → ℝ) (m : Fin N) :
      ∫ p : SingleUserSample N, ‖p.1 m‖ * ‖p.2.1 m‖ * f p.2.2 ∂μ =
        (∫ w : Fin N → ℂ, ‖w m‖ ∂μ_G) ^ 2 * ∫ φ, f φ ∂μ_phi := by
    rw [hμ, show (fun p : SingleUserSample N ↦ ‖p.1 m‖ * ‖p.2.1 m‖ * f p.2.2) =
        fun p ↦ ‖p.1 m‖ * (‖p.2.1 m‖ * f p.2.2) from funext fun _ ↦ mul_assoc _ _ _,
      integral_prod_mul (f := fun u : Fin N → ℂ ↦ ‖u m‖)
        (g := fun q : (Fin N → ℂ) × (Fin N → ℝ) ↦ ‖q.1 m‖ * f q.2),
      integral_prod_mul (f := fun h : Fin N → ℂ ↦ ‖h m‖) (g := f), sq, mul_assoc]
  have hI2 (g : (Fin N → ℝ) → ℝ) (m n : Fin N) :
      ∫ p : SingleUserSample N, (‖p.1 m‖ * ‖p.2.1 m‖) * (‖p.1 n‖ * ‖p.2.1 n‖) * g p.2.2 ∂μ =
        (∫ w : Fin N → ℂ, ‖w m‖ * ‖w n‖ ∂μ_G) ^ 2 * ∫ φ, g φ ∂μ_phi := by
    rw [hμ, show (fun p : SingleUserSample N ↦ (‖p.1 m‖ * ‖p.2.1 m‖) * (‖p.1 n‖ * ‖p.2.1 n‖) *
          g p.2.2) = fun p ↦ (‖p.1 m‖ * ‖p.1 n‖) * ((‖p.2.1 m‖ * ‖p.2.1 n‖) * g p.2.2)
        from funext fun _ ↦ by ring,
      integral_prod_mul (f := fun u : Fin N → ℂ ↦ ‖u m‖ * ‖u n‖)
        (g := fun q : (Fin N → ℂ) × (Fin N → ℝ) ↦ (‖q.1 m‖ * ‖q.1 n‖) * g q.2),
      integral_prod_mul (f := fun h : Fin N → ℂ ↦ ‖h m‖ * ‖h n‖) (g := g), sq, mul_assoc]
  have heval {ψ : ℝ → ℝ} (hψ : Continuous ψ) (m : Fin N) : ∫ φ, ψ (φ m) ∂μ_phi = ∫ θ, ψ θ ∂ν := by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ ν) m
    rw [show μ_phi = Measure.pi (fun _ : Fin N ↦ ν) from phaseVecLaw_def ν N,
      ← integral_map hmp.measurable.aemeasurable hψ.aestronglyMeasurable, hmp.map_eq]
  have hm_re (m : Fin N) : ∫ p, (W m p).re ∂μ = a.re := by
    simp_rw [hW_re]; rw [hI1 (fun φ ↦ Real.cos (φ m)) m,
      integral_norm_properComplexGaussianMeasure hC m (hdiag m),
      heval Real.continuous_cos m, hν.integral_cos, div_pow, Real.sq_sqrt Real.pi_pos.le]
    dsimp [a]; norm_num
  have hm_im (m : Fin N) : ∫ p, (W m p).im ∂μ = a.im := by
    simp_rw [hW_im]; rw [hI1 (fun φ ↦ Real.sin (φ m)) m, heval Real.continuous_sin m,
      hν.integral_sin, mul_zero]; rfl
  have h1re m : Integrable (fun p ↦ (W m p).re) μ := by
    simp_rw [hW_re]; exact h1trig Real.continuous_cos Real.abs_cos_le_one m
  have h1im m : Integrable (fun p ↦ (W m p).im) μ := by
    simp_rw [hW_im]; exact h1trig Real.continuous_sin Real.abs_sin_le_one m
  have h2re m n : Integrable (fun p ↦ (W m p).re * (W n p).re) μ := by
    simp_rw [hW_re]; exact h2trig Real.continuous_cos Real.abs_cos_le_one m n
  have h2im m n : Integrable (fun p ↦ (W m p).im * (W n p).im) μ := by
    simp_rw [hW_im]; exact h2trig Real.continuous_sin Real.abs_sin_le_one m n
  have hcov_int {X : Fin N → SingleUserSample N → ℝ} (h1 : ∀ m, Integrable (X m) μ)
      (h2 : ∀ m n, Integrable (fun p ↦ X m p * X n p) μ) (b : ℝ) (m n : Fin N) :
      Integrable (fun p ↦ (X m p - b) * (X n p - b)) μ :=
    ((((h2 m n).sub ((h1 m).const_mul b)).sub ((h1 n).const_mul b)).add
      (integrable_const (b ^ 2))).congr
        (.of_forall fun _ ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring)
  have hcov_eq {X : Fin N → SingleUserSample N → ℝ} (h1 : ∀ m, Integrable (X m) μ)
      (h2 : ∀ m n, Integrable (fun p ↦ X m p * X n p) μ) {b : ℝ}
      (hm : ∀ m, ∫ p, X m p ∂μ = b) (m n : Fin N) :
      ∫ p, (X m p - b) * (X n p - b) ∂μ = ∫ p, X m p * X n p ∂μ - b ^ 2 := by
    have h21a : Integrable (fun p ↦ X m p * X n p - b * X m p) μ :=
      (h2 m n).sub ((h1 m).const_mul b)
    have h21 : Integrable (fun p ↦ X m p * X n p - b * X m p - b * X n p) μ :=
      h21a.sub ((h1 n).const_mul b)
    rw [show (fun p ↦ (X m p - b) * (X n p - b)) =
        fun p ↦ (X m p * X n p - b * X m p - b * X n p) + b ^ 2 from funext fun _ ↦ by ring,
      integral_add h21 (integrable_const (b ^ 2)), integral_sub h21a ((h1 n).const_mul b),
      integral_sub (h2 m n) ((h1 m).const_mul b), integral_const_mul, integral_const_mul, hm m,
      hm n, integral_const, probReal_univ, one_smul]; ring
  have hvar_le_one {X : Fin N → SingleUserSample N → ℝ} (h1 : ∀ m, Integrable (X m) μ)
      (h2 : ∀ m n, Integrable (fun p ↦ X m p * X n p) μ) {b : ℝ} (hm : ∀ m, ∫ p, X m p ∂μ = b)
      (hle : ∀ m p, X m p ^ 2 ≤ (‖p.1 m‖ * ‖p.2.1 m‖) ^ 2) (m : Fin N) :
      ∫ p, (X m p - b) ^ 2 ∂μ ≤ 1 := by
    rw [show (fun p ↦ (X m p - b) ^ 2) = fun p ↦ (X m p - b) * (X m p - b) from funext fun _ ↦ sq _,
      hcov_eq h1 h2 hm m m]
    have hX2 : ∫ p, X m p * X m p ∂μ ≤ ∫ p, (‖p.1 m‖ * ‖p.2.1 m‖) * (‖p.1 m‖ * ‖p.2.1 m‖) * 1 ∂μ :=
      integral_mono (h2 m m)
        (hint2 (g := fun _ ↦ (1 : ℝ)) continuous_const (fun _ ↦ by norm_num) m m)
        fun p ↦ by rw [← sq]; exact (hle m p).trans_eq (by ring)
    have hbd1 : ∫ p : SingleUserSample N,
        (‖p.1 m‖ * ‖p.2.1 m‖) * (‖p.1 m‖ * ‖p.2.1 m‖) * (1 : ℝ) ∂μ = 1 := by
      rw [hI2 (fun _ ↦ (1 : ℝ)) m m, prop1_envelope_corr_diag hC m (hdiag m), integral_const,
        probReal_univ, one_smul]; norm_num
    linarith [sq_nonneg b]
  refine ⟨fun m ↦ by simpa only [sq] using hcov_int h1re h2re a.re m m, hcov_int h1re h2re a.re,
    hvar_le_one h1re h2re hm_re (fun m p ↦ by
      rw [hW_re, mul_pow]; exact mul_le_of_le_one_right (sq_nonneg _) (Real.cos_sq_le_one _)),
    fun m n hmn ↦ ?_, fun m ↦ by simpa only [sq] using hcov_int h1im h2im a.im m m,
    hcov_int h1im h2im a.im, hvar_le_one h1im h2im hm_im (fun m p ↦ by
      rw [hW_im, mul_pow]; exact mul_le_of_le_one_right (sq_nonneg _) (Real.sin_sq_le_one _)),
    fun m n hmn ↦ ?_⟩
  · rw [hcov_eq h1re h2re hm_re m n]
    have hmul : ∫ p, (W m p).re * (W n p).re ∂μ = (envelopeCorr (R m n ^ 2)) ^ 2 * ε_u ^ 2 := by
      rw [show (fun p ↦ (W m p).re * (W n p).re) = fun p ↦ (‖p.1 m‖ * ‖p.2.1 m‖) *
            (‖p.1 n‖ * ‖p.2.1 n‖) * (Real.cos (p.2.2 m) * Real.cos (p.2.2 n))
          from funext fun _ ↦ by simp_rw [hW_re]; ring,
        hI2 (fun φ ↦ Real.cos (φ m) * Real.cos (φ n)) m n, prop1_envelope_corr hC hdiag m n,
        integral_cos_mul_cos_phaseVecLaw hν hmn]; simp [C, R]
    have ha_sq : a.re ^ 2 = (Real.pi ^ 2 / 16) * ε_u ^ 2 := by dsimp [a]; ring
    rw [hmul, ha_sq, ← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg ε_u)]
    exact mul_le_mul_of_nonneg_left
      (by rw [← sq_abs, sq_le_one_iff₀ (abs_nonneg _)]; exact hν.abs_le_one) (abs_nonneg _)
  · rw [hcov_eq h1im h2im hm_im m n]
    have hmul : ∫ p, (W m p).im * (W n p).im ∂μ = 0 := by
      rw [show (fun p ↦ (W m p).im * (W n p).im) = fun p ↦ (‖p.1 m‖ * ‖p.2.1 m‖) *
            (‖p.1 n‖ * ‖p.2.1 n‖) * (Real.sin (p.2.2 m) * Real.sin (p.2.2 n))
          from funext fun _ ↦ by simp_rw [hW_im]; ring,
        hI2 (fun φ ↦ Real.sin (φ m) * Real.sin (φ n)) m n,
        integral_sin_mul_sin_phaseVecLaw hν hmn, mul_zero]
    have ha_im : a.im = 0 := rfl; rw [hmul, ha_im]; simp

/-- **Planar channel hardening ($L^2$ convergence)** on `singleUserGaussianLaw`: for any planar
array schedule $N(k) \to \infty$ (with arbitrary widths $N_h(k)$), the normalized composite sum
converges in $L^2$ to $\frac{\pi}{4}\epsilon_u$. -/
theorem singleUser_l2_planar_tendsto_zero {ι : Type*} {F : Filter ι} {N_h N : ι → ℕ}
    {l w : ℝ} (l_0 : ℝ) {lam : ℝ} (hl : 0 < l) (hw : 0 < w) (hlam : 0 < lam)
    (hN : Tendsto N F atTop) {ν : Measure ℝ} {ε_u : ℝ} (hν : IsSymmetricPhaseMeasure ν ε_u) :
    let μ := fun k ↦ singleUserGaussianLaw
      (spatialCorrMatrixComplex (N_h k) l w l_0 lam (N k))
      (spatialCorrMatrixComplex (N_h k) l w l_0 lam (N k)) (phaseVecLaw ν (N k))
    let Z : ∀ k, SingleUserSample (N k) → ℂ := fun k p ↦
      (1 / (N k : ℂ)) * ∑ m : Fin (N k),
        ((‖p.1 m‖ * ‖p.2.1 m‖ : ℝ) : ℂ) * Complex.exp (I * (p.2.2 m : ℂ))
    Tendsto (fun k ↦ ∫ p, ‖Z k p - (((Real.pi / 4) * ε_u : ℝ) : ℂ)‖ ^ 2 ∂(μ k)) F (𝓝 0) := by
  have hcov := fun k ↦ singleUser_planar_cov_props (N_h k) (N k) l w l_0 lam hν
  exact tendsto_l2_avg_planar_complex (N_h := N_h) (N := N) (l_0 := l_0) hl hw hlam hN
    zero_le_one zero_le_one (fun k m ↦ (hcov k).1 m) (fun k m n ↦ (hcov k).2.1 m n)
    (fun k m ↦ (hcov k).2.2.1 m) (fun k m n hmn ↦ (hcov k).2.2.2.1 m n hmn)
    (fun k m ↦ (hcov k).2.2.2.2.1 m) (fun k m n ↦ (hcov k).2.2.2.2.2.1 m n)
    (fun k m ↦ (hcov k).2.2.2.2.2.2.1 m) (fun k m n hmn ↦ (hcov k).2.2.2.2.2.2.2 m n hmn)

private theorem integrable_norm_normalizedCompositeSum_pow_six {N : ℕ}
    (C₁ C₂ : Matrix (Fin N) (Fin N) ℂ) (ν_phi : Measure (Fin N → ℝ)) [IsProbabilityMeasure ν_phi] :
    Integrable (fun p : SingleUserSample N ↦ ‖(1 / (N : ℂ)) * ∑ n : Fin N,
      ((‖p.1 n‖ * ‖p.2.1 n‖ : ℝ) : ℂ) * Complex.exp (I * (p.2.2 n : ℂ))‖ ^ 6)
      (singleUserGaussianLaw C₁ C₂ ν_phi) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hint (n : Fin N) : Integrable (fun p : SingleUserSample N ↦
        (N : ℝ)⁻¹ * (‖p.1 n‖ ^ 6 * ‖p.2.1 n‖ ^ 6)) (singleUserGaussianLaw C₁ C₂ ν_phi) := by
      simpa only [mul_one] using ((integrable_norm_pow_properComplexGaussianMeasure C₁ n
        (by norm_num)).mul_prod ((integrable_norm_pow_properComplexGaussianMeasure C₂ n
        (by norm_num)).mul_prod (integrable_const (1 : ℝ)))).const_mul (N : ℝ)⁻¹
    refine (integrable_finsetSum Finset.univ fun n _ ↦ hint n).mono' (by fun_prop)
      (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 6)]
    have htri : ‖(1 / (N : ℂ)) * ∑ n : Fin N, ((‖p.1 n‖ * ‖p.2.1 n‖ : ℝ) : ℂ) *
        Complex.exp (I * (p.2.2 n : ℂ))‖ ≤ ∑ n : Fin N, (N : ℝ)⁻¹ * (‖p.1 n‖ * ‖p.2.1 n‖) := by
      rw [norm_mul, one_div, norm_inv, Complex.norm_natCast, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ ↦
        by rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity), mul_comm I,
          norm_exp_ofReal_mul_I, mul_one])) (inv_nonneg.mpr hN_pos.le)
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 6).trans ((ConvexOn.map_sum_le (convexOn_pow 6)
      (t := Finset.univ) (w := fun _ : Fin N ↦ (N : ℝ)⁻¹) (p := fun n : Fin N ↦ ‖p.1 n‖ * ‖p.2.1 n‖)
      (fun _ _ ↦ inv_nonneg.mpr hN_pos.le) (by simp [hN_pos.ne'])
      (fun _ _ ↦ mem_Ici.mpr (by positivity))).trans_eq
      (Finset.sum_congr rfl fun n _ ↦ by simp only [smul_eq_mul, mul_pow]))

/-- **Scaled variance convergence** $\frac{1}{N(k)^4} \mathrm{Var}[H_u] \to 0$ on
`singleUserGaussianLaw` under planar correlation and arbitrary symmetric phase errors. -/
theorem singleUser_scaled_var_tendsto_zero {ι : Type*} {F : Filter ι} {N_h N : ι → ℕ}
    {l w : ℝ} (l_0 : ℝ) {lam : ℝ} (hl : 0 < l) (hw : 0 < w) (hlam : 0 < lam)
    (hN : Tendsto N F atTop) {ν : Measure ℝ} {ε_u : ℝ} (hν : IsSymmetricPhaseMeasure ν ε_u) :
    let μ := fun k ↦ singleUserGaussianLaw
      (spatialCorrMatrixComplex (N_h k) l w l_0 lam (N k))
      (spatialCorrMatrixComplex (N_h k) l w l_0 lam (N k)) (phaseVecLaw ν (N k))
    Tendsto (fun k ↦ (1 / (N k : ℝ) ^ 4) * ∫ p, (compositeGain p.1 p.2.1 p.2.2 -
      ∫ p', compositeGain p'.1 p'.2.1 p'.2.2 ∂(μ k)) ^ 2 ∂(μ k)) F (𝓝 0) := by
  have := hν.toIsProbabilityMeasure
  let μ := fun k ↦ singleUserGaussianLaw (spatialCorrMatrixComplex (N_h k) l w l_0 lam (N k))
    (spatialCorrMatrixComplex (N_h k) l w l_0 lam (N k)) (phaseVecLaw ν (N k))
  let Z : ∀ k, SingleUserSample (N k) → ℂ := fun k p ↦ (1 / (N k : ℂ)) * ∑ m : Fin (N k),
    ((‖p.1 m‖ * ‖p.2.1 m‖ : ℝ) : ℂ) * Complex.exp (I * (p.2.2 m : ℂ))
  refine tendsto_scaled_var_compositeGain_of_l2_and_sixth_moment hN (μ := μ) (Z := Z)
    (H_u := fun k p ↦ compositeGain p.1 p.2.1 p.2.2) (a := (((Real.pi / 4) * ε_u : ℝ) : ℂ))
    (C_6 := 36) (fun k ↦ (by dsimp [Z]; fun_prop : Continuous (Z k)).aestronglyMeasurable)
    (fun k ↦ integrable_norm_normalizedCompositeSum_pow_six _ _ _) ?_
    (singleUser_l2_planar_tendsto_zero l_0 hl hw hlam hN hν) (.of_forall fun k p ↦ ?_)
  · filter_upwards [hN.eventually_ge_atTop 1] with k hk
    exact integral_norm_normalizedCompositeSum_pow_six_le hk
      (posSemidef_spatialCorrMatrixComplex (N_h k) l w l_0 lam (N k))
      (fun _ ↦ by simp) (phaseVecLaw ν (N k))
  · simp only [Z, compositeGain_def, norm_mul, one_div, norm_inv, Complex.norm_natCast, mul_pow,
      inv_pow, one_div]

private theorem singleUser_hardening_and_var {ι : Type*} {F : Filter ι} {N_h N : ι → ℕ}
    {l w : ℝ} (l_0 : ℝ) {lam : ℝ} (hl : 0 < l) (hw : 0 < w) (hlam : 0 < lam)
    (hN : Tendsto N F atTop) {ν : Measure ℝ} {ε_u : ℝ} (hν : IsSymmetricPhaseMeasure ν ε_u)
    {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)}
    (f : ∀ k, Ω k → SingleUserSample (N k))
    (hmp : ∀ k, MeasurePreserving (f k) (μ k) (singleUserGaussianLaw
      (spatialCorrMatrixComplex (N_h k) l w l_0 lam (N k))
      (spatialCorrMatrixComplex (N_h k) l w l_0 lam (N k)) (phaseVecLaw ν (N k)))) :
    (∀ δ > 0, Tendsto (fun k ↦ (μ k) {ω | δ ≤ |(1 / (N k : ℝ) ^ 2) *
        compositeGain (f k ω).1 (f k ω).2.1 (f k ω).2.2 -
        (Real.pi ^ 2 / 16) * ε_u ^ 2|}) F (𝓝 0)) ∧
    Tendsto (fun k ↦ (1 / (N k : ℝ) ^ 4) *
        ∫ ω, (compositeGain (f k ω).1 (f k ω).2.1 (f k ω).2.2 -
          ∫ ω', compositeGain (f k ω').1 (f k ω').2.1 (f k ω').2.2 ∂(μ k)) ^ 2 ∂(μ k))
      F (𝓝 0) := by
  have := hν.toIsProbabilityMeasure
  let C := fun k ↦ spatialCorrMatrixComplex (N_h k) l w l_0 lam (N k)
  let σ := fun k ↦ singleUserGaussianLaw (C k) (C k) (phaseVecLaw ν (N k))
  let Z : ∀ k, SingleUserSample (N k) → ℂ := fun k p ↦ (1 / (N k : ℂ)) * ∑ m : Fin (N k),
    ((‖p.1 m‖ * ‖p.2.1 m‖ : ℝ) : ℂ) * Complex.exp (I * (p.2.2 m : ℂ))
  let a : ℂ := (((Real.pi / 4) * ε_u : ℝ) : ℂ)
  have ha_sq : ‖a‖ ^ 2 = (Real.pi ^ 2 / 16) * ε_u ^ 2 := by
    dsimp [a]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
  have hZ_cont (k : ι) : Continuous (Z k) := by dsimp [Z]; fun_prop
  have hZ_int (k : ι) : Integrable (fun p ↦ ‖Z k p - a‖ ^ 2) (σ k) := by
    have hZ2 : Integrable (fun p ↦ ‖Z k p‖ ^ 2) (σ k) :=
      ((integrable_const (1 : ℝ)).add (integrable_norm_normalizedCompositeSum_pow_six (C k) (C k)
        (phaseVecLaw ν (N k)))).mono' ((hZ_cont k).norm.pow 2).aestronglyMeasurable
          (.of_forall fun p ↦ by
            dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]
            rcases le_total ‖Z k p‖ 1 with h | h
            · linarith [pow_le_pow_left₀ (norm_nonneg _) h 2, pow_nonneg (norm_nonneg (Z k p)) 6]
            · nlinarith [one_le_pow₀ (n := 4) h, sq_nonneg ‖Z k p‖,
                show ‖Z k p‖ ^ 2 * ‖Z k p‖ ^ 4 = ‖Z k p‖ ^ 6 by ring])
    exact ((hZ2.add (integrable_const (‖a‖ ^ 2))).const_mul 2).mono'
      (((hZ_cont k).sub continuous_const).norm.pow 2).aestronglyMeasurable (.of_forall fun p ↦ by
        dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (Z k p) a) 2,
          sq_nonneg (‖Z k p‖ - ‖a‖)])
  have hprob : ∀ δ > 0, Tendsto (fun k ↦ (σ k) {p | δ ≤ |(1 / (N k : ℝ) ^ 2) *
      compositeGain p.1 p.2.1 p.2.2 - (Real.pi ^ 2 / 16) * ε_u ^ 2|}) F (𝓝 0) := fun δ hδ ↦ by
    refine (prop3_channelHardening_prob_family (.of_forall hZ_int)
      (singleUser_l2_planar_tendsto_zero (N_h := N_h) l_0 hl hw hlam hN hν) hδ).congr fun k ↦ ?_
    congr 1; ext p; simp only [Set.mem_ofPred_eq, Z, compositeGain_def, ha_sq]
    rw [norm_mul, one_div, norm_inv, Complex.norm_natCast, mul_pow, inv_pow, one_div]
  refine ⟨fun δ hδ ↦ (hprob δ hδ).congr fun k ↦ ?_,
    (singleUser_scaled_var_tendsto_zero (N_h := N_h) l_0 hl hw hlam hN hν).congr fun k ↦ ?_⟩
  · have hmeas : MeasurableSet {p : SingleUserSample (N k) | δ ≤ |(1 / (N k : ℝ) ^ 2) *
        compositeGain p.1 p.2.1 p.2.2 - (Real.pi ^ 2 / 16) * ε_u ^ 2|} :=
      (isClosed_le continuous_const ((continuous_const.mul
        (continuous_singleUserCompositeGain (N k))).sub continuous_const).abs).measurableSet
    dsimp only [σ, C]; rw [← (hmp k).map_eq, Measure.map_apply (hmp k).measurable hmeas]; rfl
  · have hm_eq : ∫ ω', compositeGain (f k ω').1 (f k ω').2.1 (f k ω').2.2 ∂(μ k) =
        ∫ p', compositeGain p'.1 p'.2.1 p'.2.2 ∂(σ k) := by
      dsimp only [σ, C]; rw [← integral_map (hmp k).measurable.aemeasurable
        (continuous_singleUserCompositeGain (N k)).aestronglyMeasurable, (hmp k).map_eq]
    dsimp only [σ, C] at hm_eq ⊢; rw [hm_eq]; nth_rw 1 [← (hmp k).map_eq]
    rw [integral_map (hmp k).measurable.aemeasurable
      (f := fun p : SingleUserSample (N k) ↦ (compositeGain p.1 p.2.1 p.2.2 -
        ∫ p', compositeGain p'.1 p'.2.1 p'.2.2 ∂(σ k)) ^ 2)
      ((((continuous_singleUserCompositeGain (N k)).sub continuous_const).pow
        2).aestronglyMeasurable)]

private theorem asymp_comp {ι : Type*} {F : Filter ι} {N : ι → ℕ} {f g : ℕ → ℝ}
    (h : AsymptoticallyEquivalent f g) (hN : Tendsto N F atTop) :
    AsymptoticallyEquivalentAlong F (fun k ↦ f (N k)) (fun k ↦ g (N k)) :=
  (AsymptoticallyEquivalentAlong_iff _ _ _).mpr (((AsymptoticallyEquivalent_iff _ _).mp h).comp hN)

private theorem twoUserLaw_hardening_and_var_T {ι : Type*} {F : Filter ι} {N_h N : ι → ℕ}
    {l w : ℝ} (l_0 : ℝ) {lam : ℝ} (hl : 0 < l) (hw : 0 < w) (hlam : 0 < lam)
    (hN : Tendsto N F atTop) {ν_t ν_r : Measure ℝ} {ε_t : ℝ}
    (hν_t : IsSymmetricPhaseMeasure ν_t ε_t) [IsProbabilityMeasure ν_r] :
    let μ := fun k ↦ twoUserLaw (N_h k) l w l_0 lam ν_t ν_r (N k)
    (∀ δ > 0, Tendsto (fun k ↦ (μ k) {ω | δ ≤ |(1 / (N k : ℝ) ^ 2) *
        twoUserGainT ω - (Real.pi ^ 2 / 16) * ε_t ^ 2|}) F (𝓝 0)) ∧
    Tendsto (fun k ↦ (1 / (N k : ℝ) ^ 4) * ∫ ω, (twoUserGainT ω -
      ∫ ω', twoUserGainT ω' ∂(μ k)) ^ 2 ∂(μ k)) F (𝓝 0) := by
  have := hν_t.toIsProbabilityMeasure
  simpa only [twoUserGainT_apply] using singleUser_hardening_and_var (N_h := N_h) l_0 hl hw hlam hN
    hν_t (μ := fun k ↦ twoUserLaw (N_h k) l w l_0 lam ν_t ν_r (N k))
    (fun k ω ↦ (ω.2.1, (ω.1, ω.2.2.2.1)))
    (fun k ↦ by rw [twoUserLaw_def, fadingLaw_def]; exact (mp_twoUser_pair _ _ _).1)

private theorem twoUserLaw_hardening_and_var_R {ι : Type*} {F : Filter ι} {N_h N : ι → ℕ}
    {l w : ℝ} (l_0 : ℝ) {lam : ℝ} (hl : 0 < l) (hw : 0 < w) (hlam : 0 < lam)
    (hN : Tendsto N F atTop) {ν_t ν_r : Measure ℝ} {ε_r : ℝ}
    [IsProbabilityMeasure ν_t] (hν_r : IsSymmetricPhaseMeasure ν_r ε_r) :
    let μ := fun k ↦ twoUserLaw (N_h k) l w l_0 lam ν_t ν_r (N k)
    (∀ δ > 0, Tendsto (fun k ↦ (μ k) {ω | δ ≤ |(1 / (N k : ℝ) ^ 2) *
        twoUserGainR ω - (Real.pi ^ 2 / 16) * ε_r ^ 2|}) F (𝓝 0)) ∧
    Tendsto (fun k ↦ (1 / (N k : ℝ) ^ 4) * ∫ ω, (twoUserGainR ω -
      ∫ ω', twoUserGainR ω' ∂(μ k)) ^ 2 ∂(μ k)) F (𝓝 0) := by
  have := hν_r.toIsProbabilityMeasure
  simpa only [twoUserGainR_apply] using singleUser_hardening_and_var (N_h := N_h) l_0 hl hw hlam hN
    hν_r (μ := fun k ↦ twoUserLaw (N_h k) l w l_0 lam ν_t ν_r (N k))
    (fun k ω ↦ (ω.2.2.1, (ω.1, ω.2.2.2.2)))
    (fun k ↦ by rw [twoUserLaw_def, fadingLaw_def]; exact (mp_twoUser_pair _ _ _).2)

/-- **Proposition 3 on `twoUserLaw`**: planar channel hardening in probability for user $T$'s
scaled gain $H_t / N(k)^2 \to_P \frac{\pi^2}{16} \epsilon_t^2$. -/
theorem prop3_twoUserLaw_channelHardening_prob {ι : Type*} {F : Filter ι} {N_h N : ι → ℕ}
    {l w : ℝ} (l_0 : ℝ) {lam : ℝ} (hl : 0 < l) (hw : 0 < w) (hlam : 0 < lam)
    (hN : Tendsto N F atTop) {ν_t ν_r : Measure ℝ} {ε_t : ℝ}
    (hν_t : IsSymmetricPhaseMeasure ν_t ε_t) [IsProbabilityMeasure ν_r] {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun k ↦ (twoUserLaw (N_h k) l w l_0 lam ν_t ν_r (N k)) {ω | δ ≤
      |(1 / (N k : ℝ) ^ 2) * twoUserGainT ω - (Real.pi ^ 2 / 16) * ε_t ^ 2|}) F (𝓝 0) :=
  (twoUserLaw_hardening_and_var_T (ν_r := ν_r) l_0 hl hw hlam hN hν_t).1 δ hδ

/-- **Proposition 3 & Remark 4 on `uncorrTwoUserLaw`**: $H_{t,u} / N^2 \to_P
\frac{\pi^2}{16}\epsilon_t^2$, matching the correlated planar hardening limit. -/
theorem prop3_uncorrTwoUserLaw_channelHardening_prob {ν_t ν_r : Measure ℝ} {ε_t : ℝ}
    (hν_t : IsSymmetricPhaseMeasure ν_t ε_t) [IsProbabilityMeasure ν_r] {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ (uncorrTwoUserLaw ν_t ν_r N) {ω | δ ≤
      |(1 / (N : ℝ) ^ 2) * twoUserGainT ω - (Real.pi ^ 2 / 16) * ε_t ^ 2|}) atTop (𝓝 0) := by
  simpa only [← uncorrTwoUserLaw_eq_twoUserLaw] using
    prop3_twoUserLaw_channelHardening_prob (N_h := fun _ ↦ 1) (N := fun n ↦ n) (ν_r := ν_r) 0
      zero_lt_one one_half_pos zero_lt_one tendsto_id hν_t hδ

/-- **Proposition 3 on `twoUserProcessLaw`**: channel hardening in probability on the fixed
infinite-horizon correlated fading process space. -/
theorem prop3_twoUserProcessLaw_channelHardening_prob {N_h : ℕ} {l w : ℝ} (l_0 : ℝ) {lam : ℝ}
    (hl : 0 < l) (hw : 0 < w) (hlam : 0 < lam) {ν_t ν_r : Measure ℝ} {ε_t : ℝ}
    [IsProbabilityMeasure ν_t] (hν_t : IsSymmetricPhaseMeasure ν_t ε_t) [IsProbabilityMeasure ν_r]
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ (twoUserProcessLaw N_h l w l_0 lam ν_t ν_r) {ω | δ ≤
      |(1 / (N : ℝ) ^ 2) * processGainT N ω - (Real.pi ^ 2 / 16) * ε_t ^ 2|}) atTop (𝓝 0) :=
  (prop3_twoUserLaw_channelHardening_prob (N_h := fun _ ↦ N_h) (N := fun n ↦ n)
    (ν_r := ν_r) l_0 hl hw hlam tendsto_id hν_t hδ).congr fun N ↦ (process_prob_hardening_eq
      (mp_process_twoUser N_h l w l_0 lam ν_t ν_r N) δ ((Real.pi ^ 2 / 16) * ε_t ^ 2)).symm

/-- **Proposition 3 & Remark 4 on `uncorrTwoUserProcessLaw`**: $H_{t,u} / N^2 \to_P
\frac{\pi^2}{16} \epsilon_t^2$ on the uncorrelated process space. -/
theorem prop3_uncorrTwoUserProcessLaw_channelHardening_prob {ν_t ν_r : Measure ℝ} {ε_t : ℝ}
    [IsProbabilityMeasure ν_t] (hν_t : IsSymmetricPhaseMeasure ν_t ε_t) [IsProbabilityMeasure ν_r]
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ (uncorrTwoUserProcessLaw ν_t ν_r) {ω | δ ≤
      |(1 / (N : ℝ) ^ 2) * processGainT N ω - (Real.pi ^ 2 / 16) * ε_t ^ 2|}) atTop (𝓝 0) :=
  (prop3_uncorrTwoUserLaw_channelHardening_prob (ν_r := ν_r) hν_t hδ).congr fun N ↦
    (process_prob_hardening_eq (mp_process_uncorrTwoUser ν_t ν_r N) δ _).symm

/-- **Proposition 5 ($R_t \sim_F R_t^*$) on `twoUserLaw`** for $\epsilon_t \ne 0$. -/
theorem prop5_twoUserLaw_rateT_asymp_upperBound {ι : Type*} {F : Filter ι} {N_h N : ι → ℕ}
    {l w : ℝ} (l_0 : ℝ) {lam gamma_0 q_t eta_t α ε_t : ℝ}
    (hl : 0 < l) (hw : 0 < w) (hlam : 0 < lam) (hN : Tendsto N F atTop)
    (hg0 : 0 < gamma_0) (hqt : q_t ≠ 0) (het : 0 < eta_t) (hα : α ≠ 0) (hεt : ε_t ≠ 0)
    {ν_t ν_r : Measure ℝ} (hν_t : IsSymmetricPhaseMeasure ν_t ε_t) [IsProbabilityMeasure ν_r] :
    AsymptoticallyEquivalentAlong F
      (fun k ↦ rateT (twoUserLaw (N_h k) l w l_0 lam ν_t ν_r (N k)) gamma_0 q_t eta_t α
        twoUserGainT)
      (fun k ↦ rateTUpperBound gamma_0 q_t eta_t α ε_t
        (envelopeCorrMatrix (spatialCorrMatrix (N_h k) l w l_0 lam (N k)))) := by
  have := hν_t.toIsProbabilityMeasure
  let hi k := integrable_twoUserLaw_compositeGain_sq (N_h k) l w l_0 lam ν_t ν_r (N k)
  exact prop5_rateT_asymp_rateTUpperBound_family hN
    (tendsto_trace_sq_envelopeCorrMatrix_planar hl hw hlam hN) hg0 hqt het hα hεt
    (fun k ↦ (hi k).2.1) (fun k ↦ integrable_sub_sq_of_sq (hi k).1 (hi k).2.1 _)
    (fun _ ↦ .of_forall twoUserGainT_nonneg)
    (fun k ↦ integral_twoUserLaw_gainT (N_h k) l w l_0 lam hν_t (N k))
    (twoUserLaw_hardening_and_var_T (ν_r := ν_r) l_0 hl hw hlam hN hν_t).2

/-- **Proposition 5 ($R_t \sim_F R_t^+$) on `twoUserLaw`** for $\epsilon_t \ne 0$. -/
theorem prop5_twoUserLaw_rateT_asymp_largeArray {ι : Type*} {F : Filter ι} {N_h N : ι → ℕ}
    {l w : ℝ} (l_0 : ℝ) {lam gamma_0 q_t eta_t α ε_t : ℝ}
    (hl : 0 < l) (hw : 0 < w) (hlam : 0 < lam) (hN : Tendsto N F atTop)
    (hg0 : 0 < gamma_0) (hqt : q_t ≠ 0) (het : 0 < eta_t) (hα : α ≠ 0) (hεt : ε_t ≠ 0)
    {ν_t ν_r : Measure ℝ} (hν_t : IsSymmetricPhaseMeasure ν_t ε_t) [IsProbabilityMeasure ν_r] :
    AsymptoticallyEquivalentAlong F
      (fun k ↦ rateT (twoUserLaw (N_h k) l w l_0 lam ν_t ν_r (N k)) gamma_0 q_t eta_t α
        twoUserGainT)
      (fun k ↦ rateTLargeArray (N k) gamma_0 q_t eta_t α ε_t) :=
  (prop5_twoUserLaw_rateT_asymp_upperBound l_0 hl hw hlam hN hg0 hqt het hα hεt hν_t).trans
    (prop4_planar_rateTUpperBound_asymp_rateTLargeArray hl hw hlam hN hg0 hqt het hα hεt)

/-- **Proposition 5 ($R_{t,u} \sim R_t^+$) on `uncorrTwoUserLaw`** for $\epsilon_t \ne 0$. -/
theorem prop5_uncorrTwoUserLaw_rateT_asymp_largeArray
    {gamma_0 q_t eta_t α ε_t : ℝ} (hg0 : 0 < gamma_0) (hqt : q_t ≠ 0) (het : 0 < eta_t)
    (hα : α ≠ 0) (hεt : ε_t ≠ 0) {ν_t ν_r : Measure ℝ}
    (hν_t : IsSymmetricPhaseMeasure ν_t ε_t) [IsProbabilityMeasure ν_r] :
    AsymptoticallyEquivalent
      (fun N : ℕ ↦ rateT (uncorrTwoUserLaw ν_t ν_r N) gamma_0 q_t eta_t α twoUserGainT)
      (fun N : ℕ ↦ rateTLargeArray N gamma_0 q_t eta_t α ε_t) := by
  rw [AsymptoticallyEquivalent_eq_along]
  simpa only [← uncorrTwoUserLaw_eq_twoUserLaw] using
    prop5_twoUserLaw_rateT_asymp_largeArray (N_h := fun _ ↦ 1) (N := fun n ↦ n) (ν_r := ν_r) 0
      zero_lt_one one_half_pos zero_lt_one tendsto_id hg0 hqt het hα hεt hν_t

/-- **Proposition 5 ($R_t \sim_F R_t^*$) on `twoUserProcessLaw`** for $\epsilon_t \ne 0$. -/
theorem prop5_twoUserProcessLaw_rateT_asymp_upperBound {ι : Type*} {F : Filter ι} {N_h N : ι → ℕ}
    {l w : ℝ} (l_0 : ℝ) {lam gamma_0 q_t eta_t α ε_t : ℝ}
    (hl : 0 < l) (hw : 0 < w) (hlam : 0 < lam) (hN : Tendsto N F atTop)
    (hg0 : 0 < gamma_0) (hqt : q_t ≠ 0) (het : 0 < eta_t) (hα : α ≠ 0) (hεt : ε_t ≠ 0)
    {ν_t ν_r : Measure ℝ} [IsProbabilityMeasure ν_t] (hν_t : IsSymmetricPhaseMeasure ν_t ε_t)
    [IsProbabilityMeasure ν_r] :
    AsymptoticallyEquivalentAlong F
      (fun k ↦ rateT (twoUserProcessLaw (N_h k) l w l_0 lam ν_t ν_r) gamma_0 q_t eta_t α
        (processGainT (N k)))
      (fun k ↦ rateTUpperBound gamma_0 q_t eta_t α ε_t
        (envelopeCorrMatrix (spatialCorrMatrix (N_h k) l w l_0 lam (N k)))) :=
  (prop5_twoUserLaw_rateT_asymp_upperBound l_0 hl hw hlam hN hg0 hqt het hα hεt hν_t).congr
    (fun k ↦ (process_rateT_eq (mp_process_twoUser (N_h k) l w l_0 lam ν_t ν_r (N k)) _ _ _ _).symm)
    (fun _ ↦ rfl)

/-- **Proposition 5 ($R_t \sim_F R_t^+$) on `twoUserProcessLaw`** for $\epsilon_t \ne 0$. -/
theorem prop5_twoUserProcessLaw_rateT_asymp_largeArray {ι : Type*} {F : Filter ι} {N_h N : ι → ℕ}
    {l w : ℝ} (l_0 : ℝ) {lam gamma_0 q_t eta_t α ε_t : ℝ}
    (hl : 0 < l) (hw : 0 < w) (hlam : 0 < lam) (hN : Tendsto N F atTop)
    (hg0 : 0 < gamma_0) (hqt : q_t ≠ 0) (het : 0 < eta_t) (hα : α ≠ 0) (hεt : ε_t ≠ 0)
    {ν_t ν_r : Measure ℝ} [IsProbabilityMeasure ν_t] (hν_t : IsSymmetricPhaseMeasure ν_t ε_t)
    [IsProbabilityMeasure ν_r] :
    AsymptoticallyEquivalentAlong F
      (fun k ↦ rateT (twoUserProcessLaw (N_h k) l w l_0 lam ν_t ν_r) gamma_0 q_t eta_t α
        (processGainT (N k)))
      (fun k ↦ rateTLargeArray (N k) gamma_0 q_t eta_t α ε_t) :=
  (prop5_twoUserProcessLaw_rateT_asymp_upperBound l_0 hl hw hlam hN hg0 hqt het hα hεt hν_t).trans
    (prop4_planar_rateTUpperBound_asymp_rateTLargeArray hl hw hlam hN hg0 hqt het hα hεt)

/-- **Remark 7 on `twoUserLaw`**: for $\epsilon_t, \epsilon_r \ne 0$, user $R$'s exact finite-SNR
rate $R_r(N(k))$ converges to $\log_2(1 + q_r^2 / q_t^2)$ as $N(k) \to \infty$. -/
theorem remark7_twoUserLaw_rateR_tendsto {ι : Type*} {F : Filter ι} {N_h N : ι → ℕ}
    {l w : ℝ} (l_0 : ℝ) {lam P q_t q_r eta_t eta_r α β sigma_0_sq ε_t ε_r : ℝ}
    (hl : 0 < l) (hw : 0 < w) (hlam : 0 < lam) (hN : Tendsto N F atTop)
    (hP : 0 < P) (hqt : q_t ≠ 0) (het : 0 < eta_t) (her : 0 < eta_r) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hσ : 0 < sigma_0_sq) (hεt : ε_t ≠ 0) (hεr : ε_r ≠ 0)
    {ν_t ν_r : Measure ℝ} (hν_t : IsSymmetricPhaseMeasure ν_t ε_t)
    (hν_r : IsSymmetricPhaseMeasure ν_r ε_r) :
    Tendsto (fun k ↦ rateR (twoUserLaw (N_h k) l w l_0 lam ν_t ν_r (N k)) P q_t q_r
      eta_t eta_r α β sigma_0_sq twoUserGainT twoUserGainR) F
      (𝓝 (Real.logb 2 (1 + q_r ^ 2 / q_t ^ 2))) := by
  have := hν_t.toIsProbabilityMeasure; have := hν_r.toIsProbabilityMeasure
  exact remark7_rateR_tendsto_of_hardening_prob hN (c_t := (Real.pi ^ 2 / 16) * ε_t ^ 2)
    (c_r := (Real.pi ^ 2 / 16) * ε_r ^ 2) (by positivity) (by positivity)
    (fun k ↦ (continuous_twoUserGainT (N k)).aestronglyMeasurable)
    (fun k ↦ (continuous_twoUserGainR (N k)).aestronglyMeasurable)
    (fun _ ↦ .of_forall twoUserGainT_nonneg) (fun _ ↦ .of_forall twoUserGainR_nonneg)
    (twoUserLaw_hardening_and_var_T (ν_r := ν_r) l_0 hl hw hlam hN hν_t).1
    (twoUserLaw_hardening_and_var_R (ν_t := ν_t) l_0 hl hw hlam hN hν_r).1
    hP hqt het her hα hβ hσ

/-- **Remark 7 on `twoUserProcessLaw`**: for $\epsilon_t, \epsilon_r \ne 0$, user $R$'s exact
rate $R_r(N(k))$ on the process space converges to $\log_2(1 + q_r^2 / q_t^2)$. -/
theorem remark7_twoUserProcessLaw_rateR_tendsto {ι : Type*} {F : Filter ι} {N_h N : ι → ℕ}
    {l w : ℝ} (l_0 : ℝ) {lam P q_t q_r eta_t eta_r α β sigma_0_sq ε_t ε_r : ℝ}
    (hl : 0 < l) (hw : 0 < w) (hlam : 0 < lam) (hN : Tendsto N F atTop)
    (hP : 0 < P) (hqt : q_t ≠ 0) (het : 0 < eta_t) (her : 0 < eta_r) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hσ : 0 < sigma_0_sq) (hεt : ε_t ≠ 0) (hεr : ε_r ≠ 0)
    {ν_t ν_r : Measure ℝ} [IsProbabilityMeasure ν_t] (hν_t : IsSymmetricPhaseMeasure ν_t ε_t)
    [IsProbabilityMeasure ν_r] (hν_r : IsSymmetricPhaseMeasure ν_r ε_r) :
    Tendsto (fun k ↦ rateR (twoUserProcessLaw (N_h k) l w l_0 lam ν_t ν_r) P q_t q_r
      eta_t eta_r α β sigma_0_sq (processGainT (N k)) (processGainR (N k))) F
      (𝓝 (Real.logb 2 (1 + q_r ^ 2 / q_t ^ 2))) :=
  (remark7_twoUserLaw_rateR_tendsto l_0 hl hw hlam hN hP hqt het her hα hβ hσ hεt hεr
    hν_t hν_r).congr fun k ↦ (process_rateR_eq
      (mp_process_twoUser (N_h k) l w l_0 lam ν_t ν_r (N k)) _ _ _ _ _ _ _ _).symm

/-- **Proposition 6 on `twoUserLaw`**: correlated vs uncorrelated user-$T$ rate equivalence
$R_t(N(k)) \sim_F R_{t, u}(N(k))$ for $\epsilon_t \ne 0$. -/
theorem prop6_twoUserLaw_rateT_asymp_uncorrelated {ι : Type*} {F : Filter ι} {N_h N : ι → ℕ}
    {l w : ℝ} (l_0 : ℝ) {lam gamma_0 q_t eta_t α ε_t : ℝ}
    (hl : 0 < l) (hw : 0 < w) (hlam : 0 < lam) (hN : Tendsto N F atTop)
    (hg0 : 0 < gamma_0) (hqt : q_t ≠ 0) (het : 0 < eta_t) (hα : α ≠ 0) (hεt : ε_t ≠ 0)
    {ν_t ν_r : Measure ℝ} (hν_t : IsSymmetricPhaseMeasure ν_t ε_t) [IsProbabilityMeasure ν_r] :
    AsymptoticallyEquivalentAlong F
      (fun k ↦ rateT (twoUserLaw (N_h k) l w l_0 lam ν_t ν_r (N k)) gamma_0 q_t eta_t α
        twoUserGainT)
      (fun k ↦ rateT (uncorrTwoUserLaw ν_t ν_r (N k)) gamma_0 q_t eta_t α twoUserGainT) :=
  (prop5_twoUserLaw_rateT_asymp_largeArray l_0 hl hw hlam hN hg0 hqt het hα hεt hν_t).trans
    (asymp_comp (prop5_uncorrTwoUserLaw_rateT_asymp_largeArray hg0 hqt het hα hεt hν_t) hN).symm

/-- **Proposition 6 on `twoUserProcessLaw`**: correlated vs uncorrelated user-$T$ rate equivalence
on the stochastic process laws for $\epsilon_t \ne 0$. -/
theorem prop6_twoUserProcessLaw_rateT_asymp_uncorrelated {ι : Type*} {F : Filter ι} {N_h N : ι → ℕ}
    {l w : ℝ} (l_0 : ℝ) {lam gamma_0 q_t eta_t α ε_t : ℝ}
    (hl : 0 < l) (hw : 0 < w) (hlam : 0 < lam) (hN : Tendsto N F atTop)
    (hg0 : 0 < gamma_0) (hqt : q_t ≠ 0) (het : 0 < eta_t) (hα : α ≠ 0) (hεt : ε_t ≠ 0)
    {ν_t ν_r : Measure ℝ} [IsProbabilityMeasure ν_t] (hν_t : IsSymmetricPhaseMeasure ν_t ε_t)
    [IsProbabilityMeasure ν_r] :
    AsymptoticallyEquivalentAlong F
      (fun k ↦ rateT (twoUserProcessLaw (N_h k) l w l_0 lam ν_t ν_r) gamma_0 q_t eta_t α
        (processGainT (N k)))
      (fun k ↦ rateT (uncorrTwoUserProcessLaw ν_t ν_r) gamma_0 q_t eta_t α
        (processGainT (N k))) :=
  (prop6_twoUserLaw_rateT_asymp_uncorrelated l_0 hl hw hlam hN hg0 hqt het hα hεt hν_t).congr
    (fun k ↦ (process_rateT_eq (mp_process_twoUser (N_h k) l w l_0 lam ν_t ν_r (N k)) _ _ _ _).symm)
    (fun k ↦ (process_rateT_eq (mp_process_uncorrTwoUser ν_t ν_r (N k)) _ _ _ _).symm)

/-- **Remark 8 ($\tilde{R}_t \sim_F \tilde{R}_t^+$) on `twoUserLaw`** for $\epsilon_t \ne 0$. -/
theorem remark8_twoUserLaw_omaRateT_asymp_largeArray {ι : Type*} {F : Filter ι} {N_h N : ι → ℕ}
    {l w : ℝ} (l_0 : ℝ) {lam gamma_0 eta_t ε_t : ℝ}
    (hl : 0 < l) (hw : 0 < w) (hlam : 0 < lam) (hN : Tendsto N F atTop)
    (hg0 : 0 < gamma_0) (het : 0 < eta_t) (hεt : ε_t ≠ 0)
    {ν_t ν_r : Measure ℝ} (hν_t : IsSymmetricPhaseMeasure ν_t ε_t) [IsProbabilityMeasure ν_r] :
    AsymptoticallyEquivalentAlong F
      (fun k ↦ omaRate (twoUserLaw (N_h k) l w l_0 lam ν_t ν_r (N k)) gamma_0 eta_t twoUserGainT)
      (fun k ↦ omaRateLargeArray (N k) gamma_0 eta_t ε_t) := by
  have := hν_t.toIsProbabilityMeasure
  let hi k := integrable_twoUserLaw_compositeGain_sq (N_h k) l w l_0 lam ν_t ν_r (N k)
  exact remark8_omaRate_asymp_omaRateLargeArray_family hN
    (tendsto_trace_sq_envelopeCorrMatrix_planar hl hw hlam hN) hg0 het hεt
    (fun k ↦ (hi k).2.1) (fun k ↦ integrable_sub_sq_of_sq (hi k).1 (hi k).2.1 _)
    (fun _ ↦ .of_forall twoUserGainT_nonneg)
    (fun k ↦ integral_twoUserLaw_gainT (N_h k) l w l_0 lam hν_t (N k))
    (twoUserLaw_hardening_and_var_T (ν_r := ν_r) l_0 hl hw hlam hN hν_t).2

/-- **Remark 8 ($\tilde{R}_r \sim_F \tilde{R}_r^+$) on `twoUserLaw`** for $\epsilon_r \ne 0$. -/
theorem remark8_twoUserLaw_omaRateR_asymp_largeArray {ι : Type*} {F : Filter ι} {N_h N : ι → ℕ}
    {l w : ℝ} (l_0 : ℝ) {lam gamma_0 eta_r ε_r : ℝ}
    (hl : 0 < l) (hw : 0 < w) (hlam : 0 < lam) (hN : Tendsto N F atTop)
    (hg0 : 0 < gamma_0) (her : 0 < eta_r) (hεr : ε_r ≠ 0)
    {ν_t ν_r : Measure ℝ} [IsProbabilityMeasure ν_t] (hν_r : IsSymmetricPhaseMeasure ν_r ε_r) :
    AsymptoticallyEquivalentAlong F
      (fun k ↦ omaRate (twoUserLaw (N_h k) l w l_0 lam ν_t ν_r (N k)) gamma_0 eta_r twoUserGainR)
      (fun k ↦ omaRateLargeArray (N k) gamma_0 eta_r ε_r) := by
  have := hν_r.toIsProbabilityMeasure
  let hi k := integrable_twoUserLaw_compositeGain_sq (N_h k) l w l_0 lam ν_t ν_r (N k)
  exact remark8_omaRate_asymp_omaRateLargeArray_family hN
    (tendsto_trace_sq_envelopeCorrMatrix_planar hl hw hlam hN) hg0 her hεr
    (fun k ↦ (hi k).2.2.2) (fun k ↦ integrable_sub_sq_of_sq (hi k).2.2.1 (hi k).2.2.2 _)
    (fun _ ↦ .of_forall twoUserGainR_nonneg)
    (fun k ↦ integral_twoUserLaw_gainR (N_h k) l w l_0 lam hν_r (N k))
    (twoUserLaw_hardening_and_var_R (ν_t := ν_t) l_0 hl hw hlam hN hν_r).2

/-- **Remark 8 ($\tilde{R}_t \sim_F \tilde{R}_{t,u}$) on `twoUserLaw`** for $\epsilon_t \ne 0$.
-/
theorem remark8_twoUserLaw_omaRateT_asymp_uncorrelated {ι : Type*} {F : Filter ι} {N_h N : ι → ℕ}
    {l w : ℝ} (l_0 : ℝ) {lam gamma_0 eta_t ε_t : ℝ}
    (hl : 0 < l) (hw : 0 < w) (hlam : 0 < lam) (hN : Tendsto N F atTop)
    (hg0 : 0 < gamma_0) (het : 0 < eta_t) (hεt : ε_t ≠ 0)
    {ν_t ν_r : Measure ℝ} (hν_t : IsSymmetricPhaseMeasure ν_t ε_t) [IsProbabilityMeasure ν_r] :
    AsymptoticallyEquivalentAlong F
      (fun k ↦ omaRate (twoUserLaw (N_h k) l w l_0 lam ν_t ν_r (N k)) gamma_0 eta_t twoUserGainT)
      (fun k ↦ omaRate (uncorrTwoUserLaw ν_t ν_r (N k)) gamma_0 eta_t twoUserGainT) := by
  have h_uncorr : AsymptoticallyEquivalent
      (fun n : ℕ ↦ omaRate (uncorrTwoUserLaw ν_t ν_r n) gamma_0 eta_t twoUserGainT)
      (fun n : ℕ ↦ omaRateLargeArray n gamma_0 eta_t ε_t) := by
    rw [AsymptoticallyEquivalent_eq_along]
    simpa only [← uncorrTwoUserLaw_eq_twoUserLaw] using
      remark8_twoUserLaw_omaRateT_asymp_largeArray (N_h := fun _ ↦ 1) (N := fun n ↦ n)
        (ν_r := ν_r) 0 zero_lt_one one_half_pos zero_lt_one tendsto_id hg0 het hεt hν_t
  exact (remark8_twoUserLaw_omaRateT_asymp_largeArray l_0 hl hw hlam hN hg0 het hεt hν_t).trans
    (asymp_comp h_uncorr hN).symm

/-- **Remark 8 ($\tilde{R}_t \sim_F \tilde{R}_t^+$) on `twoUserProcessLaw`**. -/
theorem remark8_twoUserProcessLaw_omaRateT_asymp_largeArray {ι : Type*} {F : Filter ι}
    {N_h N : ι → ℕ} {l w : ℝ} (l_0 : ℝ) {lam gamma_0 eta_t ε_t : ℝ}
    (hl : 0 < l) (hw : 0 < w) (hlam : 0 < lam) (hN : Tendsto N F atTop)
    (hg0 : 0 < gamma_0) (het : 0 < eta_t) (hεt : ε_t ≠ 0)
    {ν_t ν_r : Measure ℝ} [IsProbabilityMeasure ν_t] (hν_t : IsSymmetricPhaseMeasure ν_t ε_t)
    [IsProbabilityMeasure ν_r] :
    AsymptoticallyEquivalentAlong F
      (fun k ↦ omaRate (twoUserProcessLaw (N_h k) l w l_0 lam ν_t ν_r) gamma_0 eta_t
        (processGainT (N k)))
      (fun k ↦ omaRateLargeArray (N k) gamma_0 eta_t ε_t) :=
  (remark8_twoUserLaw_omaRateT_asymp_largeArray l_0 hl hw hlam hN hg0 het hεt hν_t).congr
    (fun k ↦ (process_omaRateT_eq (mp_process_twoUser (N_h k) l w l_0 lam ν_t ν_r (N k)) _ _).symm)
    (fun _ ↦ rfl)

/-- **Remark 8 ($\tilde{R}_r \sim_F \tilde{R}_r^+$) on `twoUserProcessLaw`**. -/
theorem remark8_twoUserProcessLaw_omaRateR_asymp_largeArray {ι : Type*} {F : Filter ι}
    {N_h N : ι → ℕ} {l w : ℝ} (l_0 : ℝ) {lam gamma_0 eta_r ε_r : ℝ}
    (hl : 0 < l) (hw : 0 < w) (hlam : 0 < lam) (hN : Tendsto N F atTop)
    (hg0 : 0 < gamma_0) (her : 0 < eta_r) (hεr : ε_r ≠ 0)
    {ν_t ν_r : Measure ℝ} [IsProbabilityMeasure ν_t] [IsProbabilityMeasure ν_r]
    (hν_r : IsSymmetricPhaseMeasure ν_r ε_r) :
    AsymptoticallyEquivalentAlong F
      (fun k ↦ omaRate (twoUserProcessLaw (N_h k) l w l_0 lam ν_t ν_r) gamma_0 eta_r
        (processGainR (N k)))
      (fun k ↦ omaRateLargeArray (N k) gamma_0 eta_r ε_r) :=
  (remark8_twoUserLaw_omaRateR_asymp_largeArray l_0 hl hw hlam hN hg0 her hεr hν_r).congr
    (fun k ↦ (process_omaRateR_eq (mp_process_twoUser (N_h k) l w l_0 lam ν_t ν_r (N k)) _ _).symm)
    (fun _ ↦ rfl)

/-- **Remark 8 ($\tilde{R}_t \sim_F \tilde{R}_{t,u}$) on `twoUserProcessLaw`**. -/
theorem remark8_twoUserProcessLaw_omaRateT_asymp_uncorrelated {ι : Type*} {F : Filter ι}
    {N_h N : ι → ℕ} {l w : ℝ} (l_0 : ℝ) {lam gamma_0 eta_t ε_t : ℝ}
    (hl : 0 < l) (hw : 0 < w) (hlam : 0 < lam) (hN : Tendsto N F atTop)
    (hg0 : 0 < gamma_0) (het : 0 < eta_t) (hεt : ε_t ≠ 0)
    {ν_t ν_r : Measure ℝ} [IsProbabilityMeasure ν_t] (hν_t : IsSymmetricPhaseMeasure ν_t ε_t)
    [IsProbabilityMeasure ν_r] :
    AsymptoticallyEquivalentAlong F
      (fun k ↦ omaRate (twoUserProcessLaw (N_h k) l w l_0 lam ν_t ν_r) gamma_0 eta_t
        (processGainT (N k)))
      (fun k ↦ omaRate (uncorrTwoUserProcessLaw ν_t ν_r) gamma_0 eta_t
        (processGainT (N k))) :=
  (remark8_twoUserLaw_omaRateT_asymp_uncorrelated l_0 hl hw hlam hN hg0 het hεt hν_t).congr
    (fun k ↦ (process_omaRateT_eq (mp_process_twoUser (N_h k) l w l_0 lam ν_t ν_r (N k)) _ _).symm)
    (fun k ↦ (process_omaRateT_eq (mp_process_uncorrTwoUser ν_t ν_r (N k)) _ _).symm)


end Papers.arxiv_2112_11512
