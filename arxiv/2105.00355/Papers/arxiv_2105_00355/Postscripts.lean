module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nelson Faustino, "On fractional
   semidiscrete Dirac operators of L\'evy-Leblond type", arXiv:2105.00355,
   https://arxiv.org/abs/2105.00355, DOI: https://doi.org/10.1002/mana.202100234. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00355.DiscreteConvolution
public import Papers.arxiv_2105_00355.DiscreteFourier
public import Papers.arxiv_2105_00355.SpaceFractionalDirac
public import Papers.arxiv_2105_00355.TimeFractionalSystem
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2105_00355.SemigroupHeat
import Papers.arxiv_2105_00355.SemigroupKernel
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Postscripts (Section 5.1): Space-Fractional Factorization and Riesz Transform

Formalization of Section 5.1 of Nelson Faustino, *On fractional semidiscrete Dirac operators of
Lévy-Leblond type* (`arXiv:2105.00355v2`), under standard Lean axioms (`HelmholtzLeray.lean` covers
Sections 5.2–5.3 and Figure 3): Eulerian Gamma integral & $L_1(Q_h)$ integrability for
$(d_h(\xi)^2)^\sigma$ ($\sigma > -n/2$), convolution kernel `deltaKernel`, $\sigma \to 0^+$ limit,
Erratum 6 counterexample (`LevyLeblond_Preprint.tex:994`), fractional Riesz transform
`fractionalRieszTransform`, and alternative operator `altSpaceFractionalDirac`
(${}_\theta\mathbf{D}_{h,t}^\alpha$) with its interrelation and square factorization.
-/

public section
open scoped ComplexConjugate Topology ENNReal NNReal
namespace Papers.arxiv_2105_00355

open MeasureTheory Filter Set

private abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev ClN (n : ℕ) := ClComplex n n
private abbrev ClS (n : ℕ) := ClComplex (n + 1) (n + 1)
private abbrev Lat (n : ℕ) (h : ℝ) := latticeSubgroup n h

/-! ### Helper Bounds, Fourier Linearity, and $L^1$ Multiplier Inversion -/

private theorem inner_latticeStep {n : ℕ} (h : ℝ) (j : Fin n) (ξ : Rn n) :
    @inner ℝ _ _ (latticeStep n h j : Rn n) ξ = h * ξ.ofLp j := by
  rw [PiLp.inner_apply, Finset.sum_eq_single j (fun _ _ hij ↦ by simp [hij]) (by simp)]
  simp [mul_comm]

private theorem norm_cexp_mul_ofReal {w : ℂ} (hw : w.re = 0) (r : ℝ) :
    ‖Complex.exp (w * (r : ℂ))‖ = 1 := by simp [Complex.norm_exp, hw]

private theorem continuous_laplacianSymbol {n : ℕ} (h : ℝ) :
    Continuous (laplacianSymbol (n := n) h) := by
  rw [show laplacianSymbol (n := n) h = fun ξ ↦ ∑ j : Fin n,
    (4 / h ^ 2) * Real.sin (h * ξ.ofLp j / 2) ^ 2 from funext (laplacianSymbol_def h)]
  exact continuous_finsetSum _ fun j _ ↦ by
    have := PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j; fun_prop

private theorem laplacianSymbol_le_norm_sq {n : ℕ} (h : ℝ) (ξ : Rn n) :
    laplacianSymbol h ξ ≤ ‖ξ‖ ^ 2 := by
  rw [laplacianSymbol_def, EuclideanSpace.real_norm_sq_eq]; refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hh0 : h = 0
  · subst hh0; simp [sq_nonneg]
  · have hsin : Real.sin (h * ξ.ofLp j / 2) ^ 2 ≤ (h * ξ.ofLp j / 2) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        (Real.abs_sin_le_abs (x := h * ξ.ofLp j / 2)) 2
    exact (mul_le_mul_of_nonneg_left hsin (by positivity)).trans_eq (by field_simp [hh0]; ring)

private theorem continuous_diracSymbolSpatial {n : ℕ} (h : ℝ) :
    Continuous (diracSymbolSpatial (n := n) h) := by
  rw [show diracSymbolSpatial (n := n) h = fun ξ ↦
    ∑ j : Fin n, (-Complex.I * (Real.sin (h * ξ.ofLp j) / h : ℂ)) • eSpatialNeg n j +
    ∑ j : Fin n, ((1 - Real.cos (h * ξ.ofLp j)) / h : ℂ) • eSpatialPos n j from
    funext (diracSymbolSpatial_def h)]
  have hc (j : Fin n) := PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j
  exact (continuous_finsetSum _ fun j _ ↦ by have := hc j; fun_prop).add
    (continuous_finsetSum _ fun j _ ↦ by have := hc j; fun_prop)

private theorem norm_diracSymbolSpatial_le {n : ℕ} {h : ℝ} (hh : 0 < h) (ξ : Rn n) :
    ‖diracSymbolSpatial h ξ‖ ≤ 2 * (n : ℝ) * ‖ξ‖ := by
  rw [diracSymbolSpatial_def, ← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum (g := fun _ ↦ 2 * ‖ξ‖) fun j _ ↦ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  have hj : |ξ.ofLp j| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
  have h1 : ‖(-Complex.I * (Real.sin (h * ξ.ofLp j) / h : ℂ)) • eSpatialNeg n j‖ ≤ ‖ξ‖ := by
    rw [norm_smul, ← norm_embedSpatial n, embedSpatial_eSpatialNeg, norm_eGen, mul_one, norm_mul,
      norm_neg, Complex.norm_I, one_mul, ← Complex.ofReal_div, Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_of_pos hh]
    exact ((div_le_div_of_nonneg_right Real.abs_sin_le_abs hh.le).trans_eq
      (by rw [abs_mul, abs_of_pos hh, mul_div_cancel_left₀ _ hh.ne'])).trans hj
  have h2 : ‖((1 - Real.cos (h * ξ.ofLp j)) / h : ℂ) • eSpatialPos n j‖ ≤ ‖ξ‖ := by
    have hcos : (1 - Real.cos (h * ξ.ofLp j)) / h = (2 / h) * Real.sin (h * ξ.ofLp j / 2) ^ 2 := by
      rw [Real.sin_sq_eq_half_sub, two_mul, add_halves]; ring
    rw [norm_smul, ← norm_embedSpatial n, embedSpatial_eSpatialPos, norm_eGen, mul_one,
      show ((1 : ℂ) - (Real.cos (h * ξ.ofLp j) : ℂ)) / (h : ℂ) =
        (((1 - Real.cos (h * ξ.ofLp j)) / h : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by rw [hcos]; positivity), hcos]
    have hmul : Real.sin (h * ξ.ofLp j / 2) ^ 2 ≤ |h * ξ.ofLp j / 2| := by
      rw [← sq_abs, sq]; exact (mul_le_mul (Real.abs_sin_le_one _) Real.abs_sin_le_abs
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact ((mul_le_mul_of_nonneg_left hmul (by positivity)).trans_eq
      (by rw [abs_div, abs_mul, abs_of_pos hh, abs_two]; field_simp [hh.ne'])).trans hj
  exact (norm_add_le _ _).trans (by linarith)

private theorem brillouinZone_subset_ball {n : ℕ} {h : ℝ} (hh : 0 < h) :
    brillouinZone n h ⊆ Metric.ball (0 : Rn n) (Real.sqrt n * (Real.pi / h) + 1) := by
  intro ξ hξ; rw [Metric.mem_ball, dist_zero_right]
  have hr := Real.sqrt_le_sqrt <| show ‖ξ‖ ^ 2 ≤ (Real.sqrt n * (Real.pi / h)) ^ 2 by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have hm := mem_brillouinZone_iff.mp hξ j
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨hm.1.le, hm.2⟩) 2
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hr; linarith

private theorem ball_subset_brillouinZone {n : ℕ} {h r : ℝ} (hr : r ≤ Real.pi / h) :
    Metric.ball (0 : Rn n) r ⊆ brillouinZone n h := fun ξ hξ ↦
  mem_brillouinZone_iff.mpr fun j ↦
    have hj : |ξ.ofLp j| < r := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j :
      |ξ.ofLp j| ≤ ‖ξ‖).trans_lt (by simpa [Metric.mem_ball, dist_zero_right] using hξ)
    ⟨(abs_lt.mp (hj.trans_le hr)).1, (abs_lt.mp (hj.trans_le hr)).2.le⟩

private theorem volume_singleton_rn_eq_zero {n : ℕ} (hn : 1 ≤ n) (x : Rn n) :
    (volume : Measure (Rn n)) {x} = 0 :=
  have : Nontrivial (Rn n) := ⟨⟨WithLp.toLp 2 (fun j : Fin n ↦ if j.1 = 0 then 1 else 0), 0,
    fun h0 ↦ by simpa using congrArg (fun y : Rn n ↦ y.ofLp ⟨0, hn⟩) h0⟩⟩
  MeasureTheory.measure_singleton x

/-- For $n \ge 1$, almost every $\xi \in Q_h$ is nonzero. -/
theorem ae_ne_zero_brillouinZone {n : ℕ} (hn : 1 ≤ n) (h : ℝ) :
    ∀ᵐ ξ ∂Measure.restrict volume (brillouinZone n h), ξ ≠ 0 := by
  rw [Filter.Eventually, mem_ae_iff, show ({ξ : Rn n | ξ ≠ 0}ᶜ) = {0} from by ext; simp,
    Measure.restrict_apply (measurableSet_singleton 0)]
  exact measure_mono_null Set.inter_subset_left (volume_singleton_rn_eq_zero hn 0)

private theorem continuous_cexp_phase {n : ℕ} (a : Rn n) (s : ℂ) :
    Continuous (fun ξ : Rn n ↦ Complex.exp (s * (@inner ℝ (Rn n) _ a ξ : ℂ))) :=
  Complex.continuous_exp.comp <|
    continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id))

private theorem laplacianSymbol_rpow_le_of_nonpos {n : ℕ} {h σ : ℝ} (hh : 0 < h) (hσ : σ ≤ 0)
    {ξ : Rn n} (hξ : ξ ∈ brillouinZone n h) (hne : ξ ≠ 0) :
    laplacianSymbol h ξ ^ σ ≤ (4 / Real.pi ^ 2) ^ σ * ‖ξ‖ ^ (2 * σ) :=
  (Real.rpow_le_rpow_of_nonpos (mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr hne)))
    (jordan_bound_laplacianSymbol hh hξ) hσ).trans_eq (by
      rw [Real.mul_rpow (by positivity) (sq_nonneg _), ← Real.rpow_natCast ‖ξ‖ 2,
        ← Real.rpow_mul (norm_nonneg _)]; ring_nf)

private theorem norm_discreteFourier_le {n : ℕ} {h : ℝ} (hh : 0 ≤ h) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {Φ : Lat n h → E}
    (hΦ : Summable (fun x ↦ ‖Φ x‖)) (ξ : Rn n) :
    ‖discreteFourier h Φ ξ‖ ≤ (h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2)) * ∑' x : Lat n h, ‖Φ x‖ := by
  by_cases hξ : ξ ∈ brillouinZone n h
  · rw [discreteFourier_of_mem Φ hξ, discreteFourierPeriodic_def, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (pow_nonneg hh n) (Real.rpow_nonneg Real.two_pi_pos.le _))]
    have hn (x : Lat n h) :
        ‖Complex.exp (Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ)) • Φ x‖ = ‖Φ x‖ := by
      rw [norm_smul, norm_cexp_mul_ofReal Complex.I_re, one_mul]
    exact mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm (hΦ.congr fun x ↦
      (hn x).symm)).trans_eq (tsum_congr hn)) (by positivity)
  · rw [discreteFourier_of_notMem Φ hξ, norm_zero]
    exact mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ norm_nonneg _)

private theorem integrableOn_discreteFourier {n : ℕ} {h : ℝ} (hh : 0 ≤ h) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {Φ : Lat n h → E} (hΦ : Summable (fun x ↦ ‖Φ x‖)) :
    IntegrableOn (discreteFourier h Φ) (brillouinZone n h) :=
  Integrable.of_bound (((continuous_discreteFourierPeriodic_of_summable h hΦ).continuousOn
    |>.aestronglyMeasurable (measurableSet_brillouinZone n h)).congr <| by
      filter_upwards [ae_restrict_mem (measurableSet_brillouinZone n h)] with ξ hξ
      exact (discreteFourier_of_mem Φ hξ).symm)
    ((h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2)) * ∑' x : Lat n h, ‖Φ x‖)
    (.of_forall fun ξ ↦ norm_discreteFourier_le hh hΦ ξ)

private theorem integrableOn_cexp_smul {n : ℕ} (h : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (a : Rn n) {w : ℂ} (hw : w.re = 0) {g : Rn n → E}
    (hg : IntegrableOn g (brillouinZone n h)) : IntegrableOn
      (fun ξ ↦ Complex.exp (w * (@inner ℝ (Rn n) _ a ξ : ℂ)) • g ξ) (brillouinZone n h) :=
  (hg.bdd_smul 1 (continuous_cexp_phase a w).aestronglyMeasurable
    (.of_forall fun ξ ↦ by rw [norm_cexp_mul_ofReal hw])).congr (.of_forall fun _ ↦ rfl)

private theorem integrableOn_clMulLeft {n p q : ℕ} (h : ℝ) (a : ClComplex p q)
    {g : Rn n → ClComplex p q} (hg : IntegrableOn g (brillouinZone n h)) :
    IntegrableOn (fun ξ ↦ a * g ξ) (brillouinZone n h) :=
  (((clMulLeftCLM a).restrictScalars ℝ).integrable_comp hg).congr
    (.of_forall fun _ ↦ by simp only [ContinuousLinearMap.coe_restrictScalars', clMulLeftCLM_apply])

private theorem discreteFourierInv_clMulLeft {n p q : ℕ} (h : ℝ) (a : ClComplex p q)
    {g : Rn n → ClComplex p q} (hg : IntegrableOn g (brillouinZone n h)) (x : Lat n h) :
    a * discreteFourierInv h g x = discreteFourierInv h (fun ξ ↦ a * g ξ) x := by
  rw [← clMulLeftCLM_apply, ContinuousLinearMap.comp_discreteFourierInv (clMulLeftCLM a) h g x
    (integrableOn_cexp_smul h (x : Rn n) (w := -Complex.I) (by simp) hg)]
  simp_rw [clMulLeftCLM_apply]

private theorem discreteFourierInv_add {n : ℕ} (h : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] {g₁ g₂ : Rn n → E}
    (hg₁ : IntegrableOn g₁ (brillouinZone n h)) (hg₂ : IntegrableOn g₂ (brillouinZone n h))
    (x : Lat n h) : discreteFourierInv h (fun ξ ↦ g₁ ξ + g₂ ξ) x =
      discreteFourierInv h g₁ x + discreteFourierInv h g₂ x := by
  rw [discreteFourierInv_def, discreteFourierInv_def, discreteFourierInv_def, ← smul_add,
    ← integral_add (integrableOn_cexp_smul h (x : Rn n) (by simp) hg₁)
      (integrableOn_cexp_smul h (x : Rn n) (by simp) hg₂)]
  exact congrArg _ (setIntegral_congr_fun (measurableSet_brillouinZone n h) fun _ _ ↦ smul_add ..)

private theorem discreteFourierInv_smul {n : ℕ} (h : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] (c : ℂ) (g : Rn n → E)
    (x : Lat n h) : discreteFourierInv h (fun ξ ↦ c • g ξ) x = c • discreteFourierInv h g x := by
  rw [discreteFourierInv_def, discreteFourierInv_def, smul_comm c, ← integral_smul c]
  exact congrArg _ (setIntegral_congr_fun (measurableSet_brillouinZone n h) fun _ _ ↦ smul_comm ..)

private theorem discreteFourierInv_sub {n : ℕ} (h : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] {g₁ g₂ : Rn n → E}
    (hg₁ : IntegrableOn g₁ (brillouinZone n h)) (hg₂ : IntegrableOn g₂ (brillouinZone n h))
    (x : Lat n h) : discreteFourierInv h (fun ξ ↦ g₁ ξ - g₂ ξ) x =
      discreteFourierInv h g₁ x - discreteFourierInv h g₂ x := by
  rw [discreteFourierInv_def, discreteFourierInv_def, discreteFourierInv_def, ← smul_sub,
    ← integral_sub (integrableOn_cexp_smul h (x : Rn n) (by simp) hg₁)
      (integrableOn_cexp_smul h (x : Rn n) (by simp) hg₂)]
  exact congrArg _ (setIntegral_congr_fun (measurableSet_brillouinZone n h) fun _ _ ↦ smul_sub ..)

private theorem discreteFourierInv_sum {n : ℕ} (h : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] {ι : Type*} (s : Finset ι)
    {g : ι → Rn n → E} (hg : ∀ i ∈ s, IntegrableOn (g i) (brillouinZone n h)) (x : Lat n h) :
    discreteFourierInv h (fun ξ ↦ ∑ i ∈ s, g i ξ) x = ∑ i ∈ s, discreteFourierInv h (g i) x := by
  suffices IntegrableOn (fun ξ ↦ ∑ i ∈ s, g i ξ) (brillouinZone n h) ∧
      discreteFourierInv h (fun ξ ↦ ∑ i ∈ s, g i ξ) x = ∑ i ∈ s, discreteFourierInv h (g i) x from
    this.2
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨integrable_zero _ _ _, by simp⟩
  | insert a s ha ih =>
    have ⟨hs, hseq⟩ := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have ha_int := hg a (Finset.mem_insert_self a s)
    simp_rw [Finset.sum_insert ha]
    exact ⟨ha_int.add hs, (discreteFourierInv_add h ha_int hs x).trans (by rw [hseq])⟩

private theorem discreteFourierInv_diffOps {n : ℕ} {h : ℝ} (hh : 0 < h) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {g : Rn n → E} (hg : IntegrableOn g (brillouinZone n h)) (x : Lat n h) (j : Fin n) :
    ((2 * h : ℂ)⁻¹ • (discreteFourierInv h g (x + latticeStep n h j) -
        discreteFourierInv h g (x - latticeStep n h j)) =
      discreteFourierInv h (fun ξ ↦ (-Complex.I * (Real.sin (h * ξ.ofLp j) / h : ℂ)) • g ξ) x) ∧
    ((2 * h : ℂ)⁻¹ • ((2 : ℂ) • discreteFourierInv h g x -
        discreteFourierInv h g (x + latticeStep n h j) -
        discreteFourierInv h g (x - latticeStep n h j)) =
      discreteFourierInv h (fun ξ ↦ ((1 - Real.cos (h * ξ.ofLp j)) / h : ℂ) • g ξ) x) := by
  have hshift (y : Lat n h) : discreteFourierInv h g (x + y) = discreteFourierInv h
      (fun ξ ↦ Complex.exp (-Complex.I * (@inner ℝ (Rn n) _ (y : Rn n) ξ : ℂ)) • g ξ) x := by
    rw [discreteFourierInv_def, discreteFourierInv_def]
    refine congrArg _ (setIntegral_congr_fun (measurableSet_brillouinZone n h) fun ξ _ ↦ ?_)
    rw [AddSubgroup.coe_add, inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add,
      smul_smul]
  have hp : discreteFourierInv h g (x + latticeStep n h j) = discreteFourierInv h
      (fun ξ ↦ Complex.exp (-Complex.I * ((h * ξ.ofLp j : ℝ) : ℂ)) • g ξ) x := by
    rw [hshift]; congr 2; ext ξ; rw [inner_latticeStep]
  have hm : discreteFourierInv h g (x - latticeStep n h j) = discreteFourierInv h
      (fun ξ ↦ Complex.exp (Complex.I * ((h * ξ.ofLp j : ℝ) : ℂ)) • g ξ) x := by
    rw [sub_eq_add_neg, hshift]; congr 2; ext ξ
    rw [AddSubgroup.coe_neg, inner_neg_left, inner_latticeStep, Complex.ofReal_neg]; ring_nf
  have hint (w : ℂ) (hw : w.re = 0) : IntegrableOn
      (fun ξ ↦ Complex.exp (w * ((h * ξ.ofLp j : ℝ) : ℂ)) • g ξ) (brillouinZone n h) :=
    (integrableOn_cexp_smul h (latticeStep n h j : Rn n) hw hg).congr
      (.of_forall fun ξ ↦ by dsimp only; rw [inner_latticeStep])
  have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have he (r : ℝ) : Complex.exp (Complex.I * (r : ℂ)) = Real.cos r + Complex.I * Real.sin r := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have hem (r : ℝ) : Complex.exp (-Complex.I * (r : ℂ)) = Real.cos r - Complex.I * Real.sin r := by
    simpa [neg_mul, mul_neg, Real.cos_neg, Real.sin_neg, sub_eq_add_neg] using he (-r)
  refine ⟨?_, ?_⟩
  · rw [hp, hm, ← discreteFourierInv_sub h (hint _ (by simp)) (hint _ Complex.I_re),
      ← discreteFourierInv_smul]
    congr 2; ext ξ; rw [← sub_smul, smul_smul, he, hem]; congr 1; field_simp [hh0]; ring
  · have hg2 : IntegrableOn (fun ξ ↦ (2 : ℂ) • g ξ) (brillouinZone n h) := hg.smul (2 : ℂ)
    have hg2s : IntegrableOn (fun ξ ↦ (2 : ℂ) • g ξ -
        Complex.exp (-Complex.I * ((h * ξ.ofLp j : ℝ) : ℂ)) • g ξ) (brillouinZone n h) :=
      hg2.sub (hint _ (by simp))
    rw [← discreteFourierInv_smul, hp, hm, ← discreteFourierInv_sub h hg2 (hint _ (by simp)),
      ← discreteFourierInv_sub h hg2s (hint _ Complex.I_re), ← discreteFourierInv_smul]
    congr 2; ext ξ; rw [← sub_smul, ← sub_smul, smul_smul, he, hem]; congr 1; field_simp [hh0]; ring

/-- Action of `discreteDiracSpatial` on `discreteFourierInv` for $L^1(Q_h)$ symbols. -/
theorem discreteDiracSpatial_discreteFourierInv {n : ℕ} {h : ℝ} (hh : 0 < h)
    {g : EuclideanSpace ℝ (Fin n) → ClComplex n n} (hg : IntegrableOn g (brillouinZone n h))
    (x : latticeSubgroup n h) :
    discreteDiracSpatial h (discreteFourierInv h g) x =
      discreteFourierInv h (fun ξ ↦ diracSymbolSpatial h ξ * g ξ) x := by
  have hmul (a : ClN n) (φ : Rn n → ℂ) (hφ : Continuous φ) {C : ℝ} (hbd : ∀ ξ, ‖φ ξ‖ ≤ C) :
      IntegrableOn (fun ξ ↦ (φ ξ • a) * g ξ) (brillouinZone n h) ∧
      a * discreteFourierInv h (fun ξ ↦ φ ξ • g ξ) x =
        discreteFourierInv h (fun ξ ↦ (φ ξ • a) * g ξ) x := by
    have hi : IntegrableOn (fun ξ ↦ φ ξ • g ξ) (brillouinZone n h) :=
      hg.bdd_smul C hφ.aestronglyMeasurable (.of_forall hbd)
    refine ⟨(integrableOn_clMulLeft h a hi).congr (.of_forall fun _ ↦ by
      simp only [mul_smul_comm, smul_mul_assoc]), (discreteFourierInv_clMulLeft h a hi x).trans
        (by congr 2; ext ξ; rw [mul_smul_comm, smul_mul_assoc])⟩
  have hc (j : Fin n) := PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j
  have hsn (j : Fin n) := hmul (eSpatialNeg n j)
    (fun ξ : Rn n ↦ -Complex.I * (Real.sin (h * ξ.ofLp j) / h : ℂ)) (by have := hc j; fun_prop)
    (C := 1 / h) (fun ξ ↦ by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, ← Complex.ofReal_div, Complex.norm_real,
        Real.norm_eq_abs, abs_div, abs_of_pos hh]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hh.le)
  have hsp (j : Fin n) := hmul (eSpatialPos n j)
    (fun ξ : Rn n ↦ ((1 - Real.cos (h * ξ.ofLp j)) / h : ℂ)) (by have := hc j; fun_prop)
    (C := 2 / h) (fun ξ ↦ by
      rw [show ((1 : ℂ) - (Real.cos (h * ξ.ofLp j) : ℂ)) / (h : ℂ) =
          (((1 - Real.cos (h * ξ.ofLp j)) / h : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hh]
      exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by
        linarith [Real.abs_cos_le_one (h * ξ.ofLp j), abs_one (α := ℝ)])) hh.le)
  have hsum_int (j : Fin n) : IntegrableOn (fun ξ ↦
      ((-Complex.I * (Real.sin (h * ξ.ofLp j) / h : ℂ)) • eSpatialNeg n j) * g ξ +
      (((1 - Real.cos (h * ξ.ofLp j)) / h : ℂ) • eSpatialPos n j) * g ξ) (brillouinZone n h) :=
    (hsn j).1.add (hsp j).1
  rw [discreteDiracSpatial_def, ← Finset.sum_add_distrib]
  simp_rw [fun j ↦ (discreteFourierInv_diffOps hh hg x j).1,
    fun j ↦ (discreteFourierInv_diffOps hh hg x j).2, fun j ↦ (hsn j).2, fun j ↦ (hsp j).2,
    fun j ↦ (discreteFourierInv_add h (hsn j).1 (hsp j).1 x).symm]
  rw [← discreteFourierInv_sum h _ (fun j _ ↦ hsum_int j) x]
  congr 2; ext ξ
  rw [diracSymbolSpatial_def, ← Finset.sum_add_distrib, Finset.sum_mul]; simp_rw [add_mul]

private theorem discreteFourier_discreteFourierInv_ae_clS {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h)
    {g : Rn n → ClS n} (hg : IntegrableOn g (brillouinZone n h))
    (hsum : Summable (fun x : Lat n h ↦ ‖discreteFourierInv h g x‖))
    {B : ℝ} (hbd : ∀ ξ ∈ brillouinZone n h, ‖(laplacianSymbol h ξ : ℂ) • g ξ‖ ≤ B) :
    discreteFourier h (discreteFourierInv h g) =ᵐ[Measure.restrict volume (brillouinZone n h)]
      g := by
  let μQ := Measure.restrict volume (brillouinZone n h)
  have : IsFiniteMeasure μQ := instIsFiniteMeasureRestrictBrillouinZone n h
  have hcomp (m : Fin 4) : (fun ξ ↦ wittCompCLM n m (discreteFourier h (discreteFourierInv h g) ξ))
      =ᵐ[μQ] (fun ξ ↦ wittCompCLM n m (g ξ)) := by
    let f : Rn n → ClN n := fun ξ ↦ wittCompCLM n m (g ξ)
    have hgm : IntegrableOn f (brillouinZone n h) :=
      ((wittCompCLM n m).restrictScalars ℝ).integrable_comp hg
    have hinv_m (x : Lat n h) := ContinuousLinearMap.comp_discreteFourierInv (wittCompCLM n m) h g
      x (integrableOn_cexp_smul h (x : Rn n) (w := -Complex.I) (by simp) hg)
    have hsum_m : Summable (fun x : Lat n h ↦ ‖discreteFourierInv h f x‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun x ↦ by rw [← hinv_m x]; exact (wittCompCLM n m).le_opNorm _) (hsum.mul_left _)
    let diff : Rn n → ClN n := fun ξ ↦ discreteFourier h (discreteFourierInv h f) ξ - f ξ
    have hdiff_int : IntegrableOn diff (brillouinZone n h) :=
      (integrableOn_discreteFourier hh.le hsum_m).sub hgm
    have hinv_lap (x : Lat n h) :
        discreteFourierInv h (fun ξ ↦ (laplacianSymbol h ξ : ℂ) • diff ξ) x = 0 := by
      let φ (j : Fin n) (ξ : Rn n) : ℂ := (((2 / h ^ 2) * (1 - Real.cos (h * ξ.ofLp j)) : ℝ) : ℂ)
      have h0 (y : Lat n h) : discreteFourierInv h diff y = 0 := by
        rw [discreteFourierInv_sub h (integrableOn_discreteFourier hh.le hsum_m) hgm y,
          discreteFourierInv_discreteFourier_l1 hh hsum_m y, sub_self]
      have hterm (j : Fin n) : discreteFourierInv h (fun ξ ↦ φ j ξ • diff ξ) x = 0 := by
        have h2 := congrArg (((2 / h : ℝ) : ℂ) • ·) (discreteFourierInv_diffOps hh hdiff_int x j).2
        simp only [h0, smul_zero, sub_self, ← discreteFourierInv_smul] at h2
        refine (congrArg (fun F ↦ discreteFourierInv h F x) <| funext fun ξ ↦ ?_).trans h2.symm
        rw [smul_smul]; refine congrArg (· • diff ξ) ?_; dsimp [φ]
        push_cast; rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sq, mul_inv]; ring
      have hint (j : Fin n) : IntegrableOn (fun ξ ↦ φ j ξ • diff ξ) (brillouinZone n h) :=
        (hdiff_int.bdd_smul (φ := φ j) (4 / h ^ 2)
          (by have := PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j; dsimp [φ]; fun_prop)
          (.of_forall fun ξ ↦ by
            have h1 : |1 - Real.cos (h * ξ.ofLp j)| ≤ 2 := (abs_sub _ _).trans
              (by linarith [Real.abs_cos_le_one (h * ξ.ofLp j), abs_one (α := ℝ)])
            dsimp [φ]
            rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
            exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring))).congr
          (.of_forall fun _ ↦ rfl)
      rw [show (fun ξ ↦ (laplacianSymbol h ξ : ℂ) • diff ξ) = fun ξ ↦ ∑ j : Fin n, φ j ξ • diff ξ
          from funext fun ξ ↦ by
            rw [laplacianSymbol_eq_sum_one_sub_cos, Complex.ofReal_sum, Finset.sum_smul],
        discreteFourierInv_sum h Finset.univ (fun j _ ↦ hint j) x]
      simp only [hterm, Finset.sum_const_zero]
    have hf_mem : MemLp (fun ξ ↦ (laplacianSymbol h ξ : ℂ) • diff ξ) 2 μQ := by
      refine MemLp.of_bound ((Complex.continuous_ofReal.comp
        (continuous_laplacianSymbol h)).aestronglyMeasurable.smul hdiff_int.aestronglyMeasurable)
        ((4 * (n : ℝ) / h ^ 2) * ((h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2)) *
          ∑' x, ‖discreteFourierInv h f x‖) + ‖wittCompCLM n m‖ * max B 0) ?_
      filter_upwards [ae_restrict_mem (measurableSet_brillouinZone n h)] with ξ hξ
      dsimp [diff]; rw [smul_sub]; refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg (laplacianSymbol_nonneg h ξ)]
        exact mul_le_mul (laplacianSymbol_le h ξ) (norm_discreteFourier_le hh.le hsum_m ξ)
          (norm_nonneg _) (by positivity)
      · rw [norm_smul, Real.norm_of_nonneg (laplacianSymbol_nonneg h ξ)]
        refine (mul_le_mul_of_nonneg_left ((wittCompCLM n m).le_opNorm _)
          (laplacianSymbol_nonneg h ξ)).trans ?_
        rw [mul_left_comm, show laplacianSymbol h ξ * ‖g ξ‖ = ‖(laplacianSymbol h ξ : ℂ) • g ξ‖ by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (laplacianSymbol_nonneg h ξ)]]
        exact mul_le_mul_of_nonneg_left ((hbd ξ hξ).trans (le_max_left _ _)) (norm_nonneg _)
    let F2 : L2Brillouin n h := hf_mem.toLp _
    have hF2_inv (x : Lat n h) : discreteFourierInv h F2 x = 0 :=
      (discreteFourierInv_congr_ae hf_mem.coeFn_toLp x).trans (hinv_lap x)
    have hF2_ae := discreteFourier_discreteFourierInv_ae hh F2 (by simp_rw [hF2_inv]; simp)
    rw [show discreteFourier h (discreteFourierInv h F2) = 0 from funext fun ξ ↦ by
      by_cases hξ : ξ ∈ brillouinZone n h
      · rw [discreteFourier_of_mem _ hξ, discreteFourierPeriodic_def]; simp_rw [hF2_inv]; simp
      · simp [discreteFourier_of_notMem, hξ]] at hF2_ae
    filter_upwards [ae_restrict_mem (measurableSet_brillouinZone n h),
      ae_ne_zero_brillouinZone hn h, hF2_ae.trans hf_mem.coeFn_toLp] with ξ hξ hne h0
    have hfeq : discreteFourier h (discreteFourierInv h f) ξ = f ξ :=
      sub_eq_zero.mp ((smul_eq_zero.mp h0.symm).resolve_left (Complex.ofReal_ne_zero.mpr
        (laplacianSymbol_pos_of_mem_brillouinZone_ne_zero hh hξ hne).ne'))
    rw [ContinuousLinearMap.comp_discreteFourier (wittCompCLM n m) h _ ξ
      (summable_exp_inner_smul_of_summable_norm hsum ξ)]; simpa only [f, hinv_m] using hfeq
  filter_upwards [ae_all_iff.mpr hcomp] with ξ hξ
  rw [eq_iff_forall_wittComp_eq]; intro m; simpa only [wittCompCLM_apply] using hξ m

/-! ### Section 5.1: Space-Fractional Factorization, Riesz Transform, and Erratum 6 -/

/-- Eulerian Gamma integral representation for $(d_h(\xi)^2)^{-\sigma}$ on $Q_h \setminus \{0\}$
(`LevyLeblond_Preprint.tex:992`). -/
theorem laplacianSymbol_neg_rpow_eq_integral_gelfandShilov {n : ℕ} {h σ : ℝ} (hh : 0 < h)
    (hσ : 0 < σ) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ brillouinZone n h) (hne : ξ ≠ 0) :
    laplacianSymbol h ξ ^ (-σ) =
      ∫ p in Ioi (0 : ℝ), Real.exp (-p * laplacianSymbol h ξ) * gelfandShilov σ p := by
  have hpos := laplacianSymbol_pos_of_mem_brillouinZone_ne_zero hh hξ hne
  have hc := integral_gelfandShilov_cexp (z := (laplacianSymbol h ξ : ℂ)) hσ
    (by simpa only [Complex.ofReal_re] using hpos)
  rw [setIntegral_congr_fun measurableSet_Ioi fun p _ ↦ by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
        mul_comm],
    show (fun p : ℝ ↦ ((Real.exp (-p * laplacianSymbol h ξ) * gelfandShilov σ p : ℝ) : ℂ)) =
      fun p ↦ RCLike.ofReal (K := ℂ) _ from rfl, integral_ofReal, RCLike.ofReal_eq_complex_ofReal,
    show (laplacianSymbol h ξ : ℂ) ^ (-(σ : ℂ)) = ((laplacianSymbol h ξ ^ (-σ) : ℝ) : ℂ) by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow hpos.le]] at hc
  exact (Complex.ofReal_injective hc).symm

/-- Integrability of $(d_h(\xi)^2)^\sigma$ on $Q_h$ for $\sigma > -n/2$. -/
theorem integrableOn_laplacianSymbol_rpow {n : ℕ} {h σ : ℝ} (hh : 0 < h) (hσ : -(n : ℝ) / 2 < σ) :
    IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ laplacianSymbol h ξ ^ σ)
      (brillouinZone n h) := by
  have hmeas : Measurable (fun ξ : Rn n ↦ laplacianSymbol h ξ ^ σ) :=
    (continuous_laplacianSymbol h).measurable.pow_const σ
  by_cases h0 : 0 ≤ σ
  · have : IsFiniteMeasure (Measure.restrict volume (brillouinZone n h)) :=
      instIsFiniteMeasureRestrictBrillouinZone n h
    refine Integrable.of_bound hmeas.aestronglyMeasurable ((4 * (n : ℝ) / h ^ 2) ^ σ)
      (.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (laplacianSymbol_nonneg h ξ) σ)]
    exact Real.rpow_le_rpow (laplacianSymbol_nonneg h ξ) (laplacianSymbol_le h ξ) h0
  · push Not at h0
    have hball : IntegrableOn (fun ξ : Rn n ↦ ‖ξ‖ ^ (2 * σ))
        (Metric.ball 0 (Real.sqrt n * (Real.pi / h) + 1)) volume :=
      TauCeti.integrableOn_norm_rpow_ball (by rw [finrank_euclideanSpace_fin]; linarith)
    refine ((hball.mono_set (brillouinZone_subset_ball hh)).const_mul
      ((4 / Real.pi ^ 2) ^ σ)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_brillouinZone n h)] with ξ hξ
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (laplacianSymbol_nonneg h ξ) σ)]
    by_cases hne : ξ = 0
    · subst hne; rw [laplacianSymbol_def]
      simp [Real.zero_rpow h0.ne, Real.zero_rpow (by linarith : 2 * σ ≠ 0)]
    · exact laplacianSymbol_rpow_le_of_nonpos hh h0.le hξ hne

/-- Integrability of $(d_h(\xi)^2)^\sigma$ on $Q_h$ for $n \ge 1$ and $|\sigma| < 1/2$. -/
theorem integrableOn_laplacianSymbol_rpow_of_abs_lt_half {n : ℕ} (hn : 1 ≤ n) {h σ : ℝ}
    (hh : 0 < h) (hσ : |σ| < 1 / 2) : IntegrableOn
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦ laplacianSymbol h ξ ^ σ) (brillouinZone n h) :=
  integrableOn_laplacianSymbol_rpow hh <| by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; linarith [(abs_lt.mp hσ).1]

/-- Convolution kernel $\delta_{h,\sigma}(x) = (2\pi)^{-n} \int_{Q_h} (d_h(\xi)^2)^\sigma
e^{-i x \cdot \xi}\, d\xi$ (`LevyLeblond_Preprint.tex:1004`). -/
noncomputable def deltaKernel {n : ℕ} (h σ : ℝ) (x : latticeSubgroup n h) : ℂ :=
  (((2 * Real.pi) ^ (-(n : ℝ)) : ℝ) : ℂ) * ∫ ξ in brillouinZone n h,
    ((laplacianSymbol h ξ ^ σ : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (@inner ℝ _ _ (x : EuclideanSpace ℝ (Fin n)) ξ : ℂ))

theorem deltaKernel_def {n : ℕ} (h σ : ℝ) (x : latticeSubgroup n h) :
    deltaKernel h σ x = (((2 * Real.pi) ^ (-(n : ℝ)) : ℝ) : ℂ) * ∫ ξ in brillouinZone n h,
      ((laplacianSymbol h ξ ^ σ : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (@inner ℝ _ _ (x : EuclideanSpace ℝ (Fin n)) ξ : ℂ)) := by rfl

@[simp, grind =] theorem deltaKernel_apply {n : ℕ} (h σ : ℝ) (x : latticeSubgroup n h) :
    deltaKernel h σ x = (((2 * Real.pi) ^ (-(n : ℝ)) : ℝ) : ℂ) * ∫ ξ in brillouinZone n h,
      ((laplacianSymbol h ξ ^ σ : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (@inner ℝ _ _ (x : EuclideanSpace ℝ (Fin n)) ξ : ℂ)) := by rfl

/-- Convolution representation $(-\Delta_h)^\sigma \Phi(x) =
\sum_{y \in h\mathbb{Z}^n} h^n \delta_{h,\sigma}(x - y)\Phi(y)$
(`LevyLeblond_Preprint.tex:999-1005`). -/
theorem fractionalLaplacian_eq_tsum_deltaKernel {n : ℕ} {h σ : ℝ} (hh : 0 < h)
    (hσ : -(n : ℝ) / 2 < σ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [CompleteSpace E] [IsScalarTower ℝ ℂ E] {Φ : latticeSubgroup n h → E}
    (hΦ : Summable (fun y ↦ ‖Φ y‖)) (x : latticeSubgroup n h) : fractionalLaplacian h σ Φ x =
      ∑' y : latticeSubgroup n h, ((h ^ n : ℝ) : ℂ) • (deltaKernel h σ (x - y) • Φ y) := by
  let c₁ : ℂ := ((h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ)
  let c₂ : ℂ := (((2 * Real.pi) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ)
  let K : Lat n h → Rn n → E := fun y ξ ↦ (((laplacianSymbol h ξ ^ σ : ℝ) : ℂ) *
    Complex.exp (-Complex.I * (@inner ℝ (Rn n) _ ((x - y : Lat n h) : Rn n) ξ : ℂ))) • Φ y
  have hK_int (y : Lat n h) : IntegrableOn (K y) (brillouinZone n h) :=
    (((ContinuousLinearMap.id ℂ ℂ).smulRight (Φ y)).restrictScalars ℝ |>.integrable_comp
      (integrableOn_cexp_smul h ((x - y : Lat n h) : Rn n) (w := -Complex.I) (by simp)
        ((integrableOn_laplacianSymbol_rpow hh hσ).ofReal.congr (.of_forall fun _ ↦ rfl)))).congr
      (.of_forall fun _ ↦ by
        simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.id_apply, K, smul_eq_mul, RCLike.ofReal_eq_complex_ofReal]
        rw [mul_comm (Complex.exp _)])
  have hK_sum : Summable (fun y : Lat n h ↦ ∫ ξ in brillouinZone n h, ‖K y ξ‖) :=
    (hΦ.mul_left (∫ ξ in brillouinZone n h, laplacianSymbol h ξ ^ σ)).congr fun y ↦ by
      rw [show (fun ξ : Rn n ↦ ‖K y ξ‖) = fun ξ ↦ laplacianSymbol h ξ ^ σ * ‖Φ y‖ from
        funext fun ξ ↦ by dsimp [K]; rw [norm_smul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (laplacianSymbol_nonneg h ξ) σ),
          norm_cexp_mul_ofReal (by simp), mul_one], integral_mul_const, mul_comm]
  have hcongr : ∀ ξ ∈ brillouinZone n h,
      Complex.exp (-Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ)) •
        (((laplacianSymbol h ξ ^ σ : ℝ) : ℂ) • discreteFourier h Φ ξ) =
      c₁ • ∑' y : Lat n h, K y ξ := fun ξ hξ ↦ by
    rw [discreteFourier_of_mem _ hξ, discreteFourierPeriodic_def]
    let z : ℂ := Complex.exp (-Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ)) *
      ((laplacianSymbol h ξ ^ σ : ℝ) : ℂ)
    rw [smul_smul, smul_comm _ c₁,
      show z • ∑' y : Lat n h, _ = (z • ContinuousLinearMap.id ℂ E) _ from rfl,
      (z • ContinuousLinearMap.id ℂ E).map_tsum (summable_exp_inner_smul_of_summable_norm hΦ ξ)]
    refine congrArg (c₁ • ·) (tsum_congr fun y ↦ ?_)
    change z • (Complex.exp (Complex.I * (@inner ℝ (Rn n) _ (y : Rn n) ξ : ℂ)) • Φ y) = K y ξ
    dsimp [K, z]; rw [smul_smul]; congr 1
    rw [← mul_rotate, mul_comm ((laplacianSymbol h ξ ^ σ : ℝ) : ℂ), ← Complex.exp_add]
    congr 2; rw [inner_sub_left, Complex.ofReal_sub]; ring
  rw [fractionalLaplacian_apply, discreteFourierInv_def,
    setIntegral_congr_fun (measurableSet_brillouinZone n h) hcongr, integral_smul,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hK_int hK_sum, smul_smul,
    ← tsum_const_smul'' (c₂ * c₁)]
  refine tsum_congr fun y ↦ ?_
  rw [integral_smul_const _ (Φ y), deltaKernel_def]; simp only [smul_smul]; rw [← mul_assoc]
  congr 2; dsimp [c₁, c₂]; rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
  rw [div_eq_mul_inv (h ^ n), show (2 * Real.pi) ^ (-(n : ℝ)) =
    (2 * Real.pi) ^ (-((n : ℝ) / 2)) * ((2 * Real.pi) ^ ((n : ℝ) / 2))⁻¹ by
      rw [← Real.rpow_neg Real.two_pi_pos.le, ← Real.rpow_add Real.two_pi_pos]; congr 1; ring]; ring

/-- `discreteConv` specialization of `fractionalLaplacian_eq_tsum_deltaKernel` on
`ClComplex p q`. -/
theorem fractionalLaplacian_eq_discreteConv_deltaKernel {n p q : ℕ} {h σ : ℝ} (hh : 0 < h)
    (hσ : -(n : ℝ) / 2 < σ) {Φ : latticeSubgroup n h → ClComplex p q}
    (hΦ : Summable (fun y ↦ ‖Φ y‖)) (x : latticeSubgroup n h) :
    fractionalLaplacian h σ Φ x =
      discreteConv h (fun y ↦ algebraMap ℂ (ClComplex p q) (deltaKernel h σ y)) Φ x := by
  rw [fractionalLaplacian_eq_tsum_deltaKernel hh hσ hΦ x, discreteConv_algebraMap_right,
    tsum_const_smul'' ((h ^ n : ℝ) : ℂ), ← Complex.coe_algebraMap, algebraMap_smul]
  exact congrArg ((h ^ n : ℝ) • ·) (tsum_congr fun _ ↦ rfl)

/-- Limit $\lim_{\sigma \to 0^+} \delta_{h,\sigma}(x - y) = h^{-n}\delta_{x,y}$
(`LevyLeblond_Preprint.tex:1009-1014`). -/
theorem tendsto_deltaKernel_zero_right {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h)
    (x y : latticeSubgroup n h) :
    Tendsto (fun σ ↦ deltaKernel h σ (x - y)) (nhdsWithin 0 (Ioi 0))
      (𝓝 (if x = y then ((h : ℂ) ^ (-(n : ℤ))) else 0)) := by
  let μQ := Measure.restrict volume (brillouinZone n h)
  have : IsFiniteMeasure μQ := instIsFiniteMeasureRestrictBrillouinZone n h
  let G (ξ : Rn n) :=
    Complex.exp (-Complex.I * (@inner ℝ (Rn n) _ ((x - y : Lat n h) : Rn n) ξ : ℂ))
  let F (σ : ℝ) (ξ : Rn n) := ((laplacianSymbol h ξ ^ σ : ℝ) : ℂ) * G ξ
  let B := max (1 : ℝ) (4 * (n : ℝ) / h ^ 2)
  have hF_meas (σ : ℝ) : AEStronglyMeasurable (F σ) μQ :=
    ((Complex.continuous_ofReal.measurable.comp ((continuous_laplacianSymbol h).measurable.pow_const
      σ)).mul (continuous_cexp_phase ((x - y : Lat n h) : Rn n) (-Complex.I)).measurable
      ).aestronglyMeasurable
  have h_bound : ∀ᶠ σ in nhdsWithin (0 : ℝ) (Ioi 0), ∀ᵐ ξ ∂μQ, ‖F σ ξ‖ ≤ B := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with σ hσ
    refine .of_forall fun ξ ↦ ?_
    dsimp [F, G]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg
      (laplacianSymbol_nonneg h ξ) σ), norm_cexp_mul_ofReal (by simp), mul_one]
    exact (Real.rpow_le_rpow (laplacianSymbol_nonneg h ξ)
      ((laplacianSymbol_le h ξ).trans (le_max_right _ _)) hσ.1.le).trans
      ((Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hσ.2.le).trans_eq (Real.rpow_one B))
  have h_lim : ∀ᵐ ξ ∂μQ, Tendsto (fun σ ↦ F σ ξ) (nhdsWithin 0 (Ioi 0)) (𝓝 (G ξ)) := by
    filter_upwards [ae_restrict_mem (measurableSet_brillouinZone n h),
      ae_ne_zero_brillouinZone hn h] with ξ hξ hne
    have ht : Tendsto (fun σ : ℝ ↦ laplacianSymbol h ξ ^ σ) (nhdsWithin 0 (Ioi 0))
        (𝓝 (laplacianSymbol h ξ ^ (0 : ℝ))) := (Real.continuousAt_const_rpow
      (laplacianSymbol_pos_of_mem_brillouinZone_ne_zero hh hξ hne).ne').tendsto.mono_left
      nhdsWithin_le_nhds
    rw [Real.rpow_zero] at ht
    simpa [F] using ((Complex.continuous_ofReal.tendsto 1).comp ht).mul_const (G ξ)
  have hfull := (tendsto_const_nhds (x := (((2 * Real.pi) ^ (-(n : ℝ)) : ℝ) : ℂ))).mul
    (tendsto_integral_filter_of_dominated_convergence (μ := μQ) (fun _ ↦ B) (.of_forall hF_meas)
      h_bound (integrable_const B) h_lim)
  have h0 := discreteHeatKernel_zero hh (x - y); rw [discreteHeatKernel_def, scalarUnit_def] at h0
  rw [show (((2 * Real.pi) ^ (-(n : ℝ)) : ℝ) : ℂ) * ∫ ξ in brillouinZone n h, G ξ =
      if x = y then ((h : ℂ) ^ (-(n : ℤ))) else 0 from by
    simpa only [G, neg_zero, zero_mul, Complex.exp_zero, one_mul, sub_eq_zero,
      Complex.ofReal_inv, Complex.ofReal_pow, zpow_neg, zpow_natCast] using h0] at hfull
  simpa only [deltaKernel_def, F, G] using hfull

/-- Erratum 6 counterexample (`LevyLeblond_Preprint.tex:994`, `arXiv:2105.00355v2`): for every
$n \ge 1$, $h > 0$, and $0 < \sigma < n/4$, $(-\Delta_h)^{-\sigma} \delta_0 \notin
\mathcal{S}(h\mathbb{Z}^n; \mathbb{C} \otimes \mathcal{C}\ell_{n,n})$. -/
theorem fractionalLaplacian_neg_not_rapidDecay_counterexample {n : ℕ} (hn : 1 ≤ n) {h σ : ℝ}
    (hh : 0 < h) (hσ0 : 0 < σ) (hσn : 4 * σ < (n : ℝ)) :
    ¬ IsRapidDecayLattice (fractionalLaplacian h (-σ)
      (Pi.single (0 : latticeSubgroup n h) (1 : ClComplex n n))) := by
  intro hΨ; let δ₀ : Lat n h → ClN n := Pi.single 0 1; let Ψ := fractionalLaplacian h (-σ) δ₀
  have hΨ_sum := hΨ.summable_norm hh; let c : ℝ := h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2)
  have hc : 0 < c := div_pos (pow_pos hh n) (Real.rpow_pos_of_pos Real.two_pi_pos _)
  let μQ := Measure.restrict volume (brillouinZone n h)
  let g₀ : Rn n → ClN n := fun ξ ↦ ((c * laplacianSymbol h ξ ^ (-σ) : ℝ) : ℂ) • (1 : ClN n)
  have hg₀_norm (ξ : Rn n) : ‖g₀ ξ‖ = c * laplacianSymbol h ξ ^ (-σ) := by
    dsimp [g₀]; rw [norm_smul, show ‖(1 : ClN n)‖ = 1 by
        rw [norm_clComplex_eq, dagConj_one, one_mul, scalarPart_one, Complex.one_re, Real.sqrt_one],
      mul_one, Real.norm_of_nonneg (mul_nonneg hc.le
        (Real.rpow_nonneg (laplacianSymbol_nonneg h ξ) _))]
  have hg₀_mem : MemLp g₀ 2 μQ := (memLp_two_iff_integrable_sq_norm
    ((Complex.continuous_ofReal.measurable.comp (measurable_const.mul
      ((continuous_laplacianSymbol h).measurable.pow_const (-σ)))).aestronglyMeasurable.smul_const
      (1 : ClN n))).mpr <| ((integrableOn_laplacianSymbol_rpow hh
        (by linarith : -(n : ℝ) / 2 < -2 * σ)).const_mul (c ^ 2)).congr (.of_forall fun ξ ↦ by
        change c ^ 2 * laplacianSymbol h ξ ^ (-2 * σ) = ‖g₀ ξ‖ ^ 2
        rw [hg₀_norm, mul_pow, ← Real.rpow_natCast (laplacianSymbol h ξ ^ (-σ)) 2,
          ← Real.rpow_mul (laplacianSymbol_nonneg h ξ)]; congr 2; ring)
  let G₀ : L2Brillouin n h := hg₀_mem.toLp g₀
  have hΨ_inv (x : Lat n h) : Ψ x = discreteFourierInv h G₀ x :=
    (by change fractionalLaplacian h (-σ) δ₀ x = _; rw [fractionalLaplacian_apply]
        refine discreteFourierInv_congr_ae ?_ x
        filter_upwards [ae_restrict_mem (measurableSet_brillouinZone n h)] with ξ hξ
        rw [discreteFourier_of_mem _ hξ, discreteFourierPeriodic_def,
          tsum_eq_single 0 fun z hz ↦ by simp [δ₀, hz]]
        simp only [δ₀, Pi.single_eq_same, AddSubgroup.coe_zero, inner_zero_left,
          Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, smul_smul,
          ← Complex.ofReal_mul]; dsimp [g₀, c]; rw [mul_comm] : Ψ x = discreteFourierInv h g₀ x
      ).trans (discreteFourierInv_congr_ae hg₀_mem.coeFn_toLp.symm x)
  have hae : discreteFourier h Ψ =ᵐ[μQ] g₀ := by
    have h1 := discreteFourier_discreteFourierInv_ae hh G₀
      (hΨ_sum.congr fun x ↦ by change ‖Ψ x‖ = _; rw [hΨ_inv x])
    rw [show discreteFourierInv h G₀ = Ψ from funext fun x ↦ (hΨ_inv x).symm] at h1
    exact h1.trans hg₀_mem.coeFn_toLp
  let M : ℝ := c * ∑' x : Lat n h, ‖Ψ x‖
  let r : ℝ := min (Real.pi / h) (Real.sqrt (((M + 1) / c) ^ (-σ⁻¹)))
  have hM_nn : 0 ≤ M := mul_nonneg hc.le (tsum_nonneg fun _ ↦ norm_nonneg _)
  have hr_pos : 0 < r :=
    lt_min (div_pos Real.pi_pos hh) (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos (by positivity) _))
  have hball_pos : 0 < μQ (Metric.ball 0 r \ {0}) := by
    rw [Measure.restrict_apply (Metric.isOpen_ball.measurableSet.diff (measurableSet_singleton 0)),
      Set.inter_eq_left.mpr (Set.sdiff_subset.trans (ball_subset_brillouinZone (min_le_left _ _))),
      measure_sdiff_null (volume_singleton_rn_eq_zero hn 0)]
    exact Metric.measure_ball_pos volume 0 hr_pos
  have h_contra : ∀ ξ ∈ Metric.ball (0 : Rn n) r \ {0}, M < ‖g₀ ξ‖ := fun ξ ⟨hξb, hne⟩ ↦ by
    have hlt_sq : laplacianSymbol h ξ < ((M + 1) / c) ^ (-σ⁻¹) :=
      (laplacianSymbol_le_norm_sq h ξ).trans_lt <| (sq_lt_sq' (by linarith [norm_nonneg ξ])
        (by simpa [Metric.mem_ball, dist_zero_right] using hξb)).trans_le
        ((pow_le_pow_left₀ hr_pos.le (min_le_right _ _) 2).trans_eq
          (Real.sq_sqrt (Real.rpow_nonneg (by positivity) _)))
    have hrpow := Real.rpow_lt_rpow_of_neg (laplacianSymbol_pos_of_mem_brillouinZone_ne_zero hh
      (ball_subset_brillouinZone (min_le_left _ _) hξb) hne) hlt_sq (neg_lt_zero.mpr hσ0)
    rw [← Real.rpow_mul (by positivity : 0 ≤ (M + 1) / c), neg_mul_neg,
      inv_mul_cancel₀ hσ0.ne', Real.rpow_one] at hrpow
    have hmul := mul_lt_mul_of_pos_left hrpow hc; rw [mul_div_cancel₀ _ hc.ne'] at hmul
    rw [hg₀_norm]; linarith
  have hle_ae : ∀ᵐ ξ ∂μQ, ‖g₀ ξ‖ ≤ M := by
    filter_upwards [hae] with ξ hξ; rw [← hξ]; exact norm_discreteFourier_le hh.le hΨ_sum ξ
  exact absurd (measure_mono_null (fun ξ hξ ↦ not_le.mpr (h_contra ξ hξ)) (mem_ae_iff.mp hle_ae))
    hball_pos.ne'

/-- Integrability of $(d_h(\xi)^2)^{-\sigma} d_h(\xi) g(\xi)$ on $Q_h$ for bounded measurable
$g : Q_h \to \mathbb{C} \otimes \mathcal{C}\ell_{n,n}$ when $\sigma < (n + 1)/2$. -/
theorem integrableOn_laplacianSymbol_rpow_mul_diracSymbolSpatial {n : ℕ} (hn : 1 ≤ n)
    {h σ : ℝ} (hh : 0 < h) (hσ : σ < (n + 1 : ℝ) / 2)
    {g : EuclideanSpace ℝ (Fin n) → ClComplex n n}
    (hg_meas : AEStronglyMeasurable g (Measure.restrict volume (brillouinZone n h))) {C : ℝ}
    (hg_bd : ∀ ξ ∈ brillouinZone n h, ‖g ξ‖ ≤ C) : IntegrableOn (fun ξ ↦
      ((laplacianSymbol h ξ ^ (-σ) : ℝ) : ℂ) • (diracSymbolSpatial h ξ * g ξ))
      (brillouinZone n h) := by
  let μQ := Measure.restrict volume (brillouinZone n h)
  let K : ℝ := Real.sqrt (2 ^ (n + n)) * (2 * (n : ℝ)) * max C 0
  have hmeas : AEStronglyMeasurable (fun ξ ↦ ((laplacianSymbol h ξ ^ (-σ) : ℝ) : ℂ) •
      (diracSymbolSpatial h ξ * g ξ)) μQ :=
    (Complex.continuous_ofReal.measurable.comp ((continuous_laplacianSymbol h).measurable.pow_const
      (-σ))).aestronglyMeasurable.smul ((continuous_diracSymbolSpatial h).aestronglyMeasurable.mul
      hg_meas)
  have hlin (ξ : Rn n) (hξ : ξ ∈ brillouinZone n h) : ‖diracSymbolSpatial h ξ * g ξ‖ ≤ K * ‖ξ‖ :=
    (norm_mul_le _ _).trans <| (mul_le_mul (mul_le_mul_of_nonneg_left
      (norm_diracSymbolSpatial_le hh ξ) (by positivity)) ((hg_bd ξ hξ).trans (le_max_left _ _))
      (norm_nonneg _) (by positivity)).trans_eq (by dsimp [K]; ring)
  by_cases h0 : σ ≤ 0
  · have : IsFiniteMeasure μQ := instIsFiniteMeasureRestrictBrillouinZone n h
    refine Integrable.of_bound hmeas
      ((4 * (n : ℝ) / h ^ 2) ^ (-σ) * (K * (Real.sqrt n * (Real.pi / h) + 1))) ?_
    filter_upwards [ae_restrict_mem (measurableSet_brillouinZone n h)] with ξ hξ
    rw [norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (laplacianSymbol_nonneg h ξ) _)]
    have hξlt : ‖ξ‖ < Real.sqrt n * (Real.pi / h) + 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using brillouinZone_subset_ball hh hξ
    exact mul_le_mul (Real.rpow_le_rpow (laplacianSymbol_nonneg h ξ) (laplacianSymbol_le h ξ)
      (neg_nonneg.mpr h0)) ((hlin ξ hξ).trans (mul_le_mul_of_nonneg_left hξlt.le (by positivity)))
      (norm_nonneg _) (by positivity)
  · push Not at h0
    have hball : IntegrableOn (fun ξ : Rn n ↦ ‖ξ‖ ^ (1 - 2 * σ))
        (Metric.ball 0 (Real.sqrt n * (Real.pi / h) + 1)) volume :=
      TauCeti.integrableOn_norm_rpow_ball (by rw [finrank_euclideanSpace_fin]; linarith)
    refine ((hball.mono_set (brillouinZone_subset_ball hh)).const_mul
      ((4 / Real.pi ^ 2) ^ (-σ) * K)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem (measurableSet_brillouinZone n h)] with ξ hξ
    rw [norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (laplacianSymbol_nonneg h ξ) _)]
    by_cases hne : ξ = 0
    · subst hne; rw [show diracSymbolSpatial h 0 * g 0 = 0 from norm_eq_zero.mp
        (le_antisymm (by simpa using hlin 0 hξ) (norm_nonneg _)), norm_zero, mul_zero]; positivity
    · exact (mul_le_mul (laplacianSymbol_rpow_le_of_nonpos hh (neg_nonpos.mpr h0.le) hξ hne)
        (hlin ξ hξ) (norm_nonneg _) (by positivity)).trans_eq (by
          rw [show (1 - 2 * σ : ℝ) = 2 * -σ + 1 by ring,
            Real.rpow_add (norm_pos_iff.mpr hne), Real.rpow_one]; ring)

/-- Hypercomplex fractional Riesz transform $(-\Delta_h)^{-\sigma} D_h$
(`LevyLeblond_Preprint.tex:986`). -/
noncomputable def fractionalRieszTransform {n : ℕ} (h σ : ℝ)
    (Φ : latticeSubgroup n h → ClComplex n n) (x : latticeSubgroup n h) : ClComplex n n :=
  fractionalLaplacian h (-σ) (discreteDiracSpatial h Φ) x

theorem fractionalRieszTransform_def {n : ℕ} (h σ : ℝ) (Φ : latticeSubgroup n h → ClComplex n n)
    (x : latticeSubgroup n h) : fractionalRieszTransform h σ Φ x =
      fractionalLaplacian h (-σ) (discreteDiracSpatial h Φ) x := by rfl

@[simp, grind =] theorem fractionalRieszTransform_apply {n : ℕ} (h σ : ℝ)
    (Φ : latticeSubgroup n h → ClComplex n n) (x : latticeSubgroup n h) :
    fractionalRieszTransform h σ Φ x =
      fractionalLaplacian h (-σ) (discreteDiracSpatial h Φ) x := by rfl

/-- Fourier multiplier representation of `fractionalRieszTransform` for $\ell^1$ functions. -/
theorem fractionalRieszTransform_eq_discreteFourierInv {n : ℕ} {h σ : ℝ}
    {Φ : latticeSubgroup n h → ClComplex n n} (hΦ : Summable (fun y ↦ ‖Φ y‖))
    (x : latticeSubgroup n h) : fractionalRieszTransform h σ Φ x = discreteFourierInv h (fun ξ ↦
      ((laplacianSymbol h ξ ^ (-σ) : ℝ) : ℂ) •
        (diracSymbolSpatial h ξ * discreteFourier h Φ ξ)) x := by
  rw [fractionalRieszTransform_def, fractionalLaplacian_apply]
  exact discreteFourierInv_congr_ae
    (.of_forall fun ξ ↦ by rw [discreteFourier_discreteDiracSpatial h hΦ ξ]) x

/-- Left action of $D_h$ on the fractional Riesz transform:
$D_h (-\Delta_h)^{-\sigma} D_h \Phi = (-\Delta_h)^{1 - \sigma} \Phi$ for $\sigma < (n + 1)/2$. -/
theorem discreteDiracSpatial_fractionalRieszTransform {n : ℕ} (hn : 1 ≤ n) {h σ : ℝ}
    (hh : 0 < h) (hσ : σ < (n + 1 : ℝ) / 2) {Φ : latticeSubgroup n h → ClComplex n n}
    (hΦ : Summable (fun y ↦ ‖Φ y‖)) (x : latticeSubgroup n h) :
    discreteDiracSpatial h (fractionalRieszTransform h σ Φ) x =
      fractionalLaplacian h (1 - σ) Φ x := by
  have hg_int := integrableOn_laplacianSymbol_rpow_mul_diracSymbolSpatial hn hh hσ
    (integrableOn_discreteFourier hh.le hΦ).aestronglyMeasurable
    (fun ξ _ ↦ norm_discreteFourier_le hh.le hΦ ξ)
  rw [show fractionalRieszTransform h σ Φ = discreteFourierInv h (fun ξ ↦
        ((laplacianSymbol h ξ ^ (-σ) : ℝ) : ℂ) •
          (diracSymbolSpatial h ξ * discreteFourier h Φ ξ)) from
      funext (fractionalRieszTransform_eq_discreteFourierInv hΦ),
    discreteDiracSpatial_discreteFourierInv hh hg_int x, fractionalLaplacian_apply]
  refine discreteFourierInv_congr_ae ?_ x
  filter_upwards [ae_restrict_mem (measurableSet_brillouinZone n h),
    ae_ne_zero_brillouinZone hn h] with ξ hξ hne
  have hpos := laplacianSymbol_pos_of_mem_brillouinZone_ne_zero hh hξ hne
  rw [mul_smul_comm, ← mul_assoc, diracSymbolSpatial_sq,
    IsScalarTower.algebraMap_apply ℝ ℂ (ClN n), Complex.coe_algebraMap, ← Algebra.smul_def,
    smul_smul, ← Complex.ofReal_mul,
    show laplacianSymbol h ξ ^ (-σ) * laplacianSymbol h ξ = laplacianSymbol h ξ ^ (1 - σ) by
      conv_lhs => rhs; rw [← Real.rpow_one (laplacianSymbol h ξ)]
      rw [← Real.rpow_add hpos, add_comm, ← sub_eq_add_neg]]

/-- Alternative space-fractional semidiscrete Dirac operator ${}_\theta\mathbf{D}_{h,t}^\alpha$
(`LevyLeblond_Preprint.tex:982`). -/
noncomputable def altSpaceFractionalDirac {n : ℕ} (h α θ : ℝ)
    (Ψ : latticeSubgroup n h → ℝ → ClComplex (n + 1) (n + 1)) (x : latticeSubgroup n h)
    (t : ℝ) : ClComplex (n + 1) (n + 1) :=
  fractionalLaplacian h ((α - 1) / 2) (discreteDirac h (fun y ↦ Ψ y t)) x +
    wittF n * fractionalLaplacian h ((1 - α) / 2) (fun y ↦ deriv (fun s ↦ Ψ y s) t) x +
    wittFDag n * (Complex.exp (-Complex.I * θ) •
      fractionalLaplacian h ((α - 1) / 2) (fun y ↦ Ψ y t) x)

theorem altSpaceFractionalDirac_def {n : ℕ} (h α θ : ℝ)
    (Ψ : latticeSubgroup n h → ℝ → ClComplex (n + 1) (n + 1)) (x : latticeSubgroup n h)
    (t : ℝ) : altSpaceFractionalDirac h α θ Ψ x t =
      fractionalLaplacian h ((α - 1) / 2) (discreteDirac h (fun y ↦ Ψ y t)) x +
        wittF n * fractionalLaplacian h ((1 - α) / 2) (fun y ↦ deriv (fun s ↦ Ψ y s) t) x +
        wittFDag n * (Complex.exp (-Complex.I * θ) •
          fractionalLaplacian h ((α - 1) / 2) (fun y ↦ Ψ y t) x) := by rfl

@[simp, grind =] theorem altSpaceFractionalDirac_apply {n : ℕ} (h α θ : ℝ)
    (Ψ : latticeSubgroup n h → ℝ → ClComplex (n + 1) (n + 1)) (x : latticeSubgroup n h)
    (t : ℝ) : altSpaceFractionalDirac h α θ Ψ x t =
      fractionalLaplacian h ((α - 1) / 2) (discreteDirac h (fun y ↦ Ψ y t)) x +
        wittF n * fractionalLaplacian h ((1 - α) / 2) (fun y ↦ deriv (fun s ↦ Ψ y s) t) x +
        wittFDag n * (Complex.exp (-Complex.I * θ) •
          fractionalLaplacian h ((α - 1) / 2) (fun y ↦ Ψ y t) x) := by rfl

/-- Specialization at $\alpha = 1$: ${}_\theta\mathbf{D}_{h,t}^1 = {}_\theta\mathcal{D}_{h,t}$. -/
theorem altSpaceFractionalDirac_one {n : ℕ} {h : ℝ} (hh : 0 < h) (θ : ℝ)
    {Ψ : latticeSubgroup n h → ℝ → ClComplex (n + 1) (n + 1)} {t : ℝ}
    (hΨ : Summable (fun y ↦ ‖Ψ y t‖))
    (hdΨ : Summable (fun y ↦ ‖deriv (fun s ↦ Ψ y s) t‖)) (x : latticeSubgroup n h) :
    altSpaceFractionalDirac h 1 θ Ψ x t = semidiscreteDirac h θ Ψ x t := by
  rw [altSpaceFractionalDirac_def, semidiscreteDirac_def]; simp only [sub_self, zero_div]
  rw [fractionalLaplacian_zero hh (summable_discreteDirac hΨ) x,
    fractionalLaplacian_zero hh hdΨ x, fractionalLaplacian_zero hh hΨ x]

/-- Symbol interrelation for `altSpaceFractionalDirac` (`LevyLeblond_Preprint.tex:1023`). -/
theorem altSpaceFractionalDiracSymbol_eq {n : ℕ} {h : ℝ} (hh : 0 < h) (α θ : ℝ)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ brillouinZone n h) (hne : ξ ≠ 0) (ω : ℂ) :
    ((laplacianSymbol h ξ ^ ((α - 1) / 2) : ℝ) : ℂ) • diracSymbol h ξ +
      wittF n * (((laplacianSymbol h ξ ^ ((1 - α) / 2) : ℝ) : ℂ) • (ω • 1)) +
      wittFDag n * (Complex.exp (-Complex.I * θ) •
        (((laplacianSymbol h ξ ^ ((α - 1) / 2) : ℝ) : ℂ) • 1)) =
    ((laplacianSymbol h ξ ^ ((α - 1) / 2) : ℝ) : ℂ) • (diracSymbol h ξ +
      wittF n * (((laplacianSymbol h ξ ^ (1 - α) : ℝ) : ℂ) • (ω • 1)) +
      wittFDag n * (Complex.exp (-Complex.I * θ) • 1)) := by
  have hexp : laplacianSymbol h ξ ^ ((α - 1) / 2) * laplacianSymbol h ξ ^ (1 - α) =
      laplacianSymbol h ξ ^ ((1 - α) / 2) := by
    rw [← Real.rpow_add (laplacianSymbol_pos_of_mem_brillouinZone_ne_zero hh hξ hne)]; congr 1; ring
  simp only [smul_add, mul_smul_comm, smul_smul, mul_one]; congr 1
  · congr 1; rw [← mul_assoc, ← Complex.ofReal_mul, hexp]
  · rw [mul_comm (Complex.exp (-Complex.I * θ))]

private noncomputable def altSpaceSymbol {n : ℕ} (h α θ : ℝ) (Φ Φ' : Lat n h → ClS n)
    (ξ : Rn n) : ClS n :=
  ((laplacianSymbol h ξ ^ ((α - 1) / 2) : ℝ) : ℂ) • (diracSymbol h ξ * discreteFourier h Φ ξ) +
    wittF n * (((laplacianSymbol h ξ ^ ((1 - α) / 2) : ℝ) : ℂ) • discreteFourier h Φ' ξ) +
    wittFDag n * (Complex.exp (-Complex.I * θ) •
      (((laplacianSymbol h ξ ^ ((α - 1) / 2) : ℝ) : ℂ) • discreteFourier h Φ ξ))

private theorem integrableOn_laplacianSymbol_rpow_smul {n : ℕ} {h σ : ℝ} (hh : 0 < h)
    (hσ : -(n : ℝ) / 2 < σ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : Rn n → E} (hg : IntegrableOn g (brillouinZone n h)) {C : ℝ}
    (hbd : ∀ ξ ∈ brillouinZone n h, ‖g ξ‖ ≤ C) :
    IntegrableOn (fun ξ ↦ ((laplacianSymbol h ξ ^ σ : ℝ) : ℂ) • g ξ) (brillouinZone n h) := by
  refine ((integrableOn_laplacianSymbol_rpow hh hσ).const_mul (max C 0)).mono'
    ((Complex.continuous_ofReal.measurable.comp ((continuous_laplacianSymbol h).measurable.pow_const
      σ)).aestronglyMeasurable.smul hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (measurableSet_brillouinZone n h)] with ξ hξ
  rw [norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (laplacianSymbol_nonneg h ξ) _), mul_comm]
  exact mul_le_mul_of_nonneg_right ((hbd ξ hξ).trans (le_max_left _ _))
    (Real.rpow_nonneg (laplacianSymbol_nonneg h ξ) _)

private theorem altSpace_repr_and_int {n : ℕ} (hn : 1 ≤ n) {h α θ : ℝ} (hh : 0 < h) (hα0 : 0 < α)
    (hα1 : α ≤ 1) {Φ Φ' : Lat n h → ClS n} (hΦ : Summable (fun y ↦ ‖Φ y‖))
    (hΦ' : Summable (fun y ↦ ‖Φ' y‖)) :
    IntegrableOn (altSpaceSymbol h α θ Φ Φ') (brillouinZone n h) ∧
    (∀ y, fractionalLaplacian h ((α - 1) / 2) (discreteDirac h Φ) y +
      wittF n * fractionalLaplacian h ((1 - α) / 2) Φ' y +
      wittFDag n * (Complex.exp (-Complex.I * θ) • fractionalLaplacian h ((α - 1) / 2) Φ y) =
      discreteFourierInv h (altSpaceSymbol h α θ Φ Φ') y) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hri {σ : ℝ} (hσ : -(n : ℝ) / 2 < σ) {f : Lat n h → ClS n} (hf : Summable (fun y ↦ ‖f y‖)) :=
    integrableOn_laplacianSymbol_rpow_smul hh hσ (integrableOn_discreteFourier hh.le hf)
      fun ξ _ ↦ norm_discreteFourier_le hh.le hf ξ
  have hiA : IntegrableOn (fun ξ ↦ ((laplacianSymbol h ξ ^ ((α - 1) / 2) : ℝ) : ℂ) •
      (diracSymbol h ξ * discreteFourier h Φ ξ)) (brillouinZone n h) :=
    (hri (σ := (α - 1) / 2) (by linarith) (summable_discreteDirac hΦ)).congr
      (.of_forall fun ξ ↦ by dsimp only; rw [discreteFourier_discreteDirac h hΦ ξ])
  have hiB0 := hri (σ := (1 - α) / 2) (by linarith) hΦ'
  have hiC1 : IntegrableOn (fun ξ ↦ Complex.exp (-Complex.I * θ) •
      (((laplacianSymbol h ξ ^ ((α - 1) / 2) : ℝ) : ℂ) • discreteFourier h Φ ξ))
      (brillouinZone n h) :=
    (hri (σ := (α - 1) / 2) (by linarith) hΦ).smul (Complex.exp (-Complex.I * θ))
  have hiB := integrableOn_clMulLeft h (wittF n) hiB0
  have hiC := integrableOn_clMulLeft h (wittFDag n) hiC1
  have hiAB : IntegrableOn (fun ξ ↦
      ((laplacianSymbol h ξ ^ ((α - 1) / 2) : ℝ) : ℂ) • (diracSymbol h ξ * discreteFourier h Φ ξ) +
      wittF n * (((laplacianSymbol h ξ ^ ((1 - α) / 2) : ℝ) : ℂ) • discreteFourier h Φ' ξ))
      (brillouinZone n h) := hiA.add hiB
  refine ⟨hiAB.add hiC, fun y ↦ ?_⟩
  rw [fractionalLaplacian_apply, fractionalLaplacian_apply, fractionalLaplacian_apply,
    discreteFourierInv_congr_ae (.of_forall fun ξ ↦ by rw [discreteFourier_discreteDirac h hΦ ξ]) y,
    discreteFourierInv_clMulLeft h (wittF n) hiB0 y, ← discreteFourierInv_smul,
    discreteFourierInv_clMulLeft h (wittFDag n) hiC1 y,
    ← discreteFourierInv_add h hiA hiB y, ← discreteFourierInv_add h hiAB hiC y]; rfl

/-- Operator interrelation ${}_\theta\mathbf{D}_{h,t}^\alpha =
(-\Delta_h)^{(\alpha-1)/2} {}_\theta\mathcal{D}_{h,t}^\alpha$
(`LevyLeblond_Preprint.tex:1023`). -/
theorem altSpaceFractionalDirac_eq_fractionalLaplacian {n : ℕ} (hn : 1 ≤ n) {h α θ : ℝ}
    (hh : 0 < h) (hα0 : 0 < α) (hα1 : α ≤ 1)
    {Ψ : latticeSubgroup n h → ℝ → ClComplex (n + 1) (n + 1)} {t : ℝ}
    (hΨ : Summable (fun y ↦ ‖Ψ y t‖)) (hdΨ : Summable (fun y ↦ ‖deriv (fun s ↦ Ψ y s) t‖))
    (hfl : Summable (fun y ↦ ‖fractionalLaplacian h (1 - α) (fun z ↦ deriv (fun s ↦ Ψ z s) t) y‖))
    (x : latticeSubgroup n h) :
    altSpaceFractionalDirac h α θ Ψ x t =
      fractionalLaplacian h ((α - 1) / 2) (fun y ↦
        discreteDirac h (fun z ↦ Ψ z t) y +
          wittF n * fractionalLaplacian h (1 - α) (fun z ↦ deriv (fun s ↦ Ψ z s) t) y +
          wittFDag n * (Complex.exp (-Complex.I * θ) • Ψ y t)) x := by
  have hmul_sum (a : ClS n) {Φ : Lat n h → ClS n} (hΦ : Summable (fun y ↦ ‖Φ y‖)) :
      Summable (fun y ↦ ‖a * Φ y‖) := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun _ ↦ by rw [← clMulLeftCLM_apply]; exact (clMulLeftCLM a).le_opNorm _) (hΦ.mul_left _)
  have hsmul_sum : Summable (fun y ↦ ‖Complex.exp (-Complex.I * θ) • Ψ y t‖) :=
    hΨ.congr fun y ↦ by rw [norm_smul, norm_cexp_mul_ofReal (by simp), one_mul]
  have hF_add {Φ₁ Φ₂ : Lat n h → ClS n} (h₁ : Summable (fun y ↦ ‖Φ₁ y‖))
      (h₂ : Summable (fun y ↦ ‖Φ₂ y‖)) (ξ : Rn n) (hξ : ξ ∈ brillouinZone n h) :
      discreteFourier h (fun y ↦ Φ₁ y + Φ₂ y) ξ =
        discreteFourier h Φ₁ ξ + discreteFourier h Φ₂ ξ := by
    simp only [discreteFourier_of_mem _ hξ, discreteFourierPeriodic_def, smul_add]
    rw [(summable_exp_inner_smul_of_summable_norm h₁ ξ).tsum_add
      (summable_exp_inner_smul_of_summable_norm h₂ ξ), smul_add]
  have hF_mul (a : ClS n) {Φ : Lat n h → ClS n} (hΦ : Summable (fun y ↦ ‖Φ y‖)) (ξ : Rn n) :
      discreteFourier h (fun y ↦ a * Φ y) ξ = a * discreteFourier h Φ ξ := by
    simpa only [clMulLeftCLM_apply] using (ContinuousLinearMap.comp_discreteFourier
      (clMulLeftCLM a) h Φ ξ (summable_exp_inner_smul_of_summable_norm hΦ ξ)).symm
  rw [altSpaceFractionalDirac_def, (altSpace_repr_and_int hn hh hα0 hα1 hΨ hdΨ).2 x,
    fractionalLaplacian_apply]
  refine discreteFourierInv_congr_ae ?_ x
  filter_upwards [ae_restrict_mem (measurableSet_brillouinZone n h),
    ae_ne_zero_brillouinZone hn h] with ξ hξ hne
  have hexp : laplacianSymbol h ξ ^ ((α - 1) / 2) * laplacianSymbol h ξ ^ (1 - α) =
      laplacianSymbol h ξ ^ ((1 - α) / 2) := by
    rw [← Real.rpow_add (laplacianSymbol_pos_of_mem_brillouinZone_ne_zero hh hξ hne)]; congr 1; ring
  have hF_smul : discreteFourier h (fun y ↦ Complex.exp (-Complex.I * θ) • Ψ y t) ξ =
      Complex.exp (-Complex.I * θ) • discreteFourier h (fun y ↦ Ψ y t) ξ := by
    simpa using (ContinuousLinearMap.comp_discreteFourier
      (Complex.exp (-Complex.I * θ) • ContinuousLinearMap.id ℂ (ClS n)) h (fun y ↦ Ψ y t) ξ
      (summable_exp_inner_smul_of_summable_norm hΨ ξ)).symm
  dsimp [altSpaceSymbol]
  rw [hF_add (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_add_le _ _)
      ((summable_discreteDirac hΨ).add (hmul_sum _ hfl))) (hmul_sum _ hsmul_sum) ξ hξ,
    hF_add (summable_discreteDirac hΨ) (hmul_sum _ hfl) ξ hξ, discreteFourier_discreteDirac h hΨ,
    hF_mul (wittF n) hfl, discreteFourier_fractionalLaplacian hh (sub_nonneg.mpr hα1) hdΨ,
    hF_mul (wittFDag n) hsmul_sum, hF_smul,
    smul_add, smul_add, ← mul_smul_comm _ (wittF n), ← mul_smul_comm _ (wittFDag n)]
  congr 1; · congr 1; congr 1; rw [← hexp, ← smul_smul]; congr 1
  · congr 1; rw [smul_comm]

/-- Algebraic Clifford symbol square factorization:
$M(\xi)^2 = (d_h(\xi)^2)^\alpha + e^{-i\theta}\omega$ (`LevyLeblond_Preprint.tex:1027`). -/
theorem altSpaceFractionalDirac_symbol_sq {n : ℕ} {h : ℝ} (hh : 0 < h) (α θ : ℝ)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ brillouinZone n h) (hne : ξ ≠ 0) (ω : ℂ) :
    let M : ClComplex (n + 1) (n + 1) :=
      ((laplacianSymbol h ξ ^ ((α - 1) / 2) : ℝ) : ℂ) • diracSymbol h ξ +
      wittF n * (((laplacianSymbol h ξ ^ ((1 - α) / 2) : ℝ) : ℂ) • (ω • 1)) +
      wittFDag n * (Complex.exp (-Complex.I * θ) •
        (((laplacianSymbol h ξ ^ ((α - 1) / 2) : ℝ) : ℂ) • 1))
    M * M = ((laplacianSymbol h ξ ^ α : ℝ) : ℂ) • 1 +
      (Complex.exp (-Complex.I * θ) * ω) • 1 := by
  intro M; have hpos := laplacianSymbol_pos_of_mem_brillouinZone_ne_zero hh hξ hne
  let a : ℂ := ((laplacianSymbol h ξ ^ ((α - 1) / 2) : ℝ) : ℂ)
  let b : ℂ := ((laplacianSymbol h ξ ^ ((1 - α) / 2) : ℝ) : ℂ) * ω
  let c : ℂ := Complex.exp (-Complex.I * θ) * a
  rw [show M = a • diracSymbol h ξ + b • wittF n + c • wittFDag n by
    dsimp only [M, a, b, c]; simp only [mul_smul_comm, mul_one, smul_smul]]
  have hsq : (a • diracSymbol h ξ + b • wittF n + c • wittFDag n) *
      (a • diracSymbol h ξ + b • wittF n + c • wittFDag n) =
      (a * a) • (diracSymbol h ξ * diracSymbol h ξ) +
      (b * c) • (wittF n * wittFDag n + wittFDag n * wittF n) +
      (a * b) • (diracSymbol h ξ * wittF n + wittF n * diracSymbol h ξ) +
      (a * c) • (diracSymbol h ξ * wittFDag n + wittFDag n * diracSymbol h ξ) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, wittF_sq, wittFDag_sq,
      smul_zero, add_zero, smul_add]; rw [mul_comm b a, mul_comm c a, mul_comm c b]; abel
  rw [hsq, diracSymbol_mul_wittF_add, diracSymbol_mul_wittFDag_add, wittF_mul_wittFDag_add,
    diracSymbol_sq, IsScalarTower.algebraMap_apply ℝ ℂ (ClS n), Complex.coe_algebraMap,
    Algebra.algebraMap_eq_smul_one, smul_zero, smul_zero, add_zero, add_zero, smul_smul]
  congr 1
  · congr 1; dsimp [a]; rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.rpow_add hpos]
    congr 1; conv_lhs => rhs; rw [← Real.rpow_one (laplacianSymbol h ξ)]
    rw [← Real.rpow_add hpos]; congr 1; ring
  · congr 1; dsimp [a, b, c]
    have hprod : ((laplacianSymbol h ξ ^ ((1 - α) / 2) : ℝ) : ℂ) *
        ((laplacianSymbol h ξ ^ ((α - 1) / 2) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add hpos,
        show (1 - α) / 2 + (α - 1) / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one]
    calc _ = (Complex.exp (-Complex.I * θ) * ω) *
        (((laplacianSymbol h ξ ^ ((1 - α) / 2) : ℝ) : ℂ) *
          ((laplacianSymbol h ξ ^ ((α - 1) / 2) : ℝ) : ℂ)) := by ring
      _ = _ := by rw [hprod, mul_one]

private theorem hasDerivAt_csmul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] (c : ℂ) {f : ℝ → E} {f' : E} {t : ℝ}
    (hf : HasDerivAt f f' t) : HasDerivAt (fun s ↦ c • f s) (c • f') t := by
  simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars', smul_apply,
    ContinuousLinearMap.id_apply] using
    ((c • ContinuousLinearMap.id ℂ E).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hf

private theorem hasDerivAt_clMulLeft {p q : ℕ} (a : ClComplex p q) {f : ℝ → ClComplex p q}
    {f' : ClComplex p q} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ a * f s) (a * f') t := by
  simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars', clMulLeftCLM_apply] using
    ((clMulLeftCLM a).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hf

private theorem hasDerivAt_fractionalLaplacian {n : ℕ} {h σ : ℝ} (hh : 0 < h)
    (hσ : -(n : ℝ) / 2 < σ) {Φ : Lat n h → ℝ → ClS n}
    (hdiff : ∀ z s, HasDerivAt (Φ z) (deriv (Φ z) s) s) {u : Lat n h → ℝ} (hu : Summable u)
    (hbd : ∀ z s, ‖deriv (Φ z) s‖ ≤ u z) (hsum : ∀ s, Summable (fun z ↦ ‖Φ z s‖)) (y : Lat n h)
    (t : ℝ) : HasDerivAt (fun s ↦ fractionalLaplacian h σ (fun z ↦ Φ z s) y)
      (fractionalLaplacian h σ (fun z ↦ deriv (Φ z) t) y) t := by
  let μQ := Measure.restrict volume (brillouinZone n h)
  let c : ℂ := ((h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ)
  have hF_deriv (ξ : Rn n) (s : ℝ) : HasDerivAt (fun τ ↦ discreteFourier h (fun z ↦ Φ z τ) ξ)
      (discreteFourier h (fun z ↦ deriv (Φ z) s) ξ) s := by
    by_cases hξ : ξ ∈ brillouinZone n h
    · rw [show (fun τ ↦ discreteFourier h (fun z ↦ Φ z τ) ξ) = fun τ ↦ c • ∑' z : Lat n h,
            Complex.exp (Complex.I * (@inner ℝ (Rn n) _ (z : Rn n) ξ : ℂ)) • Φ z τ from
          funext fun τ ↦ by rw [discreteFourier_of_mem _ hξ, discreteFourierPeriodic_def],
        discreteFourier_of_mem _ hξ, discreteFourierPeriodic_def]
      exact hasDerivAt_csmul c <| hasDerivAt_tsum (𝕜 := ℝ) hu
        (fun z τ ↦ hasDerivAt_csmul _ (hdiff z τ))
        (fun z τ ↦ by rw [norm_smul, norm_cexp_mul_ofReal Complex.I_re, one_mul]; exact hbd z τ)
        (summable_exp_inner_smul_of_summable_norm (hsum s) ξ) s
    · simp [discreteFourier_of_notMem, hξ, hasDerivAt_const]
  let w : Rn n → ℂ := fun ξ ↦ Complex.exp (-Complex.I * (@inner ℝ (Rn n) _ (y : Rn n) ξ : ℂ)) *
    ((laplacianSymbol h ξ ^ σ : ℝ) : ℂ)
  have hw_norm (ξ : Rn n) : ‖w ξ‖ = laplacianSymbol h ξ ^ σ := by
    dsimp [w]; rw [norm_mul, norm_cexp_mul_ofReal (by simp), one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (laplacianSymbol_nonneg h ξ) σ)]
  have hw_meas : AEStronglyMeasurable w μQ :=
    ((continuous_cexp_phase (y : Rn n) (-Complex.I)).measurable.mul
      (Complex.continuous_ofReal.measurable.comp
        ((continuous_laplacianSymbol h).measurable.pow_const σ))).aestronglyMeasurable
  have hbd_s (s : ℝ) := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun z ↦ hbd z s) hu
  let M : ℝ := (h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2)) * ∑' z : Lat n h, u z
  have hI := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μQ)
    (F := fun s ξ ↦ w ξ • discreteFourier h (fun z ↦ Φ z s) ξ)
    (F' := fun s ξ ↦ w ξ • discreteFourier h (fun z ↦ deriv (Φ z) s) ξ)
    (bound := fun ξ ↦ M * laplacianSymbol h ξ ^ σ) Filter.univ_mem
    (.of_forall fun s ↦ hw_meas.smul
      (integrableOn_discreteFourier hh.le (hsum s)).aestronglyMeasurable)
    (((integrableOn_laplacianSymbol_rpow hh hσ).const_mul
      ((h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2)) * ∑' z, ‖Φ z t‖)).mono'
      (hw_meas.smul (integrableOn_discreteFourier hh.le (hsum t)).aestronglyMeasurable)
      (.of_forall fun ξ ↦ by
        rw [norm_smul, hw_norm, mul_comm]
        exact mul_le_mul_of_nonneg_right (norm_discreteFourier_le hh.le (hsum t) ξ)
          (Real.rpow_nonneg (laplacianSymbol_nonneg h ξ) _)))
    (hw_meas.smul (integrableOn_discreteFourier hh.le (hbd_s t)).aestronglyMeasurable)
    (.of_forall fun ξ s _ ↦ by
      rw [norm_smul, hw_norm, mul_comm]
      exact mul_le_mul_of_nonneg_right ((norm_discreteFourier_le hh.le (hbd_s s) ξ).trans
        (mul_le_mul_of_nonneg_left ((hbd_s s).tsum_le_tsum (fun z ↦ hbd z s) hu) (by positivity)))
        (Real.rpow_nonneg (laplacianSymbol_nonneg h ξ) σ))
    ((integrableOn_laplacianSymbol_rpow hh hσ).const_mul M)
    (.of_forall fun ξ s _ ↦ hasDerivAt_csmul (w ξ) (hF_deriv ξ s))).2
  simpa only [fractionalLaplacian_apply, discreteFourierInv_def, w, smul_smul] using
    hasDerivAt_csmul (((2 * Real.pi) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) hI

private theorem discreteFourier_altSpace_ae {n : ℕ} (hn : 1 ≤ n) {h α θ : ℝ} (hh : 0 < h)
    (hα0 : 0 < α) (hα1 : α ≤ 1) {Φ Φ' : Lat n h → ClS n} (hΦ : Summable (fun y ↦ ‖Φ y‖))
    (hΦ' : Summable (fun y ↦ ‖Φ' y‖))
    (hD : Summable (fun y ↦ ‖discreteFourierInv h (altSpaceSymbol h α θ Φ Φ') y‖)) :
    discreteFourier h (discreteFourierInv h (altSpaceSymbol h α θ Φ Φ'))
      =ᵐ[Measure.restrict volume (brillouinZone n h)] altSpaceSymbol h α θ Φ Φ' := by
  let C (f : Lat n h → ClS n) : ℝ := (h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2)) * ∑' y, ‖f y‖
  have hterm {σ : ℝ} (hσ : 0 ≤ 1 + σ) {f : Lat n h → ClS n} (hf : Summable (fun y ↦ ‖f y‖))
      (ξ : Rn n) : ‖(laplacianSymbol h ξ : ℂ) • (((laplacianSymbol h ξ ^ σ : ℝ) : ℂ) •
        discreteFourier h f ξ)‖ ≤ (4 * (n : ℝ) / h ^ 2) ^ (1 + σ) * C f := by
    rw [smul_smul, ← Complex.ofReal_mul, norm_smul, Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg (laplacianSymbol_nonneg h ξ) (Real.rpow_nonneg (laplacianSymbol_nonneg h ξ) _))]
    refine mul_le_mul ?_ (norm_discreteFourier_le hh.le hf ξ) (norm_nonneg _) (by positivity)
    by_cases h0 : laplacianSymbol h ξ = 0
    · rw [h0, zero_mul]; positivity
    · have hp : 0 < laplacianSymbol h ξ := lt_of_le_of_ne (laplacianSymbol_nonneg h ξ) (Ne.symm h0)
      rw [show laplacianSymbol h ξ * laplacianSymbol h ξ ^ σ = laplacianSymbol h ξ ^ (1 + σ) by
        conv_lhs => lhs; rw [← Real.rpow_one (laplacianSymbol h ξ)]
        rw [← Real.rpow_add hp]]
      exact Real.rpow_le_rpow hp.le (laplacianSymbol_le h ξ) hσ
  refine discreteFourier_discreteFourierInv_ae_clS hn hh
    (altSpace_repr_and_int hn hh hα0 hα1 hΦ hΦ').1 hD
    (B := (4 * (n : ℝ) / h ^ 2) ^ (1 + (α - 1) / 2) * C (discreteDirac h Φ) +
      ‖clMulLeftCLM (wittF n)‖ * ((4 * (n : ℝ) / h ^ 2) ^ (1 + (1 - α) / 2) * C Φ') +
      ‖clMulLeftCLM (wittFDag n)‖ * ((4 * (n : ℝ) / h ^ 2) ^ (1 + (α - 1) / 2) * C Φ))
    fun ξ _ ↦ ?_
  dsimp [altSpaceSymbol]; rw [smul_add, smul_add]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [← discreteFourier_discreteDirac h hΦ ξ]
    exact hterm (by linarith) (summable_discreteDirac hΦ) ξ
  · rw [← mul_smul_comm, ← clMulLeftCLM_apply]
    exact ((clMulLeftCLM (wittF n)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hterm (by linarith) hΦ' ξ) (norm_nonneg _))
  · rw [← mul_smul_comm, smul_comm _ (Complex.exp _), ← clMulLeftCLM_apply]
    refine ((clMulLeftCLM (wittFDag n)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [norm_smul, norm_cexp_mul_ofReal (by simp), one_mul]; exact hterm (by linarith) hΦ ξ

/-- Operator-level square factorization $({}_\theta\mathbf{D}_{h,t}^\alpha)^2 \Psi =
e^{-i\theta}\partial_t \Psi + (-\Delta_h)^\alpha \Psi$ (`LevyLeblond_Preprint.tex:1027`). -/
theorem altSpaceFractionalDirac_sq {n : ℕ} (hn : 1 ≤ n) {h α θ : ℝ} (hh : 0 < h) (hα0 : 0 < α)
    (hα1 : α ≤ 1) {Ψ : latticeSubgroup n h → ℝ → ClComplex (n + 1) (n + 1)} {t : ℝ}
    (hΨ_sum : ∀ s, Summable (fun y ↦ ‖Ψ y s‖))
    (hΨ_diff : ∀ y s, HasDerivAt (Ψ y) (deriv (Ψ y) s) s)
    (hdΨ_diff : ∀ y s, HasDerivAt (fun τ ↦ deriv (Ψ y) τ) (deriv (deriv (Ψ y)) s) s)
    {u₁ u₂ : latticeSubgroup n h → ℝ} (hu₁ : Summable u₁) (hu₂ : Summable u₂)
    (hbd₁ : ∀ y s, ‖deriv (Ψ y) s‖ ≤ u₁ y) (hbd₂ : ∀ y s, ‖deriv (deriv (Ψ y)) s‖ ≤ u₂ y)
    (hDΨ_sum : Summable (fun y ↦ ‖altSpaceFractionalDirac h α θ Ψ y t‖))
    (hdDΨ_sum : Summable (fun y ↦ ‖altSpaceFractionalDirac h α θ (fun z s ↦ deriv (Ψ z) s) y t‖))
    (x : latticeSubgroup n h) :
    altSpaceFractionalDirac h α θ (altSpaceFractionalDirac h α θ Ψ) x t =
      Complex.exp (-Complex.I * θ) • deriv (Ψ x) t +
        fractionalLaplacian h α (fun y ↦ Ψ y t) x := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  let σ₁ := (α - 1) / 2; let σ₂ := (1 - α) / 2
  let dΨ : Lat n h → ℝ → ClS n := fun y s ↦ deriv (Ψ y) s
  let d2Ψ : Lat n h → ℝ → ClS n := fun y s ↦ deriv (dΨ y) s
  have hdΨ_sum (s : ℝ) := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun y ↦ hbd₁ y s) hu₁
  have hd2Ψ_sum (s : ℝ) := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun y ↦ hbd₂ y s) hu₂
  let S := Real.sqrt (2 ^ (n + 1 + (n + 1))) * ‖(2 * h : ℂ)⁻¹‖
  let v₁ : Lat n h → ℝ := fun z ↦ S *
    ∑ j : Fin n, (2 * u₁ z + 2 * u₁ (z + latticeStep n h j) + 2 * u₁ (z - latticeStep n h j))
  have hv₁ : Summable v₁ := Summable.mul_left _ <| summable_sum fun j _ ↦
    ((hu₁.mul_left 2).add ((hu₁.comp_injective (add_left_injective _)).mul_left 2)).add
      ((hu₁.comp_injective (fun _ _ h ↦ sub_left_inj.mp h)).mul_left 2)
  have hDirac_diff (z : Lat n h) (s : ℝ) : HasDerivAt (fun τ ↦ discreteDirac h (fun w ↦ Ψ w τ) z)
      (discreteDirac h (fun w ↦ dΨ w s) z) s := by
    simp_rw [discreteDirac_def]
    exact (HasDerivAt.fun_sum fun j _ ↦ hasDerivAt_clMulLeft _ <| hasDerivAt_csmul _ <|
      (hΨ_diff _ s).sub (hΨ_diff _ s)).add
      (HasDerivAt.fun_sum fun j _ ↦ hasDerivAt_clMulLeft _ <| hasDerivAt_csmul _ <|
        ((hasDerivAt_csmul (2 : ℂ) (hΨ_diff z s)).sub (hΨ_diff _ s)).sub (hΨ_diff _ s))
  have hDirac_bd (z : Lat n h) (s : ℝ) : ‖discreteDirac h (fun w ↦ dΨ w s) z‖ ≤ v₁ z := by
    rw [discreteDirac_def, ← Finset.sum_add_distrib]
    have hml (a : ClS n) (ha : ‖a‖ = 1) (w : ClS n) : ‖a * ((2 * h : ℂ)⁻¹ • w)‖ ≤ S * ‖w‖ :=
      (norm_mul_le _ _).trans_eq (by rw [ha, mul_one, norm_smul, mul_assoc])
    dsimp [v₁]; rw [Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have h1 := (hml (embedSpatial n (eSpatialNeg n j)) (by rw [embedSpatial_eSpatialNeg, norm_eGen])
      (dΨ (z + latticeStep n h j) s - dΨ (z - latticeStep n h j) s)).trans <|
      mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hbd₁ _ s) (hbd₁ _ s)))
        (by positivity)
    have h2 : ‖embedSpatial n (eSpatialPos n j) * ((2 * h : ℂ)⁻¹ •
        ((2 : ℂ) • dΨ z s - dΨ (z + latticeStep n h j) s - dΨ (z - latticeStep n h j) s))‖ ≤
        S * (2 * u₁ z + u₁ (z + latticeStep n h j) + u₁ (z - latticeStep n h j)) :=
      (hml (embedSpatial n (eSpatialPos n j)) (by rw [embedSpatial_eSpatialPos, norm_eGen]) _).trans
        <| mul_le_mul_of_nonneg_left (by
          have h2f : ‖(2 : ℂ) • dΨ z s‖ ≤ 2 * u₁ z := by
            rw [norm_smul, Complex.norm_ofNat]
            exact mul_le_mul_of_nonneg_left (hbd₁ z s) (by positivity)
          linarith [norm_sub_le ((2 : ℂ) • dΨ z s - dΨ (z + latticeStep n h j) s)
            (dΨ (z - latticeStep n h j) s), norm_sub_le ((2 : ℂ) • dΨ z s)
            (dΨ (z + latticeStep n h j) s), hbd₁ (z + latticeStep n h j) s,
            hbd₁ (z - latticeStep n h j) s]) (by positivity)
    exact (norm_add_le _ _).trans (by linarith)
  have hderiv_alt (y : Lat n h) : deriv (fun s ↦ altSpaceFractionalDirac h α θ Ψ y s) t =
      altSpaceFractionalDirac h α θ dΨ y t := by
    have ht1 : HasDerivAt (fun s ↦ fractionalLaplacian h σ₁ (discreteDirac h (fun w ↦ Ψ w s)) y)
        (fractionalLaplacian h σ₁ (discreteDirac h (fun w ↦ dΨ w t)) y) t := by
      simpa only [fun z ↦ (hDirac_diff z t).deriv] using hasDerivAt_fractionalLaplacian hh
        (by dsimp [σ₁]; linarith) (Φ := fun z s ↦ discreteDirac h (fun w ↦ Ψ w s) z)
        (fun z s ↦ by rw [(hDirac_diff z s).deriv]; exact hDirac_diff z s) hv₁
        (fun z s ↦ by rw [(hDirac_diff z s).deriv]; exact hDirac_bd z s)
        (fun s ↦ summable_discreteDirac (hΨ_sum s)) y t
    exact ((ht1.add (hasDerivAt_clMulLeft (wittF n) <| hasDerivAt_fractionalLaplacian hh
      (by linarith) hdΨ_diff hu₂ hbd₂ hdΨ_sum y t)).add
      (hasDerivAt_clMulLeft (wittFDag n) <| hasDerivAt_csmul (Complex.exp (-Complex.I * θ)) <|
        hasDerivAt_fractionalLaplacian hh (by linarith) hΨ_diff hu₁ hbd₁ hΨ_sum y t)).deriv
  have heq (F : Lat n h → ℝ → ClS n) (hF : Summable fun y ↦ ‖F y t‖)
      (hdF : Summable fun y ↦ ‖deriv (F y) t‖) : (fun y ↦ altSpaceFractionalDirac h α θ F y t) =
      discreteFourierInv h (altSpaceSymbol h α θ (fun y ↦ F y t) (fun y ↦ deriv (F y) t)) :=
    funext fun y ↦ (altSpaceFractionalDirac_def h α θ F y t).trans
      ((altSpace_repr_and_int hn hh hα0 hα1 hF hdF).2 y)
  have heq1 := heq Ψ (hΨ_sum t) (hdΨ_sum t); have heq2 := heq dΨ (hdΨ_sum t) (hd2Ψ_sum t)
  have hF1_ae := discreteFourier_altSpace_ae hn hh hα0 hα1 (hΨ_sum t) (hdΨ_sum t)
    (hDΨ_sum.congr fun y ↦ by rw [congrFun heq1 y])
  have hF2_ae := discreteFourier_altSpace_ae hn hh hα0 hα1 (hdΨ_sum t) (hd2Ψ_sum t)
    (hdDΨ_sum.congr fun y ↦ by rw [congrFun heq2 y])
  rw [altSpaceFractionalDirac_def]; simp_rw [hderiv_alt]
  rw [(altSpace_repr_and_int hn hh hα0 hα1 hDΨ_sum hdDΨ_sum).2 x]
  have hcongr : discreteFourierInv h (altSpaceSymbol h α θ
      (fun y ↦ altSpaceFractionalDirac h α θ Ψ y t)
      (fun y ↦ altSpaceFractionalDirac h α θ dΨ y t)) x =
      discreteFourierInv h (fun ξ ↦
        Complex.exp (-Complex.I * θ) • discreteFourier h (fun y ↦ dΨ y t) ξ +
        ((laplacianSymbol h ξ ^ α : ℝ) : ℂ) • discreteFourier h (fun y ↦ Ψ y t) ξ) x := by
    refine discreteFourierInv_congr_ae ?_ x
    filter_upwards [ae_restrict_mem (measurableSet_brillouinZone n h),
      ae_ne_zero_brillouinZone hn h, hF1_ae, hF2_ae] with ξ hξ hne hF1 hF2
    have hpos := laplacianSymbol_pos_of_mem_brillouinZone_ne_zero hh hξ hne
    dsimp [altSpaceSymbol]; rw [heq1, heq2, hF1, hF2]
    let e : ℂ := Complex.exp (-Complex.I * θ)
    let a : ℂ := ((laplacianSymbol h ξ ^ σ₁ : ℝ) : ℂ)
    let b : ℂ := ((laplacianSymbol h ξ ^ σ₂ : ℝ) : ℂ)
    let D := diracSymbol h ξ; let F0 := discreteFourier h (fun y ↦ Ψ y t) ξ
    let F1 := discreteFourier h (fun y ↦ dΨ y t) ξ; let F2 := discreteFourier h (fun y ↦ d2Ψ y t) ξ
    have hab : a * b = 1 := by
      dsimp [a, b, σ₁, σ₂]; rw [← Complex.ofReal_mul, ← Real.rpow_add hpos,
        show (α - 1) / 2 + (1 - α) / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one]
    have hba : b * a = 1 := by rw [mul_comm, hab]
    have haa : (a * a) • (D * D * F0) = ((laplacianSymbol h ξ ^ α : ℝ) : ℂ) • F0 := by
      rw [show D * D * F0 = (laplacianSymbol h ξ : ℂ) • F0 by
          dsimp [D]; rw [diracSymbol_sq, IsScalarTower.algebraMap_apply ℝ ℂ (ClS n),
            Complex.coe_algebraMap, ← Algebra.smul_def]; exact (clComplex_real_smul _ _).symm,
        smul_smul]; congr 1; dsimp [a, σ₁]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.rpow_add hpos]
      congr 1; conv_lhs => rhs; rw [← Real.rpow_one (laplacianSymbol h ξ)]
      rw [← Real.rpow_add hpos]; congr 1; ring
    change a • (D * (a • (D * F0) + wittF n * (b • F1) + wittFDag n * (e • (a • F0)))) +
      wittF n * (b • (a • (D * F1) + wittF n * (b • F2) + wittFDag n * (e • (a • F1)))) +
      wittFDag n * (e • (a • (a • (D * F0) + wittF n * (b • F1) + wittFDag n * (e • (a • F0))))) =
      e • F1 + ((laplacianSymbol h ξ ^ α : ℝ) : ℂ) • F0
    simp only [mul_add, smul_add, mul_smul_comm, smul_smul, ← mul_assoc, wittF_sq, wittFDag_sq,
      zero_mul, smul_zero, add_zero, hab, hba, one_smul]
    calc _ = ((b * e * a) • (wittF n * wittFDag n * F1) + e • (wittFDag n * wittF n * F1)) +
          (a * a) • (D * D * F0) + (D * wittF n * F1 + wittF n * D * F1) +
          ((a * e * a) • (D * wittFDag n * F0) + (e * a * a) • (wittFDag n * D * F0)) := by abel
      _ = _ := by
        rw [show b * e * a = e * (b * a) by ring, hba, mul_one, ← smul_add, ← add_mul,
          wittF_mul_wittFDag_add, one_mul, haa, ← add_mul, diracSymbol_mul_wittF_add, zero_mul,
          add_zero, show a * e * a = e * a * a by ring, ← smul_add, ← add_mul,
          diracSymbol_mul_wittFDag_add, zero_mul, smul_zero, add_zero]
  have hi_left : IntegrableOn (fun ξ ↦ Complex.exp (-Complex.I * θ) •
      discreteFourier h (fun y ↦ dΨ y t) ξ) (brillouinZone n h) :=
    (integrableOn_discreteFourier hh.le (hdΨ_sum t)).smul (Complex.exp (-Complex.I * θ))
  rw [hcongr, discreteFourierInv_add h hi_left
    (integrableOn_laplacianSymbol_rpow_smul hh (by linarith : -(n : ℝ) / 2 < α)
      (integrableOn_discreteFourier hh.le (hΨ_sum t))
      fun ξ _ ↦ norm_discreteFourier_le hh.le (hΨ_sum t) ξ) x,
    discreteFourierInv_smul, discreteFourierInv_discreteFourier_l1 hh (hdΨ_sum t) x,
    fractionalLaplacian_apply]

end Papers.arxiv_2105_00355
