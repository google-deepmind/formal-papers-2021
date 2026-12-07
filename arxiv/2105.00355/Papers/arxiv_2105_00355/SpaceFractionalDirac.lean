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

public import Papers.arxiv_2105_00355.SchwartzFourier
public import Papers.arxiv_2105_00355.TimeFractionalSystem
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Space-Fractional Semidiscrete Dirac Operator, Lemma 3.1, Theorem 3.2, and Erratum 3

Section 3.2 of Nelson Faustino, *On fractional semidiscrete Dirac operators of Lévy-Leblond type*
(`arXiv:2105.00355v2`), under standard Lean axioms (`LevyLeblond_Preprint.tex:503-675`):
* Fractional Laplacian API, $L_2(Q_h)$ multiplier identity, and Bochner heat-semigroup formula.
* Space-fractional Dirac operator ${}_\theta\mathcal{D}_{h,t}^\alpha$, square factorizations,
  Witt decomposition, and Lemma 3.1 (`555-584`, repaired at $\alpha = 1$).
* Coupled parabolic-Dirac equivalence Theorem 3.2 and Remark 3.2 (`590-674`).
* Erratum 3 counterexamples (`542, 551, 572`): $(d_h(\xi)^2)^\sigma \notin C^2$
  ($0 < \sigma < 1$), $(-\Delta_h)^\sigma$ does not preserve $\mathcal{S}$, and $\alpha = 1$
  Lemma 3.1 lacks $\partial_t$ on $\mathfrak{f}^\dagger e^{-i\theta}\Psi$.
-/

public section
open scoped ComplexConjugate Topology ENNReal NNReal ContDiff
namespace Papers.arxiv_2105_00355

open MeasureTheory Filter Set

private abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev ClN (n : ℕ) := ClComplex n n
private abbrev ClS (n : ℕ) := ClComplex (n + 1) (n + 1)
private abbrev Lat (n : ℕ) (h : ℝ) := latticeSubgroup n h
private noncomputable abbrev fPhase {n : ℕ} {h : ℝ} (x : Lat n h) (ξ : Rn n) : ℂ :=
  Complex.exp (Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ))
private noncomputable abbrev invPhase {n : ℕ} {h : ℝ} (x : Lat n h) (ξ : Rn n) : ℂ :=
  Complex.exp (-Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ))

/-! ### 1. Fractional Laplacian API, $L_2$ Multiplier, and Bochner Heat Representation -/

private lemma norm_fPhase {n : ℕ} {h : ℝ} (x : Lat n h) (ξ : Rn n) : ‖fPhase x ξ‖ = 1 := by
  rw [fPhase, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

private lemma norm_invPhase {n : ℕ} {h : ℝ} (x : Lat n h) (ξ : Rn n) : ‖invPhase x ξ‖ = 1 := by
  rw [invPhase, show -Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ) =
    (-(@inner ℝ (Rn n) _ (x : Rn n) ξ : ℝ) : ℝ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma continuous_fPhase {n : ℕ} {h : ℝ} (x : Lat n h) :
    Continuous (fPhase x : Rn n → ℂ) :=
  Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))

private lemma continuous_invPhase {n : ℕ} {h : ℝ} (x : Lat n h) :
    Continuous (invPhase x : Rn n → ℂ) :=
  Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))

private lemma invPhase_add {n : ℕ} {h : ℝ} (x a : Lat n h) (ξ : Rn n) :
    invPhase (x + a) ξ = invPhase x ξ * invPhase a ξ := by
  dsimp only [invPhase]
  rw [AddSubgroup.coe_add, inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma summable_fourier_term {n : ℕ} {h : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {Φ : Lat n h → E} (hΦ : Summable (fun x ↦ ‖Φ x‖))
    (ξ : Rn n) : Summable (fun x : Lat n h ↦ fPhase x ξ • Φ x) :=
  Summable.of_norm (hΦ.congr fun x ↦ by rw [norm_smul, norm_fPhase, one_mul])

private lemma continuous_discreteFourierPeriodic {n : ℕ} {h : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {Φ : Lat n h → E} (hΦ : Summable (fun x ↦ ‖Φ x‖)) :
    Continuous (discreteFourierPeriodic h Φ) := by
  rw [show discreteFourierPeriodic h Φ = fun ξ ↦
      ((h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) • ∑' x : Lat n h, fPhase x ξ • Φ x
    from funext (discreteFourierPeriodic_def h Φ)]
  exact continuous_const.smul (continuous_tsum
    (fun x ↦ (continuous_fPhase x).smul continuous_const) hΦ
    fun x ξ ↦ by rw [norm_smul, norm_fPhase, one_mul])

private lemma stronglyMeasurable_discreteFourier {n : ℕ} {h : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {Φ : Lat n h → E}
    (hΦ : Summable (fun x ↦ ‖Φ x‖)) : StronglyMeasurable (discreteFourier h Φ) := by
  rw [show discreteFourier h Φ = fun ξ ↦ @ite _ (ξ ∈ brillouinZone n h)
      (Classical.propDecidable _) (discreteFourierPeriodic h Φ ξ) 0 from
    funext (discreteFourier_def h Φ)]
  exact StronglyMeasurable.ite (measurableSet_brillouinZone n h)
    (continuous_discreteFourierPeriodic hΦ).stronglyMeasurable stronglyMeasurable_const

private lemma norm_discreteFourier_le {n : ℕ} {h : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {Φ : Lat n h → E} (hΦ : Summable (fun x ↦ ‖Φ x‖)) (ξ : Rn n) :
    ‖discreteFourier h Φ ξ‖ ≤
      |h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2)| * ∑' x : Lat n h, ‖Φ x‖ := by
  by_cases hξ : ξ ∈ brillouinZone n h
  · rw [discreteFourier_of_mem Φ hξ, discreteFourierPeriodic_def, norm_smul, Complex.norm_real,
      Real.norm_eq_abs]
    have hsm : Summable (fun x : Lat n h ↦ ‖fPhase x ξ • Φ x‖) :=
      hΦ.congr fun x ↦ by rw [norm_smul, norm_fPhase, one_mul]
    exact mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hsm).trans
      (hsm.tsum_le_tsum (fun x ↦ by rw [norm_smul, norm_fPhase, one_mul]) hΦ)) (abs_nonneg _)
  · rw [discreteFourier_of_notMem Φ hξ, norm_zero]
    exact mul_nonneg (abs_nonneg _) (tsum_nonneg fun _ ↦ norm_nonneg _)

private lemma continuous_laplacianSymbol {n : ℕ} (h : ℝ) :
    Continuous (laplacianSymbol h : Rn n → ℝ) := by
  rw [show (laplacianSymbol h : Rn n → ℝ) =
      fun ξ ↦ ∑ j : Fin n, (4 / h ^ 2) * Real.sin (h * ξ.ofLp j / 2) ^ 2 from
    funext (laplacianSymbol_def h)]
  fun_prop

private lemma continuous_laplacianSymbol_rpow {n : ℕ} {h σ : ℝ} (hσ : 0 ≤ σ) :
    Continuous (fun ξ : Rn n ↦ laplacianSymbol h ξ ^ σ) :=
  (continuous_laplacianSymbol h).rpow_const fun _ ↦ Or.inr hσ

private lemma laplacianSymbol_rpow_le {n : ℕ} {h σ : ℝ} (hσ : 0 ≤ σ) (ξ : Rn n) :
    laplacianSymbol h ξ ^ σ ≤ (4 * (n : ℝ) / h ^ 2) ^ σ :=
  Real.rpow_le_rpow (laplacianSymbol_nonneg h ξ) (laplacianSymbol_le h ξ) hσ

private lemma integrableOn_fourierMultiplier {n : ℕ} {h : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {Φ : Lat n h → E}
    (hΦ : Summable (fun x ↦ ‖Φ x‖)) {m : Rn n → ℂ}
    (hm : AEStronglyMeasurable m (volume.restrict (brillouinZone n h))) {C : ℝ}
    (hC : ∀ ξ ∈ brillouinZone n h, ‖m ξ‖ ≤ C) (x : Lat n h) :
    IntegrableOn (fun ξ ↦ invPhase x ξ • (m ξ • discreteFourier h Φ ξ)) (brillouinZone n h) := by
  let D : ℝ := |h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2)| * ∑' y : Lat n h, ‖Φ y‖
  refine (integrable_const (max C 0 * D)).mono'
    ((continuous_invPhase x).aestronglyMeasurable.smul
      (hm.smul (stronglyMeasurable_discreteFourier hΦ).aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem (measurableSet_brillouinZone n h)] with ξ hξ
  rw [norm_smul, norm_invPhase, one_mul, norm_smul]
  exact mul_le_mul ((hC ξ hξ).trans (le_max_left C 0)) (norm_discreteFourier_le hΦ ξ)
    (norm_nonneg _) (le_max_right C 0)

private lemma integrableOn_laplacianSymbol_rpow {n : ℕ} {h σ : ℝ} (hσ : 0 ≤ σ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {Φ : Lat n h → E} (hΦ : Summable (fun x ↦ ‖Φ x‖)) (x : Lat n h) :
    IntegrableOn (fun ξ ↦ invPhase x ξ •
      (((laplacianSymbol h ξ ^ σ : ℝ) : ℂ) • discreteFourier h Φ ξ)) (brillouinZone n h) :=
  integrableOn_fourierMultiplier hΦ
    (Complex.continuous_ofReal.comp (continuous_laplacianSymbol_rpow hσ)).aestronglyMeasurable
    (C := (4 * (n : ℝ) / h ^ 2) ^ σ) (fun ξ _ ↦ by
      rw [Function.comp_apply, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (laplacianSymbol_nonneg h ξ) σ)]
      exact laplacianSymbol_rpow_le hσ ξ) x

private lemma discreteFourier_phase_orthogonality {n : ℕ} {h : ℝ} (hh : 0 < h) (x y : Lat n h) :
    (((2 * Real.pi) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) * ∫ ξ in brillouinZone n h,
      invPhase x ξ * (((h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) * fPhase y ξ) =
      if x = y then 1 else 0 := by
  let Φ₀ : Lat n h → ClN n := fun z ↦ if z = y then 1 else 0
  have hΦ₀ : Summable (fun z ↦ ‖Φ₀ z‖) := (hasSum_ite_eq y ‖(1 : ClN n)‖).summable.congr
    fun z ↦ by dsimp only [Φ₀]; split_ifs <;> simp
  have hinv := congrArg scalarPart (discreteFourierInv_discreteFourier hh hΦ₀ x)
  have hF (ξ : Rn n) (hξ : ξ ∈ brillouinZone n h) : invPhase x ξ • discreteFourier h Φ₀ ξ =
      (invPhase x ξ * (((h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) * fPhase y ξ)) •
        (1 : ClN n) := by
    rw [discreteFourier_of_mem Φ₀ hξ, discreteFourierPeriodic_def,
      show (∑' z : Lat n h, fPhase z ξ • Φ₀ z) = fPhase y ξ • (1 : ClN n) by
        rw [show (fun z ↦ fPhase z ξ • Φ₀ z) = fun z ↦ if z = y then fPhase y ξ • (1 : ClN n)
          else 0 from funext fun z ↦ by dsimp only [Φ₀]; split_ifs with hzy <;> simp [hzy],
          tsum_ite_eq], smul_smul, smul_smul, mul_assoc]
  rw [discreteFourierInv_def, setIntegral_congr_fun (measurableSet_brillouinZone n h) hF,
    _root_.integral_smul_const, smul_smul, map_smul, scalarPart_one, smul_eq_mul,
    mul_one] at hinv
  dsimp only [Φ₀] at hinv; rwa [apply_ite scalarPart, map_zero, scalarPart_one] at hinv

/-- Pointwise Fourier inversion $\mathcal{F}_h^{-1}(\mathcal{F}_h \Phi) = \Phi$ for $\ell_1$
lattice functions valued in any complete complex normed space $E$ ($h > 0$). -/
theorem discreteFourierInv_discreteFourier_of_summable {n : ℕ} {h : ℝ} (hh : 0 < h) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [CompleteSpace E]
    {Φ : latticeSubgroup n h → E} (hΦ : Summable (fun x ↦ ‖Φ x‖))
    (x : latticeSubgroup n h) : discreteFourierInv h (discreteFourier h Φ) x = Φ x := by
  let c₁ : ℝ := h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2)
  let c₂ : ℝ := (2 * Real.pi) ^ (-((n : ℝ) / 2))
  let G : Lat n h → Rn n → E := fun y ξ ↦ (invPhase x ξ * ((c₁ : ℂ) * fPhase y ξ)) • Φ y
  have hG_norm (y : Lat n h) (ξ : Rn n) : ‖G y ξ‖ = |c₁| * ‖Φ y‖ := by
    rw [norm_smul, norm_mul, norm_invPhase, one_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, norm_fPhase, mul_one]
  have hG_int (y : Lat n h) : Integrable (G y) (volume.restrict (brillouinZone n h)) :=
    (integrable_const (|c₁| * ‖Φ y‖)).mono'
      (((continuous_invPhase x).mul (continuous_const.mul (continuous_fPhase y))).smul
        continuous_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ (hG_norm y ξ).le)
  have hG_sum : Summable (fun y : Lat n h ↦ ∫ ξ in brillouinZone n h, ‖G y ξ‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun y ↦ by simp_rw [hG_norm, setIntegral_const, smul_eq_mul]; ring_nf; exact le_rfl)
      (hΦ.mul_left (volume.real (brillouinZone n h) * |c₁|))
  have hpt : ∀ ξ ∈ brillouinZone n h,
      invPhase x ξ • discreteFourier h Φ ξ = ∑' y : Lat n h, G y ξ := by
    intro ξ hξ
    rw [discreteFourier_of_mem Φ hξ, discreteFourierPeriodic_def, smul_smul,
      ← tsum_const_smul'' (L := SummationFilter.unconditional _)
        (f := fun y : Lat n h ↦ fPhase y ξ • Φ y) (invPhase x ξ * (c₁ : ℂ))]
    exact tsum_congr fun y ↦ by dsimp only [G]; rw [smul_smul, mul_assoc]
  rw [discreteFourierInv_def, setIntegral_congr_fun (measurableSet_brillouinZone n h) hpt,
    (MeasureTheory.integral_tsum_of_summable_integral_norm hG_int hG_sum).symm,
    ← tsum_const_smul'' (L := SummationFilter.unconditional _)
      (f := fun y : Lat n h ↦ ∫ ξ in brillouinZone n h, G y ξ) (c₂ : ℂ)]
  have hterm (y : Lat n h) :
      (c₂ : ℂ) • ∫ ξ in brillouinZone n h, G y ξ = if y = x then Φ y else 0 := by
    dsimp only [G]
    rw [_root_.integral_smul_const, smul_smul, discreteFourier_phase_orthogonality hh x y]
    by_cases hxy : y = x <;> [simp [hxy]; simp [hxy, Ne.symm hxy]]
  simp_rw [hterm]; exact tsum_ite_eq x _

/-- Identity endpoint $(-\Delta_h)^0 \Phi = \Phi$ for $\ell_1$ lattice functions ($h > 0$). -/
theorem fractionalLaplacian_zero {n : ℕ} {h : ℝ} (hh : 0 < h) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [CompleteSpace E]
    {Φ : latticeSubgroup n h → E} (hΦ : Summable (fun x ↦ ‖Φ x‖))
    (x : latticeSubgroup n h) : fractionalLaplacian h 0 Φ x = Φ x := by
  rw [fractionalLaplacian_def]; simp only [Real.rpow_zero, Complex.ofReal_one, one_smul]
  exact discreteFourierInv_discreteFourier_of_summable hh hΦ x

/-- Integer endpoint $(-\Delta_h)^1 \Phi = -\Delta_h \Phi$ for $\ell_1$ lattice functions
($h > 0$). -/
theorem fractionalLaplacian_one {n : ℕ} {h : ℝ} (hh : 0 < h) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [CompleteSpace E]
    {Φ : latticeSubgroup n h → E} (hΦ : Summable (fun x ↦ ‖Φ x‖))
    (x : latticeSubgroup n h) :
    fractionalLaplacian h 1 Φ x = -discreteLaplacian h Φ x := by
  have hsum_neg : Summable (fun y ↦ ‖-discreteLaplacian h Φ y‖) := by
    simpa only [norm_neg] using summable_discreteLaplacian hΦ
  rw [fractionalLaplacian_def, show (fun ξ ↦ ((laplacianSymbol h ξ ^ (1 : ℝ) : ℝ) : ℂ) •
      discreteFourier h Φ ξ) = discreteFourier h (fun y ↦ -discreteLaplacian h Φ y) from
    funext fun ξ ↦ by rw [Real.rpow_one, ← discreteFourier_neg_discreteLaplacian h hΦ ξ]]
  exact discreteFourierInv_discreteFourier_of_summable hh hsum_neg x

/-- Additivity of `fractionalLaplacian` for $\sigma \ge 0$ and $\ell_1$ lattice functions. -/
theorem fractionalLaplacian_add {n : ℕ} {h σ : ℝ} (hσ : 0 ≤ σ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [CompleteSpace E]
    {Φ₁ Φ₂ : latticeSubgroup n h → E} (h₁ : Summable (fun x ↦ ‖Φ₁ x‖))
    (h₂ : Summable (fun x ↦ ‖Φ₂ x‖)) (x : latticeSubgroup n h) :
    fractionalLaplacian h σ (fun y ↦ Φ₁ y + Φ₂ y) x =
      fractionalLaplacian h σ Φ₁ x + fractionalLaplacian h σ Φ₂ x := by
  rw [fractionalLaplacian_def, fractionalLaplacian_def, fractionalLaplacian_def,
    discreteFourierInv_def, discreteFourierInv_def, discreteFourierInv_def, ← smul_add,
    ← integral_add (integrableOn_laplacianSymbol_rpow hσ h₁ x)
      (integrableOn_laplacianSymbol_rpow hσ h₂ x)]
  refine congrArg _ (setIntegral_congr_fun (measurableSet_brillouinZone n h) fun ξ hξ ↦ ?_)
  rw [discreteFourier_of_mem _ hξ, discreteFourier_of_mem _ hξ, discreteFourier_of_mem _ hξ,
    discreteFourierPeriodic_def, discreteFourierPeriodic_def, discreteFourierPeriodic_def,
    ← smul_add, ← smul_add, ← smul_add]
  congr 3; simp_rw [smul_add]
  exact (summable_fourier_term h₁ ξ).tsum_add (summable_fourier_term h₂ ξ)

/-- Complex scalar homogeneity of `fractionalLaplacian`. -/
theorem fractionalLaplacian_smul {n : ℕ} (h σ : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] (c : ℂ)
    (Φ : latticeSubgroup n h → E) (x : latticeSubgroup n h) :
    fractionalLaplacian h σ (fun y ↦ c • Φ y) x = c • fractionalLaplacian h σ Φ x := by
  have hdf (ξ : Rn n) : discreteFourier h (fun y ↦ c • Φ y) ξ = c • discreteFourier h Φ ξ := by
    by_cases hξ : ξ ∈ brillouinZone n h
    · rw [discreteFourier_of_mem _ hξ, discreteFourier_of_mem _ hξ, discreteFourierPeriodic_def,
        discreteFourierPeriodic_def, smul_comm c, ← tsum_const_smul''
          (L := SummationFilter.unconditional _) (f := fun y : Lat n h ↦ fPhase y ξ • Φ y) c]
      congr 2; exact funext fun y ↦ smul_comm (fPhase y ξ) c (Φ y)
    · simp [discreteFourier_of_notMem, hξ]
  rw [fractionalLaplacian_def, fractionalLaplacian_def, discreteFourierInv_def,
    discreteFourierInv_def, smul_comm c, ← MeasureTheory.integral_smul c]
  refine congrArg _ (setIntegral_congr_fun (measurableSet_brillouinZone n h) fun ξ _ ↦ ?_)
  rw [hdf, smul_comm ((laplacianSymbol h ξ ^ σ : ℝ) : ℂ) c, smul_comm _ c]

/-- Negation compatibility of `fractionalLaplacian`. -/
theorem fractionalLaplacian_neg {n : ℕ} (h σ : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] (Φ : latticeSubgroup n h → E) (x : latticeSubgroup n h) :
    fractionalLaplacian h σ (fun y ↦ -Φ y) x = -fractionalLaplacian h σ Φ x := by
  have hdf (ξ : Rn n) : discreteFourier h (fun y ↦ -Φ y) ξ = -discreteFourier h Φ ξ := by
    by_cases hξ : ξ ∈ brillouinZone n h
    · rw [discreteFourier_of_mem _ hξ, discreteFourier_of_mem _ hξ, discreteFourierPeriodic_def,
        discreteFourierPeriodic_def, ← smul_neg,
        show (fun y : Lat n h ↦ fPhase y ξ • (-Φ y)) = fun y ↦ (-1 : ℂ) • (fPhase y ξ • Φ y) by
          ext y; rw [smul_neg, neg_one_smul],
        tsum_const_smul'' (L := SummationFilter.unconditional _), neg_one_smul]
    · simp [discreteFourier_of_notMem, hξ]
  rw [fractionalLaplacian_def, fractionalLaplacian_def, discreteFourierInv_def,
    discreteFourierInv_def, ← smul_neg, ← MeasureTheory.integral_neg]
  refine congrArg _ (setIntegral_congr_fun (measurableSet_brillouinZone n h) fun ξ _ ↦ ?_)
  rw [hdf, smul_neg, smul_neg]

/-- Subtraction compatibility of `fractionalLaplacian` for $\sigma \ge 0$ and $\ell_1$ lattice
functions. -/
theorem fractionalLaplacian_sub {n : ℕ} {h σ : ℝ} (hσ : 0 ≤ σ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [CompleteSpace E]
    {Φ₁ Φ₂ : latticeSubgroup n h → E} (h₁ : Summable (fun x ↦ ‖Φ₁ x‖))
    (h₂ : Summable (fun x ↦ ‖Φ₂ x‖)) (x : latticeSubgroup n h) :
    fractionalLaplacian h σ (fun y ↦ Φ₁ y - Φ₂ y) x =
      fractionalLaplacian h σ Φ₁ x - fractionalLaplacian h σ Φ₂ x := by
  simp_rw [sub_eq_add_neg]
  rw [fractionalLaplacian_add hσ h₁ (by simpa only [norm_neg] using h₂), fractionalLaplacian_neg]

/-- Translation invariance of `fractionalLaplacian`. -/
theorem fractionalLaplacian_shift {n : ℕ} (h σ : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] (Φ : latticeSubgroup n h → E)
    (a x : latticeSubgroup n h) :
    fractionalLaplacian h σ (fun y ↦ Φ (y + a)) x = fractionalLaplacian h σ Φ (x + a) := by
  have hdf (ξ : Rn n) : discreteFourier h (fun y ↦ Φ (y + a)) ξ =
      invPhase a ξ • discreteFourier h Φ ξ := by
    by_cases hξ : ξ ∈ brillouinZone n h
    · rw [discreteFourier_of_mem _ hξ, discreteFourier_of_mem _ hξ, discreteFourierPeriodic_def,
        discreteFourierPeriodic_def, smul_comm (invPhase a ξ)]
      congr 1; rw [← tsum_const_smul'' (L := SummationFilter.unconditional _)
        (f := fun y : Lat n h ↦ fPhase y ξ • Φ y),
        ← (Equiv.subRight a).tsum_eq (fun y ↦ fPhase y ξ • Φ (y + a))]
      refine tsum_congr fun y ↦ ?_
      change Complex.exp (Complex.I * (@inner ℝ (Rn n) _ ((y - a : Lat n h) : Rn n) ξ : ℂ)) •
        Φ (y - a + a) = _
      rw [sub_add_cancel, AddSubgroup.coe_sub, inner_sub_left, Complex.ofReal_sub, mul_sub,
        sub_eq_add_neg, add_comm, ← neg_mul, Complex.exp_add, smul_smul]
    · simp [discreteFourier_of_notMem, hξ]
  rw [fractionalLaplacian_def, fractionalLaplacian_def, discreteFourierInv_def,
    discreteFourierInv_def]
  refine congrArg _ (setIntegral_congr_fun (measurableSet_brillouinZone n h) fun ξ _ ↦ ?_)
  rw [hdf, smul_comm ((laplacianSymbol h ξ ^ σ : ℝ) : ℂ), smul_smul]
  dsimp only [invPhase]; rw [← Complex.exp_add]
  congr 2; rw [AddSubgroup.coe_add, inner_add_left, Complex.ofReal_add]; ring

/-- Commutation of any continuous $\mathbb{C}$-linear map with `fractionalLaplacian` for
$\sigma \ge 0$ and $\ell_1$ lattice functions. -/
theorem map_fractionalLaplacian_of_summable {n : ℕ} {h σ : ℝ} (hσ : 0 ≤ σ) {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [CompleteSpace F]
    (L : E →L[ℂ] F) {Φ : latticeSubgroup n h → E} (hΦ : Summable (fun x ↦ ‖Φ x‖))
    (x : latticeSubgroup n h) :
    L (fractionalLaplacian h σ Φ x) = fractionalLaplacian h σ (fun y ↦ L (Φ y)) x :=
  ContinuousLinearMap.comp_fractionalLaplacian L h σ Φ x (fun ξ _ ↦ summable_fourier_term hΦ ξ)
    (integrableOn_laplacianSymbol_rpow hσ hΦ x)

/-- Commutation of any continuous $\mathbb{C}$-linear map with `fractionalSemigroup` for
$\alpha \ge 0$ and $\ell_1$ lattice functions. -/
theorem map_fractionalSemigroup_of_summable {n : ℕ} {h α : ℝ} (hα : 0 ≤ α) (θ t : ℝ)
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [CompleteSpace F]
    (L : E →L[ℂ] F) {Φ : latticeSubgroup n h → E} (hΦ : Summable (fun x ↦ ‖Φ x‖))
    (x : latticeSubgroup n h) :
    L (fractionalSemigroup h α θ t Φ x) = fractionalSemigroup h α θ t (fun y ↦ L (Φ y)) x := by
  let m : Rn n → ℂ := fun ξ ↦
    Complex.exp (-(t : ℂ) * Complex.exp (Complex.I * θ) * (laplacianSymbol h ξ ^ α : ℝ))
  have hm_cont : Continuous m := Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_laplacianSymbol_rpow hα)))
  have hm_bd : ∀ ξ ∈ brillouinZone n h, ‖m ξ‖ ≤ Real.exp (|t| * (4 * (n : ℝ) / h ^ 2) ^ α) :=
    fun ξ _ ↦ by
      rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
      have hre : (-(t : ℂ) * Complex.exp (Complex.I * θ) * (laplacianSymbol h ξ ^ α : ℝ)).re =
          -(t * Real.cos θ) * laplacianSymbol h ξ ^ α := by
        simp [mul_comm Complex.I, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
      rw [hre]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_neg, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (laplacianSymbol_nonneg h ξ) α)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg t))
        (laplacianSymbol_rpow_le hα ξ) (Real.rpow_nonneg (laplacianSymbol_nonneg h ξ) α)
        (by positivity)).trans_eq (by ring)
  exact ContinuousLinearMap.comp_fractionalSemigroup L h α θ t Φ x
    (fun ξ _ ↦ summable_fourier_term hΦ ξ)
    (integrableOn_fourierMultiplier hΦ hm_cont.aestronglyMeasurable hm_bd x)

theorem wittComp_fractionalLaplacian {n : ℕ} {h σ : ℝ} (hσ : 0 ≤ σ) (m : Fin 4)
    {Ψ : latticeSubgroup n h → ClComplex (n + 1) (n + 1)} (hΨ : Summable (fun x ↦ ‖Ψ x‖))
    (x : latticeSubgroup n h) : wittComp n m (fractionalLaplacian h σ Ψ x) =
      fractionalLaplacian h σ (fun y ↦ wittComp n m (Ψ y)) x := by
  simpa only [wittCompCLM_apply] using
    map_fractionalLaplacian_of_summable hσ (wittCompCLM n m) hΨ x

private lemma inner_latticeStep_self {n : ℕ} (h : ℝ) (j : Fin n) (ξ : Rn n) :
    @inner ℝ (Rn n) _ (latticeStep n h j : Rn n) ξ = h * ξ.ofLp j := by
  rw [PiLp.inner_apply, Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij]) (by simp)]
  simp [RCLike.inner_apply, mul_comm]

private lemma discreteDirac_discreteFourierInv {n : ℕ} {h : ℝ} {g : Rn n → ClS n}
    (hg : IntegrableOn g (brillouinZone n h)) (x : Lat n h) :
    discreteDirac h (discreteFourierInv h g) x =
      discreteFourierInv h (fun ξ ↦ diracSymbol h ξ * g ξ) x := by
  let c₂ : ℝ := (2 * Real.pi) ^ (-((n : ℝ) / 2))
  have hint (y : Lat n h) : IntegrableOn (fun ξ ↦ invPhase y ξ • g ξ) (brillouinZone n h) :=
    hg.norm.mono' ((continuous_invPhase y).aestronglyMeasurable.smul hg.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ ↦ by rw [norm_smul, norm_invPhase, one_mul])
  have invPhase_diff (j : Fin n) (ξ : Rn n) :
      invPhase (latticeStep n h j) ξ - invPhase (-latticeStep n h j) ξ =
        -2 * Complex.I * (Real.sin (h * ξ.ofLp j) : ℂ) ∧
      (2 : ℂ) - invPhase (latticeStep n h j) ξ - invPhase (-latticeStep n h j) ξ =
        2 * (1 - (Real.cos (h * ξ.ofLp j) : ℂ)) := by
    have h1 := Complex.exp_mul_I ((h * ξ.ofLp j : ℝ) : ℂ)
    have h2 := Complex.exp_mul_I (-((h * ξ.ofLp j : ℝ) : ℂ))
    rw [Complex.cos_neg, Complex.sin_neg] at h2
    simp only [invPhase, AddSubgroup.coe_neg, inner_neg_left, inner_latticeStep_self,
      Complex.ofReal_neg]
    rw [show -Complex.I * ((h * ξ.ofLp j : ℝ) : ℂ) = -((h * ξ.ofLp j : ℝ) : ℂ) * Complex.I
        by ring,
      show -Complex.I * -((h * ξ.ofLp j : ℝ) : ℂ) = ((h * ξ.ofLp j : ℝ) : ℂ) * Complex.I by ring,
      h1, h2, ← Complex.ofReal_sin, ← Complex.ofReal_cos]; constructor <;> ring
  have ph_neg (j : Fin n) (ξ : Rn n) : (2 * h : ℂ)⁻¹ • (invPhase (x + latticeStep n h j) ξ • g ξ -
      invPhase (x - latticeStep n h j) ξ • g ξ) =
      invPhase x ξ • ((-Complex.I * (Real.sin (h * ξ.ofLp j) / h : ℂ)) • g ξ) := by
    rw [sub_eq_add_neg (x : Lat n h), invPhase_add, invPhase_add, ← smul_smul, ← smul_smul,
      ← smul_sub, ← sub_smul, (invPhase_diff j ξ).1]
    simp only [smul_smul]; congr 1; push_cast; rw [div_eq_mul_inv]; ring
  have ph_pos (j : Fin n) (ξ : Rn n) : (2 * h : ℂ)⁻¹ • ((2 : ℂ) • (invPhase x ξ • g ξ) -
      invPhase (x + latticeStep n h j) ξ • g ξ - invPhase (x - latticeStep n h j) ξ • g ξ) =
      invPhase x ξ • (((1 - Real.cos (h * ξ.ofLp j)) / h : ℂ) • g ξ) := by
    rw [sub_eq_add_neg (x : Lat n h), invPhase_add, invPhase_add, ← smul_smul, ← smul_smul,
      smul_comm (2 : ℂ) (invPhase x ξ), ← smul_sub, ← smul_sub, ← sub_smul, ← sub_smul,
      (invPhase_diff j ξ).2]
    simp only [smul_smul]; congr 1; push_cast; rw [div_eq_mul_inv]; ring
  have cl_pull (a : ClS n) {u v : Rn n → ClS n} (hu : IntegrableOn u (brillouinZone n h))
      (huv : ∀ ξ, a * u ξ = v ξ) : IntegrableOn v (brillouinZone n h) ∧
        a * (∫ ξ in brillouinZone n h, u ξ) = ∫ ξ in brillouinZone n h, v ξ := by
    have hi : IntegrableOn (fun ξ ↦ a * u ξ) (brillouinZone n h) :=
      ((clMulLeftCLM a).integrable_comp hu).congr
        (Filter.Eventually.of_forall fun ξ ↦ clMulLeftCLM_apply a (u ξ))
    have heq := ((clMulLeftCLM a).integral_comp_comm hu).symm
    simp only [clMulLeftCLM_apply] at heq
    exact ⟨hi.congr_fun (fun ξ _ ↦ huv ξ) (measurableSet_brillouinZone n h),
      heq.trans (setIntegral_congr_fun (measurableSet_brillouinZone n h) fun ξ _ ↦ huv ξ)⟩
  have hneg_step (j : Fin n) : IntegrableOn (fun ξ ↦ invPhase x ξ •
      ((-Complex.I * (Real.sin (h * ξ.ofLp j) / h : ℂ)) •
        (embedSpatial n (eSpatialNeg n j) * g ξ))) (brillouinZone n h) ∧
      embedSpatial n (eSpatialNeg n j) * ((2 * h : ℂ)⁻¹ •
        (discreteFourierInv h g (x + latticeStep n h j) -
          discreteFourierInv h g (x - latticeStep n h j))) =
      (c₂ : ℂ) • ∫ ξ in brillouinZone n h, invPhase x ξ •
        ((-Complex.I * (Real.sin (h * ξ.ofLp j) / h : ℂ)) •
          (embedSpatial n (eSpatialNeg n j) * g ξ)) := by
    have hu : IntegrableOn (fun ξ ↦ (2 * h : ℂ)⁻¹ •
        (invPhase (x + latticeStep n h j) ξ • g ξ -
          invPhase (x - latticeStep n h j) ξ • g ξ)) (brillouinZone n h) :=
      (((hint _).sub (hint _)).smul (2 * h : ℂ)⁻¹).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
    obtain ⟨hi, heq⟩ := cl_pull (embedSpatial n (eSpatialNeg n j)) hu fun ξ ↦ by
      rw [ph_neg j ξ, mul_smul_comm, mul_smul_comm]
    refine ⟨hi, ?_⟩
    rw [discreteFourierInv_def, discreteFourierInv_def, ← smul_sub,
      ← integral_sub (hint _) (hint _), smul_comm (2 * h : ℂ)⁻¹, ← MeasureTheory.integral_smul,
      mul_smul_comm, heq]
  have hpos_step (j : Fin n) : IntegrableOn (fun ξ ↦ invPhase x ξ •
      (((1 - Real.cos (h * ξ.ofLp j)) / h : ℂ) •
        (embedSpatial n (eSpatialPos n j) * g ξ))) (brillouinZone n h) ∧
      embedSpatial n (eSpatialPos n j) * ((2 * h : ℂ)⁻¹ •
        ((2 : ℂ) • discreteFourierInv h g x - discreteFourierInv h g (x + latticeStep n h j) -
          discreteFourierInv h g (x - latticeStep n h j))) =
      (c₂ : ℂ) • ∫ ξ in brillouinZone n h, invPhase x ξ •
        (((1 - Real.cos (h * ξ.ofLp j)) / h : ℂ) •
          (embedSpatial n (eSpatialPos n j) * g ξ)) := by
    have h2 : IntegrableOn (fun ξ ↦ (2 : ℂ) • (invPhase x ξ • g ξ)) (brillouinZone n h) :=
      ((hint x).smul (2 : ℂ)).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
    have h2s : IntegrableOn (fun ξ ↦ (2 : ℂ) • (invPhase x ξ • g ξ) -
        invPhase (x + latticeStep n h j) ξ • g ξ) (brillouinZone n h) :=
      (h2.sub (hint _)).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hu : IntegrableOn (fun ξ ↦ (2 * h : ℂ)⁻¹ • ((2 : ℂ) • (invPhase x ξ • g ξ) -
        invPhase (x + latticeStep n h j) ξ • g ξ -
        invPhase (x - latticeStep n h j) ξ • g ξ)) (brillouinZone n h) :=
      ((h2s.sub (hint _)).smul (2 * h : ℂ)⁻¹).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
    obtain ⟨hi, heq⟩ := cl_pull (embedSpatial n (eSpatialPos n j)) hu fun ξ ↦ by
      rw [ph_pos j ξ, mul_smul_comm, mul_smul_comm]
    refine ⟨hi, ?_⟩
    rw [discreteFourierInv_def, discreteFourierInv_def, discreteFourierInv_def, smul_comm (2 : ℂ),
      ← smul_sub, ← smul_sub, ← MeasureTheory.integral_smul (2 : ℂ), ← integral_sub h2 (hint _),
      ← integral_sub h2s (hint _), smul_comm (2 * h : ℂ)⁻¹, ← MeasureTheory.integral_smul,
      mul_smul_comm, heq]
  have hs1 := integrable_finsetSum Finset.univ fun j _ ↦ (hneg_step j).1
  have hs2 := integrable_finsetSum Finset.univ fun j _ ↦ (hpos_step j).1
  rw [discreteDirac_def]; simp_rw [(hneg_step _).2, (hpos_step _).2]
  rw [← Finset.smul_sum, ← Finset.smul_sum, ← smul_add,
    ← integral_finsetSum _ (fun j _ ↦ (hneg_step j).1),
    ← integral_finsetSum _ (fun j _ ↦ (hpos_step j).1), ← integral_add hs1 hs2,
    discreteFourierInv_def]
  refine congrArg ((c₂ : ℂ) • ·) (setIntegral_congr_fun (measurableSet_brillouinZone n h)
    fun ξ _ ↦ ?_)
  rw [diracSymbol_def, diracSymbolSpatial_def, map_add, map_sum, map_sum, add_mul, Finset.sum_mul,
    Finset.sum_mul, smul_add]
  simp only [map_smul, smul_mul_assoc, Finset.smul_sum]

/-- Commutation of `discreteDirac` with `fractionalLaplacian` for $\sigma \ge 0$ and $\ell_1$
lattice functions. -/
theorem discreteDirac_fractionalLaplacian {n : ℕ} {h σ : ℝ} (hσ : 0 ≤ σ)
    {Ψ : latticeSubgroup n h → ClComplex (n + 1) (n + 1)} (hΨ : Summable (fun x ↦ ‖Ψ x‖))
    (x : latticeSubgroup n h) :
    discreteDirac h (fractionalLaplacian h σ Ψ) x =
      fractionalLaplacian h σ (discreteDirac h Ψ) x := by
  let m : Rn n → ℂ := fun ξ ↦ ((laplacianSymbol h ξ ^ σ : ℝ) : ℂ)
  have hg_int : IntegrableOn (fun ξ ↦ m ξ • discreteFourier h Ψ ξ) (brillouinZone n h) := by
    let D : ℝ := |h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2)| * ∑' y : Lat n h, ‖Ψ y‖
    refine (integrable_const ((4 * (n : ℝ) / h ^ 2) ^ σ * D)).mono'
      (((Complex.continuous_ofReal.comp
        (continuous_laplacianSymbol_rpow hσ)).aestronglyMeasurable).smul
        (stronglyMeasurable_discreteFourier hΨ).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (measurableSet_brillouinZone n h)] with ξ _
    rw [norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (laplacianSymbol_nonneg h ξ) σ)]
    exact mul_le_mul (laplacianSymbol_rpow_le hσ ξ) (norm_discreteFourier_le hΨ ξ) (norm_nonneg _)
      (Real.rpow_nonneg (div_nonneg (by positivity) (sq_nonneg h)) σ)
  rw [show fractionalLaplacian h σ Ψ = discreteFourierInv h (fun ξ ↦ m ξ • discreteFourier h Ψ ξ)
      from funext fun _ ↦ fractionalLaplacian_def h σ Ψ _,
    discreteDirac_discreteFourierInv hg_int x, fractionalLaplacian_def]
  refine discreteFourierInv_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_) x
  rw [discreteFourier_discreteDirac h hΨ ξ, mul_smul_comm]

private lemma memLp_fractionalLaplacian_fourier {n : ℕ} {h σ : ℝ} (hσ : 0 ≤ σ)
    {Φ : Lat n h → ClN n} (hΦ : Summable (fun x ↦ ‖Φ x‖)) :
    MemLp (fun ξ ↦ ((laplacianSymbol h ξ ^ σ : ℝ) : ℂ) • discreteFourier h Φ ξ) 2
      (volume.restrict (brillouinZone n h)) := by
  refine MemLp.of_bound
    (((Complex.continuous_ofReal.comp
      (continuous_laplacianSymbol_rpow hσ)).aestronglyMeasurable).smul
      (stronglyMeasurable_discreteFourier hΦ).aestronglyMeasurable)
    ((4 * (n : ℝ) / h ^ 2) ^ σ *
      (|h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2)| * ∑' y : Lat n h, ‖Φ y‖)) ?_
  filter_upwards [ae_restrict_mem (measurableSet_brillouinZone n h)] with ξ _
  rw [norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (laplacianSymbol_nonneg h ξ) σ)]
  exact mul_le_mul (laplacianSymbol_rpow_le hσ ξ) (norm_discreteFourier_le hΦ ξ) (norm_nonneg _)
    (Real.rpow_nonneg (div_nonneg (by positivity) (sq_nonneg h)) σ)

/-- Square-integrability of $(-\Delta_h)^\sigma \Phi$ in $\ell_2(h\mathbb{Z}^n)$ for
$\sigma \ge 0$ and $\Phi \in \ell_1$ ($h > 0$). -/
theorem memLp_fractionalLaplacian {n : ℕ} {h σ : ℝ} (hh : 0 < h) (hσ : 0 ≤ σ)
    {Φ : latticeSubgroup n h → ClComplex n n} (hΦ : Summable (fun x ↦ ‖Φ x‖)) :
    MemLp (fractionalLaplacian h σ Φ) 2 (latticeMeasure n h) := by
  let hmg := memLp_fractionalLaplacian_fourier hσ hΦ
  let F : L2Lattice n h := (discreteFourierL2Equiv n hh).symm (hmg.toLp _)
  have hae : fractionalLaplacian h σ Φ =ᵐ[latticeMeasure n h] F :=
    (ae_eq_latticeMeasure_iff hh).mpr fun x ↦ by
      rw [fractionalLaplacian_def, discreteFourierL2Equiv_symm_apply n hh]
      exact discreteFourierInv_congr_ae (MemLp.coeFn_toLp hmg).symm x
  exact (Lp.memLp F).ae_eq hae.symm

/-- Momentum-space multiplier representation of $(-\Delta_h)^\sigma \Phi$ under
`discreteFourierL2Equiv` for $\sigma \ge 0$ and $\Phi \in \ell_1$ ($h > 0$). -/
theorem discreteFourierL2Equiv_fractionalLaplacian {n : ℕ} {h σ : ℝ} (hh : 0 < h) (hσ : 0 ≤ σ)
    {Φ : latticeSubgroup n h → ClComplex n n} (hΦ : Summable (fun x ↦ ‖Φ x‖)) :
    (discreteFourierL2Equiv n hh
      ((memLp_fractionalLaplacian hh hσ hΦ).toLp (fractionalLaplacian h σ Φ)) :
      EuclideanSpace ℝ (Fin n) → ClComplex n n) =ᵐ[volume.restrict (brillouinZone n h)]
      fun ξ ↦ ((laplacianSymbol h ξ ^ σ : ℝ) : ℂ) • discreteFourier h Φ ξ := by
  let hmg := memLp_fractionalLaplacian_fourier hσ hΦ
  have hF : (memLp_fractionalLaplacian hh hσ hΦ).toLp (fractionalLaplacian h σ Φ) =
      (discreteFourierL2Equiv n hh).symm (hmg.toLp _) := (L2Lattice.ext_iff hh).mpr fun x ↦ by
    rw [L2Lattice.coeFn_toLp_apply hh, fractionalLaplacian_def,
      discreteFourierL2Equiv_symm_apply n hh]
    exact discreteFourierInv_congr_ae (MemLp.coeFn_toLp hmg).symm x
  rw [hF, LinearIsometryEquiv.apply_symm_apply]; exact MemLp.coeFn_toLp hmg

private lemma norm_gelfandShilov_cexp_laplacian_sub_one_le {n : ℕ} {h σ s : ℝ}
    (hs : 0 < s) (ξ : Rn n) :
    ‖gelfandShilov (-σ) s‖ * |Real.exp (-s * laplacianSymbol h ξ) - 1| ≤
      ‖gelfandShilov (-σ) s * (Real.exp (-s * (4 * (n : ℝ) / h ^ 2)) - 1)‖ := by
  let M : ℝ := 4 * (n : ℝ) / h ^ 2
  have hexp_le : Real.exp (-s * M) ≤ Real.exp (-s * laplacianSymbol h ξ) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (laplacianSymbol_le h ξ) (neg_nonpos.mpr hs.le))
  have hexp_le1 : Real.exp (-s * laplacianSymbol h ξ) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) (laplacianSymbol_nonneg h ξ))
  have habs : |Real.exp (-s * laplacianSymbol h ξ) - 1| ≤ |Real.exp (-s * M) - 1| := by
    rw [abs_of_nonpos (sub_nonpos.mpr hexp_le1),
      abs_of_nonpos (sub_nonpos.mpr (hexp_le.trans hexp_le1))]; linarith
  rw [Real.norm_eq_abs (gelfandShilov (-σ) s * _), abs_mul, ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left habs (norm_nonneg _)

private lemma fractionalLaplacian_bochner_aux {n : ℕ} {h σ : ℝ} (hh : 0 < h) (hσ0 : 0 < σ)
    (hσ1 : σ < 1) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [CompleteSpace E] {Φ : Lat n h → E} (hΦ : Summable (fun x ↦ ‖Φ x‖))
    (x : Lat n h) :
    IntegrableOn (fun s ↦ gelfandShilov (-σ) s • (fractionalSemigroup h 1 0 s Φ x - Φ x))
      (Ioi 0) ∧ fractionalLaplacian h σ Φ x =
      ∫ s in Ioi (0 : ℝ), gelfandShilov (-σ) s • (fractionalSemigroup h 1 0 s Φ x - Φ x) := by
  let μI : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let μQ : Measure (Rn n) := volume.restrict (brillouinZone n h)
  let c₂ : ℝ := (2 * Real.pi) ^ (-((n : ℝ) / 2))
  let M : ℝ := 4 * (n : ℝ) / h ^ 2
  let D : ℝ := |h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2)| * ∑' y : Lat n h, ‖Φ y‖
  let F : ℝ × Rn n → E := fun p ↦ gelfandShilov (-σ) p.1 •
    ((invPhase x p.2 * (((Real.exp (-p.1 * laplacianSymbol h p.2) - 1 : ℝ) : ℂ))) •
      discreteFourier h Φ p.2)
  have hF_meas : AEStronglyMeasurable F (μI.prod μQ) :=
    (((measurable_gelfandShilov (-σ)).comp measurable_fst).stronglyMeasurable.smul
      (((((continuous_invPhase x).comp continuous_snd).mul (Complex.continuous_ofReal.comp
        ((Real.continuous_exp.comp (continuous_fst.neg.mul
          ((continuous_laplacianSymbol h).comp continuous_snd))).sub
          continuous_const))).stronglyMeasurable).smul
        ((stronglyMeasurable_discreteFourier hΦ).comp_measurable
          measurable_snd))).aestronglyMeasurable
  have hF_int : Integrable F (μI.prod μQ) := by
    refine ((integrableOn_gelfandShilov_neg_exp_sub_one hσ0 hσ1
      (by positivity : 0 ≤ M)).norm.mul_prod (integrable_const D)).mono' hF_meas ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)]
      with p hp1
    dsimp only [F]
    rw [norm_smul, norm_smul, norm_mul, norm_invPhase, one_mul, Complex.norm_real,
      Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul (norm_gelfandShilov_cexp_laplacian_sub_one_le hp1 p.2)
      (norm_discreteFourier_le hΦ p.2) (norm_nonneg _) (norm_nonneg _)
  have hinner (s : ℝ) : ((c₂ : ℂ) • ∫ ξ in brillouinZone n h, F (s, ξ)) =
      gelfandShilov (-σ) s • (fractionalSemigroup h 1 0 s Φ x - Φ x) := by
    have hexp_eq (ξ : Rn n) :
        Complex.exp (-(s : ℂ) * Complex.exp (Complex.I * (0 : ℝ)) *
          (laplacianSymbol h ξ ^ (1 : ℝ) : ℝ)) =
          ((Real.exp (-s * laplacianSymbol h ξ) : ℝ) : ℂ) := by
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, Real.rpow_one]
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_exp]
    have hm₁_bd : ∀ ξ ∈ brillouinZone n h,
        ‖Complex.exp (-(s : ℂ) * Complex.exp (Complex.I * (0 : ℝ)) *
          (laplacianSymbol h ξ ^ (1 : ℝ) : ℝ))‖ ≤ Real.exp (|s| * M) := fun ξ _ ↦ by
      rw [hexp_eq, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
      rw [abs_mul, abs_neg, abs_of_nonneg (laplacianSymbol_nonneg h ξ)]
      exact mul_le_mul_of_nonneg_left (laplacianSymbol_le h ξ) (abs_nonneg s)
    have hint₁ := integrableOn_fourierMultiplier hΦ (m := fun ξ : Rn n ↦ Complex.exp
      (-(s : ℂ) * Complex.exp (Complex.I * (0 : ℝ)) * (laplacianSymbol h ξ ^ (1 : ℝ) : ℝ)))
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_laplacianSymbol_rpow zero_le_one)))).aestronglyMeasurable hm₁_bd x
    have hint₂ := integrableOn_fourierMultiplier hΦ (m := fun _ ↦ (1 : ℂ))
      continuous_const.aestronglyMeasurable (C := 1) (fun _ _ ↦ by simp) x
    have hpt (ξ : Rn n) : F (s, ξ) = gelfandShilov (-σ) s •
        (invPhase x ξ • (Complex.exp (-(s : ℂ) * Complex.exp (Complex.I * (0 : ℝ)) *
          (laplacianSymbol h ξ ^ (1 : ℝ) : ℝ)) • discreteFourier h Φ ξ) -
        invPhase x ξ • ((1 : ℂ) • discreteFourier h Φ ξ)) := by
      dsimp only [F]; congr 1
      rw [hexp_eq, Complex.ofReal_sub, Complex.ofReal_one, ← smul_smul, sub_smul, smul_sub]
    rw [setIntegral_congr_fun (measurableSet_brillouinZone n h) fun ξ _ ↦ hpt ξ,
      MeasureTheory.integral_smul (gelfandShilov (-σ) s), smul_comm, integral_sub hint₁ hint₂,
      smul_sub]
    congr 1; dsimp only [c₂]
    rw [fractionalSemigroup_def, discreteFourierInv_def,
      ← discreteFourierInv_discreteFourier_of_summable hh hΦ x, discreteFourierInv_def]
    simp only [one_smul]
  refine ⟨(hF_int.integral_prod_left.smul (c₂ : ℂ)).congr
      (Filter.Eventually.of_forall hinner), ?_⟩
  have h_inner_s (ξ : Rn n) : (∫ s in Ioi (0 : ℝ), F (s, ξ)) =
      invPhase x ξ • (((laplacianSymbol h ξ ^ σ : ℝ) : ℂ) • discreteFourier h Φ ξ) := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ show F (s, ξ) =
          (gelfandShilov (-σ) s * (Real.exp (-s * laplacianSymbol h ξ) - 1)) •
            (invPhase x ξ • discreteFourier h Φ ξ) from by
          dsimp only [F]
          rw [mul_comm (invPhase x ξ), ← smul_smul _ (invPhase x ξ), ← Complex.coe_algebraMap,
            algebraMap_smul ℂ (Real.exp (-s * laplacianSymbol h ξ) - 1), smul_smul],
      _root_.integral_smul_const,
      ← rpow_eq_integral_gelfandShilov_exp_sub_one hσ0 hσ1 (laplacianSymbol_nonneg h ξ),
      ← algebraMap_smul ℂ (laplacianSymbol h ξ ^ σ), Complex.coe_algebraMap,
      smul_comm (invPhase x ξ)]
  rw [fractionalLaplacian_def, discreteFourierInv_def,
    congrArg ((c₂ : ℂ) • ·) (setIntegral_congr_fun (measurableSet_brillouinZone n h)
      fun ξ _ ↦ (h_inner_s ξ).symm),
    ← MeasureTheory.integral_prod_symm F hF_int, MeasureTheory.integral_prod F hF_int,
    ← MeasureTheory.integral_smul (c₂ : ℂ)]
  exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ hinner s

/-- Integrability of the Bochner heat-semigroup representation integrand on $(0, \infty)$ for
$0 < \sigma < 1$ and $\ell_1$ lattice functions ($h > 0$). -/
theorem integrableOn_gelfandShilov_fractionalSemigroup_sub {n : ℕ} {h σ : ℝ} (hh : 0 < h)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] {Φ : latticeSubgroup n h → E}
    (hΦ : Summable (fun x ↦ ‖Φ x‖)) (x : latticeSubgroup n h) :
    IntegrableOn (fun s ↦ gelfandShilov (-σ) s • (fractionalSemigroup h 1 0 s Φ x - Φ x))
      (Ioi 0) :=
  (fractionalLaplacian_bochner_aux hh hσ0 hσ1 hΦ x).1

/-- Bochner heat-semigroup representation (`LevyLeblond_Preprint.tex:544-546`) of
$(-\Delta_h)^\sigma \Phi$ for $0 < \sigma < 1$ and $\ell_1$ lattice functions ($h > 0$). -/
theorem fractionalLaplacian_bochner_repr {n : ℕ} {h σ : ℝ} (hh : 0 < h) (hσ0 : 0 < σ)
    (hσ1 : σ < 1) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [CompleteSpace E] {Φ : latticeSubgroup n h → E}
    (hΦ : Summable (fun x ↦ ‖Φ x‖)) (x : latticeSubgroup n h) :
    fractionalLaplacian h σ Φ x =
      ∫ s in Ioi (0 : ℝ), gelfandShilov (-σ) s • (fractionalSemigroup h 1 0 s Φ x - Φ x) :=
  (fractionalLaplacian_bochner_aux hh hσ0 hσ1 hΦ x).2

/-! ### 2. Space-Fractional Dirac Operator, Factorizations, and Witt Components -/

/-- Space-fractional semidiscrete Dirac operator (`LevyLeblond_Preprint.tex:509`):
${}_\theta\mathcal{D}_{h,t}^\alpha \Psi = D_h \Psi +
\mathfrak{f}(-\Delta_h)^{1-\alpha}\partial_t\Psi + \mathfrak{f}^\dagger e^{-i\theta}\Psi$. -/
noncomputable def spaceFractionalDirac {n : ℕ} (h α θ : ℝ)
    (Ψ : latticeSubgroup n h → ℝ → ClComplex (n + 1) (n + 1))
    (x : latticeSubgroup n h) (t : ℝ) : ClComplex (n + 1) (n + 1) :=
  discreteDirac h (fun y ↦ Ψ y t) x +
    wittF n * fractionalLaplacian h (1 - α) (fun y ↦ deriv (fun s ↦ Ψ y s) t) x +
    wittFDag n * (Complex.exp (-Complex.I * θ) • Ψ x t)

/-- Unfolding equation for `spaceFractionalDirac`. -/
theorem spaceFractionalDirac_def {n : ℕ} (h α θ : ℝ)
    (Ψ : latticeSubgroup n h → ℝ → ClComplex (n + 1) (n + 1))
    (x : latticeSubgroup n h) (t : ℝ) :
    spaceFractionalDirac h α θ Ψ x t =
      discreteDirac h (fun y ↦ Ψ y t) x +
        wittF n * fractionalLaplacian h (1 - α) (fun y ↦ deriv (fun s ↦ Ψ y s) t) x +
        wittFDag n * (Complex.exp (-Complex.I * θ) • Ψ x t) := by rfl

@[simp, grind =] theorem spaceFractionalDirac_apply {n : ℕ} (h α θ : ℝ)
    (Ψ : latticeSubgroup n h → ℝ → ClComplex (n + 1) (n + 1))
    (x : latticeSubgroup n h) (t : ℝ) :
    spaceFractionalDirac h α θ Ψ x t =
      discreteDirac h (fun y ↦ Ψ y t) x +
        wittF n * fractionalLaplacian h (1 - α) (fun y ↦ deriv (fun s ↦ Ψ y s) t) x +
        wittFDag n * (Complex.exp (-Complex.I * θ) • Ψ x t) := by rfl

/-- Endpoint specialization at $\alpha = 1$: ${}_\theta\mathcal{D}_{h,t}^1 =
{}_\theta\mathcal{D}_{h,t}$ for $h > 0$ and $\ell_1$ time derivative. -/
theorem spaceFractionalDirac_one {n : ℕ} {h : ℝ} (hh : 0 < h) (θ : ℝ)
    {Ψ : latticeSubgroup n h → ℝ → ClComplex (n + 1) (n + 1)} (x : latticeSubgroup n h) (t : ℝ)
    (hsum_dt : Summable (fun y ↦ ‖deriv (fun s ↦ Ψ y s) t‖)) :
    spaceFractionalDirac h 1 θ Ψ x t = semidiscreteDirac h θ Ψ x t := by
  rw [spaceFractionalDirac_def, semidiscreteDirac_def, sub_self,
    fractionalLaplacian_zero hh hsum_dt]

/-- Space-fractional semidiscrete heat operator (`LevyLeblond_Preprint.tex:673`):
$(e^{-i\theta}\partial_t + (-\Delta_h)^\alpha)\Phi$. -/
noncomputable def spaceFractionalHeatOp {n : ℕ} (h α θ : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] (Φ : latticeSubgroup n h → ℝ → E)
    (x : latticeSubgroup n h) (t : ℝ) : E :=
  Complex.exp (-Complex.I * θ) • deriv (fun s ↦ Φ x s) t +
    fractionalLaplacian h α (fun y ↦ Φ y t) x

/-- Unfolding equation for `spaceFractionalHeatOp`. -/
theorem spaceFractionalHeatOp_def {n : ℕ} (h α θ : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] (Φ : latticeSubgroup n h → ℝ → E)
    (x : latticeSubgroup n h) (t : ℝ) :
    spaceFractionalHeatOp h α θ Φ x t =
      Complex.exp (-Complex.I * θ) • deriv (fun s ↦ Φ x s) t +
        fractionalLaplacian h α (fun y ↦ Φ y t) x := by rfl

@[simp, grind =] theorem spaceFractionalHeatOp_apply {n : ℕ} (h α θ : ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    (Φ : latticeSubgroup n h → ℝ → E) (x : latticeSubgroup n h) (t : ℝ) :
    spaceFractionalHeatOp h α θ Φ x t =
      Complex.exp (-Complex.I * θ) • deriv (fun s ↦ Φ x s) t +
        fractionalLaplacian h α (fun y ↦ Φ y t) x := by rfl

/-- Endpoint specialization at $\alpha = 1$: $(e^{-i\theta}\partial_t + (-\Delta_h)^1)\Phi =
(e^{-i\theta}\partial_t - \Delta_h)\Phi$. -/
theorem spaceFractionalHeatOp_one {n : ℕ} {h : ℝ} (hh : 0 < h) (θ : ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [CompleteSpace E]
    {Φ : latticeSubgroup n h → ℝ → E} (x : latticeSubgroup n h) (t : ℝ)
    (hsum : Summable (fun y ↦ ‖Φ y t‖)) :
    spaceFractionalHeatOp h 1 θ Φ x t = semidiscreteHeatOp h θ Φ x t := by
  rw [spaceFractionalHeatOp_def, semidiscreteHeatOp_def, fractionalLaplacian_one hh hsum,
    sub_eq_add_neg]

/-- Squared operator $e^{-i\theta}(-\Delta_h)^{1-\alpha}\partial_t - \Delta_h$ appearing in
$({}_\theta\mathcal{D}_{h,t}^\alpha)^2$ (`LevyLeblond_Preprint.tex:515,583`). -/
noncomputable def spaceFractionalDiracSqOp {n : ℕ} (h α θ : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] (Φ : latticeSubgroup n h → ℝ → E)
    (x : latticeSubgroup n h) (t : ℝ) : E :=
  Complex.exp (-Complex.I * θ) •
    fractionalLaplacian h (1 - α) (fun y ↦ deriv (fun s ↦ Φ y s) t) x -
    discreteLaplacian h (fun y ↦ Φ y t) x

/-- Unfolding equation for `spaceFractionalDiracSqOp`. -/
theorem spaceFractionalDiracSqOp_def {n : ℕ} (h α θ : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] (Φ : latticeSubgroup n h → ℝ → E)
    (x : latticeSubgroup n h) (t : ℝ) :
    spaceFractionalDiracSqOp h α θ Φ x t =
      Complex.exp (-Complex.I * θ) •
        fractionalLaplacian h (1 - α) (fun y ↦ deriv (fun s ↦ Φ y s) t) x -
        discreteLaplacian h (fun y ↦ Φ y t) x := by rfl

@[simp, grind =] theorem spaceFractionalDiracSqOp_apply {n : ℕ} (h α θ : ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    (Φ : latticeSubgroup n h → ℝ → E) (x : latticeSubgroup n h) (t : ℝ) :
    spaceFractionalDiracSqOp h α θ Φ x t =
      Complex.exp (-Complex.I * θ) •
        fractionalLaplacian h (1 - α) (fun y ↦ deriv (fun s ↦ Φ y s) t) x -
        discreteLaplacian h (fun y ↦ Φ y t) x := by rfl

private lemma diracSymbol_anticomm {n : ℕ} (h : ℝ) (ξ : Rn n) (w : ClS n)
    (hneg : ∀ j, embedSpatial n (eSpatialNeg n j) * w + w * embedSpatial n (eSpatialNeg n j) = 0)
    (hpos : ∀ j,
      embedSpatial n (eSpatialPos n j) * w + w * embedSpatial n (eSpatialPos n j) = 0) :
    diracSymbol h ξ * w + w * diracSymbol h ξ = 0 := by
  rw [diracSymbol_def, diracSymbolSpatial_def, map_add, map_sum, map_sum, add_mul, mul_add,
    Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  simp only [map_smul, smul_mul_assoc, mul_smul_comm]
  rw [add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.sum_eq_zero (fun j _ ↦ by rw [← smul_add, hneg j, smul_zero]),
    Finset.sum_eq_zero (fun j _ ↦ by rw [← smul_add, hpos j, smul_zero]), add_zero]

/-- Anticommutation $\mathbf{z}_h(\xi)\mathfrak{f} + \mathfrak{f}\mathbf{z}_h(\xi) = 0$
(`LevyLeblond_Preprint.tex:524`). -/
theorem diracSymbol_mul_wittF_add {n : ℕ} (h : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    diracSymbol h ξ * wittF n + wittF n * diracSymbol h ξ = 0 :=
  diracSymbol_anticomm h ξ (wittF n)
    (embedSpatial_eSpatialNeg_mul_wittF n) (embedSpatial_eSpatialPos_mul_wittF n)

/-- Anticommutation $\mathbf{z}_h(\xi)\mathfrak{f}^\dagger +
\mathfrak{f}^\dagger\mathbf{z}_h(\xi) = 0$ (`LevyLeblond_Preprint.tex:524`). -/
theorem diracSymbol_mul_wittFDag_add {n : ℕ} (h : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    diracSymbol h ξ * wittFDag n + wittFDag n * diracSymbol h ξ = 0 :=
  diracSymbol_anticomm h ξ (wittFDag n)
    (embedSpatial_eSpatialNeg_mul_wittFDag n) (embedSpatial_eSpatialPos_mul_wittFDag n)

/-- Momentum-space algebraic symbol factorization (`LevyLeblond_Preprint.tex:525-535`):
$(\mathbf{z}_h(\xi) + \mathfrak{f}(d_h(\xi)^2)^{1-\alpha}\tau + \mathfrak{f}^\dagger
e^{-i\theta})^2 = e^{-i\theta}(d_h(\xi)^2)^{1-\alpha}\tau + d_h(\xi)^2$. -/
theorem spaceFractionalDiracSymbol_sq (n : ℕ) (h α θ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) (τ : ℂ) :
    let sym := diracSymbol h ξ +
      (((laplacianSymbol h ξ ^ (1 - α) : ℝ) : ℂ) * τ) • wittF n +
      Complex.exp (-Complex.I * θ) • wittFDag n
    sym * sym = algebraMap ℂ (ClComplex (n + 1) (n + 1))
      (Complex.exp (-Complex.I * θ) * ((laplacianSymbol h ξ ^ (1 - α) : ℝ) : ℂ) * τ +
        (laplacianSymbol h ξ : ℂ)) := by
  intro sym
  let a : ℂ := ((laplacianSymbol h ξ ^ (1 - α) : ℝ) : ℂ) * τ
  let b : ℂ := Complex.exp (-Complex.I * θ)
  let W : ClS n := a • wittF n + b • wittFDag n
  have hW_sq : W * W = algebraMap ℂ (ClS n) (b * a) := by
    dsimp only [W]; rw [add_mul, mul_add, mul_add]
    simp only [smul_mul_smul_comm, wittF_sq, wittFDag_sq, smul_zero, zero_add, add_zero]
    rw [mul_comm a b, ← smul_add, wittF_mul_wittFDag_add, Algebra.algebraMap_eq_smul_one]
  have hZW : diracSymbol h ξ * W + W * diracSymbol h ξ = 0 := by
    dsimp only [W]
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
      eq_neg_of_add_eq_zero_right (diracSymbol_mul_wittF_add h ξ),
      eq_neg_of_add_eq_zero_right (diracSymbol_mul_wittFDag_add h ξ), smul_neg, smul_neg]; abel
  have hZ_sq : diracSymbol h ξ * diracSymbol h ξ =
      algebraMap ℂ (ClS n) (laplacianSymbol h ξ : ℂ) := by
    rw [diracSymbol_sq, IsScalarTower.algebraMap_apply ℝ ℂ (ClS n), Complex.coe_algebraMap]
  have hexp : (diracSymbol h ξ + W) * (diracSymbol h ξ + W) =
      (diracSymbol h ξ * W + W * diracSymbol h ξ) +
        (diracSymbol h ξ * diracSymbol h ξ + W * W) := by noncomm_ring
  rw [show sym = diracSymbol h ξ + W from by dsimp [sym, W, a, b]; rw [add_assoc],
    hexp, hZW, zero_add, hZ_sq, hW_sq, ← map_add]
  congr 1; dsimp [a, b]; ring

private lemma norm_witt_mul_le {n : ℕ} (a v : ClS n) : ‖a * v‖ ≤ ‖clMulLeftCLM a‖ * ‖v‖ := by
  simpa [clMulLeftCLM_apply] using (clMulLeftCLM a).le_opNorm v

private lemma hasDerivAt_mul_left' {n : ℕ} (a : ClS n) {f : ℝ → ClS n} {f' : ClS n} {t : ℝ}
    (hf : HasDerivAt f f' t) : HasDerivAt (fun s ↦ a * f s) (a * f') t := by
  simpa [Function.comp_def, clMulLeftCLM_apply] using
    ((clMulLeftCLM a).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_discreteDirac' {n : ℕ} (h : ℝ) {Ψ : Lat n h → ℝ → ClS n}
    {x : Lat n h} {t : ℝ} (hdiff : ∀ y, DifferentiableAt ℝ (Ψ y) t) :
    HasDerivAt (fun s ↦ discreteDirac h (fun y ↦ Ψ y s) x)
      (discreteDirac h (fun y ↦ deriv (Ψ y) t) x) t := by
  rw [show (fun s ↦ discreteDirac h (fun y ↦ Ψ y s) x) = fun s ↦ _ from
      funext fun s ↦ discreteDirac_def h _ x, discreteDirac_def]
  exact (HasDerivAt.fun_sum fun j _ ↦ hasDerivAt_mul_left' (embedSpatial n (eSpatialNeg n j))
      (((hdiff _).hasDerivAt.fun_sub (hdiff _).hasDerivAt).fun_const_smul (2 * h : ℂ)⁻¹)).fun_add
    (HasDerivAt.fun_sum fun j _ ↦ hasDerivAt_mul_left' (embedSpatial n (eSpatialPos n j))
      (((((hdiff _).hasDerivAt.fun_const_smul (2 : ℂ)).fun_sub
        (hdiff _).hasDerivAt).fun_sub (hdiff _).hasDerivAt).fun_const_smul (2 * h : ℂ)⁻¹))

/-- Operator square factorization (`LevyLeblond_Preprint.tex:515`):
$({}_\theta\mathcal{D}_{h,t}^\alpha)^2 \Psi = (e^{-i\theta}(-\Delta_h)^{1-\alpha}\partial_t -
\Delta_h)\Psi$ for $\alpha \le 1$. -/
theorem spaceFractionalDirac_sq {n : ℕ} {h α : ℝ} (hα : α ≤ 1) (θ : ℝ)
    {Ψ : latticeSubgroup n h → ℝ → ClComplex (n + 1) (n + 1)} {x : latticeSubgroup n h} {t : ℝ}
    (hsum_dt : Summable (fun y ↦ ‖deriv (fun s ↦ Ψ y s) t‖))
    (hdiff : ∀ y, DifferentiableAt ℝ (fun s ↦ Ψ y s) t)
    (hfl_diff : ∀ y, DifferentiableAt ℝ
      (fun s ↦ fractionalLaplacian h (1 - α) (fun z ↦ deriv (fun τ ↦ Ψ z τ) s) y) t)
    (hfl_sum : Summable (fun y ↦ ‖deriv (fun s ↦
      fractionalLaplacian h (1 - α) (fun z ↦ deriv (fun τ ↦ Ψ z τ) s) y) t‖)) :
    spaceFractionalDirac h α θ (spaceFractionalDirac h α θ Ψ) x t =
      spaceFractionalDiracSqOp h α θ Ψ x t := by
  let σ : ℝ := 1 - α; have hσ : 0 ≤ σ := sub_nonneg.mpr hα
  have hσeq : 1 - α = σ := rfl
  let eT : ℂ := Complex.exp (-Complex.I * θ)
  let Φ : Lat n h → ℝ → ClS n := spaceFractionalDirac h α θ Ψ
  have hderiv_Φ (y : Lat n h) : deriv (Φ y) t =
      discreteDirac h (fun z ↦ deriv (fun s ↦ Ψ z s) t) y +
        wittF n * deriv (fun s ↦ fractionalLaplacian h σ (fun z ↦ deriv (fun τ ↦ Ψ z τ) s) y) t +
        wittFDag n * (eT • deriv (fun s ↦ Ψ y s) t) := by
    rw [show Φ y = fun s ↦ discreteDirac h (fun z ↦ Ψ z s) y +
        wittF n * fractionalLaplacian h σ (fun z ↦ deriv (fun τ ↦ Ψ z τ) s) y +
        wittFDag n * (eT • Ψ y s) from funext fun s ↦ spaceFractionalDirac_def h α θ Ψ y s]
    exact (((hasDerivAt_discreteDirac' h hdiff (x := y)).fun_add
      (hasDerivAt_mul_left' (wittF n) (hfl_diff y).hasDerivAt)).fun_add
      (hasDerivAt_mul_left' (wittFDag n) ((hdiff y).hasDerivAt.fun_const_smul eT))).deriv
  have sm_mul (a : ClS n) {f : Lat n h → ClS n} (hf : Summable fun y ↦ ‖f y‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun y ↦ norm_witt_mul_le a (f y))
      (hf.mul_left ‖clMulLeftCLM a‖)
  have hs1 := summable_discreteDirac hsum_dt; have hs2 := sm_mul (wittF n) hfl_sum
  have hs_sm : Summable (fun y ↦ ‖eT • deriv (fun s ↦ Ψ y s) t‖) := by
    simpa [norm_smul] using hsum_dt.mul_left ‖eT‖
  have hs12 : Summable (fun y ↦ ‖discreteDirac h (fun z ↦ deriv (fun s ↦ Ψ z s) t) y +
      wittF n * deriv (fun s ↦ fractionalLaplacian h σ (fun z ↦ deriv (fun τ ↦ Ψ z τ) s) y) t‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_add_le _ _) (hs1.add hs2)
  have hdirac_Φ : discreteDirac h (fun y ↦ Φ y t) x = -discreteLaplacian h (fun y ↦ Ψ y t) x -
      wittF n * fractionalLaplacian h σ (discreteDirac h (fun z ↦ deriv (fun s ↦ Ψ z s) t)) x -
      wittFDag n * (eT • discreteDirac h (fun y ↦ Ψ y t) x) := by
    simp_rw [Φ, spaceFractionalDirac_def, hσeq]
    rw [discreteDirac_add, discreteDirac_add, discreteDirac_sq,
      ← neg_neg (discreteDirac h (fun y ↦ wittF n *
        fractionalLaplacian h σ (fun z ↦ deriv (fun s ↦ Ψ z s) t) y) x),
      ← wittF_mul_discreteDirac, discreteDirac_fractionalLaplacian hσ hsum_dt x,
      ← neg_neg (discreteDirac h (fun y ↦ wittFDag n * (eT • Ψ y t)) x),
      ← wittFDag_mul_discreteDirac, discreteDirac_smul]; abel
  have hfl_Φ : wittF n * fractionalLaplacian h σ (fun y ↦ deriv (Φ y) t) x =
      wittF n * fractionalLaplacian h σ (discreteDirac h (fun z ↦ deriv (fun s ↦ Ψ z s) t)) x +
        eT • ((wittF n * wittFDag n) *
          fractionalLaplacian h σ (fun y ↦ deriv (fun s ↦ Ψ y s) t) x) := by
    have hwF := map_fractionalLaplacian_of_summable hσ (clMulLeftCLM (wittF n)) hfl_sum x
    have hwFD := map_fractionalLaplacian_of_summable hσ (clMulLeftCLM (wittFDag n)) hs_sm x
    simp only [clMulLeftCLM_apply] at hwF hwFD; simp_rw [hderiv_Φ]
    rw [fractionalLaplacian_add hσ hs12 (sm_mul (wittFDag n) hs_sm),
      fractionalLaplacian_add hσ hs1 hs2, ← hwF, ← hwFD, fractionalLaplacian_smul]
    simp only [mul_add, ← mul_assoc, wittF_sq, zero_mul, add_zero, mul_smul_comm]
  have hdag_Φ : wittFDag n * (eT • Φ x t) =
      wittFDag n * (eT • discreteDirac h (fun y ↦ Ψ y t) x) +
        eT • ((wittFDag n * wittF n) *
          fractionalLaplacian h σ (fun y ↦ deriv (fun s ↦ Ψ y s) t) x) := by
    dsimp [Φ]; rw [spaceFractionalDirac_def, hσeq, smul_add, smul_add, mul_add, mul_add]
    rw [show wittFDag n * (eT • (wittFDag n * (eT • Ψ x t))) = 0 by
      simp only [mul_smul_comm, ← mul_assoc, wittFDag_sq, zero_mul, smul_zero], add_zero]
    simp only [mul_smul_comm, ← mul_assoc]
  rw [spaceFractionalDirac_def, spaceFractionalDiracSqOp_def, hσeq]
  rw [show discreteDirac h (fun y ↦ spaceFractionalDirac h α θ Ψ y t) x +
      wittF n * fractionalLaplacian h σ (fun y ↦ deriv (fun s ↦
        spaceFractionalDirac h α θ Ψ y s) t) x +
      wittFDag n * (Complex.exp (-Complex.I * θ) • spaceFractionalDirac h α θ Ψ x t) =
      discreteDirac h (fun y ↦ Φ y t) x +
        wittF n * fractionalLaplacian h σ (fun y ↦ deriv (Φ y) t) x +
        wittFDag n * (eT • Φ x t) from rfl]
  rw [hdirac_Φ, hfl_Φ, hdag_Φ,
    show ∀ L A B P Q : ClS n, (-L - A - B) + (A + P) + (B + Q) = (P + Q) - L by intros; abel,
    ← smul_add, ← add_mul, wittF_mul_wittFDag_add, one_mul]

private lemma wittComp_deriv_eq {n : ℕ} {f : ℝ → ClS n} {t : ℝ}
    (hdiff : ∀ m : Fin 4, DifferentiableAt ℝ (fun s ↦ wittComp n m (f s)) t) (m : Fin 4) :
    DifferentiableAt ℝ f t ∧ wittComp n m (deriv f t) = deriv (fun s ↦ wittComp n m (f s)) t := by
  have hfd : DifferentiableAt ℝ f t := by
    rw [show f = fun s ↦ embedSpatialCLM n (wittComp n 0 (f s)) +
        clMulLeftCLM (wittF n) (embedSpatialCLM n (wittComp n 1 (f s))) +
        clMulLeftCLM (wittFDag n) (embedSpatialCLM n (wittComp n 2 (f s))) +
        clMulLeftCLM (wittF n * wittFDag n) (embedSpatialCLM n (wittComp n 3 (f s))) from
      funext fun s ↦ by
        simpa [embedSpatialCLM_apply, clMulLeftCLM_apply] using wittAnsatz_eq n (f s)]
    have dE (k : Fin 4) :=
      ((embedSpatialCLM n).restrictScalars ℝ).differentiableAt.comp t (hdiff k)
    have dL (a : ClS n) (k : Fin 4) :=
      ((clMulLeftCLM a).restrictScalars ℝ).differentiableAt.comp t (dE k)
    exact (((dE 0).add (dL (wittF n) 1)).add (dL (wittFDag n) 2)).add
      (dL (wittF n * wittFDag n) 3)
  exact ⟨hfd, by
    simpa [wittCompCLM_apply, Function.comp_def] using (((wittCompCLM n m).restrictScalars ℝ
      ).hasFDerivAt.comp_hasDerivAt t hfd.hasDerivAt).deriv.symm⟩

private lemma summable_deriv_of_wittComp {n : ℕ} {h : ℝ} {Ψ : Lat n h → ℝ → ClS n} {t : ℝ}
    (hsum_dt : ∀ m : Fin 4, Summable (fun y ↦ ‖deriv (fun s ↦ wittComp n m (Ψ y s)) t‖))
    (hdiff : ∀ y (m : Fin 4), DifferentiableAt ℝ (fun s ↦ wittComp n m (Ψ y s)) t) :
    Summable (fun y ↦ ‖deriv (fun s ↦ Ψ y s) t‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun y ↦ ?_)
    ((((hsum_dt 0).add ((hsum_dt 1).mul_left ‖clMulLeftCLM (wittF n)‖)).add
      ((hsum_dt 2).mul_left ‖clMulLeftCLM (wittFDag n)‖)).add
      ((hsum_dt 3).mul_left ‖clMulLeftCLM (wittF n * wittFDag n)‖))
  conv_lhs => rw [wittAnsatz_eq n (deriv (fun s ↦ Ψ y s) t)]
  simp only [(wittComp_deriv_eq (hdiff y) _).2]
  have hn {a : ClS n} {v : ClN n} : ‖a * embedSpatial n v‖ ≤ ‖clMulLeftCLM a‖ * ‖v‖ := by
    simpa using norm_witt_mul_le a (embedSpatial n v)
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add (by simp) hn)) hn)) hn)

/-- Witt-component decomposition of ${}_\theta\mathcal{D}_{h,t}^\alpha \Psi$
(`LevyLeblond_Preprint.tex:634-639`) for $\alpha \le 1$. -/
theorem wittComp_spaceFractionalDirac {n : ℕ} {h α : ℝ} (hα : α ≤ 1) (θ : ℝ)
    (Ψ : latticeSubgroup n h → ℝ → ClComplex (n + 1) (n + 1)) (x : latticeSubgroup n h) (t : ℝ)
    (hsum_dt : ∀ m : Fin 4, Summable (fun y ↦ ‖deriv (fun s ↦ wittComp n m (Ψ y s)) t‖))
    (hdiff : ∀ y (m : Fin 4), DifferentiableAt ℝ (fun s ↦ wittComp n m (Ψ y s)) t) :
    (wittComp n 0 (spaceFractionalDirac h α θ Ψ x t) =
      discreteDiracSpatial h (fun y ↦ wittComp n 0 (Ψ y t)) x +
        Complex.exp (-Complex.I * θ) • wittComp n 1 (Ψ x t)) ∧
    (wittComp n 1 (spaceFractionalDirac h α θ Ψ x t) =
      -discreteDiracSpatial h (fun y ↦ wittComp n 1 (Ψ y t)) x +
        fractionalLaplacian h (1 - α) (fun y ↦ deriv (fun s ↦ wittComp n 0 (Ψ y s)) t) x) ∧
    (wittComp n 2 (spaceFractionalDirac h α θ Ψ x t) =
      -discreteDiracSpatial h (fun y ↦ wittComp n 2 (Ψ y t)) x +
        Complex.exp (-Complex.I * θ) • (wittComp n 0 (Ψ x t) + wittComp n 3 (Ψ x t))) ∧
    (wittComp n 3 (spaceFractionalDirac h α θ Ψ x t) =
      discreteDiracSpatial h (fun y ↦ wittComp n 3 (Ψ y t)) x +
        fractionalLaplacian h (1 - α) (fun y ↦ deriv (fun s ↦ wittComp n 2 (Ψ y s)) t) x -
        Complex.exp (-Complex.I * θ) • wittComp n 1 (Ψ x t)) := by
  have hσ : 0 ≤ 1 - α := sub_nonneg.mpr hα
  have hsum_all := summable_deriv_of_wittComp hsum_dt hdiff
  let flC (m : Fin 4) := fractionalLaplacian h (1 - α)
    (fun y ↦ deriv (fun s ↦ wittComp n m (Ψ y s)) t) x
  have hc (m : Fin 4) :
      wittComp n m (fractionalLaplacian h (1 - α) (fun y ↦ deriv (Ψ y) t) x) = flC m := by
    rw [wittComp_fractionalLaplacian hσ m hsum_all x]
    congr 1; ext y; exact (wittComp_deriv_eq (hdiff y) m).2
  let eT := Complex.exp (-Complex.I * θ)
  have hf_term : wittF n * fractionalLaplacian h (1 - α) (fun y ↦ deriv (Ψ y) t) x =
      wittF n * embedSpatial n (flC 0) + (wittF n * wittFDag n) * embedSpatial n (flC 2) := by
    conv_lhs => rw [wittAnsatz_eq n (fractionalLaplacian h (1 - α) (fun y ↦ deriv (Ψ y) t) x),
      hc 0, hc 1, hc 2, hc 3]
    rw [mul_add, mul_add, mul_add, ← mul_assoc (wittF n) (wittF n), wittF_sq, zero_mul, add_zero,
      ← mul_assoc (wittF n) (wittF n * wittFDag n), ← mul_assoc (wittF n) (wittF n), wittF_sq,
      zero_mul, zero_mul, add_zero, ← mul_assoc (wittF n) (wittFDag n)]
  have hfd_term : wittFDag n * (eT • Ψ x t) =
      embedSpatial n (eT • wittComp n 1 (Ψ x t)) +
        wittFDag n * embedSpatial n (eT • (wittComp n 0 (Ψ x t) + wittComp n 3 (Ψ x t))) -
        (wittF n * wittFDag n) * embedSpatial n (eT • wittComp n 1 (Ψ x t)) := by
    have hp := congrArg (· * embedSpatial n (wittComp n 1 (Ψ x t))) (wittF_mul_wittFDag_add n)
    rw [add_mul, one_mul, mul_assoc (wittFDag n)] at hp
    have hmul : wittFDag n * Ψ x t = embedSpatial n (wittComp n 1 (Ψ x t)) +
        wittFDag n * embedSpatial n (wittComp n 0 (Ψ x t) + wittComp n 3 (Ψ x t)) -
        (wittF n * wittFDag n) * embedSpatial n (wittComp n 1 (Ψ x t)) := by
      conv_lhs => rw [wittAnsatz_eq n (Ψ x t)]
      rw [mul_add, mul_add, mul_add, ← mul_assoc (wittFDag n) (wittFDag n), wittFDag_sq,
        zero_mul, add_zero, ← mul_assoc (wittFDag n) (wittF n * wittFDag n),
        wittFDag_mul_wittF_mul_wittFDag, eq_sub_of_add_eq' hp, map_add, mul_add]; abel
    rw [mul_smul_comm, hmul, smul_sub, smul_add]; simp only [map_smul, mul_smul_comm]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [spaceFractionalDirac_def, map_add, map_add, hf_term, hfd_term]
      simp only [map_add, map_sub, wittComp_zero_discreteDirac, wittComp_one_discreteDirac,
        wittComp_two_discreteDirac, wittComp_three_discreteDirac, wittComp_embedSpatial,
        wittComp_wittF_mul_embedSpatial, wittComp_wittFDag_mul_embedSpatial,
        wittComp_wittF_mul_wittFDag_mul_embedSpatial, ↓reduceIte, Fin.reduceEq]; abel

/-! ### 3. Integro-Differential-Difference Representations (Lemma 3.1, at $\alpha = 1$) -/

/-- **Lemma 3.1** (`LevyLeblond_Preprint.tex:555-574`, repaired at $\alpha = 1$):
integro-differential-difference representation of ${}_\theta\mathcal{D}_{h,t}^\alpha \Psi$ for
$0 < \alpha \le 1$, $h > 0$, and $\ell_1$ time derivative (at $\alpha = 1$, the last term has
$\mathfrak{f}^\dagger e^{-i\theta}\Psi$ rather than the source's spurious $\partial_t\Psi$). -/
theorem spaceFractionalDirac_integro_diff_repr {n : ℕ} {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α)
    (_hα1 : α ≤ 1) (θ : ℝ) (Ψ : latticeSubgroup n h → ℝ → ClComplex (n + 1) (n + 1))
    (x : latticeSubgroup n h) (t : ℝ) (hsum_dt : Summable (fun y ↦ ‖deriv (fun τ ↦ Ψ y τ) t‖)) :
    (α < 1 →
      spaceFractionalDirac h α θ Ψ x t =
        discreteDirac h (fun y ↦ Ψ y t) x +
          (∫ s in Ioi (0 : ℝ), gelfandShilov (α - 1) s •
            (fractionalSemigroup h 1 0 s (fun y ↦ wittF n * deriv (fun τ ↦ Ψ y τ) t) x -
              wittF n * deriv (fun τ ↦ Ψ x τ) t)) +
          wittFDag n * (Complex.exp (-Complex.I * θ) • Ψ x t)) ∧
    (α = 1 →
      spaceFractionalDirac h 1 θ Ψ x t =
        discreteDirac h (fun y ↦ Ψ y t) x +
          wittF n * deriv (fun τ ↦ Ψ x τ) t +
          wittFDag n * (Complex.exp (-Complex.I * θ) • Ψ x t)) := by
  refine ⟨fun hα_lt ↦ ?_, fun _ ↦ ?_⟩
  · have hσ0 : 0 < 1 - α := sub_pos.mpr hα_lt
    have hsum_F : Summable (fun y ↦ ‖wittF n * deriv (fun τ ↦ Ψ y τ) t‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun y ↦ norm_witt_mul_le _ _)
        (hsum_dt.mul_left ‖clMulLeftCLM (wittF n)‖)
    have hfl := map_fractionalLaplacian_of_summable hσ0.le (clMulLeftCLM (wittF n)) hsum_dt x
    have hbr := fractionalLaplacian_bochner_repr hh hσ0 (sub_lt_self 1 hα0) hsum_F x
    rw [show -(1 - α) = α - 1 by ring] at hbr
    simp_rw [clMulLeftCLM_apply] at hfl
    rw [spaceFractionalDirac_def, hfl, hbr]; rfl
  · rw [spaceFractionalDirac_one hh θ x t hsum_dt, semidiscreteDirac_def]

/-- **Lemma 3.1** (`LevyLeblond_Preprint.tex:576-583`): integro-differential-difference
representation of $(e^{-i\theta}(-\Delta_h)^{1-\alpha}\partial_t - \Delta_h)\Psi$ for
$0 < \alpha \le 1$, $h > 0$, and $\ell_1$ time derivative. -/
theorem spaceFractionalDiracSqOp_integro_diff_repr {n : ℕ} {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α)
    (_hα1 : α ≤ 1) (θ : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [CompleteSpace E] (Ψ : latticeSubgroup n h → ℝ → E)
    (x : latticeSubgroup n h) (t : ℝ) (hsum_dt : Summable (fun y ↦ ‖deriv (fun τ ↦ Ψ y τ) t‖)) :
    (α < 1 →
      spaceFractionalDiracSqOp h α θ Ψ x t =
        (∫ s in Ioi (0 : ℝ), gelfandShilov (α - 1) s •
          (fractionalSemigroup h 1 0 s
            (fun y ↦ Complex.exp (-Complex.I * θ) • deriv (fun τ ↦ Ψ y τ) t) x -
            Complex.exp (-Complex.I * θ) • deriv (fun τ ↦ Ψ x τ) t)) -
          discreteLaplacian h (fun y ↦ Ψ y t) x) ∧
    (α = 1 →
      spaceFractionalDiracSqOp h 1 θ Ψ x t =
        Complex.exp (-Complex.I * θ) • deriv (fun τ ↦ Ψ x τ) t -
          discreteLaplacian h (fun y ↦ Ψ y t) x) := by
  refine ⟨fun hα_lt ↦ ?_, fun _ ↦ ?_⟩
  · have hσ0 : 0 < 1 - α := sub_pos.mpr hα_lt
    have hsum_e : Summable (fun y ↦ ‖Complex.exp (-Complex.I * θ) •
        deriv (fun τ ↦ Ψ y τ) t‖) := by
      simpa [norm_smul] using hsum_dt.mul_left ‖Complex.exp (-Complex.I * θ)‖
    have hbr := fractionalLaplacian_bochner_repr hh hσ0 (sub_lt_self 1 hα0) hsum_e x
    rw [show -(1 - α) = α - 1 by ring] at hbr
    rw [spaceFractionalDiracSqOp_def, ← fractionalLaplacian_smul, hbr]
  · rw [spaceFractionalDiracSqOp_def, sub_self, fractionalLaplacian_zero hh hsum_dt]

/-! ### 4. Coupled Parabolic-Dirac Equivalence (Theorem 3.2 and Remark 3.2) -/

private lemma fractionalLaplacian_one_sub_eq_neg_discreteLaplacian_iff {n : ℕ} {h α : ℝ}
    (hn : 1 ≤ n) (hh : 0 < h) (hα0 : 0 < α) (hα1 : α ≤ 1)
    {u v : Lat n h → ClN n} (hu : Summable (fun x ↦ ‖u x‖)) (hv : Summable (fun x ↦ ‖v x‖)) :
    (∀ x : Lat n h, fractionalLaplacian h (1 - α) u x = -discreteLaplacian h v x) ↔
      (∀ x : Lat n h, u x = fractionalLaplacian h α v x) := by
  let μQ := volume.restrict (brillouinZone n h)
  have hmult_iff {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) :
      (∀ x : Lat n h, fractionalLaplacian h σ₁ u x = fractionalLaplacian h σ₂ v x) ↔
        (fun ξ ↦ ((laplacianSymbol h ξ ^ σ₁ : ℝ) : ℂ) • discreteFourier h u ξ) =ᵐ[μQ]
          fun ξ ↦ ((laplacianSymbol h ξ ^ σ₂ : ℝ) : ℂ) • discreteFourier h v ξ := by
    have hL2 : (∀ x, fractionalLaplacian h σ₁ u x = fractionalLaplacian h σ₂ v x) ↔
        (discreteFourierL2Equiv n hh ((memLp_fractionalLaplacian hh hσ₁ hu).toLp _) :
          Rn n → ClN n) =ᵐ[μQ] (discreteFourierL2Equiv n hh
            ((memLp_fractionalLaplacian hh hσ₂ hv).toLp _) : Rn n → ClN n) := by
      rw [← Lp.ext_iff, (discreteFourierL2Equiv n hh).injective.eq_iff, L2Lattice.ext_iff hh]
      exact forall_congr' fun x ↦ by simp_rw [L2Lattice.coeFn_toLp_apply hh]
    exact hL2.trans ⟨fun hae ↦ (discreteFourierL2Equiv_fractionalLaplacian hh hσ₁ hu).symm.trans
        (hae.trans (discreteFourierL2Equiv_fractionalLaplacian hh hσ₂ hv)),
      fun hae ↦ (discreteFourierL2Equiv_fractionalLaplacian hh hσ₁ hu).trans
        (hae.trans (discreteFourierL2Equiv_fractionalLaplacian hh hσ₂ hv).symm)⟩
  have hlhs : (∀ x, fractionalLaplacian h (1 - α) u x = -discreteLaplacian h v x) ↔
      (fun ξ ↦ ((laplacianSymbol h ξ ^ (1 - α) : ℝ) : ℂ) • discreteFourier h u ξ) =ᵐ[μQ]
        fun ξ ↦ ((laplacianSymbol h ξ ^ (1 : ℝ) : ℝ) : ℂ) • discreteFourier h v ξ := by
    simp_rw [← fractionalLaplacian_one hh hv]; exact hmult_iff (sub_nonneg.mpr hα1) zero_le_one
  have hrhs : (∀ x, u x = fractionalLaplacian h α v x) ↔
      (fun ξ ↦ ((laplacianSymbol h ξ ^ (0 : ℝ) : ℝ) : ℂ) • discreteFourier h u ξ) =ᵐ[μQ]
        fun ξ ↦ ((laplacianSymbol h ξ ^ α : ℝ) : ℂ) • discreteFourier h v ξ :=
    (forall_congr' fun x ↦ by rw [fractionalLaplacian_zero hh hu x]).trans
      (hmult_iff le_rfl hα0.le)
  rw [hlhs, hrhs]
  have hne0 : ∀ᵐ ξ : Rn n ∂μQ, ξ ≠ 0 :=
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    ae_mono Measure.restrict_le_self (ae_iff.mpr (by simp))
  constructor <;> intro hae <;>
    filter_upwards [hae, ae_restrict_mem (measurableSet_brillouinZone n h), hne0]
      with ξ hξ hQ h0 <;>
    have hd := laplacianSymbol_pos_of_mem_brillouinZone_ne_zero hh hQ h0
  · have hm := congrArg (((laplacianSymbol h ξ ^ (-(1 - α)) : ℝ) : ℂ) • ·) hξ
    rw [smul_smul, ← Complex.ofReal_mul, ← Real.rpow_add hd, neg_add_cancel, Real.rpow_zero,
      smul_smul, ← Complex.ofReal_mul, ← Real.rpow_add hd] at hm
    simpa [show -(1 - α) + 1 = α by ring] using hm
  · have hm := congrArg (((laplacianSymbol h ξ ^ (1 - α) : ℝ) : ℂ) • ·) hξ
    rw [smul_smul, ← Complex.ofReal_mul, ← Real.rpow_add hd, add_zero, smul_smul,
      ← Complex.ofReal_mul, ← Real.rpow_add hd] at hm
    simpa [show (1 - α) + α = 1 by ring] using hm

/-- Pointwise Witt-component equivalence for null solutions of ${}_\theta\mathcal{D}_{h,t}^\alpha$
(`LevyLeblond_Preprint.tex:590-669`) on $\ell_1(h\mathbb{Z}^n)$ for $1 \le n$, $h > 0$, and
$0 < \alpha \le 1$. -/
theorem spaceFractionalDirac_eq_zero_iff {n : ℕ} {h α : ℝ} (hn : 1 ≤ n) (hh : 0 < h)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (θ : ℝ)
    (Ψ : latticeSubgroup n h → ℝ → ClComplex (n + 1) (n + 1)) (t : ℝ)
    (hsum : ∀ m : Fin 4, Summable (fun x ↦ ‖wittComp n m (Ψ x t)‖) ∧
      Summable (fun x ↦ ‖deriv (fun s ↦ wittComp n m (Ψ x s)) t‖))
    (hdiff : ∀ x (m : Fin 4), DifferentiableAt ℝ (fun s ↦ wittComp n m (Ψ x s)) t) :
    (∀ x : latticeSubgroup n h, spaceFractionalDirac h α θ Ψ x t = 0) ↔
      (∀ x : latticeSubgroup n h,
        deriv (fun s ↦ wittComp n 0 (Ψ x s)) t =
          -(Complex.exp (Complex.I * θ) •
            fractionalLaplacian h α (fun y ↦ wittComp n 0 (Ψ y t)) x) ∧
        deriv (fun s ↦ wittComp n 2 (Ψ x s)) t =
          -(Complex.exp (Complex.I * θ) •
            fractionalLaplacian h α (fun y ↦ wittComp n 2 (Ψ y t)) x) ∧
        wittComp n 1 (Ψ x t) =
          -(Complex.exp (Complex.I * θ) •
            discreteDiracSpatial h (fun y ↦ wittComp n 0 (Ψ y t)) x) ∧
        wittComp n 3 (Ψ x t) =
          Complex.exp (Complex.I * θ) •
            discreteDiracSpatial h (fun y ↦ wittComp n 2 (Ψ y t)) x - wittComp n 0 (Ψ x t)) := by
  let eT := Complex.exp (Complex.I * θ); let eTm := Complex.exp (-Complex.I * θ)
  have hcomp_iff : (∀ x : Lat n h, spaceFractionalDirac h α θ Ψ x t = 0) ↔ (∀ x : Lat n h,
      discreteDiracSpatial h (fun y ↦ wittComp n 0 (Ψ y t)) x + eTm • wittComp n 1 (Ψ x t) = 0 ∧
      -discreteDiracSpatial h (fun y ↦ wittComp n 1 (Ψ y t)) x +
        fractionalLaplacian h (1 - α) (fun y ↦ deriv (fun s ↦ wittComp n 0 (Ψ y s)) t) x = 0 ∧
      -discreteDiracSpatial h (fun y ↦ wittComp n 2 (Ψ y t)) x +
        eTm • (wittComp n 0 (Ψ x t) + wittComp n 3 (Ψ x t)) = 0 ∧
      discreteDiracSpatial h (fun y ↦ wittComp n 3 (Ψ y t)) x +
        fractionalLaplacian h (1 - α) (fun y ↦ deriv (fun s ↦ wittComp n 2 (Ψ y s)) t) x -
        eTm • wittComp n 1 (Ψ x t) = 0) := by
    refine forall_congr' fun x ↦ ?_; rw [eq_zero_iff_forall_wittComp_eq_zero]
    simp_rw [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
    obtain ⟨h0, h1, h2, h3⟩ :=
      wittComp_spaceFractionalDirac hα1 θ Ψ x t (fun m ↦ (hsum m).2) hdiff
    exact ⟨fun ⟨a, b, c, d⟩ ↦ ⟨h0 ▸ a, h1 ▸ b, h2 ▸ c, h3 ▸ d⟩,
      fun ⟨a, b, c, d⟩ ↦ ⟨h0.symm ▸ a, h1.symm ▸ b, h2.symm ▸ c, h3.symm ▸ d⟩⟩
  rw [hcomp_iff]
  have he1 : eT * eTm = 1 := by
    dsimp [eT, eTm]; rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have he2 : eTm * eT = 1 := mul_comm eT eTm ▸ he1
  have hfl_iff (m : Fin 4) :
      (∀ x, fractionalLaplacian h (1 - α) (fun y ↦ deriv (fun s ↦ wittComp n m (Ψ y s)) t) x =
        eT • discreteLaplacian h (fun y ↦ wittComp n m (Ψ y t)) x) ↔
      (∀ x, deriv (fun s ↦ wittComp n m (Ψ x s)) t =
        -(eT • fractionalLaplacian h α (fun y ↦ wittComp n m (Ψ y t)) x)) := by
    have hsum_neg : Summable (fun z ↦ ‖-(eT • wittComp n m (Ψ z t))‖) := by
      simpa [norm_neg, norm_smul] using (hsum m).1.mul_left ‖eT‖
    have hr := fractionalLaplacian_one_sub_eq_neg_discreteLaplacian_iff hn hh hα0 hα1 (hsum m).2
      hsum_neg
    simp_rw [discreteLaplacian_neg, discreteLaplacian_smul, neg_neg, fractionalLaplacian_neg,
      fractionalLaplacian_smul] at hr; exact hr
  constructor
  · intro hall
    have h1fn : (fun y ↦ wittComp n 1 (Ψ y t)) = fun y ↦
        -(eT • discreteDiracSpatial h (fun z ↦ wittComp n 0 (Ψ z t)) y) := funext fun y ↦ by
      have hm := congrArg (eT • ·) (hall y).1
      rw [smul_add, smul_smul, he1, one_smul, smul_zero] at hm
      exact eq_neg_of_add_eq_zero_right hm
    have h3fn : (fun y ↦ wittComp n 3 (Ψ y t)) = fun y ↦ eT •
        discreteDiracSpatial h (fun z ↦ wittComp n 2 (Ψ z t)) y - wittComp n 0 (Ψ y t) :=
      funext fun y ↦ by
        have hm := congrArg (eT • ·) (hall y).2.2.1
        rw [smul_add, smul_neg, smul_smul, he1, one_smul, smul_zero, neg_add_eq_zero] at hm
        exact eq_sub_of_add_eq' hm.symm
    have h0eq := (hfl_iff 0).mp fun x ↦ by
      have h1x := (hall x).2.1
      rw [h1fn, discreteDiracSpatial_neg, discreteDiracSpatial_smul, neg_neg,
        discreteDiracSpatial_sq] at h1x
      exact eq_of_sub_eq_zero (by rw [← h1x, smul_neg]; abel)
    have h2eq := (hfl_iff 2).mp fun x ↦ by
      have h3x := (hall x).2.2.2
      rw [h3fn, congrFun h1fn x, discreteDiracSpatial_sub, discreteDiracSpatial_smul,
        discreteDiracSpatial_sq, smul_neg, smul_neg, smul_smul, he2, one_smul] at h3x
      exact eq_of_sub_eq_zero (by rw [← h3x]; abel)
    exact fun x ↦ ⟨h0eq x, h2eq x, congrFun h1fn x, congrFun h3fn x⟩
  · intro hall
    have h0eq := (hfl_iff 0).mpr fun x ↦ (hall x).1
    have h2eq := (hfl_iff 2).mpr fun x ↦ (hall x).2.1
    have h1fn : (fun y ↦ wittComp n 1 (Ψ y t)) = _ := funext fun y ↦ (hall y).2.2.1
    have h3fn : (fun y ↦ wittComp n 3 (Ψ y t)) = _ := funext fun y ↦ (hall y).2.2.2
    refine fun x ↦ ⟨?_, ?_, ?_, ?_⟩
    · rw [(hall x).2.2.1, smul_neg, smul_smul, he2, one_smul, add_neg_cancel]
    · rw [h1fn, discreteDiracSpatial_neg, discreteDiracSpatial_smul, neg_neg,
        discreteDiracSpatial_sq, h0eq x, smul_neg]; abel
    · rw [(hall x).2.2.2, add_sub_cancel, smul_smul, he2, one_smul, neg_add_cancel]
    · rw [h3fn, (hall x).2.2.1, h2eq x, discreteDiracSpatial_sub, discreteDiracSpatial_smul,
        discreteDiracSpatial_sq, smul_neg, smul_neg, smul_smul, he2, one_smul]; abel

/-- **Theorem 3.2** (`CoupledSystemParabolicDiract`, `LevyLeblond_Preprint.tex:590-611`):
for $1 \le n$, $h > 0$, $0 < \alpha \le 1$, $|\theta| \le \alpha\pi/2$, and $t \ge 0$, if
$\Psi^{[m]}(\cdot, t), \partial_t\Psi^{[m]}(\cdot, t) \in \mathcal{S}$ and each component is
differentiable at $t$, then ${}_\theta\mathcal{D}_{h,t}^\alpha\Psi = 0$ iff
$\partial_t\Psi^{[m]} = -e^{i\theta}(-\Delta_h)^\alpha\Psi^{[m]}$ ($m = 0, 2$),
$\Psi^{[1]} = -e^{i\theta}D_h\Psi^{[0]}$, and $\Psi^{[3]} = e^{i\theta}D_h\Psi^{[2]} -
\Psi^{[0]}$. -/
theorem coupledSystemParabolicDiract {n : ℕ} {h α : ℝ} (hn : 1 ≤ n) (hh : 0 < h) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (θ : ℝ) (_hθ : |θ| ≤ α * Real.pi / 2)
    (Ψ : latticeSubgroup n h → ℝ → ClComplex (n + 1) (n + 1)) (t : ℝ) (_ht : 0 ≤ t)
    (hS : ∀ (m : Fin 4), IsRapidDecayLattice (fun x ↦ wittComp n m (Ψ x t)) ∧
      IsRapidDecayLattice (fun x ↦ deriv (fun s ↦ wittComp n m (Ψ x s)) t))
    (hdiff : ∀ x (m : Fin 4), DifferentiableAt ℝ (fun s ↦ wittComp n m (Ψ x s)) t) :
    (∀ x : latticeSubgroup n h, spaceFractionalDirac h α θ Ψ x t = 0) ↔
      (∀ x : latticeSubgroup n h,
        deriv (fun s ↦ wittComp n 0 (Ψ x s)) t =
          -(Complex.exp (Complex.I * θ) •
            fractionalLaplacian h α (fun y ↦ wittComp n 0 (Ψ y t)) x) ∧
        deriv (fun s ↦ wittComp n 2 (Ψ x s)) t =
          -(Complex.exp (Complex.I * θ) •
            fractionalLaplacian h α (fun y ↦ wittComp n 2 (Ψ y t)) x) ∧
        wittComp n 1 (Ψ x t) =
          -(Complex.exp (Complex.I * θ) •
            discreteDiracSpatial h (fun y ↦ wittComp n 0 (Ψ y t)) x) ∧
        wittComp n 3 (Ψ x t) =
          Complex.exp (Complex.I * θ) •
            discreteDiracSpatial h (fun y ↦ wittComp n 2 (Ψ y t)) x - wittComp n 0 (Ψ x t)) :=
  spaceFractionalDirac_eq_zero_iff hn hh hα0 hα1 θ Ψ t
    (fun m ↦ ⟨(hS m).1.summable_norm hh, (hS m).2.summable_norm hh⟩) hdiff

/-- **Remark 3.2** (`LevyLeblond_Preprint.tex:672-674`): under the conditions of Theorem 3.2,
null solutions $\Psi$ of ${}_\theta\mathcal{D}_{h,t}^\alpha$ have $\Psi^{[0]}, \Psi^{[2]}$ solving
$(e^{-i\theta}\partial_t + (-\Delta_h)^\alpha)\Psi^{[m]} = 0$ ($m = 0, 2$). -/
theorem coupledSystemParabolicDiract_remark {n : ℕ} {h α : ℝ} (hn : 1 ≤ n) (hh : 0 < h)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (θ : ℝ) (hθ : |θ| ≤ α * Real.pi / 2)
    (Ψ : latticeSubgroup n h → ℝ → ClComplex (n + 1) (n + 1)) (t : ℝ) (ht : 0 ≤ t)
    (hS : ∀ (m : Fin 4), IsRapidDecayLattice (fun x ↦ wittComp n m (Ψ x t)) ∧
      IsRapidDecayLattice (fun x ↦ deriv (fun s ↦ wittComp n m (Ψ x s)) t))
    (hdiff : ∀ x (m : Fin 4), DifferentiableAt ℝ (fun s ↦ wittComp n m (Ψ x s)) t)
    (hnull : ∀ x : latticeSubgroup n h, spaceFractionalDirac h α θ Ψ x t = 0) :
    (∀ x : latticeSubgroup n h,
      spaceFractionalHeatOp h α θ (fun y s ↦ wittComp n 0 (Ψ y s)) x t = 0) ∧
    (∀ x : latticeSubgroup n h,
      spaceFractionalHeatOp h α θ (fun y s ↦ wittComp n 2 (Ψ y s)) x t = 0) := by
  have hsys := (coupledSystemParabolicDiract hn hh hα0 hα1 θ hθ Ψ t ht hS hdiff).mp hnull
  have hexp : Complex.exp (-Complex.I * θ) * Complex.exp (Complex.I * θ) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩ <;> simp only [spaceFractionalHeatOp_def, (hsys x).1,
    (hsys x).2.1, smul_neg, smul_smul, hexp, one_smul, neg_add_cancel]

/-! ### 5. Erratum 3 Counterexamples (`LevyLeblond_Preprint.tex:542, 551, 572`) -/

/-- **Erratum 3a**: for $n \ge 1$, $h > 0$, and $0 < \sigma < 1$, $(d_h(\xi)^2)^\sigma$ is not
$C^2$ at $\xi = 0$, refuting the claim at `LevyLeblond_Preprint.tex:542` that
$(d_h(\xi)^2)^\sigma \in C^\infty(Q_h)$. -/
theorem laplacianSymbol_rpow_not_contDiffAt_zero {n : ℕ} {h σ : ℝ} (hn : 1 ≤ n) (hh : 0 < h)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ¬ ContDiffAt ℝ 2 (fun ξ : EuclideanSpace ℝ (Fin n) ↦ laplacianSymbol h ξ ^ σ) 0 := by
  intro hc
  let j₀ : Fin n := ⟨0, hn⟩
  let e₀ : Rn n := WithLp.toLp 2 (Pi.single j₀ (1 : ℝ))
  let g : ℝ → ℝ := fun s ↦ laplacianSymbol h (s • e₀) ^ σ
  have hg_eq (s : ℝ) : g s = ((4 / h ^ 2) * Real.sin (h * s / 2) ^ 2) ^ σ := by
    dsimp only [g]; rw [laplacianSymbol_def, Finset.sum_eq_single j₀]
    · simp [e₀]
    · intro j _ hj; simp [e₀, hj]
    · simp
  have hc0 : ContDiffAt ℝ 2 (fun ξ : Rn n ↦ laplacianSymbol h ξ ^ σ) ((0 : ℝ) • e₀) := by
    simpa using hc
  have hline : ContDiff ℝ (2 : ℕ∞ω) (fun s : ℝ ↦ s • e₀) := contDiff_id.smul contDiff_const
  have hg_cont : ContDiffAt ℝ 2 g 0 := by
    simpa [g, Function.comp_def] using hc0.comp (0 : ℝ) hline.contDiffAt
  have hd0 : deriv g 0 = 0 := by
    have hneg := ((hg_cont.differentiableAt (by norm_num)).hasDerivAt.comp_of_eq (0 : ℝ)
      (hasDerivAt_neg (0 : ℝ)) neg_zero.symm).deriv
    rw [show g ∘ Neg.neg = g from funext fun x ↦ by simp [hg_eq, mul_neg, neg_div]] at hneg
    linarith
  have hg'' : ContinuousAt (deriv (deriv g)) 0 :=
    ((hg_cont.derivWithin (m := 1) (by norm_num)).derivWithin (m := 0) (by norm_num)).continuousAt
  obtain ⟨u, hu, hu_cd⟩ := hg_cont.contDiffOn le_rfl (by simp)
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨δ₂, hδ₂, hbd₂⟩ := Metric.continuousAt_iff.mp hg'' 1 zero_lt_one
  let δ : ℝ := min (min δ₁ δ₂ / 2) (Real.pi / h)
  have hδ : 0 < δ := lt_min (half_pos (lt_min hδ₁ hδ₂)) (div_pos Real.pi_pos hh)
  let M : ℝ := ‖deriv (deriv g) 0‖ + 1
  have hcd_pt {y : ℝ} (hy : y ∈ Icc 0 δ) : ContDiffAt ℝ 2 g y :=
    hu_cd.contDiffAt (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hy.1]
      exact hy.2.trans_lt ((min_le_left _ _).trans_lt
        ((half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_left _ _))))) hsub₁)
  have hg_ub {s : ℝ} (hs : s ∈ Icc 0 δ) : g s ≤ M * s ^ 2 := by
    have hd1 : ∀ y ∈ Icc 0 s, HasDerivWithinAt (deriv g) (deriv (deriv g) y) (Icc 0 s) y :=
      fun y hy ↦ (((hcd_pt ⟨hy.1, hy.2.trans hs.2⟩).derivWithin (m := 1)
        (by norm_num)).differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt
    have hMbd : ∀ y ∈ Ico 0 s, ‖deriv (deriv g) y‖ ≤ M := fun y hy ↦ by
      have h1 := (hbd₂ (by
        rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hy.1]
        exact hy.2.trans (hs.2.trans_lt ((min_le_left _ _).trans_lt
          ((half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_right _ _)))))).le
      rw [Real.dist_eq] at h1; dsimp only [M]; simp only [Real.norm_eq_abs]
      linarith [abs_sub_abs_le_abs_sub (deriv (deriv g) y) (deriv (deriv g) 0)]
    have hd_bd : ∀ y ∈ Ico 0 s, ‖deriv g y‖ ≤ M * s := fun y hy ↦ by
      have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hd1 hMbd y ⟨hy.1, hy.2.le⟩
      rw [hd0, sub_zero, sub_zero] at hmv
      exact hmv.trans (mul_le_mul_of_nonneg_left hy.2.le (by positivity))
    have hmv2 := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun y hy ↦ ((hcd_pt ⟨hy.1, hy.2.trans hs.2⟩).differentiableAt
        (by norm_num)).hasDerivAt.hasDerivWithinAt) hd_bd s ⟨hs.1, le_rfl⟩
    have hg0 : g 0 = 0 := by simp [hg_eq, Real.zero_rpow hσ0.ne']
    rw [hg0, sub_zero, sub_zero,
      Real.norm_of_nonneg (Real.rpow_nonneg (laplacianSymbol_nonneg h _) _)] at hmv2
    linarith [show M * s * s = M * s ^ 2 by ring]
  let c : ℝ := (4 / Real.pi ^ 2) ^ σ
  have hg_lb {s : ℝ} (hs : s ∈ Icc 0 δ) : c * s ^ (2 * σ) ≤ g s := by
    have hs0 : 0 ≤ s := hs.1
    have habs : |h * s / 2| ≤ Real.pi / 2 := by
      rw [abs_of_nonneg (by positivity)]
      linarith [(le_div_iff₀ hh).mp (hs.2.trans (min_le_right _ _))]
    have hsin := pow_le_pow_left₀ (by positivity) (Real.mul_abs_le_abs_sin habs) 2
    rw [mul_pow, sq_abs, sq_abs] at hsin
    have hquad : (4 / Real.pi ^ 2) * s ^ 2 ≤ (4 / h ^ 2) * Real.sin (h * s / 2) ^ 2 := by
      rw [show (4 / Real.pi ^ 2) * s ^ 2 =
          (4 / h ^ 2) * ((2 / Real.pi) ^ 2 * (h * s / 2) ^ 2) by field_simp [hh.ne']]
      exact mul_le_mul_of_nonneg_left hsin (by positivity)
    calc c * s ^ (2 * σ) = ((4 / Real.pi ^ 2) * s ^ 2) ^ σ := by
          rw [Real.mul_rpow (by positivity) (sq_nonneg s), ← Real.rpow_natCast s 2,
            ← Real.rpow_mul hs.1]; simp [c]
      _ ≤ g s := by rw [hg_eq]; exact Real.rpow_le_rpow (by positivity) hquad hσ0.le
  let M' : ℝ := max M 1
  let s : ℝ := min δ ((c / (2 * M')) ^ (2 - 2 * σ)⁻¹)
  have hs_pos : 0 < s := lt_min hδ (Real.rpow_pos_of_pos (by positivity) _)
  have hs_mem : s ∈ Icc 0 δ := ⟨hs_pos.le, min_le_left _ _⟩
  have hs_rpow : s ^ (2 - 2 * σ) ≤ c / (2 * M') :=
    (Real.rpow_le_rpow hs_pos.le (min_le_right _ _) (by linarith)).trans_eq
      (Real.rpow_inv_rpow (by positivity) (by linarith))
  have hs_sq : s ^ 2 = s ^ (2 * σ) * s ^ (2 - 2 * σ) := by
    rw [← Real.rpow_add hs_pos, show 2 * σ + (2 - 2 * σ) = ((2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have hcontra : M * s ^ 2 ≤ (c / 2) * s ^ (2 * σ) := by
    have hM' : M' ≠ 0 := by positivity
    calc M * s ^ 2 ≤ M' * (s ^ (2 * σ) * s ^ (2 - 2 * σ)) := by
          rw [← hs_sq]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg s)
      _ ≤ M' * (s ^ (2 * σ) * (c / (2 * M'))) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hs_rpow (by positivity)) (by positivity)
      _ = (c / 2) * s ^ (2 * σ) := by field_simp [hM']
  have hcs : 0 < c * s ^ (2 * σ) := mul_pos (by positivity) (Real.rpow_pos_of_pos hs_pos _)
  linarith [hg_lb hs_mem, hg_ub hs_mem]

/-- Non-$C^2$ regularity on $\mathbb{R}^n$ of $\xi \mapsto (d_h(\xi)^2)^\sigma$ for $n \ge 1$,
$h > 0$, $0 < \sigma < 1$. -/
theorem laplacianSymbol_rpow_not_contDiff_two {n : ℕ} {h σ : ℝ} (hn : 1 ≤ n) (hh : 0 < h)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ¬ ContDiff ℝ 2 (fun ξ : EuclideanSpace ℝ (Fin n) ↦ laplacianSymbol h ξ ^ σ) :=
  fun hc ↦ laplacianSymbol_rpow_not_contDiffAt_zero hn hh hσ0 hσ1 hc.contDiffAt

/-- Non-$C^\infty$ regularity on $\mathbb{R}^n$ of $\xi \mapsto (d_h(\xi)^2)^\sigma$ for
$n \ge 1$, $h > 0$, $0 < \sigma < 1$ (`LevyLeblond_Preprint.tex:542`). -/
theorem laplacianSymbol_rpow_not_contDiff_infty {n : ℕ} {h σ : ℝ} (hn : 1 ≤ n) (hh : 0 < h)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ¬ ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin n) ↦ laplacianSymbol h ξ ^ σ) :=
  fun hc ↦ laplacianSymbol_rpow_not_contDiff_two hn hh hσ0 hσ1 (hc.of_le (by simp))

/-- **Erratum 3b**: for $n \ge 1$, $h > 0$, and $0 < \sigma < 1$, $(-\Delta_h)^\sigma$ does not
map the compactly supported delta function $\delta_0 \otimes 1 \in \mathcal{S}(h\mathbb{Z}^n)$
into $\mathcal{S}(h\mathbb{Z}^n)$, refuting `LevyLeblond_Preprint.tex:551`. -/
theorem fractionalLaplacian_not_rapidDecay_counterexample {n : ℕ} {h σ : ℝ} (hn : 1 ≤ n)
    (hh : 0 < h) (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ¬ IsRapidDecayLattice
      (fractionalLaplacian h σ (Pi.single (0 : latticeSubgroup n h) (1 : ClComplex n n))) := by
  let Φ₀ : Lat n h → ClN n := Pi.single (0 : Lat n h) (1 : ClN n)
  have hΦ₀ : Summable (fun x ↦ ‖Φ₀ x‖) :=
    (hasSum_ite_eq (0 : Lat n h) ‖(1 : ClN n)‖).summable.congr fun x ↦ by
      dsimp only [Φ₀]; by_cases hx : x = 0 <;> simp [hx]
  intro hr
  let ΨS : SchwartzLattice n h (ClN n) := ⟨fractionalLaplacian h σ Φ₀, hr⟩
  let g : SmoothPeriodicBrillouin n h (ClN n) := discreteFourierSchwartzEquiv n hh ΨS
  let c₁ : ℝ := h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2)
  have hc₁ : 0 < c₁ := by positivity
  have hfΦ₀ {ξ : Rn n} (hξ : ξ ∈ brillouinZone n h) :
      discreteFourier h Φ₀ ξ = (c₁ : ℂ) • (1 : ClN n) := by
    rw [discreteFourier_of_mem Φ₀ hξ, discreteFourierPeriodic_def]
    rw [show (fun x : Lat n h ↦ fPhase x ξ • Φ₀ x) = fun x ↦ if x = 0 then (1 : ClN n) else 0
      from funext fun x ↦ by by_cases hx : x = 0 <;> simp [Φ₀, hx, fPhase], tsum_ite_eq]
  have heq_lp : (memLp_fractionalLaplacian hh hσ0.le hΦ₀).toLp (fractionalLaplacian h σ Φ₀) =
      schwartzToL2Lattice n hh ΨS := (L2Lattice.ext_iff hh).mpr fun x ↦ by
    rw [L2Lattice.coeFn_toLp_apply hh, schwartzToL2Lattice_apply]; rfl
  have hae_Q : discreteFourier h ΨS =ᵐ[volume.restrict (brillouinZone n h)]
      fun ξ ↦ ((laplacianSymbol h ξ ^ σ : ℝ) : ℂ) • discreteFourier h Φ₀ ξ :=
    (coeFn_discreteFourierL2Equiv_schwartz hh ΨS).symm.trans
      (heq_lp ▸ discreteFourierL2Equiv_fractionalLaplacian hh hσ0.le hΦ₀)
  let U : Set (Rn n) := {ξ | ∀ j : Fin n, ξ.ofLp j ∈ Set.Ioo (-(Real.pi / h)) (Real.pi / h)}
  have hU_sub : U ⊆ brillouinZone n h :=
    fun _ hξ ↦ mem_brillouinZone_iff.mpr fun j ↦ Set.Ioo_subset_Ioc_self (hξ j)
  have hU_open : IsOpen U :=
    (show U = ⋂ j : Fin n, (fun ξ : Rn n ↦ ξ.ofLp j) ⁻¹'
        Set.Ioo (-(Real.pi / h)) (Real.pi / h) by ext ξ; simp [U]) ▸
      isOpen_iInter_of_finite fun j ↦
        isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j)
  let F : Rn n → ClN n := fun ξ ↦ ((c₁ * laplacianSymbol h ξ ^ σ : ℝ) : ℂ) • (1 : ClN n)
  have hae_U : (⇑g : Rn n → ClN n) =ᵐ[volume.restrict U] F := by
    filter_upwards [ae_mono (Measure.restrict_mono hU_sub le_rfl) hae_Q,
      ae_restrict_mem hU_open.measurableSet] with ξ hξ hξU
    rw [discreteFourierSchwartz_eq_discreteFourier_of_mem hh ΨS (hU_sub hξU), hξ,
      hfΦ₀ (hU_sub hξU), smul_smul, mul_comm _ (c₁ : ℂ), ← Complex.ofReal_mul]
  have hEqOn : Set.EqOn (⇑g) F U := MeasureTheory.Measure.eqOn_of_ae_eq hae_U
    g.smooth'.continuous.continuousOn
    ((Complex.continuous_ofReal.comp
      ((continuous_laplacianSymbol_rpow hσ0.le).const_mul c₁)).smul
      (continuous_const (y := (1 : ClN n)))).continuousOn
    (hU_open.interior_eq.symm ▸ subset_closure)
  let L : ClN n →L[ℝ] ℝ := Complex.reCLM.comp (scalarPart.toContinuousLinearMap.restrictScalars ℝ)
  have hcd_L : ContDiffAt ℝ 2 (fun ξ ↦ c₁⁻¹ * L (g ξ)) 0 :=
    (contDiff_const.mul (L.contDiff.comp (g.smooth'.of_le (by simp)))).contDiffAt
  refine laplacianSymbol_rpow_not_contDiffAt_zero hn hh hσ0 hσ1 (hcd_L.congr_of_eventuallyEq ?_)
  filter_upwards [hU_open.mem_nhds fun _ ↦
    ⟨neg_lt_zero.mpr (div_pos Real.pi_pos hh), div_pos Real.pi_pos hh⟩] with ξ hξU
  rw [hEqOn hξU]
  simp only [L, F, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    LinearMap.coe_toContinuousLinearMap', map_smul, scalarPart_one, smul_eq_mul, mul_one,
    Complex.reCLM_apply, Complex.ofReal_re]
  field_simp [hc₁.ne']

/-- **Erratum 3c**: explicit constant-in-time Schwartz counterexample refuting the spurious
$\partial_t$ factor on the $\mathfrak{f}^\dagger e^{-i\theta}$ term at $\alpha = 1$ in
`LevyLeblond_Preprint.tex:572`. -/
theorem lemma3_1_alpha_one_typo_counterexample {n : ℕ} (h θ : ℝ) :
    ∃ Ψ : latticeSubgroup n h → ℝ → ClComplex (n + 1) (n + 1),
      (∀ (m : Fin 4) (t : ℝ),
        IsRapidDecayLattice (fun x ↦ wittComp n m (Ψ x t)) ∧
        IsRapidDecayLattice (fun x ↦ deriv (fun s ↦ wittComp n m (Ψ x s)) t)) ∧
      spaceFractionalDirac h 1 θ Ψ 0 0 ≠
        discreteDirac h (fun y ↦ Ψ y 0) 0 +
          wittF n * deriv (fun s ↦ Ψ 0 s) 0 +
          wittFDag n * (Complex.exp (-Complex.I * θ) • deriv (fun s ↦ Ψ 0 s) 0) := by
  let Ψ : Lat n h → ℝ → ClS n := fun x _ ↦ if x = 0 then (1 : ClS n) else 0
  refine ⟨Ψ, fun m t ↦ ⟨?_, ?_⟩, fun heq ↦ ?_⟩
  · refine isRapidDecayLattice_iff_nat.mpr fun k ↦ ⟨‖wittComp n m 1‖, norm_nonneg _, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · subst hx; simp [Ψ]
    · simp [Ψ, hx]
  · simp [Ψ]
  · have hdt0 : (fun y : Lat n h ↦ deriv (fun s ↦ Ψ y s) 0) = 0 := by ext y; simp [Ψ]
    have hfl0 : fractionalLaplacian h (1 - 1) (0 : Lat n h → ClS n) 0 = 0 := by
      rw [fractionalLaplacian_def, discreteFourierInv_def]
      simp [discreteFourier_def, discreteFourierPeriodic_def]
    rw [spaceFractionalDirac_def, hdt0] at heq
    simp only [hfl0, mul_zero, add_zero] at heq
    have hc : wittFDag n * (Complex.exp (-Complex.I * θ) • (1 : ClS n)) = 0 := by
      simp only [Ψ, ↓reduceIte, deriv_const, mul_zero, smul_zero, add_zero] at heq
      exact add_left_cancel (heq.trans (add_zero _).symm)
    have hw := congrArg (scalarPart ∘ wittComp n 2) hc
    simp only [Function.comp_apply, map_zero, ← Complex.coe_algebraMap,
      ← Algebra.algebraMap_eq_smul_one, ← map_smul (embedSpatial n),
      ← map_one (embedSpatial n), wittComp_wittFDag_mul_embedSpatial, ↓reduceIte,
      scalarPart_algebraMap] at hw
    exact Complex.exp_ne_zero _ hw

end Papers.arxiv_2105_00355
