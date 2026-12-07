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

public import Papers.arxiv_2105_00355.SemigroupKernel
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Space-Fractional and Time-Fractional Semigroup Cauchy Problems (Theorem 4.1 and Erratum 5)

Fourier-space Cauchy identities, $C^\infty$ time regularity and $\ell_1$ time-derivative
summability of $\exp(-t e^{i\theta}(-\Delta_h)^\alpha)\Phi_0$, sharp right-sided
Riemann–Liouville regularity `IsRiemannLiouvilleRegularAt`, Theorem 4.1 (`SemigroupCauchySolver`),
unconditional $n \ge 2$ corollary, Remark 4.1, and the $n = 1, \alpha = 4/5$ non-integrability
counterexample (`Erratum 5`) from Section 4.2 of Nelson Faustino, *On fractional semidiscrete
Dirac operators of Lévy-Leblond type* (`arXiv:2105.00355v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_00355.hasDerivAt_cexp_fractionalSymbol`,
  `hasDerivAt_discreteFourier_fractionalSemigroup`, `iteratedDeriv_cexp_fractionalSymbol`,
  `riemannLiouvilleRight_discreteFourier_fractionalSemigroup`: momentum-space Cauchy and
  Riemann–Liouville eigenfunction identities (`CauchySemidiscreteFourier`, `dkExp`,
  `CauchyTimeFractionalFourier`).
* `Papers.arxiv_2105_00355.contDiff_fractionalSemigroup`, `iteratedDeriv_fractionalSemigroup`,
  `hasDerivAt_fractionalSemigroup`, `deriv_fractionalSemigroup`,
  `summable_norm_deriv_fractionalSemigroup`: $C^\infty$ time regularity, space-fractional Cauchy
  problem (`CauchySemidiscrete`), and $\ell_1$ summability of $\partial_t \Phi$.
* `Papers.arxiv_2105_00355.SemigroupTimeFractionalAdmissible`,
  `semigroupTimeFractionalAdmissible_of_two_le`,
  `isRiemannLiouvilleRegularAt_fractionalSemigroup`, `riemannLiouvilleRight_fractionalSemigroup`:
  sharp admissibility condition, Riemann–Liouville regularity, and time-fractional Cauchy problem
  (`CauchyTimeFractional`).
* `Papers.arxiv_2105_00355.semigroupCauchySolver`, `semigroupCauchySolver_of_two_le`,
  `semigroupCauchySolver_remark`: **Theorem 4.1**, unconditional $n \ge 2$ specialization, and
  **Remark 4.1**.
* `Papers.arxiv_2105_00355.isRapidDecayLattice_deltaZero_one`,
  `semigroupCauchySolver_rl_integral_not_integrable_counterexample`: **Erratum 5** counterexample
  at $n = 1, \alpha = 4/5, \theta = 0, \Phi_0 = \delta_0$.

## Source correspondence

* Section 4.2, Theorem 4.1 (`SemigroupCauchySolver`), eqs. `CauchySemidiscrete`,
  `CauchyTimeFractional`, `CauchySemidiscreteFourier`, `CauchyTimeFractionalFourier`, `dkExp`,
  and Remark 4.1 (`LevyLeblond_Preprint.tex:737-835`): `hasDerivAt_cexp_fractionalSymbol`,
  `iteratedDeriv_cexp_fractionalSymbol`,
  `riemannLiouvilleRight_discreteFourier_fractionalSemigroup`, `hasDerivAt_fractionalSemigroup`,
  `riemannLiouvilleRight_fractionalSemigroup`, `semigroupCauchySolver`,
  `semigroupCauchySolver_of_two_le`, `semigroupCauchySolver_remark`.

## Formalization Notes

* Section 4.2, Theorem 4.1 (`LevyLeblond_Preprint.tex:759`, `arXiv:2105.00355v2`): for $n = 1$,
  non-integer $1/\alpha$ with $(\lceil 1/\alpha \rceil \alpha - 1) \ge 1/2$ (such as
  $\alpha = 4/5$), and nonzero-mean initial datum $\Phi_0 = \delta_0 \in \mathcal{S}(h\mathbb{Z})$,
  the right-sided Riemann–Liouville tail integral $\int_t^\infty g_{k-1/\alpha}(s-t)\Phi(0,s)\,ds$
  diverges (`semigroupCauchySolver_rl_integral_not_integrable_counterexample`). The repaired
  Theorem 4.1 holds under `SemigroupTimeFractionalAdmissible h α Φ₀`, which is automatically
  satisfied for all $n \ge 2$ (`semigroupCauchySolver_of_two_le`), for $1/\alpha \in \mathbb{N}$,
  and whenever $\mathcal{F}_h \Phi_0(0) = 0$.
-/

public section
open scoped ComplexConjugate Topology ENNReal NNReal ContDiff
namespace Papers.arxiv_2105_00355

open MeasureTheory Filter Set

private abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev ClN (n : ℕ) := ClComplex n n
private abbrev Lat (n : ℕ) (h : ℝ) := latticeSubgroup n h

private noncomputable abbrev invPhase {n : ℕ} {h : ℝ} (x : Lat n h) (ξ : Rn n) : ℂ :=
  Complex.exp (-Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ))

private lemma norm_invPhase {n : ℕ} {h : ℝ} (x : Lat n h) (ξ : Rn n) :
    ‖invPhase x ξ‖ = 1 := by
  rw [invPhase, show -Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ) =
      ((-(@inner ℝ (Rn n) _ (x : Rn n) ξ : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma continuous_invPhase {n : ℕ} {h : ℝ} (x : Lat n h) :
    Continuous (invPhase x : Rn n → ℂ) :=
  Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))

private lemma continuous_laplacianSymbol' {n : ℕ} (h : ℝ) :
    Continuous (laplacianSymbol h : Rn n → ℝ) := by
  rw [show (laplacianSymbol h : Rn n → ℝ) =
      fun ξ ↦ ∑ j : Fin n, (4 / h ^ 2) * Real.sin (h * ξ.ofLp j / 2) ^ 2 from
    funext (laplacianSymbol_def h)]
  fun_prop

private lemma norm_discreteFourier_le' {n : ℕ} {h : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {Φ : Lat n h → E} (hΦ : Summable (fun x ↦ ‖Φ x‖)) (ξ : Rn n) :
    ‖discreteFourier h Φ ξ‖ ≤
      |h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2)| * ∑' x : Lat n h, ‖Φ x‖ := by
  by_cases hξ : ξ ∈ brillouinZone n h
  · rw [discreteFourier_of_mem Φ hξ, discreteFourierPeriodic_def, norm_smul, Complex.norm_real,
      Real.norm_eq_abs]
    have hsm : Summable (fun x : Lat n h ↦
        ‖Complex.exp (Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ)) • Φ x‖) :=
      hΦ.congr fun x ↦ by
        rw [norm_smul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hsm).trans
      (hsm.tsum_le_tsum (fun x ↦ by
        rw [norm_smul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]) hΦ))
      (abs_nonneg _)
  · rw [discreteFourier_of_notMem Φ hξ, norm_zero]
    exact mul_nonneg (abs_nonneg _) (tsum_nonneg fun _ ↦ norm_nonneg _)

private lemma aestronglyMeasurable_discreteFourier {n : ℕ} {h : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {Φ : Lat n h → E}
    (hΦ : Summable (fun x ↦ ‖Φ x‖)) :
    AEStronglyMeasurable (discreteFourier h Φ) (volume.restrict (brillouinZone n h)) := by
  rw [show discreteFourier h Φ = fun ξ ↦ @ite _ (ξ ∈ brillouinZone n h)
      (Classical.propDecidable _) (discreteFourierPeriodic h Φ ξ) 0 from
    funext (discreteFourier_def h Φ)]
  exact (StronglyMeasurable.ite (measurableSet_brillouinZone n h)
    (continuous_discreteFourierPeriodic_of_summable h hΦ).stronglyMeasurable
    stronglyMeasurable_const).aestronglyMeasurable

/-! ### 1. Fourier-Space Cauchy and Eigenfunction Identities (`LevyLeblond_Preprint.tex:768-830`) -/

/-- Time derivative of a single fractional heat-wave Fourier mode
(`LevyLeblond_Preprint.tex:770-776`, eq. `CauchySemidiscreteFourier`). -/
theorem hasDerivAt_cexp_fractionalSymbol {n : ℕ} (h α θ : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] (ξ : EuclideanSpace ℝ (Fin n))
    (v : E) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        Complex.exp (-(s : ℂ) * Complex.exp (Complex.I * θ) * (laplacianSymbol h ξ ^ α : ℝ)) • v)
      (-(Complex.exp (Complex.I * θ) * ((laplacianSymbol h ξ ^ α : ℝ) : ℂ)) •
        (Complex.exp (-(t : ℂ) * Complex.exp (Complex.I * θ) * (laplacianSymbol h ξ ^ α : ℝ)) •
          v)) t := by
  let z : ℂ := Complex.exp (Complex.I * θ) * ((laplacianSymbol h ξ ^ α : ℝ) : ℂ)
  have hd1 : HasDerivAt (fun s : ℝ ↦ -(s : ℂ) * z) (-z) t := by
    have h0 := (Complex.ofRealCLM.hasDerivAt (x := t)).neg.mul_const z
    simpa using h0
  have hd2 : HasDerivAt (fun s : ℝ ↦ Complex.exp (-(s : ℂ) * z))
      ((-z) * Complex.exp (-(t : ℂ) * z)) t := by
    simpa [mul_comm] using hd1.cexp
  have hd3 := hd2.smul_const v
  simpa only [z, mul_assoc, neg_smul, smul_smul] using hd3

/-- Momentum-space ODE (`CauchySemidiscreteFourier`, `LevyLeblond_Preprint.tex:771`) satisfied by
$t \mapsto \mathcal{F}_h(\exp(-t e^{i\theta}(-\Delta_h)^\alpha)\Phi_0)(\xi)$. -/
theorem hasDerivAt_discreteFourier_fractionalSemigroup {n : ℕ} {h α : ℝ} (hh : 0 < h)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (θ : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] {Φ₀ : latticeSubgroup n h → E}
    (hΦ₀ : Summable (fun x ↦ ‖Φ₀ x‖)) (ξ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ discreteFourier h (fractionalSemigroup h α θ s Φ₀) ξ)
      (-(Complex.exp (Complex.I * θ) * ((laplacianSymbol h ξ ^ α : ℝ) : ℂ)) •
        discreteFourier h (fractionalSemigroup h α θ t Φ₀) ξ) t := by
  have heq : (fun s : ℝ ↦ discreteFourier h (fractionalSemigroup h α θ s Φ₀) ξ) =
      fun s : ℝ ↦ Complex.exp (-(s : ℂ) * Complex.exp (Complex.I * θ) *
        (laplacianSymbol h ξ ^ α : ℝ)) • discreteFourier h Φ₀ ξ :=
    funext fun s ↦ discreteFourier_fractionalSemigroup hh hα0 hα1 θ s hΦ₀ ξ
  rw [heq, discreteFourier_fractionalSemigroup hh hα0 hα1 θ t hΦ₀ ξ]
  exact hasDerivAt_cexp_fractionalSymbol h α θ ξ (discreteFourier h Φ₀ ξ) t

/-- Higher-order signed time derivative (`dkExp`, `LevyLeblond_Preprint.tex:801`):
$(-\partial_t)^k [e^{-t e^{i\theta}(d_h(\xi)^2)^\alpha}] =
e^{i\theta k}(d_h(\xi)^2)^{\alpha k} e^{-t e^{i\theta}(d_h(\xi)^2)^\alpha}$. -/
theorem iteratedDeriv_cexp_fractionalSymbol {n : ℕ} (k : ℕ) (h α θ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ((-1 : ℂ) ^ k) * iteratedDeriv k
        (fun s : ℝ ↦
          Complex.exp (-(s : ℂ) * Complex.exp (Complex.I * θ) * (laplacianSymbol h ξ ^ α : ℝ))) t =
      Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ)) * (((laplacianSymbol h ξ ^ α : ℝ) : ℂ) ^ k) *
        Complex.exp (-(t : ℂ) * Complex.exp (Complex.I * θ) * (laplacianSymbol h ξ ^ α : ℝ)) := by
  let z : ℂ := Complex.exp (Complex.I * θ) * ((laplacianSymbol h ξ ^ α : ℝ) : ℂ)
  have hfun : (fun s : ℝ ↦
      Complex.exp (-(s : ℂ) * Complex.exp (Complex.I * θ) * (laplacianSymbol h ξ ^ α : ℝ))) =
      fun s : ℝ ↦ Complex.exp (-(s : ℂ) * z) := by ext s; dsimp [z]; ring_nf
  rw [hfun, neg_iteratedDeriv_cexp k z t]
  dsimp [z]
  rw [mul_pow, ← Complex.exp_nat_mul]
  have h1 : Complex.exp ((k : ℂ) * (Complex.I * (θ : ℂ))) =
      Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ)) := by congr 1; ring
  have h2 : Complex.exp (-(t : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) *
      ((laplacianSymbol h ξ ^ α : ℝ) : ℂ))) =
      Complex.exp (-(t : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
        ((laplacianSymbol h ξ ^ α : ℝ) : ℂ)) := by congr 1; ring
  rw [h1, h2]

/-- Momentum-space time-fractional ODE (`CauchyTimeFractionalFourier`,
`LevyLeblond_Preprint.tex:790-795`) for $\xi \in Q_h \setminus \{0\}$. -/
theorem riemannLiouvilleRight_discreteFourier_fractionalSemigroup {n : ℕ} {h α : ℝ} (hh : 0 < h)
    (hα0 : 0 < α) (hα1 : α ≤ 1) {θ : ℝ} (hθ : |θ| ≤ α * Real.pi / 2) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [CompleteSpace E] {Φ₀ : latticeSubgroup n h → E} (hΦ₀ : Summable (fun x ↦ ‖Φ₀ x‖))
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ brillouinZone n h) (hne : ξ ≠ 0) (t : ℝ) :
    riemannLiouvilleRight α⁻¹ (fun s : ℝ ↦ discreteFourier h (fractionalSemigroup h α θ s Φ₀) ξ) t =
      (Complex.exp (Complex.I * (θ / α)) * (laplacianSymbol h ξ : ℂ)) •
        discreteFourier h (fractionalSemigroup h α θ t Φ₀) ξ := by
  have heq : (fun s : ℝ ↦ discreteFourier h (fractionalSemigroup h α θ s Φ₀) ξ) =
      fun s : ℝ ↦ Complex.exp (-(s : ℂ) * Complex.exp (Complex.I * θ) *
        (laplacianSymbol h ξ ^ α : ℝ)) • discreteFourier h Φ₀ ξ :=
    funext fun s ↦ discreteFourier_fractionalSemigroup hh hα0 hα1 θ s hΦ₀ ξ
  rw [heq, discreteFourier_fractionalSemigroup hh hα0 hα1 θ t hΦ₀ ξ,
    riemannLiouvilleRight_cexp_symbol_smul hα0 hα1 hθ
      (laplacianSymbol_pos_of_mem_brillouinZone_ne_zero hh hξ hne) (discreteFourier h Φ₀ ξ) t,
    smul_smul]

/-! ### 2. Parametric Exponential Integrals, $C^\infty$ Time Regularity, and Space-Fractional ODE -/

private noncomputable abbrev fracSymbol {n : ℕ} (h α θ : ℝ) (ξ : Rn n) : ℂ :=
  Complex.exp (Complex.I * θ) * ((laplacianSymbol h ξ ^ α : ℝ) : ℂ)

private lemma continuous_fracSymbol {n : ℕ} (h : ℝ) {α : ℝ} (hα : 0 ≤ α) (θ : ℝ) :
    Continuous (fracSymbol h α θ : Rn n → ℂ) :=
  continuous_const.mul (Complex.continuous_ofReal.comp
    ((continuous_laplacianSymbol' h).rpow_const fun _ ↦ Or.inr hα))

private lemma norm_fracSymbol_le {n : ℕ} (h : ℝ) {α : ℝ} (hα : 0 ≤ α) (θ : ℝ) (ξ : Rn n) :
    ‖fracSymbol h α θ ξ‖ ≤ (4 * (n : ℝ) / h ^ 2) ^ α := by
  dsimp [fracSymbol]
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (laplacianSymbol_nonneg h ξ) α)]
  exact Real.rpow_le_rpow (laplacianSymbol_nonneg h ξ) (laplacianSymbol_le h ξ) hα

private lemma integrableOn_discreteFourier {n : ℕ} (h : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {Φ₀ : Lat n h → E} (hΦ₀ : Summable (fun x ↦ ‖Φ₀ x‖)) :
    IntegrableOn (discreteFourier h Φ₀) (brillouinZone n h) := by
  let _ : IsFiniteMeasure (volume.restrict (brillouinZone n h)) :=
    instIsFiniteMeasureRestrictBrillouinZone n h
  exact Integrable.of_bound (aestronglyMeasurable_discreteFourier hΦ₀)
    (|h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2)| * ∑' y : Lat n h, ‖Φ₀ y‖)
    (Filter.Eventually.of_forall (norm_discreteFourier_le' hΦ₀))

private lemma parametric_cexp_hasDerivAt_and_contDiff {n : ℕ} {h : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {z : Rn n → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hz_meas : AEStronglyMeasurable z (volume.restrict (brillouinZone n h)))
    (hz_bd : ∀ ξ ∈ brillouinZone n h, ‖z ξ‖ ≤ M) {g : Rn n → E}
    (hg : IntegrableOn g (brillouinZone n h)) (x : Lat n h) :
    let F : ℕ → ℝ → E := fun k t ↦
      discreteFourierInv h (fun ξ ↦ ((-z ξ) ^ k * Complex.exp (-(t : ℂ) * z ξ)) • g ξ) x
    (∀ (k : ℕ) (t : ℝ), HasDerivAt (F k) (F (k + 1) t) t) ∧
    (ContDiff ℝ (∞ : ℕ∞ω) (F 0)) ∧
    (∀ (k : ℕ) (t : ℝ), iteratedDeriv k (F 0) t = F k t) := by
  let μQ : Measure (Rn n) := volume.restrict (brillouinZone n h)
  let c₂ : ℂ := (((2 * Real.pi) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ)
  let H : ℕ → ℝ → Rn n → E := fun k s ξ ↦
    invPhase x ξ • (((-z ξ) ^ k * Complex.exp (-(s : ℂ) * z ξ)) • g ξ)
  let F : ℕ → ℝ → E := fun k t ↦
    discreteFourierInv h (fun ξ ↦ ((-z ξ) ^ k * Complex.exp (-(t : ℂ) * z ξ)) • g ξ) x
  have hH_meas (k : ℕ) (s : ℝ) : AEStronglyMeasurable (H k s) μQ :=
    (continuous_invPhase x).aestronglyMeasurable.smul
      (((hz_meas.neg.pow k).mul
        (Complex.continuous_exp.comp_aestronglyMeasurable (hz_meas.const_mul (-(s : ℂ))))).smul
        hg.aestronglyMeasurable)
  have hH_norm (k : ℕ) (s : ℝ) {ξ : Rn n} (hξ : ξ ∈ brillouinZone n h) :
      ‖H k s ξ‖ ≤ (M ^ k * Real.exp (|s| * M)) * ‖g ξ‖ := by
    dsimp [H]
    rw [norm_smul, norm_invPhase, one_mul, norm_smul, norm_mul, norm_pow, norm_neg,
      Complex.norm_exp]
    have hre : (-(s : ℂ) * z ξ).re ≤ |s| * M := by
      calc (-(s : ℂ) * z ξ).re ≤ ‖-(s : ℂ) * z ξ‖ := Complex.re_le_norm _
        _ = |s| * ‖z ξ‖ := by rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ |s| * M := mul_le_mul_of_nonneg_left (hz_bd ξ hξ) (abs_nonneg s)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hz_bd ξ hξ) k) (Real.exp_le_exp.mpr hre)
        (Real.exp_nonneg _) (by positivity)) (norm_nonneg _)
  have hH_int (k : ℕ) (s : ℝ) : Integrable (H k s) μQ :=
    (hg.norm.const_mul (M ^ k * Real.exp (|s| * M))).mono' (hH_meas k s)
      ((ae_restrict_mem (measurableSet_brillouinZone n h)).mono fun _ hξ ↦ hH_norm k s hξ)
  have hderiv (k : ℕ) (t : ℝ) : HasDerivAt (F k) (F (k + 1) t) t := by
    have h_bd : ∀ᵐ ξ ∂μQ, ∀ s ∈ Metric.ball t 1,
        ‖H (k + 1) s ξ‖ ≤ (M ^ (k + 1) * Real.exp ((|t| + 1) * M)) * ‖g ξ‖ := by
      filter_upwards [ae_restrict_mem (measurableSet_brillouinZone n h)] with ξ hξ s hs
      have h1 : |s - t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
      have hs_abs : |s| ≤ |t| + 1 := by linarith [abs_sub_abs_le_abs_sub s t]
      exact (hH_norm (k + 1) s hξ).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right hs_abs hM)) (by positivity)) (norm_nonneg _))
    have h_diff : ∀ᵐ ξ ∂μQ, ∀ s ∈ Metric.ball t 1, HasDerivAt (H k · ξ) (H (k + 1) s ξ) s := by
      refine Filter.Eventually.of_forall fun ξ s _ ↦ ?_
      have hd1 : HasDerivAt (fun r : ℝ ↦ -(r : ℂ) * z ξ) (-z ξ) s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).neg.mul_const (z ξ)
      exact ((((hd1.cexp.const_mul ((-z ξ) ^ k)).congr_deriv (by rw [pow_succ]; ring)).smul_const
        (g ξ)).const_smul (invPhase x ξ))
    have hi := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds t zero_lt_one)
      (Filter.Eventually.of_forall (hH_meas k)) (hH_int k t) (hH_meas (k + 1) t) h_bd
      (hg.norm.const_mul (M ^ (k + 1) * Real.exp ((|t| + 1) * M))) h_diff).2
    have hF_eq (j : ℕ) : F j = fun s ↦ c₂ • ∫ ξ in brillouinZone n h, H j s ξ :=
      funext fun s ↦ discreteFourierInv_def h _ x
    rw [hF_eq k, hF_eq (k + 1)]; exact hi.const_smul c₂
  have hderiv_eq (k : ℕ) : deriv (F k) = F (k + 1) := funext fun t ↦ (hderiv k t).deriv
  have hcd_nat (m : ℕ) : ∀ k : ℕ, ContDiff ℝ (m : ℕ∞ω) (F k) := by
    induction m with
    | zero =>
      exact fun k ↦ contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t ↦
        (hderiv k t).differentiableAt.continuousAt)
    | succ m ih =>
      intro k; rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      exact ⟨fun t ↦ (hderiv k t).differentiableAt, fun hω ↦ by simp at hω,
        hderiv_eq k ▸ ih (k + 1)⟩
  have hiter (k : ℕ) : iteratedDeriv k (F 0) = F k := by
    induction k with
    | zero => exact iteratedDeriv_zero
    | succ k ih => rw [iteratedDeriv_succ, ih, hderiv_eq k]
  exact ⟨hderiv, contDiff_infty.mpr fun m ↦ hcd_nat m 0, fun k t ↦ congrFun (hiter k) t⟩

private lemma fractionalSemigroup_eq_parametric {n : ℕ} (h α θ : ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    (Φ₀ : Lat n h → E) (x : Lat n h) :
    (fun s : ℝ ↦ fractionalSemigroup h α θ s Φ₀ x) =
      fun s : ℝ ↦ discreteFourierInv h (fun ξ ↦
        ((-fracSymbol h α θ ξ) ^ 0 * Complex.exp (-(s : ℂ) * fracSymbol h α θ ξ)) •
          discreteFourier h Φ₀ ξ) x :=
  funext fun s ↦ by
    rw [fractionalSemigroup_def]
    exact discreteFourierInv_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by
      simp only [pow_zero, one_mul, fracSymbol]; ring_nf) x

/-- $C^\infty$ time regularity of $t \mapsto \exp(-t e^{i\theta}(-\Delta_h)^\alpha)\Phi_0(x)$
on $\mathbb{R}$ for $\alpha \ge 0$, $\theta \in \mathbb{R}$, and $\Phi_0 \in \ell_1$. -/
theorem contDiff_fractionalSemigroup {n : ℕ} {h α : ℝ} (hα : 0 ≤ α) (θ : ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [CompleteSpace E] {Φ₀ : latticeSubgroup n h → E} (hΦ₀ : Summable (fun x ↦ ‖Φ₀ x‖))
    (x : latticeSubgroup n h) :
    ContDiff ℝ (∞ : ℕ∞ω) (fun t : ℝ ↦ fractionalSemigroup h α θ t Φ₀ x) := by
  rw [fractionalSemigroup_eq_parametric]
  exact (parametric_cexp_hasDerivAt_and_contDiff
    (by positivity : 0 ≤ (4 * (n : ℝ) / h ^ 2) ^ α)
    (continuous_fracSymbol h hα θ).aestronglyMeasurable
    (fun ξ _ ↦ norm_fracSymbol_le h hα θ ξ) (integrableOn_discreteFourier h hΦ₀) x).2.1

/-- Exact $k$-th time derivative of $t \mapsto \exp(-t e^{i\theta}(-\Delta_h)^\alpha)\Phi_0(x)$
in Fourier form for $\alpha \ge 0$ and $\Phi_0 \in \ell_1$. -/
theorem iteratedDeriv_fractionalSemigroup {n : ℕ} {h α : ℝ} (hα : 0 ≤ α) (θ : ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [CompleteSpace E] {Φ₀ : latticeSubgroup n h → E} (hΦ₀ : Summable (fun x ↦ ‖Φ₀ x‖))
    (x : latticeSubgroup n h) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ fractionalSemigroup h α θ s Φ₀ x) t =
      discreteFourierInv h (fun ξ ↦
        ((-(Complex.exp (Complex.I * θ) * ((laplacianSymbol h ξ ^ α : ℝ) : ℂ))) ^ k *
          Complex.exp (-(t : ℂ) * Complex.exp (Complex.I * θ) * (laplacianSymbol h ξ ^ α : ℝ))) •
        discreteFourier h Φ₀ ξ) x := by
  rw [fractionalSemigroup_eq_parametric, (parametric_cexp_hasDerivAt_and_contDiff
    (by positivity : 0 ≤ (4 * (n : ℝ) / h ^ 2) ^ α)
    (continuous_fracSymbol h hα θ).aestronglyMeasurable
    (fun ξ _ ↦ norm_fracSymbol_le h hα θ ξ) (integrableOn_discreteFourier h hΦ₀) x).2.2 k t]
  exact discreteFourierInv_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by
    dsimp [fracSymbol]; ring_nf) x

/-- Space-fractional Cauchy ODE (`CauchySemidiscrete`, `LevyLeblond_Preprint.tex:750`):
$\partial_t \Phi(x, t) = -e^{i\theta} (-\Delta_h)^\alpha \Phi(x, t)$ for $h > 0$,
$0 < \alpha \le 1$, $\theta, t \in \mathbb{R}$, and $\Phi_0 \in \ell_1$. -/
theorem hasDerivAt_fractionalSemigroup {n : ℕ} {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (θ : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [CompleteSpace E] {Φ₀ : latticeSubgroup n h → E}
    (hΦ₀ : Summable (fun x ↦ ‖Φ₀ x‖)) (x : latticeSubgroup n h) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ fractionalSemigroup h α θ s Φ₀ x)
      (-(Complex.exp (Complex.I * θ) •
        fractionalLaplacian h α (fractionalSemigroup h α θ t Φ₀) x)) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ fractionalSemigroup h α θ s Φ₀ x)
      (deriv (fun s : ℝ ↦ fractionalSemigroup h α θ s Φ₀ x) t) t :=
    ((contDiff_fractionalSemigroup hα0.le θ hΦ₀ x).differentiable (by simp) t).hasDerivAt
  refine hd.congr_deriv ?_
  rw [← iteratedDeriv_one, iteratedDeriv_fractionalSemigroup hα0.le θ hΦ₀ x 1 t]
  have heq : -(Complex.exp (Complex.I * θ) •
      fractionalLaplacian h α (fractionalSemigroup h α θ t Φ₀) x) =
      discreteFourierInv h (fun ξ ↦
        (-(Complex.exp (Complex.I * θ) * ((laplacianSymbol h ξ ^ α : ℝ) : ℂ)) *
          Complex.exp (-(t : ℂ) * Complex.exp (Complex.I * θ) * (laplacianSymbol h ξ ^ α : ℝ))) •
        discreteFourier h Φ₀ ξ) x := by
    rw [fractionalLaplacian_def, discreteFourierInv_def, discreteFourierInv_def, ← neg_smul,
      smul_comm (-Complex.exp (Complex.I * θ)), ← MeasureTheory.integral_smul]
    congr 1
    refine setIntegral_congr_fun (measurableSet_brillouinZone n h) fun ξ _ ↦ ?_
    rw [discreteFourier_fractionalSemigroup hh hα0 hα1 θ t hΦ₀ ξ,
      smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1; ring
  rw [heq]; simp only [pow_one]

/-- Derivative formula $\partial_t (\exp(-t e^{i\theta}(-\Delta_h)^\alpha)\Phi_0)(x) =
-e^{i\theta}(-\Delta_h)^\alpha \exp(-t e^{i\theta}(-\Delta_h)^\alpha)\Phi_0(x)$. -/
theorem deriv_fractionalSemigroup {n : ℕ} {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (θ : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [CompleteSpace E] {Φ₀ : latticeSubgroup n h → E}
    (hΦ₀ : Summable (fun x ↦ ‖Φ₀ x‖)) (x : latticeSubgroup n h) (t : ℝ) :
    deriv (fun s : ℝ ↦ fractionalSemigroup h α θ s Φ₀ x) t =
      -(Complex.exp (Complex.I * θ) •
        fractionalLaplacian h α (fractionalSemigroup h α θ t Φ₀) x) :=
  (hasDerivAt_fractionalSemigroup hh hα0 hα1 θ hΦ₀ x t).deriv

/-- $\ell_1$ summability of the spatial time-derivative slice
$x \mapsto \partial_t (\exp(-t e^{i\theta}(-\Delta_h)^\alpha)\Phi_0)(x)$ for $h > 0$,
$0 < \alpha \le 1$, and $\Phi_0 \in \ell_1$. -/
theorem summable_norm_deriv_fractionalSemigroup {n : ℕ} {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (θ t : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] {Φ₀ : latticeSubgroup n h → E}
    (hΦ₀ : Summable (fun x ↦ ‖Φ₀ x‖)) :
    Summable (fun x : latticeSubgroup n h ↦
      ‖deriv (fun s : ℝ ↦ fractionalSemigroup h α θ s Φ₀ x) t‖) := by
  have hS := summable_norm_fractionalSemigroup hh hα0 hα1 θ t hΦ₀
  have hFL := summable_norm_fractionalLaplacian hh hα0.le hS
  refine hFL.congr fun x ↦ ?_
  rw [deriv_fractionalSemigroup hh hα0 hα1 θ hΦ₀ x t, norm_neg, norm_smul,
    mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]

/-! ### 3. Singular Brillouin-Zone Integrability and Time-Fractional Cauchy Problem -/

private lemma ae_ne_zero_brillouinZone {n : ℕ} (hn : 1 ≤ n) (h : ℝ) :
    ∀ᵐ ξ : Rn n ∂volume.restrict (brillouinZone n h), ξ ≠ 0 :=
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  ae_mono Measure.restrict_le_self (ae_iff.mpr (by simp))

private lemma brillouinZone_subset_ball {n : ℕ} {h : ℝ} (hh : 0 < h) :
    brillouinZone n h ⊆ Metric.ball (0 : Rn n) (Real.sqrt n * (Real.pi / h) + 1) := by
  intro ξ hξ; rw [Metric.mem_ball, dist_zero_right]
  have hsq : ‖ξ‖ ^ 2 ≤ (Real.sqrt n * (Real.pi / h)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    calc ∑ j : Fin n, (ξ.ofLp j) ^ 2
        ≤ ∑ _j : Fin n, (Real.pi / h) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          have hm := mem_brillouinZone_iff.mp hξ j
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
            (abs_le.mpr ⟨hm.1.le, hm.2⟩) 2
      _ = (n : ℝ) * (Real.pi / h) ^ 2 := by simp
  have hpos : 0 ≤ Real.sqrt n * (Real.pi / h) := by positivity
  nlinarith [norm_nonneg ξ]

private lemma integrableOn_norm_rpow_brillouinZone {n : ℕ} {h r : ℝ} (hh : 0 < h)
    (hr : -(n : ℝ) < r) :
    IntegrableOn (fun ξ : Rn n ↦ ‖ξ‖ ^ r) (brillouinZone n h) volume :=
  (TauCeti.integrableOn_norm_rpow_ball (E := Rn n) (R := Real.sqrt n * (Real.pi / h) + 1)
    (by simpa [Rn, finrank_euclideanSpace] using hr)).mono_set (brillouinZone_subset_ball hh)

private lemma laplacianSymbol_rpow_le_of_nonpos {n : ℕ} {h σ : ℝ} (hh : 0 < h) (hσ : σ ≤ 0)
    {ξ : Rn n} (hξ : ξ ∈ brillouinZone n h) (h0 : ξ ≠ 0) :
    laplacianSymbol h ξ ^ σ ≤ (4 / Real.pi ^ 2) ^ σ * ‖ξ‖ ^ (2 * σ) := by
  have hn_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr h0
  calc laplacianSymbol h ξ ^ σ
      ≤ ((4 / Real.pi ^ 2) * ‖ξ‖ ^ 2) ^ σ :=
        Real.rpow_le_rpow_of_nonpos (mul_pos (by positivity) (sq_pos_of_pos hn_pos))
          (jordan_bound_laplacianSymbol hh hξ) hσ
    _ = (4 / Real.pi ^ 2) ^ σ * (‖ξ‖ ^ 2) ^ σ := Real.mul_rpow (by positivity) (sq_nonneg _)
    _ = (4 / Real.pi ^ 2) ^ σ * ‖ξ‖ ^ (2 * σ) := by
        rw [← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul (norm_nonneg ξ)]; norm_num

private lemma integrableOn_laplacianSymbol_rpow_brillouinZone {n : ℕ} {h σ : ℝ} (hn : 1 ≤ n)
    (hh : 0 < h) (hσ : -((n : ℝ) / 2) < σ) :
    IntegrableOn (fun ξ : Rn n ↦ laplacianSymbol h ξ ^ σ) (brillouinZone n h) volume := by
  let _ : IsFiniteMeasure (volume.restrict (brillouinZone n h)) :=
    instIsFiniteMeasureRestrictBrillouinZone n h
  have hmeas : AEStronglyMeasurable (fun ξ : Rn n ↦ laplacianSymbol h ξ ^ σ)
      (volume.restrict (brillouinZone n h)) :=
    ((continuous_laplacianSymbol' h).measurable.pow_const σ).aestronglyMeasurable
  by_cases hσ0 : 0 ≤ σ
  · refine Integrable.of_bound hmeas ((4 * (n : ℝ) / h ^ 2) ^ σ)
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (laplacianSymbol_nonneg h ξ) σ)]
    exact Real.rpow_le_rpow (laplacianSymbol_nonneg h ξ) (laplacianSymbol_le h ξ) hσ0
  · push Not at hσ0
    refine ((integrableOn_norm_rpow_brillouinZone hh (by linarith : -(n : ℝ) < 2 * σ)).const_mul
      ((4 / Real.pi ^ 2) ^ σ)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem (measurableSet_brillouinZone n h),
      ae_ne_zero_brillouinZone hn h] with ξ hξ h0
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (laplacianSymbol_nonneg h ξ) σ)]
    exact laplacianSymbol_rpow_le_of_nonpos hh hσ0.le hξ h0

private lemma integrableOn_laplacianSymbol_rpow_mul_norm_brillouinZone {n : ℕ} {h ν : ℝ}
    (hn : 1 ≤ n) (hh : 0 < h) (hν : -(n : ℝ) < -2 * ν + 1) :
    IntegrableOn (fun ξ : Rn n ↦ laplacianSymbol h ξ ^ (-ν) * ‖ξ‖) (brillouinZone n h) volume := by
  let _ : IsFiniteMeasure (volume.restrict (brillouinZone n h)) :=
    instIsFiniteMeasureRestrictBrillouinZone n h
  have hmeas : AEStronglyMeasurable (fun ξ : Rn n ↦ laplacianSymbol h ξ ^ (-ν) * ‖ξ‖)
      (volume.restrict (brillouinZone n h)) :=
    (((continuous_laplacianSymbol' h).measurable.pow_const (-ν)).mul
      continuous_norm.measurable).aestronglyMeasurable
  by_cases hν0 : ν ≤ 0
  · refine Integrable.of_bound hmeas
      ((4 * (n : ℝ) / h ^ 2) ^ (-ν) * (Real.sqrt n * (Real.pi / h) + 1)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_brillouinZone n h)] with ξ hξ
    have hball : ‖ξ‖ < Real.sqrt n * (Real.pi / h) + 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using brillouinZone_subset_ball hh hξ
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (laplacianSymbol_nonneg h ξ) _)
      (norm_nonneg _))]
    exact mul_le_mul (Real.rpow_le_rpow (laplacianSymbol_nonneg h ξ) (laplacianSymbol_le h ξ)
      (by linarith)) hball.le (norm_nonneg _) (by positivity)
  · push Not at hν0
    refine ((integrableOn_norm_rpow_brillouinZone hh hν).const_mul
      ((4 / Real.pi ^ 2) ^ (-ν))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem (measurableSet_brillouinZone n h),
      ae_ne_zero_brillouinZone hn h] with ξ hξ h0
    have hn_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr h0
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (laplacianSymbol_nonneg h ξ) _)
      (norm_nonneg _))]
    have hle := laplacianSymbol_rpow_le_of_nonpos hh (by linarith : -ν ≤ 0) hξ h0
    calc laplacianSymbol h ξ ^ (-ν) * ‖ξ‖
        ≤ ((4 / Real.pi ^ 2) ^ (-ν) * ‖ξ‖ ^ (2 * -ν)) * ‖ξ‖ :=
          mul_le_mul_of_nonneg_right hle (norm_nonneg _)
      _ = (4 / Real.pi ^ 2) ^ (-ν) * (‖ξ‖ ^ (-2 * ν) * ‖ξ‖ ^ (1 : ℝ)) := by
          rw [Real.rpow_one, show 2 * -ν = -2 * ν by ring]; ring
      _ = (4 / Real.pi ^ 2) ^ (-ν) * ‖ξ‖ ^ (-2 * ν + 1) := by rw [← Real.rpow_add hn_pos]

/-- Sharp admissibility condition for convergence of the right-sided Riemann–Liouville tail
integral in Theorem 4.1 (`LevyLeblond_Preprint.tex:759`): either $1/\alpha \in \mathbb{N}$, or
$\lceil 1/\alpha \rceil \alpha - 1 < n / 2$ (which holds unconditionally whenever $n \ge 2$), or
the initial datum has zero mean $\mathcal{F}_h \Phi_0(0) = 0$. -/
def SemigroupTimeFractionalAdmissible {n : ℕ} (h α : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (Φ₀ : latticeSubgroup n h → E) : Prop :=
  ((Nat.ceil α⁻¹ : ℝ) = α⁻¹) ∨ ((Nat.ceil α⁻¹ : ℝ) * α - 1 < (n : ℝ) / 2) ∨
    discreteFourier h Φ₀ 0 = 0

/-- Unfolding characterization of `SemigroupTimeFractionalAdmissible`. -/
@[simp] theorem semigroupTimeFractionalAdmissible_iff {n : ℕ} {h α : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {Φ₀ : latticeSubgroup n h → E} :
    SemigroupTimeFractionalAdmissible h α Φ₀ ↔
      ((Nat.ceil α⁻¹ : ℝ) = α⁻¹) ∨ ((Nat.ceil α⁻¹ : ℝ) * α - 1 < (n : ℝ) / 2) ∨
        discreteFourier h Φ₀ 0 = 0 :=
  Iff.rfl

/-- For every dimension $n \ge 2$ and every $0 < \alpha \le 1$,
`SemigroupTimeFractionalAdmissible h α Φ₀` holds unconditionally with zero extra condition on
$\alpha$ or $\Phi_0$. -/
theorem semigroupTimeFractionalAdmissible_of_two_le {n : ℕ} (hn : 2 ≤ n) {h α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Φ₀ : latticeSubgroup n h → E) :
    SemigroupTimeFractionalAdmissible h α Φ₀ := by
  refine Or.inr (Or.inl ?_)
  have hmul : (Nat.ceil α⁻¹ : ℝ) * α < (α⁻¹ + 1) * α :=
    mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (inv_nonneg.mpr hα0.le)) hα0
  rw [add_mul, inv_mul_cancel₀ hα0.ne', one_mul] at hmul
  have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

private lemma setIntegral_Ioi_shift' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (τ : ℝ) : (∫ s in Ioi τ, g s) = ∫ p in Ioi (0 : ℝ), g (p + τ) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self (fun s ↦ (Ioi τ).indicator g s) τ]
  congr 1 with p; by_cases hp : 0 < p
  · simp [Set.indicator_of_mem, hp, show τ < p + τ by linarith]
  · simp [Set.indicator_of_notMem, hp, show ¬ τ < p + τ by linarith]

private lemma integrableOn_Ioi_shift_iff {E : Type*} [NormedAddCommGroup E]
    (g : ℝ → E) (τ : ℝ) :
    IntegrableOn g (Ioi τ) ↔ IntegrableOn (fun p : ℝ ↦ g (p + τ)) (Ioi 0) := by
  rw [← integrable_indicator_iff measurableSet_Ioi, ← integrable_indicator_iff measurableSet_Ioi]
  have hcomp : (Ioi (0 : ℝ)).indicator (fun q ↦ g (q + τ)) =
      fun p ↦ (Ioi τ).indicator g (p + τ) := by
    ext p; by_cases hp : 0 < p
    · simp [Set.indicator_of_mem, hp, show τ < p + τ by linarith]
    · simp [Set.indicator_of_notMem, hp, show ¬ τ < p + τ by linarith]
  rw [hcomp]
  exact ((MeasureTheory.measurePreserving_add_right volume τ).integrable_comp_emb
    (measurableEmbedding_addRight τ)).symm

private lemma integral_gelfandShilov_real_exp {ν r : ℝ} (hν : 0 < ν) (hr : 0 < r) :
    (∫ p in Ioi (0 : ℝ), gelfandShilov ν p * Real.exp (-p * r)) = r ^ (-ν) := by
  have hcexp := integral_gelfandShilov_cexp hν (z := (r : ℂ)) (by simpa using hr)
  have hre_lhs : ((∫ p in Ioi (0 : ℝ),
      (gelfandShilov ν p : ℂ) * Complex.exp (-(p : ℂ) * (r : ℂ))).re) =
      ∫ p in Ioi (0 : ℝ), gelfandShilov ν p * Real.exp (-p * r) := by
    have hc := Complex.reCLM.integral_comp_comm
      (integrableOn_gelfandShilov_cexp hν (z := (r : ℂ)) (by simpa using hr))
    rw [← Complex.reCLM_apply, ← hc]
    refine setIntegral_congr_fun measurableSet_Ioi fun p _ ↦ ?_
    change ((gelfandShilov ν p : ℂ) * Complex.exp (-(p : ℂ) * (r : ℂ))).re = _
    rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  have hre_rhs : (((r : ℂ) ^ (-((ν : ℝ) : ℂ))).re) = r ^ (-ν) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow hr.le, Complex.ofReal_re]
  exact hre_lhs.symm.trans ((congrArg Complex.re hcexp).trans hre_rhs)

private lemma fracSemigroup_rl_tail_repr {n : ℕ} {h α θ : ℝ} (hn : 1 ≤ n) (hh : 0 < h)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hθ : |θ| ≤ α * Real.pi / 2)
    (hk : (Nat.ceil α⁻¹ : ℝ) ≠ α⁻¹) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] {Φ₀ : Lat n h → E}
    (hΦ₀ : IsRapidDecayLattice Φ₀) (hadm : SemigroupTimeFractionalAdmissible h α Φ₀)
    (x : Lat n h) :
    let ν : ℝ := (Nat.ceil α⁻¹ : ℝ) - α⁻¹
    let z : Rn n → ℂ := fracSymbol h α θ
    IntegrableOn (fun ξ : Rn n ↦ z ξ ^ (-((ν : ℝ) : ℂ)) • discreteFourier h Φ₀ ξ)
      (brillouinZone n h) ∧
    (∀ τ : ℝ, IntegrableOn (fun s : ℝ ↦
      gelfandShilov ν (s - τ) • fractionalSemigroup h α θ s Φ₀ x) (Ioi τ)) ∧
    (∀ τ : ℝ, (∫ s in Ioi τ, gelfandShilov ν (s - τ) • fractionalSemigroup h α θ s Φ₀ x) =
      discreteFourierInv h (fun ξ ↦
        Complex.exp (-(τ : ℂ) * z ξ) • (z ξ ^ (-((ν : ℝ) : ℂ)) • discreteFourier h Φ₀ ξ)) x) := by
  let k : ℕ := Nat.ceil α⁻¹
  let ν : ℝ := (k : ℝ) - α⁻¹
  have hν0 : 0 < ν := sub_pos.mpr (lt_of_le_of_ne (Nat.le_ceil α⁻¹) (Ne.symm hk))
  have hν1 : ν < 1 := by dsimp [ν, k]; linarith [Nat.ceil_lt_add_one (inv_nonneg.mpr hα0.le)]
  have hα_lt : α < 1 := lt_of_le_of_ne hα1 fun h1 ↦ by subst h1; norm_num at hk
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo (abs_lt.mp (lt_of_le_of_lt hθ (by nlinarith [Real.pi_pos])))
  let z : Rn n → ℂ := fracSymbol h α θ
  have hz_cont : Continuous z := continuous_fracSymbol h hα0.le θ
  have hz_re (ξ : Rn n) : (z ξ).re = Real.cos θ * laplacianSymbol h ξ ^ α := by
    dsimp [z, fracSymbol]
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  have hz_norm (ξ : Rn n) : ‖z ξ‖ = laplacianSymbol h ξ ^ α := by
    dsimp [z, fracSymbol]
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (laplacianSymbol_nonneg h ξ) α)]
  have hne0 := ae_ne_zero_brillouinZone hn h
  have hΦ_l1 : Summable (fun y : Lat n h ↦ ‖Φ₀ y‖) := hΦ₀.summable_norm hh
  have hαν_eq : α * ν = (k : ℝ) * α - 1 := by
    dsimp [ν]; rw [mul_sub, mul_inv_cancel₀ hα0.ne', mul_comm]
  have hdom_int : IntegrableOn (fun ξ : Rn n ↦
      laplacianSymbol h ξ ^ (-(α * ν)) * ‖discreteFourier h Φ₀ ξ‖) (brillouinZone n h) := by
    have hmeas : AEStronglyMeasurable (fun ξ : Rn n ↦
        laplacianSymbol h ξ ^ (-(α * ν)) * ‖discreteFourier h Φ₀ ξ‖)
        (volume.restrict (brillouinZone n h)) :=
      (((continuous_laplacianSymbol' h).measurable.pow_const (-(α * ν))).aestronglyMeasurable).mul
        (aestronglyMeasurable_discreteFourier hΦ_l1).norm
    rcases hadm with hk_eq | hdim | hzero
    · exact absurd hk_eq hk
    · let D : ℝ := |h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2)| * ∑' y : Lat n h, ‖Φ₀ y‖
      refine ((integrableOn_laplacianSymbol_rpow_brillouinZone hn hh (by linarith :
        -((n : ℝ) / 2) < -(α * ν))).const_mul D).mono' hmeas ?_
      filter_upwards [ae_restrict_mem (measurableSet_brillouinZone n h)] with ξ _
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (laplacianSymbol_nonneg h ξ) _)
        (norm_nonneg _)), mul_comm D]
      exact mul_le_mul_of_nonneg_left (norm_discreteFourier_le' hΦ_l1 ξ)
        (Real.rpow_nonneg (laplacianSymbol_nonneg h ξ) _)
    · obtain ⟨C, _, hC⟩ := norm_discreteFourier_le_mul_norm_of_zero hh hΦ₀ hzero
      have hαν_lt1 : α * ν < 1 := by nlinarith
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      refine ((integrableOn_laplacianSymbol_rpow_mul_norm_brillouinZone hn hh
        (by linarith : -(n : ℝ) < -2 * (α * ν) + 1)).const_mul C).mono' hmeas ?_
      filter_upwards [ae_restrict_mem (measurableSet_brillouinZone n h)] with ξ _
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (laplacianSymbol_nonneg h ξ) _)
        (norm_nonneg _))]
      calc laplacianSymbol h ξ ^ (-(α * ν)) * ‖discreteFourier h Φ₀ ξ‖
          ≤ laplacianSymbol h ξ ^ (-(α * ν)) * (C * ‖ξ‖) :=
            mul_le_mul_of_nonneg_left (hC ξ) (Real.rpow_nonneg (laplacianSymbol_nonneg h ξ) _)
        _ = C * (laplacianSymbol h ξ ^ (-(α * ν)) * ‖ξ‖) := by ring
  have hg_int : IntegrableOn (fun ξ : Rn n ↦ z ξ ^ (-((ν : ℝ) : ℂ)) • discreteFourier h Φ₀ ξ)
      (brillouinZone n h) := by
    refine hdom_int.mono'
      (((hz_cont.measurable.pow_const (-((ν : ℝ) : ℂ))).aestronglyMeasurable).smul
        (aestronglyMeasurable_discreteFourier hΦ_l1)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_brillouinZone n h), hne0] with ξ hξ h0
    have hd := laplacianSymbol_pos_of_mem_brillouinZone_ne_zero hh hξ h0
    have hz_ne : z ξ ≠ 0 := fun h0' ↦ by
      have := hz_re ξ; rw [h0', Complex.zero_re] at this
      exact (mul_pos hcos_pos (Real.rpow_pos_of_pos hd α)).ne' this.symm
    rw [norm_smul, Complex.norm_cpow_of_ne_zero hz_ne, hz_norm,
      show (-((ν : ℝ) : ℂ)).re = -ν by simp, show (-((ν : ℝ) : ℂ)).im = 0 by simp,
      mul_zero, Real.exp_zero, div_one, ← Real.rpow_mul hd.le, show α * -ν = -(α * ν) by ring]
  refine ⟨hg_int, ?_⟩
  let μI : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let μQ : Measure (Rn n) := volume.restrict (brillouinZone n h)
  let c₂ : ℂ := (((2 * Real.pi) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ)
  let M : ℝ := (4 * (n : ℝ) / h ^ 2) ^ α
  have hF_all (τ : ℝ) :
      IntegrableOn (fun s : ℝ ↦
        gelfandShilov ν (s - τ) • fractionalSemigroup h α θ s Φ₀ x) (Ioi τ) ∧
      (∫ s in Ioi τ, gelfandShilov ν (s - τ) • fractionalSemigroup h α θ s Φ₀ x) =
        discreteFourierInv h (fun ξ ↦
          Complex.exp (-(τ : ℂ) * z ξ) • (z ξ ^ (-((ν : ℝ) : ℂ)) • discreteFourier h Φ₀ ξ)) x := by
    let G : ℝ × Rn n → E := fun q ↦
      gelfandShilov ν q.1 •
        (invPhase x q.2 • (Complex.exp (-((q.1 + τ : ℝ) : ℂ) * z q.2) • discreteFourier h Φ₀ q.2))
    have hG_meas : AEStronglyMeasurable G (μI.prod μQ) :=
      (((measurable_gelfandShilov ν).comp measurable_fst).aestronglyMeasurable.smul
        (((continuous_invPhase x).comp continuous_snd).aestronglyMeasurable.smul
          ((Complex.continuous_exp.comp
            (((Complex.continuous_ofReal.comp
              (continuous_fst.add continuous_const)).neg).mul
              (hz_cont.comp continuous_snd))).aestronglyMeasurable.smul
            ((aestronglyMeasurable_discreteFourier hΦ_l1).comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_snd))))
    have hG_norm (p : ℝ) (ξ : Rn n) : ‖(G ∘ Prod.swap) (ξ, p)‖ =
        (gelfandShilov ν p * Real.exp (-p * (z ξ).re)) *
          (‖Complex.exp (-(τ : ℂ) * z ξ)‖ * ‖discreteFourier h Φ₀ ξ‖) := by
      dsimp [G]
      rw [norm_smul, norm_smul, norm_invPhase, one_mul, norm_smul, Complex.ofReal_add,
        show -((p : ℂ) + (τ : ℂ)) * z ξ = -(p : ℂ) * z ξ + -(τ : ℂ) * z ξ by ring,
        Complex.exp_add, norm_mul, Real.norm_of_nonneg (gelfandShilov_nonneg hν0 p),
        Complex.norm_exp, show (-(p : ℂ) * z ξ).re = -p * (z ξ).re by
          simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
            Complex.ofReal_im, neg_zero, zero_mul, sub_zero]]; ring
    have hG_int : Integrable G (μI.prod μQ) := by
      have hG_swap : Integrable (G ∘ Prod.swap) (μQ.prod μI) := by
        rw [MeasureTheory.integrable_prod_iff
          (hG_meas.comp_measurePreserving (Measure.measurePreserving_swap (μ := μQ) (ν := μI)))]
        refine ⟨?_, ?_⟩
        · filter_upwards [ae_restrict_mem (measurableSet_brillouinZone n h), hne0] with ξ hξ h0
          have hz_re_pos : 0 < (z ξ).re := by
            rw [hz_re]
            exact mul_pos hcos_pos (Real.rpow_pos_of_pos
              (laplacianSymbol_pos_of_mem_brillouinZone_ne_zero hh hξ h0) α)
          refine ((integrableOn_gelfandShilov_cexp hν0 hz_re_pos).norm.mul_const
            (‖Complex.exp (-(τ : ℂ) * z ξ)‖ * ‖discreteFourier h Φ₀ ξ‖)).mono' ?_
            (Filter.Eventually.of_forall fun p ↦ by
              rw [hG_norm, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (gelfandShilov_nonneg hν0 p),
                Complex.norm_exp (-(p : ℂ) * z ξ),
                show (-(p : ℂ) * z ξ).re = -p * (z ξ).re by
                  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
                    Complex.ofReal_im, neg_zero, zero_mul, sub_zero]])
          dsimp only [Function.comp_apply, Prod.swap_prod_mk, G]
          exact ((measurable_gelfandShilov ν).aestronglyMeasurable.smul
            (aestronglyMeasurable_const.smul
              (((Complex.continuous_exp.comp
                (((Complex.continuous_ofReal.comp
                  (continuous_id.add continuous_const)).neg).mul continuous_const)
                ).aestronglyMeasurable).smul aestronglyMeasurable_const)))
        · refine (hdom_int.const_mul (Real.exp (|τ| * M) * Real.cos θ ^ (-ν))).mono'
            (hG_meas.comp_measurePreserving
              (Measure.measurePreserving_swap (μ := μQ) (ν := μI))).norm.integral_prod_right' ?_
          filter_upwards [ae_restrict_mem (measurableSet_brillouinZone n h), hne0] with ξ hξ h0
          have hd := laplacianSymbol_pos_of_mem_brillouinZone_ne_zero hh hξ h0
          have hz_re_pos : 0 < (z ξ).re := by
            rw [hz_re]; exact mul_pos hcos_pos (Real.rpow_pos_of_pos hd α)
          have hτ_bd : ‖Complex.exp (-(τ : ℂ) * z ξ)‖ ≤ Real.exp (|τ| * M) := by
            rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
            calc (-(τ : ℂ) * z ξ).re ≤ ‖-(τ : ℂ) * z ξ‖ := Complex.re_le_norm _
              _ = |τ| * ‖z ξ‖ := by rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
              _ ≤ |τ| * M := mul_le_mul_of_nonneg_left (norm_fracSymbol_le h hα0.le θ ξ)
                  (abs_nonneg τ)
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
            show (∫ p in Ioi (0 : ℝ), ‖(G ∘ Prod.swap) (ξ, p)‖) =
              ((z ξ).re ^ (-ν)) * (‖Complex.exp (-(τ : ℂ) * z ξ)‖ * ‖discreteFourier h Φ₀ ξ‖) by
              simp_rw [hG_norm]; rw [integral_mul_const, integral_gelfandShilov_real_exp hν0
                hz_re_pos],
            hz_re, Real.mul_rpow hcos_pos.le (Real.rpow_nonneg hd.le α), ← Real.rpow_mul hd.le,
            show α * -ν = -(α * ν) by ring]
          calc (Real.cos θ ^ (-ν) * laplacianSymbol h ξ ^ (-(α * ν))) *
                (‖Complex.exp (-(τ : ℂ) * z ξ)‖ * ‖discreteFourier h Φ₀ ξ‖)
              ≤ (Real.cos θ ^ (-ν) * laplacianSymbol h ξ ^ (-(α * ν))) *
                (Real.exp (|τ| * M) * ‖discreteFourier h Φ₀ ξ‖) := by gcongr
            _ = Real.exp (|τ| * M) * Real.cos θ ^ (-ν) *
                (laplacianSymbol h ξ ^ (-(α * ν)) * ‖discreteFourier h Φ₀ ξ‖) := by ring
      exact MeasureTheory.integrable_swap_iff.mp hG_swap
    have hinner_p (p : ℝ) : c₂ • (∫ ξ in brillouinZone n h, G (p, ξ)) =
        gelfandShilov ν p • fractionalSemigroup h α θ (p + τ) Φ₀ x := by
      dsimp [G, c₂]
      rw [MeasureTheory.integral_smul (gelfandShilov ν p), smul_comm, fractionalSemigroup_def,
        discreteFourierInv_def]
      congr 2; refine setIntegral_congr_fun (measurableSet_brillouinZone n h) fun ξ _ ↦ ?_
      dsimp [z, fracSymbol, invPhase]; ring_nf
    have hinner_ξ : ∀ᵐ ξ ∂μQ, (∫ p in Ioi (0 : ℝ), G (p, ξ)) =
        invPhase x ξ • (Complex.exp (-(τ : ℂ) * z ξ) •
          (z ξ ^ (-((ν : ℝ) : ℂ)) • discreteFourier h Φ₀ ξ)) := by
      filter_upwards [ae_restrict_mem (measurableSet_brillouinZone n h), hne0] with ξ hξ h0
      have hz_re_pos : 0 < (z ξ).re := by
        rw [hz_re]
        exact mul_pos hcos_pos (Real.rpow_pos_of_pos
          (laplacianSymbol_pos_of_mem_brillouinZone_ne_zero hh hξ h0) α)
      have hpt (p : ℝ) : G (p, ξ) =
          ((gelfandShilov ν p : ℂ) * Complex.exp (-(p : ℂ) * z ξ)) •
            (invPhase x ξ • (Complex.exp (-(τ : ℂ) * z ξ) • discreteFourier h Φ₀ ξ)) := by
        dsimp [G]
        rw [Complex.ofReal_add,
          show -((p : ℂ) + (τ : ℂ)) * z ξ = -(p : ℂ) * z ξ + -(τ : ℂ) * z ξ by ring,
          Complex.exp_add, ← algebraMap_smul ℂ (gelfandShilov ν p), Complex.coe_algebraMap,
          smul_smul, smul_smul, smul_smul, smul_smul]
        congr 1; ring
      rw [setIntegral_congr_fun measurableSet_Ioi fun p _ ↦ hpt p,
        _root_.integral_smul_const, integral_gelfandShilov_cexp hν0 hz_re_pos,
        smul_comm (z ξ ^ (-((ν : ℝ) : ℂ))) (invPhase x ξ),
        smul_comm (z ξ ^ (-((ν : ℝ) : ℂ))) (Complex.exp (-(τ : ℂ) * z ξ))]
    refine ⟨?_, ?_⟩
    · rw [integrableOn_Ioi_shift_iff]
      exact (hG_int.integral_prod_left.smul c₂).congr
        (Filter.Eventually.of_forall fun p ↦ by
          dsimp only [Pi.smul_apply]; rw [add_sub_cancel_right]; exact hinner_p p)
    · rw [setIntegral_Ioi_shift']; simp_rw [add_sub_cancel_right, ← hinner_p]
      rw [MeasureTheory.integral_smul c₂, ← MeasureTheory.integral_prod G hG_int,
        MeasureTheory.integral_prod_symm G hG_int,
        MeasureTheory.integral_congr_ae hinner_ξ, discreteFourierInv_def]
  exact ⟨fun τ ↦ (hF_all τ).1, fun τ ↦ (hF_all τ).2⟩

/-- Pointwise right-sided Riemann–Liouville regularity `IsRiemannLiouvilleRegularAt α⁻¹` of
$s \mapsto \exp(-s e^{i\theta}(-\Delta_h)^\alpha)\Phi_0(x)$ under the sharp admissibility
condition `SemigroupTimeFractionalAdmissible h α Φ₀`. -/
theorem isRiemannLiouvilleRegularAt_fractionalSemigroup {n : ℕ} {h α : ℝ} (hn : 1 ≤ n)
    (hh : 0 < h) (hα0 : 0 < α) (hα1 : α ≤ 1) {θ : ℝ} (hθ : |θ| ≤ α * Real.pi / 2) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [CompleteSpace E] {Φ₀ : latticeSubgroup n h → E} (hΦ₀ : IsRapidDecayLattice Φ₀)
    (hadm : SemigroupTimeFractionalAdmissible h α Φ₀) (x : latticeSubgroup n h) (t : ℝ) :
    IsRiemannLiouvilleRegularAt α⁻¹ (fun s : ℝ ↦ fractionalSemigroup h α θ s Φ₀ x) t := by
  refine isRiemannLiouvilleRegularAt_iff.mpr ⟨fun _ ↦ ?_, fun hk ↦ ?_⟩
  · exact (contDiff_infty.mp (contDiff_fractionalSemigroup hα0.le θ (hΦ₀.summable_norm hh) x)
      (Nat.ceil α⁻¹)).contDiffAt
  · obtain ⟨hg_int, h_int, h_repr⟩ :=
      fracSemigroup_rl_tail_repr hn hh hα0 hα1 hθ hk hΦ₀ hadm x
    refine ⟨Filter.Eventually.of_forall h_int, ?_⟩
    have hcd := (parametric_cexp_hasDerivAt_and_contDiff
      (by positivity : 0 ≤ (4 * (n : ℝ) / h ^ 2) ^ α)
      (continuous_fracSymbol h hα0.le θ).aestronglyMeasurable
      (fun ξ _ ↦ norm_fracSymbol_le h hα0.le θ ξ) hg_int x).2.1
    rw [show (fun τ : ℝ ↦ ∫ s in Ioi τ, gelfandShilov ((Nat.ceil α⁻¹ : ℝ) - α⁻¹) (s - τ) •
        fractionalSemigroup h α θ s Φ₀ x) =
        fun τ : ℝ ↦ discreteFourierInv h (fun ξ ↦
          ((-fracSymbol h α θ ξ) ^ 0 * Complex.exp (-(τ : ℂ) * fracSymbol h α θ ξ)) •
            (fracSymbol h α θ ξ ^ (-(((Nat.ceil α⁻¹ : ℝ) - α⁻¹ : ℝ) : ℂ)) •
              discreteFourier h Φ₀ ξ)) x from
      funext fun τ ↦ by rw [h_repr τ]; simp only [pow_zero, one_mul]]
    exact (contDiff_infty.mp hcd (Nat.ceil α⁻¹)).contDiffAt

private lemma z_pow_mul_neg_nu_eq {n : ℕ} {h α θ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hθ : |θ| ≤ α * Real.pi / 2) (hk : (Nat.ceil α⁻¹ : ℝ) ≠ α⁻¹) {ξ : Rn n}
    (hd : 0 < laplacianSymbol h ξ) :
    fracSymbol h α θ ξ ^ (Nat.ceil α⁻¹) *
        fracSymbol h α θ ξ ^ (-(((Nat.ceil α⁻¹ : ℝ) - α⁻¹ : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (θ / α)) * (laplacianSymbol h ξ : ℂ) := by
  have hα_lt : α < 1 := lt_of_le_of_ne hα1 fun h1 ↦ by subst h1; norm_num at hk
  have hθ_Ioo := abs_lt.mp (lt_of_le_of_lt hθ
    (by nlinarith [Real.pi_pos] : α * Real.pi / 2 < Real.pi / 2))
  have hdα : 0 < laplacianSymbol h ξ ^ α := Real.rpow_pos_of_pos hd α
  let w : ℂ := (Real.log (laplacianSymbol h ξ ^ α) : ℂ) + Complex.I * (θ : ℂ)
  have hz_exp : fracSymbol h α θ ξ = Complex.exp w := by
    dsimp [fracSymbol, w]; rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hdα, mul_comm]
  rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ (hz_exp ▸ Complex.exp_ne_zero w),
    show ((Nat.ceil α⁻¹ : ℕ) : ℂ) + -(((Nat.ceil α⁻¹ : ℝ) - α⁻¹ : ℝ) : ℂ) = ((α⁻¹ : ℝ) : ℂ) by
      push_cast; ring,
    hz_exp, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero w),
    Complex.log_exp (by simp [w]; linarith [hθ_Ioo.1, Real.pi_pos])
      (by simp [w]; linarith [hθ_Ioo.2, Real.pi_pos])]
  have hmul : w * ((α⁻¹ : ℝ) : ℂ) =
      (Real.log (laplacianSymbol h ξ) : ℂ) + Complex.I * ((θ / α : ℝ) : ℂ) := by
    dsimp [w]; rw [Real.log_rpow hd]
    have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα0.ne'
    push_cast; field_simp [hαc]
  rw [hmul, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hd, Complex.ofReal_div, mul_comm]

/-- Time-fractional Cauchy PDE (`CauchyTimeFractional`, `LevyLeblond_Preprint.tex:759`):
$\mathbb{D}_t^{1/\alpha} \Phi(x, t) = -e^{i\theta/\alpha} \Delta_h \Phi(x, t)$ under the sharp
admissibility condition `SemigroupTimeFractionalAdmissible h α Φ₀`. -/
theorem riemannLiouvilleRight_fractionalSemigroup {n : ℕ} {h α : ℝ} (hn : 1 ≤ n) (hh : 0 < h)
    (hα0 : 0 < α) (hα1 : α ≤ 1) {θ : ℝ} (hθ : |θ| ≤ α * Real.pi / 2) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [CompleteSpace E] {Φ₀ : latticeSubgroup n h → E} (hΦ₀ : IsRapidDecayLattice Φ₀)
    (hadm : SemigroupTimeFractionalAdmissible h α Φ₀) (x : latticeSubgroup n h) (t : ℝ) :
    riemannLiouvilleRight α⁻¹ (fun s : ℝ ↦ fractionalSemigroup h α θ s Φ₀ x) t =
      -(Complex.exp (Complex.I * (θ / α)) •
        discreteLaplacian h (fractionalSemigroup h α θ t Φ₀) x) := by
  have hΦ_l1 : Summable (fun y : Lat n h ↦ ‖Φ₀ y‖) := hΦ₀.summable_norm hh
  have hS := summable_norm_fractionalSemigroup hh hα0 hα1 θ t hΦ_l1
  have hrhs_eq : -(Complex.exp (Complex.I * (θ / α)) •
      discreteLaplacian h (fractionalSemigroup h α θ t Φ₀) x) =
      discreteFourierInv h (fun ξ ↦
        (Complex.exp (Complex.I * (θ / α)) * (laplacianSymbol h ξ : ℂ) *
          Complex.exp (-(t : ℂ) * fracSymbol h α θ ξ)) • discreteFourier h Φ₀ ξ) x := by
    rw [← smul_neg, ← fractionalLaplacian_one hh hS x, fractionalLaplacian_def,
      discreteFourierInv_def, discreteFourierInv_def,
      smul_comm (Complex.exp (Complex.I * (θ / α))), ← MeasureTheory.integral_smul]
    congr 1; refine setIntegral_congr_fun (measurableSet_brillouinZone n h) fun ξ _ ↦ ?_
    rw [Real.rpow_one, discreteFourier_fractionalSemigroup hh hα0 hα1 θ t hΦ_l1 ξ,
      smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1; dsimp [fracSymbol]; ring_nf
  rw [hrhs_eq, riemannLiouvilleRight_def]; dsimp only
  split_ifs with hk
  · let k : ℕ := Nat.ceil α⁻¹
    have hαk : α * (k : ℝ) = 1 := by
      rw [show (k : ℝ) = α⁻¹ from hk, mul_inv_cancel₀ hα0.ne']
    rw [iteratedDeriv_fractionalSemigroup hα0.le θ hΦ_l1 x k t, discreteFourierInv_def,
      discreteFourierInv_def, smul_comm ((-1 : ℂ) ^ k), ← MeasureTheory.integral_smul]
    congr 1; refine setIntegral_congr_fun (measurableSet_brillouinZone n h) fun ξ _ ↦ ?_
    rw [smul_smul, smul_smul, smul_smul]; congr 1
    have hpow : (-1 : ℂ) ^ k * (-fracSymbol h α θ ξ) ^ k =
        Complex.exp (Complex.I * ((θ : ℂ) / (α : ℂ))) * (laplacianSymbol h ξ : ℂ) := by
      dsimp [fracSymbol]
      rw [← mul_pow, neg_one_mul, neg_neg, mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow,
        ← Real.rpow_natCast, ← Real.rpow_mul (laplacianSymbol_nonneg h ξ), hαk, Real.rpow_one]
      congr 2; rw [show (k : ℂ) = ((α⁻¹ : ℝ) : ℂ) by exact_mod_cast hk, Complex.ofReal_inv,
        div_eq_mul_inv]; ring
    have hexp_eq : Complex.exp (-(t : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
        ((laplacianSymbol h ξ ^ α : ℝ) : ℂ)) = Complex.exp (-(t : ℂ) * fracSymbol h α θ ξ) := by
      dsimp [fracSymbol]; congr 1; ring
    rw [hexp_eq, show (-1 : ℂ) ^ k * invPhase x ξ *
        ((-fracSymbol h α θ ξ) ^ k * Complex.exp (-(t : ℂ) * fracSymbol h α θ ξ)) =
      invPhase x ξ * ((-1 : ℂ) ^ k * (-fracSymbol h α θ ξ) ^ k) *
        Complex.exp (-(t : ℂ) * fracSymbol h α θ ξ) by ring, hpow]; ring
  · obtain ⟨hg_int, _, h_repr⟩ :=
      fracSemigroup_rl_tail_repr hn hh hα0 hα1 hθ hk hΦ₀ hadm x
    let k : ℕ := Nat.ceil α⁻¹
    let ν : ℝ := (k : ℝ) - α⁻¹
    have hiter := (parametric_cexp_hasDerivAt_and_contDiff
      (by positivity : 0 ≤ (4 * (n : ℝ) / h ^ 2) ^ α)
      (continuous_fracSymbol h hα0.le θ).aestronglyMeasurable
      (fun ξ _ ↦ norm_fracSymbol_le h hα0.le θ ξ) hg_int x).2.2 k t
    rw [show (fun τ : ℝ ↦ ∫ s in Ioi τ, gelfandShilov ν (s - τ) •
        fractionalSemigroup h α θ s Φ₀ x) =
        fun τ : ℝ ↦ discreteFourierInv h (fun ξ ↦
          ((-fracSymbol h α θ ξ) ^ 0 * Complex.exp (-(τ : ℂ) * fracSymbol h α θ ξ)) •
            (fracSymbol h α θ ξ ^ (-((ν : ℝ) : ℂ)) • discreteFourier h Φ₀ ξ)) x from
      funext fun τ ↦ by dsimp only [ν, k]; rw [h_repr τ]; simp only [pow_zero, one_mul]]
    dsimp only at hiter
    rw [hiter, discreteFourierInv_def, discreteFourierInv_def, smul_comm ((-1 : ℂ) ^ k),
      ← MeasureTheory.integral_smul]
    congr 1; refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_brillouinZone n h),
      ae_ne_zero_brillouinZone hn h] with ξ hξ h0
    have hd := laplacianSymbol_pos_of_mem_brillouinZone_ne_zero hh hξ h0
    rw [smul_smul, smul_smul, smul_smul, smul_smul]; congr 1
    have hpow := z_pow_mul_neg_nu_eq hα0 hα1 hθ hk hd
    dsimp [ν, k]
    calc (-1 : ℂ) ^ Nat.ceil α⁻¹ * invPhase x ξ *
          ((-fracSymbol h α θ ξ) ^ Nat.ceil α⁻¹ * Complex.exp (-(t : ℂ) * fracSymbol h α θ ξ)) *
          fracSymbol h α θ ξ ^ (-(((Nat.ceil α⁻¹ : ℝ) - α⁻¹ : ℝ) : ℂ))
        = invPhase x ξ *
            ((((-1 : ℂ) * -fracSymbol h α θ ξ) ^ Nat.ceil α⁻¹ *
              fracSymbol h α θ ξ ^ (-(((Nat.ceil α⁻¹ : ℝ) - α⁻¹ : ℝ) : ℂ))) *
              Complex.exp (-(t : ℂ) * fracSymbol h α θ ξ)) := by rw [mul_pow]; ring
      _ = invPhase x ξ *
            (Complex.exp (Complex.I * ((θ : ℂ) / (α : ℂ))) * (laplacianSymbol h ξ : ℂ) *
              Complex.exp (-(t : ℂ) * fracSymbol h α θ ξ)) := by rw [neg_one_mul, neg_neg, hpow]

/-! ### 4. Theorem 4.1 (`SemigroupCauchySolver`), $n \ge 2$ Corollary, and Remark 4.1 -/

/-- **Theorem 4.1** (`SemigroupCauchySolver`, `LevyLeblond_Preprint.tex:741-765`, repaired via
`SemigroupTimeFractionalAdmissible` for $n = 1$): for $1 \le n$, $h > 0$, $0 < \alpha \le 1$,
$|\theta| \le \alpha\pi/2$, and $\Phi_0 \in \mathcal{S}(h\mathbb{Z}^n; E)$ satisfying
`SemigroupTimeFractionalAdmissible h α Φ₀`, $\Phi(x, t) = \exp(-t e^{i\theta}(-\Delta_h)^\alpha)
\Phi_0(x)$ simultaneously solves both Cauchy problems (`CauchySemidiscrete` and
`CauchyTimeFractional`). -/
theorem semigroupCauchySolver {n : ℕ} {h α : ℝ} (hn : 1 ≤ n) (hh : 0 < h) (hα0 : 0 < α)
    (hα1 : α ≤ 1) {θ : ℝ} (hθ : |θ| ≤ α * Real.pi / 2) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
    {Φ₀ : latticeSubgroup n h → E} (hΦ₀ : IsRapidDecayLattice Φ₀)
    (hadm : SemigroupTimeFractionalAdmissible h α Φ₀) :
    (∀ (x : latticeSubgroup n h) (t : ℝ), 0 ≤ t →
      deriv (fun s : ℝ ↦ fractionalSemigroup h α θ s Φ₀ x) t =
        -(Complex.exp (Complex.I * θ) •
          fractionalLaplacian h α (fractionalSemigroup h α θ t Φ₀) x)) ∧
    (∀ (x : latticeSubgroup n h) (t : ℝ), 0 ≤ t →
      riemannLiouvilleRight α⁻¹ (fun s : ℝ ↦ fractionalSemigroup h α θ s Φ₀ x) t =
        -(Complex.exp (Complex.I * (θ / α)) •
          discreteLaplacian h (fractionalSemigroup h α θ t Φ₀) x)) ∧
    (∀ x : latticeSubgroup n h, fractionalSemigroup h α θ 0 Φ₀ x = Φ₀ x) :=
  ⟨fun x t _ ↦ deriv_fractionalSemigroup hh hα0 hα1 θ (hΦ₀.summable_norm hh) x t,
   fun x t _ ↦ riemannLiouvilleRight_fractionalSemigroup hn hh hα0 hα1 hθ hΦ₀ hadm x t,
   fun x ↦ fractionalSemigroup_zero_t hh α θ (hΦ₀.summable_norm hh) x⟩

/-- Unconditional **Theorem 4.1** in every dimension $n \ge 2$ (`LevyLeblond_Preprint.tex:741-765`):
holds for EVERY $h > 0$, EVERY $0 < \alpha \le 1$, EVERY $|\theta| \le \alpha\pi/2$, and EVERY
$\Phi_0 \in \mathcal{S}(h\mathbb{Z}^n; E)$ with zero extra hypothesis on $\alpha$ or $\Phi_0$. -/
theorem semigroupCauchySolver_of_two_le {n : ℕ} (hn : 2 ≤ n) {h α : ℝ} (hh : 0 < h)
    (hα0 : 0 < α) (hα1 : α ≤ 1) {θ : ℝ} (hθ : |θ| ≤ α * Real.pi / 2) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [CompleteSpace E] {Φ₀ : latticeSubgroup n h → E} (hΦ₀ : IsRapidDecayLattice Φ₀) :
    (∀ (x : latticeSubgroup n h) (t : ℝ), 0 ≤ t →
      deriv (fun s : ℝ ↦ fractionalSemigroup h α θ s Φ₀ x) t =
        -(Complex.exp (Complex.I * θ) •
          fractionalLaplacian h α (fractionalSemigroup h α θ t Φ₀) x)) ∧
    (∀ (x : latticeSubgroup n h) (t : ℝ), 0 ≤ t →
      riemannLiouvilleRight α⁻¹ (fun s : ℝ ↦ fractionalSemigroup h α θ s Φ₀ x) t =
        -(Complex.exp (Complex.I * (θ / α)) •
          discreteLaplacian h (fractionalSemigroup h α θ t Φ₀) x)) ∧
    (∀ x : latticeSubgroup n h, fractionalSemigroup h α θ 0 Φ₀ x = Φ₀ x) :=
  semigroupCauchySolver (by omega) hh hα0 hα1 hθ hΦ₀
    (semigroupTimeFractionalAdmissible_of_two_le hn hα0 hα1 Φ₀)

/-- **Remark 4.1** (`LevyLeblond_Preprint.tex:832-834`): the semigroup orbit
$\Phi(x, t) = \exp(-t e^{i\theta}(-\Delta_h)^\alpha)\Phi_0(x)$ simultaneously annihilates the
space-fractional heat operator $e^{-i\theta}\partial_t + (-\Delta_h)^\alpha$ and the
time-fractional heat operator $-e^{-i\theta/\alpha}\mathbb{D}_t^{1/\alpha} - \Delta_h$. -/
theorem semigroupCauchySolver_remark {n : ℕ} {h α : ℝ} (hn : 1 ≤ n) (hh : 0 < h) (hα0 : 0 < α)
    (hα1 : α ≤ 1) {θ : ℝ} (hθ : |θ| ≤ α * Real.pi / 2) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
    {Φ₀ : latticeSubgroup n h → E} (hΦ₀ : IsRapidDecayLattice Φ₀)
    (hadm : SemigroupTimeFractionalAdmissible h α Φ₀) (x : latticeSubgroup n h) (t : ℝ)
    (ht : 0 ≤ t) :
    spaceFractionalHeatOp h α θ (fun y s ↦ fractionalSemigroup h α θ s Φ₀ y) x t = 0 ∧
    timeFractionalHeatOp h θ α⁻¹ (fun y s ↦ fractionalSemigroup h α θ s Φ₀ y) x t = 0 := by
  obtain ⟨h1, h2, _⟩ := semigroupCauchySolver hn hh hα0 hα1 hθ hΦ₀ hadm
  have hexp1 : Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have hexp2 : Complex.exp (-Complex.I * ((θ : ℂ) * ((α⁻¹ : ℝ) : ℂ))) *
      Complex.exp (Complex.I * ((θ : ℂ) / (α : ℂ))) = 1 := by
    rw [← Complex.exp_add, Complex.ofReal_inv, div_eq_mul_inv]; ring_nf; exact Complex.exp_zero
  refine ⟨?_, ?_⟩
  · rw [spaceFractionalHeatOp_def, h1 x t ht, smul_neg, smul_smul, hexp1, one_smul, neg_add_cancel]
  · rw [timeFractionalHeatOp_def, h2 x t ht, smul_neg, neg_neg, smul_smul, hexp2, one_smul,
      sub_self]

/-! ### 5. Erratum 5 Counterexample (`LevyLeblond_Preprint.tex:759`, $n = 1, \alpha = 4/5$) -/

/-- The Kronecker delta $\Phi_0 = \delta_0 \otimes 1$ lies in the discrete Schwartz space
$\mathcal{S}(h\mathbb{Z}^1; \mathbb{C} \otimes \mathcal{C}\ell_{1,1})$. -/
theorem isRapidDecayLattice_deltaZero_one (h : ℝ) :
    IsRapidDecayLattice (Pi.single (0 : latticeSubgroup 1 h) (1 : ClComplex 1 1)) := by
  rw [isRapidDecayLattice_iff_nat]
  intro k
  refine ⟨‖(1 : ClComplex 1 1)‖, norm_nonneg _, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx; simp
  · simp [Pi.single_eq_of_ne hx]

/-- **Erratum 5** counterexample (`LevyLeblond_Preprint.tex:759`, `arXiv:2105.00355v2`):
for $n = 1$, any $h > 0$, $\alpha = 4/5$, $\theta = 0$, $t \ge 0$, and the Schwartz point mass
$\Phi_0 = \delta_0 \otimes 1 \in \mathcal{S}(h\mathbb{Z}; \mathbb{C}\otimes\mathcal{C}\ell_{1,1})$,
all hypotheses of Theorem 4.1 hold, yet the right-sided Riemann–Liouville tail integral integrand
$s \mapsto g_{\lceil 5/4 \rceil - 5/4}(s - t)\, \exp(-s (-\Delta_h)^{4/5})\Phi_0(0)$
is NOT integrable on $(t, \infty)$. -/
theorem semigroupCauchySolver_rl_integral_not_integrable_counterexample {h t : ℝ} (hh : 0 < h)
    (ht : 0 ≤ t) :
    let Φ₀ : latticeSubgroup 1 h → ClComplex 1 1 := Pi.single 0 1
    IsRapidDecayLattice Φ₀ ∧
    (0 < (4 / 5 : ℝ) ∧ (4 / 5 : ℝ) ≤ 1) ∧
    |(0 : ℝ)| ≤ (4 / 5 : ℝ) * Real.pi / 2 ∧
    ¬ IntegrableOn (fun s : ℝ ↦
      gelfandShilov ((Nat.ceil (4 / 5 : ℝ)⁻¹ : ℝ) - (4 / 5 : ℝ)⁻¹) (s - t) •
        fractionalSemigroup h (4 / 5) 0 s Φ₀ 0) (Ioi t) := by
  intro Φ₀
  refine ⟨isRapidDecayLattice_deltaZero_one h, ⟨by norm_num, by norm_num⟩,
    by rw [abs_zero]; positivity, ?_⟩
  have hceil : Nat.ceil (4 / 5 : ℝ)⁻¹ = 2 := by
    rw [Nat.ceil_eq_iff (by norm_num : (2 : ℕ) ≠ 0)]; norm_num
  rw [show (Nat.ceil (4 / 5 : ℝ)⁻¹ : ℝ) - (4 / 5 : ℝ)⁻¹ = 3 / 4 by rw [hceil]; norm_num]
  let _ : IsFiniteMeasure (volume.restrict (brillouinZone 1 h)) :=
    instIsFiniteMeasureRestrictBrillouinZone 1 h
  have hint_Q {s : ℝ} (hs : 0 < s) : IntegrableOn (fun ξ : Rn 1 ↦
      Real.exp (-s * laplacianSymbol h ξ ^ (4 / 5 : ℝ))) (brillouinZone 1 h) :=
    Integrable.of_bound
      (Real.continuous_exp.comp (continuous_const.mul
        ((continuous_laplacianSymbol' h).rpow_const fun _ ↦ Or.inr (by norm_num)))
        ).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ξ ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le)
            (Real.rpow_nonneg (laplacianSymbol_nonneg h ξ) _))
  have hΦ_eval {s : ℝ} (hs : 0 < s) :
      fractionalSemigroup h (4 / 5) 0 s Φ₀ 0 =
        (((h / (2 * Real.pi)) * ∫ ξ in brillouinZone 1 h,
          Real.exp (-s * laplacianSymbol h ξ ^ (4 / 5 : ℝ)) : ℝ) : ℂ) • (1 : ClComplex 1 1) := by
    have hfΦ₀ {ξ : Rn 1} (hξ : ξ ∈ brillouinZone 1 h) :
        discreteFourier h Φ₀ ξ =
          ((h ^ 1 / (2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) • (1 : ClComplex 1 1) := by
      rw [discreteFourier_of_mem Φ₀ hξ, discreteFourierPeriodic_def,
        tsum_eq_single (0 : Lat 1 h) (fun x hx ↦ by simp [Φ₀, Pi.single_eq_of_ne hx])]
      simp [Φ₀]
    rw [fractionalSemigroup_def, discreteFourierInv_def]
    rw [setIntegral_congr_fun (measurableSet_brillouinZone 1 h) (fun ξ hξ ↦ by
      rw [hfΦ₀ hξ, AddSubgroup.coe_zero, inner_zero_left, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, one_smul, mul_zero, Complex.exp_zero, mul_one, ← Complex.ofReal_neg,
        ← Complex.ofReal_mul, ← Complex.ofReal_exp, smul_smul, ← Complex.ofReal_mul] :
      ∀ ξ ∈ brillouinZone 1 h,
        Complex.exp (-Complex.I * (@inner ℝ (Rn 1) _ ((0 : Lat 1 h) : Rn 1) ξ : ℂ)) •
          (Complex.exp (-(s : ℂ) * Complex.exp (Complex.I * (0 : ℝ)) *
            (laplacianSymbol h ξ ^ (4 / 5 : ℝ) : ℝ)) • discreteFourier h Φ₀ ξ) =
        ((Real.exp (-s * laplacianSymbol h ξ ^ (4 / 5 : ℝ)) *
          (h ^ 1 / (2 * Real.pi) ^ ((1 : ℝ) / 2)) : ℝ) : ℂ) • (1 : ClComplex 1 1)),
      _root_.integral_smul_const, smul_smul]
    congr 1
    have hof := Complex.ofRealCLM.integral_comp_comm
      ((hint_Q hs).mul_const (h ^ 1 / (2 * Real.pi) ^ ((1 : ℝ) / 2)))
    rw [show (∫ ξ in brillouinZone 1 h,
        ((Real.exp (-s * laplacianSymbol h ξ ^ (4 / 5 : ℝ)) *
          (h ^ 1 / (2 * Real.pi) ^ ((1 : ℝ) / 2)) : ℝ) : ℂ)) =
        ((∫ ξ in brillouinZone 1 h,
          Real.exp (-s * laplacianSymbol h ξ ^ (4 / 5 : ℝ)) *
            (h ^ 1 / (2 * Real.pi) ^ ((1 : ℝ) / 2)) : ℝ) : ℂ) from hof,
      integral_mul_const, ← Complex.ofReal_mul]
    congr 1; rw [Nat.cast_one]
    have hsq : (2 * Real.pi) ^ (-((1 : ℝ) / 2)) * ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ =
        (2 * Real.pi)⁻¹ := by
      rw [← Real.rpow_neg Real.two_pi_pos.le, ← Real.rpow_add Real.two_pi_pos,
        show -((1 : ℝ) / 2) + -((1 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
    calc (2 * Real.pi) ^ (-((1 : ℝ) / 2)) *
          ((∫ ξ in brillouinZone 1 h, Real.exp (-s * laplacianSymbol h ξ ^ (4 / 5 : ℝ))) *
            (h ^ 1 / (2 * Real.pi) ^ ((1 : ℝ) / 2)))
        = h * ((2 * Real.pi) ^ (-((1 : ℝ) / 2)) * ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹) *
            ∫ ξ in brillouinZone 1 h, Real.exp (-s * laplacianSymbol h ξ ^ (4 / 5 : ℝ)) := by
          rw [pow_one, div_eq_mul_inv]; ring
      _ = h / (2 * Real.pi) *
            ∫ ξ in brillouinZone 1 h, Real.exp (-s * laplacianSymbol h ξ ^ (4 / 5 : ℝ)) := by
          rw [hsq, ← div_eq_mul_inv]
  let S₀ : ℝ := max (max 1 (t + 1)) ((h / Real.pi) ^ (8 / 5 : ℝ))
  have hS₀_pos : 0 < S₀ := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans (le_max_left _ _))
  have hS₀_gt_t : t < S₀ :=
    lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans (le_max_left _ _))
  have hint_lb {s : ℝ} (hs : S₀ < s) :
      Real.exp (-1) * s ^ (-(5 / 8 : ℝ)) ≤
        ∫ ξ in brillouinZone 1 h, Real.exp (-s * laplacianSymbol h ξ ^ (4 / 5 : ℝ)) := by
    have hs_pos : 0 < s := hS₀_pos.trans hs
    let δ : ℝ := s ^ (-(5 / 8 : ℝ))
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hs_pos _
    have hδ_le : δ ≤ Real.pi / h := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (h / Real.pi) ^ (8 / 5 : ℝ))
        ((le_max_right _ _).trans hs.le) (by norm_num : -(5 / 8 : ℝ) ≤ 0)
      rwa [← Real.rpow_mul (by positivity), show (8 / 5 : ℝ) * -(5 / 8 : ℝ) = -1 by norm_num,
        Real.rpow_neg_one, inv_div] at h1
    let A : Set (Rn 1) := {ξ : Rn 1 | ξ.ofLp 0 ∈ Ioc 0 δ}
    have hA_meas : MeasurableSet A :=
      measurableSet_Ioc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
    have hA_sub : A ⊆ brillouinZone 1 h := fun ξ hξ ↦ by
      rw [mem_brillouinZone_iff, Fin.forall_fin_one]
      exact ⟨(neg_lt_zero.mpr (div_pos Real.pi_pos hh)).trans hξ.1, hξ.2.trans hδ_le⟩
    have hvol : volume.real A = δ := by
      let e : Rn 1 ≃ᵐ (Fin 1 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm
      rw [Measure.real_def, show A = e ⁻¹' (Set.univ.pi fun _ : Fin 1 ↦ Ioc 0 δ) by
          ext ξ; simp [A, e, Fin.forall_fin_one],
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).measure_preimage
          (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc).nullMeasurableSet,
        MeasureTheory.volume_pi_pi, Fin.prod_univ_one, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal hδ_pos.le]
    have hpt : ∀ ξ ∈ A, Real.exp (-1) ≤ Real.exp (-s * laplacianSymbol h ξ ^ (4 / 5 : ℝ)) := by
      intro ξ hξ; refine Real.exp_le_exp.mpr ?_
      have hd_le : laplacianSymbol h ξ ≤ (ξ.ofLp 0) ^ 2 := by
        rw [laplacianSymbol_def, Fin.sum_univ_one]
        have hsin := pow_le_pow_left₀ (abs_nonneg _)
          (Real.abs_sin_le_abs (x := h * ξ.ofLp 0 / 2)) 2
        rw [sq_abs, sq_abs] at hsin
        calc (4 / h ^ 2) * Real.sin (h * ξ.ofLp 0 / 2) ^ 2
            ≤ (4 / h ^ 2) * (h * ξ.ofLp 0 / 2) ^ 2 :=
              mul_le_mul_of_nonneg_left hsin (by positivity)
          _ = (ξ.ofLp 0) ^ 2 := by field_simp [hh.ne']; ring
      have hpow_le : laplacianSymbol h ξ ^ (4 / 5 : ℝ) ≤ s⁻¹ :=
        calc laplacianSymbol h ξ ^ (4 / 5 : ℝ)
            ≤ ((ξ.ofLp 0) ^ 2) ^ (4 / 5 : ℝ) :=
              Real.rpow_le_rpow (laplacianSymbol_nonneg h ξ) hd_le (by norm_num)
          _ = (ξ.ofLp 0) ^ (8 / 5 : ℝ) := by
              rw [← Real.rpow_natCast (ξ.ofLp 0) 2, ← Real.rpow_mul hξ.1.le]; norm_num
          _ ≤ δ ^ (8 / 5 : ℝ) := Real.rpow_le_rpow hξ.1.le hξ.2 (by norm_num)
          _ = s⁻¹ := by
              dsimp [δ]; rw [← Real.rpow_mul hs_pos.le,
                show -(5 / 8 : ℝ) * (8 / 5 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
      have hmul := mul_le_mul_of_nonneg_left hpow_le hs_pos.le
      rw [mul_inv_cancel₀ hs_pos.ne'] at hmul; linarith
    have hQfin : volume (brillouinZone 1 h) < ⊤ := by
      simpa using measure_lt_top (volume.restrict (brillouinZone 1 h)) Set.univ
    calc Real.exp (-1) * δ = ∫ _ξ in A, Real.exp (-1) := by
          rw [setIntegral_const, smul_eq_mul, hvol, mul_comm]
      _ ≤ ∫ ξ in A, Real.exp (-s * laplacianSymbol h ξ ^ (4 / 5 : ℝ)) :=
          setIntegral_mono_on (integrableOn_const ((measure_mono hA_sub).trans_lt hQfin).ne)
            ((hint_Q hs_pos).mono_set hA_sub) hA_meas hpt
      _ ≤ ∫ ξ in brillouinZone 1 h, Real.exp (-s * laplacianSymbol h ξ ^ (4 / 5 : ℝ)) :=
          setIntegral_mono_set (hint_Q hs_pos)
            (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
            (Filter.Eventually.of_forall hA_sub)
  intro hint_tail
  have h1_pos : 0 < ‖(1 : ClComplex 1 1)‖ := norm_pos_iff.mpr one_ne_zero
  let C : ℝ := (Real.Gamma (3 / 4 : ℝ))⁻¹ * (h / (2 * Real.pi)) * Real.exp (-1) *
    ‖(1 : ClComplex 1 1)‖
  have hC_pos : 0 < C := by
    have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 4); positivity
  have hrpow_int : IntegrableOn (fun s : ℝ ↦ C * s ^ (-(7 / 8 : ℝ))) (Ioi S₀) := by
    refine (hint_tail.mono_set (Ioi_subset_Ioi hS₀_gt_t.le)).norm.mono'
      ((continuous_id.measurable.pow_const (-(7 / 8 : ℝ))).aestronglyMeasurable.const_mul C) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : S₀ < s)
    have hs_pos : 0 < s := hS₀_pos.trans hs
    have hst_pos : 0 < s - t := sub_pos.mpr (hS₀_gt_t.trans hs)
    have hg_lb : (Real.Gamma (3 / 4 : ℝ))⁻¹ * s ^ (-(1 / 4 : ℝ)) ≤
        gelfandShilov (3 / 4 : ℝ) (s - t) := by
      rw [gelfandShilov_of_pos hst_pos, show (3 / 4 : ℝ) - 1 = -(1 / 4 : ℝ) by norm_num]
      calc (Real.Gamma (3 / 4 : ℝ))⁻¹ * s ^ (-(1 / 4 : ℝ))
          = s ^ (-(1 / 4 : ℝ)) / Real.Gamma (3 / 4 : ℝ) := by ring
        _ ≤ (s - t) ^ (-(1 / 4 : ℝ)) / Real.Gamma (3 / 4 : ℝ) :=
            div_le_div_of_nonneg_right
              (Real.rpow_le_rpow_of_nonpos hst_pos (by linarith) (by norm_num))
              (Real.Gamma_pos_of_pos (by norm_num)).le
    have hI_nn : 0 ≤ ∫ ξ in brillouinZone 1 h, Real.exp (-s * laplacianSymbol h ξ ^ (4 / 5 : ℝ)) :=
      integral_nonneg fun _ ↦ Real.exp_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg hC_pos.le (Real.rpow_nonneg hs_pos.le _)),
      norm_smul, Real.norm_of_nonneg (gelfandShilov_nonneg (by norm_num) _), hΦ_eval hs_pos,
      norm_smul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by positivity) hI_nn)]
    have hcomb : s ^ (-(1 / 4 : ℝ)) * s ^ (-(5 / 8 : ℝ)) = s ^ (-(7 / 8 : ℝ)) := by
      rw [← Real.rpow_add hs_pos]; norm_num
    calc C * s ^ (-(7 / 8 : ℝ))
        = ((Real.Gamma (3 / 4 : ℝ))⁻¹ * s ^ (-(1 / 4 : ℝ))) *
            ((h / (2 * Real.pi)) * (Real.exp (-1) * s ^ (-(5 / 8 : ℝ))) *
              ‖(1 : ClComplex 1 1)‖) := by dsimp [C]; rw [← hcomb]; ring
      _ ≤ gelfandShilov (3 / 4 : ℝ) (s - t) *
            ((h / (2 * Real.pi)) *
              (∫ ξ in brillouinZone 1 h, Real.exp (-s * laplacianSymbol h ξ ^ (4 / 5 : ℝ))) *
              ‖(1 : ClComplex 1 1)‖) :=
          mul_le_mul hg_lb (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hint_lb hs) (by positivity)) h1_pos.le)
            (by positivity) (gelfandShilov_nonneg (by norm_num) _)
  have hbad : IntegrableOn (fun s : ℝ ↦ s ^ (-(7 / 8 : ℝ))) (Ioi S₀) :=
    (hrpow_int.const_mul C⁻¹).congr (Filter.Eventually.of_forall fun s ↦ by
      dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hC_pos.ne', one_mul])
  have hlt : -(7 / 8 : ℝ) < -1 := (integrableOn_Ioi_rpow_iff hS₀_pos).mp hbad
  norm_num at hlt

end Papers.arxiv_2105_00355
