module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Cunhua Pan,
   Ahmet Elbir, Van Nguyen, Pandelis Kourtessis, Symeon Chatzinotas, "Asymptotic Analysis of
   Max-Min Weighted SINR for IRS-Assisted MISO Systems with Hardware Impairments",
   arXiv:2107.02626 (v1), https://arxiv.org/abs/2107.02626. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.GaussianChannel
public import PaperLib.InformationTheory.KullbackLeibler.ComplexGaussianChannel
public import Papers.arxiv_2107_02626.SystemModel

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Uplink Baseband Signal, Mutual Information Lower Bound, and Problem $(\mathcal{P}1)$

This module formalizes Section III of Anastasios Papazafeiropoulos, Cunhua Pan, Ahmet Elbir,
Van Nguyen, Pandelis Kourtessis, and Symeon Chatzinotas, *Asymptotic Analysis of Max-Min Weighted
SINR for IRS-Assisted MISO Systems with Hardware Impairments* (`arXiv:2107.02626v1`):

1. **Uplink baseband signal and instantaneous SINR** (Eq. (7), Lemma 1 Eq. (8)):
   received vector $\mathbf{y} = \sum_{i=1}^K \mathbf{h}_i(x_i + \delta_{\mathrm{t},i}) +
   \boldsymbol{\delta}_{\mathrm{r}} + \mathbf{w}$, linear combiner output $\mathbf{v}_j^{\mathsf{H}}
   \mathbf{y}$, interference-plus-noise covariance matrix, positive definiteness, and instantaneous
   SINR $\gamma_j$ via Mathlib's `Matrix.hadamard`.
2. **Measure-theoretic mutual information and ergodic spectral efficiency lower bound** (proof of
   Lemma 1): signal-plus-effective-noise decomposition, derivation of $L^2$ integrability,
   uncorrelatedness, and exact second moment from the proper complex Gaussian AT-HI and signal laws,
   fixed-channel worst-case uncorrelated noise bound via
   `InformationTheory.ofReal_log_le_mutualInfoRV_complexGaussian_add_uncorrelated`, exact complex
   Gaussian capacity equality, and ergodic spectral efficiency lower bounds in nats and bits.
3. **Problem $(\mathcal{P}1)$ formulation and optimality** (Section III-A,
   Eqs. (9)–(12)): feasible set `IsFeasibleP1` and proof that
   any optimal power allocation for fixed combiners saturates the weighted sum-power constraint and
   equalizes all users' weighted SINRs $\gamma_1/\eta_1 = \dots = \gamma_K/\eta_K$.

All definitions and proofs are carried out under standard Lean axioms.

## Main declarations

- `uplinkReceivedSignal`, `combinerOutput`, `effectiveNoise`, `interferencePlusNoiseMatrix`,
  `interferencePlusNoiseMatrix_posDef`, `instantaneousSINR`: Uplink baseband signal, combiner
  output, effective noise, interference-plus-noise covariance matrix, and instantaneous SINR.
- `lemma1_combinerOutput_decomp`, `lemma1_desired_signal_power_eq`,
  `lemma1_interference_plus_noise_power_eq`, `lemma1_instantaneousSINR_eq_ratio`: Signal
  decomposition and power identities for Lemma 1.
- `lemma1_effectiveNoise_secondMoment_and_uncorrelated`, `lemma1_mutualInfoRV_ge_ofReal_log`,
  `lemma1_logb_two_le_toReal_mutualInfoRV`, `lemma1_mutualInfoRV_eq_ofReal_log_gaussian`,
  `lemma1_ergodic_spectral_efficiency_lower_bound`,
  `lemma1_ergodic_spectral_efficiency_lower_bound_logb`: Measure-theoretic instantaneous and
  ergodic spectral efficiency bounds via `InformationTheory.mutualInfoRV`.
- `IsFeasibleP1`, `isFeasibleP1_iff`, `problemP1_optimal_power_equalizes_weightedSINR`,
  `problemP1_feasible_optimal_power_equalizes_weightedSINR`: Feasibility predicate for
  $(\mathcal{P}1)$ and proof of active budget and equalized weighted SINRs at optimality.

## Source correspondence

- Section III, Eq. (7): `uplinkReceivedSignal`, `combinerOutput`,
  `effectiveNoise`, `lemma1_combinerOutput_decomp`.
- Section III, Lemma 1 and proof: `interferencePlusNoiseMatrix`,
  `interferencePlusNoiseMatrix_posDef`, `instantaneousSINR`, `lemma1_desired_signal_power_eq`,
  `lemma1_interference_plus_noise_power_eq`, `lemma1_instantaneousSINR_eq_ratio`,
  `lemma1_effectiveNoise_secondMoment_and_uncorrelated`, `lemma1_mutualInfoRV_ge_ofReal_log`,
  `lemma1_logb_two_le_toReal_mutualInfoRV`, `lemma1_mutualInfoRV_eq_ofReal_log_gaussian`,
  `lemma1_ergodic_spectral_efficiency_lower_bound`,
  `lemma1_ergodic_spectral_efficiency_lower_bound_logb`.
- Section III-A, Problem $(\mathcal{P}1)$: `IsFeasibleP1`, `isFeasibleP1_iff`,
  `problemP1_optimal_power_equalizes_weightedSINR`,
  `problemP1_feasible_optimal_power_equalizes_weightedSINR`.
-/

public section

namespace Papers.arxiv_2107_02626

open Matrix Complex BigOperators MeasureTheory ProbabilityTheory TauCeti.Probability
open InformationTheory
open scoped ComplexOrder ENNReal

/-! ## Section 1: Uplink Baseband Signal, Interference-Plus-Noise Matrix, and Instantaneous SINR -/

/-- Received uplink complex baseband signal vector at the BS (Eq. (7)):
$\mathbf{y} = \sum_{i=1}^K \mathbf{h}_i (x_i + \delta_{\mathrm{t},i}) +
\boldsymbol{\delta}_{\mathrm{r}} + \mathbf{w}$. -/
def uplinkReceivedSignal {m k : Type*} [Fintype k] (h : k → m → ℂ) (x δt : k → ℂ)
    (δr w : m → ℂ) : m → ℂ :=
  (∑ i : k, (x i + δt i) • h i) + δr + w

/-- Definitional unfolding of `uplinkReceivedSignal`. -/
theorem uplinkReceivedSignal_def {m k : Type*} [Fintype k] (h : k → m → ℂ) (x δt : k → ℂ)
    (δr w : m → ℂ) :
    uplinkReceivedSignal h x δt δr w = (∑ i : k, (x i + δt i) • h i) + δr + w := by
  rfl

/-- Linear receive combiner output $\mathbf{v}^{\mathsf{H}}\mathbf{y}$. -/
def combinerOutput {m : Type*} [Fintype m] (v y : m → ℂ) : ℂ :=
  star v ⬝ᵥ y

/-- Definitional unfolding of `combinerOutput`. -/
theorem combinerOutput_def {m : Type*} [Fintype m] (v y : m → ℂ) :
    combinerOutput v y = star v ⬝ᵥ y := by
  rfl

/-- Combined inter-user interference, transmit distortion, receive distortion, and thermal noise
seen at the output of receive combiner $\mathbf{v}$ when decoding user $j$. -/
def effectiveNoise {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    (h : k → m → ℂ) (x δt : k → ℂ) (δr w : m → ℂ) (j : k) (v : m → ℂ) : ℂ :=
  (∑ i ∈ Finset.univ.erase j, (star v ⬝ᵥ h i) * x i) +
    (∑ i : k, (star v ⬝ᵥ h i) * δt i) + (star v ⬝ᵥ δr) + (star v ⬝ᵥ w)

/-- Definitional unfolding of `effectiveNoise`. -/
theorem effectiveNoise_def {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    (h : k → m → ℂ) (x δt : k → ℂ) (δr w : m → ℂ) (j : k) (v : m → ℂ) :
    effectiveNoise h x δt δr w j v =
      (∑ i ∈ Finset.univ.erase j, (star v ⬝ᵥ h i) * x i) +
        (∑ i : k, (star v ⬝ᵥ h i) * δt i) + (star v ⬝ᵥ δr) + (star v ⬝ᵥ w) := by
  rfl

/-- Exact signal-plus-effective-noise decomposition of the linear combiner output
$\mathbf{v}^{\mathsf{H}}\mathbf{y} = (\mathbf{v}^{\mathsf{H}}\mathbf{h}_j)x_j + N_j$. -/
theorem lemma1_combinerOutput_decomp {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    (h : k → m → ℂ) (x δt : k → ℂ) (δr w : m → ℂ) (j : k) (v : m → ℂ) :
    combinerOutput v (uplinkReceivedSignal h x δt δr w) =
      (star v ⬝ᵥ h j) * x j + effectiveNoise h x δt δr w j v := by
  rw [combinerOutput_def, uplinkReceivedSignal_def, effectiveNoise_def,
    dotProduct_add, dotProduct_add, dotProduct_sum]
  have hterm : ∀ i : k, star v ⬝ᵥ ((x i + δt i) • h i) =
      (star v ⬝ᵥ h i) * x i + (star v ⬝ᵥ h i) * δt i := fun i ↦ by
    rw [dotProduct_smul, smul_eq_mul]; ring
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ (star v ⬝ᵥ h i) * x i) (Finset.mem_univ j)]
  ring

/-- Uplink interference-plus-impairment-plus-noise covariance matrix for user $j$ in Lemma 1:
$\sum_{i \neq j} \frac{p_i}{M}\mathbf{h}_i\mathbf{h}_i^{\mathsf{H}} +
\mathbf{C}_{\delta_{\mathrm{t}}} + \mathbf{C}_{\delta_{\mathrm{r}}} + \sigma^2 \mathbf{I}_M$. -/
noncomputable def interferencePlusNoiseMatrix {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq m] [DecidableEq k] (κUE κBS σSq : ℝ) (p : k → ℝ) (h : k → m → ℂ)
    (j : k) : Matrix m m ℂ :=
  (∑ i ∈ Finset.univ.erase j, ((p i / (Fintype.card m : ℝ) : ℝ) : ℂ) • outerSelf (h i)) +
    txDistortionMatrix κUE p h + rxDistortionMatrix κBS p h +
    (σSq : ℂ) • (1 : Matrix m m ℂ)

/-- Definitional unfolding of `interferencePlusNoiseMatrix`. -/
theorem interferencePlusNoiseMatrix_def {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq m] [DecidableEq k] (κUE κBS σSq : ℝ) (p : k → ℝ) (h : k → m → ℂ)
    (j : k) :
    interferencePlusNoiseMatrix κUE κBS σSq p h j =
      (∑ i ∈ Finset.univ.erase j, ((p i / (Fintype.card m : ℝ) : ℝ) : ℂ) • outerSelf (h i)) +
        txDistortionMatrix κUE p h + rxDistortionMatrix κBS p h +
        (σSq : ℂ) • (1 : Matrix m m ℂ) := by
  rfl

/-- The interference-plus-noise covariance matrix for user $j$ is strictly positive definite when
$\kappa_{\mathrm{UE}} \ge 0$, $\kappa_{\mathrm{BS}} \ge 0$, $\sigma^2 > 0$, and $p_i \ge 0$. -/
theorem interferencePlusNoiseMatrix_posDef {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq m] [DecidableEq k] {κUE κBS σSq : ℝ} (hκUE : 0 ≤ κUE) (hκBS : 0 ≤ κBS)
    (hσ : 0 < σSq) {p : k → ℝ} (hp : ∀ i, 0 ≤ p i) (h : k → m → ℂ) (j : k) :
    (interferencePlusNoiseMatrix κUE κBS σSq p h j).PosDef := by
  rw [interferencePlusNoiseMatrix_def]
  have h1 : (∑ i ∈ Finset.univ.erase j,
      ((p i / (Fintype.card m : ℝ) : ℝ) : ℂ) • outerSelf (h i)).PosSemidef :=
    Matrix.posSemidef_sum _ fun i _ ↦ (outerSelf_posSemidef (h i)).smul
      (RCLike.ofReal_nonneg.mpr (div_nonneg (hp i) (Nat.cast_nonneg _)))
  exact (Matrix.PosDef.one.smul (RCLike.ofReal_pos.mpr hσ)).posSemidef_add
    ((h1.add (txDistortionMatrix_posSemidef hκUE hp h)).add
      (rxDistortionMatrix_posSemidef hκBS hp h))

/-- Instantaneous uplink SINR $\gamma_j$ of user $j$ with receive combiner $\mathbf{v}$
(Lemma 1). -/
noncomputable def instantaneousSINR {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq m] [DecidableEq k] (κUE κBS σSq : ℝ) (p : k → ℝ) (h : k → m → ℂ)
    (j : k) (v : m → ℂ) : ℝ :=
  ((p j / (Fintype.card m : ℝ)) * quadFormReal (outerSelf (h j)) v) /
    quadFormReal (interferencePlusNoiseMatrix κUE κBS σSq p h j) v

/-- Definitional unfolding of `instantaneousSINR`. -/
theorem instantaneousSINR_def {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq m] [DecidableEq k] (κUE κBS σSq : ℝ) (p : k → ℝ) (h : k → m → ℂ)
    (j : k) (v : m → ℂ) :
    instantaneousSINR κUE κBS σSq p h j v =
      ((p j / (Fintype.card m : ℝ)) * quadFormReal (outerSelf (h j)) v) /
        quadFormReal (interferencePlusNoiseMatrix κUE κBS σSq p h j) v := by
  rfl

/-- Desired signal power in the numerator of Lemma 1:
$\frac{p_j}{M} \mathbf{v}^{\mathsf{H}}\mathbf{h}_j\mathbf{h}_j^{\mathsf{H}}\mathbf{v}
= \frac{p_j}{M}|\mathbf{v}^{\mathsf{H}}\mathbf{h}_j|^2$. -/
theorem lemma1_desired_signal_power_eq {m k : Type*} [Fintype m]
    (p : k → ℝ) (h : k → m → ℂ) (j : k) (v : m → ℂ) :
    (p j / (Fintype.card m : ℝ)) * quadFormReal (outerSelf (h j)) v =
      (p j / (Fintype.card m : ℝ)) * ‖star v ⬝ᵥ h j‖ ^ 2 := by
  rw [quadFormReal_outerSelf]

/-- Explicit expansion of the interference-plus-impairment-plus-noise quadratic form in Lemma 1
using Mathlib's `Matrix.hadamard` (`rxDistortionMatrix`). -/
theorem lemma1_interference_plus_noise_power_eq {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq m] [DecidableEq k] (κUE κBS σSq : ℝ) (p : k → ℝ) (h : k → m → ℂ)
    (j : k) (v : m → ℂ) :
    quadFormReal (interferencePlusNoiseMatrix κUE κBS σSq p h j) v =
      (∑ i ∈ Finset.univ.erase j, (p i / (Fintype.card m : ℝ)) * ‖star v ⬝ᵥ h i‖ ^ 2) +
        (∑ i : k, (κUE * (p i / (Fintype.card m : ℝ))) * ‖star v ⬝ᵥ h i‖ ^ 2) +
        (∑ i : k, (κBS * (p i / (Fintype.card m : ℝ))) * ∑ a : m, ‖h i a‖ ^ 2 * ‖v a‖ ^ 2) +
        σSq * ∑ a : m, ‖v a‖ ^ 2 := by
  rw [interferencePlusNoiseMatrix_def, txDistortionMatrix_def, rxDistortionMatrix_def,
    quadFormReal_add, quadFormReal_add, quadFormReal_add,
    quadFormReal_sum, quadFormReal_sum, quadFormReal_sum, quadFormReal_smul_real, quadFormReal_one]
  simp_rw [quadFormReal_smul_real, quadFormReal_outerSelf, quadFormReal_hadamard_one_outerSelf]

/-- Explicit ratio expansion of `instantaneousSINR` (Lemma 1). -/
theorem lemma1_instantaneousSINR_eq_ratio {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq m] [DecidableEq k] (κUE κBS σSq : ℝ) (p : k → ℝ) (h : k → m → ℂ)
    (j : k) (v : m → ℂ) :
    instantaneousSINR κUE κBS σSq p h j v =
      ((p j / (Fintype.card m : ℝ)) * ‖star v ⬝ᵥ h j‖ ^ 2) /
        ((∑ i ∈ Finset.univ.erase j, (p i / (Fintype.card m : ℝ)) * ‖star v ⬝ᵥ h i‖ ^ 2) +
          (∑ i : k, (κUE * (p i / (Fintype.card m : ℝ))) * ‖star v ⬝ᵥ h i‖ ^ 2) +
          (∑ i : k, (κBS * (p i / (Fintype.card m : ℝ))) *
            ∑ a : m, ‖h i a‖ ^ 2 * ‖v a‖ ^ 2) +
          σSq * ∑ a : m, ‖v a‖ ^ 2) := by
  rw [instantaneousSINR_def, lemma1_desired_signal_power_eq,
    lemma1_interference_plus_noise_power_eq]

/-! ## Section 2: Measure-Theoretic Mutual Information and Ergodic Spectral Efficiency Bound -/

/-- Pushing forward a centered proper complex Gaussian vector $\mathbf{Z} \sim \mathcal{CN}(0, C)$
by a linear combiner $\mathbf{v}^{\mathsf{H}}\mathbf{Z}$ yields a scalar proper complex Gaussian
of variance $\mathbf{v}^{\mathsf{H}} C \mathbf{v}$. -/
private lemma hasLaw_dotProduct_properComplexGaussian {m Ω : Type*} [Fintype m] [DecidableEq m]
    [MeasurableSpace Ω] {P : Measure Ω} {C : Matrix m m ℂ} (hC : C.PosSemidef)
    {Z : Ω → m → ℂ} (hZ : HasLaw Z (properComplexGaussianMeasure 0 C) P) (v : m → ℂ) :
    HasLaw (fun ω ↦ star v ⬝ᵥ Z ω) (complexGaussian1D 0 (quadFormReal C v)) P := by
  let L : Matrix Unit m ℂ := Matrix.of fun _ a ↦ star (v a)
  have haff := hZ.affine_properComplexGaussianMeasure hC L 0
  have hcov : L * C * Lᴴ = Matrix.of fun _ _ : Unit ↦ ((quadFormReal C v : ℝ) : ℂ) := by
    ext i j
    have hi : i = () := Subsingleton.elim i ()
    have hj : j = () := Subsingleton.elim j ()
    subst hi; subst hj
    have h00 : (L * C * Lᴴ) () () = star v ⬝ᵥ (C *ᵥ v) := by
      simp only [L, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_star,
        dotProduct, Matrix.mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    have him : (star v ⬝ᵥ (C *ᵥ v)).im = 0 :=
      (RCLike.nonneg_iff.mp (hC.dotProduct_mulVec_nonneg v)).2
    rw [h00, Matrix.of_apply]
    exact Complex.ext (by simp [quadFormReal_def]) (by simp [him])
  have hzero : L *ᵥ (0 : m → ℂ) + (0 : Unit → ℂ) = fun _ : Unit ↦ (0 : ℂ) := by ext i; simp
  rw [hcov, hzero] at haff
  have hcomp : (fun ω ↦ star v ⬝ᵥ Z ω) = (fun z : Unit → ℂ ↦ z ()) ∘ (fun ω ↦ L *ᵥ Z ω + 0) := by
    funext ω; simp [L, Matrix.mulVec, dotProduct]
  rw [hcomp, complexGaussian1D_def]
  exact ⟨(measurable_pi_apply ()).comp_aemeasurable haff.aemeasurable, by
    rw [← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply ()).aemeasurable
      haff.aemeasurable, haff.map_eq]⟩

private lemma memLp_two_of_complexGaussian1D {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℂ} {v : ℝ}
    (hX : HasLaw X (complexGaussian1D 0 v) P) : MemLp X 2 P := by
  have h := memLp_id_complexGaussian1D 0 v 2 (by simp)
  rw [← hX.map_eq] at h
  exact (memLp_map_measure_iff h.aestronglyMeasurable hX.aemeasurable).mp h

private lemma integral_eq_zero_of_complexGaussian1D {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℂ} {v : ℝ}
    (hX : HasLaw X (complexGaussian1D 0 v) P) : ∫ ω, X ω ∂P = 0 := by
  have h := integral_map (μ := P) (φ := X) (f := id) hX.aemeasurable aestronglyMeasurable_id
  rw [hX.map_eq] at h
  simpa [integral_id_complexGaussian1D] using h.symm

private lemma integral_norm_sq_of_complexGaussian1D {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℂ} {v : ℝ} (hv : 0 ≤ v)
    (hX : HasLaw X (complexGaussian1D 0 v) P) : ∫ ω, ‖X ω‖ ^ 2 ∂P = v := by
  have h := integral_map (μ := P) (φ := X) (f := fun z : ℂ ↦ ‖z‖ ^ 2) hX.aemeasurable (by fun_prop)
  rw [hX.map_eq, integral_norm_sq_complexGaussian1D hv] at h
  exact h.symm

private lemma memLp_finset_sum_two {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {F : ι → Ω → ℂ} (hF : ∀ i ∈ s, MemLp (F i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, F i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self i s)).add
      (ih fun l hl ↦ hF l (Finset.mem_insert_of_mem hl))

private lemma integral_mul_star_eq_zero_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℂ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) (hind : f ⟂ᵢ[P] g)
    (hmean : ∫ ω, f ω ∂P = 0) : ∫ ω, f ω * star (g ω) ∂P = 0 := by
  have hind' : f ⟂ᵢ[P] (fun ω ↦ star (g ω)) :=
    hind.comp measurable_id Complex.continuous_conj.measurable
  rw [hind'.integral_fun_mul_eq_mul_integral hf.aestronglyMeasurable
    hg.star.aestronglyMeasurable, hmean, zero_mul]

private lemma integral_norm_sq_add_of_orth {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℂ} (hf : MemLp f 2 P) (hg : MemLp g 2 P)
    (hfg : ∫ ω, f ω * star (g ω) ∂P = 0) :
    ∫ ω, ‖f ω + g ω‖ ^ 2 ∂P = (∫ ω, ‖f ω‖ ^ 2 ∂P) + (∫ ω, ‖g ω‖ ^ 2 ∂P) := by
  have hf_sq : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hg_sq : Integrable (fun ω ↦ ‖g ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hfg_int : Integrable (fun ω ↦ f ω * star (g ω)) P := hf.integrable_mul hg.star
  have hre_int : Integrable (fun ω ↦ 2 * (f ω * star (g ω)).re) P :=
    (show Integrable (fun ω ↦ (f ω * star (g ω)).re) P by
      simpa only [RCLike.re_eq_complex_re] using hfg_int.re).const_mul 2
  have hre_zero : ∫ ω, (f ω * star (g ω)).re ∂P = 0 := by
    rw [← RCLike.re_eq_complex_re, integral_re hfg_int, hfg, map_zero]
  have h12 : Integrable (fun ω ↦ ‖f ω‖ ^ 2 + 2 * (f ω * star (g ω)).re) P := hf_sq.add hre_int
  have hpt : ∀ ω, ‖f ω + g ω‖ ^ 2 = ‖f ω‖ ^ 2 + 2 * (f ω * star (g ω)).re + ‖g ω‖ ^ 2 := fun ω ↦ by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_add, Complex.star_def]
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  simp_rw [hpt]
  rw [integral_add h12 hg_sq, integral_add hf_sq hre_int, integral_const_mul, hre_zero,
    mul_zero, add_zero]

private lemma integral_mul_star_add_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g₁ g₂ : Ω → ℂ} (hf : MemLp f 2 P) (hg₁ : MemLp g₁ 2 P) (hg₂ : MemLp g₂ 2 P)
    (h₁ : ∫ ω, f ω * star (g₁ ω) ∂P = 0) (h₂ : ∫ ω, f ω * star (g₂ ω) ∂P = 0) :
    ∫ ω, f ω * star (g₁ ω + g₂ ω) ∂P = 0 := by
  have h1 : Integrable (fun ω ↦ f ω * star (g₁ ω)) P := hf.integrable_mul hg₁.star
  have h2 : Integrable (fun ω ↦ f ω * star (g₂ ω)) P := hf.integrable_mul hg₂.star
  simp_rw [star_add, mul_add]
  rw [integral_add h1 h2, h₁, h₂, add_zero]

private lemma integral_add_mul_star_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f₁ f₂ g : Ω → ℂ} (hf₁ : MemLp f₁ 2 P) (hf₂ : MemLp f₂ 2 P) (hg : MemLp g 2 P)
    (h₁ : ∫ ω, f₁ ω * star (g ω) ∂P = 0) (h₂ : ∫ ω, f₂ ω * star (g ω) ∂P = 0) :
    ∫ ω, (f₁ ω + f₂ ω) * star (g ω) ∂P = 0 := by
  have h1 : Integrable (fun ω ↦ f₁ ω * star (g ω)) P := hf₁.integrable_mul hg.star
  have h2 : Integrable (fun ω ↦ f₂ ω * star (g ω)) P := hf₂.integrable_mul hg.star
  simp_rw [add_mul]
  rw [integral_add h1 h2, h₁, h₂, add_zero]

private lemma integral_mul_star_sum_eq_zero {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℂ} {s : Finset ι} {G : ι → Ω → ℂ} (hf : MemLp f 2 P)
    (hG : ∀ i ∈ s, MemLp (G i) 2 P)
    (horth : ∀ i ∈ s, ∫ ω, f ω * star (G i ω) ∂P = 0) :
    ∫ ω, f ω * star (∑ i ∈ s, G i ω) ∂P = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hGs : ∀ l ∈ s, MemLp (G l) 2 P := fun l hl ↦ hG l (Finset.mem_insert_of_mem hl)
    simp_rw [Finset.sum_insert hi]
    exact integral_mul_star_add_eq_zero hf (hG i (Finset.mem_insert_self i s))
      (memLp_finset_sum_two s hGs) (horth i (Finset.mem_insert_self i s))
      (ih hGs fun l hl ↦ horth l (Finset.mem_insert_of_mem hl))

private lemma integral_sum_mul_star_eq_zero {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Finset ι} {F : ι → Ω → ℂ} {g : Ω → ℂ}
    (hF : ∀ i ∈ s, MemLp (F i) 2 P) (hg : MemLp g 2 P)
    (horth : ∀ i ∈ s, ∫ ω, F i ω * star (g ω) ∂P = 0) :
    ∫ ω, (∑ i ∈ s, F i ω) * star (g ω) ∂P = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hFs : ∀ l ∈ s, MemLp (F l) 2 P := fun l hl ↦ hF l (Finset.mem_insert_of_mem hl)
    simp_rw [Finset.sum_insert hi]
    exact integral_add_mul_star_eq_zero (hF i (Finset.mem_insert_self i s))
      (memLp_finset_sum_two s hFs) hg (horth i (Finset.mem_insert_self i s))
      (ih hFs fun l hl ↦ horth l (Finset.mem_insert_of_mem hl))

private lemma integral_norm_sq_sum_of_orth {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (F : ι → Ω → ℂ) (hF : ∀ i ∈ s, MemLp (F i) 2 P)
    (horth : ∀ i ∈ s, ∀ l ∈ s, i ≠ l → ∫ ω, F i ω * star (F l ω) ∂P = 0) :
    ∫ ω, ‖∑ i ∈ s, F i ω‖ ^ 2 ∂P = ∑ i ∈ s, ∫ ω, ‖F i ω‖ ^ 2 ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hFi : MemLp (F i) 2 P := hF i (Finset.mem_insert_self i s)
    have hFs : ∀ l ∈ s, MemLp (F l) 2 P := fun l hl ↦ hF l (Finset.mem_insert_of_mem hl)
    have hcross : ∫ ω, F i ω * star (∑ l ∈ s, F l ω) ∂P = 0 :=
      integral_mul_star_sum_eq_zero hFi hFs fun l hl ↦
        horth i (Finset.mem_insert_self i s) l (Finset.mem_insert_of_mem hl)
          (fun hEq ↦ hi (hEq ▸ hl))
    simp_rw [Finset.sum_insert hi]
    rw [integral_norm_sq_add_of_orth hFi (memLp_finset_sum_two s hFs) hcross,
      ih hFs fun a ha b hb hab ↦ horth a (Finset.mem_insert_of_mem ha)
        b (Finset.mem_insert_of_mem hb) hab]

/-- Derivation of $L^2$ integrability, uncorrelatedness with $x_j$, and exact second moment
$\mathbb{E}[|N_j|^2] = \mathbf{v}^{\mathsf{H}}\mathbf{Q}_j\mathbf{v}$ of `effectiveNoise`
directly from the proper complex Gaussian AT-HI, thermal noise, and user signal laws and their
pairwise independence. -/
theorem lemma1_effectiveNoise_secondMoment_and_uncorrelated {m k Ω : Type*} [Fintype m] [Fintype k]
    [DecidableEq m] [DecidableEq k] [MeasurableSpace Ω] {P : Measure Ω}
    {κUE κBS σSq : ℝ} (hκUE : 0 ≤ κUE) (hκBS : 0 ≤ κBS) (hσ : 0 < σSq)
    {p : k → ℝ} (hp : ∀ i, 0 ≤ p i) (h : k → m → ℂ) (j : k) (v : m → ℂ)
    {x δt : Ω → k → ℂ} {δr w : Ω → m → ℂ}
    (hx : ∀ i : k, HasLaw (fun ω ↦ x ω i)
      (complexGaussian1D 0 (p i / (Fintype.card m : ℝ))) P)
    (hδt : ∀ i : k, HasLaw (fun ω ↦ δt ω i)
      (complexGaussian1D 0 (txDistortionVar (m := m) κUE p i)) P)
    (hδr : HasLaw δr (properComplexGaussianMeasure 0 (rxDistortionCov κBS p h)) P)
    (hw : HasLaw w (properComplexGaussianMeasure 0 ((σSq : ℂ) • (1 : Matrix m m ℂ))) P)
    (hind_xx : Pairwise fun i l ↦ (fun ω ↦ x ω i) ⟂ᵢ[P] (fun ω ↦ x ω l))
    (hind_tt : Pairwise fun i l ↦ (fun ω ↦ δt ω i) ⟂ᵢ[P] (fun ω ↦ δt ω l))
    (hind_xt : ∀ i l, (fun ω ↦ x ω i) ⟂ᵢ[P] (fun ω ↦ δt ω l))
    (hind_xr : ∀ i, (fun ω ↦ x ω i) ⟂ᵢ[P] δr)
    (hind_xw : ∀ i, (fun ω ↦ x ω i) ⟂ᵢ[P] w)
    (hind_tr : ∀ i, (fun ω ↦ δt ω i) ⟂ᵢ[P] δr)
    (hind_tw : ∀ i, (fun ω ↦ δt ω i) ⟂ᵢ[P] w)
    (hind_rw : δr ⟂ᵢ[P] w) :
    MemLp (fun ω ↦ effectiveNoise h (x ω) (δt ω) (δr ω) (w ω) j v) 2 P ∧
      (∫ ω, x ω j * star (effectiveNoise h (x ω) (δt ω) (δr ω) (w ω) j v) ∂P = 0) ∧
      (∫ ω, ‖effectiveNoise h (x ω) (δt ω) (δr ω) (w ω) j v‖ ^ 2 ∂P =
        quadFormReal (interferencePlusNoiseMatrix κUE κBS σSq p h j) v) := by
  have hrx_psd : (rxDistortionCov κBS p h).PosSemidef := by
    rw [← rxDistortionMatrix_eq_rxDistortionCov]; exact rxDistortionMatrix_posSemidef hκBS hp h
  have hw_psd : ((σSq : ℂ) • (1 : Matrix m m ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (RCLike.ofReal_nonneg.mpr hσ.le)
  have hrx_law := hasLaw_dotProduct_properComplexGaussian hrx_psd hδr v
  have hw_law := hasLaw_dotProduct_properComplexGaussian hw_psd hw v
  let A : k → Ω → ℂ := fun i ω ↦ (star v ⬝ᵥ h i) * x ω i
  let B : k → Ω → ℂ := fun i ω ↦ (star v ⬝ᵥ h i) * δt ω i
  let R : Ω → ℂ := fun ω ↦ star v ⬝ᵥ δr ω
  let W : Ω → ℂ := fun ω ↦ star v ⬝ᵥ w ω
  let SA : Ω → ℂ := fun ω ↦ ∑ i ∈ Finset.univ.erase j, A i ω
  let SB : Ω → ℂ := fun ω ↦ ∑ i : k, B i ω
  have hmd : Measurable (fun z : m → ℂ ↦ star v ⬝ᵥ z) := by
    change Measurable (fun z : m → ℂ ↦ ∑ a : m, star (v a) * z a); fun_prop
  have hx_lp : ∀ i, MemLp (fun ω ↦ x ω i) 2 P := fun i ↦
    memLp_two_of_complexGaussian1D (hx i)
  have hA_lp : ∀ i, MemLp (A i) 2 P := fun i ↦ (hx_lp i).const_mul _
  have hB_lp : ∀ i, MemLp (B i) 2 P := fun i ↦
    (memLp_two_of_complexGaussian1D (hδt i)).const_mul _
  have hR_lp : MemLp R 2 P := memLp_two_of_complexGaussian1D hrx_law
  have hW_lp : MemLp W 2 P := memLp_two_of_complexGaussian1D hw_law
  have hSA_lp : MemLp SA 2 P := memLp_finset_sum_two _ fun i _ ↦ hA_lp i
  have hSB_lp : MemLp SB 2 P := memLp_finset_sum_two _ fun i _ ↦ hB_lp i
  have hAB_lp : MemLp (fun ω ↦ SA ω + SB ω) 2 P := hSA_lp.add hSB_lp
  have hABR_lp : MemLp (fun ω ↦ SA ω + SB ω + R ω) 2 P := hAB_lp.add hR_lp
  have hA_mean : ∀ i, ∫ ω, A i ω ∂P = 0 := fun i ↦ by
    simp only [A, integral_const_mul, integral_eq_zero_of_complexGaussian1D (hx i),
      mul_zero]
  have hB_mean : ∀ i, ∫ ω, B i ω ∂P = 0 := fun i ↦ by
    simp only [B, integral_const_mul, integral_eq_zero_of_complexGaussian1D (hδt i),
      mul_zero]
  have hR_mean : ∫ ω, R ω ∂P = 0 := integral_eq_zero_of_complexGaussian1D hrx_law
  have hxj_mean : ∫ ω, x ω j ∂P = 0 := integral_eq_zero_of_complexGaussian1D (hx j)
  have hN_eq : ∀ ω, effectiveNoise h (x ω) (δt ω) (δr ω) (w ω) j v =
      SA ω + SB ω + R ω + W ω := fun _ ↦ rfl
  have hcorr : ∫ ω, x ω j * star (effectiveNoise h (x ω) (δt ω) (δr ω) (w ω) j v) ∂P = 0 := by
    simp_rw [hN_eq]
    refine integral_mul_star_add_eq_zero (hx_lp j) hABR_lp hW_lp
      (integral_mul_star_add_eq_zero (hx_lp j) hAB_lp hR_lp
        (integral_mul_star_add_eq_zero (hx_lp j) hSA_lp hSB_lp
          (integral_mul_star_sum_eq_zero (hx_lp j) (fun i _ ↦ hA_lp i) fun i hi ↦
            integral_mul_star_eq_zero_of_indep (hx_lp j) (hA_lp i)
              ((hind_xx (Finset.ne_of_mem_erase hi).symm).comp measurable_id
                (continuous_const_mul _).measurable) hxj_mean)
          (integral_mul_star_sum_eq_zero (hx_lp j) (fun i _ ↦ hB_lp i) fun i _ ↦
            integral_mul_star_eq_zero_of_indep (hx_lp j) (hB_lp i)
              ((hind_xt j i).comp measurable_id (continuous_const_mul _).measurable) hxj_mean))
        (integral_mul_star_eq_zero_of_indep (hx_lp j) hR_lp
          ((hind_xr j).comp measurable_id hmd) hxj_mean))
      (integral_mul_star_eq_zero_of_indep (hx_lp j) hW_lp
        ((hind_xw j).comp measurable_id hmd) hxj_mean)
  have horth_SA_SB : ∫ ω, SA ω * star (SB ω) ∂P = 0 :=
    integral_sum_mul_star_eq_zero (fun i _ ↦ hA_lp i) hSB_lp fun i _ ↦
      integral_mul_star_sum_eq_zero (hA_lp i) (fun l _ ↦ hB_lp l) fun l _ ↦
        integral_mul_star_eq_zero_of_indep (hA_lp i) (hB_lp l)
          ((hind_xt i l).comp (continuous_const_mul _).measurable
            (continuous_const_mul _).measurable) (hA_mean i)
  have horth_AB_R : ∫ ω, (SA ω + SB ω) * star (R ω) ∂P = 0 :=
    integral_add_mul_star_eq_zero hSA_lp hSB_lp hR_lp
      (integral_sum_mul_star_eq_zero (fun i _ ↦ hA_lp i) hR_lp fun i _ ↦
        integral_mul_star_eq_zero_of_indep (hA_lp i) hR_lp
          ((hind_xr i).comp (continuous_const_mul _).measurable hmd) (hA_mean i))
      (integral_sum_mul_star_eq_zero (fun i _ ↦ hB_lp i) hR_lp fun i _ ↦
        integral_mul_star_eq_zero_of_indep (hB_lp i) hR_lp
          ((hind_tr i).comp (continuous_const_mul _).measurable hmd) (hB_mean i))
  have horth_ABR_W : ∫ ω, (SA ω + SB ω + R ω) * star (W ω) ∂P = 0 :=
    integral_add_mul_star_eq_zero hAB_lp hR_lp hW_lp
      (integral_add_mul_star_eq_zero hSA_lp hSB_lp hW_lp
        (integral_sum_mul_star_eq_zero (fun i _ ↦ hA_lp i) hW_lp fun i _ ↦
          integral_mul_star_eq_zero_of_indep (hA_lp i) hW_lp
            ((hind_xw i).comp (continuous_const_mul _).measurable hmd) (hA_mean i))
        (integral_sum_mul_star_eq_zero (fun i _ ↦ hB_lp i) hW_lp fun i _ ↦
          integral_mul_star_eq_zero_of_indep (hB_lp i) hW_lp
            ((hind_tw i).comp (continuous_const_mul _).measurable hmd) (hB_mean i)))
      (integral_mul_star_eq_zero_of_indep hR_lp hW_lp (hind_rw.comp hmd hmd) hR_mean)
  have hvar_SA : ∫ ω, ‖SA ω‖ ^ 2 ∂P =
      ∑ i ∈ Finset.univ.erase j, (p i / (Fintype.card m : ℝ)) * ‖star v ⬝ᵥ h i‖ ^ 2 := by
    rw [integral_norm_sq_sum_of_orth _ A (fun i _ ↦ hA_lp i) fun i _ l _ hil ↦
      integral_mul_star_eq_zero_of_indep (hA_lp i) (hA_lp l)
        ((hind_xx hil).comp (continuous_const_mul _).measurable
          (continuous_const_mul _).measurable) (hA_mean i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [A, norm_mul, mul_pow, integral_const_mul,
      integral_norm_sq_of_complexGaussian1D (div_nonneg (hp i) (Nat.cast_nonneg _))
        (hx i)]
    ring
  have hvar_SB : ∫ ω, ‖SB ω‖ ^ 2 ∂P =
      ∑ i : k, (κUE * (p i / (Fintype.card m : ℝ))) * ‖star v ⬝ᵥ h i‖ ^ 2 := by
    rw [integral_norm_sq_sum_of_orth _ B (fun i _ ↦ hB_lp i) fun i _ l _ hil ↦
      integral_mul_star_eq_zero_of_indep (hB_lp i) (hB_lp l)
        ((hind_tt hil).comp (continuous_const_mul _).measurable
          (continuous_const_mul _).measurable) (hB_mean i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [B, norm_mul, mul_pow, integral_const_mul,
      integral_norm_sq_of_complexGaussian1D (txDistortionVar_nonneg hκUE i (hp i))
        (hδt i), txDistortionVar_def]
    ring
  have hvar : ∫ ω, ‖effectiveNoise h (x ω) (δt ω) (δr ω) (w ω) j v‖ ^ 2 ∂P =
      quadFormReal (interferencePlusNoiseMatrix κUE κBS σSq p h j) v := by
    simp_rw [hN_eq]
    rw [integral_norm_sq_add_of_orth hABR_lp hW_lp horth_ABR_W,
      integral_norm_sq_add_of_orth hAB_lp hR_lp horth_AB_R,
      integral_norm_sq_add_of_orth hSA_lp hSB_lp horth_SA_SB, hvar_SA, hvar_SB,
      integral_norm_sq_of_complexGaussian1D (quadFormReal_nonneg_of_posSemidef hrx_psd v)
        hrx_law,
      integral_norm_sq_of_complexGaussian1D (quadFormReal_nonneg_of_posSemidef hw_psd v)
        hw_law,
      ← rxDistortionMatrix_eq_rxDistortionCov, quadFormReal_smul_real, quadFormReal_one,
      lemma1_interference_plus_noise_power_eq, rxDistortionMatrix_def, quadFormReal_sum]
    simp_rw [quadFormReal_smul_real, quadFormReal_hadamard_one_outerSelf]
  exact ⟨hABR_lp.add hW_lp, hcorr, hvar⟩

private lemma instantaneousSINR_eq_cgc_ratio {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq m] [DecidableEq k] (κUE κBS σSq : ℝ) (p : k → ℝ) (h : k → m → ℂ)
    (j : k) (v : m → ℂ) :
    instantaneousSINR κUE κBS σSq p h j v =
      ‖star v ⬝ᵥ h j‖ ^ 2 * (p j / (Fintype.card m : ℝ)) /
        quadFormReal (interferencePlusNoiseMatrix κUE κBS σSq p h j) v := by
  rw [instantaneousSINR_def, quadFormReal_outerSelf, mul_comm]

/-- Fixed-channel worst-case uncorrelated additive noise mutual information lower bound in nats
(Lemma 1): for any fixed channel realization $\mathbf{H}$ and nonzero combiner $\mathbf{v}$,
$\log(1 + \gamma_j) \le I_P(x_j ; \mathbf{v}^{\mathsf{H}}\mathbf{y})$. -/
theorem lemma1_mutualInfoRV_ge_ofReal_log {m k Ω : Type*} [Fintype m] [Fintype k] [Nonempty m]
    [DecidableEq m] [DecidableEq k] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {κUE κBS σSq : ℝ} (hκUE : 0 ≤ κUE) (hκBS : 0 ≤ κBS) (hσ : 0 < σSq)
    {p : k → ℝ} (hp : ∀ i, 0 ≤ p i) {j : k} (hpj : 0 < p j)
    (h : k → m → ℂ) {v : m → ℂ} (hv : v ≠ 0) {x δt : Ω → k → ℂ} {δr w : Ω → m → ℂ}
    (hxj : HasLaw (fun ω ↦ x ω j)
      (complexGaussian1D 0 (p j / (Fintype.card m : ℝ))) P)
    (hN_lp : MemLp (fun ω ↦ effectiveNoise h (x ω) (δt ω) (δr ω) (w ω) j v) 2 P)
    (hN_var : ∫ ω, ‖effectiveNoise h (x ω) (δt ω) (δr ω) (w ω) j v‖ ^ 2 ∂P ≤
      quadFormReal (interferencePlusNoiseMatrix κUE κBS σSq p h j) v)
    (hcorr : ∫ ω, x ω j * star (effectiveNoise h (x ω) (δt ω) (δr ω) (w ω) j v) ∂P = 0) :
    ENNReal.ofReal (Real.log (1 + instantaneousSINR κUE κBS σSq p h j v)) ≤
      mutualInfoRV (fun ω ↦ x ω j)
        (fun ω ↦ combinerOutput v (uplinkReceivedSignal h (x ω) (δt ω) (δr ω) (w ω))) P := by
  rw [show (fun ω ↦ combinerOutput v (uplinkReceivedSignal h (x ω) (δt ω) (δr ω) (w ω))) =
      fun ω ↦ (star v ⬝ᵥ h j) * x ω j + effectiveNoise h (x ω) (δt ω) (δr ω) (w ω) j v from
      funext fun ω ↦ lemma1_combinerOutput_decomp h (x ω) (δt ω) (δr ω) (w ω) j v,
    instantaneousSINR_eq_cgc_ratio]
  exact ofReal_log_le_mutualInfoRV_complexGaussian_add_uncorrelated
    (div_pos hpj (Nat.cast_pos.mpr Fintype.card_pos))
    (quadFormReal_pos_of_posDef (interferencePlusNoiseMatrix_posDef hκUE hκBS hσ hp h j) hv)
    hxj hN_lp hN_var hcorr

/-- Base-2 (bits/s/Hz) fixed-channel mutual information lower bound for Lemma 1 when the mutual
information is finite. -/
theorem lemma1_logb_two_le_toReal_mutualInfoRV {m k Ω : Type*} [Fintype m] [Fintype k] [Nonempty m]
    [DecidableEq m] [DecidableEq k] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {κUE κBS σSq : ℝ} (hκUE : 0 ≤ κUE) (hκBS : 0 ≤ κBS) (hσ : 0 < σSq)
    {p : k → ℝ} (hp : ∀ i, 0 ≤ p i) {j : k} (hpj : 0 < p j)
    (h : k → m → ℂ) {v : m → ℂ} (hv : v ≠ 0) {x δt : Ω → k → ℂ} {δr w : Ω → m → ℂ}
    (hxj : HasLaw (fun ω ↦ x ω j)
      (complexGaussian1D 0 (p j / (Fintype.card m : ℝ))) P)
    (hN_lp : MemLp (fun ω ↦ effectiveNoise h (x ω) (δt ω) (δr ω) (w ω) j v) 2 P)
    (hN_var : ∫ ω, ‖effectiveNoise h (x ω) (δt ω) (δr ω) (w ω) j v‖ ^ 2 ∂P ≤
      quadFormReal (interferencePlusNoiseMatrix κUE κBS σSq p h j) v)
    (hcorr : ∫ ω, x ω j * star (effectiveNoise h (x ω) (δt ω) (δr ω) (w ω) j v) ∂P = 0)
    (hfin : mutualInfoRV (fun ω ↦ x ω j)
      (fun ω ↦ combinerOutput v (uplinkReceivedSignal h (x ω) (δt ω) (δr ω) (w ω))) P ≠ ∞) :
    Real.logb 2 (1 + instantaneousSINR κUE κBS σSq p h j v) ≤
      (mutualInfoRV (fun ω ↦ x ω j)
        (fun ω ↦ combinerOutput v (uplinkReceivedSignal h (x ω) (δt ω) (δr ω) (w ω))) P).toReal /
        Real.log 2 := by
  have hdecomp : (fun ω ↦ combinerOutput v (uplinkReceivedSignal h (x ω) (δt ω) (δr ω) (w ω))) =
      fun ω ↦ (star v ⬝ᵥ h j) * x ω j + effectiveNoise h (x ω) (δt ω) (δr ω) (w ω) j v :=
    funext fun ω ↦ lemma1_combinerOutput_decomp h (x ω) (δt ω) (δr ω) (w ω) j v
  rw [hdecomp] at hfin ⊢
  rw [instantaneousSINR_eq_cgc_ratio]
  exact logb_two_le_toReal_mutualInfoRV_complexGaussian1D_add_uncorrelated
    (div_pos hpj (Nat.cast_pos.mpr Fintype.card_pos))
    (quadFormReal_pos_of_posDef (interferencePlusNoiseMatrix_posDef hκUE hκBS hσ hp h j) hv)
    hxj hN_lp hN_var hcorr hfin

/-- Exact Gaussian capacity equality for Lemma 1: when $x_j$ and the effective noise $N_j$ are
independent centered proper complex Gaussians with variances $p_j/M$ and
$\mathbf{v}^{\mathsf{H}}\mathbf{Q}_j\mathbf{v}$, the mutual information equals
$\log(1 + \gamma_j)$ with equality. -/
theorem lemma1_mutualInfoRV_eq_ofReal_log_gaussian {m k Ω : Type*} [Fintype m] [Fintype k]
    [Nonempty m] [DecidableEq m] [DecidableEq k] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {κUE κBS σSq : ℝ} (hκUE : 0 ≤ κUE) (hκBS : 0 ≤ κBS) (hσ : 0 < σSq)
    {p : k → ℝ} (hp : ∀ i, 0 ≤ p i) {j : k} (hpj : 0 < p j)
    (h : k → m → ℂ) {v : m → ℂ} (hv : v ≠ 0) {x δt : Ω → k → ℂ} {δr w : Ω → m → ℂ}
    (hxj : HasLaw (fun ω ↦ x ω j)
      (complexGaussian1D 0 (p j / (Fintype.card m : ℝ))) P)
    (hN : HasLaw (fun ω ↦ effectiveNoise h (x ω) (δt ω) (δr ω) (w ω) j v)
      (complexGaussian1D 0
        (quadFormReal (interferencePlusNoiseMatrix κUE κBS σSq p h j) v)) P)
    (hind : (fun ω ↦ x ω j) ⟂ᵢ[P]
      (fun ω ↦ effectiveNoise h (x ω) (δt ω) (δr ω) (w ω) j v)) :
    mutualInfoRV (fun ω ↦ x ω j)
      (fun ω ↦ combinerOutput v (uplinkReceivedSignal h (x ω) (δt ω) (δr ω) (w ω))) P =
      ENNReal.ofReal (Real.log (1 + instantaneousSINR κUE κBS σSq p h j v)) := by
  rw [show (fun ω ↦ combinerOutput v (uplinkReceivedSignal h (x ω) (δt ω) (δr ω) (w ω))) =
      fun ω ↦ (star v ⬝ᵥ h j) * x ω j + effectiveNoise h (x ω) (δt ω) (δr ω) (w ω) j v from
      funext fun ω ↦ lemma1_combinerOutput_decomp h (x ω) (δt ω) (δr ω) (w ω) j v,
    instantaneousSINR_eq_cgc_ratio]
  exact mutualInfoRV_complexGaussian_add_indep
    (div_pos hpj (Nat.cast_pos.mpr Fintype.card_pos))
    (quadFormReal_pos_of_posDef (interferencePlusNoiseMatrix_posDef hκUE hκBS hσ hp h j) hv)
    hxj hN hind

/-- Ergodic spectral efficiency lower bound in nats (Lemma 1 proof): averaging the fixed-channel
bound `lemma1_mutualInfoRV_ge_ofReal_log` over the channel fading measure $P_{\mathbf{H}}$ yields
$\mathbb{E}_{\mathbf{H}}[\log(1 + \gamma_j)] \le
\mathbb{E}_{\mathbf{H}}[I(x_j ; \mathbf{v}_j^{\mathsf{H}}\mathbf{y} \mid \mathbf{H})]$. -/
theorem lemma1_ergodic_spectral_efficiency_lower_bound {m k ΩH ΩS : Type*} [Fintype m] [Fintype k]
    [Nonempty m] [DecidableEq m] [DecidableEq k] [MeasurableSpace ΩH] [MeasurableSpace ΩS]
    {PH : Measure ΩH} (PS : ΩH → Measure ΩS) [∀ ω, IsProbabilityMeasure (PS ω)]
    {κUE κBS σSq : ℝ} (hκUE : 0 ≤ κUE) (hκBS : 0 ≤ κBS) (hσ : 0 < σSq)
    {p : k → ℝ} (hp : ∀ i, 0 ≤ p i) {j : k} (hpj : 0 < p j)
    (H : ΩH → k → m → ℂ) (v : ΩH → m → ℂ) (x δt : ΩH → ΩS → k → ℂ) (δr w : ΩH → ΩS → m → ℂ)
    (hv : ∀ᵐ ω ∂PH, v ω ≠ 0)
    (hxj : ∀ᵐ ω ∂PH, HasLaw (fun s ↦ x ω s j)
      (complexGaussian1D 0 (p j / (Fintype.card m : ℝ))) (PS ω))
    (hN_lp : ∀ᵐ ω ∂PH, MemLp (fun s ↦ effectiveNoise (H ω) (x ω s) (δt ω s)
      (δr ω s) (w ω s) j (v ω)) 2 (PS ω))
    (hN_var : ∀ᵐ ω ∂PH, ∫ s, ‖effectiveNoise (H ω) (x ω s) (δt ω s) (δr ω s) (w ω s) j (v ω)‖ ^ 2
      ∂(PS ω) ≤ quadFormReal (interferencePlusNoiseMatrix κUE κBS σSq p (H ω) j) (v ω))
    (hcorr : ∀ᵐ ω ∂PH, ∫ s, x ω s j *
      star (effectiveNoise (H ω) (x ω s) (δt ω s) (δr ω s) (w ω s) j (v ω)) ∂(PS ω) = 0) :
    ∫⁻ ω, ENNReal.ofReal (Real.log (1 + instantaneousSINR κUE κBS σSq p (H ω) j (v ω))) ∂PH ≤
      ∫⁻ ω, mutualInfoRV (fun s ↦ x ω s j)
        (fun s ↦ combinerOutput (v ω)
          (uplinkReceivedSignal (H ω) (x ω s) (δt ω s) (δr ω s) (w ω s))) (PS ω) ∂PH := by
  refine lintegral_mono_ae ?_
  filter_upwards [hv, hxj, hN_lp, hN_var, hcorr] with ω hωv hωx hωlp hωvar hωcorr
  exact lemma1_mutualInfoRV_ge_ofReal_log hκUE hκBS hσ hp hpj (H ω) hωv hωx hωlp hωvar hωcorr

/-- Base-2 (bits/s/Hz) Bochner-integral ergodic spectral efficiency lower bound (Lemma 1 proof):
$\mathbb{E}_{\mathbf{H}}[\log_2(1 + \gamma_j)] \le
\mathbb{E}_{\mathbf{H}}[\mathcal{I}(x_j ; \mathbf{v}_j^{\mathsf{H}}\mathbf{y})]$. -/
theorem lemma1_ergodic_spectral_efficiency_lower_bound_logb {m k ΩH ΩS : Type*}
    [Fintype m] [Fintype k] [Nonempty m] [DecidableEq m] [DecidableEq k]
    [MeasurableSpace ΩH] [MeasurableSpace ΩS]
    {PH : Measure ΩH} (PS : ΩH → Measure ΩS) [∀ ω, IsProbabilityMeasure (PS ω)]
    {κUE κBS σSq : ℝ} (hκUE : 0 ≤ κUE) (hκBS : 0 ≤ κBS) (hσ : 0 < σSq)
    {p : k → ℝ} (hp : ∀ i, 0 ≤ p i) {j : k} (hpj : 0 < p j)
    (H : ΩH → k → m → ℂ) (v : ΩH → m → ℂ) (x δt : ΩH → ΩS → k → ℂ) (δr w : ΩH → ΩS → m → ℂ)
    (hv : ∀ᵐ ω ∂PH, v ω ≠ 0)
    (hxj : ∀ᵐ ω ∂PH, HasLaw (fun s ↦ x ω s j)
      (complexGaussian1D 0 (p j / (Fintype.card m : ℝ))) (PS ω))
    (hN_lp : ∀ᵐ ω ∂PH, MemLp (fun s ↦ effectiveNoise (H ω) (x ω s) (δt ω s)
      (δr ω s) (w ω s) j (v ω)) 2 (PS ω))
    (hN_var : ∀ᵐ ω ∂PH, ∫ s, ‖effectiveNoise (H ω) (x ω s) (δt ω s) (δr ω s) (w ω s) j (v ω)‖ ^ 2
      ∂(PS ω) ≤ quadFormReal (interferencePlusNoiseMatrix κUE κBS σSq p (H ω) j) (v ω))
    (hcorr : ∀ᵐ ω ∂PH, ∫ s, x ω s j *
      star (effectiveNoise (H ω) (x ω s) (δt ω s) (δr ω s) (w ω s) j (v ω)) ∂(PS ω) = 0)
    (hfin : ∀ᵐ ω ∂PH, mutualInfoRV (fun s ↦ x ω s j)
      (fun s ↦ combinerOutput (v ω)
        (uplinkReceivedSignal (H ω) (x ω s) (δt ω s) (δr ω s) (w ω s))) (PS ω) ≠ ∞)
    (hint_lb : Integrable
      (fun ω ↦ Real.logb 2 (1 + instantaneousSINR κUE κBS σSq p (H ω) j (v ω))) PH)
    (hint_mi : Integrable (fun ω ↦ (mutualInfoRV (fun s ↦ x ω s j)
      (fun s ↦ combinerOutput (v ω)
        (uplinkReceivedSignal (H ω) (x ω s) (δt ω s) (δr ω s) (w ω s))) (PS ω)).toReal /
        Real.log 2) PH) :
    ∫ ω, Real.logb 2 (1 + instantaneousSINR κUE κBS σSq p (H ω) j (v ω)) ∂PH ≤
      ∫ ω, (mutualInfoRV (fun s ↦ x ω s j)
        (fun s ↦ combinerOutput (v ω)
          (uplinkReceivedSignal (H ω) (x ω s) (δt ω s) (δr ω s) (w ω s))) (PS ω)).toReal /
        Real.log 2 ∂PH := by
  refine integral_mono_ae hint_lb hint_mi ?_
  filter_upwards [hv, hxj, hN_lp, hN_var, hcorr, hfin] with ω hωv hωx hωlp hωvar hωcorr hωfin
  exact lemma1_logb_two_le_toReal_mutualInfoRV hκUE hκBS hσ hp hpj (H ω) hωv hωx hωlp hωvar
    hωcorr hωfin

/-! ## Section 3: Problem $(\mathcal{P}1)$ Formulation and Optimality Characterization -/

/-- Feasibility predicate for the max-min weighted SINR optimization problem $(\mathcal{P}1)$:
weighted sum-power budget $\frac{1}{M}\boldsymbol{\beta}^{\mathsf{T}}\mathbf{p} \le p_{\max}$,
strictly positive powers $p_k > 0$, unit Euclidean norm combiners $\|\mathbf{v}_k\|_2 = 1$, and
unit-modulus IRS phases $|\phi_i| = 1$. -/
def IsFeasibleP1 {m n k : Type*} [Fintype m] [Fintype k] (β : k → ℝ) (pmax : ℝ)
    (V : k → m → ℂ) (p : k → ℝ) (ϕ : n → ℂ) : Prop :=
  (1 / (Fintype.card m : ℝ)) * (∑ i : k, β i * p i) ≤ pmax ∧
    (∀ i : k, 0 < p i) ∧ (∀ i : k, ∑ a : m, ‖V i a‖ ^ 2 = 1) ∧ IsUnitModulusPhase ϕ

/-- Definitional unfolding of `IsFeasibleP1`. -/
theorem isFeasibleP1_def {m n k : Type*} [Fintype m] [Fintype k] (β : k → ℝ) (pmax : ℝ)
    (V : k → m → ℂ) (p : k → ℝ) (ϕ : n → ℂ) :
    IsFeasibleP1 β pmax V p ϕ =
      ((1 / (Fintype.card m : ℝ)) * (∑ i : k, β i * p i) ≤ pmax ∧
        (∀ i : k, 0 < p i) ∧ (∀ i : k, ∑ a : m, ‖V i a‖ ^ 2 = 1) ∧ IsUnitModulusPhase ϕ) := by
  rfl

/-- Equivalential characterization of `IsFeasibleP1`. -/
theorem isFeasibleP1_iff {m n k : Type*} [Fintype m] [Fintype k] (β : k → ℝ) (pmax : ℝ)
    (V : k → m → ℂ) (p : k → ℝ) (ϕ : n → ℂ) :
    IsFeasibleP1 β pmax V p ϕ ↔
      (1 / (Fintype.card m : ℝ)) * (∑ i : k, β i * p i) ≤ pmax ∧
        (∀ i : k, 0 < p i) ∧ (∀ i : k, ∑ a : m, ‖V i a‖ ^ 2 = 1) ∧ IsUnitModulusPhase ϕ := by
  rfl

/-- Scaling a strictly positive power vector by $c > 1$ strictly increases every user's
instantaneous SINR whenever $\sigma^2 > 0$ and $\mathbf{v}_j^{\mathsf{H}}\mathbf{h}_j \neq 0$. -/
private lemma instantaneousSINR_lt_scale {m k : Type*} [Fintype m] [Fintype k] [Nonempty m]
    [DecidableEq m] [DecidableEq k] {κUE κBS σSq : ℝ} (hκUE : 0 ≤ κUE) (hκBS : 0 ≤ κBS)
    (hσ : 0 < σSq) {p : k → ℝ} (hp : ∀ i, 0 < p i) (h : k → m → ℂ) (j : k) {v : m → ℂ}
    (hvh : star v ⬝ᵥ h j ≠ 0) {c : ℝ} (hc : 1 < c) :
    instantaneousSINR κUE κBS σSq p h j v <
      instantaneousSINR κUE κBS σSq (fun i ↦ c * p i) h j v := by
  have hv : v ≠ 0 := fun h0 ↦ hvh (by simp [h0])
  have hM_pos : (0 : ℝ) < (Fintype.card m : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hA_pos : 0 < (p j / (Fintype.card m : ℝ)) * ‖star v ⬝ᵥ h j‖ ^ 2 :=
    mul_pos (div_pos (hp j) hM_pos) (sq_pos_of_pos (norm_pos_iff.mpr hvh))
  have hN_pos : 0 < σSq * ∑ a : m, ‖v a‖ ^ 2 := by
    rw [← quadFormReal_one, ← quadFormReal_smul_real]
    exact quadFormReal_pos_of_posDef (Matrix.PosDef.one.smul (RCLike.ofReal_pos.mpr hσ)) hv
  set L : ℝ :=
    (∑ i ∈ Finset.univ.erase j, (p i / (Fintype.card m : ℝ)) * ‖star v ⬝ᵥ h i‖ ^ 2) +
      (∑ i : k, (κUE * (p i / (Fintype.card m : ℝ))) * ‖star v ⬝ᵥ h i‖ ^ 2) +
      (∑ i : k, (κBS * (p i / (Fintype.card m : ℝ))) * ∑ a : m, ‖h i a‖ ^ 2 * ‖v a‖ ^ 2)
  have hL_nonneg : 0 ≤ L := by
    have h1 : 0 ≤ ∑ i ∈ Finset.univ.erase j,
        (p i / (Fintype.card m : ℝ)) * ‖star v ⬝ᵥ h i‖ ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ by have := hp i; positivity
    have h2 : 0 ≤ ∑ i : k, (κUE * (p i / (Fintype.card m : ℝ))) * ‖star v ⬝ᵥ h i‖ ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ by have := hp i; positivity
    have h3 : 0 ≤ ∑ i : k, (κBS * (p i / (Fintype.card m : ℝ))) *
        ∑ a : m, ‖h i a‖ ^ 2 * ‖v a‖ ^ 2 :=
      Finset.sum_nonneg fun i _ ↦
        mul_nonneg (by have := hp i; positivity) (Finset.sum_nonneg fun a _ ↦ by positivity)
    linarith
  have hdenom_scale :
      quadFormReal (interferencePlusNoiseMatrix κUE κBS σSq (fun i ↦ c * p i) h j) v =
        c * L + σSq * ∑ a : m, ‖v a‖ ^ 2 := by
    rw [lemma1_interference_plus_noise_power_eq]
    have hmul : ∀ (s : Finset k) (f : k → ℝ),
        ∑ i ∈ s, c * f i = c * ∑ i ∈ s, f i := fun s f ↦ (Finset.mul_sum s f c).symm
    have h1 : ∑ i ∈ Finset.univ.erase j, (c * p i / (Fintype.card m : ℝ)) * ‖star v ⬝ᵥ h i‖ ^ 2 =
        c * ∑ i ∈ Finset.univ.erase j, (p i / (Fintype.card m : ℝ)) * ‖star v ⬝ᵥ h i‖ ^ 2 := by
      rw [← hmul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 : ∑ i : k, (κUE * (c * p i / (Fintype.card m : ℝ))) * ‖star v ⬝ᵥ h i‖ ^ 2 =
        c * ∑ i : k, (κUE * (p i / (Fintype.card m : ℝ))) * ‖star v ⬝ᵥ h i‖ ^ 2 := by
      rw [← hmul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h3 : ∑ i : k, (κBS * (c * p i / (Fintype.card m : ℝ))) *
          ∑ a : m, ‖h i a‖ ^ 2 * ‖v a‖ ^ 2 =
        c * ∑ i : k, (κBS * (p i / (Fintype.card m : ℝ))) *
          ∑ a : m, ‖h i a‖ ^ 2 * ‖v a‖ ^ 2 := by
      rw [← hmul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1, h2, h3]; dsimp only [L]; ring
  have hdenom : quadFormReal (interferencePlusNoiseMatrix κUE κBS σSq p h j) v =
      L + σSq * ∑ a : m, ‖v a‖ ^ 2 :=
    lemma1_interference_plus_noise_power_eq κUE κBS σSq p h j v
  rw [instantaneousSINR_def, instantaneousSINR_def, quadFormReal_outerSelf,
    hdenom, hdenom_scale, div_lt_div_iff₀ (by linarith) (by nlinarith)]
  have hnum : (c * p j / (Fintype.card m : ℝ)) * ‖star v ⬝ᵥ h j‖ ^ 2 =
      c * ((p j / (Fintype.card m : ℝ)) * ‖star v ⬝ᵥ h j‖ ^ 2) := by ring
  rw [hnum]; nlinarith [mul_pos hA_pos hN_pos]

/-- Monotonicity of the interference-plus-noise quadratic form in the power vector. -/
private lemma quadFormReal_interferencePlusNoiseMatrix_mono {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq m] [DecidableEq k] {κUE κBS : ℝ} (σSq : ℝ) (hκUE : 0 ≤ κUE) (hκBS : 0 ≤ κBS)
    {p q : k → ℝ} (hle : ∀ i, q i ≤ p i) (h : k → m → ℂ) (j : k) (v : m → ℂ) :
    quadFormReal (interferencePlusNoiseMatrix κUE κBS σSq q h j) v ≤
      quadFormReal (interferencePlusNoiseMatrix κUE κBS σSq p h j) v := by
  rw [lemma1_interference_plus_noise_power_eq, lemma1_interference_plus_noise_power_eq]
  have hdiv : ∀ i, q i / (Fintype.card m : ℝ) ≤ p i / (Fintype.card m : ℝ) := fun i ↦
    div_le_div_of_nonneg_right (hle i) (Nat.cast_nonneg _)
  have h1 := Finset.sum_le_sum (s := Finset.univ.erase j) fun i _ ↦
    mul_le_mul_of_nonneg_right (hdiv i) (sq_nonneg ‖star v ⬝ᵥ h i‖)
  have h2 := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hdiv i) hκUE) (sq_nonneg ‖star v ⬝ᵥ h i‖)
  have h3 : ∑ i : k, (κBS * (q i / (Fintype.card m : ℝ))) * ∑ a : m, ‖h i a‖ ^ 2 * ‖v a‖ ^ 2 ≤
      ∑ i : k, (κBS * (p i / (Fintype.card m : ℝ))) * ∑ a : m, ‖h i a‖ ^ 2 * ‖v a‖ ^ 2 :=
    Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hdiv i) hκBS)
        (Finset.sum_nonneg fun a _ ↦ by positivity)
  linarith

/-- Optimality characterization for the power allocation subproblem of $(\mathcal{P}1)$
(Section III-A, Eqs. (9)–(12)): for fixed receive combiners
$\mathbf{V}$ and channels $\mathbf{h}$ with non-vanishing desired couplings
$\mathbf{v}_i^{\mathsf{H}}\mathbf{h}_i \neq 0$, any feasible power allocation $\mathbf{p}^{\star}$
maximizing $\min_i \gamma_i/\eta_i$ must
(1) saturate the weighted sum-power constraint
$\frac{1}{M}\sum_i \beta_i p_i^{\star} = p_{\max}$, and
(2) equalize all users' weighted SINRs: $\gamma_i/\eta_i = \gamma_j/\eta_j$ for all $i, j$. -/
theorem problemP1_optimal_power_equalizes_weightedSINR {m k : Type*} [Fintype m] [Fintype k]
    [Nonempty m] [Nonempty k] [DecidableEq m] [DecidableEq k]
    {κUE κBS σSq pmax : ℝ} (hκUE : 0 ≤ κUE) (hκBS : 0 ≤ κBS) (hσ : 0 < σSq)
    {η β : k → ℝ} (hη : ∀ i, 0 < η i) (hβ : ∀ i, 0 < β i)
    (h : k → m → ℂ) (V : k → m → ℂ) (hVh : ∀ i, star (V i) ⬝ᵥ h i ≠ 0)
    {pstar : k → ℝ} (hpstar_pos : ∀ i, 0 < pstar i)
    (hpstar_bud : (1 / (Fintype.card m : ℝ)) * (∑ i : k, β i * pstar i) ≤ pmax)
    (hopt : ∀ p : k → ℝ, (∀ i, 0 < p i) →
      (1 / (Fintype.card m : ℝ)) * (∑ i : k, β i * p i) ≤ pmax →
      minWeightedSINR η (fun l ↦ instantaneousSINR κUE κBS σSq p h l (V l)) ≤
        minWeightedSINR η (fun l ↦ instantaneousSINR κUE κBS σSq pstar h l (V l))) :
    (1 / (Fintype.card m : ℝ)) * (∑ i : k, β i * pstar i) = pmax ∧
      ∀ i j : k,
        weightedSINR η (fun l ↦ instantaneousSINR κUE κBS σSq pstar h l (V l)) i =
          weightedSINR η (fun l ↦ instantaneousSINR κUE κBS σSq pstar h l (V l)) j := by
  have hM_pos : (0 : ℝ) < (Fintype.card m : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hV_ne : ∀ i, V i ≠ 0 := fun i h0 ↦ hVh i (by simp [h0])
  set τ : ℝ := minWeightedSINR η (fun l ↦ instantaneousSINR κUE κBS σSq pstar h l (V l))
  have hτ_le : ∀ l : k, τ ≤
      weightedSINR η (fun r ↦ instantaneousSINR κUE κBS σSq pstar h r (V r)) l := fun l ↦ by
    dsimp only [τ]; rw [minWeightedSINR_def]; exact Finset.inf'_le _ (Finset.mem_univ l)
  have hstrict_bud : ∀ (q : k → ℝ), (∀ i, 0 < q i) →
      (1 / (Fintype.card m : ℝ)) * (∑ i : k, β i * q i) < pmax →
      (∀ l, τ ≤ weightedSINR η (fun r ↦ instantaneousSINR κUE κBS σSq q h r (V r)) l) →
      False := by
    intro q hq_pos hSq_lt hq_w_ge
    set Sq : ℝ := (1 / (Fintype.card m : ℝ)) * (∑ i : k, β i * q i)
    have hSq_pos : 0 < Sq := mul_pos (one_div_pos.mpr hM_pos)
      (Finset.sum_pos (fun i _ ↦ mul_pos (hβ i) (hq_pos i)) Finset.univ_nonempty)
    set c : ℝ := pmax / Sq
    have hc : 1 < c := (one_lt_div hSq_pos).mpr hSq_lt
    let p' : k → ℝ := fun i ↦ c * q i
    have hp'_bud : (1 / (Fintype.card m : ℝ)) * (∑ i : k, β i * p' i) ≤ pmax := by
      have heq : (1 / (Fintype.card m : ℝ)) * (∑ i : k, β i * p' i) = c * Sq := by
        simp only [p', Sq]
        have hsum : ∑ i : k, β i * (c * q i) = c * ∑ i : k, β i * q i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsum]; ring
      rw [heq, div_mul_cancel₀ pmax hSq_pos.ne']
    have hlt_min : τ < minWeightedSINR η (fun l ↦ instantaneousSINR κUE κBS σSq p' h l (V l)) := by
      rw [minWeightedSINR_def, Finset.lt_inf'_iff]
      intro l _
      refine (hq_w_ge l).trans_lt ?_
      rw [weightedSINR_def, weightedSINR_def]
      exact div_lt_div_of_pos_right
        (instantaneousSINR_lt_scale hκUE hκBS hσ hq_pos h l (hVh l) hc) (hη l)
    exact not_lt_of_ge (hopt p' (fun i ↦ mul_pos (by linarith) (hq_pos i)) hp'_bud) hlt_min
  refine ⟨le_antisymm hpstar_bud (le_of_not_gt fun hlt ↦
    hstrict_bud pstar hpstar_pos hlt hτ_le), ?_⟩
  have hτ_nonneg : 0 ≤ τ := by
    dsimp only [τ]; rw [minWeightedSINR_def, Finset.le_inf'_iff]
    intro l _
    rw [weightedSINR_def, instantaneousSINR_def, quadFormReal_outerSelf]
    have hd := quadFormReal_pos_of_posDef
      (interferencePlusNoiseMatrix_posDef hκUE hκBS hσ (fun i ↦ (hpstar_pos i).le) h l) (hV_ne l)
    have hpl := hpstar_pos l
    exact div_nonneg (div_nonneg (by positivity) hd.le) (hη l).le
  have hall_eq : ∀ i : k,
      weightedSINR η (fun l ↦ instantaneousSINR κUE κBS σSq pstar h l (V l)) i = τ := by
    intro i₀
    refine le_antisymm (le_of_not_gt fun hgt ↦ ?_) (hτ_le i₀)
    set w0 : ℝ := weightedSINR η (fun l ↦ instantaneousSINR κUE κBS σSq pstar h l (V l)) i₀
    have hw0_pos : 0 < w0 := lt_of_le_of_lt hτ_nonneg hgt
    set t : ℝ := (τ + w0) / (2 * w0)
    have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
    have ht_lt : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    let q : k → ℝ := Function.update pstar i₀ (t * pstar i₀)
    have hq_pos : ∀ i, 0 < q i := fun i ↦ by
      by_cases hi : i = i₀
      · subst hi; simpa [q] using mul_pos ht_pos (hpstar_pos i)
      · simp [q, hi, hpstar_pos i]
    have hq_le : ∀ i, q i ≤ pstar i := fun i ↦ by
      by_cases hi : i = i₀
      · subst hi; simp only [q, Function.update_self]; nlinarith [hpstar_pos i]
      · simp [q, hi]
    have hq_w_ge : ∀ l : k, τ ≤
        weightedSINR η (fun r ↦ instantaneousSINR κUE κBS σSq q h r (V r)) l := fun l ↦ by
      have hdq := quadFormReal_pos_of_posDef
        (interferencePlusNoiseMatrix_posDef hκUE hκBS hσ (fun i ↦ (hq_pos i).le) h l) (hV_ne l)
      have hd_le := quadFormReal_interferencePlusNoiseMatrix_mono σSq hκUE hκBS hq_le h l (V l)
      have hpl := hpstar_pos l
      by_cases hl : l = i₀
      · subst hl
        have hγ_ge : t * instantaneousSINR κUE κBS σSq pstar h l (V l) ≤
            instantaneousSINR κUE κBS σSq q h l (V l) := by
          rw [instantaneousSINR_def, instantaneousSINR_def, quadFormReal_outerSelf,
            show q l = t * pstar l by simp [q], mul_div_assoc',
            show t * ((pstar l / (Fintype.card m : ℝ)) * ‖star (V l) ⬝ᵥ h l‖ ^ 2) =
              (t * pstar l / (Fintype.card m : ℝ)) * ‖star (V l) ⬝ᵥ h l‖ ^ 2 by ring]
          exact div_le_div_of_nonneg_left (by positivity) hdq hd_le
        have htw : τ ≤ t * w0 := by
          have heq : t * w0 = (τ + w0) / 2 := by dsimp only [t]; field_simp [hw0_pos.ne']
          linarith
        refine htw.trans ?_
        rw [weightedSINR_def, show t * w0 =
            (t * instantaneousSINR κUE κBS σSq pstar h l (V l)) / η l by
          dsimp only [w0]; rw [weightedSINR_def, mul_div_assoc]]
        exact div_le_div_of_nonneg_right hγ_ge (hη l).le
      · have hγ_ge : instantaneousSINR κUE κBS σSq pstar h l (V l) ≤
            instantaneousSINR κUE κBS σSq q h l (V l) := by
          rw [instantaneousSINR_def, instantaneousSINR_def, quadFormReal_outerSelf,
            show q l = pstar l by simp [q, hl]]
          exact div_le_div_of_nonneg_left (by positivity) hdq hd_le
        refine (hτ_le l).trans ?_
        rw [weightedSINR_def, weightedSINR_def]
        exact div_le_div_of_nonneg_right hγ_ge (hη l).le
    have hSq_lt : (1 / (Fintype.card m : ℝ)) * (∑ i : k, β i * q i) < pmax := by
      have hsum_lt : ∑ i : k, β i * q i < ∑ i : k, β i * pstar i :=
        Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hq_le i) (hβ i).le)
          ⟨i₀, Finset.mem_univ i₀, by
            simp only [q, Function.update_self]
            exact mul_lt_mul_of_pos_left (by nlinarith [hpstar_pos i₀]) (hβ i₀)⟩
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hsum_lt (one_div_pos.mpr hM_pos)) hpstar_bud
    exact hstrict_bud q hq_pos hSq_lt hq_w_ge
  exact fun i j ↦ by rw [hall_eq i, hall_eq j]

/-- Direct corollary of `problemP1_optimal_power_equalizes_weightedSINR` phrased on `IsFeasibleP1`:
any feasible triple $(\mathbf{V}, \mathbf{p}^{\star}, \boldsymbol{\phi})$ whose power vector
maximizes $\min_i \gamma_i/\eta_i$ over all feasible power allocations saturates the weighted
sum-power constraint and equalizes all weighted SINRs. -/
theorem problemP1_feasible_optimal_power_equalizes_weightedSINR {m n k : Type*}
    [Fintype m] [Fintype k] [Nonempty m] [Nonempty k] [DecidableEq m] [DecidableEq k]
    {κUE κBS σSq pmax : ℝ} (hκUE : 0 ≤ κUE) (hκBS : 0 ≤ κBS) (hσ : 0 < σSq)
    {η β : k → ℝ} (hη : ∀ i, 0 < η i) (hβ : ∀ i, 0 < β i)
    (h : k → m → ℂ) (V : k → m → ℂ) (ϕ : n → ℂ) (hVh : ∀ i, star (V i) ⬝ᵥ h i ≠ 0)
    {pstar : k → ℝ} (hfeas : IsFeasibleP1 β pmax V pstar ϕ)
    (hopt : ∀ p : k → ℝ, IsFeasibleP1 β pmax V p ϕ →
      minWeightedSINR η (fun l ↦ instantaneousSINR κUE κBS σSq p h l (V l)) ≤
        minWeightedSINR η (fun l ↦ instantaneousSINR κUE κBS σSq pstar h l (V l))) :
    (1 / (Fintype.card m : ℝ)) * (∑ i : k, β i * pstar i) = pmax ∧
      ∀ i j : k,
        weightedSINR η (fun l ↦ instantaneousSINR κUE κBS σSq pstar h l (V l)) i =
          weightedSINR η (fun l ↦ instantaneousSINR κUE κBS σSq pstar h l (V l)) j :=
  problemP1_optimal_power_equalizes_weightedSINR hκUE hκBS hσ hη hβ h V hVh
    (isFeasibleP1_iff _ _ _ _ _ |>.mp hfeas).2.1 (isFeasibleP1_iff _ _ _ _ _ |>.mp hfeas).1
    fun p hp_pos hp_bud ↦ hopt p ((isFeasibleP1_iff _ _ _ _ _).mpr
      ⟨hp_bud, hp_pos, (isFeasibleP1_iff _ _ _ _ _ |>.mp hfeas).2.2.1,
        (isFeasibleP1_iff _ _ _ _ _ |>.mp hfeas).2.2.2⟩)

end Papers.arxiv_2107_02626
