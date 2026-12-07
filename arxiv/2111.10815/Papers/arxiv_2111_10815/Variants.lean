module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Baccelli, B. Liu, L. Decreusefond, R.
   Song, "A User Centric Blockage Model for Wireless Networks", arXiv:2111.10815 (v2),
   https://arxiv.org/abs/2111.10815. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_10815.Defs
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.Probability.PointProcess.Poisson.Laplace

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.PointProcess.Poisson.Construction
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization

/-!
# Variants of the Basic Cascade Blockage Model

Formalizes Section IV of Baccelli–Liu–Decreusefond–Song (`arXiv:2111.10815v2`,
`cas_model_final_V6.tex` lines 476–613): less correlated cascade
and Lemma 1 (IV.A), periodic cascade (IV.B), and independent blockage shot-noise model (IV.C).

## Main declarations

- `Papers.arxiv_2111_10815.lessCorrelatedBoxArea`,
  `Papers.arxiv_2111_10815.lessCorrelatedFiniteTotalLaplace`,
  `Papers.arxiv_2111_10815.lessCorrelatedTotalLaplace`,
  `Papers.arxiv_2111_10815.cascadeIter_half_sq_le`,
  `Papers.arxiv_2111_10815.lemma1_finite_stage`,
  `Papers.arxiv_2111_10815.lessCorrelatedFiniteTotalLaplace_le`,
  `Papers.arxiv_2111_10815.lemma1_finite_coverage`,
  `Papers.arxiv_2111_10815.lessCorrelatedFiniteTotalLaplace_lt`,
  `Papers.arxiv_2111_10815.lemma1_infinite_stage`,
  `Papers.arxiv_2111_10815.lessCorrelatedTotalLaplace_le`,
  `Papers.arxiv_2111_10815.lemma1_coverage`: quarter-plane less correlated cascade model and
  Lemma 1 dominance (Section IV.A, Eqs. (9)–(10)).
- `Papers.arxiv_2111_10815.periodicStepOp`, `Papers.arxiv_2111_10815.periodicCascadeIter`,
  `Papers.arxiv_2111_10815.periodicFiniteLaplace`,
  `Papers.arxiv_2111_10815.periodic_stochastic_step`,
  `Papers.arxiv_2111_10815.periodicFiniteLaplace_le_basic`,
  `Papers.arxiv_2111_10815.periodicFiniteCoverage_le_basic`,
  `Papers.arxiv_2111_10815.periodicFiniteLaplace_lt_basic`: finite-stage periodic cascade model
  and comparison with the `p = 1/2` basic cascade (Section IV.B, Eq. (11)).
- `Papers.arxiv_2111_10815.shellObstacleCount`, `Papers.arxiv_2111_10815.indepBlockageProb`,
  `Papers.arxiv_2111_10815.indepRadialMarkLaplace`,
  `Papers.arxiv_2111_10815.penetration_loss_prob_eq`,
  `Papers.arxiv_2111_10815.indepModelLaplace`,
  `Papers.arxiv_2111_10815.indep_marked_shotNoise_laplaceFunctional`,
  `Papers.arxiv_2111_10815.indep_ground_laplaceFunctional`,
  `Papers.arxiv_2111_10815.exists_indepMarkedPoissonRandomMeasure`: independent blockage model
  and Poisson shot-noise Laplace functional (Section IV.C, Eqs. (12)–(14)).

## Source correspondence

- `cas_model_final_V6.tex`:
  - Section IV.A, Lemma 1, Eqs. (9)–(10) (lines 476–542): `lessCorrelatedBoxArea`,
    `lessCorrelatedFiniteTotalLaplace`, `lessCorrelatedTotalLaplace`,
    `lessCorrelatedFiniteLaplace_step`, `boxLaplace_half_sq`,
    `lessCorrelatedQuarterPlane_laplace_eq`, `cascadeIter_half_sq_le`, `lemma1_finite_stage`,
    `lessCorrelatedFiniteTotalLaplace_le`, `lemma1_finite_coverage`,
    `lessCorrelatedFiniteTotalLaplace_lt`, `lemma1_infinite_stage`,
    `lessCorrelatedTotalLaplace_le`, `lemma1_coverage`.
  - Section IV.B, Eq. (11) (lines 559–574): `periodicStepOp`, `periodicCascadeIter`,
    `periodicFiniteLaplace`, `periodicFiniteLaplace_step`, `periodic_stochastic_step`,
    `periodicCascadeIter_le_cascadeIter`, `periodicFiniteLaplace_le_basic`,
    `periodicFiniteCoverage_le_basic`, `periodicFiniteLaplace_lt_basic`.
  - Section IV.C, Eqs. (12)–(14) (lines 577–613): `shellObstacleCount`, `indepBlockageProb`,
    `sum_indepBlockageProb`, `binomial_real_singleton_eq_indepBlockageProb`,
    `indepRadialMarkLaplace`, `integral_binomial_rayleigh`, `penetration_loss_prob_eq`,
    `integrableOn_indepRadialIntegrand`, `integral_indepRadial_polarCoord`,
    `integrable_indepSpatialIntegrand`, `indepModelLaplace`, `indepMarkKernel`,
    `indep_ground_isPoissonRandomMeasure`, `indep_marked_shotNoise_laplaceFunctional`,
    `indep_ground_laplaceFunctional`, `exists_indepMarkedPoissonRandomMeasure`.
-/

public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter TauCeti.Probability
open scoped ENNReal NNReal Topology
namespace Papers.arxiv_2111_10815

/-! ### Section IV.A: Less Correlated Cascade Model -/

/-- Box area `\tilde{V} = V / 2` in the quarter-plane less correlated cascade model. -/
def lessCorrelatedBoxArea (V : ℝ) : ℝ := V / 2
theorem lessCorrelatedBoxArea_def (V : ℝ) : lessCorrelatedBoxArea V = V / 2 := by rfl
theorem lessCorrelatedBoxArea_nonneg {V : ℝ} (hV : 0 ≤ V) : 0 ≤ lessCorrelatedBoxArea V := by
  rw [lessCorrelatedBoxArea_def]; linarith
theorem lessCorrelatedBoxArea_pos {V : ℝ} (hV : 0 < V) : 0 < lessCorrelatedBoxArea V := by
  rw [lessCorrelatedBoxArea_def]; linarith
/-- Finite-stage (`N`) full-plane total interference Laplace transform `ℒ_{\tilde I_1}(s)^4`. -/
def lessCorrelatedFiniteTotalLaplace (p K lam V : ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  (finiteCascadeLaplace p K lam (V / 2) N 1 s) ^ 4
theorem lessCorrelatedFiniteTotalLaplace_def (p K lam V : ℝ) (N : ℕ) (s : ℝ) :
    lessCorrelatedFiniteTotalLaplace p K lam V N s =
      (finiteCascadeLaplace p K lam (V / 2) N 1 s) ^ 4 := by rfl
/-- Infinite-stage full-plane total interference Laplace transform `ℒ_{J,lc}(s)`. -/
def lessCorrelatedTotalLaplace (p K lam V s : ℝ) : ℝ := (cascadeLimit p K lam (V / 2) s) ^ 4
theorem lessCorrelatedTotalLaplace_def (p K lam V s : ℝ) :
    lessCorrelatedTotalLaplace p K lam V s = (cascadeLimit p K lam (V / 2) s) ^ 4 := by rfl
/-- Backward recursion for finite-stage less correlated Laplace transforms (Eq. (10)). -/
theorem lessCorrelatedFiniteLaplace_step (p K lam V : ℝ) {N n : ℕ} (hn : n < N) (s : ℝ) :
    finiteCascadeLaplace p K lam (V / 2) N n s =
      cascadeStepOp p K lam (V / 2) (finiteCascadeLaplace p K lam (V / 2) N (n + 1)) s :=
  finiteCascadeLaplace_step p K lam (V / 2) hn s
/-- Squaring the half-area box Laplace transform yields the full-area box Laplace transform. -/
theorem boxLaplace_half_sq (lam V s : ℝ) : (boxLaplace lam (V / 2) s) ^ 2 = boxLaplace lam V s := by
  rw [sq, boxLaplace_mul_add_area, add_halves]
/-- Base identity at the outermost stage `N`: `ℒ_{\tilde I_N}(s)^2 = ℒ_{I_N}(s)`. -/
theorem lessCorrelatedFiniteLaplace_self_sq (p K lam V : ℝ) (N : ℕ) (s : ℝ) :
    (finiteCascadeLaplace p K lam (V / 2) N N s) ^ 2 = finiteCascadeLaplace p K lam V N N s := by
  rw [finiteCascadeLaplace_self, finiteCascadeLaplace_self, boxLaplace_half_sq]
/-- Combining four i.i.d. quarter-plane interferences gives expectation `(L s)^4`. -/
theorem lessCorrelatedQuarterPlane_laplace_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {I_q : Fin 4 → Ω → ℝ} (h_ind : iIndepFun I_q μ)
    (h_meas : ∀ i, Measurable (I_q i)) {s : ℝ} (hs : 0 ≤ s) (h_nn : ∀ i, 0 ≤ᵐ[μ] I_q i)
    {L : ℝ → ℝ} (hL : ∀ i, ∫ ω, Real.exp (-s * I_q i ω) ∂μ = L s) :
    Integrable (fun ω ↦ Real.exp (-s * ∑ i : Fin 4, I_q i ω)) μ ∧
      ∫ ω, Real.exp (-s * ∑ i : Fin 4, I_q i ω) ∂μ = (L s) ^ 4 := by
  refine ⟨Integrable.of_bound ((by fun_prop : Measurable fun ω ↦
      Real.exp (-s * ∑ i : Fin 4, I_q i ω)).aestronglyMeasurable) 1 ?_, ?_⟩
  · filter_upwards [ae_all_iff.mpr h_nn] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hω i]
  · rw [show (fun ω ↦ Real.exp (-s * ∑ i : Fin 4, I_q i ω)) =
        fun ω ↦ ∏ i : Fin 4, Real.exp (-s * I_q i ω) by ext ω; rw [Finset.mul_sum, Real.exp_sum],
      h_ind.integral_fun_prod_comp (fun i ↦ (h_meas i).aemeasurable)
        (fun _ ↦ (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-s * x)).aestronglyMeasurable)]
    simp_rw [hL, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
private lemma weighted_sq_gap (p a b : ℝ) :
    p * a ^ 2 + (1 - p) * b ^ 2 - (p * a + (1 - p) * b) ^ 2 = p * (1 - p) * (a - b) ^ 2 := by ring
private lemma sq_convex_step {p a b a' b' : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ha' : a ^ 2 ≤ a') (hb' : b ^ 2 ≤ b') :
    (p * a ^ 2 + (1 - p) * b ^ 2) ^ 2 ≤ p * a' ^ 2 + (1 - p) * b' ^ 2 := by
  have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ p * a ^ 2 + (1 - p) * b ^ 2)
    (show p * a ^ 2 + (1 - p) * b ^ 2 ≤ p * a' + (1 - p) * b' by nlinarith) 2
  linarith [weighted_sq_gap p a' b',
    mul_nonneg (mul_nonneg hp0 (sub_nonneg.mpr hp1)) (sq_nonneg (a' - b'))]
private lemma mix_sq_le {p a₁ a₂ b₁ b₂ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ha0 : 0 ≤ a₁) (ha : a₁ ≤ a₂) (hb0 : 0 ≤ b₁) (hb : b₁ ≤ b₂) :
    p * a₁ ^ 2 + (1 - p) * b₁ ^ 2 ≤ p * a₂ ^ 2 + (1 - p) * b₂ ^ 2 := by
  nlinarith [sub_nonneg.mpr hp1, sq_le_sq' (by linarith) ha, sq_le_sq' (by linarith) hb]
private lemma boxLaplace_strictAntiOn {lam V : ℝ} (hlam : 0 < lam) (hV : 0 < V) :
    StrictAntiOn (boxLaplace lam V) (Ici 0) := fun s₁ hs₁ s₂ _ hlt ↦ by
  rw [boxLaplace_def, boxLaplace_def, Real.exp_lt_exp, rayleighLaplace_def, rayleighLaplace_def]
  have hs₁_nn : 0 ≤ s₁ := hs₁
  nlinarith [one_div_lt_one_div_of_lt (by linarith : 0 < 1 + s₁) (by linarith : 1 + s₁ < 1 + s₂),
    mul_pos hlam hV]
private lemma cascadeIter_pos (p K lam V : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (m : ℕ) (s : ℝ), 0 < cascadeIter p K lam V m s
  | 0, s => by rw [cascadeIter_zero]; exact boxLaplace_pos lam V s
  | m + 1, s => by
    rw [cascadeIter_succ, cascadeStepOp_def]; rcases eq_or_lt_of_le hp0 with rfl | hp_pos
    · simp only [zero_mul, zero_add, sub_zero, one_mul]
      exact mul_pos (sq_pos_of_pos (cascadeIter_pos 0 K lam V le_rfl hp1 m s))
        (boxLaplace_pos lam V s)
    · exact mul_pos (add_pos_of_pos_of_nonneg (mul_pos hp_pos
        (sq_pos_of_pos (cascadeIter_pos p K lam V hp0 hp1 m (K * s))))
        (mul_nonneg (sub_nonneg.mpr hp1) (sq_nonneg _))) (boxLaplace_pos lam V s)
private lemma cascadeIter_strictAntiOn (p K lam V : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hK : 0 ≤ K) (hlam : 0 < lam) (hV : 0 < V) :
    ∀ (m : ℕ), StrictAntiOn (cascadeIter p K lam V m) (Ici 0)
  | 0 => fun s₁ hs₁ s₂ hs₂ hlt ↦ by
    rw [cascadeIter_zero, cascadeIter_zero]; exact boxLaplace_strictAntiOn hlam hV hs₁ hs₂ hlt
  | m + 1 => fun s₁ hs₁ s₂ hs₂ hlt ↦ by
    have ih := cascadeIter_strictAntiOn p K lam V hp0 hp1 hK hlam hV m
    have h1_le : cascadeIter p K lam V m (K * s₂) ≤ cascadeIter p K lam V m (K * s₁) := by
      rcases eq_or_lt_of_le (mul_le_mul_of_nonneg_left hlt.le hK) with heq | hK_lt
      · rw [heq]
      · exact (ih (mul_nonneg hK hs₁) (mul_nonneg hK hs₂) hK_lt).le
    have hmix_le := mix_sq_le hp0 hp1 (cascadeIter_pos p K lam V hp0 hp1 m (K * s₂)).le h1_le
      (cascadeIter_pos p K lam V hp0 hp1 m s₂).le (ih hs₁ hs₂ hlt).le
    have hmix_pos : 0 < p * (cascadeIter p K lam V m (K * s₂)) ^ 2 +
        (1 - p) * (cascadeIter p K lam V m s₂) ^ 2 := by
      rcases eq_or_lt_of_le hp0 with rfl | hp_pos
      · simp only [zero_mul, zero_add, sub_zero, one_mul]
        exact sq_pos_of_pos (cascadeIter_pos 0 K lam V le_rfl hp1 m s₂)
      · exact add_pos_of_pos_of_nonneg (mul_pos hp_pos
          (sq_pos_of_pos (cascadeIter_pos p K lam V hp0 hp1 m (K * s₂))))
          (mul_nonneg (sub_nonneg.mpr hp1) (sq_nonneg _))
    rw [cascadeIter_succ, cascadeStepOp_def, cascadeIter_succ, cascadeStepOp_def]
    exact mul_lt_mul' hmix_le (boxLaplace_strictAntiOn hlam hV hs₁ hs₂ hlt)
      (boxLaplace_pos lam V s₂).le (lt_of_lt_of_le hmix_pos hmix_le)
private lemma tendsto_cascadeIter (p K lam V : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hK : 0 ≤ K)
    (hlam : 0 ≤ lam) (hV : 0 ≤ V) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun m ↦ cascadeIter p K lam V m s) atTop (𝓝 (cascadeLimit p K lam V s)) := by
  have hant : ∀ m : ℕ, ∀ {t : ℝ}, 0 ≤ t →
      cascadeIter p K lam V (m + 1) t ≤ cascadeIter p K lam V m t := by
    intro m; induction m with
    | zero =>
      intro t ht; rw [cascadeIter_succ, cascadeStepOp_def]; simp only [cascadeIter_zero]
      exact mul_le_of_le_one_left (boxLaplace_pos lam V t).le ((mix_sq_le hp0 hp1
        (boxLaplace_pos lam V _).le (boxLaplace_le_one hlam hV (mul_nonneg hK ht))
        (boxLaplace_pos lam V _).le (boxLaplace_le_one hlam hV ht)).trans_eq (by ring))
    | succ m ih =>
      intro t ht; rw [cascadeIter_succ, cascadeIter_succ, cascadeStepOp_def, cascadeStepOp_def]
      exact mul_le_mul_of_nonneg_right (mix_sq_le hp0 hp1
        (cascadeIter_pos p K lam V hp0 hp1 (m + 1) (K * t)).le (ih (mul_nonneg hK ht))
        (cascadeIter_pos p K lam V hp0 hp1 (m + 1) t).le (ih ht)) (boxLaplace_pos lam V t).le
  rw [cascadeLimit_def]; exact tendsto_atTop_ciInf (antitone_nat_of_succ_le fun m ↦ hant m hs)
    ⟨0, fun _ ⟨m, hm⟩ ↦ hm ▸ (cascadeIter_pos p K lam V hp0 hp1 m s).le⟩
/-- General iterate inequality: `Q_{V/2}^{(m)}(s)^2 ≤ Q_V^{(m)}(s)` for all `m : ℕ`, `s ≥ 0`. -/
theorem cascadeIter_half_sq_le (p K lam V : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hK : 0 ≤ K) :
    ∀ (m : ℕ) {s : ℝ}, 0 ≤ s → (cascadeIter p K lam (V / 2) m s) ^ 2 ≤ cascadeIter p K lam V m s
  | 0, _, _ => by rw [cascadeIter_zero, cascadeIter_zero, boxLaplace_half_sq]
  | m + 1, s, hs => by
    rw [cascadeIter_succ, cascadeStepOp_def, cascadeIter_succ, cascadeStepOp_def,
      mul_pow, boxLaplace_half_sq]
    exact mul_le_mul_of_nonneg_right (sq_convex_step hp0 hp1
      (cascadeIter_half_sq_le p K lam V hp0 hp1 hK m (mul_nonneg hK hs))
      (cascadeIter_half_sq_le p K lam V hp0 hp1 hK m hs)) (boxLaplace_pos lam V s).le
/-- Finite-stage Lemma 1 at stage `n`: `ℒ_{\tilde I_n}^{(N)}(s)^2 ≤ ℒ_{I_n}^{(N)}(s)`. -/
theorem lemma1_finite_stage (p K lam V : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hK : 0 ≤ K)
    (N n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (finiteCascadeLaplace p K lam (V / 2) N n s) ^ 2 ≤ finiteCascadeLaplace p K lam V N n s := by
  rw [finiteCascadeLaplace_def, finiteCascadeLaplace_def]
  exact cascadeIter_half_sq_le p K lam V hp0 hp1 hK (N - n) hs
/-- Finite-stage full-plane Laplace transform comparison: `ℒ_{J,lc}^{(N)}(s) ≤ ℒ_J^{(N)}(s)`. -/
theorem lessCorrelatedFiniteTotalLaplace_le {p K lam V : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hK : 0 ≤ K) (N : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    lessCorrelatedFiniteTotalLaplace p K lam V N s ≤
      (finiteCascadeLaplace p K lam V N 1 s) ^ 2 := by
  rw [lessCorrelatedFiniteTotalLaplace_def]
  have hsq := pow_le_pow_left₀ (sq_nonneg _) (lemma1_finite_stage p K lam V hp0 hp1 hK N 1 hs) 2
  linarith [show (finiteCascadeLaplace p K lam (V / 2) N 1 s) ^ 4 =
    ((finiteCascadeLaplace p K lam (V / 2) N 1 s) ^ 2) ^ 2 by ring]
/-- Finite-stage Rayleigh SIR coverage is higher in the basic model than less correlated. -/
theorem lemma1_finite_coverage {p K lam V theta G : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hK : 0 ≤ K) (htheta : 0 ≤ theta) (hG : 0 < G) (N : ℕ) :
    rayleighCoverage (lessCorrelatedFiniteTotalLaplace p K lam V N) theta G ≤
      rayleighCoverage (fun s ↦ (finiteCascadeLaplace p K lam V N 1 s) ^ 2) theta G := by
  rw [rayleighCoverage_def, rayleighCoverage_def]
  exact lessCorrelatedFiniteTotalLaplace_le hp0 hp1 hK N (div_nonneg htheta hG.le)
/-- Strict inequality in the finite-stage comparison for `0 < p < 1`, `0 ≤ K < 1`, `λ, V, s > 0`,
and `N ≥ 2` (non-vacuity of the performance gap). -/
theorem lessCorrelatedFiniteTotalLaplace_lt {p K lam V s : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hK0 : 0 ≤ K) (hK1 : K < 1) (hlam : 0 < lam) (hV : 0 < V) (hs : 0 < s) {N : ℕ} (hN : 2 ≤ N) :
    lessCorrelatedFiniteTotalLaplace p K lam V N s <
      (finiteCascadeLaplace p K lam V N 1 s) ^ 2 := by
  let m := N - 2; have h_sub : N - 1 = m + 1 := by omega
  have hsq_le := pow_le_pow_left₀ (by positivity : 0 ≤ p * (cascadeIter p K lam (V / 2) m
      (K * s)) ^ 2 + (1 - p) * (cascadeIter p K lam (V / 2) m s) ^ 2)
    (show p * (cascadeIter p K lam (V / 2) m (K * s)) ^ 2 +
      (1 - p) * (cascadeIter p K lam (V / 2) m s) ^ 2 ≤
      p * cascadeIter p K lam V m (K * s) + (1 - p) * cascadeIter p K lam V m s by
        nlinarith [sub_nonneg.mpr hp1.le, cascadeIter_half_sq_le p K lam V hp0.le hp1.le hK0 m
          (mul_nonneg hK0 hs.le), cascadeIter_half_sq_le p K lam V hp0.le hp1.le hK0 m hs.le]) 2
  have h_anti := cascadeIter_strictAntiOn p K lam V hp0.le hp1.le hK0 hlam hV m
    (mul_nonneg hK0 hs.le) hs.le (by nlinarith)
  have hconv_lt : (p * cascadeIter p K lam V m (K * s) +
      (1 - p) * cascadeIter p K lam V m s) ^ 2 <
      p * (cascadeIter p K lam V m (K * s)) ^ 2 + (1 - p) * (cascadeIter p K lam V m s) ^ 2 := by
    linarith [weighted_sq_gap p (cascadeIter p K lam V m (K * s)) (cascadeIter p K lam V m s),
      mul_pos (mul_pos hp0 (sub_pos.mpr hp1)) (sq_pos_of_pos (sub_pos.mpr h_anti))]
  have h_stage_lt : (cascadeIter p K lam (V / 2) (m + 1) s) ^ 2 <
      cascadeIter p K lam V (m + 1) s := by
    rw [cascadeIter_succ, cascadeStepOp_def, cascadeIter_succ, cascadeStepOp_def,
      mul_pow, boxLaplace_half_sq]
    exact mul_lt_mul_of_pos_right (lt_of_le_of_lt hsq_le hconv_lt) (boxLaplace_pos lam V s)
  have h_pow4 : (cascadeIter p K lam (V / 2) (m + 1) s) ^ 4 <
      (cascadeIter p K lam V (m + 1) s) ^ 2 := by
    nlinarith [sq_pos_of_pos (cascadeIter_pos p K lam V hp0.le hp1.le (m + 1) s)]
  simpa only [lessCorrelatedFiniteTotalLaplace_def, finiteCascadeLaplace_def, h_sub] using h_pow4
/-- Infinite-stage half-plane comparison: `ℒ_{\tilde I_1}(s)^2 ≤ ℒ_{I_1}(s)`. -/
theorem lemma1_infinite_stage {p K lam V s : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hK : 0 ≤ K)
    (hlam : 0 ≤ lam) (hV : 0 ≤ V) (hs : 0 ≤ s) :
    (cascadeLimit p K lam (V / 2) s) ^ 2 ≤ cascadeLimit p K lam V s :=
  le_of_tendsto_of_tendsto ((continuous_pow 2).continuousAt.tendsto.comp
    (tendsto_cascadeIter p K lam (V / 2) hp0 hp1 hK hlam (by linarith) hs))
    (tendsto_cascadeIter p K lam V hp0 hp1 hK hlam hV hs)
    (Eventually.of_forall fun m ↦ cascadeIter_half_sq_le p K lam V hp0 hp1 hK m hs)
/-- Infinite-stage full-plane Laplace transform comparison: `ℒ_{J,lc}(s) ≤ ℒ_J(s)`. -/
theorem lessCorrelatedTotalLaplace_le {p K lam V s : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hK : 0 ≤ K) (hlam : 0 ≤ lam) (hV : 0 ≤ V) (hs : 0 ≤ s) :
    lessCorrelatedTotalLaplace p K lam V s ≤ omnidirectionalTotalLaplace p K lam V s := by
  rw [lessCorrelatedTotalLaplace_def, omnidirectionalTotalLaplace_def]
  have hsq := pow_le_pow_left₀ (sq_nonneg _) (lemma1_infinite_stage hp0 hp1 hK hlam hV hs) 2
  linarith [show (cascadeLimit p K lam (V / 2) s) ^ 4 =
    ((cascadeLimit p K lam (V / 2) s) ^ 2) ^ 2 by ring]
/-- Infinite-stage Rayleigh SIR coverage dominance (Lemma 1). -/
theorem lemma1_coverage {p K lam V theta G : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hK : 0 ≤ K)
    (hlam : 0 ≤ lam) (hV : 0 ≤ V) (htheta : 0 ≤ theta) (hG : 0 < G) :
    rayleighCoverage (lessCorrelatedTotalLaplace p K lam V) theta G ≤
      rayleighCoverage (omnidirectionalTotalLaplace p K lam V) theta G := by
  rw [rayleighCoverage_def, rayleighCoverage_def]
  exact lessCorrelatedTotalLaplace_le hp0 hp1 hK hlam hV (div_nonneg htheta hG.le)

/-! ### Section IV.B: Periodic Cascade Model -/

/-- One-step functional operator `f(s) ↦ f(Ks) f(s) 𝒜(s, V)` for the periodic cascade model. -/
def periodicStepOp (K lam V : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ := f (K * s) * f s * boxLaplace lam V s
theorem periodicStepOp_def (K lam V : ℝ) (f : ℝ → ℝ) (s : ℝ) :
    periodicStepOp K lam V f s = f (K * s) * f s * boxLaplace lam V s := by rfl
/-- Backward iterate from the outermost stage in the finite periodic cascade model. -/
def periodicCascadeIter (K lam V : ℝ) : ℕ → ℝ → ℝ
  | 0, s => boxLaplace lam V s
  | m + 1, s => periodicStepOp K lam V (periodicCascadeIter K lam V m) s
@[simp] theorem periodicCascadeIter_zero (K lam V s : ℝ) :
    periodicCascadeIter K lam V 0 s = boxLaplace lam V s := by rfl
@[simp] theorem periodicCascadeIter_succ (K lam V : ℝ) (m : ℕ) (s : ℝ) :
    periodicCascadeIter K lam V (m + 1) s =
      periodicStepOp K lam V (periodicCascadeIter K lam V m) s := by rfl
/-- Positivity of the periodic cascade iterates. -/
theorem periodicCascadeIter_pos (K lam V : ℝ) :
    ∀ (m : ℕ) (s : ℝ), 0 < periodicCascadeIter K lam V m s
  | 0, s => by rw [periodicCascadeIter_zero]; exact boxLaplace_pos lam V s
  | m + 1, s => by
    rw [periodicCascadeIter_succ, periodicStepOp_def]
    exact mul_pos (mul_pos (periodicCascadeIter_pos K lam V m (K * s))
      (periodicCascadeIter_pos K lam V m s)) (boxLaplace_pos lam V s)
/-- Finite-stage Laplace transform `ℒ_{I_{n,per}}(s)` of an `N`-stage periodic cascade model. -/
def periodicFiniteLaplace (K lam V : ℝ) (N n : ℕ) (s : ℝ) : ℝ :=
  periodicCascadeIter K lam V (N - n) s
theorem periodicFiniteLaplace_def (K lam V : ℝ) (N n : ℕ) (s : ℝ) :
    periodicFiniteLaplace K lam V N n s = periodicCascadeIter K lam V (N - n) s := by rfl
@[simp] theorem periodicFiniteLaplace_self (K lam V : ℝ) (N : ℕ) (s : ℝ) :
    periodicFiniteLaplace K lam V N N s = boxLaplace lam V s := by simp [periodicFiniteLaplace_def]
/-- Finite-stage periodic cascade recursion (Eq. (11)). -/
theorem periodicFiniteLaplace_step (K lam V : ℝ) {N n : ℕ} (hn : n < N) (s : ℝ) :
    periodicFiniteLaplace K lam V N n s =
      periodicFiniteLaplace K lam V N (n + 1) (K * s) *
        periodicFiniteLaplace K lam V N (n + 1) s * boxLaplace lam V s := by
  have hsub : N - n = (N - (n + 1)) + 1 := by omega
  rw [periodicFiniteLaplace_def, hsub, periodicCascadeIter_succ, periodicStepOp_def]
  simp only [periodicFiniteLaplace_def]
private lemma periodic_term_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {I₂ I₂' A₁ : Ω → ℝ} {b₁ : Ω → Bool} (hb₁ : AEMeasurable b₁ μ)
    (htrip : Measurable (fun ω ↦ (I₂ ω, I₂' ω, A₁ ω))) (hI₂_nn : 0 ≤ᵐ[μ] I₂)
    (hI₂'_nn : 0 ≤ᵐ[μ] I₂') (hA₁_nn : 0 ≤ᵐ[μ] A₁) (t : Bool → ℝ) (ht : ∀ b, ‖t b‖ ≤ 1)
    {a₁ a₂ a₃ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) :
    Integrable (fun ω ↦ t (b₁ ω) *
      (Real.exp (-a₁ * I₂ ω) * Real.exp (-a₂ * I₂' ω) * Real.exp (-a₃ * A₁ ω))) μ := by
  let g (z : ℝ × ℝ × ℝ) := Real.exp (-a₁ * z.1) * Real.exp (-a₂ * z.2.1) * Real.exp (-a₃ * z.2.2)
  refine Integrable.of_bound (((Measurable.of_discrete : Measurable t).comp_aemeasurable hb₁).mul
    ((by fun_prop : Measurable g).comp htrip).aemeasurable).aestronglyMeasurable 1 ?_
  filter_upwards [hI₂_nn, hI₂'_nn, hA₁_nn] with ω h1 h2 h3
  dsimp only [Pi.zero_apply] at h1 h2 h3
  have h123 : Real.exp (-a₁ * I₂ ω) * Real.exp (-a₂ * I₂' ω) * Real.exp (-a₃ * A₁ ω) ≤ 1 := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]; nlinarith
  have h123_nn : 0 ≤ Real.exp (-a₁ * I₂ ω) * Real.exp (-a₂ * I₂' ω) * Real.exp (-a₃ * A₁ ω) := by
    positivity
  have htb : |t (b₁ ω)| ≤ 1 := by simpa [Real.norm_eq_abs] using ht (b₁ ω)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h123_nn]; nlinarith [abs_nonneg (t (b₁ ω))]
private lemma periodic_triple_exp_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {I₂ I₂' A₁ : Ω → ℝ} (hI₂ : Measurable I₂) (hI₂' : Measurable I₂') (hA₁ : Measurable A₁)
    (h_ind : iIndepFun ![I₂, I₂', A₁] μ) (a₁ a₂ a₃ : ℝ) :
    ∫ ω, Real.exp (-a₁ * I₂ ω) * Real.exp (-a₂ * I₂' ω) * Real.exp (-a₃ * A₁ ω) ∂μ =
      (∫ ω, Real.exp (-a₁ * I₂ ω) ∂μ) * (∫ ω, Real.exp (-a₂ * I₂' ω) ∂μ) *
        (∫ ω, Real.exp (-a₃ * A₁ ω) ∂μ) := by
  let φ : Fin 3 → ℝ → ℝ :=
    ![fun x ↦ Real.exp (-a₁ * x), fun x ↦ Real.exp (-a₂ * x), fun x ↦ Real.exp (-a₃ * x)]
  rw [show (fun ω ↦ Real.exp (-a₁ * I₂ ω) * Real.exp (-a₂ * I₂' ω) * Real.exp (-a₃ * A₁ ω)) =
      fun ω ↦ ∏ i : Fin 3, φ i (![I₂, I₂', A₁] i ω) by
        ext ω; simp [φ, Fin.prod_univ_three, mul_assoc],
    h_ind.integral_fun_prod_comp (fun i ↦ by fin_cases i <;> exact Measurable.aemeasurable ‹_›)
      (fun i ↦ by
        fin_cases i <;> dsimp [φ] <;> exact (by fun_prop : Continuous _).aestronglyMeasurable)]
  simp [φ, Fin.prod_univ_three, mul_assoc]
/-- Single-step stochastic derivation of the periodic cascade identity (Eq. (11)). -/
theorem periodic_stochastic_step {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {I₂ I₂' A₁ : Ω → ℝ} {b₁ : Ω → Bool}
    (hb₁ : HasLaw b₁ (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩) μ)
    (hI₂ : Measurable I₂) (hI₂' : Measurable I₂') (hA₁ : Measurable A₁)
    (hI₂_nn : 0 ≤ᵐ[μ] I₂) (hI₂'_nn : 0 ≤ᵐ[μ] I₂') (hA₁_nn : 0 ≤ᵐ[μ] A₁)
    (hb_ind : IndepFun b₁ (fun ω ↦ (I₂ ω, I₂' ω, A₁ ω)) μ)
    (h_ind : iIndepFun ![I₂, I₂', A₁] μ) (h_ident : IdentDistrib I₂ I₂' μ μ)
    {K lam V s : ℝ} (hK : 0 ≤ K) (hs : 0 ≤ s)
    (hA₁_lap : ∫ ω, Real.exp (-s * A₁ ω) ∂μ = boxLaplace lam V s) :
    ∫ ω, Real.exp (-s * (I₂ ω * K ^ (if b₁ ω then 1 else 0) +
        I₂' ω * K ^ (if !b₁ ω then 1 else 0) + A₁ ω)) ∂μ =
      periodicStepOp K lam V (fun t ↦ ∫ ω, Real.exp (-t * I₂ ω) ∂μ) s := by
  let g₁ : ℝ × ℝ × ℝ → ℝ :=
    fun z ↦ Real.exp (-(K * s) * z.1) * Real.exp (-s * z.2.1) * Real.exp (-s * z.2.2)
  let g₂ : ℝ × ℝ × ℝ → ℝ :=
    fun z ↦ Real.exp (-s * z.1) * Real.exp (-(K * s) * z.2.1) * Real.exp (-s * z.2.2)
  let t₁ : Bool → ℝ := fun b ↦ if b then 1 else 0; let t₂ : Bool → ℝ := fun b ↦ if !b then 1 else 0
  have hsplit : (fun ω ↦ Real.exp (-s * (I₂ ω * K ^ (if b₁ ω then 1 else 0) +
      I₂' ω * K ^ (if !b₁ ω then 1 else 0) + A₁ ω))) =
      fun ω ↦ t₁ (b₁ ω) * g₁ (I₂ ω, I₂' ω, A₁ ω) + t₂ (b₁ ω) * g₂ (I₂ ω, I₂' ω, A₁ ω) := by
    ext ω; cases hb : b₁ ω <;> simp [t₁, t₂, g₁, g₂, ← Real.exp_add] <;> ring
  have htrip : Measurable (fun ω ↦ (I₂ ω, I₂' ω, A₁ ω)) := hI₂.prodMk (hI₂'.prodMk hA₁)
  have hF₁ := periodic_term_integrable hb₁.aemeasurable htrip hI₂_nn hI₂'_nn hA₁_nn t₁
    (fun b ↦ by cases b <;> simp [t₁]) (mul_nonneg hK hs) hs hs
  have hF₂ := periodic_term_integrable hb₁.aemeasurable htrip hI₂_nn hI₂'_nn hA₁_nn t₂
    (fun b ↦ by cases b <;> simp [t₂]) hs (mul_nonneg hK hs) hs
  have htb (t : Bool → ℝ) : ∫ ω, t (b₁ ω) ∂μ = (1 / 2) * t true + (1 / 2) * t false := by
    rw [← integral_map hb₁.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
      hb₁.map_eq, integral_bernoulliMeasure]; ring
  have hid (c : ℝ) : ∫ ω, Real.exp (-c * I₂' ω) ∂μ = ∫ ω, Real.exp (-c * I₂ ω) ∂μ :=
    (h_ident.comp (by fun_prop : Measurable fun x : ℝ ↦ Real.exp (-c * x))).symm.integral_eq
  have hcomp (t : Bool → ℝ) (g : ℝ × ℝ × ℝ → ℝ) (hg : Continuous g) :
      ∫ ω, t (b₁ ω) * g (I₂ ω, I₂' ω, A₁ ω) ∂μ =
        (∫ ω, t (b₁ ω) ∂μ) * ∫ ω, g (I₂ ω, I₂' ω, A₁ ω) ∂μ :=
    hb_ind.integral_fun_comp_mul_comp hb₁.aemeasurable htrip.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable hg.aestronglyMeasurable
  rw [hsplit, integral_add hF₁ hF₂, hcomp t₁ g₁ (by fun_prop), hcomp t₂ g₂ (by fun_prop)]
  dsimp only [g₁, g₂]
  rw [htb t₁, htb t₂, periodic_triple_exp_integral hI₂ hI₂' hA₁ h_ind (K * s) s s,
    periodic_triple_exp_integral hI₂ hI₂' hA₁ h_ind s (K * s) s,
    hid s, hid (K * s), hA₁_lap, periodicStepOp_def]
  simp only [t₁, t₂, ite_true, Bool.false_eq_true, ite_false, Bool.not_true, Bool.not_false]; ring
private lemma am_gm_half (a b : ℝ) : a * b ≤ (1 / 2) * a ^ 2 + (1 - 1 / 2) * b ^ 2 := by
  linarith [mul_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) (sq_nonneg (a - b))]
/-- Iterate comparison: the periodic cascade is bounded above by the `p = 1/2` basic cascade. -/
theorem periodicCascadeIter_le_cascadeIter (K lam V : ℝ) (hK : 0 ≤ K) :
    ∀ (m : ℕ) {s : ℝ}, 0 ≤ s → periodicCascadeIter K lam V m s ≤ cascadeIter (1 / 2) K lam V m s
  | 0, _, _ => by rw [periodicCascadeIter_zero, cascadeIter_zero]
  | m + 1, s, hs => by
    have hprod := mul_le_mul (periodicCascadeIter_le_cascadeIter K lam V hK m (mul_nonneg hK hs))
      (periodicCascadeIter_le_cascadeIter K lam V hK m hs)
      (periodicCascadeIter_pos K lam V m s).le
      (cascadeIter_pos (1 / 2) K lam V (by norm_num) (by norm_num) m (K * s)).le
    rw [periodicCascadeIter_succ, periodicStepOp_def, cascadeIter_succ, cascadeStepOp_def]
    exact mul_le_mul_of_nonneg_right (hprod.trans (am_gm_half _ _)) (boxLaplace_pos lam V s).le
/-- Finite-stage comparison with the `p = 1/2` basic cascade model at every stage `n`. -/
theorem periodicFiniteLaplace_le_basic {K lam V : ℝ} (hK : 0 ≤ K) (N n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    periodicFiniteLaplace K lam V N n s ≤ finiteCascadeLaplace (1 / 2) K lam V N n s := by
  rw [periodicFiniteLaplace_def, finiteCascadeLaplace_def]
  exact periodicCascadeIter_le_cascadeIter K lam V hK (N - n) hs
/-- Finite-stage full-plane Rayleigh coverage is higher in the `p = 1/2` basic cascade. -/
theorem periodicFiniteCoverage_le_basic {K lam V theta G : ℝ} (hK : 0 ≤ K)
    (htheta : 0 ≤ theta) (hG : 0 < G) (N : ℕ) :
    rayleighCoverage (fun s ↦ (periodicFiniteLaplace K lam V N 1 s) ^ 2) theta G ≤
      rayleighCoverage (fun s ↦ (finiteCascadeLaplace (1 / 2) K lam V N 1 s) ^ 2) theta G := by
  rw [rayleighCoverage_def, rayleighCoverage_def]
  have hnn : 0 ≤ periodicFiniteLaplace K lam V N 1 (theta / G) := by
    rw [periodicFiniteLaplace_def]; exact (periodicCascadeIter_pos K lam V (N - 1) (theta / G)).le
  exact pow_le_pow_left₀ hnn (periodicFiniteLaplace_le_basic hK N 1 (div_nonneg htheta hG.le)) 2
/-- Strict dominance of the `p = 1/2` basic cascade over the periodic cascade for `N ≥ 2`. -/
theorem periodicFiniteLaplace_lt_basic {K lam V s : ℝ} (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hlam : 0 < lam) (hV : 0 < V) (hs : 0 < s) {N : ℕ} (hN : 2 ≤ N) :
    periodicFiniteLaplace K lam V N 1 s < finiteCascadeLaplace (1 / 2) K lam V N 1 s := by
  let m := N - 2; have h_sub : N - 1 = m + 1 := by omega
  have hprod := mul_le_mul (periodicCascadeIter_le_cascadeIter K lam V hK0 m (mul_nonneg hK0 hs.le))
    (periodicCascadeIter_le_cascadeIter K lam V hK0 m hs.le)
    (periodicCascadeIter_pos K lam V m s).le
    (cascadeIter_pos (1 / 2) K lam V (by norm_num) (by norm_num) m (K * s)).le
  have h_anti := cascadeIter_strictAntiOn (1 / 2) K lam V (by norm_num) (by norm_num)
    hK0 hlam hV m (mul_nonneg hK0 hs.le) hs.le (by nlinarith)
  have ham_lt : cascadeIter (1 / 2) K lam V m (K * s) * cascadeIter (1 / 2) K lam V m s <
      (1 / 2) * (cascadeIter (1 / 2) K lam V m (K * s)) ^ 2 +
        (1 - 1 / 2) * (cascadeIter (1 / 2) K lam V m s) ^ 2 := by
    linarith [mul_pos (show (0 : ℝ) < 1 / 2 by norm_num) (sq_pos_of_pos (sub_pos.mpr h_anti))]
  rw [periodicFiniteLaplace_def, finiteCascadeLaplace_def, h_sub, periodicCascadeIter_succ,
    periodicStepOp_def, cascadeIter_succ, cascadeStepOp_def]
  exact mul_lt_mul_of_pos_right (lt_of_le_of_lt hprod ham_lt) (boxLaplace_pos lam V s)

/-! ### Section IV.C: Independent Blockage Model -/

/-- Number of potential obstacles `n(r) = ⌊r⌋₊` between the origin and a BS at distance `r`. -/
def shellObstacleCount (r : ℝ) : ℕ := ⌊r⌋₊
theorem shellObstacleCount_def (r : ℝ) : shellObstacleCount r = ⌊r⌋₊ := by rfl
theorem shellObstacleCount_le {r : ℝ} (hr : 0 ≤ r) : (shellObstacleCount r : ℝ) ≤ r :=
  Nat.floor_le hr
theorem lt_shellObstacleCount_add_one (r : ℝ) : r < (shellObstacleCount r : ℝ) + 1 :=
  Nat.lt_floor_add_one r
/-- Binomial probability `C(n, l) p^l (1 - p)^(n - l)` of `l` active blockages out of `n`. -/
def indepBlockageProb (p : ℝ) (n l : ℕ) : ℝ := (n.choose l : ℝ) * p ^ l * (1 - p) ^ (n - l)
theorem indepBlockageProb_def (p : ℝ) (n l : ℕ) :
    indepBlockageProb p n l = (n.choose l : ℝ) * p ^ l * (1 - p) ^ (n - l) := by rfl
theorem indepBlockageProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n l : ℕ) :
    0 ≤ indepBlockageProb p n l := by
  rw [indepBlockageProb_def]; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
    (pow_nonneg (sub_nonneg.mpr hp1) _)
/-- The binomial blockage probabilities over `l ∈ {0, ..., n}` sum to `1`. -/
theorem sum_indepBlockageProb (p : ℝ) (n : ℕ) :
    ∑ l ∈ Finset.range (n + 1), indepBlockageProb p n l = 1 := by
  calc ∑ l ∈ Finset.range (n + 1), indepBlockageProb p n l
      = ∑ l ∈ Finset.range (n + 1), p ^ l * (1 - p) ^ (n - l) * (n.choose l : ℝ) :=
        Finset.sum_congr rfl fun l _ ↦ by rw [indepBlockageProb_def]; ring
    _ = (p + (1 - p)) ^ n := (add_pow p (1 - p) n).symm
    _ = 1 := by ring
/-- Identification of `indepBlockageProb` with Mathlib's `binomial` probability measure. -/
theorem binomial_real_singleton_eq_indepBlockageProb (n l : ℕ) (p : unitInterval) :
    (binomial n p).real {l} = indepBlockageProb (p : ℝ) n l := by
  rw [binomial_real_singleton, indepBlockageProb_def]
/-- Expected Rayleigh-faded mark Laplace factor `E[1 / (1 + s S(r))]` at radial distance `r`. -/
def indepRadialMarkLaplace (p K s r : ℝ) : ℝ :=
  ∑ l ∈ Finset.range (shellObstacleCount r + 1),
    indepBlockageProb p (shellObstacleCount r) l * (1 / (1 + s * K ^ l))
theorem indepRadialMarkLaplace_def (p K s r : ℝ) :
    indepRadialMarkLaplace p K s r = ∑ l ∈ Finset.range (shellObstacleCount r + 1),
      indepBlockageProb p (shellObstacleCount r) l * (1 / (1 + s * K ^ l)) := by rfl
/-- Binomial realization of `E[1 / (1 + s K^L)]` for `L ~ Bin(⌊r⌋₊, p)`. -/
theorem integral_binomial_rayleigh {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {L : Ω → ℕ} {p : unitInterval} (r K s : ℝ)
    (hL : HasLaw L (binomial (shellObstacleCount r) p) μ) :
    ∫ ω, (1 / (1 + s * K ^ L ω)) ∂μ = indepRadialMarkLaplace (p : ℝ) K s r := by
  rw [← integral_map hL.aemeasurable
    (Measurable.of_discrete (f := fun l : ℕ ↦ 1 / (1 + s * K ^ l))).aestronglyMeasurable,
    hL.map_eq, integral_binomial, ← Nat.range_succ_eq_Iic, indepRadialMarkLaplace_def]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [indepBlockageProb_def, smul_eq_mul]
/-- When `0 < K < 1`, `S = K ^ L` has binomial probabilities `indepBlockageProb` (Eq. (12)). -/
theorem penetration_loss_prob_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {L : Ω → ℕ} {p : unitInterval} {r K : ℝ} (hK0 : 0 < K) (hK1 : K < 1)
    (hL : HasLaw L (binomial (shellObstacleCount r) p) μ) {l : ℕ} :
    μ.real {ω | K ^ L ω = K ^ l} = indepBlockageProb (p : ℝ) (shellObstacleCount r) l := by
  have hinj : Function.Injective (fun m : ℕ ↦ K ^ m) := fun a b hab ↦ by
    rcases lt_trichotomy a b with h | rfl | h
    · exact absurd hab (pow_lt_pow_right_of_lt_one₀ hK0 hK1 h).ne'
    · rfl
    · exact absurd hab (pow_lt_pow_right_of_lt_one₀ hK0 hK1 h).ne
  rw [show {ω | K ^ L ω = K ^ l} = L ⁻¹' {l} by ext ω; simp [hinj.eq_iff], Measure.real_def,
    ← Measure.map_apply_of_aemeasurable hL.aemeasurable (measurableSet_singleton l), hL.map_eq,
    ← Measure.real_def, binomial_real_singleton_eq_indepBlockageProb]
theorem indepRadialMarkLaplace_ge_div {p K s : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hK0 : 0 ≤ K) (hK1 : K ≤ 1) (hs : 0 ≤ s) (r : ℝ) :
    1 / (1 + s) ≤ indepRadialMarkLaplace p K s r := by
  rw [indepRadialMarkLaplace_def]
  calc 1 / (1 + s) = ∑ l ∈ Finset.range (shellObstacleCount r + 1),
          indepBlockageProb p (shellObstacleCount r) l * (1 / (1 + s)) := by
        rw [← Finset.sum_mul, sum_indepBlockageProb, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left
        (one_div_le_one_div_of_le (by positivity) (by nlinarith [pow_le_one₀ hK0 hK1 (n := l)]))
        (indepBlockageProb_nonneg hp0 hp1 _ _)
theorem indepRadialMarkLaplace_pos {p K s : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hK0 : 0 ≤ K) (hK1 : K ≤ 1) (hs : 0 ≤ s) (r : ℝ) : 0 < indepRadialMarkLaplace p K s r :=
  lt_of_lt_of_le (by positivity) (indepRadialMarkLaplace_ge_div hp0 hp1 hK0 hK1 hs r)
theorem indepRadialMarkLaplace_nonneg {p K s : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hK0 : 0 ≤ K) (hs : 0 ≤ s) (r : ℝ) : 0 ≤ indepRadialMarkLaplace p K s r :=
  Finset.sum_nonneg fun l _ ↦ mul_nonneg (indepBlockageProb_nonneg hp0 hp1 _ _) (by positivity)
theorem indepRadialMarkLaplace_le_one {p K s : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hK0 : 0 ≤ K) (hs : 0 ≤ s) (r : ℝ) : indepRadialMarkLaplace p K s r ≤ 1 := by
  rw [indepRadialMarkLaplace_def]
  calc _ ≤ ∑ l ∈ Finset.range (shellObstacleCount r + 1),
        indepBlockageProb p (shellObstacleCount r) l := by
        refine Finset.sum_le_sum fun l _ ↦
          mul_le_of_le_one_right (indepBlockageProb_nonneg hp0 hp1 _ _) ?_
        have hsk := mul_nonneg hs (pow_nonneg hK0 l); rw [div_le_one (by linarith)]; linarith
    _ = 1 := sum_indepBlockageProb p (shellObstacleCount r)
theorem one_sub_indepRadialMarkLaplace_nonneg {p K s : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hK0 : 0 ≤ K) (hs : 0 ≤ s) (r : ℝ) : 0 ≤ 1 - indepRadialMarkLaplace p K s r :=
  sub_nonneg.mpr (indepRadialMarkLaplace_le_one hp0 hp1 hK0 hs r)
/-- Geometric upper bound `1 - E[1 / (1 + s S(r))] ≤ s (1 - p + p K)^⌊r⌋₊`. -/
theorem one_sub_indepRadialMarkLaplace_le {p K s : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hK0 : 0 ≤ K) (hs : 0 ≤ s) (r : ℝ) :
    1 - indepRadialMarkLaplace p K s r ≤ s * (1 - p + p * K) ^ shellObstacleCount r := by
  let n := shellObstacleCount r
  have hdiff : 1 - indepRadialMarkLaplace p K s r =
      (∑ l ∈ Finset.range (n + 1), indepBlockageProb p n l) -
        ∑ l ∈ Finset.range (n + 1), indepBlockageProb p n l * (1 / (1 + s * K ^ l)) := by
    rw [sum_indepBlockageProb, indepRadialMarkLaplace_def]
  calc 1 - indepRadialMarkLaplace p K s r
      = ∑ l ∈ Finset.range (n + 1), indepBlockageProb p n l * (1 - 1 / (1 + s * K ^ l)) := by
        rw [hdiff, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    _ ≤ ∑ l ∈ Finset.range (n + 1), indepBlockageProb p n l * (s * K ^ l) := by
        refine Finset.sum_le_sum fun l _ ↦
          mul_le_mul_of_nonneg_left ?_ (indepBlockageProb_nonneg hp0 hp1 _ _)
        have hsk := mul_nonneg hs (pow_nonneg hK0 l)
        rw [show 1 - 1 / (1 + s * K ^ l) = (s * K ^ l) / (1 + s * K ^ l) by field_simp; ring]
        exact div_le_self hsk (by linarith)
    _ = s * ∑ l ∈ Finset.range (n + 1), (p * K) ^ l * (1 - p) ^ (n - l) * (n.choose l : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by rw [indepBlockageProb_def, mul_pow]; ring
    _ = s * (1 - p + p * K) ^ n := by rw [← add_pow (p * K) (1 - p) n]; ring
/-- Shot-noise Laplace transform `E[exp(-s I_ind)]` in the independent model (Eqs. (13)–(14)). -/
def indepModelLaplace (p K lam s : ℝ) : ℝ :=
  Real.exp (-lam * (2 * Real.pi) * ∫ r in Ioi (0 : ℝ), (1 - indepRadialMarkLaplace p K s r) * r)
theorem indepModelLaplace_def (p K lam s : ℝ) :
    indepModelLaplace p K lam s = Real.exp (-lam * (2 * Real.pi) *
      ∫ r in Ioi (0 : ℝ), (1 - indepRadialMarkLaplace p K s r) * r) := by rfl
private lemma measurable_indepRadialMarkLaplace (p K s : ℝ) :
    Measurable (indepRadialMarkLaplace p K s) := by
  let g (n : ℕ) := ∑ l ∈ Finset.range (n + 1), indepBlockageProb p n l * (1 / (1 + s * K ^ l))
  rw [show indepRadialMarkLaplace p K s = g ∘ Nat.floor by
    ext r; simp [indepRadialMarkLaplace_def, shellObstacleCount_def, g]]
  exact Measurable.of_discrete.comp Nat.measurable_floor
/-- Integrability of `(1 - E[1 / (1 + s S(r))]) r` on `(0, ∞)` for `p ∈ (0, 1]`, `K ∈ [0, 1)`. -/
theorem integrableOn_indepRadialIntegrand {p K s : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hK0 : 0 ≤ K) (hK1 : K < 1) (hs : 0 ≤ s) :
    IntegrableOn (fun r : ℝ ↦ (1 - indepRadialMarkLaplace p K s r) * r) (Ioi 0) := by
  let q : ℝ := 1 - p + p * K; let q₀ : ℝ := max q (1 / 2); let b : ℝ := -Real.log q₀
  have hq0 : 0 ≤ q := add_nonneg (sub_nonneg.mpr hp1) (mul_nonneg hp0.le hK0)
  have hq1 : q < 1 := by nlinarith [mul_pos hp0 (sub_pos.mpr hK1)]
  have hq₀_pos : 0 < q₀ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hb_pos : 0 < b := neg_pos.mpr (Real.log_neg hq₀_pos (max_lt hq1 (by norm_num)))
  have h_base : IntegrableOn (fun r : ℝ ↦ Real.exp (-b * r) * r) (Ioi 0) := by
    have hgamma' : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x) (Ioi 0) :=
      (Real.GammaIntegral_convergent (s := 2) (by norm_num)).congr_fun
        (fun _ _ ↦ by norm_num) measurableSet_Ioi
    have hcomp := (integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ ↦ Real.exp (-x) * x) 0 hb_pos).mpr
      (by simpa using hgamma')
    refine IntegrableOn.congr_fun (show IntegrableOn (fun r : ℝ ↦
        b⁻¹ * (Real.exp (-(b * r)) * (b * r))) (Ioi 0) volume from hcomp.const_mul b⁻¹)
      (fun r _ ↦ by
        rw [show b⁻¹ * (Real.exp (-(b * r)) * (b * r)) = Real.exp (-b * r) * r * (b⁻¹ * b) by
            rw [show -(b * r) = -b * r by ring]; ring, inv_mul_cancel₀ hb_pos.ne', mul_one])
      measurableSet_Ioi
  refine (h_base.const_mul (s * Real.exp b)).mono'
    ((measurable_const.sub (measurable_indepRadialMarkLaplace p K s)).mul
      measurable_id).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun r hr ↦ ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (one_sub_indepRadialMarkLaplace_nonneg hp0.le hp1 hK0 hs r) hr.le)]
  have hexp_pow : q₀ ^ shellObstacleCount r = Real.exp (-(b * (shellObstacleCount r : ℝ))) := by
    rw [show q₀ = Real.exp (-b) by simp [b, Real.exp_log hq₀_pos], ← Real.exp_nat_mul]
    congr 1; ring
  have hfloor : r - 1 < (shellObstacleCount r : ℝ) := by linarith [lt_shellObstacleCount_add_one r]
  have hexp_le : Real.exp (-(b * (shellObstacleCount r : ℝ))) ≤ Real.exp b * Real.exp (-b * r) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  have h_upper := (one_sub_indepRadialMarkLaplace_le hp0.le hp1 hK0 hs r).trans
    (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hq0 (le_max_left _ _) _).trans
      (hexp_pow ▸ hexp_le)) hs)
  linarith [mul_le_mul_of_nonneg_right h_upper hr.le]
private lemma sqrt_polarCoord_symm {q : ℝ × ℝ} (hq : q ∈ polarCoord.target) :
    Real.sqrt ((polarCoord.symm q).1 ^ 2 + (polarCoord.symm q).2 ^ 2) = q.1 := by
  have hsq : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2 := by
    calc (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2
        = q.1 ^ 2 * (Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2) := by ring
      _ = q.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  simpa only [polarCoord_symm_apply, hsq] using Real.sqrt_sq hq.1.le
/-- Polar-coordinate reduction of the 2D spatial shot-noise integral on `ℝ × ℝ`. -/
theorem integral_indepRadial_polarCoord (p K s : ℝ) :
    ∫ x : ℝ × ℝ, (1 - indepRadialMarkLaplace p K s (Real.sqrt (x.1 ^ 2 + x.2 ^ 2))) =
      2 * Real.pi * ∫ r in Ioi (0 : ℝ), (1 - indepRadialMarkLaplace p K s r) * r := by
  let g : ℝ → ℝ := fun r ↦ 1 - indepRadialMarkLaplace p K s r
  change ∫ x : ℝ × ℝ, g (Real.sqrt (x.1 ^ 2 + x.2 ^ 2)) = 2 * Real.pi * ∫ r in Ioi (0 : ℝ), g r * r
  rw [← integral_comp_polarCoord_symm,
    setIntegral_congr_fun (g := fun q : ℝ × ℝ ↦ (g q.1 * q.1) * (1 : ℝ))
      polarCoord.open_target.measurableSet fun q hq ↦ by
        rw [sqrt_polarCoord_symm hq, smul_eq_mul]; ring]
  have hvol : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) := rfl
  rw [polarCoord_target, hvol, setIntegral_prod_mul (fun r ↦ g r * r) (fun _ ↦ (1 : ℝ))
    (Ioi 0) (Ioo (-Real.pi) Real.pi)]
  simp only [integral_const, MeasurableSet.univ, Measure.restrict_apply, univ_inter,
    Measure.real_def, Real.volume_Ioo, smul_eq_mul, mul_one]
  rw [ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]; ring
/-- Global integrability of the 2D planar integrand `x ↦ 1 - E[1 / (1 + s S(‖x‖₂))]` on `ℝ × ℝ`. -/
theorem integrable_indepSpatialIntegrand {p K s : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hK0 : 0 ≤ K) (hK1 : K < 1) (hs : 0 ≤ s) :
    Integrable (fun x : ℝ × ℝ ↦
      1 - indepRadialMarkLaplace p K s (Real.sqrt (x.1 ^ 2 + x.2 ^ 2))) := by
  have hang : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo (-Real.pi) Real.pi) :=
    integrableOn_const (hs := by simp)
  have hprod : IntegrableOn (fun q : ℝ × ℝ ↦ (1 - indepRadialMarkLaplace p K s q.1) * q.1)
      polarCoord.target := by
    have hvol : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) := rfl
    rw [polarCoord_target, hvol, IntegrableOn, ← Measure.prod_restrict]; simpa only [mul_one] using
      (integrableOn_indepRadialIntegrand hp0 hp1 hK0 hK1 hs).integrable.mul_prod hang.integrable
  have hnorm : ∫⁻ x : ℝ × ℝ,
      ‖1 - indepRadialMarkLaplace p K s (Real.sqrt (x.1 ^ 2 + x.2 ^ 2))‖ₑ ∂volume < ∞ := by
    rw [← lintegral_comp_polarCoord_symm]
    refine (setLIntegral_congr_fun polarCoord.open_target.measurableSet
      fun q hq ↦ ?_).trans_lt hprod.2
    have hg_nn := one_sub_indepRadialMarkLaplace_nonneg hp0.le hp1 hK0 hs q.1
    rw [sqrt_polarCoord_symm hq, smul_eq_mul, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg hg_nn, abs_of_nonneg (mul_nonneg hg_nn hq.1.le), ← ENNReal.ofReal_mul hq.1.le]
    congr 1; ring
  exact ⟨(measurable_const.sub
    ((measurable_indepRadialMarkLaplace p K s).comp (by fun_prop))).aestronglyMeasurable, hnorm⟩
private def radialBinomialKernel (p : unitInterval) : Kernel (ℝ × ℝ) ℕ where
  toFun x := binomial (shellObstacleCount (Real.sqrt (x.1 ^ 2 + x.2 ^ 2))) p
  measurable' := (Measurable.of_discrete (f := fun n : ℕ ↦ binomial n p)).comp
    (Nat.measurable_floor.comp (by fun_prop))
private instance instIsMarkovKernel_radialBinomialKernel (p : unitInterval) :
    IsMarkovKernel (radialBinomialKernel p) := ⟨fun _ ↦ isProbabilityMeasure_binomial⟩
/-- Mark kernel assigning `Exp(1)` Rayleigh fade and `Bin(⌊‖x‖₂⌋₊, p)` obstacle count. -/
def indepMarkKernel (p : unitInterval) : Kernel (ℝ × ℝ) (ℝ × ℕ) :=
  (Kernel.const (ℝ × ℝ) (expMeasure 1)) ×ₖ radialBinomialKernel p
theorem indepMarkKernel_apply (p : unitInterval) (x : ℝ × ℝ) :
    indepMarkKernel p x =
      (expMeasure 1).prod (binomial (shellObstacleCount (Real.sqrt (x.1 ^ 2 + x.2 ^ 2))) p) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  dsimp only [indepMarkKernel]; rw [Kernel.prod_apply, Kernel.const_apply]; rfl
instance instIsMarkovKernel_indepMarkKernel (p : unitInterval) :
    IsMarkovKernel (indepMarkKernel p) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [indepMarkKernel]; infer_instance
private lemma sigmaFinite_smul_volume (lam : ℝ≥0) :
    SigmaFinite ((lam : ℝ≥0∞) • (volume : Measure (ℝ × ℝ))) := by
  rw [show (lam : ℝ≥0∞) • (volume : Measure (ℝ × ℝ)) = lam • (volume : Measure (ℝ × ℝ)) by
    ext s _; simp]; exact SMul.sigmaFinite lam
/-- The ground projection of the marked PPP with `indepMarkKernel p` is a homogeneous planar PPP. -/
theorem indep_ground_isPoissonRandomMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ((ℝ × ℝ) × ℝ × ℕ)} (lam : ℝ≥0) (p : unitInterval)
    (hM : IsPoissonRandomMeasure P M
      (((lam : ℝ≥0∞) • (volume : Measure (ℝ × ℝ))) ⊗ₘ indepMarkKernel p)) :
    IsPoissonRandomMeasure P (fun ω ↦ (M ω).map Prod.fst)
      ((lam : ℝ≥0∞) • (volume : Measure (ℝ × ℝ))) := by
  have : SigmaFinite ((lam : ℝ≥0∞) • (volume : Measure (ℝ × ℝ))) := sigmaFinite_smul_volume lam
  have hmap := hM.map measurable_fst
  rwa [show ((((lam : ℝ≥0∞) • (volume : Measure (ℝ × ℝ))) ⊗ₘ indepMarkKernel p).map Prod.fst) =
    (lam : ℝ≥0∞) • (volume : Measure (ℝ × ℝ)) from Measure.fst_compProd _ _] at hmap
private lemma expNeg_ofReal {a : ℝ} (ha : 0 ≤ a) :
    (ENNReal.expNeg (ENNReal.ofReal a) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-a)) := by
  change (ENNReal.expNeg ((Real.toNNReal a : ℝ≥0) : ℝ≥0∞) : ℝ≥0∞) = _
  rw [ENNReal.expNeg_coe, Real.coe_toNNReal a ha]; rfl
private lemma lintegral_exp_neg_expMeasure_one {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ h : ℝ, (ENNReal.expNeg (ENNReal.ofReal (c * h)) : ℝ≥0∞) ∂(expMeasure 1) =
      ENNReal.ofReal (1 / (1 + c)) := by
  have hg_m : Measurable (gammaPDF 1 1) := (measurable_gammaPDFReal 1 1).ennreal_ofReal
  have hg1c : Measurable (gammaPDF 1 (1 + c)) := (measurable_gammaPDFReal 1 (1 + c)).ennreal_ofReal
  rw [expMeasure, gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ hg_m (by fun_prop)]
  have h_eq : (fun h : ℝ ↦ gammaPDF 1 1 h * (ENNReal.expNeg (ENNReal.ofReal (c * h)) : ℝ≥0∞)) =
      fun h : ℝ ↦ ENNReal.ofReal (1 / (1 + c)) * gammaPDF 1 (1 + c) h := by
    ext h; by_cases hh : 0 ≤ h
    · rw [gammaPDF_of_nonneg hh, gammaPDF_of_nonneg hh, expNeg_ofReal (mul_nonneg hc hh),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; simp only [rpow_one, Real.Gamma_one, div_one, sub_self, rpow_zero, mul_one, one_mul]
      have h1c : 1 + c ≠ 0 := by linarith
      rw [← mul_assoc]; field_simp [h1c]; rw [← Real.exp_add]; congr 1; ring
    · have hlt := lt_of_not_ge hh; rw [gammaPDF_of_neg hlt, gammaPDF_of_neg hlt, zero_mul, mul_zero]
  simp_rw [Pi.mul_apply]; rw [h_eq, lintegral_const_mul _ hg1c,
    lintegral_gammaPDF_eq_one zero_lt_one (by linarith), mul_one]
private lemma lintegral_indepMarkKernel_shotNoise (p : unitInterval) {K s : ℝ} (hK : 0 ≤ K)
    (hs : 0 ≤ s) (x : ℝ × ℝ) :
    ∫⁻ hl : ℝ × ℕ, (1 - (ENNReal.expNeg (ENNReal.ofReal (s * hl.1 * K ^ hl.2)) : ℝ≥0∞))
        ∂(indepMarkKernel p x) =
      ENNReal.ofReal (1 - indepRadialMarkLaplace (p : ℝ) K s (Real.sqrt (x.1 ^ 2 + x.2 ^ 2))) := by
  let g : ℝ × ℕ → ℝ≥0∞ := fun hl ↦ (ENNReal.expNeg (ENNReal.ofReal (s * hl.1 * K ^ hl.2)) : ℝ≥0∞)
  have hg_le : g ≤ 1 := fun hl ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)
  rw [lintegral_sub (f := fun _ ↦ 1) (by fun_prop)
      (ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono hg_le).trans_eq (by simp)))
      (Eventually.of_forall hg_le),
    show (∫⁻ _ : ℝ × ℕ, (1 : ℝ≥0∞) ∂(indepMarkKernel p x)) = 1 by simp, indepMarkKernel_apply]
  let n := shellObstacleCount (Real.sqrt (x.1 ^ 2 + x.2 ^ 2))
  have hg_int : ∫⁻ hl : ℝ × ℕ, g hl ∂((expMeasure 1).prod (binomial n p)) =
      ENNReal.ofReal (indepRadialMarkLaplace (p : ℝ) K s (Real.sqrt (x.1 ^ 2 + x.2 ^ 2))) := by
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
    rw [MeasureTheory.lintegral_prod_symm _ (by fun_prop : Measurable g).aemeasurable]
    have h_inner (l : ℕ) :
        ∫⁻ h : ℝ, g (h, l) ∂(expMeasure 1) = ENNReal.ofReal (1 / (1 + s * K ^ l)) := by
      rw [show (fun h : ℝ ↦ g (h, l)) = fun h : ℝ ↦ (ENNReal.expNeg (ENNReal.ofReal
          ((s * K ^ l) * h)) : ℝ≥0∞) by ext h; dsimp [g]; ring_nf]
      exact lintegral_exp_neg_expMeasure_one (mul_nonneg hs (pow_nonneg hK l))
    simp_rw [h_inner, binomial_eq_sum_dirac, lintegral_finsetSum_measure, lintegral_smul_measure,
      lintegral_dirac' _ Measurable.of_discrete, smul_eq_mul]
    have h_prob_nn (l : ℕ) : 0 ≤ (n.choose l : ℝ) * (p : ℝ) ^ l * (1 - (p : ℝ)) ^ (n - l) := by
      have := indepBlockageProb_nonneg p.2.1 p.2.2 n l; rwa [indepBlockageProb_def] at this
    simp_rw [← ENNReal.ofReal_mul (h_prob_nn _)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun l _ ↦ mul_nonneg (h_prob_nn l) (by positivity)),
      ← Nat.range_succ_eq_Iic, indepRadialMarkLaplace_def]; rfl
  rw [hg_int, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 (indepRadialMarkLaplace_nonneg p.2.1 p.2.2 hK hs _)]
private lemma expNeg_lam_lintegral_indep (lam : ℝ≥0) {p K s : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hK0 : 0 ≤ K) (hK1 : K < 1) (hs : 0 ≤ s) :
    (ENNReal.expNeg ((lam : ℝ≥0∞) * ∫⁻ x : ℝ × ℝ, ENNReal.ofReal (1 - indepRadialMarkLaplace
      p K s (Real.sqrt (x.1 ^ 2 + x.2 ^ 2))) ∂volume) : ℝ≥0∞) =
      ENNReal.ofReal (indepModelLaplace p K (lam : ℝ) s) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_indepSpatialIntegrand hp0 hp1 hK0 hK1 hs)
      (ae_of_all _ fun _ ↦ one_sub_indepRadialMarkLaplace_nonneg hp0.le hp1 hK0 hs _),
    integral_indepRadial_polarCoord, show (lam : ℝ≥0∞) = ENNReal.ofReal (lam : ℝ) by simp,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg lam)]
  set c := (lam : ℝ) * (2 * Real.pi * ∫ r in Ioi (0 : ℝ), (1 - indepRadialMarkLaplace p K s r) * r)
  have hc_nn : 0 ≤ c := mul_nonneg lam.2 (mul_nonneg (by positivity)
    (setIntegral_nonneg measurableSet_Ioi fun r hr ↦
      mul_nonneg (one_sub_indepRadialMarkLaplace_nonneg hp0.le hp1 hK0 hs r) hr.le))
  rw [expNeg_ofReal hc_nn]; simp only [indepModelLaplace_def, c]; ring_nf
/-- Marked Poisson shot-noise Laplace functional evaluation for the independent model (Eq. (14)). -/
theorem indep_marked_shotNoise_laplaceFunctional {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ((ℝ × ℝ) × ℝ × ℕ)} {lam : ℝ≥0} {p : unitInterval} (hp0 : 0 < (p : ℝ))
    {K s : ℝ} (hK0 : 0 ≤ K) (hK1 : K < 1) (hs : 0 ≤ s)
    (hM : IsPoissonRandomMeasure P M
      (((lam : ℝ≥0∞) • (volume : Measure (ℝ × ℝ))) ⊗ₘ indepMarkKernel p)) :
    P.laplaceFunctional M (fun z ↦ ENNReal.ofReal (s * z.2.1 * K ^ z.2.2)) =
      ENNReal.ofReal (indepModelLaplace (p : ℝ) K (lam : ℝ) s) := by
  have : SigmaFinite ((lam : ℝ≥0∞) • (volume : Measure (ℝ × ℝ))) := sigmaFinite_smul_volume lam
  rw [hM.laplaceFunctional_eq_expNeg (by fun_prop), Measure.lintegral_compProd (by fun_prop)]
  simp_rw [lintegral_indepMarkKernel_shotNoise p hK0 hs, lintegral_smul_measure]
  exact expNeg_lam_lintegral_indep lam hp0 p.2.2 hK0 hK1 hs
/-- Ground PPP formulation after conditioning out Rayleigh fades and blockages (Eq. (13)). -/
theorem indep_ground_laplaceFunctional {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ × ℝ)} (lam : ℝ≥0) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {K s : ℝ} (hK0 : 0 ≤ K) (hK1 : K < 1) (hs : 0 ≤ s)
    (hN : IsPoissonRandomMeasure P N ((lam : ℝ≥0∞) • (volume : Measure (ℝ × ℝ)))) :
    P.laplaceFunctional N (fun x ↦ ENNReal.ofReal
      (-Real.log (indepRadialMarkLaplace p K s (Real.sqrt (x.1 ^ 2 + x.2 ^ 2))))) =
      ENNReal.ofReal (indepModelLaplace p K (lam : ℝ) s) := by
  have hm : Measurable (fun x : ℝ × ℝ ↦ ENNReal.ofReal
      (-Real.log (indepRadialMarkLaplace p K s (Real.sqrt (x.1 ^ 2 + x.2 ^ 2))))) :=
    ENNReal.measurable_ofReal.comp ((Real.measurable_log.comp
      ((measurable_indepRadialMarkLaplace p K s).comp (by fun_prop))).neg)
  rw [hN.laplaceFunctional_eq_expNeg hm, lintegral_smul_measure]
  have hcongr : (fun x : ℝ × ℝ ↦ 1 - (ENNReal.expNeg (ENNReal.ofReal
      (-Real.log (indepRadialMarkLaplace p K s (Real.sqrt (x.1 ^ 2 + x.2 ^ 2))))) : ℝ≥0∞)) =
      fun x : ℝ × ℝ ↦ ENNReal.ofReal
        (1 - indepRadialMarkLaplace p K s (Real.sqrt (x.1 ^ 2 + x.2 ^ 2))) := by
    ext x; set y := indepRadialMarkLaplace p K s (Real.sqrt (x.1 ^ 2 + x.2 ^ 2))
    have hy_pos : 0 < y := indepRadialMarkLaplace_pos hp0.le hp1 hK0 hK1.le hs _
    have hy_le : y ≤ 1 := indepRadialMarkLaplace_le_one hp0.le hp1 hK0 hs _
    rw [expNeg_ofReal (neg_nonneg.mpr (Real.log_nonpos hy_pos.le hy_le)), neg_neg,
      Real.exp_log hy_pos, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hy_pos.le]
  rw [hcongr]; exact expNeg_lam_lintegral_indep lam hp0 hp1 hK0 hK1 hs
/-- Marked intensity `(λ · volume) ⊗ₘ indepMarkKernel p` admits a Poisson random measure. -/
theorem exists_indepMarkedPoissonRandomMeasure (lam : ℝ≥0) (p : unitInterval) :
    ∃ P : Measure (Measure ((ℝ × ℝ) × ℝ × ℕ)), IsPoissonRandomMeasure P id
      (((lam : ℝ≥0∞) • (volume : Measure (ℝ × ℝ))) ⊗ₘ indepMarkKernel p) := by
  let Λ : Measure (ℝ × ℝ) := (lam : ℝ≥0∞) • (volume : Measure (ℝ × ℝ))
  have hΛ_sf : SigmaFinite Λ := sigmaFinite_smul_volume lam
  have h_sf : SigmaFinite (Λ ⊗ₘ indepMarkKernel p) := ⟨⟨{
    set := fun n ↦ spanningSets Λ n ×ˢ Set.univ, set_mem := fun _ ↦ trivial
    finite := fun n ↦ by
      rw [Measure.compProd_apply_prod (measurableSet_spanningSets Λ n) MeasurableSet.univ]
      simp_rw [show ∀ x : ℝ × ℝ, indepMarkKernel p x Set.univ = 1 from fun _ ↦ measure_univ,
        setLIntegral_one]; exact measure_spanningSets_lt_top Λ n
    spanning := by rw [← Set.iUnion_prod_const, iUnion_spanningSets Λ, Set.univ_prod_univ] }⟩⟩
  exact ⟨(Λ ⊗ₘ indepMarkKernel p).poissonLaw, isPoissonRandomMeasure_of_laplaceFunctional
    measurable_id fun f hf ↦ Measure.laplaceFunctional_poissonLaw (Λ ⊗ₘ indepMarkKernel p) hf⟩
end Papers.arxiv_2111_10815
