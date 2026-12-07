module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hampus Engsner, "Least Squares Monte Carlo
   applied to Dynamic Monetary Utility Functions", arXiv:2101.10947 (v2),
   https://arxiv.org/abs/2101.10947. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_10947.VaRLsmConsistency

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.ConditionalExpectation

/-!
# Two-Stage LSM Algorithm, Validation Metrics, Stochastic Models, and Section 3.2 Counterexamples

This module formalizes Section 4, the closed-form AR(1)-GARCH(1,1) valuation identity, the
Section 3.2 counterexamples, and a joint intended-domain non-vacuity witness for
Hampus Engsner, *Least Squares Monte Carlo applied to Dynamic Monetary Utility Functions*
(`arXiv:2101.10947v2`):

1. **Two-stage LSM algorithm (Algorithm 1)**: empirical CDF `empiricalCdf`, empirical
   quantile `empiricalQuantile`, empirical excess loss `empiricalShortfall`, two-stage backward
   recursion `algLsmBetaValue`, and the equivalence `twoStageOlsBeta_eq_singleStageOlsBeta`
   showing that regressing $R^{(i)}_t$ and $E^{(i)}_t$ separately yields the exact same value
   coefficient $\widehat{\beta}^{(M)}_{t,N,V}$ as single-stage OLS on $V^{(i)}_t$.
2. **Out-of-sample validation metrics (Eq. (27)–Eq. (30))**: `lsmRmse`,
   `lsmNrmse`, `lsmAndp`, and `lsmAroc`, together with bounds and exact-fit identities.
3. **AR(1)-GARCH(1,1) and Makeham life-insurance models (Sections 4.1.1–4.1.2, 4.2.3, 4.3)**:
   `Ar1GarchParams`, `ar1GarchBenchmarkParams`, `ar1GarchStep`, `ar1GarchPath`,
   `ar1GarchSumCashFlow`, closed-form single-step valuation `ar1Garch_oneStep_phiValue_eq`,
   conditional positive homogeneity `condVaR_neg_cond_pos_hom` /
   `condCostOfCapitalVaR_cond_pos_hom`, law-invariance determinism under independence
   `condCostOfCapitalVaR_ae_eq_const_of_indep`, full $\mathcal{H}_t$-measurable volatility
   closed-form valuation `condCostOfCapitalVaR_ar1Garch_oneStep`, `makehamForce`,
   `makehamSurvivalProb`, `LifeInsuranceParams`, `smallLifeInsuranceParams`,
   `largeLifeInsuranceParams`, and `lifeInsuranceCashFlow`.
4. **Section 3.2 counterexamples and joint non-vacuity witness**: compiling fair-coin
   `Bool` counterexamples `erratum_VaR_ineq_1_counterexample` (Eq. (22)),
   `erratum_VaR_ineq_2_counterexample` (Eq. (23)), and
   `erratum_phi_interval_counterexample` (Eq. (25)), and
   `joint_domain_nonvacuity_witness`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Matrix BigOperators

namespace Papers.arxiv_2101_10947

/-! ### Section 4.1: Two-Stage LSM Algorithm (Algorithm 1) -/

section AlgorithmLSM

/-- Empirical cumulative distribution function $\widehat{F}^{(i)}_t(y) := \frac{1}{n}\sum_{j=1}^n
\mathbf{1}\{Y^{(i,j)}_{t+1} \le y\}$ (Algorithm 1). -/
@[expose] noncomputable def empiricalCdf {n : ℕ} (Y : Fin n → ℝ) (y : ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ j : Fin n, if Y j ≤ y then (1 : ℝ) else 0

/-- Definitional equality for `empiricalCdf`. -/
lemma empiricalCdf_def {n : ℕ} (Y : Fin n → ℝ) (y : ℝ) :
    empiricalCdf Y y = (1 / (n : ℝ)) * ∑ j : Fin n, if Y j ≤ y then (1 : ℝ) else 0 := rfl

/-- Pointwise evaluation of `empiricalCdf`. -/
lemma empiricalCdf_apply {n : ℕ} (Y : Fin n → ℝ) (y : ℝ) :
    empiricalCdf Y y = (1 / (n : ℝ)) * ∑ j : Fin n, if Y j ≤ y then (1 : ℝ) else 0 := rfl

/-- `empiricalCdf` is non-negative. -/
lemma empiricalCdf_nonneg {n : ℕ} (Y : Fin n → ℝ) (y : ℝ) : 0 ≤ empiricalCdf Y y := by
  unfold empiricalCdf
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ?_)
  split_ifs <;> norm_num

/-- `empiricalCdf` is bounded above by `1`. -/
lemma empiricalCdf_le_one {n : ℕ} (Y : Fin n → ℝ) (y : ℝ) : empiricalCdf Y y ≤ 1 := by
  unfold empiricalCdf
  by_cases hn : n = 0
  · subst hn; simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hsum : (∑ j : Fin n, if Y j ≤ y then (1 : ℝ) else 0) ≤ n := by
      calc (∑ j : Fin n, if Y j ≤ y then (1 : ℝ) else 0)
          ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by split_ifs <;> norm_num
        _ = n := by simp
    rw [one_div, inv_mul_eq_div, div_le_one hn_pos]
    exact hsum

/-- `empiricalCdf` is monotone in the threshold `y`. -/
lemma empiricalCdf_monotone {n : ℕ} (Y : Fin n → ℝ) : Monotone (empiricalCdf Y) := by
  intro y₁ y₂ hy
  unfold empiricalCdf
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (h1.trans hy) h2
  · norm_num
  · exact le_rfl

/-- Empirical $\alpha$-quantile $R^{(i)}_t := \inf\{y \in \mathbb{R} : \widehat{F}^{(i)}_t(y)
\ge \alpha\}$ (Algorithm 1). -/
@[expose]
noncomputable def empiricalQuantile {n : ℕ} (Y : Fin n → ℝ) (α : ℝ) : ℝ :=
  sInf {y : ℝ | α ≤ empiricalCdf Y y}

/-- Empirical excess loss $E^{(i)}_t := \frac{1}{n}\sum_{j=1}^n (R^{(i)}_t - Y^{(i,j)}_{t+1})_+$
(Algorithm 1). -/
noncomputable def empiricalShortfall {n : ℕ} (Y : Fin n → ℝ) (α : ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ j : Fin n, max (empiricalQuantile Y α - Y j) 0

/-- Sample cost-of-capital target value $V^{(i)}_t := R^{(i)}_t - \frac{1}{1+\eta} E^{(i)}_t$
(Section 4.1). -/
noncomputable def algLsmTargetValue {n : ℕ} (η α : ℝ) (Y : Fin n → ℝ) : ℝ :=
  empiricalQuantile Y α - (1 / (1 + η)) * empiricalShortfall Y α

/-- Inner-loop simulated liability-plus-continuation values
$Y^{(i,j)}_{t+1} := g_{t+1}(S^{(i,j)}_{t+1}) + \beta_{t+1}^\mathsf{T}\mathbf{\Phi}_{t+1,N}
(S^{(i,j)}_{t+1})$ (Algorithm 1). -/
def algLsmInnerValue {d N n : ℕ} (gt1 : (Fin d → ℝ) → ℝ) (Φt1 : ℕ → (Fin d → ℝ) → ℝ)
    (β_next : Fin (N + 1) → ℝ) (S_inner : Fin n → Fin d → ℝ) (j : Fin n) : ℝ :=
  gt1 (S_inner j) + ∑ k : Fin (N + 1), β_next k * basisVec Φt1 N (S_inner j) k

/-- First-stage OLS regression vector $\widehat{\beta}^{(M)}_{t,N,R}$ for the quantile targets
$(R^{(i)}_t)_{i=1}^M$ (Algorithm 1). -/
noncomputable def algLsmStepBetaR {d N M n : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ)
    (S_outer : Fin M → Fin d → ℝ) (Y_inner : Fin M → Fin n → ℝ) (α : ℝ) : Fin (N + 1) → ℝ :=
  sampleOlsBeta Φt N M S_outer (fun i ↦ empiricalQuantile (Y_inner i) α)

/-- Second-stage OLS regression vector $\widehat{\beta}^{(M)}_{t,N,E}$ for the shortfall targets
$(E^{(i)}_t)_{i=1}^M$ (Algorithm 1). -/
noncomputable def algLsmStepBetaE {d N M n : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ)
    (S_outer : Fin M → Fin d → ℝ) (Y_inner : Fin M → Fin n → ℝ) (α : ℝ) : Fin (N + 1) → ℝ :=
  sampleOlsBeta Φt N M S_outer (fun i ↦ empiricalShortfall (Y_inner i) α)

/-- Backward-recursive value regression coefficients $\widehat{\beta}^{(M)}_{t,N,V}$ of
Algorithm 1, starting from $\widehat{\beta}^{(M)}_{T,N,V} := 0$. -/
noncomputable def algLsmBetaValue {T d M n : ℕ}
    (g : Fin T → (Fin d → ℝ) → ℝ) (Φ : Fin T → ℕ → (Fin d → ℝ) → ℝ)
    (S_outer : Fin T → Fin M → Fin d → ℝ) (S_inner : Fin T → Fin M → Fin n → Fin d → ℝ)
    (η α : ℝ) (N : ℕ) : Fin (T + 1) → Fin (N + 1) → ℝ :=
  Fin.reverseInduction (motive := fun _ ↦ Fin (N + 1) → ℝ) 0 fun t β_next ↦
    let Φ_next : ℕ → (Fin d → ℝ) → ℝ :=
      if h : t.succ.val < T then Φ ⟨t.succ.val, h⟩ else fun _ _ ↦ 0
    let Y_inner : Fin M → Fin n → ℝ := fun i j ↦
      algLsmInnerValue (g t) Φ_next β_next (S_inner t i) j
    algLsmStepBetaR (Φ t) (S_outer t) Y_inner α -
      (1 / (1 + η)) • algLsmStepBetaE (Φ t) (S_outer t) Y_inner α

/-- **Two-stage vs. single-stage OLS equivalence (Algorithm 1)**: regressing $R^{(i)}_t$ and
$E^{(i)}_t$ separately onto $\mathbf{\Phi}_{t,N}(S^{(i)}_t)$ and forming
$\widehat{\beta}^{(M)}_{t,N,R} - \frac{1}{1+\eta}\widehat{\beta}^{(M)}_{t,N,E}$ produces the exact
same coefficient vector as single-stage OLS regression of $V^{(i)}_t = R^{(i)}_t -
\frac{1}{1+\eta} E^{(i)}_t$. -/
theorem twoStageOlsBeta_eq_singleStageOlsBeta {d N M n : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ)
    (S_outer : Fin M → Fin d → ℝ) (Y_inner : Fin M → Fin n → ℝ) (η α : ℝ) :
    algLsmStepBetaR Φt S_outer Y_inner α -
        (1 / (1 + η)) • algLsmStepBetaE Φt S_outer Y_inner α =
      sampleOlsBeta Φt N M S_outer (fun i ↦ algLsmTargetValue η α (Y_inner i)) := by
  unfold algLsmStepBetaR algLsmStepBetaE algLsmTargetValue
  rw [sampleOlsBeta_def, sampleOlsBeta_def, sampleOlsBeta_def]
  have hvec : (fun i ↦ empiricalQuantile (Y_inner i) α -
      (1 / (1 + η)) * empiricalShortfall (Y_inner i) α) =
    (fun i ↦ empiricalQuantile (Y_inner i) α) +
      (-(1 / (1 + η))) • (fun i ↦ empiricalShortfall (Y_inner i) α) := by
    ext i; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hvec, ProbabilityTheory.multipleOlsEstimate_add,
    ProbabilityTheory.multipleOlsEstimate_smul, sub_eq_add_neg, neg_smul]

end AlgorithmLSM

/-! ### Section 4.2: Out-of-Sample Validation Metrics (Eq. (27)–Eq. (30)) -/

section ValidationMetrics

/-- Root mean-squared error $\text{RMSE}_{Z,t} := \big(\frac{1}{M}\sum_{i=1}^M
(Z^{(i)}_t - \widehat{\beta}_{t,N,Z}^\mathsf{T}\mathbf{\Phi}_{t,N}(S^{(i)}_t))^2\big)^{1/2}$
(Eq. (27)). -/
noncomputable def lsmRmse {d N M : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ)
    (S_val : Fin M → Fin d → ℝ) (Z_val : Fin M → ℝ) (β : Fin (N + 1) → ℝ) : ℝ :=
  Real.sqrt ((1 / (M : ℝ)) *
    ∑ i : Fin M, (Z_val i - ∑ j : Fin (N + 1), β j * basisVec Φt N (S_val i) j) ^ 2)

/-- `lsmRmse` is always non-negative. -/
lemma lsmRmse_nonneg {d N M : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ)
    (S_val : Fin M → Fin d → ℝ) (Z_val : Fin M → ℝ) (β : Fin (N + 1) → ℝ) :
    0 ≤ lsmRmse Φt S_val Z_val β :=
  Real.sqrt_nonneg _

/-- Normalized root mean-squared error $\text{NRMSE}_{Z,t} := \text{RMSE}_{Z,t} \cdot
\big(\frac{1}{M}\sum_{i=1}^M (Z^{(i)}_t)^2\big)^{-1/2}$ (Eq. (28)). -/
noncomputable def lsmNrmse {d N M : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ)
    (S_val : Fin M → Fin d → ℝ) (Z_val : Fin M → ℝ) (β : Fin (N + 1) → ℝ) : ℝ :=
  lsmRmse Φt S_val Z_val β * (Real.sqrt ((1 / (M : ℝ)) * ∑ i : Fin M, (Z_val i) ^ 2))⁻¹

/-- `lsmNrmse` is always non-negative. -/
lemma lsmNrmse_nonneg {d N M : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ)
    (S_val : Fin M → Fin d → ℝ) (Z_val : Fin M → ℝ) (β : Fin (N + 1) → ℝ) :
    0 ≤ lsmNrmse Φt S_val Z_val β :=
  mul_nonneg (lsmRmse_nonneg _ _ _ _) (inv_nonneg.mpr (Real.sqrt_nonneg _))

/-- Actual non-default probability
$\text{ANDP}^{(i)}_t := \widehat{F}^{(i)}_t\big((\widehat{\beta}^{(M)}_{t,N,R})^\mathsf{T}
\mathbf{\Phi}_{t,N}(S^{(i)}_t)\big)$ (Eq. (29)). -/
@[expose] noncomputable def lsmAndp {d N n : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ)
    (s_i : Fin d → ℝ) (Y_inner_i : Fin n → ℝ) (β_R : Fin (N + 1) → ℝ) : ℝ :=
  empiricalCdf Y_inner_i (∑ j : Fin (N + 1), β_R j * basisVec Φt N s_i j)

/-- Definitional equality for `lsmAndp`. -/
lemma lsmAndp_def {d N n : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ)
    (s_i : Fin d → ℝ) (Y_inner_i : Fin n → ℝ) (β_R : Fin (N + 1) → ℝ) :
    lsmAndp Φt s_i Y_inner_i β_R =
      empiricalCdf Y_inner_i (∑ j : Fin (N + 1), β_R j * basisVec Φt N s_i j) := rfl

/-- Pointwise evaluation of `lsmAndp`. -/
lemma lsmAndp_apply {d N n : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ)
    (s_i : Fin d → ℝ) (Y_inner_i : Fin n → ℝ) (β_R : Fin (N + 1) → ℝ) :
    lsmAndp Φt s_i Y_inner_i β_R =
      empiricalCdf Y_inner_i (∑ j : Fin (N + 1), β_R j * basisVec Φt N s_i j) := rfl

/-- `lsmAndp` always lies in `[0, 1]`. -/
lemma lsmAndp_mem_Icc {d N n : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ)
    (s_i : Fin d → ℝ) (Y_inner_i : Fin n → ℝ) (β_R : Fin (N + 1) → ℝ) :
    lsmAndp Φt s_i Y_inner_i β_R ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨empiricalCdf_nonneg _ _, empiricalCdf_le_one _ _⟩

/-- Actual return on capital
$\text{AROC}^{(i)}_t := (1 + \eta) E^{(i)}_t \cdot
\big((\widehat{\beta}^{(M)}_{t,N,E})^\mathsf{T}\mathbf{\Phi}_{t,N}(S^{(i)}_t)\big)^{-1}$
(Eq. (30)). -/
noncomputable def lsmAroc {d N : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ)
    (s_i : Fin d → ℝ) (E_i η : ℝ) (β_E : Fin (N + 1) → ℝ) : ℝ :=
  ((1 + η) * E_i) * (∑ j : Fin (N + 1), β_E j * basisVec Φt N s_i j)⁻¹

/-- When the regression prediction matches the realized excess loss $E^{(i)}_t \neq 0$,
$\text{AROC}^{(i)}_t$ equals the target return $1 + \eta$ (Eq. (30)). -/
lemma lsmAroc_eq_one_add_eta_of_exact {d N : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ)
    (s_i : Fin d → ℝ) (E_i η : ℝ) (β_E : Fin (N + 1) → ℝ) (hE : E_i ≠ 0)
    (hexact : ∑ j : Fin (N + 1), β_E j * basisVec Φt N s_i j = E_i) :
    lsmAroc Φt s_i E_i η β_E = 1 + η := by
  unfold lsmAroc
  rw [hexact, mul_assoc, mul_inv_cancel₀ hE, mul_one]

end ValidationMetrics

/-! ### Sections 4.1.1, 4.1.2, 4.2.3 & 4.3: AR(1)-GARCH(1,1) and Life Insurance Models -/

section BenchmarkModels

/-- Parameter bundle $(\alpha_0, \alpha_1, \alpha_2, \alpha_3, \alpha_4)$ for an AR(1)-GARCH(1,1)
liability process (Section 4.1.1). -/
structure Ar1GarchParams where
  /-- Intercept $\alpha_0$ of the AR(1) mean equation. -/
  α₀ : ℝ
  /-- Autoregressive slope $\alpha_1$ of the AR(1) mean equation. -/
  α₁ : ℝ
  /-- Constant variance term $\alpha_2$ of the GARCH(1,1) recursion. -/
  α₂ : ℝ
  /-- Lagged conditional variance weight $\alpha_3$ of the GARCH(1,1) recursion. -/
  α₃ : ℝ
  /-- Lagged squared cash-flow weight $\alpha_4$ of the GARCH(1,1) recursion. -/
  α₄ : ℝ

/-- Benchmark AR(1)-GARCH(1,1) parameter choice $\alpha_0 = 1, \alpha_1 = 1,
\alpha_2 = \alpha_3 = \alpha_4 = 0.1$ (Section 4.2.3). -/
def ar1GarchBenchmarkParams : Ar1GarchParams where
  α₀ := 1
  α₁ := 1
  α₂ := 0.1
  α₃ := 0.1
  α₄ := 0.1

/-- One-step Markov transition $(L_t, \sigma_{t+1}) \mapsto (L_{t+1}, \sigma_{t+2})$ of the
AR(1)-GARCH(1,1) chain given innovation $\epsilon_{t+1}$ (Section 4.1.1). -/
noncomputable def ar1GarchStep (p : Ar1GarchParams) (state : ℝ × ℝ) (ε : ℝ) : ℝ × ℝ :=
  let L_next := p.α₀ + p.α₁ * state.1 + state.2 * ε
  let σ_next := Real.sqrt (max (p.α₂ + p.α₃ * state.2 ^ 2 + p.α₄ * L_next ^ 2) 0)
  (L_next, σ_next)

/-- Multi-period AR(1)-GARCH(1,1) state trajectory starting from $(L_0, \sigma_1) = (0, 1)$
(Section 4.1.1). -/
noncomputable def ar1GarchPath (p : Ar1GarchParams) (T : ℕ) (ε : Fin T → ℝ) :
    Fin (T + 1) → ℝ × ℝ :=
  Fin.induction (0, 1) (fun t st ↦ ar1GarchStep p st (ε t))

/-- Aggregated liability cash flow $L_t = \sum_{i=1}^K L_{t,i}$ for $K$ independent
AR(1)-GARCH(1,1) components (Section 4.1.1, where $K = 10$). -/
noncomputable def ar1GarchSumCashFlow {K T : ℕ} (p : Fin K → Ar1GarchParams)
    (ε : Fin K → Fin T → ℝ) (t : Fin T) : ℝ :=
  ∑ i : Fin K, (ar1GarchPath (p i) T (ε i) t.succ).1

/-- **Closed-form single-step AR(1)-GARCH(1,1) valuation identity (Section 4.3, p. 17)**: for any
cash-invariant and positively homogeneous one-step monetary utility functional $\phi_t$,
$$\phi_t(\alpha_0 + \alpha_1 L_t + \sigma_{t+1}\epsilon_{t+1}) =^{\text{a.s.}}
  \alpha_0 + \alpha_1 L_t + \sigma_{t+1}\phi_t(\epsilon_{t+1})$$
whenever $\alpha_0 + \alpha_1 L_t \in L^2(\mathcal{H}_t)$ and $\sigma_{t+1} > 0$ is constant. -/
theorem ar1Garch_oneStep_phiValue_eq {Ω : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {mHt mHt1 : MeasurableSpace Ω}
    {φt : (Ω → ℝ) → (Ω → ℝ)}
    (hcash : ∀ {Y A : Ω → ℝ}, InCondL2 P mHt1 Y → InCondL2 P mHt A →
      φt (Y + A) =ᵐ[P] φt Y + A)
    (hpos_hom : ∀ {c : ℝ} {Y : Ω → ℝ}, 0 < c → InCondL2 P mHt1 Y →
      φt (c • Y) =ᵐ[P] c • φt Y)
    {α₀ α₁ σ_next : ℝ} (hσ : 0 < σ_next)
    {Lt ε : Ω → ℝ} (hLt : InCondL2 P mHt Lt) (hε : InCondL2 P mHt1 ε) :
    φt (fun ω ↦ α₀ + α₁ * Lt ω + σ_next * ε ω) =ᵐ[P]
      fun ω ↦ α₀ + α₁ * Lt ω + σ_next * φt ε ω := by
  have hconst : InCondL2 P mHt (fun _ ↦ α₀) :=
    ⟨aestronglyMeasurable_const, memLp_const α₀⟩
  have hA : InCondL2 P mHt (fun ω ↦ α₀ + α₁ * Lt ω) :=
    hconst.add (hLt.const_smul α₁)
  have hY : InCondL2 P mHt1 (σ_next • ε) := hε.const_smul σ_next
  have hdecomp : (fun ω ↦ α₀ + α₁ * Lt ω + σ_next * ε ω) =
      (σ_next • ε) + (fun ω ↦ α₀ + α₁ * Lt ω) := by
    ext ω; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hdecomp]
  filter_upwards [hcash hY hA, hpos_hom hσ hε] with ω h1 h2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
  rw [h1, h2]
  ring

private lemma condQuantile_add_aestronglyMeasurable_ae_eq {Ω : Type*} {m0 : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0)
    {Z c : Ω → ℝ} (hZ : AEMeasurable Z P) (hc : AEStronglyMeasurable[mHt] c P)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    condQuantile P mHt (Z + c) u =ᵐ[P] fun ω ↦ condQuantile P mHt Z u ω + c ω := by
  let Z' : Ω → ℝ := hZ.mk Z
  let c' : Ω → ℝ := hc.mk c
  have hc'_sm : StronglyMeasurable[mHt] c' := hc.stronglyMeasurable_mk
  have hlawZC : condLaw P mHt (Z + c) = condLaw P mHt (Z' + c') :=
    condLaw_congr_ae P mHt (hZ.ae_eq_mk.add hc.ae_eq_mk)
  have hlawZ : condLaw P mHt Z = condLaw P mHt Z' := condLaw_congr_ae P mHt hZ.ae_eq_mk
  have hrat : ∀ q : ℚ, ∀ᵐ ω ∂P,
      cdf (condLaw P mHt (Z' + c') ω) (q : ℝ) =
        cdf (condLaw P mHt Z' ω) ((q : ℝ) - c' ω) := fun q ↦ by
    have h1 := condDistrib_ae_eq_condExp (μ := P) (mβ := mHt) (id_measurable_of_le hm)
      (hZ.measurable_mk.add (hc'_sm.mono hm).measurable) measurableSet_Iic (s := Set.Iic (q : ℝ))
    let f : Ω × ℝ → ℝ := fun p ↦ if p.2 ≤ (q : ℝ) - c' p.1 then 1 else 0
    have hf_sm : @StronglyMeasurable (Ω × ℝ) ℝ _ (mHt.prod Real.measurableSpace) f :=
      stronglyMeasurable_const.ite (measurableSet_le measurable_snd
        (measurable_const.sub (@Measurable.comp (Ω × ℝ) Ω ℝ
          (mHt.prod Real.measurableSpace) mHt Real.measurableSpace
          c' Prod.fst hc'_sm.measurable measurable_fst))) stronglyMeasurable_const
    have hf_int : Integrable (fun ω ↦ f (ω, Z' ω)) P :=
      Integrable.of_bound ((hf_sm.mono (MeasurableSpace.prod_mono hm le_rfl)).comp_measurable
        (measurable_id.prodMk hZ.measurable_mk)).aestronglyMeasurable 1
        (ae_of_all P fun _ ↦ by dsimp [f]; split_ifs <;> norm_num)
    have h2 := condExp_prod_ae_eq_integral_condDistrib (μ := P) (mβ := mHt)
      (id_measurable_of_le hm) hZ.measurable_mk.aemeasurable hf_sm hf_int
    have hce_eq : P[((Z' + c') ⁻¹' Set.Iic (q : ℝ)).indicator (fun _ ↦ (1 : ℝ)) | mHt] =
        P[fun ω ↦ f (ω, Z' ω) | mHt] := by
      congr 1; ext ω
      simp only [f, Set.indicator, Set.mem_preimage, Pi.add_apply, Set.mem_Iic, le_sub_iff_add_le]
    simp only [MeasurableSpace.comap_id, id_eq] at h1 h2
    rw [hce_eq] at h1
    filter_upwards [h1, h2] with ω hω1 hω2
    rw [cdf_eq_real, condLaw_def, hω1, hω2]
    have hset : ∀ y : ℝ, f (ω, y) = (Set.Iic ((q : ℝ) - c' ω)).indicator (fun _ ↦ (1 : ℝ)) y := by
      intro y; by_cases hle : y ≤ (q : ℝ) - c' ω <;> simp [f, Set.indicator, hle]
    simp_rw [hset]
    rw [integral_indicator_const (1 : ℝ) measurableSet_Iic, smul_eq_mul, mul_one,
      ← cdf_eq_real, ← condLaw_def]
  filter_upwards [ae_all_iff.mpr hrat, hc.ae_eq_mk] with ω hω hc_ω
  have hcdf_all : ∀ x : ℝ,
      cdf (condLaw P mHt (Z' + c') ω) x = cdf (condLaw P mHt Z' ω) (x - c' ω) := fun x ↦ by
    obtain ⟨s, hs⟩ := rat_seq_tendsto_nhdsWithin_Ioi x
    have hs_ici : Tendsto (fun n ↦ (s n : ℝ)) atTop (𝓝[≥] x) :=
      hs.mono_right (nhdsWithin_mono x Set.Ioi_subset_Ici_self)
    have hs_shift : Tendsto (fun n ↦ (s n : ℝ) - c' ω) atTop (𝓝[≥] (x - c' ω)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(tendsto_nhdsWithin_iff.mp hs_ici).1.sub tendsto_const_nhds,
        (tendsto_nhdsWithin_iff.mp hs_ici).2.mono fun n hn ↦ by
          simp only [Set.mem_Ici] at hn ⊢; linarith⟩
    exact tendsto_nhds_unique
      (((cdf (condLaw P mHt (Z' + c') ω)).right_continuous x).tendsto.comp hs_ici)
      ((((cdf (condLaw P mHt Z' ω)).right_continuous (x - c' ω)).tendsto.comp hs_shift).congr
        fun n ↦ (hω (s n)).symm)
  rw [condQuantile_def, condQuantile_def, hlawZC, hlawZ, hc_ω]
  refine le_antisymm ?_ ?_
  · rw [Measure.quantile_le_iff _ hu.1 hu.2, hcdf_all, add_sub_cancel_right]
    exact Measure.le_cdf_quantile _ hu.2
  · rw [← le_sub_iff_add_le, Measure.quantile_le_iff _ hu.1 hu.2, ← hcdf_all]
    exact Measure.le_cdf_quantile _ hu.2

/-- **Conditional cash-translation equivariance of `condCostOfCapitalVaR`**: for
`AEMeasurable Y P`, `AEStronglyMeasurable[mHt] A P`, `η : ℝ`, and `α ∈ (0, 1)`,
$$\phi_{t,\alpha}(Y + A) =^{\text{a.s.}} \phi_{t,\alpha}(Y) + A.$$ -/
theorem condCostOfCapitalVaR_add_ae_eq {Ω : Type*} {m0 : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0)
    (η : ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {Y A : Ω → ℝ} (hY : AEMeasurable Y P) (hA : AEStronglyMeasurable[mHt] A P) :
    condCostOfCapitalVaR P mHt η α (Y + A) =ᵐ[P]
      fun ω ↦ condCostOfCapitalVaR P mHt η α Y ω + A ω := by
  have h1α : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hq := condQuantile_add_aestronglyMeasurable_ae_eq P hm hY hA h1α
  have hce :
      P[fun ω' ↦ max (condVaR P mHt (-(Y + A)) α ω' - (Y + A) ω') 0 | mHt] =ᵐ[P]
        P[fun ω' ↦ max (condVaR P mHt (-Y) α ω' - Y ω') 0 | mHt] := by
    refine condExp_congr_ae ?_
    filter_upwards [hq] with ω hω
    simp only [condVaR_neg, Pi.add_apply] at hω ⊢
    rw [hω]
    ring_nf
  filter_upwards [hq, hce] with ω hω1 hω2
  simp only [condCostOfCapitalVaR_def]
  rw [hω2]
  simp only [condVaR_neg] at hω1 ⊢
  rw [hω1]
  ring

/-- **Conditional positive homogeneity of `condQuantile`**: for `AEStronglyMeasurable[mHt] σ P`
with `∀ᵐ ω ∂P, 0 < σ ω`, `AEMeasurable Y P`, and `u ∈ (0, 1)`,
$$F^{-1}_{t,\sigma Y}(u) =^{\text{a.s.}} \sigma \cdot F^{-1}_{t,Y}(u).$$ -/
theorem condQuantile_cond_pos_hom {Ω : Type*} {m0 : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0)
    {σ Y : Ω → ℝ} (hσ_meas : AEStronglyMeasurable[mHt] σ P) (hσ_pos : ∀ᵐ ω ∂P, 0 < σ ω)
    (hY : AEMeasurable Y P) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    condQuantile P mHt (fun ω ↦ σ ω * Y ω) u =ᵐ[P]
      fun ω ↦ σ ω * condQuantile P mHt Y u ω := by
  let σ_mk : Ω → ℝ := hσ_meas.mk σ
  have hσ_mk_sm : StronglyMeasurable[mHt] σ_mk := hσ_meas.stronglyMeasurable_mk
  let σ' : Ω → ℝ := fun ω ↦ if 0 < σ_mk ω then σ_mk ω else 1
  have hσ'_pos : ∀ ω : Ω, 0 < σ' ω := fun ω ↦ by
    dsimp [σ']
    split_ifs with h
    · exact h
    · norm_num
  have hσ'_sm : StronglyMeasurable[mHt] σ' := by
    have hlt : @MeasurableSet Ω mHt {ω | (0 : ℝ) < σ_mk ω} :=
      hσ_mk_sm.measurable measurableSet_Ioi
    exact (hσ_mk_sm.measurable.ite hlt (@measurable_const ℝ Ω _ mHt 1)).stronglyMeasurable
  have hσ'_meas0 : @Measurable Ω ℝ m0 Real.measurableSpace σ' := (hσ'_sm.mono hm).measurable
  have hσ_ae : σ =ᵐ[P] σ' := by
    filter_upwards [hσ_meas.ae_eq_mk, hσ_pos] with ω hmk hpos
    dsimp [σ', σ_mk] at hmk ⊢
    split_ifs with h
    · exact hmk
    · exact absurd (hmk ▸ hpos) h
  let Y' : Ω → ℝ := hY.mk Y
  have hY'_meas : @Measurable Ω ℝ m0 Real.measurableSpace Y' := hY.measurable_mk
  have hσY_ae : (fun ω ↦ σ ω * Y ω) =ᵐ[P] fun ω ↦ σ' ω * Y' ω := hσ_ae.mul hY.ae_eq_mk
  have hlaw_prod : condLaw P mHt (fun ω ↦ σ ω * Y ω) = condLaw P mHt (σ' * Y') :=
    condLaw_congr_ae P mHt hσY_ae
  have hlaw_Y : condLaw P mHt Y = condLaw P mHt Y' := condLaw_congr_ae P mHt hY.ae_eq_mk
  have hrat : ∀ q : ℚ, ∀ᵐ ω ∂P,
      cdf (condLaw P mHt (σ' * Y') ω) (q : ℝ) =
        cdf (condLaw P mHt Y' ω) ((q : ℝ) / σ' ω) := fun q ↦ by
    have h1 := condDistrib_ae_eq_condExp (μ := P) (mβ := mHt) (id_measurable_of_le hm)
      (hσ'_meas0.mul hY'_meas) measurableSet_Iic (s := Set.Iic (q : ℝ))
    let f : Ω × ℝ → ℝ := fun p ↦ if p.2 ≤ (q : ℝ) / σ' p.1 then 1 else 0
    have hf_sm : @StronglyMeasurable (Ω × ℝ) ℝ _ (mHt.prod Real.measurableSpace) f :=
      stronglyMeasurable_const.ite (measurableSet_le measurable_snd
        (measurable_const.div (@Measurable.comp (Ω × ℝ) Ω ℝ
          (mHt.prod Real.measurableSpace) mHt Real.measurableSpace
          σ' Prod.fst hσ'_sm.measurable measurable_fst))) stronglyMeasurable_const
    have hf_int : Integrable (fun ω ↦ f (ω, Y' ω)) P :=
      Integrable.of_bound ((hf_sm.mono (MeasurableSpace.prod_mono hm le_rfl)).comp_measurable
        (measurable_id.prodMk hY'_meas)).aestronglyMeasurable 1
        (ae_of_all P fun _ ↦ by dsimp [f]; split_ifs <;> norm_num)
    have h2 := condExp_prod_ae_eq_integral_condDistrib (μ := P) (mβ := mHt)
      (id_measurable_of_le hm) hY'_meas.aemeasurable hf_sm hf_int
    have hce_eq :
        P[((σ' * Y') ⁻¹' Set.Iic (q : ℝ)).indicator (fun _ ↦ (1 : ℝ)) | mHt] =
          P[fun ω ↦ f (ω, Y' ω) | mHt] := by
      congr 1; ext ω
      simp only [f, Set.indicator, Set.mem_preimage, Pi.mul_apply, Set.mem_Iic]
      have hiff : σ' ω * Y' ω ≤ (q : ℝ) ↔ Y' ω ≤ (q : ℝ) / σ' ω := by
        rw [mul_comm, ← le_div_iff₀ (hσ'_pos ω)]
      by_cases hle : Y' ω ≤ (q : ℝ) / σ' ω
      · simp [hle, hiff.mpr hle]
      · have hnot : ¬ σ' ω * Y' ω ≤ (q : ℝ) := fun h ↦ hle (hiff.mp h)
        simp [hle, hnot]
    simp only [MeasurableSpace.comap_id, id_eq] at h1 h2
    rw [hce_eq] at h1
    filter_upwards [h1, h2] with ω hω1 hω2
    rw [cdf_eq_real, condLaw_def, hω1, hω2]
    have hset : ∀ y : ℝ, f (ω, y) = (Set.Iic ((q : ℝ) / σ' ω)).indicator (fun _ ↦ (1 : ℝ)) y := by
      intro y; by_cases hle : y ≤ (q : ℝ) / σ' ω <;> simp [f, Set.indicator, hle]
    simp_rw [hset]
    rw [integral_indicator_const (1 : ℝ) measurableSet_Iic, smul_eq_mul, mul_one,
      ← cdf_eq_real, ← condLaw_def]
  filter_upwards [ae_all_iff.mpr hrat, hσ_ae] with ω hω hσ_ω
  have hcdf_all : ∀ x : ℝ,
      cdf (condLaw P mHt (σ' * Y') ω) x =
        cdf (condLaw P mHt Y' ω) (x / σ' ω) := fun x ↦ by
    obtain ⟨s, hs⟩ := rat_seq_tendsto_nhdsWithin_Ioi x
    have hs_ici : Tendsto (fun n ↦ (s n : ℝ)) atTop (𝓝[≥] x) :=
      hs.mono_right (nhdsWithin_mono x Set.Ioi_subset_Ici_self)
    have hs_div : Tendsto (fun n ↦ (s n : ℝ) / σ' ω) atTop (𝓝[≥] (x / σ' ω)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(tendsto_nhdsWithin_iff.mp hs_ici).1.div_const (σ' ω),
         (tendsto_nhdsWithin_iff.mp hs_ici).2.mono fun n hn ↦ by
           simp only [Set.mem_Ici] at hn ⊢
           exact div_le_div_of_nonneg_right hn (hσ'_pos ω).le⟩
    exact tendsto_nhds_unique
      (((cdf (condLaw P mHt (σ' * Y') ω)).right_continuous x).tendsto.comp hs_ici)
      ((((cdf (condLaw P mHt Y' ω)).right_continuous (x / σ' ω)).tendsto.comp hs_div).congr
        fun n ↦ (hω (s n)).symm)
  rw [condQuantile_def, condQuantile_def, hlaw_prod, hlaw_Y, hσ_ω]
  refine le_antisymm ?_ ?_
  · rw [Measure.quantile_le_iff _ hu.1 hu.2, hcdf_all,
      mul_div_cancel_left₀ _ (hσ'_pos ω).ne']
    exact Measure.le_cdf_quantile _ hu.2
  · rw [mul_comm, ← le_div_iff₀ (hσ'_pos ω), Measure.quantile_le_iff _ hu.1 hu.2, ← hcdf_all]
    exact Measure.le_cdf_quantile _ hu.2

/-- **Conditional positive homogeneity of `condVaR`**: for `AEStronglyMeasurable[mHt] σ P`
with `∀ᵐ ω ∂P, 0 < σ ω`, `AEMeasurable Y P`, and `α ∈ (0, 1)`,
$$\mathrm{VaR}_{t,\alpha}(-(\sigma Y)) =^{\text{a.s.}} \sigma \cdot \mathrm{VaR}_{t,\alpha}(-Y).$$
-/
theorem condVaR_neg_cond_pos_hom {Ω : Type*} {m0 : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0)
    {σ Y : Ω → ℝ} (hσ_meas : AEStronglyMeasurable[mHt] σ P) (hσ_pos : ∀ᵐ ω ∂P, 0 < σ ω)
    (hY : AEMeasurable Y P) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (fun ω ↦ condVaR P mHt (-(fun ω' ↦ σ ω' * Y ω')) α ω) =ᵐ[P]
      fun ω ↦ σ ω * condVaR P mHt (-Y) α ω := by
  have h1α : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  filter_upwards [condQuantile_cond_pos_hom P hm hσ_meas hσ_pos hY h1α] with ω hω
  simpa only [condVaR_neg] using hω

/-- **Conditional positive homogeneity of `condCostOfCapitalVaR`** (Section 4.3): for an
$\mathcal{H}_t$-measurable positive volatility `σ` (`∀ᵐ ω ∂P, 0 < σ ω`), `η : ℝ`,
`α ∈ (0, 1)`, and integrable `Y` and `σ * Y`,
$$\phi_{t,\alpha}(\sigma Y) =^{\text{a.s.}} \sigma \cdot \phi_{t,\alpha}(Y).$$ -/
theorem condCostOfCapitalVaR_cond_pos_hom {Ω : Type*} {m0 : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0)
    (η : ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {σ Y : Ω → ℝ}
    (hσ_meas : AEStronglyMeasurable[mHt] σ P) (hσ_pos : ∀ᵐ ω ∂P, 0 < σ ω)
    (hY : Integrable Y P) (hσY : Integrable (fun ω ↦ σ ω * Y ω) P) :
    condCostOfCapitalVaR P mHt η α (fun ω ↦ σ ω * Y ω) =ᵐ[P]
      fun ω ↦ σ ω * condCostOfCapitalVaR P mHt η α Y ω := by
  let R_Y : Ω → ℝ := fun ω ↦ condVaR P mHt (-Y) α ω
  let R_σY : Ω → ℝ := fun ω ↦ condVaR P mHt (-(fun ω' ↦ σ ω' * Y ω')) α ω
  let g : Ω → ℝ := fun ω ↦ max (R_Y ω - Y ω) 0
  let g_σ : Ω → ℝ := fun ω ↦ max (R_σY ω - σ ω * Y ω) 0
  have hR_eq : R_σY =ᵐ[P] fun ω ↦ σ ω * R_Y ω :=
    condVaR_neg_cond_pos_hom P hm hσ_meas hσ_pos hY.aemeasurable hα
  have hg_eq : g_σ =ᵐ[P] σ * g := by
    filter_upwards [hR_eq, hσ_pos] with ω hR hσ0
    simp only [g_σ, g, Pi.mul_apply]
    rw [hR, ← mul_sub]
    rcases le_total (R_Y ω - Y ω) 0 with hle | hge
    · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hσ0.le hle), max_eq_right hle, mul_zero]
    · rw [max_eq_left (mul_nonneg hσ0.le hge), max_eq_left hge]
  have hR_Y_int : Integrable R_Y P := condVaR_neg_integrable P hm hY hα
  have hR_σY_int : Integrable R_σY P := by
    have h := condVaR_neg_integrable P hm hσY hα
    simpa only [R_σY] using h
  have hg_int : Integrable g P := (hR_Y_int.sub hY).pos_part
  have hg_σ_int : Integrable g_σ P := (hR_σY_int.sub hσY).pos_part
  have hσg_int : Integrable (σ * g) P := hg_σ_int.congr hg_eq
  have hce_eq : P[g_σ | mHt] =ᵐ[P] P[σ * g | mHt] := condExp_congr_ae hg_eq
  have hce_pull : P[σ * g | mHt] =ᵐ[P] σ * P[g | mHt] :=
    condExp_mul_of_aestronglyMeasurable_left hσ_meas hσg_int hg_int
  filter_upwards [hR_eq, hce_eq, hce_pull] with ω hR hce1 hce2
  simp only [condCostOfCapitalVaR_def]
  have hceω : P[g_σ | mHt] ω = σ ω * P[g | mHt] ω := by
    calc P[g_σ | mHt] ω = P[σ * g | mHt] ω := hce1
      _ = (σ * P[g | mHt]) ω := hce2
      _ = σ ω * P[g | mHt] ω := rfl
  change R_σY ω - 1 / (1 + η) * P[g_σ | mHt] ω =
    σ ω * (R_Y ω - 1 / (1 + η) * P[g | mHt] ω)
  rw [hR, hceω]
  ring

/-- **Determinism of `condCostOfCapitalVaR` under independence (Section 4.3)**: if `ε ∈ L¹(ℙ)`
is independent of $\mathcal{H}_t$, then $\phi_{t,\alpha}(\epsilon)$ is almost surely equal
to a deterministic constant. -/
theorem condCostOfCapitalVaR_ae_eq_const_of_indep {Ω : Type*} {m0 : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0)
    (η : ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {ε : Ω → ℝ} (hε : Integrable ε P)
    (hindep : Indep mHt (MeasurableSpace.comap ε Real.measurableSpace) P) :
    ∃ c : ℝ, condCostOfCapitalVaR P mHt η α ε =ᵐ[P] fun _ ↦ c := by
  have h1α : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  let ε' : Ω → ℝ := hε.aemeasurable.mk ε
  have hε'_meas : @Measurable Ω ℝ m0 Real.measurableSpace ε' := hε.aemeasurable.measurable_mk
  have hε_ae : ε =ᵐ[P] ε' := hε.aemeasurable.ae_eq_mk
  have hindep' : Indep mHt (MeasurableSpace.comap ε' Real.measurableSpace) P := by
    rw [Indep_iff]
    rw [Indep_iff] at hindep
    rintro t1 t2 ht1 ⟨s, hs, rfl⟩
    have ht2_ae : (ε' ⁻¹' s : Set Ω) =ᵐ[P] ε ⁻¹' s := hε_ae.symm.preimage s
    have hinter_ae : (t1 ∩ ε' ⁻¹' s : Set Ω) =ᵐ[P] t1 ∩ ε ⁻¹' s := by
      filter_upwards [ht2_ae] with ω hω
      rw [Set.mem_inter_iff, Set.mem_inter_iff, hω]
    rw [measure_congr hinter_ae, measure_congr ht2_ae]
    exact hindep t1 (ε ⁻¹' s) ht1 ⟨s, hs, rfl⟩
  let ν : Measure ℝ := @Measure.map Ω ℝ m0 Real.measurableSpace ε' P
  have hprob_ν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hε'_meas.aemeasurable).mpr inferInstance
  let r₀ : ℝ := ν.quantile (1 - α)
  have hrat : ∀ q : ℚ, ∀ᵐ ω ∂P,
      cdf (condLaw P mHt ε' ω) (q : ℝ) = cdf ν (q : ℝ) := fun q ↦ by
    have h1 := condDistrib_ae_eq_condExp (μ := P) (mβ := mHt) (id_measurable_of_le hm)
      hε'_meas measurableSet_Iic (s := Set.Iic (q : ℝ))
    let g_q : Ω → ℝ := (ε' ⁻¹' Set.Iic (q : ℝ)).indicator (fun _ ↦ (1 : ℝ))
    have hgq_sm : StronglyMeasurable[MeasurableSpace.comap ε' Real.measurableSpace] g_q :=
      stronglyMeasurable_const.indicator ⟨Set.Iic (q : ℝ), measurableSet_Iic, rfl⟩
    have h2 := condExp_indep_eq hε'_meas.comap_le hm hgq_sm hindep'.symm
    have hint_eq : ∫ ω, g_q ω ∂P = cdf ν (q : ℝ) := by
      dsimp [g_q]
      rw [integral_indicator_const (1 : ℝ) (hε'_meas measurableSet_Iic), smul_eq_mul, mul_one,
        cdf_eq_real, measureReal_def, measureReal_def,
        @Measure.map_apply Ω ℝ m0 Real.measurableSpace P ε' hε'_meas (Set.Iic (q : ℝ))
          measurableSet_Iic]
    filter_upwards [h1, h2] with ω hω1 hω2
    simp only [MeasurableSpace.comap_id, id_eq] at hω1
    rw [cdf_eq_real, condLaw_def, hω1, hω2, hint_eq]
  have hlaw_ε : condLaw P mHt ε = condLaw P mHt ε' := condLaw_congr_ae P mHt hε_ae
  have hvar_ae : (fun ω ↦ condVaR P mHt (-ε) α ω) =ᵐ[P] fun _ ↦ r₀ := by
    filter_upwards [ae_all_iff.mpr hrat] with ω hω
    have hcdf_all : ∀ x : ℝ, cdf (condLaw P mHt ε' ω) x = cdf ν x := fun x ↦ by
      obtain ⟨s, hs⟩ := rat_seq_tendsto_nhdsWithin_Ioi x
      have hs_ici : Tendsto (fun n ↦ (s n : ℝ)) atTop (𝓝[≥] x) :=
        hs.mono_right (nhdsWithin_mono x Set.Ioi_subset_Ici_self)
      exact tendsto_nhds_unique
        (((cdf (condLaw P mHt ε' ω)).right_continuous x).tendsto.comp hs_ici)
        (((cdf ν).right_continuous x).tendsto.comp hs_ici |>.congr
          fun n ↦ (hω (s n)).symm)
    rw [condVaR_neg, condQuantile_def, hlaw_ε]
    refine le_antisymm ?_ ?_
    · rw [Measure.quantile_le_iff _ h1α.1 h1α.2, hcdf_all]
      exact Measure.le_cdf_quantile _ h1α.2
    · rw [Measure.quantile_le_iff _ h1α.1 h1α.2, ← hcdf_all]
      exact Measure.le_cdf_quantile _ h1α.2
  let hfun : Ω → ℝ := fun ω' ↦ max (r₀ - ε' ω') 0
  have hfun_sm : StronglyMeasurable[MeasurableSpace.comap ε' Real.measurableSpace] hfun :=
    ((measurable_const.sub (comap_measurable ε')).sup measurable_const).stronglyMeasurable
  have hce_congr :
      P[fun ω' ↦ max (condVaR P mHt (-ε) α ω' - ε ω') 0 | mHt] =ᵐ[P] P[hfun | mHt] := by
    refine condExp_congr_ae ?_
    filter_upwards [hvar_ae, hε_ae] with ω hR hεω
    dsimp [hfun]
    rw [hR, hεω]
  have hce_indep : P[hfun | mHt] =ᵐ[P] fun _ ↦ ∫ ω', hfun ω' ∂P :=
    condExp_indep_eq hε'_meas.comap_le hm hfun_sm hindep'.symm
  refine ⟨r₀ - (1 / (1 + η)) * ∫ ω', hfun ω' ∂P, ?_⟩
  filter_upwards [hvar_ae, hce_congr, hce_indep] with ω hR hce1 hce2
  simp only [condCostOfCapitalVaR_def]
  rw [hR, hce1, hce2]

/-- **Full closed-form AR(1)-GARCH(1,1) valuation under conditional VaR cost-of-capital
(Section 4.3, p. 17)**: for an $\mathcal{H}_t$-measurable positive volatility
$\sigma_{t+1} >^{\text{a.s.}} 0$, $L_t \in L^2(\mathcal{H}_t)$, and innovation
$\epsilon_{t+1} \in L^2(\mathcal{H}_{t+1})$ independent of $\mathcal{H}_t$ with
$\sigma_{t+1}\epsilon_{t+1} \in L^2(\mathcal{H}_{t+1})$, there exists a deterministic constant
$c \in \mathbb{R}$ such that
$$\phi_{t,\alpha}(\alpha_0 + \alpha_1 L_t + \sigma_{t+1}\epsilon_{t+1}) =^{\text{a.s.}}
  \alpha_0 + \alpha_1 L_t + \sigma_{t+1} c.$$ -/
theorem condCostOfCapitalVaR_ar1Garch_oneStep {Ω : Type*} {m0 : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {mHt mHt1 : MeasurableSpace Ω} (hm : mHt ≤ m0)
    (η : ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (α₀ α₁ : ℝ) {Lt σ_next ε : Ω → ℝ}
    (hLt : InCondL2 P mHt Lt)
    (hσ_meas : AEStronglyMeasurable[mHt] σ_next P) (hσ_pos : ∀ᵐ ω ∂P, 0 < σ_next ω)
    (hε : InCondL2 P mHt1 ε) (hσε : InCondL2 P mHt1 (fun ω ↦ σ_next ω * ε ω))
    (hindep : Indep mHt (MeasurableSpace.comap ε Real.measurableSpace) P) :
    ∃ c : ℝ,
      condCostOfCapitalVaR P mHt η α (fun ω ↦ α₀ + α₁ * Lt ω + σ_next ω * ε ω) =ᵐ[P]
        fun ω ↦ α₀ + α₁ * Lt ω + σ_next ω * c := by
  obtain ⟨c, hc⟩ :=
    condCostOfCapitalVaR_ae_eq_const_of_indep P hm η hα (hε.2.integrable one_le_two) hindep
  refine ⟨c, ?_⟩
  let A : Ω → ℝ := fun ω ↦ α₀ + α₁ * Lt ω
  let Y : Ω → ℝ := fun ω ↦ σ_next ω * ε ω
  have hA_meas : AEStronglyMeasurable[mHt] A P :=
    aestronglyMeasurable_const.add (hLt.1.const_mul α₁)
  have hY_aem : AEMeasurable Y P := hσε.2.aestronglyMeasurable.aemeasurable
  have hadd : (fun ω ↦ α₀ + α₁ * Lt ω + σ_next ω * ε ω) = Y + A := by
    ext ω
    simp only [Y, A, Pi.add_apply]
    ring
  have htrans := condCostOfCapitalVaR_add_ae_eq P hm η hα hY_aem hA_meas
  have hhom := condCostOfCapitalVaR_cond_pos_hom P hm η hα hσ_meas hσ_pos
    (hε.2.integrable one_le_two) (hσε.2.integrable one_le_two)
  rw [hadd]
  filter_upwards [htrans, hhom, hc] with ω h1 h2 h3
  dsimp only [A, Y] at h1 h2 h3 ⊢
  rw [h1, h2, h3]
  ring

/-- Makeham force of mortality $\mu_x := 0.001 + 0.000012 \exp(0.101314 x)$ corresponding to the
Swedish M90 table for males (Section 4.2.3). -/
noncomputable def makehamForce (x : ℝ) : ℝ :=
  0.001 + 0.000012 * Real.exp (0.101314 * x)

/-- `makehamForce` is strictly positive for all ages `x`. -/
lemma makehamForce_pos (x : ℝ) : 0 < makehamForce x := by
  unfold makehamForce
  have hexp : 0 < Real.exp (0.101314 * x) := Real.exp_pos _
  linarith

/-- One-year survival probability $p_a = \exp\big(-\int_a^{a+1} \mu_x\,\mathrm{d}x\big)$ under
the Makeham mortality law (Section 4.2.3). -/
noncomputable def makehamSurvivalProb (a : ℕ) : ℝ :=
  Real.exp (- ∫ x in (a : ℝ)..((a + 1 : ℕ) : ℝ), makehamForce x)

/-- Parameter specification for the $k$-cohort unit-linked life insurance model
(Section 4.1.2). -/
structure LifeInsuranceParams (k : ℕ) where
  /-- Guaranteed minimum death benefit $D^*$. -/
  dStar : ℝ
  /-- Guaranteed minimum survival benefit $S^*$. -/
  sStar : ℝ
  /-- Nominal asset-backing share $c$ held per insured individual. -/
  c : ℝ
  /-- Initial ages $(a_1, \dots, a_k)$ at $t = 0$. -/
  initAge : Fin k → ℕ
  /-- Initial cohort sizes $(n_1, \dots, n_k)$ at $t = 0$. -/
  initSize : Fin k → ℕ

/-- Small life insurance model ($k = 4$ cohorts, starting ages $50, 60, 70, 80$, $D^* = 100$,
$S^* = 110$, Section 4.2.3). -/
def smallLifeInsuranceParams (c : ℝ) (initSize : Fin 4 → ℕ) : LifeInsuranceParams 4 where
  dStar := 100
  sStar := 110
  c := c
  initAge := ![50, 60, 70, 80]
  initSize := initSize

/-- Large life insurance model ($k = 10$ cohorts, starting ages $40, 45, \dots, 85$, $D^* = 100$,
$S^* = 110$, Section 4.2.3). -/
def largeLifeInsuranceParams (c : ℝ) (initSize : Fin 10 → ℕ) : LifeInsuranceParams 10 where
  dStar := 100
  sStar := 110
  c := c
  initAge := fun i ↦ 40 + 5 * i.val
  initSize := initSize

/-- Liability cash flow $L_t$ of the $k$-cohort unit-linked life insurance portfolio at time
$t \in \{1, \dots, T\}$ (Section 4.1.2). -/
def lifeInsuranceCashFlow {k T : ℕ} (p : LifeInsuranceParams k)
    (Y_val F_val : Fin (T + 1) → ℝ) (N_alive : Fin (T + 1) → Fin k → ℕ) (t : Fin T) : ℝ :=
  let deaths : ℝ := ∑ i : Fin k, ((N_alive t.succ i : ℝ) - (N_alive t.castSucc i : ℝ))
  let survivors : ℝ := ∑ i : Fin k, (N_alive t.succ i : ℝ)
  (max p.dStar (F_val t.succ) - p.c * Y_val t.succ) * deaths +
    (if t.succ = Fin.last T then (max p.sStar (F_val t.succ) - p.c * Y_val t.succ) * survivors
      else 0)

/-- State-dependent cohort mortality mean $\mu_{t+1} := \sum_{i=1}^k N^i_t p^i_{t+1}$,
standard deviation $\sigma_{t+1} := \big(\sum_{i=1}^k N^i_t p^i_{t+1}(1 - p^i_{t+1})\big)^{1/2}$,
and total alive $N_t := \sum_{i=1}^k N^i_t$ used as basis features in Section 4.2.2. -/
noncomputable def cohortMortalityFeatures {k : ℕ} (N_t : Fin k → ℕ) (p_death : Fin k → ℝ) :
    ℝ × ℝ × ℝ :=
  (∑ i : Fin k, (N_t i : ℝ) * p_death i,
   Real.sqrt (∑ i : Fin k, (N_t i : ℝ) * p_death i * (1 - p_death i)),
   ∑ i : Fin k, (N_t i : ℝ))

end BenchmarkModels

/-! ### Section 3.2 Counterexamples and Joint Intended-Domain Non-Vacuity Witness -/

section CounterexamplesAndWitness

/-- Fair-coin probability measure on `Bool` assigning probability `1/2` to `false` and `true`. -/
noncomputable def fairCoinBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.count

/-- `fairCoinBoolMeasure` is a probability measure. -/
instance instIsProbabilityMeasure_fairCoinBoolMeasure :
    IsProbabilityMeasure fairCoinBoolMeasure where
  measure_univ := by
    have huniv : (Set.univ : Set Bool) = {false} ∪ {true} := by ext b; cases b <;> simp
    rw [fairCoinBoolMeasure, smul_apply, smul_eq_mul, huniv,
      measure_union (by simp) (measurableSet_singleton true),
      Measure.count_singleton, Measure.count_singleton]
    change (1 / 2 : ℝ≥0∞) * (1 + 1) = 1
    norm_num
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- Under `fairCoinBoolMeasure`, every almost-everywhere property holds at every `b : Bool`. -/
lemma fairCoinBool_ae_all {P : Bool → Prop} (h : ∀ᵐ b ∂fairCoinBoolMeasure, P b) (b : Bool) :
    P b := by
  have hpos_atom : fairCoinBoolMeasure {b} ≠ 0 := by
    rw [fairCoinBoolMeasure, smul_apply, Measure.count_singleton]
    simp
  by_contra hb
  exact hpos_atom (measure_mono_null (fun x hx ↦ by
    simp only [Set.mem_singleton_iff] at hx; subst hx; exact hb) (ae_iff.mp h))

/-- Integral against `fairCoinBoolMeasure` equals the average `(f false + f true) / 2`. -/
lemma integral_fairCoinBool (f : Bool → ℝ) :
    ∫ b, f b ∂fairCoinBoolMeasure = (1 / 2 : ℝ) * (f false + f true) := by
  rw [fairCoinBoolMeasure, integral_smul_measure, integral_count, Fintype.sum_bool]
  norm_num [add_comm]

/-- Conditional expectation given the trivial $\sigma$-algebra `⊥` under `fairCoinBoolMeasure`. -/
lemma fairCoinBool_condExp_bot (f : Bool → ℝ) :
    fairCoinBoolMeasure[f | ⊥] =ᵐ[fairCoinBoolMeasure]
      fun _ ↦ (1 / 2 : ℝ) * (f false + f true) := by
  have hint : Integrable f fairCoinBoolMeasure := Integrable.of_finite
  refine (ae_eq_condExp_of_forall_setIntegral_eq bot_le hint
    (fun _ _ hs ↦ integrableOn_const (C := (1 / 2 : ℝ) * (f false + f true)) (hs := hs.ne)) ?_
    (aestronglyMeasurable_const (m := ⊥))).symm
  intro s hs _
  rw [MeasurableSpace.measurableSet_bot_iff] at hs
  rcases hs with rfl | rfl
  · simp
  · rw [setIntegral_univ, setIntegral_univ, integral_fairCoinBool, integral_fairCoinBool]
    ring

/-- Pointwise evaluation of `fairCoinBoolMeasure[f | ⊥]` at every `b : Bool`. -/
lemma fairCoinBool_condExp_bot_apply (f : Bool → ℝ) (b : Bool) :
    fairCoinBoolMeasure[f | ⊥] b = (1 / 2 : ℝ) * (f false + f true) :=
  fairCoinBool_ae_all (fairCoinBool_condExp_bot f) b

/-- Swapping `false` and `true` preserves `condLaw fairCoinBoolMeasure ⊥`. -/
lemma fairCoinBool_condLaw_bot_swap (Z : Bool → ℝ) :
    condLaw fairCoinBoolMeasure ⊥ Z = condLaw fairCoinBoolMeasure ⊥ (fun x ↦ Z (!x)) := by
  ext ω s hs
  have h1 := fairCoinBool_ae_all (condDistrib_ae_eq_condExp (μ := fairCoinBoolMeasure)
    (mβ := ⊥) (id_measurable_of_le bot_le) (Measurable.of_discrete (f := Z)) hs) ω
  have h2 := fairCoinBool_ae_all (condDistrib_ae_eq_condExp (μ := fairCoinBoolMeasure)
    (mβ := ⊥) (id_measurable_of_le bot_le) (Measurable.of_discrete (f := fun x ↦ Z (!x))) hs) ω
  simp only [MeasurableSpace.comap_id, id_eq, Measure.real] at h1 h2
  have heq_real : ((condLaw fairCoinBoolMeasure ⊥ Z ω) s).toReal =
      ((condLaw fairCoinBoolMeasure ⊥ (fun x ↦ Z (!x)) ω) s).toReal := by
    rw [condLaw_def, condLaw_def, h1, h2,
      fairCoinBool_condExp_bot_apply, fairCoinBool_condExp_bot_apply]
    by_cases h0 : Z false ∈ s <;> by_cases h1 : Z true ∈ s <;> simp [Set.indicator, h0, h1]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp heq_real

/-- Conditional quantile of a two-point random variable `X` with `X false ≤ X true` under
`fairCoinBoolMeasure` given `⊥`. -/
lemma fairCoinBool_condQuantile_bot (X : Bool → ℝ) (hX : X false ≤ X true) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (b : Bool) :
    condQuantile fairCoinBoolMeasure ⊥ X u b =
      if u ≤ 1 / 2 then X false else X true := by
  have hcdf_eq : ∀ q : ℚ, ∀ᵐ ω ∂fairCoinBoolMeasure,
      cdf (condLaw fairCoinBoolMeasure ⊥ X ω) (q : ℝ) =
        (1 / 2 : ℝ) * ((if X false ≤ (q : ℝ) then (1 : ℝ) else 0) +
          (if X true ≤ (q : ℝ) then (1 : ℝ) else 0)) := by
    intro q
    have h1 := condDistrib_ae_eq_condExp (μ := fairCoinBoolMeasure) (mβ := ⊥)
      (id_measurable_of_le bot_le) (Measurable.of_discrete (f := X))
      measurableSet_Iic (s := Set.Iic (q : ℝ))
    filter_upwards [h1] with ω hω1
    rw [cdf_eq_real, condLaw_def]
    simp only [MeasurableSpace.comap_id, id_eq] at hω1
    rw [hω1, fairCoinBool_condExp_bot_apply]
    simp [Set.indicator]
  have hall_q : ∀ᵐ ω ∂fairCoinBoolMeasure, ∀ q : ℚ,
      cdf (condLaw fairCoinBoolMeasure ⊥ X ω) (q : ℝ) =
        (1 / 2 : ℝ) * ((if X false ≤ (q : ℝ) then (1 : ℝ) else 0) +
          (if X true ≤ (q : ℝ) then (1 : ℝ) else 0)) := by
    rw [ae_all_iff]; exact hcdf_eq
  have hω₀ := fairCoinBool_ae_all hall_q b
  rw [condQuantile_def]
  have hle_iff : ∀ r : ℝ, ((condLaw fairCoinBoolMeasure ⊥ X b).quantile u) ≤ r ↔
      u ≤ cdf (condLaw fairCoinBoolMeasure ⊥ X b) r :=
    fun r ↦ Measure.quantile_le_iff _ hu.1 hu.2
  split_ifs with hu_half
  · refine le_antisymm ?_ ?_
    · rw [le_iff_forall_pos_lt_add]
      intro ε hε
      obtain ⟨q', hq'1, hq'2⟩ := exists_rat_btwn (show X false < X false + ε by linarith)
      have hcdf_q' : u ≤ cdf (condLaw fairCoinBoolMeasure ⊥ X b) (q' : ℝ) := by
        rw [hω₀ q']
        have hfalse_le : X false ≤ (q' : ℝ) := hq'1.le
        simp only [hfalse_le, ↓reduceIte]
        split_ifs <;> linarith
      exact ((hle_iff (q' : ℝ)).mpr hcdf_q').trans_lt hq'2
    · by_contra hlt
      push Not at hlt
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      have hcdf_q : u ≤ cdf (condLaw fairCoinBoolMeasure ⊥ X b) (q : ℝ) :=
        (hle_iff (q : ℝ)).mp hq1.le
      rw [hω₀ q] at hcdf_q
      have hnot_f : ¬ X false ≤ (q : ℝ) := not_le.mpr hq2
      have hnot_t : ¬ X true ≤ (q : ℝ) := not_le.mpr (hq2.trans_le hX)
      simp only [hnot_f, hnot_t, ↓reduceIte] at hcdf_q
      linarith [hu.1]
  · refine le_antisymm ?_ ?_
    · rw [le_iff_forall_pos_lt_add]
      intro ε hε
      obtain ⟨q', hq'1, hq'2⟩ := exists_rat_btwn (show X true < X true + ε by linarith)
      have hcdf_q' : u ≤ cdf (condLaw fairCoinBoolMeasure ⊥ X b) (q' : ℝ) := by
        rw [hω₀ q']
        have htrue_le : X true ≤ (q' : ℝ) := hq'1.le
        have hfalse_le : X false ≤ (q' : ℝ) := hX.trans htrue_le
        simp only [hfalse_le, htrue_le, ↓reduceIte]
        linarith [hu.2]
      exact ((hle_iff (q' : ℝ)).mpr hcdf_q').trans_lt hq'2
    · by_contra hlt
      push Not at hlt
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      have hcdf_q : u ≤ cdf (condLaw fairCoinBoolMeasure ⊥ X b) (q : ℝ) :=
        (hle_iff (q : ℝ)).mp hq1.le
      rw [hω₀ q] at hcdf_q
      have hnot_t : ¬ X true ≤ (q : ℝ) := not_le.mpr hq2
      simp only [hnot_t, ↓reduceIte] at hcdf_q
      split_ifs at hcdf_q <;> linarith

/-- **Counterexample to compiled equation Eq. (22) (`arXiv:2101.10947v2`, Lemma 6)**:
on `Bool` with fair-coin measure and trivial $\sigma$-algebra `⊥`, taking
$X(\text{false}) = Z(\text{false}) = 0$, $X(\text{true}) = Z(\text{true}) = 1$, $\alpha = 1/4$,
and $\delta = 1/4$ gives
$\mathrm{VaR}_{t,1/4}(-(X+Z)) = 2 > 0 = \mathrm{VaR}_{t,1/2}(-X) + \mathrm{VaR}_{t,3/4}(-Z)$,
refuting the paper's compiled upper bound Eq. (22). -/
theorem erratum_VaR_ineq_1_counterexample (b : Bool) :
    let X : Bool → ℝ := fun x ↦ if x then 1 else 0
    let Z : Bool → ℝ := fun x ↦ if x then 1 else 0
    let α : ℝ := 1 / 4
    let δ : ℝ := 1 / 4
    ¬ (condVaR fairCoinBoolMeasure ⊥ (-(X + Z)) α b ≤
        condVaR fairCoinBoolMeasure ⊥ (-X) (α + δ) b +
          condVaR fairCoinBoolMeasure ⊥ (-Z) (1 - δ) b) := by
  intro X Z α δ
  have hX_mono : X false ≤ X true := by simp [X]
  have hXZ_mono : (X + Z) false ≤ (X + Z) true := by simp [X, Z]
  rw [condVaR_neg, condVaR_neg, condVaR_neg]
  rw [fairCoinBool_condQuantile_bot (X + Z) hXZ_mono (by norm_num [α]),
    fairCoinBool_condQuantile_bot X hX_mono (by norm_num [α, δ]),
    fairCoinBool_condQuantile_bot X hX_mono (by norm_num [δ])]
  simp [X, Z, α, δ]
  norm_num

/-- **Counterexample to compiled equation Eq. (23) (`arXiv:2101.10947v2`, Lemma 6)**:
on `Bool` with fair-coin measure and trivial $\sigma$-algebra `⊥`, taking $X(\text{false}) = 0$,
$X(\text{true}) = 1$, $Z = 0$, $\alpha = 1/2$, and $\delta = 1/4$ gives
$\mathrm{VaR}_{t,1/2}(-(X+Z)) = 0 < 1 = \mathrm{VaR}_{t,1/4}(-X) - \mathrm{VaR}_{t,3/4}(-Z)$,
refuting the paper's compiled lower bound Eq. (23). -/
theorem erratum_VaR_ineq_2_counterexample (b : Bool) :
    let X : Bool → ℝ := fun x ↦ if x then 1 else 0
    let Z : Bool → ℝ := 0
    let α : ℝ := 1 / 2
    let δ : ℝ := 1 / 4
    ¬ (condVaR fairCoinBoolMeasure ⊥ (-(X + Z)) α b ≥
        condVaR fairCoinBoolMeasure ⊥ (-X) (α - δ) b -
          condVaR fairCoinBoolMeasure ⊥ (-Z) (1 - δ) b) := by
  intro X Z α δ
  have hX_mono : X false ≤ X true := by simp [X]
  have hZ_mono : Z false ≤ Z true := by simp [Z]
  have hXZ : X + Z = X := by ext x; simp [Z]
  rw [hXZ, condVaR_neg, condVaR_neg, condVaR_neg]
  rw [fairCoinBool_condQuantile_bot X hX_mono (by norm_num [α]),
    fairCoinBool_condQuantile_bot X hX_mono (by norm_num [α, δ]),
    fairCoinBool_condQuantile_bot Z hZ_mono (by norm_num [δ])]
  simp [X, Z, α, δ]
  norm_num

/-- **Counterexample to compiled equation Eq. (25) (`arXiv:2101.10947v2`,
Theorem 2)**: on `Bool` with fair-coin measure, trivial $\sigma$-algebra `⊥`, $\eta = 0$,
$X(\text{false}) = 0$, $X(\text{true}) = 1$, $Y = X$, $\alpha = 1/2$, and $\delta = 1/4$, we have
$\phi_{t,1/2}(X) = 0$, whereas the compiled interval $[\phi_{t,1/4}(X), \phi_{t,3/4}(X)] =
[1/2, 0]$ is empty. -/
theorem erratum_phi_interval_counterexample (b : Bool) :
    let X : Bool → ℝ := fun x ↦ if x then 1 else 0
    let η : ℝ := 0
    let α : ℝ := 1 / 2
    let δ : ℝ := 1 / 4
    ¬ (condCostOfCapitalVaR fairCoinBoolMeasure ⊥ η α X b ∈
        Set.Icc
          (condCostOfCapitalVaR fairCoinBoolMeasure ⊥ η (α - δ) X b -
            (2 / δ) * fairCoinBoolMeasure[fun x ↦ |X x - X x| | ⊥] b)
          (condCostOfCapitalVaR fairCoinBoolMeasure ⊥ η (α + δ) X b +
            (2 / δ) * fairCoinBoolMeasure[fun x ↦ |X x - X x| | ⊥] b)) := by
  intro X η α δ
  have hX_mono : X false ≤ X true := by simp [X]
  have hce0 : fairCoinBoolMeasure[fun x ↦ |X x - X x| | ⊥] b = 0 := by
    rw [fairCoinBool_condExp_bot_apply]
    simp
  have hphi_val : ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 →
      condCostOfCapitalVaR fairCoinBoolMeasure ⊥ η u X b =
        (if 1 - u ≤ 1 / 2 then (0 : ℝ) else 1) -
          (1 / 2 : ℝ) * (max ((if 1 - u ≤ 1 / 2 then (0 : ℝ) else 1) - 0) 0 +
            max ((if 1 - u ≤ 1 / 2 then (0 : ℝ) else 1) - 1) 0) := by
    intro u hu
    simp only [condCostOfCapitalVaR_def, condVaR_neg]
    have hq_fn : condQuantile fairCoinBoolMeasure ⊥ X (1 - u) =
        fun _ ↦ if 1 - u ≤ 1 / 2 then X false else X true := by
      ext x
      exact fairCoinBool_condQuantile_bot X hX_mono ⟨by linarith [hu.2], by linarith [hu.1]⟩ x
    rw [hq_fn, fairCoinBool_condExp_bot_apply]
    simp [X, η]
  rw [hce0, hphi_val α (by norm_num [α]), hphi_val (α - δ) (by norm_num [α, δ]),
    hphi_val (α + δ) (by norm_num [α, δ])]
  simp [α, δ]
  norm_num

/-- **Joint intended-domain non-vacuity witness**: constructs a concrete, non-degenerate
multi-period valuation model on `Bool` (`T = 1`, `d = 1`, `N = 0`, `η = 0.06`, `α = 0.95`) where
the filtration is non-trivial (`H 0 = ⊥`, `H 1 = ⊤`), the liability cash flow
$L_1(\text{false}) = 1, L_1(\text{true}) = 3$ is non-constant, the population Gram matrix is
strictly positive definite, `costOfCapitalUtility_isDynamicMonetaryUtility` (Definition 2)
holds on the exact model filtration, and the recursive valuation `timePhiValue` takes distinct
values across states. -/
theorem joint_domain_nonvacuity_witness :
    ∃ (H : Fin 2 → MeasurableSpace Bool)
      (η : Fin 1 → ℝ) (α : ℝ)
      (L : Fin 1 → Bool → ℝ)
      (Φ : Fin 1 → ℕ → (Fin 1 → ℝ) → ℝ)
      (S : Fin 2 → Bool → Fin 1 → ℝ),
      (∀ t : Fin 1, H t.castSucc ≤ H t.succ) ∧
      (∀ t : Fin 2, H t ≤ (inferInstance : MeasurableSpace Bool)) ∧
      (∀ t : Fin 1, 0 ≤ η t) ∧
      α ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsDynamicMonetaryUtility fairCoinBoolMeasure H
        (fun t ↦ costOfCapitalUtility fairCoinBoolMeasure (H t.castSucc)
          (fun Z ↦ condVaR fairCoinBoolMeasure (H t.castSucc) Z α) (η t)) ∧
      (idealGramMatrix fairCoinBoolMeasure (Φ 0) (S 0) 0).PosDef ∧
      timePhiValue (fun t ↦ condCostOfCapitalVaR fairCoinBoolMeasure (H t.castSucc) (η t) α)
        L 0 false ≠ 0 := by
  let H : Fin 2 → MeasurableSpace Bool := ![⊥, ⊤]
  let η : Fin 1 → ℝ := fun _ ↦ 0.06
  let α : ℝ := 0.95
  let L : Fin 1 → Bool → ℝ := fun _ b ↦ if b then 3 else 1
  let Φ : Fin 1 → ℕ → (Fin 1 → ℝ) → ℝ := fun _ _ s ↦ s 0
  let S : Fin 2 → Bool → Fin 1 → ℝ := fun _ b _ ↦ if b then 1 else -1
  have hα_mem : α ∈ Set.Ioo (0 : ℝ) 1 := by simp only [α, Set.mem_Ioo]; norm_num
  refine ⟨H, η, α, L, Φ, S, ?_, ?_, ?_, hα_mem, ?_, ?_, ?_⟩
  · intro t; fin_cases t; exact bot_le
  · intro t; fin_cases t
    · exact bot_le
    · exact le_rfl
  · intro t; simp [η]; norm_num
  · refine costOfCapitalUtility_isDynamicMonetaryUtility
      (fun t ↦ by fin_cases t <;> [exact bot_le; exact le_rfl])
      ?_ (fun t ↦ by simp [η]; norm_num)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t Y hY
      fin_cases t
      change InCondL2 fairCoinBoolMeasure ⊥ (condVaR fairCoinBoolMeasure ⊥ Y α)
      simpa only [neg_neg] using
        condVaR_neg_inCondL2 fairCoinBoolMeasure bot_le hY.2.neg hα_mem
    · intro t Y lam hY hlam
      fin_cases t
      change condVaR fairCoinBoolMeasure ⊥ (Y + lam) α =ᵐ[fairCoinBoolMeasure]
        condVaR fairCoinBoolMeasure ⊥ Y α - lam
      have hneg : -(Y + lam) = -Y + -lam := by ext b; simp [add_comm]
      have hlam_const : ∀ b : Bool, lam b = lam false := by
        intro b
        obtain ⟨g, hg_meas, hlam_eq⟩ := hlam.1
        have hg_f := fairCoinBool_ae_all hlam_eq false
        have hg_b := fairCoinBool_ae_all hlam_eq b
        have hms : @MeasurableSet Bool ⊥ {x | g x = g false} :=
          hg_meas.measurable (measurableSet_singleton (g false))
        rw [MeasurableSpace.measurableSet_bot_iff] at hms
        rcases hms with hemp | huniv
        · exact absurd (Set.mem_ofPred.mpr rfl) (Set.eq_empty_iff_forall_notMem.mp hemp false)
        · have hgb : g b = g false := Set.eq_univ_iff_forall.mp huniv b
          linarith
      have hadd_const : condQuantile fairCoinBoolMeasure ⊥ (-Y + -lam) (1 - α) =
          fun b ↦ condQuantile fairCoinBoolMeasure ⊥ (-Y) (1 - α) b - lam false := by
        ext b
        have h1 : (-Y + -lam) = fun x ↦ (-Y) x - lam false := by
          ext x; simp [hlam_const x]; ring
        rw [h1]
        by_cases hle_ft : (-Y) false ≤ (-Y) true
        · have hmono_s : (-Y) false - lam false ≤ (-Y) true - lam false := by linarith
          rw [fairCoinBool_condQuantile_bot (-Y) hle_ft (by norm_num [α]) b,
            fairCoinBool_condQuantile_bot (fun x ↦ (-Y) x - lam false) hmono_s
              (by norm_num [α]) b]
          norm_num [α]
        · push Not at hle_ft
          let Y_swap : Bool → ℝ := fun x ↦ (-Y) (!x)
          have hswap_mono : Y_swap false ≤ Y_swap true := by
            dsimp [Y_swap]; simp only [Bool.not_false, Bool.not_true]; exact hle_ft.le
          let Y_swap_s : Bool → ℝ := fun x ↦ (-Y) (!x) - lam false
          have hswap_s_mono : Y_swap_s false ≤ Y_swap_s true := by
            dsimp [Y_swap_s]
            simp only [Pi.neg_apply, Bool.not_false, Bool.not_true] at hle_ft ⊢
            linarith
          have hq1 : condQuantile fairCoinBoolMeasure ⊥ (-Y) (1 - α) b =
              condQuantile fairCoinBoolMeasure ⊥ Y_swap (1 - α) b := by
            rw [condQuantile_def, condQuantile_def, fairCoinBool_condLaw_bot_swap (-Y)]
          have hq2 : condQuantile fairCoinBoolMeasure ⊥ (fun x ↦ (-Y) x - lam false) (1 - α) b =
              condQuantile fairCoinBoolMeasure ⊥ Y_swap_s (1 - α) b := by
            rw [condQuantile_def, condQuantile_def,
              fairCoinBool_condLaw_bot_swap (fun x ↦ (-Y) x - lam false)]
          rw [hq1, hq2, fairCoinBool_condQuantile_bot Y_swap hswap_mono (by norm_num [α]) b,
            fairCoinBool_condQuantile_bot Y_swap_s hswap_s_mono (by norm_num [α]) b]
          norm_num [α, Y_swap, Y_swap_s]
      filter_upwards with b
      rw [condVaR_def, hneg, hadd_const, Pi.sub_apply, hlam_const b, condVaR_def]
    · intro t Y Y' hY hY' hle
      fin_cases t
      change condVaR fairCoinBoolMeasure ⊥ Y' α ≤ᵐ[fairCoinBoolMeasure]
        condVaR fairCoinBoolMeasure ⊥ Y α
      have hpt := fairCoinBool_ae_all hle
      have hle_f : Y false ≤ Y' false := hpt false
      have hle_t : Y true ≤ Y' true := hpt true
      filter_upwards with b
      rw [condVaR_def, condVaR_def]
      by_cases hle_ft : (-Y) false ≤ (-Y) true
      · by_cases hle'_ft : (-Y') false ≤ (-Y') true
        · rw [fairCoinBool_condQuantile_bot (-Y') hle'_ft (by norm_num [α]) b,
            fairCoinBool_condQuantile_bot (-Y) hle_ft (by norm_num [α]) b]
          simp only [Pi.neg_apply]
          split_ifs <;> linarith
        · push Not at hle'_ft
          let Y'_swap : Bool → ℝ := fun x ↦ (-Y') (!x)
          have hswap'_mono : Y'_swap false ≤ Y'_swap true := by
            dsimp [Y'_swap]; simp only [Bool.not_false, Bool.not_true]; exact hle'_ft.le
          have hqY' : condQuantile fairCoinBoolMeasure ⊥ (-Y') (1 - α) b =
              condQuantile fairCoinBoolMeasure ⊥ Y'_swap (1 - α) b := by
            rw [condQuantile_def, condQuantile_def, fairCoinBool_condLaw_bot_swap (-Y')]
          rw [hqY', fairCoinBool_condQuantile_bot Y'_swap hswap'_mono (by norm_num [α]) b,
            fairCoinBool_condQuantile_bot (-Y) hle_ft (by norm_num [α]) b]
          dsimp [Y'_swap]
          simp only [Pi.neg_apply, Bool.not_false, Bool.not_true] at hle_ft hle'_ft ⊢
          split_ifs <;> linarith
      · push Not at hle_ft
        let Y_swap : Bool → ℝ := fun x ↦ (-Y) (!x)
        have hswap_mono : Y_swap false ≤ Y_swap true := by
          dsimp [Y_swap]; simp only [Bool.not_false, Bool.not_true]; exact hle_ft.le
        have hqY : condQuantile fairCoinBoolMeasure ⊥ (-Y) (1 - α) b =
            condQuantile fairCoinBoolMeasure ⊥ Y_swap (1 - α) b := by
          rw [condQuantile_def, condQuantile_def, fairCoinBool_condLaw_bot_swap (-Y)]
        by_cases hle'_ft : (-Y') false ≤ (-Y') true
        · rw [hqY, fairCoinBool_condQuantile_bot (-Y') hle'_ft (by norm_num [α]) b,
            fairCoinBool_condQuantile_bot Y_swap hswap_mono (by norm_num [α]) b]
          dsimp [Y_swap]
          simp only [Pi.neg_apply, Bool.not_false, Bool.not_true] at hle_ft hle'_ft ⊢
          split_ifs <;> linarith
        · push Not at hle'_ft
          let Y'_swap : Bool → ℝ := fun x ↦ (-Y') (!x)
          have hswap'_mono : Y'_swap false ≤ Y'_swap true := by
            dsimp [Y'_swap]; simp only [Bool.not_false, Bool.not_true]; exact hle'_ft.le
          have hqY' : condQuantile fairCoinBoolMeasure ⊥ (-Y') (1 - α) b =
              condQuantile fairCoinBoolMeasure ⊥ Y'_swap (1 - α) b := by
            rw [condQuantile_def, condQuantile_def, fairCoinBool_condLaw_bot_swap (-Y')]
          rw [hqY, hqY', fairCoinBool_condQuantile_bot Y'_swap hswap'_mono (by norm_num [α]) b,
            fairCoinBool_condQuantile_bot Y_swap hswap_mono (by norm_num [α]) b]
          dsimp [Y_swap, Y'_swap]
          simp only [Bool.not_false, Bool.not_true]
          split_ifs <;> linarith
    · intro t
      fin_cases t
      change condVaR fairCoinBoolMeasure ⊥ 0 α =ᵐ[fairCoinBoolMeasure] 0
      have h0_mono : (0 : Bool → ℝ) false ≤ (0 : Bool → ℝ) true := le_rfl
      filter_upwards with b
      rw [condVaR_def, neg_zero, fairCoinBool_condQuantile_bot 0 h0_mono (by norm_num [α]) b]
      simp
  · rw [Matrix.PosDef]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i; fin_cases j
      rfl
    · intro v hv
      have hquad : (v.sum fun i xi ↦ v.sum fun j xj ↦
          star xi * idealGramMatrix fairCoinBoolMeasure (Φ 0) (S 0) 0 i j * xj) =
          (v 0) ^ 2 := by
        rw [Finsupp.sum_eq_single 0
          (fun i _ hi ↦ by
            exfalso; exact hi (Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.2))))
          (fun _ ↦ by simp)]
        rw [Finsupp.sum_eq_single 0
          (fun j _ hj ↦ by
            exfalso; exact hj (Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp j.2))))
          (fun _ ↦ by simp)]
        simp only [star_trivial, idealGramMatrix_apply, integral_fairCoinBool, basisVec_zero]
        ring
      rw [hquad]
      have hv0 : v 0 ≠ 0 := by
        intro h0
        exact hv (Finsupp.ext fun i ↦ by fin_cases i; exact h0)
      exact sq_pos_of_ne_zero hv0
  · have ht0 : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
    have ht1 : (0 : Fin 1).succ = Fin.last 1 := rfl
    rw [← ht0, timePhiValue_step, ht1, timePhiValue_terminal, add_zero]
    change condCostOfCapitalVaR fairCoinBoolMeasure ⊥ (η 0) α (L 0) false ≠ 0
    simp only [condCostOfCapitalVaR_def, condVaR_neg]
    have hL_mono : L 0 false ≤ L 0 true := by simp [L]
    have hq_fn : condQuantile fairCoinBoolMeasure ⊥ (L 0) (1 - α) = fun _ ↦ (1 : ℝ) := by
      ext b
      rw [fairCoinBool_condQuantile_bot (L 0) hL_mono (by norm_num [α]) b]
      simp [α, L]
      norm_num
    rw [hq_fn, fairCoinBool_condExp_bot_apply]
    simp [L, η]

end CounterexamplesAndWitness

end Papers.arxiv_2101_10947
