module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Sarantsev, "Optimal Portfolio with
   Power Utility of Absolute and Relative Wealth", arXiv:2105.08139 (v2),
   https://arxiv.org/abs/2105.08139. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_08139.GirsanovComparison

import PaperLib.Probability.BrownianMotion.BesselProcess

/-!
# Optimal Portfolio for Terminal Power Utility of Absolute and Relative Wealth

This module formalizes Theorem 1, Examples 1 and 2, and a joint intended-domain non-vacuity
witness on an arbitrary filtered probability space
`(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t \ge 0}, \mathbb{P})` carrying an `M`-dimensional
independent filtered continuous Brownian motion `W`, from `arXiv:2105.08139v2` (Andrey Sarantsev,
"Optimal Portfolio with Power Utility of Absolute and Relative Wealth"), Section 2.2 (Theorem 1,
Eq. (4), Examples 1 and 2) and Section 3.1, in standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_08139.optimalTerminalPortfolio_is_optimal`: formalization of Theorem 1 on a
  general `ContinuousMarket N M` over any filtered Brownian space.
* `Papers.arxiv_2105_08139.expectedTerminalUtility_const_lt_optimal`: strict suboptimality of
  any non-optimal constant portfolio in a time-homogeneous market with positive horizon `T > 0`.
* `Papers.arxiv_2105_08139.optimalTerminalPortfolioOfCov`,
  `Papers.arxiv_2105_08139.optimalTerminalPortfolio_ofCov_is_optimal`: direct formulation of
  Theorem 1 parameterized by drift `g`, short rate `r`, and symmetric uniformly elliptic
  covariance matrix function `A` via `ContinuousMarket.ofCov`.
* `Papers.arxiv_2105_08139.optimalTerminalPortfolio_single_asset_benchmark`,
  `Papers.arxiv_2105_08139.optimalTerminalPortfolio_mixed_benchmark`: Examples 1 and 2 (single
  risky-asset benchmark and constant-weighted stock/bond benchmark).
* `Papers.arxiv_2105_08139.exists_terminalOptimization_witness_on`,
  `Papers.arxiv_2105_08139.exists_terminalOptimization_witness`: joint non-vacuity witnesses on a
  correlated two-asset continuous market showing strict expected utility improvement over the
  classic benchmark-free Merton solution.

## Source correspondence

* `main.tex` (`arXiv:2105.08139v2`):
  Section 2.2 (Theorem 1, Eq. (4), Examples 1 and 2) and Section 3.1.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped NNReal ENNReal Topology Matrix

namespace Papers.arxiv_2105_08139

section MainTheoremAndExamples

/-- **Theorem 1** (Eq. (4) of `arXiv:2105.08139v2`): under Assumption 1 (`γ ∈ (0, 1)`) and
Assumptions 2–3 (`ContinuousMarket` boundedness and uniform ellipticity), on any filtered
probability space carrying an `M`-dimensional independent continuous filtered Brownian motion `W`,
for any deterministic bounded benchmark portfolios `ρ_1, ..., ρ_k`, the deterministic portfolio
$$\pi^*(t) = \frac{1}{\gamma}\mathbf{A}^{-1}(t)[\mathbf{g}(t) - r(t)\mathbf{1}]
- \frac{1}{\gamma}\sum_{j=1}^k \gamma_j \rho_j(t)$$
is a deterministic bounded portfolio whose lift maximizes expected terminal utility
$\mathbb{E}[\mathcal{U}]$ among all bounded portfolios `π`. -/
theorem optimalTerminalPortfolio_is_optimal {N M : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (mkt : ContinuousMarket N M) {k : ℕ}
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (γBench : Fin k → ℝ)
    {ρ : Fin k → ℝ≥0 → Fin N → ℝ} (hρ : ∀ j : Fin k, IsDeterministicBoundedPortfolio N (ρ j))
    (T : ℝ≥0) :
    IsDeterministicBoundedPortfolio N (optimalTerminalPortfolio mkt γ γBench ρ) ∧
      ∀ (π : ℝ≥0 → Ω → Fin N → ℝ),
        IsBoundedPortfolio ℱ N π →
          expectedTerminalUtility hW mkt γ γBench ρ T π ≤
            expectedTerminalUtility hW mkt γ γBench ρ T
              (fun s _ ↦ optimalTerminalPortfolio mkt γ γBench ρ s) := by
  have hOpt_det :=
    isDeterministicBoundedPortfolio_optimalTerminalPortfolio mkt γ γBench hρ
  refine ⟨hOpt_det, fun π hπ ↦ ?_⟩
  exact expectedTerminalUtility_le_of_pointwise_le hW hcW mkt γ γBench hρ T hπ hOpt_det
    fun s ω _ ↦ terminalHamiltonian_le_optimal mkt hγ0 hγ1 γBench ρ s (π s ω)

/-- Strict suboptimality of any non-optimal constant portfolio under Theorem 1 in a
time-homogeneous market with positive horizon `T > 0`. -/
theorem expectedTerminalUtility_const_lt_optimal {N M : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (mkt : ContinuousMarket N M) {k : ℕ}
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (γBench : Fin k → ℝ)
    (ρ : Fin k → ℝ≥0 → Fin N → ℝ)
    (hmkt_drift : ∀ s : ℝ≥0, mkt.drift s = mkt.drift 0)
    (hmkt_rate : ∀ s : ℝ≥0, mkt.rate s = mkt.rate 0)
    (hmkt_cov : ∀ s : ℝ≥0, mkt.cov s = mkt.cov 0)
    (hρ_const : ∀ (j : Fin k) (s : ℝ≥0), ρ j s = ρ j 0)
    {T : ℝ≥0} (hT : 0 < T) {p : Fin N → ℝ}
    (hne : p ≠ optimalTerminalPortfolio mkt γ γBench ρ 0) :
    expectedTerminalUtility hW mkt γ γBench ρ T (fun _ _ ↦ p) <
      expectedTerminalUtility hW mkt γ γBench ρ T
        (fun _ _ ↦ optimalTerminalPortfolio mkt γ γBench ρ 0) :=
  expectedTerminalUtility_lt_of_pointwise_lt hW hcW mkt γ γBench ρ hmkt_drift hmkt_rate hmkt_cov
    hρ_const hT (terminalHamiltonian_lt_optimal mkt hγ0 hγ1 γBench ρ 0 hne)

/-- Optimal portfolio formula written directly in terms of drift `g`, short rate `r`, and
covariance matrix function `A`:
$\pi^*(s) = \frac{1}{\gamma} A(s)^{-1}(g(s) - r(s)\mathbf{1}) -
\frac{1}{\gamma}\sum_{j=1}^k \gamma_j \rho_j(s)$. -/
def optimalTerminalPortfolioOfCov {N : ℕ} (g : ℝ≥0 → Fin N → ℝ) (r : ℝ≥0 → ℝ)
    (A : ℝ≥0 → Matrix (Fin N) (Fin N) ℝ) {k : ℕ} (γ : ℝ) (γBench : Fin k → ℝ)
    (ρ : Fin k → ℝ≥0 → Fin N → ℝ) (s : ℝ≥0) (i : Fin N) : ℝ :=
  (1 / γ) * ((A s)⁻¹.mulVec (fun l ↦ g s l - r s)) i -
    (1 / γ) * ∑ j : Fin k, γBench j * ρ j s i

/-- Pointwise evaluation of `optimalTerminalPortfolioOfCov`. -/
@[simp, grind =]
theorem optimalTerminalPortfolio_ofCov_apply {N : ℕ} (g : ℝ≥0 → Fin N → ℝ) (r : ℝ≥0 → ℝ)
    (A : ℝ≥0 → Matrix (Fin N) (Fin N) ℝ) {k : ℕ} (γ : ℝ) (γBench : Fin k → ℝ)
    (ρ : Fin k → ℝ≥0 → Fin N → ℝ) (s : ℝ≥0) (i : Fin N) :
    optimalTerminalPortfolioOfCov g r A γ γBench ρ s i =
      (1 / γ) * ((A s)⁻¹.mulVec (fun l ↦ g s l - r s)) i -
        (1 / γ) * ∑ j : Fin k, γBench j * ρ j s i := by rfl

/-- Direct covariance-matrix formulation of **Theorem 1**: given bounded measurable `g`, `r`, and
symmetric uniformly elliptic `A`, on any filtered probability space carrying an `N`-dimensional
independent continuous filtered Brownian motion `W`, the portfolio
`optimalTerminalPortfolioOfCov g r A γ γBench ρ` maximizes expected terminal utility in
`ContinuousMarket.ofCov g r A ...`. -/
theorem optimalTerminalPortfolio_ofCov_is_optimal {N : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin N → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ m : Fin N, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (g : ℝ≥0 → Fin N → ℝ) (r : ℝ≥0 → ℝ) (A : ℝ≥0 → Matrix (Fin N) (Fin N) ℝ)
    (hg_meas : Measurable g) (hr_meas : Measurable r) (hA_meas : Measurable A)
    (hg_bdd : ∃ C : ℝ, ∀ (t : ℝ≥0) (i : Fin N), |g t i| ≤ C)
    (hr_bdd : ∃ C : ℝ, ∀ t : ℝ≥0, |r t| ≤ C)
    (hA_bdd : ∃ C : ℝ, ∀ (t : ℝ≥0) (i j : Fin N), |A t i j| ≤ C)
    (hA_symm : ∀ t : ℝ≥0, (A t).IsSymm)
    (ε : ℝ) (hε : 0 < ε)
    (hA_ellip : ∀ (t : ℝ≥0) (x : Fin N → ℝ), ε * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((A t).mulVec x))
    {k : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (γBench : Fin k → ℝ)
    {ρ : Fin k → ℝ≥0 → Fin N → ℝ} (hρ : ∀ j : Fin k, IsDeterministicBoundedPortfolio N (ρ j))
    (T : ℝ≥0) :
    let mkt := ContinuousMarket.ofCov g r A hg_meas hr_meas hA_meas hg_bdd hr_bdd hA_bdd
      hA_symm ε hε hA_ellip
    IsDeterministicBoundedPortfolio N (optimalTerminalPortfolioOfCov g r A γ γBench ρ) ∧
      ∀ (π : ℝ≥0 → Ω → Fin N → ℝ),
        IsBoundedPortfolio ℱ N π →
          expectedTerminalUtility hW mkt γ γBench ρ T π ≤
            expectedTerminalUtility hW mkt γ γBench ρ T
              (fun s _ ↦ optimalTerminalPortfolioOfCov g r A γ γBench ρ s) := by
  intro mkt
  have hport_eq : optimalTerminalPortfolio mkt γ γBench ρ =
      optimalTerminalPortfolioOfCov g r A γ γBench ρ := by
    ext s i
    have hcov_s : (ContinuousMarket.ofCov g r A hg_meas hr_meas hA_meas hg_bdd hr_bdd hA_bdd
        hA_symm ε hε hA_ellip).cov s = A s :=
      congrFun (ContinuousMarket.cov_ofCov g r A hg_meas hr_meas hA_meas hg_bdd hr_bdd hA_bdd
        hA_symm ε hε hA_ellip) s
    have hdrift_s : (ContinuousMarket.ofCov g r A hg_meas hr_meas hA_meas hg_bdd hr_bdd hA_bdd
        hA_symm ε hε hA_ellip).drift s = g s :=
      congrFun (ContinuousMarket.drift_ofCov g r A hg_meas hr_meas hA_meas hg_bdd hr_bdd hA_bdd
        hA_symm ε hε hA_ellip) s
    have hrate_s : (ContinuousMarket.ofCov g r A hg_meas hr_meas hA_meas hg_bdd hr_bdd hA_bdd
        hA_symm ε hε hA_ellip).rate s = r s :=
      congrFun (ContinuousMarket.rate_ofCov g r A hg_meas hr_meas hA_meas hg_bdd hr_bdd hA_bdd
        hA_symm ε hε hA_ellip) s
    dsimp only [mkt]
    simp only [optimalTerminalPortfolio_apply, optimalTerminalPortfolio_ofCov_apply,
      hcov_s, hdrift_s, hrate_s]
  simpa only [hport_eq] using optimalTerminalPortfolio_is_optimal hW hcW mkt hγ0 hγ1 γBench hρ T

/-- **Example 1** (`arXiv:2105.08139v2`, Section 2.2): when there is a single benchmark portfolio
(`k = 1`) invested 100% in the first risky asset ($\rho_{11} = 1$, $\rho_{12} = \dots =
\rho_{1N} = 0$, i.e. $\rho_1 = \mathbf{e}_0$), the optimal portfolio reduces to
$\pi^*(t) = \frac{1}{\gamma}\mathbf{A}^{-1}(t)[\mathbf{g}(t) - r(t)\mathbf{1}]
- \frac{\gamma_1}{\gamma}\mathbf{e}_0$. -/
theorem optimalTerminalPortfolio_single_asset_benchmark {N M : ℕ} [NeZero N]
    (mkt : ContinuousMarket N M) (γ γ₁ : ℝ) (s : ℝ≥0) :
    optimalTerminalPortfolio mkt γ (fun _ : Fin 1 ↦ γ₁)
        (fun (_ : Fin 1) _ ↦ Pi.single (0 : Fin N) (1 : ℝ)) s =
      fun i ↦ (1 / γ) * ((mkt.cov s)⁻¹.mulVec (fun l ↦ mkt.drift s l - mkt.rate s)) i -
        (γ₁ / γ) * (Pi.single (0 : Fin N) (1 : ℝ) : Fin N → ℝ) i := by
  ext i
  rw [optimalTerminalPortfolio_apply mkt]
  simp
  ring

/-- **Example 2** (`arXiv:2105.08139v2`, Section 2.2): when there is a single constant-weighted
benchmark portfolio (`k = 1`) investing proportion $\theta$ in the first risky asset and
$1 - \theta$ in the risk-free bond ($\rho_1 = \theta \mathbf{e}_0$), the optimal portfolio reduces
to $\pi^*(t) = \frac{1}{\gamma}\mathbf{A}^{-1}(t)[\mathbf{g}(t) - r(t)\mathbf{1}]
- \frac{\gamma_1 \theta}{\gamma}\mathbf{e}_0$. -/
theorem optimalTerminalPortfolio_mixed_benchmark {N M : ℕ} [NeZero N]
    (mkt : ContinuousMarket N M) (γ γ₁ θ : ℝ) (s : ℝ≥0) :
    optimalTerminalPortfolio mkt γ (fun _ : Fin 1 ↦ γ₁)
        (fun (_ : Fin 1) _ ↦ Pi.single (0 : Fin N) θ) s =
      fun i ↦ (1 / γ) * ((mkt.cov s)⁻¹.mulVec (fun l ↦ mkt.drift s l - mkt.rate s)) i -
        (γ₁ * θ / γ) * (Pi.single (0 : Fin N) (1 : ℝ) : Fin N → ℝ) i := by
  ext i
  rw [optimalTerminalPortfolio_apply mkt]
  rcases eq_or_ne i 0 with rfl | hi
  · simp; ring
  · simp [hi]

/-- Joint intended-domain non-vacuity witness for Theorem 1 on any filtered probability space
carrying a 2-dimensional independent continuous filtered Brownian motion `W`. -/
theorem exists_terminalOptimization_witness_on
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ m : Fin 2, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω)) :
    ∃ (mkt : ContinuousMarket 2 2) (γ : ℝ) (γBench : Fin 1 → ℝ)
      (ρ : Fin 1 → ℝ≥0 → Fin 2 → ℝ) (T : ℝ≥0),
      0 < γ ∧ γ < 1 ∧ 0 < T ∧
      (∀ j : Fin 1, IsDeterministicBoundedPortfolio 2 (ρ j)) ∧
      IsDeterministicBoundedPortfolio 2 (optimalTerminalPortfolio mkt γ γBench ρ) ∧
      optimalTerminalPortfolio mkt γ γBench ρ 0 ≠
        optimalTerminalPortfolio mkt γ (0 : Fin 1 → ℝ) ρ 0 ∧
      expectedTerminalUtility hW mkt γ γBench ρ T
          (fun s _ ↦ optimalTerminalPortfolio mkt γ (0 : Fin 1 → ℝ) ρ s) <
        expectedTerminalUtility hW mkt γ γBench ρ T
          (fun s _ ↦ optimalTerminalPortfolio mkt γ γBench ρ s) := by
  let sig : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1 / 2, 1]]
  let g₀ : Fin 2 → ℝ := ![1 / 5, 1 / 4]
  let r₀ : ℝ := 1 / 20
  let mkt : ContinuousMarket 2 2 :=
    { drift := fun _ ↦ g₀
      rate := fun _ ↦ r₀
      vol := fun _ ↦ sig
      measurable_drift := measurable_const
      measurable_rate := measurable_const
      measurable_vol := measurable_const
      bounded_drift := ⟨1, fun _ i ↦ by fin_cases i <;> norm_num [g₀]⟩
      bounded_rate := ⟨1, fun _ ↦ by norm_num [r₀]⟩
      bounded_vol := ⟨1, fun _ i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [sig]⟩
      ellipticityConst := 1 / 2
      ellipticityConst_pos := by norm_num
      uniformElliptic := fun _ x ↦ by
        have h11 : sig 0 0 * sig 0 0 + sig 0 1 * sig 0 1 = 1 := by norm_num [sig]
        have h12 : sig 0 0 * sig 1 0 + sig 0 1 * sig 1 1 = 1 / 2 := by norm_num [sig]
        have h21 : sig 1 0 * sig 0 0 + sig 1 1 * sig 0 1 = 1 / 2 := by norm_num [sig]
        have h22 : sig 1 0 * sig 1 0 + sig 1 1 * sig 1 1 = 5 / 4 := by norm_num [sig]
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.mul_apply,
          Matrix.transpose_apply]
        rw [h11, h12, h21, h22]
        nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)] }
  let γ : ℝ := 1 / 2
  let γBench : Fin 1 → ℝ := fun _ ↦ 1 / 2
  let ρ : Fin 1 → ℝ≥0 → Fin 2 → ℝ := fun _ _ ↦ Pi.single (0 : Fin 2) (3 / 5 : ℝ)
  let T : ℝ≥0 := 1
  have hγ0 : 0 < γ := by norm_num
  have hγ1 : γ < 1 := by norm_num
  have hT : 0 < T := zero_lt_one
  have hρ : ∀ j : Fin 1, IsDeterministicBoundedPortfolio 2 (ρ j) := fun j ↦
    (isDeterministicBoundedPortfolio_iff _ _).mpr
      ⟨fun i ↦ measurable_const, ⟨1, fun _ i ↦ by fin_cases i <;> norm_num [ρ]⟩⟩
  have hOpt := (optimalTerminalPortfolio_is_optimal hW hcW mkt hγ0 hγ1 γBench hρ T).1
  let pMerton : Fin 2 → ℝ := optimalTerminalPortfolio mkt γ (0 : Fin 1 → ℝ) ρ 0
  let pStar : Fin 2 → ℝ := optimalTerminalPortfolio mkt γ γBench ρ 0
  have hne : pMerton ≠ pStar := by
    intro heq
    have h0 := congrFun heq 0
    have hsub : pStar 0 - pMerton 0 = 0 := by linarith
    simp only [pStar, pMerton, optimalTerminalPortfolio_apply, Fin.sum_univ_one, Pi.zero_apply,
      zero_mul, ρ, Pi.single_eq_same, γ, γBench] at hsub
    norm_num at hsub
  have hmkt_drift : ∀ s : ℝ≥0, mkt.drift s = mkt.drift 0 := fun _ ↦ rfl
  have hmkt_rate : ∀ s : ℝ≥0, mkt.rate s = mkt.rate 0 := fun _ ↦ rfl
  have hmkt_cov : ∀ s : ℝ≥0, mkt.cov s = mkt.cov 0 := fun _ ↦ by
    simp [ContinuousMarket.cov_def, mkt]
  have hρ_const : ∀ (j : Fin 1) (s : ℝ≥0), ρ j s = ρ j 0 := fun _ _ ↦ rfl
  have hMerton_const : (fun s (_ : Ω) ↦
      optimalTerminalPortfolio mkt γ (0 : Fin 1 → ℝ) ρ s) = fun _ _ ↦ pMerton := by
    ext s _ i
    simp [pMerton, optimalTerminalPortfolio_apply, hmkt_cov s, hmkt_drift s, hmkt_rate s]
  have hStar_const : (fun s (_ : Ω) ↦
      optimalTerminalPortfolio mkt γ γBench ρ s) = fun _ _ ↦ pStar := by
    ext s _ i
    simp [pStar, optimalTerminalPortfolio_apply, hmkt_cov s, hmkt_drift s, hmkt_rate s, hρ_const]
  have hLt := expectedTerminalUtility_const_lt_optimal hW hcW mkt hγ0 hγ1 γBench ρ
    hmkt_drift hmkt_rate hmkt_cov hρ_const hT hne
  refine ⟨mkt, γ, γBench, ρ, T, hγ0, hγ1, hT, hρ, hOpt, hne.symm, ?_⟩
  rwa [hMerton_const, hStar_const]

/-- Unconditional joint intended-domain non-vacuity witness for Theorem 1: constructs a concrete
filtered Brownian probability space and a non-degenerate 2-asset correlated continuous-time market
(`N = 2, M = 2, k = 1, γ = 1/2, γ₁ = 1/2, T = 1`) verifying all hypotheses of Theorem 1
simultaneously and showing strict expected utility improvement over the classic benchmark-free
Merton portfolio. -/
theorem exists_terminalOptimization_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
      (W : Fin 2 → ℝ≥0 → Ω → ℝ) (hW : IsFilteredIndepPreBrownian ℱ W P),
      (∀ m : Fin 2, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω)) ∧
      ∃ (mkt : ContinuousMarket 2 2) (γ : ℝ) (γBench : Fin 1 → ℝ)
        (ρ : Fin 1 → ℝ≥0 → Fin 2 → ℝ) (T : ℝ≥0),
        0 < γ ∧ γ < 1 ∧ 0 < T ∧
        (∀ j : Fin 1, IsDeterministicBoundedPortfolio 2 (ρ j)) ∧
        IsDeterministicBoundedPortfolio 2 (optimalTerminalPortfolio mkt γ γBench ρ) ∧
        optimalTerminalPortfolio mkt γ γBench ρ 0 ≠
          optimalTerminalPortfolio mkt γ (0 : Fin 1 → ℝ) ρ 0 ∧
        expectedTerminalUtility hW mkt γ γBench ρ T
            (fun s _ ↦ optimalTerminalPortfolio mkt γ (0 : Fin 1 → ℝ) ρ s) <
          expectedTerminalUtility hW mkt γ γBench ρ T
            (fun s _ ↦ optimalTerminalPortfolio mkt γ γBench ρ s) := by
  let Ω := Fin 2 → ℕ → C(unitInterval, ℝ)
  let mΩ : MeasurableSpace Ω := inferInstance
  let ℱ := Filtration.natural (fun u ω (i : Fin 2) ↦ piGluedWienerProcess (Fin 2) i u ω)
    fun u ↦ (Measurable.of_eval fun i ↦
      (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)).stronglyMeasurable
  let P := piGluedWienerMeasure (Fin 2)
  let W := piGluedWienerProcess (Fin 2)
  have hW : IsFilteredIndepPreBrownian ℱ W P :=
    isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 2)
  have hcW : ∀ m : Fin 2, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω) :=
    (isIndepBrownian_piGluedWienerProcess (Fin 2)).ae_continuous
  exact ⟨Ω, mΩ, ℱ, P, W, hW, hcW, exists_terminalOptimization_witness_on hW hcW⟩

end MainTheoremAndExamples

end Papers.arxiv_2105_08139

end
