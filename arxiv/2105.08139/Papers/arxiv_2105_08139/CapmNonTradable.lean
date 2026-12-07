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

public import Papers.arxiv_2105_08139.CapmTradable

/-!
# Continuous-Time CAPM Portfolio Optimization without Direct Benchmark Investment

This module formalizes the continuous-time Capital Asset Pricing Model (CAPM) market on the $N$
non-benchmark risky assets $S_1, \dots, S_N$ when direct investment in the benchmark $S_0$ is
unavailable, under the exposure constraint $\mathbf{b} \cdot \pi(t) = \beta_0$ on an arbitrary
filtered probability space `(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t \ge 0}, \mathbb{P})` carrying
an `(N + 1)`-dimensional independent filtered continuous Brownian motion `W`, from
`arXiv:2105.08139v2` (Andrey Sarantsev, "Optimal Portfolio with Power Utility of Absolute and
Relative Wealth"), Section 2.3 (Eq. (12), Theorem 3 / Eq. (13)) and Section 3.3 (Eqs. (24)–(25)
and surrounding displays), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_08139.capmNoBenchDrift`,
  `Papers.arxiv_2105_08139.capmNoBenchCovMatrix`,
  `Papers.arxiv_2105_08139.capmNoBenchVolMatrix`,
  `Papers.arxiv_2105_08139.capmNoBenchMarket`: continuous-time CAPM market on the $N$
  non-benchmark risky assets (Eq. (12)).
* `Papers.arxiv_2105_08139.expectedTerminalUtility_capm_cons_zero`: exact utility preservation
  under zero-benchmark embedding `Fin.cons 0 π` into `capmMarket`.
* `Papers.arxiv_2105_08139.weightedBenchPortfolio`,
  `Papers.arxiv_2105_08139.optimalCapmNoBenchPortfolio`,
  `Papers.arxiv_2105_08139.dotProduct_optimalCapmNoBenchPortfolio`: explicit repaired optimal
  portfolio formula (the unnumbered display following Eq. (25)) and beta-constraint satisfaction.
* `Papers.arxiv_2105_08139.optimalCapmNoBenchPortfolio_is_optimal`,
  `Papers.arxiv_2105_08139.expectedTerminalUtility_capmNoBench_const_lt_optimal`: beta-constrained
  optimization without direct benchmark investment (repaired Theorem 3, Eq. (13)).
* `Papers.arxiv_2105_08139.optimalCapmNoBenchPortfolio_zero_bench`,
  `Papers.arxiv_2105_08139.optimalCapmNoBenchPortfolio_eq_claimed_iff`: benchmark-free
  reduction ($\gamma_1 = \dots = \gamma_k = 0$) and necessary-and-sufficient condition for when
  the optimal portfolio reduces to Eq. (13).

## Source correspondence

* `main.tex` (`arXiv:2105.08139v2`):
  Section 2.3 (Eq. (12), Theorem 3 / Eq. (13)) and
  Section 3.3 (Eqs. (24)–(25) and surrounding displays).

## Formalization notes

In Theorem 3 (Eq. (13)), the compiled preprint states that the
$-\frac{\gamma_i}{\gamma}\rho_i$ terms cancel from the unnumbered display following Eq. (25) to
yield $\frac{\beta_0 \mathbf{C}^{-1}\mathbf{b}}{\mathbf{b}^\top \mathbf{C}^{-1}\mathbf{b}}$ in
general, which holds if and only if $\sum_{j=1}^k \gamma_j \rho_j(s)$ is proportional to
$\mathbf{C}^{-1}\mathbf{b}$. See `README.md` (`## Formalization Notes`) and
`WitnessesAndErrata.lean`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped NNReal ENNReal Topology Matrix

namespace Papers.arxiv_2105_08139

section CapmModelB

/-- Drift vector $\mathbf{g} = (\mu - r)\mathbf{b} + r\mathbf{1} \in \mathbb{R}^N$ for the CAPM
market without direct benchmark investment from Eq. (12). -/
def capmNoBenchDrift {N : ℕ} (r μ : ℝ) (b : Fin N → ℝ) (i : Fin N) : ℝ :=
  (μ - r) * b i + r

/-- Pointwise formula for `capmNoBenchDrift`. -/
@[simp]
theorem capmNoBenchDrift_apply {N : ℕ} (r μ : ℝ) (b : Fin N → ℝ) (i : Fin N) :
    capmNoBenchDrift r μ b i = (μ - r) * b i + r := by rfl

/-- Covariance matrix $\mathbf{A} = \mathbf{C} + \sigma^2 \mathbf{b}\mathbf{b}^\top \in
\mathbb{R}^{N \times N}$ from Eq. (12). -/
def capmNoBenchCovMatrix {N : ℕ} (σ : ℝ) (b : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ C i j + σ ^ 2 * b i * b j

/-- Entrywise formula for `capmNoBenchCovMatrix`. -/
@[simp]
theorem capmNoBenchCovMatrix_apply {N : ℕ} (σ : ℝ) (b : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    capmNoBenchCovMatrix σ b C i j = C i j + σ ^ 2 * b i * b j := by rfl

/-- Rectangular volatility matrix
$\mathbf{\Sigma}_B = [\sigma \mathbf{b} \;\; \mathrm{covSqrt}(\mathbf{C})]
\in \mathbb{R}^{N \times (N + 1)}$ matching the last $N$ rows of `capmVolMatrix`. -/
def capmNoBenchVolMatrix {N : ℕ} (σ : ℝ) (b : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin (N + 1)) ℝ :=
  Matrix.of fun i m ↦ Fin.cases (σ * b i) (fun n ↦ covSqrt C i n) m

/-- Left column `(i, 0)` of `capmNoBenchVolMatrix`. -/
@[simp]
theorem capmNoBenchVolMatrix_zero {N : ℕ} (σ : ℝ) (b : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    capmNoBenchVolMatrix σ b C i 0 = σ * b i := by rfl

/-- Right block `(i, n + 1)` of `capmNoBenchVolMatrix`. -/
@[simp]
theorem capmNoBenchVolMatrix_succ {N : ℕ} (σ : ℝ) (b : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) (i n : Fin N) :
    capmNoBenchVolMatrix σ b C i n.succ = covSqrt C i n := by rfl

/-- For positive-semidefinite `C`, `capmNoBenchVolMatrix σ b C * (capmNoBenchVolMatrix σ b C)ᵀ =
capmNoBenchCovMatrix σ b C`. -/
theorem capmNoBenchVolMatrix_mul_transpose {N : ℕ} (σ : ℝ) (b : Fin N → ℝ)
    {C : Matrix (Fin N) (Fin N) ℝ} (hC : C.PosSemidef) :
    capmNoBenchVolMatrix σ b C * (capmNoBenchVolMatrix σ b C)ᵀ = capmNoBenchCovMatrix σ b C := by
  have hsqrt : ∀ i j : Fin N, (∑ n : Fin N, covSqrt C i n * covSqrt C j n) = C i j := by
    intro i j
    have hmul : (covSqrt C * (covSqrt C)ᵀ) i j = C i j := by
      rw [covSqrt_mul_transpose_self hC]
    rw [Matrix.mul_apply] at hmul
    simp only [Matrix.transpose_apply] at hmul
    exact hmul
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp only [Matrix.transpose_apply, capmNoBenchVolMatrix_zero, capmNoBenchVolMatrix_succ,
    capmNoBenchCovMatrix_apply, hsqrt i j]
  ring

/-- Uniform ellipticity lower bound for `capmNoBenchCovMatrix σ b C` when `C.PosDef`. -/
theorem capmNoBench_quad_lower_bound {N : ℕ} (σ : ℝ) (b : Fin N → ℝ)
    {C : Matrix (Fin N) (Fin N) ℝ} (hC : C.PosDef) :
    ∃ ε > 0, ∀ x : Fin N → ℝ,
      ε * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((capmNoBenchCovMatrix σ b C).mulVec x) := by
  obtain ⟨ε, hε, hEllip⟩ := exists_pos_mulVec_le_of_posDef hC
  refine ⟨ε, hε, fun x ↦ ?_⟩
  have hquad : x ⬝ᵥ ((capmNoBenchCovMatrix σ b C).mulVec x) =
      x ⬝ᵥ C.mulVec x + σ ^ 2 * (b ⬝ᵥ x) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, capmNoBenchCovMatrix_apply]
    have hsplit : (∑ i : Fin N, x i * ∑ j : Fin N, (C i j + σ ^ 2 * b i * b j) * x j) =
        (∑ i : Fin N, x i * ∑ j : Fin N, C i j * x j) +
          σ ^ 2 * ∑ i : Fin N, ∑ j : Fin N, b i * b j * (x i * x j) := by
      have hterm (i : Fin N) :
          x i * (∑ j : Fin N, (C i j + σ ^ 2 * b i * b j) * x j) =
            (x i * ∑ j : Fin N, C i j * x j) +
              σ ^ 2 * ∑ j : Fin N, b i * b j * (x i * x j) := by
        have hinner : (∑ j : Fin N, (C i j + σ ^ 2 * b i * b j) * x j) =
            (∑ j : Fin N, C i j * x j) + ∑ j : Fin N, σ ^ 2 * b i * b j * x j := by
          simp_rw [add_mul, Finset.sum_add_distrib]
        rw [hinner, mul_add]
        congr 1
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsq : (∑ i : Fin N, b i * x i) ^ 2 =
        ∑ i : Fin N, ∑ j : Fin N, b i * b j * (x i * x j) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, hsq]
  have hnonneg : 0 ≤ σ ^ 2 * (b ⬝ᵥ x) ^ 2 := mul_nonneg (sq_nonneg σ) (sq_nonneg _)
  linarith [hEllip x]

/-- Continuous-time CAPM market without direct investment in the benchmark $S_0$, having $N$
risky assets driven by the $N + 1$ CAPM Brownian motions. -/
def capmNoBenchMarket {N : ℕ} (r μ σ : ℝ) (b : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) (hC : C.PosDef) :
    ContinuousMarket N (N + 1) where
  drift := fun _ ↦ capmNoBenchDrift r μ b
  rate := fun _ ↦ r
  vol := fun _ ↦ capmNoBenchVolMatrix σ b C
  measurable_drift := measurable_const
  measurable_rate := measurable_const
  measurable_vol := measurable_const
  bounded_drift := ⟨∑ i : Fin N, |capmNoBenchDrift r μ b i|, fun _ i ↦
    Finset.single_le_sum (fun l _ ↦ abs_nonneg (capmNoBenchDrift r μ b l)) (Finset.mem_univ i)⟩
  bounded_rate := ⟨|r|, fun _ ↦ le_rfl⟩
  bounded_vol := ⟨∑ i : Fin N, ∑ j : Fin (N + 1), |capmNoBenchVolMatrix σ b C i j|,
    fun _ i j ↦ Finset.single_le_sum
      (fun a _ ↦ Finset.sum_nonneg fun c _ ↦ abs_nonneg (capmNoBenchVolMatrix σ b C a c))
      (Finset.mem_univ i) |> le_trans
      (Finset.single_le_sum (fun c _ ↦ abs_nonneg (capmNoBenchVolMatrix σ b C i c))
        (Finset.mem_univ j))⟩
  ellipticityConst := (capmNoBench_quad_lower_bound σ b hC).choose
  ellipticityConst_pos := (capmNoBench_quad_lower_bound σ b hC).choose_spec.1
  uniformElliptic := fun _ x ↦ by
    rw [capmNoBenchVolMatrix_mul_transpose σ b hC.posSemidef]
    exact (capmNoBench_quad_lower_bound σ b hC).choose_spec.2 x

/-- The instantaneous drift vector of `capmNoBenchMarket` equals `capmNoBenchDrift r μ b`. -/
@[simp]
theorem capmNoBenchMarket_drift {N : ℕ} (r μ σ : ℝ) (b : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) (hC : C.PosDef) (s : ℝ≥0) :
    (capmNoBenchMarket r μ σ b C hC).drift s = capmNoBenchDrift r μ b := by rfl

/-- The instantaneous short rate of `capmNoBenchMarket` equals `r`. -/
@[simp]
theorem capmNoBenchMarket_rate {N : ℕ} (r μ σ : ℝ) (b : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) (hC : C.PosDef) (s : ℝ≥0) :
    (capmNoBenchMarket r μ σ b C hC).rate s = r := by rfl

/-- The instantaneous volatility matrix of `capmNoBenchMarket` equals
`capmNoBenchVolMatrix σ b C`. -/
@[simp]
theorem capmNoBenchMarket_vol {N : ℕ} (r μ σ : ℝ) (b : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) (hC : C.PosDef) (s : ℝ≥0) :
    (capmNoBenchMarket r μ σ b C hC).vol s = capmNoBenchVolMatrix σ b C := by rfl

/-- The instantaneous covariance matrix of `capmNoBenchMarket` equals
`capmNoBenchCovMatrix σ b C`. -/
@[simp]
theorem capmNoBenchMarket_cov {N : ℕ} (r μ σ : ℝ) (b : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) (hC : C.PosDef) (s : ℝ≥0) :
    (capmNoBenchMarket r μ σ b C hC).cov s = capmNoBenchCovMatrix σ b C := by
  rw [ContinuousMarket.cov_def, capmNoBenchMarket_vol]
  exact capmNoBenchVolMatrix_mul_transpose σ b hC.posSemidef

/-- Embedding an $N$-asset portfolio `π` into the $(N + 1)$-asset CAPM market with zero benchmark
weight (`Fin.cons 0 π`) preserves expected terminal utility verbatim. -/
theorem expectedTerminalUtility_capm_cons_zero {N : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin (N + 1) → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (r μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (b : Fin N → ℝ) {C : Matrix (Fin N) (Fin N) ℝ} (hC : C.PosDef) {k : ℕ}
    (γ : ℝ) (γBench : Fin k → ℝ) (ρ : Fin k → ℝ≥0 → Fin N → ℝ) (T : ℝ≥0)
    (π : ℝ≥0 → Ω → Fin N → ℝ) :
    expectedTerminalUtility hW (capmMarket r μ σ hσ b C hC) γ γBench
        (fun j s ↦ Fin.cons 0 (ρ j s)) T (fun s ω ↦ Fin.cons 0 (π s ω)) =
      expectedTerminalUtility hW (capmNoBenchMarket r μ σ b C hC) γ γBench ρ T π := by
  have hdrift_eq (s : ℝ≥0) (ω : Ω) (σp : ℝ≥0 → Ω → Fin N → ℝ) :
      portfolioDriftRate (capmMarket r μ σ hσ b C hC) (fun t ω' ↦ Fin.cons 0 (σp t ω')) s ω =
        portfolioDriftRate (capmNoBenchMarket r μ σ b C hC) σp s ω := by
    simp only [portfolioDriftRate_apply, capmMarket_drift, capmMarket_rate, capmMarket_vol,
      capmNoBenchMarket_drift, capmNoBenchMarket_rate, capmNoBenchMarket_vol, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ, capmDrift_zero, capmDrift_succ, capmNoBenchDrift_apply,
      capmVolMatrix_zero_zero, capmVolMatrix_zero_succ, capmVolMatrix_succ_zero,
      capmVolMatrix_succ_succ, capmNoBenchVolMatrix_zero, capmNoBenchVolMatrix_succ]
    congr 1
    · congr 1
      · simp only [zero_mul, zero_add]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      · simp
    · simp
  have hdiff_eq (m : Fin (N + 1)) (s : ℝ≥0) (ω : Ω) (σp : ℝ≥0 → Ω → Fin N → ℝ) :
      portfolioDiffRate (capmMarket r μ σ hσ b C hC) (fun t ω' ↦ Fin.cons 0 (σp t ω')) m s ω =
        portfolioDiffRate (capmNoBenchMarket r μ σ b C hC) σp m s ω := by
    induction m using Fin.cases with
    | zero =>
      simp [portfolioDiffRate_apply, capmMarket_vol, capmNoBenchMarket_vol, Fin.sum_univ_succ]
    | succ n =>
      simp [portfolioDiffRate_apply, capmMarket_vol, capmNoBenchMarket_vol, Fin.sum_univ_succ]
  have hw_eq (s : ℝ≥0) (ω : Ω) (σp : ℝ≥0 → Ω → Fin N → ℝ) :
      wealthProcess hW (capmMarket r μ σ hσ b C hC) (fun t ω' ↦ Fin.cons 0 (σp t ω')) s ω =
        wealthProcess hW (capmNoBenchMarket r μ σ b C hC) σp s ω := by
    simp only [wealthProcess_apply, wealthLogProcess_apply]
    congr 2
    · exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ hdrift_eq t ω σp
    · congr 1
      ext m t ω'
      exact hdiff_eq m t ω' σp
  simp only [expectedTerminalUtility_def, terminalUtility_apply, hw_eq]

/-- Weighted benchmark portfolio
$\mathbf{w}(s) = \sum_{j=1}^k \gamma_j \rho_j(s) \in \mathbb{R}^N$. -/
def weightedBenchPortfolio {N k : ℕ} (γBench : Fin k → ℝ)
    (ρ : Fin k → ℝ≥0 → Fin N → ℝ) (s : ℝ≥0) (i : Fin N) : ℝ :=
  ∑ j : Fin k, γBench j * ρ j s i

/-- Pointwise evaluation of `weightedBenchPortfolio`. -/
@[simp, grind =]
theorem weightedBenchPortfolio_apply {N k : ℕ} (γBench : Fin k → ℝ)
    (ρ : Fin k → ℝ≥0 → Fin N → ℝ) (s : ℝ≥0) (i : Fin N) :
    weightedBenchPortfolio γBench ρ s i = ∑ j : Fin k, γBench j * ρ j s i := by rfl

/-- Repaired optimal portfolio for Theorem 3 (Eq. (13)) when direct benchmark
investment is unavailable:
$$\mathbf{p}^*(s) = -\frac{1}{\gamma} \mathbf{w}(s) +
\frac{\beta_0 + \frac{1}{\gamma} (\mathbf{w}(s) \cdot \mathbf{b})}
{\mathbf{b} \cdot \mathbf{C}^{-1} \mathbf{b}}
\mathbf{C}^{-1} \mathbf{b}, \qquad \mathbf{w}(s) = \sum_{j=1}^k \gamma_j \rho_j(s).$$ -/
def optimalCapmNoBenchPortfolio {N : ℕ} (γ β₀ : ℝ) (b : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) {k : ℕ} (γBench : Fin k → ℝ)
    (ρ : Fin k → ℝ≥0 → Fin N → ℝ) (s : ℝ≥0) (i : Fin N) : ℝ :=
  let w := weightedBenchPortfolio γBench ρ s;
  let cInvB := C⁻¹.mulVec b;
  let denom := b ⬝ᵥ cInvB;
  let alpha := (β₀ + (1 / γ) * (w ⬝ᵥ b)) / denom;
  -(1 / γ) * w i + alpha * cInvB i

/-- Pointwise evaluation of `optimalCapmNoBenchPortfolio`. -/
@[simp, grind =]
theorem optimalCapmNoBenchPortfolio_apply {N : ℕ} (γ β₀ : ℝ) (b : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) {k : ℕ} (γBench : Fin k → ℝ)
    (ρ : Fin k → ℝ≥0 → Fin N → ℝ) (s : ℝ≥0) (i : Fin N) :
    optimalCapmNoBenchPortfolio γ β₀ b C γBench ρ s i =
      -(1 / γ) * weightedBenchPortfolio γBench ρ s i +
        ((β₀ + (1 / γ) * (weightedBenchPortfolio γBench ρ s ⬝ᵥ b)) /
          (b ⬝ᵥ C⁻¹.mulVec b)) * (C⁻¹.mulVec b i) := by rfl

/-- `optimalCapmNoBenchPortfolio` satisfies $\mathbf{b} \cdot \mathbf{p}^*(s) = \beta_0$ whenever
$\mathbf{b} \ne \mathbf{0}$ and $\mathbf{C}$ is positive definite. -/
theorem dotProduct_optimalCapmNoBenchPortfolio {N : ℕ} (γ β₀ : ℝ) {b : Fin N → ℝ}
    (hb : b ≠ 0) {C : Matrix (Fin N) (Fin N) ℝ} (hC : C.PosDef)
    {k : ℕ} (γBench : Fin k → ℝ) (ρ : Fin k → ℝ≥0 → Fin N → ℝ) (s : ℝ≥0) :
    b ⬝ᵥ optimalCapmNoBenchPortfolio γ β₀ b C γBench ρ s = β₀ := by
  let w := weightedBenchPortfolio γBench ρ s
  let cInvB := C⁻¹.mulVec b
  have hdenom : 0 < b ⬝ᵥ cInvB := (posDef_inv_of_posDef hC).dotProduct_mulVec_pos hb
  have hdot : b ⬝ᵥ optimalCapmNoBenchPortfolio γ β₀ b C γBench ρ s =
      -(1 / γ) * (b ⬝ᵥ w) + ((β₀ + (1 / γ) * (w ⬝ᵥ b)) / (b ⬝ᵥ cInvB)) * (b ⬝ᵥ cInvB) := by
    simp only [dotProduct, optimalCapmNoBenchPortfolio_apply, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdot, div_mul_cancel₀ _ hdenom.ne', dotProduct_comm w b]
  ring

/-- `optimalCapmNoBenchPortfolio` is a deterministic bounded portfolio whenever all benchmark
portfolios `ρ j` are deterministic and bounded. -/
theorem isDeterministicBoundedPortfolio_optimalCapmNoBenchPortfolio {N : ℕ} (γ : ℝ)
    (β₀ : ℝ) (b : Fin N → ℝ) (C : Matrix (Fin N) (Fin N) ℝ)
    {k : ℕ} (γBench : Fin k → ℝ) {ρ : Fin k → ℝ≥0 → Fin N → ℝ}
    (hρ : ∀ j : Fin k, IsDeterministicBoundedPortfolio N (ρ j)) :
    IsDeterministicBoundedPortfolio N (optimalCapmNoBenchPortfolio γ β₀ b C γBench ρ) := by
  have hw_meas (i : Fin N) : Measurable (fun s ↦ weightedBenchPortfolio γBench ρ s i) :=
    Finset.measurable_fun_sum Finset.univ fun j _ ↦
      (((isDeterministicBoundedPortfolio_iff _ _).mp (hρ j)).1 i).const_mul (γBench j)
  have halpha_meas : Measurable (fun s ↦
      (β₀ + (1 / γ) * (weightedBenchPortfolio γBench ρ s ⬝ᵥ b)) / (b ⬝ᵥ C⁻¹.mulVec b)) := by
    have hdot : Measurable (fun s ↦ weightedBenchPortfolio γBench ρ s ⬝ᵥ b) :=
      Finset.measurable_fun_sum Finset.univ fun i _ ↦ (hw_meas i).mul_const (b i)
    exact (measurable_const.add (hdot.const_mul (1 / γ))).div_const (b ⬝ᵥ C⁻¹.mulVec b)
  rw [isDeterministicBoundedPortfolio_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [optimalCapmNoBenchPortfolio_apply]
    exact ((hw_meas i).const_mul (-(1 / γ))).add (halpha_meas.mul_const (C⁻¹.mulVec b i))
  · choose Cρ hCρ using fun j : Fin k ↦ ((isDeterministicBoundedPortfolio_iff _ _).mp (hρ j)).2
    let Cρ' : Fin k → ℝ := fun j ↦ max 0 (Cρ j)
    let MW : ℝ := ∑ j : Fin k, |γBench j| * Cρ' j
    have hw_bdd (s : ℝ≥0) (i : Fin N) : |weightedBenchPortfolio γBench ρ s i| ≤ MW := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((hCρ j s i).trans (le_max_right 0 (Cρ j))) (abs_nonneg _)
    let CB : ℝ := ∑ i : Fin N, |b i|
    let cInvB : Fin N → ℝ := C⁻¹.mulVec b
    let MC : ℝ := ∑ i : Fin N, |cInvB i|
    let denom : ℝ := b ⬝ᵥ cInvB
    let MAlpha : ℝ := (|β₀| + |1 / γ| * (MW * CB)) / |denom|
    refine ⟨|-(1 / γ)| * MW + MAlpha * MC, fun s i ↦ ?_⟩
    rw [optimalCapmNoBenchPortfolio_apply]
    have hdot_bdd : |weightedBenchPortfolio γBench ρ s ⬝ᵥ b| ≤ MW * CB := by
      simp only [dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ l : Fin N, |weightedBenchPortfolio γBench ρ s l * b l|
          ≤ ∑ l : Fin N, MW * |b l| := Finset.sum_le_sum fun l _ ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hw_bdd s l) (abs_nonneg _)
        _ = MW * CB := by rw [← Finset.mul_sum]
    have halpha_bdd :
        |(β₀ + (1 / γ) * (weightedBenchPortfolio γBench ρ s ⬝ᵥ b)) / denom| ≤ MAlpha := by
      rw [abs_div]
      refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
      calc |β₀ + (1 / γ) * (weightedBenchPortfolio γBench ρ s ⬝ᵥ b)|
          ≤ |β₀| + |(1 / γ) * (weightedBenchPortfolio γBench ρ s ⬝ᵥ b)| := abs_add_le _ _
        _ = |β₀| + |1 / γ| * |weightedBenchPortfolio γBench ρ s ⬝ᵥ b| := by rw [abs_mul]
        _ ≤ |β₀| + |1 / γ| * (MW * CB) := by gcongr
    have hc_bdd : |cInvB i| ≤ MC :=
      Finset.single_le_sum (fun l _ ↦ abs_nonneg (cInvB l)) (Finset.mem_univ i)
    calc |-(1 / γ) * weightedBenchPortfolio γBench ρ s i +
          ((β₀ + (1 / γ) * (weightedBenchPortfolio γBench ρ s ⬝ᵥ b)) / denom) * cInvB i|
        ≤ |-(1 / γ) * weightedBenchPortfolio γBench ρ s i| +
          |((β₀ + (1 / γ) * (weightedBenchPortfolio γBench ρ s ⬝ᵥ b)) / denom) * cInvB i| :=
            abs_add_le _ _
      _ = |-(1 / γ)| * |weightedBenchPortfolio γBench ρ s i| +
          |(β₀ + (1 / γ) * (weightedBenchPortfolio γBench ρ s ⬝ᵥ b)) / denom| * |cInvB i| := by
            rw [abs_mul, abs_mul]
      _ ≤ |-(1 / γ)| * MW + MAlpha * MC := by
            refine add_le_add
              (mul_le_mul_of_nonneg_left (hw_bdd s i) (abs_nonneg _))
              (mul_le_mul halpha_bdd hc_bdd (abs_nonneg _) (by positivity))

/-- Pointwise Lagrangian orthogonality for `optimalCapmNoBenchPortfolio` over all portfolios
satisfying `b ⬝ᵥ p = β₀`. -/
theorem optimalCapmNoBenchPortfolio_orth {N : ℕ} (r μ σ β₀ : ℝ) {b : Fin N → ℝ} (hb : b ≠ 0)
    {C : Matrix (Fin N) (Fin N) ℝ} (hC : C.PosDef) {γ : ℝ} (hγ : γ ≠ 0)
    {k : ℕ} (γBench : Fin k → ℝ) (ρ : Fin k → ℝ≥0 → Fin N → ℝ) (s : ℝ≥0)
    {p : Fin N → ℝ} (hp : b ⬝ᵥ p = β₀) :
    (p - optimalCapmNoBenchPortfolio γ β₀ b C γBench ρ s) ⬝ᵥ (fun i ↦
      (capmNoBenchDrift r μ b i - r) -
      (∑ j : Fin k, γBench j * (capmNoBenchCovMatrix σ b C).mulVec (ρ j s) i) -
      γ * (capmNoBenchCovMatrix σ b C).mulVec
        (optimalCapmNoBenchPortfolio γ β₀ b C γBench ρ s) i) = 0 := by
  let w := weightedBenchPortfolio γBench ρ s
  let cInvB := C⁻¹.mulVec b
  let denom := b ⬝ᵥ cInvB
  let alpha := (β₀ + (1 / γ) * (w ⬝ᵥ b)) / denom
  let pOpt := optimalCapmNoBenchPortfolio γ β₀ b C γBench ρ s
  have hC_inv : C.mulVec cInvB = b := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv C (isUnit_det_of_posDef hC), Matrix.one_mulVec]
  have hA_linear (q : Fin N → ℝ) :
      (capmNoBenchCovMatrix σ b C).mulVec q =
        fun i ↦ C.mulVec q i + σ ^ 2 * (b ⬝ᵥ q) * b i := by
    ext i
    simp only [Matrix.mulVec, dotProduct, capmNoBenchCovMatrix_apply, add_mul,
      Finset.sum_add_distrib]
    congr 1
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  have hsum_A (i : Fin N) :
      (∑ j : Fin k, γBench j * (capmNoBenchCovMatrix σ b C).mulVec (ρ j s) i) =
        C.mulVec w i + σ ^ 2 * (b ⬝ᵥ w) * b i := by
    simp_rw [hA_linear, mul_add, Finset.sum_add_distrib]
    congr 1
    · simp only [Matrix.mulVec, dotProduct, w, weightedBenchPortfolio]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    · simp only [dotProduct, w, weightedBenchPortfolio]
      have hL : (∑ j : Fin k, γBench j * (σ ^ 2 * (∑ l : Fin N, b l * ρ j s l) * b i)) =
          ∑ j : Fin k, ∑ l : Fin N, γBench j * σ ^ 2 * b l * ρ j s l * b i := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      have hR : σ ^ 2 * (∑ l : Fin N, b l * ∑ j : Fin k, γBench j * ρ j s l) * b i =
          ∑ l : Fin N, ∑ j : Fin k, γBench j * σ ^ 2 * b l * ρ j s l * b i := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hL, hR, Finset.sum_comm]
  have hpOpt_vec : pOpt = (-(1 / γ)) • w + alpha • cInvB := by
    ext i
    simp only [pOpt, optimalCapmNoBenchPortfolio_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      w, cInvB, denom, alpha]
  have hC_opt : C.mulVec pOpt = (-(1 / γ)) • C.mulVec w + alpha • b := by
    rw [hpOpt_vec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hC_inv]
  have hb_opt : b ⬝ᵥ pOpt = β₀ := dotProduct_optimalCapmNoBenchPortfolio γ β₀ hb hC γBench ρ s
  let lam : ℝ := (μ - r) - σ ^ 2 * (b ⬝ᵥ w) - γ * alpha - γ * σ ^ 2 * β₀
  have hres (i : Fin N) :
      (capmNoBenchDrift r μ b i - r) -
        (∑ j : Fin k, γBench j * (capmNoBenchCovMatrix σ b C).mulVec (ρ j s) i) -
        γ * (capmNoBenchCovMatrix σ b C).mulVec
          (optimalCapmNoBenchPortfolio γ β₀ b C γBench ρ s) i = lam * b i := by
    change (capmNoBenchDrift r μ b i - r) -
      (∑ j : Fin k, γBench j * (capmNoBenchCovMatrix σ b C).mulVec (ρ j s) i) -
      γ * (capmNoBenchCovMatrix σ b C).mulVec pOpt i = lam * b i
    rw [hsum_A i, hA_linear pOpt, hC_opt, hb_opt]
    simp only [capmNoBenchDrift_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, lam]
    field_simp
    ring
  simp_rw [hres]
  change (p - pOpt) ⬝ᵥ (fun i ↦ lam * b i) = 0
  have hdot : (p - pOpt) ⬝ᵥ (fun i ↦ lam * b i) = lam * (b ⬝ᵥ p - b ⬝ᵥ pOpt) := by
    simp only [dotProduct, Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdot, hp, hb_opt, sub_self, mul_zero]

/-- Pointwise Hamiltonian optimality of `optimalCapmNoBenchPortfolio` over all portfolios
satisfying `b ⬝ᵥ p = β₀`. -/
theorem terminalHamiltonian_capmNoBench_le_optimal {N : ℕ} (r μ σ β₀ : ℝ) {b : Fin N → ℝ}
    (hb : b ≠ 0) {C : Matrix (Fin N) (Fin N) ℝ} (hC : C.PosDef)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {k : ℕ} (γBench : Fin k → ℝ)
    (ρ : Fin k → ℝ≥0 → Fin N → ℝ) (s : ℝ≥0) {p : Fin N → ℝ} (hp : b ⬝ᵥ p = β₀) :
    terminalHamiltonian (capmNoBenchMarket r μ σ b C hC) γ γBench ρ s p ≤
      terminalHamiltonian (capmNoBenchMarket r μ σ b C hC) γ γBench ρ s
        (optimalCapmNoBenchPortfolio γ β₀ b C γBench ρ s) := by
  rw [terminalHamiltonian_apply, terminalHamiltonian_apply,
    capmNoBenchMarket_drift, capmNoBenchMarket_rate]
  refine quadHamiltonianSlice_le_of_posDef
    ((capmNoBenchMarket r μ σ b C hC).cov_posDef s) (capmNoBenchDrift r μ b) r γ hγ0.le hγ1.le
    γBench (fun j ↦ ρ j s) p (optimalCapmNoBenchPortfolio γ β₀ b C γBench ρ s) ?_
  simpa only [capmNoBenchMarket_cov] using
    optimalCapmNoBenchPortfolio_orth r μ σ β₀ hb hC hγ0.ne' γBench ρ s hp

/-- Strict pointwise suboptimality of any `p ≠ optimalCapmNoBenchPortfolio` satisfying
`b ⬝ᵥ p = β₀`. -/
theorem terminalHamiltonian_capmNoBench_lt_optimal {N : ℕ} (r μ σ β₀ : ℝ) {b : Fin N → ℝ}
    (hb : b ≠ 0) {C : Matrix (Fin N) (Fin N) ℝ} (hC : C.PosDef)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {k : ℕ} (γBench : Fin k → ℝ)
    (ρ : Fin k → ℝ≥0 → Fin N → ℝ) (s : ℝ≥0) {p : Fin N → ℝ} (hp : b ⬝ᵥ p = β₀)
    (hne : p ≠ optimalCapmNoBenchPortfolio γ β₀ b C γBench ρ s) :
    terminalHamiltonian (capmNoBenchMarket r μ σ b C hC) γ γBench ρ s p <
      terminalHamiltonian (capmNoBenchMarket r μ σ b C hC) γ γBench ρ s
        (optimalCapmNoBenchPortfolio γ β₀ b C γBench ρ s) := by
  rw [terminalHamiltonian_apply, terminalHamiltonian_apply,
    capmNoBenchMarket_drift, capmNoBenchMarket_rate]
  refine quadHamiltonianSlice_lt_of_posDef
    ((capmNoBenchMarket r μ σ b C hC).cov_posDef s) (capmNoBenchDrift r μ b) r γ hγ0 hγ1
    γBench (fun j ↦ ρ j s) hne ?_
  simpa only [capmNoBenchMarket_cov] using
    optimalCapmNoBenchPortfolio_orth r μ σ β₀ hb hC hγ0.ne' γBench ρ s hp

/-- **Repaired Theorem 3** (Eq. (13) of `arXiv:2105.08139v2`): when direct
investment in the CAPM benchmark $S_0$ is unavailable, on any filtered probability space carrying an
`(N + 1)`-dimensional independent continuous filtered Brownian motion `W`, under the standing
feasibility condition $\mathbf{b} \ne \mathbf{0}$, among all bounded portfolios
$\pi : \mathbb{R}_{\ge 0} \times \Omega \to \mathbb{R}^N$ satisfying
$\mathbf{b} \cdot \pi(t) = \beta_0$, expected terminal utility $\mathbb{E}[\mathcal{U}]$ is
maximized by `optimalCapmNoBenchPortfolio`:
$$\mathbf{p}^*(t) = -\frac{1}{\gamma} \mathbf{w}(t) +
\frac{\beta_0 + \frac{1}{\gamma}(\mathbf{w}(t) \cdot \mathbf{b})}
{\mathbf{b} \cdot \mathbf{C}^{-1} \mathbf{b}} \mathbf{C}^{-1} \mathbf{b}, \qquad
\mathbf{w}(t) = \sum_{j=1}^k \gamma_j \rho_j(t).$$
(See `README.md` (`## Formalization Notes`) and `thm_capm_new_counterexample` for the uncancelled
$\rho_j$ terms in Eq. (13) of the source preprint.) -/
theorem optimalCapmNoBenchPortfolio_is_optimal {N : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin (N + 1) → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ m : Fin (N + 1), ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (r μ σ β₀ : ℝ) {b : Fin N → ℝ}
    (hb : b ≠ 0) {C : Matrix (Fin N) (Fin N) ℝ} (hC : C.PosDef)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {k : ℕ} (γBench : Fin k → ℝ)
    {ρ : Fin k → ℝ≥0 → Fin N → ℝ}
    (hρ : ∀ j : Fin k, IsDeterministicBoundedPortfolio N (ρ j))
    (T : ℝ≥0) :
    IsDeterministicBoundedPortfolio N (optimalCapmNoBenchPortfolio γ β₀ b C γBench ρ) ∧
      (∀ s : ℝ≥0, b ⬝ᵥ optimalCapmNoBenchPortfolio γ β₀ b C γBench ρ s = β₀) ∧
      ∀ (π : ℝ≥0 → Ω → Fin N → ℝ),
        IsBoundedPortfolio ℱ N π →
        (∀ s ω, b ⬝ᵥ π s ω = β₀) →
          expectedTerminalUtility hW (capmNoBenchMarket r μ σ b C hC) γ γBench ρ T π ≤
            expectedTerminalUtility hW (capmNoBenchMarket r μ σ b C hC) γ γBench ρ T
              (fun s _ ↦ optimalCapmNoBenchPortfolio γ β₀ b C γBench ρ s) := by
  have hOpt_det :=
    isDeterministicBoundedPortfolio_optimalCapmNoBenchPortfolio γ β₀ b C γBench hρ
  refine ⟨hOpt_det, dotProduct_optimalCapmNoBenchPortfolio γ β₀ hb hC γBench ρ,
    fun π hπ hbeta ↦ ?_⟩
  exact expectedTerminalUtility_le_of_pointwise_le hW hcW (capmNoBenchMarket r μ σ b C hC) γ
    γBench hρ T hπ hOpt_det fun s ω _ ↦
      terminalHamiltonian_capmNoBench_le_optimal r μ σ β₀ hb hC hγ0 hγ1 γBench ρ s (hbeta s ω)

/-- Strict suboptimality of any non-optimal constant beta-constrained portfolio in
`capmNoBenchMarket` for constant benchmarks and positive horizon `T > 0`. -/
theorem expectedTerminalUtility_capmNoBench_const_lt_optimal {N : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin (N + 1) → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ m : Fin (N + 1), ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (r μ σ β₀ : ℝ)
    {b : Fin N → ℝ} (hb : b ≠ 0) {C : Matrix (Fin N) (Fin N) ℝ} (hC : C.PosDef)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {k : ℕ} (γBench : Fin k → ℝ)
    (ρ : Fin k → ℝ≥0 → Fin N → ℝ)
    (hρ_const : ∀ (j : Fin k) (s : ℝ≥0), ρ j s = ρ j 0)
    {T : ℝ≥0} (hT : 0 < T) {p : Fin N → ℝ} (hp : b ⬝ᵥ p = β₀)
    (hne : p ≠ optimalCapmNoBenchPortfolio γ β₀ b C γBench ρ 0) :
    expectedTerminalUtility hW (capmNoBenchMarket r μ σ b C hC) γ γBench ρ T (fun _ _ ↦ p) <
      expectedTerminalUtility hW (capmNoBenchMarket r μ σ b C hC) γ γBench ρ T
        (fun _ _ ↦ optimalCapmNoBenchPortfolio γ β₀ b C γBench ρ 0) :=
  expectedTerminalUtility_lt_of_pointwise_lt hW hcW (capmNoBenchMarket r μ σ b C hC) γ γBench ρ
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ by simp [capmNoBenchMarket_cov]) hρ_const hT
    (terminalHamiltonian_capmNoBench_lt_optimal r μ σ β₀ hb hC hγ0 hγ1 γBench ρ 0 hp hne)

/-- When $\gamma_1 = \dots = \gamma_k = 0$ (no relative-wealth benchmark terms),
`optimalCapmNoBenchPortfolio` reduces to the benchmark-independent portfolio
$\frac{\beta_0 \mathbf{C}^{-1}\mathbf{b}}{\mathbf{b}^\top \mathbf{C}^{-1}\mathbf{b}}$. -/
theorem optimalCapmNoBenchPortfolio_zero_bench {N : ℕ} (γ β₀ : ℝ) (b : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) {k : ℕ} (ρ : Fin k → ℝ≥0 → Fin N → ℝ) (s : ℝ≥0) :
    optimalCapmNoBenchPortfolio γ β₀ b C (0 : Fin k → ℝ) ρ s =
      fun i ↦ (β₀ / (b ⬝ᵥ C⁻¹.mulVec b)) * (C⁻¹.mulVec b i) := by
  have hw0 : weightedBenchPortfolio (0 : Fin k → ℝ) ρ s = 0 := by
    ext l
    simp [weightedBenchPortfolio]
  ext i
  rw [optimalCapmNoBenchPortfolio_apply, hw0, zero_dotProduct]
  simp

/-- Exact necessary-and-sufficient characterization of when `optimalCapmNoBenchPortfolio` reduces
to the benchmark-independent formula $\frac{\beta_0 \mathbf{C}^{-1}\mathbf{b}}{\mathbf{b}^\top
\mathbf{C}^{-1}\mathbf{b}}$ of Eq. (13): this holds if and only if the weighted
benchmark vector $\sum_{j=1}^k \gamma_j \rho_j(s)$ is proportional to
$\mathbf{C}^{-1}\mathbf{b}$. -/
theorem optimalCapmNoBenchPortfolio_eq_claimed_iff {N : ℕ} {γ : ℝ} (hγ : γ ≠ 0) (β₀ : ℝ)
    {b : Fin N → ℝ} (hb : b ≠ 0) {C : Matrix (Fin N) (Fin N) ℝ} (hC : C.PosDef)
    {k : ℕ} (γBench : Fin k → ℝ) (ρ : Fin k → ℝ≥0 → Fin N → ℝ) (s : ℝ≥0) :
    optimalCapmNoBenchPortfolio γ β₀ b C γBench ρ s =
        (fun i ↦ (β₀ / (b ⬝ᵥ C⁻¹.mulVec b)) * (C⁻¹.mulVec b i)) ↔
      ∃ c : ℝ, weightedBenchPortfolio γBench ρ s = fun i ↦ c * (C⁻¹.mulVec b i) := by
  let w := weightedBenchPortfolio γBench ρ s
  let cInvB := C⁻¹.mulVec b
  let denom := b ⬝ᵥ cInvB
  have hdenom : 0 < denom := (posDef_inv_of_posDef hC).dotProduct_mulVec_pos hb
  have hdenom_ne : denom ≠ 0 := hdenom.ne'
  constructor
  · intro heq
    refine ⟨(w ⬝ᵥ b) / denom, ?_⟩
    ext i
    have hi := congrFun heq i
    simp only [optimalCapmNoBenchPortfolio_apply] at hi
    have hdiff : -(1 / γ) * (w i - ((w ⬝ᵥ b) / denom) * cInvB i) = 0 := by
      calc -(1 / γ) * (w i - ((w ⬝ᵥ b) / denom) * cInvB i)
          = (-(1 / γ) * w i + ((β₀ + (1 / γ) * (w ⬝ᵥ b)) / denom) * cInvB i) -
              (β₀ / denom) * cInvB i := by ring
        _ = 0 := sub_eq_zero.mpr hi
    rcases mul_eq_zero.mp hdiff with hzero | hzero
    · exact absurd (neg_eq_zero.mp hzero) (one_div_ne_zero hγ)
    · exact sub_eq_zero.mp hzero
  · rintro ⟨c, hc⟩
    have hwb : w ⬝ᵥ b = c * denom := by
      simp only [dotProduct, denom, cInvB]
      have hwc : ∀ i : Fin N, w i = c * (C⁻¹.mulVec b i) := fun i ↦ congrFun hc i
      simp_rw [hwc]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    ext i
    have hwi : w i = c * cInvB i := congrFun hc i
    simp only [optimalCapmNoBenchPortfolio_apply]
    change -(1 / γ) * w i + ((β₀ + (1 / γ) * (w ⬝ᵥ b)) / denom) * cInvB i =
      (β₀ / denom) * cInvB i
    have halpha : (β₀ + (1 / γ) * (c * denom)) / denom = β₀ / denom + (1 / γ) * c := by
      field_simp [hdenom_ne]
    rw [hwi, hwb, halpha]
    ring

end CapmModelB

end Papers.arxiv_2105_08139

end
