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

public import Papers.arxiv_2105_08139.TerminalOptimization

/-!
# Continuous-Time CAPM Portfolio Optimization with Tradable Benchmark

This module formalizes the continuous-time Capital Asset Pricing Model (CAPM) market with a
tradable benchmark risky asset $S_0$ and $N$ additional risky assets $S_1, \dots, S_N$ under the
market-exposure constraint $\pi_0(t) + \mathbf{b} \cdot \pi_{1..N}(t) = \beta_0$ on an arbitrary
filtered probability space `(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t \ge 0}, \mathbb{P})` carrying
an `(N + 1)`-dimensional independent filtered continuous Brownian motion `W`, from
`arXiv:2105.08139v2` (Andrey Sarantsev, "Optimal Portfolio with Power Utility of Absolute and
Relative Wealth"), Section 2.3 and Section 3.2, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_08139.capmDrift`, `Papers.arxiv_2105_08139.capmCovMatrix`,
  `Papers.arxiv_2105_08139.capmVolMatrix`, `Papers.arxiv_2105_08139.capmMarket`:
  continuous-time CAPM market with $N + 1$ risky assets and $N + 1$ independent Brownian motions.
* `Papers.arxiv_2105_08139.HasPortfolioBeta`, `Papers.arxiv_2105_08139.capmBenchCovHead`,
  `Papers.arxiv_2105_08139.capmBenchCovTail`, `Papers.arxiv_2105_08139.optimalCapmPortfolio`:
  beta-constraint predicate, benchmark-covariance vector $(v_0, \mathbf{v})$, and repaired
  optimal portfolio.
* `Papers.arxiv_2105_08139.optimalCapmPortfolio_is_optimal`,
  `Papers.arxiv_2105_08139.expectedTerminalUtility_capm_const_lt_optimal`: beta-constrained
  optimization when $S_0$ is tradable (repaired Theorem 2, Eq. (11)).
* `Papers.arxiv_2105_08139.optimalCapmPortfolio_single_mixed_benchmark`: Example 3 reduction to
  pure benchmark and risk-free bond allocation when $\rho_1 = \theta \mathbf{e}_0$.

## Source correspondence

* `main.tex` (`arXiv:2105.08139v2`):
  Section 2.3 (Eqs. (5)–(11), Theorem 2, Example 3) and
  Section 3.2 (Eqs. (19)–(23) and surrounding displays).

## Formalization Notes

In Theorem 2 (Eq. (11)), the compiled preprint prints
$\mathbf{q}^*(t) = \sigma^2 \mathbf{C}^{-1}(\mathbf{v}(t) - v_0(t)\mathbf{b})$ instead of
$\mathbf{q}^*(t) = -\frac{1}{\gamma}\mathbf{C}^{-1}(\mathbf{v}(t) - v_0(t)\mathbf{b})$.
See `README.md` (`## Formalization Notes`) and `WitnessesAndErrata.lean`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped NNReal ENNReal Topology Matrix

namespace Papers.arxiv_2105_08139

section CapmModelA

/-- CAPM drift vector $\mathbf{g} = \mu \begin{bmatrix} 1 \\ \mathbf{b} \end{bmatrix} +
r \begin{bmatrix} 0 \\ \mathbf{1} - \mathbf{b} \end{bmatrix} \in \mathbb{R}^{N + 1}$ from
Eq. (7). -/
def capmDrift {N : ℕ} (r μ : ℝ) (b : Fin N → ℝ) : Fin (N + 1) → ℝ :=
  Fin.cons μ (fun i : Fin N ↦ μ * b i + r * (1 - b i))

/-- Head entry of `capmDrift`. -/
@[simp]
theorem capmDrift_zero {N : ℕ} (r μ : ℝ) (b : Fin N → ℝ) :
    capmDrift r μ b 0 = μ := by rfl

/-- Tail entries of `capmDrift`. -/
@[simp]
theorem capmDrift_succ {N : ℕ} (r μ : ℝ) (b : Fin N → ℝ) (i : Fin N) :
    capmDrift r μ b i.succ = μ * b i + r * (1 - b i) := by rfl

/-- CAPM equity-premium proportionality for each non-benchmark risky asset:
$g_i - r = \beta_i (g_0 - r)$. -/
theorem capmDrift_succ_sub_rate {N : ℕ} (r μ : ℝ) (b : Fin N → ℝ) (i : Fin N) :
    capmDrift r μ b i.succ - r = b i * (capmDrift r μ b 0 - r) := by
  simp
  ring_nf

/-- Excess return `capmDrift r μ b - r • 1 = (μ - r) • [1, b]`. -/
theorem capmDrift_sub_rate {N : ℕ} (r μ : ℝ) (b : Fin N → ℝ) (k : Fin (N + 1)) :
    capmDrift r μ b k - r = (μ - r) * @Fin.cons N (fun _ ↦ ℝ) 1 b k := by
  induction k using Fin.cases with
  | zero => simp [Fin.cons_zero]
  | succ i => simp [Fin.cons_succ]; ring

/-- CAPM block covariance matrix
$\mathbf{A} = \begin{bmatrix} \sigma^2 & \sigma^2 \mathbf{b}^\top \\
\sigma^2 \mathbf{b} & \mathbf{C} + \sigma^2 \mathbf{b}\mathbf{b}^\top \end{bmatrix}$
from Eq. (8). -/
def capmCovMatrix {N : ℕ} (σ : ℝ) (b : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases (σ ^ 2) (fun l ↦ σ ^ 2 * b l) j)
      (fun k ↦ Fin.cases (σ ^ 2 * b k) (fun l ↦ C k l + σ ^ 2 * b k * b l) j) i

/-- Top-left block entry `(0, 0)` of `capmCovMatrix`. -/
@[simp]
theorem capmCovMatrix_zero_zero {N : ℕ} (σ : ℝ) (b : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) :
    capmCovMatrix σ b C 0 0 = σ ^ 2 := by rfl

/-- Top-right block entry `(0, l + 1)` of `capmCovMatrix`. -/
@[simp]
theorem capmCovMatrix_zero_succ {N : ℕ} (σ : ℝ) (b : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) (l : Fin N) :
    capmCovMatrix σ b C 0 l.succ = σ ^ 2 * b l := by rfl

/-- Bottom-left block entry `(k + 1, 0)` of `capmCovMatrix`. -/
@[simp]
theorem capmCovMatrix_succ_zero {N : ℕ} (σ : ℝ) (b : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) (k : Fin N) :
    capmCovMatrix σ b C k.succ 0 = σ ^ 2 * b k := by rfl

/-- Bottom-right block entry `(k + 1, l + 1)` of `capmCovMatrix`. -/
@[simp]
theorem capmCovMatrix_succ_succ {N : ℕ} (σ : ℝ) (b : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) (k l : Fin N) :
    capmCovMatrix σ b C k.succ l.succ = C k l + σ ^ 2 * b k * b l := by rfl

/-- Explicit lower-triangular block volatility matrix
$\mathbf{\Sigma} = \begin{bmatrix} \sigma & \mathbf{0}^\top \\
\sigma \mathbf{b} & \mathrm{covSqrt}(\mathbf{C}) \end{bmatrix} \in \mathbb{R}^{(N+1)\times(N+1)}$
for the CAPM market. -/
def capmVolMatrix {N : ℕ} (σ : ℝ) (b : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i m ↦
    Fin.cases (Fin.cases σ (fun _ ↦ 0) m)
      (fun k ↦ Fin.cases (σ * b k) (fun n ↦ covSqrt C k n) m) i

/-- Top-left block entry `(0, 0)` of `capmVolMatrix`. -/
@[simp]
theorem capmVolMatrix_zero_zero {N : ℕ} (σ : ℝ) (b : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) :
    capmVolMatrix σ b C 0 0 = σ := by rfl

/-- Top-right block entry `(0, n + 1)` of `capmVolMatrix`. -/
@[simp]
theorem capmVolMatrix_zero_succ {N : ℕ} (σ : ℝ) (b : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) (n : Fin N) :
    capmVolMatrix σ b C 0 n.succ = 0 := by rfl

/-- Bottom-left block entry `(k + 1, 0)` of `capmVolMatrix`. -/
@[simp]
theorem capmVolMatrix_succ_zero {N : ℕ} (σ : ℝ) (b : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) (k : Fin N) :
    capmVolMatrix σ b C k.succ 0 = σ * b k := by rfl

/-- Bottom-right block entry `(k + 1, n + 1)` of `capmVolMatrix`. -/
@[simp]
theorem capmVolMatrix_succ_succ {N : ℕ} (σ : ℝ) (b : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) (k n : Fin N) :
    capmVolMatrix σ b C k.succ n.succ = covSqrt C k n := by rfl

/-- For any positive-semidefinite residual covariance matrix `C`,
`capmVolMatrix σ b C * (capmVolMatrix σ b C)ᵀ = capmCovMatrix σ b C`. -/
theorem capmVolMatrix_mul_transpose {N : ℕ} (σ : ℝ) (b : Fin N → ℝ)
    {C : Matrix (Fin N) (Fin N) ℝ} (hC : C.PosSemidef) :
    capmVolMatrix σ b C * (capmVolMatrix σ b C)ᵀ = capmCovMatrix σ b C := by
  have hsqrt : ∀ k l : Fin N, (∑ n : Fin N, covSqrt C k n * covSqrt C l n) = C k l := by
    intro k l
    have hmul : (covSqrt C * (covSqrt C)ᵀ) k l = C k l := by
      rw [covSqrt_mul_transpose_self hC]
    rw [Matrix.mul_apply] at hmul
    simp only [Matrix.transpose_apply] at hmul
    exact hmul
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => simp [sq]
    | succ l => simp [sq]; ring
  | succ k =>
    induction j using Fin.cases with
    | zero => simp [sq]; ring
    | succ l =>
      simp only [Matrix.transpose_apply, capmVolMatrix_succ_zero, capmVolMatrix_succ_succ,
        capmCovMatrix_succ_succ, hsqrt k l]
      ring

/-- Uniform ellipticity lower bound for `capmCovMatrix σ b C` when `σ ≠ 0` and `C.PosDef`. -/
theorem capm_quad_lower_bound {N : ℕ} {σ : ℝ} (hσ : σ ≠ 0) (b : Fin N → ℝ)
    {C : Matrix (Fin N) (Fin N) ℝ} (hC : C.PosDef) :
    ∃ ε > 0, ∀ x : Fin (N + 1) → ℝ,
      ε * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((capmCovMatrix σ b C).mulVec x) := by
  obtain ⟨εC, hεC_pos, hεC⟩ := exists_pos_mulVec_le_of_posDef hC
  let B : ℝ := b ⬝ᵥ b
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (b i)
  let ε : ℝ := min (σ ^ 2 / 2) (εC / (2 * B + 1))
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have h2B1 : 0 < 2 * B + 1 := by linarith
  have hε_pos : 0 < ε := lt_min (half_pos hσ2) (div_pos hεC_pos h2B1)
  have hε_sig : 2 * ε ≤ σ ^ 2 := by
    have h1 : ε ≤ σ ^ 2 / 2 := min_le_left _ _
    linarith
  have hε_C : (2 * B + 1) * ε ≤ εC := by
    have h2 : ε ≤ εC / (2 * B + 1) := min_le_right _ _
    exact (mul_le_mul_of_nonneg_left h2 h2B1.le).trans (mul_div_cancel₀ εC h2B1.ne').le
  refine ⟨ε, hε_pos, fun x ↦ ?_⟩
  let x₀ : ℝ := x 0
  let y : Fin N → ℝ := fun i ↦ x i.succ
  have hxx : x ⬝ᵥ x = x₀ ^ 2 + y ⬝ᵥ y := by
    simp only [dotProduct, Fin.sum_univ_succ, sq, x₀, y]
  have hquad : x ⬝ᵥ ((capmCovMatrix σ b C).mulVec x) =
      σ ^ 2 * (x₀ + b ⬝ᵥ y) ^ 2 + y ⬝ᵥ C.mulVec y := by
    have hleft : x ⬝ᵥ ((capmCovMatrix σ b C).mulVec x) =
        x₀ * (σ ^ 2 * x₀ + ∑ l : Fin N, σ ^ 2 * b l * y l) +
          ∑ i : Fin N, y i * (σ ^ 2 * b i * x₀ +
            ∑ l : Fin N, (C i l + σ ^ 2 * b i * b l) * y l) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, capmCovMatrix_zero_zero,
        capmCovMatrix_zero_succ, capmCovMatrix_succ_zero, capmCovMatrix_succ_succ, x₀, y]
    have hs1 : (∑ i : Fin N, y i * (σ ^ 2 * b i * x₀ +
        ∑ l : Fin N, (C i l + σ ^ 2 * b i * b l) * y l)) =
        (∑ i : Fin N, y i * ∑ l : Fin N, C i l * y l) +
          σ ^ 2 * (∑ i : Fin N, y i * (b i * x₀ + ∑ l : Fin N, b i * b l * y l)) := by
      have hterm (i : Fin N) :
          y i * (σ ^ 2 * b i * x₀ + ∑ l : Fin N, (C i l + σ ^ 2 * b i * b l) * y l) =
            (y i * ∑ l : Fin N, C i l * y l) +
              σ ^ 2 * (y i * (b i * x₀ + ∑ l : Fin N, b i * b l * y l)) := by
        have hinner : (∑ l : Fin N, (C i l + σ ^ 2 * b i * b l) * y l) =
            (∑ l : Fin N, C i l * y l) + ∑ l : Fin N, σ ^ 2 * b i * b l * y l := by
          simp_rw [add_mul, Finset.sum_add_distrib]
        have hsum_b : y i * (∑ l : Fin N, σ ^ 2 * b i * b l * y l) =
            σ ^ 2 * (y i * ∑ l : Fin N, b i * b l * y l) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
        rw [hinner, mul_add, mul_add, hsum_b]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hs2 : (∑ i : Fin N, b i * y i) ^ 2 =
        ∑ i : Fin N, ∑ l : Fin N, b i * b l * (y i * y l) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    have hs3 : (∑ i : Fin N, y i * (b i * x₀ + ∑ l : Fin N, b i * b l * y l)) =
        x₀ * (∑ i : Fin N, b i * y i) +
          ∑ i : Fin N, ∑ l : Fin N, b i * b l * (y i * y l) := by
      have hterm (i : Fin N) :
          y i * (b i * x₀ + ∑ l : Fin N, b i * b l * y l) =
            x₀ * (b i * y i) + ∑ l : Fin N, b i * b l * (y i * y l) := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun l _ ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hs0 : (∑ l : Fin N, σ ^ 2 * b l * y l) = σ ^ 2 * ∑ l : Fin N, b l * y l := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hleft, hs1, hs3, ← hs2, hs0]
    simp only [dotProduct, Matrix.mulVec]
    ring
  have hcs : (b ⬝ᵥ y) ^ 2 ≤ B * (y ⬝ᵥ y) := by
    simpa only [dotProduct, B, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ b y
  have hx0_sq : x₀ ^ 2 ≤ 2 * (x₀ + b ⬝ᵥ y) ^ 2 + 2 * (b ⬝ᵥ y) ^ 2 := by
    have hnonneg : 0 ≤ (x₀ + 2 * (b ⬝ᵥ y)) ^ 2 := sq_nonneg _
    linarith
  have hx0_bd : x₀ ^ 2 ≤ 2 * (x₀ + b ⬝ᵥ y) ^ 2 + 2 * B * (y ⬝ᵥ y) := by
    linarith
  have hyy_nonneg : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (y i)
  have hCy : εC * (y ⬝ᵥ y) ≤ y ⬝ᵥ C.mulVec y := hεC y
  calc ε * (x ⬝ᵥ x)
      = ε * (x₀ ^ 2 + y ⬝ᵥ y) := by rw [hxx]
    _ ≤ ε * (2 * (x₀ + b ⬝ᵥ y) ^ 2 + (2 * B + 1) * (y ⬝ᵥ y)) := by
        refine mul_le_mul_of_nonneg_left ?_ hε_pos.le
        linarith
    _ = (2 * ε) * (x₀ + b ⬝ᵥ y) ^ 2 + ((2 * B + 1) * ε) * (y ⬝ᵥ y) := by ring
    _ ≤ σ ^ 2 * (x₀ + b ⬝ᵥ y) ^ 2 + εC * (y ⬝ᵥ y) := by gcongr
    _ ≤ σ ^ 2 * (x₀ + b ⬝ᵥ y) ^ 2 + y ⬝ᵥ C.mulVec y := by gcongr
    _ = x ⬝ᵥ ((capmCovMatrix σ b C).mulVec x) := hquad.symm

/-- Continuous-time CAPM market with $N + 1$ risky assets (benchmark $S_0$ plus $N$ risky assets
$S_1, \dots, S_N$) driven by $N + 1$ independent Brownian motions. -/
def capmMarket {N : ℕ} (r μ σ : ℝ) (hσ : σ ≠ 0) (b : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) (hC : C.PosDef) :
    ContinuousMarket (N + 1) (N + 1) where
  drift := fun _ ↦ capmDrift r μ b
  rate := fun _ ↦ r
  vol := fun _ ↦ capmVolMatrix σ b C
  measurable_drift := measurable_const
  measurable_rate := measurable_const
  measurable_vol := measurable_const
  bounded_drift := ⟨∑ i : Fin (N + 1), |capmDrift r μ b i|, fun _ i ↦
    Finset.single_le_sum (fun l _ ↦ abs_nonneg (capmDrift r μ b l)) (Finset.mem_univ i)⟩
  bounded_rate := ⟨|r|, fun _ ↦ le_rfl⟩
  bounded_vol := ⟨∑ i : Fin (N + 1), ∑ j : Fin (N + 1), |capmVolMatrix σ b C i j|,
    fun _ i j ↦ Finset.single_le_sum
      (fun a _ ↦ Finset.sum_nonneg fun c _ ↦ abs_nonneg (capmVolMatrix σ b C a c))
      (Finset.mem_univ i) |> le_trans
      (Finset.single_le_sum (fun c _ ↦ abs_nonneg (capmVolMatrix σ b C i c))
        (Finset.mem_univ j))⟩
  ellipticityConst := (capm_quad_lower_bound hσ b hC).choose
  ellipticityConst_pos := (capm_quad_lower_bound hσ b hC).choose_spec.1
  uniformElliptic := fun _ x ↦ by
    rw [capmVolMatrix_mul_transpose σ b hC.posSemidef]
    exact (capm_quad_lower_bound hσ b hC).choose_spec.2 x

/-- The instantaneous drift vector of `capmMarket` equals `capmDrift r μ b`. -/
@[simp]
theorem capmMarket_drift {N : ℕ} (r μ σ : ℝ) (hσ : σ ≠ 0) (b : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) (hC : C.PosDef) (s : ℝ≥0) :
    (capmMarket r μ σ hσ b C hC).drift s = capmDrift r μ b := by rfl

/-- The instantaneous short rate of `capmMarket` equals `r`. -/
@[simp]
theorem capmMarket_rate {N : ℕ} (r μ σ : ℝ) (hσ : σ ≠ 0) (b : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) (hC : C.PosDef) (s : ℝ≥0) :
    (capmMarket r μ σ hσ b C hC).rate s = r := by rfl

/-- The instantaneous volatility matrix of `capmMarket` equals `capmVolMatrix σ b C`. -/
@[simp]
theorem capmMarket_vol {N : ℕ} (r μ σ : ℝ) (hσ : σ ≠ 0) (b : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) (hC : C.PosDef) (s : ℝ≥0) :
    (capmMarket r μ σ hσ b C hC).vol s = capmVolMatrix σ b C := by rfl

/-- The instantaneous covariance matrix of `capmMarket` equals `capmCovMatrix σ b C`. -/
@[simp]
theorem capmMarket_cov {N : ℕ} (r μ σ : ℝ) (hσ : σ ≠ 0) (b : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) (hC : C.PosDef) (s : ℝ≥0) :
    (capmMarket r μ σ hσ b C hC).cov s = capmCovMatrix σ b C := by
  rw [ContinuousMarket.cov_def, capmMarket_vol]
  exact capmVolMatrix_mul_transpose σ b hC.posSemidef

/-- Market exposure condition $\pi_0 + \mathbf{b} \cdot \pi_{1..N} = \beta_0$ from Eq. (9). -/
def HasPortfolioBeta {N : ℕ} (b : Fin N → ℝ) (β₀ : ℝ) (p : Fin (N + 1) → ℝ) : Prop :=
  p 0 + b ⬝ᵥ (fun i : Fin N ↦ p i.succ) = β₀

/-- Definitional unfolding lemma for `HasPortfolioBeta`. -/
@[simp, grind =]
theorem hasPortfolioBeta_iff {N : ℕ} (b : Fin N → ℝ) (β₀ : ℝ) (p : Fin (N + 1) → ℝ) :
    HasPortfolioBeta b β₀ p ↔ p 0 + b ⬝ᵥ (fun i : Fin N ↦ p i.succ) = β₀ :=
  Iff.rfl

/-- Benchmark-covariance head scalar $v_0(t)$ from Eq. (10):
$\begin{bmatrix} v_0(t) \\ \mathbf{v}(t) \end{bmatrix} =
\sum_{j=1}^k \gamma_j \mathbf{A} \rho_j(t)$. -/
def capmBenchCovHead {N : ℕ} (σ : ℝ) (b : Fin N → ℝ) (C : Matrix (Fin N) (Fin N) ℝ)
    {k : ℕ} (γBench : Fin k → ℝ) (ρ : Fin k → ℝ≥0 → Fin (N + 1) → ℝ) (s : ℝ≥0) : ℝ :=
  ∑ j : Fin k, γBench j * ((capmCovMatrix σ b C).mulVec (ρ j s) 0)

/-- Definitional formula for `capmBenchCovHead`. -/
@[simp, grind =]
theorem capmBenchCovHead_def {N : ℕ} (σ : ℝ) (b : Fin N → ℝ) (C : Matrix (Fin N) (Fin N) ℝ)
    {k : ℕ} (γBench : Fin k → ℝ) (ρ : Fin k → ℝ≥0 → Fin (N + 1) → ℝ) (s : ℝ≥0) :
    capmBenchCovHead σ b C γBench ρ s =
      ∑ j : Fin k, γBench j * ((capmCovMatrix σ b C).mulVec (ρ j s) 0) := by rfl

/-- Benchmark-covariance tail vector $\mathbf{v}(t) \in \mathbb{R}^N$ from Eq. (10). -/
def capmBenchCovTail {N : ℕ} (σ : ℝ) (b : Fin N → ℝ) (C : Matrix (Fin N) (Fin N) ℝ)
    {k : ℕ} (γBench : Fin k → ℝ) (ρ : Fin k → ℝ≥0 → Fin (N + 1) → ℝ)
    (s : ℝ≥0) (i : Fin N) : ℝ :=
  ∑ j : Fin k, γBench j * ((capmCovMatrix σ b C).mulVec (ρ j s) i.succ)

/-- Pointwise evaluation of `capmBenchCovTail`. -/
@[simp, grind =]
theorem capmBenchCovTail_apply {N : ℕ} (σ : ℝ) (b : Fin N → ℝ) (C : Matrix (Fin N) (Fin N) ℝ)
    {k : ℕ} (γBench : Fin k → ℝ) (ρ : Fin k → ℝ≥0 → Fin (N + 1) → ℝ)
    (s : ℝ≥0) (i : Fin N) :
    capmBenchCovTail σ b C γBench ρ s i =
      ∑ j : Fin k, γBench j * ((capmCovMatrix σ b C).mulVec (ρ j s) i.succ) := by rfl

/-- Repaired optimal portfolio for Theorem 2 (Eq. (11)) with tradable benchmark $S_0$:
$$\mathbf{q}^*(t) = -\frac{1}{\gamma} \mathbf{C}^{-1}(\mathbf{v}(t) - v_0(t)\mathbf{b}), \qquad
q_0^*(t) = \beta_0 - \mathbf{b} \cdot \mathbf{q}^*(t).$$ -/
def optimalCapmPortfolio {N : ℕ} (γ σ β₀ : ℝ) (b : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) {k : ℕ} (γBench : Fin k → ℝ)
    (ρ : Fin k → ℝ≥0 → Fin (N + 1) → ℝ) (s : ℝ≥0) : Fin (N + 1) → ℝ :=
  let v₀ := capmBenchCovHead σ b C γBench ρ s
  let v := capmBenchCovTail σ b C γBench ρ s
  let qTail : Fin N → ℝ :=
    fun i ↦ -(1 / γ) * (C⁻¹.mulVec (fun l ↦ v l - v₀ * b l)) i
  let qHead : ℝ := β₀ - b ⬝ᵥ qTail
  Fin.cons qHead qTail

/-- Head component $q_0^*(s)$ of `optimalCapmPortfolio`. -/
@[simp]
theorem optimalCapmPortfolio_zero {N : ℕ} (γ σ β₀ : ℝ) (b : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) {k : ℕ} (γBench : Fin k → ℝ)
    (ρ : Fin k → ℝ≥0 → Fin (N + 1) → ℝ) (s : ℝ≥0) :
    optimalCapmPortfolio γ σ β₀ b C γBench ρ s 0 =
      β₀ - b ⬝ᵥ (fun i ↦ optimalCapmPortfolio γ σ β₀ b C γBench ρ s i.succ) := by
  simp [optimalCapmPortfolio]

/-- Tail components
$\mathbf{q}^*(s) = -\frac{1}{\gamma}\mathbf{C}^{-1}(\mathbf{v}(s) - v_0(s)\mathbf{b})$
of `optimalCapmPortfolio`. -/
@[simp]
theorem optimalCapmPortfolio_succ {N : ℕ} (γ σ β₀ : ℝ) (b : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) {k : ℕ} (γBench : Fin k → ℝ)
    (ρ : Fin k → ℝ≥0 → Fin (N + 1) → ℝ) (s : ℝ≥0) (i : Fin N) :
    optimalCapmPortfolio γ σ β₀ b C γBench ρ s i.succ =
      -(1 / γ) * (C⁻¹.mulVec (fun l ↦
        capmBenchCovTail σ b C γBench ρ s l -
          capmBenchCovHead σ b C γBench ρ s * b l)) i := by
  simp [optimalCapmPortfolio]

/-- `optimalCapmPortfolio` satisfies the portfolio exposure constraint $\beta = \beta_0$ at all
times. -/
theorem hasPortfolioBeta_optimalCapmPortfolio {N : ℕ} (γ σ β₀ : ℝ) (b : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) {k : ℕ} (γBench : Fin k → ℝ)
    (ρ : Fin k → ℝ≥0 → Fin (N + 1) → ℝ) (s : ℝ≥0) :
    HasPortfolioBeta b β₀ (optimalCapmPortfolio γ σ β₀ b C γBench ρ s) := by
  rw [hasPortfolioBeta_iff, optimalCapmPortfolio_zero]
  ring

/-- `optimalCapmPortfolio` is a deterministic bounded portfolio whenever all benchmark portfolios
`ρ j` are deterministic and bounded. -/
theorem isDeterministicBoundedPortfolio_optimalCapmPortfolio {N : ℕ} (γ σ β₀ : ℝ)
    (b : Fin N → ℝ) (C : Matrix (Fin N) (Fin N) ℝ)
    {k : ℕ} (γBench : Fin k → ℝ) {ρ : Fin k → ℝ≥0 → Fin (N + 1) → ℝ}
    (hρ : ∀ j : Fin k, IsDeterministicBoundedPortfolio (N + 1) (ρ j)) :
    IsDeterministicBoundedPortfolio (N + 1) (optimalCapmPortfolio γ σ β₀ b C γBench ρ) := by
  have hv₀_meas : Measurable (capmBenchCovHead σ b C γBench ρ) := by
    unfold capmBenchCovHead
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_fun_sum Finset.univ fun j _ ↦
      (Finset.measurable_fun_sum Finset.univ fun m _ ↦
        (((isDeterministicBoundedPortfolio_iff _ _).mp (hρ j)).1 m).const_mul
          (capmCovMatrix σ b C 0 m)).const_mul (γBench j)
  have hv_meas (i : Fin N) : Measurable (fun s ↦ capmBenchCovTail σ b C γBench ρ s i) := by
    unfold capmBenchCovTail
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_fun_sum Finset.univ fun j _ ↦
      (Finset.measurable_fun_sum Finset.univ fun m _ ↦
        (((isDeterministicBoundedPortfolio_iff _ _).mp (hρ j)).1 m).const_mul
          (capmCovMatrix σ b C i.succ m)).const_mul (γBench j)
  have htail_meas (i : Fin N) :
      Measurable (fun s ↦ optimalCapmPortfolio γ σ β₀ b C γBench ρ s i.succ) := by
    simp only [optimalCapmPortfolio_succ, Matrix.mulVec, dotProduct]
    exact (Finset.measurable_fun_sum Finset.univ fun l _ ↦
      ((hv_meas l).sub (hv₀_meas.mul_const (b l))).const_mul (C⁻¹ i l)).const_mul (-(1 / γ))
  rw [isDeterministicBoundedPortfolio_iff]
  refine ⟨fun k ↦ ?_, ?_⟩
  · induction k using Fin.cases with
    | zero =>
      simp only [optimalCapmPortfolio_zero, dotProduct]
      exact measurable_const.sub
        (Finset.measurable_fun_sum Finset.univ fun i _ ↦ (htail_meas i).const_mul (b i))
    | succ i => exact htail_meas i
  · choose Cρ hCρ using fun j : Fin k ↦ ((isDeterministicBoundedPortfolio_iff _ _).mp (hρ j)).2
    let Cρ' : Fin k → ℝ := fun j ↦ max 0 (Cρ j)
    let MA : ℝ := ∑ m : Fin (N + 1),
      (|capmCovMatrix σ b C 0 m| + ∑ i : Fin N, |capmCovMatrix σ b C i.succ m|)
    have hMA0 : 0 ≤ MA := Finset.sum_nonneg fun _ _ ↦
      add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    let MV : ℝ := ∑ j : Fin k, |γBench j| * (Cρ' j * MA)
    have hv₀_bdd (s : ℝ≥0) : |capmBenchCovHead σ b C γBench ρ s| ≤ MV := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      simp only [Matrix.mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ m : Fin (N + 1), |capmCovMatrix σ b C 0 m * ρ j s m|
          ≤ ∑ m : Fin (N + 1), Cρ' j * (|capmCovMatrix σ b C 0 m| +
              ∑ i : Fin N, |capmCovMatrix σ b C i.succ m|) := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            rw [abs_mul, mul_comm]
            refine mul_le_mul ((hCρ j s m).trans (le_max_right 0 (Cρ j))) ?_
              (abs_nonneg _) (le_max_left 0 (Cρ j))
            exact le_add_of_le_of_nonneg le_rfl (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        _ = Cρ' j * MA := by rw [← Finset.mul_sum]
    have hv_bdd (s : ℝ≥0) (i : Fin N) : |capmBenchCovTail σ b C γBench ρ s i| ≤ MV := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      simp only [Matrix.mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ m : Fin (N + 1), |capmCovMatrix σ b C i.succ m * ρ j s m|
          ≤ ∑ m : Fin (N + 1), Cρ' j * (|capmCovMatrix σ b C 0 m| +
              ∑ l : Fin N, |capmCovMatrix σ b C l.succ m|) := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            rw [abs_mul, mul_comm]
            refine mul_le_mul ((hCρ j s m).trans (le_max_right 0 (Cρ j))) ?_
              (abs_nonneg _) (le_max_left 0 (Cρ j))
            exact (Finset.single_le_sum (fun l _ ↦ abs_nonneg (capmCovMatrix σ b C l.succ m))
              (Finset.mem_univ i)).trans (le_add_of_nonneg_left (abs_nonneg _))
        _ = Cρ' j * MA := by rw [← Finset.mul_sum]
    let MC : ℝ := ∑ i : Fin N, ∑ l : Fin N, |C⁻¹ i l|
    let CB : ℝ := ∑ l : Fin N, |b l|
    let CTail : ℝ := |-(1 / γ)| * (MC * (MV + MV * CB))
    have htail_bdd (s : ℝ≥0) (i : Fin N) :
        |optimalCapmPortfolio γ σ β₀ b C γBench ρ s i.succ| ≤ CTail := by
      rw [optimalCapmPortfolio_succ, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      simp only [Matrix.mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ l : Fin N, |C⁻¹ i l * (capmBenchCovTail σ b C γBench ρ s l -
              capmBenchCovHead σ b C γBench ρ s * b l)|
          ≤ ∑ l : Fin N, |C⁻¹ i l| * (MV + MV * CB) := by
            refine Finset.sum_le_sum fun l _ ↦ ?_
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            calc |capmBenchCovTail σ b C γBench ρ s l - capmBenchCovHead σ b C γBench ρ s * b l|
                ≤ |capmBenchCovTail σ b C γBench ρ s l| +
                    |capmBenchCovHead σ b C γBench ρ s * b l| := abs_sub _ _
              _ ≤ MV + MV * CB := by
                  refine add_le_add (hv_bdd s l) ?_
                  rw [abs_mul]
                  exact mul_le_mul (hv₀_bdd s)
                    (Finset.single_le_sum (fun m _ ↦ abs_nonneg (b m)) (Finset.mem_univ l))
                    (abs_nonneg _) (Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _)
                      (mul_nonneg (le_max_left 0 (Cρ j)) hMA0))
        _ = (∑ l : Fin N, |C⁻¹ i l|) * (MV + MV * CB) := by rw [← Finset.sum_mul]
        _ ≤ MC * (MV + MV * CB) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact Finset.single_le_sum
              (fun a _ ↦ Finset.sum_nonneg fun c _ ↦ abs_nonneg (C⁻¹ a c)) (Finset.mem_univ i)
    refine ⟨|β₀| + CB * CTail + CTail, fun s k ↦ ?_⟩
    induction k using Fin.cases with
    | zero =>
      rw [optimalCapmPortfolio_zero]
      have hhead : |β₀ - b ⬝ᵥ (fun i ↦ optimalCapmPortfolio γ σ β₀ b C γBench ρ s i.succ)| ≤
          |β₀| + CB * CTail := by
        calc |β₀ - b ⬝ᵥ (fun i ↦ optimalCapmPortfolio γ σ β₀ b C γBench ρ s i.succ)|
            ≤ |β₀| + |b ⬝ᵥ (fun i ↦ optimalCapmPortfolio γ σ β₀ b C γBench ρ s i.succ)| :=
                abs_sub _ _
          _ ≤ |β₀| + CB * CTail := by
              have hdot_le :
                  |b ⬝ᵥ (fun i ↦ optimalCapmPortfolio γ σ β₀ b C γBench ρ s i.succ)| ≤
                    CB * CTail := by
                simp only [dotProduct]
                refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                calc ∑ i : Fin N, |b i * optimalCapmPortfolio γ σ β₀ b C γBench ρ s i.succ|
                    ≤ ∑ i : Fin N, |b i| * CTail := Finset.sum_le_sum fun i _ ↦ by
                      rw [abs_mul]
                      exact mul_le_mul_of_nonneg_left (htail_bdd s i) (abs_nonneg _)
                  _ = CB * CTail := by rw [← Finset.sum_mul]
              gcongr
      exact hhead.trans (le_add_of_nonneg_right (by positivity))
    | succ i =>
      exact (htail_bdd s i).trans (le_add_of_nonneg_left (by positivity))

private lemma capmCovMatrix_mulVec_cons {N : ℕ} (σ : ℝ) (b : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) (p₀ : ℝ) (p : Fin N → ℝ) :
    (capmCovMatrix σ b C).mulVec (Fin.cons p₀ p) =
      Fin.cons (σ ^ 2 * (p₀ + b ⬝ᵥ p))
        (fun i : Fin N ↦ σ ^ 2 * b i * (p₀ + b ⬝ᵥ p) + C.mulVec p i) := by
  ext k
  induction k using Fin.cases with
  | zero =>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, capmCovMatrix_zero_zero,
      capmCovMatrix_zero_succ, Fin.cons_zero, Fin.cons_succ]
    have hsum : (∑ l : Fin N, σ ^ 2 * b l * p l) = σ ^ 2 * ∑ l : Fin N, b l * p l := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hsum]
    ring
  | succ i =>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, capmCovMatrix_succ_zero,
      capmCovMatrix_succ_succ, Fin.cons_zero, Fin.cons_succ]
    have hsum : (∑ l : Fin N, (C i l + σ ^ 2 * b i * b l) * p l) =
        (∑ l : Fin N, C i l * p l) + σ ^ 2 * b i * ∑ l : Fin N, b l * p l := by
      simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    rw [hsum]
    ring

/-- Pointwise Lagrangian orthogonality for `optimalCapmPortfolio` over all portfolios
satisfying `HasPortfolioBeta b β₀ p`. -/
theorem optimalCapmPortfolio_orth {N : ℕ} (r μ σ β₀ : ℝ)
    (b : Fin N → ℝ) {C : Matrix (Fin N) (Fin N) ℝ} (hC : C.PosDef)
    {γ : ℝ} (hγ : γ ≠ 0) {k : ℕ} (γBench : Fin k → ℝ)
    (ρ : Fin k → ℝ≥0 → Fin (N + 1) → ℝ) (s : ℝ≥0)
    {p : Fin (N + 1) → ℝ} (hp : HasPortfolioBeta b β₀ p) :
    (p - optimalCapmPortfolio γ σ β₀ b C γBench ρ s) ⬝ᵥ (fun m ↦
      (capmDrift r μ b m - r) -
      (∑ j : Fin k, γBench j * (capmCovMatrix σ b C).mulVec (ρ j s) m) -
      γ * (capmCovMatrix σ b C).mulVec
        (optimalCapmPortfolio γ σ β₀ b C γBench ρ s) m) = 0 := by
  let v₀ := capmBenchCovHead σ b C γBench ρ s
  let v := capmBenchCovTail σ b C γBench ρ s
  let qTail : Fin N → ℝ :=
    fun i ↦ -(1 / γ) * (C⁻¹.mulVec (fun l ↦ v l - v₀ * b l)) i
  let qHead : ℝ := β₀ - b ⬝ᵥ qTail
  have hopt_cons : optimalCapmPortfolio γ σ β₀ b C γBench ρ s = Fin.cons qHead qTail := by rfl
  have hbeta_opt : qHead + b ⬝ᵥ qTail = β₀ := by simp [qHead]
  have hC_inv : C.mulVec (C⁻¹.mulVec (fun l ↦ v l - v₀ * b l)) = fun l ↦ v l - v₀ * b l := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv C (isUnit_det_of_posDef hC), Matrix.one_mulVec]
  have hCq (i : Fin N) : C.mulVec qTail i = -(1 / γ) * (v i - v₀ * b i) := by
    have hsmul : qTail = -(1 / γ) • C⁻¹.mulVec (fun l ↦ v l - v₀ * b l) := by
      ext l; simp [qTail]
    rw [hsmul, Matrix.mulVec_smul, hC_inv]
    simp
  let lam : ℝ := μ - r - v₀ - γ * σ ^ 2 * β₀
  have hres (m : Fin (N + 1)) :
      (capmDrift r μ b m - r) -
        (∑ j : Fin k, γBench j * (capmCovMatrix σ b C).mulVec (ρ j s) m) -
        γ * (capmCovMatrix σ b C).mulVec (optimalCapmPortfolio γ σ β₀ b C γBench ρ s) m =
        lam * @Fin.cons N (fun _ ↦ ℝ) 1 b m := by
    rw [capmDrift_sub_rate, hopt_cons, capmCovMatrix_mulVec_cons σ b C qHead qTail, hbeta_opt]
    induction m using Fin.cases with
    | zero =>
      have hv0_eq :
          (∑ j : Fin k, γBench j * (capmCovMatrix σ b C).mulVec (ρ j s) 0) = v₀ := by rfl
      simp only [hv0_eq, Fin.cons_zero, mul_one, lam]
      ring
    | succ i =>
      have hvi_eq :
          (∑ j : Fin k, γBench j * (capmCovMatrix σ b C).mulVec (ρ j s) i.succ) = v i := by rfl
      simp only [hvi_eq, Fin.cons_succ, hCq i, lam]
      field_simp
      ring
  have hp_cons : p = Fin.cons (p 0) (fun i : Fin N ↦ p i.succ) := by
    ext m; induction m using Fin.cases <;> rfl
  simp_rw [hres]
  rw [hp_cons, hopt_cons]
  simp only [dotProduct, Fin.sum_univ_succ, Pi.sub_apply, Fin.cons_zero, Fin.cons_succ]
  have hdiff_beta : (p 0 - qHead) + ∑ i : Fin N, (p i.succ - qTail i) * b i = 0 := by
    have hp' : p 0 + ∑ i : Fin N, b i * p i.succ = β₀ := hp
    have hopt' : qHead + ∑ i : Fin N, b i * qTail i = β₀ := hbeta_opt
    simp_rw [sub_mul, Finset.sum_sub_distrib, mul_comm _ (b _)]
    linarith
  have hsum_eq : (p 0 - qHead) * (lam * 1) +
      ∑ i : Fin N, (p i.succ - qTail i) * (lam * b i) =
      lam * ((p 0 - qHead) + ∑ i : Fin N, (p i.succ - qTail i) * b i) := by
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum_eq, hdiff_beta, mul_zero]

/-- Pointwise Hamiltonian optimality of `optimalCapmPortfolio` over all portfolios with
`HasPortfolioBeta b β₀ p`. -/
theorem terminalHamiltonian_capm_le_optimal {N : ℕ} (r μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (β₀ : ℝ)
    (b : Fin N → ℝ) {C : Matrix (Fin N) (Fin N) ℝ} (hC : C.PosDef)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {k : ℕ} (γBench : Fin k → ℝ)
    (ρ : Fin k → ℝ≥0 → Fin (N + 1) → ℝ) (s : ℝ≥0)
    {p : Fin (N + 1) → ℝ} (hp : HasPortfolioBeta b β₀ p) :
    terminalHamiltonian (capmMarket r μ σ hσ b C hC) γ γBench ρ s p ≤
      terminalHamiltonian (capmMarket r μ σ hσ b C hC) γ γBench ρ s
        (optimalCapmPortfolio γ σ β₀ b C γBench ρ s) := by
  rw [terminalHamiltonian_apply, terminalHamiltonian_apply, capmMarket_drift, capmMarket_rate]
  refine quadHamiltonianSlice_le_of_posDef
    ((capmMarket r μ σ hσ b C hC).cov_posDef s) (capmDrift r μ b) r γ hγ0.le hγ1.le
    γBench (fun j ↦ ρ j s) p (optimalCapmPortfolio γ σ β₀ b C γBench ρ s) ?_
  simpa only [capmMarket_cov] using
    optimalCapmPortfolio_orth r μ σ β₀ b hC hγ0.ne' γBench ρ s hp

/-- Strict pointwise suboptimality of any `p ≠ optimalCapmPortfolio` satisfying
`HasPortfolioBeta b β₀ p`. -/
theorem terminalHamiltonian_capm_lt_optimal {N : ℕ} (r μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (β₀ : ℝ)
    (b : Fin N → ℝ) {C : Matrix (Fin N) (Fin N) ℝ} (hC : C.PosDef)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {k : ℕ} (γBench : Fin k → ℝ)
    (ρ : Fin k → ℝ≥0 → Fin (N + 1) → ℝ) (s : ℝ≥0)
    {p : Fin (N + 1) → ℝ} (hp : HasPortfolioBeta b β₀ p)
    (hne : p ≠ optimalCapmPortfolio γ σ β₀ b C γBench ρ s) :
    terminalHamiltonian (capmMarket r μ σ hσ b C hC) γ γBench ρ s p <
      terminalHamiltonian (capmMarket r μ σ hσ b C hC) γ γBench ρ s
        (optimalCapmPortfolio γ σ β₀ b C γBench ρ s) := by
  rw [terminalHamiltonian_apply, terminalHamiltonian_apply, capmMarket_drift, capmMarket_rate]
  refine quadHamiltonianSlice_lt_of_posDef
    ((capmMarket r μ σ hσ b C hC).cov_posDef s) (capmDrift r μ b) r γ hγ0 hγ1
    γBench (fun j ↦ ρ j s) hne ?_
  simpa only [capmMarket_cov] using
    optimalCapmPortfolio_orth r μ σ β₀ b hC hγ0.ne' γBench ρ s hp

/-- **Repaired Theorem 2** (Eq. (11) of `arXiv:2105.08139v2`): in the continuous-time CAPM market
with tradable benchmark $S_0$, on any filtered probability space carrying an `(N + 1)`-dimensional
independent continuous filtered Brownian motion `W`, among all bounded portfolios satisfying the
beta constraint $\pi_0(t) + \mathbf{b} \cdot \pi_{1..N}(t) = \beta_0$, expected terminal utility
$\mathbb{E}[\mathcal{U}]$ is maximized by `optimalCapmPortfolio`:
$$\mathbf{q}^*(t) = -\frac{1}{\gamma} \mathbf{C}^{-1}(\mathbf{v}(t) - v_0(t)\mathbf{b}), \qquad
q_0^*(t) = \beta_0 - \mathbf{b} \cdot \mathbf{q}^*(t).$$
(See `README.md` (`## Formalization Notes`) and `thm_capm_counterexample` for the factor
$-1/\gamma$ vs $\sigma^2$ in Eq. (11) of the source preprint.) -/
theorem optimalCapmPortfolio_is_optimal {N : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin (N + 1) → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ m : Fin (N + 1), ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (r μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (β₀ : ℝ)
    (b : Fin N → ℝ) {C : Matrix (Fin N) (Fin N) ℝ} (hC : C.PosDef)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {k : ℕ} (γBench : Fin k → ℝ)
    {ρ : Fin k → ℝ≥0 → Fin (N + 1) → ℝ}
    (hρ : ∀ j : Fin k, IsDeterministicBoundedPortfolio (N + 1) (ρ j))
    (T : ℝ≥0) :
    IsDeterministicBoundedPortfolio (N + 1) (optimalCapmPortfolio γ σ β₀ b C γBench ρ) ∧
      (∀ s : ℝ≥0, HasPortfolioBeta b β₀ (optimalCapmPortfolio γ σ β₀ b C γBench ρ s)) ∧
      ∀ (π : ℝ≥0 → Ω → Fin (N + 1) → ℝ),
        IsBoundedPortfolio ℱ (N + 1) π →
        (∀ s ω, HasPortfolioBeta b β₀ (π s ω)) →
          expectedTerminalUtility hW (capmMarket r μ σ hσ b C hC) γ γBench ρ T π ≤
            expectedTerminalUtility hW (capmMarket r μ σ hσ b C hC) γ γBench ρ T
              (fun s _ ↦ optimalCapmPortfolio γ σ β₀ b C γBench ρ s) := by
  have hOpt_det :=
    isDeterministicBoundedPortfolio_optimalCapmPortfolio γ σ β₀ b C γBench hρ
  refine ⟨hOpt_det, hasPortfolioBeta_optimalCapmPortfolio γ σ β₀ b C γBench ρ, fun π hπ hbeta ↦ ?_⟩
  exact expectedTerminalUtility_le_of_pointwise_le hW hcW (capmMarket r μ σ hσ b C hC) γ γBench
    hρ T hπ hOpt_det fun s ω _ ↦
      terminalHamiltonian_capm_le_optimal r μ hσ β₀ b hC hγ0 hγ1 γBench ρ s (hbeta s ω)

/-- Strict suboptimality of any non-optimal constant beta-constrained portfolio in `capmMarket`
for constant benchmarks and positive horizon `T > 0`. -/
theorem expectedTerminalUtility_capm_const_lt_optimal {N : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin (N + 1) → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ m : Fin (N + 1), ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (r μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (β₀ : ℝ) (b : Fin N → ℝ) {C : Matrix (Fin N) (Fin N) ℝ} (hC : C.PosDef)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {k : ℕ} (γBench : Fin k → ℝ)
    (ρ : Fin k → ℝ≥0 → Fin (N + 1) → ℝ)
    (hρ_const : ∀ (j : Fin k) (s : ℝ≥0), ρ j s = ρ j 0)
    {T : ℝ≥0} (hT : 0 < T) {p : Fin (N + 1) → ℝ} (hp : HasPortfolioBeta b β₀ p)
    (hne : p ≠ optimalCapmPortfolio γ σ β₀ b C γBench ρ 0) :
    expectedTerminalUtility hW (capmMarket r μ σ hσ b C hC) γ γBench ρ T (fun _ _ ↦ p) <
      expectedTerminalUtility hW (capmMarket r μ σ hσ b C hC) γ γBench ρ T
        (fun _ _ ↦ optimalCapmPortfolio γ σ β₀ b C γBench ρ 0) :=
  expectedTerminalUtility_lt_of_pointwise_lt hW hcW (capmMarket r μ σ hσ b C hC) γ γBench ρ
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ by simp [capmMarket_cov]) hρ_const hT
    (terminalHamiltonian_capm_lt_optimal r μ hσ β₀ b hC hγ0 hγ1 γBench ρ 0 hp hne)

/-- **Example 3** (`arXiv:2105.08139v2`, Section 2.3): for a single constant-weighted benchmark
portfolio ($k = 1$, $\rho_1 = \theta \mathbf{e}_0$) investing proportion $\theta$ in the CAPM
benchmark $S_0$ and $1 - \theta$ in the risk-free asset, we have $v_0 = \gamma_1 \theta \sigma^2$,
$\mathbf{v} = \gamma_1 \theta \sigma^2 \mathbf{b}$, and the beta-constrained optimal portfolio
invests $\pi_0^*(t) = \beta_0$ in $S_0$ and $\pi_1^*(t) = \dots = \pi_N^*(t) = 0$ in all
remaining risky assets. -/
theorem optimalCapmPortfolio_single_mixed_benchmark {N : ℕ} (γ σ β₀ γ₁ θ : ℝ)
    (b : Fin N → ℝ) (C : Matrix (Fin N) (Fin N) ℝ) (s : ℝ≥0) :
    capmBenchCovHead σ b C (fun _ : Fin 1 ↦ γ₁)
        (fun (_ : Fin 1) _ ↦ Pi.single (0 : Fin (N + 1)) θ) s = γ₁ * θ * σ ^ 2 ∧
      capmBenchCovTail σ b C (fun _ : Fin 1 ↦ γ₁)
        (fun (_ : Fin 1) _ ↦ Pi.single (0 : Fin (N + 1)) θ) s =
          (fun i : Fin N ↦ γ₁ * θ * σ ^ 2 * b i) ∧
      optimalCapmPortfolio γ σ β₀ b C (fun _ : Fin 1 ↦ γ₁)
        (fun (_ : Fin 1) _ ↦ Pi.single (0 : Fin (N + 1)) θ) s =
          Pi.single (0 : Fin (N + 1)) β₀ := by
  have hv0 : capmBenchCovHead σ b C (fun _ : Fin 1 ↦ γ₁)
      (fun (_ : Fin 1) _ ↦ Pi.single (0 : Fin (N + 1)) θ) s = γ₁ * θ * σ ^ 2 := by
    simp [capmBenchCovHead, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  have hv : capmBenchCovTail σ b C (fun _ : Fin 1 ↦ γ₁)
      (fun (_ : Fin 1) _ ↦ Pi.single (0 : Fin (N + 1)) θ) s =
      (fun i : Fin N ↦ γ₁ * θ * σ ^ 2 * b i) := by
    ext i
    simp [capmBenchCovTail, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  have hzero : (fun l : Fin N ↦
      capmBenchCovTail σ b C (fun _ : Fin 1 ↦ γ₁)
        (fun (_ : Fin 1) _ ↦ Pi.single (0 : Fin (N + 1)) θ) s l -
      capmBenchCovHead σ b C (fun _ : Fin 1 ↦ γ₁)
        (fun (_ : Fin 1) _ ↦ Pi.single (0 : Fin (N + 1)) θ) s * b l) = 0 := by
    ext l
    rw [hv, hv0]
    simp
  refine ⟨hv0, hv, ?_⟩
  ext m
  induction m using Fin.cases with
  | zero =>
    rw [optimalCapmPortfolio_zero]
    simp_rw [optimalCapmPortfolio_succ]
    rw [hzero, Matrix.mulVec_zero]
    simp
  | succ i =>
    rw [optimalCapmPortfolio_succ, hzero, Matrix.mulVec_zero]
    simp

end CapmModelA

end Papers.arxiv_2105_08139

end
